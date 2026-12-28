"""Read the normalized matrix and counts back from the kernel input itself."""

from __future__ import annotations

import json

BASE = "Arrow.Panel.Replay."


class Terms:
    """Recognize just the monomorphic literal grammar emitted for this panel."""

    def __init__(self, stream):
        names = {0: ()}
        self.apps, self.constants, self.literals = {}, {}, {}
        self.values, self.types = {}, {}
        for raw in stream:
            obj = json.loads(raw)
            if "in" in obj:
                token = obj.get("str", {})
                parent = names.get(token.get("pre"))
                names[obj["in"]] = None if parent is None else (*parent, token["str"])
            elif "ie" in obj:
                index = obj["ie"]
                if "app" in obj:
                    self.apps[index] = obj["app"]["fn"], obj["app"]["arg"]
                elif "const" in obj:
                    self.constants[index] = names[obj["const"]["name"]]
                elif "natVal" in obj:
                    self.literals[index] = int(obj["natVal"])
            elif "def" in obj:
                decl = obj["def"]
                self.values[names[decl["name"]]] = decl["value"]
            elif "thm" in obj:
                decl = obj["thm"]
                self.types[names[decl["name"]]] = decl["type"]

    def call(self, term, name, arity=0):
        args = []
        for _ in range(arity):
            if term not in self.apps:
                raise ValueError(f"missing argument of {name} in Lean export")
            term, arg = self.apps[term]
            args.append(arg)
        if self.constants.get(term) != tuple(name.split(".")):
            raise ValueError(f"expected {name} in Lean export")
        return args[::-1]

    def natural(self, term):
        ty, number, instance = self.call(term, "OfNat.ofNat", 3)
        self.call(ty, "Nat")
        arg, = self.call(instance, "instOfNatNat", 1)
        if number != arg or number not in self.literals:
            raise ValueError("nonliteral natural in the exported matrix")
        return self.literals[number]

    def type_expr(self, term, kind):
        if isinstance(kind, str):
            self.call(term, kind)
            return
        head, *params = kind
        for arg, param in zip(self.call(term, head, len(params)), params, strict=True):
            self.type_expr(arg, param)

    def sequence(self, term, kind):
        while True:
            node = term
            while node in self.apps:
                node = self.apps[node][0]
            if self.constants.get(node) == ("List", "nil"):
                ty, = self.call(term, "List.nil", 1)
                self.type_expr(ty, kind)
                return
            ty, item, term = self.call(term, "List.cons", 3)
            self.type_expr(ty, kind)
            yield item

    def questions(self):
        pending = [self.values["PanelCase", "matrix"]]
        block = 0
        while pending:
            term = pending.pop()
            if term in self.apps:
                left, right = self.call(term, BASE + "Block.concat", 2)
                pending.extend((right, left))
                continue
            self.call(term, f"PanelCase.block{block}")
            rows, _ = self.call(self.values["PanelCase", f"block{block}"], BASE + "Block.mk", 2)
            yield from self.sequence(rows, BASE + "Question")
            block += 1

    def match_question(self, term, row):
        key, width, gold, votes, outcome = self.call(term, BASE + "Question.mk", 5)
        if tuple(map(self.natural, (key, width, gold))) != (row["sample_id"], row["choices"], row["gold"]):
            raise ValueError("exported question metadata differs from Parquet")
        for choice, x, y, event in zip(self.sequence(votes, BASE + "Decision"),
                                       row["baseline"], row["candidate"], row["events"], strict=True):
            a, b, kind = self.call(choice, BASE + "Decision.mk", 3)
            if (self.natural(a), self.natural(b)) != (x, y):
                raise ValueError("exported decision differs from Parquet")
            self.call(kind, "Arrow.Panel.Event." + event)
        count, *flags, agreement = self.call(outcome, "Arrow.Panel.Outcome.mk", 6)
        if self.natural(count) != row["changed"]:
            raise ValueError("exported flip count differs from Parquet")
        for expr, key in zip(flags, ("mixed", "opposite", "baseline_unanimous", "candidate_unanimous"), strict=True):
            self.call(expr, "Bool.true" if row[key] else "Bool.false")
        mode = row["agreement"].replace("_choice", "Choice")
        self.call(agreement, "Arrow.Panel.Agreement." + mode)

    def patterns(self, term, width, path=()):
        if term not in self.apps:
            name = self.constants.get(term, ())
            if not path and name and len(name) == 2 and name[0] == "PanelCase" and name[1].startswith("piece"):
                yield from self.patterns(self.values[name], width)
                return
            self.call(term, BASE + "Groups.empty")
            if len(path) >= width:
                raise ValueError("unexpected empty leaf in exported pattern tree")
            return
        fn, arg = self.apps[term]
        if not path and fn in self.apps:
            operator, left = self.apps[fn]
            if self.constants.get(operator) == tuple((BASE + "Groups.merge").split(".")):
                yield from self.patterns(left, width)
                yield from self.patterns(arg, width)
                return
        if self.constants.get(fn) == tuple((BASE + "Groups.ids").split(".")):
            if len(path) != width:
                raise ValueError("unexpected width in exported pattern tree")
            ids = [self.natural(k) for k in self.sequence(arg, "Nat")]
            if ids:
                yield path, ids
            return
        children = self.call(term, BASE + "Groups.branch", 5)
        events = ("retained", "missed", "gain", "loss", "replacement")
        for event, child in zip(events, children, strict=True):
            yield from self.patterns(child, width, (*path, event))


def bind(stream, rows, models, counts, groups, different_choices=None, risks=None):
    terms = Terms(stream)
    *params, matrix = terms.call(terms.types["PanelCase", "verified"], BASE + "Verified", 5)
    if tuple(map(terms.natural, params)) != (models, 0, rows[-1]["sample_id"] + 1, len(rows)):
        raise ValueError("wrong shape or ID bounds in exported theorem")
    terms.call(matrix, "PanelCase.matrix")
    for expr, row in zip(terms.questions(), rows, strict=True):
        terms.match_question(expr, row)

    ty, lhs, rhs = terms.call(terms.types["PanelCase", "totals"], "Eq", 3)
    terms.call(ty, BASE + "Counts")
    collection, = terms.call(lhs, BASE + "aggregate", 1)
    source, = terms.call(collection, BASE + "Block.rows", 1)
    terms.call(source, "PanelCase.matrix")
    totals = terms.call(rhs, BASE + "Counts.mk", 9)
    fields = ("stable", "mixed", "all_changed", "opposite", "same_choice",
              "new_choice", "split", "converged", "neither")
    if dict(zip(fields, map(terms.natural, totals), strict=True)) != counts:
        raise ValueError("exported totals differ from Parquet")

    ty, lhs, rhs = terms.call(terms.types["PanelCase", "grouped"], "Eq", 3)
    terms.call(ty, BASE + "Groups")
    width, collection = terms.call(lhs, BASE + "Groups.ofRows", 2)
    source, = terms.call(collection, BASE + "Block.rows", 1)
    terms.call(source, "PanelCase.matrix")
    terms.call(rhs, "PanelCase.patterns")
    extracted = {}
    for key, ids in terms.patterns(terms.values["PanelCase", "patterns"], models):
        extracted.setdefault(key, []).extend(ids)
    if terms.natural(width) != models or extracted != groups:
        raise ValueError("exported event combinations and sample IDs differ from Parquet")
    if different_choices is not None:
        ty, lhs, rhs = terms.call(terms.types["PanelCase", "differentChoices"], "Eq", 3)
        terms.call(ty, "Nat")
        collection, = terms.call(lhs, BASE + "Groups.changeCount", 1)
        source, = terms.call(collection, BASE + "Block.rows", 1)
        terms.call(source, "PanelCase.matrix")
        if terms.natural(rhs) != different_choices:
            raise ValueError("exported historical difference count disagrees with Parquet")
    if risks is not None:
        ty, lhs, rhs = terms.call(terms.types["PanelCase", "wrong"], "Eq", 3)
        item, = terms.call(ty, "List", 1)
        terms.call(item, "Nat")
        collection, = terms.call(lhs, BASE + "wrongIds", 1)
        source, = terms.call(collection, BASE + "Block.rows", 1)
        terms.call(source, "PanelCase.matrix")
        terms.call(rhs, "PanelCase.risks")
        ids = terms.sequence(terms.values["PanelCase", "risks"], "Nat")
        if list(map(terms.natural, ids)) != risks:
            raise ValueError("exported unanimous errors differ from the individual choices")
        ty, lhs, rhs = terms.call(terms.types["PanelCase", "riskCount"], "Eq", 3)
        terms.call(ty, "Nat")
        item, collection = terms.call(lhs, "List.length", 2)
        terms.call(item, "Nat")
        terms.call(collection, "PanelCase.risks")
        if terms.natural(rhs) != len(risks):
            raise ValueError("exported count of unanimous errors differs from Parquet")
    return terms
