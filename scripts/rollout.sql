-- Select one measured answer column per model, uniformly across all questions.
WITH deployed AS (
    SELECT policy.mask, q.sample_id, q.gold, q.baseline,
           list_transform(q.candidate, lambda choice, i:
              IF((policy.mask & (1::BIGINT << (i-1))) <> 0, q.baseline[i], choice)) AS answers
    FROM questions q CROSS JOIN range(?) AS policy(mask)
)
SELECT mask, count(*) FILTER (WHERE baseline <> answers) AS changed_questions,
       sum(len(list_filter(answers, lambda x, i: x <> baseline[i])))::BIGINT AS changed_choices,
       count(*) FILTER (WHERE list_unique(answers) = 1) AS unanimous,
       list(sample_id ORDER BY sample_id) FILTER (
         WHERE baseline <> answers AND list_unique(answers) = 1 AND NOT list_contains(answers, gold)
       ) AS affected_ids
FROM deployed
GROUP BY mask
ORDER BY mask
