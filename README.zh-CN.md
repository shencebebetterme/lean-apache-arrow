# Lean Apache Arrow · Apache Arrow 零拷贝切片

把 Arrow 切片、过滤和分批写回后的每个值追溯到原始行。

[English](README.md) · [检查 IPC 写回](docs/nested.md#capture-your-own-writeback) · [按 ID 核对推理结果](docs/keyed.md) · [Hexagon 论文](https://hexagonmath.org/2612.12392v1) · [BibTeX](#引用) · [LeanFactory](https://github.com/shencebebetterme/LeanFactory/blob/main/README.zh-CN.md)

> **两次 IPC 写回的八个子项逐字节一致，其中一次却把行号 16 的四个子项都写到了行号 3。**

分批过滤、展平 Arrow 列表后，可以在发布 IPC 文件前核对每个输出来自哪一行。Lean Apache Arrow 同时检查子项的值、父行和列表内位置，定位写错行的子项。

在仓库根目录复验两份 PyArrow 记录。离线检查只需 [Lean 4.35.0](lean-toolchain) 和 Python 3.10 及以上版本的标准库。

```sh
lake build
python3 -S scripts/nested.py examples/nested-safe.json

# 反例，预期退出码 1
python3 -S scripts/nested.py examples/nested-local.json
```

## 八个子项的值都正确，四个却写错了行

第二份报告给出 `error: "child_owner"`，其中 `ownerErrors: [4, 5, 6, 7]`，`payloadErrors: []`。`firstOwner` 指出位置 4 的归属应为 `[16, 5, 1, 0]`，实测为 `[3, 1, 1, 0]`。四个数字依次表示文件行号、行组号、组内行号和列表内位置，均从 0 编号。

| 实测记录 | 过滤后的文件行号 | 子项数 | 归属错误数 | 退出码 |
|---|---|---:|---:|---:|
| [在批内查找 ID](examples/nested-safe.json) | 3、9、10、16 | 8 | 0 | 0 |
| [用批内索引查整表](examples/nested-local.json) | 3、9、10、16 | 8 | **4** | 1 |
| [改用午夜条件](examples/nested-alt.json) | 12、15 | 5 | 0 | 0 |

**要在生成索引的同一批次查找父行 ID。** 在[采集代码](scripts/capture_nested.py#L150)中，行号 16 所在批次的 `list_parent_indices` 返回四个 0。把这四个 0 交给整张过滤表上的 `take`，就会连续四次选中行号 3。行号 9 和 10 分别对应缺失列表和空列表，都不会产生子项。

### 保存并复验写回证明

```sh
work=$(mktemp -d)
python3 -S scripts/nested.py examples/nested-safe.json --write "$work/Safe.lean"
python3 -S scripts/nested.py examples/nested-safe.json --verify "$work/Safe.lean"
# 下方两条命令均返回 1，确认记录中的子项归属错误。
python3 -S scripts/nested.py examples/nested-local.json --write "$work/Rejected.lean"
python3 -S scripts/nested.py examples/nested-local.json --verify "$work/Rejected.lean"
```

[检查器](scripts/nested.py)读取切片后的 `List<Struct<v: Int16>>` 缓冲区。实测覆盖七个行组、六个列表块和四个掩码块，区分空列表与缺失列表，也区分缺失结构体与字段为空的有效结构体。

[Lean 模型](Arrow/Nested.lean)分别核对掩码、过滤后的行与子项标签。[Nested.sound](Arrow/Nested.lean#L132)证明写回顺序和每个子项的来源，[Writeback.once](Arrow/Nested.lean#L199)排除重复写回。

退出码 **0** 表示内核已确认记录满足写回约定，**1** 表示已确认记录违反约定，**2** 表示输入、读写、证书匹配或复验失败。验证时逐字节核对证书，只编译本地重新生成的源码。

按[采集说明](docs/nested.md)可用 PyArrow 27.0.0 检查自己的 IPC 文件或复现实测。样例在本地重建与 [Lean Parquet](https://github.com/shencebebetterme/lean-parquet) 相同的 21 行文件，再在内存中添加嵌套列。证明信任文件解码、时间戳对齐、缓冲区及标签的导出。快照和证明含有被掩码隐藏的字节和视图外的数据，请妥善保管。

## 并行回写后，每条预测还属于原来的样本吗？

[生成序列核验](docs/tokens.md) · [批内同伴检查](docs/batches.md) · [多模型联结](docs/panel.md)

[正确样本](examples/keyed-shuffled.json)的四行全部换位，ID 与预测仍然一一对应。
[错误样本](examples/keyed-stale.json)保留了逐字节相同的预测列，仅打乱 ID，就让三个样本拿到了错误结果。

```sh
lake build
.lake/build/bin/arrow-slice --by-id examples/keyed-shuffled.json
.lake/build/bin/arrow-slice --by-id --trace examples/keyed-stale.json
# 预期退出码 1。差异行为 [0, 1, 2]，首个差异是原表第 0 行、候选第 3 行，ID 为 1003。
```

普通按 ID 比对的证书仅需固定版本的 Lean 工具链和 Python 3.10 以上标准库。下列命令核对精确 JSON 字节、每个类型化缓冲区、全部差异行和唯一重排向量 `[3, 2, 0, 1]`。

```sh
work=$(mktemp -d)
python3 scripts/verify_keyed.py --emit examples/keyed-shuffled.json "$work/Proof.lean"
python3 scripts/verify_keyed.py examples/keyed-shuffled.json "$work/Proof.lean"
```

证明文件需用新路径。退出 0 表示相同，1 表示差异已证明，2 表示输入或核验失败。只给 JSON 追加一个换行也会触发 `certificate mismatch`。[验证器](scripts/verify_keyed.py)比较证书字节后，只把重新生成的源码交给内核，不执行外来 Lean 文件。证明包含掩码遮住及视图外的字节，请妥善保管。

[分区文件接口](docs/keyed.md)先拒绝空 ID、重复、缺失及多余的 ID，再与 PyArrow.take 逐行核对。
加上 `--certify DIR` 即可生成可独立回放的 Lean 证明，覆盖所有分区以及完整的差异行清单。
Python 命令的 `--save-take order.arrow` 可以[导出唯一的重排行号](docs/keyed.md#restore-the-candidates-source-order)，让 PyArrow 按原表 ID 顺序恢复整个候选表。重排会保留已写错的预测值。

### 单模型修复也会引入新的全体一致错误

ARC-Challenge 第 746 行正确答案为 B。默认 ONNX Runtime 优化下，Qwen2.5 选 B，其余三个模型都选 D。仅为 Qwen 关闭 `DivMulFusion` 和 `MatMulScaleFusion`，它恢复参考路径的 D，四个模型反而一致选错。

仓库内有[九列实测选项](examples/ort/README.md)，无需权重即可重放。相对关闭全部图优化的参考，默认配置在 3,548 题中新增 23 道一致错误。仅改 Qwen 消除 20 道，保留 3 道，又引入 8 道。Lean 证明全部 16 种固定配置组合的精确问题 ID 以及最小解。这里的代价是改配置的模型数。该实验中最少需调整 Qwen2.5、Helium、Granite 三个模型，Qwen3 保持默认。这个结论限于实测选项和给定规则，不能据此推断未来准确率。

```sh
lake build
python3 -m venv .venv
.venv/bin/python -m pip install --only-binary=:all: -r requirements-duckdb.txt
.venv/bin/python scripts/ort_panel.py --require-stable joint --certify --output arc-run
# 仅改 Qwen 仍有 11 道新增一致错误，下面的命令预期退出 1。
.venv/bin/python scripts/ort_panel.py --reject-new-wrong-consensus qwen-only
```

### 同一道题，一个模型答对了，另一个却改错了

[ARC-Challenge 第 11 行](docs/arc.md)的正确选项是 A。切换 INT8 计算路径后，Qwen2.5 从 A 改成 D，Qwen3 从 D 改成 A。两侧总共都答对一次。3,548 道题中，**222 道**出现这种一得一失，另有 99 道两个模型从一致选择改成另一个一致选择。仅按各子集内的行号连接会得到 5,892 对记录。

[再加入 Helium](docs/arc.md#two-identical-vote-changes-with-opposite-effects) 后，只有两道题从全体一致改成了另一个全体一致的选项。两题都是三个模型全部从 A 改为 B。Challenge 第 232 行从全对变全错，Easy 第 664 行从全错变全对。单看两题合计，每个模型仍然各答对一次。

```sh
lake build
.lake/build/bin/arrow-panel --rows examples/arc-agreement.json
lake env lean -DwarningAsError=true examples/ArcAgreement.lean
# 全局 ID 232 与 1836。每个模型都答对一次，六个选项全部变化。
```

这份[两行证明](examples/ArcAgreement.lean)从带位图和非零偏移的 Arrow 缓冲区开始，确认 12 个预测来源位置、六次改选和每个模型不变的总答对数。选项来自实测，分片送达顺序为模拟。ID 和预测成对切片并重排时，[通用定理](Arrow/DeliveryOrder.lean)同时保证联结的接受或拒绝结论与全部逻辑结果不变。

[加入第四个模型 Granite](docs/arc.md#when-four-models-agree-on-a-wrong-answer) 后，Granite 的 3,548 个选项全都不变。四模型共 82 题从有分歧变为一致，其中 **23 题一致选错**。例如 Challenge 第 23 行，正确选项是 C，四个模型从 `C,D,A,A` 变为 `A,A,A,A`。原始 Parquet 与紧凑记录在共同的比较上生成了逐字节相同的 Lean 证明。

[另一个负对照](docs/arc-drift.md)将 Qwen2.5 在相邻两题 1857 和 1858 上答错的 C、D 人为对调。准确率、选项频数、每个模型的对错、所有变化组合中的完整 ID 列表都保持不变。`--against PRIOR/questions.parquet` 通过模型名和题目 ID 比对两轮原始选项，仍找到了两处变化。模型列和分片可独立重排。
加上 `--certify` 还会在两轮之间逐一核对 21,288 个选项位置，生成独立的回放证明，证明恰有两处变化。

将两个仓库放在同一目录，按下列命令[重放实测证据](docs/arc.md#replay-without-weights)，无需权重。

```sh
python3 -m venv .venv
.venv/bin/python -m pip install --only-binary=:all: -r requirements-duckdb.txt
.venv/bin/python scripts/arc_panel.py ../lean-quantization/examples/arc/evidence \
  --records --models qwen q3 he ibm --certify --output arc-run
```

脚本并发读取 Parquet，按不同顺序重组批次，逐题检查 PyArrow.take、DuckDB 与 Lean 找到的原始行号、选项和变化。在 `--output` 指定的私有目录中，`questions.parquet` 保留逐题明细，`patterns.parquet` 保存每种模型间变化组合的完整样本 ID 列表、计数和首个 ID。具体证明覆盖排序后的样本 ID、选项、变化类型、计数和所有组合的精确成员，独立从 Lean 导出项读回核对后交给 Nanoda。文件解析、模型运行及真实内存地址由外部程序处理。

若产品允许多个模型一致时跳过人工复核，可[专门检查新增的一致错误](docs/arc.md#reject-new-unanimous-errors)。下例应返回 1，保留完整证据。新路径上四个模型都选择同一错误选项，且至少一个模型刚刚改选，才会触发。原本一致选错且完全不变的题目不会触发。四模型的 `raw` 触发 23 题，首个 ID 为 23。实测 `stock` 路径触发 0 题。

```sh
.venv/bin/python scripts/arc_panel.py ../lean-quantization/examples/arc/evidence \
  --records --models qwen q3 he ibm --reject-new-wrong-consensus raw \
  --certify --output arc-run/guard
# 预期退出码 1。证明覆盖新增一致错误的完整 ID 列表和计数。
```

### 批内同伴改变，没换位置的样本也可能改判

[DistilBERT 的 SST-2 实测](docs/batches.md)中，ID 527 始终处在第 65 批的第 7 个槽，输入也相同。仅交换另外两个样本 0 和 520，527 所在批次少了 520、多了 0，负类与正类分数从约 `[0.10394, −0.03043]` 变成 `[−0.38754, 0.44783]`，预测由负转正。只查 ID、批次号和每批行数都会漏掉这次同伴变化。

| 872 条实测结果 | 行位置变化 | 同批成员集合变化 | 量化输出分数对变化 | 类别变化 |
| --- | ---: | ---: | ---: | ---: |
| 推理前交换 0 和 520 | 2 | 16 | 16 | 1 |
| 回写后按 ID 重新排序 | 0 | 16 | 16 | 1 |
| 按原分组重新安排，批内逆序执行 | 872 | 0 | 0 | 0 |

FP32 对照在交换后仍逐位一致。[本地案例](scripts/distilbert_batches.py)使用两个受影响批次的 16 行实测分数，无需下载权重。[DuckDB 查询](scripts/distilbert_plan.sql)按原计划重新分组，先检查两侧 ID 一一对应、每批八个槽位齐全，再生成仅含样本 ID、批号与槽位的执行表。脚本再接入该批内逆序方案下独立实测的分数。仅给错误结果重排行号无法修复已产生的预测。

```sh
lake build
python3 -m venv .venv
.venv/bin/python -m pip install --only-binary=:all: -r requirements-duckdb.txt
.venv/bin/python scripts/distilbert_batches.py --certify-scores --output sst-run
.venv/bin/python scripts/batches.py sst-run/reference.parquet --candidate sst-run/swapped.parquet \
  --id sample_id --batch-id batch_id --column prediction --trace --diff-limit 1
```

最后一条命令预期返回 1。`lean.batches.first_overlap` 指向同伴集和预测都变化的首个请求。它在 16 行摘录中的行号是 15，完整文件中的行号是 527，样本 ID 始终为 527。将候选文件换为 `repaired.parquet` 后返回 0。用 `--column fp32_bits` 检查交换案例时，输出一致，同伴集改变，联合检查仍返回 1。

[完整 872 行重放方法](docs/batches.md#replay-all-872-samples)支持两份实测 CSV。也可直接检查自己的分区文件，重复传入 `--candidate` 即可。每个批次号在同一轮中要唯一对应一次实际推理调用，不同轮次的批次号允许重命名。Lean 证明从 Arrow 缓冲区开始，验证逐 ID 成员集合、实际输出和两类差异的交集。模型执行、分数转标签和调度记录的真实性依赖外部实测。证明文件包含完整数据，请保存在私有目录。

### 从逐条生成结果找到第一个变化的 token

在[一次 Qwen2.5 贪婪生成实测](docs/tokens.md#measured-qwen25-generation-exports)中，两个候选文件都逆序写回 128 个请求，列为 `sample_id: int64` 和 `tokens: list<int32>`。序列不含提示词，保留生成的 EOS。负对照中 128 条序列均发生变化。修复后 1,760 个生成 token 逐条一致。

| 导出结果 | 总 token 数 | 按 ID 比较的差异请求数 | 首个分歧下标及请求数 |
| --- | ---: | ---: | --- |
| 负对照 | 2,024 | 128 | 下标 0 有 107 条，1 有 14 条，2 有 4 条，3 有 2 条，5 有 1 条 |
| 修复后 | 1,760 | 0 | 无 |

以询问法国首都的请求为例，ID 0 从原表第 0 行移到候选表第 127 行。前五个 token 相同，第六个从 12095 变成 279，整条序列长度从 8 变为 16。两份结果都通过了 Lean、leanchecker 和 Nanoda 的完整回放。证明从 Arrow 缓冲区开始，只覆盖本次导出的序列。模型执行、分词、Parquet 解析与生成质量在证明范围以外。

下列命令生成一个无需模型的 18 行 Parquet 对照案例，含两处替换、两处提前停止和一处多余后缀。脚本用 DuckDB 按 ID 连接，并与 PyArrow.take 和 Lean 核对所有分歧。两个对照均符合预期时脚本返回 0。

```sh
lake build
python3 -m venv .venv
.venv/bin/python -m pip install --only-binary=:all: -r requirements-duckdb.txt
.venv/bin/python scripts/generation_demo.py --certify --trace --output generation-run
.venv/bin/python scripts/keyed.py generation-run/reference.parquet --id sample_id --column tokens \
  --candidate generation-run/raw.parquet --tokens --trace --diff-limit 2 --certify generation-proof
python3 scripts/certify.py --by-id --tokens generation-proof/snapshot.json --output replay
```

最后两条命令预期返回 1，表示发现并证明了差异。用 `repaired.parquet` 比较时返回 0。ID 为空、重复、缺失或额外出现，列表为空值、可见 token 为 null 或负数，均拒绝比较并返回 2。合法的空列表 `[]` 与 `[0]` 有区别，短序列只有完全匹配长序列前缀才算提前停止。

检查自己的数据可重复指定 `--candidate`，也可用 `--candidate-id request_id` 改候选列名。`lean.tokens.first` 给出按原表顺序首次发生变化的请求，`index` 从 0 开始。`--trace` 展示差异 token 及首处物理字节区间，`--summary` 隐藏 ID 和 token 值。显示上限只限制原生报告。证书文件始终含完整差异与原始字节，独立回放命令也会输出每条变化的 ID 和 token。请使用新建的私有目录。[输入约定、切片示例与证明](docs/tokens.md)。

还可运行[十万请求压力测试](docs/tokens.md#a-large-writeback-with-identical-totals)。两边都是 1,599,925 个 token，但 34 条少了末尾 token，34 条多了一个，另有 33 条发生替换。Lean 可执行程序、PyArrow 和 DuckDB 找回全部 101 个首次分歧。该压力测试不生成具体证明。

```sh
.venv/bin/python scripts/keyed_scale.py --tokens --rows 100000 --partitions 8
```

### 用真正的 ONNX 推理输出复现错位

[可重放案例](docs/inference.md)在 CPU 上训练并运行小型分类器，使用 [UCI Wine 公开数据](https://archive.ics.uci.edu/dataset/109/wine)（CC BY 4.0）。两组 Parquet 输出含相同的 130 个留出样本，三类预测的计数均为 38、55、37，各有 128 行换位。

| 三个分区的写入方式 | 按位置比较的差异数 | 按 ID 比较的差异数 |
| --- | ---: | ---: |
| 正确携带各自的预测 | 90 | **0** |
| 打乱 ID，却沿用原来的标签顺序 | 0 | **90** |

```sh
lake build
python3 -m venv .venv
.venv/bin/python -m pip install --only-binary=:all: -r requirements-inference.txt
.venv/bin/python scripts/inference_demo.py --certify --output wine-run
.venv/bin/python scripts/keyed_scale.py --rows 1000000 --partitions 8
```

[第一条脚本的实测记录](examples/wine-writeback.json)包含两份经 Nanoda 独立回放的证明摘要。脚本按原始顺序重读 Parquet 文件，并核对 IPC 文件里的每个重排行号。证明从 Arrow 字节开始，信任工具链、JSON 适配器、文件解码、哈希比较、模型执行和稳定 ID 的来源。查询剪枝可另用 [Lean Parquet](https://github.com/shencebebetterme/lean-parquet) 核对。

第二条脚本使用独立的百万行合成数据，8 个 Parquet 分区中 999,992 行发生位移。Lean 可执行程序、PyArrow 和 DuckDB 逐条核对并找回全部 100 处注入变化，未生成百万行的具体证明。

检查自己的文件时，可重复传入 `--candidate`。以下命令只显示前五个差异位置。完整证明中的行号列表不截断。

```sh
.venv/bin/python scripts/keyed.py wine-run/expected.parquet --id sample_id --column label \
  --candidate wine-run/stale-2.parquet --candidate wine-run/stale-0.parquet \
  --candidate wine-run/stale-1.parquet --candidate-column prediction --diff-limit 5
.venv/bin/python scripts/verify_keyed.py wine-run/proof-stale/snapshot.json wine-run/proof-stale/Proof.lean \
  --expected wine-run/expected.parquet --id sample_id --column label --batch-size 19 \
  --candidate wine-run/stale-2.parquet --candidate wine-run/stale-0.parquet \
  --candidate wine-run/stale-1.parquet --candidate-column prediction --take wine-run/proof-stale/order.arrow
```

第二条命令核对原文件内容摘要、分区顺序、所选列、批大小、PyArrow 版本、精确快照、重排索引及证明。完整 IPC 输入拒绝结束标记后的多余字节。`--take` 核对整列 int64 行号。单独的 JSON 核验只绑定快照。当前验证器适用于普通按 ID 比对，token 和批次模式仍使用各自的接口。

这两条命令均应返回 1，表示有差异。返回 0 表示逐个 ID 对应的值完全一致，返回 2 表示 ID 无法一一对应、输入无效或证书检查失败。快照和证明文件包含原始数据及被掩码隐藏的内容，请放在私有目录。

## 切片跨越位图字节边界

[缓冲区输入协议](docs/protocol.md) · [证明与规范对照](docs/proofs.md) · [复验命令与证明](https://github.com/shencebebetterme/LeanFactory/blob/main/PROJECTS.md#lean-apache-arrow)

一列数据切片后，行数正确，内容也可能出错。例如，读取器若忘了给有效性位图加上列的物理偏移，就会把 null 当成有效数据。这个项目提供一个从原始缓冲区读取值的 Lean 参考实现，配套给出切片等价性证明和 PyArrow 对照工具。

![切片跨过位图字节边界。槽 8 有两个字节但为 null，槽 9 是有效空串。](docs/validity-boundary.svg)

## 三行就能暴露两种错误

安装 [Elan](https://github.com/leanprover/elan) 后，在仓库中运行以下命令。Lean 版本固定为 4.35.0，无第三方 Lean 包依赖。

```sh
lake exe arrow-slice --trace examples/binary.json
```

原始视图从第 5 个槽开始。连续执行两次相对切片 `[1, 5]` 和 `[1, 3]`，得到下表。位图的两个字节是 `ff 06`，每个字节从最低位开始编号。

| 物理槽 | 位图字节和位号 | 数据区间 | 逻辑值 |
| ---: | ---: | --- | --- |
| 7 | 0, 7 | [2, 3) | `"41"`，ASCII 字符 A 的十六进制 |
| 8 | 1, 0 | [3, 5) | `null`，隐藏了两个字节 |
| 9 | 1, 1 | [5, 5) | `""`，有效空值 |

从位图起点读三位，会把第二行错误地判为有效。仅凭相邻偏移相等判断 null，又会丢掉第三行。可以用这三个槽在数据库列读取器和跨语言数据接口中复现两类回归。

[故意写错位图的样本](examples/wrong-mask.json)包含一列长度正确、数据有误的候选输出。运行下方命令会定位到结果第 1 行（从 0 开始）。原始物理槽 8 是 null，候选槽 1 却是有效空值。[见证定理](Arrow/Compare.lean)还证明此前各行都相同。

```sh
lake exe arrow-slice --trace examples/wrong-mask.json
# 预期返回码 1，row_mismatch，expected.value 为 null，actual.value 为空字符串
```

把候选位图从 `07` 改成 `05`，用 [matching-mask.json](examples/matching-mask.json) 再运行一次。候选输出省去了 null 对应的两个隐藏字节，三个逻辑值仍完全匹配。

```sh
lake exe arrow-slice --trace examples/matching-mask.json
```

```sh
lake exe arrow-slice --summary examples/binary.json
# 只读位图统计结果中的 null 个数，这里是 1

lake exe arrow-slice examples/nested.json
# 结果为 [[7,null],[],null,[-2,256]]，父列表与子列各自有偏移

lake exe arrow-slice examples/chunks.json
# 跨四个数据块切片，结果为 [12,20,null,22]，中间的空块不占逻辑行号

lake exe arrow-slice examples/descending.json
# 预期返回码 1。即使该槽为 null，倒序偏移仍然非法
```

## 统计全部差异行

[这个样本](examples/reordered.json)中，适配器交换了两行，又在末尾多写了一个 null。源切片为 `[12, 20, null, 22]`，候选列为 `[12, null, 20, 22, null]`。按位置比较，第 1、2、4 行均有差异。缺行与该行存在但值为 null 也算一次差异。

```sh
lake exe arrow-slice --summary --diff-limit 2 examples/reordered.json
# 预期返回码 1，error.row = 1
# diff = {"actual_length":5,"expected_length":4,"mismatch_count":3,"rows":[1,2]}
```

`--diff-limit N` 会统计**全部**差异，仅列出前 N 个行号，行号从切片结果的 0 开始。N 为 0 时列表为空，仍提供首个差异。两侧完全一致时计数为 0。[Lean 证明](Arrow/Diff.lean)覆盖两侧长度、差异总数、行号顺序及首个差异与默认模式相同的性质。两列可以各自重新分块。

## 对照真实数据

```sh
lake build
python3 -m venv .venv
.venv/bin/python -m pip install --only-binary=:all: -r requirements-pyarrow.txt
.venv/bin/python scripts/make_demo.py demo.arrow --correct correct.parquet --wrong-mask wrong-mask.parquet
.venv/bin/python scripts/audit.py demo.arrow --column event --slice 6:5 --slice 1:3 --trace
.venv/bin/python scripts/audit.py demo.arrow --batch 1 --column tokens --summary
.venv/bin/python scripts/audit.py demo.arrow --all-batches --column event --slice 9:5 --trace
scripts/check.sh --pyarrow
python3 scripts/replay.py
```

适配器支持 Arrow IPC 文件和流、Feather、Parquet。用 `--batch` 选择批次，用 `--column` 指定顶层列。加 `--all-batches` 可读取整列并跨批次切片，适合规模可控的复现文件。每个 `--slice 起点:数量` 都作用于上一步结果。对照测试还检查 PyArrow 原生缓冲区的地址和大小有无改变。

## 检查自己的数据管道

把数据转换或切片程序生成的文件传给 `--candidate`，即可逐行核对候选文件中的整列。演示脚本生成的两个 Parquet 文件各有三行，只有第一个保留了 null。候选列允许更改分块方式、物理偏移和 null 下隐藏的字节。

```sh
.venv/bin/python scripts/audit.py demo.arrow --column event --slice 7:3 --candidate correct.parquet
# 返回码 0，matches 为 true
.venv/bin/python scripts/audit.py demo.arrow --column event --slice 7:3 --candidate wrong-mask.parquet --trace
# 预期返回码 1，定位到结果第 1 行
```

把全量统计接入回归测试时，可以同时限定报告长度。加 `--summary` 可省略首行的值，适合包含长字符串或嵌套数据的列。

```sh
.venv/bin/python scripts/audit.py demo.arrow --all-batches --column event --slice 7:3 \
  --candidate wrong-mask.parquet --summary --diff-limit 5
# 预期返回码 1，lean.diff.mismatch_count = 1，lean.diff.rows = [1]
```

也可以在 Python 里直接核对按相同顺序排列的标签列与预测列。两列解码后的 Arrow 类型必须相同，均可使用 Array 或 ChunkedArray。

```python
import pyarrow as pa
from scripts.audit import check_candidate

labels = pa.chunked_array([[12, 20], [None, 22]], type=pa.int16())
predictions = pa.array([12, None, 20, 22, None], type=pa.int16())
report = check_candidate(labels, [], predictions, summary=True, diff_limit=2)
assert report["lean"]["diff"] == {
    "expected_length": 4, "actual_length": 5, "mismatch_count": 3, "rows": [1, 2]
}
```

`--save case.json` 可导出离线复现样本。**样本包含完整原始缓冲区，包括 null 隐藏的内容和切片范围外的行，请勿直接分享真实业务数据。** 导出 JSON 和输出逻辑值会复制数据。形式化的零拷贝性质只针对切片步骤。

## 为一次比较保存 Lean 证明

可以用 `scripts/audit.py` 的 `--save case.json` 保存包含候选列的快照，再交给[证书工具](scripts/certify.py)。以下两个小样本只需要 Elan、固定版本的 Lean 和 Python 标准库。

```sh
lake build
python3 scripts/certify.py examples/dictionary-recode.json --output matching
# 预期返回 1，同时生成证明，差异恰好在第 2、3 行
python3 scripts/certify.py examples/dictionary-stale.json --output changed
lake env lean changed/Proof.lean
```

`ArrowCase.positions` 对任意行号给出差异的充要条件，`ArrowCase.decision` 证明两列逻辑值相等或不等。工具会用 Lean、`leanchecker` 和 Nanoda 检查这些结论。重放失败返回 2。证明从字面量缓冲区开始，重新核对视图合法性、切片、空值和完整差异集合。**证明文件保留原始数据**，包括 null 位遮住的字节和切片外的行。请使用新的私有目录保存。[接口和证明边界](docs/protocol.md#comparison-certificates)。

## 字典变化后，索引相同也能读出不同标签

两批数据的索引都是 `[0, 1]`，字典依次为 `[A, B]` 和 `[B, A]`，实际标签为 `[A, B, B, A]`。若合并时沿用第一份字典并保留原索引，最后两行就会改变。[重编码定理](docs/proofs.md#dictionary-encoded-arrays)给出了保持解码结果的条件，允许增大索引位宽和合并重复字典项。

```sh
lake exe arrow-slice --diff-limit 2 examples/dictionary-recode.json
# 索引重映射为 [0, 1, 1, 0] 后，全部匹配
lake exe arrow-slice --diff-limit 2 --trace examples/dictionary-stale.json
# 预期返回码 1，diff.rows = [2, 3]
lake exe arrow-slice --trace examples/dictionary.json
# 一个索引为 null，另一个有效索引指向值为 null 的字典项
# null_count = 1，decoded_null_count = 2
```

[真实 IPC 流演示](scripts/dictionary_demo.py)用 PyArrow 写入两批合成标签，在批次间更换字典，再取跨批次的八行切片。正确重映射的标签列和解码后的 Parquet 列均完全匹配。误用旧字典时，第 4、5、6 行有差异。

```sh
.venv/bin/python scripts/dictionary_demo.py --output dictionary-case
.venv/bin/python scripts/audit.py dictionary-case/labels.stream --column label \
  --all-batches --slice 1:8 --candidate dictionary-case/stale.stream --summary --diff-limit 2
# 预期返回码 1，lean.diff.mismatch_count = 3，lean.diff.rows = [4, 5]
```

[适配器](docs/protocol.md#dictionary-columns)支持顶层无序字典，索引为 8/16/32/64 位有符号整数，值为 Binary、LargeBinary 或对应的 UTF-8 字符串。校验器在切片前拒绝可见的负索引和越界索引。被 null 位遮住的索引字节不参与查表。

## DuckDB 实测 · 行数相同，内容却已改变

[四条 SQL](scripts/duckdb_demo.py)读取在第 8 行分块的 Arrow 表，按唯一行号排序，取从第 7 行开始的三行并写入 Parquet。第一条保留原值，另外三条分别用 `COALESCE` 故意改变一列的 null 处理方式。DuckDB 按查询语义执行，Lean 检查导出的结果是否仍满足原始切片的保值约定。

| 查询 | event 字符串 | tokens 嵌套列 | ready 布尔列 |
| --- | --- | --- | --- |
| 原始切片 | 一致 | 一致 | 一致 |
| 字符串 null 改为空串 | **第 1 行不同** | 一致 | 一致 |
| 列表 null 改为空列表 | 一致 | **第 2 行不同** | 一致 |
| 布尔 null 改为 false | 一致 | 一致 | **第 0 行不同** |

```sh
.venv/bin/python -m pip install --only-binary=:all: -r requirements-duckdb.txt
.venv/bin/python scripts/duckdb_demo.py
```

## 已证明和已测试的边界

- [主定理](Arrow/View.lean)把校验成功、任意多次切片复用同一列、嵌套访问全部界内、与列表 `drop` 和 `take` 操作结果相等联系起来。还证明了只改变一个 null 槽隐藏的字节不会影响任意切片的输出。
- [校验器](Arrow/Segments.lean)只扫描相邻偏移，Lean 证明它与所有偏移全局有序、非负且界内的条件等价。[统计定理](Arrow/NullCount.lean)区分父位图中的 null 数和解码后的 null 数，后者还包括指向 null 字典项的有效索引。
- [跨批次证明](Arrow/Chunked.lean)覆盖先把全局切片分配给各块、再按顺序拼接的做法。只要原始逻辑行相同，重划数据块边界不会改变切片结果和解码后的 null 数。
- [PyArrow 27.0.0 差分测试](tests/pyarrow_diff.py)覆盖 20 种类型组合、3,312 个 Array 和 1,746 个 ChunkedArray 案例、31,056 个输出行、7,002 个切片步骤、572 组首个差异比较、132 组完整差异报告和 36 组文件批次列对照。另用 4,097 行的 IPC 转 Parquet 测试验证输出列改名和重新分块后的差异总数。
- [字典差分测试](tests/dictionary_diff.py)另覆盖 16 组索引与值类型、3,872 个切片案例、4,832 步原生切片和 64 组候选列比较。索引列与字典值列的原生缓冲区地址均参与检查。
- 适用范围包括小端布尔列、有符号或无符号的 8/16/32/64 位整数、Binary、LargeBinary、任意层 List 和 LargeList，以及带符号索引的字典编码。字符串只对照 UTF-8 字节。证明从 Lean 内的不可变缓冲区开始，未覆盖 Python 或 C++ 实现、内存生命周期、文件解析、UTF-8 合法性和完整 Arrow 规范。

只运行 Lean、内核重放和命令行回归测试可使用 `scripts/check.sh`。加 `--pyarrow` 运行上游实测。可用 `python3 scripts/replay.py` 通过 Nanoda 独立检查已导出的定理。

## 引用

Ce Shen，[《Exact Timestamp Pruning and Nested Row Provenance with lean-parquet and lean-apache-arrow》](https://hexagonmath.org/2612.12392v1)，Hexagon，2026 年。

[PDF](https://hexagonmath.org/pdf/2612.12392v1) · [下载 BibTeX](https://hexagonmath.org/api/bibtex/2612.12392v1)

```bibtex
@misc{hexagon:2612.12392v1,
  title={{Exact Timestamp Pruning and Nested Row Provenance
          with lean-parquet and lean-apache-arrow}},
  author={{Ce Shen}},
  key={hexagon:2612.12392v1},
  howpublished={Hexagon preprint hexagon:2612.12392v1},
  year={2026},
  note={Contributor credit: Ce Shen. Text origin: Primarily AI-generated.
        All parts of this contribution have been checked and understood by a human.
        Declared AI tools: OpenAI generative AI tool (AI)},
  url={https://hexagonmath.org/2612.12392v1}
}
```
