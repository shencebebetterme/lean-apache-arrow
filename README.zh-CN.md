# Lean Arrow · 用 Lean 验证 Arrow 零拷贝切片

[English](README.md) · [缓冲区输入协议](docs/protocol.md) · [证明与规范对照](docs/proofs.md)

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

`--save case.json` 可导出离线复现样本。**样本包含完整原始缓冲区，包括 null 隐藏的内容和切片范围外的行，请勿直接分享真实业务数据。** 导出 JSON 和输出逻辑值会复制数据。形式化的零拷贝性质只针对切片步骤。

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
- [校验器](Arrow/Segments.lean)只扫描相邻偏移，Lean 证明它与所有偏移全局有序、非负且界内的条件等价。[统计定理](Arrow/NullCount.lean)证明只统计有效性位图的零位就能得到逻辑结果的 null 个数。
- [跨批次证明](Arrow/Chunked.lean)覆盖先把全局切片分配给各块、再按顺序拼接的做法。只要原始逻辑行相同，重划数据块边界不会改变切片结果和 null 数。
- [PyArrow 27.0.0 差分测试](tests/pyarrow_diff.py)覆盖 20 种类型组合、3,312 个 Array 和 1,746 个 ChunkedArray 案例、31,056 个输出行、7,002 个切片步骤、572 组候选输出比较和 36 组文件批次列对照。
- 适用范围包括小端布尔列、有符号或无符号的 8/16/32/64 位整数、Binary、LargeBinary、任意层 List 和 LargeList。字符串只对照 UTF-8 字节。证明从 Lean 内的不可变缓冲区开始，未覆盖 Python 或 C++ 实现、内存生命周期、文件解析、UTF-8 合法性和完整 Arrow 规范。

只运行 Lean、内核重放和命令行回归测试可使用 `scripts/check.sh`。加 `--pyarrow` 运行上游实测。可用 `python3 scripts/replay.py` 通过 Nanoda 独立检查已导出的定理。
