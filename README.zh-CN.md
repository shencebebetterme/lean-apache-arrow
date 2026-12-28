# Lean Arrow · 用 Lean 验证 Arrow 零拷贝切片

[English](README.md) · [缓冲区输入协议](docs/protocol.md) · [证明与规范对照](docs/proofs.md)

一列数据切片后，行数正确，内容也可能出错。例如，读取器若忘了给有效性位图加上列的物理偏移，就会把 null 当成有效数据。这个项目提供一个从原始缓冲区读取值的 Lean 参考实现，配套给出切片等价性证明和 PyArrow 对照工具。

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

```sh
lake exe arrow-slice --summary examples/binary.json
# 只读位图统计结果中的 null 个数，这里是 1

lake exe arrow-slice examples/nested.json
# 结果为 [[7,null],[],null,[-2,256]]，父列表与子列各自有偏移

lake exe arrow-slice examples/descending.json
# 预期返回码 1。即使该槽为 null，倒序偏移仍然非法
```

## 对照真实数据

```sh
lake build
python3 -m venv .venv
.venv/bin/python -m pip install --only-binary=:all: -r requirements-pyarrow.txt
.venv/bin/python scripts/make_demo.py demo.arrow
.venv/bin/python scripts/audit.py demo.arrow --column event --slice 6:5 --slice 1:3 --trace
.venv/bin/python scripts/audit.py demo.arrow --batch 1 --column tokens --summary
scripts/check.sh --pyarrow
```

适配器支持 Arrow IPC 文件和流、Feather、Parquet。用 `--batch` 选择批次，用 `--column` 指定顶层列。每个 `--slice 起点:数量` 都作用于上一步结果。对照测试还检查 PyArrow 原生缓冲区的地址和大小有无改变。

`--save case.json` 可导出离线复现样本。**样本包含完整原始缓冲区，包括 null 隐藏的内容和切片范围外的行，请勿直接分享真实业务数据。** 导出 JSON 和输出逻辑值会复制数据。形式化的零拷贝性质只针对切片步骤。

## 已证明和已测试的边界

- [主定理](Arrow/View.lean)把校验成功、任意多次切片复用同一列、嵌套访问全部界内、与列表 `drop` 和 `take` 操作结果相等联系起来。还证明了只改变一个 null 槽隐藏的字节不会影响任意切片的输出。
- [校验器](Arrow/Segments.lean)只扫描相邻偏移，Lean 证明它与所有偏移全局有序、非负且界内的条件等价。[统计定理](Arrow/NullCount.lean)证明只统计有效性位图的零位就能得到逻辑结果的 null 个数。
- [PyArrow 27.0.0 差分测试](tests/pyarrow_diff.py)覆盖 20 种类型组合、3,312 个案例、18,426 个输出行、5,040 次原生地址检查和 24 组文件批次列对照。
- 适用范围包括小端布尔列、有符号或无符号的 8/16/32/64 位整数、Binary、LargeBinary、任意层 List 和 LargeList。字符串只对照 UTF-8 字节。证明从 Lean 内的不可变缓冲区开始，未覆盖 Python 或 C++ 实现、内存生命周期、文件解析、UTF-8 合法性和完整 Arrow 规范。

只运行 Lean、内核重放和命令行回归测试可使用 `scripts/check.sh`。加 `--pyarrow` 运行上游实测。
