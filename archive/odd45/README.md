# Odd45 原始研究包

[中文研究稿 PDF](../../Erdos7-odd45.pdf) · [证明与复算说明](../../odd45/README.md) · [English methods note](../../odd45/methods.en.md) · [分卷、原件及校验值](manifest.json)

两个 ZIP 按字节分卷，每卷至多 3,300,000 字节。完整包已经包含 Lean 工程。只复核形式化结果时，可以单独取 Lean 包。

| 原件 | 卷号 | 原件字节数 | 内容 |
|---|---|---:|---|
| `Erdos7-odd45.zip` | 001–023 | 74,360,914 | 53 页论文、中文证明、英文方法说明、搜索与验证程序、证书及 Lean 工程 |
| `Erdos7-Lean.zip` | 001–007 | 22,400,779 | Lean 源码、离线证明对象、核验日志、数学说明和两个短程序 |

## 直接复核

[下载整个仓库](https://github.com/IEadCa1/erdos-7/archive/refs/heads/main.zip)并解压，或者用 Git 克隆。以下命令在仓库根目录运行。使用 Python 3.10 或更高版本，保留断言。

~~~sh
python3 -B odd45/short.py
python3 -B odd45/lean/replay.py
python3 -B odd45/verify_all.py
~~~

第一项只用 Python 标准库。第二项需要本机装有 Lean 4.37.1。第三项还需要支持 C++17 和 `__int128` 的 GCC 或 Clang。后两项可直接从分卷中读取数据。克隆后的验证过程无需联网。

## 还原原件

仅检查所有分卷、ZIP 哈希和 ZIP 内部校验，可运行

~~~sh
python3 -B odd45/restore.py --check
~~~

要在本目录生成两个完整的原始 ZIP，可运行

~~~sh
python3 -B odd45/restore.py --archives
~~~

加 `--lean` 只处理 Lean 包。也可以将同一组分卷按编号从小到大以二进制方式拼接。请勿逐卷解压。

## 从 Lean 源码构建

在仓库根目录运行 `python3 -B odd45/restore.py --lean` 即可还原生成表 `Inner.lean` 和压缩证明对象。随后按 [Lean 工程说明](../../odd45/lean/README.md) 构建。省去 `--lean` 则一并还原三张大规模位置证书。还原脚本检查已有文件的内容，若内容不同会停止，不覆盖本地修改。

## SHA-256

~~~text
9dc2f1ee2e81403b43414e67e689d5306d90ab230346ccf60956634ece104487  Erdos7-odd45.zip
24087a9aa16d8d68126cee5256beaf51c6fa6ec3a8afd5565ec4fcee277650bb  Erdos7-Lean.zip
55583b53a81cd3663d3d32a612a66635a1fbb9c56b85781d23e00c84cb5aa639  Erdos7-odd45.pdf
~~~

仓库中的阅读版附有分卷读取入口和相应说明。两份 ZIP 保留原始文件、原始校验清单和核验记录，未重新压缩。

## English

The ZIPs were split byte for byte. A checkout can run the Python verifiers and the offline Lean replay directly. Run `python3 -B odd45/restore.py --archives` from the repository root to reassemble the original ZIPs. Add `--lean` for the Lean package alone. Before building Lean from source, run `python3 -B odd45/restore.py --lean` to materialize the large generated table. The script checks the hashes before writing and requires no network connection.
