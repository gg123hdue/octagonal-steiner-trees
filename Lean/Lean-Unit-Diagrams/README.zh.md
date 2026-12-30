# Lean 单位盘核验包

建议先读配套正文第 5、8 节，再读 Diagram.lean 的 Disk.six_or_strict 以及 Measured.lean 的 Diagram 定义。把顶点、坐标、角度和费用换算到这里的约定，是人审的重点。

在解压目录使用 Lean 4.37.1 与 Python 3.11 或更新的版本，执行

    python -B -S verify.py
    python -B -S circle.py
    python -B -S drive.py --jobs 3

可在另一个解压目录重建证书

    python -B -S drive.py --jobs 3 --regenerate
    python -B -S verify.py

校验脚本对比每个归档源文件的 SHA-256。编译生成的中间文件不在清单内。只用自带的 Std 库。可用环境变量 LEAN_CLI 指定 lean 可执行程序。重建时应保留 Python 断言。

## 核验结论和剩余工作

本包证明的命题对任意递归深度成立。若输入满足论文用到的局部条件，则费用严格高于阈值或恰好等于阈值。后一种情形必须是六叶、参数 s 等于一，且归一化后六个点和九条无向线段逐个匹配指定模型。两种允许的方位都由 Disk.both_examples 给出具体构造，取 t=3√2−4。内核验证依赖 propext、Classical.choice、Quot.sound。源文件不依赖外部求解器。

主稿中从任意平面网络到这个输入类的证明，以及最优网络如何由六点块拼接，仍属纸笔数学。需要重点审阅盘面退化、光滑化、秩饱和、格三角形、整圈角度分配、压力上界和末边选择。本包未声称将全局结论完整形式化，也没有上传或取得外部认证。
