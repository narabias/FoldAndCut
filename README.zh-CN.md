# FoldAndCut · 任意维弱折剪定理的 Lean 4 形式化证明

**一刀剪定理能推广到三维、四维和更高维吗？** 在允许重叠的弱折剪模型下，可以。[主定理的 Lean 4 证明](WeakFold/Explicit.lean#L46-L59)适用于任意有限维。给定一个维数低于环境维数的有限几何单纯复形，折叠后用一个超平面切一刀，原空间中被切到的点恰好组成整个目标图形，没有多余的切口。

这里的“弱”指只要求最终映射连续，并在有限个多面体分片上分别保持距离。定理允许不同分片重叠，未解决实际折叠时各层如何排列、运动时怎样避免相互穿透等问题。

[英文首页](README.md) · [论文草稿 PDF](paper/weak-fold-and-cut.pdf) · [LaTeX 源码](paper/weak-fold-and-cut.tex) · [Lean 证明索引](ProofGuide.md) · [编译记录](verification.txt) · [内核重放](audit/replay.txt)

## 三维和四维的一刀剪

以三维空间中的四面体表面为例。固定同一个折叠映射，每次只选一个坐标平面切割，就能分别得到三种结果。

| 折叠后选择的切割平面 | 原空间中被切到的点 |
| --- | --- |
| $y_0=0$ | 四个顶点 |
| $y_1=0$ | 六条棱上的所有点，包括端点 |
| $y_2=0$ | 整个四面体表面，包括四个三角形的内部 |

在四维空间中，四维单形的边界由五个四面体组成。选定一个三维超平面就能一次切出整个边界。其余三个坐标超平面分别对应全部顶点、全部棱和全部三角形面。

## 高维折剪问题的精确表述

Demaine 和 O'Rourke 在[综述第 5 节](https://erikdemaine.org/papers/FUCG_MSRI/paper.pdf#page=37)提出，能否通过同一次折叠对齐不同维数的面？在弱模型下，同一个映射可以精确恢复每一层骨架。

给定 $\mathbb R^n$ 中的有限几何单纯复形 $K$，每个面至多含 $n$ 个顶点。存在连续非扩张映射 $F$ 到闭非负正交象限。有限个闭凸多面体覆盖整个空间，每片上 $F$ 等于一个仿射等距变换。对从零开始的每个坐标下标 $i<n$，都有

$$
F_i(x)=0\quad\Longleftrightarrow\quad x\in K_i .
$$

这里 $K_i$ 是原复形中维数至多为 $i$ 的面的并。取最后一个坐标，其零集恰好是整个目标图形。末坐标还可以在补集的各个连通分支上独立选正负号。

输入的三角剖分决定低层骨架，例如剖分时添加的对角线也计入棱。证明中的辅助分片不会改变指定骨架。仓库未提供实际折痕生成程序，论文没有主张学术优先权。

## 建议阅读次序

1. 先看[显式命题](WeakFold/Explicit.lean)的 `fold_cut_explicit`。它直接写出每片由哪些仿射不等式定义，并对每个坐标单独写出零集等价式。
2. 第 2 节的[精确延拓判据](WeakFold/Extension/Criterion.lean)给出充要条件。同一坐标的两个零点若保持距离，整个线段都必须属于该零集。必要性来自三角不等式的等号条件。充分性的难点是更新过程中每个已有零点上的整个向量都必须与原数据一致。
3. 第 3 节的[加厚引理](WeakFold/Collar/Thickening.lean)把边界上的非扩张性推广到整个邻域。严格缩短的点对用连续性处理，等距点对沿整条线段分段比较，最后用紧性得到一个共同邻域。
4. 第 4、5 节先按维数递减选法向映射，每个面只选一次。构造某个法向映射时，再按锥的秩递增填充。图 1 说明为什么在正半径处保留一圈旧方向的小邻域就够了。关键入口是 [Fan/Truncation](WeakFold/Fan/Truncation.lean) 和 [Fan/Assembly](WeakFold/Fan/Assembly.lean)。
5. 第 6 节按维数递增填充欧氏单形。[Padding](WeakFold/Collar/Padding.lean) 保住边界直积公式，[Face](WeakFold/Collar/Face.lean) 只在有效坐标里延拓。最后由 [Main](WeakFold/Main.lean) 和 [Signed](WeakFold/Signed.lean) 分别得到主定理和任意侧别推论。

## 从源码复验

安装 Git 和 [Elan](https://github.com/leanprover/elan)，在仓库根目录运行以下命令。Lean 和 Mathlib 均锁定到 4.8.0。

```sh
lake exe cache get
lake build
lake env lean audit/Statements.lean
lake env lean audit/Review.lean
lake env lean --run audit/Replay.lean
```

库入口为 `import WeakFold`，共 38 个模块。附加核对文件 [Review.lean](audit/Review.lean) 将主结论写成原像集合等式，并从有限个有限凸包和仿射等距变换直接推出定理 2.2。它在 38 个库模块之外。内核重放依赖同一套 Lean 内核和 Mathlib。可在 [Actions](https://github.com/narabias/FoldAndCut/actions/workflows/verify.yml) 查看自动检查记录。

## 研究过程与许可

OpenAI Codex 深度参与了数学构造、Lean 证明、论文撰写和后续核查。随附论文为研究草稿，未经过期刊或会议同行评审。Lean 验证针对形式化命题，不判定学术优先权或物理可折叠性。

引用此软件时可使用 [CITATION.cff](CITATION.cff) 并注明版本或提交编号。Lean 代码、脚本和构建配置采用 [Apache-2.0](LICENSE) 许可。论文正文、LaTeX 源文件和插图不在此授权范围内，详见[说明](paper/README.md#rights)。
