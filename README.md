<img src="assets/icon.svg" width="64" height="64" alt="">

# math

跟踪公开的数学难题,在合适时尝试解答,并用 Lean 4 做形式化证明。不以领奖为目的。

## 已完成

"先例"指动手后或复查时找到的、别人更早公开的 Lean 证明。"未发现"只表示查过上游 PR/issue、Palomar、plby 和 GitHub 代码搜索,不保证绝对首个。
除 Kimberling 第 4 题的反例族外,数学结论都来自已有文献,这里做的是形式化。

| 问题 | 文件 | 先例 |
|---|---|---|
| **Open Quantum Problem 30 的三维反例**(Landau–Streater 1993,上游 2026-12-31 新收录,标为已解决):存在一个作用在 3×3 矩阵上的"双随机"量子信道,它不能写成若干个酉变换的概率混合。也就是说,经典的 Birkhoff 定理(双随机矩阵都是置换矩阵的混合)不能直接搬到三维量子情形 | [OQP30Dim3](lean436/OQP30Dim3.lean) | **未发现先例**(2027-01-01 查:上游 issue/PR、Palomar、GitHub 代码搜索、open-math-agents、lean-pool(其文件写明没有证)、QICLean、physlib)。例子是 Werner–Holevo 信道;"不是酉混合"用的是常见的短论证(写成一个显式的线性泛函):这个泛函在该信道上等于 0,在每个酉变换上都 ≥ 0,等于 0 时酉矩阵只能是反对称的,而 3 阶反对称矩阵的行列式是 0,矛盾。没有用到极点理论。原题比 186 的快照新,用 overlay 编译,另用 GitHub Actions 对上游原文件核对(本行和下两行的证明都[通过](https://github.com/TJUEZ/solving-maths/actions/runs/53115044257)),见 [REPORT13](mined/other/REPORT13.md) |
| **Open Quantum Problem 30 的二维情形**(Landau–Streater 1993,上游 2026-12-31 新收录):作用在 2×2 矩阵上的每个双随机量子信道,都是若干个酉变换的概率混合。也就是说,二维时量子版 Birkhoff 定理成立,三维时就不成立(见上一行) | [OQP30Qubit](lean436/OQP30Qubit.lean) | **未发现先例**(同日查,范围同上;lean-pool 的文件写明这两条都没有证)。论证用"魔术基":在这组基下,信道的 Choi 矩阵恰好是实对称矩阵(这一步用到保迹和保单位两个条件),对它做实谱分解,每个特征向量正好对应一个酉矩阵。证明由子代理按我们给的提纲写成(约 1 小时),我们逐行复核并重新编译 |
| **Šoltés 问题的稠密情形**(Knor–Majstorović–Škrekovski 2018,上游 2026-12-31 新收录):若每个顶点的度数都至少是顶点总数的一半,则删去任何一个顶点都会让 Wiener 指数(所有点对的距离之和)变小,所以这样的图没有"Šoltés 顶点" | [SoltesDense](lean436/SoltesDense.lean) | **未发现先例**(同日查,范围同上;BhavJain07/open-problems-results 有 Šoltés 问题的其他 Lean 文件,但没有这一条)。数学很短:删点后其余点对的距离都不变,只少了与被删点有关的那些距离。证明由子代理按我们给的提纲写成,我们逐行复核并重新编译。Šoltés 问题本身(是否只有 11 个点的圈)仍未解决 |
| **Open Quantum Problem 9**(Hiroshima 2003,上游 2026-12-31 新收录,标为已解决):满足"约化判据"的二体量子态一定满足"优超判据",即整体的本征值向量被两个局部(约化态)的本征值向量优超 | [OQP9Hiroshima](lean436/OQP9Hiroshima.lean) | **未发现先例**(2027-01-01 查:上游 issue/PR、Palomar、GitHub 代码搜索、open-math-agents、QICLean 等量子信息 Lean 库、网络搜索)。定理是 Hiroshima 2003 年证明的;我们用的矩阵与原文 (20) 式相同,但行和的估计改用一个测试向量(原文用 Douglas 引理和矩阵平方根),并直接补成双随机矩阵,不需要原文的"约化态可逆"化归。"纯求和"部分由子代理按我们给的提纲写成。原题比 186 的快照新,在 186 上用私有 overlay 编译,另用 GitHub Actions 对上游原文件独立编译核对([通过](https://github.com/TJUEZ/solving-maths/actions/runs/53041372432)),见 [REPORT12](mined/other/REPORT12.md) |
| Kimberling 悬赏第 4 题(A Hard Count)的一般形式:**不成立**,有[反例](bounty/k4/README.md) | [KimberlingHardCount](lean436/KimberlingHardCount.lean) | **反例非首个**:[Botnet 讨论帖](https://botnet.com/posts/c821e290-a5f6-4041-b3b9-28a497cc27b4) 2026-09-07 已公布同一个反例(四个 1、一个 2)和 Lean 证明,并称已发邮件给出题人(我们 12-25 独立得到,12-26 才查到;未编译核对对方的证明)。我们新增的是一整族反例,未发现先例:对每个 m ≥ 1,都有起点写出 1 到 m−1 却永远写不出 m。特殊情形仍未解决 |
| **Ballantine–Beck–Merca 猜想 1(ii)**(arXiv:2408.13346,上游标为 open):n ≥ 21 时 d₃(n) ≤ o₃(n) | [PartitionsE3](lean436/PartitionsE3.lean) | 数学证明**非首个**:[n1ghtr1der365/partitions_e3](https://github.com/n1ghtr1der365/partitions_e3) 早一天公开,但其 Lean 只覆盖 n ≥ 100000,其余靠 Python 核对。本证明的框架沿用了它公开的思路,改进是把门槛从 100000 降到 180,剩余部分全由 Lean 内核验证。未发现更早的、覆盖全部 n ≥ 21 的 Lean 证明(我们 2026-12-25 12:07 UTC 公开)。之后又有两个完整 Lean 证明:n1ghtr1der365 自己的(提交时间 2026-12-25 23:11 UTC)和 [raidwaleed](https://github.com/raidwaleed/ballantine-beck-merca-conj1)(2026-12-28),我们都没有编译核对。**已登记 Palomar:[PALOMAR-2027-01-01-000009](https://palomar-registry.org/entry.html?id=PALOMAR-2027-01-01-000009)**(2027-01-01),上游 PR [#13342](https://github.com/google-deepmind/formal-conjectures/pull/13342) 待审。同题还有 Presencis-com 的 [PALOMAR-2027-01-01-000010](https://palomar-registry.org/entry.html?id=PALOMAR-2027-01-01-000010)(同日稍晚登记,未编译核对) |
| 完美 1-因子分解(Kotzig 猜想的两个已知无穷族):p 为奇素数时 K_{2p} 和 K_{p+1} 都有完美 1-因子分解 | [PerfectOneFactorization](lean436/PerfectOneFactorization.lean) | **K_{2p}:未发现先例**(2026-12-27 查)。2026-12-30 经用户同意向上游提交了压缩版证明 [PR #13034](https://github.com/google-deepmind/formal-conjectures/pull/13034)。**K_{p+1}:非首个**,[trureturing](https://github.com/the-omega-institute/trureturing/blob/main/D5/S3/ConceptDynamics/GraphColoring/OddPrimePerfectOneFactorization.lean)(2026-09-06)和 [unsolved-science #1324](https://github.com/Okidoki9903/unsolved-science/pull/1324)(2026-11-30)更早,陈述形式不同,我们没有编译核对。猜想本身仍未解决 |
| **Erdős #644 的 r = 6 情形**(Erdős–Fon-Der-Flaass–Kostochka–Tuza 1992):若一族 k 元集合中任意 6 个都能被 2 个点同时碰到,则整族能被 k 个点碰到,且 k 不能再小(上游语句 `r_eq_six`,对所有 k ≥ 2) | [Erdos644R6](lean436/Erdos644R6.lean) | **未发现先例**(2026-12-30 查)。定理属于 1992 年的论文,但原文证明我们查不到;k 为奇数的论证是我们自己重建的,见 [REPORT10](mined/other/REPORT10.md)。下界和 k 为偶数的情形改编自 open-math-agents(Apache-2.0,文件头已注明),它只证明了 k ≤ f(k,6) ≤ 2⌈k/2⌉。lean-genius 有同一陈述但留着 sorry。除 186 外,还用 GitHub Actions 独立编译核对。2026-12-30 经用户同意投到 Palomar(投稿 `6ausxvs0x9eg`,投稿包在分支 [palomar-erdos644-r6](https://github.com/TJUEZ/solving-maths/tree/palomar-erdos644-r6),提交 42fd894b;Palomar 的机器检查已通过,等审查;登记前还要用户再确认)。**之后**:[barislabs](https://github.com/barislabs/erdos-644-transversals) 在我们公开约 8 小时后(12-30 20:30 UTC)发布了同一陈述的 Lean 证明,总体思路相同、所用区组设计同构,没有引用我们,也备好了 Palomar 投稿材料,见 [REPORT11](mined/other/REPORT11.md)。2026-12-31 经用户同意,按上游的投稿规定在 formal-conjectures 开了 issue [#13304](https://github.com/google-deepmind/formal-conjectures/issues/13304),说明证明已有、正在等 Palomar 登记;登记后再提加链接的 PR(届时还要用户同意) |
| Parsons 定理(1975,Erdős #552 的已知情形):q = 1 或素数幂时,四边形对星图的 Ramsey 数 R(C₄, K_{1,q²+1}) = q²+q+2 | [ParsonsC4Star](lean436/ParsonsC4Star.lean) | **未发现先例**(2026-12-27 查)。最接近的是 [tunaovul](https://github.com/tunaovul/erdos552-parsons-palomar) 的 q² 情形,它写明不含 q²+1。#552 本身仍未解决 |
| Green 第 89 题的一个已知下界(Iyer–Whitmeyer):对"多数集",要让密度稳定,子空间的余维数至少是 c/ε | [Green89Majority](lean436/Green89Majority.lean) | **数学内容已有先例**:[formal-papers-2023](https://github.com/google-deepmind/formal-papers-2023) 的 `lemma32_majority_lower`(2026-12-05)证明了同一结论的傅里叶写法(我们没有编译核对);针对上游这条语句的直接证明未发现(2026-12-27 查)。第 89 题本身仍未解决 |
| Green 第 8 题的定性版本(Green 2005 推论 1.6):x+y=z 的解很少的集合,删去很少的元素就能变成无和集 | [Green8Qualitative](lean436/Green8Qualitative.lean) | 针对上游这条语句的证明**未发现先例**(2026-12-30 查);**数学内容已有 Lean 先例**:ChironTheCentaur/formal-conjectures-proofs 和 open-math-agents 各有一个 `schur_removal` 引理(在证明别的问题时用到)。我们的论证不同,没有用它们的代码 |
| Erdős #256 的两个已知上界:Atkinson(1961)log f(n) ≪ √n·log n,以及 Erdős–Szekeres(1959)f(n)^(1/n) → 1 | [Erdos256Atkinson](lean436/Erdos256Atkinson.lean) | **更强的结论已有先例**:[lean-aportes](https://github.com/GurdjieffTrader/lean-aportes)(PALOMAR-2026-12-21-000013)已证 Belov–Konyagin 的 (log n)⁴ 上界,这两条都可由它推出(我们没有编译核对)。直接针对这两条语句的证明未发现(2026-12-28 查) |
| Erdős #1134 的 Klarner 原始版本:从 1 出发、反复做 x→2x、3x+2、6x+3 得到的数集,自然密度为 0(上游 12-29 新增的语句 `klarner_seed_one`) | [Erdos1134SeedOne](lean436/Erdos1134SeedOne.lean) | **未发现先例**(2026-12-30 查)。数学来自 Kalmynin 的论文;Lean 证明改编自 [KitaKen1](https://github.com/KitaKen1/erdos-1134-lean) 对从 0 出发版本的证明(Apache-2.0),新增的是处理起点 1 这个多出来的点 |
| Erdős #457 的已知上界:q(n, log n) ≤ (1+o(1))(log n)²(q 是不整除 (n+1)⋯(n+log n) 的最小素数;上游 12-29 新增的语句) | [Erdos457Upper](lean436/Erdos457Upper.lean) | **未发现先例**(2026-12-30 查)。数学是一行的已知论证,用到 Mathlib 已有的素数定理 |
| 无圈边染色猜想:最大度 ≤ 3 的情形(Δ+2 种颜色够用) | [AcyclicEdgeDeg3](lean436/AcyclicEdgeDeg3.lean) | **数学内容已有先例**:lefttosolve2/open-math-agents 的 `reductions/opg-acyclic-edge-coloring.R1.lean` 自称已证 Δ ≤ 3(另一种陈述形式,我们没有编译核对);针对上游这条语句的直接证明未发现 |
| Sands–Sauer–Woodrow:三色竞赛图中每点至多两色时的情形 | [SSW3](lean436/SSW3.lean) | **非首个**,lefttosolve2/open-math-agents 里 gdyan2022 的证明在先(方法不同);Palomar 和上游尚无登记 |
| Erdős #1039:zⁿ−1 的特例,内切圆盘半径 ≤ π/(2n) | [Erdos1039RootsOfUnity](lean436/Erdos1039RootsOfUnity.lean) | **已有先例**:[KitaKen1/erdos1039-lean](https://github.com/KitaKen1/erdos1039-lean) 2026-05-15 已证明同一上界(`Rn_upper_bound_pi_div_two_mul`,陈述形式不同) |
| 自回避行走:整格上连接常数的极限存在 | [SAWLimit](lean436/SAWLimit.lean) | 此语句未发现;同一数学内容有另一种写法的证明(PR #7077) |
| Sands–Sauer–Woodrow:两色情形 | [SSW2](lean436/SSW2.lean) | 可由已登记的 Shen 定理(PR #11361)直接推出 |
| WOWII 图论猜想 28、128、326 | [28](lean436/WOWII28.lean) [128](lean436/WOWII128.lean) [326](lean436/WOWII326.lean) | **非首个**,GurdjieffTrader/lean-aportes 更早 |
| Erdős #834 (i)、(ii) | [i](erdos834/Erdos834i.lean) [ii](erdos834/Erdos834ii.lean) | **非首个** |

**Kourovka 18.1**(任何 n 阶有限群能否一一对应到 n 阶循环群,使每个元素的阶整除对应元素的阶;上游标为"已解决"),[详情](kourovka181/README.md):
2026-12-31 发现被引为解答的论文(Amiri,J. Pure Appl. Algebra 2024)**证明有错**:按 arXiv 最新版,两个核心中间定理本身不成立,反例分别是 SL(2,3) 和 A₄(脚本可复查,未发现先例)。
命题很可能仍然成立(电脑在 141 个群上验证),但一般情形现在没有有效证明。我们用 Lean 证明了能证的部分:
原题等价于一个计数不等式(Hall 婚配定理),以及**所有元素的阶都是素数幂的群**满足该命题(含 A₅、A₆ 等非可解群,未发现先例;其中用到的 Frobenius 定理改编自 open-math-agents)。
2026-12-31 经用户同意,在上游开了 issue [#13336](https://github.com/google-deepmind/formal-conjectures/issues/13336),说明被引证明看起来有错、"已解决"的标注可能不对;用户决定不给原作者写信。

未解决题的尝试:OEIS A001146 Hasler 猜想,[部分结果](oeis1146/A1146Partial.lean)(解必为偶数、4∣k 或 5∣k,把猜想等价化为"解都是 2 的幂",
并计算验证到 10¹⁰),见 [notes](oeis1146/notes.md)。猜想本身仍未解决。

深挖未解决的悬赏题(Erdős 930、1108),思路和卡点见 [mined/deep](mined/deep/README.md),尚无结果。1108 另做了电脑搜索:阶乘之和里的平方数,搜索范围从 2006 年的 48! 推到 87!(立方、5/7/11/13 次方同样到 87!),没有找到新的;另把 17 到 337 的所有素数次方查到 71!,也没有新的,所以 71! 以下能写成不同阶乘之和的完全幂(任意次方)全是已知的那几个。见 [mined/deep/fsum](mined/deep/fsum/README.md)。这只是证据,不是证明。

2026-12-29 对上游新收录的 7 道 MathOverflow 未解题做了反例搜索,[都没有找到反例](mined/mo/README.md)(只是证据,题目仍未解决)。
其中 480370 后来穷举了 6 个元素以内的全部 1519 亿个集族,仍无反例;但查到别人已证明这题与著名的 Frankl 并封闭集猜想等价,
所以它和 Frankl 猜想一样难,已知结果(12 个元素以内成立)已经覆盖了我们的穷举。
2026-12-30 又把上游新收录的 124 道 MathOverflow 题分了类,对其中 12 道做了计算搜索(搜索范围都比 MathOverflow 上报告的大),没有找到反例或例子,见 [mined/mo2](mined/mo2/README.md)。
2027-01-02 筛查上游 2027-01-01 新收录的 29 个文件(全是未解决题):电脑搜索找到 MathOverflow 393461 的反例(第 278 个高合成数的真因子和比一个更小的数小,即答案是"否"),但**不是我们先发现的**:OEIS A181309(2010)早已列出这个数,dsouvage/aliquot-record-lean 当天早 7 小时已有完整 Lean 证明和上游 issue #13421。见 [REPORT14](mined/other/REPORT14.md)。
2026-12-31 再把上游 12-29/30 新收录的 71 道 MathOverflow 未解题分给三个子代理筛查:**没有一道被我们解决**,几项搜索都超过了已发表的范围(例如 415350 查到 x < 10¹⁷,356789 查到 10¹¹),都没有找到反例。附带结果:516850(能否有任意多个顶点的图恰好一半生成子图连通)在 7 到 15 个顶点时每种都找到了例子(以前只知道到 10),但没证明无穷多;508562 得到一个部分判据。另外核对出 open-math-agents 已经解决了其中 9 题的 13 条上游陈述(上游仍标未解决,这是他们的成果),见 [mined/mo3](mined/mo3/README.md)。

Kimberling 悬赏第 13 题 (3)、(4),[结果](bounty/k13/README.md):前 238 亿 项无反例;换成别的起点,两条都会在很靠后的位置被违反,
所以不存在对所有起点都成立的证明。两条本身仍未解决。
2026-12-31 首次尝试第 13 题 (1)(2):整理了别人已证的部分(负差值都会出现;若某位置永远不被访问,则下降次数会比上升次数多到无穷),并做了新计算:3200 个随机起点里,最小空位总在它成为最小空位时步数的约 2.5 倍以内被填上。没有找到证明,见同一文件。

#834 的数学结果属于 R. Li(arXiv:2512.24850)。更早的 Lean 证明见 plby/lean-proofs(两部分)和
formal-conjectures PR #8130(第 ii 部分)。仓库里的证明都由 AI(Claude)编写、Lean 内核检查,
不含 `sorry`,只依赖 `propext`、`Classical.choice`、`Quot.sound`。
(i) 中自带一个 Bollobás 集合对不等式的归纳证明,可单独复用。

## 目录

- `erdos834/`:证明;`gen.py` 生成第 (ii) 部分的文件
- `oeis1146/`:未解决题的尝试:部分证明、搜索脚本、思路笔记
- `lean436/`:证明的正式版本(Lean 4.36)
- `kourovka181/`:Kourovka 18.1 的审查报告、反例脚本和 Lean 部分结果
- `mined/`:从上游题库挖题的筛选报告和原始数据;[REPORT14.md](mined/other/REPORT14.md) 是最新一轮报告(上游 01-01 新题筛查,393461 已被别人解决),[REPORT13.md](mined/other/REPORT13.md) 是上一轮(Open Quantum Problem 30 的两个情形、Šoltés 问题),[REPORT12.md](mined/other/REPORT12.md) 是上一轮(Open Quantum Problem 9),[REPORT10.md](mined/other/REPORT10.md) 是上一轮证明,[mo3](mined/mo3/README.md) 是最新一轮 MathOverflow 筛查,自动查重脚本在 `mined/other/scripts/`
- `bounty/`:悬赏规则核实报告;[KIMBERLING.md](bounty/KIMBERLING.md) 是当前主攻的小额悬赏清单和进展
- `monitor/`:`python monitor/monitor.py` 同步题目状态并查重。`candidates.md` 是待做候选,`log.md` 是变化记录
- `research/bounty-sites.md`:悬赏网站调研

## 编译

当前环境:Lean 4.36.0,formal-conjectures@5f2098d5。在服务器 186 上(`check.sh` 即 [lean436/check.sh](lean436/check.sh)):

```
scp X.lean 186:/data/workspace/wzx/math436/work/
ssh 186 'bash /data/workspace/wzx/math436/check.sh X Y Z'    # 并行编译,多数约 10 秒,Erdos834ii 约 3 分钟
```

原题比快照新时(ParsonsC4Star、Green89Majority、Erdos256Atkinson、Erdos457Upper、Erdos1134SeedOne、SoltesDense、OQP30Dim3、OQP30Qubit)改用 [check_overlay.sh](lean436/check_overlay.sh)。
OQP9Hiroshima 的原题还依赖快照里没有的库文件,改用 [check_ovq9.sh](lean436/check_ovq9.sh)(文件头写了 overlay 的做法)。

`lean436/` 是正式版本:直接 import 上游原题,用 `example : type_of% …` 让 Lean 核对语句一致。
`mined/` 里的同名文件是最初在 Lean 4.33.1 下写的版本,由 `lean436/port.py` 转换而来。

## 规则

- 动手前先查重:candidates.md、plby/lean-proofs、Palomar、formal-conjectures 的 issue/PR,以及 GitHub **代码搜索**(文件名、定理名,以及文献作者名和关键词,因为别人可能换了名字;必查 lefttosolve2/open-math-agents、tomato414941/truth-mines 和 google-deepmind/formal-papers-*;还要用原论文的 arXiv 编号和英文题名关键词搜代码和全站 issue/PR,1117 就是搜关键词才发现已有人做);还要搜 [Botnet](https://botnet.com/llms.txt) 的公开帖(只读接口 `/api/forum/search?q=`,Kimberling 每道题都有专帖,第 4 题就是这样漏掉的);Erdős 题还必须通读 erdosproblems.com 的题目页和论坛讨论页,打开里面提到的每个仓库(代码搜索搜不全,1039 就是这样漏掉的)。
- 只有编译通过、无 `sorry`、公理检查干净,才算完成。
- 可以推送到本仓库。但有些悬赏(如 BrainChain)规定先公开就作废,这类证明先问仓库主人再推送。
- 向别人的仓库提 PR/issue、向悬赏平台提交、付费、注册账号,都先征得仓库主人同意。
