# Kourovka 18.1(2026-12-31)

**题目**(I. M. Isaacs 提出,Kourovka 问题集第 18.1 题):任给 n 阶有限群 G,是否一定有一个从 G 到 n 阶循环群的一一对应 f,
使每个元素 x 的阶都整除 f(x) 的阶?上游 formal-conjectures 收录为 `Kourovka.«18.1».kourovka_18_1`,标为"已解决"(research solved),
依据是 M. Amiri 的论文(J. Pure Appl. Algebra 228 (2024) 107632,arXiv:2002.11455)。证明仍是 `sorry`。

## 结论

1. **Amiri 的证明有错(按 arXiv 最新版 v18 的写法,编号也按 v18)。** 两个核心中间定理本身不成立,都有很小的反例:
   - 定理 2.7(TeX 标签 `main3341`,第 324–330 行):SL(2,3)、p = 2、B = {−1}、d = 3。需要把 8 个 6 阶元放进循环群 C₂₄ 中 3 个 C₃ 陪集,
     但这样的 3 个陪集里最多只有 6 个阶被 3 整除的元素。
   - 定理 2.8(标签 `main33`,第 430–441 行):A₄、d = 6。条件 (2)(3) 迫使 3 个对合占满 C₁₂ 中阶为 2、6、6 的元素,
     剩下能放 8 个 3 阶元的位置只有 6 个。主定理(推论)就是这个定理取 d = exp G,所以论文没有证出主结论。
   - 引理 2.6(ii)(标签 `jai`)(所有"把一个陪集换成另一个陪集"的步骤都靠它)也不成立:C₁₈ 中的例子。
   三个反例都能用 [certificates.py](certificates.py) 在普通 Python 下复查;协调者另外手算核对了前两个。
   arXiv v17 和 v1 也被同样的例子否定。**我们拿不到期刊版原文**,只能以 arXiv 版为准。
   查重(2026-12-31):Kourovka 问题集(arXiv:1401.0300v52,2026-12-14)仍写"已解决";引用 Amiri 的论文(Cameron–Dey 2025 等)都直接引用结论;
   MathOverflow 原帖(问题 104183)无人质疑。**未发现先例**指出这些错误。
2. **命题本身很可能是对的,但一般情形现在没有有效证明。** 电脑在 141 个群上验证成立(最大到 A₁₀、M₁₂、A₅≀C₃;2012 年有人用 GAP 验证过 511 阶以内的全部群,见 MathOverflow 问题 104183 下 2012-08-29 的评论)。
   能证明的只有特殊情形:可解群(Ladisch 2012)、所有元素的阶都是素数幂的群(见下),以及几条归约(正规 Hall 子群、直积)。
   缺口在:Fitting 子群平凡、且有"阶含两个不同素因子"的元素的非可解群(如 PSL(2,11)、A₇)。详细分析见 [PROOF.md](PROOF.md)(英文)。
3. **Lean 部分**([K181Partial.lean](K181Partial.lean),671 行,186 上编译通过,无 `sorry`,公理只有 propext、Classical.choice、Quot.sound):
   - `kourovka_18_1_of_counting`:用 Hall 婚配定理把原题化成一个计数不等式(对任意一组指数 d,G 中满足某个 x^d = 1 的元素不少于循环群中的)。
     并用 `example : type_of% @Kourovka.«18.1».kourovka_18_1` 核对结论与上游语句一致。
   - `kourovka_18_1_of_isCP`:**所有非单位元的阶都是素数幂的群满足 18.1**(包括 A₅、A₆、PSL(2,7)、PSL(2,8) 等非可解群)。未发现先例。
   - Frobenius 定理(n 整除群阶时,x^n = 1 的解数是 n 的倍数):**不是我们的证明**,改编自
     [open-math-agents](https://github.com/lefttosolve2/open-math-agents)(Oceanswave,2026-12-02,Apache-2.0),文件头已注明。

上游原题的一般情形**不能**形式化:没有可以照着写的正确证明。

## 文件

- `PROOF.md`:逐行审查、反例、可证明的部分与缺口、形式化规划、计算记录(审查子代理撰写,协调者核对了反例)。
- `certificates.py`:三个反例的独立核对脚本(纯 Python)。
- `K181Partial.lean`:合并后的 Lean 文件;`Frobenius.lean`、`HallReduction.lean`、`CPpart.lean` 是它的三个组成部分。
  编译:把 18_1.lean 放进 186 的 `work/ov` 后用 `check_overlay.sh k181/K181Partial`。
- `scripts/`、`logs/`:群的构造(`fglib.py`、`groups_list.py`)、各项检查(`amiri_checks.py`、`bigcheck.py`、`explore*.py`)和日志。
  PROOF.md 里提到的脚本都在 `scripts/`,日志在 `logs/`。
- `NOTES_coordinator.md`:协调者最初的思路记录(含一个在 A₅ 上失败的归纳)。

## 对外报告

2026-12-31(UTC 20:46)经用户同意,在上游开了 issue
[google-deepmind/formal-conjectures#13336](https://github.com/google-deepmind/formal-conjectures/issues/13336):
列出三个反例(定理 2.7、定理 2.8、引理 2.6(ii)),链接本目录的 `certificates.py` 和 `PROOF.md`,
说明只看过 arXiv 版,建议把状态改为 open 或注明只有可解等特殊情形。issue 里没有写草稿中"2012 年 GAP 验证到 511 阶"
一句,因为发 issue 时一时没找到出处;事后查到出处是 MathOverflow 问题 104183 下的评论。
用户决定不给 Amiri 写信;邮件草稿留在仓库外的 `D:/mathwork/r1231b/drafts/email_amiri_final.md`。
没有联系 Kourovka 问题集编者。
