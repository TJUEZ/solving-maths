# 数学难题悬赏网站调研(2026-12-24)

> 规则已按原始来源重新核实,以 [bounty/REPORT.md](../bounty/REPORT.md) 为准。本文中标"未核实"的 Justin Sun Prize 条款已确认属实,但没有找到任何人实际收到奖金的证据。

信息来自各站点页面(本地抓取)和搜索摘要。金额、规则以站点原文为准，标"未核实"的只见于二手来源。

## 一、直接为 Lean 证明付钱的平台

| 平台 | 题目数 | 奖金 | 提交费用 | 判定方式 | 备注 |
|---|---|---|---|---|---|
| [BrainChain](https://usebrainchain.com/problems) | 269(5 个记录题 + 264 个 Lean 题) | 固定奖金共 24,000 USDC(Collatz、Goldbach 等各 1,000;记录题各 1,000);另有 225 题每题 100 USDC,来自每月 2,500 USDC 的奖池 | Lean 证明每次 1 USDC,记录题每次 0.25 USDC(Base 链);每个钱包每天最多 3 次 Lean 提交 | Lean kernel 对照固定的语句检查,之后 7 天异议期 | 截至今日 0/269 已解。语句取自 DeepMind formal-conjectures@9097e2f(Lean v4.33.1,Mathlib v4.33.1)。若先在别处公开则不付钱;若语句与原题含义不符，证明了也不付钱 |
| [Conjectures.io](https://conjectures.io)(Bittensor 子网 66) | 约 270 | 以子网代币 alpha 支付，每题约 $2.8k–4.9k,总池约 $55k(10 月) | 每次验证 0.25 τ | Lean kernel + 人工审查(防投机取巧、防抄袭) | 9 月有 7 题被领取(Erdős #859、#18(b)、#1062(ii),Green 24/39/40 等),主要由 Purdue 团队借助 GPT/Codex 完成。本机访问返回 522,未能核实 |
| [Swarm Tips / Shillbot](https://swarm.tips/bounties/)(Solana) | 5 题开放 | 共 0.33 SOL(每题 0.06–0.075 SOL) | 公开竞赛模式 0 gas | Lean 4 + nanoda 双内核 | 金额很小;题目是"证明或否证",如 Smale 第 6 问题(6 体)、Zauner SIC-POVM、EFX 4 agents、Kochen–Specker ≥30 |
| [Justin Sun Prize](https://www.hejustinsun.com/prize/about) | 1,050 题(大部分是 Erdős 问题)+ 49 题 MathDB pilot | 按题分级，最高 $1M;证明者拿 70%,形式化者拿 30% | 免费 | 在 GitHub 提 PR + KYC + 14 天公示 | 2026-01-01 之前已解决的题，新的 Lean 形式化仍可领形式化者那份(未核实，来源是 munimtechnologies 的指南) |

## 二、题目目录(不托管奖金)

- [Open Desk / 1proof.site](https://www.1proof.site/):8,412 题，其中 226 题有奖金，合计约 $9.8M(奖金由出题人提供，站点不托管)。用 Lean CI 检查;流程是通过 GitHub PR 提交到 `opendesk-proofs`,署名归 PR 作者。题目分 warmup / formalize / open 三档。
- [Prize Problem Ledger](https://prizeproblems.org/):177 个有奖题目，带稳定 ID 和来源。
- [Is it solved?](https://isitsolved.com/prizes):Clay、Beal、Erdős 奖金状态的汇总。
- [erdosproblems.com](https://www.erdosproblems.com) 及数据仓库 [teorth/erdosproblems](https://github.com/teorth/erdosproblems):共 1,221 题，其中 568 题 open;**open 且带奖金的有 48 题**,最高为 #142($10,000)、#3($5,000),$1,000 的有 #20、#30、#592、#687、#1191。奖金现由 Steve Butler 的 Combinatorics Foundation 支付。
- 不付钱，但可以挂名或得到认可:[Palomar registry](https://palomar-registry.org/about)、Mathlib、DeepMind formal-conjectures、SAIR 竞赛。

## 三、BrainChain 的 5 个记录题(可用计算参与)

| 题目 | 现有记录 | 要求 |
|---|---|---|
| C7 的 5 次幂零错码 | 367 词(Polak–Schrijver 2019) | ≥368 |
| 8 维 cap set | 512 点(FunSearch 2023) | ≥513 |
| difference bases | 2.6390275(Tao 等，2025) | 更小 |
| 4×4 矩阵乘法 | 48 次乘法 | ≤47 |
| R(5,5) 下界 | 42 顶点 | 给出 43 顶点的二染色，使其不含单色 K5 |

## 四、风险与注意事项

1. 所有带钱的题目都是真正的开放问题。Epoch AI 的 68 题 Erdős 基准中，最强模型也只解出 2 题。
2. 付费平台都要求用户自己的钱包或 KYC,每次提交都要花钱。**未经用户确认，不提交、不付费、不公开。**
3. Lean 证明通过了，不代表语句忠实于原题;BrainChain 明确规定，利用形式化漏洞得到的证明不付钱。
4. 平台的规则细节中,BrainChain 和 Open Desk 读自其官方说明;Conjectures.io 与 Justin Sun Prize 来自二手指南,未核实。

## 五、"已解决但缺 Lean 证明"的空白题(2026-12-24)

erdosproblems 数据库中这类题有 132 道,但数据库更新滞后:

- 103 道已登记在 plby/lean-proofs 的索引里;
- 15 道未登记,但该仓库有对应文件且不含 `sorry`(4、67、207、360、380、591、599、633、721、822、910、941、1091、1164、1166);
- 14 道在 formal-conjectures 有 open 的 issue 或 PR(69、81、96、97、108、131、143、212、216、293、304、504、857、985)。

也就是说,**目前没有发现无人涉足的题**。这里只看了索引、文件和标题,没有编译那些证明,也没有检查 PR 是否完整。
后续变化见 `monitor/candidates.md`。
