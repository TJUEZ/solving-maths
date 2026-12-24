# Math bounties: verified rules, realistic targets, and what was attempted

Date: 2026-12-24. Reading only: no account, wallet, payment, submission, issue or comment was made.

## Bottom line

**No prized problem was won, and no prized Lean target looks realistically winnable today.**

- The Justin Sun Prize lead is real, and the "formaliser share for old results" claim is true. But every
  "solved, no Lean proof" problem in its list that is within reach already has earlier public proofs or claims.
- BrainChain, Open Desk, Swarm Tips and the Erdős prizes offer genuinely open problems (or worthless side
  statements), not unformalised solved ones.
- The most tractable leftover was a small elementary problem of Clark Kimberling. It was attempted by computer
  search. The result is negative evidence only: no proof and no counterexample.
- **The Erdős 834 proof already in this repo is a Justin Sun Prize problem (JSP-000690), but it is too late.**
  51 issues and PRs were filed for it from 16 September on, and priority goes to the earliest public proof.

## 1. Justin Sun Prize (JSP)

Primary sources: [rules V1.2, 16 Nov 2026](https://www.hejustinsun.com/prize/rules) ·
[FAQ](https://www.hejustinsun.com/prize/faq) ·
[award process](https://github.com/TheJustinSunPrize/awards/blob/main/docs/award-process.md) ·
[contributing](https://github.com/TheJustinSunPrize/awards/blob/main/CONTRIBUTING.md) ·
[MathDB pilot rules](https://github.com/TheJustinSunPrize/awards/blob/main/docs/award-process-mathdb.md) ·
[award register](https://github.com/TheJustinSunPrize/awards/blob/main/awards/README.md)

| Question | Verified answer |
|---|---|
| Cost | No fee appears in the rules, FAQ or process. The operator covers network fees (FAQ Q16). |
| Pre-2026 results | FAQ Q3: a solution finished before 2026-01-01 earns no solver money, but a Lean formalisation finished **after** that date "remains eligible for evaluation". **Claim confirmed.** |
| Split | Rules §5: solver 70%, Lean formaliser 30%, or 100% if the same person does both. The 50-problem MathDB pilot uses 50/30/20 (solution/Lean/exposition). |
| Amount | Only Tier I (Pinnacle) is fixed: $1,000,000. Tiers II–V are set by a committee **after** review, with the criteria kept internal. No amount was found for any actual award. |
| What counts | Only a complete proof of the original problem. No special cases, extra assumptions, `sorry` or added axioms (CONTRIBUTING, FAQ Q2). The mathematical solution must be identified too. |
| Do earlier proofs disqualify? | **In effect yes.** Only the first formaliser is paid. Priority is the earliest complete proof with verifiable public history, not the PR date. A proof that never entered the prize still counts: JSP-000697 was suspended over an earlier third-party repo and reinstated only when that proof turned out to be incomplete ([#447](https://github.com/TheJustinSunPrize/awards/issues/447)). |
| Copying | Registering someone else's proof is rejected; thousands of such PRs were closed. |
| Identity | KYC is mandatory (rules §2.6), plus an identity email. A public GitHub repo, and a contact email shown publicly in the claim issue, are needed. |
| Countries | Open regardless of nationality. Payment can be suspended for compliance or legal reasons (FAQ Q21). No country list is published. The user must check whether receiving crypto is lawful and practical where they live. |
| Payment | Crypto only: USDT (TRC-20) or USDC (ERC-20), after a merged PR, a claim issue, a 14-day public review and written confirmation. |
| Deadline | None found. Hong Kong law and HKIAC arbitration apply; the operator may amend the rules at any time. |

**Track record (GitHub, 2026-12-24).** 567 PRs open, 4,677 closed unmerged, 53 merged. Most recent merges are the
maintainers' own documentation. The register has 13 award rows, 7 of them for Lean. Maintainers were still
replying on 23 December.

**Has anyone been paid? Not verified.** The register, the claim issues I read and the press releases name
winners. None shows an amount, a transaction or a recipient confirming receipt. Closed claims say remaining
payment matters "will continue through the official email channel".

**Payer credibility.** The process looks genuine: named mathematicians were awarded, there is no fee, and
technical reviews are real. The concerns are undisclosed amounts, wide operator discretion, mass closures
(some admitted in December to be false positives) and a crypto-industry sponsor using the prize for publicity.

**Is there a free target?** The catalogue has 1,072 problems. 292 are "Solved" with "Lean proof: No".
- 291 of the 292 already have at least one issue or PR. The exception, JSP-001058 (Hilbert 16 bounds), is far out of reach.
- Matching by Erdős number (inferred from PR titles, so approximate) against the plby index and the Palomar dump left 32 entries.
  These are deep (modularity theorem, moving sofa, Erdős discrepancy), already claimed, or proved in files the index misses.
- I did not check every existing proof for completeness. A gap like the one in JSP-000697 could exist, but finding one
  means auditing other people's proofs problem by problem.

## 2. Other payers

| Platform | Verified facts | Verdict |
|---|---|---|
| [BrainChain](https://usebrainchain.com/problems.txt) | 264 Lean problems plus 5 records. 1 USDC per Lean proof and 0.25 per record answer, **paid whatever the verdict**. 7-day objection window. Prior publication or a misencoded statement earns nothing. It can withdraw a bounty before acceptance. Not payable to sanctioned persons. | Rules are clear, but no bounty is claimed yet, so there is no payout history. Its contracts are unaudited by its own statement. |
| BrainChain: stale entries | Palomar already lists proofs under the exact names of `erdos_398`, `erdos_324`, `buchi_problem`, `tarski_exponential_function_problem` and `green_69`, all still shown open. | **Not claimable**: published elsewhere first. I did not check those proofs. Do not pay to submit them. |
| [Open Desk / 1proof.site](https://www.1proof.site/problems?prize=1&sort=prize) | Pays nothing itself: prizes are "offered by the people who posted them, not held here". 0 solved. | **Misleading labels.** Side facts such as h(1) = 1 for Erdős 18 are tagged "$250". That prize is for the main problem; proving the side fact earns nothing. |
| [Swarm Tips](https://swarm.tips/bounties/) | 5 open tasks, 0.33 SOL in total (0.06–0.075 each), no gas in open competition. The site reports 9 settled on-chain (I did not check the chain). | Tiny sums for research-level open problems. Needs a Solana wallet. |
| [Lean Client](https://proofs.leanclient.app/bounties) | Its public API shows 88 bounties. All 3 open ones are on **devnet** (test money). The 7 mainnet ones are closed. | Nothing to win now. Worth re-checking: these are program-verification tasks, not open maths. |
| [Left to Solve](https://lefttosolve.com/join) | "None is paid here." | No money. |
| Conjectures.io | Returned error 522 again. Second-hand: 0.25 τ per attempt, paid in a subnet token. | Unverified, with an upfront cost. |
| [Prize Problem Ledger](https://prizeproblems.org/) | An index only, last checked July 2026. Several entries are out of date. | Useful for leads; always check the sponsor. |
| Erdős prizes ([FAQ](https://www.erdosproblems.com/faq)) | Paid by the Combinatorics Foundation (Steve Butler), only after the solution appears in a reputable journal, with documents showing Erdős offered that amount. The website itself pays nothing. | Credible, but the prizes are for solving the open problems, not for formalising known results. |
| [Shallit](https://cs.uwaterloo.ca/~shallit/talks.html) | £10–£200 offers from a 2014 talk; he records paying €25 in 2015. Several were solved in 2026 with LLM help, including no. 8 (£100). | Credible payer. No. 9 (£50) is [actively worked on and still open](https://github.com/zianyan233/shallit-morphic-hankel). |
| [Let's Prove Goldbach](https://www.dimostriamogoldbach.it/en/prizes/) | Both remaining prizes say "no more solutions accepted". | Closed. |
| [Kimberling](https://faculty.evansville.edu/ck6/integer/unsolved.html) | $20–$300, many marked paid, no fee. **Since 2025 the reward is a donation to OEIS in the solver's name, not cash.** | Credible, but no money reaches the user. |

No platform above asked for a large upfront payment or private keys. The only pay-to-enter ones are BrainChain and Conjectures.io.

## 3. Ranking of what is left

| Rank | Target | Reward | Cost | Prior work | Difficulty |
|---|---|---|---|---|---|
| 1 | Kimberling 13(3), 13(4) | $25 proof / $20 counterexample each, as an OEIS donation | free | none found | elementary to state; behaviour looks chaotic. **Attempted** |
| 2 | JSP: first formalisation of a *newly* solved problem | 30%, amount unknown | free + KYC | must be the first public proof | depends on speed; competitors file daily |
| 3 | JSP: problem whose existing proofs miss part of the question | 30%, amount unknown | free + KYC | needs a proof-by-proof audit | medium to hard |
| 4 | Shallit no. 9 | £50 | free | orders up to 512 proved in Lean by others | hard, open |
| 5 | BrainChain Lean problems | 100–1,000 USDC | 1 USDC per try | open problems | research level |

## 4. What was attempted: Kimberling problem 13, parts (3) and (4)

The sequence starts at 1. It steps down by the smallest unused amount that lands on an unused positive number;
if it cannot, it steps up by the smallest unused amount that works. The claims say that after a positive step
another positive step comes within three steps, and likewise for negative steps. A counterexample to either
needs three equal signs in a row.

- **Search:** `kimberling13_search.cpp`, run on server 186. For the first **100,000,000 terms** no three equal signs in a row occur, so both claims hold that far (log: `kimberling13_1e8.log`).
- **Checks:** a separate simple Python version matches all 1,000 published terms of OEIS A131388 and A131389.
  It gives the same qualitative result to 100,000 terms.
- **Why no proof:** pairs of equal signs keep appearing, at irregular intervals. In the first 4 million terms, after
  two rises in a row the number of available downward moves was always at least about 2% of the index. That suggests
  (4) is true, but I found no invariant that forces it. For (3) I found no useful structure.
- **Wording:** Kimberling's page does not say outright that the landing point must be positive. I used the OEIS rule, which
  reproduces the terms he lists.

**Status: unresolved. There is nothing to submit, and no Lean file was written.**

## 5. What the human would have to do to claim

- **JSP:** publish the proof in their own public GitHub repo, open a PR, wait for a merge, open a claim issue with a public
  email, send the identity email, pass KYC, wait 14 days, confirm in writing, and give a USDT or USDC address.
  Publishing early matters, because priority follows public history. AI help is allowed, but the payee must be a person or legal entity.
- **BrainChain:** a Base wallet holding USDC, 1 USDC per attempt, and **no publication beforehand**. This conflicts
  with JSP's publish-first incentive, so choose one venue per problem.
- **Kimberling, Shallit:** email a proof. No wallet or KYC is mentioned on their pages.

## 6. Still unverified

- Whether any JSP award has been paid, and how much any tier II–V award is worth.
- Conjectures.io's current rules (site down).
- The correctness of the third-party proofs mentioned here; none was compiled.

## 7. Suggestion

For money, watch for problems that become *newly* solved on paper and formalise one quickly, publishing at once.
Otherwise the free upstream targets in `mined/` remain the better use of effort: they earn credit, not cash.
