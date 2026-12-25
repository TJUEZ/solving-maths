# Personal prize offers from mathematicians

Date: 2026-12-25. Nothing was sent, posted or claimed.

## Bottom line

**No prize was won, and nothing here is ready to claim.** The best-looking Zeilberger offers were checked in depth.
Three that still look open on his pages (Sucker's Bets and two on restricted permutations) already have public proofs.
One search for a $250 counterexample found nothing up to 1.5*10^12.

## Method

All 684 paper pages, 853 paper PDFs and 198 opinions on Doron Zeilberger's site were downloaded and searched for
"donate", "pledge", "dollars" and "prize". The full OEIS data (`oeis/oeisdata`) was searched the same way.
Sponsor pages, the [OEIS donor list](https://oeisf.org/donate/) and GitHub were then used to check status.

**Sponsor credibility: very good.** Zeilberger's donations appear by name on the OEIS Foundation's own list, and he
paid $1,000 in August 2026 for [several AI-assisted solutions](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/claude.html).
Claiming means emailing him a proof. No fee, wallet or account. Money goes to OEIS in the solver's name.

## Zeilberger offers not marked as settled on his pages

| Offer | Exact wording | Status found |
|---|---|---|
| [Sucker's Bets](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/suckerbets.html) ([arXiv:1710.10344](https://arxiv.org/abs/1710.10344)) | "We are offering to donate 100 dollars to the OEIS, in honor of the first prover of our conjecture." | **Already proved**, though his page does not say so: Even-Zohar, Lakrec and Tessler, [arXiv:2012.00742](https://arxiv.org/abs/2012.00742), Example 7. See below |
| [Restricted permutations](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/perms.html), Challenge 1 | "$100 to the OEIS in honor of the first prover or disprover": "Rigorously prove the recurrence conjectured in [KK] for the sequence a2,2(n)" (A189281) | **Proof already public** (Nov 2026), sponsor decision pending. See attempt 3 |
| Same paper, Challenge 2' | "Additional $100. Prove it rigorously": the recurrence for b2,2(n) (A110128) | **Proof already public** (Dec 2026). See attempt 3 |
| [Solid Young tableaux](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/ssyt.html) | $100 for a recurrence for shape (2,1,1)x{1..n}; $10 to prove there is none | Open. Kauers and Johansson excluded small recurrences; Padhi has partial work on the $10 part |
| [Unfair bets](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/litt.html) | "another $100 to the OEIS for a proof of this new challenge" | Proof [claimed on GitHub](https://github.com/1337isnot1337/solved-conjectures/issues/947), not acknowledged by the sponsor. Too late |
| [Somos-4](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/somos.html) | "donate $100 to the OEIS Foundation in honor of the first human (or machine) to answer" whether Somos-4 is a subsequence of a C-finite sequence | [Patel, Dec 2026](https://github.com/Kapersky1337/somos4-cfinite) answers the literal question (trivially yes) and proves natural versions. Zeilberger links it but mentions no donation |
| [Determinant](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/detconj.html) | $500 proof, $50 disproof | **Trap:** a disguised half of the Collatz problem, as his page admits |

Already settled or claimed: Geode numbers, Chomp, cylindric tableaux conjectures 1a-2b, RNA, World Cup scores,
holonomicity (Challenge 3), Stern, bins, partitions, core partitions, and others marked on his pages.

## Other sponsors

| Offer | Terms | Status |
|---|---|---|
| Zhi-Wei Sun, [A304081](https://oeis.org/A304081) | $2,500 proof, $250 first counterexample | Open; OEIS says checked to 2*10^10. **Attempted, see attempt 2** |
| Sun, A303656, A308734, A304522, A231201, A232174, A185636, A281976, A287616, A280356 | $100 to $3,500, mostly for proofs | Open in OEIS as of 24 Dec; all research level |
| Sun, A306477 (2-4-6-8) | 2,468 RMB for a counterexample | Disproved in 2026 (896315812331399) |
| Sun, A247824 | $500 for a proof | Second part disproved in October 2026 |
| Krizek, [A175079](https://oeis.org/A175079) | 100 litres of Pilsner Urquell for a(5) | Open, but needs a chain of enormous prime gaps |
| Conway, [A248380](https://oeis.org/A248380) and [A195264](https://oeis.org/A195264) | $1,000 | Sponsor died in 2020; unverified who would pay |

I did not check Sun's payment record.

## Attempt 1: Sucker's Bets (a correct proof, but not the first)

The claim: for random words with n copies each of 1, 2, 3, the three scaled "who beats whom" statistics converge
jointly to a normal law in which each pair has correlation -1/2.

- **Lean proof complete:** `personal/PZ_SuckerBets.lean`, theorem `SuckerBets.suckers_bets`. It compiles on 186 with
  no errors, and `#print axioms` shows only propext, Classical.choice, Quot.sound. It states the limit law directly;
  that this equals the paper's "c to 1" limit is a short covariance computation, not in Lean.
- **Exact check:** `personal/suckerbets_check.py`, n = 1 to 7, matches the published variance, covariance and counts.
- **Prior work rules it out.** The 2020 paper above names Zeilberger's conjecture and says the limit "follows from our
  formulation and Theorem 2.28". [arXiv:2310.17083](https://arxiv.org/abs/2310.17083) (2023), Theorem 5, gives a related
  general central limit theorem for random dice. I found these only after finishing the Lean proof.
- **Do not claim the $100 as first prover.** The Lean file is at most a new formalization; I did not search for others.

## Attempt 2: a counterexample to Sun's A304081 ($250)

The conjecture: every n > 7 is p + 2^k + (1 + n mod 2)*5^m with p an odd prime and the rest squarefree.

- **Result: no counterexample from 20,000,000,000 to 1,500,000,000,000.** This is numerical evidence, not a proof. With the
  bound quoted in OEIS it covers everything up to 1.5*10^12. Run: `personal/a304081_fast.cpp`, 24 threads, about 25 minutes.
- **Checks:** a separate slower program gives the same list of failures on four test ranges of a weakened problem
  (332, 15026, 0 and 11 failures). Counts match OEIS for n = 1 to 40, n = 9574899 and n = 6447154629.
- Stopped on instruction. The smallest number of representations rises slowly with n, so a counterexample further out
  is not excluded, but nothing suggests one is near.

## Attempt 3: restricted permutations (stopped at the prior-work check)

| Sequence | Earlier public proof |
|---|---|
| A189281 (Challenge 1) | [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/kauers-koutschan-recurrence): written proof plus Lean theorem `conjecture10`, for every n, committed 25 Nov 2026. It also claims the equivalent order-13 form. Its README says independent review and the sponsor's decision are pending. |
| A110128 (Challenge 2') | [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a110128.lean): 9,350-line Lean proof of Kauers's order-24 recurrence, for every n >= 1, merged 19 Dec 2026. A reviewer there also cites an earlier computer-assisted proof by Mapika, public on 1 Dec 2026. |

- I read the final theorems, and a text search of the A110128 file found no `sorry`, `native_decide` or `axiom`. **I compiled neither proof.**
- [Padhi (arXiv:2608.11290)](https://arxiv.org/abs/2608.11290) proves that some recurrence exists for each sequence, not these specific ones.
- OEIS and Zeilberger's page still present both recurrences as unproved, so neither is a reliable sign that an offer is open.
- No proof work was done, since a second proof would not earn "first prover".

## Best next targets

1. **Solid Young tableaux, $10 part:** prove the (2,1,1)x{1..n} sequence satisfies no recurrence. I found no complete proof. It
   needs the irrationality of a spherical-triangle exponent, which looks hard. The $100 part probably has no solution, because it
   asks for a recurrence that likely does not exist.
2. **Watch Zeilberger's page for new challenges.** Several 2026 ones fell to AI-assisted work, so speed matters.
3. **A304081 beyond 1.5*10^12:** cheap to resume (about 10^9 numbers per second on 24 threads), low odds.

**Lesson:** search GitHub (especially the two repositories above) and papers citing the source before any proof work.

## Unverified

- Whether Sun has paid any prize. Whether Zeilberger regards the three settled offers as closed: his pages do not say.
- Correctness of the third-party proofs. Offers by Stanley, Winkler, Gasarch and Rokicki were not searched individually.
