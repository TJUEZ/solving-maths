# Report 14 (2027-01-02)

## State at the start

- `git pull` failed (github.com:443 connect timeout); the GitHub API showed origin/main = c49aad1, the same as local, so nothing was missed.
- `monitor/monitor.py`: no status changes (one "Lean link added" entry: Erdős 324); 122 solved-without-Lean Erdős problems, all touched by others; 0 candidates.
- Palomar, our Erdős 644 submission `6ausxvs0x9eg`: the editorial review ran on 2027-01-02 06:47 UTC and the status is now `review-ready`.
  An event at 11:51 UTC says "The submitter asked for this result to be registered". That was not done in this run. Presumably the owner did it in another session.
- Our upstream threads #13304, #13336 and #13034 have no replies. PR #13342 (Ballantine–Beck–Merca) has only the CLA bot comment: **the CLA is not signed yet**,
  so upstream cannot review the PR until the owner signs it.
- Upstream formal-conjectures: 29 commits after 374e25f3 (2027-01-01 12:26–17:30 UTC, head 8f887c20). All add new files and every new statement is
  `research open`: 26 MathOverflow questions, Kourovka 20.78 and 20.93, and Hadwiger's covering conjecture.

## Category choice

Kimberling (a): still no new idea (runs of 12-26 and 12-31), so this run used (b)/(c). There were no new `research solved` statements, so the new
`research open` questions were screened for any that a computer search could settle. open-math-agents already has `proofs/mo-320470.lean` and
`proofs/mo-431075.lean` (not checked against upstream). None of the 26 questions has an answer on MathOverflow.

## MathOverflow 393461: the answer is "no", but others settled it first

Question: does every highly composite number n (more divisors than every smaller number) have a larger aliquot sum σ(n) − n than every smaller number?

Our search ([s393461/hr.py](s393461/hr.py), about 1 minute) enumerated the 726,662 numbers up to 10³⁰ whose prime exponents do not increase.
All highly composite numbers are of this form, and they are exactly the divisor-count records in that list. It found

| | number | divisors | aliquot sum |
|---|---|---|---|
| N (highly composite, OEIS A002182 term 278) | 63958700287529729226024480000 = 2⁸3⁴5⁴7²11²·13⋯59 | 8294400 | 400309163524247673159703008000 |
| M < N | 63842411741552402445613526400 = 2⁷3⁶5²7²11·13⋯61 | 8257536 | 400838304098896091870152233600 |

[s393461/verify.py](s393461/verify.py) rechecks the factorizations and the two sums with separate code.

**Prior work (found immediately afterwards, so this is not ours):**
- dsouvage/aliquot-record-lean (created 2027-01-02 04:17 UTC, about 7 hours earlier) has a full Lean proof with exactly this pair, a Palomar submission
  and upstream issue [#13421](https://github.com/google-deepmind/formal-conjectures/issues/13421) ("pending Palomar submission for a negative answer").
- OEIS [A181309](https://oeis.org/A181309) (T. D. Noe, 2010) lists highly composite numbers that are not highly abundant: 1084045767585249647898720000 and N.
  Any of them gives a counterexample (σ(m) ≥ σ(n) with m < n implies σ(m) − m > σ(n) − n). Alaoglu and Erdős (1944) already remark that only finitely many
  highly abundant numbers are highly composite, so all large highly composite numbers fail.
- Our search missed the smaller term 1084045767585249647898720000 because its witness m evidently does not have non-increasing exponents (our search only tried such m).

Nothing to formalize. Lesson, already a rule in the README: search OEIS for the numbers a search produces and run the GitHub code search **before** reporting.

## The other new statements (screened, nothing attempted)

Infinitude or density questions (152946, 211283, 241732, 245115, 338415, 338528, 368446, 368734, 376015, 382991, 396438), Goldbach-type questions
(269814, 437635, 443850), irrationality (311485, 519872), deep structure (334853 elliptic-curve ranks, 484846 j-function, 518284, 518352, 519977,
Kourovka 20.78 and 20.93, Hadwiger covering) and 450685 (MathOverflow comment: no solution below 10⁷). The remaining number-theory files (320470 Sun's
Legendre-symbol determinants; 431075) already have open-math-agents files. 490792 (n⁶ + 6ⁿ composite for odd n) was not looked at in detail.
