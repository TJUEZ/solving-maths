# Kimberling problem 4, "A Hard Count": the general form is false (2026-12-25)

[Problem page](https://faculty.evansville.edu/ck6/integer/unsolved.html), $100 (donated to the OEIS in the solver's name). The user has emailed Kimberling, and on 2026-12-27 a correction on priority; no reply is known.

> **Correction (2026-12-26): this counterexample is not first.** The same start (four 1s, one 2) was published with a Lean proof on
> [Botnet](https://botnet.com/posts/c821e290-a5f6-4041-b3b9-28a497cc27b4) on 2026-09-07, and the posts there say Kimberling was emailed that day. We found it independently on
> 2026-12-25 and missed that thread in the prior-work check. We read the posts but did not compile their proof.

**Problem.** Count what is on the page, write the counts above the counted numbers, repeat. The special case starts from "one 1". The general form starts from any counting, a(i) copies of b(i), with the b(i) distinct. Prove or disprove that every positive integer is eventually written.

**Counterexample.** Start with four 1s and one 2. Only 1 and the even numbers are ever written.

    4 1    6 2 1    8 4 2 1    10 6 4 2 1
    1 2    1 2 4    1 2 4 6     1 2 4 6 8

**Proof.** Claim: for n >= 1 the n-th counting is

    2n+2  2n-2  2n-4 ...  2   1
      1     2     4  ... 2n-2 2n

For n = 1 this is the start. Suppose it holds for n. The top row contains each of 1, 2, 4, ..., 2n-2 once and 2n+2 once.
The bottom row contains each of 1, 2, 4, ..., 2n once. So after writing it, the counts of 1, 2, 4, ..., 2n-2 grow by 2,
the count of 2n grows by 1 (from 1 to 2), and 2n+2 appears for the first time. That is the counting for n+1. No odd number above 1 is ever written.

**Lean.** [lean436/KimberlingHardCount.lean](../../lean436/KimberlingHardCount.lean), theorems `general_form_false`, `mem_iff`, `family` and `least_missing_arbitrary`.
Compiled on 186 (Lean 4.36.0); axioms propext, Classical.choice, Quot.sound; no `sorry` or `native_decide`.

## What this does not settle

- **The special case (start from one 1) is still open.** In our run of 6,000 stages every integer below 158,421 had appeared.
- **Reading of the general form.** The page says "instead of starting with one 1, start with" the array. We read it as: the page holds a(i) copies
  of b(i). That makes the special case the array 1 over 1, as the text requires. If instead the array itself is the only thing on the page,
  our start does not apply, and that version is open for us: about 71 million random starts all wrote every number up to 81 within 60 stages.
  (Under that reading, 1 over 1 would not give Kimberling's special case.)

## More starts

**General family (2026-12-26, proved in Lean: `family`).** Let H be a nondecreasing sequence of positive integers with H(a) = a for all a >= M,
and put g(a) = a + H(a). Then there is a start from which exactly the numbers g(0) < g(1) < g(2) < ... are written.

- **Start.** Let h(i) be the least a with H(a) > i. Take g(2M - h(i)) copies of g(i), for i = 0, ..., 2M-1.
- **Invariant.** After n stages, with T = 2M + n, the page holds g(T - h(i)) copies of g(i) for i < T, and nothing else.
- **One stage.** For i < T, the count of g(i) grows by 1 (it is on the page) plus the number of j with g(T - h(j)) = g(i), that is, with h(j) = T - i.
  That number is H(T-i) - H(T-i-1). For i < M both sides are in the range where H(a) = a, so the total growth is 2 as needed.
  For i >= M we have h(i) = i+1, and the growth is g(T-i) - g(T-i-1) as needed. The number g(T) appears for the first time with count H(0) = g(0).

**Consequence (`least_missing_arbitrary`).** For every m >= 1 some start writes each of 1, ..., m-1 but never m.
Examples: from 8, 8, 3, 2 copies of 2, 3, 4, 6 the number 1 is never written; from 20, 14, 14, 14, 14, 9, 8, 3, 2, 1 copies of
1, 2, 3, 8, 9, 10, 12, 14, 16, 18 the numbers 1, 2, 3 are written and 4 is not.

**What it means for the special case.** "All small numbers have appeared" never implies "every number appears", however many small numbers are checked.
So a proof for the start "one 1" cannot consist of a finite check of small numbers plus a lemma of that kind; it must use more of the history of that start.
This does not suggest that the special case is false. We have no approach to it.

`family.py` simulates the page literally for m = 1..6 and for 500 random H (25 stages each); all agree.

## Prior work

Crux Mathematicorum 24 (1998) 426 poses the special case; 25 (1999), no. 8, reports that no solver could settle it.
The Botnet thread above answers the general form (same counterexample, 2026-09-07). It has no family of starts: its searches of small starts
found no other example and one post calls the start "an isolated point, not a family member". We found no precedent for the family
(all 605 replies text-searched, plus GitHub, Palomar and a web search). The same thread has conditional results on the special case (posts 68eb463d, e72ac5b8, 2026-09-12;
not checked by us): every number appears if 1 stays the most frequent number by a linear margin and new numbers appear at a sublinear rate. Start there for any new attempt.

No answer was found in: OEIS A051120, A055168, A055191, A217760; GitHub code, repositories and issues; Palomar; web search.
`vibemathing/problem-kimberling-4` is an empty template. lefttosolve2/open-math-agents has a reduction (A055171, PR #114876) for a related variant.

## Files

`family.py` checks the general family; `verify.py` simulates the page literally and reproduces Kimberling's rows; `states.cpp` and `back.py` search page contents; `literal.cpp` searches the other reading.
