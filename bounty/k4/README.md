# Kimberling problem 4, "A Hard Count": the general form is false (2026-12-25)

[Problem page](https://faculty.evansville.edu/ck6/integer/unsolved.html), $100 (donated to the OEIS in the solver's name). Nothing has been sent; no one outside has reviewed this.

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

**Lean.** [lean436/KimberlingHardCount.lean](../../lean436/KimberlingHardCount.lean), theorems `general_form_false` and `mem_iff`.
Compiled on 186 (Lean 4.36.0); axioms propext, Classical.choice, Quot.sound; no `sorry` or `native_decide`.

## What this does not settle

- **The special case (start from one 1) is still open.** In our run of 6,000 stages every integer below 158,421 had appeared.
- **Reading of the general form.** The page says "instead of starting with one 1, start with" the array. We read it as: the page holds a(i) copies
  of b(i). That makes the special case the array 1 over 1, as the text requires. If instead the array itself is the only thing on the page,
  our start does not apply, and that version is open for us: about 71 million random starts all wrote every number up to 81 within 60 stages.
  (Under that reading, 1 over 1 would not give Kimberling's special case.)

## More starts

There is a family of such orbits. For p >= 0 the numbers written are 1, 3, ..., 2p+1, 2p+2, 2p+4, 2p+6, ... and the p+1 odd labels can share their counts
in any order. For p = 1 (8, 6, 3, 1 copies of 1, 3, 4, 6), the number 2 is never written. `back.py` checked 178 steps of this for p <= 3; only p = 0 is proved.

## Prior work

Crux Mathematicorum 24 (1998) 426 poses the special case; 25 (1999), no. 8, reports that no solver could settle it.
No earlier answer to the general form was found in: OEIS A051120, A055168, A055191, A217760; GitHub code, repositories and issues; Palomar; web search.
`vibemathing/problem-kimberling-4` is an empty template. lefttosolve2/open-math-agents has a reduction (A055171, PR #114876) for a related variant.

## Files

`verify.py` simulates the page literally and reproduces Kimberling's rows; `states.cpp` and `back.py` search page contents; `literal.cpp` searches the other reading.
