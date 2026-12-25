# Kimberling problem 13, parts (3) and (4): a fast simulator, and why a general proof cannot work (2026-12-26)

[Problem page](https://faculty.evansville.edu/ck6/integer/unsolved.html), $25 for a proof or $20 for a counterexample of each part (donated to the OEIS).
**Both parts are still open. There is nothing to submit.**

(3) says the sequence never falls three times in a row. (4) says it never rises three times in a row.

## Results

1. **No counterexample in the first 23.8 billion terms** (`fast.cpp`). The longest earlier searches we know of are 200 million terms
   (someone else's) and 100 million (ours). This is numerical evidence, not a proof.
2. **Both statements are false for some other finite starts, even late in the run.** `starts.jsonl` holds four starts: finite sets of
   already visited positions, used falls and used rises, plus a current position. The same rule run from them gives

   | start in file | last run of three | step |
   |---|---|---|
   | 1 | three falls | 25,210 |
   | 2 | three falls | 25,520 |
   | 3 | three falls | 25,887 |
   | 4 | three rises | 16,861 |

   `check.py`, a plain Python program written separately, confirms all four (it numbers the last one 16,862).
   So a proof for the real sequence must use something special about its start. An argument that works for every start,
   possibly after an initial stretch, has to handle these cases, and "after the first few thousand steps" is not enough.

## How often it happens from random starts

- Three falls: 45,595 random starts, each run for up to 10^6 steps. In 739 of them the last triple came after step 1,000. The number of runs
  whose last triple falls in [2^i, 2^(i+1)) stays between 53 and 90 for i = 10..19, about 0.16% per doubling, with no sign of dying out.
- Three rises: 706,914 random starts, 60,000 steps each. In 5 the last triple came after step 1,000.

**A near miss for (3).** A third fall needs (x - low)/ln > 1 after two falls (low = smallest unvisited number, ln = smallest unused fall).
Beyond the first 1,000 terms, the largest value had been 0.6441 (k = 273,582). At k = 17,728,743,589 it is 1.3121, the only value above 0.9, yet no
third fall was available and the walk rose. So this ratio staying below 1 cannot be the reason for (3).

**Guess, not a theorem:** if the real sequence behaves like a random start, (3) is probably false, but the first counterexample would be expected
only after several hundred doublings, near 10^200 terms. (4) would fail much later still. No direct search reaches that.

## Why the simulator is fast

The sequence mostly alternates one fall, one rise. Runs of two are rare: 1,268 double rises and 1,265 double falls in 5 billion terms.
Nearly all searching passes through regions where every position is visited or every step is used. `fast.cpp` keeps bitmaps with summary
levels ("this whole word is full") and jumps over such regions. It needed about one probe per term up to 18 billion terms, where the older programs scanned a length that grows
with the number of terms. 20 million terms take 0.7 s, 5 billion take 342 s and about 4.4 GB.

The longest run was set to 30 billion terms (26 GB). It became much slower after about 23 billion terms, for a reason we did not look into, and we stopped it
after 97 minutes, at term 23,882,867,626 or a little later. The program reports a counterexample at once; it had reported none.

Checks: the list of double rises and falls in the first 999,000 terms is identical to that of a naive C++ program, and the known maximum
(y - low)/ln = 2.9591 at the same place (k about 296,600) is reproduced.

## Ideas that failed

- **Prove (4) from "x2 - low exceeds every fall used so far".** After a double rise to x2 the walk could then fall straight to low, the smallest
  unvisited number. It held at every double rise from 1,000 to 10^8 terms (ratio at least 1.13), but fails for random starts (ratio down to 0.56).
- **Margins.** After a double rise the number of available falls was at least 1.9% of k for k > 1,000 in 23.8 billion terms. For random starts it reaches 0.
- **Jump ahead by compressing the state.** The compressed size of the bitmaps grows almost as fast as the number of terms
  (about 2 kB at 10^5, 570 kB at 3.3*10^7), so the state has no short description that we can see.

## Parts (1) and (2)

Not attempted. Others are ahead: `lefttosolve2/open-math-agents`, `reductions/oeis-a131389.R1.lean`, says it proves that every negative integer occurs
as a difference (we read the summary, we did not compile it). Coverage by positive differences and by positions is still open there.
See also 1337isnot1337/solved-conjectures#217. We found no earlier report of late triples from other starts, or of a search beyond 200 million terms.

## Files

`fast.cpp N 1.75` main search (second number: array size per term) · `rnd.cpp` random starts, runs of three · `av.cpp` random starts, margins after
double rises · `init.cpp` prints a random start by seed · `check.py starts.jsonl` independent check · `comp.cpp` dumps the state for the compression test
