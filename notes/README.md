# Working notes

The notes kept while the proof was found and checked: every run, what failed and why, and the
reviews. The paper ([`../paper/`](../paper/)) is the argument in order; these are the record
behind it. Commands in them run from [`../code/`](../code/), and module paths such as
`friedman/ctx_ops.py` are relative to it.

| File | What |
|:--|:--|
| [density.md](density.md) | the whole story: Brand's counting lemma, bases 5 to 9, the base-10 proof (contexts and a second moment), every run with its numbers, the bugs found on the way, what is still open |
| [operators.md](operators.md) | a self-contained definition of the family of layouts that the base-10 proof counts, and proofs that the two operators count what they should |
| [review_b10.md](review_b10.md) | the base-10 proof written for an outside reviewer, with the checks a reviewer could run |
| [referee_report_1.md](referee_report_1.md) | an adversarial referee report on the base-10 proof (8 November 2026); `density.md` says how each point was closed |
| [base8_counts.md](base8_counts.md) | how the base-8 counts (`Base8Counts`) were proved in Lean: what they claim, the size of the data, measured kernel times |
| [literature.md](literature.md) | the literature on Friedman numbers and their density |

They were written before the Lean proof ([`../OrderlyFriedman/`](../OrderlyFriedman/)). Where
they say a step is checked only by the computation or by hand, the Lean proof may now check it
(the top-level README lists what Lean proves and what it takes as hypotheses).
