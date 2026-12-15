STATUS: SOLVED

# Equilibrium verification in multi-sender persuasion

The [ICML 2024 conjecture](TARGET.md) holds. The [paper](paper/main.pdf) gives a polynomial-time many-one reduction mapping positive one-in-three UNSAT to Nash equilibrium of a supplied rational profile. With two senders, three receiver actions and binary sender utilities, the maximum unilateral gain is zero for an unsatisfiable formula and $1/(5n+7m/3+3)$ otherwise. The reduction is independent of receiver tie-breaking. For a fixed priority order, verification with a fixed number of senders is in coNP.

## Verification record

- [Lean source](lean/Persuasion.lean) proves the reduction's mathematical equivalence for arbitrary finite variable and clause types with a distinguished variable. It constructs the tester, checks the prior and stochastic rows, and quantifies over real unilateral deviations and pure optimizing receiver selectors. Expected utilities are scaled by a positive common denominator. The main theorem is `Persuasion.equilibrium_iff`.
- [Build and audit](lean/build.log) passed with Lean and Mathlib v4.33.1 under `/tmp/math-sprint-lean-build.lock`. Zero errors and zero proof placeholders. All 16 declarations queried with `#print axioms` use only `propext`, `Classical.choice` and `Quot.sound`.
- [Exact replay](verification/verify.py) passed with [recorded output](verification/verify.log). The replay covers both reductions and both worked examples. [Internal review](REVIEW.md) addresses ties, fractional deviations, the second sender, locality and the complexity upper bound.
- The [five-page preprint](paper/main.tex) supplies the 3-SAT encoding, size and complexity arguments, randomized receiver tie extension, local result, independent opposing-sender construction and coNP membership. Those parts are outside the Lean theorem.

The [selection record](TARGET.md) describes the literature and overlap checks. No previous solution was located. This is an independent preprint without a priority or external peer-review guarantee. All files remain local.
