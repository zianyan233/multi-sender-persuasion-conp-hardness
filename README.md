# Verifying Nash equilibrium in multi-sender persuasion

[Preprint (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Source conjecture](TARGET.md) · [Adversarial review](REVIEW.md) · [Verification status](STATUS.md)

**Checking whether a supplied signaling profile is a Nash equilibrium is coNP-hard**, even with two senders, three receiver actions and binary sender utilities. This proves the conjecture at the end of §3.1 of [Hossain et al., ICML 2024](https://raw.githubusercontent.com/mlresearch/v235/main/assets/hossain24c/hossain24c.pdf#page=5). The hardness holds under every receiver tie rule. With a fixed priority order for ties, the two-sender problem is coNP-complete.

## The exact gain

Start from a positive one-in-three formula $F$ with $n\ge 1$ variables and $m$ triples. Put $K=n+m$ and $D=5n+7m/3+3$. In the constructed game the supplied profile gives sender 1 exactly $K/D$ and sender 2 its maximum possible payoff. Sender 1's best response has value

$$
\max_p U_1(p,q) = \frac{K+\mathbf 1\{F\text{ is satisfiable}\}}{D}.
$$

The second sender's labels test the first sender's probabilities. For a fixed first signal, at most one of two tests per variable can score. Scoring every available point forces the probabilities into two disjoint intervals that encode an exact-one assignment. The supplied profile already scores every available point except the bonus. Splitting the reference state across signals only averages their scores, so fractional deviations cannot evade the bound.

The paper also gives hardness for every positive local radius and a separate construction with a uniform prior and opposing senders.

## Verification

[Lean 4.33.1 with Mathlib](lean/Persuasion.lean) proves `Persuasion.equilibrium_iff` from finite formulas and real stochastic matrices. The [build log](lean/build.log) records the [axiom audit](lean/Audit.lean) of 16 declarations. The complexity accounting, local extension, randomized receiver tie argument, alternative reduction and coNP membership proof are in the paper.

The [Python replay](verification/verify.py) uses exact fractions. It checks the clause encoding, the closed intervals, 325 small formulas, the examples in the paper and 255 formulas for the opposing-sender construction. See the [expected output](verify.log).

Run from the repository root with Python 3.10 or later, Lean via elan, and pdfLaTeX. On a fresh checkout, populate the Mathlib cache once. The wrapper runs commands inside `lean/` and serializes them with the sprint build lock.

```sh
python3 -I verification/verify.py | diff -u verify.log -
./lean/locked lake exe cache get Mathlib.Data.Real.Basic \
  Mathlib.Algebra.Order.BigOperators.Group.Finset \
  Mathlib.Algebra.BigOperators.Group.Finset.Piecewise \
  Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Fintype.Sum \
  Mathlib.Data.Fintype.BigOperators Mathlib.Data.Fintype.Option \
  Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum \
  Mathlib.Tactic.Positivity Mathlib.Tactic.Ring
./lean/check.sh
(cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)
```

Yuanhongde Wang (zianyan233), December 2026. Independent preprint. AI assistance was used for research, drafting, formalization and internal review. No external peer review is claimed.
