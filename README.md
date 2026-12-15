# Verifying Nash equilibrium in multi-sender persuasion

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25226399.svg)](https://doi.org/10.5281/zenodo.25226399)

**Yuanhongde Wang** · [ORCID](https://orcid.org/0009-0002-0915-1481) · Independent AI-assisted preprint

[Preprint (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Source conjecture](TARGET.md) · [Adversarial review](REVIEW.md) · [Verification status](STATUS.md)

**Checking whether a supplied signaling profile is a Nash equilibrium is coNP-hard**, even with two senders, three receiver actions and binary sender utilities. This proves the conjecture at the end of §3.1 of [Hossain et al., ICML 2024](https://raw.githubusercontent.com/mlresearch/v235/main/assets/hossain24c/hossain24c.pdf#page=5). The hardness holds under every best-response tie rule for the receiver, with conditionally independent signals and arbitrary real stochastic deviations. With a fixed priority order for ties, the two-sender problem is coNP-complete.

## The exact gain

Start from a positive one-in-three formula $F$ with $n\ge 1$ variables and $m$ triples. Put $K=n+m$ and $D=5n+7m/3+3$. In the constructed game the supplied profile gives sender 1 exactly $K/D$ and sender 2 its maximum possible payoff. Sender 1's best response has value

$$
\max_p U_1(p,q) = \frac{K+\mathbf 1\{F\text{ is satisfiable}\}}{D}.
$$

The second sender's labels test the first sender's probabilities. For a fixed first signal, at most one of two tests per variable can score. Scoring every available point forces the probabilities into two disjoint intervals that encode an exact-one assignment. The supplied profile already scores every available point except the bonus. Splitting the reference state across signals only averages their scores, so fractional deviations cannot evade the bound.

The paper also gives hardness for every positive local radius and a separate construction with a uniform prior and opposing senders.

## Verification

Lean 4.33.1 checks the exact-one reduction and Nash equivalence over real policies for a pure best-action selector. Complexity, mixed ties, local deviations, the alternative construction and membership are proved on paper. Sixteen axiom reports use only standard axioms.

[Lean source](lean/Persuasion.lean) · [Axiom report](lean/axioms.log) · [Exact checks](verification/verify.py) · [Recorded output](verification/verify.log) · [Scope and reproduction](STATUS.md)

AI tools assisted research, writing, formalization and internal review. This is not external peer review. [Citation](CITATION.cff) · [License](LICENSE)
