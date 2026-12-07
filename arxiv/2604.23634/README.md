# On the Supremum of Singleton Ratios in Submodular Functions (`arXiv:2604.23634`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the Supremum of Singleton Ratios in Submodular Functions*
- **Author(s)**: Laszlo Csirmaz
- **Copyright**: Copyright © 2026 Laszlo Csirmaz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.23634 (`arXiv:2604.23634v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, extremal-margin conditions, constructions,
and Theorem 1 in `sdsf.tex` (`arXiv:2604.23634`), built on
shared polymatroid, polyhedral cone, Shannon entropy, and Hadamard determinant APIs from
`Mathlib`, `TauCeti`, and `PaperLib`.

- **Generality across $n \ge 2$**: In the preprint, the explicit entropic construction in the proof
  of Theorem 1 is written for ground-set sizes $n = 1 + k + 2^k$ ($k \ge 2$). The formalization
  proves the full inequality $\frac{n}{2 \log_2 n} \le \lambda_n < 2^{2^n}$ for every integer
  $n \ge 2$ by combining dummy-element monotonicity $\lambda_m \le \lambda_n$ ($1 \le m \le n$),
  a singleton witness for $n \in \{2, 3\}$, an explicit 4-element $\mathbb{F}_2$-entropic
  $a$-reduced witness showing $\lambda_4 \ge 2$ for $4 \le n \le 15$, and the $k \ge 3$ family
  for $n \ge 16$.
- **Section 4 remarks**: Section 4 (*Conclusions*) contains no formal theorem or lemma
  statements; it cites external enumerations for small $n$ ($\lambda_3 = 1$, $\lambda_4 = 2$,
  $\lambda_5 = 4$, $\lambda_6 \ge 9$) and formulates open asymptotic conjectures.

## Module Map

- [`PaperLib/Optimization/Combinatorial/PolymatroidCone.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Combinatorial/PolymatroidCone.lean):
  set-function conditional/mutual calculus (`setCond`, `setMut`, `setCondMut`), basic Shannon
  inequalities `(B1)`–`(B2)` (`IsBasicShannon`, `isPolymatroidFn_iff_isBasicShannon`), polyhedral
  polymatroid cone (`polymatroidCone`, Minkowski–Weyl finite generation and salience), and full
  rank characterization of active constraints on extremal rays of dual-finitely-generated cones.
- [`Papers/arxiv_2604_23634/Defs.lean`](Papers/arxiv_2604_23634/Defs.lean):
  base polytope bounding box (`baseBoundingBox`), singleton ratio (`singletonRatio`),
  $a$-independence (`IndepOf`) and $a$-reduction (`IsReduced`), supremum invariant `lambdaRatio`,
  ground-set invariance (`lambdaRatio_eq_sSup_of_card_eq`), monotonicity (`lambdaRatio_mono`),
  extremal-ray reduction, and maximal $a$-reduced decomposition (`exists_isReduced_decomp`,
  Lemma 2).
- [`Papers/arxiv_2604_23634/UpperBound.lean`](Papers/arxiv_2604_23634/UpperBound.lean):
  extremal attainment (`lambdaRatio_eq_max_extremalRayGen`), Cramer determinant identity on
  active `(B1)`–`(B2)` constraint submatrices, Hadamard upper bound, and $\lambda_n < 2^{2^n}$
  (`lambdaRatio_lt_two_pow_two_pow`).
- [`Papers/arxiv_2604_23634/LowerBound.lean`](Papers/arxiv_2604_23634/LowerBound.lean):
  extremal-margin conditions `(i)`–`(ii)` (`HasExtremalMargins`), Properties `(a)`–`(b)`,
  Lemma 3 (`condMut_ge_of_hasExtremalMargins`), $\mathbb{F}_2$-entropic construction (Property
  `(c)`, `exists_polymatroid_hasExtremalMargins`), 4-element lower bound (`two_le_lambdaRatio_four`),
  and $\frac{n}{2 \log_2 n} \le \lambda_n$ (`div_two_mul_logb_le_lambdaRatio`) for all $n \ge 2$.
- [`Papers/arxiv_2604_23634.lean`](Papers/arxiv_2604_23634/Umbrella.lean):
  public export umbrella and combined statement of Theorem 1 (`lambdaRatio_bounds`).
