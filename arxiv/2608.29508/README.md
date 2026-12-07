# Generalized Hamming Weights of AJ-Gorenstein One-Point Codes (`arXiv:2608.29508v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of `arXiv:2608.29508v1`, verified with
zero `sorry`s and zero custom axioms under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Generalized Hamming Weights of AJ-Gorenstein One-Point Codes*
- **Author(s)**: Eliseo Sarmiento-Rosales, José Alberto Guzmán-Vega, Juan Carlos Jiménez-Cervantes
- **Copyright**: Copyright © 2026 Eliseo Sarmiento-Rosales, José Alberto Guzmán-Vega, Juan Carlos Jiménez-Cervantes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.29508 (`arXiv:2608.29508v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, and corollary across Sections 2–7 of the compiled
manuscript (`gHwAJG1pc.tex`, `arXiv:2608.29508v1`) is formalized on
canonical `Mathlib`, `TauCeti`, and `PaperLib` algebraic function field, Riemann–Roch,
Weierstrass semigroup, higher gonality, Goppa evaluation code, and generalized Hamming
weight/coweight carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Section 8 and Appendix A contain narrative concluding remarks and a worked numerical illustration on
a Suzuki curve, with no additional theorem environments.

## Shared `PaperLib` Prerequisites

- `PaperLib.FieldTheory.FunctionField.WeierstrassSemigroup` — Weierstrass pole semigroups
  `P.weierstrassSemigroup` and their numerical-semigroup invariants.
- `PaperLib.FieldTheory.FunctionField.WeierstrassNongap` — Riemann–Roch filtration counting,
  ordered nongap enumeration `P.weierstrassNongap`, nongap counting index `P.weierstrassIndex`,
  postcanonical nongap formulas, and canonical characterization of symmetric Weierstrass points.
- `PaperLib.FieldTheory.FunctionField.HigherGonality` — higher gonality sequence
  `FunctionField.higherGonality` (`γ_r(F / k)`) and the Lewittes rational-place bound
  `|Places_1(F / k)| ≤ (|k| + 1) * γ(F / k)`.
- `PaperLib.InformationTheory.GeneralizedHammingWeight.Coweight` — coordinate cosupports,
  generalized coweights `M_s(C)`, coweight threshold functions `E_C(e)`, scaled Euclidean duals
  `C^{⊥, v}`, Wei-type coweight duality, codimension-one interlacing, and extremal coweight
  identities (covering Section 3 of `arXiv:2608.29508v1`).

## Paper Modules (`namespace Papers.arxiv_2608_29508`)

- `Papers/arxiv_2608_29508/Defs.lean` — Section 2.2–2.3: `ajThreshold`, `IsAJGorenstein`,
  `onePointDivisor`, `onePointEvalLinearMap`, `onePointCode`, `nongapCode`, `zeroRowEntry`,
  `evalSubdivisor`, evaluation injectivity for `h < n`, and the semigroup window dimension formula
  (`Lemma 2.10`).
- `Papers/arxiv_2608_29508/InjectiveDiagram.lean` — Sections 4.1–4.3: zero rows, injective and full
  zero diagram cell sets, subspace vanishing sets, point separation, boundary and row-minimum
  identities (`Corollary 4.5`), Cartesian affine profiles (`Theorem 4.6`), and higher-gonality bounds (`Theorem 4.7`).
- `Papers/arxiv_2608_29508/FullSupport.lean` — Section 4.4: full extremizers, `fullSupportFamily`
  (`G_X`), `fullLevelSet` (`Φ_X`), full-level characterizations (`Lemmas 4.9–4.11`), product
  Riemann–Roch subspaces, product-gonality saturation (`Theorem 4.12`), and full-support closure (`Theorem 4.13`).
- `Papers/arxiv_2608_29508/RankPropagation.lean` — Section 4.5: nested basis sequences, nested
  coordinate maps `φ_j`, diagonal zero entries `A_j^{(d)}`, and rank-flag propagation (`Theorem 4.14`).
- `Papers/arxiv_2608_29508/TwistedDuality.lean` — Sections 5.1–5.2: twisted duality along the
  one-point flag (`Proposition 5.1`) and the upper–lower block
  dictionary (`Definition 5.2`, `Theorem 5.3`).
- `Papers/arxiv_2608_29508/FullDiagram.lean` — Section 5.3: divisor zero profiles `m_G(e)`,
  Riemann–Roch reciprocity (`Lemma 5.4`), upper-block prefix
  reflection (`Theorem 5.5`), and degree-forced terminal
  tails (`Corollary 5.6`).
- `Papers/arxiv_2608_29508/Postcanonical.lean` — Sections 6.1–6.2: the postcanonical profile
  (`Theorem 6.1`) and the global postcanonical staircase
  (`Theorem 6.2`).
- `Papers/arxiv_2608_29508/Coverage.lean` — Section 6.3: postcanonical self-duality (`Theorem 6.3`), the GHW diagram and coverage ratio (`Definitions 6.4–6.5`,
  `Remark 6.6`), and the full-diagram coverage theorem (`Corollary 6.7`).
- `Papers/arxiv_2608_29508/CastleCore.lean` — Sections 7.1–7.3: Castle curves and triples
  (`Definition 7.1`), `IsCastleTriple.isAJGorenstein` (`Proposition 7.2`), Cartesian coordinate
  towers (`Theorem 7.3`), universal fiber packing (`Proposition 7.4`), Castle gonality bounds
  (`Proposition 7.5`), and a concrete non-vacuity witness on the Hermitian curve `y ^ 2 - y = x ^ 3`
  over `GaloisField 2 2` (`q = 4`, `g = 1`, `λ_1 = 2`, `n = 8`).
- `Papers/arxiv_2608_29508/Castle.lean` — Sections 7.3–7.4: the Castle global postcanonical
  staircase (`Corollary 7.6`), Castle postcanonical density (`Corollary 7.7`), asymptotic density
  convergence `ρ_pc → 1` (`Corollary 7.8`), and concrete headline coverage verification on the
  Hermitian Castle triple over `GaloisField 2 2`.

## Formalization Notes

**Source**: Eliseo Sarmiento-Rosales, José Alberto Guzmán-Vega, and Juan Carlos Jiménez-Cervantes,
*Generalized Hamming Weights of AJ-Gorenstein One-Point Codes*, `arXiv:2608.29508v1`
(`https://arxiv.org/abs/2608.29508`, licensed under Creative Commons Attribution 4.0 International,
`https://creativecommons.org/licenses/by/4.0/`).

No mathematical errata were found in the compiled source (`gHwAJG1pc.tex`,
`arXiv:2608.29508v1`). All definitions, lemmas, propositions, theorems, and corollaries across
Sections 2–7 formalize directly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) using the paper's explicit standing conventions (such as positive curve genus
$g \ge 1$ introduced in Section 2.2 and the injective-range domain $\lambda_j < n$ of the nested
coordinate maps $\phi_j$ introduced in Section 4.5).
