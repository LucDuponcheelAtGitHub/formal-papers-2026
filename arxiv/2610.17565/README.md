# On the Real Waring Rank of a Biharmonic Form (`arXiv:2610.17565`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hua-Lin Huang, Yiming Liu, and Yilun Tang, *On the Real Waring Rank of a Biharmonic Form*, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s. All paper-specific declarations live inside `namespace Papers.arxiv_2610_17565`, built on canonical binary-form, apolarity, resultant, complex-analysis, and Jordan-curve foundations from `Mathlib`, `TauCeti`, and `PaperLib`.

## Source & Attribution

- **Title**: *On the Real Waring Rank of a Biharmonic Form*
- **Author(s)**: Hua-Lin Huang, Yiming Liu, Yilun Tang
- **Copyright**: Copyright © 2026 Hua-Lin Huang, Yiming Liu, Yilun Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.17565 (`arXiv:2610.17565v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

Every compiled mathematical definition, observation, convention, proposition, lemma, theorem, corollary, remark, and explicit numerical example in the source archive (`main.tex` and `documents/section-{01-intro,02,03,04}.tex`) is formalized unconditionally under standard Lean axioms:

1. **Real binary apolarity & biharmonic structure** (`Section 2`, `Section 1`):
   - Real Waring rank (`MvPolynomial.waringRank`), Euclidean real border rank (`MvPolynomial.borderRank`), real-rootedness and square-freeness (`IsRealRooted`, `IsSquarefreeRealRooted`), the structure theorem for binary apolar ideals (`apolarAnnihilator_eq_span_two`), the generalized apolarity lemma (`mem_apolarAnnihilator_prod_dualBinaryForm_pow_iff`), and the real apolarity criteria (`waringRank_le_iff_exists_isSquarefreeRealRooted`, `borderRank_le_iff_exists_isRealRooted`).
   - Exact real Waring rank and border rank `d` for nonzero harmonic binary forms of degree `d ≥ 1`, complex `(z, z̄)` coordinates and the four-term biharmonic normal form `a z^d + \bar{a} \bar{z}^d + d b z^{d-1}\bar{z} + d\bar{b} z\bar{z}^{d-1}`, and the rank restriction `{d - 2, d - 1, d}` in degrees `d ≥ 4`.
   - Complete low-degree rank and border-rank classifications (`d = 1, 2, 3`) via discriminants and Sylvester catalecticants, together with `d = 4, 5` rank-`1` and quintic border-rank-`2` exclusions.

2. **Cycloidal regions & geometric classification** (`Section 3`, `Section 1.3`):
   - Dual `(Z, Z̄)` differential apolarity reductions in degrees `r = d - 2` and `r + 1 = d - 1`, root-choice independence of `T_f = -a / (b η)`, and cycloidal membership criteria for `rank` and `borderRank`.
   - Epicycloidal and hypocycloidal regions `ℰ_r`, `ℋ_r`, `ℰ_r^dist`, `ℋ_r^dist`, identification of `ℋ_r` with traces of `SU(r)` matrices, rotation invariance, compactness, interior perturbation lemmas around non-exceptional parameters, Jordan-curve and winding-number descriptions `ℰ_r = Ω_r^+ ⊔ Γ_r` (`r ≥ 2`) and `ℋ_r = Ω_r^- ⊔ Π_r` (`r ≥ 3`), and the `r = 2` degeneration `Π_2 = [-2, 2]`.

3. **Resultant criteria, real-rootedness & examples** (`Section 4`):
   - Univariate polynomials `P_{r,T}`, `Q_{r,T}` and their conjugate-reciprocal resultants `Res(P_{r,T}, P^\#_{r,T})` and `Res(Q_{r,T}, Q^\#_{r,T})`, boundary-vanishing and sign trichotomies, and exact formulas at `T = 0`.
   - Complete algebraic resultant criteria (`mainTheorem_dge4`, both `d = 4` and `d ≥ 5`, plus piecewise `if`-forms), real-rootedness equivalence via Cohn's derivative theorem (`corollary_realRooted_biharmonic`), agreement with Blekherman–Sinn maximal-rank characterization (`waringRank_eq_deg_iff_isRealRooted_of_biharmonic`), and all Section 4.2 examples (`a = 0, b ≠ 0`, `f_1` of degree `7` at `T = -5`, and `f_2` of degree `8` at the common cusp `T = 6`).

## Module Map

### Paper Modules (`Papers.arxiv_2610_17565`)

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv-2610.17565.lean](Papers/arxiv_2610_17565/) | Root umbrella importing all paper modules |
| [BiharmonicForms.lean](Papers/arxiv_2610_17565/BiharmonicForms.lean) | Biharmonic/harmonic apolarity, `(z, z̄)` normal form, `{d-2, d-1, d}` bounds |
| [LowDegreeRanks.lean](Papers/arxiv_2610_17565/LowDegreeRanks.lean) | Low-degree (`d ≤ 3`) classifications and `d = 4, 5` exclusions |
| [CycloidRegions.lean](Papers/arxiv_2610_17565/CycloidRegions.lean) | Regions `ℰ_r, ℋ_r, ℰ_r^dist, ℋ_r^dist`, `SU(r)` traces, exceptional loci |
| [CycloidInterior.lean](Papers/arxiv_2610_17565/CycloidInterior.lean) | Interior and distinct-parameter perturbation lemmas (Lemmas 3.7–3.8) |
| [CycloidTopology.lean](Papers/arxiv_2610_17565/CycloidTopology.lean) | Jordan-curve & winding-number topology of `Γ_r, Π_r` (Theorem 3.9, `r = 2`) |
| [ApolarReduction.lean](Papers/arxiv_2610_17565/ApolarReduction.lean) | Dual `(Z, Z̄)` calculus, Vieta reductions, cycloidal rank criteria (Theorem 3.4) |
| [ResultantCriteria.lean](Papers/arxiv_2610_17565/ResultantCriteria.lean) | `P_{r,T}, Q_{r,T}`, winding root counts (Remark 4.1), resultant signs (Lemmas 4.2–4.3) |
| [MainCriteria.lean](Papers/arxiv_2610_17565/MainCriteria.lean) | Section 1.3 geometric classification, Theorem 4.4, Corollary 4.5, Remark 4.6 |
| [Examples.lean](Papers/arxiv_2610_17565/Examples.lean) | Section 4.2 examples (`a = 0`, `f₁`, `f₂`) and degree-`4` witnesses |

### Reusable Mathematical Library Modules (`PaperLib/`)

- [PaperLib/Analysis/Polynomial/CohnDerivative.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Polynomial/CohnDerivative.lean): conjugate-reciprocal multiplicity preservation, resultant reality and root-product factorization, and Cohn's self-inversive derivative theorem.
- [PaperLib/RingTheory/MvPolynomial/BinaryApolarity.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/MvPolynomial/BinaryApolarity.lean): binary non-proportionality, catalecticant Hankel matrices, structure theorem of binary apolar ideals, and generalized apolarity lemma.
- [PaperLib/RingTheory/MvPolynomial/BinaryBorderRank.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/MvPolynomial/BinaryBorderRank.lean): real-rootedness, Euclidean real border rank, Reznick's degree bound, and real apolarity characterizations.

## Verification

```bash
lake build \
  PaperLib.Analysis.Polynomial.CohnDerivative \
  PaperLib.RingTheory.MvPolynomial.BinaryApolarity \
  PaperLib.RingTheory.MvPolynomial.BinaryBorderRank
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2610_17565'
```
