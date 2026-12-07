# Numerical differentiation of functions on the half-line in a weighted uniform metric

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of S. G. Solodky and Y. A. Volynets, *"Numerical differentiation of functions on the half-line in a weighted uniform metric"* (`arXiv:2609.23833`, `DifLag_20260920_en.tex`).

## Source & Attribution

- **Title**: *Numerical differentiation of functions on the half-line in a weighted uniform metric*
- **Author(s)**: S. G. Solodky, Y. A. Volynets
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.23833 (`arXiv:2609.23833v1`); arXiv math.NA (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every formalizable definition, lemma, proposition, theorem, corollary, and remark across Sections 1–5 of `arXiv:2609.23833` is formalized completely and unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.
- Canonical shared carriers are used throughout:
  - `MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)` for the Laguerre-weighted Hilbert space $L^2((0, \infty), t^\alpha e^{-t}\,dt)$,
  - `Polynomial.unitLaguerrePoly`, `Real.laguerreFun`, and `Polynomial.unitLaguerreHilbertBasis` for generalized Laguerre polynomials and orthonormal Laguerre functions,
  - `SequenceSpace.WeightedLp` and `lp (fun _ : ℕ ↦ ℝ) p` for weighted Wiener spaces $W_s^\mu$ and $\ell_p$ noise perturbations,
  - `C(Set.Ioi (0 : ℝ), ℝ)` and `iteratedDeriv` for continuous functions and $r$-th derivatives on $(0, \infty)$.

## Module Organization

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Auxiliary Laguerre bounds (Section 1) | `PaperLib.Analysis.OrthogonalPolynomials.LaguerreBounds.Defs` | `MeasureTheory.laguerreWeight`, `MeasureTheory.laguerreMeasure`, `Polynomial.unitLaguerrePoly`, `Real.laguerreFun`, `Polynomial.unitLaguerreHilbertBasis` |
| Hille–Hardy generating formula | `PaperLib.Analysis.OrthogonalPolynomials.LaguerreBounds.HilleHardy` | `Real.rpow_mul_exp_neg_mul_eval_genLaguerre_eq_integral`, `Real.hasSum_laguerreFun_mul_pow`, `Real.exists_abs_laguerreFun_le_of_large` |
| Muckenhoupt uniform Laguerre bounds | `PaperLib.Analysis.OrthogonalPolynomials.LaguerreBounds.Muckenhoupt` | `Real.abs_laguerreFun_le_of_le_div_nu`, `Real.exists_muckenhoupt_laguerreFun_bounds`, `Real.exists_abs_laguerreFun_le` |
| Section 1 | `Papers.arxiv_2609_23833.Preliminaries` | `weightedSupNorm`, `InWienerSpace`, `wienerNorm`, `wienerBall`, `lemma_diff`, `reduction_identity`, `lemma_scale`, `summationApprox`, `IsSummationClass`, `linearTruncation`, `cosineTruncation` |
| Section 2 | `Papers.arxiv_2609_23833.ErrorEstimates` | `wienerSmoothRep`, `fullError_decomp`, `lemma_BoundT1`, `lemma_BoundT2`, `lemma_BoundT3`, `Th_up`, `Cor1` |
| Lemma 4.1, Remark 2.4, Section 5 | `Papers.arxiv_2609_23833.BlockEstimate` | `blockConst`, `lemma_BE_term`, `lemma_BE`, `rem_noise_sharp`, `postWidderOp`, `postWidderOp_inv_add_three`, `tendsto_postWidderOp_inv_add_three` |
| Section 3 | `Papers.arxiv_2609_23833.OptimalRecovery` | `galerkinInfo`, `perturbedData`, `coordProj`, `summationRecoveryOp`, `recoveryError`, `optRecoveryError`, `galerkinRadius`, `prop_MPsi` |
| Section 4 & `(\ref{Nmin})` | `Papers.arxiv_2609_23833.SharpOrders` | `lowRecoveryConst`, `Th_low`, `Cor_opt`, `Th_low_R`, `Th_R_order`, `Cor_Nrange_i`, `Cor_Nrange_i_tendsto`, `Cor_Nrange_ii`, `infoComplexity`, `Th_Nmin` |
| Top-level umbrella | `Papers.arxiv_2609_23833` | Re-exports all paper modules and Laguerre bound leaves |
