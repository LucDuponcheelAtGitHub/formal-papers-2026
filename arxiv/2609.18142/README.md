# Sharp Born--Infeld Sobolev Inequality and Extremal Functions on the Lattice Graph $\mathbb{Z}^N$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chao Ji and Kai Sheng, *Sharp Born--Infeld Sobolev inequality and extremal
functions on the lattice graph $\mathbb Z^N$* (`arXiv:2609.18142v1`).

## Formalization Notes

Paper: Chao Ji and Kai Sheng, *Sharp Born--Infeld Sobolev inequality and extremal functions on the
lattice graph $\mathbb Z^N$* (`arXiv:2609.18142v1`).

None.

## Source & Attribution

- **Title**: *Sharp Born--Infeld Sobolev inequality and extremal functions on the lattice graph $\mathbb Z^N$*
- **Author(s)**: Chao Ji, Kai Sheng
- **Copyright**: Copyright © 2026 Chao Ji, Kai Sheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.18142 (`arXiv:2609.18142v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, constructions, lemmas, propositions, theorems, and the one-dimensional
$Q_1$-interpolation illustration in `arXiv:2609.18142v1` are proved in Lean 4 under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms, and no
external megatheorems. All paper-specific declarations live inside
`namespace Papers.arxiv_2609_18142` and are built on canonical shared carriers from `Mathlib`,
`TauCeti`, and `PaperLib` (in particular `DiscreteSobolev.LatticeD1p`, `TauCeti.D1p0`,
`TauCeti.W1p`, `TauCeti.HasWeakFDerivOn`, and `TauCeti.sharpSobolevConst`).

No mathematical formalization notes were found; see `## Formalization Notes`.

## Module Map

### Paper Modules (`Papers/arxiv_2609_18142/`)

- `Papers/arxiv_2609_18142.lean`: umbrella module re-exporting all paper modules.
- `Papers/arxiv_2609_18142/Functional.lean`: critical exponent `2*` (`criticalExp`), Sobolev
  pre-exponent `p_α` (`pAlpha`), pointwise constant `κ_p` (`kappaConst`), admissible
  gradient-constraint set `X` (`admissibleSet`), Born--Infeld energy `J` (`bornInfeldEnergy`),
  optimal constant `C_{N,α}` (`optimalConst`), and Schwarz-symmetric cone `Σ` (`symmetricCone`)
  with compact embedding into `ℓ^α(ℤ^N)` (Lemmas 2.1--2.4).
- `Papers/arxiv_2609_18142/CriticalSubcritical.lean`: quantitative Sobolev lower bound
  (Lemma 3.1), subcritical vanishing and positivity criterion (Theorem 1.1), and
  critical constant identification `C_{N,2*} = S_2 / 2` with nonattainment (Theorem 1.2).
- `Papers/arxiv_2609_18142/ConstrainedMinimization.lean`: Born--Infeld Pólya--Szegő inequality
  (Lemma 4.1), attainment of the constrained minimum `m(t)`
  (Proposition 4.2), quotient characterization `C_{N,α} = inf_{t>0} m(t) / t^{p_α}`
  (Proposition 4.3), and lower semicontinuity of `t ↦ m(t) / t^{p_α}`
  (Lemma 4.4).
- `Papers/arxiv_2609_18142/Q1Interpolation.lean`: lattice floor/fractional decomposition,
  piecewise constant extension `Pu` (`piecewiseConstExt`), multilinear `Q_1` interpolant `Iu`
  (`q1Interpolant`) (Definition 4.5), algebraic linearity, global continuity, local Lipschitz
  regularity, and compact support for finitely supported lattice functions.
- `Papers/arxiv_2609_18142/Q1Estimates.lean`: `L^q` isometry for `Pu`, `L^q` contraction for `Iu`,
  `L^p` gradient estimate for `∇Iu`, and `L^∞` / `L^p` discrepancy bounds for `Iu - Pu`.
- `Papers/arxiv_2609_18142/Q1WeakGradient.lean`: one-dimensional concrete example (Example 4.6),
  codimension-1 face weights, classical a.e. gradient `q1GradVec`, and weak Fréchet
  differentiability `hasWeakFDerivOn_q1Interpolant`.
- `Papers/arxiv_2609_18142/Q1SobolevBridge.lean`: membership `Iu ∈ D^{1,p}_0(ℝ^N)` and sharp
  Euclidean Sobolev comparison (Lemma 4.7), together with asymptotic `L^α` norm
  equivalence `‖Iu_n‖_{L^α} / t_n → 1` (Lemma 4.8).
- `Papers/arxiv_2609_18142/NearCriticalUpperBound.lean`: explicit near-critical test function
  establishing `C_{N,α} < (2N - 1) / 2` for `α` slightly above `2*` (Lemma 4.9).
- `Papers/arxiv_2609_18142/SupercriticalAttainment.lean`: asymptotic large-constraint lower bound
  (Lemma 4.10), sharp Euclidean dimension bound `S_2^{ℝ^N} > 2N - 1`
  (Lemma 4.11), small-constraint blowup as `t → 0⁺`, strict variational separation, and
  near-critical supercritical attainment (Theorem 1.3).

### Shared Supporting Modules (`PaperLib/`)

- `PaperLib/Analysis/Sobolev/Discrete/Basic.lean`: discrete lattice graph `ℤ^N`, edge energy
  sums, and homogeneous discrete Sobolev space `DiscreteSobolev.LatticeD1p`.
- `PaperLib/Analysis/Sobolev/Discrete/Rearrangement.lean`: spiral enumeration, discrete
  Schwarz rearrangement `DiscreteSobolev.latticeSchwarzRearr`, and compact symmetric embedding.
- `PaperLib/Analysis/Sobolev/Discrete/Riesz.lean`: discrete Riesz rearrangement and convex
  Pólya--Szegő inequality `DiscreteSobolev.polya_szego_lattice_convex`.
- `PaperLib/Analysis/Sobolev/Discrete/Sobolev.lean`: discrete Sobolev inequality,
  `DiscreteSobolev.latticeSobolevConst`, and finite-energy characterization
  `DiscreteSobolev.exists_latticeD1p_of_memℓp_of_summable_edgeEnergy`.
- `PaperLib/Analysis/Sobolev/SharpEuclidean/Continuity.lean`: continuity and right limit of
  `p ↦ TauCeti.sharpSobolevConst N p ^ (-p)` as `p → 2⁺`, plus exact Gamma evaluation at `p = 2`.
- `PaperLib/Analysis/Sobolev/SharpEuclidean/DimensionLowerBound.lean`: sharp Euclidean
  dimension bound `Sobolev.two_mul_sub_one_lt_sharpSobolevConst_two_rpow_neg_two`
  (`S_2^{ℝ^N} > 2N - 1` for `N ≥ 3`).

## Correspondence with Source Claims

| Source Claim | Lean 4 Declaration |
|:--- |:--- |
| Theorem 1.1 | `Papers.arxiv_2609_18142.thm_subcritical` |
| Theorem 1.2 | `Papers.arxiv_2609_18142.thm_main` |
| Theorem 1.3 | `Papers.arxiv_2609_18142.thm_achieved` |
| Lemma 2.1 | `DiscreteSobolev.exists_latticeD1p_of_memℓp_of_summable_edgeEnergy` & `Papers.arxiv_2609_18142.exists_latticeD1p_pAlpha_of_mem_admissibleSet` |
| Lemma 2.2 (properties of `X`) | `Papers.arxiv_2609_18142.exists_mem_admissibleSet_tsum_rpow_eq`, `Papers.arxiv_2609_18142.isClosed_weak_admissibleSet`, `Papers.arxiv_2609_18142.memℓp_toFun_of_criticalExp_le` |
| Lemma 2.3 (properties of `J`) | `Papers.arxiv_2609_18142.half_norm_sq_le_bornInfeldEnergy`, `Papers.arxiv_2609_18142.bornInfeldEnergy_le_norm_sq`, `Papers.arxiv_2609_18142.bornInfeldEnergy_weak_lsc` |
| Lemma 2.4 | `Papers.arxiv_2609_18142.compact_embedding_symmetricCone` |
| Lemma 3.1 | `Papers.arxiv_2609_18142.lower_bound_optimalConst` |
| Lemma 4.1 | `Papers.arxiv_2609_18142.exists_latticeSchwarzRearr_admissible` |
| Proposition 4.2 | `Papers.arxiv_2609_18142.exists_minimizer_constrainedMin` |
| Proposition 4.3 | `Papers.arxiv_2609_18142.optimalConst_eq_sInf_constrainedMin_div` |
| Lemma 4.4 | `Papers.arxiv_2609_18142.constrainedMin_div_le_liminf`, `Papers.arxiv_2609_18142.lowerSemicontinuousOn_constrainedMin_div` |
| Definition 4.5 (`Pu`, `Iu`) & Example 4.6 | `Papers.arxiv_2609_18142.piecewiseConstExt`, `Papers.arxiv_2609_18142.q1Interpolant`, `Papers.arxiv_2609_18142.exampleProfile1D` |
| Lemma 4.7 | `Papers.arxiv_2609_18142.lem_Q1_gradient_estimate`, `Papers.arxiv_2609_18142.sharp_sobolev_q1Interpolant_le_latticeD1p` |
| Lemma 4.8 | `Papers.arxiv_2609_18142.lem_interpolant_norm_asymptotics`, `Papers.arxiv_2609_18142.lem_interpolant_norm_asymptotics_integral` |
| Lemma 4.9 | `Papers.arxiv_2609_18142.exists_near_critical_optimalConst_lt` |
| Lemma 4.10 | `Papers.arxiv_2609_18142.lem_lower_bound_at_infinity` |
| Lemma 4.11 | `Papers.arxiv_2609_18142.lem_S2_lower_bound` |
