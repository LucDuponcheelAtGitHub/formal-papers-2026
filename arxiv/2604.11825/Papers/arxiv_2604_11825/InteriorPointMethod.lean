module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Shi
Jin, Nana Liu, Maria Lukacova-Medvidova, and Yuhuan Yuan, "Quantum algorithms for Young measures --
applications to nonlinear partial differential equations", arXiv:2604.11825 (v1),
https://arxiv.org/abs/2604.11825. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Optimization.InteriorPoint.StandardFormQP
public import PaperLib.Optimization.LinearProgramming.StandardForm

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Primal–Dual Interior Point Method for Young-Measure Linear Programs

Lean 4 formalization of Appendix B (Eq. (B.18), lines 1275–1388) of Shi Jin, Nana Liu, Maria
Lukáčová-Medviďová, and Yuhuan Yuan, *Quantum algorithms for Young measures -- applications to
nonlinear partial differential equations* (`arXiv:2604.11825v1`, `arXiv1.tex`):

1. **Primal–dual LP Lagrangian and KKT optimality**: the Lagrangian `lpLagrangian`, stationarity
   `lpLagrangian_primalStationary_iff`, exact Fréchet derivative `hasFDerivAt_lpLagrangian_fst`,
   KKT points `IsLPKKTPoint`, and the KKT optimality equivalence `isLPKKTPoint_iff_optimal`.
2. **Central path, perturbed KKT system, and repaired log-barrier Lagrangian**: the perturbed KKT
   system `perturbedKKTSystem`, exact equivalence with `LinearProgramming.IsCentralPathPoint`
   (`perturbedKKTSystem_iff_isCentralPathPoint`), exact central-path duality gap
   `centralPath_dualityGap_eq` and convergence `tendsto_centralPath_dualityGap_zero` as `τ → 0⁺`,
   the domain-repaired log-barrier Lagrangian `logBarrierLagrangian`, its Fréchet derivatives
   `hasFDerivAt_logBarrierLagrangian_fst` and `hasFDerivAt_logBarrierLagrangian_snd`, and the
   stationarity equivalence `logBarrier_stationary_iff_perturbedKKT`.
3. **Primal–dual Newton system (Eq. (B.18)) and Schur-complement reduction**: the `3 × 3`
   block Newton matrix `newtonKKTMatrix`, the linear Newton step predicate `IsNewtonKKTStep`,
   exact equivalence with `Optimization.InteriorPoint.IsUnreducedNewtonStep`
   (`isNewtonKKTStep_iff_isUnreducedNewtonStep`), Schur-complement reduction to normal equations
   `isNewtonKKTStep_iff_schurNormal`, unique solvability
   `existsUnique_isNewtonKKTStep_of_fullRowRank` under full row rank, and barrier-parameter
   decrease `tauUpdate_lt_compMeasure`.
4. **Source Erratum 3 and non-vacuity witnesses**:
   `erratum3_logBarrier_neg_arg_and_dim_mismatch` and
   `exists_centralPath_and_newtonStep_fin2_fin3`.

## Main declarations

- `Papers.arxiv_2604_11825.lpLagrangian`,
  `Papers.arxiv_2604_11825.lpLagrangian_primalStationary_iff`,
  `Papers.arxiv_2604_11825.hasFDerivAt_lpLagrangian_fst`,
  `Papers.arxiv_2604_11825.IsLPKKTPoint`, `Papers.arxiv_2604_11825.isLPKKTPoint_iff_optimal`.
- `Papers.arxiv_2604_11825.perturbedKKTSystem`,
  `Papers.arxiv_2604_11825.perturbedKKTSystem_iff_isCentralPathPoint`,
  `Papers.arxiv_2604_11825.centralPath_dualityGap_eq`,
  `Papers.arxiv_2604_11825.tendsto_centralPath_dualityGap_zero`,
  `Papers.arxiv_2604_11825.logBarrierLagrangian`,
  `Papers.arxiv_2604_11825.hasFDerivAt_logBarrierLagrangian_fst`,
  `Papers.arxiv_2604_11825.hasFDerivAt_logBarrierLagrangian_snd`,
  `Papers.arxiv_2604_11825.logBarrier_stationary_iff_perturbedKKT`.
- `Papers.arxiv_2604_11825.newtonKKTMatrix`,
  `Papers.arxiv_2604_11825.newtonKKTMatrix_mulVec_sumElim`,
  `Papers.arxiv_2604_11825.perturbedKKTMap`,
  `Papers.arxiv_2604_11825.hasFDerivAt_perturbedKKTMap`,
  `Papers.arxiv_2604_11825.IsNewtonKKTStep`,
  `Papers.arxiv_2604_11825.isNewtonKKTStep_iff_isUnreducedNewtonStep`,
  `Papers.arxiv_2604_11825.isNewtonKKTStep_iff_schurNormal`,
  `Papers.arxiv_2604_11825.existsUnique_isNewtonKKTStep_of_fullRowRank`,
  `Papers.arxiv_2604_11825.tauUpdate_lt_compMeasure`.
- `Papers.arxiv_2604_11825.erratum3_logBarrier_neg_arg_and_dim_mismatch`,
  `Papers.arxiv_2604_11825.exists_centralPath_and_newtonStep_fin2_fin3`.

## Source correspondence

- Appendix B (lines 1277–1315): `Papers.arxiv_2604_11825.lpLagrangian`,
  `Papers.arxiv_2604_11825.lpLagrangian_primalStationary_iff`,
  `Papers.arxiv_2604_11825.hasFDerivAt_lpLagrangian_fst`,
  `Papers.arxiv_2604_11825.IsLPKKTPoint`, `Papers.arxiv_2604_11825.isLPKKTPoint_iff_optimal`.
- Appendix B (lines 1317–1335): `Papers.arxiv_2604_11825.perturbedKKTSystem`,
  `Papers.arxiv_2604_11825.perturbedKKTSystem_iff_isCentralPathPoint`,
  `Papers.arxiv_2604_11825.centralPath_dualityGap_eq`,
  `Papers.arxiv_2604_11825.tendsto_centralPath_dualityGap_zero`,
  `Papers.arxiv_2604_11825.logBarrierLagrangian`,
  `Papers.arxiv_2604_11825.hasFDerivAt_logBarrierLagrangian_fst`,
  `Papers.arxiv_2604_11825.logBarrier_stationary_iff_perturbedKKT`.
- Appendix B and Eq. (B.18) (lines 1337–1388):
  `Papers.arxiv_2604_11825.newtonKKTMatrix`, `Papers.arxiv_2604_11825.perturbedKKTMap`,
  `Papers.arxiv_2604_11825.hasFDerivAt_perturbedKKTMap`,
  `Papers.arxiv_2604_11825.IsNewtonKKTStep`,
  `Papers.arxiv_2604_11825.isNewtonKKTStep_iff_isUnreducedNewtonStep`,
  `Papers.arxiv_2604_11825.isNewtonKKTStep_iff_schurNormal`,
  `Papers.arxiv_2604_11825.existsUnique_isNewtonKKTStep_of_fullRowRank`,
  `Papers.arxiv_2604_11825.tauUpdate_lt_compMeasure`.

See `README.md#formalization-notes` (Note 3) for the positive-argument repair in
`logBarrierLagrangian` and the dual-multiplier dimension alignment recorded in
`erratum3_logBarrier_neg_arg_and_dim_mismatch`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2604_11825

/-! ### 1. Primal–Dual LP Lagrangian and KKT Optimality -/

section LagrangianAndKKT

/-- Primal–dual Lagrangian for the Young-measure linear program
`min {Ξ ⬝ᵥ F : M *ᵥ F = c, F ≥ 0}`. -/
def lpLagrangian {r s : ℕ} (Ξ : Fin s → ℝ) (M : Matrix (Fin r) (Fin s) ℝ) (c : Fin r → ℝ)
    (F : Fin s → ℝ) (Θ : Fin r → ℝ) (slack : Fin s → ℝ) : ℝ :=
  Ξ ⬝ᵥ F - Θ ⬝ᵥ (M *ᵥ F - c) - slack ⬝ᵥ F

/-- Definitional unfolding of `lpLagrangian`. -/
theorem lpLagrangian_def {r s : ℕ} (Ξ : Fin s → ℝ) (M : Matrix (Fin r) (Fin s) ℝ)
    (c : Fin r → ℝ) (F : Fin s → ℝ) (Θ : Fin r → ℝ) (slack : Fin s → ℝ) :
    lpLagrangian Ξ M c F Θ slack = Ξ ⬝ᵥ F - Θ ⬝ᵥ (M *ᵥ F - c) - slack ⬝ᵥ F := by rfl

@[simp, grind =] theorem lpLagrangian_zero_primal {r s : ℕ} (Ξ : Fin s → ℝ)
    (M : Matrix (Fin r) (Fin s) ℝ) (c : Fin r → ℝ) (Θ : Fin r → ℝ) (slack : Fin s → ℝ) :
    lpLagrangian Ξ M c 0 Θ slack = Θ ⬝ᵥ c := by
  simp [lpLagrangian_def]

/-- Primal stationarity of `lpLagrangian` (`∇_F L = 0`) is equivalent to dual equality
feasibility `Mᵀ *ᵥ Θ + slack = Ξ`. -/
theorem lpLagrangian_primalStationary_iff {r s : ℕ} (Ξ : Fin s → ℝ)
    (M : Matrix (Fin r) (Fin s) ℝ) (Θ : Fin r → ℝ) (slack : Fin s → ℝ) :
    Ξ - Mᵀ *ᵥ Θ - slack = 0 ↔ Mᵀ *ᵥ Θ + slack = Ξ := by
  constructor <;> intro h <;> ext i <;>
    have hi := congrFun h i <;>
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hi ⊢ <;>
    linarith

private lemma lpLagrangian_eq_dotProduct_add {r s : ℕ} (Ξ : Fin s → ℝ)
    (M : Matrix (Fin r) (Fin s) ℝ) (c : Fin r → ℝ) (F : Fin s → ℝ) (Θ : Fin r → ℝ)
    (slack : Fin s → ℝ) :
    lpLagrangian Ξ M c F Θ slack =
      (dotProductBilin ℝ ℝ (Ξ - Mᵀ *ᵥ Θ - slack)).toContinuousLinearMap F + Θ ⬝ᵥ c := by
  rw [lpLagrangian_def, LinearMap.coe_toContinuousLinearMap', dotProductBilin_apply_apply]
  have hMT : Θ ⬝ᵥ (M *ᵥ F) = (Mᵀ *ᵥ Θ) ⬝ᵥ F := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, hMT]
  ring

/-- Exact Fréchet derivative of `lpLagrangian` with respect to the primal iterate `F`. -/
theorem hasFDerivAt_lpLagrangian_fst {r s : ℕ} (Ξ : Fin s → ℝ)
    (M : Matrix (Fin r) (Fin s) ℝ) (c : Fin r → ℝ) (F : Fin s → ℝ) (Θ : Fin r → ℝ)
    (slack : Fin s → ℝ) :
    HasFDerivAt (fun x ↦ lpLagrangian Ξ M c x Θ slack)
      (dotProductBilin ℝ ℝ (Ξ - Mᵀ *ᵥ Θ - slack)).toContinuousLinearMap F := by
  have hfn : (fun x ↦ lpLagrangian Ξ M c x Θ slack) =
      fun x ↦ (dotProductBilin ℝ ℝ (Ξ - Mᵀ *ᵥ Θ - slack)).toContinuousLinearMap x + Θ ⬝ᵥ c := by
    ext x
    exact lpLagrangian_eq_dotProduct_add Ξ M c x Θ slack
  rw [hfn]
  simpa using
    (dotProductBilin ℝ ℝ (Ξ - Mᵀ *ᵥ Θ - slack)).toContinuousLinearMap.hasFDerivAt.add_const
      (Θ ⬝ᵥ c)

/-- Primal–dual KKT triple `(F, Θ, slack)` for the standard-form linear program `(M, c, Ξ)`. -/
def IsLPKKTPoint {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℝ) (c : Fin r → ℝ) (Ξ : Fin s → ℝ)
    (F : Fin s → ℝ) (Θ : Fin r → ℝ) (slack : Fin s → ℝ) : Prop :=
  LinearProgramming.IsPrimalFeasible M c F ∧
    LinearProgramming.IsDualFeasible M Ξ Θ ∧
    slack = LinearProgramming.dualSlack M Ξ Θ ∧
    ∀ i, F i * slack i = 0

/-- Definitional unfolding of `IsLPKKTPoint`. -/
theorem isLPKKTPoint_def {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℝ) (c : Fin r → ℝ)
    (Ξ : Fin s → ℝ) (F : Fin s → ℝ) (Θ : Fin r → ℝ) (slack : Fin s → ℝ) :
    IsLPKKTPoint M c Ξ F Θ slack =
      (LinearProgramming.IsPrimalFeasible M c F ∧
        LinearProgramming.IsDualFeasible M Ξ Θ ∧
        slack = LinearProgramming.dualSlack M Ξ Θ ∧
        ∀ i, F i * slack i = 0) := by rfl

@[simp, grind =] theorem isLPKKTPoint_iff {r s : ℕ} {M : Matrix (Fin r) (Fin s) ℝ}
    {c : Fin r → ℝ} {Ξ : Fin s → ℝ} {F : Fin s → ℝ} {Θ : Fin r → ℝ} {slack : Fin s → ℝ} :
    IsLPKKTPoint M c Ξ F Θ slack ↔
      LinearProgramming.IsPrimalFeasible M c F ∧
        LinearProgramming.IsDualFeasible M Ξ Θ ∧
        slack = LinearProgramming.dualSlack M Ξ Θ ∧
        ∀ i, F i * slack i = 0 := by rfl

/-- Primal feasibility projection of `IsLPKKTPoint`. -/
theorem IsLPKKTPoint.isPrimalFeasible {r s : ℕ} {M : Matrix (Fin r) (Fin s) ℝ}
    {c : Fin r → ℝ} {Ξ : Fin s → ℝ} {F : Fin s → ℝ} {Θ : Fin r → ℝ} {slack : Fin s → ℝ}
    (h : IsLPKKTPoint M c Ξ F Θ slack) : LinearProgramming.IsPrimalFeasible M c F :=
  (isLPKKTPoint_iff.mp h).1

/-- Dual feasibility projection of `IsLPKKTPoint`. -/
theorem IsLPKKTPoint.isDualFeasible {r s : ℕ} {M : Matrix (Fin r) (Fin s) ℝ}
    {c : Fin r → ℝ} {Ξ : Fin s → ℝ} {F : Fin s → ℝ} {Θ : Fin r → ℝ} {slack : Fin s → ℝ}
    (h : IsLPKKTPoint M c Ξ F Θ slack) : LinearProgramming.IsDualFeasible M Ξ Θ :=
  (isLPKKTPoint_iff.mp h).2.1

/-- Dual slack projection of `IsLPKKTPoint`. -/
theorem IsLPKKTPoint.slack_eq {r s : ℕ} {M : Matrix (Fin r) (Fin s) ℝ}
    {c : Fin r → ℝ} {Ξ : Fin s → ℝ} {F : Fin s → ℝ} {Θ : Fin r → ℝ} {slack : Fin s → ℝ}
    (h : IsLPKKTPoint M c Ξ F Θ slack) : slack = LinearProgramming.dualSlack M Ξ Θ :=
  (isLPKKTPoint_iff.mp h).2.2.1

/-- Complementary slackness projection of `IsLPKKTPoint`. -/
theorem IsLPKKTPoint.compSlack {r s : ℕ} {M : Matrix (Fin r) (Fin s) ℝ}
    {c : Fin r → ℝ} {Ξ : Fin s → ℝ} {F : Fin s → ℝ} {Θ : Fin r → ℝ} {slack : Fin s → ℝ}
    (h : IsLPKKTPoint M c Ξ F Θ slack) (i : Fin s) : F i * slack i = 0 :=
  (isLPKKTPoint_iff.mp h).2.2.2 i

/-- KKT characterization of primal–dual LP optimality: `(F, Θ, slack)` satisfies the KKT
conditions if and only if `F` is primal optimal, `Θ` is dual optimal, `slack` is the dual slack,
and strong duality `Ξ ⬝ᵥ F = c ⬝ᵥ Θ` holds. -/
theorem isLPKKTPoint_iff_optimal {r s : ℕ} {M : Matrix (Fin r) (Fin s) ℝ}
    {c : Fin r → ℝ} {Ξ : Fin s → ℝ} {F : Fin s → ℝ} {Θ : Fin r → ℝ} {slack : Fin s → ℝ} :
    IsLPKKTPoint M c Ξ F Θ slack ↔
      LinearProgramming.IsPrimalOptimal M c Ξ F ∧
        LinearProgramming.IsDualOptimal M c Ξ Θ ∧
        slack = LinearProgramming.dualSlack M Ξ Θ ∧
        Ξ ⬝ᵥ F = c ⬝ᵥ Θ := by
  constructor
  · rintro ⟨hP, hD, hsl, hcs⟩
    have hcs' : ∀ i, LinearProgramming.dualSlack M Ξ Θ i * F i = 0 := by
      intro i
      rw [← hsl, mul_comm]
      exact hcs i
    exact ⟨LinearProgramming.isPrimalOptimal_of_complementary_slackness hP hD hcs',
      LinearProgramming.isDualOptimal_of_complementary_slackness hP hD hcs',
      hsl,
      (LinearProgramming.complementary_slackness_iff hP hD).mpr hcs'⟩
  · rintro ⟨hPopt, hDopt, hsl, hgap⟩
    have hP := hPopt.isPrimalFeasible
    have hD := hDopt.isDualFeasible
    have hcs' := (LinearProgramming.complementary_slackness_iff hP hD).mp hgap
    refine ⟨hP, hD, hsl, fun i ↦ ?_⟩
    rw [hsl, mul_comm]
    exact hcs' i

end LagrangianAndKKT

/-! ### 2. Central Path, Perturbed KKT System, and Repaired Log-Barrier Lagrangian -/

section CentralPathAndBarrier

/-- Perturbed KKT system `G_τ(F, Θ, slack) = 0` with strict positivity `F > 0` and
`slack > 0`. -/
def perturbedKKTSystem {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℝ) (c : Fin r → ℝ)
    (Ξ : Fin s → ℝ) (τ : ℝ) (F : Fin s → ℝ) (Θ : Fin r → ℝ) (slack : Fin s → ℝ) : Prop :=
  M *ᵥ F - c = 0 ∧
    Mᵀ *ᵥ Θ + slack - Ξ = 0 ∧
    (∀ i, F i * slack i - τ = 0) ∧
    (∀ i, 0 < F i) ∧
    ∀ i, 0 < slack i

/-- Definitional unfolding of `perturbedKKTSystem`. -/
theorem perturbedKKTSystem_def {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℝ) (c : Fin r → ℝ)
    (Ξ : Fin s → ℝ) (τ : ℝ) (F : Fin s → ℝ) (Θ : Fin r → ℝ) (slack : Fin s → ℝ) :
    perturbedKKTSystem M c Ξ τ F Θ slack =
      (M *ᵥ F - c = 0 ∧
        Mᵀ *ᵥ Θ + slack - Ξ = 0 ∧
        (∀ i, F i * slack i - τ = 0) ∧
        (∀ i, 0 < F i) ∧
        ∀ i, 0 < slack i) := by rfl

@[simp, grind =] theorem perturbedKKTSystem_iff {r s : ℕ} {M : Matrix (Fin r) (Fin s) ℝ}
    {c : Fin r → ℝ} {Ξ : Fin s → ℝ} {τ : ℝ} {F : Fin s → ℝ} {Θ : Fin r → ℝ}
    {slack : Fin s → ℝ} :
    perturbedKKTSystem M c Ξ τ F Θ slack ↔
      M *ᵥ F - c = 0 ∧
        Mᵀ *ᵥ Θ + slack - Ξ = 0 ∧
        (∀ i, F i * slack i - τ = 0) ∧
        (∀ i, 0 < F i) ∧
        ∀ i, 0 < slack i := by rfl

/-- Exact equivalence between `perturbedKKTSystem` and `LinearProgramming.IsCentralPathPoint`. -/
theorem perturbedKKTSystem_iff_isCentralPathPoint {r s : ℕ} {M : Matrix (Fin r) (Fin s) ℝ}
    {c : Fin r → ℝ} {Ξ : Fin s → ℝ} {τ : ℝ} {F : Fin s → ℝ} {Θ : Fin r → ℝ}
    {slack : Fin s → ℝ} :
    perturbedKKTSystem M c Ξ τ F Θ slack ↔
      LinearProgramming.IsCentralPathPoint M c Ξ τ F Θ slack := by
  rw [perturbedKKTSystem_iff, LinearProgramming.isCentralPathPoint_iff]
  simp only [sub_eq_zero]
  tauto

/-- Exact duality gap `Ξ ⬝ᵥ F - c ⬝ᵥ Θ = s * τ` along the central path. -/
theorem centralPath_dualityGap_eq {r s : ℕ} {M : Matrix (Fin r) (Fin s) ℝ}
    {c : Fin r → ℝ} {Ξ : Fin s → ℝ} {τ : ℝ} {F : Fin s → ℝ} {Θ : Fin r → ℝ}
    {slack : Fin s → ℝ} (h : LinearProgramming.IsCentralPathPoint M c Ξ τ F Θ slack) :
    Ξ ⬝ᵥ F - c ⬝ᵥ Θ = (s : ℝ) * τ := by
  simpa [Fintype.card_fin] using h.dualityGap_eq

/-- Convergence of the central-path duality gap `Ξ ⬝ᵥ F τ - c ⬝ᵥ Θ τ` to `0` as `τ → 0⁺`. -/
theorem tendsto_centralPath_dualityGap_zero {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℝ)
    (c : Fin r → ℝ) (Ξ : Fin s → ℝ) (F : ℝ → Fin s → ℝ) (Θ : ℝ → Fin r → ℝ)
    (slack : ℝ → Fin s → ℝ)
    (hcp : ∀ τ, 0 < τ → LinearProgramming.IsCentralPathPoint M c Ξ τ (F τ) (Θ τ) (slack τ)) :
    Filter.Tendsto (fun τ ↦ Ξ ⬝ᵥ F τ - c ⬝ᵥ Θ τ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hlim : Filter.Tendsto (fun τ : ℝ ↦ (s : ℝ) * τ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((s : ℝ) * 0)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id).const_mul (s : ℝ)
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact (centralPath_dualityGap_eq (hcp τ hτ)).symm

/-- Repaired log-barrier Lagrangian with positive logarithmic argument `Real.log (F i)`
(correcting the sign error `-\tau \log(-\mathbf{F}(\tau))` in the source). -/
noncomputable def logBarrierLagrangian {r s : ℕ} (Ξ : Fin s → ℝ)
    (M : Matrix (Fin r) (Fin s) ℝ) (c : Fin r → ℝ) (τ : ℝ) (F : Fin s → ℝ)
    (Θ : Fin r → ℝ) : ℝ :=
  Ξ ⬝ᵥ F - Θ ⬝ᵥ (M *ᵥ F - c) - τ * ∑ i, Real.log (F i)

/-- Definitional unfolding of `logBarrierLagrangian`. -/
theorem logBarrierLagrangian_def {r s : ℕ} (Ξ : Fin s → ℝ) (M : Matrix (Fin r) (Fin s) ℝ)
    (c : Fin r → ℝ) (τ : ℝ) (F : Fin s → ℝ) (Θ : Fin r → ℝ) :
    logBarrierLagrangian Ξ M c τ F Θ =
      Ξ ⬝ᵥ F - Θ ⬝ᵥ (M *ᵥ F - c) - τ * ∑ i, Real.log (F i) := by rfl

@[simp, grind =] theorem logBarrierLagrangian_zero_tau {r s : ℕ} (Ξ : Fin s → ℝ)
    (M : Matrix (Fin r) (Fin s) ℝ) (c : Fin r → ℝ) (F : Fin s → ℝ) (Θ : Fin r → ℝ) :
    logBarrierLagrangian Ξ M c 0 F Θ = lpLagrangian Ξ M c F Θ 0 := by
  simp [logBarrierLagrangian_def, lpLagrangian_def]

private lemma logBarrierLagrangian_eq_lpLagrangian_sub {r s : ℕ} (Ξ : Fin s → ℝ)
    (M : Matrix (Fin r) (Fin s) ℝ) (c : Fin r → ℝ) (τ : ℝ) (F : Fin s → ℝ)
    (Θ : Fin r → ℝ) :
    logBarrierLagrangian Ξ M c τ F Θ =
      lpLagrangian Ξ M c F Θ 0 - τ * ∑ i, Real.log (F i) := by
  rw [logBarrierLagrangian_def, lpLagrangian_def, zero_dotProduct, sub_zero]

private lemma dotProductCLM_sub_proj_eq {s : ℕ} (w : Fin s → ℝ) (τ : ℝ) (F : Fin s → ℝ) :
    (dotProductBilin ℝ ℝ w).toContinuousLinearMap -
        τ • ∑ i : Fin s, (F i)⁻¹ •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ ℝ) i =
      (dotProductBilin ℝ ℝ (w - fun i ↦ τ / F i)).toContinuousLinearMap := by
  ext v
  simp only [sub_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', dotProductBilin_apply_apply, smul_eq_mul]
  rw [sub_dotProduct]
  congr 1
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Exact Fréchet derivative of `logBarrierLagrangian` with respect to `F` at any strictly
positive vector `F` (`∀ i, 0 < F i`). -/
theorem hasFDerivAt_logBarrierLagrangian_fst {r s : ℕ} (Ξ : Fin s → ℝ)
    (M : Matrix (Fin r) (Fin s) ℝ) (c : Fin r → ℝ) (τ : ℝ) (F : Fin s → ℝ)
    (hF : ∀ i, 0 < F i) (Θ : Fin r → ℝ) :
    HasFDerivAt (fun x ↦ logBarrierLagrangian Ξ M c τ x Θ)
      (dotProductBilin ℝ ℝ (Ξ - Mᵀ *ᵥ Θ - fun i ↦ τ / F i)).toContinuousLinearMap F := by
  have hfn : (fun x ↦ logBarrierLagrangian Ξ M c τ x Θ) =
      fun x ↦ lpLagrangian Ξ M c x Θ 0 - τ * ∑ i, Real.log (x i) := by
    ext x
    exact logBarrierLagrangian_eq_lpLagrangian_sub Ξ M c τ x Θ
  have hlp : HasFDerivAt (fun x ↦ lpLagrangian Ξ M c x Θ 0)
      (dotProductBilin ℝ ℝ (Ξ - Mᵀ *ᵥ Θ)).toContinuousLinearMap F := by
    simpa only [sub_zero] using hasFDerivAt_lpLagrangian_fst Ξ M c F Θ 0
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin s)),
      HasFDerivAt (fun x : Fin s → ℝ ↦ Real.log (x i))
        ((F i)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ ℝ) i) F := by
    intro i _
    exact (Real.hasDerivAt_log (hF i).ne').comp_hasFDerivAt F
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ ℝ) i).hasFDerivAt
  have hlog : HasFDerivAt (fun x : Fin s → ℝ ↦ τ * ∑ i, Real.log (x i))
      (τ • ∑ i : Fin s, (F i)⁻¹ •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ ℝ) i) F :=
    (HasFDerivAt.fun_sum hterm).const_mul τ
  rw [hfn, ← dotProductCLM_sub_proj_eq (Ξ - Mᵀ *ᵥ Θ) τ F]
  exact hlp.sub hlog

private lemma logBarrierLagrangian_eq_snd {r s : ℕ} (Ξ : Fin s → ℝ)
    (M : Matrix (Fin r) (Fin s) ℝ) (c : Fin r → ℝ) (τ : ℝ) (F : Fin s → ℝ)
    (Θ : Fin r → ℝ) :
    logBarrierLagrangian Ξ M c τ F Θ =
      (dotProductBilin ℝ ℝ (-(M *ᵥ F - c))).toContinuousLinearMap Θ +
        (Ξ ⬝ᵥ F - τ * ∑ i, Real.log (F i)) := by
  rw [logBarrierLagrangian_def, LinearMap.coe_toContinuousLinearMap', dotProductBilin_apply_apply,
    neg_dotProduct, dotProduct_comm (M *ᵥ F - c) Θ]
  ring

/-- Exact Fréchet derivative of `logBarrierLagrangian` with respect to the dual multiplier `Θ`. -/
theorem hasFDerivAt_logBarrierLagrangian_snd {r s : ℕ} (Ξ : Fin s → ℝ)
    (M : Matrix (Fin r) (Fin s) ℝ) (c : Fin r → ℝ) (τ : ℝ) (F : Fin s → ℝ)
    (Θ : Fin r → ℝ) :
    HasFDerivAt (fun y ↦ logBarrierLagrangian Ξ M c τ F y)
      (dotProductBilin ℝ ℝ (-(M *ᵥ F - c))).toContinuousLinearMap Θ := by
  have hfn : (fun y ↦ logBarrierLagrangian Ξ M c τ F y) =
      fun y ↦ (dotProductBilin ℝ ℝ (-(M *ᵥ F - c))).toContinuousLinearMap y +
        (Ξ ⬝ᵥ F - τ * ∑ i, Real.log (F i)) := by
    ext y
    exact logBarrierLagrangian_eq_snd Ξ M c τ F y
  rw [hfn]
  simpa using
    (dotProductBilin ℝ ℝ (-(M *ᵥ F - c))).toContinuousLinearMap.hasFDerivAt.add_const
      (Ξ ⬝ᵥ F - τ * ∑ i, Real.log (F i))

private lemma dotProductCLM_eq_zero_iff {n : ℕ} (w : Fin n → ℝ) :
    (dotProductBilin ℝ ℝ w).toContinuousLinearMap = 0 ↔ w = 0 := by
  rw [ContinuousLinearMap.ext_iff]
  simp only [LinearMap.coe_toContinuousLinearMap', dotProductBilin_apply_apply, zero_apply]
  exact dotProduct_eq_zero_iff

/-- First-order stationarity of `logBarrierLagrangian` with respect to `(F, Θ)` for `F > 0`
and `τ > 0` holds if and only if `(F, Θ, fun i ↦ τ / F i)` solves `perturbedKKTSystem`. -/
theorem logBarrier_stationary_iff_perturbedKKT {r s : ℕ} (Ξ : Fin s → ℝ)
    (M : Matrix (Fin r) (Fin s) ℝ) (c : Fin r → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (F : Fin s → ℝ) (hF : ∀ i, 0 < F i) (Θ : Fin r → ℝ) :
    (fderiv ℝ (fun x ↦ logBarrierLagrangian Ξ M c τ x Θ) F = 0 ∧
      fderiv ℝ (fun y ↦ logBarrierLagrangian Ξ M c τ F y) Θ = 0) ↔
      perturbedKKTSystem M c Ξ τ F Θ (fun i ↦ τ / F i) := by
  rw [(hasFDerivAt_logBarrierLagrangian_fst Ξ M c τ F hF Θ).fderiv,
    (hasFDerivAt_logBarrierLagrangian_snd Ξ M c τ F Θ).fderiv,
    dotProductCLM_eq_zero_iff, dotProductCLM_eq_zero_iff, neg_eq_zero, perturbedKKTSystem_iff]
  have hcomp : ∀ i, F i * (τ / F i) - τ = 0 := fun i ↦ by
    rw [mul_div_cancel₀ _ (hF i).ne', sub_self]
  have hslack : ∀ i, 0 < τ / F i := fun i ↦ div_pos hτ (hF i)
  have hdual : Ξ - Mᵀ *ᵥ Θ - (fun i ↦ τ / F i) = 0 ↔
      Mᵀ *ᵥ Θ + (fun i ↦ τ / F i) - Ξ = 0 := by
    rw [lpLagrangian_primalStationary_iff, ← sub_eq_zero, eq_comm]
  rw [hdual]
  tauto

end CentralPathAndBarrier

/-! ### 3. Primal–Dual Newton System and Schur-Complement Reduction -/

section NewtonAndSchur

/-- Explicit `3 × 3` block primal–dual Newton KKT matrix
`[[0, Mᵀ, I], [M, 0, 0], [diag(slack), 0, diag(F)]]` on `(Fin s ⊕ Fin r ⊕ Fin s)`. -/
def newtonKKTMatrix {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℝ) (F slack : Fin s → ℝ) :
    Matrix (Fin s ⊕ Fin r ⊕ Fin s) (Fin s ⊕ Fin r ⊕ Fin s) ℝ :=
  Matrix.fromBlocks 0 (Matrix.fromCols Mᵀ 1) (Matrix.fromRows M (Matrix.diagonal slack))
    (Matrix.fromBlocks 0 0 0 (Matrix.diagonal F))

/-- Definitional unfolding of `newtonKKTMatrix`. -/
theorem newtonKKTMatrix_def {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℝ) (F slack : Fin s → ℝ) :
    newtonKKTMatrix M F slack =
      Matrix.fromBlocks 0 (Matrix.fromCols Mᵀ 1) (Matrix.fromRows M (Matrix.diagonal slack))
        (Matrix.fromBlocks 0 0 0 (Matrix.diagonal F)) := by rfl

@[simp, grind =] theorem newtonKKTMatrix_inl_inl {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℝ)
    (F slack : Fin s → ℝ) (i j : Fin s) :
    newtonKKTMatrix M F slack (Sum.inl i) (Sum.inl j) = 0 := by rfl

@[simp, grind =] theorem newtonKKTMatrix_inl_inr_inl {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℝ)
    (F slack : Fin s → ℝ) (i : Fin s) (k : Fin r) :
    newtonKKTMatrix M F slack (Sum.inl i) (Sum.inr (Sum.inl k)) = M k i := by rfl

@[simp, grind =] theorem newtonKKTMatrix_inl_inr_inr {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℝ)
    (F slack : Fin s → ℝ) (i j : Fin s) :
    newtonKKTMatrix M F slack (Sum.inl i) (Sum.inr (Sum.inr j)) = if i = j then 1 else 0 := by rfl

@[simp, grind =] theorem newtonKKTMatrix_inr_inl_inl {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℝ)
    (F slack : Fin s → ℝ) (k : Fin r) (j : Fin s) :
    newtonKKTMatrix M F slack (Sum.inr (Sum.inl k)) (Sum.inl j) = M k j := by rfl

@[simp, grind =] theorem newtonKKTMatrix_inr_inl_inr_inl {r s : ℕ}
    (M : Matrix (Fin r) (Fin s) ℝ) (F slack : Fin s → ℝ) (k l : Fin r) :
    newtonKKTMatrix M F slack (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inl l)) = 0 := by rfl

@[simp, grind =] theorem newtonKKTMatrix_inr_inl_inr_inr {r s : ℕ}
    (M : Matrix (Fin r) (Fin s) ℝ) (F slack : Fin s → ℝ) (k : Fin r) (j : Fin s) :
    newtonKKTMatrix M F slack (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inr j)) = 0 := by rfl

@[simp, grind =] theorem newtonKKTMatrix_inr_inr_inl {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℝ)
    (F slack : Fin s → ℝ) (i j : Fin s) :
    newtonKKTMatrix M F slack (Sum.inr (Sum.inr i)) (Sum.inl j) =
      if i = j then slack i else 0 := by rfl

@[simp, grind =] theorem newtonKKTMatrix_inr_inr_inr_inl {r s : ℕ}
    (M : Matrix (Fin r) (Fin s) ℝ) (F slack : Fin s → ℝ) (i : Fin s) (l : Fin r) :
    newtonKKTMatrix M F slack (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl l)) = 0 := by rfl

@[simp, grind =] theorem newtonKKTMatrix_inr_inr_inr_inr {r s : ℕ}
    (M : Matrix (Fin r) (Fin s) ℝ) (F slack : Fin s → ℝ) (i j : Fin s) :
    newtonKKTMatrix M F slack (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) =
      if i = j then F i else 0 := by rfl

/-- Action of `newtonKKTMatrix M F slack` on a 3-block step vector
`Sum.elim dF (Sum.elim dΘ dSlack)`. -/
theorem newtonKKTMatrix_mulVec_sumElim {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℝ)
    (F slack dF : Fin s → ℝ) (dΘ : Fin r → ℝ) (dSlack : Fin s → ℝ) :
    newtonKKTMatrix M F slack *ᵥ Sum.elim dF (Sum.elim dΘ dSlack) =
      Sum.elim (Mᵀ *ᵥ dΘ + dSlack)
        (Sum.elim (M *ᵥ dF) (fun i ↦ slack i * dF i + F i * dSlack i)) := by
  rw [newtonKKTMatrix_def, Matrix.fromBlocks_mulVec]
  have h1 : Sum.elim dF (Sum.elim dΘ dSlack) ∘ Sum.inl = dF := by ext i; rfl
  have h2 : Sum.elim dF (Sum.elim dΘ dSlack) ∘ Sum.inr = Sum.elim dΘ dSlack := by
    ext (k | i) <;> rfl
  rw [h1, h2, Matrix.fromCols_mulVec_sumElim, Matrix.one_mulVec,
    Matrix.fromRows_mulVec, Matrix.fromBlocks_mulVec]
  have h21 : Sum.elim dΘ dSlack ∘ Sum.inl = dΘ := by ext k; rfl
  have h22 : Sum.elim dΘ dSlack ∘ Sum.inr = dSlack := by ext i; rfl
  rw [h21, h22]
  ext (i | k | i) <;>
    simp [Matrix.zero_mulVec, Matrix.mulVec_diagonal]

/-- Unreduced perturbed KKT residual map `G_τ(z) = (r_d, r_p, r_c)` on `Fin s ⊕ Fin r ⊕ Fin s`
whose linearization yields `newtonKKTMatrix`. -/
def perturbedKKTMap {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℝ) (c : Fin r → ℝ) (Ξ : Fin s → ℝ)
    (τ : ℝ) (z : Fin s ⊕ Fin r ⊕ Fin s → ℝ) : Fin s ⊕ Fin r ⊕ Fin s → ℝ :=
  Sum.elim (Mᵀ *ᵥ (z ∘ Sum.inr ∘ Sum.inl) + (z ∘ Sum.inr ∘ Sum.inr) - Ξ)
    (Sum.elim (M *ᵥ (z ∘ Sum.inl) - c)
      (fun i ↦ z (Sum.inl i) * z (Sum.inr (Sum.inr i)) - τ))

@[simp] theorem perturbedKKTMap_sumElim {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℝ) (c : Fin r → ℝ)
    (Ξ : Fin s → ℝ) (τ : ℝ) (F : Fin s → ℝ) (Θ : Fin r → ℝ) (slack : Fin s → ℝ) :
    perturbedKKTMap M c Ξ τ (Sum.elim F (Sum.elim Θ slack)) =
      Sum.elim (Mᵀ *ᵥ Θ + slack - Ξ) (Sum.elim (M *ᵥ F - c) (fun i ↦ F i * slack i - τ)) := by
  have h1 : Sum.elim F (Sum.elim Θ slack) ∘ Sum.inl = F := by ext i; rfl
  have h2 : Sum.elim F (Sum.elim Θ slack) ∘ Sum.inr ∘ Sum.inl = Θ := by ext k; rfl
  have h3 : Sum.elim F (Sum.elim Θ slack) ∘ Sum.inr ∘ Sum.inr = slack := by ext i; rfl
  simp [perturbedKKTMap, h1, h2, h3]

/-- Exact Fréchet derivative of `perturbedKKTMap M c Ξ τ` at `Sum.elim F (Sum.elim Θ slack)`:
its Jacobian is the linear operator `Matrix.mulVecLin (newtonKKTMatrix M F slack)`. -/
theorem hasFDerivAt_perturbedKKTMap {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℝ) (c : Fin r → ℝ)
    (Ξ : Fin s → ℝ) (τ : ℝ) (F : Fin s → ℝ) (Θ : Fin r → ℝ) (slack : Fin s → ℝ) :
    HasFDerivAt (perturbedKKTMap M c Ξ τ)
      (Matrix.mulVecLin (newtonKKTMatrix M F slack)).toContinuousLinearMap
      (Sum.elim F (Sum.elim Θ slack)) := by
  let z₀ : Fin s ⊕ Fin r ⊕ Fin s → ℝ := Sum.elim F (Sum.elim Θ slack)
  let L0 : (Fin s ⊕ Fin r ⊕ Fin s → ℝ) →L[ℝ] (Fin s ⊕ Fin r ⊕ Fin s → ℝ) :=
    (Matrix.mulVecLin (newtonKKTMatrix M F slack)).toContinuousLinearMap
  have hproj : ∀ dz : Fin s ⊕ Fin r ⊕ Fin s → ℝ,
      L0 dz = newtonKKTMatrix M F slack *ᵥ dz := fun _ ↦ rfl
  have hL0 : L0 = ContinuousLinearMap.pi (fun u ↦ ContinuousLinearMap.proj (R := ℝ) u ∘L L0) := by
    ext x u; rfl
  change HasFDerivAt (fun x u ↦ perturbedKKTMap M c Ξ τ x u) L0 z₀
  rw [hL0, hasFDerivAt_pi]
  intro u
  have hdecomp : ∀ x : Fin s ⊕ Fin r ⊕ Fin s → ℝ,
      x = Sum.elim (x ∘ Sum.inl) (Sum.elim (x ∘ Sum.inr ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inr)) := by
    intro x; ext (i | k | i) <;> rfl
  cases u with
  | inl i =>
    let li : (Fin s ⊕ Fin r ⊕ Fin s → ℝ) →L[ℝ] ℝ :=
      (∑ k : Fin r, M k i • ContinuousLinearMap.proj (R := ℝ) (Sum.inr (Sum.inl k))) +
        ContinuousLinearMap.proj (R := ℝ) (Sum.inr (Sum.inr i))
    have hfn : (fun x ↦ perturbedKKTMap M c Ξ τ x (Sum.inl i)) = fun x ↦ li x - Ξ i := by
      ext x; simp [perturbedKKTMap, li, Matrix.mulVec, dotProduct]
    have hli : ContinuousLinearMap.proj (Sum.inl i) ∘L L0 = li := by
      ext x; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hproj, hdecomp x,
        newtonKKTMatrix_mulVec_sumElim]
      simp [li, Matrix.mulVec, dotProduct]
    rw [hfn, hli]
    simpa using (li.hasFDerivAt (x := z₀)).sub_const (Ξ i)
  | inr kr =>
    cases kr with
    | inl k =>
      let lk : (Fin s ⊕ Fin r ⊕ Fin s → ℝ) →L[ℝ] ℝ :=
        ∑ j : Fin s, M k j • ContinuousLinearMap.proj (R := ℝ) (Sum.inl j)
      have hfn : (fun x ↦ perturbedKKTMap M c Ξ τ x (Sum.inr (Sum.inl k))) =
          fun x ↦ lk x - c k := by
        ext x; simp [perturbedKKTMap, lk, Matrix.mulVec, dotProduct]
      have hlk : ContinuousLinearMap.proj (Sum.inr (Sum.inl k)) ∘L L0 = lk := by
        ext x; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hproj, hdecomp x,
          newtonKKTMatrix_mulVec_sumElim]
        simp [lk, Matrix.mulVec, dotProduct]
      rw [hfn, hlk]
      simpa using (lk.hasFDerivAt (x := z₀)).sub_const (c k)
    | inr i =>
      let pF : (Fin s ⊕ Fin r ⊕ Fin s → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (Sum.inl i)
      let pS : (Fin s ⊕ Fin r ⊕ Fin s → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (Sum.inr (Sum.inr i))
      have hm := ((pF.hasFDerivAt (x := z₀)).mul (pS.hasFDerivAt (x := z₀))).sub_const τ
      refine hm.congr_fderiv ?_
      ext x
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hproj, hdecomp x,
        newtonKKTMatrix_mulVec_sumElim]
      simp [z₀, pF, pS]; ring

/-- Primal–dual Newton linear system for `(dF, dΘ, dSlack)` with residuals `(rP, rD, rC)`. -/
def IsNewtonKKTStep {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℝ) (F slack : Fin s → ℝ)
    (rP : Fin r → ℝ) (rD rC dF : Fin s → ℝ) (dΘ : Fin r → ℝ) (dSlack : Fin s → ℝ) : Prop :=
  newtonKKTMatrix M F slack *ᵥ Sum.elim dF (Sum.elim dΘ dSlack) =
    - Sum.elim rD (Sum.elim rP rC)

/-- Definitional unfolding of `IsNewtonKKTStep`. -/
theorem isNewtonKKTStep_def {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℝ) (F slack : Fin s → ℝ)
    (rP : Fin r → ℝ) (rD rC dF : Fin s → ℝ) (dΘ : Fin r → ℝ) (dSlack : Fin s → ℝ) :
    IsNewtonKKTStep M F slack rP rD rC dF dΘ dSlack =
      (newtonKKTMatrix M F slack *ᵥ Sum.elim dF (Sum.elim dΘ dSlack) =
        - Sum.elim rD (Sum.elim rP rC)) := by rfl

private lemma sum_elim_eq_iff {α₁ α₂ β : Type*} {f₁ g₁ : α₁ → β} {f₂ g₂ : α₂ → β} :
    Sum.elim f₁ f₂ = Sum.elim g₁ g₂ ↔ f₁ = g₁ ∧ f₂ = g₂ :=
  ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun j ↦ congrFun h (Sum.inr j)⟩,
    fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

@[simp, grind =] theorem isNewtonKKTStep_iff {r s : ℕ} {M : Matrix (Fin r) (Fin s) ℝ}
    {F slack : Fin s → ℝ} {rP : Fin r → ℝ} {rD rC dF : Fin s → ℝ} {dΘ : Fin r → ℝ}
    {dSlack : Fin s → ℝ} :
    IsNewtonKKTStep M F slack rP rD rC dF dΘ dSlack ↔
      Mᵀ *ᵥ dΘ + dSlack = -rD ∧
        M *ᵥ dF = -rP ∧
        (fun i ↦ slack i * dF i + F i * dSlack i) = -rC := by
  rw [isNewtonKKTStep_def, newtonKKTMatrix_mulVec_sumElim]
  have hneg : - Sum.elim rD (Sum.elim rP rC) = Sum.elim (-rD) (Sum.elim (-rP) (-rC)) := by
    ext (i | k | i) <;> rfl
  rw [hneg, sum_elim_eq_iff, sum_elim_eq_iff]

/-- Dual block equation of `IsNewtonKKTStep`. -/
theorem IsNewtonKKTStep.dual_eq {r s : ℕ} {M : Matrix (Fin r) (Fin s) ℝ}
    {F slack : Fin s → ℝ} {rP : Fin r → ℝ} {rD rC dF : Fin s → ℝ} {dΘ : Fin r → ℝ}
    {dSlack : Fin s → ℝ} (h : IsNewtonKKTStep M F slack rP rD rC dF dΘ dSlack) :
    Mᵀ *ᵥ dΘ + dSlack = -rD := (isNewtonKKTStep_iff.mp h).1

/-- Primal block equation of `IsNewtonKKTStep`. -/
theorem IsNewtonKKTStep.primal_eq {r s : ℕ} {M : Matrix (Fin r) (Fin s) ℝ}
    {F slack : Fin s → ℝ} {rP : Fin r → ℝ} {rD rC dF : Fin s → ℝ} {dΘ : Fin r → ℝ}
    {dSlack : Fin s → ℝ} (h : IsNewtonKKTStep M F slack rP rD rC dF dΘ dSlack) :
    M *ᵥ dF = -rP := (isNewtonKKTStep_iff.mp h).2.1

/-- Complementarity block equation of `IsNewtonKKTStep`. -/
theorem IsNewtonKKTStep.comp_eq {r s : ℕ} {M : Matrix (Fin r) (Fin s) ℝ}
    {F slack : Fin s → ℝ} {rP : Fin r → ℝ} {rD rC dF : Fin s → ℝ} {dΘ : Fin r → ℝ}
    {dSlack : Fin s → ℝ} (h : IsNewtonKKTStep M F slack rP rD rC dF dΘ dSlack) :
    (fun i ↦ slack i * dF i + F i * dSlack i) = -rC := (isNewtonKKTStep_iff.mp h).2.2

/-- Exact equivalence between `IsNewtonKKTStep` and the `Q = 0` specialization of
`Optimization.InteriorPoint.IsUnreducedNewtonStep`. -/
theorem isNewtonKKTStep_iff_isUnreducedNewtonStep {r s : ℕ} {M : Matrix (Fin r) (Fin s) ℝ}
    {F slack : Fin s → ℝ} {rP : Fin r → ℝ} {rD rC dF : Fin s → ℝ} {dΘ : Fin r → ℝ}
    {dSlack : Fin s → ℝ} :
    IsNewtonKKTStep M F slack rP rD rC dF dΘ dSlack ↔
      Optimization.InteriorPoint.IsUnreducedNewtonStep 0 M F slack (-rP) (-rD) (-rC)
        dF dΘ dSlack := by
  simp only [isNewtonKKTStep_iff, Optimization.InteriorPoint.isUnreducedNewtonStep_iff,
    neg_zero, Matrix.zero_mulVec, zero_add]
  tauto

private lemma isUnit_zero_add_ipmScalingInvDiag {s : ℕ} {F slack : Fin s → ℝ}
    (hFs : ∀ i, F i ≠ 0 ∧ slack i ≠ 0) :
    IsUnit ((0 : Matrix (Fin s) (Fin s) ℝ) +
      Optimization.InteriorPoint.ipmScalingInvDiag F slack) := by
  rw [zero_add, Optimization.InteriorPoint.ipmScalingInvDiag_def, Matrix.isUnit_diagonal,
    Pi.isUnit_iff]
  intro i
  exact isUnit_iff_ne_zero.mpr (div_ne_zero (hFs i).2 (hFs i).1)

private lemma lp_schur_primal_recovery_eq {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℝ)
    {F slack : Fin s → ℝ} (hFs : ∀ i, F i ≠ 0 ∧ slack i ≠ 0)
    (rD rC : Fin s → ℝ) (dΘ : Fin r → ℝ) :
    ((0 : Matrix (Fin s) (Fin s) ℝ) +
        Optimization.InteriorPoint.ipmScalingInvDiag F slack)⁻¹ *ᵥ
        (Mᵀ *ᵥ dΘ - (-rD - fun i ↦ (-rC i) / F i)) =
      (fun i ↦ (F i / slack i) * rD i - rC i / slack i) +
        Optimization.InteriorPoint.ipmScalingDiag F slack *ᵥ (Mᵀ *ᵥ dΘ) := by
  have hinv : ((0 : Matrix (Fin s) (Fin s) ℝ) +
      Optimization.InteriorPoint.ipmScalingInvDiag F slack)⁻¹ =
      Optimization.InteriorPoint.ipmScalingDiag F slack := by
    rw [zero_add]
    exact Optimization.InteriorPoint.inv_ipmScalingInvDiag hFs
  rw [hinv]
  ext i
  simp only [Optimization.InteriorPoint.ipmScalingDiag_def, Matrix.mulVec_diagonal,
    Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  have hFi : F i ≠ 0 := (hFs i).1
  have hsi : slack i ≠ 0 := (hFs i).2
  field_simp
  ring

/-- Schur-complement reduction of `IsNewtonKKTStep` to the normal-equations step
`Optimization.InteriorPoint.IsNormalNewtonStep 0 M F slack (-rP) (-rD) (-rC) dΘ` together
with explicit recovery of `dF` and `dSlack`. -/
theorem isNewtonKKTStep_iff_schurNormal {r s : ℕ} {M : Matrix (Fin r) (Fin s) ℝ}
    {F slack : Fin s → ℝ} (hFs : ∀ i, F i ≠ 0 ∧ slack i ≠ 0)
    {rP : Fin r → ℝ} {rD rC dF : Fin s → ℝ} {dΘ : Fin r → ℝ} {dSlack : Fin s → ℝ} :
    IsNewtonKKTStep M F slack rP rD rC dF dΘ dSlack ↔
      Optimization.InteriorPoint.IsNormalNewtonStep 0 M F slack (-rP) (-rD) (-rC) dΘ ∧
        dF = (fun i ↦ (F i / slack i) * rD i - rC i / slack i) +
          Optimization.InteriorPoint.ipmScalingDiag F slack *ᵥ (Mᵀ *ᵥ dΘ) ∧
        dSlack = -rD - Mᵀ *ᵥ dΘ := by
  have hF : ∀ i, F i ≠ 0 := fun i ↦ (hFs i).1
  have hunit := isUnit_zero_add_ipmScalingInvDiag hFs
  have hrec := lp_schur_primal_recovery_eq M hFs rD rC dΘ
  constructor
  · intro h
    have hd1 : Mᵀ *ᵥ dΘ + dSlack = -rD := h.dual_eq
    have hdSlack : dSlack = -rD - Mᵀ *ᵥ dΘ := eq_sub_of_add_eq' hd1
    have hunred := isNewtonKKTStep_iff_isUnreducedNewtonStep.mp h
    obtain ⟨haug, _⟩ :=
      (Optimization.InteriorPoint.isUnreducedNewtonStep_iff_isAugmentedNewtonStep hF).mp hunred
    obtain ⟨hnorm, hdF⟩ :=
      (Optimization.InteriorPoint.isAugmentedNewtonStep_iff_isNormalNewtonStep hunit).mp haug
    simp only [Pi.neg_apply] at hdF
    rw [hrec] at hdF
    exact ⟨hnorm, hdF, hdSlack⟩
  · rintro ⟨hnorm, hdF, hdSlack⟩
    have hdF' : dF = ((0 : Matrix (Fin s) (Fin s) ℝ) +
        Optimization.InteriorPoint.ipmScalingInvDiag F slack)⁻¹ *ᵥ
        (Mᵀ *ᵥ dΘ - (-rD - fun i ↦ (-rC) i / F i)) := by
      simpa only [Pi.neg_apply] using hrec ▸ hdF
    have haug :=
      (Optimization.InteriorPoint.isAugmentedNewtonStep_iff_isNormalNewtonStep hunit).mpr
        ⟨hnorm, hdF'⟩
    have hdSlack' : dSlack = fun i ↦ (-rC i) / F i - (slack i / F i) * dF i := by
      ext i
      have hdFi : dF i = (F i / slack i) * rD i + (F i / slack i) * (Mᵀ *ᵥ dΘ) i -
          rC i / slack i := by
        have hcon := congrFun hdF i
        simp only [Optimization.InteriorPoint.ipmScalingDiag_def, Matrix.mulVec_diagonal,
          Pi.add_apply] at hcon
        linarith
      have hdSi : dSlack i = -rD i - (Mᵀ *ᵥ dΘ) i := congrFun hdSlack i
      rw [hdSi, hdFi]
      have hFi : F i ≠ 0 := (hFs i).1
      have hsi : slack i ≠ 0 := (hFs i).2
      field_simp
      ring
    exact isNewtonKKTStep_iff_isUnreducedNewtonStep.mpr
      ((Optimization.InteriorPoint.isUnreducedNewtonStep_iff_isAugmentedNewtonStep hF).mpr
        ⟨haug, hdSlack'⟩)

/-- Unique solvability of `IsNewtonKKTStep` whenever `M` has full row rank and `F > 0`,
`slack > 0`. -/
theorem existsUnique_isNewtonKKTStep_of_fullRowRank {r s : ℕ} {M : Matrix (Fin r) (Fin s) ℝ}
    (hM : M.HasFullRowRank) {F slack : Fin s → ℝ} (hFs : ∀ i, 0 < F i ∧ 0 < slack i)
    (rP : Fin r → ℝ) (rD rC : Fin s → ℝ) :
    ∃! sol : (Fin s → ℝ) × (Fin r → ℝ) × (Fin s → ℝ),
      IsNewtonKKTStep M F slack rP rD rC sol.1 sol.2.1 sol.2.2 := by
  have hQ : (0 : Matrix (Fin s) (Fin s) ℝ).PosSemidef := Matrix.PosSemidef.zero
  simpa only [isNewtonKKTStep_iff_isUnreducedNewtonStep] using
    Optimization.InteriorPoint.existsUnique_isUnreducedNewtonStep hQ hM hFs (-rP) (-rD) (-rC)

/-- Strict decrease of the complementarity measure under the barrier-parameter update
`τ = μ * ((F ⬝ᵥ slack) / s)` for `0 < s`, `F > 0`, `slack > 0`, and `0 < μ < 1`. -/
theorem tauUpdate_lt_compMeasure {s : ℕ} (hs : 0 < s) {F slack : Fin s → ℝ}
    (hFs : ∀ i, 0 < F i ∧ 0 < slack i) {μ : ℝ} (hμ : 0 < μ ∧ μ < 1) :
    μ * ((F ⬝ᵥ slack) / (s : ℝ)) < (F ⬝ᵥ slack) / (s : ℝ) := by
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  have hpos : 0 < (F ⬝ᵥ slack) / (s : ℝ) := by
    simpa [Optimization.InteriorPoint.compMeasure_eq_div, Fintype.card_fin] using
      Optimization.InteriorPoint.compMeasure_pos (fun i ↦ (hFs i).1) (fun i ↦ (hFs i).2)
  exact mul_lt_of_lt_one_left hpos hμ.2

end NewtonAndSchur

/-! ### 4. Source Erratum 3 and Non-Vacuity Witnesses -/

section ErratumAndWitnesses

/-- **Central-Path Negated-Logarithm Domain and Dual-Multiplier Dimension Counterexample**: on a
1-cell discretization (`Nt = 1, Nx = 1, Nξ = 1, n = 1`), `F = (1 : Fin 1 → ℝ)` extends to a
central-path point (`0 < F 0`) whose negated argument `-F 0 = -1` lies outside `Set.Ioi (0 : ℝ)`,
while the equality-constraint row count `(1 + n) * Nt * Nx = 2` differs from `Nt * Nx = 1`. -/
theorem erratum3_logBarrier_neg_arg_and_dim_mismatch :
    ∃ (M : Matrix (Fin 2) (Fin 1) ℝ) (c : Fin 2 → ℝ) (Ξ : Fin 1 → ℝ)
      (F : Fin 1 → ℝ) (Θ : Fin 2 → ℝ) (slack : Fin 1 → ℝ),
      F = (1 : Fin 1 → ℝ) ∧
        LinearProgramming.IsCentralPathPoint M c Ξ 1 F Θ slack ∧
        0 < F 0 ∧ -F 0 = (-1 : ℝ) ∧ -F 0 ∉ Set.Ioi (0 : ℝ) ∧
        (let Nt := 1; let Nx := 1; let n := 1
         (1 + n) * Nt * Nx = 2 ∧ Nt * Nx = 1 ∧ (1 + n) * Nt * Nx ≠ Nt * Nx) := by
  refine ⟨Matrix.of (fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)), fun _ ↦ 1, fun _ ↦ 2,
    (1 : Fin 1 → ℝ), fun _ ↦ (1 / 2 : ℝ), (1 : Fin 1 → ℝ), rfl, ?_, zero_lt_one, ?_, ?_, ?_⟩
  · rw [LinearProgramming.isCentralPathPoint_iff]
    refine ⟨?_, ?_, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ mul_one 1⟩
    · ext i
      simp [Matrix.mulVec, dotProduct]
    · ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_two, Pi.add_apply, Pi.one_apply]
      norm_num
  · simp
  · simp
  · decide

/-- Concrete `2 × 3` full-row-rank LP central-path family (`∀ τ > 0`) and non-central-path
Newton step witness verifying non-vacuity of `IsNewtonKKTStep`, `isNewtonKKTStep_iff_schurNormal`,
and `existsUnique_isNewtonKKTStep_of_fullRowRank`. -/
theorem exists_centralPath_and_newtonStep_fin2_fin3 :
    ∃ (M : Matrix (Fin 2) (Fin 3) ℝ) (c : Fin 2 → ℝ) (Ξ : Fin 3 → ℝ)
      (Fcp : ℝ → Fin 3 → ℝ) (Θcp : ℝ → Fin 2 → ℝ) (slackCp : ℝ → Fin 3 → ℝ)
      (F0 slack0 rD rC dF dSlack : Fin 3 → ℝ) (rP dΘ : Fin 2 → ℝ),
      M.HasFullRowRank ∧
        (∀ τ, 0 < τ →
          LinearProgramming.IsCentralPathPoint M c Ξ τ (Fcp τ) (Θcp τ) (slackCp τ)) ∧
        (∀ i, 0 < F0 i ∧ 0 < slack0 i) ∧
        rC ≠ 0 ∧
        IsNewtonKKTStep M F0 slack0 rP rD rC dF dΘ dSlack := by
  let M : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i.1 = j.1 ∨ i.1 + 1 = j.1 then 1 else 0
  let c : Fin 2 → ℝ := fun _ ↦ (3 / 2 : ℝ)
  let Ξ : Fin 3 → ℝ := ![1, 2, 1]
  let Fcp : ℝ → Fin 3 → ℝ := fun _ ↦ ![1, 1 / 2, 1]
  let Θcp : ℝ → Fin 2 → ℝ := fun τ _ ↦ 1 - τ
  let slackCp : ℝ → Fin 3 → ℝ := fun τ ↦ ![τ, 2 * τ, τ]
  let F0 : Fin 3 → ℝ := ![1, 1, 1]
  let slack0 : Fin 3 → ℝ := ![1, 2, 1]
  let rP : Fin 2 → ℝ := 0
  let rD : Fin 3 → ℝ := 0
  let rC : Fin 3 → ℝ := ![1 / 2, 3 / 2, 1 / 2]
  let dF : Fin 3 → ℝ := ![1 / 8, -1 / 8, 1 / 8]
  let dΘ : Fin 2 → ℝ := ![5 / 8, 5 / 8]
  let dSlack : Fin 3 → ℝ := ![-5 / 8, -5 / 4, -5 / 8]
  refine ⟨M, c, Ξ, Fcp, Θcp, slackCp, F0, slack0, rD, rC, dF, dSlack, rP, dΘ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.hasFullRowRank_iff_surjective_mulVec]
    intro y
    refine ⟨![y 0, 0, y 1], ?_⟩
    ext i
    fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · intro τ hτ
    rw [LinearProgramming.isCentralPathPoint_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i
      fin_cases i <;>
        simp [M, Fcp, c, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        norm_num
    · ext i
      fin_cases i <;>
        simp [M, Θcp, slackCp, Ξ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · intro i
      fin_cases i <;> simp [Fcp]
    · intro i
      fin_cases i <;> simp [slackCp, hτ]
    · intro i
      fin_cases i <;> simp [Fcp, slackCp]
  · intro i
    fin_cases i <;> simp [F0, slack0]
  · intro h0
    have h00 := congrFun h0 0
    simp [rC] at h00
  · rw [isNewtonKKTStep_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext i
      fin_cases i <;>
        (rw [Pi.add_apply, Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two];
         simp [M, dΘ, dSlack, rD]; norm_num)
    · ext i
      fin_cases i <;>
        (rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three];
         simp [M, dF, rP]; norm_num)
    · ext i
      fin_cases i <;> simp [slack0, dF, F0, dSlack, rC] <;> norm_num

/-- Non-tautology witness: primal and dual feasible `Fin 2` point failing complementary slackness
is not an `IsLPKKTPoint`. -/
theorem exists_not_isLPKKTPoint_fin2 :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (c Ξ F Θ slack : Fin 2 → ℝ),
      LinearProgramming.IsPrimalFeasible M c F ∧
        LinearProgramming.IsDualFeasible M Ξ Θ ∧
        ¬ IsLPKKTPoint M c Ξ F Θ slack := by
  refine ⟨1, fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, ?_, ?_, ?_⟩
  · simp [LinearProgramming.isPrimalFeasible_iff]
  · rw [LinearProgramming.isDualFeasible_iff]
    intro j
    simp
  · intro h
    have h0 := h.compSlack 0
    norm_num at h0

end ErratumAndWitnesses

end Papers.arxiv_2604_11825

end
