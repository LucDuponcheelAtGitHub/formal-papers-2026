module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Belgacem, "A Bias-Corrected Weighted
   Logistic Model for Gene Regulatory Networks: Functional Equivalence with the
   Product-of-Logistics and Comparison with Weighted-Sum Formulations", arXiv:2606.04709,
   https://arxiv.org/abs/2606.04709. Original paper copyright (c) 2026 Ismail Belgacem, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2606_04709.Equilibrium

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Robustness of the Equilibrium Correspondence (§6.1)

Formalization of `prop:robustness_eq` (`eq:eq_dev_prod`–`eq:eq_dev_bound`) from Section 6.1 of
Ismail Belgacem, *A Bias-Corrected Weighted Logistic Model for Gene Regulatory Networks: Functional
Equivalence with the Product-of-Logistics and Comparison with Weighted-Sum Formulations*
(`arXiv:2606.04709`).

## Main declarations

- **Parameter-Jacobian operators (`eq:psi_def`, `eq:psi_rescale`)**:
  `RegulatoryNetwork.psiProd`, `RegulatoryNetwork.psiBcw`,
  `RegulatoryNetwork.psiProd_apply`, `RegulatoryNetwork.psiBcw_apply`,
  `RegulatoryNetwork.psi_apply_single`,
  `RegulatoryNetwork.psiBcw_eq_slopeRatioDiag_comp_psiProd`.
- **Implicit Function Theorem robustness (`prop:robustness_eq`)**:
  `RegulatoryNetwork.prop_robustness_eq`.

## Source correspondence

From `journal_paper.tex` (`arXiv:2606.04709`):

- Proposition 10, Eq. (55)–(59) (`journal_paper.tex:2204–2285`):
  `RegulatoryNetwork.psiProd`, `RegulatoryNetwork.psiBcw`,
  `RegulatoryNetwork.psi_apply_single`,
  `RegulatoryNetwork.psiBcw_eq_slopeRatioDiag_comp_psiProd`,
  `RegulatoryNetwork.prop_robustness_eq`.

## Formalization Notes

None.
-/

public section

open Filter Function Set
open scoped BigOperators ContDiff NNReal Topology

namespace Papers.arxiv_2606_04709

namespace RegulatoryNetwork

section Robustness

variable {n : ℕ} (G₀ : RegulatoryNetwork n)

/-- Product-of-logistics threshold parameter-Jacobian `Ψ^{prod}` (`eq:psi_def`):
`(Ψ^{prod} η)_i = ∑_k (w_{ik} κ_i λ / 2^{m_i + 1}) η_{ik}`. -/
@[nolint defsWithUnderscore]
noncomputable def psiProd : (Fin n → Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    ∑ k : Fin n,
      (G₀.w i k * G₀.κ i * G₀.lam / (2 : ℝ) ^ (G₀.inDegree i + 1)) •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ (Fin n → ℝ)) i))

/-- Bias-corrected weighted threshold parameter-Jacobian `Ψ^{bcw}` (`eq:psi_def`):
`(Ψ^{bcw} η)_i = ∑_k (w_{ik} κ_i λ (2^{m_i} - 1) / 4^{m_i}) η_{ik}`. -/
@[nolint defsWithUnderscore]
noncomputable def psiBcw : (Fin n → Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    ∑ k : Fin n,
      (G₀.w i k * G₀.κ i * G₀.lam * ((2 : ℝ) ^ G₀.inDegree i - 1) /
          (4 : ℝ) ^ G₀.inDegree i) •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ (Fin n → ℝ)) i))

/-- Coordinate evaluation of `psiProd`. -/
@[simp, grind =]
theorem psiProd_apply (η : Fin n → Fin n → ℝ) (i : Fin n) :
    G₀.psiProd η i =
      ∑ k : Fin n, (G₀.w i k * G₀.κ i * G₀.lam / (2 : ℝ) ^ (G₀.inDegree i + 1)) * η i k := by
  simp [psiProd]

/-- Coordinate evaluation of `psiBcw`. -/
@[simp, grind =]
theorem psiBcw_apply (η : Fin n → Fin n → ℝ) (i : Fin n) :
    G₀.psiBcw η i =
      ∑ k : Fin n, (G₀.w i k * G₀.κ i * G₀.lam * ((2 : ℝ) ^ G₀.inDegree i - 1) /
        (4 : ℝ) ^ G₀.inDegree i) * η i k := by
  simp [psiBcw]

/-- Entrywise Kronecker-delta evaluation of `psiProd` and `psiBcw` on unit perturbation
`e_{jk}` (`eq:psi_def`). -/
theorem psi_apply_single (i j k : Fin n) :
    let e_jk : Fin n → Fin n → ℝ := fun r s ↦ if r = j ∧ s = k then 1 else 0
    G₀.psiProd e_jk i =
        (if j = i then G₀.w i k * G₀.κ i * G₀.lam / (2 : ℝ) ^ (G₀.inDegree i + 1) else 0) ∧
      G₀.psiBcw e_jk i =
        (if j = i then
          G₀.w i k * G₀.κ i * G₀.lam * ((2 : ℝ) ^ G₀.inDegree i - 1) / (4 : ℝ) ^ G₀.inDegree i
        else 0) := by
  classical
  intro e_jk
  rw [psiProd_apply, psiBcw_apply]
  by_cases hji : j = i
  · subst hji
    have hp : (∑ s : Fin n,
        (G₀.w j s * G₀.κ j * G₀.lam / (2 : ℝ) ^ (G₀.inDegree j + 1)) * e_jk j s) =
        G₀.w j k * G₀.κ j * G₀.lam / (2 : ℝ) ^ (G₀.inDegree j + 1) := by
      rw [Finset.sum_eq_single k]
      · simp [e_jk]
      · intro s _ hsk; simp [e_jk, hsk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hb : (∑ s : Fin n,
        (G₀.w j s * G₀.κ j * G₀.lam * ((2 : ℝ) ^ G₀.inDegree j - 1) /
          (4 : ℝ) ^ G₀.inDegree j) * e_jk j s) =
        G₀.w j k * G₀.κ j * G₀.lam * ((2 : ℝ) ^ G₀.inDegree j - 1) /
          (4 : ℝ) ^ G₀.inDegree j := by
      rw [Finset.sum_eq_single k]
      · simp [e_jk]
      · intro s _ hsk; simp [e_jk, hsk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    simp [hp, hb]
  · have h0 : ∀ s : Fin n, e_jk i s = 0 := fun s ↦ by simp [e_jk, Ne.symm hji]
    simp [hji, h0]

/-- Row-wise rescaling identity `Ψ^{bcw} = D Ψ^{prod}` (`prop:robustness_eq`, `eq:psi_rescale`)
for `m_i ≥ 1`. -/
theorem psiBcw_eq_slopeRatioDiag_comp_psiProd (hm : ∀ i, 1 ≤ G₀.inDegree i) :
    G₀.psiBcw =
      (LinearMap.toContinuousLinearMap G₀.slopeRatioDiag.mulVecLin).comp G₀.psiProd := by
  ext η i
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, slopeRatioDiag_def, Matrix.mulVec_diagonal, psiBcw_apply,
    psiProd_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [slopeRatio_eq_div (hm i)]
  have h2ne : (2 : ℝ) ^ G₀.inDegree i ≠ 0 := by positivity
  have h4eq : (4 : ℝ) ^ G₀.inDegree i = ((2 : ℝ) ^ G₀.inDegree i) ^ 2 := by
    rw [← pow_mul, mul_comm (G₀.inDegree i) 2, pow_mul]; norm_num
  have h2eq : (2 : ℝ) ^ (G₀.inDegree i + 1) = 2 * (2 : ℝ) ^ G₀.inDegree i := by rw [pow_succ']
  rw [h4eq, h2eq]
  field_simp [h2ne]

private lemma mulVecLin_comp_nonsing_inv {M : Matrix (Fin n) (Fin n) ℝ} (hdet : M.det ≠ 0) :
    (LinearMap.toContinuousLinearMap M.mulVecLin : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) ∘L
      LinearMap.toContinuousLinearMap M⁻¹.mulVecLin =
      ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  ext v i
  simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hu]

private lemma nonsing_inv_comp_mulVecLin {M : Matrix (Fin n) (Fin n) ℝ} (hdet : M.det ≠ 0) :
    (LinearMap.toContinuousLinearMap M⁻¹.mulVecLin : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) ∘L
      LinearMap.toContinuousLinearMap M.mulVecLin =
      ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  ext v i
  simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hu]

private lemma isInvertible_toContinuousLinearMap_mulVecLin_of_det_ne_zero
    {M : Matrix (Fin n) (Fin n) ℝ} (hdet : M.det ≠ 0) :
    (LinearMap.toContinuousLinearMap M.mulVecLin : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).IsInvertible :=
  ContinuousLinearMap.IsInvertible.of_inverse
    (mulVecLin_comp_nonsing_inv hdet) (nonsing_inv_comp_mulVecLin hdet)

private lemma inverse_toContinuousLinearMap_mulVecLin_eq
    {M : Matrix (Fin n) (Fin n) ℝ} (hdet : M.det ≠ 0) :
    (LinearMap.toContinuousLinearMap M.mulVecLin : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).inverse =
      LinearMap.toContinuousLinearMap M⁻¹.mulVecLin :=
  ContinuousLinearMap.inverse_eq
    (mulVecLin_comp_nonsing_inv hdet) (nonsing_inv_comp_mulVecLin hdet)

private lemma second_order_taylor_isBigO {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {g : E₁ → E₂} {L : E₁ →L[ℝ] E₂}
    (hg : ContDiffAt ℝ 2 g 0) (hL : HasFDerivAt g L 0) :
    (fun η ↦ g η - g 0 - L η) =O[𝓝 0] (fun η ↦ ‖η‖ ^ 2) := by
  have hg1 : ContDiffAt ℝ 1 (fderiv ℝ g) 0 := hg.fderiv_right (by norm_num)
  obtain ⟨K, t, ht, hLip⟩ := hg1.exists_lipschitzOnWith
  have hdiff_ev : ∀ᶠ y in 𝓝 (0 : E₁), DifferentiableAt ℝ g y := by
    have hg1' : ContDiffAt ℝ (1 : ℕ∞ω) g 0 := hg.of_le (by norm_num)
    exact (hg1'.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  obtain ⟨r, hr_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem ht hdiff_ev)
  rw [Asymptotics.isBigO_iff]
  refine ⟨(K : ℝ), ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : E₁) hr_pos] with η hη
  have hη_norm : ‖η‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hη
  let φ : ℝ → E₂ := fun s ↦ g (s • η) - L (s • η)
  have hφ_diff : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ φ s := by
    intro s hs
    have hsη_ball : s • η ∈ Metric.ball (0 : E₁) r := by
      simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hs.1]
      calc s * ‖η‖ ≤ 1 * ‖η‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        _ = ‖η‖ := one_mul _
        _ < r := hη_norm
    have hgd : DifferentiableAt ℝ g (s • η) := (hball_sub hsη_ball).2
    have hsmul : HasDerivAt (fun τ : ℝ ↦ τ • η) η s := by
      simpa using (hasDerivAt_id s).smul_const η
    have h1 : HasDerivAt (fun τ : ℝ ↦ g (τ • η)) ((fderiv ℝ g (s • η)) η) s :=
      hgd.hasFDerivAt.comp_hasDerivAt s hsmul
    have h2 : HasDerivAt (fun τ : ℝ ↦ L (τ • η)) (L η) s :=
      (L.hasFDerivAt.comp_hasDerivAt s hsmul).congr_deriv (by simp)
    exact (h1.sub h2).differentiableAt
  have hφ_norm : ∀ s ∈ Icc (0 : ℝ) 1, ‖deriv φ s‖ ≤ (K : ℝ) * ‖η‖ ^ 2 := by
    intro s hs
    have hsη_ball : s • η ∈ Metric.ball (0 : E₁) r := by
      simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hs.1]
      calc s * ‖η‖ ≤ 1 * ‖η‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        _ = ‖η‖ := one_mul _
        _ < r := hη_norm
    have h0_ball : (0 : E₁) ∈ Metric.ball (0 : E₁) r := Metric.mem_ball_self hr_pos
    have hgd : DifferentiableAt ℝ g (s • η) := (hball_sub hsη_ball).2
    have hsmul : HasDerivAt (fun τ : ℝ ↦ τ • η) η s := by
      simpa using (hasDerivAt_id s).smul_const η
    have h1 : HasDerivAt (fun τ : ℝ ↦ g (τ • η)) ((fderiv ℝ g (s • η)) η) s :=
      hgd.hasFDerivAt.comp_hasDerivAt s hsmul
    have h2 : HasDerivAt (fun τ : ℝ ↦ L (τ • η)) (L η) s :=
      (L.hasFDerivAt.comp_hasDerivAt s hsmul).congr_deriv (by simp)
    have hφ_deriv : HasDerivAt φ ((fderiv ℝ g (s • η)) η - L η) s := h1.sub h2
    have hsub : (fderiv ℝ g (s • η)) η - L η = (fderiv ℝ g (s • η) - fderiv ℝ g 0) η := by
      simp [hL.fderiv]
    rw [hφ_deriv.deriv, hsub]
    have hlip_s :=
      hLip.dist_le_mul (hball_sub hsη_ball).1 (hball_sub h0_ball).1 (x := s • η) (y := 0)
    rw [dist_eq_norm, dist_zero_right] at hlip_s
    have hnorm_smul : ‖s • η‖ ≤ ‖η‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    calc ‖(fderiv ℝ g (s • η) - fderiv ℝ g 0) η‖
        ≤ ‖fderiv ℝ g (s • η) - fderiv ℝ g 0‖ * ‖η‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((K : ℝ) * ‖s • η‖) * ‖η‖ := mul_le_mul_of_nonneg_right hlip_s (norm_nonneg _)
      _ ≤ ((K : ℝ) * ‖η‖) * ‖η‖ := by gcongr
      _ = (K : ℝ) * ‖η‖ ^ 2 := by ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le hφ_diff hφ_norm
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simp only [φ, one_smul, zero_smul, map_zero, sub_zero, Real.norm_eq_abs, abs_one,
    mul_one] at hmvt
  rw [show g η - g 0 - L η = g η - L η - g 0 by abel]
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖η‖)] using hmvt

private lemma prodReg_withθ_add_eq (G₀ : RegulatoryNetwork n) (θ₀ : Matrix (Fin n) (Fin n) ℝ)
    (η : Fin n → Fin n → ℝ) (i : Fin n) (x : Fin n → ℝ) :
    (G₀.withθ (θ₀ + Matrix.of η)).prodReg i x = (G₀.withθ θ₀).prodReg i (x - η i) := by
  simp only [prodReg_def, activators_withθ, repressors_withθ, θ_withθ, lam_withθ,
    Matrix.add_apply, Matrix.of_apply, logisticAct_def, logisticRep_def, Pi.sub_apply]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 2; ring
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    congr 2; ring

private lemma bcwReg_withθ_add_eq (G₀ : RegulatoryNetwork n) (θ₀ : Matrix (Fin n) (Fin n) ℝ)
    (η : Fin n → Fin n → ℝ) (i : Fin n) (x : Fin n → ℝ) :
    (G₀.withθ (θ₀ + Matrix.of η)).bcwReg i x = (G₀.withθ θ₀).bcwReg i (x - η i) := by
  simp only [bcwReg_def, lam_withθ, weightedSum_def, w_withθ, θ_withθ, Matrix.add_apply,
    Matrix.of_apply, bcwBias_def, inDegree_withθ, Pi.sub_apply]
  congr 3
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Robustness of the equilibrium correspondence under threshold perturbations
(`prop:robustness_eq`): around nominal self-consistent thresholds `θ^0_{ij} = κ_j / (γ_j 2^{m_j})`
with shared equilibrium `x^* = G₀.canonicalEquilibrium`, if `J^{prod}(x^*)` and `J^{bcw}(x^*)` are
non-singular, then for small threshold perturbations `η : Fin n → Fin n → ℝ` there exist unique
smooth equilibrium branches `x̃^{prod}(η), x̃^{bcw}(η)` with leading-order IFT expansions
`(J^{prod})^{-1} Ψ^{prod} η + O(‖η‖^2)` and `(J^{bcw})^{-1} Ψ^{bcw} η + O(‖η‖^2)`, obeying
`Ψ^{bcw} = D Ψ^{prod}` and
`‖x̃^{bcw}(η) - x^*‖ ≤ ‖(J^{bcw})^{-1}‖ ‖D‖ ‖Ψ^{prod}‖ ‖η‖ + O(‖η‖^2)` with `‖D‖ ≤ 2`. -/
theorem prop_robustness_eq (hunit : G₀.IsUnitMagnitude) (hm : ∀ i, 1 ≤ G₀.inDegree i)
    (hlam : G₀.lam ≠ 0) (hγ : ∀ i, G₀.γ i ≠ 0)
    (hJprod : ((G₀.withθ (Matrix.of fun _ j ↦ G₀.canonicalEquilibrium j)).prodJacobian
      G₀.canonicalEquilibrium).det ≠ 0)
    (hJbcw : ((G₀.withθ (Matrix.of fun _ j ↦ G₀.canonicalEquilibrium j)).bcwJacobian
      G₀.canonicalEquilibrium).det ≠ 0) :
    let θ₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ j ↦ G₀.canonicalEquilibrium j
    let Gstar := G₀.withθ θ₀
    let xstar := G₀.canonicalEquilibrium
    let JProdInv : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
      LinearMap.toContinuousLinearMap (Gstar.prodJacobian xstar)⁻¹.mulVecLin
    let JBcwInv : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
      LinearMap.toContinuousLinearMap (Gstar.bcwJacobian xstar)⁻¹.mulVecLin
    let Dclm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
      LinearMap.toContinuousLinearMap Gstar.slopeRatioDiag.mulVecLin
    ∃ xProd xBcw : (Fin n → Fin n → ℝ) → (Fin n → ℝ),
      xProd 0 = xstar ∧
      xBcw 0 = xstar ∧
      ContDiffAt ℝ (⊤ : ℕ∞) xProd 0 ∧
      ContDiffAt ℝ (⊤ : ℕ∞) xBcw 0 ∧
      (∀ᶠ η in 𝓝 (0 : Fin n → Fin n → ℝ),
        (G₀.withθ (θ₀ + Matrix.of η)).prodVecField (xProd η) = 0 ∧
        (G₀.withθ (θ₀ + Matrix.of η)).bcwVecField (xBcw η) = 0) ∧
      (∀ᶠ v in 𝓝 ((0 : Fin n → Fin n → ℝ), xstar),
        ((G₀.withθ (θ₀ + Matrix.of v.1)).prodVecField v.2 = 0 ↔ xProd v.1 = v.2) ∧
        ((G₀.withθ (θ₀ + Matrix.of v.1)).bcwVecField v.2 = 0 ↔ xBcw v.1 = v.2)) ∧
      HasStrictFDerivAt xProd (JProdInv.comp Gstar.psiProd) 0 ∧
      HasStrictFDerivAt xBcw (JBcwInv.comp Gstar.psiBcw) 0 ∧
      (fun η ↦ xProd η - xstar - JProdInv (Gstar.psiProd η)) =O[𝓝 0] (fun η ↦ ‖η‖ ^ 2) ∧
      (fun η ↦ xBcw η - xstar - JBcwInv (Gstar.psiBcw η)) =O[𝓝 0] (fun η ↦ ‖η‖ ^ 2) ∧
      Gstar.psiBcw = Dclm.comp Gstar.psiProd ∧
      ‖Dclm‖ ≤ 2 ∧
      ∃ rem : (Fin n → Fin n → ℝ) → ℝ,
        rem =O[𝓝 0] (fun η ↦ ‖η‖ ^ 2) ∧
        ∀ η, ‖xBcw η - xstar‖ ≤ ‖JBcwInv‖ * ‖Dclm‖ * ‖Gstar.psiProd‖ * ‖η‖ + rem η := by
  intro θ₀ Gstar xstar JProdInv JBcwInv Dclm
  have hSC : Gstar.IsSelfConsistent := G₀.isSelfConsistent_withθ_canonicalEquilibrium
  have hm_star : ∀ i, 1 ≤ Gstar.inDegree i := fun i ↦ by simpa [Gstar] using hm i
  have hunit_star : Gstar.IsUnitMagnitude := hunit
  have hcanon : Gstar.canonicalEquilibrium = xstar := by
    ext i; simp [Gstar, xstar, canonicalEquilibrium_apply]
  have hprod0 : Gstar.prodVecField xstar = 0 := by
    rw [← hcanon]
    exact Gstar.prodVecField_canonicalEquilibrium hSC (fun i ↦ by simpa [Gstar] using hγ i)
  have hbcw0 : Gstar.bcwVecField xstar = 0 := by
    rw [← hcanon]
    exact Gstar.bcwVecField_canonicalEquilibrium hSC hm_star (by simpa [Gstar] using hlam)
      (fun i ↦ by simpa [Gstar] using hγ i)
  let FProd : (Fin n → Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) :=
    fun p ↦ (G₀.withθ (θ₀ + Matrix.of p.1)).prodVecField p.2
  let FBcw : (Fin n → Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) :=
    fun p ↦ (G₀.withθ (θ₀ + Matrix.of p.1)).bcwVecField p.2
  have hFProd_eq : FProd = fun p ↦ fun i ↦
      G₀.κ i * Gstar.prodReg i (p.2 - p.1 i) - G₀.γ i * p.2 i := by
    ext p i
    simp [FProd, Gstar, prodReg_withθ_add_eq]
  have hFBcw_eq : FBcw = fun p ↦ fun i ↦
      G₀.κ i * Gstar.bcwReg i (p.2 - p.1 i) - G₀.γ i * p.2 i := by
    ext p i
    simp [FBcw, Gstar, bcwVecField_apply, bcwReg_withθ_add_eq]
  have hFProd_cd : ContDiff ℝ (⊤ : ℕ∞) FProd := by
    rw [hFProd_eq]
    refine contDiff_pi.mpr fun i ↦ ?_
    have harg : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) ↦ p.2 - p.1 i) :=
      contDiff_snd.sub ((contDiff_apply ℝ (fun _ : Fin n ↦ (Fin n → ℝ)) i).comp contDiff_fst)
    exact (contDiff_const.mul ((Gstar.contDiff_prodReg i).comp harg)).sub
      (contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).comp contDiff_snd))
  have hFBcw_cd : ContDiff ℝ (⊤ : ℕ∞) FBcw := by
    rw [hFBcw_eq]
    refine contDiff_pi.mpr fun i ↦ ?_
    have harg : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) ↦ p.2 - p.1 i) :=
      contDiff_snd.sub ((contDiff_apply ℝ (fun _ : Fin n ↦ (Fin n → ℝ)) i).comp contDiff_fst)
    exact (contDiff_const.mul ((Gstar.contDiff_bcwReg i).comp harg)).sub
      (contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).comp contDiff_snd))
  have hFProd_inr : fderiv ℝ FProd (0, xstar) ∘L
      ContinuousLinearMap.inr ℝ (Fin n → Fin n → ℝ) (Fin n → ℝ) =
      LinearMap.toContinuousLinearMap (Gstar.prodJacobian xstar).mulVecLin := by
    have hcomp : HasFDerivAt (fun x : Fin n → ℝ ↦ FProd (0, x))
        (fderiv ℝ FProd (0, xstar) ∘L
          ContinuousLinearMap.inr ℝ (Fin n → Fin n → ℝ) (Fin n → ℝ)) xstar :=
      (hFProd_cd.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp xstar
        (hasFDerivAt_const (0 : Fin n → Fin n → ℝ) xstar |>.prodMk (hasFDerivAt_id xstar))
    have hfun : (fun x : Fin n → ℝ ↦ FProd (0, x)) = Gstar.prodVecField := by
      ext x i
      simp [FProd, Gstar]
    rw [hfun] at hcomp
    exact hcomp.unique (Gstar.hasFDerivAt_prodVecField_matrix xstar)
  have hFBcw_inr : fderiv ℝ FBcw (0, xstar) ∘L
      ContinuousLinearMap.inr ℝ (Fin n → Fin n → ℝ) (Fin n → ℝ) =
      LinearMap.toContinuousLinearMap (Gstar.bcwJacobian xstar).mulVecLin := by
    have hcomp : HasFDerivAt (fun x : Fin n → ℝ ↦ FBcw (0, x))
        (fderiv ℝ FBcw (0, xstar) ∘L
          ContinuousLinearMap.inr ℝ (Fin n → Fin n → ℝ) (Fin n → ℝ)) xstar :=
      (hFBcw_cd.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp xstar
        (hasFDerivAt_const (0 : Fin n → Fin n → ℝ) xstar |>.prodMk (hasFDerivAt_id xstar))
    have hfun : (fun x : Fin n → ℝ ↦ FBcw (0, x)) = Gstar.bcwVecField := by
      ext x i
      simp [FBcw, Gstar, bcwVecField_apply]
    rw [hfun] at hcomp
    exact hcomp.unique (Gstar.hasFDerivAt_bcwVecField_matrix xstar)
  have hInvProd : (fderiv ℝ FProd (0, xstar) ∘L
      ContinuousLinearMap.inr ℝ (Fin n → Fin n → ℝ) (Fin n → ℝ)).IsInvertible := by
    rw [hFProd_inr]
    exact isInvertible_toContinuousLinearMap_mulVecLin_of_det_ne_zero hJprod
  have hInvBcw : (fderiv ℝ FBcw (0, xstar) ∘L
      ContinuousLinearMap.inr ℝ (Fin n → Fin n → ℝ) (Fin n → ℝ)).IsInvertible := by
    rw [hFBcw_inr]
    exact isInvertible_toContinuousLinearMap_mulVecLin_of_det_ne_zero hJbcw
  have hFProd_inl : fderiv ℝ FProd (0, xstar) ∘L
      ContinuousLinearMap.inl ℝ (Fin n → Fin n → ℝ) (Fin n → ℝ) = -Gstar.psiProd := by
    have hcomp : HasFDerivAt (fun η : Fin n → Fin n → ℝ ↦ FProd (η, xstar))
        (fderiv ℝ FProd (0, xstar) ∘L
          ContinuousLinearMap.inl ℝ (Fin n → Fin n → ℝ) (Fin n → ℝ)) 0 :=
      (hFProd_cd.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp 0
        ((hasFDerivAt_id (0 : Fin n → Fin n → ℝ)).prodMk (hasFDerivAt_const xstar 0))
    have hcoord :
        HasFDerivAt (fun η : Fin n → Fin n → ℝ ↦ FProd (η, xstar)) (-Gstar.psiProd) 0 := by
      rw [hasFDerivAt_pi']
      intro i
      have hreg_d : HasFDerivAt (fun η : Fin n → Fin n → ℝ ↦ Gstar.prodReg i (xstar - η i))
          (-(fderiv ℝ (Gstar.prodReg i) xstar).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ (Fin n → ℝ)) i)) 0 := by
        have hlin : HasFDerivAt (fun η : Fin n → Fin n → ℝ ↦ xstar - η i)
            (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ (Fin n → ℝ)) i)) 0 :=
          ((hasFDerivAt_const xstar 0).sub
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ (Fin n → ℝ)) i).hasFDerivAt
            ).congr_fderiv (by simp)
        have hgd : HasFDerivAt (Gstar.prodReg i) (fderiv ℝ (Gstar.prodReg i) xstar)
            (xstar - (0 : Fin n → Fin n → ℝ) i) := by
          simpa using ((Gstar.contDiff_prodReg i (k := (1 : ℕ∞))).differentiable (by simp)
            xstar).hasFDerivAt
        refine (hgd.comp 0 hlin).congr_fderiv ?_
        ext η; simp
      have hscaled : HasFDerivAt (fun η : Fin n → Fin n → ℝ ↦ FProd (η, xstar) i)
          (G₀.κ i • -((fderiv ℝ (Gstar.prodReg i) xstar).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ (Fin n → ℝ)) i))) 0 :=
        ((hreg_d.const_mul (G₀.κ i)).sub_const
          (G₀.γ i * xstar i)).congr_of_eventuallyEq (.of_forall fun η ↦ by rw [hFProd_eq])
      refine hscaled.congr_fderiv ?_
      ext η
      have hv : η i = ∑ l : Fin n, η i l • (Pi.single l (1 : ℝ) : Fin n → ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have hfd_sum : (fderiv ℝ (Gstar.prodReg i) xstar) (η i) =
          ∑ l : Fin n, η i l * (fderiv ℝ (Gstar.prodReg i) xstar) (Pi.single l 1) := by
        conv_lhs => rw [hv]
        simp only [map_sum, map_smul, smul_eq_mul]
      change G₀.κ i * -((fderiv ℝ (Gstar.prodReg i) xstar) (η i)) = -(Gstar.psiProd η i)
      rw [hfd_sum, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, psiProd_apply,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hl : l ∈ Gstar.regulators i
      · have hcp : Gstar.IsCriticalPointAt i xstar :=
          hcanon ▸ Gstar.isCriticalPointAt_canonicalEquilibrium hSC i
        rw [Gstar.fderiv_prodReg_apply_single_at_criticalPoint hl hcp]
        have hwabs : |Gstar.w i l| = 1 := hunit_star i l (Gstar.mem_regulators_iff.mp hl)
        have hwsign : (if 0 < Gstar.w i l then (1 : ℝ) else -1) = Gstar.w i l := by
          split_ifs with hpos'
          · rw [abs_of_pos hpos'] at hwabs; exact hwabs.symm
          · have hneg : Gstar.w i l < 0 :=
              lt_of_le_of_ne (not_lt.mp hpos') (Gstar.mem_regulators_iff.mp hl)
            rw [abs_of_neg hneg] at hwabs; linarith
        simp only [Gstar, w_withθ, κ_withθ, lam_withθ, inDegree_withθ] at hwsign ⊢
        rw [hwsign]
        ring
      · have hw0 : Gstar.w i l = 0 := by rw [mem_regulators_iff, not_not] at hl; exact hl
        rw [Gstar.fderiv_prodReg_apply_single i l xstar]
        simp only [Gstar, w_withθ, hl, ↓reduceIte] at hw0 ⊢
        rw [hw0]
        ring
    exact hcomp.unique hcoord
  have hFBcw_inl : fderiv ℝ FBcw (0, xstar) ∘L
      ContinuousLinearMap.inl ℝ (Fin n → Fin n → ℝ) (Fin n → ℝ) = -Gstar.psiBcw := by
    have hcomp : HasFDerivAt (fun η : Fin n → Fin n → ℝ ↦ FBcw (η, xstar))
        (fderiv ℝ FBcw (0, xstar) ∘L
          ContinuousLinearMap.inl ℝ (Fin n → Fin n → ℝ) (Fin n → ℝ)) 0 :=
      (hFBcw_cd.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp 0
        ((hasFDerivAt_id (0 : Fin n → Fin n → ℝ)).prodMk (hasFDerivAt_const xstar 0))
    have hcoord :
        HasFDerivAt (fun η : Fin n → Fin n → ℝ ↦ FBcw (η, xstar)) (-Gstar.psiBcw) 0 := by
      rw [hasFDerivAt_pi']
      intro i
      have hreg_d : HasFDerivAt (fun η : Fin n → Fin n → ℝ ↦ Gstar.bcwReg i (xstar - η i))
          (-(fderiv ℝ (Gstar.bcwReg i) xstar).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ (Fin n → ℝ)) i)) 0 := by
        have hlin : HasFDerivAt (fun η : Fin n → Fin n → ℝ ↦ xstar - η i)
            (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ (Fin n → ℝ)) i)) 0 :=
          ((hasFDerivAt_const xstar 0).sub
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ (Fin n → ℝ)) i).hasFDerivAt
            ).congr_fderiv (by simp)
        have hgd : HasFDerivAt (Gstar.bcwReg i) (fderiv ℝ (Gstar.bcwReg i) xstar)
            (xstar - (0 : Fin n → Fin n → ℝ) i) := by
          simpa using ((Gstar.contDiff_bcwReg i (k := (1 : ℕ∞))).differentiable (by simp)
            xstar).hasFDerivAt
        refine (hgd.comp 0 hlin).congr_fderiv ?_
        ext η; simp
      have hscaled : HasFDerivAt (fun η : Fin n → Fin n → ℝ ↦ FBcw (η, xstar) i)
          (G₀.κ i • -((fderiv ℝ (Gstar.bcwReg i) xstar).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ (Fin n → ℝ)) i))) 0 :=
        ((hreg_d.const_mul (G₀.κ i)).sub_const
          (G₀.γ i * xstar i)).congr_of_eventuallyEq (.of_forall fun η ↦ by rw [hFBcw_eq])
      refine hscaled.congr_fderiv ?_
      ext η
      have hv : η i = ∑ l : Fin n, η i l • (Pi.single l (1 : ℝ) : Fin n → ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have hfd_sum : (fderiv ℝ (Gstar.bcwReg i) xstar) (η i) =
          ∑ l : Fin n, η i l * (fderiv ℝ (Gstar.bcwReg i) xstar) (Pi.single l 1) := by
        conv_lhs => rw [hv]
        simp only [map_sum, map_smul, smul_eq_mul]
      change G₀.κ i * -((fderiv ℝ (Gstar.bcwReg i) xstar) (η i)) = -(Gstar.psiBcw η i)
      rw [hfd_sum, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, psiBcw_apply,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hcp : Gstar.IsCriticalPointAt i xstar :=
        hcanon ▸ Gstar.isCriticalPointAt_canonicalEquilibrium hSC i
      rw [Gstar.fderiv_bcwReg_apply_single_at_criticalPoint (hm_star i) (by
        simpa [Gstar] using hlam) hcp]
      simp only [Gstar, w_withθ, κ_withθ, lam_withθ, inDegree_withθ]
      ring
    exact hcomp.unique hcoord
  have hcd_p : ContDiffAt ℝ (⊤ : ℕ∞) FProd (0, xstar) := hFProd_cd.contDiffAt
  have hcd_b : ContDiffAt ℝ (⊤ : ℕ∞) FBcw (0, xstar) := hFBcw_cd.contDiffAt
  let xProd := hcd_p.implicitFunction (by simp) hInvProd
  let xBcw := hcd_b.implicitFunction (by simp) hInvBcw
  have hxP0 : xProd 0 = xstar := hcd_p.implicitFunction_apply_self (by simp) hInvProd
  have hxB0 : xBcw 0 = xstar := hcd_b.implicitFunction_apply_self (by simp) hInvBcw
  have hFProd0 : FProd (0, xstar) = 0 := by
    simpa [FProd, Gstar] using hprod0
  have hFBcw0 : FBcw (0, xstar) = 0 := by
    simpa [FBcw, Gstar] using hbcw0
  have hevP := hcd_p.eventually_apply_implicitFunction (by simp) hInvProd
  have hevB := hcd_b.eventually_apply_implicitFunction (by simp) hInvBcw
  have hevIffP := hcd_p.eventually_apply_eq_iff_implicitFunction (by simp) hInvProd
  have hevIffB := hcd_b.eventually_apply_eq_iff_implicitFunction (by simp) hInvBcw
  have hderivP0 := hcd_p.hasStrictFDerivAt_implicitFunction (by simp) hInvProd
  have hderivB0 := hcd_b.hasStrictFDerivAt_implicitFunction (by simp) hInvBcw
  have hInvProd_eq : -(fderiv ℝ FProd (0, xstar) ∘L
      ContinuousLinearMap.inr ℝ (Fin n → Fin n → ℝ) (Fin n → ℝ)).inverse ∘L
      (fderiv ℝ FProd (0, xstar) ∘L
      ContinuousLinearMap.inl ℝ (Fin n → Fin n → ℝ) (Fin n → ℝ)) =
      JProdInv.comp Gstar.psiProd := by
    have hinv : (fderiv ℝ FProd (0, xstar) ∘L
        ContinuousLinearMap.inr ℝ (Fin n → Fin n → ℝ) (Fin n → ℝ)).inverse = JProdInv := by
      rw [hFProd_inr]
      exact inverse_toContinuousLinearMap_mulVecLin_eq hJprod
    rw [hFProd_inl, hinv]
    ext η i
    simp
  have hInvBcw_eq : -(fderiv ℝ FBcw (0, xstar) ∘L
      ContinuousLinearMap.inr ℝ (Fin n → Fin n → ℝ) (Fin n → ℝ)).inverse ∘L
      (fderiv ℝ FBcw (0, xstar) ∘L
      ContinuousLinearMap.inl ℝ (Fin n → Fin n → ℝ) (Fin n → ℝ)) =
      JBcwInv.comp Gstar.psiBcw := by
    have hinv : (fderiv ℝ FBcw (0, xstar) ∘L
        ContinuousLinearMap.inr ℝ (Fin n → Fin n → ℝ) (Fin n → ℝ)).inverse = JBcwInv := by
      rw [hFBcw_inr]
      exact inverse_toContinuousLinearMap_mulVecLin_eq hJbcw
    rw [hFBcw_inl, hinv]
    ext η i
    simp
  rw [hInvProd_eq] at hderivP0
  rw [hInvBcw_eq] at hderivB0
  have hcd_xP : ContDiffAt ℝ (⊤ : ℕ∞) xProd 0 :=
    hcd_p.contDiffAt_implicitFunction (by simp) hInvProd
  have hcd_xB : ContDiffAt ℝ (⊤ : ℕ∞) xBcw 0 :=
    hcd_b.contDiffAt_implicitFunction (by simp) hInvBcw
  have hO_P : (fun η ↦ xProd η - xstar - JProdInv (Gstar.psiProd η)) =O[𝓝 0]
      (fun η ↦ ‖η‖ ^ 2) := by
    simpa [hxP0] using second_order_taylor_isBigO (hcd_xP.of_le (by simp)) hderivP0.hasFDerivAt
  have hO_B : (fun η ↦ xBcw η - xstar - JBcwInv (Gstar.psiBcw η)) =O[𝓝 0]
      (fun η ↦ ‖η‖ ^ 2) := by
    simpa [hxB0] using second_order_taylor_isBigO (hcd_xB.of_le (by simp)) hderivB0.hasFDerivAt
  have hrescale := Gstar.psiBcw_eq_slopeRatioDiag_comp_psiProd hm_star
  have hDnorm := Gstar.slopeRatioDiagCLM_opNorm_le hm_star
  refine ⟨xProd, xBcw, hxP0, hxB0, hcd_xP, hcd_xB, ?_, ?_, hderivP0, hderivB0, hO_P, hO_B,
    hrescale, hDnorm, fun η ↦ ‖xBcw η - xstar - JBcwInv (Gstar.psiBcw η)‖, hO_B.norm_left, ?_⟩
  · filter_upwards [hevP, hevB] with η hP hB
    exact ⟨by simpa [FProd, hFProd0] using hP, by simpa [FBcw, hFBcw0] using hB⟩
  · filter_upwards [hevIffP, hevIffB] with v hP hB
    exact ⟨by simpa [FProd, hFProd0] using hP, by simpa [FBcw, hFBcw0] using hB⟩
  · intro η
    have hsplit : xBcw η - xstar =
        JBcwInv (Gstar.psiBcw η) + (xBcw η - xstar - JBcwInv (Gstar.psiBcw η)) := by abel
    have hlead : ‖JBcwInv (Gstar.psiBcw η)‖ ≤ ‖JBcwInv‖ * ‖Dclm‖ * ‖Gstar.psiProd‖ * ‖η‖ := by
      rw [hrescale, ContinuousLinearMap.comp_apply]
      calc ‖JBcwInv (Dclm (Gstar.psiProd η))‖
          ≤ ‖JBcwInv‖ * ‖Dclm (Gstar.psiProd η)‖ := JBcwInv.le_opNorm _
        _ ≤ ‖JBcwInv‖ * (‖Dclm‖ * ‖Gstar.psiProd η‖) :=
            mul_le_mul_of_nonneg_left (Dclm.le_opNorm _) (norm_nonneg _)
        _ ≤ ‖JBcwInv‖ * (‖Dclm‖ * (‖Gstar.psiProd‖ * ‖η‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Gstar.psiProd.le_opNorm _) (norm_nonneg _))
              (norm_nonneg _)
        _ = ‖JBcwInv‖ * ‖Dclm‖ * ‖Gstar.psiProd‖ * ‖η‖ := by ring
    calc ‖xBcw η - xstar‖
        ≤ ‖JBcwInv (Gstar.psiBcw η)‖ + ‖xBcw η - xstar - JBcwInv (Gstar.psiBcw η)‖ := by
          conv_lhs => rw [hsplit]
          exact norm_add_le _ _
      _ ≤ ‖JBcwInv‖ * ‖Dclm‖ * ‖Gstar.psiProd‖ * ‖η‖ +
            ‖xBcw η - xstar - JBcwInv (Gstar.psiBcw η)‖ := by gcongr

end Robustness

end RegulatoryNetwork

end Papers.arxiv_2606_04709
