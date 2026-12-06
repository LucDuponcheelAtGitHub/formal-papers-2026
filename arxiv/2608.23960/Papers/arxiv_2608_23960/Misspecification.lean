module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You-Gan Wang, Jinran Wu, Geoffrey J.
   McLachlan, "Learning from Uncertainty-dependent Missing Labels for Semi-supervised
   Classification", arXiv:2608.23960v1, https://arxiv.org/abs/2608.23960. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23960.InformationDecomp

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Working-Model Misspecification, Godambe Partitions, and Louis Identity

Section 3.2 of Wang, Wu, and McLachlan (`arXiv:2608.23960v1`) under
standard Lean axioms on `(Ω, mΩ, P₀)`: working estimating functions (`estScoreTheta`,
`estScoreXi`, `estScoreJoint`), Fréchet-derivative Godambe sensitivity and variability matrices
(`sensitivityMatrix`, `sensitivityBlockThetaPC`, `sensitivityBlockThetaMech`,
`sensitivityBlockTheta_eq_add`, `variabilityMatrix`, `variabilityMatrix_fromBlocks`), working
conditional score covariance (`workingCondMeanScore`, `workingCondVarMatrix`, `misspecICC`,
`misspecIUC`, `misspecIMissWeighted`, `misspecIMech`), and Louis second-derivative identities
(`hasFDerivAt_posteriorProb`, `hasFDerivAt_marginalScore_eq`, `hasDerivAt_marginalScore_eq`,
`fderiv_marginalScore_eq`, `fderiv_marginalScore_eq_add_workingCondVarMatrix`).

## Main declarations
`estScoreTheta`, `estScoreXi`, `estScoreJoint`, `estScoreJoint_eq_fderiv_obsUnitLogLik`,
`sensitivityMatrix`, `sensitivityBlockThetaPC`, `sensitivityBlockThetaMech`,
`sensitivityBlockTheta_eq_add`, `sensitivityMatrix_fromBlocks`,
`isSymm_sensitivityMatrix_of_hessian`, `variabilityMatrix`, `posSemidef_variabilityMatrix`,
`variabilityMatrix_fromBlocks`, `variabilityBlockTheta_sigmoid`, `misspecICC`, `misspecIUC`,
`workingCondMeanScore`, `workingCondVarMatrix`, `posSemidef_workingCondVarMatrix`,
`measurable_posteriorProb`, `misspecIMissWeighted`, `posSemidef_misspecIMissWeighted`,
`misspecIMech`, `hasFDerivAt_posteriorProb`, `hasDerivAt_posteriorProb`,
`hasFDerivAt_marginalScore_eq`, `hasDerivAt_marginalScore_eq`, `fderiv_marginalScore_eq`,
`fderiv_marginalScore_eq_add_workingCondVarMatrix`.

## Source correspondence
Section 3.2 in `AoS_2026-07_.tex`: `\psi_\theta`,
`\psi_\xi`, `\psi`, `A`, `B`, `A_{\theta\theta}^{\mathrm{pc}}`, `A_{\theta\theta}^{\mathrm{mech}}`,
`\widetilde{\mathcal I}_{CC}`, `\widetilde{\mathcal I}_{UC}`,
`\widetilde{\mathcal I}_{CC}^{(\mathrm{miss}, r_0)}`, and `\widetilde{\mathcal I}_{\mathrm{mech}}`.
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped MatrixOrder BigOperators Matrix Topology ENNReal
namespace Papers.arxiv_2608_23960

/-! ### 1. Working Estimating Functions -/

section WorkingScores
variable {Ω ι₁ ι₂ 𝒴 : Type*} {g : ℕ}
/-- Working `θ`-block estimating function `(1 - M) S_c + M S_y + q \dot η_θ`. -/
def estScoreTheta (S_c S_y : Ω → ι₁ → ℝ) (M : Ω → Bool) (q : Ω → ℝ) (η_dot_θ : Ω → ι₁ → ℝ)
    (ω : Ω) (i : ι₁) : ℝ := obsScore S_c S_y M q η_dot_θ ω i
/-- Definitional unfolding of `estScoreTheta`. -/
lemma estScoreTheta_def (S_c S_y : Ω → ι₁ → ℝ) (M : Ω → Bool) (q : Ω → ℝ)
    (η_dot_θ : Ω → ι₁ → ℝ) (ω : Ω) (i : ι₁) :
    estScoreTheta S_c S_y M q η_dot_θ ω i = obsScore S_c S_y M q η_dot_θ ω i := by rfl
/-- Pointwise evaluation of `estScoreTheta`. -/
@[simp, grind =] lemma estScoreTheta_apply (S_c S_y : Ω → ι₁ → ℝ) (M : Ω → Bool) (q : Ω → ℝ)
    (η_dot_θ : Ω → ι₁ → ℝ) (ω : Ω) (i : ι₁) :
    estScoreTheta S_c S_y M q η_dot_θ ω i = obsScore S_c S_y M q η_dot_θ ω i := by rfl
/-- Evaluation of `estScoreTheta` when `M ω = true`. -/
lemma estScoreTheta_true (S_c S_y : Ω → ι₁ → ℝ) {M : Ω → Bool} (q : Ω → ℝ)
    (η_dot_θ : Ω → ι₁ → ℝ) {ω : Ω} (hM : M ω = true) (i : ι₁) :
    estScoreTheta S_c S_y M q η_dot_θ ω i = S_y ω i + q ω * η_dot_θ ω i := by simp [hM]
/-- Evaluation of `estScoreTheta` when `M ω = false`. -/
lemma estScoreTheta_false (S_c S_y : Ω → ι₁ → ℝ) {M : Ω → Bool} (q : Ω → ℝ)
    (η_dot_θ : Ω → ι₁ → ℝ) {ω : Ω} (hM : M ω = false) (i : ι₁) :
    estScoreTheta S_c S_y M q η_dot_θ ω i = S_c ω i + q ω * η_dot_θ ω i := by simp [hM]
/-- Working `ξ`-block estimating function `q(M, Y) ∂_ξ η(Y)`. -/
def estScoreXi (q : Ω → ℝ) (η_dot_ξ : Ω → ι₂ → ℝ) (ω : Ω) (j : ι₂) : ℝ := q ω * η_dot_ξ ω j
/-- Definitional unfolding of `estScoreXi`. -/
lemma estScoreXi_def (q : Ω → ℝ) (η_dot_ξ : Ω → ι₂ → ℝ) (ω : Ω) (j : ι₂) :
    estScoreXi q η_dot_ξ ω j = q ω * η_dot_ξ ω j := by rfl
/-- Entrywise evaluation of `estScoreXi`. -/
@[simp, grind =] lemma estScoreXi_apply (q : Ω → ℝ) (η_dot_ξ : Ω → ι₂ → ℝ) (ω : Ω) (j : ι₂) :
    estScoreXi q η_dot_ξ ω j = q ω * η_dot_ξ ω j := by rfl
/-- Logistic-link specialization of `estScoreTheta`. -/
theorem estScoreTheta_sigmoid (S_c S_y : Ω → ι₁ → ℝ) (M : Ω → Bool) (η : Ω → ℝ)
    (η_dot_θ : Ω → ι₁ → ℝ) : estScoreTheta S_c S_y M (fun ω ↦ mechResidual Real.sigmoid
        (fun t ↦ Real.sigmoid t * (1 - Real.sigmoid t)) (η ω) (M ω)) η_dot_θ =
      estScoreTheta S_c S_y M (fun ω ↦ mInd (M ω) - Real.sigmoid (η ω)) η_dot_θ := by
  ext ω i; simp [mechResidual_sigmoid]
/-- Logistic-link specialization of `estScoreXi`. -/
theorem estScoreXi_sigmoid (M : Ω → Bool) (η : Ω → ℝ) (η_dot_ξ : Ω → ι₂ → ℝ) :
    estScoreXi (fun ω ↦ mechResidual Real.sigmoid
        (fun t ↦ Real.sigmoid t * (1 - Real.sigmoid t)) (η ω) (M ω)) η_dot_ξ =
      estScoreXi (fun ω ↦ mInd (M ω) - Real.sigmoid (η ω)) η_dot_ξ := by
  ext ω j; simp [mechResidual_sigmoid]
/-- Stacked joint estimating function `(\psi_θᵀ, \psi_ξᵀ)ᵀ` on `ι₁ ⊕ ι₂`. -/
def estScoreJoint (ψ_θ : Ω → ι₁ → ℝ) (ψ_ξ : Ω → ι₂ → ℝ) (ω : Ω) : ι₁ ⊕ ι₂ → ℝ :=
  Sum.elim (ψ_θ ω) (ψ_ξ ω)
/-- Definitional unfolding of `estScoreJoint`. -/
lemma estScoreJoint_def (ψ_θ : Ω → ι₁ → ℝ) (ψ_ξ : Ω → ι₂ → ℝ) (ω : Ω) :
    estScoreJoint ψ_θ ψ_ξ ω = Sum.elim (ψ_θ ω) (ψ_ξ ω) := by rfl
/-- Evaluation of `estScoreJoint` on `Sum.inl i`. -/
@[simp, grind =] lemma estScoreJoint_inl (ψ_θ : Ω → ι₁ → ℝ) (ψ_ξ : Ω → ι₂ → ℝ) (ω : Ω)
    (i : ι₁) : estScoreJoint ψ_θ ψ_ξ ω (Sum.inl i) = ψ_θ ω i := by rfl
/-- Evaluation of `estScoreJoint` on `Sum.inr j`. -/
@[simp, grind =] lemma estScoreJoint_inr (ψ_θ : Ω → ι₁ → ℝ) (ψ_ξ : Ω → ι₂ → ℝ) (ω : Ω)
    (j : ι₂) : estScoreJoint ψ_θ ψ_ξ ω (Sum.inr j) = ψ_ξ ω j := by rfl

/-- Partial Fréchet derivative of `s ↦ obsUnitLogLik p (missingProb h η) θ s y z m` wrt `ξ`. -/
theorem hasFDerivAt_obsUnitLogLik_xi {Θ Ξ : Type*} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    {p : Θ → 𝒴 → Fin g → ℝ} {h h' : ℝ → ℝ} {η : Θ → Ξ → 𝒴 → ℝ} {θ : Θ} {ξ : Ξ} {y : 𝒴}
    {z : Fin g} {m : Bool} {η_dot : StrongDual ℝ Ξ} (hp_pos : ∀ w : Fin g, 0 < p θ y w)
    (hη_diff : HasFDerivAt (fun s ↦ η θ s y) η_dot ξ) (hh_diff : HasDerivAt h (h' (η θ ξ y))
      (η θ ξ y)) (hh_pos : 0 < h (η θ ξ y)) (hh_lt_one : h (η θ ξ y) < 1) :
    HasFDerivAt (fun s ↦ obsUnitLogLik p (missingProb h η) θ s y z m)
      (mechResidual h h' (η θ ξ y) m • η_dot) ξ := by
  have hr_diff : HasFDerivAt (fun s ↦ missingProb h η θ s y) (h' (η θ ξ y) • η_dot) ξ := by
    simp_rw [missingProb_def]
    exact hh_diff.comp_hasFDerivAt ξ hη_diff
  have hh_ne := hh_pos.ne'; have h1_ne := (sub_pos.2 hh_lt_one).ne'
  cases m
  · have hlog := ((hasFDerivAt_const (p θ y z) ξ).fun_mul
      ((hasFDerivAt_const (1 : ℝ) ξ).fun_sub hr_diff)).log
        (by simp only [missingProb_def]; exact mul_ne_zero (hp_pos z).ne' h1_ne)
    rw [show (fun s ↦ obsUnitLogLik p (missingProb h η) θ s y z false) = fun s ↦ Real.log
      (p θ y z * (1 - missingProb h η θ s y)) from funext fun s ↦ obsUnitLogLik_false ..]
    refine hlog.congr_fderiv ?_; ext v; simp only [mechResidual_false hh_ne, missingProb_def,
      smul_apply, add_apply, neg_apply, zero_apply, smul_eq_mul, mul_zero, add_zero, zero_sub]
    have hpz_ne := (hp_pos z).ne'; field_simp
  · have hm_pos := marginalDensity_pos_of_pos (lt_of_le_of_lt (Nat.zero_le _) z.isLt) hp_pos
    have hlog := ((hasFDerivAt_const (marginalDensity p θ y) ξ).fun_mul hr_diff).log
      (by simp only [missingProb_def]; exact mul_ne_zero hm_pos.ne' hh_ne)
    rw [show (fun s ↦ obsUnitLogLik p (missingProb h η) θ s y z true) = fun s ↦ Real.log
      (marginalDensity p θ y * missingProb h η θ s y) from funext fun s ↦ obsUnitLogLik_true ..]
    refine hlog.congr_fderiv ?_; ext v; simp only [mechResidual_true hh_lt_one.ne, missingProb_def,
      smul_apply, add_apply, zero_apply, smul_eq_mul, mul_zero, add_zero]
    have hm_ne := hm_pos.ne'; field_simp

/-- Joint Fréchet derivative of `(t, s) ↦ obsUnitLogLik p (missingProb h η) t s y z m`. -/
theorem hasFDerivAt_obsUnitLogLik_joint {Θ Ξ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ] {p : Θ → 𝒴 → Fin g → ℝ} {h h' : ℝ → ℝ}
    {η : Θ → Ξ → 𝒴 → ℝ} {θ : Θ} {ξ : Ξ} {y : 𝒴} {z : Fin g} {m : Bool}
    {p_dot : Fin g → StrongDual ℝ Θ} {η_dot : StrongDual ℝ (Θ × Ξ)}
    (hp_diff : ∀ w : Fin g, HasFDerivAt (fun t ↦ p t y w) (p_dot w) θ)
    (hp_pos : ∀ w : Fin g, 0 < p θ y w)
    (hη_diff : HasFDerivAt (fun u : Θ × Ξ ↦ η u.1 u.2 y) η_dot (θ, ξ))
    (hh_diff : HasDerivAt h (h' (η θ ξ y)) (η θ ξ y)) (hh_pos : 0 < h (η θ ξ y))
    (hh_lt_one : h (η θ ξ y) < 1) : HasFDerivAt (fun u : Θ × Ξ ↦
      obsUnitLogLik p (missingProb h η) u.1 u.2 y z m) ((((1 - mInd m) • ((p θ y z)⁻¹ • p_dot z) +
        mInd m • (∑ w : Fin g, posteriorProb p θ y w • ((p θ y w)⁻¹ • p_dot w))).comp
          (ContinuousLinearMap.fst ℝ Θ Ξ)) + mechResidual h h' (η θ ξ y) m • η_dot) (θ, ξ) := by
  let p' : Θ × Ξ → 𝒴 → Fin g → ℝ := fun u y' w ↦ p u.1 y' w
  let η' : Θ × Ξ → Unit → 𝒴 → ℝ := fun u _ y' ↦ η u.1 u.2 y'
  have h_joint := hasFDerivAt_obsUnitLogLik (p := p') (h := h) (h' := h') (η := η') (θ := (θ, ξ))
    (ξ := ()) (y := y) (z := z) (m := m) (p_dot := fun w ↦
      (p_dot w).comp (ContinuousLinearMap.fst ℝ Θ Ξ)) (fun w ↦ by
      simpa [Function.comp_def, p'] using
        (hp_diff w).comp (θ, ξ) (ContinuousLinearMap.fst ℝ Θ Ξ).hasFDerivAt)
    hp_pos hη_diff hh_diff hh_pos hh_lt_one
  rw [show (fun u : Θ × Ξ ↦ obsUnitLogLik p' (missingProb h η') u () y z m) =
      fun u : Θ × Ξ ↦ obsUnitLogLik p (missingProb h η) u.1 u.2 y z m from by
    ext u; cases m <;> simp [obsUnitLogLik_def, marginalDensity_def, p', η', missingProb_def]]
    at h_joint
  refine h_joint.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hpost : ∀ w, posteriorProb p' (θ, ξ) y w = posteriorProb p θ y w := fun _ ↦ by
    simp only [posteriorProb_def, marginalDensity_def, p']
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', smul_apply,
    FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, p', η', hpost]

/-- On `Θ × Ξ`, `estScoreJoint` along `e₁ : ι₁ → Θ`, `e₂ : ι₂ → Ξ` equals both the joint
Fréchet derivative of `obsUnitLogLik` and `Sum.elim` of its partial derivatives. -/
theorem estScoreJoint_eq_fderiv_obsUnitLogLik {Θ Ξ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ] {p : Θ → 𝒴 → Fin g → ℝ}
    {h h' : ℝ → ℝ} {η : Θ → Ξ → 𝒴 → ℝ} {θ : Θ} {ξ : Ξ} {Y : Ω → 𝒴} {Z : Ω → Fin g}
    {M : Ω → Bool} {ω : Ω} (e₁ : ι₁ → Θ) (e₂ : ι₂ → Ξ)
    (hp_diff : ∀ w : Fin g, DifferentiableAt ℝ (fun t ↦ p t (Y ω) w) θ)
    (hp_pos : ∀ w : Fin g, 0 < p θ (Y ω) w)
    (hη_diff : DifferentiableAt ℝ (fun u : Θ × Ξ ↦ η u.1 u.2 (Y ω)) (θ, ξ))
    (hh_diff : HasDerivAt h (h' (η θ ξ (Y ω))) (η θ ξ (Y ω))) (hh_pos : 0 < h (η θ ξ (Y ω)))
    (hh_lt_one : h (η θ ξ (Y ω)) < 1) (k : ι₁ ⊕ ι₂) :
    let sc := fun ω' i ↦ fderiv ℝ (fun t ↦ Real.log (p t (Y ω') (Z ω'))) θ (e₁ i)
    let sy := fun ω' i ↦ fderiv ℝ (fun t ↦ Real.log (marginalDensity p t (Y ω'))) θ (e₁ i)
    let q := fun ω' ↦ mechResidual h h' (η θ ξ (Y ω')) (M ω')
    let jv := estScoreJoint (estScoreTheta sc sy M q fun ω' i ↦ fderiv ℝ (fun t ↦ η t ξ (Y ω'))
      θ (e₁ i)) (estScoreXi q fun ω' j ↦ fderiv ℝ (fun s ↦ η θ s (Y ω')) ξ (e₂ j)) ω k
    jv = fderiv ℝ (fun u : Θ × Ξ ↦ obsUnitLogLik p (missingProb h η) u.1 u.2 (Y ω) (Z ω) (M ω))
        (θ, ξ) (Sum.elim (fun i ↦ (e₁ i, (0 : Ξ))) (fun j ↦ ((0 : Θ), e₂ j)) k) ∧ jv = Sum.elim
      (fun i ↦ fderiv ℝ (fun t ↦ obsUnitLogLik p (missingProb h η) t ξ (Y ω) (Z ω) (M ω)) θ (e₁ i))
      (fun j ↦ fderiv ℝ (fun s ↦ obsUnitLogLik p (missingProb h η) θ s (Y ω) (Z ω) (M ω)) ξ (e₂ j))
        k := by
  have hη_t : HasFDerivAt (fun t ↦ η t ξ (Y ω)) ((fderiv ℝ (fun u : Θ × Ξ ↦
      η u.1 u.2 (Y ω)) (θ, ξ)).comp (ContinuousLinearMap.inl ℝ Θ Ξ)) θ := by
    refine (hη_diff.hasFDerivAt.comp θ ((hasFDerivAt_id (𝕜 := ℝ) θ).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) ξ θ))).congr_fderiv ?_; ext v; simp
  have hη_s : HasFDerivAt (fun s ↦ η θ s (Y ω)) ((fderiv ℝ (fun u : Θ × Ξ ↦
      η u.1 u.2 (Y ω)) (θ, ξ)).comp (ContinuousLinearMap.inr ℝ Θ Ξ)) ξ := by
    refine (hη_diff.hasFDerivAt.comp ξ ((hasFDerivAt_const (𝕜 := ℝ) θ ξ).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) ξ))).congr_fderiv ?_; ext v; simp
  have h_joint := hasFDerivAt_obsUnitLogLik_joint (fun w ↦ (hp_diff w).hasFDerivAt) hp_pos
    hη_diff.hasFDerivAt hh_diff hh_pos hh_lt_one (z := Z ω) (m := M ω)
  cases k with
  | inl i =>
    have h_obs := obsScore_eq_fderiv_obsUnitLogLik (Z := Z) (M := M) (ω := ω) e₁ hp_diff hp_pos
      hη_t.differentiableAt hh_diff hh_pos hh_lt_one i
    have h_c : fderiv ℝ (fun t ↦ Real.log (p t (Y ω) (Z ω))) θ (e₁ i) =
        (p θ (Y ω) (Z ω))⁻¹ * fderiv ℝ (fun t ↦ p t (Y ω) (Z ω)) θ (e₁ i) := by
      rw [((hp_diff (Z ω)).hasFDerivAt.log (hp_pos (Z ω)).ne').fderiv]; simp [smul_eq_mul]
    have h_y : fderiv ℝ (fun t ↦ Real.log (marginalDensity p t (Y ω))) θ (e₁ i) =
        ∑ w : Fin g, posteriorProb p θ (Y ω) w * ((p θ (Y ω) w)⁻¹ *
          fderiv ℝ (fun t ↦ p t (Y ω) w) θ (e₁ i)) := by
      rw [(hasFDerivAt_log_marginalDensity (fun w ↦ (hp_diff w).hasFDerivAt) hp_pos).fderiv]
      simp [smul_eq_mul]
    refine ⟨?_, by simpa only [estScoreJoint_inl, estScoreTheta_apply, Sum.elim_inl] using h_obs⟩
    rw [estScoreJoint_inl, estScoreTheta_apply, h_joint.fderiv, obsScore_def, h_c, h_y, hη_t.fderiv]
    simp [Sum.elim_inl, add_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]
  | inr j =>
    have h_xi := hasFDerivAt_obsUnitLogLik_xi (θ := θ) (ξ := ξ) (y := Y ω) (z := Z ω) (m := M ω)
      hp_pos hη_s hh_diff hh_pos hh_lt_one; refine ⟨?_, ?_⟩
    · rw [estScoreJoint_inr, estScoreXi_apply, h_joint.fderiv, hη_s.fderiv]
      simp [Sum.elim_inr, add_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]
    · rw [estScoreJoint_inr, estScoreXi_apply, Sum.elim_inr, h_xi.fderiv]
      simp only [smul_apply, hη_s.fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply, smul_eq_mul]
end WorkingScores

/-! ### 2. Godambe Partitions, Working Matrices, and Louis Second-Derivative Identity -/

section GodambeMatrices
variable {Ω ι ι₁ ι₂ 𝒴 : Type*} {mΩ : MeasurableSpace Ω} {g : ℕ}

/-- Godambe--Eicker--Huber--White sensitivity matrix `A = -E₀[∇_ϑ ψ(O; ϑ⋆)]` evaluated at
parameter point `ϑ₀` along basis directions `e : ι → E`. -/
def sensitivityMatrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P₀ : Measure[mΩ] Ω) (ψ : Ω → E → ι → ℝ) (ϑ₀ : E) (e : ι → E) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ -∫ ω, fderiv ℝ (fun t ↦ ψ ω t i) ϑ₀ (e j) ∂P₀
/-- Definitional unfolding of `sensitivityMatrix`. -/
lemma sensitivityMatrix_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P₀ : Measure[mΩ] Ω) (ψ : Ω → E → ι → ℝ) (ϑ₀ : E) (e : ι → E) :
    sensitivityMatrix P₀ ψ ϑ₀ e =
      Matrix.of fun i j ↦ -∫ ω, fderiv ℝ (fun t ↦ ψ ω t i) ϑ₀ (e j) ∂P₀ := by rfl
/-- Entrywise formula for `sensitivityMatrix`. -/
@[simp, grind =] lemma sensitivityMatrix_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P₀ : Measure[mΩ] Ω) (ψ : Ω → E → ι → ℝ) (ϑ₀ : E) (e : ι → E) (i j : ι) :
    sensitivityMatrix P₀ ψ ϑ₀ e i j = -∫ ω, fderiv ℝ (fun t ↦ ψ ω t i) ϑ₀ (e j) ∂P₀ := by rfl
/-- Partial-labeling block `A_{θθ}^{\mathrm{pc}} = -E₀[∇_θ {(1-M) S_c + M S_y}]`. -/
def sensitivityBlockThetaPC {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (P₀ : Measure[mΩ] Ω) (S_c S_y : Ω → Θ → ι₁ → ℝ) (M : Ω → Bool)
    (θ₀ : Θ) (e : ι₁ → Θ) : Matrix ι₁ ι₁ ℝ :=
  sensitivityMatrix P₀ (fun ω t i ↦ (1 - mInd (M ω)) * S_c ω t i + mInd (M ω) * S_y ω t i)
    θ₀ e
/-- Definitional unfolding of `sensitivityBlockThetaPC`. -/
lemma sensitivityBlockThetaPC_def {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (P₀ : Measure[mΩ] Ω) (S_c S_y : Ω → Θ → ι₁ → ℝ) (M : Ω → Bool)
    (θ₀ : Θ) (e : ι₁ → Θ) :
    sensitivityBlockThetaPC P₀ S_c S_y M θ₀ e = sensitivityMatrix P₀ (fun ω t i ↦
      (1 - mInd (M ω)) * S_c ω t i + mInd (M ω) * S_y ω t i) θ₀ e := by rfl
/-- Entrywise formula for `sensitivityBlockThetaPC`. -/
@[simp, grind =] lemma sensitivityBlockThetaPC_apply {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] (P₀ : Measure[mΩ] Ω) (S_c S_y : Ω → Θ → ι₁ → ℝ) (M : Ω → Bool)
    (θ₀ : Θ) (e : ι₁ → Θ) (i j : ι₁) : sensitivityBlockThetaPC P₀ S_c S_y M θ₀ e i j =
      -∫ ω, fderiv ℝ (fun t ↦ (1 - mInd (M ω)) * S_c ω t i + mInd (M ω) * S_y ω t i) θ₀
        (e j) ∂P₀ := by rfl
/-- Mechanism block `A_{θθ}^{\mathrm{mech}} = -E₀[∇_θ {q_{θ⋆,ξ⋆} \dot η_{θ⋆,ξ⋆}}]`. -/
def sensitivityBlockThetaMech {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (P₀ : Measure[mΩ] Ω) (q : Ω → Θ → ℝ) (η_dot_θ : Ω → Θ → ι₁ → ℝ)
    (θ₀ : Θ) (e : ι₁ → Θ) : Matrix ι₁ ι₁ ℝ :=
  sensitivityMatrix P₀ (fun ω t i ↦ q ω t * η_dot_θ ω t i) θ₀ e
/-- Definitional unfolding of `sensitivityBlockThetaMech`. -/
lemma sensitivityBlockThetaMech_def {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (P₀ : Measure[mΩ] Ω) (q : Ω → Θ → ℝ) (η_dot_θ : Ω → Θ → ι₁ → ℝ)
    (θ₀ : Θ) (e : ι₁ → Θ) : sensitivityBlockThetaMech P₀ q η_dot_θ θ₀ e =
      sensitivityMatrix P₀ (fun ω t i ↦ q ω t * η_dot_θ ω t i) θ₀ e := by rfl
/-- Entrywise formula for `sensitivityBlockThetaMech`. -/
@[simp, grind =] lemma sensitivityBlockThetaMech_apply {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] (P₀ : Measure[mΩ] Ω) (q : Ω → Θ → ℝ) (η_dot_θ : Ω → Θ → ι₁ → ℝ)
    (θ₀ : Θ) (e : ι₁ → Θ) (i j : ι₁) : sensitivityBlockThetaMech P₀ q η_dot_θ θ₀ e i j =
      -∫ ω, fderiv ℝ (fun t ↦ q ω t * η_dot_θ ω t i) θ₀ (e j) ∂P₀ := by rfl
/-- Block additivity `A_{θθ} = A_{θθ}^{\mathrm{pc}} + A_{θθ}^{\mathrm{mech}}` for the working
estimating function `estScoreTheta`. -/
theorem sensitivityBlockTheta_eq_add {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {P₀ : Measure[mΩ] Ω} {S_c S_y : Ω → Θ → ι₁ → ℝ} {M : Ω → Bool}
    {q : Ω → Θ → ℝ} {η_dot_θ : Ω → Θ → ι₁ → ℝ} {θ₀ : Θ} {e : ι₁ → Θ}
    (hdiff_pc : ∀ᵐ ω ∂P₀, ∀ i,
      DifferentiableAt ℝ (fun t ↦ (1 - mInd (M ω)) * S_c ω t i + mInd (M ω) * S_y ω t i) θ₀)
    (hdiff_mech : ∀ᵐ ω ∂P₀, ∀ i, DifferentiableAt ℝ (fun t ↦ q ω t * η_dot_θ ω t i) θ₀)
    (hint_pc : ∀ i j, Integrable (fun ω ↦ fderiv ℝ (fun t ↦ (1 - mInd (M ω)) * S_c ω t i +
      mInd (M ω) * S_y ω t i) θ₀ (e j)) P₀)
    (hint_mech : ∀ i j, Integrable (fun ω ↦ fderiv ℝ (fun t ↦ q ω t * η_dot_θ ω t i) θ₀
      (e j)) P₀) :
    sensitivityMatrix P₀ (fun ω t ↦ estScoreTheta (fun ω' ↦ S_c ω' t) (fun ω' ↦ S_y ω' t) M
        (fun ω' ↦ q ω' t) (fun ω' ↦ η_dot_θ ω' t) ω) θ₀ e =
      sensitivityBlockThetaPC P₀ S_c S_y M θ₀ e + sensitivityBlockThetaMech P₀ q η_dot_θ θ₀ e := by
  ext i j
  simp only [Matrix.add_apply, sensitivityMatrix_apply, sensitivityBlockThetaPC_apply,
    sensitivityBlockThetaMech_apply]
  have hae : (fun ω ↦ fderiv ℝ (fun t ↦ estScoreTheta (fun ω' ↦ S_c ω' t) (fun ω' ↦ S_y ω' t) M
      (fun ω' ↦ q ω' t) (fun ω' ↦ η_dot_θ ω' t) ω i) θ₀ (e j)) =ᵐ[P₀]
      fun ω ↦ fderiv ℝ (fun t ↦ (1 - mInd (M ω)) * S_c ω t i + mInd (M ω) * S_y ω t i) θ₀ (e j) +
        fderiv ℝ (fun t ↦ q ω t * η_dot_θ ω t i) θ₀ (e j) := by
    filter_upwards [hdiff_pc, hdiff_mech] with ω hpc hmech
    have hfun : (fun t ↦ estScoreTheta (fun ω' ↦ S_c ω' t) (fun ω' ↦ S_y ω' t) M
        (fun ω' ↦ q ω' t) (fun ω' ↦ η_dot_θ ω' t) ω i) =
        (fun t ↦ (1 - mInd (M ω)) * S_c ω t i + mInd (M ω) * S_y ω t i) +
          fun t ↦ q ω t * η_dot_θ ω t i := by
      ext t; simp [estScoreTheta_apply, obsScore_def]
    rw [hfun, fderiv_add (hpc i) (hmech i)]; rfl
  rw [integral_congr_ae hae, integral_add (hint_pc i j) (hint_mech i j)]; ring
/-- Block representation of `sensitivityMatrix` for `estScoreJoint` on `Θ × Ξ`. -/
theorem sensitivityMatrix_fromBlocks {Θ Ξ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ] (P₀ : Measure[mΩ] Ω)
    (ψ_θ : Ω → Θ → Ξ → ι₁ → ℝ) (ψ_ξ : Ω → Θ → Ξ → ι₂ → ℝ) (θ₀ : Θ) (ξ₀ : Ξ)
    (e₁ : ι₁ → Θ) (e₂ : ι₂ → Ξ)
    (hθ_diff : ∀ᵐ ω ∂P₀, ∀ i, DifferentiableAt ℝ (fun u : Θ × Ξ ↦ ψ_θ ω u.1 u.2 i) (θ₀, ξ₀))
    (hξ_diff : ∀ᵐ ω ∂P₀, ∀ j, DifferentiableAt ℝ (fun u : Θ × Ξ ↦ ψ_ξ ω u.1 u.2 j) (θ₀, ξ₀)) :
    sensitivityMatrix P₀ (fun ω (u : Θ × Ξ) ↦
        estScoreJoint (fun ω' ↦ ψ_θ ω' u.1 u.2) (fun ω' ↦ ψ_ξ ω' u.1 u.2) ω)
      (θ₀, ξ₀) (Sum.elim (fun i ↦ (e₁ i, (0 : Ξ))) (fun j ↦ ((0 : Θ), e₂ j))) =
      Matrix.fromBlocks
        (sensitivityMatrix P₀ (fun ω t ↦ ψ_θ ω t ξ₀) θ₀ e₁)
        (Matrix.of fun i j ↦ -∫ ω, fderiv ℝ (fun s ↦ ψ_θ ω θ₀ s i) ξ₀ (e₂ j) ∂P₀)
        (Matrix.of fun j i ↦ -∫ ω, fderiv ℝ (fun t ↦ ψ_ξ ω t ξ₀ j) θ₀ (e₁ i) ∂P₀)
        (sensitivityMatrix P₀ (fun ω s ↦ ψ_ξ ω θ₀ s) ξ₀ e₂) := by
  ext (i | i) (j | j)
  · simp only [sensitivityMatrix_apply, Matrix.fromBlocks_apply₁₁, Sum.elim_inl, neg_inj]
    refine integral_congr_ae (hθ_diff.mono fun ω hω ↦ ?_)
    have hcomp := (hω i).hasFDerivAt.comp θ₀
      ((hasFDerivAt_id (𝕜 := ℝ) θ₀).prodMk (hasFDerivAt_const (𝕜 := ℝ) ξ₀ θ₀))
    change (fderiv ℝ (fun u : Θ × Ξ ↦ ψ_θ ω u.1 u.2 i) (θ₀, ξ₀)) (e₁ j, 0) =
      (fderiv ℝ ((fun u : Θ × Ξ ↦ ψ_θ ω u.1 u.2 i) ∘ fun x ↦ (id x, ξ₀)) θ₀) (e₁ j)
    rw [hcomp.fderiv]; simp
  · simp only [sensitivityMatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Sum.elim_inr,
      neg_inj]
    refine integral_congr_ae (hθ_diff.mono fun ω hω ↦ ?_)
    have hcomp := (hω i).hasFDerivAt.comp ξ₀
      ((hasFDerivAt_const (𝕜 := ℝ) θ₀ ξ₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) ξ₀))
    change (fderiv ℝ (fun u : Θ × Ξ ↦ ψ_θ ω u.1 u.2 i) (θ₀, ξ₀)) (0, e₂ j) =
      (fderiv ℝ ((fun u : Θ × Ξ ↦ ψ_θ ω u.1 u.2 i) ∘ Prod.mk θ₀) ξ₀) (e₂ j)
    rw [hcomp.fderiv]; simp
  · simp only [sensitivityMatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Sum.elim_inl,
      neg_inj]
    refine integral_congr_ae (hξ_diff.mono fun ω hω ↦ ?_)
    have hcomp := (hω i).hasFDerivAt.comp θ₀
      ((hasFDerivAt_id (𝕜 := ℝ) θ₀).prodMk (hasFDerivAt_const (𝕜 := ℝ) ξ₀ θ₀))
    change (fderiv ℝ (fun u : Θ × Ξ ↦ ψ_ξ ω u.1 u.2 i) (θ₀, ξ₀)) (e₁ j, 0) =
      (fderiv ℝ ((fun u : Θ × Ξ ↦ ψ_ξ ω u.1 u.2 i) ∘ fun x ↦ (id x, ξ₀)) θ₀) (e₁ j)
    rw [hcomp.fderiv]; simp
  · simp only [sensitivityMatrix_apply, Matrix.fromBlocks_apply₂₂, Sum.elim_inr, neg_inj]
    refine integral_congr_ae (hξ_diff.mono fun ω hω ↦ ?_)
    have hcomp := (hω i).hasFDerivAt.comp ξ₀
      ((hasFDerivAt_const (𝕜 := ℝ) θ₀ ξ₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) ξ₀))
    change (fderiv ℝ (fun u : Θ × Ξ ↦ ψ_ξ ω u.1 u.2 i) (θ₀, ξ₀)) (0, e₂ j) =
      (fderiv ℝ ((fun u : Θ × Ξ ↦ ψ_ξ ω u.1 u.2 i) ∘ Prod.mk θ₀) ξ₀) (e₂ j)
    rw [hcomp.fderiv]; simp
/-- Symmetry of directional second derivatives of a `ContDiffAt ℝ 2` scalar function. -/
lemma hessian_symm_of_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    fderiv ℝ (fun t ↦ fderiv ℝ f t v) x w = fderiv ℝ (fun t ↦ fderiv ℝ f t w) x v := by
  have hd := (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h1 : HasFDerivAt (fun t ↦ fderiv ℝ f t v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hd.hasFDerivAt
  have h2 : HasFDerivAt (fun t ↦ fderiv ℝ f t w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hd.hasFDerivAt
  rw [h1.fderiv, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact (hf.isSymmSndFDerivAt (by simp)).eq w v
/-- When `A = -E₀[∇² ℓ(ω; ϑ₀)]` from a `C²` log-likelihood `ℓ`, `A` is symmetric (`A.IsSymm`). -/
theorem isSymm_sensitivityMatrix_of_hessian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P₀ : Measure[mΩ] Ω} (ℓ : Ω → E → ℝ) (ϑ₀ : E) (e : ι → E)
    (hC2 : ∀ᵐ ω ∂P₀, ContDiffAt ℝ 2 (ℓ ω) ϑ₀) :
    (sensitivityMatrix P₀ (fun ω t i ↦ fderiv ℝ (ℓ ω) t (e i)) ϑ₀ e).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, sensitivityMatrix_apply, neg_inj]
  exact integral_congr_ae (hC2.mono fun ω hω ↦ hessian_symm_of_contDiffAt hω (e j) (e i))
/-- Global `ContDiff ℝ 2` version of `isSymm_sensitivityMatrix_of_hessian` on `EuclideanSpace`. -/
theorem isSymm_sensitivityMatrix_of_contDiff [Fintype ι] [DecidableEq ι]
    {P₀ : Measure[mΩ] Ω} (ℓ : Ω → EuclideanSpace ℝ ι → ℝ) (ϑ₀ : EuclideanSpace ℝ ι)
    (hC2 : ∀ ω, ContDiff ℝ 2 (ℓ ω)) : (sensitivityMatrix P₀ (fun ω t i ↦ fderiv ℝ (ℓ ω) t
      (EuclideanSpace.single i 1)) ϑ₀ (fun j ↦ EuclideanSpace.single j 1)).IsSymm :=
  isSymm_sensitivityMatrix_of_hessian ℓ ϑ₀ (fun i ↦ EuclideanSpace.single i 1)
    (ae_of_all P₀ fun ω ↦ (hC2 ω).contDiffAt)
/-- Godambe--Eicker--Huber--White variability matrix `B = Var₀[ψ(O; ϑ⋆)]`. -/
def variabilityMatrix (P₀ : Measure[mΩ] Ω) (ψ : Ω → ι → ℝ) : Matrix ι ι ℝ := covMatrix P₀ ψ
/-- Definitional unfolding of `variabilityMatrix`. -/
lemma variabilityMatrix_def (P₀ : Measure[mΩ] Ω) (ψ : Ω → ι → ℝ) :
    variabilityMatrix P₀ ψ = covMatrix P₀ ψ := by rfl
/-- Entrywise formula for `variabilityMatrix`. -/
@[simp, grind =] lemma variabilityMatrix_apply (P₀ : Measure[mΩ] Ω) (ψ : Ω → ι → ℝ) (i j : ι) :
    variabilityMatrix P₀ ψ i j = cov[fun ω ↦ ψ ω i, fun ω ↦ ψ ω j; P₀] := by
  simp [variabilityMatrix_def, covMatrix_apply]
/-- `variabilityMatrix P₀ ψ` equals `scoreOuterMatrix` of the centered estimating vector. -/
lemma variabilityMatrix_eq_scoreOuterMatrix_centered (P₀ : Measure[mΩ] Ω) (ψ : Ω → ι → ℝ) :
    variabilityMatrix P₀ ψ = scoreOuterMatrix P₀ (fun ω i ↦ ψ ω i - P₀[fun ω' ↦ ψ ω' i]) := by
  ext i j; simp [variabilityMatrix_apply, scoreOuterMatrix_apply, covariance]
/-- `variabilityMatrix P₀ ψ` is PSD when every coordinate is in `L²(P₀)`. -/
theorem posSemidef_variabilityMatrix {P₀ : Measure[mΩ] Ω} [IsFiniteMeasure P₀]
    {ψ : Ω → ι → ℝ} (hψ : ∀ i, MemLp (fun ω ↦ ψ ω i) 2 P₀) :
    (variabilityMatrix P₀ ψ).PosSemidef := by
  rw [variabilityMatrix_eq_scoreOuterMatrix_centered]
  exact posSemidef_scoreOuterMatrix fun i ↦ (hψ i).sub (memLp_const _)
/-- Block partition of `B = Var₀[(ψ_θᵀ, ψ_ξᵀ)ᵀ]`. -/
theorem variabilityMatrix_fromBlocks (P₀ : Measure[mΩ] Ω) (ψ_θ : Ω → ι₁ → ℝ) (ψ_ξ : Ω → ι₂ → ℝ) :
    variabilityMatrix P₀ (estScoreJoint ψ_θ ψ_ξ) = Matrix.fromBlocks (variabilityMatrix P₀ ψ_θ)
      (Matrix.of fun i j ↦ cov[fun ω ↦ ψ_θ ω i, fun ω ↦ ψ_ξ ω j; P₀])
      (Matrix.of fun j i ↦ cov[fun ω ↦ ψ_ξ ω j, fun ω ↦ ψ_θ ω i; P₀])
      (variabilityMatrix P₀ ψ_ξ) := by
  ext (i | i) (j | j) <;> simp [variabilityMatrix_apply, estScoreJoint_inl, estScoreJoint_inr]
/-- Logistic-link specialization of `B_{θθ}` where `q = M - r_star(Y)`. -/
theorem variabilityBlockTheta_sigmoid {P₀ : Measure[mΩ] Ω} (S_c S_y : Ω → ι₁ → ℝ)
    (M : Ω → Bool) (Y : Ω → 𝒴) (η r_star : 𝒴 → ℝ) (hr_eq : ∀ y, r_star y = Real.sigmoid (η y))
    (η_dot_θ : Ω → ι₁ → ℝ) : variabilityMatrix P₀ (estScoreTheta S_c S_y M (fun ω ↦ mechResidual
      Real.sigmoid (fun t ↦ Real.sigmoid t * (1 - Real.sigmoid t)) (η (Y ω)) (M ω)) η_dot_θ) =
      variabilityMatrix P₀ (estScoreTheta S_c S_y M (fun ω ↦ mInd (M ω) - r_star (Y ω)) η_dot_θ) :=
  by congr 1; ext ω i; simp [hr_eq, mechResidual_sigmoid]

section MisspecifiedWorkingMatrices

/-- Misspecified complete-data second-moment matrix `\widetilde{\mathcal I}_{CC} = E₀[S_c S_cᵀ]`.
-/
def misspecICC (P₀ : Measure[mΩ] Ω) (S_c : Ω → ι → ℝ) : Matrix ι ι ℝ := scoreOuterMatrix P₀ S_c
/-- Definitional unfolding of `misspecICC`. -/
lemma misspecICC_def (P₀ : Measure[mΩ] Ω) (S_c : Ω → ι → ℝ) :
    misspecICC P₀ S_c = scoreOuterMatrix P₀ S_c := by rfl
@[simp, grind =] lemma misspecICC_apply (P₀ : Measure[mΩ] Ω) (S_c : Ω → ι → ℝ) (i j : ι) :
    misspecICC P₀ S_c i j = ∫ ω, S_c ω i * S_c ω j ∂P₀ := by
  simp [misspecICC_def, scoreOuterMatrix_apply]
/-- `misspecICC` is Hermitian. -/
lemma isHermitian_misspecICC (P₀ : Measure[mΩ] Ω) (S_c : Ω → ι → ℝ) :
    (misspecICC P₀ S_c).IsHermitian := isHermitian_scoreOuterMatrix P₀ S_c
/-- `misspecICC` is PSD when every coordinate of `S_c` is in `L²(P₀)`. -/
theorem posSemidef_misspecICC {P₀ : Measure[mΩ] Ω} {S_c : Ω → ι → ℝ}
    (hS : ∀ i, MemLp (fun ω ↦ S_c ω i) 2 P₀) : (misspecICC P₀ S_c).PosSemidef :=
  posSemidef_scoreOuterMatrix hS

/-- Misspecified feature-only second-moment matrix `\widetilde{\mathcal I}_{UC} = E₀[S_y S_yᵀ]`.
-/
def misspecIUC (P₀ : Measure[mΩ] Ω) (S_y : Ω → ι → ℝ) : Matrix ι ι ℝ := scoreOuterMatrix P₀ S_y
/-- Definitional unfolding of `misspecIUC`. -/
lemma misspecIUC_def (P₀ : Measure[mΩ] Ω) (S_y : Ω → ι → ℝ) :
    misspecIUC P₀ S_y = scoreOuterMatrix P₀ S_y := by rfl
@[simp, grind =] lemma misspecIUC_apply (P₀ : Measure[mΩ] Ω) (S_y : Ω → ι → ℝ) (i j : ι) :
    misspecIUC P₀ S_y i j = ∫ ω, S_y ω i * S_y ω j ∂P₀ := by
  simp [misspecIUC_def, scoreOuterMatrix_apply]
/-- `misspecIUC` is Hermitian. -/
lemma isHermitian_misspecIUC (P₀ : Measure[mΩ] Ω) (S_y : Ω → ι → ℝ) :
    (misspecIUC P₀ S_y).IsHermitian := isHermitian_scoreOuterMatrix P₀ S_y
/-- `misspecIUC` is PSD when every coordinate of `S_y` is in `L²(P₀)`. -/
theorem posSemidef_misspecIUC {P₀ : Measure[mΩ] Ω} {S_y : Ω → ι → ℝ}
    (hS : ∀ i, MemLp (fun ω ↦ S_y ω i) 2 P₀) : (misspecIUC P₀ S_y).PosSemidef :=
  posSemidef_scoreOuterMatrix hS

/-- Working posterior conditional mean `E_{θ}[S_c(y, Z) | Y = y] = ∑ z, τ_z(y; θ) s_c(y, z)`. -/
def workingCondMeanScore {Θ : Type*} (p : Θ → 𝒴 → Fin g → ℝ) (θ : Θ)
    (s_c : 𝒴 → Fin g → ι → ℝ) (y : 𝒴) (i : ι) : ℝ :=
  ∑ z : Fin g, posteriorProb p θ y z * s_c y z i
/-- Definitional unfolding of `workingCondMeanScore`. -/
lemma workingCondMeanScore_def {Θ : Type*} (p : Θ → 𝒴 → Fin g → ℝ) (θ : Θ)
    (s_c : 𝒴 → Fin g → ι → ℝ) (y : 𝒴) (i : ι) :
    workingCondMeanScore p θ s_c y i = ∑ z : Fin g, posteriorProb p θ y z * s_c y z i := by rfl
@[simp, grind =] lemma workingCondMeanScore_apply {Θ : Type*} (p : Θ → 𝒴 → Fin g → ℝ) (θ : Θ)
    (s_c : 𝒴 → Fin g → ι → ℝ) (y : 𝒴) (i : ι) :
    workingCondMeanScore p θ s_c y i = ∑ z : Fin g, posteriorProb p θ y z * s_c y z i := by rfl

/-- For log-likelihood scores `s_c y z k = ∇_θ log p_θ(y, z) (e k)`, `workingCondMeanScore`
agrees pointwise with the marginal log-density score `∇_θ log p_θ(y) (e i)`. -/
lemma workingCondMeanScore_fderiv_log_eq {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {p : Θ → 𝒴 → Fin g → ℝ} {θ : Θ} {y : 𝒴} (e : ι → Θ)
    (hp_diff : ∀ z : Fin g, DifferentiableAt ℝ (fun t ↦ p t y z) θ)
    (hp_pos : ∀ z : Fin g, 0 < p θ y z) (i : ι) :
    workingCondMeanScore p θ (fun y' z k ↦ fderiv ℝ (fun t ↦ Real.log (p t y' z)) θ (e k)) y i =
      fderiv ℝ (fun t ↦ Real.log (marginalDensity p t y)) θ (e i) := by
  rw [workingCondMeanScore_apply,
    (hasFDerivAt_log_marginalDensity (fun z ↦ (hp_diff z).hasFDerivAt) hp_pos).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [((hp_diff z).hasFDerivAt.log (hp_pos z).ne').fderiv]
  simp [smul_eq_mul]

/-- Working conditional covariance matrix `Var_{θ}[S_c(y, Z) | Y = y]` computed under the
working posterior probabilities `posteriorProb p θ y`. -/
def workingCondVarMatrix {Θ : Type*} (p : Θ → 𝒴 → Fin g → ℝ) (θ : Θ)
    (s_c : 𝒴 → Fin g → ι → ℝ) (y : 𝒴) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∑ z : Fin g, posteriorProb p θ y z *
    (s_c y z i - workingCondMeanScore p θ s_c y i) *
    (s_c y z j - workingCondMeanScore p θ s_c y j)
/-- Definitional unfolding of `workingCondVarMatrix`. -/
lemma workingCondVarMatrix_def {Θ : Type*} (p : Θ → 𝒴 → Fin g → ℝ) (θ : Θ)
    (s_c : 𝒴 → Fin g → ι → ℝ) (y : 𝒴) :
    workingCondVarMatrix p θ s_c y = Matrix.of fun i j ↦ ∑ z : Fin g, posteriorProb p θ y z *
      (s_c y z i - workingCondMeanScore p θ s_c y i) *
      (s_c y z j - workingCondMeanScore p θ s_c y j) := by rfl
@[simp, grind =] lemma workingCondVarMatrix_apply {Θ : Type*} (p : Θ → 𝒴 → Fin g → ℝ) (θ : Θ)
    (s_c : 𝒴 → Fin g → ι → ℝ) (y : 𝒴) (i j : ι) :
    workingCondVarMatrix p θ s_c y i j = ∑ z : Fin g, posteriorProb p θ y z *
      (s_c y z i - workingCondMeanScore p θ s_c y i) *
      (s_c y z j - workingCondMeanScore p θ s_c y j) := by rfl
/-- `workingCondVarMatrix` is Hermitian (symmetric over `ℝ`). -/
lemma isHermitian_workingCondVarMatrix {Θ : Type*} (p : Θ → 𝒴 → Fin g → ℝ) (θ : Θ)
    (s_c : 𝒴 → Fin g → ι → ℝ) (y : 𝒴) : (workingCondVarMatrix p θ s_c y).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
  intro i j; simp only [workingCondVarMatrix_apply]
  exact Finset.sum_congr rfl fun z _ ↦ by ring

private lemma workingCondVarMatrix_quadForm {Θ : Type*} (p : Θ → 𝒴 → Fin g → ℝ) (θ : Θ)
    (s_c : 𝒴 → Fin g → ι → ℝ) (y : 𝒴) (s : Finset ι) (x : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, star (x i) * workingCondVarMatrix p θ s_c y i j * x j =
      ∑ z : Fin g, posteriorProb p θ y z *
        (∑ i ∈ s, x i * (s_c y z i - workingCondMeanScore p θ s_c y i)) ^ 2 := by
  have h1 (z : Fin g) : posteriorProb p θ y z *
      (∑ i ∈ s, x i * (s_c y z i - workingCondMeanScore p θ s_c y i)) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, x i * (posteriorProb p θ y z *
        (s_c y z i - workingCondMeanScore p θ s_c y i) *
        (s_c y z j - workingCondMeanScore p θ s_c y j)) * x j := by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [h1]
  conv_lhs => simp only [workingCondVarMatrix_apply, star_trivial, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

/-- `workingCondVarMatrix` is PSD whenever `0 ≤ p θ y z` for all `z : Fin g`. -/
theorem posSemidef_workingCondVarMatrix {Θ : Type*} {p : Θ → 𝒴 → Fin g → ℝ} {θ : Θ} {y : 𝒴}
    (s_c : 𝒴 → Fin g → ι → ℝ) (hp : ∀ z : Fin g, 0 ≤ p θ y z) :
    (workingCondVarMatrix p θ s_c y).PosSemidef := by
  refine ⟨isHermitian_workingCondVarMatrix p θ s_c y, fun x ↦ ?_⟩
  simp only [Finsupp.sum]; rw [workingCondVarMatrix_quadForm]
  exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (posteriorProb_nonneg hp z) (sq_nonneg _)

/-- Measurability of `y ↦ posteriorProb p θ y z`. -/
lemma measurable_posteriorProb [MeasurableSpace 𝒴] {Θ : Type*}
    {p : Θ → 𝒴 → Fin g → ℝ} {θ : Θ} (hp : ∀ z : Fin g, Measurable (fun y ↦ p θ y z))
    (z : Fin g) : Measurable (fun y ↦ posteriorProb p θ y z) := by
  simp_rw [posteriorProb_def, marginalDensity_def]
  exact (hp z).div (Finset.measurable_sum Finset.univ fun w _ ↦ hp w)

/-- Measurability of `workingCondMeanScore` in `y`. -/
lemma measurable_workingCondMeanScore [MeasurableSpace 𝒴] {Θ : Type*}
    {p : Θ → 𝒴 → Fin g → ℝ} {θ : Θ} {s_c : 𝒴 → Fin g → ι → ℝ}
    (hp : ∀ z : Fin g, Measurable (fun y ↦ p θ y z))
    (hs_c : ∀ z : Fin g, ∀ k : ι, Measurable (fun y ↦ s_c y z k)) (i : ι) :
    Measurable (fun y ↦ workingCondMeanScore p θ s_c y i) :=
  Finset.measurable_sum Finset.univ fun z _ ↦ (measurable_posteriorProb hp z).mul (hs_c z i)

/-- Measurability of each entry of `workingCondVarMatrix` in `y`. -/
lemma measurable_workingCondVarMatrix [MeasurableSpace 𝒴] {Θ : Type*}
    {p : Θ → 𝒴 → Fin g → ℝ} {θ : Θ} {s_c : 𝒴 → Fin g → ι → ℝ}
    (hp : ∀ z : Fin g, Measurable (fun y ↦ p θ y z))
    (hs_c : ∀ z : Fin g, ∀ k : ι, Measurable (fun y ↦ s_c y z k)) (i j : ι) :
    Measurable (fun y ↦ workingCondVarMatrix p θ s_c y i j) :=
  Finset.measurable_sum Finset.univ fun z _ ↦
    ((measurable_posteriorProb hp z).mul
      ((hs_c z i).sub (measurable_workingCondMeanScore hp hs_c i))).mul
      ((hs_c z j).sub (measurable_workingCondMeanScore hp hs_c j))

/-- Misspecified weighted missing-information matrix `E₀[r₀(Y) Var_{θ⋆}(S_c | Y)]`. -/
def misspecIMissWeighted {Θ : Type*} (P₀ : Measure[mΩ] Ω) (r₀ : 𝒴 → ℝ) (Y : Ω → 𝒴)
    (p : Θ → 𝒴 → Fin g → ℝ) (θ : Θ) (s_c : 𝒴 → Fin g → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ ω, r₀ (Y ω) * workingCondVarMatrix p θ s_c (Y ω) i j ∂P₀
/-- Definitional unfolding of `misspecIMissWeighted`. -/
lemma misspecIMissWeighted_def {Θ : Type*} (P₀ : Measure[mΩ] Ω) (r₀ : 𝒴 → ℝ) (Y : Ω → 𝒴)
    (p : Θ → 𝒴 → Fin g → ℝ) (θ : Θ) (s_c : 𝒴 → Fin g → ι → ℝ) :
    misspecIMissWeighted P₀ r₀ Y p θ s_c =
      Matrix.of fun i j ↦ ∫ ω, r₀ (Y ω) * workingCondVarMatrix p θ s_c (Y ω) i j ∂P₀ := by rfl
@[simp, grind =] lemma misspecIMissWeighted_apply {Θ : Type*} (P₀ : Measure[mΩ] Ω)
    (r₀ : 𝒴 → ℝ) (Y : Ω → 𝒴) (p : Θ → 𝒴 → Fin g → ℝ) (θ : Θ) (s_c : 𝒴 → Fin g → ι → ℝ)
    (i j : ι) : misspecIMissWeighted P₀ r₀ Y p θ s_c i j =
      ∫ ω, r₀ (Y ω) * workingCondVarMatrix p θ s_c (Y ω) i j ∂P₀ := by rfl
/-- `misspecIMissWeighted` is Hermitian. -/
lemma isHermitian_misspecIMissWeighted {Θ : Type*} (P₀ : Measure[mΩ] Ω) (r₀ : 𝒴 → ℝ)
    (Y : Ω → 𝒴) (p : Θ → 𝒴 → Fin g → ℝ) (θ : Θ) (s_c : 𝒴 → Fin g → ι → ℝ) :
    (misspecIMissWeighted P₀ r₀ Y p θ s_c).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]; intro i j
  simp only [misspecIMissWeighted_apply]; congr 1 with ω
  rw [show workingCondVarMatrix p θ s_c (Y ω) j i = workingCondVarMatrix p θ s_c (Y ω) i j from
    (isHermitian_workingCondVarMatrix p θ s_c (Y ω)).isSymm.apply i j]

/-- `misspecIMissWeighted` is PSD when `r₀ ≥ 0` a.e., `p θ (Y ω) ≥ 0` a.e., and entries are
integrable. -/
theorem posSemidef_misspecIMissWeighted {Θ : Type*} {P₀ : Measure[mΩ] Ω} {r₀ : 𝒴 → ℝ}
    {Y : Ω → 𝒴} {p : Θ → 𝒴 → Fin g → ℝ} {θ : Θ} {s_c : 𝒴 → Fin g → ι → ℝ}
    (hr₀ : ∀ᵐ ω ∂P₀, 0 ≤ r₀ (Y ω)) (hp : ∀ᵐ ω ∂P₀, ∀ z : Fin g, 0 ≤ p θ (Y ω) z)
    (hint : ∀ i j, Integrable (fun ω ↦ r₀ (Y ω) * workingCondVarMatrix p θ s_c (Y ω) i j) P₀) :
    (misspecIMissWeighted P₀ r₀ Y p θ s_c).PosSemidef := by
  refine ⟨isHermitian_misspecIMissWeighted P₀ r₀ Y p θ s_c, fun x ↦ ?_⟩
  have hterm : ∀ i j,
      Integrable (fun ω ↦ x i * (r₀ (Y ω) * workingCondVarMatrix p θ s_c (Y ω) i j) * x j) P₀ :=
    fun i j ↦ ((hint i j).const_mul (x i)).mul_const (x j)
  have hpt : ∀ ω, (∑ i ∈ x.support, ∑ j ∈ x.support,
        x i * (r₀ (Y ω) * workingCondVarMatrix p θ s_c (Y ω) i j) * x j) =
      r₀ (Y ω) * ∑ z : Fin g, posteriorProb p θ (Y ω) z *
        (∑ i ∈ x.support, x i * (s_c (Y ω) z i - workingCondMeanScore p θ s_c (Y ω) i)) ^ 2 := by
    intro ω
    rw [← workingCondVarMatrix_quadForm p θ s_c (Y ω) x.support x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [star_trivial]; ring
  have hsum : x.sum (fun i xi ↦ x.sum (fun j xj ↦
        star xi * (misspecIMissWeighted P₀ r₀ Y p θ s_c i j) * xj)) =
      ∫ ω, r₀ (Y ω) * ∑ z : Fin g, posteriorProb p θ (Y ω) z * (∑ i ∈ x.support,
        x i * (s_c (Y ω) z i - workingCondMeanScore p θ s_c (Y ω) i)) ^ 2 ∂P₀ := by
    simp_rw [← hpt]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm i j]
    simp only [Finsupp.sum, star_trivial, misspecIMissWeighted_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hterm i j]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_mul_const, integral_const_mul]
  rw [hsum]
  exact integral_nonneg_of_ae (hr₀.mp (hp.mono fun ω hωp hωr ↦ mul_nonneg hωr
    (Finset.sum_nonneg fun z _ ↦ mul_nonneg (posteriorProb_nonneg hωp z) (sq_nonneg _))))

/-- Misspecified mechanism-curvature matrix `E₀[w_{\tilde h}(\eta(Y)) \dot η \dot ηᵀ]`. -/
def misspecIMech (P₀ : Measure[mΩ] Ω) (w_h : Ω → ℝ) (η_dot : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  mechCurvatureMatrix P₀ w_h η_dot
/-- Definitional unfolding of `misspecIMech`. -/
lemma misspecIMech_def (P₀ : Measure[mΩ] Ω) (w_h : Ω → ℝ) (η_dot : Ω → ι → ℝ) :
    misspecIMech P₀ w_h η_dot = mechCurvatureMatrix P₀ w_h η_dot := by rfl
@[simp, grind =] lemma misspecIMech_apply (P₀ : Measure[mΩ] Ω) (w_h : Ω → ℝ)
    (η_dot : Ω → ι → ℝ) (i j : ι) :
    misspecIMech P₀ w_h η_dot i j = ∫ ω, w_h ω * η_dot ω i * η_dot ω j ∂P₀ := by
  simp [misspecIMech_def, mechCurvatureMatrix_apply]
/-- `misspecIMech` is Hermitian. -/
lemma isHermitian_misspecIMech (P₀ : Measure[mΩ] Ω) (w_h : Ω → ℝ) (η_dot : Ω → ι → ℝ) :
    (misspecIMech P₀ w_h η_dot).IsHermitian := isHermitian_mechCurvatureMatrix P₀ w_h η_dot
/-- `misspecIMech` is PSD when `w_h ≥ 0` a.e. and weighted entries are integrable. -/
theorem posSemidef_misspecIMech {P₀ : Measure[mΩ] Ω} {w_h : Ω → ℝ} {η_dot : Ω → ι → ℝ}
    (hw : ∀ᵐ ω ∂P₀, 0 ≤ w_h ω)
    (hint : ∀ i j, Integrable (fun ω ↦ w_h ω * η_dot ω i * η_dot ω j) P₀) :
    (misspecIMech P₀ w_h η_dot).PosSemidef := posSemidef_mechCurvatureMatrix hw hint

end MisspecifiedWorkingMatrices

section WorkingLouisIdentity
/-- Multivariate Fréchet derivative of `t ↦ posteriorProb p t y z`. -/
theorem hasFDerivAt_posteriorProb {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {p : Θ → 𝒴 → Fin g → ℝ} {θ : Θ} {y : 𝒴} {p_dot : Fin g → StrongDual ℝ Θ}
    (hp_diff : ∀ w : Fin g, HasFDerivAt (fun t ↦ p t y w) (p_dot w) θ)
    (hp_pos : ∀ w : Fin g, 0 < p θ y w) (z : Fin g) :
    HasFDerivAt (fun t ↦ posteriorProb p t y z) (posteriorProb p θ y z • ((p θ y z)⁻¹ • p_dot z -
      ∑ w : Fin g, posteriorProb p θ y w • ((p θ y w)⁻¹ • p_dot w))) θ := by
  have hm_pos := marginalDensity_pos_of_pos (lt_of_le_of_lt (Nat.zero_le _) z.isLt) hp_pos
  have hm_diff : HasFDerivAt (fun t ↦ marginalDensity p t y) (∑ w : Fin g, p_dot w) θ := by
    simpa only [marginalDensity_def] using HasFDerivAt.fun_sum fun w _ ↦ hp_diff w
  have hdiv := (hp_diff z).fun_mul ((hasDerivAt_inv hm_pos.ne').comp_hasFDerivAt θ hm_diff)
  rw [show (fun t ↦ posteriorProb p t y z) = fun t ↦ p t y z * (marginalDensity p t y)⁻¹ from
    funext fun t ↦ by rw [posteriorProb_def, div_eq_mul_inv]]
  refine hdiv.congr_fderiv ?_; ext v
  have hsum_alg : ∑ w : Fin g, posteriorProb p θ y w * ((p θ y w)⁻¹ * p_dot w v) =
      (marginalDensity p θ y)⁻¹ * ∑ w : Fin g, p_dot w v := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [posteriorProb_def]; have hpw := (hp_pos w).ne'; field_simp
  simp only [Function.comp_def, add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    sub_apply, smul_eq_mul]; rw [hsum_alg, posteriorProb_def]
  have hpz := (hp_pos z).ne'; have hm := hm_pos.ne'; field_simp; ring
/-- Scalar derivative of `t ↦ posteriorProb p t y z`. -/
theorem hasDerivAt_posteriorProb {p : ℝ → 𝒴 → Fin g → ℝ} {θ : ℝ} {y : 𝒴} {p_dot : Fin g → ℝ}
    (hp_diff : ∀ w : Fin g, HasDerivAt (fun t ↦ p t y w) (p_dot w) θ)
    (hp_pos : ∀ w : Fin g, 0 < p θ y w) (z : Fin g) :
    HasDerivAt (fun t ↦ posteriorProb p t y z) (posteriorProb p θ y z *
      ((p θ y z)⁻¹ * p_dot z - ∑ w : Fin g, posteriorProb p θ y w * ((p θ y w)⁻¹ * p_dot w))) θ :=
  ((hasFDerivAt_posteriorProb (fun w ↦ (hp_diff w).hasFDerivAt) hp_pos z).hasDerivAt).congr_deriv
    (by simp [smul_apply, sub_apply, smul_eq_mul])
/-- **Multivariate working-model Louis second-derivative identity**. -/
theorem hasFDerivAt_marginalScore_eq {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {p : Θ → 𝒴 → Fin g → ℝ} {θ : Θ} {y : 𝒴} {v : Θ} {dSc : Fin g → StrongDual ℝ Θ}
    (hp_pos : ∀ z : Fin g, 0 < p θ y z)
    (hp_diff : ∀ᶠ t in 𝓝 θ, ∀ z : Fin g, DifferentiableAt ℝ (fun s ↦ p s y z) t)
    (hSc_diff : ∀ z : Fin g, HasFDerivAt (fun t ↦ fderiv ℝ (fun s ↦ Real.log (p s y z)) t v)
      (dSc z) θ) : HasFDerivAt (fun t ↦ fderiv ℝ (fun s ↦ Real.log (marginalDensity p s y)) t v)
      (∑ z : Fin g, posteriorProb p θ y z • dSc z + ∑ z : Fin g, (posteriorProb p θ y z *
        (fderiv ℝ (fun s ↦ Real.log (p s y z)) θ v - fderiv ℝ (fun s ↦ Real.log (marginalDensity p
          s y)) θ v)) • (fderiv ℝ (fun s ↦ Real.log (p s y z)) θ -
          fderiv ℝ (fun s ↦ Real.log (marginalDensity p s y)) θ)) θ := by
  have hp_ev_pos : ∀ᶠ t in 𝓝 θ, ∀ z : Fin g, 0 < p t y z := eventually_all.2 fun z ↦
    ((hp_diff.self_of_nhds z).continuousAt).eventually (Ioi_mem_nhds (hp_pos z))
  have hSy_eq : (fun t ↦ fderiv ℝ (fun s ↦ Real.log (marginalDensity p s y)) t v) =ᶠ[𝓝 θ]
      fun t ↦ ∑ z : Fin g, posteriorProb p t y z * fderiv ℝ (fun s ↦ Real.log (p s y z)) t v := by
    filter_upwards [hp_diff, hp_ev_pos] with t hdt hpt
    rw [(hasFDerivAt_log_marginalDensity (fun z ↦ (hdt z).hasFDerivAt) hpt).fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun z _ ↦ by
      rw [((hdt z).hasFDerivAt.log (hpt z).ne').fderiv]; simp [smul_eq_mul]
  have hSc_val : ∀ z : Fin g, fderiv ℝ (fun s ↦ Real.log (p s y z)) θ =
      (p θ y z)⁻¹ • fderiv ℝ (fun s ↦ p s y z) θ := fun z ↦
    ((hp_diff.self_of_nhds z).hasFDerivAt.log (hp_pos z).ne').fderiv
  have hsum_fderiv := HasFDerivAt.fun_sum fun z (_ : z ∈ Finset.univ) ↦
    (hasFDerivAt_posteriorProb (fun w ↦ (hp_diff.self_of_nhds w).hasFDerivAt) hp_pos z).fun_mul
      (hSc_diff z)
  refine (hsum_fderiv.congr_of_eventuallyEq hSy_eq).congr_fderiv ?_; ext w
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp
  · have hSy_eval : fderiv ℝ (fun s ↦ Real.log (marginalDensity p s y)) θ w = ∑ z : Fin g,
        posteriorProb p θ y z * fderiv ℝ (fun s ↦ Real.log (p s y z)) θ w := by
      rw [(hasFDerivAt_log_marginalDensity (fun z ↦ (hp_diff.self_of_nhds z).hasFDerivAt)
        hp_pos).fderiv]; simp [smul_eq_mul, hSc_val]
    have h0 : fderiv ℝ (fun s ↦ Real.log (marginalDensity p s y)) θ v * ∑ z : Fin g, posteriorProb p
        θ y z * (fderiv ℝ (fun s ↦ Real.log (p s y z)) θ w - fderiv ℝ (fun s ↦ Real.log
          (marginalDensity p s y)) θ w) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_posteriorProb_eq_one
        (marginalDensity_pos_of_pos hg hp_pos).ne', one_mul, ← hSy_eval, sub_self, mul_zero]
    have hSc_w : ∀ z, ((p θ y z)⁻¹ • fderiv ℝ (fun s ↦ p s y z) θ) w =
        fderiv ℝ (fun s ↦ Real.log (p s y z)) θ w := fun z ↦ by rw [← hSc_val z]
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, sub_apply, smul_eq_mul,
      hSc_w, ← hSy_eval, Finset.sum_add_distrib]
    congr 1; rw [show (∑ x : Fin g, fderiv ℝ (fun s ↦ Real.log (p s y x)) θ v * (posteriorProb p
      θ y x * (fderiv ℝ (fun s ↦ Real.log (p s y x)) θ w - fderiv ℝ (fun s ↦ Real.log
        (marginalDensity p s y)) θ w))) = (∑ z : Fin g, posteriorProb p θ y z * fderiv ℝ (fun s ↦
      Real.log (p s y z)) θ v * (fderiv ℝ (fun s ↦ Real.log (p s y z)) θ w - fderiv ℝ (fun s ↦
        Real.log (marginalDensity p s y)) θ w)) - 0 from by
      rw [sub_zero]; exact Finset.sum_congr rfl fun z _ ↦ by ring]
    conv_lhs => rhs; rw [← h0, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun z _ ↦ by ring
/-- **Univariate working-model Louis second-derivative identity**. -/
theorem hasDerivAt_marginalScore_eq {p : ℝ → 𝒴 → Fin g → ℝ} {θ : ℝ} {y : 𝒴} {dSc : Fin g → ℝ}
    (hp_pos : ∀ z : Fin g, 0 < p θ y z)
    (hp_diff : ∀ᶠ t in 𝓝 θ, ∀ z : Fin g, DifferentiableAt ℝ (fun s ↦ p s y z) t)
    (hSc_diff : ∀ z : Fin g, HasDerivAt (fun t ↦ deriv (fun s ↦ Real.log (p s y z)) t)
      (dSc z) θ) : HasDerivAt (fun t ↦ deriv (fun s ↦ Real.log (marginalDensity p s y)) t)
      (∑ z : Fin g, posteriorProb p θ y z * dSc z + ∑ z : Fin g, posteriorProb p θ y z *
        (deriv (fun s ↦ Real.log (p s y z)) θ -
          deriv (fun s ↦ Real.log (marginalDensity p s y)) θ) ^ 2) θ := by
  refine ((hasFDerivAt_marginalScore_eq (v := (1 : ℝ)) hp_pos hp_diff
    (fun z ↦ (hSc_diff z).hasFDerivAt)).hasDerivAt).congr_deriv ?_
  simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, sub_apply, smul_eq_mul,
    ContinuousLinearMap.toSpanSingleton_apply, one_mul]
  congr 1; exact Finset.sum_congr rfl fun z _ ↦ by
    change _ = posteriorProb p θ y z * ((fderiv ℝ (fun s ↦ Real.log (p s y z)) θ) 1 -
      (fderiv ℝ (fun s ↦ Real.log (marginalDensity p s y)) θ) 1) ^ 2; ring
/-- `ContDiffAt ℝ 2` specialization of `hasDerivAt_marginalScore_eq`. -/
theorem hasDerivAt_marginalScore_eq_of_contDiffAt {p : ℝ → 𝒴 → Fin g → ℝ} {θ : ℝ} {y : 𝒴}
    (hp_pos : ∀ z : Fin g, 0 < p θ y z) (hp_C2 : ∀ z : Fin g, ContDiffAt ℝ 2 (fun t ↦ p t y z) θ) :
    HasDerivAt (fun t ↦ deriv (fun s ↦ Real.log (marginalDensity p s y)) t)
      (∑ z : Fin g, posteriorProb p θ y z * deriv (fun t ↦ deriv (fun s ↦ Real.log (p s y z)) t)
        θ + ∑ z : Fin g, posteriorProb p θ y z * (deriv (fun s ↦ Real.log (p s y z)) θ -
          deriv (fun s ↦ Real.log (marginalDensity p s y)) θ) ^ 2) θ :=
  hasDerivAt_marginalScore_eq hp_pos (eventually_all.2 fun z ↦
    ((hp_C2 z).eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by simp)) fun z ↦
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp θ
      ((((hp_C2 z).log (hp_pos z).ne').fderiv_right (m := 1) le_rfl).differentiableAt
        one_ne_zero)).hasDerivAt
/-- Matrix form of the working-model Louis second-derivative identity on a basis `e : ι → Θ`. -/
theorem fderiv_marginalScore_eq {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {ι : Type*} {p : Θ → 𝒴 → Fin g → ℝ} {θ : Θ} {y : 𝒴} (e : ι → Θ)
    (hp_pos : ∀ z : Fin g, 0 < p θ y z)
    (hp_diff : ∀ᶠ t in 𝓝 θ, ∀ z : Fin g, DifferentiableAt ℝ (fun s ↦ p s y z) t)
    (hSc_diff : ∀ z : Fin g, ∀ i : ι,
      DifferentiableAt ℝ (fun t ↦ fderiv ℝ (fun s ↦ Real.log (p s y z)) t (e i)) θ) :
    (Matrix.of fun i j ↦ fderiv ℝ (fun t ↦ fderiv ℝ (fun s ↦ Real.log (marginalDensity p s y)) t
        (e i)) θ (e j)) = ∑ z : Fin g, posteriorProb p θ y z • (Matrix.of fun i j ↦ fderiv ℝ
        (fun t ↦ fderiv ℝ (fun s ↦ Real.log (p s y z)) t (e i)) θ (e j)) + ∑ z : Fin g,
      posteriorProb p θ y z • (Matrix.of fun i j ↦ (fderiv ℝ (fun s ↦ Real.log (p s y z)) θ (e i) -
        fderiv ℝ (fun s ↦ Real.log (marginalDensity p s y)) θ (e i)) * (fderiv ℝ (fun s ↦ Real.log
          (p s y z)) θ (e j) - fderiv ℝ (fun s ↦ Real.log (marginalDensity p s y)) θ (e j))) := by
  ext i j; simp only [Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]; rw [(hasFDerivAt_marginalScore_eq (v := e i) hp_pos hp_diff
      (fun z ↦ (hSc_diff z i).hasFDerivAt)).fderiv]
  simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, sub_apply, smul_eq_mul]
  congr 1; exact Finset.sum_congr rfl fun z _ ↦ by ring
/-- Differentiability of the working marginal score at `θ` along direction `v`. -/
lemma differentiableAt_marginalScore {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {p : Θ → 𝒴 → Fin g → ℝ} {θ : Θ} {y : 𝒴} {v : Θ}
    (hp_pos : ∀ z : Fin g, 0 < p θ y z)
    (hp_diff : ∀ᶠ t in 𝓝 θ, ∀ z : Fin g, DifferentiableAt ℝ (fun s ↦ p s y z) t)
    (hSc_diff : ∀ z : Fin g,
      DifferentiableAt ℝ (fun t ↦ fderiv ℝ (fun s ↦ Real.log (p s y z)) t v) θ) :
    DifferentiableAt ℝ (fun t ↦ fderiv ℝ (fun s ↦ Real.log (marginalDensity p s y)) t v) θ :=
  (hasFDerivAt_marginalScore_eq hp_pos hp_diff
    (fun z ↦ (hSc_diff z).hasFDerivAt)).differentiableAt

/-- Working-model Louis identity expressed directly in terms of `workingCondVarMatrix`. -/
theorem fderiv_marginalScore_eq_add_workingCondVarMatrix
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {p : Θ → 𝒴 → Fin g → ℝ} {θ : Θ} {y : 𝒴} (e : ι → Θ)
    (hp_pos : ∀ z : Fin g, 0 < p θ y z)
    (hp_diff : ∀ᶠ t in 𝓝 θ, ∀ z : Fin g, DifferentiableAt ℝ (fun s ↦ p s y z) t)
    (hSc_diff : ∀ z : Fin g, ∀ i : ι,
      DifferentiableAt ℝ (fun t ↦ fderiv ℝ (fun s ↦ Real.log (p s y z)) t (e i)) θ) :
    (Matrix.of fun i j ↦ fderiv ℝ
        (fun t ↦ fderiv ℝ (fun s ↦ Real.log (marginalDensity p s y)) t (e i)) θ (e j)) =
      (Matrix.of fun i j ↦ ∑ z : Fin g, posteriorProb p θ y z *
        fderiv ℝ (fun t ↦ fderiv ℝ (fun s ↦ Real.log (p s y z)) t (e i)) θ (e j)) +
      workingCondVarMatrix p θ
        (fun y' z k ↦ fderiv ℝ (fun s ↦ Real.log (p s y' z)) θ (e k)) y := by
  have hwm := workingCondMeanScore_fderiv_log_eq (p := p) (θ := θ) (y := y) e
    (fun w ↦ hp_diff.self_of_nhds w) hp_pos
  rw [fderiv_marginalScore_eq e hp_pos hp_diff hSc_diff]
  ext i j
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    workingCondVarMatrix_apply]
  congr 1; exact Finset.sum_congr rfl fun z _ ↦ by rw [hwm i, hwm j]; ring

end WorkingLouisIdentity

end GodambeMatrices

end Papers.arxiv_2608_23960
end
