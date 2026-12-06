module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aashutosh Sharma, Andreas Bartel, Manuel
   Schaller, "Goal-Oriented Time Adaptivity for Linear Port-Hamiltonian Differential-Algebraic
   Equations of Index 1", arXiv:2605.14082, https://arxiv.org/abs/2605.14082. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14082.Defs
public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic

/-!
# Continuous Reduced Port-Hamiltonian System and Well-Posedness

This module formalizes the continuous-time reduced port-Hamiltonian ODE analysis from Section 2.1
of Sharma, Bartel, and Schaller (`arXiv:2605.14082`): variation-of-constants formula
(`eq:varconst`), weak formulation (`eq:continuous-weak-form`), exponential scaling (`rem:scaling`),
and Proposition 2.3 (`prop:existence`, `eq:stability-continuous`).
-/

namespace Papers.arxiv_2605_14082

open Matrix MeasureTheory
open scoped InnerProductSpace BigOperators

public section

/-! ### Variation-of-Constants Formula and Weak Formulation -/

/-- Reduced ODE generator matrix `A = -E₁₁⁻¹ S ∈ ℝ^{r × r}` in `x₁' = A x₁ + E₁₁⁻¹ F`. -/
noncomputable def ReducedPHSystem.reducedMatrix {r : ℕ} (red : ReducedPHSystem r) :
    Matrix (Fin r) (Fin r) ℝ :=
  -(red.E₁₁⁻¹ * red.S)

theorem ReducedPHSystem.reducedMatrix_def {r : ℕ} (red : ReducedPHSystem r) :
    red.reducedMatrix = -(red.E₁₁⁻¹ * red.S) := by rfl

/-- Continuous linear map `A : StateVec r →L[ℝ] StateVec r` induced by `red.reducedMatrix`. -/
noncomputable def ReducedPHSystem.reducedCLM {r : ℕ} (red : ReducedPHSystem r) :
    StateVec r →L[ℝ] StateVec r :=
  red.reducedMatrix.toEuclideanLin.toContinuousLinearMap

theorem ReducedPHSystem.reducedCLM_def {r : ℕ} (red : ReducedPHSystem r) :
    red.reducedCLM = red.reducedMatrix.toEuclideanLin.toContinuousLinearMap := by rfl

@[simp]
theorem ReducedPHSystem.reducedCLM_apply {r : ℕ} (red : ReducedPHSystem r) (v : StateVec r) :
    red.reducedCLM v = matApply red.reducedMatrix v := by
  rw [reducedCLM_def, matApply_def]; rfl

/-- Variation-of-constants (mild) solution `x₁(t)` of `E₁₁ x₁' + S x₁ = F` with `x₁(0) = x₁₀`
(Eq. (10), `eq:varconst`). -/
noncomputable def ReducedPHSystem.varConstSol {r : ℕ} (red : ReducedPHSystem r)
    (x₁₀ : StateVec r) (F : ℝ → StateVec r) (t : ℝ) : StateVec r :=
  NormedSpace.exp (t • red.reducedCLM) x₁₀ +
    ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • red.reducedCLM) (matApply red.E₁₁⁻¹ (F s))

theorem ReducedPHSystem.varConstSol_def {r : ℕ} (red : ReducedPHSystem r)
    (x₁₀ : StateVec r) (F : ℝ → StateVec r) (t : ℝ) :
    red.varConstSol x₁₀ F t = NormedSpace.exp (t • red.reducedCLM) x₁₀ +
      ∫ s in (0 : ℝ)..t,
        NormedSpace.exp ((t - s) • red.reducedCLM) (matApply red.E₁₁⁻¹ (F s)) := by rfl

@[simp]
theorem ReducedPHSystem.varConstSol_zero {r : ℕ} (red : ReducedPHSystem r)
    (x₁₀ : StateVec r) (F : ℝ → StateVec r) :
    red.varConstSol x₁₀ F 0 = x₁₀ := by
  simp [varConstSol_def, zero_smul, NormedSpace.exp_zero]

/-- Weak derivative `x₁'(t) = -E₁₁⁻¹ S x₁(t) + E₁₁⁻¹ F(t)` of `red.varConstSol x₁₀ F`. -/
noncomputable def ReducedPHSystem.varConstDeriv {r : ℕ} (red : ReducedPHSystem r)
    (x₁₀ : StateVec r) (F : ℝ → StateVec r) (t : ℝ) : StateVec r :=
  matApply red.reducedMatrix (red.varConstSol x₁₀ F t) + matApply red.E₁₁⁻¹ (F t)

theorem ReducedPHSystem.varConstDeriv_def {r : ℕ} (red : ReducedPHSystem r)
    (x₁₀ : StateVec r) (F : ℝ → StateVec r) (t : ℝ) :
    red.varConstDeriv x₁₀ F t =
      matApply red.reducedMatrix (red.varConstSol x₁₀ F t) + matApply red.E₁₁⁻¹ (F t) := by rfl

/-- Weak formulation of `E₁₁ x₁' + S x₁ = F` on `(0, T)` with `x₁(0) = x₁₀`
(Eq. (14), `eq:continuous-weak-form`). -/
def ReducedPHSystem.IsWeakSol {r : ℕ} (red : ReducedPHSystem r) (T : ℝ)
    (x₁₀ : StateVec r) (F x₁ x₁' : ℝ → StateVec r) : Prop :=
  IsH1On 0 T x₁ x₁' ∧ x₁ 0 = x₁₀ ∧
    ∀ φ : ℝ → StateVec r, MemLp φ 2 (volume.restrict (Set.Ioc 0 T)) →
      ∫ t in (0 : ℝ)..T, ⟪matApply red.E₁₁ (x₁' t) + matApply red.S (x₁ t), φ t⟫_ℝ =
        ∫ t in (0 : ℝ)..T, ⟪F t, φ t⟫_ℝ

theorem ReducedPHSystem.isWeakSol_def {r : ℕ} (red : ReducedPHSystem r) (T : ℝ)
    (x₁₀ : StateVec r) (F x₁ x₁' : ℝ → StateVec r) :
    red.IsWeakSol T x₁₀ F x₁ x₁' = (IsH1On 0 T x₁ x₁' ∧ x₁ 0 = x₁₀ ∧
      ∀ φ : ℝ → StateVec r, MemLp φ 2 (volume.restrict (Set.Ioc 0 T)) →
        ∫ t in (0 : ℝ)..T, ⟪matApply red.E₁₁ (x₁' t) + matApply red.S (x₁ t), φ t⟫_ℝ =
          ∫ t in (0 : ℝ)..T, ⟪F t, φ t⟫_ℝ) := by rfl

theorem ReducedPHSystem.isWeakSol_iff {r : ℕ} {red : ReducedPHSystem r} {T : ℝ}
    {x₁₀ : StateVec r} {F x₁ x₁' : ℝ → StateVec r} :
    red.IsWeakSol T x₁₀ F x₁ x₁' ↔ IsH1On 0 T x₁ x₁' ∧ x₁ 0 = x₁₀ ∧
      ∀ φ : ℝ → StateVec r, MemLp φ 2 (volume.restrict (Set.Ioc 0 T)) →
        ∫ t in (0 : ℝ)..T, ⟪matApply red.E₁₁ (x₁' t) + matApply red.S (x₁ t), φ t⟫_ℝ =
          ∫ t in (0 : ℝ)..T, ⟪F t, φ t⟫_ℝ := by rfl

/-! ### Private Measure, Operator, and Inequality Helpers -/

private lemma memLp_matApply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) {μ : Measure ℝ}
    {f : ℝ → StateVec n} (hf : MemLp f 2 μ) : MemLp (fun s => matApply M (f s)) 2 μ := by
  let L : StateVec n →L[ℝ] StateVec m := M.toEuclideanLin.toContinuousLinearMap
  have hrew : (fun s => matApply M (f s)) = L ∘ f := by ext s i; rw [matApply_def]; rfl
  rw [hrew]; exact L.comp_memLp' hf

private lemma memLp_real_mul_smul {r : ℕ} {a b : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    {y : ℝ → StateVec r} (hy : MemLp y 2 (volume.restrict (Set.Ioc a b))) :
    MemLp (fun t => g t • y t) 2 (volume.restrict (Set.Ioc a b)) := by
  have hmeas := ((hg.continuousOn.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
    measurableSet_Ioc).smul hy.aestronglyMeasurable
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  refine (hy.norm.const_mul C).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC t (Set.Ioc_subset_Icc_self ht)) (norm_nonneg _)

private lemma norm_exp_smul_clm_le {r : ℕ} (A : StateVec r →L[ℝ] StateVec r) (t : ℝ) :
    ‖NormedSpace.exp (t • A)‖ ≤ Real.exp (‖A‖ * |t|) := by
  simpa only [Real.norm_eq_abs] using
    TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le A t

private lemma continuous_exp_smul_clm {r : ℕ} (A : StateVec r →L[ℝ] StateVec r) {α : Type*}
    [TopologicalSpace α] {φ : α → ℝ} (hφ : Continuous φ) :
    Continuous (fun x => NormedSpace.exp (φ x • A)) :=
  (NormedSpace.contDiff_exp (𝕂 := ℝ) (k := 0)).continuous.comp (hφ.smul continuous_const)

private lemma aesm_clm_exp_apply {r : ℕ} (A : StateVec r →L[ℝ] StateVec r) {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {φ : α → ℝ} (hφ : AEStronglyMeasurable φ μ)
    {g : α → StateVec r} (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun x => NormedSpace.exp (φ x • A) (g x)) μ :=
  (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
    (((continuous_exp_smul_clm A continuous_id).comp_aestronglyMeasurable hφ).prodMk hg)

private lemma intervalIntegrable_exp_sub_smul_apply {r : ℕ} (A : StateVec r →L[ℝ] StateVec r)
    {t : ℝ} (ht : 0 ≤ t) {g : ℝ → StateVec r} (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 t))) :
    IntervalIntegrable (fun s => NormedSpace.exp ((t - s) • A) (g s)) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have hg_int := hg.integrable one_le_two
  refine (hg_int.norm.const_mul (Real.exp (‖A‖ * t))).mono' (aesm_clm_exp_apply A
    ((continuous_const.sub continuous_id : Continuous fun s : ℝ => t - s).aestronglyMeasurable)
    hg_int.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hexp : ‖NormedSpace.exp ((t - s) • A)‖ ≤ Real.exp (‖A‖ * t) := by
    refine (norm_exp_smul_clm_le A (t - s)).trans (Real.exp_le_exp.mpr ?_)
    rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
    exact mul_le_mul_of_nonneg_left (by linarith [hs.1]) (norm_nonneg _)
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))

private lemma hasDerivAt_exp_sub_smul_apply {r : ℕ} (A : StateVec r →L[ℝ] StateVec r)
    (s : ℝ) (v : StateVec r) (τ : ℝ) :
    HasDerivAt (fun u => NormedSpace.exp ((u - s) • A) v)
      (A (NormedSpace.exp ((τ - s) • A) v)) τ := by
  have hd := (hasDerivAt_exp_smul_const' A (τ - s)).scomp τ ((hasDerivAt_id τ).sub_const s)
  simpa using hd.clm_apply (hasDerivAt_const τ v)

private lemma norm_add_sq_le_two_mul {a b : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) {x : ℝ}
    (hx : x ≤ a + b) (hx0 : 0 ≤ x) : x ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  have h1 := pow_le_pow_left₀ hx0 hx 2
  have h2 := two_mul_le_add_sq a b
  linarith [show (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 by ring]

private lemma sq_integral_mul_le_integral_sq_mul_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u v : α → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ s, u s * v s ∂μ) ^ 2 ≤ (∫ s, u s ^ 2 ∂μ) * (∫ s, v s ^ 2 ∂μ) := by
  let A := ∫ s, u s ^ 2 ∂μ; let B := ∫ s, u s * v s ∂μ; let C := ∫ s, v s ^ 2 ∂μ
  have hA := hu.integrable_sq; have hC := hv.integrable_sq
  have hB : Integrable (fun s => u s * v s) μ := hu.integrable_mul hv
  have hquad : ∀ r : ℝ, 0 ≤ A - 2 * r * B + r ^ 2 * C := fun r => by
    have hnn : 0 ≤ ∫ s, (u s - r * v s) ^ 2 ∂μ := integral_nonneg fun s => sq_nonneg _
    have hsub_int : Integrable (fun s => u s ^ 2 - 2 * r * (u s * v s)) μ :=
      hA.sub (hB.const_mul (2 * r))
    have hcongr : ∫ s, (u s - r * v s) ^ 2 ∂μ =
        ∫ s, ((u s ^ 2 - 2 * r * (u s * v s)) + r ^ 2 * v s ^ 2) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun s => by ring)
    rw [hcongr, integral_add hsub_int (hC.const_mul (r ^ 2)),
      integral_sub hA (hB.const_mul (2 * r)), integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hCn : 0 ≤ C := integral_nonneg fun s => sq_nonneg _
  rcases eq_or_lt_of_le hCn with hC0 | hC_pos
  · have hB0 : B = 0 := by
      by_contra hBne
      have hq := hquad ((A + 1) / (2 * B)); rw [← hC0, mul_zero, add_zero] at hq
      have hcalc : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp
      linarith
    change B ^ 2 ≤ A * C; rw [hB0, sq, mul_zero]
    exact mul_nonneg (integral_nonneg fun s => sq_nonneg _) hCn
  · have hq := hquad (B / C)
    have hcalc : A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C := by field_simp; ring
    rw [hcalc] at hq; exact (div_le_iff₀ hC_pos).mp (sub_nonneg.mp hq)

private lemma norm_sq_le_inv_lambdaMinE_mul_energyNormSq {r : ℕ} (red : ReducedPHSystem r)
    (hr : 0 < r) (v : StateVec r) : ‖v‖ ^ 2 ≤ red.lambdaMinE⁻¹ * energyNormSq red.E₁₁ v := by
  have hl := red.lambdaMinE_mul_norm_sq_le v; have hp := red.lambdaMinE_pos hr
  calc ‖v‖ ^ 2 = red.lambdaMinE⁻¹ * (red.lambdaMinE * ‖v‖ ^ 2) := by field_simp
    _ ≤ red.lambdaMinE⁻¹ * energyNormSq red.E₁₁ v :=
      mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hp.le)

/-! ### Exponential Scaling Transformation (Remark 2.2) -/

/-- Exponentially scaled trajectory `x_μ(t) = e^{-μ t} x(t)` (Remark 2.2, `rem:scaling`). -/
noncomputable def scaledTraj {r : ℕ} (μ : ℝ) (x : ℝ → StateVec r) (t : ℝ) : StateVec r :=
  Real.exp (-μ * t) • x t

theorem scaledTraj_def {r : ℕ} (μ : ℝ) (x : ℝ → StateVec r) (t : ℝ) :
    scaledTraj μ x t = Real.exp (-μ * t) • x t := by rfl

@[simp]
theorem scaledTraj_apply {r : ℕ} (μ : ℝ) (x : ℝ → StateVec r) (t : ℝ) :
    scaledTraj μ x t = Real.exp (-μ * t) • x t := by rfl

/-- **Remark 2.2 (`H¹` regularity under scaling)**:
If `x₁ ∈ H¹(0, T; ℝʳ)` with weak derivative `x₁'`, then `x_μ(t) = e^{-μ t} x₁(t)` belongs to
`H¹(0, T; ℝʳ)` with weak derivative `e^{-μ t} (x₁'(t) - μ x₁(t))`. -/
theorem scaledTraj_isH1On {r : ℕ} (μ : ℝ) {T : ℝ} (hT : 0 ≤ T) {x₁ x₁' : ℝ → StateVec r}
    (hx : IsH1On 0 T x₁ x₁') :
    IsH1On 0 T (scaledTraj μ x₁) (fun t => Real.exp (-μ * t) • (x₁' t - μ • x₁ t)) := by
  have hx' := (isH1On_def 0 T x₁ x₁' ▸ hx).1
  rw [isH1On_def]
  refine ⟨memLp_real_mul_smul (by fun_prop) (hx'.sub ((hx.memLp hT).const_smul μ)), fun t ht => ?_⟩
  have hx_t := hx.mono hT le_rfl ht.1 ht.2
  have hx_t' := (isH1On_def 0 t x₁ x₁' ▸ hx_t).1
  have hcont_exp : Continuous (fun s : ℝ => Real.exp (-μ * s)) := by fun_prop
  have hderiv_exp : ∀ s : ℝ,
      HasDerivAt (fun τ : ℝ => Real.exp (-μ * τ)) (-μ * Real.exp (-μ * s)) s := fun s => by
    have h := ((hasDerivAt_id s).const_mul (-μ)).exp
    simp only [id_eq, mul_one] at h
    rwa [mul_comm (Real.exp _)] at h
  ext i
  let ei : StateVec r := EuclideanSpace.single i (1 : ℝ)
  let z : ℝ → StateVec r := fun s => Real.exp (-μ * s) • ei
  let z' : ℝ → StateVec r := fun s => (-μ * Real.exp (-μ * s)) • ei
  have hz : IsH1On 0 t z z' := by
    have hc : ContinuousOn z' (Set.Icc 0 t) :=
      ((continuous_const.mul hcont_exp).smul continuous_const).continuousOn
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    have hz_mem : MemLp z' 2 (volume.restrict (Set.Ioc 0 t)) := by
      refine MemLp.of_bound ((hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc) C ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hC s (Set.Ioc_subset_Icc_self hs)
    rw [isH1On_def]; refine ⟨hz_mem, fun τ _ => ?_⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := τ) (f := z) (f' := z')
      (fun s _ => (hderiv_exp s).smul_const ei)
      (((continuous_const.mul hcont_exp).smul continuous_const).intervalIntegrable 0 τ)]
    abel
  have hibp := IsH1On.integral_inner_add_integral_inner ht.1 (1 : Matrix (Fin r) (Fin r) ℝ) hx_t hz
  simp only [matApply_one] at hibp
  have hint_x' : IntervalIntegrable (fun s => Real.exp (-μ * s) • x₁' s) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
      ((memLp_real_mul_smul hcont_exp hx_t').integrable one_le_two)
  have hint_x : IntervalIntegrable (fun s => (-μ * Real.exp (-μ * s)) • x₁ s) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
      ((memLp_real_mul_smul (continuous_const.mul hcont_exp) (hx_t.memLp ht.1)).integrable
        one_le_two)
  have hL_pull : (∫ s in (0 : ℝ)..t, ⟪x₁' s, z s⟫_ℝ) =
      ⟪∫ s in (0 : ℝ)..t, Real.exp (-μ * s) • x₁' s, ei⟫_ℝ := by
    rw [intervalIntegral.integral_congr (a := 0) (b := t) (μ := volume)
      (g := fun s => ⟪Real.exp (-μ * s) • x₁' s, ei⟫_ℝ)
      fun s _ => by simp [z, inner_smul_left, inner_smul_right]]
    simpa only [innerSL_apply_apply, real_inner_comm] using
      (innerSL ℝ ei).intervalIntegral_comp_comm hint_x'
  have hR_pull : (∫ s in (0 : ℝ)..t, ⟪x₁ s, z' s⟫_ℝ) =
      ⟪∫ s in (0 : ℝ)..t, (-μ * Real.exp (-μ * s)) • x₁ s, ei⟫_ℝ := by
    rw [intervalIntegral.integral_congr (a := 0) (b := t) (μ := volume)
      (g := fun s => ⟪(-μ * Real.exp (-μ * s)) • x₁ s, ei⟫_ℝ)
      fun s _ => by simp [z', inner_smul_left, inner_smul_right]]
    simpa only [innerSL_apply_apply, real_inner_comm] using
      (innerSL ℝ ei).intervalIntegral_comp_comm hint_x
  have hrhs : ⟪x₁ t, z t⟫_ℝ - ⟪x₁ 0, z 0⟫_ℝ = ⟪scaledTraj μ x₁ t - scaledTraj μ x₁ 0, ei⟫_ℝ := by
    simp [z, scaledTraj_apply, inner_smul_left, inner_smul_right, inner_sub_left]
  have hcongr : (fun s => Real.exp (-μ * s) • x₁' s + (-μ * Real.exp (-μ * s)) • x₁ s) =
      fun s => Real.exp (-μ * s) • (x₁' s - μ • x₁ s) := by
    ext s j; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  rw [hL_pull, hR_pull, ← inner_add_left, ← intervalIntegral.integral_add hint_x' hint_x,
    hrhs, hcongr] at hibp
  have hcoord : ∀ v : StateVec r, ⟪v, ei⟫_ℝ = v i := fun v => by
    rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp
  have h0 : (scaledTraj μ x₁ t - scaledTraj μ x₁ 0) i =
      (∫ s in (0 : ℝ)..t, Real.exp (-μ * s) • (x₁' s - μ • x₁ s)) i := by
    rw [← hcoord, ← hcoord, ← hibp]
  simp only [PiLp.add_apply]
  linarith [show (scaledTraj μ x₁ t - scaledTraj μ x₁ 0) i =
    scaledTraj μ x₁ t i - scaledTraj μ x₁ 0 i from rfl]

/-- Pointwise differential identity for the exponential scaling transformation (Remark 2.2). -/
theorem scaledTraj_ode_identity {r : ℕ} (E₁₁ S : Matrix (Fin r) (Fin r) ℝ) (μ t : ℝ)
    (x₁ x₁' : ℝ → StateVec r) :
    matApply E₁₁ (Real.exp (-μ * t) • (x₁' t - μ • x₁ t)) +
        matApply (S + μ • E₁₁) (scaledTraj μ x₁ t) =
      Real.exp (-μ * t) • (matApply E₁₁ (x₁' t) + matApply S (x₁ t)) := by
  ext i
  simp only [scaledTraj_apply, matApply_smul, matApply_sub, matApply_add_matrix,
    matApply_smul_matrix, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **Remark 2.2 (`rem:scaling`)**:
If `x₁ ∈ H¹(0, T; ℝʳ)` solves `E₁₁ x₁' + S x₁ = F` a.e. on `(0, T]`, then `x_μ(t) = e^{-μ t} x₁(t)`
is `H¹(0, T; ℝʳ)` with derivative `e^{-μ t}(x₁' - μ x₁)` and satisfies the shifted equation. -/
theorem scaledTraj_solves_shifted {r : ℕ} (red : ReducedPHSystem r) (μ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {x₁ x₁' F : ℝ → StateVec r} (hx : IsH1On 0 T x₁ x₁')
    (hode : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
      matApply red.E₁₁ (x₁' t) + matApply red.S (x₁ t) = F t) :
    IsH1On 0 T (scaledTraj μ x₁) (fun t => Real.exp (-μ * t) • (x₁' t - μ • x₁ t)) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
        matApply red.E₁₁ (Real.exp (-μ * t) • (x₁' t - μ • x₁ t)) +
            matApply (red.S + μ • red.E₁₁) (scaledTraj μ x₁ t) =
          Real.exp (-μ * t) • F t := by
  refine ⟨scaledTraj_isH1On μ hT hx, ?_⟩
  filter_upwards [hode] with t ht; rw [scaledTraj_ode_identity, ht]

/-! ### Proposition 2.3: Well-Posedness, Regularity, and Stability -/

private lemma memLp_duhamel_integrand {r : ℕ} (red : ReducedPHSystem r) {T : ℝ}
    {F : ℝ → StateVec r} (hF : MemLp F 2 (volume.restrict (Set.Ioc 0 T))) :
    MemLp (fun s => NormedSpace.exp ((-s) • red.reducedCLM) (matApply red.E₁₁⁻¹ (F s))) 2
      (volume.restrict (Set.Ioc 0 T)) := by
  have hg := memLp_matApply red.E₁₁⁻¹ hF
  have hmeas := aesm_clm_exp_apply red.reducedCLM
    (continuous_neg : Continuous fun s : ℝ => -s).aestronglyMeasurable hg.aestronglyMeasurable
  let C : ℝ := Real.exp (‖red.reducedCLM‖ * T)
  refine (hg.norm.const_mul C).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hle : ‖NormedSpace.exp ((-s) • red.reducedCLM)‖ ≤ C := by
    refine (norm_exp_smul_clm_le red.reducedCLM (-s)).trans (Real.exp_le_exp.mpr ?_)
    rw [abs_neg, abs_of_pos hs.1]; exact mul_le_mul_of_nonneg_left hs.2 (norm_nonneg _)
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

/-- Continuity of `red.varConstSol x₁₀ F` on `[0, T]` when `F ∈ L²(0, T; ℝʳ)`. -/
theorem ReducedPHSystem.varConstSol_continuousOn {r : ℕ} (red : ReducedPHSystem r)
    {T : ℝ} (hT : 0 ≤ T) (x₁₀ : StateVec r) {F : ℝ → StateVec r}
    (hF : MemLp F 2 (volume.restrict (Set.Ioc 0 T))) :
    ContinuousOn (red.varConstSol x₁₀ F) (Set.Icc 0 T) := by
  let A := red.reducedCLM
  let g : ℝ → StateVec r := fun s => matApply red.E₁₁⁻¹ (F s)
  have hint_exp : IntervalIntegrable (fun s => NormedSpace.exp ((-s) • A) (g s)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      ((memLp_duhamel_integrand red hF).integrable one_le_two)
  have hprim : ContinuousOn (fun t => x₁₀ + ∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • A) (g s))
      (Set.Icc 0 T) :=
    continuousOn_const.add (by simpa [Set.uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' hint_exp Set.left_mem_uIcc)
  have hexp_cont := continuous_exp_smul_clm A continuous_id
  have hrew : ∀ t ∈ Set.Icc 0 T, red.varConstSol x₁₀ F t =
      NormedSpace.exp (t • A) (x₁₀ + ∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • A) (g s)) := by
    intro t ht
    have hint_t := hint_exp.mono_set
      (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le ht.1 ht.2))
    have hpull := (NormedSpace.exp (t • A)).intervalIntegral_comp_comm hint_t
    have hcongr :
        ∫ s in (0 : ℝ)..t, NormedSpace.exp (t • A) (NormedSpace.exp ((-s) • A) (g s)) =
          ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) (g s) :=
      intervalIntegral.integral_congr fun s _ => by
        change (NormedSpace.exp (t • A) * NormedSpace.exp ((-s) • A)) (g s) = _
        rw [← NormedSpace.exp_add_smul A t (-s), ← sub_eq_add_neg]
    rw [red.varConstSol_def, map_add, ← hpull, hcongr]
  exact (hexp_cont.continuousOn.clm_apply hprim).congr fun t ht => hrew t ht

/-- **Proposition 2.3 (`H¹` regularity of mild solution)**:
For `T ≥ 0` and `F ∈ L²(0, T; ℝʳ)`, `red.varConstSol x₁₀ F` belongs to `H¹(0, T; ℝʳ)` with
weak derivative `red.varConstDeriv x₁₀ F`. -/
theorem ReducedPHSystem.varConstSol_isH1On {r : ℕ} (red : ReducedPHSystem r)
    {T : ℝ} (hT : 0 ≤ T) (x₁₀ : StateVec r) {F : ℝ → StateVec r}
    (hF : MemLp F 2 (volume.restrict (Set.Ioc 0 T))) :
    IsH1On 0 T (red.varConstSol x₁₀ F) (red.varConstDeriv x₁₀ F) := by
  let A := red.reducedCLM; let g : ℝ → StateVec r := fun s => matApply red.E₁₁⁻¹ (F s)
  have hg_mem := memLp_matApply red.E₁₁⁻¹ hF
  have hx_cont := red.varConstSol_continuousOn hT x₁₀ hF
  have hx_mem : MemLp (red.varConstSol x₁₀ F) 2 (volume.restrict (Set.Ioc 0 T)) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
    refine MemLp.of_bound ((hx_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc) C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hC t (Set.Ioc_subset_Icc_self ht)
  have hderiv_mem : MemLp (red.varConstDeriv x₁₀ F) 2 (volume.restrict (Set.Ioc 0 T)) := by
    have hrew : red.varConstDeriv x₁₀ F = fun t => A (red.varConstSol x₁₀ F t) + g t := by
      ext t i; rw [red.varConstDeriv_def, red.reducedCLM_apply]
    rw [hrew]; exact (A.comp_memLp' hx_mem).add hg_mem
  rw [isH1On_def]; refine ⟨hderiv_mem, fun t ht => ?_⟩
  let μ := volume.restrict (Set.Ioc 0 t)
  have hg_t := hg_mem.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl)
  have hg_int := hg_t.integrable one_le_two
  have hg_iInt := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr hg_int
  have hhom_iInt : IntervalIntegrable (fun τ => A (NormedSpace.exp (τ • A) x₁₀)) volume 0 t :=
    (A.continuous.comp ((continuous_exp_smul_clm A continuous_id).clm_apply
      continuous_const)).intervalIntegrable 0 t
  have hhom_eq : ∫ τ in (0 : ℝ)..t, A (NormedSpace.exp (τ • A) x₁₀) =
      NormedSpace.exp (t • A) x₁₀ - x₁₀ := by
    simpa [NormedSpace.exp_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := t) (f := fun τ => NormedSpace.exp (τ • A) x₁₀)
      (fun τ _ => by simpa [sub_zero] using hasDerivAt_exp_sub_smul_apply A 0 x₁₀ τ) hhom_iInt
  let K : ℝ → ℝ → StateVec r := fun τ s =>
    if s ≤ τ then A (NormedSpace.exp ((τ - s) • A) (g s)) else 0
  have hK_meas : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) := by
    have hexp := continuous_exp_smul_clm A (continuous_fst.sub continuous_snd)
    have hphi : AEStronglyMeasurable
        (fun p : ℝ × ℝ => A (NormedSpace.exp ((p.1 - p.2) • A) (g p.2))) (μ.prod μ) :=
      A.continuous.comp_aestronglyMeasurable ((continuous_fst.clm_apply continuous_snd
        ).comp_aestronglyMeasurable (hexp.aestronglyMeasurable.prodMk
          (hg_int.aestronglyMeasurable.comp_snd (μ := μ))))
    exact (hphi.indicator (measurableSet_le measurable_snd measurable_fst)).congr
      (Filter.Eventually.of_forall fun p => by simp [K, Function.uncurry, Set.indicator])
  have hK_int : Integrable (Function.uncurry K) (μ.prod μ) := by
    let M : ℝ := ‖A‖ * Real.exp (‖A‖ * t)
    refine ((integrable_const M).mul_prod hg_int.norm).mono' hK_meas ?_
    rw [show μ.prod μ = (volume.prod volume).restrict (Set.Ioc 0 t ×ˢ Set.Ioc 0 t) from
      Measure.prod_restrict (Set.Ioc 0 t) (Set.Ioc 0 t)]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    dsimp only [K, Function.uncurry]
    split_ifs with hle
    · have hexp : ‖NormedSpace.exp ((p.1 - p.2) • A)‖ ≤ Real.exp (‖A‖ * t) := by
        refine (norm_exp_smul_clm_le A (p.1 - p.2)).trans (Real.exp_le_exp.mpr ?_)
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact mul_le_mul_of_nonneg_left (by linarith [hp.1.2, hp.2.1]) (norm_nonneg _)
      calc ‖A (NormedSpace.exp ((p.1 - p.2) • A) (g p.2))‖
          ≤ ‖A‖ * (‖NormedSpace.exp ((p.1 - p.2) • A)‖ * ‖g p.2‖) :=
            (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
              (norm_nonneg _))
        _ ≤ M * ‖g p.2‖ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))
              (norm_nonneg _)
    · simp only [norm_zero]
      exact mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (norm_nonneg _)
  have hK_row : ∀ τ ∈ Set.Ioc 0 t,
      ∫ s, K τ s ∂μ = A (∫ s in (0 : ℝ)..τ, NormedSpace.exp ((τ - s) • A) (g s)) := fun τ hτ => by
    have hτs := intervalIntegrable_exp_sub_smul_apply A hτ.1.le
      (hg_t.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hτ.2) le_rfl))
    have h2 : ∫ s in Set.Ioc 0 t, K τ s = ∫ s in Set.Ioc 0 t, Set.indicator (Set.Iic τ)
        (fun s => A (NormedSpace.exp ((τ - s) • A) (g s))) s :=
      setIntegral_congr_fun measurableSet_Ioc fun s _ => by simp [K, Set.indicator, Set.mem_Iic]
    rw [show ∫ s, K τ s ∂μ = ∫ s in Set.Ioc 0 t, K τ s from rfl, h2,
      setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic, min_eq_right hτ.2,
      ← intervalIntegral.integral_of_le hτ.1.le, A.intervalIntegral_comp_comm hτs]
  have hlhs : ∫ τ, ∫ s, K τ s ∂μ ∂μ =
      ∫ τ in (0 : ℝ)..t, A (∫ s in (0 : ℝ)..τ, NormedSpace.exp ((τ - s) • A) (g s)) := by
    rw [intervalIntegral.integral_of_le ht.1]
    exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ => hK_row τ hτ
  have hrhs : ∫ s, ∫ τ, K τ s ∂μ ∂μ =
      ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((t - s) • A) (g s) - g s) := by
    rw [intervalIntegral.integral_of_le ht.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have h2 : ∫ τ in Set.Ioc 0 t, K τ s = ∫ τ in Set.Ioc 0 t, Set.indicator (Set.Ici s)
        (fun τ => A (NormedSpace.exp ((τ - s) • A) (g s))) τ :=
      setIntegral_congr_fun measurableSet_Ioc fun τ _ => by simp [K, Set.indicator, Set.mem_Ici]
    have hset : Set.Ioc 0 t ∩ Set.Ici s = Set.Icc s t := by
      ext τ; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
      exact ⟨fun ⟨⟨_, hτt⟩, hsτ⟩ => ⟨hsτ, hτt⟩,
        fun ⟨hsτ, hτt⟩ => ⟨⟨lt_of_lt_of_le hs.1 hsτ, hτt⟩, hsτ⟩⟩
    have hc : Continuous (fun τ : ℝ => A (NormedSpace.exp ((τ - s) • A) (g s))) :=
      A.continuous.comp ((continuous_exp_smul_clm A (continuous_id.sub continuous_const)).clm_apply
        continuous_const)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := t)
      (f := fun τ => NormedSpace.exp ((τ - s) • A) (g s))
      (fun τ _ => hasDerivAt_exp_sub_smul_apply A s (g s) τ) (hc.intervalIntegrable s t)
    rw [show ∫ τ, K τ s ∂μ = ∫ τ in Set.Ioc 0 t, K τ s from rfl, h2,
      setIntegral_indicator measurableSet_Ici, hset, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hs.2, hftc, sub_self, zero_smul, NormedSpace.exp_zero]
    simp
  have hinhom_iInt : IntervalIntegrable
      (fun τ => A (∫ s in (0 : ℝ)..τ, NormedSpace.exp ((τ - s) • A) (g s))) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    refine hK_int.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact hK_row τ hτ
  have hinhom_eq : ∫ τ in (0 : ℝ)..t, A (∫ s in (0 : ℝ)..τ, NormedSpace.exp ((τ - s) • A) (g s)) =
      (∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) (g s)) - ∫ s in (0 : ℝ)..t, g s := by
    rw [← hlhs, MeasureTheory.integral_integral_swap hK_int, hrhs,
      intervalIntegral.integral_sub (intervalIntegrable_exp_sub_smul_apply A ht.1 hg_t) hg_iInt]
  have hderiv_split : ∀ τ : ℝ, red.varConstDeriv x₁₀ F τ =
      A (NormedSpace.exp (τ • A) x₁₀) +
        A (∫ s in (0 : ℝ)..τ, NormedSpace.exp ((τ - s) • A) (g s)) + g τ := fun τ => by
    rw [red.varConstDeriv_def, ← reducedCLM_apply, red.varConstSol_def, map_add]
  have hsum12 : IntervalIntegrable (fun τ => A (NormedSpace.exp (τ • A) x₁₀) +
      A (∫ s in (0 : ℝ)..τ, NormedSpace.exp ((τ - s) • A) (g s))) volume 0 t :=
    hhom_iInt.add hinhom_iInt
  simp_rw [hderiv_split]
  rw [intervalIntegral.integral_add hsum12 hg_iInt,
    intervalIntegral.integral_add hhom_iInt hinhom_iInt, hhom_eq, hinhom_eq, red.varConstSol_zero,
    red.varConstSol_def]
  abel

/-- Pointwise ODE identity: `E₁₁ (varConstDeriv x₁₀ F t) + S (varConstSol x₁₀ F t) = F t`. -/
theorem ReducedPHSystem.varConstSol_ode_eq {r : ℕ} (red : ReducedPHSystem r)
    (x₁₀ : StateVec r) (F : ℝ → StateVec r) (t : ℝ) :
    matApply red.E₁₁ (red.varConstDeriv x₁₀ F t) +
        matApply red.S (red.varConstSol x₁₀ F t) = F t := by
  have hEE : red.E₁₁ * red.E₁₁⁻¹ = 1 :=
    Matrix.mul_nonsing_inv red.E₁₁ ((Matrix.isUnit_iff_isUnit_det _).mp red.posDef_E₁₁.isUnit)
  rw [red.varConstDeriv_def, matApply_add, ← matApply_mul, ← matApply_mul,
    red.reducedMatrix_def, Matrix.mul_neg, ← Matrix.mul_assoc, hEE, Matrix.one_mul,
    matApply_neg_matrix, matApply_one]
  abel

/-- **Proposition 2.3 (Mild solution is a weak solution)**:
For `T ≥ 0` and `F ∈ L²(0, T; ℝʳ)`, `red.varConstSol x₁₀ F` is a weak solution of
`E₁₁ x₁' + S x₁ = F` with initial datum `x₁₀` (`eq:continuous-weak-form`). -/
theorem ReducedPHSystem.varConstSol_isWeakSol {r : ℕ} (red : ReducedPHSystem r)
    {T : ℝ} (hT : 0 ≤ T) (x₁₀ : StateVec r) {F : ℝ → StateVec r}
    (hF : MemLp F 2 (volume.restrict (Set.Ioc 0 T))) :
    red.IsWeakSol T x₁₀ F (red.varConstSol x₁₀ F) (red.varConstDeriv x₁₀ F) :=
  ⟨red.varConstSol_isH1On hT x₁₀ hF, red.varConstSol_zero x₁₀ F, fun _ _ =>
    intervalIntegral.integral_congr fun t _ => by rw [red.varConstSol_ode_eq]⟩

/-- **Proposition 2.3 (Uniqueness of weak solutions)**:
Any two weak solutions `x₁, y₁` of `E₁₁ x' + S x = F` on `(0, T)` with `x₁(0) = y₁(0) = x₁₀`
agree everywhere on `[0, T]`. -/
theorem ReducedPHSystem.weakSol_unique {r : ℕ} (red : ReducedPHSystem r)
    {T : ℝ} (hT : 0 ≤ T) {x₁₀ : StateVec r} {F x₁ x₁' y₁ y₁' : ℝ → StateVec r}
    (hx : red.IsWeakSol T x₁₀ F x₁ x₁') (hy : red.IsWeakSol T x₁₀ F y₁ y₁') :
    ∀ t ∈ Set.Icc 0 T, x₁ t = y₁ t := by
  let w : ℝ → StateVec r := fun t => x₁ t - y₁ t
  let w' : ℝ → StateVec r := fun t => x₁' t - y₁' t
  have hw : IsH1On 0 T w w' := hx.1.sub hT hy.1
  have hw0 : w 0 = 0 := by simp [w, hx.2.1, hy.2.1]
  let ν := volume.restrict (Set.Ioc 0 T)
  have hx1' := (isH1On_def 0 T x₁ x₁' ▸ hx.1).1
  have hy1' := (isH1On_def 0 T y₁ y₁' ▸ hy.1).1
  have hw' := (isH1On_def 0 T w w' ▸ hw).1
  have hint_inner : ∀ {u v : ℝ → StateVec r}, MemLp u 2 ν → MemLp v 2 ν →
      IntervalIntegrable (fun t => ⟪u t, v t⟫_ℝ) volume 0 T := fun hu hv =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr ((hu.norm.integrable_mul hv.norm).mono'
      (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ => abs_real_inner_le_norm _ _))
  have hx_mem : MemLp (fun t => matApply red.E₁₁ (x₁' t) + matApply red.S (x₁ t)) 2 ν :=
    (memLp_matApply red.E₁₁ hx1').add (memLp_matApply red.S (hx.1.memLp hT))
  have hy_mem : MemLp (fun t => matApply red.E₁₁ (y₁' t) + matApply red.S (y₁ t)) 2 ν :=
    (memLp_matApply red.E₁₁ hy1').add (memLp_matApply red.S (hy.1.memLp hT))
  let φ : ℝ → StateVec r := fun t => matApply red.E₁₁ (w' t) + matApply red.S (w t)
  have hφ_mem : MemLp φ 2 ν := (memLp_matApply red.E₁₁ hw').add (memLp_matApply red.S (hw.memLp hT))
  have hweak_zero : ∫ t in (0 : ℝ)..T, ⟪φ t, φ t⟫_ℝ = 0 := by
    have hsub : (∫ t in (0 : ℝ)..T, ⟪matApply red.E₁₁ (x₁' t) + matApply red.S (x₁ t), φ t⟫_ℝ) -
        (∫ t in (0 : ℝ)..T, ⟪matApply red.E₁₁ (y₁' t) + matApply red.S (y₁ t), φ t⟫_ℝ) = 0 := by
      rw [hx.2.2 φ hφ_mem, hy.2.2 φ hφ_mem, sub_self]
    rw [← intervalIntegral.integral_sub
      (hint_inner hx_mem hφ_mem) (hint_inner hy_mem hφ_mem)] at hsub
    refine (intervalIntegral.integral_congr fun t _ => ?_).trans hsub
    have hpt : φ t = (matApply red.E₁₁ (x₁' t) + matApply red.S (x₁ t)) -
        (matApply red.E₁₁ (y₁' t) + matApply red.S (y₁ t)) := by
      simp only [φ, w, w', matApply_sub]; abel
    calc ⟪φ t, φ t⟫_ℝ
        = ⟪(matApply red.E₁₁ (x₁' t) + matApply red.S (x₁ t)) -
            (matApply red.E₁₁ (y₁' t) + matApply red.S (y₁ t)), φ t⟫_ℝ := by rw [hpt]
      _ = _ := inner_sub_left _ _ _
  have hφ_ae : φ =ᵐ[ν] 0 := by
    rw [intervalIntegral.integral_of_le hT] at hweak_zero
    have h0 := (setIntegral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) hφ_mem.norm.integrable_sq).mp
      (by simpa only [real_inner_self_eq_norm_sq] using hweak_zero)
    filter_upwards [h0] with t ht
    simpa only [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero] using ht
  intro t ht
  have hibp := IsH1On.integral_inner_add_integral_inner ht.1 red.E₁₁
    (hw.mono hT le_rfl ht.1 ht.2) (hw.mono hT le_rfl ht.1 ht.2)
  have hEt : red.E₁₁ᵀ = red.E₁₁ := red.posDef_E₁₁.isHermitian.eq
  have hsym : ∀ s, ⟪matApply red.E₁₁ (w s), w' s⟫_ℝ = ⟪matApply red.E₁₁ (w' s), w s⟫_ℝ :=
    fun s => by rw [inner_matApply_left, hEt, real_inner_comm]
  simp_rw [hsym] at hibp
  have hint_nonpos : ∫ s in (0 : ℝ)..t, ⟪matApply red.E₁₁ (w' s), w s⟫_ℝ ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    have hcongr : ∫ s in Set.Ioc 0 t, ⟪matApply red.E₁₁ (w' s), w s⟫_ℝ =
        ∫ s in Set.Ioc 0 t, -⟪matApply red.S (w s), w s⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl)
        hφ_ae] with s hs
      rw [eq_neg_of_add_eq_zero_left hs, inner_neg_left]
    rw [hcongr]
    exact integral_nonpos fun s => neg_nonpos.mpr (red.inner_S_nonneg (w s))
  have henergy_nonpos : energyNormSq red.E₁₁ (w t) ≤ 0 := by
    rw [energyNormSq_def]
    have h0 : ⟪matApply red.E₁₁ (w 0), w 0⟫_ℝ = 0 := by rw [hw0, matApply_zero, inner_zero_left]
    linarith
  have hw_t_zero : w t = 0 := by by_contra hne; linarith [energyNormSq_pos red.posDef_E₁₁ hne]
  exact sub_eq_zero.mp hw_t_zero

/-- **Proposition 2.3 (Pointwise `C⁰` + `L²` stability on finite horizon `[0, T]`)**:
For `r > 0` and `T ≥ 0`, there exists `c ≥ 0` independent of `x₁₀` and `F` such that every
mild solution `x₁ = red.varConstSol x₁₀ F` satisfies Eq. (15) (`eq:stability-continuous`) at
every `t ∈ [0, T]`. -/
theorem ReducedPHSystem.prop_existence_stability_pointwise {r : ℕ} (red : ReducedPHSystem r)
    (hr : 0 < r) {T : ℝ} (hT : 0 ≤ T) :
    ∃ c ≥ 0, ∀ (x₁₀ : StateVec r) (F : ℝ → StateVec r),
      MemLp F 2 (volume.restrict (Set.Ioc 0 T)) →
      ∀ t ∈ Set.Icc 0 T,
        ‖red.varConstSol x₁₀ F t‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖red.varConstSol x₁₀ F s‖ ^ 2 ≤
          c * ((∫ s in (0 : ℝ)..T, ‖F s‖ ^ 2) + energyNormSq red.E₁₁ x₁₀) := by
  let A := red.reducedCLM; let M : ℝ := Real.exp (‖A‖ * T)
  let L_inv : StateVec r →L[ℝ] StateVec r := red.E₁₁⁻¹.toEuclideanLin.toContinuousLinearMap
  let C_inv : ℝ := ‖L_inv‖
  let C₀ : ℝ := max (2 * M ^ 2 * red.lambdaMinE⁻¹) (2 * M ^ 2 * C_inv ^ 2 * T)
  have hC₀_nonneg : 0 ≤ C₀ := le_max_of_le_left
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (inv_nonneg.mpr (red.lambdaMinE_pos hr).le))
  refine ⟨(1 + T) * C₀, mul_nonneg (by linarith) hC₀_nonneg, fun x₁₀ F hF => ?_⟩
  let x₁ := red.varConstSol x₁₀ F
  have hpoint : ∀ t ∈ Set.Icc 0 T,
      ‖x₁ t‖ ^ 2 ≤ C₀ * ((∫ s in (0 : ℝ)..T, ‖F s‖ ^ 2) + energyNormSq red.E₁₁ x₁₀) := by
    intro t ht
    have hM_le : ∀ τ : ℝ, 0 ≤ τ → τ ≤ T → ‖NormedSpace.exp (τ • A)‖ ≤ M := fun τ h0 hτ => by
      refine (norm_exp_smul_clm_le A τ).trans (Real.exp_le_exp.mpr ?_)
      rw [abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left hτ (norm_nonneg _)
    have hnorm_hom : ‖NormedSpace.exp (t • A) x₁₀‖ ≤ M * ‖x₁₀‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hM_le t ht.1 ht.2) (norm_nonneg _))
    have hg_t := (memLp_matApply red.E₁₁⁻¹ hF).mono_measure
      (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl)
    have hduhamel_iInt := intervalIntegrable_exp_sub_smul_apply A ht.1 hg_t
    have hF_t := hF.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl)
    have hnorm_inhom : ‖∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A)
        (matApply red.E₁₁⁻¹ (F s))‖ ≤ (M * C_inv) * ∫ s in (0 : ℝ)..t, ‖F s‖ := by
      calc ‖∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) (matApply red.E₁₁⁻¹ (F s))‖
          ≤ ∫ s in (0 : ℝ)..t, ‖NormedSpace.exp ((t - s) • A) (matApply red.E₁₁⁻¹ (F s))‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ∫ s in (0 : ℝ)..t, (M * C_inv) * ‖F s‖ := by
            rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
            refine setIntegral_mono_ae_restrict hduhamel_iInt.norm.1
              ((hF_t.norm.integrable one_le_two).const_mul (M * C_inv)) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            have hts := hM_le (t - s) (sub_nonneg.mpr hs.2) (by linarith [hs.1, ht.2])
            have hinv : ‖matApply red.E₁₁⁻¹ (F s)‖ ≤ C_inv * ‖F s‖ := by
              rw [show matApply red.E₁₁⁻¹ (F s) = L_inv (F s) by rw [matApply_def]; rfl]
              exact L_inv.le_opNorm (F s)
            calc ‖NormedSpace.exp ((t - s) • A) (matApply red.E₁₁⁻¹ (F s))‖
                ≤ ‖NormedSpace.exp ((t - s) • A)‖ * ‖matApply red.E₁₁⁻¹ (F s)‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ M * (C_inv * ‖F s‖) := mul_le_mul hts hinv (norm_nonneg _) (Real.exp_pos _).le
              _ = (M * C_inv) * ‖F s‖ := by ring
        _ = (M * C_inv) * ∫ s in (0 : ℝ)..t, ‖F s‖ := intervalIntegral.integral_const_mul _ _
    have hx_sq : ‖x₁ t‖ ^ 2 ≤ 2 * (M * ‖x₁₀‖) ^ 2 +
        2 * ((M * C_inv) * ∫ s in (0 : ℝ)..t, ‖F s‖) ^ 2 :=
      norm_add_sq_le_two_mul (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
        (mul_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
          (intervalIntegral.integral_nonneg ht.1 fun _ _ => norm_nonneg _))
        ((norm_add_le _ _).trans (add_le_add hnorm_hom hnorm_inhom)) (norm_nonneg _)
    have hcs : (∫ s in (0 : ℝ)..t, ‖F s‖) ^ 2 ≤ (t - 0) * ∫ s in (0 : ℝ)..t, ‖F s‖ ^ 2 := by
      let μt := volume.restrict (Set.Ioc 0 t)
      have h1 := sq_integral_mul_le_integral_sq_mul_integral_sq (memLp_const (1 : ℝ) (μ := μt))
        hF_t.norm
      have hvol : ∫ _ in Set.Ioc 0 t, (1 : ℝ) ^ 2 = t - 0 := by
        simp [Real.volume_real_Ioc_of_le ht.1]
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      have h1' : (∫ s, ‖F s‖ ∂μt) ^ 2 ≤ (∫ _ in Set.Ioc 0 t, (1 : ℝ) ^ 2) * ∫ s, ‖F s‖ ^ 2 ∂μt := by
        simpa only [one_mul] using h1
      rwa [hvol] at h1'
    have hF_int_le : ∫ s in (0 : ℝ)..t, ‖F s‖ ^ 2 ≤ ∫ s in (0 : ℝ)..T, ‖F s‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le hT]
      exact setIntegral_mono_set hF.norm.integrable_sq
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall fun _ hs => Set.Ioc_subset_Ioc_right ht.2 hs)
    have ht1 : 2 * (M * ‖x₁₀‖) ^ 2 ≤ C₀ * energyNormSq red.E₁₁ x₁₀ := by
      calc 2 * (M * ‖x₁₀‖) ^ 2 = 2 * M ^ 2 * ‖x₁₀‖ ^ 2 := by ring
        _ ≤ 2 * M ^ 2 * (red.lambdaMinE⁻¹ * energyNormSq red.E₁₁ x₁₀) :=
            mul_le_mul_of_nonneg_left (norm_sq_le_inv_lambdaMinE_mul_energyNormSq red hr x₁₀)
              (by positivity)
        _ = (2 * M ^ 2 * red.lambdaMinE⁻¹) * energyNormSq red.E₁₁ x₁₀ := by ring
        _ ≤ C₀ * energyNormSq red.E₁₁ x₁₀ := mul_le_mul_of_nonneg_right (le_max_left _ _)
            (energyNormSq_nonneg red.posDef_E₁₁.posSemidef x₁₀)
    have ht2 : 2 * ((M * C_inv) * ∫ s in (0 : ℝ)..t, ‖F s‖) ^ 2 ≤
        C₀ * ∫ s in (0 : ℝ)..T, ‖F s‖ ^ 2 := by
      have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..T, ‖F s‖ ^ 2 :=
        intervalIntegral.integral_nonneg hT fun _ _ => sq_nonneg _
      calc 2 * ((M * C_inv) * ∫ s in (0 : ℝ)..t, ‖F s‖) ^ 2
          = (2 * M ^ 2 * C_inv ^ 2) * (∫ s in (0 : ℝ)..t, ‖F s‖) ^ 2 := by ring
        _ ≤ (2 * M ^ 2 * C_inv ^ 2) * ((t - 0) * ∫ s in (0 : ℝ)..t, ‖F s‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ ≤ (2 * M ^ 2 * C_inv ^ 2) * (T * ∫ s in (0 : ℝ)..T, ‖F s‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (by linarith [ht.2]) hF_int_le
              (intervalIntegral.integral_nonneg ht.1 fun _ _ => sq_nonneg _) hT) (by positivity)
        _ = (2 * M ^ 2 * C_inv ^ 2 * T) * ∫ s in (0 : ℝ)..T, ‖F s‖ ^ 2 := by ring
        _ ≤ C₀ * ∫ s in (0 : ℝ)..T, ‖F s‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hint_nn
    linarith [mul_add C₀ (∫ s in (0 : ℝ)..T, ‖F s‖ ^ 2) (energyNormSq red.E₁₁ x₁₀)]
  have hx_iInt : IntervalIntegrable (fun s => ‖x₁ s‖ ^ 2) volume 0 T :=
    ((red.varConstSol_continuousOn hT x₁₀ hF).norm.pow 2).intervalIntegrable_of_Icc hT
  have hL2_bound : ∫ s in (0 : ℝ)..T, ‖x₁ s‖ ^ 2 ≤
      T * (C₀ * ((∫ s in (0 : ℝ)..T, ‖F s‖ ^ 2) + energyNormSq red.E₁₁ x₁₀)) := by
    have hm := intervalIntegral.integral_mono_on hT hx_iInt intervalIntegrable_const hpoint
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
    linarith
  intro t ht; linarith [hpoint t ht]

/-- **Proposition 2.3 (`eq:stability-continuous`, supremum form)**:
For `r > 0` and `T ≥ 0`, there exists `c ≥ 0` independent of `x₁₀` and `F` such that
`⨆ t ∈ Set.Icc 0 T, ‖x₁(t)‖² + ∫₀ᵀ ‖x₁(t)‖² dt ≤ c (∫₀ᵀ ‖F(t)‖² dt + ‖x₁₀‖_{E₁₁}²)`. -/
theorem ReducedPHSystem.prop_existence_stability {r : ℕ} (red : ReducedPHSystem r)
    (hr : 0 < r) {T : ℝ} (hT : 0 ≤ T) :
    ∃ c ≥ 0, ∀ (x₁₀ : StateVec r) (F : ℝ → StateVec r),
      MemLp F 2 (volume.restrict (Set.Ioc 0 T)) →
      (⨆ t ∈ Set.Icc 0 T, ‖red.varConstSol x₁₀ F t‖ ^ 2) +
          ∫ t in (0 : ℝ)..T, ‖red.varConstSol x₁₀ F t‖ ^ 2 ≤
        c * ((∫ t in (0 : ℝ)..T, ‖F t‖ ^ 2) + energyNormSq red.E₁₁ x₁₀) := by
  obtain ⟨c, hc, hpt⟩ := red.prop_existence_stability_pointwise hr hT
  refine ⟨c, hc, fun x₁₀ F hF => ?_⟩
  let x₁ := red.varConstSol x₁₀ F
  let I := ∫ t in (0 : ℝ)..T, ‖x₁ t‖ ^ 2
  let R := c * ((∫ t in (0 : ℝ)..T, ‖F t‖ ^ 2) + energyNormSq red.E₁₁ x₁₀)
  have h0 : 0 ≤ R - I := by linarith [hpt x₁₀ F hF 0 ⟨le_rfl, hT⟩, sq_nonneg ‖x₁ 0‖]
  have hsup : ⨆ t ∈ Set.Icc 0 T, ‖x₁ t‖ ^ 2 ≤ R - I := by
    refine ciSup_le fun t => ?_
    by_cases ht : t ∈ Set.Icc 0 T
    · simpa [ht] using show ‖x₁ t‖ ^ 2 ≤ R - I by linarith [hpt x₁₀ F hF t ht]
    · simp [ht, h0]
  linarith

/-- **Proposition 2.3 (`L²` regularity of the algebraic variable)**:
For any `KernelSplitting sys`, if `x₁ ∈ L²(0, T; ℝʳ)` and `u ∈ L²(0, T; ℝᵐ)`, then
`t ↦ ks.x₂Hat (x₁ t) (u t)` belongs to `L²(0, T; ℝ^{n - r})`. -/
theorem prop_existence_algebraic_memLp {n m r : ℕ} {sys : LinearPHDAE n m r}
    (ks : KernelSplitting sys) {T : ℝ} {x₁ : ℝ → StateVec r} {u : ℝ → StateVec m}
    (hx₁ : MemLp x₁ 2 (volume.restrict (Set.Ioc 0 T)))
    (hu : MemLp u 2 (volume.restrict (Set.Ioc 0 T))) :
    MemLp (fun t => ks.x₂Hat (x₁ t) (u t)) 2 (volume.restrict (Set.Ioc 0 T)) := by
  have hsum := (memLp_matApply ks.A₂₁ hx₁).add (memLp_matApply ks.B₂ hu)
  have hrew : (fun t => ks.x₂Hat (x₁ t) (u t)) =
      fun t => matApply (-ks.A₂₂⁻¹) (matApply ks.A₂₁ (x₁ t) + matApply ks.B₂ (u t)) := by
    ext t i; rw [ks.x₂Hat_def, matApply_neg_matrix]
  rw [hrew]; exact memLp_matApply (-ks.A₂₂⁻¹) hsum

/-- **Proposition 2.3 (`L²` regularity of algebraic component for mild solution)**:
For `T ≥ 0` and `u ∈ L²(0, T; ℝᵐ)`, the algebraic variable reconstructed from `x₁ = varConstSol`
and `u` lies in `L²(0, T; ℝ^{n - r})`. -/
theorem prop_existence_algebraic_varConst_memLp {n m r : ℕ} {sys : LinearPHDAE n m r}
    (ks : KernelSplitting sys) {T : ℝ} (hT : 0 ≤ T) (x₁₀ : StateVec r)
    {u : ℝ → StateVec m} (hu : MemLp u 2 (volume.restrict (Set.Ioc 0 T))) :
    MemLp (fun t => ks.x₂Hat
      (ks.toReduced.varConstSol x₁₀ (fun s => matApply ks.B_red (u s)) t) (u t))
      2 (volume.restrict (Set.Ioc 0 T)) :=
  prop_existence_algebraic_memLp ks
    ((ks.toReduced.varConstSol_isH1On hT x₁₀ (memLp_matApply ks.B_red hu)).memLp hT) hu

private lemma reducedMatrix_aeval_clm {r : ℕ} (red : ReducedPHSystem r) :
    Polynomial.aeval red.reducedCLM red.reducedMatrix.charpoly = 0 := by
  let φ : Matrix (Fin r) (Fin r) ℝ →ₐ[ℝ] (StateVec r →L[ℝ] StateVec r) :=
    { toFun := fun M => M.toEuclideanLin.toContinuousLinearMap
      map_one' := by
        ext v i; have h := matApply_one v; rw [matApply_def] at h
        exact congrArg (fun z : StateVec r => z i) h
      map_mul' := fun A B => by
        ext v i; have h := matApply_mul A B v; simp only [matApply_def] at h
        exact congrArg (fun z : StateVec r => z i) h
      map_zero' := by
        ext v i; have h := matApply_zero_matrix (m := r) (n := r) v; rw [matApply_def] at h
        exact congrArg (fun z : StateVec r => z i) h
      map_add' := fun A B => by
        ext v i; have h := matApply_add_matrix A B v; simp only [matApply_def] at h
        exact congrArg (fun z : StateVec r => z i) h
      commutes' := fun c => by
        ext v i
        simp [Algebra.algebraMap_eq_smul_one] }
  have hφ : φ red.reducedMatrix = red.reducedCLM := rfl
  rw [← hφ, Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly, map_zero]

/-- Exponential operator-norm decay for `NormedSpace.exp (t • red.reducedCLM)` when
`red.reducedMatrix` is Hurwitz stable. -/
theorem ReducedPHSystem.exists_exp_decay_reducedCLM_of_hurwitz {r : ℕ} (red : ReducedPHSystem r)
    (hHur : red.reducedMatrix.IsHurwitzStable) :
    ∃ K ω : ℝ, 0 < K ∧ 0 < ω ∧
      ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • red.reducedCLM)‖ ≤ K * Real.exp (-ω * t) :=
  red.reducedCLM.exists_norm_exp_smul_le_of_aeval_eq_zero
    (reducedMatrix_aeval_clm red) (Matrix.isHurwitzStable_iff.mp hHur)

private lemma integral_exp_neg_mul_sub_right_le {ω t a b : ℝ} (hω : 0 < ω) (hbt : b ≤ t) :
    ∫ s in a..b, Real.exp (-ω * (t - s)) ≤ ω⁻¹ := by
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ => ω⁻¹ * Real.exp (-ω * (t - u))) (Real.exp (-ω * (t - s))) s :=
    fun s => by
      have hd : HasDerivAt (fun u : ℝ => -ω * (t - u)) ω s := by
        simpa using ((hasDerivAt_id s).const_sub t).const_mul (-ω)
      simpa [mul_comm, mul_assoc, hω.ne'] using hd.exp.const_mul ω⁻¹
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
    (Continuous.intervalIntegrable (by fun_prop) a b)]
  have h1 : Real.exp (-ω * (t - b)) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hω.le) (sub_nonneg.mpr hbt))
  have h2 : 0 < Real.exp (-ω * (t - a)) := Real.exp_pos _
  nlinarith [inv_pos.mpr hω]

private lemma integral_exp_neg_mul_sub_left_le {ω s a b : ℝ} (hω : 0 < ω) (hsa : s ≤ a) :
    ∫ t in a..b, Real.exp (-ω * (t - s)) ≤ ω⁻¹ := by
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun u : ℝ => -(ω⁻¹) * Real.exp (-ω * (u - s))) (Real.exp (-ω * (t - s))) t :=
    fun t => by
      have hd : HasDerivAt (fun u : ℝ => -ω * (u - s)) (-ω) t := by
        simpa using ((hasDerivAt_id t).sub_const s).const_mul (-ω)
      simpa [mul_comm, mul_assoc, hω.ne'] using hd.exp.const_mul (-(ω⁻¹))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (Continuous.intervalIntegrable (by fun_prop) a b)]
  have h1 : Real.exp (-ω * (a - s)) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hω.le) (sub_nonneg.mpr hsa))
  have h2 : 0 < Real.exp (-ω * (b - s)) := Real.exp_pos _
  nlinarith [inv_pos.mpr hω]

private lemma sq_integral_exp_mul_norm_le {r : ℕ} {ω t : ℝ} (hω : 0 < ω) (ht : 0 ≤ t)
    {g : ℝ → StateVec r} (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 t))) :
    (∫ s in (0 : ℝ)..t, Real.exp (-ω * (t - s)) * ‖g s‖) ^ 2 ≤
      ω⁻¹ * ∫ s in (0 : ℝ)..t, Real.exp (-ω * (t - s)) * ‖g s‖ ^ 2 := by
  let μ := volume.restrict (Set.Ioc 0 t)
  let u : ℝ → ℝ := fun s => Real.exp (-ω * (t - s) / 2)
  let v : ℝ → ℝ := fun s => Real.exp (-ω * (t - s) / 2) * ‖g s‖
  have hu_cont : Continuous u := by fun_prop
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont.continuousOn
  have hu_mem : MemLp u 2 μ := by
    refine MemLp.of_bound ((hu_cont.continuousOn.mono Set.Ioc_subset_Icc_self
      ).aestronglyMeasurable measurableSet_Ioc) C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hC s (Set.Ioc_subset_Icc_self hs)
  have hv_mem : MemLp v 2 μ := by
    refine (hg.norm.const_mul C).mono' (hu_cont.aestronglyMeasurable.mul
      hg.norm.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hC s (Set.Ioc_subset_Icc_self hs)) (norm_nonneg _)
  have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq hu_mem hv_mem
  have hexp_half : ∀ s : ℝ, Real.exp (-ω * (t - s) / 2) * Real.exp (-ω * (t - s) / 2) =
      Real.exp (-ω * (t - s)) := fun s => by rw [← Real.exp_add]; ring_nf
  have huv : (fun s => u s * v s) = fun s => Real.exp (-ω * (t - s)) * ‖g s‖ := by
    ext s; simp only [u, v, ← mul_assoc, hexp_half]
  have hu2 : (fun s => u s ^ 2) = fun s => Real.exp (-ω * (t - s)) := by
    ext s; simp only [u, sq, hexp_half]
  have hv2 : (fun s => v s ^ 2) = fun s => Real.exp (-ω * (t - s)) * ‖g s‖ ^ 2 := by
    ext s; calc v s ^ 2 = (u s * u s) * ‖g s‖ ^ 2 := by simp only [u, v]; ring
      _ = Real.exp (-ω * (t - s)) * ‖g s‖ ^ 2 := by simp only [u, hexp_half]
  rw [huv, hu2, hv2, ← intervalIntegral.integral_of_le ht, ← intervalIntegral.integral_of_le ht,
    ← intervalIntegral.integral_of_le ht] at hcs
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (-ω * (t - s)) * ‖g s‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  exact hcs.trans (mul_le_mul_of_nonneg_right (integral_exp_neg_mul_sub_right_le hω le_rfl) hnn)

private lemma duhamel_norm_sq_le_of_exp_decay {r : ℕ} (A : StateVec r →L[ℝ] StateVec r)
    {K ω t : ℝ} (hK : 0 < K) (hω : 0 < ω) (ht : 0 ≤ t)
    (hdecay : ∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp (s • A)‖ ≤ K * Real.exp (-ω * s))
    {g : ℝ → StateVec r} (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 t))) :
    ‖∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) (g s)‖ ^ 2 ≤
      (K ^ 2 * ω⁻¹) * ∫ s in (0 : ℝ)..t, Real.exp (-ω * (t - s)) * ‖g s‖ ^ 2 := by
  have hduhamel_iInt : IntervalIntegrable (fun s => NormedSpace.exp ((t - s) • A) (g s))
      volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    refine ((hg.integrable one_le_two).norm.const_mul K).mono' (aesm_clm_exp_apply A
      ((continuous_const.sub continuous_id : Continuous fun s : ℝ => t - s).aestronglyMeasurable)
      hg.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hexp_le : Real.exp (-ω * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hω.le) (sub_nonneg.mpr hs.2))
    calc ‖NormedSpace.exp ((t - s) • A) (g s)‖
        ≤ (K * Real.exp (-ω * (t - s))) * ‖g s‖ := (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hdecay (t - s) (sub_nonneg.mpr hs.2)) (norm_nonneg _))
      _ ≤ (K * 1) * ‖g s‖ := by gcongr
      _ = K * ‖g s‖ := by ring
  have hnorm_le : ‖∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) (g s)‖ ≤
      K * ∫ s in (0 : ℝ)..t, Real.exp (-ω * (t - s)) * ‖g s‖ := by
    have hexp_cont : Continuous (fun s : ℝ => Real.exp (-ω * (t - s))) := by fun_prop
    have hint_rhs : IntegrableOn (fun s => K * (Real.exp (-ω * (t - s)) * ‖g s‖))
        (Set.Ioc 0 t) volume := by
      refine ((hg.integrable one_le_two).norm.const_mul K).mono'
        ((hexp_cont.aestronglyMeasurable.mul hg.norm.aestronglyMeasurable).const_mul K) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hexp_le : Real.exp (-ω * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hω.le) (sub_nonneg.mpr hs.2))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK.le
        (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)))]
      calc K * (Real.exp (-ω * (t - s)) * ‖g s‖) ≤ K * (1 * ‖g s‖) := by gcongr
        _ = K * ‖g s‖ := by ring
    calc ‖∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) (g s)‖
        ≤ ∫ s in (0 : ℝ)..t, ‖NormedSpace.exp ((t - s) • A) (g s)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ s in (0 : ℝ)..t, K * (Real.exp (-ω * (t - s)) * ‖g s‖) := by
          rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
          refine setIntegral_mono_ae_restrict hduhamel_iInt.norm.1 hint_rhs ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          calc ‖NormedSpace.exp ((t - s) • A) (g s)‖
              ≤ (K * Real.exp (-ω * (t - s))) * ‖g s‖ := (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (hdecay (t - s) (sub_nonneg.mpr hs.2)) (norm_nonneg _))
            _ = K * (Real.exp (-ω * (t - s)) * ‖g s‖) := by ring
      _ = K * ∫ s in (0 : ℝ)..t, Real.exp (-ω * (t - s)) * ‖g s‖ :=
          intervalIntegral.integral_const_mul _ _
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  calc ‖∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) (g s)‖ ^ 2
      ≤ K ^ 2 * (∫ s in (0 : ℝ)..t, Real.exp (-ω * (t - s)) * ‖g s‖) ^ 2 := by nlinarith [hsq]
    _ ≤ (K ^ 2 * ω⁻¹) * ∫ s in (0 : ℝ)..t, Real.exp (-ω * (t - s)) * ‖g s‖ ^ 2 := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (sq_integral_exp_mul_norm_le hω ht hg) (sq_nonneg K)

private lemma integral_integral_exp_neg_mul_sq_le {r : ℕ} {ω T : ℝ} (hω : 0 < ω) (hT : 0 ≤ T)
    {g : ℝ → StateVec r} (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 T))) :
    IntegrableOn (fun t => ∫ s in (0 : ℝ)..t, Real.exp (-ω * (t - s)) * ‖g s‖ ^ 2)
        (Set.Ioc 0 T) volume ∧
      ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, Real.exp (-ω * (t - s)) * ‖g s‖ ^ 2 ≤
        ω⁻¹ * ∫ s in (0 : ℝ)..T, ‖g s‖ ^ 2 := by
  let μ := volume.restrict (Set.Ioc 0 T)
  let Φ : ℝ → ℝ → ℝ := fun t s => if s ≤ t then Real.exp (-ω * (t - s)) * ‖g s‖ ^ 2 else 0
  have hΦ_meas : AEStronglyMeasurable (Function.uncurry Φ) (μ.prod μ) := by
    have hexp_cont : Continuous (fun p : ℝ × ℝ => Real.exp (-ω * (p.1 - p.2))) := by fun_prop
    have hphi := hexp_cont.aestronglyMeasurable.mul
      ((hg.norm.aestronglyMeasurable.pow 2).comp_snd (μ := μ))
    exact (hphi.indicator (measurableSet_le measurable_snd measurable_fst)).congr
      (Filter.Eventually.of_forall fun p => by simp [Φ, Function.uncurry, Set.indicator])
  have hΦ_int : Integrable (Function.uncurry Φ) (μ.prod μ) := by
    refine ((integrable_const (1 : ℝ)).mul_prod hg.norm.integrable_sq).mono' hΦ_meas ?_
    rw [show μ.prod μ = (volume.prod volume).restrict (Set.Ioc 0 T ×ˢ Set.Ioc 0 T) from
      Measure.prod_restrict (Set.Ioc 0 T) (Set.Ioc 0 T)]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p _
    dsimp only [Φ, Function.uncurry]
    split_ifs with hle
    · have hexp_le : Real.exp (-ω * (p.1 - p.2)) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hω.le) (sub_nonneg.mpr hle))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)), one_mul]
      exact mul_le_of_le_one_left (sq_nonneg _) hexp_le
    · simp
  have hrow : ∀ t ∈ Set.Ioc 0 T,
      ∫ y, Φ t y ∂μ = ∫ s in (0 : ℝ)..t, Real.exp (-ω * (t - s)) * ‖g s‖ ^ 2 := fun t ht => by
    have h1 : ∫ s in Set.Ioc 0 T, Φ t s = ∫ s in Set.Ioc 0 T, Set.indicator (Set.Iic t)
        (fun s => Real.exp (-ω * (t - s)) * ‖g s‖ ^ 2) s :=
      setIntegral_congr_fun measurableSet_Ioc fun s _ => by simp [Φ, Set.indicator, Set.mem_Iic]
    rw [show ∫ y, Φ t y ∂μ = ∫ s in Set.Ioc 0 T, Φ t s from rfl, h1,
      setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic, min_eq_right ht.2,
      ← intervalIntegral.integral_of_le ht.1.le]
  have hI_int_left : IntegrableOn
      (fun t => ∫ s in (0 : ℝ)..t, Real.exp (-ω * (t - s)) * ‖g s‖ ^ 2)
      (Set.Ioc 0 T) volume := by
    refine hΦ_int.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hrow t ht
  refine ⟨hI_int_left, ?_⟩
  have hlhs : ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, Real.exp (-ω * (t - s)) * ‖g s‖ ^ 2 =
      ∫ t, ∫ s, Φ t s ∂μ ∂μ := by
    rw [intervalIntegral.integral_of_le hT]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht => (hrow t ht).symm
  have hrhs_eq : ∀ s ∈ Set.Ioc 0 T, ∫ t, Φ t s ∂μ =
      ‖g s‖ ^ 2 * ∫ t in s..T, Real.exp (-ω * (t - s)) := fun s hs => by
    have h1 : ∫ t in Set.Ioc 0 T, Φ t s = ∫ t in Set.Ioc 0 T, Set.indicator (Set.Ici s)
        (fun t => Real.exp (-ω * (t - s)) * ‖g s‖ ^ 2) t :=
      setIntegral_congr_fun measurableSet_Ioc fun t _ => by simp [Φ, Set.indicator, Set.mem_Ici]
    have hset : Set.Ioc 0 T ∩ Set.Ici s = Set.Icc s T := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
      exact ⟨fun ⟨⟨_, htT⟩, hst⟩ => ⟨hst, htT⟩,
        fun ⟨hst, htT⟩ => ⟨⟨lt_of_lt_of_le hs.1 hst, htT⟩, hst⟩⟩
    rw [show ∫ t, Φ t s ∂μ = ∫ t in Set.Ioc 0 T, Φ t s from rfl, h1,
      setIntegral_indicator measurableSet_Ici, hset, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hs.2, intervalIntegral.integral_mul_const, mul_comm]
  rw [hlhs, MeasureTheory.integral_integral_swap hΦ_int, intervalIntegral.integral_of_le hT,
    ← integral_const_mul]
  refine setIntegral_mono_ae_restrict hΦ_int.integral_prod_right
    (hg.norm.integrable_sq.const_mul ω⁻¹) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [hrhs_eq s hs, mul_comm]
  exact mul_le_mul_of_nonneg_right (integral_exp_neg_mul_sub_left_le hω le_rfl) (sq_nonneg _)

/-- **Proposition 2.3 (Uniform-in-`T` stability under Hurwitz stability)**:
If `r > 0` and `A = -E₁₁⁻¹ S` is Hurwitz stable, then there exists `c ≥ 0` **uniform in
`T ≥ 0`**, `x₁₀`, and `F` such that every mild solution `x₁ = red.varConstSol x₁₀ F` satisfies
`‖x₁(t)‖² + ∫₀ᵀ ‖x₁(s)‖² ds ≤ c (∫₀ᵀ ‖F(s)‖² ds + ‖x₁₀‖_{E₁₁}²)` for all `t ∈ [0, T]`. -/
theorem ReducedPHSystem.prop_existence_stability_uniform_of_hurwitz {r : ℕ}
    (red : ReducedPHSystem r) (hr : 0 < r) (hHur : red.reducedMatrix.IsHurwitzStable) :
    ∃ c ≥ 0, ∀ (T : ℝ), 0 ≤ T → ∀ (x₁₀ : StateVec r) (F : ℝ → StateVec r),
      MemLp F 2 (volume.restrict (Set.Ioc 0 T)) →
      ∀ t ∈ Set.Icc 0 T,
        ‖red.varConstSol x₁₀ F t‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖red.varConstSol x₁₀ F s‖ ^ 2 ≤
          c * ((∫ s in (0 : ℝ)..T, ‖F s‖ ^ 2) + energyNormSq red.E₁₁ x₁₀) := by
  obtain ⟨K, ω, hK, hω, hdecay⟩ := red.exists_exp_decay_reducedCLM_of_hurwitz hHur
  let A := red.reducedCLM
  let L_inv : StateVec r →L[ℝ] StateVec r := red.E₁₁⁻¹.toEuclideanLin.toContinuousLinearMap
  let C_inv : ℝ := ‖L_inv‖
  let C_hom : ℝ := 2 * K ^ 2 * red.lambdaMinE⁻¹ * (1 + (2 * ω)⁻¹)
  let C_inhom : ℝ := 2 * K ^ 2 * C_inv ^ 2 * (ω⁻¹ + ω⁻¹ ^ 2)
  let c : ℝ := max C_hom C_inhom
  refine ⟨c, le_max_of_le_left (by have := (red.lambdaMinE_pos hr).le; positivity),
    fun T hT x₁₀ F hF => ?_⟩
  let x₁ := red.varConstSol x₁₀ F
  let g : ℝ → StateVec r := fun s => matApply red.E₁₁⁻¹ (F s)
  have hg_mem := memLp_matApply red.E₁₁⁻¹ hF
  have hx10_sq := norm_sq_le_inv_lambdaMinE_mul_energyNormSq red hr x₁₀
  have hhom_pt : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • A) x₁₀‖ ^ 2 ≤ K ^ 2 * Real.exp (-2 * ω * t) * ‖x₁₀‖ ^ 2 :=
    fun t ht => by
      have h1 := (ContinuousLinearMap.le_opNorm (NormedSpace.exp (t • A)) x₁₀).trans
        (mul_le_mul_of_nonneg_right (hdecay t ht) (norm_nonneg _))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hexp2 : Real.exp (-ω * t) ^ 2 = Real.exp (-2 * ω * t) := by
        rw [sq, ← Real.exp_add]; ring_nf
      calc ‖NormedSpace.exp (t • A) x₁₀‖ ^ 2 ≤ K ^ 2 * Real.exp (-ω * t) ^ 2 * ‖x₁₀‖ ^ 2 := by
            nlinarith [hsq]
        _ = K ^ 2 * Real.exp (-2 * ω * t) * ‖x₁₀‖ ^ 2 := by rw [hexp2]
  have hinhom_pt : ∀ t ∈ Set.Icc 0 T,
      ‖∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) (g s)‖ ^ 2 ≤
        (K ^ 2 * ω⁻¹) * ∫ s in (0 : ℝ)..t, Real.exp (-ω * (t - s)) * ‖g s‖ ^ 2 := fun t ht =>
    duhamel_norm_sq_le_of_exp_decay A hK hω ht.1 hdecay
      (hg_mem.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl))
  have hg_sq_le_F :
      ∫ s in (0 : ℝ)..T, ‖g s‖ ^ 2 ≤ C_inv ^ 2 * (∫ s in (0 : ℝ)..T, ‖F s‖ ^ 2) := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
      ← integral_const_mul]
    refine setIntegral_mono hg_mem.norm.integrable_sq
      (hF.norm.integrable_sq.const_mul _) fun s => ?_
    have hinv : ‖g s‖ ≤ C_inv * ‖F s‖ := by
      rw [show g s = L_inv (F s) by simp only [g, L_inv]; rw [matApply_def]; rfl]
      exact L_inv.le_opNorm (F s)
    calc ‖g s‖ ^ 2 ≤ (C_inv * ‖F s‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hinv 2
      _ = C_inv ^ 2 * ‖F s‖ ^ 2 := by ring
  have hweighted_le_T : ∀ t ∈ Set.Icc 0 T,
      ∫ s in (0 : ℝ)..t, Real.exp (-ω * (t - s)) * ‖g s‖ ^ 2 ≤ ∫ s in (0 : ℝ)..T, ‖g s‖ ^ 2 := by
    intro t ht
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le hT]
    have hg_t := hg_mem.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl)
    have h1 : ∫ s in Set.Ioc 0 t, Real.exp (-ω * (t - s)) * ‖g s‖ ^ 2 ≤
        ∫ s in Set.Ioc 0 t, ‖g s‖ ^ 2 := by
      refine setIntegral_mono_ae_restrict ?_ hg_t.norm.integrable_sq ?_
      · refine hg_t.norm.integrable_sq.mono'
          (((Continuous.aestronglyMeasurable (by fun_prop)).mono_measure
            Measure.restrict_le_self).mul (hg_t.norm.aestronglyMeasurable.pow 2)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hexp_le : Real.exp (-ω * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hω.le) (sub_nonneg.mpr hs.2))
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
        exact mul_le_of_le_one_left (sq_nonneg _) hexp_le
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hexp_le : Real.exp (-ω * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hω.le) (sub_nonneg.mpr hs.2))
        exact mul_le_of_le_one_left (sq_nonneg _) hexp_le
    exact h1.trans (setIntegral_mono_set hg_mem.norm.integrable_sq
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall fun _ hs => Set.Ioc_subset_Ioc_right ht.2 hs))
  obtain ⟨hI_int_left, hfub_L2⟩ := integral_integral_exp_neg_mul_sq_le hω hT hg_mem
  have hx_split : ∀ t : ℝ, ‖x₁ t‖ ^ 2 ≤ 2 * ‖NormedSpace.exp (t • A) x₁₀‖ ^ 2 +
      2 * ‖∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) (g s)‖ ^ 2 := fun t => by
    change ‖NormedSpace.exp (t • A) x₁₀ +
        ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) (g s)‖ ^ 2 ≤ _
    exact norm_add_sq_le_two_mul (norm_nonneg _) (norm_nonneg _) (norm_add_le _ _) (norm_nonneg _)
  have hx_L2 : ∫ s in (0 : ℝ)..T, ‖x₁ s‖ ^ 2 ≤
      2 * K ^ 2 * (2 * ω)⁻¹ * red.lambdaMinE⁻¹ * energyNormSq red.E₁₁ x₁₀ +
      2 * K ^ 2 * C_inv ^ 2 * ω⁻¹ ^ 2 * (∫ s in (0 : ℝ)..T, ‖F s‖ ^ 2) := by
    have hx_iInt : IntervalIntegrable (fun s => ‖x₁ s‖ ^ 2) volume 0 T :=
      ((red.varConstSol_continuousOn hT x₁₀ hF).norm.pow 2).intervalIntegrable_of_Icc hT
    have h1_iInt : IntervalIntegrable (fun s => 2 * (K ^ 2 * Real.exp (-2 * ω * s) * ‖x₁₀‖ ^ 2))
        volume 0 T := Continuous.intervalIntegrable (by fun_prop) 0 T
    have h2_iInt : IntervalIntegrable (fun s => 2 * ((K ^ 2 * ω⁻¹) *
        ∫ u in (0 : ℝ)..s, Real.exp (-ω * (s - u)) * ‖g u‖ ^ 2)) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
        ((hI_int_left.const_mul (K ^ 2 * ω⁻¹)).const_mul 2)
    have hmono : ∫ s in (0 : ℝ)..T, ‖x₁ s‖ ^ 2 ≤ ∫ s in (0 : ℝ)..T,
        (2 * (K ^ 2 * Real.exp (-2 * ω * s) * ‖x₁₀‖ ^ 2) +
        2 * ((K ^ 2 * ω⁻¹) * ∫ u in (0 : ℝ)..s, Real.exp (-ω * (s - u)) * ‖g u‖ ^ 2)) := by
      rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
      refine setIntegral_mono_ae_restrict ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
        hx_iInt) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp (h1_iInt.add h2_iInt)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      linarith [hx_split s, hhom_pt s hs.1.le, hinhom_pt s ⟨hs.1.le, hs.2⟩]
    rw [intervalIntegral.integral_add h1_iInt h2_iInt] at hmono
    have hterm1 : ∫ s in (0 : ℝ)..T, 2 * (K ^ 2 * Real.exp (-2 * ω * s) * ‖x₁₀‖ ^ 2) ≤
        2 * K ^ 2 * (2 * ω)⁻¹ * red.lambdaMinE⁻¹ * energyNormSq red.E₁₁ x₁₀ := by
      have hrew : (fun s : ℝ => 2 * (K ^ 2 * Real.exp (-2 * ω * s) * ‖x₁₀‖ ^ 2)) =
          fun s => Real.exp (-(2 * ω) * (s - 0)) * (2 * K ^ 2 * ‖x₁₀‖ ^ 2) := by ext s; ring_nf
      rw [hrew, intervalIntegral.integral_mul_const]
      have hexp := integral_exp_neg_mul_sub_left_le (show 0 < 2 * ω by positivity) le_rfl
        (a := (0 : ℝ)) (b := T)
      calc (∫ s in (0 : ℝ)..T, Real.exp (-(2 * ω) * (s - 0))) * (2 * K ^ 2 * ‖x₁₀‖ ^ 2)
          ≤ (2 * ω)⁻¹ * (2 * K ^ 2 * ‖x₁₀‖ ^ 2) := mul_le_mul_of_nonneg_right hexp (by positivity)
        _ ≤ (2 * ω)⁻¹ * (2 * K ^ 2 * (red.lambdaMinE⁻¹ * energyNormSq red.E₁₁ x₁₀)) := by gcongr
        _ = 2 * K ^ 2 * (2 * ω)⁻¹ * red.lambdaMinE⁻¹ * energyNormSq red.E₁₁ x₁₀ := by ring
    have hterm2 : ∫ s in (0 : ℝ)..T, 2 * ((K ^ 2 * ω⁻¹) *
        ∫ u in (0 : ℝ)..s, Real.exp (-ω * (s - u)) * ‖g u‖ ^ 2) ≤
        2 * K ^ 2 * C_inv ^ 2 * ω⁻¹ ^ 2 * (∫ s in (0 : ℝ)..T, ‖F s‖ ^ 2) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      calc 2 * (K ^ 2 * ω⁻¹ * ∫ s in (0 : ℝ)..T, ∫ u in (0 : ℝ)..s,
              Real.exp (-ω * (s - u)) * ‖g u‖ ^ 2)
          ≤ 2 * (K ^ 2 * ω⁻¹ * (ω⁻¹ * ∫ s in (0 : ℝ)..T, ‖g s‖ ^ 2)) := by gcongr
        _ ≤ 2 * (K ^ 2 * ω⁻¹ * (ω⁻¹ * (C_inv ^ 2 * (∫ s in (0 : ℝ)..T, ‖F s‖ ^ 2)))) := by gcongr
        _ = 2 * K ^ 2 * C_inv ^ 2 * ω⁻¹ ^ 2 * (∫ s in (0 : ℝ)..T, ‖F s‖ ^ 2) := by ring
    linarith
  intro t ht
  have hpt_hom : 2 * ‖NormedSpace.exp (t • A) x₁₀‖ ^ 2 ≤
      2 * K ^ 2 * red.lambdaMinE⁻¹ * energyNormSq red.E₁₁ x₁₀ := by
    have hexp_le : Real.exp (-2 * ω * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    calc 2 * ‖NormedSpace.exp (t • A) x₁₀‖ ^ 2
        ≤ 2 * (K ^ 2 * Real.exp (-2 * ω * t) * ‖x₁₀‖ ^ 2) := by gcongr; exact hhom_pt t ht.1
      _ ≤ 2 * (K ^ 2 * 1 * ‖x₁₀‖ ^ 2) := by gcongr
      _ ≤ 2 * (K ^ 2 * 1 * (red.lambdaMinE⁻¹ * energyNormSq red.E₁₁ x₁₀)) := by gcongr
      _ = 2 * K ^ 2 * red.lambdaMinE⁻¹ * energyNormSq red.E₁₁ x₁₀ := by ring
  have hpt_inhom : 2 * ‖∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) (g s)‖ ^ 2 ≤
      2 * K ^ 2 * C_inv ^ 2 * ω⁻¹ * (∫ s in (0 : ℝ)..T, ‖F s‖ ^ 2) := by
    calc 2 * ‖∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) (g s)‖ ^ 2
        ≤ 2 * ((K ^ 2 * ω⁻¹) * ∫ s in (0 : ℝ)..t, Real.exp (-ω * (t - s)) * ‖g s‖ ^ 2) := by
          gcongr; exact hinhom_pt t ht
      _ ≤ 2 * ((K ^ 2 * ω⁻¹) * ∫ s in (0 : ℝ)..T, ‖g s‖ ^ 2) := by
          gcongr; exact hweighted_le_T t ht
      _ ≤ 2 * ((K ^ 2 * ω⁻¹) * (C_inv ^ 2 * (∫ s in (0 : ℝ)..T, ‖F s‖ ^ 2))) := by gcongr
      _ = 2 * K ^ 2 * C_inv ^ 2 * ω⁻¹ * (∫ s in (0 : ℝ)..T, ‖F s‖ ^ 2) := by ring
  let IF := ∫ s in (0 : ℝ)..T, ‖F s‖ ^ 2
  let IE := energyNormSq red.E₁₁ x₁₀
  have hF_nn : 0 ≤ IF := intervalIntegral.integral_nonneg hT fun _ _ => sq_nonneg _
  have hE_nn : 0 ≤ IE := energyNormSq_nonneg red.posDef_E₁₁.posSemidef x₁₀
  have hsum_F : C_inhom * IF =
      2 * K ^ 2 * C_inv ^ 2 * ω⁻¹ * IF + 2 * K ^ 2 * C_inv ^ 2 * ω⁻¹ ^ 2 * IF := by
    dsimp only [C_inhom]; ring
  have hsum_E : C_hom * IE =
      2 * K ^ 2 * red.lambdaMinE⁻¹ * IE + 2 * K ^ 2 * (2 * ω)⁻¹ * red.lambdaMinE⁻¹ * IE := by
    dsimp only [C_hom]; ring
  calc ‖x₁ t‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖x₁ s‖ ^ 2
      ≤ C_inhom * IF + C_hom * IE := by
        linarith [hx_split t, hx_L2, hpt_hom, hpt_inhom, hsum_F, hsum_E]
    _ ≤ c * IF + c * IE := by
        dsimp only [c]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right C_hom C_inhom) hF_nn)
          (mul_le_mul_of_nonneg_right (le_max_left C_hom C_inhom) hE_nn)
    _ = c * (IF + IE) := by ring

end

end Papers.arxiv_2605_14082
