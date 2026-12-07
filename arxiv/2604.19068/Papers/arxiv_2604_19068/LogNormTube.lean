module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingwei Zhang and Chee Yap,
   "Taylor Tube Method for Validated IVP", arXiv:2604.19068v1 (2026-04-21, pap3-arxiv.tex),
   https://arxiv.org/abs/2604.19068v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Analysis.ODE.LogarithmicNorm
public import Papers.arxiv_2604_19068.Setting

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Logarithmic Norms, Fundamental IVP Inequality, and Taylor Tube Step-Size Bound

Formalization of Section 2 and Appendix A (Lemma 2) of *Taylor Tube Method for Validated IVP*:

1. **Logarithmic norms and Jacobian bounds** (`matrixLpLogNorm`, `matrixLogNorm`, `fderivLogNorm`,
   `IsLogNormBound`): induced matrix $p$-logarithmic norms, Euclidean $2$-logarithmic norms, and
   upper logarithmic-norm bounds $\bar{\mu} \ge \mu(J_{\mathbf{f}}(B))$ on a region $B$.
2. **Fundamental IVP Inequality** (`norm_sub_le_mul_exp_of_isIVPSolution`,
   `norm_sub_le_r_mul_exp_of_mem_closedBall`, Lemma 1, Section 2):
   trajectory separation bound
   $\|\mathbf{x}_1(t) - \mathbf{x}_2(t)\|_2 \le \|\mathbf{x}_1(0) - \mathbf{x}_2(0)\|_2
   e^{\bar{\mu} t}$ for autonomous IVP solutions in a convex region $F$ with
   $\bar{\mu} \ge \mu_2(J_{\mathbf{f}}(F))$.
3. **Tubular regions, Taylor polynomials, sequences, and piecewise Taylor curves**
   (`tubeRegion`, `InTubeRegion`, `normalizedTaylorCoeff`, `taylorPoly`, `taylorSeq`,
   `taylorCurve`, Section 2).
4. **Taylor Tube step-size bound and error-tube theorem** (`hTaylor`, Section 2,
   `taylorErrorRec`, `taylorCurve_inTubeRegion`, Lemma 2): complete three-case
   ($\bar{\mu} > 0$, $\bar{\mu} = 0$, $\bar{\mu} < 0$) proof that the piecewise Taylor curve
   $T^p_{\mathbf{q}_0, \bar{h}}(t)$ remains inside $\mathrm{Tube}_\delta(\mathbf{x})$ for all
   $t \in [0, h]$ (including non-integer ratios $h / \bar{h}$).

## Main declarations

* `Papers.«arxiv-2604.19068».matrixLpLogNorm`, `Papers.«arxiv-2604.19068».matrixLogNorm`,
  `Papers.«arxiv-2604.19068».fderivLogNorm`, `Papers.«arxiv-2604.19068».IsLogNormBound`.
* `Papers.«arxiv-2604.19068».norm_sub_le_mul_exp_of_isIVPSolution`,
  `Papers.«arxiv-2604.19068».norm_sub_le_r_mul_exp_of_mem_closedBall`.
* `Papers.«arxiv-2604.19068».tubeRegion`, `Papers.«arxiv-2604.19068».InTubeRegion`,
  `Papers.«arxiv-2604.19068».normalizedTaylorCoeff`, `Papers.«arxiv-2604.19068».taylorPoly`,
  `Papers.«arxiv-2604.19068».taylorSeq`, `Papers.«arxiv-2604.19068».taylorCurve`.
* `Papers.«arxiv-2604.19068».hTaylor`, `Papers.«arxiv-2604.19068».taylorErrorRec`,
  `Papers.«arxiv-2604.19068».taylorCurve_inTubeRegion`.

## Source correspondence

* `inc/2-tools.tex` (`Section 2: Taylor Tube`):
  * Logarithmic $p$-norm $\mu_p(A)$ and $\bar{\mu}$-bound -> `matrixLpLogNorm`,
    `matrixLogNorm`, `fderivLogNorm`, `IsLogNormBound`
  * Lemma 1 (trajectory separation) -> `norm_sub_le_mul_exp_of_isIVPSolution`
  * $\mathrm{Tube}_\delta(\mathbf{x})$, Taylor polynomial and curve ->
    `tubeRegion`, `InTubeRegion`, `normalizedTaylorCoeff`, `taylorPoly`, `taylorSeq`,
    `taylorCurve`
  * Lemma 2 and step-size bound $h^{\mathrm{taylor}}$ -> `hTaylor`, `taylorCurve_inTubeRegion`
* `inc/6-appendix.tex` (`Appendix A: Proofs`,
  `Proof of Lemma 2`): `taylorErrorRec` and `taylorCurve_inTubeRegion`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2604_19068

noncomputable section

/-! ### 1. Logarithmic Norms and Jacobian Bounds -/

section LogNorm

/-- The induced matrix $p$-logarithmic norm $\mu_p(A)$ on `Matrix (Fin n) (Fin n) ℝ`. -/
@[expose]
def matrixLpLogNorm {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.lpLogNorm p A

/-- The Euclidean ($p = 2$) matrix logarithmic norm $\mu(A) = \mu_2(A)$. -/
@[expose] def matrixLogNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.lpLogNorm 2 A

/-- Defining formula for `matrixLpLogNorm`. -/
theorem matrixLpLogNorm_def {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixLpLogNorm p A = Matrix.lpLogNorm p A := rfl

/-- Defining formula for `matrixLogNorm`. -/
theorem matrixLogNorm_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixLogNorm A = Matrix.lpLogNorm 2 A := rfl

/-- The operator logarithmic norm of the Fréchet derivative `fderiv ℝ f x`. -/
@[expose] def fderivLogNorm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (x : E) : ℝ :=
  (fderiv ℝ f x).logNorm

/-- Defining formula for `fderivLogNorm`. -/
theorem fderivLogNorm_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (x : E) : fderivLogNorm f x = (fderiv ℝ f x).logNorm := rfl

/-- `μ` is a logarithmic-norm bound for `f` on `B` (`μ ≥ μ(J_f(B))`) if
`(fderiv ℝ f x).logNorm ≤ μ` for every `x ∈ B`. -/
@[expose] def IsLogNormBound {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (B : Set E) (μ : ℝ) : Prop :=
  ∀ x ∈ B, (fderiv ℝ f x).logNorm ≤ μ

/-- Definitional expansion of `IsLogNormBound`. -/
theorem isLogNormBound_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (B : Set E) (μ : ℝ) :
    IsLogNormBound f B μ ↔ ∀ x ∈ B, (fderiv ℝ f x).logNorm ≤ μ := Iff.rfl

@[simp, grind =]
theorem isLogNormBound_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (B : Set E) (μ : ℝ) :
    IsLogNormBound f B μ ↔ ∀ x ∈ B, (fderiv ℝ f x).logNorm ≤ μ := Iff.rfl

/-- Antitonicity of `IsLogNormBound` with respect to shrinking the region `B`. -/
theorem IsLogNormBound.mono {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {B₁ B₂ : Set E} {μ : ℝ} (hμ : IsLogNormBound f B₂ μ) (hB : B₁ ⊆ B₂) :
    IsLogNormBound f B₁ μ :=
  fun x hx ↦ hμ x (hB hx)

/-- Monotonicity of `IsLogNormBound` with respect to increasing the upper bound `μ`. -/
theorem IsLogNormBound.mono_bound {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {B : Set E} {μ₁ μ₂ : ℝ} (hμ : IsLogNormBound f B μ₁) (hle : μ₁ ≤ μ₂) :
    IsLogNormBound f B μ₂ :=
  fun x hx ↦ (hμ x hx).trans hle

/-- If `fderiv ℝ f x` is induced by a matrix `J : Matrix (Fin n) (Fin n) ℝ` via
`Matrix.toLpCLM 2 J`, then `fderivLogNorm f x = matrixLogNorm J`. -/
theorem fderivLogNorm_eq_matrixLogNorm {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : fderiv ℝ f x = Matrix.toLpCLM 2 J) :
    fderivLogNorm f x = matrixLogNorm J := by
  rw [fderivLogNorm_def, hJ, matrixLogNorm_def, Matrix.lpLogNorm_def]

end LogNorm

/-! ### 2. Fundamental IVP Inequality (Lemma 1) -/

section FundamentalInequality

private lemma fderiv_segment_integral_apply {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] {f : H → H} (hf : ContDiff ℝ 1 f) (y z : H) :
    (∫ u in (0 : ℝ)..1, fderiv ℝ f (y + u • (z - y))) (z - y) = f z - f y := by
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hf_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  let γ : ℝ → H := fun u ↦ y + u • (z - y)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_deriv : ∀ u : ℝ, HasDerivAt γ (z - y) u := fun u ↦ by
    dsimp [γ]
    simpa using ((hasDerivAt_id u).smul_const (z - y)).const_add y
  have hint_deriv : IntervalIntegrable (fun u : ℝ ↦ fderiv ℝ f (γ u) (z - y)) volume 0 1 :=
    ((hf_cont.comp hγ_cont).clm_apply continuous_const).intervalIntegrable 0 1
  have hftc : ∫ u in (0 : ℝ)..1, fderiv ℝ f (γ u) (z - y) = f (γ 1) - f (γ 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ (hf_diff (γ u)).hasFDerivAt.comp_hasDerivAt u (hγ_deriv u)) hint_deriv
  have hint_op : IntervalIntegrable (fun u : ℝ ↦ fderiv ℝ f (γ u)) volume 0 1 :=
    (hf_cont.comp hγ_cont).intervalIntegrable 0 1
  have happ : (∫ u in (0 : ℝ)..1, fderiv ℝ f (γ u)) (z - y) =
      ∫ u in (0 : ℝ)..1, fderiv ℝ f (γ u) (z - y) :=
    ((ContinuousLinearMap.apply ℝ H (z - y)).intervalIntegral_comp_comm hint_op).symm
  calc (∫ u in (0 : ℝ)..1, fderiv ℝ f (y + u • (z - y))) (z - y)
      = (∫ u in (0 : ℝ)..1, fderiv ℝ f (γ u)) (z - y) := rfl
    _ = ∫ u in (0 : ℝ)..1, fderiv ℝ f (γ u) (z - y) := happ
    _ = f (γ 1) - f (γ 0) := hftc
    _ = f z - f y := by simp [γ]

private lemma integral_fderiv_logNorm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    {f : H → H} {F : Set H} {μ : ℝ} (hf : ContDiff ℝ 1 f) (hFc : Convex ℝ F)
    (hμ : IsLogNormBound f F μ) {y z : H} (hy : y ∈ F) (hz : z ∈ F) :
    (∫ u in (0 : ℝ)..1, fderiv ℝ f (y + u • (z - y))).logNorm ≤ μ := by
  rw [ContinuousLinearMap.logNorm_eq_sSup_inner_sphere]
  obtain ⟨w, hw⟩ := exists_ne (0 : H)
  have hu₀ : (‖w‖⁻¹ • w) ∈ Metric.sphere (0 : H) 1 := by
    simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  refine csSup_le ⟨_, ‖w‖⁻¹ • w, hu₀, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  have hv1 : ‖v‖ = 1 := by simpa using hv
  have hf_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  let γ : ℝ → H := fun u ↦ y + u • (z - y)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hint_op : IntervalIntegrable (fun u : ℝ ↦ fderiv ℝ f (γ u)) volume 0 1 :=
    (hf_cont.comp hγ_cont).intervalIntegrable 0 1
  have hint_app : IntervalIntegrable (fun u : ℝ ↦ fderiv ℝ f (γ u) v) volume 0 1 :=
    ((hf_cont.comp hγ_cont).clm_apply continuous_const).intervalIntegrable 0 1
  have hint_inn : IntervalIntegrable (fun u : ℝ ↦ ⟪v, fderiv ℝ f (γ u) v⟫_ℝ) volume 0 1 :=
    (continuous_const.inner ((hf_cont.comp hγ_cont).clm_apply continuous_const)).intervalIntegrable
      0 1
  have hcomm1 : (∫ u in (0 : ℝ)..1, fderiv ℝ f (γ u)) v =
      ∫ u in (0 : ℝ)..1, fderiv ℝ f (γ u) v :=
    ((ContinuousLinearMap.apply ℝ H v).intervalIntegral_comp_comm hint_op).symm
  have hcomm2 : ⟪v, ∫ u in (0 : ℝ)..1, fderiv ℝ f (γ u) v⟫_ℝ =
      ∫ u in (0 : ℝ)..1, ⟪v, fderiv ℝ f (γ u) v⟫_ℝ :=
    ((innerSL ℝ v).intervalIntegral_comp_comm hint_app).symm
  have hmono : ∫ u in (0 : ℝ)..1, ⟪v, fderiv ℝ f (γ u) v⟫_ℝ ≤ ∫ _ in (0 : ℝ)..1, μ := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_inn intervalIntegrable_const ?_
    intro u hu
    have hγu : γ u ∈ F := by
      have heq : γ u = (1 - u) • y + u • z := by
        dsimp [γ]
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [heq]
      exact hFc hy hz (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
    calc ⟪v, fderiv ℝ f (γ u) v⟫_ℝ
        ≤ (fderiv ℝ f (γ u)).logNorm * ‖v‖ ^ 2 :=
          ContinuousLinearMap.inner_le_logNorm_mul_norm_sq _ v
      _ = (fderiv ℝ f (γ u)).logNorm := by simp [hv1]
      _ ≤ μ := hμ (γ u) hγu
  calc ⟪v, (∫ u in (0 : ℝ)..1, fderiv ℝ f (y + u • (z - y))) v⟫_ℝ
      = ⟪v, (∫ u in (0 : ℝ)..1, fderiv ℝ f (γ u)) v⟫_ℝ := rfl
    _ = ∫ u in (0 : ℝ)..1, ⟪v, fderiv ℝ f (γ u) v⟫_ℝ := by rw [hcomm1, hcomm2]
    _ ≤ ∫ _ in (0 : ℝ)..1, μ := hmono
    _ = μ := by simp

/-- **Fundamental IVP Inequality** (Lemma 1, Section 2):
if `x₁, x₂` are solutions of `x' = f(x)` on `[0, h]` whose trajectories remain in a convex set
`F` on which `μ` is a logarithmic-norm bound for `f` (`μ ≥ μ₂(J_f(F))`), and `f` is `C^1`, then
for all `t ∈ [0, h]`, `‖x₁ t - x₂ t‖ ≤ ‖x₁ 0 - x₂ 0‖ * Real.exp (μ * t)`. -/
theorem norm_sub_le_mul_exp_of_isIVPSolution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → H} {B₁ B₂ F : Set H} {h μ : ℝ} {x₁ x₂ : ℝ → H}
    (hf : ContDiff ℝ 1 f) (hFc : Convex ℝ F)
    (hx₁ : IsIVPSolution f B₁ h x₁) (hx₂ : IsIVPSolution f B₂ h x₂)
    (hx₁F : ∀ t ∈ Set.Icc 0 h, x₁ t ∈ F) (hx₂F : ∀ t ∈ Set.Icc 0 h, x₂ t ∈ F)
    (hμ : IsLogNormBound f F μ) {t : ℝ} (ht : t ∈ Set.Icc 0 h) :
    ‖x₁ t - x₂ t‖ ≤ ‖x₁ 0 - x₂ 0‖ * Real.exp (μ * t) := by
  by_cases hsub : Subsingleton H
  · have h0 : x₁ t - x₂ t = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    exact mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  rw [not_subsingleton_iff_nontrivial] at hsub
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp
  let z : ℝ → H := fun s ↦ x₁ s - x₂ s
  let A : ℝ → H →L[ℝ] H := fun s ↦ ∫ u in (0 : ℝ)..1, fderiv ℝ f (x₂ s + u • (x₁ s - x₂ s))
  have hf_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hz_cont : ContinuousOn z (Set.Icc 0 t) :=
    (hx₁.continuousOn.sub hx₂.continuousOn).mono (Icc_subset_Icc_right ht.2)
  have hfz_cont : ContinuousOn (fun s ↦ f (x₁ s) - f (x₂ s)) (Set.Icc 0 t) :=
    ((hf.continuous.comp_continuousOn (hx₁.continuousOn.mono (Icc_subset_Icc_right ht.2))).sub
      (hf.continuous.comp_continuousOn (hx₂.continuousOn.mono (Icc_subset_Icc_right ht.2))))
  have hfz_int : IntervalIntegrable (fun s ↦ f (x₁ s) - f (x₂ s)) volume 0 t :=
    hfz_cont.intervalIntegrable_of_Icc ht.1
  have hz_ac : AbsolutelyContinuousOnInterval z 0 t := by
    refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (by rwa [uIcc_of_le ht.1]) countable_empty ?_ hfz_int
    intro s hs
    have hs_oo : s ∈ Set.Ioo 0 t := by
      simpa [min_eq_left ht.1, max_eq_right ht.1] using hs.1
    have hsI : s ∈ Set.Ioo 0 h := ⟨hs_oo.1, hs_oo.2.trans_le ht.2⟩
    exact (hx₁.hasDerivAt_of_mem_Ioo hsI).sub (hx₂.hasDerivAt_of_mem_Ioo hsI)
  have hz_deriv : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t), HasDerivAt z (A s (z s)) s := by
    have hdiff : ∀ s ∈ Set.Icc 0 t \ {0, t}, HasDerivAt z (A s (z s)) s := fun s hs ↦ by
      have hs0 : 0 < s := lt_of_le_of_ne hs.1.1 (Ne.symm fun h0 ↦ hs.2 (Or.inl h0))
      have hst : s < t := lt_of_le_of_ne hs.1.2 (fun hst ↦ hs.2 (Or.inr hst))
      have hsI : s ∈ Set.Ioo 0 h := ⟨hs0, hst.trans_le ht.2⟩
      have hd := (hx₁.hasDerivAt_of_mem_Ioo hsI).sub (hx₂.hasDerivAt_of_mem_Ioo hsI)
      have hAz : A s (z s) = f (x₁ s) - f (x₂ s) :=
        fderiv_segment_integral_apply hf (x₂ s) (x₁ s)
      rwa [hAz]
    have hnull : volume ({(0 : ℝ), t} : Set ℝ) = 0 :=
      (Set.toFinite {(0 : ℝ), t}).measure_zero volume
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs_not hsI
    exact hdiff s ⟨hsI, hs_not⟩
  have hA_cont : ContinuousOn A (Set.Icc 0 t) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hx2_r : Continuous ((Set.Icc 0 t).domRestrict x₂) :=
      continuousOn_iff_continuous_domRestrict.mp
        (hx₂.continuousOn.mono (Icc_subset_Icc_right ht.2))
    have hx1_r : Continuous ((Set.Icc 0 t).domRestrict x₁) :=
      continuousOn_iff_continuous_domRestrict.mp
        (hx₁.continuousOn.mono (Icc_subset_Icc_right ht.2))
    have hcont2 : Continuous
        (fun p : ↥(Set.Icc 0 t) × ℝ ↦
          fderiv ℝ f ((Set.Icc 0 t).domRestrict x₂ p.1 +
            p.2 • ((Set.Icc 0 t).domRestrict x₁ p.1 - (Set.Icc 0 t).domRestrict x₂ p.1))) :=
      hf_cont.comp ((hx2_r.comp continuous_fst).add
        (continuous_snd.smul ((hx1_r.comp continuous_fst).sub (hx2_r.comp continuous_fst))))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont2 0 1
  have hA_meas : AEStronglyMeasurable A (volume.restrict (Set.Icc 0 t)) :=
    hA_cont.aestronglyMeasurable measurableSet_Icc
  have hA_norm : IntegrableOn (fun s ↦ ‖A s‖) (Set.Icc 0 t) :=
    hA_cont.norm.integrableOn_Icc
  have hcl := ODE.norm_le_mul_exp_integral_logNorm ht.1 hA_meas hA_norm hz_ac hz_deriv
    t ⟨ht.1, le_rfl⟩
  have hint_le : ∫ s in (0 : ℝ)..t, (A s).logNorm ≤ μ * t := by
    have hint_log : IntervalIntegrable (fun s ↦ (A s).logNorm) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (ODE.integrableOn_logNorm hA_meas hA_norm)
    have hle_pt : ∀ s ∈ Set.Icc 0 t, (A s).logNorm ≤ μ := fun s hs ↦
      integral_fderiv_logNorm_le hf hFc hμ
        (hx₂F s ⟨hs.1, hs.2.trans ht.2⟩) (hx₁F s ⟨hs.1, hs.2.trans ht.2⟩)
    calc ∫ s in (0 : ℝ)..t, (A s).logNorm
        ≤ ∫ _ in (0 : ℝ)..t, μ :=
          intervalIntegral.integral_mono_on ht.1 hint_log intervalIntegrable_const hle_pt
      _ = μ * t := by simp [mul_comm]
  exact hcl.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_le) (norm_nonneg _))

/-- Specialization of `norm_sub_le_mul_exp_of_isIVPSolution` when `x₁ 0 ∈ Metric.closedBall q₀ r₀`
and `x₂ 0 = q₀`. -/
theorem norm_sub_le_r_mul_exp_of_mem_closedBall {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → H} {q₀ : H} {F : Set H} {r₀ h μ : ℝ} {x₁ x₂ : ℝ → H}
    (hf : ContDiff ℝ 1 f) (hFc : Convex ℝ F)
    (hx₁ : IsIVPSolution f (Metric.closedBall q₀ r₀) h x₁) (hx₂ : IsIVPSolution f {q₀} h x₂)
    (hx₁F : ∀ t ∈ Set.Icc 0 h, x₁ t ∈ F) (hx₂F : ∀ t ∈ Set.Icc 0 h, x₂ t ∈ F)
    (hμ : IsLogNormBound f F μ) {t : ℝ} (ht : t ∈ Set.Icc 0 h) :
    ‖x₁ t - x₂ t‖ ≤ r₀ * Real.exp (μ * t) := by
  have h0 : ‖x₁ 0 - x₂ 0‖ ≤ r₀ := by
    have hx₂0 : x₂ 0 = q₀ := hx₂.1
    rw [hx₂0, ← dist_eq_norm]
    exact Metric.mem_closedBall.mp hx₁.1
  exact (norm_sub_le_mul_exp_of_isIVPSolution hf hFc hx₁ hx₂ hx₁F hx₂F hμ ht).trans
    (mul_le_mul_of_nonneg_right h0 (Real.exp_nonneg _))

/-- Counterexample showing that `Convex ℝ F` cannot be omitted from
`norm_sub_le_mul_exp_of_isIVPSolution` (Lemma 1, `inc/2-tools.tex:63-69`): on the non-convex set
`F = {x : ℝ | 1 ≤ |x|}`, the smooth `C^1` field `f(x) = -1` (`x ≤ -1`), `1` (`1 ≤ x`),
`(3/2) x - (1/2) x^3` (`|x| ≤ 1`) has `f' = 0` on `F` (`μ = 0`), while solutions `x₁(t) = 1 + t`
and `x₂(t) = -1 - t` remain in `F` on `[0, 1]` and satisfy
`‖x₁ 1 - x₂ 1‖ = 4 > 2 = ‖x₁ 0 - x₂ 0‖ * exp (0 * 1)`. -/
theorem norm_sub_le_mul_exp_not_of_nonconvex :
    ∃ (f : ℝ → ℝ) (F : Set ℝ) (x₁ x₂ : ℝ → ℝ),
      ContDiff ℝ 1 f ∧
      IsIVPSolution f {1} 1 x₁ ∧
      IsIVPSolution f {-1} 1 x₂ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, x₁ t ∈ F) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, x₂ t ∈ F) ∧
      IsLogNormBound f F 0 ∧
      ¬ (‖x₁ 1 - x₂ 1‖ ≤ ‖x₁ 0 - x₂ 0‖ * Real.exp (0 * 1)) := by
  let f' : ℝ → ℝ := fun x ↦ (3 / 2 : ℝ) * max 0 (1 - x ^ 2)
  let f : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, f' t
  let F : Set ℝ := {x : ℝ | 1 ≤ |x|}
  let x₁ : ℝ → ℝ := fun t ↦ 1 + t
  let x₂ : ℝ → ℝ := fun t ↦ -1 - t
  have hf'_cont : Continuous f' :=
    continuous_const.mul (continuous_const.max (continuous_const.sub (continuous_pow 2)))
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right
      (hf'_cont.intervalIntegrable 0 x)
      (hf'_cont.stronglyMeasurableAtFilter _ _)
      hf'_cont.continuousAt
  have hf_c1 : ContDiff ℝ 1 f := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ (hf_deriv x).differentiableAt, ?_⟩
    have hfd : fderiv ℝ f = fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' x) := by
      ext x
      simp [(hf_deriv x).hasFDerivAt.fderiv]
    rw [hfd]
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.comp hf'_cont
  have hf_ge_one : ∀ x : ℝ, 1 ≤ x → f x = 1 := fun x hx ↦ by
    have hsplit : ∫ t in (0 : ℝ)..x, f' t =
        (∫ t in (0 : ℝ)..1, f' t) + (∫ t in (1 : ℝ)..x, f' t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf'_cont.intervalIntegrable 0 1) (hf'_cont.intervalIntegrable 1 x)).symm
    have h01 : ∫ t in (0 : ℝ)..1, f' t = 1 := by
      have hcongr : ∫ t in (0 : ℝ)..1, f' t =
          ∫ t in (0 : ℝ)..1, ((3 / 2 : ℝ) * (1 - t ^ 2)) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at ht
        have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        simp [f', max_eq_right (sub_nonneg.mpr ht2)]
      rw [hcongr]
      let P : ℝ → ℝ := fun t ↦ (3 / 2 : ℝ) * t - (1 / 2 : ℝ) * t ^ 3
      have hP : ∀ t : ℝ, HasDerivAt P ((3 / 2 : ℝ) * (1 - t ^ 2)) t := fun t ↦ by
        have hd : HasDerivAt (fun y : ℝ ↦ (3 / 2 : ℝ) * y - (1 / 2 : ℝ) * y ^ 3)
            ((3 / 2 : ℝ) * 1 - (1 / 2 : ℝ) * ((3 : ℕ) * t ^ (3 - 1))) t :=
          ((hasDerivAt_id t).const_mul (3 / 2 : ℝ)).sub
            ((hasDerivAt_pow 3 t).const_mul (1 / 2 : ℝ))
        convert hd using 1
        ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
        (fun t _ ↦ hP t)
        ((continuous_const.mul (continuous_const.sub (continuous_pow 2))).intervalIntegrable 0 1)
      rw [hftc]
      norm_num [P]
    have h1x : ∫ t in (1 : ℝ)..x, f' t = 0 := by
      have hcongr : ∫ t in (1 : ℝ)..x, f' t = ∫ _ in (1 : ℝ)..x, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hx] at ht
        have ht2 : 1 ≤ t ^ 2 := by nlinarith [ht.1]
        simp [f', max_eq_left (sub_nonpos.mpr ht2)]
      rw [hcongr, intervalIntegral.integral_zero]
    dsimp [f]
    linarith
  have hf_le_neg_one : ∀ x : ℝ, x ≤ -1 → f x = -1 := fun x hx ↦ by
    have hsplit : ∫ t in (0 : ℝ)..x, f' t =
        (∫ t in (0 : ℝ)..(-1), f' t) + (∫ t in (-1 : ℝ)..x, f' t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf'_cont.intervalIntegrable 0 (-1)) (hf'_cont.intervalIntegrable (-1) x)).symm
    have h0n1 : ∫ t in (0 : ℝ)..(-1), f' t = -1 := by
      rw [intervalIntegral.integral_symm]
      have hcongr : ∫ t in (-1 : ℝ)..0, f' t =
          ∫ t in (-1 : ℝ)..0, ((3 / 2 : ℝ) * (1 - t ^ 2)) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le (by norm_num)] at ht
        have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        simp [f', max_eq_right (sub_nonneg.mpr ht2)]
      rw [hcongr]
      let P : ℝ → ℝ := fun t ↦ (3 / 2 : ℝ) * t - (1 / 2 : ℝ) * t ^ 3
      have hP : ∀ t : ℝ, HasDerivAt P ((3 / 2 : ℝ) * (1 - t ^ 2)) t := fun t ↦ by
        have hd : HasDerivAt (fun y : ℝ ↦ (3 / 2 : ℝ) * y - (1 / 2 : ℝ) * y ^ 3)
            ((3 / 2 : ℝ) * 1 - (1 / 2 : ℝ) * ((3 : ℕ) * t ^ (3 - 1))) t :=
          ((hasDerivAt_id t).const_mul (3 / 2 : ℝ)).sub
            ((hasDerivAt_pow 3 t).const_mul (1 / 2 : ℝ))
        convert hd using 1
        ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1) (b := 0)
        (fun t _ ↦ hP t)
        ((continuous_const.mul (continuous_const.sub (continuous_pow 2))).intervalIntegrable
          (-1) 0)
      rw [hftc]
      norm_num [P]
    have hn1x : ∫ t in (-1 : ℝ)..x, f' t = 0 := by
      have hcongr : ∫ t in (-1 : ℝ)..x, f' t = ∫ _ in (-1 : ℝ)..x, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_ge hx] at ht
        have ht2 : 1 ≤ t ^ 2 := by nlinarith [ht.2]
        simp [f', max_eq_left (sub_nonpos.mpr ht2)]
      rw [hcongr, intervalIntegral.integral_zero]
    dsimp [f]
    linarith
  refine ⟨f, F, x₁, x₂, hf_c1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by simp [x₁], fun t ht ↦ ?_⟩
    have hx1 : 1 ≤ x₁ t := by dsimp [x₁]; linarith [ht.1]
    rw [hf_ge_one (x₁ t) hx1]
    have hd : HasDerivAt x₁ 1 t := by
      simpa using (hasDerivAt_id t).const_add 1
    exact hd.hasDerivWithinAt
  · refine ⟨by simp [x₂], fun t ht ↦ ?_⟩
    have hx2 : x₂ t ≤ -1 := by dsimp [x₂]; linarith [ht.1]
    rw [hf_le_neg_one (x₂ t) hx2]
    have hd : HasDerivAt x₂ (-1) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (-1 : ℝ) - s) (0 - 1) t :=
        (hasDerivAt_const t (-1 : ℝ)).sub (hasDerivAt_id t)
      convert h1 using 1
      norm_num
    exact hd.hasDerivWithinAt
  · intro t ht
    change 1 ≤ |1 + t|
    rw [abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.1]
  · intro t ht
    change 1 ≤ |-1 - t|
    rw [abs_of_nonpos (by linarith [ht.1])]
    linarith [ht.1]
  · intro x hx
    have hx2 : 1 ≤ x ^ 2 := by
      have : 1 ≤ |x| := hx
      nlinarith [sq_abs x]
    have hf'0 : f' x = 0 := by simp [f', max_eq_left (sub_nonpos.mpr hx2)]
    have hfd0 : fderiv ℝ f x = 0 := by
      ext
      simp [(hf_deriv x).hasFDerivAt.fderiv, hf'0]
    rw [hfd0, ContinuousLinearMap.logNorm_zero]
  · norm_num [x₁, x₂]

end FundamentalInequality

/-! ### 3. Tubular Regions, Taylor Polynomials, and Piecewise Taylor Curves -/

section TubeRegion

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The `δ`-tube around a trajectory `x` on `[0, h]`:
`{(t, p) | 0 ≤ t ≤ h ∧ ‖p - x t‖ ≤ δ}`. -/
@[expose] def tubeRegion (x : ℝ → E) (h δ : ℝ) : Set (ℝ × E) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ h ∧ ‖p.2 - x p.1‖ ≤ δ}

/-- Defining formula for `tubeRegion`. -/
theorem tubeRegion_def (x : ℝ → E) (h δ : ℝ) :
    tubeRegion x h δ = {p | 0 ≤ p.1 ∧ p.1 ≤ h ∧ ‖p.2 - x p.1‖ ≤ δ} := rfl

@[simp, grind =]
theorem mem_tubeRegion_iff (x : ℝ → E) (h δ : ℝ) (p : ℝ × E) :
    p ∈ tubeRegion x h δ ↔ 0 ≤ p.1 ∧ p.1 ≤ h ∧ ‖p.2 - x p.1‖ ≤ δ := Iff.rfl

/-- A curve `C : ℝ → E` lies in the `δ`-tube of `x` on `[0, h]` if `(t, C t) ∈ tubeRegion x h δ`
for all `t ∈ [0, h]`. -/
@[expose] def InTubeRegion (x : ℝ → E) (h δ : ℝ) (C : ℝ → E) : Prop :=
  ∀ t ∈ Set.Icc 0 h, (t, C t) ∈ tubeRegion x h δ

/-- Defining formula for `InTubeRegion`. -/
theorem inTubeRegion_def (x : ℝ → E) (h δ : ℝ) (C : ℝ → E) :
    InTubeRegion x h δ C ↔ ∀ t ∈ Set.Icc 0 h, (t, C t) ∈ tubeRegion x h δ := Iff.rfl

@[simp, grind =]
theorem inTubeRegion_iff (x : ℝ → E) (h δ : ℝ) (C : ℝ → E) :
    InTubeRegion x h δ C ↔ ∀ t ∈ Set.Icc 0 h, ‖C t - x t‖ ≤ δ :=
  ⟨fun hC t ht ↦ (hC t ht).2.2, fun hC t ht ↦ ⟨ht.1, ht.2, hC t ht⟩⟩

end TubeRegion

section TaylorCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalized `i`-th Taylor differential coefficient `f^{[i]}(x) = (1 / i!) J_i(f)(x)`. -/
@[expose] def normalizedTaylorCoeff (f : E → E) (i : ℕ) (x : E) : E :=
  ((i.factorial : ℝ))⁻¹ • ODE.autonomousJet f i x

/-- Defining formula for `normalizedTaylorCoeff`. -/
theorem normalizedTaylorCoeff_def (f : E → E) (i : ℕ) (x : E) :
    normalizedTaylorCoeff f i x = ((i.factorial : ℝ))⁻¹ • ODE.autonomousJet f i x := rfl

@[simp, grind =]
theorem normalizedTaylorCoeff_zero (f : E → E) (x : E) :
    normalizedTaylorCoeff f 0 x = x := by
  simp [normalizedTaylorCoeff_def]

@[simp, grind =]
theorem normalizedTaylorCoeff_one (f : E → E) (x : E) :
    normalizedTaylorCoeff f 1 x = f x := by
  simp [normalizedTaylorCoeff_def]

/-- Recursive differential formula `f^{[i+1]}(x) = (1 / (i + 1)) D(f^{[i]})(x)(f(x))` matching
Section 2. -/
theorem normalizedTaylorCoeff_succ {f : E → E} {i : ℕ}
    (hf : ContDiff ℝ (i : ℕ∞ω) f) (x : E) :
    normalizedTaylorCoeff f (i + 1) x =
      ((i + 1 : ℝ))⁻¹ • fderiv ℝ (normalizedTaylorCoeff f i) x (f x) := by
  have hdiff : DifferentiableAt ℝ (ODE.autonomousJet f i) x :=
    (ODE.differentiable_autonomousJet hf) x
  have hfun : normalizedTaylorCoeff f i =
      fun y ↦ ((i.factorial : ℝ))⁻¹ • ODE.autonomousJet f i y := rfl
  have hfd : fderiv ℝ (normalizedTaylorCoeff f i) x =
      ((i.factorial : ℝ))⁻¹ • fderiv ℝ (ODE.autonomousJet f i) x := by
    rw [hfun]
    exact (hdiff.hasFDerivAt.const_smul ((i.factorial : ℝ))⁻¹).fderiv
  rw [normalizedTaylorCoeff_def, ODE.autonomousJet_succ, hfd,
    smul_apply, smul_smul, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, mul_inv]

/-- Relation between `‖normalizedTaylorCoeff f i x‖` and `‖ODE.autonomousJet f i x‖`. -/
theorem norm_normalizedTaylorCoeff_eq (f : E → E) (i : ℕ) (x : E) :
    ‖normalizedTaylorCoeff f i x‖ = ‖ODE.autonomousJet f i x‖ / (i.factorial : ℝ) := by
  rw [normalizedTaylorCoeff_def, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_eq_div]

/-- Taylor polynomial `T^p_q(t) = ∑_{i=0}^p t^i f^{[i]}(q)` of degree `p` at `q`. -/
@[expose] def taylorPoly (f : E → E) (p : ℕ) (q : E) (t : ℝ) : E :=
  ODE.autonomousTaylorStep f p q t

/-- Defining formula for `taylorPoly`. -/
theorem taylorPoly_def (f : E → E) (p : ℕ) (q : E) (t : ℝ) :
    taylorPoly f p q t = ODE.autonomousTaylorStep f p q t := rfl

/-- Expansion of `taylorPoly` in terms of `normalizedTaylorCoeff` (Section 2). -/
theorem taylorPoly_eq_sum_normalizedTaylorCoeff (f : E → E) (p : ℕ) (q : E) (t : ℝ) :
    taylorPoly f p q t = ∑ i ∈ Finset.range (p + 1), t ^ i • normalizedTaylorCoeff f i q := by
  rw [taylorPoly_def, ODE.autonomousTaylorStep_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [normalizedTaylorCoeff_def, smul_smul, div_eq_mul_inv]

/-- The Taylor sequence `q_0, q_1, q_2, ...` with step size `hbar`, defined by `q_0 = q₀` and
`q_{i+1} = T^p_{q_i}(hbar)`. -/
@[expose] def taylorSeq (f : E → E) (p : ℕ) (q₀ : E) (hbar : ℝ) : ℕ → E
  | 0 => q₀
  | i + 1 => taylorPoly f p (taylorSeq f p q₀ hbar i) hbar

@[simp, grind =]
theorem taylorSeq_zero (f : E → E) (p : ℕ) (q₀ : E) (hbar : ℝ) :
    taylorSeq f p q₀ hbar 0 = q₀ := rfl

@[simp, grind =]
theorem taylorSeq_succ (f : E → E) (p : ℕ) (q₀ : E) (hbar : ℝ) (i : ℕ) :
    taylorSeq f p q₀ hbar (i + 1) = taylorPoly f p (taylorSeq f p q₀ hbar i) hbar := rfl

/-- Piecewise continuous Taylor curve `T^p_{q₀, hbar}(t) = T^p_{q_i}(t - i * hbar)` where
`i = ⌊t / hbar⌋` (Section 2). -/
@[expose] def taylorCurve (f : E → E) (p : ℕ) (q₀ : E) (hbar t : ℝ) : E :=
  let i := Nat.floor (t / hbar)
  taylorPoly f p (taylorSeq f p q₀ hbar i) (t - (i : ℝ) * hbar)

/-- Defining formula for `taylorCurve`. -/
theorem taylorCurve_def (f : E → E) (p : ℕ) (q₀ : E) (hbar t : ℝ) :
    taylorCurve f p q₀ hbar t =
      let i := Nat.floor (t / hbar)
      taylorPoly f p (taylorSeq f p q₀ hbar i) (t - (i : ℝ) * hbar) := rfl

/-- Evaluation of `taylorCurve` on the `i`-th step interval `[i * hbar, (i + 1) * hbar)`. -/
theorem taylorCurve_of_mem_Ico {f : E → E} {p : ℕ} {q₀ : E} {hbar t : ℝ} {i : ℕ}
    (hhbar : 0 < hbar) (ht : t ∈ Set.Ico ((i : ℝ) * hbar) (((i + 1 : ℕ) : ℝ) * hbar)) :
    taylorCurve f p q₀ hbar t = taylorPoly f p (taylorSeq f p q₀ hbar i) (t - (i : ℝ) * hbar) := by
  have hfloor : Nat.floor (t / hbar) = i := by
    rw [Nat.floor_eq_iff (div_nonneg (le_trans (by positivity) ht.1) hhbar.le)]
    refine ⟨(le_div_iff₀ hhbar).mpr ht.1, (div_lt_iff₀ hhbar).mpr ?_⟩
    simpa [Nat.cast_add, Nat.cast_one] using ht.2
  simp [taylorCurve_def, hfloor]

/-- Evaluation of `taylorCurve` at the grid nodes `t = i * hbar`. -/
theorem taylorCurve_nat_mul {f : E → E} {p : ℕ} {q₀ : E} {hbar : ℝ}
    (hhbar : 0 < hbar) (i : ℕ) :
    taylorCurve f p q₀ hbar ((i : ℝ) * hbar) = taylorSeq f p q₀ hbar i := by
  have ht : (i : ℝ) * hbar ∈ Set.Ico ((i : ℝ) * hbar) (((i + 1 : ℕ) : ℝ) * hbar) := by
    refine ⟨le_rfl, ?_⟩
    push_cast
    nlinarith
  rw [taylorCurve_of_mem_Ico hhbar ht, sub_self, taylorPoly_def, ODE.autonomousTaylorStep_zero_dt]

end TaylorCurve

/-! ### 4. Taylor Tube Step-Size Bound and Error-Tube Theorem (Lemma 2) -/

section TaylorStepBound

/-- Taylor Tube step-size bound `h^{taylor}_p(h, M, μ, δ)` from Lemma 2 (Section 2). -/
@[expose] def hTaylor (p : ℕ) (h M μ δ : ℝ) : ℝ :=
  if 0 < μ then
    (μ * δ / (M * (Real.exp (μ * h) - 1))) ^ ((p : ℝ)⁻¹)
  else if μ = 0 then
    (δ / (M * h)) ^ ((p : ℝ)⁻¹)
  else
    min ((μ * δ / (2 * M * (Real.exp (μ * h) - 1))) ^ ((p : ℝ)⁻¹)) (-1 / μ)

/-- Defining formula for `hTaylor`. -/
theorem hTaylor_def (p : ℕ) (h M μ δ : ℝ) :
    hTaylor p h M μ δ =
      if 0 < μ then
        (μ * δ / (M * (Real.exp (μ * h) - 1))) ^ ((p : ℝ)⁻¹)
      else if μ = 0 then
        (δ / (M * h)) ^ ((p : ℝ)⁻¹)
      else
        min ((μ * δ / (2 * M * (Real.exp (μ * h) - 1))) ^ ((p : ℝ)⁻¹)) (-1 / μ) := rfl

/-- Evaluation of `hTaylor` when `0 < μ`. -/
theorem hTaylor_of_pos {p : ℕ} {h M μ δ : ℝ} (hμ : 0 < μ) :
    hTaylor p h M μ δ = (μ * δ / (M * (Real.exp (μ * h) - 1))) ^ ((p : ℝ)⁻¹) := by
  simp [hTaylor_def, hμ]

/-- Evaluation of `hTaylor` when `μ = 0`. -/
theorem hTaylor_of_zero (p : ℕ) (h M δ : ℝ) :
    hTaylor p h M 0 δ = (δ / (M * h)) ^ ((p : ℝ)⁻¹) := by
  simp [hTaylor_def]

/-- Evaluation of `hTaylor` when `μ < 0`. -/
theorem hTaylor_of_neg {p : ℕ} {h M μ δ : ℝ} (hμ : μ < 0) :
    hTaylor p h M μ δ =
      min ((μ * δ / (2 * M * (Real.exp (μ * h) - 1))) ^ ((p : ℝ)⁻¹)) (-1 / μ) := by
  simp [hTaylor_def, not_lt.mpr hμ.le, hμ.ne]

/-- Error recurrence `G_0 = 0`, `G_{i+1} = M * hbar^(p+1) + G_i * exp(μ * hbar)` from Appendix A
(Proof of Lemma 2). -/
@[expose] def taylorErrorRec (M hbar μ : ℝ) (p : ℕ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => M * hbar ^ (p + 1) + taylorErrorRec M hbar μ p i * Real.exp (μ * hbar)

@[simp, grind =]
theorem taylorErrorRec_zero (M hbar μ : ℝ) (p : ℕ) :
    taylorErrorRec M hbar μ p 0 = 0 := rfl

@[simp, grind =]
theorem taylorErrorRec_succ (M hbar μ : ℝ) (p i : ℕ) :
    taylorErrorRec M hbar μ p (i + 1) =
      M * hbar ^ (p + 1) + taylorErrorRec M hbar μ p i * Real.exp (μ * hbar) := rfl

/-- Nonnegativity of `taylorErrorRec` when `0 ≤ M` and `0 ≤ hbar`. -/
theorem taylorErrorRec_nonneg {M hbar μ : ℝ} (hM : 0 ≤ M) (hhbar : 0 ≤ hbar) (p i : ℕ) :
    0 ≤ taylorErrorRec M hbar μ p i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [taylorErrorRec_succ]
    positivity

/-- Closed-form expression for `taylorErrorRec` when `μ = 0`. -/
theorem taylorErrorRec_eq_of_eq_zero (M hbar : ℝ) (p i : ℕ) :
    taylorErrorRec M hbar 0 p i = (i : ℝ) * M * hbar ^ (p + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [taylorErrorRec_succ, ih, zero_mul, Real.exp_zero, mul_one]
    push_cast
    ring

/-- Counterexample showing that Appendix A (`inc/6-appendix.tex:78-83`) omits the factor `i` in the
`μ = 0` branch `G_i = M * hbar ^ (p + 1)`: for `M = 1`, `hbar = 1`, `p = 1`, and `i = 2`,
`taylorErrorRec 1 1 0 1 2 = 2 ≠ 1 * 1 ^ (1 + 1)`. -/
theorem taylorErrorRec_eq_of_eq_zero_counterexample :
    taylorErrorRec 1 1 0 1 2 ≠ (1 : ℝ) * 1 ^ (1 + 1 : ℕ) := by
  rw [taylorErrorRec_eq_of_eq_zero]
  norm_num

/-- Closed-form geometric-series expression for `taylorErrorRec` when `μ ≠ 0` and `hbar ≠ 0`
(Appendix A, Proof of Lemma 2). -/
theorem taylorErrorRec_eq_of_ne_zero {M hbar μ : ℝ} (hμ : μ ≠ 0) (hhbar : hbar ≠ 0) (p i : ℕ) :
    taylorErrorRec M hbar μ p i =
      M * hbar ^ (p + 1) * ((Real.exp ((i : ℝ) * μ * hbar) - 1) / (Real.exp (μ * hbar) - 1)) := by
  have hmh_ne : μ * hbar ≠ 0 := mul_ne_zero hμ hhbar
  have hden_ne : Real.exp (μ * hbar) - 1 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hmh_ne (Real.exp_injective (h.trans Real.exp_zero.symm))
  induction i with
  | zero => simp
  | succ i ih =>
    rw [taylorErrorRec_succ, ih]
    have hexp : Real.exp (((i + 1 : ℕ) : ℝ) * μ * hbar) =
        Real.exp ((i : ℝ) * μ * hbar) * Real.exp (μ * hbar) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    field_simp [hden_ne]
    ring

/-- Monotonicity of `taylorErrorRec` in the step index `i` (including when `μ < 0`). -/
theorem taylorErrorRec_mono {M hbar μ : ℝ} (hM : 0 ≤ M) (hhbar : 0 ≤ hbar) (p : ℕ) :
    Monotone (taylorErrorRec M hbar μ p) := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  induction i with
  | zero =>
    rw [taylorErrorRec_zero, taylorErrorRec_succ, taylorErrorRec_zero, zero_mul, add_zero]
    positivity
  | succ i ih =>
    rw [taylorErrorRec_succ (i := i + 1), taylorErrorRec_succ (i := i)]
    exact add_le_add_right (mul_le_mul_of_nonneg_right ih (Real.exp_nonneg _)) _

private lemma pos_of_le_hTaylor {p : ℕ} {h M μ δ hbar : ℝ}
    (hp : 1 ≤ p) (hhbar : 0 < hbar) (hM : 0 ≤ M)
    (hle : hbar ≤ hTaylor p h M μ δ) : 0 < M := by
  rcases hM.eq_or_lt with rfl | hpos
  · exfalso
    have hp_inv : (p : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    have hzero : hTaylor p h 0 μ δ = 0 := by
      unfold hTaylor
      split_ifs with h1 h2
      · simp [Real.zero_rpow hp_inv]
      · simp [Real.zero_rpow hp_inv]
      · have hneg : μ < 0 := lt_of_le_of_ne (not_lt.mp h1) h2
        have hpos_neg : 0 ≤ -1 / μ := div_nonneg_of_nonpos (by norm_num) hneg.le
        simp [Real.zero_rpow hp_inv, min_eq_left hpos_neg]
    linarith
  · exact hpos

private lemma hbar_pow_le_of_le_rpow {p : ℕ} {hbar A : ℝ}
    (hp : 1 ≤ p) (hhbar : 0 < hbar) (hA : 0 ≤ A) (hle : hbar ≤ A ^ ((p : ℝ)⁻¹)) :
    hbar ^ p ≤ A := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  calc hbar ^ p = (hbar : ℝ) ^ (p : ℝ) := (Real.rpow_natCast hbar p).symm
    _ ≤ (A ^ ((p : ℝ)⁻¹)) ^ (p : ℝ) := Real.rpow_le_rpow hhbar.le hle hp_pos.le
    _ = A := by rw [← Real.rpow_mul hA, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]

private lemma exp_sub_one_le_add_half_sq {x : ℝ} (hx : x ≤ 0) :
    Real.exp x - 1 ≤ x + x ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t ↦ t + t ^ 2 / 2 + 1 - Real.exp t
  have hderiv : ∀ t : ℝ, HasDerivAt g (1 + t - Real.exp t) t := fun t ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    have hd1 : HasDerivAt (fun s : ℝ ↦ s + s ^ 2 / 2 + 1) (1 + t) t :=
      ((hasDerivAt_id t).add hsq).add_const 1
    exact hd1.sub (Real.hasDerivAt_exp t)
  have hint : IntervalIntegrable (fun t : ℝ ↦ 1 + t - Real.exp t) volume x 0 :=
    ((continuous_const.add continuous_id).sub Real.continuous_exp).intervalIntegrable x 0
  have hftc : ∫ t in x..0, (1 + t - Real.exp t) = g 0 - g x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint
  have hnonpos : ∫ t in x..0, (1 + t - Real.exp t) ≤ ∫ _ in x..0, (0 : ℝ) :=
    intervalIntegral.integral_mono_on hx hint intervalIntegrable_const
      (fun t _ ↦ by linarith [Real.add_one_le_exp t])
  rw [hftc, intervalIntegral.integral_zero] at hnonpos
  dsimp [g] at hnonpos
  simp only [zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Real.exp_zero, sub_self] at hnonpos
  linarith

private lemma taylorErrorRec_add_partial_le_delta {p : ℕ} {h hbar M μ δ : ℝ}
    (hp : 1 ≤ p) (hh : 0 < h) (hhbar : 0 < hbar) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hle : hbar ≤ hTaylor p h M μ δ) :
    let m := Nat.floor (h / hbar)
    let r := h - (m : ℝ) * hbar
    taylorErrorRec M hbar μ p m ≤ δ ∧
      M * r ^ (p + 1) + taylorErrorRec M hbar μ p m * Real.exp (μ * r) ≤ δ := by
  have hM_pos : 0 < M := pos_of_le_hTaylor hp hhbar hM hle
  set m := Nat.floor (h / hbar)
  set r := h - (m : ℝ) * hbar
  have hr_nonneg : 0 ≤ r := by
    have hm_le : (m : ℝ) ≤ h / hbar := Nat.floor_le (div_nonneg hh.le hhbar.le)
    have hmh : (m : ℝ) * hbar ≤ h := (le_div_iff₀ hhbar).mp hm_le
    dsimp [r]
    linarith
  have hr_lt : r < hbar := by
    have hlt : h / hbar < (m : ℝ) + 1 := Nat.lt_floor_add_one (h / hbar)
    have hmh : h < ((m : ℝ) + 1) * hbar := (div_lt_iff₀ hhbar).mp hlt
    dsimp [r]
    linarith
  have hmr_eq : (m : ℝ) * hbar + r = h := by dsimp [r]; ring
  have hr_pow : r ^ (p + 1) ≤ hbar ^ p * r := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr_nonneg hr_lt.le p) hr_nonneg
  dsimp only
  rcases lt_trichotomy μ 0 with hμ_neg | rfl | hμ_pos
  · rw [hTaylor_of_neg hμ_neg, le_min_iff] at hle
    have hexp_h_neg : Real.exp (μ * h) - 1 < 0 :=
      sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hμ_neg hh))
    set A := μ * δ / (M * (Real.exp (μ * h) - 1))
    set B := -(μ ^ 2 * δ / (2 * M * (Real.exp (μ * h) - 1)))
    have hA_pos : 0 < A :=
      div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hμ_neg hδ)
        (mul_neg_of_pos_of_neg hM_pos hexp_h_neg)
    have hB_pos : 0 < B := by
      dsimp [B]
      rw [neg_pos]
      exact div_neg_of_pos_of_neg (mul_pos (sq_pos_of_neg hμ_neg) hδ)
        (mul_neg_of_pos_of_neg (by positivity) hexp_h_neg)
    have hpow_half : hbar ^ p ≤ A / 2 := by
      have hA2 : μ * δ / (2 * M * (Real.exp (μ * h) - 1)) = A / 2 := by
        dsimp [A]
        have hM_ne : M ≠ 0 := hM_pos.ne'
        have he_ne : Real.exp (μ * h) - 1 ≠ 0 := hexp_h_neg.ne
        field_simp [hM_ne, he_ne]
      rw [hA2] at hle
      exact hbar_pow_le_of_le_rpow hp hhbar (by positivity) hle.1
    have hAB : A / (2 * B) = -1 / μ := by
      dsimp [A, B]
      have hμ_ne : μ ≠ 0 := hμ_neg.ne
      have hM_ne : M ≠ 0 := hM_pos.ne'
      have hδ_ne : δ ≠ 0 := hδ.ne'
      have he_ne : Real.exp (μ * h) - 1 ≠ 0 := hexp_h_neg.ne
      field_simp [hμ_ne, hM_ne, hδ_ne, he_ne]
    have hBh_half : B * hbar ≤ A / 2 := by
      have hle2 : hbar ≤ A / (2 * B) := hAB.symm ▸ hle.2
      have h2B_pos : 0 < 2 * B := by positivity
      have hm := (le_div_iff₀ h2B_pos).mp hle2
      linarith
    have hquad_neg : μ + μ ^ 2 * hbar / 2 < 0 := by
      have hm : μ * hbar ≥ -1 := by
        have h1 := (le_div_iff_of_neg hμ_neg).mp hle.2
        linarith
      nlinarith [sq_pos_of_neg hμ_neg]
    have hdenom_le : Real.exp (μ * hbar) - 1 ≤ hbar * (μ + μ ^ 2 * hbar / 2) := by
      have h1 := exp_sub_one_le_add_half_sq (mul_nonpos_of_nonpos_of_nonneg hμ_neg.le hhbar.le)
      linarith [show μ * hbar + (μ * hbar) ^ 2 / 2 = hbar * (μ + μ ^ 2 * hbar / 2) by ring]
    have hquad_bound : M * hbar ^ p * ((Real.exp (μ * h) - 1) / (μ + μ ^ 2 * hbar / 2)) ≤ δ := by
      rw [mul_div_assoc', div_le_iff_of_neg hquad_neg]
      have hclear : δ * (μ + μ ^ 2 * hbar / 2) =
          (A - B * hbar) * (M * (Real.exp (μ * h) - 1)) := by
        dsimp [A, B]
        have hM_ne : M ≠ 0 := hM_pos.ne'
        have he_ne : Real.exp (μ * h) - 1 ≠ 0 := hexp_h_neg.ne
        field_simp [hM_ne, he_ne]
        ring
      rw [hclear]
      have hlhs : M * hbar ^ p * (Real.exp (μ * h) - 1) =
          hbar ^ p * (M * (Real.exp (μ * h) - 1)) := by ring
      rw [hlhs]
      exact mul_le_mul_of_nonpos_right (by linarith)
        (mul_nonpos_of_nonneg_of_nonpos hM_pos.le hexp_h_neg.le)
    have hGm_eq := taylorErrorRec_eq_of_ne_zero (M := M) hμ_neg.ne hhbar.ne' p m
    have hGm_le_quad : taylorErrorRec M hbar μ p m ≤
        M * hbar ^ p * ((Real.exp ((m : ℝ) * μ * hbar) - 1) / (μ + μ ^ 2 * hbar / 2)) := by
      rw [hGm_eq]
      have hp1 : M * hbar ^ (p + 1) = M * hbar ^ p * hbar := by rw [pow_succ]; ring
      rw [hp1, mul_assoc (M * hbar ^ p)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hnum_nonpos : Real.exp ((m : ℝ) * μ * hbar) - 1 ≤ 0 :=
        sub_nonpos.mpr (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m)
            hμ_neg.le) hhbar.le))
      have hdiv_eq : hbar * ((Real.exp ((m : ℝ) * μ * hbar) - 1) / (Real.exp (μ * hbar) - 1)) =
          (Real.exp ((m : ℝ) * μ * hbar) - 1) / ((Real.exp (μ * hbar) - 1) / hbar) := by
        field_simp [hhbar.ne']
      rw [hdiv_eq]
      have hq_le : (Real.exp (μ * hbar) - 1) / hbar ≤ μ + μ ^ 2 * hbar / 2 :=
        (div_le_iff₀ hhbar).mpr (by linarith)
      have hq_neg : (Real.exp (μ * hbar) - 1) / hbar < 0 := lt_of_le_of_lt hq_le hquad_neg
      rw [div_le_iff_of_neg hq_neg, div_mul_eq_mul_div, div_le_iff_of_neg hquad_neg]
      exact mul_le_mul_of_nonpos_left hq_le hnum_nonpos
    refine ⟨?_, ?_⟩
    · refine hGm_le_quad.trans (le_trans ?_ hquad_bound)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_iff_of_neg hquad_neg, div_mul_cancel₀ _ hquad_neg.ne]
      have hmh_le : μ * h ≤ (m : ℝ) * μ * hbar := by
        have hmr_le : (m : ℝ) * hbar ≤ h := by linarith
        nlinarith [hμ_neg]
      linarith [Real.exp_le_exp.mpr hmh_le]
    · have hexp_r := exp_sub_one_le_add_half_sq (mul_nonpos_of_nonpos_of_nonneg hμ_neg.le hr_nonneg)
      have hr_quad : Real.exp (μ * r) - 1 ≤ r * (μ + μ ^ 2 * hbar / 2) := by
        have hsq : r ^ 2 ≤ hbar * r := by nlinarith
        have hμ2 : 0 ≤ μ ^ 2 := sq_nonneg μ
        nlinarith [show (μ * r) ^ 2 = μ ^ 2 * r ^ 2 by ring]
      have hcomb : r + ((Real.exp ((m : ℝ) * μ * hbar) - 1) / (μ + μ ^ 2 * hbar / 2)) *
          Real.exp (μ * r) ≤ (Real.exp (μ * h) - 1) / (μ + μ ^ 2 * hbar / 2) := by
        have hexp_sum : Real.exp ((m : ℝ) * μ * hbar) * Real.exp (μ * r) = Real.exp (μ * h) := by
          rw [← Real.exp_add]
          congr 1
          rw [← hmr_eq]
          ring
        have hmul : Real.exp (μ * h) - 1 ≤
            (r + ((Real.exp ((m : ℝ) * μ * hbar) - 1) / (μ + μ ^ 2 * hbar / 2)) *
              Real.exp (μ * r)) * (μ + μ ^ 2 * hbar / 2) := by
          rw [add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hquad_neg.ne]
          linarith
        exact (le_div_iff_of_neg hquad_neg).mpr hmul
      calc M * r ^ (p + 1) + taylorErrorRec M hbar μ p m * Real.exp (μ * r)
          ≤ M * (hbar ^ p * r) +
              (M * hbar ^ p * ((Real.exp ((m : ℝ) * μ * hbar) - 1) / (μ + μ ^ 2 * hbar / 2))) *
                Real.exp (μ * r) :=
            add_le_add (mul_le_mul_of_nonneg_left hr_pow hM_pos.le)
              (mul_le_mul_of_nonneg_right hGm_le_quad (Real.exp_nonneg _))
        _ = M * hbar ^ p * (r + ((Real.exp ((m : ℝ) * μ * hbar) - 1) / (μ + μ ^ 2 * hbar / 2)) *
              Real.exp (μ * r)) := by ring
        _ ≤ M * hbar ^ p * ((Real.exp (μ * h) - 1) / (μ + μ ^ 2 * hbar / 2)) :=
            mul_le_mul_of_nonneg_left hcomb (by positivity)
        _ ≤ δ := hquad_bound
  · rw [hTaylor_of_zero] at hle
    have hpow := hbar_pow_le_of_le_rpow hp hhbar (by positivity) hle
    have hMh : M * hbar ^ p * h ≤ δ := by
      have hm := (le_div_iff₀ (mul_pos hM_pos hh)).mp hpow
      linarith
    rw [taylorErrorRec_eq_of_eq_zero]
    refine ⟨?_, ?_⟩
    · calc (m : ℝ) * M * hbar ^ (p + 1)
          = M * hbar ^ p * ((m : ℝ) * hbar) := by rw [pow_succ]; ring
        _ ≤ M * hbar ^ p * h := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ δ := hMh
    · calc M * r ^ (p + 1) + (m : ℝ) * M * hbar ^ (p + 1) * Real.exp (0 * r)
          ≤ M * (hbar ^ p * r) + (m : ℝ) * M * hbar ^ (p + 1) * 1 := by
            simp only [zero_mul, Real.exp_zero, mul_one]
            exact add_le_add_left (mul_le_mul_of_nonneg_left hr_pow hM_pos.le) _
        _ = M * hbar ^ p * ((m : ℝ) * hbar + r) := by rw [pow_succ]; ring
        _ = M * hbar ^ p * h := by rw [hmr_eq]
        _ ≤ δ := hMh
  · rw [hTaylor_of_pos hμ_pos] at hle
    have hexp_h_pos : 0 < Real.exp (μ * h) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hμ_pos hh))
    have hpow := hbar_pow_le_of_le_rpow hp hhbar (by positivity) hle
    have hmain : M * hbar ^ p * ((Real.exp (μ * h) - 1) / μ) ≤ δ := by
      have hm := (le_div_iff₀ (mul_pos hM_pos hexp_h_pos)).mp hpow
      rw [mul_div_assoc', div_le_iff₀ hμ_pos]
      linarith
    have hGm_eq := taylorErrorRec_eq_of_ne_zero (M := M) hμ_pos.ne' hhbar.ne' p m
    have hexp_hbar_ge : μ * hbar ≤ Real.exp (μ * hbar) - 1 := by
      linarith [Real.add_one_le_exp (μ * hbar)]
    have hGm_le : taylorErrorRec M hbar μ p m ≤
        M * hbar ^ p * ((Real.exp ((m : ℝ) * μ * hbar) - 1) / μ) := by
      rw [hGm_eq]
      have hp1 : M * hbar ^ (p + 1) = M * hbar ^ p * hbar := by rw [pow_succ]; ring
      rw [hp1, mul_assoc (M * hbar ^ p)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hnum_nn : 0 ≤ Real.exp ((m : ℝ) * μ * hbar) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp (by positivity))
      have hdiv_eq : hbar * ((Real.exp ((m : ℝ) * μ * hbar) - 1) / (Real.exp (μ * hbar) - 1)) =
          (Real.exp ((m : ℝ) * μ * hbar) - 1) / ((Real.exp (μ * hbar) - 1) / hbar) := by
        field_simp [hhbar.ne']
      rw [hdiv_eq]
      exact div_le_div_of_nonneg_left hnum_nn hμ_pos ((le_div_iff₀ hhbar).mpr hexp_hbar_ge)
    refine ⟨?_, ?_⟩
    · refine hGm_le.trans (le_trans ?_ hmain)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine div_le_div_of_nonneg_right ?_ hμ_pos.le
      have hmh_le : (m : ℝ) * μ * hbar ≤ μ * h := by
        have hmr_le : (m : ℝ) * hbar ≤ h := by linarith
        nlinarith
      linarith [Real.exp_le_exp.mpr hmh_le]
    · have hexp_r_ge : μ * r ≤ Real.exp (μ * r) - 1 := by
        linarith [Real.add_one_le_exp (μ * r)]
      have hexp_sum : Real.exp ((m : ℝ) * μ * hbar) * Real.exp (μ * r) = Real.exp (μ * h) := by
        rw [← Real.exp_add]
        congr 1
        rw [← hmr_eq]
        ring
      have hr_div : r ≤ (Real.exp (μ * r) - 1) / μ := (le_div_iff₀ hμ_pos).mpr (by linarith)
      calc M * r ^ (p + 1) + taylorErrorRec M hbar μ p m * Real.exp (μ * r)
          ≤ M * (hbar ^ p * r) +
              (M * hbar ^ p * ((Real.exp ((m : ℝ) * μ * hbar) - 1) / μ)) * Real.exp (μ * r) :=
            add_le_add (mul_le_mul_of_nonneg_left hr_pow hM_pos.le)
              (mul_le_mul_of_nonneg_right hGm_le (Real.exp_nonneg _))
        _ = M * hbar ^ p * r +
              (M * hbar ^ p * ((Real.exp ((m : ℝ) * μ * hbar) - 1) / μ)) * Real.exp (μ * r) := by
            ring
        _ ≤ M * hbar ^ p * ((Real.exp (μ * r) - 1) / μ) +
              (M * hbar ^ p * ((Real.exp ((m : ℝ) * μ * hbar) - 1) / μ)) * Real.exp (μ * r) :=
            add_le_add_left
              (mul_le_mul_of_nonneg_left hr_div (show 0 ≤ M * hbar ^ p by positivity)) _
        _ = M * hbar ^ p * ((Real.exp (μ * h) - 1) / μ) := by
            rw [← hexp_sum]
            field_simp [hμ_pos.ne']
            ring
        _ ≤ δ := hmain

private lemma convex_taylor_step_bound {M g μ s hbar : ℝ} {p : ℕ}
    (hM : 0 ≤ M) (hg : 0 ≤ g) (hs0 : 0 ≤ s) (hsh : s ≤ hbar) :
    M * s ^ (p + 1) + g * Real.exp (μ * s) ≤
      max g (M * hbar ^ (p + 1) + g * Real.exp (μ * hbar)) := by
  rcases eq_or_lt_of_le (le_trans hs0 hsh) with hh0 | hhbar_pos
  · have hs_eq : s = 0 := le_antisymm (hsh.trans hh0.symm.le) hs0
    subst hs_eq
    simp
  set θ := s / hbar
  have hθ0 : 0 ≤ θ := div_nonneg hs0 hhbar_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hhbar_pos).mpr hsh
  have hs_eq : s = θ * hbar := (div_mul_cancel₀ s hhbar_pos.ne').symm
  have hpow_conv : s ^ (p + 1) ≤ θ * hbar ^ (p + 1) := by
    rw [hs_eq, mul_pow]
    have hθp : θ ^ (p + 1) ≤ θ := pow_le_of_le_one hθ0 hθ1 (Nat.succ_ne_zero p)
    exact mul_le_mul_of_nonneg_right hθp (by positivity)
  have hexp_conv : Real.exp (μ * s) ≤ (1 - θ) * 1 + θ * Real.exp (μ * hbar) := by
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (μ * hbar))
      (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)
    simpa [smul_eq_mul, hs_eq, mul_assoc, mul_left_comm] using h
  have hlin : (1 - θ) * g + θ * (M * hbar ^ (p + 1) + g * Real.exp (μ * hbar)) ≤
      max g (M * hbar ^ (p + 1) + g * Real.exp (μ * hbar)) := by
    calc (1 - θ) * g + θ * (M * hbar ^ (p + 1) + g * Real.exp (μ * hbar))
        ≤ (1 - θ) * max g (M * hbar ^ (p + 1) + g * Real.exp (μ * hbar)) +
            θ * max g (M * hbar ^ (p + 1) + g * Real.exp (μ * hbar)) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hθ1))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0)
      _ = max g (M * hbar ^ (p + 1) + g * Real.exp (μ * hbar)) := by ring
  calc M * s ^ (p + 1) + g * Real.exp (μ * s)
      ≤ M * (θ * hbar ^ (p + 1)) + g * ((1 - θ) * 1 + θ * Real.exp (μ * hbar)) :=
        add_le_add (mul_le_mul_of_nonneg_left hpow_conv hM)
          (mul_le_mul_of_nonneg_left hexp_conv hg)
    _ = (1 - θ) * g + θ * (M * hbar ^ (p + 1) + g * Real.exp (μ * hbar)) := by ring
    _ ≤ max g (M * hbar ^ (p + 1) + g * Real.exp (μ * hbar)) := hlin

/-- **Taylor Tube Step Size Bound** (Lemma 2, Section 2):
let `x` be an IVP solution starting at `q₀` on `[0, h]`, and let `B₁` be a convex full-enclosure
of `({q₀}, h)` on which `μ` is a logarithmic-norm bound for `f` and `‖f^{[p+1]}(y)‖ ≤ M` for
all `y ∈ B₁`. For any `p ≥ 1`, `δ > 0`, and `0 < hbar ≤ hTaylor p h M μ δ`, if
`imageSet f {taylorSeq f p q₀ hbar i} hbar ⊆ B₁` for all `i ≤ ⌊h / hbar⌋`, then the piecewise
Taylor curve `taylorCurve f p q₀ hbar` lies in the `δ`-tube of `x` on `[0, h]`. -/
theorem taylorCurve_inTubeRegion {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q₀ : EuclideanSpace ℝ (Fin n)} {B₁ : Set (EuclideanSpace ℝ (Fin n))}
    {h hbar M μ δ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hp : 1 ≤ p) (hh : 0 < h) (hhbar : 0 < hbar) (hδ : 0 < δ)
    (hf : ContDiff ℝ (p : ℕ∞ω) f) (hB₁c : Convex ℝ B₁)
    (hx : IsIVPSolution f {q₀} h x) (hB₁ : IsFullEnclosure f {q₀} h B₁)
    (hμ : IsLogNormBound f B₁ μ)
    (hM : ∀ y ∈ B₁, ‖normalizedTaylorCoeff f (p + 1) y‖ ≤ M)
    (hhbar_le : hbar ≤ hTaylor p h M μ δ)
    (himg : ∀ i ≤ Nat.floor (h / hbar),
      IsIVPWellPosed f {taylorSeq f p q₀ hbar i} hbar ∧
        imageSet f {taylorSeq f p q₀ hbar i} hbar ⊆ B₁) :
    InTubeRegion x h δ (taylorCurve f p q₀ hbar) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast hp)
  have hM_nonneg : 0 ≤ M := by
    have hq₀_B₁ : q₀ ∈ B₁ := hx.1 ▸ hB₁.mem_of_isIVPSolution hx ⟨le_rfl, hh.le⟩
    exact (norm_nonneg _).trans (hM q₀ hq₀_B₁)
  have hxB₁ : ∀ t ∈ Set.Icc 0 h, x t ∈ B₁ := fun t ht ↦ hB₁.mem_of_isIVPSolution hx ht
  have hjetM : ∀ y ∈ B₁, ‖ODE.autonomousJet f (p + 1) y‖ ≤ M * ((p + 1).factorial : ℝ) := by
    intro y hy
    have h1 := hM y hy
    rw [norm_normalizedTaylorCoeff_eq, div_le_iff₀ (by positivity)] at h1
    exact h1
  set q := taylorSeq f p q₀ hbar
  set g : ℕ → ℝ := fun i ↦ ‖q i - x ((i : ℝ) * hbar)‖
  have hstep_bound : ∀ i ≤ Nat.floor (h / hbar), ∀ s ∈ Set.Icc 0 hbar,
      (i : ℝ) * hbar + s ≤ h →
      ‖taylorPoly f p (q i) s - x ((i : ℝ) * hbar + s)‖ ≤
        M * s ^ (p + 1) + g i * Real.exp (μ * s) := by
    intro i hi s hs hle
    obtain ⟨hwp_i, himg_i⟩ := himg i hi
    let xi := ivpSol hwp_i (Set.mem_singleton (q i))
    have hxi_sol : IsIVPSolution f {q i} hbar xi :=
      ivpSol_isIVPSolution hwp_i (Set.mem_singleton _)
    have hxi_s : IsIVPSolution f {q i} s xi := hxi_sol.restrict_Icc hs.2
    have hxi_B₁ : ∀ u ∈ Set.Icc 0 s, xi u ∈ B₁ := fun u hu ↦
      himg_i (ivpSol_mem_imageSet hwp_i (Set.mem_singleton _) ⟨hu.1, hu.2.trans hs.2⟩)
    have hrem_i : ‖xi s - taylorPoly f p (q i) s‖ ≤ M * s ^ (p + 1) := by
      have h0 : xi 0 = q i := hxi_s.1
      have hb := norm_sub_autonomousTaylorStep_le_of_isIVPSolution hxi_s hf le_rfl hs.1
        (by linarith) (fun u hu ↦ hjetM (xi u) (hxi_B₁ u (by simpa using hu)))
      rw [h0, zero_add] at hb
      have hfac_ne : (((p + 1).factorial : ℝ)) ≠ 0 := by positivity
      calc ‖xi s - taylorPoly f p (q i) s‖
          ≤ M * ((p + 1).factorial : ℝ) * s ^ (p + 1) / ((p + 1).factorial : ℝ) := hb
        _ = M * s ^ (p + 1) := by field_simp [hfac_ne]
    have hx_shift : IsIVPSolution f {x ((i : ℝ) * hbar)} s (fun u ↦ x ((i : ℝ) * hbar + u)) :=
      hx.shift (by positivity) hle
    have hsep_i : ‖xi s - x ((i : ℝ) * hbar + s)‖ ≤ g i * Real.exp (μ * s) := by
      have h := norm_sub_le_mul_exp_of_isIVPSolution hf1 hB₁c hxi_s hx_shift hxi_B₁
        (fun u hu ↦ hxB₁ ((i : ℝ) * hbar + u)
          ⟨add_nonneg (mul_nonneg (Nat.cast_nonneg i) hhbar.le) hu.1, by linarith [hu.2, hle]⟩)
        hμ ⟨hs.1, le_rfl⟩
      have h0 : xi 0 = q i := hxi_s.1
      simpa [g, h0] using h
    calc ‖taylorPoly f p (q i) s - x ((i : ℝ) * hbar + s)‖
        ≤ ‖taylorPoly f p (q i) s - xi s‖ + ‖xi s - x ((i : ℝ) * hbar + s)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖xi s - taylorPoly f p (q i) s‖ + ‖xi s - x ((i : ℝ) * hbar + s)‖ := by rw [norm_sub_rev]
      _ ≤ M * s ^ (p + 1) + g i * Real.exp (μ * s) := add_le_add hrem_i hsep_i
  have hg_le_rec : ∀ i ≤ Nat.floor (h / hbar), g i ≤ taylorErrorRec M hbar μ p i := by
    intro i
    induction i with
    | zero =>
      intro _
      have hx0 : x 0 = q₀ := hx.1
      simp [g, q, hx0]
    | succ i ih =>
      intro hi
      have hi_le : i ≤ Nat.floor (h / hbar) := Nat.le_of_succ_le hi
      have hm_le : ((Nat.floor (h / hbar) : ℕ) : ℝ) * hbar ≤ h :=
        (le_div_iff₀ hhbar).mp (Nat.floor_le (div_nonneg hh.le hhbar.le))
      have hih_le : ((i + 1 : ℕ) : ℝ) * hbar ≤ h :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hhbar.le).trans hm_le
      have hsum_le : (i : ℝ) * hbar + hbar ≤ h := by
        simpa [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hih_le
      have hb := hstep_bound i hi_le hbar ⟨hhbar.le, le_rfl⟩ hsum_le
      have hq_succ : q (i + 1) = taylorPoly f p (q i) hbar := rfl
      have htime : (((i + 1 : ℕ) : ℝ) * hbar) = (i : ℝ) * hbar + hbar := by
        push_cast; ring
      dsimp [g]
      rw [hq_succ, htime]
      exact hb.trans
        (add_le_add_right (mul_le_mul_of_nonneg_right (ih hi_le) (Real.exp_nonneg _)) _)
  obtain ⟨hGm_le, hpart_le⟩ :=
    taylorErrorRec_add_partial_le_delta hp hh hhbar hδ hM_nonneg hhbar_le
  set m := Nat.floor (h / hbar)
  rw [inTubeRegion_iff]
  intro t ht
  set i := Nat.floor (t / hbar)
  have hi_le_m : i ≤ m := Nat.floor_mono (div_le_div_of_nonneg_right ht.2 hhbar.le)
  have hi_lo : (i : ℝ) * hbar ≤ t :=
    (le_div_iff₀ hhbar).mp (Nat.floor_le (div_nonneg ht.1 hhbar.le))
  have hi_hi : t < ((i + 1 : ℕ) : ℝ) * hbar := by
    have hlt := (div_lt_iff₀ hhbar).mp (Nat.lt_floor_add_one (t / hbar))
    simpa [Nat.cast_add, Nat.cast_one] using hlt
  set s := t - (i : ℝ) * hbar
  have hs_nonneg : 0 ≤ s := sub_nonneg.mpr hi_lo
  have hs_lt_hbar : s < hbar := by
    dsimp [s]
    have h1 : ((i + 1 : ℕ) : ℝ) * hbar = (i : ℝ) * hbar + hbar := by push_cast; ring
    linarith
  have hcurve_eq : taylorCurve f p q₀ hbar t = taylorPoly f p (q i) s :=
    taylorCurve_of_mem_Ico hhbar ⟨hi_lo, hi_hi⟩
  have hts_eq : (i : ℝ) * hbar + s = t := by dsimp [s]; ring
  rw [hcurve_eq, ← hts_eq]
  have hsb := hstep_bound i hi_le_m s ⟨hs_nonneg, hs_lt_hbar.le⟩ (hts_eq.symm ▸ ht.2)
  rcases lt_or_eq_of_le hi_le_m with hi_lt_m | him
  · have hi1_le_m : i + 1 ≤ m := hi_lt_m
    have hconv := convex_taylor_step_bound (μ := μ) (p := p) hM_nonneg
      (norm_nonneg (q i - x ((i : ℝ) * hbar))) hs_nonneg hs_lt_hbar.le
    have hgi_le : g i ≤ taylorErrorRec M hbar μ p i := hg_le_rec i hi_le_m
    have hgi1_le : M * hbar ^ (p + 1) + g i * Real.exp (μ * hbar) ≤
        taylorErrorRec M hbar μ p (i + 1) := by
      rw [taylorErrorRec_succ]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hgi_le (Real.exp_nonneg _)) _
    have hrec_mono := taylorErrorRec_mono (μ := μ) hM_nonneg hhbar.le p
    have hmax_le : max (g i) (M * hbar ^ (p + 1) + g i * Real.exp (μ * hbar)) ≤ δ :=
      max_le (hgi_le.trans ((hrec_mono hi_le_m).trans hGm_le))
        (hgi1_le.trans ((hrec_mono hi1_le_m).trans hGm_le))
    exact hsb.trans (hconv.trans hmax_le)
  · have hgm_le : g m ≤ taylorErrorRec M hbar μ p m := hg_le_rec m le_rfl
    have hgi_le : g i ≤ taylorErrorRec M hbar μ p m := by simpa [him] using hgm_le
    set r := h - (m : ℝ) * hbar
    have hs_le_r : s ≤ r := by
      have : (i : ℝ) * hbar = (m : ℝ) * hbar := by rw [him]
      dsimp [s, r]
      linarith [ht.2]
    have hconv := convex_taylor_step_bound (μ := μ) (p := p) hM_nonneg
      (norm_nonneg (q i - x ((i : ℝ) * hbar))) hs_nonneg hs_le_r
    have hgi_r_le : M * r ^ (p + 1) + g i * Real.exp (μ * r) ≤ δ := by
      refine le_trans ?_ hpart_le
      exact add_le_add_right (mul_le_mul_of_nonneg_right hgi_le (Real.exp_nonneg _)) _
    have hmax_le : max (g i) (M * r ^ (p + 1) + g i * Real.exp (μ * r)) ≤ δ :=
      max_le (hgi_le.trans hGm_le) hgi_r_le
    exact hsb.trans (hconv.trans hmax_le)

end TaylorStepBound

end

end Papers.arxiv_2604_19068
