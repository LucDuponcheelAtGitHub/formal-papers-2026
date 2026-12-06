module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine El Gantouh, Jun Zheng, Guchuan Zhu,
   Dingshi Li, "A Spectral-based ISS small-gain theorem for boundary control systems with
   infinite couplings", arXiv:2604.11031v1, https://arxiv.org/abs/2604.11031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BanachLattice.LpOrder
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Papers.arxiv_2604_11031.PositiveOperatorCalculus
public import TauCeti.MeasureTheory.Function.Lp.Order

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-!
# Kinetic Transport Networks: Banach Lattices, Stieltjes Measures, and Routing Carriers

This module formalizes the foundational function-space carriers, coefficient and Stieltjes
delay-measure assumptions, and bounded routing operator for infinite kinetic transport networks
with distributed delays under standard Lean axioms for `Papers/arxiv_2604_11031`:

1. **`HasALNorm` on `MeasureTheory.Lp E 1 μ` and `lp`/`Lp` lifting helpers**:
   `instHasALNormLpOne`, `diagLpOneCLM`, `mulL1CLM`, `liftSndMulL1CLM`, and the Banach-lattice
   spaces `VelocitySpace` ($V := L^1(v_{\min}, v_{\max})$), `JunctionSpace` ($\bm{\ell}(V)$),
   `EdgeSpace` ($X^{\mathsf{e}}$), `HistorySpace` ($X^o$), `NetworkStateSpace` ($X$), and
   `NetworkBoundarySpace` ($Y$).
2. **Network parameters, coefficient & Stieltjes delay-measure assumptions, and routing**:
   `KineticCoeffAssumptions`, `DelayMeasureAssumptions`, `IsPositiveStieltjesFamily`,
   `clampedEta`, `delayVectorMeasure`, `lInf`, `lSup`, `rSup`, `betaSup`, `varSup`,
   `HasColumnL1Bound`, `colNormSup`, `routingCLM` with exact operator-norm identity
   `norm_routingCLM_eq`, `invVelCLM`, and `fluxScatterCLM`.

## Main declarations

* `Papers.arxiv_2604_11031.instHasALNormLpOne`,
  `Papers.arxiv_2604_11031.diagLpOneCLM`, `Papers.arxiv_2604_11031.mulL1CLM`,
  `Papers.arxiv_2604_11031.liftSndMulL1CLM`
* `Papers.arxiv_2604_11031.VelocitySpace`, `Papers.arxiv_2604_11031.JunctionSpace`,
  `Papers.arxiv_2604_11031.EdgeSpace`, `Papers.arxiv_2604_11031.HistorySpace`,
  `Papers.arxiv_2604_11031.NetworkStateSpace`, `Papers.arxiv_2604_11031.NetworkBoundarySpace`
* `Papers.arxiv_2604_11031.KineticCoeffAssumptions`,
  `Papers.arxiv_2604_11031.DelayMeasureAssumptions`,
  `Papers.arxiv_2604_11031.IsPositiveStieltjesFamily`,
  `Papers.arxiv_2604_11031.clampedEta`, `Papers.arxiv_2604_11031.delayVectorMeasure`,
  `Papers.arxiv_2604_11031.routingCLM`, `Papers.arxiv_2604_11031.norm_routingCLM_eq`,
  `Papers.arxiv_2604_11031.invVelCLM`, `Papers.arxiv_2604_11031.fluxScatterCLM`

## Source correspondence

* `Yassine_ISS.tex`, Section 5 (lines 880–1030):
  kinetic transport network Banach lattices, standing assumptions, Stieltjes delay measures, and
  routing operator.

## Formalization notes

None in this module (see `KineticNetworkAppendix.lean` for the technical lemma counterexamples).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_11031

open TauCeti

/-! ### 1. `HasALNorm` on `MeasureTheory.Lp E 1 μ`, `lp`/`Lp` Lifting Helpers, and Carriers -/

/-- `MeasureTheory.Lp E 1 μ` inherits an abstract `L`-norm (`HasALNorm`) whenever `E` is a normed
lattice-ordered group with an abstract `L`-norm. -/
scoped instance instHasALNormLpOne {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [Lattice E] [HasALNorm E] :
    HasALNorm (MeasureTheory.Lp E 1 μ) where
  norm_add_eq_add f g hf hg := by
    have hf_ae : 0 ≤ᵐ[μ] f := (Lp.coeFn_nonneg f).mpr hf
    have hg_ae : 0 ≤ᵐ[μ] g := (Lp.coeFn_nonneg g).mpr hg
    have hcongr : (fun a ↦ ‖(f + g) a‖ₑ) =ᵐ[μ] fun a ↦ ‖f a‖ₑ + ‖g a‖ₑ := by
      filter_upwards [Lp.coeFn_add f g, hf_ae, hg_ae] with a hadd hfa hga
      rw [hadd, Pi.add_apply, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
        HasALNorm.norm_add_eq_add hfa hga, ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    have heLp : eLpNorm (f + g) 1 μ = eLpNorm f 1 μ + eLpNorm g 1 μ := by
      rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (f + g)),
        eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
        eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g),
        lintegral_congr_ae hcongr, lintegral_add_left' (Lp.aestronglyMeasurable f).eNorm]
    rw [Lp.norm_def, Lp.norm_def, Lp.norm_def, heLp,
      ENNReal.toReal_add (Lp.eLpNorm_ne_top f) (Lp.eLpNorm_ne_top g)]

private lemma lp_zero_apply {J : Type*} {E : J → Type*} [∀ j, NormedAddCommGroup (E j)]
    (j : J) : (0 : ↥(lp E 1)) j = 0 := rfl

private lemma lp_add_apply {J : Type*} {E : J → Type*} [∀ j, NormedAddCommGroup (E j)]
    (x y : ↥(lp E 1)) (j : J) : (x + y) j = x j + y j := rfl

private lemma lp_smul_apply {J : Type*} {E : J → Type*} [∀ j, NormedAddCommGroup (E j)]
    [∀ j, NormedSpace ℝ (E j)] (c : ℝ) (x : ↥(lp E 1)) (j : J) : (c • x) j = c • x j := rfl

/-- Comparison of unconditional `HasSum` limits on `ℝ`. -/
theorem hasSum_le_of_le {J : Type*} {f g : J → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) (hle : ∀ j : J, f j ≤ g j) : a ≤ b :=
  le_of_tendsto_of_tendsto hf hg (Eventually.of_forall fun _ ↦ Finset.sum_le_sum fun j _ ↦ hle j)

private lemma memℓp_diagLpOne {J : Type*} {E F : J → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
    (T : ∀ j : J, E j →L[ℝ] F j) (C : ℝ) (hT : ∀ j : J, ‖T j‖ ≤ C) (x : ↥(lp E 1)) :
    Memℓp (fun j : J ↦ T j (x j)) 1 ∧
      HasSum (fun j : J ↦ ‖T j (x j)‖) (∑' j : J, ‖T j (x j)‖) ∧
      (∀ j : J, ‖T j (x j)‖ ≤ C * ‖x j‖) := by
  have hnorm : ∀ j : J, ‖T j (x j)‖ ≤ C * ‖x j‖ := fun j ↦
    ((T j).le_opNorm (x j)).trans (mul_le_mul_of_nonneg_right (hT j) (norm_nonneg _))
  have hx : Summable (fun j : J ↦ ‖x j‖) := by
    simpa [ENNReal.toReal_one] using (lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) x).summable
  have hs : Summable (fun j : J ↦ ‖T j (x j)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm (hx.mul_left C)
  exact ⟨memℓp_gen (by simpa [ENNReal.toReal_one] using hs), hs.hasSum, hnorm⟩

/-- Coordinatewise diagonal lift of a uniformly bounded family `T j : E j →L[ℝ] F j` to
`lp E 1 →L[ℝ] lp F 1`. -/
noncomputable def diagLpOneCLM {J : Type*} {E F : J → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
    (T : ∀ j : J, E j →L[ℝ] F j) (C : ℝ) (_hC : 0 ≤ C) (hT : ∀ j : J, ‖T j‖ ≤ C) :
    ↥(lp E 1) →L[ℝ] ↥(lp F 1) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun j ↦ T j (x j), (memℓp_diagLpOne T C hT x).1⟩
      map_add' := fun x₁ x₂ ↦ lp.ext <| funext fun j ↦ by
        change T j ((x₁ + x₂) j) = T j (x₁ j) + T j (x₂ j)
        rw [lp_add_apply, map_add]
      map_smul' := fun c x ↦ lp.ext <| funext fun j ↦ by
        change T j ((c • x) j) = c • T j (x j)
        rw [lp_smul_apply, map_smul] }
    C
    (fun x ↦ by
      have hx_sum : HasSum (fun j : J ↦ ‖x j‖) ‖x‖ := by
        simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) x
      have hy_sum : HasSum (fun j : J ↦ ‖T j (x j)‖)
          ‖(⟨fun j ↦ T j (x j), (memℓp_diagLpOne T C hT x).1⟩ : ↥(lp F 1))‖ := by
        simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal)
          (⟨fun j ↦ T j (x j), (memℓp_diagLpOne T C hT x).1⟩ : ↥(lp F 1))
      exact hasSum_le_of_le hy_sum (hx_sum.mul_left C) (memℓp_diagLpOne T C hT x).2.2)

/-- Coordinate evaluation of `diagLpOneCLM`. -/
@[simp, grind =]
theorem diagLpOneCLM_apply {J : Type*} {E F : J → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
    (T : ∀ j : J, E j →L[ℝ] F j) (C : ℝ) (hC : 0 ≤ C) (hT : ∀ j : J, ‖T j‖ ≤ C)
    (x : ↥(lp E 1)) (j : J) :
    diagLpOneCLM T C hC hT x j = T j (x j) := by rfl

/-- Norm bound `‖diagLpOneCLM T C hC hT‖ ≤ C`. -/
theorem norm_diagLpOneCLM_le {J : Type*} {E F : J → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
    (T : ∀ j : J, E j →L[ℝ] F j) (C : ℝ) (hC : 0 ≤ C) (hT : ∀ j : J, ‖T j‖ ≤ C) :
    ‖diagLpOneCLM T C hC hT‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ by
    have hx_sum : HasSum (fun j : J ↦ ‖x j‖) ‖x‖ := by
      simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) x
    have hy_sum : HasSum (fun j : J ↦ ‖T j (x j)‖) ‖diagLpOneCLM T C hC hT x‖ := by
      simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal)
        (diagLpOneCLM T C hC hT x)
    exact hasSum_le_of_le hy_sum (hx_sum.mul_left C) (memℓp_diagLpOne T C hT x).2.2

private lemma memLp_mulL1 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {m : α → ℝ} (hm_meas : AEStronglyMeasurable m μ) {C : ℝ}
    (hm_bdd : ∀ᵐ a ∂μ, |m a| ≤ C) (f : ↥(MeasureTheory.Lp ℝ 1 μ)) :
    MemLp (fun a ↦ m a * f a) 1 μ :=
  MemLp.mono' ((Lp.memLp f).norm.const_mul C) (hm_meas.mul (Lp.aestronglyMeasurable f))
    (hm_bdd.mono fun a ha ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ha (abs_nonneg _))

/-- Bounded scalar multiplier on `MeasureTheory.Lp ℝ 1 μ`. -/
noncomputable def mulL1CLM {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (m : α → ℝ) (hm_meas : AEStronglyMeasurable m μ) (C : ℝ) (_hC : 0 ≤ C)
    (hm_bdd : ∀ᵐ a ∂μ, |m a| ≤ C) :
    ↥(MeasureTheory.Lp ℝ 1 μ) →L[ℝ] ↥(MeasureTheory.Lp ℝ 1 μ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_mulL1 hm_meas hm_bdd f).toLp (fun a ↦ m a * f a)
      map_add' := fun f₁ f₂ ↦ Lp.ext_iff.mpr <| by
        filter_upwards [(memLp_mulL1 hm_meas hm_bdd (f₁ + f₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_mulL1 hm_meas hm_bdd f₁).toLp _)
            ((memLp_mulL1 hm_meas hm_bdd f₂).toLp _),
          (memLp_mulL1 hm_meas hm_bdd f₁).coeFn_toLp,
          (memLp_mulL1 hm_meas hm_bdd f₂).coeFn_toLp, Lp.coeFn_add f₁ f₂]
          with a h12 hadd h1 h2 hf
        rw [h12, hadd, Pi.add_apply, h1, h2, hf, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ Lp.ext_iff.mpr <| by
        simp only [RingHom.id_apply]
        filter_upwards [(memLp_mulL1 hm_meas hm_bdd (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mulL1 hm_meas hm_bdd f).toLp _),
          (memLp_mulL1 hm_meas hm_bdd f).coeFn_toLp, Lp.coeFn_smul c f] with a hcf hsm h1 hf
        rw [hcf, hsm, Pi.smul_apply, h1, hf, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    C
    (fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def,
        eLpNorm_one_eq_lintegral_eNorm (memLp_mulL1 hm_meas hm_bdd f).aestronglyMeasurable,
        ← integral_norm_eq_lintegral_eNorm (memLp_mulL1 hm_meas hm_bdd f).aestronglyMeasurable,
        eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
        ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f), ← integral_const_mul]
      exact integral_mono_ae (memLp_one_iff_integrable.mp (memLp_mulL1 hm_meas hm_bdd f)).norm
        ((L1.integrable_coeFn f).norm.const_mul C)
        (hm_bdd.mono fun a ha ↦ by
          dsimp only; rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)))

/-- Almost-everywhere evaluation of `mulL1CLM`. -/
theorem mulL1CLM_coeFn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (m : α → ℝ) (hm_meas : AEStronglyMeasurable m μ) (C : ℝ) (hC : 0 ≤ C)
    (hm_bdd : ∀ᵐ a ∂μ, |m a| ≤ C) (f : ↥(MeasureTheory.Lp ℝ 1 μ)) :
    (mulL1CLM m hm_meas C hC hm_bdd f : α → ℝ) =ᵐ[μ] fun a ↦ m a * f a :=
  (memLp_mulL1 hm_meas hm_bdd f).coeFn_toLp

/-- Operator-norm bound `‖mulL1CLM m hm_meas C hC hm_bdd‖ ≤ C`. -/
theorem norm_mulL1CLM_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (m : α → ℝ) (hm_meas : AEStronglyMeasurable m μ) (C : ℝ) (hC : 0 ≤ C)
    (hm_bdd : ∀ᵐ a ∂μ, |m a| ≤ C) :
    ‖mulL1CLM m hm_meas C hC hm_bdd‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun f ↦ by
    change ‖(memLp_mulL1 hm_meas hm_bdd f).toLp (fun a ↦ m a * f a)‖ ≤ C * ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def,
      eLpNorm_one_eq_lintegral_eNorm (memLp_mulL1 hm_meas hm_bdd f).aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm (memLp_mulL1 hm_meas hm_bdd f).aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
      ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f), ← integral_const_mul]
    exact integral_mono_ae (memLp_one_iff_integrable.mp (memLp_mulL1 hm_meas hm_bdd f)).norm
      ((L1.integrable_coeFn f).norm.const_mul C)
      (hm_bdd.mono fun a ha ↦ by
        dsimp only; rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ha (norm_nonneg _))

private lemma memLp_liftSndMulL1 {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ : Measure α} {μ₂ : Measure β} [IsFiniteMeasure μ₁]
    {K : α × β → ℝ} (hK_meas : AEStronglyMeasurable K (μ₁.prod μ₂)) {M : ℝ}
    (hK_bdd : ∀ᵐ p ∂(μ₁.prod μ₂), |K p| ≤ M) (w : ↥(MeasureTheory.Lp ℝ 1 μ₂)) :
    MemLp (fun p : α × β ↦ K p * w p.2) 1 (μ₁.prod μ₂) :=
  MemLp.mono'
    (memLp_one_iff_integrable.mpr ((integrable_const M).mul_prod (L1.integrable_coeFn w).norm))
    (hK_meas.mul (Lp.aestronglyMeasurable w).comp_snd)
    (hK_bdd.mono fun p hp ↦ by
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (w p.2)]
      exact mul_le_mul_of_nonneg_right hp (norm_nonneg _))

/-- Weighted second-factor lift `w ↦ ((x, v) ↦ K(x, v) * w(v))` from `L¹(μ₂)` to
`L¹(μ₁.prod μ₂)`. -/
noncomputable def liftSndMulL1CLM {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ : Measure α} {μ₂ : Measure β} [IsFiniteMeasure μ₁] [SFinite μ₂]
    (K : α × β → ℝ) (hK_meas : AEStronglyMeasurable K (μ₁.prod μ₂))
    (M : ℝ) (_hM : 0 ≤ M) (hK_bdd : ∀ᵐ p ∂(μ₁.prod μ₂), |K p| ≤ M) :
    ↥(MeasureTheory.Lp ℝ 1 μ₂) →L[ℝ] ↥(MeasureTheory.Lp ℝ 1 (μ₁.prod μ₂)) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ (memLp_liftSndMulL1 hK_meas hK_bdd w).toLp (fun p ↦ K p * w p.2)
      map_add' := fun w₁ w₂ ↦ Lp.ext_iff.mpr <| by
        filter_upwards [(memLp_liftSndMulL1 hK_meas hK_bdd (w₁ + w₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_liftSndMulL1 hK_meas hK_bdd w₁).toLp _)
            ((memLp_liftSndMulL1 hK_meas hK_bdd w₂).toLp _),
          (memLp_liftSndMulL1 hK_meas hK_bdd w₁).coeFn_toLp,
          (memLp_liftSndMulL1 hK_meas hK_bdd w₂).coeFn_toLp,
          MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
            (Lp.coeFn_add w₁ w₂)] with p h12 hadd h1 h2 hw
        rw [h12, hadd, Pi.add_apply, h1, h2, hw, Pi.add_apply, mul_add]
      map_smul' := fun c w ↦ Lp.ext_iff.mpr <| by
        simp only [RingHom.id_apply]
        filter_upwards [(memLp_liftSndMulL1 hK_meas hK_bdd (c • w)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_liftSndMulL1 hK_meas hK_bdd w).toLp _),
          (memLp_liftSndMulL1 hK_meas hK_bdd w).coeFn_toLp,
          MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
            (Lp.coeFn_smul c w)] with p hcw hsm h1 hw
        rw [hcw, hsm, Pi.smul_apply, h1, hw, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    (μ₁.real Set.univ * M)
    (fun w ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def,
        eLpNorm_one_eq_lintegral_eNorm (memLp_liftSndMulL1 hK_meas hK_bdd w).aestronglyMeasurable,
        ← integral_norm_eq_lintegral_eNorm
          (memLp_liftSndMulL1 hK_meas hK_bdd w).aestronglyMeasurable]
      calc ∫ p, ‖K p * w p.2‖ ∂(μ₁.prod μ₂)
          ≤ ∫ p, M * ‖w p.2‖ ∂(μ₁.prod μ₂) :=
            integral_mono_ae (memLp_one_iff_integrable.mp
              (memLp_liftSndMulL1 hK_meas hK_bdd w)).norm
              ((integrable_const M).mul_prod (L1.integrable_coeFn w).norm)
              (hK_bdd.mono fun p hp ↦ by
                dsimp only; rw [norm_mul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_right hp (norm_nonneg _))
        _ = (∫ _, M ∂μ₁) * ∫ v, ‖w v‖ ∂μ₂ :=
            integral_prod_mul (fun _ : α ↦ M) (fun v : β ↦ ‖w v‖)
        _ = (μ₁.real Set.univ * M) * ‖w‖ := by
            rw [integral_const, smul_eq_mul,
              integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable w),
              ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable w), ← Lp.norm_def])

/-- Almost-everywhere evaluation of `liftSndMulL1CLM`. -/
theorem liftSndMulL1CLM_coeFn {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ : Measure α} {μ₂ : Measure β} [IsFiniteMeasure μ₁] [SFinite μ₂]
    (K : α × β → ℝ) (hK_meas : AEStronglyMeasurable K (μ₁.prod μ₂))
    (M : ℝ) (hM : 0 ≤ M) (hK_bdd : ∀ᵐ p ∂(μ₁.prod μ₂), |K p| ≤ M)
    (w : ↥(MeasureTheory.Lp ℝ 1 μ₂)) :
    (liftSndMulL1CLM K hK_meas M hM hK_bdd w : α × β → ℝ) =ᵐ[μ₁.prod μ₂] fun p ↦ K p * w p.2 :=
  (memLp_liftSndMulL1 hK_meas hK_bdd w).coeFn_toLp

/-- Operator-norm bound `‖liftSndMulL1CLM ...‖ ≤ μ₁.real Set.univ * M`. -/
theorem norm_liftSndMulL1CLM_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ : Measure α} {μ₂ : Measure β} [IsFiniteMeasure μ₁] [SFinite μ₂]
    (K : α × β → ℝ) (hK_meas : AEStronglyMeasurable K (μ₁.prod μ₂))
    (M : ℝ) (hM : 0 ≤ M) (hK_bdd : ∀ᵐ p ∂(μ₁.prod μ₂), |K p| ≤ M) :
    ‖liftSndMulL1CLM K hK_meas M hM hK_bdd‖ ≤ μ₁.real Set.univ * M :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg ENNReal.toReal_nonneg hM) fun w ↦ by
    change ‖(memLp_liftSndMulL1 hK_meas hK_bdd w).toLp (fun p ↦ K p * w p.2)‖ ≤ _
    rw [Lp.norm_toLp, Lp.norm_def,
      eLpNorm_one_eq_lintegral_eNorm (memLp_liftSndMulL1 hK_meas hK_bdd w).aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm
        (memLp_liftSndMulL1 hK_meas hK_bdd w).aestronglyMeasurable]
    calc ∫ p, ‖K p * w p.2‖ ∂(μ₁.prod μ₂)
        ≤ ∫ p, M * ‖w p.2‖ ∂(μ₁.prod μ₂) :=
          integral_mono_ae (memLp_one_iff_integrable.mp
            (memLp_liftSndMulL1 hK_meas hK_bdd w)).norm
            ((integrable_const M).mul_prod (L1.integrable_coeFn w).norm)
            (hK_bdd.mono fun p hp ↦ by
              dsimp only; rw [norm_mul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right hp (norm_nonneg _))
      _ = (∫ _, M ∂μ₁) * ∫ v, ‖w v‖ ∂μ₂ :=
          integral_prod_mul (fun _ : α ↦ M) (fun v : β ↦ ‖w v‖)
      _ = (μ₁.real Set.univ * M) * ‖w‖ := by
          rw [integral_const, smul_eq_mul,
            integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable w),
            ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable w), ← Lp.norm_def]

/-- Restricted Lebesgue measure on `[vmin, vmax]`. -/
abbrev velocityMeasure (vmin vmax : ℝ) : Measure ℝ :=
  volume.restrict (Set.Icc vmin vmax)

/-- Definitional unfolding of `velocityMeasure`. -/
theorem velocityMeasure_def (vmin vmax : ℝ) :
    velocityMeasure vmin vmax = volume.restrict (Set.Icc vmin vmax) := by rfl

/-- Product Lebesgue measure on `[vmin, vmax] × [vmin, vmax]`. -/
abbrev velocityPairMeasure (vmin vmax : ℝ) : Measure (ℝ × ℝ) :=
  (velocityMeasure vmin vmax).prod (velocityMeasure vmin vmax)

/-- Velocity distribution space $V := L^1(v_{\min}, v_{\max})$. -/
abbrev VelocitySpace (vmin vmax : ℝ) : Type :=
  ↥(MeasureTheory.Lp ℝ 1 (velocityMeasure vmin vmax))

/-- Junction flux space $\bm{\ell}(V) := \ell^1(J; V)$ with norm $\sum_{j \in J} \|g_j\|_V$. -/
abbrev JunctionSpace (J : Type*) (vmin vmax : ℝ) :=
  ↥(lp (fun _ : J ↦ VelocitySpace vmin vmax) 1)

/-- Phase-space product measure on $\Omega_j = (0, l_j) \times [v_{\min}, v_{\max}]$. -/
abbrev edgeMeasure (lj vmin vmax : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ioo 0 lj)).prod (velocityMeasure vmin vmax)

/-- Definitional unfolding of `edgeMeasure`. -/
theorem edgeMeasure_def (lj vmin vmax : ℝ) :
    edgeMeasure lj vmin vmax =
      (volume.restrict (Set.Ioo 0 lj)).prod (volume.restrict (Set.Icc vmin vmax)) := by rfl

/-- Edge state space $X^{\mathsf{e}} := \ell^1_{j \in J} L^1(\Omega_j)$. -/
abbrev EdgeSpace (J : Type*) (l : J → ℝ) (vmin vmax : ℝ) :=
  ↥(lp (fun j : J ↦ ↥(MeasureTheory.Lp ℝ 1 (edgeMeasure (l j) vmin vmax))) 1)

/-- Delay phase-space product measure on $\Theta_j = (-r_j, 0) \times [v_{\min}, v_{\max}]$. -/
abbrev historyMeasure (rj vmin vmax : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ioo (-rj) 0)).prod (velocityMeasure vmin vmax)

/-- Definitional unfolding of `historyMeasure`. -/
theorem historyMeasure_def (rj vmin vmax : ℝ) :
    historyMeasure rj vmin vmax =
      (volume.restrict (Set.Ioo (-rj) 0)).prod (volume.restrict (Set.Icc vmin vmax)) := by rfl

/-- History space $X^o := \ell^1_{j \in J} L^1(\Theta_j)$. -/
abbrev HistorySpace (J : Type*) (r : J → ℝ) (vmin vmax : ℝ) :=
  ↥(lp (fun j : J ↦ ↥(MeasureTheory.Lp ℝ 1 (historyMeasure (r j) vmin vmax))) 1)

/-- Augmented network state space $X := X^{\mathsf{e}} \times X^o$ with $L^1$ product norm. -/
abbrev NetworkStateSpace (J : Type*) (l r : J → ℝ) (vmin vmax : ℝ) :=
  WithLp 1 (EdgeSpace J l vmin vmax × HistorySpace J r vmin vmax)

/-- Network boundary space $Y := \bm{\ell}(V) \times \bm{\ell}(V)$ with $L^1$ product norm. -/
abbrev NetworkBoundarySpace (J : Type*) (vmin vmax : ℝ) :=
  WithLp 1 (JunctionSpace J vmin vmax × JunctionSpace J vmin vmax)

/-! ### 2. Network Parameters, Coefficient & Delay-Measure Assumptions, and Routing Operator -/

/-- Standing coefficient assumptions on absorption rates `q` and velocity scattering kernels `β`. -/
structure KineticCoeffAssumptions {J : Type*} (l : J → ℝ) (vmin vmax : ℝ)
    (q : J → ℝ × ℝ → ℝ) (β : J → ℝ × ℝ → ℝ) : Prop where
  q_measurable : ∀ j : J, AEStronglyMeasurable (q j) (edgeMeasure (l j) vmin vmax)
  q_bounded : ∃ γ₁ γ₂ : ℝ, ∀ j : J,
    ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax), γ₁ ≤ q j p ∧ q j p ≤ γ₂
  β_measurable : ∀ j : J, AEStronglyMeasurable (β j) (velocityPairMeasure vmin vmax)
  β_nonneg : ∀ j : J, ∀ᵐ p ∂(velocityPairMeasure vmin vmax), 0 ≤ β j p
  β_memLp_top : ∀ j : J, MemLp (β j) ⊤ (velocityPairMeasure vmin vmax)

/-- Under `KineticCoeffAssumptions`, every `q j` belongs to $L^\infty(\Omega_j)$. -/
theorem KineticCoeffAssumptions.q_memLp_top {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    {q : J → ℝ × ℝ → ℝ} {β : J → ℝ × ℝ → ℝ}
    (h : KineticCoeffAssumptions l vmin vmax q β) (j : J) :
    MemLp (q j) ⊤ (edgeMeasure (l j) vmin vmax) := by
  obtain ⟨γ₁, γ₂, hγ⟩ := h.q_bounded
  refine memLp_top_of_bound (h.q_measurable j) (max |γ₁| |γ₂|) ?_
  filter_upwards [hγ j] with p hp
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [le_abs_self (-γ₁), abs_neg γ₁, le_max_left |γ₁| |γ₂|],
    by linarith [le_abs_self γ₂, le_max_right |γ₁| |γ₂|]⟩

/-- Standing bounded-variation and left-continuity assumptions on $\eta_j : [-r_j, 0] \to
\mathcal{L}(V)$. -/
structure DelayMeasureAssumptions {J : Type*} (r : J → ℝ) (vmin vmax : ℝ)
    (η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)) : Prop where
  bv : ∀ j : J, BoundedVariationOn (η j) (Set.Icc (-(r j)) 0)
  left_continuous : ∀ j : J, ∀ θ₀ ∈ Set.Ioc (-(r j)) 0,
    ContinuousWithinAt (η j) (Set.Iio θ₀) θ₀

/-- Positivity of the Stieltjes operator-valued measures $d\eta_j$: `η j` is operator-monotone on
`[-r j, 0]`. -/
def IsPositiveStieltjesFamily {J : Type*} {vmin vmax : ℝ}
    (η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)) (r : J → ℝ) : Prop :=
  ∀ (j : J) (θ₁ θ₂ : ℝ), -(r j) ≤ θ₁ → θ₁ ≤ θ₂ → θ₂ ≤ 0 →
    ∀ w : VelocitySpace vmin vmax, 0 ≤ w → 0 ≤ (η j θ₂ - η j θ₁) w

/-- Definitional unfolding of `IsPositiveStieltjesFamily`. -/
theorem isPositiveStieltjesFamily_def {J : Type*} {vmin vmax : ℝ}
    (η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)) (r : J → ℝ) :
    IsPositiveStieltjesFamily η r =
      (∀ (j : J) (θ₁ θ₂ : ℝ), -(r j) ≤ θ₁ → θ₁ ≤ θ₂ → θ₂ ≤ 0 →
        ∀ w : VelocitySpace vmin vmax, 0 ≤ w → 0 ≤ (η j θ₂ - η j θ₁) w) := by rfl

/-- Extension of `η j` from `[-r j, 0]` to `ℝ` by clamping constantly outside `[-r j, 0]`. -/
noncomputable def clampedEta {J : Type*} {vmin vmax : ℝ}
    (η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax))
    (r : J → ℝ) (j : J) (θ : ℝ) :
    VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax :=
  η j (max (-(r j)) (min 0 θ))

/-- Definitional unfolding of `clampedEta`. -/
theorem clampedEta_def {J : Type*} {vmin vmax : ℝ}
    (η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax))
    (r : J → ℝ) (j : J) (θ : ℝ) :
    clampedEta η r j θ = η j (max (-(r j)) (min 0 θ)) := by rfl

/-- On `[-r j, 0]`, `clampedEta η r j` agrees with `η j`. -/
@[simp, grind =]
theorem clampedEta_of_mem_Icc {J : Type*} {vmin vmax : ℝ}
    (η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax))
    (r : J → ℝ) (j : J) {θ : ℝ} (hθ : θ ∈ Set.Icc (-(r j)) 0) :
    clampedEta η r j θ = η j θ := by
  rw [clampedEta_def, min_eq_right hθ.2, max_eq_right hθ.1]

/-- Below `-r j`, `clampedEta η r j` equals `η j (-r j)`. -/
theorem clampedEta_of_le {J : Type*} {vmin vmax : ℝ}
    (η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax))
    {r : J → ℝ} {j : J} (hr : 0 ≤ r j) {θ : ℝ} (hθ : θ ≤ -(r j)) :
    clampedEta η r j θ = η j (-(r j)) := by
  rw [clampedEta_def, min_eq_right (by linarith), max_eq_left hθ]

/-- Above `0`, `clampedEta η r j` equals `η j 0`. -/
theorem clampedEta_of_nonneg {J : Type*} {vmin vmax : ℝ}
    (η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax))
    {r : J → ℝ} {j : J} (hr : 0 ≤ r j) {θ : ℝ} (hθ : 0 ≤ θ) :
    clampedEta η r j θ = η j 0 := by
  rw [clampedEta_def, min_eq_left hθ, max_eq_right (by linarith)]

/-- Total variation of `clampedEta η r j` on `ℝ` equals the variation of `η j` on `[-r j, 0]`. -/
theorem eVariationOn_clampedEta_univ {J : Type*} {vmin vmax : ℝ}
    (η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax))
    {r : J → ℝ} {j : J} (hr : 0 ≤ r j) :
    eVariationOn (clampedEta η r j) Set.univ = eVariationOn (η j) (Set.Icc (-(r j)) 0) := by
  refine le_antisymm ?_ ?_
  · simp only [eVariationOn, iSup_le_iff, Prod.forall, Subtype.forall]
    rintro n u ⟨hu, -⟩
    let v : ℕ → ℝ := fun k ↦ max (-(r j)) (min 0 (u k))
    have hv_mono : Monotone v := fun _ _ hab ↦ max_le_max_left _ (min_le_min_left _ (hu hab))
    have hv_mem : ∀ k : ℕ, v k ∈ Set.Icc (-(r j)) 0 := fun _ ↦
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    exact eVariationOn.sum_le hv_mono hv_mem
  · calc eVariationOn (η j) (Set.Icc (-(r j)) 0)
        = eVariationOn (clampedEta η r j) (Set.Icc (-(r j)) 0) :=
          eVariationOn.congr (fun _ hθ ↦ (clampedEta_of_mem_Icc η r j hθ).symm)
      _ ≤ eVariationOn (clampedEta η r j) Set.univ := eVariationOn.mono _ (subset_univ _)

/-- `clampedEta η r j` has bounded variation on `Set.univ`. -/
theorem boundedVariationOn_clampedEta_univ {J : Type*} {vmin vmax : ℝ}
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    {r : J → ℝ} {j : J} (hr : 0 ≤ r j) (hbv : BoundedVariationOn (η j) (Set.Icc (-(r j)) 0)) :
    BoundedVariationOn (clampedEta η r j) Set.univ := by
  rw [BoundedVariationOn, eVariationOn_clampedEta_univ η hr]
  exact hbv

/-- Under `DelayMeasureAssumptions` and `0 < r j`, `clampedEta η r j` is left-continuous on `ℝ`. -/
theorem leftLim_clampedEta {J : Type*} {vmin vmax : ℝ}
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    {r : J → ℝ} (hr : ∀ j : J, 0 < r j) (hη : DelayMeasureAssumptions r vmin vmax η)
    (j : J) (θ₀ : ℝ) :
    Function.leftLim (clampedEta η r j) θ₀ = clampedEta η r j θ₀ := by
  have hr0 : 0 ≤ r j := (hr j).le
  have : (𝓝[<] θ₀).NeBot := nhdsLT_neBot θ₀
  apply leftLim_eq_of_tendsto
  rcases le_or_gt θ₀ (-(r j)) with hle | hgt
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ (hθ : θ < θ₀)
    rw [clampedEta_of_le η hr0 hle, clampedEta_of_le η hr0 (hθ.le.trans hle)]
  · rcases le_or_gt θ₀ 0 with hle0 | hgt0
    · rw [clampedEta_of_mem_Icc η r j ⟨hgt.le, hle0⟩]
      refine (hη.left_continuous j θ₀ ⟨hgt, hle0⟩).tendsto.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hgt] with θ hθ
      exact (clampedEta_of_mem_Icc η r j ⟨hθ.1.le, hθ.2.le.trans hle0⟩).symm
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hgt0] with θ hθ
      rw [clampedEta_of_nonneg η hr0 hgt0.le, clampedEta_of_nonneg η hr0 hθ.1.le]

/-- Right limit of `clampedEta η r j` at `0` equals `η j 0`. -/
theorem rightLim_clampedEta_zero {J : Type*} {vmin vmax : ℝ}
    (η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax))
    {r : J → ℝ} {j : J} (hr : 0 ≤ r j) :
    Function.rightLim (clampedEta η r j) 0 = η j 0 := by
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot (0 : ℝ)
  apply rightLim_eq_of_tendsto
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
  exact (clampedEta_of_nonneg η hr hθ.le).symm

/-- Operator-valued Stieltjes vector measure $d\eta_j$ on `ℝ` associated with `clampedEta η r j`. -/
noncomputable def delayVectorMeasure {J : Type*} {vmin vmax : ℝ}
    (η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax))
    (r : J → ℝ) (j : J) :
    VectorMeasure ℝ (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax) :=
  @dite _ (0 ≤ r j ∧ BoundedVariationOn (η j) (Set.Icc (-(r j)) 0)) (Classical.propDecidable _)
    (fun h ↦ (boundedVariationOn_clampedEta_univ h.1 h.2).vectorMeasure)
    (fun _ ↦ 0)

/-- Identification of `delayVectorMeasure η r j` with `BoundedVariationOn.vectorMeasure`. -/
theorem delayVectorMeasure_eq_vectorMeasure {J : Type*} {vmin vmax : ℝ}
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    {r : J → ℝ} {j : J} (hr : 0 ≤ r j) (hbv : BoundedVariationOn (η j) (Set.Icc (-(r j)) 0)) :
    delayVectorMeasure η r j = (boundedVariationOn_clampedEta_univ hr hbv).vectorMeasure := by
  rw [delayVectorMeasure, dite_eq_left ⟨hr, hbv⟩]

scoped instance instIsFiniteMeasureVariationDelayVectorMeasure {J : Type*} {vmin vmax : ℝ}
    (η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax))
    (r : J → ℝ) (j : J) :
    IsFiniteMeasure (delayVectorMeasure η r j).variation := by
  by_cases h : 0 ≤ r j ∧ BoundedVariationOn (η j) (Set.Icc (-(r j)) 0)
  · rw [delayVectorMeasure_eq_vectorMeasure h.1 h.2]; infer_instance
  · have h0 : delayVectorMeasure η r j = 0 := by simp [delayVectorMeasure, h]
    rw [h0, VectorMeasure.variation_zero]; infer_instance

/-- Total-variation bound `(delayVectorMeasure η r j).variation univ ≤ eVariationOn (η j) ...`. -/
theorem variation_delayVectorMeasure_univ_le {J : Type*} {vmin vmax : ℝ}
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    {r : J → ℝ} {j : J} (hr : 0 ≤ r j)
    (hbv : BoundedVariationOn (η j) (Set.Icc (-(r j)) 0)) :
    (delayVectorMeasure η r j).variation Set.univ ≤
      eVariationOn (η j) (Set.Icc (-(r j)) 0) := by
  rw [delayVectorMeasure_eq_vectorMeasure hr hbv]
  exact ((boundedVariationOn_clampedEta_univ hr hbv).variation_vectorMeasure_univ_le).trans_eq
    (eVariationOn_clampedEta_univ η hr)

/-- Evaluation of `delayVectorMeasure η r j` on `[a, 0]` (`a ∈ [-r j, 0]`). -/
theorem delayVectorMeasure_Icc_zero {J : Type*} {vmin vmax : ℝ}
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    {r : J → ℝ} (hr : ∀ j : J, 0 < r j) (hη : DelayMeasureAssumptions r vmin vmax η)
    (j : J) {a : ℝ} (ha : a ∈ Set.Icc (-(r j)) 0) :
    delayVectorMeasure η r j (Set.Icc a 0) = η j 0 - η j a := by
  rw [delayVectorMeasure_eq_vectorMeasure (hr j).le (hη.bv j),
    BoundedVariationOn.vectorMeasure_Icc _ ha.2, rightLim_clampedEta_zero η (hr j).le,
    leftLim_clampedEta hr hη j a, clampedEta_of_mem_Icc η r j ha]

/-- Evaluation of `delayVectorMeasure η r j` on `[a, b)` (`-r j ≤ a ≤ b ≤ 0`). -/
theorem delayVectorMeasure_Ico {J : Type*} {vmin vmax : ℝ}
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    {r : J → ℝ} (hr : ∀ j : J, 0 < r j) (hη : DelayMeasureAssumptions r vmin vmax η)
    (j : J) {a b : ℝ} (ha : -(r j) ≤ a) (hab : a ≤ b) (hb : b ≤ 0) :
    delayVectorMeasure η r j (Set.Ico a b) = η j b - η j a := by
  rw [delayVectorMeasure_eq_vectorMeasure (hr j).le (hη.bv j),
    BoundedVariationOn.vectorMeasure_Ico _ hab, leftLim_clampedEta hr hη j b,
    leftLim_clampedEta hr hη j a, clampedEta_of_mem_Icc η r j ⟨ha.trans hab, hb⟩,
    clampedEta_of_mem_Icc η r j ⟨ha, hab.trans hb⟩]

/-- Minimum edge length $\underline{l} := \inf_{j \in J} l_j$. -/
noncomputable def lInf {J : Type*} (l : J → ℝ) : ℝ := ⨅ j : J, l j

/-- Maximum edge length $\bar{l} := \sup_{j \in J} l_j$. -/
noncomputable def lSup {J : Type*} (l : J → ℝ) : ℝ := ⨆ j : J, l j

/-- Maximum delay $\bar{r} := \sup_{j \in J} r_j$. -/
noncomputable def rSup {J : Type*} (r : J → ℝ) : ℝ := ⨆ j : J, r j

/-- Uniform essential supremum $\bar{\beta} := \sup_{j \in J} \|\beta_j\|_{L^\infty}$. -/
noncomputable def betaSup {J : Type*} (vmin vmax : ℝ) (β : J → ℝ × ℝ → ℝ) : ℝ :=
  ⨆ j : J, (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal

/-- Uniform variation bound $\overline{\mathrm{Var}} := \sup_{j \in J} \mathrm{Var}(\eta_j)$. -/
noncomputable def varSup {J : Type*} {vmin vmax : ℝ}
    (η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)) (r : J → ℝ) : ℝ :=
  ⨆ j : J, (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal

/-- Definitional unfolding of `lInf`. -/
theorem lInf_def {J : Type*} (l : J → ℝ) : lInf l = ⨅ j : J, l j := by rfl
/-- Definitional unfolding of `lSup`. -/
theorem lSup_def {J : Type*} (l : J → ℝ) : lSup l = ⨆ j : J, l j := by rfl
/-- Definitional unfolding of `rSup`. -/
theorem rSup_def {J : Type*} (r : J → ℝ) : rSup r = ⨆ j : J, r j := by rfl
/-- Definitional unfolding of `betaSup`. -/
theorem betaSup_def {J : Type*} (vmin vmax : ℝ) (β : J → ℝ × ℝ → ℝ) :
    betaSup vmin vmax β =
      ⨆ j : J, (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal := by rfl
/-- Definitional unfolding of `varSup`. -/
theorem varSup_def {J : Type*} {vmin vmax : ℝ}
    (η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)) (r : J → ℝ) :
    varSup η r = ⨆ j : J, (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal := by rfl

/-- `lInf l ≤ l j` when `0 ≤ l`. -/
theorem lInf_le {J : Type*} {l : J → ℝ} (hl : ∀ j : J, 0 ≤ l j) (j : J) : lInf l ≤ l j :=
  ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact hl k⟩ j

/-- `l j ≤ lSup l` when `l` is bounded above. -/
theorem le_lSup {J : Type*} {l : J → ℝ} (hbdd : BddAbove (Set.range l)) (j : J) :
    l j ≤ lSup l := le_ciSup hbdd j

/-- `r j ≤ rSup r` when `r` is bounded above. -/
theorem le_rSup {J : Type*} {r : J → ℝ} (hbdd : BddAbove (Set.range r)) (j : J) :
    r j ≤ rSup r := le_ciSup hbdd j

/-- `‖β j‖_∞ ≤ betaSup vmin vmax β`. -/
theorem le_betaSup {J : Type*} {vmin vmax : ℝ} {β : J → ℝ × ℝ → ℝ}
    (hbdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal)) (j : J) :
    (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal ≤ betaSup vmin vmax β :=
  le_ciSup hbdd j

/-- `Var(η j) ≤ varSup η r`. -/
theorem le_varSup {J : Type*} {vmin vmax : ℝ}
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)} {r : J → ℝ}
    (hbdd : BddAbove (Set.range fun j : J ↦ (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    (j : J) :
    (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal ≤ varSup η r :=
  le_ciSup hbdd j

/-- Column-$\ell^1$ boundedness condition on a routing matrix $M : J \to J \to \mathbb{R}$. -/
def HasColumnL1Bound {J : Type*} (M : J → J → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ j : J, Summable (fun i : J ↦ |M i j|) ∧ (∑' i : J, |M i j|) ≤ C

/-- Definitional unfolding of `HasColumnL1Bound`. -/
theorem hasColumnL1Bound_def {J : Type*} (M : J → J → ℝ) :
    HasColumnL1Bound M =
      (∃ C : ℝ, 0 ≤ C ∧
        ∀ j : J, Summable (fun i : J ↦ |M i j|) ∧ (∑' i : J, |M i j|) ≤ C) := by rfl

/-- Column-$\ell^1$ supremum $\sup_{j \in J} \sum_{i \in J} |M_{ij}|$. -/
noncomputable def colNormSup {J : Type*} (M : J → J → ℝ) : ℝ :=
  ⨆ j : J, ∑' i : J, |M i j|

/-- Definitional unfolding of `colNormSup`. -/
theorem colNormSup_def {J : Type*} (M : J → J → ℝ) :
    colNormSup M = ⨆ j : J, ∑' i : J, |M i j| := by rfl

/-- Nonnegativity `0 ≤ colNormSup M`. -/
theorem colNormSup_nonneg {J : Type*} (M : J → J → ℝ) (hM : HasColumnL1Bound M) :
    0 ≤ colNormSup M := by
  rcases isEmpty_or_nonempty J with _ | hJ
  · simp [colNormSup]
  · obtain ⟨C, _, hC⟩ := hM
    exact le_trans (tsum_nonneg fun i ↦ abs_nonneg (M i hJ.some))
      (le_ciSup ⟨C, by rintro _ ⟨j, rfl⟩; exact (hC j).2⟩ hJ.some)

private lemma summable_routing_row {J : Type*} {vmin vmax : ℝ} {M : J → J → ℝ}
    (hM : HasColumnL1Bound M) (g : JunctionSpace J vmin vmax) (i : J) :
    Summable (fun j : J ↦ M i j • g j) := by
  obtain ⟨C, _, hC⟩ := hM
  have hg : Summable (fun j : J ↦ ‖g j‖) := by
    simpa [ENNReal.toReal_one] using (lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) g).summable
  refine Summable.of_norm_bounded (hg.mul_left C) fun j ↦ ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (((hC j).1.le_tsum i fun k _ ↦ abs_nonneg (M k j)).trans (hC j).2) (norm_nonneg (g j))

private lemma memℓp_routing {J : Type*} {vmin vmax : ℝ} {M : J → J → ℝ}
    (hM : HasColumnL1Bound M) (g : JunctionSpace J vmin vmax) :
    Memℓp (fun i : J ↦ ∑' j : J, M i j • g j) 1 ∧
      (∑' i : J, ‖∑' j : J, M i j • g j‖) ≤ colNormSup M * ‖g‖ := by
  rcases isEmpty_or_nonempty J with _ | _
  · refine ⟨memℓp_gen (by simp), ?_⟩
    have hg0 : g = 0 := Subsingleton.elim g 0
    subst hg0; simp
  have hM' : HasColumnL1Bound M := hM
  obtain ⟨C, _, hC⟩ := hM
  have hbdd_col : BddAbove (Set.range fun j : J ↦ ∑' i : J, |M i j|) :=
    ⟨C, by rintro _ ⟨j, rfl⟩; exact (hC j).2⟩
  have hcol_le : ∀ j : J, (∑' i : J, |M i j|) ≤ colNormSup M := fun j ↦ le_ciSup hbdd_col j
  have hg_sum : HasSum (fun j : J ↦ ‖g j‖) ‖g‖ := by
    simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) g
  have hfin : ∀ s : Finset J,
      (∑ i ∈ s, ‖∑' j : J, M i j • g j‖) ≤ colNormSup M * ‖g‖ := fun s ↦ by
    have hrow_sum : ∀ i ∈ s, Summable (fun j : J ↦ |M i j| * ‖g j‖) := fun i _ ↦
      Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _))
        (fun j ↦ mul_le_mul_of_nonneg_right
          (((hC j).1.le_tsum i fun k _ ↦ abs_nonneg (M k j)).trans (hC j).2) (norm_nonneg _))
        (hg_sum.summable.mul_left C)
    have h1 : (∑ i ∈ s, ‖∑' j : J, M i j • g j‖) ≤
        ∑' j : J, (∑ i ∈ s, |M i j|) * ‖g j‖ := by
      calc ∑ i ∈ s, ‖∑' j : J, M i j • g j‖
          ≤ ∑ i ∈ s, ∑' j : J, (|M i j| * ‖g j‖) := Finset.sum_le_sum fun i _ ↦ by
              have hs : Summable (fun j : J ↦ M i j • g j) := summable_routing_row hM' g i
              have hsn : Summable (fun j : J ↦ ‖M i j • g j‖) :=
                Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
                  (fun j ↦ by
                    rw [norm_smul, Real.norm_eq_abs]
                    exact mul_le_mul_of_nonneg_right
                      (((hC j).1.le_tsum i fun k _ ↦ abs_nonneg (M k j)).trans (hC j).2)
                      (norm_nonneg _))
                  (hg_sum.summable.mul_left C)
              exact (le_of_tendsto_of_tendsto hs.hasSum.norm hsn.hasSum
                (Eventually.of_forall fun t : Finset J ↦ norm_sum_le t _)).trans_eq
                (tsum_congr fun j ↦ by rw [norm_smul, Real.norm_eq_abs])
        _ = ∑' j : J, (∑ i ∈ s, |M i j|) * ‖g j‖ := by
            rw [← Summable.tsum_finsetSum hrow_sum]
            exact tsum_congr fun j ↦ (Finset.sum_mul _ _ _).symm
    have h2_sum : Summable (fun j : J ↦ (∑ i ∈ s, |M i j|) * ‖g j‖) :=
      Summable.of_nonneg_of_le
        (fun _ ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg _))
        (fun j ↦ mul_le_mul_of_nonneg_right
          ((Summable.sum_le_tsum s (fun _ _ ↦ abs_nonneg _) (hC j).1).trans (hcol_le j))
          (norm_nonneg _))
        (hg_sum.summable.mul_left (colNormSup M))
    exact h1.trans (hasSum_le_of_le h2_sum.hasSum (hg_sum.mul_left (colNormSup M)) fun j ↦
      mul_le_mul_of_nonneg_right
        ((Summable.sum_le_tsum s (fun _ _ ↦ abs_nonneg _) (hC j).1).trans (hcol_le j))
        (norm_nonneg _))
  have hsum : Summable (fun i : J ↦ ‖∑' j : J, M i j • g j‖) :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin
  exact ⟨memℓp_gen (by simpa [ENNReal.toReal_one] using hsum),
    Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) hfin⟩

/-- Bounded routing operator $M : \bm{\ell}(V) \toL[\mathbb{R}] \bm{\ell}(V)$ mapping
$g \mapsto (\sum_{j \in J} M_{ij} g_j)_{i \in J}$. -/
noncomputable def routingCLM {J : Type*} (vmin vmax : ℝ) (M : J → J → ℝ)
    (hM : HasColumnL1Bound M) :
    JunctionSpace J vmin vmax →L[ℝ] JunctionSpace J vmin vmax :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ⟨fun i ↦ ∑' j : J, M i j • g j, (memℓp_routing hM g).1⟩
      map_add' := fun g₁ g₂ ↦ lp.ext <| funext fun i ↦ by
        change (∑' j : J, M i j • (g₁ + g₂) j) =
          (∑' j : J, M i j • g₁ j) + (∑' j : J, M i j • g₂ j)
        have hadd : (fun j : J ↦ M i j • (g₁ + g₂) j) =
            fun j : J ↦ M i j • g₁ j + M i j • g₂ j := funext fun j ↦ by
          rw [lp_add_apply, smul_add]
        rw [hadd]
        exact (summable_routing_row hM g₁ i).tsum_add (summable_routing_row hM g₂ i)
      map_smul' := fun c g ↦ lp.ext <| funext fun i ↦ by
        change (∑' j : J, M i j • (c • g) j) = c • (∑' j : J, M i j • g j)
        have hsm : (fun j : J ↦ M i j • (c • g) j) =
            fun j : J ↦ c • (M i j • g j) := funext fun j ↦ by
          rw [lp_smul_apply, smul_comm]
        rw [hsm]
        exact (summable_routing_row hM g i).tsum_const_smul c }
    (colNormSup M)
    (fun g ↦ by
      have hmem := memℓp_routing hM g
      have hnorm : ‖(⟨fun i ↦ ∑' j : J, M i j • g j, hmem.1⟩ : JunctionSpace J vmin vmax)‖ =
          ∑' i : J, ‖∑' j : J, M i j • g j‖ := by
        simpa [ENNReal.toReal_one] using (lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal)
          (⟨fun i ↦ ∑' j : J, M i j • g j, hmem.1⟩ : JunctionSpace J vmin vmax)).tsum_eq.symm
      exact hnorm.trans_le hmem.2)

/-- Coordinate evaluation of `routingCLM`. -/
@[simp, grind =]
theorem routingCLM_apply {J : Type*} (vmin vmax : ℝ) (M : J → J → ℝ)
    (hM : HasColumnL1Bound M) (g : JunctionSpace J vmin vmax) (i : J) :
    routingCLM vmin vmax M hM g i = ∑' j : J, M i j • g j := by rfl

/-- Column-$\ell^1$ upper bound `‖routingCLM vmin vmax M hM‖ ≤ colNormSup M`. -/
theorem norm_routingCLM_le {J : Type*} (vmin vmax : ℝ) (M : J → J → ℝ)
    (hM : HasColumnL1Bound M) :
    ‖routingCLM vmin vmax M hM‖ ≤ colNormSup M :=
  LinearMap.mkContinuous_norm_le _ (colNormSup_nonneg M hM) _

/-- Exact operator-norm identity `‖routingCLM vmin vmax M hM‖ = colNormSup M` when `[Nonempty J]`
and `vmin < vmax`. -/
theorem norm_routingCLM_eq {J : Type*} [Nonempty J] {vmin vmax : ℝ} (hv : vmin < vmax)
    (M : J → J → ℝ) (hM : HasColumnL1Bound M) :
    ‖routingCLM vmin vmax M hM‖ = colNormSup M := by
  classical
  refine le_antisymm (norm_routingCLM_le vmin vmax M hM) ?_
  have hlen : 0 < vmax - vmin := sub_pos.mpr hv
  let c : ℝ := (vmax - vmin)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hlen
  have hmem_w : MemLp (fun _ : ℝ ↦ c) 1 (velocityMeasure vmin vmax) := memLp_const c
  let w₀ : VelocitySpace vmin vmax := hmem_w.toLp (fun _ ↦ c)
  have hw₀_norm : ‖w₀‖ = 1 := by
    rw [Lp.norm_toLp, eLpNorm_one_eq_lintegral_eNorm hmem_w.aestronglyMeasurable]
    simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
      ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs, abs_of_pos hc_pos,
      ENNReal.toReal_ofReal hlen.le]
    exact inv_mul_cancel₀ hlen.ne'
  refine ciSup_le fun j₀ ↦ ?_
  let g₀ : JunctionSpace J vmin vmax :=
    lp.single (E := fun _ : J ↦ VelocitySpace vmin vmax) 1 j₀ w₀
  have hg₀_norm : ‖g₀‖ = 1 := by simp [g₀, hw₀_norm]
  have happ : ∀ i : J, routingCLM vmin vmax M hM g₀ i = M i j₀ • w₀ := fun i ↦ by
    rw [routingCLM_apply, tsum_eq_single j₀]
    · change M i j₀ • g₀ j₀ = M i j₀ • w₀; simp [g₀]
    · intro j hj
      have hne : g₀ j = 0 :=
        lp.single_apply_ne (E := fun _ : J ↦ VelocitySpace vmin vmax) 1 j₀ w₀ hj
      rw [hne, smul_zero]
  have hsum : HasSum (fun i : J ↦ |M i j₀|) ‖routingCLM vmin vmax M hM g₀‖ := by
    have hs := lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) (routingCLM vmin vmax M hM g₀)
    simpa only [ENNReal.toReal_one, Real.rpow_one, happ, norm_smul, Real.norm_eq_abs, hw₀_norm,
      mul_one] using hs
  calc (∑' i : J, |M i j₀|)
      = ‖routingCLM vmin vmax M hM g₀‖ := hsum.tsum_eq
    _ ≤ ‖routingCLM vmin vmax M hM‖ * ‖g₀‖ := (routingCLM vmin vmax M hM).le_opNorm g₀
    _ = ‖routingCLM vmin vmax M hM‖ := by rw [hg₀_norm, mul_one]

/-- Positivity of `routingCLM` when `0 ≤ M i j` for all `i, j`. -/
theorem routingCLM_nonneg {J : Type*} {vmin vmax : ℝ} {M : J → J → ℝ}
    (hM : HasColumnL1Bound M) (hpos : ∀ i j : J, 0 ≤ M i j)
    {g : JunctionSpace J vmin vmax} (hg : 0 ≤ g) :
    0 ≤ routingCLM vmin vmax M hM g := by
  rw [lp.nonneg_iff] at hg ⊢
  intro i
  rw [routingCLM_apply]
  exact isClosed_nonneg.mem_of_tendsto (summable_routing_row hM g i).hasSum
    (Eventually.of_forall fun s : Finset J ↦
      Finset.sum_nonneg (N := VelocitySpace vmin vmax) fun j _ ↦ smul_nonneg (hpos i j) (hg j))

/-! ### 3. Inverse-Velocity Multiplier `invVelCLM` and Flux-Scattering Operator `fluxScatterCLM` -/

/-- Inverse-velocity multiplication operator `(M_{1/v} w)(v) = v⁻¹ * w(v)` on `VelocitySpace`. -/
noncomputable def invVelCLM {vmin vmax : ℝ} (hvmin : 0 < vmin) (_hv : vmin ≤ vmax) :
    VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax :=
  mulL1CLM (fun v : ℝ ↦ v⁻¹)
    (ContinuousOn.aestronglyMeasurable
      (continuousOn_id.inv₀ fun _ hv_in ↦ (hvmin.trans_le hv_in.1).ne') measurableSet_Icc)
    vmin⁻¹ (inv_nonneg.mpr hvmin.le)
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hv_in ↦ by
      rw [abs_of_pos (inv_pos.mpr (hvmin.trans_le hv_in.1))]
      exact inv_anti₀ hvmin hv_in.1)

/-- Almost-everywhere evaluation of `invVelCLM`. -/
theorem invVelCLM_coeFn {vmin vmax : ℝ} (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (w : VelocitySpace vmin vmax) :
    (invVelCLM hvmin hv w : ℝ → ℝ) =ᵐ[velocityMeasure vmin vmax] fun v ↦ v⁻¹ * w v :=
  mulL1CLM_coeFn _ _ _ _ _ w

/-- Operator-norm bound `‖invVelCLM hvmin hv‖ ≤ vmin⁻¹`. -/
theorem norm_invVelCLM_le {vmin vmax : ℝ} (hvmin : 0 < vmin) (hv : vmin ≤ vmax) :
    ‖invVelCLM hvmin hv‖ ≤ vmin⁻¹ :=
  norm_mulL1CLM_le _ _ _ _ _

/-- Positivity of `invVelCLM`. -/
theorem invVelCLM_nonneg {vmin vmax : ℝ} (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    {w : VelocitySpace vmin vmax} (hw : 0 ≤ w) :
    0 ≤ invVelCLM hvmin hv w := by
  rw [← Lp.coeFn_nonneg] at hw ⊢
  filter_upwards [invVelCLM_coeFn hvmin hv w, hw, ae_restrict_mem measurableSet_Icc]
    with v hv_eq hwv hv_in
  rw [hv_eq, Pi.zero_apply]
  exact mul_nonneg (inv_nonneg.mpr (hvmin.le.trans hv_in.1)) hwv

/-- Product integrability of `p ↦ β_j(p) * (p.2 * w(p.2))` on `velocityPairMeasure`. -/
lemma integrable_fluxScatter_prod {vmin vmax : ℝ} (hvmin : 0 < vmin) (_hv : vmin ≤ vmax)
    {βj : ℝ × ℝ → ℝ} (hβj : MemLp βj ⊤ (velocityPairMeasure vmin vmax))
    (w : VelocitySpace vmin vmax) :
    (∀ᵐ p ∂(velocityPairMeasure vmin vmax),
        |βj p| ≤ (eLpNorm βj ⊤ (velocityPairMeasure vmin vmax)).toReal) ∧
      Integrable (fun p : ℝ × ℝ ↦ βj p * (p.2 * w p.2))
        (velocityPairMeasure vmin vmax) := by
  let B := (eLpNorm βj ⊤ (velocityPairMeasure vmin vmax)).toReal
  have hβ_ae : ∀ᵐ p ∂(velocityPairMeasure vmin vmax), |βj p| ≤ B := by
    filter_upwards [ae_le_eLpNormEssSup (f := βj) (μ := velocityPairMeasure vmin vmax)] with p hp
    have htop : eLpNormEssSup βj (velocityPairMeasure vmin vmax) < ⊤ := by
      have h1 := hβj.eLpNorm_lt_top
      rwa [eLpNorm_exponent_top hβj.aestronglyMeasurable] at h1
    have h1 := ENNReal.toReal_mono htop.ne hp
    rw [toReal_eNorm, Real.norm_eq_abs] at h1
    rwa [← eLpNorm_exponent_top hβj.aestronglyMeasurable] at h1
  refine ⟨hβ_ae, ((integrable_const (B * vmax)).mul_prod
    (L1.integrable_coeFn w).norm).mono' ?_ ?_⟩
  · exact hβj.aestronglyMeasurable.mul
      (continuous_snd.aestronglyMeasurable.mul (Lp.aestronglyMeasurable w).comp_snd)
  · filter_upwards [hβ_ae, MeasureTheory.QuasiMeasurePreserving.ae
      Measure.quasiMeasurePreserving_snd (ae_restrict_mem measurableSet_Icc)] with p hβp hpm
    have hp2_pos : 0 < p.2 := hvmin.trans_le hpm.1
    have hB_nn : 0 ≤ B := ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hp2_pos]
    calc |βj p| * (p.2 * |w p.2|)
        ≤ B * (vmax * |w p.2|) :=
          mul_le_mul hβp (mul_le_mul_of_nonneg_right hpm.2 (abs_nonneg _))
            (mul_nonneg hp2_pos.le (abs_nonneg _)) hB_nn
      _ = (B * vmax) * |w p.2| := by ring

private lemma memLp_fluxScatter {vmin vmax : ℝ} (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    {βj : ℝ × ℝ → ℝ} (hβj : MemLp βj ⊤ (velocityPairMeasure vmin vmax))
    (w : VelocitySpace vmin vmax) :
    MemLp (fun v ↦ ∫ v', βj (v, v') * (v' * w v') ∂(velocityMeasure vmin vmax)) 1
      (velocityMeasure vmin vmax) :=
  memLp_one_iff_integrable.mpr
    (integrable_fluxScatter_prod hvmin hv hβj w).2.integral_prod_left

private lemma norm_toLp_fluxScatter_le {vmin vmax : ℝ} (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    {βj : ℝ × ℝ → ℝ} (hβj : MemLp βj ⊤ (velocityPairMeasure vmin vmax))
    (w : VelocitySpace vmin vmax) :
    ‖(memLp_fluxScatter hvmin hv hβj w).toLp _‖ ≤
      (eLpNorm βj ⊤ (velocityPairMeasure vmin vmax)).toReal * vmax * (vmax - vmin) * ‖w‖ := by
  let μv := velocityMeasure vmin vmax
  let B_j := (eLpNorm (βj) ⊤ (velocityPairMeasure vmin vmax)).toReal
  obtain ⟨hβ_ae, hprod_int⟩ := integrable_fluxScatter_prod hvmin hv hβj w
  have h1_int : ∫ _ : ℝ, (1 : ℝ) ∂μv = vmax - vmin := by
    rw [integral_const, smul_eq_mul, mul_one, Measure.real_def,
      Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hv)]
  have hconst_int : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μv := integrable_const 1
  rw [Lp.norm_toLp, Lp.norm_def,
    eLpNorm_one_eq_lintegral_eNorm (memLp_fluxScatter hvmin hv hβj w).aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm (memLp_fluxScatter hvmin hv hβj w).aestronglyMeasurable]
  calc ∫ v, ‖∫ v', βj (v, v') * (v' * w v') ∂μv‖ ∂μv
      ≤ ∫ v, (∫ v', ‖βj (v, v') * (v' * w v')‖ ∂μv) ∂μv :=
        integral_mono_ae
          (memLp_one_iff_integrable.mp (memLp_fluxScatter hvmin hv hβj w)).norm
          hprod_int.integral_norm_prod_left
          (Eventually.of_forall fun _ ↦ norm_integral_le_integral_norm _)
    _ = ∫ p, ‖βj p * (p.2 * w p.2)‖ ∂(velocityPairMeasure vmin vmax) :=
        (integral_prod _ hprod_int.norm).symm
    _ ≤ ∫ p, ((1 : ℝ) * (B_j * vmax * ‖w p.2‖)) ∂(velocityPairMeasure vmin vmax) := by
        refine integral_mono_ae hprod_int.norm
          (hconst_int.mul_prod ((L1.integrable_coeFn w).norm.const_mul (B_j * vmax))) ?_
        filter_upwards [hβ_ae, MeasureTheory.QuasiMeasurePreserving.ae
          Measure.quasiMeasurePreserving_snd (ae_restrict_mem measurableSet_Icc)]
          with p hβp hpm
        have hp2_pos : 0 < p.2 := hvmin.trans_le hpm.1
        have hBj_nn : 0 ≤ B_j := ENNReal.toReal_nonneg
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hp2_pos]
        calc |βj p| * (p.2 * |w p.2|)
            ≤ B_j * (vmax * |w p.2|) := by gcongr; exact hpm.2
          _ = (1 : ℝ) * (B_j * vmax * |w p.2|) := by ring
    _ = (∫ _ : ℝ, (1 : ℝ) ∂μv) * ∫ v', B_j * vmax * ‖w v'‖ ∂μv :=
        integral_prod_mul (fun _ : ℝ ↦ (1 : ℝ)) (fun v' : ℝ ↦ B_j * vmax * ‖w v'‖)
    _ = (B_j * vmax * (vmax - vmin)) * ‖w‖ := by
        rw [h1_int, integral_const_mul,
          integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable w),
          ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable w), ← Lp.norm_def]
        ring

/-- Flux scattering operator `fluxScatterCLM hvmin hv hβ j : V →L[ℝ] V`, mapping
`w ↦ (v ↦ ∫ v', β_j(v, v') * v' * w(v') dv')`. -/
noncomputable def fluxScatterCLM {J : Type*} {vmin vmax : ℝ} (hvmin : 0 < vmin)
    (hv : vmin ≤ vmax) {β : J → ℝ × ℝ → ℝ}
    (hβ : ∀ j : J, MemLp (β j) ⊤ (velocityPairMeasure vmin vmax)) (j : J) :
    VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax :=
  let μv := velocityMeasure vmin vmax
  let B_j : ℝ := (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal
  LinearMap.mkContinuous
    { toFun := fun w ↦ (memLp_fluxScatter hvmin hv (hβ j) w).toLp _
      map_add' := fun w₁ w₂ ↦ Lp.ext_iff.mpr <| by
        filter_upwards [(memLp_fluxScatter hvmin hv (hβ j) (w₁ + w₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_fluxScatter hvmin hv (hβ j) w₁).toLp _)
            ((memLp_fluxScatter hvmin hv (hβ j) w₂).toLp _),
          (memLp_fluxScatter hvmin hv (hβ j) w₁).coeFn_toLp,
          (memLp_fluxScatter hvmin hv (hβ j) w₂).coeFn_toLp,
          (integrable_fluxScatter_prod hvmin hv (hβ j) w₁).2.prod_right_ae,
          (integrable_fluxScatter_prod hvmin hv (hβ j) w₂).2.prod_right_ae]
          with v h12 hadd h1 h2 hi1 hi2
        have hadd_fn : (fun v' ↦ β j (v, v') * (v' * (w₁ + w₂) v')) =ᵐ[μv]
            fun v' ↦ β j (v, v') * (v' * w₁ v') + β j (v, v') * (v' * w₂ v') :=
          (Lp.coeFn_add w₁ w₂).mono fun v' hv' ↦ by dsimp only; rw [hv', Pi.add_apply]; ring
        rw [h12, hadd, Pi.add_apply, h1, h2, integral_congr_ae hadd_fn, integral_add hi1 hi2]
      map_smul' := fun c w ↦ Lp.ext_iff.mpr <| by
        simp only [RingHom.id_apply]
        filter_upwards [(memLp_fluxScatter hvmin hv (hβ j) (c • w)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_fluxScatter hvmin hv (hβ j) w).toLp _),
          (memLp_fluxScatter hvmin hv (hβ j) w).coeFn_toLp] with v hcw hsm hw1
        have hsm_fn : (fun v' ↦ β j (v, v') * (v' * (c • w) v')) =ᵐ[μv]
            fun v' ↦ c * (β j (v, v') * (v' * w v')) :=
          (Lp.coeFn_smul c w).mono fun v' hv' ↦ by
            dsimp only; rw [hv', Pi.smul_apply, smul_eq_mul]; ring
        rw [hcw, hsm, Pi.smul_apply, hw1, smul_eq_mul, integral_congr_ae hsm_fn,
          integral_const_mul] }
    (B_j * vmax * (vmax - vmin))
    (fun w ↦ norm_toLp_fluxScatter_le hvmin hv (hβ j) w)

/-- Almost-everywhere evaluation of `fluxScatterCLM`. -/
theorem fluxScatterCLM_coeFn {J : Type*} {vmin vmax : ℝ} (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    {β : J → ℝ × ℝ → ℝ} (hβ : ∀ j : J, MemLp (β j) ⊤ (velocityPairMeasure vmin vmax))
    (j : J) (w : VelocitySpace vmin vmax) :
    (fluxScatterCLM hvmin hv hβ j w : ℝ → ℝ) =ᵐ[velocityMeasure vmin vmax]
      fun v ↦ ∫ v', β j (v, v') * (v' * w v') ∂(velocityMeasure vmin vmax) :=
  (memLp_fluxScatter hvmin hv (hβ j) w).coeFn_toLp

/-- General $L^\infty$ operator-norm bound on `fluxScatterCLM`. -/
theorem norm_fluxScatterCLM_le {J : Type*} {vmin vmax : ℝ} (hvmin : 0 < vmin)
    (hv : vmin ≤ vmax) {β : J → ℝ × ℝ → ℝ}
    (hβ : ∀ j : J, MemLp (β j) ⊤ (velocityPairMeasure vmin vmax))
    (hbdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal)) (j : J) :
    ‖fluxScatterCLM hvmin hv hβ j‖ ≤ betaSup vmin vmax β * vmax * (vmax - vmin) := by
  let B_j := (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal
  have h1 : ‖fluxScatterCLM hvmin hv hβ j‖ ≤ B_j * vmax * (vmax - vmin) :=
    ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (hvmin.le.trans hv)) (sub_nonneg.mpr hv))
      (fun w ↦ norm_toLp_fluxScatter_le hvmin hv (hβ j) w)
  have hlen : 0 ≤ vmax - vmin := sub_nonneg.mpr hv
  have hvmax : 0 ≤ vmax := hvmin.le.trans hv
  exact h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_betaSup hbdd j) hvmax) hlen)

/-- Positivity of `fluxScatterCLM` when `0 ≤ᵐ β j`. -/
theorem fluxScatterCLM_nonneg {J : Type*} {vmin vmax : ℝ} (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    {β : J → ℝ × ℝ → ℝ} (hβ : ∀ j : J, MemLp (β j) ⊤ (velocityPairMeasure vmin vmax))
    (hβ_nn : ∀ j : J, ∀ᵐ p ∂(velocityPairMeasure vmin vmax), 0 ≤ β j p)
    (j : J) {w : VelocitySpace vmin vmax} (hw : 0 ≤ w) :
    0 ≤ fluxScatterCLM hvmin hv hβ j w := by
  rw [← Lp.coeFn_nonneg] at hw ⊢
  filter_upwards [fluxScatterCLM_coeFn hvmin hv hβ j w, Measure.ae_ae_of_ae_prod (hβ_nn j)]
    with v hs hβv
  rw [hs, Pi.zero_apply]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hβv, hw, ae_restrict_mem measurableSet_Icc] with v' hβ' hw' hv'_in
  exact mul_nonneg hβ' (mul_nonneg (hvmin.le.trans hv'_in.1) hw')

/-- Under mass conservation `∫ v, β j (v, v') dv = 1` a.e. and `0 ≤ᵐ β j`,
`‖fluxScatterCLM ... j‖ ≤ vmax`. -/
theorem norm_fluxScatterCLM_le_of_mass_conservation {J : Type*} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    {β : J → ℝ × ℝ → ℝ} (hβ : ∀ j : J, MemLp (β j) ⊤ (velocityPairMeasure vmin vmax))
    (hβ_nn : ∀ j : J, ∀ᵐ p ∂(velocityPairMeasure vmin vmax), 0 ≤ β j p) (j : J)
    (hmass : ∀ᵐ v' ∂(velocityMeasure vmin vmax),
      (∫ v, β j (v, v') ∂(velocityMeasure vmin vmax)) = 1) :
    ‖fluxScatterCLM hvmin hv hβ j‖ ≤ vmax := by
  let μv := velocityMeasure vmin vmax
  refine opNorm_le_of_nonneg (fluxScatterCLM hvmin hv hβ j)
    (fun w hw ↦ fluxScatterCLM_nonneg hvmin hv hβ hβ_nn j hw)
    (hvmin.le.trans hv) fun w hw ↦ ?_
  obtain ⟨hβ_ae, hprod_int⟩ := integrable_fluxScatter_prod hvmin hv (hβ j) w
  have hsw_nn := (Lp.coeFn_nonneg _).mpr (fluxScatterCLM_nonneg hvmin hv hβ hβ_nn j hw)
  have hw_nn := (Lp.coeFn_nonneg _).mpr hw
  let B_j := (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal
  have hβw_int : Integrable (fun p : ℝ × ℝ ↦ vmax * β j p * w p.2)
      (velocityPairMeasure vmin vmax) :=
    (((integrable_const (vmax * B_j)).mul_prod (L1.integrable_coeFn w).norm)).mono'
      (((hβ j).aestronglyMeasurable.const_mul vmax).mul
        (Lp.aestronglyMeasurable w).comp_snd)
      (hβ_ae.mono fun p hβp ↦ by
        have hvmax_nn : 0 ≤ vmax := hvmin.le.trans hv
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hvmax_nn, ← Real.norm_eq_abs (w p.2)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβp hvmax_nn) (norm_nonneg _))
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
    ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
  calc ∫ v, ‖fluxScatterCLM hvmin hv hβ j w v‖ ∂μv
      = ∫ v, (∫ v', β j (v, v') * (v' * w v') ∂μv) ∂μv :=
        integral_congr_ae <| by
          filter_upwards [hsw_nn, fluxScatterCLM_coeFn hvmin hv hβ j w] with v hnn hs
          rw [Real.norm_eq_abs, abs_of_nonneg hnn, hs]
    _ = ∫ p, β j p * (p.2 * w p.2) ∂(velocityPairMeasure vmin vmax) :=
        (integral_prod _ hprod_int).symm
    _ ≤ ∫ p, vmax * β j p * w p.2 ∂(velocityPairMeasure vmin vmax) := by
        refine integral_mono_ae hprod_int hβw_int ?_
        filter_upwards [hβ_nn j, MeasureTheory.QuasiMeasurePreserving.ae
          Measure.quasiMeasurePreserving_snd hw_nn,
          MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
            (ae_restrict_mem measurableSet_Icc)] with p hβp hwp hpm
        calc β j p * (p.2 * w p.2)
            ≤ β j p * (vmax * w p.2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpm.2 hwp) hβp
          _ = vmax * β j p * w p.2 := by ring
    _ = ∫ v', (∫ v, (vmax * w v') * β j (v, v') ∂μv) ∂μv := by
        rw [integral_prod_symm _ hβw_int]
        exact integral_congr_ae (Eventually.of_forall fun v' ↦
          integral_congr_ae (Eventually.of_forall fun _ ↦ by ring))
    _ = vmax * ‖w‖ := by
        have h1 : (∫ v', (∫ v, (vmax * w v') * β j (v, v') ∂μv) ∂μv) =
            ∫ v', vmax * w v' ∂μv :=
          integral_congr_ae (hmass.mono fun v' hm ↦ by
            have h2 : (∫ v, (vmax * w v') * β j (v, v') ∂μv) =
                (vmax * w v') * ∫ v, β j (v, v') ∂μv :=
              integral_const_mul _ _
            dsimp only
            rw [h2, hm, mul_one])
        rw [h1, integral_const_mul, Lp.norm_def,
          eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable w),
          ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable w)]
        congr 1
        exact integral_congr_ae (hw_nn.mono fun v' hv' ↦ by
          change w v' = ‖w v'‖
          rw [Real.norm_eq_abs, abs_of_nonneg hv'])

end Papers.arxiv_2604_11031

end
