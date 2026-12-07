module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, "Approximate Feedback
   Linearization for a Nonlinear Hyperbolic PDE Class -- Part I: Volterra Truncation",
   arXiv:2607.04361 (v1), https://arxiv.org/abs/2607.04361. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.Interval.Finset.Fin

/-!
# Spatial Norms, Ordered Simplices, and Symmetrization Identities

This module develops the spatial $L^\infty(0,1)$, $L^2(0,1)$, and $L^1(0,1)$ norms, the ordered
$n$-simplex domains $T_n(x) = \{\xi \in \mathbb{R}^n : 0 \le \xi_n \le \cdots \le \xi_1 \le x\}$,
simplex Lebesgue norms, full and partial permutation-symmetrization integral identities, simplex
Cauchy-Schwarz inequalities, the multilinear telescoping identity, and the binomial Cauchy-Schwarz
bound used in the Volterra truncation analysis.
-/

public section

open MeasureTheory Set Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_04361

/-! ## General $L^1$ and $L^2$ Integral Helpers -/

private theorem toReal_eLpNorm_one_eq_integral_abs {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : MemLp f 1 μ) :
    (eLpNorm f 1 μ).toReal = ∫ x, |f x| ∂μ := by
  have hint : Integrable f μ := memLp_one_iff_integrable.mp hf
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    hint.abs.aestronglyMeasurable, eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, Real.norm_eq_abs]

private theorem sq_toReal_eLpNorm_two_eq_integral_abs_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, |f x| ^ 2 ∂μ := by
  have hsq : MemLp (fun x ↦ |f x| ^ 2) 1 μ := by
    rw [memLp_one_iff_integrable]
    simpa [sq_abs] using hf.integrable_sq
  have habs : (∫ x, |f x| ^ 2 ∂μ) = ∫ x, |(|f x| ^ 2)| ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    exact (abs_of_nonneg (sq_nonneg _)).symm
  rw [habs, ← toReal_eLpNorm_one_eq_integral_abs hsq]
  have h1 : eLpNorm (fun x ↦ |f x| ^ 2) 1 μ = eLpNorm (fun x ↦ ‖f x‖ ^ (2 : ℝ)) 1 μ := by
    refine eLpNorm_congr_norm_ae hsq.aestronglyMeasurable ?_
      (Filter.Eventually.of_forall fun x ↦ ?_)
    · exact (hf.aestronglyMeasurable.norm.aemeasurable.pow_const (2 : ℝ)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_two,
        abs_of_nonneg (sq_nonneg |f x|)]
  rw [h1, eLpNorm_norm_rpow f hf.aestronglyMeasurable zero_lt_two]
  have h2 : (1 : ℝ≥0∞) * ENNReal.ofReal (2 : ℝ) = 2 := by simp
  rw [h2, ENNReal.rpow_two, ENNReal.toReal_pow]

/-! ## Spatial Measures and $L^\infty, L^2, L^1$ Norms on $[0, 1]$ -/

/-- Lebesgue measure restricted to the spatial interval $[0, x]$. -/
@[expose] noncomputable def intervalMeasure (x : ℝ) : Measure ℝ :=
  volume.restrict (Set.Icc 0 x)

theorem intervalMeasure_def (x : ℝ) :
    intervalMeasure x = volume.restrict (Set.Icc 0 x) := rfl

/-- Lebesgue measure restricted to the unit interval $[0, 1]$. -/
@[expose] noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Icc 0 1)

theorem unitIntervalMeasure_def :
    unitIntervalMeasure = volume.restrict (Set.Icc 0 1) := rfl

theorem unitIntervalMeasure_eq : unitIntervalMeasure = intervalMeasure 1 := rfl

instance (x : ℝ) : IsFiniteMeasure (intervalMeasure x) := by
  rw [intervalMeasure_def]
  have : Fact (volume (Set.Icc 0 x) < ⊤) := ⟨by simp [Real.volume_Icc]⟩
  infer_instance

instance : IsFiniteMeasure unitIntervalMeasure := by
  rw [unitIntervalMeasure_eq]
  infer_instance

theorem intervalMeasure_univ (x : ℝ) :
    intervalMeasure x Set.univ = ENNReal.ofReal x := by
  rw [intervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]

theorem unitIntervalMeasure_univ : unitIntervalMeasure Set.univ = 1 := by
  rw [unitIntervalMeasure_eq, intervalMeasure_univ 1, ENNReal.ofReal_one]

instance : IsProbabilityMeasure unitIntervalMeasure :=
  ⟨unitIntervalMeasure_univ⟩

/-- Membership of a spatial profile $u : \mathbb{R} \to \mathbb{R}$ in $L^\infty(0,1)$. -/
@[expose] def MemLinf01 (u : ℝ → ℝ) : Prop :=
  MemLp u ⊤ unitIntervalMeasure

theorem memLinf01_def (u : ℝ → ℝ) :
    MemLinf01 u ↔ MemLp u ⊤ unitIntervalMeasure := Iff.rfl

/-- Membership of a spatial profile $u : \mathbb{R} \to \mathbb{R}$ in $L^2(0,1)$. -/
@[expose] def MemL201 (u : ℝ → ℝ) : Prop :=
  MemLp u 2 unitIntervalMeasure

theorem memL201_def (u : ℝ → ℝ) :
    MemL201 u ↔ MemLp u 2 unitIntervalMeasure := Iff.rfl

/-- Membership of a spatial profile $u : \mathbb{R} \to \mathbb{R}$ in $L^1(0,1)$. -/
@[expose] def MemL101 (u : ℝ → ℝ) : Prop :=
  MemLp u 1 unitIntervalMeasure

theorem memL101_def (u : ℝ → ℝ) :
    MemL101 u ↔ MemLp u 1 unitIntervalMeasure := Iff.rfl

/-- The essential supremum norm $\|u\|_{L^\infty(0,1)}$ on $[0, 1]$. -/
@[expose] noncomputable def linfNorm (u : ℝ → ℝ) : ℝ :=
  (eLpNorm u ⊤ unitIntervalMeasure).toReal

theorem linfNorm_def (u : ℝ → ℝ) :
    linfNorm u = (eLpNorm u ⊤ unitIntervalMeasure).toReal := rfl

/-- The $L^2(0,1)$ norm $\|u\|_{L^2(0,1)}$ on $[0, 1]$. -/
@[expose] noncomputable def l2Norm (u : ℝ → ℝ) : ℝ :=
  (eLpNorm u 2 unitIntervalMeasure).toReal

theorem l2Norm_def (u : ℝ → ℝ) :
    l2Norm u = (eLpNorm u 2 unitIntervalMeasure).toReal := rfl

/-- The $L^1(0,1)$ norm $\|u\|_{L^1(0,1)}$ on $[0, 1]$. -/
@[expose] noncomputable def l1Norm (u : ℝ → ℝ) : ℝ :=
  (eLpNorm u 1 unitIntervalMeasure).toReal

theorem l1Norm_def (u : ℝ → ℝ) :
    l1Norm u = (eLpNorm u 1 unitIntervalMeasure).toReal := rfl

@[simp]
theorem memLinf01_zero : MemLinf01 0 := MemLp.zero

@[simp]
theorem memL201_zero : MemL201 0 := MemLp.zero

@[simp]
theorem memL101_zero : MemL101 0 := MemLp.zero

theorem memLinf01_const (c : ℝ) : MemLinf01 (fun _ ↦ c) := memLp_const c

theorem memL201_const (c : ℝ) : MemL201 (fun _ ↦ c) := memLp_const c

theorem memL101_const (c : ℝ) : MemL101 (fun _ ↦ c) := memLp_const c

theorem MemLinf01.neg {u : ℝ → ℝ} (hu : MemLinf01 u) : MemLinf01 (-u) :=
  MemLp.neg hu

theorem MemL201.neg {u : ℝ → ℝ} (hu : MemL201 u) : MemL201 (-u) :=
  MemLp.neg hu

theorem MemL101.neg {u : ℝ → ℝ} (hu : MemL101 u) : MemL101 (-u) :=
  MemLp.neg hu

theorem MemLinf01.add {u v : ℝ → ℝ} (hu : MemLinf01 u) (hv : MemLinf01 v) :
    MemLinf01 (u + v) :=
  MemLp.add hu hv

theorem MemL201.add {u v : ℝ → ℝ} (hu : MemL201 u) (hv : MemL201 v) :
    MemL201 (u + v) :=
  MemLp.add hu hv

theorem MemL101.add {u v : ℝ → ℝ} (hu : MemL101 u) (hv : MemL101 v) :
    MemL101 (u + v) :=
  MemLp.add hu hv

theorem MemLinf01.sub {u v : ℝ → ℝ} (hu : MemLinf01 u) (hv : MemLinf01 v) :
    MemLinf01 (u - v) :=
  MemLp.sub hu hv

theorem MemL201.sub {u v : ℝ → ℝ} (hu : MemL201 u) (hv : MemL201 v) :
    MemL201 (u - v) :=
  MemLp.sub hu hv

theorem MemL101.sub {u v : ℝ → ℝ} (hu : MemL101 u) (hv : MemL101 v) :
    MemL101 (u - v) :=
  MemLp.sub hu hv

theorem MemLinf01.const_smul {u : ℝ → ℝ} (hu : MemLinf01 u) (c : ℝ) :
    MemLinf01 (c • u) :=
  MemLp.const_smul hu c

theorem MemL201.const_smul {u : ℝ → ℝ} (hu : MemL201 u) (c : ℝ) :
    MemL201 (c • u) :=
  MemLp.const_smul hu c

theorem MemL101.const_smul {u : ℝ → ℝ} (hu : MemL101 u) (c : ℝ) :
    MemL101 (c • u) :=
  MemLp.const_smul hu c

@[simp]
theorem linfNorm_zero : linfNorm 0 = 0 := by
  simp [linfNorm]

@[simp]
theorem l2Norm_zero : l2Norm 0 = 0 := by
  simp [l2Norm]

@[simp]
theorem l1Norm_zero : l1Norm 0 = 0 := by
  simp [l1Norm]

@[simp]
theorem linfNorm_neg (u : ℝ → ℝ) : linfNorm (-u) = linfNorm u := by
  simp [linfNorm]

@[simp]
theorem l2Norm_neg (u : ℝ → ℝ) : l2Norm (-u) = l2Norm u := by
  simp [l2Norm]

@[simp]
theorem l1Norm_neg (u : ℝ → ℝ) : l1Norm (-u) = l1Norm u := by
  simp [l1Norm]

theorem linfNorm_sub_comm (u v : ℝ → ℝ) : linfNorm (u - v) = linfNorm (v - u) := by
  simp [linfNorm, eLpNorm_sub_comm]

theorem l2Norm_sub_comm (u v : ℝ → ℝ) : l2Norm (u - v) = l2Norm (v - u) := by
  simp [l2Norm, eLpNorm_sub_comm]

theorem l1Norm_sub_comm (u v : ℝ → ℝ) : l1Norm (u - v) = l1Norm (v - u) := by
  simp [l1Norm, eLpNorm_sub_comm]

@[simp]
theorem linfNorm_nonneg (u : ℝ → ℝ) : 0 ≤ linfNorm u :=
  ENNReal.toReal_nonneg

@[simp]
theorem l2Norm_nonneg (u : ℝ → ℝ) : 0 ≤ l2Norm u :=
  ENNReal.toReal_nonneg

@[simp]
theorem l1Norm_nonneg (u : ℝ → ℝ) : 0 ≤ l1Norm u :=
  ENNReal.toReal_nonneg

theorem linfNorm_add_le {u v : ℝ → ℝ} (hu : MemLinf01 u) (hv : MemLinf01 v) :
    linfNorm (u + v) ≤ linfNorm u + linfNorm v := by
  rw [linfNorm_def, linfNorm_def, linfNorm_def,
    ← ENNReal.toReal_add hu.eLpNorm_ne_top hv.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu.eLpNorm_ne_top, hv.eLpNorm_ne_top⟩)
    (eLpNorm_add_le le_top)

theorem linfNorm_sub_le {u v : ℝ → ℝ} (hu : MemLinf01 u) (hv : MemLinf01 v) :
    linfNorm (u - v) ≤ linfNorm u + linfNorm v := by
  simpa [sub_eq_add_neg] using linfNorm_add_le hu hv.neg

theorem l2Norm_add_le {u v : ℝ → ℝ} (hu : MemL201 u) (hv : MemL201 v) :
    l2Norm (u + v) ≤ l2Norm u + l2Norm v := by
  rw [l2Norm_def, l2Norm_def, l2Norm_def,
    ← ENNReal.toReal_add hu.eLpNorm_ne_top hv.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu.eLpNorm_ne_top, hv.eLpNorm_ne_top⟩)
    (eLpNorm_add_le one_le_two)

theorem l2Norm_sub_le {u v : ℝ → ℝ} (hu : MemL201 u) (hv : MemL201 v) :
    l2Norm (u - v) ≤ l2Norm u + l2Norm v := by
  simpa [sub_eq_add_neg] using l2Norm_add_le hu hv.neg

theorem l1Norm_add_le {u v : ℝ → ℝ} (hu : MemL101 u) (hv : MemL101 v) :
    l1Norm (u + v) ≤ l1Norm u + l1Norm v := by
  rw [l1Norm_def, l1Norm_def, l1Norm_def,
    ← ENNReal.toReal_add hu.eLpNorm_ne_top hv.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu.eLpNorm_ne_top, hv.eLpNorm_ne_top⟩)
    (eLpNorm_add_le le_rfl)

theorem l1Norm_sub_le {u v : ℝ → ℝ} (hu : MemL101 u) (hv : MemL101 v) :
    l1Norm (u - v) ≤ l1Norm u + l1Norm v := by
  simpa [sub_eq_add_neg] using l1Norm_add_le hu hv.neg

theorem linfNorm_smul (c : ℝ) (u : ℝ → ℝ) :
    linfNorm (c • u) = |c| * linfNorm u := by
  rw [linfNorm_def, linfNorm_def, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm,
    Real.norm_eq_abs]

theorem l2Norm_smul (c : ℝ) (u : ℝ → ℝ) :
    l2Norm (c • u) = |c| * l2Norm u := by
  rw [l2Norm_def, l2Norm_def, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm,
    Real.norm_eq_abs]

theorem l1Norm_smul (c : ℝ) (u : ℝ → ℝ) :
    l1Norm (c • u) = |c| * l1Norm u := by
  rw [l1Norm_def, l1Norm_def, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm,
    Real.norm_eq_abs]

theorem memL201_of_memLinf01 {u : ℝ → ℝ} (hu : MemLinf01 u) : MemL201 u :=
  hu.mono_exponent le_top

theorem memL101_of_memL201 {u : ℝ → ℝ} (hu : MemL201 u) : MemL101 u :=
  hu.mono_exponent one_le_two

theorem memL101_of_memLinf01 {u : ℝ → ℝ} (hu : MemLinf01 u) : MemL101 u :=
  hu.mono_exponent le_top

theorem l2Norm_le_linfNorm {u : ℝ → ℝ} (hu : MemLinf01 u) :
    l2Norm u ≤ linfNorm u :=
  ENNReal.toReal_mono hu.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le le_top)

theorem l1Norm_le_l2Norm {u : ℝ → ℝ} (hu : MemL201 u) :
    l1Norm u ≤ l2Norm u :=
  ENNReal.toReal_mono hu.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

theorem l1Norm_le_linfNorm {u : ℝ → ℝ} (hu : MemLinf01 u) :
    l1Norm u ≤ linfNorm u :=
  ENNReal.toReal_mono hu.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le le_top)

theorem ae_abs_le_linfNorm {u : ℝ → ℝ} (hu : MemLinf01 u) :
    ∀ᵐ s ∂unitIntervalMeasure, |u s| ≤ linfNorm u := by
  have h1 := ae_le_eLpNormEssSup (f := u) (μ := unitIntervalMeasure)
  filter_upwards [h1] with s hs
  rw [linfNorm_def, eLpNorm_exponent_top hu.aestronglyMeasurable]
  have hlt : eLpNormEssSup u unitIntervalMeasure ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hu.aestronglyMeasurable]
    exact hu.eLpNorm_ne_top
  rw [← Real.norm_eq_abs, ← toReal_eNorm]
  exact ENNReal.toReal_mono hlt hs

theorem linfNorm_le_of_ae_bound {u : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ᵐ s ∂unitIntervalMeasure, |u s| ≤ M) :
    linfNorm u ≤ M := by
  by_cases hu : AEStronglyMeasurable u unitIntervalMeasure
  · rw [linfNorm_def, eLpNorm_exponent_top hu]
    have h' : ∀ᵐ s ∂unitIntervalMeasure, ‖u s‖ ≤ M := by
      filter_upwards [h] with s hs
      rwa [Real.norm_eq_abs]
    have hle := eLpNormEssSup_le_of_ae_bound h'
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans (by rw [ENNReal.toReal_ofReal hM])
  · rw [linfNorm_def, eLpNorm_of_not_aestronglyMeasurable hu, ENNReal.toReal_top]
    exact hM

theorem linfNorm_le_of_forall_Icc {u : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ s ∈ Set.Icc 0 1, |u s| ≤ M) :
    linfNorm u ≤ M := by
  refine linfNorm_le_of_ae_bound hM ?_
  rw [unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall h

theorem memLinf01_of_forall_Icc {u : ℝ → ℝ} {M : ℝ}
    (hu : AEStronglyMeasurable u unitIntervalMeasure)
    (h : ∀ s ∈ Set.Icc 0 1, |u s| ≤ M) :
    MemLinf01 u := by
  refine memLp_top_of_bound hu M ?_
  rw [unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
  filter_upwards with s hs
  rw [Real.norm_eq_abs]
  exact h s hs

theorem l2Norm_le_of_forall_Icc {u : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hu : MemL201 u)
    (h : ∀ s ∈ Set.Icc 0 1, |u s| ≤ M) :
    l2Norm u ≤ M := by
  have hinf : MemLinf01 u := memLinf01_of_forall_Icc hu.aestronglyMeasurable h
  exact (l2Norm_le_linfNorm hinf).trans (linfNorm_le_of_forall_Icc hM h)

theorem l2Norm_sq_eq_integral {u : ℝ → ℝ} (hu : MemL201 u) :
    l2Norm u ^ 2 = ∫ s in Set.Icc 0 1, |u s| ^ 2 :=
  sq_toReal_eLpNorm_two_eq_integral_abs_sq hu

theorem l1Norm_eq_integral {u : ℝ → ℝ} (hu : MemL101 u) :
    l1Norm u = ∫ s in Set.Icc 0 1, |u s| :=
  toReal_eLpNorm_one_eq_integral_abs hu

theorem setIntegral_abs_sq_le_l2Norm_sq {u : ℝ → ℝ} (hu : MemL201 u)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    (∫ s in Set.Icc 0 x, |u s| ^ 2) ≤ l2Norm u ^ 2 := by
  rw [l2Norm_sq_eq_integral hu]
  have hint : IntegrableOn (fun s ↦ |u s| ^ 2) (Set.Icc 0 1) volume := by
    simpa [IntegrableOn, unitIntervalMeasure_def, sq_abs] using hu.integrable_sq
  refine setIntegral_mono_set hint (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
  exact Filter.Eventually.of_forall (Set.Icc_subset_Icc_right hx.2)

theorem setIntegral_abs_le_l1Norm {u : ℝ → ℝ} (hu : MemL101 u)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    (∫ s in Set.Icc 0 x, |u s|) ≤ l1Norm u := by
  rw [l1Norm_eq_integral hu]
  have hint : IntegrableOn (fun s ↦ |u s|) (Set.Icc 0 1) volume :=
    (memLp_one_iff_integrable.mp hu).abs
  refine setIntegral_mono_set hint (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
  exact Filter.Eventually.of_forall (Set.Icc_subset_Icc_right hx.2)

theorem setIntegral_abs_le_l2Norm {u : ℝ → ℝ} (hu : MemL201 u)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    (∫ s in Set.Icc 0 x, |u s|) ≤ l2Norm u :=
  (setIntegral_abs_le_l1Norm (memL101_of_memL201 hu) hx).trans (l1Norm_le_l2Norm hu)

/-! ## Ordered $n$-Simplex $T_n(x)$ and Simplex Lebesgue Norms -/

/-- The ordered $n$-simplex
$T_n(x) = \{\xi \in \mathbb{R}^n : 0 \le \xi_n \le \cdots \le \xi_1 \le x\}$.
In 0-indexed `Fin n`, `Antitone ξ` means `∀ ⦃i j⦄, i ≤ j → ξ j ≤ ξ i`. -/
@[expose] def simplex (n : ℕ) (x : ℝ) : Set (Fin n → ℝ) :=
  {ξ : Fin n → ℝ | (∀ i, ξ i ∈ Set.Icc 0 x) ∧ Antitone ξ}

theorem simplex_def (n : ℕ) (x : ℝ) :
    simplex n x = {ξ : Fin n → ℝ | (∀ i, ξ i ∈ Set.Icc 0 x) ∧ Antitone ξ} := rfl

@[simp]
theorem mem_simplex_iff {n : ℕ} {x : ℝ} {ξ : Fin n → ℝ} :
    ξ ∈ simplex n x ↔ (∀ i, ξ i ∈ Set.Icc 0 x) ∧ Antitone ξ := Iff.rfl

theorem simplex_subset_cube (n : ℕ) (x : ℝ) :
    simplex n x ⊆ Set.univ.pi (fun _ : Fin n ↦ Set.Icc 0 x) :=
  fun _ hξ i _ ↦ hξ.1 i

theorem simplex_mono (n : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    simplex n x ⊆ simplex n y :=
  fun _ hξ ↦ ⟨fun i ↦ Set.Icc_subset_Icc_right hxy (hξ.1 i), hξ.2⟩

theorem isClosed_simplex (n : ℕ) (x : ℝ) : IsClosed (simplex n x) := by
  have h1 : IsClosed {ξ : Fin n → ℝ | ∀ i, ξ i ∈ Set.Icc 0 x} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (continuous_apply i)
  have h2 : IsClosed {ξ : Fin n → ℝ | Antitone ξ} := by
    change IsClosed {ξ : Fin n → ℝ | ∀ i j : Fin n, i ≤ j → ξ j ≤ ξ i}
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun i ↦ ?_
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun j ↦ ?_
    exact isClosed_imp isOpen_const (isClosed_le (continuous_apply j) (continuous_apply i))
  exact h1.inter h2

theorem isCompact_simplex (n : ℕ) (x : ℝ) : IsCompact (simplex n x) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_simplex n x) (simplex_subset_cube n x)

theorem measurableSet_simplex (n : ℕ) (x : ℝ) : MeasurableSet (simplex n x) :=
  (isClosed_simplex n x).measurableSet

/-- Lebesgue measure restricted to the ordered $n$-simplex $T_n(x)$. -/
@[expose] noncomputable def simplexMeasure (n : ℕ) (x : ℝ) : Measure (Fin n → ℝ) :=
  volume.restrict (simplex n x)

theorem simplexMeasure_def (n : ℕ) (x : ℝ) :
    simplexMeasure n x = volume.restrict (simplex n x) := rfl

instance (n : ℕ) (x : ℝ) : IsFiniteMeasure (simplexMeasure n x) := by
  rw [simplexMeasure_def]
  have : Fact (volume (simplex n x) < ⊤) := ⟨(isCompact_simplex n x).measure_lt_top⟩
  infer_instance

/-- The $L^1(T_n(x))$ norm on the ordered $n$-simplex. -/
@[expose] noncomputable def simplexL1Norm (n : ℕ) (x : ℝ) (k : (Fin n → ℝ) → ℝ) : ℝ :=
  (eLpNorm k 1 (simplexMeasure n x)).toReal

theorem simplexL1Norm_def (n : ℕ) (x : ℝ) (k : (Fin n → ℝ) → ℝ) :
    simplexL1Norm n x k = (eLpNorm k 1 (simplexMeasure n x)).toReal := rfl

/-- The $L^2(T_n(x))$ norm on the ordered $n$-simplex. -/
@[expose] noncomputable def simplexL2Norm (n : ℕ) (x : ℝ) (k : (Fin n → ℝ) → ℝ) : ℝ :=
  (eLpNorm k 2 (simplexMeasure n x)).toReal

theorem simplexL2Norm_def (n : ℕ) (x : ℝ) (k : (Fin n → ℝ) → ℝ) :
    simplexL2Norm n x k = (eLpNorm k 2 (simplexMeasure n x)).toReal := rfl

/-- The $L^\infty(T_n(x))$ norm on the ordered $n$-simplex. -/
@[expose] noncomputable def simplexLinfNorm (n : ℕ) (x : ℝ) (k : (Fin n → ℝ) → ℝ) : ℝ :=
  (eLpNorm k ⊤ (simplexMeasure n x)).toReal

theorem simplexLinfNorm_def (n : ℕ) (x : ℝ) (k : (Fin n → ℝ) → ℝ) :
    simplexLinfNorm n x k = (eLpNorm k ⊤ (simplexMeasure n x)).toReal := rfl

@[simp]
theorem simplexL1Norm_nonneg (n : ℕ) (x : ℝ) (k : (Fin n → ℝ) → ℝ) :
    0 ≤ simplexL1Norm n x k := ENNReal.toReal_nonneg

@[simp]
theorem simplexL2Norm_nonneg (n : ℕ) (x : ℝ) (k : (Fin n → ℝ) → ℝ) :
    0 ≤ simplexL2Norm n x k := ENNReal.toReal_nonneg

@[simp]
theorem simplexLinfNorm_nonneg (n : ℕ) (x : ℝ) (k : (Fin n → ℝ) → ℝ) :
    0 ≤ simplexLinfNorm n x k := ENNReal.toReal_nonneg

theorem simplexL1Norm_eq_integral {n : ℕ} {x : ℝ} {k : (Fin n → ℝ) → ℝ}
    (hk : IntegrableOn k (simplex n x) volume) :
    simplexL1Norm n x k = ∫ ξ in simplex n x, |k ξ| :=
  toReal_eLpNorm_one_eq_integral_abs (memLp_one_iff_integrable.mpr hk)

theorem simplexL2Norm_sq_eq_integral {n : ℕ} {x : ℝ} {k : (Fin n → ℝ) → ℝ}
    (hk : MemLp k 2 (simplexMeasure n x)) :
    simplexL2Norm n x k ^ 2 = ∫ ξ in simplex n x, |k ξ| ^ 2 :=
  sq_toReal_eLpNorm_two_eq_integral_abs_sq hk

/-- The $n$-fold tensor product $u^{\otimes n}(\xi) = \prod_{i=1}^n u(\xi_i)$. -/
@[expose] def tensorProd (n : ℕ) (u : ℝ → ℝ) (ξ : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, u (ξ i)

theorem tensorProd_def (n : ℕ) (u : ℝ → ℝ) (ξ : Fin n → ℝ) :
    tensorProd n u ξ = ∏ i : Fin n, u (ξ i) := rfl

@[simp]
theorem tensorProd_apply (n : ℕ) (u : ℝ → ℝ) (ξ : Fin n → ℝ) :
    tensorProd n u ξ = ∏ i : Fin n, u (ξ i) := rfl

theorem tensorProd_zero_left (u : ℝ → ℝ) (ξ : Fin 0 → ℝ) :
    tensorProd 0 u ξ = 1 := rfl

theorem tensorProd_zero_fun {n : ℕ} (hn : 1 ≤ n) (ξ : Fin n → ℝ) :
    tensorProd n 0 ξ = 0 := by
  simp only [tensorProd, Pi.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) rfl

theorem abs_tensorProd (n : ℕ) (u : ℝ → ℝ) (ξ : Fin n → ℝ) :
    |tensorProd n u ξ| = ∏ i : Fin n, |u (ξ i)| :=
  Finset.abs_prod _ _

theorem abs_tensorProd_sq (n : ℕ) (u : ℝ → ℝ) (ξ : Fin n → ℝ) :
    |tensorProd n u ξ| ^ 2 = ∏ i : Fin n, |u (ξ i)| ^ 2 := by
  rw [abs_tensorProd, Finset.prod_pow]

theorem tensorProd_comp_perm (n : ℕ) (u : ℝ → ℝ) (σ : Equiv.Perm (Fin n)) (ξ : Fin n → ℝ) :
    tensorProd n u (ξ ∘ σ) = tensorProd n u ξ :=
  Equiv.prod_comp σ (fun i ↦ u (ξ i))

/-! ## Cube Product Integration -/

/-- The $n$-dimensional cube $[0, x]^n \subseteq \mathbb{R}^n$. -/
@[expose] def cube (n : ℕ) (x : ℝ) : Set (Fin n → ℝ) :=
  Set.univ.pi (fun _ : Fin n ↦ Set.Icc 0 x)

/-- Unfolding definition of `cube`. -/
theorem cube_def (n : ℕ) (x : ℝ) :
    cube n x = Set.univ.pi (fun _ : Fin n ↦ Set.Icc 0 x) := rfl

@[simp]
theorem mem_cube_iff {n : ℕ} {x : ℝ} {ξ : Fin n → ℝ} :
    ξ ∈ cube n x ↔ ∀ i, ξ i ∈ Set.Icc 0 x :=
  Set.mem_univ_pi

/-- The $n$-cube $[0, x]^n$ is measurable. -/
theorem measurableSet_cube (n : ℕ) (x : ℝ) : MeasurableSet (cube n x) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- Lebesgue measure restricted to the cube $[0, x]^n$ equals the product of the restricted
interval measures. -/
theorem volume_restrict_cube (n : ℕ) (x : ℝ) :
    volume.restrict (cube n x) = Measure.pi (fun _ : Fin n ↦ volume.restrict (Set.Icc 0 x)) := by
  rw [cube_def, volume_pi, Measure.restrict_pi_pi]

/-- The Lebesgue measure of the cube $[0, x]^n$ for $x \ge 0$ is $x^n$. -/
theorem volume_cube {n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    volume (cube n x) = ENNReal.ofReal (x ^ n) := by
  rw [cube_def, volume_pi_pi, Real.volume_Icc, sub_zero, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.ofReal_pow hx]

/-- A product of coordinatewise integrable functions on $[0, x]$ is integrable on $[0, x]^n$. -/
theorem integrableOn_prod_cube {n : ℕ} {x : ℝ} {g : Fin n → ℝ → ℝ}
    (hg : ∀ i, IntegrableOn (g i) (Set.Icc 0 x) volume) :
    IntegrableOn (fun ξ : Fin n → ℝ ↦ ∏ i : Fin n, g i (ξ i)) (cube n x) volume := by
  rw [IntegrableOn, volume_restrict_cube]
  exact Integrable.fintype_prod hg

/-- Fubini product integration identity on the $n$-dimensional cube $[0, x]^n$. -/
theorem integral_prod_over_cube (n : ℕ) (x : ℝ) (g : Fin n → ℝ → ℝ) :
    (∫ ξ in cube n x, ∏ i : Fin n, g i (ξ i)) = ∏ i : Fin n, ∫ s in Set.Icc 0 x, g i s := by
  rw [volume_restrict_cube, MeasureTheory.integral_fintype_prod_eq_prod]

/-! ## Permutation Symmetrization and Volume of the Ordered Simplex -/

private theorem volume_hyperplane_eq_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    volume {ξ : Fin n → ℝ | ξ i = ξ j} = 0 := by
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j
  have hset : {ξ : Fin n → ℝ | ξ i = ξ j} = (LinearMap.ker L : Set (Fin n → ℝ)) := by
    ext ξ
    simp [L, sub_eq_zero]
  rw [hset]
  refine Measure.addHaar_submodule volume (LinearMap.ker L) ?_
  intro htop
  have hmem : (Pi.single i (1 : ℝ) : Fin n → ℝ) ∈ LinearMap.ker L := by
    rw [htop]
    trivial
  rw [LinearMap.mem_ker] at hmem
  have hval : L (Pi.single i (1 : ℝ)) = 1 := by
    simp [L, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm]
  linarith

private theorem volume_not_injective_eq_zero (n : ℕ) :
    volume {ξ : Fin n → ℝ | ¬ Function.Injective ξ} = 0 := by
  have hsub : {ξ : Fin n → ℝ | ¬ Function.Injective ξ} ⊆
      ⋃ i : Fin n, ⋃ j ∈ ({i}ᶜ : Finset (Fin n)), {ξ : Fin n → ℝ | ξ i = ξ j} := by
    intro ξ hξ
    dsimp only [Set.mem_ofPred_eq, Function.Injective] at hξ
    push Not at hξ
    rcases hξ with ⟨i, j, hij, hne⟩
    refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion₂.mpr ⟨j, ?_, hij⟩⟩
    simp [hne.symm]
  refine measure_mono_null hsub ?_
  refine measure_iUnion_null fun i ↦ ?_
  refine (measure_biUnion_null_iff (Finset.finite_toSet _).countable).mpr fun j hj ↦ ?_
  have hne : i ≠ j := by
    intro h
    subst h
    simp at hj
  exact volume_hyperplane_eq_zero hne

private theorem measurableSet_injective (n : ℕ) :
    MeasurableSet {ξ : Fin n → ℝ | Function.Injective ξ} := by
  have hEq : {ξ : Fin n → ℝ | Function.Injective ξ} =
      ⋂ i : Fin n, ⋂ j : Fin n, {ξ : Fin n → ℝ | ξ i = ξ j → i = j} := by
    ext ξ
    simp [Function.Injective]
  rw [hEq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  by_cases hij : i = j
  · simp [hij]
  · have hEq' : {ξ : Fin n → ℝ | ξ i = ξ j → i = j} = {ξ : Fin n → ℝ | ξ i = ξ j}ᶜ := by
      ext ξ
      simp [hij]
    rw [hEq']
    exact (isClosed_eq (continuous_apply i) (continuous_apply j)).measurableSet.compl

private def strictSimplex (n : ℕ) (x : ℝ) : Set (Fin n → ℝ) :=
  {ξ ∈ cube n x | StrictAnti ξ}

private theorem strictSimplex_eq_simplex_inter_injective (n : ℕ) (x : ℝ) :
    strictSimplex n x = simplex n x ∩ {ξ : Fin n → ℝ | Function.Injective ξ} := by
  ext ξ
  simp only [strictSimplex, mem_cube_iff, Set.mem_inter_iff, mem_simplex_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.antitone⟩, h2.injective⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2.strictAnti_of_injective h3⟩⟩

private theorem measurableSet_strictSimplex (n : ℕ) (x : ℝ) :
    MeasurableSet (strictSimplex n x) := by
  rw [strictSimplex_eq_simplex_inter_injective]
  exact (measurableSet_simplex n x).inter (measurableSet_injective n)

private theorem injective_set_ae_eq_univ (n : ℕ) :
    ({ξ : Fin n → ℝ | Function.Injective ξ} : Set (Fin n → ℝ)) =ᵐ[volume] Set.univ := by
  rw [MeasureTheory.ae_eq_univ]
  simpa [Set.compl_def] using volume_not_injective_eq_zero n

private theorem strictSimplex_ae_eq_simplex (n : ℕ) (x : ℝ) :
    (strictSimplex n x : Set (Fin n → ℝ)) =ᵐ[volume] simplex n x := by
  rw [strictSimplex_eq_simplex_inter_injective]
  exact (Filter.EventuallyEqSet.rfl.inter (injective_set_ae_eq_univ n)).trans (by simp)

private theorem volume_restrict_strictSimplex (n : ℕ) (x : ℝ) :
    volume.restrict (strictSimplex n x) = volume.restrict (simplex n x) :=
  Measure.restrict_congr_set (strictSimplex_ae_eq_simplex n x)

private def permEquiv (n : ℕ) (σ : Equiv.Perm (Fin n)) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ.symm

@[simp]
private theorem permEquiv_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) (ξ : Fin n → ℝ) :
    permEquiv n σ ξ = ξ ∘ σ := by
  ext i
  simp [permEquiv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

private theorem measurePreserving_permEquiv (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (permEquiv n σ) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) σ.symm

private theorem mem_preimage_strictSimplex_iff {n : ℕ} {x : ℝ} {σ : Equiv.Perm (Fin n)}
    {ξ : Fin n → ℝ} :
    ξ ∈ permEquiv n σ ⁻¹' strictSimplex n x ↔ ξ ∈ cube n x ∧ StrictAnti (ξ ∘ σ) := by
  simp only [Set.mem_preimage, permEquiv_apply, strictSimplex, mem_cube_iff]
  refine and_congr_left' ⟨fun h i ↦ ?_, fun h i ↦ h (σ i)⟩
  simpa using h (σ.symm i)

private theorem injective_of_injective_comp_perm {n : ℕ} {ξ : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (h : Function.Injective (ξ ∘ σ)) : Function.Injective ξ := by
  intro i j hij
  have hinj := h (a₁ := σ.symm i) (a₂ := σ.symm j) (by simp [hij])
  exact σ.symm.injective hinj

private theorem iUnion_preimage_strictSimplex (n : ℕ) (x : ℝ) :
    (⋃ σ : Equiv.Perm (Fin n), permEquiv n σ ⁻¹' strictSimplex n x) =
      cube n x ∩ {ξ : Fin n → ℝ | Function.Injective ξ} := by
  ext ξ
  simp only [Set.mem_iUnion, mem_preimage_strictSimplex_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨σ, h1, h2⟩ ↦ ⟨h1, injective_of_injective_comp_perm h2.injective⟩,
    fun ⟨h1, h2⟩ ↦ ⟨Tuple.sortDesc ξ, h1, ?_⟩⟩
  exact (Tuple.antitone_sortDesc ξ).strictAnti_of_injective (h2.comp (Tuple.sortDesc ξ).injective)

private theorem iUnion_preimage_strictSimplex_ae_eq_cube (n : ℕ) (x : ℝ) :
    (⋃ σ : Equiv.Perm (Fin n), permEquiv n σ ⁻¹' strictSimplex n x) =ᵐ[volume] cube n x := by
  rw [iUnion_preimage_strictSimplex]
  exact (Filter.EventuallyEqSet.rfl.inter (injective_set_ae_eq_univ n)).trans (by simp)

private theorem pairwiseDisjoint_preimage_strictSimplex (n : ℕ) (x : ℝ) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Equiv.Perm (Fin n))))
      (fun σ : Equiv.Perm (Fin n) ↦ permEquiv n σ ⁻¹' strictSimplex n x) := by
  intro σ₁ _ σ₂ _ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro ξ h1 h2
  rw [mem_preimage_strictSimplex_iff] at h1 h2
  have heq : ξ ∘ σ₁ = ξ ∘ σ₂ := Tuple.unique_antitone h1.2.antitone h2.2.antitone
  have hinj : Function.Injective ξ := injective_of_injective_comp_perm h1.2.injective
  have hσ : σ₁ = σ₂ := Equiv.ext (congr_fun (hinj.comp_left heq))
  exact hne hσ

/-- The Lebesgue measure of the ordered $n$-simplex $T_n(x)$ for $x \ge 0$ is $x^n / n!$. -/
theorem volume_simplex {n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    volume (simplex n x) = ENNReal.ofReal (x ^ n / (n.factorial : ℝ)) := by
  have hcube : volume (cube n x) =
      volume (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        permEquiv n σ ⁻¹' strictSimplex n x) := by
    simpa using (measure_congr (iUnion_preimage_strictSimplex_ae_eq_cube n x)).symm
  rw [measure_biUnion_finset (pairwiseDisjoint_preimage_strictSimplex n x)
    (fun σ _ ↦ (measurableSet_strictSimplex n x).preimage (permEquiv n σ).measurable)] at hcube
  have hpre : ∀ σ : Equiv.Perm (Fin n),
      volume (permEquiv n σ ⁻¹' strictSimplex n x) = volume (simplex n x) := by
    intro σ
    rw [(measurePreserving_permEquiv n σ).measure_preimage
      (measurableSet_strictSimplex n x).nullMeasurableSet,
      measure_congr (strictSimplex_ae_eq_simplex n x)]
  simp only [hpre, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul] at hcube
  rw [volume_cube hx] at hcube
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hfac_ne_zero : (n.factorial : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfac_ne_top : (n.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hfac_pos.le), hcube,
    ENNReal.ofReal_inv_of_pos hfac_pos, ENNReal.ofReal_natCast,
    ← mul_assoc, ENNReal.inv_mul_cancel hfac_ne_zero hfac_ne_top, one_mul]

/-- The real value of the simplex measure on $T_n(x)$ for $x \ge 0$ is $x^n / n!$. -/
theorem toReal_simplexMeasure_univ {n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    (simplexMeasure n x Set.univ).toReal = x ^ n / (n.factorial : ℝ) := by
  rw [simplexMeasure_def, Measure.restrict_apply_univ, volume_simplex hx,
    ENNReal.toReal_ofReal (div_nonneg (pow_nonneg hx n) (Nat.cast_nonneg _))]

/-- Permutation-symmetrization integral identity on the ordered $n$-simplex $T_n(x)$: for any
integrable function $F$ on $[0, x]^n$ that is invariant under coordinate permutations, its integral
over $T_n(x)$ is $1/n!$ times its integral over $[0, x]^n$. -/
theorem integral_symmetrization_simplex {n : ℕ} {x : ℝ} {F : (Fin n → ℝ) → ℝ}
    (hF : IntegrableOn F (cube n x) volume)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) (ξ : Fin n → ℝ), F (ξ ∘ σ) = F ξ) :
    (∫ ξ in simplex n x, F ξ) = (1 / (n.factorial : ℝ)) * ∫ ξ in cube n x, F ξ := by
  have hcube : (∫ ξ in cube n x, F ξ) =
      ∫ ξ in (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        permEquiv n σ ⁻¹' strictSimplex n x), F ξ := by
    refine setIntegral_congr_set ?_
    simpa using (iUnion_preimage_strictSimplex_ae_eq_cube n x).symm
  rw [integral_biUnion_finset (Finset.univ : Finset (Equiv.Perm (Fin n)))
    (fun σ _ ↦ (measurableSet_strictSimplex n x).preimage (permEquiv n σ).measurable)
    (pairwiseDisjoint_preimage_strictSimplex n x)
    (fun σ _ ↦ hF.mono_set (fun ξ hξ ↦ (mem_preimage_strictSimplex_iff.mp hξ).1))] at hcube
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (∫ ξ in permEquiv n σ ⁻¹' strictSimplex n x, F ξ) = ∫ ξ in simplex n x, F ξ := by
    intro σ
    have h1 := (measurePreserving_permEquiv n σ).setIntegral_preimage_emb
      (permEquiv n σ).measurableEmbedding (fun ξ ↦ F (ξ ∘ σ.symm)) (strictSimplex n x)
    have h1' : (∫ ξ in permEquiv n σ ⁻¹' strictSimplex n x, F ξ) =
        ∫ ξ in strictSimplex n x, F (ξ ∘ σ.symm) := by
      refine (Eq.trans ?_ h1)
      refine setIntegral_congr_ae ((measurableSet_strictSimplex n x).preimage
        (permEquiv n σ).measurable) (Filter.Eventually.of_forall fun ξ _ ↦ ?_)
      simp only [permEquiv_apply]
      rw [Function.comp_assoc, σ.self_comp_symm, Function.comp_id]
    rw [h1']
    have h2 : (∫ ξ in strictSimplex n x, F (ξ ∘ σ.symm)) = ∫ ξ in strictSimplex n x, F ξ := by
      refine setIntegral_congr_ae (measurableSet_strictSimplex n x)
        (Filter.Eventually.of_forall fun ξ _ ↦ hsym σ.symm ξ)
    rw [h2, volume_restrict_strictSimplex]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul] at hcube
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hcube, one_div, inv_mul_cancel_left₀ hfac]

/-- Full permutation-symmetrization identity for the squared tensor product $|u^{\otimes n}|^2$ on
the ordered $n$-simplex $T_n(x)$. -/
theorem integral_tensorProd_sq_simplex {n : ℕ} {x : ℝ} {u : ℝ → ℝ}
    (hu : IntegrableOn (fun s ↦ |u s| ^ 2) (Set.Icc 0 x) volume) :
    (∫ ξ in simplex n x, |tensorProd n u ξ| ^ 2) =
      (1 / (n.factorial : ℝ)) * (∫ s in Set.Icc 0 x, |u s| ^ 2) ^ n := by
  have hint : IntegrableOn (fun ξ : Fin n → ℝ ↦ |tensorProd n u ξ| ^ 2) (cube n x) volume := by
    simp_rw [abs_tensorProd_sq]
    exact integrableOn_prod_cube fun _ ↦ hu
  rw [integral_symmetrization_simplex hint (fun σ ξ ↦ by rw [tensorProd_comp_perm])]
  congr 1
  simp_rw [abs_tensorProd_sq]
  rw [integral_prod_over_cube n x (fun _ s ↦ |u s| ^ 2), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- For $u \in L^2(0,1)$ and $x \in [0, 1]$, the tensor product $u^{\otimes n}$ belongs to
$L^2(T_n(x))$ and its squared $L^2(T_n(x))$ norm equals
$(\int_0^x |u(s)|^2\,ds)^n / n!$. -/
theorem memLp_tensorProd_simplex {n : ℕ} {x : ℝ} {u : ℝ → ℝ} (hu : MemL201 u)
    (hx : x ∈ Set.Icc 0 1) :
    MemLp (tensorProd n u) 2 (simplexMeasure n x) := by
  have hu_int : IntegrableOn (fun s ↦ |u s| ^ 2) (Set.Icc 0 x) volume := by
    have h01 : IntegrableOn (fun s ↦ |u s| ^ 2) (Set.Icc 0 1) volume := by
      simpa [IntegrableOn, unitIntervalMeasure_def, sq_abs] using hu.integrable_sq
    exact h01.mono_set (Set.Icc_subset_Icc_right hx.2)
  have hcube_int : IntegrableOn (fun ξ : Fin n → ℝ ↦ |tensorProd n u ξ| ^ 2)
      (cube n x) volume := by
    simp_rw [abs_tensorProd_sq]
    exact integrableOn_prod_cube fun _ ↦ hu_int
  have hsimp_int : IntegrableOn (fun ξ : Fin n → ℝ ↦ |tensorProd n u ξ| ^ 2)
      (simplex n x) volume :=
    hcube_int.mono_set (simplex_subset_cube n x)
  have hu_one : IntegrableOn u (Set.Icc 0 1) volume :=
    memLp_one_iff_integrable.mp (hu.mono_exponent one_le_two)
  have haesm_cube : AEStronglyMeasurable (tensorProd n u) (volume.restrict (cube n x)) := by
    rw [volume_restrict_cube]
    exact (Integrable.fintype_prod fun _ ↦
      hu_one.mono_set (Set.Icc_subset_Icc_right hx.2)).aestronglyMeasurable
  have haesm_simp : AEStronglyMeasurable (tensorProd n u) (simplexMeasure n x) :=
    haesm_cube.mono_set (simplex_subset_cube n x)
  rw [memLp_two_iff_integrable_sq haesm_simp]
  simpa [IntegrableOn, simplexMeasure_def, sq_abs] using hsimp_int

/-- On the unit simplex $T_n(1)$, for $u \in L^2(0,1)$, the $L^2(T_n(1))$ norm of $u^{\otimes n}$
equals $\|u\|_{L^2(0,1)}^n / \sqrt{n!}$. -/
theorem simplexL2Norm_tensorProd_unit {n : ℕ} {u : ℝ → ℝ} (hu : MemL201 u) :
    simplexL2Norm n 1 (tensorProd n u) = l2Norm u ^ n / Real.sqrt (n.factorial : ℝ) := by
  have hmem : MemLp (tensorProd n u) 2 (simplexMeasure n 1) :=
    memLp_tensorProd_simplex hu ⟨zero_le_one, le_rfl⟩
  have hu_int : IntegrableOn (fun s ↦ |u s| ^ 2) (Set.Icc 0 1) volume := by
    simpa [IntegrableOn, unitIntervalMeasure_def, sq_abs] using hu.integrable_sq
  have hsq : simplexL2Norm n 1 (tensorProd n u) ^ 2 =
      (l2Norm u ^ n / Real.sqrt (n.factorial : ℝ)) ^ 2 := by
    rw [simplexL2Norm_sq_eq_integral hmem, integral_tensorProd_sq_simplex hu_int,
      ← l2Norm_sq_eq_integral hu, div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      ← pow_mul, mul_comm 2 n, pow_mul]
    ring
  have hnonneg : 0 ≤ l2Norm u ^ n / Real.sqrt (n.factorial : ℝ) :=
    div_nonneg (pow_nonneg (l2Norm_nonneg u) n) (Real.sqrt_nonneg _)
  exact (sq_eq_sq₀ (simplexL2Norm_nonneg n 1 _) hnonneg).mp hsq

/-- For $u \in L^2(0,1)$ and $x \in [0, 1]$, the $L^2(T_n(x))$ norm of $u^{\otimes n}$ is at most
$\|u\|_{L^2(0,1)}^n / \sqrt{n!}$. -/
theorem simplexL2Norm_tensorProd_le {n : ℕ} {x : ℝ} {u : ℝ → ℝ} (hu : MemL201 u)
    (hx : x ∈ Set.Icc 0 1) :
    simplexL2Norm n x (tensorProd n u) ≤ l2Norm u ^ n / Real.sqrt (n.factorial : ℝ) := by
  have hmem : MemLp (tensorProd n u) 2 (simplexMeasure n x) :=
    memLp_tensorProd_simplex hu hx
  have hu_int : IntegrableOn (fun s ↦ |u s| ^ 2) (Set.Icc 0 x) volume := by
    have h01 : IntegrableOn (fun s ↦ |u s| ^ 2) (Set.Icc 0 1) volume := by
      simpa [IntegrableOn, unitIntervalMeasure_def, sq_abs] using hu.integrable_sq
    exact h01.mono_set (Set.Icc_subset_Icc_right hx.2)
  have hsq : simplexL2Norm n x (tensorProd n u) ^ 2 ≤
      (l2Norm u ^ n / Real.sqrt (n.factorial : ℝ)) ^ 2 := by
    rw [simplexL2Norm_sq_eq_integral hmem, integral_tensorProd_sq_simplex hu_int,
      div_pow, Real.sq_sqrt (Nat.cast_nonneg _), one_div, div_eq_inv_mul,
      ← pow_mul, mul_comm n 2, pow_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    exact pow_le_pow_left₀ (integral_nonneg fun _ ↦ sq_nonneg _)
      (setIntegral_abs_sq_le_l2Norm_sq hu hx) n
  have hnonneg : 0 ≤ l2Norm u ^ n / Real.sqrt (n.factorial : ℝ) :=
    div_nonneg (pow_nonneg (l2Norm_nonneg u) n) (Real.sqrt_nonneg _)
  exact (sq_le_sq₀ (simplexL2Norm_nonneg n x _) hnonneg).mp hsq

/-- For $u \in L^1(0,1)$ and $x \in [0, 1]$, the tensor product $u^{\otimes n}$ is integrable on
$T_n(x)$. -/
theorem integrableOn_tensorProd_simplex {n : ℕ} {x : ℝ} {u : ℝ → ℝ} (hu : MemL101 u)
    (hx : x ∈ Set.Icc 0 1) :
    IntegrableOn (tensorProd n u) (simplex n x) volume := by
  have hu_one : IntegrableOn u (Set.Icc 0 1) volume := memLp_one_iff_integrable.mp hu
  have hu_int : IntegrableOn u (Set.Icc 0 x) volume :=
    hu_one.mono_set (Set.Icc_subset_Icc_right hx.2)
  exact (integrableOn_prod_cube fun _ ↦ hu_int).mono_set (simplex_subset_cube n x)

/-- For $u \in L^1(0,1)$ and $x \in [0, 1]$, the $L^1(T_n(x))$ norm of $u^{\otimes n}$ is at most
$\|u\|_{L^1(0,1)}^n / n!$. -/
theorem simplexL1Norm_tensorProd_le_l1Norm {n : ℕ} {x : ℝ} {u : ℝ → ℝ} (hu : MemL101 u)
    (hx : x ∈ Set.Icc 0 1) :
    simplexL1Norm n x (tensorProd n u) ≤ l1Norm u ^ n / (n.factorial : ℝ) := by
  have hint : IntegrableOn (tensorProd n u) (simplex n x) volume :=
    integrableOn_tensorProd_simplex hu hx
  rw [simplexL1Norm_eq_integral hint]
  have hu_one : IntegrableOn u (Set.Icc 0 1) volume := memLp_one_iff_integrable.mp hu
  have hu_abs01 : IntegrableOn (fun s ↦ |u s|) (Set.Icc 0 1) volume := hu_one.abs
  have hu_abs : IntegrableOn (fun s ↦ |u s|) (Set.Icc 0 x) volume :=
    IntegrableOn.mono_set hu_abs01 (Set.Icc_subset_Icc_right hx.2)
  have hcube_abs : IntegrableOn (fun ξ : Fin n → ℝ ↦ |tensorProd n u ξ|) (cube n x) volume := by
    simp_rw [abs_tensorProd]
    exact integrableOn_prod_cube fun _ ↦ hu_abs
  rw [integral_symmetrization_simplex hcube_abs (fun σ ξ ↦ by rw [tensorProd_comp_perm])]
  simp_rw [abs_tensorProd]
  rw [integral_prod_over_cube n x (fun _ s ↦ |u s|), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, one_div, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _)
    (setIntegral_abs_le_l1Norm hu hx) n

/-- For $u \in L^2(0,1)$ and $x \in [0, 1]$, the $L^1(T_n(x))$ norm of $u^{\otimes n}$ is at most
$\|u\|_{L^2(0,1)}^n / n!$. -/
theorem simplexL1Norm_tensorProd_le_l2Norm {n : ℕ} {x : ℝ} {u : ℝ → ℝ} (hu : MemL201 u)
    (hx : x ∈ Set.Icc 0 1) :
    simplexL1Norm n x (tensorProd n u) ≤ l2Norm u ^ n / (n.factorial : ℝ) := by
  refine (simplexL1Norm_tensorProd_le_l1Norm (memL101_of_memL201 hu) hx).trans ?_
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (l1Norm_nonneg u) (l1Norm_le_l2Norm hu) n) (Nat.cast_nonneg _)

end Papers.arxiv_2607_04361
