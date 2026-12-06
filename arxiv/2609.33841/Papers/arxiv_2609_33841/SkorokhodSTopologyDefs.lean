module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Jakubowski, "Càdlàguity and
   compactness in submetric spaces", arXiv:2609.33841, https://arxiv.org/abs/2609.33841v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33841.RegularSubmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Concrete Skorokhod Space `D([0, T])`, Step Approximations, and Stieltjes Integrals

This module provides the concrete carrier `Papers.arxiv_2609_33841.CadlagOnIcc T` for the
Skorokhod space $\mathbb{D}([0, T])$ of real-valued càdlàg functions on $[0, T]$, together with
boundedness and comparison lemmas for `uniformNormOn`, `upcrossingsOn`, and `oscillationsOn`,
piecewise-constant stopping-time approximations `stepCadlag`, uniform convergence of càdlàg
functions, and the Riemann–Stieltjes integral `stieltjesIntegralOn` used in Example 4.11
(`Cadlaguity_ArXiv.tex:463–516`) of Adam Jakubowski, *Càdlàguity and compactness in submetric
spaces* (`arXiv:2609.33841v1`).

## Main declarations

- `Papers.arxiv_2609_33841.CadlagOnIcc`: concrete carrier for $\mathbb{D}([0, T])$.
- `Papers.arxiv_2609_33841.bddAbove_abs_image_Icc_of_isCadlagOn`,
  `Papers.arxiv_2609_33841.bddAbove_hasOscillations_of_isCadlagOn`,
  `Papers.arxiv_2609_33841.bddAbove_hasUpcrossings_of_isCadlagOn`: boundedness of `‖x‖_∞`,
  `N_η(x)`, and `N^{a,b}(x)` for every càdlàg function on `[0, T]`.
- `Papers.arxiv_2609_33841.upcrossingsOn_le_oscillationsOn`,
  `Papers.arxiv_2609_33841.oscillationsOn_le_of_bounded_upcrossings`: equivalence of bounded
  upcrossings and bounded oscillations under uniform norm bounds (Eqs. (12)–(14)).
- `Papers.arxiv_2609_33841.stepCadlag`, `Papers.arxiv_2609_33841.exists_stepCadlag_approx`:
  càdlàg finite-variation step approximations with stopping-time jump count bounded by
  `2 * oscillationsOn T (ε / 2) x + 2`.
- `Papers.arxiv_2609_33841.isCadlagOn_of_tendstoUniformlyOn`,
  `Papers.arxiv_2609_33841.intervalIntegrable_of_isCadlagOn`: uniform closure and
  interval integrability of càdlàg functions.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_33841

open Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal

section CadlagCarrier

/-- Concrete Skorokhod space `𝔻([0, T])` of real-valued càdlàg functions on `[0, T]`, extended
constantly outside `[0, T]` so that equality coincides with pointwise equality on `[0, T]`. -/
structure CadlagOnIcc (T : ℝ) where
  /-- Underlying real-valued function. -/
  toFun : ℝ → ℝ
  /-- Càdlàg property on `[0, T]`. -/
  isCadlagOn' : IsCadlagOn T toFun
  /-- Constant extension to the left of `0`. -/
  const_left' : ∀ t < 0, toFun t = toFun 0
  /-- Constant extension to the right of `T`. -/
  const_right' : ∀ t, T < t → toFun t = toFun T

attribute [nolint defsWithUnderscore] CadlagOnIcc.toFun

@[nolint defsWithUnderscore]
instance (T : ℝ) : FunLike (CadlagOnIcc T) ℝ ℝ where
  coe x := x.toFun
  coe_injective x y h := by
    cases x
    cases y
    congr

@[ext]
lemma CadlagOnIcc.ext {T : ℝ} {x y : CadlagOnIcc T} (h : ∀ t : ℝ, x t = y t) : x = y :=
  DFunLike.ext x y h

@[simp]
lemma CadlagOnIcc.toFun_eq_coe {T : ℝ} (x : CadlagOnIcc T) : x.toFun = x := rfl

lemma CadlagOnIcc.isCadlagOn {T : ℝ} (x : CadlagOnIcc T) : IsCadlagOn T x := x.isCadlagOn'

lemma CadlagOnIcc.const_left {T : ℝ} (x : CadlagOnIcc T) {t : ℝ} (ht : t < 0) :
    x t = x 0 :=
  x.const_left' t ht

lemma CadlagOnIcc.const_right {T : ℝ} (x : CadlagOnIcc T) {t : ℝ} (ht : T < t) :
    x t = x T :=
  x.const_right' t ht

/-- Two elements of `CadlagOnIcc T` (`0 ≤ T`) are equal iff they agree on `[0, T]`. -/
lemma CadlagOnIcc.ext_Icc {T : ℝ} (hT : 0 ≤ T) {x y : CadlagOnIcc T}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) T, x t = y t) : x = y := by
  ext t
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · rw [x.const_left ht0, y.const_left ht0]
    exact h 0 ⟨le_rfl, hT⟩
  · exact h 0 ⟨le_rfl, hT⟩
  · rcases le_or_gt t T with htT | htT
    · exact h t ⟨ht0.le, htT⟩
    · rw [x.const_right htT, y.const_right htT]
      exact h T ⟨hT, le_rfl⟩

private noncomputable def extendOnIcc (T : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < 0 then f 0 else if T < t then f T else f t

private lemma extendOnIcc_of_lt {T : ℝ} (f : ℝ → ℝ) {t : ℝ} (ht : t < 0) :
    extendOnIcc T f t = f 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

private lemma extendOnIcc_of_gt {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) {t : ℝ} (ht : T < t) :
    extendOnIcc T f t = f T := by
  have hnot : ¬ t < 0 := not_lt.mpr (hT.trans ht.le)
  simp [extendOnIcc, hnot, ht]

private lemma extendOnIcc_of_mem_Icc {T : ℝ} (f : ℝ → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    extendOnIcc T f t = f t := by
  have h1 : ¬ t < 0 := not_lt.mpr ht.1
  have h2 : ¬ T < t := not_lt.mpr ht.2
  simp [extendOnIcc, h1, h2]

private lemma isCadlagOn_extendOnIcc {T : ℝ} (_hT : 0 ≤ T) {f : ℝ → ℝ} (hf : IsCadlagOn T f) :
    IsCadlagOn T (extendOnIcc T f) := by
  rw [isCadlagOn_def] at hf ⊢
  constructor
  · intro t ht
    have heq : extendOnIcc T f =ᶠ[𝓝[>] t] f := by
      filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs
      exact extendOnIcc_of_mem_Icc f ⟨ht.1.trans hs.1.le, hs.2.le⟩
    have hct : Tendsto f (𝓝[>] t) (𝓝 (f t)) := hf.1 t ht
    change Tendsto (extendOnIcc T f) (𝓝[>] t) (𝓝 (extendOnIcc T f t))
    rw [extendOnIcc_of_mem_Icc f ⟨ht.1, ht.2.le⟩]
    exact hct.congr' heq.symm
  · intro t ht
    rcases hf.2 t ht with ⟨l, hl⟩
    refine ⟨l, hl.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
    exact (extendOnIcc_of_mem_Icc f ⟨hs.1.le, hs.2.le.trans ht.2⟩).symm

/-- Canonical constructor for `CadlagOnIcc T` from any function `f` satisfying `IsCadlagOn T f`. -/
@[nolint defsWithUnderscore]
noncomputable def CadlagOnIcc.ofCadlagOn {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ)
    (hf : IsCadlagOn T f) : CadlagOnIcc T where
  toFun := extendOnIcc T f
  isCadlagOn' := isCadlagOn_extendOnIcc hT hf
  const_left' t ht := by
    rw [extendOnIcc_of_lt f ht, extendOnIcc_of_mem_Icc f ⟨le_rfl, hT⟩]
  const_right' t ht := by
    rw [extendOnIcc_of_gt hT f ht, extendOnIcc_of_mem_Icc f ⟨hT, le_rfl⟩]

@[simp]
lemma CadlagOnIcc.ofCadlagOn_apply {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) (hf : IsCadlagOn T f)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    CadlagOnIcc.ofCadlagOn hT f hf t = f t :=
  extendOnIcc_of_mem_Icc f ht

/-- Constant càdlàg function on `[0, T]`. -/
@[nolint defsWithUnderscore]
noncomputable def CadlagOnIcc.const (T c : ℝ) : CadlagOnIcc T where
  toFun _ := c
  isCadlagOn' := ⟨fun _ _ ↦ continuousWithinAt_const, fun _ _ ↦ ⟨c, tendsto_const_nhds⟩⟩
  const_left' _ _ := rfl
  const_right' _ _ := rfl

@[nolint defsWithUnderscore]
noncomputable instance (T : ℝ) : Inhabited (CadlagOnIcc T) := ⟨CadlagOnIcc.const T 0⟩

end CadlagCarrier

section UniformNormAndOscillations

/-- Any càdlàg real function on `[0, T]` (`0 ≤ T`) is bounded on `[0, T]`. -/
theorem bddAbove_abs_image_Icc_of_isCadlagOn {T : ℝ} (hT : 0 ≤ T) {x : ℝ → ℝ}
    (hx : IsCadlagOn T x) :
    BddAbove ((fun t : ℝ ↦ |x t|) '' Set.Icc (0 : ℝ) T) := by
  by_contra hnot
  have hex : ∀ n : ℕ, ∃ t ∈ Set.Icc (0 : ℝ) T, (n : ℝ) < |x t| := by
    intro n
    by_contra hle
    push Not at hle
    exact hnot ⟨(n : ℝ), by rintro _ ⟨t, ht, rfl⟩; exact hle t ht⟩
  choose t htIcc ht_gt using hex
  have hrel := (isRelativelySeqCompact_def (cadlagValues T x)).mp
    (isRelativelySeqCompact_cadlagValues hT hx)
  have hu : ∀ n : ℕ, x (t n) ∈ cadlagValues T x := fun n ↦ by
    rw [cadlagValues_def]
    exact ⟨t n, htIcc n, rfl⟩
  rcases hrel (fun n ↦ x (t n)) hu with ⟨y₀, φ, hφ, hlim⟩
  have hnorm_lim : Tendsto (fun k : ℕ ↦ |x (t (φ k))|) atTop (𝓝 |y₀|) :=
    continuous_abs.continuousAt.tendsto.comp hlim
  have hmem := (tendsto_order.mp hnorm_lim).2 (|y₀| + 1) (by linarith)
  rcases Filter.eventually_atTop.mp hmem with ⟨K, hK⟩
  let k₀ := max K (Nat.ceil (|y₀| + 1) + 1)
  have hk₀_lt := hK k₀ (le_max_left _ _)
  have hk₀_gt := ht_gt (φ k₀)
  have hle1 : (k₀ : ℝ) ≤ (φ k₀ : ℝ) := Nat.cast_le.mpr (hφ.id_le k₀)
  have hle2 : |y₀| + 1 ≤ (k₀ : ℝ) := by
    have hceil : |y₀| + 1 ≤ (Nat.ceil (|y₀| + 1) : ℝ) := Nat.le_ceil _
    have hmax : Nat.ceil (|y₀| + 1) + 1 ≤ k₀ := le_max_right _ _
    have hcast : ((Nat.ceil (|y₀| + 1) + 1 : ℕ) : ℝ) ≤ (k₀ : ℝ) := Nat.cast_le.mpr hmax
    push_cast at hcast
    linarith
  linarith

lemma abs_le_uniformNormOn_of_isCadlagOn {T : ℝ} (hT : 0 ≤ T) {x : ℝ → ℝ} (hx : IsCadlagOn T x)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    |x t| ≤ uniformNormOn T x := by
  rw [uniformNormOn_def]
  exact le_csSup (bddAbove_abs_image_Icc_of_isCadlagOn hT hx) ⟨t, ht, rfl⟩

lemma uniformNormOn_nonneg_of_isCadlagOn {T : ℝ} (hT : 0 ≤ T) {x : ℝ → ℝ}
    (hx : IsCadlagOn T x) :
    0 ≤ uniformNormOn T x :=
  (abs_nonneg (x 0)).trans (abs_le_uniformNormOn_of_isCadlagOn hT hx ⟨le_rfl, hT⟩)

lemma uniformNormOn_le_of_nonneg {T : ℝ} (hT : 0 ≤ T) {x : ℝ → ℝ} {C : ℝ}
    (hC : ∀ t ∈ Set.Icc (0 : ℝ) T, |x t| ≤ C) :
    uniformNormOn T x ≤ C := by
  rw [uniformNormOn_def]
  exact csSup_le ⟨|x 0|, 0, ⟨le_rfl, hT⟩, rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hC t ht)

lemma uniformNormOn_sub_comm (T : ℝ) (x y : ℝ → ℝ) :
    uniformNormOn T (fun t ↦ x t - y t) = uniformNormOn T (fun t ↦ y t - x t) := by
  simp only [uniformNormOn_def, abs_sub_comm]

lemma isCadlagOn_add {T : ℝ} {x y : ℝ → ℝ} (hx : IsCadlagOn T x) (hy : IsCadlagOn T y) :
    IsCadlagOn T (fun t ↦ x t + y t) := by
  rw [isCadlagOn_def] at hx hy ⊢
  exact ⟨fun t ht ↦ (hx.1 t ht).add (hy.1 t ht), fun t ht ↦ by
    rcases hx.2 t ht with ⟨lx, hlx⟩
    rcases hy.2 t ht with ⟨ly, hly⟩
    exact ⟨lx + ly, hlx.add hly⟩⟩

lemma isCadlagOn_sub {T : ℝ} {x y : ℝ → ℝ} (hx : IsCadlagOn T x) (hy : IsCadlagOn T y) :
    IsCadlagOn T (fun t ↦ x t - y t) := by
  rw [isCadlagOn_def] at hx hy ⊢
  exact ⟨fun t ht ↦ (hx.1 t ht).sub (hy.1 t ht), fun t ht ↦ by
    rcases hx.2 t ht with ⟨lx, hlx⟩
    rcases hy.2 t ht with ⟨ly, hly⟩
    exact ⟨lx - ly, hlx.sub hly⟩⟩

lemma isCadlagOn_smul {T : ℝ} (c : ℝ) {x : ℝ → ℝ} (hx : IsCadlagOn T x) :
    IsCadlagOn T (fun t ↦ c * x t) := by
  rw [isCadlagOn_def] at hx ⊢
  exact ⟨fun t ht ↦ continuousWithinAt_const.mul (hx.1 t ht), fun t ht ↦ by
    rcases hx.2 t ht with ⟨lx, hlx⟩
    exact ⟨c * lx, tendsto_const_nhds.mul hlx⟩⟩

lemma uniformNormOn_add_le_of_isCadlagOn {T : ℝ} (hT : 0 ≤ T) {x y : ℝ → ℝ}
    (hx : IsCadlagOn T x) (hy : IsCadlagOn T y) :
    uniformNormOn T (fun t ↦ x t + y t) ≤ uniformNormOn T x + uniformNormOn T y := by
  refine uniformNormOn_le_of_nonneg hT fun t ht ↦ ?_
  exact (abs_add_le (x t) (y t)).trans
    (add_le_add (abs_le_uniformNormOn_of_isCadlagOn hT hx ht)
      (abs_le_uniformNormOn_of_isCadlagOn hT hy ht))

lemma uniformNormOn_sub_le_of_isCadlagOn {T : ℝ} (hT : 0 ≤ T) {x y z : ℝ → ℝ}
    (hx : IsCadlagOn T x) (hy : IsCadlagOn T y) (hz : IsCadlagOn T z) :
    uniformNormOn T (fun t ↦ x t - z t) ≤
      uniformNormOn T (fun t ↦ x t - y t) + uniformNormOn T (fun t ↦ y t - z t) := by
  refine uniformNormOn_le_of_nonneg hT fun t ht ↦ ?_
  calc |x t - z t| = |(x t - y t) + (y t - z t)| := by ring_nf
    _ ≤ |x t - y t| + |y t - z t| := abs_add_le _ _
    _ ≤ uniformNormOn T (fun s ↦ x s - y s) + uniformNormOn T (fun s ↦ y s - z s) :=
      add_le_add (abs_le_uniformNormOn_of_isCadlagOn hT (isCadlagOn_sub hx hy) ht)
        (abs_le_uniformNormOn_of_isCadlagOn hT (isCadlagOn_sub hy hz) ht)

private lemma exists_local_small_osc_of_isCadlagOn {T η : ℝ} (hη : 0 < η) {x : ℝ → ℝ}
    (hx : IsCadlagOn T x) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∃ a b : ℝ, t ∈ Set.Ioo a b ∧
      (∀ u ∈ Set.Ioo a t ∩ Set.Icc 0 T, ∀ v ∈ Set.Ioo a t ∩ Set.Icc 0 T, |x u - x v| ≤ η / 2) ∧
      (∀ u ∈ Set.Ico t b ∩ Set.Icc 0 T, ∀ v ∈ Set.Ico t b ∩ Set.Icc 0 T, |x u - x v| ≤ η / 2) := by
  rw [isCadlagOn_def] at hx
  have hleft : ∃ a < t,
      ∀ u ∈ Set.Ioo a t ∩ Set.Icc 0 T, ∀ v ∈ Set.Ioo a t ∩ Set.Icc 0 T, |x u - x v| ≤ η / 2 := by
    by_cases ht0 : t ≤ 0
    · refine ⟨t - 1, by linarith, fun u hu ↦ ?_⟩
      exfalso
      linarith [hu.1.2, hu.2.1]
    · push Not at ht0
      rcases hx.2 t ⟨ht0, ht.2⟩ with ⟨l, hl⟩
      have hball : ∀ᶠ s in 𝓝[<] t, |x s - l| < η / 4 := by
        simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hl (η / 4) (by positivity)
      rcases mem_nhdsLT_iff_exists_Ioo_subset.mp hball with ⟨a, hat, ha⟩
      refine ⟨a, hat, fun u hu v hv ↦ ?_⟩
      have hu' : |x u - l| < η / 4 := ha hu.1
      have hv' : |x v - l| < η / 4 := ha hv.1
      calc |x u - x v| = |(x u - l) - (x v - l)| := by ring_nf
        _ ≤ |x u - l| + |x v - l| := abs_sub _ _
        _ ≤ η / 4 + η / 4 := add_le_add hu'.le hv'.le
        _ = η / 2 := by ring
  have hright : ∃ b > t,
      ∀ u ∈ Set.Ico t b ∩ Set.Icc 0 T, ∀ v ∈ Set.Ico t b ∩ Set.Icc 0 T, |x u - x v| ≤ η / 2 := by
    by_cases htT : T ≤ t
    · refine ⟨t + 1, by linarith, fun u hu v hv ↦ ?_⟩
      have hu_eq : u = t := le_antisymm (hu.2.2.trans htT) hu.1.1
      have hv_eq : v = t := le_antisymm (hv.2.2.trans htT) hv.1.1
      subst hu_eq hv_eq
      simp only [sub_self, abs_zero]
      positivity
    · push Not at htT
      have hc := hx.1 t ⟨ht.1, htT⟩
      have hball : ∀ᶠ s in 𝓝[>] t, |x s - x t| < η / 4 := by
        simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hc.tendsto (η / 4) (by positivity)
      rcases mem_nhdsGT_iff_exists_Ioo_subset.mp hball with ⟨b, htb, hb⟩
      refine ⟨b, htb, fun u hu v hv ↦ ?_⟩
      have hu' : |x u - x t| < η / 4 := by
        rcases eq_or_lt_of_le hu.1.1 with rfl | htu
        · simp only [sub_self, abs_zero]; positivity
        · exact hb ⟨htu, hu.1.2⟩
      have hv' : |x v - x t| < η / 4 := by
        rcases eq_or_lt_of_le hv.1.1 with rfl | htv
        · simp only [sub_self, abs_zero]; positivity
        · exact hb ⟨htv, hv.1.2⟩
      calc |x u - x v| = |(x u - x t) - (x v - x t)| := by ring_nf
        _ ≤ |x u - x t| + |x v - x t| := abs_sub _ _
        _ ≤ η / 4 + η / 4 := add_le_add hu'.le hv'.le
        _ = η / 2 := by ring
  rcases hleft with ⟨a, hat, ha⟩
  rcases hright with ⟨b, htb, hb⟩
  exact ⟨a, b, ⟨hat, htb⟩, ha, hb⟩

/-- Every càdlàg function on `[0, T]` (`0 ≤ T`) has only finitely many `η`-oscillations for
any `η > 0`. -/
theorem bddAbove_hasOscillations_of_isCadlagOn {T η : ℝ} (_hT : 0 ≤ T) (hη : 0 < η)
    {x : ℝ → ℝ} (hx : IsCadlagOn T x) :
    BddAbove {k : ℕ | HasOscillations T η x k} := by
  have hopen : ∀ t : Set.Icc (0 : ℝ) T,
      ∃ U : Set ℝ, IsOpen U ∧ t.1 ∈ U ∧
        ∃ a b : ℝ, U = Set.Ioo a b ∧
          (∀ u ∈ Set.Ioo a t.1 ∩ Set.Icc 0 T, ∀ v ∈ Set.Ioo a t.1 ∩ Set.Icc 0 T,
            |x u - x v| ≤ η / 2) ∧
          (∀ u ∈ Set.Ico t.1 b ∩ Set.Icc 0 T, ∀ v ∈ Set.Ico t.1 b ∩ Set.Icc 0 T,
            |x u - x v| ≤ η / 2) := by
    intro ⟨t, ht⟩
    rcases exists_local_small_osc_of_isCadlagOn hη hx ht with ⟨a, b, hmem, ha, hb⟩
    exact ⟨Set.Ioo a b, isOpen_Ioo, hmem, a, b, rfl, ha, hb⟩
  choose U hU_open htU a b hU_eq ha hb using hopen
  have hcov : Set.Icc (0 : ℝ) T ⊆ ⋃ t : Set.Icc (0 : ℝ) T, U t := fun s hs ↦
    Set.mem_iUnion.mpr ⟨⟨s, hs⟩, htU ⟨s, hs⟩⟩
  rcases isCompact_Icc.elim_finite_subcover U hU_open hcov with ⟨F, hF⟩
  let P : Finset ℝ := F.image (fun t ↦ t.1) ∪ F.image a ∪ F.image b
  refine ⟨2 * P.card, fun k hk ↦ ?_⟩
  change HasOscillations T η x k at hk
  rw [hasOscillations_def] at hk
  rcases hk with ⟨s, hs_mono, hs_Icc, hs_osc⟩
  have hhit : ∀ i : Fin k,
      ∃ p ∈ P, p ∈ Set.Icc (s ⟨2 * i.1, by omega⟩) (s ⟨2 * i.1 + 1, by omega⟩) := by
    intro i
    let u := s ⟨2 * i.1, by omega⟩
    let v := s ⟨2 * i.1 + 1, by omega⟩
    have huv : u < v := (hs_osc i).1
    have hosc : η < |x v - x u| := (hs_osc i).2
    have hu_Icc : u ∈ Set.Icc (0 : ℝ) T := hs_Icc ⟨2 * i.1, by omega⟩
    have hv_Icc : v ∈ Set.Icc (0 : ℝ) T := hs_Icc ⟨2 * i.1 + 1, by omega⟩
    rcases Set.mem_iUnion₂.mp (hF hu_Icc) with ⟨t, htF, hut⟩
    rw [hU_eq t] at hut
    by_cases hhit_t : t.1 ∈ Set.Icc u v
    · exact ⟨t.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ htF)),
        hhit_t⟩
    · by_cases hhit_b : b t ∈ Set.Icc u v
      · exact ⟨b t, Finset.mem_union_right _ (Finset.mem_image_of_mem _ htF), hhit_b⟩
      · exfalso
        have hv_lt_b : v < b t := by
          by_contra hge
          push Not at hge
          exact hhit_b ⟨hut.2.le, hge⟩
        rcases lt_or_ge u t.1 with hut_lt | hut_ge
        · have hv_lt_t : v < t.1 := by
            by_contra hge
            push Not at hge
            exact hhit_t ⟨hut_lt.le, hge⟩
          have hle := ha t v ⟨⟨hut.1.trans huv, hv_lt_t⟩, hv_Icc⟩ u ⟨⟨hut.1, hut_lt⟩, hu_Icc⟩
          linarith
        · have hle := hb t v ⟨⟨hut_ge.trans huv.le, hv_lt_b⟩, hv_Icc⟩ u ⟨⟨hut_ge, hut.2⟩, hu_Icc⟩
          linarith
  choose p hpP hpIcc using hhit
  have hle_two : ∀ q : ℝ, (Finset.univ.filter fun i : Fin k ↦ p i = q).card ≤ 2 := by
    intro q
    by_contra hgt
    push Not at hgt
    have h3 : 3 ≤ (Finset.univ.filter fun i : Fin k ↦ p i = q).card := hgt
    let S := (Finset.univ.filter fun i : Fin k ↦ p i = q).sort (· ≤ ·)
    have hlen : 3 ≤ S.length := by
      simpa [S, Finset.length_sort] using h3
    have h0S : 0 < S.length := by omega
    have h1S : 1 < S.length := by omega
    have h2S : 2 < S.length := by omega
    let i₀ := S[0]'h0S
    let i₁ := S[1]'h1S
    let i₂ := S[2]'h2S
    have hnd : S.Nodup := Finset.sort_nodup _ _
    have hmono_list : S.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    have hi01 : i₀.1 < i₁.1 := Fin.lt_def.mp (lt_of_le_of_ne
      (List.pairwise_iff_getElem.mp hmono_list 0 1 h0S h1S (by decide))
      ((List.nodup_iff_injective_getElem.mp hnd).ne
        (Fin.ne_of_val_ne
          (by simp : (⟨0, h0S⟩ : Fin S.length).1 ≠ (⟨1, h1S⟩ : Fin S.length).1))))
    have hi12 : i₁.1 < i₂.1 := Fin.lt_def.mp (lt_of_le_of_ne
      (List.pairwise_iff_getElem.mp hmono_list 1 2 h1S h2S (by decide))
      ((List.nodup_iff_injective_getElem.mp hnd).ne
        (Fin.ne_of_val_ne
          (by simp : (⟨1, h1S⟩ : Fin S.length).1 ≠ (⟨2, h2S⟩ : Fin S.length).1))))
    have hp0 : p i₀ = q :=
      (Finset.mem_filter.mp ((Finset.mem_sort _).mp (List.getElem_mem h0S))).2
    have hp2 : p i₂ = q :=
      (Finset.mem_filter.mp ((Finset.mem_sort _).mp (List.getElem_mem h2S))).2
    have hle_a : q ≤ s ⟨2 * i₀.1 + 1, by omega⟩ :=
      calc q = p i₀ := hp0.symm
        _ ≤ s ⟨2 * i₀.1 + 1, by omega⟩ := (hpIcc i₀).2
    have hle_b : s ⟨2 * i₀.1 + 1, by omega⟩ ≤ s ⟨2 * i₁.1, by omega⟩ :=
      hs_mono (Fin.mk_le_mk.mpr (by omega))
    have hlt_c : s ⟨2 * i₁.1, by omega⟩ < s ⟨2 * i₁.1 + 1, by omega⟩ := (hs_osc i₁).1
    have hle_d : s ⟨2 * i₁.1 + 1, by omega⟩ ≤ s ⟨2 * i₂.1, by omega⟩ :=
      hs_mono (Fin.mk_le_mk.mpr (by omega))
    have hle_e : s ⟨2 * i₂.1, by omega⟩ ≤ q :=
      calc s ⟨2 * i₂.1, by omega⟩ ≤ p i₂ := (hpIcc i₂).1
        _ = q := hp2
    linarith
  calc k = (Finset.univ : Finset (Fin k)).card := (Finset.card_fin k).symm
    _ = ∑ q ∈ P, (Finset.univ.filter fun i : Fin k ↦ p i = q).card := by
        rw [← Finset.card_eq_sum_card_fiberwise (fun i _ ↦ hpP i)]
    _ ≤ ∑ _q ∈ P, 2 := Finset.sum_le_sum fun q _ ↦ hle_two q
    _ = 2 * P.card := by simp [Finset.sum_const, mul_comm]

lemma hasOscillations_of_hasUpcrossings {T a b : ℝ} (_hab : a < b) {x : ℝ → ℝ} {k : ℕ}
    (hk : HasUpcrossings T a b x k) :
    HasOscillations T (b - a) x k := by
  rw [hasUpcrossings_def] at hk
  rw [hasOscillations_def]
  rcases hk with ⟨t, ht_mono, ht_Icc, ht_up⟩
  refine ⟨t, ht_mono.monotone, ht_Icc, fun i ↦ ⟨ht_mono (Fin.mk_lt_mk.mpr (by omega)), ?_⟩⟩
  have h1 := (ht_up i).1
  have h2 := (ht_up i).2
  rw [lt_abs]
  left
  linarith

/-- Every càdlàg function on `[0, T]` (`0 ≤ T`) has only finitely many upcrossings of levels
`a < b`. -/
theorem bddAbove_hasUpcrossings_of_isCadlagOn {T a b : ℝ} (hT : 0 ≤ T) (hab : a < b)
    {x : ℝ → ℝ} (hx : IsCadlagOn T x) :
    BddAbove {k : ℕ | HasUpcrossings T a b x k} := by
  rcases bddAbove_hasOscillations_of_isCadlagOn hT (sub_pos.mpr hab) hx with ⟨M, hM⟩
  exact ⟨M, fun k hk ↦ hM (hasOscillations_of_hasUpcrossings hab hk)⟩

/-- Upcrossings bound oscillations: `N^{a,b}(x) ≤ N_{b - a}(x)`. -/
theorem upcrossingsOn_le_oscillationsOn {T a b : ℝ} (hT : 0 ≤ T) (hab : a < b)
    {x : ℝ → ℝ} (hx : IsCadlagOn T x) :
    upcrossingsOn T a b x ≤ oscillationsOn T (b - a) x := by
  rw [upcrossingsOn_def, oscillationsOn_def]
  refine csSup_le ?_ ?_
  · refine ⟨0, ?_⟩
    change HasUpcrossings T a b x 0
    rw [hasUpcrossings_def]
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i⟩
  · intro k hk
    exact le_csSup (bddAbove_hasOscillations_of_isCadlagOn hT (sub_pos.mpr hab) hx)
      (hasOscillations_of_hasUpcrossings hab hk)

/-- Bounding `N_η(x)` in terms of uniform norm `M` and upcrossings across a finite grid of mesh
`η / 3`. -/
theorem oscillationsOn_le_of_bounded_upcrossings {T η M : ℝ} (hT : 0 ≤ T) (hη : 0 < η)
    (_hM : 0 ≤ M) {N : ℕ} (hN : 2 * M < (N : ℝ) * (η / 3))
    {x : ℝ → ℝ} (hx : IsCadlagOn T x) (hxM : ∀ t ∈ Set.Icc (0 : ℝ) T, |x t| ≤ M) :
    oscillationsOn T η x ≤
      ∑ r ∈ Finset.range N,
        (2 * upcrossingsOn T (-M + (r : ℝ) * (η / 3)) (-M + ((r : ℝ) + 1) * (η / 3)) x + 1) := by
  let level : ℕ → ℝ := fun r ↦ -M + (r : ℝ) * (η / 3)
  have hlevel_lt : ∀ r : ℕ, level r < level (r + 1) := fun r ↦ by
    simp only [level]
    push_cast
    linarith
  rw [oscillationsOn_def]
  refine csSup_le ?_ ?_
  · refine ⟨0, ?_⟩
    change HasOscillations T η x 0
    rw [hasOscillations_def]
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i⟩
  · intro k hk
    change HasOscillations T η x k at hk
    rw [hasOscillations_def] at hk
    rcases hk with ⟨s, hs_mono, hs_Icc, hs_osc⟩
    have hsplit : ∀ i : Fin k, ∃ r ∈ Finset.range N,
        (x (s ⟨2 * i.1, by omega⟩) < level r ∧ level (r + 1) < x (s ⟨2 * i.1 + 1, by omega⟩)) ∨
        (level (r + 1) < x (s ⟨2 * i.1, by omega⟩) ∧ x (s ⟨2 * i.1 + 1, by omega⟩) < level r) := by
      intro i
      let u := x (s ⟨2 * i.1, by omega⟩)
      let v := x (s ⟨2 * i.1 + 1, by omega⟩)
      have huM : |u| ≤ M := hxM _ (hs_Icc ⟨2 * i.1, by omega⟩)
      have hvM : |v| ≤ M := hxM _ (hs_Icc ⟨2 * i.1 + 1, by omega⟩)
      rcases abs_le.mp huM with ⟨hu_lo, hu_hi⟩
      rcases abs_le.mp hvM with ⟨hv_lo, hv_hi⟩
      have hosc : η < |v - u| := (hs_osc i).2
      rcases lt_abs.mp hosc with hup | hdn
      · let r : ℕ := Nat.floor ((u + M) / (η / 3)) + 1
        have hq_nn : 0 ≤ (u + M) / (η / 3) := div_nonneg (by linarith) (by positivity)
        have hr_gt : u < level r := by
          have h1 : (u + M) / (η / 3) < (r : ℝ) := by
            simpa [r, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((u + M) / (η / 3))
          have h2 : u + M < (r : ℝ) * (η / 3) := (div_lt_iff₀ (by positivity)).mp h1
          simp only [level]
          linarith
        have hr_le : level r ≤ u + η / 3 := by
          have h1 : (Nat.floor ((u + M) / (η / 3)) : ℝ) ≤ (u + M) / (η / 3) := Nat.floor_le hq_nn
          have h2 : (Nat.floor ((u + M) / (η / 3)) : ℝ) * (η / 3) ≤ u + M :=
            (le_div_iff₀ (by positivity)).mp h1
          simp only [level, r, Nat.cast_add, Nat.cast_one]
          linarith
        have hr1_lt : level (r + 1) < v := by
          have h1 : level (r + 1) = level r + η / 3 := by
            simp only [level]
            push_cast
            ring
          linarith
        have hrN : r < N := by
          by_contra hge
          push Not at hge
          have h1 : (N : ℝ) * (η / 3) ≤ (r : ℝ) * (η / 3) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hge) (by positivity)
          have h2 : level r ≤ level (r + 1) := (hlevel_lt r).le
          have h3 : (r : ℝ) * (η / 3) = level r + M := by simp [level]
          linarith
        exact ⟨r, Finset.mem_range.mpr hrN, Or.inl ⟨hr_gt, hr1_lt⟩⟩
      · let r : ℕ := Nat.floor ((v + M) / (η / 3)) + 1
        have hq_nn : 0 ≤ (v + M) / (η / 3) := div_nonneg (by linarith) (by positivity)
        have hr_gt : v < level r := by
          have h1 : (v + M) / (η / 3) < (r : ℝ) := by
            simpa [r, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((v + M) / (η / 3))
          have h2 : v + M < (r : ℝ) * (η / 3) := (div_lt_iff₀ (by positivity)).mp h1
          simp only [level]
          linarith
        have hr_le : level r ≤ v + η / 3 := by
          have h1 : (Nat.floor ((v + M) / (η / 3)) : ℝ) ≤ (v + M) / (η / 3) := Nat.floor_le hq_nn
          have h2 : (Nat.floor ((v + M) / (η / 3)) : ℝ) * (η / 3) ≤ v + M :=
            (le_div_iff₀ (by positivity)).mp h1
          simp only [level, r, Nat.cast_add, Nat.cast_one]
          linarith
        have hr1_lt : level (r + 1) < u := by
          have h1 : level (r + 1) = level r + η / 3 := by
            simp only [level]
            push_cast
            ring
          linarith
        have hrN : r < N := by
          by_contra hge
          push Not at hge
          have h1 : (N : ℝ) * (η / 3) ≤ (r : ℝ) * (η / 3) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hge) (by positivity)
          have h2 : level r ≤ level (r + 1) := (hlevel_lt r).le
          have h3 : (r : ℝ) * (η / 3) = level r + M := by simp [level]
          linarith
        exact ⟨r, Finset.mem_range.mpr hrN, Or.inr ⟨hr1_lt, hr_gt⟩⟩
    let upIdx : ℕ → Finset (Fin k) := fun r ↦
      Finset.univ.filter fun i ↦
        x (s ⟨2 * i.1, by omega⟩) < level r ∧ level (r + 1) < x (s ⟨2 * i.1 + 1, by omega⟩)
    let downIdx : ℕ → Finset (Fin k) := fun r ↦
      Finset.univ.filter fun i ↦
        level (r + 1) < x (s ⟨2 * i.1, by omega⟩) ∧ x (s ⟨2 * i.1 + 1, by omega⟩) < level r
    have hup_le : ∀ r : ℕ, (upIdx r).card ≤ upcrossingsOn T (level r) (level (r + 1)) x := by
      intro r
      let m := (upIdx r).card
      let e : Fin m ≃o (upIdx r) := (upIdx r).orderIsoOfFin rfl
      have hhas : HasUpcrossings T (level r) (level (r + 1)) x m := by
        rw [hasUpcrossings_def]
        let t : Fin (2 * m) → ℝ := fun j ↦
          if j.1 % 2 = 0 then s ⟨2 * (e ⟨j.1 / 2, by omega⟩).1.1, by omega⟩
          else s ⟨2 * (e ⟨j.1 / 2, by omega⟩).1.1 + 1, by omega⟩
        refine ⟨t, ?_, ?_, ?_⟩
        · have hstep : ∀ (j : ℕ) (hj : j + 1 < 2 * m),
              t ⟨j, by omega⟩ < t ⟨j + 1, hj⟩ := by
            intro j hj
            have hmod : j % 2 = 0 ∨ j % 2 = 1 := Nat.mod_two_eq_zero_or_one j
            rcases hmod with hj0 | hj1
            · have hj1_mod : (j + 1) % 2 = 1 := by omega
              have hdiv : (j + 1) / 2 = j / 2 := by omega
              simp only [t, hj0, ↓reduceIte, hj1_mod, hdiv]
              exact (hs_osc (e ⟨j / 2, by omega⟩).1).1
            · have hj1_mod : (j + 1) % 2 = 0 := by omega
              have hdiv : (j + 1) / 2 = j / 2 + 1 := by omega
              simp only [t, hj1, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, hj1_mod, hdiv]
              have hlt_e : (e ⟨j / 2, by omega⟩).1 < (e ⟨j / 2 + 1, by omega⟩).1 :=
                e.strictMono (Fin.mk_lt_mk.mpr (by omega))
              have hle_s : s ⟨2 * (e ⟨j / 2, by omega⟩).1.1 + 1, by omega⟩ ≤
                  s ⟨2 * (e ⟨j / 2 + 1, by omega⟩).1.1, by omega⟩ :=
                hs_mono (Fin.mk_le_mk.mpr (by omega))
              refine lt_of_le_of_ne hle_s ?_
              intro heq
              have hmem1 := (Finset.mem_filter.mp (e ⟨j / 2, by omega⟩).2).2
              have hmem2 := (Finset.mem_filter.mp (e ⟨j / 2 + 1, by omega⟩).2).2
              rw [heq] at hmem1
              linarith [hlevel_lt r, hmem1.2, hmem2.1]
          intro a b hab
          have hchain : ∀ d : ℕ, ∀ (a₀ b₀ : Fin (2 * m)),
              b₀.1 = a₀.1 + d + 1 → t a₀ < t b₀ := by
            intro d
            induction d with
            | zero =>
              intro a₀ b₀ hbeq
              have heq : t b₀ = t ⟨a₀.1 + 1, by omega⟩ := congrArg t (Fin.ext hbeq)
              rw [heq]
              exact hstep a₀.1 (by omega)
            | succ d ih =>
              intro a₀ b₀ hbeq
              have hlt1 : t a₀ < t ⟨a₀.1 + d + 1, by omega⟩ :=
                ih a₀ ⟨a₀.1 + d + 1, by omega⟩ rfl
              have hlt2 : t ⟨a₀.1 + d + 1, by omega⟩ < t b₀ := by
                have heq : t b₀ = t ⟨(a₀.1 + d + 1) + 1, by omega⟩ :=
                  congrArg t (Fin.ext (by omega))
                rw [heq]
                exact hstep (a₀.1 + d + 1) (by omega)
              exact hlt1.trans hlt2
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp hab)
          exact hchain d a b (by omega)
        · intro j
          by_cases hj : j.1 % 2 = 0 <;> simp [t, hj, hs_Icc]
        · intro i
          have hmem := (Finset.mem_filter.mp (e i).2).2
          have h1 : (2 * i.1) % 2 = 0 := by omega
          have h2 : (2 * i.1 + 1) % 2 = 1 := by omega
          have hd1 : (2 * i.1) / 2 = i.1 := by omega
          have hd2 : (2 * i.1 + 1) / 2 = i.1 := by omega
          simpa [t, h1, h2, hd1, hd2] using hmem
      rw [upcrossingsOn_def]
      exact le_csSup (bddAbove_hasUpcrossings_of_isCadlagOn hT (hlevel_lt r) hx) hhas
    have hdown_le :
        ∀ r : ℕ, (downIdx r).card ≤ upcrossingsOn T (level r) (level (r + 1)) x + 1 := by
      intro r
      let m := (downIdx r).card
      by_cases hm : m ≤ 1
      · exact hm.trans (Nat.le_add_left 1 _)
      · push Not at hm
        let e : Fin m ≃o (downIdx r) := (downIdx r).orderIsoOfFin rfl
        have hhas : HasUpcrossings T (level r) (level (r + 1)) x (m - 1) := by
          rw [hasUpcrossings_def]
          let t : Fin (2 * (m - 1)) → ℝ := fun j ↦
            if j.1 % 2 = 0 then s ⟨2 * (e ⟨j.1 / 2, by omega⟩).1.1 + 1, by omega⟩
            else s ⟨2 * (e ⟨j.1 / 2 + 1, by omega⟩).1.1, by omega⟩
          refine ⟨t, ?_, ?_, ?_⟩
          · have hstep : ∀ (j : ℕ) (hj : j + 1 < 2 * (m - 1)),
                t ⟨j, by omega⟩ < t ⟨j + 1, hj⟩ := by
              intro j hj
              have hmod : j % 2 = 0 ∨ j % 2 = 1 := Nat.mod_two_eq_zero_or_one j
              rcases hmod with hj0 | hj1
              · have hj1_mod : (j + 1) % 2 = 1 := by omega
                have hdiv : (j + 1) / 2 = j / 2 := by omega
                simp only [t, hj0, ↓reduceIte, hj1_mod, hdiv, one_ne_zero]
                have hlt_e : (e ⟨j / 2, by omega⟩).1 < (e ⟨j / 2 + 1, by omega⟩).1 :=
                  e.strictMono (Fin.mk_lt_mk.mpr (by omega))
                have hle_s : s ⟨2 * (e ⟨j / 2, by omega⟩).1.1 + 1, by omega⟩ ≤
                    s ⟨2 * (e ⟨j / 2 + 1, by omega⟩).1.1, by omega⟩ :=
                  hs_mono (Fin.mk_le_mk.mpr (by omega))
                refine lt_of_le_of_ne hle_s ?_
                intro heq
                have hmem1 := (Finset.mem_filter.mp (e ⟨j / 2, by omega⟩).2).2
                have hmem2 := (Finset.mem_filter.mp (e ⟨j / 2 + 1, by omega⟩).2).2
                rw [heq] at hmem1
                linarith [hlevel_lt r, hmem1.2, hmem2.1]
              · have hj1_mod : (j + 1) % 2 = 0 := by omega
                have hdiv : (j + 1) / 2 = j / 2 + 1 := by omega
                simp only [t, hj1, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, hj1_mod, hdiv]
                exact (hs_osc (e ⟨j / 2 + 1, by omega⟩).1).1
            intro a b hab
            have hchain : ∀ d : ℕ, ∀ (a₀ b₀ : Fin (2 * (m - 1))),
                b₀.1 = a₀.1 + d + 1 → t a₀ < t b₀ := by
              intro d
              induction d with
              | zero =>
                intro a₀ b₀ hbeq
                have heq : t b₀ = t ⟨a₀.1 + 1, by omega⟩ := congrArg t (Fin.ext hbeq)
                rw [heq]
                exact hstep a₀.1 (by omega)
              | succ d ih =>
                intro a₀ b₀ hbeq
                have hlt1 : t a₀ < t ⟨a₀.1 + d + 1, by omega⟩ :=
                  ih a₀ ⟨a₀.1 + d + 1, by omega⟩ rfl
                have hlt2 : t ⟨a₀.1 + d + 1, by omega⟩ < t b₀ := by
                  have heq : t b₀ = t ⟨(a₀.1 + d + 1) + 1, by omega⟩ :=
                    congrArg t (Fin.ext (by omega))
                  rw [heq]
                  exact hstep (a₀.1 + d + 1) (by omega)
                exact hlt1.trans hlt2
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp hab)
            exact hchain d a b (by omega)
          · intro j
            by_cases hj : j.1 % 2 = 0 <;> simp [t, hj, hs_Icc]
          · intro i
            have hmem1 := (Finset.mem_filter.mp (e ⟨i.1, by omega⟩).2).2
            have hmem2 := (Finset.mem_filter.mp (e ⟨i.1 + 1, by omega⟩).2).2
            have h1 : (2 * i.1) % 2 = 0 := by omega
            have h2 : (2 * i.1 + 1) % 2 = 1 := by omega
            have hd1 : (2 * i.1) / 2 = i.1 := by omega
            have hd2 : (2 * i.1 + 1) / 2 = i.1 := by omega
            simp only [t, h1, ↓reduceIte, h2, show (1 : ℕ) ≠ 0 by omega, hd1, hd2]
            exact ⟨hmem1.2, hmem2.1⟩
        have hle : m - 1 ≤ upcrossingsOn T (level r) (level (r + 1)) x := by
          rw [upcrossingsOn_def]
          exact le_csSup (bddAbove_hasUpcrossings_of_isCadlagOn hT (hlevel_lt r) hx) hhas
        omega
    have hcov_univ : (Finset.univ : Finset (Fin k)) ⊆
        (Finset.range N).biUnion (fun r ↦ upIdx r ∪ downIdx r) := by
      intro i _
      rcases hsplit i with ⟨r, hrN, hup | hdn⟩
      · exact Finset.mem_biUnion.mpr ⟨r, hrN,
          Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hup⟩)⟩
      · exact Finset.mem_biUnion.mpr ⟨r, hrN,
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdn⟩)⟩
    calc k = (Finset.univ : Finset (Fin k)).card := (Finset.card_fin k).symm
      _ ≤ ((Finset.range N).biUnion (fun r ↦ upIdx r ∪ downIdx r)).card :=
        Finset.card_le_card hcov_univ
      _ ≤ ∑ r ∈ Finset.range N, (upIdx r ∪ downIdx r).card := Finset.card_biUnion_le
      _ ≤ ∑ r ∈ Finset.range N, ((upIdx r).card + (downIdx r).card) :=
        Finset.sum_le_sum fun r _ ↦ Finset.card_union_le _ _
      _ ≤ ∑ r ∈ Finset.range N, (2 * upcrossingsOn T (level r) (level (r + 1)) x + 1) := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have h1 := hup_le r
        have h2 := hdown_le r
        omega
      _ = ∑ r ∈ Finset.range N,
          (2 * upcrossingsOn T (-M + (r : ℝ) * (η / 3))
            (-M + ((r : ℝ) + 1) * (η / 3)) x + 1) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [level, Nat.cast_add, Nat.cast_one]

end UniformNormAndOscillations

section StepApproximations

private lemma sum_fin_succ_sub {n : ℕ} (c : Fin (n + 1) → ℝ) :
    c 0 + ∑ j : Fin n, (c j.succ - c j.castSucc) = c ⟨n, Nat.lt_succ_self n⟩ := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun i ↦ c i.castSucc)
    have h0 : c (Fin.castSucc (0 : Fin (m + 1))) = c 0 := congrArg c (Fin.ext rfl)
    have hsucc : ∀ i : Fin m, c (i.succ.castSucc) = c (i.castSucc.succ) := fun i ↦
      congrArg c (Fin.ext rfl)
    have hm1 : c (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).castSucc =
        c (Fin.last m).castSucc := congrArg c (Fin.ext rfl)
    have hm2 : c (Fin.last m).succ = c ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ :=
      congrArg c (Fin.ext rfl)
    simp_rw [hsucc] at hih
    linarith

/-- Piecewise-constant càdlàg step function with initial value `c 0` and jumps `c (j+1) - c j`
at times `τ (j+1)`. If jump times coincide (`τ j = τ (j+1)`), consecutive jumps telescope
automatically. -/
@[nolint defsWithUnderscore]
noncomputable def stepCadlag {n : ℕ} (τ c : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  c 0 + ∑ j : Fin n, if τ j.succ ≤ t then c j.succ - c j.castSucc else 0

/-- Explicit unfolding of `stepCadlag`. -/
lemma stepCadlag_def {n : ℕ} (τ c : Fin (n + 1) → ℝ) (t : ℝ) :
    stepCadlag τ c t = c 0 + ∑ j : Fin n, if τ j.succ ≤ t then c j.succ - c j.castSucc else 0 := by
  unfold stepCadlag
  rfl

lemma isCadlagOn_indicator_Ici (T a r : ℝ) :
    IsCadlagOn T (fun t ↦ if a ≤ t then r else 0) := by
  rw [isCadlagOn_def]
  constructor
  · intro t _ht
    rw [ContinuousWithinAt]
    by_cases hat : a ≤ t
    · simp only [hat, ↓reduceIte]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : a ≤ s := hat.trans (le_of_lt hs)
      simp [hs']
    · have hta : t < a := lt_of_not_ge hat
      simp only [hat, ↓reduceIte]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hta] with s hs
      have hnot : ¬ a ≤ s := not_le.mpr hs.2
      simp [hnot]
  · intro t _ht
    by_cases hta : t ≤ a
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hnot : ¬ a ≤ s := not_le.mpr (lt_of_lt_of_le hs hta)
      simp [hnot]
    · have hat : a < t := lt_of_not_ge hta
      refine ⟨r, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hat] with s hs
      simp [hs.1.le]

lemma isCadlagOn_sum {T : ℝ} {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IsCadlagOn T (f i)) :
    IsCadlagOn T (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using ⟨fun _ _ ↦ continuousWithinAt_const, fun _ _ ↦ ⟨0, tendsto_const_nhds⟩⟩
  | @insert a s ha ih =>
    have hsum : (fun t ↦ ∑ i ∈ insert a s, f i t) =
        fun t ↦ f a t + ∑ i ∈ s, f i t := by
      ext t
      exact Finset.sum_insert ha
    rw [hsum]
    exact isCadlagOn_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every `stepCadlag` function is càdlàg on `[0, T]`. -/
theorem isCadlagOn_stepCadlag {n : ℕ} (T : ℝ) (τ c : Fin (n + 1) → ℝ) :
    IsCadlagOn T (stepCadlag τ c) := by
  unfold stepCadlag
  refine isCadlagOn_add
    ⟨fun _ _ ↦ continuousWithinAt_const, fun _ _ ↦ ⟨c 0, tendsto_const_nhds⟩⟩ ?_
  refine isCadlagOn_sum (Finset.univ : Finset (Fin n))
    (fun j t ↦ if τ j.succ ≤ t then c j.succ - c j.castSucc else 0)
    fun j _ ↦ isCadlagOn_indicator_Ici T (τ j.succ) (c j.succ - c j.castSucc)

lemma stepCadlag_eq_of_Ico {n : ℕ} {τ c : Fin (n + 1) → ℝ} (hτ_mono : Monotone τ)
    {j : Fin n} {t : ℝ} (hlo : τ j.castSucc ≤ t) (hhi : t < τ j.succ) :
    stepCadlag τ c t = c j.castSucc := by
  unfold stepCadlag
  have hsum : (∑ i : Fin n, if τ i.succ ≤ t then c i.succ - c i.castSucc else 0) =
      ∑ i : Fin n, if i.1 < j.1 then c i.succ - c i.castSucc else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hij : i.1 < j.1
    · have hi_le : i.succ ≤ j.castSucc := Fin.mk_le_mk.mpr (by omega)
      have hτ_le : τ i.succ ≤ t := (hτ_mono hi_le).trans hlo
      simp [hij, hτ_le]
    · have hj_le : j.succ ≤ i.succ := Fin.mk_le_mk.mpr (by omega)
      have hnot : ¬ τ i.succ ≤ t := not_le.mpr (lt_of_lt_of_le hhi (hτ_mono hj_le))
      simp [hij, hnot]
  rw [hsum]
  have htele : ∀ (m : ℕ) (hm : m ≤ n),
      c 0 + ∑ i : Fin n, (if i.1 < m then c i.succ - c i.castSucc else 0) =
        c ⟨m, by omega⟩ := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : (∑ i : Fin n, if i.1 < m + 1 then c i.succ - c i.castSucc else 0) =
          (∑ i : Fin n, if i.1 < m then c i.succ - c i.castSucc else 0) +
            (c ⟨m + 1, by omega⟩ - c ⟨m, by omega⟩) := by
        have hstep : ∀ i : Fin n,
            (if i.1 < m + 1 then c i.succ - c i.castSucc else 0) =
              (if i.1 < m then c i.succ - c i.castSucc else 0) +
                (if i.1 = m then c i.succ - c i.castSucc else 0) := by
          intro i
          by_cases h1 : i.1 < m <;> by_cases h2 : i.1 = m <;> simp [h1, h2] <;> omega
        simp_rw [hstep, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single ⟨m, by omega⟩]
        · simp
        · intro i _ hi_ne
          have hne : i.1 ≠ m := fun h ↦ hi_ne (Fin.ext h)
          simp [hne]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      have ihm := ih (by omega)
      linarith
  have hc_eq : c ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self n)⟩ = c j.castSucc :=
    congrArg c (Fin.ext rfl)
  rw [← hc_eq]
  exact htele j.1 (Nat.le_of_lt j.2)

lemma stepCadlag_eq_last_of_le {n : ℕ} {τ c : Fin (n + 1) → ℝ} (hτ_mono : Monotone τ)
    {t : ℝ} (ht : τ ⟨n, Nat.lt_succ_self n⟩ ≤ t) :
    stepCadlag τ c t = c ⟨n, Nat.lt_succ_self n⟩ := by
  unfold stepCadlag
  have hsum : (∑ j : Fin n, if τ j.succ ≤ t then c j.succ - c j.castSucc else 0) =
      ∑ j : Fin n, (c j.succ - c j.castSucc) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_le : j.succ ≤ ⟨n, Nat.lt_succ_self n⟩ := Fin.mk_le_mk.mpr (by omega)
    have hτ_le : τ j.succ ≤ t := (hτ_mono hj_le).trans ht
    simp [hτ_le]
  rw [hsum]
  exact sum_fin_succ_sub c

lemma stepCadlag_mem_range_c {n : ℕ} {τ c : Fin (n + 1) → ℝ} (hτ_mono : Monotone τ)
    (t : ℝ) : ∃ j : Fin (n + 1), stepCadlag τ c t = c j := by
  by_cases htop : τ ⟨n, Nat.lt_succ_self n⟩ ≤ t
  · exact ⟨⟨n, Nat.lt_succ_self n⟩, stepCadlag_eq_last_of_le hτ_mono htop⟩
  · by_cases hbot : t < τ 0
    · refine ⟨0, ?_⟩
      unfold stepCadlag
      have hzero : ∀ j : Fin n, ¬ τ j.succ ≤ t := fun j ↦
        not_le.mpr (lt_of_lt_of_le hbot (hτ_mono (Fin.zero_le _)))
      simp [hzero]
    · push Not at htop hbot
      let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ t < τ j.succ
      have hS_ne : S.Nonempty := by
        induction n with
        | zero =>
          exfalso
          have h0 : τ 0 = τ ⟨0, Nat.lt_succ_self 0⟩ := rfl
          linarith
        | succ m _ =>
          refine ⟨⟨m, Nat.lt_succ_self m⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htop⟩⟩
      let j₀ := S.min' hS_ne
      have hj₀_mem := S.min'_mem hS_ne
      have hj₀_hi : t < τ j₀.succ := (Finset.mem_filter.mp hj₀_mem).2
      have hj₀_lo : τ j₀.castSucc ≤ t := by
        by_cases hj₀0 : j₀.1 = 0
        · have heq : j₀.castSucc = 0 := Fin.ext hj₀0
          rw [heq]
          exact hbot
        · have hj₀_lt : j₀.1 < n := j₀.2
          let jprev : Fin n := ⟨j₀.1 - 1, by omega⟩
          have hjprev_lt : jprev < j₀ := by
            rw [Fin.lt_def]
            dsimp only [jprev]
            exact Nat.sub_lt (Nat.pos_of_ne_zero hj₀0) one_pos
          have hnot_mem : jprev ∉ S := fun h ↦ not_lt_of_ge (S.min'_le jprev h) hjprev_lt
          have hle : τ jprev.succ ≤ t := by
            by_contra hlt
            exact hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩)
          have heq : j₀.castSucc = jprev.succ := by
            rw [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
            dsimp only [jprev]
            exact (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj₀0)).symm
          rwa [heq]
      exact ⟨j₀.castSucc, stepCadlag_eq_of_Ico hτ_mono hj₀_lo hj₀_hi⟩

lemma eVariationOn_add_le (f g : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun t ↦ f t + g t) s ≤ eVariationOn f s + eVariationOn g s := by
  refine iSup_le fun p ↦ ?_
  calc ∑ i ∈ Finset.range p.1,
        edist (f (p.2.1 (i + 1)) + g (p.2.1 (i + 1))) (f (p.2.1 i) + g (p.2.1 i))
      ≤ ∑ i ∈ Finset.range p.1,
          (edist (f (p.2.1 (i + 1))) (f (p.2.1 i)) +
            edist (g (p.2.1 (i + 1))) (g (p.2.1 i))) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [edist_dist, dist_eq_norm, Real.norm_eq_abs]
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have htri := abs_add_le (f (p.2.1 (i + 1)) - f (p.2.1 i)) (g (p.2.1 (i + 1)) - g (p.2.1 i))
        have heq : f (p.2.1 (i + 1)) + g (p.2.1 (i + 1)) - (f (p.2.1 i) + g (p.2.1 i)) =
            (f (p.2.1 (i + 1)) - f (p.2.1 i)) + (g (p.2.1 (i + 1)) - g (p.2.1 i)) := by ring
        rwa [heq]
    _ = (∑ i ∈ Finset.range p.1, edist (f (p.2.1 (i + 1))) (f (p.2.1 i))) +
          (∑ i ∈ Finset.range p.1, edist (g (p.2.1 (i + 1))) (g (p.2.1 i))) :=
        Finset.sum_add_distrib
    _ ≤ eVariationOn f s + eVariationOn g s :=
        add_le_add
          (le_iSup (fun q ↦ ∑ i ∈ Finset.range q.1, edist (f (q.2.1 (i + 1))) (f (q.2.1 i))) p)
          (le_iSup (fun q ↦ ∑ i ∈ Finset.range q.1, edist (g (q.2.1 (i + 1))) (g (q.2.1 i))) p)

lemma eVariationOn_sum_le {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun t ↦ ∑ i ∈ S, f i t) s ≤ ∑ i ∈ S, eVariationOn (f i) s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [eVariationOn.constant_on (fun _ ⟨_, _, ha⟩ _ ⟨_, _, hb⟩ ↦ by rw [← ha, ← hb])]
  | @insert a S ha ih =>
    have hfn : (fun t ↦ ∑ i ∈ insert a S, f i t) = fun t ↦ f a t + ∑ i ∈ S, f i t := by
      ext t
      exact Finset.sum_insert ha
    rw [hfn, Finset.sum_insert ha]
    exact (eVariationOn_add_le (f a) (fun t ↦ ∑ i ∈ S, f i t) s).trans
      (add_le_add le_rfl ih)

lemma eVariationOn_indicator_Ici_le (a r : ℝ) (s : Set ℝ) :
    eVariationOn (fun t ↦ if a ≤ t then r else 0) s ≤ ENNReal.ofReal |r| := by
  let f : ℝ → ℝ := fun t ↦ if a ≤ t then r else 0
  refine iSup_le fun p ↦ ?_
  by_cases hex : ∃ i ∈ Finset.range p.1, f (p.2.1 (i + 1)) ≠ f (p.2.1 i)
  · rcases hex with ⟨i₀, hi₀_mem, hi₀_ne⟩
    have hi₀_lt : p.2.1 i₀ < a ∧ a ≤ p.2.1 (i₀ + 1) := by
      have hmono := p.2.2.1
      have hle : p.2.1 i₀ ≤ p.2.1 (i₀ + 1) := hmono (Nat.le_succ i₀)
      by_cases h1 : a ≤ p.2.1 i₀
      · have h2 : a ≤ p.2.1 (i₀ + 1) := h1.trans hle
        exfalso; exact hi₀_ne (by simp [f, h1, h2])
      · by_cases h2 : a ≤ p.2.1 (i₀ + 1)
        · exact ⟨lt_of_not_ge h1, h2⟩
        · exfalso; exact hi₀_ne (by simp [f, h1, h2])
    have hsum : (∑ i ∈ Finset.range p.1, edist (f (p.2.1 (i + 1))) (f (p.2.1 i))) =
        edist (f (p.2.1 (i₀ + 1))) (f (p.2.1 i₀)) := by
      refine Finset.sum_eq_single i₀ ?_ (fun h ↦ absurd hi₀_mem h)
      intro i _ hi_ne
      rcases lt_or_gt_of_ne hi_ne with hlt | hgt
      · have hle1 : p.2.1 i ≤ p.2.1 i₀ := p.2.2.1 (by omega)
        have hle2 : p.2.1 (i + 1) ≤ p.2.1 i₀ := p.2.2.1 (by omega)
        have h1 : ¬ a ≤ p.2.1 i := not_le.mpr (lt_of_le_of_lt hle1 hi₀_lt.1)
        have h2 : ¬ a ≤ p.2.1 (i + 1) := not_le.mpr (lt_of_le_of_lt hle2 hi₀_lt.1)
        simp [f, h1, h2]
      · have hle1 : p.2.1 (i₀ + 1) ≤ p.2.1 i := p.2.2.1 (by omega)
        have hle2 : p.2.1 (i₀ + 1) ≤ p.2.1 (i + 1) := p.2.2.1 (by omega)
        have h1 : a ≤ p.2.1 i := hi₀_lt.2.trans hle1
        have h2 : a ≤ p.2.1 (i + 1) := hi₀_lt.2.trans hle2
        simp [f, h1, h2]
    rw [hsum]
    have h1 : ¬ a ≤ p.2.1 i₀ := not_le.mpr hi₀_lt.1
    have h2 : a ≤ p.2.1 (i₀ + 1) := hi₀_lt.2
    simp [f, h1, h2, edist_dist]
  · push Not at hex
    have hzero : (∑ i ∈ Finset.range p.1, edist (f (p.2.1 (i + 1))) (f (p.2.1 i))) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [hex i hi, edist_self]
    rw [hzero]
    exact bot_le

/-- Every `stepCadlag` function has finite total variation on `[0, T]`. -/
theorem totalVariationOn_stepCadlag_lt_top {n : ℕ} (T : ℝ) (τ c : Fin (n + 1) → ℝ) :
    totalVariationOn T (stepCadlag τ c) < ⊤ := by
  rw [totalVariationOn_def]
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ?_⟩
  have h1 : stepCadlag τ c =
      fun t ↦ c 0 + ∑ j : Fin n, (if τ j.succ ≤ t then c j.succ - c j.castSucc else 0) :=
    rfl
  rw [h1]
  refine lt_of_le_of_lt (eVariationOn_add_le _ _ _) ?_
  have hconst : eVariationOn (fun _ : ℝ ↦ c 0) (Set.Icc (0 : ℝ) T) = 0 :=
    eVariationOn.constant_on (fun _ ⟨_, _, ha⟩ _ ⟨_, _, hb⟩ ↦ by rw [← ha, ← hb])
  rw [hconst, zero_add]
  refine lt_of_le_of_lt (eVariationOn_sum_le Finset.univ _ _) ?_
  refine lt_of_le_of_lt (Finset.sum_le_sum fun j _ ↦
    eVariationOn_indicator_Ici_le (τ j.succ) (c j.succ - c j.castSucc) (Set.Icc (0 : ℝ) T)) ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  exact ENNReal.ofReal_lt_top

/-- First exit time after `a` where `x` deviates from `x a` by strictly more than `ε`, truncated
at `T`. -/
@[nolint defsWithUnderscore]
noncomputable def nextStop (T ε : ℝ) (x : ℝ → ℝ) (a : ℝ) : ℝ :=
  sInf ({t ∈ Set.Icc a T | ε < |x t - x a|} ∪ {T})

lemma nextStop_mem_Icc {T ε : ℝ} {x : ℝ → ℝ} {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) T) :
    nextStop T ε x a ∈ Set.Icc a T := by
  unfold nextStop
  have hne : ({t ∈ Set.Icc a T | ε < |x t - x a|} ∪ {T}).Nonempty := ⟨T, Or.inr rfl⟩
  have hbdd : BddBelow ({t ∈ Set.Icc a T | ε < |x t - x a|} ∪ {T}) := by
    refine ⟨a, fun t ht ↦ ?_⟩
    rcases ht with ht | rfl
    · exact ht.1.1
    · exact ha.2
  refine ⟨le_csInf hne fun t ht ↦ ?_, csInf_le hbdd (Or.inr rfl)⟩
  rcases ht with ht | rfl
  · exact ht.1.1
  · exact ha.2

lemma abs_sub_le_of_lt_nextStop {T ε : ℝ} (_hε : 0 < ε) {x : ℝ → ℝ} {a t : ℝ}
    (ha : a ≤ t) (ht : t < nextStop T ε x a) (htT : t ≤ T) :
    |x t - x a| ≤ ε := by
  by_contra hgt
  push Not at hgt
  have hmem : t ∈ {s ∈ Set.Icc a T | ε < |x s - x a|} ∪ {T} := Or.inl ⟨⟨ha, htT⟩, hgt⟩
  have hbdd : BddBelow ({s ∈ Set.Icc a T | ε < |x s - x a|} ∪ {T}) := by
    refine ⟨a, fun s hs ↦ ?_⟩
    rcases hs with hs | rfl
    · exact hs.1.1
    · exact ha.trans htT
  have hle : nextStop T ε x a ≤ t := csInf_le hbdd hmem
  linarith

lemma nextStop_gt_and_osc {T ε : ℝ} (hε : 0 < ε) {x : ℝ → ℝ} (hx : IsCadlagOn T x)
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) T) (hnext : nextStop T ε x a < T) :
    a < nextStop T ε x a ∧ ε / 2 < |x (nextStop T ε x a) - x a| := by
  have haT : a < T := lt_of_le_of_lt (nextStop_mem_Icc ha).1 hnext
  rw [isCadlagOn_def] at hx
  have hrc := hx.1 a ⟨ha.1, haT⟩
  have hball : ∀ᶠ s in 𝓝[>] a, |x s - x a| ≤ ε / 2 :=
    (Metric.tendsto_nhds.mp hrc.tendsto (ε / 2) (by positivity)).mono fun s hs ↦ by
      simpa [Real.dist_eq] using hs.le
  rcases mem_nhdsGT_iff_exists_Ioo_subset.mp hball with ⟨b, hab, hb⟩
  have ha_lt : a < nextStop T ε x a := by
    refine lt_of_lt_of_le (lt_min hab haT) (le_csInf ⟨T, Or.inr rfl⟩ fun s hs ↦ ?_)
    rcases hs with hs | rfl
    · by_contra hlt
      push Not at hlt
      have hlt' : s < b := lt_of_lt_of_le hlt (min_le_left _ _)
      change s ∈ Set.Icc a T ∧ ε < |x s - x a| at hs
      rcases eq_or_lt_of_le hs.1.1 with rfl | has
      · simp only [sub_self, abs_zero] at hs
        linarith [hs.2]
      · have hle : |x s - x a| ≤ ε / 2 := hb ⟨has, hlt'⟩
        linarith [hs.2]
    · exact min_le_right _ _
  let b₀ := nextStop T ε x a
  have hb₀_Ico : b₀ ∈ Set.Ico (0 : ℝ) T := ⟨ha.1.trans ha_lt.le, hnext⟩
  have hrc_b := hx.1 b₀ hb₀_Ico
  have hball_b : ∀ᶠ s in 𝓝[>] b₀, |x s - x b₀| < ε / 2 :=
    (Metric.tendsto_nhds.mp hrc_b.tendsto (ε / 2) (by positivity)).mono fun s hs ↦ by
      simpa [Real.dist_eq] using hs
  rcases mem_nhdsGT_iff_exists_Ioo_subset.mp hball_b with ⟨d, hbd, hd⟩
  have hnot_T : b₀ < min T d := lt_min hnext hbd
  rcases (csInf_lt_iff
    ⟨a, fun s hs ↦ by rcases hs with hs | rfl <;> [exact hs.1.1; exact ha.2]⟩
    ⟨T, Or.inr rfl⟩).mp hnot_T with ⟨u, hu_mem, hu_lt⟩
  have hu_osc : u ∈ {t ∈ Set.Icc a T | ε < |x t - x a|} := by
    rcases hu_mem with hu | hu_eq
    · exact hu
    · exfalso
      have huT : u = T := hu_eq
      linarith [min_le_left T d]
  have hu_ge : b₀ ≤ u :=
    csInf_le ⟨a, fun s hs ↦ by rcases hs with hs | rfl <;> [exact hs.1.1; exact ha.2]⟩ hu_mem
  have hub : |x u - x b₀| < ε / 2 := by
    rcases eq_or_lt_of_le hu_ge with rfl | hbu
    · simp only [sub_self, abs_zero]; positivity
    · exact hd ⟨hbu, lt_of_lt_of_le hu_lt (min_le_right T d)⟩
  have hosc : ε / 2 < |x b₀ - x a| := by
    have htri : |x u - x a| ≤ |x u - x b₀| + |x b₀ - x a| := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        abs_add_le (x u - x b₀) (x b₀ - x a)
    linarith [hu_osc.2]
  exact ⟨ha_lt, hosc⟩

/-- Any càdlàg function `x` on `[0, T]` (`0 ≤ T`) can be uniformly approximated within `ε > 0` by a
càdlàg finite-variation step function `stepCadlag τ c` with at most `oscillationsOn T (ε / 2) x + 1`
jumps, monotone jump times `τ j ∈ [0, T]` with `τ 0 = 0`, and values `c j` taken by `x` on
`[0, T]`. -/
theorem exists_stepCadlag_approx {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) {x : ℝ → ℝ}
    (hx : IsCadlagOn T x) :
    ∃ (τ c : Fin (oscillationsOn T (ε / 2) x + 2) → ℝ),
      Monotone τ ∧ τ 0 = 0 ∧ (∀ j, τ j ∈ Set.Icc (0 : ℝ) T) ∧
      (∀ j, ∃ t ∈ Set.Icc (0 : ℝ) T, c j = x t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, |x t - stepCadlag τ c t| ≤ ε) := by
  classical
  let K := oscillationsOn T (ε / 2) x
  let τnat : ℕ → ℝ := Nat.rec 0 (fun _ a ↦ nextStop T ε x a)
  have hτnat_Icc : ∀ k : ℕ, τnat k ∈ Set.Icc (0 : ℝ) T := by
    intro k
    induction k with
    | zero => exact ⟨le_rfl, hT⟩
    | succ k ih =>
      have hm := nextStop_mem_Icc (ε := ε) (x := x) ih
      exact ⟨ih.1.trans hm.1, hm.2⟩
  have hτnat_mono : Monotone τnat := monotone_nat_of_le_succ fun k ↦
    (nextStop_mem_Icc (hτnat_Icc k)).1
  have hτnat_hit : τnat (K + 1) = T := by
    by_contra hne
    have hlt_T : τnat (K + 1) < T := lt_of_le_of_ne (hτnat_Icc (K + 1)).2 hne
    have hstep_osc : ∀ j ≤ K,
        τnat j < τnat (j + 1) ∧ ε / 2 < |x (τnat (j + 1)) - x (τnat j)| := by
      intro j hj
      have hjT : τnat (j + 1) < T :=
        lt_of_le_of_lt (hτnat_mono (by omega : j + 1 ≤ K + 1)) hlt_T
      exact nextStop_gt_and_osc (by positivity) hx (hτnat_Icc j) hjT
    have hhas : HasOscillations T (ε / 2) x (K + 1) := by
      rw [hasOscillations_def]
      let s : Fin (2 * (K + 1)) → ℝ := fun j ↦
        if j.1 % 2 = 0 then τnat (j.1 / 2) else τnat (j.1 / 2 + 1)
      refine ⟨s, ?_, ?_, ?_⟩
      · refine fun a b hab ↦ ?_
        have hab' : a.1 ≤ b.1 := Fin.le_def.mp hab
        by_cases ha : a.1 % 2 = 0 <;> by_cases hb : b.1 % 2 = 0 <;>
          simp only [s, ha, hb, ↓reduceIte]
        · exact hτnat_mono (Nat.div_le_div_right hab')
        · exact hτnat_mono ((Nat.div_le_div_right hab').trans (Nat.le_succ _))
        · exact hτnat_mono (show a.1 / 2 + 1 ≤ b.1 / 2 by omega)
        · exact hτnat_mono (Nat.succ_le_succ (Nat.div_le_div_right hab'))
      · intro j
        by_cases hj : j.1 % 2 = 0 <;> simp [s, hj, hτnat_Icc]
      · intro i
        have h1 : (2 * i.1) % 2 = 0 := by omega
        have h2 : (2 * i.1 + 1) % 2 = 1 := by omega
        have hd1 : (2 * i.1) / 2 = i.1 := by omega
        have hd2 : (2 * i.1 + 1) / 2 = i.1 := by omega
        simp only [s, h1, ↓reduceIte, h2, one_ne_zero, hd1, hd2]
        exact hstep_osc i.1 (by omega)
    have hle : K + 1 ≤ K := by
      change K + 1 ≤ oscillationsOn T (ε / 2) x
      rw [oscillationsOn_def]
      exact le_csSup (bddAbove_hasOscillations_of_isCadlagOn hT (by positivity) hx) hhas
    omega
  let τ : Fin (K + 2) → ℝ := fun j ↦ τnat j.1
  let c : Fin (K + 2) → ℝ := fun j ↦ x (τ j)
  refine ⟨τ, c, fun a b hab ↦ hτnat_mono hab, rfl, fun j ↦ hτnat_Icc j.1,
    fun j ↦ ⟨τ j, hτnat_Icc j.1, rfl⟩, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.2 with htT_eq | htT
  · have htop : τ ⟨K + 1, Nat.lt_succ_self (K + 1)⟩ = T := hτnat_hit
    have hlast : stepCadlag τ c T = c ⟨K + 1, Nat.lt_succ_self (K + 1)⟩ :=
      stepCadlag_eq_last_of_le (fun a b hab ↦ hτnat_mono hab) htop.le
    rw [htT_eq, hlast]
    dsimp only [c]
    rw [htop]
    simp [hε.le]
  · let instDec : DecidablePred (fun j : Fin (K + 1) ↦ t < τ j.succ) := Classical.decPred _
    let S : Finset (Fin (K + 1)) := @Finset.filter _ _ instDec Finset.univ
    have hS_ne : S.Nonempty := ⟨⟨K, Nat.lt_succ_self K⟩,
      (@Finset.mem_filter _ _ instDec Finset.univ _).mpr
        ⟨Finset.mem_univ _, by simpa [τ, hτnat_hit] using htT⟩⟩
    let j₀ := S.min' hS_ne
    have hj₀_hi : t < τ j₀.succ :=
      ((@Finset.mem_filter _ _ instDec Finset.univ j₀).mp (S.min'_mem hS_ne)).2
    have hj₀_lo : τ j₀.castSucc ≤ t := by
      by_cases hj₀0 : j₀.1 = 0
      · have heq : j₀.castSucc = 0 := Fin.ext hj₀0
        rw [heq]
        exact ht.1
      · have hj₀_lt : j₀.1 < K + 1 := j₀.2
        let jprev : Fin (K + 1) := ⟨j₀.1 - 1, by omega⟩
        have hjprev_lt : jprev < j₀ :=
          Fin.lt_def.mpr (Nat.sub_lt (Nat.pos_of_ne_zero hj₀0) one_pos)
        have hnot_mem : jprev ∉ S := fun h ↦ not_lt_of_ge (S.min'_le jprev h) hjprev_lt
        have hle : τ jprev.succ ≤ t := Classical.byContradiction fun hlt ↦
          hnot_mem ((@Finset.mem_filter _ _ instDec Finset.univ jprev).mpr
            ⟨Finset.mem_univ _, not_le.mp hlt⟩)
        have heq : j₀.castSucc = jprev.succ := by
          rw [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
          dsimp only [jprev]
          exact (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj₀0)).symm
        rwa [heq]
    have hval := stepCadlag_eq_of_Ico (c := c) (fun a b hab ↦ hτnat_mono hab) hj₀_lo hj₀_hi
    rw [hval]
    exact abs_sub_le_of_lt_nextStop hε hj₀_lo hj₀_hi ht.2

end StepApproximations

section UniformLimitAndIntegrability

/-- A uniform limit on `[0, T]` of càdlàg functions is càdlàg on `[0, T]`. -/
theorem isCadlagOn_of_tendstoUniformlyOn {T : ℝ} (_hT : 0 ≤ T) {x : ℕ → ℝ → ℝ} {x₀ : ℝ → ℝ}
    (hx : ∀ n : ℕ, IsCadlagOn T (x n))
    (hunif : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc (0 : ℝ) T, |x n t - x₀ t| ≤ ε) :
    IsCadlagOn T x₀ := by
  rw [isCadlagOn_def]
  constructor
  · intro t ht
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    rcases hunif (ε / 4) (by positivity) with ⟨N, hN⟩
    have hrc := ((isCadlagOn_def T (x N)).mp (hx N)).1 t ht
    have hball : ∀ᶠ s in 𝓝[>] t, |x N s - x N t| < ε / 4 :=
      (Metric.tendsto_nhds.mp hrc.tendsto (ε / 4) (by positivity)).mono fun s hs ↦ by
        simpa [Real.dist_eq] using hs
    rcases mem_nhdsGT_iff_exists_Ioo_subset.mp hball with ⟨b, htb, hb⟩
    have hsub : Set.Ioo t (min b T) ∈ 𝓝[>] t := Ioo_mem_nhdsGT (lt_min htb ht.2)
    filter_upwards [hsub] with s hs
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.trans hs.1.le, hs.2.le.trans (min_le_right _ _)⟩
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1, ht.2.le⟩
    have h1 := hN N le_rfl s hs_Icc
    have h2 : |x N s - x N t| < ε / 4 := hb ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
    have h3 := hN N le_rfl t ht_Icc
    rw [Real.dist_eq]
    have htri : |x₀ s - x₀ t| ≤ |x N s - x₀ s| + |x N s - x N t| + |x N t - x₀ t| := by
      calc |x₀ s - x₀ t| = |-(x N s - x₀ s) + (x N s - x N t) + (x N t - x₀ t)| := by ring_nf
        _ ≤ |-(x N s - x₀ s) + (x N s - x N t)| + |x N t - x₀ t| := abs_add_le _ _
        _ ≤ (|-(x N s - x₀ s)| + |x N s - x N t|) + |x N t - x₀ t| :=
          add_le_add (abs_add_le _ _) le_rfl
        _ = |x N s - x₀ s| + |x N s - x N t| + |x N t - x₀ t| := by rw [abs_neg]
    linarith
  · intro t ht
    have hcauchy : ∀ ε : ℝ, 0 < ε →
        ∃ a < t, ∀ u ∈ Set.Ioo a t ∩ Set.Icc 0 T, ∀ v ∈ Set.Ioo a t ∩ Set.Icc 0 T,
          |x₀ u - x₀ v| < ε := by
      intro ε hε
      rcases hunif (ε / 4) (by positivity) with ⟨N, hN⟩
      rcases ((isCadlagOn_def T (x N)).mp (hx N)).2 t ht with ⟨l, hl⟩
      have hball : ∀ᶠ s in 𝓝[<] t, |x N s - l| < ε / 8 :=
        (Metric.tendsto_nhds.mp hl (ε / 8) (by positivity)).mono fun s hs ↦ by
          simpa [Real.dist_eq] using hs
      rcases mem_nhdsLT_iff_exists_Ioo_subset.mp hball with ⟨a, hat, ha⟩
      refine ⟨a, hat, fun u hu v hv ↦ ?_⟩
      have hu1 := hN N le_rfl u hu.2
      have hv1 := hN N le_rfl v hv.2
      have hu2 : |x N u - l| < ε / 8 := ha hu.1
      have hv2 : |x N v - l| < ε / 8 := ha hv.1
      have htri : |x₀ u - x₀ v| ≤ |x N u - x₀ u| + |x N u - l| + |x N v - l| + |x N v - x₀ v| := by
        calc |x₀ u - x₀ v| =
              |-(x N u - x₀ u) + (x N u - l) + (-(x N v - l) + (x N v - x₀ v))| := by ring_nf
          _ ≤ |-(x N u - x₀ u) + (x N u - l)| + |-(x N v - l) + (x N v - x₀ v)| := abs_add_le _ _
          _ ≤ (|-(x N u - x₀ u)| + |x N u - l|) + (|-(x N v - l)| + |x N v - x₀ v|) :=
            add_le_add (abs_add_le _ _) (abs_add_le _ _)
          _ = |x N u - x₀ u| + |x N u - l| + |x N v - l| + |x N v - x₀ v| := by
            simp only [abs_neg]; ring
      linarith
    let seq : ℕ → ℝ := fun m ↦ max 0 (t - t / ((m : ℝ) + 2))
    have hseq_lt : ∀ m : ℕ, seq m < t := by
      intro m
      dsimp only [seq]
      have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      exact max_lt ht.1 (sub_lt_self t (div_pos ht.1 hm))
    have hseq_Icc : ∀ m : ℕ, seq m ∈ Set.Icc (0 : ℝ) T := fun m ↦
      ⟨le_max_left _ _, (hseq_lt m).le.trans ht.2⟩
    have hseq_tend : Tendsto seq atTop (𝓝 t) := by
      have h1 : Tendsto (fun m : ℕ ↦ t - t / ((m : ℝ) + 2)) atTop (𝓝 t) := by
        have hdiv : Tendsto (fun m : ℕ ↦ t / ((m : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub hdiv
      have h2 := (tendsto_const_nhds (x := (0 : ℝ))).max h1
      simpa [max_eq_right ht.1.le] using h2
    have hcau : CauchySeq (fun m : ℕ ↦ x₀ (seq m)) := by
      refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
      rcases hcauchy ε hε with ⟨a, hat, ha⟩
      rcases ((tendsto_order.mp hseq_tend).1 a hat).exists_forall_of_atTop with ⟨M, hM⟩
      refine ⟨M, fun m hm n hn ↦ ?_⟩
      rw [Real.dist_eq]
      exact ha (seq m) ⟨⟨hM m hm, hseq_lt m⟩, hseq_Icc m⟩
        (seq n) ⟨⟨hM n hn, hseq_lt n⟩, hseq_Icc n⟩
    rcases cauchySeq_tendsto_of_complete hcau with ⟨l, hl⟩
    refine ⟨l, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    rcases hcauchy (ε / 2) (by positivity) with ⟨a, hat, ha⟩
    rcases (Metric.tendsto_nhds.mp hl (ε / 2) (by positivity)).exists_forall_of_atTop with ⟨M₁, hM₁⟩
    rcases ((tendsto_order.mp hseq_tend).1 a hat).exists_forall_of_atTop with ⟨M₂, hM₂⟩
    let m₀ := max M₁ M₂
    have hm₀_mem : seq m₀ ∈ Set.Ioo a t ∩ Set.Icc 0 T :=
      ⟨⟨hM₂ m₀ (le_max_right _ _), hseq_lt m₀⟩, hseq_Icc m₀⟩
    have hm₀_dist : |x₀ (seq m₀) - l| < ε / 2 := by
      simpa [Real.dist_eq] using hM₁ m₀ (le_max_left _ _)
    have hsub : Set.Ioo (max 0 a) t ∈ 𝓝[<] t := Ioo_mem_nhdsLT (max_lt ht.1 hat)
    filter_upwards [hsub] with u hu
    have hu_mem : u ∈ Set.Ioo a t ∩ Set.Icc 0 T :=
      ⟨⟨lt_of_le_of_lt (le_max_right _ _) hu.1, hu.2⟩,
        ⟨(le_max_left _ _).trans hu.1.le, hu.2.le.trans ht.2⟩⟩
    have hux := ha u hu_mem (seq m₀) hm₀_mem
    rw [Real.dist_eq]
    calc |x₀ u - l| = |(x₀ u - x₀ (seq m₀)) + (x₀ (seq m₀) - l)| := by ring_nf
      _ ≤ |x₀ u - x₀ (seq m₀)| + |x₀ (seq m₀) - l| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hux hm₀_dist
      _ = ε := by ring

private lemma intervalIntegrable_stepCadlag {n : ℕ} (T : ℝ) (τ c : Fin (n + 1) → ℝ) :
    IntervalIntegrable (stepCadlag τ c) volume 0 T := by
  have h0 : IntervalIntegrable (fun _ : ℝ ↦ c 0) volume 0 T := intervalIntegrable_const
  have hind : ∀ j : Fin n,
      IntervalIntegrable (fun t : ℝ ↦ if τ j.succ ≤ t then c j.succ - c j.castSucc else 0)
        volume 0 T := by
    intro j
    let s : Set ℝ := Set.Ici (τ j.succ)
    have heq : (fun t : ℝ ↦ if τ j.succ ≤ t then c j.succ - c j.castSucc else 0) =
        s.indicator (fun _ ↦ c j.succ - c j.castSucc) := by
      ext t; simp [s, Set.indicator]
    rw [heq]
    have hconst : IntervalIntegrable (fun _ : ℝ ↦ c j.succ - c j.castSucc) volume 0 T :=
      intervalIntegrable_const
    rw [intervalIntegrable_iff] at hconst ⊢
    exact hconst.indicator measurableSet_Ici
  have hsum : IntervalIntegrable
      (fun t : ℝ ↦ ∑ j : Fin n, if τ j.succ ≤ t then c j.succ - c j.castSucc else 0)
      volume 0 T := by
    have : (fun t : ℝ ↦ ∑ j : Fin n, if τ j.succ ≤ t then c j.succ - c j.castSucc else 0) =
        ∑ j : Fin n, (fun t : ℝ ↦ if τ j.succ ≤ t then c j.succ - c j.castSucc else 0) := by
      ext t; simp
    rw [this]
    exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hind j
  exact h0.add hsum

/-- Every càdlàg function on `[0, T]` (`0 ≤ T`) is interval integrable on `[0, T]`. -/
theorem intervalIntegrable_of_isCadlagOn {T : ℝ} (hT : 0 ≤ T) {x : ℝ → ℝ}
    (hx : IsCadlagOn T x) :
    IntervalIntegrable x volume 0 T := by
  have happrox : ∀ m : ℕ, ∃ s : ℝ → ℝ,
      IntervalIntegrable s volume 0 T ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, |x t - s t| ≤ 1 / ((m : ℝ) + 1) := by
    intro m
    rcases exists_stepCadlag_approx hT (ε := 1 / ((m : ℝ) + 1)) (by positivity) hx with
      ⟨τ, c, _, _, _, _, hclose⟩
    exact ⟨stepCadlag τ c, intervalIntegrable_stepCadlag T τ c, hclose⟩
  choose s hs_int hs_close using happrox
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) T)
  have : IsFiniteMeasure μ := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact measure_Ioc_lt_top
  have hae : AEStronglyMeasurable x μ := by
    refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ) (f := s) (fun m ↦ ?_) ?_
    · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp (hs_int m)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    refine Filter.eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have h1 := hs_close m t ⟨ht.1.le, ht.2⟩
    have h2 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hm) le_rfl)
    linarith
  have hbdd : ∀ᵐ t ∂μ, ‖x t‖ ≤ uniformNormOn T x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact abs_le_uniformNormOn_of_isCadlagOn hT hx ⟨ht.1.le, ht.2⟩
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    (MeasureTheory.Integrable.of_bound hae (uniformNormOn T x) hbdd)

end UniformLimitAndIntegrability

end Papers.arxiv_2609_33841
