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

public import Papers.arxiv_2607_04361.VolterraOperators
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Linear Transport Target System and Canonical Mild Solutions

This module formalizes the linear transport target system with boundary actuation at $x = 1$ on
$[0, 1] \times [0, \infty)$, proving both $L^\infty(0,1)$ and $L^2(0,1)$ propagation bounds under
transport, and introduces the $L^\infty$ and $L^2$ canonical mild solution notions for the
truncated Volterra backstepping closed-loop system.

## Main declarations

* `Papers.arxiv-2607.04361.MemLinfIci0`, `Papers.arxiv-2607.04361.essSupIcc`: boundary input
  membership in $L^\infty(0, \infty)$ and essential supremum norm on compact time intervals.
* `Papers.arxiv-2607.04361.transportSol`: method-of-characteristics mild solution of $w_t = w_x$
  with $w(1, t) = b(t)$ and $w(x, 0) = w_0(x)$, together with $L^\infty$ and $L^2$ propagation
  theorems (`memLinf01_transportSol`, `linfNorm_transportSol_le_max`, `memL201_transportSol`,
  `l2Norm_sq_transportSol_eq`, `l2Norm_sq_transportSol_le`).
* `Papers.arxiv-2607.04361.mildOp`, `Papers.arxiv-2607.04361.IsCanonicalMildSolOn`,
  `Papers.arxiv-2607.04361.IsCanonicalMildSolIio`, `Papers.arxiv-2607.04361.IsCanonicalMildSol`,
  `Papers.arxiv-2607.04361.IsL2CanonicalMildSolOn`,
  `Papers.arxiv-2607.04361.IsL2CanonicalMildSolIio`,
  `Papers.arxiv-2607.04361.IsL2CanonicalMildSol`: closed-loop integral operator and canonical mild
  solution predicates in $L^\infty$ and $L^2$.

## Source correspondence

Formalizes transport target estimates and closed-loop solution definitions of `arXiv:2607.04361v1`:
* Section 7 (`sec:transport`), `eq:transport_solution`, `lem:transport` (`eq:transport_bound`).
* Section 8 (`sec:wellposed`), `rem:canonical_rep` (`eq:canonical_mild_a`, `eq:canonical_mild_b`).
* Section 10 (`sec:L2`), `lem:transportL2` (`eq:transportL2`, `eq:transportL2_split`) and
  `lem:wellposedL2`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace Papers.arxiv_2607_04361

/-! ## Section 1: Boundary Input Space and Interval Essential Supremum -/

/-- Membership of a boundary input $b : \mathbb{R} \to \mathbb{R}$ in $L^\infty(0, \infty)$. -/
def MemLinfIci0 (b : ℝ → ℝ) : Prop :=
  MemLp b ⊤ (volume.restrict (Set.Ici 0))

theorem memLinfIci0_def (b : ℝ → ℝ) :
    MemLinfIci0 b ↔ MemLp b ⊤ (volume.restrict (Set.Ici 0)) := by rfl

/-- The essential supremum norm $\|b\|_{L^\infty(a, c)}$ on a compact time interval $[a, c]$. -/
noncomputable def essSupIcc (b : ℝ → ℝ) (a c : ℝ) : ℝ :=
  (eLpNorm b ⊤ (volume.restrict (Set.Icc a c))).toReal

theorem essSupIcc_def (b : ℝ → ℝ) (a c : ℝ) :
    essSupIcc b a c = (eLpNorm b ⊤ (volume.restrict (Set.Icc a c))).toReal := by rfl

@[simp]
theorem memLinfIci0_zero : MemLinfIci0 0 := by
  rw [memLinfIci0_def]; exact MemLp.zero

theorem memLinfIci0_const (c : ℝ) : MemLinfIci0 (fun _ ↦ c) := by
  rw [memLinfIci0_def]; exact memLp_top_const c

@[simp]
theorem essSupIcc_zero (a c : ℝ) : essSupIcc 0 a c = 0 := by
  rw [essSupIcc_def, eLpNorm_zero, ENNReal.toReal_zero]

@[simp]
theorem essSupIcc_nonneg (b : ℝ → ℝ) (a c : ℝ) : 0 ≤ essSupIcc b a c := by
  rw [essSupIcc_def]; exact ENNReal.toReal_nonneg

theorem MemLinfIci0.memLp_Icc {b : ℝ → ℝ} (hb : MemLinfIci0 b) {a c : ℝ} (ha : 0 ≤ a) :
    MemLp b ⊤ (volume.restrict (Set.Icc a c)) := by
  rw [memLinfIci0_def] at hb
  have hsub : Set.Icc a c ⊆ Set.Ici 0 := fun _ hτ ↦ ha.trans hτ.1
  exact hb.mono_measure (Measure.restrict_mono hsub le_rfl)

theorem ae_abs_le_essSupIcc {b : ℝ → ℝ} {a c : ℝ}
    (hb : MemLp b ⊤ (volume.restrict (Set.Icc a c))) :
    ∀ᵐ τ ∂volume.restrict (Set.Icc a c), |b τ| ≤ essSupIcc b a c := by
  filter_upwards [ae_le_eLpNormEssSup (f := b) (μ := volume.restrict (Set.Icc a c))] with τ hτ
  rw [essSupIcc_def, eLpNorm_exponent_top hb.aestronglyMeasurable, ← Real.norm_eq_abs,
    ← toReal_eNorm]
  refine ENNReal.toReal_mono ?_ hτ
  rw [← eLpNorm_exponent_top hb.aestronglyMeasurable]
  exact hb.eLpNorm_ne_top

theorem essSupIcc_le_of_ae_bound {b : ℝ → ℝ} {a c M : ℝ} (hM : 0 ≤ M)
    (h : ∀ᵐ τ ∂volume.restrict (Set.Icc a c), |b τ| ≤ M) :
    essSupIcc b a c ≤ M := by
  by_cases hb : AEStronglyMeasurable b (volume.restrict (Set.Icc a c))
  · rw [essSupIcc_def, eLpNorm_exponent_top hb]
    have h' : ∀ᵐ τ ∂volume.restrict (Set.Icc a c), ‖b τ‖ ≤ M := by
      filter_upwards [h] with τ hτ; rwa [Real.norm_eq_abs]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound h')).trans
      (by rw [ENNReal.toReal_ofReal hM])
  · rw [essSupIcc_def, eLpNorm_of_not_aestronglyMeasurable hb, ENNReal.toReal_top]
    exact hM

theorem essSupIcc_le_of_forall_Icc {b : ℝ → ℝ} {a c M : ℝ} (hM : 0 ≤ M)
    (h : ∀ τ ∈ Set.Icc a c, |b τ| ≤ M) :
    essSupIcc b a c ≤ M := by
  refine essSupIcc_le_of_ae_bound hM ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall h

theorem essSupIcc_mono {b : ℝ → ℝ} {a₁ c₁ a₂ c₂ : ℝ}
    (hb : MemLp b ⊤ (volume.restrict (Set.Icc a₂ c₂))) (hsub : Set.Icc a₁ c₁ ⊆ Set.Icc a₂ c₂) :
    essSupIcc b a₁ c₁ ≤ essSupIcc b a₂ c₂ := by
  exact essSupIcc_le_of_ae_bound (essSupIcc_nonneg b a₂ c₂)
    ((ae_abs_le_essSupIcc hb).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))

/-! ## Section 2: Mild Transport Solution and Propagation Estimates -/

/-- Method-of-characteristics mild solution $w(x, t)$ of the linear transport target problem
$w_t = w_x$ on $[0, 1) \times [0, \infty)$ with boundary input $w(1, t) = b(t)$ and initial
profile $w(x, 0) = w_0(x)$, ordered as `(t x : ℝ)` so `transportSol w0 b t` is the spatial
profile at time `t`. -/
noncomputable def transportSol (w0 b : ℝ → ℝ) (t x : ℝ) : ℝ :=
  if x + t ≤ 1 then w0 (x + t) else b (t - (1 - x))

theorem transportSol_def (w0 b : ℝ → ℝ) (t x : ℝ) :
    transportSol w0 b t x = if x + t ≤ 1 then w0 (x + t) else b (t - (1 - x)) := by rfl

theorem transportSol_of_le (w0 b : ℝ → ℝ) {t x : ℝ} (h : x + t ≤ 1) :
    transportSol w0 b t x = w0 (x + t) := by
  rw [transportSol_def, ite_eq_left_iff.mpr fun h' ↦ absurd h h']

theorem transportSol_of_gt (w0 b : ℝ → ℝ) {t x : ℝ} (h : 1 < x + t) :
    transportSol w0 b t x = b (t - (1 - x)) := by
  rw [transportSol_def, ite_eq_right_iff.mpr fun h' ↦ absurd h (not_lt.mpr h')]

theorem transportSol_zero_time (w0 b : ℝ → ℝ) {x : ℝ} (hx : x ≤ 1) :
    transportSol w0 b 0 x = w0 x := by
  rw [transportSol_of_le w0 b (by linarith), add_zero]

private lemma measurePreserving_addRight_restrict (c : ℝ) {T : Set ℝ} (hT : MeasurableSet T) :
    MeasurePreserving (fun x : ℝ ↦ x + c)
      (volume.restrict ((fun x : ℝ ↦ x + c) ⁻¹' T)) (volume.restrict T) where
  measurable := measurable_add_const c
  map_eq := Measure.ext fun A hA ↦ by
    rw [Measure.map_apply (measurable_add_const c) hA,
      Measure.restrict_apply (hA.preimage (measurable_add_const c)), Measure.restrict_apply hA]
    exact (measurePreserving_add_right volume c).measure_preimage (hA.inter hT).nullMeasurableSet

private lemma preimage_addRight_Icc (a b c : ℝ) :
    (fun x : ℝ ↦ x + c) ⁻¹' Set.Icc a b = Set.Icc (a - c) (b - c) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_Icc]
  constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩)

private lemma ae_addRight_Icc {P : ℝ → Prop} {a b c : ℝ}
    (h : ∀ᵐ y ∂volume.restrict (Set.Icc a b), P y) :
    ∀ᵐ x ∂volume.restrict (Set.Icc (a - c) (b - c)), P (x + c) := by
  rw [← preimage_addRight_Icc]
  exact (measurePreserving_addRight_restrict c measurableSet_Icc).quasiMeasurePreserving.ae h

private lemma setIntegral_addRight_Icc (g : ℝ → ℝ) (a b c : ℝ) :
    (∫ x in Set.Icc (a - c) (b - c), g (x + c)) = ∫ y in Set.Icc a b, g y := by
  rw [← preimage_addRight_Icc]
  exact (measurePreserving_addRight_restrict c measurableSet_Icc).integral_comp
    (Homeomorph.addRight c).measurableEmbedding g

private lemma transportSol_eq_add_indicators (w0 b : ℝ → ℝ) (t : ℝ) :
    transportSol w0 b t =
      {x : ℝ | x + t ≤ 1}.indicator (fun x ↦ w0 (x + t)) +
        {x : ℝ | x + t ≤ 1}ᶜ.indicator (fun x ↦ b (t - (1 - x))) := by
  ext x
  simp only [Pi.add_apply]
  by_cases h : x + t ≤ 1
  · have hm : x ∈ {y : ℝ | y + t ≤ 1} := h
    rw [transportSol_of_le w0 b h, Set.indicator_of_mem hm,
      Set.indicator_of_notMem (fun hc : x ∈ ({y : ℝ | y + t ≤ 1})ᶜ ↦ hc hm), add_zero]
  · have hm : x ∉ {y : ℝ | y + t ≤ 1} := h
    rw [transportSol_of_gt w0 b (lt_of_not_ge h), Set.indicator_of_notMem hm,
      Set.indicator_of_mem (hm : x ∈ ({y : ℝ | y + t ≤ 1})ᶜ), zero_add]

private lemma measurableSet_transportLeft (t : ℝ) :
    MeasurableSet {x : ℝ | x + t ≤ 1} :=
  measurableSet_Iic.preimage (measurable_add_const t)

private lemma memLp_transportSol_of_memLp {p : ℝ≥0∞} {w0 b : ℝ → ℝ}
    (hw0 : MemLp w0 p unitIntervalMeasure) (hb : MemLinfIci0 b) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (transportSol w0 b t) p unitIntervalMeasure := by
  set S : Set ℝ := {x : ℝ | x + t ≤ 1}
  have hS : MeasurableSet S := measurableSet_transportLeft t
  rw [transportSol_eq_add_indicators]
  refine MemLp.add ?_ ?_
  · rw [memLp_indicator_iff_restrict hS.nullMeasurableSet]
    rw [unitIntervalMeasure_def] at hw0 ⊢
    rw [Measure.restrict_restrict hS]
    have hcomp := hw0.comp_measurePreserving
      (measurePreserving_addRight_restrict t (measurableSet_Icc (a := (0 : ℝ)) (b := 1)))
    have hsub : S ∩ Set.Icc 0 1 ⊆ (fun x : ℝ ↦ x + t) ⁻¹' Set.Icc 0 1 :=
      fun x ⟨hxS, hx0, _⟩ ↦ ⟨by linarith, hxS⟩
    exact hcomp.mono_measure (Measure.restrict_mono hsub le_rfl)
  · rw [memLp_indicator_iff_restrict hS.compl.nullMeasurableSet, unitIntervalMeasure_def,
      Measure.restrict_restrict hS.compl]
    have : Fact (volume (Set.Icc (max 0 (t - 1)) t) < ⊤) := ⟨by simp [Real.volume_Icc]⟩
    have hb_p : MemLp b p (volume.restrict (Set.Icc (max 0 (t - 1)) t)) :=
      (hb.memLp_Icc (le_max_left 0 (t - 1))).mono_exponent le_top
    have hcomp := hb_p.comp_measurePreserving
      (measurePreserving_addRight_restrict (t - 1) measurableSet_Icc)
    have hsub : Sᶜ ∩ Set.Icc 0 1 ⊆
        (fun x : ℝ ↦ x + (t - 1)) ⁻¹' Set.Icc (max 0 (t - 1)) t := by
      rintro x ⟨hxS, hx0, hx1⟩
      have hgt : 1 < x + t := lt_of_not_ge hxS
      exact ⟨max_le (by linarith) (by linarith), by linarith⟩
    have hfun : (fun x : ℝ ↦ b (t - (1 - x))) = fun x ↦ b (x + (t - 1)) := by
      ext x; congr 1; ring
    rw [hfun]
    exact hcomp.mono_measure (Measure.restrict_mono hsub le_rfl)

theorem transportSol_congr_ae {w0₁ w0₂ b₁ b₂ : ℝ → ℝ}
    (hw0 : w0₁ =ᵐ[unitIntervalMeasure] w0₂)
    (hb : b₁ =ᵐ[volume.restrict (Set.Ici 0)] b₂) {t : ℝ} (ht : 0 ≤ t) :
    transportSol w0₁ b₁ t =ᵐ[unitIntervalMeasure] transportSol w0₂ b₂ t := by
  set S : Set ℝ := {x : ℝ | x + t ≤ 1}
  have hS : MeasurableSet S := measurableSet_transportLeft t
  have hae1 : ∀ᵐ x ∂unitIntervalMeasure.restrict S,
      transportSol w0₁ b₁ t x = transportSol w0₂ b₂ t x := by
    rw [unitIntervalMeasure_def, Measure.restrict_restrict hS]
    rw [Filter.EventuallyEq, unitIntervalMeasure_def] at hw0
    have hw0_raw := (measurePreserving_addRight_restrict t measurableSet_Icc)
      |>.quasiMeasurePreserving.ae hw0
    have hsub : S ∩ Set.Icc 0 1 ⊆ (fun x : ℝ ↦ x + t) ⁻¹' Set.Icc 0 1 :=
      fun x ⟨hxS, hx0, _⟩ ↦ ⟨by linarith, hxS⟩
    filter_upwards [hw0_raw.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)),
      self_mem_ae_restrict (hS.inter measurableSet_Icc)] with x hx hxmem
    rw [transportSol_of_le w0₁ b₁ hxmem.1, transportSol_of_le w0₂ b₂ hxmem.1, hx]
  have hae2 : ∀ᵐ x ∂unitIntervalMeasure.restrict Sᶜ,
      transportSol w0₁ b₁ t x = transportSol w0₂ b₂ t x := by
    rw [unitIntervalMeasure_def, Measure.restrict_restrict hS.compl]
    have hb_raw := (measurePreserving_addRight_restrict (t - 1) measurableSet_Ici)
      |>.quasiMeasurePreserving.ae hb
    have hsub : Sᶜ ∩ Set.Icc 0 1 ⊆ (fun x : ℝ ↦ x + (t - 1)) ⁻¹' Set.Ici 0 := by
      rintro x ⟨hxS, _, _⟩
      have hgt : 1 < x + t := lt_of_not_ge hxS
      exact le_of_lt (by linarith : (0 : ℝ) < x + (t - 1))
    filter_upwards [hb_raw.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)),
      self_mem_ae_restrict (hS.compl.inter measurableSet_Icc)] with x hx hxmem
    have hgt : 1 < x + t := lt_of_not_ge hxmem.1
    rw [transportSol_of_gt w0₁ b₁ hgt, transportSol_of_gt w0₂ b₂ hgt,
      show t - (1 - x) = x + (t - 1) by ring, hx]
  rw [ae_restrict_iff' hS] at hae1
  rw [ae_restrict_iff' hS.compl] at hae2
  filter_upwards [hae1, hae2] with x hx1 hx2
  exact if hxs : x ∈ S then hx1 hxs else hx2 hxs

theorem memLinf01_transportSol {w0 b : ℝ → ℝ} (hw0 : MemLinf01 w0) (hb : MemLinfIci0 b)
    {t : ℝ} (ht : 0 ≤ t) : MemLinf01 (transportSol w0 b t) := by
  rw [memLinf01_def] at hw0 ⊢
  exact memLp_transportSol_of_memLp hw0 hb ht

theorem linfNorm_transportSol_le_of_le_one {w0 b : ℝ → ℝ} (hw0 : MemLinf01 w0)
    (hb : MemLinfIci0 b) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    linfNorm (transportSol w0 b t) ≤ max (linfNorm w0) (essSupIcc b 0 t) := by
  set M := max (linfNorm w0) (essSupIcc b 0 t)
  refine linfNorm_le_of_ae_bound (le_max_of_le_left (linfNorm_nonneg w0)) ?_
  have hae1 : ∀ᵐ x ∂volume.restrict (Set.Icc 0 (1 - t)), |transportSol w0 b t x| ≤ M := by
    have hw0_t1 : ∀ᵐ y ∂volume.restrict (Set.Icc t 1), |w0 y| ≤ linfNorm w0 := by
      have h0 := ae_abs_le_linfNorm hw0
      rw [unitIntervalMeasure_def] at h0
      exact h0.filter_mono (ae_mono (Measure.restrict_mono (Set.Icc_subset_Icc_left ht0) le_rfl))
    have hae_shift := ae_addRight_Icc (c := t) hw0_t1
    rw [sub_self] at hae_shift
    filter_upwards [hae_shift, self_mem_ae_restrict measurableSet_Icc] with x hx hxmem
    rw [transportSol_of_le w0 b (by linarith [hxmem.2])]
    exact hx.trans (le_max_left _ _)
  have hae2 : ∀ᵐ x ∂volume.restrict (Set.Ioc (1 - t) 1), |transportSol w0 b t x| ≤ M := by
    have hae_shift : ∀ᵐ x ∂volume.restrict (Set.Ioc (1 - t) 1),
        |b (x + (t - 1))| ≤ essSupIcc b 0 t := by
      have h0 := ae_addRight_Icc (c := t - 1)
        (ae_abs_le_essSupIcc (hb.memLp_Icc (c := t) le_rfl))
      rwa [show (0 : ℝ) - (t - 1) = 1 - t by ring, show t - (t - 1) = 1 by ring,
        ← restrict_Ioc_eq_restrict_Icc] at h0
    filter_upwards [hae_shift, self_mem_ae_restrict measurableSet_Ioc] with x hx hxmem
    rw [transportSol_of_gt w0 b (by linarith [hxmem.1]), show t - (1 - x) = x + (t - 1) by ring]
    exact hx.trans (le_max_right _ _)
  rw [unitIntervalMeasure_def,
    (Set.Icc_union_Ioc_eq_Icc (sub_nonneg.mpr ht1) (by linarith)).symm, ae_restrict_union_iff]
  exact ⟨hae1, hae2⟩

theorem linfNorm_transportSol_le_of_one_le {w0 b : ℝ → ℝ} (hw0 : MemLinf01 w0)
    (hb : MemLinfIci0 b) {t : ℝ} (ht1 : 1 ≤ t) :
    linfNorm (transportSol w0 b t) ≤ essSupIcc b (t - 1) t := by
  have hmem : MemLp (transportSol w0 b t) ⊤ unitIntervalMeasure := by
    rw [← memLinf01_def]
    exact memLinf01_transportSol hw0 hb (zero_le_one.trans ht1)
  rw [linfNorm_def, eLpNorm_exponent_top hmem.aestronglyMeasurable]
  have hae : ∀ᵐ x ∂unitIntervalMeasure, |b (x + (t - 1))| ≤ essSupIcc b (t - 1) t := by
    have h0 := ae_addRight_Icc (c := t - 1)
      (ae_abs_le_essSupIcc (hb.memLp_Icc (c := t) (sub_nonneg.mpr ht1)))
    rwa [sub_self, show t - (t - 1) = 1 by ring, ← unitIntervalMeasure_def] at h0
  have hxpos : ∀ᵐ x ∂unitIntervalMeasure, x ∈ Set.Ioc (0 : ℝ) 1 := by
    rw [unitIntervalMeasure_def, ← restrict_Ioc_eq_restrict_Icc]
    exact self_mem_ae_restrict measurableSet_Ioc
  have hbd : ∀ᵐ x ∂unitIntervalMeasure, ‖transportSol w0 b t x‖ ≤ essSupIcc b (t - 1) t := by
    filter_upwards [hae, hxpos] with x hx hxmem
    rw [Real.norm_eq_abs, transportSol_of_gt w0 b (by linarith [hxmem.1]),
      show t - (1 - x) = x + (t - 1) by ring]
    exact hx
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hbd)).trans
    (by rw [ENNReal.toReal_ofReal (essSupIcc_nonneg b (t - 1) t)])

theorem linfNorm_transportSol_le_max {w0 b : ℝ → ℝ} (hw0 : MemLinf01 w0)
    (hb : MemLinfIci0 b) {t : ℝ} (ht0 : 0 ≤ t) :
    linfNorm (transportSol w0 b t) ≤ max (linfNorm w0) (essSupIcc b 0 t) := by
  rcases le_total t 1 with ht1 | ht1
  · exact linfNorm_transportSol_le_of_le_one hw0 hb ht0 ht1
  · refine (linfNorm_transportSol_le_of_one_le hw0 hb ht1).trans ?_
    exact (essSupIcc_mono (hb.memLp_Icc le_rfl)
      (Set.Icc_subset_Icc_left (sub_nonneg.mpr ht1))).trans (le_max_right _ _)

theorem memL201_transportSol {w0 b : ℝ → ℝ} (hw0 : MemL201 w0) (hb : MemLinfIci0 b)
    {t : ℝ} (ht : 0 ≤ t) : MemL201 (transportSol w0 b t) := by
  rw [memL201_def] at hw0 ⊢
  exact memLp_transportSol_of_memLp hw0 hb ht

theorem l2Norm_sq_transportSol_eq {w0 b : ℝ → ℝ} (hw0 : MemL201 w0) (hb : MemLinfIci0 b)
    {t : ℝ} (ht : 0 ≤ t) :
    l2Norm (transportSol w0 b t) ^ 2 =
      (∫ x in Set.Icc 0 (max 0 (1 - t)), |w0 (x + t)| ^ 2) +
        ∫ τ in Set.Icc (max 0 (t - 1)) t, |b τ| ^ 2 := by
  have hmem : MemL201 (transportSol w0 b t) := memL201_transportSol hw0 hb ht
  rw [l2Norm_sq_eq_integral hmem]
  set c := max (0 : ℝ) (1 - t)
  have hc0 : 0 ≤ c := le_max_left 0 (1 - t)
  have hc1 : c ≤ 1 := max_le zero_le_one (by linarith)
  have hdisj : Disjoint (Set.Icc 0 c) (Set.Ioc c 1) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.2.not_gt hx2.1
  have hint : IntegrableOn (fun x ↦ |transportSol w0 b t x| ^ 2) (Set.Icc 0 1) volume := by
    rw [memL201_def, unitIntervalMeasure_def] at hmem
    simpa [IntegrableOn, sq_abs] using hmem.integrable_sq
  rw [(Set.Icc_union_Ioc_eq_Icc hc0 hc1).symm, setIntegral_union hdisj measurableSet_Ioc
    (hint.mono_set (Set.Icc_subset_Icc_right hc1))
    (hint.mono_set fun _ hx ↦ ⟨hc0.trans hx.1.le, hx.2⟩)]
  congr 1
  · have hzero : ∀ᵐ x ∂volume.restrict (Set.Icc 0 c), x ≠ 0 := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
      exact measure_mono_null
        (fun x ⟨hx, _⟩ ↦ Set.mem_singleton_iff.mpr (not_not.mp hx)) Real.volume_singleton
    refine integral_congr_ae ?_
    filter_upwards [hzero, self_mem_ae_restrict measurableSet_Icc] with x hx0 ⟨hx_lo, hx_hi⟩
    have hxpos : 0 < x := lt_of_le_of_ne hx_lo hx0.symm
    have hle : x ≤ 1 - t := (le_max_iff.mp hx_hi).elim (fun h ↦ by linarith) id
    rw [transportSol_of_le w0 b (by linarith)]
  · have hcongr : (∫ x in Set.Ioc c 1, |transportSol w0 b t x| ^ 2) =
        ∫ x in Set.Ioc c 1, |b (x + (t - 1))| ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      have hgt : 1 < x + t := by linarith [(le_max_right 0 (1 - t)).trans_lt hx.1]
      change |transportSol w0 b t x| ^ 2 = |b (x + (t - 1))| ^ 2
      rw [transportSol_of_gt w0 b hgt, show t - (1 - x) = x + (t - 1) by ring]
    have hc_eq : max 0 (t - 1) - (t - 1) = c := by
      change max 0 (t - 1) - (t - 1) = max 0 (1 - t)
      rcases le_total 0 (t - 1) with h | h
      · rw [max_eq_right h, max_eq_left (by linarith), sub_self]
      · rw [max_eq_left h, max_eq_right (by linarith)]
        ring
    have hint_eq := setIntegral_addRight_Icc (fun τ ↦ |b τ| ^ 2) (max 0 (t - 1)) t (t - 1)
    rw [hc_eq, show t - (t - 1) = (1 : ℝ) by ring] at hint_eq
    rw [hcongr, restrict_Ioc_eq_restrict_Icc, hint_eq]

private lemma setIntegral_abs_sq_le_essSupIcc_sq {b : ℝ → ℝ} {a c : ℝ}
    (hb : MemLp b ⊤ (volume.restrict (Set.Icc a c))) (hlen : c - a ≤ 1) :
    (∫ τ in Set.Icc a c, |b τ| ^ 2) ≤ essSupIcc b a c ^ 2 := by
  have : Fact (volume (Set.Icc a c) < ⊤) := ⟨by simp [Real.volume_Icc]⟩
  have hb2 : MemLp b 2 (volume.restrict (Set.Icc a c)) := hb.mono_exponent le_top
  have hint : Integrable (fun τ ↦ |b τ| ^ 2) (volume.restrict (Set.Icc a c)) := by
    simpa [sq_abs] using hb2.integrable_sq
  have hae : ∀ᵐ τ ∂volume.restrict (Set.Icc a c), |b τ| ^ 2 ≤ essSupIcc b a c ^ 2 := by
    filter_upwards [ae_abs_le_essSupIcc hb] with τ hτ
    exact pow_le_pow_left₀ (abs_nonneg _) hτ 2
  refine (integral_mono_ae hint (integrable_const _) hae).trans ?_
  rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
  have hvol : (ENNReal.ofReal (c - a)).toReal ≤ 1 := by
    by_cases hca : 0 ≤ c - a
    · rw [ENNReal.toReal_ofReal hca]
      exact hlen
    · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hca), ENNReal.toReal_zero]
      exact zero_le_one
  exact (mul_le_mul_of_nonneg_right hvol (sq_nonneg _)).trans_eq (one_mul _)

theorem l2Norm_sq_transportSol_le {w0 b : ℝ → ℝ} (hw0 : MemL201 w0) (hb : MemLinfIci0 b)
    {t : ℝ} (ht : 0 ≤ t) :
    l2Norm (transportSol w0 b t) ^ 2 ≤ l2Norm w0 ^ 2 + essSupIcc b 0 t ^ 2 := by
  rw [l2Norm_sq_transportSol_eq hw0 hb ht]
  refine add_le_add ?_ ?_
  · by_cases ht1 : t ≤ 1
    · rw [max_eq_right (sub_nonneg.mpr ht1), ← sub_self t,
        setIntegral_addRight_Icc (fun y ↦ |w0 y| ^ 2) t 1 t, l2Norm_sq_eq_integral hw0]
      have hw0_int : IntegrableOn (fun y ↦ |w0 y| ^ 2) (Set.Icc 0 1) volume := by
        rw [memL201_def, unitIntervalMeasure_def] at hw0
        simpa [IntegrableOn, sq_abs] using hw0.integrable_sq
      exact setIntegral_mono_set hw0_int
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall (Set.Icc_subset_Icc_left ht))
    · rw [max_eq_left (by linarith), Set.Icc_self,
        setIntegral_measure_zero _ Real.volume_singleton]
      exact sq_nonneg (l2Norm w0)
  · have hb_sub := hb.memLp_Icc (c := t) (le_max_left 0 (t - 1))
    have h1 := setIntegral_abs_sq_le_essSupIcc_sq hb_sub
      (by linarith [le_max_right (0 : ℝ) (t - 1)])
    have hmono := essSupIcc_mono (hb.memLp_Icc (c := t) le_rfl)
      (Set.Icc_subset_Icc_left (le_max_left 0 (t - 1)))
    exact h1.trans (pow_le_pow_left₀ (essSupIcc_nonneg b (max 0 (t - 1)) t) hmono 2)

theorem l2Norm_transportSol_le_of_one_le {w0 b : ℝ → ℝ} (hw0 : MemL201 w0)
    (hb : MemLinfIci0 b) {t : ℝ} (ht : 1 ≤ t) :
    l2Norm (transportSol w0 b t) ≤ essSupIcc b (t - 1) t := by
  have hsq : l2Norm (transportSol w0 b t) ^ 2 ≤ essSupIcc b (t - 1) t ^ 2 := by
    rw [l2Norm_sq_transportSol_eq hw0 hb (zero_le_one.trans ht),
      max_eq_left (sub_nonpos.mpr ht), max_eq_right (sub_nonneg.mpr ht), Set.Icc_self,
      setIntegral_measure_zero _ Real.volume_singleton, zero_add]
    exact setIntegral_abs_sq_le_essSupIcc_sq (hb.memLp_Icc (sub_nonneg.mpr ht)) (by linarith)
  nlinarith [l2Norm_nonneg (transportSol w0 b t), essSupIcc_nonneg b (t - 1) t]

/-! ## Section 3: Canonical Mild Solutions of the Closed-Loop System -/

/-- Closed-loop characteristic integral operator $\Gamma u(x, t)$ under the order-$N$ truncated
Volterra feedback $U(t) = K_N[u(\cdot, t)](1)$, ordered as `(t x : ℝ)`. -/
noncomputable def mildOp (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (u0 : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  if x + t ≤ 1 then
    u0 (x + t) + ∫ s in Set.Icc 0 t, plantF f (u s) (x + t - s)
  else
    truncVolterraK f N (u (t - (1 - x))) 1 +
      ∫ s in Set.Icc (t - (1 - x)) t, plantF f (u s) (x + t - s)

theorem mildOp_def (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (u0 : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    mildOp f N u0 u t x =
      if x + t ≤ 1 then
        u0 (x + t) + ∫ s in Set.Icc 0 t, plantF f (u s) (x + t - s)
      else
        truncVolterraK f N (u (t - (1 - x))) 1 +
          ∫ s in Set.Icc (t - (1 - x)) t, plantF f (u s) (x + t - s) := by rfl

theorem mildOp_of_le (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (u0 : ℝ → ℝ) (u : ℝ → ℝ → ℝ) {t x : ℝ} (h : x + t ≤ 1) :
    mildOp f N u0 u t x =
      u0 (x + t) + ∫ s in Set.Icc 0 t, plantF f (u s) (x + t - s) := by
  rw [mildOp_def, ite_eq_left_iff.mpr fun h' ↦ absurd h h']

theorem mildOp_of_gt (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (u0 : ℝ → ℝ) (u : ℝ → ℝ → ℝ) {t x : ℝ} (h : 1 < x + t) :
    mildOp f N u0 u t x =
      truncVolterraK f N (u (t - (1 - x))) 1 +
        ∫ s in Set.Icc (t - (1 - x)) t, plantF f (u s) (x + t - s) := by
  rw [mildOp_def, ite_eq_right_iff.mpr fun h' ↦ absurd h (not_lt.mpr h')]

theorem mildOp_zero_time (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (u0 : ℝ → ℝ) (u : ℝ → ℝ → ℝ) {x : ℝ} (hx : x ≤ 1) :
    mildOp f N u0 u 0 x = u0 x := by
  rw [mildOp_of_le f N u0 u (by linarith), add_zero, Set.Icc_self,
    setIntegral_measure_zero _ Real.volume_singleton, add_zero]

theorem mildOp_congr_ae (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (u0 : ℝ → ℝ) {u₁ u₂ : ℝ → ℝ → ℝ} {τ : ℝ}
    (hu : ∀ s ∈ Set.Icc 0 τ, u₁ s =ᵐ[unitIntervalMeasure] u₂ s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 τ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    mildOp f N u0 u₁ t x = mildOp f N u0 u₂ t x := by
  by_cases hxt : x + t ≤ 1
  · rw [mildOp_of_le f N u0 u₁ hxt, mildOp_of_le f N u0 u₂ hxt]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    exact plantF_congr_ae f (hu s ⟨hs.1, hs.2.trans ht.2⟩)
      ⟨by linarith [hx.1, hs.2], by linarith [hs.1]⟩
  · have hgt : 1 < x + t := lt_of_not_ge hxt
    rw [mildOp_of_gt f N u0 u₁ hgt, mildOp_of_gt f N u0 u₂ hgt]
    congr 1
    · exact truncVolterraK_congr_ae f N
        (hu (t - (1 - x)) ⟨by linarith, by linarith [hx.2, ht.2]⟩) ⟨zero_le_one, le_rfl⟩
    · refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
      exact plantF_congr_ae f (hu s ⟨by linarith [hs.1], hs.2.trans ht.2⟩)
        ⟨by linarith [hx.1, hs.2], by linarith [hs.1]⟩

/-- Canonical $L^\infty$ mild solution on a compact horizon $[0, \tau]$: a trajectory
$u \in L^\infty([0, \tau]; L^\infty(0, 1))$ admitting a jointly Borel measurable representative and
satisfying the characteristic integral equations pointwise on $[0, 1] \times [0, \tau]$. -/
def IsCanonicalMildSolOn (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (u0 : ℝ → ℝ) (τ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 τ, MemLinf01 (u t)) ∧
  (∃ M ≥ 0, ∀ t ∈ Set.Icc 0 τ, linfNorm (u t) ≤ M) ∧
  (∃ v : ℝ → ℝ → ℝ, Measurable (Function.uncurry v) ∧
    ∀ t ∈ Set.Icc 0 τ, u t =ᵐ[unitIntervalMeasure] v t) ∧
  (∀ t ∈ Set.Icc 0 τ, ∀ x ∈ Set.Icc (0 : ℝ) 1, u t x = mildOp f N u0 u t x)

/-- Canonical $L^\infty$ mild solution on a half-open maximal interval $[0, T_{\max})$. -/
def IsCanonicalMildSolIio (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (u0 : ℝ → ℝ) (Tmax : ℝ≥0∞) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ τ : ℝ, 0 ≤ τ → ENNReal.ofReal τ < Tmax → IsCanonicalMildSolOn f N u0 τ u

/-- Global canonical $L^\infty$ mild solution on $[0, \infty)$. -/
def IsCanonicalMildSol (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (u0 : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ τ : ℝ, 0 ≤ τ → IsCanonicalMildSolOn f N u0 τ u

/-- Canonical $L^2$ mild solution on a compact horizon $[0, \tau]$: a trajectory
$u \in L^\infty([0, \tau]; L^2(0, 1))$ admitting a jointly Borel measurable representative and
satisfying the characteristic integral equation a.e. on $[0, 1]$ at every $t \in [0, \tau]$. -/
def IsL2CanonicalMildSolOn (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (u0 : ℝ → ℝ) (τ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 τ, MemL201 (u t)) ∧
  (∃ M ≥ 0, ∀ t ∈ Set.Icc 0 τ, l2Norm (u t) ≤ M) ∧
  (∃ v : ℝ → ℝ → ℝ, Measurable (Function.uncurry v) ∧
    ∀ t ∈ Set.Icc 0 τ, u t =ᵐ[unitIntervalMeasure] v t) ∧
  (∀ t ∈ Set.Icc 0 τ, u t =ᵐ[unitIntervalMeasure] mildOp f N u0 u t)

/-- Canonical $L^2$ mild solution on a half-open maximal interval $[0, T_{\max})$. -/
def IsL2CanonicalMildSolIio (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (u0 : ℝ → ℝ) (Tmax : ℝ≥0∞) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ τ : ℝ, 0 ≤ τ → ENNReal.ofReal τ < Tmax → IsL2CanonicalMildSolOn f N u0 τ u

/-- Global canonical $L^2$ mild solution on $[0, \infty)$. -/
def IsL2CanonicalMildSol (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (u0 : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ τ : ℝ, 0 ≤ τ → IsL2CanonicalMildSolOn f N u0 τ u

theorem isCanonicalMildSolOn_iff (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (u0 : ℝ → ℝ) (τ : ℝ) (u : ℝ → ℝ → ℝ) :
    IsCanonicalMildSolOn f N u0 τ u ↔
      (∀ t ∈ Set.Icc 0 τ, MemLinf01 (u t)) ∧
      (∃ M ≥ 0, ∀ t ∈ Set.Icc 0 τ, linfNorm (u t) ≤ M) ∧
      (∃ v : ℝ → ℝ → ℝ, Measurable (Function.uncurry v) ∧
        ∀ t ∈ Set.Icc 0 τ, u t =ᵐ[unitIntervalMeasure] v t) ∧
      (∀ t ∈ Set.Icc 0 τ, ∀ x ∈ Set.Icc (0 : ℝ) 1, u t x = mildOp f N u0 u t x) := by rfl

theorem isCanonicalMildSolIio_iff (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (u0 : ℝ → ℝ) (Tmax : ℝ≥0∞) (u : ℝ → ℝ → ℝ) :
    IsCanonicalMildSolIio f N u0 Tmax u ↔
      ∀ τ : ℝ, 0 ≤ τ → ENNReal.ofReal τ < Tmax → IsCanonicalMildSolOn f N u0 τ u := by rfl

theorem isCanonicalMildSol_iff (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (u0 : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsCanonicalMildSol f N u0 u ↔
      ∀ τ : ℝ, 0 ≤ τ → IsCanonicalMildSolOn f N u0 τ u := by rfl

theorem isL2CanonicalMildSolOn_iff (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (u0 : ℝ → ℝ) (τ : ℝ) (u : ℝ → ℝ → ℝ) :
    IsL2CanonicalMildSolOn f N u0 τ u ↔
      (∀ t ∈ Set.Icc 0 τ, MemL201 (u t)) ∧
      (∃ M ≥ 0, ∀ t ∈ Set.Icc 0 τ, l2Norm (u t) ≤ M) ∧
      (∃ v : ℝ → ℝ → ℝ, Measurable (Function.uncurry v) ∧
        ∀ t ∈ Set.Icc 0 τ, u t =ᵐ[unitIntervalMeasure] v t) ∧
      (∀ t ∈ Set.Icc 0 τ, u t =ᵐ[unitIntervalMeasure] mildOp f N u0 u t) := by rfl

theorem isL2CanonicalMildSolIio_iff (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (u0 : ℝ → ℝ) (Tmax : ℝ≥0∞) (u : ℝ → ℝ → ℝ) :
    IsL2CanonicalMildSolIio f N u0 Tmax u ↔
      ∀ τ : ℝ, 0 ≤ τ → ENNReal.ofReal τ < Tmax → IsL2CanonicalMildSolOn f N u0 τ u := by rfl

theorem isL2CanonicalMildSol_iff (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (u0 : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsL2CanonicalMildSol f N u0 u ↔
      ∀ τ : ℝ, 0 ≤ τ → IsL2CanonicalMildSolOn f N u0 τ u := by rfl

section CanonicalMildSolAPI

variable {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {N : ℕ} {u0 : ℝ → ℝ}

theorem IsCanonicalMildSolOn.memLinf01 {τ : ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsCanonicalMildSolOn f N u0 τ u) {t : ℝ} (ht : t ∈ Set.Icc 0 τ) : MemLinf01 (u t) := by
  exact h.1 t ht

theorem IsCanonicalMildSolOn.bound {τ : ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsCanonicalMildSolOn f N u0 τ u) : ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 τ, linfNorm (u t) ≤ M := by
  exact h.2.1

theorem IsCanonicalMildSolOn.measurable_rep {τ : ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsCanonicalMildSolOn f N u0 τ u) :
    ∃ v : ℝ → ℝ → ℝ, Measurable (Function.uncurry v) ∧
      ∀ t ∈ Set.Icc 0 τ, u t =ᵐ[unitIntervalMeasure] v t := by
  exact h.2.2.1

theorem IsCanonicalMildSolOn.eq_mildOp {τ : ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsCanonicalMildSolOn f N u0 τ u) {t : ℝ} (ht : t ∈ Set.Icc 0 τ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : u t x = mildOp f N u0 u t x := by
  exact h.2.2.2 t ht x hx

theorem IsL2CanonicalMildSolOn.memL201 {τ : ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsL2CanonicalMildSolOn f N u0 τ u) {t : ℝ} (ht : t ∈ Set.Icc 0 τ) : MemL201 (u t) := by
  exact h.1 t ht

theorem IsL2CanonicalMildSolOn.bound {τ : ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsL2CanonicalMildSolOn f N u0 τ u) : ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 τ, l2Norm (u t) ≤ M := by
  exact h.2.1

theorem IsL2CanonicalMildSolOn.measurable_rep {τ : ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsL2CanonicalMildSolOn f N u0 τ u) :
    ∃ v : ℝ → ℝ → ℝ, Measurable (Function.uncurry v) ∧
      ∀ t ∈ Set.Icc 0 τ, u t =ᵐ[unitIntervalMeasure] v t := by
  exact h.2.2.1

theorem IsL2CanonicalMildSolOn.ae_eq_mildOp {τ : ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsL2CanonicalMildSolOn f N u0 τ u) {t : ℝ} (ht : t ∈ Set.Icc 0 τ) :
    u t =ᵐ[unitIntervalMeasure] mildOp f N u0 u t := by
  exact h.2.2.2 t ht

theorem IsCanonicalMildSolOn.mono {τ₁ τ₂ : ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsCanonicalMildSolOn f N u0 τ₂ u) (hτ : τ₁ ≤ τ₂) :
    IsCanonicalMildSolOn f N u0 τ₁ u := by
  have hsub : Set.Icc 0 τ₁ ⊆ Set.Icc 0 τ₂ := Set.Icc_subset_Icc_right hτ
  obtain ⟨hmem, ⟨M, hM0, hM⟩, ⟨v, hv_meas, hv_ae⟩, heq⟩ := h
  exact ⟨fun t ht ↦ hmem t (hsub ht), ⟨M, hM0, fun t ht ↦ hM t (hsub ht)⟩,
    ⟨v, hv_meas, fun t ht ↦ hv_ae t (hsub ht)⟩, fun t ht ↦ heq t (hsub ht)⟩

theorem IsL2CanonicalMildSolOn.mono {τ₁ τ₂ : ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsL2CanonicalMildSolOn f N u0 τ₂ u) (hτ : τ₁ ≤ τ₂) :
    IsL2CanonicalMildSolOn f N u0 τ₁ u := by
  have hsub : Set.Icc 0 τ₁ ⊆ Set.Icc 0 τ₂ := Set.Icc_subset_Icc_right hτ
  obtain ⟨hmem, ⟨M, hM0, hM⟩, ⟨v, hv_meas, hv_ae⟩, heq⟩ := h
  exact ⟨fun t ht ↦ hmem t (hsub ht), ⟨M, hM0, fun t ht ↦ hM t (hsub ht)⟩,
    ⟨v, hv_meas, fun t ht ↦ hv_ae t (hsub ht)⟩, fun t ht ↦ heq t (hsub ht)⟩

theorem isCanonicalMildSolIio_top_iff (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (u0 : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsCanonicalMildSolIio f N u0 ⊤ u ↔ IsCanonicalMildSol f N u0 u := by
  rw [isCanonicalMildSolIio_iff, isCanonicalMildSol_iff]
  exact ⟨fun h τ hτ ↦ h τ hτ ENNReal.ofReal_lt_top, fun h τ hτ _ ↦ h τ hτ⟩

theorem isL2CanonicalMildSolIio_top_iff (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (u0 : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsL2CanonicalMildSolIio f N u0 ⊤ u ↔ IsL2CanonicalMildSol f N u0 u := by
  rw [isL2CanonicalMildSolIio_iff, isL2CanonicalMildSol_iff]
  exact ⟨fun h τ hτ ↦ h τ hτ ENNReal.ofReal_lt_top, fun h τ hτ _ ↦ h τ hτ⟩

theorem IsCanonicalMildSolOn.to_L2 {τ : ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsCanonicalMildSolOn f N u0 τ u) : IsL2CanonicalMildSolOn f N u0 τ u := by
  obtain ⟨hmem, ⟨M, hM0, hM⟩, hv, heq⟩ := h
  refine ⟨fun t ht ↦ memL201_of_memLinf01 (hmem t ht),
    ⟨M, hM0, fun t ht ↦ (l2Norm_le_linfNorm (hmem t ht)).trans (hM t ht)⟩, hv, fun t ht ↦ ?_⟩
  rw [Filter.EventuallyEq, unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall (heq t ht)

theorem IsCanonicalMildSolIio.to_L2 {Tmax : ℝ≥0∞} {u : ℝ → ℝ → ℝ}
    (h : IsCanonicalMildSolIio f N u0 Tmax u) : IsL2CanonicalMildSolIio f N u0 Tmax u := by
  exact fun τ hτ hlt ↦ (h τ hτ hlt).to_L2

theorem IsCanonicalMildSol.to_L2 {u : ℝ → ℝ → ℝ}
    (h : IsCanonicalMildSol f N u0 u) : IsL2CanonicalMildSol f N u0 u := by
  exact fun τ hτ ↦ (h τ hτ).to_L2

theorem IsCanonicalMildSolOn.initial {τ : ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsCanonicalMildSolOn f N u0 τ u) (hτ : 0 ≤ τ) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, u 0 x = u0 x := by
  intro x hx
  rw [h.eq_mildOp ⟨le_rfl, hτ⟩ hx, mildOp_zero_time f N u0 u hx.2]

theorem IsL2CanonicalMildSolOn.initial_ae {τ : ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsL2CanonicalMildSolOn f N u0 τ u) (hτ : 0 ≤ τ) :
    u 0 =ᵐ[unitIntervalMeasure] u0 := by
  have hx01 : ∀ᵐ x ∂unitIntervalMeasure, x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [unitIntervalMeasure_def]; exact self_mem_ae_restrict measurableSet_Icc
  filter_upwards [h.ae_eq_mildOp ⟨le_rfl, hτ⟩, hx01] with x hx hmem
  rw [hx, mildOp_zero_time f N u0 u hmem.2]

end CanonicalMildSolAPI

end Papers.arxiv_2607_04361
