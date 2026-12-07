/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lies Beers, Raffaella Mulas, Jan Petr,
   "Cheeger-type inequalities for the second largest spectral gap from $1$ of the normalized
   Laplacian", arXiv:2606.08061v1, https://arxiv.org/abs/2606.08061. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2606_08061.Properties

/-!
# Sharp Upper Bounds on $\tau^2$ in Terms of the Two-Step Cheeger Constant

This module formalizes the sharp upper bound on the squared second largest spectral distance from
`1` of the normalized Laplacian in terms of the two-step Cheeger constant `h̃(G)`, together with
its equality characterization and Bernoulli-type corollary, under standard Lean axioms, following
Beers–Mulas–Petr (`arXiv:2606.08061v2`):

1. **Auxiliary fraction and probabilistic inequalities (`min_le_mediant`, `mediant_le_max`,
   `measure_ratio_ge_expectation_div_pos`, `exists_ratio_ge_weighted_avg`)**: mediant bounds for
   ratios with positive denominators and the measure-theoretic and finite weighted first-moment
   ratio attainment lemmas.
2. **Half-volume normalized test function (`exists_normalized_sub_halfVolume_fun`)**: construction
   via a degree-weighted median shift, positive/negative part splitting, and supremum normalization
   of a function `f : V → ℝ` with `0 ≤ f ≤ 1`, `1 ∈ range f`, `0 < vol(supp f) ≤ vol(V) / 2`,
   and `τ(G)² ≤ RQ(f)`.
3. **Threshold-layer sweep (`exists_halfVolume_twoStepExpansion_bound`)**: Cauchy–Schwarz
   decomposition of `RQ(f)` and sweep over squared-level sets `S_k = {v | u_{k+1} ≤ f(v)²}` to
   obtain `S ∈ halfVolumeSubsets G` with `RQ(f) ≤ √(1 - (1 - h̃(S))²)`.
4. **Sharp upper bound and equality characterization**:
   `τ(G)² ≤ √(1 - (1 - h̃(G))²)` with equality if and only if `G` is bipartite or disconnected,
   and the Bernoulli corollary
   `τ(G)² ≤ 1 - (1 - h̃(G))² / 2` with the same equality characterization.

## Main declarations

- `min_le_mediant`, `mediant_le_max`, `measure_ratio_ge_expectation_div_pos`,
  `exists_ratio_ge_weighted_avg`.
- `exists_normalized_sub_halfVolume_fun`, `exists_halfVolume_twoStepExpansion_bound`.
- `sq_secondLargestSpectralGap_le_sqrt_one_sub_one_sub_twoStepCheegerConstant_sq`,
  `sq_secondLargestSpectralGap_eq_sqrt_one_sub_one_sub_twoStepCheegerConstant_sq_iff`.
- `sq_secondLargestSpectralGap_le_one_sub_half_sq`,
  `sq_secondLargestSpectralGap_eq_one_sub_half_sq_iff`.

## Source correspondence

Corresponds to Section 6 and Section 7 of
`Cheeger.tex` (`arXiv:2606.08061v2`):
- `\label{thm:upper}`, `\label{cor:upper}`.
- `\label{rmk:minmax}`, `\label{cl:equality}`.

## Formalization Notes

None.
-/

public section

open Finset Matrix SimpleGraph
open scoped InnerProductSpace

namespace Papers.arxiv_2606_08061

section AuxiliaryLemmas

/-- Mediant lower bound: for any `p, r : ℝ` and `0 < q`, `0 < s`,
`min (p / q) (r / s) ≤ (p + r) / (q + s)`. -/
theorem min_le_mediant {p r q s : ℝ} (hq : 0 < q) (hs : 0 < s) :
    min (p / q) (r / s) ≤ (p + r) / (q + s) := by
  have hqs : 0 < q + s := add_pos hq hs
  rcases le_total (p / q) (r / s) with h | h
  · rw [min_eq_left h, div_le_div_iff₀ hq hqs]
    have hpq : p * s ≤ r * q := (div_le_div_iff₀ hq hs).mp h
    linarith
  · rw [min_eq_right h, div_le_div_iff₀ hs hqs]
    have hrq : r * q ≤ p * s := (div_le_div_iff₀ hs hq).mp h
    linarith

/-- Mediant upper bound: for any `p, r : ℝ` and `0 < q`, `0 < s`,
`(p + r) / (q + s) ≤ max (p / q) (r / s)`. -/
theorem mediant_le_max {p r q s : ℝ} (hq : 0 < q) (hs : 0 < s) :
    (p + r) / (q + s) ≤ max (p / q) (r / s) := by
  have hqs : 0 < q + s := add_pos hq hs
  rcases le_total (p / q) (r / s) with h | h
  · rw [max_eq_right h, div_le_div_iff₀ hqs hs]
    have hpq : p * s ≤ r * q := (div_le_div_iff₀ hq hs).mp h
    linarith
  · rw [max_eq_left h, div_le_div_iff₀ hqs hq]
    have hrq : r * q ≤ p * s := (div_le_div_iff₀ hs hq).mp h
    linarith

private lemma integral_pos_of_ae_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : MeasureTheory.Integrable f μ) (hf_pos : ∀ᵐ ω ∂μ, 0 < f ω) :
    0 < ∫ ω, f ω ∂μ := by
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae (hf_pos.mono fun _ h ↦ h.le) hf]
  have h0 : μ {ω | ¬ 0 < f ω} = 0 := MeasureTheory.ae_iff.mp hf_pos
  have huniv : (Set.univ : Set Ω) ⊆ {ω | 0 < f ω} ∪ {ω | ¬ 0 < f ω} := fun ω _ ↦ em _
  have h1 : (1 : ENNReal) ≤ μ {ω | 0 < f ω} + μ {ω | ¬ 0 < f ω} := by
    calc (1 : ENNReal) = μ Set.univ := MeasureTheory.measure_univ.symm
      _ ≤ μ ({ω | 0 < f ω} ∪ {ω | ¬ 0 < f ω}) := MeasureTheory.measure_mono huniv
      _ ≤ μ {ω | 0 < f ω} + μ {ω | ¬ 0 < f ω} := MeasureTheory.measure_union_le _ _
  rw [h0, add_zero] at h1
  have hsub : {ω | 0 < f ω} ⊆ Function.support f := fun _ h ↦ h.ne'
  exact zero_lt_one.trans_le (h1.trans (MeasureTheory.measure_mono hsub))

/-- Probabilistic ratio attainment: for integrable real-valued random variables `X` and `Y` on a
probability space `(Ω, μ)` with `Y > 0` almost surely, the event `(𝔼 X) / (𝔼 Y) ≤ X / Y` has
strictly positive probability. -/
theorem measure_ratio_ge_expectation_div_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MeasureTheory.Integrable X μ) (hY : MeasureTheory.Integrable Y μ)
    (hY_pos : ∀ᵐ ω ∂μ, 0 < Y ω) :
    0 < μ {ω | (∫ x, X x ∂μ) / (∫ x, Y x ∂μ) ≤ X ω / Y ω} := by
  have hEY_pos : 0 < ∫ x, Y x ∂μ := integral_pos_of_ae_pos hY hY_pos
  let c : ℝ := (∫ x, X x ∂μ) / (∫ x, Y x ∂μ)
  have hZ_int : MeasureTheory.Integrable (fun ω ↦ c * Y ω - X ω) μ :=
    (hY.const_mul c).sub hX
  have hZ_zero : ∫ ω, (c * Y ω - X ω) ∂μ = 0 := by
    rw [MeasureTheory.integral_sub (hY.const_mul c) hX, MeasureTheory.integral_const_mul]
    dsimp only [c]
    rw [div_mul_cancel₀ _ hEY_pos.ne', sub_self]
  by_contra hnot
  have hμ0 : μ {ω | c ≤ X ω / Y ω} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
  have hlt_ae : ∀ᵐ ω ∂μ, X ω / Y ω < c :=
    MeasureTheory.ae_iff.mpr (by simpa only [not_lt] using hμ0)
  have hZ_pos : ∀ᵐ ω ∂μ, 0 < c * Y ω - X ω := by
    filter_upwards [hY_pos, hlt_ae] with ω hYω hlt
    exact sub_pos.mpr ((div_lt_iff₀ hYω).mp hlt)
  linarith [integral_pos_of_ae_pos hZ_int hZ_pos]

/-- Finite weighted ratio attainment: on a nonempty finite sample space `s` with strictly positive
weights `w` and `Y > 0` on `s`, there exists `i ∈ s` with
`(∑ j ∈ s, w j * X j) / (∑ j ∈ s, w j * Y j) ≤ X i / Y i`. -/
theorem exists_ratio_ge_weighted_avg {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (w X Y : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i) (hY : ∀ i ∈ s, 0 < Y i) :
    ∃ i ∈ s, (∑ j ∈ s, w j * X j) / (∑ j ∈ s, w j * Y j) ≤ X i / Y i := by
  have hYsum : 0 < ∑ k ∈ s, w k * Y k :=
    Finset.sum_pos (fun i hi ↦ mul_pos (hw i hi) (hY i hi)) hs
  let μ : ℝ := (∑ k ∈ s, w k * X k) / (∑ k ∈ s, w k * Y k)
  have hlin : ∑ j ∈ s, w j * (X j - μ * Y j) = 0 := by
    have hterm : ∀ j ∈ s, w j * (X j - μ * Y j) = w j * X j - μ * (w j * Y j) := fun j _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp only [μ]
    rw [div_mul_cancel₀ _ hYsum.ne', sub_self]
  by_contra hno
  push Not at hno
  have hneg : (∑ j ∈ s, w j * (X j - μ * Y j)) < ∑ _j ∈ s, (0 : ℝ) := by
    refine Finset.sum_lt_sum_of_nonempty hs fun i hi ↦ ?_
    have hlt : X i < μ * Y i := (div_lt_iff₀ (hY i hi)).mp (hno i hi)
    have hsub : X i - μ * Y i < 0 := sub_lt_zero.mpr hlt
    exact mul_neg_of_pos_of_neg (hw i hi) hsub
  simp only [Finset.sum_const_zero] at hneg
  linarith

end AuxiliaryLemmas

section HalfVolumeTestFunction

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma twoStepRayleigh_le_sub_const [Nonempty V]
    (hdeg : ∀ v : V, 0 < G.degree v) {g : V → ℝ} (hg0 : g ≠ 0) (hg1 : G.degInner g 1 = 0)
    (c : ℝ) :
    twoStepRayleigh G g ≤ twoStepRayleigh G (g - c • (1 : V → ℝ)) := by
  by_cases hc : c = 0
  · subst hc; simp
  have hvV_pos : 0 < G.degInner (1 : V → ℝ) 1 :=
    G.degInner_self_pos_of_ne_zero hdeg one_ne_zero
  have hgg_pos : 0 < G.degInner g g := G.degInner_self_pos_of_ne_zero hdeg hg0
  have hM1 : twoStepWalkMatrix G *ᵥ (1 : V → ℝ) = 1 := by
    rw [twoStepWalkMatrix_def, ← Matrix.mulVec_mulVec (1 : V → ℝ),
      G.normWalkMatrix_mulVec_one hdeg, G.normWalkMatrix_mulVec_one hdeg]
  have hMg1 : G.degInner (twoStepWalkMatrix G *ᵥ g) 1 = 0 := by
    rw [degInner_twoStepWalkMatrix_comm, hM1, hg1]
  have hden : G.degInner (g - c • (1 : V → ℝ)) (g - c • (1 : V → ℝ)) =
      G.degInner g g + c ^ 2 * G.degInner 1 1 := by
    rw [G.degInner_sub_left, G.degInner_sub_right, G.degInner_sub_right,
      G.degInner_smul_left, G.degInner_smul_right, G.degInner_smul_left,
      G.degInner_smul_right, G.degInner_comm 1 g, hg1]
    ring
  have hnum : G.degInner (twoStepWalkMatrix G *ᵥ (g - c • (1 : V → ℝ)))
      (g - c • (1 : V → ℝ)) =
      G.degInner (twoStepWalkMatrix G *ᵥ g) g + c ^ 2 * G.degInner 1 1 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hM1, G.degInner_sub_left, G.degInner_sub_right,
      G.degInner_sub_right, G.degInner_smul_left, G.degInner_smul_right, G.degInner_smul_left,
      G.degInner_smul_right, G.degInner_comm 1 g, hg1, hMg1]
    ring
  have hs : 0 < c ^ 2 * G.degInner (1 : V → ℝ) 1 := mul_pos (sq_pos_of_ne_zero hc) hvV_pos
  have hmed := min_le_mediant (p := G.degInner (twoStepWalkMatrix G *ᵥ g) g)
    (r := c ^ 2 * G.degInner (1 : V → ℝ) 1) hgg_pos hs
  have hr_div : (c ^ 2 * G.degInner (1 : V → ℝ) 1) / (c ^ 2 * G.degInner (1 : V → ℝ) 1) = 1 :=
    div_self hs.ne'
  rw [hr_div, ← twoStepRayleigh_def, min_eq_left (twoStepRayleigh_le_one G g)] at hmed
  conv_rhs => rw [twoStepRayleigh_def, hnum, hden]
  exact hmed

private lemma exists_weighted_median_cut [Nonempty V]
    (hdeg : ∀ v : V, 0 < G.degree v) (g : V → ℝ) :
    ∃ c : ℝ,
      2 * G.vol (Finset.univ.filter fun u ↦ c < g u) ≤ G.vol Finset.univ ∧
      2 * G.vol (Finset.univ.filter fun u ↦ g u < c) ≤ G.vol Finset.univ := by
  classical
  have hV : 0 < G.vol Finset.univ :=
    G.vol_pos_of_nonempty hdeg Finset.univ_nonempty
  let T : Finset ℝ := Finset.univ.image g
  let Tgood : Finset ℝ :=
    T.filter fun t ↦ G.vol Finset.univ ≤ 2 * G.vol (Finset.univ.filter fun u ↦ g u ≤ t)
  have hTgood_ne : Tgood.Nonempty := by
    have hTne : T.Nonempty := Finset.univ_nonempty.image g
    let tmax := T.max' hTne
    refine ⟨tmax, Finset.mem_filter.mpr ⟨Finset.max'_mem T hTne, ?_⟩⟩
    have hall : (Finset.univ.filter fun u ↦ g u ≤ tmax) = Finset.univ :=
      Finset.filter_eq_self.mpr fun u _ ↦
        Finset.le_max' T (g u) (Finset.mem_image_of_mem g (Finset.mem_univ u))
    rw [hall]
    omega
  let m := Tgood.min' hTgood_ne
  have hm_ge : G.vol Finset.univ ≤ 2 * G.vol (Finset.univ.filter fun u ↦ g u ≤ m) :=
    (Finset.mem_filter.mp (Finset.min'_mem Tgood hTgood_ne)).2
  have hgt : 2 * G.vol (Finset.univ.filter fun u ↦ m < g u) ≤ G.vol Finset.univ := by
    have hcompl : (Finset.univ.filter fun u ↦ m < g u) =
        (Finset.univ.filter fun u ↦ g u ≤ m)ᶜ := by
      ext u; simp [not_le]
    rw [hcompl]
    have hp := G.vol_add_vol_compl (Finset.univ.filter fun u ↦ g u ≤ m)
    omega
  have hlt : 2 * G.vol (Finset.univ.filter fun u ↦ g u < m) ≤ G.vol Finset.univ := by
    by_cases hprev : (T.filter fun t ↦ t < m).Nonempty
    · let tprev := (T.filter fun t ↦ t < m).max' hprev
      have htprev_mem : tprev ∈ T.filter fun t ↦ t < m := Finset.max'_mem _ hprev
      have htprev_lt : tprev < m := (Finset.mem_filter.mp htprev_mem).2
      have htprev_not : tprev ∉ Tgood := fun hg ↦ htprev_lt.not_ge (Finset.min'_le Tgood tprev hg)
      have htprev_strict :
          2 * G.vol (Finset.univ.filter fun u ↦ g u ≤ tprev) < G.vol Finset.univ := by
        by_contra hge
        exact htprev_not
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp htprev_mem).1, not_lt.mp hge⟩)
      have hset :
          (Finset.univ.filter fun u ↦ g u < m) = Finset.univ.filter fun u ↦ g u ≤ tprev := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hu ↦ Finset.le_max' _ (g u) (Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem g (Finset.mem_univ u), hu⟩),
          fun hu ↦ hu.trans_lt htprev_lt⟩
      rw [hset]
      omega
    · have hempty : (Finset.univ.filter fun u ↦ g u < m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro u _ hgu
        exact hprev
          ⟨g u, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem g (Finset.mem_univ u), hgu⟩⟩
      rw [hempty, G.vol_empty]
      omega
  exact ⟨m, hgt, hlt⟩

private lemma twoStepRayleigh_le_pos_or_neg_part
    (hdeg : ∀ v : V, 0 < G.degree v) {gtilde : V → ℝ} (hgt0 : gtilde ≠ 0) :
    let gp : V → ℝ := fun v ↦ max (gtilde v) 0
    let gm : V → ℝ := fun v ↦ max (-gtilde v) 0
    (gp ≠ 0 ∧ twoStepRayleigh G gtilde ≤ twoStepRayleigh G gp) ∨
      (gm ≠ 0 ∧ twoStepRayleigh G gtilde ≤ twoStepRayleigh G gm) := by
  intro gp gm
  have hdecomp : gtilde = gp - gm := by
    ext v
    simp only [gp, gm, Pi.sub_apply]
    rcases le_total 0 (gtilde v) with hv | hv
    · rw [max_eq_left hv, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right hv, max_eq_left (by linarith), zero_sub, neg_neg]
  by_cases hgp0 : gp = 0
  · right
    have hgt_eq : gtilde = (-1 : ℝ) • gm := by
      ext v
      have hpv : gp v = 0 := congrFun hgp0 v
      have hdv := congrFun hdecomp v
      simp only [Pi.sub_apply, hpv, zero_sub, Pi.smul_apply, smul_eq_mul, neg_one_mul] at hdv ⊢
      exact hdv
    have hgm0 : gm ≠ 0 := fun h0 ↦ hgt0 (by simp [hgt_eq, h0])
    refine ⟨hgm0, ?_⟩
    rw [hgt_eq, twoStepRayleigh_smul G (by norm_num : (-1 : ℝ) ≠ 0)]
  by_cases hgm0 : gm = 0
  · left
    have hgt_eq : gtilde = gp := by
      ext v
      have hmv : gm v = 0 := congrFun hgm0 v
      have hdv := congrFun hdecomp v
      simp only [Pi.sub_apply, hmv, sub_zero] at hdv ⊢
      exact hdv
    refine ⟨hgp0, ?_⟩
    rw [hgt_eq]
  have horth : G.degInner gp gm = 0 := by
    rw [G.degInner_def]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hpm : gp v * gm v = 0 := by
      rcases le_total 0 (gtilde v) with hv | hv
      · simp [gp, gm, hv]
      · simp [gp, gm, hv]
    rw [hpm, zero_mul]
  have hden : G.degInner gtilde gtilde = G.degInner gp gp + G.degInner gm gm := by
    rw [hdecomp, G.degInner_sub_left, G.degInner_sub_right, G.degInner_sub_right,
      G.degInner_comm gm gp, horth]
    ring
  have hcross1 : 0 ≤ G.degInner (twoStepWalkMatrix G *ᵥ gp) gm := by
    rw [G.degInner_def]
    refine Finset.sum_nonneg fun v _ ↦ ?_
    have hM : 0 ≤ (twoStepWalkMatrix G *ᵥ gp) v := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun u _ ↦
        mul_nonneg (twoStepWalkMatrix_nonneg G v u) (le_max_right _ _)
    exact mul_nonneg (mul_nonneg hM (le_max_right _ _)) (Nat.cast_nonneg _)
  have hcross2 : 0 ≤ G.degInner (twoStepWalkMatrix G *ᵥ gm) gp := by
    rw [G.degInner_def]
    refine Finset.sum_nonneg fun v _ ↦ ?_
    have hM : 0 ≤ (twoStepWalkMatrix G *ᵥ gm) v := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun u _ ↦
        mul_nonneg (twoStepWalkMatrix_nonneg G v u) (le_max_right _ _)
    exact mul_nonneg (mul_nonneg hM (le_max_right _ _)) (Nat.cast_nonneg _)
  have hnum_le : G.degInner (twoStepWalkMatrix G *ᵥ gtilde) gtilde ≤
      G.degInner (twoStepWalkMatrix G *ᵥ gp) gp +
        G.degInner (twoStepWalkMatrix G *ᵥ gm) gm := by
    rw [hdecomp, Matrix.mulVec_sub, G.degInner_sub_left, G.degInner_sub_right,
      G.degInner_sub_right]
    linarith
  have hpp_pos : 0 < G.degInner gp gp := G.degInner_self_pos_of_ne_zero hdeg hgp0
  have hmm_pos : 0 < G.degInner gm gm := G.degInner_self_pos_of_ne_zero hdeg hgm0
  have hmed := mediant_le_max (p := G.degInner (twoStepWalkMatrix G *ᵥ gp) gp)
    (r := G.degInner (twoStepWalkMatrix G *ᵥ gm) gm) hpp_pos hmm_pos
  have hdiv_le : G.degInner (twoStepWalkMatrix G *ᵥ gtilde) gtilde / G.degInner gtilde gtilde ≤
      (G.degInner (twoStepWalkMatrix G *ᵥ gp) gp +
        G.degInner (twoStepWalkMatrix G *ᵥ gm) gm) / (G.degInner gp gp + G.degInner gm gm) := by
    rw [hden]
    exact div_le_div_of_nonneg_right hnum_le (add_pos hpp_pos hmm_pos).le
  have hle_max : twoStepRayleigh G gtilde ≤ max (twoStepRayleigh G gp) (twoStepRayleigh G gm) := by
    simp only [twoStepRayleigh_def]
    exact hdiv_le.trans hmed
  rcases le_total (twoStepRayleigh G gp) (twoStepRayleigh G gm) with hle | hge
  · rw [max_eq_right hle] at hle_max
    exact Or.inr ⟨hgm0, hle_max⟩
  · rw [max_eq_left hge] at hle_max
    exact Or.inl ⟨hgp0, hle_max⟩

/-- Half-volume normalized test function: on a nonempty graph without isolated vertices, there
exists a nonzero function `f : V → ℝ` with `τ(G)² ≤ RQ(f)`, `0 < vol(supp f) ≤ vol(V) / 2`,
`0 ≤ f ≤ 1`, and `1 ∈ range f`. -/
theorem exists_normalized_sub_halfVolume_fun [DecidableEq V] [Nonempty V]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    ∃ f : V → ℝ,
      f ≠ 0 ∧
      secondLargestSpectralGap G ^ 2 ≤ twoStepRayleigh G f ∧
      0 < G.vol (Finset.univ.filter fun v ↦ f v ≠ 0) ∧
      2 * G.vol (Finset.univ.filter fun v ↦ f v ≠ 0) ≤ G.vol Finset.univ ∧
      (∀ v : V, 0 ≤ f v ∧ f v ≤ 1) ∧
      ∃ v₀ : V, f v₀ = 1 := by
  obtain ⟨g, hg0, hg1, hRQg⟩ := exists_degInner_one_eq_zero_twoStepRayleigh_eq G hdeg
  obtain ⟨c, hc_gt, hc_lt⟩ := exists_weighted_median_cut G hdeg g
  let gtilde : V → ℝ := g - c • (1 : V → ℝ)
  have hgt0 : gtilde ≠ 0 := by
    intro h0
    have hgc : g = c • (1 : V → ℝ) := sub_eq_zero.mp h0
    have h11_pos : 0 < G.degInner (1 : V → ℝ) 1 :=
      G.degInner_self_pos_of_ne_zero hdeg one_ne_zero
    have hc0 : c = 0 := by
      have h := hg1
      rw [hgc, G.degInner_smul_left] at h
      exact (mul_eq_zero.mp h).resolve_right h11_pos.ne'
    exact hg0 (by simp [hgc, hc0])
  have hRQ_gt : secondLargestSpectralGap G ^ 2 ≤ twoStepRayleigh G gtilde :=
    hRQg ▸ twoStepRayleigh_le_sub_const G hdeg hg0 hg1 c
  let gp : V → ℝ := fun v ↦ max (gtilde v) 0
  let gm : V → ℝ := fun v ↦ max (-gtilde v) 0
  have hgp_vol : 2 * G.vol (Finset.univ.filter fun v ↦ gp v ≠ 0) ≤ G.vol Finset.univ := by
    have hset : (Finset.univ.filter fun v ↦ gp v ≠ 0) =
        Finset.univ.filter fun v ↦ c < g v := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, gp, gtilde, Pi.sub_apply,
        Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, ne_eq, max_eq_right_iff, not_le,
        sub_pos]
    rwa [hset]
  have hgm_vol : 2 * G.vol (Finset.univ.filter fun v ↦ gm v ≠ 0) ≤ G.vol Finset.univ := by
    have hset : (Finset.univ.filter fun v ↦ gm v ≠ 0) =
        Finset.univ.filter fun v ↦ g v < c := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, gm, gtilde, Pi.sub_apply,
        Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, ne_eq, max_eq_right_iff, not_le,
        neg_sub, sub_pos]
    rwa [hset]
  have hchoice : ∃ ftilde : V → ℝ,
      ftilde ≠ 0 ∧
      (∀ v : V, 0 ≤ ftilde v) ∧
      2 * G.vol (Finset.univ.filter fun v ↦ ftilde v ≠ 0) ≤ G.vol Finset.univ ∧
      twoStepRayleigh G gtilde ≤ twoStepRayleigh G ftilde := by
    rcases twoStepRayleigh_le_pos_or_neg_part G hdeg hgt0 with ⟨hgp0, hle⟩ | ⟨hgm0, hle⟩
    · exact ⟨gp, hgp0, fun v ↦ le_max_right _ _, hgp_vol, hle⟩
    · exact ⟨gm, hgm0, fun v ↦ le_max_right _ _, hgm_vol, hle⟩
  obtain ⟨ftilde, hft0, hft_nonneg, hft_vol, hRQ_ft⟩ := hchoice
  let m : ℝ := (Finset.univ.image ftilde).max' (Finset.univ_nonempty.image ftilde)
  obtain ⟨v₀, _, hv₀_eq⟩ :=
    Finset.mem_image.mp (Finset.max'_mem (Finset.univ.image ftilde) _)
  have hft_le_m : ∀ v : V, ftilde v ≤ m := fun v ↦
    Finset.le_max' _ _ (Finset.mem_image_of_mem ftilde (Finset.mem_univ v))
  have hm_pos : 0 < m := by
    by_contra hle0
    push Not at hle0
    have hall0 : ftilde = 0 := by
      ext v
      exact le_antisymm ((hft_le_m v).trans hle0) (hft_nonneg v)
    exact hft0 hall0
  let f : V → ℝ := (m⁻¹) • ftilde
  have hf_v₀ : f v₀ = 1 := by
    have hv₀_m : ftilde v₀ = m := hv₀_eq
    simp only [f, Pi.smul_apply, smul_eq_mul, hv₀_m, inv_mul_cancel₀ hm_pos.ne']
  have hf0 : f ≠ 0 := fun h0 ↦ one_ne_zero (hf_v₀.symm.trans (congrFun h0 v₀))
  have hf_bounds : ∀ v : V, 0 ≤ f v ∧ f v ≤ 1 := fun v ↦ by
    refine ⟨mul_nonneg (inv_nonneg.mpr hm_pos.le) (hft_nonneg v), ?_⟩
    calc (m⁻¹) * ftilde v ≤ (m⁻¹) * m :=
          mul_le_mul_of_nonneg_left (hft_le_m v) (inv_nonneg.mpr hm_pos.le)
      _ = 1 := inv_mul_cancel₀ hm_pos.ne'
  have hsupp_eq : (Finset.univ.filter fun v ↦ f v ≠ 0) =
      Finset.univ.filter fun v ↦ ftilde v ≠ 0 := by
    ext v
    simp [f, inv_ne_zero hm_pos.ne']
  have hvol_pos : 0 < G.vol (Finset.univ.filter fun v ↦ f v ≠ 0) :=
    G.vol_pos_of_nonempty hdeg ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, by simp [hf_v₀]⟩⟩
  have hvol_half : 2 * G.vol (Finset.univ.filter fun v ↦ f v ≠ 0) ≤ G.vol Finset.univ := by
    rw [hsupp_eq]; exact hft_vol
  have hRQ_f : secondLargestSpectralGap G ^ 2 ≤ twoStepRayleigh G f := by
    rw [show f = (m⁻¹) • ftilde from rfl, twoStepRayleigh_smul G (inv_ne_zero hm_pos.ne')]
    exact hRQ_gt.trans hRQ_ft
  exact ⟨f, hf0, hRQ_f, hvol_pos, hvol_half, hf_bounds, v₀, hf_v₀⟩

end HalfVolumeTestFunction

section ThresholdSweepAndUpperBound

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private noncomputable def csMinEnergy (f : V → ℝ) : ℝ :=
  ∑ w : V, (G.degree w : ℝ)⁻¹ *
    ∑ u ∈ G.neighborFinset w, ∑ v ∈ G.neighborFinset w, min (f u) (f v) ^ 2

private noncomputable def csMaxEnergy (f : V → ℝ) : ℝ :=
  ∑ w : V, (G.degree w : ℝ)⁻¹ *
    ∑ u ∈ G.neighborFinset w, ∑ v ∈ G.neighborFinset w, max (f u) (f v) ^ 2

private noncomputable def degSqSum (f : V → ℝ) : ℝ :=
  ∑ w : V, (G.degree w : ℝ) * f w ^ 2

private lemma twoStepRayleigh_le_cauchySchwarz
    (hdeg : ∀ v : V, 0 < G.degree v) {f : V → ℝ} (hf0 : f ≠ 0) :
    twoStepRayleigh G f ≤
      (Real.sqrt (csMinEnergy G f) * Real.sqrt (csMaxEnergy G f)) / degSqSum G f ∧
      (twoStepRayleigh G f =
          (Real.sqrt (csMinEnergy G f) * Real.sqrt (csMaxEnergy G f)) / degSqSum G f →
        ∀ w : V, ∀ u ∈ G.neighborFinset w, ∀ v ∈ G.neighborFinset w, f u = f v) := by
  let I : Finset ((w : V) × V × V) :=
    (Finset.univ : Finset V).sigma fun w ↦ G.neighborFinset w ×ˢ G.neighborFinset w
  let a : (w : V) × V × V → ℝ := fun x ↦ min (f x.2.1) (f x.2.2) / Real.sqrt (G.degree x.1)
  let b : (w : V) × V × V → ℝ := fun x ↦ max (f x.2.1) (f x.2.2) / Real.sqrt (G.degree x.1)
  have hsum_ab : ∑ x ∈ I, a x * b x =
      ∑ w : V, (G.degree w : ℝ)⁻¹ * (∑ v ∈ G.neighborFinset w, f v) ^ 2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_product, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only [a, b]
    have hsqrt : Real.sqrt (G.degree w) * Real.sqrt (G.degree w) = (G.degree w : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    calc (min (f u) (f v) / Real.sqrt (G.degree w)) * (max (f u) (f v) / Real.sqrt (G.degree w))
        = (min (f u) (f v) * max (f u) (f v)) /
            (Real.sqrt (G.degree w) * Real.sqrt (G.degree w)) := div_mul_div_comm _ _ _ _
      _ = (f u * f v) / (G.degree w : ℝ) := by rw [min_mul_max, hsqrt]
      _ = (G.degree w : ℝ)⁻¹ * (f u * f v) := by rw [div_eq_inv_mul]
  have hsum_aa : ∑ x ∈ I, a x ^ 2 = csMinEnergy G f := by
    rw [csMinEnergy, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only [a]
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), div_eq_inv_mul]
  have hsum_bb : ∑ x ∈ I, b x ^ 2 = csMaxEnergy G f := by
    rw [csMaxEnergy, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only [b]
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), div_eq_inv_mul]
  have hcs : (∑ x ∈ I, a x * b x) ^ 2 ≤ (∑ x ∈ I, a x ^ 2) * (∑ x ∈ I, b x ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq I a b
  rw [hsum_ab, hsum_aa, hsum_bb] at hcs
  have hnum_nonneg : 0 ≤ ∑ w : V, (G.degree w : ℝ)⁻¹ * (∑ v ∈ G.neighborFinset w, f v) ^ 2 :=
    Finset.sum_nonneg fun w _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg _)
  have hA_nonneg : 0 ≤ csMinEnergy G f := by
    rw [← hsum_aa]; exact Finset.sum_nonneg fun x _ ↦ sq_nonneg _
  have hB_nonneg : 0 ≤ csMaxEnergy G f := by
    rw [← hsum_bb]; exact Finset.sum_nonneg fun x _ ↦ sq_nonneg _
  have hnum_le : ∑ w : V, (G.degree w : ℝ)⁻¹ * (∑ v ∈ G.neighborFinset w, f v) ^ 2 ≤
      Real.sqrt (csMinEnergy G f) * Real.sqrt (csMaxEnergy G f) := by
    calc ∑ w : V, (G.degree w : ℝ)⁻¹ * (∑ v ∈ G.neighborFinset w, f v) ^ 2
        = Real.sqrt ((∑ w : V, (G.degree w : ℝ)⁻¹ *
            (∑ v ∈ G.neighborFinset w, f v) ^ 2) ^ 2) := (Real.sqrt_sq hnum_nonneg).symm
      _ ≤ Real.sqrt (csMinEnergy G f * csMaxEnergy G f) := Real.sqrt_le_sqrt hcs
      _ = Real.sqrt (csMinEnergy G f) * Real.sqrt (csMaxEnergy G f) :=
          Real.sqrt_mul hA_nonneg _
  have hD_pos : 0 < degSqSum G f := by
    have hpos := G.degInner_self_pos_of_ne_zero hdeg hf0
    rw [G.degInner_def] at hpos
    have heq : degSqSum G f = ∑ w : V, f w * f w * (G.degree w : ℝ) := by
      dsimp only [degSqSum]
      refine Finset.sum_congr rfl fun w _ ↦ by ring
    rwa [heq]
  have hRQ_eq : twoStepRayleigh G f =
      (∑ w : V, (G.degree w : ℝ)⁻¹ * (∑ v ∈ G.neighborFinset w, f v) ^ 2) / degSqSum G f :=
    twoStepRayleigh_eq_sum G hdeg f
  refine ⟨?_, ?_⟩
  · rw [hRQ_eq]
    exact div_le_div_of_nonneg_right hnum_le hD_pos.le
  · intro heq w u hu v hv
    rw [hRQ_eq] at heq
    have hnum_eq : ∑ w : V, (G.degree w : ℝ)⁻¹ * (∑ v ∈ G.neighborFinset w, f v) ^ 2 =
        Real.sqrt (csMinEnergy G f) * Real.sqrt (csMaxEnergy G f) :=
      (div_left_inj₀ hD_pos.ne').mp heq
    have hcs_eq : (∑ x ∈ I, a x * b x) ^ 2 = (∑ x ∈ I, a x ^ 2) * (∑ x ∈ I, b x ^ 2) := by
      rw [hsum_ab, hsum_aa, hsum_bb, hnum_eq, mul_pow, Real.sq_sqrt hA_nonneg,
        Real.sq_sqrt hB_nonneg]
    have hlag : ∑ x ∈ I, ∑ y ∈ I, (a x * b y - a y * b x) ^ 2 =
        2 * ((∑ x ∈ I, a x ^ 2) * (∑ x ∈ I, b x ^ 2) - (∑ x ∈ I, a x * b x) ^ 2) := by
      have ht1 : (∑ x ∈ I, ∑ y ∈ I, a x ^ 2 * b y ^ 2) =
          (∑ x ∈ I, a x ^ 2) * (∑ y ∈ I, b y ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have ht2 : (∑ x ∈ I, ∑ y ∈ I, a y ^ 2 * b x ^ 2) =
          (∑ x ∈ I, a x ^ 2) * (∑ y ∈ I, b y ^ 2) := by
        rw [Finset.sum_comm]
        exact ht1
      have ht3 : (∑ x ∈ I, ∑ y ∈ I, (a x * b x) * (a y * b y)) =
          (∑ x ∈ I, a x * b x) ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
      have hexp : ∀ x y, (a x * b y - a y * b x) ^ 2 =
          (a x ^ 2 * b y ^ 2 + a y ^ 2 * b x ^ 2) -
            (a x * b x * (a y * b y) + a x * b x * (a y * b y)) :=
        fun x y ↦ by ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [ht1, ht2, ht3]
      ring
    rw [hcs_eq, sub_self, mul_zero] at hlag
    have hx_mem : (⟨w, (u, v)⟩ : (w : V) × V × V) ∈ I :=
      Finset.mem_sigma.mpr ⟨Finset.mem_univ w, Finset.mem_product.mpr ⟨hu, hv⟩⟩
    have hpair : ∀ z ∈ G.neighborFinset w, (min (f u) (f v) - max (f u) (f v)) * f z = 0 := by
      intro z hz
      let y : (w : V) × V × V := ⟨w, (z, z)⟩
      have hy_mem : y ∈ I :=
        Finset.mem_sigma.mpr ⟨Finset.mem_univ w, Finset.mem_product.mpr ⟨hz, hz⟩⟩
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ Finset.sum_nonneg fun y' _ ↦
        sq_nonneg _)).mp hlag ⟨w, (u, v)⟩ hx_mem
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun y' _ ↦ sq_nonneg _)).mp h1 y hy_mem
      have hdiff : a ⟨w, (u, v)⟩ * b y - a y * b ⟨w, (u, v)⟩ = 0 := sq_eq_zero_iff.mp h2
      have hdw_pos : 0 < Real.sqrt (G.degree w) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg w))
      have hay : a y = f z / Real.sqrt (G.degree w) := by simp [a, y]
      have hby : b y = f z / Real.sqrt (G.degree w) := by simp [b, y]
      rw [hay, hby] at hdiff
      dsimp only [a, b] at hdiff
      have hclear : ((min (f u) (f v) - max (f u) (f v)) * f z) /
          (Real.sqrt (G.degree w) * Real.sqrt (G.degree w)) = 0 := by
        calc ((min (f u) (f v) - max (f u) (f v)) * f z) /
              (Real.sqrt (G.degree w) * Real.sqrt (G.degree w))
            = (min (f u) (f v) / Real.sqrt (G.degree w)) * (f z / Real.sqrt (G.degree w)) -
                (f z / Real.sqrt (G.degree w)) * (max (f u) (f v) / Real.sqrt (G.degree w)) := by
              ring
          _ = 0 := hdiff
      exact (div_eq_zero_iff.mp hclear).resolve_right (mul_ne_zero hdw_pos.ne' hdw_pos.ne')
    by_cases hfu0 : f u = 0
    · by_cases hfv0 : f v = 0
      · exact hfu0.trans hfv0.symm
      · have hmm : min (f u) (f v) = max (f u) (f v) :=
          sub_eq_zero.mp ((mul_eq_zero.mp (hpair v hv)).resolve_right hfv0)
        linarith [min_le_left (f u) (f v), min_le_right (f u) (f v),
          le_max_left (f u) (f v), le_max_right (f u) (f v)]
    · have hmm : min (f u) (f v) = max (f u) (f v) :=
        sub_eq_zero.mp ((mul_eq_zero.mp (hpair u hu)).resolve_right hfu0)
      linarith [min_le_left (f u) (f v), min_le_right (f u) (f v),
        le_max_left (f u) (f v), le_max_right (f u) (f v)]

private lemma sum_neighborFinset_indicator [DecidableEq V] (S : Finset V) (w : V) :
    (∑ u ∈ G.neighborFinset w, if u ∈ S then (1 : ℝ) else 0) = (G.degreeIn S w : ℝ) := by
  rw [G.degreeIn_def, G.neighborFinsetIn_eq_inter, Finset.card_eq_sum_ones, Nat.cast_sum]
  have hfilt : (G.neighborFinset w).filter (· ∈ S) = G.neighborFinset w ∩ S := by
    ext v; simp
  rw [← hfilt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : v ∈ S <;> simp [hv]

private lemma sum_neighborFinset_pair_min_indicator [DecidableEq V] (S : Finset V) (w : V) :
    (∑ u ∈ G.neighborFinset w, ∑ v ∈ G.neighborFinset w,
      (if u ∈ S then (1 : ℝ) else 0) * (if v ∈ S then (1 : ℝ) else 0)) =
      (G.degreeIn S w : ℝ) ^ 2 := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_neighborFinset_indicator G S w, sq]

private lemma sum_neighborFinset_pair_max_indicator [DecidableEq V] (S : Finset V) (w : V) :
    (∑ u ∈ G.neighborFinset w, ∑ v ∈ G.neighborFinset w,
      ((if u ∈ S then (1 : ℝ) else 0) + (if v ∈ S then (1 : ℝ) else 0) -
        (if u ∈ S then (1 : ℝ) else 0) * (if v ∈ S then (1 : ℝ) else 0))) =
      2 * (G.degree w : ℝ) * (G.degreeIn S w : ℝ) - (G.degreeIn S w : ℝ) ^ 2 := by
  have h1 : (∑ u ∈ G.neighborFinset w, ∑ _v ∈ G.neighborFinset w,
      (if u ∈ S then (1 : ℝ) else 0)) = (G.degree w : ℝ) * (G.degreeIn S w : ℝ) := by
    simp_rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, ← Finset.mul_sum,
      sum_neighborFinset_indicator G S w]
  have h2 : (∑ _u ∈ G.neighborFinset w, ∑ v ∈ G.neighborFinset w,
      (if v ∈ S then (1 : ℝ) else 0)) = (G.degree w : ℝ) * (G.degreeIn S w : ℝ) := by
    simp_rw [sum_neighborFinset_indicator G S w, Finset.sum_const, G.card_neighborFinset_eq_degree,
      nsmul_eq_mul]
  have h3 := sum_neighborFinset_pair_min_indicator G S w
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h1, h2, h3]
  ring

private lemma threshold_layer_decomposition
    (hdeg : ∀ v : V, 0 < G.degree v) {f : V → ℝ}
    (hf_bounds : ∀ v : V, 0 ≤ f v ∧ f v ≤ 1) (hv₀ : ∃ v₀ : V, f v₀ = 1)
    (hvol_half : 2 * G.vol (Finset.univ.filter fun v ↦ f v ≠ 0) ≤ G.vol Finset.univ) :
    ∃ (m : ℕ) (Δ : Fin m → ℝ) (S : Fin m → Finset V),
      0 < m ∧
      (∀ k : Fin m, 0 < Δ k) ∧
      (∀ k : Fin m, S k ∈ halfVolumeSubsets G) ∧
      csMinEnergy G f =
        ∑ k : Fin m, Δ k * ∑ w : V, (G.degreeIn (S k) w : ℝ) ^ 2 / (G.degree w : ℝ) ∧
      csMaxEnergy G f =
        2 * (∑ k : Fin m, Δ k * (G.vol (S k) : ℝ)) -
          ∑ k : Fin m, Δ k * ∑ w : V, (G.degreeIn (S k) w : ℝ) ^ 2 / (G.degree w : ℝ) ∧
      degSqSum G f = ∑ k : Fin m, Δ k * (G.vol (S k) : ℝ) := by
  classical
  obtain ⟨v₀, hv₀_eq⟩ := hv₀
  let U : Finset ℝ := insert (0 : ℝ) (Finset.univ.image fun v ↦ f v ^ 2)
  let u : List ℝ := U.sort (· ≤ ·)
  have hu_pair : u.Pairwise (· ≤ ·) := U.pairwise_sort (· ≤ ·)
  have hu_nodup : u.Nodup := U.sort_nodup (· ≤ ·)
  have hu_strict : ∀ (i j : ℕ) (hi : i < u.length) (hj : j < u.length), i < j → u[i] < u[j] := by
    intro i j hi hj hij
    have hle : u[i] ≤ u[j] := (List.pairwise_iff_getElem.mp hu_pair) i j hi hj hij
    have hne : u[i] ≠ u[j] := fun heq ↦
      hij.ne ((hu_nodup.getElem_inj_iff (hi := hi) (hj := hj)).mp heq)
    exact lt_of_le_of_ne hle hne
  have hu_mono : ∀ (i j : ℕ) (hi : i < u.length) (hj : j < u.length), i ≤ j → u[i] ≤ u[j] := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (hu_strict i j hi hj hlt).le
  have h0_mem : (0 : ℝ) ∈ u := (U.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_self (0 : ℝ) _)
  have h1_mem : (1 : ℝ) ∈ u := by
    rw [U.mem_sort (· ≤ ·)]
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v₀, Finset.mem_univ v₀, ?_⟩)
    rw [hv₀_eq, one_pow]
  have hu_len_pos : 0 < u.length := List.length_pos_of_mem h0_mem
  have hu0 : u[0] = 0 := by
    obtain ⟨i₀, hi₀, hi₀_eq⟩ := List.mem_iff_getElem.mp h0_mem
    have hge0 : (0 : ℝ) ≤ u[0] := by
      have hmem0 : u[0] ∈ U := (U.mem_sort (· ≤ ·)).mp (List.getElem_mem hu_len_pos)
      rcases Finset.mem_insert.mp hmem0 with h0 | himg
      · exact h0.ge
      · obtain ⟨v, _, hv_eq⟩ := Finset.mem_image.mp himg
        rw [← hv_eq]; exact sq_nonneg (f v)
    have hle0 : u[0] ≤ u[i₀] := hu_mono 0 i₀ hu_len_pos hi₀ (Nat.zero_le i₀)
    linarith
  have hu_last : u[u.length - 1] = 1 := by
    obtain ⟨i₁, hi₁, hi₁_eq⟩ := List.mem_iff_getElem.mp h1_mem
    have hle1 : u[u.length - 1] ≤ 1 := by
      have hmem1 : u[u.length - 1] ∈ U :=
        (U.mem_sort (· ≤ ·)).mp (List.getElem_mem (Nat.sub_lt hu_len_pos Nat.one_pos))
      rcases Finset.mem_insert.mp hmem1 with h0 | himg
      · linarith
      · obtain ⟨v, _, hv_eq⟩ := Finset.mem_image.mp himg
        rw [← hv_eq]
        exact pow_le_one₀ (hf_bounds v).1 (hf_bounds v).2
    have hge1 : u[i₁] ≤ u[u.length - 1] :=
      hu_mono i₁ (u.length - 1) hi₁ (Nat.sub_lt hu_len_pos Nat.one_pos) (Nat.le_sub_one_of_lt hi₁)
    linarith
  let m : ℕ := u.length - 1
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0
    have hm_lt : m < u.length := Nat.sub_lt hu_len_pos Nat.one_pos
    have hidx : u[0] = u[m] := by congr 1; exact hm_eq.symm
    have h01 : (0 : ℝ) = 1 := by
      rw [← hu0, hidx]
      exact hu_last
    exact zero_ne_one h01
  let Δ : Fin m → ℝ := fun k ↦ u[k.val + 1] - u[k.val]
  let S : Fin m → Finset V := fun k ↦ Finset.univ.filter fun v ↦ u[k.val + 1] ≤ f v ^ 2
  have hΔ_pos : ∀ k : Fin m, 0 < Δ k := fun k ↦ by
    have hk1 : k.val + 1 < u.length := by dsimp [m] at k; omega
    have hk0 : k.val < u.length := by omega
    exact sub_pos.mpr (hu_strict k.val (k.val + 1) hk0 hk1 (Nat.lt_succ_self _))
  have hS_half : ∀ k : Fin m, S k ∈ halfVolumeSubsets G := by
    intro k
    have hk1 : k.val + 1 < u.length := by dsimp [m] at k; omega
    have hv₀_mem : v₀ ∈ S k := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, ?_⟩
      rw [hv₀_eq, one_pow, ← hu_last]
      exact hu_mono (k.val + 1) (u.length - 1) hk1 (Nat.sub_lt hu_len_pos Nat.one_pos)
        (by dsimp [m] at k; omega)
    have hsub : S k ⊆ Finset.univ.filter fun v ↦ f v ≠ 0 := by
      intro v hv
      have hv_sq : u[k.val + 1] ≤ f v ^ 2 := (Finset.mem_filter.mp hv).2
      have hpos : 0 < u[k.val + 1] := by
        rw [← hu0]
        exact hu_strict 0 (k.val + 1) hu_len_pos hk1 (Nat.succ_pos _)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, fun hf0 ↦ ?_⟩
      rw [hf0, sq, zero_mul] at hv_sq
      linarith
    exact (mem_halfVolumeSubsets G).mpr
      ⟨⟨v₀, hv₀_mem⟩, (Nat.mul_le_mul_left 2 (G.vol_mono hsub)).trans hvol_half⟩
  have htelesc : ∀ (r : ℕ) (hr : r ≤ m),
      (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.val < r), Δ k) = u[r] - u[0] := by
    intro r
    induction r with
    | zero =>
      intro _
      have hempty : (Finset.univ.filter fun k : Fin m ↦ k.val < 0) = ∅ := by
        ext k; simp
      rw [hempty, Finset.sum_empty, sub_self]
    | succ r ih =>
      intro hr
      let kr : Fin m := ⟨r, hr⟩
      have hsplit : (Finset.univ.filter fun k : Fin m ↦ k.val < r + 1) =
          insert kr (Finset.univ.filter fun k : Fin m ↦ k.val < r) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, kr]
        omega
      have hnotmem : kr ∉ Finset.univ.filter (fun k : Fin m ↦ k.val < r) := by
        simp [kr]
      rw [hsplit, Finset.sum_insert hnotmem, ih (Nat.le_of_succ_le hr)]
      dsimp only [Δ, kr]
      ring
  have hsingle : ∀ v : V,
      (∑ k : Fin m, Δ k * (if v ∈ S k then (1 : ℝ) else 0)) = f v ^ 2 := by
    intro v
    have hfv_mem : f v ^ 2 ∈ u :=
      (U.mem_sort (· ≤ ·)).mpr
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hfv_mem
    have hjm : j ≤ m := by dsimp [m]; omega
    have hiff : ∀ k : Fin m, v ∈ S k ↔ k.val < j := by
      intro k
      have hk1 : k.val + 1 < u.length := by dsimp [m] at k; omega
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ← hj_eq]
      constructor
      · intro hle
        by_contra hnot
        have hgt : j < k.val + 1 := Nat.not_le.mp hnot
        exact hle.not_gt (hu_strict j (k.val + 1) hj hk1 hgt)
      · intro hlt
        exact hu_mono (k.val + 1) j hk1 hj (Nat.succ_le_of_lt hlt)
    have hfilt : (∑ k : Fin m, Δ k * (if v ∈ S k then (1 : ℝ) else 0)) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.val < j), Δ k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : v ∈ S k
      · have hkj : k.val < j := (hiff k).mp hk
        simp [hk, hkj]
      · have hkj : ¬ k.val < j := fun hlt ↦ hk ((hiff k).mpr hlt)
        simp [hk, hkj]
    rw [hfilt, htelesc j hjm, hj_eq, hu0, sub_zero]
  have hpair_min : ∀ u₁ u₂ : V,
      (∑ k : Fin m, Δ k * ((if u₁ ∈ S k then (1 : ℝ) else 0) *
        (if u₂ ∈ S k then (1 : ℝ) else 0))) = min (f u₁) (f u₂) ^ 2 := by
    intro u₁ u₂
    rcases le_total (f u₁) (f u₂) with hle | hge
    · rw [min_eq_left hle, ← hsingle u₁]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hu₁ : u₁ ∈ S k
      · have hu₂ : u₂ ∈ S k := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ u₂, ?_⟩
          have h1 : u[k.val + 1] ≤ f u₁ ^ 2 := (Finset.mem_filter.mp hu₁).2
          have hsq : f u₁ ^ 2 ≤ f u₂ ^ 2 :=
            pow_le_pow_left₀ (hf_bounds u₁).1 hle 2
          exact h1.trans hsq
        simp [hu₁, hu₂]
      · simp [hu₁]
    · rw [min_eq_right hge, ← hsingle u₂]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hu₂ : u₂ ∈ S k
      · have hu₁ : u₁ ∈ S k := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, ?_⟩
          have h2 : u[k.val + 1] ≤ f u₂ ^ 2 := (Finset.mem_filter.mp hu₂).2
          have hsq : f u₂ ^ 2 ≤ f u₁ ^ 2 :=
            pow_le_pow_left₀ (hf_bounds u₂).1 hge 2
          exact h2.trans hsq
        simp [hu₁, hu₂]
      · simp [hu₂]
  have hpair_max : ∀ u₁ u₂ : V,
      (∑ k : Fin m, Δ k * ((if u₁ ∈ S k then (1 : ℝ) else 0) +
        (if u₂ ∈ S k then (1 : ℝ) else 0) -
        (if u₁ ∈ S k then (1 : ℝ) else 0) * (if u₂ ∈ S k then (1 : ℝ) else 0))) =
        max (f u₁) (f u₂) ^ 2 := by
    intro u₁ u₂
    rcases le_total (f u₁) (f u₂) with hle | hge
    · rw [max_eq_right hle, ← hsingle u₂]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hu₁ : u₁ ∈ S k
      · have hu₂ : u₂ ∈ S k := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ u₂, ?_⟩
          have h1 : u[k.val + 1] ≤ f u₁ ^ 2 := (Finset.mem_filter.mp hu₁).2
          have hsq : f u₁ ^ 2 ≤ f u₂ ^ 2 :=
            pow_le_pow_left₀ (hf_bounds u₁).1 hle 2
          exact h1.trans hsq
        simp [hu₁, hu₂]
      · simp [hu₁]
    · rw [max_eq_left hge, ← hsingle u₁]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hu₂ : u₂ ∈ S k
      · have hu₁ : u₁ ∈ S k := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, ?_⟩
          have h2 : u[k.val + 1] ≤ f u₂ ^ 2 := (Finset.mem_filter.mp hu₂).2
          have hsq : f u₂ ^ 2 ≤ f u₁ ^ 2 :=
            pow_le_pow_left₀ (hf_bounds u₂).1 hge 2
          exact h2.trans hsq
        simp [hu₁, hu₂]
      · simp [hu₂]
  have hA : csMinEnergy G f =
      ∑ k : Fin m, Δ k * ∑ w : V, (G.degreeIn (S k) w : ℝ) ^ 2 / (G.degree w : ℝ) := by
    have hw_min : ∀ w : V,
        (G.degree w : ℝ)⁻¹ *
          (∑ u ∈ G.neighborFinset w, ∑ v ∈ G.neighborFinset w, min (f u) (f v) ^ 2) =
        ∑ k : Fin m, Δ k * ((G.degreeIn (S k) w : ℝ) ^ 2 / (G.degree w : ℝ)) := by
      intro w
      simp_rw [← hpair_min]
      have hcomm1 : (∑ u ∈ G.neighborFinset w, ∑ v ∈ G.neighborFinset w, ∑ k : Fin m,
          Δ k * ((if u ∈ S k then (1 : ℝ) else 0) * (if v ∈ S k then (1 : ℝ) else 0))) =
          ∑ k : Fin m, Δ k * (G.degreeIn (S k) w : ℝ) ^ 2 := by
        trans ∑ u ∈ G.neighborFinset w, ∑ k : Fin m, ∑ v ∈ G.neighborFinset w,
            Δ k * ((if u ∈ S k then (1 : ℝ) else 0) * (if v ∈ S k then (1 : ℝ) else 0))
        · exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul,
            sum_neighborFinset_indicator G (S k) w, sq]
      rw [hcomm1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [csMinEnergy]
    simp_rw [hw_min]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
  have hB : csMaxEnergy G f =
      2 * (∑ k : Fin m, Δ k * (G.vol (S k) : ℝ)) -
        ∑ k : Fin m, Δ k * ∑ w : V, (G.degreeIn (S k) w : ℝ) ^ 2 / (G.degree w : ℝ) := by
    have hw_max : ∀ w : V,
        (G.degree w : ℝ)⁻¹ *
          (∑ u ∈ G.neighborFinset w, ∑ v ∈ G.neighborFinset w, max (f u) (f v) ^ 2) =
        ∑ k : Fin m, Δ k *
          (2 * (G.degreeIn (S k) w : ℝ) - (G.degreeIn (S k) w : ℝ) ^ 2 / (G.degree w : ℝ)) := by
      intro w
      simp_rw [← hpair_max]
      have hcomm1 : (∑ u ∈ G.neighborFinset w, ∑ v ∈ G.neighborFinset w, ∑ k : Fin m,
          Δ k * ((if u ∈ S k then (1 : ℝ) else 0) + (if v ∈ S k then (1 : ℝ) else 0) -
            (if u ∈ S k then (1 : ℝ) else 0) * (if v ∈ S k then (1 : ℝ) else 0))) =
          ∑ k : Fin m, Δ k *
            (2 * (G.degree w : ℝ) * (G.degreeIn (S k) w : ℝ) - (G.degreeIn (S k) w : ℝ) ^ 2) := by
        trans ∑ u ∈ G.neighborFinset w, ∑ k : Fin m, ∑ v ∈ G.neighborFinset w,
            Δ k * ((if u ∈ S k then (1 : ℝ) else 0) + (if v ∈ S k then (1 : ℝ) else 0) -
              (if u ∈ S k then (1 : ℝ) else 0) * (if v ∈ S k then (1 : ℝ) else 0))
        · exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp_rw [← Finset.mul_sum]
          rw [sum_neighborFinset_pair_max_indicator G (S k) w]
      rw [hcomm1, Finset.mul_sum]
      have hdw : (G.degree w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg w).ne'
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      field_simp [hdw]
    rw [csMaxEnergy]
    simp_rw [hw_max]
    rw [Finset.sum_comm]
    have hk_eq : ∀ k : Fin m,
        (∑ w : V, Δ k * (2 * (G.degreeIn (S k) w : ℝ) -
          (G.degreeIn (S k) w : ℝ) ^ 2 / (G.degree w : ℝ))) =
        2 * (Δ k * (G.vol (S k) : ℝ)) -
          Δ k * ∑ w : V, (G.degreeIn (S k) w : ℝ) ^ 2 / (G.degree w : ℝ) := by
      intro k
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Nat.cast_sum, sum_degreeIn_eq_vol G (S k)]
      ring
    simp_rw [hk_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hD : degSqSum G f = ∑ k : Fin m, Δ k * (G.vol (S k) : ℝ) := by
    rw [degSqSum]
    simp_rw [← hsingle, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hterm : ∀ w : V, (G.degree w : ℝ) * (Δ k * (if w ∈ S k then (1 : ℝ) else 0)) =
        Δ k * (if w ∈ S k then (G.degree w : ℝ) else 0) := fun w ↦ by
      by_cases hw : w ∈ S k <;> simp [hw, mul_comm]
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (· ∈ S k) = S k := by ext w; simp
    rw [hfilt, G.vol_def, Nat.cast_sum]
  exact ⟨m, Δ, S, hm_pos, hΔ_pos, hS_half, hA, hB, hD⟩

private lemma sqrt_one_sub_one_sub_sq_mono {x y : ℝ} (hxy : x ≤ y) (hy1 : y ≤ 1) :
    Real.sqrt (1 - (1 - x) ^ 2) ≤ Real.sqrt (1 - (1 - y) ^ 2) := by
  refine Real.sqrt_le_sqrt ?_
  have h1 : 0 ≤ 1 - y := by linarith
  have h2 : 1 - y ≤ 1 - x := by linarith
  have hsq : (1 - y) ^ 2 ≤ (1 - x) ^ 2 := pow_le_pow_left₀ h1 h2 2
  linarith

private lemma twoStepRayleigh_le_and_cs_eq_of_eq
    (hdeg : ∀ v : V, 0 < G.degree v) {f : V → ℝ}
    (hf_bounds : ∀ v : V, 0 ≤ f v ∧ f v ≤ 1) (hv₀ : ∃ v₀ : V, f v₀ = 1)
    (hvol_half : 2 * G.vol (Finset.univ.filter fun v ↦ f v ≠ 0) ≤ G.vol Finset.univ) :
    (∃ S ∈ halfVolumeSubsets G,
      twoStepRayleigh G f ≤ Real.sqrt (1 - (1 - twoStepExpansion G S) ^ 2)) ∧
      (twoStepRayleigh G f = Real.sqrt (1 - (1 - twoStepCheegerConstant G) ^ 2) →
        ∀ w : V, ∀ u ∈ G.neighborFinset w, ∀ v ∈ G.neighborFinset w, f u = f v) := by
  obtain ⟨v₀, hv₀_eq⟩ := hv₀
  have hf0 : f ≠ 0 := fun h0 ↦ one_ne_zero (hv₀_eq.symm.trans (congrFun h0 v₀))
  obtain ⟨hcs_le, hcs_eq⟩ := twoStepRayleigh_le_cauchySchwarz G hdeg hf0
  obtain ⟨m, Δ, S, hm_pos, hΔ_pos, hS_half, hA, hB, hD⟩ :=
    threshold_layer_decomposition G hdeg hf_bounds ⟨v₀, hv₀_eq⟩ hvol_half
  have hfin_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  let X : Fin m → ℝ := fun k ↦ ∑ w : V, (G.degreeIn (S k) w : ℝ) ^ 2 / (G.degree w : ℝ)
  let Y : Fin m → ℝ := fun k ↦ (G.vol (S k) : ℝ)
  have hY_pos : ∀ k ∈ (Finset.univ : Finset (Fin m)), 0 < Y k := fun k _ ↦
    Nat.cast_pos.mpr (G.vol_pos_of_nonempty hdeg ((mem_halfVolumeSubsets G).mp (hS_half k)).1)
  have hX_nonneg : ∀ k : Fin m, 0 ≤ X k := fun k ↦
    Finset.sum_nonneg fun w _ ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hXY_ratio : ∀ k : Fin m, X k / Y k = twoStepExpansion G (S k) := fun k ↦ by
    rw [twoStepExpansion_def, one_div, inv_mul_eq_div]
  have hX_le_Y : ∀ k : Fin m, X k ≤ Y k := fun k ↦ by
    have hle1 : X k / Y k ≤ 1 := by
      rw [hXY_ratio k]; exact twoStepExpansion_le_one G hdeg (S k)
    exact (div_le_one (hY_pos k (Finset.mem_univ k))).mp hle1
  let EX : ℝ := ∑ k : Fin m, Δ k * X k
  let EY : ℝ := ∑ k : Fin m, Δ k * Y k
  have hEY_pos : 0 < EY :=
    Finset.sum_pos (fun k hk ↦ mul_pos (hΔ_pos k) (hY_pos k hk)) hfin_ne
  have hEX_nonneg : 0 ≤ EX :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hΔ_pos k).le (hX_nonneg k)
  have hEX_le_EY : EX ≤ EY :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hX_le_Y k) (hΔ_pos k).le
  have hcs_rewrite :
      (Real.sqrt (csMinEnergy G f) * Real.sqrt (csMaxEnergy G f)) / degSqSum G f =
        Real.sqrt (1 - (1 - EX / EY) ^ 2) := by
    rw [hA, hB, hD]
    change (Real.sqrt EX * Real.sqrt (2 * EY - EX)) / EY = Real.sqrt (1 - (1 - EX / EY) ^ 2)
    have h2EY_nonneg : 0 ≤ 2 * EY - EX := by linarith
    have hlhs_nonneg : 0 ≤ (Real.sqrt EX * Real.sqrt (2 * EY - EX)) / EY :=
      div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hEY_pos.le
    calc (Real.sqrt EX * Real.sqrt (2 * EY - EX)) / EY
        = Real.sqrt (((Real.sqrt EX * Real.sqrt (2 * EY - EX)) / EY) ^ 2) :=
          (Real.sqrt_sq hlhs_nonneg).symm
      _ = Real.sqrt (1 - (1 - EX / EY) ^ 2) := by
          congr 1
          rw [div_pow, mul_pow, Real.sq_sqrt hEX_nonneg, Real.sq_sqrt h2EY_nonneg]
          field_simp [hEY_pos.ne']
          ring
  obtain ⟨k₀, _, hk₀_le⟩ := exists_ratio_ge_weighted_avg Finset.univ hfin_ne Δ X Y
    (fun k _ ↦ hΔ_pos k) hY_pos
  have hratio_le : EX / EY ≤ twoStepExpansion G (S k₀) := by
    rw [← hXY_ratio k₀]; exact hk₀_le
  have hexp_le_one : twoStepExpansion G (S k₀) ≤ 1 := twoStepExpansion_le_one G hdeg (S k₀)
  have hmono_k₀ : Real.sqrt (1 - (1 - EX / EY) ^ 2) ≤
      Real.sqrt (1 - (1 - twoStepExpansion G (S k₀)) ^ 2) :=
    sqrt_one_sub_one_sub_sq_mono hratio_le hexp_le_one
  have hRQ_le_k₀ : twoStepRayleigh G f ≤ Real.sqrt (1 - (1 - twoStepExpansion G (S k₀)) ^ 2) :=
    hcs_le.trans (hcs_rewrite ▸ hmono_k₀)
  refine ⟨⟨S k₀, hS_half k₀, hRQ_le_k₀⟩, ?_⟩
  intro heq
  obtain ⟨hS₀_ne, hS₀_vol⟩ := (mem_halfVolumeSubsets G).mp (hS_half k₀)
  have hexp_le_h : twoStepExpansion G (S k₀) ≤ twoStepCheegerConstant G :=
    twoStepExpansion_le_twoStepCheegerConstant G hS₀_ne hS₀_vol
  have hh_le_one : twoStepCheegerConstant G ≤ 1 := twoStepCheegerConstant_le_one G hdeg
  have hmono_h : Real.sqrt (1 - (1 - twoStepExpansion G (S k₀)) ^ 2) ≤
      Real.sqrt (1 - (1 - twoStepCheegerConstant G) ^ 2) :=
    sqrt_one_sub_one_sub_sq_mono hexp_le_h hh_le_one
  have hcs_attained : twoStepRayleigh G f =
      (Real.sqrt (csMinEnergy G f) * Real.sqrt (csMaxEnergy G f)) / degSqSum G f := by
    rw [hcs_rewrite]
    exact le_antisymm (hcs_rewrite ▸ hcs_le) (heq ▸ hmono_k₀.trans hmono_h)
  exact hcs_eq hcs_attained

/-- Threshold-layer sweep: for any graph without isolated vertices and any `f : V → ℝ` with
`0 ≤ f ≤ 1`, `1 ∈ range f`, and `2 * vol(supp f) ≤ vol(V)`, there exists
`S ∈ halfVolumeSubsets G` such that `RQ(f) ≤ √(1 - (1 - h̃(S))²)`. -/
theorem exists_halfVolume_twoStepExpansion_bound
    (hdeg : ∀ v : V, 0 < G.degree v) {f : V → ℝ}
    (hf_bounds : ∀ v : V, 0 ≤ f v ∧ f v ≤ 1) (hv₀ : ∃ v₀ : V, f v₀ = 1)
    (hvol_half : 2 * G.vol (Finset.univ.filter fun v ↦ f v ≠ 0) ≤ G.vol Finset.univ) :
    ∃ S ∈ halfVolumeSubsets G,
      twoStepRayleigh G f ≤ Real.sqrt (1 - (1 - twoStepExpansion G S) ^ 2) :=
  (twoStepRayleigh_le_and_cs_eq_of_eq G hdeg hf_bounds hv₀ hvol_half).1

/-- Sharp upper bound on `τ(G)²`: on every nonempty graph without isolated vertices,
`τ(G)² ≤ √(1 - (1 - h̃(G))²)`. -/
theorem sq_secondLargestSpectralGap_le_sqrt_one_sub_one_sub_twoStepCheegerConstant_sq
    [DecidableEq V] [Nonempty V] (hdeg : ∀ v : V, 0 < G.degree v) :
    secondLargestSpectralGap G ^ 2 ≤
      Real.sqrt (1 - (1 - twoStepCheegerConstant G) ^ 2) := by
  obtain ⟨f, _, hRQ_f, _, hvol_half, hf_bounds, hv₀⟩ :=
    exists_normalized_sub_halfVolume_fun G hdeg
  obtain ⟨S, hS_mem, hRQ_S⟩ :=
    exists_halfVolume_twoStepExpansion_bound G hdeg hf_bounds hv₀ hvol_half
  obtain ⟨hSne, hSvol⟩ := (mem_halfVolumeSubsets G).mp hS_mem
  have hmono := sqrt_one_sub_one_sub_sq_mono
    (twoStepExpansion_le_twoStepCheegerConstant G hSne hSvol)
    (twoStepCheegerConstant_le_one G hdeg)
  exact hRQ_f.trans (hRQ_S.trans hmono)

/-- Equality characterization in `τ(G)² ≤ √(1 - (1 - h̃(G))²)`: on every nonempty graph without
isolated vertices, equality holds if and only if `G` is bipartite or disconnected. -/
theorem sq_secondLargestSpectralGap_eq_sqrt_one_sub_one_sub_twoStepCheegerConstant_sq_iff
    [DecidableEq V] [Nonempty V] (hdeg : ∀ v : V, 0 < G.degree v) :
    secondLargestSpectralGap G ^ 2 =
      Real.sqrt (1 - (1 - twoStepCheegerConstant G) ^ 2) ↔
      G.IsBipartite ∨ ¬ G.Connected := by
  constructor
  · intro heq
    by_cases hconn : G.Connected
    · left
      obtain ⟨f, _, hRQ_f, _, hvol_half, hf_bounds, ⟨v₁, hv₁_eq⟩⟩ :=
        exists_normalized_sub_halfVolume_fun G hdeg
      obtain ⟨⟨S, hS_mem, hRQ_S⟩, hcs_eq⟩ :=
        twoStepRayleigh_le_and_cs_eq_of_eq G hdeg hf_bounds ⟨v₁, hv₁_eq⟩ hvol_half
      obtain ⟨hSne, hSvol⟩ := (mem_halfVolumeSubsets G).mp hS_mem
      have hmono := sqrt_one_sub_one_sub_sq_mono
        (twoStepExpansion_le_twoStepCheegerConstant G hSne hSvol)
        (twoStepCheegerConstant_le_one G hdeg)
      have hRQ_eq : twoStepRayleigh G f =
          Real.sqrt (1 - (1 - twoStepCheegerConstant G) ^ 2) :=
        le_antisymm (hRQ_S.trans hmono) (heq ▸ hRQ_f)
      have hnbr_eq : ∀ w : V, ∀ u ∈ G.neighborFinset w, ∀ v ∈ G.neighborFinset w, f u = f v :=
        hcs_eq hRQ_eq
      obtain ⟨v₀⟩ := ‹Nonempty V›
      have hdeg₀ : 0 < (G.neighborFinset v₀).card := by
        rw [G.card_neighborFinset_eq_degree]; exact hdeg v₀
      obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hdeg₀
      let a₀ : ℝ := f v₀
      let a₁ : ℝ := f w₀
      have hwalk_parity : ∀ {u v : V} (p : G.Walk u v),
          (Even p.length → f u = f v) ∧
            (Odd p.length → ∀ w ∈ G.neighborFinset u, f w = f v) := by
        intro u v p
        induction p with
        | nil =>
          exact ⟨fun _ ↦ rfl, fun hodd ↦ False.elim (Nat.not_odd_zero hodd)⟩
        | @cons u x v hadj q ih =>
          refine ⟨fun heven ↦ ?_, fun hodd w hw ↦ ?_⟩
          · have hodd_q : Odd q.length := by
              rw [Walk.length_cons] at heven
              obtain ⟨k, hk⟩ := heven
              exact ⟨k - 1, by omega⟩
            exact ih.2 hodd_q u ((G.mem_neighborFinset x u).mpr hadj.symm)
          · have heven_q : Even q.length := by
              rw [Walk.length_cons] at hodd
              obtain ⟨k, hk⟩ := hodd
              exact ⟨k, by omega⟩
            have hwx : f w = f x :=
              hnbr_eq u w hw x ((G.mem_neighborFinset u x).mpr hadj)
            exact hwx.trans (ih.1 heven_q)
      have hrange : ∀ v : V, f v = a₀ ∨ f v = a₁ := fun v ↦ by
        obtain ⟨p⟩ := hconn v₀ v
        obtain ⟨he, ho⟩ := hwalk_parity p
        rcases Nat.even_or_odd p.length with hE | hO
        · exact Or.inl (he hE).symm
        · exact Or.inr (ho hO w₀ hw₀).symm
      have hv₂ : ∃ v₂ : V, f v₂ = 0 := by
        by_contra hall_ne
        push Not at hall_ne
        have hsupp_univ : (Finset.univ.filter fun v ↦ f v ≠ 0) = Finset.univ :=
          Finset.filter_eq_self.mpr fun v _ ↦ hall_ne v
        rw [hsupp_univ] at hvol_half
        have hv_pos : 0 < G.vol Finset.univ :=
          G.vol_pos_of_nonempty hdeg Finset.univ_nonempty
        omega
      obtain ⟨v₂, hv₂_eq⟩ := hv₂
      have ha_ne : a₀ ≠ a₁ := by
        intro ha_eq
        have h1 : (1 : ℝ) = a₀ := by
          rcases hrange v₁ with h | h <;> linarith [hv₁_eq]
        have h0 : (0 : ℝ) = a₀ := by
          rcases hrange v₂ with h | h <;> linarith [hv₂_eq]
        linarith
      refine ⟨SimpleGraph.Coloring.mk (fun v ↦ if f v = a₀ then (0 : Fin 2) else 1) ?_⟩
      intro u v hadj hcol
      obtain ⟨p⟩ := hconn v₀ u
      obtain ⟨he_u, ho_u⟩ := hwalk_parity p
      let q : G.Walk v₀ v := p.append (Walk.cons hadj Walk.nil)
      have hq_len : q.length = p.length + 1 := by simp [q]
      obtain ⟨he_v, ho_v⟩ := hwalk_parity q
      by_cases hu0 : f u = a₀
      · have hv0 : f v = a₀ := by
          by_contra hv0
          simp [hu0, hv0] at hcol
        rcases Nat.even_or_odd p.length with hE | hO
        · have hO_q : Odd q.length := by rw [hq_len]; exact hE.add_one
          exact ha_ne (hv0.symm.trans (ho_v hO_q w₀ hw₀).symm)
        · exact ha_ne (hu0.symm.trans (ho_u hO w₀ hw₀).symm)
      · have hv0 : f v ≠ a₀ := by
          intro hv0
          simp [hu0, hv0] at hcol
        have hu1 : f u = a₁ := (hrange u).resolve_left hu0
        have hv1 : f v = a₁ := (hrange v).resolve_left hv0
        rcases Nat.even_or_odd p.length with hE | hO
        · exact ha_ne ((he_u hE).trans hu1)
        · have hE_q : Even q.length := by rw [hq_len]; exact hO.add_one
          exact ha_ne ((he_v hE_q).trans hv1)
    · exact Or.inr hconn
  · rintro (hbip | hnot)
    · have hh1 : twoStepCheegerConstant G = 1 :=
        (twoStepCheegerConstant_eq_one_iff G hdeg).mpr (Or.inl hbip)
      have htau1 : secondLargestSpectralGap G = 1 :=
        IsBipartite.secondLargestSpectralGap_eq_one hbip hdeg
      rw [hh1, htau1]
      norm_num
    · have hh1 : twoStepCheegerConstant G = 1 :=
        (twoStepCheegerConstant_eq_one_iff G hdeg).mpr (Or.inr hnot)
      have hcard := two_le_card_of_forall_degree_pos G hdeg
      have hμ1 : G.normAdjEigenvalue ⟨1, hcard⟩ = 1 :=
        (G.normAdjEigenvalue_one_eq_one_iff hcard).mpr hnot
      have htau1 : secondLargestSpectralGap G = 1 := by
        refine le_antisymm (secondLargestSpectralGap_le_one G) ?_
        have hge := abs_one_sub_normLapEigenvalue_le_secondLargestSpectralGap G
          (i := ⟨1, hcard⟩) (by simp)
        rwa [normLapEigenvalue_eq_one_sub_normAdjEigenvalue, sub_sub_cancel, hμ1, abs_one] at hge
      rw [hh1, htau1]
      norm_num

/-- Bernoulli-type upper bound on `τ(G)²`: on every nonempty graph without isolated vertices,
`τ(G)² ≤ 1 - (1 - h̃(G))² / 2`. -/
theorem sq_secondLargestSpectralGap_le_one_sub_half_sq
    [DecidableEq V] [Nonempty V] (hdeg : ∀ v : V, 0 < G.degree v) :
    secondLargestSpectralGap G ^ 2 ≤ 1 - (1 - twoStepCheegerConstant G) ^ 2 / 2 := by
  let x : ℝ := (1 - twoStepCheegerConstant G) ^ 2
  have hx_nonneg : 0 ≤ x := sq_nonneg _
  have hh_nonneg : 0 ≤ twoStepCheegerConstant G := twoStepCheegerConstant_nonneg G
  have hh_le_one : twoStepCheegerConstant G ≤ 1 := twoStepCheegerConstant_le_one G hdeg
  have hx_le_one : x ≤ 1 := by
    dsimp only [x]
    exact pow_le_one₀ (by linarith) (by linarith)
  have hbern : Real.sqrt (1 - x) ≤ 1 - x / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    nlinarith
  exact
    (sq_secondLargestSpectralGap_le_sqrt_one_sub_one_sub_twoStepCheegerConstant_sq G hdeg).trans
      hbern

/-- Equality characterization in `τ(G)² ≤ 1 - (1 - h̃(G))² / 2`: on every nonempty graph without
isolated vertices, equality holds if and only if `G` is disconnected or bipartite. -/
theorem sq_secondLargestSpectralGap_eq_one_sub_half_sq_iff
    [DecidableEq V] [Nonempty V] (hdeg : ∀ v : V, 0 < G.degree v) :
    secondLargestSpectralGap G ^ 2 = 1 - (1 - twoStepCheegerConstant G) ^ 2 / 2 ↔
      ¬ G.Connected ∨ G.IsBipartite := by
  constructor
  · intro heq
    let x : ℝ := (1 - twoStepCheegerConstant G) ^ 2
    have hx_nonneg : 0 ≤ x := sq_nonneg _
    have hh_nonneg : 0 ≤ twoStepCheegerConstant G := twoStepCheegerConstant_nonneg G
    have hh_le_one : twoStepCheegerConstant G ≤ 1 := twoStepCheegerConstant_le_one G hdeg
    have hx_le_one : x ≤ 1 := by
      dsimp only [x]
      exact pow_le_one₀ (by linarith) (by linarith)
    have hupper :=
      sq_secondLargestSpectralGap_le_sqrt_one_sub_one_sub_twoStepCheegerConstant_sq G hdeg
    have hbern : Real.sqrt (1 - x) ≤ 1 - x / 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by linarith, ?_⟩
      nlinarith
    have hsqrt_eq : Real.sqrt (1 - x) = 1 - x / 2 := by
      change secondLargestSpectralGap G ^ 2 ≤ Real.sqrt (1 - x) at hupper
      change secondLargestSpectralGap G ^ 2 = 1 - x / 2 at heq
      linarith
    have hsq : (Real.sqrt (1 - x)) ^ 2 = (1 - x / 2) ^ 2 :=
      congrArg (fun t : ℝ ↦ t ^ 2) hsqrt_eq
    rw [Real.sq_sqrt (by linarith)] at hsq
    have hx0 : x = 0 := by nlinarith
    have hh1 : twoStepCheegerConstant G = 1 := by
      have h0 : 1 - twoStepCheegerConstant G = 0 := sq_eq_zero_iff.mp hx0
      linarith
    exact ((twoStepCheegerConstant_eq_one_iff G hdeg).mp hh1).symm
  · intro h
    have heq :=
      (sq_secondLargestSpectralGap_eq_sqrt_one_sub_one_sub_twoStepCheegerConstant_sq_iff
        G hdeg).mpr h.symm
    have hh1 : twoStepCheegerConstant G = 1 :=
      (twoStepCheegerConstant_eq_one_iff G hdeg).mpr h.symm
    rw [heq, hh1]
    norm_num

end ThresholdSweepAndUpperBound

end Papers.arxiv_2606_08061
