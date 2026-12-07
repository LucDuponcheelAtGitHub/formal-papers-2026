module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jaan Kristjan Kaasik, "A note on attaining diameter two properties in Lipschitz-free spaces",
arXiv:2604.05569 (v1), https://arxiv.org/abs/2604.05569v1. Original paper copyright (c) 2026 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Analysis.LipschitzFree.Duality
public import TauCeti.Topology.MetricSpace.Length

import TauCeti.Topology.Path.Variation

/-!
# Path Decomposition and Attaining Strong Diameter-Two in Lipschitz-Free Spaces

This module formalizes the path-decomposition argument showing that the Lipschitz-free Banach
space over any metric length space has the attaining strong diameter-two property
(`NormedSpace.HasASD2P`), and that every finite convex combination of slices of its closed unit
ball contains a square point (`NormedSpace.IsSquarePoint`).

## Main declarations

* `Papers.arxiv_2604_05569.molecule_slice_along_path`: slice lower bound for sub-molecules
  `m_{γ s, γ t}` along a rectifiable path joining `x` and `y` with `s ≤ t` and
  `r ≤ dist (γ s) (γ t)`.
* `Papers.arxiv_2604_05569.hasASD2P_lipschitzFree`: for every metric length space `M` and
  basepoint `p₀ : M`, `LipschitzFree M p₀` satisfies `NormedSpace.HasASD2P`.
* `Papers.arxiv_2604_05569.exists_isSquarePoint_convexCombSlices_lipschitzFree`: for every metric
  length space `M` and basepoint `p₀ : M`, every nonempty positive-weight convex combination of
  unit-dual slices of `LipschitzFree M p₀` contains a square point.

## Source correspondence

* Source paper: `main.tex` (`arXiv:2604.05569v1`).
* Lemma 2.1 (`main.tex:153-209`): `Papers.arxiv_2604_05569.molecule_slice_along_path`.
* Theorem 2.2 (`main.tex:214-349`): `Papers.arxiv_2604_05569.hasASD2P_lipschitzFree`.
* Remark 2.3 (`main.tex:350-357`):
  `Papers.arxiv_2604_05569.exists_isSquarePoint_convexCombSlices_lipschitzFree`.

## Formalization Notes

* Statement discrepancy in Lemma 2.1 (`main.tex:153-209`): the hypothesis
  `d(x, u) < d(x, v)` on `u, v ∈ Im γ` does not guarantee that `u` precedes `v` in parameter
  order along `γ`, so `d(x, u) + d(u, v) + d(v, y) ≤ L(γ)` can fail when `γ` visits `v`
  before `u`. Replacing `d(x, u) < d(x, v)` with parameter order `s ≤ t` for `u = γ s` and
  `v = γ t` (while requiring finite variation `BoundedVariationOn γ Set.univ` for real-valued
  length conversion and dropping the unused length-space assumption on `M`) yields
  `Papers.arxiv_2604_05569.molecule_slice_along_path`.
* Proof discrepancy in Theorem 2.2 (`main.tex:265-274`, `282-287`, and Remark 2.3 at `350-357`):
  the inductive ball-avoidance claim cannot bound the path length `L(γ_i)` by
  `∑ p ∈ F_i, diam (B(p, 2 r_i))`, since a rectifiable path may oscillate inside a ball.
  Replacing that bound with a connectedness estimate bounding `d(u_i, v_i)` by `|F_i| · 4 r_i`
  preserves the contradiction, and selecting `z_i` on `[t_x, 1]` and `w_i` on `[0, t_y]` by the
  intermediate value theorem supplies the parameter order required by repaired Lemma 2.1. In
  Remark 2.3, achieving `3 r_i`-separation scales the parameter choice to
  `r_i = d(u_i, v_i) / (13 n)` and `ε = α / (26 n)` so the covering bound remains below
  `d(u_i, v_i)`.
-/

public section

open Metric Set NormedSpace PaperLib.NormedSpace
open scoped unitInterval ENNReal

namespace Papers.arxiv_2604_05569

section MoleculeSlice

private lemma eVariationOn_path_split {M : Type*} [MetricSpace M] {x y : M} (γ : Path x y)
    (hγ : BoundedVariationOn γ Set.univ) {s t : I} (hst : s ≤ t) :
    dist x (γ s) + dist (γ s) (γ t) + dist (γ t) y ≤ (eVariationOn γ Set.univ).toReal := by
  have h1 : eVariationOn γ (Icc (0 : I) s) + eVariationOn γ (Icc s 1) =
      eVariationOn γ Set.univ := by
    have h := eVariationOn.Icc_add_Icc γ (s := Set.univ) unitInterval.nonneg' unitInterval.le_one'
      (Set.mem_univ s)
    simpa only [Set.univ_inter, ← unitInterval.univ_eq_Icc] using h
  have h2 : eVariationOn γ (Icc s t) + eVariationOn γ (Icc t 1) = eVariationOn γ (Icc s 1) := by
    have h := eVariationOn.Icc_add_Icc γ (s := Set.univ) hst unitInterval.le_one' (Set.mem_univ t)
    simpa only [Set.univ_inter] using h
  have hsum_eq : eVariationOn γ (Icc (0 : I) s) + eVariationOn γ (Icc s t) +
      eVariationOn γ (Icc t 1) = eVariationOn γ Set.univ := by
    rw [add_assoc, h2, h1]
  have hle1 : edist x (γ s) ≤ eVariationOn γ (Icc (0 : I) s) := by
    simpa only [γ.source] using eVariationOn.edist_le γ (s := Icc (0 : I) s) (x := (0 : I))
      (y := s) ⟨le_rfl, unitInterval.nonneg'⟩ ⟨unitInterval.nonneg', le_rfl⟩
  have hle2 : edist (γ s) (γ t) ≤ eVariationOn γ (Icc s t) :=
    eVariationOn.edist_le γ (s := Icc s t) (x := s) (y := t) ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩
  have hle3 : edist (γ t) y ≤ eVariationOn γ (Icc t 1) := by
    simpa only [γ.target] using eVariationOn.edist_le γ (s := Icc t 1) (x := t) (y := (1 : I))
      ⟨le_rfl, unitInterval.le_one'⟩ ⟨unitInterval.le_one', le_rfl⟩
  have hed : edist x (γ s) + edist (γ s) (γ t) + edist (γ t) y ≤ eVariationOn γ Set.univ := by
    rw [← hsum_eq]
    exact add_le_add (add_le_add hle1 hle2) hle3
  have hof : ENNReal.ofReal (dist x (γ s) + dist (γ s) (γ t) + dist (γ t) y) ≤
      eVariationOn γ Set.univ := by
    rw [ENNReal.ofReal_add (add_nonneg dist_nonneg dist_nonneg) dist_nonneg,
      ENNReal.ofReal_add dist_nonneg dist_nonneg, ← edist_dist, ← edist_dist, ← edist_dist]
    exact hed
  exact (ENNReal.ofReal_le_iff_le_toReal hγ).mp hof

/-- Lower bound for evaluating a unit-sphere functional `f : LipZeroMap M p₀ ℝ` on an
intermediate molecule `LipschitzFree.molecule p₀ (γ s) (γ t)` along a rectifiable path
`γ : Path x y` with `s ≤ t` and `r ≤ dist (γ s) (γ t)`. -/
theorem molecule_slice_along_path {M : Type*} [MetricSpace M] (p₀ : M)
    {f : LipZeroMap M p₀ ℝ} (hf : f ∈ Metric.sphere (0 : LipZeroMap M p₀ ℝ) 1)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {x y : M} (hxy : x ≠ y)
    (hslice : 1 - ε < (LipschitzFree.dualEquiv M p₀).symm f (LipschitzFree.molecule p₀ x y))
    (hrd : r < dist x y) (γ : Path x y) (hγ : BoundedVariationOn γ Set.univ)
    {s t : unitInterval} (hst : s ≤ t) (huv : r ≤ dist (γ s) (γ t)) :
    1 - ((eVariationOn γ Set.univ).toReal - (1 - ε) * dist x y) / r <
      (LipschitzFree.dualEquiv M p₀).symm f (LipschitzFree.molecule p₀ (γ s) (γ t)) := by
  let u : M := γ s
  let v : M := γ t
  have hf_norm : ‖f‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hf
  have hxy_pos : 0 < dist x y := hr.trans hrd
  have huv_pos : 0 < dist u v := hr.trans_le huv
  have h1 : (1 - ε) * dist x y < f x - f y := by
    have hmul : (1 - ε) * dist x y <
        (LipschitzFree.dualEquiv M p₀).symm f (LipschitzFree.molecule p₀ x y) * dist x y :=
      mul_lt_mul_of_pos_right hslice hxy_pos
    rw [LipschitzFree.dualEquiv_symm_molecule, mul_right_comm,
      inv_mul_cancel₀ (dist_ne_zero.mpr hxy), one_mul] at hmul
    exact hmul
  have hxu : f x - f u ≤ dist x u := by
    have hle := f.norm_sub_apply_le x u
    rw [Real.norm_eq_abs, hf_norm, one_mul] at hle
    exact (le_abs_self _).trans hle
  have hvy : f v - f y ≤ dist v y := by
    have hle := f.norm_sub_apply_le v y
    rw [Real.norm_eq_abs, hf_norm, one_mul] at hle
    exact (le_abs_self _).trans hle
  have huv_eq : f u - f v =
      dist u v * (LipschitzFree.dualEquiv M p₀).symm f (LipschitzFree.molecule p₀ u v) := by
    rw [LipschitzFree.dualEquiv_symm_molecule, ← mul_assoc,
      mul_inv_cancel₀ huv_pos.ne', one_mul]
  have hsplit : f x - f y = (f x - f u) + (f u - f v) + (f v - f y) := by ring
  have hpath := eVariationOn_path_split γ hγ hst
  have hdist_xy_le : dist x y ≤ (eVariationOn γ Set.univ).toReal := by
    simpa [γ.source, γ.target] using hγ.dist_le (Set.mem_univ (0 : I)) (Set.mem_univ (1 : I))
  have hgap_nonneg : 0 ≤ (eVariationOn γ Set.univ).toReal - (1 - ε) * dist x y := by
    have h1_le : (1 - ε) * dist x y ≤ dist x y := by
      nlinarith [dist_nonneg (x := x) (y := y)]
    linarith
  have hstrict : (1 - ε) * dist x y <
      ((eVariationOn γ Set.univ).toReal - dist u v) +
        dist u v * (LipschitzFree.dualEquiv M p₀).symm f (LipschitzFree.molecule p₀ u v) := by
    linarith
  have hlt_duv : 1 - ((eVariationOn γ Set.univ).toReal - (1 - ε) * dist x y) / dist u v <
      (LipschitzFree.dualEquiv M p₀).symm f (LipschitzFree.molecule p₀ u v) := by
    have hmul :
        dist u v * (1 - ((eVariationOn γ Set.univ).toReal - (1 - ε) * dist x y) / dist u v) <
          dist u v * (LipschitzFree.dualEquiv M p₀).symm f (LipschitzFree.molecule p₀ u v) := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ huv_pos.ne']
      linarith
    exact lt_of_mul_lt_mul_left hmul huv_pos.le
  have hdiv_le : ((eVariationOn γ Set.univ).toReal - (1 - ε) * dist x y) / dist u v ≤
      ((eVariationOn γ Set.univ).toReal - (1 - ε) * dist x y) / r :=
    div_le_div_of_nonneg_left hgap_nonneg hr huv
  linarith

end MoleculeSlice

section ConnectednessAvoidance

private lemma dist_le_card_mul_two_mul_of_range_subset {M : Type*} [PseudoMetricSpace M]
    {u v : M} (γ : Path u v) {S : Finset M} {R : ℝ}
    (hcov : Set.range γ ⊆ ⋃ p ∈ S, Metric.ball p R) :
    dist u v ≤ S.card * (2 * R) := by
  classical
  have hu_mem : u ∈ Set.range γ := ⟨0, γ.source⟩
  have hv_mem : v ∈ Set.range γ := ⟨1, γ.target⟩
  obtain ⟨p₀, hp₀S, hu_ball⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hcov hu_mem
  let B₀ : Finset M := S.filter fun p ↦ u ∈ Metric.ball p R
  have hp₀B₀ : p₀ ∈ B₀ := Finset.mem_filter.mpr ⟨hp₀S, hu_ball⟩
  let step : Finset M → Finset M := fun T ↦
    T ∪ S.filter fun q ↦ ∃ p ∈ T, (Metric.ball p R ∩ Metric.ball q R ∩ Set.range γ).Nonempty
  let T : ℕ → Finset M := fun k ↦ step^[k] B₀
  have hT_sub : ∀ k, T k ⊆ S := by
    intro k
    induction k with
    | zero => exact Finset.filter_subset _ _
    | succ k ih =>
      simp only [T, Function.iterate_succ_apply']
      exact Finset.union_subset ih (Finset.filter_subset _ _)
  have hT_mono : ∀ k, T k ⊆ T (k + 1) := fun k ↦ by
    simp only [T, Function.iterate_succ_apply']
    exact Finset.subset_union_left
  have hp₀T : ∀ k, p₀ ∈ T k := fun k ↦ by
    induction k with
    | zero => exact hp₀B₀
    | succ k ih => exact hT_mono k ih
  have hT_dist : ∀ k, ∀ p ∈ T k, dist u p < (2 * (k : ℝ) + 1) * R := by
    intro k
    induction k with
    | zero =>
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      simpa using Metric.mem_ball.mp hp'
    | succ k ih =>
      intro q hq
      simp only [T, Function.iterate_succ_apply'] at hq
      rcases Finset.mem_union.mp hq with hq_old | hq_new
      · have hR_pos : 0 < R := dist_nonneg.trans_lt (Metric.mem_ball.mp hu_ball)
        have hlt := ih q hq_old
        have hk_le : (2 * (k : ℝ) + 1) * R ≤ (2 * ((k + 1 : ℕ) : ℝ) + 1) * R := by
          push_cast; nlinarith
        exact hlt.trans_le hk_le
      · obtain ⟨_, p, hpT, z, ⟨hzp, hzq⟩, _⟩ := Finset.mem_filter.mp hq_new
        have hup : dist u p < (2 * (k : ℝ) + 1) * R := ih p hpT
        have hpz : dist p z < R := by simpa [dist_comm] using Metric.mem_ball.mp hzp
        have hzq' : dist z q < R := Metric.mem_ball.mp hzq
        have htri : dist u q ≤ dist u p + dist p z + dist z q := dist_triangle4 u p z q
        have hsum : dist u p + dist p z + dist z q < (2 * ((k + 1 : ℕ) : ℝ) + 1) * R := by
          push_cast; linarith
        exact htri.trans_lt hsum
  have hex_fix : ∃ k < S.card, T k = T (k + 1) := by
    by_contra hnot
    push Not at hnot
    have hcard : ∀ k ≤ S.card, k + 1 ≤ (T k).card := by
      intro k hk
      induction k with
      | zero => exact Finset.card_pos.mpr ⟨p₀, hp₀B₀⟩
      | succ k ih =>
        have hk_lt : k < S.card := Nat.lt_of_succ_le hk
        have hne : T k ≠ T (k + 1) := hnot k hk_lt
        have hssub : T k ⊂ T (k + 1) := (hT_mono k).ssubset_of_ne hne
        have hlt := Finset.card_lt_card hssub
        exact Nat.succ_le_of_lt ((ih hk_lt.le).trans_lt hlt)
    have hbad := hcard S.card le_rfl
    have hle := Finset.card_le_card (hT_sub S.card)
    omega
  obtain ⟨k, hk_lt, hfix⟩ := hex_fix
  let U : Set M := ⋃ p ∈ T k, Metric.ball p R
  let V : Set M := ⋃ q ∈ S \ T k, Metric.ball q R
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hV_open : IsOpen V := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hC_sub : Set.range γ ⊆ U ∪ V := by
    intro z hz
    obtain ⟨q, hqS, hzq⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hcov hz
    by_cases hqT : q ∈ T k
    · exact Or.inl (Set.mem_biUnion hqT hzq)
    · exact Or.inr (Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨hqS, hqT⟩) hzq)
  have hCU : (Set.range γ ∩ U).Nonempty :=
    ⟨u, hu_mem, Set.mem_biUnion (hp₀T k) hu_ball⟩
  have hC_disj : ¬ (Set.range γ ∩ (U ∩ V)).Nonempty := by
    rintro ⟨z, hzC, hzU, hzV⟩
    simp only [U, V, Set.mem_iUnion, exists_prop] at hzU hzV
    obtain ⟨p, hpT, hzp⟩ := hzU
    obtain ⟨q, hqSdiff, hzq⟩ := hzV
    obtain ⟨hqS, hqNotT⟩ := Finset.mem_sdiff.mp hqSdiff
    have hq_step : q ∈ T (k + 1) := by
      simp only [T, Function.iterate_succ_apply']
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hqS, p, hpT, z, ⟨hzp, hzq⟩, hzC⟩)
    exact hqNotT (hfix.symm ▸ hq_step)
  have hC_pre : IsPreconnected (Set.range γ) := isPreconnected_range γ.continuous
  have hCV_empty : ¬ (Set.range γ ∩ V).Nonempty := fun hCV ↦
    hC_disj (hC_pre U V hU_open hV_open hC_sub hCU hCV)
  have hvU : v ∈ U := by
    rcases hC_sub hv_mem with hvU | hvV
    · exact hvU
    · exact False.elim (hCV_empty ⟨v, hv_mem, hvV⟩)
  simp only [U, Set.mem_iUnion, exists_prop] at hvU
  obtain ⟨p, hpT, hvp⟩ := hvU
  have hup : dist u p < (2 * (k : ℝ) + 1) * R := hT_dist k p hpT
  have hpv : dist p v < R := by simpa [dist_comm] using Metric.mem_ball.mp hvp
  have hR_pos : 0 < R := dist_nonneg.trans_lt (Metric.mem_ball.mp hu_ball)
  have htri : dist u v ≤ dist u p + dist p v := dist_triangle u p v
  have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hk_lt
  have hbound : (2 * (k : ℝ) + 1) * R + R ≤ (S.card : ℝ) * (2 * R) := by
    have heq : (2 * (k : ℝ) + 1) * R + R = ((k + 1 : ℕ) : ℝ) * (2 * R) := by
      push_cast; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hk_le (by linarith)
  exact (htri.trans_lt (add_lt_add hup hpv)).le.trans hbound

private lemma exists_path_param_avoiding {M : Type*} [PseudoMetricSpace M]
    {u v : M} (γ : Path u v) (S : Finset M) {R : ℝ} (hlt : (S.card : ℝ) * (2 * R) < dist u v) :
    ∃ t : I, ∀ p ∈ S, R ≤ dist (γ t) p := by
  by_contra hnot
  push Not at hnot
  have hcov : Set.range γ ⊆ ⋃ p ∈ S, Metric.ball p R := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨p, hpS, hpdist⟩ := hnot t
    exact Set.mem_biUnion hpS (Metric.mem_ball.mpr hpdist)
  linarith [dist_le_card_mul_two_mul_of_range_subset γ hcov]

end ConnectednessAvoidance

section PathDecomposition

private lemma maxHatFun_raw_abs_sub_le {M : Type*} [PseudoMetricSpace M]
    {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → M) (rad : ι → ℝ) (p q : M) :
    |(Finset.univ.sup' Finset.univ_nonempty fun a ↦ rad a - dist (c a) p) -
      (Finset.univ.sup' Finset.univ_nonempty fun a ↦ rad a - dist (c a) q)| ≤ dist p q := by
  let g : M → ℝ := fun x ↦ Finset.univ.sup' Finset.univ_nonempty fun a ↦ rad a - dist (c a) x
  have hle : ∀ x y : M, g x - g y ≤ dist x y := fun x y ↦ by
    rw [sub_le_iff_le_add']
    refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
    have ha_le : rad a - dist (c a) y ≤ g y :=
      Finset.le_sup' (fun b ↦ rad b - dist (c b) y) (Finset.mem_univ a)
    have htri : dist (c a) y ≤ dist (c a) x + dist x y := dist_triangle (c a) x y
    linarith
  change |g p - g q| ≤ dist p q
  rw [abs_le]
  exact ⟨by linarith [hle q p, dist_comm p q], hle p q⟩

private lemma maxHatFun_isLipschitz {M : Type*} [PseudoMetricSpace M] (p₀ : M)
    {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → M) (rad : ι → ℝ) :
    Metric.IsLipschitz (fun p : M ↦
      (Finset.univ.sup' Finset.univ_nonempty fun a ↦ rad a - dist (c a) p) -
        (Finset.univ.sup' Finset.univ_nonempty fun a ↦ rad a - dist (c a) p₀)) := by
  refine Metric.isLipschitz_iff_exists_real.mpr ⟨1, zero_le_one, fun p q ↦ ?_⟩
  rw [one_mul, Real.dist_eq]
  have hsub :
      ((Finset.univ.sup' Finset.univ_nonempty fun a ↦ rad a - dist (c a) p) -
        (Finset.univ.sup' Finset.univ_nonempty fun a ↦ rad a - dist (c a) p₀)) -
      ((Finset.univ.sup' Finset.univ_nonempty fun a ↦ rad a - dist (c a) q) -
        (Finset.univ.sup' Finset.univ_nonempty fun a ↦ rad a - dist (c a) p₀)) =
      (Finset.univ.sup' Finset.univ_nonempty fun a ↦ rad a - dist (c a) p) -
        (Finset.univ.sup' Finset.univ_nonempty fun a ↦ rad a - dist (c a) q) := by ring
  rw [hsub]
  exact maxHatFun_raw_abs_sub_le c rad p q

private noncomputable def maxHatFun {M : Type*} [PseudoMetricSpace M] (p₀ : M)
    {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → M) (rad : ι → ℝ) : LipZeroMap M p₀ ℝ :=
  LipZeroMap.mkOfIsLipschitz
    (fun p ↦
      (Finset.univ.sup' Finset.univ_nonempty fun a ↦ rad a - dist (c a) p) -
        (Finset.univ.sup' Finset.univ_nonempty fun a ↦ rad a - dist (c a) p₀))
    (maxHatFun_isLipschitz p₀ c rad)
    (sub_self _)

private lemma maxHatFun_apply {M : Type*} [PseudoMetricSpace M] (p₀ : M)
    {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → M) (rad : ι → ℝ) (p : M) :
    maxHatFun p₀ c rad p =
      (Finset.univ.sup' Finset.univ_nonempty fun a ↦ rad a - dist (c a) p) -
        (Finset.univ.sup' Finset.univ_nonempty fun a ↦ rad a - dist (c a) p₀) :=
  rfl

private lemma norm_maxHatFun_le_one {M : Type*} [PseudoMetricSpace M] (p₀ : M)
    {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → M) (rad : ι → ℝ) :
    ‖maxHatFun p₀ c rad‖ ≤ 1 := by
  refine (LipZeroMap.norm_le_iff zero_le_one).mpr fun p q ↦ ?_
  rw [one_mul, Real.norm_eq_abs, maxHatFun_apply, maxHatFun_apply]
  have hsub :
      ((Finset.univ.sup' Finset.univ_nonempty fun a ↦ rad a - dist (c a) p) -
        (Finset.univ.sup' Finset.univ_nonempty fun a ↦ rad a - dist (c a) p₀)) -
      ((Finset.univ.sup' Finset.univ_nonempty fun a ↦ rad a - dist (c a) q) -
        (Finset.univ.sup' Finset.univ_nonempty fun a ↦ rad a - dist (c a) p₀)) =
      (Finset.univ.sup' Finset.univ_nonempty fun a ↦ rad a - dist (c a) p) -
        (Finset.univ.sup' Finset.univ_nonempty fun a ↦ rad a - dist (c a) q) := by ring
  rw [hsub]
  exact maxHatFun_raw_abs_sub_le c rad p q

private lemma molecule_maxHatFun_eq_one {M : Type*} [MetricSpace M] (p₀ : M)
    {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → M) (rad : ι → ℝ) (i₀ : ι) (q : M)
    (hr_pos : 0 < rad i₀) (hd_eq : dist (c i₀) q = rad i₀)
    (hpeak : ∀ a : ι, rad a - dist (c a) (c i₀) ≤ rad i₀)
    (hzero : ∀ a : ι, rad a - dist (c a) q ≤ 0) :
    ((LipschitzFree.molecule p₀ (c i₀) q : LipschitzFree M p₀) :
      StrongDual ℝ (LipZeroMap M p₀ ℝ)) (maxHatFun p₀ c rad) = 1 := by
  let g : M → ℝ := fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun a ↦ rad a - dist (c a) z
  have hg_center : g (c i₀) = rad i₀ := by
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ hpeak a) ?_
    have hmem : rad i₀ - dist (c i₀) (c i₀) ≤ g (c i₀) :=
      Finset.le_sup' (fun a ↦ rad a - dist (c a) (c i₀)) (Finset.mem_univ i₀)
    simpa only [dist_self, sub_zero] using hmem
  have hg_q : g q = 0 := by
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ hzero a) ?_
    have hmem : rad i₀ - dist (c i₀) q ≤ g q :=
      Finset.le_sup' (fun a ↦ rad a - dist (c a) q) (Finset.mem_univ i₀)
    simpa only [hd_eq, sub_self] using hmem
  rw [LipschitzFree.coe_molecule_apply, maxHatFun_apply, maxHatFun_apply]
  change (dist (c i₀) q)⁻¹ * ((g (c i₀) - g p₀) - (g q - g p₀)) = 1
  rw [hg_center, hg_q, hd_eq]
  have hdiff : (rad i₀ - g p₀) - (0 - g p₀) = rad i₀ := by ring
  rw [hdiff, inv_mul_cancel₀ hr_pos.ne']

private lemma exists_molecule_in_slice {M : Type*} [MetricSpace M] (p₀ : M)
    {f : LipZeroMap M p₀ ℝ} (hf : f ∈ Metric.sphere (0 : LipZeroMap M p₀ ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u v : M, u ≠ v ∧
      1 - ε < (LipschitzFree.dualEquiv M p₀).symm f (LipschitzFree.molecule p₀ u v) := by
  by_contra hnot
  push Not at hnot
  let δ : ℝ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hbound : ∀ u v : M, ‖f u - f v‖ ≤ (1 - δ) * dist u v := by
    intro u v
    rw [Real.norm_eq_abs]
    rcases eq_or_ne u v with rfl | huv
    · simp
    · have hpos : 0 < dist u v := dist_pos.mpr huv
      have h1 :
          (LipschitzFree.dualEquiv M p₀).symm f (LipschitzFree.molecule p₀ u v) ≤ 1 - δ :=
        (hnot u v huv).trans (by linarith)
      have h2 :
          (LipschitzFree.dualEquiv M p₀).symm f (LipschitzFree.molecule p₀ v u) ≤ 1 - δ :=
        (hnot v u huv.symm).trans (by linarith)
      rw [LipschitzFree.dualEquiv_symm_molecule] at h1 h2
      rw [dist_comm v u, ← neg_sub (f u) (f v), mul_neg] at h2
      have h1' : f u - f v ≤ (1 - δ) * dist u v := by
        have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
        rwa [mul_comm ((dist u v)⁻¹), mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at hmul
      have h2' : -(f u - f v) ≤ (1 - δ) * dist u v := by
        have hmul := mul_le_mul_of_nonneg_right h2 hpos.le
        rwa [neg_mul, mul_comm ((dist u v)⁻¹), mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at hmul
      exact abs_le.mpr ⟨by linarith, h1'⟩
  have hnorm_le : ‖f‖ ≤ 1 - δ := (LipZeroMap.norm_le_iff (by linarith)).mpr hbound
  have hf_norm : ‖f‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hf
  linarith

private lemma exists_perm_monotone :
    ∀ {n : ℕ} (r : Fin n → ℝ), ∃ perm : Equiv.Perm (Fin n), Monotone (r ∘ perm)
  | 0, _ => ⟨Equiv.refl _, fun i ↦ i.elim0⟩
  | n + 1, r => by
    classical
    obtain ⟨imax, _, himax⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin (n + 1))) r Finset.univ_nonempty
    let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap imax (Fin.last n)
    let r' : Fin n → ℝ := fun i ↦ r (τ i.castSucc)
    obtain ⟨perm', hperm'⟩ := exists_perm_monotone r'
    let perm_lift : Equiv.Perm (Fin (n + 1)) :=
      { toFun := Fin.lastCases (Fin.last n) (fun i ↦ (perm' i).castSucc)
        invFun := Fin.lastCases (Fin.last n) (fun i ↦ (perm'.symm i).castSucc)
        left_inv := fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i
        right_inv := fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i }
    refine ⟨τ * perm_lift, fun a b hab ↦ ?_⟩
    revert hab
    refine Fin.lastCases (fun hab ↦ ?_) (fun a' hab ↦ ?_) a
    · have hb_eq : b = Fin.last n := le_antisymm b.le_last hab
      subst hb_eq
      exact le_rfl
    · revert hab
      refine Fin.lastCases (fun _ ↦ ?_) (fun b' hab ↦ ?_) b
      · simp only [Function.comp_apply, Equiv.Perm.mul_apply, perm_lift, Equiv.coe_fn_mk,
          Fin.lastCases_last, Fin.lastCases_castSucc, τ, Equiv.swap_apply_right]
        exact himax _ (Finset.mem_univ _)
      · have ha'b' : a' ≤ b' := Fin.castSucc_le_castSucc_iff.mp hab
        simpa [Function.comp_apply, Equiv.Perm.mul_apply, perm_lift, r'] using hperm' ha'b'

private lemma exists_separated_params_ind {M : Type*} [MetricSpace M] {n : ℕ} {k : ℕ}
    {u v : Fin n → M} (γ : ∀ i, Path (u i) (v i)) {r : Fin n → ℝ} (hr_pos : ∀ i, 0 < r i)
    (hcard_bound : ∀ i : Fin n, (2 * (n : ℝ)) * (2 * ((k : ℝ) * r i)) < dist (u i) (v i)) :
    ∀ m ≤ n, ∃ (tx ty : Fin n → I),
      ∀ i : Fin n, i.1 < m →
        (k : ℝ) * r i ≤ dist (γ i (tx i)) (v i) ∧
        (k : ℝ) * r i ≤ dist (γ i (ty i)) (u i) ∧
        (k : ℝ) * r i ≤ dist (γ i (tx i)) (γ i (ty i)) ∧
        ∀ j : Fin n, j.1 < i.1 →
          (k : ℝ) * r i ≤ dist (γ i (tx i)) (γ j (tx j)) ∧
          (k : ℝ) * r i ≤ dist (γ i (tx i)) (γ j (ty j)) ∧
          (k : ℝ) * r i ≤ dist (γ i (ty i)) (γ j (tx j)) ∧
          (k : ℝ) * r i ≤ dist (γ i (ty i)) (γ j (ty j)) := by
  classical
  intro m hm
  induction m with
  | zero => exact ⟨fun _ ↦ 0, fun _ ↦ 1, fun i hi ↦ False.elim (Nat.not_lt_zero _ hi)⟩
  | succ m ih =>
    obtain ⟨tx, ty, hprev⟩ := ih (Nat.le_of_succ_le hm)
    let i₀ : Fin n := ⟨m, hm⟩
    let mkIdx : {j // j ∈ Finset.range m} → Fin n :=
      fun j ↦ ⟨j.1, (Finset.mem_range.mp j.2).trans (Nat.lt_of_succ_le hm)⟩
    let prevPts : Finset M :=
      ((Finset.range m).attach.image fun j ↦ γ (mkIdx j) (tx (mkIdx j))) ∪
      ((Finset.range m).attach.image fun j ↦ γ (mkIdx j) (ty (mkIdx j)))
    have hprevPts_card : prevPts.card ≤ 2 * m := by
      calc prevPts.card
          ≤ ((Finset.range m).attach.image fun j ↦ γ (mkIdx j) (tx (mkIdx j))).card +
              ((Finset.range m).attach.image fun j ↦ γ (mkIdx j) (ty (mkIdx j))).card :=
            Finset.card_union_le _ _
        _ ≤ (Finset.range m).attach.card + (Finset.range m).attach.card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * m := by simp [two_mul]
    have hkr_nonneg : 0 ≤ 2 * ((k : ℝ) * r i₀) := by
      have hr₀ := hr_pos i₀
      positivity
    let F : Finset M := insert (v i₀) prevPts
    have hF_card : (F.card : ℝ) ≤ 2 * (n : ℝ) := by
      have h1 : F.card ≤ prevPts.card + 1 := Finset.card_insert_le (v i₀) prevPts
      exact_mod_cast (by omega : F.card ≤ 2 * n)
    have hF_lt : (F.card : ℝ) * (2 * ((k : ℝ) * r i₀)) < dist (u i₀) (v i₀) :=
      (mul_le_mul_of_nonneg_right hF_card hkr_nonneg).trans_lt (hcard_bound i₀)
    obtain ⟨tx₀, htx₀⟩ := exists_path_param_avoiding (γ i₀) F hF_lt
    let G : Finset M := insert (γ i₀ tx₀) (insert (u i₀) prevPts)
    have hG_card : (G.card : ℝ) ≤ 2 * (n : ℝ) := by
      have h1 : G.card ≤ (insert (u i₀) prevPts).card + 1 :=
        Finset.card_insert_le (γ i₀ tx₀) (insert (u i₀) prevPts)
      have h2 : (insert (u i₀) prevPts).card ≤ prevPts.card + 1 :=
        Finset.card_insert_le (u i₀) prevPts
      exact_mod_cast (by omega : G.card ≤ 2 * n)
    have hG_lt : (G.card : ℝ) * (2 * ((k : ℝ) * r i₀)) < dist (u i₀) (v i₀) :=
      (mul_le_mul_of_nonneg_right hG_card hkr_nonneg).trans_lt (hcard_bound i₀)
    obtain ⟨ty₀, hty₀⟩ := exists_path_param_avoiding (γ i₀) G hG_lt
    refine ⟨Function.update tx i₀ tx₀, Function.update ty i₀ ty₀, fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | hi_eq
    · have hne : i ≠ i₀ := fun h ↦ by subst h; exact Nat.lt_irrefl m hi_lt
      obtain ⟨h1, h2, h3, h4⟩ := hprev i hi_lt
      refine ⟨by simpa [hne] using h1, by simpa [hne] using h2,
        by simpa [hne] using h3, fun j hj ↦ ?_⟩
      have hj_ne : j ≠ i₀ := fun h ↦ by subst h; exact Nat.lt_irrefl m (hj.trans hi_lt)
      simpa [hne, hj_ne] using h4 j hj
    · have hi_eq' : i = i₀ := Fin.ext hi_eq
      subst hi_eq'
      simp only [Function.update_self]
      refine ⟨htx₀ (v i₀) (Finset.mem_insert_self _ _),
        hty₀ (u i₀) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
        by rw [dist_comm]; exact hty₀ (γ i₀ tx₀) (Finset.mem_insert_self _ _),
        fun j hj ↦ ?_⟩
      have hj_ne : j ≠ i₀ := fun h ↦ by subst h; exact Nat.lt_irrefl _ hj
      simp only [Function.update_of_ne hj_ne]
      have hj_eq : mkIdx ⟨j.1, Finset.mem_range.mpr hj⟩ = j := rfl
      have hjx : γ j (tx j) ∈ prevPts :=
        Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨⟨j.1, Finset.mem_range.mpr hj⟩, Finset.mem_attach _ _, by rw [hj_eq]⟩)
      have hjy : γ j (ty j) ∈ prevPts :=
        Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨⟨j.1, Finset.mem_range.mpr hj⟩, Finset.mem_attach _ _, by rw [hj_eq]⟩)
      exact ⟨htx₀ _ (Finset.mem_insert_of_mem hjx),
        htx₀ _ (Finset.mem_insert_of_mem hjy),
        hty₀ _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hjx)),
        hty₀ _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hjy))⟩

private lemma exists_ivt_subpoints {M : Type*} [MetricSpace M] {n : ℕ} {k : ℕ} (hk : 2 ≤ k)
    {u v : Fin n → M} (γ : ∀ i, Path (u i) (v i)) {tx ty : Fin n → I} {r : Fin n → ℝ}
    (hr_pos : ∀ i, 0 < r i)
    (hsep_v : ∀ i, (k : ℝ) * r i ≤ dist (γ i (tx i)) (v i))
    (hsep_u : ∀ i, (k : ℝ) * r i ≤ dist (γ i (ty i)) (u i)) :
    (∀ i : Fin n, ∃ tz : I, tx i ≤ tz ∧ dist (γ i (tx i)) (γ i tz) = r i) ∧
      (∀ i : Fin n, ∃ tw : I, tw ≤ ty i ∧ dist (γ i tw) (γ i (ty i)) = r i) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · let φ : ℝ → ℝ := fun t ↦ dist (γ i (tx i)) ((γ i).extend t)
    have hφ_cont : ContinuousOn φ (Icc (tx i : ℝ) 1) :=
      (Continuous.dist continuous_const (γ i).continuous_extend).continuousOn
    have hφ_a : φ (tx i : ℝ) = 0 := by simp [φ, (γ i).extend_extends' (tx i)]
    have hφ_b : φ 1 = dist (γ i (tx i)) (v i) := by simp [φ, (γ i).extend_one]
    have hmem : r i ∈ Icc (φ (tx i : ℝ)) (φ 1) := by
      rw [hφ_a, hφ_b]
      exact ⟨(hr_pos i).le, by nlinarith [hr_pos i, hsep_v i]⟩
    obtain ⟨t_real, ht_icc, ht_eq⟩ := intermediate_value_Icc (tx i).2.2 hφ_cont hmem
    let tz : I := ⟨t_real, (tx i).2.1.trans ht_icc.1, ht_icc.2⟩
    have htz_ext : (γ i).extend t_real = γ i tz := (γ i).extend_extends' tz
    exact ⟨tz, ht_icc.1, by simpa [φ, htz_ext] using ht_eq⟩
  · let ψ : ℝ → ℝ := fun t ↦ dist ((γ i).extend t) (γ i (ty i))
    have hψ_cont : ContinuousOn ψ (Icc (0 : ℝ) (ty i : ℝ)) :=
      (Continuous.dist (γ i).continuous_extend continuous_const).continuousOn
    have hψ_a : ψ 0 = dist (γ i (ty i)) (u i) := by simp [ψ, dist_comm, (γ i).extend_zero]
    have hψ_b : ψ (ty i : ℝ) = 0 := by simp [ψ, (γ i).extend_extends' (ty i)]
    have hmem : r i ∈ Icc (ψ (ty i : ℝ)) (ψ 0) := by
      rw [hψ_a, hψ_b]
      exact ⟨(hr_pos i).le, by nlinarith [hr_pos i, hsep_u i]⟩
    obtain ⟨t_real, ht_icc, ht_eq⟩ := intermediate_value_Icc' (ty i).2.1 hψ_cont hmem
    let tw : I := ⟨t_real, ht_icc.1, ht_icc.2.trans (ty i).2.2⟩
    have htw_ext : (γ i).extend t_real = γ i tw := (γ i).extend_extends' tw
    exact ⟨tw, ht_icc.2, by simpa [ψ, htw_ext] using ht_eq⟩

private lemma eval_sum_smul_lipschitzFree {M : Type*} [PseudoMetricSpace M] {p₀ : M}
    {n : ℕ} (w : Fin n → ℝ) (m : Fin n → LipschitzFree M p₀) (φ : LipZeroMap M p₀ ℝ) :
    (((∑ i, w i • m i : LipschitzFree M p₀) : StrongDual ℝ (LipZeroMap M p₀ ℝ)) φ) =
      ∑ i, w i * (m i : StrongDual ℝ (LipZeroMap M p₀ ℝ)) φ := by
  rw [← LipschitzFree.dualEquiv_symm_eq_eval φ (∑ i, w i • m i), map_sum]
  simp only [map_smul, smul_eq_mul, LipschitzFree.dualEquiv_symm_eq_eval]

private lemma norm_sub_molecules_eq_two {M : Type*} [MetricSpace M] (p₀ : M)
    {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ} (hw₁ : ∑ i, w i = 1)
    {x y z w' : Fin n → M} {r : Fin n → ℝ} (hr_pos : ∀ i, 0 < r i)
    (hxz : ∀ i, dist (x i) (z i) = r i) (hwy : ∀ i, dist (w' i) (y i) = r i)
    (hxx : ∀ i j, i ≠ j → 2 * max (r i) (r j) ≤ dist (x i) (x j))
    (hyy : ∀ i j, i ≠ j → 2 * max (r i) (r j) ≤ dist (y i) (y j))
    (hxy : ∀ i j, 2 * max (r i) (r j) ≤ dist (x i) (y j))
    {μ ν : LipschitzFree M p₀} (hμ_le : ‖μ‖ ≤ 1) (hν_le : ‖ν‖ ≤ 1)
    (hμ_eq : μ = ∑ i, w i • LipschitzFree.molecule p₀ (x i) (z i))
    (hν_eq : ν = ∑ i, w i • LipschitzFree.molecule p₀ (w' i) (y i)) :
    ‖μ - ν‖ = 2 := by
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let c : Fin n ⊕ Fin n → M := Sum.elim x y
  let rad : Fin n ⊕ Fin n → ℝ := Sum.elim r r
  let φ : LipZeroMap M p₀ ℝ := maxHatFun p₀ c rad
  have hm₁ : ∀ j : Fin n,
      ((LipschitzFree.molecule p₀ (x j) (z j) : LipschitzFree M p₀) :
        StrongDual ℝ (LipZeroMap M p₀ ℝ)) φ = 1 := by
    intro j
    refine molecule_maxHatFun_eq_one p₀ c rad (Sum.inl j) (z j) (hr_pos j) (hxz j) ?_ ?_
    · rintro (a | a)
      · by_cases hja : a = j
        · subst hja; simp [c, rad]
        · have hle := hxx a j hja
          have : r a - dist (x a) (x j) ≤ 0 := by
            linarith [le_max_left (r a) (r j), hr_pos a, hr_pos j]
          simpa [c, rad] using this.trans (hr_pos j).le
      · have hle := hxy j a
        have : r a - dist (y a) (x j) ≤ 0 := by
          rw [dist_comm (y a) (x j)]
          linarith [le_max_right (r j) (r a), hr_pos a, hr_pos j]
        simpa [c, rad] using this.trans (hr_pos j).le
    · rintro (a | a)
      · by_cases hja : a = j
        · subst hja; simp [c, rad, hxz a]
        · have htri := dist_triangle (x a) (z j) (x j)
          have hle := hxx a j hja
          rw [dist_comm (z j) (x j), hxz j] at htri
          have : r a ≤ dist (x a) (z j) := by
            linarith [le_max_left (r a) (r j), le_max_right (r a) (r j)]
          simpa [c, rad] using sub_nonpos.mpr this
      · have htri := dist_triangle (y a) (z j) (x j)
        have hle := hxy j a
        rw [dist_comm (y a) (x j), dist_comm (z j) (x j), hxz j] at htri
        have : r a ≤ dist (y a) (z j) := by
          linarith [le_max_left (r j) (r a), le_max_right (r j) (r a)]
        simpa [c, rad] using sub_nonpos.mpr this
  have hm₂ : ∀ j : Fin n,
      ((LipschitzFree.molecule p₀ (w' j) (y j) : LipschitzFree M p₀) :
        StrongDual ℝ (LipZeroMap M p₀ ℝ)) φ = -1 := by
    intro j
    rw [LipschitzFree.molecule_symm, Submodule.coe_neg, neg_apply]
    have hpos :
        ((LipschitzFree.molecule p₀ (y j) (w' j) : LipschitzFree M p₀) :
          StrongDual ℝ (LipZeroMap M p₀ ℝ)) φ = 1 := by
      refine molecule_maxHatFun_eq_one p₀ c rad (Sum.inr j) (w' j) (hr_pos j)
        (by rw [dist_comm]; exact hwy j) ?_ ?_
      · rintro (a | a)
        · have hle := hxy a j
          have : r a - dist (x a) (y j) ≤ 0 := by
            linarith [le_max_left (r a) (r j), hr_pos a, hr_pos j]
          simpa [c, rad] using this.trans (hr_pos j).le
        · by_cases hja : a = j
          · subst hja; simp [c, rad]
          · have hle := hyy a j hja
            have : r a - dist (y a) (y j) ≤ 0 := by
              linarith [le_max_left (r a) (r j), hr_pos a, hr_pos j]
            simpa [c, rad] using this.trans (hr_pos j).le
      · rintro (a | a)
        · have htri := dist_triangle (x a) (w' j) (y j)
          have hle := hxy a j
          rw [hwy j] at htri
          have : r a ≤ dist (x a) (w' j) := by
            linarith [le_max_left (r a) (r j), le_max_right (r a) (r j)]
          simpa [c, rad] using sub_nonpos.mpr this
        · by_cases hja : a = j
          · subst hja; simp [c, rad, dist_comm (y a) (w' a), hwy a]
          · have htri := dist_triangle (y a) (w' j) (y j)
            have hle := hyy a j hja
            rw [hwy j] at htri
            have : r a ≤ dist (y a) (w' j) := by
              linarith [le_max_left (r a) (r j), le_max_right (r a) (r j)]
            simpa [c, rad] using sub_nonpos.mpr this
    linarith
  have heval : ((μ - ν : LipschitzFree M p₀) : StrongDual ℝ (LipZeroMap M p₀ ℝ)) φ = 2 := by
    rw [hμ_eq, hν_eq]
    change
      (((∑ i, w i • LipschitzFree.molecule p₀ (x i) (z i) : LipschitzFree M p₀) :
          StrongDual ℝ (LipZeroMap M p₀ ℝ)) -
        ((∑ i, w i • LipschitzFree.molecule p₀ (w' i) (y i) : LipschitzFree M p₀) :
          StrongDual ℝ (LipZeroMap M p₀ ℝ))) φ = 2
    rw [sub_apply, eval_sum_smul_lipschitzFree, eval_sum_smul_lipschitzFree]
    simp only [hm₁, hm₂, mul_one, mul_neg]
    rw [Finset.sum_neg_distrib, sub_neg_eq_add, hw₁]
    norm_num
  have hge : 2 ≤ ‖μ - ν‖ := by
    calc
      (2 : ℝ) = |((μ - ν : LipschitzFree M p₀) : StrongDual ℝ (LipZeroMap M p₀ ℝ)) φ| := by
          rw [heval, abs_of_pos (by norm_num)]
      _ ≤ ‖((μ - ν : LipschitzFree M p₀) : StrongDual ℝ (LipZeroMap M p₀ ℝ))‖ * ‖φ‖ :=
          ((μ - ν : LipschitzFree M p₀) : StrongDual ℝ (LipZeroMap M p₀ ℝ)).le_opNorm φ
      _ ≤ ‖μ - ν‖ * 1 := mul_le_mul_of_nonneg_left (norm_maxHatFun_le_one p₀ c rad) (norm_nonneg _)
      _ = ‖μ - ν‖ := mul_one _
  have hle : ‖μ - ν‖ ≤ 2 := (norm_sub_le μ ν).trans (by linarith)
  exact le_antisymm hle hge

private lemma norm_add_molecules_eq_two {M : Type*} [MetricSpace M] (p₀ : M)
    {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ} (hw₁ : ∑ i, w i = 1)
    {x y z w' : Fin n → M} {r : Fin n → ℝ} (hr_pos : ∀ i, 0 < r i)
    (hxz : ∀ i, dist (x i) (z i) = r i) (hwy : ∀ i, dist (w' i) (y i) = r i)
    (hxx : ∀ i j, i ≠ j → 3 * max (r i) (r j) ≤ dist (x i) (x j))
    (hyy : ∀ i j, i ≠ j → 3 * max (r i) (r j) ≤ dist (y i) (y j))
    (hxy : ∀ i j, 3 * max (r i) (r j) ≤ dist (x i) (y j))
    {μ ν : LipschitzFree M p₀} (hμ_le : ‖μ‖ ≤ 1) (hν_le : ‖ν‖ ≤ 1)
    (hμ_eq : μ = ∑ i, w i • LipschitzFree.molecule p₀ (x i) (z i))
    (hν_eq : ν = ∑ i, w i • LipschitzFree.molecule p₀ (w' i) (y i)) :
    ‖μ + ν‖ = 2 := by
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let c : Fin n ⊕ Fin n → M := Sum.elim x w'
  let rad : Fin n ⊕ Fin n → ℝ := Sum.elim r r
  let ψ : LipZeroMap M p₀ ℝ := maxHatFun p₀ c rad
  have hm₁ : ∀ j : Fin n,
      ((LipschitzFree.molecule p₀ (x j) (z j) : LipschitzFree M p₀) :
        StrongDual ℝ (LipZeroMap M p₀ ℝ)) ψ = 1 := by
    intro j
    refine molecule_maxHatFun_eq_one p₀ c rad (Sum.inl j) (z j) (hr_pos j) (hxz j) ?_ ?_
    · rintro (a | a)
      · by_cases hja : a = j
        · subst hja; simp [c, rad]
        · have hle := hxx a j hja
          have : r a - dist (x a) (x j) ≤ 0 := by
            linarith [le_max_left (r a) (r j), hr_pos a, hr_pos j]
          simpa [c, rad] using this.trans (hr_pos j).le
      · have htri := dist_triangle (y a) (w' a) (x j)
        have hle := hxy j a
        rw [dist_comm (y a) (x j), dist_comm (y a) (w' a), hwy a] at htri
        have : r a - dist (w' a) (x j) ≤ 0 := by
          linarith [le_max_left (r j) (r a), le_max_right (r j) (r a), hr_pos a, hr_pos j]
        simpa [c, rad] using this.trans (hr_pos j).le
    · rintro (a | a)
      · by_cases hja : a = j
        · subst hja; simp [c, rad, hxz a]
        · have htri := dist_triangle (x a) (z j) (x j)
          have hle := hxx a j hja
          rw [dist_comm (z j) (x j), hxz j] at htri
          have : r a ≤ dist (x a) (z j) := by
            linarith [le_max_left (r a) (r j), le_max_right (r a) (r j), hr_pos a, hr_pos j]
          simpa [c, rad] using sub_nonpos.mpr this
      · have htri := dist_triangle4 (y a) (w' a) (z j) (x j)
        have hle := hxy j a
        rw [dist_comm (y a) (x j), dist_comm (y a) (w' a), hwy a,
          dist_comm (z j) (x j), hxz j] at htri
        have : r a ≤ dist (w' a) (z j) := by
          linarith [le_max_left (r j) (r a), le_max_right (r j) (r a)]
        simpa [c, rad] using sub_nonpos.mpr this
  have hm₂ : ∀ j : Fin n,
      ((LipschitzFree.molecule p₀ (w' j) (y j) : LipschitzFree M p₀) :
        StrongDual ℝ (LipZeroMap M p₀ ℝ)) ψ = 1 := by
    intro j
    refine molecule_maxHatFun_eq_one p₀ c rad (Sum.inr j) (y j) (hr_pos j) (hwy j) ?_ ?_
    · rintro (a | a)
      · have htri := dist_triangle (x a) (w' j) (y j)
        have hle := hxy a j
        rw [hwy j] at htri
        have : r a - dist (x a) (w' j) ≤ 0 := by
          linarith [le_max_left (r a) (r j), le_max_right (r a) (r j), hr_pos a, hr_pos j]
        simpa [c, rad] using this.trans (hr_pos j).le
      · by_cases hja : a = j
        · subst hja; simp [c, rad]
        · have htri := dist_triangle4 (y a) (w' a) (w' j) (y j)
          have hle := hyy a j hja
          rw [dist_comm (y a) (w' a), hwy a, hwy j] at htri
          have : r a - dist (w' a) (w' j) ≤ 0 := by
            linarith [le_max_left (r a) (r j), le_max_right (r a) (r j)]
          simpa [c, rad] using this.trans (hr_pos j).le
    · rintro (a | a)
      · have hle := hxy a j
        have : r a ≤ dist (x a) (y j) := by
          linarith [le_max_left (r a) (r j), hr_pos a, hr_pos j]
        simpa [c, rad] using sub_nonpos.mpr this
      · by_cases hja : a = j
        · subst hja; simp [c, rad, hwy a]
        · have htri := dist_triangle (y a) (w' a) (y j)
          have hle := hyy a j hja
          rw [dist_comm (y a) (w' a), hwy a] at htri
          have : r a ≤ dist (w' a) (y j) := by
            linarith [le_max_left (r a) (r j), le_max_right (r a) (r j), hr_pos a, hr_pos j]
          simpa [c, rad] using sub_nonpos.mpr this
  have heval : ((μ + ν : LipschitzFree M p₀) : StrongDual ℝ (LipZeroMap M p₀ ℝ)) ψ = 2 := by
    rw [hμ_eq, hν_eq]
    change
      (((∑ i, w i • LipschitzFree.molecule p₀ (x i) (z i) : LipschitzFree M p₀) :
          StrongDual ℝ (LipZeroMap M p₀ ℝ)) +
        ((∑ i, w i • LipschitzFree.molecule p₀ (w' i) (y i) : LipschitzFree M p₀) :
          StrongDual ℝ (LipZeroMap M p₀ ℝ))) ψ = 2
    rw [add_apply, eval_sum_smul_lipschitzFree, eval_sum_smul_lipschitzFree]
    simp only [hm₁, hm₂, mul_one, hw₁]
    norm_num
  have hge : 2 ≤ ‖μ + ν‖ := by
    calc
      (2 : ℝ) = |((μ + ν : LipschitzFree M p₀) : StrongDual ℝ (LipZeroMap M p₀ ℝ)) ψ| := by
          rw [heval, abs_of_pos (by norm_num)]
      _ ≤ ‖((μ + ν : LipschitzFree M p₀) : StrongDual ℝ (LipZeroMap M p₀ ℝ))‖ * ‖ψ‖ :=
          ((μ + ν : LipschitzFree M p₀) : StrongDual ℝ (LipZeroMap M p₀ ℝ)).le_opNorm ψ
      _ ≤ ‖μ + ν‖ * 1 := mul_le_mul_of_nonneg_left (norm_maxHatFun_le_one p₀ c rad) (norm_nonneg _)
      _ = ‖μ + ν‖ := mul_one _
  have hle : ‖μ + ν‖ ≤ 2 := (norm_add_le μ ν).trans (by linarith)
  exact le_antisymm hle hge

private lemma exists_separated_points_on_paths {M : Type*} [MetricSpace M] [TauCeti.IsLengthSpace M]
    (p₀ : M) {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : 2 ≤ k)
    {w : Fin n → ℝ} (hw₀ : ∀ i, 0 < w i) (hw₁ : ∑ i, w i = 1)
    {f : Fin n → StrongDual ℝ (LipschitzFree M p₀)}
    (hf : ∀ i, f i ∈ Metric.sphere (0 : StrongDual ℝ (LipschitzFree M p₀)) 1)
    {α : ℝ} (hα : 0 < α) :
    ∃ μ ∈ convexCombSlices n w f (fun _ ↦ α),
      ∃ ν ∈ convexCombSlices n w f (fun _ ↦ α),
        ‖μ - ν‖ = 2 ∧ (3 ≤ k → ‖μ + ν‖ = 2) := by
  let g : Fin n → LipZeroMap M p₀ ℝ := fun i ↦ LipschitzFree.dualEquiv M p₀ (f i)
  have hg_sphere : ∀ i, g i ∈ Metric.sphere (0 : LipZeroMap M p₀ ℝ) 1 := fun i ↦ by
    simpa [g, Metric.mem_sphere, dist_zero_right] using hf i
  have hf_eq_g : ∀ i, (LipschitzFree.dualEquiv M p₀).symm (g i) = f i := fun i ↦
    (LipschitzFree.dualEquiv M p₀).symm_apply_apply (f i)
  let C : ℝ := (4 * (k : ℝ) + 1) * (n : ℝ)
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hC_pos : 0 < C := by positivity
  have hC_ge_nine : (9 : ℝ) ≤ C := by dsimp [C]; nlinarith
  let ε : ℝ := α / (2 * C)
  have hε_pos : 0 < ε := div_pos hα (by positivity)
  have hmol_ex : ∀ i : Fin n,
      ∃ u v : M, u ≠ v ∧ 1 - ε < f i (LipschitzFree.molecule p₀ u v) := fun i ↦ by
    obtain ⟨u, v, huv, hval⟩ := exists_molecule_in_slice p₀ (hg_sphere i) hε_pos
    exact ⟨u, v, huv, by rwa [hf_eq_g i] at hval⟩
  choose u₀ v₀ huv₀_ne huv₀_slice using hmol_ex
  let r₀ : Fin n → ℝ := fun i ↦ dist (u₀ i) (v₀ i) / C
  obtain ⟨perm, hperm_mono⟩ := exists_perm_monotone r₀
  let u : Fin n → M := fun i ↦ u₀ (perm i)
  let v : Fin n → M := fun i ↦ v₀ (perm i)
  let r : Fin n → ℝ := fun i ↦ r₀ (perm i)
  have hr_mono : Monotone r := hperm_mono
  have huv_ne : ∀ i, u i ≠ v i := fun i ↦ huv₀_ne (perm i)
  have huv_slice : ∀ i, 1 - ε < f (perm i) (LipschitzFree.molecule p₀ (u i) (v i)) :=
    fun i ↦ huv₀_slice (perm i)
  have hr_def : ∀ i, r i = dist (u i) (v i) / C := fun _ ↦ rfl
  have hr_pos : ∀ i, 0 < r i := fun i ↦ div_pos (dist_pos.mpr (huv_ne i)) hC_pos
  have hr_lt_dist : ∀ i, r i < dist (u i) (v i) := fun i ↦ by
    rw [hr_def]
    exact div_lt_self (dist_pos.mpr (huv_ne i)) (by linarith)
  have hpath_ex : ∀ i : Fin n, ∃ γ : Path (u i) (v i),
      BoundedVariationOn γ Set.univ ∧
        ((eVariationOn γ Set.univ).toReal - (1 - ε) * dist (u i) (v i)) / r i < α := by
    intro i
    have hlt_len : dist (u i) (v i) < (1 + ε) * dist (u i) (v i) := by
      nlinarith [dist_pos.mpr (huv_ne i)]
    obtain ⟨γ₀, hγ₀, hlen₀⟩ := TauCeti.IsLengthSpace.exists_eVariationOn_lt_ofReal hlt_len
    let γ : Path (u i) (v i) :=
      { toFun := (Icc (0 : ℝ) 1).domRestrict γ₀
        continuous_toFun := hγ₀.continuousOn.domRestrict
        source' := hγ₀.source
        target' := hγ₀.target }
    have hvar_eq : eVariationOn γ Set.univ = eVariationOn γ₀ (Icc (0 : ℝ) 1) := by
      rw [← γ.eVariationOn_extend]
      exact eVariationOn.eq_of_eqOn fun t ht ↦ γ.extend_apply ht
    have hvar_lt : eVariationOn γ Set.univ < ENNReal.ofReal ((1 + ε) * dist (u i) (v i)) := by
      rwa [hvar_eq]
    have hbv : BoundedVariationOn γ Set.univ :=
      ne_top_of_lt (lt_trans hvar_lt ENNReal.ofReal_lt_top)
    have htoReal : (eVariationOn γ Set.univ).toReal < (1 + ε) * dist (u i) (v i) :=
      ENNReal.toReal_lt_of_lt_ofReal hvar_lt
    have hsub_lt : (eVariationOn γ Set.univ).toReal - (1 - ε) * dist (u i) (v i) <
        2 * ε * dist (u i) (v i) := by linarith
    have hε_eq : 2 * ε * dist (u i) (v i) = α * r i := by
      dsimp [ε]
      rw [hr_def]
      field_simp [hC_pos.ne']
    refine ⟨γ, hbv, ?_⟩
    rw [div_lt_iff₀ (hr_pos i)]
    linarith [hsub_lt, hε_eq]
  choose γ hγ_bv hγ_gap using hpath_ex
  have hcard_bound : ∀ i : Fin n, (2 * (n : ℝ)) * (2 * ((k : ℝ) * r i)) < dist (u i) (v i) := by
    intro i
    have h4k : (2 * (n : ℝ)) * (2 * ((k : ℝ) * r i)) =
        (4 * (k : ℝ) / (4 * (k : ℝ) + 1)) * dist (u i) (v i) := by
      rw [hr_def]; dsimp [C]; field_simp [hn_pos.ne']; ring
    rw [h4k]
    have hfrac : 4 * (k : ℝ) / (4 * (k : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    exact mul_lt_of_lt_one_left (dist_pos.mpr (huv_ne i)) hfrac
  obtain ⟨tx, ty, hsep_raw⟩ := exists_separated_params_ind γ hr_pos hcard_bound n le_rfl
  let x : Fin n → M := fun i ↦ γ i (tx i)
  let y : Fin n → M := fun i ↦ γ i (ty i)
  have hsep_v : ∀ i, (k : ℝ) * r i ≤ dist (x i) (v i) := fun i ↦ (hsep_raw i i.2).1
  have hsep_u : ∀ i, (k : ℝ) * r i ≤ dist (y i) (u i) := fun i ↦ (hsep_raw i i.2).2.1
  have hsep_xy : ∀ i j, (k : ℝ) * max (r i) (r j) ≤ dist (x i) (y j) := fun i j ↦ by
    rcases lt_trichotomy i.1 j.1 with hij | hij | hij
    · rw [max_eq_right (hr_mono (Fin.le_def.mpr hij.le)), dist_comm]
      exact (hsep_raw j j.2).2.2.2 i hij |>.2.2.1
    · have hij_eq : i = j := Fin.ext hij
      subst hij_eq
      rw [max_self]
      exact (hsep_raw i i.2).2.2.1
    · rw [max_eq_left (hr_mono (Fin.le_def.mpr hij.le))]
      exact (hsep_raw i i.2).2.2.2 j hij |>.2.1
  have hsep_xx : ∀ i j, i ≠ j → (k : ℝ) * max (r i) (r j) ≤ dist (x i) (x j) := fun i j hne ↦ by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hij | hij
    · rw [max_eq_right (hr_mono hij.le), dist_comm]
      exact (hsep_raw j j.2).2.2.2 i hij |>.1
    · rw [max_eq_left (hr_mono hij.le)]
      exact (hsep_raw i i.2).2.2.2 j hij |>.1
  have hsep_yy : ∀ i j, i ≠ j → (k : ℝ) * max (r i) (r j) ≤ dist (y i) (y j) := fun i j hne ↦ by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hij | hij
    · rw [max_eq_right (hr_mono hij.le), dist_comm]
      exact (hsep_raw j j.2).2.2.2 i hij |>.2.2.2
    · rw [max_eq_left (hr_mono hij.le)]
      exact (hsep_raw i i.2).2.2.2 j hij |>.2.2.2
  obtain ⟨hz_ex, hw_ex⟩ := exists_ivt_subpoints hk γ hr_pos hsep_v hsep_u
  choose tz htx_le_tz hdist_xz using hz_ex
  choose tw htw_le_ty hdist_wy using hw_ex
  let z : Fin n → M := fun i ↦ γ i (tz i)
  let w' : Fin n → M := fun i ↦ γ i (tw i)
  have hxz_slice : ∀ i, LipschitzFree.molecule p₀ (x i) (z i) ∈ slice (f (perm i)) α := fun i ↦ by
    refine mem_slice_iff.mpr ⟨LipschitzFree.norm_molecule_le_one p₀ _ _, ?_⟩
    have hlt := molecule_slice_along_path p₀ (hg_sphere (perm i)) hε_pos (hr_pos i) (huv_ne i)
      (by rw [hf_eq_g (perm i)]; exact huv_slice i) (hr_lt_dist i) (γ i) (hγ_bv i)
      (htx_le_tz i) (hdist_xz i).ge
    rw [hf_eq_g (perm i)] at hlt
    linarith [hγ_gap i, hlt]
  have hwy_slice : ∀ i, LipschitzFree.molecule p₀ (w' i) (y i) ∈ slice (f (perm i)) α := fun i ↦ by
    refine mem_slice_iff.mpr ⟨LipschitzFree.norm_molecule_le_one p₀ _ _, ?_⟩
    have hlt := molecule_slice_along_path p₀ (hg_sphere (perm i)) hε_pos (hr_pos i) (huv_ne i)
      (by rw [hf_eq_g (perm i)]; exact huv_slice i) (hr_lt_dist i) (γ i) (hγ_bv i)
      (htw_le_ty i) (hdist_wy i).ge
    rw [hf_eq_g (perm i)] at hlt
    linarith [hγ_gap i, hlt]
  let x' : Fin n → M := fun i ↦ x (perm.symm i)
  let y' : Fin n → M := fun i ↦ y (perm.symm i)
  let z' : Fin n → M := fun i ↦ z (perm.symm i)
  let w'' : Fin n → M := fun i ↦ w' (perm.symm i)
  let r' : Fin n → ℝ := fun i ↦ r (perm.symm i)
  let μ : LipschitzFree M p₀ := ∑ i, w i • LipschitzFree.molecule p₀ (x' i) (z' i)
  let ν : LipschitzFree M p₀ := ∑ i, w i • LipschitzFree.molecule p₀ (w'' i) (y' i)
  have hμ_mem : μ ∈ convexCombSlices n w f (fun _ ↦ α) :=
    mem_convexCombSlices_iff.mpr ⟨fun i ↦ LipschitzFree.molecule p₀ (x' i) (z' i),
      fun i ↦ by simpa only [x', z', Equiv.apply_symm_apply] using hxz_slice (perm.symm i), rfl⟩
  have hν_mem : ν ∈ convexCombSlices n w f (fun _ ↦ α) :=
    mem_convexCombSlices_iff.mpr ⟨fun i ↦ LipschitzFree.molecule p₀ (w'' i) (y' i),
      fun i ↦ by simpa only [w'', y', Equiv.apply_symm_apply] using hwy_slice (perm.symm i), rfl⟩
  have hμ_norm : ‖μ‖ ≤ 1 := mem_closedBall_zero_iff.mp
    (convexCombSlices_subset_closedBall (fun i ↦ (hw₀ i).le) hw₁ f (fun _ ↦ α) hμ_mem)
  have hν_norm : ‖ν‖ ≤ 1 := mem_closedBall_zero_iff.mp
    (convexCombSlices_subset_closedBall (fun i ↦ (hw₀ i).le) hw₁ f (fun _ ↦ α) hν_mem)
  have hsep_k : ∀ c : ℝ, c ≤ (k : ℝ) →
      (∀ i j, i ≠ j → c * max (r' i) (r' j) ≤ dist (x' i) (x' j)) ∧
      (∀ i j, i ≠ j → c * max (r' i) (r' j) ≤ dist (y' i) (y' j)) ∧
      (∀ i j, c * max (r' i) (r' j) ≤ dist (x' i) (y' j)) := by
    intro c hc
    refine ⟨fun i j hne ↦ ?_, fun i j hne ↦ ?_, fun i j ↦ ?_⟩
    · exact (mul_le_mul_of_nonneg_right hc (le_max_of_le_left (hr_pos _).le)).trans
        (hsep_xx _ _ (perm.symm.injective.ne hne))
    · exact (mul_le_mul_of_nonneg_right hc (le_max_of_le_left (hr_pos _).le)).trans
        (hsep_yy _ _ (perm.symm.injective.ne hne))
    · exact (mul_le_mul_of_nonneg_right hc (le_max_of_le_left (hr_pos _).le)).trans (hsep_xy _ _)
  obtain ⟨hxx2, hyy2, hxy2⟩ := hsep_k 2 hk_real
  refine ⟨μ, hμ_mem, ν, hν_mem,
    norm_sub_molecules_eq_two p₀ hn hw₁ (fun i ↦ hr_pos _) (fun i ↦ hdist_xz _)
      (fun i ↦ hdist_wy _) hxx2 hyy2 hxy2 hμ_norm hν_norm rfl rfl,
    fun hk3 ↦ ?_⟩
  obtain ⟨hxx3, hyy3, hxy3⟩ := hsep_k 3 (by exact_mod_cast hk3)
  exact norm_add_molecules_eq_two p₀ hn hw₁ (fun i ↦ hr_pos _) (fun i ↦ hdist_xz _)
    (fun i ↦ hdist_wy _) hxx3 hyy3 hxy3 hμ_norm hν_norm rfl rfl

end PathDecomposition

/-- Every metric length space has a Lipschitz-free Banach space satisfying the attaining strong
diameter-two property (`NormedSpace.HasASD2P`). -/
theorem hasASD2P_lipschitzFree {M : Type*} [MetricSpace M] [TauCeti.IsLengthSpace M]
    (p₀ : M) : HasASD2P (LipschitzFree M p₀) := by
  rw [hasASD2P_iff_common_alpha]
  intro n hn w hw₀ hw₁ f hf α hα
  obtain ⟨μ, hμ, ν, hν, hsub, _⟩ :=
    exists_separated_points_on_paths p₀ hn (k := 2) le_rfl hw₀ hw₁ hf hα
  exact ⟨μ, hμ, ν, hν, hsub⟩

/-- Over any metric length space, every nonempty finite positive-weight convex combination of
unit-dual slices of `LipschitzFree M p₀` contains a square point (`NormedSpace.IsSquarePoint`).
-/
theorem exists_isSquarePoint_convexCombSlices_lipschitzFree {M : Type*} [MetricSpace M]
    [TauCeti.IsLengthSpace M] (p₀ : M) {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ}
    (hw₀ : ∀ i, 0 < w i) (hw₁ : ∑ i, w i = 1)
    {f : Fin n → StrongDual ℝ (LipschitzFree M p₀)}
    (hf : ∀ i, f i ∈ Metric.sphere (0 : StrongDual ℝ (LipschitzFree M p₀)) 1)
    {α : Fin n → ℝ} (hα : ∀ i, 0 < α i) :
    ∃ x ∈ convexCombSlices n w f α, IsSquarePoint x := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    let ⟨i⟩ := Fin.pos_iff_nonempty.mp hn; ⟨i, Finset.mem_univ i⟩
  let α₀ : ℝ := Finset.univ.inf' hne α
  have hα₀_pos : 0 < α₀ := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hα i
  have hmono : convexCombSlices n w f (fun _ ↦ α₀) ⊆ convexCombSlices n w f α :=
    convexCombSlices_mono n w f fun i ↦ Finset.inf'_le α (Finset.mem_univ i)
  obtain ⟨μ, hμ_sub, ν, hν_sub, hsub, hadd⟩ :=
    exists_separated_points_on_paths p₀ hn (k := 3) (by norm_num) hw₀ hw₁ hf hα₀_pos
  have hadd' : ‖μ + ν‖ = 2 := hadd le_rfl
  have hμ_mem : μ ∈ convexCombSlices n w f α := hmono hμ_sub
  have hν_mem : ν ∈ convexCombSlices n w f α := hmono hν_sub
  have hμ_le : ‖μ‖ ≤ 1 := mem_closedBall_zero_iff.mp
    (convexCombSlices_subset_closedBall (fun i ↦ (hw₀ i).le) hw₁ f α hμ_mem)
  have hν_le : ‖ν‖ ≤ 1 := mem_closedBall_zero_iff.mp
    (convexCombSlices_subset_closedBall (fun i ↦ (hw₀ i).le) hw₁ f α hν_mem)
  have hμ_norm : ‖μ‖ = 1 := le_antisymm hμ_le (by linarith [norm_add_le μ ν])
  have hν_norm : ‖ν‖ = 1 := le_antisymm hν_le (by linarith [norm_add_le μ ν])
  let x : LipschitzFree M p₀ := (1 / 2 : ℝ) • μ + (1 / 2 : ℝ) • ν
  let y : LipschitzFree M p₀ := (1 / 2 : ℝ) • μ - (1 / 2 : ℝ) • ν
  have hx_mem : x ∈ convexCombSlices n w f α :=
    convex_convexCombSlices n w f α hμ_mem hν_mem (by norm_num) (by norm_num) (by norm_num)
  have hx_eq : x = (1 / 2 : ℝ) • (μ + ν) := by dsimp [x]; rw [smul_add]
  have hy_eq : y = (1 / 2 : ℝ) • (μ - ν) := by dsimp [y]; rw [smul_sub]
  have hx_norm : ‖x‖ = 1 := by
    rw [hx_eq, norm_smul, Real.norm_of_nonneg (by norm_num), hadd']; norm_num
  have hy_norm : ‖y‖ = 1 := by
    rw [hy_eq, norm_smul, Real.norm_of_nonneg (by norm_num), hsub]; norm_num
  have hxy_add : x + y = μ := by
    rw [hx_eq, hy_eq, ← smul_add,
      show (μ + ν) + (μ - ν) = (2 : ℝ) • μ by rw [two_smul]; abel, smul_smul]
    norm_num
  have hxy_sub : x - y = ν := by
    rw [hx_eq, hy_eq, ← smul_sub,
      show (μ + ν) - (μ - ν) = (2 : ℝ) • ν by rw [two_smul]; abel, smul_smul]
    norm_num
  refine ⟨x, hx_mem, isSquarePoint_iff.mpr ⟨hx_norm, y, hy_norm, ?_, ?_⟩⟩
  · rwa [hxy_add]
  · rwa [hxy_sub]

end Papers.arxiv_2604_05569
