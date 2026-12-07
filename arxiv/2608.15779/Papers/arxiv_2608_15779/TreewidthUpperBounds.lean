module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Duan Tu, "On graphically
   local versions of metric embeddings", arXiv:2608.15779 (v1),
   https://arxiv.org/abs/2608.15779v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Geometry.Metric.AspectRatio
public import Papers.arxiv_2608_15779.Defs
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2608_15779.KTree

/-!
# Normed-Plane Sphere Intersections and Local Isometric Embeddings for Bounded Treewidth

This module formalizes the normed-space sphere intersection criterion, the positive graphically
local isometric embedding theorems for graphs of bounded treewidth and maximum degree at most `2`,
and the 4-vertex star sharpness counterexample from Section 2 and Section 3.1 of Vishesh Jain and
Duan Tu, *"On graphically local versions of metric embeddings"* (`arXiv:2608.15779v1`), under
standard Lean axioms:

1. **Sphere intersections in real normed spaces of dimension at least `2`**:
   two spheres `Metric.sphere a r₁` and `Metric.sphere b r₂` (`r₁, r₂ ≥ 0`) in any real normed
   space `V` with `2 ≤ Module.rank ℝ V` (covering both finite-dimensional spaces with
   `2 ≤ Module.finrank ℝ V` and infinite-dimensional real normed spaces) have nonempty
   intersection if and only if `|r₁ - r₂| ≤ ‖a - b‖ ≤ r₁ + r₂`
   (`sphere_inter_nonempty_iff_of_two_le_rank`, `sphere_inter_nonempty_iff_of_two_le_finrank`,
   `sphere_inter_nonempty_iff_of_finrank_eq_two`).
2. **Euclidean local isometries for treewidth at most `k`**:
   every finite metric space `X` admitting a global isometry `ι : X → E` into a real inner
   product space `E` admits a `G`-local isometry into `EuclideanSpace ℝ (Fin k)` whenever
   `G.treewidth ≤ k` (`exists_localIsometry_euclidean_of_treewidth_le`,
   `exists_localIsometry_euclidean_of_innerProductSpace`).
3. **Normed-plane local isometries for treewidth at most `2`**:
   every finite metric space `X` admits a `G`-local isometry into any real normed space `V` of
   rank at least `2` (in particular, any two-dimensional real normed plane) whenever
   `G.treewidth ≤ 2` (`exists_localIsometry_of_treewidth_le_two_of_two_le_rank`,
   `exists_localIsometry_of_treewidth_le_two_of_two_le_finrank`,
   `exists_localIsometry_normedPlane_of_treewidth_le_two`).
4. **Optimality at treewidth `3` via the 4-vertex star metric `Metric.StarFour`**:
   the complete graph `⊤` on `Metric.StarFour` has treewidth `3`, admits no `⊤`-local isometry
   into any real inner product space, and incurs `⊤`-local distortion at least `2 / √3`
   (`treewidth_top_starFour`, `two_div_sqrt_three_le_of_isLocalEmbedding_starFour`,
   `two_div_sqrt_three_le_localDistortion_starFour`,
   `two_div_sqrt_three_le_localEDistortion_starFour`, `not_isLocalIsometry_top_starFour`).
5. **Graphs of maximum degree at most `2`**:
   every finite metric space `X` and graph `G : SimpleGraph X` of maximum degree at most `2`
   admits a `G`-local isometry into any real normed space of dimension at least `2` (including
   any normed plane and `EuclideanSpace ℝ (Fin 2)`), proved both for `[Finite X]` with
   `(G.neighborSet v).ncard ≤ 2` and for `[Fintype X] [DecidableRel G.Adj]` with `G.degree v ≤ 2`.

## Main declarations

- `Papers.arxiv_2608_15779.sphere_inter_nonempty_iff_of_two_le_rank`,
  `Papers.arxiv_2608_15779.sphere_inter_nonempty_iff_of_two_le_finrank`,
  `Papers.arxiv_2608_15779.sphere_inter_nonempty_iff_of_finrank_eq_two`
- `Papers.arxiv_2608_15779.exists_localIsometry_euclidean_of_treewidth_le`,
  `Papers.arxiv_2608_15779.exists_localIsometry_euclidean_of_innerProductSpace`
- `Papers.arxiv_2608_15779.exists_localIsometry_of_treewidth_le_two_of_two_le_rank`,
  `Papers.arxiv_2608_15779.exists_localIsometry_of_treewidth_le_two_of_two_le_finrank`,
  `Papers.arxiv_2608_15779.exists_localIsometry_normedPlane_of_treewidth_le_two`
- `Papers.arxiv_2608_15779.treewidth_top_starFour`,
  `Papers.arxiv_2608_15779.two_div_sqrt_three_le_of_isLocalEmbedding_starFour`,
  `Papers.arxiv_2608_15779.two_div_sqrt_three_le_localDistortion_starFour`,
  `Papers.arxiv_2608_15779.two_div_sqrt_three_le_localEDistortion_starFour`,
  `Papers.arxiv_2608_15779.not_isLocalIsometry_top_starFour`
- `Papers.arxiv_2608_15779.exists_localIsometry_of_ncard_neighborSet_le_two_of_two_le_rank`,
  `Papers.arxiv_2608_15779.exists_localIsometry_normedPlane_of_ncard_neighborSet_le_two`,
  `Papers.arxiv_2608_15779.exists_localIsometry_euclideanPlane_of_ncard_neighborSet_le_two`,
  `Papers.arxiv_2608_15779.exists_localIsometry_of_degree_le_two_of_two_le_rank`,
  `Papers.arxiv_2608_15779.exists_localIsometry_of_degree_le_two_of_two_le_finrank`,
  `Papers.arxiv_2608_15779.exists_localIsometry_normedPlane_of_degree_le_two`,
  `Papers.arxiv_2608_15779.exists_localIsometry_euclideanPlane_of_degree_le_two`

## Source correspondence

Anchored to `main.tex` (`arXiv:2608.15779v1`):
- Lemma 2.9 (lines 404–462):
  `sphere_inter_nonempty_iff_of_two_le_rank`, `sphere_inter_nonempty_iff_of_two_le_finrank`,
  `sphere_inter_nonempty_iff_of_finrank_eq_two`.
- Theorem 2.3 (lines 269–278 and 351–400):
  `exists_localIsometry_euclidean_of_treewidth_le`,
  `exists_localIsometry_euclidean_of_innerProductSpace`.
- Theorem 2.4 (lines 282–290 and 466–511):
  `exists_localIsometry_of_treewidth_le_two_of_two_le_rank`,
  `exists_localIsometry_of_treewidth_le_two_of_two_le_finrank`,
  `exists_localIsometry_normedPlane_of_treewidth_le_two`.
- Remark after Theorem 2.4 (lines 292–323):
  `treewidth_top_starFour`, `two_div_sqrt_three_le_of_isLocalEmbedding_starFour`,
  `two_div_sqrt_three_le_localDistortion_starFour`,
  `two_div_sqrt_three_le_localEDistortion_starFour`, `not_isLocalIsometry_top_starFour`.
- Proposition 3.4 (lines 765–779):
  `exists_localIsometry_of_ncard_neighborSet_le_two_of_two_le_rank`,
  `exists_localIsometry_normedPlane_of_ncard_neighborSet_le_two`,
  `exists_localIsometry_euclideanPlane_of_ncard_neighborSet_le_two`,
  `exists_localIsometry_of_degree_le_two_of_two_le_rank`,
  `exists_localIsometry_of_degree_le_two_of_two_le_finrank`,
  `exists_localIsometry_normedPlane_of_degree_le_two`,
  `exists_localIsometry_euclideanPlane_of_degree_le_two`.

## Formalization Notes

See `README.md#formalization-notes`: Theorems 2.3 and 2.4 and Proposition 3.4 hold
unconditionally for all finite metric spaces `X` (handling `|X| ≤ k` / `|X| ≤ 2` directly and
`|X| ≥ k + 1` via `treewidth_le_iff_isPartialKTree` from Theorem 2.8).
-/

public section

open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2608_15779

/-! ### 1. Sphere Intersections in Normed Spaces of Dimension at Least 2 (Lemma 2.9) -/

private lemma two_le_rank_of_two_le_finrank {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hdim : 2 ≤ Module.finrank ℝ V) : 2 ≤ Module.rank ℝ V := by
  have hpos : 0 < Module.finrank ℝ V := by omega
  have _ : Module.Finite ℝ V := Module.finite_of_finrank_pos hpos
  rw [← Module.finrank_eq_rank]
  exact_mod_cast hdim

private lemma exists_norm_one_not_smul_of_two_le_rank {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (hdim : 2 ≤ Module.rank ℝ V) (w : V) :
    ∃ u : V, ‖u‖ = 1 ∧ ∀ c : ℝ, u ≠ c • w := by
  let W : Submodule ℝ V := Submodule.span ℝ ({w} : Set V)
  have hne_top : W ≠ ⊤ := by
    intro htop
    have _ : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_singleton w)
    have hfin : Module.finrank ℝ W ≤ 1 := by simpa [W] using finrank_span_le_card ({w} : Set V)
    have hle : Module.rank ℝ W ≤ 1 := by
      rw [← Module.finrank_eq_rank]
      exact_mod_cast hfin
    rw [htop, rank_top] at hle
    have h21 : (2 : Cardinal) ≤ 1 := hdim.trans hle
    norm_num at h21
  obtain ⟨v, hv⟩ : ∃ v : V, v ∉ W := by
    by_contra! hall
    exact hne_top (Submodule.eq_top_iff'.mpr hall)
  have hv_ne : v ≠ 0 := fun h ↦ hv (h ▸ Submodule.zero_mem _)
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  refine ⟨‖v‖⁻¹ • v, ?_, fun c hc ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ (ne_of_gt hnorm_pos)]
  · have hv_eq : v = (‖v‖ * c) • w := by
      calc v = ‖v‖ • (‖v‖⁻¹ • v) := by
            rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hnorm_pos), one_smul]
        _ = ‖v‖ • (c • w) := by rw [hc]
        _ = (‖v‖ * c) • w := smul_smul ‖v‖ c w
    exact hv (hv_eq ▸ Submodule.mem_span_singleton.mpr ⟨‖v‖ * c, rfl⟩)

/-- In any real normed space `V` of vector-space dimension at least `2` (`2 ≤ Module.rank ℝ V`,
covering both finite-dimensional and infinite-dimensional real normed spaces), two spheres
`Metric.sphere a r₁` and `Metric.sphere b r₂` of nonnegative radii `r₁, r₂ ≥ 0` have nonempty
intersection if and only if `|r₁ - r₂| ≤ ‖a - b‖ ∧ ‖a - b‖ ≤ r₁ + r₂`. -/
theorem sphere_inter_nonempty_iff_of_two_le_rank {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (hdim : 2 ≤ Module.rank ℝ V)
    (a b : V) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    (Metric.sphere a r₁ ∩ Metric.sphere b r₂).Nonempty ↔
      |r₁ - r₂| ≤ ‖a - b‖ ∧ ‖a - b‖ ≤ r₁ + r₂ := by
  refine ⟨fun ⟨x, hx₁, hx₂⟩ ↦ ?_, fun ⟨hsub, hadd⟩ ↦ ?_⟩
  · rw [Metric.mem_sphere, dist_eq_norm, norm_sub_rev] at hx₁
    rw [Metric.mem_sphere, dist_eq_norm] at hx₂
    have h1 : ‖a - b‖ ≤ r₁ + r₂ := by
      calc ‖a - b‖ = ‖(a - x) + (x - b)‖ := by abel_nf
        _ ≤ ‖a - x‖ + ‖x - b‖ := norm_add_le _ _
        _ = r₁ + r₂ := by rw [hx₁, hx₂]
    have h2 : |r₁ - r₂| ≤ ‖a - b‖ := by
      have hrev : |‖a - x‖ - ‖b - x‖| ≤ ‖(a - x) - (b - x)‖ := abs_norm_sub_norm_le _ _
      rw [hx₁, norm_sub_rev b x, hx₂, show (a - x) - (b - x) = a - b by abel] at hrev
      exact hrev
    exact ⟨h2, h1⟩
  · set w : V := b - a
    have hw_norm : ‖w‖ = ‖a - b‖ := norm_sub_rev b a
    obtain ⟨u, hu_norm, hu_ind⟩ := exists_norm_one_not_smul_of_two_le_rank hdim w
    by_cases hw0 : w = 0
    · have ht0 : ‖a - b‖ = 0 := by rw [← hw_norm, hw0, norm_zero]
      have hr_eq : r₁ = r₂ := by
        have : |r₁ - r₂| ≤ 0 := ht0 ▸ hsub
        linarith [abs_nonneg (r₁ - r₂), abs_le.mp this]
      have hba : b = a := sub_eq_zero.mp hw0
      refine ⟨a + r₁ • u, ?_, ?_⟩
      · rw [Metric.mem_sphere, dist_self_add_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hr₁, hu_norm, mul_one]
      · rw [hba, hr_eq, Metric.mem_sphere, dist_self_add_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hr₂, hu_norm, mul_one]
    · set t : ℝ := ‖w‖
      have ht_pos : 0 < t := norm_pos_iff.mpr hw0
      have ht_ne : t ≠ 0 := ne_of_gt ht_pos
      set w₀ : V := t⁻¹ • w
      have hw₀_norm : ‖w₀‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos), inv_mul_cancel₀ ht_ne]
      have hw₀_eq : t • w₀ = w := by rw [smul_smul, mul_inv_cancel₀ ht_ne, one_smul]
      let γ : ℝ → V := fun s ↦ (1 - 2 * s) • w₀ + (2 * s * (1 - s)) • u
      have hγ_cont : Continuous γ := by fun_prop
      have hγ_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ≠ 0 := by
        intro s _ h0
        change (1 - 2 * s) • w₀ + (2 * s * (1 - s)) • u = 0 at h0
        by_cases hcoeff : 2 * s * (1 - s) = 0
        · rw [hcoeff, zero_smul, add_zero, smul_eq_zero] at h0
          rcases h0 with h1 | hw₀0
          · nlinarith
          · have : (1 : ℝ) = 0 := by rw [← hw₀_norm, hw₀0, norm_zero]
            norm_num at this
        · have hu_eq : u = ((2 * s * (1 - s))⁻¹ * ((2 * s - 1) * t⁻¹)) • w := by
            have h1 : (2 * s * (1 - s)) • u = (2 * s - 1) • w₀ := by
              have := eq_neg_of_add_eq_zero_right h0
              rwa [← neg_smul, show -(1 - 2 * s) = 2 * s - 1 by ring] at this
            calc u = (2 * s * (1 - s))⁻¹ • ((2 * s * (1 - s)) • u) := by
                  rw [smul_smul, inv_mul_cancel₀ hcoeff, one_smul]
              _ = (2 * s * (1 - s))⁻¹ • ((2 * s - 1) • (t⁻¹ • w)) := by rw [h1]
              _ = ((2 * s * (1 - s))⁻¹ * ((2 * s - 1) * t⁻¹)) • w := by
                  rw [smul_smul, smul_smul, mul_assoc]
          exact hu_ind _ hu_eq
      let σ : ℝ → V := fun s ↦ (r₁ * ‖γ s‖⁻¹) • γ s
      let φ : ℝ → ℝ := fun s ↦ ‖σ s - w‖
      have hσ_cont : ContinuousOn σ (Set.Icc 0 1) :=
        ContinuousOn.smul (ContinuousOn.mul continuousOn_const
          (ContinuousOn.inv₀ hγ_cont.norm.continuousOn
            (fun s hs ↦ norm_ne_zero_iff.mpr (hγ_ne s hs)))) hγ_cont.continuousOn
      have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := (hσ_cont.sub continuousOn_const).norm
      have hσ_norm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖σ s‖ = r₁ := by
        intro s hs
        have hgn : 0 < ‖γ s‖ := norm_pos_iff.mpr (hγ_ne s hs)
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hr₁ (inv_nonneg.mpr (le_of_lt hgn))),
          mul_assoc, inv_mul_cancel₀ (ne_of_gt hgn), mul_one]
      have hφ0 : φ 0 = |r₁ - t| := by
        have hγ0 : γ 0 = w₀ := by simp [γ]
        have hσ0 : σ 0 = r₁ • w₀ := by simp only [σ, hγ0, hw₀_norm, inv_one, mul_one]
        change ‖σ 0 - w‖ = |r₁ - t|
        rw [hσ0, ← hw₀_eq, ← sub_smul, norm_smul, Real.norm_eq_abs, hw₀_norm, mul_one]
      have hφ1 : φ 1 = r₁ + t := by
        have hγ1 : γ 1 = -w₀ := by simp only [γ]; ring_nf; rw [neg_one_smul, zero_smul, add_zero]
        have hσ1 : σ 1 = -(r₁ • w₀) := by
          simp only [σ, hγ1, norm_neg, hw₀_norm, inv_one, mul_one, smul_neg]
        change ‖σ 1 - w‖ = r₁ + t
        have hsub1 : -(r₁ • w₀) - w = -((r₁ + t) • w₀) := by rw [← hw₀_eq, add_smul]; abel
        rw [hσ1, hsub1, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by linarith), hw₀_norm, mul_one]
      have hr₂_mem : r₂ ∈ Set.Icc (φ 0) (φ 1) := by
        rw [hφ0, hφ1, Set.mem_Icc, abs_le]
        rw [← hw_norm] at hsub hadd
        have hsub' := abs_le.mp hsub
        exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      obtain ⟨s, hsIcc, hφs⟩ :=
        intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hφ_cont hr₂_mem
      refine ⟨a + σ s, ?_, ?_⟩
      · rw [Metric.mem_sphere, dist_self_add_left, hσ_norm s hsIcc]
      · rw [Metric.mem_sphere, dist_eq_norm, show a + σ s - b = σ s - w by simp [w]; abel]
        exact hφs

/-- Finite-dimensional specialization of `sphere_inter_nonempty_iff_of_two_le_rank` under
`2 ≤ Module.finrank ℝ V`. -/
theorem sphere_inter_nonempty_iff_of_two_le_finrank {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (hdim : 2 ≤ Module.finrank ℝ V)
    (a b : V) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    (Metric.sphere a r₁ ∩ Metric.sphere b r₂).Nonempty ↔
      |r₁ - r₂| ≤ ‖a - b‖ ∧ ‖a - b‖ ≤ r₁ + r₂ :=
  sphere_inter_nonempty_iff_of_two_le_rank (two_le_rank_of_two_le_finrank hdim) a b hr₁ hr₂

/-- Normed-plane specialization of `sphere_inter_nonempty_iff_of_two_le_rank` under
`Module.finrank ℝ V = 2`. -/
theorem sphere_inter_nonempty_iff_of_finrank_eq_two {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (hdim : Module.finrank ℝ V = 2)
    (a b : V) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    (Metric.sphere a r₁ ∩ Metric.sphere b r₂).Nonempty ↔
      |r₁ - r₂| ≤ ‖a - b‖ ∧ ‖a - b‖ ≤ r₁ + r₂ :=
  sphere_inter_nonempty_iff_of_two_le_finrank (by omega) a b hr₁ hr₂

/-! ### 2. Inductive Extension Along a $k$-Tree Construction Order and Theorem 2.3 -/

private lemma exists_localIsometry_of_step {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [Nonempty Y] {n : ℕ} (e : Fin n ≃ X) (H : SimpleGraph X)
    (hstep : ∀ (i : Fin n) (g : Fin n → Y),
      (∀ a b : Fin n, a < i → b < i → H.Adj (e a) (e b) → dist (g a) (g b) = dist (e a) (e b)) →
      ∃ y : Y, ∀ j : Fin n, j < i → H.Adj (e i) (e j) → dist y (g j) = dist (e i) (e j)) :
    ∃ f : X → Y, IsLocalIsometry H f := by
  have hind : ∀ m : ℕ, m ≤ n →
      ∃ g : Fin n → Y, ∀ a b : Fin n, a.val < m → b.val < m →
        H.Adj (e a) (e b) → dist (g a) (g b) = dist (e a) (e b) := by
    intro m; induction m with
    | zero =>
      exact fun _ ↦ ⟨fun _ ↦ Classical.arbitrary Y, fun _ _ ha ↦ (Nat.not_lt_zero _ ha).elim⟩
    | succ m ih =>
      intro hm
      obtain ⟨g, hg⟩ := ih (by omega)
      let i : Fin n := ⟨m, hm⟩
      obtain ⟨y, hy⟩ := hstep i g fun a b ha hb hadj ↦
        hg a b (Fin.lt_def.mp ha) (Fin.lt_def.mp hb) hadj
      let g' : Fin n → Y := fun a ↦ if a = i then y else g a
      refine ⟨g', fun a b ha hb hadj ↦ ?_⟩
      rcases (show a.val < m ∨ a = i by
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ ha) with h | h
          exacts [.inl h, .inr (Fin.ext h)]) with ham | rfl <;>
        rcases (show b.val < m ∨ b = i by
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hb) with h | h
          exacts [.inl h, .inr (Fin.ext h)]) with hbm | rfl
      · have hai : a ≠ i := ne_of_lt (Fin.lt_def.mpr ham)
        have hbi : b ≠ i := ne_of_lt (Fin.lt_def.mpr hbm)
        simp only [g', hai, hbi, ↓reduceIte]
        exact hg a b ham hbm hadj
      · have hal : a < i := Fin.lt_def.mpr ham
        simp only [g', ne_of_lt hal, ↓reduceIte]
        rw [dist_comm, hy a hal hadj.symm, dist_comm]
      · have hbl : b < i := Fin.lt_def.mpr hbm
        simp only [g', ne_of_lt hbl, ↓reduceIte]
        exact hy b hbl hadj
      · exact (H.loopless.irrefl (e i) hadj).elim
  obtain ⟨g, hg⟩ := hind n le_rfl
  refine ⟨fun x ↦ g (e.symm x), isLocalIsometry_iff.mpr fun x y hadj ↦ ?_⟩
  have hadj' : H.Adj (e (e.symm x)) (e (e.symm y)) := by
    rwa [e.apply_symm_apply, e.apply_symm_apply]
  have hdist := hg (e.symm x) (e.symm y) (e.symm x).isLt (e.symm y).isLt hadj'
  rwa [e.apply_symm_apply, e.apply_symm_apply] at hdist

private lemma exists_orthogonal_sum {α E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset α) (u : α → E) (w : E) :
    ∃ c : α → ℝ, ∀ a ∈ s, ⟪w - ∑ b ∈ s, c b • u b, u a⟫ = 0 := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => exact ⟨fun _ ↦ 0, fun _ ha ↦ (Finset.notMem_empty _ ha).elim⟩
  | @insert a₀ s ha₀ ih =>
    obtain ⟨cw, hcw⟩ := ih w
    obtain ⟨c₀, hc₀⟩ := ih (u a₀)
    set w' : E := w - ∑ b ∈ s, cw b • u b
    set n₀ : E := u a₀ - ∑ b ∈ s, c₀ b • u b
    have hortho_n₀ : ∀ z : E, (∀ a ∈ s, ⟪z, u a⟫ = 0) → ⟪z, u a₀⟫ = ⟪z, n₀⟫ := by
      intro z hz
      have hsum : ⟪z, ∑ b ∈ s, c₀ b • u b⟫ = 0 := by
        rw [inner_sum]
        exact Finset.sum_eq_zero fun b hb ↦ by rw [real_inner_smul_right, hz b hb, mul_zero]
      linarith [inner_sub_right (𝕜 := ℝ) z (u a₀) (∑ b ∈ s, c₀ b • u b)]
    let t : ℝ := ⟪w', n₀⟫ / ⟪n₀, n₀⟫
    have hwn₀ : ⟪w' - t • n₀, n₀⟫ = 0 := by
      rw [inner_sub_left, real_inner_smul_left]
      by_cases hn₀ : n₀ = 0
      · rw [hn₀]; simp
      · dsimp [t]; rw [div_mul_cancel₀ _ (inner_self_ne_zero.mpr hn₀), sub_self]
    let c : α → ℝ := fun b ↦ if b = a₀ then t else cw b - t * c₀ b
    have hsum_eq : w - ∑ b ∈ insert a₀ s, c b • u b = w' - t • n₀ := by
      rw [Finset.sum_insert ha₀, show c a₀ = t by simp [c]]
      have hcs : ∑ b ∈ s, c b • u b = ∑ b ∈ s, cw b • u b - t • ∑ b ∈ s, c₀ b • u b := by
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        simp only [c, show b ≠ a₀ from fun h ↦ ha₀ (h ▸ hb), ↓reduceIte, sub_smul, mul_smul]
      rw [hcs]; dsimp [w', n₀]; rw [smul_sub]; abel
    refine ⟨c, fun a ha ↦ ?_⟩
    rw [hsum_eq]
    have hortho_s : ∀ b ∈ s, ⟪w' - t • n₀, u b⟫ = 0 := fun b hb ↦ by
      rw [inner_sub_left, real_inner_smul_left, hcw b hb, hc₀ b hb, mul_zero, sub_zero]
    rcases Finset.mem_insert.mp ha with rfl | has
    · rw [hortho_n₀ (w' - t • n₀) hortho_s, hwn₀]
    · exact hortho_s a has

private lemma exists_norm_one_ortho_of_card_lt {α : Type*} {k : ℕ}
    (s : Finset α) (hs : s.card < k) (v : α → EuclideanSpace ℝ (Fin k)) :
    ∃ n₀ : EuclideanSpace ℝ (Fin k), ‖n₀‖ = 1 ∧ ∀ a ∈ s, ⟪n₀, v a⟫ = 0 := by
  classical
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin k)) :=
    Submodule.span ℝ ((s.image v : Finset (EuclideanSpace ℝ (Fin k))) :
      Set (EuclideanSpace ℝ (Fin k)))
  have hne_top : U ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank ℝ U ≤ (s.image v).card := finrank_span_finset_le_card (s.image v)
    have h2 : (s.image v).card ≤ s.card := Finset.card_image_le
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at h1; omega
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : EuclideanSpace ℝ (Fin k), v₀ ∉ U := by
    by_contra! hall; exact hne_top (Submodule.eq_top_iff'.mpr hall)
  obtain ⟨d, hd⟩ := exists_orthogonal_sum s v v₀
  set n₁ : EuclideanSpace ℝ (Fin k) := v₀ - ∑ b ∈ s, d b • v b
  have hn₁_ne : n₁ ≠ 0 := fun h0 ↦ hv₀ ((sub_eq_zero.mp h0) ▸
    Submodule.sum_mem U fun b hb ↦ Submodule.smul_mem U (d b)
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem v hb))))
  have hn₁_pos : 0 < ‖n₁‖ := norm_pos_iff.mpr hn₁_ne
  refine ⟨‖n₁‖⁻¹ • n₁, ?_, fun a ha ↦ by rw [real_inner_smul_left, hd a ha, mul_zero]⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn₁_pos),
    inv_mul_cancel₀ (ne_of_gt hn₁_pos)]

/-- If `G : SimpleGraph X` is a simple graph on a finite metric space `X` with `G.treewidth ≤ k`
and `X` embeds isometrically into a real inner product space `E` via `ι : X → E`, then `X` admits
a `G`-local isometry into `EuclideanSpace ℝ (Fin k)`. -/
theorem exists_localIsometry_euclidean_of_treewidth_le
    {X E : Type*} [MetricSpace X] [Finite X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : SimpleGraph X} {k : ℕ} (htw : G.treewidth ≤ k)
    {ι : X → E} (hι : Isometry ι) :
    ∃ f : X → EuclideanSpace ℝ (Fin k), IsLocalIsometry G f := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  by_cases hcard : k + 1 ≤ Fintype.card X
  · obtain ⟨H, hGH, hH⟩ := isPartialKTree_iff.mp ((treewidth_le_iff_isPartialKTree hcard).mp htw)
    obtain ⟨e, _, _, hncard_le, hcl⟩ := hH.exists_construction_order
    let n := Fintype.card X
    suffices ∃ f : X → EuclideanSpace ℝ (Fin k), IsLocalIsometry H f by
      rcases this with ⟨f, hf⟩; exact ⟨f, hf.anti_graph hGH⟩
    refine exists_localIsometry_of_step e H fun i g hg ↦ ?_
    let N : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j < i ∧ H.Adj (e i) (e j))
    have hN_coe : (N : Set (Fin n)) = {j : Fin n | j < i ∧ H.Adj (e i) (e j)} := by ext j; simp [N]
    have hN_card : N.card ≤ k := by rw [← Set.ncard_coe_finset, hN_coe]; exact hncard_le i
    have hN_dist : ∀ a ∈ N, ∀ b ∈ N, dist (g a) (g b) = dist (ι (e a)) (ι (e b)) := by
      intro a ha b hb; rw [hι.dist_eq]
      by_cases hab : a = b
      · subst hab; simp
      · have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
        exact hg a b ha'.1 hb'.1 (hcl i a b ha'.1 hb'.1 hab ha'.2 hb'.2)
    by_cases hNne : N.Nonempty
    · obtain ⟨a₀, ha₀⟩ := hNne
      let S : Finset (Fin n) := N.erase a₀
      have hS_sub : S ⊆ N := Finset.erase_subset a₀ N
      have hS_lt : S.card < k := by
        rw [Finset.card_erase_of_mem ha₀]
        have := Finset.card_pos.mpr ⟨a₀, ha₀⟩; omega
      let u : Fin n → E := fun a ↦ ι (e a) - ι (e a₀)
      let v : Fin n → EuclideanSpace ℝ (Fin k) := fun a ↦ g a - g a₀
      let w : E := ι (e i) - ι (e a₀)
      have huv_sub : ∀ a ∈ N, ∀ b ∈ N, ‖v a - v b‖ = ‖u a - u b‖ := fun a ha b hb ↦ by
        rw [show v a - v b = g a - g b from sub_sub_sub_cancel_right _ _ _,
          show u a - u b = ι (e a) - ι (e b) from sub_sub_sub_cancel_right _ _ _,
          ← dist_eq_norm, ← dist_eq_norm, hN_dist a ha b hb]
      have huv_norm : ∀ a ∈ N, ‖v a‖ = ‖u a‖ := fun a ha ↦ by
        simpa [u, v] using huv_sub a ha a₀ ha₀
      have huv_inner : ∀ a ∈ N, ∀ b ∈ N, ⟪v a, v b⟫ = ⟪u a, u b⟫ := fun a ha b hb ↦ by
        have h1 := norm_sub_sq_real (v a) (v b)
        have h2 := norm_sub_sq_real (u a) (u b)
        rw [huv_sub a ha b hb, huv_norm a ha, huv_norm b hb] at h1; linarith
      obtain ⟨c, hc⟩ := exists_orthogonal_sum S u w
      set w_par : E := ∑ b ∈ S, c b • u b
      set w_perp : E := w - w_par
      have hw_perp_u : ∀ a ∈ N, ⟪w_perp, u a⟫ = 0 := fun a ha ↦ by
        by_cases haa₀ : a = a₀
        · subst haa₀; simp [u]
        · exact hc a (Finset.mem_erase.mpr ⟨haa₀, ha⟩)
      have hw_perp_wpar : ⟪w_perp, w_par⟫ = 0 := by
        dsimp [w_par]; rw [inner_sum]
        exact Finset.sum_eq_zero fun b hb ↦ by
          rw [real_inner_smul_right, hw_perp_u b (hS_sub hb), mul_zero]
      let z : EuclideanSpace ℝ (Fin k) := ∑ b ∈ S, c b • v b
      have hzv_inner : ∀ a ∈ N, ⟪z, v a⟫ = ⟪w_par, u a⟫ := fun a ha ↦ by
        dsimp [z, w_par]; rw [sum_inner, sum_inner]
        exact Finset.sum_congr rfl fun b hb ↦ by
          rw [real_inner_smul_left, real_inner_smul_left, huv_inner b (hS_sub hb) a ha]
      have hz_norm_sq : ‖z‖ ^ 2 = ‖w_par‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq z, ← real_inner_self_eq_norm_sq w_par]
        dsimp [z]; rw [inner_sum]
        conv_rhs => rw [show w_par = ∑ b ∈ S, c b • u b from rfl, inner_sum]
        exact Finset.sum_congr rfl fun b hb ↦ by
          rw [real_inner_smul_right, real_inner_smul_right, hzv_inner b (hS_sub hb)]
      have hz_sub_sq : ∀ a ∈ N, ‖z - v a‖ ^ 2 = ‖w_par - u a‖ ^ 2 := fun a ha ↦ by
        rw [norm_sub_sq_real z (v a), norm_sub_sq_real w_par (u a),
          hz_norm_sq, hzv_inner a ha, huv_norm a ha]
      obtain ⟨n₀, hn₀_norm, hn₀_ortho⟩ := exists_norm_one_ortho_of_card_lt S hS_lt v
      have hn₀_v : ∀ a ∈ N, ⟪n₀, v a⟫ = 0 := fun a ha ↦ by
        by_cases haa₀ : a = a₀
        · subst haa₀; simp [v]
        · exact hn₀_ortho a (Finset.mem_erase.mpr ⟨haa₀, ha⟩)
      have hn₀_z : ⟪n₀, z⟫ = 0 := by
        dsimp [z]; rw [inner_sum]
        exact Finset.sum_eq_zero fun b hb ↦ by
          rw [real_inner_smul_right, hn₀_v b (hS_sub hb), mul_zero]
      let y : EuclideanSpace ℝ (Fin k) := g a₀ + z + ‖w_perp‖ • n₀
      refine ⟨y, fun j hj hadj ↦ ?_⟩
      have hjN : j ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hadj⟩
      have hy_sq : ‖y - g j‖ ^ 2 = ‖w - u j‖ ^ 2 := by
        rw [show y - g j = (z - v j) + ‖w_perp‖ • n₀ by dsimp [y, v]; abel,
          show w - u j = (w_par - u j) + w_perp by dsimp [w_perp]; abel,
          norm_add_sq_real (z - v j) (‖w_perp‖ • n₀), norm_add_sq_real (w_par - u j) w_perp]
        have h1 : ⟪z - v j, ‖w_perp‖ • n₀⟫ = 0 := by
          rw [real_inner_smul_right, inner_sub_left, real_inner_comm n₀ z,
            real_inner_comm n₀ (v j), hn₀_z, hn₀_v j hjN, sub_zero, mul_zero]
        have h2 : ⟪w_par - u j, w_perp⟫ = 0 := by
          rw [inner_sub_left, real_inner_comm w_perp w_par,
            real_inner_comm w_perp (u j), hw_perp_wpar, hw_perp_u j hjN, sub_zero]
        have h3 : ‖‖w_perp‖ • n₀‖ = ‖w_perp‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_norm, hn₀_norm, mul_one]
        rw [h1, h2, h3, hz_sub_sq j hjN]
      have hwu_dist : ‖w - u j‖ = dist (e i) (e j) := by
        rw [show w - u j = ι (e i) - ι (e j) from sub_sub_sub_cancel_right _ _ _,
          ← dist_eq_norm, hι.dist_eq]
      rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq (dist_nonneg (x := e i) (y := e j)),
        dist_eq_norm, hy_sq, hwu_dist]
    · exact ⟨0, fun j hj hadj ↦
        (hNne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hadj⟩⟩).elim⟩
  · obtain ⟨d, ψ, hd, _, hψ_dist⟩ := Metric.exists_linearMap_euclidean_isometry_of_fintype ι
    have hdk : d ≤ k := by omega
    refine ⟨fun x ↦ Metric.euclideanZeroPad hdk (ψ (ι x)),
      isLocalIsometry_iff.mpr fun x y _ ↦ ?_⟩
    rw [(Metric.euclideanZeroPad hdk).isometry.dist_eq, hψ_dist x y, hι.dist_eq]

/-- Finite-subset specialization of `exists_localIsometry_euclidean_of_treewidth_le` for a finite
subset `S` of a real inner product space `E` and any simple graph `G : SimpleGraph S` with
`G.treewidth ≤ k`. -/
theorem exists_localIsometry_euclidean_of_innerProductSpace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} [Finite S] {G : SimpleGraph S} {k : ℕ} (htw : G.treewidth ≤ k) :
    ∃ f : S → EuclideanSpace ℝ (Fin k), IsLocalIsometry G f :=
  exists_localIsometry_euclidean_of_treewidth_le htw isometry_subtype_coe

/-! ### 3. Normed-Plane Local Isometries for Treewidth at Most 2 (Theorem 2.4) -/

/-- For any finite metric space `X`, any real normed space `V` of dimension at least `2`
(`2 ≤ Module.rank ℝ V`), and any simple graph `G : SimpleGraph X` with `G.treewidth ≤ 2`, there
exists a `G`-local isometry `f : X → V`. -/
theorem exists_localIsometry_of_treewidth_le_two_of_two_le_rank
    {X V : Type*} [MetricSpace X] [Finite X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (hdim : 2 ≤ Module.rank ℝ V)
    {G : SimpleGraph X} (htw : G.treewidth ≤ 2) :
    ∃ f : X → V, IsLocalIsometry G f := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  obtain ⟨u₀, hu₀, -⟩ :=
    (sphere_inter_nonempty_iff_of_two_le_rank hdim (0 : V) 0 zero_le_one zero_le_one).mpr
      ⟨by simp, by norm_num⟩
  have hu₀_norm : ‖u₀‖ = 1 := by simpa using hu₀
  by_cases hcard3 : 3 ≤ Fintype.card X
  · obtain ⟨H, hGH, hH⟩ := isPartialKTree_iff.mp ((treewidth_le_iff_isPartialKTree hcard3).mp htw)
    obtain ⟨e, hinit, hcard, _, hcl⟩ := hH.exists_construction_order
    suffices ∃ f : X → V, IsLocalIsometry H f by
      rcases this with ⟨f, hf⟩; exact ⟨f, hf.anti_graph hGH⟩
    refine exists_localIsometry_of_step e H fun i g hg ↦ ?_
    by_cases hi0 : i.val = 0
    · exact ⟨0, fun j hj ↦ by have := Fin.lt_def.mp hj; omega⟩
    · by_cases hi1 : i.val = 1
      · let j₀ : Fin (Fintype.card X) := ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩
        refine ⟨g j₀ + dist (e i) (e j₀) • u₀, fun j hj _ ↦ ?_⟩
        have hjj₀ : j = j₀ := Fin.ext (by have := Fin.lt_def.mp hj; change j.val = 0; omega)
        subst hjj₀
        rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg dist_nonneg,
          hu₀_norm, mul_one]
      · obtain ⟨j₁, j₂, hj₁, hj₂, _, hadj₁₂, hiff⟩ :=
          IsKTree.exists_two_earlier_neighbors hinit hcard hcl i (by omega)
        have hdist₁₂ : ‖g j₁ - g j₂‖ = dist (e j₁) (e j₂) := by
          rw [← dist_eq_norm, hg j₁ j₂ hj₁ hj₂ hadj₁₂]
        have hsub : |dist (e i) (e j₁) - dist (e i) (e j₂)| ≤ ‖g j₁ - g j₂‖ := by
          rw [hdist₁₂, dist_comm (e i) (e j₁), dist_comm (e i) (e j₂)]
          exact abs_dist_sub_le (e j₁) (e j₂) (e i)
        have hadd : ‖g j₁ - g j₂‖ ≤ dist (e i) (e j₁) + dist (e i) (e j₂) := by
          rw [hdist₁₂, dist_comm (e i) (e j₁)]
          exact dist_triangle (e j₁) (e i) (e j₂)
        obtain ⟨y, hy₁, hy₂⟩ :=
          (sphere_inter_nonempty_iff_of_two_le_rank hdim (g j₁) (g j₂)
            dist_nonneg dist_nonneg).mpr ⟨hsub, hadd⟩
        refine ⟨y, fun j hj hadj ↦ ?_⟩
        rcases (hiff j hj).mp hadj with rfl | rfl
        exacts [Metric.mem_sphere.mp hy₁, Metric.mem_sphere.mp hy₂]
  · by_cases hne : Nonempty X
    · let x₀ : X := Classical.arbitrary X
      refine ⟨fun x ↦ dist x x₀ • u₀, isLocalIsometry_iff.mpr fun x y hadj ↦ ?_⟩
      have hxy : x ≠ y := G.ne_of_adj hadj
      have hx₀ : x₀ = x ∨ x₀ = y := by
        by_contra! hnot
        have hcard_ge : 3 ≤ ({x₀, x, y} : Finset X).card := by
          rw [Finset.card_insert_of_notMem (by simp [hnot.1, hnot.2]),
            Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton]
        have := hcard_ge.trans (Finset.card_le_univ _)
        omega
      rcases hx₀ with rfl | rfl
      · simp [dist_eq_norm, norm_smul, abs_of_nonneg dist_nonneg, hu₀_norm, dist_comm]
      · simp [dist_eq_norm, norm_smul, abs_of_nonneg dist_nonneg, hu₀_norm]
    · exact ⟨fun _ ↦ 0, isLocalIsometry_iff.mpr fun x ↦ (hne ⟨x⟩).elim⟩

/-- Finite-dimensional specialization of `exists_localIsometry_of_treewidth_le_two_of_two_le_rank`
under `2 ≤ Module.finrank ℝ V`. -/
theorem exists_localIsometry_of_treewidth_le_two_of_two_le_finrank
    {X V : Type*} [MetricSpace X] [Finite X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (hdim : 2 ≤ Module.finrank ℝ V)
    {G : SimpleGraph X} (htw : G.treewidth ≤ 2) :
    ∃ f : X → V, IsLocalIsometry G f :=
  exists_localIsometry_of_treewidth_le_two_of_two_le_rank (two_le_rank_of_two_le_finrank hdim) htw

/-- Every finite metric space `X` admits a `G`-local isometry into any two-dimensional real normed
space `V` (`Module.finrank ℝ V = 2`) whenever `G.treewidth ≤ 2`. -/
theorem exists_localIsometry_normedPlane_of_treewidth_le_two
    {X V : Type*} [MetricSpace X] [Finite X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (hdim : Module.finrank ℝ V = 2)
    {G : SimpleGraph X} (htw : G.treewidth ≤ 2) :
    ∃ f : X → V, IsLocalIsometry G f :=
  exists_localIsometry_of_treewidth_le_two_of_two_le_finrank (by omega) htw

/-! ### 4. Optimality at Treewidth 3 via `Metric.StarFour` (Remark after Theorem 2.4) -/

/-- The complete graph `⊤` on the 4-vertex star metric space `Metric.StarFour` has treewidth `3`. -/
theorem treewidth_top_starFour : (⊤ : SimpleGraph Metric.StarFour).treewidth = 3 := by
  rw [SimpleGraph.treewidth_top, Nat.card_eq_fintype_card, Metric.StarFour.card]

/-- Every `(⊤ : SimpleGraph Metric.StarFour)`-local `D`-embedding of `Metric.StarFour` into a real
inner product space `E` satisfies `2 / Real.sqrt 3 ≤ D`. -/
theorem two_div_sqrt_three_le_of_isLocalEmbedding_starFour
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : ℝ} {f : Metric.StarFour → E}
    (hf : IsLocalEmbedding (⊤ : SimpleGraph Metric.StarFour) D f) :
    2 / Real.sqrt 3 ≤ D :=
  Metric.two_div_sqrt_three_le_of_isBiLipschitzDistortion_starFour
    ((isLocalEmbedding_top_iff_isBiLipschitzDistortion hf.one_le).mp hf)

/-- For any map `f : Metric.StarFour → E` into a real inner product space `E` admitting a
`⊤`-local embedding, `2 / Real.sqrt 3 ≤ localDistortion ⊤ f`. -/
theorem two_div_sqrt_three_le_localDistortion_starFour
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : Metric.StarFour → E}
    (hf : ∃ D, IsLocalEmbedding (⊤ : SimpleGraph Metric.StarFour) D f) :
    2 / Real.sqrt 3 ≤ localDistortion (⊤ : SimpleGraph Metric.StarFour) f :=
  le_localDistortion_of_forall_isLocalEmbedding hf
    fun _ hD ↦ two_div_sqrt_three_le_of_isLocalEmbedding_starFour hD

/-- Unconditional extended-distortion lower bound `ENNReal.ofReal (2 / Real.sqrt 3) ≤
localEDistortion ⊤ f` for every map `f : Metric.StarFour → E` into a real inner product space
`E`. -/
theorem two_div_sqrt_three_le_localEDistortion_starFour
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : Metric.StarFour → E) :
    ENNReal.ofReal (2 / Real.sqrt 3) ≤
      localEDistortion (⊤ : SimpleGraph Metric.StarFour) f :=
  ofReal_le_localEDistortion_of_forall fun _ hD ↦
    two_div_sqrt_three_le_of_isLocalEmbedding_starFour hD

/-- The 4-vertex star metric space `Metric.StarFour` with the treewidth-`3` complete graph `⊤`
admits no `⊤`-local isometry into any real inner product space `E`. -/
theorem not_isLocalIsometry_top_starFour
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : Metric.StarFour → E) :
    ¬ IsLocalIsometry (⊤ : SimpleGraph Metric.StarFour) f := fun hf ↦
  Metric.not_isBiLipschitzDistortion_one_starFour f
    ((isLocalEmbedding_top_iff_isBiLipschitzDistortion le_rfl).mp hf.isLocalEmbedding_one)

/-! ### 5. Graphs of Maximum Degree at Most 2 (Proposition 3.4) -/

/-- For any finite metric space `X`, any simple graph `G : SimpleGraph X` in which every vertex
has at most `2` neighbors, and any real normed space `V` with `2 ≤ Module.rank ℝ V`, there exists
a `G`-local isometry `f : X → V`. -/
theorem exists_localIsometry_of_ncard_neighborSet_le_two_of_two_le_rank
    {X V : Type*} [MetricSpace X] [Finite X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (hdim : 2 ≤ Module.rank ℝ V)
    (G : SimpleGraph X) (hdeg : ∀ v : X, (G.neighborSet v).ncard ≤ 2) :
    ∃ f : X → V, IsLocalIsometry G f :=
  exists_localIsometry_of_treewidth_le_two_of_two_le_rank hdim
    (treewidth_le_two_of_ncard_neighborSet_le_two G hdeg)

/-- For any finite metric space `X`, any simple graph `G : SimpleGraph X` in which every vertex
has at most `2` neighbors, and any two-dimensional real normed space `V`
(`Module.finrank ℝ V = 2`), there exists a `G`-local isometry `f : X → V`. -/
theorem exists_localIsometry_normedPlane_of_ncard_neighborSet_le_two
    {X V : Type*} [MetricSpace X] [Finite X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (hdim : Module.finrank ℝ V = 2)
    (G : SimpleGraph X) (hdeg : ∀ v : X, (G.neighborSet v).ncard ≤ 2) :
    ∃ f : X → V, IsLocalIsometry G f :=
  exists_localIsometry_normedPlane_of_treewidth_le_two hdim
    (treewidth_le_two_of_ncard_neighborSet_le_two G hdeg)

/-- For any finite metric space `X` and any simple graph `G : SimpleGraph X` in which every vertex
has at most `2` neighbors, there exists a `G`-local isometry `f : X → EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_localIsometry_euclideanPlane_of_ncard_neighborSet_le_two
    {X : Type*} [MetricSpace X] [Finite X]
    (G : SimpleGraph X) (hdeg : ∀ v : X, (G.neighborSet v).ncard ≤ 2) :
    ∃ f : X → EuclideanSpace ℝ (Fin 2), IsLocalIsometry G f :=
  exists_localIsometry_normedPlane_of_ncard_neighborSet_le_two
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) G hdeg

/-- Degree-bound specialization of
`exists_localIsometry_of_ncard_neighborSet_le_two_of_two_le_rank` for `∀ v, G.degree v ≤ 2`. -/
theorem exists_localIsometry_of_degree_le_two_of_two_le_rank
    {X V : Type*} [MetricSpace X] [Fintype X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (hdim : 2 ≤ Module.rank ℝ V)
    (G : SimpleGraph X) [DecidableRel G.Adj] (hdeg : ∀ v : X, G.degree v ≤ 2) :
    ∃ f : X → V, IsLocalIsometry G f :=
  exists_localIsometry_of_treewidth_le_two_of_two_le_rank hdim
    (treewidth_le_two_of_degree_le_two G hdeg)

/-- Finite-dimensional specialization of `exists_localIsometry_of_degree_le_two_of_two_le_rank`
under `2 ≤ Module.finrank ℝ V`. -/
theorem exists_localIsometry_of_degree_le_two_of_two_le_finrank
    {X V : Type*} [MetricSpace X] [Fintype X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (hdim : 2 ≤ Module.finrank ℝ V)
    (G : SimpleGraph X) [DecidableRel G.Adj] (hdeg : ∀ v : X, G.degree v ≤ 2) :
    ∃ f : X → V, IsLocalIsometry G f :=
  exists_localIsometry_of_treewidth_le_two_of_two_le_finrank hdim
    (treewidth_le_two_of_degree_le_two G hdeg)

/-- For any finite metric space `X`, any simple graph `G : SimpleGraph X` of maximum degree at
most `2`, and any two-dimensional real normed space `V` (`Module.finrank ℝ V = 2`), there exists a
`G`-local isometry `f : X → V`. -/
theorem exists_localIsometry_normedPlane_of_degree_le_two
    {X V : Type*} [MetricSpace X] [Fintype X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (hdim : Module.finrank ℝ V = 2)
    (G : SimpleGraph X) [DecidableRel G.Adj] (hdeg : ∀ v : X, G.degree v ≤ 2) :
    ∃ f : X → V, IsLocalIsometry G f :=
  exists_localIsometry_of_degree_le_two_of_two_le_finrank (by omega) G hdeg

/-- For any finite metric space `X` and any simple graph `G : SimpleGraph X` of maximum degree at
most `2`, there exists a `G`-local isometry `f : X → EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_localIsometry_euclideanPlane_of_degree_le_two
    {X : Type*} [MetricSpace X] [Fintype X]
    (G : SimpleGraph X) [DecidableRel G.Adj] (hdeg : ∀ v : X, G.degree v ≤ 2) :
    ∃ f : X → EuclideanSpace ℝ (Fin 2), IsLocalIsometry G f :=
  exists_localIsometry_normedPlane_of_degree_le_two
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) G hdeg

end Papers.arxiv_2608_15779

end
