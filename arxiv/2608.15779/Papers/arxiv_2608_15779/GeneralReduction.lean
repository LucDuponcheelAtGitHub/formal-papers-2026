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

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2608_15779.ReductionGraph

/-!
# Metric Realizations of the Degree-`3` Reduction in $\ell_\infty$ and $\ell_p$

This module completes Theorem 3.2 of Vishesh Jain and Duan Tu, *"On graphically local versions of
metric embeddings"* (`arXiv:2608.15779v1`), under standard Lean axioms, realizing
`ReductionVertex X` and `reductionGraph X` in $\ell_\infty$, finite-dimensional $\ell_p^d$ (`PiLp`)
and $\ell_2^d$ (`EuclideanSpace`), and sequence spaces $\ell_p(\mathbb{N})$ (`lp`) for $1 \le p$.

## Main declarations
- `Papers.arxiv_2608_15779.linftyEmbed`, `Papers.arxiv_2608_15779.linftyMetricSpace`,
  `Papers.arxiv_2608_15779.aspectRatio_linfty_reductionStep_le`,
  `Papers.arxiv_2608_15779.aspectRatio_linfty_reductionStep_le_log`,
  `Papers.arxiv_2608_15779.exists_degree_three_local_distortion_lower_bound`.
- `Papers.arxiv_2608_15779.lpAppendZero`, `Papers.arxiv_2608_15779.lpEmbed`,
  `Papers.arxiv_2608_15779.l2Embed`, `Papers.arxiv_2608_15779.lpMetricSpace`,
  `Papers.arxiv_2608_15779.aspectRatio_lp_reductionStep_le`,
  `Papers.arxiv_2608_15779.aspectRatio_lp_reductionStep_le_log`,
  `Papers.arxiv_2608_15779.exists_degree_three_lp_local_distortion_lower_bound`,
  `Papers.arxiv_2608_15779.exists_degree_three_euclidean_local_distortion_lower_bound`.
- `Papers.arxiv_2608_15779.lpShiftRight`, `Papers.arxiv_2608_15779.lpSeqEmbed`,
  `Papers.arxiv_2608_15779.lpSeqMetricSpace`,
  `Papers.arxiv_2608_15779.exists_degree_three_lpSeq_local_distortion_lower_bound`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2608.15779v1`): Definition 3.1 (lines 518–522) and Theorem 3.2
(lines 526–761).

## Formalization Notes

See `README.md#formalization-notes`:
1. `[Nontrivial X]` (`|X| ≥ 2`) is explicitly required because `Metric.aspectRatio X`
   (Definition 3.1, `main.tex:518–522`) requires at least two distinct points (matching `n ≥ 2` at
   `main.tex:546`).
2. The graph degree bound is stated as `degree ≤ 3`, matching `reductionGraph X` (which has
   maximum degree `2` at `|X| = 2` and attains degree `3` for `|X| ≥ 3`).
3. The parameter hypothesis `0 < δ ≤ 1` strictly generalizes `δ ∈ (0, 1 / 100)` in `main.tex:530`.
-/
public section
open scoped ENNReal
namespace Papers.arxiv_2608_15779

/-! ### 1. General Metric / $\ell_\infty$ Realization (Theorem 3.2) -/

section LinftyReduction

variable {X : Type*} [Fintype X]

/-- Tree-coordinate displacement vector in `Fin (2 * Fintype.card X - 1) → ℝ` at step scale `α`. -/
def treeCoord (α : ℝ) (k : Fin (2 * Fintype.card X - 1)) : Fin (2 * Fintype.card X - 1) → ℝ :=
  if k.val = 0 then 0 else Pi.single k α

theorem dist_treeCoord {α : ℝ} (hα : 0 ≤ α) (k₁ k₂ : Fin (2 * Fintype.card X - 1)) :
    dist (treeCoord α k₁) (treeCoord α k₂) = if k₁ = k₂ then 0 else α := by
  by_cases hk : k₁ = k₂
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    have hb : ∀ (k i : Fin (2 * Fintype.card X - 1)),
        0 ≤ treeCoord α k i ∧ treeCoord α k i ≤ α := fun k i ↦ by
      by_cases hk0 : k.val = 0 <;> by_cases hik : i = k <;> simp [treeCoord, hk0, hik, hα]
    refine le_antisymm ((dist_pi_le_iff hα).mpr fun i ↦ ?_) ?_
    · rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [(hb k₁ i).1, (hb k₂ i).2], by linarith [(hb k₁ i).2, (hb k₂ i).1]⟩
    · by_cases h1 : k₁.val = 0
      · have h2 : k₂.val ≠ 0 := fun h2 ↦ hk (Fin.ext (h1.trans h2.symm))
        simpa [treeCoord, h1, h2, abs_of_nonneg hα] using
          dist_le_pi_dist (treeCoord α k₁) (treeCoord α k₂) k₂
      · have hle := dist_le_pi_dist (treeCoord α k₁) (treeCoord α k₂) k₁
        by_cases h2 : k₂.val = 0 <;> simpa [treeCoord, h1, h2, hk, abs_of_nonneg hα] using hle

variable [MetricSpace X]

/-- The $\ell_\infty$ embedding of `ReductionVertex X` pairing `Metric.frechetEmbedding` on `base`
with `treeCoord α` on `node`. -/
def linftyEmbed (α : ℝ) (u : ReductionVertex X) :
    (X → ℝ) × (Fin (2 * Fintype.card X - 1) → ℝ) :=
  (Metric.frechetEmbedding X u.base, treeCoord α u.node)

theorem linftyEmbed_def (α : ℝ) (u : ReductionVertex X) :
    linftyEmbed α u = (Metric.frechetEmbedding X u.base, treeCoord α u.node) := by rfl

theorem dist_linftyEmbed {α : ℝ} (hα : 0 ≤ α) (u v : ReductionVertex X) :
    dist (linftyEmbed α u) (linftyEmbed α v) =
      max (dist u.base v.base) (if u.node = v.node then 0 else α) := by
  simp only [linftyEmbed, Prod.dist_eq, Metric.dist_frechetEmbedding, dist_treeCoord hα]

theorem linftyEmbed_injective {α : ℝ} (hα : 0 < α) :
    Function.Injective (linftyEmbed (X := X) α) := fun u v h ↦ by
  have hd : dist (linftyEmbed α u) (linftyEmbed α v) = 0 := by simp [h]
  rw [dist_linftyEmbed hα.le] at hd
  have hbase : u.base = v.base :=
    dist_eq_zero.mp (le_antisymm ((le_max_left _ _).trans_eq hd) dist_nonneg)
  have hnode_le : (if u.node = v.node then 0 else α) ≤ 0 := (le_max_right _ _).trans_eq hd
  refine ReductionVertex.ext hbase ?_
  by_contra hne; simp only [hne, ↓reduceIte] at hnode_le; linarith

/-- The $\ell_\infty$-induced metric space structure on `ReductionVertex X` (`0 < α`). -/
@[instance_reducible]
noncomputable def linftyMetricSpace {α : ℝ} (hα : 0 < α) : MetricSpace (ReductionVertex X) :=
  MetricSpace.induced (linftyEmbed α) (linftyEmbed_injective hα) inferInstance

theorem isometry_linftyEmbed {α : ℝ} (hα : 0 < α) :
    @Isometry (ReductionVertex X) ((X → ℝ) × (Fin (2 * Fintype.card X - 1) → ℝ))
      (linftyMetricSpace hα).toPseudoEMetricSpace inferInstance (linftyEmbed α) := by
  let _ : MetricSpace (ReductionVertex X) := linftyMetricSpace hα
  exact Isometry.of_dist_eq fun _ _ ↦ rfl

theorem dist_linfty_treeAdj_le {α : ℝ} (hα : 0 < α) {u v : ReductionVertex X}
    (h : treeAdj u v) : @dist (ReductionVertex X) (linftyMetricSpace hα).toDist u v ≤ α := by
  change dist (linftyEmbed α u) (linftyEmbed α v) ≤ α
  rw [dist_linftyEmbed hα.le, h.base_eq, dist_self, max_le_iff]
  refine ⟨hα.le, ?_⟩; split_ifs <;> linarith

theorem dist_linfty_leafVertex {α : ℝ} (hα : 0 < α) (x y : X) (j : Fin (Fintype.card X)) :
    @dist (ReductionVertex X) (linftyMetricSpace hα).toDist
      (leafVertex x j) (leafVertex y j) = dist x y := by
  change dist (linftyEmbed α (leafVertex x j)) (linftyEmbed α (leafVertex y j)) = dist x y
  rw [dist_linftyEmbed hα.le]; simp [dist_nonneg]

theorem dist_linfty_rootVertex [Nontrivial X] {α : ℝ} (hα : 0 < α) (x y : X) :
    @dist (ReductionVertex X) (linftyMetricSpace hα).toDist
      (rootVertex x) (rootVertex y) = dist x y := by
  change dist (linftyEmbed α (rootVertex x)) (linftyEmbed α (rootVertex y)) = dist x y
  rw [dist_linftyEmbed hα.le]; simp [dist_nonneg]

/-- Aspect ratio bounds for `ReductionVertex X` under `linftyMetricSpace` (`1 ≤ D`, `0 < δ ≤ 1`). -/
theorem aspectRatio_linfty_reductionStep_le [Nontrivial X] {D δ : ℝ} (hD : 1 ≤ D)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    let hα := reductionStep_pos (X := X) (zero_lt_one.trans_le hD) hδ₀
    @Metric.aspectRatio (ReductionVertex X) (linftyMetricSpace hα) _ ≤
      8 * Metric.aspectRatio X * D ^ 2 * (treeHeight X : ℝ) / δ ∧
    @Metric.aspectRatio (ReductionVertex X) (linftyMetricSpace hα) _ ≤
      16 * Metric.aspectRatio X * D ^ 2 * (Real.log (Fintype.card X) + 1) / δ := by
  intro hα
  have hα_le : reductionStep X D δ ≤ Metric.minPairDist X := by
    linarith [two_mul_reductionStep_le_minPairDist (X := X) hD hδ₁]
  let _ : MetricSpace (ReductionVertex X) := linftyMetricSpace hα
  have har_div : Metric.aspectRatio (ReductionVertex X) ≤
      Metric.maxPairDist X / reductionStep X D δ := by
    refine Metric.aspectRatio_le_of_bounds hα (fun u v huv ↦ ?_) (fun u v _ ↦ ?_)
    · change reductionStep X D δ ≤ dist (linftyEmbed _ u) (linftyEmbed _ v)
      rw [dist_linftyEmbed hα.le]
      by_cases hn : u.node = v.node
      · exact (hα_le.trans (Metric.minPairDist_le_dist
          fun hb ↦ huv (ReductionVertex.ext hb hn))).trans (le_max_left _ _)
      · simp [hn]
    · change dist (linftyEmbed _ u) (linftyEmbed _ v) ≤ Metric.maxPairDist X
      rw [dist_linftyEmbed hα.le, max_le_iff]
      refine ⟨Metric.dist_le_maxPairDist u.base v.base, ?_⟩
      split_ifs
      · exact Metric.maxPairDist_nonneg
      · exact hα_le.trans Metric.minPairDist_le_maxPairDist
  have hdiv : Metric.maxPairDist X / reductionStep X D δ =
      8 * Metric.aspectRatio X * D ^ 2 * (treeHeight X : ℝ) / δ := by
    rw [reductionStep_def, Metric.aspectRatio_def]
    have := (Metric.minPairDist_pos (X := X)).ne'
    have := hδ₀.ne'; have := (zero_lt_one.trans_le hD).ne'
    have := (by exact_mod_cast treeHeight_pos (X := X) : (0 : ℝ) < (treeHeight X : ℝ)).ne'
    field_simp
  have hfirst := har_div.trans_eq hdiv
  have hA : 0 ≤ Metric.aspectRatio X := Metric.aspectRatio_nonneg
  have hcoeff : 0 ≤ 8 * Metric.aspectRatio X * D ^ 2 := by positivity
  refine ⟨hfirst, hfirst.trans (div_le_div_of_nonneg_right ?_ hδ₀.le)⟩
  calc 8 * Metric.aspectRatio X * D ^ 2 * (treeHeight X : ℝ)
      ≤ 8 * Metric.aspectRatio X * D ^ 2 * (2 * (Real.log (Fintype.card X) + 1)) :=
        mul_le_mul_of_nonneg_left treeHeight_cast_le hcoeff
    _ = 16 * Metric.aspectRatio X * D ^ 2 * (Real.log (Fintype.card X) + 1) := by ring

/-- Pure-logarithmic aspect ratio bound `48 * Metric.aspectRatio X * D ^ 2 * Real.log |X| / δ`
for `ReductionVertex X` under `linftyMetricSpace` (`1 ≤ D`, `0 < δ ≤ 1`). -/
theorem aspectRatio_linfty_reductionStep_le_log [Nontrivial X] {D δ : ℝ} (hD : 1 ≤ D)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    let hα := reductionStep_pos (X := X) (zero_lt_one.trans_le hD) hδ₀
    @Metric.aspectRatio (ReductionVertex X) (linftyMetricSpace hα) _ ≤
      48 * Metric.aspectRatio X * D ^ 2 * Real.log (Fintype.card X) / δ := by
  intro hα
  have hA : 0 ≤ Metric.aspectRatio X := Metric.aspectRatio_nonneg
  have hcoeff : 0 ≤ 8 * Metric.aspectRatio X * D ^ 2 := by positivity
  refine (aspectRatio_linfty_reductionStep_le hD hδ₀ hδ₁).1.trans
    (div_le_div_of_nonneg_right ?_ hδ₀.le)
  calc 8 * Metric.aspectRatio X * D ^ 2 * (treeHeight X : ℝ)
      ≤ 8 * Metric.aspectRatio X * D ^ 2 * (6 * Real.log (Fintype.card X)) :=
        mul_le_mul_of_nonneg_left treeHeight_cast_le_six_mul_log hcoeff
    _ = 48 * Metric.aspectRatio X * D ^ 2 * Real.log (Fintype.card X) := by ring

/-- General degree-`3` reduction from global distortion on `X` to graphically local distortion on
`ReductionVertex X` (isometric to a subset of $\ell_\infty$) with aspect ratio at most
`48 * Metric.aspectRatio X * D ^ 2 * Real.log |X| / δ` and `G`-local distortion at least `D - δ`. -/
theorem exists_degree_three_local_distortion_lower_bound {Y : Type*} [PseudoMetricSpace Y]
    [Nontrivial X] {D δ : ℝ} (hD : 1 ≤ D) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hX_lb : ∀ (f : X → Y) (D₀ : ℝ), Metric.IsBiLipschitzDistortion D₀ f → D ≤ D₀) :
    ∃ (instZ : MetricSpace (ReductionVertex X))
      (ιZ : ReductionVertex X → (X → ℝ) × (Fin (2 * Fintype.card X - 1) → ℝ)),
      @Isometry (ReductionVertex X) ((X → ℝ) × (Fin (2 * Fintype.card X - 1) → ℝ))
        instZ.toPseudoEMetricSpace inferInstance ιZ ∧
      Fintype.card (ReductionVertex X) = Fintype.card X * (2 * Fintype.card X - 1) ∧
      Fintype.card (ReductionVertex X) ≤ 2 * Fintype.card X ^ 2 ∧
      @Metric.aspectRatio (ReductionVertex X) instZ _ ≤
        48 * Metric.aspectRatio X * D ^ 2 * Real.log (Fintype.card X) / δ ∧
      (∀ u : ReductionVertex X, (reductionGraph X).degree u ≤ 3) ∧
      (∀ (h : ReductionVertex X → Y) (D' : ℝ),
        @IsLocalEmbedding _ _ instZ.toPseudoMetricSpace _ (reductionGraph X) D' h → D - δ ≤ D') ∧
      (∀ h : ReductionVertex X → Y,
        ENNReal.ofReal (D - δ) ≤
          @localEDistortion _ _ instZ.toPseudoMetricSpace _ (reductionGraph X) h) := by
  have hα : 0 < reductionStep X D δ := reductionStep_pos (zero_lt_one.trans_le hD) hδ₀
  let instZ : MetricSpace (ReductionVertex X) := linftyMetricSpace hα
  refine ⟨instZ, linftyEmbed (reductionStep X D δ), isometry_linftyEmbed hα,
    card_reductionVertex X, card_reductionVertex_le X,
    aspectRatio_linfty_reductionStep_le_log hD hδ₀ hδ₁, degree_reductionGraph_le_three,
    fun h D' hloc ↦ sub_le_of_isLocalEmbedding_reductionGraph hD hδ₀ (by linarith)
      (fun _ _ htree ↦ dist_linfty_treeAdj_le hα htree) (dist_linfty_leafVertex hα) hX_lb hloc,
    ofReal_sub_le_localEDistortion_reductionGraph hD hδ₀ (by linarith)
      (fun _ _ htree ↦ dist_linfty_treeAdj_le hα htree) (dist_linfty_leafVertex hα) hX_lb⟩

end LinftyReduction

/-! ### 2. Normed Perturbation Core and Finite-Dimensional $\ell_p^d$ / $\ell_2^d$ Realizations -/

section NormedCore

variable {X : Type*} [MetricSpace X] [Fintype X]

private lemma dist_add_tree_bounds_of_ne {E : Type*} [NormedAddCommGroup E] {α : ℝ}
    (hα : 0 ≤ α) (hα_min : 2 * α ≤ Metric.minPairDist X)
    {block : X → E} (hblock_iso : Isometry block) {tree : Fin (2 * Fintype.card X - 1) → E}
    (htree_hi : ∀ k₁ k₂, ‖tree k₁ - tree k₂‖ ≤ α)
    (htree_lo : ∀ {k₁ k₂}, k₁ ≠ k₂ → α / 2 ≤ ‖tree k₁ - tree k₂‖)
    {u v : ReductionVertex X} (huv : u ≠ v) :
    α / 2 ≤ dist (block u.base + tree u.node) (block v.base + tree v.node) ∧
      dist (block u.base + tree u.node) (block v.base + tree v.node) ≤
        2 * Metric.maxPairDist X := by
  have hα_max : α ≤ Metric.maxPairDist X := by linarith [Metric.minPairDist_le_maxPairDist (X := X)]
  by_cases hbase : u.base = v.base
  · have hnode : u.node ≠ v.node := fun hn ↦ huv (ReductionVertex.ext hbase hn)
    rw [dist_eq_norm, hbase, add_sub_add_left_eq_sub]
    refine ⟨htree_lo hnode, ?_⟩
    have := htree_hi u.node v.node; have := Metric.maxPairDist_nonneg (X := X); linarith
  · have hbase_min : Metric.minPairDist X ≤ dist u.base v.base := Metric.minPairDist_le_dist hbase
    have hbase_max : dist u.base v.base ≤ Metric.maxPairDist X :=
      Metric.dist_le_maxPairDist u.base v.base
    have hb : ‖block u.base - block v.base‖ = dist u.base v.base := by
      rw [← dist_eq_norm, hblock_iso.dist_eq]
    have hv_sub' : ‖tree v.node - tree u.node‖ ≤ α := htree_hi v.node u.node
    have hdecomp : (block u.base + tree u.node) - (block v.base + tree v.node) =
        (block u.base - block v.base) - (tree v.node - tree u.node) := by abel
    rw [dist_eq_norm, hdecomp]
    have hrev := norm_sub_norm_le (block u.base - block v.base) (tree v.node - tree u.node)
    have htri := norm_sub_le (block u.base - block v.base) (tree v.node - tree u.node)
    rw [hb] at hrev htri; exact ⟨by linarith, by linarith⟩

private lemma aspectRatio_of_half_step_bounds [Nontrivial X]
    (instZ : MetricSpace (ReductionVertex X)) {D δ : ℝ} (hD : 1 ≤ D) (hδ₀ : 0 < δ)
    (hlo : ∀ u v : ReductionVertex X, u ≠ v →
      reductionStep X D δ / 2 ≤ @dist (ReductionVertex X) instZ.toDist u v)
    (hhi : ∀ u v : ReductionVertex X, u ≠ v →
      @dist (ReductionVertex X) instZ.toDist u v ≤ 2 * Metric.maxPairDist X) :
    @Metric.aspectRatio (ReductionVertex X) instZ _ ≤
      32 * Metric.aspectRatio X * D ^ 2 * (treeHeight X : ℝ) / δ ∧
    @Metric.aspectRatio (ReductionVertex X) instZ _ ≤
      64 * Metric.aspectRatio X * D ^ 2 * (Real.log (Fintype.card X) + 1) / δ ∧
    @Metric.aspectRatio (ReductionVertex X) instZ _ ≤
      192 * Metric.aspectRatio X * D ^ 2 * Real.log (Fintype.card X) / δ := by
  let _ : MetricSpace (ReductionVertex X) := instZ
  have hα : 0 < reductionStep X D δ := reductionStep_pos (zero_lt_one.trans_le hD) hδ₀
  have hdiv : 2 * Metric.maxPairDist X / (reductionStep X D δ / 2) =
      32 * Metric.aspectRatio X * D ^ 2 * (treeHeight X : ℝ) / δ := by
    rw [reductionStep_def, Metric.aspectRatio_def]
    have := (Metric.minPairDist_pos (X := X)).ne'
    have := hδ₀.ne'; have := (zero_lt_one.trans_le hD).ne'
    have := (by exact_mod_cast treeHeight_pos (X := X) : (0 : ℝ) < (treeHeight X : ℝ)).ne'
    field_simp; ring
  have hfirst := (Metric.aspectRatio_le_of_bounds (half_pos hα) hlo hhi).trans_eq hdiv
  have hA : 0 ≤ Metric.aspectRatio X := Metric.aspectRatio_nonneg
  have hcoeff : 0 ≤ 32 * Metric.aspectRatio X * D ^ 2 := by positivity
  refine ⟨hfirst, hfirst.trans (div_le_div_of_nonneg_right ?_ hδ₀.le),
    hfirst.trans (div_le_div_of_nonneg_right ?_ hδ₀.le)⟩
  · calc 32 * Metric.aspectRatio X * D ^ 2 * (treeHeight X : ℝ)
        ≤ 32 * Metric.aspectRatio X * D ^ 2 * (2 * (Real.log (Fintype.card X) + 1)) :=
          mul_le_mul_of_nonneg_left treeHeight_cast_le hcoeff
      _ = 64 * Metric.aspectRatio X * D ^ 2 * (Real.log (Fintype.card X) + 1) := by ring
  · calc 32 * Metric.aspectRatio X * D ^ 2 * (treeHeight X : ℝ)
        ≤ 32 * Metric.aspectRatio X * D ^ 2 * (6 * Real.log (Fintype.card X)) :=
          mul_le_mul_of_nonneg_left treeHeight_cast_le_six_mul_log hcoeff
      _ = 192 * Metric.aspectRatio X * D ^ 2 * Real.log (Fintype.card X) := by ring

end NormedCore

section LpReduction

/-- Block inclusion of `PiLp p (fun _ : Fin d ↦ ℝ)` into `PiLp p (fun _ : Fin (d + m) ↦ ℝ)`. -/
def lpAppendZero (p : ℝ≥0∞) {d m : ℕ} (w : PiLp p (fun _ : Fin d ↦ ℝ)) :
    PiLp p (fun _ : Fin (d + m) ↦ ℝ) :=
  WithLp.toLp p (Fin.append w.ofLp (0 : Fin m → ℝ))

@[simp] theorem lpAppendZero_ofLp_castAdd (p : ℝ≥0∞) {d m : ℕ}
    (w : PiLp p (fun _ : Fin d ↦ ℝ)) (i : Fin d) :
    (lpAppendZero p (m := m) w).ofLp (Fin.castAdd m i) = w.ofLp i := by simp [lpAppendZero]
@[simp] theorem lpAppendZero_ofLp_natAdd (p : ℝ≥0∞) {d m : ℕ}
    (w : PiLp p (fun _ : Fin d ↦ ℝ)) (k : Fin m) :
    (lpAppendZero p (m := m) w).ofLp (Fin.natAdd d k) = 0 := by simp [lpAppendZero]

theorem lpAppendZero_sub (p : ℝ≥0∞) {d m : ℕ} (w₁ w₂ : PiLp p (fun _ : Fin d ↦ ℝ)) :
    lpAppendZero p (m := m) w₁ - lpAppendZero p (m := m) w₂ =
      lpAppendZero p (m := m) (w₁ - w₂) := by
  ext j; refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) j <;> simp [lpAppendZero]

theorem norm_lpAppendZero (p : ℝ≥0∞) [Fact (1 ≤ p)] {d m : ℕ}
    (w : PiLp p (fun _ : Fin d ↦ ℝ)) : ‖lpAppendZero p (m := m) w‖ = ‖w‖ := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · refine le_antisymm ?_ ?_
    · rw [PiLp.norm_eq_ciSup]; refine Real.iSup_le (fun j ↦ ?_) (norm_nonneg w)
      exact Fin.addCases (fun i ↦ by simpa using PiLp.norm_apply_le w i)
        (fun _ ↦ by simp [norm_nonneg w]) j
    · rw [PiLp.norm_eq_ciSup]; exact Real.iSup_le (fun i ↦ by
        simpa using PiLp.norm_apply_le (lpAppendZero ⊤ (m := m) w) (Fin.castAdd m i))
        (norm_nonneg _)
  · have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
    rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]; congr 1; rw [Fin.sum_univ_add]
    have h0 : (∑ k : Fin m, ‖(lpAppendZero p (m := m) w).ofLp (Fin.natAdd d k)‖ ^ p.toReal) = 0 :=
      by simp [Real.zero_rpow hp_pos.ne']
    rw [h0, add_zero]; exact Finset.sum_congr rfl fun i _ ↦ by simp

theorem isometry_lpAppendZero (p : ℝ≥0∞) [Fact (1 ≤ p)] (d m : ℕ) :
    Isometry (lpAppendZero p (d := d) (m := m)) :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, lpAppendZero_sub, norm_lpAppendZero, ← dist_eq_norm]

variable {X : Type*} [Fintype X]

/-- Tree-node displacement vector in `PiLp p (fun _ : Fin (d + (2 * Fintype.card X - 1)) ↦ ℝ)` at
step scale `α`. -/
noncomputable def lpTreeVec (p : ℝ≥0∞) (d : ℕ) (α : ℝ)
    (k : Fin (2 * Fintype.card X - 1)) :
    PiLp p (fun _ : Fin (d + (2 * Fintype.card X - 1)) ↦ ℝ) :=
  if k.val = 0 then 0 else PiLp.single p (Fin.natAdd d k) (α / 2)

private lemma norm_lpTreeVec_sub_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (d : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (k₁ k₂ : Fin (2 * Fintype.card X - 1)) :
    ‖lpTreeVec p d α k₁ - lpTreeVec p d α k₂‖ ≤ α := by
  have hle : ∀ k : Fin (2 * Fintype.card X - 1), ‖lpTreeVec p d α k‖ ≤ α / 2 := fun k ↦ by
    dsimp [lpTreeVec]; split_ifs
    · simp; linarith
    · rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith [norm_sub_le (lpTreeVec p d α k₁) (lpTreeVec p d α k₂), hle k₁, hle k₂]

private lemma half_le_norm_lpTreeVec_sub_of_ne (p : ℝ≥0∞) [Fact (1 ≤ p)] (d : ℕ) {α : ℝ}
    (hα : 0 ≤ α) {k₁ k₂ : Fin (2 * Fintype.card X - 1)} (hk : k₁ ≠ k₂) :
    α / 2 ≤ ‖lpTreeVec p d α k₁ - lpTreeVec p d α k₂‖ := by
  by_cases h1 : k₁.val = 0
  · have h2 : k₂.val ≠ 0 := fun h2 ↦ hk (Fin.ext (h1.trans h2.symm))
    simp [lpTreeVec, h1, h2, abs_of_nonneg hα]
  · have hnat_ne : Fin.natAdd d k₁ ≠ Fin.natAdd d k₂ := fun h ↦
      hk (Fin.ext (by simpa [Fin.ext_iff] using h))
    by_cases h2 : k₂.val = 0
    · simp [lpTreeVec, h1, h2, abs_of_nonneg hα]
    · simpa [lpTreeVec, h1, h2, hnat_ne, abs_of_nonneg hα] using
        PiLp.norm_apply_le (lpTreeVec p d α k₁ - lpTreeVec p d α k₂) (Fin.natAdd d k₁)

/-- Finite-dimensional $\ell_p$ embedding `u ↦ lpAppendZero p (ι u.base) + lpTreeVec p d α u.node`
of `ReductionVertex X`. -/
noncomputable def lpEmbed (p : ℝ≥0∞) {d : ℕ} (α : ℝ)
    (ι : X → PiLp p (fun _ : Fin d ↦ ℝ)) (u : ReductionVertex X) :
    PiLp p (fun _ : Fin (d + (2 * Fintype.card X - 1)) ↦ ℝ) :=
  lpAppendZero p (ι u.base) + lpTreeVec p d α u.node

theorem lpEmbed_def (p : ℝ≥0∞) {d : ℕ} (α : ℝ)
    (ι : X → PiLp p (fun _ : Fin d ↦ ℝ)) (u : ReductionVertex X) :
    lpEmbed p α ι u = lpAppendZero p (ι u.base) + lpTreeVec p d α u.node := by rfl

/-- Euclidean $\ell_2$ specialization of `lpEmbed` (`p = 2`). -/
noncomputable abbrev l2Embed {d : ℕ} (α : ℝ)
    (ι : X → EuclideanSpace ℝ (Fin d)) (u : ReductionVertex X) :
    EuclideanSpace ℝ (Fin (d + (2 * Fintype.card X - 1))) := lpEmbed 2 α ι u

theorem dist_lpEmbed_le_of_base_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] {d : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (ι : X → PiLp p (fun _ : Fin d ↦ ℝ)) {u v : ReductionVertex X} (hbase : u.base = v.base) :
    dist (lpEmbed p α ι u) (lpEmbed p α ι v) ≤ α := by
  rw [dist_eq_norm, lpEmbed, lpEmbed, hbase, add_sub_add_left_eq_sub]
  exact norm_lpTreeVec_sub_le p d hα u.node v.node

theorem dist_lpEmbed_treeAdj_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {d : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (ι : X → PiLp p (fun _ : Fin d ↦ ℝ)) {u v : ReductionVertex X} (h : treeAdj u v) :
    dist (lpEmbed p α ι u) (lpEmbed p α ι v) ≤ α :=
  dist_lpEmbed_le_of_base_eq p hα ι h.base_eq

variable [MetricSpace X]

theorem dist_lpEmbed_of_node_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] {d : ℕ} (α : ℝ)
    {ι : X → PiLp p (fun _ : Fin d ↦ ℝ)} (hι : Isometry ι)
    {u v : ReductionVertex X} (hnode : u.node = v.node) :
    dist (lpEmbed p α ι u) (lpEmbed p α ι v) = dist u.base v.base := by
  rw [dist_eq_norm, lpEmbed, lpEmbed, hnode, add_sub_add_right_eq_sub, ← dist_eq_norm,
    (isometry_lpAppendZero p d _).dist_eq, hι.dist_eq]

theorem dist_lpEmbed_leafVertex (p : ℝ≥0∞) [Fact (1 ≤ p)] {d : ℕ} (α : ℝ)
    {ι : X → PiLp p (fun _ : Fin d ↦ ℝ)} (hι : Isometry ι) (x y : X) (j : Fin (Fintype.card X)) :
    dist (lpEmbed p α ι (leafVertex x j)) (lpEmbed p α ι (leafVertex y j)) = dist x y :=
  (dist_lpEmbed_of_node_eq p α hι (by simp)).trans (by simp)

theorem dist_lpEmbed_bounds_of_ne (p : ℝ≥0∞) [Fact (1 ≤ p)] {d : ℕ} {α : ℝ}
    (hα : 0 ≤ α) (hα_min : 2 * α ≤ Metric.minPairDist X)
    {ι : X → PiLp p (fun _ : Fin d ↦ ℝ)} (hι : Isometry ι) {u v : ReductionVertex X} (huv : u ≠ v) :
    α / 2 ≤ dist (lpEmbed p α ι u) (lpEmbed p α ι v) ∧
      dist (lpEmbed p α ι u) (lpEmbed p α ι v) ≤ 2 * Metric.maxPairDist X :=
  dist_add_tree_bounds_of_ne hα hα_min ((isometry_lpAppendZero p d _).comp hι)
    (norm_lpTreeVec_sub_le p d hα) (half_le_norm_lpTreeVec_sub_of_ne p d hα) huv

private lemma lpEmbed_injective (p : ℝ≥0∞) [Fact (1 ≤ p)] {d : ℕ} {α : ℝ}
    (hα : 0 < α) (hα_min : 2 * α ≤ Metric.minPairDist X)
    {ι : X → PiLp p (fun _ : Fin d ↦ ℝ)} (hι : Isometry ι) : Function.Injective (lpEmbed p α ι) :=
  fun _ _ h ↦ by
    by_contra huv; have hlo := (dist_lpEmbed_bounds_of_ne p hα.le hα_min hι huv).1
    rw [h, dist_self] at hlo; linarith

/-- The finite-dimensional $\ell_p$-induced metric space structure on `ReductionVertex X`. -/
@[instance_reducible]
noncomputable def lpMetricSpace (p : ℝ≥0∞) [Fact (1 ≤ p)] {d : ℕ} {α : ℝ}
    (hα : 0 < α) (hα_min : 2 * α ≤ Metric.minPairDist X)
    {ι : X → PiLp p (fun _ : Fin d ↦ ℝ)} (hι : Isometry ι) : MetricSpace (ReductionVertex X) :=
  MetricSpace.induced (lpEmbed p α ι) (lpEmbed_injective p hα hα_min hι) inferInstance

theorem isometry_lpEmbed (p : ℝ≥0∞) [Fact (1 ≤ p)] {d : ℕ} {α : ℝ}
    (hα : 0 < α) (hα_min : 2 * α ≤ Metric.minPairDist X)
    {ι : X → PiLp p (fun _ : Fin d ↦ ℝ)} (hι : Isometry ι) :
    @Isometry (ReductionVertex X) (PiLp p (fun _ : Fin (d + (2 * Fintype.card X - 1)) ↦ ℝ))
      (lpMetricSpace p hα hα_min hι).toPseudoEMetricSpace inferInstance (lpEmbed p α ι) := by
  let _ : MetricSpace (ReductionVertex X) := lpMetricSpace p hα hα_min hι
  exact Isometry.of_dist_eq fun _ _ ↦ rfl

/-- Aspect ratio bounds for `ReductionVertex X` under `lpMetricSpace` (`1 ≤ D`, `0 < δ ≤ 1`). -/
theorem aspectRatio_lp_reductionStep_le [Nontrivial X] (p : ℝ≥0∞) [Fact (1 ≤ p)] {d : ℕ}
    {D δ : ℝ} (hD : 1 ≤ D) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {ι : X → PiLp p (fun _ : Fin d ↦ ℝ)} (hι : Isometry ι) :
    let hα := reductionStep_pos (X := X) (zero_lt_one.trans_le hD) hδ₀
    let hα_min := two_mul_reductionStep_le_minPairDist (X := X) hD hδ₁
    @Metric.aspectRatio (ReductionVertex X) (lpMetricSpace p hα hα_min hι) _ ≤
      32 * Metric.aspectRatio X * D ^ 2 * (treeHeight X : ℝ) / δ ∧
    @Metric.aspectRatio (ReductionVertex X) (lpMetricSpace p hα hα_min hι) _ ≤
      64 * Metric.aspectRatio X * D ^ 2 * (Real.log (Fintype.card X) + 1) / δ := by
  intro hα hα_min
  have h := aspectRatio_of_half_step_bounds (lpMetricSpace p hα hα_min hι) hD hδ₀
    (fun _ _ huv ↦ (dist_lpEmbed_bounds_of_ne p hα.le hα_min hι huv).1)
    (fun _ _ huv ↦ (dist_lpEmbed_bounds_of_ne p hα.le hα_min hι huv).2)
  exact ⟨h.1, h.2.1⟩

/-- Pure-logarithmic aspect ratio bound `192 * Metric.aspectRatio X * D ^ 2 * Real.log |X| / δ`
for `ReductionVertex X` under `lpMetricSpace` (`1 ≤ D`, `0 < δ ≤ 1`). -/
theorem aspectRatio_lp_reductionStep_le_log [Nontrivial X] (p : ℝ≥0∞) [Fact (1 ≤ p)] {d : ℕ}
    {D δ : ℝ} (hD : 1 ≤ D) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {ι : X → PiLp p (fun _ : Fin d ↦ ℝ)} (hι : Isometry ι) :
    let hα := reductionStep_pos (X := X) (zero_lt_one.trans_le hD) hδ₀
    let hα_min := two_mul_reductionStep_le_minPairDist (X := X) hD hδ₁
    @Metric.aspectRatio (ReductionVertex X) (lpMetricSpace p hα hα_min hι) _ ≤
      192 * Metric.aspectRatio X * D ^ 2 * Real.log (Fintype.card X) / δ := by
  intro hα hα_min; exact (aspectRatio_of_half_step_bounds (lpMetricSpace p hα hα_min hι) hD hδ₀
    (fun _ _ huv ↦ (dist_lpEmbed_bounds_of_ne p hα.le hα_min hι huv).1)
    (fun _ _ huv ↦ (dist_lpEmbed_bounds_of_ne p hα.le hα_min hι huv).2)).2.2

/-- Finite-dimensional $\ell_p^d$ degree-`3` reduction into
`PiLp p (fun _ : Fin (d + (2 * |X| - 1)) ↦ ℝ)` with aspect ratio at most
`192 * Metric.aspectRatio X * D ^ 2 * Real.log |X| / δ` and local distortion at least `D - δ`. -/
theorem exists_degree_three_lp_local_distortion_lower_bound {Y : Type*} [PseudoMetricSpace Y]
    [Nontrivial X] (p : ℝ≥0∞) [Fact (1 ≤ p)] {d : ℕ} {ι : X → PiLp p (fun _ : Fin d ↦ ℝ)}
    (hι : Isometry ι) {D δ : ℝ} (hD : 1 ≤ D) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hX_lb : ∀ (f : X → Y) (D₀ : ℝ), Metric.IsBiLipschitzDistortion D₀ f → D ≤ D₀) :
    ∃ (instZ : MetricSpace (ReductionVertex X))
      (ιZ : ReductionVertex X → PiLp p (fun _ : Fin (d + (2 * Fintype.card X - 1)) ↦ ℝ)),
      @Isometry _ _ instZ.toPseudoEMetricSpace inferInstance ιZ ∧
      Fintype.card (ReductionVertex X) = Fintype.card X * (2 * Fintype.card X - 1) ∧
      Fintype.card (ReductionVertex X) ≤ 2 * Fintype.card X ^ 2 ∧
      @Metric.aspectRatio (ReductionVertex X) instZ _ ≤
        192 * Metric.aspectRatio X * D ^ 2 * Real.log (Fintype.card X) / δ ∧
      (∀ u : ReductionVertex X, (reductionGraph X).degree u ≤ 3) ∧
      (∀ (h : ReductionVertex X → Y) (D' : ℝ),
        @IsLocalEmbedding _ _ instZ.toPseudoMetricSpace _ (reductionGraph X) D' h → D - δ ≤ D') ∧
      (∀ h : ReductionVertex X → Y, ENNReal.ofReal (D - δ) ≤
        @localEDistortion _ _ instZ.toPseudoMetricSpace _ (reductionGraph X) h) := by
  have hα : 0 < reductionStep X D δ := reductionStep_pos (zero_lt_one.trans_le hD) hδ₀
  have hα_min : 2 * reductionStep X D δ ≤ Metric.minPairDist X :=
    two_mul_reductionStep_le_minPairDist hD hδ₁
  let instZ : MetricSpace (ReductionVertex X) := lpMetricSpace p hα hα_min hι
  refine ⟨instZ, lpEmbed p (reductionStep X D δ) ι,
    isometry_lpEmbed p hα hα_min hι, card_reductionVertex X, card_reductionVertex_le X,
    aspectRatio_lp_reductionStep_le_log p hD hδ₀ hδ₁ hι, degree_reductionGraph_le_three,
    fun h D' hloc ↦ sub_le_of_isLocalEmbedding_reductionGraph hD hδ₀ (by linarith)
      (fun _ _ ↦ dist_lpEmbed_treeAdj_le p hα.le ι) (dist_lpEmbed_leafVertex p _ hι) hX_lb hloc,
    ofReal_sub_le_localEDistortion_reductionGraph hD hδ₀ (by linarith)
      (fun _ _ ↦ dist_lpEmbed_treeAdj_le p hα.le ι) (dist_lpEmbed_leafVertex p _ hι) hX_lb⟩

/-- Euclidean $\ell_2^d$ specialization of `exists_degree_three_lp_local_distortion_lower_bound`. -/
theorem exists_degree_three_euclidean_local_distortion_lower_bound {Y : Type*} [PseudoMetricSpace Y]
    [Nontrivial X] {d : ℕ} {ι : X → EuclideanSpace ℝ (Fin d)} (hι : Isometry ι)
    {D δ : ℝ} (hD : 1 ≤ D) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hX_lb : ∀ (f : X → Y) (D₀ : ℝ), Metric.IsBiLipschitzDistortion D₀ f → D ≤ D₀) :
    ∃ (instZ : MetricSpace (ReductionVertex X))
      (ιZ : ReductionVertex X → EuclideanSpace ℝ (Fin (d + (2 * Fintype.card X - 1)))),
      @Isometry _ _ instZ.toPseudoEMetricSpace inferInstance ιZ ∧
      Fintype.card (ReductionVertex X) = Fintype.card X * (2 * Fintype.card X - 1) ∧
      Fintype.card (ReductionVertex X) ≤ 2 * Fintype.card X ^ 2 ∧
      @Metric.aspectRatio (ReductionVertex X) instZ _ ≤
        192 * Metric.aspectRatio X * D ^ 2 * Real.log (Fintype.card X) / δ ∧
      (∀ u : ReductionVertex X, (reductionGraph X).degree u ≤ 3) ∧
      (∀ (h : ReductionVertex X → Y) (D' : ℝ),
        @IsLocalEmbedding _ _ instZ.toPseudoMetricSpace _ (reductionGraph X) D' h → D - δ ≤ D') ∧
      (∀ h : ReductionVertex X → Y, ENNReal.ofReal (D - δ) ≤
        @localEDistortion _ _ instZ.toPseudoMetricSpace _ (reductionGraph X) h) := by
  obtain ⟨instZ, ιZ, hιZ, hcard, hcard_le, har, hdeg, hloc, he⟩ :=
    exists_degree_three_lp_local_distortion_lower_bound 2 hι hD hδ₀ hδ₁ hX_lb
  exact ⟨instZ, ιZ, hιZ, hcard, hcard_le, har, hdeg, hloc, he⟩

end LpReduction

/-! ### 3. Sequence-Space $\ell_p(\mathbb{N})$ Realization (`lp (fun _ : ℕ ↦ ℝ) p`) -/

section LpSeqReduction

private def lpShiftRightFun (m : ℕ) (w : ℕ → ℝ) (j : ℕ) : ℝ := if j < m then 0 else w (j - m)

private lemma sum_rpow_lpShiftRightFun_le {p : ℝ≥0∞} (hp_pos : 0 < p.toReal) (m : ℕ)
    (w : lp (fun _ : ℕ ↦ ℝ) p) (s : Finset ℕ) :
    ∑ j ∈ s, ‖lpShiftRightFun m w j‖ ^ p.toReal ≤ ‖w‖ ^ p.toReal := by
  let t : Finset ℕ := s.image (· - m)
  have hsub : ∑ j ∈ s, ‖lpShiftRightFun m w j‖ ^ p.toReal ≤
      ∑ j ∈ t.image (· + m), ‖lpShiftRightFun m w j‖ ^ p.toReal := by
    rw [← Finset.sum_filter_add_sum_filter_not s (· < m)]
    have h0 : ∑ j ∈ s.filter (· < m), ‖lpShiftRightFun m w j‖ ^ p.toReal = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp [lpShiftRightFun, (Finset.mem_filter.mp hj).2, Real.zero_rpow hp_pos.ne']
    rw [h0, zero_add]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ Finset.mem_image.mpr
      ⟨j - m, Finset.mem_image_of_mem _ (Finset.mem_filter.mp hj).1,
        by have := (Finset.mem_filter.mp hj).2; omega⟩) fun _ _ _ ↦ by positivity
  have himg : ∑ j ∈ t.image (· + m), ‖lpShiftRightFun m w j‖ ^ p.toReal =
      ∑ i ∈ t, ‖w i‖ ^ p.toReal := by
    rw [Finset.sum_image fun a _ b _ hab ↦ by omega]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have hlt : ¬ (i + m < m) := by omega
      simp [lpShiftRightFun, hlt]
  exact hsub.trans (himg.trans_le (lp.sum_rpow_le_norm_rpow hp_pos w t))

private lemma memℓp_lpShiftRightFun (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ)
    (w : lp (fun _ : ℕ ↦ ℝ) p) : Memℓp (lpShiftRightFun m w) p := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · refine memℓp_infty ⟨‖w‖, ?_⟩; rintro _ ⟨j, rfl⟩; dsimp [lpShiftRightFun]; split_ifs
    · simp [norm_nonneg w]
    · exact lp.norm_apply_le_norm ENNReal.top_ne_zero w (j - m)
  · exact memℓp_gen' (sum_rpow_lpShiftRightFun_le
      (ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top) m w)

/-- Right-shift inclusion on `lp (fun _ : ℕ ↦ ℝ) p` (`1 ≤ p`), placing `0` in the first `m`
coordinates and shifting `w` to coordinates `m, m + 1, …`. -/
def lpShiftRight (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) (w : lp (fun _ : ℕ ↦ ℝ) p) :
    lp (fun _ : ℕ ↦ ℝ) p := ⟨lpShiftRightFun m w, memℓp_lpShiftRightFun p m w⟩

@[simp] theorem lpShiftRight_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ)
    (w : lp (fun _ : ℕ ↦ ℝ) p) (j : ℕ) :
    lpShiftRight p m w j = if j < m then 0 else w (j - m) := by rfl

theorem lpShiftRight_sub (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) (w₁ w₂ : lp (fun _ : ℕ ↦ ℝ) p) :
    lpShiftRight p m w₁ - lpShiftRight p m w₂ = lpShiftRight p m (w₁ - w₂) := by
  apply lp.ext; funext j
  simp only [lp.coeFn_sub, Pi.sub_apply, lpShiftRight_apply]; split_ifs <;> simp

theorem norm_lpShiftRight (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) (w : lp (fun _ : ℕ ↦ ℝ) p) :
    ‖lpShiftRight p m w‖ = ‖w‖ := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · refine le_antisymm (lp.norm_le_of_forall_le (norm_nonneg w) fun j ↦ ?_)
      (lp.norm_le_of_forall_le (norm_nonneg _) fun i ↦ ?_)
    · rw [lpShiftRight_apply]; split_ifs
      · simp [norm_nonneg w]
      · exact lp.norm_apply_le_norm ENNReal.top_ne_zero w (j - m)
    · have hlt : ¬ (i + m < m) := by omega
      simpa [lpShiftRight_apply, hlt] using
        lp.norm_apply_le_norm ENNReal.top_ne_zero (lpShiftRight ⊤ m w) (i + m)
  · have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
    refine le_antisymm
      (lp.norm_le_of_forall_sum_le hp_pos (norm_nonneg w) (sum_rpow_lpShiftRightFun_le hp_pos m w))
      (lp.norm_le_of_forall_sum_le hp_pos (norm_nonneg _) fun s ↦ ?_)
    have heq : ∑ i ∈ s, ‖w i‖ ^ p.toReal =
        ∑ j ∈ s.image (· + m), ‖lpShiftRight p m w j‖ ^ p.toReal := by
      rw [Finset.sum_image fun a _ b _ hab ↦ by omega]
      exact Finset.sum_congr rfl fun i _ ↦ by
        have hlt : ¬ (i + m < m) := by omega
        simp [lpShiftRight_apply, hlt]
    exact heq.trans_le (lp.sum_rpow_le_norm_rpow hp_pos (lpShiftRight p m w) _)

theorem isometry_lpShiftRight (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) : Isometry (lpShiftRight p m) :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, lpShiftRight_sub, norm_lpShiftRight, ← dist_eq_norm]

variable {X : Type*} [Fintype X]

/-- Tree-node displacement vector in the first `2 * Fintype.card X - 1` coordinates of
`lp (fun _ : ℕ ↦ ℝ) p` at step scale `α`. -/
noncomputable def lpSeqTreeVec (p : ℝ≥0∞) (α : ℝ)
    (k : Fin (2 * Fintype.card X - 1)) : lp (fun _ : ℕ ↦ ℝ) p :=
  if k.val = 0 then 0 else lp.single p k.val (α / 2)

private lemma norm_lpSeqTreeVec_sub_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {α : ℝ} (hα : 0 ≤ α)
    (k₁ k₂ : Fin (2 * Fintype.card X - 1)) :
    ‖lpSeqTreeVec p α k₁ - lpSeqTreeVec p α k₂‖ ≤ α := by
  have hp_pos : 0 < p := zero_lt_one.trans_le Fact.out
  have hle : ∀ k : Fin (2 * Fintype.card X - 1), ‖lpSeqTreeVec p α k‖ ≤ α / 2 := fun k ↦ by
    dsimp [lpSeqTreeVec]; split_ifs
    · simp; linarith
    · rw [lp.norm_single hp_pos, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith [norm_sub_le (lpSeqTreeVec p α k₁) (lpSeqTreeVec p α k₂), hle k₁, hle k₂]

private lemma half_le_norm_lpSeqTreeVec_sub_of_ne (p : ℝ≥0∞) [Fact (1 ≤ p)] {α : ℝ} (hα : 0 ≤ α)
    {k₁ k₂ : Fin (2 * Fintype.card X - 1)} (hk : k₁ ≠ k₂) :
    α / 2 ≤ ‖lpSeqTreeVec p α k₁ - lpSeqTreeVec p α k₂‖ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le Fact.out
  by_cases h1 : k₁.val = 0
  · have h2 : k₂.val ≠ 0 := fun h2 ↦ hk (Fin.ext (h1.trans h2.symm))
    simp [lpSeqTreeVec, h1, h2, lp.norm_single hp_pos, abs_of_nonneg hα]
  · by_cases h2 : k₂.val = 0
    · simp [lpSeqTreeVec, h1, h2, lp.norm_single hp_pos, abs_of_nonneg hα]
    · simpa [lpSeqTreeVec, h1, h2, lp.single_apply, Fin.val_ne_of_ne hk, abs_of_nonneg hα] using
        lp.norm_apply_le_norm hp_pos.ne' (lpSeqTreeVec p α k₁ - lpSeqTreeVec p α k₂) k₁.val

/-- Sequence-space $\ell_p(\mathbb{N})$ embedding of `ReductionVertex X`. -/
noncomputable def lpSeqEmbed (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : ℝ)
    (ι : X → lp (fun _ : ℕ ↦ ℝ) p) (u : ReductionVertex X) : lp (fun _ : ℕ ↦ ℝ) p :=
  lpShiftRight p (2 * Fintype.card X - 1) (ι u.base) + lpSeqTreeVec p α u.node

theorem lpSeqEmbed_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : ℝ)
    (ι : X → lp (fun _ : ℕ ↦ ℝ) p) (u : ReductionVertex X) :
    lpSeqEmbed p α ι u =
      lpShiftRight p (2 * Fintype.card X - 1) (ι u.base) + lpSeqTreeVec p α u.node := by rfl

variable [MetricSpace X]

private lemma lpSeqEmbed_injective (p : ℝ≥0∞) [Fact (1 ≤ p)] {α : ℝ}
    (hα : 0 < α) (hα_min : 2 * α ≤ Metric.minPairDist X)
    {ι : X → lp (fun _ : ℕ ↦ ℝ) p} (hι : Isometry ι) :
    Function.Injective (lpSeqEmbed p α ι) := fun _ _ h ↦ by
  by_contra huv
  have hlo := (dist_add_tree_bounds_of_ne hα.le hα_min
    ((isometry_lpShiftRight p (2 * Fintype.card X - 1)).comp hι)
    (norm_lpSeqTreeVec_sub_le p hα.le) (half_le_norm_lpSeqTreeVec_sub_of_ne p hα.le) huv).1
  change α / 2 ≤ dist (lpSeqEmbed p α ι _) (lpSeqEmbed p α ι _) at hlo
  rw [h, dist_self] at hlo; linarith

/-- The $\ell_p(\mathbb{N})$-induced metric space structure on `ReductionVertex X`. -/
@[instance_reducible]
noncomputable def lpSeqMetricSpace (p : ℝ≥0∞) [Fact (1 ≤ p)] {α : ℝ}
    (hα : 0 < α) (hα_min : 2 * α ≤ Metric.minPairDist X)
    {ι : X → lp (fun _ : ℕ ↦ ℝ) p} (hι : Isometry ι) : MetricSpace (ReductionVertex X) :=
  MetricSpace.induced (lpSeqEmbed p α ι) (lpSeqEmbed_injective p hα hα_min hι) inferInstance

theorem isometry_lpSeqEmbed (p : ℝ≥0∞) [Fact (1 ≤ p)] {α : ℝ}
    (hα : 0 < α) (hα_min : 2 * α ≤ Metric.minPairDist X)
    {ι : X → lp (fun _ : ℕ ↦ ℝ) p} (hι : Isometry ι) :
    @Isometry (ReductionVertex X) (lp (fun _ : ℕ ↦ ℝ) p)
      (lpSeqMetricSpace p hα hα_min hι).toPseudoEMetricSpace inferInstance (lpSeqEmbed p α ι) := by
  let _ : MetricSpace (ReductionVertex X) := lpSeqMetricSpace p hα hα_min hι
  exact Isometry.of_dist_eq fun _ _ ↦ rfl

/-- Sequence-space $\ell_p(\mathbb{N})$ degree-`3` reduction into `lp (fun _ : ℕ ↦ ℝ) p` with
aspect ratio at most `192 * Metric.aspectRatio X * D ^ 2 * Real.log |X| / δ` and local distortion
at least `D - δ`. -/
theorem exists_degree_three_lpSeq_local_distortion_lower_bound {Y : Type*} [PseudoMetricSpace Y]
    [Nontrivial X] (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : X → lp (fun _ : ℕ ↦ ℝ) p} (hι : Isometry ι)
    {D δ : ℝ} (hD : 1 ≤ D) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hX_lb : ∀ (f : X → Y) (D₀ : ℝ), Metric.IsBiLipschitzDistortion D₀ f → D ≤ D₀) :
    ∃ (instZ : MetricSpace (ReductionVertex X)) (ιZ : ReductionVertex X → lp (fun _ : ℕ ↦ ℝ) p),
      @Isometry _ _ instZ.toPseudoEMetricSpace inferInstance ιZ ∧
      Fintype.card (ReductionVertex X) = Fintype.card X * (2 * Fintype.card X - 1) ∧
      Fintype.card (ReductionVertex X) ≤ 2 * Fintype.card X ^ 2 ∧
      @Metric.aspectRatio (ReductionVertex X) instZ _ ≤
        192 * Metric.aspectRatio X * D ^ 2 * Real.log (Fintype.card X) / δ ∧
      (∀ u : ReductionVertex X, (reductionGraph X).degree u ≤ 3) ∧
      (∀ (h : ReductionVertex X → Y) (D' : ℝ),
        @IsLocalEmbedding _ _ instZ.toPseudoMetricSpace _ (reductionGraph X) D' h → D - δ ≤ D') ∧
      (∀ h : ReductionVertex X → Y, ENNReal.ofReal (D - δ) ≤
        @localEDistortion _ _ instZ.toPseudoMetricSpace _ (reductionGraph X) h) := by
  have hα : 0 < reductionStep X D δ := reductionStep_pos (zero_lt_one.trans_le hD) hδ₀
  have hα_min : 2 * reductionStep X D δ ≤ Metric.minPairDist X :=
    two_mul_reductionStep_le_minPairDist hD hδ₁
  let instZ : MetricSpace (ReductionVertex X) := lpSeqMetricSpace p hα hα_min hι
  have hblock := (isometry_lpShiftRight p (2 * Fintype.card X - 1)).comp hι
  have har := aspectRatio_of_half_step_bounds instZ hD hδ₀
    (fun _ _ huv ↦ (dist_add_tree_bounds_of_ne hα.le hα_min hblock
      (norm_lpSeqTreeVec_sub_le p hα.le) (half_le_norm_lpSeqTreeVec_sub_of_ne p hα.le) huv).1)
    (fun _ _ huv ↦ (dist_add_tree_bounds_of_ne hα.le hα_min hblock
      (norm_lpSeqTreeVec_sub_le p hα.le) (half_le_norm_lpSeqTreeVec_sub_of_ne p hα.le) huv).2)
  have htree_le : ∀ ⦃u v : ReductionVertex X⦄, treeAdj u v →
      @dist (ReductionVertex X) instZ.toDist u v ≤ reductionStep X D δ := fun u v htree ↦ by
    change dist (lpSeqEmbed p _ ι u) (lpSeqEmbed p _ ι v) ≤ reductionStep X D δ
    rw [dist_eq_norm, lpSeqEmbed, lpSeqEmbed, htree.base_eq, add_sub_add_left_eq_sub]
    exact norm_lpSeqTreeVec_sub_le p hα.le u.node v.node
  have hleaf_eq : ∀ (x y : X) (j : Fin (Fintype.card X)),
      @dist (ReductionVertex X) instZ.toDist (leafVertex x j) (leafVertex y j) = dist x y :=
    fun x y j ↦ by
      change dist (lpSeqEmbed p _ ι (leafVertex x j)) (lpSeqEmbed p _ ι (leafVertex y j)) = dist x y
      rw [dist_eq_norm, lpSeqEmbed, lpSeqEmbed, node_leafVertex, node_leafVertex,
        add_sub_add_right_eq_sub, ← dist_eq_norm, base_leafVertex, base_leafVertex,
        (isometry_lpShiftRight p _).dist_eq, hι.dist_eq]
  refine ⟨instZ, lpSeqEmbed p (reductionStep X D δ) ι, isometry_lpSeqEmbed p hα hα_min hι,
    card_reductionVertex X, card_reductionVertex_le X, har.2.2, degree_reductionGraph_le_three,
    fun h D' hloc ↦ sub_le_of_isLocalEmbedding_reductionGraph hD hδ₀ (by linarith)
      htree_le hleaf_eq hX_lb hloc,
    ofReal_sub_le_localEDistortion_reductionGraph hD hδ₀ (by linarith) htree_le hleaf_eq hX_lb⟩

end LpSeqReduction

end Papers.arxiv_2608_15779

end
