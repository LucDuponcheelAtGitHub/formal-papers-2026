module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chandra, "Some topological
   properties and bi-Lipschitz equivalence of graph-directed attractors", arXiv:2605.19097,
   https://arxiv.org/abs/2605.19097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.CantorSet
public import Papers.arxiv_2605_19097.Basic

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Set.Countable
import Papers.arxiv_2605_19097.Separation
import TauCeti.Analysis.Normed.Module.FilledHull

/-! # Concrete Counterexamples for Statement Discrepancies (`arXiv:2605.19097v2`)

Concrete counterexamples on `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 1)` for Lemma 1.3
(`lemma_1_2_counterexample`), Theorem 2.1(i)–(ii) (`theorem_2_1_i_counterexample`,
`theorem_2_1_ii_counterexample`), and Theorem 2.4 (`theorem_2_4_counterexample`) of Subhash Chandra
(`arXiv:2605.19097v2`). -/

public section

open Dynamics Function Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_19097

/-! ### Planar Coordinates, Homotheties, and Axis-Aligned Rectangles -/

/-- Continuous linear equivalence identifying `EuclideanSpace ℝ (Fin 2)` with `ℝ × ℝ`. -/
noncomputable def planarProdEquiv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  planarIsometry.toContinuousLinearEquiv.trans Complex.equivRealProdCLM
@[simp] theorem planarProdEquiv_apply (p : EuclideanSpace ℝ (Fin 2)) :
    planarProdEquiv p = (p.ofLp 0, p.ofLp 1) := by
  change Complex.equivRealProdCLM (planarEquiv p) = _; rw [planarEquiv_apply]; ext <;> simp

/-- Point `(x, y)` in `EuclideanSpace ℝ (Fin 2)` constructed via `planarIsometry`. -/
noncomputable def gdPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarIsometry.symm ((x : ℂ) + (y : ℂ) * Complex.I)
@[simp] theorem gdPt_ofLp_zero (x y : ℝ) : (gdPt x y).ofLp 0 = x := by
  change planarEquiv.symm ((x : ℂ) + (y : ℂ) * Complex.I) 0 = x; simp
@[simp] theorem gdPt_ofLp_one (x y : ℝ) : (gdPt x y).ofLp 1 = y := by
  change planarEquiv.symm ((x : ℂ) + (y : ℂ) * Complex.I) 1 = y; simp
private theorem ext_fin2 {p q : EuclideanSpace ℝ (Fin 2)}
    (h0 : p.ofLp 0 = q.ofLp 0) (h1 : p.ofLp 1 = q.ofLp 1) : p = q := by
  ext i; fin_cases i <;> assumption
private theorem dist_sq_fin2 (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p.ofLp 0 - q.ofLp 0) ^ 2 + (p.ofLp 1 - q.ofLp 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]
private theorem isometry_planarXAxis : Isometry fun t : ℝ ↦ gdPt t 0 :=
  planarIsometry.symm.isometry.comp (by
    simpa using (Complex.isometry_ofReal : Isometry fun t : ℝ ↦ (t : ℂ)))

/-- Euclidean similarity `p ↦ c • p + v` on `ℝ^d`. -/
def gdHomothety {d : ℕ} (c : ℝ) (v p : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  c • p + v
private theorem dist_gdHomothety {d : ℕ} (c : ℝ) (v p q : EuclideanSpace ℝ (Fin d)) :
    dist (gdHomothety c v p) (gdHomothety c v q) = |c| * dist p q := by
  simp [gdHomothety, dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, norm_smul]
private theorem lipschitzWith_gdHomothety {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (v : EuclideanSpace ℝ (Fin d)) : LipschitzWith (Real.toNNReal c) (gdHomothety c v) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    rw [dist_gdHomothety, abs_of_nonneg hc, Real.coe_toNNReal c hc]
private theorem injective_gdHomothety {d : ℕ} {c : ℝ} (hc : c ≠ 0)
    (v : EuclideanSpace ℝ (Fin d)) : Function.Injective (gdHomothety c v) :=
  fun _ _ h ↦ (smul_right_inj hc).mp (add_right_cancel h)
private theorem attractor_eq_of_fixed {V Gamma : Type*} [Fintype V] [DecidableEq V]
    [Fintype Gamma] [DecidableEq Gamma] {d : ℕ} (𝒢 : GraphDirectedIFS V Gamma d)
    (K : V → Set (EuclideanSpace ℝ (Fin d))) (hK : ∀ i, (K i).Nonempty ∧ IsCompact (K i) ∧
      K i = ⋃ e ∈ gdEdgesFrom 𝒢.I i, 𝒢.S e '' K (𝒢.T e)) : 𝒢.attractor = K :=
  (𝒢.attractor_unique ⟨𝒢.edgesFrom_nonempty, fun e ↦ ⟨𝒢.r_pos e, 𝒢.r_lt_one e⟩,
    𝒢.lipschitzWith, hK⟩).symm

/-- Closed axis-aligned rectangle `[a₁, a₂] × [b₁, b₂]` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarRect (a₁ a₂ b₁ b₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  planarProdEquiv ⁻¹' (Icc a₁ a₂ ×ˢ Icc b₁ b₂)
/-- Open axis-aligned rectangle `(a₁, a₂) × (b₁, b₂)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarOpenRect (a₁ a₂ b₁ b₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  planarProdEquiv ⁻¹' (Ioo a₁ a₂ ×ˢ Ioo b₁ b₂)
theorem mem_planarRect_iff {a₁ a₂ b₁ b₂ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ planarRect a₁ a₂ b₁ b₂ ↔
      (a₁ ≤ p.ofLp 0 ∧ p.ofLp 0 ≤ a₂) ∧ (b₁ ≤ p.ofLp 1 ∧ p.ofLp 1 ≤ b₂) := by
  simp [planarRect]; tauto
theorem mem_planarOpenRect_iff {a₁ a₂ b₁ b₂ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ planarOpenRect a₁ a₂ b₁ b₂ ↔
      (a₁ < p.ofLp 0 ∧ p.ofLp 0 < a₂) ∧ (b₁ < p.ofLp 1 ∧ p.ofLp 1 < b₂) := by simp [planarOpenRect]
attribute [local simp] mem_planarRect_iff mem_planarOpenRect_iff
/-- The closed unit square `[0, 1] × [0, 1]` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def gdSquare : Set (EuclideanSpace ℝ (Fin 2)) := planarRect 0 1 0 1
/-- The square frame `([0, 1] × [0, 1]) \ ((1/3, 2/3) × (1/3, 2/3))` in `ℝ²`. -/
noncomputable def puncturedSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  gdSquare \ planarOpenRect (1 / 3) (2 / 3) (1 / 3) (2 / 3)
private theorem isClosed_planarRect (a₁ a₂ b₁ b₂ : ℝ) : IsClosed (planarRect a₁ a₂ b₁ b₂) :=
  (isClosed_Icc.prod isClosed_Icc).preimage planarProdEquiv.continuous
private theorem isOpen_planarOpenRect (a₁ a₂ b₁ b₂ : ℝ) : IsOpen (planarOpenRect a₁ a₂ b₁ b₂) :=
  (isOpen_Ioo.prod isOpen_Ioo).preimage planarProdEquiv.continuous
private theorem isCompact_planarRect (a₁ a₂ b₁ b₂ : ℝ) : IsCompact (planarRect a₁ a₂ b₁ b₂) :=
  planarProdEquiv.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
private theorem isConnected_planarRect {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    IsConnected (planarRect a₁ a₂ b₁ b₂) :=
  (((convex_Icc a₁ a₂).prod (convex_Icc b₁ b₂)).linear_preimage
    planarProdEquiv.toLinearMap).isConnected ⟨gdPt a₁ b₁, by simp [ha, hb]⟩
private theorem interior_planarRect (a₁ a₂ b₁ b₂ : ℝ) :
    interior (planarRect a₁ a₂ b₁ b₂) = planarOpenRect a₁ a₂ b₁ b₂ := by
  change interior (planarProdEquiv.toHomeomorph ⁻¹' (Icc a₁ a₂ ×ˢ Icc b₁ b₂)) = _
  rw [← planarProdEquiv.toHomeomorph.preimage_interior, interior_prod_eq, interior_Icc,
    interior_Icc]; rfl
private theorem interior_puncturedSquare_eq : interior puncturedSquare =
    planarOpenRect 0 1 0 1 \ planarRect (1 / 3) (2 / 3) (1 / 3) (2 / 3) := by
  change interior (gdSquare ∩
    (planarProdEquiv.toHomeomorph ⁻¹' (Ioo (1 / 3) (2 / 3) ×ˢ Ioo (1 / 3) (2 / 3)))ᶜ) = _
  rw [interior_inter, interior_compl, gdSquare, interior_planarRect,
    ← planarProdEquiv.toHomeomorph.preimage_closure, closure_prod_eq, closure_Ioo (by norm_num)]
  rfl
private theorem isConnected_gdSquare_sdiff_openSquare {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) : IsConnected (gdSquare \ planarOpenRect a b a b) := by
  have heq : gdSquare \ planarOpenRect a b a b =
      planarRect 0 a 0 1 ∪ planarRect 0 1 0 a ∪ planarRect b 1 0 1 ∪ planarRect 0 1 b 1 := by
    ext p; simp only [gdSquare, mem_sdiff, mem_union, mem_planarRect_iff, mem_planarOpenRect_iff]
    refine ⟨fun ⟨⟨hx, hy⟩, hnot⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases le_or_gt (p.ofLp 0) a with hx1 | hx1
      · exact Or.inl (Or.inl (Or.inl ⟨⟨hx.1, hx1⟩, hy⟩))
      · rcases le_or_gt b (p.ofLp 0) with hx2 | hx2
        · exact Or.inl (Or.inr ⟨⟨hx2, hx.2⟩, hy⟩)
        · rcases le_or_gt (p.ofLp 1) a with hy1 | hy1
          · exact Or.inl (Or.inl (Or.inr ⟨hx, ⟨hy.1, hy1⟩⟩))
          · exact Or.inr ⟨hx, ⟨le_of_not_gt fun hlt ↦ hnot ⟨⟨hx1, hx2⟩, ⟨hy1, hlt⟩⟩, hy.2⟩⟩
    · rcases h with (((h | h) | h) | h) <;> exact ⟨⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩,
        ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩,
        fun hm ↦ by linarith [h.1.1, h.1.2, h.2.1, h.2.2, hm.1.1, hm.1.2, hm.2.1, hm.2.2]⟩
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  exact heq ▸ (((isConnected_planarRect ha h01).union ⟨gdPt 0 0, by simp [ha, h01]⟩
    (isConnected_planarRect h01 ha)).union
      ⟨gdPt 1 0, Or.inr (by simp [ha, h01]), by simp [hb, h01]⟩
      (isConnected_planarRect hb h01)).union
    ⟨gdPt 0 1, Or.inl (Or.inl (by simp [ha, h01])), by simp [hb, h01]⟩
    (isConnected_planarRect h01 hb)
private theorem mem_image_gdHomothety_iff {c : ℝ} (hc : c ≠ 0) (a b : ℝ)
    {S : Set (EuclideanSpace ℝ (Fin 2))} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ gdHomothety c (gdPt a b) '' S ↔
      gdPt ((p.ofLp 0 - a) / c) ((p.ofLp 1 - b) / c) ∈ S := by
  refine ⟨?_, fun h ↦ ⟨_, h, by apply ext_fin2 <;> simp [gdHomothety, mul_div_cancel₀ _ hc]⟩⟩
  rintro ⟨q, hq, rfl⟩; convert hq using 1
  apply ext_fin2 <;> simp [gdHomothety, mul_div_cancel_left₀ _ hc]
private theorem image_gdHomothety_planarRect {c : ℝ} (hc : 0 < c) (a b x₁ x₂ y₁ y₂ : ℝ) :
    gdHomothety c (gdPt a b) '' planarRect x₁ x₂ y₁ y₂ =
      planarRect (c * x₁ + a) (c * x₂ + a) (c * y₁ + b) (c * y₂ + b) := by
  ext p; simp only [mem_image_gdHomothety_iff hc.ne', mem_planarRect_iff, gdPt_ofLp_zero,
    gdPt_ofLp_one, le_div_iff₀ hc, div_le_iff₀ hc]
  exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
private theorem image_gdHomothety_planarOpenRect {c : ℝ} (hc : 0 < c) (a b x₁ x₂ y₁ y₂ : ℝ) :
    gdHomothety c (gdPt a b) '' planarOpenRect x₁ x₂ y₁ y₂ =
      planarOpenRect (c * x₁ + a) (c * x₂ + a) (c * y₁ + b) (c * y₂ + b) := by
  ext p; simp only [mem_image_gdHomothety_iff hc.ne', mem_planarOpenRect_iff, gdPt_ofLp_zero,
    gdPt_ofLp_one, lt_div_iff₀ hc, div_lt_iff₀ hc]
  exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

/-- Similarity mapping `[0, 1]²` onto cell `q : Fin n × Fin n` of the `n × n` grid. -/
noncomputable def gridCellMap (n : ℕ) (q : Fin n × Fin n) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  gdHomothety (1 / (n : ℝ)) (gdPt ((q.1.val : ℝ) / n) ((q.2.val : ℝ) / n))
private theorem lipschitzWith_gridCellMap (n : ℕ) (q : Fin n × Fin n) :
    LipschitzWith (Real.toNNReal (1 / (n : ℝ))) (gridCellMap n q) :=
  lipschitzWith_gdHomothety (by positivity) _
private theorem injective_gridCellMap {n : ℕ} (hn : (n : ℝ) ≠ 0) (q : Fin n × Fin n) :
    Function.Injective (gridCellMap n q) := injective_gdHomothety (one_div_ne_zero hn) _
private theorem gridCellMap_gdSquare {n : ℕ} (hn : 0 < (n : ℝ)) (q : Fin n × Fin n) :
    gridCellMap n q '' gdSquare = planarRect ((q.1.val : ℝ) / n) (((q.1.val : ℝ) + 1) / n)
      ((q.2.val : ℝ) / n) (((q.2.val : ℝ) + 1) / n) := by
  rw [gridCellMap, gdSquare, image_gdHomothety_planarRect (one_div_pos.mpr hn)]; congr <;> ring
private theorem gridCellMap_openSquare {n : ℕ} (hn : 0 < (n : ℝ)) (q : Fin n × Fin n) :
    gridCellMap n q '' planarOpenRect 0 1 0 1 = planarOpenRect ((q.1.val : ℝ) / n)
      (((q.1.val : ℝ) + 1) / n) ((q.2.val : ℝ) / n) (((q.2.val : ℝ) + 1) / n) := by
  rw [gridCellMap, image_gdHomothety_planarOpenRect (one_div_pos.mpr hn)]; congr <;> ring
private theorem unit_div_bounds {n : ℕ} (q : Fin (n + 1)) :
    0 ≤ (q.val : ℝ) / (n + 1 : ℕ) ∧ ((q.val : ℝ) + 1) / (n + 1 : ℕ) ≤ 1 :=
  ⟨by positivity, (div_le_one (Nat.cast_pos.mpr (Nat.succ_pos n))).mpr (by exact_mod_cast q.2)⟩
private theorem gridCellMap_openSquare_subset (n : ℕ) (q : Fin (n + 1) × Fin (n + 1)) :
    gridCellMap (n + 1) q '' planarOpenRect 0 1 0 1 ⊆ planarOpenRect 0 1 0 1 := fun p hp ↦ by
  rw [gridCellMap_openSquare (Nat.cast_pos.mpr (Nat.succ_pos n)), mem_planarOpenRect_iff] at hp
  exact mem_planarOpenRect_iff.mpr ⟨⟨(unit_div_bounds q.1).1.trans_lt hp.1.1,
    hp.1.2.trans_le (unit_div_bounds q.1).2⟩, ⟨(unit_div_bounds q.2).1.trans_lt hp.2.1,
    hp.2.2.trans_le (unit_div_bounds q.2).2⟩⟩
private theorem gridCellMap_gdSquare_subset (n : ℕ) (q : Fin (n + 1) × Fin (n + 1)) :
    gridCellMap (n + 1) q '' gdSquare ⊆ gdSquare := fun p hp ↦ by
  rw [gridCellMap_gdSquare (Nat.cast_pos.mpr (Nat.succ_pos n)), mem_planarRect_iff] at hp
  exact mem_planarRect_iff.mpr ⟨⟨(unit_div_bounds q.1).1.trans hp.1.1,
    hp.1.2.trans (unit_div_bounds q.1).2⟩, ⟨(unit_div_bounds q.2).1.trans hp.2.1,
    hp.2.2.trans (unit_div_bounds q.2).2⟩⟩
private theorem eq_of_mem_gridCellMap_openSquare {n : ℕ} {q₁ q₂ : Fin (n + 1) × Fin (n + 1)}
    {p : EuclideanSpace ℝ (Fin 2)} (hp₁ : p ∈ gridCellMap (n + 1) q₁ '' planarOpenRect 0 1 0 1)
    (hp₂ : p ∈ gridCellMap (n + 1) q₂ '' planarOpenRect 0 1 0 1) : q₁ = q₂ := by
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  rw [gridCellMap_openSquare hN, mem_planarOpenRect_iff] at hp₁ hp₂
  have hfin : ∀ {i j : Fin (n + 1)} {t : ℝ}, (i.val : ℝ) / (n + 1 : ℕ) < t →
      t < (j.val + 1) / (n + 1 : ℕ) → i.val < j.val + 1 := fun h1 h2 ↦ by
    exact_mod_cast ((div_lt_div_iff_of_pos_right hN).mp (h1.trans h2) : (↑_ : ℝ) < ↑_ + 1)
  have := hfin hp₁.1.1 hp₂.1.2; have := hfin hp₂.1.1 hp₁.1.2
  have := hfin hp₁.2.1 hp₂.2.2; have := hfin hp₂.2.1 hp₁.2.2
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
private theorem gdSquare_eq_iUnion_quarters :
    gdSquare = ⋃ q : Fin 2 × Fin 2, gridCellMap 2 q '' gdSquare := by
  ext p; refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · rw [gdSquare, mem_planarRect_iff] at hp; rw [mem_iUnion]
    refine ⟨(if p.ofLp 0 ≤ 1 / 2 then 0 else 1, if p.ofLp 1 ≤ 1 / 2 then 0 else 1), ?_⟩
    rw [gridCellMap_gdSquare (by norm_num), mem_planarRect_iff]
    split_ifs <;> simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rcases mem_iUnion.mp hp with ⟨q, hq⟩; exact gridCellMap_gdSquare_subset 1 q hq

/-! ### Discrepancy 1: Lemma 1.3 Without the Bi-Lipschitz Hypothesis -/

/-- Projection contraction `(x, y) ↦ (x / 2, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def projHalfX (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  gdPt (p.ofLp 0 / 2) 0
private theorem lipschitzWith_projHalfX : LipschitzWith (Real.toNNReal (1 / 2)) projHalfX := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [projHalfX, projHalfX, isometry_planarXAxis.dist_eq, Real.dist_eq,
    show p.ofLp 0 / 2 - q.ofLp 0 / 2 = (1 / 2) * ((p - q) 0) by
      change _ = (1 / 2) * (p.ofLp 0 - q.ofLp 0); ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), Real.coe_toNNReal _ (by norm_num),
    dist_eq_norm, ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (p - q) 0) (by norm_num)
private theorem lowerLipschitzConst_projHalfX : Metric.lowerLipschitzConst projHalfX = 0 := by
  refine le_antisymm ?_ (Metric.lowerLipschitzConst_nonneg projHalfX)
  have hpos : 0 < dist (gdPt 0 0) (gdPt 0 1) :=
    dist_pos.mpr fun h ↦ by have h1 := congr_arg (fun p ↦ p.ofLp 1) h; norm_num at h1
  have heq : projHalfX (gdPt 0 0) = projHalfX (gdPt 0 1) :=
    ext_fin2 (by simp [projHalfX]) (by simp [projHalfX])
  simpa [heq] using Metric.lowerLipschitzConst_le_of_dist_le hpos (by simp [heq])

/-- Strongly connected 2-vertex planar GDIFS whose non-bi-Lipschitz edge collapses dimension. -/
noncomputable def lemma12Counterexample : GraphDirectedIFS (Fin 2) ((Fin 2 × Fin 2) ⊕ Bool) 2 where
  I | Sum.inl _ => 0 | Sum.inr false => 0 | Sum.inr true => 1
  T | Sum.inl _ => 0 | Sum.inr false => 1 | Sum.inr true => 0
  S | Sum.inl q => gridCellMap 2 q | Sum.inr false => gridCellMap 2 (0, 0)
    | Sum.inr true => projHalfX
  r _ := 1 / 2; r_pos _ := (by norm_num); r_lt_one _ := (by norm_num)
  edgesFrom_nonempty i := by fin_cases i; exacts [⟨Sum.inl (0, 0), rfl⟩, ⟨Sum.inr true, rfl⟩]
  lipschitzWith
    | Sum.inl q => by simpa using lipschitzWith_gridCellMap 2 q
    | Sum.inr false => by simpa using lipschitzWith_gridCellMap 2 (0, 0)
    | Sum.inr true => by exact lipschitzWith_projHalfX
private theorem attractor_lemma12Counterexample_eq : lemma12Counterexample.attractor =
    fun i ↦ if i = 0 then gdSquare else planarRect 0 (1 / 2) 0 0 := by
  refine attractor_eq_of_fixed lemma12Counterexample _ fun i ↦ ?_
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · refine ⟨⟨gdPt 0 0, by simp [gdSquare]⟩, isCompact_planarRect 0 1 0 1, ?_⟩
    ext p; simp only [↓reduceIte, mem_iUnion, mem_gdEdgesFrom_iff]; refine ⟨fun hp ↦ ?_, ?_⟩
    · rw [gdSquare_eq_iUnion_quarters, mem_iUnion] at hp
      rcases hp with ⟨q, hq⟩; exact ⟨Sum.inl q, rfl, hq⟩
    · rintro ⟨q | (_ | _), he, z, hz, rfl⟩
      · exact gridCellMap_gdSquare_subset 1 q ⟨z, hz, rfl⟩
      · simp only [lemma12Counterexample, one_ne_zero, ↓reduceIte, mem_planarRect_iff] at hz ⊢
        exact gridCellMap_gdSquare_subset 1 (0, 0) ⟨z, mem_planarRect_iff.mpr
          ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, ⟨hz.2.1, by linarith [hz.2.2]⟩⟩, rfl⟩
      · simp [lemma12Counterexample] at he
  · refine ⟨⟨gdPt 0 0, by simp⟩, isCompact_planarRect 0 (1 / 2) 0 0, ?_⟩
    ext p; simp only [one_ne_zero, ↓reduceIte, mem_iUnion, mem_gdEdgesFrom_iff]
    refine ⟨fun hp ↦ ?_, ?_⟩
    · rw [mem_planarRect_iff] at hp; refine ⟨Sum.inr true, rfl, gdPt (2 * p.ofLp 0) 0, ?_,
        ext_fin2 (by simp [lemma12Counterexample, projHalfX])
          (by simp [lemma12Counterexample, projHalfX]; linarith [hp.2.1, hp.2.2])⟩
      simp only [lemma12Counterexample, ↓reduceIte, gdSquare, mem_planarRect_iff,
        gdPt_ofLp_zero, gdPt_ofLp_one]
      exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨le_rfl, zero_le_one⟩⟩
    · rintro ⟨_ | (_ | _), he, z, hz, rfl⟩
      · simp [lemma12Counterexample] at he
      · simp [lemma12Counterexample] at he
      · simp only [lemma12Counterexample, ↓reduceIte, gdSquare, mem_planarRect_iff, projHalfX,
          gdPt_ofLp_zero, gdPt_ofLp_one] at hz ⊢
        exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ⟨le_rfl, le_rfl⟩⟩
/-- Vertex `0` of `lemma12Counterexample` has attractor equal to the unit square `[0, 1]²`. -/
theorem attractor_lemma12Counterexample_zero : lemma12Counterexample.attractor 0 = gdSquare :=
  congr_fun attractor_lemma12Counterexample_eq 0
/-- Vertex `1` of `lemma12Counterexample` has attractor equal to `[0, 1/2] × {0}`. -/
theorem attractor_lemma12Counterexample_one :
    lemma12Counterexample.attractor 1 = planarRect 0 (1 / 2) 0 0 :=
  congr_fun attractor_lemma12Counterexample_eq 1

/-- Strongly connected non-bi-Lipschitz planar GDIFS whose vertex attractors have distinct
Hausdorff dimensions (`2 ≠ ≤ 1`). -/
theorem lemma_1_2_counterexample :
    IsStronglyConnected lemma12Counterexample.I lemma12Counterexample.T ∧
      ¬ lemma12Counterexample.IsBiLipschitzGDIFS ∧
      planarRect 0 0 0 1 ⊆ lemma12Counterexample.attractor 0 ∧
      dimH (lemma12Counterexample.attractor 0) ≠ dimH (lemma12Counterexample.attractor 1) := by
  refine ⟨fun i j ↦ ?_, fun hbi ↦ ?_, fun p hp ↦ ?_, fun hdim ↦ ?_⟩
  · fin_cases i <;> fin_cases j
    exacts [⟨[Sum.inl (0, 0)], List.cons_ne_nil _ _, ⟨rfl, trivial⟩, rfl⟩,
      ⟨[Sum.inr false], List.cons_ne_nil _ _, ⟨rfl, trivial⟩, rfl⟩,
      ⟨[Sum.inr true], List.cons_ne_nil _ _, ⟨rfl, trivial⟩, rfl⟩,
      ⟨[Sum.inr true, Sum.inr false], List.cons_ne_nil _ _, ⟨rfl, rfl, trivial⟩, rfl⟩]
  · have h := hbi (Sum.inr true)
    simp only [lemma12Counterexample, lowerLipschitzConst_projHalfX] at h; exact lt_irrefl 0 h
  · rw [attractor_lemma12Counterexample_zero]; rw [mem_planarRect_iff] at hp
    exact mem_planarRect_iff.mpr ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, hp.2⟩
  · have hd0 : dimH (lemma12Counterexample.attractor 0) = 2 := by
      rw [attractor_lemma12Counterexample_zero, Real.dimH_of_nonempty_interior (by
        rw [gdSquare, interior_planarRect]; exact ⟨gdPt (1 / 2) (1 / 2), by simp; norm_num⟩),
        finrank_euclideanSpace_fin]; rfl
    have hsub : lemma12Counterexample.attractor 1 ⊆ (fun t : ℝ ↦ gdPt t 0) '' Icc 0 1 := by
      rw [attractor_lemma12Counterexample_one]; intro p hp; rw [mem_planarRect_iff] at hp
      exact ⟨p.ofLp 0, ⟨hp.1.1, by linarith [hp.1.2]⟩, ext_fin2 (by simp) (by simp; linarith)⟩
    have hd1 : dimH (lemma12Counterexample.attractor 1) ≤ 1 := (dimH_mono hsub).trans_eq (by
      rw [isometry_planarXAxis.dimH_image, Real.dimH_of_nonempty_interior
        (by rw [interior_Icc]; exact ⟨1 / 2, by norm_num, by norm_num⟩), Module.finrank_self]
      norm_num)
    rw [← hdim, hd0] at hd1; norm_num at hd1

/-! ### Discrepancy 2(ii): Theorem 2.1(ii) Raw Statement -/

/-- Index type of the 8 outer sub-squares `{0, 1, 2}² \ {(1, 1)}` of `puncturedSquare`. -/
abbrev CarpetIdx : Type := {q : Fin 3 × Fin 3 // q ≠ (1, 1)}
/-- Edge index type for `theorem21Counterexample`. -/
abbrev Theorem21Edge : Type := CarpetIdx ⊕ (Fin 2 × Fin 2) ⊕ Unit
/-- Strongly connected 2-vertex planar GDIFS whose vertex `0` attractor is a punctured square frame
with disconnected boundary while vertex `1` is the filled unit square. -/
noncomputable def theorem21Counterexample : GraphDirectedIFS (Fin 2) Theorem21Edge 2 where
  I | Sum.inl _ => 0 | Sum.inr _ => 1
  T | Sum.inl _ => 1 | Sum.inr (Sum.inl q) => if q = (0, 0) then 0 else 1 | Sum.inr (Sum.inr _) => 1
  S | Sum.inl k => gridCellMap 3 k.1 | Sum.inr (Sum.inl q) => gridCellMap 2 q
    | Sum.inr (Sum.inr _) => gridCellMap 6 (1, 1)
  r | Sum.inl _ => 1 / 3 | Sum.inr (Sum.inl _) => 1 / 2 | Sum.inr (Sum.inr _) => 1 / 6
  edgesFrom_nonempty i := by
    fin_cases i; exacts [⟨Sum.inl ⟨(0, 0), by decide⟩, rfl⟩, ⟨Sum.inr (Sum.inl (0, 0)), rfl⟩]
  r_pos e := (by rcases e with _ | (_ | _) <;> norm_num)
  r_lt_one e := (by rcases e with _ | (_ | _) <;> norm_num)
  lipschitzWith
    | Sum.inl k => by simpa using lipschitzWith_gridCellMap 3 k.1
    | Sum.inr (Sum.inl q) => by simpa using lipschitzWith_gridCellMap 2 q
    | Sum.inr (Sum.inr _) => by simpa using lipschitzWith_gridCellMap 6 (1, 1)
private theorem carpetIdx_dichotomy (k : CarpetIdx) : ((k.1.1.val : ℝ) = 0 ∨ (k.1.1.val : ℝ) = 2) ∨
    ((k.1.2.val : ℝ) = 0 ∨ (k.1.2.val : ℝ) = 2) := by
  rcases k with ⟨⟨a, b⟩, hne⟩; fin_cases a <;> fin_cases b <;> first | exact (hne rfl).elim | simp

/-- The 2-vertex planar GDIFS `theorem21Counterexample` satisfies the Open Set Condition. -/
theorem satisfiesOSC_theorem21Counterexample : theorem21Counterexample.SatisfiesOSC := by
  let U0 := planarOpenRect 0 1 0 1 \ planarRect (1 / 3) (2 / 3) (1 / 3) (2 / 3)
  let U1 := planarOpenRect 0 1 0 1; let R := planarRect (1 / 6) (1 / 3) (1 / 6) (1 / 3)
  let qOf : (Fin 2 × Fin 2) ⊕ Unit → Fin 2 × Fin 2 := Sum.elim id fun _ ↦ (0, 0)
  have hq00 : gridCellMap 2 (0, 0) '' U0 = gridCellMap 2 (0, 0) '' U1 \ R := by
    rw [Set.image_sdiff (injective_gridCellMap (by norm_num) _)]; congr 1; dsimp only [R]
    rw [gridCellMap, image_gdHomothety_planarRect (by norm_num)]
    simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_ofNat]; ring_nf
  have hplug : gridCellMap 6 (1, 1) '' U1 ⊆ gridCellMap 2 (0, 0) '' U1 ∩ R := fun p hp ↦ by
    rw [gridCellMap_openSquare (by norm_num), mem_planarOpenRect_iff] at hp
    simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat] at hp; refine ⟨?_, mem_planarRect_iff.mpr
      ⟨⟨hp.1.1.le, by linarith [hp.1.2]⟩, ⟨hp.2.1.le, by linarith [hp.2.2]⟩⟩⟩
    rw [gridCellMap_openSquare (by norm_num), mem_planarOpenRect_iff]
    simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_ofNat]
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hsubQ : ∀ r, theorem21Counterexample.S (Sum.inr r) ''
      (if theorem21Counterexample.T (Sum.inr r) = 0 then U0 else U1) ⊆
      gridCellMap 2 (qOf r) '' U1 := fun r z hz ↦ by
    rcases r with q | _
    · by_cases hq0 : q = (0, 0)
      · subst hq0; simp only [theorem21Counterexample, ↓reduceIte, hq00] at hz; exact hz.1
      · simpa [theorem21Counterexample, hq0, one_ne_zero, qOf] using hz
    · simp only [theorem21Counterexample, one_ne_zero, ↓reduceIte] at hz; exact (hplug hz).1
  have hU1_bdd : Bornology.IsBounded U1 :=
    (isCompact_planarRect 0 1 0 1).isBounded.subset fun p hp ↦ by
      rw [mem_planarOpenRect_iff] at hp
      exact mem_planarRect_iff.mpr ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩
  refine ⟨fun i ↦ if i = 0 then U0 else U1, fun i ↦ ?_, fun i e he p hp ↦ ?_,
    fun i e₁ he₁ e₂ he₂ hne ↦ ?_⟩
  · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · exact ⟨(isOpen_planarOpenRect 0 1 0 1).sdiff (isClosed_planarRect _ _ _ _),
        hU1_bdd.subset sdiff_subset, ⟨gdPt (1 / 6) (1 / 6), by simp [U0]; norm_num⟩⟩
    · exact ⟨isOpen_planarOpenRect 0 1 0 1, hU1_bdd, ⟨gdPt (1 / 2) (1 / 2), by simp [U1]; norm_num⟩⟩
  · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rcases e with k | _; swap; · simp [theorem21Counterexample] at he
      simp only [theorem21Counterexample, one_ne_zero, ↓reduceIte] at hp ⊢
      refine ⟨gridCellMap_openSquare_subset 2 k.1 hp, fun hm ↦ ?_⟩
      rw [gridCellMap_openSquare (by norm_num), mem_planarOpenRect_iff, Nat.cast_ofNat] at hp
      rw [mem_planarRect_iff] at hm; rcases carpetIdx_dichotomy k with (hx | hx) | (hy | hy) <;>
        linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2, hm.1.1, hm.1.2, hm.2.1, hm.2.2]
    · rcases e with _ | r; · simp [theorem21Counterexample] at he
      simpa only [one_ne_zero, ↓reduceIte] using
        gridCellMap_openSquare_subset 1 (qOf r) (hsubQ r hp)
  · rw [disjoint_left]; intro p hp₁ hp₂; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rcases e₁ with k₁ | _; swap; · simp [theorem21Counterexample] at he₁
      rcases e₂ with k₂ | _; swap; · simp [theorem21Counterexample] at he₂
      simp only [theorem21Counterexample, one_ne_zero, ↓reduceIte] at hp₁ hp₂
      exact hne (congr_arg Sum.inl (Subtype.ext (eq_of_mem_gridCellMap_openSquare hp₁ hp₂)))
    · rcases e₁ with _ | r₁; · simp [theorem21Counterexample] at he₁
      rcases e₂ with _ | r₂; · simp [theorem21Counterexample] at he₂
      have hq := eq_of_mem_gridCellMap_openSquare (hsubQ r₁ hp₁) (hsubQ r₂ hp₂)
      rcases r₁ with q₁ | ⟨⟩ <;> rcases r₂ with q₂ | ⟨⟩
      · exact hne (congr_arg (Sum.inr ∘ Sum.inl) hq)
      · dsimp [qOf] at hq; subst hq; simp only [theorem21Counterexample, ↓reduceIte, hq00] at hp₁
        simp only [theorem21Counterexample, one_ne_zero, ↓reduceIte] at hp₂
        exact hp₁.2 (hplug hp₂).2
      · dsimp [qOf] at hq; subst hq; simp only [theorem21Counterexample, ↓reduceIte, hq00] at hp₂
        simp only [theorem21Counterexample, one_ne_zero, ↓reduceIte] at hp₁
        exact hp₂.2 (hplug hp₁).2
      · exact hne rfl
private theorem attractor_theorem21Counterexample_eq :
    theorem21Counterexample.attractor = fun i ↦ if i = 0 then puncturedSquare else gdSquare := by
  refine attractor_eq_of_fixed theorem21Counterexample _ fun i ↦ ?_
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · refine ⟨⟨gdPt 0 0, by simp [puncturedSquare, gdSquare]⟩,
      (isCompact_planarRect 0 1 0 1).diff (isOpen_planarOpenRect _ _ _ _), ?_⟩
    ext p; simp only [↓reduceIte, mem_iUnion, mem_gdEdgesFrom_iff]; constructor
    · rintro ⟨hp_sq, hnot⟩
      rw [gdSquare, mem_planarRect_iff] at hp_sq; rw [mem_planarOpenRect_iff] at hnot
      let idx : ℝ → Fin 3 := fun t ↦ if t ≤ 1 / 3 then 0 else if 2 / 3 ≤ t then 2 else 1
      have hidx1 : ∀ {t : ℝ}, idx t = 1 → 1 / 3 < t ∧ t < 2 / 3 := fun ht ↦ by
        dsimp only [idx] at ht; split_ifs at ht <;>
          first | contradiction | exact ⟨by linarith, by linarith⟩
      have hne11 : (idx (p.ofLp 0), idx (p.ofLp 1)) ≠ (1, 1) := fun h ↦
        hnot ⟨hidx1 (congr_arg Prod.fst h), hidx1 (congr_arg Prod.snd h)⟩
      refine ⟨Sum.inl ⟨(idx (p.ofLp 0), idx (p.ofLp 1)), hne11⟩, rfl, ?_⟩
      simp only [theorem21Counterexample, one_ne_zero, ↓reduceIte,
        gridCellMap_gdSquare (by norm_num : (0 : ℝ) < (3 : ℕ)), Nat.cast_ofNat,
        mem_planarRect_iff]
      have hcoord : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
          ((idx t).val : ℝ) / 3 ≤ t ∧ t ≤ ((idx t).val + 1) / 3 := by
        intro t _ _; dsimp only [idx]; split_ifs <;> norm_num <;> exact ⟨by linarith, by linarith⟩
      exact ⟨hcoord hp_sq.1.1 hp_sq.1.2, hcoord hp_sq.2.1 hp_sq.2.2⟩
    · rintro ⟨k | _, he, z, hz, rfl⟩; swap; · simp [theorem21Counterexample] at he
      simp only [theorem21Counterexample, one_ne_zero, ↓reduceIte] at hz ⊢
      refine ⟨gridCellMap_gdSquare_subset 2 k.1 ⟨z, hz, rfl⟩, fun hc ↦ ?_⟩
      have hm : gridCellMap 3 k.1 z ∈ gridCellMap 3 k.1 '' gdSquare := ⟨z, hz, rfl⟩
      rw [gridCellMap_gdSquare (by norm_num), mem_planarRect_iff, Nat.cast_ofNat] at hm
      rw [mem_planarOpenRect_iff] at hc; rcases carpetIdx_dichotomy k with (hx | hx) | (hy | hy) <;>
        linarith [hm.1.1, hm.1.2, hm.2.1, hm.2.2, hc.1.1, hc.1.2, hc.2.1, hc.2.2]
  · refine ⟨⟨gdPt 0 0, by simp [gdSquare]⟩, isCompact_planarRect 0 1 0 1, ?_⟩
    have hq00_img : gridCellMap 2 (0, 0) '' puncturedSquare =
        gridCellMap 2 (0, 0) '' gdSquare \ planarOpenRect (1 / 6) (1 / 3) (1 / 6) (1 / 3) := by
      rw [puncturedSquare, Set.image_sdiff (injective_gridCellMap (by norm_num) _)]; congr 1
      rw [gridCellMap, image_gdHomothety_planarOpenRect (by norm_num)]
      simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_ofNat]; ring_nf
    have hplug_img : gridCellMap 6 (1, 1) '' gdSquare =
        planarRect (1 / 6) (1 / 3) (1 / 6) (1 / 3) := by
      rw [gridCellMap_gdSquare (by norm_num)]
      simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat]; ring_nf
    ext p; simp only [one_ne_zero, ↓reduceIte, mem_iUnion, mem_gdEdgesFrom_iff]; constructor
    · intro hp; rw [gdSquare_eq_iUnion_quarters, mem_iUnion] at hp; rcases hp with ⟨q, hq⟩
      by_cases hq0 : q = (0, 0)
      · subst hq0; by_cases hmid : p ∈ planarOpenRect (1 / 6) (1 / 3) (1 / 6) (1 / 3)
        · rw [mem_planarOpenRect_iff] at hmid; refine ⟨Sum.inr (Sum.inr ()), rfl, ?_⟩
          simpa [theorem21Counterexample, hplug_img] using
            show (1 / 6 ≤ p.ofLp 0 ∧ p.ofLp 0 ≤ 1 / 3) ∧ 1 / 6 ≤ p.ofLp 1 ∧ p.ofLp 1 ≤ 1 / 3 from
              ⟨⟨hmid.1.1.le, hmid.1.2.le⟩, ⟨hmid.2.1.le, hmid.2.2.le⟩⟩
        · exact ⟨Sum.inr (Sum.inl (0, 0)), rfl,
            by simpa [theorem21Counterexample, hq00_img] using And.intro hq hmid⟩
      · exact ⟨Sum.inr (Sum.inl q), rfl,
            by simpa [theorem21Counterexample, hq0, one_ne_zero] using hq⟩
    · rintro ⟨_ | (q | _), he, z, hz, rfl⟩
      · simp [theorem21Counterexample] at he
      · have hzu : z ∈ gdSquare := by
          by_cases hq0 : q = (0, 0) <;> simp_all [theorem21Counterexample, puncturedSquare]
        exact gridCellMap_gdSquare_subset 1 q ⟨z, hzu, rfl⟩
      · simp only [theorem21Counterexample, one_ne_zero, ↓reduceIte] at hz ⊢
        exact gridCellMap_gdSquare_subset 5 (1, 1) ⟨z, hz, rfl⟩
/-- Vertex `0` of `theorem21Counterexample` has attractor `[0, 1]² \ (1/3, 2/3)²`. -/
theorem attractor_theorem21Counterexample_zero :
    theorem21Counterexample.attractor 0 = puncturedSquare :=
  congr_fun attractor_theorem21Counterexample_eq 0
/-- Vertex `1` of `theorem21Counterexample` has attractor `[0, 1]²`. -/
theorem attractor_theorem21Counterexample_one : theorem21Counterexample.attractor 1 = gdSquare :=
  congr_fun attractor_theorem21Counterexample_eq 1
/-- Vertex `0` of `theorem21Counterexample` has an interior hole surrounded by a circle of radius
`1/4` around `(1/2, 1/2)`. -/
theorem hasInteriorHole_attractor_theorem21Counterexample_zero :
    HasInteriorHole (theorem21Counterexample.attractor 0) := by
  rw [attractor_theorem21Counterexample_zero]; let c := gdPt (1 / 2) (1 / 2)
  have himg : planarEquiv '' Metric.sphere c (1 / 4) = Metric.sphere (planarEquiv c) (1 / 4) :=
    planarIsometry.toIsometryEquiv.image_sphere c (1 / 4)
  refine ⟨Metric.sphere c (1 / 4), himg ▸ TauCeti.isJordanCurve_sphere _ (by norm_num), ?_, ?_⟩
  · rw [interior_puncturedSquare_eq]; intro p hp
    have hsq := dist_sq_fin2 p c; rw [Metric.mem_sphere.mp hp] at hsq
    simp only [c, gdPt_ofLp_zero, gdPt_ofLp_one] at hsq
    exact ⟨mem_planarOpenRect_iff.mpr ⟨⟨by nlinarith [sq_nonneg (p.ofLp 1 - 1 / 2)],
        by nlinarith [sq_nonneg (p.ofLp 1 - 1 / 2)]⟩, ⟨by nlinarith [sq_nonneg (p.ofLp 0 - 1 / 2)],
        by nlinarith [sq_nonneg (p.ofLp 0 - 1 / 2)]⟩⟩,
      fun h ↦ by rw [mem_planarRect_iff] at h; nlinarith [h.1.1, h.1.2, h.2.1, h.2.2]⟩
  · intro hsub; have hc_mem := hsub (by
      rw [mem_preimage, himg, TauCeti.jordanInside_sphere _ (by norm_num)]
      exact Metric.mem_ball_self (by norm_num) : c ∈ _)
    simp [puncturedSquare, gdSquare, c] at hc_mem; norm_num at hc_mem
/-- Vertex `0` of `theorem21Counterexample` has disconnected boundary. -/
theorem not_isConnected_frontier_attractor_theorem21Counterexample_zero :
    ¬ IsConnected (frontier (theorem21Counterexample.attractor 0)) := by
  rw [attractor_theorem21Counterexample_zero]; rintro ⟨-, hpre⟩
  let U_in := planarOpenRect (1 / 4) (3 / 4) (1 / 4) (3 / 4)
  let U_out := (planarRect (1 / 4) (3 / 4) (1 / 4) (3 / 4))ᶜ
  have hsub : frontier puncturedSquare ⊆ U_in ∪ U_out := fun p hp ↦ by
    have hp_ni : p ∉ planarOpenRect 0 1 0 1 \ planarRect (1 / 3) (2 / 3) (1 / 3) (2 / 3) :=
      interior_puncturedSquare_eq ▸ hp.2
    by_cases hmid : p ∈ planarRect (1 / 3) (2 / 3) (1 / 3) (2 / 3)
    · rw [mem_planarRect_iff] at hmid; exact Or.inl (mem_planarOpenRect_iff.mpr
        ⟨⟨by linarith [hmid.1.1], by linarith [hmid.1.2]⟩,
          ⟨by linarith [hmid.2.1], by linarith [hmid.2.2]⟩⟩)
    · refine Or.inr fun hr ↦ hp_ni ⟨mem_planarOpenRect_iff.mpr ?_, hmid⟩
      rw [mem_planarRect_iff] at hr; exact ⟨⟨by linarith [hr.1.1], by linarith [hr.1.2]⟩,
        ⟨by linarith [hr.2.1], by linarith [hr.2.2]⟩⟩
  have hne_in : (frontier puncturedSquare ∩ U_in).Nonempty :=
    ⟨gdPt (1 / 3) (1 / 2), ⟨subset_closure (by simp [puncturedSquare, gdSquare]; norm_num),
      by rw [interior_puncturedSquare_eq]; simp; norm_num⟩, by simp [U_in]; norm_num⟩
  have hne_out : (frontier puncturedSquare ∩ U_out).Nonempty :=
    ⟨gdPt 0 0, ⟨subset_closure (by simp [puncturedSquare, gdSquare]),
      by rw [interior_puncturedSquare_eq]; simp⟩, by simp [U_out]⟩
  obtain ⟨p, -, hp_in, hp_out⟩ := hpre U_in U_out (isOpen_planarOpenRect _ _ _ _)
    (isClosed_planarRect _ _ _ _).isOpen_compl hsub hne_in hne_out
  rw [mem_planarOpenRect_iff] at hp_in
  exact hp_out (mem_planarRect_iff.mpr ⟨⟨hp_in.1.1.le, hp_in.1.2.le⟩, ⟨hp_in.2.1.le, hp_in.2.2.le⟩⟩)
private theorem jordanInside_subset_gdSquare {J : Set (EuclideanSpace ℝ (Fin 2))}
    (hJ : TauCeti.IsJordanCurve (planarEquiv '' J)) (hJsub : J ⊆ gdSquare) :
    planarEquiv ⁻¹' TauCeti.jordanInside (planarEquiv '' J) ⊆ gdSquare := by
  have hC_ne : (planarEquiv '' J).Nonempty := nonempty_iff_ne_empty.mpr fun he ↦ by
    have h := hJ.jordanInside_nonempty; rw [he, TauCeti.jordanInside_empty] at h
    exact Set.not_nonempty_empty h
  have hconv : Convex ℝ (planarEquiv '' gdSquare) :=
    (((convex_Icc 0 1).prod (convex_Icc 0 1)).linear_preimage
      planarProdEquiv.toLinearMap).linear_image planarIsometry.toLinearMap
  have hinc : TauCeti.jordanInside (planarEquiv '' J) ⊆ planarEquiv '' gdSquare :=
    (TauCeti.jordanInside_subset_filledHull _).trans <|
      (TauCeti.filledHull_subset_closedConvexHull hC_ne).trans <|
        closedConvexHull_min (image_mono hJsub) hconv
          (planarEquiv.isClosed_image.mpr (isClosed_planarRect 0 1 0 1))
  intro p hp; obtain ⟨q, hq, hqp⟩ := hinc hp; exact planarEquiv.injective hqp ▸ hq

/-- Strongly connected 2-vertex planar GDIFS with injective contractions satisfying OSC whose
connected nonempty-interior attractors have an interior hole and disconnected boundary at vertex `0`
and no interior hole and connected boundary at vertex `1`. -/
theorem theorem_2_1_ii_counterexample :
    IsStronglyConnected theorem21Counterexample.I theorem21Counterexample.T ∧
      theorem21Counterexample.SatisfiesOSC ∧
      (∀ e, Function.Injective (theorem21Counterexample.S e)) ∧
      theorem21Counterexample.attractor 0 = puncturedSquare ∧
      theorem21Counterexample.attractor 1 = gdSquare ∧
      (∀ i, IsConnected (theorem21Counterexample.attractor i)) ∧
      (∀ i, (interior (theorem21Counterexample.attractor i)).Nonempty) ∧
      HasInteriorHole (theorem21Counterexample.attractor 0) ∧
      ¬ IsConnected (frontier (theorem21Counterexample.attractor 0)) ∧
      ¬ HasInteriorHole (theorem21Counterexample.attractor 1) ∧
      IsConnected (frontier (theorem21Counterexample.attractor 1)) := by
  refine ⟨fun i j ↦ ?_, satisfiesOSC_theorem21Counterexample, fun e ↦ ?_,
    attractor_theorem21Counterexample_zero, attractor_theorem21Counterexample_one, fun i ↦ ?_,
    fun i ↦ ?_, hasInteriorHole_attractor_theorem21Counterexample_zero,
    not_isConnected_frontier_attractor_theorem21Counterexample_zero, ?_, ?_⟩
  · fin_cases i <;> fin_cases j; exacts [
      ⟨[Sum.inl ⟨(0, 0), by decide⟩, Sum.inr (Sum.inl (0, 0))], by simp, ⟨rfl, rfl, trivial⟩, rfl⟩,
      ⟨[Sum.inl ⟨(0, 0), by decide⟩], by simp, ⟨rfl, trivial⟩, rfl⟩,
      ⟨[Sum.inr (Sum.inl (0, 0))], by simp, ⟨rfl, trivial⟩, rfl⟩,
      ⟨[Sum.inr (Sum.inr ())], by simp, ⟨rfl, trivial⟩, rfl⟩]
  · rcases e with _ | (_ | _) <;> exact injective_gdHomothety (by norm_num) _
  · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [attractor_theorem21Counterexample_zero, puncturedSquare]
      exact isConnected_gdSquare_sdiff_openSquare (by norm_num) (by norm_num) (by norm_num)
    · exact attractor_theorem21Counterexample_one ▸ isConnected_planarRect zero_le_one zero_le_one
  · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · exact attractor_theorem21Counterexample_zero ▸ interior_puncturedSquare_eq ▸
        ⟨gdPt (1 / 6) (1 / 6), by simp; norm_num⟩
    · exact attractor_theorem21Counterexample_one ▸ (interior_planarRect 0 1 0 1 ▸
        ⟨gdPt (1 / 2) (1 / 2), by simp; norm_num⟩)
  · rw [attractor_theorem21Counterexample_one]; rintro ⟨J, hJ, hJsub, hnot⟩
    exact hnot (jordanInside_subset_gdSquare hJ (hJsub.trans interior_subset))
  · rw [attractor_theorem21Counterexample_one, frontier, gdSquare,
      (isClosed_planarRect 0 1 0 1).closure_eq, interior_planarRect]
    exact isConnected_gdSquare_sdiff_openSquare le_rfl zero_le_one le_rfl

/-! ### Discrepancy 3: Theorem 2.4 Without Injectivity of `f_e` -/

/-- Embedding of `ℝ` onto `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def realLinePt (t : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ t)
@[simp] theorem realLinePt_ofLp (t : ℝ) (i : Fin 1) : (realLinePt t).ofLp i = t := rfl
private theorem isometry_realLinePt : Isometry realLinePt := Isometry.of_dist_eq fun s t ↦ by
  simp [dist_eq_norm, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
/-- Source 1-vertex, 2-edge middle-thirds Cantor GDIFS on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def theorem24SourceGDIFS : GraphDirectedIFS (Fin 1) (Fin 2) 1 where
  I _ := 0; T _ := 0; r _ := 1 / 3; edgesFrom_nonempty _ := ⟨0, Subsingleton.elim _ _⟩
  S | 0 => gdHomothety (1 / 3) (realLinePt 0) | 1 => gdHomothety (1 / 3) (realLinePt (2 / 3))
  r_pos _ := (by norm_num); r_lt_one _ := (by norm_num)
  lipschitzWith e := by fin_cases e <;> exact lipschitzWith_gdHomothety (by norm_num) _
/-- Target 1-vertex, 2-edge constant-map GDIFS (`f 0 = 0`, `f 1 = 1`) on `ℝ¹`. -/
noncomputable def theorem24TargetGDIFS : GraphDirectedIFS (Fin 1) (Fin 2) 1 where
  I _ := 0; T _ := 0; r _ := 1 / 3; edgesFrom_nonempty _ := ⟨0, Subsingleton.elim _ _⟩
  S | 0 => fun _ ↦ realLinePt 0 | 1 => fun _ ↦ realLinePt 1
  r_pos _ := (by norm_num); r_lt_one _ := (by norm_num)
  lipschitzWith e := by fin_cases e <;> exact (LipschitzWith.const _).weaken (by positivity)
private theorem biUnion_fin2_edges (G : GraphDirectedIFS (Fin 1) (Fin 2) 1)
    (K : Set (EuclideanSpace ℝ (Fin 1))) :
    (⋃ e ∈ gdEdgesFrom G.I 0, G.S e '' K) = G.S 0 '' K ∪ G.S 1 '' K := by
  ext p; simp [mem_gdEdgesFrom_iff, Fin.exists_fin_two, Subsingleton.elim (G.I _) 0]
/-- Attractor of `theorem24SourceGDIFS` is the embedded middle-thirds Cantor set. -/
theorem attractor_theorem24SourceGDIFS :
    theorem24SourceGDIFS.attractor 0 = realLinePt '' cantorSet := by
  refine congr_fun
    (attractor_eq_of_fixed theorem24SourceGDIFS (fun _ ↦ realLinePt '' cantorSet) fun i ↦ ?_) 0
  rw [Subsingleton.elim i 0, biUnion_fin2_edges]
  refine ⟨⟨realLinePt 0, 0, zero_mem_cantorSet, rfl⟩,
    isCompact_cantorSet.image isometry_realLinePt.continuous, ?_⟩
  have h0 : theorem24SourceGDIFS.S 0 ∘ realLinePt = realLinePt ∘ (· / 3) := by
    funext s; ext j; fin_cases j; simp [theorem24SourceGDIFS, gdHomothety]; ring
  have h1 : theorem24SourceGDIFS.S 1 ∘ realLinePt = realLinePt ∘ fun s ↦ (2 + s) / 3 := by
    funext s; ext j; fin_cases j; simp [theorem24SourceGDIFS, gdHomothety]; ring
  rw [← image_comp, ← image_comp, h0, h1, image_comp, image_comp, ← image_union,
    ← cantorSet_eq_union_halves]
/-- Attractor of `theorem24TargetGDIFS` is the two-point set `{0, 1}`. -/
theorem attractor_theorem24TargetGDIFS :
    theorem24TargetGDIFS.attractor 0 = {realLinePt 0, realLinePt 1} := by
  refine congr_fun (attractor_eq_of_fixed theorem24TargetGDIFS
    (fun _ ↦ {realLinePt 0, realLinePt 1}) fun i ↦ ?_) 0
  rw [Subsingleton.elim i 0, biUnion_fin2_edges]
  refine ⟨⟨realLinePt 0, Or.inl rfl⟩, isCompact_singleton.insert _, ?_⟩
  ext p; simp [theorem24TargetGDIFS]; tauto
/-- `theorem24SourceGDIFS` satisfies the Strong Separation Condition. -/
theorem satisfiesSSC_theorem24SourceGDIFS : theorem24SourceGDIFS.SatisfiesSSC := by
  intro _ e e' _ _ hne; rw [disjoint_left]; rintro p ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, hp⟩
  rw [Subsingleton.elim (theorem24SourceGDIFS.T e) 0, attractor_theorem24SourceGDIFS] at hq₁
  rw [Subsingleton.elim (theorem24SourceGDIFS.T e') 0, attractor_theorem24SourceGDIFS] at hq₂
  rcases hq₁ with ⟨s₁, hs₁, rfl⟩; rcases hq₂ with ⟨s₂, hs₂, rfl⟩
  have hb₁ := cantorSet_subset_unitInterval hs₁; have hb₂ := cantorSet_subset_unitInterval hs₂
  have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) hp
  fin_cases e <;> fin_cases e' <;> first
    | exact hne rfl
    | (simp only [theorem24SourceGDIFS, gdHomothety, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        realLinePt_ofLp] at h0; linarith [hb₁.1, hb₁.2, hb₂.1, hb₂.2])
/-- `theorem24TargetGDIFS` satisfies the Strong Separation Condition. -/
theorem satisfiesSSC_theorem24TargetGDIFS : theorem24TargetGDIFS.SatisfiesSSC := by
  intro _ e e' _ _ hne; rw [disjoint_left]; rintro p ⟨_, _, rfl⟩ ⟨_, _, hp⟩
  have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) hp
  fin_cases e <;> fin_cases e' <;> first | exact hne rfl | simp [theorem24TargetGDIFS] at h0
/-- The Cantor attractor of `theorem24SourceGDIFS` is uncountable. -/
theorem not_countable_attractor_theorem24SourceGDIFS :
    ¬ (theorem24SourceGDIFS.attractor 0).Countable := by
  rw [attractor_theorem24SourceGDIFS]; intro hcount
  have hcantor : cantorSet.Countable := (preimage_image_eq cantorSet isometry_realLinePt.injective)
    ▸ hcount.preimage isometry_realLinePt.injective
  obtain ⟨f, hf⟩ := (Set.countable_iff_exists_surjective ⟨0, zero_mem_cantorSet⟩).mp hcantor
  obtain ⟨k, hk⟩ := hf (cantorSetEquivNatToBool.symm fun n ↦ !(cantorSetEquivNatToBool (f n) n))
  have hdiag := congr_fun (congr_arg cantorSetEquivNatToBool hk) k; simp at hdiag

/-- Pair of strongly connected SSC GDIFSs on the same graph where the source is bi-Lipschitz
(`l = r = 1/3`) and the target has constant contractions (`l' = 1/3 ≤ l`), yet no bijection exists
between their attractors (`Infinite` vs `Finite`). -/
theorem theorem_2_4_counterexample : theorem24SourceGDIFS.I = theorem24TargetGDIFS.I ∧
    theorem24SourceGDIFS.T = theorem24TargetGDIFS.T ∧
    IsStronglyConnected theorem24SourceGDIFS.I theorem24SourceGDIFS.T ∧
    (∀ e x y, (1 / 3 : ℝ) * ‖x - y‖ ≤ ‖theorem24SourceGDIFS.S e x - theorem24SourceGDIFS.S e y‖ ∧
      ‖theorem24SourceGDIFS.S e x - theorem24SourceGDIFS.S e y‖ ≤ (1 / 3 : ℝ) * ‖x - y‖) ∧
    (∀ e x y, ‖theorem24TargetGDIFS.S e x - theorem24TargetGDIFS.S e y‖ ≤ (1 / 3 : ℝ) * ‖x - y‖) ∧
    theorem24SourceGDIFS.SatisfiesSSC ∧ theorem24TargetGDIFS.SatisfiesSSC ∧
    (theorem24SourceGDIFS.attractor 0).Infinite ∧ (theorem24TargetGDIFS.attractor 0).Finite ∧
    IsEmpty (theorem24SourceGDIFS.attractor 0 ≃ theorem24TargetGDIFS.attractor 0) := by
  have hfin : (theorem24TargetGDIFS.attractor 0).Finite :=
    attractor_theorem24TargetGDIFS ▸ (Set.finite_singleton (realLinePt 1)).insert (realLinePt 0)
  refine ⟨rfl, rfl,
    fun _ _ ↦ ⟨[0], List.cons_ne_nil _ _, ⟨Subsingleton.elim _ _, trivial⟩, Subsingleton.elim _ _⟩,
    fun e x y ↦ ?_, fun e x y ↦ ?_, satisfiesSSC_theorem24SourceGDIFS,
    satisfiesSSC_theorem24TargetGDIFS,
    fun h ↦ not_countable_attractor_theorem24SourceGDIFS h.countable, hfin,
    ⟨fun e ↦ not_countable_attractor_theorem24SourceGDIFS <| Set.countable_coe_iff.mp
      (e.countable_iff.mpr (Set.countable_coe_iff.mpr hfin.countable))⟩⟩
  · have heq : ‖theorem24SourceGDIFS.S e x - theorem24SourceGDIFS.S e y‖ = (1 / 3 : ℝ) * ‖x - y‖ :=
      by fin_cases e <;> simpa [theorem24SourceGDIFS, dist_eq_norm,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] using dist_gdHomothety (1 / 3) _ x y
    exact ⟨heq.ge, heq.le⟩
  · fin_cases e <;> simp only [theorem24TargetGDIFS, sub_self, norm_zero] <;> positivity

/-! ### Discrepancy 2(i): Literal Theorem 2.1(i) Under `HasHole` (`main.tex` line 292) -/

private theorem convex_planarOpenRect (a₁ a₂ b₁ b₂ : ℝ) :
    Convex ℝ (planarOpenRect a₁ a₂ b₁ b₂) :=
  ((convex_Ioo a₁ a₂).prod (convex_Ioo b₁ b₂)).linear_preimage planarProdEquiv.toLinearMap

private theorem frontier_planarOpenRect (a₁ a₂ b₁ b₂ : ℝ) (ha : a₁ < a₂) (hb : b₁ < b₂) :
    frontier (planarOpenRect a₁ a₂ b₁ b₂) =
      planarRect a₁ a₂ b₁ b₂ \ planarOpenRect a₁ a₂ b₁ b₂ := by
  have heq_cl : closure (planarOpenRect a₁ a₂ b₁ b₂) = planarRect a₁ a₂ b₁ b₂ := by
    change closure (planarProdEquiv.toHomeomorph ⁻¹' (Ioo a₁ a₂ ×ˢ Ioo b₁ b₂)) = _
    rw [← planarProdEquiv.toHomeomorph.preimage_closure, closure_prod_eq,
      closure_Ioo ha.ne, closure_Ioo hb.ne]
    rfl
  rw [(isOpen_planarOpenRect a₁ a₂ b₁ b₂).frontier_eq, heq_cl]

private theorem isJordanCurve_and_inside_planarOpenRect {a₁ a₂ b₁ b₂ : ℝ}
    (ha : a₁ < a₂) (hb : b₁ < b₂) :
    TauCeti.IsJordanCurve (planarEquiv '' (planarRect a₁ a₂ b₁ b₂ \ planarOpenRect a₁ a₂ b₁ b₂)) ∧
      planarEquiv ⁻¹' TauCeti.jordanInside
          (planarEquiv '' (planarRect a₁ a₂ b₁ b₂ \ planarOpenRect a₁ a₂ b₁ b₂)) =
        planarOpenRect a₁ a₂ b₁ b₂ := by
  let U : Set ℂ := planarEquiv '' planarOpenRect a₁ a₂ b₁ b₂
  have hU_conv : Convex ℝ U :=
    (convex_planarOpenRect a₁ a₂ b₁ b₂).linear_image planarIsometry.toLinearMap
  have hU_open : IsOpen U := planarEquiv.isOpen_image.mpr (isOpen_planarOpenRect a₁ a₂ b₁ b₂)
  have hU_ne : U.Nonempty := ⟨planarEquiv (gdPt ((a₁ + a₂) / 2) ((b₁ + b₂) / 2)),
    mem_image_of_mem _ <| mem_planarOpenRect_iff.mpr
      ⟨⟨by simp only [gdPt_ofLp_zero]; linarith, by simp only [gdPt_ofLp_zero]; linarith⟩,
       ⟨by simp only [gdPt_ofLp_one]; linarith, by simp only [gdPt_ofLp_one]; linarith⟩⟩⟩
  have hU_bdd : Bornology.IsBounded U :=
    ((isCompact_planarRect a₁ a₂ b₁ b₂).image planarEquiv.continuous).isBounded.subset <|
      image_mono fun _ hp ↦ by
        rw [mem_planarOpenRect_iff] at hp
        exact mem_planarRect_iff.mpr ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩
  have hdom : TauCeti.IsJordanDomain U :=
    TauCeti.isJordanDomain_of_convex hU_conv hU_open hU_ne hU_bdd
  have hfr_eq :
      frontier U = planarEquiv '' (planarRect a₁ a₂ b₁ b₂ \ planarOpenRect a₁ a₂ b₁ b₂) := by
    rw [← planarEquiv.image_frontier, frontier_planarOpenRect a₁ a₂ b₁ b₂ ha hb]
  refine ⟨hfr_eq ▸ hdom.isJordanCurve_frontier, ?_⟩
  rw [← hfr_eq, hdom.jordanInside_frontier]
  exact planarEquiv.preimage_image _

/-- Eight unit cells in $\{0, 1, 2, 3\}^2$ enclosing the central square $[1, 2]^2$ at pinch vertices
$(2, 1)$ and $(2, 2)$ so that $L$ and its horizontal mirror cover $[0, 4]^2$. -/
def pinchedTileCells : Finset (Fin 4 × Fin 4) :=
  {(0, 0), (1, 0), (0, 1), (2, 1), (0, 2), (1, 2), (0, 3), (1, 3)}

/-- Union of the eight $1 \times 1$ squares `q ∈ pinchedTileCells` inside $[0, 4]^2$, a connected
compact set with nonempty interior and a boundary-pinched hole $[1, 2]^2$. -/
noncomputable def pinchedTile : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ q ∈ pinchedTileCells, planarRect q.1.val (q.1.val + 1) q.2.val (q.2.val + 1)

/-- Horizontal reflection $(x, y) \mapsto (4 - x, y)$ on $\mathbb{R}^2$. -/
noncomputable def pinchedTileFlip (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  gdPt (4 - p.ofLp 0) (p.ofLp 1)

private theorem isometry_pinchedTileFlip : Isometry pinchedTileFlip :=
  Isometry.of_dist_eq fun p q ↦ by
    have hsq : dist (pinchedTileFlip p) (pinchedTileFlip q) ^ 2 = dist p q ^ 2 := by
      rw [dist_sq_fin2, dist_sq_fin2]
      simp only [pinchedTileFlip, gdPt_ofLp_zero, gdPt_ofLp_one]
      ring
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq

/-- Edge index `(q, flip)` with `q ∈ pinchedTileCells` and `flip ∈ Bool` for the 1-vertex 16-map
self-similar planar GDIFS generating `pinchedTile`. -/
abbrev Theorem21HoleEdge : Type := {q : Fin 4 × Fin 4 // q ∈ pinchedTileCells} × Bool

/-- Similarity mapping $[0, 4]^2$ to $[q_1, q_1+1] \times [q_2, q_2+1]$, optionally preceded by a
horizontal flip $(x, y) \mapsto (4 - x, y)$. -/
noncomputable def pinchedTileStep (q : Fin 4 × Fin 4) (flip : Bool)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (1 / 4 : ℝ) • (if flip then pinchedTileFlip p else p) + gdPt (q.1.val : ℝ) (q.2.val : ℝ)

theorem pinchedTileStep_lipschitz (q : Fin 4 × Fin 4) (flip : Bool) :
    LipschitzWith (Real.toNNReal (1 / 4)) (pinchedTileStep q flip) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal (1 / 4) (by norm_num)]
  have hd : dist (pinchedTileStep q flip x) (pinchedTileStep q flip y) =
      (1 / 4 : ℝ) * dist (if flip then pinchedTileFlip x else x)
        (if flip then pinchedTileFlip y else y) := by
    simp only [pinchedTileStep, dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  rw [hd]
  cases flip with
  | false => exact le_rfl
  | true => simp [isometry_pinchedTileFlip.dist_eq]

/-- Strongly connected 1-vertex 16-map planar self-similar GDIFS with similarity ratio $1/4$ whose
attractor is `pinchedTile`. -/
noncomputable def theorem21HoleCounterexample :
    GraphDirectedIFS (Fin 1) Theorem21HoleEdge 2 where
  I _ := 0
  T _ := 0
  S e := pinchedTileStep e.1.1 e.2
  r _ := 1 / 4
  edgesFrom_nonempty i :=
    ⟨(⟨(0, 0), by decide⟩, false), mem_gdEdgesFrom_iff.mpr (Subsingleton.elim 0 i)⟩
  r_pos _ := by norm_num
  r_lt_one _ := by norm_num
  lipschitzWith e := pinchedTileStep_lipschitz e.1.1 e.2

private theorem theorem21HoleCounterexample_S (e : Theorem21HoleEdge) :
    theorem21HoleCounterexample.S e = pinchedTileStep e.1.1 e.2 := rfl

private theorem theorem21HoleCounterexample_I (e : Theorem21HoleEdge) :
    theorem21HoleCounterexample.I e = 0 := rfl

private theorem mem_pinchedTileCells_dichotomy (q : Fin 4 × Fin 4) :
    q ∈ pinchedTileCells ∨ (⟨3 - q.1.val, by omega⟩, q.2) ∈ pinchedTileCells := by
  rcases q with ⟨x, y⟩; fin_cases x <;> fin_cases y <;> decide

private theorem not_mem_pinchedTileCells_and_flip (q : Fin 4 × Fin 4)
    (hq : q ∈ pinchedTileCells) :
    (⟨3 - q.1.val, by omega⟩, q.2) ∉ pinchedTileCells := by
  rcases q with ⟨x, y⟩; fin_cases x <;> fin_cases y <;> simp_all [pinchedTileCells]

private theorem pinchedTile_union_flip :
    pinchedTile ∪ pinchedTileFlip '' pinchedTile = planarRect 0 4 0 4 := by
  have hflip_rect : ∀ a₁ a₂ b₁ b₂ : ℝ,
      pinchedTileFlip '' planarRect a₁ a₂ b₁ b₂ = planarRect (4 - a₂) (4 - a₁) b₁ b₂ := by
    intro a₁ a₂ b₁ b₂; ext p
    simp only [mem_image, mem_planarRect_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hz, rfl⟩
      simp only [pinchedTileFlip, gdPt_ofLp_zero, gdPt_ofLp_one]
      exact ⟨⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩, hz.2⟩
    · intro hp
      refine ⟨gdPt (4 - p.ofLp 0) (p.ofLp 1), ?_, ext_fin2 (by simp [pinchedTileFlip])
        (by simp [pinchedTileFlip])⟩
      simp only [gdPt_ofLp_zero, gdPt_ofLp_one]
      exact ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
  ext p
  refine ⟨?_, ?_⟩
  · rintro (hp | ⟨z, hz, rfl⟩)
    · obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.mp hp
      rw [mem_planarRect_iff] at hpq ⊢
      have hx : (q.1.val : ℝ) ≤ 3 := by exact_mod_cast Nat.le_pred_of_lt q.1.isLt
      have hy : (q.2.val : ℝ) ≤ 3 := by exact_mod_cast Nat.le_pred_of_lt q.2.isLt
      have hnx : (0 : ℝ) ≤ q.1.val := Nat.cast_nonneg _
      have hny : (0 : ℝ) ≤ q.2.val := Nat.cast_nonneg _
      exact ⟨⟨by linarith [hpq.1.1, hnx], by linarith [hpq.1.2]⟩,
        ⟨by linarith [hpq.2.1, hny], by linarith [hpq.2.2]⟩⟩
    · obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.mp hz
      have hfq : pinchedTileFlip z ∈ planarRect (4 - (q.1.val + 1)) (4 - q.1.val)
          q.2.val (q.2.val + 1) := by
        rw [← hflip_rect]; exact mem_image_of_mem _ hzq
      rw [mem_planarRect_iff] at hfq ⊢
      have hx : (q.1.val : ℝ) ≤ 3 := by exact_mod_cast Nat.le_pred_of_lt q.1.isLt
      have hy : (q.2.val : ℝ) ≤ 3 := by exact_mod_cast Nat.le_pred_of_lt q.2.isLt
      have hnx : (0 : ℝ) ≤ q.1.val := Nat.cast_nonneg _
      have hny : (0 : ℝ) ≤ q.2.val := Nat.cast_nonneg _
      exact ⟨⟨by linarith [hfq.1.1], by linarith [hfq.1.2, hnx]⟩,
        ⟨by linarith [hfq.2.1, hny], by linarith [hfq.2.2]⟩⟩
  · intro hp
    rw [mem_planarRect_iff] at hp
    let ix : ℕ := min 3 (Nat.floor (p.ofLp 0))
    let iy : ℕ := min 3 (Nat.floor (p.ofLp 1))
    have hix_lt : ix < 4 := by omega
    have hiy_lt : iy < 4 := by omega
    have hcell_bound : ∀ (t : ℝ), 0 ≤ t → t ≤ 4 →
        ((min 3 (Nat.floor t) : ℕ) : ℝ) ≤ t ∧ t ≤ ((min 3 (Nat.floor t) : ℕ) : ℝ) + 1 := by
      intro t ht0 ht4
      by_cases hfl : Nat.floor t ≤ 3
      · rw [min_eq_right hfl]
        exact ⟨Nat.floor_le ht0, (Nat.lt_floor_add_one t).le⟩
      · have h3 : (3 : ℕ) ≤ Nat.floor t := by omega
        rw [min_eq_left h3]; norm_num
        have : (3 : ℝ) < Nat.floor t := by exact_mod_cast Nat.lt_of_not_le hfl
        exact ⟨by linarith [Nat.floor_le ht0], ht4⟩
    have hx_b := hcell_bound (p.ofLp 0) hp.1.1 hp.1.2
    have hy_b := hcell_bound (p.ofLp 1) hp.2.1 hp.2.2
    let q : Fin 4 × Fin 4 := (⟨ix, hix_lt⟩, ⟨iy, hiy_lt⟩)
    rcases mem_pinchedTileCells_dichotomy q with hq | hfq
    · exact Or.inl (mem_iUnion₂.mpr ⟨q, hq, mem_planarRect_iff.mpr ⟨hx_b, hy_b⟩⟩)
    · refine Or.inr ⟨pinchedTileFlip p, mem_iUnion₂.mpr ⟨_, hfq, mem_planarRect_iff.mpr ⟨?_, ?_⟩⟩,
          ext_fin2 (by simp [pinchedTileFlip]) (by simp [pinchedTileFlip])⟩
      · have hix_le : ix ≤ 3 := Nat.min_le_left _ _
        have hcast : ((3 - ix : ℕ) : ℝ) = 3 - (ix : ℝ) := by
          rw [Nat.cast_sub hix_le]; norm_num
        simp only [pinchedTileFlip, gdPt_ofLp_zero]
        change ((3 - ix : ℕ) : ℝ) ≤ 4 - p.ofLp 0 ∧ 4 - p.ofLp 0 ≤ ((3 - ix : ℕ) : ℝ) + 1
        rw [hcast]
        exact ⟨by linarith [hx_b.2], by linarith [hx_b.1]⟩
      · simp only [pinchedTileFlip, gdPt_ofLp_one]
        exact hy_b

/-- Attractor of `theorem21HoleCounterexample` equals `pinchedTile`. -/
theorem attractor_theorem21HoleCounterexample :
    theorem21HoleCounterexample.attractor 0 = pinchedTile := by
  refine congr_fun
    (attractor_eq_of_fixed theorem21HoleCounterexample (fun _ ↦ pinchedTile) fun i ↦ ?_) 0
  have hne : pinchedTile.Nonempty :=
    ⟨gdPt 0 0, mem_iUnion₂.mpr ⟨(0, 0), by decide, by simp⟩⟩
  have hcpt : IsCompact pinchedTile :=
    pinchedTileCells.finite_toSet.isCompact_biUnion fun q _ ↦ isCompact_planarRect _ _ _ _
  refine ⟨hne, hcpt, ?_⟩
  have himg : ∀ q : Fin 4 × Fin 4, ∀ hq : q ∈ pinchedTileCells,
      theorem21HoleCounterexample.S (⟨q, hq⟩, false) '' pinchedTile ∪
        theorem21HoleCounterexample.S (⟨q, hq⟩, true) '' pinchedTile =
        planarRect q.1.val (q.1.val + 1) q.2.val (q.2.val + 1) := fun q hq ↦ by
    have hmap : ∀ (b : Bool) (S : Set (EuclideanSpace ℝ (Fin 2))),
        theorem21HoleCounterexample.S (⟨q, hq⟩, b) '' S =
          gdHomothety (1 / 4) (gdPt (q.1.val : ℝ) (q.2.val : ℝ)) ''
            (if b then pinchedTileFlip '' S else S) := by
      intro b S; ext z
      rw [theorem21HoleCounterexample_S]
      cases b <;> simp [pinchedTileStep, gdHomothety, mem_image]
    rw [hmap false, hmap true]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← image_union, pinchedTile_union_flip, image_gdHomothety_planarRect (by norm_num)]
    congr 1 <;> ring
  ext z
  simp only [mem_iUnion, mem_gdEdgesFrom_iff, Prod.exists, Bool.exists_bool,
    theorem21HoleCounterexample_I, Subsingleton.elim i 0]
  constructor
  · intro hz
    obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.mp hz
    rw [← himg q hq] at hzq
    rcases hzq with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · exact ⟨⟨q, hq⟩, Or.inl ⟨trivial, w, hw, rfl⟩⟩
    · exact ⟨⟨q, hq⟩, Or.inr ⟨trivial, w, hw, rfl⟩⟩
  · rintro ⟨⟨q, hq⟩, ⟨_, w, hw, rfl⟩ | ⟨_, w, hw, rfl⟩⟩
    · exact mem_iUnion₂.mpr ⟨q, hq, (himg q hq) ▸ Or.inl ⟨w, hw, rfl⟩⟩
    · exact mem_iUnion₂.mpr ⟨q, hq, (himg q hq) ▸ Or.inr ⟨w, hw, rfl⟩⟩

private theorem satisfiesOSC_theorem21HoleCounterexample :
    theorem21HoleCounterexample.SatisfiesOSC := by
  let U₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋃ q ∈ pinchedTileCells, planarOpenRect q.1.val (q.1.val + 1) q.2.val (q.2.val + 1)
  have hU₀_open : IsOpen U₀ :=
    isOpen_biUnion fun q _ ↦ isOpen_planarOpenRect _ _ _ _
  have hU₀_ne : U₀.Nonempty :=
    ⟨gdPt (1 / 2) (1 / 2), mem_iUnion₂.mpr ⟨(0, 0), by decide, by simp; norm_num⟩⟩
  have hU₀_sub_4 : U₀ ⊆ planarOpenRect 0 4 0 4 := fun p hp ↦ by
    obtain ⟨q, _, hpq⟩ := mem_iUnion₂.mp hp
    rw [mem_planarOpenRect_iff] at hpq ⊢
    have hx : (q.1.val : ℝ) ≤ 3 := by exact_mod_cast Nat.le_pred_of_lt q.1.isLt
    have hy : (q.2.val : ℝ) ≤ 3 := by exact_mod_cast Nat.le_pred_of_lt q.2.isLt
    exact ⟨⟨by linarith [hpq.1.1, (Nat.cast_nonneg q.1.val : (0 : ℝ) ≤ _)], by linarith [hpq.1.2]⟩,
      ⟨by linarith [hpq.2.1, (Nat.cast_nonneg q.2.val : (0 : ℝ) ≤ _)], by linarith [hpq.2.2]⟩⟩
  have hU₀_bdd : Bornology.IsBounded U₀ :=
    (isCompact_planarRect 0 4 0 4).isBounded.subset fun p hp ↦ by
      have hp4 := mem_planarOpenRect_iff.mp (hU₀_sub_4 hp)
      exact mem_planarRect_iff.mpr ⟨⟨hp4.1.1.le, hp4.1.2.le⟩, ⟨hp4.2.1.le, hp4.2.2.le⟩⟩
  have hstep_sub : ∀ (e : Theorem21HoleEdge),
      theorem21HoleCounterexample.S e '' U₀ ⊆
        planarOpenRect e.1.1.1.val (e.1.1.1.val + 1) e.1.1.2.val (e.1.1.2.val + 1) := by
    rintro ⟨⟨q, hq⟩, b⟩ _ ⟨p, hp, rfl⟩
    have hp4 := mem_planarOpenRect_iff.mp (hU₀_sub_4 hp)
    rw [theorem21HoleCounterexample_S, mem_planarOpenRect_iff]
    cases b with
    | false =>
        simp only [pinchedTileStep, Bool.false_eq_true, ↓reduceIte, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, gdPt_ofLp_zero, gdPt_ofLp_one]
        exact ⟨⟨by linarith [hp4.1.1], by linarith [hp4.1.2]⟩,
          ⟨by linarith [hp4.2.1], by linarith [hp4.2.2]⟩⟩
    | true =>
        simp only [pinchedTileStep, ↓reduceIte, pinchedTileFlip, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, gdPt_ofLp_zero, gdPt_ofLp_one]
        exact ⟨⟨by linarith [hp4.1.2], by linarith [hp4.1.1]⟩,
          ⟨by linarith [hp4.2.1], by linarith [hp4.2.2]⟩⟩
  have hflip_disj : Disjoint U₀ (pinchedTileFlip '' U₀) := by
    rw [disjoint_left]
    rintro p hp ⟨z, hz, rfl⟩
    obtain ⟨q₁, hq₁, hpq₁⟩ := mem_iUnion₂.mp hp
    obtain ⟨q₂, hq₂, hzq₂⟩ := mem_iUnion₂.mp hz
    rw [mem_planarOpenRect_iff] at hpq₁ hzq₂
    simp only [pinchedTileFlip, gdPt_ofLp_zero, gdPt_ofLp_one] at hpq₁
    have h1 : q₂.1.val + q₁.1.val < 4 := by
      have : (q₂.1.val : ℝ) + q₁.1.val < 4 := by linarith [hpq₁.1.1, hzq₂.1.2]
      exact_mod_cast this
    have h2 : 2 < q₁.1.val + q₂.1.val := by
      have : (2 : ℝ) < (q₁.1.val : ℝ) + q₂.1.val := by linarith [hpq₁.1.2, hzq₂.1.1]
      exact_mod_cast this
    have hy1 : q₁.2.val < q₂.2.val + 1 := by exact_mod_cast (hpq₁.2.1.trans hzq₂.2.2)
    have hy2 : q₂.2.val < q₁.2.val + 1 := by exact_mod_cast (hzq₂.2.1.trans hpq₁.2.2)
    have hq_eq : q₂ = (⟨3 - q₁.1.val, by omega⟩, q₁.2) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    exact not_mem_pinchedTileCells_and_flip q₁ hq₁ (hq_eq ▸ hq₂)
  refine ⟨fun _ ↦ U₀, fun _ ↦ ⟨hU₀_open, hU₀_bdd, hU₀_ne⟩, fun _ e _ z hz ↦
      mem_iUnion₂.mpr ⟨e.1.1, e.1.2, hstep_sub e hz⟩, fun _ e₁ _ e₂ _ hne ↦ ?_⟩
  rw [disjoint_left]
  intro z hz₁ hz₂
  have h1 := mem_planarOpenRect_iff.mp (hstep_sub e₁ hz₁)
  have h2 := mem_planarOpenRect_iff.mp (hstep_sub e₂ hz₂)
  have hx1 : e₁.1.1.1.val < e₂.1.1.1.val + 1 := by exact_mod_cast (h1.1.1.trans h2.1.2)
  have hx2 : e₂.1.1.1.val < e₁.1.1.1.val + 1 := by exact_mod_cast (h2.1.1.trans h1.1.2)
  have hy1 : e₁.1.1.2.val < e₂.1.1.2.val + 1 := by exact_mod_cast (h1.2.1.trans h2.2.2)
  have hy2 : e₂.1.1.2.val < e₁.1.1.2.val + 1 := by exact_mod_cast (h2.2.1.trans h1.2.2)
  have hq_eq : e₁.1 = e₂.1 :=
    Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  rcases hz₁ with ⟨p₁, hp₁, hzp₁⟩
  rcases hz₂ with ⟨p₂, hp₂, hzp₂⟩
  have hb_ne : e₁.2 ≠ e₂.2 := fun hb ↦ hne (Prod.ext hq_eq hb)
  have hsame : (if e₁.2 then pinchedTileFlip p₁ else p₁) =
      (if e₂.2 then pinchedTileFlip p₂ else p₂) := by
    have hdiff := hzp₁.trans hzp₂.symm
    rw [theorem21HoleCounterexample_S, theorem21HoleCounterexample_S, pinchedTileStep,
      pinchedTileStep, hq_eq] at hdiff
    exact (smul_right_inj (by norm_num : (1 / 4 : ℝ) ≠ 0)).mp (add_right_cancel hdiff)
  rcases b1 : e₁.2 <;> rcases b2 : e₂.2 with _ | _
  · exact hb_ne (b1.trans b2.symm)
  · rw [b1, b2] at hsame; simp only [Bool.false_eq_true, ↓reduceIte] at hsame
    exact disjoint_left.mp hflip_disj hp₁ (hsame ▸ mem_image_of_mem _ hp₂)
  · rw [b1, b2] at hsame; simp only [Bool.false_eq_true, ↓reduceIte] at hsame
    exact disjoint_left.mp hflip_disj hp₂ (hsame.symm ▸ mem_image_of_mem _ hp₁)
  · exact hb_ne (b1.trans b2.symm)

private theorem isConnected_pinchedTile : IsConnected pinchedTile := by
  let cell : Fin 4 × Fin 4 → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun q ↦ planarRect q.1.val (q.1.val + 1) q.2.val (q.2.val + 1)
  have hc : ∀ q : Fin 4 × Fin 4, IsConnected (cell q) := fun q ↦
    isConnected_planarRect (by linarith) (by linarith)
  have hc00_10 : IsConnected (cell (0, 0) ∪ cell (1, 0)) :=
    (hc (0, 0)).union ⟨gdPt 1 0, by simp [cell]⟩ (hc (1, 0))
  have hc21 : IsConnected (cell (0, 0) ∪ cell (1, 0) ∪ cell (2, 1)) :=
    hc00_10.union ⟨gdPt 2 1, Or.inr (by simp [cell]; norm_num), by simp [cell]⟩ (hc (2, 1))
  have hc12 : IsConnected (cell (0, 0) ∪ cell (1, 0) ∪ cell (2, 1) ∪ cell (1, 2)) :=
    hc21.union ⟨gdPt 2 2, Or.inr (by simp [cell]; norm_num), by simp [cell]; norm_num⟩ (hc (1, 2))
  have hc01 : IsConnected
      (cell (0, 0) ∪ cell (1, 0) ∪ cell (2, 1) ∪ cell (1, 2) ∪ cell (0, 1)) :=
    hc12.union ⟨gdPt 0 1, Or.inl (Or.inl (Or.inl (by simp [cell]))),
      by simp [cell]⟩ (hc (0, 1))
  have hc02 : IsConnected
      (cell (0, 0) ∪ cell (1, 0) ∪ cell (2, 1) ∪ cell (1, 2) ∪ cell (0, 1) ∪ cell (0, 2)) :=
    hc01.union ⟨gdPt 0 2, Or.inr (by simp [cell]; norm_num), by simp [cell]⟩ (hc (0, 2))
  have hc03 : IsConnected (cell (0, 0) ∪ cell (1, 0) ∪ cell (2, 1) ∪ cell (1, 2) ∪
      cell (0, 1) ∪ cell (0, 2) ∪ cell (0, 3)) :=
    hc02.union ⟨gdPt 0 3, Or.inr (by simp [cell]; norm_num), by simp [cell]⟩ (hc (0, 3))
  have hfin : IsConnected (cell (0, 0) ∪ cell (1, 0) ∪ cell (2, 1) ∪ cell (1, 2) ∪
      cell (0, 1) ∪ cell (0, 2) ∪ cell (0, 3) ∪ cell (1, 3)) :=
    hc03.union ⟨gdPt 1 3, Or.inr (by simp [cell]), by simp [cell]⟩ (hc (1, 3))
  have hunion_eq : pinchedTile =
      cell (0, 0) ∪ cell (1, 0) ∪ cell (2, 1) ∪ cell (1, 2) ∪
        cell (0, 1) ∪ cell (0, 2) ∪ cell (0, 3) ∪ cell (1, 3) := by
    ext p
    simp only [pinchedTile, mem_iUnion, pinchedTileCells, Finset.mem_insert,
      Finset.mem_singleton, mem_union, cell]
    constructor
    · rintro ⟨q, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, hp⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hp))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hp))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hp)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hp)))))
      · exact Or.inl (Or.inl (Or.inr hp))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hp))))
      · exact Or.inl (Or.inr hp)
      · exact Or.inr hp
    · rintro (((((((hp | hp) | hp) | hp) | hp) | hp) | hp) | hp)
      · exact ⟨(0, 0), by decide, hp⟩
      · exact ⟨(1, 0), by decide, hp⟩
      · exact ⟨(2, 1), by decide, hp⟩
      · exact ⟨(1, 2), by decide, hp⟩
      · exact ⟨(0, 1), by decide, hp⟩
      · exact ⟨(0, 2), by decide, hp⟩
      · exact ⟨(0, 3), by decide, hp⟩
      · exact ⟨(1, 3), by decide, hp⟩
  exact hunion_eq ▸ hfin

/-- Strongly connected 1-vertex planar OSC GDIFS with injective contractions whose unique
attractor `pinchedTile` is connected with nonempty interior and satisfies `¬ HasInteriorHole`,
yet satisfies `HasHole` via the pinched hole $\partial([1, 2]^2) \subseteq L$ (`main.tex` line
292), refuting the literal statement of Theorem 2.1(i). -/
theorem theorem_2_1_i_counterexample :
    IsStronglyConnected theorem21HoleCounterexample.I theorem21HoleCounterexample.T ∧
      theorem21HoleCounterexample.SatisfiesOSC ∧
      (∀ e, Function.Injective (theorem21HoleCounterexample.S e)) ∧
      theorem21HoleCounterexample.attractor 0 = pinchedTile ∧
      (∀ i, IsConnected (theorem21HoleCounterexample.attractor i)) ∧
      (∀ i, (interior (theorem21HoleCounterexample.attractor i)).Nonempty) ∧
      (∀ i, HasHole (theorem21HoleCounterexample.attractor i)) ∧
      ¬ HasInteriorHole (theorem21HoleCounterexample.attractor 0) := by
  have hinj : ∀ e, Function.Injective (theorem21HoleCounterexample.S e) := fun e x y hxy ↦ by
    change pinchedTileStep e.1.1 e.2 x = pinchedTileStep e.1.1 e.2 y at hxy
    simp only [pinchedTileStep] at hxy
    have hsm : (if e.2 then pinchedTileFlip x else x) =
        (if e.2 then pinchedTileFlip y else y) :=
      (smul_right_inj (by norm_num : (1 / 4 : ℝ) ≠ 0)).mp (add_right_cancel hxy)
    cases b : e.2 <;> simp only [b, Bool.false_eq_true, ↓reduceIte] at hsm
    · exact hsm
    · exact isometry_pinchedTileFlip.injective hsm
  have hattr : ∀ i : Fin 1, theorem21HoleCounterexample.attractor i = pinchedTile := fun i ↦
    Subsingleton.elim i 0 ▸ attractor_theorem21HoleCounterexample
  have hconn : ∀ i : Fin 1, IsConnected (theorem21HoleCounterexample.attractor i) := fun i ↦
    hattr i ▸ isConnected_pinchedTile
  have hint0 : (interior pinchedTile).Nonempty := by
    have hsub : planarRect 0 1 0 1 ⊆ pinchedTile := fun p hp ↦
      mem_iUnion₂.mpr ⟨(0, 0), by decide, by simpa using hp⟩
    refine ⟨gdPt (1 / 2) (1 / 2), interior_mono hsub ?_⟩
    rw [interior_planarRect 0 1 0 1]; simp; norm_num
  have hne_int : ∃ i : Fin 1, (interior (theorem21HoleCounterexample.attractor i)).Nonempty :=
    ⟨0, hattr 0 ▸ hint0⟩
  have hhole : HasHole pinchedTile := by
    obtain ⟨hJ, hJin⟩ := isJordanCurve_and_inside_planarOpenRect
      (a₁ := 1) (a₂ := 2) (b₁ := 1) (b₂ := 2) (by norm_num) (by norm_num)
    refine ⟨planarRect 1 2 1 2 \ planarOpenRect 1 2 1 2, hJ, fun p ⟨hpR, hpO⟩ ↦ ?_, ?_⟩
    · rw [mem_planarRect_iff] at hpR; rw [mem_planarOpenRect_iff] at hpO
      rcases eq_or_lt_of_le hpR.1.1 with hx1 | hx1
      · refine mem_iUnion₂.mpr ⟨(0, 1), by decide, mem_planarRect_iff.mpr ?_⟩
        norm_num; exact ⟨⟨by linarith, by linarith⟩, hpR.2⟩
      · rcases eq_or_lt_of_le hpR.1.2 with hx2 | hx2
        · refine mem_iUnion₂.mpr ⟨(2, 1), by decide, mem_planarRect_iff.mpr ?_⟩
          norm_num; exact ⟨⟨by linarith, by linarith⟩, hpR.2⟩
        · rcases eq_or_lt_of_le hpR.2.1 with hy1 | hy1
          · refine mem_iUnion₂.mpr ⟨(1, 0), by decide, mem_planarRect_iff.mpr ?_⟩
            norm_num; exact ⟨hpR.1, ⟨by linarith, by linarith⟩⟩
          · have hy2 : p.ofLp 1 = 2 := le_antisymm hpR.2.2 (le_of_not_gt fun hlt ↦
              hpO ⟨⟨hx1, hx2⟩, ⟨hy1, hlt⟩⟩)
            refine mem_iUnion₂.mpr ⟨(1, 2), by decide, mem_planarRect_iff.mpr ?_⟩
            norm_num; exact ⟨hpR.1, ⟨by linarith, by linarith⟩⟩
    · rw [hJin, disjoint_left]
      intro p hpO hpL
      rw [mem_planarOpenRect_iff] at hpO
      obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.mp hpL
      rw [mem_planarRect_iff] at hpq
      rcases q with ⟨qx, qy⟩
      fin_cases qx <;> fin_cases qy <;>
        first
        | exact absurd hq (by decide)
        | (norm_num at hpq
           linarith [hpO.1.1, hpO.1.2, hpO.2.1, hpO.2.2, hpq.1.1, hpq.1.2, hpq.2.1, hpq.2.2])
  obtain ⟨i₀, -, hno_int_hole⟩ := theorem_2_1_i theorem21HoleCounterexample
    satisfiesOSC_theorem21HoleCounterexample hinj hconn hne_int
  refine ⟨fun i j ↦ ⟨[(⟨(0, 0), by decide⟩, false)], List.cons_ne_nil _ _,
      ⟨Subsingleton.elim _ _, trivial⟩, Subsingleton.elim _ _⟩,
    satisfiesOSC_theorem21HoleCounterexample, hinj, attractor_theorem21HoleCounterexample,
    hconn, fun i ↦ hattr i ▸ hint0,
    fun i ↦ hattr i ▸ hhole, Subsingleton.elim 0 i₀ ▸ hno_int_hole⟩

end Papers.arxiv_2605_19097
