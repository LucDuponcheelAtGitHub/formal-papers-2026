module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anubhab Ghosal, Dmitry Tsarev, "On the
   largest size of sum-free sets in symmetric regions", arXiv:2607.07991v1,
   https://arxiv.org/abs/2607.07991v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SmallUnitDistance.Basic
public import Papers.arxiv_2607_07991.DigraphMantel

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Exponential Chromatic Bound and Lower Bound on Unit-Distance Triangle-Free Ratios

This module formalizes the high-dimensional Euclidean unit-distance coloring bound and the random
balanced bipartition lower bound on the extremal directed-triangle-free arc ratio $G(d)$ for
Anubhab Ghosal and Dmitry Tsarev, *On the largest size of sum-free sets in symmetric regions*
(`arXiv:2607.07991`):

1. **Exponential `(9 ^ d)`-colorability of Euclidean unit-distance graphs**:
   via maximal `(1 / 2)`-separated nets, Euclidean ball-packing volume comparison, greedy bounded
   degree coloring on finite point sets, and Tychonoff compactness on `ℝ^d → Fin (9 ^ d)`, the
   ambient unit-distance graph `SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin d))` is properly
   `(9 ^ d)`-colorable (`colorable_nine_pow_unitDistGraph_euclidean`). Consequently, its chromatic
   number is finite (`chromaticNumber_unitDistGraph_euclidean_ne_top`) and grows at most
   exponentially (`chromaticNumber_unitDistGraph_euclidean_le_exp`), and every finite unit-distance
   digraph in `ℝ^d` admits a proper `(9 ^ d)`-coloring
   (`IsUnitDistanceDigraph.exists_proper_coloring_nine_pow`).
2. **Random balanced bipartition bound on $\bar{t}(G)$**:
   for any finite digraph `G` admitting a proper `χ`-coloring (`2 ≤ χ`), averaging the arc count of
   the bipartite cut subdigraph `colorCut G c S` over all `a`-subsets (`a = (χ + 1) / 2`) of
   `Fin χ` yields `(2 * a * (χ - a) / (χ * (χ - 1))) * |E(G)| ≤ \bar{t}(G)`
   (`balanced_bipartition_arcCount_le_maxTriangleFreeArcCount`) and hence
   `(1 / 2) * (1 + 1 / χ) * |E(G)| ≤ \bar{t}(G)`
   (`half_mul_one_add_inv_mul_arcCount_le_maxTriangleFreeArcCount`).
3. **Exponential error lower bound on $G(d)$**:
   combining proper `(9 ^ d)`-colorings of finite unit-distance digraphs with the balanced
   bipartition bound establishes `(1 / 2) * (1 + exp (-log 9 * d)) ≤ G(d)` for every `1 ≤ d`
   (`half_mul_one_add_exp_neg_log_nine_le_unitDistTriangleFreeRatio`), and hence the existence of
   an absolute constant `C > 0` such that `(1 / 2) * (1 + exp (-C * d)) ≤ G(d)` for all `1 ≤ d`
   (`exists_pos_unitDistTriangleFreeRatio_ge`).

## Main declarations

- `colorable_nine_pow_induce_unitDistGraph_euclidean`,
  `colorable_nine_pow_unitDistGraph_euclidean`,
  `chromaticNumber_unitDistGraph_euclidean_le`,
  `chromaticNumber_unitDistGraph_euclidean_ne_top`,
  `chromaticNumber_toNat_unitDistGraph_euclidean_le_exp_log_nine`,
  `chromaticNumber_unitDistGraph_euclidean_le_exp`
- `IsUnitDistanceDigraph.exists_proper_coloring_nine_pow`
- `colorCut`, `isDirectedTriangleFree_colorCut`,
  `arcCount_colorCut_le_maxTriangleFreeArcCount`,
  `two_mul_balanced_arcCount_le_maxTriangleFreeArcCount`,
  `balanced_bipartition_arcCount_le_maxTriangleFreeArcCount`,
  `half_mul_one_add_inv_mul_arcCount_le_maxTriangleFreeArcCount`
- `half_mul_one_add_exp_neg_log_nine_le_unitDistTriangleFreeRatio`,
  `exists_pos_unitDistTriangleFreeRatio_ge`

## Source correspondence

- `main.tex` (`arXiv:2607.07991`):
  - §2.4, lines 360–365 (exponential chromatic upper bound for Euclidean unit-distance graphs and
    induced vertex partition of unit-distance digraphs):
    `colorable_nine_pow_induce_unitDistGraph_euclidean`,
    `colorable_nine_pow_unitDistGraph_euclidean`,
    `chromaticNumber_unitDistGraph_euclidean_ne_top`,
    `chromaticNumber_unitDistGraph_euclidean_le_exp`,
    `IsUnitDistanceDigraph.exists_proper_coloring_nine_pow`.
  - §2.4, lines 367–373 (random balanced bipartition of a `χ`-colored digraph into two parts of
    sizes `⌈χ / 2⌉` and `⌊χ / 2⌋`):
    `colorCut`, `isDirectedTriangleFree_colorCut`,
    `two_mul_balanced_arcCount_le_maxTriangleFreeArcCount`,
    `balanced_bipartition_arcCount_le_maxTriangleFreeArcCount`,
    `half_mul_one_add_inv_mul_arcCount_le_maxTriangleFreeArcCount`.
  - §1, `\label{prop: G lower bound}` (lines 237–240) and §2.4 (lines 366–374):
    `half_mul_one_add_exp_neg_log_nine_le_unitDistTriangleFreeRatio`,
    `exists_pos_unitDistTriangleFreeRatio_ge`.

-/

@[expose] public section

namespace Papers.arxiv_2607_07991

open Finset MeasureTheory SimpleGraph
open scoped ENNReal

/-! ### 1. Exponential `(9 ^ d)`-colorability of Euclidean unit-distance graphs -/

section EuclideanUnitDistanceColoring

private theorem colorable_of_forall_degree_lt.{u} {W : Type u} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] {k : ℕ} (hdeg : ∀ w : W, H.degree w < k) :
    H.Colorable k := by
  suffices h : ∀ (n : ℕ) (U : Type u) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj],
      Fintype.card U = n → (∀ u : U, G.degree u < k) → G.Colorable k from
    h (Fintype.card W) W H rfl hdeg
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U _ G _ hcard hGdeg
    classical
    by_cases hne : Nonempty U
    · obtain ⟨w₀⟩ := hne
      let S : Finset U := {w₀}
      let T : Set U := (S : Set U)
      have hn1 : 1 ≤ n := by
        rw [← hcard]
        exact Fintype.card_pos_iff.mpr ⟨w₀⟩
      have hcard_compl : Fintype.card ↥(Tᶜ) = n - 1 := by
        rw [Fintype.card_compl_set]
        simp [T, S, hcard]
      let G' : SimpleGraph ↥(Tᶜ) := G.induce Tᶜ
      have hG'deg : ∀ u : ↥(Tᶜ), G'.degree u < k := by
        intro u
        rw [← G'.card_neighborFinset_eq_degree]
        have hle : #(G'.neighborFinset u) ≤ #(G.neighborFinset u.1) := by
          refine Finset.card_le_card_of_injOn Subtype.val
            (fun v hv ↦ (G.mem_neighborFinset u.1 v.1).mpr ((G'.mem_neighborFinset u v).mp hv))
            (fun _ _ _ _ h ↦ Subtype.ext h)
        rw [G.card_neighborFinset_eq_degree] at hle
        exact hle.trans_lt (hGdeg u.1)
      obtain ⟨C'⟩ := ih (n - 1) (by omega) ↥(Tᶜ) G' hcard_compl hG'deg
      have hw₀_not : ∀ u ∈ G.neighborFinset w₀, u ∈ Tᶜ := by
        intro u hu
        have hadj : G.Adj w₀ u := (G.mem_neighborFinset w₀ u).mp hu
        simp [T, S, G.ne_of_adj hadj.symm]
      let used : Finset (Fin k) :=
        (G.neighborFinset w₀).attach.image fun u ↦ C' ⟨u.1, hw₀_not u.1 u.2⟩
      have hused_lt : #used < #(Finset.univ : Finset (Fin k)) := by
        calc #used ≤ #(G.neighborFinset w₀).attach := Finset.card_image_le
          _ = #(G.neighborFinset w₀) := Finset.card_attach
          _ = G.degree w₀ := G.card_neighborFinset_eq_degree w₀
          _ < k := hGdeg w₀
          _ = #(Finset.univ : Finset (Fin k)) := (Finset.card_fin k).symm
      obtain ⟨c₀, -, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
      let c : U → Fin k := fun u ↦ if hu : u ∈ Tᶜ then C' ⟨u, hu⟩ else c₀
      refine ⟨Coloring.mk c ?_⟩
      intro x y hxy
      have heq_w₀ : ∀ {u : U}, u ∉ Tᶜ → u = w₀ := by
        simp [T, S]
      by_cases hx : x ∈ Tᶜ <;> by_cases hy : y ∈ Tᶜ
      · simp only [c, hx, hy, ↓reduceDIte]
        exact C'.valid hxy
      · have hx_mem : x ∈ G.neighborFinset w₀ :=
          (G.mem_neighborFinset w₀ x).mpr (heq_w₀ hy ▸ hxy.symm)
        have hc_mem : C' ⟨x, hx⟩ ∈ used :=
          Finset.mem_image.mpr ⟨⟨x, hx_mem⟩, Finset.mem_attach _ _, rfl⟩
        simp only [c, hx, hy, ↓reduceDIte]
        exact fun heq ↦ hc₀ (heq ▸ hc_mem)
      · have hy_mem : y ∈ G.neighborFinset w₀ :=
          (G.mem_neighborFinset w₀ y).mpr (heq_w₀ hx ▸ hxy)
        have hc_mem : C' ⟨y, hy⟩ ∈ used :=
          Finset.mem_image.mpr ⟨⟨y, hy_mem⟩, Finset.mem_attach _ _, rfl⟩
        simp only [c, hx, hy, ↓reduceDIte]
        exact fun heq ↦ hc₀ (heq.symm ▸ hc_mem)
      · exact absurd ((heq_w₀ hx).trans (heq_w₀ hy).symm) (G.ne_of_adj hxy)
    · have : IsEmpty U := not_nonempty_iff.mp hne
      exact Colorable.of_isEmpty k

private theorem colorable_of_forall_finset_induce {α : Type*} {G : SimpleGraph α} {k : ℕ}
    (hfin : ∀ S : Finset α, (G.induce (S : Set α)).Colorable k) :
    G.Colorable k := by
  classical
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [colorable_zero_iff]
    refine ⟨fun x ↦ ?_⟩
    have hemp := colorable_zero_iff.mp (hfin {x})
    exact hemp.false ⟨x, Finset.mem_singleton_self x⟩
  · have hk : 0 < k := Nat.pos_of_ne_zero hk0
    let c₀ : Fin k := ⟨0, hk⟩
    let E := {p : α × α // G.Adj p.1 p.2}
    let F : E → Set (α → Fin k) := fun p ↦ {c | c p.1.1 ≠ c p.1.2}
    have hclosed : ∀ p : E, IsClosed (F p) := fun p ↦ by
      change IsClosed ((fun c : α → Fin k ↦ (c p.1.1, c p.1.2)) ⁻¹'
        {q : Fin k × Fin k | q.1 ≠ q.2})
      exact IsClosed.preimage ((continuous_apply p.1.1).prodMk (continuous_apply p.1.2))
        (isClosed_discrete _)
    by_contra hnot
    have hdisj : Disjoint (Set.univ : Set (α → Fin k)) (⋂ p : E, F p) := by
      rw [Set.disjoint_left]
      intro c _ hc
      exact hnot ⟨Coloring.mk c fun {u v} huv ↦ Set.mem_iInter.mp hc ⟨(u, v), huv⟩⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subfamily_closed F hclosed hdisj
    let S : Finset α := t.biUnion fun p ↦ {p.1.1, p.1.2}
    obtain ⟨C_S⟩ := hfin S
    let c : α → Fin k := fun x ↦ if hx : x ∈ S then C_S ⟨x, hx⟩ else c₀
    have hc_mem : c ∈ ⋂ p ∈ t, F p := by
      rw [Set.mem_iInter₂]
      intro p hp
      have hx : p.1.1 ∈ S := Finset.mem_biUnion.mpr ⟨p, hp, by simp⟩
      have hy : p.1.2 ∈ S := Finset.mem_biUnion.mpr ⟨p, hp, by simp⟩
      change c p.1.1 ≠ c p.1.2
      simp only [c, hx, hy, ↓reduceDIte]
      exact C_S.valid p.2
    exact Set.disjoint_left.mp ht (Set.mem_univ c) hc_mem

private lemma card_filter_lt_two_le_nine_pow {d : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin d))}
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → (1 / 2 : ℝ) ≤ ‖p - q‖)
    (p₀ : EuclideanSpace ℝ (Fin d)) :
    #(P.filter fun q ↦ ‖q - p₀‖ < 2) ≤ 9 ^ d := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let N : Finset E := P.filter fun q ↦ ‖q - p₀‖ < 2
  let μ : Measure E := volume
  have hdisj : (N : Set E).PairwiseDisjoint (fun q ↦ Metric.ball q (1 / 4)) := by
    intro q₁ hq₁ q₂ hq₂ hne
    have hq₁P : q₁ ∈ P := (Finset.mem_filter.mp hq₁).1
    have hq₂P : q₂ ∈ P := (Finset.mem_filter.mp hq₂).1
    have hd : (1 / 2 : ℝ) ≤ Dist.dist q₁ q₂ := by
      rw [dist_eq_norm]
      exact hsep q₁ hq₁P q₂ hq₂P hne
    exact Metric.ball_disjoint_ball (by linarith)
  have hsub : (⋃ q ∈ N, Metric.ball q (1 / 4)) ⊆ Metric.ball p₀ (9 / 4) := by
    intro z hz
    simp only [Set.mem_iUnion, Metric.mem_ball] at hz ⊢
    obtain ⟨q, hqN, hzq⟩ := hz
    have hqp : Dist.dist q p₀ < 2 := by
      rw [dist_eq_norm]
      exact (Finset.mem_filter.mp hqN).2
    linarith [_root_.dist_triangle z q p₀]
  have hmeas_union :
      (∑ q ∈ N, μ (Metric.ball q (1 / 4))) ≤ μ (Metric.ball p₀ (9 / 4)) := by
    rw [← measure_biUnion_finset hdisj (fun _ _ ↦ Metric.isOpen_ball.measurableSet)]
    exact measure_mono hsub
  have hfinrank : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  have hball_small : ∀ q : E,
      μ (Metric.ball q (1 / 4)) = ENNReal.ofReal ((1 / 4 : ℝ) ^ d) * μ (Metric.ball 0 1) := by
    intro q
    rw [Measure.addHaar_ball_of_pos μ q (by positivity), hfinrank]
  have hball_big :
      μ (Metric.ball p₀ (9 / 4)) = ENNReal.ofReal ((9 / 4 : ℝ) ^ d) * μ (Metric.ball 0 1) := by
    rw [Measure.addHaar_ball_of_pos μ p₀ (by positivity), hfinrank]
  simp_rw [hball_small, hball_big] at hmeas_union
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hmeas_union
  have hunit_ne_zero : μ (Metric.ball (0 : E) 1) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero μ (Metric.nonempty_ball.mpr zero_lt_one)
  have hunit_ne_top : μ (Metric.ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hle_ennreal :
      (#N : ℝ≥0∞) * ENNReal.ofReal ((1 / 4 : ℝ) ^ d) ≤ ENNReal.ofReal ((9 / 4 : ℝ) ^ d) :=
    (ENNReal.mul_le_mul_iff_left hunit_ne_zero hunit_ne_top).mp hmeas_union
  have hcast : (#N : ℝ≥0∞) = ENNReal.ofReal (#N : ℝ) :=
    (ENNReal.ofReal_natCast #N).symm
  rw [hcast, ← ENNReal.ofReal_mul (Nat.cast_nonneg #N)] at hle_ennreal
  have hle_real : (#N : ℝ) * (1 / 4 : ℝ) ^ d ≤ (9 / 4 : ℝ) ^ d :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_ennreal
  have hpow_eq : (9 / 4 : ℝ) ^ d = ((9 ^ d : ℕ) : ℝ) * (1 / 4 : ℝ) ^ d := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    norm_num
  rw [hpow_eq] at hle_real
  have hcard_real : (#N : ℝ) ≤ ((9 ^ d : ℕ) : ℝ) :=
    le_of_mul_le_mul_right hle_real (by positivity)
  exact_mod_cast hcard_real

/-- For every dimension `d : ℕ` and every finite point set `V ⊆ ℝ^d`, the finite unit-distance
graph induced on `V` is properly `(9 ^ d)`-colorable. -/
theorem colorable_nine_pow_induce_unitDistGraph_euclidean {d : ℕ}
    (V : Finset (EuclideanSpace ℝ (Fin d))) :
    ((unitDistGraph (EuclideanSpace ℝ (Fin d))).induce
      (V : Set (EuclideanSpace ℝ (Fin d)))).Colorable (9 ^ d) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let fam : Finset (Finset E) :=
    V.powerset.filter fun P ↦ ∀ p ∈ P, ∀ q ∈ P, p ≠ q → (1 / 2 : ℝ) ≤ ‖p - q‖
  have hfam_ne : fam.Nonempty := ⟨∅, by simp [fam]⟩
  obtain ⟨P, hP_mem, hP_max⟩ := fam.exists_max_image Finset.card hfam_ne
  have hPV : P ⊆ V := Finset.mem_powerset.mp (Finset.mem_filter.mp hP_mem).1
  have hPsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → (1 / 2 : ℝ) ≤ ‖p - q‖ :=
    (Finset.mem_filter.mp hP_mem).2
  have hcov : ∀ x : V, ∃ p : P, ‖(x : E) - (p : E)‖ < 1 / 2 := by
    intro x
    by_contra hfar
    push Not at hfar
    have hxP : (x : E) ∉ P := by
      intro hx
      have h0 := hfar ⟨x.1, hx⟩
      rw [sub_self, norm_zero] at h0
      linarith
    have hins_mem : insert (x : E) P ∈ fam := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset_iff.mpr ⟨x.2, hPV⟩), ?_⟩
      intro p hp q hq hpq
      rcases Finset.mem_insert.mp hp with rfl | hpP <;>
        rcases Finset.mem_insert.mp hq with rfl | hqP
      · exact absurd rfl hpq
      · exact hfar ⟨q, hqP⟩
      · rw [norm_sub_rev]
        exact hfar ⟨p, hpP⟩
      · exact hPsep p hpP q hqP hpq
    have hle := hP_max (insert (x : E) P) hins_mem
    rw [Finset.card_insert_of_notMem hxP] at hle
    omega
  let f : V → P := fun x ↦ (hcov x).choose
  have hf_dist : ∀ x : V, ‖(x : E) - (f x : E)‖ < 1 / 2 := fun x ↦ (hcov x).choose_spec
  let H : SimpleGraph P :=
    { Adj := fun p q ↦ p ≠ q ∧ ‖(p : E) - (q : E)‖ < 2
      symm := ⟨fun p q ⟨hne, hlt⟩ ↦ ⟨hne.symm, by rwa [norm_sub_rev]⟩⟩
      loopless := ⟨fun p ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hhom : ((unitDistGraph E).induce (V : Set E)) →g H :=
    { toFun := f
      map_rel' := by
        intro x y hxy
        have hdist1 : ‖(x : E) - (y : E)‖ = 1 := by
          change Dist.dist (x : E) (y : E) = 1 at hxy
          rwa [dist_eq_norm] at hxy
        have hfx : ‖(x : E) - (f x : E)‖ < 1 / 2 := hf_dist x
        have hfy : ‖(y : E) - (f y : E)‖ < 1 / 2 := hf_dist y
        refine ⟨?_, ?_⟩
        · intro heq
          have htri : ‖(x : E) - (y : E)‖ ≤ ‖(x : E) - (f x : E)‖ + ‖(f y : E) - (y : E)‖ := by
            rw [heq,
              show (x : E) - (y : E) = ((x : E) - (f y : E)) + ((f y : E) - (y : E)) by abel]
            exact norm_add_le _ _
          rw [norm_sub_rev (f y : E) (y : E)] at htri
          linarith
        · have hdecomp : (f x : E) - (f y : E) =
              ((f x : E) - (x : E)) + ((x : E) - (y : E)) + ((y : E) - (f y : E)) := by
            abel
          calc ‖(f x : E) - (f y : E)‖
              = ‖((f x : E) - (x : E)) + ((x : E) - (y : E)) + ((y : E) - (f y : E))‖ := by
                rw [hdecomp]
            _ ≤ ‖((f x : E) - (x : E)) + ((x : E) - (y : E))‖ + ‖(y : E) - (f y : E)‖ :=
                norm_add_le _ _
            _ ≤ ‖(f x : E) - (x : E)‖ + ‖(x : E) - (y : E)‖ + ‖(y : E) - (f y : E)‖ := by
                linarith [norm_add_le ((f x : E) - (x : E)) ((x : E) - (y : E))]
            _ = ‖(x : E) - (f x : E)‖ + ‖(x : E) - (y : E)‖ + ‖(y : E) - (f y : E)‖ := by
                rw [norm_sub_rev (f x : E) (x : E)]
            _ < 2 := by linarith }
  have hH_col : H.Colorable (9 ^ d) := by
    refine colorable_of_forall_degree_lt H ?_
    intro p
    rw [← H.card_neighborFinset_eq_degree]
    let Np : Finset E := P.filter fun q ↦ ‖q - (p : E)‖ < 2
    have hp_mem : (p : E) ∈ Np := by
      refine Finset.mem_filter.mpr ⟨p.2, ?_⟩
      simp
    have hinj : #(H.neighborFinset p) ≤ #(Np.erase (p : E)) := by
      refine Finset.card_le_card_of_injOn Subtype.val (fun q hq ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h)
      rcases (H.mem_neighborFinset p q).mp hq with ⟨hpq, hlt⟩
      rw [norm_sub_rev] at hlt
      exact Finset.mem_erase.mpr ⟨fun heq ↦ hpq (Subtype.ext heq).symm,
        Finset.mem_filter.mpr ⟨q.2, hlt⟩⟩
    have hNp_card : #Np ≤ 9 ^ d := card_filter_lt_two_le_nine_pow hPsep (p : E)
    have hpos : 1 ≤ #Np := Finset.card_pos.mpr ⟨(p : E), hp_mem⟩
    rw [Finset.card_erase_of_mem hp_mem] at hinj
    omega
  exact hH_col.of_hom hhom

/-- For every dimension `d : ℕ`, the ambient Euclidean unit-distance graph
`SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin d))` is properly `(9 ^ d)`-colorable. -/
theorem colorable_nine_pow_unitDistGraph_euclidean (d : ℕ) :
    (unitDistGraph (EuclideanSpace ℝ (Fin d))).Colorable (9 ^ d) :=
  colorable_of_forall_finset_induce colorable_nine_pow_induce_unitDistGraph_euclidean

/-- The chromatic number of `SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin d))` is at most
`9 ^ d`. -/
theorem chromaticNumber_unitDistGraph_euclidean_le (d : ℕ) :
    (unitDistGraph (EuclideanSpace ℝ (Fin d))).chromaticNumber ≤ (9 ^ d : ℕ) :=
  (colorable_nine_pow_unitDistGraph_euclidean d).chromaticNumber_le

/-- The chromatic number of `SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin d))` is finite
(`≠ ⊤`) for every `d : ℕ`. -/
theorem chromaticNumber_unitDistGraph_euclidean_ne_top (d : ℕ) :
    (unitDistGraph (EuclideanSpace ℝ (Fin d))).chromaticNumber ≠ ⊤ :=
  chromaticNumber_ne_top_iff_exists.mpr ⟨9 ^ d, colorable_nine_pow_unitDistGraph_euclidean d⟩

/-- Explicit exponential upper bound on the chromatic number of `ℝ^d`:
`χ(ℝ^d) ≤ exp (log 9 * d)` for every `d : ℕ`. -/
theorem chromaticNumber_toNat_unitDistGraph_euclidean_le_exp_log_nine (d : ℕ) :
    ((unitDistGraph (EuclideanSpace ℝ (Fin d))).chromaticNumber.toNat : ℝ) ≤
      Real.exp (Real.log 9 * (d : ℝ)) := by
  have hle : (unitDistGraph (EuclideanSpace ℝ (Fin d))).chromaticNumber.toNat ≤ 9 ^ d :=
    ENat.toNat_le_of_le_natCast (chromaticNumber_unitDistGraph_euclidean_le d)
  have hcast : ((unitDistGraph (EuclideanSpace ℝ (Fin d))).chromaticNumber.toNat : ℝ) ≤
      ((9 ^ d : ℕ) : ℝ) := by exact_mod_cast hle
  have hexp : ((9 ^ d : ℕ) : ℝ) = Real.exp (Real.log 9 * (d : ℝ)) := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity)]
    norm_cast
  exact hexp ▸ hcast

/-- Exponential upper bound on the chromatic number of `ℝ^d`: there exists an absolute constant
`C > 0` such that `χ(ℝ^d) ≤ exp (C * d)` for every `d ≥ 1`. -/
theorem chromaticNumber_unitDistGraph_euclidean_le_exp :
    ∃ C > 0, ∀ d : ℕ, 1 ≤ d →
      ((unitDistGraph (EuclideanSpace ℝ (Fin d))).chromaticNumber.toNat : ℝ) ≤
        Real.exp (C * (d : ℝ)) :=
  ⟨Real.log 9, Real.log_pos (by norm_num), fun d _ ↦
    chromaticNumber_toNat_unitDistGraph_euclidean_le_exp_log_nine d⟩

end EuclideanUnitDistanceColoring

/-! ### 2. Proper `(9 ^ d)`-coloring of finite unit-distance digraphs and random bipartition -/

section UnitDistanceColoringAndBipartition

/-- Every finite unit-distance digraph `G` on `V ⊆ ℝ^d` admits a proper vertex `(9 ^ d)`-coloring
`c : V → Fin (9 ^ d)` with no monochromatic directed arcs. -/
theorem IsUnitDistanceDigraph.exists_proper_coloring_nine_pow {d : ℕ}
    {V : Finset (EuclideanSpace ℝ (Fin d))} {G : Digraph V}
    (hunit : IsUnitDistanceDigraph V G) :
    ∃ c : V → Fin (9 ^ d), ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v := by
  obtain ⟨C⟩ := colorable_nine_pow_unitDistGraph_euclidean d
  refine ⟨fun u ↦ C (u : EuclideanSpace ℝ (Fin d)), fun u v huv ↦ C.valid ?_⟩
  rw [SimpleGraph.unitDistGraph_adj, dist_eq_norm]
  exact hunit huv

/-- The spanning bipartite cut subdigraph of `G` induced by a vertex coloring `c : V → α` and a
subset `S : Set α` of color classes, keeping directed arcs of `G` with exactly one endpoint color in
`S`. -/
def colorCut {V α : Type*} (G : Digraph V) (c : V → α) (S : Set α) : Digraph V where
  Adj u v := G.Adj u v ∧ ((c u ∈ S) ≠ (c v ∈ S))

/-- Definitional unfolding of `colorCut`. -/
lemma colorCut_def {V α : Type*} (G : Digraph V) (c : V → α) (S : Set α) :
    colorCut G c S = ⟨fun u v ↦ G.Adj u v ∧ ((c u ∈ S) ≠ (c v ∈ S))⟩ := rfl

/-- Adjacency in `colorCut G c S`: an arc of `G` whose endpoints have colors on opposite sides of
`S`. -/
@[simp, grind =]
theorem colorCut_adj {V α : Type*} (G : Digraph V) (c : V → α) (S : Set α) (u v : V) :
    (colorCut G c S).Adj u v ↔ G.Adj u v ∧ ((c u ∈ S) ≠ (c v ∈ S)) := .rfl

/-- `colorCut G c S` is a spanning subdigraph of `G`. -/
theorem colorCut_le {V α : Type*} (G : Digraph V) (c : V → α) (S : Set α) :
    colorCut G c S ≤ G :=
  fun _ _ h ↦ h.1

/-- For every vertex map `c : V → α` and subset `S : Set α`, `colorCut G c S` is bipartite and
therefore directed-triangle-free. -/
theorem isDirectedTriangleFree_colorCut {V α : Type*} (G : Digraph V) (c : V → α) (S : Set α) :
    IsDirectedTriangleFree (colorCut G c S) := by
  classical
  refine isDirectedTriangleFree_of_twoColoring (fun u ↦ decide (c u ∈ S)) ?_
  intro u v huv heq
  exact huv.2 (propext (decide_eq_decide.mp heq))

/-- Every color-cut subdigraph `colorCut G c S` of a finite digraph `G` has at most
`maxTriangleFreeArcCount G` directed arcs. -/
theorem arcCount_colorCut_le_maxTriangleFreeArcCount {V α : Type*} [Fintype V] (G : Digraph V)
    (c : V → α) (S : Set α) :
    (colorCut G c S).arcCount ≤ maxTriangleFreeArcCount G :=
  arcCount_le_maxTriangleFreeArcCount (colorCut_le G c S) (isDirectedTriangleFree_colorCut G c S)

private lemma card_powersetCard_mem_notMem {χ a : ℕ} (ha : 1 ≤ a) {i j : Fin χ} (hij : i ≠ j) :
    #(((Finset.univ : Finset (Fin χ)).powersetCard a).filter fun S ↦ i ∈ S ∧ j ∉ S) =
      (χ - 2).choose (a - 1) := by
  let U : Finset (Fin χ) := ((Finset.univ : Finset (Fin χ)).erase i).erase j
  have hj_mem : j ∈ (Finset.univ : Finset (Fin χ)).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hU_card : #U = χ - 2 := by
    rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_fin]
    omega
  rw [← hU_card, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun S _ ↦ S.erase i)
    (fun S hS ↦ ?_)
    (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_)
    (fun T hT ↦ ?_)
  · rcases Finset.mem_filter.mp hS with ⟨hS_pow, hiS, hjS⟩
    rcases Finset.mem_powersetCard.mp hS_pow with ⟨_, hScard⟩
    refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩
    · rcases Finset.mem_erase.mp hx with ⟨hxi, hxS⟩
      have hxj : x ≠ j := fun h ↦ hjS (h ▸ hxS)
      exact Finset.mem_erase.mpr ⟨hxj, Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩⟩
    · rw [Finset.card_erase_of_mem hiS, hScard]
  · have hi₁ : i ∈ S₁ := (Finset.mem_filter.mp hS₁).2.1
    have hi₂ : i ∈ S₂ := (Finset.mem_filter.mp hS₂).2.1
    rw [← Finset.insert_erase hi₁, ← Finset.insert_erase hi₂, heq]
  · rcases Finset.mem_powersetCard.mp hT with ⟨hTU, hTcard⟩
    have hiT : i ∉ T := fun hi ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp (hTU hi)).2).1 rfl
    have hjT : j ∉ T := fun hj ↦
      (Finset.mem_erase.mp (hTU hj)).1 rfl
    refine ⟨insert i T, ?_, Finset.erase_insert hiT⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
      Finset.mem_insert_self i T, ?_⟩
    · rw [Finset.card_insert_of_notMem hiT, hTcard]
      omega
    · intro hj_ins
      rcases Finset.mem_insert.mp hj_ins with hji | hj_in
      · exact hij hji.symm
      · exact hjT hj_in

private lemma card_powersetCard_sep {χ a : ℕ} (ha : 1 ≤ a) {i j : Fin χ} (hij : i ≠ j) :
    #(((Finset.univ : Finset (Fin χ)).powersetCard a).filter fun S ↦ (i ∈ S) ≠ (j ∈ S)) =
      2 * (χ - 2).choose (a - 1) := by
  let fam := (Finset.univ : Finset (Fin χ)).powersetCard a
  let A₁ := fam.filter fun S ↦ i ∈ S ∧ j ∉ S
  let A₂ := fam.filter fun S ↦ j ∈ S ∧ i ∉ S
  have hdisj : Disjoint A₁ A₂ :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.2 h2.1
  have hunion : (fam.filter fun S ↦ (i ∈ S) ≠ (j ∈ S)) = A₁ ∪ A₂ := by
    ext S
    simp only [A₁, A₂, mem_union, mem_filter, ne_eq]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    card_powersetCard_mem_notMem ha hij, card_powersetCard_mem_notMem ha hij.symm, two_mul]

private lemma mul_sub_one_mul_choose_sub_two {χ a : ℕ} (hχ : 2 ≤ χ) (ha : 1 ≤ a) :
    χ * (χ - 1) * (χ - 2).choose (a - 1) = a * (χ - a) * χ.choose a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hχ
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  have hsub1 : 2 + m - 1 = m + 1 := by omega
  have hsub2 : 2 + m - 2 = m := by omega
  have hsuba : 1 + b - 1 = b := by omega
  have hcomm_m : 2 + m = m + 2 := by omega
  have hcomm_b : 1 + b = b + 1 := by omega
  rw [hsub1, hsub2, hsuba, hcomm_m, hcomm_b]
  have h1 : (m + 1) * m.choose b = (m + 1).choose (b + 1) * (b + 1) :=
    Nat.add_one_mul_choose_eq m b
  have h2 : (m + 1).choose (b + 1) * (m + 2) =
      (m + 2).choose (b + 1) * (m + 2 - (b + 1)) :=
    Nat.choose_mul_succ_eq (m + 1) (b + 1)
  calc (m + 2) * (m + 1) * m.choose b
      = (m + 2) * ((m + 1) * m.choose b) := by ring
    _ = (m + 2) * ((m + 1).choose (b + 1) * (b + 1)) := by rw [h1]
    _ = ((m + 1).choose (b + 1) * (m + 2)) * (b + 1) := by ring
    _ = ((m + 2).choose (b + 1) * (m + 2 - (b + 1))) * (b + 1) := by rw [h2]
    _ = (b + 1) * (m + 2 - (b + 1)) * (m + 2).choose (b + 1) := by ring

/-- Exact natural-number form of the random balanced bipartition inequality: for any finite digraph
`G` admitting a proper `χ`-coloring (`2 ≤ χ`), setting `a = (χ + 1) / 2` gives
`2 * a * (χ - a) * G.arcCount ≤ χ * (χ - 1) * maxTriangleFreeArcCount G`. -/
theorem two_mul_balanced_arcCount_le_maxTriangleFreeArcCount {V : Type*} [Fintype V]
    (G : Digraph V) {χ : ℕ} (hχ : 2 ≤ χ) (c : V → Fin χ)
    (hc : ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v) :
    2 * ((χ + 1) / 2) * (χ - (χ + 1) / 2) * G.arcCount ≤
      χ * (χ - 1) * maxTriangleFreeArcCount G := by
  classical
  let a : ℕ := (χ + 1) / 2
  have ha1 : 1 ≤ a := by omega
  have ha_le : a ≤ χ := by omega
  let fam : Finset (Finset (Fin χ)) := (Finset.univ : Finset (Fin χ)).powersetCard a
  let arcs : Finset (V × V) := Finset.univ.filter fun p ↦ G.Adj p.1 p.2
  have harcs_card : #arcs = G.arcCount := (G.arcCount_eq_card_filter).symm
  have hsum_ub : (∑ S ∈ fam, (colorCut G c (S : Set (Fin χ))).arcCount) ≤
      χ.choose a * maxTriangleFreeArcCount G := by
    calc ∑ S ∈ fam, (colorCut G c (S : Set (Fin χ))).arcCount
        ≤ ∑ _S ∈ fam, maxTriangleFreeArcCount G :=
          Finset.sum_le_sum fun S _ ↦ arcCount_colorCut_le_maxTriangleFreeArcCount G c _
      _ = #fam * maxTriangleFreeArcCount G := by simp
      _ = χ.choose a * maxTriangleFreeArcCount G := by simp [fam]
  have hsum_eq : (∑ S ∈ fam, (colorCut G c (S : Set (Fin χ))).arcCount) =
      2 * (χ - 2).choose (a - 1) * G.arcCount := by
    have hcut_card : ∀ S : Finset (Fin χ),
        (colorCut G c (S : Set (Fin χ))).arcCount =
          #(arcs.filter fun p ↦ (c p.1 ∈ S) ≠ (c p.2 ∈ S)) := by
      intro S
      rw [(colorCut G c (S : Set (Fin χ))).arcCount_eq_card_filter, Finset.filter_filter]
      congr 1
      ext p
      simp
    simp_rw [hcut_card, Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ p ∈ arcs,
        (∑ S ∈ fam, if (c p.1 ∈ S) ≠ (c p.2 ∈ S) then 1 else 0) =
          2 * (χ - 2).choose (a - 1) := by
      intro p hp
      rw [← Finset.card_filter]
      have hadj : G.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
      exact card_powersetCard_sep ha1 (hc hadj)
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, harcs_card, smul_eq_mul, mul_comm]
  rw [hsum_eq] at hsum_ub
  have hmul := Nat.mul_le_mul_left (χ * (χ - 1)) hsum_ub
  have hid : χ * (χ - 1) * (2 * (χ - 2).choose (a - 1) * G.arcCount) =
      χ.choose a * (2 * a * (χ - a) * G.arcCount) := by
    calc χ * (χ - 1) * (2 * (χ - 2).choose (a - 1) * G.arcCount)
        = 2 * (χ * (χ - 1) * (χ - 2).choose (a - 1)) * G.arcCount := by ring
      _ = 2 * (a * (χ - a) * χ.choose a) * G.arcCount := by
          rw [mul_sub_one_mul_choose_sub_two hχ ha1]
      _ = χ.choose a * (2 * a * (χ - a) * G.arcCount) := by ring
  have hrhs : χ * (χ - 1) * (χ.choose a * maxTriangleFreeArcCount G) =
      χ.choose a * (χ * (χ - 1) * maxTriangleFreeArcCount G) := by ring
  rw [hid, hrhs] at hmul
  exact Nat.le_of_mul_le_mul_left hmul (Nat.choose_pos ha_le)

/-- **Random balanced bipartition lemma**: if a finite digraph `G` admits a proper `χ`-coloring
(`2 ≤ χ`), then partitioning the `χ` color classes into parts of sizes `a = (χ + 1) / 2` and
`χ - a` yields a spanning directed-triangle-free subdigraph with at least
`(2 * a * (χ - a) / (χ * (χ - 1))) * G.arcCount` arcs. -/
theorem balanced_bipartition_arcCount_le_maxTriangleFreeArcCount {V : Type*} [Fintype V]
    (G : Digraph V) {χ : ℕ} (hχ : 2 ≤ χ) (c : V → Fin χ)
    (hc : ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v) :
    ((2 * (((χ + 1) / 2 : ℕ) : ℝ) * ((χ - (χ + 1) / 2 : ℕ) : ℝ)) /
        ((χ : ℝ) * ((χ : ℝ) - 1))) *
      (G.arcCount : ℝ) ≤ (maxTriangleFreeArcCount G : ℝ) := by
  have hnat := two_mul_balanced_arcCount_le_maxTriangleFreeArcCount G hχ c hc
  have hreal : (2 : ℝ) * (((χ + 1) / 2 : ℕ) : ℝ) * ((χ - (χ + 1) / 2 : ℕ) : ℝ) *
      (G.arcCount : ℝ) ≤ (χ : ℝ) * ((χ - 1 : ℕ) : ℝ) * (maxTriangleFreeArcCount G : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_sub (by omega : 1 ≤ χ), Nat.cast_one] at hreal
  have hχ_pos : (0 : ℝ) < (χ : ℝ) * ((χ : ℝ) - 1) := by
    have hχ2 : (2 : ℝ) ≤ (χ : ℝ) := by exact_mod_cast hχ
    nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hχ_pos]
  linarith

/-- Simplified `(1 / 2) * (1 + 1 / χ)` lower bound on `maxTriangleFreeArcCount G` for any finite
digraph `G` admitting a proper `χ`-coloring (`2 ≤ χ`). -/
theorem half_mul_one_add_inv_mul_arcCount_le_maxTriangleFreeArcCount {V : Type*} [Fintype V]
    (G : Digraph V) {χ : ℕ} (hχ : 2 ≤ χ) (c : V → Fin χ)
    (hc : ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v) :
    (1 / 2 : ℝ) * (1 + 1 / (χ : ℝ)) * (G.arcCount : ℝ) ≤ (maxTriangleFreeArcCount G : ℝ) := by
  refine le_trans ?_ (balanced_bipartition_arcCount_le_maxTriangleFreeArcCount G hχ c hc)
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg G.arcCount)
  let a : ℕ := (χ + 1) / 2
  have hquad_nat : (χ - 1) * (χ + 1) ≤ 4 * a * (χ - a) := by
    rcases Nat.even_or_odd' χ with ⟨k, rfl | rfl⟩
    · have hk : 1 ≤ k := by omega
      have ha_eq : (2 * k + 1) / 2 = k := by omega
      have hsub : 2 * k - k = k := by omega
      change (2 * k - 1) * (2 * k + 1) ≤ 4 * ((2 * k + 1) / 2) * (2 * k - (2 * k + 1) / 2)
      rw [ha_eq, hsub]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      have hsub1 : 2 * (1 + m) - 1 = 2 * m + 1 := by omega
      rw [hsub1]
      linarith [show (2 * m + 1) * (2 * (1 + m) + 1) + 1 = 4 * (1 + m) * (1 + m) by ring]
    · have ha_eq : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have hsub : 2 * k + 1 - (k + 1) = k := by omega
      have hsub1 : 2 * k + 1 - 1 = 2 * k := by omega
      change (2 * k + 1 - 1) * (2 * k + 1 + 1) ≤
        4 * ((2 * k + 1 + 1) / 2) * (2 * k + 1 - (2 * k + 1 + 1) / 2)
      rw [ha_eq, hsub, hsub1]
      exact le_of_eq (by ring)
  have hquad_real : ((χ : ℝ) - 1) * ((χ : ℝ) + 1) ≤
      4 * (((χ + 1) / 2 : ℕ) : ℝ) * ((χ - (χ + 1) / 2 : ℕ) : ℝ) := by
    have hcast : (((χ - 1 : ℕ) : ℝ)) * (((χ + 1 : ℕ) : ℝ)) ≤
        4 * (a : ℝ) * ((χ - a : ℕ) : ℝ) := by exact_mod_cast hquad_nat
    rwa [Nat.cast_sub (by omega : 1 ≤ χ), Nat.cast_one, Nat.cast_add, Nat.cast_one] at hcast
  have hχ2 : (2 : ℝ) ≤ (χ : ℝ) := by exact_mod_cast hχ
  have hχ_pos : (0 : ℝ) < (χ : ℝ) := by linarith
  have hden_pos : (0 : ℝ) < (χ : ℝ) * ((χ : ℝ) - 1) := by nlinarith
  rw [le_div_iff₀ hden_pos]
  have hlhs : (1 / 2 : ℝ) * (1 + 1 / (χ : ℝ)) * ((χ : ℝ) * ((χ : ℝ) - 1)) =
      (1 / 2 : ℝ) * (((χ : ℝ) - 1) * ((χ : ℝ) + 1)) := by
    field_simp [hχ_pos.ne']
  rw [hlhs]
  linarith

end UnitDistanceColoringAndBipartition

/-! ### 3. Exponential Lower Bound on `unitDistTriangleFreeRatio d` -/

section UnitDistanceRatioLowerBound

/-- Explicit exponential lower bound on $G(d)$ with constant `C = log 9`: for every `d ≥ 1`,
`(1 / 2) * (1 + exp (-log 9 * d)) ≤ unitDistTriangleFreeRatio d`. -/
theorem half_mul_one_add_exp_neg_log_nine_le_unitDistTriangleFreeRatio {d : ℕ} (hd : 1 ≤ d) :
    (1 / 2 : ℝ) * (1 + Real.exp (-Real.log 9 * (d : ℝ))) ≤
      unitDistTriangleFreeRatio d := by
  rw [le_unitDistTriangleFreeRatio_iff hd]
  intro V G hunit hpos
  obtain ⟨c, hc⟩ := hunit.exists_proper_coloring_nine_pow
  have h9 : 2 ≤ 9 ^ d := by
    have hpow : 9 ^ 1 ≤ 9 ^ d := Nat.pow_le_pow_right (by positivity) hd
    omega
  have hbound := half_mul_one_add_inv_mul_arcCount_le_maxTriangleFreeArcCount G h9 c hc
  have hexp : Real.exp (-Real.log 9 * (d : ℝ)) = 1 / ((9 ^ d : ℕ) : ℝ) := by
    rw [neg_mul, Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity), one_div]
    norm_cast
  have harc_pos : (0 : ℝ) < (G.arcCount : ℝ) := Nat.cast_pos.mpr hpos
  rw [le_div_iff₀ harc_pos, hexp]
  exact hbound

/-- Lower bound on the unit-distance directed-triangle-free extremal ratio $G(d)$: there exists an
absolute constant `C > 0` such that `(1 / 2) * (1 + exp (-C * d)) ≤ unitDistTriangleFreeRatio d`
holds for all `d ≥ 1`. -/
theorem exists_pos_unitDistTriangleFreeRatio_ge :
    ∃ C > 0, ∀ d : ℕ, 1 ≤ d →
      (1 / 2 : ℝ) * (1 + Real.exp (-C * (d : ℝ))) ≤ unitDistTriangleFreeRatio d :=
  ⟨Real.log 9, Real.log_pos (by norm_num), fun _ hd ↦
    half_mul_one_add_exp_neg_log_nine_le_unitDistTriangleFreeRatio hd⟩

end UnitDistanceRatioLowerBound

end Papers.arxiv_2607_07991
