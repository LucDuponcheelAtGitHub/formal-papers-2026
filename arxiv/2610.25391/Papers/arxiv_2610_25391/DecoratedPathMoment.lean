module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Papers.arxiv_2610_25391.DecoratedPathGraph
public import Papers.arxiv_2610_25391.RandomGraphDefs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2610_25391.ColoringCore
import Papers.arxiv_2610_25391.DecoratedPathEnum
import Papers.arxiv_2610_25391.DegeneracyRecoloring
import Papers.arxiv_2610_25391.GraphBalls
import Papers.arxiv_2610_25391.TreeOrUnicyclic

/-!
# Decorated-Path Second Moment and `q`-Colorability on Good Local Events

Formalizes `q`-colorability on `EventLocalTreeOrUnicyclic n (5 * L) ∩ EventMajorGood n D (L / 4) r`
and the isolated decorated-path first/second moment method (`decorated_path_exists_whp`) from
`arXiv:2610.25391v2` (`section/coupling-independence.tex`, lines 1419–1423 and 1479–1525).

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

* `Papers.arxiv_2610_25391.colorable_of_localTreeOrUnicyclic_inter_majorGood`.
* `Papers.arxiv_2610_25391.decoratedPathCount`,
  `Papers.arxiv_2610_25391.decoratedPathA`,
  `Papers.arxiv_2610_25391.decoratedPathL`,
  `Papers.arxiv_2610_25391.decoratedPathK`.
* `Papers.arxiv_2610_25391.decoratedPathCount_expect_eq`,
  `Papers.arxiv_2610_25391.decoratedPathCount_sq_expect_le`,
  `Papers.arxiv_2610_25391.decorated_path_exists_whp`.

## Source correspondence

`section/coupling-independence.tex`, lines 1419–1423
(`thm:coupling-independence`) and lines 1479–1525 (`prop:independence-lower-bounds`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25391

open Filter MeasureTheory ProbabilityTheory Real unitInterval SimpleGraph
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. `q`-Colorability on `EventLocalTreeOrUnicyclic ∩ EventMajorGood` -/

section Colorability

private lemma card_edgeFinset_eq_ncard {V : Type*} (H : SimpleGraph V) [Fintype H.edgeSet] :
    H.edgeFinset.card = H.edgeSet.ncard := by
  rw [H.edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

private lemma fintypeCard_finset_coe {V : Type*} (S : Finset V) [Fintype (S : Set V)] :
    Fintype.card (S : Set V) = S.card := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]

private lemma walk_length_takeUntil_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v z : V} (p : G.Walk u v) (hz : z ∈ p.support) :
    (p.takeUntil z hz).length ≤ p.length := by
  have := congrArg Walk.length (Walk.take_spec p hz); rw [Walk.length_append] at this; omega

private lemma isTreeOrUnicyclic_induce_subset_closedBall {n ℓ : ℕ} {G : SimpleGraph (Fin n)}
    (hloc : G ∈ EventLocalTreeOrUnicyclic n ℓ) (u : Fin n) {VJ : Finset (Fin n)}
    (hsub : VJ ⊆ closedBall G u ℓ) (hconn : (G.induce (VJ : Set (Fin n))).Connected)
    [DecidableRel (G.induce (VJ : Set (Fin n))).Adj] :
    IsTreeOrUnicyclic (G.induce (VJ : Set (Fin n))) := by
  classical
  let B := closedBall G u ℓ; let GB := G.induce (B : Set (Fin n))
  have hGB : IsTreeOrUnicyclic GB := by
    have hreach : ∀ x : B, GB.Reachable ⟨u, mem_closedBall_self G u ℓ⟩ x := fun x ↦ by
      obtain ⟨hru, hdu⟩ := mem_closedBall.mp x.2; obtain ⟨p, hp⟩ := hru.exists_walk_length_eq_dist
      exact ⟨p.induce (B : Set (Fin n)) fun z hz ↦ mem_closedBall.mpr
        ⟨(p.takeUntil z hz).reachable, (dist_le (p.takeUntil z hz)).trans
          ((walk_length_takeUntil_le p hz).trans (hp.le.trans hdu))⟩⟩
    refine ⟨Connected.mk (nonempty := ⟨⟨u, mem_closedBall_self G u ℓ⟩⟩)
      (fun x y ↦ (hreach x).symm.trans (hreach y)), ?_⟩
    have hBset : (B : Set (Fin n)) = {w | G.Reachable u w ∧ G.dist u w ≤ ℓ} := by ext w; simp [B]
    have hnc := hloc u; rw [← hBset] at hnc
    rwa [card_edgeFinset_eq_ncard, fintypeCard_finset_coe B, ← Set.ncard_coe_finset B]
  let VJB : Finset (B : Set (Fin n)) := Finset.univ.filter (fun x : B ↦ x.1 ∈ VJ)
  let gIso : G.induce (VJ : Set (Fin n)) ≃g GB.induce (VJB : Set (B : Set (Fin n))) :=
    { toFun := fun x ↦ ⟨⟨x.1, hsub x.2⟩, by simp [VJB]⟩
      invFun := fun y ↦ ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      map_rel_iff' := Iff.rfl }
  have hVJB := hGB.induce_of_connected ((gIso.connected_iff).mp hconn)
  rw [isTreeOrUnicyclic_iff] at hVJB ⊢; refine ⟨hconn, ?_⟩
  rw [← gIso.card_edgeFinset_eq, ← Fintype.card_congr gIso.toEquiv] at hVJB; exact hVJB.2

/-- On `EventLocalTreeOrUnicyclic n (5 * L) ∩ EventMajorGood n D (L / 4) r` with `4 ≤ L`,
`D < q`, and `3 ≤ q`, the graph `G` is `q`-colorable (`arXiv:2610.25391v2`,
`thm:coupling-independence` & `prop:independence-lower-bounds`). -/
theorem colorable_of_localTreeOrUnicyclic_inter_majorGood {n L D q r : ℕ}
    (hL : 4 ≤ L) (hDq : D < q) (hq : 3 ≤ q) {G : SimpleGraph (Fin n)}
    (hloc : G ∈ EventLocalTreeOrUnicyclic n (5 * L))
    (hmaj : G ∈ EventMajorGood n D (L / 4) r) : G.Colorable q := by
  classical
  let H : Finset (Fin n) := highDegVerts G D
  let GH := G.induce (H : Set (Fin n))
  have hL4 : 1 ≤ L / 4 := by omega
  have hGH_comp : ∀ S : Finset (H : Set (Fin n)), (GH.induce (S : Set _)).Connected →
      IsTreeOrUnicyclic (GH.induce (S : Set _)) := by
    intro S hSconn
    let S₀ : Finset (Fin n) := S.map (Function.Embedding.subtype (· ∈ H))
    let gIso : GH.induce (S : Set _) ≃g G.induce (S₀ : Set (Fin n)) :=
      { toFun := fun x ↦ ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ let hy := Finset.mem_map.mp y.2; ⟨hy.choose, hy.choose_spec.1⟩
        left_inv := fun x ↦ Subtype.ext (Subtype.ext (by
          dsimp only; generalize_proofs h; exact h.choose_spec.2))
        right_inv := fun y ↦ Subtype.ext (by
          dsimp only; generalize_proofs h; exact h.choose_spec.2)
        map_rel_iff' := Iff.rfl }
    have hS₀conn : (G.induce (S₀ : Set (Fin n))).Connected := (gIso.connected_iff).mp hSconn
    obtain ⟨v₀⟩ := hS₀conn.nonempty
    have hsub : S₀ ⊆ closedBall G v₀.1 (5 * L) := by
      intro u hu
      have hdist_lt : (G.induce (S₀ : Set (Fin n))).dist v₀ ⟨u, hu⟩ < L / 4 := by
        by_contra! hge
        obtain ⟨p, hppath, hplen⟩ := hS₀conn.exists_path_of_dist v₀ ⟨u, hu⟩
        let qPath : List (Fin n) := (p.support.map Subtype.val).take (L / 4)
        have hsup_len : p.support.length = p.length + 1 := Walk.length_support p
        have hq_len : qPath.length = L / 4 := by
          simp only [qPath, List.length_take, List.length_map, hsup_len, hplen]; omega
        have hq_nd : qPath.Nodup :=
          ((Walk.isPath_def p).mp hppath).map Subtype.val_injective |>.take
        have hq_ch : qPath.IsChain G.Adj := by
          refine List.IsChain.take ?_ (L / 4)
          have hc : p.support.IsChain (G.induce (S₀ : Set (Fin n))).Adj := p.isChain_adj_support
          rw [List.isChain_iff_getElem] at hc ⊢
          intro i hi; simp only [List.length_map] at hi; simpa using hc i hi
        have hmaj_q := hmaj qPath hq_nd hq_ch hq_len
        have hfilt : (qPath.filter (fun v ↦ @decide (∀ w ∈ highDegVerts G D,
            ¬ (G.Reachable v w ∧ G.dist v w ≤ r)) (Classical.propDecidable _))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro v hv
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hv)
          obtain ⟨x, _, hx⟩ := Finset.mem_map.mp y.2
          simp only [decide_eq_true_eq, not_forall, not_not]
          exact ⟨y.1, hx ▸ x.2, Reachable.refl y.1, by simp⟩
        rw [hfilt] at hmaj_q; omega
      obtain ⟨p, _, hplen⟩ := hS₀conn.exists_path_of_dist v₀ ⟨u, hu⟩
      let hpG := p.map (Embedding.induce (S₀ : Set (Fin n))).toHom
      refine mem_closedBall.mpr ⟨hpG.reachable, (dist_le hpG).trans ?_⟩
      dsimp only [hpG]; rw [Walk.length_map, hplen]; omega
    have htreeS₀ := isTreeOrUnicyclic_induce_subset_closedBall hloc v₀.1 hsub hS₀conn
    rw [isTreeOrUnicyclic_iff] at htreeS₀ ⊢
    refine ⟨hSconn, ?_⟩
    rw [gIso.card_edgeFinset_eq, Fintype.card_congr gIso.toEquiv]; exact htreeS₀.2
  have hcol3 : GH.Colorable 3 := colorable_three_of_forall_connected_induce hGH_comp
  let cH : GH.Coloring (Fin 3) := hcol3.some
  let fH : Fin n → Fin q :=
    fun w ↦ if hw : w ∈ H then Fin.castLE hq (cH ⟨w, hw⟩) else ⟨0, by omega⟩
  let Hc : Finset (Fin n) := Hᶜ
  let GHc := G.induce (Hc : Set (Fin n))
  let LHc : ↥(Hc : Set (Fin n)) → Finset (Fin q) :=
    fun v ↦ Finset.univ \ (G.neighborFinset v.1 ∩ H).image fH
  have hLHc_deg : ∀ v : ↥(Hc : Set (Fin n)), (LHc v).card ≥ GHc.degree v + 1 := by
    intro v
    have hv_notH : v.1 ∉ H := Finset.mem_compl.mp v.2
    have hdegG : G.degree v.1 ≤ D := by
      by_contra! hgt; exact hv_notH ((mem_highDegVerts_degree (G := G)).mpr hgt)
    have hpart : (G.neighborFinset v.1 ∩ Hc).card + (G.neighborFinset v.1 ∩ H).card =
        G.degree v.1 := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun w hw1 hw2 ↦
        (Finset.mem_compl.mp (Finset.mem_inter.mp hw1).2) (Finset.mem_inter.mp hw2).2)]
      congr 1; ext w; simp only [Hc, Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
    have hforb : ((G.neighborFinset v.1 ∩ H).image fH).card ≤ (G.neighborFinset v.1 ∩ H).card :=
      Finset.card_image_le
    have hsdiff : (Finset.univ : Finset (Fin q)).card ≤
        (LHc v).card + ((G.neighborFinset v.1 ∩ H).image fH).card := by
      refine (Finset.card_le_card fun c _ ↦ ?_).trans (Finset.card_union_le _ _)
      by_cases hc : c ∈ (G.neighborFinset v.1 ∩ H).image fH
      · exact Finset.mem_union_right _ hc
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩)
    rw [Finset.card_univ, Fintype.card_fin] at hsdiff
    rw [degree_induce_eq_card_neighborFinset_inter G Hc v]; omega
  obtain ⟨σHc, hσHc⟩ := exists_properListColoring_of_degree_add_one GHc LHc hLHc_deg
  rw [mem_properListColorings] at hσHc
  refine ⟨Coloring.mk (fun w ↦ if hw : w ∈ H then fH w else σHc ⟨w, Finset.mem_compl.mpr hw⟩)
    fun {u v} hadj ↦ ?_⟩
  by_cases hu : u ∈ H <;> by_cases hv : v ∈ H
  · simp only [hu, hv, ↓reduceDIte, fH]
    intro heq
    exact cH.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) hadj
      (Fin.ext (by simpa using congrArg Fin.val heq))
  · simp only [hu, hv, ↓reduceDIte]; intro heq
    have hmem : fH u ∈ (G.neighborFinset v ∩ H).image fH :=
      Finset.mem_image.mpr ⟨u, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v u).mpr hadj.symm, hu⟩,
        rfl⟩
    rw [heq] at hmem; exact (Finset.mem_sdiff.mp (hσHc.1 ⟨v, Finset.mem_compl.mpr hv⟩)).2 hmem
  · simp only [hu, hv, ↓reduceDIte]; intro heq
    have hmem : fH v ∈ (G.neighborFinset u ∩ H).image fH :=
      Finset.mem_image.mpr ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr hadj, hv⟩, rfl⟩
    rw [← heq] at hmem; exact (Finset.mem_sdiff.mp (hσHc.1 ⟨u, Finset.mem_compl.mpr hu⟩)).2 hmem
  · simp only [hu, hv, ↓reduceDIte]
    exact hσHc.2 ⟨u, Finset.mem_compl.mpr hu⟩ ⟨v, Finset.mem_compl.mpr hv⟩ hadj

end Colorability

/-! ### 2. Moments and High-Probability Existence of Isolated Decorated Paths -/

section SecondMoment

/-- The number of isolated canonical copies of `H_k` in `G`. -/
noncomputable def decoratedPathCount (n k q : ℕ) (G : SimpleGraph (Fin n)) : ℝ := by
  classical
  exact ∑ c : DecoratedPathCand n k q, if IsIsolatedDecoratedPath G c then (1 : ℝ) else 0

lemma decoratedPathCount_def (n k q : ℕ) (G : SimpleGraph (Fin n)) :
    decoratedPathCount n k q G =
      ∑ c : DecoratedPathCand n k q,
        @ite ℝ (IsIsolatedDecoratedPath G c) (Classical.propDecidable _) 1 0 := by
  rfl

/-- Asymptotic survival factor `A_{d,q} = (d * e^{-d})^{q-1} / (q - 2)!`. -/
noncomputable def decoratedPathA (d : ℝ) (q : ℕ) : ℝ :=
  (d * Real.exp (-d)) ^ (q - 1) / ((q - 2).factorial : ℝ)

lemma decoratedPathA_def (d : ℝ) (q : ℕ) :
    decoratedPathA d q = (d * Real.exp (-d)) ^ (q - 1) / ((q - 2).factorial : ℝ) := by
  rfl

/-- Exponential decay rate `ℓ_{d,q} = -ln A_{d,q}`. -/
noncomputable def decoratedPathL (d : ℝ) (q : ℕ) : ℝ :=
  -Real.log (decoratedPathA d q)

lemma decoratedPathL_def (d : ℝ) (q : ℕ) :
    decoratedPathL d q = -Real.log (decoratedPathA d q) := by
  rfl

/-- Path length scale `k_n = ⌊ln n / (2 ℓ_{d,q})⌋`. -/
noncomputable def decoratedPathK (d : ℝ) (q n : ℕ) : ℕ :=
  Nat.floor (Real.log n / (2 * decoratedPathL d q))

lemma decoratedPathK_def (d : ℝ) (q n : ℕ) :
    decoratedPathK d q n = Nat.floor (Real.log n / (2 * decoratedPathL d q)) := by
  rfl

lemma decoratedPathA_pos {d : ℝ} (hd : 0 < d) (q : ℕ) : 0 < decoratedPathA d q := by
  rw [decoratedPathA_def]; positivity

lemma decoratedPathA_lt_one {d : ℝ} (hd : 1 < d) {q : ℕ} (hq : 3 ≤ q) :
    decoratedPathA d q < 1 := by
  rw [decoratedPathA_def]
  have hde : d * Real.exp (-d) < 1 := by
    have hexp : d < Real.exp d := by linarith [Real.add_one_le_exp d]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos d)]
    exact hexp
  have hpow : (d * Real.exp (-d)) ^ (q - 1) < 1 :=
    pow_lt_one₀ (by positivity) hde (by omega)
  have hfac : (1 : ℝ) ≤ ((q - 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (q - 2)
  exact (div_lt_one (by positivity)).mpr (lt_of_lt_of_le hpow hfac)

lemma decoratedPathL_pos {d : ℝ} (hd : 1 < d) {q : ℕ} (hq : 3 ≤ q) :
    0 < decoratedPathL d q := by
  rw [decoratedPathL_def, neg_pos]
  exact Real.log_neg (decoratedPathA_pos (by linarith) q) (decoratedPathA_lt_one hd hq)

private lemma measurableSet_isIsolated {n k q : ℕ} (c : DecoratedPathCand n k q) :
    MeasurableSet {G : SimpleGraph (Fin n) | IsIsolatedDecoratedPath G c} := by
  have hset : {G : SimpleGraph (Fin n) | IsIsolatedDecoratedPath G c} =
      {G : SimpleGraph (Fin n) | c.graph ≤ G} ∩
        {G : SimpleGraph (Fin n) | Disjoint c.forbiddenGraph.edgeSet G.edgeSet} := by
    ext G; exact isIsolatedDecoratedPath_iff_edgeSet G c
  rw [hset]
  exact (measurableSet_le_of_finite (Set.toFinite _)).inter
    (measurableSet_disjoint_edgeSet_of_finite (Set.toFinite _))

private lemma measurableSet_exists_isIsolated (n k q : ℕ) :
    MeasurableSet
      {G : SimpleGraph (Fin n) | ∃ c : DecoratedPathCand n k q, IsIsolatedDecoratedPath G c} := by
  have hset :
      {G : SimpleGraph (Fin n) | ∃ c : DecoratedPathCand n k q, IsIsolatedDecoratedPath G c} =
        ⋃ c : DecoratedPathCand n k q, {G : SimpleGraph (Fin n) | IsIsolatedDecoratedPath G c} := by
    ext G; simp
  rw [hset]
  exact MeasurableSet.iUnion fun c ↦ measurableSet_isIsolated c

private lemma decoratedPathCount_eq_sum_indicator (n k q : ℕ) (G : SimpleGraph (Fin n)) :
    decoratedPathCount n k q G =
      ∑ c : DecoratedPathCand n k q,
        {G' : SimpleGraph (Fin n) | IsIsolatedDecoratedPath G' c}.indicator
          (fun _ ↦ (1 : ℝ)) G := by
  rw [decoratedPathCount_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc : IsIsolatedDecoratedPath G c <;> simp [Set.indicator, hc]

private lemma decoratedPathCount_sq_eq_sum_indicator (n k q : ℕ) (G : SimpleGraph (Fin n)) :
    (decoratedPathCount n k q G) ^ 2 =
      ∑ p : DecoratedPathCand n k q × DecoratedPathCand n k q,
        ({G' : SimpleGraph (Fin n) | IsIsolatedDecoratedPath G' p.1} ∩
          {G' : SimpleGraph (Fin n) | IsIsolatedDecoratedPath G' p.2}).indicator
          (fun _ ↦ (1 : ℝ)) G := by
  rw [sq, decoratedPathCount_def, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h1 : IsIsolatedDecoratedPath G p.1 <;> by_cases h2 : IsIsolatedDecoratedPath G p.2 <;>
    simp [Set.indicator, h1, h2]

theorem decoratedPathCount_expect_eq {n k q : ℕ} (hk : 1 ≤ k) (hq : 2 ≤ q) (p : unitInterval) :
    ∫ G, decoratedPathCount n k q G ∂G(Fin n, p) =
      (Fintype.card (DecoratedPathCand n k q) : ℝ) *
        (p : ℝ) ^ ((q - 1) * k - 1) *
        (1 - (p : ℝ)) ^
          ((q - 1) * k * (n - (q - 1) * k) + ((q - 1) * k).choose 2 - ((q - 1) * k - 1)) := by
  have heq : (fun G ↦ decoratedPathCount n k q G) = fun G ↦
      ∑ c : DecoratedPathCand n k q,
        {G' : SimpleGraph (Fin n) | IsIsolatedDecoratedPath G' c}.indicator
          (fun _ ↦ (1 : ℝ)) G :=
    funext (decoratedPathCount_eq_sum_indicator n k q)
  rw [heq, integral_finsetSum _ fun c _ ↦
    (integrable_const (1 : ℝ)).indicator (measurableSet_isIsolated c)]
  have hterm : ∀ c : DecoratedPathCand n k q,
      (∫ G, {G' : SimpleGraph (Fin n) | IsIsolatedDecoratedPath G' c}.indicator
        (fun _ ↦ (1 : ℝ)) G ∂G(Fin n, p)) =
      (p : ℝ) ^ ((q - 1) * k - 1) *
        (1 - (p : ℝ)) ^
          ((q - 1) * k * (n - (q - 1) * k) + ((q - 1) * k).choose 2 - ((q - 1) * k - 1)) := by
    intro c
    rw [integral_indicator (measurableSet_isIsolated c), setIntegral_const, smul_eq_mul, mul_one]
    have hset : {G : SimpleGraph (Fin n) | IsIsolatedDecoratedPath G c} =
        {G : SimpleGraph (Fin n) | c.graph ≤ G ∧ Disjoint c.forbiddenGraph.edgeSet G.edgeSet} := by
      ext G; exact isIsolatedDecoratedPath_iff_edgeSet G c
    rw [hset, binomialRandom_real_le_inter_disjoint p (Set.toFinite _) (Set.toFinite _)
      c.disjoint_graph_forbiddenGraph_edgeSet, c.graph_edgeSet_ncard hk hq,
      c.forbiddenGraph_edgeSet_ncard hk hq]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

theorem decoratedPathCount_sq_expect_le {n k q : ℕ} (hk : 3 ≤ k) (hq : 3 ≤ q) {p : unitInterval}
    (hp : (p : ℝ) < 1) :
    let E := ∫ G, decoratedPathCount n k q G ∂G(Fin n, p)
    ∫ G, (decoratedPathCount n k q G) ^ 2 ∂G(Fin n, p) ≤
      E + E ^ 2 * ((1 - (p : ℝ))⁻¹) ^ (((q - 1) * k) ^ 2) := by
  intro E
  have hk1 : 1 ≤ k := by omega
  have hq2 : 2 ≤ q := by omega
  let m := (q - 1) * k
  let M := m * (n - m) + m.choose 2 - (m - 1)
  let e₁ : ℝ := (p : ℝ) ^ (m - 1) * (1 - (p : ℝ)) ^ M
  have hE : E = (Fintype.card (DecoratedPathCand n k q) : ℝ) * e₁ := by
    simpa [E, e₁, m, M, mul_assoc] using decoratedPathCount_expect_eq (n := n) hk1 hq2 p
  have heq : (fun G ↦ (decoratedPathCount n k q G) ^ 2) = fun G ↦
      ∑ q_ : DecoratedPathCand n k q × DecoratedPathCand n k q,
        ({G' : SimpleGraph (Fin n) | IsIsolatedDecoratedPath G' q_.1} ∩
          {G' : SimpleGraph (Fin n) | IsIsolatedDecoratedPath G' q_.2}).indicator
          (fun _ ↦ (1 : ℝ)) G :=
    funext (decoratedPathCount_sq_eq_sum_indicator n k q)
  rw [heq, integral_finsetSum _ fun q_ _ ↦ (integrable_const (1 : ℝ)).indicator
    ((measurableSet_isIsolated q_.1).inter (measurableSet_isIsolated q_.2))]
  have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp
  have he1_nn : 0 ≤ e₁ := mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg h1p_pos.le _)
  have hpair : ∀ q_ : DecoratedPathCand n k q × DecoratedPathCand n k q,
      (∫ G, ({G' : SimpleGraph (Fin n) | IsIsolatedDecoratedPath G' q_.1} ∩
          {G' : SimpleGraph (Fin n) | IsIsolatedDecoratedPath G' q_.2}).indicator
          (fun _ ↦ (1 : ℝ)) G ∂G(Fin n, p)) ≤
        (if q_.1 = q_.2 then e₁ else 0) + e₁ ^ 2 * ((1 - (p : ℝ))⁻¹) ^ (m ^ 2) := by
    rintro ⟨c₁, c₂⟩
    rw [integral_indicator ((measurableSet_isIsolated c₁).inter (measurableSet_isIsolated c₂)),
      setIntegral_const, smul_eq_mul, mul_one]
    by_cases hceq : c₁ = c₂
    · subst hceq
      have hsub : {G' : SimpleGraph (Fin n) | IsIsolatedDecoratedPath G' c₁} ∩
          {G' : SimpleGraph (Fin n) | IsIsolatedDecoratedPath G' c₁} =
          {G' : SimpleGraph (Fin n) |
            c₁.graph ≤ G' ∧ Disjoint c₁.forbiddenGraph.edgeSet G'.edgeSet} := by
        ext G; simp [isIsolatedDecoratedPath_iff_edgeSet]
      rw [hsub, binomialRandom_real_le_inter_disjoint p (Set.toFinite _) (Set.toFinite _)
        c₁.disjoint_graph_forbiddenGraph_edgeSet, c₁.graph_edgeSet_ncard hk1 hq2,
        c₁.forbiddenGraph_edgeSet_ncard hk1 hq2]
      simp only [↓reduceIte]; exact le_add_of_nonneg_right (by positivity)
    · have hif : (if c₁ = c₂ then e₁ else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hceq
      rw [hif, zero_add]
      by_cases hdisj : Disjoint c₁.verts c₂.verts
      · have hsub : {G' : SimpleGraph (Fin n) | IsIsolatedDecoratedPath G' c₁} ∩
            {G' : SimpleGraph (Fin n) | IsIsolatedDecoratedPath G' c₂} =
            {G' : SimpleGraph (Fin n) | c₁.graph ⊔ c₂.graph ≤ G' ∧
              Disjoint (c₁.forbiddenGraph ⊔ c₂.forbiddenGraph).edgeSet G'.edgeSet} := by
          ext G
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, isIsolatedDecoratedPath_iff_edgeSet,
            sup_le_iff, SimpleGraph.edgeSet_sup, Set.disjoint_union_left]
          tauto
        rw [hsub, binomialRandom_real_le_inter_disjoint p (Set.toFinite _) (Set.toFinite _)
          (disjoint_sup_graph_sup_forbiddenGraph_edgeSet hdisj),
          sup_graph_edgeSet_ncard_of_disjoint hk1 hq2 hdisj]
        have hF : (c₁.forbiddenGraph ⊔ c₂.forbiddenGraph).edgeSet.ncard + m ^ 2 = 2 * M := by
          have h1 := c₁.forbiddenGraph_edgeSet_ncard hk1 hq2
          have h2 := c₂.forbiddenGraph_edgeSet_ncard hk1 hq2
          have hs := sup_forbiddenGraph_edgeSet_ncard_of_disjoint hq2 hdisj
          dsimp only [m, M] at *; omega
        have hpow_p : (p : ℝ) ^ (2 * (m - 1)) = ((p : ℝ) ^ (m - 1)) ^ 2 := by
          rw [mul_comm, pow_mul]
        have hpow_q : (1 - (p : ℝ)) ^ (c₁.forbiddenGraph ⊔ c₂.forbiddenGraph).edgeSet.ncard =
            ((1 - (p : ℝ)) ^ M) ^ 2 * ((1 - (p : ℝ))⁻¹) ^ (m ^ 2) := by
          rw [← one_div, div_pow, one_pow, mul_one_div,
            eq_div_iff (pow_ne_zero _ h1p_pos.ne'), ← pow_add, hF, mul_comm 2 M, pow_mul]
        rw [hpow_p, hpow_q]; apply le_of_eq; dsimp only [e₁]; ring
      · have hempty : {G' : SimpleGraph (Fin n) | IsIsolatedDecoratedPath G' c₁} ∩
            {G' : SimpleGraph (Fin n) | IsIsolatedDecoratedPath G' c₂} = ∅ := by
          ext G
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact not_isIsolatedDecoratedPath_and_of_not_disjoint hk hq hceq hdisj G
        rw [hempty, measureReal_empty]; positivity
  refine (Finset.sum_le_sum fun q_ _ ↦ hpair q_).trans ?_
  rw [Finset.sum_add_distrib]; simp_rw [Fintype.sum_prod_type]
  have hdiag : (∑ c₁ : DecoratedPathCand n k q, ∑ c₂ : DecoratedPathCand n k q,
      if c₁ = c₂ then e₁ else 0) = E := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hE]
  have hoff : (∑ _c₁ : DecoratedPathCand n k q, ∑ _c₂ : DecoratedPathCand n k q,
      e₁ ^ 2 * ((1 - (p : ℝ))⁻¹) ^ (m ^ 2)) = E ^ 2 * ((1 - (p : ℝ))⁻¹) ^ (m ^ 2) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hE]; ring
  dsimp only [m] at hoff
  rw [hdiag, hoff]

private lemma exp_neg_sub_two_sq_le_one_sub {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-(x + 2 * x ^ 2)) ≤ 1 - x := by
  have h1x : 0 < 1 - x := by linarith
  have hprod : 1 ≤ (1 - x) * (1 + x + 2 * x ^ 2) := by
    have : (1 - x) * (1 + x + 2 * x ^ 2) - 1 = x ^ 2 * (1 - 2 * x) := by ring
    nlinarith [sq_nonneg x]
  have hinv : (1 - x)⁻¹ ≤ 1 + x + 2 * x ^ 2 := by
    rw [inv_le_iff_one_le_mul₀' h1x]; exact hprod
  have hexp : (1 - x)⁻¹ ≤ Real.exp (x + 2 * x ^ 2) :=
    hinv.trans (by linarith [Real.add_one_le_exp (x + 2 * x ^ 2)])
  rw [Real.exp_neg]
  simpa using inv_anti₀ (inv_pos.mpr h1x) hexp

private lemma inv_one_sub_le_exp_two {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
  have h1x : 0 < 1 - x := by linarith
  have hprod : 1 ≤ (1 - x) * (1 + 2 * x) := by
    have : (1 - x) * (1 + 2 * x) - 1 = x * (1 - 2 * x) := by ring
    nlinarith
  have hinv : (1 - x)⁻¹ ≤ 1 + 2 * x := by rw [inv_le_iff_one_le_mul₀' h1x]; exact hprod
  exact hinv.trans (by linarith [Real.add_one_le_exp (2 * x)])

private lemma descFactorial_div_pow_ge {n m : ℕ} (hn : 0 < n) (hmn : m ≤ n) :
    1 - (m : ℝ) ^ 2 / (n : ℝ) ≤ (n.descFactorial m : ℝ) / (n : ℝ) ^ m := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hprod : ((n - m : ℕ) : ℝ) ^ m ≤ (n.descFactorial m : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range]
    push_cast
    calc ((n - m : ℕ) : ℝ) ^ m
        = ∏ _i ∈ Finset.range m, ((n - m : ℕ) : ℝ) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range m, ((n - i : ℕ) : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ by
            rw [Finset.mem_range] at hi
            exact_mod_cast (by omega : n - m ≤ n - i)
  have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hmn
  have hpow : (1 - (m : ℝ) / (n : ℝ)) ^ m = ((n : ℝ) - (m : ℝ)) ^ m / (n : ℝ) ^ m := by
    rw [one_sub_div hn_pos.ne', div_pow]
  have hbern : 1 - (m : ℝ) * ((m : ℝ) / (n : ℝ)) ≤ (1 - (m : ℝ) / (n : ℝ)) ^ m := by
    have hge : -(2 : ℝ) ≤ -(m : ℝ) / (n : ℝ) := by
      rw [neg_div]
      linarith [show (m : ℝ) / (n : ℝ) ≤ 1 from (div_le_one hn_pos).mpr (by exact_mod_cast hmn)]
    have hb := one_add_mul_le_pow hge m
    calc 1 - (m : ℝ) * ((m : ℝ) / (n : ℝ))
        = 1 + (m : ℝ) * (-(m : ℝ) / (n : ℝ)) := by ring
      _ ≤ (1 + -(m : ℝ) / (n : ℝ)) ^ m := hb
      _ = (1 - (m : ℝ) / (n : ℝ)) ^ m := by ring
  calc 1 - (m : ℝ) ^ 2 / (n : ℝ)
      = 1 - (m : ℝ) * ((m : ℝ) / (n : ℝ)) := by ring
    _ ≤ (1 - (m : ℝ) / (n : ℝ)) ^ m := hbern
    _ = ((n - m : ℕ) : ℝ) ^ m / (n : ℝ) ^ m := by rw [hpow, hcast]
    _ ≤ (n.descFactorial m : ℝ) / (n : ℝ) ^ m :=
        div_le_div_of_nonneg_right hprod (by positivity)

private lemma log_sq_div_nat_tendsto_zero :
    Tendsto (fun n : ℕ ↦ (Real.log n) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ ↦ Real.log x * x ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (_root_.isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      |>.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
                    rw [div_eq_mul_inv, ← Real.rpow_neg hx.le])
  have hsq : Tendsto (fun x : ℝ ↦ (Real.log x * x ^ (-(1 / 2 : ℝ))) ^ 2) atTop (𝓝 0) := by
    simpa using ht.pow 2
  refine (hsq.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Function.comp_apply, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 : ℝ))) 2,
    ← Real.rpow_mul hnp.le]
  norm_num; rw [Real.rpow_neg_one, div_eq_mul_inv]

/-- For `1 < d` and `3 ≤ q`, `G(Fin n, d / n)` contains an isolated canonical copy of `H_k`
at scale `k = decoratedPathK d q n` with probability tending to `1` as `n → ∞`
(`arXiv:2610.25391v2`, `prop:independence-lower-bounds`). -/
theorem decorated_path_exists_whp {d : ℝ} (hd : 1 < d) {q : ℕ} (hq : 3 ≤ q) :
    Tendsto
      (fun n : ℕ ↦ (G(Fin n, erEdgeProb d n)).real
        {G : SimpleGraph (Fin n) |
          ∃ c : DecoratedPathCand n (decoratedPathK d q n) q, IsIsolatedDecoratedPath G c})
      atTop (𝓝 1) := by
  let A := decoratedPathA d q
  let L := decoratedPathL d q
  have hApos : 0 < A := decoratedPathA_pos (by linarith) q
  have hLpos : 0 < L := decoratedPathL_pos hd hq
  have hk_tend : Tendsto (fun n : ℕ ↦ decoratedPathK d q n) atTop atTop := by
    refine tendsto_nat_floor_atTop.comp ?_
    exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
      (by positivity : 0 < 2 * L)
  have hm_le : ∀ n : ℕ, 1 ≤ n →
      (((q - 1) * decoratedPathK d q n : ℕ) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) / (2 * L) * Real.log n := by
    intro n hn
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have hk_le : (decoratedPathK d q n : ℝ) ≤ Real.log n / (2 * L) := by
      rw [decoratedPathK_def]
      exact Nat.floor_le (div_nonneg hlog_nn (by positivity))
    push_cast
    calc ((q - 1 : ℕ) : ℝ) * (decoratedPathK d q n : ℝ)
        ≤ ((q - 1 : ℕ) : ℝ) * (Real.log n / (2 * L)) :=
          mul_le_mul_of_nonneg_left hk_le (Nat.cast_nonneg _)
      _ = ((q - 1 : ℕ) : ℝ) / (2 * L) * Real.log n := by ring
  let C_m : ℝ := (((q - 1 : ℕ) : ℝ) / (2 * L)) ^ 2
  have hm_sq_div : Tendsto
      (fun n : ℕ ↦ (((q - 1) * decoratedPathK d q n : ℕ) : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using log_sq_div_nat_tendsto_zero.const_mul C_m)
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 := hm_le n hn
    have h2 : (((q - 1) * decoratedPathK d q n : ℕ) : ℝ) ^ 2 ≤ C_m * (Real.log n) ^ 2 := by
      calc (((q - 1) * decoratedPathK d q n : ℕ) : ℝ) ^ 2
          ≤ (((q - 1 : ℕ) : ℝ) / (2 * L) * Real.log n) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
        _ = C_m * (Real.log n) ^ 2 := by dsimp only [C_m]; ring
    calc (((q - 1) * decoratedPathK d q n : ℕ) : ℝ) ^ 2 / (n : ℝ)
        ≤ (C_m * (Real.log n) ^ 2) / (n : ℝ) :=
          div_le_div_of_nonneg_right h2 (Nat.cast_nonneg n)
      _ = C_m * ((Real.log n) ^ 2 / (n : ℝ)) := by ring
  have hm_div : Tendsto
      (fun n : ℕ ↦ (((q - 1) * decoratedPathK d q n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm_sq_div
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [hk_tend.eventually_ge_atTop 3, eventually_ge_atTop 1] with n hk3 hn1
    have hm1_nat : 1 ≤ (q - 1) * decoratedPathK d q n := Nat.mul_pos (by omega) (by omega)
    have hm1 : (1 : ℝ) ≤ ((q - 1) * decoratedPathK d q n : ℕ) := by exact_mod_cast hm1_nat
    have hsq : (((q - 1) * decoratedPathK d q n : ℕ) : ℝ) ≤
        (((q - 1) * decoratedPathK d q n : ℕ) : ℝ) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_right hsq (Nat.cast_nonneg n)
  let cE : ℝ := (4 * d * Real.exp 1)⁻¹
  have hcE_pos : 0 < cE := by dsimp only [cE]; positivity
  have hsqrt_tend : Tendsto (fun n : ℕ ↦ cE * Real.sqrt (n : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.comp tendsto_natCast_atTop_atTop).congr
      (fun n ↦ by simp [Real.sqrt_eq_rpow]) |>.const_mul_atTop hcE_pos
  let err : ℕ → ℝ := fun n ↦
    (cE * Real.sqrt (n : ℝ))⁻¹ +
      (Real.exp (2 * d * (((q - 1) * decoratedPathK d q n : ℕ) : ℝ) ^ 2 / (n : ℝ)) - 1)
  have herr_tend : Tendsto err atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (cE * Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsqrt_tend
    have h2 : Tendsto
        (fun n : ℕ ↦
          Real.exp (2 * d * (((q - 1) * decoratedPathK d q n : ℕ) : ℝ) ^ 2 / (n : ℝ)) - 1)
        atTop (𝓝 0) := by
      have harg : Tendsto
          (fun n : ℕ ↦ 2 * d * (((q - 1) * decoratedPathK d q n : ℕ) : ℝ) ^ 2 / (n : ℝ))
          atTop (𝓝 0) := by
        simpa [mul_div_assoc] using hm_sq_div.const_mul (2 * d)
      simpa using (Real.continuous_exp.continuousAt.tendsto.comp harg).sub_const 1
    simpa [err] using h1.add h2
  have hcompl : Tendsto (fun n : ℕ ↦ (G(Fin n, erEdgeProb d n)).real
      {G : SimpleGraph (Fin n) |
        ∃ c : DecoratedPathCand n (decoratedPathK d q n) q, IsIsolatedDecoratedPath G c}ᶜ)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_tend
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
    have h1n : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hev1 : ∀ᶠ n : ℕ in atTop,
        (((q - 1) * decoratedPathK d q n : ℕ) : ℝ) ^ 2 / (n : ℝ) ≤ 1 / 2 :=
      hm_sq_div.eventually (Iic_mem_nhds (by norm_num))
    have hev2 : ∀ᶠ n : ℕ in atTop,
        (((q - 1) * decoratedPathK d q n : ℕ) : ℝ) / (n : ℝ) ≤ (2 * d ^ 2)⁻¹ :=
      hm_div.eventually (Iic_mem_nhds (by positivity))
    have hev3 : ∀ᶠ n : ℕ in atTop, 2 * d ≤ (n : ℝ) := by
      filter_upwards [eventually_ge_atTop (Nat.ceil (2 * d))] with n hn
      exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
    filter_upwards [hk_tend.eventually_ge_atTop 3, eventually_ge_atTop 1, hev1, hev2, hev3]
      with n hk3 hn1 hm2n hmn_d h2dn
    let k := decoratedPathK d q n
    let m := (q - 1) * k
    let M := m * (n - m) + m.choose 2 - (m - 1)
    let p := erEdgeProb d n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hdn : d ≤ (n : ℝ) := by linarith
    have hp_coe : (p : ℝ) = d / (n : ℝ) := erEdgeProb_coe_eq_div (by linarith) hdn
    have hdn_half : d / (n : ℝ) ≤ 1 / 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
    have hp_lt_one : (p : ℝ) < 1 := by linarith [hp_coe, hdn_half]
    have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp_lt_one
    have hm1_nat : 1 ≤ m := Nat.mul_pos (by omega) (by omega)
    have hmn_nat : m ≤ n := by
      have hm_le_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1_nat
        nlinarith
      have : (m : ℝ) / (n : ℝ) ≤ 1 := by linarith [div_le_div_of_nonneg_right hm_le_sq hn_pos.le]
      exact_mod_cast (div_le_one hn_pos).mp this
    have hM_le : M ≤ m * n := by
      have hch : m.choose 2 ≤ m * m := by
        rw [Nat.choose_two_right]
        exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left m (Nat.sub_le m 1))
      have hsub : m * (n - m) + m * m = m * n := by
        rw [Nat.mul_sub_left_distrib]; exact Nat.sub_add_cancel (Nat.mul_le_mul_left m hmn_nat)
      exact (Nat.sub_le _ _).trans ((Nat.add_le_add_left hch _).trans hsub.le)
    let Z := decoratedPathCount n k q
    let E := ∫ G, Z G ∂G(Fin n, p)
    have hE_eq := decoratedPathCount_expect_eq (n := n) (k := k) (q := q)
      (by exact le_trans (by decide) hk3) (by omega) p
    have hcard_eq := card_decoratedPathCand_eq (n := n) (k := k) (q := q)
      (by exact le_trans (by decide) hk3) (by omega)
    have hcard_real : (Fintype.card (DecoratedPathCand n k q) : ℝ) =
        (n.descFactorial m : ℝ) / (2 * ((q - 2).factorial : ℝ) ^ k) := by
      have hden_ne : (2 * ((q - 2).factorial : ℝ) ^ k : ℝ) ≠ 0 := by
        positivity [Nat.factorial_pos (q - 2)]
      apply eq_div_of_mul_eq hden_ne
      exact_mod_cast hcard_eq.symm ▸ (by ring :
        Fintype.card (DecoratedPathCand n k q) * (2 * (q - 2).factorial ^ k) =
          2 * (q - 2).factorial ^ k * Fintype.card (DecoratedPathCand n k q))
    have hdesc_ge : (1 / 2 : ℝ) ≤ (n.descFactorial m : ℝ) / (n : ℝ) ^ m := by
      linarith [descFactorial_div_pow_ge hn1 hmn_nat]
    have h1p_pow_ge : Real.exp (-d * (m : ℝ)) * Real.exp (-1) ≤ (1 - (p : ℝ)) ^ M := by
      have hbase : Real.exp (-(d / (n : ℝ) + 2 * (d / (n : ℝ)) ^ 2)) ≤ 1 - (p : ℝ) := by
        rw [hp_coe]; exact exp_neg_sub_two_sq_le_one_sub (by positivity) hdn_half
      have hpow1 : Real.exp (-(d / (n : ℝ) + 2 * (d / (n : ℝ)) ^ 2)) ^ (m * n) ≤
          (1 - (p : ℝ)) ^ (m * n) := pow_le_pow_left₀ (by positivity) hbase _
      have hpow2 : (1 - (p : ℝ)) ^ (m * n) ≤ (1 - (p : ℝ)) ^ M :=
        pow_le_pow_of_le_one h1p_pos.le (by linarith [p.2.1]) hM_le
      have hexp_mul : Real.exp (-(d / (n : ℝ) + 2 * (d / (n : ℝ)) ^ 2)) ^ (m * n) =
          Real.exp (-d * (m : ℝ)) * Real.exp (-(2 * d ^ 2 * ((m : ℝ) / (n : ℝ)))) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1
        push_cast; field_simp [hn_pos.ne']; ring
      have htail : Real.exp (-1) ≤ Real.exp (-(2 * d ^ 2 * ((m : ℝ) / (n : ℝ)))) := by
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_left hmn_d (by positivity : 0 ≤ 2 * d ^ 2)
        have hd_ne : d ≠ 0 := by linarith
        calc -1 = -(2 * d ^ 2 * (2 * d ^ 2)⁻¹) := by field_simp [hd_ne]
          _ ≤ -(2 * d ^ 2 * ((m : ℝ) / (n : ℝ))) := neg_le_neg this
      exact (mul_le_mul_of_nonneg_left htail (by positivity)).trans
        (hexp_mul ▸ hpow1.trans hpow2)
    have hE_alg : E = ((n : ℝ) / (2 * d)) * ((n.descFactorial m : ℝ) / (n : ℝ) ^ m) *
        ((d ^ (q - 1) / ((q - 2).factorial : ℝ)) ^ k) * (1 - (p : ℝ)) ^ M := by
      have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm1_nat
      have hpow_d : (d ^ (q - 1)) ^ k = d * d ^ (m - 1) := by
        rw [← pow_mul, show (q - 1) * k = m from rfl]; conv_lhs => rw [← hm1, pow_succ']
      have hpow_n : (n : ℝ) ^ m = (n : ℝ) * (n : ℝ) ^ (m - 1) := by
        conv_lhs => rw [← hm1, pow_succ']
      have hfac_ne : ((q - 2).factorial : ℝ) ^ k ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      dsimp only [E, Z, m, M]
      rw [hE_eq, hcard_real, hp_coe, div_pow, div_pow, hpow_d, hpow_n]
      dsimp only [m]
      field_simp [hn_pos.ne', (by linarith : d ≠ 0), hfac_ne]
    have hAk : ((d ^ (q - 1) / ((q - 2).factorial : ℝ)) ^ k) * Real.exp (-d * (m : ℝ)) =
        A ^ k := by
      have hexp_k : Real.exp (-d * (m : ℝ)) = (Real.exp (-d) ^ (q - 1)) ^ k := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1
        dsimp only [m]; push_cast; ring
      dsimp only [A]
      rw [hexp_k, ← mul_pow, decoratedPathA_def]
      congr 1; rw [mul_pow, div_mul_eq_mul_div]
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) * A ^ k := by
      have hlog_n_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by
        have : (2 : ℝ) < (n : ℝ) := by linarith
        exact_mod_cast (by linarith : 1 < (n : ℝ)) : 1 < n))
      have hk_le : (k : ℝ) ≤ Real.log n / (2 * L) :=
        Nat.floor_le (div_nonneg hlog_n_pos.le (by positivity))
      have hkl : (k : ℝ) * L ≤ Real.log n / 2 := by
        have := mul_le_mul_of_nonneg_right hk_le hLpos.le
        rwa [div_mul_eq_mul_div, mul_comm 2 L, ← div_div, mul_div_cancel_right₀ _ hLpos.ne'] at this
      have hexp_log : Real.exp (Real.log n / 2) = Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos]; congr 1; ring
      have hA_exp : (n : ℝ) * A ^ k = Real.exp (Real.log n - (k : ℝ) * L) := by
        have hA_eq : A = Real.exp (-L) := by
          dsimp only [L]; rw [decoratedPathL_def, neg_neg, Real.exp_log hApos]
        rw [hA_eq, ← Real.exp_nat_mul]
        conv_lhs => arg 1; rw [← Real.exp_log hn_pos]
        rw [← Real.exp_add]; congr 1; ring
      rw [← hexp_log, hA_exp]
      exact Real.exp_le_exp.mpr (by linarith)
    have hE_lb : cE * Real.sqrt (n : ℝ) ≤ E := by
      have hd_pos : 0 < d := by linarith
      calc cE * Real.sqrt (n : ℝ)
          ≤ cE * ((n : ℝ) * A ^ k) := mul_le_mul_of_nonneg_left hsqrt_le hcE_pos.le
        _ = ((n : ℝ) / (2 * d)) * (1 / 2 : ℝ) * (A ^ k * Real.exp (-1)) := by
            dsimp only [cE]; rw [Real.exp_neg]; ring
        _ = ((n : ℝ) / (2 * d)) * (1 / 2 : ℝ) *
              (((d ^ (q - 1) / ((q - 2).factorial : ℝ)) ^ k) *
                (Real.exp (-d * (m : ℝ)) * Real.exp (-1))) := by
            rw [← hAk]; ring
        _ ≤ ((n : ℝ) / (2 * d)) * ((n.descFactorial m : ℝ) / (n : ℝ) ^ m) *
              ((d ^ (q - 1) / ((q - 2).factorial : ℝ)) ^ k) * (1 - (p : ℝ)) ^ M := by
            have h1 := mul_le_mul hdesc_ge h1p_pow_ge (by positivity) (by positivity)
            have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (n : ℝ) / (2 * d))
            have h3 := mul_le_mul_of_nonneg_right h2
              (by positivity : 0 ≤ (d ^ (q - 1) / ((q - 2).factorial : ℝ)) ^ k)
            refine le_trans (le_of_eq (by ring)) (h3.trans_eq (by ring))
        _ = E := hE_alg.symm
    have hE_pos : 0 < E := lt_of_lt_of_le (mul_pos hcE_pos (Real.sqrt_pos.mpr hn_pos)) hE_lb
    have hcheb : E ^ 2 * (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) | ∃ c : DecoratedPathCand n k q, IsIsolatedDecoratedPath G c}ᶜ ≤
        (∫ G, (Z G) ^ 2 ∂G(Fin n, p)) - E ^ 2 := by
      have hZ_int : Integrable Z G(Fin n, p) := Integrable.of_finite
      have hZ2_int : Integrable (fun G ↦ (Z G) ^ 2) G(Fin n, p) := Integrable.of_finite
      have hvar_eq : ∫ G, (Z G - E) ^ 2 ∂G(Fin n, p) = (∫ G, (Z G) ^ 2 ∂G(Fin n, p)) - E ^ 2 := by
        have hexp : (fun G ↦ (Z G - E) ^ 2) =
            fun G ↦ (Z G ^ 2 - (2 * E) * Z G) + E ^ 2 := by ext G; ring
        have hsub : Integrable (fun G ↦ Z G ^ 2 - 2 * E * Z G) G(Fin n, p) := Integrable.of_finite
        rw [hexp, integral_add hsub (integrable_const _),
          integral_sub hZ2_int (hZ_int.const_mul (2 * E)), integral_const_mul, integral_const]
        rw [smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
        change (∫ G, (Z G) ^ 2 ∂G(Fin n, p)) - 2 * E * E + E ^ 2 = _
        ring
      have hind_le : ∀ G,
          ({G' : SimpleGraph (Fin n) |
            ∃ c : DecoratedPathCand n k q, IsIsolatedDecoratedPath G' c}ᶜ).indicator
            (fun _ ↦ E ^ 2) G ≤ (Z G - E) ^ 2 := by
        intro G
        by_cases hG : G ∈ {G' : SimpleGraph (Fin n) |
            ∃ c : DecoratedPathCand n k q, IsIsolatedDecoratedPath G' c}ᶜ
        · have hZ0 : Z G = 0 := by
            dsimp only [Z]
            rw [decoratedPathCount_eq_sum_indicator]
            exact Finset.sum_eq_zero fun c _ ↦ Set.indicator_of_notMem (fun hc ↦ hG ⟨c, hc⟩) _
          rw [Set.indicator_of_mem hG, hZ0]; simp
        · rw [Set.indicator_of_notMem hG]; exact sq_nonneg _
      have hind_int : Integrable
          (({G' : SimpleGraph (Fin n) |
            ∃ c : DecoratedPathCand n k q, IsIsolatedDecoratedPath G' c}ᶜ).indicator
            (fun _ ↦ E ^ 2)) G(Fin n, p) := Integrable.of_finite
      have hvar_int : Integrable (fun G ↦ (Z G - E) ^ 2) G(Fin n, p) := Integrable.of_finite
      have hmono := integral_mono hind_int hvar_int hind_le
      rw [integral_indicator (measurableSet_exists_isIsolated n k q).compl,
        setIntegral_const, smul_eq_mul, mul_comm _ (E ^ 2), hvar_eq] at hmono
      exact hmono
    have h2nd := decoratedPathCount_sq_expect_le (n := n) hk3 hq hp_lt_one
    have hprob_le : (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) | ∃ c : DecoratedPathCand n k q, IsIsolatedDecoratedPath G c}ᶜ ≤
        E⁻¹ + (((1 - (p : ℝ))⁻¹) ^ (m ^ 2) - 1) := by
      have hnum : E ^ 2 * (G(Fin n, p)).real
          {G : SimpleGraph (Fin n) |
            ∃ c : DecoratedPathCand n k q, IsIsolatedDecoratedPath G c}ᶜ ≤
          E ^ 2 * (E⁻¹ + (((1 - (p : ℝ))⁻¹) ^ (m ^ 2) - 1)) := by
        calc E ^ 2 * (G(Fin n, p)).real
              {G : SimpleGraph (Fin n) |
                ∃ c : DecoratedPathCand n k q, IsIsolatedDecoratedPath G c}ᶜ
            ≤ (∫ G, (Z G) ^ 2 ∂G(Fin n, p)) - E ^ 2 := hcheb
          _ ≤ (E + E ^ 2 * ((1 - (p : ℝ))⁻¹) ^ (m ^ 2)) - E ^ 2 := sub_le_sub_right h2nd _
          _ = E ^ 2 * (E⁻¹ + (((1 - (p : ℝ))⁻¹) ^ (m ^ 2) - 1)) := by
              field_simp [hE_pos.ne']; ring
      exact le_of_mul_le_mul_left hnum (sq_pos_of_pos hE_pos)
    have hEinv_le : E⁻¹ ≤ (cE * Real.sqrt (n : ℝ))⁻¹ :=
      inv_anti₀ (mul_pos hcE_pos (Real.sqrt_pos.mpr hn_pos)) hE_lb
    have hpow_le : ((1 - (p : ℝ))⁻¹) ^ (m ^ 2) ≤
        Real.exp (2 * d * (m : ℝ) ^ 2 / (n : ℝ)) := by
      have hbase : (1 - (p : ℝ))⁻¹ ≤ Real.exp (2 * (d / (n : ℝ))) := by
        rw [hp_coe]; exact inv_one_sub_le_exp_two (by positivity) hdn_half
      calc ((1 - (p : ℝ))⁻¹) ^ (m ^ 2)
          ≤ (Real.exp (2 * (d / (n : ℝ)))) ^ (m ^ 2) :=
            pow_le_pow_left₀ (inv_nonneg.mpr h1p_pos.le) hbase _
        _ = Real.exp (2 * d * (m : ℝ) ^ 2 / (n : ℝ)) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    exact hprob_le.trans (add_le_add hEinv_le (sub_le_sub_right hpow_le 1))
  refine (by simpa using tendsto_const_nhds.sub hcompl : Tendsto (fun n : ℕ ↦ 1 -
    (G(Fin n, erEdgeProb d n)).real
      {G : SimpleGraph (Fin n) |
        ∃ c : DecoratedPathCand n (decoratedPathK d q n) q, IsIsolatedDecoratedPath G c}ᶜ)
    atTop (𝓝 1)).congr fun n ↦ ?_
  rw [probReal_compl_eq_one_sub (measurableSet_exists_isIsolated n (decoratedPathK d q n) q)]
  ring

end SecondMoment

end Papers.arxiv_2610_25391
