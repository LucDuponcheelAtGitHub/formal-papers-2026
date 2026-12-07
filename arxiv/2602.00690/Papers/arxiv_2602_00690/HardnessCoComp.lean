module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rosenke, Mark Scheibner,
   "Fanciful Figurines flip Free Flood-It -- Polynomial-Time Miniature Painting on Co-gem-free
   Graphs", arXiv:2602.00690 (v1), https://arxiv.org/abs/2602.00690. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2602_00690.HardnessCoCompNP

import CslibFrontier.Computability.Complexity.Problems.IndependentSet
import Papers.arxiv_2602_00690.Equivalence
import Papers.arxiv_2602_00690.HardnessCoCompDefs

/-!
# `NP`-Completeness on Co-comparability and AT-Free Graphs (`arXiv:2602.00690v1`, Corollary 7)

This module proves unconditionally under standard Lean axioms that **Miniature Painting** is
`NP`-complete both on co-comparability graphs (`IsCoComparabilityGraph`) and on AT-free graphs
(`IsATFree`), using the polynomial-time diamond-chain reduction `indepSetToCoCompPainting` from
`Cslib.Complexity.IndependentSet` (`IndependentSet_npComplete`) defined in `HardnessCoCompDefs`.

## Main results

* `npComplete_miniaturePainting_coComparability`: Miniature Painting on co-comparability graphs is
  `NP`-complete.
* `npComplete_miniaturePainting_atFree`: Miniature Painting on AT-free graphs is `NP`-complete.
-/

public section

namespace Papers.arxiv_2602_00690

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM

section CoCompHardness

/-- Exact correctness of `indepSetToCoCompPainting`. -/
private theorem mem_miniaturePainting_coComp_iff (x : IndependentSetInstance) :
    indepSetToCoCompPainting x ∈
        MiniaturePaintingLang (fun inst ↦ IsCoComparabilityGraph inst.graph.induced) ↔
      x ∈ Cslib.Complexity.IndependentSet := by
  set V := x.graph.distinctVertices
  set n := V.length
  set act := coCompActive x.graph
  set nAct := act.length
  have hnAct_eq : (coCompActive x.graph).length = nAct := rfl
  have hact_le : nAct ≤ n := by
    have hsub : act.toFinset ⊆ Finset.range n := fun i hi ↦
      Finset.mem_range.mpr ((mem_coCompActive_iff x.graph i).mp (List.mem_toFinset.mp hi)).1
    have hle := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup (nodup_coCompActive x.graph), Finset.card_range] at hle
  have hcardV : x.graph.vertices.toFinset.card = n := by
    have hset : V.toFinset = x.graph.vertices.toFinset := by
      ext u; simp [V, List.mem_toFinset, x.graph.mem_distinctVertices]
    rw [← hset, List.toFinset_card_of_nodup x.graph.nodup_distinctVertices]
  by_cases hc1 : x.m ≤ n - nAct
  · -- Case 1: `x.m ≤ n - nAct` (isolated vertices alone give an independent set of size `x.m`).
    rw [indepSetToCoCompPainting_of_le hc1]
    have hle_iso : x.m ≤ n - nAct := hc1
    rw [mem_miniaturePaintingLang_iff, Cslib.Complexity.mem_IndependentSet_iff]
    constructor
    · intro _
      classical
      let IsoIdx : Finset ℕ := (Finset.range n) \ act.toFinset
      have hsub : act.toFinset ⊆ Finset.range n := by
        intro i hi
        have hmem := (mem_coCompActive_iff x.graph i).mp (List.mem_toFinset.mp hi)
        exact Finset.mem_range.mpr hmem.1
      have hcard_iso : IsoIdx.card = n - nAct := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_range,
          List.toFinset_card_of_nodup (nodup_coCompActive x.graph)]
      obtain ⟨T, hTsub, hTcard⟩ :=
        Finset.exists_subset_card_eq (s := IsoIdx) (n := x.m) (by omega)
      let S : Finset ℕ := T.image fun i ↦ V.getD i 0
      have hinj : Set.InjOn (fun i ↦ V.getD i 0) (T : Set ℕ) := by
        intro i hi j hj hEq
        dsimp only at hEq
        have hi_lt : i < V.length := Finset.mem_range.mp (Finset.mem_sdiff.mp (hTsub hi)).1
        have hj_lt : j < V.length := Finset.mem_range.mp (Finset.mem_sdiff.mp (hTsub hj)).1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt] at hEq
        simp only [Option.getD_some] at hEq
        have := List.nodup_iff_injective_getElem.mp x.graph.nodup_distinctVertices
          (a₁ := ⟨i, hi_lt⟩) (a₂ := ⟨j, hj_lt⟩) hEq
        simpa using this
      refine ⟨S, ?_, ?_⟩
      · intro v hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        have hi_lt : i < V.length := Finset.mem_range.mp (Finset.mem_sdiff.mp (hTsub hi)).1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some]
        exact x.graph.mem_distinctVertices.mp (List.getElem_mem hi_lt)
      · rw [SimpleGraph.isNIndepSet_iff]
        refine ⟨?_, by rw [Finset.card_image_of_injOn hinj, hTcard]⟩
        intro u hu v hv _ hadj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
        have hi_lt : i < V.length := Finset.mem_range.mp (Finset.mem_sdiff.mp (hTsub hi)).1
        have hj_lt : j < V.length := Finset.mem_range.mp (Finset.mem_sdiff.mp (hTsub hj)).1
        have hi_not : i ∉ act.toFinset := (Finset.mem_sdiff.mp (hTsub hi)).2
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt] at hadj
        simp only [Option.getD_some] at hadj
        exact hi_not (List.mem_toFinset.mpr
          ((mem_coCompActive_iff x.graph i).mpr ⟨hi_lt, j, hj_lt, hadj⟩))
    · intro _
      exact ⟨isCoComparability_trivial 1, trivialYesCoComp_canPaintInLe⟩
  · by_cases hc2 : n < x.m
    · -- Case 2: `n < x.m` (no independent set can exceed `|V| = n`).
      rw [indepSetToCoCompPainting_of_gt hc1 hc2]
      have hgt : n < x.m := hc2
      rw [mem_miniaturePaintingLang_iff, Cslib.Complexity.mem_IndependentSet_iff]
      constructor
      · intro ⟨_, hpaint⟩
        exact (trivialNoCoComp_not_canPaintInLe hpaint).elim
      · rintro ⟨S, hSV, hS⟩
        have hsub : S ⊆ x.graph.vertices.toFinset := fun v hv ↦ List.mem_toFinset.mpr (hSV v hv)
        have hcard : S.card ≤ n := hcardV ▸ Finset.card_le_card hsub
        rw [SimpleGraph.isNIndepSet_iff] at hS
        omega
    -- Case 3: `n - nAct < x.m ≤ n`, so `nAct ≥ 1` and `m ≥ 1`.
    rw [indepSetToCoCompPainting_of_main hc1 hc2]
    have hgt_iso : n - nAct < x.m := by omega
    have hle_n : x.m ≤ n := by omega
    have hnAct_pos : 0 < nAct := by omega
    set edges := coCompEdges x.graph
    set m := edges.length
    have hm_pos : 0 < m := by
      have hne : act ≠ [] := by intro hnil; simp [nAct, hnil] at hnAct_pos
      obtain ⟨i, hi_mem⟩ := List.exists_mem_of_ne_nil act hne
      obtain ⟨hi, j, hj, hadj⟩ := (mem_coCompActive_iff x.graph i).mp hi_mem
      have hij : i ≠ j := by
        intro hEq; subst hEq; exact x.graph.toSimpleGraph.loopless.irrefl _ hadj
      have hedge : (min i j, max i j) ∈ edges := by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
          exact (mem_coCompEdges_iff x.graph (i, j)).mpr ⟨hi, hj, hlt, hadj⟩
        · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
          exact (mem_coCompEdges_iff x.graph (j, i)).mpr ⟨hj, hi, hgt, hadj.symm⟩
      exact List.length_pos_iff.mpr (List.ne_nil_of_mem hedge)
    rw [mem_miniaturePaintingLang_iff, Cslib.Complexity.mem_IndependentSet_iff]
    simp only [buildCoCompPainting_isCoComparability x, true_and]
    set inst := (buildCoCompPainting x).inst
    set G := inst.graph
    have hG_verts : G.vertices = List.range (4 * m) := rfl
    have hnd_V : G.vertices.Nodup := by rw [hG_verts]; exact List.nodup_range
    have hdist_eq : G.distinctVertices = G.vertices := distinctVertices_eq_of_nodup G hnd_V
    let vtx (k : ℕ) (hk : k < 4 * m) : {w // w ∈ G.vertices} := ⟨k, List.mem_range.mpr hk⟩
    -- Exact template color lookup on the 4 vertices of each diamond `j < m`.
    have hcols_get : ∀ (j : ℕ) (hj : j < m) (r : ℕ), r < 4 →
        inst.colors.getD (4 * j + r) 0 =
          if r = 0 then 2 * j + 1
          else if r = 1 then 2 * (edges[j]'hj).1
          else if r = 2 then 2 * (edges[j]'hj).2
          else 2 * j + 1 := by
      intro j hj r hr
      let f : (ℕ × ℕ) × ℕ → List ℕ := fun p ↦ [2 * p.2 + 1, 2 * p.1.1, 2 * p.1.2, 2 * p.2 + 1]
      have hflat : ∀ (l : List ((ℕ × ℕ) × ℕ)) (a b : ℕ) (ha : a < l.length) (hb : b < 4),
          (l.flatMap f).getD (4 * a + b) 0 = (f (l[a]'ha)).getD b 0 := by
        intro l
        induction l with
        | nil => intro a _ ha; simp at ha
        | cons t ts ih =>
          intro a b ha hb
          cases a with
          | zero =>
            simp only [Nat.mul_zero, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
            have hlen4 : (f t).length = 4 := rfl
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
              ← List.getD_eq_getElem?_getD]
          | succ a' =>
            simp only [List.flatMap_cons, List.getElem_cons_succ]
            have hlen4 : (f t).length = 4 := rfl
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen4]
            have hsub : 4 * (a' + 1) + b - 4 = 4 * a' + b := by omega
            rw [hsub, ← List.getD_eq_getElem?_getD]
            exact ih a' b (by simpa using ha) hb
      have hres := hflat edges.zipIdx j r (by simpa using hj) hr
      change (edges.zipIdx.flatMap f).getD (4 * j + r) 0 = _
      rw [hres]
      have hzget : edges.zipIdx[j]'(by simpa using hj) = (edges[j]'hj, j) := by simp
      rw [hzget]
      dsimp only [f]
      interval_cases r <;> rfl
    have htmpl : ∀ (j : ℕ) (hj : j < m) (r : ℕ) (_hr : r < 4),
        inst.template (vtx (4 * j + r) (by omega)) =
          if r = 0 then 2 * j + 1
          else if r = 1 then 2 * (edges[j]'hj).1
          else if r = 2 then 2 * (edges[j]'hj).2
          else 2 * j + 1 := by
      intro j hj r hr
      change inst.colors.getD (G.distinctVertices.idxOf (4 * j + r)) 0 = _
      rw [hdist_eq, hG_verts]
      have hidx : (List.range (4 * m)).idxOf (4 * j + r) = 4 * j + r := by
        have hlt : 4 * j + r < (List.range (4 * m)).length := by rw [List.length_range]; omega
        simpa [List.getElem_range] using List.Nodup.idxOf_getElem List.nodup_range (4 * j + r) hlt
      rw [hidx]
      exact hcols_get j hj r hr
    constructor
    · -- Soundness: a plan of length `≤ n + 2m - x.m` yields an independent set of size `x.m`.
      intro hpaint
      rw [canPaintInLe_iff] at hpaint
      obtain ⟨P, hPplan, hPlen⟩ := hpaint
      classical
      let edgeCount (j : ℕ) : ℕ := (P.filter fun σ ↦ decide (σ.color = 2 * j + 1)).length
      have hedge_ge_one : ∀ j (hj : j < m), 1 ≤ edgeCount j := by
        intro j hj
        obtain ⟨σ, hσ, hcol⟩ := color_mem_of_isPaintingPlan hPplan (vtx (4 * j + 0) (by omega))
        rw [htmpl j hj 0 (by decide)] at hcol
        simp only [↓reduceIte] at hcol
        have hmem : σ ∈ P.filter fun τ ↦ decide (τ.color = 2 * j + 1) :=
          List.mem_filter.mpr ⟨hσ, by simp [hcol]⟩
        exact List.length_pos_iff.mpr (List.ne_nil_of_mem hmem)
      let Ggood : Finset ℕ := (Finset.range m).filter fun j ↦ edgeCount j = 1
      let OddIdx : Finset ℕ := (Finset.range P.length).filter fun t ↦
        if ht : t < P.length then (P[t]'ht).color % 2 = 1 else False
      let EvenIdx : Finset ℕ := (Finset.range P.length).filter fun t ↦
        if ht : t < P.length then (P[t]'ht).color % 2 = 0 else False
      have hpart : OddIdx.card + EvenIdx.card = P.length := by
        have hdisj : Disjoint OddIdx EvenIdx := by
          rw [Finset.disjoint_left]
          intro t htO htE
          have ht := Finset.mem_range.mp (Finset.mem_filter.mp htO).1
          have h1 := (Finset.mem_filter.mp htO).2
          have h2 := (Finset.mem_filter.mp htE).2
          simp only [ht, ↓reduceDIte] at h1 h2
          omega
        have hunion : OddIdx ∪ EvenIdx = Finset.range P.length := by
          ext t
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, OddIdx, EvenIdx]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro ht
            simp only [ht, ↓reduceDIte, true_and]
            omega
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
      have hOdd_ge : 2 * m ≤ OddIdx.card + Ggood.card := by
        let fib (j : ℕ) : Finset ℕ := (Finset.range P.length).filter fun t ↦
          if ht : t < P.length then (P[t]'ht).color = 2 * j + 1 else False
        have hfib_card : ∀ j, (fib j).card = edgeCount j := by
          intro j
          have haux : ∀ (l : List (Stroke {w // w ∈ G.vertices} ℕ)),
              ((Finset.range l.length).filter fun t ↦
                if ht : t < l.length then (l[t]'ht).color = 2 * j + 1 else False).card =
              (l.filter fun σ ↦ decide (σ.color = 2 * j + 1)).length := by
            intro l
            induction l with
            | nil => simp
            | cons σ ls ih =>
              have hsplit : ((Finset.range (σ :: ls).length).filter fun t ↦
                  if ht : t < (σ :: ls).length then ((σ :: ls)[t]'ht).color = 2 * j + 1
                  else False) =
                (if σ.color = 2 * j + 1 then {0} else ∅) ∪
                  ((Finset.range ls.length).filter fun t ↦
                    if ht : t < ls.length then (ls[t]'ht).color = 2 * j + 1 else False).image
                    Nat.succ := by
                ext t
                cases t with
                | zero =>
                  simp only [Finset.mem_filter, Finset.mem_range, List.length_cons,
                    Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero, true_and,
                    Finset.mem_union, Finset.mem_image, Nat.succ_ne_zero, and_false,
                    exists_false, or_false]
                  split_ifs with h <;> simp [h]
                | succ t' =>
                  simp only [Finset.mem_filter, Finset.mem_range, List.length_cons,
                    Nat.add_lt_add_iff_right, Finset.mem_union, Finset.mem_image,
                    Nat.succ.injEq, exists_eq_right]
                  have h0 : t' + 1 ∉ (if σ.color = 2 * j + 1 then ({0} : Finset ℕ) else ∅) := by
                    split_ifs <;> simp
                  simp only [h0, false_or]
                  by_cases ht' : t' < ls.length
                  · simp [ht']
                  · simp [ht']
              have hdisj : Disjoint (if σ.color = 2 * j + 1 then ({0} : Finset ℕ) else ∅)
                  (((Finset.range ls.length).filter fun t ↦
                    if ht : t < ls.length then (ls[t]'ht).color = 2 * j + 1 else False).image
                    Nat.succ) := by
                rw [Finset.disjoint_left]
                intro a ha hb
                obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hb
                split_ifs at ha <;> simp at ha
              rw [hsplit, Finset.card_union_of_disjoint hdisj,
                Finset.card_image_of_injective _ Nat.succ_injective, ih, List.filter_cons]
              split_ifs with h1 h2 <;> simp_all; omega
          exact haux P
        have hbi_sub : (Finset.range m).biUnion fib ⊆ OddIdx := by
          intro t ht
          obtain ⟨j, _, ht'⟩ := Finset.mem_biUnion.mp ht
          have hlt := Finset.mem_range.mp (Finset.mem_filter.mp ht').1
          have hcol := (Finset.mem_filter.mp ht').2
          simp only [hlt, ↓reduceDIte] at hcol
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, by simp [hlt, hcol]⟩
        have hpw : Set.PairwiseDisjoint (Finset.range m : Set ℕ) fib := by
          intro j₁ _ j₂ _ hne
          change Disjoint (fib j₁) (fib j₂)
          rw [Finset.disjoint_left]
          intro t h1 h2
          have hlt := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
          have hc1 := (Finset.mem_filter.mp h1).2
          have hc2 := (Finset.mem_filter.mp h2).2
          simp only [hlt, ↓reduceDIte] at hc1 hc2
          omega
        have hsum_le : ∑ j ∈ Finset.range m, edgeCount j ≤ OddIdx.card := by
          calc ∑ j ∈ Finset.range m, edgeCount j
              = ∑ j ∈ Finset.range m, (fib j).card := by
                refine Finset.sum_congr rfl fun j _ ↦ (hfib_card j).symm
            _ = ((Finset.range m).biUnion fib).card := (Finset.card_biUnion hpw).symm
            _ ≤ OddIdx.card := Finset.card_le_card hbi_sub
        have hsum_ge : 2 * m ≤ (∑ j ∈ Finset.range m, edgeCount j) + Ggood.card := by
          have hpt : ∑ j ∈ Finset.range m, (2 : ℕ) ≤
              ∑ j ∈ Finset.range m, (edgeCount j + if edgeCount j = 1 then 1 else 0) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have h1 := hedge_ge_one j (Finset.mem_range.mp hj)
            split_ifs with heq <;> omega
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_add_distrib,
            Finset.sum_boole] at hpt
          simpa [Ggood, mul_comm] using hpt
        omega
      have huniq_edge : ∀ j ∈ Ggood, ∀ (a b : ℕ) (ha : a < P.length) (hb : b < P.length),
          P[a].color = 2 * j + 1 → P[b].color = 2 * j + 1 → a = b := by
        intro j hj a b ha hb hca hcb
        have hcnt : (P.filter fun σ ↦ decide (σ.color = 2 * j + 1)).length = 1 :=
          (Finset.mem_filter.mp hj).2
        by_contra hab
        have hsub : ∀ (l : List (Stroke {w // w ∈ G.vertices} ℕ)) (a b : ℕ)
            (ha : a < l.length) (hb : b < l.length), a < b →
            l[a].color = 2 * j + 1 → l[b].color = 2 * j + 1 →
            2 ≤ (l.filter fun σ ↦ decide (σ.color = 2 * j + 1)).length := by
          intro l
          induction l with
          | nil => intro a _ ha; simp at ha
          | cons σ ls ih =>
            intro a b ha hb hlt hca hcb
            cases a with
            | zero =>
              cases b with
              | zero => omega
              | succ b' =>
                simp only [List.getElem_cons_zero] at hca
                simp only [List.getElem_cons_succ] at hcb
                simp only [List.filter_cons, hca, decide_true, ↓reduceIte, List.length_cons]
                have hmem : ls[b']'(by simpa using hb) ∈
                    ls.filter fun τ ↦ decide (τ.color = 2 * j + 1) :=
                  List.mem_filter.mpr ⟨List.getElem_mem _, by simp [hcb]⟩
                have hpos := List.length_pos_iff.mpr (List.ne_nil_of_mem hmem)
                omega
            | succ a' =>
              cases b with
              | zero => omega
              | succ b' =>
                simp only [List.getElem_cons_succ] at hca hcb
                have hrec := ih a' b' (by simpa using ha) (by simpa using hb) (by omega) hca hcb
                simp only [List.filter_cons]
                split_ifs <;> simp <;> omega
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact absurd (hsub P a b ha hb hlt hca hcb) (by rw [hcnt]; decide)
        · exact absurd (hsub P b a hb ha hgt hcb hca) (by rw [hcnt]; decide)
      -- Separation: for `j ∈ Ggood`, one of `4j+1, 4j+2` finishes strictly after `4j`.
      have hGgood_sep : ∀ j (hj : j < m), j ∈ Ggood →
          finalizingIndex P (vtx (4 * j + 0) (by omega)) <
            finalizingIndex P (vtx (4 * j + 1) (by omega)) ∨
          finalizingIndex P (vtx (4 * j + 0) (by omega)) <
            finalizingIndex P (vtx (4 * j + 2) (by omega)) := by
        intro j hj hjG
        set a := vtx (4 * j + 0) (by omega)
        set d := vtx (4 * j + 3) (by omega)
        have ha_fin := mem_finalizedSet_finalizingIndex hPplan a
        have hd_fin := mem_finalizedSet_finalizingIndex hPplan d
        obtain ⟨ha_lt, ha_mem, _⟩ := (mem_finalizedSet_iff).mp ha_fin.1
        obtain ⟨hd_lt, hd_mem, _⟩ := (mem_finalizedSet_iff).mp hd_fin.1
        obtain ⟨_, ha_col⟩ := ha_fin.2
        obtain ⟨_, hd_col⟩ := hd_fin.2
        rw [htmpl j hj 0 (by decide)] at ha_col
        rw [htmpl j hj 3 (by decide)] at hd_col
        simp only [↓reduceIte, Nat.reduceEqDiff] at ha_col hd_col
        have hEq_fd : finalizingIndex P d = finalizingIndex P a :=
          huniq_edge j hjG _ _ hd_lt ha_lt hd_col ha_col
        have hd_mem' : d ∈ P[finalizingIndex P a].area := by simpa [hEq_fd] using hd_mem
        have harea := hPplan.area_isPaintingArea (List.getElem_mem ha_lt)
        obtain ⟨q⟩ := harea.preconnected ⟨a, ha_mem⟩ ⟨d, hd_mem'⟩
        have hcross : ∀ {u₀ v₀ : P[finalizingIndex P a].area}
            (q : (G.induced.induce P[finalizingIndex P a].area).Walk u₀ v₀),
            u₀.1.1 ≤ 4 * j → 4 * j + 3 ≤ v₀.1.1 →
            ∃ w : P[finalizingIndex P a].area, w.1.1 = 4 * j + 1 ∨ w.1.1 = 4 * j + 2 := by
          intro u₀ v₀ q
          induction q with
          | nil => intro hu hv; omega
          | @cons u₁ u₂ v₀ hadj q' ih =>
            intro hu hv
            by_cases hu2 : u₂.1.1 ≤ 4 * j
            · exact ih hu2 hv
            · have hadj' := (buildCoCompPainting_adj_iff x u₁.1 u₂.1).mp hadj
              have hlay := hadj'.2
              by_cases hmid : u₂.1.1 = 4 * j + 1 ∨ u₂.1.1 = 4 * j + 2
              · exact ⟨u₂, hmid⟩
              · exfalso
                have hl1 : diamondLayer u₁.1.1 ≤ 3 * j := diamondLayer_le_three_mul hu
                have hl2 : 3 * j + 2 ≤ diamondLayer u₂.1.1 :=
                  three_mul_add_two_le_diamondLayer (by omega)
                exact hlay (Or.inl (by omega))
        obtain ⟨w, hw_val⟩ := hcross q (le_refl _) (le_refl _)
        rcases hw_val with hw1 | hw2
        · left
          have hw_eq : w.1 = vtx (4 * j + 1) (by omega) := Subtype.ext hw1
          have hw_mem : vtx (4 * j + 1) (by omega) ∈ P[finalizingIndex P a].area := hw_eq ▸ w.2
          have hp_fin := mem_finalizedSet_finalizingIndex hPplan (vtx (4 * j + 1) (by omega))
          obtain ⟨hp_lt, _, hp_last⟩ := (mem_finalizedSet_iff).mp hp_fin.1
          obtain ⟨_, hp_col⟩ := hp_fin.2
          rw [htmpl j hj 1 (by decide)] at hp_col
          simp only [↓reduceIte, Nat.reduceEqDiff] at hp_col
          by_contra hle
          push Not at hle
          rcases lt_or_eq_of_le hle with hlt | hEq
          · exact hp_last (finalizingIndex P a) ha_lt hlt hw_mem
          · have hce : P[finalizingIndex P a].color = 2 * (edges[j]'hj).1 := by
              simpa [hEq] using hp_col
            omega
        · right
          have hw_eq : w.1 = vtx (4 * j + 2) (by omega) := Subtype.ext hw2
          have hw_mem : vtx (4 * j + 2) (by omega) ∈ P[finalizingIndex P a].area := hw_eq ▸ w.2
          have hq_fin := mem_finalizedSet_finalizingIndex hPplan (vtx (4 * j + 2) (by omega))
          obtain ⟨hq_lt, _, hq_last⟩ := (mem_finalizedSet_iff).mp hq_fin.1
          obtain ⟨_, hq_col⟩ := hq_fin.2
          rw [htmpl j hj 2 (by decide)] at hq_col
          simp only [↓reduceIte, Nat.reduceEqDiff] at hq_col
          by_contra hle
          push Not at hle
          rcases lt_or_eq_of_le hle with hlt | hEq
          · exact hq_last (finalizingIndex P a) ha_lt hlt hw_mem
          · have hce : P[finalizingIndex P a].color = 2 * (edges[j]'hj).2 := by
              simpa [hEq] using hq_col
            omega
      -- Trapping: any trapped vertex `4j+r` (`r ∈ {1,2}`) is finalized inside `{4j+1, 4j+2}`.
      have htrapped_area : ∀ j (hj : j < m), j ∈ Ggood → ∀ r (hr : r = 1 ∨ r = 2),
          finalizingIndex P (vtx (4 * j + 0) (by omega)) <
            finalizingIndex P (vtx (4 * j + r) (by omega)) →
          ∀ (ht : finalizingIndex P (vtx (4 * j + r) (by omega)) < P.length),
          ∀ z ∈ (P[finalizingIndex P (vtx (4 * j + r) (by omega))]'ht).area,
            z.1 = 4 * j + 1 ∨ z.1 = 4 * j + 2 := by
        intro j hj hjG r hr hlt ht z hz
        set a := vtx (4 * j + 0) (by omega)
        set d := vtx (4 * j + 3) (by omega)
        set w := vtx (4 * j + r) (by omega)
        have ha_fin := mem_finalizedSet_finalizingIndex hPplan a
        have hd_fin := mem_finalizedSet_finalizingIndex hPplan d
        have hw_fin := mem_finalizedSet_finalizingIndex hPplan w
        obtain ⟨ha_lt, _, ha_last⟩ := (mem_finalizedSet_iff).mp ha_fin.1
        obtain ⟨hd_lt, _, hd_last⟩ := (mem_finalizedSet_iff).mp hd_fin.1
        obtain ⟨_, hw_mem, _⟩ := (mem_finalizedSet_iff).mp hw_fin.1
        obtain ⟨_, ha_col⟩ := ha_fin.2
        obtain ⟨_, hd_col⟩ := hd_fin.2
        rw [htmpl j hj 0 (by decide)] at ha_col
        rw [htmpl j hj 3 (by decide)] at hd_col
        simp only [↓reduceIte, Nat.reduceEqDiff] at ha_col hd_col
        have hEq_fd : finalizingIndex P d = finalizingIndex P a :=
          huniq_edge j hjG _ _ hd_lt ha_lt hd_col ha_col
        have hno_a : a ∉ (P[finalizingIndex P w]'ht).area := ha_last _ ht hlt
        have hno_d : d ∉ (P[finalizingIndex P w]'ht).area := hd_last _ ht (hEq_fd ▸ hlt)
        have harea := hPplan.area_isPaintingArea (List.getElem_mem ht)
        obtain ⟨q⟩ := harea.preconnected ⟨w, hw_mem⟩ ⟨z, hz⟩
        have hstay : ∀ {u₀ v₀ : (P[finalizingIndex P w]'ht).area}
            (q : (G.induced.induce (P[finalizingIndex P w]'ht).area).Walk u₀ v₀),
            (u₀.1.1 = 4 * j + 1 ∨ u₀.1.1 = 4 * j + 2) →
            (v₀.1.1 = 4 * j + 1 ∨ v₀.1.1 = 4 * j + 2) := by
          intro u₀ v₀ q
          induction q with
          | nil => exact id
          | @cons u₁ u₂ v₀ hadj q' ih =>
            intro hu1
            apply ih
            have hadj' := (buildCoCompPainting_adj_iff x u₁.1 u₂.1).mp hadj
            have hlay := hadj'.2
            have hl1 : diamondLayer u₁.1.1 = 3 * j + 1 := by
              rcases hu1 with h1 | h1
              · rw [h1, diamondLayer_four_mul_add j 1 (by decide)]; simp
              · rw [h1, diamondLayer_four_mul_add j 2 (by decide)]; simp
            have hdiv2 : u₂.1.1 / 4 = j := by
              rw [hl1] at hlay
              have hb := diamondLayer_bounds u₂.1.1
              omega
            have hmod2 : u₂.1.1 % 4 < 4 := Nat.mod_lt _ (by decide)
            have hu2_eq : u₂.1.1 = 4 * j + u₂.1.1 % 4 := by omega
            set rm := u₂.1.1 % 4
            interval_cases rm
            · exfalso
              have heq_a : u₂.1 = a := Subtype.ext (by simpa [a, vtx] using hu2_eq)
              exact hno_a (heq_a ▸ u₂.2)
            · exact Or.inl hu2_eq
            · exact Or.inr hu2_eq
            · exfalso
              have heq_d : u₂.1 = d := Subtype.ext (by simpa [d, vtx] using hu2_eq)
              exact hno_d (heq_d ▸ u₂.2)
        exact hstay q (by rcases hr with rfl | rfl <;> simp [w, vtx])
      let TrappedVerts : Finset ℕ := (Finset.range (4 * m)).filter fun k ↦
        let j := k / 4
        let r := k % 4
        j ∈ Ggood ∧ (r = 1 ∨ r = 2) ∧
          if hk : k < 4 * m then
            finalizingIndex P (vtx (4 * j + 0) (by omega)) < finalizingIndex P (vtx k hk)
          else False
      let fIdx (k : ℕ) : ℕ :=
        if hk : k < 4 * m then finalizingIndex P (vtx k hk) else 0
      have hfIdx_inj : Set.InjOn fIdx (TrappedVerts : Set ℕ) := by
        intro k₁ hk₁ k₂ hk₂ hEq
        have hk₁_lt : k₁ < 4 * m := Finset.mem_range.mp (Finset.mem_filter.mp hk₁).1
        have hk₂_lt : k₂ < 4 * m := Finset.mem_range.mp (Finset.mem_filter.mp hk₂).1
        obtain ⟨hj₁G, hr₁, hlt₁⟩ := (Finset.mem_filter.mp hk₁).2
        obtain ⟨hj₂G, hr₂, hlt₂⟩ := (Finset.mem_filter.mp hk₂).2
        simp only [hk₁_lt, ↓reduceDIte] at hlt₁
        simp only [hk₂_lt, ↓reduceDIte] at hlt₂
        simp only [fIdx, hk₁_lt, hk₂_lt, ↓reduceDIte] at hEq
        have hj₁ : k₁ / 4 < m := by omega
        have hj₂ : k₂ / 4 < m := by omega
        have hk₁_eq : vtx k₁ hk₁_lt = vtx (4 * (k₁ / 4) + k₁ % 4) (by omega) :=
          Subtype.ext (by dsimp only [vtx]; omega)
        have hk₂_eq : vtx k₂ hk₂_lt = vtx (4 * (k₂ / 4) + k₂ % 4) (by omega) :=
          Subtype.ext (by dsimp only [vtx]; omega)
        have hfin₁ := mem_finalizedSet_finalizingIndex hPplan (vtx k₁ hk₁_lt)
        have hfin₂ := mem_finalizedSet_finalizingIndex hPplan (vtx k₂ hk₂_lt)
        obtain ⟨hf₁_lt, hf₁_mem, _⟩ := (mem_finalizedSet_iff).mp hfin₁.1
        obtain ⟨hf₂_lt, _, _⟩ := (mem_finalizedSet_iff).mp hfin₂.1
        have hmem_in_2 : vtx k₁ hk₁_lt ∈ (P[finalizingIndex P (vtx k₂ hk₂_lt)]'hf₂_lt).area := by
          simpa [hEq] using hf₁_mem
        have harea2 := htrapped_area (k₂ / 4) hj₂ hj₂G (k₂ % 4) hr₂ (hk₂_eq ▸ hlt₂)
          (hk₂_eq ▸ hf₂_lt) (vtx k₁ hk₁_lt) (by simpa [hk₂_eq] using hmem_in_2)
        have hj_eq : k₁ / 4 = k₂ / 4 := by
          rcases harea2 with h1 | h1 <;> dsimp only [vtx] at h1 <;> omega
        obtain ⟨_, hcol₁⟩ := hfin₁.2
        obtain ⟨_, hcol₂⟩ := hfin₂.2
        have hcol_eq : inst.template (vtx k₁ hk₁_lt) = inst.template (vtx k₂ hk₂_lt) := by
          rw [← hcol₁, ← hcol₂]; simp [hEq]
        have hk₂_eq' : vtx k₂ hk₂_lt = vtx (4 * (k₁ / 4) + k₂ % 4) (by omega) :=
          Subtype.ext (by dsimp only [vtx]; omega)
        rw [hk₁_eq, hk₂_eq', htmpl (k₁ / 4) hj₁ (k₁ % 4) (by omega),
          htmpl (k₁ / 4) hj₁ (k₂ % 4) (by omega)] at hcol_eq
        have he_lt : (edges[k₁ / 4]'hj₁).1 < (edges[k₁ / 4]'hj₁).2 :=
          ((mem_coCompEdges_iff x.graph (edges[k₁ / 4]'hj₁)).mp (List.getElem_mem hj₁)).2.2.1
        rcases hr₁ with h1 | h1 <;> rcases hr₂ with h2 | h2 <;>
          simp [h1, h2] at hcol_eq <;> omega
      let TrappedIdx : Finset ℕ := TrappedVerts.image fIdx
      have hTrapped_sub : TrappedIdx ⊆ EvenIdx := by
        intro t ht
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
        have hk_lt : k < 4 * m := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        obtain ⟨_, hr, _⟩ := (Finset.mem_filter.mp hk).2
        have hj : k / 4 < m := by omega
        have hfin := mem_finalizedSet_finalizingIndex hPplan (vtx k hk_lt)
        obtain ⟨hf_lt, _, _⟩ := (mem_finalizedSet_iff).mp hfin.1
        obtain ⟨_, hcol⟩ := hfin.2
        have hk_eq : vtx k hk_lt = vtx (4 * (k / 4) + k % 4) (by omega) :=
          Subtype.ext (by dsimp only [vtx]; omega)
        have htk : inst.template (vtx k hk_lt) =
            inst.template (vtx (4 * (k / 4) + k % 4) (by omega)) := congrArg inst.template hk_eq
        rw [htk, htmpl (k / 4) hj (k % 4) (by omega)] at hcol
        have heven : (P[finalizingIndex P (vtx k hk_lt)]'hf_lt).color % 2 = 0 := by
          rcases hr with hr | hr <;> simp [hr] at hcol <;> omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simpa [fIdx, hk_lt] using hf_lt),
          by simpa [fIdx, hk_lt] using ⟨hf_lt, heven⟩⟩
      let S : Finset ℕ := act.toFinset.filter fun v ↦
        ∀ k (hk : k < 4 * m), inst.template (vtx k hk) = 2 * v →
          finalizingIndex P (vtx k hk) ∈ TrappedIdx
      have hunt_exists : ∀ v ∈ act.toFinset \ S,
          ∃ t ∈ EvenIdx \ TrappedIdx, ∃ (ht : t < P.length), (P[t]'ht).color = 2 * v := by
        intro v hv
        have hv_act := (Finset.mem_sdiff.mp hv).1
        have hv_notS := (Finset.mem_sdiff.mp hv).2
        have hnot : ¬ ∀ k (hk : k < 4 * m), inst.template (vtx k hk) = 2 * v →
            finalizingIndex P (vtx k hk) ∈ TrappedIdx := fun h ↦
          hv_notS (Finset.mem_filter.mpr ⟨hv_act, h⟩)
        push Not at hnot
        obtain ⟨k, hk, hcol_k, hnot_tr⟩ := hnot
        have hfin := mem_finalizedSet_finalizingIndex hPplan (vtx k hk)
        obtain ⟨hf_lt, _, _⟩ := (mem_finalizedSet_iff).mp hfin.1
        obtain ⟨_, hf_col⟩ := hfin.2
        rw [hcol_k] at hf_col
        refine ⟨finalizingIndex P (vtx k hk), Finset.mem_sdiff.mpr ⟨?_, hnot_tr⟩, hf_lt, hf_col⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hf_lt, by simp [hf_lt, hf_col]⟩
      let pickUnt (v : ℕ) : ℕ :=
        if hv : v ∈ act.toFinset \ S then (hunt_exists v hv).choose else 0
      let UntIdx : Finset ℕ := (act.toFinset \ S).image pickUnt
      have hUnt_card : UntIdx.card = nAct - S.card := by
        have hinj : Set.InjOn pickUnt ↑(act.toFinset \ S) := by
          intro v₁ hv₁ v₂ hv₂ hEq
          have hv₁' : v₁ ∈ act.toFinset \ S := Finset.mem_coe.mp hv₁
          have hv₂' : v₂ ∈ act.toFinset \ S := Finset.mem_coe.mp hv₂
          have h1 := (hunt_exists v₁ hv₁').choose_spec
          have h2 := (hunt_exists v₂ hv₂').choose_spec
          simp only [pickUnt, hv₁', hv₂', ↓reduceDIte] at hEq
          obtain ⟨_, ht₁, hc₁⟩ := h1
          obtain ⟨_, ht₂, hc₂⟩ := h2
          have hc_eq : (P[(hunt_exists v₁ hv₁').choose]'ht₁).color =
              (P[(hunt_exists v₂ hv₂').choose]'ht₂).color := by
            have hopt : (P[(hunt_exists v₁ hv₁').choose]?).map Stroke.color =
                (P[(hunt_exists v₂ hv₂').choose]?).map Stroke.color :=
              congrArg (Option.map Stroke.color) (congrArg (fun i ↦ P[i]?) hEq)
            rw [List.getElem?_eq_getElem ht₁, List.getElem?_eq_getElem ht₂] at hopt
            exact Option.some.inj hopt
          omega
        have hsub : S ⊆ act.toFinset := Finset.filter_subset _ _
        rw [Finset.card_image_of_injOn hinj, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
          List.toFinset_card_of_nodup (nodup_coCompActive x.graph)]
      have hUnt_sub : UntIdx ⊆ EvenIdx \ TrappedIdx := by
        intro t ht
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
        simp only [pickUnt, hv, ↓reduceDIte]
        exact (hunt_exists v hv).choose_spec.1
      have hEven_ge : TrappedVerts.card + (nAct - S.card) ≤ EvenIdx.card := by
        have hdisj : Disjoint TrappedIdx UntIdx := by
          rw [Finset.disjoint_left]
          intro t htT htU
          exact (Finset.mem_sdiff.mp (hUnt_sub htU)).2 htT
        have hunion_sub : TrappedIdx ∪ UntIdx ⊆ EvenIdx :=
          Finset.union_subset hTrapped_sub (hUnt_sub.trans Finset.sdiff_subset)
        have hle := Finset.card_le_card hunion_sub
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hfIdx_inj,
          hUnt_card] at hle
        exact hle
      let ES : Finset ℕ := (Finset.range m).filter fun j ↦
        (edges.getD j (0, 0)).1 ∈ S ∧ (edges.getD j (0, 0)).2 ∈ S
      have hES_both : ∀ j (hj : j < m), j ∈ ES →
          j ∈ Ggood ∧ 4 * j + 1 ∈ TrappedVerts ∧ 4 * j + 2 ∈ TrappedVerts := by
        intro j hj hjES
        have he_get : edges.getD j (0, 0) = edges[j]'hj := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
        have h1S : (edges[j]'hj).1 ∈ S := by
          have h := (Finset.mem_filter.mp hjES).2.1; rwa [he_get] at h
        have h2S : (edges[j]'hj).2 ∈ S := by
          have h := (Finset.mem_filter.mp hjES).2.2; rwa [he_get] at h
        have htr_of_inS : ∀ r (hr : r = 1 ∨ r = 2),
            (if r = 1 then (edges[j]'hj).1 else (edges[j]'hj).2) ∈ S →
            j ∈ Ggood ∧ 4 * j + r ∈ TrappedVerts := by
          intro r hr hvS
          have hfin_in : finalizingIndex P (vtx (4 * j + r) (by omega)) ∈ TrappedIdx := by
            refine (Finset.mem_filter.mp hvS).2 (4 * j + r) (by omega) ?_
            rw [htmpl j hj r (by omega)]
            rcases hr with rfl | rfl <;> simp
          obtain ⟨k, hk, hfk⟩ := Finset.mem_image.mp hfin_in
          have hk_lt : k < 4 * m := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
          obtain ⟨hjkG, hrk, hltk⟩ := (Finset.mem_filter.mp hk).2
          simp only [hk_lt, ↓reduceDIte] at hltk
          simp only [fIdx, hk_lt, ↓reduceDIte] at hfk
          have hjk : k / 4 < m := by omega
          have hk_eq : vtx k hk_lt = vtx (4 * (k / 4) + k % 4) (by omega) :=
            Subtype.ext (by dsimp only [vtx]; omega)
          have hfin_r := mem_finalizedSet_finalizingIndex hPplan (vtx (4 * j + r) (by omega))
          have hfin_k := mem_finalizedSet_finalizingIndex hPplan (vtx k hk_lt)
          obtain ⟨hfr_lt, hfr_mem, _⟩ := (mem_finalizedSet_iff).mp hfin_r.1
          obtain ⟨hfk_lt, _, _⟩ := (mem_finalizedSet_iff).mp hfin_k.1
          have hmem_in_k : vtx (4 * j + r) (by omega) ∈
              (P[finalizingIndex P (vtx k hk_lt)]'hfk_lt).area := by
            simpa [hfk] using hfr_mem
          have harea_k := htrapped_area (k / 4) hjk hjkG (k % 4) hrk (hk_eq ▸ hltk)
            (hk_eq ▸ hfk_lt) (vtx (4 * j + r) (by omega)) (by simpa [hk_eq] using hmem_in_k)
          have hj_eq : j = k / 4 := by
            rcases harea_k with h1 | h1 <;> dsimp only [vtx] at h1 <;> omega
          have hjG : j ∈ Ggood := hj_eq ▸ hjkG
          obtain ⟨_, hcol_r⟩ := hfin_r.2
          obtain ⟨_, hcol_k⟩ := hfin_k.2
          have hcol_eq : inst.template (vtx (4 * j + r) (by omega)) =
              inst.template (vtx k hk_lt) := by
            rw [← hcol_r, ← hcol_k]; simp [hfk]
          have hvk : vtx k hk_lt = vtx (4 * j + k % 4) (by omega) :=
            Subtype.ext (by dsimp only [vtx]; omega)
          rw [hvk, htmpl j hj r (by omega), htmpl j hj (k % 4) (by omega)] at hcol_eq
          have he_lt : (edges[j]'hj).1 < (edges[j]'hj).2 :=
            ((mem_coCompEdges_iff x.graph (edges[j]'hj)).mp (List.getElem_mem hj)).2.2.1
          have hmod_eq : k % 4 = r := by
            rcases hr with rfl | rfl <;> rcases hrk with h1 | h1 <;>
              simp [h1] at hcol_eq <;> omega
          have hk_val : 4 * j + r = k := by omega
          exact ⟨hjG, hk_val ▸ hk⟩
        obtain ⟨hjG, htr1⟩ := htr_of_inS 1 (Or.inl rfl) (by simpa using h1S)
        obtain ⟨_, htr2⟩ := htr_of_inS 2 (Or.inr rfl) (by simpa using h2S)
        exact ⟨hjG, htr1, htr2⟩
      have hTrapped_ge : Ggood.card + ES.card ≤ TrappedVerts.card := by
        let cell (j : ℕ) : Finset ℕ := TrappedVerts.filter fun k ↦ k / 4 = j
        have hpw : Set.PairwiseDisjoint (Ggood : Set ℕ) cell := by
          intro j₁ _ j₂ _ hne
          change Disjoint (cell j₁) (cell j₂)
          rw [Finset.disjoint_left]
          intro k h1 h2
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2
          omega
        have hsub : Ggood.biUnion cell ⊆ TrappedVerts := by
          intro k hk
          obtain ⟨_, _, hk'⟩ := Finset.mem_biUnion.mp hk
          exact (Finset.mem_filter.mp hk').1
        have hES_sub : ES ⊆ Ggood := fun j hj ↦
          (hES_both j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) hj).1
        have hcell_ge : ∀ j ∈ Ggood, (1 + if j ∈ ES then 1 else 0) ≤ (cell j).card := by
          intro j hjG
          have hj : j < m := Finset.mem_range.mp (Finset.mem_filter.mp hjG).1
          by_cases hjES : j ∈ ES
          · simp only [hjES, ↓reduceIte]
            obtain ⟨_, h1, h2⟩ := hES_both j hj hjES
            have hpair : ({4 * j + 1, 4 * j + 2} : Finset ℕ) ⊆ cell j := by
              intro k hk
              simp only [Finset.mem_insert, Finset.mem_singleton] at hk
              rcases hk with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨h1, by omega⟩
              · exact Finset.mem_filter.mpr ⟨h2, by omega⟩
            have hle := Finset.card_le_card hpair
            rw [Finset.card_pair (by omega)] at hle
            exact hle
          · simp only [hjES, ↓reduceIte, Nat.add_zero]
            rcases hGgood_sep j hj hjG with h1 | h2
            · have hm1 : 4 * j + 1 ∈ cell j := Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
                  by simp [show (4 * j + 1) / 4 = j by omega,
                    show (4 * j + 1) % 4 = 1 by omega, hjG,
                    show 4 * j + 1 < 4 * m by omega]; simpa [Nat.add_zero] using h1⟩, by omega⟩
              exact Finset.card_pos.mpr ⟨_, hm1⟩
            · have hm2 : 4 * j + 2 ∈ cell j := Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
                  by simp [show (4 * j + 2) / 4 = j by omega,
                    show (4 * j + 2) % 4 = 2 by omega, hjG,
                    show 4 * j + 2 < 4 * m by omega]; simpa [Nat.add_zero] using h2⟩, by omega⟩
              exact Finset.card_pos.mpr ⟨_, hm2⟩
        have hsum : Ggood.card + ES.card ≤ ∑ j ∈ Ggood, (cell j).card := by
          have h1 := Finset.sum_le_sum hcell_ge
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
            Finset.sum_boole] at h1
          have hfilt : Ggood.filter (· ∈ ES) = ES := by
            ext j; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hES_sub h, h⟩⟩
          simpa [hfilt] using h1
        exact hsum.trans ((Finset.card_biUnion hpw).symm ▸ Finset.card_le_card hsub)
      have hS_card_ge : ES.card + (x.m - (n - nAct)) ≤ S.card := by
        change P.length ≤ n + 2 * m - x.m at hPlen
        have hS_le : S.card ≤ nAct := by
          have := Finset.card_le_card (show S ⊆ act.toFinset from Finset.filter_subset _ _)
          rwa [List.toFinset_card_of_nodup (nodup_coCompActive x.graph)] at this
        omega
      let Drop : Finset ℕ := ES.image fun j ↦ (edges.getD j (0, 0)).1
      let SactInd : Finset ℕ := S \ Drop
      let IsoIdx : Finset ℕ := (Finset.range n) \ act.toFinset
      let FullInd : Finset ℕ := SactInd ∪ IsoIdx
      have hFull_card : x.m ≤ FullInd.card := by
        have hsub_act : act.toFinset ⊆ Finset.range n := fun i hi ↦
          Finset.mem_range.mpr ((mem_coCompActive_iff x.graph i).mp (List.mem_toFinset.mp hi)).1
        have hIso_card : IsoIdx.card = n - nAct := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_act, Finset.card_range,
            List.toFinset_card_of_nodup (nodup_coCompActive x.graph)]
        have hdisj : Disjoint SactInd IsoIdx := by
          rw [Finset.disjoint_left]
          intro i h1 h2
          exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1
        have hDrop_le : Drop.card ≤ ES.card := Finset.card_image_le
        have hSact_ge : S.card - Drop.card ≤ SactInd.card := by
          rw [Finset.card_sdiff]
          have : (Drop ∩ S).card ≤ Drop.card := Finset.card_le_card Finset.inter_subset_left
          omega
        rw [Finset.card_union_of_disjoint hdisj, hIso_card]
        omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hFull_card
      let Sfin : Finset ℕ := T.image fun i ↦ V.getD i 0
      have hFull_lt : ∀ i ∈ FullInd, i < V.length := by
        intro i hi
        rcases Finset.mem_union.mp hi with h1 | h2
        · exact ((mem_coCompActive_iff x.graph i).mp
            (List.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1)).1
        · exact Finset.mem_range.mp (Finset.mem_sdiff.mp h2).1
      have hinj : Set.InjOn (fun i ↦ V.getD i 0) (T : Set ℕ) := by
        intro i hi j hj hEq
        dsimp only at hEq
        have hi_lt := hFull_lt i (hTsub hi)
        have hj_lt := hFull_lt j (hTsub hj)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt] at hEq
        simp only [Option.getD_some] at hEq
        have := List.nodup_iff_injective_getElem.mp x.graph.nodup_distinctVertices
          (a₁ := ⟨i, hi_lt⟩) (a₂ := ⟨j, hj_lt⟩) hEq
        simpa using this
      refine ⟨Sfin, ?_, ?_⟩
      · intro v hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        have hi_lt := hFull_lt i (hTsub hi)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some]
        exact x.graph.mem_distinctVertices.mp (List.getElem_mem hi_lt)
      · rw [SimpleGraph.isNIndepSet_iff]
        refine ⟨?_, by rw [Finset.card_image_of_injOn hinj, hTcard]⟩
        intro u hu v hv _ hadj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
        have hi_lt := hFull_lt i (hTsub hi)
        have hj_lt := hFull_lt j (hTsub hj)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt] at hadj
        simp only [Option.getD_some] at hadj
        have hi_act : i ∈ act.toFinset :=
          List.mem_toFinset.mpr ((mem_coCompActive_iff x.graph i).mpr ⟨hi_lt, j, hj_lt, hadj⟩)
        have hj_act : j ∈ act.toFinset :=
          List.mem_toFinset.mpr ((mem_coCompActive_iff x.graph j).mpr ⟨hj_lt, i, hi_lt, hadj.symm⟩)
        have hi_sact : i ∈ SactInd := by
          rcases Finset.mem_union.mp (hTsub hi) with h | h
          · exact h
          · exact ((Finset.mem_sdiff.mp h).2 hi_act).elim
        have hj_sact : j ∈ SactInd := by
          rcases Finset.mem_union.mp (hTsub hj) with h | h
          · exact h
          · exact ((Finset.mem_sdiff.mp h).2 hj_act).elim
        have hij : i ≠ j := by
          intro hEq; subst hEq; exact x.graph.toSimpleGraph.loopless.irrefl _ hadj
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have he_mem : (i, j) ∈ edges :=
            (mem_coCompEdges_iff x.graph (i, j)).mpr ⟨hi_lt, hj_lt, hlt, hadj⟩
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp he_mem
          have hgetD : edges.getD idx (0, 0) = (i, j) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some, hget]
          have hidx_ES : idx ∈ ES := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hidx, by
              rw [hgetD]; exact ⟨(Finset.mem_sdiff.mp hi_sact).1, (Finset.mem_sdiff.mp hj_sact).1⟩⟩
          exact (Finset.mem_sdiff.mp hi_sact).2
            (Finset.mem_image.mpr ⟨idx, hidx_ES, by rw [hgetD]⟩)
        · have he_mem : (j, i) ∈ edges :=
            (mem_coCompEdges_iff x.graph (j, i)).mpr ⟨hj_lt, hi_lt, hgt, hadj.symm⟩
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp he_mem
          have hgetD : edges.getD idx (0, 0) = (j, i) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some, hget]
          have hidx_ES : idx ∈ ES := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hidx, by
              rw [hgetD]; exact ⟨(Finset.mem_sdiff.mp hj_sact).1, (Finset.mem_sdiff.mp hi_sact).1⟩⟩
          exact (Finset.mem_sdiff.mp hj_sact).2
            (Finset.mem_image.mpr ⟨idx, hidx_ES, by rw [hgetD]⟩)
    · -- Completeness: an independent set `S` of size `x.m` gives a plan of length `≤ n + 2m - x.m`.
      rintro ⟨S, hSV, hS⟩
      rw [SimpleGraph.isNIndepSet_iff] at hS
      obtain ⟨hSind, hScard⟩ := hS
      classical
      let Sidx : Finset ℕ := (Finset.range n).filter fun i ↦ V.getD i 0 ∈ S
      have hSidx_card : Sidx.card = x.m := by
        have hinj : Set.InjOn (fun i ↦ V.getD i 0) (Sidx : Set ℕ) := by
          intro i hi j hj hEq
          dsimp only at hEq
          have hi_lt : i < V.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          have hj_lt : j < V.length := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt] at hEq
          simp only [Option.getD_some] at hEq
          have := List.nodup_iff_injective_getElem.mp x.graph.nodup_distinctVertices
            (a₁ := ⟨i, hi_lt⟩) (a₂ := ⟨j, hj_lt⟩) hEq
          simpa using this
        have himg : Sidx.image (fun i ↦ V.getD i 0) = S := by
          ext v
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Sidx]
          constructor
          · rintro ⟨i, ⟨_, hv⟩, rfl⟩; exact hv
          · intro hv
            obtain ⟨i, hi, rfl⟩ :=
              List.mem_iff_getElem.mp (x.graph.mem_distinctVertices.mpr (hSV v hv))
            refine ⟨i, ⟨hi, ?_⟩, ?_⟩ <;>
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
            exact hv
        rw [← Finset.card_image_of_injOn hinj, himg, hScard]
      let Sact : Finset ℕ := Sidx ∩ act.toFinset
      let Rset : Finset ℕ := act.toFinset \ Sact
      have hR_card : Rset.card ≤ n - x.m := by
        have hsub_act : act.toFinset ⊆ Finset.range n := fun i hi ↦
          Finset.mem_range.mpr ((mem_coCompActive_iff x.graph i).mp (List.mem_toFinset.mp hi)).1
        have hSidx_sub : Sidx ⊆ Sact ∪ ((Finset.range n) \ act.toFinset) := by
          intro i hi
          by_cases hA : i ∈ act.toFinset
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hi, hA⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hi).1, hA⟩)
        have hle1 := Finset.card_le_card hSidx_sub
        have hle2 := Finset.card_union_le Sact ((Finset.range n) \ act.toFinset)
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_act, Finset.card_range,
          List.toFinset_card_of_nodup (nodup_coCompActive x.graph), hnAct_eq] at hle2
        have hSact_sub : Sact ⊆ act.toFinset := Finset.inter_subset_right
        have hR_eq : Rset.card = nAct - Sact.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSact_sub,
            List.toFinset_card_of_nodup (nodup_coCompActive x.graph), hnAct_eq]
        have hSact_le : Sact.card ≤ nAct := by
          have := Finset.card_le_card hSact_sub
          rwa [List.toFinset_card_of_nodup (nodup_coCompActive x.graph), hnAct_eq] at this
        omega
      let yBit (j : ℕ) : Bool := decide ((edges.getD j (0, 0)).1 ∈ Sact)
      let yIdx (j : ℕ) : ℕ := if yBit j then 4 * j + 1 else 4 * j + 2
      let zIdx (j : ℕ) : ℕ := if yBit j then 4 * j + 2 else 4 * j + 1
      let yCol (j : ℕ) : ℕ := if yBit j then (edges.getD j (0, 0)).1 else (edges.getD j (0, 0)).2
      let zCol (j : ℕ) : ℕ := if yBit j then (edges.getD j (0, 0)).2 else (edges.getD j (0, 0)).1
      have hzCol_mem : ∀ j (hj : j < m), zCol j ∈ Rset := by
        intro j hj
        have he_get : edges.getD j (0, 0) = edges[j]'hj := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
        obtain ⟨h1, h2, hlt12, hadj⟩ := (mem_coCompEdges_iff x.graph (edges[j]'hj)).mp
          (List.getElem_mem hj)
        have ha1 : (edges[j]'hj).1 ∈ act.toFinset := List.mem_toFinset.mpr
          ((mem_coCompActive_iff x.graph _).mpr ⟨h1, _, h2, hadj⟩)
        have ha2 : (edges[j]'hj).2 ∈ act.toFinset := List.mem_toFinset.mpr
          ((mem_coCompActive_iff x.graph _).mpr ⟨h2, _, h1, hadj.symm⟩)
        by_cases h1S : (edges[j]'hj).1 ∈ Sact
        · have hz : zCol j = (edges[j]'hj).2 := by
            simp only [zCol, yBit, he_get, h1S, decide_true, ↓reduceIte]
          rw [hz]
          refine Finset.mem_sdiff.mpr ⟨ha2, fun h2S ↦ ?_⟩
          have huS : V[(edges[j]'hj).1] ∈ S := by
            have := (Finset.mem_filter.mp (Finset.mem_inter.mp h1S).1).2
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] at this
            exact this
          have hvS : V[(edges[j]'hj).2] ∈ S := by
            have := (Finset.mem_filter.mp (Finset.mem_inter.mp h2S).1).2
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2] at this
            exact this
          have hne : V[(edges[j]'hj).1] ≠ V[(edges[j]'hj).2] := fun hEq ↦ by
            have := List.nodup_iff_injective_getElem.mp x.graph.nodup_distinctVertices
              (a₁ := ⟨_, h1⟩) (a₂ := ⟨_, h2⟩) hEq
            simp at this; omega
          exact hSind huS hvS hne hadj
        · have hz : zCol j = (edges[j]'hj).1 := by
            simp only [zCol, yBit, he_get, h1S, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [hz]
          exact Finset.mem_sdiff.mpr ⟨ha1, h1S⟩
      let spine : Set {w // w ∈ G.vertices} :=
        {w | ∃ j < m, w.1 = 4 * j ∨ w.1 = yIdx j ∨ w.1 = 4 * j + 3}
      let offArea (v : ℕ) : Set {w // w ∈ G.vertices} :=
        spine ∪ {w | ∃ j < m, w.1 = zIdx j ∧ zCol j = v}
      let diamArea (j : ℕ) : Set {w // w ∈ G.vertices} :=
        {w | w.1 = 4 * j ∨ w.1 = yIdx j ∨ w.1 = 4 * j + 3}
      have hy_lay_eq : ∀ j, diamondLayer (yIdx j) = 3 * j + 1 := by
        intro j; dsimp only [yIdx]; split_ifs
        · rw [diamondLayer_four_mul_add j 1 (by decide)]; simp
        · rw [diamondLayer_four_mul_add j 2 (by decide)]; simp
      have hz_lay_eq : ∀ j, diamondLayer (zIdx j) = 3 * j + 1 := by
        intro j; dsimp only [zIdx]; split_ifs
        · rw [diamondLayer_four_mul_add j 2 (by decide)]; simp
        · rw [diamondLayer_four_mul_add j 1 (by decide)]; simp
      have ha_lay_eq : ∀ j, diamondLayer (4 * j) = 3 * j := fun j ↦ by
        rw [show 4 * j = 4 * j + 0 by omega, diamondLayer_four_mul_add j 0 (by decide)]; simp
      have hd_lay_eq : ∀ j, diamondLayer (4 * j + 3) = 3 * j + 2 := fun j ↦ by
        rw [diamondLayer_four_mul_add j 3 (by decide)]; simp
      have hadj_4 : ∀ (u w : {z // z ∈ G.vertices}),
          u.1 ≠ w.1 → ¬ (diamondLayer u.1 + 2 ≤ diamondLayer w.1 ∨
            diamondLayer w.1 + 2 ≤ diamondLayer u.1) → G.induced.Adj u w :=
        fun u w hne hlay ↦
          (buildCoCompPainting_adj_iff x u w).mpr ⟨fun h ↦ hne (congrArg Subtype.val h), hlay⟩
      have hdiam_area : ∀ j (hj : j < m), IsPaintingArea G.induced (diamArea j) := by
        intro j hj
        rw [isPaintingArea_iff]
        have hy_lt : yIdx j < 4 * m := by dsimp only [yIdx]; split_ifs <;> omega
        refine ⟨⟨vtx (yIdx j) hy_lt, Or.inr (Or.inl rfl)⟩, fun a b ↦ ?_⟩
        let yv : diamArea j := ⟨vtx (yIdx j) hy_lt, Or.inr (Or.inl rfl)⟩
        have hreach : ∀ u : diamArea j, (G.induced.induce (diamArea j)).Reachable yv u := by
          rintro ⟨u, hu⟩
          rcases hu with h0 | h1 | h3
          · refine SimpleGraph.Adj.reachable ?_
            change G.induced.Adj (vtx (yIdx j) hy_lt) u
            exact hadj_4 _ _ (by dsimp only [vtx, yIdx]; rw [h0]; split_ifs <;> omega)
              (by dsimp only [vtx]; rw [hy_lay_eq, h0, ha_lay_eq]; omega)
          · have : yv = ⟨u, Or.inr (Or.inl h1)⟩ := Subtype.ext (Subtype.ext h1.symm)
            rw [this]
          · refine SimpleGraph.Adj.reachable ?_
            change G.induced.Adj (vtx (yIdx j) hy_lt) u
            exact hadj_4 _ _ (by dsimp only [vtx, yIdx]; rw [h3]; split_ifs <;> omega)
              (by dsimp only [vtx]; rw [hy_lay_eq, h3, hd_lay_eq]; omega)
        exact (hreach a).symm.trans (hreach b)
      have hoff_area : ∀ v, IsPaintingArea G.induced (offArea v) := by
        intro v
        rw [isPaintingArea_iff]
        refine ⟨⟨vtx 0 (by omega), Or.inl ⟨0, hm_pos, Or.inl rfl⟩⟩, fun x₁ x₂ ↦ ?_⟩
        let a0 : offArea v := ⟨vtx 0 (by omega), Or.inl ⟨0, hm_pos, Or.inl rfl⟩⟩
        have hstep_a : ∀ j (hj : j < m),
            (G.induced.induce (offArea v)).Reachable a0
              ⟨vtx (4 * j) (by omega), Or.inl ⟨j, hj, Or.inl rfl⟩⟩ := by
          intro j
          induction j with
          | zero => intro _; exact SimpleGraph.Reachable.refl _
          | succ j ih =>
            intro hj
            have hj' : j < m := by omega
            have hy_lt : yIdx j < 4 * m := by dsimp only [yIdx]; split_ifs <;> omega
            have h1 : (G.induced.induce (offArea v)).Adj
                ⟨vtx (4 * j) (by omega), Or.inl ⟨j, hj', Or.inl rfl⟩⟩
                ⟨vtx (yIdx j) hy_lt, Or.inl ⟨j, hj', Or.inr (Or.inl rfl)⟩⟩ := by
              change G.induced.Adj (vtx (4 * j) (by omega)) (vtx (yIdx j) hy_lt)
              exact hadj_4 _ _ (by dsimp only [vtx, yIdx]; split_ifs <;> omega)
                (by dsimp only [vtx]; rw [ha_lay_eq, hy_lay_eq]; omega)
            have h2 : (G.induced.induce (offArea v)).Adj
                ⟨vtx (yIdx j) hy_lt, Or.inl ⟨j, hj', Or.inr (Or.inl rfl)⟩⟩
                ⟨vtx (4 * j + 3) (by omega), Or.inl ⟨j, hj', Or.inr (Or.inr rfl)⟩⟩ := by
              change G.induced.Adj (vtx (yIdx j) hy_lt) (vtx (4 * j + 3) (by omega))
              exact hadj_4 _ _ (by dsimp only [vtx, yIdx]; split_ifs <;> omega)
                (by dsimp only [vtx]; rw [hy_lay_eq, hd_lay_eq]; omega)
            have h3 : (G.induced.induce (offArea v)).Adj
                ⟨vtx (4 * j + 3) (by omega), Or.inl ⟨j, hj', Or.inr (Or.inr rfl)⟩⟩
                ⟨vtx (4 * (j + 1)) (by omega), Or.inl ⟨j + 1, hj, Or.inl rfl⟩⟩ := by
              change G.induced.Adj (vtx (4 * j + 3) (by omega)) (vtx (4 * (j + 1)) (by omega))
              exact hadj_4 _ _ (by dsimp only [vtx]; omega)
                (by dsimp only [vtx]; rw [hd_lay_eq, ha_lay_eq]; omega)
            exact (ih hj').trans (h1.reachable.trans (h2.reachable.trans h3.reachable))
        have hreach : ∀ u : offArea v, (G.induced.induce (offArea v)).Reachable a0 u := by
          rintro ⟨u, hu⟩
          rcases hu with ⟨j, hj, h0 | h1 | h3⟩ | ⟨j, hj, hz, hvz⟩
          · have : (⟨vtx (4 * j) (by omega), Or.inl ⟨j, hj, Or.inl rfl⟩⟩ : offArea v) =
                ⟨u, Or.inl ⟨j, hj, Or.inl h0⟩⟩ := Subtype.ext (Subtype.ext h0.symm)
            rw [← this]; exact hstep_a j hj
          · have hstep : (G.induced.induce (offArea v)).Adj
                ⟨vtx (4 * j) (by omega), Or.inl ⟨j, hj, Or.inl rfl⟩⟩
                ⟨u, Or.inl ⟨j, hj, Or.inr (Or.inl h1)⟩⟩ := by
              change G.induced.Adj (vtx (4 * j) (by omega)) u
              exact hadj_4 _ _
                (by dsimp only [vtx]; rw [h1]; dsimp only [yIdx]; split_ifs <;> omega)
                (by dsimp only [vtx]; rw [ha_lay_eq, h1, hy_lay_eq]; omega)
            exact (hstep_a j hj).trans hstep.reachable
          · have hy_lt : yIdx j < 4 * m := by dsimp only [yIdx]; split_ifs <;> omega
            have h1 : (G.induced.induce (offArea v)).Adj
                ⟨vtx (4 * j) (by omega), Or.inl ⟨j, hj, Or.inl rfl⟩⟩
                ⟨vtx (yIdx j) hy_lt, Or.inl ⟨j, hj, Or.inr (Or.inl rfl)⟩⟩ := by
              change G.induced.Adj (vtx (4 * j) (by omega)) (vtx (yIdx j) hy_lt)
              exact hadj_4 _ _ (by dsimp only [vtx, yIdx]; split_ifs <;> omega)
                (by dsimp only [vtx]; rw [ha_lay_eq, hy_lay_eq]; omega)
            have h2 : (G.induced.induce (offArea v)).Adj
                ⟨vtx (yIdx j) hy_lt, Or.inl ⟨j, hj, Or.inr (Or.inl rfl)⟩⟩
                ⟨u, Or.inl ⟨j, hj, Or.inr (Or.inr h3)⟩⟩ := by
              change G.induced.Adj (vtx (yIdx j) hy_lt) u
              exact hadj_4 _ _ (by dsimp only [vtx, yIdx]; rw [h3]; split_ifs <;> omega)
                (by dsimp only [vtx]; rw [hy_lay_eq, h3, hd_lay_eq]; omega)
            exact (hstep_a j hj).trans (h1.reachable.trans h2.reachable)
          · have hstep : (G.induced.induce (offArea v)).Adj
                ⟨vtx (4 * j) (by omega), Or.inl ⟨j, hj, Or.inl rfl⟩⟩
                ⟨u, Or.inr ⟨j, hj, hz, hvz⟩⟩ := by
              change G.induced.Adj (vtx (4 * j) (by omega)) u
              exact hadj_4 _ _
                (by dsimp only [vtx]; rw [hz]; dsimp only [zIdx]; split_ifs <;> omega)
                (by dsimp only [vtx]; rw [ha_lay_eq, hz, hz_lay_eq]; omega)
            exact (hstep_a j hj).trans hstep.reachable
        exact (hreach x₁).symm.trans (hreach x₂)
      set Rlist : List ℕ := Rset.toList
      set phase1 : List (Stroke {w // w ∈ G.vertices} ℕ) :=
        Rlist.map fun v ↦ ⟨offArea v, 2 * v⟩
      set phase2 : List (Stroke {w // w ∈ G.vertices} ℕ) :=
        (List.range m).map fun j ↦ ⟨diamArea j, 2 * j + 1⟩
      set phase3 : List (Stroke {w // w ∈ G.vertices} ℕ) :=
        (List.range m).map fun j ↦ ⟨{w | w.1 = yIdx j}, 2 * yCol j⟩
      set P : List (Stroke {w // w ∈ G.vertices} ℕ) := phase1 ++ phase2 ++ phase3
      have hlen1 : phase1.length = Rlist.length := List.length_map _
      have hlen2 : phase2.length = m := by simp [phase2]
      have hlen3 : phase3.length = m := by simp [phase3]
      have hlen12 : (phase1 ++ phase2).length = phase1.length + phase2.length :=
        List.length_append
      have hlenP : P.length = (phase1 ++ phase2).length + phase3.length := List.length_append
      have hP_ph1 : ∀ (t : ℕ) (ht : t < Rlist.length) (htP : t < P.length),
          P[t]'htP = ⟨offArea Rlist[t], 2 * Rlist[t]⟩ := by
        intro t ht htP
        have ht1 : t < phase1.length := by omega
        have ht12 : t < (phase1 ++ phase2).length := by omega
        simp only [P, List.getElem_append_left ht12, List.getElem_append_left ht1,
          phase1, List.getElem_map]
      have hP_ph2 : ∀ (t : ℕ) (ht1 : phase1.length ≤ t) (ht12 : t < (phase1 ++ phase2).length)
          (htP : t < P.length),
          P[t]'htP = ⟨diamArea (t - phase1.length), 2 * (t - phase1.length) + 1⟩ := by
        intro t ht1 ht12 htP
        have hlt : t - phase1.length < m := by omega
        simp only [P, List.getElem_append_left ht12, List.getElem_append_right ht1,
          phase2, List.getElem_map, List.getElem_range]
      have hP_ph3 : ∀ (t : ℕ) (ht12 : (phase1 ++ phase2).length ≤ t) (htP : t < P.length),
          P[t]'htP = ⟨{w | w.1 = yIdx (t - (phase1 ++ phase2).length)},
            2 * yCol (t - (phase1 ++ phase2).length)⟩ := by
        intro t ht12 htP
        have hlt : t - (phase1 ++ phase2).length < m := by omega
        simp only [P, List.getElem_append_right ht12, phase3, List.getElem_map, List.getElem_range]
      have hPlen : P.length ≤ n + 2 * m - x.m := by
        have hRlen : Rlist.length = Rset.card := Finset.length_toList Rset
        omega
      rw [canPaintInLe_iff]
      refine ⟨P, ?_, hPlen⟩
      rw [isPaintingPlan_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro hnil
        have : P.length = 0 := by simp [hnil]
        omega
      · intro σ hσ
        rcases List.mem_append.mp hσ with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h1; exact hoff_area v
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h2
            exact hdiam_area j (List.mem_range.mp hj)
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h3
          have hj_lt : j < m := List.mem_range.mp hj
          have hy_lt : yIdx j < 4 * m := by dsimp only [yIdx]; split_ifs <;> omega
          have hset : ({w : {w // w ∈ G.vertices} | w.1 = yIdx j} : Set _) =
              {vtx (yIdx j) hy_lt} := by
            ext w; simp [vtx, Subtype.ext_iff]
          rw [hset]
          exact isPaintingArea_singleton _ _
      · funext w
        rw [totalPainting_apply]
        have hw_lt : w.1 < 4 * m := List.mem_range.mp w.2
        set j := w.1 / 4; set r := w.1 % 4
        have hj : j < m := by omega
        have hr : r < 4 := Nat.mod_lt _ (by decide)
        have hw_eq : w = vtx (4 * j + r) (by omega) := Subtype.ext (by dsimp only [vtx]; omega)
        have htmpl_w : inst.template w =
            if r = 0 then 2 * j + 1
            else if r = 1 then 2 * (edges[j]'hj).1
            else if r = 2 then 2 * (edges[j]'hj).2
            else 2 * j + 1 := by
          rw [hw_eq, htmpl j hj r hr]
        rw [htmpl_w]
        by_cases hr03 : r = 0 ∨ r = 3
        · have ht12 : phase1.length + j < (phase1 ++ phase2).length := by omega
          have htP : phase1.length + j < P.length := by omega
          have hPt := hP_ph2 (phase1.length + j) (Nat.le_add_right _ _) ht12 htP
          refine (applyPlan_eq_some_of_last (i := phase1.length + j) htP ?_ ?_).trans ?_
          · rw [hPt]
            simp only [Nat.add_sub_cancel_left]
            rcases hr03 with hr0 | hr3
            · exact Or.inl (by omega)
            · exact Or.inr (Or.inr (by omega))
          · intro t ht hgt
            by_cases ht12' : t < (phase1 ++ phase2).length
            · rw [hP_ph2 t (by omega) ht12' ht]
              rintro (h0 | h1 | h3)
              · omega
              · dsimp only [yIdx] at h1; split_ifs at h1 <;> omega
              · omega
            · rw [hP_ph3 t (Nat.not_lt.mp ht12') ht]
              intro hEq
              change w.1 = yIdx (t - (phase1 ++ phase2).length) at hEq
              dsimp only [yIdx] at hEq; split_ifs at hEq <;> omega
          · rw [hPt]
            simp only [Nat.add_sub_cancel_left]
            rcases hr03 with hr0 | hr3
            · simp [hr0]
            · simp [hr3]
        · by_cases hwy : w.1 = yIdx j
          · have htP : (phase1 ++ phase2).length + j < P.length := by omega
            have hPt := hP_ph3 ((phase1 ++ phase2).length + j) (Nat.le_add_right _ _) htP
            refine (applyPlan_eq_some_of_last (i := (phase1 ++ phase2).length + j)
              htP ?_ ?_).trans ?_
            · rw [hPt]
              change w.1 = yIdx ((phase1 ++ phase2).length + j - (phase1 ++ phase2).length)
              simpa [Nat.add_sub_cancel_left] using hwy
            · intro t ht hgt
              rw [hP_ph3 t (by omega) ht]
              intro hEq
              change w.1 = yIdx (t - (phase1 ++ phase2).length) at hEq
              rw [hwy] at hEq
              dsimp only [yIdx] at hEq; split_ifs at hEq <;> omega
            · rw [hPt]
              simp only [Nat.add_sub_cancel_left]
              have he_get : edges.getD j (0, 0) = edges[j]'hj := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
              by_cases hyb : yBit j = true
              · simp only [yCol, yIdx, hyb, ↓reduceIte, he_get] at hwy ⊢
                have hr1 : r = 1 := by omega
                simp [hr1]
              · have hyb' : yBit j = false := Bool.eq_false_iff.mpr hyb
                simp only [yCol, yIdx, hyb', Bool.false_eq_true, ↓reduceIte, he_get] at hwy ⊢
                have hr2 : r = 2 := by omega
                simp [hr2]
          · have hwz : w.1 = zIdx j := by
              dsimp only [yIdx, zIdx] at hwy ⊢
              split_ifs at hwy ⊢ <;> omega
            have hzR : zCol j ∈ Rset := hzCol_mem j hj
            obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hzR)
            have hidx' : idx < Rlist.length := hidx
            have hget' : Rlist[idx]'hidx' = zCol j := hget
            have htP : idx < P.length := by omega
            have hPt := hP_ph1 idx hidx' htP
            refine (applyPlan_eq_some_of_last (i := idx) htP ?_ ?_).trans ?_
            · rw [hPt, hget']
              exact Or.inr ⟨j, hj, hwz, rfl⟩
            · intro t ht hgt
              by_cases ht1 : t < phase1.length
              · have ht1' : t < Rlist.length := by omega
                rw [hP_ph1 t ht1' ht]
                rintro (⟨j', _, h0 | h1 | h3⟩ | ⟨j', _, hz', hcol'⟩)
                · omega
                · have hj_eq : j' = j := by dsimp only [yIdx] at h1; split_ifs at h1 <;> omega
                  subst hj_eq; exact hwy h1
                · omega
                · have hj_eq : j' = j := by dsimp only [zIdx] at hz'; split_ifs at hz' <;> omega
                  subst hj_eq
                  have hinj := List.nodup_iff_injective_getElem.mp (Finset.nodup_toList Rset)
                    (a₁ := ⟨t, ht1'⟩) (a₂ := ⟨idx, hidx'⟩) (hcol'.symm.trans hget'.symm)
                  simp at hinj; omega
              · by_cases ht12 : t < (phase1 ++ phase2).length
                · rw [hP_ph2 t (Nat.not_lt.mp ht1) ht12 ht]
                  rintro (h0 | h1 | h3)
                  · omega
                  · have hj_eq : t - phase1.length = j := by
                      dsimp only [yIdx] at h1; split_ifs at h1 <;> omega
                    rw [hj_eq] at h1; exact hwy h1
                  · omega
                · rw [hP_ph3 t (Nat.not_lt.mp ht12) ht]
                  intro hEq
                  change w.1 = yIdx (t - (phase1 ++ phase2).length) at hEq
                  have hj_eq : t - (phase1 ++ phase2).length = j := by
                    dsimp only [yIdx] at hEq; split_ifs at hEq <;> omega
                  rw [hj_eq] at hEq; exact hwy hEq
            · rw [hPt, hget']
              have he_get : edges.getD j (0, 0) = edges[j]'hj := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
              by_cases hyb : yBit j = true
              · simp only [zCol, zIdx, hyb, ↓reduceIte, he_get] at hwz ⊢
                have hr2 : r = 2 := by omega
                simp [hr2]
              · have hyb' : yBit j = false := Bool.eq_false_iff.mpr hyb
                simp only [zCol, zIdx, hyb', Bool.false_eq_true, ↓reduceIte, he_get] at hwz ⊢
                have hr1 : r = 1 := by omega
                simp [hr1]

/-- **Corollary 7 (co-comparability graphs)**: **Miniature Painting** restricted to
co-comparability graphs is `NP`-complete. -/
theorem npComplete_miniaturePainting_coComparability :
    NPComplete encPaintingDecisionInstance
      (MiniaturePaintingLang (fun inst ↦ IsCoComparabilityGraph inst.graph.induced)) := by
  refine ⟨miniaturePainting_coComparability_mem_NP, ?_⟩
  exact Cslib.Complexity.IndependentSet_npComplete.2.trans
    ⟨indepSetToCoCompPainting, computableInPolyTime_indepSetToCoCompPainting,
      fun x ↦ (mem_miniaturePainting_coComp_iff x).symm⟩

/-- **Corollary 7 (AT-free graphs)**: **Miniature Painting** restricted to asteroidal-triple-free
graphs is `NP`-complete. -/
theorem npComplete_miniaturePainting_atFree :
    NPComplete encPaintingDecisionInstance
      (MiniaturePaintingLang (fun inst ↦ IsATFree inst.graph.induced)) := by
  refine ⟨miniaturePainting_atFree_mem_NP, ?_⟩
  refine Cslib.Complexity.IndependentSet_npComplete.2.trans
    ⟨indepSetToCoCompPainting, computableInPolyTime_indepSetToCoCompPainting, fun x ↦ ?_⟩
  rw [← mem_miniaturePainting_coComp_iff x, mem_miniaturePaintingLang_iff,
    mem_miniaturePaintingLang_iff]
  have hcc := indepSetToCoCompPainting_isCoComparability x
  exact ⟨fun ⟨_, h⟩ ↦ ⟨isATFree_of_isCoComparability hcc, h⟩, fun ⟨_, h⟩ ↦ ⟨hcc, h⟩⟩

end CoCompHardness

end Papers.arxiv_2602_00690
