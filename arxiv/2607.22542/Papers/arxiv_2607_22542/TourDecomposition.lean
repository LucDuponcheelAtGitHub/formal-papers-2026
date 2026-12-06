module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thieu Khang Nguyen, Thu Huong Dang,
   Truong-Son Hy, "A Hybrid Matheuristic Framework for the Chinese Postman Problem with
   Load-Dependent Costs", arXiv:2607.22542v1, https://arxiv.org/abs/2607.22542. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22542.Defs

import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

/-!
# Segmented Tour Decomposition and Optimal Tour Attainment for CPP-LC

Equivalence between covering closed walks and precedence-respecting `m`-segment tours, simple-path
deadheading reduction, and attainment of the optimal CPP-LC tour cost on finite connected graphs,
corresponding to Sections 2.1–2.2 of Thieu Khang Nguyen, Thu Huong Dang, and Truong-Son Hy,
*"A Hybrid Matheuristic Framework for the Chinese Postman Problem with Load-Dependent Costs"*
(`arXiv:2607.22542v1`, `main.tex`).

## Main declarations

- **Segmented tour walk reconstruction**:
  - `Papers.arxiv_2607_22542.SegmentedTour.segStart`,
    `Papers.arxiv_2607_22542.SegmentedTour.suffixWalk`,
    `Papers.arxiv_2607_22542.SegmentedTour.toCoveringTour`,
    `Papers.arxiv_2607_22542.SegmentedTour.isCoveringTour_toCoveringTour`,
    `Papers.arxiv_2607_22542.SegmentedTour.walkCost_toCoveringTour_eq_segmentedTourCost`.
- **First-traversal decomposition into simple-path segmented tours**:
  - `Papers.arxiv_2607_22542.exists_simple_segmentedTour_of_isCoveringTour`: decomposes any
    covering closed walk at `I.depot` into a `SegmentedTour` whose deadheading walks are simple
    paths (`Walk.IsPath`) without increasing traversal cost.
- **Optimal tour value and existence**:
  - `Papers.arxiv_2607_22542.CppLcInstance.tourOptVal`,
    `Papers.arxiv_2607_22542.CppLcInstance.tourOptVal_nonneg`,
    `Papers.arxiv_2607_22542.CppLcInstance.tourOptVal_le_walkCost`,
    `Papers.arxiv_2607_22542.CppLcInstance.exists_optimal_coveringTour`.

## Source correspondence

Anchored to `main.tex`:
- Section 2.1 (`main.tex:176-186`): `CppLcInstance.tourOptVal`,
  `CppLcInstance.exists_optimal_coveringTour`.
- Section 2.2 (`main.tex:188-232`, `m`-segment partition and precedence):
  `SegmentedTour.toCoveringTour`, `SegmentedTour.walkCost_toCoveringTour_eq_segmentedTourCost`,
  `exists_simple_segmentedTour_of_isCoveringTour`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for compiled source discrepancies in
Sections 2.2–2.3.
-/

public section

namespace Papers.arxiv_2607_22542

section SegmentedTourWalk

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
variable {I : CppLcInstance G} {hm : 0 < G.edgeFinset.card}

/-- Start vertex of the suffix walk beginning at segment index `k` (or `I.depot` when
`k ≥ G.edgeFinset.card`). -/
abbrev SegmentedTour.segStart (S : SegmentedTour I hm) (k : ℕ) : V :=
  if h : k < G.edgeFinset.card then (S.serviceDart ⟨k, h⟩).fst else I.depot

/-- Walk obtained by concatenating segments `k, k + 1, ..., m - 1` of `S`. -/
def SegmentedTour.suffixWalk (S : SegmentedTour I hm) (k : ℕ) : G.Walk (S.segStart k) I.depot :=
  if hk : k < G.edgeFinset.card then
    (SimpleGraph.Walk.cons (S.serviceDart ⟨k, hk⟩).adj
      ((S.deadheadWalk ⟨k, hk⟩).append (S.suffixWalk (k + 1)))).copy
      (by simp [SegmentedTour.segStart, hk]) rfl
  else SimpleGraph.Walk.nil.copy (by simp [SegmentedTour.segStart, hk]) rfl
termination_by G.edgeFinset.card - k

private lemma darts_suffixWalk_of_lt (S : SegmentedTour I hm) {k : ℕ}
    (hk : k < G.edgeFinset.card) :
    (S.suffixWalk k).darts = S.serviceDart ⟨k, hk⟩ ::
      ((S.deadheadWalk ⟨k, hk⟩).darts ++ (S.suffixWalk (k + 1)).darts) := by
  rw [SegmentedTour.suffixWalk]; simp [hk]

private lemma darts_suffixWalk_of_not_lt (S : SegmentedTour I hm) {k : ℕ}
    (hk : ¬k < G.edgeFinset.card) : (S.suffixWalk k).darts = [] := by
  rw [SegmentedTour.suffixWalk]; simp [hk]

private lemma edges_suffixWalk_of_lt (S : SegmentedTour I hm) {k : ℕ}
    (hk : k < G.edgeFinset.card) :
    (S.suffixWalk k).edges = (S.serviceDart ⟨k, hk⟩).edge ::
      ((S.deadheadWalk ⟨k, hk⟩).edges ++ (S.suffixWalk (k + 1)).edges) := by
  rw [SimpleGraph.Walk.edges_eq_map_darts, darts_suffixWalk_of_lt S hk]
  simp [SimpleGraph.Walk.edges_eq_map_darts]

/-- Closed walk at `I.depot` obtained by concatenating all `m` segments of `S`. -/
def SegmentedTour.toCoveringTour (S : SegmentedTour I hm) : G.Walk I.depot I.depot :=
  (S.suffixWalk 0).copy (by simp [SegmentedTour.segStart, hm, S.fst_zero]) rfl

private lemma darts_toCoveringTour (S : SegmentedTour I hm) :
    S.toCoveringTour.darts = (S.suffixWalk 0).darts := by simp [SegmentedTour.toCoveringTour]

private lemma serviceDart_mem_edges_suffixWalk (S : SegmentedTour I hm) :
    ∀ (r : ℕ) (k : ℕ), G.edgeFinset.card - k = r →
      ∀ j : Fin G.edgeFinset.card, k ≤ j.val → (S.serviceDart j).edge ∈ (S.suffixWalk k).edges := by
  intro r; induction r with
  | zero => intro k hr j hkj; exact absurd (hkj.trans_lt j.isLt) (not_lt.mpr (by omega))
  | succ r ih =>
    intro k hr j hkj; have hk : k < G.edgeFinset.card := by omega
    rw [edges_suffixWalk_of_lt S hk, List.mem_cons, List.mem_append]
    rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (ih (k + 1) (by omega) j hlt))

/-- Every `SegmentedTour` yields a valid `IsCoveringTour` at `I.depot`. -/
theorem SegmentedTour.isCoveringTour_toCoveringTour (S : SegmentedTour I hm) :
    IsCoveringTour G I.depot S.toCoveringTour := by
  intro e he; obtain ⟨j, rfl⟩ := S.mem_image_serviceDart_edge he
  rw [SegmentedTour.toCoveringTour, SimpleGraph.Walk.edges_copy]
  exact serviceDart_mem_edges_suffixWalk S G.edgeFinset.card 0 (Nat.sub_zero _) j (Nat.zero_le _)

private noncomputable def servedPrefix [DecidableEq V] (S : SegmentedTour I hm)
    (k : ℕ) : Finset (Sym2 V) :=
  (Finset.univ.filter (fun l : Fin G.edgeFinset.card ↦ l.val < k)).image
    (fun l ↦ (S.serviceDart l).edge)

private noncomputable def remLoadAt (S : SegmentedTour I hm) (k : ℕ) : ℝ :=
  I.totalDemand - ∑ l ∈ Finset.univ.filter (fun l : Fin G.edgeFinset.card ↦ l.val < k),
    I.demand (S.serviceDart l).edge

private lemma remLoadAt_of_lt (S : SegmentedTour I hm) {k : ℕ}
    (hk : k < G.edgeFinset.card) : remLoadAt S k = S.loadBefore ⟨k, hk⟩ := by
  rw [remLoadAt, S.loadBefore_def]; congr 2

private lemma walkTraversalAux_suffixWalk [DecidableEq V] (S : SegmentedTour I hm) :
    ∀ (r : ℕ) (k : ℕ), G.edgeFinset.card - k = r → k ≤ G.edgeFinset.card → ∀ c₀ : ℝ,
      (walkTraversalAux I (c₀, servedPrefix S k, remLoadAt S k) (S.suffixWalk k).darts).1 =
        c₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin G.edgeFinset.card ↦ k ≤ j.val),
          (I.serviceCost (S.serviceDart j).edge (S.loadBefore j) +
            (S.deadheadWalk j).weight I.adjLen * (I.curbWeight + S.loadAfter j)) := by
  intro r; induction r with
  | zero =>
    intro k hr _ c₀; have hk : ¬k < G.edgeFinset.card := by omega
    rw [darts_suffixWalk_of_not_lt S hk, walkTraversalAux_nil]
    have hfilt : Finset.univ.filter (fun j : Fin G.edgeFinset.card ↦ k ≤ j.val) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]; exact j.isLt.trans_le (not_lt.mp hk)
    simp [hfilt]
  | succ r ih =>
    intro k hr _ c₀; have hk : k < G.edgeFinset.card := by omega
    let jk : Fin G.edgeFinset.card := ⟨k, hk⟩
    have hnot : (S.serviceDart jk).edge ∉ servedPrefix S k := by
      intro hmem; rcases Finset.mem_image.mp hmem with ⟨l, hl, heq⟩
      have hl_lt : l.val < k := (Finset.mem_filter.mp hl).2
      have hval : l.val = k := congrArg Fin.val (S.edge_injective heq); omega
    have hfilt_lt : Finset.univ.filter (fun l : Fin G.edgeFinset.card ↦ l.val < k + 1) =
        insert jk (Finset.univ.filter (fun l : Fin G.edgeFinset.card ↦ l.val < k)) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, jk]; omega
    have hserv_step :
        insert (S.serviceDart jk).edge (servedPrefix S k) = servedPrefix S (k + 1) := by
      rw [servedPrefix, servedPrefix, hfilt_lt, Finset.image_insert]
    have hload_step : remLoadAt S k - I.demand (S.serviceDart jk).edge = remLoadAt S (k + 1) := by
      rw [remLoadAt, remLoadAt, hfilt_lt, Finset.sum_insert (by simp [jk])]; ring
    have hload_after_eq : remLoadAt S (k + 1) = S.loadAfter jk := by
      rw [← hload_step, remLoadAt_of_lt S hk, S.loadAfter_eq_loadBefore_sub jk]
    have hdh_mem : ∀ e ∈ (S.deadheadWalk jk).edges, e ∈ servedPrefix S (k + 1) := by
      intro e he; obtain ⟨l, hl, rfl⟩ := S.deadhead_mem_prefix jk he
      exact Finset.mem_image.mpr
        ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_of_le hl⟩, rfl⟩
    rw [darts_suffixWalk_of_lt S hk,
      walkTraversalAux_cons_notMem I c₀ (servedPrefix S k) (remLoadAt S k) hnot,
      hserv_step, hload_step, walkTraversalAux_append,
      walkTraversalAux_of_forall_mem I _ (servedPrefix S (k + 1)) (remLoadAt S (k + 1))
        (S.deadheadWalk jk) hdh_mem, ih (k + 1) (by omega) hk _]
    have hfilt_ge : Finset.univ.filter (fun j : Fin G.edgeFinset.card ↦ k ≤ j.val) =
        insert jk (Finset.univ.filter (fun j : Fin G.edgeFinset.card ↦ k + 1 ≤ j.val)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, jk]; omega
    rw [hfilt_ge, Finset.sum_insert (by simp [jk]), remLoadAt_of_lt S hk, hload_after_eq]; ring

/-- The closed-walk traversal cost of `S.toCoveringTour` equals `S.segmentedTourCost`. -/
theorem SegmentedTour.walkCost_toCoveringTour_eq_segmentedTourCost [DecidableEq V]
    (S : SegmentedTour I hm) : I.walkCost S.toCoveringTour = S.segmentedTourCost := by
  rw [I.walkCost_def, I.walkTraversal_def, darts_toCoveringTour]
  have hs0 : servedPrefix S 0 = ∅ := by ext e; simp [servedPrefix]
  have hl0 : remLoadAt S 0 = I.totalDemand := by
    have hfilt : Finset.univ.filter (fun l : Fin G.edgeFinset.card ↦ l.val < 0) = ∅ := by
      ext l; simp
    rw [remLoadAt, hfilt, Finset.sum_empty, sub_zero]
  have h0 := walkTraversalAux_suffixWalk S G.edgeFinset.card 0 (Nat.sub_zero _) (Nat.zero_le _) 0
  rw [hs0, hl0] at h0; rw [h0, zero_add, S.segmentedTourCost_def]; congr 1; ext j; simp

end SegmentedTourWalk

section SegmentedDecomp

private lemma exists_split_first_unserved {V : Type*} {G : SimpleGraph V}
    (served : Finset (Sym2 V)) :
    ∀ {u v : V} (w : G.Walk u v), (∃ e ∈ w.edges, e ∉ served) →
      ∃ (d : G.Dart) (p : G.Walk u d.fst) (q : G.Walk d.snd v),
        d.edge ∉ served ∧ (∀ e ∈ p.edges, e ∈ served) ∧
          w = p.append (SimpleGraph.Walk.cons d.adj q)
  | _, _, .nil, ⟨_, he, _⟩ => by simp at he
  | u, v, .cons (v := v') hadj w', h => by
    let d₀ : G.Dart := ⟨(u, v'), hadj⟩
    by_cases hd₀ : d₀.edge ∈ served
    · have h' : ∃ e ∈ w'.edges, e ∉ served := by
        rcases h with ⟨e, he, hes⟩; rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | he'
        · exact absurd hd₀ hes
        · exact ⟨e, he', hes⟩
      obtain ⟨d, p', q, hd_not, hp', hEq⟩ := exists_split_first_unserved served w' h'
      refine ⟨d, SimpleGraph.Walk.cons hadj p', q, hd_not, ?_, ?_⟩
      · intro e he; rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | he'
        · exact hd₀
        · exact hp' e he'
      · rw [SimpleGraph.Walk.cons_append, ← hEq]
    · exact ⟨d₀, SimpleGraph.Walk.nil, w', hd₀, fun _ hnil ↦ by simp at hnil, rfl⟩

private def partialDarts {V : Type*} {G : SimpleGraph V} {r : ℕ} (ds : Fin r → G.Dart)
    (dhs : ∀ (j : Fin r) (hj : j.val + 1 < r), G.Walk (ds j).snd (ds ⟨j.val + 1, hj⟩).fst)
    (k : ℕ) : List G.Dart :=
  if hk : k < r then
    ds ⟨k, hk⟩ ::
      ((if hk1 : k + 1 < r then (dhs ⟨k, hk⟩ hk1).darts else []) ++ partialDarts ds dhs (k + 1))
  else []
termination_by r - k

private lemma partialDarts_of_not_lt {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (ds : Fin r → G.Dart)
    (dhs : ∀ (j : Fin r) (hj : j.val + 1 < r), G.Walk (ds j).snd (ds ⟨j.val + 1, hj⟩).fst)
    {k : ℕ} (hk : ¬k < r) : partialDarts ds dhs k = [] := by rw [partialDarts]; simp [hk]

private lemma partialDarts_of_lt {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (ds : Fin r → G.Dart)
    (dhs : ∀ (j : Fin r) (hj : j.val + 1 < r), G.Walk (ds j).snd (ds ⟨j.val + 1, hj⟩).fst)
    {k : ℕ} (hk : k < r) :
    partialDarts ds dhs k =
      ds ⟨k, hk⟩ ::
        ((if hk1 : k + 1 < r then (dhs ⟨k, hk⟩ hk1).darts else []) ++
          partialDarts ds dhs (k + 1)) := by rw [partialDarts]; simp [hk]

private lemma partialDarts_congr {V : Type*} {G : SimpleGraph V} {r : ℕ} (ds : Fin r → G.Dart)
    (dhs₁ dhs₂ : ∀ (j : Fin r) (hj : j.val + 1 < r),
      G.Walk (ds j).snd (ds ⟨j.val + 1, hj⟩).fst)
    (hd : ∀ j hj, (dhs₁ j hj).darts = (dhs₂ j hj).darts) :
    ∀ (s k : ℕ), r - k = s → partialDarts ds dhs₁ k = partialDarts ds dhs₂ k := by
  intro s; induction s with
  | zero => intro k hk; have hge : ¬k < r := by omega
            rw [partialDarts_of_not_lt _ _ hge, partialDarts_of_not_lt _ _ hge]
  | succ s ih =>
    intro k hk; have hkr : k < r := by omega
    rw [partialDarts_of_lt _ _ hkr, partialDarts_of_lt _ _ hkr, ih (k + 1) (by omega)]
    by_cases hk1 : k + 1 < r <;> simp [hk1, hd]

private lemma partialDarts_succ_step {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (hr : 0 < r) (ds : Fin r → G.Dart)
    (dhs : ∀ (j : Fin r) (hj : j.val + 1 < r), G.Walk (ds j).snd (ds ⟨j.val + 1, hj⟩).fst)
    (d_new : G.Dart)
    (p_new : G.Walk (ds ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩).snd d_new.fst) :
    let ds' : Fin (r + 1) → G.Dart := fun j ↦ if h : j.val < r then ds ⟨j.val, h⟩ else d_new
    let dhs' : ∀ (j : Fin (r + 1)) (hj : j.val + 1 < r + 1),
        G.Walk (ds' j).snd (ds' ⟨j.val + 1, hj⟩).fst := fun j hj ↦
      if h : j.val + 1 < r then
        (dhs ⟨j.val, Nat.lt_of_succ_lt h⟩ h).copy
          (by simp [ds', Nat.lt_of_succ_lt h]) (by simp [ds', h])
      else
        p_new.copy
          (by have hjlt : j.val < r := by omega
              simp only [ds', hjlt, ↓reduceDIte]
              exact congrArg (fun x ↦ (ds x).snd) (Fin.ext (by dsimp; omega)))
          (by simp [ds', show j.val + 1 = r by omega])
    ∀ s k : ℕ, (r + 1) - k = s →
      partialDarts ds' dhs' k =
        if k < r then partialDarts ds dhs k ++ p_new.darts ++ [d_new]
        else if k = r then [d_new] else [] := by
  intro ds' dhs' s; induction s with
  | zero => intro k hk; have hge : ¬k < r + 1 := by omega
            rw [partialDarts_of_not_lt _ _ hge]; simp [show ¬k < r by omega, show k ≠ r by omega]
  | succ s ih =>
    intro k hk; by_cases hkr : k < r
    · rw [partialDarts_of_lt _ _ (Nat.lt_succ_of_lt hkr), partialDarts_of_lt _ _ hkr]
      simp only [hkr, ↓reduceIte, Nat.succ_lt_succ hkr, ↓reduceDIte]
      have hds_k : ds' ⟨k, Nat.lt_succ_of_lt hkr⟩ = ds ⟨k, hkr⟩ := by simp [ds', hkr]
      by_cases hk1 : k + 1 < r
      · have hih := ih (k + 1) (by omega); simp only [hk1, ↓reduceIte] at hih
        have hdhs_k : (dhs' ⟨k, Nat.lt_succ_of_lt hkr⟩ (Nat.succ_lt_succ hkr)).darts =
            (dhs ⟨k, hkr⟩ hk1).darts := by simp [dhs', hk1]
        simp only [hk1, ↓reduceDIte]; rw [hdhs_k, hds_k, hih]; simp [List.append_assoc]
      · have hk_eq : k + 1 = r := by omega
        have hih := ih (k + 1) (by omega); simp only [hk_eq, lt_irrefl, ↓reduceIte] at hih
        have hdhs_k : (dhs' ⟨k, Nat.lt_succ_of_lt hkr⟩ (Nat.succ_lt_succ hkr)).darts =
            p_new.darts := by simp [dhs', hk1]
        simp only [hk1, ↓reduceDIte]
        rw [hdhs_k, hds_k, hk_eq, hih, partialDarts_of_not_lt _ _ (lt_irrefl r)]; simp
    · by_cases hkeq : k = r
      · subst hkeq; rw [partialDarts_of_lt _ _ (Nat.lt_succ_self k),
          partialDarts_of_not_lt _ _ (by omega)]; simp [ds']
      · rw [partialDarts_of_not_lt _ _ (by omega)]; simp [hkr, hkeq]

private lemma mem_edges_partialDarts {V : Type*} {G : SimpleGraph V} {r : ℕ} (ds : Fin r → G.Dart)
    (dhs : ∀ (j : Fin r) (hj : j.val + 1 < r), G.Walk (ds j).snd (ds ⟨j.val + 1, hj⟩).fst)
    (hdh_mem : ∀ (j : Fin r) (hj : j.val + 1 < r) {e : Sym2 V},
      e ∈ (dhs j hj).edges → ∃ l ≤ j, e = (ds l).edge) :
    ∀ (s k : ℕ), r - k = s →
      ∀ d ∈ partialDarts ds dhs k, ∃ l : Fin r, d.edge = (ds l).edge := by
  intro s; induction s with
  | zero => intro k hk d hd; rw [partialDarts_of_not_lt _ _ (by omega)] at hd; simp at hd
  | succ s ih =>
    intro k hk d hd; have hkr : k < r := by omega
    rw [partialDarts_of_lt _ _ hkr, List.mem_cons, List.mem_append] at hd
    rcases hd with rfl | h_mid | h_tail
    · exact ⟨⟨k, hkr⟩, rfl⟩
    · by_cases hk1 : k + 1 < r
      · simp only [hk1, ↓reduceDIte] at h_mid
        exact hdh_mem ⟨k, hkr⟩ hk1 (SimpleGraph.Walk.edge_mem_edges_of_mem_darts h_mid)
          |>.elim fun l hl ↦ ⟨l, hl.2⟩
      · simp only [hk1, ↓reduceDIte] at h_mid; simp at h_mid
    · exact ih (k + 1) (by omega) d h_tail

private structure PartialSeg {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (I : CppLcInstance G) (hm : 0 < G.edgeFinset.card) (w : G.Walk I.depot I.depot) (r : ℕ) where
  hr_pos : 0 < r
  hr_le : r ≤ G.edgeFinset.card
  serviceDart : Fin r → G.Dart
  edge_injective : Function.Injective (fun j ↦ (serviceDart j).edge)
  fst_zero : (serviceDart ⟨0, hr_pos⟩).fst = I.depot
  deadheadWalk : ∀ (j : Fin r) (hj : j.val + 1 < r),
    G.Walk (serviceDart j).snd (serviceDart ⟨j.val + 1, hj⟩).fst
  deadhead_mem : ∀ (j : Fin r) (hj : j.val + 1 < r) {e : Sym2 V},
    e ∈ (deadheadWalk j hj).edges → ∃ l ≤ j, e = (serviceDart l).edge
  tail : G.Walk (serviceDart ⟨r - 1, Nat.sub_lt hr_pos Nat.one_pos⟩).snd I.depot
  darts_eq : partialDarts serviceDart deadheadWalk 0 ++ tail.darts = w.darts

private lemma partialDarts_eq_prefix_of_segmentedTour {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    {I : CppLcInstance G} {hm : 0 < G.edgeFinset.card} (S : SegmentedTour I hm) :
    let dhs : ∀ (j : Fin G.edgeFinset.card) (hj : j.val + 1 < G.edgeFinset.card),
        G.Walk (S.serviceDart j).snd (S.serviceDart ⟨j.val + 1, hj⟩).fst := fun j hj ↦
      (S.deadheadWalk j).copy rfl (by simp [hj])
    ∀ (s k : ℕ), G.edgeFinset.card - k = s → k < G.edgeFinset.card →
      partialDarts S.serviceDart dhs k ++
        (S.deadheadWalk ⟨G.edgeFinset.card - 1, Nat.sub_lt hm Nat.one_pos⟩).darts =
      (S.suffixWalk k).darts := by
  intro dhs s; induction s with
  | zero => intro k hk hkr; omega
  | succ s ih =>
    intro k hk hkr
    rw [partialDarts_of_lt _ _ hkr, darts_suffixWalk_of_lt S hkr]
    by_cases hk1 : k + 1 < G.edgeFinset.card
    · have hih := ih (k + 1) (by omega) hk1
      have hdhs : (dhs ⟨k, hkr⟩ hk1).darts = (S.deadheadWalk ⟨k, hkr⟩).darts := by
        dsimp only [dhs]; rw [SimpleGraph.Walk.darts_copy]
      simp only [hk1, ↓reduceDIte]; rw [hdhs]
      simpa [List.cons_append, List.append_assoc] using hih
    · have hkeq : k = G.edgeFinset.card - 1 := by omega
      subst hkeq; simp only [hk1, ↓reduceDIte]
      rw [partialDarts_of_not_lt _ _ (by omega), darts_suffixWalk_of_not_lt S (by omega)]; simp

private lemma exists_partialSeg_base {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    (I : CppLcInstance G) (hm : 0 < G.edgeFinset.card)
    {w : G.Walk I.depot I.depot} (hw : IsCoveringTour G I.depot w) :
    Nonempty (PartialSeg I hm w 1) := by
  classical
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hm
  obtain ⟨d₀, p₀, q₀, _, hp₀, hEq⟩ :=
    exists_split_first_unserved ∅ w ⟨e₀, hw e₀ (SimpleGraph.mem_edgeFinset.mp he₀), by simp⟩
  have hp₀_nil : p₀.Nil := by
    by_cases hn : p₀.Nil
    · exact hn
    · exact absurd (hp₀ _ (SimpleGraph.Walk.mk_start_snd_mem_edges hn)) (by simp)
  refine ⟨⟨Nat.one_pos, hm, fun _ ↦ d₀, fun a b _ ↦ Subsingleton.elim a b, hp₀_nil.eq.symm,
    fun _ hj ↦ absurd hj (by omega), fun _ hj ↦ absurd hj (by omega), q₀, ?_⟩⟩
  rw [partialDarts_of_lt _ _ Nat.one_pos]
  simp only [show ¬(0 + 1 < 1) by omega, ↓reduceDIte]
  rw [partialDarts_of_not_lt _ _ (by omega), hEq, SimpleGraph.Walk.darts_append,
    SimpleGraph.Walk.darts_eq_nil.mpr hp₀_nil, List.nil_append, SimpleGraph.Walk.darts_cons]; rfl

private lemma exists_partialSeg_step {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    (I : CppLcInstance G) (hm : 0 < G.edgeFinset.card)
    {w : G.Walk I.depot I.depot} (hw : IsCoveringTour G I.depot w)
    {r : ℕ} (hr_lt : r < G.edgeFinset.card) (P : PartialSeg I hm w r) :
    Nonempty (PartialSeg I hm w (r + 1)) := by
  classical
  let served : Finset (Sym2 V) := Finset.univ.image (fun j ↦ (P.serviceDart j).edge)
  have hcard : served.card = r := by
    rw [Finset.card_image_of_injective _ P.edge_injective, Finset.card_fin]
  have hnot_sub : ¬G.edgeFinset ⊆ served := fun hsub ↦ by
    have := Finset.card_le_card hsub; omega
  obtain ⟨e₁, he₁_G, he₁_not⟩ := Finset.not_subset.mp hnot_sub
  have he₁_tail : e₁ ∈ P.tail.edges := by
    have he₁_w := hw e₁ (SimpleGraph.mem_edgeFinset.mp he₁_G)
    rw [SimpleGraph.Walk.edges_eq_map_darts, ← P.darts_eq, List.map_append, List.mem_append]
      at he₁_w
    rcases he₁_w with hpref | htail
    · rcases List.mem_map.mp hpref with ⟨d, hd, rfl⟩
      obtain ⟨l, hl⟩ := mem_edges_partialDarts P.serviceDart P.deadheadWalk P.deadhead_mem
        r 0 (Nat.sub_zero _) d hd
      exact absurd (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, hl.symm⟩) he₁_not
    · exact htail
  obtain ⟨d_new, p_new, q_new, hd_not, hp_new, hEq⟩ :=
    exists_split_first_unserved served P.tail ⟨e₁, he₁_tail, he₁_not⟩
  let ds' : Fin (r + 1) → G.Dart := fun j ↦
    if h : j.val < r then P.serviceDart ⟨j.val, h⟩ else d_new
  let dhs' : ∀ (j : Fin (r + 1)) (hj : j.val + 1 < r + 1),
      G.Walk (ds' j).snd (ds' ⟨j.val + 1, hj⟩).fst := fun j hj ↦
    if h : j.val + 1 < r then
      (P.deadheadWalk ⟨j.val, Nat.lt_of_succ_lt h⟩ h).copy
        (by simp [ds', Nat.lt_of_succ_lt h]) (by simp [ds', h])
    else
      p_new.copy
        (by have hjlt : j.val < r := by omega
            simp only [ds', hjlt, ↓reduceDIte]
            exact congrArg (fun x ↦ (P.serviceDart x).snd) (Fin.ext (by dsimp; omega)))
        (by simp [ds', show j.val + 1 = r by omega])
  have hinj' : Function.Injective (fun j ↦ (ds' j).edge) := by
    intro a b hab; by_cases ha : a.val < r <;> by_cases hb : b.val < r
    · simp only [ds', ha, hb, ↓reduceDIte] at hab
      exact Fin.ext (by simpa using congrArg Fin.val (P.edge_injective hab))
    · simp only [ds', ha, hb, ↓reduceDIte] at hab
      exact absurd (Finset.mem_image.mpr ⟨⟨a.val, ha⟩, Finset.mem_univ _, hab⟩) hd_not
    · simp only [ds', ha, hb, ↓reduceDIte] at hab
      exact absurd (Finset.mem_image.mpr ⟨⟨b.val, hb⟩, Finset.mem_univ _, hab.symm⟩) hd_not
    · exact Fin.ext (by omega)
  have hfst0' : (ds' ⟨0, Nat.succ_pos r⟩).fst = I.depot := by
    simp only [ds', P.hr_pos, ↓reduceDIte]; exact P.fst_zero
  have hdh_mem' : ∀ (j : Fin (r + 1)) (hj : j.val + 1 < r + 1) {e : Sym2 V},
      e ∈ (dhs' j hj).edges → ∃ l ≤ j, e = (ds' l).edge := by
    intro j hj e he; by_cases h : j.val + 1 < r
    · simp only [dhs', h, ↓reduceDIte, SimpleGraph.Walk.edges_copy] at he
      obtain ⟨l, hl_le, hl_eq⟩ := P.deadhead_mem ⟨j.val, Nat.lt_of_succ_lt h⟩ h he
      exact ⟨⟨l.val, Nat.lt_succ_of_lt l.isLt⟩, hl_le, by simp [ds', l.isLt, hl_eq]⟩
    · simp only [dhs', h, ↓reduceDIte, SimpleGraph.Walk.edges_copy] at he
      rcases Finset.mem_image.mp (hp_new e he) with ⟨l, _, hl_eq⟩
      refine ⟨⟨l.val, Nat.lt_succ_of_lt l.isLt⟩, ?_, by simp [ds', l.isLt, hl_eq]⟩
      change l.val ≤ j.val; omega
  let tail' : G.Walk (ds' ⟨(r + 1) - 1, Nat.sub_lt (Nat.succ_pos r) Nat.one_pos⟩).snd
      I.depot := q_new.copy (by simp [ds']) rfl
  have hstep := partialDarts_succ_step P.hr_pos P.serviceDart P.deadheadWalk d_new p_new
    (r + 1) 0 (Nat.sub_zero _)
  simp only [P.hr_pos, ↓reduceIte] at hstep
  have hdarts' : partialDarts ds' dhs' 0 ++ tail'.darts = w.darts := by
    have htail_darts : tail'.darts = q_new.darts := by simp [tail']
    have hEq_darts : P.tail.darts = p_new.darts ++ (d_new :: q_new.darts) := by
      rw [hEq, SimpleGraph.Walk.darts_append, SimpleGraph.Walk.darts_cons]
    rw [hstep, htail_darts, ← P.darts_eq, hEq_darts]; simp [List.append_assoc]
  exact ⟨⟨Nat.succ_pos r, hr_lt, ds', hinj', hfst0', dhs', hdh_mem', tail', hdarts'⟩⟩

private lemma exists_partialSeg_of_le {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    (I : CppLcInstance G) (hm : 0 < G.edgeFinset.card)
    {w : G.Walk I.depot I.depot} (hw : IsCoveringTour G I.depot w) :
    ∀ r : ℕ, 1 ≤ r → r ≤ G.edgeFinset.card → Nonempty (PartialSeg I hm w r) := by
  intro r hr1 hr_le; induction r with
  | zero => omega
  | succ r ih =>
    rcases eq_or_lt_of_le hr1 with h1 | hgt
    · have hr0 : r = 0 := by omega
      subst hr0; exact exists_partialSeg_base I hm hw
    · obtain ⟨P⟩ := ih (by omega) (by omega); exact exists_partialSeg_step I hm hw hr_le P

/-- Every covering closed walk `w` at `I.depot` decomposes into a `SegmentedTour` whose
deadheading walks are all simple paths (`Walk.IsPath`) and whose `segmentedTourCost` is at most
`I.walkCost w`. -/
theorem exists_simple_segmentedTour_of_isCoveringTour {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (I : CppLcInstance G) (hm : 0 < G.edgeFinset.card)
    {w : G.Walk I.depot I.depot} (hw : IsCoveringTour G I.depot w) :
    ∃ S : SegmentedTour I hm,
      (∀ k : Fin G.edgeFinset.card, (S.deadheadWalk k).IsPath) ∧
        S.segmentedTourCost ≤ I.walkCost w := by
  obtain ⟨P⟩ := exists_partialSeg_of_le I hm hw G.edgeFinset.card hm le_rfl
  let S₀ : SegmentedTour I hm :=
    { serviceDart := P.serviceDart
      edge_injective := P.edge_injective
      fst_zero := P.fst_zero
      deadheadWalk := fun k ↦
        if hk : k.val + 1 < G.edgeFinset.card then (P.deadheadWalk k hk).copy rfl (by simp [hk])
        else P.tail.copy
          (congrArg (fun x ↦ (P.serviceDart x).snd) (Fin.ext (by dsimp; omega))) (by simp [hk])
      deadhead_mem_prefix := by
        intro k e he; by_cases hk : k.val + 1 < G.edgeFinset.card
        · simp only [hk, ↓reduceDIte, SimpleGraph.Walk.edges_copy] at he
          exact P.deadhead_mem k hk he
        · simp only [hk, ↓reduceDIte, SimpleGraph.Walk.edges_copy] at he
          have heG : e ∈ G.edgeFinset :=
            SimpleGraph.mem_edgeFinset.mpr (P.tail.edges_subset_edgeSet he)
          have himg :
              Finset.univ.image (fun l : Fin G.edgeFinset.card ↦ (P.serviceDart l).edge) =
                G.edgeFinset := by
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · rintro _ hl; rcases Finset.mem_image.mp hl with ⟨l, _, rfl⟩
              exact SimpleGraph.mem_edgeFinset.mpr (P.serviceDart l).edge_mem
            · rw [Finset.card_image_of_injective _ P.edge_injective, Finset.card_fin]
          rw [← himg] at heG; rcases Finset.mem_image.mp heG with ⟨l, _, hl⟩
          refine ⟨l, ?_, hl.symm⟩; change l.val ≤ k.val; omega }
  have hdarts_eq : S₀.toCoveringTour.darts = w.darts := by
    rw [darts_toCoveringTour]
    let dhs : ∀ (j : Fin G.edgeFinset.card) (hj : j.val + 1 < G.edgeFinset.card),
        G.Walk (S₀.serviceDart j).snd (S₀.serviceDart ⟨j.val + 1, hj⟩).fst := fun j hj ↦
      (S₀.deadheadWalk j).copy rfl (by simp [hj])
    have hpref := partialDarts_eq_prefix_of_segmentedTour S₀ G.edgeFinset.card 0 (Nat.sub_zero _) hm
    have hcongr :
        partialDarts S₀.serviceDart dhs 0 = partialDarts P.serviceDart P.deadheadWalk 0 :=
      partialDarts_congr P.serviceDart dhs P.deadheadWalk
        (fun j hj ↦ by
          dsimp only [dhs, S₀]; simp only [hj, ↓reduceDIte]
          rw [SimpleGraph.Walk.darts_copy, SimpleGraph.Walk.darts_copy])
        G.edgeFinset.card 0 (Nat.sub_zero _)
    have htail :
        (S₀.deadheadWalk ⟨G.edgeFinset.card - 1, Nat.sub_lt hm Nat.one_pos⟩).darts =
          P.tail.darts := by
      have hnot : ¬(G.edgeFinset.card - 1) + 1 < G.edgeFinset.card := by omega
      dsimp [S₀]; simp [hnot]
    rw [← hpref, hcongr, htail, P.darts_eq]
  have hcost_eq : S₀.segmentedTourCost = I.walkCost w := by
    rw [← S₀.walkCost_toCoveringTour_eq_segmentedTourCost, I.walkCost_def, I.walkCost_def,
      I.walkTraversal_def, I.walkTraversal_def, hdarts_eq]
  let S : SegmentedTour I hm :=
    { serviceDart := S₀.serviceDart, edge_injective := S₀.edge_injective, fst_zero := S₀.fst_zero
      deadheadWalk := fun k ↦ (S₀.deadheadWalk k).bypass
      deadhead_mem_prefix := fun k _ he ↦
        S₀.deadhead_mem_prefix k (SimpleGraph.Walk.edges_bypass_subset_edges _ he) }
  refine ⟨S, fun k ↦ (S₀.deadheadWalk k).bypass_isPath, ?_⟩
  rw [← hcost_eq, S.segmentedTourCost_def, S₀.segmentedTourCost_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hlb : S.loadBefore k = S₀.loadBefore k := rfl
  have hla : S.loadAfter k = S₀.loadAfter k := rfl
  rw [hlb, hla]
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (SimpleGraph.Walk.weight_bypass_le (fun _ _ _ ↦ I.adjLen_nonneg _ _) _)
    (add_nonneg I.curbWeight_nonneg (S₀.loadAfter_nonneg k))) _

end SegmentedDecomp

section OptimalTour

variable {V : Type*} {G : SimpleGraph V}

/-- Optimal CPP-LC tour cost on `G`, defined as the infimum of `I.walkCost w` over all covering
closed walks starting and ending at `I.depot`. -/
@[expose]
noncomputable def CppLcInstance.tourOptVal [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (I : CppLcInstance G) : ℝ :=
  sInf {r : ℝ | ∃ w : G.Walk I.depot I.depot, IsCoveringTour G I.depot w ∧ I.walkCost w = r}

lemma CppLcInstance.tourOptVal_def [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (I : CppLcInstance G) :
    I.tourOptVal =
      sInf {r : ℝ | ∃ w : G.Walk I.depot I.depot, IsCoveringTour G I.depot w ∧ I.walkCost w = r} :=
  rfl

/-- The optimal CPP-LC tour cost is nonnegative. -/
theorem CppLcInstance.tourOptVal_nonneg [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (I : CppLcInstance G) : 0 ≤ I.tourOptVal := by
  rw [I.tourOptVal_def]
  exact Real.sInf_nonneg fun _ ⟨w, _, hw⟩ ↦ hw ▸ I.walkCost_nonneg w

/-- The optimal CPP-LC tour cost is at most the cost of any covering closed walk. -/
theorem CppLcInstance.tourOptVal_le_walkCost [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (I : CppLcInstance G) {w : G.Walk I.depot I.depot} (hw : IsCoveringTour G I.depot w) :
    I.tourOptVal ≤ I.walkCost w := by
  rw [I.tourOptVal_def]
  exact csInf_le ⟨0, fun _ ⟨w', _, hw'⟩ ↦ hw' ▸ I.walkCost_nonneg w'⟩ ⟨w, hw, rfl⟩

/-- On any finite connected graph, the infimum `I.tourOptVal` is attained by an optimal covering
closed walk starting and ending at `I.depot`. -/
theorem CppLcInstance.exists_optimal_coveringTour [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (I : CppLcInstance G) (hG : G.Connected) :
    ∃ w : G.Walk I.depot I.depot, IsCoveringTour G I.depot w ∧ I.walkCost w = I.tourOptVal := by
  by_cases hm : 0 < G.edgeFinset.card
  · let SimpleSeg := {S : SegmentedTour I hm // ∀ k, (S.deadheadWalk k).IsPath}
    let Target := Σ d : Fin G.edgeFinset.card → G.Dart, ∀ k : Fin G.edgeFinset.card,
      G.Path (d k).snd
        (if h : k.val + 1 < G.edgeFinset.card then (d ⟨k.val + 1, h⟩).fst else I.depot)
    let toTarget : SimpleSeg → Target := fun S ↦
      ⟨S.1.serviceDart, fun k ↦ ⟨S.1.deadheadWalk k, S.2 k⟩⟩
    have hinj : Function.Injective toTarget := by
      rintro ⟨⟨d₁, _, _, dh₁, _⟩, hp₁⟩ ⟨⟨d₂, _, _, dh₂, _⟩, hp₂⟩ h
      have hd : d₁ = d₂ := congrArg Sigma.fst h; subst hd
      have hdh : (fun k ↦ (⟨dh₁ k, hp₁ k⟩ : G.Path _ _)) = (fun k ↦ ⟨dh₂ k, hp₂ k⟩) := by
        simpa [toTarget] using (Sigma.ext_iff.mp h).2
      have hdh' : dh₁ = dh₂ := funext fun k ↦ congrArg Subtype.val (congrFun hdh k)
      subst hdh'; rfl
    have hfin_simple : Finite SimpleSeg := Finite.of_injective toTarget hinj
    let _ : Fintype SimpleSeg := Fintype.ofFinite SimpleSeg
    obtain ⟨w₀, hw₀⟩ := exists_isCoveringTour hG I.depot
    obtain ⟨S₀, hS₀_path, _⟩ := exists_simple_segmentedTour_of_isCoveringTour I hm hw₀
    obtain ⟨S_opt, -, hS_min⟩ := Finset.exists_min_image (Finset.univ : Finset SimpleSeg)
      (fun S ↦ S.1.segmentedTourCost) ⟨⟨S₀, hS₀_path⟩, Finset.mem_univ _⟩
    refine ⟨S_opt.1.toCoveringTour, S_opt.1.isCoveringTour_toCoveringTour, le_antisymm ?_
      (I.tourOptVal_le_walkCost S_opt.1.isCoveringTour_toCoveringTour)⟩
    rw [S_opt.1.walkCost_toCoveringTour_eq_segmentedTourCost, I.tourOptVal_def]
    refine le_csInf ⟨I.walkCost S_opt.1.toCoveringTour, S_opt.1.toCoveringTour,
      S_opt.1.isCoveringTour_toCoveringTour, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨S, hS_path, hS_le⟩ := exists_simple_segmentedTour_of_isCoveringTour I hm hw
    exact (hS_min ⟨S, hS_path⟩ (Finset.mem_univ _)).trans hS_le
  · have hempty : G.edgeFinset = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hm)
    have hcov_nil : IsCoveringTour G I.depot (SimpleGraph.Walk.nil : G.Walk I.depot I.depot) := by
      intro e he; have he' : e ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr he
      rw [hempty] at he'; simp at he'
    have hcost_nil : I.walkCost (SimpleGraph.Walk.nil : G.Walk I.depot I.depot) = 0 := by
      rw [I.walkCost_def, I.walkTraversal_def, SimpleGraph.Walk.darts_nil, walkTraversalAux_nil]
    refine ⟨SimpleGraph.Walk.nil, hcov_nil, le_antisymm ?_ (I.tourOptVal_le_walkCost hcov_nil)⟩
    rw [hcost_nil]; exact I.tourOptVal_nonneg

end OptimalTour

attribute [nolint defsWithUnderscore]
  SegmentedTour.segStart SegmentedTour.suffixWalk SegmentedTour.toCoveringTour
  CppLcInstance.tourOptVal

end Papers.arxiv_2607_22542
