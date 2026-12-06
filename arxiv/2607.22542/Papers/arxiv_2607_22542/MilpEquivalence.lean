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

public import Papers.arxiv_2607_22542.MilpFormulation

/-!
# Chinese Postman Problem with Load-Dependent Costs: MILP Equivalence and Window Intensification

Converse MILP-to-tour reconstruction (`exists_segmentedTour_of_milpVars`), exact equivalence between
`milpOptVal` and `tourOptVal`, reduced-window MILP intensification (Eqs. (17)–(19),
`main.tex:503-507`), and counterexamples for three Section 2.2 formula discrepancies in
Thieu Khang Nguyen, Thu Huong Dang, and Truong-Son Hy, *"A Hybrid Matheuristic Framework for the
Chinese Postman Problem with Load-Dependent Costs"* (`arXiv:2607.22542v1`,
`main.tex`).

## Main declarations

- **MILP-to-tour reconstruction and exact optimum equivalence**:
  - `Papers.arxiv_2607_22542.exists_segmentedTour_of_milpVars`
  - `Papers.arxiv_2607_22542.tourOptVal_le_milpObjective`
  - `Papers.arxiv_2607_22542.milpOptVal`
  - `Papers.arxiv_2607_22542.milpOptVal_eq_tourOptVal`
- **Reduced MILP window intensification (Section 3.5)**:
  - `Papers.arxiv_2607_22542.IsReducedMilpFeasible`
  - `Papers.arxiv_2607_22542.IsReducedMilpFeasible.toIsMilpFeasible`
  - `Papers.arxiv_2607_22542.isReducedMilpFeasible_self`
  - `Papers.arxiv_2607_22542.isReducedMilpFeasible_full_window_iff`
  - `Papers.arxiv_2607_22542.reducedMilpOptVal`
  - `Papers.arxiv_2607_22542.reducedMilpOptVal_le_self`
  - `Papers.arxiv_2607_22542.tourOptVal_le_reducedMilpOptVal`
- **Section 2.2 MILP discrepancy counterexamples**:
  - `Papers.arxiv_2607_22542.literalConstraint7_false`
  - `Papers.arxiv_2607_22542.literalConstraint9_allows_premature_deadhead`
  - `Papers.arxiv_2607_22542.literalLoadBounds_infeasible`

## Source correspondence

Anchored to `main.tex`:
- Section 2.2 (`main.tex:188-232`, Eqs. (1)–(16)): `exists_segmentedTour_of_milpVars`,
  `milpOptVal_eq_tourOptVal`, and the three counterexamples.
- Section 3.5 (`main.tex:497-511`, Eqs. (17)–(19)):
  `IsReducedMilpFeasible`, `isReducedMilpFeasible_self`, `isReducedMilpFeasible_full_window_iff`,
  `reducedMilpOptVal_le_self`.

## Formalization Notes

In Section 2.2 (`main.tex:206-232`), three compiled MILP expressions
differ from the intended model:
1. Eq. (8) (`main.tex:219`) writes `y^m(\delta^-(i)) + x^m(\delta^-(i)) = x^1(\delta^+(i))`
   for `i ∈ V \ {depot}` (using `x^1` instead of `x^m`), falsified by `literalConstraint7_false`.
2. Eq. (10) (`main.tex:221`) sums `y_{ij}^l + y_{ji}^l` over `l = 1, ..., m - 1` instead of
   `l = 1, ..., k - 1`, allowing premature deadheading
   (`literalConstraint9_allows_premature_deadhead`).
3. `main.tex:231` defines `L_k, U_k` over `|S| = k` (matching 0-indexed `k.val + 1`) instead of
   `|S| = k - 1` (0-indexed `k.val`), making `f_1 = Q` infeasible (`literalLoadBounds_infeasible`).
-/

public section

namespace Papers.arxiv_2607_22542

section MilpReconstruction

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
variable {I : CppLcInstance G} {hm : 0 < G.edgeFinset.card}

private lemma sum_edgeSymSum_eq_sum_dart (z : G.Dart → ℝ) :
    ∑ e ∈ G.edgeFinset, edgeSymSum z e = ∑ d : G.Dart, z d := by
  simp_rw [edgeSymSum_def]
  rw [Finset.sum_fiberwise_of_maps_to]
  intro d _; exact SimpleGraph.mem_edgeFinset.mpr d.edge_mem

private lemma edgeSymSum_y_binary {M : MilpVars G G.edgeFinset.card}
    (hM : IsMilpFeasible I hm M) (k : Fin G.edgeFinset.card) (e : Sym2 V) :
    edgeSymSum (M.y k) e = 0 ∨ edgeSymSum (M.y k) e = 1 := by
  by_cases heG : e ∈ G.edgeSet
  · induction e using Sym2.ind with | _ u v =>
      let d₀ : G.Dart := ⟨(u, v), heG⟩
      have hbin := hM.2.2.2.2.2.2.2.2.2.2 k d₀
      have hsym := hM.2.2.2.2.2.2.2.2.2.2 k d₀.symm
      have hsum_le : edgeSymSum (M.y k) s(u, v) ≤ 1 := by
        have h1 : ∑ e' ∈ G.edgeFinset, edgeSymSum (M.y k) e' = 1 := hM.2.1 k
        have hnonneg : ∀ e' ∈ G.edgeFinset, 0 ≤ edgeSymSum (M.y k) e' := fun e' _ ↦ by
          rw [edgeSymSum_def]
          refine Finset.sum_nonneg fun d _ ↦ ?_
          rcases (hM.2.2.2.2.2.2.2.2.2.2 k d).2 with h0 | h1' <;> linarith
        rw [← h1]
        exact Finset.single_le_sum hnonneg (SimpleGraph.mem_edgeFinset.mpr heG)
      have hdart : edgeSymSum (M.y k) s(u, v) = M.y k d₀ + M.y k d₀.symm :=
        edgeSymSum_dart_edge (M.y k) d₀
      rcases hbin.2 with h0 | h1 <;> rcases hsym.2 with hs0 | hs1
      · left; linarith
      · right; linarith
      · right; linarith
      · exfalso; linarith
  · left; exact edgeSymSum_eq_zero_of_notMem (M.y k) heG

private lemma edgeSymSum_x_le_two {M : MilpVars G G.edgeFinset.card}
    (hM : IsMilpFeasible I hm M) (k : Fin G.edgeFinset.card) (e : Sym2 V) :
    0 ≤ edgeSymSum (M.x k) e ∧ edgeSymSum (M.x k) e ≤ 2 := by
  rw [edgeSymSum_def]
  refine ⟨Finset.sum_nonneg fun d _ ↦ ?_, ?_⟩
  · rcases (hM.2.2.2.2.2.2.2.2.2.2 k d).1 with h0 | h1 <;> linarith
  · by_cases heG : e ∈ G.edgeSet
    · induction e using Sym2.ind with | _ u v =>
        let d₀ : G.Dart := ⟨(u, v), heG⟩
        have hdart : ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = s(u, v)), M.x k d =
            M.x k d₀ + M.x k d₀.symm := edgeSymSum_dart_edge (M.x k) d₀
        rcases (hM.2.2.2.2.2.2.2.2.2.2 k d₀).1 with h0 | h1 <;>
          rcases (hM.2.2.2.2.2.2.2.2.2.2 k d₀.symm).1 with hs0 | hs1 <;> linarith
    · rw [← edgeSymSum_def, edgeSymSum_eq_zero_of_notMem (M.x k) heG]; norm_num

private lemma milp_l_eq_mul {M : MilpVars G G.edgeFinset.card}
    (hM : IsMilpFeasible I hm M) (k : Fin G.edgeFinset.card) {e : Sym2 V}
    (he : e ∈ G.edgeFinset) :
    M.l k e = M.f k.castSucc * edgeSymSum (M.y k) e := by
  obtain ⟨h1, h2, h3, h4⟩ := hM.2.2.2.2.2.2.2.1 k e he
  rcases edgeSymSum_y_binary hM k e with h0 | h1'
  · rw [h0] at h1 h4 ⊢; linarith
  · rw [h1'] at h2 h3 ⊢; linarith

private lemma exists_unique_serviceDart_of_milp {M : MilpVars G G.edgeFinset.card}
    (hM : IsMilpFeasible I hm M) (k : Fin G.edgeFinset.card) :
    ∃! d : G.Dart, M.y k d = 1 := by
  have hsum_dart : ∑ d : G.Dart, M.y k d = 1 := by
    rw [← sum_edgeSymSum_eq_sum_dart]; exact hM.2.1 k
  have hnonneg : ∀ d : G.Dart, 0 ≤ M.y k d := fun d ↦ by
    rcases (hM.2.2.2.2.2.2.2.2.2.2 k d).2 with h0 | h1 <;> linarith
  have hex : ∃ d : G.Dart, M.y k d = 1 := by
    by_contra hall; push Not at hall
    have hzero : ∀ d : G.Dart, M.y k d = 0 := fun d ↦
      (hM.2.2.2.2.2.2.2.2.2.2 k d).2.resolve_right (hall d)
    simp [hzero] at hsum_dart
  obtain ⟨d₀, hd₀⟩ := hex
  refine ⟨d₀, hd₀, fun d hd ↦ ?_⟩
  by_contra hne
  have hle : M.y k d₀ + M.y k d ≤ ∑ x : G.Dart, M.y k x := by
    rw [← Finset.sum_pair (f := fun x : G.Dart ↦ M.y k x) (Ne.symm hne)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦ hnonneg x
  linarith

private noncomputable def serviceDartOfMilp {M : MilpVars G G.edgeFinset.card}
    (hM : IsMilpFeasible I hm M) (k : Fin G.edgeFinset.card) : G.Dart :=
  (exists_unique_serviceDart_of_milp hM k).choose

private lemma serviceDartOfMilp_spec {M : MilpVars G G.edgeFinset.card}
    (hM : IsMilpFeasible I hm M) (k : Fin G.edgeFinset.card) :
    M.y k (serviceDartOfMilp hM k) = 1 :=
  (exists_unique_serviceDart_of_milp hM k).choose_spec.1

private lemma serviceDartOfMilp_eq_of_eq_one {M : MilpVars G G.edgeFinset.card}
    (hM : IsMilpFeasible I hm M) (k : Fin G.edgeFinset.card) {d : G.Dart} (hd : M.y k d = 1) :
    d = serviceDartOfMilp hM k :=
  (exists_unique_serviceDart_of_milp hM k).choose_spec.2 d hd

private lemma serviceDartOfMilp_y_eq {M : MilpVars G G.edgeFinset.card}
    (hM : IsMilpFeasible I hm M) (k : Fin G.edgeFinset.card) (d : G.Dart) :
    M.y k d = if d = serviceDartOfMilp hM k then 1 else 0 := by
  split_ifs with h
  · exact h ▸ serviceDartOfMilp_spec hM k
  · exact (hM.2.2.2.2.2.2.2.2.2.2 k d).2.resolve_right fun h1 ↦
      h (serviceDartOfMilp_eq_of_eq_one hM k h1)

private lemma edgeSymSum_milp_y {M : MilpVars G G.edgeFinset.card}
    (hM : IsMilpFeasible I hm M) (k : Fin G.edgeFinset.card) (e : Sym2 V) :
    edgeSymSum (M.y k) e = if e = (serviceDartOfMilp hM k).edge then 1 else 0 := by
  by_cases he : e = (serviceDartOfMilp hM k).edge
  · subst he
    rw [edgeSymSum_dart_edge, serviceDartOfMilp_y_eq hM, serviceDartOfMilp_y_eq hM]
    simp [(serviceDartOfMilp hM k).symm_ne]
  · rw [edgeSymSum_def, ite_eq_right_iff.mpr (fun h ↦ absurd h he), Finset.sum_eq_zero]
    intro d hd; rw [serviceDartOfMilp_y_eq hM, ite_eq_right]; intro hdeq
    exact he ((Finset.mem_filter.mp hd).2.symm.trans (congrArg SimpleGraph.Dart.edge hdeq))

private lemma serviceDartOfMilp_edge_injective {M : MilpVars G G.edgeFinset.card}
    (hM : IsMilpFeasible I hm M) :
    Function.Injective (fun k : Fin G.edgeFinset.card ↦ (serviceDartOfMilp hM k).edge) := by
  intro k₁ k₂ heq
  dsimp only at heq
  by_contra hne
  let e := (serviceDartOfMilp hM k₁).edge
  have h1 := hM.1 e (SimpleGraph.mem_edgeFinset.mpr (serviceDartOfMilp hM k₁).edge_mem)
  simp_rw [edgeSymSum_milp_y hM] at h1
  have hnonneg : ∀ k : Fin G.edgeFinset.card,
      0 ≤ (if e = (serviceDartOfMilp hM k).edge then (1 : ℝ) else 0) := fun k ↦ by
    split_ifs <;> norm_num
  have hle : (if e = (serviceDartOfMilp hM k₁).edge then (1 : ℝ) else 0) +
      (if e = (serviceDartOfMilp hM k₂).edge then 1 else 0) ≤
      ∑ k : Fin G.edgeFinset.card, if e = (serviceDartOfMilp hM k).edge then 1 else 0 := by
    rw [← Finset.sum_pair (f := fun k : Fin G.edgeFinset.card ↦
      if e = (serviceDartOfMilp hM k).edge then (1 : ℝ) else 0) hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ hnonneg k
  have hk1 : (if e = (serviceDartOfMilp hM k₁).edge then (1 : ℝ) else 0) = 1 :=
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hk2 : (if e = (serviceDartOfMilp hM k₂).edge then (1 : ℝ) else 0) = 1 :=
    ite_eq_left_iff.mpr fun h ↦ absurd heq h
  linarith

private lemma serviceDartOfMilp_fst_zero {M : MilpVars G G.edgeFinset.card}
    (hM : IsMilpFeasible I hm M) : (serviceDartOfMilp hM ⟨0, hm⟩).fst = I.depot := by
  have hout := hM.2.2.2.2.2.1.2.1
  have hy0 : M.y ⟨0, hm⟩ = fun d ↦ if d = serviceDartOfMilp hM ⟨0, hm⟩ then (1 : ℝ) else 0 :=
    funext (serviceDartOfMilp_y_eq hM ⟨0, hm⟩)
  rw [hy0, outFlow_eq_single] at hout
  by_contra hne; simp [hne] at hout

private lemma milp_f_eq_load {M : MilpVars G G.edgeFinset.card}
    (hM : IsMilpFeasible I hm M) (k : Fin G.edgeFinset.card) :
    M.f k.castSucc =
      I.totalDemand - ∑ l ∈ Finset.univ.filter (· < k), I.demand (serviceDartOfMilp hM l).edge ∧
    M.f k.succ =
      I.totalDemand - ∑ l ∈ Finset.univ.filter (· ≤ k), I.demand (serviceDartOfMilp hM l).edge := by
  have hstep : ∀ l : Fin G.edgeFinset.card,
      M.f l.succ = M.f l.castSucc - I.demand (serviceDartOfMilp hM l).edge := fun l ↦ by
    have h := hM.2.2.1 l
    simp_rw [edgeSymSum_milp_y hM] at h
    rw [Finset.sum_eq_single (serviceDartOfMilp hM l).edge] at h
    · simpa using h
    · intro e _ he; simp [he]
    · intro hnot
      exact absurd (SimpleGraph.mem_edgeFinset.mpr (serviceDartOfMilp hM l).edge_mem) hnot
  have hpref : ∀ n (hn : n < G.edgeFinset.card),
      M.f (⟨n, hn⟩ : Fin G.edgeFinset.card).castSucc =
        I.totalDemand -
          ∑ l ∈ Finset.univ.filter (· < (⟨n, hn⟩ : Fin G.edgeFinset.card)),
            I.demand (serviceDartOfMilp hM l).edge := by
    intro n
    induction n with
    | zero =>
      intro hn
      have h0 : (⟨0, hn⟩ : Fin G.edgeFinset.card).castSucc = 0 := rfl
      have hemp : Finset.univ.filter (· < (⟨0, hn⟩ : Fin G.edgeFinset.card)) = ∅ := by
        ext l; simp [Fin.lt_def]
      rw [h0, hemp, Finset.sum_empty, sub_zero]; exact hM.2.2.2.1.1
    | succ n ih =>
      intro hn
      let l₀ : Fin G.edgeFinset.card := ⟨n, Nat.lt_of_succ_lt hn⟩
      have heq : (⟨n + 1, hn⟩ : Fin G.edgeFinset.card).castSucc = l₀.succ := rfl
      rw [heq, hstep l₀, ih l₀.isLt]
      have hsplit : Finset.univ.filter (· < (⟨n + 1, hn⟩ : Fin G.edgeFinset.card)) =
          insert l₀ (Finset.univ.filter (· < l₀)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, Fin.lt_def, l₀]
        omega
      have hnot : l₀ ∉ Finset.univ.filter (· < l₀) := by simp
      rw [hsplit, Finset.sum_insert hnot]; ring
  refine ⟨hpref k.val k.isLt, ?_⟩
  rw [hstep k, hpref k.val k.isLt]
  have hsplit : Finset.univ.filter (· ≤ k) = insert k (Finset.univ.filter (· < k)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun hx ↦ (eq_or_lt_of_le hx).imp id id, fun hx ↦ hx.elim le_of_eq le_of_lt⟩
  have hnot : k ∉ Finset.univ.filter (· < k) := by simp
  rw [hsplit, Finset.sum_insert hnot]; ring

private lemma milp_f_succ_nonneg {M : MilpVars G G.edgeFinset.card}
    (hM : IsMilpFeasible I hm M) (k : Fin G.edgeFinset.card) :
    0 ≤ M.f k.succ := by
  rw [(milp_f_eq_load hM k).2, I.totalDemand_def]
  let pref : Finset (Sym2 V) :=
    (Finset.univ.filter (· ≤ k)).image (fun l ↦ (serviceDartOfMilp hM l).edge)
  have hsub : pref ⊆ G.edgeFinset := by
    intro e he; rcases Finset.mem_image.mp he with ⟨l, _, rfl⟩
    exact SimpleGraph.mem_edgeFinset.mpr (serviceDartOfMilp hM l).edge_mem
  have hsum : ∑ e ∈ pref, I.demand e =
      ∑ l ∈ Finset.univ.filter (· ≤ k), I.demand (serviceDartOfMilp hM l).edge :=
    Finset.sum_image fun a _ b _ hab ↦ serviceDartOfMilp_edge_injective hM hab
  linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ ↦
    I.demand_nonneg e (SimpleGraph.mem_edgeFinset.mp he)]

private lemma exists_walk_of_binary_flow :
    ∀ (n : ℕ) (z : G.Dart → ℝ) (src dst : V),
      (Finset.univ.filter (fun d : G.Dart ↦ z d = 1)).card ≤ n →
      (∀ d : G.Dart, z d = 0 ∨ z d = 1) →
      (∀ v : V, inFlow z v - outFlow z v =
        (if dst = v then 1 else 0) - (if src = v then 1 else 0)) →
      ∃ p : G.Walk src dst, p.darts.Nodup ∧ ∀ d ∈ p.darts, z d = 1
  | 0, z, src, dst, hcard, hbin, hbal => by
    have hemp : Finset.univ.filter (fun d : G.Dart ↦ z d = 1) = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hzero : ∀ d : G.Dart, z d = 0 := fun d ↦ by
      rcases hbin d with h0 | h1
      · exact h0
      · exfalso
        have : d ∈ Finset.univ.filter (fun d : G.Dart ↦ z d = 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ d, h1⟩
        rw [hemp] at this; exact Finset.notMem_empty d this
    have hsrc : src = dst := by
      by_contra hne
      have hb := hbal src
      simp [inFlow_def, outFlow_def, hzero, Ne.symm hne] at hb
    subst hsrc; exact ⟨SimpleGraph.Walk.nil, List.nodup_nil, fun _ h ↦ by simp at h⟩
  | n + 1, z, src, dst, hcard, hbin, hbal => by
    by_cases hex : ∃ d : G.Dart, z d = 1 ∧ d.fst = src
    · obtain ⟨d₀, hd₀_one, hd₀_fst⟩ := hex
      let z' : G.Dart → ℝ := fun d ↦ if d = d₀ then 0 else z d
      have hbin' : ∀ d : G.Dart, z' d = 0 ∨ z' d = 1 := fun d ↦ by
        dsimp [z']; split_ifs with h
        · exact Or.inl rfl
        · exact hbin d
      have hsub : Finset.univ.filter (fun d : G.Dart ↦ z' d = 1) ⊂
          Finset.univ.filter (fun d : G.Dart ↦ z d = 1) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun d hd ↦ ?_, fun heq ↦ ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, z'] at hd ⊢
          split_ifs at hd with h
          · norm_num at hd
          · exact hd
        · have hm : d₀ ∈ Finset.univ.filter (fun d : G.Dart ↦ z' d = 1) :=
            heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ d₀, hd₀_one⟩
          simp [z'] at hm
      have hcard' : (Finset.univ.filter (fun d : G.Dart ↦ z' d = 1)).card ≤ n :=
        Nat.lt_succ_iff.mp ((Finset.card_lt_card hsub).trans_le hcard)
      have hbal' : ∀ v : V, inFlow z' v - outFlow z' v =
          (if dst = v then 1 else 0) - (if d₀.snd = v then 1 else 0) := fun v ↦ by
        have hIn : inFlow z v = inFlow z' v + (if d₀.snd = v then 1 else 0) := by
          rw [inFlow_def]
          have hsplit : ∀ d : G.Dart, z d =
              z' d + (if d = d₀ then 1 else 0) := fun d ↦ by
            dsimp [z']; split_ifs with h
            · subst h; linarith
            · ring
          simp_rw [hsplit, Finset.sum_add_distrib]
          rw [← inFlow_def (fun d ↦ if d = d₀ then (1 : ℝ) else 0) v, inFlow_eq_single d₀ v]
          rfl
        have hOut : outFlow z v = outFlow z' v + (if d₀.fst = v then 1 else 0) := by
          rw [outFlow_def]
          have hsplit : ∀ d : G.Dart, z d =
              z' d + (if d = d₀ then 1 else 0) := fun d ↦ by
            dsimp [z']; split_ifs with h
            · subst h; linarith
            · ring
          simp_rw [hsplit, Finset.sum_add_distrib]
          rw [← outFlow_def (fun d ↦ if d = d₀ then (1 : ℝ) else 0) v, outFlow_eq_single d₀ v]
          rfl
        have hb := hbal v
        rw [hIn, hOut, hd₀_fst] at hb; linarith
      obtain ⟨q, hq_nd, hq⟩ := exists_walk_of_binary_flow n z' d₀.snd dst hcard' hbin' hbal'
      have hadj : G.Adj src d₀.snd := hd₀_fst ▸ d₀.adj
      have hd_mk : (⟨(src, d₀.snd), hadj⟩ : G.Dart) = d₀ :=
        SimpleGraph.Dart.ext _ _ (Prod.ext hd₀_fst.symm rfl)
      have hd_not_q : (⟨(src, d₀.snd), hadj⟩ : G.Dart) ∉ q.darts := by
        rw [hd_mk]; intro hmem
        have h1 := hq d₀ hmem
        dsimp [z'] at h1; simp at h1
      refine ⟨SimpleGraph.Walk.cons hadj q,
        SimpleGraph.Walk.darts_cons hadj q ▸ List.nodup_cons.mpr ⟨hd_not_q, hq_nd⟩,
        fun d hd ↦ ?_⟩
      rw [SimpleGraph.Walk.darts_cons, List.mem_cons] at hd
      rcases hd with rfl | hmem
      · rw [hd_mk]; exact hd₀_one
      · have h1 := hq d hmem
        dsimp [z'] at h1; split_ifs at h1 with h
        · norm_num at h1
        · exact h1
    · push Not at hex
      have hout_src : outFlow z src = 0 := by
        rw [outFlow_def, Finset.sum_eq_zero]
        intro d hd
        have hfst : d.fst = src := (Finset.mem_filter.mp hd).2
        exact (hbin d).resolve_right fun h1 ↦ hex d h1 hfst
      have hin_nonneg : 0 ≤ inFlow z src := by
        rw [inFlow_def]; refine Finset.sum_nonneg fun d _ ↦ ?_
        rcases hbin d with h0 | h1 <;> linarith
      have hsrc : src = dst := by
        by_contra hne
        have hb := hbal src
        simp [hout_src, Ne.symm hne] at hb; linarith
      subst hsrc; exact ⟨SimpleGraph.Walk.nil, List.nodup_nil, fun _ h ↦ by simp at h⟩

private lemma sum_inFlow_sub_outFlow_univ (z : G.Dart → ℝ) :
    ∑ v : V, (inFlow z v - outFlow z v) = 0 := by
  simpa using inFlow_sub_outFlow_sum z Finset.univ

private lemma sum_inFlow_eq_sum_dart (z : G.Dart → ℝ) :
    ∑ v : V, inFlow z v = ∑ d : G.Dart, z d := by
  simp_rw [inFlow_def]; rw [Finset.sum_fiberwise]

private lemma sum_outFlow_eq_sum_dart (z : G.Dart → ℝ) :
    ∑ v : V, outFlow z v = ∑ d : G.Dart, z d := by
  simp_rw [outFlow_def]; rw [Finset.sum_fiberwise]

private lemma milp_x_flow_balance {M : MilpVars G G.edgeFinset.card}
    (hM : IsMilpFeasible I hm M) (k : Fin G.edgeFinset.card) (v : V) :
    inFlow (M.x k) v - outFlow (M.x k) v =
      (if (if h : k.val + 1 < G.edgeFinset.card then
          (serviceDartOfMilp hM ⟨k.val + 1, h⟩).fst else I.depot) = v then 1 else 0) -
        (if (serviceDartOfMilp hM k).snd = v then 1 else 0) := by
  have ⟨_, hsum_y, _, _, hnondepot, ⟨_, _, hdepot_mid⟩, _, _, _, _, _⟩ := hM
  have hin_y : ∀ l, inFlow (M.y l) v = if (serviceDartOfMilp hM l).snd = v then 1 else 0 :=
    fun l ↦ by
      have hyl : M.y l = fun d ↦ if d = serviceDartOfMilp hM l then (1 : ℝ) else 0 :=
        funext (serviceDartOfMilp_y_eq hM l)
      rw [hyl]; exact inFlow_eq_single _ v
  have hout_y : ∀ l, outFlow (M.y l) v = if (serviceDartOfMilp hM l).fst = v then 1 else 0 :=
    fun l ↦ by
      have hyl : M.y l = fun d ↦ if d = serviceDartOfMilp hM l then (1 : ℝ) else 0 :=
        funext (serviceDartOfMilp_y_eq hM l)
      rw [hyl]; exact outFlow_eq_single _ v
  have hsum_in_y : ∀ l, ∑ w : V, inFlow (M.y l) w = 1 := fun l ↦ by
    rw [sum_inFlow_eq_sum_dart, ← sum_edgeSymSum_eq_sum_dart]; exact hsum_y l
  have hsum_out_y : ∀ l, ∑ w : V, outFlow (M.y l) w = 1 := fun l ↦ by
    rw [sum_outFlow_eq_sum_dart, ← sum_edgeSymSum_eq_sum_dart]; exact hsum_y l
  have hdepot_zero : ∀ h1 : 1 < G.edgeFinset.card,
      inFlow (M.y ⟨0, hm⟩) I.depot + inFlow (M.x ⟨0, hm⟩) I.depot =
        outFlow (M.y ⟨1, h1⟩) I.depot + outFlow (M.x ⟨0, hm⟩) I.depot := fun h1 ↦ by
    let f : V → ℝ := fun w ↦
      inFlow (M.y ⟨0, hm⟩) w + inFlow (M.x ⟨0, hm⟩) w -
        (outFlow (M.y ⟨1, h1⟩) w + outFlow (M.x ⟨0, hm⟩) w)
    have hsum_f : ∑ w : V, f w = 0 := by
      have hrewrite : ∑ w : V, f w =
          (∑ w : V, inFlow (M.y ⟨0, hm⟩) w) - (∑ w : V, outFlow (M.y ⟨1, h1⟩) w) +
            ∑ w : V, (inFlow (M.x ⟨0, hm⟩) w - outFlow (M.x ⟨0, hm⟩) w) := by
        simp only [f, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun w _ ↦ by ring
      rw [hrewrite, hsum_in_y ⟨0, hm⟩, hsum_out_y ⟨1, h1⟩, sum_inFlow_sub_outFlow_univ]
      norm_num
    have hsingle : ∑ w : V, f w = f I.depot := by
      rw [Finset.sum_eq_single I.depot]
      · intro w _ hw
        have hb := hnondepot w hw ⟨0, hm⟩
        simp only [h1, ↓reduceDIte] at hb
        dsimp [f]; linarith
      · intro hnot; exact absurd (Finset.mem_univ I.depot) hnot
    dsimp [f] at hsingle; linarith
  have hdepot_end : ∀ k' : Fin G.edgeFinset.card, k'.val + 1 = G.edgeFinset.card →
      inFlow (M.y k') I.depot + inFlow (M.x k') I.depot = 1 + outFlow (M.x k') I.depot :=
    fun k' hkm ↦ by
      let g : V → ℝ := fun w ↦ inFlow (M.y k') w + inFlow (M.x k') w - outFlow (M.x k') w
      have hsum_g : ∑ w : V, g w = 1 := by
        have hrewrite : ∑ w : V, g w =
            (∑ w : V, inFlow (M.y k') w) +
              ∑ w : V, (inFlow (M.x k') w - outFlow (M.x k') w) := by
          simp only [g, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ ↦ by ring
        rw [hrewrite, hsum_in_y k', sum_inFlow_sub_outFlow_univ, add_zero]
      have hsingle : ∑ w : V, g w = g I.depot := by
        rw [Finset.sum_eq_single I.depot]
        · intro w _ hw
          have hb := hnondepot w hw k'
          have hnot : ¬k'.val + 1 < G.edgeFinset.card := by omega
          simp only [hnot, ↓reduceDIte] at hb
          dsimp [g]; linarith
        · intro hnot; exact absurd (Finset.mem_univ I.depot) hnot
      dsimp [g] at hsingle; linarith
  by_cases hv : v = I.depot
  · subst hv
    by_cases hk1 : k.val + 1 < G.edgeFinset.card
    · by_cases hk0 : k.val = 0
      · have hk_eq : k = ⟨0, hm⟩ := Fin.ext hk0
        subst hk_eq
        have hb := hdepot_zero hk1
        rw [hin_y ⟨0, hm⟩, hout_y ⟨1, hk1⟩] at hb
        simp only [hk1, ↓reduceDIte]; linarith
      · have hb := hdepot_mid k (Nat.pos_of_ne_zero hk0) hk1
        rw [hin_y k, hout_y ⟨k.val + 1, hk1⟩] at hb
        simp only [hk1, ↓reduceDIte]; linarith
    · have hkm : k.val + 1 = G.edgeFinset.card := by omega
      have hb := hdepot_end k hkm
      rw [hin_y k] at hb; simp only [hk1, ↓reduceDIte, ↓reduceIte]; linarith
  · have hb := hnondepot v hv k
    split_ifs at hb with hk1
    · rw [hin_y k, hout_y ⟨k.val + 1, hk1⟩] at hb
      simp only [hk1, ↓reduceDIte]; linarith
    · rw [hin_y k] at hb
      simp only [hk1, ↓reduceDIte, ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hv))]
      linarith

private lemma walk_weight_le_sum_active_darts (I : CppLcInstance G) {u v : V} (p : G.Walk u v)
    (hnd : p.darts.Nodup) (z : G.Dart → ℝ) (hz_nonneg : ∀ d : G.Dart, 0 ≤ z d)
    (hp : ∀ d ∈ p.darts, z d = 1) (c : ℝ) (hc : 0 ≤ c) :
    p.weight I.adjLen * c ≤ ∑ e ∈ G.edgeFinset, I.len e * c * edgeSymSum z e := by
  have hwalk : p.weight I.adjLen * c ≤ ∑ d ∈ p.darts.toFinset, I.len d.edge * c * z d := by
    induction p with
    | nil =>
      simp only [SimpleGraph.Walk.weight_nil, zero_mul, SimpleGraph.Walk.darts_nil,
        List.toFinset_nil, Finset.sum_empty, le_rfl]
    | @cons a b c' hadj q ih =>
      rw [SimpleGraph.Walk.darts_cons, List.nodup_cons] at hnd
      rw [SimpleGraph.Walk.weight_cons, I.adjLen_of_adj hadj, add_mul]
      let d₀ : G.Dart := ⟨(a, b), hadj⟩
      have hd₀_len : I.len s(a, b) = I.len d₀.edge := rfl
      have hd₀_one : z d₀ = 1 := hp d₀ (by simp [d₀])
      have hq : ∀ d ∈ q.darts, z d = 1 := fun d hd ↦ hp d (by simp [hd])
      have ih' := ih hnd.2 hq
      have hto : (SimpleGraph.Walk.cons hadj q).darts.toFinset = insert d₀ q.darts.toFinset := by
        ext d; simp [d₀]
      have hnot : d₀ ∉ q.darts.toFinset := by simp [d₀, hnd.1]
      rw [hto, Finset.sum_insert hnot, hd₀_one, mul_one, hd₀_len]; linarith
  refine hwalk.trans ?_
  have hsub : p.darts.toFinset ⊆ Finset.univ := Finset.subset_univ _
  calc ∑ d ∈ p.darts.toFinset, I.len d.edge * c * z d
      ≤ ∑ d : G.Dart, I.len d.edge * c * z d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ ↦
          mul_nonneg (mul_nonneg (I.len_nonneg d.edge d.edge_mem) hc) (hz_nonneg d)
    _ = ∑ e ∈ G.edgeFinset, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e),
          I.len d.edge * c * z d := by
        rw [Finset.sum_fiberwise_of_maps_to]
        intro d _; exact SimpleGraph.mem_edgeFinset.mpr d.edge_mem
    _ = ∑ e ∈ G.edgeFinset, I.len e * c * edgeSymSum z e := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [edgeSymSum_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [(Finset.mem_filter.mp hd).2]

/-- Every feasible MILP variable assignment `M` (`IsMilpFeasible I hm M`) reconstructs a valid
`SegmentedTour S` whose segmented tour cost is at most `milpObjective I M`. -/
theorem exists_segmentedTour_of_milpVars (hm : 0 < G.edgeFinset.card)
    {M : MilpVars G G.edgeFinset.card} (hM : IsMilpFeasible I hm M) :
    ∃ S : SegmentedTour I hm, S.segmentedTourCost ≤ milpObjective I M := by
  have hwalk_ex : ∀ k : Fin G.edgeFinset.card,
      ∃ p : G.Walk (serviceDartOfMilp hM k).snd
        (if h : k.val + 1 < G.edgeFinset.card then
          (serviceDartOfMilp hM ⟨k.val + 1, h⟩).fst else I.depot),
        p.darts.Nodup ∧ ∀ d ∈ p.darts, M.x k d = 1 := fun k ↦
    exists_walk_of_binary_flow _ (M.x k) _ _ le_rfl
      (fun d ↦ (hM.2.2.2.2.2.2.2.2.2.2 k d).1) (milp_x_flow_balance hM k)
  let S : SegmentedTour I hm :=
    { serviceDart := serviceDartOfMilp hM
      edge_injective := serviceDartOfMilp_edge_injective hM
      fst_zero := serviceDartOfMilp_fst_zero hM
      deadheadWalk := fun k ↦ (hwalk_ex k).choose
      deadhead_mem_prefix := fun k e he ↦ by
        rw [SimpleGraph.Walk.edges_eq_map_darts, List.mem_map] at he
        obtain ⟨d, hd_mem, hd_edge⟩ := he
        have hx1 : M.x k d = 1 := (hwalk_ex k).choose_spec.2 d hd_mem
        have hprec := hM.2.2.2.2.2.2.1 k d
        rw [hx1] at hprec
        by_cases hk_eq : d.edge = (serviceDartOfMilp hM k).edge
        · exact ⟨k, le_rfl, hd_edge.symm.trans hk_eq⟩
        · have hyk : M.y k d.symm = 0 := by
            rw [serviceDartOfMilp_y_eq hM, ite_eq_right]
            intro hsym
            exact hk_eq (by rw [← SimpleGraph.Dart.edge_symm, hsym])
          simp_rw [edgeSymSum_milp_y hM] at hprec
          rw [hyk, add_zero] at hprec
          have hex_l : ∃ l ∈ Finset.univ.filter (· < k),
              d.edge = (serviceDartOfMilp hM l).edge := by
            by_contra hall; push Not at hall
            have hsum0 : ∑ l ∈ Finset.univ.filter (· < k),
                (if d.edge = (serviceDartOfMilp hM l).edge then (1 : ℝ) else 0) = 0 :=
              Finset.sum_eq_zero fun l hl ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hall l hl)
            linarith
          obtain ⟨l, hl_mem, hl_eq⟩ := hex_l
          exact ⟨l, le_of_lt (Finset.mem_filter.mp hl_mem).2, hd_edge.symm.trans hl_eq⟩ }
  refine ⟨S, ?_⟩
  rw [S.segmentedTourCost_def, milpObjective_def]
  have hx_nonneg : ∀ k d, 0 ≤ M.x k d := fun k d ↦ by
    rcases (hM.2.2.2.2.2.2.2.2.2.2 k d).1 with h0 | h1 <;> linarith
  have hterm1 : ∀ k : Fin G.edgeFinset.card,
      I.len (S.serviceDart k).edge * (I.curbWeight - I.demand (S.serviceDart k).edge / 2) +
        (S.deadheadWalk k).weight I.adjLen * I.curbWeight ≤
      ∑ e ∈ G.edgeFinset,
        I.len e * ((I.curbWeight - I.demand e / 2) * edgeSymSum (M.y k) e +
          I.curbWeight * edgeSymSum (M.x k) e) := by
    intro k
    have hy_sum : ∑ e ∈ G.edgeFinset,
        I.len e * (I.curbWeight - I.demand e / 2) * edgeSymSum (M.y k) e =
        I.len (S.serviceDart k).edge * (I.curbWeight - I.demand (S.serviceDart k).edge / 2) := by
      simp_rw [edgeSymSum_milp_y hM]
      rw [Finset.sum_eq_single (serviceDartOfMilp hM k).edge]
      · simp [S]
      · intro e _ he; simp [he]
      · intro hnot
        exact absurd (SimpleGraph.mem_edgeFinset.mpr (serviceDartOfMilp hM k).edge_mem) hnot
    have hx_le := walk_weight_le_sum_active_darts I (S.deadheadWalk k) (hwalk_ex k).choose_spec.1
      (M.x k) (hx_nonneg k) (hwalk_ex k).choose_spec.2 I.curbWeight I.curbWeight_nonneg
    have hsplit : ∑ e ∈ G.edgeFinset,
        I.len e * ((I.curbWeight - I.demand e / 2) * edgeSymSum (M.y k) e +
          I.curbWeight * edgeSymSum (M.x k) e) =
        (∑ e ∈ G.edgeFinset,
          I.len e * (I.curbWeight - I.demand e / 2) * edgeSymSum (M.y k) e) +
        (∑ e ∈ G.edgeFinset, I.len e * I.curbWeight * edgeSymSum (M.x k) e) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ by ring
    rw [hsplit, hy_sum]; linarith
  have hterm2 : ∀ k : Fin G.edgeFinset.card,
      I.len (S.serviceDart k).edge * S.loadBefore k =
        ∑ e ∈ G.edgeFinset, I.len e * M.l k e := by
    intro k
    have hrhs : ∑ e ∈ G.edgeFinset, I.len e * M.l k e =
        ∑ e ∈ G.edgeFinset, I.len e * (M.f k.castSucc *
          (if e = (serviceDartOfMilp hM k).edge then (1 : ℝ) else 0)) := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [milp_l_eq_mul hM k he, edgeSymSum_milp_y hM]
    rw [hrhs, Finset.sum_eq_single (serviceDartOfMilp hM k).edge]
    · simp only [↓reduceIte, mul_one]
      rw [S.loadBefore_def k, (milp_f_eq_load hM k).1]
    · intro e _ he; simp [he]
    · intro hnot
      exact absurd (SimpleGraph.mem_edgeFinset.mpr (serviceDartOfMilp hM k).edge_mem) hnot
  have hterm3 : ∀ k : Fin G.edgeFinset.card,
      (S.deadheadWalk k).weight I.adjLen * S.loadAfter k ≤
        if k.val + 1 < G.edgeFinset.card then ∑ e ∈ G.edgeFinset, I.len e * M.r k e else 0 := by
    intro k
    have hload_eq : S.loadAfter k = M.f k.succ := by
      rw [S.loadAfter_def k, (milp_f_eq_load hM k).2]
    rw [hload_eq]
    split_ifs with hk
    · have hx_le := walk_weight_le_sum_active_darts I (S.deadheadWalk k) (hwalk_ex k).choose_spec.1
        (M.x k) (hx_nonneg k) (hwalk_ex k).choose_spec.2 (M.f k.succ) (milp_f_succ_nonneg hM k)
      refine hx_le.trans (Finset.sum_le_sum fun e he ↦ ?_)
      obtain ⟨h1, _, _, h4⟩ := hM.2.2.2.2.2.2.2.2.1 k hk e he
      obtain ⟨hx0, _⟩ := edgeSymSum_x_le_two hM k e
      have hprod : M.f k.succ * edgeSymSum (M.x k) e ≤ M.r k e := by
        by_cases h0 : edgeSymSum (M.x k) e = 0
        · rw [h0, mul_zero]; rw [h0, mul_zero] at h1; exact h1
        · have h1_le : 1 ≤ edgeSymSum (M.x k) e := by
            rw [edgeSymSum_def] at h0 ⊢
            have hex_d : ∃ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), M.x k d ≠ 0 := by
              by_contra hall; push Not at hall
              exact h0 (Finset.sum_eq_zero hall)
            obtain ⟨d₁, hd₁_mem, hd₁_ne⟩ := hex_d
            have hd₁_one : M.x k d₁ = 1 :=
              (hM.2.2.2.2.2.2.2.2.2.2 k d₁).1.resolve_left hd₁_ne
            rw [← hd₁_one]
            exact Finset.single_le_sum (fun d _ ↦ hx_nonneg k d) hd₁_mem
          have hlb : 0 ≤ loadLowerBound I (k.val + 1) := loadLowerBound_nonneg I
          have hmul : loadLowerBound I (k.val + 1) * (edgeSymSum (M.x k) e - 1) ≥ 0 :=
            mul_nonneg hlb (by linarith)
          nlinarith
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod (I.len_nonneg e (SimpleGraph.mem_edgeFinset.mp he))
    · have hlast : k.val + 1 = G.edgeFinset.card := by omega
      have hf0 : M.f k.succ = 0 := by
        have heq : k.succ = ⟨G.edgeFinset.card, Nat.lt_succ_self _⟩ := Fin.ext hlast
        rw [heq]; exact hM.2.2.2.1.2
      rw [hf0, mul_zero]
  have hsum1 : ∑ k : Fin G.edgeFinset.card,
      (I.len (S.serviceDart k).edge * (I.curbWeight - I.demand (S.serviceDart k).edge / 2) +
        (S.deadheadWalk k).weight I.adjLen * I.curbWeight) ≤
      ∑ k : Fin G.edgeFinset.card, ∑ e ∈ G.edgeFinset,
        I.len e * ((I.curbWeight - I.demand e / 2) * edgeSymSum (M.y k) e +
          I.curbWeight * edgeSymSum (M.x k) e) :=
    Finset.sum_le_sum fun k _ ↦ hterm1 k
  have hsum2 : ∑ k : Fin G.edgeFinset.card, I.len (S.serviceDart k).edge * S.loadBefore k =
      ∑ k : Fin G.edgeFinset.card, ∑ e ∈ G.edgeFinset, I.len e * M.l k e :=
    Finset.sum_congr rfl fun k _ ↦ hterm2 k
  have hsum3 : ∑ k : Fin G.edgeFinset.card, (S.deadheadWalk k).weight I.adjLen * S.loadAfter k ≤
      ∑ k : Fin G.edgeFinset.card,
        if k.val + 1 < G.edgeFinset.card then ∑ e ∈ G.edgeFinset, I.len e * M.r k e else 0 :=
    Finset.sum_le_sum fun k _ ↦ hterm3 k
  have hcomb : ∑ k : Fin G.edgeFinset.card,
      (I.serviceCost (S.serviceDart k).edge (S.loadBefore k) +
        (S.deadheadWalk k).weight I.adjLen * (I.curbWeight + S.loadAfter k)) =
      (∑ k : Fin G.edgeFinset.card,
        (I.len (S.serviceDart k).edge * (I.curbWeight - I.demand (S.serviceDart k).edge / 2) +
          (S.deadheadWalk k).weight I.adjLen * I.curbWeight)) +
      (∑ k : Fin G.edgeFinset.card, I.len (S.serviceDart k).edge * S.loadBefore k) +
      (∑ k : Fin G.edgeFinset.card, (S.deadheadWalk k).weight I.adjLen * S.loadAfter k) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [I.serviceCost_def]; ring
  linarith

/-- Any feasible MILP solution has objective at least `I.tourOptVal`. -/
theorem tourOptVal_le_milpObjective (hm : 0 < G.edgeFinset.card)
    {M : MilpVars G G.edgeFinset.card} (hM : IsMilpFeasible I hm M) :
    I.tourOptVal ≤ milpObjective I M := by
  obtain ⟨S, hle⟩ := exists_segmentedTour_of_milpVars hm hM
  exact (I.tourOptVal_le_walkCost S.isCoveringTour_toCoveringTour).trans
    ((S.walkCost_toCoveringTour_eq_segmentedTourCost).symm ▸ hle)

/-- Optimal objective value `inf { milpObjective I M | IsMilpFeasible I hm M }` of the arc-routing
MILP formulation on `I`. -/
@[expose]
noncomputable def milpOptVal (I : CppLcInstance G) (hm : 0 < G.edgeFinset.card) : ℝ :=
  sInf {c : ℝ | ∃ M : MilpVars G G.edgeFinset.card, IsMilpFeasible I hm M ∧ milpObjective I M = c}

lemma milpOptVal_def (I : CppLcInstance G) (hm : 0 < G.edgeFinset.card) :
    milpOptVal I hm = sInf {c : ℝ | ∃ M : MilpVars G G.edgeFinset.card,
      IsMilpFeasible I hm M ∧ milpObjective I M = c} := rfl

/-- Exact equivalence between the MILP optimum `milpOptVal` and the tour optimum `tourOptVal` on
every finite connected graph with at least one edge. -/
theorem milpOptVal_eq_tourOptVal (hconn : G.Connected) (hm : 0 < G.edgeFinset.card) :
    milpOptVal I hm = I.tourOptVal := by
  obtain ⟨w, hw, hopt⟩ := I.exists_optimal_coveringTour hconn
  obtain ⟨M₀, hM₀, hM₀_le⟩ := exists_milpVars_le_walkCost hm hw
  have hne : {c : ℝ | ∃ M : MilpVars G G.edgeFinset.card,
      IsMilpFeasible I hm M ∧ milpObjective I M = c}.Nonempty :=
    ⟨milpObjective I M₀, M₀, hM₀, rfl⟩
  have hbdd : BddBelow {c : ℝ | ∃ M : MilpVars G G.edgeFinset.card,
      IsMilpFeasible I hm M ∧ milpObjective I M = c} :=
    ⟨I.tourOptVal, by rintro c ⟨M, hM, rfl⟩; exact tourOptVal_le_milpObjective hm hM⟩
  refine le_antisymm ?_ ?_
  · calc milpOptVal I hm ≤ milpObjective I M₀ := csInf_le hbdd ⟨M₀, hM₀, rfl⟩
      _ ≤ I.walkCost w := hM₀_le
      _ = I.tourOptVal := hopt
  · exact le_csInf hne fun c ⟨M, hM, hc⟩ ↦ hc ▸ tourOptVal_le_milpObjective hm hM

end MilpReconstruction

section ReducedWindowMilp

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Reduced MILP feasibility predicate of Section 3.5
(Eqs. (17)–(19), `main.tex:503-507`): `M` is globally `IsMilpFeasible` and fixes
`y^k, f_k` outside `[windowStart, windowStart + windowLen)` while fixing `x^k` outside
`[windowStart - 1, windowStart + windowLen)` (leaving segment `windowStart - 1` free to reconnect
into the permuted window). -/
@[expose]
def IsReducedMilpFeasible (I : CppLcInstance G) (hm : 0 < G.edgeFinset.card)
    (M₀ : MilpVars G G.edgeFinset.card) (windowStart windowLen : ℕ)
    (M : MilpVars G G.edgeFinset.card) : Prop :=
  IsMilpFeasible I hm M ∧
  (∀ k : Fin G.edgeFinset.card, (k.val < windowStart ∨ windowStart + windowLen ≤ k.val) →
    ∀ d : G.Dart, M.y k d = M₀.y k d) ∧
  (∀ k : Fin G.edgeFinset.card, (k.val < windowStart ∨ windowStart + windowLen ≤ k.val) →
    M.f k.castSucc = M₀.f k.castSucc) ∧
  (∀ k : Fin G.edgeFinset.card, (k.val + 1 < windowStart ∨ windowStart + windowLen ≤ k.val) →
    ∀ d : G.Dart, M.x k d = M₀.x k d)

lemma isReducedMilpFeasible_def (I : CppLcInstance G) (hm : 0 < G.edgeFinset.card)
    (M₀ : MilpVars G G.edgeFinset.card) (windowStart windowLen : ℕ)
    (M : MilpVars G G.edgeFinset.card) :
    IsReducedMilpFeasible I hm M₀ windowStart windowLen M =
      (IsMilpFeasible I hm M ∧
        (∀ k : Fin G.edgeFinset.card,
          (k.val < windowStart ∨ windowStart + windowLen ≤ k.val) →
          ∀ d : G.Dart, M.y k d = M₀.y k d) ∧
        (∀ k : Fin G.edgeFinset.card,
          (k.val < windowStart ∨ windowStart + windowLen ≤ k.val) →
          M.f k.castSucc = M₀.f k.castSucc) ∧
        (∀ k : Fin G.edgeFinset.card,
          (k.val + 1 < windowStart ∨ windowStart + windowLen ≤ k.val) →
          ∀ d : G.Dart, M.x k d = M₀.x k d)) := rfl

/-- Any reduced-MILP feasible solution is automatically globally `IsMilpFeasible`. -/
lemma IsReducedMilpFeasible.toIsMilpFeasible {I : CppLcInstance G} {hm : 0 < G.edgeFinset.card}
    {M₀ M : MilpVars G G.edgeFinset.card} {windowStart windowLen : ℕ}
    (h : IsReducedMilpFeasible I hm M₀ windowStart windowLen M) :
    IsMilpFeasible I hm M := h.1

/-- The incumbent feasible MILP solution `M₀` is always feasible in the reduced MILP for every
window `[windowStart, windowStart + windowLen)`. -/
theorem isReducedMilpFeasible_self {I : CppLcInstance G} {hm : 0 < G.edgeFinset.card}
    {M₀ : MilpVars G G.edgeFinset.card} (hM₀ : IsMilpFeasible I hm M₀)
    (windowStart windowLen : ℕ) :
    IsReducedMilpFeasible I hm M₀ windowStart windowLen M₀ :=
  ⟨hM₀, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- When the window covers all `m` segments (`windowStart = 0`, `m ≤ windowLen`), reduced MILP
feasibility coincides with full `IsMilpFeasible`. -/
theorem isReducedMilpFeasible_full_window_iff {I : CppLcInstance G} {hm : 0 < G.edgeFinset.card}
    (M₀ M : MilpVars G G.edgeFinset.card) {windowLen : ℕ}
    (hlen : G.edgeFinset.card ≤ windowLen) :
    IsReducedMilpFeasible I hm M₀ 0 windowLen M ↔ IsMilpFeasible I hm M := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_, ?_, ?_⟩⟩
  · intro k hk; omega
  · intro k hk; omega
  · intro k hk; omega

/-- Optimal objective value of the reduced MILP around incumbent `M₀` on window
`[windowStart, windowStart + windowLen)`. -/
@[expose]
noncomputable def reducedMilpOptVal (I : CppLcInstance G) (hm : 0 < G.edgeFinset.card)
    (M₀ : MilpVars G G.edgeFinset.card) (windowStart windowLen : ℕ) : ℝ :=
  sInf {c : ℝ | ∃ M : MilpVars G G.edgeFinset.card,
    IsReducedMilpFeasible I hm M₀ windowStart windowLen M ∧ milpObjective I M = c}

lemma reducedMilpOptVal_def (I : CppLcInstance G) (hm : 0 < G.edgeFinset.card)
    (M₀ : MilpVars G G.edgeFinset.card) (windowStart windowLen : ℕ) :
    reducedMilpOptVal I hm M₀ windowStart windowLen =
      sInf {c : ℝ | ∃ M : MilpVars G G.edgeFinset.card,
        IsReducedMilpFeasible I hm M₀ windowStart windowLen M ∧ milpObjective I M = c} := rfl

/-- Solving the reduced MILP never worsens the incumbent objective `milpObjective I M₀`. -/
theorem reducedMilpOptVal_le_self {I : CppLcInstance G} {hm : 0 < G.edgeFinset.card}
    {M₀ : MilpVars G G.edgeFinset.card} (hM₀ : IsMilpFeasible I hm M₀)
    (windowStart windowLen : ℕ) :
    reducedMilpOptVal I hm M₀ windowStart windowLen ≤ milpObjective I M₀ := by
  have hbdd : BddBelow {c : ℝ | ∃ M : MilpVars G G.edgeFinset.card,
      IsReducedMilpFeasible I hm M₀ windowStart windowLen M ∧ milpObjective I M = c} :=
    ⟨I.tourOptVal, by rintro c ⟨M, hM, rfl⟩; exact tourOptVal_le_milpObjective hm hM.1⟩
  exact csInf_le hbdd ⟨M₀, isReducedMilpFeasible_self hM₀ windowStart windowLen, rfl⟩

/-- Any reduced MILP optimum is bounded below by the global tour optimum `I.tourOptVal`. -/
theorem tourOptVal_le_reducedMilpOptVal {I : CppLcInstance G} {hm : 0 < G.edgeFinset.card}
    {M₀ : MilpVars G G.edgeFinset.card} (hM₀ : IsMilpFeasible I hm M₀)
    (windowStart windowLen : ℕ) :
    I.tourOptVal ≤ reducedMilpOptVal I hm M₀ windowStart windowLen := by
  have hne : {c : ℝ | ∃ M : MilpVars G G.edgeFinset.card,
      IsReducedMilpFeasible I hm M₀ windowStart windowLen M ∧ milpObjective I M = c}.Nonempty :=
    ⟨milpObjective I M₀, M₀, isReducedMilpFeasible_self hM₀ windowStart windowLen, rfl⟩
  exact le_csInf hne fun c ⟨M, hM, hc⟩ ↦ hc ▸ tourOptVal_le_milpObjective hm hM.1

end ReducedWindowMilp

section MilpDiscrepancies

/-- Service dart sequence on `pathThreeGraph` for `pathThreeSegmentedTour`. -/
def pathThreeServiceDart : Fin 2 → pathThreeGraph.Dart
  | 0 => ⟨(0, 1), by decide⟩
  | 1 => ⟨(1, 2), by decide⟩

/-- Deadheading walks on `pathThreeGraph` for `pathThreeSegmentedTour`. -/
def pathThreeDeadhead : ∀ k : Fin 2,
    pathThreeGraph.Walk (pathThreeServiceDart k).snd
      (if h : k.val + 1 < 2 then (pathThreeServiceDart ⟨k.val + 1, h⟩).fst else 0)
  | 0 => SimpleGraph.Walk.nil
  | 1 => SimpleGraph.Walk.cons (by decide : pathThreeGraph.Adj 2 1)
      (SimpleGraph.Walk.cons (by decide : pathThreeGraph.Adj 1 0) SimpleGraph.Walk.nil)

/-- Explicit `SegmentedTour` for `pathThreeTour` on `pathThreeInstance` (`0 → 1 → 2 → 1 → 0`),
servicing `s(0, 1)` in segment `0`, `s(1, 2)` in segment `1`, and deadheading `2 → 1 → 0` in
segment `1`. -/
noncomputable def pathThreeSegmentedTour :
    SegmentedTour pathThreeInstance (by rw [pathThreeGraph_edgeFinset_card]; omega) where
  serviceDart k := pathThreeServiceDart (k.cast pathThreeGraph_edgeFinset_card)
  edge_injective := by
    intro a b hab
    have hinj : ∀ x y : Fin 2,
        (pathThreeServiceDart x).edge = (pathThreeServiceDart y).edge → x = y := by decide
    exact Fin.cast_injective pathThreeGraph_edgeFinset_card (hinj _ _ hab)
  fst_zero := rfl
  deadheadWalk k :=
    (pathThreeDeadhead (k.cast pathThreeGraph_edgeFinset_card)).copy rfl (by
      by_cases h : k.val + 1 < 2
      · have h' : k.val + 1 < pathThreeGraph.edgeFinset.card := by
          have h2 := pathThreeGraph_edgeFinset_card; omega
        simp [h, h']
      · have h' : ¬k.val + 1 < pathThreeGraph.edgeFinset.card := by
          have h2 := pathThreeGraph_edgeFinset_card; omega
        simp [h, h']; rfl)
  deadhead_mem_prefix k e he := by
    rw [SimpleGraph.Walk.edges_copy] at he
    rcases k with ⟨_ | _ | k, hk⟩ <;>
      first
      | (change e ∈ [] at he; cases he)
      | (change e ∈ [s(2, 1), s(1, 0)] at he; rw [List.mem_cons, List.mem_singleton] at he
         rcases he with rfl | rfl
         · refine ⟨⟨1, by rw [pathThreeGraph_edgeFinset_card]; omega⟩, le_rfl, ?_⟩
           simp [pathThreeServiceDart, Sym2.eq_swap]
         · refine ⟨⟨0, by rw [pathThreeGraph_edgeFinset_card]; omega⟩,
             by simp [Fin.le_def], ?_⟩
           simp [pathThreeServiceDart, Sym2.eq_swap])
      | (have hk2 : k + 2 < 2 := pathThreeGraph_edgeFinset_card ▸ hk; omega)

/-- Counterexample to literal Section 2.2 Eq. (8) (`main.tex` line 219):
for `v = 2 ≠ depot` on `pathThreeInstance`, `pathThreeSegmentedTour.toMilpVars` has
`inFlow (y last) 2 + inFlow (x last) 2 = 1` whereas `outFlow (x 0) 2 = 0`. -/
theorem literalConstraint7_false :
    let hm := (by rw [pathThreeGraph_edgeFinset_card]; omega : 0 < pathThreeGraph.edgeFinset.card)
    let M := pathThreeSegmentedTour.toMilpVars
    let last : Fin pathThreeGraph.edgeFinset.card :=
      ⟨pathThreeGraph.edgeFinset.card - 1, Nat.sub_lt hm Nat.one_pos⟩
    inFlow (M.y last) (2 : Fin 3) + inFlow (M.x last) (2 : Fin 3) ≠
      outFlow (M.x ⟨0, hm⟩) (2 : Fin 3) := by
  intro hm M last
  have h2 : pathThreeGraph.edgeFinset.card = 2 := pathThreeGraph_edgeFinset_card
  have hcast1 : last.cast h2 = (1 : Fin 2) := Fin.ext (by dsimp [last]; omega)
  have hcast0 : (⟨0, hm⟩ : Fin pathThreeGraph.edgeFinset.card).cast h2 = (0 : Fin 2) := rfl
  have hy_last : pathThreeSegmentedTour.serviceDart last = ⟨(1, 2), by decide⟩ := by
    change pathThreeServiceDart (last.cast h2) = _; rw [hcast1]; rfl
  have hiny : inFlow (M.y last) 2 = 1 := by
    have hy_fun : pathThreeSegmentedTour.toMilpVars.y last =
        fun d ↦ if d = ⟨(1, 2), by decide⟩ then (1 : ℝ) else 0 := by
      ext d; rw [SegmentedTour.toMilpVars_y, hy_last]
    change inFlow (pathThreeSegmentedTour.toMilpVars.y last) 2 = 1
    rw [hy_fun, inFlow_eq_single]; simp
  have hdarts_last : (pathThreeSegmentedTour.deadheadWalk last).darts =
      [⟨(2, 1), by decide⟩, ⟨(1, 0), by decide⟩] := by
    dsimp only [pathThreeSegmentedTour]; rw [SimpleGraph.Walk.darts_copy, hcast1]; rfl
  have hdarts_zero : (pathThreeSegmentedTour.deadheadWalk ⟨0, hm⟩).darts = [] := by
    dsimp only [pathThreeSegmentedTour]; rw [SimpleGraph.Walk.darts_copy, hcast0]; rfl
  have hinx : inFlow (M.x last) 2 = 0 := by
    change inFlow (pathThreeSegmentedTour.toMilpVars.x last) 2 = 0
    rw [inFlow_def, Finset.sum_eq_zero]
    intro d hd
    rw [SegmentedTour.toMilpVars_x, hdarts_last, ite_eq_right]
    intro hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact absurd (Finset.mem_filter.mp hd).2 (by decide)
    · exact absurd (Finset.mem_filter.mp hd).2 (by decide)
  have houtx : outFlow (M.x ⟨0, hm⟩) 2 = 0 := by
    change outFlow (pathThreeSegmentedTour.toMilpVars.x ⟨0, hm⟩) 2 = 0
    rw [outFlow_def, Finset.sum_eq_zero]
    intro d _
    rw [SegmentedTour.toMilpVars_x, hdarts_zero]; simp
  linarith [hiny, hinx, houtx]

lemma triangleGraph_card_three : triangleGraph.edgeFinset.card = 3 := by decide

/-- Service dart sequence on `triangleGraph` for `triangleSegmentedTour` (`0 → 1`, `1 → 2`,
`2 → 0`). -/
def triangleServiceDart : Fin 3 → triangleGraph.Dart
  | 0 => ⟨(0, 1), by decide⟩
  | 1 => ⟨(1, 2), by decide⟩
  | 2 => ⟨(2, 0), by decide⟩

/-- Deadheading walks on `triangleGraph` for `triangleSegmentedTour` (all empty since
`0 → 1 → 2 → 0` is a closed Eulerian cycle). -/
def triangleDeadhead : ∀ k : Fin 3,
    triangleGraph.Walk (triangleServiceDart k).snd
      (if h : k.val + 1 < 3 then (triangleServiceDart ⟨k.val + 1, h⟩).fst else 0)
  | 0 => SimpleGraph.Walk.nil
  | 1 => SimpleGraph.Walk.nil
  | 2 => SimpleGraph.Walk.nil

/-- Explicit `SegmentedTour` on `triangleInstance` servicing `s(0, 1)`, `s(1, 2)`, `s(2, 0)` in
segments `0, 1, 2` with empty deadheading walks. -/
noncomputable def triangleSegmentedTour :
    SegmentedTour triangleInstance (by rw [triangleGraph_card_three]; omega) where
  serviceDart k := triangleServiceDart (k.cast triangleGraph_card_three)
  edge_injective := by
    intro a b hab
    have hinj : ∀ x y : Fin 3,
        (triangleServiceDart x).edge = (triangleServiceDart y).edge → x = y := by decide
    exact Fin.cast_injective triangleGraph_card_three (hinj _ _ hab)
  fst_zero := rfl
  deadheadWalk k :=
    (triangleDeadhead (k.cast triangleGraph_card_three)).copy rfl (by
      by_cases h : k.val + 1 < 3
      · have h' : k.val + 1 < triangleGraph.edgeFinset.card := by
          have h3 := triangleGraph_card_three; omega
        simp [h, h']
      · have h' : ¬k.val + 1 < triangleGraph.edgeFinset.card := by
          have h3 := triangleGraph_card_three; omega
        simp [h, h']; rfl)
  deadhead_mem_prefix k e he := by
    rw [SimpleGraph.Walk.edges_copy] at he
    have h3 := triangleGraph_card_three
    have hk_cases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by
      have hk := k.isLt; omega
    rcases hk_cases with h0 | h1 | h2
    · have hk0 : k.cast triangleGraph_card_three = (0 : Fin 3) := Fin.ext h0
      rw [hk0] at he; change e ∈ [] at he; cases he
    · have hk1 : k.cast triangleGraph_card_three = (1 : Fin 3) := Fin.ext h1
      rw [hk1] at he; change e ∈ [] at he; cases he
    · have hk2 : k.cast triangleGraph_card_three = (2 : Fin 3) := Fin.ext h2
      rw [hk2] at he; change e ∈ [] at he; cases he

/-- Counterexample to literal Section 2.2 Eq. (10) (`main.tex` line 221):
summing `y_{ij}^l + y_{ji}^l` over `l ∈ {1, ..., m - 1}` (`l.val + 1 < m`) instead of `l < k`
permits deadheading edge `s(1, 2)` in segment `0` (`x_{12}^0 = 1`) before it is served in
segment `1` (`l = 2 ≤ m - 1 = 2`). -/
theorem literalConstraint9_allows_premature_deadhead :
    let hm := (by rw [triangleGraph_card_three]; omega : 0 < triangleGraph.edgeFinset.card)
    let M₀ := triangleSegmentedTour.toMilpVars
    let d₁₂ : triangleGraph.Dart := ⟨(1, 2), by decide⟩
    let k₀ : Fin triangleGraph.edgeFinset.card := ⟨0, hm⟩
    let x' : Fin triangleGraph.edgeFinset.card → triangleGraph.Dart → ℝ :=
      fun k d ↦ if k = k₀ ∧ d = d₁₂ then 1 else M₀.x k d
    x' k₀ d₁₂ = 1 ∧
      (∀ l : Fin triangleGraph.edgeFinset.card, l ≤ k₀ →
        edgeSymSum (M₀.y l) d₁₂.edge = 0) ∧
      x' k₀ d₁₂ ≤
        (∑ l ∈ Finset.univ.filter (fun l : Fin triangleGraph.edgeFinset.card ↦
          l.val + 1 < triangleGraph.edgeFinset.card), edgeSymSum (M₀.y l) d₁₂.edge) +
          M₀.y k₀ d₁₂.symm := by
  intro hm M₀ d₁₂ k₀ x'
  have h3 : triangleGraph.edgeFinset.card = 3 := triangleGraph_card_three
  have hy0 : triangleSegmentedTour.serviceDart k₀ = ⟨(0, 1), by decide⟩ := rfl
  have hy1 : triangleSegmentedTour.serviceDart ⟨1, by omega⟩ = ⟨(1, 2), by decide⟩ := rfl
  have hpre : ∀ l : Fin triangleGraph.edgeFinset.card, l ≤ k₀ →
      edgeSymSum (M₀.y l) d₁₂.edge = 0 := by
    intro l hl
    have hl0 : l = k₀ := Fin.ext (Nat.le_zero.mp hl)
    subst hl0
    change edgeSymSum (triangleSegmentedTour.toMilpVars.y k₀) d₁₂.edge = 0
    rw [edgeSymSum_def, Finset.sum_eq_zero]
    intro d hd
    rw [SegmentedTour.toMilpVars_y, hy0, ite_eq_right]
    rintro rfl
    exact absurd (Finset.mem_filter.mp hd).2 (by decide)
  refine ⟨by simp [x'], hpre, ?_⟩
  have hx1 : x' k₀ d₁₂ = 1 := by simp [x']
  have hnonneg : ∀ l : Fin triangleGraph.edgeFinset.card,
      0 ≤ edgeSymSum (M₀.y l) d₁₂.edge := fun l ↦ by
    rw [edgeSymSum_def]; refine Finset.sum_nonneg fun d _ ↦ ?_
    change 0 ≤ triangleSegmentedTour.toMilpVars.y l d
    rw [SegmentedTour.toMilpVars_y]; split_ifs <;> norm_num
  have hsymm_nonneg : 0 ≤ M₀.y k₀ d₁₂.symm := by
    change 0 ≤ triangleSegmentedTour.toMilpVars.y k₀ d₁₂.symm
    rw [SegmentedTour.toMilpVars_y]; split_ifs <;> norm_num
  have hmem1 : (⟨1, by omega⟩ : Fin triangleGraph.edgeFinset.card) ∈
      Finset.univ.filter (fun l : Fin triangleGraph.edgeFinset.card ↦
        l.val + 1 < triangleGraph.edgeFinset.card) := by
    simp [h3]
  have hone1 : edgeSymSum (M₀.y ⟨1, by omega⟩) d₁₂.edge = 1 := by
    change edgeSymSum (triangleSegmentedTour.toMilpVars.y ⟨1, by omega⟩) d₁₂.edge = 1
    rw [edgeSymSum_dart_edge, SegmentedTour.toMilpVars_y, SegmentedTour.toMilpVars_y, hy1]
    simp [d₁₂]
  have hle : (1 : ℝ) ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin triangleGraph.edgeFinset.card ↦
      l.val + 1 < triangleGraph.edgeFinset.card), edgeSymSum (M₀.y l) d₁₂.edge := by
    rw [← hone1]; exact Finset.single_le_sum (fun l _ ↦ hnonneg l) hmem1
  linarith [hsymm_nonneg]

/-- Counterexample to literal Section 2.2 load bounds `L_k, U_k` (`main.tex` line 231):
defining `L_k, U_k` via `|S| = k` (`literalLoadUpperBound I 0 = loadUpperBound I 1`) gives
`U_1 = 6 - 2 = 4` on `pathThreeInstance`, contradicting `f_1 = Q = 6`. -/
theorem literalLoadBounds_infeasible :
    ¬ ∃ f₀ : ℝ,
      f₀ = pathThreeInstance.totalDemand ∧
      literalLoadLowerBound pathThreeInstance 0 ≤ f₀ ∧
      f₀ ≤ literalLoadUpperBound pathThreeInstance 0 := by
  rintro ⟨f₀, hf0, -, hub⟩
  have hset : pathThreeGraph.edgeFinset = {s(0, 1), s(1, 2)} := by decide
  have hd01 : pathThreeInstance.demand s(0, 1) = 2 := by
    change pathThreeDemand s(0, 1) = 2; rw [pathThreeDemand_def]; simp
  have hd12 : pathThreeInstance.demand s(1, 2) = 4 := by
    change pathThreeDemand s(1, 2) = 4
    rw [pathThreeDemand_def]; simp [show s((1 : Fin 3), 2) ≠ s(0, 1) by decide]
  have hpow : pathThreeGraph.edgeFinset.powersetCard 1 = {{s(0, 1)}, {s(1, 2)}} := by
    rw [hset]; decide
  have hmin : minSubsetDemand pathThreeInstance 1 = 2 := by
    rw [minSubsetDemand_def, hpow]
    simp only [Finset.insert_nonempty, ↓reduceDIte]
    rw [Finset.inf'_insert (H := by simp), Finset.inf'_singleton, Finset.sum_singleton,
      Finset.sum_singleton, hd01, hd12]
    norm_num
  rw [literalLoadUpperBound_def, loadUpperBound_def, pathThreeInstance_totalDemand, hmin, hf0,
    pathThreeInstance_totalDemand] at hub
  norm_num at hub

end MilpDiscrepancies

attribute [nolint defsWithUnderscore]
  milpOptVal IsReducedMilpFeasible reducedMilpOptVal pathThreeServiceDart
  pathThreeDeadhead pathThreeSegmentedTour triangleServiceDart triangleDeadhead
  triangleSegmentedTour

end Papers.arxiv_2607_22542
