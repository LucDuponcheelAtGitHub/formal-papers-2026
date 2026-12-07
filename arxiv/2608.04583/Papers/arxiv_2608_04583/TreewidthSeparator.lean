module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Bülte, Philip Mayer, Lars Müller,
   Petra Mutzel, "A Separator-based Algorithm for the Graph Edit Distance Problem",
   arXiv:2608.04583, https://arxiv.org/abs/2608.04583. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import Papers.arxiv_2608_04583.Separator

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Separators in Graphs of Bounded Treewidth

This module proves the Robertson–Seymour treewidth separator theorem (`thm:tw-separator`,
`main.tex:667-670`) unconditionally under standard Lean axioms, together with compiling
counterexamples refuting the literal bound `s` (omitting `+ 1`):

1. **Centroid bag existence**: every finite tree decomposition `(T, X)` of `G` has a bag `t*`
   whose removal leaves every connected component of `G - X t*` with at most `|V| / 2` vertices,
   yielding a `(2/3)`-separator of size at most `G.treewidth + 1`.
2. **Refutations of literal `thm:tw-separator`**: `not_tw_separator_literal_zero` (`K_1`,
   treewidth `0`) and `not_tw_separator_literal` (the 28-vertex 3-tree `twSeparatorCounterexample`
   of hereditary treewidth `≤ 3`, admitting no `(2/3)`-separator of size `≤ 3`), paired with the
   sharp repaired bound `n ↦ s n + 1`.

## Main definitions

* `Papers.arxiv_2608_04583.TwCounterV`, `twSeparatorCounterexample`: 28-vertex 3-tree refuting
  the literal `s` treewidth-separator bound in `thm:tw-separator`.

## Main results

* `Papers.arxiv_2608_04583.exists_alphaSeparator_of_hasTreewidthLe`,
  `Papers.arxiv_2608_04583.exists_alphaSeparator_of_treewidth`,
  `Papers.arxiv_2608_04583.isAlphaBalancedSeparable_of_treewidth_const`,
  `Papers.arxiv_2608_04583.isClassAlphaBalancedSeparable_treewidth`: repaired `thm:tw-separator`
  with separator bound `n ↦ s n + 1`.
* `Papers.arxiv_2608_04583.not_tw_separator_literal_zero`,
  `Papers.arxiv_2608_04583.twSeparatorCounterexample_treewidth_le`,
  `Papers.arxiv_2608_04583.twSeparatorCounterexample_hereditary_treewidth`,
  `Papers.arxiv_2608_04583.not_tw_separator_literal`: counterexample refutations of the
  literal bound.
-/

public section

namespace Papers.arxiv_2608_04583

open SimpleGraph

section TreewidthSeparator

/-- In a tree `T`, the branch `treeSide hT hab` on the `b`-side of edge `a - b` consists of all
vertices `w` whose unique path from `a` passes through `b`. -/
private def treeSide {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) {a b : I}
    (_hab : T.Adj a b) : Set I :=
  {w : I | b ∈ ((hT.existsUnique_path a w).choose).support}

private lemma treeSide_disjoint_symm {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {a b : I} (hab : T.Adj a b) :
    Disjoint (treeSide hT hab) (treeSide hT hab.symm) := by
  classical
  rw [Set.disjoint_left]
  intro w h1 h2
  let pa := (hT.existsUnique_path a w).choose
  have hpa : pa.IsPath := (hT.existsUnique_path a w).choose_spec.1
  let pb := (hT.existsUnique_path b w).choose
  have hpb : pb.IsPath := (hT.existsUnique_path b w).choose_spec.1
  have hb_pa : b ∈ pa.support := h1
  have ha_pb : a ∈ pb.support := h2
  let q₁ : T.Walk b w := pa.dropUntil b hb_pa
  have hq₁ : q₁.IsPath := hpa.dropUntil hb_pa
  have hpb_eq : pb = q₁ := (hT.existsUnique_path b w).unique hpb hq₁
  have ha_q₁ : a ∈ q₁.support := hpb_eq ▸ ha_pb
  -- Since `pa` starts at `a` and passes through `b ≠ a`, `a` cannot also lie in `pa.dropUntil b`!
  have hnd := hpa.support_nodup
  rw [← SimpleGraph.Walk.take_spec pa hb_pa, SimpleGraph.Walk.support_append,
    List.nodup_append] at hnd
  have ha_take : a ∈ (pa.takeUntil b hb_pa).support := SimpleGraph.Walk.start_mem_support _
  have ha_tail : a ∈ q₁.support.tail := by
    cases hq : q₁ with
    | nil =>
      rw [hq, SimpleGraph.Walk.support_nil, List.mem_singleton] at ha_q₁
      exact (hab.ne ha_q₁).elim
    | cons _ _ =>
      rw [hq, SimpleGraph.Walk.support_cons, List.mem_cons] at ha_q₁
      exact ha_q₁.resolve_left hab.ne
  exact hnd.2.2 a ha_take a ha_tail rfl

private lemma treeSide_subset_of_connected {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {a b : I} (hab : T.Adj a b) {F : Set I} (hF : (T.induce F).Preconnected)
    (ha_not : a ∉ F) {u : I} (huF : u ∈ F) (huSide : u ∈ treeSide hT hab) :
    F ⊆ treeSide hT hab := by
  classical
  intro w hwF
  let pau := (hT.existsUnique_path a u).choose
  have hpau : pau.IsPath := (hT.existsUnique_path a u).choose_spec.1
  have hb_pau : b ∈ pau.support := huSide
  let q₁ : T.Walk b u := pau.dropUntil b hb_pau
  have hq₁_no_a : a ∉ q₁.support := by
    intro ha_q₁
    have hnd := hpau.support_nodup
    rw [← SimpleGraph.Walk.take_spec pau hb_pau, SimpleGraph.Walk.support_append,
      List.nodup_append] at hnd
    have ha_take : a ∈ (pau.takeUntil b hb_pau).support := SimpleGraph.Walk.start_mem_support _
    have ha_tail : a ∈ q₁.support.tail := by
      cases hq : q₁ with
      | nil =>
        rw [hq, SimpleGraph.Walk.support_nil, List.mem_singleton] at ha_q₁
        exact (hab.ne ha_q₁).elim
      | cons _ _ =>
        rw [hq, SimpleGraph.Walk.support_cons, List.mem_cons] at ha_q₁
        exact ha_q₁.resolve_left hab.ne
    exact hnd.2.2 a ha_take a ha_tail rfl
  obtain ⟨r⟩ := hF ⟨u, huF⟩ ⟨w, hwF⟩
  let ι : T.induce F →g T := ⟨Subtype.val, fun h ↦ h⟩
  let r' : T.Walk u w := r.map ι
  have hr'_no_a : a ∉ r'.support := by
    intro ha
    rw [SimpleGraph.Walk.support_map, List.mem_map] at ha
    rcases ha with ⟨t, _, rfl⟩
    exact ha_not t.2
  let q₂ : T.Walk b w := (q₁.append r').toPath.1
  have hq₂ : q₂.IsPath := (q₁.append r').toPath.2
  have hq₂_no_a : a ∉ q₂.support := by
    intro ha
    have hmem := SimpleGraph.Walk.support_toPath_subset_support (q₁.append r') ha
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hmem
    rcases hmem with h | h
    · exact hq₁_no_a h
    · exact hr'_no_a (List.mem_of_mem_tail h)
  let paw : T.Walk a w := SimpleGraph.Walk.cons hab q₂
  have hpaw : paw.IsPath := SimpleGraph.Walk.IsPath.cons hq₂ hq₂_no_a
  have heq : (hT.existsUnique_path a w).choose = paw :=
    ((hT.existsUnique_path a w).choose_spec.2 paw hpaw).symm
  change b ∈ ((hT.existsUnique_path a w).choose).support
  rw [heq, SimpleGraph.Walk.support_cons, List.mem_cons]
  exact Or.inr q₂.start_mem_support

/-- Every self-map `next : I → I` on a finite tree `T` moving along tree edges
(`∀ t, T.Adj t (next t)`) must have a `2`-cycle `next a = b ∧ next b = a`. -/
private lemma exists_two_cycle_of_isTree {I : Type*} [Finite I] [Nonempty I] {T : SimpleGraph I}
    (hT : T.IsTree) (next : I → I) (hadj : ∀ t, T.Adj t (next t)) :
    ∃ a b : I, next a = b ∧ next b = a := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨t₀⟩ := ‹Nonempty I›
  let f : ℕ → I := fun k ↦ next^[k] t₀
  have hstep : ∀ k, T.Adj (f k) (f (k + 1)) := fun k ↦ by
    simpa [f, Function.iterate_succ_apply'] using hadj (f k)
  -- Since `I` is finite, there exist `i < j` with `f i = f j`.
  have hex_rep : ∃ d : ℕ, 1 ≤ d ∧ ∃ i : ℕ, f i = f (i + d) := by
    have hnot_inj : ¬ Function.Injective f := fun hinj ↦ by
      have hle := Fintype.card_le_of_injective (fun k : Fin (Fintype.card I + 1) ↦ f k.1)
        (fun a b h ↦ Fin.ext (hinj h))
      rw [Fintype.card_fin] at hle; omega
    unfold Function.Injective at hnot_inj
    push Not at hnot_inj
    obtain ⟨a, b, hab, hne⟩ := hnot_inj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨b - a, by omega, a, by rwa [Nat.add_sub_of_le hlt.le]⟩
    · exact ⟨a - b, by omega, b, by rw [Nat.add_sub_of_le hgt.le]; exact hab.symm⟩
  set dMin := Nat.find hex_rep with hdMin_def
  have hdMin_spec : 1 ≤ dMin ∧ ∃ i : ℕ, f i = f (i + dMin) := Nat.find_spec hex_rep
  have hdMin_min : ∀ d < dMin, ¬ (1 ≤ d ∧ ∃ i : ℕ, f i = f (i + d)) :=
    fun d hd ↦ Nat.find_min hex_rep hd
  obtain ⟨hd1, i₀, hi₀⟩ := hdMin_spec
  have hd_ne1 : dMin ≠ 1 := by
    intro h1
    rw [h1] at hi₀
    exact (hstep i₀).ne hi₀
  by_cases hd2 : dMin = 2
  · refine ⟨f i₀, f (i₀ + 1), ?_, ?_⟩
    · simp [f, Function.iterate_succ_apply']
    · have : f (i₀ + 2) = f i₀ := by rw [← hd2]; exact hi₀.symm
      simpa [f, Function.iterate_succ_apply'] using this
  · exfalso
    have hd3 : 3 ≤ dMin := by omega
    -- Build walk `w k : T.Walk (f (i₀ + k)) (f (i₀ + dMin))` for `k ≤ dMin`, show `w 0` is a cycle!
    have hwalk : ∀ (m : ℕ) (k : ℕ), ∃ p : T.Walk (f k) (f (k + m)),
        p.length = m ∧ p.support = (List.range (m + 1)).map (fun r ↦ f (k + r)) := by
      intro m
      induction m with
      | zero =>
        intro k
        refine ⟨.nil, rfl, by simp⟩
      | succ m ih =>
        intro k
        obtain ⟨q, hq_len, hq_supp⟩ := ih (k + 1)
        let q' : T.Walk (f (k + 1)) (f (k + (m + 1))) :=
          q.copy rfl (by congr 1; omega)
        refine ⟨SimpleGraph.Walk.cons (hstep k) q', ?_, ?_⟩
        · simp [q', hq_len]
        · rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_copy, hq_supp]
          rw [List.range_succ_eq_map (n := m + 1), List.map_cons, List.map_map]
          simp only [Nat.add_zero]
          congr 1
          refine List.map_congr_left (fun r _ ↦ ?_)
          change f (k + 1 + r) = f (k + (r + 1))
          congr 1; omega
    obtain ⟨p, hp_len, hp_supp⟩ := hwalk dMin i₀
    let cyc : T.Walk (f i₀) (f i₀) := p.copy rfl hi₀.symm
    have hinj_seg : ∀ r₁ r₂ : ℕ, r₁ < dMin → r₂ < dMin → f (i₀ + r₁) = f (i₀ + r₂) → r₁ = r₂ := by
      intro r₁ r₂ h1 h2 hEq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hadd : i₀ + r₁ + (r₂ - r₁) = i₀ + r₂ := by omega
        exact hdMin_min (r₂ - r₁) (by omega) ⟨by omega, i₀ + r₁, by rwa [hadd]⟩
      · have hadd : i₀ + r₂ + (r₁ - r₂) = i₀ + r₁ := by omega
        exact hdMin_min (r₁ - r₂) (by omega) ⟨by omega, i₀ + r₂, by rw [hadd]; exact hEq.symm⟩
    have htail_nd : cyc.support.tail.Nodup := by
      rw [SimpleGraph.Walk.support_copy, hp_supp]
      have hr : List.range (dMin + 1) = 0 :: (List.range dMin).map (· + 1) :=
        List.range_succ_eq_map (n := dMin)
      rw [hr, List.map_cons, List.tail_cons, List.map_map,
        List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb hEq
      rw [List.mem_range] at ha hb
      change f (i₀ + (a + 1)) = f (i₀ + (b + 1)) at hEq
      by_cases ha1 : a + 1 = dMin <;> by_cases hb1 : b + 1 = dMin
      · omega
      · have h0 : f (i₀ + 0) = f (i₀ + (b + 1)) := by simpa [ha1, ← hi₀] using hEq
        have := hinj_seg 0 (b + 1) (by omega) (by omega) h0; omega
      · have h0 : f (i₀ + (a + 1)) = f (i₀ + 0) := by simpa [hb1, ← hi₀] using hEq
        have := hinj_seg (a + 1) 0 (by omega) (by omega) h0; omega
      · have := hinj_seg (a + 1) (b + 1) (by omega) (by omega) hEq; omega
    have hcyc_ne : cyc ≠ .nil := by
      intro hnil
      have : cyc.length = 0 := by rw [hnil]; rfl
      rw [SimpleGraph.Walk.length_copy] at this
      omega
    have hcyc_edges_nd : cyc.edges.Nodup := by
      -- For `dMin ≥ 3`, `cyc.edges` maps `r ∈ range dMin` to `s(f (i₀ + r), f (i₀ + r + 1))`.
      have hwalk_edges : ∀ (m : ℕ) (k : ℕ) (vEnd : I) (w : T.Walk (f k) vEnd),
          w.support = (List.range (m + 1)).map (fun r ↦ f (k + r)) →
          w.edges = (List.range m).map (fun r ↦ s(f (k + r), f (k + (r + 1)))) := by
        intro m
        induction m with
        | zero =>
          intro k vEnd w hw
          cases w with
          | nil => rfl
          | cons _ _ =>
            have := congrArg List.length hw
            simp at this
        | succ m ih =>
          intro k vEnd w hw
          cases w with
          | nil =>
            have := congrArg List.length hw
            simp at this
          | @cons _ v _ hkv w' =>
            have hv : v = f (k + 1) := by
              rw [SimpleGraph.Walk.support_cons, List.range_succ_eq_map, List.map_cons,
                List.map_map] at hw
              have htl := congrArg List.tail hw
              simp only [List.tail_cons] at htl
              cases w' with
              | nil =>
                rw [SimpleGraph.Walk.support_nil, List.range_succ_eq_map, List.map_cons] at htl
                exact (List.cons.inj htl).1
              | cons _ _ =>
                rw [SimpleGraph.Walk.support_cons, List.range_succ_eq_map, List.map_cons] at htl
                exact (List.cons.inj htl).1
            subst hv
            have hw' : w'.support = (List.range (m + 1)).map (fun r ↦ f (k + 1 + r)) := by
              rw [SimpleGraph.Walk.support_cons, List.range_succ_eq_map, List.map_cons,
                List.map_map] at hw
              have htl := congrArg List.tail hw
              simp only [List.tail_cons] at htl
              rw [htl]
              refine List.map_congr_left (fun r _ ↦ ?_)
              change f (k + (r + 1)) = f (k + 1 + r)
              congr 1; omega
            have hce := ih (k + 1) vEnd w' hw'
            rw [SimpleGraph.Walk.edges_cons, hce, List.range_succ_eq_map, List.map_cons,
              List.map_map]
            simp only [Nat.add_zero]
            congr 1
            refine List.map_congr_left (fun r _ ↦ ?_)
            change s(f (k + 1 + r), f (k + 1 + (r + 1))) = s(f (k + (r + 1)), f (k + (r + 1 + 1)))
            congr 1 <;> congr 1 <;> omega
      rw [SimpleGraph.Walk.edges_copy, hwalk_edges dMin i₀ (f (i₀ + dMin)) p hp_supp,
        List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb hEq
      rw [List.mem_range] at ha hb
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hinj_seg a b ha hb h1
      · exfalso
        have ha1 : a + 1 = dMin ∨ a + 1 < dMin := by omega
        have hb1 : b + 1 = dMin ∨ b + 1 < dMin := by omega
        rcases ha1 with ha1 | ha1 <;> rcases hb1 with hb1 | hb1
        · have h0 : f (i₀ + a) = f (i₀ + 0) := by simpa [hb1, ← hi₀] using h1
          have := hinj_seg a 0 ha (by omega) h0
          omega
        · have hb0 : b = 0 := by
            have h' : f (i₀ + 0) = f (i₀ + b) := by simpa [ha1, ← hi₀] using h2
            exact (hinj_seg 0 b (by omega) hb h').symm
          have ha_eq : a = 1 := by
            subst hb0; exact hinj_seg a 1 ha (by omega) h1
          omega
        · have ha0 : a = 0 := by
            have h' : f (i₀ + a) = f (i₀ + 0) := by simpa [hb1, ← hi₀] using h1
            exact hinj_seg a 0 ha (by omega) h'
          have hb_eq : b = 1 := by
            subst ha0; exact (hinj_seg 1 b (by omega) hb h2).symm
          omega
        · have e1 := hinj_seg a (b + 1) ha hb1 h1
          have e2 := hinj_seg (a + 1) b ha1 hb h2
          omega
    exact hT.isAcyclic cyc ⟨⟨⟨hcyc_edges_nd⟩, hcyc_ne⟩, htail_nd⟩

/-- Every finite tree decomposition `(T, X)` of a finite graph `G` has a bag `t*` whose removal
leaves every connected component of `G - X t*` with at most `|V| / 2` vertices. -/
private lemma exists_half_balanced_bag {V I : Type*} [Finite V] [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} (hTD : G.IsTreeDecomposition T X) :
    ∃ t : I, ∀ C : (G.induce (X t)ᶜ).ConnectedComponent, 2 * C.supp.ncard ≤ Nat.card V := by
  classical
  by_contra hall
  push Not at hall
  have hT : T.IsTree := hTD.isTree
  have _ : Nonempty I := hT.connected.nonempty
  let compOf : ∀ t : I, (G.induce (X t)ᶜ).ConnectedComponent := fun t ↦ (hall t).choose
  have hcomp_gt : ∀ t : I, Nat.card V < 2 * (compOf t).supp.ncard := fun t ↦ (hall t).choose_spec
  let S : I → Set V := fun t ↦ Subtype.val '' (compOf t).supp
  have hS_card : ∀ t : I, Nat.card V < 2 * (S t).ncard := fun t ↦ by
    rw [Set.ncard_image_of_injective _ Subtype.val_injective]; exact hcomp_gt t
  have hS_ne : ∀ t : I, (S t).Nonempty := fun t ↦ by
    have hpos : 0 < (S t).ncard := by have := hS_card t; omega
    exact (Set.ncard_pos (Set.toFinite _)).mp hpos
  have hS_conn : ∀ t : I, (G.induce (S t)).Connected := fun t ↦ by
    have hc := (SimpleGraph.ConnectedComponent.maximal_connected_induce_supp (compOf t)).prop
    let e : ((G.induce (X t)ᶜ).induce (compOf t).supp) ≃g (G.induce (S t)) :=
      { toFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦
          ⟨⟨y.1, by rcases y.2 with ⟨z, _, hzy⟩; exact hzy ▸ z.2⟩,
            by
              rcases y.2 with ⟨z, hz, hzy⟩
              have heq : (⟨y.1, hzy ▸ z.2⟩ : ((X t)ᶜ : Set V)) = z := Subtype.ext hzy.symm
              rw [heq]; exact hz⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_rel_iff' := Iff.rfl }
    rw [SimpleGraph.connected_iff]
    refine ⟨fun a b ↦ ?_, ⟨e hc.nonempty.some⟩⟩
    obtain ⟨p⟩ := hc (e.symm a) (e.symm b)
    exact ⟨(p.map e.toHom).copy (e.apply_symm_apply a) (e.apply_symm_apply b)⟩
  have hS_disj : ∀ t : I, Disjoint (X t) (S t) := fun t ↦ by
    rw [Set.disjoint_left]
    rintro v hvX ⟨x, _, rfl⟩
    exact x.2 hvX
  -- For each bag `t`, `F t = bagFiber X (S t)` is nonempty, connected in `T`, and `t ∉ F t`.
  let F : I → Set I := fun t ↦ bagFiber X (S t)
  have hF_ne : ∀ t, (F t).Nonempty := fun t ↦ hTD.bagFiber_nonempty (hS_ne t)
  have hF_conn : ∀ t, (T.induce (F t)).Preconnected := fun t ↦
    hTD.preconnected_bagFiber (hS_conn t).preconnected
  have ht_notF : ∀ t, t ∉ F t := fun t ⟨v, hvX, hvS⟩ ↦ Set.disjoint_left.mp (hS_disj t) hvX hvS
  -- Define `next t` as the first step from `t` along the unique tree path to a chosen `u ∈ F t`.
  have hnext_ex : ∀ t : I, ∃ b : I, ∃ hab : T.Adj t b, F t ⊆ treeSide hT hab := by
    intro t
    obtain ⟨u, huF⟩ := hF_ne t
    have htu : t ≠ u := fun hEq ↦ ht_notF t (hEq ▸ huF)
    let p := (hT.existsUnique_path t u).choose
    cases hp : p with
    | nil => exact (htu rfl).elim
    | @cons _ b _ htb q =>
      have hu_side : u ∈ treeSide hT htb := by
        change b ∈ p.support
        rw [hp, SimpleGraph.Walk.support_cons, List.mem_cons]
        exact Or.inr q.start_mem_support
      exact ⟨b, htb, treeSide_subset_of_connected hT htb (hF_conn t) (ht_notF t) huF hu_side⟩
  let next : I → I := fun t ↦ (hnext_ex t).choose
  have hnext_adj : ∀ t, T.Adj t (next t) := fun t ↦ (hnext_ex t).choose_spec.choose
  have hnext_sub : ∀ t, F t ⊆ treeSide hT (hnext_adj t) :=
    fun t ↦ (hnext_ex t).choose_spec.choose_spec
  obtain ⟨a, b, hab_eq, hba_eq⟩ := exists_two_cycle_of_isTree hT next hnext_adj
  have hab : T.Adj a b := hab_eq ▸ hnext_adj a
  have hFa : F a ⊆ treeSide hT hab := by
    have h1 := hnext_sub a
    subst hab_eq
    exact h1
  have hFb : F b ⊆ treeSide hT hab.symm := by
    have h1 := hnext_sub b
    intro w hw
    have hw' := h1 hw
    change next b ∈ ((hT.existsUnique_path b w).choose).support at hw'
    change a ∈ ((hT.existsUnique_path b w).choose).support
    rwa [hba_eq] at hw'
  have hSa_Sb_disj : Disjoint (S a) (S b) := by
    rw [Set.disjoint_left]
    intro v hva hvb
    obtain ⟨t, hvt⟩ := hTD.exists_mem_of_vertex v
    have hta : t ∈ F a := ⟨v, hvt, hva⟩
    have htb : t ∈ F b := ⟨v, hvt, hvb⟩
    exact Set.disjoint_left.mp (treeSide_disjoint_symm hT hab) (hFa hta) (hFb htb)
  have hsum_le : (S a).ncard + (S b).ncard ≤ Nat.card V := by
    rw [← Set.ncard_union_eq hSa_Sb_disj (Set.toFinite _) (Set.toFinite _)]
    simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  have ha_gt := hS_card a
  have hb_gt := hS_card b
  omega

/-- **Repaired Treewidth Separator Theorem (`thm:tw-separator`, `main.tex:667-670`)**: every finite
graph with `G.HasTreewidthLe k` admits a `(2/3)`-separator of size at most `k + 1`. -/
theorem exists_alphaSeparator_of_hasTreewidthLe {V : Type*} [Finite V] {G : SimpleGraph V}
    {k : ℕ} (hG : G.HasTreewidthLe k) :
    ∃ S : Set V, IsAlphaSeparator G (2 / 3) S ∧ S.ncard ≤ k + 1 := by
  obtain ⟨m, T, X, hTD, hwidth⟩ := SimpleGraph.hasTreewidthLe_iff.mp hG
  obtain ⟨t, ht⟩ := exists_half_balanced_bag hTD
  exact ⟨X t, isAlphaSeparator_two_thirds_of_half_components_le ht, (hwidth t).2⟩

/-- Every finite graph `G` admits a `(2/3)`-separator of size at most `G.treewidth + 1`. -/
theorem exists_alphaSeparator_of_treewidth {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ S : Set V, IsAlphaSeparator G (2 / 3) S ∧ S.ncard ≤ G.treewidth + 1 :=
  exists_alphaSeparator_of_hasTreewidthLe G.hasTreewidthLe_treewidth

/-- Every finite graph of constant treewidth at most `k` is
`(2/3, fun _ ↦ k + 1)`-balanced-separable (repaired `main.tex:670`). -/
theorem isAlphaBalancedSeparable_of_treewidth_const {V : Type*} [Finite V] {G : SimpleGraph V}
    {k : ℕ} (hG : G.treewidth ≤ k) :
    IsAlphaBalancedSeparable G (2 / 3) (fun _ ↦ k + 1) :=
  isAlphaBalancedSeparable_of_forall fun X ↦ by
    have htw : (G.induce X).treewidth ≤ k :=
      (SimpleGraph.IsMinor.of_injective_of_adj
        Subtype.val_injective (fun _ _ h ↦ h)).treewidth_le.trans hG
    exact exists_alphaSeparator_of_hasTreewidthLe (SimpleGraph.treewidth_le_iff.mp htw)

/-- **Repaired `thm:tw-separator` (`main.tex:667-669`)**: if `𝒞` is a hereditary graph class whose
finite members satisfy `G.treewidth ≤ s (Nat.card V)` for a function `s : ℕ → ℕ`, then the class
of finite members of `𝒞` is `(2/3, fun n ↦ s n + 1)`-balanced-separable. -/
theorem isClassAlphaBalancedSeparable_treewidth {𝒞 : ∀ {X : Type}, SimpleGraph X → Prop}
    {s : ℕ → ℕ} (hher : IsHereditaryClass 𝒞)
    (htw : ∀ (X : Type) [Finite X] (G : SimpleGraph X), 𝒞 G → G.treewidth ≤ s (Nat.card X)) :
    IsClassAlphaBalancedSeparable (fun {X : Type} (G : SimpleGraph X) ↦ Finite X ∧ 𝒞 G)
      (2 / 3) (fun n ↦ s n + 1) :=
  isClassAlphaBalancedSeparable_of_hereditary
    (isHereditaryClass_of_forall fun G ⟨_, hG⟩ U ↦ ⟨inferInstance, hher.induce G hG U⟩)
    fun G ⟨_, hG⟩ ↦
      exists_alphaSeparator_of_hasTreewidthLe (SimpleGraph.treewidth_le_iff.mp (htw _ G hG))

/-! #### Refutations of the Literal Bound `s` in `thm:tw-separator` (`main.tex:667-670`) -/

/-- **Counterexample refutation (`k = 0`) of literal `thm:tw-separator` (`main.tex:667-670`)**: the
`1`-vertex graph `⊥ : SimpleGraph (Fin 1)` has treewidth `0` (and every induced subgraph has
treewidth `0`), yet it is NOT `(2/3, fun _ ↦ 0)`-balanced-separable. -/
theorem not_tw_separator_literal_zero :
    (⊥ : SimpleGraph (Fin 1)).treewidth = 0 ∧
      ¬ IsAlphaBalancedSeparable (⊥ : SimpleGraph (Fin 1)) (2 / 3) (fun _ ↦ 0) := by
  refine ⟨SimpleGraph.treewidth_bot, fun hsep ↦ ?_⟩
  have h1 := hsep.one_le_s_one (by norm_num)
  omega

/-- Vertex type of our `28`-vertex `3`-tree counterexample to literal `thm:tw-separator`
(`k = 3`, `1 ≤ s 1`): a central `K_4` core `Fin 4` together with `6` degree-`3` leaves attached
to each of the `4` triangles of `K_4`. -/
abbrev TwCounterV : Type := Fin 4 ⊕ (Fin 4 × Fin 6)

/-- A `28`-vertex `3`-tree (`Fin 4 ⊕ (Fin 4 × Fin 6)`) of treewidth `≤ 3` that admits no
`(2/3)`-separator of size `≤ 3`. -/
def twSeparatorCounterexample : SimpleGraph TwCounterV where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inl i, Sum.inr (a, _) => i ≠ a
    | Sum.inr (a, _), Sum.inl j => j ≠ a
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | inl i => exact h rfl
    | inr p => exact h⟩

/-- `twSeparatorCounterexample` has treewidth at most `3` (witnessed by a star tree decomposition
whose root bag is the central `K_4` and whose `24` leaf bags have size `4`). -/
theorem twSeparatorCounterexample_treewidth_le : twSeparatorCounterexample.treewidth ≤ 3 := by
  rw [SimpleGraph.treewidth_le_iff]
  let I := Option (Fin 4 × Fin 6)
  let T : SimpleGraph I :=
    { Adj := fun a b ↦ (a = none ∧ b.isSome) ∨ (b = none ∧ a.isSome)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun a h ↦ by cases a <;> simp at h⟩ }
  let X : I → Set TwCounterV
    | none => Set.range Sum.inl
    | some (a, j) => {Sum.inl i | i ≠ a} ∪ {Sum.inr (a, j)}
  have hT_conn : T.Connected := by
    rw [SimpleGraph.connected_iff]
    refine ⟨?_, ⟨none⟩⟩
    have hto : ∀ x : I, T.Reachable none x := by
      rintro (_ | p)
      · exact SimpleGraph.Reachable.refl none
      · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, rfl⟩)
    exact fun x y ↦ (hto x).symm.trans (hto y)
  have hT_acyc : T.IsAcyclic := by
    intro a c hc
    have h3 : 3 ≤ c.length := hc.three_le_length
    -- Rotate `c` to start at `none` (every edge of `T` is incident to `none`), then its `2`-nd
    -- vertex is `some p` whose ONLY neighbor in `T` is `none`, impossible in a cycle of length ≥ 3!
    have hnone_mem : none ∈ c.support := by
      cases hce : c with
      | nil => exact (hc.ne_nil hce).elim
      | @cons _ b _ hab _ =>
        rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact SimpleGraph.Walk.start_mem_support _
        · rw [SimpleGraph.Walk.support_cons, List.mem_cons]
          exact Or.inr (SimpleGraph.Walk.start_mem_support _)
    let c' := c.rotate none hnone_mem
    have hc' : c'.IsCycle := (SimpleGraph.Walk.isCycle_rotate hnone_mem).mpr hc
    have h3' : 3 ≤ c'.length := hc'.three_le_length
    cases h1 : c' with
    | nil => rw [h1] at h3'; simp at h3'
    | @cons _ b _ hnb rest =>
      have hb_some : b.isSome := by
        rcases hnb with ⟨_, h⟩ | ⟨_, h⟩
        · exact h
        · simp at h
      cases h2 : rest with
      | nil => rw [h1, h2] at h3'; simp at h3'
      | @cons _ d _ hbd rest2 =>
        have hd_none : d = none := by
          rcases hbd with ⟨h, _⟩ | ⟨h, _⟩
          · rw [h] at hb_some; simp at hb_some
          · exact h
        subst hd_none
        have hnd :
            (SimpleGraph.Walk.cons hnb (SimpleGraph.Walk.cons hbd rest2)).support.tail.Nodup :=
          (h1.trans (congrArg _ h2)) ▸ hc'.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons] at hnd
        cases hrest2 : rest2 with
        | nil => rw [h1, h2, hrest2] at h3'; simp at h3'
        | cons _ _ =>
          rw [hrest2, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.2.1 (SimpleGraph.Walk.end_mem_support _)
  have hTD : twSeparatorCounterexample.IsTreeDecomposition T X := by
    rw [SimpleGraph.isTreeDecomposition_iff]
    refine ⟨⟨hT_conn, hT_acyc⟩, ?_, ?_, ?_⟩
    · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      cases v with
      | inl i => exact ⟨none, ⟨i, rfl⟩⟩
      | inr p => exact ⟨some p, Or.inr rfl⟩
    · rintro u v hadj
      cases u with
      | inl i =>
        cases v with
        | inl j => exact ⟨none, ⟨i, rfl⟩, ⟨j, rfl⟩⟩
        | inr p => exact ⟨some p, Or.inl ⟨i, hadj, rfl⟩, Or.inr rfl⟩
      | inr p =>
        cases v with
        | inl j => exact ⟨some p, Or.inr rfl, Or.inl ⟨j, hadj, rfl⟩⟩
        | inr q => exact hadj.elim
    · intro v
      cases v with
      | inl i =>
        intro x y
        have hnone : none ∈ {t : I | Sum.inl i ∈ X t} := ⟨i, rfl⟩
        have hto : ∀ z : {t : I | Sum.inl i ∈ X t},
            (T.induce {t : I | Sum.inl i ∈ X t}).Reachable ⟨none, hnone⟩ z := by
          rintro ⟨_ | p, hz⟩
          · exact SimpleGraph.Reachable.refl _
          · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, rfl⟩)
        exact (hto x).symm.trans (hto y)
      | inr p =>
        intro x y
        have heq : ∀ z : {t : I | Sum.inr p ∈ X t}, z.1 = some p := by
          rintro ⟨_ | q, hz⟩
          · rcases hz with ⟨_, h⟩; cases h
          · rcases hz with ⟨_, _, h⟩ | h
            · cases h
            · rw [Set.mem_singleton_iff, Sum.inr.injEq] at h
              exact congrArg some h.symm
        have : x = y := Subtype.ext ((heq x).trans (heq y).symm)
        rw [this]
  refine SimpleGraph.HasTreewidthLe.of_finite ⟨hTD, fun t ↦ ⟨Set.toFinite _, ?_⟩⟩
  cases t with
  | none =>
    change (Set.range (Sum.inl : Fin 4 → TwCounterV)).ncard ≤ 4
    rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]
  | some p =>
    rcases p with ⟨a, j⟩
    change ({Sum.inl i | i ≠ a} ∪ {Sum.inr (a, j)} : Set TwCounterV).ncard ≤ 4
    have h1 : ({Sum.inl i | i ≠ a} : Set TwCounterV) =
        Sum.inl '' ({i : Fin 4 | i ≠ a} : Set (Fin 4)) := by ext x; simp
    have h2 : ({i : Fin 4 | i ≠ a} : Set (Fin 4)).ncard = 3 := by
      have heq : ({i : Fin 4 | i ≠ a} : Set (Fin 4)) = ({a} : Set (Fin 4))ᶜ := by ext i; simp
      rw [heq, Set.ncard_compl, Set.ncard_singleton, Nat.card_fin]
    refine (Set.ncard_union_le _ _).trans ?_
    rw [h1, Set.ncard_image_of_injective _ Sum.inl_injective, h2, Set.ncard_singleton]

/-- Every induced subgraph of `twSeparatorCounterexample` also has treewidth at most `3`. -/
theorem twSeparatorCounterexample_hereditary_treewidth (U : Set TwCounterV) :
    (twSeparatorCounterexample.induce U).treewidth ≤ 3 :=
  (SimpleGraph.IsMinor.of_injective_of_adj Subtype.val_injective (fun _ _ h ↦ h)).treewidth_le.trans
    twSeparatorCounterexample_treewidth_le

/-- **Counterexample refutation (`k = 3`, nontrivial `28`-vertex `3`-tree) of literal
`thm:tw-separator` (`main.tex:667-670`)**: `twSeparatorCounterexample` has hereditary
treewidth `≤ 3`, yet admits NO `(2/3)`-separator of size `≤ 3`, so it is NOT
`(2/3, fun _ ↦ 3)`-balanced-separable and the hereditary class of finite graphs of treewidth `≤ 3`
is NOT `(2/3, fun _ ↦ 3)`-balanced-separable. -/
theorem not_tw_separator_literal :
    ¬ (∃ S : Set TwCounterV, IsAlphaSeparator twSeparatorCounterexample (2 / 3) S ∧ S.ncard ≤ 3) ∧
      ¬ IsAlphaBalancedSeparable twSeparatorCounterexample (2 / 3) (fun _ ↦ 3) ∧
      ¬ IsClassAlphaBalancedSeparable
        (fun {X : Type} (G : SimpleGraph X) ↦ ∃ _ : Finite X, G.treewidth ≤ 3)
        (2 / 3) (fun _ ↦ 3) := by
  classical
  have hno : ¬ ∃ S : Set TwCounterV,
      IsAlphaSeparator twSeparatorCounterexample (2 / 3) S ∧ S.ncard ≤ 3 := by
    rintro ⟨S, hS, hScard⟩
    obtain ⟨V₁, V₂, ⟨hdisj, hunion, hno_edge⟩, hV1, hV2⟩ := hS.exists_partition
    have hcardV : Nat.card TwCounterV = 28 := by
      rw [Nat.card_eq_fintype_card]; decide
    rw [hcardV] at hV1 hV2
    have hV1_nat : V₁.ncard ≤ 18 := by
      have : (V₁.ncard : ℝ) < 19 := by linarith
      have : V₁.ncard < 19 := by exact_mod_cast this
      omega
    have hV2_nat : V₂.ncard ≤ 18 := by
      have : (V₂.ncard : ℝ) < 19 := by linarith
      have : V₂.ncard < 19 := by exact_mod_cast this
      omega
    -- Some core vertex `Sum.inl c` lies outside `S`.
    have hex_core : ∃ c : Fin 4, Sum.inl c ∉ S := by
      by_contra hall
      push Not at hall
      have hsub : Set.range (Sum.inl : Fin 4 → TwCounterV) ⊆ S := by
        rintro _ ⟨c, rfl⟩; exact hall c
      have h4 : 4 ≤ S.ncard := by
        have := Set.ncard_le_ncard hsub (Set.toFinite _)
        rwa [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin] at this
      omega
    obtain ⟨c, hc_notS⟩ := hex_core
    have hcore_side : ∀ (W₁ W₂ : Set TwCounterV),
        W₁ ∪ W₂ = Sᶜ → (∀ ⦃u v⦄, u ∈ W₁ → v ∈ W₂ → ¬ twSeparatorCounterexample.Adj u v) →
        Sum.inl c ∈ W₁ → W₁.ncard ≤ 18 → False := by
      intro W₁ W₂ hW_u hW_no hcW₁ hW₁_le
      -- Every other core vertex outside `S` is adjacent to `Sum.inl c ∈ W₁`, hence lies in `W₁`.
      have hall_core : ∀ i : Fin 4, Sum.inl i ∉ S → Sum.inl i ∈ W₁ := by
        intro i hiS
        by_cases hic : i = c
        · exact hic ▸ hcW₁
        · have hm : Sum.inl i ∈ W₁ ∪ W₂ := by rw [hW_u]; exact hiS
          exact hm.resolve_right fun hiW₂ ↦ hW_no hcW₁ hiW₂ (Ne.symm hic)
      -- Every leaf `Sum.inr (a, j) ∉ S` with `a ≠ c` is adjacent to `Sum.inl c ∈ W₁`, so in `W₁`.
      have hleaf_ne_c : ∀ (a : Fin 4) (j : Fin 6), a ≠ c → Sum.inr (a, j) ∉ S →
          Sum.inr (a, j) ∈ W₁ := by
        intro a j hac hnotS
        have hm : Sum.inr (a, j) ∈ W₁ ∪ W₂ := by rw [hW_u]; exact hnotS
        exact hm.resolve_right fun hW₂ ↦ hW_no hcW₁ hW₂ (Ne.symm hac)
      -- Split on whether `S = {Sum.inl i | i ≠ c}` or not!
      by_cases hS_eq : S = Sum.inl '' ({i : Fin 4 | i ≠ c} : Set (Fin 4))
      · -- No leaf is in `S`, so `Sum.inl c` and all `18` leaves `(a, j)` (`a ≠ c`) lie in `W₁`.
        let Tset : Set TwCounterV :=
          {Sum.inl c} ∪ (fun p : {a : Fin 4 // a ≠ c} × Fin 6 ↦ Sum.inr (p.1.1, p.2)) '' Set.univ
        have hTsub : Tset ⊆ W₁ := by
          rintro x (rfl | ⟨⟨⟨a, ha⟩, j⟩, _, rfl⟩)
          · exact hcW₁
          · refine hleaf_ne_c a j ha ?_
            rw [hS_eq]; rintro ⟨_, _, h⟩; cases h
        have hdisj_T : Disjoint ({Sum.inl c} : Set TwCounterV)
            ((fun p : {a : Fin 4 // a ≠ c} × Fin 6 ↦ Sum.inr (p.1.1, p.2)) '' Set.univ) := by
          rw [Set.disjoint_singleton_left]; rintro ⟨_, _, h⟩; cases h
        have hinj : Function.Injective
            (fun p : {a : Fin 4 // a ≠ c} × Fin 6 ↦ (Sum.inr (p.1.1, p.2) : TwCounterV)) := by
          rintro ⟨⟨a₁, _⟩, j₁⟩ ⟨⟨a₂, _⟩, j₂⟩ h
          injection h with h'; injection h' with ha hj
          exact Prod.ext (Subtype.ext ha) hj
        have hTcard : Tset.ncard = 19 := by
          rw [Set.ncard_union_eq hdisj_T (Set.toFinite _) (Set.toFinite _), Set.ncard_singleton,
            Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_prod, Nat.card_fin]
          have h3 : Nat.card {a : Fin 4 // a ≠ c} = 3 := by
            change Nat.card ({a : Fin 4 | a ≠ c} : Set (Fin 4)) = 3
            rw [Nat.card_coe_set_eq]
            have : ({a : Fin 4 | a ≠ c} : Set (Fin 4)) = ({c} : Set (Fin 4))ᶜ := by ext; simp
            rw [this, Set.ncard_compl, Set.ncard_singleton, Nat.card_fin]
          rw [h3]
        have hle := Set.ncard_le_ncard hTsub (Set.toFinite _)
        omega
      · -- Otherwise SOME `c' ≠ c` ALSO has `Sum.inl c' ∉ S`, so EVERY leaf outside `S` is adjacent
        -- to either `Sum.inl c` or `Sum.inl c'` in `W₁`, hence ALL of `Sᶜ` lies in `W₁`!
        have hex_c' : ∃ c' : Fin 4, c' ≠ c ∧ Sum.inl c' ∉ S := by
          by_contra hall'
          push Not at hall'
          apply hS_eq
          have hsub : Sum.inl '' ({i : Fin 4 | i ≠ c} : Set (Fin 4)) ⊆ S := by
            rintro _ ⟨i, hi, rfl⟩; exact hall' i hi
          have h3 :
              ((Sum.inl : Fin 4 → TwCounterV) '' ({i : Fin 4 | i ≠ c} : Set (Fin 4))).ncard =
                3 := by
            rw [Set.ncard_image_of_injective _ Sum.inl_injective]
            have : ({i : Fin 4 | i ≠ c} : Set (Fin 4)) = ({c} : Set (Fin 4))ᶜ := by ext; simp
            rw [this, Set.ncard_compl, Set.ncard_singleton, Nat.card_fin]
          exact (Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)).symm
        obtain ⟨c', hc'c, hc'_notS⟩ := hex_c'
        have hc'W₁ : Sum.inl c' ∈ W₁ := hall_core c' hc'_notS
        have hSc_sub : Sᶜ ⊆ W₁ := by
          intro v hvS
          cases v with
          | inl i => exact hall_core i hvS
          | inr p =>
            rcases p with ⟨a, j⟩
            by_cases hac : a = c
            · have hm : Sum.inr (a, j) ∈ W₁ ∪ W₂ := by rw [hW_u]; exact hvS
              exact hm.resolve_right fun hW₂ ↦ hW_no hc'W₁ hW₂ (hac ▸ hc'c)
            · exact hleaf_ne_c a j hac hvS
        have hSc_card : 25 ≤ Sᶜ.ncard := by
          have := Set.ncard_add_ncard_compl S
          rw [hcardV] at this
          omega
        have hle := Set.ncard_le_ncard hSc_sub (Set.toFinite _)
        omega
    have hc_u : Sum.inl c ∈ V₁ ∪ V₂ := by rw [hunion]; exact hc_notS
    rcases hc_u with hc1 | hc2
    · exact hcore_side V₁ V₂ hunion hno_edge hc1 hV1_nat
    · exact hcore_side V₂ V₁ (by rw [Set.union_comm, hunion])
        (fun u v hu hv hadj ↦ hno_edge hv hu hadj.symm) hc2 hV2_nat
  refine ⟨hno, fun hbal ↦ hno hbal.exists_alphaSeparator, fun hcls ↦ ?_⟩
  exact hno (hcls.apply twSeparatorCounterexample
    ⟨inferInstance, twSeparatorCounterexample_treewidth_le⟩).exists_alphaSeparator

end TreewidthSeparator

end Papers.arxiv_2608_04583
