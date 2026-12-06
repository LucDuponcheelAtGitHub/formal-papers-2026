module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia, "Curvature-Distortion Numbers of
   Graphs: Nonnegative Lin--Lu--Yau Curvature", arXiv:2609.12125,
   https://arxiv.org/abs/2609.12125. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12125.Suppression
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Canonical 2-Suppression, Theorem 1.4, and Example 4.4

Formalizes canonical degree-two suppression on finite trees, Theorem 1.4, and Example 4.4 of
Qing Xia, *Curvature-Distortion Numbers of Graphs: Nonnegative
Lin--Lu--Yau Curvature* (`arXiv:2609.12125`), under standard Lean axioms:

* **Canonical 2-suppression (`twoSuppression`)**: for a finite graph `T` on `V`, `twoSuppression T`
  has vertex type `{u : V // T.degree u ≠ 2}` and joins `u ≠ v` iff there exists a path
  `p : T.Walk u.1 v.1` whose internal vertices all have degree `2` in `T`.
* **One-step suppression invariance (`twoSuppressionSuppressVertexIso`)**: suppressing a single
  degree-2 vertex `v` with neighbors `x ≠ y` in a finite tree `T` preserves `twoSuppression` up to
  graph isomorphism `twoSuppression (suppressVertex T v x y) ≃g twoSuppression T`.
* **Theorem 1.4**: for every
  finite tree `T`, `twoSuppression T` is a tree (`twoSuppression_isTree`), preserves all remaining
  vertex degrees (`twoSuppression_degree`), has no degree-2 vertices
  (`twoSuppression_degree_ne_two`), preserves the number of branch vertices
  (`card_branchVertexFinset_twoSuppression`), and satisfies `DN_LLY(\overline{T}) ≤ DN_LLY(T)`
  (`llyDistortion_twoSuppression_le`).
* **Example 4.4**: every finite star graph has `DN_LLY = 1`
  (`llyDistortion_starGraph`), `twoSuppression (doubleStar 2 1)` is isomorphic to
  `starGraph (none : Option (Fin 3))` (`twoSuppression_doubleStar_two_one_iso`), and therefore
  `DN_LLY(\overline{ST_{2,1}}) = 1 < √2 = DN_LLY(ST_{2,1})`.

## Source correspondence

Corresponds to Section 1 and
Section 4.3 of `arXiv:2609.12125`:

* `twoSuppression`, `twoSuppression_def`, `twoSuppression_adj`,
  `instDecidableRelTwoSuppressionAdj`, `twoSuppressionSuppressVertexIso`.
* `\label{thm:suppression-intro}`, `\label{eq:branch-preserved}`: `twoSuppression_isTree`,
  `twoSuppression_degree`, `twoSuppression_degree_ne_two`,
  `card_branchVertexFinset_twoSuppression`, `llyDistortion_twoSuppression_le`.
* `\label{ex:strict-suppression}`: `llyDistortion_starGraph`,
  `twoSuppression_doubleStar_two_one_iso`, `llyDistortion_doubleStar_two_one`,
  `llyDistortion_twoSuppression_doubleStar_two_one`,
  `llyDistortion_twoSuppression_doubleStar_two_one_lt`.

## Formalization Notes

None.
-/

public section

open SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2609_12125

/-! ### 1. Canonical 2-Suppression -/

section CanonicalTwoSuppression

variable {V : Type*}

/-- Canonical 2-suppression `\overline{T}` of a finite graph `T`: vertex type
`{u : V // T.degree u ≠ 2}`, with `u ≠ v` adjacent iff there is a path `p : T.Walk u.1 v.1` whose
internal vertices all have degree `2` in `T`. -/
def twoSuppression (T : SimpleGraph V) [Fintype V] [DecidableRel T.Adj] :
    SimpleGraph {u : V // T.degree u ≠ 2} where
  Adj u v := u ≠ v ∧ ∃ p : T.Walk u.1 v.1, p.IsPath ∧
    ∀ z ∈ p.support, z ≠ u.1 → z ≠ v.1 → T.degree z = 2
  symm := ⟨fun _ _ ⟨hne, p, hp, hdeg⟩ ↦ ⟨hne.symm, p.reverse, hp.reverse, fun z hz hzv hzu ↦
    hdeg z (by rw [Walk.support_reverse, List.mem_reverse] at hz; exact hz) hzu hzv⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

lemma twoSuppression_def (T : SimpleGraph V) [Fintype V] [DecidableRel T.Adj] :
    (twoSuppression T).Adj = fun u v ↦ u ≠ v ∧ ∃ p : T.Walk u.1 v.1, p.IsPath ∧
      ∀ z ∈ p.support, z ≠ u.1 → z ≠ v.1 → T.degree z = 2 := by
  rfl

@[simp, grind =] lemma twoSuppression_adj (T : SimpleGraph V) [Fintype V]
    [DecidableRel T.Adj] (u v : {w : V // T.degree w ≠ 2}) :
    (twoSuppression T).Adj u v ↔ u ≠ v ∧ ∃ p : T.Walk u.1 v.1, p.IsPath ∧
      ∀ z ∈ p.support, z ≠ u.1 → z ≠ v.1 → T.degree z = 2 := by
  rfl

/-- Decidable adjacency on `twoSuppression T` via classical decidability. -/
noncomputable instance instDecidableRelTwoSuppressionAdj (T : SimpleGraph V) [Fintype V]
    [DecidableRel T.Adj] : DecidableRel (twoSuppression T).Adj :=
  Classical.decRel _

end CanonicalTwoSuppression

/-! ### 2. One-Step Suppression Invariance -/

section OneStepInvariance

variable {V : Type*}

private lemma adj_left_of_neighborFinset_pair {T : SimpleGraph V} [T.LocallyFinite]
    [DecidableEq V] {v x y : V} (hN : T.neighborFinset v = {x, y}) : T.Adj v x := by
  have hx : x ∈ T.neighborFinset v := by rw [hN]; simp
  exact (T.mem_neighborFinset v x).1 hx

private lemma adj_right_of_neighborFinset_pair {T : SimpleGraph V} [T.LocallyFinite]
    [DecidableEq V] {v x y : V} (hN : T.neighborFinset v = {x, y}) : T.Adj v y := by
  have hy : y ∈ T.neighborFinset v := by rw [hN]; simp
  exact (T.mem_neighborFinset v y).1 hy

private lemma eq_pair_or_swap_of_adj_of_neighborFinset {T : SimpleGraph V} [T.LocallyFinite]
    [DecidableEq V] {v x y c d : V} (hN : T.neighborFinset v = {x, y})
    (hvc : T.Adj v c) (hvd : T.Adj v d) (hcd : c ≠ d) :
    (c = x ∧ d = y) ∨ (c = y ∧ d = x) := by
  have hmem : ∀ {w : V}, T.Adj v w → w = x ∨ w = y := by
    intro w hw
    have : w ∈ T.neighborFinset v := (T.mem_neighborFinset v w).2 hw
    rwa [hN, Finset.mem_insert, Finset.mem_singleton] at this
  rcases hmem hvc with rfl | rfl <;> rcases hmem hvd with rfl | rfl
  · exact False.elim (hcd rfl)
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact False.elim (hcd rfl)

private def liftWalkToSuppress (T : SimpleGraph V) (v x y : V) :
    ∀ {a b : V} (p : T.Walk a b) (ha : a ≠ v) (hb : b ≠ v), (∀ z ∈ p.support, z ≠ v) →
      (suppressVertex T v x y).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons hadj q, ha, hb, hnv =>
    have hm : _ ≠ v := hnv _ (by simp)
    have hne : (⟨_, ha⟩ : {w : V // w ≠ v}) ≠ ⟨_, hm⟩ := fun h ↦ hadj.ne (congrArg Subtype.val h)
    Walk.cons ((suppressVertex_adj T v x y _ _).2 ⟨hne, Or.inl hadj⟩)
      (liftWalkToSuppress T v x y q hm hb fun z hz ↦ hnv z (by simp [hz]))

private lemma support_liftWalkToSuppress (T : SimpleGraph V) (v x y : V) :
    ∀ {a b : V} (p : T.Walk a b) (ha : a ≠ v) (hb : b ≠ v) (hnv : ∀ z ∈ p.support, z ≠ v),
      (liftWalkToSuppress T v x y p ha hb hnv).support.map Subtype.val = p.support := by
  intro a b p
  induction p with
  | nil => intro ha hb _; rfl
  | @cons a m b hadj q ih =>
    intro ha hb hnv
    rw [liftWalkToSuppress, Walk.support_cons, List.map_cons, Walk.support_cons]
    congr 1
    exact ih (hnv _ (by simp)) hb _

private lemma isPath_liftWalkToSuppress {T : SimpleGraph V} {v x y : V} {a b : V}
    {p : T.Walk a b} (ha : a ≠ v) (hb : b ≠ v) (hnv : ∀ z ∈ p.support, z ≠ v)
    (hp : p.IsPath) :
    (liftWalkToSuppress T v x y p ha hb hnv).IsPath := by
  refine Walk.IsPath.mk' (List.Nodup.of_map Subtype.val ?_)
  rw [support_liftWalkToSuppress]
  exact hp.support_nodup

private lemma mem_support_liftWalkToSuppress {T : SimpleGraph V} {v x y : V} {a b : V}
    {p : T.Walk a b} (ha : a ≠ v) (hb : b ≠ v) (hnv : ∀ z ∈ p.support, z ≠ v)
    {z : {w : V // w ≠ v}} :
    z ∈ (liftWalkToSuppress T v x y p ha hb hnv).support ↔ z.1 ∈ p.support := by
  rw [← support_liftWalkToSuppress T v x y p ha hb hnv, List.mem_map]
  exact ⟨fun hz ↦ ⟨z, hz, rfl⟩, fun ⟨w, hw, hwz⟩ ↦ Subtype.ext hwz ▸ hw⟩

private lemma adj_of_suppressVertex_pair {T : SimpleGraph V} {v x y : V}
    (hx : T.Adj v x) (hy : T.Adj v y) {a b : {w : V // w ≠ v}}
    (hpair : s(a, b) = s(⟨x, hx.ne.symm⟩, ⟨y, hy.ne.symm⟩)) :
    T.Adj a.1 v ∧ T.Adj v b.1 := by
  rcases Sym2.eq_iff.1 hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hx.symm, hy⟩
  · exact ⟨hy.symm, hx⟩

private lemma adj_of_suppressVertex_ne_pair {T : SimpleGraph V} {v x y : V}
    (hx : T.Adj v x) (hy : T.Adj v y) (hxy : x ≠ y) {a b : {w : V // w ≠ v}}
    (hab : (suppressVertex T v x y).Adj a b)
    (hne : s(a, b) ≠ s(⟨x, hx.ne.symm⟩, ⟨y, hy.ne.symm⟩)) :
    T.Adj a.1 b.1 := by
  rcases (suppressVertex_adj_of_ne T v hxy a b).1 hab with h | ⟨hax, hby⟩ | ⟨hay, hbx⟩
  · exact h
  · exfalso; apply hne
    rw [show a = ⟨x, hx.ne.symm⟩ from Subtype.ext hax,
      show b = ⟨y, hy.ne.symm⟩ from Subtype.ext hby]
  · exfalso; apply hne
    rw [show a = ⟨y, hy.ne.symm⟩ from Subtype.ext hay,
      show b = ⟨x, hx.ne.symm⟩ from Subtype.ext hbx, Sym2.eq_swap]

private def expandWalkFromSuppress {T : SimpleGraph V} [DecidableEq V] {v x y : V}
    (hx : T.Adj v x) (hy : T.Adj v y) (hxy : x ≠ y) :
    ∀ {a b : {w : V // w ≠ v}}, (suppressVertex T v x y).Walk a b → T.Walk a.1 b.1
  | _, _, .nil => .nil
  | a, _, .cons hab q =>
    if hpair : s(a, _) = s(⟨x, hx.ne.symm⟩, ⟨y, hy.ne.symm⟩) then
      have hmid := adj_of_suppressVertex_pair hx hy hpair
      Walk.cons hmid.1 (Walk.cons hmid.2 (expandWalkFromSuppress hx hy hxy q))
    else
      Walk.cons (adj_of_suppressVertex_ne_pair hx hy hxy hab hpair)
        (expandWalkFromSuppress hx hy hxy q)

private lemma support_expandWalkFromSuppress_of_notMem_edges {T : SimpleGraph V} [DecidableEq V]
    {v x y : V} (hx : T.Adj v x) (hy : T.Adj v y) (hxy : x ≠ y) :
    ∀ {a b : {w : V // w ≠ v}} (q : (suppressVertex T v x y).Walk a b),
      s(⟨x, hx.ne.symm⟩, ⟨y, hy.ne.symm⟩) ∉ q.edges →
      (expandWalkFromSuppress hx hy hxy q).support = q.support.map Subtype.val
  | _, _, .nil, _ => rfl
  | a, _, .cons hab q, hnot => by
    rw [Walk.edges_cons, List.mem_cons, not_or] at hnot
    have hne : s(a, _) ≠ s(⟨x, hx.ne.symm⟩, ⟨y, hy.ne.symm⟩) := Ne.symm hnot.1
    dsimp only [expandWalkFromSuppress]
    split_ifs with hpair
    · exact False.elim (hne hpair)
    · simp only [Walk.support_cons, List.map_cons]
      congr 1
      exact support_expandWalkFromSuppress_of_notMem_edges hx hy hxy q hnot.2

private lemma mem_support_expandWalkFromSuppress {T : SimpleGraph V} [DecidableEq V] {v x y : V}
    (hx : T.Adj v x) (hy : T.Adj v y) (hxy : x ≠ y) :
    ∀ {a b : {w : V // w ≠ v}} (q : (suppressVertex T v x y).Walk a b) {z : V},
      z ∈ (expandWalkFromSuppress hx hy hxy q).support → z = v ∨ ∃ z' ∈ q.support, z = z'.1
  | _, _, .nil, z, hz => by
    dsimp only [expandWalkFromSuppress] at hz
    rw [Walk.support_nil, List.mem_singleton] at hz
    exact Or.inr ⟨_, by simp, hz⟩
  | a, _, .cons hab q, z, hz => by
    dsimp only [expandWalkFromSuppress] at hz
    split_ifs at hz with hpair
    · simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · exact Or.inr ⟨a, by simp, rfl⟩
      · exact Or.inl rfl
      · rcases mem_support_expandWalkFromSuppress hx hy hxy q hz with rfl | ⟨z', hz', rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨z', by simp [hz'], rfl⟩
    · simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Or.inr ⟨a, by simp, rfl⟩
      · rcases mem_support_expandWalkFromSuppress hx hy hxy q hz with rfl | ⟨z', hz', rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨z', by simp [hz'], rfl⟩

private lemma isPath_expandWalkFromSuppress {T : SimpleGraph V} [DecidableEq V] {v x y : V}
    (hx : T.Adj v x) (hy : T.Adj v y) (hxy : x ≠ y) :
    ∀ {a b : {w : V // w ≠ v}} (q : (suppressVertex T v x y).Walk a b),
      q.IsPath → (expandWalkFromSuppress hx hy hxy q).IsPath
  | _, _, .nil, _ => Walk.IsPath.nil
  | a, _, .cons hab q, hq => by
    have hq_sub : q.IsPath := hq.of_cons
    have ha_not : a ∉ q.support := (Walk.cons_isPath_iff hab q).1 hq |>.2
    dsimp only [expandWalkFromSuppress]
    split_ifs with hpair
    · have hnot : s(⟨x, hx.ne.symm⟩, ⟨y, hy.ne.symm⟩) ∉ q.edges := by
        have hnodup := hq.isTrail.edges_nodup
        rw [Walk.edges_cons, List.nodup_cons] at hnodup
        exact hpair ▸ hnodup.1
      have hsupp : (expandWalkFromSuppress hx hy hxy q).support = q.support.map Subtype.val :=
        support_expandWalkFromSuppress_of_notMem_edges hx hy hxy q hnot
      have hq_exp : (expandWalkFromSuppress hx hy hxy q).IsPath := by
        refine Walk.IsPath.mk' ?_
        rw [hsupp]
        exact hq_sub.support_nodup.map Subtype.val_injective
      have hv_not : v ∉ (expandWalkFromSuppress hx hy hxy q).support := by
        rw [hsupp, List.mem_map]
        rintro ⟨z, _, hzv⟩
        exact z.2 hzv
      have ha_not' : a.1 ∉ (Walk.cons (adj_of_suppressVertex_pair hx hy hpair).2
          (expandWalkFromSuppress hx hy hxy q)).support := by
        rw [Walk.support_cons, List.mem_cons, not_or]
        refine ⟨a.2, ?_⟩
        rw [hsupp, List.mem_map]
        rintro ⟨z, hz, hza⟩
        exact ha_not (Subtype.ext hza ▸ hz)
      exact (hq_exp.cons hv_not).cons ha_not'
    · have ha_not' : a.1 ∉ (expandWalkFromSuppress hx hy hxy q).support := by
        intro ha_mem
        rcases mem_support_expandWalkFromSuppress hx hy hxy q ha_mem with h | ⟨z, hz, hza⟩
        · exact a.2 h
        · exact ha_not (Subtype.ext hza ▸ hz)
      exact (isPath_expandWalkFromSuppress hx hy hxy q hq_sub).cons ha_not'

/-- Suppressing one degree-2 vertex in a finite tree preserves the canonical 2-suppression up to
graph isomorphism. -/
def twoSuppressionSuppressVertexIso {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] (hT : T.IsTree) {v x y : V} (hdeg : T.degree v = 2)
    (hN : T.neighborFinset v = {x, y}) (hxy : x ≠ y) :
    twoSuppression (suppressVertex T v x y) ≃g twoSuppression T where
  toFun a := ⟨a.1.1, by rw [← suppressVertex_degree hT hdeg hN hxy a.1]; exact a.2⟩
  invFun u := ⟨⟨u.1, fun h ↦ u.2 (h ▸ hdeg)⟩, by
    rw [suppressVertex_degree hT hdeg hN hxy]; exact u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    have hx := adj_left_of_neighborFinset_pair hN
    have hy := adj_right_of_neighborFinset_pair hN
    have hdeg' : ∀ w : {u : V // u ≠ v}, (suppressVertex T v x y).degree w = T.degree w.1 :=
      suppressVertex_degree hT hdeg hN hxy
    rw [twoSuppression_adj, twoSuppression_adj]
    refine and_congr (by simp only [ne_eq, Subtype.ext_iff]; rfl) ⟨?_, ?_⟩
    · rintro ⟨p, hp, hp_deg⟩
      by_cases hv : v ∈ p.support
      · obtain ⟨p₁, p₂, hp₁, hp₂, rfl⟩ := hp.mem_support_iff_exists_append.1 hv
        obtain ⟨c, hvc, q₁, hq₁⟩ := Walk.exists_eq_cons_of_ne a.1.2.symm p₁.reverse
        obtain ⟨d, hvd, q₂, rfl⟩ := Walk.exists_eq_cons_of_ne b.1.2.symm p₂
        have hp₁' : (Walk.cons hvc q₁).IsPath := hq₁ ▸ hp₁.reverse
        obtain ⟨hq₁_path, hv_not_q₁⟩ := (Walk.cons_isPath_iff hvc q₁).1 hp₁'
        obtain ⟨hq₂_path, hv_not_q₂⟩ := (Walk.cons_isPath_iff hvd q₂).1 hp₂
        have hdisj := hp.disjoint_support_of_append Walk.not_nil_cons
        have hdisj' : p₁.support.Disjoint q₂.support := by
          simpa [Walk.support_tail_of_not_nil _ Walk.not_nil_cons] using hdisj
        have hc_mem_p₁ : c ∈ p₁.support := by
          rw [← List.mem_reverse, ← Walk.support_reverse, hq₁]
          simp
        have hcd : c ≠ d := by
          intro hcd
          exact hdisj' hc_mem_p₁ (hcd ▸ Walk.start_mem_support q₂)
        have hc_ne : c ≠ v := hvc.ne.symm
        have hd_ne : d ≠ v := hvd.ne.symm
        have hcd' : (suppressVertex T v x y).Adj ⟨c, hc_ne⟩ ⟨d, hd_ne⟩ := by
          rw [suppressVertex_adj_of_ne T v hxy]
          exact Or.inr (eq_pair_or_swap_of_adj_of_neighborFinset hN hvc hvd hcd)
        have hq₁_nv : ∀ z ∈ q₁.reverse.support, z ≠ v := by
          intro z hz heq
          rw [Walk.support_reverse, List.mem_reverse, heq] at hz
          exact hv_not_q₁ hz
        have hq₂_nv : ∀ z ∈ q₂.support, z ≠ v := fun z hz heq ↦ hv_not_q₂ (heq ▸ hz)
        let r₁ := liftWalkToSuppress T v x y q₁.reverse a.1.2 hc_ne hq₁_nv
        let r₂ := liftWalkToSuppress T v x y q₂ hd_ne b.1.2 hq₂_nv
        refine ⟨r₁.append (Walk.cons hcd' r₂), ?_, ?_⟩
        · rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons,
            List.nodup_append]
          refine ⟨(isPath_liftWalkToSuppress a.1.2 hc_ne hq₁_nv hq₁_path.reverse).support_nodup,
            (isPath_liftWalkToSuppress hd_ne b.1.2 hq₂_nv hq₂_path).support_nodup, ?_⟩
          intro z hz₁ w hw heq
          subst heq
          rw [mem_support_liftWalkToSuppress] at hz₁ hw
          have hz_p₁ : z.1 ∈ p₁.support := by
            rw [← List.mem_reverse, ← Walk.support_reverse, hq₁, Walk.support_cons, List.mem_cons]
            rw [Walk.support_reverse, List.mem_reverse] at hz₁
            exact Or.inr hz₁
          exact hdisj' hz_p₁ hw
        · intro z hz hza hzb
          rw [hdeg' z]
          have hz_supp : z.1 ∈ (p₁.append (Walk.cons hvd q₂)).support := by
            rw [Walk.mem_support_append_iff] at hz ⊢
            rcases hz with hz | hz
            · left
              rw [mem_support_liftWalkToSuppress, Walk.support_reverse, List.mem_reverse] at hz
              rw [← List.mem_reverse, ← Walk.support_reverse, hq₁, Walk.support_cons,
                List.mem_cons]
              exact Or.inr hz
            · rw [Walk.support_cons, List.mem_cons] at hz
              rcases hz with rfl | hz
              · exact Or.inl hc_mem_p₁
              · right
                rw [mem_support_liftWalkToSuppress] at hz
                rw [Walk.support_cons, List.mem_cons]
                exact Or.inr hz
          exact hp_deg z.1 hz_supp (fun h ↦ hza (Subtype.ext h)) (fun h ↦ hzb (Subtype.ext h))
      · refine ⟨liftWalkToSuppress T v x y p a.1.2 b.1.2 (fun z hz heq ↦ hv (heq ▸ hz)),
          isPath_liftWalkToSuppress a.1.2 b.1.2 _ hp, fun z hz hza hzb ↦ ?_⟩
        rw [mem_support_liftWalkToSuppress] at hz
        rw [hdeg' z]
        exact hp_deg z.1 hz (fun h ↦ hza (Subtype.ext h)) (fun h ↦ hzb (Subtype.ext h))
    · rintro ⟨q, hq, hq_deg⟩
      refine ⟨expandWalkFromSuppress hx hy hxy q,
        isPath_expandWalkFromSuppress hx hy hxy q hq, fun z hz hza hzb ↦ ?_⟩
      rcases mem_support_expandWalkFromSuppress hx hy hxy q hz with rfl | ⟨z', hz', rfl⟩
      · exact hdeg
      · rw [← hdeg' z']
        exact hq_deg z' hz' (fun h ↦ hza (congrArg Subtype.val h))
          (fun h ↦ hzb (congrArg Subtype.val h))

end OneStepInvariance

/-! ### 3. Theorem 1.4 and Branch-Vertex Preservation -/

section MainTheorem

private def twoSuppressionIsoOfNoDegTwo {V : Type*} {T : SimpleGraph V} [Fintype V]
    [DecidableRel T.Adj] (hno : ∀ v : V, T.degree v ≠ 2) :
    twoSuppression T ≃g T where
  toFun u := u.1
  invFun v := ⟨v, hno v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    change T.Adj u.1 v.1 ↔ (twoSuppression T).Adj u v
    rw [twoSuppression_adj]
    constructor
    · intro hadj
      refine ⟨fun h ↦ hadj.ne (congrArg Subtype.val h), hadj.toWalk, hadj.isPath_toWalk, ?_⟩
      intro z hz hzu hzv
      simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.mem_nil_iff, or_false] at hz
      rcases hz with rfl | rfl
      · exact False.elim (hzu rfl)
      · exact False.elim (hzv rfl)
    · rintro ⟨hne, p, hp, hp_deg⟩
      have huv : u.1 ≠ v.1 := fun h ↦ hne (Subtype.ext h)
      obtain ⟨w, h₁, p₁, rfl⟩ := Walk.exists_eq_cons_of_ne huv p
      cases p₁ with
      | nil => exact h₁
      | @cons _ z _ h₂ p₂ =>
        have hp₁ : (Walk.cons h₂ p₂).IsPath := hp.of_cons
        have hwv : w ≠ v.1 := fun h ↦ by
          subst h
          have hnil := (Walk.isPath_iff_nil).1 hp₁
          cases hnil
        exact False.elim (hno w (hp_deg w (by simp) h₁.ne.symm hwv))

private lemma twoSuppression_induction.{u} (n : ℕ) :
    ∀ {V : Type u} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj],
      T.IsTree → (Finset.univ.filter fun v : V ↦ T.degree v = 2).card ≤ n →
      (twoSuppression T).IsTree ∧
        (∀ a : {w : V // T.degree w ≠ 2}, (twoSuppression T).degree a = T.degree a.1) ∧
        llyDistortion (twoSuppression T) ≤ llyDistortion T := by
  induction n with
  | zero =>
    intro V _ T _ hT hn
    classical
    have hno : ∀ v : V, T.degree v ≠ 2 := by
      intro v hv
      have hpos : 0 < (Finset.univ.filter fun w : V ↦ T.degree w = 2).card :=
        Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩⟩
      omega
    let φ := twoSuppressionIsoOfNoDegTwo hno
    exact ⟨(φ.isTree_iff).2 hT, fun a ↦ (φ.degree_eq a).symm,
      le_of_eq (llyDistortion_eq_of_iso φ)⟩
  | succ n ih =>
    intro V _ T _ hT hn
    classical
    rcases Nat.eq_or_lt_of_le hn with hcard | hlt
    · have hne : (Finset.univ.filter fun v : V ↦ T.degree v = 2).Nonempty :=
        Finset.card_pos.1 (by omega)
      obtain ⟨v, hv⟩ := hne
      have hdeg : T.degree v = 2 := (Finset.mem_filter.1 hv).2
      have hN_card : (T.neighborFinset v).card = 2 := by rw [card_neighborFinset_eq_degree, hdeg]
      obtain ⟨x, y, hxy, hN⟩ := Finset.card_eq_two.1 hN_card
      let T' := suppressVertex T v x y
      have hT' : T'.IsTree := suppressVertex_isTree hT hdeg hN hxy
      have hdeg' : ∀ w : {z : V // z ≠ v}, T'.degree w = T.degree w.1 :=
        suppressVertex_degree hT hdeg hN hxy
      have hmap : (Finset.univ.filter fun w : {z : V // z ≠ v} ↦ T'.degree w = 2).map
            ⟨Subtype.val, Subtype.val_injective⟩ =
          (Finset.univ.filter fun z : V ↦ T.degree z = 2).erase v := by
        ext z
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact ⟨w.2, hdeg' w ▸ hw⟩
        · rintro ⟨hzv, hz2⟩
          exact ⟨⟨z, hzv⟩, by rw [hdeg']; exact hz2, rfl⟩
      have hcard' : (Finset.univ.filter fun w : {z : V // z ≠ v} ↦ T'.degree w = 2).card ≤ n := by
        have h1 : (Finset.univ.filter fun w : {z : V // z ≠ v} ↦ T'.degree w = 2).card + 1 =
            n + 1 := by
          rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap,
            Finset.card_erase_add_one hv, hcard]
        omega
      obtain ⟨hT'_two, hdeg'_two, hdist'⟩ := ih hT' hcard'
      let φ := twoSuppressionSuppressVertexIso hT hdeg hN hxy
      refine ⟨(φ.isTree_iff).1 hT'_two, fun a ↦ ?_, ?_⟩
      · have h1 := φ.degree_eq (φ.symm a)
        rw [φ.apply_symm_apply] at h1
        rw [h1, hdeg'_two (φ.symm a), hdeg' (φ.symm a).1]
        rfl
      · calc llyDistortion (twoSuppression T)
            = llyDistortion (twoSuppression T') := (llyDistortion_eq_of_iso φ).symm
          _ ≤ llyDistortion T' := hdist'
          _ ≤ llyDistortion T := llyDistortion_suppressVertex_le hT hdeg hN hxy
    · exact ih hT (Nat.lt_succ_iff.1 hlt)

section PublicResults

variable {V : Type*}

/-- **Theorem 1.4**: the canonical 2-suppression of any finite
tree is a tree. -/
theorem twoSuppression_isTree {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) : (twoSuppression T).IsTree := by
  classical
  exact (twoSuppression_induction _ hT le_rfl).1

/-- **Theorem 1.4**: canonical 2-suppression preserves the
degree of every surviving vertex. -/
theorem twoSuppression_degree {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) (u : {w : V // T.degree w ≠ 2}) :
    (twoSuppression T).degree u = T.degree u.1 := by
  classical
  exact (twoSuppression_induction _ hT le_rfl).2.1 u

/-- **Theorem 1.4**: the canonical 2-suppression of a finite
tree has no vertices of degree `2`. -/
theorem twoSuppression_degree_ne_two {T : SimpleGraph V} [Fintype V]
    [DecidableRel T.Adj] (hT : T.IsTree) (u : {w : V // T.degree w ≠ 2}) :
    (twoSuppression T).degree u ≠ 2 := by
  rw [twoSuppression_degree hT u]
  exact u.2

/-- **Theorem 1.4**: canonical 2-suppression of a finite tree
preserves the number of branch vertices. -/
theorem card_branchVertexFinset_twoSuppression {T : SimpleGraph V} [Fintype V]
    [DecidableRel T.Adj] (hT : T.IsTree) :
    (twoSuppression T).branchVertexFinset.card = T.branchVertexFinset.card := by
  classical
  have hmap : (twoSuppression T).branchVertexFinset.map ⟨Subtype.val, Subtype.val_injective⟩ =
      T.branchVertexFinset := by
    ext v
    simp only [Finset.mem_map, mem_branchVertexFinset, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [isBranchVertex_iff_three_le_degree, twoSuppression_degree hT u] at hu
      exact isBranchVertex_iff_three_le_degree.2 hu
    · intro hv
      rw [isBranchVertex_iff_three_le_degree] at hv
      have hne : T.degree v ≠ 2 := by omega
      refine ⟨⟨v, hne⟩, ?_, rfl⟩
      rw [isBranchVertex_iff_three_le_degree, twoSuppression_degree hT]
      exact hv
  rw [← hmap, Finset.card_map]

/-- **Theorem 1.4**: for every finite tree `T`,
`DN_LLY(\overline{T}) ≤ DN_LLY(T)`. -/
theorem llyDistortion_twoSuppression_le {T : SimpleGraph V} [Fintype V]
    [DecidableRel T.Adj] (hT : T.IsTree) :
    llyDistortion (twoSuppression T) ≤ llyDistortion T := by
  classical
  exact (twoSuppression_induction _ hT le_rfl).2.2

end PublicResults

end MainTheorem

/-! ### 4. Example 4.4: Strict Improvement on `ST_{2,1}` -/

section StrictSuppressionExample

/-- Every finite star graph has Lin--Lu--Yau distortion number `1`. -/
theorem llyDistortion_starGraph {α : Type*} [Fintype α] [DecidableEq α] (r : α) :
    llyDistortion (starGraph r) = 1 := by
  rw [llyDistortion_eq_one_iff_of_finite]
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    rw [(starGraph r).edgeWeightedLinLuYau_mk (fun _ ↦ 1) he]
    have hpos := (starGraph r).isPosEdgeSetWeight_const zero_lt_one
    rcases (starGraph_adj.1 he).2 with rfl | rfl
    · have hv_leaf : (starGraph u).IsLeaf v := by
        rw [isLeaf_iff_degree_eq_one]
        exact degree_starGraph_of_ne_center (starGraph_adj.1 he).1.symm
      rw [(starGraph u).weightedLinLuYau_comm]
      exact (leaf_curvature_formula hpos hv_leaf he.symm).2.le
    · have hu_leaf : (starGraph v).IsLeaf u := by
        rw [isLeaf_iff_degree_eq_one]
        exact degree_starGraph_of_ne_center (starGraph_adj.1 he).1
      exact (leaf_curvature_formula hpos hu_leaf he).2.le

/-- **Example 4.4**: suppressing the unique degree-2 center of
`doubleStar 2 1` yields the 3-leaf star graph `starGraph (none : Option (Fin 3))`. -/
theorem twoSuppression_doubleStar_two_one_iso :
    Nonempty (twoSuppression (doubleStar 2 1) ≃g starGraph (none : Option (Fin 3))) := by
  let T := doubleStar 2 1
  let v : Option (Fin 2) ⊕ Option (Fin 1) := .inr none
  let x : Option (Fin 2) ⊕ Option (Fin 1) := .inl none
  let y : Option (Fin 2) ⊕ Option (Fin 1) := .inr (some 0)
  have hdeg : T.degree v = 2 := by rw [degree_doubleStar_inr_none]
  have hxy : x ≠ y := by simp [x, y]
  have hN : T.neighborFinset v = {x, y} := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, v, x, y]
    rcases w with (_ | i) | (_ | j)
    · simp [T]
    · simp [T]
    · simp [T]
    · rw [Subsingleton.elim j 0]; simp [T]
  let T' := suppressVertex T v x y
  have hno : ∀ a : {u : Option (Fin 2) ⊕ Option (Fin 1) // u ≠ v}, T'.degree a ≠ 2 := by
    intro ⟨a, hav⟩
    rw [suppressVertex_degree doubleStar_isTree hdeg hN hxy]
    rcases a with (_ | i) | (_ | j)
    · rw [degree_doubleStar_inl_none]; decide
    · rw [degree_doubleStar_inl_some]; decide
    · exact False.elim (hav rfl)
    · rw [degree_doubleStar_inr_some]; decide
  let φ₁ := twoSuppressionSuppressVertexIso doubleStar_isTree hdeg hN hxy
  let φ₂ := twoSuppressionIsoOfNoDegTwo hno
  let toFun : {u : Option (Fin 2) ⊕ Option (Fin 1) // u ≠ v} → Option (Fin 3)
    | ⟨.inl none, _⟩ => none
    | ⟨.inl (some i), _⟩ => some ⟨i.1, by omega⟩
    | ⟨.inr (some _), _⟩ => some 2
    | ⟨.inr none, h⟩ => False.elim (h rfl)
  let invFun : Option (Fin 3) → {u : Option (Fin 2) ⊕ Option (Fin 1) // u ≠ v}
    | none => ⟨.inl none, by simp [v]⟩
    | some ⟨0, _⟩ => ⟨.inl (some 0), by simp [v]⟩
    | some ⟨1, _⟩ => ⟨.inl (some 1), by simp [v]⟩
    | some ⟨2, _⟩ => ⟨.inr (some 0), by simp [v]⟩
  let φ₃ : T' ≃g starGraph (none : Option (Fin 3)) :=
    { toFun := toFun
      invFun := invFun
      left_inv := by
        rintro ⟨(_ | i) | (_ | j), h⟩
        · rfl
        · fin_cases i <;> rfl
        · exact False.elim (h rfl)
        · fin_cases j; rfl
      right_inv := by
        rintro (_ | k)
        · rfl
        · fin_cases k <;> rfl
      map_rel_iff' := by
        rintro ⟨(_ | i) | (_ | j), h⟩ ⟨(_ | i') | (_ | j'), h'⟩
        all_goals try exact False.elim (h rfl)
        all_goals try exact False.elim (h' rfl)
        · simp [toFun, T', T, x, y]
        · fin_cases i' <;> simp [toFun, T', T, x, y]
        · fin_cases j'; simp [toFun, T', T, x, y]
        · fin_cases i <;> simp [toFun, T', T, x, y]
        · fin_cases i <;> fin_cases i' <;> simp [toFun, T', T, x, y]
        · fin_cases i <;> (fin_cases j'; simp [toFun, T', T, x, y])
        · fin_cases j; simp [toFun, T', T, x, y]
        · fin_cases j; fin_cases i' <;> simp [toFun, T', T, x, y]
        · fin_cases j; fin_cases j'; simp [toFun, T', T, x, y] }
  exact ⟨φ₁.symm.trans (φ₂.trans φ₃)⟩

/-- For the double star `ST_{2,1}`, `DN_LLY(doubleStar 2 1) = √2`. -/
theorem llyDistortion_doubleStar_two_one :
    llyDistortion (doubleStar 2 1) = ((Real.sqrt 2 : ℝ) : EReal) := by
  rw [llyDistortion_doubleStar (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)]
  norm_num

/-- **Example 4.4**: `DN_LLY(\overline{doubleStar 2 1}) = 1`. -/
theorem llyDistortion_twoSuppression_doubleStar_two_one :
    llyDistortion (twoSuppression (doubleStar 2 1)) = 1 := by
  obtain ⟨φ⟩ := twoSuppression_doubleStar_two_one_iso
  rw [llyDistortion_eq_of_iso φ, llyDistortion_starGraph]

/-- **Example 4.4**: strict improvement under canonical
2-suppression, `DN_LLY(\overline{doubleStar 2 1}) < DN_LLY(doubleStar 2 1)`. -/
theorem llyDistortion_twoSuppression_doubleStar_two_one_lt :
    llyDistortion (twoSuppression (doubleStar 2 1)) < llyDistortion (doubleStar 2 1) := by
  rw [llyDistortion_twoSuppression_doubleStar_two_one, llyDistortion_doubleStar_two_one]
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  exact_mod_cast h1

end StrictSuppressionExample

end Papers.arxiv_2609_12125
