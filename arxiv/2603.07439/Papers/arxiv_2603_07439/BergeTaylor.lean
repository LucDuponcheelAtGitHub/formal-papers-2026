module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor N. Schvöllner, Adrián Pastine,
   Daniel A. Jaume, "2-switch: transition and stability on forests and pseudoforests",
   arXiv:2603.07439 (v1), https://arxiv.org/abs/2603.07439. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07439.Defs
public import Papers.arxiv_2603_07439.Forests
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Berge's 2-Switch Theorem, Taylor's Connected 2-Switch Theorem, and Tree/Unicyclic Corollaries

This module formalizes Section 1 of `arXiv:2603.07439v3` (*2-switch: transition and stability on
forests and pseudoforests* by Victor N. Schvöllner, Adrián Pastine, and Daniel A. Jaume) under
standard Lean axioms: Berge's 2-switch theorem (`BergeTeo`, connectedness of $\mathcal{G}(d)$),
Taylor's constrained 2-switch theorem (`Teo_Tay`, connectedness of $\mathcal{K}(d)$), and the
Section 1 corollaries establishing connectedness of $\mathcal{F}(d)$ (when containing a tree) and
$\mathcal{U}(d)$.

## Main declarations

- **Switch-sequence algebra**: `IsSwitchSeq.append`, `IsSwitchSeq.reverse`,
  `IsConstrainedSwitchSeq.reverse`, `IsSwitchSeq.exists_walk_length_eq`,
  `IsSwitchSeq.reachable_realizationGraph`, `isConstrainedSwitchSeq_isUnicyclic_cons`.
- **Berge's 2-Switch Theorem**: `exists_switchSeq_of_hasDegreeSeq`,
  `BergeTeo`, `realizationGraph_preconnected`, `realizationGraph_connected`,
  `realizationGraph_connected_of_isGraphical`.
- **Taylor's Constrained 2-Switch Theorem**: `exists_connected_switchSeq`,
  `connectedRealizationGraph_preconnected`, `connectedRealizationGraph_connected`, `Teo_Tay`.
- **Tree and Unicyclic Corollaries (Section 1, L196)**: `isTree_of_connected_of_exists_isTree`,
  `forestRealizationGraph_connected_of_exists_isTree`, `card_edgeFinset_eq_of_hasDegreeSeq`,
  `isUnicyclic_iff_connected_of_exists_isUnicyclic`,
  `isUnicyclic_of_connected_of_exists_isUnicyclic`, `exists_uSwitchSeq`,
  `unicyclicRealizationGraph_preconnected`, `unicyclicRealizationGraph_connected`.

## Source correspondence

- Section 1 (L148–158): Theorem `\ref{BergeTeo}` and connectedness of $\mathcal{G}(d)$.
- Section 1 (L188–191): Theorem `\ref{Teo:Tay}` (Taylor's theorem, connectedness of
  $\mathcal{K}(d)$).
- Section 1 (L196): Corollaries for tree degree sequences ($\mathcal{F}(d)$ connected) and
  unicyclic degree sequences ($\mathcal{U}(d)$ connected).

## Formalization Notes

None in Section 1.
-/

public section

namespace Papers.arxiv_2603_07439

open SimpleGraph

/-! ### 1. Switch Sequence Algebra and Induce Lifting -/

section SwitchSeqAlgebra

variable {V : Type*}

/-- Concatenating two valid 2-switch sequences yields a valid 2-switch sequence. -/
theorem IsSwitchSeq.append {G K H : SimpleGraph V} {θ₁ θ₂ : List (TwoSwitch V)}
    (h₁ : IsSwitchSeq G K θ₁) (h₂ : IsSwitchSeq K H θ₂) :
    IsSwitchSeq G H (θ₁ ++ θ₂) := by
  induction θ₁ generalizing G with
  | nil => rw [(isSwitchSeq_nil G K).mp h₁]; exact h₂
  | cons τ θ₁ ih =>
    rcases (isSwitchSeq_cons G K τ θ₁).mp h₁ with ⟨hτ, hrest⟩
    exact (isSwitchSeq_cons G H τ (θ₁ ++ θ₂)).mpr ⟨hτ, ih hrest⟩

/-- Reversing a valid 2-switch sequence via `TwoSwitch.inv` transforms `H` back to `G`. -/
theorem IsSwitchSeq.reverse {G H : SimpleGraph V} {θ : List (TwoSwitch V)}
    (h : IsSwitchSeq G H θ) :
    IsSwitchSeq H G (θ.reverse.map TwoSwitch.inv) := by
  induction θ generalizing G with
  | nil =>
    simp only [List.reverse_nil, List.map_nil, isSwitchSeq_nil]
    exact ((isSwitchSeq_nil G H).mp h).symm
  | cons τ θ ih =>
    rcases (isSwitchSeq_cons G H τ θ).mp h with ⟨hτ, hrest⟩
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    refine (ih hrest).append ?_
    exact (isSwitchSeq_cons _ _ _ _).mpr
      ⟨TwoSwitch.isValid_inv hτ, (isSwitchSeq_nil _ _).mpr (TwoSwitch.apply_inv_apply hτ)⟩

/-- Reversing a constrained 2-switch sequence via `TwoSwitch.inv` preserves constraint `P`. -/
theorem IsConstrainedSwitchSeq.reverse {P : SimpleGraph V → Prop} {G H : SimpleGraph V}
    {θ : List (TwoSwitch V)} (h : IsConstrainedSwitchSeq P G H θ) :
    IsConstrainedSwitchSeq P H G (θ.reverse.map TwoSwitch.inv) := by
  induction θ generalizing G with
  | nil =>
    rcases (isConstrainedSwitchSeq_nil P G H).mp h with ⟨hPG, rfl⟩
    simp only [List.reverse_nil, List.map_nil, isConstrainedSwitchSeq_nil]
    exact ⟨hPG, trivial⟩
  | cons τ θ ih =>
    rcases (isConstrainedSwitchSeq_cons P G H τ θ).mp h with ⟨hPG, hτ, hrest⟩
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    refine (ih hrest).append ?_
    exact (isConstrainedSwitchSeq_cons P _ _ _ _).mpr
      ⟨hrest.left, TwoSwitch.isValid_inv hτ,
        (isConstrainedSwitchSeq_nil P _ _).mpr
          ⟨(TwoSwitch.apply_inv_apply hτ).symm ▸ hPG, TwoSwitch.apply_inv_apply hτ⟩⟩

/-- Every valid 2-switch sequence between realizations of `d` yields a walk of the same length in
$\mathcal{G}(d)$. -/
theorem IsSwitchSeq.exists_walk_length_eq [Finite V] {d : V → ℕ} {G H : DegreeRealization d}
    {θ : List (TwoSwitch V)} (hθ : IsSwitchSeq G.1 H.1 θ) :
    ∃ w : (realizationGraph d).Walk G H, w.length = θ.length := by
  induction θ generalizing G with
  | nil => cases Subtype.ext ((isSwitchSeq_nil _ _).mp hθ); exact ⟨.nil, rfl⟩
  | cons τ θ ih =>
    rcases (isSwitchSeq_cons _ _ τ θ).mp hθ with ⟨hτ, hrest⟩
    let G' : DegreeRealization d := ⟨τ.apply G.1, τ.hasDegreeSeq_apply G.2⟩
    have hadj : (realizationGraph d).Adj G G' :=
      (realizationGraph_adj d G G').mpr ((adjByTwoSwitch_iff _ _).mpr ⟨τ, hτ, rfl⟩)
    obtain ⟨w, hw⟩ := ih (G := G') hrest
    exact ⟨.cons hadj w, by simp [hw]⟩

/-- Every valid 2-switch sequence witnesses reachability in $\mathcal{G}(d)$. -/
theorem IsSwitchSeq.reachable_realizationGraph [Finite V] {d : V → ℕ}
    {G H : DegreeRealization d} {θ : List (TwoSwitch V)} (hθ : IsSwitchSeq G.1 H.1 θ) :
    (realizationGraph d).Reachable G H :=
  (hθ.exists_walk_length_eq).choose.reachable

/-- Characterization of a non-empty unicyclic-constrained 2-switch sequence in terms of
`IsUSwitch`. -/
theorem isConstrainedSwitchSeq_isUnicyclic_cons [Fintype V] (U U' : SimpleGraph V)
    (τ : TwoSwitch V) (θ : List (TwoSwitch V)) :
    IsConstrainedSwitchSeq (fun G ↦ by classical exact G.IsUnicyclic) U U' (τ :: θ) ↔
      IsUSwitch τ U ∧
        IsConstrainedSwitchSeq (fun G ↦ by classical exact G.IsUnicyclic) (τ.apply U) U' θ := by
  rw [isConstrainedSwitchSeq_cons]
  classical
  rw [isUSwitch_iff]
  exact ⟨fun ⟨hU, hτ, hθ⟩ ↦ ⟨⟨hU, hτ, hθ.left⟩, hθ⟩, fun ⟨⟨hU, hτ, _⟩, hθ⟩ ↦ ⟨hU, hτ, hθ⟩⟩

end SwitchSeqAlgebra

section LiftHelpers

variable {V : Type*}

private lemma lift_twoSwitch_isValid_iff {G : SimpleGraph V} {S : Set V} (τ : TwoSwitch S) :
    (⟨τ.a.1, τ.b.1, τ.c.1, τ.d.1⟩ : TwoSwitch V).IsValid G ↔ τ.IsValid (G.induce S) := by
  rw [TwoSwitch.isValid_iff, TwoSwitch.isValid_iff]; dsimp only
  simp only [ne_eq, Subtype.ext_iff, induce_adj]

private lemma induce_apply_lift_twoSwitch {G : SimpleGraph V} {S : Set V}
    {τ : TwoSwitch S} (hτ : τ.IsValid (G.induce S)) :
    (((⟨τ.a.1, τ.b.1, τ.c.1, τ.d.1⟩ : TwoSwitch V).apply G).induce S) = τ.apply (G.induce S) := by
  have hτV := (lift_twoSwitch_isValid_iff τ).mpr hτ
  ext ⟨u, hu⟩ ⟨v, hv⟩
  have sym2_sub (x y : S) : s(⟨u, hu⟩, ⟨v, hv⟩) = s(x, y) ↔ s(u, v) = s(x.1, y.1) := by
    simp only [Sym2.eq_iff, Subtype.ext_iff]
  rw [induce_adj, TwoSwitch.adj_apply_of_isValid hτV, TwoSwitch.adj_apply_of_isValid hτ,
    induce_adj]; dsimp only; simp only [ne_eq, sym2_sub]

private lemma adj_apply_lift_twoSwitch_of_notMem {G : SimpleGraph V} {S : Set V}
    {τ : TwoSwitch S} (hτ : τ.IsValid (G.induce S)) {x : V} (hx : x ∉ S) (y : V) :
    ((⟨τ.a.1, τ.b.1, τ.c.1, τ.d.1⟩ : TwoSwitch V).apply G).Adj x y ↔ G.Adj x y := by
  have hne (p q : S) : s(x, y) ≠ s(p.1, q.1) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hx p.2; exact hx q.2]
  rw [TwoSwitch.adj_apply_of_isValid ((lift_twoSwitch_isValid_iff τ).mpr hτ)]; dsimp only
  simp [hne τ.a τ.b, hne τ.c τ.d, hne τ.a τ.c, hne τ.b τ.d]

private lemma lift_switchSeq {G H : SimpleGraph V} {S : Set V}
    (hsame : ∀ x, x ∉ S → ∀ y, G.Adj x y ↔ H.Adj x y) {θ' : List (TwoSwitch S)}
    (hθ' : IsSwitchSeq (G.induce S) (H.induce S) θ') :
    IsSwitchSeq G H (θ'.map fun τ ↦ ⟨τ.a.1, τ.b.1, τ.c.1, τ.d.1⟩) := by
  induction θ' generalizing G with
  | nil =>
    have heqS := (isSwitchSeq_nil _ _).mp hθ'
    rw [List.map_nil, isSwitchSeq_nil]
    ext u w
    by_cases hu : u ∈ S
    · by_cases hw : w ∈ S
      · exact Eq.to_iff (congrFun (congrFun (congrArg SimpleGraph.Adj heqS) ⟨u, hu⟩) ⟨w, hw⟩)
      · rw [adj_comm, hsame w hw u, adj_comm]
    · exact hsame u hu w
  | cons τ θ' ih =>
    rcases (isSwitchSeq_cons _ _ τ θ').mp hθ' with ⟨hτ, hrest⟩
    rw [List.map_cons, isSwitchSeq_cons]
    refine ⟨(lift_twoSwitch_isValid_iff τ).mpr hτ, ih ?_ (induce_apply_lift_twoSwitch hτ ▸ hrest)⟩
    exact fun x hx y ↦ (adj_apply_lift_twoSwitch_of_notMem hτ hx y).trans (hsame x hx y)

private lemma connected_of_induce_compl_of_exists_adj {G : SimpleGraph V} {v : V}
    (hS : (G.induce ({v}ᶜ : Set V)).Connected) (hdeg : ∃ u₀ : V, u₀ ≠ v ∧ G.Adj v u₀) :
    G.Connected := by
  have : Nonempty V := ⟨v⟩
  obtain ⟨u₀, hu₀v, hvu₀⟩ := hdeg
  have hto_v : ∀ x : V, G.Reachable x v := fun x ↦ by
    by_cases hxv : x = v
    · exact hxv ▸ .rfl
    · exact ((hS ⟨x, hxv⟩ ⟨u₀, hu₀v⟩).map
        (Embedding.induce ({v}ᶜ : Set V)).toHom).trans hvu₀.symm.reachable
  exact ⟨fun x y ↦ (hto_v x).trans (hto_v y).symm⟩

private lemma lift_constrainedSwitchSeq_connected {G H : SimpleGraph V} {v : V}
    (hsame : ∀ u, G.Adj v u ↔ H.Adj v u) (hdeg : ∃ u₀ : V, u₀ ≠ v ∧ G.Adj v u₀)
    {θ' : List (TwoSwitch ({v}ᶜ : Set V))}
    (hθ' : IsConstrainedSwitchSeq SimpleGraph.Connected
      (G.induce ({v}ᶜ : Set V)) (H.induce ({v}ᶜ : Set V)) θ') :
    IsConstrainedSwitchSeq SimpleGraph.Connected G H
      (θ'.map fun τ ↦ ⟨τ.a.1, τ.b.1, τ.c.1, τ.d.1⟩) := by
  let S : Set V := {v}ᶜ
  induction θ' generalizing G with
  | nil =>
    rcases (isConstrainedSwitchSeq_nil _ _ _).mp hθ' with ⟨hConnS, heqS⟩
    rw [List.map_nil, isConstrainedSwitchSeq_nil]
    refine ⟨connected_of_induce_compl_of_exists_adj hConnS hdeg, ?_⟩
    ext u w
    by_cases hu : u = v
    · exact hu ▸ hsame w
    · by_cases hw : w = v
      · rw [hw, adj_comm, hsame u, adj_comm]
      · exact Eq.to_iff (congrFun (congrFun (congrArg SimpleGraph.Adj heqS) ⟨u, hu⟩) ⟨w, hw⟩)
  | cons τ θ' ih =>
    rcases (isConstrainedSwitchSeq_cons _ _ _ τ θ').mp hθ' with ⟨hConnS, hτ, hrest⟩
    rw [List.map_cons, isConstrainedSwitchSeq_cons]
    have hvnot : v ∉ S := not_not.mpr rfl
    refine ⟨connected_of_induce_compl_of_exists_adj hConnS hdeg,
      (lift_twoSwitch_isValid_iff τ).mpr hτ, ih ?_ ?_ (induce_apply_lift_twoSwitch hτ ▸ hrest)⟩
    · exact fun u ↦ (adj_apply_lift_twoSwitch_of_notMem hτ hvnot u).trans (hsame u)
    · obtain ⟨u₀, hu₀v, hvu₀⟩ := hdeg
      exact ⟨u₀, hu₀v, (adj_apply_lift_twoSwitch_of_notMem hτ hvnot u₀).mpr hvu₀⟩

end LiftHelpers

/-! ### 2. Canonical Neighborhood Scoring and Degree Reduction Helpers -/

section CanonicalNeighborhood

private lemma nonempty_sdiff_of_card_lt {α : Type*} [DecidableEq α] {A B : Finset α}
    (h : B.card < A.card) : (A \ B).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have h0 : (A \ B).card = 0 := by simp [hemp]
  have hle : A.card ≤ (A \ B).card + B.card := Finset.card_le_card_sdiff_add_card
  omega

private lemma card_induce_compl_add_one {V : Type*} [Fintype V] (v : V)
    [Fintype ({v}ᶜ : Set V)] :
    Fintype.card ({v}ᶜ : Set V) + 1 = Fintype.card V := by
  classical
  rw [← Finset.card_univ, ← Finset.card_univ]
  have hS : (Finset.univ : Finset ({v}ᶜ : Set V)).card = (Finset.univ.erase v : Finset V).card :=
    Finset.card_bij (fun x _ ↦ x.1) (fun x _ ↦ Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ x.1⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
  rw [hS, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

private lemma score_inj {V : Type*} [Fintype V] (d : V → ℕ) (e : V ≃ Fin (Fintype.card V)) :
    Function.Injective (fun x ↦ d x * Fintype.card V + (e x : ℕ)) := by
  intro x y hxy
  dsimp only at hxy
  have hx := (e x).isLt
  have hy := (e y).isLt
  have hdiv : d x = d y := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hm := Nat.mul_le_mul_right (Fintype.card V) (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at hm; omega
    · have hm := Nat.mul_le_mul_right (Fintype.card V) (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at hm; omega
  have he : (e x : ℕ) = (e y : ℕ) := by rw [hdiv] at hxy; omega
  exact e.injective (Fin.ext he)

private lemma deg_le_of_score_le {V : Type*} [Fintype V] {d : V → ℕ}
    (e : V ≃ Fin (Fintype.card V)) {x y : V}
    (h : d x * Fintype.card V + (e x : ℕ) ≤ d y * Fintype.card V + (e y : ℕ)) :
    d x ≤ d y := by
  by_contra hlt
  have hm := Nat.mul_le_mul_right (Fintype.card V) (Nat.succ_le_of_lt (Nat.lt_of_not_le hlt))
  rw [Nat.succ_mul] at hm
  have hy := (e y).isLt
  omega

private def IsCanonicalAt {V : Type*} (v : V) (score : V → ℕ) (K : SimpleGraph V) : Prop :=
  ∀ b c : V, K.Adj v b → c ≠ v → ¬ K.Adj v c → score c < score b

private lemma adj_iff_of_isCanonicalAt {V : Type*} [Finite V] {d : V → ℕ} {v : V}
    {score : V → ℕ} {G H : SimpleGraph V}
    (hdG : HasDegreeSeq d G) (hdH : HasDegreeSeq d H)
    (hGc : IsCanonicalAt v score G) (hHc : IsCanonicalAt v score H) :
    ∀ u : V, G.Adj v u ↔ H.Adj v u := by
  have hcard_eq : (G.neighborSet v).ncard = (H.neighborSet v).ncard :=
    ((hasDegreeSeq_iff d G).mp hdG v).trans ((hasDegreeSeq_iff d H).mp hdH v).symm
  have hset : G.neighborSet v = H.neighborSet v := by
    by_contra hne
    have hlt : ¬ G.neighborSet v ⊆ H.neighborSet v := fun hsub ↦
      hne (Set.eq_of_subset_of_ncard_le hsub hcard_eq.symm.le (Set.toFinite _))
    have hgt : ¬ H.neighborSet v ⊆ G.neighborSet v := fun hsub ↦
      hne (Set.eq_of_subset_of_ncard_le hsub hcard_eq.le (Set.toFinite _)).symm
    rw [Set.not_subset] at hlt hgt
    obtain ⟨b, hbG, hbH⟩ := hlt
    obtain ⟨c, hcH, hcG⟩ := hgt
    have h1 := hGc b c hbG (H.ne_of_adj hcH).symm hcG
    have h2 := hHc c b hcH (G.ne_of_adj hbG).symm hbH
    omega
  exact fun u ↦ Set.ext_iff.mp hset u

private noncomputable def neighborPot {V : Type*} [Fintype V] (v : V) (score : V → ℕ)
    (K : SimpleGraph V) : ℕ := by
  classical exact ∑ x : V, if K.Adj v x then score x else 0

private lemma neighborPot_le {V : Type*} [Fintype V] (v : V) (score : V → ℕ)
    (K : SimpleGraph V) : neighborPot v score K ≤ ∑ x : V, score x := by
  classical
  dsimp only [neighborPot]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  split_ifs <;> omega

private lemma neighborPot_lt_apply {V : Type*} [Fintype V] {v b c w : V}
    (score : V → ℕ) {K : SimpleGraph V}
    (hτ : (⟨v, b, c, w⟩ : TwoSwitch V).IsValid K) (hsc : score b < score c) :
    neighborPot v score K < neighborPot v score ((⟨v, b, c, w⟩ : TwoSwitch V).apply K) := by
  classical
  let τ : TwoSwitch V := ⟨v, b, c, w⟩
  rcases (τ.isValid_iff K).mp hτ with ⟨hvb, hvc, hvw, hbc, _, _, hKvb, _, hnKvc, _⟩
  dsimp only [τ] at hvb hvc hvw hbc hKvb hnKvc
  have hadj_iff (x : V) : (τ.apply K).Adj v x ↔ (K.Adj v x ∧ x ≠ b) ∨ x = c := by
    rw [τ.adj_apply_of_isValid hτ]; dsimp only [τ]
    constructor
    · rintro (⟨h1, h2, _⟩ | h1 | h1)
      · exact Or.inl ⟨h1, fun hxb ↦ h2 (hxb ▸ rfl)⟩
      · rcases Sym2.eq_iff.mp h1 with ⟨_, rfl⟩ | ⟨h', _⟩
        · exact Or.inr rfl
        · exact absurd h' hvc
      · exfalso; rcases Sym2.eq_iff.mp h1 with ⟨h', _⟩ | ⟨h', _⟩ <;> [exact hvb h'; exact hvw h']
    · rintro (⟨h1, hxb⟩ | rfl)
      · refine Or.inl ⟨h1, ?_, ?_⟩
        · rw [ne_eq, Sym2.eq_iff]; rintro (⟨_, rfl⟩ | ⟨h', _⟩) <;> [exact hxb rfl; exact hvb h']
        · rw [ne_eq, Sym2.eq_iff]; rintro (⟨h', _⟩ | ⟨h', _⟩) <;> [exact hvc h'; exact hvw h']
      · exact Or.inr (Or.inl rfl)
  have hsplit (f : V → ℕ) :
      ∑ x : V, f x = f b + f c + ∑ x ∈ (Finset.univ.erase c).erase b, f x := by
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ c),
      ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hbc, Finset.mem_univ b⟩)]
    omega
  dsimp only [neighborPot]
  rw [hsplit (fun x ↦ if K.Adj v x then score x else 0),
    hsplit (fun x ↦ if (τ.apply K).Adj v x then score x else 0)]
  have hFb : ¬ (τ.apply K).Adj v b := by
    rw [hadj_iff b]; rintro (⟨_, h⟩ | h) <;> [exact h rfl; exact hbc h]
  have hTc : (τ.apply K).Adj v c := (hadj_iff c).mpr (Or.inr rfl)
  have hsum :
      ∑ x ∈ (Finset.univ.erase c).erase b, (if (τ.apply K).Adj v x then score x else 0) =
        ∑ x ∈ (Finset.univ.erase c).erase b, (if K.Adj v x then score x else 0) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
    have hxc : x ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    simp only [hadj_iff x, hxb, hxc, ne_eq, not_false_eq_true, and_true, or_false]
  rw [hsum]
  simp only [hKvb, hnKvc, hFb, hTc, ↓reduceIte]
  omega

private lemma hasDegreeSeq_induce_compl {V : Type*} {d : V → ℕ} {v : V}
    {G H : SimpleGraph V} (hdG : HasDegreeSeq d G) (hdH : HasDegreeSeq d H)
    (hsame : ∀ u : V, G.Adj v u ↔ H.Adj v u) :
    ∃ d' : ({v}ᶜ : Set V) → ℕ,
      HasDegreeSeq d' (G.induce ({v}ᶜ : Set V)) ∧
      HasDegreeSeq d' (H.induce ({v}ᶜ : Set V)) := by
  let S : Set V := {v}ᶜ
  refine ⟨fun u ↦ ((G.induce S).neighborSet u).ncard, (hasDegreeSeq_iff _ _).mpr fun _ ↦ rfl, ?_⟩
  rw [hasDegreeSeq_iff]; intro u
  have hnc (K : SimpleGraph V) :
      ((K.induce S).neighborSet u).ncard = (K.neighborSet u.1 \ {v}).ncard := by
    have himg : Subtype.val '' ((K.induce S).neighborSet u) = K.neighborSet u.1 \ {v} := by
      ext x
      simp only [Set.mem_image, mem_neighborSet, induce_adj, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ ⟨hw, w.2⟩, fun ⟨hw, hx⟩ ↦ ⟨⟨x, hx⟩, hw, rfl⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  rw [hnc G, hnc H]
  by_cases huv : v ∈ G.neighborSet u.1
  · have huvH : v ∈ H.neighborSet u.1 := by
      change H.Adj u.1 v; rw [adj_comm, ← hsame u.1, adj_comm]; exact huv
    rw [Set.ncard_sdiff_singleton_of_mem huv, Set.ncard_sdiff_singleton_of_mem huvH,
      (hasDegreeSeq_iff d G).mp hdG u.1, (hasDegreeSeq_iff d H).mp hdH u.1]
  · have huvH : v ∉ H.neighborSet u.1 := fun h ↦ by
      apply huv; change G.Adj u.1 v; rw [adj_comm, hsame u.1, adj_comm]; exact h
    rw [Set.sdiff_singleton_eq_self huv, Set.sdiff_singleton_eq_self huvH,
      (hasDegreeSeq_iff d G).mp hdG u.1, (hasDegreeSeq_iff d H).mp hdH u.1]

private lemma eq_of_hasDegreeSeq_of_card_le_two {V : Type*} [Fintype V] {d : V → ℕ}
    {G H : SimpleGraph V} (hcard : Fintype.card V ≤ 2)
    (hdG : HasDegreeSeq d G) (hdH : HasDegreeSeq d H) : G = H := by
  classical
  have hd_eq : ∀ u : V, G.degree u = H.degree u := fun u ↦
    ((hasDegreeSeq_iff_degree d G).mp hdG u).trans ((hasDegreeSeq_iff_degree d H).mp hdH u).symm
  ext u w
  by_cases huw : u = w
  · simp [huw]
  · have huniv : ∀ z : V, z = u ∨ z = w := fun z ↦ by
      by_contra hnot; push Not at hnot
      have hcard3 : ({z, u, w} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair huw]; simp [hnot.1, hnot.2]
      have := Finset.card_le_card (Finset.subset_univ ({z, u, w} : Finset V))
      rw [hcard3, Finset.card_univ] at this; omega
    have hdeg_iff (K : SimpleGraph V) : K.Adj u w ↔ K.degree u = 1 := by
      have hsub : K.neighborFinset u ⊆ {w} := fun z hz ↦ by
        rcases huniv z with rfl | rfl
        · exact absurd ((mem_neighborFinset K z z).mp hz) (K.loopless.irrefl z)
        · exact Finset.mem_singleton.mpr rfl
      constructor
      · intro h
        have hw_mem : w ∈ K.neighborFinset u := (mem_neighborFinset K u w).mpr h
        have heq : K.neighborFinset u = {w} := Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_singleton]; exact Finset.one_le_card.mpr ⟨w, hw_mem⟩)
        rw [← card_neighborFinset_eq_degree, heq, Finset.card_singleton]
      · intro h1
        rw [← card_neighborFinset_eq_degree] at h1
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (h1 ▸ Nat.zero_lt_one)
        exact (Finset.mem_singleton.mp (hsub hz)) ▸ (mem_neighborFinset K u z).mp hz
    rw [hdeg_iff G, hdeg_iff H, hd_eq u]

end CanonicalNeighborhood

/-! ### 3. Berge's 2-Switch Theorem -/

section BergeTheorem

universe u

private lemma exists_valid_swap_of_adj_nonadj {V : Type*} [Finite V] {d : V → ℕ}
    {K : SimpleGraph V} (hdK : HasDegreeSeq d K) {v b c : V}
    (hvb : K.Adj v b) (hcv : c ≠ v) (hnvc : ¬ K.Adj v c) (hdbc : d b ≤ d c) :
    ∃ w : V, (⟨v, b, c, w⟩ : TwoSwitch V).IsValid K := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  have hdeg : ∀ x : V, K.degree x = d x := (hasDegreeSeq_iff_degree d K).mp hdK
  have hbv : b ≠ v := (K.ne_of_adj hvb).symm
  have hbc : b ≠ c := fun h ↦ hnvc (h ▸ hvb)
  have hvb_mem : v ∈ K.neighborFinset b := (mem_neighborFinset K b v).mpr hvb.symm
  have hvc_nmem : v ∉ K.neighborFinset c := fun h ↦ hnvc ((mem_neighborFinset K c v).mp h).symm
  by_cases hadj_bc : K.Adj b c
  · have hcb_mem : c ∈ K.neighborFinset b := (mem_neighborFinset K b c).mpr hadj_bc
    have hbc_mem : b ∈ K.neighborFinset c := (mem_neighborFinset K c b).mpr hadj_bc.symm
    have h2db : 2 ≤ d b := by
      rw [← hdeg b, ← card_neighborFinset_eq_degree]
      have hsub : ({v, c} : Finset V) ⊆ K.neighborFinset b := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hvb_mem
        · exact (Finset.mem_singleton.mp hx) ▸ hcb_mem
      exact (Finset.card_pair hcv.symm).symm.trans_le (Finset.card_le_card hsub)
    let A := (K.neighborFinset c).erase b
    let B := ((K.neighborFinset b).erase v).erase c
    have hcardA : A.card = d c - 1 := by
      rw [Finset.card_erase_of_mem hbc_mem, card_neighborFinset_eq_degree, hdeg c]
    have hcardB : B.card = d b - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hcv, hcb_mem⟩),
        Finset.card_erase_of_mem hvb_mem, card_neighborFinset_eq_degree, hdeg b]; omega
    obtain ⟨w, hw⟩ := nonempty_sdiff_of_card_lt (by omega : B.card < A.card)
    rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase,
      mem_neighborFinset, mem_neighborFinset] at hw
    rcases hw with ⟨⟨hwb, hcw⟩, hnotB⟩
    have hwv : w ≠ v := fun h ↦ hvc_nmem (h ▸ (mem_neighborFinset K c w).mpr hcw)
    refine ⟨w, ?_⟩
    rw [TwoSwitch.isValid_iff]; dsimp only
    exact ⟨hbv.symm, hcv.symm, hwv.symm, hbc, hwb.symm, hcw.ne, hvb, hcw, hnvc,
      fun hbw ↦ hnotB ⟨hcw.ne.symm, hwv, hbw⟩⟩
  · have hbc_nmem : b ∉ K.neighborFinset c := fun h ↦ hadj_bc ((mem_neighborFinset K c b).mp h).symm
    have h1db : 1 ≤ d b := by
      rw [← hdeg b, ← card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨v, hvb_mem⟩
    let A := K.neighborFinset c
    let B := (K.neighborFinset b).erase v
    have hcardA : A.card = d c := by rw [card_neighborFinset_eq_degree, hdeg c]
    have hcardB : B.card = d b - 1 := by
      rw [Finset.card_erase_of_mem hvb_mem, card_neighborFinset_eq_degree, hdeg b]
    obtain ⟨w, hw⟩ := nonempty_sdiff_of_card_lt (by omega : B.card < A.card)
    rw [Finset.mem_sdiff, Finset.mem_erase, mem_neighborFinset, mem_neighborFinset] at hw
    rcases hw with ⟨hcw, hnotB⟩
    have hwv : w ≠ v := fun h ↦ hvc_nmem (h ▸ (mem_neighborFinset K c w).mpr hcw)
    have hwb : w ≠ b := fun h ↦ hbc_nmem (h ▸ (mem_neighborFinset K c w).mpr hcw)
    refine ⟨w, ?_⟩
    rw [TwoSwitch.isValid_iff]; dsimp only
    exact ⟨hbv.symm, hcv.symm, hwv.symm, hbc, hwb.symm, hcw.ne, hvb, hcw, hnvc,
      fun hbw ↦ hnotB ⟨hwv, hbw⟩⟩

private lemma exists_switchSeq_isCanonicalAt {V : Type*} [Fintype V] {d : V → ℕ}
    (v : V) (e : V ≃ Fin (Fintype.card V)) (K : SimpleGraph V) (hdK : HasDegreeSeq d K) :
    let score : V → ℕ := fun x ↦ d x * Fintype.card V + (e x : ℕ)
    ∃ (K' : SimpleGraph V) (θ : List (TwoSwitch V)),
      IsSwitchSeq K K' θ ∧ HasDegreeSeq d K' ∧ IsCanonicalAt v score K' := by
  intro score
  let M : ℕ := ∑ x : V, score x
  suffices hmain : ∀ (m : ℕ) (G : SimpleGraph V), HasDegreeSeq d G → M - neighborPot v score G = m →
      ∃ (K' : SimpleGraph V) (θ : List (TwoSwitch V)),
        IsSwitchSeq G K' θ ∧ HasDegreeSeq d K' ∧ IsCanonicalAt v score K' from
    hmain (M - neighborPot v score K) K hdK rfl
  intro m; induction m using Nat.strong_induction_on with | _ m ih =>
  intro G hdG hm
  by_cases hcan : IsCanonicalAt v score G
  · exact ⟨G, [], (isSwitchSeq_nil G G).mpr rfl, hdG, hcan⟩
  · dsimp only [IsCanonicalAt] at hcan; push Not at hcan
    obtain ⟨b, c, hvb, hcv, hnvc, hsc_le⟩ := hcan
    have hbc : b ≠ c := fun h ↦ hnvc (h ▸ hvb)
    have hsc_lt : score b < score c := Nat.lt_of_le_of_ne hsc_le (fun h ↦ hbc (score_inj d e h))
    obtain ⟨w, hval⟩ :=
      exists_valid_swap_of_adj_nonadj hdG hvb hcv hnvc (deg_le_of_score_le e hsc_le)
    let τ : TwoSwitch V := ⟨v, b, c, w⟩
    have hpot_lt : neighborPot v score G < neighborPot v score (τ.apply G) :=
      neighborPot_lt_apply score hval hsc_lt
    have hpot_le := neighborPot_le v score (τ.apply G)
    have hpotG_le := neighborPot_le v score G
    obtain ⟨K', θ, hθ, hdK', hcan'⟩ :=
      ih _ (by omega) (τ.apply G) (τ.hasDegreeSeq_apply hdG) rfl
    exact ⟨K', τ :: θ, (isSwitchSeq_cons G K' τ θ).mpr ⟨hval, hθ⟩, hdK', hcan'⟩

/-- **Berge's 2-Switch Theorem** (`\label{BergeTeo}`, Section 1, L148–150): any two finite graphs
with the same degree sequence can be transformed into one another by a finite sequence of valid
2-switches. -/
theorem exists_switchSeq_of_hasDegreeSeq {V : Type u} [Finite V] {d : V → ℕ}
    {G H : SimpleGraph V} (hG : HasDegreeSeq d G) (hH : HasDegreeSeq d H) :
    ∃ θ : List (TwoSwitch V), IsSwitchSeq G H θ := by
  suffices hmain : ∀ (n : ℕ) {W : Type u} [Finite W] {dW : W → ℕ}
      {G₁ G₂ : SimpleGraph W}, @Fintype.card W (Fintype.ofFinite W) = n →
      HasDegreeSeq dW G₁ → HasDegreeSeq dW G₂ →
      ∃ θ : List (TwoSwitch W), IsSwitchSeq G₁ G₂ θ from
    hmain (@Fintype.card V (Fintype.ofFinite V)) rfl hG hH
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro W _ dW G₁ G₂ hn hd₁ hd₂
  let _ : Fintype W := Fintype.ofFinite W
  by_cases hle2 : Fintype.card W ≤ 2
  · exact ⟨[], (isSwitchSeq_nil G₁ G₂).mpr (eq_of_hasDegreeSeq_of_card_le_two hle2 hd₁ hd₂)⟩
  · have hpos : 0 < Fintype.card W := by omega
    have : Nonempty W := Fintype.card_pos_iff.mp hpos
    let v : W := Classical.arbitrary W
    let e := Fintype.equivFin W
    obtain ⟨G', θ₁, hθ₁, hdG', hcanG'⟩ := exists_switchSeq_isCanonicalAt v e G₁ hd₁
    obtain ⟨H', θ₂, hθ₂, hdH', hcanH'⟩ := exists_switchSeq_isCanonicalAt v e G₂ hd₂
    have hsame := adj_iff_of_isCanonicalAt hdG' hdH' hcanG' hcanH'
    obtain ⟨d', hdG'S, hdH'S⟩ := hasDegreeSeq_induce_compl hdG' hdH' hsame
    let S : Set W := {v}ᶜ
    let _ : Fintype S := Fintype.ofFinite S
    have hcardS : @Fintype.card S (Fintype.ofFinite S) < n := by
      have h1 : Fintype.card S + 1 = Fintype.card W := card_induce_compl_add_one v
      have heq1 : @Fintype.card S (Fintype.ofFinite S) = Fintype.card S := by convert rfl
      have heq2 : @Fintype.card W (Fintype.ofFinite W) = Fintype.card W := by convert rfl
      omega
    obtain ⟨θ_mid, hθ_mid⟩ :=
      ih _ hcardS (G₁ := G'.induce S) (G₂ := H'.induce S) rfl hdG'S hdH'S
    have hlift : IsSwitchSeq G' H' (θ_mid.map fun τ ↦ ⟨τ.a.1, τ.b.1, τ.c.1, τ.d.1⟩) :=
      lift_switchSeq (fun x hx y ↦ (not_not.mp hx) ▸ hsame y) hθ_mid
    exact ⟨θ₁ ++ (θ_mid.map fun τ ↦ ⟨τ.a.1, τ.b.1, τ.c.1, τ.d.1⟩) ++ θ₂.reverse.map TwoSwitch.inv,
      (hθ₁.append hlift).append hθ₂.reverse⟩

/-- Paper-label alias for Theorem `\ref{BergeTeo}` (`exists_switchSeq_of_hasDegreeSeq`). -/
theorem BergeTeo {V : Type*} [Finite V] {d : V → ℕ} {G H : SimpleGraph V}
    (hG : HasDegreeSeq d G) (hH : HasDegreeSeq d H) :
    ∃ θ : List (TwoSwitch V), IsSwitchSeq G H θ :=
  exists_switchSeq_of_hasDegreeSeq hG hH

/-- Unconditional preconnectedness of the realization graph $\mathcal{G}(d)$ for every degree
sequence `d` on a finite vertex type `V` (even when `d` is not graphical). -/
theorem realizationGraph_preconnected {V : Type*} [Finite V] (d : V → ℕ) :
    (realizationGraph d).Preconnected := fun G H ↦
  (exists_switchSeq_of_hasDegreeSeq G.2 H.2).choose_spec.reachable_realizationGraph

/-- Connectedness of the realization graph $\mathcal{G}(d)$ whenever `d` has at least one
realization (Section 1, L156–158). -/
theorem realizationGraph_connected {V : Type*} [Finite V] (d : V → ℕ)
    [Nonempty (DegreeRealization d)] :
    (realizationGraph d).Connected :=
  ⟨realizationGraph_preconnected d⟩

/-- Connectedness of $\mathcal{G}(d)$ for any graphical degree sequence `d` on a finite vertex
type `V`. -/
theorem realizationGraph_connected_of_isGraphical {V : Type*} [Finite V] {d : V → ℕ}
    (hd : SimpleGraph.IsGraphical d) :
    (realizationGraph d).Connected := by
  have : Nonempty (DegreeRealization d) :=
    let ⟨G, hG⟩ := hd
    ⟨⟨G, (hasDegreeSeq_iff d G).mpr hG⟩⟩
  exact realizationGraph_connected d

end BergeTheorem

/-! ### 4. Taylor's Constrained 2-Switch Theorem -/

section TaylorTheorem

universe u

private lemma exists_two_degree_one_of_isTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    ∃ x₁ x₂ : V, x₁ ≠ x₂ ∧ T.degree x₁ = 1 ∧ T.degree x₂ = 1 := by
  classical
  have hpos : ∀ v : V, 1 ≤ T.degree v := fun v ↦ by
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hne⟩ := exists_ne v
    obtain ⟨p⟩ := hT.connected v w
    cases p with
    | nil => exact absurd rfl hne
    | @cons _ z _ hadj _ =>
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨z, (mem_neighborFinset T v z).mpr hadj⟩
  let L : Finset V := Finset.univ.filter fun v ↦ T.degree v = 1
  let M : Finset V := Finset.univ.filter fun v ↦ ¬ T.degree v = 1
  have hL_ge : 2 ≤ L.card := by
    have hsum_edges : ∑ v : V, T.degree v = 2 * Fintype.card V - 2 := by
      have hcardE : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
      rw [T.sum_degrees_eq_twice_card_edges]; omega
    have hsplit : ∑ v : V, T.degree v = ∑ v ∈ L, T.degree v + ∑ v ∈ M, T.degree v :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun v ↦ T.degree v = 1)
        (fun v ↦ T.degree v)).symm
    have hcard_sum : L.card + M.card = Fintype.card V := by
      have hs := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun v ↦ T.degree v = 1) (fun _ ↦ (1 : ℕ))
      simpa [L, M] using hs
    have hsum1 : ∑ v ∈ L, T.degree v = L.card := by
      calc ∑ v ∈ L, T.degree v = ∑ _v ∈ L, 1 :=
            Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
        _ = L.card := by simp
    have hsum2 : 2 * M.card ≤ ∑ v ∈ M, T.degree v := by
      have hge2 : ∀ v ∈ M, 2 ≤ T.degree v := fun v hv ↦ by
        have hv1 := (Finset.mem_filter.mp hv).2
        have := hpos v; omega
      calc 2 * M.card = ∑ _v ∈ M, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ M, T.degree v := Finset.sum_le_sum hge2
    omega
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
  exact ⟨x₁, x₂, hne, (Finset.mem_filter.mp hx₁).2, (Finset.mem_filter.mp hx₂).2⟩

private lemma exists_two_adj_of_mem_path_support {V : Type*} {G : SimpleGraph V} {v a b : V}
    {p : G.Walk a b} (hp : p.IsPath) (ha : a ≠ v) (hb : b ≠ v) (hv : v ∈ p.support) :
    ∃ z₁ z₂ : V, z₁ ≠ z₂ ∧ G.Adj v z₁ ∧ G.Adj v z₂ := by
  induction p with
  | nil => exact absurd (List.mem_singleton.mp hv) ha.symm
  | @cons x m y hadj rest ih =>
    rcases List.mem_cons.mp hv with rfl | hrest
    · exact absurd rfl ha
    · by_cases hmv : m = v
      · subst hmv
        cases rest with
        | nil => exact absurd rfl hb
        | @cons _ m₂ _ hadj₂ rest₂ =>
          refine ⟨x, m₂, ?_, hadj.symm, hadj₂⟩
          intro hxm₂
          have hnodup := hp.support_nodup
          simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup
          exact hnodup.1 (Or.inr (hxm₂ ▸ rest₂.start_mem_support))
      · exact ih hp.of_cons hmv hb hrest

private lemma connected_induce_compl_of_degree_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {v : V} (hv : G.degree v = 1)
    (hcard : 2 ≤ Fintype.card V) :
    (G.induce ({v}ᶜ : Set V)).Connected := by
  classical
  have hS_ne : Nonempty ({v}ᶜ : Set V) := by
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hw⟩ := exists_ne v
    exact ⟨⟨w, hw⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨p, hp⟩ := (hG x.1 y.1).exists_isPath
  have hv_nmem : v ∉ p.support := fun hv_mem ↦ by
    obtain ⟨z₁, z₂, hne, hz₁, hz₂⟩ := exists_two_adj_of_mem_path_support hp x.2 y.2 hv_mem
    have hsub : ({z₁, z₂} : Finset V) ⊆ G.neighborFinset v := fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact (mem_neighborFinset G v z).mpr hz₁
      · exact (mem_neighborFinset G v z).mpr ((Finset.mem_singleton.mp hz) ▸ hz₂)
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hne, card_neighborFinset_eq_degree, hv] at this; omega
  exact ⟨(p.induce ({v}ᶜ : Set V) fun z hz hzv ↦ hv_nmem (hzv ▸ hz)).copy
    (Subtype.ext rfl) (Subtype.ext rfl)⟩

private lemma two_le_degree_of_adj_degree_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hcard : 3 ≤ Fintype.card V)
    {v b : V} (hv : G.degree v = 1) (hvb : G.Adj v b) : 2 ≤ G.degree b := by
  classical
  have hpos : 1 ≤ G.degree b := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset G b v).mpr hvb.symm⟩
  by_contra hlt
  have hb1 : G.degree b = 1 := by omega
  have hNv : G.neighborFinset v = {b} :=
    (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr ((mem_neighborFinset G v b).mpr hvb))
      (by rw [card_neighborFinset_eq_degree, hv, Finset.card_singleton])).symm
  have hNb : G.neighborFinset b = {v} :=
    (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr ((mem_neighborFinset G b v).mpr hvb.symm))
      (by rw [card_neighborFinset_eq_degree, hb1, Finset.card_singleton])).symm
  have htrap : ∀ {x y : V} (w : G.Walk x y), (x = v ∨ x = b) → (y = v ∨ y = b) := by
    intro x y w
    induction w with
    | nil => exact id
    | @cons a m _ hadj _ ih =>
      intro ha; apply ih
      rcases ha with rfl | rfl
      · right; exact Finset.mem_singleton.mp (hNv ▸ (mem_neighborFinset G a m).mpr hadj)
      · left; exact Finset.mem_singleton.mp (hNb ▸ (mem_neighborFinset G a m).mpr hadj)
  have hex : ∃ z : V, z ≠ v ∧ z ≠ b := by
    by_contra! hall
    have hsub : (Finset.univ : Finset V) ⊆ {v, b} := fun z _ ↦ by
      by_cases hzv : z = v
      · exact Finset.mem_insert.mpr (Or.inl hzv)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (hall z hzv)))
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le v {b})
    rw [Finset.card_univ, Finset.card_singleton] at hle; omega
  obtain ⟨z, hzv, hzb⟩ := hex
  obtain ⟨w⟩ := hG v z
  rcases htrap w (Or.inl rfl) with rfl | rfl <;> contradiction

private lemma eq_of_mem_path_edges_end {V : Type*} {G : SimpleGraph V} {b c x w : V}
    {p : G.Walk b c} (hp : p.IsPath) (hx : s(c, x) ∈ p.edges) (hw : s(c, w) ∈ p.edges) :
    x = w := by
  let q := p.reverse
  have hq : q.IsPath := hp.reverse
  have hx' : s(c, x) ∈ q.edges := by simpa [q, Walk.edges_reverse] using hx
  have hw' : s(c, w) ∈ q.edges := by simpa [q, Walk.edges_reverse] using hw
  cases hq_eq : q with
  | nil => simp [hq_eq] at hx'
  | @cons _ m _ hadj rest =>
    have hq' : (Walk.cons hadj rest).IsPath := hq_eq ▸ hq
    have hc_nmem : c ∉ rest.support := ((Walk.cons_isPath_iff hadj rest).mp hq').2
    have hnot_rest (z : V) : s(c, z) ∉ rest.edges := fun hmem ↦
      hc_nmem (Walk.fst_mem_support_of_mem_edges _ hmem)
    rw [hq_eq, Walk.edges_cons, List.mem_cons] at hx' hw'
    have hxm := hx'.resolve_right (hnot_rest x)
    have hwm := hw'.resolve_right (hnot_rest w)
    rcases Sym2.eq_iff.mp hxm with ⟨_, rfl⟩ | ⟨hcm, _⟩
    · rcases Sym2.eq_iff.mp hwm with ⟨_, rfl⟩ | ⟨hcm', _⟩
      · rfl
      · exact absurd hcm' hadj.ne
    · exact absurd hcm hadj.ne

private lemma exists_bridgeFree_swap {V : Type*} [Fintype V] {K : SimpleGraph V}
    [DecidableRel K.Adj] {v b c : V}
    (hK₀ : (K.induce ({v}ᶜ : Set V)).Connected)
    (hbv : b ≠ v) (hcv : c ≠ v) (hbc : b ≠ c)
    (hvb : K.Adj v b) (hnvc : ¬ K.Adj v c)
    (hdeg : K.degree b ≤ K.degree c) (hc2 : 2 ≤ K.degree c) :
    ∃ w : V, let τ : TwoSwitch V := ⟨v, b, c, w⟩
      τ.IsValid K ∧ ((τ.apply K).induce ({v}ᶜ : Set V)).Connected ∧ (τ.apply K).Connected := by
  classical
  let S : Set V := {v}ᶜ
  let K₀ := K.induce S
  let b₀ : S := ⟨b, hbv⟩
  let c₀ : S := ⟨c, hcv⟩
  have hb₀c₀ : b₀ ≠ c₀ := Subtype.coe_ne_coe.mp hbc
  have hdeg_c₀ : K₀.degree c₀ = K.degree c := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x _ ↦ x.1)
      (fun x hx ↦ (mem_neighborFinset K c x.1).mpr
        (induce_adj.mp ((mem_neighborFinset K₀ c₀ x).mp hx)))
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ?_)
    have hxc : K.Adj c x := (mem_neighborFinset K c x).mp hx
    have hxv : x ≠ v := fun h ↦ hnvc (h ▸ hxc.symm)
    exact ⟨⟨x, hxv⟩, (mem_neighborFinset K₀ c₀ ⟨x, hxv⟩).mpr hxc, rfl⟩
  have hdeg_b₀ : K₀.degree b₀ = K.degree b - 1 := by
    have hvb_mem : v ∈ K.neighborFinset b := (mem_neighborFinset K b v).mpr hvb.symm
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
      ← Finset.card_erase_of_mem hvb_mem]
    refine Finset.card_bij (fun x _ ↦ x.1)
      (fun x hx ↦ Finset.mem_erase.mpr ⟨x.2, (mem_neighborFinset K b x.1).mpr
        (induce_adj.mp ((mem_neighborFinset K₀ b₀ x).mp hx))⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ?_)
    rcases Finset.mem_erase.mp hx with ⟨hxv, hbx⟩
    exact ⟨⟨x, hxv⟩,
      (mem_neighborFinset K₀ b₀ ⟨x, hxv⟩).mpr ((mem_neighborFinset K b x).mp hbx), rfl⟩
  let Cand : Finset S := K₀.neighborFinset c₀ \ insert b₀ (K₀.neighborFinset b₀)
  have hCand_ne : Cand.Nonempty := by
    by_cases hadj : K₀.Adj b₀ c₀
    · have hb_mem : b₀ ∈ K₀.neighborFinset c₀ := (mem_neighborFinset K₀ c₀ b₀).mpr hadj.symm
      have hc_mem : c₀ ∈ K₀.neighborFinset b₀ := (mem_neighborFinset K₀ b₀ c₀).mpr hadj
      have h2db : 2 ≤ K.degree b := by
        have hpos : 1 ≤ K₀.degree b₀ := by
          rw [← card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨c₀, hc_mem⟩
        omega
      have hsub : (K₀.neighborFinset c₀).erase b₀ \ (K₀.neighborFinset b₀).erase c₀ ⊆ Cand := by
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hx1, hx2⟩
        rcases Finset.mem_erase.mp hx1 with ⟨hxb, hxc⟩
        refine Finset.mem_sdiff.mpr ⟨hxc, fun hmem ↦ ?_⟩
        rcases Finset.mem_insert.mp hmem with rfl | hxB
        · exact hxb rfl
        · exact hx2 (Finset.mem_erase.mpr ⟨((mem_neighborFinset K₀ c₀ x).mp hxc).ne.symm, hxB⟩)
      have hne_sub := nonempty_sdiff_of_card_lt (A := (K₀.neighborFinset c₀).erase b₀)
        (B := (K₀.neighborFinset b₀).erase c₀) (by
          rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem hc_mem,
            card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hdeg_c₀, hdeg_b₀]
          omega)
      exact hne_sub.mono hsub
    · have hb_nmem : b₀ ∉ K₀.neighborFinset c₀ := fun h ↦
        hadj ((mem_neighborFinset K₀ c₀ b₀).mp h).symm
      have h1db : 1 ≤ K.degree b := by
        rw [← card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset K b v).mpr hvb.symm⟩
      have hsub : K₀.neighborFinset c₀ \ K₀.neighborFinset b₀ ⊆ Cand := fun x hx ↦ by
        rcases Finset.mem_sdiff.mp hx with ⟨hxc, hxb⟩
        refine Finset.mem_sdiff.mpr ⟨hxc, fun hmem ↦ ?_⟩
        rcases Finset.mem_insert.mp hmem with rfl | hxB
        · exact hb_nmem hxc
        · exact hxb hxB
      have hne_sub := nonempty_sdiff_of_card_lt (A := K₀.neighborFinset c₀)
        (B := K₀.neighborFinset b₀) (by
          rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hdeg_c₀, hdeg_b₀]
          omega)
      exact hne_sub.mono hsub
  have hreach_ex : ∃ w₀ ∈ Cand, (K₀.deleteEdges {s(c₀, w₀)}).Reachable b₀ c₀ := by
    obtain ⟨p, hp⟩ := (hK₀ b₀ c₀).exists_isPath
    by_cases hex : ∃ w₀ ∈ Cand, s(c₀, w₀) ∉ p.edges
    · obtain ⟨w₀, hw₀, hnot⟩ := hex
      exact ⟨w₀, hw₀, ⟨p.toDeleteEdges {s(c₀, w₀)} fun e he hmem ↦
        hnot ((Set.mem_singleton_iff.mp hmem) ▸ he)⟩⟩
    · push Not at hex
      obtain ⟨x₀, hx₀⟩ := hCand_ne
      have hCand_eq : ∀ w₀ ∈ Cand, w₀ = x₀ := fun w₀ hw₀ ↦
        eq_of_mem_path_edges_end hp (hex w₀ hw₀) (hex x₀ hx₀)
      have hex_y₀ : ∃ y₀ ∈ K₀.neighborFinset c₀, y₀ ≠ x₀ := by
        by_contra! hall
        have hle := Finset.card_le_one.mpr fun a ha b' hb' ↦ (hall a ha).trans (hall b' hb').symm
        rw [card_neighborFinset_eq_degree, hdeg_c₀] at hle; omega
      obtain ⟨y₀, hy₀_mem, hy₀_ne⟩ := hex_y₀
      have hy₀_in : y₀ ∈ insert b₀ (K₀.neighborFinset b₀) := by
        by_contra hnot
        exact hy₀_ne (hCand_eq y₀ (Finset.mem_sdiff.mpr ⟨hy₀_mem, hnot⟩))
      have hx₀_ne_b₀ : x₀ ≠ b₀ := fun h ↦
        (Finset.mem_sdiff.mp hx₀).2 (h ▸ Finset.mem_insert_self b₀ (K₀.neighborFinset b₀))
      have hcy₀_adj : K₀.Adj c₀ y₀ := (mem_neighborFinset K₀ c₀ y₀).mp hy₀_mem
      refine ⟨x₀, hx₀, ?_⟩
      rcases Finset.mem_insert.mp hy₀_in with rfl | hy₀_b
      · have hne : s(b₀, c₀) ≠ s(c₀, x₀) := by
          rw [ne_eq, Sym2.eq_iff]
          rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> [exact hb₀c₀ h1; exact hx₀_ne_b₀ h1.symm]
        exact (deleteEdges_adj.mpr ⟨hcy₀_adj.symm, hne⟩).reachable
      · have hby₀_adj : K₀.Adj b₀ y₀ := (mem_neighborFinset K₀ b₀ y₀).mp hy₀_b
        have hne1 : s(b₀, y₀) ≠ s(c₀, x₀) := by
          rw [ne_eq, Sym2.eq_iff]
          rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> [exact hb₀c₀ h1; exact hx₀_ne_b₀ h1.symm]
        have hne2 : s(y₀, c₀) ≠ s(c₀, x₀) := by
          rw [ne_eq, Sym2.eq_iff]
          rintro (⟨h1, h2⟩ | ⟨h1, _⟩) <;> [exact hy₀_ne (h1.trans h2); exact hy₀_ne h1]
        exact (deleteEdges_adj.mpr ⟨hby₀_adj, hne1⟩).reachable.trans
          (deleteEdges_adj.mpr ⟨hcy₀_adj.symm, hne2⟩).reachable
  obtain ⟨w₀, hw₀_cand, hreach_del⟩ := hreach_ex
  let w : V := w₀.1
  let τ : TwoSwitch V := ⟨v, b, c, w⟩
  have hw₀_nset := Finset.mem_sdiff.mp hw₀_cand
  have hcw : K.Adj c w := (mem_neighborFinset K₀ c₀ w₀).mp hw₀_nset.1
  have hwb : w ≠ b := fun h ↦ hw₀_nset.2 (Finset.mem_insert.mpr (Or.inl (Subtype.ext h)))
  have hnbw : ¬ K.Adj b w := fun hbw ↦
    hw₀_nset.2 (Finset.mem_insert_of_mem ((mem_neighborFinset K₀ b₀ w₀).mpr hbw))
  have hval : τ.IsValid K := by
    rw [TwoSwitch.isValid_iff]; dsimp only [τ]
    exact ⟨hbv.symm, hcv.symm, Ne.symm w₀.2, hbc, hwb.symm, hcw.ne, hvb, hcw, hnvc, hnbw⟩
  have hK₀' : ((τ.apply K).induce S).Connected := by
    let K₀' := (τ.apply K).induce S
    have hle_del : K₀.deleteEdges {s(c₀, w₀)} ≤ K₀' := fun x y hxy ↦ by
      rcases deleteEdges_adj.mp hxy with ⟨hxy₀, hne_cw⟩
      rw [induce_adj, τ.adj_apply_of_isValid hval]; dsimp only [τ]
      refine Or.inl ⟨hxy₀, ?_, ?_⟩
      · rw [ne_eq, Sym2.eq_iff]; rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> [exact x.2 h1; exact y.2 h2]
      · rw [ne_eq, Sym2.eq_iff]; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hne_cw (Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩))
        · exact hne_cw (Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩))
    have hadj_bw : K₀'.Adj b₀ w₀ := by
      rw [induce_adj, τ.adj_apply_of_isValid hval]; dsimp only [τ]; exact Or.inr (Or.inr rfl)
    have hreach_cw : K₀'.Reachable c₀ w₀ := (hreach_del.mono hle_del).symm.trans hadj_bw.reachable
    have hreach_mono : ∀ x y : S, K₀.Adj x y → K₀'.Reachable x y := fun x y hxy ↦ by
      by_cases heq : s(x, y) = s(c₀, w₀)
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hreach_cw
        · exact hreach_cw.symm
      · exact (hle_del (deleteEdges_adj.mpr ⟨hxy, heq⟩)).reachable
    have : Nonempty S := ⟨b₀⟩
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨p⟩ := hK₀ x y
    induction p with
    | nil => exact .rfl
    | @cons a m _ hadj _ ih => exact (hreach_mono a m hadj).trans ih
  have hvc' : (τ.apply K).Adj v c := by
    rw [τ.adj_apply_of_isValid hval]; exact Or.inr (Or.inl rfl)
  exact ⟨w, hval, hK₀', connected_of_induce_compl_of_exists_adj hK₀' ⟨c, hcv, hvc'⟩⟩

private lemma not_isAcyclic_induce_component {V : Type*} [Fintype V] {K : SimpleGraph V}
    [DecidableRel K.Adj] (hK : K.Connected) {v : V}
    (h2 : ∀ x : V, 2 ≤ K.degree x) (hmin : ∀ x : V, K.degree v ≤ K.degree x)
    {C₁ C₂ : (K.induce ({v}ᶜ : Set V)).ConnectedComponent} (hne : C₁ ≠ C₂) :
    ¬ ((K.induce ({v}ᶜ : Set V)).induce C₁.supp).IsAcyclic := by
  classical
  let S : Set V := {v}ᶜ
  let K₀ := K.induce S
  let T₁ := K₀.induce C₁.supp
  intro hAcyc
  have hT₁_conn : T₁.Connected := by
    have : Nonempty C₁.supp := C₁.nonempty_supp.to_subtype
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨p⟩ := C₁.reachable_of_mem_supp a.2 b.2
    have hsupp : ∀ z ∈ p.support, z ∈ C₁.supp := fun z hz ↦
      (ConnectedComponent.mem_supp_iff C₁ z).mpr
        ((ConnectedComponent.sound (p.takeUntil z hz).reachable.symm).trans
          ((ConnectedComponent.mem_supp_iff C₁ a.1).mp a.2))
    exact ⟨(p.induce C₁.supp hsupp).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
  have hdeg_T₁ (x : C₁.supp) : T₁.degree x = K₀.degree x.1 := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun z _ ↦ z.1)
      (fun z hz ↦ (mem_neighborFinset K₀ x.1 z.1).mpr ((mem_neighborFinset T₁ x z).mp hz))
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun z hz ↦ ?_)
    have hxz : K₀.Adj x.1 z := (mem_neighborFinset K₀ x.1 z).mp hz
    have hz_mem : z ∈ C₁.supp :=
      (ConnectedComponent.mem_supp_iff C₁ z).mpr
        ((ConnectedComponent.sound hxz.symm.reachable).trans
          ((ConnectedComponent.mem_supp_iff C₁ x.1).mp x.2))
    exact ⟨⟨z, hz_mem⟩, (mem_neighborFinset T₁ x ⟨z, hz_mem⟩).mpr hxz, rfl⟩
  have hdeg_K₀ (x : S) : K.degree x.1 ≤ K₀.degree x + 1 := by
    have hsub : (K.neighborFinset x.1).erase v ⊆
        Finset.map ⟨Subtype.val, Subtype.val_injective⟩ (K₀.neighborFinset x) := by
      intro z hz; rcases Finset.mem_erase.mp hz with ⟨hzv, hxz⟩
      exact Finset.mem_map.mpr ⟨⟨z, hzv⟩,
        (mem_neighborFinset K₀ x ⟨z, hzv⟩).mpr ((mem_neighborFinset K x.1 z).mp hxz), rfl⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_map, card_neighborFinset_eq_degree] at hle
    have hcard_er : K.degree x.1 ≤ ((K.neighborFinset x.1).erase v).card + 1 := by
      rw [← card_neighborFinset_eq_degree]
      by_cases hv_mem : v ∈ K.neighborFinset x.1
      · rw [Finset.card_erase_of_mem hv_mem]; have := Finset.card_pos.mpr ⟨v, hv_mem⟩; omega
      · rw [Finset.erase_eq_of_notMem hv_mem]; omega
    omega
  have hcard_ge2 : 2 ≤ Fintype.card C₁.supp := by
    by_contra hlt
    obtain ⟨a, ha⟩ := C₁.nonempty_supp
    let a₀ : C₁.supp := ⟨a, ha⟩
    have hdeg0 : T₁.degree a₀ = 0 := by
      rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero]
      ext z; simp only [Finset.notMem_empty, iff_false]; intro hz
      have := Fintype.one_lt_card_iff.mpr
        ⟨z, a₀, (T₁.ne_of_adj ((mem_neighborFinset T₁ a₀ z).mp hz)).symm⟩
      omega
    have := hdeg_T₁ a₀; have := hdeg_K₀ a₀.1; have := h2 a₀.1.1; omega
  obtain ⟨x₁, x₂, hxne, hx₁, hx₂⟩ :=
    exists_two_degree_one_of_isTree ⟨hT₁_conn, hAcyc⟩ hcard_ge2
  have hadj_v (x : C₁.supp) (hx : T₁.degree x = 1) : K.Adj v x.1.1 := by
    by_contra hnv
    have hsub : K.neighborFinset x.1.1 ⊆
        Finset.map ⟨Subtype.val, Subtype.val_injective⟩ (K₀.neighborFinset x.1) := by
      intro z hz
      have hxz : K.Adj x.1.1 z := (mem_neighborFinset K x.1.1 z).mp hz
      have hzv : z ≠ v := fun h ↦ hnv (h ▸ hxz.symm)
      exact Finset.mem_map.mpr ⟨⟨z, hzv⟩, (mem_neighborFinset K₀ x.1 ⟨z, hzv⟩).mpr hxz, rfl⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
      ← hdeg_T₁ x, hx] at hle
    have := h2 x.1.1; omega
  have hdv_eq2 : K.degree v = 2 := by
    have := hmin x₁.1.1; have := hdeg_K₀ x₁.1; have := hdeg_T₁ x₁; have := h2 v; omega
  have hx12_v_ne : x₁.1.1 ≠ x₂.1.1 := fun h ↦ hxne (Subtype.ext (Subtype.ext h))
  have hNv : K.neighborFinset v = {x₁.1.1, x₂.1.1} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · exact (mem_neighborFinset K v _).mpr (hadj_v x₁ hx₁)
      · exact (Finset.mem_singleton.mp hz) ▸ (mem_neighborFinset K v _).mpr (hadj_v x₂ hx₂)
    · rw [Finset.card_pair hx12_v_ne, card_neighborFinset_eq_degree, hdv_eq2]
  obtain ⟨y, hy⟩ := C₂.nonempty_supp
  let S₂ : Set V := {u : V | ∃ p : S, p ∈ C₂.supp ∧ p.1 = u}
  have hcross : ∀ {a b : V} (w : K.Walk a b), a ∈ S₂ → b ∉ S₂ →
      ∃ u ∈ S₂, ∃ z ∉ S₂, K.Adj u z := by
    intro a b w; induction w with
    | nil => intro ha hb; exact absurd ha hb
    | @cons a m _ hadj _ ih =>
      intro ha hb; by_cases hm : m ∈ S₂ <;> [exact ih hm hb; exact ⟨a, ha, m, hm, hadj⟩]
  obtain ⟨w⟩ := hK y.1 v
  obtain ⟨u, ⟨p, hpC₂, rfl⟩, z, hzS₂, huz⟩ :=
    hcross w ⟨y, hy, rfl⟩ (by rintro ⟨p, _, hpv⟩; exact p.2 hpv)
  have hzv : z = v := by
    by_contra hzv_ne
    have hadj_K₀ : K₀.Adj p ⟨z, hzv_ne⟩ := huz
    have hzC₂ : ⟨z, hzv_ne⟩ ∈ C₂.supp :=
      (ConnectedComponent.mem_supp_iff C₂ ⟨z, hzv_ne⟩).mpr
        ((ConnectedComponent.sound hadj_K₀.symm.reachable).trans
          ((ConnectedComponent.mem_supp_iff C₂ p).mp hpC₂))
    exact hzS₂ ⟨⟨z, hzv_ne⟩, hzC₂, rfl⟩
  have hvu_mem : p.1 ∈ K.neighborFinset v := (mem_neighborFinset K v p.1).mpr (hzv ▸ huz.symm)
  rw [hNv, Finset.mem_insert, Finset.mem_singleton] at hvu_mem
  have hpC₁ : p ∈ C₁.supp := by
    rcases hvu_mem with h | h <;> [exact Subtype.ext h ▸ x₁.2; exact Subtype.ext h ▸ x₂.2]
  exact hne (((ConnectedComponent.mem_supp_iff C₁ p).mp hpC₁).symm.trans
    ((ConnectedComponent.mem_supp_iff C₂ p).mp hpC₂))

private lemma make_induce_compl_connected {V : Type*} [Finite V] {d : V → ℕ}
    (v : V) (h2 : ∀ x : V, 2 ≤ d x) (hmin : ∀ x : V, d v ≤ d x)
    (K : SimpleGraph V) (hK : K.Connected) (hdK : HasDegreeSeq d K) :
    ∃ (K₁ : SimpleGraph V) (θ : List (TwoSwitch V)),
      IsConstrainedSwitchSeq SimpleGraph.Connected K K₁ θ ∧
      (K₁.induce ({v}ᶜ : Set V)).Connected ∧ HasDegreeSeq d K₁ ∧
      ∀ u : V, K₁.Adj v u ↔ K.Adj v u := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let S : Set V := {v}ᶜ
  suffices hmain : ∀ (k : ℕ) (G : SimpleGraph V), G.Connected → HasDegreeSeq d G →
      Fintype.card (G.induce S).ConnectedComponent = k →
      ∃ (K₁ : SimpleGraph V) (θ : List (TwoSwitch V)),
        IsConstrainedSwitchSeq SimpleGraph.Connected G K₁ θ ∧
        (K₁.induce S).Connected ∧ HasDegreeSeq d K₁ ∧
        ∀ u : V, K₁.Adj v u ↔ G.Adj v u from
    hmain (Fintype.card (K.induce S).ConnectedComponent) K hK hdK rfl
  intro k; induction k using Nat.strong_induction_on with | _ k ih =>
  intro G hG hdG hk
  have hS_ne : Nonempty S := by
    have hlt : d v < Fintype.card V := hdG.isGraphical.lt_card v
    have h2v := h2 v
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hw⟩ := exists_ne v
    exact ⟨⟨w, hw⟩⟩
  by_cases hG₀ : (G.induce S).Connected
  · exact ⟨G, [], (isConstrainedSwitchSeq_nil _ _ _).mpr ⟨hG, rfl⟩, hG₀, hdG, fun _ ↦ Iff.rfl⟩
  · let G₀ := G.induce S
    have hnot_pre : ¬ G₀.Preconnected := fun hp ↦ hG₀ ⟨hp⟩
    rw [Preconnected] at hnot_pre; push Not at hnot_pre
    obtain ⟨x₀, y₀, hnr⟩ := hnot_pre
    let C₁ := G₀.connectedComponentMk x₀
    let C₂ := G₀.connectedComponentMk y₀
    have hne : C₁ ≠ C₂ := fun h ↦ hnr (ConnectedComponent.exact h)
    have hdegG : ∀ x : V, G.degree x = d x := (hasDegreeSeq_iff_degree d G).mp hdG
    have hnotA₁ := not_isAcyclic_induce_component hG
      (fun x ↦ hdegG x ▸ h2 x) (fun x ↦ hdegG v ▸ hdegG x ▸ hmin x) hne
    have hnotA₂ := not_isAcyclic_induce_component hG
      (fun x ↦ hdegG x ▸ h2 x) (fun x ↦ hdegG v ▸ hdegG x ▸ hmin x) hne.symm
    let T₁ := G₀.induce C₁.supp
    let T₂ := G₀.induce C₂.supp
    rw [isAcyclic_iff_forall_adj_isBridge] at hnotA₁ hnotA₂; push Not at hnotA₁ hnotA₂
    obtain ⟨a₁', b₁', hadj₁, hnb₁⟩ := hnotA₁
    obtain ⟨a₂', b₂', hadj₂, hnb₂⟩ := hnotA₂
    let a₁ := a₁'.1; let b₁ := b₁'.1; let a₂ := a₂'.1; let b₂ := b₂'.1
    let τ : TwoSwitch V := ⟨a₁.1, b₁.1, a₂.1, b₂.1⟩
    have hC_nr : ∀ p ∈ C₁.supp, ∀ q ∈ C₂.supp, ¬ G₀.Reachable p q := fun p hp q hq hr ↦
      hne (((ConnectedComponent.mem_supp_iff C₁ p).mp hp).symm.trans
        ((ConnectedComponent.sound hr).trans ((ConnectedComponent.mem_supp_iff C₂ q).mp hq)))
    have hval : τ.IsValid G := by
      rw [TwoSwitch.isValid_iff]; dsimp only [τ]
      have hne_pair : ∀ p ∈ C₁.supp, ∀ q ∈ C₂.supp, p.1 ≠ q.1 := fun p hp q hq h ↦
        hC_nr p hp q hq (Subtype.ext h ▸ .rfl)
      have hnad_pair : ∀ p ∈ C₁.supp, ∀ q ∈ C₂.supp, ¬ G.Adj p.1 q.1 := fun p hp q hq h ↦
        hC_nr p hp q hq (induce_adj.mpr h : G₀.Adj p q).reachable
      exact ⟨fun h ↦ hadj₁.ne (Subtype.ext (Subtype.ext h)),
        hne_pair a₁ a₁'.2 a₂ a₂'.2, hne_pair a₁ a₁'.2 b₂ b₂'.2,
        hne_pair b₁ b₁'.2 a₂ a₂'.2, hne_pair b₁ b₁'.2 b₂ b₂'.2,
        fun h ↦ hadj₂.ne (Subtype.ext (Subtype.ext h)),
        hadj₁, hadj₂, hnad_pair a₁ a₁'.2 a₂ a₂'.2, hnad_pair b₁ b₁'.2 b₂ b₂'.2⟩
    let G' := τ.apply G
    let G₀' := G'.induce S
    have hle_G₀' : ∀ x y : S, G₀.Adj x y →
        s(x, y) ≠ s(a₁, b₁) → s(x, y) ≠ s(a₂, b₂) → G₀'.Adj x y := by
      intro x y hxy hne1 hne2
      rw [induce_adj, τ.adj_apply_of_isValid hval]; dsimp only [τ]
      refine Or.inl ⟨hxy, ?_, ?_⟩
      · rw [ne_eq, Sym2.eq_iff]; rintro (⟨h1, h2'⟩ | ⟨h1, h2'⟩)
        · exact hne1 (Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2'⟩))
        · exact hne1 (Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2'⟩))
      · rw [ne_eq, Sym2.eq_iff]; rintro (⟨h1, h2'⟩ | ⟨h1, h2'⟩)
        · exact hne2 (Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2'⟩))
        · exact hne2 (Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2'⟩))
    have hreach_del₁ : (T₁.deleteEdges {s(a₁', b₁')}).Reachable a₁' b₁' :=
      by_contra fun hnr ↦ hnb₁ (isBridge_iff.mpr hnr)
    have hreach₁ : G₀'.Reachable a₁ b₁ := by
      obtain ⟨w⟩ := hreach_del₁
      refine w.recOn (motive := fun x y _ ↦ G₀'.Reachable x.1 y.1) .rfl ?_
      intro x y _ hadj _ ih'
      rcases deleteEdges_adj.mp hadj with ⟨hxy_T₁, hne_T₁⟩
      have hne_1 : s(x.1, y.1) ≠ s(a₁, b₁) := by
        rw [ne_eq, Sym2.eq_iff]; rintro (⟨h1, h2'⟩ | ⟨h1, h2'⟩)
        · exact hne_T₁ (Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2'⟩))
        · exact hne_T₁ (Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2'⟩))
      have hne_2 : s(x.1, y.1) ≠ s(a₂, b₂) := by
        rw [ne_eq, Sym2.eq_iff]; rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hC_nr x.1 x.2 a₂ a₂'.2 (h1 ▸ .rfl)
        · exact hC_nr x.1 x.2 b₂ b₂'.2 (h1 ▸ .rfl)
      exact (hle_G₀' x.1 y.1 hxy_T₁ hne_1 hne_2).reachable.trans ih'
    have hreach_del₂ : (T₂.deleteEdges {s(a₂', b₂')}).Reachable a₂' b₂' :=
      by_contra fun hnr ↦ hnb₂ (isBridge_iff.mpr hnr)
    have hreach₂ : G₀'.Reachable a₂ b₂ := by
      obtain ⟨w⟩ := hreach_del₂
      refine w.recOn (motive := fun x y _ ↦ G₀'.Reachable x.1 y.1) .rfl ?_
      intro x y _ hadj _ ih'
      rcases deleteEdges_adj.mp hadj with ⟨hxy_T₂, hne_T₂⟩
      have hne_1 : s(x.1, y.1) ≠ s(a₁, b₁) := by
        rw [ne_eq, Sym2.eq_iff]; rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hC_nr a₁ a₁'.2 x.1 x.2 (h1 ▸ .rfl)
        · exact hC_nr b₁ b₁'.2 x.1 x.2 (h1 ▸ .rfl)
      have hne_2 : s(x.1, y.1) ≠ s(a₂, b₂) := by
        rw [ne_eq, Sym2.eq_iff]; rintro (⟨h1, h2'⟩ | ⟨h1, h2'⟩)
        · exact hne_T₂ (Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2'⟩))
        · exact hne_T₂ (Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2'⟩))
      exact (hle_G₀' x.1 y.1 hxy_T₂ hne_1 hne_2).reachable.trans ih'
    have hreach_mono : ∀ x y : S, G₀.Reachable x y → G₀'.Reachable x y := fun x y hr ↦ by
      obtain ⟨w⟩ := hr
      induction w with
      | nil => exact .rfl
      | @cons p q _ hadj _ ih' =>
        refine .trans ?_ ih'
        by_cases h1 : s(p, q) = s(a₁, b₁)
        · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hreach₁
          · exact hreach₁.symm
        · by_cases h2' : s(p, q) = s(a₂, b₂)
          · rcases Sym2.eq_iff.mp h2' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hreach₂
            · exact hreach₂.symm
          · exact (hle_G₀' p q hadj h1 h2').reachable
    have hv_same : ∀ u : V, G'.Adj v u ↔ G.Adj v u := fun u ↦ by
      have hne_v : ∀ p q : S, s(v, u) ≠ s(p.1, q.1) := fun p q h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨hp, _⟩ | ⟨hq, _⟩ <;> [exact p.2 hp.symm; exact q.2 hq.symm]
      rw [τ.adj_apply_of_isValid hval]; dsimp only [τ]
      simp [hne_v a₁ b₁, hne_v a₂ b₂, hne_v a₁ a₂, hne_v b₁ b₂]
    have hG' : G'.Connected := by
      have : Nonempty V := ⟨v⟩
      have hex_z : ∀ {a b : V} (w : G.Walk a b) (ha : a ≠ v), b = v →
          ∃ z : S, G₀.Reachable ⟨a, ha⟩ z ∧ G.Adj z.1 v := by
        intro a b w; induction w with
        | nil => intro ha hb; exact absurd hb ha
        | @cons p q _ hadj _ ih' =>
          intro hp hb
          by_cases hqv : q = v
          · exact ⟨⟨p, hp⟩, .rfl, hqv ▸ hadj⟩
          · obtain ⟨z, hz1, hz2⟩ := ih' hqv hb
            exact ⟨z, (induce_adj.mpr hadj : G₀.Adj ⟨p, hp⟩ ⟨q, hqv⟩).reachable.trans hz1, hz2⟩
      have hto_v : ∀ x : V, G'.Reachable x v := fun x ↦ by
        by_cases hxv : x = v
        · exact hxv ▸ .rfl
        · obtain ⟨w⟩ := hG x v
          obtain ⟨z, hz1, hz2⟩ := hex_z w hxv rfl
          have hz1' := (hreach_mono ⟨x, hxv⟩ z hz1).map (Embedding.induce S).toHom
          have hz2' : G'.Adj z.1 v := by rw [adj_comm, hv_same z.1, adj_comm]; exact hz2
          exact hz1'.trans hz2'.reachable
      exact ⟨fun x y ↦ (hto_v x).trans (hto_v y).symm⟩
    have hcard_lt : Fintype.card G₀'.ConnectedComponent < k := by
      let φ : G₀.ConnectedComponent → G₀'.ConnectedComponent :=
        fun C ↦ G₀'.connectedComponentMk C.nonempty_supp.some
      have hφ_mk : ∀ x : S, φ (G₀.connectedComponentMk x) = G₀'.connectedComponentMk x := fun x ↦ by
        have hmem : (G₀.connectedComponentMk x).nonempty_supp.some ∈
            (G₀.connectedComponentMk x).supp :=
          (G₀.connectedComponentMk x).nonempty_supp.some_mem
        exact ConnectedComponent.sound
          (hreach_mono _ _
            (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hmem)))
      have hsurj : Function.Surjective φ := fun C' ↦ by
        obtain ⟨x, rfl⟩ := C'.exists_rep
        exact ⟨G₀.connectedComponentMk x, hφ_mk x⟩
      have hφ_eq : φ C₁ = φ C₂ := by
        have h1 : φ C₁ = G₀'.connectedComponentMk a₁ :=
          ConnectedComponent.sound (hreach_mono _ _
            (C₁.reachable_of_mem_supp C₁.nonempty_supp.some_mem a₁'.2))
        have h2' : φ C₂ = G₀'.connectedComponentMk a₂ :=
          ConnectedComponent.sound (hreach_mono _ _
            (C₂.reachable_of_mem_supp C₂.nonempty_supp.some_mem a₂'.2))
        rw [h1, h2']
        apply ConnectedComponent.sound
        have hadj_a12 : G₀'.Adj a₁ a₂ := by
          rw [induce_adj, τ.adj_apply_of_isValid hval]; dsimp only [τ]; exact Or.inr (Or.inl rfl)
        exact hadj_a12.reachable
      have hsub : (Finset.univ : Finset G₀'.ConnectedComponent) ⊆
          (Finset.univ.erase C₁).image φ := by
        intro C' _; obtain ⟨C, rfl⟩ := hsurj C'
        by_cases hC : C = C₁
        · exact Finset.mem_image.mpr ⟨C₂, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ C₂⟩,
            hC ▸ hφ_eq.symm⟩
        · exact Finset.mem_image.mpr ⟨C, Finset.mem_erase.mpr ⟨hC, Finset.mem_univ C⟩, rfl⟩
      have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
      rw [Finset.card_univ, Finset.card_erase_of_mem (Finset.mem_univ C₁), Finset.card_univ] at hle
      have hpos : 0 < Fintype.card G₀.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨C₁⟩
      have hkeq : Fintype.card G₀.ConnectedComponent = k := hk
      omega
    obtain ⟨K₁, θ, hθ, hK₁₀, hdK₁, hsame⟩ := ih _ hcard_lt G' hG' (τ.hasDegreeSeq_apply hdG) rfl
    exact ⟨K₁, τ :: θ, (isConstrainedSwitchSeq_cons _ _ _ _ _).mpr ⟨hG, hval, hθ⟩,
      hK₁₀, hdK₁, fun u ↦ (hsame u).trans (hv_same u)⟩

private lemma exists_connected_switchSeq_isCanonicalAt {V : Type*} [Fintype V] {d : V → ℕ}
    (v : V) (e : V ≃ Fin (Fintype.card V)) (hcard3 : 3 ≤ Fintype.card V)
    (hmin : ∀ x : V, d v ≤ d x) (hdv1 : 1 ≤ d v)
    (K : SimpleGraph V) (hK : K.Connected) (hdK : HasDegreeSeq d K)
    (hK₀ : (K.induce ({v}ᶜ : Set V)).Connected) :
    let score : V → ℕ := fun x ↦ d x * Fintype.card V + (e x : ℕ)
    ∃ (K' : SimpleGraph V) (θ : List (TwoSwitch V)),
      IsConstrainedSwitchSeq SimpleGraph.Connected K K' θ ∧
      (K'.induce ({v}ᶜ : Set V)).Connected ∧ HasDegreeSeq d K' ∧ IsCanonicalAt v score K' := by
  intro score
  let M : ℕ := ∑ x : V, score x
  suffices hmain : ∀ (m : ℕ) (G : SimpleGraph V), G.Connected → HasDegreeSeq d G →
      (G.induce ({v}ᶜ : Set V)).Connected → M - neighborPot v score G = m →
      ∃ (K' : SimpleGraph V) (θ : List (TwoSwitch V)),
        IsConstrainedSwitchSeq SimpleGraph.Connected G K' θ ∧
        (K'.induce ({v}ᶜ : Set V)).Connected ∧ HasDegreeSeq d K' ∧ IsCanonicalAt v score K' from
    hmain (M - neighborPot v score K) K hK hdK hK₀ rfl
  intro m; induction m using Nat.strong_induction_on with | _ m ih =>
  intro G hG hdG hG₀ hm
  by_cases hcan : IsCanonicalAt v score G
  · exact ⟨G, [], (isConstrainedSwitchSeq_nil _ _ _).mpr ⟨hG, rfl⟩, hG₀, hdG, hcan⟩
  · classical
    dsimp only [IsCanonicalAt] at hcan; push Not at hcan
    obtain ⟨b, c, hvb, hcv, hnvc, hsc_le⟩ := hcan
    have hbc : b ≠ c := fun h ↦ hnvc (h ▸ hvb)
    have hbv : b ≠ v := (G.ne_of_adj hvb).symm
    have hsc_lt : score b < score c := Nat.lt_of_le_of_ne hsc_le (fun h ↦ hbc (score_inj d e h))
    have hdbc : d b ≤ d c := deg_le_of_score_le e hsc_le
    have hdegG : ∀ x : V, G.degree x = d x := (hasDegreeSeq_iff_degree d G).mp hdG
    have hc2 : 2 ≤ G.degree c := by
      rw [hdegG c]
      by_cases hdv2 : 2 ≤ d v
      · have := hmin c; omega
      · have hdv_eq1 : d v = 1 := by omega
        have hb2 : 2 ≤ G.degree b :=
          two_le_degree_of_adj_degree_one hG hcard3 (hdegG v ▸ hdv_eq1) hvb
        rw [hdegG b] at hb2; omega
    obtain ⟨w, hval, hτ₀, hτG⟩ :=
      exists_bridgeFree_swap hG₀ hbv hcv hbc hvb hnvc (hdegG b ▸ hdegG c ▸ hdbc) hc2
    let τ : TwoSwitch V := ⟨v, b, c, w⟩
    have hpot_lt : neighborPot v score G < neighborPot v score (τ.apply G) :=
      neighborPot_lt_apply score hval hsc_lt
    have hpot_le := neighborPot_le v score (τ.apply G)
    have hpotG_le := neighborPot_le v score G
    obtain ⟨K', θ, hθ, hK'₀, hdK', hcan'⟩ :=
      ih _ (by omega) (τ.apply G) hτG (τ.hasDegreeSeq_apply hdG) hτ₀ rfl
    exact ⟨K', τ :: θ, (isConstrainedSwitchSeq_cons _ _ _ _ _).mpr ⟨hG, hval, hθ⟩,
      hK'₀, hdK', hcan'⟩

/-- **Taylor's Constrained 2-Switch Theorem** (`\label{Teo:Tay}`, Section 1, L188–191): any two
finite connected graphs with the same degree sequence are connected by a 2-switch sequence whose
intermediate graphs are all connected. -/
theorem exists_connected_switchSeq {V : Type u} [Finite V] {d : V → ℕ}
    {G H : SimpleGraph V} (hG : G.Connected) (hH : H.Connected)
    (hdG : HasDegreeSeq d G) (hdH : HasDegreeSeq d H) :
    ∃ θ : List (TwoSwitch V), IsConstrainedSwitchSeq SimpleGraph.Connected G H θ := by
  suffices hmain : ∀ (n : ℕ) {W : Type u} [Finite W] {dW : W → ℕ}
      {G₁ G₂ : SimpleGraph W}, @Fintype.card W (Fintype.ofFinite W) = n →
      G₁.Connected → G₂.Connected → HasDegreeSeq dW G₁ → HasDegreeSeq dW G₂ →
      ∃ θ : List (TwoSwitch W), IsConstrainedSwitchSeq SimpleGraph.Connected G₁ G₂ θ from
    hmain (@Fintype.card V (Fintype.ofFinite V)) rfl hG hH hdG hdH
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro W _ dW G₁ G₂ hn hG₁ hG₂ hd₁ hd₂
  let _ : Fintype W := Fintype.ofFinite W
  by_cases hle2 : Fintype.card W ≤ 2
  · exact ⟨[], (isConstrainedSwitchSeq_nil _ _ _).mpr
      ⟨hG₁, eq_of_hasDegreeSeq_of_card_le_two hle2 hd₁ hd₂⟩⟩
  · have hcard3 : 3 ≤ Fintype.card W := by omega
    have : Nonempty W := hG₁.nonempty
    obtain ⟨v, _, hv_min⟩ :=
      Finset.exists_min_image (Finset.univ : Finset W) dW Finset.univ_nonempty
    have hmin : ∀ x : W, dW v ≤ dW x := fun x ↦ hv_min x (Finset.mem_univ x)
    classical
    have hdeg₁ : ∀ x : W, G₁.degree x = dW x := (hasDegreeSeq_iff_degree dW G₁).mp hd₁
    have hdv1 : 1 ≤ dW v := by
      rw [← hdeg₁ v, ← card_neighborFinset_eq_degree]
      have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨w, hne⟩ := exists_ne v
      obtain ⟨p⟩ := hG₁ v w
      cases p with
      | nil => exact absurd rfl hne
      | @cons _ z _ hadj _ => exact Finset.card_pos.mpr ⟨z, (mem_neighborFinset G₁ v z).mpr hadj⟩
    have step1 (K : SimpleGraph W) (hK : K.Connected) (hdK : HasDegreeSeq dW K) :
        ∃ (K₁ : SimpleGraph W) (θ : List (TwoSwitch W)),
          IsConstrainedSwitchSeq SimpleGraph.Connected K K₁ θ ∧
          (K₁.induce ({v}ᶜ : Set W)).Connected ∧ HasDegreeSeq dW K₁ := by
      by_cases hdv2 : 2 ≤ dW v
      · obtain ⟨K₁, θ, hθ, hK₁₀, hdK₁, _⟩ :=
          make_induce_compl_connected v (fun x ↦ hdv2.trans (hmin x)) hmin K hK hdK
        exact ⟨K₁, θ, hθ, hK₁₀, hdK₁⟩
      · have hdv_eq1 : dW v = 1 := by omega
        have hK₀ := connected_induce_compl_of_degree_one hK
          ((hasDegreeSeq_iff_degree dW K).mp hdK v |>.trans hdv_eq1) (by omega)
        exact ⟨K, [], (isConstrainedSwitchSeq_nil _ _ _).mpr ⟨hK, rfl⟩, hK₀, hdK⟩
    obtain ⟨G₁', θa, hθa, hG₁'₀, hd₁'⟩ := step1 G₁ hG₁ hd₁
    obtain ⟨G₂', θb, hθb, hG₂'₀, hd₂'⟩ := step1 G₂ hG₂ hd₂
    let e := Fintype.equivFin W
    obtain ⟨GStar, θc, hθc, hGStar₀, hdGStar, hcanGStar⟩ :=
      exists_connected_switchSeq_isCanonicalAt v e hcard3 hmin hdv1 G₁' (hθa.right) hd₁' hG₁'₀
    obtain ⟨HStar, θd, hθd, hHStar₀, hdHStar, hcanHStar⟩ :=
      exists_connected_switchSeq_isCanonicalAt v e hcard3 hmin hdv1 G₂' (hθb.right) hd₂' hG₂'₀
    have hsame := adj_iff_of_isCanonicalAt hdGStar hdHStar hcanGStar hcanHStar
    obtain ⟨d', hdGStarS, hdHStarS⟩ := hasDegreeSeq_induce_compl hdGStar hdHStar hsame
    let S : Set W := {v}ᶜ
    let _ : Fintype S := Fintype.ofFinite S
    have hcardS : @Fintype.card S (Fintype.ofFinite S) < n := by
      have h1 : Fintype.card S + 1 = Fintype.card W := card_induce_compl_add_one v
      have heq1 : @Fintype.card S (Fintype.ofFinite S) = Fintype.card S := by convert rfl
      have heq2 : @Fintype.card W (Fintype.ofFinite W) = Fintype.card W := by convert rfl
      omega
    obtain ⟨θ_mid, hθ_mid⟩ := ih _ hcardS
      (G₁ := GStar.induce S) (G₂ := HStar.induce S) rfl hGStar₀ hHStar₀ hdGStarS hdHStarS
    have hdeg_ex : ∃ u₀ : W, u₀ ≠ v ∧ GStar.Adj v u₀ := by
      have hne_set : (GStar.neighborSet v).Nonempty := by
        rw [← Set.ncard_pos (Set.toFinite _), (hasDegreeSeq_iff dW GStar).mp hdGStar v]; exact hdv1
      obtain ⟨u₀, hu₀⟩ := hne_set
      exact ⟨u₀, (GStar.ne_of_adj hu₀).symm, hu₀⟩
    have hlift := lift_constrainedSwitchSeq_connected hsame hdeg_ex hθ_mid
    exact ⟨(θa ++ θc) ++ (θ_mid.map fun τ ↦ ⟨τ.a.1, τ.b.1, τ.c.1, τ.d.1⟩) ++
        (θb ++ θd).reverse.map TwoSwitch.inv,
      ((hθa.append hθc).append hlift).append (hθb.append hθd).reverse⟩

/-- Unconditional preconnectedness of the connected realization graph $\mathcal{K}(d)$ for every
degree sequence `d` on a finite vertex type `V`. -/
theorem connectedRealizationGraph_preconnected {V : Type*} [Finite V] (d : V → ℕ) :
    (connectedRealizationGraph d).Preconnected := fun G H ↦
  (exists_connected_switchSeq G.2 H.2 G.1.2 H.1.2).choose_spec.reachable_constrainedRealizationGraph

/-- Connectedness of the connected realization graph $\mathcal{K}(d)$ whenever `d` has at least
one connected realization (Theorem `\ref{Teo:Tay}`, Section 1, L188–191). -/
theorem connectedRealizationGraph_connected {V : Type*} [Finite V] (d : V → ℕ)
    [Nonempty (ConstrainedRealization d SimpleGraph.Connected)] :
    (connectedRealizationGraph d).Connected :=
  ⟨connectedRealizationGraph_preconnected d⟩

/-- Paper-label alias for Taylor's Theorem (`\label{Teo:Tay}`, Section 1, L188–191). -/
theorem Teo_Tay {V : Type*} [Finite V] (d : V → ℕ)
    [Nonempty (ConstrainedRealization d SimpleGraph.Connected)] :
    (connectedRealizationGraph d).Connected :=
  connectedRealizationGraph_connected d

end TaylorTheorem

/-! ### 5. Section 1 Corollaries: Trees and Unicyclic Graphs (L196) -/

section TreeAndUnicyclicCorollaries

/-- If `d` admits a tree realization `T`, then every connected realization `G` of `d` is a tree
(Section 1, L196). -/
theorem isTree_of_connected_of_exists_isTree {V : Type*} [Finite V] {d : V → ℕ}
    {T G : SimpleGraph V} (hdT : HasDegreeSeq d T) (hT : T.IsTree)
    (hdG : HasDegreeSeq d G) (hG : G.Connected) :
    G.IsTree := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card] at hT ⊢
  refine ⟨hG, ?_⟩
  have hnc := ncard_edgeSet_eq_of_hasDegreeSeq hdG hdT
  have hcardG : Nat.card G.edgeSet = G.edgeFinset.card := by
    rw [← G.coe_edgeFinset, Nat.card_eq_fintype_card]
    simp only [coe_edgeFinset, Fintype.card_ofFinset]
    exact congrArg Finset.card (by ext e; simp)
  have hcardT : Nat.card T.edgeSet = T.edgeFinset.card := by
    rw [← T.coe_edgeFinset, Nat.card_eq_fintype_card]
    simp only [coe_edgeFinset, Fintype.card_ofFinset]
    exact congrArg Finset.card (by ext e; simp)
  have hfe : G.edgeFinset.card = T.edgeFinset.card := by
    rwa [← G.coe_edgeFinset, ← T.coe_edgeFinset, Set.ncard_coe_finset,
      Set.ncard_coe_finset] at hnc
  rw [hcardG, hfe, ← hcardT]
  exact hT.2

/-- Section 1 corollary (L196): if $V(\mathcal{G}(d))$ contains a tree, then $\mathcal{F}(d)$
is connected as a direct consequence of Taylor's theorem (`Teo_Tay`). -/
theorem forestRealizationGraph_connected_of_exists_isTree {V : Type*} [Finite V] {d : V → ℕ}
    (hT : ∃ T : SimpleGraph V, HasDegreeSeq d T ∧ T.IsTree) :
    (forestRealizationGraph d).Connected := by
  obtain ⟨T, hdT, hT_tree⟩ := hT
  have : Nonempty (ConstrainedRealization d SimpleGraph.IsAcyclic) :=
    ⟨⟨⟨T, hdT⟩, hT_tree.isAcyclic⟩⟩
  refine ⟨fun F₁ F₂ ↦ ?_⟩
  have hF₁_tree : F₁.1.1.IsTree := isTree_of_isAcyclic_of_hasDegreeSeq hT_tree F₁.2 hdT F₁.1.2
  have hF₂_tree : F₂.1.1.IsTree := isTree_of_isAcyclic_of_hasDegreeSeq hT_tree F₂.2 hdT F₂.1.2
  obtain ⟨θ, hθ⟩ := exists_connected_switchSeq hF₁_tree.connected hF₂_tree.connected F₁.1.2 F₂.1.2
  have hθ_acyc : IsConstrainedSwitchSeq SimpleGraph.IsAcyclic F₁.1.1 F₂.1.1 θ := by
    suffices hmain : ∀ (G H : SimpleGraph V) (θ' : List (TwoSwitch V)),
        HasDegreeSeq d G → IsConstrainedSwitchSeq SimpleGraph.Connected G H θ' →
        IsConstrainedSwitchSeq SimpleGraph.IsAcyclic G H θ' from
      hmain F₁.1.1 F₂.1.1 θ F₁.1.2 hθ
    intro G H θ' hdG hseq
    induction θ' generalizing G with
    | nil =>
      rcases (isConstrainedSwitchSeq_nil _ _ _).mp hseq with ⟨hConn, rfl⟩
      exact (isConstrainedSwitchSeq_nil _ _ _).mpr
        ⟨(isTree_of_connected_of_exists_isTree hdT hT_tree hdG hConn).isAcyclic, rfl⟩
    | cons τ θ' ih =>
      rcases (isConstrainedSwitchSeq_cons _ _ _ τ θ').mp hseq with ⟨hConn, hτ, hrest⟩
      exact (isConstrainedSwitchSeq_cons _ _ _ τ θ').mpr
        ⟨(isTree_of_connected_of_exists_isTree hdT hT_tree hdG hConn).isAcyclic, hτ,
          ih (τ.apply G) (τ.hasDegreeSeq_apply hdG) hrest⟩
  exact hθ_acyc.reachable_constrainedRealizationGraph

/-- Any two finite realizations of `d` have the same number of edges (`edgeFinset.card`). -/
theorem card_edgeFinset_eq_of_hasDegreeSeq {V : Type*} [Fintype V] {d : V → ℕ}
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : HasDegreeSeq d G) (hH : HasDegreeSeq d H) :
    G.edgeFinset.card = H.edgeFinset.card := by
  have hnc := ncard_edgeSet_eq_of_hasDegreeSeq hG hH
  rwa [← G.coe_edgeFinset, ← H.coe_edgeFinset, Set.ncard_coe_finset,
    Set.ncard_coe_finset] at hnc

/-- If `d` admits a unicyclic realization `U₀`, then any realization `G` of `d` is unicyclic if
and only if `G` is connected (Section 1, L196). -/
theorem isUnicyclic_iff_connected_of_exists_isUnicyclic {V : Type*} [Fintype V] {d : V → ℕ}
    {U₀ G : SimpleGraph V} [DecidableRel U₀.Adj] [DecidableRel G.Adj]
    (hd₀ : HasDegreeSeq d U₀) (hU₀ : U₀.IsUnicyclic) (hdG : HasDegreeSeq d G) :
    G.IsUnicyclic ↔ G.Connected := by
  rw [SimpleGraph.isUnicyclic_iff]
  have hcard : G.edgeFinset.card = Fintype.card V :=
    (card_edgeFinset_eq_of_hasDegreeSeq hdG hd₀).trans
      ((SimpleGraph.isUnicyclic_iff.mp hU₀).2)
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hcard⟩⟩

/-- If `d` admits a unicyclic realization `U₀`, then every connected realization `G` of `d` is
unicyclic (Section 1, L196). -/
theorem isUnicyclic_of_connected_of_exists_isUnicyclic {V : Type*} [Fintype V] {d : V → ℕ}
    {U₀ G : SimpleGraph V} [DecidableRel U₀.Adj] [DecidableRel G.Adj]
    (hd₀ : HasDegreeSeq d U₀) (hU₀ : U₀.IsUnicyclic) (hdG : HasDegreeSeq d G)
    (hG : G.Connected) :
    G.IsUnicyclic :=
  (isUnicyclic_iff_connected_of_exists_isUnicyclic hd₀ hU₀ hdG).mpr hG

/-- **Unicyclic 2-Switch Transition** (Section 1, L196): any two finite unicyclic graphs with the
same degree sequence can be transformed into one another by a sequence of u-switches. -/
theorem exists_uSwitchSeq {V : Type*} [Fintype V] {d : V → ℕ} {U U' : SimpleGraph V}
    [DecidableRel U.Adj] [DecidableRel U'.Adj]
    (hU : U.IsUnicyclic) (hU' : U'.IsUnicyclic)
    (hd : HasDegreeSeq d U) (hd' : HasDegreeSeq d U') :
    ∃ θ : List (TwoSwitch V),
      IsConstrainedSwitchSeq (fun G ↦ by classical exact G.IsUnicyclic) U U' θ := by
  obtain ⟨θ, hθ⟩ := exists_connected_switchSeq
    ((SimpleGraph.isUnicyclic_iff.mp hU).1) ((SimpleGraph.isUnicyclic_iff.mp hU').1) hd hd'
  refine ⟨θ, ?_⟩
  suffices hmain : ∀ (G H : SimpleGraph V) (θ' : List (TwoSwitch V)),
      HasDegreeSeq d G → IsConstrainedSwitchSeq SimpleGraph.Connected G H θ' →
      IsConstrainedSwitchSeq (fun K ↦ by classical exact K.IsUnicyclic) G H θ' from
    hmain U U' θ hd hθ
  intro G H θ' hdG hseq
  induction θ' generalizing G with
  | nil =>
    rcases (isConstrainedSwitchSeq_nil _ _ _).mp hseq with ⟨hConn, rfl⟩
    refine (isConstrainedSwitchSeq_nil _ _ _).mpr ⟨?_, rfl⟩
    classical
    exact isUnicyclic_of_connected_of_exists_isUnicyclic hd hU hdG hConn
  | cons τ θ' ih =>
    rcases (isConstrainedSwitchSeq_cons _ _ _ τ θ').mp hseq with ⟨hConn, hτ, hrest⟩
    refine (isConstrainedSwitchSeq_cons _ _ _ τ θ').mpr ⟨?_, hτ,
      ih (τ.apply G) (τ.hasDegreeSeq_apply hdG) hrest⟩
    classical
    exact isUnicyclic_of_connected_of_exists_isUnicyclic hd hU hdG hConn

/-- Unconditional preconnectedness of the unicyclic realization graph $\mathcal{U}(d)$ for every
degree sequence `d` on a finite vertex type `V`. -/
theorem unicyclicRealizationGraph_preconnected {V : Type*} [Fintype V] (d : V → ℕ) :
    (unicyclicRealizationGraph d).Preconnected := fun U U' ↦ by
  classical
  exact (exists_uSwitchSeq U.2 U'.2 U.1.2 U'.1.2).choose_spec.reachable_constrainedRealizationGraph

/-- Connectedness of the unicyclic realization graph $\mathcal{U}(d)$ whenever `d` has at least
one unicyclic realization (Section 1, L196). -/
theorem unicyclicRealizationGraph_connected {V : Type*} [Fintype V] (d : V → ℕ)
    [Nonempty (ConstrainedRealization d (fun G ↦ by classical exact G.IsUnicyclic))] :
    (unicyclicRealizationGraph d).Connected :=
  ⟨unicyclicRealizationGraph_preconnected d⟩

end TreeAndUnicyclicCorollaries

end Papers.arxiv_2603_07439
