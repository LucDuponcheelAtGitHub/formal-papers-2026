module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vidya S, Prasanna Poojary, Bilal Ahmad
   Rather, Vadiraja Bhatta G R, "Metric Bases of Barycentric and Matching Subdivisions of
   Zero-Divisor Graphs", arXiv:2609.09896 (v1), https://arxiv.org/abs/2609.09896v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09896.MatchingSubdivision

import Mathlib.Tactic.FinCases

/-!
# Counterexamples for Section 3 Statement and Witness Discrepancies

Formalizes concrete counterexamples on canonical `SimpleGraph.zeroDivisorGraph (ZMod (p * q))` and
`SimpleGraph.subdivideEdges` carriers documenting the three Section 3 discrepancies of *Metric
Bases of Barycentric and Matching Subdivisions of Zero-Divisor Graphs* (`arXiv:2609.09896v1`) under
standard Lean axioms (all `Fin` indices `0`-based; shift by `+1` for paper labels):

1. `counterexample_lemma_3_4`: counterexample on `Γ(ℤ_35)` (`p = 5, q = 7`) showing that a good
   partition `V_0 = M_0 ∪ {q_0}` can split `S_1` into two classes of size `2`.
2. `counterexample_lemma_3_4_and_coro_3_2`: counterexample on `Γ(ℤ_77)` (`p = 7, q = 11`, `g = 2`,
   `a = 0`) where all landmarks outside `V_0 ∪ V_1` fail to separate `S_1` while `V_0 ∪ V_1`
   distinguishes all `4` vertices of `S_1` (`3 > g + a = 2`).
3. `counterexample_thm_general_matching_witness`: failure of the candidate witness `{q_0, p_1, p_2}`
   at the boundary `p = 3, q = 5, r = 1` alongside the repaired metric basis `zdgMatchingWitness`.

## Main declarations

* `Papers.arxiv_2609_09896.counterexample_lemma_3_4`.
* `Papers.arxiv_2609_09896.counterexample_lemma_3_4_and_coro_3_2`.
* `Papers.arxiv_2609_09896.counterexample_thm_general_matching_witness`.

## Source correspondence

* `zero_divisor_subdivision_metric_dimension_v3.tex`
  (`arXiv:2609.09896v1`, Section 3):
  * `\label{lemma-3.4}` (L440–442) and `\label{coro-3.2}` (L453–455): `counterexample_lemma_3_4`,
    `counterexample_lemma_3_4_and_coro_3_2`.
  * `\label{thm-general-matching}` proof witness (L556–564):
    `counterexample_thm_general_matching_witness`.

## Formalization Notes

See `README.md#formalization-notes` for details on all three Section 3 discrepancies.
-/

public section

namespace Papers.arxiv_2609_09896

open SimpleGraph

/-! ### 1. Finite Graph Verification Infrastructure for Section 3 Counterexamples -/

section CounterexampleHelpers

private def subdivideEdgesCongrIso {V : Type*} (G : SimpleGraph V) {M₁ M₂ : Set (Sym2 V)}
    (h : M₁ = M₂) : G.subdivideEdges M₁ ≃g G.subdivideEdges M₂ where
  toFun
    | .inl v => .inl v
    | .inr e => .inr ⟨e.1, h ▸ e.2⟩
  invFun
    | .inl v => .inl v
    | .inr e => .inr ⟨e.1, h.symm ▸ e.2⟩
  left_inv := by rintro (v | ⟨e, he⟩) <;> rfl
  right_inv := by rintro (v | ⟨e, he⟩) <;> rfl
  map_rel_iff' := by subst h; rintro (u | e₁) (v | e₂) <;> rfl

private def subdivFinGraph (a b r : ℕ) (edgeAt : Fin r → Fin a × Fin b) :
    SimpleGraph ((Fin a ⊕ Fin b) ⊕ Fin r) where
  Adj x y :=
    match x, y with
    | .inl (.inl i), .inl (.inr j) => ∀ k : Fin r, edgeAt k ≠ (i, j)
    | .inl (.inr j), .inl (.inl i) => ∀ k : Fin r, edgeAt k ≠ (i, j)
    | .inl (.inl i), .inr k => (edgeAt k).1 = i
    | .inr k, .inl (.inl i) => (edgeAt k).1 = i
    | .inl (.inr j), .inr k => (edgeAt k).2 = j
    | .inr k, .inl (.inr j) => (edgeAt k).2 = j
    | _, _ => False
  symm := ⟨fun x y h ↦ by rcases x with (i | j) | k <;> rcases y with (i' | j') | k' <;> exact h⟩
  loopless := ⟨fun x h ↦ by rcases x with (i | j) | k <;> exact h⟩

private def subdivFinAdjBool (a b r : ℕ) (edgeAt : Fin r → Fin a × Fin b)
    (x y : (Fin a ⊕ Fin b) ⊕ Fin r) : Bool :=
  match x, y with
  | .inl (.inl i), .inl (.inr j) => (List.finRange r).all fun k ↦ decide (edgeAt k ≠ (i, j))
  | .inl (.inr j), .inl (.inl i) => (List.finRange r).all fun k ↦ decide (edgeAt k ≠ (i, j))
  | .inl (.inl i), .inr k => decide ((edgeAt k).1 = i)
  | .inr k, .inl (.inl i) => decide ((edgeAt k).1 = i)
  | .inl (.inr j), .inr k => decide ((edgeAt k).2 = j)
  | .inr k, .inl (.inr j) => decide ((edgeAt k).2 = j)
  | _, _ => false

private lemma subdivFinAdjBool_eq_true_iff (a b r : ℕ) (edgeAt : Fin r → Fin a × Fin b)
    (x y : (Fin a ⊕ Fin b) ⊕ Fin r) :
    subdivFinAdjBool a b r edgeAt x y = true ↔ (subdivFinGraph a b r edgeAt).Adj x y := by
  rcases x with (i | j) | k <;> rcases y with (i' | j') | k' <;>
    simp [subdivFinAdjBool, subdivFinGraph, List.mem_finRange]

private def edgeAtSet (a b r : ℕ) (edgeAt : Fin r → Fin a × Fin b) : Set (Sym2 (Fin a ⊕ Fin b)) :=
  Set.range fun k : Fin r ↦ s(.inl (edgeAt k).1, .inr (edgeAt k).2)

private lemma mem_edgeAtSet_inl_inr {a b r : ℕ} (edgeAt : Fin r → Fin a × Fin b)
    (i : Fin a) (j : Fin b) :
    s(.inl i, .inr j) ∈ edgeAtSet a b r edgeAt ↔ ∃ k : Fin r, edgeAt k = (i, j) := by
  constructor
  · rintro ⟨k, hk⟩
    rcases Sym2.eq_iff.mp hk with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact ⟨k, Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)⟩
    · exact False.elim (Sum.inl_ne_inr h1)
  · rintro ⟨k, hk⟩; exact ⟨k, by dsimp; rw [hk]⟩

private noncomputable def edgeAtEquiv {a b r : ℕ} (edgeAt : Fin r → Fin a × Fin b)
    (hinj : Function.Injective edgeAt) : Fin r ≃ edgeAtSet a b r edgeAt :=
  Equiv.ofBijective (fun k ↦ ⟨s(.inl (edgeAt k).1, .inr (edgeAt k).2), ⟨k, rfl⟩⟩)
    ⟨fun k₁ k₂ h ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact hinj (Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2))
      · exact False.elim (Sum.inl_ne_inr h1),
     fun ⟨_, k, rfl⟩ ↦ ⟨k, rfl⟩⟩

private lemma edgeAtEquiv_apply_val {a b r : ℕ} (edgeAt : Fin r → Fin a × Fin b)
    (hinj : Function.Injective edgeAt) (k : Fin r) :
    (edgeAtEquiv edgeAt hinj k).1 = s(.inl (edgeAt k).1, .inr (edgeAt k).2) := rfl

private noncomputable def subdivFinIso {a b r : ℕ} (edgeAt : Fin r → Fin a × Fin b)
    (hinj : Function.Injective edgeAt) :
    subdivFinGraph a b r edgeAt ≃g
      ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges (edgeAtSet a b r edgeAt)) where
  toEquiv := (Equiv.refl (Fin a ⊕ Fin b)).sumCongr (edgeAtEquiv edgeAt hinj)
  map_rel_iff' := by
    rintro ((i | j) | k) ((i' | j') | k')
    · simp [subdivFinGraph]
    · simp [subdivFinGraph, mem_edgeAtSet_inl_inr]
    · simp [subdivFinGraph, edgeAtEquiv_apply_val, Sym2.mem_iff, eq_comm]
    · simp [subdivFinGraph, Sym2.eq_swap, mem_edgeAtSet_inl_inr]
    · simp [subdivFinGraph]
    · simp [subdivFinGraph, edgeAtEquiv_apply_val, Sym2.mem_iff, eq_comm]
    · simp [subdivFinGraph, edgeAtEquiv_apply_val, Sym2.mem_iff, eq_comm]
    · simp [subdivFinGraph, edgeAtEquiv_apply_val, Sym2.mem_iff, eq_comm]
    · simp [subdivFinGraph]

private def edgeAtZdgM {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (edgeAt : Fin r → Fin (p - 1) × Fin (q - 1)) :
    Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q)))) :=
  Sym2.map (zdgBipartiteIso hp hq hpq).symm '' edgeAtSet (p - 1) (q - 1) r edgeAt

private lemma sym2Map_edgeAtZdgM {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (edgeAt : Fin r → Fin (p - 1) × Fin (q - 1)) :
    Sym2.map (zdgBipartiteIso hp hq hpq) '' edgeAtZdgM hp hq hpq edgeAt =
      edgeAtSet (p - 1) (q - 1) r edgeAt := by
  rw [edgeAtZdgM, Set.image_image]
  ext e
  simp [Sym2.map_map]

private lemma edgeAtZdgM_subset_edgeSet {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (edgeAt : Fin r → Fin (p - 1) × Fin (q - 1)) :
    edgeAtZdgM hp hq hpq edgeAt ⊆ (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet := by
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  simp only [Sym2.map_mk, zdgBipartiteIso_symm_inl, zdgBipartiteIso_symm_inr, mem_edgeSet]
  exact qVert_adj_pVert hp hq hpq _ _

private lemma ncard_edgeAtZdgM {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {edgeAt : Fin r → Fin (p - 1) × Fin (q - 1)} (hinj : Function.Injective edgeAt) :
    (edgeAtZdgM hp hq hpq edgeAt).ncard = r := by
  rw [← ncard_sym2Map_zdgBipartiteIso hp hq hpq, sym2Map_edgeAtZdgM, edgeAtSet]
  have hinj' : Function.Injective
      (fun k : Fin r ↦ s((.inl (edgeAt k).1 : Fin (p - 1) ⊕ Fin (q - 1)), .inr (edgeAt k).2)) :=
    fun k₁ k₂ h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact hinj (Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2))
      · exact False.elim (Sum.inl_ne_inr h1)
  rw [Set.ncard_range_of_injective hinj', Nat.card_fin]

private def rowCountList {a b r : ℕ} (edgeAt : Fin r → Fin a × Fin b) (i : Fin a) : ℕ :=
  ((List.finRange r).filter fun k ↦ decide ((edgeAt k).1 = i)).length

private lemma rowSubdivCount_edgeAtSet {a b r : ℕ} {edgeAt : Fin r → Fin a × Fin b}
    (hinj : Function.Injective edgeAt) (i : Fin a) :
    rowSubdivCount a b (edgeAtSet a b r edgeAt) i = rowCountList edgeAt i := by
  classical
  let S : Finset (Fin r) := Finset.univ.filter fun k ↦ (edgeAt k).1 = i
  have him : S.image (fun k ↦ (edgeAt k).2) = rowEdges a b (edgeAtSet a b r edgeAt) i := by
    ext j
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_rowEdges,
      mem_edgeAtSet_inl_inr]
    exact ⟨fun ⟨k, hk1, hk2⟩ ↦ ⟨k, Prod.ext hk1 hk2⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, congrArg Prod.fst hk, congrArg Prod.snd hk⟩⟩
  have hinjS : Set.InjOn (fun k ↦ (edgeAt k).2) (S : Set (Fin r)) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hk₁)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hk₂)).2
    exact hinj (Prod.ext (h1.trans h2.symm) heq)
  rw [rowSubdivCount_def, ← him, Finset.card_image_of_injOn hinjS]
  let L := (List.finRange r).filter fun k : Fin r ↦ decide ((edgeAt k).1 = i)
  have hS_eq : S = L.toFinset := by
    ext k; simp [S, L]
  rw [hS_eq, List.toFinset_card_of_nodup ((List.nodup_finRange r).filter _)]
  rfl

private lemma finset_card_filter_eq_length {n : ℕ} (p : Fin n → Bool) :
    (Finset.univ.filter fun i : Fin n ↦ p i = true).card =
      ((List.finRange n).filter p).length := by
  classical
  let L := (List.finRange n).filter p
  have hEq : (Finset.univ.filter fun i : Fin n ↦ p i = true) = L.toFinset := by
    ext i; simp [L]
  rw [hEq, List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]

private lemma nullCount_edgeAtZdgM {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {edgeAt : Fin r → Fin (p - 1) × Fin (q - 1)} (hinj : Function.Injective edgeAt) :
    nullCount hp hq hpq (edgeAtZdgM hp hq hpq edgeAt) =
      ((List.finRange (p - 1)).filter fun i ↦ decide (rowCountList edgeAt i = 0)).length := by
  classical
  rw [nullCount_eq_nullRowCount, nullRowCount_def, sym2Map_edgeAtZdgM]
  simp only [rowSubdivCount_edgeAtSet hinj]
  exact finset_card_filter_eq_length (n := p - 1) (fun i ↦ decide (rowCountList edgeAt i = 0))

private lemma uniqueCount_edgeAtZdgM {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {edgeAt : Fin r → Fin (p - 1) × Fin (q - 1)} (hinj : Function.Injective edgeAt) :
    uniqueCount hp hq hpq (edgeAtZdgM hp hq hpq edgeAt) =
      ((List.finRange (p - 1)).filter fun i ↦ decide (rowCountList edgeAt i = 1)).length := by
  classical
  rw [uniqueCount_eq_uniqueRowCount, uniqueRowCount_def, sym2Map_edgeAtZdgM]
  simp only [rowSubdivCount_edgeAtSet hinj]
  exact finset_card_filter_eq_length (n := p - 1) (fun i ↦ decide (rowCountList edgeAt i = 1))

private lemma goodCount_edgeAtZdgM {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {edgeAt : Fin r → Fin (p - 1) × Fin (q - 1)} (hinj : Function.Injective edgeAt) :
    goodCount hp hq hpq (edgeAtZdgM hp hq hpq edgeAt) =
      ((List.finRange (p - 1)).filter fun i ↦ decide (2 ≤ rowCountList edgeAt i)).length := by
  classical
  rw [goodCount_eq_goodRowCount, goodRowCount_def, sym2Map_edgeAtZdgM]
  simp only [rowSubdivCount_edgeAtSet hinj]
  exact finset_card_filter_eq_length (n := p - 1) (fun i ↦ decide (2 ≤ rowCountList edgeAt i))

private noncomputable def edgeAtZdgIso {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (edgeAt : Fin r → Fin (p - 1) × Fin (q - 1)) (hinj : Function.Injective edgeAt) :
    (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges (edgeAtZdgM hp hq hpq edgeAt) ≃g
      subdivFinGraph (p - 1) (q - 1) r edgeAt :=
  ((zdgSubdivIso hp hq hpq (edgeAtZdgM hp hq hpq edgeAt)).trans
    (subdivideEdgesCongrIso (completeBipartiteGraph (Fin (p - 1)) (Fin (q - 1)))
      (sym2Map_edgeAtZdgM hp hq hpq edgeAt))).trans
    (subdivFinIso edgeAt hinj).symm

private lemma edgeAtZdgIso_mQVert {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (edgeAt : Fin r → Fin (p - 1) × Fin (q - 1)) (hinj : Function.Injective edgeAt)
    (i : Fin (p - 1)) :
    edgeAtZdgIso hp hq hpq edgeAt hinj
      (mQVert hp hq hpq (edgeAtZdgM hp hq hpq edgeAt) i) = .inl (.inl i) := by
  apply (subdivFinIso edgeAt hinj).injective
  dsimp [edgeAtZdgIso, subdivideEdgesCongrIso]
  rw [(subdivFinIso edgeAt hinj).apply_symm_apply]
  simp [zdgSubdivIso_mQVert, subdivFinIso]

private lemma edgeAtZdgIso_mPVert {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (edgeAt : Fin r → Fin (p - 1) × Fin (q - 1)) (hinj : Function.Injective edgeAt)
    (j : Fin (q - 1)) :
    edgeAtZdgIso hp hq hpq edgeAt hinj
      (mPVert hp hq hpq (edgeAtZdgM hp hq hpq edgeAt) j) = .inl (.inr j) := by
  apply (subdivFinIso edgeAt hinj).injective
  dsimp [edgeAtZdgIso, subdivideEdgesCongrIso]
  rw [(subdivFinIso edgeAt hinj).apply_symm_apply]
  simp [zdgSubdivIso_mPVert, subdivFinIso]

private lemma mem_edgeAtZdgM {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (edgeAt : Fin r → Fin (p - 1) × Fin (q - 1)) (k : Fin r) :
    s(qVert hp hq hpq (edgeAt k).1, pVert hp hq hpq (edgeAt k).2) ∈
      edgeAtZdgM hp hq hpq edgeAt :=
  ⟨s(.inl (edgeAt k).1, .inr (edgeAt k).2), ⟨k, rfl⟩, by simp⟩

private lemma edgeAtZdgIso_mSubdivVert {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (edgeAt : Fin r → Fin (p - 1) × Fin (q - 1)) (hinj : Function.Injective edgeAt)
    (k : Fin r) :
    edgeAtZdgIso hp hq hpq edgeAt hinj
      (mSubdivVert hp hq hpq (edgeAt k).1 (edgeAt k).2 (mem_edgeAtZdgM hp hq hpq edgeAt k)) =
      .inr k := by
  apply (subdivFinIso edgeAt hinj).injective
  dsimp [edgeAtZdgIso, subdivideEdgesCongrIso]
  rw [(subdivFinIso edgeAt hinj).apply_symm_apply, zdgSubdivIso_subdivVert]
  rfl

private def enumVerts (a b r : ℕ) : List ((Fin a ⊕ Fin b) ⊕ Fin r) :=
  (List.finRange a).map (fun i ↦ .inl (.inl i)) ++
    (List.finRange b).map (fun j ↦ .inl (.inr j)) ++
    (List.finRange r).map Sum.inr

private lemma mem_enumVerts (a b r : ℕ) (x : (Fin a ⊕ Fin b) ⊕ Fin r) :
    x ∈ enumVerts a b r := by
  rcases x with (i | j) | k <;> simp [enumVerts, List.mem_finRange]

private def bfsStep {V : Type*} [DecidableEq V] (verts : List V) (adjb : V → V → Bool)
    (prev : List V) : List V :=
  prev ++ verts.filter (fun x ↦ decide (x ∉ prev) && prev.any (fun z ↦ adjb x z))

private def reachList {V : Type*} [DecidableEq V] (verts : List V) (adjb : V → V → Bool)
    (u : V) : ℕ → List V
  | 0 => [u]
  | k + 1 => bfsStep verts adjb (reachList verts adjb u k)

private lemma mem_reachList_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (verts : List V) (hverts : ∀ x : V, x ∈ verts)
    (adjb : V → V → Bool) (hadjb : ∀ x y : V, adjb x y = true ↔ G.Adj x y)
    (u : V) (k : ℕ) (x : V) :
    x ∈ reachList verts adjb u k ↔ ∃ p : G.Walk x u, p.length ≤ k := by
  induction k generalizing x with
  | zero =>
    simp only [reachList, List.mem_singleton, Nat.le_zero]
    constructor
    · rintro rfl; exact ⟨.nil, rfl⟩
    · rintro ⟨p, hp⟩; cases p with
      | nil => rfl
      | cons _ q => simp at hp
  | succ k ih =>
    simp only [reachList, bfsStep, List.mem_append, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq, List.any_eq_true]
    constructor
    · rintro (hx | ⟨_, _, z, hz, hxz⟩)
      · obtain ⟨p, hp⟩ := (ih x).mp hx
        exact ⟨p, hp.trans (Nat.le_succ _)⟩
      · obtain ⟨q, hq⟩ := (ih z).mp hz
        exact ⟨Walk.cons ((hadjb x z).mp hxz) q, Nat.succ_le_succ hq⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => exact Or.inl ((ih u).mpr ⟨.nil, Nat.zero_le _⟩)
      | @cons _ z _ hxz q =>
        by_cases hx : x ∈ reachList verts adjb u k
        · exact Or.inl hx
        · right
          refine ⟨hverts x, hx, z, (ih z).mpr ⟨q, Nat.le_of_succ_le_succ hp⟩,
            (hadjb x z).mpr hxz⟩

private def bfsData {V : Type*} [DecidableEq V] (verts : List V) (adjb : V → V → Bool)
    (u : V) : List V × List V × List V × List V :=
  let r1 := bfsStep verts adjb [u]
  let r2 := bfsStep verts adjb r1
  let r3 := bfsStep verts adjb r2
  let r4 := bfsStep verts adjb r3
  (r1, r2, r3, r4)

private def distFromLayers {V : Type*} [DecidableEq V] (u : V)
    (L : List V × List V × List V × List V) (x : V) : ℕ :=
  if x = u then 0
  else if x ∈ L.1 then 1
  else if x ∈ L.2.1 then 2
  else if x ∈ L.2.2.1 then 3
  else 4

private lemma dist_eq_distFromLayers {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (verts : List V) (hverts : ∀ x : V, x ∈ verts)
    (adjb : V → V → Bool) (hadjb : ∀ x y : V, adjb x y = true ↔ G.Adj x y)
    {u : V} (hcov : ∀ x : V, x ∈ (bfsData verts adjb u).2.2.2) (x : V) :
    G.dist u x = distFromLayers u (bfsData verts adjb u) x := by
  have hle_iff : ∀ k, G.dist x u ≤ k ↔ x ∈ reachList verts adjb u k := fun k ↦ by
    rw [mem_reachList_iff verts hverts adjb hadjb u k x]
    refine ⟨fun hk ↦ ?_, fun ⟨p, hp⟩ ↦ (dist_le p).trans hp⟩
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x u
    exact ⟨p, hp ▸ hk⟩
  have hr1 : (bfsData verts adjb u).1 = reachList verts adjb u 1 := rfl
  have hr2 : (bfsData verts adjb u).2.1 = reachList verts adjb u 2 := rfl
  have hr3 : (bfsData verts adjb u).2.2.1 = reachList verts adjb u 3 := rfl
  have hr4 : (bfsData verts adjb u).2.2.2 = reachList verts adjb u 4 := rfl
  have h4 : G.dist x u ≤ 4 := (hle_iff 4).mpr (hr4 ▸ hcov x)
  have h1 := hle_iff 1; have h2 := hle_iff 2; have h3 := hle_iff 3
  rw [← hr1] at h1; rw [← hr2] at h2; rw [← hr3] at h3
  rw [SimpleGraph.dist_comm]
  dsimp only [distFromLayers]
  split_ifs with h0 m1 m2 m3
  · rw [h0, dist_self]
  · have hpos : 0 < G.dist x u := (hconn x u).pos_dist_of_ne h0
    have hd1 : G.dist x u ≤ 1 := h1.mpr m1; omega
  · have hd1 : ¬ G.dist x u ≤ 1 := fun hd ↦ m1 (h1.mp hd)
    have hd2 : G.dist x u ≤ 2 := h2.mpr m2; omega
  · have hd2 : ¬ G.dist x u ≤ 2 := fun hd ↦ m2 (h2.mp hd)
    have hd3 : G.dist x u ≤ 3 := h3.mpr m3; omega
  · have hd3 : ¬ G.dist x u ≤ 3 := fun hd ↦ m3 (h3.mp hd); omega

private lemma injOn_of_nodup_map {α β : Type*} {l : List α} {f : α → β}
    (h : (l.map f).Nodup) : ∀ ⦃x y⦄, x ∈ l → y ∈ l → f x = f y → x = y := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    intro x y hx hy hxy
    rw [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact False.elim (h.1 (List.mem_map.mpr ⟨y, hy, hxy.symm⟩))
    · exact False.elim (h.1 (List.mem_map.mpr ⟨x, hx, hxy⟩))
    · exact ih h.2 hx hy hxy

private lemma isMetricGenerator_of_nodup_codes {a b r : ℕ} {edgeAt : Fin r → Fin a × Fin b}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hinj : Function.Injective edgeAt)
    (W : List ((Fin a ⊕ Fin b) ⊕ Fin r))
    (hcov : W.all (fun u ↦
      let r4 := (bfsData (enumVerts a b r) (subdivFinAdjBool a b r edgeAt) u).2.2.2
      (enumVerts a b r).all fun x ↦ decide (x ∈ r4)) = true)
    (hnodup : ((enumVerts a b r).map (fun x ↦
      (W.map fun u ↦ (u, bfsData (enumVerts a b r) (subdivFinAdjBool a b r edgeAt) u)).map
        fun p ↦ distFromLayers p.1 p.2 x)).Nodup) :
    (subdivFinGraph a b r edgeAt).IsMetricGenerator ({x | x ∈ W} : Set _) := by
  let G := subdivFinGraph a b r edgeAt
  let iso := subdivFinIso edgeAt hinj
  have hsub : edgeAtSet a b r edgeAt ⊆ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet := by
    rintro _ ⟨k, rfl⟩; simp
  have hconn : G.Connected :=
    iso.connected_iff.mpr (connected_subdivideEdges_completeBipartiteGraph ha hb hsub)
  have hcov_u : ∀ u ∈ W, ∀ x,
      x ∈ (bfsData (enumVerts a b r) (subdivFinAdjBool a b r edgeAt) u).2.2.2 := by
    intro u hu x
    rw [List.all_eq_true] at hcov
    have h1 := hcov u hu
    dsimp only at h1
    rw [List.all_eq_true] at h1
    exact of_decide_eq_true (h1 x (mem_enumVerts a b r x))
  have hinj_codes : Function.Injective (fun x ↦
      (W.map fun u ↦ (u, bfsData (enumVerts a b r) (subdivFinAdjBool a b r edgeAt) u)).map
        fun p ↦ distFromLayers p.1 p.2 x) := fun x y hxy ↦
    injOn_of_nodup_map hnodup (mem_enumVerts a b r x) (mem_enumVerts a b r y) hxy
  rw [hconn.isMetricGenerator_iff_dist]
  intro x y hxy
  by_contra hnone
  push Not at hnone
  apply hxy
  apply hinj_codes
  simp only [List.map_map, Function.comp_def]
  rw [List.map_inj_left]
  intro u hu
  rw [← dist_eq_distFromLayers hconn (enumVerts a b r) (mem_enumVerts a b r)
    (subdivFinAdjBool a b r edgeAt) (subdivFinAdjBool_eq_true_iff a b r edgeAt) (hcov_u u hu) x,
    ← dist_eq_distFromLayers hconn (enumVerts a b r) (mem_enumVerts a b r)
      (subdivFinAdjBool a b r edgeAt) (subdivFinAdjBool_eq_true_iff a b r edgeAt) (hcov_u u hu) y]
  exact hnone u hu

private lemma image_subdivPartM_union_mQVert {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (edgeAt : Fin r → Fin (p - 1) × Fin (q - 1)) (hinj : Function.Injective edgeAt)
    (i : Fin (p - 1)) :
    edgeAtZdgIso hp hq hpq edgeAt hinj ''
      (subdivPartM hp hq hpq (edgeAtZdgM hp hq hpq edgeAt) i ∪
        {mQVert hp hq hpq (edgeAtZdgM hp hq hpq edgeAt) i}) =
      {x | x = .inl (.inl i) ∨ ∃ k : Fin r, (edgeAt k).1 = i ∧ x = .inr k} := by
  ext x
  simp only [Set.mem_image, Set.mem_union, mem_subdivPartM, Set.mem_singleton_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, (⟨j, hmem, rfl⟩ | rfl), rfl⟩
    · obtain ⟨k, hk⟩ := (mem_edgeAtSet_inl_inr edgeAt i j).mp (by
        rw [← sym2Map_edgeAtZdgM hp hq hpq edgeAt]
        exact ⟨_, hmem, by simp⟩)
      have hsub : mSubdivVert hp hq hpq i j hmem =
          mSubdivVert hp hq hpq (edgeAt k).1 (edgeAt k).2
            (mem_edgeAtZdgM hp hq hpq edgeAt k) := by
        have h1 : i = (edgeAt k).1 := (congrArg Prod.fst hk).symm
        have h2 : j = (edgeAt k).2 := (congrArg Prod.snd hk).symm
        subst h1; subst h2; rfl
      rw [hsub, edgeAtZdgIso_mSubdivVert]
      exact Or.inr ⟨k, congrArg Prod.fst hk, rfl⟩
    · exact Or.inl (edgeAtZdgIso_mQVert hp hq hpq edgeAt hinj i)
  · rintro (rfl | ⟨k, hki, rfl⟩)
    · exact ⟨mQVert hp hq hpq _ i, Or.inr rfl, edgeAtZdgIso_mQVert hp hq hpq edgeAt hinj i⟩
    · let j := (edgeAt k).2
      have hmem : s(qVert hp hq hpq i, pVert hp hq hpq j) ∈ edgeAtZdgM hp hq hpq edgeAt := by
        rw [← hki]; exact mem_edgeAtZdgM hp hq hpq edgeAt k
      have hsub : mSubdivVert hp hq hpq i j hmem =
          mSubdivVert hp hq hpq (edgeAt k).1 (edgeAt k).2
            (mem_edgeAtZdgM hp hq hpq edgeAt k) := by
        have h1 : i = (edgeAt k).1 := hki.symm
        subst h1; rfl
      refine ⟨mSubdivVert hp hq hpq i j hmem, Or.inl ⟨j, hmem, rfl⟩, ?_⟩
      rw [hsub, edgeAtZdgIso_mSubdivVert]

private lemma image_zdgInvisibleSet_edgeAtZdgM {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (edgeAt : Fin r → Fin (p - 1) × Fin (q - 1))
    (hinj : Function.Injective edgeAt) (W : Set ((Fin (p - 1) ⊕ Fin (q - 1)) ⊕ Fin r)) :
    edgeAtZdgIso hp hq hpq edgeAt hinj ''
      zdgInvisibleSet hp hq hpq (edgeAtZdgM hp hq hpq edgeAt)
        ((edgeAtZdgIso hp hq hpq edgeAt hinj).symm '' W) =
      {x | ∃ j : Fin (q - 1), x = .inl (.inr j) ∧ .inl (.inr j) ∉ W ∧
        ∀ k : Fin r, .inr k ∈ W → (edgeAt k).2 ≠ j} := by
  let M := edgeAtZdgM hp hq hpq edgeAt
  let φ := edgeAtZdgIso hp hq hpq edgeAt hinj
  let W_m := φ.symm '' W
  have him_W : ∀ z, z ∈ W_m ↔ φ z ∈ W := fun z ↦
    ⟨fun ⟨y, hy, hyz⟩ ↦ by rw [← hyz, φ.apply_symm_apply]; exact hy,
     fun hz ↦ ⟨φ z, hz, φ.symm_apply_apply z⟩⟩
  have hmSp_iff : ∀ x, x ∈ mSp p q M ↔ ∃ j : Fin (q - 1), x = mPVert hp hq hpq M j := fun x ↦ by
    rw [mSp_eq_range_mPVert hp hq hpq M, Set.mem_range]; exact exists_congr fun j ↦ eq_comm
  ext x
  rw [Set.mem_image, Set.mem_ofPred_eq]
  change (∃ w, w ∈ zdgInvisibleSet hp hq hpq M W_m ∧ φ w = x) ↔ _
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_zdgInvisibleSet, hmSp_iff] at hw
    rcases hw with ⟨⟨j, rfl⟩, hjW, hadj⟩
    refine ⟨j, edgeAtZdgIso_mPVert hp hq hpq edgeAt hinj j, ?_, fun k hkW hkj ↦ ?_⟩
    · intro hm; exact hjW ((him_W _).mpr (by rwa [edgeAtZdgIso_mPVert]))
    · let e : M := ⟨s(qVert hp hq hpq (edgeAt k).1, pVert hp hq hpq (edgeAt k).2),
        mem_edgeAtZdgM hp hq hpq edgeAt k⟩
      have heW : Sum.inr e ∈ W_m := (him_W _).mpr (by
        rw [← mSubdivVert_def hp hq hpq (edgeAt k).1 (edgeAt k).2
          (mem_edgeAtZdgM hp hq hpq edgeAt k), edgeAtZdgIso_mSubdivVert]
        exact hkW)
      refine hadj e heW ?_
      rw [mPVert_def, subdivideEdges_adj_inr_inl]
      refine ⟨qVert_adj_pVert hp hq hpq _ _, ?_⟩
      dsimp only [e]; rw [hkj]; exact Sym2.mem_mk_right _ _
  · rintro ⟨j, rfl, hjW, hno⟩
    refine ⟨mPVert hp hq hpq M j, (mem_zdgInvisibleSet hp hq hpq).mpr
      ⟨mPVert_mem_mSp hp hq hpq M j, ?_, fun e heW hadj ↦ ?_⟩,
      edgeAtZdgIso_mPVert hp hq hpq edgeAt hinj j⟩
    · intro hm; exact hjW (by rwa [him_W, edgeAtZdgIso_mPVert] at hm)
    · have hk_ex : ∃ k : Fin r, φ (.inr e) = .inr k := by
        rcases h : φ (.inr e) with (v | k)
        · exfalso
          have h1 : (Sum.inr e : Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕ M) =
              φ.symm (.inl v) := by rw [← h, φ.symm_apply_apply]
          rcases v with i | j'
          · rw [← edgeAtZdgIso_mQVert hp hq hpq edgeAt hinj i, φ.symm_apply_apply,
              mQVert_def] at h1
            exact Sum.inr_ne_inl h1
          · rw [← edgeAtZdgIso_mPVert hp hq hpq edgeAt hinj j', φ.symm_apply_apply,
              mPVert_def] at h1
            exact Sum.inr_ne_inl h1
        · exact ⟨k, rfl⟩
      obtain ⟨k, hk⟩ := hk_ex
      have hadj' : (subdivFinGraph (p - 1) (q - 1) r edgeAt).Adj (.inr k) (.inl (.inr j)) := by
        rw [← hk, ← edgeAtZdgIso_mPVert hp hq hpq edgeAt hinj j, φ.map_adj_iff]
        exact hadj
      exact hno k (hk ▸ (him_W _).mp heW) hadj'

end CounterexampleHelpers

/-! ### 2. Section 3 Counterexamples -/

section SectionThreeCounterexamples

private def ce1EdgeAt : Fin 4 → Fin 4 × Fin 6
  | 0 => (0, 3)
  | 1 => (0, 4)
  | 2 => (1, 4)
  | 3 => (1, 5)

private lemma ce1EdgeAt_inj : Function.Injective ce1EdgeAt := by
  intro k₁ k₂ h; fin_cases k₁ <;> fin_cases k₂ <;> simp_all [ce1EdgeAt]

private def ce1WList : List ((Fin 4 ⊕ Fin 6) ⊕ Fin 4) :=
  [.inl (.inl 0), .inl (.inl 1), .inl (.inl 2), .inl (.inr 0), .inl (.inr 1)]

/-- Concrete counterexample on `Γ(ℤ_35)` (`p = 5, q = 7`, `a = 4, b = 6`) to the first claim of
Section 3's good-partition distinguishing lemma (using `0`-indexed `Fin` labels; shift by `+1`
for paper labels): subdividing `M = {q_0 p_3, q_0 p_4, q_1 p_4, q_1 p_5}` with resolving set
`W_m = {q_0, q_1, q_2, p_0, p_1}` (`|W_m| = q - 2 = 5`, `e₁ = 2`, `g = 2`, `o = 0`, `a = 2`)
produces a good partition `M_0` whose set `V_0 = M_0 ∪ {q_0}` splits
`S_1 = {p_2, p_3, p_4, p_5}` into two disjoint subsets `{p_2, p_5}` and `{p_3, p_4}` of size `2`
each, so no subset `T ⊆ S_1` of cardinality `≤ 1` captures all distinctions made by `V_0 ∩ W_m`.
-/
theorem counterexample_lemma_3_4 :
    let hp5 : Nat.Prime 5 := by decide
    let hq7 : Nat.Prime 7 := by decide
    let hpq57 : 5 < 7 := by decide
    ∃ (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (5 * 7)))))
      (W_m : Set (Ring.nonZeroZeroDivisors (ZMod (5 * 7)) ⊕ M)),
      M ⊆ (SimpleGraph.zeroDivisorGraph (ZMod (5 * 7))).edgeSet ∧ M.ncard = 4 ∧
      W_m.Finite ∧ W_m.ncard = 7 - 2 ∧
      ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 7))).subdivideEdges M).IsMetricGenerator W_m ∧
      nullCount hp5 hq7 hpq57 M = 2 ∧
      goodCount hp5 hq7 hpq57 M = 2 ∧
      uniqueCount hp5 hq7 hpq57 M = 0 ∧
      (W_m ∩ mSq 5 7 M).ncard = (nullCount hp5 hq7 hpq57 M - 1) + 2 ∧
      ∃ i : Fin (5 - 1), IsGoodPartition hp5 hq7 hpq57 M i ∧
        let V_i := subdivPartM hp5 hq7 hpq57 M i ∪ {mQVert hp5 hq7 hpq57 M i}
        let S₁ := zdgInvisibleSet hp5 hq7 hpq57 M W_m
        (¬ ∃ T ⊆ S₁, T.ncard ≤ 1 ∧ ∀ s₁ ∈ S₁ \ T, ∀ s₂ ∈ S₁ \ T,
          metricCode ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 7))).subdivideEdges M)
              (V_i ∩ W_m) s₁ =
            metricCode ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 7))).subdivideEdges M)
              (V_i ∩ W_m) s₂) ∧
        (2 ≤ (metricCode ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 7))).subdivideEdges M)
            (V_i ∩ W_m) '' S₁).ncard ∧
          ∃ A B : Set (Ring.nonZeroZeroDivisors (ZMod (5 * 7)) ⊕ M),
            A ⊆ S₁ ∧ B ⊆ S₁ ∧ Disjoint A B ∧ 2 ≤ A.ncard ∧ 2 ≤ B.ncard ∧
            ∀ a ∈ A, ∀ b ∈ B,
              metricCode ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 7))).subdivideEdges M)
                  (V_i ∩ W_m) a ≠
                metricCode ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 7))).subdivideEdges M)
                  (V_i ∩ W_m) b) := by
  classical
  have hp5 : Nat.Prime 5 := by decide
  have hq7 : Nat.Prime 7 := by decide
  have hpq57 : 5 < 7 := by decide
  let M := edgeAtZdgM hp5 hq7 hpq57 ce1EdgeAt
  let φ := edgeAtZdgIso hp5 hq7 hpq57 ce1EdgeAt ce1EdgeAt_inj
  let W_m : Set (Ring.nonZeroZeroDivisors (ZMod (5 * 7)) ⊕ M) :=
    φ.symm '' ({x | x ∈ ce1WList} : Set _)
  have hW_fin : W_m.Finite := Set.Finite.image _ (List.finite_toSet ce1WList)
  have hW_card : W_m.ncard = 5 := by
    rw [Set.ncard_image_of_injective _ φ.symm.injective,
      show ({x | x ∈ ce1WList} : Set _) = (ce1WList.toFinset : Set _) by ext x; simp,
      Set.ncard_coe_finset]
    decide
  have hgen_fin : (subdivFinGraph 4 6 4 ce1EdgeAt).IsMetricGenerator
      ({x | x ∈ ce1WList} : Set _) :=
    isMetricGenerator_of_nodup_codes (by decide) (by decide) ce1EdgeAt_inj ce1WList
      (by decide) (by decide)
  have hgen :
      ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 7))).subdivideEdges M).IsMetricGenerator W_m :=
    φ.symm.isMetricGenerator_iff.mpr hgen_fin
  have hnull : nullCount hp5 hq7 hpq57 M = 2 := by
    rw [nullCount_edgeAtZdgM hp5 hq7 hpq57 ce1EdgeAt_inj]; decide
  have hgood : goodCount hp5 hq7 hpq57 M = 2 := by
    rw [goodCount_edgeAtZdgM hp5 hq7 hpq57 ce1EdgeAt_inj]; decide
  have huniq : uniqueCount hp5 hq7 hpq57 M = 0 := by
    rw [uniqueCount_edgeAtZdgM hp5 hq7 hpq57 ce1EdgeAt_inj]; decide
  have hSq : (W_m ∩ mSq 5 7 M).ncard = 3 := by
    have him : φ '' (W_m ∩ mSq 5 7 M) =
        ({x | x ∈ ce1WList} : Set _) ∩ Set.range (fun i : Fin 4 ↦ .inl (.inl i)) := by
      rw [Set.image_inter φ.injective, Set.image_image]
      simp only [φ.apply_symm_apply, Set.image_id']
      congr 1
      rw [mSq_eq_range_mQVert hp5 hq7 hpq57 M, ← Set.range_comp]
      exact congrArg Set.range (funext fun i ↦ edgeAtZdgIso_mQVert hp5 hq7 hpq57 ce1EdgeAt
        ce1EdgeAt_inj i)
    rw [← Set.ncard_image_of_injective _ φ.injective, him,
      show ({x | x ∈ ce1WList} : Set _) ∩ Set.range (fun i : Fin 4 ↦ .inl (.inl i)) =
        ((ce1WList.toFinset.filter fun x ↦ ∃ i : Fin 4, x = .inl (.inl i)) : Set _) by
          ext x; simp [eq_comm],
      Set.ncard_coe_finset]
    decide
  have hgood0 : IsGoodPartition hp5 hq7 hpq57 M 0 := by
    rw [isGoodPartition_iff, sym2Map_edgeAtZdgM, rowSubdivCount_edgeAtSet ce1EdgeAt_inj]
    decide
  let V₀ := subdivPartM hp5 hq7 hpq57 M 0 ∪ {mQVert hp5 hq7 hpq57 M 0}
  let S₁ := zdgInvisibleSet hp5 hq7 hpq57 M W_m
  have hV₀W : V₀ ∩ W_m = {mQVert hp5 hq7 hpq57 M 0} := by
    apply φ.injective.image_injective
    have hq0_im : φ (mQVert hp5 hq7 hpq57 M 0) = .inl (.inl 0) :=
      edgeAtZdgIso_mQVert hp5 hq7 hpq57 ce1EdgeAt ce1EdgeAt_inj 0
    rw [Set.image_inter φ.injective,
      image_subdivPartM_union_mQVert hp5 hq7 hpq57 ce1EdgeAt ce1EdgeAt_inj 0,
      Set.image_image, Set.image_singleton, hq0_im]
    simp only [φ.apply_symm_apply, Set.image_id']
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | ⟨k, _, rfl⟩, hx⟩
      · rfl
      · simp [ce1WList] at hx
    · rintro rfl
      exact ⟨Or.inl rfl, by simp [ce1WList]⟩
  have hS₁_im : φ '' S₁ =
      {.inl (.inr 2), .inl (.inr 3), .inl (.inr 4), .inl (.inr 5)} := by
    rw [image_zdgInvisibleSet_edgeAtZdgM hp5 hq7 hpq57 ce1EdgeAt ce1EdgeAt_inj]
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl, hjW, _⟩
      fin_cases j <;> simp [ce1WList] at hjW ⊢
    · rintro (rfl | rfl | rfl | rfl) <;>
        exact ⟨_, rfl, by simp [ce1WList], fun k hk ↦ by simp [ce1WList] at hk⟩
  have hS₁ : ∀ j : Fin 6, mPVert hp5 hq7 hpq57 M j ∈ S₁ ↔ 2 ≤ j.1 := by
    intro j
    rw [← φ.injective.mem_set_image, hS₁_im, edgeAtZdgIso_mPVert]
    fin_cases j <;> simp
  have hconnG : ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 7))).subdivideEdges M).Connected :=
    connected_subdivideEdges_zdg hp5 hq7 hpq57 (edgeAtZdgM_subset_edgeSet hp5 hq7 hpq57 ce1EdgeAt)
  have hconnFin : (subdivFinGraph 4 6 4 ce1EdgeAt).Connected := φ.connected_iff.mp hconnG
  have hcov0 : ∀ x, x ∈ (bfsData (enumVerts 4 6 4) (subdivFinAdjBool 4 6 4 ce1EdgeAt)
      (.inl (.inl 0))).2.2.2 := fun x ↦ by
    have h := (List.all_eq_true.mp (by decide :
      (enumVerts 4 6 4).all (fun z ↦ decide (z ∈
        (bfsData (enumVerts 4 6 4) (subdivFinAdjBool 4 6 4 ce1EdgeAt)
          (.inl (.inl 0))).2.2.2)) = true)) x (mem_enumVerts 4 6 4 x)
    exact of_decide_eq_true h
  have hdist0 : ∀ j : Fin 6,
      ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 7))).subdivideEdges M).dist
          (mPVert hp5 hq7 hpq57 M j) (mQVert hp5 hq7 hpq57 M 0) =
        distFromLayers (.inl (.inl 0))
          (bfsData (enumVerts 4 6 4) (subdivFinAdjBool 4 6 4 ce1EdgeAt) (.inl (.inl 0)))
          (.inl (.inr j)) := fun j ↦ by
    rw [SimpleGraph.dist_comm, ← φ.dist_eq, edgeAtZdgIso_mQVert, edgeAtZdgIso_mPVert]
    exact dist_eq_distFromLayers hconnFin (enumVerts 4 6 4) (mem_enumVerts 4 6 4)
      (subdivFinAdjBool 4 6 4 ce1EdgeAt) (subdivFinAdjBool_eq_true_iff 4 6 4 ce1EdgeAt) hcov0 _
  let q0 : ↥(V₀ ∩ W_m) := ⟨mQVert hp5 hq7 hpq57 M 0, by rw [hV₀W]; exact Set.mem_singleton _⟩
  have hd2 : ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 7))).subdivideEdges M).dist
      (mPVert hp5 hq7 hpq57 M 2) (mQVert hp5 hq7 hpq57 M 0) = 1 := by rw [hdist0]; decide
  have hd5 : ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 7))).subdivideEdges M).dist
      (mPVert hp5 hq7 hpq57 M 5) (mQVert hp5 hq7 hpq57 M 0) = 1 := by rw [hdist0]; decide
  have hd3 : ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 7))).subdivideEdges M).dist
      (mPVert hp5 hq7 hpq57 M 3) (mQVert hp5 hq7 hpq57 M 0) = 2 := by rw [hdist0]; decide
  have hd4 : ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 7))).subdivideEdges M).dist
      (mPVert hp5 hq7 hpq57 M 4) (mQVert hp5 hq7 hpq57 M 0) = 2 := by rw [hdist0]; decide
  let A : Set (Ring.nonZeroZeroDivisors (ZMod (5 * 7)) ⊕ M) :=
    {mPVert hp5 hq7 hpq57 M 2, mPVert hp5 hq7 hpq57 M 5}
  let B : Set (Ring.nonZeroZeroDivisors (ZMod (5 * 7)) ⊕ M) :=
    {mPVert hp5 hq7 hpq57 M 3, mPVert hp5 hq7 hpq57 M 4}
  have hA_sub : A ⊆ S₁ := by rintro x (rfl | rfl) <;> rw [hS₁] <;> decide
  have hB_sub : B ⊆ S₁ := by rintro x (rfl | rfl) <;> rw [hS₁] <;> decide
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro x (rfl | rfl) (h | h) <;>
      have h' := (mPVert_inj hp5 hq7 hpq57 M).mp h <;> cases h'
  have hA_card : A.ncard = 2 :=
    Set.ncard_pair (fun h ↦ by have := (mPVert_inj hp5 hq7 hpq57 M).mp h; cases this)
  have hB_card : B.ncard = 2 :=
    Set.ncard_pair (fun h ↦ by have := (mPVert_inj hp5 hq7 hpq57 M).mp h; cases this)
  have hAB_sep : ∀ a ∈ A, ∀ b ∈ B,
      metricCode ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 7))).subdivideEdges M)
          (V₀ ∩ W_m) a ≠
        metricCode ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 7))).subdivideEdges M)
          (V₀ ∩ W_m) b := by
    intro a ha b hb heq
    have hval := congrFun heq q0
    rw [metricCode_apply, metricCode_apply] at hval
    dsimp only [q0] at hval
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
  have hnoT : ¬ ∃ T ⊆ S₁, T.ncard ≤ 1 ∧ ∀ s₁ ∈ S₁ \ T, ∀ s₂ ∈ S₁ \ T,
      metricCode ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 7))).subdivideEdges M)
          (V₀ ∩ W_m) s₁ =
        metricCode ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 7))).subdivideEdges M)
          (V₀ ∩ W_m) s₂ := by
    rintro ⟨T, _, hTcard, hconst⟩
    have hTfin : T.Finite := (finite_mSp hp5 hq7 hpq57 M).subset
      (by intro x hx; exact ((mem_zdgInvisibleSet hp5 hq7 hpq57).mp (‹T ⊆ S₁› hx)).1)
    have ex_diff : ∀ X : Set _, X.ncard = 2 → ∃ x ∈ X, x ∉ T := fun X hX ↦ by
      by_contra hnone; push Not at hnone
      have hle := Set.ncard_le_ncard hnone hTfin; omega
    obtain ⟨a, haA, haT⟩ := ex_diff A hA_card
    obtain ⟨b, hbB, hbT⟩ := ex_diff B hB_card
    exact hAB_sep a haA b hbB (hconst a ⟨hA_sub haA, haT⟩ b ⟨hB_sub hbB, hbT⟩)
  have him_card :
      2 ≤ (metricCode ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 7))).subdivideEdges M)
        (V₀ ∩ W_m) '' S₁).ncard := by
    let p2 := mPVert hp5 hq7 hpq57 M 2
    let p3 := mPVert hp5 hq7 hpq57 M 3
    have hsub2 :
        ({metricCode ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 7))).subdivideEdges M)
            (V₀ ∩ W_m) p2,
          metricCode ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 7))).subdivideEdges M)
            (V₀ ∩ W_m) p3} : Set _) ⊆
        metricCode ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 7))).subdivideEdges M)
          (V₀ ∩ W_m) '' S₁ := by
      rintro f (rfl | rfl)
      · exact ⟨p2, hA_sub (Or.inl rfl), rfl⟩
      · exact ⟨p3, hB_sub (Or.inl rfl), rfl⟩
    have hne :
        metricCode ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 7))).subdivideEdges M)
            (V₀ ∩ W_m) p2 ≠
          metricCode ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 7))).subdivideEdges M)
            (V₀ ∩ W_m) p3 :=
      hAB_sep p2 (Or.inl rfl) p3 (Or.inl rfl)
    have hfin_im :
        (metricCode ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 7))).subdivideEdges M)
          (V₀ ∩ W_m) '' S₁).Finite :=
      ((finite_mSp hp5 hq7 hpq57 M).subset
        (zdgInvisibleSet_subset_mSp hp5 hq7 hpq57 M W_m)).image _
    simpa [Set.ncard_pair hne] using Set.ncard_le_ncard hsub2 hfin_im
  refine ⟨M, W_m, edgeAtZdgM_subset_edgeSet hp5 hq7 hpq57 ce1EdgeAt,
    ncard_edgeAtZdgM hp5 hq7 hpq57 ce1EdgeAt_inj, hW_fin, hW_card, hgen, hnull, hgood, huniq,
    by omega, 0, hgood0, hnoT, him_card, A, B, hA_sub, hB_sub, hAB_disj, by omega, by omega,
    hAB_sep⟩

private def ce2EdgeAt : Fin 9 → Fin 6 × Fin 10
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (0, 2)
  | 3 => (0, 6)
  | 4 => (0, 8)
  | 5 => (1, 0)
  | 6 => (1, 2)
  | 7 => (1, 7)
  | 8 => (1, 8)

private lemma ce2EdgeAt_inj : Function.Injective ce2EdgeAt := by
  intro k₁ k₂ h; fin_cases k₁ <;> fin_cases k₂ <;> simp_all [ce2EdgeAt]

private def ce2WList : List ((Fin 6 ⊕ Fin 10) ⊕ Fin 9) :=
  [.inl (.inl 2), .inl (.inl 3), .inl (.inl 4), .inr 0, .inr 1, .inr 6,
   .inl (.inr 3), .inl (.inr 4), .inl (.inr 5)]

private def ce2NguList : List ((Fin 6 ⊕ Fin 10) ⊕ Fin 9) :=
  [.inl (.inl 2), .inl (.inl 3), .inl (.inl 4),
   .inl (.inr 3), .inl (.inr 4), .inl (.inr 5)]

private def ce2S1List : List ((Fin 6 ⊕ Fin 10) ⊕ Fin 9) :=
  [.inl (.inr 6), .inl (.inr 7), .inl (.inr 8), .inl (.inr 9)]

private lemma mem_ce2WList_of_mem_ce2NguList : ∀ u ∈ ce2NguList, u ∈ ce2WList := by decide

private lemma ce2_ngu_distVal :
    ∀ u ∈ ce2NguList, ∀ x ∈ ce2S1List,
      distFromLayers u (bfsData (enumVerts 6 10 9) (subdivFinAdjBool 6 10 9 ce2EdgeAt) u) x =
        (match u with | .inl (.inl _) => 1 | _ => 2) := by
  decide

private lemma ce2_gu_sep :
    ∀ x ∈ ce2S1List, ∀ y ∈ ce2S1List,
      distFromLayers (.inr 0)
        (bfsData (enumVerts 6 10 9) (subdivFinAdjBool 6 10 9 ce2EdgeAt) (.inr 0)) x =
      distFromLayers (.inr 0)
        (bfsData (enumVerts 6 10 9) (subdivFinAdjBool 6 10 9 ce2EdgeAt) (.inr 0)) y →
      distFromLayers (.inr 6)
        (bfsData (enumVerts 6 10 9) (subdivFinAdjBool 6 10 9 ce2EdgeAt) (.inr 6)) x =
      distFromLayers (.inr 6)
        (bfsData (enumVerts 6 10 9) (subdivFinAdjBool 6 10 9 ce2EdgeAt) (.inr 6)) y →
      x = y := by
  decide

/-- Concrete counterexample on `Γ(ℤ_77)` (`p = 7, q = 11`, `a = 6, b = 10`) refuting both the
good-partition bound in Section 3 and its global `g + a` corollary: with `M` of size `9`
(`e₁ = 4`, `g = 2`, `o = 0`) and resolving set `W_m` of size `9 = q - 2` (`a = 0`), every
landmark outside the good/unique sets `V_0 ∪ V_1` (`0`-indexed `Fin`, corresponding to
`V_1 ∪ V_2`) gives the identical distance tuple `(1, 1, 1, 2, 2, 2)` on all `4` vertices of
`S_1 = {p_6, p_7, p_8, p_9}` (`{p_7, ..., p_{10}}`), while `V_0 ∪ V_1` distinguishes all `4`
vertices (`3 > g + a = 2`). -/
theorem counterexample_lemma_3_4_and_coro_3_2 :
    let hp7 : Nat.Prime 7 := by decide
    let hq11 : Nat.Prime 11 := by decide
    let hpq711 : 7 < 11 := by decide
    ∃ (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (7 * 11)))))
      (W_m : Set (Ring.nonZeroZeroDivisors (ZMod (7 * 11)) ⊕ M)),
      M ⊆ (SimpleGraph.zeroDivisorGraph (ZMod (7 * 11))).edgeSet ∧
      W_m.Finite ∧ W_m.ncard = 11 - 2 ∧
      ((SimpleGraph.zeroDivisorGraph (ZMod (7 * 11))).subdivideEdges M).IsMetricGenerator W_m ∧
      nullCount hp7 hq11 hpq711 M = 4 ∧
      goodCount hp7 hq11 hpq711 M = 2 ∧
      uniqueCount hp7 hq11 hpq711 M = 0 ∧
      (W_m ∩ mSq 7 11 M).ncard = (nullCount hp7 hq11 hpq711 M - 1) + 0 ∧
      let goodUniqueLandmarks : Set _ :=
        (⋃ (i : Fin (7 - 1))
          (_ : IsGoodPartition hp7 hq11 hpq711 M i ∨ IsUniquePartition hp7 hq11 hpq711 M i),
          subdivPartM hp7 hq11 hpq711 M i ∪ {mQVert hp7 hq11 hpq711 M i}) ∩ W_m
      let nonGoodUniqueLandmarks : Set _ := W_m \ goodUniqueLandmarks
      let S₁ := zdgInvisibleSet hp7 hq11 hpq711 M W_m
      S₁.ncard = 4 ∧
      (∀ s₁ ∈ S₁, ∀ s₂ ∈ S₁,
        metricCode ((SimpleGraph.zeroDivisorGraph (ZMod (7 * 11))).subdivideEdges M)
            nonGoodUniqueLandmarks s₁ =
          metricCode ((SimpleGraph.zeroDivisorGraph (ZMod (7 * 11))).subdivideEdges M)
            nonGoodUniqueLandmarks s₂) ∧
      Set.InjOn
        (metricCode ((SimpleGraph.zeroDivisorGraph (ZMod (7 * 11))).subdivideEdges M)
          goodUniqueLandmarks) S₁ ∧
      (∀ B ⊆ S₁, (∀ s₁ ∈ B, ∀ s₂ ∈ B,
        metricCode ((SimpleGraph.zeroDivisorGraph (ZMod (7 * 11))).subdivideEdges M)
            goodUniqueLandmarks s₁ =
          metricCode ((SimpleGraph.zeroDivisorGraph (ZMod (7 * 11))).subdivideEdges M)
            goodUniqueLandmarks s₂) →
        goodCount hp7 hq11 hpq711 M + 0 < (S₁ \ B).ncard) := by
  classical
  have hp7 : Nat.Prime 7 := by decide
  have hq11 : Nat.Prime 11 := by decide
  have hpq711 : 7 < 11 := by decide
  let M := edgeAtZdgM hp7 hq11 hpq711 ce2EdgeAt
  let φ := edgeAtZdgIso hp7 hq11 hpq711 ce2EdgeAt ce2EdgeAt_inj
  let W_m : Set (Ring.nonZeroZeroDivisors (ZMod (7 * 11)) ⊕ M) :=
    φ.symm '' ({x | x ∈ ce2WList} : Set _)
  have hW_fin : W_m.Finite := Set.Finite.image _ (List.finite_toSet ce2WList)
  have hW_card : W_m.ncard = 9 := by
    rw [Set.ncard_image_of_injective _ φ.symm.injective,
      show ({x | x ∈ ce2WList} : Set _) = (ce2WList.toFinset : Set _) by ext x; simp,
      Set.ncard_coe_finset]
    decide
  have hgen_fin : (subdivFinGraph 6 10 9 ce2EdgeAt).IsMetricGenerator
      ({x | x ∈ ce2WList} : Set _) :=
    isMetricGenerator_of_nodup_codes (by decide) (by decide) ce2EdgeAt_inj ce2WList
      (by decide) (by decide)
  have hgen :
      ((SimpleGraph.zeroDivisorGraph (ZMod (7 * 11))).subdivideEdges M).IsMetricGenerator W_m :=
    φ.symm.isMetricGenerator_iff.mpr hgen_fin
  have hnull : nullCount hp7 hq11 hpq711 M = 4 := by
    rw [nullCount_edgeAtZdgM hp7 hq11 hpq711 ce2EdgeAt_inj]; decide
  have hgood : goodCount hp7 hq11 hpq711 M = 2 := by
    rw [goodCount_edgeAtZdgM hp7 hq11 hpq711 ce2EdgeAt_inj]; decide
  have huniq : uniqueCount hp7 hq11 hpq711 M = 0 := by
    rw [uniqueCount_edgeAtZdgM hp7 hq11 hpq711 ce2EdgeAt_inj]; decide
  have hSq : (W_m ∩ mSq 7 11 M).ncard = 3 := by
    have him : φ '' (W_m ∩ mSq 7 11 M) =
        ({x | x ∈ ce2WList} : Set _) ∩ Set.range (fun i : Fin 6 ↦ .inl (.inl i)) := by
      rw [Set.image_inter φ.injective, Set.image_image]
      simp only [φ.apply_symm_apply, Set.image_id']
      congr 1
      rw [mSq_eq_range_mQVert hp7 hq11 hpq711 M, ← Set.range_comp]
      exact congrArg Set.range (funext fun i ↦ edgeAtZdgIso_mQVert hp7 hq11 hpq711 ce2EdgeAt
        ce2EdgeAt_inj i)
    rw [← Set.ncard_image_of_injective _ φ.injective, him,
      show ({x | x ∈ ce2WList} : Set _) ∩ Set.range (fun i : Fin 6 ↦ .inl (.inl i)) =
        ((ce2WList.toFinset.filter fun x ↦ ∃ i : Fin 6, x = .inl (.inl i)) : Set _) by
          ext x; simp [eq_comm],
      Set.ncard_coe_finset]
    decide
  let goodUniqueLandmarks : Set (Ring.nonZeroZeroDivisors (ZMod (7 * 11)) ⊕ M) :=
    (⋃ (i : Fin (7 - 1))
      (_ : IsGoodPartition hp7 hq11 hpq711 M i ∨ IsUniquePartition hp7 hq11 hpq711 M i),
      subdivPartM hp7 hq11 hpq711 M i ∪ {mQVert hp7 hq11 hpq711 M i}) ∩ W_m
  let nonGoodUniqueLandmarks : Set (Ring.nonZeroZeroDivisors (ZMod (7 * 11)) ⊕ M) :=
    W_m \ goodUniqueLandmarks
  let S₁ := zdgInvisibleSet hp7 hq11 hpq711 M W_m
  have hgu_iff : ∀ i : Fin 6,
      (IsGoodPartition hp7 hq11 hpq711 M i ∨ IsUniquePartition hp7 hq11 hpq711 M i) ↔
        i = 0 ∨ i = 1 := fun i ↦ by
    rw [isGoodPartition_iff, isUniquePartition_iff, sym2Map_edgeAtZdgM,
      rowSubdivCount_edgeAtSet ce2EdgeAt_inj]
    fin_cases i <;> decide
  have him_i : ∀ i : Fin 6,
      φ '' (subdivPartM hp7 hq11 hpq711 M i ∪ {mQVert hp7 hq11 hpq711 M i}) =
        {x | x = .inl (.inl i) ∨ ∃ k : Fin 9, (ce2EdgeAt k).1 = i ∧ x = .inr k} :=
    image_subdivPartM_union_mQVert hp7 hq11 hpq711 ce2EdgeAt ce2EdgeAt_inj
  have hgu_im : φ '' goodUniqueLandmarks = ({.inr 0, .inr 1, .inr 6} : Set _) := by
    rw [Set.image_inter φ.injective, Set.image_iUnion₂, Set.image_image]
    simp only [φ.apply_symm_apply, Set.image_id', him_i]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨i, hi, rfl | ⟨k, _, rfl⟩⟩, hzW⟩
      · rcases (hgu_iff i).mp hi with rfl | rfl <;> simp [ce2WList] at hzW
      · fin_cases k <;> simp [ce2WList] at hzW <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨0, (hgu_iff 0).mpr (Or.inl rfl), Or.inr ⟨0, rfl, rfl⟩⟩, by simp [ce2WList]⟩
      · exact ⟨⟨0, (hgu_iff 0).mpr (Or.inl rfl), Or.inr ⟨1, rfl, rfl⟩⟩, by simp [ce2WList]⟩
      · exact ⟨⟨1, (hgu_iff 1).mpr (Or.inr rfl), Or.inr ⟨6, rfl, rfl⟩⟩, by simp [ce2WList]⟩
  have hngu_im : φ '' nonGoodUniqueLandmarks =
      {.inl (.inl 2), .inl (.inl 3), .inl (.inl 4),
       .inl (.inr 3), .inl (.inr 4), .inl (.inr 5)} := by
    rw [Set.image_sdiff φ.injective, Set.image_image]
    simp only [φ.apply_symm_apply, Set.image_id', hgu_im]
    ext z
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      ce2WList, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨(rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl), hnot⟩ <;> simp_all
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  have hS₁_im : φ '' S₁ =
      {.inl (.inr 6), .inl (.inr 7), .inl (.inr 8), .inl (.inr 9)} := by
    rw [image_zdgInvisibleSet_edgeAtZdgM hp7 hq11 hpq711 ce2EdgeAt ce2EdgeAt_inj]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl, hjW, hno⟩
      have hj_ne0 : j ≠ 0 := fun h ↦ by subst h; exact hno 0 (by simp [ce2WList]) rfl
      have hj_ne1 : j ≠ 1 := fun h ↦ by subst h; exact hno 1 (by simp [ce2WList]) rfl
      have hj_ne2 : j ≠ 2 := fun h ↦ by subst h; exact hno 6 (by simp [ce2WList]) rfl
      fin_cases j <;> simp [ce2WList] at hjW hj_ne0 hj_ne1 hj_ne2 ⊢
    · rintro (rfl | rfl | rfl | rfl) <;>
        exact ⟨_, rfl, by simp [ce2WList], fun k hk ↦ by
          fin_cases k <;> simp [ce2WList, ce2EdgeAt] at hk ⊢⟩
  have hS₁_card : S₁.ncard = 4 := by
    rw [← Set.ncard_image_of_injective _ φ.injective, hS₁_im]
    have hp67 : (Sum.inl (.inr 6) : (Fin 6 ⊕ Fin 10) ⊕ Fin 9) ∉
        ({.inl (.inr 7), .inl (.inr 8), .inl (.inr 9)} : Set _) := by simp
    have hp78 : (Sum.inl (.inr 7) : (Fin 6 ⊕ Fin 10) ⊕ Fin 9) ∉
        ({.inl (.inr 8), .inl (.inr 9)} : Set _) := by simp
    have hp89 : (Sum.inl (.inr 8) : (Fin 6 ⊕ Fin 10) ⊕ Fin 9) ≠ .inl (.inr 9) := by simp
    rw [Set.ncard_insert_of_notMem hp67, Set.ncard_insert_of_notMem hp78, Set.ncard_pair hp89]
  have hconnG : ((SimpleGraph.zeroDivisorGraph (ZMod (7 * 11))).subdivideEdges M).Connected :=
    connected_subdivideEdges_zdg hp7 hq11 hpq711
      (edgeAtZdgM_subset_edgeSet hp7 hq11 hpq711 ce2EdgeAt)
  have hconnFin : (subdivFinGraph 6 10 9 ce2EdgeAt).Connected := φ.connected_iff.mp hconnG
  have hcov_u : ∀ u ∈ ce2WList, ∀ x,
      x ∈ (bfsData (enumVerts 6 10 9) (subdivFinAdjBool 6 10 9 ce2EdgeAt) u).2.2.2 := by
    have h := List.all_eq_true.mp (by decide :
      ce2WList.all (fun u ↦
        let r4 := (bfsData (enumVerts 6 10 9) (subdivFinAdjBool 6 10 9 ce2EdgeAt) u).2.2.2
        (enumVerts 6 10 9).all fun x ↦ decide (x ∈ r4)) = true)
    intro u hu x
    exact of_decide_eq_true (List.all_eq_true.mp (h u hu) x (mem_enumVerts 6 10 9 x))
  have hdist_W : ∀ u ∈ ce2WList, ∀ x,
      (subdivFinGraph 6 10 9 ce2EdgeAt).dist u x =
        distFromLayers u
          (bfsData (enumVerts 6 10 9) (subdivFinAdjBool 6 10 9 ce2EdgeAt) u) x :=
    fun u hu x ↦ dist_eq_distFromLayers hconnFin (enumVerts 6 10 9) (mem_enumVerts 6 10 9)
      (subdivFinAdjBool 6 10 9 ce2EdgeAt) (subdivFinAdjBool_eq_true_iff 6 10 9 ce2EdgeAt)
      (hcov_u u hu) x
  have hngu_const : ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₁,
      metricCode ((SimpleGraph.zeroDivisorGraph (ZMod (7 * 11))).subdivideEdges M)
          nonGoodUniqueLandmarks s₁ =
        metricCode ((SimpleGraph.zeroDivisorGraph (ZMod (7 * 11))).subdivideEdges M)
          nonGoodUniqueLandmarks s₂ := by
    intro s₁ hs₁ s₂ hs₂
    rw [metricCode_eq_iff]
    intro w hw
    have hw_list : φ w ∈ ce2NguList := by
      have hw' := Set.mem_image_of_mem φ hw; rw [hngu_im] at hw'; simpa [ce2NguList] using hw'
    have hs₁_list : φ s₁ ∈ ce2S1List := by
      have hs₁' := Set.mem_image_of_mem φ hs₁; rw [hS₁_im] at hs₁'; simpa [ce2S1List] using hs₁'
    have hs₂_list : φ s₂ ∈ ce2S1List := by
      have hs₂' := Set.mem_image_of_mem φ hs₂; rw [hS₁_im] at hs₂'; simpa [ce2S1List] using hs₂'
    rw [SimpleGraph.dist_comm (u := s₁), SimpleGraph.dist_comm (u := s₂),
      ← φ.dist_eq, ← φ.dist_eq,
      hdist_W (φ w) (mem_ce2WList_of_mem_ce2NguList _ hw_list) (φ s₁),
      hdist_W (φ w) (mem_ce2WList_of_mem_ce2NguList _ hw_list) (φ s₂),
      ce2_ngu_distVal (φ w) hw_list (φ s₁) hs₁_list,
      ce2_ngu_distVal (φ w) hw_list (φ s₂) hs₂_list]
  let w₀ : Ring.nonZeroZeroDivisors (ZMod (7 * 11)) ⊕ M := φ.symm (.inr 0)
  let w₁ : Ring.nonZeroZeroDivisors (ZMod (7 * 11)) ⊕ M := φ.symm (.inr 6)
  have hw₀ : w₀ ∈ goodUniqueLandmarks :=
    φ.injective.mem_set_image.mp (by rw [hgu_im, φ.apply_symm_apply]; simp)
  have hw₁ : w₁ ∈ goodUniqueLandmarks :=
    φ.injective.mem_set_image.mp (by rw [hgu_im, φ.apply_symm_apply]; simp)
  have hgu_inj : Set.InjOn
      (metricCode ((SimpleGraph.zeroDivisorGraph (ZMod (7 * 11))).subdivideEdges M)
        goodUniqueLandmarks) S₁ := by
    intro s₁ hs₁ s₂ hs₂ heq
    have h0 := congrFun heq ⟨w₀, hw₀⟩
    have h1 := congrFun heq ⟨w₁, hw₁⟩
    rw [metricCode_apply, metricCode_apply] at h0 h1
    rw [SimpleGraph.dist_comm (u := s₁), SimpleGraph.dist_comm (u := s₂),
      ← φ.dist_eq, ← φ.dist_eq, φ.apply_symm_apply] at h0 h1
    rw [hdist_W (.inr 0) (by decide) (φ s₁), hdist_W (.inr 0) (by decide) (φ s₂)] at h0
    rw [hdist_W (.inr 6) (by decide) (φ s₁), hdist_W (.inr 6) (by decide) (φ s₂)] at h1
    have hs₁_list : φ s₁ ∈ ce2S1List := by
      have hs₁' := Set.mem_image_of_mem φ hs₁; rw [hS₁_im] at hs₁'; simpa [ce2S1List] using hs₁'
    have hs₂_list : φ s₂ ∈ ce2S1List := by
      have hs₂' := Set.mem_image_of_mem φ hs₂; rw [hS₁_im] at hs₂'; simpa [ce2S1List] using hs₂'
    exact φ.injective (ce2_gu_sep (φ s₁) hs₁_list (φ s₂) hs₂_list h0 h1)
  have hgt : ∀ B ⊆ S₁, (∀ s₁ ∈ B, ∀ s₂ ∈ B,
      metricCode ((SimpleGraph.zeroDivisorGraph (ZMod (7 * 11))).subdivideEdges M)
          goodUniqueLandmarks s₁ =
        metricCode ((SimpleGraph.zeroDivisorGraph (ZMod (7 * 11))).subdivideEdges M)
          goodUniqueLandmarks s₂) →
      goodCount hp7 hq11 hpq711 M + 0 < (S₁ \ B).ncard := by
    intro B hBS hconst
    have hS₁_fin : S₁.Finite :=
      (finite_mSp hp7 hq11 hpq711 M).subset (zdgInvisibleSet_subset_mSp hp7 hq11 hpq711 M W_m)
    have hB_fin : B.Finite := hS₁_fin.subset hBS
    have hB_le1 : B.ncard ≤ 1 := (Set.ncard_le_one_iff hB_fin).mpr fun b₁ b₂ ↦
      hgu_inj (hBS b₁) (hBS b₂) (hconst _ b₁ _ b₂)
    have hpart := Set.ncard_inter_add_ncard_sdiff_eq_ncard S₁ B hS₁_fin
    have hleB : (S₁ ∩ B).ncard ≤ B.ncard := Set.ncard_le_ncard Set.inter_subset_right hB_fin
    omega
  refine ⟨M, W_m, edgeAtZdgM_subset_edgeSet hp7 hq11 hpq711 ce2EdgeAt, hW_fin, hW_card, hgen,
    hnull, hgood, huniq, by omega, hS₁_card, hngu_const, hgu_inj, hgt⟩

/-- Counterexample to the original proof witness in `thm-general-matching` at the boundary
`p = 3, q = 5, r = 1` (`K_{2, 4}`): in `0`-indexed `Fin` notation (matching `{q_1, p_2, p_3}` in
`1`-indexed paper labels), the candidate `{q_0, p_1, p_2}` has size `3 = p + q - r - 4`, yet
assigns the identical distance tuple `(1, 2, 2)` to `p_3` and `m_{0,0}` (`p_4` and `m_1` in
`1`-indexed labels), whereas the repaired canonical witness `zdgMatchingWitness` has size `3` and
is a metric basis. -/
theorem counterexample_thm_general_matching_witness :
    let hp3 : Nat.Prime 3 := by decide
    let hq5 : Nat.Prime 5 := by decide
    let hpq35 : 3 < 5 := by decide
    let M := zdgMatchingSet hp3 hq5 hpq35 1
    let hmem : s(qVert hp3 hq5 hpq35 0, pVert hp3 hq5 hpq35 0) ∈ M :=
      (mem_sym2Map_zdgBipartiteIso_inl_inr hp3 hq5 hpq35 M 0 0).mp (by
        rw [sym2Map_zdgBipartiteIso_zdgMatchingSet, Finset.mem_coe, mem_matchingSet]
        exact ⟨0, 0, rfl, by decide, rfl⟩)
    let W_paper : Set (Ring.nonZeroZeroDivisors (ZMod (3 * 5)) ⊕ M) :=
      {mQVert hp3 hq5 hpq35 M 0, mPVert hp3 hq5 hpq35 M 1, mPVert hp3 hq5 hpq35 M 2}
    (SimpleGraph.zeroDivisorGraph (ZMod (3 * 5))).IsMatchingSet M ∧ M.ncard = 1 ∧
    W_paper.ncard = 3 + 5 - 1 - 4 ∧
    ¬ ((SimpleGraph.zeroDivisorGraph (ZMod (3 * 5))).subdivideEdges M).IsMetricGenerator
        W_paper ∧
    mPVert hp3 hq5 hpq35 M 3 ≠ mSubdivVert hp3 hq5 hpq35 0 0 hmem ∧
    metricCode ((SimpleGraph.zeroDivisorGraph (ZMod (3 * 5))).subdivideEdges M)
        W_paper (mPVert hp3 hq5 hpq35 M 3) =
      metricCode ((SimpleGraph.zeroDivisorGraph (ZMod (3 * 5))).subdivideEdges M)
        W_paper (mSubdivVert hp3 hq5 hpq35 0 0 hmem) ∧
    let W_repaired := zdgMatchingWitness hp3 hq5 hpq35 1
    W_repaired.ncard = 3 + 5 - 1 - 4 ∧
    ((SimpleGraph.zeroDivisorGraph (ZMod (3 * 5))).subdivideEdges M).IsMetricBasis W_repaired := by
  have hp3 : Nat.Prime 3 := by decide
  have hq5 : Nat.Prime 5 := by decide
  have hpq35 : 3 < 5 := by decide
  let M := zdgMatchingSet hp3 hq5 hpq35 1
  have hmem : s(qVert hp3 hq5 hpq35 0, pVert hp3 hq5 hpq35 0) ∈ M :=
    (mem_sym2Map_zdgBipartiteIso_inl_inr hp3 hq5 hpq35 M 0 0).mp (by
      rw [sym2Map_zdgBipartiteIso_zdgMatchingSet, Finset.mem_coe, mem_matchingSet]
      exact ⟨0, 0, rfl, by decide, rfl⟩)
  let W_paper : Set (Ring.nonZeroZeroDivisors (ZMod (3 * 5)) ⊕ M) :=
    {mQVert hp3 hq5 hpq35 M 0, mPVert hp3 hq5 hpq35 M 1, mPVert hp3 hq5 hpq35 M 2}
  let φ : ((SimpleGraph.zeroDivisorGraph (ZMod (3 * 5))).subdivideEdges M) ≃g
      ((completeBipartiteGraph (Fin 2) (Fin 4)).subdivideEdges
        (matchingSet 2 4 1 : Set (Sym2 (Fin 2 ⊕ Fin 4)))) :=
    (zdgSubdivIso hp3 hq5 hpq35 M).trans
      (subdivideEdgesCongrIso (completeBipartiteGraph (Fin 2) (Fin 4))
        (sym2Map_zdgBipartiteIso_zdgMatchingSet hp3 hq5 hpq35 1))
  have hφ_Q0 : φ (mQVert hp3 hq5 hpq35 M 0) = .inl (.inl 0) := by
    dsimp [φ, subdivideEdgesCongrIso]; rw [zdgSubdivIso_mQVert]
  have hφ_P : ∀ j : Fin 4, φ (mPVert hp3 hq5 hpq35 M j) = .inl (.inr j) := fun j ↦ by
    dsimp [φ, subdivideEdgesCongrIso]; rw [zdgSubdivIso_mPVert]
  have hφ_W : φ '' W_paper = ({.inl (.inl 0), .inl (.inr 1), .inl (.inr 2)} :
      Set ((Fin 2 ⊕ Fin 4) ⊕ (matchingSet 2 4 1 : Set (Sym2 (Fin 2 ⊕ Fin 4))))) := by
    simp only [W_paper, Set.image_insert_eq, Set.image_singleton, hφ_Q0, hφ_P]
  have hφ_p3 : φ (mPVert hp3 hq5 hpq35 M 3) = .inl (.inr 3) := hφ_P 3
  have hφ_m0 : φ (mSubdivVert hp3 hq5 hpq35 0 0 hmem) =
      .inr (matchingSubdivVert (by decide) (by decide) (0 : Fin 1)) := by
    dsimp [φ, subdivideEdgesCongrIso]
    rw [zdgSubdivIso_subdivVert]
    exact congrArg Sum.inr (Subtype.ext (by rw [matchingSubdivVert_val]; rfl))
  have hM : (SimpleGraph.zeroDivisorGraph (ZMod (3 * 5))).IsMatchingSet M :=
    isMatchingSet_zdgMatchingSet hp3 hq5 hpq35 1
  have hM_card : M.ncard = 1 := ncard_zdgMatchingSet hp3 hq5 hpq35 (by decide)
  have hW_card : W_paper.ncard = 3 := by
    have hq_not : mQVert hp3 hq5 hpq35 M 0 ∉
        ({mPVert hp3 hq5 hpq35 M 1, mPVert hp3 hq5 hpq35 M 2} : Set _) := by
      rintro (h | h) <;> exact mQVert_ne_mPVert hp3 hq5 hpq35 M _ _ h
    have hp_ne : mPVert hp3 hq5 hpq35 M 1 ≠ mPVert hp3 hq5 hpq35 M 2 := by
      intro h; have := (mPVert_inj hp3 hq5 hpq35 M).mp h; cases this
    rw [Set.ncard_insert_of_notMem hq_not, Set.ncard_pair hp_ne]
  have hnot_gen :
      ¬ ((SimpleGraph.zeroDivisorGraph (ZMod (3 * 5))).subdivideEdges M).IsMetricGenerator
          W_paper := by
    rw [← φ.isMetricGenerator_iff, hφ_W]
    exact not_isMetricGenerator_triple_two_four_one
  have hne : mPVert hp3 hq5 hpq35 M 3 ≠ mSubdivVert hp3 hq5 hpq35 0 0 hmem :=
    mPVert_ne_mSubdivVert hp3 hq5 hpq35 3 0 0 hmem
  have hcode :
      metricCode ((SimpleGraph.zeroDivisorGraph (ZMod (3 * 5))).subdivideEdges M)
          W_paper (mPVert hp3 hq5 hpq35 M 3) =
        metricCode ((SimpleGraph.zeroDivisorGraph (ZMod (3 * 5))).subdivideEdges M)
          W_paper (mSubdivVert hp3 hq5 hpq35 0 0 hmem) := by
    rw [metricCode_eq_iff]
    rintro w (rfl | rfl | rfl)
    · rw [SimpleGraph.dist_comm (u := mPVert hp3 hq5 hpq35 M 3),
        SimpleGraph.dist_comm (u := mSubdivVert hp3 hq5 hpq35 0 0 hmem),
        ← φ.dist_eq, ← φ.dist_eq, hφ_Q0, hφ_p3, hφ_m0,
        subdivideEdges_matchingSet_dist_inl_inr (by decide) (by decide),
        subdivideEdges_matchingSet_dist_inl_matchingSubdivVert (by decide) (by decide)]
      decide
    · rw [SimpleGraph.dist_comm (u := mPVert hp3 hq5 hpq35 M 3),
        SimpleGraph.dist_comm (u := mSubdivVert hp3 hq5 hpq35 0 0 hmem),
        ← φ.dist_eq, ← φ.dist_eq, hφ_P 1, hφ_p3, hφ_m0,
        subdivideEdges_matchingSet_dist_inr_inr (by decide) (by decide)
          (by decide : (1 : Fin 4) ≠ 3),
        subdivideEdges_matchingSet_dist_inr_matchingSubdivVert (by decide) (by decide)]
      decide
    · rw [SimpleGraph.dist_comm (u := mPVert hp3 hq5 hpq35 M 3),
        SimpleGraph.dist_comm (u := mSubdivVert hp3 hq5 hpq35 0 0 hmem),
        ← φ.dist_eq, ← φ.dist_eq, hφ_P 2, hφ_p3, hφ_m0,
        subdivideEdges_matchingSet_dist_inr_inr (by decide) (by decide)
          (by decide : (2 : Fin 4) ≠ 3),
        subdivideEdges_matchingSet_dist_inr_matchingSubdivVert (by decide) (by decide)]
      decide
  have hrep_basis :
      ((SimpleGraph.zeroDivisorGraph (ZMod (3 * 5))).subdivideEdges M).IsMetricBasis
        (zdgMatchingWitness hp3 hq5 hpq35 1) :=
    isMetricBasis_zdgMatchingWitness hp3 hq5 hpq35 (by decide)
  have hrep_card : (zdgMatchingWitness hp3 hq5 hpq35 1).ncard = 3 + 5 - 1 - 4 := by
    rw [hrep_basis.2.2, thm_general_matching hp3 hq5 hpq35 (by decide) hM hM_card]
  exact ⟨hM, hM_card, hW_card, hnot_gen, hne, hcode, hrep_card, hrep_basis⟩

end SectionThreeCounterexamples

end Papers.arxiv_2609_09896
