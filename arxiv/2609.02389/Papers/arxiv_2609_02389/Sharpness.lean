module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Ivanov, "The Class
   Edge-Reconstruction Number of a Maximal Planar Graph Is One or Two", arXiv:2609.02389 (v1),
   https://arxiv.org/abs/2609.02389. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02389.TwoParent
public import PaperLib.Combinatorics.ElectricalNetwork.Platonic

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Sharpness Examples: Infinite One-Card Family and the Octahedron

This module formalizes both sharpness propositions of Sergey Ivanov, *The Class
Edge-Reconstruction Number of a Maximal Planar Graph Is One or Two* (`arXiv:2609.02389v1`,
under standard Lean axioms):

1. **Infinite one-card family**:
   - The bipyramid $B_m$ (`bipyramidGraph m`) over the rim $m$-cycle with two nonadjacent hubs
     `Sum.inl 0` and `Sum.inl 1`, and the graph $J_m$ (`insertedBipyramidGraph m`) obtained by
     inserting a cubic vertex `none` inside the facial triangle `{inl 0, inr 0, inr 1}`.
   - Explicit spherical `RotationMap`s proving `isMaximalPlanarGraph_bipyramidGraph` and
     `isMaximalPlanarGraph_insertedBipyramidGraph` for all `3 ≤ m`.
   - `cernM_insertedBipyramidGraph`: for every `4 ≤ m`, the card `J_m - s(none, some (inl 0))`
     forces every maximal-planar parent to be isomorphic to `J_m` (either `X + wp` or `X + wq`,
     identified by the hub swap `inl 0 ↔ inl 1`), whence `cernM (insertedBipyramidGraph m) = 1`.
2. **Sharpness of the bound two**:
   - `isMaximalPlanarGraph_octahedronGraph`: proved via an explicit graph isomorphism
     `SimpleGraph.octahedronGraph ≃g bipyramidGraph 4`.
   - `cernM_octahedronGraph`: edge-transitivity and the diagonal flip of `s(0, 1)` (whose flip
     mate has degree sequence `3, 3, 4, 4, 5, 5`) rule out one-card identification, while the
     flip mate contains at most one copy of the common card `O - s(0, 1)`, yielding
     `cernM SimpleGraph.octahedronGraph = 2`.

## Main declarations

* `Papers.arxiv_2609_02389.bipyramidGraph`,
  `Papers.arxiv_2609_02389.insertedBipyramidGraph`
* `Papers.arxiv_2609_02389.isMaximalPlanarGraph_bipyramidGraph`,
  `Papers.arxiv_2609_02389.isMaximalPlanarGraph_insertedBipyramidGraph`
* `Papers.arxiv_2609_02389.cernM_insertedBipyramidGraph`
* `Papers.arxiv_2609_02389.octahedronIsoBipyramid`,
  `Papers.arxiv_2609_02389.isMaximalPlanarGraph_octahedronGraph`,
  `Papers.arxiv_2609_02389.cernM_octahedronGraph`

## Source correspondence

Formalizes Section 5 and their proofs in  of
`maximal_planar_edge_reconstruction_v2.tex` (`arXiv:2609.02389v1`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2609_02389

open Equiv Equiv.Perm SimpleGraph TauCeti

/-! ### 1. Bipyramids $B_m$ and Inserted Bipyramids $J_m$ -/

/-- The bipyramid graph $B_m$ on `Fin 2 ⊕ Fin m`: two nonadjacent hubs `Sum.inl 0` and
`Sum.inl 1`, each adjacent to every rim vertex `Sum.inr i`, together with the rim cycle edges
between `Sum.inr i` and `Sum.inr j` when `i ≠ j` and `(i.val + 1) % m = j.val` or
`(j.val + 1) % m = i.val`. -/
@[expose] def bipyramidGraph (m : ℕ) : SimpleGraph (Fin 2 ⊕ Fin m) where
  Adj u v :=
    match u, v with
    | .inl _, .inl _ => False
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr i, .inr j => i ≠ j ∧ ((i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val)
  symm := ⟨by
    rintro (a | i) (b | j) h
    · exact h
    · trivial
    · trivial
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (a | i) h
    · exact h
    · exact h.1 rfl⟩

/-- Decidable adjacency for `bipyramidGraph`. -/
instance instDecidableRelBipyramidGraphAdj (m : ℕ) : DecidableRel (bipyramidGraph m).Adj := by
  rintro (a | i) (b | j)
  · exact inferInstanceAs (Decidable False)
  · exact inferInstanceAs (Decidable True)
  · exact inferInstanceAs (Decidable True)
  · exact inferInstanceAs
      (Decidable (i ≠ j ∧ ((i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val)))

/-- Definitional expansion of `bipyramidGraph` adjacency. -/
theorem bipyramidGraph_adj_def (m : ℕ) (u v : Fin 2 ⊕ Fin m) :
    (bipyramidGraph m).Adj u v =
      match u, v with
      | .inl _, .inl _ => False
      | .inl _, .inr _ => True
      | .inr _, .inl _ => True
      | .inr i, .inr j => i ≠ j ∧ ((i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) :=
  rfl

@[simp]
theorem bipyramidGraph_adj_inl_inl (m : ℕ) (a b : Fin 2) :
    ¬ (bipyramidGraph m).Adj (.inl a) (.inl b) :=
  id

@[simp]
theorem bipyramidGraph_adj_inl_inr (m : ℕ) (a : Fin 2) (i : Fin m) :
    (bipyramidGraph m).Adj (.inl a) (.inr i) :=
  trivial

@[simp]
theorem bipyramidGraph_adj_inr_inl (m : ℕ) (i : Fin m) (a : Fin 2) :
    (bipyramidGraph m).Adj (.inr i) (.inl a) :=
  trivial

@[simp]
theorem bipyramidGraph_adj_inr_inr (m : ℕ) (i j : Fin m) :
    (bipyramidGraph m).Adj (.inr i) (.inr j) ↔
      i ≠ j ∧ ((i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) :=
  Iff.rfl

/-- The inserted bipyramid graph $J_m$ on `Option (Fin 2 ⊕ Fin m)`, obtained from
`bipyramidGraph m` by inserting a new vertex `none` into the triangle `{inl 0, inr 0, inr 1}` and
joining `none` to `inl 0`, `inr 0`, and `inr 1`. -/
@[expose] def insertedBipyramidGraph (m : ℕ) : SimpleGraph (Option (Fin 2 ⊕ Fin m)) where
  Adj u v :=
    match u, v with
    | none, none => False
    | none, some (.inl p) => p = 0
    | none, some (.inr i) => i.val = 0 ∨ i.val = 1
    | some (.inl p), none => p = 0
    | some (.inr i), none => i.val = 0 ∨ i.val = 1
    | some x, some y => (bipyramidGraph m).Adj x y
  symm := ⟨by
    rintro (_ | (a | i)) (_ | (b | j)) h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · trivial
    · exact h
    · trivial
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (_ | (a | i)) h
    · exact h
    · exact h
    · exact h.1 rfl⟩

/-- Decidable adjacency for `insertedBipyramidGraph`. -/
instance instDecidableRelInsertedBipyramidGraphAdj (m : ℕ) :
    DecidableRel (insertedBipyramidGraph m).Adj := by
  rintro (_ | (a | i)) (_ | (b | j))
  · exact inferInstanceAs (Decidable False)
  · exact inferInstanceAs (Decidable (b = 0))
  · exact inferInstanceAs (Decidable (j.val = 0 ∨ j.val = 1))
  · exact inferInstanceAs (Decidable (a = 0))
  · exact inferInstanceAs (Decidable ((bipyramidGraph m).Adj (.inl a) (.inl b)))
  · exact inferInstanceAs (Decidable ((bipyramidGraph m).Adj (.inl a) (.inr j)))
  · exact inferInstanceAs (Decidable (i.val = 0 ∨ i.val = 1))
  · exact inferInstanceAs (Decidable ((bipyramidGraph m).Adj (.inr i) (.inl b)))
  · exact inferInstanceAs (Decidable ((bipyramidGraph m).Adj (.inr i) (.inr j)))

/-- Definitional expansion of `insertedBipyramidGraph` adjacency. -/
theorem insertedBipyramidGraph_adj_def (m : ℕ) (u v : Option (Fin 2 ⊕ Fin m)) :
    (insertedBipyramidGraph m).Adj u v =
      match u, v with
      | none, none => False
      | none, some (.inl p) => p = 0
      | none, some (.inr i) => i.val = 0 ∨ i.val = 1
      | some (.inl p), none => p = 0
      | some (.inr i), none => i.val = 0 ∨ i.val = 1
      | some x, some y => (bipyramidGraph m).Adj x y :=
  rfl

/-- The inserted cubic vertex `none` is not adjacent to itself in `insertedBipyramidGraph m`. -/
theorem insertedBipyramidGraph_adj_none_none (m : ℕ) :
    ¬ (insertedBipyramidGraph m).Adj none none :=
  id

@[simp]
theorem insertedBipyramidGraph_adj_none_inl (m : ℕ) (p : Fin 2) :
    (insertedBipyramidGraph m).Adj none (some (.inl p)) ↔ p = 0 :=
  Iff.rfl

@[simp]
theorem insertedBipyramidGraph_adj_inl_none (m : ℕ) (p : Fin 2) :
    (insertedBipyramidGraph m).Adj (some (.inl p)) none ↔ p = 0 :=
  Iff.rfl

@[simp]
theorem insertedBipyramidGraph_adj_none_inr (m : ℕ) (i : Fin m) :
    (insertedBipyramidGraph m).Adj none (some (.inr i)) ↔ i.val = 0 ∨ i.val = 1 :=
  Iff.rfl

@[simp]
theorem insertedBipyramidGraph_adj_inr_none (m : ℕ) (i : Fin m) :
    (insertedBipyramidGraph m).Adj (some (.inr i)) none ↔ i.val = 0 ∨ i.val = 1 :=
  Iff.rfl

@[simp]
theorem insertedBipyramidGraph_adj_some_some (m : ℕ) (x y : Fin 2 ⊕ Fin m) :
    (insertedBipyramidGraph m).Adj (some x) (some y) ↔ (bipyramidGraph m).Adj x y := by
  rcases x with a | i <;> rcases y with b | j <;> rfl

/-! ### 2. Spherical Rotation Map and Maximal Planarity of $B_m$ -/

private def rimNext {m : ℕ} (hm0 : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ hm0⟩

private def rimPrev {m : ℕ} (hm0 : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm0⟩

private lemma rimPrev_rimNext {m : ℕ} (hm0 : 0 < m) (i : Fin m) :
    rimPrev hm0 (rimNext hm0 i) = i := by
  apply Fin.ext; have hilt := i.isLt; dsimp only [rimNext, rimPrev]
  by_cases h : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt h, show i.val + 1 + m - 1 = i.val + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hilt]
  · have hi : i.val + 1 = m := by omega
    rw [hi, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega

private lemma rimNext_rimPrev {m : ℕ} (hm0 : 0 < m) (i : Fin m) :
    rimNext hm0 (rimPrev hm0 i) = i := by
  apply Fin.ext; have hilt := i.isLt; dsimp only [rimNext, rimPrev]
  by_cases h : i.val = 0
  · have hm1 : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h, zero_add, hm1, show m - 1 + 1 = m by omega, Nat.mod_self]
  · have hi1 : (i.val - 1) % m = i.val - 1 := Nat.mod_eq_of_lt (by omega)
    rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right, hi1,
      show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hilt]

private lemma rimNext_ne {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    rimNext (by omega : 0 < m) i ≠ i := by
  intro h; have hilt := i.isLt; have hv := congrArg Fin.val h; dsimp only [rimNext] at hv
  by_cases h1 : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt h1] at hv; omega
  · have hi : i.val + 1 = m := by omega
    rw [hi, Nat.mod_self] at hv; omega

private lemma rimPrev_ne {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    rimPrev (by omega : 0 < m) i ≠ i := by
  intro h
  have h' := congrArg (rimNext (by omega : 0 < m)) h
  rw [rimNext_rimPrev] at h'
  exact rimNext_ne hm i h'.symm

private lemma rimNext_ne_rimPrev {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    rimNext (by omega : 0 < m) i ≠ rimPrev (by omega : 0 < m) i := by
  intro h; have hilt := i.isLt; have hv := congrArg Fin.val h
  dsimp only [rimNext, rimPrev] at hv
  by_cases h0 : i.val = 0
  · rw [h0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · have hi1 : (i.val - 1) % m = i.val - 1 := Nat.mod_eq_of_lt (by omega)
    rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right, hi1] at hv
    by_cases h1 : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · have hi : i.val + 1 = m := by omega
      rw [hi, Nat.mod_self] at hv; omega

private lemma rimNext_iter_zero {m : ℕ} (hm0 : 0 < m) (k : ℕ) (hk : k < m) :
    ((rimNext hm0)^[k] ⟨0, hm0⟩).val = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']; dsimp only [rimNext]
    rw [ih (by omega), Nat.mod_eq_of_lt hk]

private lemma bipyramidGraph_adj_inr_next {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (bipyramidGraph m).Adj (.inr i) (.inr (rimNext (by omega : 0 < m) i)) :=
  ⟨(rimNext_ne hm i).symm, Or.inl rfl⟩

private lemma bipyramidGraph_adj_inr_prev {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (bipyramidGraph m).Adj (.inr i) (.inr (rimPrev (by omega : 0 < m) i)) :=
  ⟨(rimPrev_ne hm i).symm, Or.inr (congrArg Fin.val (rimNext_rimPrev (by omega : 0 < m) i))⟩

private lemma bipyramidGraph_adj_inr_iff {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    (bipyramidGraph m).Adj (.inr i) (.inr j) ↔
      j = rimNext (by omega : 0 < m) i ∨ j = rimPrev (by omega : 0 < m) i := by
  constructor
  · rintro ⟨_, h1 | h2⟩
    · exact Or.inl (Fin.ext h1.symm)
    · have hnj : rimNext (by omega : 0 < m) j = i := Fin.ext h2
      exact Or.inr (by rw [← hnj, rimPrev_rimNext])
  · rintro (rfl | rfl)
    · exact bipyramidGraph_adj_inr_next hm i
    · exact bipyramidGraph_adj_inr_prev hm i

private lemma connected_bipyramidGraph {m : ℕ} (hm : 3 ≤ m) :
    (bipyramidGraph m).Connected := by
  let r0 : Fin m := ⟨0, by omega⟩
  have _ : Nonempty (Fin 2 ⊕ Fin m) := ⟨.inl 0⟩
  have hreach : ∀ v : Fin 2 ⊕ Fin m, (bipyramidGraph m).Reachable (.inl 0) v := by
    rintro (a | i)
    · fin_cases a
      · exact Reachable.refl _
      · exact (Adj.reachable (bipyramidGraph_adj_inl_inr m 0 r0)).trans
          (Adj.reachable (bipyramidGraph_adj_inr_inl m r0 1))
    · exact Adj.reachable (bipyramidGraph_adj_inl_inr m 0 i)
  exact Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v)

private def bipDartTo {m : ℕ} (hm : 3 ≤ m) : Fin 6 × Fin m → (bipyramidGraph m).Dart
  | (0, i) => ⟨(.inl 0, .inr i), trivial⟩
  | (1, i) => ⟨(.inl 1, .inr i), trivial⟩
  | (2, i) => ⟨(.inr i, .inl 0), trivial⟩
  | (3, i) => ⟨(.inr i, .inl 1), trivial⟩
  | (4, i) =>
      ⟨(.inr i, .inr (rimNext (by omega : 0 < m) i)), bipyramidGraph_adj_inr_next hm i⟩
  | (5, i) =>
      ⟨(.inr i, .inr (rimPrev (by omega : 0 < m) i)), bipyramidGraph_adj_inr_prev hm i⟩

private def bipDartFrom {m : ℕ} (hm : 3 ≤ m) (d : (bipyramidGraph m).Dart) : Fin 6 × Fin m :=
  match d with
  | ⟨(.inl a, .inr i), _⟩ => if a = 0 then (0, i) else (1, i)
  | ⟨(.inr i, .inl b), _⟩ => if b = 0 then (2, i) else (3, i)
  | ⟨(.inr i, .inr j), _⟩ =>
      if j = rimNext (by omega : 0 < m) i then (4, i) else (5, i)
  | ⟨(.inl _, .inl _), h⟩ => h.elim

private def bipDartEquiv {m : ℕ} (hm : 3 ≤ m) : Fin 6 × Fin m ≃ (bipyramidGraph m).Dart where
  toFun := bipDartTo hm
  invFun := bipDartFrom hm
  left_inv := by
    rintro ⟨k, i⟩
    fin_cases k <;> simp [bipDartTo, bipDartFrom, (rimNext_ne_rimPrev hm i).symm]
  right_inv := by
    rintro ⟨⟨a | i, b | j⟩, h⟩
    · exact h.elim
    · fin_cases a <;> rfl
    · fin_cases b <;> rfl
    · rcases (bipyramidGraph_adj_inr_iff hm i j).mp h with rfl | rfl
      · simp [bipDartFrom, bipDartTo]
      · simp [bipDartFrom, bipDartTo, (rimNext_ne_rimPrev hm i).symm]

private def bipRotCore {m : ℕ} (hm0 : 0 < m) : Fin 6 × Fin m → Fin 6 × Fin m
  | (0, i) => (0, rimNext hm0 i)
  | (1, i) => (1, rimPrev hm0 i)
  | (2, i) => (5, i)
  | (3, i) => (4, i)
  | (4, i) => (2, i)
  | (5, i) => (3, i)

private def bipRotCoreInv {m : ℕ} (hm0 : 0 < m) : Fin 6 × Fin m → Fin 6 × Fin m
  | (0, i) => (0, rimPrev hm0 i)
  | (1, i) => (1, rimNext hm0 i)
  | (2, i) => (4, i)
  | (3, i) => (5, i)
  | (4, i) => (3, i)
  | (5, i) => (2, i)

private def bipRotPerm {m : ℕ} (hm0 : 0 < m) : Equiv.Perm (Fin 6 × Fin m) where
  toFun := bipRotCore hm0
  invFun := bipRotCoreInv hm0
  left_inv := by
    rintro ⟨k, i⟩
    fin_cases k <;> simp [bipRotCore, bipRotCoreInv, rimPrev_rimNext, rimNext_rimPrev]
  right_inv := by
    rintro ⟨k, i⟩
    fin_cases k <;> simp [bipRotCore, bipRotCoreInv, rimPrev_rimNext, rimNext_rimPrev]

private def bipSymmCore {m : ℕ} (hm0 : 0 < m) : Fin 6 × Fin m → Fin 6 × Fin m
  | (0, i) => (2, i)
  | (1, i) => (3, i)
  | (2, i) => (0, i)
  | (3, i) => (1, i)
  | (4, i) => (5, rimNext hm0 i)
  | (5, i) => (4, rimPrev hm0 i)

private def bipSymmPerm {m : ℕ} (hm0 : 0 < m) : Equiv.Perm (Fin 6 × Fin m) where
  toFun := bipSymmCore hm0
  invFun := bipSymmCore hm0
  left_inv := by
    rintro ⟨k, i⟩
    fin_cases k <;> simp [bipSymmCore, rimPrev_rimNext, rimNext_rimPrev]
  right_inv := by
    rintro ⟨k, i⟩
    fin_cases k <;> simp [bipSymmCore, rimPrev_rimNext, rimNext_rimPrev]

private lemma bipDartEquiv_symm_eq {m : ℕ} (hm : 3 ≤ m) :
    (bipDartEquiv hm).permCongr (bipSymmPerm (by omega : 0 < m)) =
      paDartSymm (bipyramidGraph m) := by
  apply Equiv.Perm.ext; intro d
  obtain ⟨⟨k, i⟩, rfl⟩ := (bipDartEquiv hm).surjective d
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  fin_cases k <;> apply Dart.ext <;> apply Prod.ext <;>
    simp [bipDartEquiv, bipDartTo, bipSymmPerm, bipSymmCore, rimPrev_rimNext, rimNext_rimPrev]

private def bipyramidMap {m : ℕ} (hm : 3 ≤ m) : RotationMap (bipyramidGraph m) where
  rot := (bipDartEquiv hm).permCongr (bipRotPerm (by omega : 0 < m))
  fst_rot d := by
    obtain ⟨⟨k, i⟩, rfl⟩ := (bipDartEquiv hm).surjective d
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    fin_cases k <;> rfl
  sameCycle_rot {d₁ d₂} hfst := by
    have hm0 : 0 < m := by omega
    obtain ⟨⟨k₁, i₁⟩, rfl⟩ := (bipDartEquiv hm).surjective d₁
    obtain ⟨⟨k₂, i₂⟩, rfl⟩ := (bipDartEquiv hm).surjective d₂
    rw [Equiv.Perm.sameCycle_permCongr_iff, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    let ρ := bipRotPerm hm0
    change ρ.SameCycle (k₁, i₁) (k₂, i₂)
    have hstep0 :
        ∀ t : ℕ, (ρ ^ (t : ℤ)) (0, ⟨0, hm0⟩) = (0, (rimNext hm0)^[t] ⟨0, hm0⟩) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Nat.cast_succ, add_comm (t : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih,
          Function.iterate_succ_apply']
        rfl
    have hstep1 :
        ∀ t : ℕ, (ρ⁻¹ ^ (t : ℤ)) (1, ⟨0, hm0⟩) = (1, (rimNext hm0)^[t] ⟨0, hm0⟩) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Nat.cast_succ, add_comm (t : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih,
          Function.iterate_succ_apply']
        rfl
    have hsc0 : ∀ j : Fin m, ρ.SameCycle (0, ⟨0, hm0⟩) (0, j) := fun j ↦
      ⟨(j.val : ℤ), by
        rw [hstep0 j.val]
        exact Prod.ext rfl (Fin.ext (rimNext_iter_zero hm0 j.val j.isLt))⟩
    have hsc1 : ∀ j : Fin m, ρ.SameCycle (1, ⟨0, hm0⟩) (1, j) := fun j ↦
      Equiv.Perm.sameCycle_inv.mp ⟨(j.val : ℤ), by
        rw [hstep1 j.val]
        exact Prod.ext rfl (Fin.ext (rimNext_iter_zero hm0 j.val j.isLt))⟩
    have hscRim : ∀ (k : Fin 6) (j : Fin m), (2 ≤ k.val) → ρ.SameCycle (2, j) (k, j) := by
      intro k j hk
      fin_cases k
      · dsimp at hk; omega
      · dsimp at hk; omega
      · exact SameCycle.refl _ _
      · exact ⟨2, by rw [zpow_two, Equiv.Perm.mul_apply]; rfl⟩
      · exact ⟨-1, by rw [zpow_neg_one]; rfl⟩
      · exact ⟨1, by rw [zpow_one]; rfl⟩
    fin_cases k₁ <;> fin_cases k₂ <;> dsimp [bipDartEquiv, bipDartTo] at hfst
    all_goals first
      | exact (Sum.inl_ne_inr hfst).elim
      | exact (Sum.inr_ne_inl hfst).elim
      | exact absurd (Sum.inl.inj hfst) (by decide)
      | exact (hsc0 i₁).symm.trans (hsc0 i₂)
      | exact (hsc1 i₁).symm.trans (hsc1 i₂)
      | (have hi : i₁ = i₂ := Sum.inr.inj hfst; subst hi;
          exact (hscRim _ i₁ (by decide)).symm.trans (hscRim _ i₁ (by decide)))

private def bipFaceLabel {m : ℕ} (hm0 : 0 < m) : Fin 6 × Fin m → Bool × Fin m
  | (0, i) => (false, rimPrev hm0 i)
  | (1, i) => (true, i)
  | (2, i) => (false, i)
  | (3, i) => (true, rimPrev hm0 i)
  | (4, i) => (true, i)
  | (5, i) => (false, rimPrev hm0 i)

private def bipFaceRep {m : ℕ} : Bool × Fin m → Fin 6 × Fin m
  | (false, i) => (2, i)
  | (true, i) => (1, i)

private lemma orbitCount_bipyramidMap_facePerm {m : ℕ} (hm : 3 ≤ m) :
    orbitCount (bipyramidMap hm).facePerm = 2 * m := by
  have hm0 : 0 < m := by omega
  let fp : Equiv.Perm (Fin 6 × Fin m) := bipRotPerm hm0 * bipSymmPerm hm0
  have hfp_eq : (bipyramidMap hm).facePerm = (bipDartEquiv hm).permCongr fp := by
    change (bipDartEquiv hm).permCongr (bipRotPerm hm0) * paDartSymm (bipyramidGraph m) = _
    rw [← bipDartEquiv_symm_eq hm, ← Equiv.permCongr_mul]
  rw [hfp_eq, (bipDartEquiv hm).orbitCount_permCongr]
  have hstep : ∀ p : Fin 6 × Fin m, bipFaceLabel hm0 (fp p) = bipFaceLabel hm0 p := by
    rintro ⟨k, i⟩
    fin_cases k <;>
      simp [fp, bipRotPerm, bipRotCore, bipSymmPerm, bipSymmCore, bipFaceLabel,
        rimPrev_rimNext]
  have hpow :
      ∀ (n : ℕ) (p : Fin 6 × Fin m), bipFaceLabel hm0 ((fp ^ n) p) = bipFaceLabel hm0 p := by
    intro n p
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
  have hrep : ∀ p : Fin 6 × Fin m, fp.SameCycle (bipFaceRep (bipFaceLabel hm0 p)) p := by
    rintro ⟨k, i⟩
    fin_cases k
    · exact ⟨1, by rw [zpow_one]; simp [fp, bipFaceLabel, bipFaceRep, bipRotPerm, bipRotCore,
        bipSymmPerm, bipSymmCore, rimNext_rimPrev]⟩
    · exact SameCycle.refl _ _
    · exact SameCycle.refl _ _
    · exact ⟨2, by rw [zpow_two, Equiv.Perm.mul_apply]; simp [fp, bipFaceLabel, bipFaceRep,
        bipRotPerm, bipRotCore, bipSymmPerm, bipSymmCore, rimNext_rimPrev]⟩
    · exact ⟨1, by rw [zpow_one]; rfl⟩
    · exact ⟨2, by rw [zpow_two, Equiv.Perm.mul_apply]; simp [fp, bipFaceLabel, bipFaceRep,
        bipRotPerm, bipRotCore, bipSymmPerm, bipSymmCore, rimNext_rimPrev]⟩
  let f : Quotient (SameCycle.setoid fp) → Bool × Fin m :=
    Quotient.lift (bipFaceLabel hm0) fun p₁ p₂ h ↦ by
      obtain ⟨n, hn⟩ := h.exists_nat_pow_eq; rw [← hn, hpow]
  have hbij : Function.Bijective f :=
    ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂
        (fun p₁ p₂ (h : bipFaceLabel hm0 p₁ = bipFaceLabel hm0 p₂) ↦
          Quotient.sound ((hrep p₁).symm.trans (h ▸ hrep p₂))) h,
     fun ⟨b, i⟩ ↦ ⟨Quotient.mk _ (bipFaceRep (b, i)), by cases b <;> rfl⟩⟩
  rw [orbitCount_def, Nat.card_congr (Equiv.ofBijective f hbij),
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

private lemma card_dart_bipyramidGraph {m : ℕ} (hm : 3 ≤ m) :
    Nat.card (bipyramidGraph m).Dart = 6 * m := by
  rw [← Nat.card_congr (bipDartEquiv hm), Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

private lemma edgeSet_ncard_bipyramidGraph {m : ℕ} (hm : 3 ≤ m) :
    (bipyramidGraph m).edgeSet.ncard = 3 * m := by
  have h1 := RotationMap.two_mul_card_edgeSet_eq_card_dart (bipyramidGraph m)
  rw [Nat.card_coe_set_eq, card_dart_bipyramidGraph hm] at h1
  omega

private lemma isSpherical_bipyramidMap {m : ℕ} (hm : 3 ≤ m) :
    (bipyramidMap hm).IsSpherical := by
  have hm0 : 0 < m := by omega
  have _ : Nonempty (bipyramidGraph m).Dart := ⟨⟨(.inl 0, .inr ⟨0, hm0⟩), trivial⟩⟩
  rw [(bipyramidMap hm).isSpherical_iff_of_connected (connected_bipyramidGraph hm)]
  have hnoiso : ∀ v : Fin 2 ⊕ Fin m, ∃ w, (bipyramidGraph m).Adj v w := by
    rintro (a | i)
    · exact ⟨.inr ⟨0, hm0⟩, trivial⟩
    · exact ⟨.inl 0, trivial⟩
  have hV : orbitCount (bipyramidMap hm).rot = 2 + m := by
    rw [(bipyramidMap hm).orbitCount_rot_eq_card hnoiso, Nat.card_eq_fintype_card,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have hE : orbitCount (paDartSymm (bipyramidGraph m)) = 3 * m := by
    rw [RotationMap.orbitCount_dartSymmPerm_eq_card_edgeSet, Nat.card_coe_set_eq,
      edgeSet_ncard_bipyramidGraph hm]
  have hF : orbitCount (bipyramidMap hm).facePerm = 2 * m := orbitCount_bipyramidMap_facePerm hm
  have hD : Nat.card (bipyramidGraph m).Dart = 6 * m := card_dart_bipyramidGraph hm
  omega

/-- Every bipyramid $B_m$ ($m \ge 3$) is a maximal planar graph. -/
theorem isMaximalPlanarGraph_bipyramidGraph {m : ℕ} (hm : 3 ≤ m) :
    (bipyramidGraph m).IsMaximalPlanarGraph := by
  refine isMaximalPlanarGraph_of_isSpherical_rotationMap ?_ (isSpherical_bipyramidMap hm) ?_
  · rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  · rw [edgeSet_ncard_bipyramidGraph hm, Nat.card_eq_fintype_card, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]
    omega

/-! ### 3. Stellar Triangle Subdivision and Maximal Planarity of $J_m$ -/

private def stellarGraph {V : Type*} (G : SimpleGraph V) (a b c : V) :
    SimpleGraph (Option V) where
  Adj u v :=
    match u, v with
    | none, none => False
    | none, some x => x = a ∨ x = b ∨ x = c
    | some x, none => x = a ∨ x = b ∨ x = c
    | some x, some y => G.Adj x y
  symm := ⟨by
    rintro (_ | x) (_ | y) h
    · exact h
    · exact h
    · exact h
    · exact SimpleGraph.Adj.symm h⟩
  loopless := ⟨by
    rintro (_ | x) h
    · exact h
    · exact G.loopless.irrefl x h⟩

private def stellarSymmFin : Equiv.Perm (Fin 6) where
  toFun
    | 0 => 3 | 1 => 4 | 2 => 5
    | 3 => 0 | 4 => 1 | 5 => 2
  invFun
    | 0 => 3 | 1 => 4 | 2 => 5
    | 3 => 0 | 4 => 1 | 5 => 2
  left_inv := by decide
  right_inv := by decide

private lemma isMaximalPlanarGraph_stellarGraph {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical) (d₁ : G.Dart) :
    (stellarGraph G d₁.fst d₁.snd (M.facePerm d₁).snd).IsMaximalPlanarGraph := by
  classical
  let d₂ := M.facePerm d₁; let d₃ := M.facePerm d₂
  let a := d₁.fst; let b := d₁.snd; let c := d₂.snd
  let G' := stellarGraph G a b c
  have hcube : M.facePerm d₃ = d₁ := facePerm_cube hG hM d₁
  have hd₂_fst : d₂.fst = b := M.fst_facePerm d₁
  have hd₃_fst : d₃.fst = c := M.fst_facePerm d₂
  have hd₃_snd : d₃.snd = a := by rw [← M.fst_facePerm d₃, hcube]
  have hab : a ≠ b := d₁.adj.ne
  have hbc : b ≠ c := hd₂_fst ▸ d₂.adj.ne
  have hca : c ≠ a := hd₃_fst ▸ hd₃_snd ▸ d₃.adj.ne
  have hd12 : d₁ ≠ d₂ := fun h ↦ hab (by rw [← hd₂_fst, ← h])
  have hd23 : d₂ ≠ d₃ := fun h ↦ hbc (by rw [← hd₂_fst, ← hd₃_fst, h])
  have hd31 : d₃ ≠ d₁ := fun h ↦ hca (by rw [← hd₃_fst, h])
  have hd12s : d₁.symm ≠ d₂.symm := fun h ↦ hd12 (Dart.symm_involutive.injective h)
  have hd23s : d₂.symm ≠ d₃.symm := fun h ↦ hd23 (Dart.symm_involutive.injective h)
  have hd31s : d₃.symm ≠ d₁.symm := fun h ↦ hd31 (Dart.symm_involutive.injective h)
  have hrot1 : M.rot d₁.symm = d₂ := (M.facePerm_apply d₁).symm
  have hrot2 : M.rot d₂.symm = d₃ := (M.facePerm_apply d₂).symm
  have hrot3 : M.rot d₃.symm = d₁ := (M.facePerm_apply d₃).symm.trans hcube
  let e : G.Dart ⊕ Fin 6 ≃ G'.Dart :=
    { toFun := fun
        | .inl d => ⟨(some d.fst, some d.snd), d.adj⟩
        | .inr 0 => ⟨(some a, none), Or.inl rfl⟩
        | .inr 1 => ⟨(some b, none), Or.inr (Or.inl rfl)⟩
        | .inr 2 => ⟨(some c, none), Or.inr (Or.inr rfl)⟩
        | .inr 3 => ⟨(none, some a), Or.inl rfl⟩
        | .inr 4 => ⟨(none, some b), Or.inr (Or.inl rfl)⟩
        | .inr 5 => ⟨(none, some c), Or.inr (Or.inr rfl)⟩
      invFun := fun
        | ⟨(some u, some v), h⟩ => .inl ⟨(u, v), h⟩
        | ⟨(some u, none), _⟩ => .inr (if u = a then 0 else if u = b then 1 else 2)
        | ⟨(none, some v), _⟩ => .inr (if v = a then 3 else if v = b then 4 else 5)
        | ⟨(none, none), h⟩ => h.elim
      left_inv := fun
        | .inl _ => rfl
        | .inr k => by fin_cases k <;> simp [hab.symm, hca, hbc.symm]
      right_inv := fun
        | ⟨(none, none), h⟩ => h.elim
        | ⟨(none, some _), h⟩ => by rcases h with rfl | rfl | rfl <;> simp [hab.symm, hca, hbc.symm]
        | ⟨(some _, none), h⟩ => by rcases h with rfl | rfl | rfl <;> simp [hab.symm, hca, hbc.symm]
        | ⟨(some _, some _), _⟩ => rfl }
  let sRotFun : G.Dart ⊕ Fin 6 → G.Dart ⊕ Fin 6
    | .inl d =>
        if d = d₁.symm then .inr 1
        else if d = d₂.symm then .inr 2
        else if d = d₃.symm then .inr 0
        else .inl (M.rot d)
    | .inr 0 => .inl d₁
    | .inr 1 => .inl d₂
    | .inr 2 => .inl d₃
    | .inr 3 => .inr 5
    | .inr 4 => .inr 3
    | .inr 5 => .inr 4
  let sRotInv : G.Dart ⊕ Fin 6 → G.Dart ⊕ Fin 6
    | .inl d =>
        if d = d₁ then .inr 0
        else if d = d₂ then .inr 1
        else if d = d₃ then .inr 2
        else .inl (M.rot.symm d)
    | .inr 0 => .inl d₃.symm
    | .inr 1 => .inl d₁.symm
    | .inr 2 => .inl d₂.symm
    | .inr 3 => .inr 4
    | .inr 4 => .inr 5
    | .inr 5 => .inr 3
  let sRot : Equiv.Perm (G.Dart ⊕ Fin 6) :=
    { toFun := sRotFun
      invFun := sRotInv
      left_inv := fun z ↦ by
        rcases z with d | k
        · by_cases h1 : d = d₁.symm
          · subst h1; simp [sRotFun, sRotInv]
          · by_cases h2 : d = d₂.symm
            · subst h2; simp [sRotFun, sRotInv, hd12s.symm]
            · by_cases h3 : d = d₃.symm
              · subst h3; simp [sRotFun, sRotInv, hd31s, hd23s.symm]
              · have hr1 : M.rot d ≠ d₁ := fun heq ↦ h3 (M.rot.injective (heq.trans hrot3.symm))
                have hr2 : M.rot d ≠ d₂ := fun heq ↦ h1 (M.rot.injective (heq.trans hrot1.symm))
                have hr3 : M.rot d ≠ d₃ := fun heq ↦ h2 (M.rot.injective (heq.trans hrot2.symm))
                simp [sRotFun, sRotInv, h1, h2, h3, hr1, hr2, hr3]
        · fin_cases k <;> simp [sRotFun, sRotInv, hd12.symm, hd31, hd23.symm]
      right_inv := fun z ↦ by
        rcases z with d | k
        · by_cases h1 : d = d₁
          · subst h1; simp [sRotFun, sRotInv]
          · by_cases h2 : d = d₂
            · subst h2; simp [sRotFun, sRotInv, hd12.symm]
            · by_cases h3 : d = d₃
              · subst h3; simp [sRotFun, sRotInv, hd31, hd23.symm]
              · have hs1 : M.rot.symm d ≠ d₁.symm := fun heq ↦
                  h2 (by rw [← hrot1, ← heq, M.rot.apply_symm_apply])
                have hs2 : M.rot.symm d ≠ d₂.symm := fun heq ↦
                  h3 (by rw [← hrot2, ← heq, M.rot.apply_symm_apply])
                have hs3 : M.rot.symm d ≠ d₃.symm := fun heq ↦
                  h1 (by rw [← hrot3, ← heq, M.rot.apply_symm_apply])
                simp [sRotFun, sRotInv, h1, h2, h3, hs1, hs2, hs3]
        · fin_cases k <;> simp [sRotFun, sRotInv, hd12s.symm, hd31s, hd23s.symm] }
  let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let _ : Finite G'.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hsRot_lift : ∀ d x : G.Dart, M.rot.SameCycle d x → sRot.SameCycle (.inl d) (.inl x) := by
    intro d x hsc
    obtain ⟨n, rfl⟩ := hsc.exists_nat_pow_eq
    clear hsc
    induction n with
    | zero => exact SameCycle.refl _ _
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]; refine ih.trans ?_
      generalize (M.rot ^ n) d = y
      by_cases h1 : y = d₁.symm
      · subst h1
        exact ⟨2, by rw [zpow_two, Equiv.Perm.mul_apply]; simp [sRot, sRotFun, hrot1]⟩
      · by_cases h2 : y = d₂.symm
        · subst h2
          exact ⟨2, by
            rw [zpow_two, Equiv.Perm.mul_apply]; simp [sRot, sRotFun, hd12s.symm, hrot2]⟩
        · by_cases h3 : y = d₃.symm
          · subst h3
            exact ⟨2, by
              rw [zpow_two, Equiv.Perm.mul_apply]
              simp [sRot, sRotFun, hd31s, hd23s.symm, hrot3]⟩
          · exact ⟨1, by rw [zpow_one]; simp [sRot, sRotFun, h1, h2, h3]⟩
  let M' : RotationMap G' :=
    { rot := e.permCongr sRot
      fst_rot := fun x ↦ by
        obtain ⟨z, rfl⟩ := e.surjective x
        rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
        rcases z with d | k
        · by_cases h1 : d = d₁.symm
          · subst h1; simp [sRot, sRotFun, e, b]
          · by_cases h2 : d = d₂.symm
            · subst h2; simp [sRot, sRotFun, hd12s.symm, e, c]
            · by_cases h3 : d = d₃.symm
              · subst h3; simp [sRot, sRotFun, hd31s, hd23s.symm, e, hd₃_snd]
              · simp [sRot, sRotFun, h1, h2, h3, e, M.fst_rot d]
        · fin_cases k
          · rfl
          · exact congrArg some hd₂_fst
          · exact congrArg some hd₃_fst
          · rfl
          · rfl
          · rfl
      sameCycle_rot := fun {x₁ x₂} hfst ↦ by
        obtain ⟨z₁, rfl⟩ := e.surjective x₁
        obtain ⟨z₂, rfl⟩ := e.surjective x₂
        rw [Equiv.Perm.sameCycle_permCongr_iff, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        have hnone : ∀ z : G.Dart ⊕ Fin 6, (e z).fst = none → sRot.SameCycle (.inr 3) z := by
          rintro (d | k) hz
          · exact (Option.some_ne_none _ hz).elim
          · fin_cases k
            · exact (Option.some_ne_none _ hz).elim
            · exact (Option.some_ne_none _ hz).elim
            · exact (Option.some_ne_none _ hz).elim
            · exact SameCycle.refl _ _
            · exact ⟨2, by rw [zpow_two, Equiv.Perm.mul_apply]; rfl⟩
            · exact ⟨1, by rw [zpow_one]; rfl⟩
        have hsome : ∀ (z : G.Dart ⊕ Fin 6) (u : V), (e z).fst = some u →
            ∃ d : G.Dart, d.fst = u ∧ sRot.SameCycle z (.inl d) := by
          rintro (d | k) u hz
          · exact ⟨d, Option.some.inj hz, SameCycle.refl _ _⟩
          · fin_cases k
            · exact ⟨d₁, Option.some.inj hz, ⟨1, by rw [zpow_one]; rfl⟩⟩
            · exact ⟨d₂, hd₂_fst.trans (Option.some.inj hz), ⟨1, by rw [zpow_one]; rfl⟩⟩
            · exact ⟨d₃, hd₃_fst.trans (Option.some.inj hz), ⟨1, by rw [zpow_one]; rfl⟩⟩
            · exact (Option.some_ne_none _ hz.symm).elim
            · exact (Option.some_ne_none _ hz.symm).elim
            · exact (Option.some_ne_none _ hz.symm).elim
        cases h : (e z₁).fst with
        | none => exact (hnone z₁ h).symm.trans (hnone z₂ (hfst.symm.trans h))
        | some u =>
          obtain ⟨d₁', hd1', hsc1⟩ := hsome z₁ u h
          obtain ⟨d₂', hd2', hsc2⟩ := hsome z₂ u (hfst.symm.trans h)
          exact (hsc1.trans (hsRot_lift d₁' d₂' (M.sameCycle_rot (hd1'.trans hd2'.symm)))).trans
            hsc2.symm }
  let sSymm : Equiv.Perm (G.Dart ⊕ Fin 6) := Equiv.sumCongr (paDartSymm G) stellarSymmFin
  have he_symm : e.permCongr sSymm = paDartSymm G' := by
    apply Equiv.Perm.ext; intro x
    obtain ⟨z, rfl⟩ := e.surjective x
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rcases z with d | k
    · rfl
    · fin_cases k <;> rfl
  let sFace : Equiv.Perm (G.Dart ⊕ Fin 6) := sRot * sSymm
  have hface_eq : M'.facePerm = e.permCongr sFace := by
    change e.permCongr sRot * paDartSymm G' = e.permCongr (sRot * sSymm)
    rw [← he_symm, ← Equiv.permCongr_mul]
  have hsf_d1 : sFace (.inl d₁) = .inr 1 := by simp [sFace, sRot, sRotFun, sSymm]
  have hsf_d2 : sFace (.inl d₂) = .inr 2 := by simp [sFace, sRot, sRotFun, sSymm, hd12s.symm]
  have hsf_d3 : sFace (.inl d₃) = .inr 0 := by
    simp [sFace, sRot, sRotFun, sSymm, hd31s, hd23s.symm]
  have hsf_other : ∀ d : G.Dart, d ≠ d₁ → d ≠ d₂ → d ≠ d₃ →
      sFace (.inl d) = .inl (M.facePerm d) := fun d h1 h2 h3 ↦ by
    have hs1 : d.symm ≠ d₁.symm := fun heq ↦ h1 (Dart.symm_involutive.injective heq)
    have hs2 : d.symm ≠ d₂.symm := fun heq ↦ h2 (Dart.symm_involutive.injective heq)
    have hs3 : d.symm ≠ d₃.symm := fun heq ↦ h3 (Dart.symm_involutive.injective heq)
    change sRotFun (.inl d.symm) = .inl (M.facePerm d)
    simp [sRotFun, hs1, hs2, hs3, M.facePerm_apply]
  have hF : orbitCount M'.facePerm = orbitCount M.facePerm + 2 := by
    rw [hface_eq, e.orbitCount_permCongr, orbitCount_def, orbitCount_def]
    let mkM : G.Dart → Quotient (SameCycle.setoid M.facePerm) := Quotient.mk _
    let mkS : G.Dart ⊕ Fin 6 → Quotient (SameCycle.setoid sFace) := Quotient.mk _
    let fLabel : G.Dart ⊕ Fin 6 → Quotient (SameCycle.setoid M.facePerm) ⊕ Fin 2
      | .inl d => if d = d₂ then .inr 0 else if d = d₃ then .inr 1 else .inl (mkM d)
      | .inr 0 => .inr 1
      | .inr 1 => .inl (mkM d₁)
      | .inr 2 => .inr 0
      | .inr 3 => .inl (mkM d₁)
      | .inr 4 => .inr 0
      | .inr 5 => .inr 1
    have hfLabel_step : ∀ z, fLabel (sFace z) = fLabel z := by
      rintro (d | k)
      · by_cases h1 : d = d₁
        · subst h1; rw [hsf_d1]; simp [fLabel, hd12, hd31.symm]
        · by_cases h2 : d = d₂
          · subst h2; rw [hsf_d2]; simp [fLabel]
          · by_cases h3 : d = d₃
            · subst h3; rw [hsf_d3]; simp [fLabel, hd23.symm]
            · rw [hsf_other d h1 h2 h3]
              have hf2 : M.facePerm d ≠ d₂ := fun heq ↦ h1 (M.facePerm.injective heq)
              have hf3 : M.facePerm d ≠ d₃ := fun heq ↦ h2 (M.facePerm.injective heq)
              simp only [fLabel, h2, h3, hf2, hf3, ↓reduceIte]
              exact congrArg Sum.inl (Quotient.sound (s := SameCycle.setoid M.facePerm)
                (Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one]⟩))
      · fin_cases k
        · rfl
        · rfl
        · rfl
        · change fLabel (.inl d₁) = .inl (mkM d₁); simp [fLabel, hd12, hd31.symm]
        · change fLabel (.inl d₂) = .inr 0; simp [fLabel]
        · change fLabel (.inl d₃) = .inr 1; simp [fLabel, hd23.symm]
    have hfLabel_pow : ∀ (n : ℕ) (z : G.Dart ⊕ Fin 6), fLabel ((sFace ^ n) z) = fLabel z := by
      intro n z
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hfLabel_step, ih]
    let f : Quotient (SameCycle.setoid sFace) →
        Quotient (SameCycle.setoid M.facePerm) ⊕ Fin 2 :=
      Quotient.lift fLabel fun z₁ z₂ h ↦ by
        obtain ⟨n, hn⟩ := h.exists_nat_pow_eq; rw [← hn, hfLabel_pow]
    let gDart : G.Dart → Quotient (SameCycle.setoid sFace) :=
      fun d ↦ if d = d₂ ∨ d = d₃ then mkS (.inl d₁) else mkS (.inl d)
    have hgDart_step : ∀ d : G.Dart, gDart (M.facePerm d) = gDart d := by
      intro d
      by_cases h1 : d = d₁
      · rw [h1]; change gDart d₂ = gDart d₁; simp [gDart]
      · by_cases h2 : d = d₂
        · rw [h2]; change gDart d₃ = gDart d₂; simp [gDart]
        · by_cases h3 : d = d₃
          · rw [h3, hcube]; simp [gDart]
          · have hf2 : M.facePerm d ≠ d₂ := fun heq ↦ h1 (M.facePerm.injective heq)
            have hf3 : M.facePerm d ≠ d₃ := fun heq ↦ h2 (M.facePerm.injective heq)
            simp only [gDart, h2, h3, hf2, hf3, or_self, ↓reduceIte]
            exact Quotient.sound (s := SameCycle.setoid sFace)
              (Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one, hsf_other d h1 h2 h3]⟩)
    have hgDart_pow : ∀ (n : ℕ) (d : G.Dart), gDart ((M.facePerm ^ n) d) = gDart d := by
      intro n d
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hgDart_step, ih]
    let gL : Quotient (SameCycle.setoid M.facePerm) → Quotient (SameCycle.setoid sFace) :=
      Quotient.lift gDart fun d₁' d₂' h ↦ by
        obtain ⟨n, hn⟩ := h.exists_nat_pow_eq; rw [← hn, hgDart_pow]
    let g : Quotient (SameCycle.setoid M.facePerm) ⊕ Fin 2 →
        Quotient (SameCycle.setoid sFace) :=
      Sum.elim gL fun i ↦ if i = 0 then mkS (.inl d₂) else mkS (.inl d₃)
    let eqF : Quotient (SameCycle.setoid sFace) ≃
        Quotient (SameCycle.setoid M.facePerm) ⊕ Fin 2 :=
      { toFun := f
        invFun := g
        left_inv := fun q ↦ by
          induction q using Quotient.inductionOn with | _ z =>
          change g (fLabel z) = mkS z
          rcases z with d | k
          · by_cases h2 : d = d₂
            · subst h2; simp [fLabel, g]
            · by_cases h3 : d = d₃
              · subst h3; simp [fLabel, g, hd23.symm]
              · simp [fLabel, g, gL, gDart, mkM, h2, h3]
          · fin_cases k <;> dsimp
            · exact Quotient.sound (s := SameCycle.setoid sFace)
                ⟨1, by rw [zpow_one, hsf_d3]⟩
            · change gDart d₁ = mkS (.inr 1)
              simp only [gDart, hd12, hd31.symm, or_self, ↓reduceIte]
              exact Quotient.sound (s := SameCycle.setoid sFace)
                ⟨1, by rw [zpow_one, hsf_d1]⟩
            · exact Quotient.sound (s := SameCycle.setoid sFace)
                ⟨1, by rw [zpow_one, hsf_d2]⟩
            · change gDart d₁ = mkS (.inr 3)
              simp only [gDart, hd12, hd31.symm, or_self, ↓reduceIte]
              exact Quotient.sound (s := SameCycle.setoid sFace)
                (Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one]; rfl⟩)
            · exact Quotient.sound (s := SameCycle.setoid sFace)
                (Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one]; rfl⟩)
            · exact Quotient.sound (s := SameCycle.setoid sFace)
                (Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one]; rfl⟩)
        right_inv := by
          rintro (q | i)
          · induction q using Quotient.inductionOn with | _ d =>
            change f (gDart d) = .inl (mkM d)
            by_cases h2 : d = d₂
            · subst h2
              simp only [gDart, true_or, ↓reduceIte]
              change fLabel (.inl d₁) = .inl (mkM d₂)
              simp only [fLabel, hd12, hd31.symm, ↓reduceIte]
              exact congrArg Sum.inl (Quotient.sound (s := SameCycle.setoid M.facePerm)
                ⟨1, by rw [zpow_one]⟩)
            · by_cases h3 : d = d₃
              · subst h3
                simp only [gDart, or_true, ↓reduceIte]
                change fLabel (.inl d₁) = .inl (mkM d₃)
                simp only [fLabel, hd12, hd31.symm, ↓reduceIte]
                exact congrArg Sum.inl (Quotient.sound (s := SameCycle.setoid M.facePerm)
                  ⟨2, by rw [zpow_two, Equiv.Perm.mul_apply]⟩)
              · simp [gDart, h2, h3, f, fLabel, mkS]
          · fin_cases i
            · simp [g, f, fLabel, mkS]
            · simp [g, f, fLabel, mkS, hd23.symm] }
    rw [Nat.card_congr eqF]
    let _ : Finite (Quotient (SameCycle.setoid M.facePerm)) :=
      Finite.of_surjective (Quotient.mk _) Quotient.mk_surjective
    let _ : Fintype (Quotient (SameCycle.setoid M.facePerm)) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, ← Nat.card_eq_fintype_card]
  have hD_eq : Nat.card G'.Dart = Nat.card G.Dart + 6 := by
    rw [← Nat.card_congr e]
    let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, ← Nat.card_eq_fintype_card]
  have hE_eq : G'.edgeSet.ncard = G.edgeSet.ncard + 3 := by
    have h1 := RotationMap.two_mul_card_edgeSet_eq_card_dart G
    have h2 := RotationMap.two_mul_card_edgeSet_eq_card_dart G'
    rw [Nat.card_coe_set_eq] at h1 h2; omega
  have hconnG : G.Connected := connected_of_isMaximalPlanarGraph hG
  have hconnG' : G'.Connected := by
    have _ : Nonempty (Option V) := ⟨none⟩
    have hreach : ∀ u : Option V, G'.Reachable none u := by
      rintro (_ | x)
      · exact Reachable.refl _
      · obtain ⟨w⟩ := hconnG a x
        exact (Adj.reachable (Or.inl rfl : G'.Adj none (some a))).trans ⟨w.map ⟨some, fun h ↦ h⟩⟩
    exact Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v)
  have _ : Nonempty G.Dart := ⟨d₁⟩
  have _ : Nonempty G'.Dart := ⟨e (.inr 0)⟩
  have hnoisoG : ∀ v : V, ∃ w : V, G.Adj v w := fun v ↦
    let ⟨w, _, _, hvw, _⟩ := RotationMap.exists_two_neighbors_of_twoConnected
      (isVertexConnected_two_of_isMaximalPlanarGraph_all hG) hG.1 v
    ⟨w, hvw⟩
  have hnoisoG' : ∀ u : Option V, ∃ v : Option V, G'.Adj u v := by
    rintro (_ | x); · exact ⟨some a, Or.inl rfl⟩
    · obtain ⟨y, hy⟩ := hnoisoG x; exact ⟨some y, hy⟩
  have hV_eq : Nat.card (Option V) = Nat.card V + 1 := by
    let _ : Fintype V := Fintype.ofFinite V
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
  have hM'_sph : M'.IsSpherical := by
    rw [M'.isSpherical_iff_of_connected hconnG']
    have hS := (M.isSpherical_iff_of_connected hconnG).mp hM
    rw [M.orbitCount_rot_eq_card hnoisoG, RotationMap.orbitCount_dartSymmPerm_eq_card_edgeSet,
      ← RotationMap.two_mul_card_edgeSet_eq_card_dart, Nat.card_coe_set_eq] at hS
    rw [M'.orbitCount_rot_eq_card hnoisoG', RotationMap.orbitCount_dartSymmPerm_eq_card_edgeSet,
      ← RotationMap.two_mul_card_edgeSet_eq_card_dart, Nat.card_coe_set_eq,
      hV_eq, hE_eq, hF]
    omega
  refine isMaximalPlanarGraph_of_isSpherical_rotationMap ?_ hM'_sph ?_
  · have := hG.1; omega
  · change G'.edgeSet.ncard + 6 = 3 * Nat.card (Option V)
    have := hG.2.2; omega

/-- Every inserted bipyramid $J_m$ ($m \ge 3$) is a maximal planar graph. -/
theorem isMaximalPlanarGraph_insertedBipyramidGraph {m : ℕ} (hm : 3 ≤ m) :
    (insertedBipyramidGraph m).IsMaximalPlanarGraph := by
  have hm0 : 0 < m := by omega
  let r0 : Fin m := ⟨0, hm0⟩
  let r1 : Fin m := ⟨1, by omega⟩
  let d₁ : (bipyramidGraph m).Dart := bipDartEquiv hm (2, r0)
  have hd₂ : ((bipyramidMap hm).facePerm d₁).snd = .inr r1 := by
    rw [(bipyramidMap hm).facePerm_apply]
    change (bipDartEquiv hm (bipRotPerm hm0 ((bipDartEquiv hm).symm d₁.symm))).snd = .inr r1
    have hsym : (bipDartEquiv hm).symm d₁.symm = (0, r0) := rfl
    rw [hsym]
    apply congrArg Sum.inr; apply Fin.ext
    change (0 + 1) % m = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hst := isMaximalPlanarGraph_stellarGraph (isMaximalPlanarGraph_bipyramidGraph hm)
    (isSpherical_bipyramidMap hm) d₁
  have heq : insertedBipyramidGraph m =
      stellarGraph (bipyramidGraph m) d₁.fst d₁.snd ((bipyramidMap hm).facePerm d₁).snd := by
    rw [hd₂]
    ext u v
    rcases u with _ | (a | i) <;> rcases v with _ | (b | j)
    all_goals first
      | rfl
      | (simp only [insertedBipyramidGraph_adj_none_inl, insertedBipyramidGraph_adj_inl_none,
          stellarGraph, d₁, bipDartEquiv]
         exact ⟨fun h ↦ Or.inr (Or.inl (congrArg Sum.inl h)),
           fun h ↦ by rcases h with h | h | h
                      · exact (Sum.inl_ne_inr h).elim
                      · exact Sum.inl.inj h
                      · exact (Sum.inl_ne_inr h).elim⟩)
      | (simp only [insertedBipyramidGraph_adj_none_inr, insertedBipyramidGraph_adj_inr_none,
          stellarGraph, d₁, bipDartEquiv]
         exact ⟨fun h ↦ h.elim (fun h0 ↦ Or.inl (congrArg Sum.inr (Fin.ext h0)))
            (fun h1 ↦ Or.inr (Or.inr (congrArg Sum.inr (Fin.ext h1)))),
           fun h ↦ by rcases h with h | h | h
                      · exact Or.inl (congrArg Fin.val (Sum.inr.inj h))
                      · exact (Sum.inr_ne_inl h).elim
                      · exact Or.inr (congrArg Fin.val (Sum.inr.inj h))⟩)
  rwa [heq]

/-! ### 4. Proof of `prop:infinite-one-card`: $\mathrm{Cern}_{\mathcal{M}}(J_m) = 1$ -/

private lemma adj_of_vdeg_eq_three {V : Type*} [Finite V] {H : SimpleGraph V}
    (hH : H.IsMaximalPlanarGraph) {w x y : V} (hw : vdeg H w = 3)
    (hx : H.Adj w x) (hy : H.Adj w y) (hxy : x ≠ y) : H.Adj x y := by
  obtain ⟨M, hM⟩ := exists_spherical_rotationMap_of_isMaximalPlanarGraph hH
  have hnc : (H.neighborSet w).ncard = 3 := by rwa [← Nat.card_coe_set_eq, ← vdeg_def]
  let d₀ : H.Dart := ⟨(w, x), hx⟩
  obtain ⟨i, hi, hix⟩ := exists_nat_lt_linkVert_eq M d₀ hx
  obtain ⟨j, hj, hjy⟩ := exists_nat_lt_linkVert_eq M d₀ hy
  change i < (H.neighborSet w).ncard at hi; change j < (H.neighborSet w).ncard at hj
  rw [hnc] at hi hj; rw [← hix, ← hjy]
  have h01 : H.Adj (linkVert M d₀ 0) (linkVert M d₀ 1) := adj_linkVert_add_one hH hM d₀ 0
  have h12 : H.Adj (linkVert M d₀ 1) (linkVert M d₀ 2) := adj_linkVert_add_one hH hM d₀ 1
  have h20 : H.Adj (linkVert M d₀ 2) (linkVert M d₀ 0) := by
    have h := adj_linkVert_add_one hH hM d₀ 2
    have hper : linkVert M d₀ 3 = linkVert M d₀ 0 := by
      have hp := linkVert_add_ncard M d₀ 0
      change linkVert M d₀ (0 + ((H.neighborSet w).ncard : ℤ)) = linkVert M d₀ 0 at hp
      rw [hnc, zero_add] at hp; exact hp
    rwa [show (2 : ℤ) + 1 = 3 by decide, hper] at h
  have hij : i ≠ j := fun h ↦
    hxy (hix ▸ hjy ▸ congrArg (fun k : ℕ ↦ linkVert M d₀ k) h)
  have hcases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨
      (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h01
  · exact h01.symm
  · exact h12
  · exact h12.symm
  · exact h20
  · exact h20.symm

private lemma iso_of_deleteEdges_singleton_iso {V₁ V₂ : Type*}
    {H : SimpleGraph V₁} {J : SimpleGraph V₂} {x₁ y₁ : V₁} {x₂ y₂ : V₂}
    (hHadj : H.Adj x₁ y₁) (hJadj : J.Adj x₂ y₂)
    (φ : H.deleteEdges {s(x₁, y₁)} ≃g J.deleteEdges {s(x₂, y₂)})
    (hsym : s(φ x₁, φ y₁) = s(x₂, y₂)) : Nonempty (H ≃g J) := by
  refine ⟨⟨φ.toEquiv, fun {a b} ↦ ?_⟩⟩
  change J.Adj (φ a) (φ b) ↔ H.Adj a b
  have hφ : (J.deleteEdges {s(x₂, y₂)}).Adj (φ a) (φ b) ↔
      (H.deleteEdges {s(x₁, y₁)}).Adj a b := φ.map_rel_iff
  have heq : s(φ a, φ b) = s(x₂, y₂) ↔ s(a, b) = s(x₁, y₁) := by
    calc s(φ a, φ b) = s(x₂, y₂)
        ↔ Sym2.map φ s(a, b) = Sym2.map φ s(x₁, y₁) := by
          change s(φ a, φ b) = s(x₂, y₂) ↔ s(φ a, φ b) = s(φ x₁, φ y₁); rw [hsym]
      _ ↔ s(a, b) = s(x₁, y₁) := (Sym2.map.injective φ.injective).eq_iff
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
    SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hφ
  by_cases h : s(a, b) = s(x₁, y₁)
  · have h' : s(φ a, φ b) = s(x₂, y₂) := heq.mpr h
    rw [Sym2.eq_iff] at h h'
    exact ⟨fun _ ↦ h.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hHadj)
        (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hHadj.symm),
      fun _ ↦ h'.elim (fun ⟨h1, h2⟩ ↦ h1.symm ▸ h2.symm ▸ hJadj)
        (fun ⟨h1, h2⟩ ↦ h1.symm ▸ h2.symm ▸ hJadj.symm)⟩
  · have h' : s(φ a, φ b) ≠ s(x₂, y₂) := fun hm ↦ h (heq.mp hm)
    exact ⟨fun ha ↦ (hφ.mp ⟨ha, h'⟩).1, fun ha ↦ (hφ.mpr ⟨ha, h⟩).1⟩

/-- For every `4 ≤ m`, the inserted bipyramid $J_m$ has class edge-reconstruction number `1`. -/
theorem cernM_insertedBipyramidGraph {m : ℕ} (hm : 4 ≤ m) :
    cernM (insertedBipyramidGraph m) = 1 := by
  have hm0 : 0 < m := by omega
  let J := insertedBipyramidGraph m
  let w : Option (Fin 2 ⊕ Fin m) := none
  let p : Option (Fin 2 ⊕ Fin m) := some (.inl 0)
  let r0_fin : Fin m := ⟨0, hm0⟩
  let r1_fin : Fin m := ⟨1, by omega⟩
  let r0 : Option (Fin 2 ⊕ Fin m) := some (.inr r0_fin)
  let r1 : Option (Fin 2 ⊕ Fin m) := some (.inr r1_fin)
  have hwp : J.Adj w p := rfl
  let X := J.deleteEdges {s(w, p)}
  have hXw_ns : X.neighborSet w = {r0, r1} := by
    ext u
    simp only [SimpleGraph.mem_neighborSet, X, SimpleGraph.deleteEdges_adj,
      Set.mem_singleton_iff, Set.mem_insert_iff]
    rcases u with _ | (a | i)
    · simp [J, w, r0, r1]
    · simp only [J, w, p, r0, r1, insertedBipyramidGraph_adj_none_inl, Sym2.eq_iff,
        Option.some.injEq, reduceCtorEq, false_and, or_false, true_and]
      exact ⟨by rintro ⟨rfl, hne⟩; exact hne rfl, False.elim⟩
    · simp only [J, w, p, r0, r1, r0_fin, r1_fin, insertedBipyramidGraph_adj_none_inr,
        Sym2.eq_iff, Option.some.injEq, Sum.inr.injEq, Fin.ext_iff, reduceCtorEq, false_and,
        or_false, true_and, not_false_eq_true, and_true]
  have hXw_deg : vdeg X w = 2 := by
    rw [vdeg_def, Nat.card_coe_set_eq, hXw_ns, Set.ncard_pair]
    intro heq
    exact Nat.zero_ne_one (congrArg Fin.val (Sum.inr.inj (Option.some.inj heq)))
  let hubSwapFun : Option (Fin 2 ⊕ Fin m) → Option (Fin 2 ⊕ Fin m)
    | none => none
    | some (.inl a) => if a = 0 then some (.inl 1) else some (.inl 0)
    | some (.inr i) => some (.inr i)
  have hswap_invol : Function.Involutive hubSwapFun := by
    rintro (_ | (a | i)); · rfl
    · fin_cases a <;> rfl
    · rfl
  let hubSwapX : X ≃g X :=
    { toEquiv := hswap_invol.toPerm hubSwapFun
      map_rel_iff' := fun {u v} ↦ by
        change X.Adj (hubSwapFun u) (hubSwapFun v) ↔ X.Adj u v
        have hX_none :
            ∀ z : Option (Fin 2 ⊕ Fin m), X.Adj none z ↔ z = r0 ∨ z = r1 := fun z ↦ by
          change z ∈ X.neighborSet w ↔ _; rw [hXw_ns]; rfl
        rcases u with _ | (a | i) <;> rcases v with _ | (b | j)
        · simp [hubSwapFun, X, J]
        · fin_cases b <;> simp [hubSwapFun, hX_none, r0, r1]
        · simp [hubSwapFun, hX_none, r0, r1]
        · fin_cases a <;> simp [hubSwapFun, SimpleGraph.adj_comm (G := X), hX_none, r0, r1]
        · fin_cases a <;> fin_cases b <;> simp [hubSwapFun, X, J]
        · fin_cases a <;> simp [hubSwapFun, X, J, w, p]
        · simp [hubSwapFun, SimpleGraph.adj_comm (G := X), hX_none, r0, r1]
        · fin_cases b <;> simp [hubSwapFun, X, J, w, p]
        · simp [hubSwapFun, X, J, w, p] }
  refine one_card_test.{0, 0}.mpr
    ⟨unlabeledClass X, mem_edgeDeck_iff.mpr ⟨s(w, p), hwp, rfl⟩, ?_⟩
  intro W _ H hpar
  obtain ⟨hH, hmem⟩ := isMaximalPlanarParent_iff.mp hpar
  obtain ⟨f, hf_edge, hX_eq⟩ := mem_edgeDeck_iff.mp hmem
  have hcardW : 4 ≤ Nat.card W := by
    have hcard := card_eq_of_unlabeledClass_eq hX_eq
    rw [Nat.card_eq_fintype_card (α := Option (Fin 2 ⊕ Fin m)), Fintype.card_option,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hcard
    omega
  induction f using Sym2.ind with | _ a b =>
  have hab : H.Adj a b := H.mem_edgeSet.mp hf_edge
  obtain ⟨φ⟩ := unlabeledClass_eq_iff.mp hX_eq
  let w' : W := φ.symm w
  have hdeg_del : vdeg (H.deleteEdges {s(a, b)}) w' = 2 := by
    have h1 := vdeg_eq_of_iso φ w'
    simp only [w', RelIso.apply_symm_apply] at h1; rw [← h1, hXw_deg]
  have hdeg_H_ge : 3 ≤ vdeg H w' := by
    rw [vdeg_def, Nat.card_coe_set_eq]
    exact three_le_ncard_neighborSet_of_isMaximalPlanarGraph hcardW hH w'
  have hw'_mem : w' ∈ s(a, b) := by
    by_contra hnot
    have := vdeg_deleteEdges_singleton_of_notMem (X := H) hnot; omega
  have hdeg_H : vdeg H w' = 3 := by
    have := vdeg_deleteEdges_singleton_of_mem hf_edge hw'_mem; omega
  have hmain : ∀ (u v : W), H.Adj u v → s(u, v) = s(a, b) → u = w' → Nonempty (H ≃g J) := by
    intro u v huv hsab huw
    let φ' : H.deleteEdges {s(u, v)} ≃g X :=
      { toEquiv := φ.toEquiv, map_rel_iff' := fun {_ _} ↦ by rw [hsab]; exact φ.map_rel_iff }
    have hφu : φ u = w := by rw [huw]; exact φ.apply_symm_apply w
    have hXr0 : X.Adj w r0 := by change r0 ∈ X.neighborSet w; rw [hXw_ns]; exact Or.inl rfl
    have hXr1 : X.Adj w r1 := by change r1 ∈ X.neighborSet w; rw [hXw_ns]; exact Or.inr rfl
    let u0 : W := φ.symm r0; let u1 : W := φ.symm r1
    have hdel0 : (H.deleteEdges {s(a, b)}).Adj w' u0 :=
      φ.map_rel_iff.mp (by simpa [w', u0] using hXr0)
    have hdel1 : (H.deleteEdges {s(a, b)}).Adj w' u1 :=
      φ.map_rel_iff.mp (by simpa [w', u1] using hXr1)
    have hvu0 : v ≠ u0 := fun hEq ↦
      (SimpleGraph.deleteEdges_adj.mp (huw ▸ hEq ▸ hdel0)).2 hsab
    have hvu1 : v ≠ u1 := fun hEq ↦
      (SimpleGraph.deleteEdges_adj.mp (huw ▸ hEq ▸ hdel1)).2 hsab
    have hHvu0 : H.Adj v u0 :=
      adj_of_vdeg_eq_three hH hdeg_H (huw ▸ huv) (SimpleGraph.deleteEdges_adj.mp hdel0).1 hvu0
    have hHvu1 : H.Adj v u1 :=
      adj_of_vdeg_eq_three hH hdeg_H (huw ▸ huv) (SimpleGraph.deleteEdges_adj.mp hdel1).1 hvu1
    have hdel_vu0 : (H.deleteEdges {s(a, b)}).Adj v u0 := by
      refine SimpleGraph.deleteEdges_adj.mpr ⟨hHvu0, fun heq ↦ ?_⟩
      rw [Set.mem_singleton_iff, ← hsab, Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact huv.ne.symm h1
      · have hEq : r0 = w := by rw [← hφu, ← h2]; exact (φ.apply_symm_apply r0).symm
        exact Option.some_ne_none _ hEq
    have hdel_vu1 : (H.deleteEdges {s(a, b)}).Adj v u1 := by
      refine SimpleGraph.deleteEdges_adj.mpr ⟨hHvu1, fun heq ↦ ?_⟩
      rw [Set.mem_singleton_iff, ← hsab, Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact huv.ne.symm h1
      · have hEq : r1 = w := by rw [← hφu, ← h2]; exact (φ.apply_symm_apply r1).symm
        exact Option.some_ne_none _ hEq
    have hXvr0 : X.Adj (φ v) r0 := by simpa [u0] using φ.map_rel_iff.mpr hdel_vu0
    have hXvr1 : X.Adj (φ v) r1 := by simpa [u1] using φ.map_rel_iff.mpr hdel_vu1
    have hφv_ne_w : φ v ≠ w := fun h ↦ huv.ne.symm (φ.injective (h.trans hφu.symm))
    rcases hφv : φ v with _ | z₀
    · exact (hφv_ne_w hφv).elim
    · rw [hφv] at hXvr0 hXvr1
      have hBz0 : (bipyramidGraph m).Adj z₀ (Sum.inr r0_fin) :=
        (insertedBipyramidGraph_adj_some_some m z₀ (Sum.inr r0_fin)).mp
          (SimpleGraph.deleteEdges_adj.mp hXvr0).1
      have hBz1 : (bipyramidGraph m).Adj z₀ (Sum.inr r1_fin) :=
        (insertedBipyramidGraph_adj_some_some m z₀ (Sum.inr r1_fin)).mp
          (SimpleGraph.deleteEdges_adj.mp hXvr1).1
      rcases z₀ with c | k
      · fin_cases c
        · refine iso_of_deleteEdges_singleton_iso huv hwp φ' ?_
          change s(φ u, φ v) = s(w, p); rw [hφu, hφv]; rfl
        · refine iso_of_deleteEdges_singleton_iso huv hwp (φ'.trans hubSwapX) ?_
          change s(hubSwapFun (φ u), hubSwapFun (φ v)) = s(w, p)
          rw [hφu, hφv]; rfl
      · exfalso
        have hk := k.isLt
        have hm1 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
        have hm2 : 2 % m = 2 := Nat.mod_eq_of_lt (by omega)
        rcases ((bipyramidGraph_adj_inr_inr m k r0_fin).mp hBz0).2 with h0 | h0 <;>
          rcases ((bipyramidGraph_adj_inr_inr m k r1_fin).mp hBz1).2 with h1 | h1
        all_goals
          dsimp only [r0_fin, r1_fin] at h0 h1
          by_cases hlt : k.val + 1 < m
          · simp only [Nat.mod_eq_of_lt hlt, hm1, hm2] at h0 h1; omega
          · have hkm : k.val + 1 = m := by omega
            simp only [hkm, Nat.mod_self, hm1, hm2] at h0 h1; omega
  rcases Sym2.mem_iff.mp hw'_mem with ha | hb
  · exact hmain a b hab rfl ha.symm
  · exact hmain b a hab.symm Sym2.eq_swap hb.symm

/-! ### 5. Proof of `prop:octahedron`: $\mathrm{Cern}_{\mathcal{M}}(O) = 2$ -/

private def octToBipFun : Fin 6 → Fin 2 ⊕ Fin 4
  | 0 => .inl 0 | 1 => .inr 0 | 2 => .inr 1
  | 3 => .inr 3 | 4 => .inr 2 | 5 => .inl 1

private def bipToOctFun : Fin 2 ⊕ Fin 4 → Fin 6
  | .inl 0 => 0 | .inl 1 => 5
  | .inr 0 => 1 | .inr 1 => 2 | .inr 2 => 4 | .inr 3 => 3

/-- Explicit graph isomorphism `SimpleGraph.octahedronGraph ≃g bipyramidGraph 4`. -/
def octahedronIsoBipyramid : SimpleGraph.octahedronGraph ≃g bipyramidGraph 4 where
  toFun := octToBipFun
  invFun := bipToOctFun
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by
    rintro (a | i)
    · fin_cases a <;> rfl
    · fin_cases i <;> rfl
  map_rel_iff' := fun {u v} ↦ by fin_cases u <;> fin_cases v <;> decide

/-- The octahedral graph (`SimpleGraph.octahedronGraph`) is maximal planar. -/
theorem isMaximalPlanarGraph_octahedronGraph :
    SimpleGraph.octahedronGraph.IsMaximalPlanarGraph :=
  octahedronIsoBipyramid.isMaximalPlanarGraph_iff.mpr
    (isMaximalPlanarGraph_bipyramidGraph (by decide))

private lemma octahedron_edgeCard_eq_base {e : Sym2 (Fin 6)}
    (he : e ∈ SimpleGraph.octahedronGraph.edgeSet) :
    unlabeledClass (SimpleGraph.octahedronGraph.deleteEdges {e}) =
      unlabeledClass (SimpleGraph.octahedronGraph.deleteEdges {s((0 : Fin 6), 1)}) := by
  induction e using Sym2.ind with | _ u v =>
  have huv : SimpleGraph.octahedronGraph.Adj u v := he
  obtain ⟨σ, hσ⟩ := SimpleGraph.isEdgeTransitive_octahedronGraph huv
    (by decide : SimpleGraph.octahedronGraph.Adj 0 1)
  have hiso := isoDeleteEdgesSingleton σ s(u, v)
  have hmap : s(u, v).map σ = s((0 : Fin 6), 1) := hσ
  rw [hmap] at hiso
  exact unlabeledClass_of_iso ⟨hiso⟩

/-- The octahedral graph has class edge-reconstruction number `2`. -/
theorem cernM_octahedronGraph : cernM SimpleGraph.octahedronGraph = 2 := by
  let O := SimpleGraph.octahedronGraph
  have hO : O.IsMaximalPlanarGraph := isMaximalPlanarGraph_octahedronGraph
  obtain ⟨M, hM⟩ := exists_spherical_rotationMap_of_isMaximalPlanarGraph hO
  let d₀ : O.Dart := ⟨(0, 1), by decide⟩
  let x := faceOpp M d₀
  let y := faceOpp M d₀.symm
  have hV4 : 4 ≤ Nat.card (Fin 6) := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega
  have hxy : x ≠ y := faceOpp_ne_faceOpp_symm hV4 hO hM d₀
  have hcommon : ∀ z : Fin 6, O.Adj z 0 → O.Adj 1 z → z = 2 ∨ z = 3 := by decide
  have hx_mem : x = 2 ∨ x = 3 := hcommon x (faceOpp_adj_fst hO hM d₀) (faceOpp_adj_snd M d₀)
  have hy_mem : y = 2 ∨ y = 3 :=
    hcommon y (faceOpp_adj_snd M d₀.symm).symm (faceOpp_adj_fst hO hM d₀.symm).symm
  have hxy_pair : (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) := by
    rcases hx_mem with hx2 | hx3 <;> rcases hy_mem with hy2 | hy3
    · exact absurd (hx2.trans hy2.symm) hxy
    · exact Or.inl ⟨hx2, hy3⟩
    · exact Or.inr ⟨hx3, hy2⟩
    · exact absurd (hx3.trans hy3.symm) hxy
  have hf : IsFlippableDart M d₀ := by
    refine ⟨hxy, ?_⟩
    change ¬ O.Adj x y
    rcases hxy_pair with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy] <;> decide
  let H := flipGraph M d₀
  have hdegO : ∀ v : Fin 6, vdeg O v = 4 := fun v ↦ by
    rw [vdeg_eq_degree]; exact SimpleGraph.isRegularOfDegree_octahedronGraph v
  have hdegH0 : vdeg H 0 = 3 := by
    have := vdeg_flipGraph_fst hO hM hf; change vdeg H 0 = vdeg O 0 - 1 at this
    rw [this, hdegO 0]
  have hdegH2 : vdeg H 2 = 5 := by
    rcases hxy_pair with ⟨hx, _⟩ | ⟨_, hy⟩
    · have := vdeg_flipGraph_faceOpp hO hM hf; change vdeg H x = vdeg O x + 1 at this
      rw [hx] at this; rw [this, hdegO 2]
    · have := vdeg_flipGraph_faceOpp_symm hO hM hf; change vdeg H y = vdeg O y + 1 at this
      rw [hy] at this; rw [this, hdegO 2]
  have hdegH3 : vdeg H 3 = 5 := by
    rcases hxy_pair with ⟨_, hy⟩ | ⟨hx, _⟩
    · have := vdeg_flipGraph_faceOpp_symm hO hM hf; change vdeg H y = vdeg O y + 1 at this
      rw [hy] at this; rw [this, hdegO 3]
    · have := vdeg_flipGraph_faceOpp hO hM hf; change vdeg H x = vdeg O x + 1 at this
      rw [hx] at this; rw [this, hdegO 3]
  let C := unlabeledClass (O.deleteEdges {d₀.edge})
  have hne_one : cernM O ≠ 1 := by
    intro h1
    obtain ⟨X, hX_mem, hX_all⟩ := one_card_test.{0, 0}.mp h1
    obtain ⟨e, he, rfl⟩ := mem_edgeDeck_iff.mp hX_mem
    have hXC : unlabeledClass (O.deleteEdges {e}) = C := octahedron_edgeCard_eq_base he
    have hH_par : IsMaximalPlanarParent C H := by
      refine isMaximalPlanarParent_iff.mpr ⟨isMaximalPlanarGraph_flipGraph hO hM hf, ?_⟩
      refine mem_edgeDeck_iff.mpr ⟨s(x, y), ?_, ?_⟩
      · exact (flipGraph_adj_iff hf x y).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · rw [flipGraph_deleteEdges_newEdge hf]
    rw [← hXC] at hH_par
    obtain ⟨ψ⟩ := hX_all H hH_par
    have hd := vdeg_eq_of_iso ψ 0
    rw [hdegO (ψ 0), hdegH0] at hd; omega
  have hcount_le : (edgeDeck H).count C ≤ 1 := by
    rw [count_edgeDeck_eq_card]
    have hsub : Subsingleton {e : H.edgeSet // unlabeledClass (H.deleteEdges {e.1}) = C} := by
      refine ⟨fun ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ ↦ Subtype.ext (Subtype.ext ?_)⟩
      have huniq : ∀ e : H.edgeSet, unlabeledClass (H.deleteEdges {e.1}) = C →
          e.1 = s((2 : Fin 6), 3) := by
        intro e heC
        obtain ⟨φ⟩ := unlabeledClass_eq_iff.mp heC
        have hno5 : ∀ v : Fin 6, vdeg (H.deleteEdges {e.1}) v ≠ 5 := by
          intro v hv5
          have hvO : vdeg (O.deleteEdges {d₀.edge}) (φ v) = 5 := by
            rw [vdeg_eq_of_iso φ v]; exact hv5
          by_cases hm : φ v ∈ d₀.edge
          · rw [vdeg_deleteEdges_singleton_of_mem d₀.edge_mem hm, hdegO (φ v)] at hvO; omega
          · rw [vdeg_deleteEdges_singleton_of_notMem hm, hdegO (φ v)] at hvO; omega
        have h2mem : (2 : Fin 6) ∈ e.1 := by
          by_contra hnot
          have := vdeg_deleteEdges_singleton_of_notMem (X := H) hnot
          rw [hdegH2] at this; exact hno5 2 this
        have h3mem : (3 : Fin 6) ∈ e.1 := by
          by_contra hnot
          have := vdeg_deleteEdges_singleton_of_notMem (X := H) hnot
          rw [hdegH3] at this; exact hno5 3 this
        rcases e with ⟨f, _⟩
        induction f using Sym2.ind with | _ u v =>
        rw [Sym2.mem_iff] at h2mem h3mem; rw [Sym2.eq_iff]
        rcases h2mem with h2u | h2v <;> rcases h3mem with h3u | h3v
        · exact absurd (h2u.trans h3u.symm) (by decide)
        · exact Or.inl ⟨h2u.symm, h3v.symm⟩
        · exact Or.inr ⟨h3u.symm, h2v.symm⟩
        · exact absurd (h2v.trans h3v.symm) (by decide)
      exact (huniq e₁ h₁).trans (huniq e₂ h₂).symm
    let _ : Fintype {e : H.edgeSet // unlabeledClass (H.deleteEdges {e.1}) = C} :=
      Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr hsub
  let e₂ : O.edgeSet := ⟨s((0 : Fin 6), 2), by decide⟩
  have hne_e : (⟨d₀.edge, d₀.edge_mem⟩ : O.edgeSet) ≠ e₂ := fun h ↦
    absurd (congrArg Subtype.val h) (by decide : s((0 : Fin 6), 1) ≠ s(0, 2))
  have he₂C : unlabeledClass (O.deleteEdges {e₂.1}) = C := octahedron_edgeCard_eq_base e₂.2
  have hident : IdentifiesWithinM O
      {unlabeledClass (O.deleteEdges {d₀.edge}), unlabeledClass (O.deleteEdges {e₂.1})} := by
    refine identifiesWithinM_pair_of_count_lt hO hM hf hne_e ?_
    rw [he₂C]
    change (edgeDeck H).count C < ({C, C} : Multiset UnlabeledGraph).count C
    have htwo : ({C, C} : Multiset UnlabeledGraph).count C = 2 := by simp
    omega
  have hle2 : cernM O ≤ 2 := (cernM_le_of_identifiesWithinM hident).trans (by simp)
  have hge1 : 1 ≤ cernM O := one_le_cernM ⟨_, hident⟩
  change cernM O = 2
  omega

end Papers.arxiv_2609_02389
