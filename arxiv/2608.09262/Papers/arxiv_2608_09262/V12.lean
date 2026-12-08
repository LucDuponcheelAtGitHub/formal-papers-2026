module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Othman Q. Malhas, Bacim Alali, "Quantum
   uncertainty in a macroscopic domain", arXiv:2608.09262 (v1),
   https://arxiv.org/abs/2608.09262v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09262.Prerequisites.Logic.NonClassical.PartialBooleanAlgebra
public import Papers.arxiv_2608_09262.CoreTheory
public import Papers.arxiv_2608_09262.FiniteDimKS
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# The 12-Vertex Partial Boolean Algebra `V₁₂`, Its Induced Theory `𝒯₁₂`, and `thm:KS12`

This module formalizes §§5, 6.2, 7.1–7.2, 8.1 Example 1, 9, and 10.1 of
*Quantum uncertainty in a macroscopic domain* (`arXiv:2608.09262v1`) by Othman Q. Malhas and
Bacim Alali, using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **The partial Boolean algebra `(V₁₂, Π°)` (§5, §8.1 Ex. 1)**: the twelve-vertex
   orthocomplemented non-distributive lattice `V12`, its eight Boolean components
   (`v12Components`) with maximal components `v12B1` and `v12B2`, compatibility and
   non-compatibility characterizations (`prop:v12-pba`), global atoms `{v3, v5, v7, v9, v11}`, two
   frames `v12E1 = {v5, v7, v3}` and `v12E2 = {v11, v7, v9}`, atomicity (`IsAtomicPBA V12`), and
   nontrivial three-dimensionality (`IsNDimPBA V12 3`, `IsNontrivialNDim V12 3`).
2. **Induced theory `𝒯₁₂`, core witnesses, and `thm:KS12` (§§6.2, 7.1–7.2, 9, 10.1)**: canonical
   surjection `g12 : V12 → V12`, clusters and non-clusters (`§6.2`), `orand` witness `{v5, v8}*`,
   `notneg` witness `{v5}*` (`core_compl_ne_lindenbaum_neg`), hybrid model `{v5, v10}*`, maximal
   model `v12M511`, pre-frame classification (`isPreFrame_v12_iff`), and the Kochen–Specker
   property (`HasKSProperty V12`, `v12_has_ks_property` via
   `hasKSProperty_iff_exists_model_inter_preFrame`).

Applications of `V12` (`§§11.1, 11.3, 12–15`, observables `P₀, Q₀`, model counts, uncertainty,
back-action, and hidden-variable embeddings) live in `V12Applications`.
-/

public section

namespace Papers.arxiv_2608_09262

open PropositionalLogic PartialBooleanAlgebra

/-! ### 1. The 12-Vertex Partial Boolean Algebra `V₁₂` (§5, §8.1 Ex. 1) -/

/-- The twelve vertices `0, 1, ..., 11` of the partial Boolean algebra `V₁₂`. -/
inductive V12 : Type
  | v0 | v1 | v2 | v3 | v4 | v5 | v6 | v7 | v8 | v9 | v10 | v11
  deriving DecidableEq, Repr

/-- Explicit list of all twelve vertices of `V12`. -/
@[expose] def allV12List : List V12 :=
  [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11]

/-- Every vertex belongs to `allV12List`. -/
theorem mem_allV12List (x : V12) : x ∈ allV12List := by cases x <;> simp [allV12List]

private def v12ToFin : V12 → Fin 12
  | .v0 => 0 | .v1 => 1 | .v2 => 2 | .v3 => 3 | .v4 => 4  | .v5 => 5
  | .v6 => 6 | .v7 => 7 | .v8 => 8 | .v9 => 9 | .v10 => 10 | .v11 => 11

private def finToV12 (i : Fin 12) : V12 := allV12List[i.1]'(by decide +revert)

/-- Canonical equivalence between `V12` and `Fin 12`. -/
def v12EquivFin12 : V12 ≃ Fin 12 where
  toFun := v12ToFin; invFun := finToV12
  left_inv x := by cases x <;> rfl
  right_inv i := by revert i; decide

instance instFintypeV12 : Fintype V12 := Fintype.ofEquiv (Fin 12) v12EquivFin12.symm

/-- There are `12` vertices in `V12`. -/
theorem v12_card : Fintype.card V12 = 12 := by
  rw [Fintype.card_congr v12EquivFin12, Fintype.card_fin]

/-- Boolean partial order relation on `V12` matching the Hasse diagram of `V₁₂`. -/
@[expose] def v12LeBool (x y : V12) : Bool :=
  match x, y with
  | .v0, _ | _, .v1 | .v2, .v2 | .v4, .v4 | .v6, .v6 | .v8, .v8 | .v10, .v10 => true
  | .v3, .v3 | .v3, .v4 | .v3, .v6 | .v5, .v5 | .v5, .v2 | .v5, .v6 => true
  | .v7, .v7 | .v7, .v2 | .v7, .v4 | .v7, .v8 | .v7, .v10 => true
  | .v9, .v9 | .v9, .v6 | .v9, .v10 | .v11, .v11 | .v11, .v6 | .v11, .v8 => true
  | _, _ => false

/-- Orthocomplementation `n ↦ nᶜ` on `V12`: `0 ↔ 1, 2 ↔ 3, 4 ↔ 5, 6 ↔ 7, 8 ↔ 9, 10 ↔ 11`. -/
@[expose] def v12Compl : V12 → V12
  | .v0 => .v1 | .v1 => .v0 | .v2 => .v3 | .v3 => .v2 | .v4 => .v5  | .v5 => .v4
  | .v6 => .v7 | .v7 => .v6 | .v8 => .v9 | .v9 => .v8 | .v10 => .v11 | .v11 => .v10

/-- Binary join on `V12` in the lattice order. -/
@[expose] def v12Sup (x y : V12) : V12 :=
  if v12LeBool x y then y else if v12LeBool y x then x else
  match x, y with
  | .v5, .v7 | .v7, .v5 => .v2
  | .v7, .v3 | .v3, .v7 => .v4
  | .v11, .v7 | .v7, .v11 => .v8
  | .v7, .v9 | .v9, .v7 => .v10
  | .v5, .v3 | .v3, .v5 | .v11, .v9 | .v9, .v11 | .v5, .v9 | .v9, .v5
  | .v5, .v11 | .v11, .v5 | .v3, .v9 | .v9, .v3 | .v3, .v11 | .v11, .v3 => .v6
  | _, _ => .v1

/-- Binary meet on `V12` in the lattice order. -/
@[expose] def v12Inf (x y : V12) : V12 := v12Compl (v12Sup (v12Compl x) (v12Compl y))

/-- Boolean lattice and order laws for `v12LeBool`, `v12Sup`, and `v12Inf`. -/
theorem v12LeBool_laws :
    (∀ x, v12LeBool x x = true) ∧
    (∀ x y z, v12LeBool x y = true → v12LeBool y z = true → v12LeBool x z = true) ∧
    (∀ x y, v12LeBool x y = true → v12LeBool y x = true → x = y) ∧
    (∀ x y, v12LeBool x (v12Sup x y) = true ∧ v12LeBool y (v12Sup x y) = true) ∧
    (∀ x y z, v12LeBool x z = true → v12LeBool y z = true → v12LeBool (v12Sup x y) z = true) ∧
    (∀ x y, v12LeBool (v12Inf x y) x = true ∧ v12LeBool (v12Inf x y) y = true) ∧
    (∀ x y z, v12LeBool z x = true → v12LeBool z y = true → v12LeBool z (v12Inf x y) = true) ∧
    (∀ x, v12LeBool x .v1 = true ∧ v12LeBool .v0 x = true) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Lattice structure on `V12` matching the Hasse diagram of `V₁₂`. -/
@[instance_reducible] instance instLatticeV12 : Lattice V12 where
  le x y := v12LeBool x y = true
  le_refl := v12LeBool_laws.1
  le_trans _ _ _ := v12LeBool_laws.2.1 _ _ _
  le_antisymm _ _ := v12LeBool_laws.2.2.1 _ _
  sup := v12Sup
  le_sup_left x y := (v12LeBool_laws.2.2.2.1 x y).1
  le_sup_right x y := (v12LeBool_laws.2.2.2.1 x y).2
  sup_le _ _ _ := v12LeBool_laws.2.2.2.2.1 _ _ _
  inf := v12Inf
  inf_le_left x y := (v12LeBool_laws.2.2.2.2.2.1 x y).1
  inf_le_right x y := (v12LeBool_laws.2.2.2.2.2.1 x y).2
  le_inf _ _ _ := v12LeBool_laws.2.2.2.2.2.2.1 _ _ _

/-- Bounded order on `V12` with `⊥ = .v0` and `⊤ = .v1`. -/
@[instance_reducible] instance instBoundedOrderV12 : BoundedOrder V12 where
  top := .v1
  le_top x := (v12LeBool_laws.2.2.2.2.2.2.2 x).1
  bot := .v0
  bot_le x := (v12LeBool_laws.2.2.2.2.2.2.2 x).2

/-- Orthocomplementation instance on `V12`. -/
@[instance_reducible] instance instComplV12 : Compl V12 where compl := v12Compl

instance instNontrivialV12 : Nontrivial V12 := ⟨⟨.v0, .v1, nofun⟩⟩

/-- Boolean membership in `ℬ₁ = {0, 1, 2, 3, 4, 5, 6, 7}`. -/
@[expose] def v12InB1 : V12 → Bool
  | .v0 | .v1 | .v2 | .v3 | .v4 | .v5 | .v6 | .v7 => true | _ => false

/-- Boolean membership in `ℬ₂ = {0, 1, 6, 7, 8, 9, 10, 11}`. -/
@[expose] def v12InB2 : V12 → Bool
  | .v0 | .v1 | .v6 | .v7 | .v8 | .v9 | .v10 | .v11 => true | _ => false

/-- First maximal Boolean component `ℬ₁ = {0, 1, 2, 3, 4, 5, 6, 7}`. -/
def v12B1 : Set V12 := {.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7}
/-- Definitional expansion of `v12B1`. -/
theorem v12B1_def : v12B1 = ({.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7} : Set V12) := by rfl
/-- Second maximal Boolean component `ℬ₂ = {0, 1, 6, 7, 8, 9, 10, 11}`. -/
def v12B2 : Set V12 := {.v0, .v1, .v6, .v7, .v8, .v9, .v10, .v11}
/-- Definitional expansion of `v12B2`. -/
theorem v12B2_def : v12B2 = ({.v0, .v1, .v6, .v7, .v8, .v9, .v10, .v11} : Set V12) := by rfl
/-- Membership in `v12B1`. -/
@[simp, grind =] theorem mem_v12B1_iff (x : V12) : x ∈ v12B1 ↔ v12InB1 x = true := by
  cases x <;> simp [v12B1, v12InB1]
/-- Membership in `v12B2`. -/
@[simp, grind =] theorem mem_v12B2_iff (x : V12) : x ∈ v12B2 ↔ v12InB2 x = true := by
  cases x <;> simp [v12B2, v12InB2]
/-- The intersection `v12B1 ∩ v12B2` is `{0, 1, 6, 7}`. -/
theorem v12B1_inter_v12B2 : v12B1 ∩ v12B2 = ({.v0, .v1, .v6, .v7} : Set V12) := by
  ext x; cases x <;> simp [v12InB1, v12InB2]
/-- The `8`-element family `Π°` of Boolean components of `V₁₂` (`eq:p12`). -/
def v12Components : Set (Set V12) :=
  { ({.v0, .v1} : Set V12), {.v0, .v6, .v7, .v1}, {.v0, .v4, .v5, .v1}, {.v0, .v2, .v3, .v1},
    {.v0, .v8, .v9, .v1}, {.v0, .v10, .v11, .v1}, v12B1, v12B2 }
/-- `v12B1` belongs to `v12Components`. -/
theorem v12B1_mem_v12Components : v12B1 ∈ v12Components := by simp [v12Components]
/-- `v12B2` belongs to `v12Components`. -/
theorem v12B2_mem_v12Components : v12B2 ∈ v12Components := by simp [v12Components]
/-- Boolean membership predicate for the `8` indexed components of `v12Components`. -/
@[expose] def v12CompMemBool : Fin 8 → V12 → Bool
  | 0 => fun | .v0 | .v1 => true | _ => false
  | 1 => fun | .v0 | .v6 | .v7 | .v1 => true | _ => false
  | 2 => fun | .v0 | .v4 | .v5 | .v1 => true | _ => false
  | 3 => fun | .v0 | .v2 | .v3 | .v1 => true | _ => false
  | 4 => fun | .v0 | .v8 | .v9 | .v1 => true | _ => false
  | 5 => fun | .v0 | .v10 | .v11 | .v1 => true | _ => false
  | 6 => v12InB1 | 7 => v12InB2
/-- The `k`-th Boolean component of `V12` as a set. -/
def v12CompSet (k : Fin 8) : Set V12 := {x : V12 | v12CompMemBool k x = true}
/-- Membership in `v12CompSet k`. -/
@[simp, grind =] theorem mem_v12CompSet_iff (k : Fin 8) (x : V12) :
    x ∈ v12CompSet k ↔ v12CompMemBool k x = true := Iff.rfl
/-- Explicit table of all eight components `v12CompSet 0` through `v12CompSet 7`. -/
theorem v12CompSet_eq_table :
    v12CompSet 0 = {.v0, .v1} ∧ v12CompSet 1 = {.v0, .v6, .v7, .v1} ∧
    v12CompSet 2 = {.v0, .v4, .v5, .v1} ∧ v12CompSet 3 = {.v0, .v2, .v3, .v1} ∧
    v12CompSet 4 = {.v0, .v8, .v9, .v1} ∧ v12CompSet 5 = {.v0, .v10, .v11, .v1} ∧
    v12CompSet 6 = v12B1 ∧ v12CompSet 7 = v12B2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext x; cases x <;> simp [v12CompSet, v12CompMemBool, v12B1, v12B2, v12InB1, v12InB2])
/-- A set `B : Set V12` belongs to `v12Components` iff `B = v12CompSet k` for some `k : Fin 8`. -/
theorem mem_v12Components_iff_exists_tag (B : Set V12) :
    B ∈ v12Components ↔ ∃ k : Fin 8, v12CompSet k = B := by
  refine ⟨fun hB ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ ?_⟩
  · rcases v12CompSet_eq_table with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, h0⟩, ⟨1, h1⟩, ⟨2, h2⟩, ⟨3, h3⟩, ⟨4, h4⟩, ⟨5, h5⟩, ⟨6, h6⟩, ⟨7, h7⟩]
  · fin_cases k <;> simp [v12Components, v12CompSet_eq_table]
private theorem compMem_closed_laws :
    ∀ k : Fin 8, v12CompMemBool k .v0 = true ∧ v12CompMemBool k .v1 = true ∧
      (∀ x, v12CompMemBool k x = true → v12CompMemBool k (v12Compl x) = true) ∧
      (∀ x y, v12CompMemBool k x = true → v12CompMemBool k y = true →
        v12CompMemBool k (v12Sup x y) = true ∧ v12CompMemBool k (v12Inf x y) = true) ∧
      (∀ x y z, v12CompMemBool k x = true → v12CompMemBool k y = true →
        v12CompMemBool k z = true →
        v12LeBool (v12Inf (v12Sup x y) (v12Sup x z)) (v12Sup x (v12Inf y z)) = true) ∧
      (∀ x, v12CompMemBool k x = true →
        v12Inf x (v12Compl x) = .v0 ∧ v12Sup x (v12Compl x) = .v1) := by decide

/-- Closure and Boolean axioms for every component `B ∈ v12Components`. -/
theorem v12_closed_of_mem_components {B : Set V12} (hB : B ∈ v12Components) :
    ((.v0 : V12) ∈ B ∧ (.v1 : V12) ∈ B ∧ (∀ x ∈ B, v12Compl x ∈ B) ∧
      (∀ x ∈ B, ∀ y ∈ B, v12Sup x y ∈ B) ∧ (∀ x ∈ B, ∀ y ∈ B, v12Inf x y ∈ B)) ∧
      (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, v12LeBool (v12Inf (v12Sup x y) (v12Sup x z))
        (v12Sup x (v12Inf y z)) = true) ∧
      (∀ x ∈ B, v12Inf x (v12Compl x) = .v0) ∧ (∀ x ∈ B, v12Sup x (v12Compl x) = .v1) := by
  obtain ⟨k, rfl⟩ := (mem_v12Components_iff_exists_tag B).mp hB; have h := compMem_closed_laws k
  exact ⟨⟨h.1, h.2.1, h.2.2.1, fun x hx y hy ↦ (h.2.2.2.1 x y hx hy).1,
      fun x hx y hy ↦ (h.2.2.2.1 x y hx hy).2⟩, fun x hx y hy z hz ↦ h.2.2.2.2.1 x y z hx hy hz,
    fun x hx ↦ (h.2.2.2.2.2 x hx).1, fun x hx ↦ (h.2.2.2.2.2 x hx).2⟩

/-- Local `BooleanAlgebra` structure on each component `B ∈ v12Components`. -/
@[expose, instance_reducible]
def v12BoolAlg (B : Set V12) (hB : B ∈ v12Components) : BooleanAlgebra B :=
  let h := v12_closed_of_mem_components hB
  { le := fun x y ↦ x.1 ≤ y.1, lt := fun x y ↦ x.1 ≤ y.1 ∧ ¬ y.1 ≤ x.1
    lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl, le_refl := fun _ ↦ le_rfl
    le_trans := fun _ _ _ h1 h2 ↦ h1.trans h2
    le_antisymm := fun _ _ h1 h2 ↦ Subtype.ext (le_antisymm h1 h2)
    sup := fun x y ↦ ⟨v12Sup x.1 y.1, h.1.2.2.2.1 x.1 x.2 y.1 y.2⟩
    le_sup_left := fun x y ↦ le_sup_left (a := x.1) (b := y.1)
    le_sup_right := fun x y ↦ le_sup_right (a := x.1) (b := y.1), sup_le := fun _ _ _ ↦ sup_le
    inf := fun x y ↦ ⟨v12Inf x.1 y.1, h.1.2.2.2.2 x.1 x.2 y.1 y.2⟩
    inf_le_left := fun x y ↦ inf_le_left (a := x.1) (b := y.1)
    inf_le_right := fun x y ↦ inf_le_right (a := x.1) (b := y.1), le_inf := fun _ _ _ ↦ le_inf
    le_sup_inf := fun x y z ↦ h.2.1 x.1 x.2 y.1 y.2 z.1 z.2
    top := ⟨.v1, h.1.2.1⟩, le_top := fun x ↦ le_top (a := x.1)
    bot := ⟨.v0, h.1.1⟩, bot_le := fun x ↦ bot_le (a := x.1)
    compl := fun x ↦ ⟨v12Compl x.1, h.1.2.2.1 x.1 x.2⟩
    sdiff := fun x y ↦ ⟨v12Inf x.1 (v12Compl y.1), h.1.2.2.2.2 _ x.2 _ (h.1.2.2.1 _ y.2)⟩
    himp := fun x y ↦ ⟨v12Sup y.1 (v12Compl x.1), h.1.2.2.2.1 _ y.2 _ (h.1.2.2.1 _ x.2)⟩
    inf_compl_le_bot := fun x ↦ (h.2.2.1 x.1 x.2).le, sdiff_eq := fun _ _ ↦ rfl
    top_le_sup_compl := fun x ↦ (h.2.2.2 x.1 x.2).ge, himp_eq := fun _ _ ↦ rfl }

/-- Binary intersection closure for `v12Components`. -/
theorem v12_comp_inter (B₁ B₂ : Set V12) (h₁ : B₁ ∈ v12Components)
    (h₂ : B₂ ∈ v12Components) : B₁ ∩ B₂ ∈ v12Components := by
  obtain ⟨k₁, rfl⟩ := (mem_v12Components_iff_exists_tag B₁).mp h₁
  obtain ⟨k₂, rfl⟩ := (mem_v12Components_iff_exists_tag B₂).mp h₂
  obtain ⟨k, hk⟩ := (by decide : ∀ i j : Fin 8, ∃ k : Fin 8,
    ∀ x : V12, (v12CompMemBool i x && v12CompMemBool j x) = v12CompMemBool k x) k₁ k₂
  have heq : v12CompSet k₁ ∩ v12CompSet k₂ = v12CompSet k := by
    ext x
    simp only [Set.mem_inter_iff, mem_v12CompSet_iff, ← Bool.and_eq_true, hk]
  exact heq ▸ (mem_v12Components_iff_exists_tag (v12CompSet k)).mpr ⟨k, rfl⟩

/-- Pairwise compatible subsets of `V12` lie in a single component of `v12Components`. -/
theorem v12_exists_comp_of_pw {s : Finset V12}
    (hs : ∀ x ∈ s, ∀ y ∈ s, ∃ B ∈ v12Components, x ∈ B ∧ y ∈ B) :
    ∃ B ∈ v12Components, (s : Set V12) ⊆ B := by
  by_cases h1 : ∃ x ∈ s, v12InB1 x = true ∧ v12InB2 x = false
  · refine ⟨v12B1, v12B1_mem_v12Components, fun y hy ↦ ?_⟩
    obtain ⟨x, hxs, _, hx2⟩ := h1; obtain ⟨B, hB, hxB, hyB⟩ := hs x hxs y hy
    obtain ⟨k, rfl⟩ := (mem_v12Components_iff_exists_tag B).mp hB
    exact (mem_v12B1_iff y).mpr ((by decide : ∀ k : Fin 8, ∀ x y : V12,
      v12CompMemBool k x = true → v12CompMemBool k y = true →
      v12InB2 x = false → v12InB1 y = true) k x y hxB hyB hx2)
  · refine ⟨v12B2, v12B2_mem_v12Components, fun y hy ↦ (mem_v12B2_iff y).mpr ?_⟩
    by_contra hy2
    exact h1 ⟨y, hy, by cases y <;> simp_all [v12InB1, v12InB2], Bool.eq_false_iff.mpr hy2⟩

/-- Comparable elements of `V12` lie in a common component of `v12Components`. -/
theorem v12_comp_of_le {x y : V12} (hxy : x ≤ y) : ∃ B ∈ v12Components, x ∈ B ∧ y ∈ B := by
  rcases (by decide : ∀ x y : V12, v12LeBool x y = true →
      (v12InB1 x = true ∧ v12InB1 y = true) ∨ (v12InB2 x = true ∧ v12InB2 y = true)) x y hxy
    with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact ⟨v12B1, v12B1_mem_v12Components, (mem_v12B1_iff x).mpr hx, (mem_v12B1_iff y).mpr hy⟩
  · exact ⟨v12B2, v12B2_mem_v12Components, (mem_v12B2_iff x).mpr hx, (mem_v12B2_iff y).mpr hy⟩

/-- Every element of `V12` lies in a component of `v12Components`. -/
theorem v12_mem_component (x : V12) : ∃ B ∈ v12Components, x ∈ B := by
  by_cases hx : v12InB1 x = true
  · exact ⟨v12B1, v12B1_mem_v12Components, (mem_v12B1_iff x).mpr hx⟩
  · exact ⟨v12B2, v12B2_mem_v12Components,
      (mem_v12B2_iff x).mpr (by cases x <;> simp_all [v12InB1, v12InB2])⟩

/-- Canonical `PartialBooleanAlgebra V12` instance with component family `v12Components`. -/
@[instance_reducible]
scoped instance instPartialBooleanAlgebraV12 : PartialBooleanAlgebra V12 :=
  PartialBooleanAlgebra.ofOrderComponents Compl.compl v12Components v12BoolAlg v12_mem_component
    (fun hB ↦ (v12_closed_of_mem_components hB).1.1)
    (fun hB ↦ (v12_closed_of_mem_components hB).1.2.1)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h1 h2 ↦ v12_comp_inter _ _ h1 h2)
    (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
    (fun hs ↦ v12_exists_comp_of_pw hs) (fun hxy ↦ v12_comp_of_le hxy)

/-- Named partial Boolean algebra structure `v12PBA` on `V12`. -/
@[expose, instance_reducible] def v12PBA : PartialBooleanAlgebra V12 :=
  instPartialBooleanAlgebraV12
instance instDecidableLeV12 : DecidableRel (fun x y : V12 ↦ x ≤ y) :=
  fun x y ↦ inferInstanceAs (Decidable (v12LeBool x y = true))
/-- Boolean decidability of `x ≤ y` on `V12`. -/
@[simp, grind =] theorem v12_le_iff (x y : V12) : x ≤ y ↔ v12LeBool x y = true := Iff.rfl
/-- Characterization of `⊤` on `V12`. -/
@[simp, grind =] theorem v12_top_eq : (⊤ : V12) = .v1 := rfl
/-- Characterization of `⊥` on `V12`. -/
@[simp, grind =] theorem v12_bot_eq : (⊥ : V12) = .v0 := rfl
/-- Characterization of `ᶜ` on `V12`. -/
@[simp, grind =] theorem v12_compl_eq (x : V12) : xᶜ = v12Compl x := rfl
/-- Characterization of `⊔` on `V12`. -/
@[simp, grind =] theorem v12_sup_eq (x y : V12) : x ⊔ y = v12Sup x y := rfl
/-- Characterization of `⊓` on `V12`. -/
@[simp, grind =] theorem v12_inf_eq (x y : V12) : x ⊓ y = v12Inf x y := rfl
/-- Local component join in any `B ∈ components` agrees with ambient join on `V12`. -/
theorem v12_coe_component_sup {B : Set V12} (hB : B ∈ (components : Set (Set V12))) (x y : B) :
    ((let _ := boolAlg B hB; x ⊔ y : B) : V12) = x.1 ⊔ y.1 := rfl
/-- Local component meet in any `B ∈ components` agrees with ambient meet on `V12`. -/
theorem v12_coe_component_inf {B : Set V12} (hB : B ∈ (components : Set (Set V12))) (x y : B) :
    ((let _ := boolAlg B hB; x ⊓ y : B) : V12) = x.1 ⊓ y.1 := rfl
/-- Compatible join `h.sup` on `V12` agrees with ambient `x ⊔ y`. -/
theorem v12_compatible_sup_eq {x y : V12} (h : Compatible x y) : h.sup = x ⊔ y := by
  obtain ⟨B, hB, hx, hy⟩ := compatible_iff.mp h
  rw [h.sup_eq_component_sup hB hx hy, v12_coe_component_sup hB]
/-- Compatible meet `h.inf` on `V12` agrees with ambient `x ⊓ y`. -/
theorem v12_compatible_inf_eq {x y : V12} (h : Compatible x y) : h.inf = x ⊓ y := by
  obtain ⟨B, hB, hx, hy⟩ := compatible_iff.mp h
  rw [h.inf_eq_component_inf hB hx hy, v12_coe_component_inf hB]
/-- `v12B1` belongs to `components`. -/
theorem v12B1_mem_components : v12B1 ∈ (components : Set (Set V12)) := v12B1_mem_v12Components
/-- `v12B2` belongs to `components`. -/
theorem v12B2_mem_components : v12B2 ∈ (components : Set (Set V12)) := v12B2_mem_v12Components
private theorem comp_maximal_decide :
    (∀ k : Fin 8, (∀ x, v12CompMemBool k x = true → v12InB1 x = true) ∨
      (∀ x, v12CompMemBool k x = true → v12InB2 x = true)) ∧
    (∀ k : Fin 8, (∀ x, v12InB1 x = true → v12CompMemBool k x = true) → k = 6) ∧
    (∀ k : Fin 8, (∀ x, v12InB2 x = true → v12CompMemBool k x = true) → k = 7) := by decide

/-- Every component of `V12` is contained in either `v12B1` or `v12B2`, and `v12B1`, `v12B2`
are the two maximal components (`prop:v12-pba`). -/
theorem v12_maximal_components :
    (∀ B ∈ (components : Set (Set V12)), B ⊆ v12B1 ∨ B ⊆ v12B2) ∧
      (∀ B ∈ (components : Set (Set V12)), v12B1 ⊆ B → B = v12B1) ∧
      (∀ B ∈ (components : Set (Set V12)), v12B2 ⊆ B → B = v12B2) := by
  refine ⟨fun B hB ↦ ?_, fun B hB hsub ↦ ?_, fun B hB hsub ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := (mem_v12Components_iff_exists_tag B).mp hB
    rcases comp_maximal_decide.1 k with h | h
    exacts [Or.inl fun x hx ↦ (mem_v12B1_iff x).mpr (h x hx),
      Or.inr fun x hx ↦ (mem_v12B2_iff x).mpr (h x hx)]
  · obtain ⟨k, rfl⟩ := (mem_v12Components_iff_exists_tag B).mp hB
    rw [comp_maximal_decide.2.1 k fun x hx ↦ hsub ((mem_v12B1_iff x).mpr hx)]
    exact v12CompSet_eq_table.2.2.2.2.2.2.1
  · obtain ⟨k, rfl⟩ := (mem_v12Components_iff_exists_tag B).mp hB
    rw [comp_maximal_decide.2.2 k fun x hx ↦ hsub ((mem_v12B2_iff x).mpr hx)]
    exact v12CompSet_eq_table.2.2.2.2.2.2.2
/-- Two vertices of `V12` are compatible iff both lie in `v12B1` or both lie in `v12B2`. -/
theorem v12_compatible_iff (x y : V12) :
    Compatible x y ↔ (x ∈ v12B1 ∧ y ∈ v12B1) ∨ (x ∈ v12B2 ∧ y ∈ v12B2) := by
  rw [compatible_iff]; refine ⟨fun ⟨B, hB, hx, hy⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases v12_maximal_components.1 B hB with hsub | hsub <;> [left; right] <;>
      exact ⟨hsub hx, hsub hy⟩
  · rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    exacts [⟨v12B1, v12B1_mem_components, hx, hy⟩, ⟨v12B2, v12B2_mem_components, hx, hy⟩]
/-- Two vertices of `V12` are incompatible iff one lies in `{2,3,4,5}` and the other in
`{8,9,10,11}`. -/
theorem v12_not_compatible_iff (x y : V12) :
    ¬ Compatible x y ↔
      (x ∈ ({.v2, .v3, .v4, .v5} : Set V12) ∧ y ∈ ({.v8, .v9, .v10, .v11} : Set V12)) ∨
      (y ∈ ({.v2, .v3, .v4, .v5} : Set V12) ∧ x ∈ ({.v8, .v9, .v10, .v11} : Set V12)) := by
  rw [v12_compatible_iff]; cases x <;> cases y <;> simp [v12InB1, v12InB2]
/-- Boolean orthogonality relation on `V12`. -/
@[expose] def v12OrthBool (x y : V12) : Bool := v12LeBool x (v12Compl y)
/-- Decidable characterization of `Orthogonal x y` on `V12`. -/
@[simp, grind =] theorem v12_orthogonal_iff (x y : V12) :
    Orthogonal x y ↔ v12OrthBool x y = true := orthogonal_iff
/-- The global lattice `V12` is orthocomplemented but not distributive. -/
theorem v12_not_distributive :
    (∀ x : V12, x ⊓ xᶜ = ⊥ ∧ x ⊔ xᶜ = ⊤ ∧ xᶜᶜ = x) ∧
    (V12.v5 ⊓ (V12.v11 ⊔ V12.v9)) ≠ ((V12.v5 ⊓ V12.v11) ⊔ (V12.v5 ⊓ V12.v9)) :=
  ⟨fun x ↦ by cases x <;> decide, by decide⟩
private def isAtomV12Bool : V12 → Bool | .v3 | .v5 | .v7 | .v9 | .v11 => true | _ => false
private theorem isAtom_iff_bool (x : V12) : IsAtom x ↔ isAtomV12Bool x = true := by
  rw [isAtom_iff_le_of_ge]; simp only [v12_bot_eq, v12_le_iff]
  exact ((by decide : ∀ x : V12,
    (x ≠ .v0 ∧ ∀ b : V12, b ≠ .v0 → v12LeBool b x = true → v12LeBool x b = true) ↔
      isAtomV12Bool x = true) x)
/-- The five atoms of `V12` are precisely `3, 5, 7, 9, 11`. -/
theorem v12_isAtom_iff (x : V12) :
    IsAtom x ↔ x ∈ ({.v3, .v5, .v7, .v9, .v11} : Set V12) := by
  rw [isAtom_iff_bool]; cases x <;> simp [isAtomV12Bool]
/-- Boolean membership in the first frame `ℰ₁ = {5, 7, 3}`. -/
@[expose] def v12InE1 : V12 → Bool | .v5 | .v7 | .v3 => true | _ => false
/-- Boolean membership in the second frame `ℰ₂ = {11, 7, 9}`. -/
@[expose] def v12InE2 : V12 → Bool | .v11 | .v7 | .v9 => true | _ => false
/-- First frame `ℰ₁ = {5, 7, 3}` of `V12`. -/
def v12E1 : Set V12 := {.v5, .v7, .v3}
/-- Definitional expansion of `v12E1`. -/
theorem v12E1_def : v12E1 = ({.v5, .v7, .v3} : Set V12) := by rfl
/-- Second frame `ℰ₂ = {11, 7, 9}` of `V12`. -/
def v12E2 : Set V12 := {.v11, .v7, .v9}
/-- Definitional expansion of `v12E2`. -/
theorem v12E2_def : v12E2 = ({.v11, .v7, .v9} : Set V12) := by rfl
/-- Membership in `v12E1`. -/
@[simp, grind =] theorem mem_v12E1_iff (x : V12) : x ∈ v12E1 ↔ v12InE1 x = true := by
  cases x <;> simp [v12E1, v12InE1]
/-- Membership in `v12E2`. -/
@[simp, grind =] theorem mem_v12E2_iff (x : V12) : x ∈ v12E2 ↔ v12InE2 x = true := by
  cases x <;> simp [v12E2, v12InE2]

private def atomMaskMem (b3 b5 b7 b9 b11 : Bool) : V12 → Bool
  | .v3 => b3 | .v5 => b5 | .v7 => b7 | .v9 => b9 | .v11 => b11 | _ => false
private def isV12FrameBool (b3 b5 b7 b9 b11 : Bool) : Bool :=
  let m := atomMaskMem b3 b5 b7 b9 b11
  (allV12List.all fun x ↦ allV12List.all fun y ↦
    !(m x && m y && decide (x ≠ y)) || v12OrthBool x y) &&
  (allV12List.all fun a ↦
    !(isAtomV12Bool a) || m a || allV12List.any fun x ↦ m x && !(v12OrthBool a x))
private theorem isV12FrameBool_eq :
    (∀ b3 b5 b7 b9 b11 : Bool, isV12FrameBool b3 b5 b7 b9 b11 = true ↔
      (b3 = true ∧ b5 = true ∧ b7 = true ∧ b9 = false ∧ b11 = false) ∨
      (b3 = false ∧ b5 = false ∧ b7 = true ∧ b9 = true ∧ b11 = true)) ∧
    (∀ x y : V12, v12InE1 x = true → v12InE1 y = true → x ≠ y → v12OrthBool x y = true) ∧
    (∀ x y : V12, v12InE2 x = true → v12InE2 y = true → x ≠ y → v12OrthBool x y = true) ∧
    (∀ a : V12, isAtomV12Bool a = true → v12InE1 a = false →
      (allV12List.any fun x ↦ v12InE1 x && !(v12OrthBool a x)) = true) ∧
    (∀ a : V12, isAtomV12Bool a = true → v12InE2 a = false →
      (allV12List.any fun x ↦ v12InE2 x && !(v12OrthBool a x)) = true) :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩
private theorem v12E_isFrame_of_decide {E : Set V12} {inE : V12 → Bool}
    (hmem : ∀ x, x ∈ E ↔ inE x = true)
    (horth : ∀ x y : V12, inE x = true → inE y = true → x ≠ y → v12OrthBool x y = true)
    (hmax : ∀ a : V12, isAtomV12Bool a = true → inE a = false →
      (allV12List.any fun x ↦ inE x && !(v12OrthBool a x)) = true)
    (hat : ∀ x : V12, inE x = true → isAtomV12Bool x = true) : IsFrame V12 E := by
  refine isFrame_iff_not_exists_atom.mpr ⟨fun x hx ↦ (isAtom_iff_bool x).mpr
      (hat x ((hmem x).mp hx)),
    fun x hx y hy hne ↦ (v12_orthogonal_iff x y).mpr
      (horth x y ((hmem x).mp hx) ((hmem y).mp hy) hne), ?_⟩
  rintro ⟨a, ha, hna, haorth⟩
  obtain ⟨x, _, hx⟩ := List.any_eq_true.mp (hmax a ((isAtom_iff_bool a).mp ha)
    (Bool.eq_false_iff.mpr fun h ↦ hna ((hmem a).mpr h)))
  have hxb := (Bool.and_eq_true _ _).mp hx
  have hor := (v12_orthogonal_iff a x).mp (haorth x ((hmem x).mpr hxb.1))
  simp [hor] at hxb

/-- `V12` has exactly two frames: `v12E1 = {5, 7, 3}` and `v12E2 = {11, 7, 9}`. -/
theorem v12_isFrame_iff (E : Set V12) : IsFrame V12 E ↔ E = v12E1 ∨ E = v12E2 := by
  classical
  constructor
  · intro hF
    obtain ⟨ha, ho, hmax⟩ := isFrame_iff_not_exists_atom.mp hF
    let b3 := decide (.v3 ∈ E); let b5 := decide (.v5 ∈ E); let b7 := decide (.v7 ∈ E)
    let b9 := decide (.v9 ∈ E); let b11 := decide (.v11 ∈ E)
    have hmem (x : V12) : atomMaskMem b3 b5 b7 b9 b11 x = true ↔ x ∈ E := by
      cases x with
      | v3 | v5 | v7 | v9 | v11 => simp [b3, b5, b7, b9, b11, atomMaskMem]
      | _ => exact ⟨fun h ↦ by simp [atomMaskMem] at h, fun hx ↦ by
          have := (isAtom_iff_bool _).mp (ha _ hx); simp [isAtomV12Bool] at this⟩
    have hfb : isV12FrameBool b3 b5 b7 b9 b11 = true := by
      simp only [isV12FrameBool, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', List.any_eq_true]
      refine ⟨fun x _ y _ ↦ ?_, fun a _ ↦ ?_⟩
      · by_cases h1 : atomMaskMem b3 b5 b7 b9 b11 x = true <;>
          by_cases h2 : atomMaskMem b3 b5 b7 b9 b11 y = true <;> by_cases hne : x ≠ y
        · exact Or.inr
            ((v12_orthogonal_iff x y).mp (ho ((hmem x).mp h1) ((hmem y).mp h2) hne))
        all_goals simp [h1, h2, hne]
      · by_cases haAt : isAtomV12Bool a = true
        · by_cases haE : atomMaskMem b3 b5 b7 b9 b11 a = true
          · exact Or.inl (Or.inr haE)
          · have hex : ∃ x ∈ E, ¬ Orthogonal a x := by
              by_contra hno; push Not at hno
              exact hmax ⟨a, (isAtom_iff_bool a).mpr haAt,
                fun h ↦ haE ((hmem a).mpr h), hno⟩
            obtain ⟨x, hxE, hnx⟩ := hex
            exact Or.inr ⟨x, mem_allV12List x, (hmem x).mpr hxE,
              Bool.eq_false_iff.mpr fun ho' ↦ hnx ((v12_orthogonal_iff a x).mpr ho')⟩
        · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr haAt))
    rcases (isV12FrameBool_eq.1 b3 b5 b7 b9 b11).mp hfb with h | h <;> [left; right] <;>
      · ext x; rw [← hmem x]; rcases h with ⟨h3, h5, h7, h9, h11⟩
        cases x <;> simp [atomMaskMem, v12E1, v12E2, h3, h5, h7, h9, h11]
  · rintro (rfl | rfl)
    exacts [v12E_isFrame_of_decide mem_v12E1_iff isV12FrameBool_eq.2.1
        isV12FrameBool_eq.2.2.2.1 (by decide),
      v12E_isFrame_of_decide mem_v12E2_iff isV12FrameBool_eq.2.2.1
        isV12FrameBool_eq.2.2.2.2 (by decide)]

private def compAtomBool (k : Fin 8) (a : V12) : Bool :=
  v12CompMemBool k a && decide (a ≠ .v0) &&
    allV12List.all fun b ↦
      !(v12CompMemBool k b && decide (b ≠ .v0) && v12LeBool b a) || v12LeBool a b
private theorem compAtomBool_B12 :
    (allV12List.all fun a ↦
      decide (compAtomBool 6 a = v12InE1 a) && decide (compAtomBool 7 a = v12InE2 a)) = true :=
  by decide
private theorem isComponentAtom_iff_bool {k : Fin 8}
    (hk : v12CompSet k ∈ (components : Set (Set V12))) (a : V12) :
    (∃ ha : a ∈ v12CompSet k, IsComponentAtom V12 (v12CompSet k) hk ⟨a, ha⟩) ↔
      compAtomBool k a = true := by
  let _ := boolAlg (v12CompSet k) hk
  have hk0 : ((⊥ : v12CompSet k) : V12) = .v0 := coe_bot hk
  have hle (x y : v12CompSet k) : x ≤ y ↔ v12LeBool x.1 y.1 = true := coe_le_coe hk
  constructor
  · rintro ⟨ha, hat⟩; change IsAtom (⟨a, ha⟩ : v12CompSet k) at hat
    rw [isAtom_iff_le_of_ge] at hat
    simp only [compAtomBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨⟨ha, fun h0 ↦ hat.1 (Subtype.ext (h0.trans hk0.symm))⟩, fun b _ ↦ ?_⟩
    by_cases hc : v12CompMemBool k b = true ∧ b ≠ .v0 ∧ v12LeBool b a = true
    · exact Or.inr ((hle ⟨a, ha⟩ ⟨b, hc.1⟩).mp (hat.2 ⟨b, hc.1⟩
        (fun heq ↦ hc.2.1 (by simpa [hk0] using congrArg Subtype.val heq))
        ((hle ⟨b, hc.1⟩ ⟨a, ha⟩).mpr hc.2.2)))
    · exact Or.inl (Bool.eq_false_iff.mpr fun h ↦ hc (by
        simp only [Bool.and_eq_true, decide_eq_true_eq, ne_eq] at h; exact ⟨h.1.1, h.1.2, h.2⟩))
  · intro ha
    simp only [compAtomBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true'] at ha
    refine ⟨ha.1.1, isAtom_iff_le_of_ge.mpr ⟨fun heq ↦ ha.1.2 ?_, fun b hb hba ↦ ?_⟩⟩
    · simpa [hk0] using congrArg Subtype.val heq
    · have hb0 : b.1 ≠ .v0 := fun h0 ↦ hb (Subtype.ext (h0.trans hk0.symm))
      exact (hle _ _).mpr ((ha.2 b.1 (mem_allV12List b.1)).resolve_left
        (by simp [show v12CompMemBool k b.1 = true from b.2, hb0, (hle _ _).mp hba]))
private theorem isComponentAtom_eq_of_tag {k : Fin 8} {B : Set V12}
    (hk : v12CompSet k = B) (hB : B ∈ (components : Set (Set V12))) (a : V12) :
    (∃ ha : a ∈ B, IsComponentAtom V12 B hB ⟨a, ha⟩) ↔ compAtomBool k a = true := by
  subst hk; exact isComponentAtom_iff_bool hB a

/-- The Boolean atoms of `v12B1` and `v12B2` are `v12E1` and `v12E2`, respectively. -/
theorem v12_componentAtoms_B1_B2 :
    ComponentAtoms V12 v12B1 v12B1_mem_components = v12E1 ∧
    ComponentAtoms V12 v12B2 v12B2_mem_components = v12E2 := by
  have hall := List.all_eq_true.mp compAtomBool_B12; refine ⟨?_, ?_⟩ <;> ext a
  · rw [mem_componentAtoms_iff, isComponentAtom_eq_of_tag v12CompSet_eq_table.2.2.2.2.2.2.1,
      decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp (hall a (mem_allV12List a))).1,
      mem_v12E1_iff]
  · rw [mem_componentAtoms_iff, isComponentAtom_eq_of_tag v12CompSet_eq_table.2.2.2.2.2.2.2,
      decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp (hall a (mem_allV12List a))).2,
      mem_v12E2_iff]

private theorem v12_three_dim_decide :
    (∀ x : V12, x ≠ .v0 → ∃ a : V12, isAtomV12Bool a = true ∧ v12LeBool a x = true) ∧
    (∀ k : Fin 8, (v12CompMemBool k .v5 = true ∧ v12CompMemBool k .v7 = true) → k = 6) ∧
    (∀ k : Fin 8, (v12CompMemBool k .v11 = true ∧ v12CompMemBool k .v7 = true) → k = 7) := by
  decide

/-- `V12` is an atomic partial Boolean algebra. -/
theorem v12_isAtomicPBA : IsAtomicPBA V12 :=
  (isAtomicPBA_iff V12).mpr fun x hx ↦ by
    obtain ⟨a, ha, hax⟩ := v12_three_dim_decide.1 x hx
    exact ⟨a, (isAtom_iff_bool a).mpr ha, hax⟩

/-- `V12` is a `3`-dimensional partial Boolean algebra (`sec:finite-pba` Ex. 1). -/
theorem v12_isNDimPBA : IsNDimPBA V12 3 where
  atomic := v12_isAtomicPBA
  subset_frame S hSa hSp := by
    by_cases hS : ∃ a ∈ S, a = .v3 ∨ a = .v5
    · obtain ⟨a, haS, ha⟩ := hS
      refine ⟨v12E1, (v12_isFrame_iff v12E1).mpr (Or.inl rfl), fun x hx ↦ ?_⟩
      rcases (v12_isAtom_iff x).mp (hSa x hx) with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      all_goals rcases ha with rfl | rfl <;>
        exact absurd ((v12_orthogonal_iff _ _).mp (hSp hx haS (by decide))) (by decide)
    · refine ⟨v12E2, (v12_isFrame_iff v12E2).mpr (Or.inr rfl), fun x hx ↦ ?_⟩
      rcases (v12_isAtom_iff x).mp (hSa x hx) with rfl | rfl | rfl | rfl | rfl
      exacts [False.elim (hS ⟨.v3, hx, Or.inl rfl⟩), False.elim (hS ⟨.v5, hx, Or.inr rfl⟩),
        Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl]
  frame_ncard E hE := by
    rcases (v12_isFrame_iff E).mp hE with rfl | rfl <;>
      exact ⟨Set.toFinite _, by simp [v12E1, v12E2, Set.ncard_insert_of_notMem]⟩
  exists_unique_component E hE := by
    rcases (v12_isFrame_iff E).mp hE with rfl | rfl
    · refine ⟨v12B1, ⟨isMaximalComponent_iff.mpr
          ⟨v12B1_mem_components, v12_maximal_components.2.1⟩,
        v12B1_mem_components, v12_componentAtoms_B1_B2.1⟩, fun B ⟨_, hB, hat⟩ ↦ ?_⟩
      obtain ⟨k, rfl⟩ := (mem_v12Components_iff_exists_tag B).mp hB
      have h5 : v12CompMemBool k .v5 = true :=
        (mem_componentAtoms_iff.mp (hat.ge (by simp [v12E1]))).1
      have h7 : v12CompMemBool k .v7 = true :=
        (mem_componentAtoms_iff.mp (hat.ge (by simp [v12E1]))).1
      rw [v12_three_dim_decide.2.1 k ⟨h5, h7⟩]; exact v12CompSet_eq_table.2.2.2.2.2.2.1
    · refine ⟨v12B2, ⟨isMaximalComponent_iff.mpr
          ⟨v12B2_mem_components, v12_maximal_components.2.2⟩,
        v12B2_mem_components, v12_componentAtoms_B1_B2.2⟩, fun B ⟨_, hB, hat⟩ ↦ ?_⟩
      obtain ⟨k, rfl⟩ := (mem_v12Components_iff_exists_tag B).mp hB
      have h11 : v12CompMemBool k .v11 = true :=
        (mem_componentAtoms_iff.mp (hat.ge (by simp [v12E2]))).1
      have h7 : v12CompMemBool k .v7 = true :=
        (mem_componentAtoms_iff.mp (hat.ge (by simp [v12E2]))).1
      rw [v12_three_dim_decide.2.2 k ⟨h11, h7⟩]; exact v12CompSet_eq_table.2.2.2.2.2.2.2
  exists_frame_mem x := by
    obtain ⟨B, hB, hx⟩ := v12_mem_component x
    rcases v12_maximal_components.1 B hB with hsub | hsub
    · exact ⟨v12E1, (v12_isFrame_iff v12E1).mpr (Or.inl rfl), v12B1,
        isMaximalComponent_iff.mpr ⟨v12B1_mem_components, v12_maximal_components.2.1⟩,
        ⟨v12B1_mem_components, v12_componentAtoms_B1_B2.1⟩, hsub hx⟩
    · exact ⟨v12E2, (v12_isFrame_iff v12E2).mpr (Or.inr rfl), v12B2,
        isMaximalComponent_iff.mpr ⟨v12B2_mem_components, v12_maximal_components.2.2⟩,
        ⟨v12B2_mem_components, v12_componentAtoms_B1_B2.2⟩, hsub hx⟩
  component_subset_frame B hB := by
    rcases v12_maximal_components.1 B hB with hsub | hsub
    · exact ⟨v12E1, (v12_isFrame_iff v12E1).mpr (Or.inl rfl), v12B1,
        isMaximalComponent_iff.mpr ⟨v12B1_mem_components, v12_maximal_components.2.1⟩,
        ⟨v12B1_mem_components, v12_componentAtoms_B1_B2.1⟩, hsub⟩
    · exact ⟨v12E2, (v12_isFrame_iff v12E2).mpr (Or.inr rfl), v12B2,
        isMaximalComponent_iff.mpr ⟨v12B2_mem_components, v12_maximal_components.2.2⟩,
        ⟨v12B2_mem_components, v12_componentAtoms_B1_B2.2⟩, hsub⟩

/-- `V12` is a nontrivial `3`-dimensional partial Boolean algebra (`v12E1 ≠ v12E2`). -/
theorem v12_isNontrivialNDim : IsNontrivialNDim V12 3 :=
  isNontrivialNDim_iff.mpr ⟨v12_isNDimPBA, v12E1, v12E2,
    (v12_isFrame_iff v12E1).mpr (Or.inl rfl), (v12_isFrame_iff v12E2).mpr (Or.inr rfl),
    fun h ↦ by
      have h5 : V12.v5 ∈ v12E2 := h ▸ (by simp [v12E1])
      simp [v12E2] at h5⟩

/-- Three-dimensionality properties of `V12` (`def:finite-dimensional`, `sec:finite-pba` Ex. 1):
atomicity, every pairwise orthogonal set of atoms extends to a frame, every frame has cardinality
`3`, each frame has a unique maximal component whose Boolean atoms equal that frame (`v12B1` for
`v12E1` and `v12B2` for `v12E2`), every vertex belongs to one of those components, and every
component is contained in one of them. -/
theorem v12_three_dim_properties :
    (∀ x : V12, x ≠ ⊥ → ∃ a : V12, IsAtom a ∧ a ≤ x) ∧
    (∀ S : Set V12, (∀ a ∈ S, IsAtom a) → S.Pairwise Orthogonal →
      ∃ E : Set V12, IsFrame V12 E ∧ S ⊆ E) ∧
    (∀ E : Set V12, IsFrame V12 E → E.ncard = 3) ∧
    (∀ E : Set V12, IsFrame V12 E →
      ∃! B : Set V12, IsMaximalComponent V12 B ∧
        ∃ hB : B ∈ (components : Set (Set V12)), ComponentAtoms V12 B hB = E) ∧
    (∀ x : V12, ∃ E : Set V12, IsFrame V12 E ∧ ∃ B : Set V12, IsMaximalComponent V12 B ∧
      (∃ hB : B ∈ (components : Set (Set V12)), ComponentAtoms V12 B hB = E) ∧ x ∈ B) ∧
    (∀ B ∈ (components : Set (Set V12)), ∃ E : Set V12, IsFrame V12 E ∧
      ∃ M : Set V12, IsMaximalComponent V12 M ∧
        (∃ hM : M ∈ (components : Set (Set V12)), ComponentAtoms V12 M hM = E) ∧ B ⊆ M) :=
  ⟨(isAtomicPBA_iff V12).mp v12_isNDimPBA.atomic, v12_isNDimPBA.subset_frame,
    fun E hE ↦ (v12_isNDimPBA.frame_ncard E hE).2, v12_isNDimPBA.exists_unique_component,
    v12_isNDimPBA.exists_frame_mem, v12_isNDimPBA.component_subset_frame⟩

/-! ### 2. The Induced Theory `𝒯₁₂`, Clusters, Core Witnesses, and `thm:KS12` -/

/-- Canonical surjection `g₁₂ : V12 → V12 := id` matching `g(p_n) = n`. -/
@[expose] def g12 : V12 → V12 := id
/-- Pointwise evaluation of `g12`. -/
@[simp, grind =] theorem g12_apply (x : V12) : g12 x = x := rfl
/-- `g12` is surjective. -/
theorem surjective_g12 : Function.Surjective g12 := Function.surjective_id
/-- The induced theory `𝒯₁₂ := inducedTheory g12`. -/
abbrev T12 : Set (PropFormula V12) := inducedTheory g12
/-- `T12` is a consistent classical propositional theory. -/
abbrev isTheory_T12 : IsTheory T12 := isTheory_inducedTheory surjective_g12

/-- Membership in a `List V12` expressed via `List.contains`. -/
theorem v12_mem_list_iff_contains (L : List V12) (x : V12) : x ∈ L ↔ L.contains x = true := by
  simp [List.contains_eq_mem]

/-- Decide `IsCluster g12 C` from a finite list presentation `L` of `C`. -/
theorem v12_isCluster_of_list {C : Set V12} (L : List V12) (hC : ∀ x, x ∈ C ↔ x ∈ L)
    (hdec : (!L.isEmpty && L.all fun x ↦ L.all fun y ↦ !(v12OrthBool x y)) = true) :
    IsCluster g12 C := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true] at hdec
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L hdec.1
  refine isCluster_iff.mpr ⟨⟨x, (hC x).mpr hx⟩, fun p hp q hq ho ↦ ?_⟩
  have h := hdec.2 p ((hC p).mp hp) q ((hC q).mp hq)
  simp [(v12_orthogonal_iff p q).mp ho] at h

/-- Decide `clusterStar g12 C = M` from list presentations `Lc, Lm`. -/
theorem v12_clusterStar_eq_of_list {C M : Set V12} (Lc Lm : List V12)
    (hc : ∀ x, x ∈ C ↔ x ∈ Lc) (hm : ∀ x, x ∈ M ↔ x ∈ Lm)
    (hdec : (allV12List.all fun x ↦
      decide ((Lc.any fun r ↦ v12LeBool r x) = Lm.contains x)) = true) :
    clusterStar g12 C = M := by
  have h := List.all_eq_true.mp hdec
  ext x; rw [mem_clusterStar_iff, hm x, v12_mem_list_iff_contains,
    ← decide_eq_true_eq.mp (h x (mem_allV12List x)), List.any_eq_true]
  exact ⟨fun ⟨r, hr, hrx⟩ ↦ ⟨r, (hc r).mp hr, hrx⟩, fun ⟨r, hr, hrx⟩ ↦ ⟨r, (hc r).mpr hr, hrx⟩⟩

/-- Combined decidable check for `IsCluster g12 C ∧ clusterStar g12 C = M`. -/
theorem v12_isCluster_and_star_of_list (C M : Set V12) (Lc Lm : List V12)
    (hc : ∀ x, x ∈ C ↔ x ∈ Lc) (hm : ∀ x, x ∈ M ↔ x ∈ Lm)
    (hd1 : (!Lc.isEmpty && Lc.all fun x ↦ Lc.all fun y ↦ !(v12OrthBool x y)) = true)
    (hd2 : (allV12List.all fun x ↦
      decide ((Lc.any fun r ↦ v12LeBool r x) = Lm.contains x)) = true) :
    IsCluster g12 C ∧ clusterStar g12 C = M :=
  ⟨v12_isCluster_of_list Lc hc hd1, v12_clusterStar_eq_of_list Lc Lm hc hm hd2⟩

/-- Each of `{2,4,6}`, `{5,11}`, `{5,11,8}`, `{5,9,6}` is a cluster of `𝒯₁₂` (§6.2). -/
theorem v12_clusters_examples :
    IsCluster g12 {.v2, .v4, .v6} ∧ IsCluster g12 {.v5, .v11} ∧
      IsCluster g12 {.v5, .v11, .v8} ∧ IsCluster g12 {.v5, .v9, .v6} :=
  ⟨v12_isCluster_of_list [.v2, .v4, .v6] (fun _ ↦ by simp) (by decide),
   v12_isCluster_of_list [.v5, .v11] (fun _ ↦ by simp) (by decide),
   v12_isCluster_of_list [.v5, .v11, .v8] (fun _ ↦ by simp) (by decide),
   v12_isCluster_of_list [.v5, .v9, .v6] (fun _ ↦ by simp) (by decide)⟩

/-- None of `{5,6,4}`, `{5,7,3}`, `{5,11,10}`, `{0,5}` is a cluster of `𝒯₁₂` (§6.2). -/
theorem v12_nonclusters_examples :
    ¬ IsCluster g12 {.v5, .v6, .v4} ∧ ¬ IsCluster g12 {.v5, .v7, .v3} ∧
      ¬ IsCluster g12 {.v5, .v11, .v10} ∧ ¬ IsCluster g12 {.v0, .v5} :=
  ⟨fun h ↦ (isCluster_iff.mp h).2 .v5 (by simp) .v4 (by simp)
      ((v12_orthogonal_iff .v5 .v4).mpr (by decide)),
   fun h ↦ (isCluster_iff.mp h).2 .v5 (by simp) .v7 (by simp)
      ((v12_orthogonal_iff .v5 .v7).mpr (by decide)),
   fun h ↦ (isCluster_iff.mp h).2 .v11 (by simp) .v10 (by simp)
      ((v12_orthogonal_iff .v11 .v10).mpr (by decide)),
   fun h ↦ (isCluster_iff.mp h).2 .v0 (by simp) .v0 (by simp)
      ((v12_orthogonal_iff .v0 .v0).mpr (by decide))⟩

/-- Explicit `clusterStar` evaluation for `{5, 8}` (§7.1 `orand`). -/
theorem v12_clusterStar_v5_v8 :
    clusterStar g12 {.v5, .v8} = ({.v5, .v2, .v6, .v8, .v1} : Set V12) :=
  v12_clusterStar_eq_of_list [.v5, .v8] [.v5, .v2, .v6, .v8, .v1]
    (fun _ ↦ by simp) (fun _ ↦ by simp) (by decide)

/-- Section 7.1 `orand`: `{5, 8}` is a cluster whose model `{5, 2, 6, 8, 1}` witnesses that core
join differs from Lindenbaum disjunction and core meet differs from Lindenbaum conjunction. -/
theorem v12_orand_witness :
    let M : Set V12 := clusterStar g12 {.v5, .v8}
    IsCluster g12 {.v5, .v8} ∧ IsModel M T12 ∧
      (.v9 ∉ M ∧ .v11 ∉ M ∧ .v6 ∈ M ∧ V12.v9 ⊔ V12.v11 = .v6) ∧
      (Lindenbaum.mk isTheory_T12 (.or (.var .v9) (.var .v11)) <
        Lindenbaum.mk isTheory_T12 (.var .v6)) ∧
      (V12.v2 ∈ M ∧ V12.v8 ∈ M ∧ V12.v7 ∉ M ∧
        IsGLB ({V12.v2, V12.v8} : Set V12) .v7 ∧ ¬ Compatible V12.v2 V12.v8) ∧
      (Lindenbaum.mk isTheory_T12 (.var .v7) <
        Lindenbaum.mk isTheory_T12 (.var .v2) ⊓ Lindenbaum.mk isTheory_T12 (.var .v8)) := by
  have hC : IsCluster g12 {.v5, .v8} :=
    v12_isCluster_of_list [.v5, .v8] (fun _ ↦ by simp) (by decide)
  have hM := hC.isModel_clusterStar
  refine ⟨hC, hM, ?_, ?_, ?_, ?_⟩
  · rw [v12_clusterStar_v5_v8]; exact ⟨by simp, by simp, by simp, by decide⟩
  · have hle : Lindenbaum.mk isTheory_T12 (.or (.var V12.v9) (.var .v11)) ≤
        Lindenbaum.mk isTheory_T12 (.var .v6) := by
      rw [Lindenbaum.mk_or]; refine sup_le ?_ ?_ <;> exact Lindenbaum.mk_le_mk_iff.mpr
        (subset_inducedTheory g12 (mem_inducedAxioms_iff.mpr (InducedAxiom.g3 (by decide))))
    refine lt_of_le_not_ge hle fun h ↦ ?_
    have hev := hM.eval_eq_true (Lindenbaum.mk_le_mk_iff.mp h)
    rw [v12_clusterStar_v5_v8] at hev; simp at hev
  · rw [v12_clusterStar_v5_v8]
    refine ⟨by simp, by simp, by simp, ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩, ?_⟩
    · rcases hx with rfl | rfl <;> decide
    · have hx2 : x ≤ .v2 := hx (by simp); have hx8 : x ≤ .v8 := hx (by simp)
      cases x <;> revert hx2 hx8 <;> decide
    · rw [v12_not_compatible_iff]; exact Or.inl ⟨by simp, by simp⟩
  · have hle : Lindenbaum.mk isTheory_T12 (.var V12.v7) ≤
        Lindenbaum.mk isTheory_T12 (.var .v2) ⊓ Lindenbaum.mk isTheory_T12 (.var .v8) := by
      refine le_inf ?_ ?_ <;> exact Lindenbaum.mk_le_mk_iff.mpr (subset_inducedTheory g12
        (mem_inducedAxioms_iff.mpr (InducedAxiom.g3 (g := g12) (by decide))))
    refine lt_of_le_not_ge hle fun h ↦ ?_; rw [← Lindenbaum.mk_and] at h
    have hev := hM.eval_eq_true (Lindenbaum.mk_le_mk_iff.mp h)
    rw [v12_clusterStar_v5_v8] at hev; simp at hev

/-- Explicit `clusterStar` evaluation for `{5}`. -/
theorem v12_clusterStar_v5 : clusterStar g12 {.v5} = ({.v5, .v2, .v6, .v1} : Set V12) :=
  v12_clusterStar_eq_of_list [.v5] [.v5, .v2, .v6, .v1]
    (fun _ ↦ by simp) (fun _ ↦ by simp) (by decide)

/-- Section 7.2 `notneg`: orthocomplementation in the core of `𝒯₁₂` is not negation in the
Lindenbaum algebra, witnessed by `{5}* = {5, 2, 6, 1}` in which both `v8` and `v9 = v8ᶜ` are
false. -/
theorem core_compl_ne_lindenbaum_neg :
    ((@Compl.compl _ (corePBA surjective_g12).toCompl
        (Core.mk isTheory_T12 V12.v9) : Core isTheory_T12) : Lindenbaum isTheory_T12) ≠
      Lindenbaum.mk isTheory_T12 (.neg (.var V12.v9)) := by
  have hM :=
    (isCluster_singleton_of_ne_bot (by decide : V12.v5 ≠ ⊥) (g := g12)).isModel_clusterStar
  have hv8 : V12.v8 ∉ clusterStar g12 {.v5} := by rw [v12_clusterStar_v5]; simp
  have hv9 : V12.v9 ∉ clusterStar g12 {.v5} := by rw [v12_clusterStar_v5]; simp
  have hcompl : @Compl.compl _ (corePBA surjective_g12).toCompl
      (Core.mk isTheory_T12 V12.v9) = Core.mk isTheory_T12 V12.v8 := by
    rw [corePBA_compl, coreToBase_mk, show g12 .v9 = .v9 from rfl,
      show (V12.v9)ᶜ = g12 .v8 from rfl, coreToBase_symm_apply]
  intro heq
  rw [hcompl, Core.coe_mk, Lindenbaum.mk_eq_mk_iff, isTheory_T12.iff_iff_imp_and_imp] at heq
  have hev := hM.eval_eq_true heq.2; simp [hv8, hv9] at hev

/-- Section 9 hybrid model `{5, 10}* = {1, 2, 5, 6, 10}`, which is not generated by any
singleton cluster. -/
theorem v12_hybrid_model :
    IsCluster g12 {.v5, .v10} ∧
      clusterStar g12 {.v5, .v10} = ({.v1, .v2, .v5, .v6, .v10} : Set V12) ∧
      IsModel (clusterStar g12 {.v5, .v10}) T12 ∧
      ¬ ∃ a : V12, clusterStar g12 {a} = clusterStar g12 {.v5, .v10} := by
  obtain ⟨hC, hstar⟩ := v12_isCluster_and_star_of_list {.v5, .v10} {.v1, .v2, .v5, .v6, .v10}
    [.v5, .v10] [.v1, .v2, .v5, .v6, .v10] (fun _ ↦ by simp) (fun _ ↦ by simp)
    (by decide) (by decide)
  refine ⟨hC, hstar, hC.isModel_clusterStar, fun ⟨a, ha⟩ ↦ ?_⟩
  obtain ⟨r1, hr1, hr15⟩ := mem_clusterStar_iff.mp (by rw [ha, hstar]; simp : V12.v5 ∈ _)
  obtain ⟨r2, hr2, hr210⟩ := mem_clusterStar_iff.mp (by rw [ha, hstar]; simp : V12.v10 ∈ _)
  rw [Set.mem_singleton_iff] at hr1 hr2; subst hr1; subst hr2
  by_cases ha0 : r2 = .v0
  · subst ha0
    have hv11 : V12.v11 ∈ clusterStar g12 {.v0} := mem_clusterStar_iff.mpr ⟨.v0, rfl, by decide⟩
    rw [ha, hstar] at hv11; simp at hv11
  · exact (by decide : ∀ x : V12, x ≠ .v0 → v12LeBool x .v5 = true →
      v12LeBool x .v10 = true → False) r2 ha0 hr15 hr210

/-- The maximal model `M_{5,11} = {5, 11}* = {1, 2, 5, 6, 8, 11}` (§9). -/
def v12M511 : Set V12 := {.v1, .v2, .v5, .v6, .v8, .v11}
/-- Definitional expansion of `v12M511`. -/
theorem v12M511_def : v12M511 = ({.v1, .v2, .v5, .v6, .v8, .v11} : Set V12) := by rfl
/-- Membership in `v12M511`. -/
@[simp, grind =] theorem mem_v12M511_iff (x : V12) :
    x ∈ v12M511 ↔ x ∈ ({.v1, .v2, .v5, .v6, .v8, .v11} : Set V12) := Iff.rfl

/-- `v12M511 = clusterStar g12 {.v5, .v11}` is a maximal model of `T12` (`IsMaximalModel`). -/
theorem v12M511_isMaximal :
    v12M511 = clusterStar g12 {.v5, .v11} ∧ IsMaximalModel g12 v12M511 := by
  have hm : ∀ x, x ∈ v12M511 ↔ x ∈ ([.v1, .v2, .v5, .v6, .v8, .v11] : List V12) :=
    fun _ ↦ by simp [v12M511]
  obtain ⟨hC, hstar⟩ := v12_isCluster_and_star_of_list {.v5, .v11} v12M511
    [.v5, .v11] [.v1, .v2, .v5, .v6, .v8, .v11] (fun _ ↦ by simp) hm (by decide) (by decide)
  refine ⟨hstar.symm, isMaximalModel_iff_def.mpr ⟨hstar ▸ hC.isModel_clusterStar,
    fun M hM hsub ↦ Set.Subset.antisymm (fun x hx ↦ ?_) hsub⟩⟩
  by_contra hnx
  have hnxf : ([.v1, .v2, .v5, .v6, .v8, .v11] : List V12).contains x = false :=
    Bool.eq_false_iff.mpr fun h ↦ hnx ((hm x).mpr ((v12_mem_list_iff_contains _ x).mpr h))
  obtain ⟨y, hyL, hxy⟩ := (by decide :
    ∀ x : V12, ([.v1, .v2, .v5, .v6, .v8, .v11] : List V12).contains x = false →
      ∃ y : V12, ([.v1, .v2, .v5, .v6, .v8, .v11] : List V12).contains y = true ∧
        v12OrthBool x y = true) x hnxf
  exact not_isModel_of_mem_orthogonal hx
    (hsub ((hm y).mpr ((v12_mem_list_iff_contains _ y).mpr hyL)))
    ((v12_orthogonal_iff x y).mpr hxy) hM

/-- Classification of pre-frames relative to `g12`:
`IsPreFrame V12 g12 F ↔ F = v12E1 ∨ F = v12E2`. -/
theorem isPreFrame_v12_iff (F : Set V12) :
    IsPreFrame V12 g12 F ↔ F = v12E1 ∨ F = v12E2 := by
  have himg : g12 '' F = F := Set.image_id F
  rw [isPreFrame_iff, himg]
  refine ⟨fun h ↦ (v12_isFrame_iff F).mp h.2.2, ?_⟩
  rintro (rfl | rfl)
  · have hE : IsFrame V12 v12E1 := (v12_isFrame_iff v12E1).mpr (Or.inl rfl)
    exact ⟨fun p hp ↦ isPrimitive_iff.mpr (hE.isAtom hp), fun _ _ _ _ h ↦ h, hE⟩
  · have hE : IsFrame V12 v12E2 := (v12_isFrame_iff v12E2).mpr (Or.inr rfl)
    exact ⟨fun p hp ↦ isPrimitive_iff.mpr (hE.isAtom hp), fun _ _ _ _ h ↦ h, hE⟩

/-- Theorem `thm:KS12`: `(V₁₂, Π°)` has the KS-property (`HasKSProperty V12`), witnessed by
`v12M511` meeting `ℰ₁` at `v5` and `ℰ₂` at `v11` via
`hasKSProperty_iff_exists_model_inter_preFrame`. -/
theorem v12_has_ks_property :
    HasKSProperty V12 ∧
      v12M511 ∩ v12E1 = ({.v5} : Set V12) ∧ v12M511 ∩ v12E2 = ({.v11} : Set V12) := by
  have h1 : v12M511 ∩ v12E1 = ({.v5} : Set V12) := by
    ext x; cases x <;> simp [v12M511_def, mem_v12E1_iff, v12InE1]
  have h2 : v12M511 ∩ v12E2 = ({.v11} : Set V12) := by
    ext x; cases x <;> simp [v12M511_def, mem_v12E2_iff, v12InE2]
  refine ⟨(hasKSProperty_iff_exists_model_inter_preFrame v12_isNDimPBA surjective_g12).mpr
    ⟨v12M511, (isMaximalModel_iff_def.mp v12M511_isMaximal.2).1, fun F hF ↦ ?_⟩, h1, h2⟩
  rcases (isPreFrame_v12_iff F).mp hF with rfl | rfl
  · rw [h1, Set.ncard_singleton]
  · rw [h2, Set.ncard_singleton]

end Papers.arxiv_2608_09262
