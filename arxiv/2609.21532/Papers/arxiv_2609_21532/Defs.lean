module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel González-Regadera, Raúl M. Falcón,
   María Dolores Frau, "Critical sets of Latin squares based on autoparatopisms",
   arXiv:2609.21532 (v1), https://arxiv.org/abs/2609.21532, DOI:
   https://doi.org/10.1007/s10623-026-01959-y. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.CriticalSet
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

import Mathlib.Data.Set.Card

/-!
# Paratopisms, Autoparatopism Groups, and $\Theta$-Critical Sets of Latin Squares

Foundational definitions and algebraic properties for `arXiv:2609.21532v1` (*Critical sets of
Latin squares based on autoparatopisms*), proved under standard Lean axioms inside
`namespace Papers.arxiv_2609_21532`:

- Canonical wreath-product paratopisms
  `Paratopism α := TauCeti.WreathProduct (Equiv.Perm α) (Fin 3)` with explicit $(\pi; f)$
  presentation (`Paratopism.ofPair`, `Paratopism.coordPerm`, `Paratopism.compPerm`) matching
  equations `(1)`--`(3)` of `arXiv:2609.21532v1`.
- Entry triple sets `partialTripleSet` of partial Latin squares, partial strength-`2` orthogonal
  arrays `IsPartialOrthogonalArray3`, and the paratopism actions `actPartial` and
  `actLatinSquare` on partial Latin squares and `LatinSquare α`.
- Special paratopism classes (`IsIsotopism`, `IsIsomorphism`, `IsParastrophism`, `IsTypeI`,
  `IsTypeII`, `InNormalForm`), paratopism equivalence `AreParatopic`, autoparatopism and
  autotopism sets/subgroups (`partialAutoparatopisms`, `autoparatopismGroup`, `autotopismGroup`,
  `aparSwapSubgroup`), and fixed-square loci `fixedLatinSquares` ($\mathcal{L}(\Theta)$).
- $\Theta$-completability, unique $\Theta$-completability, $\Theta$-critical sets
  (`thetaCriticalSets`, $\mathrm{CS}_\Theta(L)$), extremal critical-set sizes (`scsTheta`,
  `lcsTheta`, `scsThetaOrder`, `lcsThetaOrder`), $\Theta$-orbits of entries (`entryOrbit`,
  `entryOrbits`), and row/column/symbol stabilizers (`fixRow`, `fixCol`, `fixSym`).

## Main declarations

- `Papers.arxiv_2609_21532.Paratopism`, `Papers.arxiv_2609_21532.Paratopism.ofPair`,
  `Papers.arxiv_2609_21532.Paratopism.coordPerm`, `Papers.arxiv_2609_21532.Paratopism.compPerm`.
- `Papers.arxiv_2609_21532.partialTripleSet`, `Papers.arxiv_2609_21532.actPartial`,
  `Papers.arxiv_2609_21532.actLatinSquare`, `Papers.arxiv_2609_21532.AreParatopic`.
- `Papers.arxiv_2609_21532.partialAutoparatopisms`,
  `Papers.arxiv_2609_21532.autoparatopismGroup`, `Papers.arxiv_2609_21532.autotopismGroup`,
  `Papers.arxiv_2609_21532.aparSwapSubgroup`, `Papers.arxiv_2609_21532.fixedLatinSquares`.
- `Papers.arxiv_2609_21532.IsThetaCompletableTo`, `Papers.arxiv_2609_21532.IsThetaCompletable`,
  `Papers.arxiv_2609_21532.IsUniquelyThetaCompletableTo`,
  `Papers.arxiv_2609_21532.IsUniquelyThetaCompletable`,
  `Papers.arxiv_2609_21532.IsThetaCriticalSet`, `Papers.arxiv_2609_21532.thetaCriticalSets`,
  `Papers.arxiv_2609_21532.scsTheta`, `Papers.arxiv_2609_21532.lcsTheta`,
  `Papers.arxiv_2609_21532.scsThetaOrder`, `Papers.arxiv_2609_21532.lcsThetaOrder`.
- `Papers.arxiv_2609_21532.entryOrbit`, `Papers.arxiv_2609_21532.entryOrbits`,
  `Papers.arxiv_2609_21532.fixRow`, `Papers.arxiv_2609_21532.fixCol`,
  `Papers.arxiv_2609_21532.fixSym`.

## Source correspondence

`main_arxiv.tex` (`arXiv:2609.21532v1`):
- Equations (1)--(3) (lines 93--115): `Paratopism`, `Paratopism.ofPair`, `Paratopism.ofPair_mul`,
  `Paratopism.ofPair_inv`, `actPartial`, `actLatinSquare`, `partialAutoparatopisms`,
  `autoparatopismGroup`, `autotopismGroup`.
- Definition 2.1 (lines 120--125): `fixedLatinSquares`,
  `IsThetaCompletableTo`, `IsThetaCompletable`, `IsUniquelyThetaCompletableTo`,
  `IsUniquelyThetaCompletable`, `IsThetaCriticalSet`, `thetaCriticalSets`, `scsTheta`,
  `lcsTheta`, `scsThetaOrder`, `lcsThetaOrder`.
- Definition 2.6 (lines 166--169) and Section 2/3 predicates
  (lines 274--282, 423--434): `entryOrbit`, `entryOrbits`, `fixRow`, `fixCol`, `fixSym`,
  `aparSwapSubgroup`, `IsIsotopism`, `IsIsomorphism`, `IsParastrophism`, `IsTypeI`, `IsTypeII`,
  `InNormalForm`.

## Formalization Notes

None in this module (see `Papers/arxiv_2609_21532/PowersAndOrbits.lean` and
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2609_21532

/-! ### Paratopisms on `TauCeti.WreathProduct (Equiv.Perm α) (Fin 3)` -/

/-- A paratopism on symbol/coordinate carrier `α`, represented canonically as an element of the
wreath product `TauCeti.WreathProduct (Equiv.Perm α) (Fin 3)` ($S_3 \wr S_\alpha$). -/
abbrev Paratopism (α : Type*) := TauCeti.WreathProduct (Equiv.Perm α) (Fin 3)

/-- Construct the paratopism $(\pi; f)$ from a coordinate permutation `π : Equiv.Perm (Fin 3)` and
a triple of symbol permutations `f : Fin 3 → Equiv.Perm α`, so that $(\pi; f)$ sends a triple `e`
to `i ↦ f (π i) (e (π i))` and composes via $(\rho; g)(\pi; f) = (\pi \rho; g^\pi f)$. -/
def Paratopism.ofPair {α : Type*} (π : Equiv.Perm (Fin 3)) (f : Fin 3 → Equiv.Perm α) :
    Paratopism α :=
  ⟨f ∘ π, π⁻¹⟩

lemma Paratopism.ofPair_def {α : Type*} (π : Equiv.Perm (Fin 3)) (f : Fin 3 → Equiv.Perm α) :
    Paratopism.ofPair π f = ⟨f ∘ π, π⁻¹⟩ := by rfl

/-- The coordinate permutation $\pi \in S_3$ of a paratopism $\Theta = (\pi; f)$. -/
def Paratopism.coordPerm {α : Type*} (Θ : Paratopism α) : Equiv.Perm (Fin 3) :=
  Θ.right⁻¹

lemma Paratopism.coordPerm_def {α : Type*} (Θ : Paratopism α) :
    Θ.coordPerm = Θ.right⁻¹ := by rfl

/-- The component permutation triple $f = (f_0, f_1, f_2) \in S_\alpha^3$ of a paratopism
$\Theta = (\pi; f)$. -/
def Paratopism.compPerm {α : Type*} (Θ : Paratopism α) : Fin 3 → Equiv.Perm α :=
  Θ.left ∘ Θ.right

lemma Paratopism.compPerm_def {α : Type*} (Θ : Paratopism α) :
    Θ.compPerm = Θ.left ∘ Θ.right := by rfl

@[simp, grind =]
lemma Paratopism.coordPerm_ofPair {α : Type*} (π : Equiv.Perm (Fin 3))
    (f : Fin 3 → Equiv.Perm α) : (Paratopism.ofPair π f).coordPerm = π := by
  simp [Paratopism.coordPerm_def, Paratopism.ofPair_def]

@[simp, grind =]
lemma Paratopism.compPerm_ofPair {α : Type*} (π : Equiv.Perm (Fin 3))
    (f : Fin 3 → Equiv.Perm α) : (Paratopism.ofPair π f).compPerm = f := by
  ext i x
  simp [Paratopism.compPerm_def, Paratopism.ofPair_def]

@[simp]
lemma Paratopism.ofPair_coordPerm_compPerm {α : Type*} (Θ : Paratopism α) :
    Paratopism.ofPair Θ.coordPerm Θ.compPerm = Θ := by
  ext : 1
  · ext i a
    simp [Paratopism.ofPair_def, Paratopism.coordPerm_def, Paratopism.compPerm_def]
  · simp [Paratopism.ofPair_def, Paratopism.coordPerm_def]

/-- Two paratopisms are equal iff their coordinate permutations and component permutation triples
coincide. -/
theorem Paratopism.ext_pair {α : Type*} {Θ₁ Θ₂ : Paratopism α}
    (hπ : Θ₁.coordPerm = Θ₂.coordPerm) (hf : Θ₁.compPerm = Θ₂.compPerm) : Θ₁ = Θ₂ := by
  rw [← Paratopism.ofPair_coordPerm_compPerm Θ₁, ← Paratopism.ofPair_coordPerm_compPerm Θ₂, hπ, hf]

@[simp]
lemma Paratopism.coordPerm_one {α : Type*} : (1 : Paratopism α).coordPerm = 1 := by
  simp [Paratopism.coordPerm_def]

@[simp]
lemma Paratopism.compPerm_one {α : Type*} : (1 : Paratopism α).compPerm = 1 := by
  ext i x
  simp [Paratopism.compPerm_def]

@[simp]
lemma Paratopism.ofPair_one {α : Type*} :
    Paratopism.ofPair 1 (1 : Fin 3 → Equiv.Perm α) = 1 := by
  apply Paratopism.ext_pair <;> simp

@[simp]
lemma Paratopism.coordPerm_mul {α : Type*} (Θ₁ Θ₂ : Paratopism α) :
    (Θ₁ * Θ₂).coordPerm = Θ₂.coordPerm * Θ₁.coordPerm := by
  simp [Paratopism.coordPerm_def, mul_inv_rev]

@[simp]
lemma Paratopism.compPerm_mul_apply {α : Type*} (Θ₁ Θ₂ : Paratopism α) (i : Fin 3) :
    (Θ₁ * Θ₂).compPerm i = Θ₁.compPerm (Θ₂.coordPerm⁻¹ i) * Θ₂.compPerm i := by
  ext x
  simp [Paratopism.compPerm_def, Paratopism.coordPerm_def, Equiv.Perm.smul_def]

/-- Composition law $(\rho; g)(\pi; f) = (\pi \rho; g^\pi f)$ matching equation `(2)` of the
source paper. -/
theorem Paratopism.ofPair_mul {α : Type*} (ρ π : Equiv.Perm (Fin 3))
    (g f : Fin 3 → Equiv.Perm α) :
    Paratopism.ofPair ρ g * Paratopism.ofPair π f =
      Paratopism.ofPair (π * ρ) (fun i ↦ g (π⁻¹ i) * f i) := by
  apply Paratopism.ext_pair
  · simp
  · ext i x
    simp

@[simp]
lemma Paratopism.coordPerm_inv {α : Type*} (Θ : Paratopism α) :
    Θ⁻¹.coordPerm = Θ.coordPerm⁻¹ := by
  simp [Paratopism.coordPerm_def]

@[simp]
lemma Paratopism.compPerm_inv_apply {α : Type*} (Θ : Paratopism α) (i : Fin 3) :
    Θ⁻¹.compPerm i = (Θ.compPerm (Θ.coordPerm i))⁻¹ := by
  rw [Paratopism.compPerm_def, Function.comp_apply, TauCeti.PermutationWreathProduct.inv_left,
    Paratopism.compPerm_def, Paratopism.coordPerm_def]
  simp [Equiv.Perm.smul_def]

/-- Inverse law $(\pi; f)^{-1} = (\pi^{-1}; (f^{-1})^{\pi^{-1}})$ matching equation `(3)` of the
source paper. -/
theorem Paratopism.ofPair_inv {α : Type*} (π : Equiv.Perm (Fin 3))
    (f : Fin 3 → Equiv.Perm α) :
    (Paratopism.ofPair π f)⁻¹ = Paratopism.ofPair π⁻¹ (fun i ↦ (f (π i))⁻¹) := by
  apply Paratopism.ext_pair
  · simp
  · ext i x
    simp

@[simp]
lemma Paratopism.coordPerm_pow {α : Type*} (Θ : Paratopism α) (k : ℕ) :
    (Θ ^ k).coordPerm = Θ.coordPerm ^ k := by
  induction k with
  | zero => simp
  | succ m ih => rw [pow_succ, Paratopism.coordPerm_mul, ih, ← pow_succ']

/-- Evaluating the canonical wreath-product action of `Θ : Paratopism α` on an entry triple
`e : Fin 3 → α`. -/
theorem Paratopism.smul_triple_apply {α : Type*} (Θ : Paratopism α) (e : Fin 3 → α) (i : Fin 3) :
    (Θ • e) i = Θ.compPerm (Θ.coordPerm i) (e (Θ.coordPerm i)) := by
  rw [TauCeti.WreathProduct.product_smul]
  simp [Paratopism.compPerm_def, Paratopism.coordPerm_def, Equiv.Perm.smul_def]

@[simp]
lemma Paratopism.ofPair_left_apply {α : Type*} (π : Equiv.Perm (Fin 3))
    (f : Fin 3 → Equiv.Perm α) (i : Fin 3) :
    (Paratopism.ofPair π f).left i = f (π i) := by
  simp [Paratopism.ofPair_def]

@[simp]
lemma Paratopism.ofPair_right {α : Type*} (π : Equiv.Perm (Fin 3))
    (f : Fin 3 → Equiv.Perm α) :
    (Paratopism.ofPair π f).right = π⁻¹ := by
  simp [Paratopism.ofPair_def]

/-- Evaluating `(Paratopism.ofPair π f • e) i` returns `f (π i) (e (π i))` (equation `(1)`). -/
theorem Paratopism.ofPair_smul_triple_apply {α : Type*} (π : Equiv.Perm (Fin 3))
    (f : Fin 3 → Equiv.Perm α) (e : Fin 3 → α) (i : Fin 3) :
    (Paratopism.ofPair π f • e) i = f (π i) (e (π i)) := by
  rw [Paratopism.smul_triple_apply]
  simp

/-- A paratopism type `Paratopism α` over a finite carrier `α` is finite. -/
scoped instance instFiniteParatopism {α : Type*} [Finite α] : Finite (Paratopism α) :=
  Finite.of_injective (fun w : Paratopism α ↦ (w.left, w.right))
    fun a b h ↦ by cases a; cases b; cases h; rfl

/-! ### Entry triple sets and paratopism actions on partial and total Latin squares -/

/-- The set of filled `(row, column, symbol)` entry triples $\mathrm{Ent}(P)$ of a partial table
`P : α → α → Option α`. -/
def partialTripleSet {α : Type*} (P : α → α → Option α) : Set (Fin 3 → α) :=
  {e | P (e 0) (e 1) = some (e 2)}

lemma partialTripleSet_def {α : Type*} (P : α → α → Option α) :
    partialTripleSet P = {e | P (e 0) (e 1) = some (e 2)} := by rfl

@[simp, grind =]
lemma mem_partialTripleSet_iff {α : Type*} {P : α → α → Option α} {e : Fin 3 → α} :
    e ∈ partialTripleSet P ↔ P (e 0) (e 1) = some (e 2) := by rfl

@[simp]
lemma partialTripleSet_none {α : Type*} :
    partialTripleSet (fun (_ _ : α) ↦ (none : Option α)) = ∅ := by
  ext e; simp

@[simp]
lemma partialTripleSet_some {α : Type*} (L : LatinSquare α) :
    partialTripleSet (fun r c ↦ some (L r c)) = L.tripleSet := by
  ext e; simp [LatinSquare.mem_tripleSet_iff]

/-- Two partial arrays have the same entry triple set iff they are equal. -/
theorem partialTripleSet_injective {α : Type*} :
    Function.Injective (partialTripleSet (α := α)) := by
  intro P₁ P₂ h
  funext r c
  cases h₁ : P₁ r c with
  | none =>
    cases h₂ : P₂ r c with
    | none => rfl
    | some s =>
      have hm : ![r, c, s] ∈ partialTripleSet P₂ := by simp [h₂]
      rw [← h, mem_partialTripleSet_iff] at hm
      simp [h₁] at hm
  | some s =>
    have hm : ![r, c, s] ∈ partialTripleSet P₁ := by simp [h₁]
    rw [h, mem_partialTripleSet_iff] at hm
    simpa [h₁] using hm.symm

@[simp]
lemma partialTripleSet_inj {α : Type*} {P₁ P₂ : α → α → Option α} :
    partialTripleSet P₁ = partialTripleSet P₂ ↔ P₁ = P₂ :=
  partialTripleSet_injective.eq_iff

/-- `PartialRefines P₁ P₂` holds iff $\mathrm{Ent}(P_1) \subseteq \mathrm{Ent}(P_2)$. -/
theorem partialRefines_iff_partialTripleSet_subset {α : Type*} {P₁ P₂ : α → α → Option α} :
    PartialRefines P₁ P₂ ↔ partialTripleSet P₁ ⊆ partialTripleSet P₂ := by
  rw [partialRefines_iff]
  refine ⟨fun h e he ↦ h (e 0) (e 1) (e 2) he, fun h r c s hs ↦ ?_⟩
  exact h (show ![r, c, s] ∈ partialTripleSet P₁ by simp [hs])

/-- `PartialExtends P L` holds iff $\mathrm{Ent}(P) \subseteq \mathrm{Ent}(L)$. -/
theorem partialExtends_iff_partialTripleSet_subset {α : Type*} {P : α → α → Option α}
    {L : LatinSquare α} :
    PartialExtends P L ↔ partialTripleSet P ⊆ L.tripleSet := by
  rw [partialExtends_iff]
  refine ⟨fun h e he ↦ h (e 0) (e 1) (e 2) he, fun h r c s hs ↦ ?_⟩
  exact h (show ![r, c, s] ∈ partialTripleSet P by simp [hs])

/-- Partial strength-`2` orthogonal array predicate: any two triples in `S` agreeing on two
distinct coordinates are equal. -/
def IsPartialOrthogonalArray3 {α : Type*} (S : Set (Fin 3 → α)) : Prop :=
  ∀ (i j : Fin 3), i ≠ j → ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ i = e₂ i → e₁ j = e₂ j → e₁ = e₂

@[simp, grind =]
lemma isPartialOrthogonalArray3_iff {α : Type*} {S : Set (Fin 3 → α)} :
    IsPartialOrthogonalArray3 S ↔
      ∀ (i j : Fin 3), i ≠ j → ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ i = e₂ i → e₁ j = e₂ j → e₁ = e₂ := by
  rfl

/-- Coordinatewise equality Principle for triples `Fin 3 → α`. -/
theorem finThree_ext {α : Type*} {e₁ e₂ : Fin 3 → α}
    (h0 : e₁ 0 = e₂ 0) (h1 : e₁ 1 = e₂ 1) (h2 : e₁ 2 = e₂ 2) : e₁ = e₂ := by
  ext ⟨k, hk⟩
  match k with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | _ + 3 => omega

/-- A partial table `P` is a partial Latin square iff `partialTripleSet P` is a partial
strength-`2` orthogonal array. -/
theorem isPartialLatinSquare_iff_isPartialOrthogonalArray3 {α : Type*}
    {P : α → α → Option α} :
    IsPartialLatinSquare P ↔ IsPartialOrthogonalArray3 (partialTripleSet P) := by
  rw [isPartialLatinSquare_iff, isPartialOrthogonalArray3_iff]
  constructor
  · intro ⟨hrow, hcol⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij e₁ he₁ e₂ he₂ h_i h_j
    rw [mem_partialTripleSet_iff] at he₁ he₂
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 => exact (hij rfl).elim
    | 0, 1 =>
      have hs : e₁ 2 = e₂ 2 := Option.some.inj (he₁.symm.trans (h_i ▸ h_j ▸ he₂))
      exact finThree_ext h_i h_j hs
    | 1, 0 =>
      have hs : e₁ 2 = e₂ 2 := Option.some.inj (he₁.symm.trans (h_j ▸ h_i ▸ he₂))
      exact finThree_ext h_j h_i hs
    | 0, 2 =>
      exact finThree_ext h_i (hrow (e₁ 0) (e₁ 1) (e₂ 1) (e₁ 2) he₁ (h_i ▸ h_j ▸ he₂)) h_j
    | 2, 0 =>
      exact finThree_ext h_j (hrow (e₁ 0) (e₁ 1) (e₂ 1) (e₁ 2) he₁ (h_j ▸ h_i ▸ he₂)) h_i
    | 1, 2 =>
      exact finThree_ext (hcol (e₁ 1) (e₁ 0) (e₂ 0) (e₁ 2) he₁ (h_i ▸ h_j ▸ he₂)) h_i h_j
    | 2, 1 =>
      exact finThree_ext (hcol (e₁ 1) (e₁ 0) (e₂ 0) (e₁ 2) he₁ (h_j ▸ h_i ▸ he₂)) h_j h_i
    | _ + 3, _ | _, _ + 3 => omega
  · intro hOA
    refine ⟨fun r c₁ c₂ s h₁ h₂ ↦ ?_, fun c r₁ r₂ s h₁ h₂ ↦ ?_⟩
    · have heq := hOA 0 2 (by decide) ![r, c₁, s] (by simp [h₁]) ![r, c₂, s] (by simp [h₂]) rfl rfl
      exact congrFun heq 1
    · have heq := hOA 1 2 (by decide) ![r₁, c, s] (by simp [h₁]) ![r₂, c, s] (by simp [h₂]) rfl rfl
      exact congrFun heq 0

/-- Acting on a partial strength-`2` orthogonal array by `Θ : Paratopism α` preserves
`IsPartialOrthogonalArray3`. -/
theorem IsPartialOrthogonalArray3.smul_image {α : Type*} {S : Set (Fin 3 → α)}
    (hS : IsPartialOrthogonalArray3 S) (Θ : Paratopism α) :
    IsPartialOrthogonalArray3 ((Θ • ·) '' S) := by
  intro i j hij u₁ ⟨e₁, he₁, hEq₁⟩ u₂ ⟨e₂, he₂, hEq₂⟩ hi hj
  subst hEq₁ hEq₂
  dsimp only at hi hj ⊢
  rw [Paratopism.smul_triple_apply, Paratopism.smul_triple_apply] at hi hj
  have hi' : e₁ (Θ.coordPerm i) = e₂ (Θ.coordPerm i) := (Θ.compPerm _).injective hi
  have hj' : e₁ (Θ.coordPerm j) = e₂ (Θ.coordPerm j) := (Θ.compPerm _).injective hj
  rw [hS (Θ.coordPerm i) (Θ.coordPerm j) (Θ.coordPerm.injective.ne hij) e₁ he₁ e₂ he₂ hi' hj']

/-- Acting on a strength-`2` orthogonal array by `Θ : Paratopism α` preserves
`LatinSquare.IsOrthogonalArray3`. -/
theorem isOrthogonalArray3_smul_image {α : Type*} {T : Set (Fin 3 → α)}
    (hT : LatinSquare.IsOrthogonalArray3 T) (Θ : Paratopism α) :
    LatinSquare.IsOrthogonalArray3 ((Θ • ·) '' T) := by
  intro i j hij a b
  obtain ⟨s, ⟨hsT, hsi, hsj⟩, huniq⟩ := hT (Θ.coordPerm i) (Θ.coordPerm j)
    (Θ.coordPerm.injective.ne hij) ((Θ.compPerm (Θ.coordPerm i)).symm a)
    ((Θ.compPerm (Θ.coordPerm j)).symm b)
  refine ⟨Θ • s, ⟨⟨s, hsT, rfl⟩, ?_, ?_⟩, fun u ⟨⟨t, htT, hEqt⟩, hti, htj⟩ ↦ ?_⟩
  · rw [Paratopism.smul_triple_apply, hsi]
    simp
  · rw [Paratopism.smul_triple_apply, hsj]
    simp
  · subst hEqt
    dsimp only at hti htj ⊢
    rw [Paratopism.smul_triple_apply] at hti htj
    have hts : t = s := huniq t ⟨htT, (Equiv.eq_symm_apply _).mpr hti,
      (Equiv.eq_symm_apply _).mpr htj⟩
    rw [hts]

/-- Reconstruct a partial table `α → α → Option α` from a set of entry triples `S`. -/
noncomputable def partialOfTripleSet {α : Type*} (S : Set (Fin 3 → α)) (r c : α) : Option α := by
  classical
  exact if h : ∃ s, ![r, c, s] ∈ S then some h.choose else none

lemma partialOfTripleSet_def {α : Type*} (S : Set (Fin 3 → α)) (r c : α) :
    partialOfTripleSet S r c =
      @dite _ (∃ s, ![r, c, s] ∈ S) (Classical.dec _) (fun h ↦ some h.choose) (fun _ ↦ none) := by
  rfl

/-- When `S` has at most one symbol per cell `(r, c)`, `partialOfTripleSet S r c = some s` iff
`![r, c, s] ∈ S`. -/
theorem partialOfTripleSet_eq_some_iff {α : Type*} {S : Set (Fin 3 → α)}
    (huniq : ∀ r c s₁ s₂, ![r, c, s₁] ∈ S → ![r, c, s₂] ∈ S → s₁ = s₂) (r c s : α) :
    partialOfTripleSet S r c = some s ↔ ![r, c, s] ∈ S := by
  classical
  rw [partialOfTripleSet_def]
  constructor
  · intro h
    split_ifs at h with hex
    · rw [← Option.some.inj h]
      exact hex.choose_spec
  · intro hm
    split_ifs with hex
    · exact congrArg some (huniq r c hex.choose s hex.choose_spec hm)
    · exact absurd ⟨s, hm⟩ hex

/-- When `S` is a partial strength-`2` orthogonal array, `partialOfTripleSet S` has entry triple
set equal to `S`. -/
theorem IsPartialOrthogonalArray3.partialTripleSet_partialOfTripleSet {α : Type*}
    {S : Set (Fin 3 → α)} (hS : IsPartialOrthogonalArray3 S) :
    partialTripleSet (partialOfTripleSet S) = S := by
  have huniq : ∀ r c s₁ s₂, ![r, c, s₁] ∈ S → ![r, c, s₂] ∈ S → s₁ = s₂ := fun r c s₁ s₂ h₁ h₂ ↦
    congrFun (hS 0 1 (by decide) ![r, c, s₁] h₁ ![r, c, s₂] h₂ rfl rfl) 2
  ext e
  rw [mem_partialTripleSet_iff, partialOfTripleSet_eq_some_iff huniq]
  have he : ![e 0, e 1, e 2] = e := finThree_ext rfl rfl rfl
  rw [he]

/-- When `S` is a partial strength-`2` orthogonal array, `partialOfTripleSet S` is a partial Latin
square. -/
theorem IsPartialOrthogonalArray3.isPartialLatinSquare_partialOfTripleSet {α : Type*}
    {S : Set (Fin 3 → α)} (hS : IsPartialOrthogonalArray3 S) :
    IsPartialLatinSquare (partialOfTripleSet S) := by
  rw [isPartialLatinSquare_iff_isPartialOrthogonalArray3, hS.partialTripleSet_partialOfTripleSet]
  exact hS

@[simp]
theorem partialOfTripleSet_partialTripleSet {α : Type*} (P : α → α → Option α) :
    partialOfTripleSet (partialTripleSet P) = P := by
  have huniq : ∀ r c s₁ s₂, ![r, c, s₁] ∈ partialTripleSet P →
      ![r, c, s₂] ∈ partialTripleSet P → s₁ = s₂ := fun r c s₁ s₂ h₁ h₂ ↦
    Option.some.inj (h₁.symm.trans h₂)
  apply partialTripleSet_injective
  ext e
  rw [mem_partialTripleSet_iff, partialOfTripleSet_eq_some_iff huniq, mem_partialTripleSet_iff]
  rfl

/-- Image $P^\Theta$ of a partial table `P` under a paratopism `Θ : Paratopism α`, defined via
equation `(1)` from $\Theta \cdot \mathrm{Ent}(P)$. -/
noncomputable def actPartial {α : Type*} (Θ : Paratopism α) (P : α → α → Option α) :
    α → α → Option α :=
  partialOfTripleSet ((Θ • ·) '' partialTripleSet P)

lemma actPartial_def {α : Type*} (Θ : Paratopism α) (P : α → α → Option α) :
    actPartial Θ P = partialOfTripleSet ((Θ • ·) '' partialTripleSet P) := by rfl

@[simp]
theorem actPartial_one {α : Type*} (P : α → α → Option α) :
    actPartial 1 P = P := by
  simp [actPartial_def]

@[simp]
theorem actPartial_none {α : Type*} (Θ : Paratopism α) :
    actPartial Θ (fun (_ _ : α) ↦ (none : Option α)) = fun _ _ ↦ none := by
  apply partialTripleSet_injective
  rw [actPartial_def, partialTripleSet_none, Set.image_empty,
    (show IsPartialOrthogonalArray3 (∅ : Set (Fin 3 → α)) from
      fun _ _ _ _ h ↦ h.elim).partialTripleSet_partialOfTripleSet]

/-- Acting on a partial Latin square `P` by `Θ` yields a partial Latin square whose entry triple
set is `(Θ • ·) '' partialTripleSet P` (equation `(1)`). -/
theorem partialTripleSet_actPartial {α : Type*} {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (Θ : Paratopism α) :
    partialTripleSet (actPartial Θ P) = (Θ • ·) '' partialTripleSet P := by
  rw [actPartial_def]
  exact ((isPartialLatinSquare_iff_isPartialOrthogonalArray3.mp hP).smul_image
    Θ).partialTripleSet_partialOfTripleSet

/-- Acting on a partial Latin square `P` by `Θ` preserves `IsPartialLatinSquare`. -/
theorem isPartialLatinSquare_actPartial {α : Type*} {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (Θ : Paratopism α) :
    IsPartialLatinSquare (actPartial Θ P) := by
  rw [isPartialLatinSquare_iff_isPartialOrthogonalArray3, partialTripleSet_actPartial hP Θ]
  exact (isPartialLatinSquare_iff_isPartialOrthogonalArray3.mp hP).smul_image Θ

/-- Group action law `(P^{Θ₂})^{Θ₁} = P^{Θ₁ * Θ₂}` on partial Latin squares. -/
theorem actPartial_mul {α : Type*} {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (Θ₁ Θ₂ : Paratopism α) :
    actPartial Θ₁ (actPartial Θ₂ P) = actPartial (Θ₁ * Θ₂) P := by
  apply partialTripleSet_injective
  rw [partialTripleSet_actPartial (isPartialLatinSquare_actPartial hP Θ₂) Θ₁,
    partialTripleSet_actPartial hP Θ₂, partialTripleSet_actPartial hP (Θ₁ * Θ₂), Set.image_image]
  ext e
  simp [mul_smul]

theorem actPartial_inv_self {α : Type*} {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (Θ : Paratopism α) :
    actPartial Θ⁻¹ (actPartial Θ P) = P := by
  rw [actPartial_mul hP, inv_mul_cancel, actPartial_one]

theorem actPartial_self_inv {α : Type*} {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (Θ : Paratopism α) :
    actPartial Θ (actPartial Θ⁻¹ P) = P := by
  rw [actPartial_mul hP, mul_inv_cancel, actPartial_one]

/-- Image $L^\Theta$ of a bundled `LatinSquare α` under a paratopism `Θ : Paratopism α`. -/
noncomputable def actLatinSquare {α : Type*} (Θ : Paratopism α) (L : LatinSquare α) :
    LatinSquare α :=
  LatinSquare.ofOrthogonalArray3 (isOrthogonalArray3_smul_image L.isOrthogonalArray3_tripleSet Θ)

lemma actLatinSquare_def {α : Type*} (Θ : Paratopism α) (L : LatinSquare α) :
    actLatinSquare Θ L =
      LatinSquare.ofOrthogonalArray3
        (isOrthogonalArray3_smul_image L.isOrthogonalArray3_tripleSet Θ) := by rfl

@[simp, grind =]
theorem tripleSet_actLatinSquare {α : Type*} (Θ : Paratopism α) (L : LatinSquare α) :
    (actLatinSquare Θ L).tripleSet = (Θ • ·) '' L.tripleSet := by
  rw [actLatinSquare_def, LatinSquare.tripleSet_ofOrthogonalArray3]

/-- Membership characterization of `(actLatinSquare Θ L).tripleSet` via `Θ⁻¹ • e`. -/
theorem mem_tripleSet_actLatinSquare_iff {α : Type*} {Θ : Paratopism α} {L : LatinSquare α}
    {e : Fin 3 → α} :
    e ∈ (actLatinSquare Θ L).tripleSet ↔ Θ⁻¹ • e ∈ L.tripleSet := by
  rw [tripleSet_actLatinSquare]
  refine ⟨fun ⟨t, ht, hEq⟩ ↦ hEq ▸ by simpa using ht,
    fun h ↦ ⟨Θ⁻¹ • e, h, by simp⟩⟩

@[simp]
theorem actLatinSquare_one {α : Type*} (L : LatinSquare α) :
    actLatinSquare 1 L = L := by
  rw [← LatinSquare.tripleSet_inj, tripleSet_actLatinSquare]
  simp

/-- Group action law `actLatinSquare (Θ₁ * Θ₂) L = actLatinSquare Θ₁ (actLatinSquare Θ₂ L)`. -/
theorem actLatinSquare_mul {α : Type*} (Θ₁ Θ₂ : Paratopism α) (L : LatinSquare α) :
    actLatinSquare (Θ₁ * Θ₂) L = actLatinSquare Θ₁ (actLatinSquare Θ₂ L) := by
  rw [← LatinSquare.tripleSet_inj, tripleSet_actLatinSquare, tripleSet_actLatinSquare,
    tripleSet_actLatinSquare, Set.image_image]
  ext e
  simp [mul_smul]

@[simp]
theorem actLatinSquare_inv_self {α : Type*} (Θ : Paratopism α) (L : LatinSquare α) :
    actLatinSquare Θ⁻¹ (actLatinSquare Θ L) = L := by
  rw [← actLatinSquare_mul, inv_mul_cancel, actLatinSquare_one]

@[simp]
theorem actLatinSquare_self_inv {α : Type*} (Θ : Paratopism α) (L : LatinSquare α) :
    actLatinSquare Θ (actLatinSquare Θ⁻¹ L) = L := by
  rw [← actLatinSquare_mul, mul_inv_cancel, actLatinSquare_one]

theorem actPartial_some {α : Type*} (Θ : Paratopism α) (L : LatinSquare α) :
    actPartial Θ (fun r c ↦ some (L r c)) = fun r c ↦ some (actLatinSquare Θ L r c) := by
  apply partialTripleSet_injective
  rw [partialTripleSet_actPartial L.isLatinRectangle.isPartialLatinSquare_some Θ,
    partialTripleSet_some, partialTripleSet_some, tripleSet_actLatinSquare]

/-- `PartialRefines` is preserved and reflected by `actPartial Θ` on partial Latin squares. -/
theorem partialRefines_actPartial_iff {α : Type*} {P₁ P₂ : α → α → Option α}
    (hP₁ : IsPartialLatinSquare P₁) (hP₂ : IsPartialLatinSquare P₂) (Θ : Paratopism α) :
    PartialRefines (actPartial Θ P₁) (actPartial Θ P₂) ↔ PartialRefines P₁ P₂ := by
  rw [partialRefines_iff_partialTripleSet_subset, partialRefines_iff_partialTripleSet_subset,
    partialTripleSet_actPartial hP₁ Θ, partialTripleSet_actPartial hP₂ Θ]
  exact Set.image_subset_image_iff (MulAction.injective Θ)

/-- `PartialExtends` is preserved and reflected under simultaneous action by `Θ`. -/
theorem partialExtends_actPartial_iff {α : Type*} {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (L : LatinSquare α) (Θ : Paratopism α) :
    PartialExtends (actPartial Θ P) (actLatinSquare Θ L) ↔ PartialExtends P L := by
  rw [partialExtends_iff_partialTripleSet_subset, partialExtends_iff_partialTripleSet_subset,
    partialTripleSet_actPartial hP Θ, tripleSet_actLatinSquare]
  exact Set.image_subset_image_iff (MulAction.injective Θ)

/-- The filled-cell count of a finite partial Latin square equals the finite cardinality of its
entry triple set, and is preserved under every paratopism `Θ`. -/
theorem filledCellCount_eq_ncard_partialTripleSet {α : Type*} [Fintype α]
    (P : α → α → Option α) :
    LatinSquare.filledCellCount P = (partialTripleSet P).ncard := by
  classical
  rw [LatinSquare.filledCellCount_def, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun (p : α × α) (hp : p ∈ (LatinSquare.filledCells P : Set (α × α))) ↦
    ![p.1, p.2, (P p.1 p.2).get (LatinSquare.mem_filledCells_iff.mp hp)]) ?_ ?_ ?_
  · intro p hp
    simp [Option.some_get]
  · intro p₁ p₂ hp₁ hp₂ hEq
    exact Prod.ext (congrFun hEq 0) (congrFun hEq 1)
  · intro e he
    rw [mem_partialTripleSet_iff] at he
    refine ⟨(e 0, e 1), ?_, ?_⟩
    · exact LatinSquare.mem_filledCells_iff.mpr (Option.isSome_iff_exists.mpr ⟨e 2, he⟩)
    · refine finThree_ext rfl rfl ?_
      simp [he]

theorem filledCellCount_actPartial {α : Type*} [Fintype α]
    {P : α → α → Option α} (hP : IsPartialLatinSquare P) (Θ : Paratopism α) :
    LatinSquare.filledCellCount (actPartial Θ P) = LatinSquare.filledCellCount P := by
  rw [filledCellCount_eq_ncard_partialTripleSet, filledCellCount_eq_ncard_partialTripleSet,
    partialTripleSet_actPartial hP Θ, Set.ncard_image_of_injective _ (MulAction.injective Θ)]

/-! ### Special paratopism classes, main classes, and autoparatopism groups -/

/-- A paratopism $\Theta = (\pi; f)$ is an isotopism when $\pi = 1$. -/
def Paratopism.IsIsotopism {α : Type*} (Θ : Paratopism α) : Prop :=
  Θ.coordPerm = 1

@[simp, grind =]
lemma Paratopism.isIsotopism_iff {α : Type*} {Θ : Paratopism α} :
    Θ.IsIsotopism ↔ Θ.coordPerm = 1 := by rfl

/-- A paratopism $\Theta = (\pi; f)$ is an isomorphism when $\pi = 1$ and $f_0 = f_1 = f_2$. -/
def Paratopism.IsIsomorphism {α : Type*} (Θ : Paratopism α) : Prop :=
  Θ.coordPerm = 1 ∧ Θ.compPerm 0 = Θ.compPerm 1 ∧ Θ.compPerm 1 = Θ.compPerm 2

@[simp, grind =]
lemma Paratopism.isIsomorphism_iff {α : Type*} {Θ : Paratopism α} :
    Θ.IsIsomorphism ↔
      Θ.coordPerm = 1 ∧ Θ.compPerm 0 = Θ.compPerm 1 ∧ Θ.compPerm 1 = Θ.compPerm 2 := by rfl

/-- A paratopism $\Theta = (\pi; f)$ is a parastrophism when $f = (1, 1, 1)$. -/
def Paratopism.IsParastrophism {α : Type*} (Θ : Paratopism α) : Prop :=
  Θ.compPerm = 1

@[simp, grind =]
lemma Paratopism.isParastrophism_iff {α : Type*} {Θ : Paratopism α} :
    Θ.IsParastrophism ↔ Θ.compPerm = 1 := by rfl

/-- A paratopism is of **Type I** when $\Theta = ((0\,1); (1, f_1, f_2))$. -/
def Paratopism.IsTypeI {α : Type*} (Θ : Paratopism α) : Prop :=
  Θ.coordPerm = Equiv.swap 0 1 ∧ Θ.compPerm 0 = 1

@[simp, grind =]
lemma Paratopism.isTypeI_iff {α : Type*} {Θ : Paratopism α} :
    Θ.IsTypeI ↔ Θ.coordPerm = Equiv.swap 0 1 ∧ Θ.compPerm 0 = 1 := by rfl

/-- The `3`-cycle $(0\;1\;2) \in S_3$ sending $0 \mapsto 1 \mapsto 2 \mapsto 0$. -/
def cycle012 : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 1 * Equiv.swap 1 2

lemma cycle012_def : cycle012 = Equiv.swap 0 1 * Equiv.swap 1 2 := by rfl

@[simp] lemma cycle012_zero : cycle012 0 = 1 := by rw [cycle012_def]; decide
@[simp] lemma cycle012_one : cycle012 1 = 2 := by rw [cycle012_def]; decide
@[simp] lemma cycle012_two : cycle012 2 = 0 := by rw [cycle012_def]; decide

/-- A paratopism is of **Type II** when $\Theta = ((0\,1\,2); (1, 1, f_2))$. -/
def Paratopism.IsTypeII {α : Type*} (Θ : Paratopism α) : Prop :=
  Θ.coordPerm = cycle012 ∧ Θ.compPerm 0 = 1 ∧ Θ.compPerm 1 = 1

@[simp, grind =]
lemma Paratopism.isTypeII_iff {α : Type*} {Θ : Paratopism α} :
    Θ.IsTypeII ↔ Θ.coordPerm = cycle012 ∧ Θ.compPerm 0 = 1 ∧ Θ.compPerm 1 = 1 := by rfl

/-- Membership in $\mathfrak{P}(\alpha)$: `Θ` is an isotopism, of Type I, or of Type II. -/
def Paratopism.InNormalForm {α : Type*} (Θ : Paratopism α) : Prop :=
  Θ.IsIsotopism ∨ Θ.IsTypeI ∨ Θ.IsTypeII

@[simp, grind =]
lemma Paratopism.inNormalForm_iff {α : Type*} {Θ : Paratopism α} :
    Θ.InNormalForm ↔ Θ.IsIsotopism ∨ Θ.IsTypeI ∨ Θ.IsTypeII := by rfl

/-- Two Latin squares `L₁, L₂ : LatinSquare α` are paratopic (lie in the same main class) when
`actLatinSquare Θ L₁ = L₂` for some `Θ : Paratopism α`. -/
def AreParatopic {α : Type*} (L₁ L₂ : LatinSquare α) : Prop :=
  ∃ Θ : Paratopism α, actLatinSquare Θ L₁ = L₂

@[simp, grind =]
lemma areParatopic_iff {α : Type*} {L₁ L₂ : LatinSquare α} :
    AreParatopic L₁ L₂ ↔ ∃ Θ : Paratopism α, actLatinSquare Θ L₁ = L₂ := by rfl

theorem areParatopic_equivalence (α : Type*) : Equivalence (AreParatopic (α := α)) where
  refl L := ⟨1, actLatinSquare_one L⟩
  symm := fun ⟨Θ, hΘ⟩ ↦ ⟨Θ⁻¹, by rw [← hΘ, actLatinSquare_inv_self]⟩
  trans := fun ⟨Θ₁, h₁⟩ ⟨Θ₂, h₂⟩ ↦ ⟨Θ₂ * Θ₁, by rw [actLatinSquare_mul, h₁, h₂]⟩

/-- The set $\mathrm{Apar}(P) \subseteq S_3 \wr S_\alpha$ of autoparatopisms of a partial Latin
square `P`, defined as `{Θ | actPartial Θ P = P}`. -/
def partialAutoparatopisms {α : Type*} (P : α → α → Option α) : Set (Paratopism α) :=
  {Θ | actPartial Θ P = P}

lemma partialAutoparatopisms_def {α : Type*} (P : α → α → Option α) :
    partialAutoparatopisms P = {Θ | actPartial Θ P = P} := by rfl

@[simp, grind =]
lemma mem_partialAutoparatopisms_iff {α : Type*} {P : α → α → Option α} {Θ : Paratopism α} :
    Θ ∈ partialAutoparatopisms P ↔ actPartial Θ P = P := by rfl

/-- For a partial Latin square `P`, $\mathrm{Apar}(P)$ forms a subgroup of `Paratopism α`. -/
def partialAutoparatopismGroup {α : Type*} (P : α → α → Option α)
    (hP : IsPartialLatinSquare P) : Subgroup (Paratopism α) where
  carrier := partialAutoparatopisms P
  mul_mem' {Θ₁ Θ₂} h₁ h₂ := by
    rw [mem_partialAutoparatopisms_iff] at h₁ h₂ ⊢
    rw [← actPartial_mul hP, h₂, h₁]
  one_mem' := actPartial_one P
  inv_mem' {Θ} h := by
    rw [mem_partialAutoparatopisms_iff] at h ⊢
    conv_lhs => rw [← h]
    exact actPartial_inv_self hP Θ

@[simp, grind =]
lemma mem_partialAutoparatopismGroup_iff {α : Type*} {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) {Θ : Paratopism α} :
    Θ ∈ partialAutoparatopismGroup P hP ↔ actPartial Θ P = P := by rfl

/-- The autoparatopism group $\mathrm{Apar}(L) \le S_3 \wr S_\alpha$ of a Latin square `L`. -/
def autoparatopismGroup {α : Type*} (L : LatinSquare α) : Subgroup (Paratopism α) where
  carrier := {Θ | actLatinSquare Θ L = L}
  mul_mem' {Θ₁ Θ₂} h₁ h₂ := by
    change actLatinSquare (Θ₁ * Θ₂) L = L
    rw [actLatinSquare_mul, h₂, h₁]
  one_mem' := actLatinSquare_one L
  inv_mem' {Θ} h := by
    change actLatinSquare Θ⁻¹ L = L
    conv_lhs => rw [← h]
    exact actLatinSquare_inv_self Θ L

@[simp, grind =]
lemma mem_autoparatopismGroup_iff {α : Type*} {L : LatinSquare α} {Θ : Paratopism α} :
    Θ ∈ autoparatopismGroup L ↔ actLatinSquare Θ L = L := by rfl

theorem mem_autoparatopismGroup_iff_partial {α : Type*} {L : LatinSquare α} {Θ : Paratopism α} :
    Θ ∈ autoparatopismGroup L ↔
      Θ ∈ partialAutoparatopisms (fun r c ↦ some (L r c)) := by
  rw [mem_autoparatopismGroup_iff, mem_partialAutoparatopisms_iff, actPartial_some]
  exact ⟨fun h ↦ by rw [h], fun h ↦ LatinSquare.ext fun r c ↦
    Option.some.inj (congrFun (congrFun h r) c)⟩

theorem mem_autoparatopismGroup_iff_tripleSet {α : Type*} {L : LatinSquare α}
    {Θ : Paratopism α} :
    Θ ∈ autoparatopismGroup L ↔ (Θ • ·) '' L.tripleSet = L.tripleSet := by
  rw [mem_autoparatopismGroup_iff, ← LatinSquare.tripleSet_inj, tripleSet_actLatinSquare]

/-- The autotopism subgroup $\mathrm{Atop}(L) \le S_3 \wr S_\alpha$ of a Latin square `L`. -/
def autotopismGroup {α : Type*} (L : LatinSquare α) : Subgroup (Paratopism α) where
  carrier := {Θ | Θ ∈ autoparatopismGroup L ∧ Θ.IsIsotopism}
  mul_mem' {Θ₁ Θ₂} h₁ h₂ := by
    refine ⟨(autoparatopismGroup L).mul_mem h₁.1 h₂.1, ?_⟩
    have c₁ : Θ₁.coordPerm = 1 := Paratopism.isIsotopism_iff.mp h₁.2
    have c₂ : Θ₂.coordPerm = 1 := Paratopism.isIsotopism_iff.mp h₂.2
    rw [Paratopism.isIsotopism_iff, Paratopism.coordPerm_mul, c₁, c₂, mul_one]
  one_mem' := ⟨(autoparatopismGroup L).one_mem, Paratopism.isIsotopism_iff.mpr
    Paratopism.coordPerm_one⟩
  inv_mem' {Θ} h := by
    refine ⟨(autoparatopismGroup L).inv_mem h.1, ?_⟩
    have c : Θ.coordPerm = 1 := Paratopism.isIsotopism_iff.mp h.2
    rw [Paratopism.isIsotopism_iff, Paratopism.coordPerm_inv, c, inv_one]

@[simp, grind =]
lemma mem_autotopismGroup_iff {α : Type*} {L : LatinSquare α} {Θ : Paratopism α} :
    Θ ∈ autotopismGroup L ↔ Θ ∈ autoparatopismGroup L ∧ Θ.IsIsotopism := by rfl

/-- Any permutation of `Fin 3` fixes `2` iff it is either `1` or `Equiv.swap 0 1`. -/
theorem perm_finThree_eq_one_or_swap_iff_apply_two (π : Equiv.Perm (Fin 3)) :
    (π = 1 ∨ π = Equiv.swap 0 1) ↔ π 2 = 2 := by
  constructor
  · rintro (rfl | rfl) <;> decide
  · intro h2
    have h0_ne2 : π 0 ≠ 2 := fun h ↦ by
      have : (0 : Fin 3) = 2 := π.injective (h.trans h2.symm)
      omega
    have h1_ne2 : π 1 ≠ 2 := fun h ↦ by
      have : (1 : Fin 3) = 2 := π.injective (h.trans h2.symm)
      omega
    have h0_cases : π 0 = 0 ∨ π 0 = 1 := by
      rcases h0 : π 0 with ⟨v, hv⟩
      match v with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr rfl
      | 2 => exact absurd h0 h0_ne2
      | _ + 3 => omega
    have h1_cases : π 1 = 0 ∨ π 1 = 1 := by
      rcases h1 : π 1 with ⟨v, hv⟩
      match v with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr rfl
      | 2 => exact absurd h1 h1_ne2
      | _ + 3 => omega
    rcases h0_cases with h0 | h0
    · rcases h1_cases with h1 | h1
      · have : (1 : Fin 3) = 0 := π.injective (h1.trans h0.symm)
        omega
      · left
        refine Equiv.ext fun ⟨k, hk⟩ ↦ ?_
        match k with
        | 0 => exact h0
        | 1 => exact h1
        | 2 => exact h2
        | _ + 3 => omega
    · rcases h1_cases with h1 | h1
      · right
        refine Equiv.ext fun ⟨k, hk⟩ ↦ ?_
        match k with
        | 0 => exact h0
        | 1 => exact h1
        | 2 => exact h2
        | _ + 3 => omega
      · have : (1 : Fin 3) = 0 := π.injective (h1.trans h0.symm)
        omega

/-- The subgroup $\mathrm{Apar}_{(12)}(L)$ of autoparatopisms preserving or swapping the row and
column coordinates while fixing the symbol coordinate. -/
def aparSwapSubgroup {α : Type*} (L : LatinSquare α) : Subgroup (Paratopism α) where
  carrier := {Θ | Θ ∈ autoparatopismGroup L ∧ (Θ.coordPerm = 1 ∨ Θ.coordPerm = Equiv.swap 0 1)}
  mul_mem' {Θ₁ Θ₂} h₁ h₂ := by
    refine ⟨(autoparatopismGroup L).mul_mem h₁.1 h₂.1, ?_⟩
    have c₁ : Θ₁.coordPerm 2 = 2 := (perm_finThree_eq_one_or_swap_iff_apply_two _).mp h₁.2
    have c₂ : Θ₂.coordPerm 2 = 2 := (perm_finThree_eq_one_or_swap_iff_apply_two _).mp h₂.2
    rw [perm_finThree_eq_one_or_swap_iff_apply_two, Paratopism.coordPerm_mul,
      Equiv.Perm.mul_apply, c₁, c₂]
  one_mem' := ⟨(autoparatopismGroup L).one_mem, Or.inl Paratopism.coordPerm_one⟩
  inv_mem' {Θ} h := by
    refine ⟨(autoparatopismGroup L).inv_mem h.1, ?_⟩
    rcases h.2 with h1 | hsw
    · left; simp [h1]
    · right; simp [hsw]

@[simp, grind =]
lemma mem_aparSwapSubgroup_iff {α : Type*} {L : LatinSquare α} {Θ : Paratopism α} :
    Θ ∈ aparSwapSubgroup L ↔
      Θ ∈ autoparatopismGroup L ∧ (Θ.coordPerm = 1 ∨ Θ.coordPerm = Equiv.swap 0 1) := by rfl

theorem mem_aparSwapSubgroup_iff_coordPerm_two {α : Type*} {L : LatinSquare α}
    {Θ : Paratopism α} :
    Θ ∈ aparSwapSubgroup L ↔ Θ ∈ autoparatopismGroup L ∧ Θ.coordPerm 2 = 2 := by
  rw [mem_aparSwapSubgroup_iff, perm_finThree_eq_one_or_swap_iff_apply_two]

/-- The set $\mathcal{L}(\Theta)$ of Latin squares having `Θ` as an autoparatopism. -/
def fixedLatinSquares {α : Type*} (Θ : Paratopism α) : Set (LatinSquare α) :=
  {L | Θ ∈ autoparatopismGroup L}

lemma fixedLatinSquares_def {α : Type*} (Θ : Paratopism α) :
    fixedLatinSquares Θ = {L | Θ ∈ autoparatopismGroup L} := by rfl

@[simp, grind =]
lemma mem_fixedLatinSquares_iff {α : Type*} {Θ : Paratopism α} {L : LatinSquare α} :
    L ∈ fixedLatinSquares Θ ↔ Θ ∈ autoparatopismGroup L := by rfl

@[simp]
lemma fixedLatinSquares_one {α : Type*} :
    fixedLatinSquares (1 : Paratopism α) = Set.univ := by
  ext L; simp

/-! ### $\Theta$-completability, $\Theta$-critical sets, and extremal sizes (Definition 2.1) -/

/-- `P` is $\Theta$-completable to `L` when `P` is a partial Latin square,
$L \in \mathcal{L}(\Theta)$, and `L` extends `P`. -/
def IsThetaCompletableTo {α : Type*} (Θ : Paratopism α) (P : α → α → Option α)
    (L : LatinSquare α) : Prop :=
  IsPartialLatinSquare P ∧ L ∈ fixedLatinSquares Θ ∧ PartialExtends P L

lemma isThetaCompletableTo_def {α : Type*} (Θ : Paratopism α) (P : α → α → Option α)
    (L : LatinSquare α) :
    IsThetaCompletableTo Θ P L =
      (IsPartialLatinSquare P ∧ L ∈ fixedLatinSquares Θ ∧ PartialExtends P L) := by rfl

@[simp, grind =]
lemma isThetaCompletableTo_iff {α : Type*} {Θ : Paratopism α} {P : α → α → Option α}
    {L : LatinSquare α} :
    IsThetaCompletableTo Θ P L ↔
      IsPartialLatinSquare P ∧ L ∈ fixedLatinSquares Θ ∧ PartialExtends P L := by rfl

theorem isThetaCompletableTo_iff_partialExtends {α : Type*} {Θ : Paratopism α}
    {P : α → α → Option α} {L : LatinSquare α} :
    IsThetaCompletableTo Θ P L ↔ L ∈ fixedLatinSquares Θ ∧ PartialExtends P L := by
  rw [isThetaCompletableTo_iff]
  exact ⟨fun h ↦ h.2, fun ⟨hΘ, hExt⟩ ↦ ⟨L.isPartialLatinSquare_of_partialExtends hExt, hΘ, hExt⟩⟩

/-- `P` is $\Theta$-completable when it is $\Theta$-completable to at least one
$L \in \mathcal{L}(\Theta)$. -/
def IsThetaCompletable {α : Type*} (Θ : Paratopism α) (P : α → α → Option α) : Prop :=
  ∃ L : LatinSquare α, IsThetaCompletableTo Θ P L

@[simp, grind =]
lemma isThetaCompletable_iff {α : Type*} {Θ : Paratopism α} {P : α → α → Option α} :
    IsThetaCompletable Θ P ↔ ∃ L : LatinSquare α, IsThetaCompletableTo Θ P L := by rfl

/-- `P` is uniquely $\Theta$-completable to `L` when `P` is $\Theta$-completable to `L` and to no
other Latin square in $\mathcal{L}(\Theta)$. -/
def IsUniquelyThetaCompletableTo {α : Type*} (Θ : Paratopism α) (P : α → α → Option α)
    (L : LatinSquare α) : Prop :=
  IsThetaCompletableTo Θ P L ∧
    ∀ L' : LatinSquare α, L' ∈ fixedLatinSquares Θ → PartialExtends P L' → L' = L

lemma isUniquelyThetaCompletableTo_def {α : Type*} (Θ : Paratopism α) (P : α → α → Option α)
    (L : LatinSquare α) :
    IsUniquelyThetaCompletableTo Θ P L =
      (IsThetaCompletableTo Θ P L ∧
        ∀ L' : LatinSquare α, L' ∈ fixedLatinSquares Θ → PartialExtends P L' → L' = L) := by rfl

@[simp, grind =]
lemma isUniquelyThetaCompletableTo_iff {α : Type*} {Θ : Paratopism α} {P : α → α → Option α}
    {L : LatinSquare α} :
    IsUniquelyThetaCompletableTo Θ P L ↔
      IsThetaCompletableTo Θ P L ∧
        ∀ L' : LatinSquare α, L' ∈ fixedLatinSquares Θ → PartialExtends P L' → L' = L := by rfl

/-- `P` is uniquely $\Theta$-completable when there exists $L \in \mathcal{L}(\Theta)$ to which `P`
is uniquely $\Theta$-completable. -/
def IsUniquelyThetaCompletable {α : Type*} (Θ : Paratopism α) (P : α → α → Option α) : Prop :=
  ∃ L : LatinSquare α, IsUniquelyThetaCompletableTo Θ P L

@[simp, grind =]
lemma isUniquelyThetaCompletable_iff {α : Type*} {Θ : Paratopism α} {P : α → α → Option α} :
    IsUniquelyThetaCompletable Θ P ↔
      ∃ L : LatinSquare α, IsUniquelyThetaCompletableTo Θ P L := by rfl

theorem isUniquelyThetaCompletableTo_some {α : Type*} {Θ : Paratopism α} {L : LatinSquare α}
    (hL : L ∈ fixedLatinSquares Θ) :
    IsUniquelyThetaCompletableTo Θ (fun r c ↦ some (L r c)) L := by
  rw [isUniquelyThetaCompletableTo_iff, isThetaCompletableTo_iff]
  exact ⟨⟨L.isLatinRectangle.isPartialLatinSquare_some, hL, fun _ _ _ h ↦ Option.some.inj h⟩,
    fun L' _ hExt ↦ LatinSquare.ext fun r c ↦ hExt r c (L r c) rfl⟩

/-- `P` is a $\Theta$-critical set of `L` ($P \in \mathrm{CS}_\Theta(L)$) when `P` is uniquely
$\Theta$-completable to `L` and no proper sub-partial-Latin-square `Q` (`PartialRefines Q P`,
`Q ≠ P`) is uniquely $\Theta$-completable. -/
def IsThetaCriticalSet {α : Type*} (Θ : Paratopism α) (P : α → α → Option α)
    (L : LatinSquare α) : Prop :=
  IsUniquelyThetaCompletableTo Θ P L ∧
    ∀ Q : α → α → Option α, PartialRefines Q P → Q ≠ P → ¬ IsUniquelyThetaCompletable Θ Q

lemma isThetaCriticalSet_def {α : Type*} (Θ : Paratopism α) (P : α → α → Option α)
    (L : LatinSquare α) :
    IsThetaCriticalSet Θ P L =
      (IsUniquelyThetaCompletableTo Θ P L ∧
        ∀ Q : α → α → Option α, PartialRefines Q P → Q ≠ P →
          ¬ IsUniquelyThetaCompletable Θ Q) := by rfl

@[simp, grind =]
lemma isThetaCriticalSet_iff {α : Type*} {Θ : Paratopism α} {P : α → α → Option α}
    {L : LatinSquare α} :
    IsThetaCriticalSet Θ P L ↔
      IsUniquelyThetaCompletableTo Θ P L ∧
        ∀ Q : α → α → Option α, PartialRefines Q P → Q ≠ P →
          ¬ IsUniquelyThetaCompletable Θ Q := by rfl

/-- Cell-erasure characterization of `IsThetaCriticalSet Θ P L`: `P` is uniquely
$\Theta$-completable to `L`, and erasing any filled cell `(r, c)` of `P` admits an alternative
completion $L' \in \mathcal{L}(\Theta)$ with $L' \ne L$. -/
theorem isThetaCriticalSet_iff_eraseCell {α : Type*} [DecidableEq α] {Θ : Paratopism α}
    {P : α → α → Option α} {L : LatinSquare α} :
    IsThetaCriticalSet Θ P L ↔
      IsUniquelyThetaCompletableTo Θ P L ∧
        ∀ r c, (P r c).isSome →
          ∃ L' : LatinSquare α, L' ∈ fixedLatinSquares Θ ∧ L' ≠ L ∧
            PartialExtends (LatinSquare.eraseCell P r c) L' := by
  rw [isThetaCriticalSet_iff]
  refine ⟨fun ⟨hU, hMin⟩ ↦ ⟨hU, fun r c hrc ↦ ?_⟩,
    fun ⟨hU, hEr⟩ ↦ ⟨hU, fun Q hQP hne hUQ ↦ ?_⟩⟩
  · rw [isUniquelyThetaCompletableTo_iff, isThetaCompletableTo_iff] at hU
    by_contra hno
    push Not at hno
    have hne : LatinSquare.eraseCell P r c ≠ P := fun heq ↦ by
      have hnone : P r c = none := by
        simpa using (congrFun (congrFun heq r) c).symm
      simp [hnone] at hrc
    apply hMin (LatinSquare.eraseCell P r c) (LatinSquare.partialRefines_eraseCell P r c) hne
    rw [isUniquelyThetaCompletable_iff]
    refine ⟨L, isUniquelyThetaCompletableTo_iff.mpr ⟨isThetaCompletableTo_iff.mpr
      ⟨hU.1.1.eraseCell r c, hU.1.2.1, hU.1.2.2.eraseCell r c⟩, fun L' hL' hExt' ↦ ?_⟩⟩
    by_contra hneL'
    exact hno L' hL' hneL' hExt'
  · rw [isUniquelyThetaCompletable_iff] at hUQ
    obtain ⟨L₁, hQ₁⟩ := hUQ
    rw [isUniquelyThetaCompletableTo_iff, isThetaCompletableTo_iff] at hU hQ₁
    have hL₁ : L₁ = L := (hQ₁.2 L hU.1.2.1 (hQP.partialExtends hU.1.2.2)).symm
    subst hL₁
    have hex : ∃ r c, (P r c).isSome ∧ Q r c = none := by
      by_contra hall
      push Not at hall
      apply hne
      funext r c
      cases hPrc : P r c with
      | none =>
        cases hQrc : Q r c with
        | none => rfl
        | some s =>
          have := hQP r c s hQrc
          simp [hPrc] at this
      | some s =>
        have hQne : Q r c ≠ none := hall r c (by simp [hPrc])
        obtain ⟨s', hs'⟩ := Option.ne_none_iff_exists'.mp hQne
        have hPs' : P r c = some s' := hQP r c s' hs'
        rw [hs', hPs'.symm.trans hPrc]
    obtain ⟨r, c, hrc, hQnone⟩ := hex
    obtain ⟨L', hL'Θ, hneL', hExt'⟩ := hEr r c hrc
    have hQExt : PartialExtends Q L' := by
      intro u v s huv
      apply hExt' u v s
      rw [LatinSquare.eraseCell_apply]
      split_ifs with hrc_eq
      · rcases hrc_eq with ⟨rfl, rfl⟩
        simp [hQnone] at huv
      · exact hQP u v s huv
    exact hneL' (hQ₁.2 L' hL'Θ hQExt)

/-- At the trivial paratopism $\Theta = 1$, `IsUniquelyThetaCompletableTo 1 P L` coincides with
`LatinSquare.IsDefiningSet P L`. -/
theorem isUniquelyThetaCompletableTo_one_iff {α : Type*} {P : α → α → Option α}
    {L : LatinSquare α} :
    IsUniquelyThetaCompletableTo 1 P L ↔ LatinSquare.IsDefiningSet P L := by
  rw [isUniquelyThetaCompletableTo_iff, isThetaCompletableTo_iff, LatinSquare.isDefiningSet_iff]
  simp only [mem_fixedLatinSquares_iff, one_mem, true_and, forall_const]
  tauto

/-- At the trivial paratopism $\Theta = 1$, `IsThetaCriticalSet 1 P L` coincides with
`LatinSquare.IsCriticalSet P L`. -/
theorem isThetaCriticalSet_one_iff {α : Type*} [DecidableEq α] {P : α → α → Option α}
    {L : LatinSquare α} :
    IsThetaCriticalSet 1 P L ↔ LatinSquare.IsCriticalSet P L := by
  rw [isThetaCriticalSet_iff_eraseCell, isUniquelyThetaCompletableTo_one_iff,
    LatinSquare.isCriticalSet_iff]
  simp

/-- The set $\mathrm{CS}_\Theta(L)$ of $\Theta$-critical sets of `L`. -/
def thetaCriticalSets {α : Type*} (Θ : Paratopism α) (L : LatinSquare α) :
    Set (α → α → Option α) :=
  {P | IsThetaCriticalSet Θ P L}

lemma thetaCriticalSets_def {α : Type*} (Θ : Paratopism α) (L : LatinSquare α) :
    thetaCriticalSets Θ L = {P | IsThetaCriticalSet Θ P L} := by rfl

@[simp, grind =]
lemma mem_thetaCriticalSets_iff {α : Type*} {Θ : Paratopism α} {L : LatinSquare α}
    {P : α → α → Option α} :
    P ∈ thetaCriticalSets Θ L ↔ IsThetaCriticalSet Θ P L := by rfl

/-- Every uniquely $\Theta$-completable partial Latin square on a finite carrier `α` refines a
$\Theta$-critical set of `L`. -/
theorem exists_partialRefines_isThetaCriticalSet {α : Type*}
    [Fintype α] {Θ : Paratopism α} {P : α → α → Option α} {L : LatinSquare α}
    (hP : IsUniquelyThetaCompletableTo Θ P L) :
    ∃ Q, PartialRefines Q P ∧ IsThetaCriticalSet Θ Q L ∧
      LatinSquare.filledCellCount Q ≤ LatinSquare.filledCellCount P := by
  classical
  suffices ∀ n : ℕ, ∀ R : α → α → Option α, LatinSquare.filledCellCount R = n →
      IsUniquelyThetaCompletableTo Θ R L →
      ∃ Q, PartialRefines Q R ∧ IsThetaCriticalSet Θ Q L ∧
        LatinSquare.filledCellCount Q ≤ LatinSquare.filledCellCount R from
    this (LatinSquare.filledCellCount P) P rfl hP
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R hcard hR
    by_cases hCrit : IsThetaCriticalSet Θ R L
    · exact ⟨R, PartialRefines.refl R, hCrit, le_rfl⟩
    · rw [isThetaCriticalSet_iff_eraseCell] at hCrit
      push Not at hCrit
      obtain ⟨r, c, hrc, huniq⟩ := hCrit hR
      rw [isUniquelyThetaCompletableTo_iff, isThetaCompletableTo_iff] at hR
      have hEraseU : IsUniquelyThetaCompletableTo Θ (LatinSquare.eraseCell R r c) L :=
        isUniquelyThetaCompletableTo_iff.mpr ⟨isThetaCompletableTo_iff.mpr
          ⟨hR.1.1.eraseCell r c, hR.1.2.1, hR.1.2.2.eraseCell r c⟩,
          fun L' hL' hExt' ↦ by_contra fun hne ↦ huniq L' hL' hne hExt'⟩
      have hadd : LatinSquare.filledCellCount (LatinSquare.eraseCell R r c) + 1 = n :=
        hcard ▸ LatinSquare.filledCellCount_eraseCell_add_one_of_isSome hrc
      obtain ⟨Q, hQref, hQcrit, hQle⟩ := ih _ (by omega) _ rfl hEraseU
      exact ⟨Q, hQref.trans (LatinSquare.partialRefines_eraseCell R r c), hQcrit,
        hQle.trans (by omega)⟩

/-- For every finite carrier `α` and every $L \in \mathcal{L}(\Theta)$, $\mathrm{CS}_\Theta(L)$ is
nonempty. -/
theorem nonempty_thetaCriticalSets {α : Type*} [Finite α] {Θ : Paratopism α} {L : LatinSquare α}
    (hL : L ∈ fixedLatinSquares Θ) : (thetaCriticalSets Θ L).Nonempty := by
  cases nonempty_fintype α
  obtain ⟨Q, _, hQ, _⟩ :=
    exists_partialRefines_isThetaCriticalSet (isUniquelyThetaCompletableTo_some hL)
  exact ⟨Q, hQ⟩

/-- Smallest $\Theta$-critical-set size $\mathrm{scs}_\Theta(L)$ of a Latin square `L`. -/
noncomputable def scsTheta {α : Type*} [Fintype α] (Θ : Paratopism α) (L : LatinSquare α) : ℕ :=
  sInf (LatinSquare.filledCellCount '' thetaCriticalSets Θ L)

lemma scsTheta_def {α : Type*} [Fintype α] (Θ : Paratopism α) (L : LatinSquare α) :
    scsTheta Θ L = sInf (LatinSquare.filledCellCount '' thetaCriticalSets Θ L) := by rfl

/-- Largest $\Theta$-critical-set size $\mathrm{lcs}_\Theta(L)$ of a Latin square `L`. -/
noncomputable def lcsTheta {α : Type*} [Fintype α] (Θ : Paratopism α) (L : LatinSquare α) : ℕ :=
  sSup (LatinSquare.filledCellCount '' thetaCriticalSets Θ L)

lemma lcsTheta_def {α : Type*} [Fintype α] (Θ : Paratopism α) (L : LatinSquare α) :
    lcsTheta Θ L = sSup (LatinSquare.filledCellCount '' thetaCriticalSets Θ L) := by rfl

/-- Smallest $\Theta$-critical-set size $\mathrm{scs}_\Theta(n)$ over $L \in \mathcal{L}(\Theta)$
of order `n`. -/
noncomputable def scsThetaOrder (n : ℕ) (Θ : Paratopism (Fin n)) : ℕ :=
  sInf ((scsTheta Θ) '' fixedLatinSquares Θ)

lemma scsThetaOrder_def (n : ℕ) (Θ : Paratopism (Fin n)) :
    scsThetaOrder n Θ = sInf ((scsTheta Θ) '' fixedLatinSquares Θ) := by rfl

/-- Largest $\Theta$-critical-set size $\mathrm{lcs}_\Theta(n)$ over $L \in \mathcal{L}(\Theta)$
of order `n`. -/
noncomputable def lcsThetaOrder (n : ℕ) (Θ : Paratopism (Fin n)) : ℕ :=
  sSup ((lcsTheta Θ) '' fixedLatinSquares Θ)

lemma lcsThetaOrder_def (n : ℕ) (Θ : Paratopism (Fin n)) :
    lcsThetaOrder n Θ = sSup ((lcsTheta Θ) '' fixedLatinSquares Θ) := by rfl

theorem bddAbove_image_filledCellCount_thetaCriticalSets {α : Type*} [Fintype α]
    (Θ : Paratopism α) (L : LatinSquare α) :
    BddAbove (LatinSquare.filledCellCount '' thetaCriticalSets Θ L) :=
  ⟨Fintype.card α * Fintype.card α, by
    rintro _ ⟨P, _, rfl⟩
    exact LatinSquare.filledCellCount_le_card_mul P⟩

theorem exists_mem_thetaCriticalSets_filledCellCount_eq_scsTheta {α : Type*} [Fintype α]
    {Θ : Paratopism α} {L : LatinSquare α} (hL : L ∈ fixedLatinSquares Θ) :
    ∃ P ∈ thetaCriticalSets Θ L, LatinSquare.filledCellCount P = scsTheta Θ L :=
  Nat.sInf_mem ((nonempty_thetaCriticalSets hL).image _)

theorem exists_mem_thetaCriticalSets_filledCellCount_eq_lcsTheta {α : Type*} [Fintype α]
    {Θ : Paratopism α} {L : LatinSquare α} (hL : L ∈ fixedLatinSquares Θ) :
    ∃ P ∈ thetaCriticalSets Θ L, LatinSquare.filledCellCount P = lcsTheta Θ L :=
  Nat.sSup_mem ((nonempty_thetaCriticalSets hL).image _)
    (bddAbove_image_filledCellCount_thetaCriticalSets Θ L)

theorem scsTheta_le_filledCellCount {α : Type*} [Fintype α] {Θ : Paratopism α}
    {L : LatinSquare α} {P : α → α → Option α} (hP : P ∈ thetaCriticalSets Θ L) :
    scsTheta Θ L ≤ LatinSquare.filledCellCount P :=
  Nat.sInf_le ⟨P, hP, rfl⟩

theorem scsTheta_le_of_isUniquelyThetaCompletableTo {α : Type*} [Fintype α] {Θ : Paratopism α}
    {L : LatinSquare α} {P : α → α → Option α} (hP : IsUniquelyThetaCompletableTo Θ P L) :
    scsTheta Θ L ≤ LatinSquare.filledCellCount P := by
  obtain ⟨Q, _, hQ, hle⟩ := exists_partialRefines_isThetaCriticalSet hP
  exact (scsTheta_le_filledCellCount hQ).trans hle

theorem filledCellCount_le_lcsTheta {α : Type*} [Fintype α] {Θ : Paratopism α}
    {L : LatinSquare α} {P : α → α → Option α} (hP : P ∈ thetaCriticalSets Θ L) :
    LatinSquare.filledCellCount P ≤ lcsTheta Θ L :=
  le_csSup (bddAbove_image_filledCellCount_thetaCriticalSets Θ L) ⟨P, hP, rfl⟩

@[simp]
theorem scsTheta_one_eq_scs {α : Type*} [Fintype α] [DecidableEq α] (L : LatinSquare α) :
    scsTheta 1 L = L.scs := by
  rw [scsTheta_def, LatinSquare.scs_def]
  congr 1
  ext m
  simp only [Set.mem_image, mem_thetaCriticalSets_iff, isThetaCriticalSet_one_iff,
    Set.mem_ofPred_eq]

@[simp]
theorem scsThetaOrder_one_eq_scsOrder (n : ℕ) :
    scsThetaOrder n 1 = LatinSquare.scsOrder n := by
  rw [scsThetaOrder_def, LatinSquare.scsOrder_def]
  congr 1
  ext m
  simp

/-! ### $\Theta$-orbits of entries (Definition 2.6) and coordinate stabilizers -/

/-- The $\Theta$-orbit $\mathrm{Orb}_\Theta(e) := \{\Theta^k(e) : 0 \le k \le o(\Theta)\}$ of an
entry triple `e : Fin 3 → α`. -/
def entryOrbit {α : Type*} (Θ : Paratopism α) (e : Fin 3 → α) : Set (Fin 3 → α) :=
  {x | ∃ k ≤ orderOf Θ, Θ ^ k • e = x}

lemma entryOrbit_def {α : Type*} (Θ : Paratopism α) (e : Fin 3 → α) :
    entryOrbit Θ e = {x | ∃ k ≤ orderOf Θ, Θ ^ k • e = x} := by rfl

@[simp, grind =]
lemma mem_entryOrbit_iff {α : Type*} {Θ : Paratopism α} {e x : Fin 3 → α} :
    x ∈ entryOrbit Θ e ↔ ∃ k ≤ orderOf Θ, Θ ^ k • e = x := by rfl

theorem self_mem_entryOrbit {α : Type*} (Θ : Paratopism α) (e : Fin 3 → α) :
    e ∈ entryOrbit Θ e :=
  ⟨0, Nat.zero_le _, one_smul _ e⟩

/-- On a finite carrier `α`, `entryOrbit Θ e` coincides with `{Θ ^ k • e | k : ℕ}` because
`0 < orderOf Θ`. -/
theorem mem_entryOrbit_iff_exists_nat {α : Type*} [Finite α] {Θ : Paratopism α}
    {e x : Fin 3 → α} :
    x ∈ entryOrbit Θ e ↔ ∃ k : ℕ, Θ ^ k • e = x := by
  rw [mem_entryOrbit_iff]
  refine ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  have hpos : 0 < orderOf Θ := orderOf_pos Θ
  refine ⟨k % orderOf Θ, (Nat.mod_lt k hpos).le, ?_⟩
  rw [← pow_mod_orderOf Θ k] at hk
  exact hk

theorem entryOrbit_subset_tripleSet {α : Type*} {Θ : Paratopism α} {L : LatinSquare α}
    (hL : L ∈ fixedLatinSquares Θ) {e : Fin 3 → α} (he : e ∈ L.tripleSet) :
    entryOrbit Θ e ⊆ L.tripleSet := by
  rintro x ⟨k, _, rfl⟩
  have hpow : Θ ^ k ∈ autoparatopismGroup L := (autoparatopismGroup L).pow_mem hL k
  rw [mem_autoparatopismGroup_iff_tripleSet] at hpow
  rw [← hpow]
  exact ⟨e, he, rfl⟩

/-- The collection $\mathrm{Orb}_\Theta(L)$ of all $\Theta$-orbits of entries of `L`. -/
def entryOrbits {α : Type*} (Θ : Paratopism α) (L : LatinSquare α) : Set (Set (Fin 3 → α)) :=
  (entryOrbit Θ) '' L.tripleSet

lemma entryOrbits_def {α : Type*} (Θ : Paratopism α) (L : LatinSquare α) :
    entryOrbits Θ L = (entryOrbit Θ) '' L.tripleSet := by rfl

@[simp, grind =]
lemma mem_entryOrbits_iff {α : Type*} {Θ : Paratopism α} {L : LatinSquare α}
    {O : Set (Fin 3 → α)} :
    O ∈ entryOrbits Θ L ↔ ∃ e ∈ L.tripleSet, entryOrbit Θ e = O := by rfl

/-- Row-coordinate stabilizer $\mathrm{Fix}_{\mathrm{row}}(e)$ of an entry triple `e`. -/
def fixRow {α : Type*} (e : Fin 3 → α) : Set (Paratopism α) :=
  {Θ | (Θ • e) 0 = e 0}

@[simp, grind =]
lemma mem_fixRow_iff {α : Type*} {e : Fin 3 → α} {Θ : Paratopism α} :
    Θ ∈ fixRow e ↔ (Θ • e) 0 = e 0 := by rfl

/-- Column-coordinate stabilizer $\mathrm{Fix}_{\mathrm{col}}(e)$ of an entry triple `e`. -/
def fixCol {α : Type*} (e : Fin 3 → α) : Set (Paratopism α) :=
  {Θ | (Θ • e) 1 = e 1}

@[simp, grind =]
lemma mem_fixCol_iff {α : Type*} {e : Fin 3 → α} {Θ : Paratopism α} :
    Θ ∈ fixCol e ↔ (Θ • e) 1 = e 1 := by rfl

/-- Symbol-coordinate stabilizer $\mathrm{Fix}_{\mathrm{sym}}(e)$ of an entry triple `e`. -/
def fixSym {α : Type*} (e : Fin 3 → α) : Set (Paratopism α) :=
  {Θ | (Θ • e) 2 = e 2}

@[simp, grind =]
lemma mem_fixSym_iff {α : Type*} {e : Fin 3 → α} {Θ : Paratopism α} :
    Θ ∈ fixSym e ↔ (Θ • e) 2 = e 2 := by rfl

end Papers.arxiv_2609_21532
