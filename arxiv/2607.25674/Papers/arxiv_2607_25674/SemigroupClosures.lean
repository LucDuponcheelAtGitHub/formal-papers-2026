module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Siejwa, "Closure operators on
   semilattice-ordered semigroups and spectrality of induced operations", arXiv:2607.25674 (v2),
   https://arxiv.org/abs/2607.25674. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2607_25674.InducedOperations
public import Mathlib.Order.SupClosed
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Downward-Join and Join-Radical Closures on Semilattice-Ordered Semigroups

This module formalizes Section 5, Subsections 5.0–5.2 (`\label{closures_on_semigroups}`,
`main.tex:493-617`) of Damian Siejwa, *Closure operators on semilattice-ordered semigroups and
spectrality of induced operations* (`arXiv:2607.25674v2`):

1. Classical closure operators on posets and semigroups: downward closure (`downwardClosure`),
   finite-join closure (`supClosure`), positive semigroup powers (`semigroupPow`) and radical
   closure (`radicalClosure`), comparison with ring-theoretic radical ideals
   (`radicalIdeal_carrier_eq`), and equivalence between order-compatibility and all closed subsets
   being downsets (`order_compatibility_is_equivalent_to_all_closed_subsets_being_down_sets`).
2. Subsection 5.1 — Downward-join closure (`djRel`, `downwardJoinClosure`), its join-semilattice
   congruence properties (`djRel_equivalence`, `djRel_sup`), explicit downward-of-joins
   description (`equivalent_form_of_downward_join_closure`), and algebraicity + multiplicativity
   (`downward_join_closure_is_algebraic`).
3. Subsection 5.2 — Join-radical closure: Calude's successive-power joins (`joinPow`), monotonicity
   (`power_proposition`), iterability (`product_of_powers`), join-radical closure
   (`joinRadicalClosure`), invariance of downsets (`join_radical_doesnt_change_downsets`),
   algebraicity (`join_radical_closure_is_algebraic`), and non-multiplicativity on `ℕ+` with `*`
   and `max` (`PNatMulMax`, `join_radical_closure_is_not_multiplicative`).

## Main declarations

- `Papers.«arxiv-2607.25674».downwardClosure`
- `Papers.«arxiv-2607.25674».semigroupPow`
- `Papers.«arxiv-2607.25674».radicalClosure`
- `Papers.«arxiv-2607.25674»`
  `.order_compatibility_is_equivalent_to_all_closed_subsets_being_down_sets`
- `Papers.«arxiv-2607.25674».djRel`
- `Papers.«arxiv-2607.25674».downwardJoinClosure`
- `Papers.«arxiv-2607.25674».equivalent_form_of_downward_join_closure`
- `Papers.«arxiv-2607.25674».downward_join_closure_is_algebraic`
- `Papers.«arxiv-2607.25674».joinPow`
- `Papers.«arxiv-2607.25674».power_proposition`
- `Papers.«arxiv-2607.25674».product_of_powers`
- `Papers.«arxiv-2607.25674».joinRadicalClosure`
- `Papers.«arxiv-2607.25674».join_radical_doesnt_change_downsets`
- `Papers.«arxiv-2607.25674».join_radical_closure_is_algebraic`
- `Papers.«arxiv-2607.25674».PNatMulMax`
- `Papers.«arxiv-2607.25674».join_radical_closure_is_not_multiplicative`

## Source correspondence

- `main.tex` (`arXiv:2607.25674v2`), Section 5.0–5.2
  (`\label{closures_on_semigroups}`, `main.tex:493-617`):
  - Downward, finite-join, and radical closures (`main.tex:503-515`): `downwardClosure`,
    `supClosure`, `semigroupPow`, `radicalClosure`.
  - Remark 5.1 (`main.tex:516-518`): `radicalIdeal_carrier_eq`.
  - Proposition 5.2 (`main.tex:519-526`,
    `\label{order_compatibility_is_equivalent_to_all_closed_subsets_being_down_sets}`):
    `order_compatibility_is_equivalent_to_all_closed_subsets_being_down_sets`.
  - Subsection 5.1 (`main.tex:527-534`): `djRel`, `djRel_equivalence`, `djRel_sup`,
    `downwardJoinClosure`.
  - Proposition 5.3 (`main.tex:535-546`, `\label{equivalent_form_of_downward_join_closure}`):
    `equivalent_form_of_downward_join_closure`, `downwardJoinClosure_eq_finsetSup'`.
  - Proposition 5.4 (`main.tex:548-555`, `\label{downward_join_closure_is_algebraic}`):
    `downward_join_closure_is_algebraic`.
  - Proposition 5.5 (`main.tex:562-576`, `\label{power_proposition}`): `power_proposition`.
  - Proposition 5.6 (`main.tex:578-590`, `\label{product_of_powers}`): `product_of_powers`.
  - Join-radical closure & Lemma 5.7 (`main.tex:591-601`,
    `\label{join_radical_doesnt_change_downsets}`): `joinRadicalClosure`,
    `join_radical_doesnt_change_downsets`.
  - Proposition 5.8 (`main.tex:603-612`, `\label{join_radical_closure_is_algebraic}`):
    `join_radical_closure_is_algebraic`.
  - Example 5.9 (`main.tex:613-616`, `\label{join_radical_closure_is_not_multiplicative}`):
    `PNatMulMax`, `join_radical_closure_is_not_multiplicative`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_25674

open Set
open scoped Pointwise

/-! ### Classical closure operators and order-compatibility -/

/-- Downward closure operator `A ↦ ↓A = {x ∈ S | ∃ a ∈ A, x ≤ a}` on subsets of a preordered
type `S`. -/
def downwardClosure {S : Type*} [Preorder S] : ClosureOperator (Set S) :=
  ClosureOperator.ofPred
    (fun A ↦ {x : S | ∃ a ∈ A, x ≤ a})
    IsLowerSet
    (fun _ a ha ↦ ⟨a, ha, le_rfl⟩)
    (fun _ _ _ hxy ⟨a, ha, hya⟩ ↦ ⟨a, ha, hxy.trans hya⟩)
    (fun _ _ hAB hB _ ⟨_, ha, hxa⟩ ↦ hB hxa (hAB ha))

@[simp]
theorem mem_downwardClosure_iff {S : Type*} [Preorder S] {A : Set S} {x : S} :
    x ∈ downwardClosure A ↔ ∃ a ∈ A, x ≤ a :=
  Iff.rfl

@[simp]
theorem downwardClosure_isClosed_iff {S : Type*} [Preorder S] {A : Set S} :
    downwardClosure.IsClosed A ↔ IsLowerSet A :=
  Iff.rfl

private lemma mem_supClosure_iff_finsetSup' {S : Type*} [SemilatticeSup S] {A : Set S} {x : S} :
    x ∈ supClosure A ↔ ∃ (t : Finset S) (ht : t.Nonempty), (t : Set S) ⊆ A ∧ t.sup' ht id = x :=
  Iff.rfl

/-- Zero-indexed positive power `x^{k + 1}` (`k : ℕ`) in a semigroup `S`. -/
def semigroupPowNat {S : Type*} [Semigroup S] (x : S) : ℕ → S
  | 0 => x
  | k + 1 => semigroupPowNat x k * x

private lemma semigroupPowNat_add {S : Type*} [Semigroup S] (x : S) (a b : ℕ) :
    semigroupPowNat x a * semigroupPowNat x b = semigroupPowNat x (a + b + 1) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    calc
      semigroupPowNat x a * (semigroupPowNat x b * x) =
          (semigroupPowNat x a * semigroupPowNat x b) * x := (mul_assoc _ _ _).symm
      _ = semigroupPowNat x (a + b + 1) * x := by rw [ih]
      _ = semigroupPowNat x (a + b + 1 + 1) := rfl
      _ = semigroupPowNat x (a + (b + 1) + 1) := by congr 1

/-- Positive integer power `x^n` (`n ∈ ℕ+`) in a semigroup `S`, defined recursively by `x^1 = x`
and `x^{n + 1} = x^n * x`. -/
def semigroupPow {S : Type*} [Semigroup S] (x : S) (n : ℕ+) : S :=
  semigroupPowNat x (n.1 - 1)

@[simp]
theorem semigroupPow_one {S : Type*} [Semigroup S] (x : S) : semigroupPow x 1 = x :=
  rfl

theorem semigroupPow_add {S : Type*} [Semigroup S] (x : S) (n m : ℕ+) :
    semigroupPow x (n + m) = semigroupPow x n * semigroupPow x m := by
  unfold semigroupPow
  rw [semigroupPowNat_add]
  congr 1
  have hn := n.pos
  have hm := m.pos
  change (n : ℕ) + (m : ℕ) - 1 = ((n : ℕ) - 1) + ((m : ℕ) - 1) + 1
  omega

theorem semigroupPow_mul {S : Type*} [Semigroup S] (x : S) (n m : ℕ+) :
    semigroupPow (semigroupPow x n) m = semigroupPow x (n * m) := by
  let succPNat : ℕ → ℕ+ := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
  have haux : ∀ k : ℕ, semigroupPowNat (semigroupPow x n) k =
      semigroupPow x (n * succPNat k) := by
    intro k
    induction k with
    | zero =>
      have h1 : succPNat 0 = 1 := rfl
      rw [h1, mul_one]
      rfl
    | succ k ih =>
      have hsplit : n * succPNat (k + 1) = n * succPNat k + n := by
        apply PNat.eq
        change (n : ℕ) * (k + 2) = (n : ℕ) * (k + 1) + (n : ℕ)
        ring
      calc
        semigroupPowNat (semigroupPow x n) (k + 1) =
            semigroupPowNat (semigroupPow x n) k * semigroupPow x n := rfl
        _ = semigroupPow x (n * succPNat k) * semigroupPow x n := by rw [ih]
        _ = semigroupPow x (n * succPNat k + n) := (semigroupPow_add _ _ _).symm
        _ = semigroupPow x (n * succPNat (k + 1)) := by rw [hsplit]
  have hm : succPNat (m.1 - 1) = m := by
    apply PNat.eq
    have hpos := m.pos
    change (m : ℕ) - 1 + 1 = (m : ℕ)
    omega
  calc
    semigroupPow (semigroupPow x n) m = semigroupPowNat (semigroupPow x n) (m.1 - 1) := rfl
    _ = semigroupPow x (n * succPNat (m.1 - 1)) := haux (m.1 - 1)
    _ = semigroupPow x (n * m) := by rw [hm]

/-- Radical closure operator `A ↦ √A = {x ∈ S | ∃ n ∈ ℕ+, x^n ∈ A}` on subsets of a semigroup
`S`. -/
def radicalClosure {S : Type*} [Semigroup S] : ClosureOperator (Set S) :=
  ClosureOperator.mk'
    (fun A ↦ {x : S | ∃ n : ℕ+, semigroupPow x n ∈ A})
    (fun _ _ hAB _ ⟨n, hn⟩ ↦ ⟨n, hAB hn⟩)
    (fun _ x hx ↦ ⟨1, hx⟩)
    (fun _ x ⟨n, m, hnm⟩ ↦ ⟨n * m, by rwa [← semigroupPow_mul]⟩)

@[simp]
theorem mem_radicalClosure_iff {S : Type*} [Semigroup S] {A : Set S} {x : S} :
    x ∈ radicalClosure A ↔ ∃ n : ℕ+, semigroupPow x n ∈ A :=
  Iff.rfl

private lemma semigroupPow_eq_pow {M : Type*} [Monoid M] (x : M) (n : ℕ+) :
    semigroupPow x n = x ^ (n : ℕ) := by
  have haux : ∀ k : ℕ, semigroupPowNat x k = x ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp [semigroupPowNat]
    | succ k ih => simp [semigroupPowNat, ih, pow_succ]
  have hn : n.1 - 1 + 1 = (n : ℕ) := Nat.sub_add_cancel n.pos
  calc
    semigroupPow x n = semigroupPowNat x (n.1 - 1) := rfl
    _ = x ^ (n.1 - 1 + 1) := haux (n.1 - 1)
    _ = x ^ (n : ℕ) := by rw [hn]

/-- For any ideal `J` of a commutative ring `R`, the carrier of its ring-theoretic radical
`J.radical` coincides with the semigroup radical `radicalClosure (J : Set R)` with respect to
multiplication. -/
theorem radicalIdeal_carrier_eq {R : Type*} [CommRing R] (J : Ideal R) :
    (J.radical : Set R) = radicalClosure (J : Set R) := by
  ext r
  simp only [SetLike.mem_coe, Ideal.mem_radical_iff, mem_radicalClosure_iff, semigroupPow_eq_pow]
  constructor
  · rintro ⟨n, hn⟩
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · refine ⟨1, ?_⟩
      rw [PNat.one_coe, pow_one]
      have h1 : (1 : R) ∈ J := by simpa using hn
      simpa using J.mul_mem_left r h1
    · exact ⟨⟨n, hpos⟩, hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨(n : ℕ), hn⟩

/-- In a semilattice-ordered semigroup `S` (and more generally any preordered type), a closure
operator `c` on `Set S` is order-compatible if and only if every `c`-closed subset of `S` is a
downset. -/
theorem order_compatibility_is_equivalent_to_all_closed_subsets_being_down_sets {S : Type*}
    [Preorder S] (c : ClosureOperator (Set S)) :
    IsOrderCompatibleClosure c ↔ ∀ A : Set S, c.IsClosed A → IsLowerSet A := by
  constructor
  · intro hcomp A hA y x hxy hyA
    have hx_sub : c ({x} : Set S) ⊆ A :=
      (hcomp hxy).trans ((c.monotone (Set.singleton_subset_iff.2 hyA)).trans hA.closure_eq.le)
    exact hx_sub (c.le_closure ({x} : Set S) (Set.mem_singleton x))
  · intro hdown x y hxy
    have hy_down : IsLowerSet (c ({y} : Set S)) := hdown _ (c.isClosed_closure _)
    have hy_mem : y ∈ c ({y} : Set S) := c.le_closure _ (Set.mem_singleton y)
    have hx_mem : x ∈ c ({y} : Set S) := hy_down hxy hy_mem
    exact (c.monotone (Set.singleton_subset_iff.2 hx_mem)).trans (c.idempotent _).le

/-! ### Subsection 5.1: Downward-join closure -/

/-- Congruence relation `C_A` associated with a subset `A ⊆ S` of a join-semilattice: equality when
`A = ∅`, and `∃ a ∈ supClosure A, x ⊔ a = y ⊔ a` when `A ≠ ∅`. -/
def djRel {S : Type*} [SemilatticeSup S] (A : Set S) (x y : S) : Prop :=
  (A = ∅ ∧ x = y) ∨ (A.Nonempty ∧ ∃ a ∈ supClosure A, x ⊔ a = y ⊔ a)

/-- For every subset `A ⊆ S`, `djRel A` is an equivalence relation on `S`. -/
theorem djRel_equivalence {S : Type*} [SemilatticeSup S] (A : Set S) :
    Equivalence (djRel A) where
  refl x := by
    by_cases hA : A.Nonempty
    · obtain ⟨a, ha⟩ := hA
      exact Or.inr ⟨⟨a, ha⟩, a, subset_supClosure ha, rfl⟩
    · exact Or.inl ⟨Set.not_nonempty_iff_eq_empty.1 hA, rfl⟩
  symm h := by
    rcases h with ⟨hA, hxy⟩ | ⟨hA, a, ha, hxy⟩
    · exact Or.inl ⟨hA, hxy.symm⟩
    · exact Or.inr ⟨hA, a, ha, hxy.symm⟩
  trans := by
    intro x y z h₁ h₂
    rcases h₁ with ⟨hA, rfl⟩ | ⟨hA, a, ha, hxy⟩
    · exact h₂
    · rcases h₂ with ⟨hA0, _⟩ | ⟨_, b, hb, hyz⟩
      · exact False.elim (hA.ne_empty hA0)
      · refine Or.inr ⟨hA, a ⊔ b, supClosed_supClosure ha hb, ?_⟩
        calc
          x ⊔ (a ⊔ b) = (x ⊔ a) ⊔ b := (sup_assoc x a b).symm
          _ = (y ⊔ a) ⊔ b := by rw [hxy]
          _ = (y ⊔ b) ⊔ a := by ac_rfl
          _ = (z ⊔ b) ⊔ a := by rw [hyz]
          _ = z ⊔ (a ⊔ b) := by ac_rfl

/-- For every subset `A ⊆ S`, `djRel A` is compatible with the join operation `⊔`, hence is a
join-semilattice congruence on `S`. -/
theorem djRel_sup {S : Type*} [SemilatticeSup S] {A : Set S} {x₁ x₂ y₁ y₂ : S}
    (hx : djRel A x₁ x₂) (hy : djRel A y₁ y₂) :
    djRel A (x₁ ⊔ y₁) (x₂ ⊔ y₂) := by
  rcases hx with ⟨hA, rfl⟩ | ⟨hA, a, ha, hxa⟩
  · rcases hy with ⟨_, rfl⟩ | ⟨hAne, _⟩
    · exact Or.inl ⟨hA, rfl⟩
    · exact False.elim (hAne.ne_empty hA)
  · rcases hy with ⟨hA0, _⟩ | ⟨_, b, hb, hyb⟩
    · exact False.elim (hA.ne_empty hA0)
    · refine Or.inr ⟨hA, a ⊔ b, supClosed_supClosure ha hb, ?_⟩
      calc
        (x₁ ⊔ y₁) ⊔ (a ⊔ b) = (x₁ ⊔ a) ⊔ (y₁ ⊔ b) := by ac_rfl
        _ = (x₂ ⊔ a) ⊔ (y₂ ⊔ b) := by rw [hxa, hyb]
        _ = (x₂ ⊔ y₂) ⊔ (a ⊔ b) := by ac_rfl

/-- Underlying map `A ↦ A^dj := {x ∈ S | ∃ a ∈ A^∨, djRel A x a}` of the downward-join closure. -/
def downwardJoinClosureFun {S : Type*} [SemilatticeSup S] (A : Set S) : Set S :=
  {x : S | ∃ a ∈ supClosure A, djRel A x a}

/-- Equivalence `{x ∈ S | ∃ a ∈ A^∨, (x, a) ∈ C_A} = {x ∈ S | ∃ a ∈ A^∨, x ⊔ a = a}`. -/
theorem downwardJoinClosureFun_eq {S : Type*} [SemilatticeSup S] (A : Set S) :
    downwardJoinClosureFun A = {x : S | ∃ a ∈ supClosure A, x ⊔ a = a} := by
  ext x
  constructor
  · rintro ⟨a, ha, (⟨hA0, _⟩ | ⟨_, b, hb, hxab⟩)⟩
    · subst hA0
      simp at ha
    · refine ⟨a ⊔ b, supClosed_supClosure ha hb, ?_⟩
      calc
        x ⊔ (a ⊔ b) = (x ⊔ b) ⊔ a := by ac_rfl
        _ = (a ⊔ b) ⊔ a := by rw [hxab]
        _ = (a ⊔ a) ⊔ b := by ac_rfl
        _ = a ⊔ b := by rw [sup_idem]
  · rintro ⟨a, ha, hxa⟩
    have hAne : A.Nonempty := by
      by_contra hA0
      rw [Set.not_nonempty_iff_eq_empty.1 hA0, supClosure_empty] at ha
      exact ha
    refine ⟨a, ha, Or.inr ⟨hAne, a, ha, ?_⟩⟩
    rw [hxa, sup_idem]

/-- Downward-join closure operator `A ↦ A^dj` on subsets of a join-semilattice `S`. -/
def downwardJoinClosure {S : Type*} [SemilatticeSup S] : ClosureOperator (Set S) :=
  ClosureOperator.mk'
    downwardJoinClosureFun
    (by
      intro A B hAB x hx
      rw [downwardJoinClosureFun_eq] at hx ⊢
      obtain ⟨a, ha, hxa⟩ := hx
      exact ⟨a, supClosure_mono hAB ha, hxa⟩)
    (by
      intro A x hx
      rw [downwardJoinClosureFun_eq]
      exact ⟨x, subset_supClosure hx, sup_idem x⟩)
    (by
      intro A x hx
      rw [downwardJoinClosureFun_eq] at hx ⊢
      obtain ⟨b, hb, hxb⟩ := hx
      have hsub : downwardJoinClosureFun A ⊆ {z : S | ∃ a ∈ supClosure A, z ≤ a} := by
        intro z hz
        rw [downwardJoinClosureFun_eq] at hz
        obtain ⟨a, ha, hza⟩ := hz
        exact ⟨a, ha, (le_iff_sup_eq_right z a).2 hza⟩
      have hclosed : SupClosed {z : S | ∃ a ∈ supClosure A, z ≤ a} := by
        rintro u ⟨a₁, ha₁, hua₁⟩ v ⟨a₂, ha₂, hva₂⟩
        exact ⟨a₁ ⊔ a₂, supClosed_supClosure ha₁ ha₂, sup_le_sup hua₁ hva₂⟩
      obtain ⟨a, ha, hba⟩ := supClosure_min hsub hclosed hb
      have hxa : x ≤ a := ((le_iff_sup_eq_right x b).2 hxb).trans hba
      exact ⟨a, ha, (le_iff_sup_eq_right x a).1 hxa⟩)

/-- For every subset `A ⊆ S`, `A^dj = ↓(A^∨)`. -/
theorem equivalent_form_of_downward_join_closure {S : Type*} [SemilatticeSup S] (A : Set S) :
    downwardJoinClosure A = downwardClosure (supClosure A) := by
  change downwardJoinClosureFun A = downwardClosure (supClosure A)
  rw [downwardJoinClosureFun_eq]
  ext x
  simp only [Set.mem_ofPred, mem_downwardClosure_iff, le_iff_sup_eq_right]

/-- Explicit finite-join description
`A^dj = {x ∈ S | ∃ (t : Finset S) (ht : t.Nonempty), ↑t ⊆ A ∧ x ≤ t.sup' ht id}`. -/
theorem downwardJoinClosure_eq_finsetSup' {S : Type*} [SemilatticeSup S] (A : Set S) :
    downwardJoinClosure A =
      {x : S | ∃ (t : Finset S) (ht : t.Nonempty), (t : Set S) ⊆ A ∧ x ≤ t.sup' ht id} := by
  rw [equivalent_form_of_downward_join_closure]
  ext x
  simp only [mem_downwardClosure_iff, mem_supClosure_iff_finsetSup', Set.mem_ofPred]
  constructor
  · rintro ⟨a, ⟨t, ht, htA, rfl⟩, hxa⟩
    exact ⟨t, ht, htA, hxa⟩
  · rintro ⟨t, ht, htA, hxt⟩
    exact ⟨t.sup' ht id, ⟨t, ht, htA, rfl⟩, hxt⟩

/-- A subset `A ⊆ S` is `downwardJoinClosure`-closed if and only if it is both a downset and closed
under finite joins. -/
theorem downwardJoinClosure_isClosed_iff {S : Type*} [SemilatticeSup S] {A : Set S} :
    downwardJoinClosure.IsClosed A ↔ IsLowerSet A ∧ SupClosed A := by
  change downwardJoinClosure A = A ↔ IsLowerSet A ∧ SupClosed A
  rw [equivalent_form_of_downward_join_closure]
  constructor
  · intro hA
    refine ⟨?_, ?_⟩
    · intro y x hxy hyA
      rw [← hA]
      exact ⟨y, subset_supClosure hyA, hxy⟩
    · intro x hx y hy
      rw [← hA]
      exact ⟨x ⊔ y, sup_mem_supClosure hx hy, le_rfl⟩
  · rintro ⟨hlow, hsup⟩
    apply Set.Subset.antisymm
    · rintro x ⟨a, ha, hxa⟩
      rw [hsup.supClosure_eq] at ha
      exact hlow hxa ha
    · intro x hx
      exact ⟨x, subset_supClosure hx, le_rfl⟩

private lemma mul_finsetSup' {S β : Type*} [Semigroup S] [SemilatticeSup S]
    [IsSemilatticeOrderedSemigroup S] (a : S) (G : Finset β) (hG : G.Nonempty) (g : β → S) :
    a * G.sup' hG g = G.sup' hG (fun b ↦ a * g b) := by
  classical
  induction hG using Finset.Nonempty.cons_induction with
  | singleton b => simp
  | cons b R hbR hRne ih =>
    rw [Finset.sup'_cons hRne, IsSemilatticeOrderedSemigroup.mul_sup, ih, Finset.sup'_cons hRne]

private lemma finsetSup'_mul {S α : Type*} [Semigroup S] [SemilatticeSup S]
    [IsSemilatticeOrderedSemigroup S] (F : Finset α) (hF : F.Nonempty) (f : α → S) (b : S) :
    F.sup' hF f * b = F.sup' hF (fun a ↦ f a * b) := by
  classical
  induction hF using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a R haR hRne ih =>
    rw [Finset.sup'_cons hRne, IsSemilatticeOrderedSemigroup.sup_mul, ih, Finset.sup'_cons hRne]

/-- In a semilattice-ordered semigroup `S`, the downward-join closure operator is both algebraic
and multiplicative. -/
theorem downward_join_closure_is_algebraic (S : Type*) [Semigroup S] [SemilatticeSup S]
    [IsSemilatticeOrderedSemigroup S] :
    IsAlgebraicClosure (downwardJoinClosure : ClosureOperator (Set S)) ∧
      IsMultiplicativeClosure (downwardJoinClosure : ClosureOperator (Set S)) := by
  refine ⟨?_, ?_⟩
  · intro A
    apply Set.Subset.antisymm
    · intro x hx
      rw [downwardJoinClosure_eq_finsetSup'] at hx
      obtain ⟨t, ht, htA, hxt⟩ := hx
      refine Set.mem_iUnion₂.2 ⟨t, htA, ?_⟩
      rw [downwardJoinClosure_eq_finsetSup']
      exact ⟨t, ht, Set.Subset.rfl, hxt⟩
    · exact Set.iUnion₂_subset fun F hFA ↦ downwardJoinClosure.monotone hFA
  · intro A B
    apply Set.Subset.antisymm
    · exact closure_mul_subset_closure_mul_closure downwardJoinClosure A B
    · have hclosed : downwardJoinClosure.IsClosed (downwardJoinClosure (A * B)) :=
        downwardJoinClosure.isClosed_closure (A * B)
      obtain ⟨hlow, hsup⟩ := downwardJoinClosure_isClosed_iff.1 hclosed
      have hprod_sub : downwardJoinClosure A * downwardJoinClosure B ⊆
          downwardJoinClosure (A * B) := by
        rintro _ ⟨u, hu, v, hv, rfl⟩
        rw [downwardJoinClosure_eq_finsetSup'] at hu hv
        obtain ⟨tA, htA, htA_sub, hutA⟩ := hu
        obtain ⟨tB, htB, htB_sub, hvtB⟩ := hv
        have huv : u * v ≤ tA.sup' htA id * tB.sup' htB id := mul_le_mul_of_le hutA hvtB
        have hdist : tA.sup' htA id * tB.sup' htB id =
            tA.sup' htA (fun a ↦ tB.sup' htB (fun b ↦ a * b)) := by
          rw [finsetSup'_mul]
          congr 1
          ext a
          exact mul_finsetSup' a tB htB id
        have hmem_sup : tA.sup' htA (fun a ↦ tB.sup' htB (fun b ↦ a * b)) ∈
            downwardJoinClosure (A * B) := by
          refine hsup.finsetSup'_mem htA fun a ha ↦ ?_
          refine hsup.finsetSup'_mem htB fun b hb ↦ ?_
          exact downwardJoinClosure.le_closure (A * B)
            (Set.mul_mem_mul (htA_sub ha) (htB_sub hb))
        exact hlow (hdist ▸ huv) hmem_sup
      exact downwardJoinClosure.closure_min hprod_sub hclosed

/-! ### Subsection 5.2: Join-radical closure -/

/-- Finite join `x^{a + 1} ⊔ x^{a + 2} ⊔ ... ⊔ x^{a + d + 1}` of `d + 1` consecutive powers. -/
def powSpanNat {S : Type*} [Semigroup S] [SemilatticeSup S] (x : S) (a : ℕ) : ℕ → S
  | 0 => semigroupPowNat x a
  | d + 1 => powSpanNat x a d ⊔ semigroupPowNat x (a + d + 1)

private lemma powSpanNat_le_iff {S : Type*} [Semigroup S] [SemilatticeSup S] (x : S) (a d : ℕ)
    (z : S) :
    powSpanNat x a d ≤ z ↔ ∀ i : ℕ, a ≤ i → i ≤ a + d → semigroupPowNat x i ≤ z := by
  induction d with
  | zero =>
    simp only [powSpanNat, Nat.add_zero]
    constructor
    · intro h i hai hia
      have hi_eq : i = a := by omega
      rwa [hi_eq]
    · intro h
      exact h a le_rfl le_rfl
  | succ d ih =>
    simp only [powSpanNat, sup_le_iff, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hai hile
      rcases Nat.eq_or_lt_of_le hile with rfl | hlt
      · exact h2
      · exact h1 i hai (by omega)
    · intro h
      exact ⟨fun i hai hile ↦ h i hai (by omega), h (a + d + 1) (by omega) (by omega)⟩

private lemma le_powSpanNat {S : Type*} [Semigroup S] [SemilatticeSup S] (x : S) {a d i : ℕ}
    (hai : a ≤ i) (hile : i ≤ a + d) : semigroupPowNat x i ≤ powSpanNat x a d :=
  (powSpanNat_le_iff x a d _).1 le_rfl i hai hile

private lemma mul_powSpanNat_left {S : Type*} [Semigroup S] [SemilatticeSup S]
    [IsSemilatticeOrderedSemigroup S] (x : S) (m b e : ℕ) :
    semigroupPowNat x m * powSpanNat x b e = powSpanNat x (m + b + 1) e := by
  induction e with
  | zero =>
    simp only [powSpanNat, semigroupPowNat_add]
  | succ e ihe =>
    rw [powSpanNat, IsSemilatticeOrderedSemigroup.mul_sup, ihe, semigroupPowNat_add]
    have hidx : m + (b + e + 1) + 1 = (m + b + 1) + e + 1 := by omega
    rw [hidx]
    rfl

private lemma powSpanNat_mul {S : Type*} [Semigroup S] [SemilatticeSup S]
    [IsSemilatticeOrderedSemigroup S] (x : S) (a d b e : ℕ) :
    powSpanNat x a d * powSpanNat x b e = powSpanNat x (a + b + 1) (d + e) := by
  have hiff : ∀ z : S, powSpanNat x a d * powSpanNat x b e ≤ z ↔
      ∀ i j : ℕ, a ≤ i → i ≤ a + d → b ≤ j → j ≤ b + e →
        semigroupPowNat x (i + j + 1) ≤ z := by
    induction d with
    | zero =>
      induction e with
      | zero =>
        intro z
        simp only [powSpanNat, semigroupPowNat_add, Nat.add_zero]
        constructor
        · intro h i j hai hia hbj hjb
          have hi_eq : i = a := by omega
          have hj_eq : j = b := by omega
          rwa [hi_eq, hj_eq]
        · intro h
          exact h a b le_rfl le_rfl le_rfl le_rfl
      | succ e ihe =>
        intro z
        simp only [powSpanNat, IsSemilatticeOrderedSemigroup.mul_sup, sup_le_iff]
        have ih' := ihe z
        simp only [powSpanNat] at ih'
        rw [ih', semigroupPowNat_add]
        constructor
        · rintro ⟨h1, h2⟩ i j hai hia hbj hjb
          have hi_eq : i = a := by omega
          subst hi_eq
          rcases Nat.eq_or_lt_of_le hjb with rfl | hlt
          · exact h2
          · exact h1 i j le_rfl (by omega) hbj (by omega)
        · intro h
          refine ⟨fun i j hai hia hbj hjb ↦ h i j hai hia hbj (by omega),
            h a (b + e + 1) le_rfl (by omega) (by omega) (by omega)⟩
    | succ d ihd =>
      intro z
      simp only [powSpanNat, IsSemilatticeOrderedSemigroup.sup_mul, sup_le_iff, ihd z]
      rw [mul_powSpanNat_left x (a + d + 1) b e, powSpanNat_le_iff]
      constructor
      · rintro ⟨h1, h2⟩ i j hai hile hbj hjle
        rcases Nat.eq_or_lt_of_le hile with rfl | hlt
        · exact h2 (a + d + 1 + j + 1) (by omega) (by omega)
        · exact h1 i j hai (by omega) hbj hjle
      · intro h
        refine ⟨fun i j hai hile hbj hjle ↦ h i j hai (by omega) hbj hjle,
          fun r hr1 hr2 ↦ ?_⟩
        have hex : r = (a + d + 1) + (r - (a + d + 2)) + 1 := by omega
        rw [hex]
        exact h (a + d + 1) (r - (a + d + 2)) (by omega) (by omega) (by omega) (by omega)
  have hiff2 : ∀ z : S, powSpanNat x a d * powSpanNat x b e ≤ z ↔
      powSpanNat x (a + b + 1) (d + e) ≤ z := by
    intro z
    rw [hiff z, powSpanNat_le_iff]
    constructor
    · intro h r hr1 hr2
      by_cases hcase : r ≤ a + d + b + 1
      · have hex : r = (r - b - 1) + b + 1 := by omega
        rw [hex]
        exact h (r - b - 1) b (by omega) (by omega) le_rfl (by omega)
      · have hex : r = (a + d) + (r - (a + d + 1)) + 1 := by omega
        rw [hex]
        exact h (a + d) (r - (a + d + 1)) (by omega) le_rfl (by omega) (by omega)
    · intro h i j hai hile hbj hjle
      exact h (i + j + 1) (by omega) (by omega)
  exact le_antisymm ((hiff2 _).2 le_rfl) ((hiff2 _).1 le_rfl)

private lemma semigroupPowNat_powSpanNat {S : Type*} [Semigroup S] [SemilatticeSup S]
    [IsSemilatticeOrderedSemigroup S] (x : S) (d k : ℕ) :
    semigroupPowNat (powSpanNat x 0 d) k = powSpanNat x k ((k + 1) * d) := by
  induction k with
  | zero =>
    simp [semigroupPowNat]
  | succ k ih =>
    calc
      semigroupPowNat (powSpanNat x 0 d) (k + 1) =
          semigroupPowNat (powSpanNat x 0 d) k * powSpanNat x 0 d := rfl
      _ = powSpanNat x k ((k + 1) * d) * powSpanNat x 0 d := by rw [ih]
      _ = powSpanNat x (k + 0 + 1) ((k + 1) * d + d) := powSpanNat_mul x k ((k + 1) * d) 0 d
      _ = powSpanNat x (k + 1) ((k + 2) * d) := by
        congr 1
        ring

/-- Finite join of successive positive powers `x^{(n)} := x^1 ⊔ x^2 ⊔ ... ⊔ x^n` (`n ∈ ℕ+`) in a
semigroup equipped with a join-semilattice operation. -/
def joinPow {S : Type*} [Semigroup S] [SemilatticeSup S] (x : S) (n : ℕ+) : S :=
  powSpanNat x 0 (n.1 - 1)

@[simp]
theorem joinPow_one {S : Type*} [Semigroup S] [SemilatticeSup S] (x : S) :
    joinPow x 1 = x :=
  rfl

/-- Every element `x` satisfies `x ≤ x^{(n)}` for all `n ∈ ℕ+`. -/
theorem self_le_joinPow {S : Type*} [Semigroup S] [SemilatticeSup S] (x : S) (n : ℕ+) :
    x ≤ joinPow x n :=
  le_powSpanNat x le_rfl (Nat.zero_le _)

/-- Universal property of `joinPow x n`: `x^{(n)} ≤ z` holds if and only if `x^i ≤ z` for all
`i ≤ n`. -/
theorem joinPow_le_iff {S : Type*} [Semigroup S] [SemilatticeSup S] (x : S) (n : ℕ+) (z : S) :
    joinPow x n ≤ z ↔ ∀ i : ℕ+, i ≤ n → semigroupPow x i ≤ z := by
  unfold joinPow
  rw [powSpanNat_le_iff]
  constructor
  · intro h i hin
    have hi : i.1 - 1 ≤ 0 + (n.1 - 1) := by
      have hle : i.1 ≤ n.1 := hin
      omega
    exact h (i.1 - 1) (Nat.zero_le _) hi
  · intro h k _ hk
    let i : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
    have hin : i ≤ n := by
      change k + 1 ≤ n.1
      have hn : 1 ≤ n.1 := n.pos
      omega
    simpa [semigroupPow, i] using h i hin

theorem semigroupPow_le_joinPow {S : Type*} [Semigroup S] [SemilatticeSup S] (x : S) {i n : ℕ+}
    (hi : i ≤ n) : semigroupPow x i ≤ joinPow x n :=
  (joinPow_le_iff x n _).1 le_rfl i hi

/-- In a semilattice-ordered semigroup, `x ≤ y` implies `x^n ≤ y^n` for every `n ∈ ℕ+`. -/
theorem semigroupPow_mono {S : Type*} [Semigroup S] [SemilatticeSup S]
    [IsSemilatticeOrderedSemigroup S] {x y : S} (hxy : x ≤ y) (n : ℕ+) :
    semigroupPow x n ≤ semigroupPow y n := by
  have haux : ∀ k : ℕ, semigroupPowNat x k ≤ semigroupPowNat y k := by
    intro k
    induction k with
    | zero => exact hxy
    | succ k ih => exact mul_le_mul_of_le ih hxy
  exact haux (n.1 - 1)

/-- In a semilattice-ordered semigroup, `x ≤ y` implies `x^{(n)} ≤ y^{(n)}` for every `n ∈ ℕ+`. -/
theorem power_proposition {S : Type*} [Semigroup S] [SemilatticeSup S]
    [IsSemilatticeOrderedSemigroup S] {x y : S} (hxy : x ≤ y) (n : ℕ+) :
    joinPow x n ≤ joinPow y n := by
  rw [joinPow_le_iff]
  intro i hi
  exact (semigroupPow_mono hxy i).trans (semigroupPow_le_joinPow y hi)

/-- In a semilattice-ordered semigroup, `(x^{(n)})^{(m)} = x^{(n * m)}` for all `x ∈ S` and
`n, m ∈ ℕ+`. -/
theorem product_of_powers {S : Type*} [Semigroup S] [SemilatticeSup S]
    [IsSemilatticeOrderedSemigroup S] (x : S) (n m : ℕ+) :
    joinPow (joinPow x n) m = joinPow x (n * m) := by
  have hiff : ∀ z : S, joinPow (joinPow x n) m ≤ z ↔ joinPow x (n * m) ≤ z := by
    intro z
    rw [joinPow_le_iff, joinPow_le_iff]
    constructor
    · intro h i hinm
      let kNat : ℕ := (i.1 - 1) / n.1
      let k : ℕ+ := ⟨kNat + 1, Nat.succ_pos kNat⟩
      have hkm : k ≤ m := by
        change (i.1 - 1) / n.1 + 1 ≤ m.1
        have hi_le : i.1 ≤ n.1 * m.1 := hinm
        have hi_pos : 1 ≤ i.1 := i.pos
        have hn_pos : 0 < n.1 := n.pos
        have hlt : i.1 - 1 < m.1 * n.1 := by rw [Nat.mul_comm]; omega
        have hdiv : (i.1 - 1) / n.1 < m.1 := (Nat.div_lt_iff_lt_mul hn_pos).2 hlt
        omega
      have hk_le : semigroupPow (joinPow x n) k ≤ z := h k hkm
      have hspan : semigroupPow (joinPow x n) k = powSpanNat x kNat ((kNat + 1) * (n.1 - 1)) := by
        simpa [semigroupPow, joinPow, k] using semigroupPowNat_powSpanNat x (n.1 - 1) kNat
      rw [hspan, powSpanNat_le_iff] at hk_le
      have h1 : kNat ≤ i.1 - 1 := Nat.div_le_self (i.1 - 1) n.1
      have h2 : i.1 - 1 ≤ kNat + (kNat + 1) * (n.1 - 1) := by
        have hmod : n.1 * kNat + (i.1 - 1) % n.1 = i.1 - 1 := Nat.div_add_mod (i.1 - 1) n.1
        have hlt_mod : (i.1 - 1) % n.1 < n.1 := Nat.mod_lt _ n.pos
        have hn_pos : 1 ≤ n.1 := n.pos
        have hrhs : kNat + (kNat + 1) * (n.1 - 1) = n.1 * kNat + (n.1 - 1) := by
          zify [hn_pos]
          ring
        rw [hrhs]
        omega
      exact hk_le (i.1 - 1) h1 h2
    · intro h k hkm
      have hspan : semigroupPow (joinPow x n) k =
          powSpanNat x (k.1 - 1) ((k.1 - 1 + 1) * (n.1 - 1)) := by
        simpa [semigroupPow, joinPow] using semigroupPowNat_powSpanNat x (n.1 - 1) (k.1 - 1)
      rw [hspan, powSpanNat_le_iff]
      intro r hr1 hr2
      let i : ℕ+ := ⟨r + 1, Nat.succ_pos r⟩
      have hinm : i ≤ n * m := by
        change r + 1 ≤ n.1 * m.1
        have hk_pos : 1 ≤ k.1 := k.pos
        have hn_pos : 1 ≤ n.1 := n.pos
        have hk_le : k.1 ≤ m.1 := hkm
        have hr_bound : r + 1 ≤ k.1 * n.1 := by
          have hk1 : k.1 - 1 + 1 = k.1 := Nat.sub_add_cancel hk_pos
          rw [hk1] at hr2
          zify [hk_pos, hn_pos] at hr2 ⊢
          ring_nf at hr2 ⊢
          omega
        have hkn_le : k.1 * n.1 ≤ n.1 * m.1 := by
          rw [Nat.mul_comm k.1 n.1]
          exact Nat.mul_le_mul_left n.1 hk_le
        omega
      simpa [semigroupPow, i] using h i hinm
  exact le_antisymm ((hiff _).2 le_rfl) ((hiff _).1 le_rfl)

/-- Join-radical closure operator `A ↦ √[∨] A := {x ∈ S | ∃ n ∈ ℕ+, x^{(n)} ∈ A}` on subsets of a
semilattice-ordered semigroup `S`. -/
def joinRadicalClosure {S : Type*} [Semigroup S] [SemilatticeSup S]
    [IsSemilatticeOrderedSemigroup S] : ClosureOperator (Set S) :=
  ClosureOperator.mk'
    (fun A ↦ {x : S | ∃ n : ℕ+, joinPow x n ∈ A})
    (fun _ _ hAB _ ⟨n, hn⟩ ↦ ⟨n, hAB hn⟩)
    (fun _ x hx ↦ ⟨1, hx⟩)
    (fun _ x ⟨n, m, hnm⟩ ↦ ⟨n * m, by rwa [← product_of_powers]⟩)

@[simp]
theorem mem_joinRadicalClosure_iff {S : Type*} [Semigroup S] [SemilatticeSup S]
    [IsSemilatticeOrderedSemigroup S] {A : Set S} {x : S} :
    x ∈ joinRadicalClosure A ↔ ∃ n : ℕ+, joinPow x n ∈ A :=
  Iff.rfl

/-- Every downset `A ⊆ S` in a semilattice-ordered semigroup satisfies `√[∨] A = A`. -/
theorem join_radical_doesnt_change_downsets {S : Type*} [Semigroup S] [SemilatticeSup S]
    [IsSemilatticeOrderedSemigroup S] {A : Set S} (hA : IsLowerSet A) :
    joinRadicalClosure A = A := by
  apply Set.Subset.antisymm
  · rintro x ⟨n, hn⟩
    exact hA (self_le_joinPow x n) hn
  · exact joinRadicalClosure.le_closure A

/-- In a semilattice-ordered semigroup `S`, the join-radical closure operator is algebraic. -/
theorem join_radical_closure_is_algebraic (S : Type*) [Semigroup S] [SemilatticeSup S]
    [IsSemilatticeOrderedSemigroup S] :
    IsAlgebraicClosure (joinRadicalClosure : ClosureOperator (Set S)) := by
  intro A
  apply Set.Subset.antisymm
  · rintro x ⟨n, hn⟩
    refine Set.mem_iUnion₂.2 ⟨{joinPow x n}, by simpa using hn, ?_⟩
    exact ⟨n, Finset.mem_coe.2 (Finset.mem_singleton_self _)⟩
  · exact Set.iUnion₂_subset fun F hFA ↦ joinRadicalClosure.monotone hFA

/-- Positive natural numbers `ℕ+` equipped with ordinary multiplication `*` and `x ⊔ y := max x y`.
-/
@[ext]
structure PNatMulMax where
  /-- Underlying positive natural number. -/
  val : ℕ+
  deriving DecidableEq

namespace PNatMulMax

/-- Construct an element of `PNatMulMax` from a positive natural number literal. -/
def ofPNat (n : ℕ+) : PNatMulMax := ⟨n⟩

instance instSemigroup : Semigroup PNatMulMax where
  mul x y := ⟨x.val * y.val⟩
  mul_assoc x y z := PNatMulMax.ext (mul_assoc x.val y.val z.val)

instance instSemilatticeSup : SemilatticeSup PNatMulMax where
  sup x y := ⟨max x.val y.val⟩
  le x y := x.val ≤ y.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := PNatMulMax.ext (le_antisymm h1 h2)
  le_sup_left x y := le_max_left x.val y.val
  le_sup_right x y := le_max_right x.val y.val
  sup_le _ _ _ := max_le

instance instIsSemilatticeOrderedSemigroup : IsSemilatticeOrderedSemigroup PNatMulMax where
  nonempty := ⟨⟨1⟩⟩
  mul_sup x y z := PNatMulMax.ext <| Subtype.ext <| by
    change (x.val : ℕ) * max (y.val : ℕ) (z.val : ℕ) =
      max ((x.val : ℕ) * (y.val : ℕ)) ((x.val : ℕ) * (z.val : ℕ))
    rcases le_total (y.val : ℕ) (z.val : ℕ) with hyz | hzy
    · rw [max_eq_right hyz, max_eq_right (Nat.mul_le_mul_left _ hyz)]
    · rw [max_eq_left hzy, max_eq_left (Nat.mul_le_mul_left _ hzy)]
  sup_mul x y z := PNatMulMax.ext <| Subtype.ext <| by
    change max (x.val : ℕ) (y.val : ℕ) * (z.val : ℕ) =
      max ((x.val : ℕ) * (z.val : ℕ)) ((y.val : ℕ) * (z.val : ℕ))
    rcases le_total (x.val : ℕ) (y.val : ℕ) with hxy | hyx
    · rw [max_eq_right hxy, max_eq_right (Nat.mul_le_mul_right _ hxy)]
    · rw [max_eq_left hyx, max_eq_left (Nat.mul_le_mul_right _ hyx)]

theorem eq_iff_val_coe {a b : PNatMulMax} : a = b ↔ (a.val : ℕ) = (b.val : ℕ) :=
  ⟨fun h ↦ by rw [h], fun h ↦ PNatMulMax.ext (PNat.eq h)⟩

theorem semigroupPow_val (x : PNatMulMax) (n : ℕ+) :
    (semigroupPow x n).val = ⟨(x.val : ℕ) ^ (n : ℕ), pow_pos x.val.pos (n : ℕ)⟩ := by
  have haux : ∀ k : ℕ, ((semigroupPowNat x k).val : ℕ) = (x.val : ℕ) ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp [semigroupPowNat]
    | succ k ih =>
      change ((semigroupPowNat x k).val : ℕ) * (x.val : ℕ) = (x.val : ℕ) ^ (k + 2)
      rw [ih, ← pow_succ]
  apply PNat.eq
  have hn : n.1 - 1 + 1 = (n : ℕ) := Nat.sub_add_cancel n.pos
  calc
    ((semigroupPow x n).val : ℕ) = ((semigroupPowNat x (n.1 - 1)).val : ℕ) := rfl
    _ = (x.val : ℕ) ^ (n.1 - 1 + 1) := haux (n.1 - 1)
    _ = (x.val : ℕ) ^ (n : ℕ) := by rw [hn]

theorem semigroupPow_coe (x : PNatMulMax) (n : ℕ+) :
    ((semigroupPow x n).val : ℕ) = (x.val : ℕ) ^ (n : ℕ) :=
  congrArg Subtype.val (semigroupPow_val x n)

/-- On `PNatMulMax`, `x^{(n)} = x^n` for all `x` and `n ∈ ℕ+`. -/
theorem joinPow_eq_semigroupPow (x : PNatMulMax) (n : ℕ+) :
    joinPow x n = semigroupPow x n := by
  apply le_antisymm
  · rw [joinPow_le_iff]
    intro i hi
    change ((semigroupPow x i).val : ℕ) ≤ ((semigroupPow x n).val : ℕ)
    rw [semigroupPow_coe, semigroupPow_coe]
    exact Nat.pow_le_pow_right x.val.pos hi
  · exact semigroupPow_le_joinPow x le_rfl

end PNatMulMax

private lemma pow_bounds_of_le_36 {x n : ℕ} (hn2 : 2 ≤ n) (hge2 : 2 ≤ x ^ n)
    (hle : x ^ n ≤ 36) : 2 ≤ x ∧ x ≤ 6 ∧ n ≤ 5 := by
  have hx2 : 2 ≤ x := by
    rcases x with _ | _ | x
    · rw [Nat.zero_pow (by omega : 0 < n)] at hge2; omega
    · simp at hge2
    · omega
  have hx6 : x ≤ 6 := by
    by_contra hgt
    have hx7 : 7 ≤ x := by omega
    have h49 : 49 ≤ x ^ n :=
      (by norm_num : 49 ≤ 7 ^ 2).trans
        ((Nat.pow_le_pow_left hx7 2).trans (Nat.pow_le_pow_right (by omega) hn2))
    omega
  have hn5 : n ≤ 5 := by
    by_contra hgt
    have hn6 : 6 ≤ n := by omega
    have h64 : 64 ≤ x ^ n :=
      (by norm_num : 64 ≤ 2 ^ 6).trans
        ((Nat.pow_le_pow_right (by decide) hn6).trans (Nat.pow_le_pow_left hx2 n))
    omega
  exact ⟨hx2, hx6, hn5⟩

private lemma pow_eq_cases {x n : ℕ} (hx2 : 2 ≤ x) (hx6 : x ≤ 6) (hn2 : 2 ≤ n) (hn5 : n ≤ 5) :
    (x ^ n = 4 → x = 2) ∧
      (x ^ n = 9 → x = 3) ∧
      (x ^ n = 36 → x = 6) ∧
      (x ^ n = 6 ∨ x ^ n = 12 ∨ x ^ n = 18 ∨ x ^ n = 36 → x = 6) := by
  have hx : x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by omega
  have hn : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    rcases hn with rfl | rfl | rfl | rfl <;> decide

private lemma pnatMulMax_rad_four :
    joinRadicalClosure ({(⟨⟨4, by decide⟩⟩ : PNatMulMax)} : Set PNatMulMax) =
      {⟨⟨2, by decide⟩⟩, ⟨⟨4, by decide⟩⟩} := by
  ext x
  simp only [mem_joinRadicalClosure_iff, PNatMulMax.joinPow_eq_semigroupPow,
    Set.mem_singleton_iff, Set.mem_insert_iff, PNatMulMax.eq_iff_val_coe,
    PNatMulMax.semigroupPow_coe]
  constructor
  · rintro ⟨n, hn⟩
    change (x.val : ℕ) ^ (n : ℕ) = 4 at hn
    have hpos : 1 ≤ (n : ℕ) := n.pos
    rcases eq_or_lt_of_le hpos with hn1 | hn2
    · rw [← hn1, pow_one] at hn; exact Or.inr hn
    · obtain ⟨hx2, hx6, hn5⟩ := pow_bounds_of_le_36 (x := (x.val : ℕ)) hn2 (by omega) (by omega)
      exact Or.inl ((pow_eq_cases hx2 hx6 hn2 hn5).1 hn)
  · rintro (hx2 | hx4)
    · exact ⟨⟨2, by decide⟩, by change (x.val : ℕ) ^ 2 = 4; rw [hx2]; rfl⟩
    · exact ⟨1, by change (x.val : ℕ) ^ 1 = 4; rw [hx4, pow_one]; rfl⟩

private lemma pnatMulMax_rad_nine :
    joinRadicalClosure ({(⟨⟨9, by decide⟩⟩ : PNatMulMax)} : Set PNatMulMax) =
      {⟨⟨3, by decide⟩⟩, ⟨⟨9, by decide⟩⟩} := by
  ext x
  simp only [mem_joinRadicalClosure_iff, PNatMulMax.joinPow_eq_semigroupPow,
    Set.mem_singleton_iff, Set.mem_insert_iff, PNatMulMax.eq_iff_val_coe,
    PNatMulMax.semigroupPow_coe]
  constructor
  · rintro ⟨n, hn⟩
    change (x.val : ℕ) ^ (n : ℕ) = 9 at hn
    have hpos : 1 ≤ (n : ℕ) := n.pos
    rcases eq_or_lt_of_le hpos with hn1 | hn2
    · rw [← hn1, pow_one] at hn; exact Or.inr hn
    · obtain ⟨hx2, hx6, hn5⟩ := pow_bounds_of_le_36 (x := (x.val : ℕ)) hn2 (by omega) (by omega)
      exact Or.inl ((pow_eq_cases hx2 hx6 hn2 hn5).2.1 hn)
  · rintro (hx3 | hx9)
    · exact ⟨⟨2, by decide⟩, by change (x.val : ℕ) ^ 2 = 9; rw [hx3]; rfl⟩
    · exact ⟨1, by change (x.val : ℕ) ^ 1 = 9; rw [hx9, pow_one]; rfl⟩

/-- Explicit computation on `PNatMulMax`: for `A = {4}` and `B = {9}`, `√[∨](A * B) = {6, 36}`
whereas `√[∨](√[∨] A * √[∨] B) = {6, 12, 18, 36}`, so `joinRadicalClosure` is not multiplicative. -/
theorem join_radical_closure_is_not_multiplicative :
    let p4 : PNatMulMax := ⟨⟨4, by decide⟩⟩
    let p6 : PNatMulMax := ⟨⟨6, by decide⟩⟩
    let p9 : PNatMulMax := ⟨⟨9, by decide⟩⟩
    let p12 : PNatMulMax := ⟨⟨12, by decide⟩⟩
    let p18 : PNatMulMax := ⟨⟨18, by decide⟩⟩
    let p36 : PNatMulMax := ⟨⟨36, by decide⟩⟩
    joinRadicalClosure (({p4} : Set PNatMulMax) * {p9}) = {p6, p36} ∧
      joinRadicalClosure (joinRadicalClosure ({p4} : Set PNatMulMax) *
        joinRadicalClosure ({p9} : Set PNatMulMax)) = {p6, p12, p18, p36} ∧
      ¬ IsMultiplicativeClosure (joinRadicalClosure : ClosureOperator (Set PNatMulMax)) := by
  intro p4 p6 p9 p12 p18 p36
  have h1 : joinRadicalClosure (({p4} : Set PNatMulMax) * {p9}) = {p6, p36} := by
    have hmul : ({p4} : Set PNatMulMax) * {p9} = {p36} := by
      rw [Set.singleton_mul_singleton]; rfl
    rw [hmul]
    ext x
    simp only [mem_joinRadicalClosure_iff, PNatMulMax.joinPow_eq_semigroupPow,
      Set.mem_singleton_iff, Set.mem_insert_iff, PNatMulMax.eq_iff_val_coe,
      PNatMulMax.semigroupPow_coe]
    constructor
    · rintro ⟨n, hn⟩
      change (x.val : ℕ) ^ (n : ℕ) = 36 at hn
      have hpos : 1 ≤ (n : ℕ) := n.pos
      rcases eq_or_lt_of_le hpos with hn1 | hn2
      · rw [← hn1, pow_one] at hn; exact Or.inr hn
      · obtain ⟨hx2, hx6, hn5⟩ := pow_bounds_of_le_36 (x := (x.val : ℕ)) hn2 (by omega) (by omega)
        exact Or.inl ((pow_eq_cases hx2 hx6 hn2 hn5).2.2.1 hn)
    · rintro (hx6 | hx36)
      · exact ⟨⟨2, by decide⟩, by change (x.val : ℕ) ^ 2 = 36; rw [hx6]; rfl⟩
      · exact ⟨1, by change (x.val : ℕ) ^ 1 = 36; rw [hx36, pow_one]; rfl⟩
  have h2 : joinRadicalClosure (joinRadicalClosure ({p4} : Set PNatMulMax) *
      joinRadicalClosure ({p9} : Set PNatMulMax)) = {p6, p12, p18, p36} := by
    rw [pnatMulMax_rad_four, pnatMulMax_rad_nine]
    have hprod : ({(⟨⟨2, by decide⟩⟩ : PNatMulMax), p4} : Set PNatMulMax) *
        {⟨⟨3, by decide⟩⟩, p9} = {p6, p12, p18, p36} := by
      ext z
      simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨a, rfl | rfl, b, rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨⟨⟨2, by decide⟩⟩, Or.inl rfl, ⟨⟨3, by decide⟩⟩, Or.inl rfl, rfl⟩
        · exact ⟨p4, Or.inr rfl, ⟨⟨3, by decide⟩⟩, Or.inl rfl, rfl⟩
        · exact ⟨⟨⟨2, by decide⟩⟩, Or.inl rfl, p9, Or.inr rfl, rfl⟩
        · exact ⟨p4, Or.inr rfl, p9, Or.inr rfl, rfl⟩
    rw [hprod]
    apply Set.Subset.antisymm
    · rintro x ⟨n, hn⟩
      simp only [PNatMulMax.joinPow_eq_semigroupPow, Set.mem_insert_iff,
        Set.mem_singleton_iff, PNatMulMax.eq_iff_val_coe,
        PNatMulMax.semigroupPow_coe] at hn ⊢
      change (x.val : ℕ) ^ (n : ℕ) = 6 ∨ (x.val : ℕ) ^ (n : ℕ) = 12 ∨
        (x.val : ℕ) ^ (n : ℕ) = 18 ∨ (x.val : ℕ) ^ (n : ℕ) = 36 at hn
      have hpos : 1 ≤ (n : ℕ) := n.pos
      rcases eq_or_lt_of_le hpos with hn1 | hn2
      · rw [← hn1, pow_one] at hn; exact hn
      · have hge2 : 2 ≤ (x.val : ℕ) ^ (n : ℕ) := by omega
        have hle36 : (x.val : ℕ) ^ (n : ℕ) ≤ 36 := by omega
        obtain ⟨hx2, hx6, hn5⟩ := pow_bounds_of_le_36 hn2 hge2 hle36
        exact Or.inl ((pow_eq_cases hx2 hx6 hn2 hn5).2.2.2 hn)
    · exact joinRadicalClosure.le_closure _
  refine ⟨h1, h2, ?_⟩
  intro hmult
  have heq := hmult ({p4} : Set PNatMulMax) {p9}
  rw [h1, h2] at heq
  have hp12_mem : p12 ∈ ({p6, p36} : Set PNatMulMax) := by
    rw [heq]
    exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  rcases hp12_mem with h6 | h36
  · exact absurd (congrArg (fun z : PNatMulMax ↦ (z.val : ℕ)) h6) (by decide)
  · have h36' : p12 = p36 := Set.mem_singleton_iff.1 h36
    exact absurd (congrArg (fun z : PNatMulMax ↦ (z.val : ℕ)) h36') (by decide)

end Papers.arxiv_2607_25674
