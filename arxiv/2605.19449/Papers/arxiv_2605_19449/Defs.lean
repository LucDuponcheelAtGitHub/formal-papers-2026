module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Stefan Weltge and Konrad Zyhalko,
"On the number of finite additive 2-bases", arXiv:2605.19449 (v2),
https://arxiv.org/abs/2605.19449v2. Original paper copyright (c) 2026 Stefan Weltge and
Konrad Zyhalko, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Additive.PostageStamp
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Finite Additive 2-Bases, Almost-2-Bases, and Stepwise Recurrence

This module formalizes the foundational definitions, completion construction, OEIS A066062
small-value checks, and exact one-step recurrence for finite additive 2-bases from
Stefan Weltge and Konrad Zyhalko, *On the number of finite additive 2-bases*
(`arXiv:2605.19449v2`):

1. **Additive 2-bases (`Finset.IsAddTwoBase`) and family $\Gamma(n)$ (`Finset.addTwoBases`)**:
   subsets $X \subseteq \{0, 1, \dots, n\}$ satisfying $\{0, 1, \dots, n\} \subseteq X + X$,
   decidability, bridge to `Finset.IsAddBasisOfOrder 2 n` on `Finset ℤ`, basic cardinality bounds,
   and exact counts for $n \in \{0, 1, 2, 3, 4\}$ (OEIS A066062: $1, 1, 2, 3, 6$).
2. **Almost-2-bases $\Gamma'(n)$ (`Finset.almostAddTwoBases`) and completion map
   (`Finset.addTwoBaseCompletion`)**: subsets $X \subseteq \{0, 1, \dots, n\}$ failing to generate
   at most $20$ integers in $\{0, 1, \dots, n\}$, together with the completion
   $X \cup (\{0, 1, \dots, n\} \setminus (X + X)) \in \Gamma(n)$ and its set-difference recovery
   properties.
3. **Exact recurrence and relative growth ratio $\delta(n)$ (`Finset.addTwoBasesDelta`)**:
   partition of $\Gamma(n + 1)$ according to membership of $n + 1$, the additive recurrence for
   $|\Gamma(n + 1)|$, antitonicity of $n \mapsto |\Gamma(n)| / 2^n$, and the multiplicative
   telescoping identity over `Finset.Ico n₀ n`.

## Main declarations

* `Finset.IsAddTwoBase`, `Finset.instDecidablePredIsAddTwoBase`, `Finset.isAddTwoBase_def`,
  `Finset.isAddTwoBase_iff`, `Finset.IsAddTwoBase.subset_Iic`,
  `Finset.IsAddTwoBase.Iic_subset_add_self`, `Finset.IsAddTwoBase.zero_mem`,
  `Finset.IsAddTwoBase.nonempty`, `Finset.isAddTwoBase_Iic`, `Finset.not_isAddTwoBase_empty`,
  `Finset.isAddTwoBase_iff_isAddBasisOfOrder_two`: additive 2-bases for $n$ and bridge to integer
  additive bases of order $2$.
* `Finset.addTwoBases`, `Finset.addTwoBases_def`, `Finset.mem_addTwoBases`,
  `Finset.Iic_mem_addTwoBases`, `Finset.addTwoBases_nonempty`, `Finset.card_addTwoBases_pos`,
  `Finset.card_addTwoBases_ne_zero`, `Finset.card_addTwoBases_le`, `Finset.addTwoBases_zero`,
  `Finset.card_addTwoBases_zero`, `Finset.card_addTwoBases_one`, `Finset.card_addTwoBases_two`,
  `Finset.card_addTwoBases_three`, `Finset.card_addTwoBases_four`: the finite family $\Gamma(n)$ of
  all additive 2-bases for $n$.
* `Finset.almostAddTwoBases`, `Finset.almostAddTwoBases_def`, `Finset.mem_almostAddTwoBases`,
  `Finset.almostAddTwoBases_zero`, `Finset.card_almostAddTwoBases_zero`,
  `Finset.addTwoBaseCompletion`, `Finset.addTwoBaseCompletion_def`,
  `Finset.subset_addTwoBaseCompletion`, `Finset.addTwoBaseCompletion_sdiff_subset`,
  `Finset.addTwoBaseCompletion_sdiff_subset_Iic`, `Finset.card_addTwoBaseCompletion_sdiff_le`,
  `Finset.sdiff_sdiff_addTwoBaseCompletion`, `Finset.addTwoBaseCompletion_mem_addTwoBases`:
  the family $\Gamma'(n)$ of subsets missing at most $20$ sums and its completion into $\Gamma(n)$.
* `Finset.filter_mem_addTwoBases_succ`, `Finset.filter_notMem_addTwoBases_succ`,
  `Finset.card_addTwoBases_succ`, `Finset.card_addTwoBases_succ_le`,
  `Finset.antitone_card_addTwoBases_div_two_pow`, `Finset.addTwoBasesDelta`,
  `Finset.addTwoBasesDelta_def`, `Finset.addTwoBasesDelta_nonneg`,
  `Finset.addTwoBasesDelta_le_one`, `Finset.one_sub_addTwoBasesDelta`,
  `Finset.card_filter_notMem_addTwoBases_le`, `Finset.card_addTwoBases_succ_real`,
  `Finset.card_addTwoBases_eq_mul_prod_Ico`: stepwise recurrence for $|\Gamma(n + 1)|$ and
  product formula in terms of $\delta(n)$.

## Source correspondence

* Section 1 (`arXiv:2605.19449v2`, lines 33–40): `Finset.IsAddTwoBase`, `Finset.addTwoBases`,
  `Finset.isAddTwoBase_iff_isAddBasisOfOrder_two`, `Finset.addTwoBases_zero`,
  `Finset.card_addTwoBases_zero`, `Finset.card_addTwoBases_one`, `Finset.card_addTwoBases_two`,
  `Finset.card_addTwoBases_three`, `Finset.card_addTwoBases_four`.
* Section 2, proof of `\label{lemFirstLowerBound}` (`arXiv:2605.19449v2`, lines 101–114):
  `Finset.almostAddTwoBases`, `Finset.addTwoBaseCompletion`,
  `Finset.card_addTwoBaseCompletion_sdiff_le`, `Finset.sdiff_sdiff_addTwoBaseCompletion`,
  `Finset.addTwoBaseCompletion_mem_addTwoBases`.
* Section 2, `\label{lemRecurrence}` (`arXiv:2605.19449v2`, lines 122–140):
  `Finset.filter_mem_addTwoBases_succ`, `Finset.filter_notMem_addTwoBases_succ`,
  `Finset.card_addTwoBases_succ`, `Finset.card_addTwoBases_succ_le`,
  `Finset.antitone_card_addTwoBases_div_two_pow`.
* Section 2, `\label{eqRecurrenceDelta}` and telescoping product (`arXiv:2605.19449v2`,
  lines 143–156, 180–182): `Finset.addTwoBasesDelta`, `Finset.one_sub_addTwoBasesDelta`,
  `Finset.card_filter_notMem_addTwoBases_le`, `Finset.card_addTwoBases_succ_real`,
  `Finset.card_addTwoBases_eq_mul_prod_Ico`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Finset

/-! ### Additive 2-bases for `{0, ..., n}` -/

/-- A finite set `X : Finset ℕ` is an *additive 2-base* for `n` if `X ⊆ {0, ..., n}` and every
integer in `{0, ..., n}` belongs to the pointwise sumset `X + X`. -/
def IsAddTwoBase (n : ℕ) (X : Finset ℕ) : Prop :=
  X ⊆ Finset.Iic n ∧ Finset.Iic n ⊆ X + X

/-- Decidability of `Finset.IsAddTwoBase n` via finite subset testing on `Finset ℕ`. -/
instance instDecidablePredIsAddTwoBase (n : ℕ) : DecidablePred (IsAddTwoBase n) :=
  fun X ↦ inferInstanceAs (Decidable (X ⊆ Finset.Iic n ∧ Finset.Iic n ⊆ X + X))

/-- Definitional unfolding of `Finset.IsAddTwoBase`. -/
theorem isAddTwoBase_def (n : ℕ) (X : Finset ℕ) :
    X.IsAddTwoBase n ↔ X ⊆ Finset.Iic n ∧ Finset.Iic n ⊆ X + X :=
  Iff.rfl

/-- Characterization of `Finset.IsAddTwoBase` with implicit parameters. -/
@[grind =]
theorem isAddTwoBase_iff {n : ℕ} {X : Finset ℕ} :
    X.IsAddTwoBase n ↔ X ⊆ Finset.Iic n ∧ Finset.Iic n ⊆ X + X :=
  Iff.rfl

/-- Every additive 2-base for `n` is contained in `Finset.Iic n`. -/
theorem IsAddTwoBase.subset_Iic {n : ℕ} {X : Finset ℕ} (hX : X.IsAddTwoBase n) :
    X ⊆ Finset.Iic n :=
  hX.1

/-- The sumset `X + X` of an additive 2-base `X` for `n` covers `Finset.Iic n`. -/
theorem IsAddTwoBase.Iic_subset_add_self {n : ℕ} {X : Finset ℕ} (hX : X.IsAddTwoBase n) :
    Finset.Iic n ⊆ X + X :=
  hX.2

/-- Every additive 2-base `X` for `n` contains `0`. -/
theorem IsAddTwoBase.zero_mem {n : ℕ} {X : Finset ℕ} (hX : X.IsAddTwoBase n) : 0 ∈ X := by
  have h0 : 0 ∈ X + X := hX.Iic_subset_add_self (Finset.mem_Iic.mpr (Nat.zero_le n))
  obtain ⟨a, ha, b, _, hab⟩ := Finset.mem_add.mp h0
  obtain rfl : a = 0 := by omega
  exact ha

/-- Every additive 2-base `X` for `n` is nonempty. -/
theorem IsAddTwoBase.nonempty {n : ℕ} {X : Finset ℕ} (hX : X.IsAddTwoBase n) : X.Nonempty :=
  ⟨0, hX.zero_mem⟩

/-- The full interval `Finset.Iic n = {0, ..., n}` is an additive 2-base for `n`. -/
@[simp]
theorem isAddTwoBase_Iic (n : ℕ) : (Finset.Iic n).IsAddTwoBase n :=
  ⟨Subset.rfl, fun k hk ↦
    Finset.mem_add.mpr ⟨k, hk, 0, Finset.mem_Iic.mpr (Nat.zero_le n), Nat.add_zero k⟩⟩

/-- The empty finset is never an additive 2-base for `n`. -/
@[simp]
theorem not_isAddTwoBase_empty (n : ℕ) : ¬ (∅ : Finset ℕ).IsAddTwoBase n :=
  fun h ↦ Finset.notMem_empty 0 h.zero_mem

/-- Equivalence between `Finset.IsAddTwoBase n X` on `Finset ℕ` and being a subset of
`Finset.Iic n` whose integer image `X.map Nat.castEmbedding` is an additive basis of order `2`
for `n`. -/
theorem isAddTwoBase_iff_isAddBasisOfOrder_two {n : ℕ} {X : Finset ℕ} :
    X.IsAddTwoBase n ↔ X ⊆ Finset.Iic n ∧ (X.map Nat.castEmbedding).IsAddBasisOfOrder 2 n := by
  rw [isAddTwoBase_def, isAddBasisOfOrder_def, two_nsmul]
  refine and_congr_right' ⟨fun h z hz ↦ ?_, fun h k hk ↦ ?_⟩
  · rw [Finset.mem_Icc] at hz
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz.1
    have hk : k ∈ X + X := h (Finset.mem_Iic.mpr (Int.ofNat_le.mp hz.2))
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hk
    exact Finset.mem_add.mpr
      ⟨a, Finset.mem_map.mpr ⟨a, ha, rfl⟩, b, Finset.mem_map.mpr ⟨b, hb, rfl⟩, Nat.cast_add a b⟩
  · have hkZ : (k : ℤ) ∈ X.map Nat.castEmbedding + X.map Nat.castEmbedding :=
      h (Finset.mem_Icc.mpr ⟨Int.natCast_nonneg k, Int.ofNat_le.mpr (Finset.mem_Iic.mp hk)⟩)
    obtain ⟨za, hza, zb, hzb, hsum⟩ := Finset.mem_add.mp hkZ
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hza
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hzb
    simp only [Nat.castEmbedding_apply] at hsum
    have hab : a + b = k := by exact_mod_cast hsum
    exact Finset.mem_add.mpr ⟨a, ha, b, hb, hab⟩

/-! ### Family `Finset.addTwoBases` of all additive 2-bases for `n` -/

/-- The family $\Gamma(n)$ of all additive 2-bases `X ⊆ {0, ..., n}` for `n`. -/
def addTwoBases (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Iic n).powerset.filter (IsAddTwoBase n)

/-- Definitional unfolding of `Finset.addTwoBases`. -/
theorem addTwoBases_def (n : ℕ) :
    addTwoBases n = (Finset.Iic n).powerset.filter (IsAddTwoBase n) :=
  rfl

/-- Membership in `Finset.addTwoBases n` is equivalent to `Finset.IsAddTwoBase n`. -/
@[simp, grind =]
theorem mem_addTwoBases {n : ℕ} {X : Finset ℕ} :
    X ∈ addTwoBases n ↔ X.IsAddTwoBase n := by
  rw [addTwoBases_def, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.subset_Iic, h⟩⟩

/-- The full interval `Finset.Iic n` belongs to `Finset.addTwoBases n`. -/
theorem Iic_mem_addTwoBases (n : ℕ) : Finset.Iic n ∈ addTwoBases n :=
  mem_addTwoBases.mpr (isAddTwoBase_Iic n)

/-- For every `n : ℕ`, the family `Finset.addTwoBases n` of additive 2-bases is nonempty. -/
theorem addTwoBases_nonempty (n : ℕ) : (addTwoBases n).Nonempty :=
  ⟨Finset.Iic n, Iic_mem_addTwoBases n⟩

/-- For every `n : ℕ`, the number `#(addTwoBases n)` of additive 2-bases is positive. -/
theorem card_addTwoBases_pos (n : ℕ) : 0 < #(addTwoBases n) :=
  Finset.card_pos.mpr (addTwoBases_nonempty n)

/-- For every `n : ℕ`, the number `#(addTwoBases n)` of additive 2-bases is nonzero. -/
theorem card_addTwoBases_ne_zero (n : ℕ) : #(addTwoBases n) ≠ 0 :=
  (card_addTwoBases_pos n).ne'

/-- Trivial powerset upper bound `#(addTwoBases n) ≤ 2 ^ (n + 1)`. -/
theorem card_addTwoBases_le (n : ℕ) : #(addTwoBases n) ≤ 2 ^ (n + 1) := by
  rw [addTwoBases_def]
  calc
    #((Finset.Iic n).powerset.filter (IsAddTwoBase n))
      ≤ #((Finset.Iic n).powerset) := Finset.card_filter_le _ _
    _ = 2 ^ #(Finset.Iic n) := Finset.card_powerset _
    _ = 2 ^ (n + 1) := by rw [Nat.card_Iic]

/-- The unique additive 2-base for `0` is `{0}`. -/
theorem addTwoBases_zero : addTwoBases 0 = {{0}} := by decide

/-- There is `1` additive 2-base for `0` (OEIS A066062). -/
@[simp]
theorem card_addTwoBases_zero : #(addTwoBases 0) = 1 := by decide

/-- There is `1` additive 2-base for `1`, namely `{0, 1}` (OEIS A066062). -/
theorem card_addTwoBases_one : #(addTwoBases 1) = 1 := by decide

/-- There are `2` additive 2-bases for `2`, namely `{0, 1}` and `{0, 1, 2}` (OEIS A066062). -/
theorem card_addTwoBases_two : #(addTwoBases 2) = 2 := by decide

/-- There are `3` additive 2-bases for `3`, namely `{0, 1, 2}`, `{0, 1, 3}`, and `{0, 1, 2, 3}`
(OEIS A066062). -/
theorem card_addTwoBases_three : #(addTwoBases 3) = 3 := by decide

/-- There are `6` additive 2-bases for `4` (OEIS A066062). -/
theorem card_addTwoBases_four : #(addTwoBases 4) = 6 := by decide

/-! ### Almost-2-bases and completion into an additive 2-base -/

/-- The family $\Gamma'(n)$ of subsets `X ⊆ {0, ..., n}` failing to generate at most `20` elements
of `{0, ..., n}` in `X + X`. -/
def almostAddTwoBases (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Iic n).powerset.filter fun X ↦ #(Finset.Iic n \ (X + X)) ≤ 20

/-- Definitional unfolding of `Finset.almostAddTwoBases`. -/
theorem almostAddTwoBases_def (n : ℕ) :
    almostAddTwoBases n =
      (Finset.Iic n).powerset.filter fun X ↦ #(Finset.Iic n \ (X + X)) ≤ 20 :=
  rfl

/-- Characterization of membership in `Finset.almostAddTwoBases n`. -/
@[simp, grind =]
theorem mem_almostAddTwoBases {n : ℕ} {X : Finset ℕ} :
    X ∈ almostAddTwoBases n ↔ X ⊆ Finset.Iic n ∧ #(Finset.Iic n \ (X + X)) ≤ 20 := by
  rw [almostAddTwoBases_def, Finset.mem_filter, Finset.mem_powerset]

/-- For `n = 0`, both subsets `∅` and `{0}` belong to `Finset.almostAddTwoBases 0`. -/
theorem almostAddTwoBases_zero : almostAddTwoBases 0 = {∅, {0}} := by decide

/-- The family `Finset.almostAddTwoBases 0` has cardinality `2`. -/
@[simp]
theorem card_almostAddTwoBases_zero : #(almostAddTwoBases 0) = 2 := by decide

/-- Completion of a subset `X : Finset ℕ` at level `n` obtained by adjoining all elements of
`{0, ..., n}` not yet represented in `X + X`. -/
def addTwoBaseCompletion (n : ℕ) (X : Finset ℕ) : Finset ℕ :=
  X ∪ (Finset.Iic n \ (X + X))

/-- Definitional unfolding of `Finset.addTwoBaseCompletion`. -/
theorem addTwoBaseCompletion_def (n : ℕ) (X : Finset ℕ) :
    addTwoBaseCompletion n X = X ∪ (Finset.Iic n \ (X + X)) :=
  rfl

/-- Every set `X` is contained in its completion `Finset.addTwoBaseCompletion n X`. -/
theorem subset_addTwoBaseCompletion (n : ℕ) (X : Finset ℕ) :
    X ⊆ addTwoBaseCompletion n X :=
  Finset.subset_union_left

/-- The elements adjoined by `Finset.addTwoBaseCompletion n X` lie in `Finset.Iic n \ (X + X)`. -/
theorem addTwoBaseCompletion_sdiff_subset (n : ℕ) (X : Finset ℕ) :
    addTwoBaseCompletion n X \ X ⊆ Finset.Iic n \ (X + X) := by
  intro a ha
  rw [addTwoBaseCompletion_def, Finset.mem_sdiff, Finset.mem_union] at ha
  exact ha.1.resolve_left ha.2

/-- The elements adjoined by `Finset.addTwoBaseCompletion n X` lie in `Finset.Iic n`. -/
theorem addTwoBaseCompletion_sdiff_subset_Iic (n : ℕ) (X : Finset ℕ) :
    addTwoBaseCompletion n X \ X ⊆ Finset.Iic n :=
  (addTwoBaseCompletion_sdiff_subset n X).trans Finset.sdiff_subset

/-- If `X ∈ almostAddTwoBases n`, then `Finset.addTwoBaseCompletion n X` adjoins at most `20`
elements to `X`. -/
theorem card_addTwoBaseCompletion_sdiff_le {n : ℕ} {X : Finset ℕ}
    (hX : X ∈ almostAddTwoBases n) :
    #(addTwoBaseCompletion n X \ X) ≤ 20 :=
  (Finset.card_le_card (addTwoBaseCompletion_sdiff_subset n X)).trans
    (mem_almostAddTwoBases.mp hX).2

/-- Recovering `X` from its completion `Y = addTwoBaseCompletion n X` and its adjoined set
`Y \ X`. -/
theorem sdiff_sdiff_addTwoBaseCompletion (n : ℕ) (X : Finset ℕ) :
    addTwoBaseCompletion n X \ (addTwoBaseCompletion n X \ X) = X :=
  sdiff_sdiff_eq_self (subset_addTwoBaseCompletion n X)

/-- Adjoining `Finset.Iic n \ (X + X)` to any subset `X ⊆ Finset.Iic n` yields an additive 2-base
for `n`. -/
theorem addTwoBaseCompletion_mem_addTwoBases {n : ℕ} {X : Finset ℕ} (hX : X ⊆ Finset.Iic n) :
    addTwoBaseCompletion n X ∈ addTwoBases n := by
  rw [mem_addTwoBases, isAddTwoBase_def]
  have h0_mem : 0 ∈ addTwoBaseCompletion n X := by
    rw [addTwoBaseCompletion_def, Finset.mem_union]
    by_cases h0X : 0 ∈ X
    · exact Or.inl h0X
    · refine Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le n), fun hsum ↦ ?_⟩)
      obtain ⟨a, ha, b, _, hab⟩ := Finset.mem_add.mp hsum
      obtain rfl : a = 0 := by omega
      exact h0X ha
  refine ⟨Finset.union_subset hX Finset.sdiff_subset, fun k hk ↦ ?_⟩
  by_cases hkX : k ∈ X + X
  · exact Finset.add_subset_add
      (subset_addTwoBaseCompletion n X) (subset_addTwoBaseCompletion n X) hkX
  · have hk_mem : k ∈ addTwoBaseCompletion n X := by
      rw [addTwoBaseCompletion_def]
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hk, hkX⟩)
    exact Finset.mem_add.mpr ⟨k, hk_mem, 0, h0_mem, Nat.add_zero k⟩

/-! ### Stepwise recurrence for `Finset.addTwoBases` and relative growth ratio -/

/-- The additive 2-bases for `n + 1` that contain `n + 1` are precisely the sets `insert (n + 1) X`
for `X ∈ addTwoBases n`. -/
theorem filter_mem_addTwoBases_succ (n : ℕ) :
    {X ∈ addTwoBases (n + 1) | n + 1 ∈ X} = (addTwoBases n).image (insert (n + 1)) := by
  ext Y
  simp only [Finset.mem_filter, mem_addTwoBases, Finset.mem_image]
  constructor
  · rintro ⟨hY, hn1⟩
    refine ⟨Y.erase (n + 1), ⟨?_, ?_⟩, Finset.insert_erase hn1⟩
    · intro x hx
      obtain ⟨hne, hxY⟩ := Finset.mem_erase.mp hx
      have hle : x ≤ n + 1 := Finset.mem_Iic.mp (hY.subset_Iic hxY)
      exact Finset.mem_Iic.mpr (by omega)
    · intro k hk
      have hk_le : k ≤ n := Finset.mem_Iic.mp hk
      have hk_sum : k ∈ Y + Y :=
        hY.Iic_subset_add_self (Finset.mem_Iic.mpr (Nat.le_succ_of_le hk_le))
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hk_sum
      exact Finset.mem_add.mpr
        ⟨a, Finset.mem_erase.mpr ⟨by omega, ha⟩, b, Finset.mem_erase.mpr ⟨by omega, hb⟩, rfl⟩
  · rintro ⟨X, hX, rfl⟩
    refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self (n + 1) X⟩
    · refine Finset.insert_subset (Finset.mem_Iic.mpr le_rfl) ?_
      exact hX.subset_Iic.trans (Finset.Iic_subset_Iic.mpr (Nat.le_succ n))
    · intro k hk
      rcases eq_or_lt_of_le (Finset.mem_Iic.mp hk) with rfl | hlt
      · exact Finset.mem_add.mpr
          ⟨n + 1, Finset.mem_insert_self (n + 1) X,
            0, Finset.mem_insert_of_mem hX.zero_mem, Nat.add_zero (n + 1)⟩
      · have hkX : k ∈ X + X := hX.Iic_subset_add_self (Finset.mem_Iic.mpr (by omega))
        exact Finset.add_subset_add
          (Finset.subset_insert (n + 1) X) (Finset.subset_insert (n + 1) X) hkX

/-- The additive 2-bases for `n + 1` that do not contain `n + 1` are precisely the additive 2-bases
`X ∈ addTwoBases n` satisfying `n + 1 ∈ X + X`. -/
theorem filter_notMem_addTwoBases_succ (n : ℕ) :
    {X ∈ addTwoBases (n + 1) | n + 1 ∉ X} = {X ∈ addTwoBases n | n + 1 ∈ X + X} := by
  ext X
  simp only [Finset.mem_filter, mem_addTwoBases]
  constructor
  · rintro ⟨hX, hn1⟩
    refine ⟨⟨?_, ?_⟩, hX.Iic_subset_add_self (Finset.mem_Iic.mpr le_rfl)⟩
    · intro x hx
      have hle : x ≤ n + 1 := Finset.mem_Iic.mp (hX.subset_Iic hx)
      have hne : x ≠ n + 1 := fun heq ↦ hn1 (heq ▸ hx)
      exact Finset.mem_Iic.mpr (by omega)
    · exact (Finset.Iic_subset_Iic.mpr (Nat.le_succ n)).trans hX.Iic_subset_add_self
  · rintro ⟨hX, hsum⟩
    refine ⟨⟨hX.subset_Iic.trans (Finset.Iic_subset_Iic.mpr (Nat.le_succ n)), ?_⟩, ?_⟩
    · intro k hk
      rcases eq_or_lt_of_le (Finset.mem_Iic.mp hk) with rfl | hlt
      · exact hsum
      · exact hX.Iic_subset_add_self (Finset.mem_Iic.mpr (by omega))
    · intro hn1
      have hle : n + 1 ≤ n := Finset.mem_Iic.mp (hX.subset_Iic hn1)
      omega

/-- Exact one-step additive recurrence for the number of additive 2-bases:
`#(addTwoBases (n + 1)) = #(addTwoBases n) + #{X ∈ addTwoBases n | n + 1 ∈ X + X}`. -/
theorem card_addTwoBases_succ (n : ℕ) :
    #(addTwoBases (n + 1)) = #(addTwoBases n) + #{X ∈ addTwoBases n | n + 1 ∈ X + X} := by
  rw [← Finset.card_filter_add_card_filter_not (fun X ↦ n + 1 ∈ X),
    filter_mem_addTwoBases_succ, filter_notMem_addTwoBases_succ]
  congr 1
  refine Finset.card_image_of_injOn fun X hX Y hY hXY ↦ ?_
  have hX_not : n + 1 ∉ X := fun hmem ↦ by
    have hle : n + 1 ≤ n := Finset.mem_Iic.mp ((mem_addTwoBases.mp hX).subset_Iic hmem)
    omega
  have hY_not : n + 1 ∉ Y := fun hmem ↦ by
    have hle : n + 1 ≤ n := Finset.mem_Iic.mp ((mem_addTwoBases.mp hY).subset_Iic hmem)
    omega
  have herase : (insert (n + 1) X).erase (n + 1) = (insert (n + 1) Y).erase (n + 1) :=
    congrArg (fun S ↦ S.erase (n + 1)) hXY
  rwa [Finset.erase_insert hX_not, Finset.erase_insert hY_not] at herase

/-- At each step, the number of additive 2-bases at most doubles:
`#(addTwoBases (n + 1)) ≤ 2 * #(addTwoBases n)`. -/
theorem card_addTwoBases_succ_le (n : ℕ) :
    #(addTwoBases (n + 1)) ≤ 2 * #(addTwoBases n) := by
  rw [card_addTwoBases_succ, two_mul]
  exact Nat.add_le_add_left (Finset.card_filter_le _ _) _

/-- The normalized ratio `n ↦ (#(addTwoBases n) : ℝ) / 2 ^ n` is antitone on `ℕ`. -/
theorem antitone_card_addTwoBases_div_two_pow :
    Antitone (fun n : ℕ ↦ (#(addTwoBases n) : ℝ) / (2 : ℝ) ^ n) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hstep : (#(addTwoBases (n + 1)) : ℝ) ≤ 2 * (#(addTwoBases n) : ℝ) := by
    exact_mod_cast card_addTwoBases_succ_le n
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := pow_pos zero_lt_two (n + 1)
  calc
    (#(addTwoBases (n + 1)) : ℝ) / (2 : ℝ) ^ (n + 1)
      ≤ (2 * (#(addTwoBases n) : ℝ)) / (2 : ℝ) ^ (n + 1) :=
        div_le_div_of_nonneg_right hstep hpow.le
    _ = (2 * (#(addTwoBases n) : ℝ)) / (2 * (2 : ℝ) ^ n) := by rw [pow_succ']
    _ = (#(addTwoBases n) : ℝ) / (2 : ℝ) ^ n :=
        mul_div_mul_left _ _ two_ne_zero

/-- The proportion $\delta(n) := |\{X \in \Gamma(n) : n + 1 \in X + X\}| / |\Gamma(n)|$ of additive
2-bases for `n` whose sumset already covers `n + 1`. -/
noncomputable def addTwoBasesDelta (n : ℕ) : ℝ :=
  (#{X ∈ addTwoBases n | n + 1 ∈ X + X} : ℝ) / #(addTwoBases n)

/-- Definitional unfolding of `Finset.addTwoBasesDelta`. -/
theorem addTwoBasesDelta_def (n : ℕ) :
    addTwoBasesDelta n = (#{X ∈ addTwoBases n | n + 1 ∈ X + X} : ℝ) / #(addTwoBases n) :=
  rfl

/-- For every `n : ℕ`, the ratio `Finset.addTwoBasesDelta n` is nonnegative. -/
theorem addTwoBasesDelta_nonneg (n : ℕ) : 0 ≤ addTwoBasesDelta n := by
  rw [addTwoBasesDelta_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- For every `n : ℕ`, the ratio `Finset.addTwoBasesDelta n` is at most `1`. -/
theorem addTwoBasesDelta_le_one (n : ℕ) : addTwoBasesDelta n ≤ 1 := by
  rw [addTwoBasesDelta_def, div_le_one (Nat.cast_pos.mpr (card_addTwoBases_pos n))]
  exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

/-- Complementary fraction formula for `1 - addTwoBasesDelta n` counting additive 2-bases `X` for
`n` with `n + 1 ∉ X + X`. -/
theorem one_sub_addTwoBasesDelta (n : ℕ) :
    1 - addTwoBasesDelta n =
      (#{X ∈ addTwoBases n | n + 1 ∉ X + X} : ℝ) / #(addTwoBases n) := by
  have hne : (#(addTwoBases n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_addTwoBases_ne_zero n)
  have hpart :
      (#{X ∈ addTwoBases n | n + 1 ∈ X + X} : ℝ) +
        (#{X ∈ addTwoBases n | n + 1 ∉ X + X} : ℝ) = #(addTwoBases n) := by
    exact_mod_cast
      Finset.card_filter_add_card_filter_not (s := addTwoBases n) (fun X ↦ n + 1 ∈ X + X)
  rw [addTwoBasesDelta_def, ← div_self hne, ← sub_div, ← hpart, add_sub_cancel_left]

/-- The number of additive 2-bases for `n` missing `n + 1` in `X + X` is bounded above by the
number of all subsets `X ⊆ {0, ..., n}` missing `n + 1` in `X + X`. -/
theorem card_filter_notMem_addTwoBases_le (n : ℕ) :
    #{X ∈ addTwoBases n | n + 1 ∉ X + X} ≤
      #{X ∈ (Finset.Iic n).powerset | n + 1 ∉ X + X} := by
  rw [addTwoBases_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))

/-- Multiplicative form of the one-step recurrence in `ℝ`:
`(#(addTwoBases (n + 1)) : ℝ) = (1 + addTwoBasesDelta n) * #(addTwoBases n)`. -/
theorem card_addTwoBases_succ_real (n : ℕ) :
    (#(addTwoBases (n + 1)) : ℝ) = (1 + addTwoBasesDelta n) * #(addTwoBases n) := by
  have hne : (#(addTwoBases n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_addTwoBases_ne_zero n)
  rw [card_addTwoBases_succ, Nat.cast_add, addTwoBasesDelta_def, add_mul, one_mul,
    div_mul_cancel₀ _ hne]

/-- Telescoping product formula expressing `#(addTwoBases n)` in terms of `#(addTwoBases n₀)` and
`∏ k ∈ Finset.Ico n₀ n, (1 + addTwoBasesDelta k)` for `n₀ ≤ n`. -/
theorem card_addTwoBases_eq_mul_prod_Ico {n₀ n : ℕ} (h : n₀ ≤ n) :
    (#(addTwoBases n) : ℝ) =
      #(addTwoBases n₀) * ∏ k ∈ Finset.Ico n₀ n, (1 + addTwoBasesDelta k) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIco : Finset.Ico n₀ (m + 1) = insert m (Finset.Ico n₀ m) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hm_not : m ∉ Finset.Ico n₀ m := by simp
    rw [card_addTwoBases_succ_real m, ih, hIco, Finset.prod_insert hm_not, mul_left_comm, mul_comm]

end Finset
