module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Paul Hametner, Fred Tyrrell,
"Beating product constructions for linear equations over finite fields", arXiv:2606.12194 (v2),
https://arxiv.org/abs/2606.12194v1. Original paper copyright (c) 2026 Paul Hametner, Fred Tyrrell,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Additive.LinearEquation

import Mathlib.Tactic.Positivity

/-!
# No Asymptotically Optimal Cap Set (`arXiv:2606.12194v2`, Sections 1.1, 2, and 4)

This module formalizes the cap-set results of Paul Hametner and Fred Tyrrell,
"Beating product constructions for linear equations over finite fields" (`arXiv:2606.12194v2`),
showing that no fixed cap set in `(ZMod 3)^n` (`n ≥ 1`) achieves an asymptotically optimal
exponential growth rate by direct products alone:

1. **Two-coordinate cap-set shear (`Papers.arxiv_2606_12194.capSetShear`)**: the explicit
   `ZMod 3`-linear equivalence `(x, y) ↦ (x + y, x - y)` on
   `(Fin n → ZMod 3) × (Fin n → ZMod 3)` with inverse `(u, v) ↦ (2 • (u + v), 2 • (u - v))`.
2. **Sumset-disjoint cap-set squares (`Papers.arxiv_2606_12194.exists_capSet_pair_two_mul`)**:
   given any cap set `A ⊆ Fin n → ZMod 3` in positive dimension `n ≥ 1`, translating `A` to
   avoid `0` and applying `capSetShear` produces cap sets `A₁, A₂ ⊆ Fin (2 * n) → ZMod 3` of
   size `#A ^ 2` satisfying `0 ∉ A₁ + A₂` and `0 ∉ A₁ ∪ A₂`.
3. **Zero-block extended product construction (`exists_capSet_two_mul_mul`)**:
   for every cap set `A ⊆ Fin n → ZMod 3` (`n ≥ 1`) and every integer `r ≥ 1`, taking the union of
   `r` zero-block product slices `A₁^{j-1} × {0} × A₂^{r-j}` yields a cap set
   `B ⊆ Fin (2 * n * r) → ZMod 3` of cardinality `r * #A ^ (2 * r - 2)`, together with the
   corresponding lower bounds on `addRothNumber`.
4. **Beating direct-product lower bounds (`Papers.arxiv_2606_12194.exists_capSet_card_gt_pow`,
   `Papers.arxiv_2606_12194.exists_capSet_rpow_gt`)**: for every cap set `A ⊆ Fin n → ZMod 3`
   (`n ≥ 1`) of size `(#A : ℝ) = c ^ n`, choosing `r = #A ^ 2 + 1` (or a singleton when `A = ∅`)
   produces a cap set `B ⊆ Fin m → ZMod 3` in dimension `m > n` with `(#B : ℝ) > c ^ m`,
   equivalently `(#B : ℝ) ^ (1 / (m : ℝ)) > (#A : ℝ) ^ (1 / (n : ℝ))`.
5. **Quantitative improvement-factor bound (`capSet_improvement_factor_le_exp`)**
   and **concrete `n = 2` unit-square benchmark (`exists_capSet_finTwo_sixtyEight`)**:
   the base-improvement factor `(r / #A ^ 2) ^ (1 / (2 * n * r))` is bounded above by
   `exp (1 / (2 * n * e * #A ^ 2))`, and instantiating the construction on `{0, 1}^2 ⊆ (ZMod 3)^2`
   at `r = 17` exhibits a cap set `B ⊆ Fin 68 → ZMod 3` of size `17 * 4 ^ 32 > 2 ^ 68`.

Positive ambient dimension `1 ≤ n` makes the paper's convention `n ∈ ℕ = {1, 2, ...}` for `𝔽_3^n`
explicit (at `n = 0`, `Fin 0 → ZMod 3` is a singleton, where `A = {0}` has no proper translate).

## Main declarations

* `Papers.arxiv_2606_12194.capSetShear`, `Papers.arxiv_2606_12194.capSetShear_def`,
  `Papers.arxiv_2606_12194.capSetShear_apply`, `Papers.arxiv_2606_12194.capSetShear_symm_apply`:
  invertible `ZMod 3`-linear shear `(x, y) ↦ (x + y, x - y)`.
* `Papers.arxiv_2606_12194.exists_capSet_pair_two_mul`: existence of cap sets
  `A₁, A₂ ⊆ Fin (2 * n) → ZMod 3` of cardinality `#A ^ 2` avoiding `0` in `A₁ + A₂` and `A₁ ∪ A₂`.
* `Papers.arxiv_2606_12194.exists_capSet_two_mul_mul`,
  `Papers.arxiv_2606_12194.mul_pow_le_addRothNumber_univ`,
  `Papers.arxiv_2606_12194.mul_addRothNumber_pow_le_addRothNumber_univ`: zero-block extended product
  construction of cap sets of size `r * #A ^ (2 * r - 2)` in `Fin (2 * n * r) → ZMod 3` and
  `addRothNumber` bounds.
* `Papers.arxiv_2606_12194.exists_capSet_card_gt_pow`,
  `Papers.arxiv_2606_12194.exists_capSet_rpow_gt`: strict improvement over direct-product cap-set
  bounds in both exponential-base and root-rate forms.
* `Papers.arxiv_2606_12194.capSet_improvement_factor_le_exp`,
  `Papers.arxiv_2606_12194.capSet_two_mul_mul_rpow_le_mul_exp`: exponential upper bound on the
  multiplicative base-improvement factor.
* `Papers.arxiv_2606_12194.exists_capSet_finTwo_sixtyEight`,
  `Papers.arxiv_2606_12194.exists_capSet_gt_two_pow_of_finTwo`: concrete `n = 2` unit-square
  benchmark producing a cap set in `Fin 68 → ZMod 3` beating `2 ^ 68`.

## Source correspondence

Corresponds to the cap-set results of `arXiv:2606.12194v2` (`main.tex`):

* Abstract (`|B|^{1/m} > |A|^{1/n}` for cap sets): `Papers.arxiv_2606_12194.exists_capSet_rpow_gt`
* Section 1.1, `\thlabel{capmain}`: `Papers.arxiv_2606_12194.exists_capSet_two_mul_mul`,
  `Papers.arxiv_2606_12194.mul_pow_le_addRothNumber_univ`,
  `Papers.arxiv_2606_12194.mul_addRothNumber_pow_le_addRothNumber_univ`
* Section 1.1, `\thlabel{capcor}`: `Papers.arxiv_2606_12194.exists_capSet_card_gt_pow`
* Section 2, `\thlabel{squaredisjoint}`: `Papers.arxiv_2606_12194.capSetShear`,
  `Papers.arxiv_2606_12194.exists_capSet_pair_two_mul`
* Section 4, Remark 4.1 (quantitative factor bound):
  `Papers.arxiv_2606_12194.capSet_improvement_factor_le_exp`,
  `Papers.arxiv_2606_12194.capSet_two_mul_mul_rpow_le_mul_exp`
-/

@[expose] public section

open Finset Additive
open scoped BigOperators Pointwise

namespace Papers.arxiv_2606_12194

/-! ### 1. Two-Coordinate Cap-Set Shear -/

section Shear

/-- The explicit `ZMod 3`-linear equivalence `(x, y) ↦ (x + y, x - y)` on
`(Fin n → ZMod 3) × (Fin n → ZMod 3)`, with inverse `(u, v) ↦ (2 • (u + v), 2 • (u - v))`. -/
def capSetShear (n : ℕ) :
    ((Fin n → ZMod 3) × (Fin n → ZMod 3)) ≃ₗ[ZMod 3]
      ((Fin n → ZMod 3) × (Fin n → ZMod 3)) where
  toFun p := (p.1 + p.2, p.1 - p.2)
  invFun q := ((2 : ZMod 3) • (q.1 + q.2), (2 : ZMod 3) • (q.1 - q.2))
  left_inv p := by
    have h4 : (4 : ZMod 3) = 1 := rfl
    ext i
    · simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      calc (2 : ZMod 3) * (p.1 i + p.2 i + (p.1 i - p.2 i))
          = (4 : ZMod 3) * p.1 i := by ring
        _ = p.1 i := by rw [h4, one_mul]
    · simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      calc (2 : ZMod 3) * (p.1 i + p.2 i - (p.1 i - p.2 i))
          = (4 : ZMod 3) * p.2 i := by ring
        _ = p.2 i := by rw [h4, one_mul]
  right_inv q := by
    have h4 : (4 : ZMod 3) = 1 := rfl
    ext i
    · simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      calc (2 : ZMod 3) * (q.1 i + q.2 i) + (2 : ZMod 3) * (q.1 i - q.2 i)
          = (4 : ZMod 3) * q.1 i := by ring
        _ = q.1 i := by rw [h4, one_mul]
    · simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      calc (2 : ZMod 3) * (q.1 i + q.2 i) - (2 : ZMod 3) * (q.1 i - q.2 i)
          = (4 : ZMod 3) * q.2 i := by ring
        _ = q.2 i := by rw [h4, one_mul]
  map_add' p q := by
    ext i <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.sub_apply] <;> ring
  map_smul' c p := by
    ext i <;>
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
        RingHom.id_apply, smul_eq_mul] <;>
      ring

theorem capSetShear_def (n : ℕ) (p : (Fin n → ZMod 3) × (Fin n → ZMod 3)) :
    capSetShear n p = (p.1 + p.2, p.1 - p.2) :=
  rfl

@[simp, grind =]
theorem capSetShear_apply {n : ℕ} (p : (Fin n → ZMod 3) × (Fin n → ZMod 3)) :
    capSetShear n p = (p.1 + p.2, p.1 - p.2) :=
  rfl

@[simp, grind =]
theorem capSetShear_symm_apply {n : ℕ} (q : (Fin n → ZMod 3) × (Fin n → ZMod 3)) :
    (capSetShear n).symm q = ((2 : ZMod 3) • (q.1 + q.2), (2 : ZMod 3) • (q.1 - q.2)) :=
  rfl

end Shear

/-! ### 2. Sumset-Disjoint Cap-Set Squares -/

section SquareDisjoint

private lemma exists_notMem_of_isCapSet {n : ℕ} (hn : 1 ≤ n) {A : Finset (Fin n → ZMod 3)}
    (hA : A.IsCapSet) : ∃ u : Fin n → ZMod 3, u ∉ A := by
  by_contra! hall
  let v : Fin n → ZMod 3 := fun _ ↦ 1
  let w : Fin n → ZMod 3 := fun _ ↦ 2
  have hsum : (0 : Fin n → ZMod 3) + v + w = 0 := by
    ext i
    change (0 : ZMod 3) + 1 + 2 = 0
    decide
  have h0v : (0 : Fin n → ZMod 3) = v :=
    ((Finset.isCapSet_iff A).mp hA 0 (hall 0) v (hall v) w (hall w) hsum).1
  have h01 : (0 : ZMod 3) = 1 := congrFun h0v ⟨0, hn⟩
  exact absurd h01 (by decide)

/-- For every positive dimension `n ≥ 1` and every cap set `A ⊆ Fin n → ZMod 3`, there exist two
cap sets `A₁, A₂ ⊆ Fin (2 * n) → ZMod 3` of cardinality `#A ^ 2` such that `0 ∉ A₁ + A₂` and
`0 ∉ A₁ ∪ A₂`. -/
theorem exists_capSet_pair_two_mul {n : ℕ} (hn : 1 ≤ n) {A : Finset (Fin n → ZMod 3)}
    (hA : A.IsCapSet) :
    ∃ A₁ A₂ : Finset (Fin (2 * n) → ZMod 3),
      A₁.IsCapSet ∧ A₂.IsCapSet ∧ #A₁ = #A ^ 2 ∧ #A₂ = #A ^ 2 ∧
        (0 : Fin (2 * n) → ZMod 3) ∉ A₁ + A₂ ∧ (0 : Fin (2 * n) → ZMod 3) ∉ A₁ ∪ A₂ := by
  obtain ⟨u, hu⟩ := exists_notMem_of_isCapSet hn hA
  let c₃ : Fin 3 → ZMod 3 := fun _ ↦ 1
  let A' : Finset (Fin n → ZMod 3) := A.map (Equiv.addRight (-u)).toEmbedding
  have h0A' : (0 : Fin n → ZMod 3) ∉ A' := by
    intro h0
    rcases Finset.mem_map.mp h0 with ⟨a, ha, hau⟩
    have ha_eq : a = u := add_neg_eq_zero.mp hau
    exact hu (ha_eq ▸ ha)
  have hA'_free : IsFormFree c₃ A' :=
    ((isFormFree_ones_zmod_three_iff A).mpr hA).map_addRight
      isGenusOneForm_ones_zmod_three.isTranslationInvariantForm (-u)
  have hA'_cap : A'.IsCapSet := (isFormFree_ones_zmod_three_iff A').mp hA'_free
  have hA'_card : #A' = #A := Finset.card_map _
  let P₁ : Finset ((Fin n → ZMod 3) × (Fin n → ZMod 3)) := A' ×ˢ A'
  let P₂ : Finset ((Fin n → ZMod 3) × (Fin n → ZMod 3)) :=
    P₁.map (capSetShear n).toEquiv.toEmbedding
  let e := finTwoMulLinearEquiv (ZMod 3) (ZMod 3) n
  let A₁ : Finset (Fin (2 * n) → ZMod 3) := P₁.map e.toEquiv.toEmbedding
  let A₂ : Finset (Fin (2 * n) → ZMod 3) := P₂.map e.toEquiv.toEmbedding
  have hP₁_free : IsFormFree c₃ P₁ := hA'_free.product hA'_free
  have hP₂_free : IsFormFree c₃ P₂ := hP₁_free.map_linearEquiv (capSetShear n)
  have hA₁_cap : A₁.IsCapSet :=
    (isFormFree_ones_zmod_three_iff A₁).mp (hP₁_free.map_linearEquiv e)
  have hA₂_cap : A₂.IsCapSet :=
    (isFormFree_ones_zmod_three_iff A₂).mp (hP₂_free.map_linearEquiv e)
  have hP₁_card : #P₁ = #A ^ 2 := by
    rw [Finset.card_product, hA'_card, sq]
  have h0P₁ : (0 : (Fin n → ZMod 3) × (Fin n → ZMod 3)) ∉ P₁ := fun h0 ↦
    h0A' (Finset.mem_product.mp h0).1
  have h0P₂ : (0 : (Fin n → ZMod 3) × (Fin n → ZMod 3)) ∉ P₂ := by
    intro h0
    rcases Finset.mem_map.mp h0 with ⟨p, hp, hp0⟩
    have hp_zero : p = 0 := (capSetShear n).map_eq_zero_iff.mp hp0
    exact h0P₁ (hp_zero ▸ hp)
  have h0A₁ : (0 : Fin (2 * n) → ZMod 3) ∉ A₁ := by
    intro h0
    rcases Finset.mem_map.mp h0 with ⟨p, hp, hp0⟩
    exact h0P₁ ((e.map_eq_zero_iff.mp hp0) ▸ hp)
  have h0A₂ : (0 : Fin (2 * n) → ZMod 3) ∉ A₂ := by
    intro h0
    rcases Finset.mem_map.mp h0 with ⟨p, hp, hp0⟩
    exact h0P₂ ((e.map_eq_zero_iff.mp hp0) ▸ hp)
  refine ⟨A₁, A₂, hA₁_cap, hA₂_cap, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_map, hP₁_card]
  · rw [Finset.card_map, Finset.card_map, hP₁_card]
  · intro h0sum
    rcases Finset.mem_add.mp h0sum with ⟨u₁, hu₁, u₂, hu₂, hu_sum⟩
    rcases Finset.mem_map.mp hu₁ with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_map.mp hu₂ with ⟨q, hq, rfl⟩
    rcases Finset.mem_map.mp hq with ⟨⟨x, y⟩, hxy, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    have hpair_zero : ((a, b) : (Fin n → ZMod 3) × (Fin n → ZMod 3)) + capSetShear n (x, y) = 0 :=
      e.map_eq_zero_iff.mp (by rw [map_add]; exact hu_sum)
    rw [capSetShear_apply] at hpair_zero
    have hfst : a + x + y = 0 := by
      have h1 : a + (x + y) = 0 := congrArg Prod.fst hpair_zero
      rwa [← add_assoc] at h1
    have hxy_eq : x = y :=
      ((Finset.isCapSet_iff A').mp hA'_cap a ha x hx y hy hfst).2
    have hsnd : b + (x - y) = 0 := congrArg Prod.snd hpair_zero
    rw [hxy_eq, sub_self, add_zero] at hsnd
    exact h0A' (hsnd ▸ hb)
  · simp only [Finset.mem_union, not_or]
    exact ⟨h0A₁, h0A₂⟩

end SquareDisjoint

/-! ### 3. Zero-Block Extended Product Construction -/

section ExtendedProduct

private lemma zeroBlockSlice_two_same_false {M : Type*} [AddCommGroup M] {A₁ A₂ : Finset M}
    (h0₁ : (0 : M) ∉ A₁) (h0₂ : (0 : M) ∉ A₂) {r : ℕ} {i k : Fin r} (hik : i ≠ k)
    {u v w : Fin r → M} (hu : u ∈ zeroBlockSlice A₁ A₂ i) (hv : v ∈ zeroBlockSlice A₁ A₂ i)
    (hw : w ∈ zeroBlockSlice A₁ A₂ k) (hsum : u + v + w = 0) : False := by
  have hui : u i = 0 := (mem_zeroBlockSlice_iff.mp hu).1
  have hvi : v i = 0 := (mem_zeroBlockSlice_iff.mp hv).1
  have hwi : w i = 0 := by
    have h := congrFun hsum i
    simp only [Pi.add_apply, Pi.zero_apply, hui, hvi, zero_add] at h
    exact h
  rcases lt_or_gt_of_ne hik with hlt | hgt
  · have hwA₁ : w i ∈ A₁ := (mem_zeroBlockSlice_iff.mp hw).2.1 i hlt
    exact h0₁ (hwi ▸ hwA₁)
  · have hwA₂ : w i ∈ A₂ := (mem_zeroBlockSlice_iff.mp hw).2.2 i hgt
    exact h0₂ (hwi ▸ hwA₂)

private lemma zeroBlockSlice_strict_chain_false {M : Type*} [AddCommGroup M] [DecidableEq M]
    {A₁ A₂ : Finset M} (h0sum : (0 : M) ∉ A₁ + A₂) {r : ℕ} {i m k : Fin r}
    (him : i < m) (hmk : m < k) {u v w : Fin r → M}
    (hu : u ∈ zeroBlockSlice A₁ A₂ i) (hv : v ∈ zeroBlockSlice A₁ A₂ m)
    (hw : w ∈ zeroBlockSlice A₁ A₂ k) (hsum : u + v + w = 0) : False := by
  have hum : u m ∈ A₂ := (mem_zeroBlockSlice_iff.mp hu).2.2 m him
  have hvm : v m = 0 := (mem_zeroBlockSlice_iff.mp hv).1
  have hwm : w m ∈ A₁ := (mem_zeroBlockSlice_iff.mp hw).2.1 m hmk
  have hwm_um : w m + u m = 0 := by
    have h := congrFun hsum m
    simp only [Pi.add_apply, Pi.zero_apply, hvm, add_zero] at h
    rwa [add_comm] at h
  exact h0sum (hwm_um ▸ Finset.add_mem_add hwm hum)

private lemma isFormFree_ones_zeroBlockUnion {M : Type*} [AddCommGroup M] [Module (ZMod 3) M]
    [DecidableEq M] {A₁ A₂ : Finset M}
    (h₁ : IsFormFree (fun _ : Fin 3 ↦ (1 : ZMod 3)) A₁)
    (h₂ : IsFormFree (fun _ : Fin 3 ↦ (1 : ZMod 3)) A₂)
    (h0₁ : (0 : M) ∉ A₁) (h0₂ : (0 : M) ∉ A₂) (h0sum : (0 : M) ∉ A₁ + A₂) (r : ℕ) :
    IsFormFree (fun _ : Fin 3 ↦ (1 : ZMod 3)) (zeroBlockUnion A₁ A₂ r) := by
  rw [isFormFree_iff]
  intro x hx hsum
  choose j hj using fun a : Fin 3 ↦ mem_zeroBlockUnion_iff.mp (hx a)
  have hxyz : x 0 + x 1 + x 2 = 0 := by
    simpa [Fin.sum_univ_three, one_smul, add_assoc] using hsum
  by_cases h01 : j 0 = j 1
  · by_cases h12 : j 1 = j 2
    · have hall : ∀ a : Fin 3, x a ∈ zeroBlockSlice A₁ A₂ (j 0) := fun a ↦ by
        fin_cases a
        · exact hj 0
        · exact h01 ▸ hj 1
        · exact (h01.trans h12) ▸ hj 2
      exact (IsFormFree.zeroBlockSlice h₁ h₂ (j 0)) x hall hsum
    · exact False.elim (zeroBlockSlice_two_same_false h0₁ h0₂ (h01.trans_ne h12)
        (hj 0) (h01 ▸ hj 1) (hj 2) hxyz)
  · by_cases h12 : j 1 = j 2
    · exact False.elim (zeroBlockSlice_two_same_false h0₁ h0₂ (Ne.symm h01)
        (hj 1) (h12 ▸ hj 2) (hj 0) (by abel_nf at hxyz ⊢; exact hxyz))
    · by_cases h02 : j 0 = j 2
      · exact False.elim (zeroBlockSlice_two_same_false h0₁ h0₂ h01
          (hj 0) (h02 ▸ hj 2) (hj 1) (by abel_nf at hxyz ⊢; exact hxyz))
      · exfalso
        rcases lt_or_gt_of_ne h01 with h01' | h10'
        · rcases lt_or_gt_of_ne h12 with h12' | h21'
          · exact zeroBlockSlice_strict_chain_false h0sum h01' h12' (hj 0) (hj 1) (hj 2) hxyz
          · rcases lt_or_gt_of_ne h02 with h02' | h20'
            · exact zeroBlockSlice_strict_chain_false h0sum h02' h21' (hj 0) (hj 2) (hj 1)
                (by abel_nf at hxyz ⊢; exact hxyz)
            · exact zeroBlockSlice_strict_chain_false h0sum h20' h01' (hj 2) (hj 0) (hj 1)
                (by abel_nf at hxyz ⊢; exact hxyz)
        · rcases lt_or_gt_of_ne h02 with h02' | h20'
          · exact zeroBlockSlice_strict_chain_false h0sum h10' h02' (hj 1) (hj 0) (hj 2)
              (by abel_nf at hxyz ⊢; exact hxyz)
          · rcases lt_or_gt_of_ne h12 with h12' | h21'
            · exact zeroBlockSlice_strict_chain_false h0sum h12' h20' (hj 1) (hj 2) (hj 0)
                (by abel_nf at hxyz ⊢; exact hxyz)
            · exact zeroBlockSlice_strict_chain_false h0sum h21' h10' (hj 2) (hj 1) (hj 0)
                (by abel_nf at hxyz ⊢; exact hxyz)

/-- For every positive dimension `n ≥ 1`, every cap set `A ⊆ Fin n → ZMod 3`, and every integer
`r ≥ 1`, there exists a cap set `B ⊆ Fin (2 * n * r) → ZMod 3` of cardinality
`#B = r * #A ^ (2 * r - 2)`. -/
theorem exists_capSet_two_mul_mul {n : ℕ} (hn : 1 ≤ n) {A : Finset (Fin n → ZMod 3)}
    (hA : A.IsCapSet) {r : ℕ} (hr : 1 ≤ r) :
    ∃ B : Finset (Fin (2 * n * r) → ZMod 3),
      B.IsCapSet ∧ #B = r * #A ^ (2 * r - 2) := by
  obtain ⟨A₁, A₂, hA₁, hA₂, hcard₁, hcard₂, h0sum, h0union⟩ :=
    exists_capSet_pair_two_mul hn hA
  have h0₁ : (0 : Fin (2 * n) → ZMod 3) ∉ A₁ := fun h ↦ h0union (Finset.mem_union_left A₂ h)
  have h0₂ : (0 : Fin (2 * n) → ZMod 3) ∉ A₂ := fun h ↦ h0union (Finset.mem_union_right A₁ h)
  have hU_free : IsFormFree (fun _ : Fin 3 ↦ (1 : ZMod 3)) (zeroBlockUnion A₁ A₂ r) :=
    isFormFree_ones_zeroBlockUnion
      ((isFormFree_ones_zmod_three_iff A₁).mpr hA₁)
      ((isFormFree_ones_zmod_three_iff A₂).mpr hA₂)
      h0₁ h0₂ h0sum r
  let e := finBlockRightLinearEquiv (ZMod 3) (ZMod 3) (2 * n) r
  let B : Finset (Fin (2 * n * r) → ZMod 3) := (zeroBlockUnion A₁ A₂ r).map e.toEquiv.toEmbedding
  refine ⟨B, (isFormFree_ones_zmod_three_iff B).mp (hU_free.map_linearEquiv e), ?_⟩
  rw [Finset.card_map, card_zeroBlockUnion h0₁ h0₂ hcard₁ hcard₂ r, ← pow_mul]
  have hexp : 2 * (r - 1) = 2 * r - 2 := by omega
  rw [hexp]

/-- For every positive dimension `n ≥ 1`, every cap set `A ⊆ Fin n → ZMod 3`, and every integer
`r ≥ 1`, the extremal cap-set size `addRothNumber` in `Fin (2 * n * r) → ZMod 3` is at least
`r * #A ^ (2 * r - 2)`. -/
theorem mul_pow_le_addRothNumber_univ {n : ℕ} (hn : 1 ≤ n) {A : Finset (Fin n → ZMod 3)}
    (hA : A.IsCapSet) {r : ℕ} (hr : 1 ≤ r) :
    r * #A ^ (2 * r - 2) ≤ addRothNumber (Finset.univ : Finset (Fin (2 * n * r) → ZMod 3)) := by
  obtain ⟨B, hB, hcard⟩ := exists_capSet_two_mul_mul hn hA hr
  exact hcard ▸ hB.card_le_addRothNumber_univ

/-- For every positive dimension `n ≥ 1` and every integer `r ≥ 1`, the extremal cap-set sizes
satisfy
`r * addRothNumber (Finset.univ : Finset (Fin n → ZMod 3)) ^ (2 * r - 2) ≤
  addRothNumber (Finset.univ : Finset (Fin (2 * n * r) → ZMod 3))`. -/
theorem mul_addRothNumber_pow_le_addRothNumber_univ {n : ℕ} (hn : 1 ≤ n) {r : ℕ} (hr : 1 ≤ r) :
    r * addRothNumber (Finset.univ : Finset (Fin n → ZMod 3)) ^ (2 * r - 2) ≤
      addRothNumber (Finset.univ : Finset (Fin (2 * n * r) → ZMod 3)) := by
  obtain ⟨A, hcard, hA⟩ := Finset.addRothNumber_univ_zmod_three_spec n
  exact hcard ▸ mul_pow_le_addRothNumber_univ hn hA hr

end ExtendedProduct

/-! ### 4. Strict Suboptimality of Direct-Product Cap-Set Bounds -/

section Suboptimality

/-- For every positive dimension `n ≥ 1` and every cap set `A ⊆ Fin n → ZMod 3` of cardinality
`(#A : ℝ) = c ^ n`, there exist a higher dimension `m > n` and a cap set `B ⊆ Fin m → ZMod 3`
satisfying `(#B : ℝ) > c ^ m`. -/
theorem exists_capSet_card_gt_pow {n : ℕ} (hn : 1 ≤ n) {A : Finset (Fin n → ZMod 3)}
    (hA : A.IsCapSet) {c : ℝ} (hcard : (#A : ℝ) = c ^ n) :
    ∃ m > n, ∃ B : Finset (Fin m → ZMod 3), B.IsCapSet ∧ (#B : ℝ) > c ^ m := by
  rcases Nat.eq_zero_or_pos #A with hA0 | hA_pos
  · have hc0 : c = 0 := by
      have hpow0 : c ^ n = 0 := by
        rw [← hcard, hA0, Nat.cast_zero]
      exact eq_zero_of_pow_eq_zero hpow0
    refine ⟨n + 1, by omega, ({0} : Finset (Fin (n + 1) → ZMod 3)),
      Finset.isCapSet_singleton 0, ?_⟩
    rw [Finset.card_singleton, Nat.cast_one, hc0, zero_pow (by omega)]
    exact zero_lt_one
  · let r : ℕ := #A ^ 2 + 1
    have hAsq_pos : 1 ≤ #A ^ 2 := Nat.one_le_pow 2 #A hA_pos
    have hr2 : 2 ≤ r := by omega
    obtain ⟨B, hB, hBcard⟩ := exists_capSet_two_mul_mul hn hA (by omega : 1 ≤ r)
    have hmn : 2 * n * r > n := by
      calc n < 2 * n * 2 := by omega
        _ ≤ 2 * n * r := Nat.mul_le_mul_left (2 * n) hr2
    have hnat_lt : #A ^ (2 * r) < #B := by
      have hexp : 2 * r = 2 + (2 * r - 2) := by omega
      rw [hexp, pow_add, hBcard]
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (#A ^ 2)) (pow_pos hA_pos (2 * r - 2))
    refine ⟨2 * n * r, hmn, B, hB, ?_⟩
    have hreal_lt : ((#A : ℝ) ^ (2 * r) : ℝ) < (#B : ℝ) := by exact_mod_cast hnat_lt
    have hcm : c ^ (2 * n * r) = (#A : ℝ) ^ (2 * r) := by
      have hmul : 2 * n * r = n * (2 * r) := by ring
      rw [hmul, pow_mul, ← hcard]
    linarith

/-- For every positive dimension `n ≥ 1` and every cap set `A ⊆ Fin n → ZMod 3`, there exist a
higher dimension `m > n` and a cap set `B ⊆ Fin m → ZMod 3` satisfying
`(#B : ℝ) ^ (1 / (m : ℝ)) > (#A : ℝ) ^ (1 / (n : ℝ))`. -/
theorem exists_capSet_rpow_gt {n : ℕ} (hn : 1 ≤ n) {A : Finset (Fin n → ZMod 3)}
    (hA : A.IsCapSet) :
    ∃ m > n, ∃ B : Finset (Fin m → ZMod 3),
      B.IsCapSet ∧ (#B : ℝ) ^ (1 / (m : ℝ)) > (#A : ℝ) ^ (1 / (n : ℝ)) := by
  let c : ℝ := (#A : ℝ) ^ (1 / (n : ℝ))
  have hc_nonneg : 0 ≤ c := Real.rpow_nonneg (Nat.cast_nonneg #A) _
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hcard : (#A : ℝ) = c ^ n := by
    dsimp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg #A), one_div_mul_cancel hn_ne,
      Real.rpow_one]
  obtain ⟨m, hmn, B, hB, hBgt⟩ := exists_capSet_card_gt_pow hn hA hcard
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast lt_trans hn hmn
  refine ⟨m, hmn, B, hB, ?_⟩
  have hrpow : (c ^ m) ^ (1 / (m : ℝ)) < (#B : ℝ) ^ (1 / (m : ℝ)) :=
    Real.rpow_lt_rpow (pow_nonneg hc_nonneg m) hBgt (one_div_pos.mpr hm_pos)
  have hcm : (c ^ m) ^ (1 / (m : ℝ)) = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc_nonneg, mul_one_div_cancel hm_pos.ne',
      Real.rpow_one]
  rwa [hcm] at hrpow

end Suboptimality

/-! ### 5. Quantitative Factor Bound and Unit-Square Benchmark -/

section QuantitativeAndWitnesses

/-- For every positive dimension `n ≥ 1`, every integer `r ≥ 1`, and every nonempty finite set
`A ⊆ Fin n → ZMod 3`, the multiplicative base-improvement factor from the `r`-slice zero-block
construction satisfies
`((r : ℝ) / (#A : ℝ) ^ 2) ^ (1 / ((2 * n * r : ℕ) : ℝ)) ≤
  Real.exp (1 / (2 * (n : ℝ) * Real.exp 1 * (#A : ℝ) ^ 2))`. -/
theorem capSet_improvement_factor_le_exp {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {A : Finset (Fin n → ZMod 3)} (hA : A.Nonempty) :
    ((r : ℝ) / (#A : ℝ) ^ 2) ^ (1 / ((2 * n * r : ℕ) : ℝ)) ≤
      Real.exp (1 / (2 * (n : ℝ) * Real.exp 1 * (#A : ℝ) ^ 2)) := by
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast hA.card_pos
  have hAsq_pos : (0 : ℝ) < (#A : ℝ) ^ 2 := sq_pos_of_pos hA_pos
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  let x : ℝ := (r : ℝ) / (Real.exp 1 * (#A : ℝ) ^ 2)
  have hx_le : (r : ℝ) / (#A : ℝ) ^ 2 ≤ Real.exp x := by
    have h1 : x ≤ Real.exp (x - 1) := by
      simpa [sub_add_cancel] using Real.add_one_le_exp (x - 1)
    have h2 : Real.exp 1 * x ≤ Real.exp 1 * Real.exp (x - 1) :=
      mul_le_mul_of_nonneg_left h1 he_pos.le
    have hlhs : Real.exp 1 * x = (r : ℝ) / (#A : ℝ) ^ 2 := by
      dsimp only [x]
      field_simp
    have hrhs : Real.exp 1 * Real.exp (x - 1) = Real.exp x := by
      rw [← Real.exp_add, add_sub_cancel]
    linarith
  have hp_nonneg : 0 ≤ 1 / ((2 * n * r : ℕ) : ℝ) := by
    have h2nr_pos : (0 : ℝ) < ((2 * n * r : ℕ) : ℝ) := by
      push_cast
      positivity
    exact one_div_nonneg.mpr h2nr_pos.le
  have hbase_nonneg : 0 ≤ (r : ℝ) / (#A : ℝ) ^ 2 := div_nonneg hr_pos.le hAsq_pos.le
  calc ((r : ℝ) / (#A : ℝ) ^ 2) ^ (1 / ((2 * n * r : ℕ) : ℝ))
      ≤ (Real.exp x) ^ (1 / ((2 * n * r : ℕ) : ℝ)) :=
        Real.rpow_le_rpow hbase_nonneg hx_le hp_nonneg
    _ = Real.exp (x * (1 / ((2 * n * r : ℕ) : ℝ))) := (Real.exp_mul x _).symm
    _ = Real.exp (1 / (2 * (n : ℝ) * Real.exp 1 * (#A : ℝ) ^ 2)) := by
        congr 1
        dsimp only [x]
        push_cast
        field_simp

/-- For every positive dimension `n ≥ 1`, every integer `r ≥ 1`, every nonempty finite set
`A ⊆ Fin n → ZMod 3`, and every finite set `B ⊆ Fin (2 * n * r) → ZMod 3` of cardinality
`#B = r * #A ^ (2 * r - 2)`, the root growth rate of `B` is bounded above by
`(#A : ℝ) ^ (1 / (n : ℝ)) * Real.exp (1 / (2 * (n : ℝ) * Real.exp 1 * (#A : ℝ) ^ 2))`. -/
theorem capSet_two_mul_mul_rpow_le_mul_exp {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {A : Finset (Fin n → ZMod 3)} (hA : A.Nonempty)
    {B : Finset (Fin (2 * n * r) → ZMod 3)} (hB : #B = r * #A ^ (2 * r - 2)) :
    (#B : ℝ) ^ (1 / ((2 * n * r : ℕ) : ℝ)) ≤
      (#A : ℝ) ^ (1 / (n : ℝ)) *
        Real.exp (1 / (2 * (n : ℝ) * Real.exp 1 * (#A : ℝ) ^ 2)) := by
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast hA.card_pos
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hp_nonneg : 0 ≤ 1 / ((2 * n * r : ℕ) : ℝ) := by
    have h2nr_pos : (0 : ℝ) < ((2 * n * r : ℕ) : ℝ) := by
      push_cast
      positivity
    exact one_div_nonneg.mpr h2nr_pos.le
  have hB_eq : (#B : ℝ) = (#A : ℝ) ^ (2 * r) * ((r : ℝ) / (#A : ℝ) ^ 2) := by
    have hpow : (#A : ℝ) ^ (2 * r) = (#A : ℝ) ^ (2 * r - 2) * (#A : ℝ) ^ 2 := by
      rw [← pow_add]
      congr 1
      omega
    have hAsq_ne : (#A : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hA_pos.ne'
    rw [hB, Nat.cast_mul, Nat.cast_pow, hpow, mul_assoc, mul_div_cancel₀ _ hAsq_ne, mul_comm]
  have hsplit : (#B : ℝ) ^ (1 / ((2 * n * r : ℕ) : ℝ)) =
      (#A : ℝ) ^ (1 / (n : ℝ)) *
        ((r : ℝ) / (#A : ℝ) ^ 2) ^ (1 / ((2 * n * r : ℕ) : ℝ)) := by
    rw [hB_eq, Real.mul_rpow (pow_nonneg hA_pos.le _) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le]
    congr 1
    push_cast
    field_simp
  rw [hsplit]
  exact mul_le_mul_of_nonneg_left (capSet_improvement_factor_le_exp hn hr hA)
    (Real.rpow_nonneg hA_pos.le _)

/-- Non-vacuity benchmark on the four-point unit-square cap set
`{(0, 0), (0, 1), (1, 0), (1, 1)} ⊆ Fin 2 → ZMod 3` (`n = 2`, `#A = 4 = 2 ^ 2`) at `r = 17`:
the zero-block extended product construction yields a cap set `B ⊆ Fin 68 → ZMod 3` of cardinality
`#B = 17 * 4 ^ 32` strictly exceeding `2 ^ 68`. -/
theorem exists_capSet_finTwo_sixtyEight :
    ({![0, 0], ![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → ZMod 3)).IsCapSet ∧
      (#({![0, 0], ![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → ZMod 3)) : ℝ) = (2 : ℝ) ^ 2 ∧
      ∃ B : Finset (Fin 68 → ZMod 3),
        B.IsCapSet ∧ #B = 17 * 4 ^ 32 ∧ (#B : ℝ) > (2 : ℝ) ^ 68 := by
  obtain ⟨hA_cap, hA_card⟩ := Finset.isCapSet_finTwo_unitSquare
  have hcard4 : #({![0, 0], ![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → ZMod 3)) = 4 := hA_card
  have hA_real :
      (#({![0, 0], ![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → ZMod 3)) : ℝ) = (2 : ℝ) ^ 2 := by
    rw [hcard4]
    norm_num
  obtain ⟨B, hB_cap, hB_card⟩ :=
    exists_capSet_two_mul_mul (by decide : 1 ≤ 2) hA_cap (by decide : 1 ≤ 17)
  have hB_eq : #B = 17 * 4 ^ 32 := by
    rw [hcard4] at hB_card
    exact hB_card
  refine ⟨hA_cap, hA_real, B, hB_cap, hB_eq, ?_⟩
  rw [hB_eq]
  norm_num

/-- Instantiation of `exists_capSet_card_gt_pow` on the four-point unit-square cap set in
`Fin 2 → ZMod 3` with exponential base `c = 2`: there exist `m > 2` and a cap set
`B ⊆ Fin m → ZMod 3` satisfying `(#B : ℝ) > 2 ^ m`. -/
theorem exists_capSet_gt_two_pow_of_finTwo :
    ∃ m > 2, ∃ B : Finset (Fin m → ZMod 3), B.IsCapSet ∧ (#B : ℝ) > (2 : ℝ) ^ m := by
  obtain ⟨hA_cap, hA_card⟩ := Finset.isCapSet_finTwo_unitSquare
  have hcard : (#({![0, 0], ![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → ZMod 3)) : ℝ) =
      (2 : ℝ) ^ 2 := by
    have h4 : #({![0, 0], ![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → ZMod 3)) = 4 := hA_card
    rw [h4]
    norm_num
  exact exists_capSet_card_gt_pow (by decide : 1 ≤ 2) hA_cap hcard

end QuantitativeAndWitnesses

end Papers.arxiv_2606_12194
