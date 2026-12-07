module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Kinyon, "Rings with Finitely Many Zero Divisors", arXiv:2604.23423 (v2),
https://arxiv.org/abs/2604.23423v2. Original paper copyright (c) 2026 Michael Kinyon, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Papers.arxiv_2604_23423.Defs

/-!
# Upper-Triangular Zero-Divisor Count over `𝔽₂` and Noncommutative Rings of Order `≤ 9`

Complete Lean 4 formalization (with standard axioms only) of the two ingredients cited in the proof
of the final Proposition of Michael Kinyon, *"Rings with Finitely Many Zero Divisors"*
(`Ganesan.tex`, line 79):

1. **Direct calculation on `T₂(𝔽₂) = Matrix.upperTriangularSubring (Fin 2) (ZMod 2)`**:
   noncommutativity of `T₂(𝔽₂)`, characterization of its units and two-sided zero divisors,
   explicit enumeration of its five two-sided zero divisors via
   `Matrix.upperTriangularSubringFinTwoEquiv (ZMod 2)`, and exact count
   `(Ring.twoSidedZeroDivisors ↥(Matrix.upperTriangularSubring (Fin 2) (ZMod 2))).ncard = 5`.
2. **Classification of noncommutative unital rings of order `≤ 9`**:
   every unital ring whose additive quotient by `ℤ · 1` is cyclic is commutative; consequently any
   noncommutative unital ring `R` of order `≤ 9` has `Nat.card R = 8` and `addOrderOf (1 : R) = 2`,
   admits a nontrivial non-central idempotent, and is isomorphic as a ring to
   `↥(Matrix.upperTriangularSubring (Fin 2) (ZMod 2))`.

## Main declarations

- `Matrix.not_comm_upperTriangularSubring_fin_two_zmod_two`,
  `Matrix.mem_twoSidedZeroDivisors_upperTriangularSubring_fin_two_zmod_two_iff`,
  `Matrix.twoSidedZeroDivisors_upperTriangularSubring_fin_two_zmod_two`,
  `Matrix.ncard_twoSidedZeroDivisors_upperTriangularSubring_fin_two_zmod_two`.
- `Ring.commutative_of_isAddCyclic_quotient_zmultiples`,
  `Ring.card_eq_eight_and_addOrderOf_one_eq_two_of_card_le_nine_not_comm`,
  `Ring.exists_noncentral_idempotent_of_card_eight_not_comm`,
  `Ring.nonempty_ringEquiv_upperTriangular_of_card_le_nine`.

## Source correspondence

- `Ganesan.tex`, line 79 (noncommutativity and the five two-sided
  zero divisors of `2 × 2` upper-triangular matrices over `𝔽₂`):
  `Matrix.not_comm_upperTriangularSubring_fin_two_zmod_two`,
  `Matrix.twoSidedZeroDivisors_upperTriangularSubring_fin_two_zmod_two`,
  `Matrix.ncard_twoSidedZeroDivisors_upperTriangularSubring_fin_two_zmod_two`.
- `Ganesan.tex`, line 79 (uniqueness up to isomorphism of the
  noncommutative unital ring of order `≤ 9`):
  `Ring.commutative_of_isAddCyclic_quotient_zmultiples`,
  `Ring.card_eq_eight_and_addOrderOf_one_eq_two_of_card_le_nine_not_comm`,
  `Ring.exists_noncentral_idempotent_of_card_eight_not_comm`,
  `Ring.nonempty_ringEquiv_upperTriangular_of_card_le_nine`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_23423

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 :=
  (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a

/-! ### 1. Direct calculation on `Matrix.upperTriangularSubring (Fin 2) (ZMod 2)` -/

namespace Matrix

section UpperTriangularZModTwo

private lemma mul_entries_upperTriangularFinTwo {R : Type*} [_root_.Ring R]
    (M N : ↥(_root_.Matrix.upperTriangularSubring (Fin 2) R)) :
    (M * N).1 0 0 = M.1 0 0 * N.1 0 0 ∧
      (M * N).1 0 1 = M.1 0 0 * N.1 0 1 + M.1 0 1 * N.1 1 1 ∧
      (M * N).1 1 1 = M.1 1 1 * N.1 1 1 := by
  have hM10 : M.1 1 0 = 0 := mem_upperTriangularSubring_iff.mp M.2 (by decide : (0 : Fin 2) < 1)
  have hN10 : N.1 1 0 = 0 := mem_upperTriangularSubring_iff.mp N.2 (by decide : (0 : Fin 2) < 1)
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Subring.coe_mul, _root_.Matrix.mul_apply, Fin.sum_univ_two, hM10, hN10]

private lemma isUnit_upperTriangularSubring_fin_two_zmod_two_iff
    (M : ↥(_root_.Matrix.upperTriangularSubring (Fin 2) (ZMod 2))) :
    IsUnit M ↔ M.1 0 0 = 1 ∧ M.1 1 1 = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hmul :
        (u : ↥(_root_.Matrix.upperTriangularSubring (Fin 2) (ZMod 2))) * ↑u⁻¹ = 1 := u.mul_inv
    have hent := mul_entries_upperTriangularFinTwo
      (u : ↥(_root_.Matrix.upperTriangularSubring (Fin 2) (ZMod 2))) ↑u⁻¹
    have h00 : (u : ↥(_root_.Matrix.upperTriangularSubring (Fin 2) (ZMod 2))).1 0 0 *
        (↑u⁻¹ : ↥(_root_.Matrix.upperTriangularSubring (Fin 2) (ZMod 2))).1 0 0 = 1 := by
      rw [← hent.1, hmul]
      rfl
    have h11 : (u : ↥(_root_.Matrix.upperTriangularSubring (Fin 2) (ZMod 2))).1 1 1 *
        (↑u⁻¹ : ↥(_root_.Matrix.upperTriangularSubring (Fin 2) (ZMod 2))).1 1 1 = 1 := by
      rw [← hent.2.2, hmul]
      rfl
    refine ⟨?_, ?_⟩
    · rcases zmod_two_eq_zero_or_one
        ((u : ↥(_root_.Matrix.upperTriangularSubring (Fin 2) (ZMod 2))).1 0 0) with ha | ha
      · rw [ha, zero_mul] at h00
        exact False.elim (zero_ne_one h00)
      · exact ha
    · rcases zmod_two_eq_zero_or_one
        ((u : ↥(_root_.Matrix.upperTriangularSubring (Fin 2) (ZMod 2))).1 1 1) with hc | hc
      · rw [hc, zero_mul] at h11
        exact False.elim (zero_ne_one h11)
      · exact hc
  · rintro ⟨h00, h11⟩
    have hsq : M * M = 1 := by
      apply (upperTriangularSubringFinTwoEquiv (ZMod 2)).injective
      have hent := mul_entries_upperTriangularFinTwo M M
      rw [upperTriangularSubringFinTwoEquiv_apply, upperTriangularSubringFinTwoEquiv_apply,
        hent.1, hent.2.1, hent.2.2, h00, h11]
      rcases zmod_two_eq_zero_or_one (M.1 0 1) with hb | hb <;>
        · rw [hb]; decide
    exact isUnit_iff_exists_inv.mpr ⟨M, hsq⟩

/-- The `2 × 2` upper-triangular matrix ring over `ZMod 2` is noncommutative. -/
theorem not_comm_upperTriangularSubring_fin_two_zmod_two :
    ∃ A B : ↥(_root_.Matrix.upperTriangularSubring (Fin 2) (ZMod 2)), A * B ≠ B * A := by
  let A : ↥(_root_.Matrix.upperTriangularSubring (Fin 2) (ZMod 2)) :=
    ⟨_root_.Matrix.single 0 0 1, _root_.Matrix.single_mem_upperTriangularSubring le_rfl 1⟩
  let B : ↥(_root_.Matrix.upperTriangularSubring (Fin 2) (ZMod 2)) :=
    ⟨_root_.Matrix.single 0 1 1,
      _root_.Matrix.single_mem_upperTriangularSubring (by decide : (0 : Fin 2) ≤ 1) 1⟩
  refine ⟨A, B, fun hab ↦ ?_⟩
  have hAB := (mul_entries_upperTriangularFinTwo A B).2.1
  have hBA := (mul_entries_upperTriangularFinTwo B A).2.1
  rw [hab] at hAB
  have h10 : (1 : ZMod 2) = 0 := by
    simpa [A, B] using hAB.symm.trans hBA
  exact one_ne_zero h10

/-- An element of `Matrix.upperTriangularSubring (Fin 2) (ZMod 2)` is a two-sided zero divisor if
and only if it is nonzero and at least one of its diagonal entries `(0, 0)` or `(1, 1)` is `0`. -/
theorem mem_twoSidedZeroDivisors_upperTriangularSubring_fin_two_zmod_two_iff
    {M : ↥(_root_.Matrix.upperTriangularSubring (Fin 2) (ZMod 2))} :
    M ∈ Ring.twoSidedZeroDivisors ↥(_root_.Matrix.upperTriangularSubring (Fin 2) (ZMod 2)) ↔
      M ≠ 0 ∧ (M.1 0 0 = 0 ∨ M.1 1 1 = 0) := by
  rw [Ring.mem_twoSidedZeroDivisors_iff, Ring.isTwoSidedZeroDivisor_iff_ne_zero_and_not_isUnit,
    isUnit_upperTriangularSubring_fin_two_zmod_two_iff]
  refine and_congr_right fun _ ↦ ?_
  rcases zmod_two_eq_zero_or_one (M.1 0 0) with ha | ha <;>
    rcases zmod_two_eq_zero_or_one (M.1 1 1) with hc | hc <;>
    · rw [ha, hc]; decide

/-- Explicit five-element description of the two-sided zero divisors of
`Matrix.upperTriangularSubring (Fin 2) (ZMod 2)` via `Matrix.upperTriangularSubringFinTwoEquiv`. -/
theorem twoSidedZeroDivisors_upperTriangularSubring_fin_two_zmod_two :
    Ring.twoSidedZeroDivisors ↥(_root_.Matrix.upperTriangularSubring (Fin 2) (ZMod 2)) =
      (upperTriangularSubringFinTwoEquiv (ZMod 2)).symm ''
        {(1, 0, 0), (1, 1, 0), (0, 0, 1), (0, 1, 1), (0, 1, 0)} := by
  ext M
  rw [mem_twoSidedZeroDivisors_upperTriangularSubring_fin_two_zmod_two_iff]
  constructor
  · rintro ⟨hM0, hdiag⟩
    refine ⟨upperTriangularSubringFinTwoEquiv (ZMod 2) M, ?_,
      (upperTriangularSubringFinTwoEquiv (ZMod 2)).symm_apply_apply M⟩
    have hp0 : upperTriangularSubringFinTwoEquiv (ZMod 2) M ≠ (0, 0, 0) := fun hp ↦
      hM0 ((upperTriangularSubringFinTwoEquiv (ZMod 2)).injective (hp.trans rfl))
    rw [upperTriangularSubringFinTwoEquiv_apply] at hp0 ⊢
    generalize M.1 0 0 = a at hp0 hdiag ⊢
    generalize M.1 0 1 = b at hp0 ⊢
    generalize M.1 1 1 = c at hp0 hdiag ⊢
    rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one c with rfl | rfl <;>
      simp_all
  · rintro ⟨⟨a, b, c⟩, hp, rfl⟩
    have happly :
        upperTriangularSubringFinTwoEquiv (ZMod 2)
          ((upperTriangularSubringFinTwoEquiv (ZMod 2)).symm (a, b, c)) = (a, b, c) :=
      (upperTriangularSubringFinTwoEquiv (ZMod 2)).apply_symm_apply (a, b, c)
    rw [upperTriangularSubringFinTwoEquiv_apply] at happly
    have ha : ((upperTriangularSubringFinTwoEquiv (ZMod 2)).symm (a, b, c)).1 0 0 = a :=
      congrArg Prod.fst happly
    have hc : ((upperTriangularSubringFinTwoEquiv (ZMod 2)).symm (a, b, c)).1 1 1 = c :=
      congrArg (fun q ↦ q.2.2) happly
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · have h0' : (a, b, c) = (0, 0, 0) := by
        simpa using congrArg (upperTriangularSubringFinTwoEquiv (ZMod 2)) h0
      rw [h0'] at hp
      simp at hp
    · rw [ha, hc]
      rcases hp with h | h | h | h | h <;>
        · injection h with ha' hbc
          injection hbc with _ hc'
          subst ha' hc'
          decide

/-- The `2 × 2` upper-triangular matrix ring over `ZMod 2` has exactly `5` two-sided zero
divisors. -/
theorem ncard_twoSidedZeroDivisors_upperTriangularSubring_fin_two_zmod_two :
    (Ring.twoSidedZeroDivisors ↥(_root_.Matrix.upperTriangularSubring (Fin 2) (ZMod 2))).ncard =
      5 := by
  let S : Finset (ZMod 2 × ZMod 2 × ZMod 2) :=
    {(1, 0, 0), (1, 1, 0), (0, 0, 1), (0, 1, 1), (0, 1, 0)}
  have hS : (S : Set (ZMod 2 × ZMod 2 × ZMod 2)) =
      {(1, 0, 0), (1, 1, 0), (0, 0, 1), (0, 1, 1), (0, 1, 0)} := by
    simp [S]
  rw [twoSidedZeroDivisors_upperTriangularSubring_fin_two_zmod_two, ← hS,
    Set.ncard_image_of_injective _ (upperTriangularSubringFinTwoEquiv (ZMod 2)).symm.injective,
    Set.ncard_coe_finset]
  decide

end UpperTriangularZModTwo

end Matrix

/-! ### 2. Classification of noncommutative unital rings of order `≤ 9` -/

namespace Ring

section CyclicQuotient

/-- Any unital ring whose additive quotient modulo `AddSubgroup.zmultiples (1 : R)` is cyclic is
commutative. -/
theorem commutative_of_isAddCyclic_quotient_zmultiples {R : Type*} [_root_.Ring R]
    [IsAddCyclic (R ⧸ AddSubgroup.zmultiples (1 : R))] (x y : R) :
    x * y = y * x := by
  obtain ⟨q, hq⟩ := IsAddCyclic.exists_generator (α := R ⧸ AddSubgroup.zmultiples (1 : R))
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective q
  have hdecomp : ∀ r : R, ∃ a b : ℤ, r = (a : R) + (b : R) * g := fun r ↦ by
    obtain ⟨b, hb⟩ := AddSubgroup.mem_zmultiples_iff.mp (hq (QuotientAddGroup.mk r))
    have hmem : r - b • g ∈ AddSubgroup.zmultiples (1 : R) := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_zsmul, hb,
        sub_self]
    obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
    rw [zsmul_one, zsmul_eq_mul] at ha
    exact ⟨a, b, eq_add_of_sub_eq ha.symm⟩
  obtain ⟨a₁, b₁, rfl⟩ := hdecomp x
  obtain ⟨a₂, b₂, rfl⟩ := hdecomp y
  have hexpand : ∀ u₁ v₁ u₂ v₂ : ℤ,
      ((u₁ : R) + (v₁ : R) * g) * ((u₂ : R) + (v₂ : R) * g) =
        ((u₁ * u₂ : ℤ) : R) + ((u₁ * v₂ + v₁ * u₂ : ℤ) : R) * g +
          ((v₁ * v₂ : ℤ) : R) * (g * g) := fun u₁ v₁ u₂ v₂ ↦ by
    have hcomm_u₂ : g * (u₂ : R) = (u₂ : R) * g := (Int.cast_commute u₂ g).eq.symm
    have hcomm_v₂ : g * ((v₂ : R) * g) = (v₂ : R) * (g * g) := by
      rw [← mul_assoc, (Int.cast_commute v₂ g).eq.symm, mul_assoc]
    simp only [add_mul, mul_add, Int.cast_add, Int.cast_mul]
    rw [mul_assoc (v₁ : R) g (u₂ : R), hcomm_u₂, ← mul_assoc (v₁ : R) (u₂ : R) g,
      mul_assoc (v₁ : R) g ((v₂ : R) * g), hcomm_v₂, ← mul_assoc (v₁ : R) (v₂ : R) (g * g),
      ← mul_assoc (u₁ : R) (v₂ : R) g]
    abel
  rw [hexpand a₁ b₁ a₂ b₂, hexpand a₂ b₂ a₁ b₁]
  have h1 : a₁ * a₂ = a₂ * a₁ := Int.mul_comm a₁ a₂
  have h2 : a₁ * b₂ + b₁ * a₂ = a₂ * b₁ + b₂ * a₁ := by ring
  have h3 : b₁ * b₂ = b₂ * b₁ := Int.mul_comm b₁ b₂
  rw [h1, h2, h3]

/-- Every finite noncommutative unital ring `R` of cardinality at most `9` has cardinality `8` and
additive order of `1` equal to `2`. -/
theorem card_eq_eight_and_addOrderOf_one_eq_two_of_card_le_nine_not_comm {R : Type*}
    [_root_.Ring R] [Finite R] (hcard : Nat.card R ≤ 9) (hnc : ∃ x y : R, x * y ≠ y * x) :
    Nat.card R = 8 ∧ addOrderOf (1 : R) = 2 := by
  let H : AddSubgroup R := AddSubgroup.zmultiples (1 : R)
  have hmul : Nat.card ↥H * H.index = Nat.card R := AddSubgroup.card_mul_index H
  have hH : Nat.card ↥H = addOrderOf (1 : R) := Nat.card_zmultiples (1 : R)
  rw [hH] at hmul
  have hposR : 0 < Nat.card R := Nat.card_pos
  have hord_pos : 0 < addOrderOf (1 : R) := by
    by_contra h0
    have hz : addOrderOf (1 : R) = 0 := by omega
    rw [hz, zero_mul] at hmul
    omega
  have hord_ne_one : addOrderOf (1 : R) ≠ 1 := fun h1 ↦ by
    have hone : (1 : R) = 0 := by
      have hnsmul := addOrderOf_nsmul_eq_zero (1 : R)
      rwa [h1, one_nsmul] at hnsmul
    obtain ⟨x, y, hxy⟩ := hnc
    apply hxy
    have hx : x = 0 := by rw [← mul_one x, hone, mul_zero]
    have hy : y = 0 := by rw [← mul_one y, hone, mul_zero]
    rw [hx, hy]
  have hord_ge : 2 ≤ addOrderOf (1 : R) := by omega
  have hidx_pos : 1 ≤ H.index := by
    by_contra h0
    have hz : H.index = 0 := by omega
    rw [hz, mul_zero] at hmul
    omega
  have hidx_le : H.index ≤ 4 := by
    have hle : 2 * H.index ≤ addOrderOf (1 : R) * H.index :=
      Nat.mul_le_mul_right H.index hord_ge
    omega
  have hnot_cyc : ¬IsAddCyclic (R ⧸ H) := fun hcyc ↦ by
    obtain ⟨x, y, hxy⟩ := hnc
    exact hxy (@commutative_of_isAddCyclic_quotient_zmultiples R _ hcyc x y)
  have hqcard : Nat.card (R ⧸ H) = H.index := rfl
  interval_cases hidx : H.index
  · exfalso
    have hsub : Subsingleton (R ⧸ H) := (Nat.card_eq_one_iff_unique.mp hqcard).1
    exact hnot_cyc isAddCyclic_of_subsingleton
  · exfalso
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact hnot_cyc (isAddCyclic_of_prime_card hqcard)
  · exfalso
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact hnot_cyc (isAddCyclic_of_prime_card hqcard)
  · omega

end CyclicQuotient

section OrderEightClassification

/-! #### Characteristic-two `ZMod 2` scalar and linear-combination helpers -/

private lemma add_self_eq_zero_of_addOrderOf_one_eq_two {R : Type*} [_root_.Ring R]
    (h2 : addOrderOf (1 : R) = 2) (x : R) :
    x + x = 0 := by
  have h11 : (1 : R) + 1 = 0 := by
    have hnsmul : (2 : ℕ) • (1 : R) = 0 := by
      rw [← h2]
      exact addOrderOf_nsmul_eq_zero (1 : R)
    rwa [two_nsmul] at hnsmul
  calc
    x + x = x * (1 + 1) := by rw [mul_add, mul_one]
    _ = 0 := by rw [h11, mul_zero]

private lemma eq_of_add_eq_zero_of_charTwo {R : Type*} [_root_.Ring R]
    (hchar : ∀ r : R, r + r = 0) {x y : R} (hxy : x + y = 0) :
    x = y := by
  calc
    x = x + (y + y) := by rw [hchar y, add_zero]
    _ = (x + y) + y := by abel
    _ = y := by rw [hxy, zero_add]

private def zmodTwoAct {R : Type*} [Zero R] (a : ZMod 2) (x : R) : R :=
  if a = 0 then 0 else x

@[simp]
private lemma zmodTwoAct_zero {R : Type*} [Zero R] (x : R) :
    zmodTwoAct 0 x = 0 :=
  rfl

@[simp]
private lemma zmodTwoAct_one {R : Type*} [Zero R] (x : R) :
    zmodTwoAct 1 x = x :=
  rfl

@[simp]
private lemma zmodTwoAct_zero_right {R : Type*} [Zero R] (a : ZMod 2) :
    zmodTwoAct a (0 : R) = 0 := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> rfl

private lemma zmodTwoAct_add_left {R : Type*} [_root_.Ring R] (hchar : ∀ r : R, r + r = 0)
    (a b : ZMod 2) (x : R) :
    zmodTwoAct (a + b) x = zmodTwoAct a x + zmodTwoAct b x := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl
  · simp
  · simp
  · simp
  · change zmodTwoAct 0 x = x + x
    rw [zmodTwoAct_zero, hchar x]

private lemma zmodTwoAct_mul_zmodTwoAct {R : Type*} [_root_.Ring R]
    (a b : ZMod 2) (x y : R) :
    zmodTwoAct a x * zmodTwoAct b y = zmodTwoAct (a * b) (x * y) := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
    simp

private lemma mul_zmodTwoAct {R : Type*} [_root_.Ring R] (x : R) (a : ZMod 2) (y : R) :
    x * zmodTwoAct a y = zmodTwoAct a (x * y) := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> simp

private lemma zmodTwoAct_mul {R : Type*} [_root_.Ring R] (a : ZMod 2) (x y : R) :
    zmodTwoAct a x * y = zmodTwoAct a (x * y) := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> simp

private def linComb3 {R : Type*} [_root_.Ring R] (u v w : R) (p : ZMod 2 × ZMod 2 × ZMod 2) : R :=
  zmodTwoAct p.1 u + zmodTwoAct p.2.1 v + zmodTwoAct p.2.2 w

private lemma linComb3_apply {R : Type*} [_root_.Ring R] (u v w : R)
    (p : ZMod 2 × ZMod 2 × ZMod 2) :
    linComb3 u v w p = zmodTwoAct p.1 u + zmodTwoAct p.2.1 v + zmodTwoAct p.2.2 w :=
  rfl

private lemma linComb3_add {R : Type*} [_root_.Ring R] (hchar : ∀ r : R, r + r = 0) (u v w : R)
    (p q : ZMod 2 × ZMod 2 × ZMod 2) :
    linComb3 u v w (p + q) = linComb3 u v w p + linComb3 u v w q := by
  rcases p with ⟨a₁, b₁, c₁⟩
  rcases q with ⟨a₂, b₂, c₂⟩
  simp only [linComb3_apply, Prod.fst_add, Prod.snd_add, zmodTwoAct_add_left hchar]
  abel

private lemma card_zmod_two_triple : Nat.card (ZMod 2 × ZMod 2 × ZMod 2) = 8 := by
  rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card]

private lemma zmod_two_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
    revert h <;> decide

private lemma linComb3_surjective_of_indep {R : Type*} [_root_.Ring R] [Finite R]
    (hcard : Nat.card R = 8) (hchar : ∀ r : R, r + r = 0) {u v w : R}
    (h0 : ∀ a b c : ZMod 2,
      zmodTwoAct a u + zmodTwoAct b v + zmodTwoAct c w = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    Function.Surjective (linComb3 u v w) := by
  have hinj : Function.Injective (linComb3 u v w) := fun p q hpq ↦ by
    have hsum : linComb3 u v w (p + q) = 0 := by
      rw [linComb3_add hchar, hpq, hchar]
    obtain ⟨ha, hb, hc⟩ := h0 (p + q).1 (p + q).2.1 (p + q).2.2 hsum
    exact Prod.ext (zmod_two_eq_of_add_eq_zero ha)
      (Prod.ext (zmod_two_eq_of_add_eq_zero hb) (zmod_two_eq_of_add_eq_zero hc))
  exact ((Nat.bijective_iff_injective_and_card (linComb3 u v w)).mpr
    ⟨hinj, card_zmod_two_triple.trans hcard.symm⟩).2

/-! #### Quadratic dichotomy and exclusion of `x² = 1 + x` -/

private lemma sq_mem_four_of_card_eight {R : Type*} [_root_.Ring R] [Finite R]
    (hcard : Nat.card R = 8) (hchar : ∀ r : R, r + r = 0)
    (hnc : ∃ x y : R, x * y ≠ y * x) (x : R) :
    x * x = 0 ∨ x * x = 1 ∨ x * x = x ∨ x * x = 1 + x := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hx2_0, hx2_1, hx2_x, hx2_1x⟩
  have h10 : (1 : R) ≠ 0 := fun h ↦ hx2_0 (by rw [← mul_one x, h, mul_zero, mul_zero])
  have hx0 : x ≠ 0 := fun h ↦ hx2_0 (by rw [h, mul_zero])
  have hx1 : x ≠ 1 := fun h ↦ hx2_1 (by rw [h, mul_one])
  have hsurj : Function.Surjective (linComb3 (1 : R) x (x * x)) :=
    linComb3_surjective_of_indep hcard hchar fun a b c hsum ↦ by
      rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
        rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
        rcases zmod_two_eq_zero_or_one c with rfl | rfl
      · exact ⟨rfl, rfl, rfl⟩
      · simp only [zmodTwoAct_zero, zmodTwoAct_one, zero_add] at hsum
        exact False.elim (hx2_0 hsum)
      · simp only [zmodTwoAct_zero, zmodTwoAct_one, zero_add, add_zero] at hsum
        exact False.elim (hx0 hsum)
      · simp only [zmodTwoAct_zero, zmodTwoAct_one, zero_add] at hsum
        exact False.elim (hx2_x (eq_of_add_eq_zero_of_charTwo hchar hsum).symm)
      · simp only [zmodTwoAct_zero, zmodTwoAct_one, add_zero] at hsum
        exact False.elim (h10 hsum)
      · simp only [zmodTwoAct_zero, zmodTwoAct_one, add_zero] at hsum
        exact False.elim (hx2_1 (eq_of_add_eq_zero_of_charTwo hchar hsum).symm)
      · simp only [zmodTwoAct_zero, zmodTwoAct_one, add_zero] at hsum
        exact False.elim (hx1 (eq_of_add_eq_zero_of_charTwo hchar hsum).symm)
      · simp only [zmodTwoAct_one] at hsum
        exact False.elim (hx2_1x (eq_of_add_eq_zero_of_charTwo hchar hsum).symm)
  obtain ⟨r, s, hrs⟩ := hnc
  obtain ⟨⟨a₁, b₁, c₁⟩, rfl⟩ := hsurj r
  obtain ⟨⟨a₂, b₂, c₂⟩, rfl⟩ := hsurj s
  apply hrs
  have hcomm_xx_x : (x * x) * x = x * (x * x) := mul_assoc x x x
  simp only [linComb3_apply, add_mul, mul_add, zmodTwoAct_mul_zmodTwoAct, one_mul, mul_one]
  rw [hcomm_xx_x, mul_comm a₁ a₂, mul_comm b₁ b₂, mul_comm c₁ c₂, mul_comm a₁ b₂, mul_comm b₁ a₂,
    mul_comm a₁ c₂, mul_comm c₁ a₂, mul_comm b₁ c₂, mul_comm c₁ b₂]
  abel

private lemma sq_ne_one_add_self_of_card_eight {R : Type*} [_root_.Ring R] [Finite R]
    (hcard : Nat.card R = 8) (hchar : ∀ r : R, r + r = 0)
    (hnc : ∃ r s : R, r * s ≠ s * r) (x : R) :
    x * x ≠ 1 + x := by
  intro hxx
  have h10 : (1 : R) ≠ 0 := by
    obtain ⟨r, s, hrs⟩ := hnc
    intro h
    apply hrs
    have hr : r = 0 := by rw [← mul_one r, h, mul_zero]
    have hs : s = 0 := by rw [← mul_one s, h, mul_zero]
    rw [hr, hs]
  have hx0 : x ≠ 0 := fun h ↦ by
    rw [h, mul_zero, add_zero] at hxx
    exact h10 hxx.symm
  have hx1 : x ≠ 1 := fun h ↦ by
    rw [h, mul_one, hchar 1] at hxx
    exact h10 hxx
  have hex_y : ∃ y : R, y ≠ 0 ∧ y ≠ 1 ∧ y ≠ x ∧ y ≠ 1 + x := by
    by_contra hall
    push Not at hall
    have hmem : ∀ z : R, ∃ p : ZMod 2 × ZMod 2,
        z = zmodTwoAct p.1 (1 : R) + zmodTwoAct p.2 x := fun z ↦ by
      by_cases hz0 : z = 0
      · exact ⟨(0, 0), by simp [hz0]⟩
      by_cases hz1 : z = 1
      · exact ⟨(1, 0), by simp [hz1]⟩
      by_cases hzx : z = x
      · exact ⟨(0, 1), by simp [hzx]⟩
      exact ⟨(1, 1), by simp [hall z hz0 hz1 hzx]⟩
    obtain ⟨r, s, hrs⟩ := hnc
    obtain ⟨⟨a₁, b₁⟩, rfl⟩ := hmem r
    obtain ⟨⟨a₂, b₂⟩, rfl⟩ := hmem s
    apply hrs
    simp only [add_mul, mul_add, zmodTwoAct_mul_zmodTwoAct, one_mul, mul_one]
    rw [mul_comm a₁ a₂, mul_comm b₁ b₂, mul_comm a₁ b₂, mul_comm b₁ a₂]
    abel
  obtain ⟨y, hy0, hy1, hyx, hy1x⟩ := hex_y
  have hx_inv : (1 + x) * x = 1 := by
    rw [add_mul, one_mul, hxx]
    calc
      x + (1 + x) = 1 + (x + x) := by abel
      _ = 1 := by rw [hchar x, add_zero]
  have hx_inv' : x * (1 + x) = 1 := by
    rw [mul_add, mul_one, hxx]
    calc
      x + (1 + x) = 1 + (x + x) := by abel
      _ = 1 := by rw [hchar x, add_zero]
  let g : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) → R := fun q ↦
    (zmodTwoAct q.1.1 (1 : R) + zmodTwoAct q.1.2 x) +
      (zmodTwoAct q.2.1 (1 : R) + zmodTwoAct q.2.2 x) * y
  have hg_add : ∀ p q, g (p + q) = g p + g q := fun p q ↦ by
    simp only [g, Prod.fst_add, Prod.snd_add, zmodTwoAct_add_left hchar, add_mul]
    abel
  have hy_not_span : ∀ a b : ZMod 2, y ≠ zmodTwoAct a (1 : R) + zmodTwoAct b x := fun a b ↦ by
    rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
      simp [hy0, hy1, hyx, hy1x]
  have hg_inj : Function.Injective g := fun p q hpq ↦ by
    have hsum : g (p + q) = 0 := by rw [hg_add, hpq, hchar]
    have hd : (zmodTwoAct (p + q).2.1 (1 : R) + zmodTwoAct (p + q).2.2 x) * y =
        zmodTwoAct (p + q).1.1 (1 : R) + zmodTwoAct (p + q).1.2 x :=
      (eq_of_add_eq_zero_of_charTwo hchar hsum).symm
    rcases hpq_eq : p + q with ⟨⟨a, b⟩, ⟨c, e⟩⟩
    rw [hpq_eq] at hd
    dsimp at hd
    have hce : c = 0 ∧ e = 0 := by
      rcases zmod_two_eq_zero_or_one c with rfl | rfl <;>
        rcases zmod_two_eq_zero_or_one e with rfl | rfl
      · exact ⟨rfl, rfl⟩
      · exfalso
        simp only [zmodTwoAct_zero, zmodTwoAct_one, zero_add] at hd
        have hy_eq : y = (1 + x) * (zmodTwoAct a (1 : R) + zmodTwoAct b x) := by
          rw [← hd, ← mul_assoc, hx_inv, one_mul]
        rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
          rcases zmod_two_eq_zero_or_one b with rfl | rfl
        · simp only [zmodTwoAct_zero, add_zero, mul_zero] at hy_eq
          exact hy0 hy_eq
        · simp only [zmodTwoAct_zero, zmodTwoAct_one, zero_add, hx_inv] at hy_eq
          exact hy1 hy_eq
        · simp only [zmodTwoAct_zero, zmodTwoAct_one, add_zero, mul_one] at hy_eq
          exact hy1x hy_eq
        · simp only [zmodTwoAct_one, mul_add, mul_one, hx_inv] at hy_eq
          have h1x1 : 1 + x + 1 = x := by
            calc
              1 + x + 1 = x + (1 + 1) := by abel
              _ = x := by rw [hchar 1, add_zero]
          rw [h1x1] at hy_eq
          exact hyx hy_eq
      · exfalso
        simp only [zmodTwoAct_zero, zmodTwoAct_one, add_zero, one_mul] at hd
        exact hy_not_span a b hd
      · exfalso
        simp only [zmodTwoAct_one] at hd
        have hy_eq : y = x * (zmodTwoAct a (1 : R) + zmodTwoAct b x) := by
          rw [← hd, ← mul_assoc, hx_inv', one_mul]
        rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
          rcases zmod_two_eq_zero_or_one b with rfl | rfl
        · simp only [zmodTwoAct_zero, add_zero, mul_zero] at hy_eq
          exact hy0 hy_eq
        · simp only [zmodTwoAct_zero, zmodTwoAct_one, zero_add, hxx] at hy_eq
          exact hy1x hy_eq
        · simp only [zmodTwoAct_zero, zmodTwoAct_one, add_zero, mul_one] at hy_eq
          exact hyx hy_eq
        · simp only [zmodTwoAct_one, hx_inv'] at hy_eq
          exact hy1 hy_eq
    rw [hce.1, hce.2] at hd
    simp only [zmodTwoAct_zero, add_zero, zero_mul] at hd
    have hab : a = 0 ∧ b = 0 := by
      rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
        rcases zmod_two_eq_zero_or_one b with rfl | rfl
      · exact ⟨rfl, rfl⟩
      · simp only [zmodTwoAct_zero, zmodTwoAct_one, zero_add] at hd
        exact False.elim (hx0 hd.symm)
      · simp only [zmodTwoAct_zero, zmodTwoAct_one, add_zero] at hd
        exact False.elim (h10 hd.symm)
      · simp only [zmodTwoAct_one] at hd
        exact False.elim (hx1 (eq_of_add_eq_zero_of_charTwo hchar hd.symm).symm)
    rw [hab.1, hab.2, hce.1, hce.2] at hpq_eq
    rcases p with ⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩
    rcases q with ⟨⟨q1, q2⟩, ⟨q3, q4⟩⟩
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at hpq_eq
    rcases hpq_eq with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact Prod.ext
      (Prod.ext (zmod_two_eq_of_add_eq_zero h1) (zmod_two_eq_of_add_eq_zero h2))
      (Prod.ext (zmod_two_eq_of_add_eq_zero h3) (zmod_two_eq_of_add_eq_zero h4))
  have h16 : Nat.card ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) ≤ Nat.card R :=
    Nat.card_le_card_of_injective g hg_inj
  have hcard16 : Nat.card ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) = 16 := by
    rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card]
  omega

/-! #### Existence of a nontrivial non-central idempotent -/

private lemma exists_nontrivial_idempotent_of_card_eight {R : Type*} [_root_.Ring R] [Finite R]
    (hcard : Nat.card R = 8) (hchar : ∀ r : R, r + r = 0)
    (hnc : ∃ x y : R, x * y ≠ y * x) :
    ∃ e : R, e * e = e ∧ e ≠ 0 ∧ e ≠ 1 := by
  by_contra hnone
  push Not at hnone
  have h10 : (1 : R) ≠ 0 := by
    obtain ⟨r, s, hrs⟩ := hnc
    intro h
    apply hrs
    have hr : r = 0 := by rw [← mul_one r, h, mul_zero]
    have hs : s = 0 := by rw [← mul_one s, h, mul_zero]
    rw [hr, hs]
  have hsq01 : ∀ z : R, z * z = 0 ∨ z * z = 1 := fun z ↦ by
    rcases sq_mem_four_of_card_eight hcard hchar hnc z with hz | hz | hz | hz
    · exact Or.inl hz
    · exact Or.inr hz
    · by_cases hz0 : z = 0
      · exact Or.inl (by rw [hz0, mul_zero])
      · have hz1 : z = 1 := hnone z hz hz0
        exact Or.inr (by rw [hz1, mul_one])
    · exact False.elim (sq_ne_one_add_self_of_card_eight hcard hchar hnc z hz)
  have hnil_comm : ∀ {u v : R}, u * u = 0 → v * v = 0 → u * v = v * u := fun {u v} hu hv ↦ by
    have huv_sq : (u + v) * (u + v) = u * v + v * u := by
      simp only [add_mul, mul_add, hu, hv, zero_add, add_zero]
      exact add_comm (v * u) (u * v)
    rcases hsq01 (u + v) with huv0 | huv1
    · rw [huv_sq] at huv0
      exact eq_of_add_eq_zero_of_charTwo hchar huv0
    · exfalso
      rw [huv_sq] at huv1
      have huvu : (u * v) * u = u := by
        have h := congrArg (u * ·) huv1
        rw [mul_add, ← mul_assoc, hu, zero_mul, zero_add, ← mul_assoc, mul_one] at h
        exact h
      have hidem : (u * v) * (u * v) = u * v := by
        rw [← mul_assoc, huvu]
      by_cases huv_zero : u * v = 0
      · rw [huv_zero, zero_mul] at huvu
        rw [← huvu, zero_mul, mul_zero, add_zero] at huv1
        exact h10 huv1.symm
      · have huv_one : u * v = 1 := hnone (u * v) hidem huv_zero
        have hu0 : u = 0 := by
          calc
            u = u * 1 := (mul_one u).symm
            _ = u * (u * v) := by rw [huv_one]
            _ = (u * u) * v := (mul_assoc u u v).symm
            _ = 0 := by rw [hu, zero_mul]
        rw [hu0, zero_mul] at huv_one
        exact h10 huv_one.symm
  have hsplit : ∀ z : R, ∃ a : ZMod 2, ∃ u : R, u * u = 0 ∧ z = zmodTwoAct a (1 : R) + u :=
    fun z ↦ by
      rcases hsq01 z with hz0 | hz1
      · exact ⟨0, z, hz0, by simp⟩
      · refine ⟨1, z + 1, ?_, ?_⟩
        · simp only [add_mul, mul_add, hz1, mul_one, one_mul]
          calc
            1 + z + (z + 1) = (z + z) + (1 + 1) := by abel
            _ = 0 := by rw [hchar z, hchar 1, add_zero]
        · simp only [zmodTwoAct_one]
          calc
            z = z + (1 + 1) := by rw [hchar 1, add_zero]
            _ = 1 + (z + 1) := by abel
  obtain ⟨r, s, hrs⟩ := hnc
  obtain ⟨a, u, hu, rfl⟩ := hsplit r
  obtain ⟨b, v, hv, rfl⟩ := hsplit s
  apply hrs
  have huv : u * v = v * u := hnil_comm hu hv
  have hau : zmodTwoAct a (1 : R) * v = v * zmodTwoAct a (1 : R) := by
    rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> simp
  have hbu : u * zmodTwoAct b (1 : R) = zmodTwoAct b (1 : R) * u := by
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> simp
  have hab : zmodTwoAct a (1 : R) * zmodTwoAct b (1 : R) =
      zmodTwoAct b (1 : R) * zmodTwoAct a (1 : R) := by
    rw [zmodTwoAct_mul_zmodTwoAct, zmodTwoAct_mul_zmodTwoAct, mul_comm a b]
  simp only [add_mul, mul_add]
  rw [hab, hau, hbu, huv]
  abel

private lemma comm_on_central_idempotent_corner {R : Type*} [_root_.Ring R] [Finite R]
    (hchar : ∀ r : R, r + r = 0) {u : R} (hu_idem : u * u = u) (hu_cent : ∀ r : R, u * r = r * u)
    (hu0 : u ≠ 0) (hcard_le : Nat.card {z : R // u * z = z} ≤ 4)
    {x y : R} (hx : u * x = x) (hy : u * y = y) :
    x * y = y * x := by
  by_cases hx0 : x = 0
  · rw [hx0, zero_mul, mul_zero]
  by_cases hxu : x = u
  · rw [hxu, hu_cent y]
  let g : ZMod 2 × ZMod 2 → {z : R // u * z = z} := fun p ↦
    ⟨zmodTwoAct p.1 u + zmodTwoAct p.2 x, by
      rw [mul_add, mul_zmodTwoAct, mul_zmodTwoAct, hu_idem, hx]⟩
  have hg_inj : Function.Injective g := fun p q hpq ↦ by
    have hval : zmodTwoAct (p.1 + q.1) u + zmodTwoAct (p.2 + q.2) x = 0 := by
      have heq := congrArg Subtype.val hpq
      dsimp [g] at heq
      rw [zmodTwoAct_add_left hchar, zmodTwoAct_add_left hchar]
      calc
        (zmodTwoAct p.1 u + zmodTwoAct q.1 u) + (zmodTwoAct p.2 x + zmodTwoAct q.2 x)
          = (zmodTwoAct p.1 u + zmodTwoAct p.2 x) + (zmodTwoAct q.1 u + zmodTwoAct q.2 x) := by
            abel
        _ = 0 := by rw [heq, hchar]
    have hpq0 : p.1 + q.1 = 0 ∧ p.2 + q.2 = 0 := by
      rcases zmod_two_eq_zero_or_one (p.1 + q.1) with ha | ha <;>
        rcases zmod_two_eq_zero_or_one (p.2 + q.2) with hb | hb
      · exact ⟨ha, hb⟩
      · rw [ha, hb] at hval
        simp only [zmodTwoAct_zero, zmodTwoAct_one, zero_add] at hval
        exact False.elim (hx0 hval)
      · rw [ha, hb] at hval
        simp only [zmodTwoAct_zero, zmodTwoAct_one, add_zero] at hval
        exact False.elim (hu0 hval)
      · rw [ha, hb] at hval
        simp only [zmodTwoAct_one] at hval
        exact False.elim (hxu (eq_of_add_eq_zero_of_charTwo hchar hval).symm)
    exact Prod.ext (zmod_two_eq_of_add_eq_zero hpq0.1) (zmod_two_eq_of_add_eq_zero hpq0.2)
  have hcard4 : Nat.card (ZMod 2 × ZMod 2) = 4 := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card]
  have hge4 : 4 ≤ Nat.card {z : R // u * z = z} := by
    rw [← hcard4]
    exact Nat.card_le_card_of_injective g hg_inj
  have hsurj : Function.Surjective g :=
    ((Nat.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by omega⟩).2
  obtain ⟨⟨a, b⟩, hab⟩ := hsurj ⟨y, hy⟩
  have hy_eq : y = zmodTwoAct a u + zmodTwoAct b x := (congrArg Subtype.val hab).symm
  rw [hy_eq, mul_add, add_mul, mul_zmodTwoAct, zmodTwoAct_mul, mul_zmodTwoAct, zmodTwoAct_mul,
    hu_cent x]

/-- Every finite noncommutative unital ring `R` of cardinality `8` with `addOrderOf (1 : R) = 2`
possesses a nontrivial non-central idempotent. -/
theorem exists_noncentral_idempotent_of_card_eight_not_comm {R : Type*} [_root_.Ring R] [Finite R]
    (hcard : Nat.card R = 8) (h2 : addOrderOf (1 : R) = 2) (hnc : ∃ x y : R, x * y ≠ y * x) :
    ∃ e : R, e * e = e ∧ e ≠ 0 ∧ e ≠ 1 ∧ ∃ r : R, e * r ≠ r * e := by
  have hchar : ∀ r : R, r + r = 0 := add_self_eq_zero_of_addOrderOf_one_eq_two h2
  obtain ⟨e, he_idem, he0, he1⟩ := exists_nontrivial_idempotent_of_card_eight hcard hchar hnc
  refine ⟨e, he_idem, he0, he1, ?_⟩
  by_contra hcent
  push Not at hcent
  let f : R := 1 + e
  have hf_idem : f * f = f := by
    dsimp [f]
    simp only [add_mul, mul_add, one_mul, mul_one, he_idem, hchar, add_zero]
  have hf_cent : ∀ r : R, f * r = r * f := fun r ↦ by
    dsimp [f]
    rw [add_mul, mul_add, one_mul, mul_one, hcent r]
  have hef : e * f = 0 := by
    dsimp [f]
    rw [mul_add, mul_one, he_idem, hchar e]
  have hfe : f * e = 0 := by rw [← hcent f, hef]
  have he_add_f : e + f = 1 := by
    dsimp [f]
    calc
      e + (1 + e) = 1 + (e + e) := by abel
      _ = 1 := by rw [hchar e, add_zero]
  have hf0 : f ≠ 0 := fun h ↦ he1 (eq_of_add_eq_zero_of_charTwo hchar h).symm
  let splitEquiv : {z : R // e * z = z} × {z : R // f * z = z} ≃ R :=
    { toFun := fun p ↦ p.1.1 + p.2.1
      invFun := fun r ↦ (⟨e * r, by rw [← mul_assoc, he_idem]⟩,
        ⟨f * r, by rw [← mul_assoc, hf_idem]⟩)
      left_inv := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ by
        apply Prod.ext <;> apply Subtype.ext <;> dsimp
        · rw [mul_add, hx, ← hy, ← mul_assoc, hef, zero_mul, add_zero]
        · rw [mul_add, ← hx, ← mul_assoc, hfe, zero_mul, zero_add, hy]
      right_inv := fun r ↦ by
        dsimp
        rw [← add_mul, he_add_f, one_mul] }
  have hprod : Nat.card {z : R // e * z = z} * Nat.card {z : R // f * z = z} = 8 := by
    rw [← Nat.card_prod, Nat.card_congr splitEquiv, hcard]
  have hcard_e_ge : 2 ≤ Nat.card {z : R // e * z = z} := by
    have : Nontrivial {z : R // e * z = z} :=
      ⟨⟨0, mul_zero e⟩, ⟨e, he_idem⟩, fun h ↦ he0 (congrArg Subtype.val h).symm⟩
    exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hcard_f_ge : 2 ≤ Nat.card {z : R // f * z = z} := by
    have : Nontrivial {z : R // f * z = z} :=
      ⟨⟨0, mul_zero f⟩, ⟨f, hf_idem⟩, fun h ↦ hf0 (congrArg Subtype.val h).symm⟩
    exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hcard_e_le : Nat.card {z : R // e * z = z} ≤ 4 := by
    have hle := Nat.mul_le_mul_left (Nat.card {z : R // e * z = z}) hcard_f_ge
    omega
  have hcard_f_le : Nat.card {z : R // f * z = z} ≤ 4 := by
    have hle := Nat.mul_le_mul_right (Nat.card {z : R // f * z = z}) hcard_e_ge
    omega
  obtain ⟨r, s, hrs⟩ := hnc
  apply hrs
  have hr : r = e * r + f * r := by rw [← add_mul, he_add_f, one_mul]
  have hs : s = e * s + f * s := by rw [← add_mul, he_add_f, one_mul]
  have hcomm_e : (e * r) * (e * s) = (e * s) * (e * r) :=
    comm_on_central_idempotent_corner hchar he_idem hcent he0 hcard_e_le
      (by rw [← mul_assoc, he_idem]) (by rw [← mul_assoc, he_idem])
  have hcomm_f : (f * r) * (f * s) = (f * s) * (f * r) :=
    comm_on_central_idempotent_corner hchar hf_idem hf_cent hf0 hcard_f_le
      (by rw [← mul_assoc, hf_idem]) (by rw [← mul_assoc, hf_idem])
  have hcross1 : ∀ u v : R, (e * u) * (f * v) = 0 := fun u v ↦ by
    calc
      (e * u) * (f * v) = (u * e) * (f * v) := by rw [hcent u]
      _ = u * ((e * f) * v) := by simp [mul_assoc]
      _ = 0 := by rw [hef, zero_mul, mul_zero]
  have hcross2 : ∀ u v : R, (f * u) * (e * v) = 0 := fun u v ↦ by
    calc
      (f * u) * (e * v) = (u * f) * (e * v) := by rw [hf_cent u]
      _ = u * ((f * e) * v) := by simp [mul_assoc]
      _ = 0 := by rw [hfe, zero_mul, mul_zero]
  conv_lhs => rw [hr, hs]
  conv_rhs => rw [hs, hr]
  simp only [add_mul, mul_add, hcross1, hcross2, add_zero, zero_add, hcomm_e, hcomm_f]

/-! #### Explicit Peirce isomorphism with `_root_.Matrix.upperTriangularSubring (Fin 2) (ZMod 2)` -/

private noncomputable def ringEquivOfPeirceBasis {R : Type*} [_root_.Ring R] [Finite R]
    (hcard : Nat.card R = 8) (hchar : ∀ r : R, r + r = 0) {e w : R}
    (he_idem : e * e = e) (he0 : e ≠ 0) (he1 : e ≠ 1)
    (hw0 : w ≠ 0) (hew : e * w = w) (hwf : w * (1 + e) = w) :
    R ≃+* ↥(_root_.Matrix.upperTriangularSubring (Fin 2) (ZMod 2)) := by
  let f : R := 1 + e
  have hf0 : f ≠ 0 := fun h ↦ he1 (eq_of_add_eq_zero_of_charTwo hchar h).symm
  have hf_idem : f * f = f := by
    dsimp [f]
    simp only [add_mul, mul_add, one_mul, mul_one, he_idem, hchar, add_zero]
  have hef : e * f = 0 := by
    dsimp [f]
    rw [mul_add, mul_one, he_idem, hchar e]
  have hfe : f * e = 0 := by
    dsimp [f]
    rw [add_mul, one_mul, he_idem, hchar e]
  have hwe : w * e = 0 := by
    calc
      w * e = (w * f) * e := by rw [hwf]
      _ = w * (f * e) := mul_assoc w f e
      _ = 0 := by rw [hfe, mul_zero]
  have hfw : f * w = 0 := by
    calc
      f * w = f * (e * w) := by rw [hew]
      _ = (f * e) * w := (mul_assoc f e w).symm
      _ = 0 := by rw [hfe, zero_mul]
  have hww : w * w = 0 := by
    calc
      w * w = (w * f) * (e * w) := by rw [hwf, hew]
      _ = w * ((f * e) * w) := by simp [mul_assoc]
      _ = 0 := by rw [hfe, zero_mul, mul_zero]
  let ψ : ↥(_root_.Matrix.upperTriangularSubring (Fin 2) (ZMod 2)) → R := fun M ↦
    linComb3 e w f (Matrix.upperTriangularSubringFinTwoEquiv (ZMod 2) M)
  have hψ_add : ∀ M N, ψ (M + N) = ψ M + ψ N := fun M N ↦ by
    have heq : Matrix.upperTriangularSubringFinTwoEquiv (ZMod 2) (M + N) =
        Matrix.upperTriangularSubringFinTwoEquiv (ZMod 2) M +
          Matrix.upperTriangularSubringFinTwoEquiv (ZMod 2) N := rfl
    rw [(show ψ (M + N) = linComb3 e w f
      (Matrix.upperTriangularSubringFinTwoEquiv (ZMod 2) (M + N)) from rfl), heq]
    exact linComb3_add hchar e w f _ _
  have hindep : ∀ a b c : ZMod 2,
      zmodTwoAct a e + zmodTwoAct b w + zmodTwoAct c f = 0 →
        a = 0 ∧ b = 0 ∧ c = 0 := fun a b c hsum ↦ by
    have ha : a = 0 := by
      have h := congrArg (fun z ↦ e * z * e) hsum
      simp only [mul_add, add_mul, mul_zmodTwoAct, zmodTwoAct_mul, he_idem, hew, hwe, hef,
        zero_mul, mul_zero, zmodTwoAct_zero_right, add_zero] at h
      rcases zmod_two_eq_zero_or_one a with rfl | rfl
      · rfl
      · exact False.elim (he0 h)
    have hc : c = 0 := by
      have h := congrArg (fun z ↦ f * z * f) hsum
      simp only [mul_add, mul_zmodTwoAct, zmodTwoAct_mul, hf_idem, hfw, hfe, mul_zero, zero_mul,
        zmodTwoAct_zero_right, zero_add] at h
      rcases zmod_two_eq_zero_or_one c with rfl | rfl
      · rfl
      · simp only [zmodTwoAct_one] at h
        exact False.elim (hf0 h)
    subst ha hc
    simp only [zmodTwoAct_zero, zero_add, add_zero] at hsum
    refine ⟨rfl, ?_, rfl⟩
    rcases zmod_two_eq_zero_or_one b with rfl | rfl
    · rfl
    · exact False.elim (hw0 hsum)
  have hψ_surj : Function.Surjective ψ :=
    (linComb3_surjective_of_indep hcard hchar hindep).comp
      (Matrix.upperTriangularSubringFinTwoEquiv (ZMod 2)).surjective
  have hψ_bij : Function.Bijective ψ := by
    refine ⟨fun M N hMN ↦ ?_, hψ_surj⟩
    have hsum : ψ (M + N) = 0 := by rw [hψ_add, hMN, hchar]
    obtain ⟨ha, hb, hc⟩ := hindep ((M + N).1 0 0) ((M + N).1 0 1) ((M + N).1 1 1) hsum
    have hMN0 : M + N = 0 := (Matrix.upperTriangularSubringFinTwoEquiv (ZMod 2)).injective
      (Prod.ext ha (Prod.ext hb hc))
    have hcharM : ∀ X : ↥(_root_.Matrix.upperTriangularSubring (Fin 2) (ZMod 2)),
        X + X = 0 := fun X ↦ by
      apply (Matrix.upperTriangularSubringFinTwoEquiv (ZMod 2)).injective
      have hZ : ∀ z : ZMod 2, z + z = 0 := by decide
      exact Prod.ext (hZ (X.1 0 0)) (Prod.ext (hZ (X.1 0 1)) (hZ (X.1 1 1)))
    calc
      M = M + (N + N) := by rw [hcharM N, add_zero]
      _ = (M + N) + N := by abel
      _ = N := by rw [hMN0, zero_add]
  have hwf' : w * f = w := hwf
  have hψ_mul : ∀ M N, ψ (M * N) = ψ M * ψ N := fun M N ↦ by
    have hM10 : M.1 1 0 = 0 :=
      Matrix.mem_upperTriangularSubring_iff.mp M.2 (by decide : (0 : Fin 2) < 1)
    have hN10 : N.1 1 0 = 0 :=
      Matrix.mem_upperTriangularSubring_iff.mp N.2 (by decide : (0 : Fin 2) < 1)
    have h00 : (M * N).1 0 0 = M.1 0 0 * N.1 0 0 := by
      simp [Subring.coe_mul, _root_.Matrix.mul_apply, Fin.sum_univ_two, hN10]
    have h01 : (M * N).1 0 1 = M.1 0 0 * N.1 0 1 + M.1 0 1 * N.1 1 1 := by
      simp [Subring.coe_mul, _root_.Matrix.mul_apply, Fin.sum_univ_two]
    have h11 : (M * N).1 1 1 = M.1 1 1 * N.1 1 1 := by
      simp [Subring.coe_mul, _root_.Matrix.mul_apply, Fin.sum_univ_two, hM10]
    have hψ_eval : ∀ X, ψ X =
        zmodTwoAct (X.1 0 0) e + zmodTwoAct (X.1 0 1) w + zmodTwoAct (X.1 1 1) f :=
      fun _ ↦ rfl
    rw [hψ_eval (M * N), hψ_eval M, hψ_eval N, h00, h01, h11, zmodTwoAct_add_left hchar]
    simp only [add_mul, mul_add, zmodTwoAct_mul_zmodTwoAct, he_idem, hew, hef, hwe, hww, hwf',
      hfe, hfw, hf_idem, zmodTwoAct_zero_right, add_zero, zero_add]
    abel
  exact ({ Equiv.ofBijective ψ hψ_bij with
    map_mul' := hψ_mul
    map_add' := hψ_add } : ↥(_root_.Matrix.upperTriangularSubring (Fin 2) (ZMod 2)) ≃+* R).symm

/-- Up to ring isomorphism, the only noncommutative unital ring of cardinality at most `9` is
`Matrix.upperTriangularSubring (Fin 2) (ZMod 2)`. -/
theorem nonempty_ringEquiv_upperTriangular_of_card_le_nine {R : Type*} [_root_.Ring R] [Finite R]
    (hcard : Nat.card R ≤ 9) (hnc : ∃ x y : R, x * y ≠ y * x) :
    Nonempty (R ≃+* ↥(_root_.Matrix.upperTriangularSubring (Fin 2) (ZMod 2))) := by
  obtain ⟨hcard8, h2⟩ := card_eq_eight_and_addOrderOf_one_eq_two_of_card_le_nine_not_comm hcard hnc
  have hchar : ∀ r : R, r + r = 0 := add_self_eq_zero_of_addOrderOf_one_eq_two h2
  obtain ⟨e, he_idem, he0, he1, r₀, hr₀⟩ :=
    exists_noncentral_idempotent_of_card_eight_not_comm hcard8 h2 hnc
  have hf_idem : (1 + e) * (1 + e) = 1 + e := by
    simp only [add_mul, mul_add, one_mul, mul_one, he_idem, hchar, add_zero]
  by_cases h01 : e * r₀ * (1 + e) ≠ 0
  · refine ⟨ringEquivOfPeirceBasis hcard8 hchar he_idem he0 he1 h01 ?_ ?_⟩
    · rw [← mul_assoc, ← mul_assoc, he_idem]
    · rw [mul_assoc, hf_idem]
  · push Not at h01
    have h10 : (1 + e) * r₀ * e ≠ 0 := fun h10 ↦ hr₀ <| by
      have he_add : e + (1 + e) = 1 := by
        calc
          e + (1 + e) = 1 + (e + e) := by abel
          _ = 1 := by rw [hchar e, add_zero]
      have hl : e * r₀ = e * r₀ * e := by
        calc
          e * r₀ = e * r₀ * 1 := (mul_one _).symm
          _ = e * r₀ * (e + (1 + e)) := by rw [he_add]
          _ = e * r₀ * e + e * r₀ * (1 + e) := mul_add _ _ _
          _ = e * r₀ * e := by rw [h01, add_zero]
      have hr : r₀ * e = e * r₀ * e := by
        calc
          r₀ * e = 1 * r₀ * e := by rw [one_mul]
          _ = (e + (1 + e)) * r₀ * e := by rw [he_add]
          _ = e * r₀ * e + (1 + e) * r₀ * e := by simp [add_mul]
          _ = e * r₀ * e := by rw [h10, add_zero]
      exact hl.trans hr.symm
    have hf0 : 1 + e ≠ 0 := fun h ↦ he1 (eq_of_add_eq_zero_of_charTwo hchar h).symm
    have hf1 : 1 + e ≠ 1 := fun h ↦ he0 <| by
      have h' := congrArg (1 + ·) h
      rw [← add_assoc, hchar 1, zero_add] at h'
      exact h'
    have h1f : 1 + (1 + e) = e := by rw [← add_assoc, hchar 1, zero_add]
    refine ⟨ringEquivOfPeirceBasis hcard8 hchar hf_idem hf0 hf1 h10 ?_ ?_⟩
    · rw [← mul_assoc, ← mul_assoc, hf_idem]
    · rw [h1f, mul_assoc, he_idem]

end OrderEightClassification

end Ring

end Papers.arxiv_2604_23423
