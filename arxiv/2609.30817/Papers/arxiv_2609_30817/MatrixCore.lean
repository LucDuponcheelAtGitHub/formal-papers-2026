module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Chandelkar, Samrath Singh Chadha,
   "Quadratic bounds for uncompletable words and matrix mortality", arXiv:2609.30817 (v2),
   https://arxiv.org/abs/2609.30817. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Matrix Mass Averaging, Decay, Padding, and Length Bounds (`arXiv:2609.30817v2`)

Finite matrix-semigroup mass averaging over cyclic shifts, quantitative mass-contraction bounds,
entrywise integer matrix padding inequalities, and quadratic length estimates for the constructed
uncompletable words.

## Main declarations

* `Papers.arxiv_2609_30817.allOnes`, `Papers.arxiv_2609_30817.allOnes_def`,
  `Papers.arxiv_2609_30817.allOnes_apply`
* `Papers.arxiv_2609_30817.mass`, `Papers.arxiv_2609_30817.mass_def`,
  `Papers.arxiv_2609_30817.mass_zero`, `Papers.arxiv_2609_30817.mass_eq_zero_iff`,
  `Papers.arxiv_2609_30817.mass_sum`, `Papers.arxiv_2609_30817.mul_allOnes_mul_entry`,
  `Papers.arxiv_2609_30817.mass_mul_allOnes_mul`,
  `Papers.arxiv_2609_30817.sum_rotated_masses`
* `Papers.arxiv_2609_30817.finite_semigroup_mass_bound`,
  `Papers.arxiv_2609_30817.compressed_mass_bound`,
  `Papers.arxiv_2609_30817.exists_mass_contraction`,
  `Papers.arxiv_2609_30817.exists_mass_drop`
* `Papers.arxiv_2609_30817.rotatedProduct`,
  `Papers.arxiv_2609_30817.rotatedProduct_def`,
  `Papers.arxiv_2609_30817.rotatedProduct_nil`,
  `Papers.arxiv_2609_30817.rotatedProduct_cons`,
  `Papers.arxiv_2609_30817.rotatedProduct_eq`,
  `Papers.arxiv_2609_30817.killing_rotations`,
  `Papers.arxiv_2609_30817.killing_rotations_product`
* `Papers.arxiv_2609_30817.contracting_rotations`,
  `Papers.arxiv_2609_30817.killing_rotations_of_power`,
  `Papers.arxiv_2609_30817.killing_rotations_product_of_power`,
  `Papers.arxiv_2609_30817.four_rotations_of_mass_le_eight`,
  `Papers.arxiv_2609_30817.equality_threshold_counterexample`,
  `Papers.arxiv_2609_30817.app_a_sixteen_fifteen_exact`,
  `Papers.arxiv_2609_30817.forty_two_rotations_of_mass_le_fifteen`
* `Papers.arxiv_2609_30817.instMatrixNatPartialOrder`,
  `Papers.arxiv_2609_30817.matmul_mono`,
  `Papers.arxiv_2609_30817.padded_product_bound`,
  `Papers.arxiv_2609_30817.padded_product_zero`
* `Papers.arxiv_2609_30817.parameterized_length_bound`,
  `Papers.arxiv_2609_30817.universal_length_bound`

## Source correspondence

* `code-bounds-proof.tex` (,
  `\eqref{eq:average}`, , `\eqref{eq:strict-descent}`,
  `\eqref{eq:killed-product}`, `\eqref{eq:length-count}`, ,
  `\eqref{eq:contraction}`, and the Appendix A comparison of $15^{42} \ge 16^{41}$ and
  $15^{43} < 16^{42}$).
* `anc/proof/Proof/MatrixCore.lean`, `CompressedFamily.lean`,
  `MassDecay.lean`, `Padding.lean`, and `LengthBound.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

open scoped BigOperators

/-- The all-ones square matrix over `ℕ` indexed by `ι`. -/
def allOnes {ι : Type*} : Matrix ι ι ℕ := Matrix.of (fun _ _ ↦ 1)

/-- Definitional unfolding of `allOnes`. -/
theorem allOnes_def {ι : Type*} :
    (allOnes : Matrix ι ι ℕ) = Matrix.of (fun _ _ ↦ 1) := rfl

/-- Every entry of `allOnes` equals `1`. -/
@[simp] theorem allOnes_apply {ι : Type*} (i j : ι) :
    (allOnes : Matrix ι ι ℕ) i j = 1 := rfl

section MassBasics

variable {ι : Type*} [Fintype ι]

/-- The total entry sum (mass) of a nonnegative integer matrix. -/
def mass (A : Matrix ι ι ℕ) : ℕ := ∑ i, ∑ j, A i j

/-- Definitional unfolding of `mass`. -/
theorem mass_def (A : Matrix ι ι ℕ) :
    mass A = ∑ i, ∑ j, A i j := rfl

/-- The zero matrix has mass `0`. -/
@[simp] theorem mass_zero : mass (0 : Matrix ι ι ℕ) = 0 := by
  simp [mass_def]

/-- A matrix over `ℕ` has zero mass if and only if it is the zero matrix. -/
theorem mass_eq_zero_iff (A : Matrix ι ι ℕ) : mass A = 0 ↔ A = 0 := by
  constructor
  · intro h
    rw [mass_def] at h
    have hrow (i : ι) : (∑ j, A i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp h i (Finset.mem_univ i)
    ext i j
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp
      (hrow i) j (Finset.mem_univ j)
  · intro h
    simp [h]

/-- Mass is additive over finite sums of matrices. -/
theorem mass_sum {κ : Type*} [Fintype κ] (A : κ → Matrix ι ι ℕ) :
    mass (∑ t, A t) = ∑ t, mass (A t) := by
  simp only [mass_def, Matrix.sum_apply]
  calc
    (∑ i, ∑ j, ∑ t, A t i j) = ∑ i, ∑ t, ∑ j, A t i j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ t, ∑ i, ∑ j, A t i j := Finset.sum_comm

/-- Each entry of `A * allOnes * B` is the product of row sum of `A` and column sum of `B`. -/
theorem mul_allOnes_mul_entry (A B : Matrix ι ι ℕ) (i j : ι) :
    (A * (allOnes : Matrix ι ι ℕ) * B) i j = (∑ t, A i t) * (∑ t, B t j) := by
  simp [Matrix.mul_apply, Finset.mul_sum]

/-- The mass of `A * allOnes * B` equals `mass A * mass B`. -/
theorem mass_mul_allOnes_mul (A B : Matrix ι ι ℕ) :
    mass (A * (allOnes : Matrix ι ι ℕ) * B) = mass A * mass B := by
  simp only [mass_def, mul_allOnes_mul_entry]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  congr 1
  exact Finset.sum_comm

/-- Summing `mass (A * R i * B)` over a family summing to `allOnes` yields `mass A * mass B`. -/
theorem sum_rotated_masses {κ : Type*} [Fintype κ] (A B : Matrix ι ι ℕ)
    (R : κ → Matrix ι ι ℕ) (hR : ∑ i, R i = allOnes) :
    (∑ i, mass (A * R i * B)) = mass A * mass B := by
  rw [← mass_sum, ← Finset.sum_mul, ← Finset.mul_sum, hR]
  exact mass_mul_allOnes_mul A B

/-- A finite multiplicatively closed family containing an averaging family of rotations has total
entry mass at most the number of states. -/
theorem finite_semigroup_mass_bound
    (S : Finset (Matrix ι ι ℕ)) (hS : S.Nonempty)
    (hmul : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S)
    (R : ι → Matrix ι ι ℕ) (hmem : ∀ i, R i ∈ S)
    (hR : ∑ i, R i = allOnes) :
    ∀ A ∈ S, mass A ≤ Fintype.card ι := by
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image S mass hS
  have hprod (i : ι) : mass (B * R i * B) ≤ mass B :=
    hmax _ (hmul _ (hmul _ hB _ (hmem i)) _ hB)
  have hbound : mass B * mass B ≤ Fintype.card ι * mass B := by
    calc
      mass B * mass B = ∑ i, mass (B * R i * B) :=
        (sum_rotated_masses B B R hR).symm
      _ ≤ ∑ _ : ι, mass B := Finset.sum_le_sum (fun i _ ↦ hprod i)
      _ = Fintype.card ι * mass B := by simp
  have hBbound : mass B ≤ Fintype.card ι := by nlinarith
  intro A hA
  exact (hmax A hA).trans hBbound

/-- A finite family of matrices with bounded entries closed under padded multiplication and
containing an averaging rotation family has mass at most `Fintype.card ι`. -/
theorem compressed_mass_bound {α : Type*}
    (T : List α → Matrix ι ι ℕ) (pad : List α)
    (hbinary : ∀ w i j, T w i j ≤ 1)
    (hprod : ∀ u v, T u * T v = T (u ++ pad ++ v))
    (R : ι → Matrix ι ι ℕ) (hRmem : ∀ i, ∃ w, T w = R i)
    (hRsum : ∑ i, R i = allOnes) :
    ∀ w, mass (T w) ≤ Fintype.card ι := by
  classical
  let bounded : Finset (Matrix ι ι ℕ) :=
    Finset.univ.image (fun B : ι → ι → Fin 2 ↦ fun i j ↦ (B i j).val)
  have hbounded (w : List α) : T w ∈ bounded := by
    refine Finset.mem_image.mpr ⟨fun i j ↦ ⟨T w i j, by have := hbinary w i j; omega⟩,
      Finset.mem_univ _, rfl⟩
  let S := bounded.filter (fun A ↦ ∃ w, T w = A)
  have hmem (w : List α) : T w ∈ S :=
    Finset.mem_filter.mpr ⟨hbounded w, ⟨w, rfl⟩⟩
  have hS : S.Nonempty := ⟨T [], hmem []⟩
  have hmul : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S := by
    intro A hA B hB
    obtain ⟨u, rfl⟩ := (Finset.mem_filter.mp hA).2
    obtain ⟨v, rfl⟩ := (Finset.mem_filter.mp hB).2
    rw [hprod]
    exact hmem _
  have hRm (i : ι) : R i ∈ S := by
    obtain ⟨w, hw⟩ := hRmem i
    exact hw ▸ hmem w
  exact fun w ↦ finite_semigroup_mass_bound S hS hmul R hRm hRsum (T w) (hmem w)

/-- Some rotation achieves mass at least as small as the average over the family `R`. -/
theorem exists_mass_contraction {κ : Type*} [Fintype κ] [Nonempty κ]
    (A T : Matrix ι ι ℕ) (R : κ → Matrix ι ι ℕ) (hR : ∑ i, R i = allOnes) :
    ∃ i, Fintype.card κ * mass (A * R i * T) ≤ mass A * mass T := by
  by_contra h
  push Not at h
  have hs := Finset.sum_lt_sum_of_nonempty
    (Finset.univ_nonempty : (Finset.univ : Finset κ).Nonempty) (fun i _ ↦ h i)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Finset.mul_sum, sum_rotated_masses A T R hR] at hs
  exact Nat.lt_irrefl _ hs

/-- A deficient matrix (`mass T < Fintype.card ι`) strictly decreases positive mass after some
rotation. -/
theorem exists_mass_drop (A T : Matrix ι ι ℕ)
    (R : ι → Matrix ι ι ℕ) (hR : ∑ i, R i = allOnes)
    (hT : mass T < Fintype.card ι) (hA : 0 < mass A) :
    ∃ i, mass (A * R i * T) < mass A := by
  have hr : 0 < Fintype.card ι := by omega
  have : Nonempty ι := Fintype.card_pos_iff.mp hr
  obtain ⟨i, hi⟩ := exists_mass_contraction A T R hR
  refine ⟨i, ?_⟩
  by_contra h
  have hmono := Nat.mul_le_mul_left (Fintype.card ι) (Nat.le_of_not_gt h)
  have hstrict := Nat.mul_lt_mul_of_pos_left hT hA
  nlinarith

/-- Iterated left-folded product `A * R i₁ * T * ... * R iₘ * T`. -/
def rotatedProduct {κ : Type*} (T : Matrix ι ι ℕ) (R : κ → Matrix ι ι ℕ)
    (A : Matrix ι ι ℕ) (is : List κ) : Matrix ι ι ℕ :=
  is.foldl (fun B i ↦ B * R i * T) A

/-- Definitional unfolding of `rotatedProduct`. -/
theorem rotatedProduct_def {κ : Type*} (T : Matrix ι ι ℕ) (R : κ → Matrix ι ι ℕ)
    (A : Matrix ι ι ℕ) (is : List κ) :
    rotatedProduct T R A is = is.foldl (fun B i ↦ B * R i * T) A := rfl

/-- `rotatedProduct` on the empty list returns the initial matrix `A`. -/
@[simp] theorem rotatedProduct_nil {κ : Type*} (T : Matrix ι ι ℕ) (R : κ → Matrix ι ι ℕ)
    (A : Matrix ι ι ℕ) :
    rotatedProduct T R A [] = A := rfl

/-- `rotatedProduct` on a cons list inserts `R i * T` on the right of `A`. -/
@[simp] theorem rotatedProduct_cons {κ : Type*} (T : Matrix ι ι ℕ) (R : κ → Matrix ι ι ℕ)
    (A : Matrix ι ι ℕ) (i : κ) (is : List κ) :
    rotatedProduct T R A (i :: is) = rotatedProduct T R (A * R i * T) is := rfl

/-- `rotatedProduct` agrees with right-multiplying `A` by `(is.map fun i ↦ R i * T).prod`. -/
theorem rotatedProduct_eq {κ : Type*} [DecidableEq ι]
    (T : Matrix ι ι ℕ) (R : κ → Matrix ι ι ℕ) (A : Matrix ι ι ℕ) (is : List κ) :
    rotatedProduct T R A is = A * (is.map (fun i ↦ R i * T)).prod := by
  induction is generalizing A with
  | nil => simp
  | cons i is ih =>
    rw [rotatedProduct_cons, ih]
    simp [mul_assoc]

/-- Strict integer mass descent terminates in at most `mass A` rotations. -/
theorem killing_rotations (T : Matrix ι ι ℕ)
    (R : ι → Matrix ι ι ℕ) (hR : ∑ i, R i = allOnes)
    (hT : mass T < Fintype.card ι) (A : Matrix ι ι ℕ) :
    ∃ is : List ι, is.length ≤ mass A ∧ rotatedProduct T R A is = 0 := by
  have aux : ∀ n, ∀ A : Matrix ι ι ℕ, mass A = n →
      ∃ is : List ι, is.length ≤ n ∧ rotatedProduct T R A is = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A hn
      by_cases hz : n = 0
      · refine ⟨[], by simp, ?_⟩
        simpa using (mass_eq_zero_iff A).mp (hn.trans hz)
      · obtain ⟨i, hi⟩ := exists_mass_drop A T R hR hT (by omega)
        obtain ⟨is, hlen, hzero⟩ := ih (mass (A * R i * T)) (by omega) (A * R i * T) rfl
        refine ⟨i :: is, ?_, ?_⟩
        · simp only [List.length_cons]
          omega
        · simpa using hzero
  exact aux (mass A) A rfl

/-- Starting from `T` of mass strictly below `Fintype.card ι`, fewer than `Fintype.card ι`
rotations produce a zero product. -/
theorem killing_rotations_product [DecidableEq ι] (T : Matrix ι ι ℕ)
    (R : ι → Matrix ι ι ℕ) (hR : ∑ i, R i = allOnes)
    (hT : mass T < Fintype.card ι) :
    ∃ is : List ι, is.length < Fintype.card ι ∧
      T * (is.map (fun i ↦ R i * T)).prod = 0 := by
  obtain ⟨is, hlen, hz⟩ := killing_rotations T R hR hT T
  refine ⟨is, hlen.trans_lt hT, ?_⟩
  rwa [rotatedProduct_eq] at hz

/-- After exactly `n` rotations, the mass satisfies the cleared-denominator geometric bound. -/
theorem contracting_rotations {κ : Type*} [Fintype κ] [Nonempty κ] (T : Matrix ι ι ℕ)
    (R : κ → Matrix ι ι ℕ) (hR : ∑ i, R i = allOnes)
    (n : ℕ) (A : Matrix ι ι ℕ) :
    ∃ is : List κ, is.length = n ∧
      Fintype.card κ ^ n * mass (rotatedProduct T R A is) ≤ mass A * mass T ^ n := by
  induction n generalizing A with
  | zero => exact ⟨[], rfl, by simp⟩
  | succ n ih =>
    obtain ⟨i, hi⟩ := exists_mass_contraction A T R hR
    obtain ⟨is, hlen, hbound⟩ := ih (A * R i * T)
    refine ⟨i :: is, by simp [hlen], ?_⟩
    rw [rotatedProduct_cons]
    calc
      Fintype.card κ ^ (n + 1) * mass (rotatedProduct T R (A * R i * T) is)
        = Fintype.card κ *
          (Fintype.card κ ^ n * mass (rotatedProduct T R (A * R i * T) is)) := by
        rw [pow_succ]
        ring
      _ ≤ Fintype.card κ * (mass (A * R i * T) * mass T ^ n) :=
        Nat.mul_le_mul_left _ hbound
      _ = (Fintype.card κ * mass (A * R i * T)) * mass T ^ n := by ring
      _ ≤ (mass A * mass T) * mass T ^ n := Nat.mul_le_mul_right _ hi
      _ = mass A * mass T ^ (n + 1) := by rw [pow_succ]; ring

/-- A geometric mass estimate strictly below `1` certifies a zero rotated product of length `n`. -/
theorem killing_rotations_of_power {κ : Type*} [Fintype κ] [Nonempty κ] (T : Matrix ι ι ℕ)
    (R : κ → Matrix ι ι ℕ) (hR : ∑ i, R i = allOnes)
    (n : ℕ) (A : Matrix ι ι ℕ)
    (hpower : mass A * mass T ^ n < Fintype.card κ ^ n) :
    ∃ is : List κ, is.length = n ∧ rotatedProduct T R A is = 0 := by
  obtain ⟨is, hlen, hmass⟩ := contracting_rotations T R hR n A
  refine ⟨is, hlen, (mass_eq_zero_iff _).mp ?_⟩
  by_contra h
  have hpos : 1 ≤ mass (rotatedProduct T R A is) := by omega
  have hge := Nat.mul_le_mul_left (Fintype.card κ ^ n) hpos
  simp only [mul_one] at hge
  exact (not_lt_of_ge (hge.trans hmass)) hpower

/-- Starting at `T`, `mass T ^ (n + 1) < Fintype.card κ ^ n` guarantees a zero product with `n`
inserted rotations. -/
theorem killing_rotations_product_of_power {κ : Type*} [DecidableEq ι] [Fintype κ] [Nonempty κ]
    (T : Matrix ι ι ℕ) (R : κ → Matrix ι ι ℕ) (hR : ∑ i, R i = allOnes)
    (n : ℕ) (hpower : mass T ^ (n + 1) < Fintype.card κ ^ n) :
    ∃ is : List κ, is.length = n ∧
      T * (is.map (fun i ↦ R i * T)).prod = 0 := by
  obtain ⟨is, hlen, hz⟩ := killing_rotations_of_power T R hR n T
    (by simpa [pow_succ, Nat.mul_comm] using hpower)
  exact ⟨is, hlen, by simpa [rotatedProduct_eq] using hz⟩

end MassBasics

/-- Mass at most `8` in dimension `16` has a `4`-rotation zero product certificate. -/
theorem four_rotations_of_mass_le_eight (T : Matrix (Fin 16) (Fin 16) ℕ)
    (R : Fin 16 → Matrix (Fin 16) (Fin 16) ℕ)
    (hR : ∑ i, R i = allOnes) (hT : mass T ≤ 8) :
    ∃ is : List (Fin 16), is.length = 4 ∧
      T * (is.map (fun i ↦ R i * T)).prod = 0 := by
  apply killing_rotations_product_of_power T R hR 4
  have hpow := Nat.pow_le_pow_left hT 5
  norm_num at hpow ⊢
  omega

/-- Exact threshold comparison for `r = 16`, `s = 15`: `n = 41` fails while `n = 42` succeeds. -/
theorem app_a_sixteen_fifteen_exact : 15 ^ 42 ≥ 16 ^ 41 ∧ 15 ^ 43 < 16 ^ 42 := by
  norm_num

/-- Mass at most `15` in dimension `16` has a `42`-rotation zero product certificate. -/
theorem forty_two_rotations_of_mass_le_fifteen (T : Matrix (Fin 16) (Fin 16) ℕ)
    (R : Fin 16 → Matrix (Fin 16) (Fin 16) ℕ)
    (hR : ∑ i, R i = allOnes) (hT : mass T ≤ 15) :
    ∃ is : List (Fin 16), is.length = 42 ∧
      T * (is.map (fun i ↦ R i * T)).prod = 0 := by
  apply killing_rotations_product_of_power T R hR 42
  have hpow := Nat.pow_le_pow_left hT 43
  have hexact := app_a_sixteen_fifteen_exact.2
  have hcard : Fintype.card (Fin 16) = 16 := Fintype.card_fin 16
  rw [hcard]
  change mass T ^ 43 < 16 ^ 42
  exact hpow.trans_lt hexact

/-- The strict threshold `s ^ (n + 1) < h ^ n` cannot be weakened to equality, as shown by the
one-state identity family. -/
theorem equality_threshold_counterexample :
    let T : Matrix (Fin 1) (Fin 1) ℕ := 1
    let R : Fin 1 → Matrix (Fin 1) (Fin 1) ℕ := fun _ ↦ 1
    (∑ i, R i = allOnes) ∧ mass T = 1 ∧
      ∀ is : List (Fin 1), T * (is.map (fun i ↦ R i * T)).prod ≠ 0 := by
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp [Subsingleton.elim i j]
  · simp [mass_def]
  · intro is
    simp

section Padding

/-- Entrywise partial order on `ℕ`-valued matrices (not the positive-semidefinite order). -/
local instance instMatrixNatPartialOrder {m n : Type*} : PartialOrder (Matrix m n ℕ) :=
  inferInstanceAs (PartialOrder (m → n → ℕ))

/-- Matrix multiplication over `ℕ` is monotone in both factors for the entrywise order. -/
theorem matmul_mono {m n p : Type*} [Fintype n]
    {A A' : Matrix m n ℕ} {B B' : Matrix n p ℕ}
    (hA : A ≤ A') (hB : B ≤ B') : A * B ≤ A' * B' := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.sum_le_sum (fun t _ ↦ Nat.mul_le_mul (hA i t) (hB t j))

/-- Expand entrywise integer-padding inequalities through an arbitrary rotated product. -/
theorem padded_product_bound
    {q ι κ : Type*} [Fintype q] [DecidableEq q] [Fintype ι] [DecidableEq ι]
    (L : Matrix q ι ℕ) (H : Matrix ι q ℕ)
    (P : Matrix ι ι ℕ) (V A0 : Matrix q q ℕ)
    (A : κ → Matrix q q ℕ) (R : κ → Matrix ι ι ℕ)
    (h0 : A0 ≤ L * P * H) (hA : ∀ i, A i ≤ L * R i * H)
    (is : List κ) :
    A0 * V * (is.map (fun i ↦ A i * V)).prod * A0 ≤
      L * P * ((H * V * L) * (is.map (fun i ↦ R i * (H * V * L))).prod) * P * H := by
  let T := H * V * L
  have aux : ∀ is : List κ, ∀ K : Matrix q ι ℕ,
      K * H * V * (is.map (fun i ↦ A i * V)).prod * A0 ≤
        K * T * (is.map (fun i ↦ R i * T)).prod * P * H := by
    intro is
    induction is with
    | nil =>
      intro K
      have h := matmul_mono (le_refl (K * H * V)) h0
      simpa [T, Matrix.mul_assoc] using h
    | cons i is ih =>
      intro K
      have hs : K * H * V * A i ≤ (K * T * R i) * H := by
        have h := matmul_mono (le_refl (K * H * V)) (hA i)
        simpa [T, Matrix.mul_assoc] using h
      have h₁ := matmul_mono hs (le_refl V)
      have h₂ := matmul_mono h₁ (le_refl ((is.map (fun j ↦ A j * V)).prod))
      have h₃ := matmul_mono h₂ (le_refl A0)
      calc
        K * H * V * ((i :: is).map (fun j ↦ A j * V)).prod * A0
            ≤ (K * T * R i) * H * V * (is.map (fun j ↦ A j * V)).prod * A0 := by
              simpa [Matrix.mul_assoc] using h₃
        _ ≤ (K * T * R i) * T * (is.map (fun j ↦ R j * T)).prod * P * H := ih _
        _ = K * T * ((i :: is).map (fun j ↦ R j * T)).prod * P * H := by
          simp [Matrix.mul_assoc]
  have hs := matmul_mono h0 (le_refl V)
  have hs' := matmul_mono hs (le_refl ((is.map (fun i ↦ A i * V)).prod))
  have hs'' := matmul_mono hs' (le_refl A0)
  have hf := hs''.trans (aux is (L * P))
  simpa [T, Matrix.mul_assoc] using hf

/-- A zero compressed product forces the corresponding padded product over `ℕ` to vanish. -/
theorem padded_product_zero
    {q ι κ : Type*} [Fintype q] [DecidableEq q] [Fintype ι] [DecidableEq ι]
    (L : Matrix q ι ℕ) (H : Matrix ι q ℕ)
    (P : Matrix ι ι ℕ) (V A0 : Matrix q q ℕ)
    (A : κ → Matrix q q ℕ) (R : κ → Matrix ι ι ℕ)
    (h0 : A0 ≤ L * P * H) (hA : ∀ i, A i ≤ L * R i * H)
    (is : List κ)
    (hz : (H * V * L) * (is.map (fun i ↦ R i * (H * V * L))).prod = 0) :
    A0 * V * (is.map (fun i ↦ A i * V)).prod * A0 = 0 := by
  have h := padded_product_bound L H P V A0 A R h0 hA is
  rw [hz] at h
  simp only [Matrix.mul_zero, Matrix.zero_mul] at h
  ext i j
  exact Nat.eq_zero_of_le_zero (h i j)

end Padding

section LengthBound

/-- Parameterized length estimate for the padded uncompletable word in terms of `k`, cycle
length `r`, number of copies `q`, deficient-word length `ell`, and total rotation offset. -/
theorem parameterized_length_bound (k r q ell rotations : ℕ)
    (hqr : q ≤ r)
    (hell : ell ≤ 2 * k - 1) (hrot : rotations ≤ (q - 1) * (r - 1)) :
    q * ell + (q + 1) * (k - 1) + rotations ≤
      r * (2 * k - 1) + (r + 1) * (k - 1) + (r - 1) ^ 2 := by
  have h₁ := Nat.mul_le_mul hqr hell
  have h₂ := Nat.mul_le_mul_right (k - 1) (Nat.add_le_add_right hqr 1)
  have h₃ := Nat.mul_le_mul_right (r - 1) (Nat.sub_le_sub_right hqr 1)
  nlinarith

/-- Universal quadratic upper bound `4 * k ^ 2 - 3 * k` valid for all `1 ≤ r ≤ k` (and `r = 0`). -/
theorem universal_length_bound (k r : ℕ) (hk : 1 ≤ k) (hrk : r ≤ k) :
    r * (2 * k - 1) + (r + 1) * (k - 1) + (r - 1) ^ 2 ≤ 4 * k ^ 2 - 3 * k := by
  have h₁ := Nat.mul_le_mul_right (2 * k - 1) hrk
  have h₂ := Nat.mul_le_mul_right (k - 1) (Nat.add_le_add_right hrk 1)
  have h₃ := Nat.mul_self_le_mul_self (Nat.sub_le_sub_right hrk 1)
  have hp : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have ht : 2 * k - 1 + 1 = 2 * k := Nat.sub_add_cancel (by omega)
  have hh : 3 * k ≤ 4 * k ^ 2 := by nlinarith
  have hb : 4 * k ^ 2 - 3 * k + 3 * k = 4 * k ^ 2 := Nat.sub_add_cancel hh
  nlinarith

end LengthBound

end Papers.arxiv_2609_30817
