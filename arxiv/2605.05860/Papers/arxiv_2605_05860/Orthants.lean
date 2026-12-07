module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Hori and Kazuyuki Sekitani,
   "A closer target setting approach to boundary problems with the Russell graph measure",
   arXiv:2605.05860 (v1), https://arxiv.org/abs/2605.05860. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# DEA Orthants, Hadamard Scaling, and Observed Data Positivity

This module establishes the foundational vector and orthant definitions from Section 2 of Hori
and Sekitani (`arXiv:2605.05860v1`):
- orthants $\mathbb{R}^d_+$, $\mathbb{R}^d_{++}$, $\bar{\mathbb{R}}^d_+$, and convexity;
- all-ones vectors $\bm{1}_d$, componentwise (Hadamard) scaling $\bm{a} \otimes \bm{b}$,
  and positive supports $I^+(z)$;
- inner-product positivity lemmas and standing observed DMU positivity `IsObservedData`.

## Main declarations

- `Papers.«arxiv-2605.05860».nonnegOrthant`, `Papers.«arxiv-2605.05860».posOrthant`,
  `Papers.«arxiv-2605.05860».nonnegNonzero`, `Papers.«arxiv-2605.05860».onesVec`,
  `Papers.«arxiv-2605.05860».hadamard`, `Papers.«arxiv-2605.05860».posIndices`,
  `Papers.«arxiv-2605.05860».IsObservedData`.

## Source correspondence

- Section 2 (Preliminaries): $\mathbb{R}^D_+$, $\mathbb{R}^D_{++}$, $\bar{\mathbb{R}}^D_+$,
  $\bm{1}_D$, Hadamard scaling $\otimes$, and `IsObservedData`.
- Section 4 (Extended Max RGM): positive index sets $I^+(\bm{x})$ and $I^+(\bm{y})$ (`posIndices`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2605_05860

/-! ### Orthants, Hadamard scaling, and positive index sets -/

/-- The nonnegative orthant $\mathbb{R}^d_+ = \{z \in \mathbb{R}^d \mid 0 \le z\}$. -/
def nonnegOrthant (d : ℕ) : Set (Fin d → ℝ) := {z | 0 ≤ z}

/-- Definitional expansion of `nonnegOrthant`. -/
theorem nonnegOrthant_def (d : ℕ) : nonnegOrthant d = {z | 0 ≤ z} := by rfl

@[simp, grind =]
theorem mem_nonnegOrthant_iff {d : ℕ} {z : Fin d → ℝ} :
    z ∈ nonnegOrthant d ↔ ∀ i, 0 ≤ z i := Pi.le_def

/-- Zero belongs to the nonnegative orthant. -/
theorem zero_mem_nonnegOrthant (d : ℕ) : (0 : Fin d → ℝ) ∈ nonnegOrthant d := fun _ ↦ le_rfl

/-- The nonnegative orthant $\mathbb{R}^d_+$ is convex. -/
theorem convex_nonnegOrthant (d : ℕ) : Convex ℝ (nonnegOrthant d) :=
  fun _ hx _ hy _ _ ha hb _ i ↦ add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- The strictly positive orthant $\mathbb{R}^d_{++} = \{z \mid \forall i, 0 < z_i\}$. -/
def posOrthant (d : ℕ) : Set (Fin d → ℝ) := {z | ∀ i, 0 < z i}

/-- Definitional expansion of `posOrthant`. -/
theorem posOrthant_def (d : ℕ) : posOrthant d = {z | ∀ i, 0 < z i} := by rfl

@[simp, grind =]
theorem mem_posOrthant_iff {d : ℕ} {z : Fin d → ℝ} :
    z ∈ posOrthant d ↔ ∀ i, 0 < z i := by rfl

/-- Every strictly positive vector is componentwise nonnegative. -/
theorem posOrthant_subset_nonnegOrthant (d : ℕ) : posOrthant d ⊆ nonnegOrthant d :=
  fun _ hz i ↦ (hz i).le

/-- The strictly positive orthant $\mathbb{R}^d_{++}$ is convex. -/
theorem convex_posOrthant (d : ℕ) : Convex ℝ (posOrthant d) := by
  intro x hx y hy a b ha hb hab i
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab; subst hab; simpa using hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx i)) (mul_nonneg hb (hy i).le)

/-- The semipositive orthant $\bar{\mathbb{R}}^d_+ = \mathbb{R}^d_+ \setminus \{0\}$. -/
def nonnegNonzero (d : ℕ) : Set (Fin d → ℝ) := nonnegOrthant d \ {0}

/-- Definitional expansion of `nonnegNonzero`. -/
theorem nonnegNonzero_def (d : ℕ) : nonnegNonzero d = nonnegOrthant d \ {0} := by rfl

@[simp, grind =]
theorem mem_nonnegNonzero_iff {d : ℕ} {z : Fin d → ℝ} :
    z ∈ nonnegNonzero d ↔ (∀ i, 0 ≤ z i) ∧ z ≠ 0 := by simp [nonnegNonzero]

/-- Characterization of $\bar{\mathbb{R}}^d_+$ by nonnegativity and a positive coordinate. -/
theorem mem_nonnegNonzero_iff_exists_pos {d : ℕ} {z : Fin d → ℝ} :
    z ∈ nonnegNonzero d ↔ (∀ i, 0 ≤ z i) ∧ ∃ i, 0 < z i := by
  rw [mem_nonnegNonzero_iff]
  refine and_congr_right fun hz ↦ ⟨fun hne ↦ ?_, ?_⟩
  · by_contra! hall; exact hne (funext fun i ↦ le_antisymm (hall i) (hz i))
  · rintro ⟨i, hi⟩ rfl; exact lt_irrefl 0 hi

/-- Every vector in $\bar{\mathbb{R}}^d_+$ lies in $\mathbb{R}^d_+$. -/
theorem nonnegNonzero_subset_nonnegOrthant (d : ℕ) : nonnegNonzero d ⊆ nonnegOrthant d :=
  Set.sdiff_subset

/-- In positive dimension, every vector in $\mathbb{R}^d_{++}$ lies in $\bar{\mathbb{R}}^d_+$. -/
theorem posOrthant_subset_nonnegNonzero (d : ℕ) [NeZero d] : posOrthant d ⊆ nonnegNonzero d :=
  fun _ hz ↦ mem_nonnegNonzero_iff_exists_pos.mpr ⟨fun i ↦ (hz i).le, 0, hz 0⟩

/-- The semipositive orthant $\bar{\mathbb{R}}^d_+$ is convex. -/
theorem convex_nonnegNonzero (d : ℕ) : Convex ℝ (nonnegNonzero d) := by
  intro x hx y hy a b ha hb hab
  rw [mem_nonnegNonzero_iff_exists_pos] at hx hy ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab; subst hab; obtain ⟨i, hi⟩ := hy.2; exact ⟨i, by simpa using hi⟩
  · obtain ⟨i, hi⟩ := hx.2
    exact ⟨i, add_pos_of_pos_of_nonneg (mul_pos ha' hi) (mul_nonneg hb (hy.1 i))⟩

/-- The all-ones vector $\bm{1}_d \in \mathbb{R}^d$. -/
def onesVec (d : ℕ) : Fin d → ℝ := fun _ ↦ 1

/-- Definitional expansion of `onesVec`. -/
theorem onesVec_def (d : ℕ) : onesVec d = fun _ ↦ 1 := by rfl

@[simp, grind =]
theorem onesVec_apply (d : ℕ) (i : Fin d) : onesVec d i = 1 := by rfl

/-- The all-ones vector belongs to $\mathbb{R}^d_{++}$. -/
theorem onesVec_mem_posOrthant (d : ℕ) : onesVec d ∈ posOrthant d := fun _ ↦ zero_lt_one

/-- The all-ones vector belongs to $\mathbb{R}^d_+$. -/
theorem onesVec_mem_nonnegOrthant (d : ℕ) : onesVec d ∈ nonnegOrthant d := fun _ ↦ zero_le_one

/-- In positive dimension, the all-ones vector belongs to $\bar{\mathbb{R}}^d_+$. -/
theorem onesVec_mem_nonnegNonzero (d : ℕ) [NeZero d] : onesVec d ∈ nonnegNonzero d :=
  posOrthant_subset_nonnegNonzero d (onesVec_mem_posOrthant d)

@[simp, grind =]
theorem dotProduct_onesVec {d : ℕ} (z : Fin d → ℝ) : z ⬝ᵥ onesVec d = ∑ i, z i := by
  simp [dotProduct]

@[simp, grind =]
theorem onesVec_dotProduct {d : ℕ} (z : Fin d → ℝ) : onesVec d ⬝ᵥ z = ∑ i, z i := by
  simp [dotProduct]

/-- Componentwise (Hadamard) product $\bm{a} \otimes \bm{b}$ of two vectors in $\mathbb{R}^d$. -/
def hadamard {d : ℕ} (a b : Fin d → ℝ) : Fin d → ℝ := fun i ↦ a i * b i

/-- Definitional expansion of `hadamard`. -/
theorem hadamard_def {d : ℕ} (a b : Fin d → ℝ) : hadamard a b = fun i ↦ a i * b i := by rfl

@[simp, grind =]
theorem hadamard_apply {d : ℕ} (a b : Fin d → ℝ) (i : Fin d) :
    hadamard a b i = a i * b i := by rfl

@[simp, grind =]
theorem hadamard_onesVec_left {d : ℕ} (z : Fin d → ℝ) : hadamard (onesVec d) z = z := by
  ext i; simp

@[simp, grind =]
theorem hadamard_onesVec_right {d : ℕ} (z : Fin d → ℝ) : hadamard z (onesVec d) = z := by
  ext i; simp

@[simp, grind =]
theorem hadamard_zero_left {d : ℕ} (z : Fin d → ℝ) : hadamard 0 z = 0 := by ext i; simp

@[simp, grind =]
theorem hadamard_zero_right {d : ℕ} (z : Fin d → ℝ) : hadamard z 0 = 0 := by ext i; simp

/-- Hadamard multiplication is commutative. -/
theorem hadamard_comm {d : ℕ} (a b : Fin d → ℝ) : hadamard a b = hadamard b a :=
  funext fun i ↦ mul_comm (a i) (b i)

/-- Hadamard multiplication is associative. -/
theorem hadamard_assoc {d : ℕ} (a b c : Fin d → ℝ) :
    hadamard (hadamard a b) c = hadamard a (hadamard b c) :=
  funext fun i ↦ mul_assoc (a i) (b i) (c i)

/-- Hadamard multiplication distributes over addition in the left argument. -/
theorem hadamard_add_left {d : ℕ} (a₁ a₂ b : Fin d → ℝ) :
    hadamard (a₁ + a₂) b = hadamard a₁ b + hadamard a₂ b :=
  funext fun i ↦ add_mul (a₁ i) (a₂ i) (b i)

/-- Hadamard multiplication distributes over addition in the right argument. -/
theorem hadamard_add_right {d : ℕ} (a b₁ b₂ : Fin d → ℝ) :
    hadamard a (b₁ + b₂) = hadamard a b₁ + hadamard a b₂ :=
  funext fun i ↦ mul_add (a i) (b₁ i) (b₂ i)

/-- Hadamard multiplication commutes with scalar multiplication in the left argument. -/
theorem hadamard_smul_left {d : ℕ} (c : ℝ) (a b : Fin d → ℝ) :
    hadamard (c • a) b = c • hadamard a b :=
  funext fun i ↦ mul_assoc c (a i) (b i)

/-- Hadamard multiplication preserves the nonnegative orthant. -/
theorem hadamard_mem_nonnegOrthant {d : ℕ} {a b : Fin d → ℝ}
    (ha : a ∈ nonnegOrthant d) (hb : b ∈ nonnegOrthant d) :
    hadamard a b ∈ nonnegOrthant d := fun i ↦ mul_nonneg (ha i) (hb i)

/-- Hadamard multiplication preserves the strictly positive orthant. -/
theorem hadamard_mem_posOrthant {d : ℕ} {a b : Fin d → ℝ}
    (ha : a ∈ posOrthant d) (hb : b ∈ posOrthant d) :
    hadamard a b ∈ posOrthant d := fun i ↦ mul_pos (ha i) (hb i)

/-- Scaling $\bar{\mathbb{R}}^d_+$ by $\mathbb{R}^d_{++}$ stays in $\bar{\mathbb{R}}^d_+$. -/
theorem hadamard_mem_nonnegNonzero_of_posOrthant_left {d : ℕ} {a b : Fin d → ℝ}
    (ha : a ∈ posOrthant d) (hb : b ∈ nonnegNonzero d) : hadamard a b ∈ nonnegNonzero d := by
  obtain ⟨hb0, i, hbi⟩ := mem_nonnegNonzero_iff_exists_pos.mp hb
  exact mem_nonnegNonzero_iff_exists_pos.mpr ⟨fun j ↦ mul_nonneg (ha j).le (hb0 j),
    i, mul_pos (ha i) hbi⟩

/-- The finite set $I^+(z) = \{i \mid 0 < z_i\}$ of strictly positive coordinates of $z$. -/
noncomputable def posIndices {d : ℕ} (z : Fin d → ℝ) : Finset (Fin d) :=
  Finset.univ.filter fun i ↦ 0 < z i

/-- Definitional expansion of `posIndices`. -/
theorem posIndices_def {d : ℕ} (z : Fin d → ℝ) :
    posIndices z = Finset.univ.filter fun i ↦ 0 < z i := by rfl

@[simp, grind =]
theorem mem_posIndices_iff {d : ℕ} {z : Fin d → ℝ} {i : Fin d} :
    i ∈ posIndices z ↔ 0 < z i := by simp [posIndices]

/-- For $z \in \mathbb{R}^d_+$, an index lies outside $I^+(z)$ if and only if $z_i = 0$. -/
theorem notMem_posIndices_iff_eq_zero {d : ℕ} {z : Fin d → ℝ} (hz : z ∈ nonnegOrthant d)
    {i : Fin d} : i ∉ posIndices z ↔ z i = 0 := by
  rw [mem_posIndices_iff, not_lt]
  exact ⟨fun h ↦ le_antisymm h (hz i), fun h ↦ h.le⟩

/-- For $z \in \mathbb{R}^d_+$, $I^+(z)$ is nonempty if and only if $z \in \bar{\mathbb{R}}^d_+$. -/
theorem posIndices_nonempty_iff_mem_nonnegNonzero {d : ℕ} {z : Fin d → ℝ}
    (hz : z ∈ nonnegOrthant d) :
    (posIndices z).Nonempty ↔ z ∈ nonnegNonzero d := by
  rw [Finset.Nonempty, mem_nonnegNonzero_iff_exists_pos]
  simp [mem_nonnegOrthant_iff.mp hz]

/-- $I^+(z) = \mathrm{univ}$ if and only if $z \in \mathbb{R}^d_{++}$. -/
theorem posIndices_eq_univ_iff_mem_posOrthant {d : ℕ} {z : Fin d → ℝ} :
    posIndices z = Finset.univ ↔ z ∈ posOrthant d := by simp [Finset.ext_iff]

@[simp]
theorem posIndices_zero (d : ℕ) : posIndices (0 : Fin d → ℝ) = ∅ := by ext i; simp

@[simp]
theorem posIndices_onesVec (d : ℕ) : posIndices (onesVec d) = Finset.univ := by ext i; simp

/-- The dot product of two nonnegative vectors is nonnegative. -/
theorem dotProduct_nonneg_of_mem_nonnegOrthant {d : ℕ} {u v : Fin d → ℝ}
    (hu : u ∈ nonnegOrthant d) (hv : v ∈ nonnegOrthant d) : 0 ≤ u ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu i) (hv i)

/-- The dot product of a strictly positive vector and a semipositive vector is positive. -/
theorem dotProduct_pos_of_mem_posOrthant_mem_nonnegNonzero {d : ℕ} {u v : Fin d → ℝ}
    (hu : u ∈ posOrthant d) (hv : v ∈ nonnegNonzero d) : 0 < u ⬝ᵥ v := by
  obtain ⟨hv0, i, hvi⟩ := mem_nonnegNonzero_iff_exists_pos.mp hv
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hu j).le (hv0 j))
    ⟨i, Finset.mem_univ i, mul_pos (hu i) hvi⟩

/-- The dot product of a semipositive vector and a strictly positive vector is positive. -/
theorem dotProduct_pos_of_mem_nonnegNonzero_mem_posOrthant {d : ℕ} {u v : Fin d → ℝ}
    (hu : u ∈ nonnegNonzero d) (hv : v ∈ posOrthant d) : 0 < u ⬝ᵥ v := by
  rw [dotProduct_comm]
  exact dotProduct_pos_of_mem_posOrthant_mem_nonnegNonzero hv hu

/-- Every vector in $\bar{\mathbb{R}}^d_+$ has strictly positive coordinate sum. -/
theorem dotProduct_onesVec_pos_of_mem_nonnegNonzero {d : ℕ} {z : Fin d → ℝ}
    (hz : z ∈ nonnegNonzero d) : 0 < z ⬝ᵥ onesVec d :=
  dotProduct_pos_of_mem_nonnegNonzero_mem_posOrthant hz (onesVec_mem_posOrthant d)

/-- Standing DEA data condition $(x_j, y_j) \in \bar{\mathbb{R}}^m_+ \times \bar{\mathbb{R}}^s_+$
for all observed DMUs $j$. -/
def IsObservedData {n m s : ℕ} (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ) : Prop :=
  ∀ j, X j ∈ nonnegNonzero m ∧ Y j ∈ nonnegNonzero s

/-- Definitional expansion of `IsObservedData`. -/
theorem isObservedData_def {n m s : ℕ} (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ) :
    IsObservedData X Y = ∀ j, X j ∈ nonnegNonzero m ∧ Y j ∈ nonnegNonzero s := by rfl

@[simp, grind =]
theorem isObservedData_iff {n m s : ℕ} {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ} :
    IsObservedData X Y ↔ ∀ j, X j ∈ nonnegNonzero m ∧ Y j ∈ nonnegNonzero s := by rfl

/-- Each observed input vector under `IsObservedData` belongs to $\bar{\mathbb{R}}^m_+$. -/
theorem IsObservedData.input_mem_nonnegNonzero {n m s : ℕ} {X : Fin n → Fin m → ℝ}
    {Y : Fin n → Fin s → ℝ} (hXY : IsObservedData X Y) (j : Fin n) :
    X j ∈ nonnegNonzero m := (hXY j).1

/-- Each observed output vector under `IsObservedData` belongs to $\bar{\mathbb{R}}^s_+$. -/
theorem IsObservedData.output_mem_nonnegNonzero {n m s : ℕ} {X : Fin n → Fin m → ℝ}
    {Y : Fin n → Fin s → ℝ} (hXY : IsObservedData X Y) (j : Fin n) :
    Y j ∈ nonnegNonzero s := (hXY j).2

end Papers.arxiv_2605_05860
