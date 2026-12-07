module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Eisenbrand, Samuel Fiorini, Lars
   Rohwedder, and Jiaye Wei, "Polyhedral extended formulations that approximate the Gomory
   closure for packing problems", arXiv:2607.09222 (v1), https://arxiv.org/abs/2607.09222.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.ChvatalRank
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

/-!
# Packing and Covering Polyhedra, Binary Points, and Simplex Distributions

Foundational definitions and structural lemmas for normalized packing and covering polyhedra,
binary vectors in `[0, 1]^n`, column lower bounds forced by unit-cube containment, unit-vector
membership, zero-fixing of variables with coefficients exceeding `1`, and probability simplex
distributions in finite-dimensional coordinate spaces `n → ℝ`:

- **Packing and covering polyhedra**:
  `packingPolyhedron`, `packingPolytope`, and `coveringPolyhedron`, together with convexity,
  closedness, and compactness when contained in `[0, 1]^n`.
- **Binary points and integer hulls on `[0, 1]^n`**:
  `binaryPoints`, `binaryPoints_eq_Icc_zero_one_inter_intPoints`, `finite_binaryPoints`,
  `inter_intPoints_eq_inter_binaryPoints_of_subset_Icc`, and
  `integerHull_eq_convexHull_inter_binaryPoints_of_subset_Icc`.
- **Unit-cube containment and unit-entry reductions**:
  `exists_row_half_lt_of_packingPolytope_subset_Icc`,
  `nonempty_row_of_packingPolytope_subset_Icc`,
  `exists_row_one_le_of_packingPolytope_subset_Icc`,
  `single_mem_packingPolytope_of_le_one`,
  `single_mem_integerHull_packingPolytope_of_le_one`, and
  `apply_eq_zero_of_mem_integerHull_packingPolytope_of_one_lt`.
- **Simplex probability distribution helpers (`Convexity.StdSimplex`)**:
  `stdSimplexMk` and `prodTupleStdSimplex`.

## Main declarations

- `Papers.«arxiv-2607.09222».packingPolyhedron`, `Papers.«arxiv-2607.09222».packingPolytope`,
  `Papers.«arxiv-2607.09222».coveringPolyhedron`, `Papers.«arxiv-2607.09222».binaryPoints`,
  `Papers.«arxiv-2607.09222».isCompact_of_subset_Icc_zero_one`,
  `Papers.«arxiv-2607.09222».finite_binaryPoints`,
  `Papers.«arxiv-2607.09222».inter_intPoints_eq_inter_binaryPoints_of_subset_Icc`,
  `Papers.«arxiv-2607.09222».integerHull_eq_convexHull_inter_binaryPoints_of_subset_Icc`
- `Papers.«arxiv-2607.09222».exists_row_half_lt_of_packingPolytope_subset_Icc`,
  `Papers.«arxiv-2607.09222».nonempty_row_of_packingPolytope_subset_Icc`,
  `Papers.«arxiv-2607.09222».exists_row_one_le_of_packingPolytope_subset_Icc`,
  `Papers.«arxiv-2607.09222».single_mem_packingPolytope_of_le_one`,
  `Papers.«arxiv-2607.09222».apply_eq_zero_of_mem_integerHull_packingPolytope_of_one_lt`,
  `Papers.«arxiv-2607.09222».stdSimplexMk`,
  `Papers.«arxiv-2607.09222».prodTupleStdSimplex`

## Source correspondence

Formalizes foundational definitions and structural reductions from
`main/` (`arXiv:2607.09222v1`):

- Packing and covering polyhedra, `[0, 1]^n` containment, binary integer points, and unit-entry
  reductions (`main/introduction.tex`, lines 38–72, Theorem 1 and Theorem 3;
  `main/extended_formulations_small_rhs.tex`, lines 12–15, Lemma 11;
  `main/proof_main_theorem_1.tex`, lines 26–28): `packingPolyhedron`, `packingPolytope`,
  `coveringPolyhedron`, `binaryPoints`, `inter_intPoints_eq_inter_binaryPoints_of_subset_Icc`,
  `nonempty_row_of_packingPolytope_subset_Icc`, `exists_row_one_le_of_packingPolytope_subset_Icc`,
  `single_mem_packingPolytope_of_le_one`,
  `apply_eq_zero_of_mem_integerHull_packingPolytope_of_one_lt`.
- Probability simplex distributions over row indices (`main/overview.tex`, lines 111–118;
  `main/averaging_lemma.tex`, lines 32–41, Lemma 7):
  `Convexity.StdSimplex`, `stdSimplexMk`, `prodTupleStdSimplex`.
-/

public section

namespace Papers.arxiv_2607_09222

open scoped Matrix Pointwise

/-! ### Packing and covering polyhedra, binary points, and simplex distributions -/

section PolyhedraAndBinary

/-- The packing polyhedron $\{x \in \mathbb{R}_{\ge 0}^n \mid A x \le b\}$ associated with a
constraint matrix `A : Matrix m n ℝ` and right-hand side `b : m → ℝ`. -/
@[expose]
def packingPolyhedron {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) : Set (n → ℝ) :=
  {x | 0 ≤ x ∧ A *ᵥ x ≤ b}

/-- Definitional equality for `packingPolyhedron`. -/
lemma packingPolyhedron_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    packingPolyhedron A b = {x | 0 ≤ x ∧ A *ᵥ x ≤ b} := rfl

/-- Membership in `packingPolyhedron A b` holds if and only if `0 ≤ x` and `A *ᵥ x ≤ b`. -/
@[simp, grind =]
lemma mem_packingPolyhedron_iff {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {x : n → ℝ} :
    x ∈ packingPolyhedron A b ↔ 0 ≤ x ∧ A *ᵥ x ≤ b := Iff.rfl

/-- `packingPolyhedron A b` is the intersection of `{x | 0 ≤ x}` with `A.halfspacePolyhedron b`. -/
lemma packingPolyhedron_eq_nonneg_inter_halfspacePolyhedron {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) :
    packingPolyhedron A b = {x : n → ℝ | 0 ≤ x} ∩ A.halfspacePolyhedron b := rfl

/-- For a nonnegative right-hand side `0 ≤ b`, the origin belongs to `packingPolyhedron A b`. -/
lemma zero_mem_packingPolyhedron {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    (hb : 0 ≤ b) : (0 : n → ℝ) ∈ packingPolyhedron A b := by
  refine ⟨le_rfl, ?_⟩
  rw [Matrix.mulVec_zero]
  exact hb

/-- Every packing polyhedron `packingPolyhedron A b` is convex. -/
theorem convex_packingPolyhedron {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    Convex ℝ (packingPolyhedron A b) :=
  (convex_Ici (0 : n → ℝ)).inter (A.convex_halfspacePolyhedron b)

/-- Every packing polyhedron `packingPolyhedron A b` is closed in `n → ℝ`. -/
theorem isClosed_packingPolyhedron {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    IsClosed (packingPolyhedron A b) :=
  isClosed_Ici.inter (A.isClosed_halfspacePolyhedron b)

/-- The normalized packing polyhedron $\{x \in \mathbb{R}_{\ge 0}^n \mid A x \le \mathbf{1}\}$
with unit right-hand side. -/
@[expose]
def packingPolytope {m n : Type*} [Fintype n] (A : Matrix m n ℝ) : Set (n → ℝ) :=
  packingPolyhedron A 1

/-- Definitional equality for `packingPolytope`. -/
lemma packingPolytope_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) :
    packingPolytope A = packingPolyhedron A 1 := rfl

/-- Membership in `packingPolytope A` holds if and only if `0 ≤ x` and `A *ᵥ x ≤ 1`. -/
@[simp, grind =]
lemma mem_packingPolytope_iff {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {x : n → ℝ} :
    x ∈ packingPolytope A ↔ 0 ≤ x ∧ A *ᵥ x ≤ 1 := Iff.rfl

/-- The origin belongs to `packingPolytope A` for every matrix `A`. -/
lemma zero_mem_packingPolytope {m n : Type*} [Fintype n] (A : Matrix m n ℝ) :
    (0 : n → ℝ) ∈ packingPolytope A := zero_mem_packingPolyhedron fun _ ↦ zero_le_one

/-- `packingPolytope A` is convex for every matrix `A`. -/
theorem convex_packingPolytope {m n : Type*} [Fintype n] (A : Matrix m n ℝ) :
    Convex ℝ (packingPolytope A) := convex_packingPolyhedron A 1

/-- `packingPolytope A` is closed in `n → ℝ` for every matrix `A`. -/
theorem isClosed_packingPolytope {m n : Type*} [Fintype n] (A : Matrix m n ℝ) :
    IsClosed (packingPolytope A) := isClosed_packingPolyhedron A 1

/-- Any closed subset of the unit cube `Set.Icc (0 : n → ℝ) 1` is compact in `n → ℝ`. -/
theorem isCompact_of_subset_Icc_zero_one {n : Type*} {S : Set (n → ℝ)}
    (hclosed : IsClosed S) (hsub : S ⊆ Set.Icc 0 1) : IsCompact S := by
  have hpi : Set.Icc (0 : n → ℝ) 1 = Set.pi Set.univ fun _ : n ↦ Set.Icc (0 : ℝ) 1 := by
    ext x; simp [Set.mem_Icc, Pi.le_def]
  exact (hpi ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

/-- If `packingPolytope A` is contained in `[0, 1]^n`, then `packingPolytope A` is compact. -/
theorem isCompact_packingPolytope_of_subset_Icc_zero_one {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} (hP : packingPolytope A ⊆ Set.Icc 0 1) : IsCompact (packingPolytope A) :=
  isCompact_of_subset_Icc_zero_one (isClosed_packingPolytope A) hP

/-- The covering polyhedron $\{x \in \mathbb{R}_{\ge 0}^n \mid A x \ge b\}$ associated with a
constraint matrix `A : Matrix m n ℝ` and demand vector `b : m → ℝ`. -/
@[expose]
def coveringPolyhedron {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) : Set (n → ℝ) :=
  {x | 0 ≤ x ∧ b ≤ A *ᵥ x}

/-- Definitional equality for `coveringPolyhedron`. -/
lemma coveringPolyhedron_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    coveringPolyhedron A b = {x | 0 ≤ x ∧ b ≤ A *ᵥ x} := rfl

/-- Membership in `coveringPolyhedron A b` holds if and only if `0 ≤ x` and `b ≤ A *ᵥ x`. -/
@[simp, grind =]
lemma mem_coveringPolyhedron_iff {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {x : n → ℝ} : x ∈ coveringPolyhedron A b ↔ 0 ≤ x ∧ b ≤ A *ᵥ x := Iff.rfl

/-- `coveringPolyhedron A b` coincides with `packingPolyhedron (-A) (-b)`. -/
lemma coveringPolyhedron_eq_packingPolyhedron_neg {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) : coveringPolyhedron A b = packingPolyhedron (-A) (-b) := by
  ext x; simp [Matrix.neg_mulVec, neg_le_neg_iff]

/-- Every covering polyhedron `coveringPolyhedron A b` is convex. -/
theorem convex_coveringPolyhedron {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    Convex ℝ (coveringPolyhedron A b) :=
  coveringPolyhedron_eq_packingPolyhedron_neg A b ▸ convex_packingPolyhedron (-A) (-b)

/-- Every covering polyhedron `coveringPolyhedron A b` is closed in `n → ℝ`. -/
theorem isClosed_coveringPolyhedron {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    IsClosed (coveringPolyhedron A b) :=
  coveringPolyhedron_eq_packingPolyhedron_neg A b ▸ isClosed_packingPolyhedron (-A) (-b)

/-- The set $\{0, 1\}^n \subseteq \mathbb{R}^n$ of binary (`0/1`-valued) vectors in `n → ℝ`. -/
@[expose]
def binaryPoints (n : Type*) : Set (n → ℝ) := {x | ∀ j, x j = 0 ∨ x j = 1}

/-- Definitional equality for `binaryPoints`. -/
lemma binaryPoints_def (n : Type*) : binaryPoints n = {x | ∀ j, x j = 0 ∨ x j = 1} := rfl

/-- Membership in `binaryPoints n` means every coordinate is `0` or `1`. -/
@[simp, grind =]
lemma mem_binaryPoints_iff {n : Type*} {x : n → ℝ} :
    x ∈ binaryPoints n ↔ ∀ j, x j = 0 ∨ x j = 1 := Iff.rfl

/-- The origin belongs to `binaryPoints n`. -/
lemma zero_mem_binaryPoints {n : Type*} : (0 : n → ℝ) ∈ binaryPoints n := fun _ ↦ Or.inl rfl

/-- Every binary vector in `n → ℝ` is an integer lattice point in `intPoints n`. -/
lemma binaryPoints_subset_intPoints {n : Type*} : binaryPoints n ⊆ intPoints n := by
  intro x hx
  refine mem_intPoints_iff.mpr fun j ↦ ?_
  rcases hx j with hj0 | hj1
  · exact ⟨0, by simp [hj0]⟩
  · exact ⟨1, by simp [hj1]⟩

/-- Every binary vector in `n → ℝ` lies in the unit cube `Set.Icc 0 1`. -/
lemma binaryPoints_subset_Icc_zero_one {n : Type*} : binaryPoints n ⊆ Set.Icc 0 1 := by
  intro x hx
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · rcases hx j with hj | hj <;> simp [hj]
  · rcases hx j with hj | hj <;> simp [hj]

/-- `binaryPoints n` is the exact intersection of the unit cube `[0, 1]^n` with `intPoints n`. -/
theorem binaryPoints_eq_Icc_zero_one_inter_intPoints (n : Type*) :
    binaryPoints n = Set.Icc 0 1 ∩ intPoints n := by
  refine Set.Subset.antisymm
    (Set.subset_inter binaryPoints_subset_Icc_zero_one binaryPoints_subset_intPoints) ?_
  rintro x ⟨⟨hx0, hx1⟩, hxZ⟩ j
  obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hxZ j
  have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast (hz ▸ hx0 j : (0 : ℝ) ≤ (z : ℝ))
  have hz1 : z ≤ 1 := by exact_mod_cast (hz ▸ hx1 j : (z : ℝ) ≤ (1 : ℝ))
  have hcases : z = 0 ∨ z = 1 := by omega
  rcases hcases with rfl | rfl
  · exact Or.inl (by simpa using hz.symm)
  · exact Or.inr (by simpa using hz.symm)

/-- For any finite index type `n`, `binaryPoints n` is a finite set. -/
theorem finite_binaryPoints {n : Type*} [Finite n] : (binaryPoints n).Finite := by
  refine (Set.Finite.pi' fun _ : n ↦ (Set.finite_singleton (1 : ℝ)).insert 0).subset fun x hx j ↦ ?_
  simpa using hx j

/-- For any subset `S ⊆ [0, 1]^n`, its integer points coincide with its binary points. -/
theorem inter_intPoints_eq_inter_binaryPoints_of_subset_Icc {n : Type*} {S : Set (n → ℝ)}
    (hS : S ⊆ Set.Icc 0 1) : S ∩ intPoints n = S ∩ binaryPoints n := by
  rw [binaryPoints_eq_Icc_zero_one_inter_intPoints, ← Set.inter_assoc,
    Set.inter_eq_self_of_subset_left hS]

/-- For any subset `S ⊆ [0, 1]^n`, `integerHull S` is the convex hull of `S ∩ binaryPoints n`. -/
theorem integerHull_eq_convexHull_inter_binaryPoints_of_subset_Icc {n : Type*} {S : Set (n → ℝ)}
    (hS : S ⊆ Set.Icc 0 1) : integerHull S = convexHull ℝ (S ∩ binaryPoints n) := by
  rw [integerHull_def, inter_intPoints_eq_inter_binaryPoints_of_subset_Icc hS]

/-- For any finite index type `n` and any set `S : Set (n → ℝ)`, `S ∩ binaryPoints n` is finite. -/
lemma finite_inter_binaryPoints {n : Type*} [Finite n] (S : Set (n → ℝ)) :
    (S ∩ binaryPoints n).Finite :=
  finite_binaryPoints.subset Set.inter_subset_right

/-- For any finite index type `n` and any subset `S ⊆ [0, 1]^n`, `S ∩ intPoints n` is finite. -/
lemma finite_inter_intPoints_of_subset_Icc {n : Type*} [Finite n] {S : Set (n → ℝ)}
    (hS : S ⊆ Set.Icc 0 1) : (S ∩ intPoints n).Finite := by
  rw [inter_intPoints_eq_inter_binaryPoints_of_subset_Icc hS]
  exact finite_inter_binaryPoints S

/-- If `packingPolytope A ⊆ [0, 1]^n`, then every column `j : n` has some row `i : m` with
`1 / 2 < A i j` (otherwise `2 e_j` would belong to `packingPolytope A \ [0, 1]^n`). -/
theorem exists_row_half_lt_of_packingPolytope_subset_Icc {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} (hP : packingPolytope A ⊆ Set.Icc 0 1) (j : n) :
    ∃ i : m, 1 / 2 < A i j := by
  classical
  by_contra hall
  push Not at hall
  let v : n → ℝ := fun k ↦ if k = j then 2 else 0
  have hv_mem : v ∈ packingPolytope A := by
    refine ⟨fun k ↦ by dsimp [v]; split_ifs <;> norm_num, fun i ↦ ?_⟩
    have hmul : (A *ᵥ v) i = A i j * 2 := by simp [v, Matrix.mulVec, dotProduct]
    change (A *ᵥ v) i ≤ 1
    rw [hmul]
    linarith [hall i]
  have hvj_le : v j ≤ 1 := (hP hv_mem).2 j
  have hvj_eq : v j = 2 := by simp [v]
  linarith

/-- If `n` is nonempty and `packingPolytope A ⊆ [0, 1]^n`, then the row index type `m` is
nonempty. -/
theorem nonempty_row_of_packingPolytope_subset_Icc {m n : Type*} [Fintype n] [Nonempty n]
    {A : Matrix m n ℝ} (hP : packingPolytope A ⊆ Set.Icc 0 1) : Nonempty m := by
  obtain ⟨j⟩ := ‹Nonempty n›
  obtain ⟨i, _⟩ := exists_row_half_lt_of_packingPolytope_subset_Icc hP j
  exact ⟨i⟩

/-- If `m` is finite and `packingPolytope A ⊆ [0, 1]^n`, then every column `j : n` has at least one
row `i : m` with `1 ≤ A i j`. -/
theorem exists_row_one_le_of_packingPolytope_subset_Icc {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} (hP : packingPolytope A ⊆ Set.Icc 0 1) (j : n) :
    ∃ i : m, 1 ≤ A i j := by
  classical
  let _ := Fintype.ofFinite m
  obtain ⟨i₀, hi₀⟩ := exists_row_half_lt_of_packingPolytope_subset_Icc hP j
  obtain ⟨i_max, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i : m ↦ A i j)
    ⟨i₀, Finset.mem_univ i₀⟩
  refine ⟨i_max, ?_⟩
  by_contra hlt
  push Not at hlt
  have hpos : 0 < A i_max j := by linarith [hmax i₀ (Finset.mem_univ i₀)]
  let t : ℝ := (A i_max j)⁻¹
  have ht_nonneg : 0 ≤ t := inv_nonneg.mpr hpos.le
  let v : n → ℝ := fun k ↦ if k = j then t else 0
  have hv_mem : v ∈ packingPolytope A := by
    refine ⟨fun k ↦ by dsimp [v]; split_ifs; exacts [ht_nonneg, le_rfl], fun i ↦ ?_⟩
    have hmul : (A *ᵥ v) i = A i j * t := by simp [v, Matrix.mulVec, dotProduct]
    change (A *ᵥ v) i ≤ 1
    rw [hmul]
    calc
      A i j * t ≤ A i_max j * t := mul_le_mul_of_nonneg_right (hmax i (Finset.mem_univ i)) ht_nonneg
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  have ht_le_one : t ≤ 1 := by simpa [v] using (hP hv_mem).2 j
  have hone_le : 1 ≤ A i_max j := by
    calc
      (1 : ℝ) = A i_max j * t := (mul_inv_cancel₀ hpos.ne').symm
      _ ≤ A i_max j * 1 := mul_le_mul_of_nonneg_left ht_le_one hpos.le
      _ = A i_max j := mul_one _
  linarith

/-- Any coordinate vector `v : n → ℝ` taking value `1` at `j` and `0` elsewhere belongs to
`packingPolytope A ∩ binaryPoints n` whenever column `j` of `A` is bounded above by `1`. -/
theorem single_mem_packingPolytope_of_le_one {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {j : n}
    (hA : ∀ i, A i j ≤ 1) {v : n → ℝ} (hv_j : v j = 1) (hv_ne : ∀ k, k ≠ j → v k = 0) :
    v ∈ packingPolytope A ∩ binaryPoints n := by
  have hv_bin : v ∈ binaryPoints n := fun k ↦ by
    by_cases hkj : k = j
    · exact Or.inr (hkj ▸ hv_j)
    · exact Or.inl (hv_ne k hkj)
  refine ⟨⟨(binaryPoints_subset_Icc_zero_one hv_bin).1, fun i ↦ ?_⟩, hv_bin⟩
  have hmul : (A *ᵥ v) i = A i j := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j]
    · rw [hv_j, mul_one]
    · intro k _ hkj; rw [hv_ne k hkj, mul_zero]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  exact hmul ▸ hA i

/-- Any coordinate vector `v : n → ℝ` taking value `1` at `j` and `0` elsewhere belongs to
`integerHull (packingPolytope A)` whenever column `j` of `A` is bounded above by `1`. -/
theorem single_mem_integerHull_packingPolytope_of_le_one {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {j : n} (hA : ∀ i, A i j ≤ 1) {v : n → ℝ}
    (hv_j : v j = 1) (hv_ne : ∀ k, k ≠ j → v k = 0) :
    v ∈ integerHull (packingPolytope A) := by
  obtain ⟨hvP, hvB⟩ := single_mem_packingPolytope_of_le_one hA hv_j hv_ne
  exact inter_intPoints_subset_integerHull _ ⟨hvP, binaryPoints_subset_intPoints hvB⟩

/-- The indicator `Set.indicator {j} 1` belongs to `packingPolytope A ∩ binaryPoints n` whenever
column `j` of `A` is bounded above by `1`. -/
lemma indicator_singleton_mem_packingPolytope_of_le_one {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {j : n} (hA : ∀ i, A i j ≤ 1) :
    Set.indicator ({j} : Set n) (1 : n → ℝ) ∈ packingPolytope A ∩ binaryPoints n :=
  single_mem_packingPolytope_of_le_one hA (by simp) (fun k hkj ↦ by simp [hkj])

/-- If row `i` of `A` is nonnegative and `1 < A i j`, then every integer point `x` of
`packingPolytope A` satisfies `x j = 0`. -/
theorem apply_eq_zero_of_mem_packingPolytope_inter_intPoints_of_one_lt {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {i : m} {j : n} (hAi : ∀ k, 0 ≤ A i k) (hij : 1 < A i j)
    {x : n → ℝ} (hx : x ∈ packingPolytope A ∩ intPoints n) : x j = 0 := by
  rcases hx with ⟨⟨hx0, hAx⟩, hxZ⟩
  obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hxZ j
  have hz_nonneg : (0 : ℤ) ≤ z := by exact_mod_cast (hz ▸ hx0 j : (0 : ℝ) ≤ (z : ℝ))
  have hle_one : A i j * x j ≤ 1 :=
    (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hAi k) (hx0 k)) (Finset.mem_univ j)).trans (hAx i)
  have hz_lt_one : z < 1 := by
    by_contra hge; push Not at hge
    have h1x : (1 : ℝ) ≤ x j := hz ▸ by exact_mod_cast hge
    nlinarith
  have hz0 : z = 0 := by omega
  simpa [hz0] using hz.symm

/-- If row `i` of `A` is nonnegative and `1 < A i j`, then every point `y` of
`integerHull (packingPolytope A)` satisfies `y j = 0`. -/
theorem apply_eq_zero_of_mem_integerHull_packingPolytope_of_one_lt {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {i : m} {j : n} (hAi : ∀ k, 0 ≤ A i k) (hij : 1 < A i j)
    {y : n → ℝ} (hy : y ∈ integerHull (packingPolytope A)) : y j = 0 := by
  have hconv : Convex ℝ {w : n → ℝ | w j = 0} := fun u hu v hv a b _ _ _ ↦ by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
    rw [hu, hv]; ring
  rw [integerHull_def] at hy
  exact convexHull_min
    (fun x hx ↦ apply_eq_zero_of_mem_packingPolytope_inter_intPoints_of_one_lt hAi hij hx)
    hconv hy

/-- Construct a `Convexity.StdSimplex ℝ m` element from a nonnegative weight function `p : m → ℝ`
whose coordinates sum to `1`. -/
noncomputable def stdSimplexMk {m : Type*} [Fintype m] (p : m → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hpsum : ∑ i : m, p i = 1) : Convexity.StdSimplex ℝ m where
  weights := Finsupp.equivFunOnFinite.symm p
  nonneg i := by simpa using hp0 i
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simpa using hpsum

@[simp]
lemma stdSimplexMk_weights {m : Type*} [Fintype m] (p : m → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hpsum : ∑ i : m, p i = 1) (i : m) :
    (stdSimplexMk p hp0 hpsum).weights i = p i := by
  simp [stdSimplexMk]

/-- Independent `r`-fold product sampling from a simplex probability distribution
`p : Convexity.StdSimplex ℝ m` defines a simplex probability distribution on `Fin r → m`. -/
noncomputable def prodTupleStdSimplex {m : Type*} [Fintype m] (p : Convexity.StdSimplex ℝ m)
    (r : ℕ) : Convexity.StdSimplex ℝ (Fin r → m) :=
  stdSimplexMk (fun T : Fin r → m ↦ ∏ k : Fin r, p.weights (T k))
    (fun T ↦ Finset.prod_nonneg fun k _ ↦ p.weights_nonneg (T k))
    (by
      rw [← Fintype.prod_sum (fun (_ : Fin r) (i : m) ↦ p.weights i)]
      simp [p.total_of_fintype])

@[simp]
lemma prodTupleStdSimplex_weights {m : Type*} [Fintype m] (p : Convexity.StdSimplex ℝ m)
    (r : ℕ) (T : Fin r → m) :
    (prodTupleStdSimplex p r).weights T = ∏ k : Fin r, p.weights (T k) :=
  stdSimplexMk_weights _ _ _ T

end PolyhedraAndBinary

end Papers.arxiv_2607_09222
