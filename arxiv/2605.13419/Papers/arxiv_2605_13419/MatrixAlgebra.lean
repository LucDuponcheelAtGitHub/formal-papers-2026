module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Djordjević, "Solving the Sylvester
   equation in Banach modules", arXiv:2605.13419, https://arxiv.org/abs/2605.13419v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13419.RegularSylvester

/-!
# Bimodule $2 \times 2$ Matrix Algebra and Homogeneous Sylvester Equations

This module formalizes Section 3, Section 3.1, Section 3.2, and Section 3.3 of
Bogdan D. Djordjević, *Solving the Sylvester equation in Banach modules* (`arXiv:2605.13419`),
constructing the associative $2 \times 2$ bimodule matrix algebra
$$\mathcal{M} = \begin{bmatrix} A_1 & M \\ K & A_2 \end{bmatrix}$$
with vanishing off-diagonal products $M \times K \to 0$ and $K \times M \to 0$, characterizing
primary and nonprimary square roots of $N_0^2 = \mathrm{diag}(a^2, b^2)$ similar to
$N_0^- = \mathrm{diag}(a, -b)$ (`Lemma 3.1` and `Theorem 3.1`),
and specializing to the upper-triangular commutant subalgebra $\mathcal{M}_0$ to obtain
`Lemma 3.2` and `Theorem 3.2`.

## Main declarations

- `Papers.arxiv_2605_13419.BimoduleMatrix`: the $2 \times 2$ bimodule matrix algebra
  $\mathcal{M}$ over $(A_1, A_2, M, K)$ with its `Ring` and `Algebra ℂ` structures.
- `Papers.arxiv_2605_13419.posDiagMatrix`, `Papers.arxiv_2605_13419.negDiagMatrix`,
  `Papers.arxiv_2605_13419.sqDiagMatrix`: the block-diagonal matrices $N_0^+$, $N_0^-$, $N_0^2$.
- `Papers.arxiv_2605_13419.matrixSquareRoots`, `Papers.arxiv_2605_13419.IsPrimarySquareRoot`,
  and `Papers.arxiv_2605_13419.similarSquareRoots`: $\sqrt{N_0^2}$, primary square roots,
  and the similarity orbit $(\sqrt{N_0^2})^\sim_-$.
- `Papers.arxiv_2605_13419.hom_sylvester_defines_similarity`,
  `Papers.arxiv_2605_13419.adjoint_hom_sylvester_defines_similarity`, and
  `Papers.arxiv_2605_13419.similarity_gives_hom_sylvester`: `Lemma 3.1`.
- `Papers.arxiv_2605_13419.exists_nontrivial_coupled_hom_iff_exists_nonprimary_sqrt`:
  `Theorem 3.1`.
- `Papers.arxiv_2605_13419.commutantUpperSubalgebra`,
  `Papers.arxiv_2605_13419.commute_posDiagMatrix_iff_hom_sylvester`, and
  `Papers.arxiv_2605_13419.exists_nontrivial_hom_sylvester_tfae`: $\mathcal{M}_0$,
  `Lemma 3.2`, and `Theorem 3.2`.

## Source correspondence

- `Sylvester_equation_in_Banach_bimodules.tex:232-237`: `BimoduleMatrix`.
- `Sylvester_equation_in_Banach_bimodules.tex:241-260`:
  `posDiagMatrix`, `negDiagMatrix`, `sqDiagMatrix`, `matrixSquareRoots`, `IsPrimarySquareRoot`,
  `similarSquareRoots`.
- `Sylvester_equation_in_Banach_bimodules.tex:278-299`:
  `hom_sylvester_defines_similarity`, `adjoint_hom_sylvester_defines_similarity`,
  `similarity_gives_hom_sylvester`.
- `Sylvester_equation_in_Banach_bimodules.tex:301-310`:
  `exists_nontrivial_coupled_hom_iff_exists_nonprimary_sqrt`.
- `Sylvester_equation_in_Banach_bimodules.tex:315-329`:
  `commutantUpperSubalgebra`, `commute_posDiagMatrix_iff_hom_sylvester`,
  `exists_nontrivial_hom_sylvester_tfae`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_13419

open scoped RightActions

/-- The $2 \times 2$ bimodule matrix algebra $\mathcal{M}$ over $(A_1, A_2)$ with upper-right
bimodule $M$ and lower-left bimodule $K$, equipped with multiplication
$\begin{bmatrix} a_1 & m_1 \\ k_1 & b_1 \end{bmatrix} \circ
\begin{bmatrix} a_2 & m_2 \\ k_2 & b_2 \end{bmatrix} =
\begin{bmatrix} a_1 a_2 & a_1 m_2 + m_1 b_2 \\ k_1 a_2 + b_1 k_2 & b_1 b_2 \end{bmatrix}$. -/
@[ext]
structure BimoduleMatrix (A₁ M K A₂ : Type*) where
  /-- Top-left entry in $A_1$. -/
  a11 : A₁
  /-- Top-right entry in $M$. -/
  a12 : M
  /-- Bottom-left entry in $K$. -/
  a21 : K
  /-- Bottom-right entry in $A_2$. -/
  a22 : A₂

attribute [nolint defsWithUnderscore] BimoduleMatrix.a11 BimoduleMatrix.a12
attribute [nolint defsWithUnderscore] BimoduleMatrix.a21 BimoduleMatrix.a22

namespace BimoduleMatrix

section AddCommGroup

variable {A₁ M K A₂ : Type*} [AddCommGroup A₁] [AddCommGroup M] [AddCommGroup K] [AddCommGroup A₂]

@[nolint defsWithUnderscore]
instance : Zero (BimoduleMatrix A₁ M K A₂) :=
  ⟨⟨0, 0, 0, 0⟩⟩

@[nolint defsWithUnderscore]
instance : Add (BimoduleMatrix A₁ M K A₂) :=
  ⟨fun X Y ↦ ⟨X.a11 + Y.a11, X.a12 + Y.a12, X.a21 + Y.a21, X.a22 + Y.a22⟩⟩

@[nolint defsWithUnderscore]
instance : Neg (BimoduleMatrix A₁ M K A₂) :=
  ⟨fun X ↦ ⟨-X.a11, -X.a12, -X.a21, -X.a22⟩⟩

@[nolint defsWithUnderscore]
instance : Sub (BimoduleMatrix A₁ M K A₂) :=
  ⟨fun X Y ↦ ⟨X.a11 - Y.a11, X.a12 - Y.a12, X.a21 - Y.a21, X.a22 - Y.a22⟩⟩

@[nolint defsWithUnderscore]
instance : SMul ℕ (BimoduleMatrix A₁ M K A₂) :=
  ⟨fun n X ↦ ⟨n • X.a11, n • X.a12, n • X.a21, n • X.a22⟩⟩

@[nolint defsWithUnderscore]
instance : SMul ℤ (BimoduleMatrix A₁ M K A₂) :=
  ⟨fun z X ↦ ⟨z • X.a11, z • X.a12, z • X.a21, z • X.a22⟩⟩

@[simp] theorem zero_a11 : (0 : BimoduleMatrix A₁ M K A₂).a11 = 0 := rfl
@[simp] theorem zero_a12 : (0 : BimoduleMatrix A₁ M K A₂).a12 = 0 := rfl
@[simp] theorem zero_a21 : (0 : BimoduleMatrix A₁ M K A₂).a21 = 0 := rfl
@[simp] theorem zero_a22 : (0 : BimoduleMatrix A₁ M K A₂).a22 = 0 := rfl

@[simp] theorem add_a11 (X Y : BimoduleMatrix A₁ M K A₂) : (X + Y).a11 = X.a11 + Y.a11 := rfl
@[simp] theorem add_a12 (X Y : BimoduleMatrix A₁ M K A₂) : (X + Y).a12 = X.a12 + Y.a12 := rfl
@[simp] theorem add_a21 (X Y : BimoduleMatrix A₁ M K A₂) : (X + Y).a21 = X.a21 + Y.a21 := rfl
@[simp] theorem add_a22 (X Y : BimoduleMatrix A₁ M K A₂) : (X + Y).a22 = X.a22 + Y.a22 := rfl

@[simp] theorem neg_a11 (X : BimoduleMatrix A₁ M K A₂) : (-X).a11 = -X.a11 := rfl
@[simp] theorem neg_a12 (X : BimoduleMatrix A₁ M K A₂) : (-X).a12 = -X.a12 := rfl
@[simp] theorem neg_a21 (X : BimoduleMatrix A₁ M K A₂) : (-X).a21 = -X.a21 := rfl
@[simp] theorem neg_a22 (X : BimoduleMatrix A₁ M K A₂) : (-X).a22 = -X.a22 := rfl

@[simp] theorem sub_a11 (X Y : BimoduleMatrix A₁ M K A₂) : (X - Y).a11 = X.a11 - Y.a11 := rfl
@[simp] theorem sub_a12 (X Y : BimoduleMatrix A₁ M K A₂) : (X - Y).a12 = X.a12 - Y.a12 := rfl
@[simp] theorem sub_a21 (X Y : BimoduleMatrix A₁ M K A₂) : (X - Y).a21 = X.a21 - Y.a21 := rfl
@[simp] theorem sub_a22 (X Y : BimoduleMatrix A₁ M K A₂) : (X - Y).a22 = X.a22 - Y.a22 := rfl

@[nolint defsWithUnderscore]
instance : AddCommGroup (BimoduleMatrix A₁ M K A₂) where
  add_assoc X Y Z := by ext <;> exact add_assoc _ _ _
  zero_add X := by ext <;> exact zero_add _
  add_zero X := by ext <;> exact add_zero _
  nsmul := (· • ·)
  nsmul_zero X := by ext <;> exact zero_nsmul _
  nsmul_succ n X := by ext <;> exact succ_nsmul _ _
  zsmul := (· • ·)
  zsmul_zero' X := by ext <;> exact zero_zsmul _
  zsmul_succ' n X := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n X := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel X := by ext <;> exact neg_add_cancel _
  add_comm X Y := by ext <;> exact add_comm _ _
  sub_eq_add_neg X Y := by ext <;> exact sub_eq_add_neg _ _

end AddCommGroup

section Ring

variable {A₁ M K A₂ : Type*}
variable [Ring A₁] [Ring A₂] [AddCommGroup M] [AddCommGroup K]
variable [Module A₁ M] [Module A₂ᵐᵒᵖ M] [SMulCommClass A₁ A₂ᵐᵒᵖ M]
variable [Module A₂ K] [Module A₁ᵐᵒᵖ K] [SMulCommClass A₂ A₁ᵐᵒᵖ K]

@[nolint defsWithUnderscore]
instance : One (BimoduleMatrix A₁ M K A₂) :=
  ⟨⟨1, 0, 0, 1⟩⟩

@[nolint defsWithUnderscore]
instance : Mul (BimoduleMatrix A₁ M K A₂) :=
  ⟨fun X Y ↦ ⟨X.a11 * Y.a11, X.a11 • Y.a12 + X.a12 <• Y.a22,
    X.a21 <• Y.a11 + X.a22 • Y.a21, X.a22 * Y.a22⟩⟩

@[nolint defsWithUnderscore]
instance : Ring (BimoduleMatrix A₁ M K A₂) where
  mul_assoc X Y Z := by
    ext
    · exact mul_assoc _ _ _
    · change (X.a11 * Y.a11) • Z.a12 + (X.a11 • Y.a12 + X.a12 <• Y.a22) <• Z.a22 =
        X.a11 • (Y.a11 • Z.a12 + Y.a12 <• Z.a22) + X.a12 <• (Y.a22 * Z.a22)
      rw [smul_add, smul_add, mul_smul, smul_comm X.a11 (MulOpposite.op Z.a22),
        add_assoc, ← mul_smul (MulOpposite.op Z.a22), ← MulOpposite.op_mul]
    · change (X.a21 <• Y.a11 + X.a22 • Y.a21) <• Z.a11 + (X.a22 * Y.a22) • Z.a21 =
        X.a21 <• (Y.a11 * Z.a11) + X.a22 • (Y.a21 <• Z.a11 + Y.a22 • Z.a21)
      rw [smul_add, smul_add, ← mul_smul (MulOpposite.op Z.a11), ← MulOpposite.op_mul,
        smul_comm X.a22 (MulOpposite.op Z.a11), mul_smul, add_assoc]
    · exact mul_assoc _ _ _
  one_mul X := by
    ext
    · exact one_mul _
    · change (1 : A₁) • X.a12 + (0 : M) <• X.a22 = X.a12; simp
    · change (0 : K) <• X.a11 + (1 : A₂) • X.a21 = X.a21; simp
    · exact one_mul _
  mul_one X := by
    ext
    · exact mul_one _
    · change X.a11 • (0 : M) + X.a12 <• (1 : A₂) = X.a12; simp
    · change X.a21 <• (1 : A₁) + X.a22 • (0 : K) = X.a21; simp
    · exact mul_one _
  left_distrib X Y Z := by
    ext
    · exact left_distrib _ _ _
    · change X.a11 • (Y.a12 + Z.a12) + X.a12 <• (Y.a22 + Z.a22) =
        (X.a11 • Y.a12 + X.a12 <• Y.a22) + (X.a11 • Z.a12 + X.a12 <• Z.a22)
      rw [smul_add, MulOpposite.op_add, add_smul]
      abel
    · change X.a21 <• (Y.a11 + Z.a11) + X.a22 • (Y.a21 + Z.a21) =
        (X.a21 <• Y.a11 + X.a22 • Y.a21) + (X.a21 <• Z.a11 + X.a22 • Z.a21)
      rw [MulOpposite.op_add, add_smul, smul_add]
      abel
    · exact left_distrib _ _ _
  right_distrib X Y Z := by
    ext
    · exact right_distrib _ _ _
    · change (X.a11 + Y.a11) • Z.a12 + (X.a12 + Y.a12) <• Z.a22 =
        (X.a11 • Z.a12 + X.a12 <• Z.a22) + (Y.a11 • Z.a12 + Y.a12 <• Z.a22)
      rw [add_smul, smul_add]
      abel
    · change (X.a21 + Y.a21) <• Z.a11 + (X.a22 + Y.a22) • Z.a21 =
        (X.a21 <• Z.a11 + X.a22 • Z.a21) + (Y.a21 <• Z.a11 + Y.a22 • Z.a21)
      rw [smul_add, add_smul]
      abel
    · exact right_distrib _ _ _
  zero_mul X := by
    ext
    · exact zero_mul _
    · change (0 : A₁) • X.a12 + (0 : M) <• X.a22 = 0; simp
    · change (0 : K) <• X.a11 + (0 : A₂) • X.a21 = 0; simp
    · exact zero_mul _
  mul_zero X := by
    ext
    · exact mul_zero _
    · change X.a11 • (0 : M) + X.a12 <• (0 : A₂) = 0; simp
    · change X.a21 <• (0 : A₁) + X.a22 • (0 : K) = 0; simp
    · exact mul_zero _
  natCast n := ⟨n, 0, 0, n⟩
  natCast_zero := by ext <;> simp
  natCast_succ n := by
    ext
    · exact Nat.cast_succ n
    · change (0 : M) = 0 + 0; simp
    · change (0 : K) = 0 + 0; simp
    · exact Nat.cast_succ n
  intCast z := ⟨z, 0, 0, z⟩
  intCast_ofNat n := by
    ext
    · exact Int.cast_natCast n
    · rfl
    · rfl
    · exact Int.cast_natCast n
  intCast_negSucc n := by
    ext
    · exact Int.cast_negSucc n
    · change (0 : M) = -0; simp
    · change (0 : K) = -0; simp
    · exact Int.cast_negSucc n

omit [Module A₁ M] [Module A₂ᵐᵒᵖ M] [SMulCommClass A₁ A₂ᵐᵒᵖ M]
  [Module A₂ K] [Module A₁ᵐᵒᵖ K] [SMulCommClass A₂ A₁ᵐᵒᵖ K] in
@[simp] theorem one_a11 : (1 : BimoduleMatrix A₁ M K A₂).a11 = 1 := rfl
omit [Module A₁ M] [Module A₂ᵐᵒᵖ M] [SMulCommClass A₁ A₂ᵐᵒᵖ M]
  [Module A₂ K] [Module A₁ᵐᵒᵖ K] [SMulCommClass A₂ A₁ᵐᵒᵖ K] in
@[simp] theorem one_a12 : (1 : BimoduleMatrix A₁ M K A₂).a12 = 0 := rfl
omit [Module A₁ M] [Module A₂ᵐᵒᵖ M] [SMulCommClass A₁ A₂ᵐᵒᵖ M]
  [Module A₂ K] [Module A₁ᵐᵒᵖ K] [SMulCommClass A₂ A₁ᵐᵒᵖ K] in
@[simp] theorem one_a21 : (1 : BimoduleMatrix A₁ M K A₂).a21 = 0 := rfl
omit [Module A₁ M] [Module A₂ᵐᵒᵖ M] [SMulCommClass A₁ A₂ᵐᵒᵖ M]
  [Module A₂ K] [Module A₁ᵐᵒᵖ K] [SMulCommClass A₂ A₁ᵐᵒᵖ K] in
@[simp] theorem one_a22 : (1 : BimoduleMatrix A₁ M K A₂).a22 = 1 := rfl

omit [SMulCommClass A₁ A₂ᵐᵒᵖ M] [SMulCommClass A₂ A₁ᵐᵒᵖ K] in
@[simp] theorem mul_a11 (X Y : BimoduleMatrix A₁ M K A₂) : (X * Y).a11 = X.a11 * Y.a11 := rfl
omit [SMulCommClass A₁ A₂ᵐᵒᵖ M] [SMulCommClass A₂ A₁ᵐᵒᵖ K] in
@[simp] theorem mul_a12 (X Y : BimoduleMatrix A₁ M K A₂) :
    (X * Y).a12 = X.a11 • Y.a12 + X.a12 <• Y.a22 := rfl
omit [SMulCommClass A₁ A₂ᵐᵒᵖ M] [SMulCommClass A₂ A₁ᵐᵒᵖ K] in
@[simp] theorem mul_a21 (X Y : BimoduleMatrix A₁ M K A₂) :
    (X * Y).a21 = X.a21 <• Y.a11 + X.a22 • Y.a21 := rfl
omit [SMulCommClass A₁ A₂ᵐᵒᵖ M] [SMulCommClass A₂ A₁ᵐᵒᵖ K] in
@[simp] theorem mul_a22 (X Y : BimoduleMatrix A₁ M K A₂) : (X * Y).a22 = X.a22 * Y.a22 := rfl

@[simp] theorem natCast_a11 (n : ℕ) : (n : BimoduleMatrix A₁ M K A₂).a11 = n := rfl
@[simp] theorem natCast_a12 (n : ℕ) : (n : BimoduleMatrix A₁ M K A₂).a12 = 0 := rfl
@[simp] theorem natCast_a21 (n : ℕ) : (n : BimoduleMatrix A₁ M K A₂).a21 = 0 := rfl
@[simp] theorem natCast_a22 (n : ℕ) : (n : BimoduleMatrix A₁ M K A₂).a22 = n := rfl

@[simp] theorem intCast_a11 (z : ℤ) : (z : BimoduleMatrix A₁ M K A₂).a11 = z := rfl
@[simp] theorem intCast_a12 (z : ℤ) : (z : BimoduleMatrix A₁ M K A₂).a12 = 0 := rfl
@[simp] theorem intCast_a21 (z : ℤ) : (z : BimoduleMatrix A₁ M K A₂).a21 = 0 := rfl
@[simp] theorem intCast_a22 (z : ℤ) : (z : BimoduleMatrix A₁ M K A₂).a22 = z := rfl

/-- Explicit inverse of a matrix $\begin{bmatrix} u & m \\ k & v \end{bmatrix}$ whose diagonal
entries $u \in A_1^\times$ and $v \in A_2^\times$ are units. -/
@[expose, nolint defsWithUnderscore]
def unitOfDiagUnits (u : A₁ˣ) (m : M) (k : K) (v : A₂ˣ) :
    (BimoduleMatrix A₁ M K A₂)ˣ where
  val := ⟨(u : A₁), m, k, (v : A₂)⟩
  inv := ⟨(↑u⁻¹ : A₁), -((↑u⁻¹ : A₁) • m <• (↑v⁻¹ : A₂)),
    -((↑v⁻¹ : A₂) • k <• (↑u⁻¹ : A₁)), (↑v⁻¹ : A₂)⟩
  val_inv := by
    ext
    · exact Units.mul_inv u
    · dsimp only [mul_a12, one_a12]
      rw [smul_neg, ← mul_smul, Units.mul_inv, one_smul, neg_add_cancel]
    · dsimp only [mul_a21, one_a21]
      rw [smul_neg, ← mul_smul, Units.mul_inv, one_smul, add_neg_cancel]
    · exact Units.mul_inv v
  inv_val := by
    ext
    · exact Units.inv_mul u
    · dsimp only [mul_a12, one_a12]
      rw [smul_neg, ← smul_comm (↑u⁻¹ : A₁), ← mul_smul, ← MulOpposite.op_mul,
        Units.inv_mul, MulOpposite.op_one, one_smul, add_neg_cancel]
    · dsimp only [mul_a21, one_a21]
      rw [smul_neg, ← smul_comm (↑v⁻¹ : A₂), ← mul_smul, ← MulOpposite.op_mul,
        Units.inv_mul, MulOpposite.op_one, one_smul, neg_add_cancel]
    · exact Units.inv_mul v

@[simp] theorem unitOfDiagUnits_val_a11 (u : A₁ˣ) (m : M) (k : K) (v : A₂ˣ) :
    ((unitOfDiagUnits u m k v : BimoduleMatrix A₁ M K A₂)).a11 = u := rfl

@[simp] theorem unitOfDiagUnits_val_a12 (u : A₁ˣ) (m : M) (k : K) (v : A₂ˣ) :
    ((unitOfDiagUnits u m k v : BimoduleMatrix A₁ M K A₂)).a12 = m := rfl

@[simp] theorem unitOfDiagUnits_val_a21 (u : A₁ˣ) (m : M) (k : K) (v : A₂ˣ) :
    ((unitOfDiagUnits u m k v : BimoduleMatrix A₁ M K A₂)).a21 = k := rfl

@[simp] theorem unitOfDiagUnits_val_a22 (u : A₁ˣ) (m : M) (k : K) (v : A₂ˣ) :
    ((unitOfDiagUnits u m k v : BimoduleMatrix A₁ M K A₂)).a22 = v := rfl

@[simp] theorem unitOfDiagUnits_inv_val_a11 (u : A₁ˣ) (m : M) (k : K) (v : A₂ˣ) :
    ((↑(unitOfDiagUnits u m k v)⁻¹ : BimoduleMatrix A₁ M K A₂)).a11 = (↑u⁻¹ : A₁) := rfl

@[simp] theorem unitOfDiagUnits_inv_val_a12 (u : A₁ˣ) (m : M) (k : K) (v : A₂ˣ) :
    ((↑(unitOfDiagUnits u m k v)⁻¹ : BimoduleMatrix A₁ M K A₂)).a12 =
      -((↑u⁻¹ : A₁) • m <• (↑v⁻¹ : A₂)) := rfl

@[simp] theorem unitOfDiagUnits_inv_val_a21 (u : A₁ˣ) (m : M) (k : K) (v : A₂ˣ) :
    ((↑(unitOfDiagUnits u m k v)⁻¹ : BimoduleMatrix A₁ M K A₂)).a21 =
      -((↑v⁻¹ : A₂) • k <• (↑u⁻¹ : A₁)) := rfl

@[simp] theorem unitOfDiagUnits_inv_val_a22 (u : A₁ˣ) (m : M) (k : K) (v : A₂ˣ) :
    ((↑(unitOfDiagUnits u m k v)⁻¹ : BimoduleMatrix A₁ M K A₂)).a22 = (↑v⁻¹ : A₂) := rfl

/-- An element $X \in \mathcal{M}$ is invertible if and only if its diagonal entries $X_{11}$
and $X_{22}$ are invertible in $A_1$ and $A_2$, respectively. -/
theorem isUnit_iff_isUnit_diag (X : BimoduleMatrix A₁ M K A₂) :
    IsUnit X ↔ IsUnit X.a11 ∧ IsUnit X.a22 := by
  constructor
  · rintro ⟨U, hU⟩
    refine ⟨⟨⟨U.1.a11, U.2.a11, ?_, ?_⟩, congrArg BimoduleMatrix.a11 hU⟩,
      ⟨⟨U.1.a22, U.2.a22, ?_, ?_⟩, congrArg BimoduleMatrix.a22 hU⟩⟩
    · exact congrArg BimoduleMatrix.a11 U.val_inv
    · exact congrArg BimoduleMatrix.a11 U.inv_val
    · exact congrArg BimoduleMatrix.a22 U.val_inv
    · exact congrArg BimoduleMatrix.a22 U.inv_val
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    refine ⟨unitOfDiagUnits u X.a12 X.a21 v, ?_⟩
    ext <;> simp [hu, hv]

end Ring

section SMul

variable {R A₁ M K A₂ : Type*} [SMul R A₁] [SMul R M] [SMul R K] [SMul R A₂]

@[nolint defsWithUnderscore]
instance : SMul R (BimoduleMatrix A₁ M K A₂) :=
  ⟨fun r X ↦ ⟨r • X.a11, r • X.a12, r • X.a21, r • X.a22⟩⟩

@[simp] theorem smul_a11 (r : R) (X : BimoduleMatrix A₁ M K A₂) : (r • X).a11 = r • X.a11 := rfl
@[simp] theorem smul_a12 (r : R) (X : BimoduleMatrix A₁ M K A₂) : (r • X).a12 = r • X.a12 := rfl
@[simp] theorem smul_a21 (r : R) (X : BimoduleMatrix A₁ M K A₂) : (r • X).a21 = r • X.a21 := rfl
@[simp] theorem smul_a22 (r : R) (X : BimoduleMatrix A₁ M K A₂) : (r • X).a22 = r • X.a22 := rfl

end SMul

section Algebra

variable {R A₁ M K A₂ : Type*} [CommSemiring R]
variable [Ring A₁] [Ring A₂] [AddCommGroup M] [AddCommGroup K]
variable [Module A₁ M] [Module A₂ᵐᵒᵖ M] [SMulCommClass A₁ A₂ᵐᵒᵖ M]
variable [Module A₂ K] [Module A₁ᵐᵒᵖ K] [SMulCommClass A₂ A₁ᵐᵒᵖ K]
variable [Algebra R A₁] [Algebra R A₂] [Module R M] [Module R K]
variable [IsScalarTower R A₁ M] [IsScalarTower R A₂ᵐᵒᵖ M]
variable [IsScalarTower R A₂ K] [IsScalarTower R A₁ᵐᵒᵖ K]

@[nolint defsWithUnderscore]
instance : Algebra R (BimoduleMatrix A₁ M K A₂) where
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap R A₁ r, 0, 0, algebraMap R A₂ r⟩
      map_one' := by ext <;> simp
      map_mul' := fun r s ↦ by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun r s ↦ by ext <;> simp }
  commutes' := fun r X ↦ by
    ext
    · exact Algebra.commutes r X.a11
    · simp [mul_a12, Algebra.algebraMap_eq_smul_one, smul_assoc]
    · simp [mul_a21, Algebra.algebraMap_eq_smul_one, smul_assoc]
    · exact Algebra.commutes r X.a22
  smul_def' := fun r X ↦ by
    ext
    · exact Algebra.smul_def r X.a11
    · simp [smul_a12, mul_a12, Algebra.algebraMap_eq_smul_one, smul_assoc]
    · simp [smul_a21, mul_a21, Algebra.algebraMap_eq_smul_one, smul_assoc]
    · exact Algebra.smul_def r X.a22

@[simp] theorem algebraMap_a11 (r : R) :
    (algebraMap R (BimoduleMatrix A₁ M K A₂) r).a11 = algebraMap R A₁ r := rfl

@[simp] theorem algebraMap_a22 (r : R) :
    (algebraMap R (BimoduleMatrix A₁ M K A₂) r).a22 = algebraMap R A₂ r := rfl

end Algebra

end BimoduleMatrix

section DiagonalDefs

variable {A₁ M K A₂ : Type*} [Zero M] [Zero K]

/-- The block-diagonal matrix $N_0^+ = \mathrm{diag}(a, b)$ in $\mathcal{M}$. -/
@[expose, nolint defsWithUnderscore]
def posDiagMatrix (a : A₁) (b : A₂) : BimoduleMatrix A₁ M K A₂ :=
  ⟨a, 0, 0, b⟩

@[simp] theorem posDiagMatrix_a11 (a : A₁) (b : A₂) :
    (posDiagMatrix (M := M) (K := K) a b).a11 = a := rfl

@[simp] theorem posDiagMatrix_a12 (a : A₁) (b : A₂) :
    (posDiagMatrix (M := M) (K := K) a b).a12 = 0 := rfl

@[simp] theorem posDiagMatrix_a21 (a : A₁) (b : A₂) :
    (posDiagMatrix (M := M) (K := K) a b).a21 = 0 := rfl

@[simp] theorem posDiagMatrix_a22 (a : A₁) (b : A₂) :
    (posDiagMatrix (M := M) (K := K) a b).a22 = b := rfl

/-- The block-diagonal matrix $N_0^- = \mathrm{diag}(a, -b)$ in $\mathcal{M}$. -/
@[expose, nolint defsWithUnderscore]
def negDiagMatrix [Neg A₂] (a : A₁) (b : A₂) : BimoduleMatrix A₁ M K A₂ :=
  ⟨a, 0, 0, -b⟩

@[simp] theorem negDiagMatrix_a11 [Neg A₂] (a : A₁) (b : A₂) :
    (negDiagMatrix (M := M) (K := K) a b).a11 = a := rfl

@[simp] theorem negDiagMatrix_a12 [Neg A₂] (a : A₁) (b : A₂) :
    (negDiagMatrix (M := M) (K := K) a b).a12 = 0 := rfl

@[simp] theorem negDiagMatrix_a21 [Neg A₂] (a : A₁) (b : A₂) :
    (negDiagMatrix (M := M) (K := K) a b).a21 = 0 := rfl

@[simp] theorem negDiagMatrix_a22 [Neg A₂] (a : A₁) (b : A₂) :
    (negDiagMatrix (M := M) (K := K) a b).a22 = -b := rfl

/-- The block-diagonal squared matrix $N_0^2 = \mathrm{diag}(a^2, b^2)$ in $\mathcal{M}$. -/
@[expose, nolint defsWithUnderscore]
def sqDiagMatrix [Pow A₁ ℕ] [Pow A₂ ℕ] (a : A₁) (b : A₂) : BimoduleMatrix A₁ M K A₂ :=
  ⟨a ^ 2, 0, 0, b ^ 2⟩

@[simp] theorem sqDiagMatrix_a11 [Pow A₁ ℕ] [Pow A₂ ℕ] (a : A₁) (b : A₂) :
    (sqDiagMatrix (M := M) (K := K) a b).a11 = a ^ 2 := rfl

@[simp] theorem sqDiagMatrix_a12 [Pow A₁ ℕ] [Pow A₂ ℕ] (a : A₁) (b : A₂) :
    (sqDiagMatrix (M := M) (K := K) a b).a12 = 0 := rfl

@[simp] theorem sqDiagMatrix_a21 [Pow A₁ ℕ] [Pow A₂ ℕ] (a : A₁) (b : A₂) :
    (sqDiagMatrix (M := M) (K := K) a b).a21 = 0 := rfl

@[simp] theorem sqDiagMatrix_a22 [Pow A₁ ℕ] [Pow A₂ ℕ] (a : A₁) (b : A₂) :
    (sqDiagMatrix (M := M) (K := K) a b).a22 = b ^ 2 := rfl

end DiagonalDefs

section DiagonalAndSquareRoots

variable {A₁ M K A₂ : Type*}
variable [Ring A₁] [Ring A₂] [AddCommGroup M] [AddCommGroup K]
variable [Module A₁ M] [Module A₂ᵐᵒᵖ M] [SMulCommClass A₁ A₂ᵐᵒᵖ M]
variable [Module A₂ K] [Module A₁ᵐᵒᵖ K] [SMulCommClass A₂ A₁ᵐᵒᵖ K]

@[simp]
theorem posDiagMatrix_sq (a : A₁) (b : A₂) :
    (posDiagMatrix (M := M) (K := K) a b) ^ 2 = sqDiagMatrix a b := by
  ext <;> simp [sq]

@[simp]
theorem negDiagMatrix_sq (a : A₁) (b : A₂) :
    (negDiagMatrix (M := M) (K := K) a b) ^ 2 = sqDiagMatrix a b := by
  ext <;> simp [sq]

/-- The set $\sqrt{N_0^2} = \{N \in \mathcal{M} : N^2 = N_0^2\}$ of square roots of $N_0^2$. -/
@[expose, nolint defsWithUnderscore]
def matrixSquareRoots (a : A₁) (b : A₂) : Set (BimoduleMatrix A₁ M K A₂) :=
  {N | N ^ 2 = sqDiagMatrix a b}

/-- A square root $N$ of $N_0^2$ is *primary* if it is block-diagonal,
$N = \mathrm{diag}(\xi, \eta)$ with $\xi^2 = a^2$ and $\eta^2 = b^2$. -/
@[expose, nolint defsWithUnderscore]
def IsPrimarySquareRoot (a : A₁) (b : A₂) (N : BimoduleMatrix A₁ M K A₂) : Prop :=
  ∃ (ξ : A₁) (η : A₂), ξ ^ 2 = a ^ 2 ∧ η ^ 2 = b ^ 2 ∧ N = ⟨ξ, 0, 0, η⟩

/-- The set $(\sqrt{N_0^2})^\sim_- = \{N \in \sqrt{N_0^2} : N \sim N_0^-\}$ of square roots
of $N_0^2$ similar to $N_0^-$ in $\mathcal{M}$. -/
@[expose, nolint defsWithUnderscore]
def similarSquareRoots (a : A₁) (b : A₂) : Set (BimoduleMatrix A₁ M K A₂) :=
  {N ∈ matrixSquareRoots a b |
    ∃ U : (BimoduleMatrix A₁ M K A₂)ˣ,
      N = (U : BimoduleMatrix A₁ M K A₂) * negDiagMatrix a b *
        (↑U⁻¹ : BimoduleMatrix A₁ M K A₂)}

theorem negDiagMatrix_mem_similarSquareRoots (a : A₁) (b : A₂) :
    negDiagMatrix (M := M) (K := K) a b ∈ similarSquareRoots a b :=
  ⟨negDiagMatrix_sq a b, 1, by simp⟩

end DiagonalAndSquareRoots

section CoupledHomogeneous

variable {A₁ A₂ M K : Type*}
variable [NormedRing A₁] [NormedAlgebra ℂ A₁] [CompleteSpace A₁]
variable [NormedRing A₂] [NormedAlgebra ℂ A₂] [CompleteSpace A₂]
variable [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
variable [Module A₁ M] [IsBoundedSMul A₁ M] [IsScalarTower ℂ A₁ M]
variable [Module A₂ᵐᵒᵖ M] [IsBoundedSMul A₂ᵐᵒᵖ M] [IsScalarTower ℂ A₂ᵐᵒᵖ M]
variable [SMulCommClass A₁ A₂ᵐᵒᵖ M]
variable [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K]
variable [Module A₂ K] [IsBoundedSMul A₂ K] [IsScalarTower ℂ A₂ K]
variable [Module A₁ᵐᵒᵖ K] [IsBoundedSMul A₁ᵐᵒᵖ K] [IsScalarTower ℂ A₁ᵐᵒᵖ K]
variable [SMulCommClass A₂ A₁ᵐᵒᵖ K]

omit [NormedSpace ℂ M] [CompleteSpace M] [IsBoundedSMul A₁ M] [IsScalarTower ℂ A₁ M]
  [IsBoundedSMul A₂ᵐᵒᵖ M] [IsScalarTower ℂ A₂ᵐᵒᵖ M]
  [NormedSpace ℂ K] [CompleteSpace K] [IsBoundedSMul A₂ K] [IsScalarTower ℂ A₂ K]
  [IsBoundedSMul A₁ᵐᵒᵖ K] [IsScalarTower ℂ A₁ᵐᵒᵖ K] in
private def upperTriangularUnit (m : M) : (BimoduleMatrix A₁ M K A₂)ˣ :=
  BimoduleMatrix.unitOfDiagUnits 1 m 0 1

omit [NormedSpace ℂ M] [CompleteSpace M] [IsBoundedSMul A₁ M] [IsScalarTower ℂ A₁ M]
  [IsBoundedSMul A₂ᵐᵒᵖ M] [IsScalarTower ℂ A₂ᵐᵒᵖ M]
  [NormedSpace ℂ K] [CompleteSpace K] [IsBoundedSMul A₂ K] [IsScalarTower ℂ A₂ K]
  [IsBoundedSMul A₁ᵐᵒᵖ K] [IsScalarTower ℂ A₁ᵐᵒᵖ K] in
private def lowerTriangularUnit (k : K) : (BimoduleMatrix A₁ M K A₂)ˣ :=
  BimoduleMatrix.unitOfDiagUnits 1 0 k 1

omit [NormedSpace ℂ K] [CompleteSpace K] [IsBoundedSMul A₂ K] [IsScalarTower ℂ A₂ K]
  [IsBoundedSMul A₁ᵐᵒᵖ K] [IsScalarTower ℂ A₁ᵐᵒᵖ K] in
/-- **Lemma — Part (a), first equation**: When
$\sigma_{\mathbb{C}}(a) \cup \sigma_{\mathbb{C}}(b) \subset \mathbb{H}_r$, every solution
$x \in M$ to $ax = xb$ defines a similarity matrix $U \in \mathcal{M}^\times$ such that
$U_{12}$ solves $ax = xb$, $U_{21} = 0$ solves $by = ya$, $U^{-1} N_0^- U \in
(\sqrt{N_0^2})^\sim_-$, and $U^{-1} N_0^- U \neq N_0^-$ whenever $x \neq 0$. -/
theorem hom_sylvester_defines_similarity {a : A₁} {b : A₂}
    (ha : spectrum ℂ a ⊆ openRightHalfPlane) (hb : spectrum ℂ b ⊆ openRightHalfPlane)
    {x : M} (hx : a • x = x <• b) :
    ∃ U : (BimoduleMatrix A₁ M K A₂)ˣ,
      (U.1.a11 = 1 ∧ U.1.a22 = 1) ∧
      a • U.1.a12 = U.1.a12 <• b ∧
      b • U.1.a21 = U.1.a21 <• a ∧
      (↑U⁻¹ : BimoduleMatrix A₁ M K A₂) * negDiagMatrix a b * (U : BimoduleMatrix A₁ M K A₂) ∈
        similarSquareRoots a b ∧
      (x ≠ 0 →
        (↑U⁻¹ : BimoduleMatrix A₁ M K A₂) * negDiagMatrix a b * (U : BimoduleMatrix A₁ M K A₂) ≠
          negDiagMatrix a b) := by
  set xbar : M := regularSylvesterIntegral a b x
  have hxbar_sum : a • xbar + xbar <• b = x := regularSylvesterIntegral_spec ha hb x
  have hxbar_hom : a • xbar = xbar <• b := by
    calc
      a • xbar = regularSylvesterIntegral a b (a • x) := by
        apply regularSylvester_unique ha hb
        rw [← smul_comm a (MulOpposite.op b), ← smul_add, hxbar_sum]
      _ = regularSylvesterIntegral a b (x <• b) := by rw [hx]
      _ = xbar <• b := by
        symm
        apply regularSylvester_unique ha hb
        rw [smul_comm a (MulOpposite.op b), ← smul_add, hxbar_sum]
  let U : (BimoduleMatrix A₁ M K A₂)ˣ := upperTriangularUnit xbar
  have hconj :
      (↑U⁻¹ : BimoduleMatrix A₁ M K A₂) * negDiagMatrix a b * (U : BimoduleMatrix A₁ M K A₂) =
        ⟨a, x, 0, -b⟩ := by
    ext
    · simp [U, upperTriangularUnit]
    · have h12 :
          ((↑U⁻¹ : BimoduleMatrix A₁ M K A₂) * negDiagMatrix a b *
            (U : BimoduleMatrix A₁ M K A₂)).a12 = a • xbar + xbar <• b := by
        simp [U, upperTriangularUnit]
      rw [h12, hxbar_sum]
    · simp [U, upperTriangularUnit]
    · simp [U, upperTriangularUnit]
  refine ⟨U, by simp [U, upperTriangularUnit],
    hxbar_hom, by simp [U, upperTriangularUnit], ?_, ?_⟩
  · rw [hconj]
    refine ⟨?_, U⁻¹, ?_⟩
    · ext
      · simp [sq]
      · simp only [sqDiagMatrix_a12, sq, BimoduleMatrix.mul_a12]
        rw [MulOpposite.op_neg, neg_smul, hx, add_neg_cancel]
      · simp [sq]
      · simp [sq]
    · simp [hconj]
  · intro hx0 hcontra
    rw [hconj] at hcontra
    exact hx0 (congrArg BimoduleMatrix.a12 hcontra)

omit [NormedSpace ℂ M] [CompleteSpace M] [IsBoundedSMul A₁ M] [IsScalarTower ℂ A₁ M]
  [IsBoundedSMul A₂ᵐᵒᵖ M] [IsScalarTower ℂ A₂ᵐᵒᵖ M] in
/-- **Lemma — Part (a), adjoint equation**: When
$\sigma_{\mathbb{C}}(a) \cup \sigma_{\mathbb{C}}(b) \subset \mathbb{H}_r$, every solution
$y \in K$ to $by = ya$ defines a similarity matrix $U \in \mathcal{M}^\times$ such that
$U_{12} = 0$ solves $ax = xb$, $U_{21}$ solves $by = ya$, $U^{-1} N_0^- U \in
(\sqrt{N_0^2})^\sim_-$, and $U^{-1} N_0^- U \neq N_0^-$ whenever $y \neq 0$. -/
theorem adjoint_hom_sylvester_defines_similarity {a : A₁} {b : A₂}
    (ha : spectrum ℂ a ⊆ openRightHalfPlane) (hb : spectrum ℂ b ⊆ openRightHalfPlane)
    {y : K} (hy : b • y = y <• a) :
    ∃ U : (BimoduleMatrix A₁ M K A₂)ˣ,
      (U.1.a11 = 1 ∧ U.1.a22 = 1) ∧
      a • U.1.a12 = U.1.a12 <• b ∧
      b • U.1.a21 = U.1.a21 <• a ∧
      (↑U⁻¹ : BimoduleMatrix A₁ M K A₂) * negDiagMatrix a b * (U : BimoduleMatrix A₁ M K A₂) ∈
        similarSquareRoots a b ∧
      (y ≠ 0 →
        (↑U⁻¹ : BimoduleMatrix A₁ M K A₂) * negDiagMatrix a b * (U : BimoduleMatrix A₁ M K A₂) ≠
          negDiagMatrix a b) := by
  set ybar : K := regularSylvesterIntegral b a y
  have hybar_sum : b • ybar + ybar <• a = y := regularSylvesterIntegral_spec hb ha y
  have hybar_hom : b • ybar = ybar <• a := by
    calc
      b • ybar = regularSylvesterIntegral b a (b • y) := by
        apply regularSylvester_unique hb ha
        rw [← smul_comm b (MulOpposite.op a), ← smul_add, hybar_sum]
      _ = regularSylvesterIntegral b a (y <• a) := by rw [hy]
      _ = ybar <• a := by
        symm
        apply regularSylvester_unique hb ha
        rw [smul_comm b (MulOpposite.op a), ← smul_add, hybar_sum]
  let U : (BimoduleMatrix A₁ M K A₂)ˣ := lowerTriangularUnit (-ybar)
  have hconj :
      (↑U⁻¹ : BimoduleMatrix A₁ M K A₂) * negDiagMatrix a b * (U : BimoduleMatrix A₁ M K A₂) =
        ⟨a, 0, y, -b⟩ := by
    ext
    · simp [U, lowerTriangularUnit]
    · simp [U, lowerTriangularUnit]
    · have h21 :
          ((↑U⁻¹ : BimoduleMatrix A₁ M K A₂) * negDiagMatrix a b *
            (U : BimoduleMatrix A₁ M K A₂)).a21 = ybar <• a + b • ybar := by
        simp [U, lowerTriangularUnit]
      rw [h21, add_comm, hybar_sum]
    · simp [U, lowerTriangularUnit]
  refine ⟨U, by simp [U, lowerTriangularUnit],
    by simp [U, lowerTriangularUnit],
    by simp [U, lowerTriangularUnit, hybar_hom], ?_, ?_⟩
  · rw [hconj]
    refine ⟨?_, U⁻¹, ?_⟩
    · ext
      · simp [sq]
      · simp [sq]
      · have hsq21 :
            (({ a11 := a, a12 := 0, a21 := y, a22 := -b } : BimoduleMatrix A₁ M K A₂) ^ 2).a21 =
              y <• a + -(b • y) := by
          simp [sq, neg_smul]
        rw [hsq21, hy, add_neg_cancel]
        rfl
      · simp [sq]
    · simp [hconj]
  · intro hy0 hcontra
    rw [hconj] at hcontra
    exact hy0 (congrArg BimoduleMatrix.a21 hcontra)

/-- **Lemma — Part (b)**: When
$\sigma_{\mathbb{C}}(a) \cup \sigma_{\mathbb{C}}(b) \subset \mathbb{H}_r$, if
$N \in (\sqrt{N_0^2})^\sim_-$ and $U \in \mathcal{M}^\times$ satisfies $U N U^{-1} = N_0^-$,
then $U_{12}$ solves $ax = xb$ and $U_{21}$ solves $by = ya$. -/
theorem similarity_gives_hom_sylvester {a : A₁} {b : A₂}
    (ha : spectrum ℂ a ⊆ openRightHalfPlane) (hb : spectrum ℂ b ⊆ openRightHalfPlane)
    {N : BimoduleMatrix A₁ M K A₂} (hN : N ∈ matrixSquareRoots a b)
    {U : (BimoduleMatrix A₁ M K A₂)ˣ}
    (hconj : (U : BimoduleMatrix A₁ M K A₂) * N * (↑U⁻¹ : BimoduleMatrix A₁ M K A₂) =
      negDiagMatrix a b) :
    a • U.1.a12 = U.1.a12 <• b ∧ b • U.1.a21 = U.1.a21 <• a := by
  have hsq_conj :
      (U : BimoduleMatrix A₁ M K A₂) * sqDiagMatrix a b =
        sqDiagMatrix a b * (U : BimoduleMatrix A₁ M K A₂) := by
    have h1 : ((U : BimoduleMatrix A₁ M K A₂) * N * (↑U⁻¹ : BimoduleMatrix A₁ M K A₂)) ^ 2 =
        sqDiagMatrix a b := by
      rw [hconj, negDiagMatrix_sq]
    have h2 : ((U : BimoduleMatrix A₁ M K A₂) * N * (↑U⁻¹ : BimoduleMatrix A₁ M K A₂)) ^ 2 =
        (U : BimoduleMatrix A₁ M K A₂) * N ^ 2 * (↑U⁻¹ : BimoduleMatrix A₁ M K A₂) := by
      simp only [sq, mul_assoc]
      congr 2
      rw [← mul_assoc (↑U⁻¹ : BimoduleMatrix A₁ M K A₂), Units.inv_mul, one_mul]
    rw [h2, hN] at h1
    calc
      (U : BimoduleMatrix A₁ M K A₂) * sqDiagMatrix a b =
          ((U : BimoduleMatrix A₁ M K A₂) * sqDiagMatrix a b *
            (↑U⁻¹ : BimoduleMatrix A₁ M K A₂)) * (U : BimoduleMatrix A₁ M K A₂) := by
        rw [mul_assoc, Units.inv_mul, mul_one]
      _ = sqDiagMatrix a b * (U : BimoduleMatrix A₁ M K A₂) := by rw [h1]
  have h12 : U.1.a12 <• b ^ 2 = a ^ 2 • U.1.a12 := by
    have h := congrArg BimoduleMatrix.a12 hsq_conj
    simpa using h
  have h21 : b ^ 2 • U.1.a21 = U.1.a21 <• a ^ 2 := by
    have h := congrArg BimoduleMatrix.a21 hsq_conj
    simpa using h.symm
  refine ⟨?_, ?_⟩
  · set v : M := a • U.1.a12 - U.1.a12 <• b
    have hv0 : a • v + v <• b = 0 := by
      dsimp only [v]
      rw [smul_sub, smul_sub, ← mul_smul, ← sq, ← mul_smul, ← MulOpposite.op_mul, ← sq,
        smul_comm a (MulOpposite.op b), h12]
      abel
    have hv_eq : v = 0 := by
      rw [regularSylvester_unique ha hb hv0]
      simp
    exact sub_eq_zero.mp hv_eq
  · set w : K := b • U.1.a21 - U.1.a21 <• a
    have hw0 : b • w + w <• a = 0 := by
      dsimp only [w]
      rw [smul_sub, smul_sub, ← mul_smul, ← sq, ← mul_smul, ← MulOpposite.op_mul, ← sq,
        smul_comm b (MulOpposite.op a), h21]
      abel
    have hw_eq : w = 0 := by
      rw [regularSylvester_unique hb ha hw0]
      simp
    exact sub_eq_zero.mp hw_eq

/-- **Theorem**: Let $a \in A_1$ and $b \in A_2$ satisfy
$\sigma_{\mathbb{C}}(a) \cup \sigma_{\mathbb{C}}(b) \subset \mathbb{H}_r$ (generalizing the
paper's intersecting-spectrum regime $\sigma_{\mathbb{C}}(a) \cap \sigma_{\mathbb{C}}(b) \neq
\emptyset$). Then there exists a nontrivial solution $(x, y) \in (M \times K) \setminus \{(0, 0)\}$
to the coupled homogeneous Sylvester system $ax = xb$, $by = ya$ if and only if $N_0^2$ admits a
nonprimary square root in $(\sqrt{N_0^2})^\sim_-$. -/
theorem exists_nontrivial_coupled_hom_iff_exists_nonprimary_sqrt {a : A₁} {b : A₂}
    (ha : spectrum ℂ a ⊆ openRightHalfPlane) (hb : spectrum ℂ b ⊆ openRightHalfPlane) :
    (∃ p : M × K, p ≠ 0 ∧ a • p.1 = p.1 <• b ∧ b • p.2 = p.2 <• a) ↔
      ∃ N ∈ similarSquareRoots (M := M) (K := K) a b, ¬IsPrimarySquareRoot a b N := by
  constructor
  · rintro ⟨⟨x, y⟩, hp0, hx, hy⟩
    by_cases hx0 : x ≠ 0
    · obtain ⟨U, hU_diag, _, _, hmem, hne⟩ :=
        hom_sylvester_defines_similarity (K := K) ha hb hx
      set N : BimoduleMatrix A₁ M K A₂ :=
        (↑U⁻¹ : BimoduleMatrix A₁ M K A₂) * negDiagMatrix a b * (U : BimoduleMatrix A₁ M K A₂)
      have hUinv11 : (↑U⁻¹ : BimoduleMatrix A₁ M K A₂).a11 = 1 := by
        have h := congrArg BimoduleMatrix.a11 U.inv_val
        simp only [BimoduleMatrix.mul_a11, BimoduleMatrix.one_a11, hU_diag.1, mul_one] at h
        simpa [Units.val_inv_eq_inv_val] using h
      have hUinv22 : (↑U⁻¹ : BimoduleMatrix A₁ M K A₂).a22 = 1 := by
        have h := congrArg BimoduleMatrix.a22 U.inv_val
        simp only [BimoduleMatrix.mul_a22, BimoduleMatrix.one_a22, hU_diag.2, mul_one] at h
        simpa [Units.val_inv_eq_inv_val] using h
      refine ⟨N, hmem, ?_⟩
      rintro ⟨ξ, η, _, _, hN_diag⟩
      apply hne hx0
      have hN11 : N.a11 = a := by
        simp [N, hU_diag.1, hUinv11]
      have hN22 : N.a22 = -b := by
        simp [N, hU_diag.2, hUinv22]
      have hξ : ξ = a := by
        have := congrArg BimoduleMatrix.a11 hN_diag
        simpa [hN11] using this.symm
      have hη : η = -b := by
        have := congrArg BimoduleMatrix.a22 hN_diag
        simpa [hN22] using this.symm
      rw [hN_diag, hξ, hη]
      rfl
    · push Not at hx0
      have hy0 : y ≠ 0 := by
        intro hy_eq
        apply hp0
        ext <;> simp [hx0, hy_eq]
      obtain ⟨U, hU_diag, _, _, hmem, hne⟩ :=
        adjoint_hom_sylvester_defines_similarity (M := M) ha hb hy
      set N : BimoduleMatrix A₁ M K A₂ :=
        (↑U⁻¹ : BimoduleMatrix A₁ M K A₂) * negDiagMatrix a b * (U : BimoduleMatrix A₁ M K A₂)
      have hUinv11 : (↑U⁻¹ : BimoduleMatrix A₁ M K A₂).a11 = 1 := by
        have h := congrArg BimoduleMatrix.a11 U.inv_val
        simp only [BimoduleMatrix.mul_a11, BimoduleMatrix.one_a11, hU_diag.1, mul_one] at h
        simpa [Units.val_inv_eq_inv_val] using h
      have hUinv22 : (↑U⁻¹ : BimoduleMatrix A₁ M K A₂).a22 = 1 := by
        have h := congrArg BimoduleMatrix.a22 U.inv_val
        simp only [BimoduleMatrix.mul_a22, BimoduleMatrix.one_a22, hU_diag.2, mul_one] at h
        simpa [Units.val_inv_eq_inv_val] using h
      refine ⟨N, hmem, ?_⟩
      rintro ⟨ξ, η, _, _, hN_diag⟩
      apply hne hy0
      have hN11 : N.a11 = a := by
        simp [N, hU_diag.1, hUinv11]
      have hN22 : N.a22 = -b := by
        simp [N, hU_diag.2, hUinv22]
      have hξ : ξ = a := by
        have := congrArg BimoduleMatrix.a11 hN_diag
        simpa [hN11] using this.symm
      have hη : η = -b := by
        have := congrArg BimoduleMatrix.a22 hN_diag
        simpa [hN22] using this.symm
      rw [hN_diag, hξ, hη]
      rfl
  · rintro ⟨N, ⟨hN_sq, U, hN_conj⟩, hnonprim⟩
    have hconj' :
        (↑U⁻¹ : BimoduleMatrix A₁ M K A₂) * N * (U : BimoduleMatrix A₁ M K A₂) =
          negDiagMatrix a b := by
      calc
        (↑U⁻¹ : BimoduleMatrix A₁ M K A₂) * N * (U : BimoduleMatrix A₁ M K A₂) =
            (↑U⁻¹ : BimoduleMatrix A₁ M K A₂) *
              ((U : BimoduleMatrix A₁ M K A₂) * negDiagMatrix a b *
                (↑U⁻¹ : BimoduleMatrix A₁ M K A₂)) * (U : BimoduleMatrix A₁ M K A₂) := by
          rw [hN_conj]
        _ = ((↑U⁻¹ : BimoduleMatrix A₁ M K A₂) * (U : BimoduleMatrix A₁ M K A₂)) *
              negDiagMatrix a b *
              ((↑U⁻¹ : BimoduleMatrix A₁ M K A₂) * (U : BimoduleMatrix A₁ M K A₂)) := by
          simp only [mul_assoc]
        _ = negDiagMatrix a b := by
          have hinv : (↑U⁻¹ : BimoduleMatrix A₁ M K A₂) * (U : BimoduleMatrix A₁ M K A₂) = 1 :=
            U.inv_val
          rw [hinv, one_mul, mul_one]
    have hhom := similarity_gives_hom_sylvester ha hb hN_sq (U := U⁻¹) (by simpa using hconj')
    have hoff : (U⁻¹).1.a12 ≠ 0 ∨ (U⁻¹).1.a21 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨h12, h21⟩
      have hU12 : U.1.a12 = 0 := by
        have hmul := congrArg BimoduleMatrix.a12 U.inv_val
        simp only [BimoduleMatrix.mul_a12, BimoduleMatrix.one_a12] at hmul
        have h12' : U.inv.a12 = 0 := by simpa [Units.val_inv_eq_inv_val] using h12
        rw [h12'] at hmul
        have hinv11 : IsUnit (↑U⁻¹ : BimoduleMatrix A₁ M K A₂).a11 :=
          ((BimoduleMatrix.isUnit_iff_isUnit_diag (↑U⁻¹ : BimoduleMatrix A₁ M K A₂)).mp
            (U⁻¹).isUnit).1
        rcases hinv11 with ⟨u, hu⟩
        have hu' : (u : A₁) = U.inv.a11 := by simpa [Units.val_inv_eq_inv_val] using hu
        have hmul' : U.inv.a11 • U.1.a12 = 0 := by simpa using hmul
        calc
          U.1.a12 = (↑u⁻¹ : A₁) • ((u : A₁) • U.1.a12) := by
            rw [← mul_smul, Units.inv_mul, one_smul]
          _ = (↑u⁻¹ : A₁) • (U.inv.a11 • U.1.a12) := by rw [hu']
          _ = 0 := by rw [hmul', smul_zero]
      have hU21 : U.1.a21 = 0 := by
        have hmul := congrArg BimoduleMatrix.a21 U.inv_val
        simp only [BimoduleMatrix.mul_a21, BimoduleMatrix.one_a21] at hmul
        have h21' : U.inv.a21 = 0 := by simpa [Units.val_inv_eq_inv_val] using h21
        rw [h21'] at hmul
        have hinv22 : IsUnit (↑U⁻¹ : BimoduleMatrix A₁ M K A₂).a22 :=
          ((BimoduleMatrix.isUnit_iff_isUnit_diag (↑U⁻¹ : BimoduleMatrix A₁ M K A₂)).mp
            (U⁻¹).isUnit).2
        rcases hinv22 with ⟨v, hv⟩
        have hv' : (v : A₂) = U.inv.a22 := by simpa [Units.val_inv_eq_inv_val] using hv
        have hmul' : U.inv.a22 • U.1.a21 = 0 := by simpa using hmul
        calc
          U.1.a21 = (↑v⁻¹ : A₂) • ((v : A₂) • U.1.a21) := by
            rw [← mul_smul, Units.inv_mul, one_smul]
          _ = (↑v⁻¹ : A₂) • (U.inv.a22 • U.1.a21) := by rw [hv']
          _ = 0 := by rw [hmul', smul_zero]
      have hN12 : N.a12 = 0 := by
        simp [hN_conj, hU12, h12]
      have hN21 : N.a21 = 0 := by
        simp [hN_conj, hU21, h21]
      have hN_eq : N = ⟨N.a11, 0, 0, N.a22⟩ := by
        ext <;> simp [hN12, hN21]
      apply hnonprim
      refine ⟨N.a11, N.a22, ?_, ?_, hN_eq⟩
      · have := congrArg BimoduleMatrix.a11 hN_sq
        simpa [sq] using this
      · have := congrArg BimoduleMatrix.a22 hN_sq
        simpa [sq] using this
    refine ⟨((U⁻¹).1.a12, (U⁻¹).1.a21), ?_, hhom.1, hhom.2⟩
    intro hp0
    rcases hoff with h12 | h21
    · exact h12 (congrArg Prod.fst hp0)
    · exact h21 (congrArg Prod.snd hp0)

end CoupledHomogeneous

section SubalgebraM0

variable {A₁ A₂ M : Type*}
variable [NormedRing A₁] [NormedAlgebra ℂ A₁] [CompleteSpace A₁]
variable [NormedRing A₂] [NormedAlgebra ℂ A₂] [CompleteSpace A₂]
variable [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
variable [Module A₁ M] [IsBoundedSMul A₁ M] [IsScalarTower ℂ A₁ M]
variable [Module A₂ᵐᵒᵖ M] [IsBoundedSMul A₂ᵐᵒᵖ M] [IsScalarTower ℂ A₂ᵐᵒᵖ M]
variable [SMulCommClass A₁ A₂ᵐᵒᵖ M]

/-- The upper-triangular commutant subalgebra
$$\mathcal{M}_0 = \left\{\begin{bmatrix} u_1 & u_2 \\ 0 & u_4 \end{bmatrix} :
u_1 a = a u_1,\; b u_4 = u_4 b\right\} \subseteq \mathcal{M}$$
formed with the trivial lower-left bimodule $K = \mathrm{PUnit}$. -/
@[expose, nolint defsWithUnderscore]
def commutantUpperSubalgebra (a : A₁) (b : A₂) :
    Subalgebra ℂ (BimoduleMatrix A₁ M PUnit.{1} A₂) where
  carrier := {U | Commute U.a11 a ∧ Commute b U.a22}
  mul_mem' {U V} hU hV := ⟨hU.1.mul_left hV.1, hU.2.mul_right hV.2⟩
  one_mem' := ⟨Commute.one_left a, Commute.one_right b⟩
  add_mem' {U V} hU hV := ⟨hU.1.add_left hV.1, hU.2.add_right hV.2⟩
  zero_mem' := ⟨Commute.zero_left a, Commute.zero_right b⟩
  algebraMap_mem' z := by
    simp only [Set.mem_ofPred_eq, BimoduleMatrix.algebraMap_a11, BimoduleMatrix.algebraMap_a22]
    exact ⟨Algebra.commutes z a, (Algebra.commutes z b).symm⟩

omit [CompleteSpace A₁] [CompleteSpace A₂] [CompleteSpace M]
  [IsBoundedSMul A₁ M] [IsBoundedSMul A₂ᵐᵒᵖ M] in
@[simp]
theorem mem_commutantUpperSubalgebra_iff {a : A₁} {b : A₂}
    {U : BimoduleMatrix A₁ M PUnit.{1} A₂} :
    U ∈ commutantUpperSubalgebra (M := M) a b ↔ Commute U.a11 a ∧ Commute b U.a22 := by
  simp [commutantUpperSubalgebra, Set.mem_ofPred_eq]

omit [CompleteSpace A₁] [CompleteSpace A₂] [CompleteSpace M]
  [IsBoundedSMul A₁ M] [IsBoundedSMul A₂ᵐᵒᵖ M] in
/-- **Lemma**: A matrix $U = \begin{bmatrix} u_1 & u_2 \\ 0 & u_4 \end{bmatrix}
\in \mathcal{M}_0$ commutes with $N_0^+ = \mathrm{diag}(a, b)$ if and only if $u_2$ solves
the homogeneous Sylvester equation $a u_2 = u_2 b$. -/
theorem commute_posDiagMatrix_iff_hom_sylvester {a : A₁} {b : A₂}
    (U : commutantUpperSubalgebra (M := M) a b) :
    Commute (U : BimoduleMatrix A₁ M PUnit.{1} A₂) (posDiagMatrix a b) ↔
      a • U.1.a12 = U.1.a12 <• b := by
  rcases U with ⟨U, hU⟩
  rw [mem_commutantUpperSubalgebra_iff] at hU
  constructor
  · intro h
    have h12 := congrArg BimoduleMatrix.a12 h
    simpa using h12.symm
  · intro h
    ext
    · simpa using hU.1.eq
    · simpa using h.symm
    · simpa using hU.2.symm.eq

/-- **Theorem**: Let $a \in A_1$ and $b \in A_2$ satisfy
$\sigma_{\mathbb{C}}(a) \cup \sigma_{\mathbb{C}}(b) \subset \mathbb{H}_r$ (generalizing the
paper's intersecting-spectrum regime $\sigma_{\mathbb{C}}(a) \cap \sigma_{\mathbb{C}}(b) \neq
\emptyset$). The following statements are equivalent:
- (a) There exists a nonzero solution $x \in M$ to $ax = xb$.
- (b) There exists a nonprimary square root for $N_0^2$ similar to $N_0^-$.
- (c) There exists $U \in \mathcal{M}_0$ that is not block-diagonal ($U_{12} \neq 0$) and
  commutes with $N_0^+$. -/
theorem exists_nontrivial_hom_sylvester_tfae {a : A₁} {b : A₂}
    (ha : spectrum ℂ a ⊆ openRightHalfPlane) (hb : spectrum ℂ b ⊆ openRightHalfPlane) :
    List.TFAE [
      ∃ x : M, x ≠ 0 ∧ a • x = x <• b,
      ∃ N ∈ similarSquareRoots (M := M) (K := PUnit.{1}) a b, ¬IsPrimarySquareRoot a b N,
      ∃ U : commutantUpperSubalgebra (M := M) a b,
        U.1.a12 ≠ 0 ∧ Commute (U : BimoduleMatrix A₁ M PUnit.{1} A₂) (posDiagMatrix a b)
    ] := by
  let : IsBoundedSMul A₂ PUnit.{1} :=
    { dist_smul_pair' := fun _ _ _ ↦ by simp, dist_pair_smul' := fun _ _ _ ↦ by simp }
  let : IsBoundedSMul A₁ᵐᵒᵖ PUnit.{1} :=
    { dist_smul_pair' := fun _ _ _ ↦ by simp, dist_pair_smul' := fun _ _ _ ↦ by simp }
  tfae_have 1 ↔ 2 := by
    rw [← exists_nontrivial_coupled_hom_iff_exists_nonprimary_sqrt (K := PUnit.{1}) ha hb]
    constructor
    · rintro ⟨x, hx0, hx⟩
      exact ⟨(x, PUnit.unit), fun h ↦ hx0 (congrArg Prod.fst h), hx, rfl⟩
    · rintro ⟨⟨x, _⟩, hp0, hx, _⟩
      exact ⟨x, fun hx0 ↦ hp0 (by ext; simp [hx0]), hx⟩
  tfae_have 1 ↔ 3 := by
    constructor
    · rintro ⟨x, hx0, hx⟩
      let U : commutantUpperSubalgebra (M := M) a b :=
        ⟨⟨1, x, PUnit.unit, 1⟩, by simp⟩
      refine ⟨U, hx0, ?_⟩
      rw [commute_posDiagMatrix_iff_hom_sylvester]
      exact hx
    · rintro ⟨U, hU12, hcomm⟩
      rw [commute_posDiagMatrix_iff_hom_sylvester] at hcomm
      exact ⟨U.1.a12, hU12, hcomm⟩
  tfae_finish

end SubalgebraM0

end Papers.arxiv_2605_13419
