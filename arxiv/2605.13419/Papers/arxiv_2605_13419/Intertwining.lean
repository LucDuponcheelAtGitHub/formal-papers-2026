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

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.MulAction

/-!
# Generalized Intertwining Formulation of the Sylvester Equation

This module formalizes Section 2.2 of Bogdan D. Djordjević,
*Solving the Sylvester equation in Banach modules* (`arXiv:2605.13419`), covering the
singular homogeneous example (`Example 2.1`), the reduction of $ax - xb = c$ to the
generalized intertwining problem $az = wb$ (`Lemma 2.3`), the sets
$\Omega$, $\Omega_0$, and $\Omega_c$, and `Corollary 2.1`.

## Main declarations

- `Papers.arxiv_2605_13419.singular_homogeneous_sylvester_unique_trivial`: singular
  homogeneous Sylvester equation $ax = xb$ with $\sigma(a) \cap \sigma(b) = \{\lambda\}$
  whose only solution is $x = 0$ (`Example 2.1`).
- `Papers.arxiv_2605_13419.exists_sylvester_iff_exists_decomp` and
  `Papers.arxiv_2605_13419.particular_solution_of_decomp`: equivalence of solvability of
  $ax - xb = c$ with the decomposition $c = c_1 - c_2$, $(c_1 + y)b = a(c_2 + y)$ and the
  particular solution $x = a^{-1}(c_1 + y) = (c_2 + y)b^{-1}$ (`Lemma 2.3`).
- `Papers.arxiv_2605_13419.intertwiningSet`, `Papers.arxiv_2605_13419.diagIntertwiningSet`,
  and `Papers.arxiv_2605_13419.shiftedIntertwiningSet`: the sets $\Omega$, $\Omega_0$, and
  $\Omega_c$.
- `Papers.arxiv_2605_13419.exists_sylvester_iff_shiftedIntertwiningSet_nonempty`: solvability
  of $ax - xb = c$ if and only if $\Omega_c \neq \emptyset$ (`Corollary 2.1`).

## Source correspondence

- `Sylvester_equation_in_Banach_bimodules.tex:185-190` (Example 2.1):
  `singular_homogeneous_sylvester_unique_trivial`.
- `Sylvester_equation_in_Banach_bimodules.tex:193-208` (Lemma 2.3):
  `exists_sylvester_iff_exists_decomp`, `particular_solution_of_decomp`.
- `Sylvester_equation_in_Banach_bimodules.tex:214-225` (Corollary 2.1):
  `intertwiningSet`, `diagIntertwiningSet`, `shiftedIntertwiningSet`,
  `exists_sylvester_iff_shiftedIntertwiningSet_nonempty`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_13419

open scoped RightActions

section ExampleHomogeneous

variable {A₁ A₂ M : Type*}
variable [NormedRing A₁] [NormedAlgebra ℂ A₁]
variable [NormedRing A₂] [NormedAlgebra ℂ A₂] [Nontrivial A₂]
variable [NormedAddCommGroup M] [NormedSpace ℂ M]
variable [Module A₁ M] [IsScalarTower ℂ A₁ M]
variable [Module A₂ᵐᵒᵖ M] [IsScalarTower ℂ A₂ᵐᵒᵖ M]

/-- **Example 2.1**: In a complex Banach $(A_1, A_2)$-bimodule $M$ over nontrivial unital
complex Banach algebras, if $b = \lambda \cdot 1_{A_2}$ and $a - \lambda \cdot 1_{A_1}$ is
singular in $A_1$ while acting injectively on $M$, then $\sigma_{\mathbb{C}}(a) \cap
\sigma_{\mathbb{C}}(b) = \{\lambda\}$ and the singular homogeneous Sylvester equation
$ax = xb$ admits only the trivial solution $x = 0$. -/
theorem singular_homogeneous_sylvester_unique_trivial {a : A₁} {lam : ℂ}
    (hsing : ¬IsUnit (a - lam • (1 : A₁)))
    (hinj : ∀ x : M, (a - lam • (1 : A₁)) • x = 0 → x = 0) :
    spectrum ℂ a ∩ spectrum ℂ (lam • (1 : A₂)) = {lam} ∧
      ∀ x : M, a • x = x <• (lam • (1 : A₂)) → x = 0 := by
  have hspec_b : spectrum ℂ (lam • (1 : A₂)) = {lam} := by
    ext z
    rw [Set.mem_singleton_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, ← sub_smul]
    constructor
    · intro hnot
      by_contra hne
      have hunit : IsUnit ((z - lam) • (1 : A₂)) :=
        ⟨⟨(z - lam) • (1 : A₂), (z - lam)⁻¹ • (1 : A₂),
          by rw [smul_mul_smul_comm, mul_inv_cancel₀ (sub_ne_zero.mpr hne), one_mul, one_smul],
          by rw [smul_mul_smul_comm, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_mul, one_smul]⟩,
          rfl⟩
      exact hnot hunit
    · rintro rfl
      rw [sub_self, zero_smul]
      exact not_isUnit_zero
  have hmem_a : lam ∈ spectrum ℂ a := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    intro hunit
    have hneg : IsUnit (-(lam • (1 : A₁) - a)) := hunit.neg
    rw [neg_sub] at hneg
    exact hsing hneg
  refine ⟨?_, ?_⟩
  · rw [hspec_b]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hmem_a, h⟩⟩
  · intro x hx
    apply hinj x
    rw [sub_smul, smul_assoc, one_smul, sub_eq_zero]
    have hright : x <• (lam • (1 : A₂)) = lam • x := by
      rw [MulOpposite.op_smul, smul_assoc, MulOpposite.op_one, one_smul]
    rwa [hright] at hx

end ExampleHomogeneous

section Decomposition

variable {A₁ A₂ M : Type*}
variable [Ring A₁] [Ring A₂] [AddCommGroup M]
variable [Module A₁ M] [Module A₂ᵐᵒᵖ M] [SMulCommClass A₁ A₂ᵐᵒᵖ M]

/-- **Lemma — Part 1**: For invertible $a \in A_1$ and
$b \in A_2$, the Sylvester equation $ax - xb = c$ is solvable in $M$ if and only if there
exist $c_1, c_2, y \in M$ such that $c = c_1 - c_2$ and $(c_1 + y)b = a(c_2 + y)$. -/
theorem exists_sylvester_iff_exists_decomp {a : A₁ˣ} {b : A₂ˣ} {c : M} :
    (∃ x : M, (a : A₁) • x - x <• (b : A₂) = c) ↔
      ∃ c₁ c₂ y : M, c = c₁ - c₂ ∧ (c₁ + y) <• (b : A₂) = (a : A₁) • (c₂ + y) := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(a : A₁) • x, x <• (b : A₂), 0, rfl, ?_⟩
    rw [add_zero, add_zero, smul_comm (a : A₁)]
  · rintro ⟨c₁, c₂, y, rfl, hrel⟩
    refine ⟨(↑a⁻¹ : A₁) • (c₁ + y), ?_⟩
    have hmul : (a : A₁) • ((↑a⁻¹ : A₁) • (c₁ + y)) = c₁ + y := by
      rw [← mul_smul, Units.mul_inv, one_smul]
    have hright : ((↑a⁻¹ : A₁) • (c₁ + y)) <• (b : A₂) = c₂ + y := by
      calc
        ((↑a⁻¹ : A₁) • (c₁ + y)) <• (b : A₂) =
            (↑a⁻¹ : A₁) • ((c₁ + y) <• (b : A₂)) :=
          (smul_comm (↑a⁻¹ : A₁) (MulOpposite.op (b : A₂)) (c₁ + y)).symm
        _ = (↑a⁻¹ : A₁) • ((a : A₁) • (c₂ + y)) := by rw [hrel]
        _ = c₂ + y := by rw [← mul_smul, Units.inv_mul, one_smul]
    rw [hmul, hright]
    abel

/-- **Lemma — Part 2**: When $c = c_1 - c_2$ and
$(c_1 + y)b = a(c_2 + y)$ with $a, b$ invertible, the expressions $a^{-1}(c_1 + y)$ and
$(c_2 + y)b^{-1}$ coincide and define a particular solution to $ax - xb = c$. -/
theorem particular_solution_of_decomp {a : A₁ˣ} {b : A₂ˣ} {c c₁ c₂ y : M}
    (hc : c = c₁ - c₂) (hrel : (c₁ + y) <• (b : A₂) = (a : A₁) • (c₂ + y)) :
    (↑a⁻¹ : A₁) • (c₁ + y) = (c₂ + y) <• (↑b⁻¹ : A₂) ∧
      (a : A₁) • ((↑a⁻¹ : A₁) • (c₁ + y)) - ((↑a⁻¹ : A₁) • (c₁ + y)) <• (b : A₂) = c := by
  have heq : (↑a⁻¹ : A₁) • (c₁ + y) = (c₂ + y) <• (↑b⁻¹ : A₂) := by
    calc
      (↑a⁻¹ : A₁) • (c₁ + y) =
          (↑a⁻¹ : A₁) • (((c₁ + y) <• (b : A₂)) <• (↑b⁻¹ : A₂)) := by
        rw [← mul_smul, ← MulOpposite.op_mul, Units.mul_inv, MulOpposite.op_one, one_smul]
      _ = (↑a⁻¹ : A₁) • (((a : A₁) • (c₂ + y)) <• (↑b⁻¹ : A₂)) := by rw [hrel]
      _ = ((↑a⁻¹ : A₁) • ((a : A₁) • (c₂ + y))) <• (↑b⁻¹ : A₂) :=
        smul_comm (↑a⁻¹ : A₁) (MulOpposite.op (↑b⁻¹ : A₂)) ((a : A₁) • (c₂ + y))
      _ = (c₂ + y) <• (↑b⁻¹ : A₂) := by rw [← mul_smul, Units.inv_mul, one_smul]
  refine ⟨heq, ?_⟩
  have h1 : (a : A₁) • ((↑a⁻¹ : A₁) • (c₁ + y)) = c₁ + y := by
    rw [← mul_smul, Units.mul_inv, one_smul]
  have h2 : ((↑a⁻¹ : A₁) • (c₁ + y)) <• (b : A₂) = c₂ + y := by
    rw [heq, ← mul_smul, ← MulOpposite.op_mul, Units.inv_mul, MulOpposite.op_one, one_smul]
  rw [h1, h2, hc]
  abel

end Decomposition

section OmegaSets

variable {A₁ A₂ M : Type*} [SMul A₁ M] [SMul A₂ᵐᵒᵖ M]

/-- The generalized intertwining solution set $\Omega = \{(z, w) \in M \times M : az = wb\}$. -/
@[expose, nolint defsWithUnderscore]
def intertwiningSet (a : A₁) (b : A₂) : Set (M × M) :=
  {p : M × M | a • p.1 = p.2 <• b}

/-- Unfolding lemma for `intertwiningSet`. -/
theorem intertwiningSet_def (a : A₁) (b : A₂) :
    intertwiningSet a b = {p : M × M | a • p.1 = p.2 <• b} :=
  rfl

@[simp]
theorem mem_intertwiningSet_iff {a : A₁} {b : A₂} {p : M × M} :
    p ∈ intertwiningSet a b ↔ a • p.1 = p.2 <• b :=
  Iff.rfl

/-- The diagonal subset $\Omega_0 = \{(z, w) \in \Omega : w - z = 0\}$ corresponding to the
homogeneous Sylvester equation $az = zb$. -/
@[expose, nolint defsWithUnderscore]
def diagIntertwiningSet [Sub M] [Zero M] (a : A₁) (b : A₂) : Set (M × M) :=
  {p : M × M | p ∈ intertwiningSet a b ∧ p.2 - p.1 = 0}

/-- Unfolding lemma for `diagIntertwiningSet`. -/
theorem diagIntertwiningSet_def [Sub M] [Zero M] (a : A₁) (b : A₂) :
    diagIntertwiningSet a b = {p : M × M | p ∈ intertwiningSet a b ∧ p.2 - p.1 = 0} :=
  rfl

@[simp]
theorem mem_diagIntertwiningSet_iff [AddGroup M] {a : A₁} {b : A₂} {p : M × M} :
    p ∈ diagIntertwiningSet a b ↔ p.2 = p.1 ∧ a • p.1 = p.1 <• b := by
  simp only [diagIntertwiningSet, Set.mem_ofPred_eq, mem_intertwiningSet_iff, sub_eq_zero]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h2 ▸ h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h2 ▸ h1, h2⟩⟩

/-- The shifted intertwining set $\Omega_c = \{(z, w) \in \Omega : w - z = c\}$. -/
@[expose, nolint defsWithUnderscore]
def shiftedIntertwiningSet [Sub M] (a : A₁) (b : A₂) (c : M) : Set (M × M) :=
  {p : M × M | p ∈ intertwiningSet a b ∧ p.2 - p.1 = c}

/-- Unfolding lemma for `shiftedIntertwiningSet`. -/
theorem shiftedIntertwiningSet_def [Sub M] (a : A₁) (b : A₂) (c : M) :
    shiftedIntertwiningSet a b c = {p : M × M | p ∈ intertwiningSet a b ∧ p.2 - p.1 = c} :=
  rfl

@[simp]
theorem mem_shiftedIntertwiningSet_iff [Sub M] {a : A₁} {b : A₂} {c : M} {p : M × M} :
    p ∈ shiftedIntertwiningSet a b c ↔ a • p.1 = p.2 <• b ∧ p.2 - p.1 = c :=
  Iff.rfl

end OmegaSets

section CorollaryOmega

variable {A₁ A₂ M : Type*}
variable [Ring A₁] [Ring A₂] [AddCommGroup M]
variable [Module A₁ M] [Module A₂ᵐᵒᵖ M] [SMulCommClass A₁ A₂ᵐᵒᵖ M]

/-- **Corollary 2.1**: For invertible $a \in A_1$ and $b \in A_2$, the Sylvester equation
$ax - xb = c$ admits a particular solution in $M$ if and only if $\Omega_c \neq \emptyset$. -/
theorem exists_sylvester_iff_shiftedIntertwiningSet_nonempty {a : A₁ˣ} {b : A₂ˣ} {c : M} :
    (∃ x : M, (a : A₁) • x - x <• (b : A₂) = c) ↔
      (shiftedIntertwiningSet (a : A₁) (b : A₂) c).Nonempty := by
  rw [exists_sylvester_iff_exists_decomp]
  constructor
  · rintro ⟨c₁, c₂, y, rfl, hrel⟩
    refine ⟨(c₂ + y, c₁ + y), ?_⟩
    simp only [mem_shiftedIntertwiningSet_iff]
    refine ⟨hrel.symm, ?_⟩
    abel
  · rintro ⟨⟨z, w⟩, hzw, hdiff⟩
    refine ⟨w, z, 0, hdiff.symm, ?_⟩
    simpa only [add_zero] using hzw.symm

end CorollaryOmega

end Papers.arxiv_2605_13419
