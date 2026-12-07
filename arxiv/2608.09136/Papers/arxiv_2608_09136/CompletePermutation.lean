module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Telveenus, "Permutation Polynomials over
   Z_n and T-quaternion Rings", arXiv:2608.09136 (v2), https://arxiv.org/abs/2608.09136.
   Original paper copyright (c) 2026 A. Telveenus, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   licensors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.PermutationPolynomial

/-!
# Complete Permutation Polynomials and Low-Degree Polynomial Equivalences

This module develops the general polynomial infrastructure inside `namespace TQuaternion` for
Sections 3 and 4 of A. Telveenus, *"Permutation Polynomials over $\mathbb{Z}_n$ and T-quaternion
Rings"* (`arXiv:2608.09136v2`):

1. **Complete permutation polynomials (`TQuaternion.IsCompletePermutation`)**: univariate
   polynomials $f \in R[X]$ over a semiring $R$ such that both $f(X)$ and $f(X) + X$ are
   permutation polynomials (`Polynomial.IsPermutation`), together with transport across ring
   isomorphisms and product rings, constant-shift invariance, affine permutation and complete
   permutation criteria, and square-zero nilpotent quadratic permutations $\eta X^2 + X$.
2. **Low-degree coefficient equivalences and constant-term divisibility**: canonical equivalences
   for polynomials of exact natural degree $1$, $2$, and $3$ (`linearPolyEquiv`,
   `quadraticPolyEquiv`, `cubicPolyEquiv`), affine and homogeneous linear enumerations, and
   general factorization and $|R|$-divisibility of degree-$d$ permutation and complete permutation
   polynomial counts.

## Main declarations

- `TQuaternion.IsCompletePermutation`, `TQuaternion.isCompletePermutation_iff`,
  `TQuaternion.isPermutation_prod_iff`, `TQuaternion.isCompletePermutation_prod_iff`,
  `TQuaternion.isPermutation_add_C_iff`, `TQuaternion.isCompletePermutation_add_C_iff`,
  `TQuaternion.isPermutation_C_mul_X_add_C_iff`,
  `TQuaternion.isCompletePermutation_C_mul_X_add_C_iff`,
  `TQuaternion.isPermutation_C_mul_X_sq_add_X_of_sq_eq_zero`: complete permutation polynomials and
  structural criteria.
- `TQuaternion.coeff_ne_zero_of_natDegree_eq`, `TQuaternion.natDegree_C_mul_X_add_C_eq_one`,
  `TQuaternion.natDegree_quadratic_eq_two`, `TQuaternion.natDegree_cubic_eq_three`,
  `TQuaternion.linearPolyEquiv`, `TQuaternion.quadraticPolyEquiv`, `TQuaternion.cubicPolyEquiv`:
  degree-$1, 2, 3$ coefficient equivalences.
- `TQuaternion.natCard_linear_isPermutation`, `TQuaternion.natCard_linear_isCompletePermutation`,
  `TQuaternion.natCard_homog_linear_isCompletePermutation`,
  `TQuaternion.natCard_natDegree_isPermutation_eq_mul`,
  `TQuaternion.natCard_natDegree_isCompletePermutation_eq_mul`,
  `TQuaternion.natCard_dvd_natCard_natDegree_isPermutation`,
  `TQuaternion.natCard_dvd_natCard_natDegree_isCompletePermutation`: general affine enumeration and
  constant-term divisibility.

## Source correspondence

- Section 3 (`T-quaternions.tex`, lines 159–167, 194–203):
  `TQuaternion.IsCompletePermutation`, `TQuaternion.isPermutation_C_mul_X_add_C_iff`,
  `TQuaternion.isCompletePermutation_C_mul_X_add_C_iff`,
  `TQuaternion.natCard_linear_isPermutation`, `TQuaternion.natCard_linear_isCompletePermutation`,
  `TQuaternion.natCard_homog_linear_isCompletePermutation`.
- Section 4 (`T-quaternions.tex`, lines 250–258, 324):
  `TQuaternion.isPermutation_add_C_iff`, `TQuaternion.isCompletePermutation_add_C_iff`,
  `TQuaternion.linearPolyEquiv`, `TQuaternion.quadraticPolyEquiv`, `TQuaternion.cubicPolyEquiv`,
  `TQuaternion.natCard_dvd_natCard_natDegree_isPermutation`,
  `TQuaternion.natCard_dvd_natCard_natDegree_isCompletePermutation`.
-/

@[expose] public section

open scoped Polynomial
open Polynomial

namespace Papers.«arxiv_2608_09136»

namespace TQuaternion

section Semiring

variable {R : Type*} [Semiring R]

/-- A univariate polynomial $f \in R[X]$ over a semiring $R$ is a **complete permutation
polynomial** if both $f(X)$ and $f(X) + X$ are permutation polynomials of $R$. -/
def IsCompletePermutation (f : R[X]) : Prop :=
  f.IsPermutation ∧ (f + X).IsPermutation

/-- Definitional unfolding of `TQuaternion.IsCompletePermutation`. -/
theorem isCompletePermutation_def (f : R[X]) :
    IsCompletePermutation f = (f.IsPermutation ∧ (f + X).IsPermutation) :=
  rfl

/-- Equivalence characterization of `TQuaternion.IsCompletePermutation`. -/
@[grind =]
theorem isCompletePermutation_iff {f : R[X]} :
    IsCompletePermutation f ↔ f.IsPermutation ∧ (f + X).IsPermutation :=
  Iff.rfl

/-- Every complete permutation polynomial is a permutation polynomial. -/
theorem IsCompletePermutation.isPermutation {f : R[X]} (hf : IsCompletePermutation f) :
    f.IsPermutation :=
  hf.1

/-- Adding $X$ to a complete permutation polynomial yields a permutation polynomial. -/
theorem IsCompletePermutation.add_X {f : R[X]} (hf : IsCompletePermutation f) :
    (f + X).IsPermutation :=
  hf.2

/-- Transporting `TQuaternion.IsCompletePermutation` across a ring isomorphism
$e : R \simeq+* S$. -/
theorem isCompletePermutation_map_iff_of_ringEquiv {S : Type*} [Semiring S]
    (e : R ≃+* S) {f : R[X]} :
    IsCompletePermutation (f.map (e : R →+* S)) ↔ IsCompletePermutation f := by
  rw [isCompletePermutation_iff, isCompletePermutation_iff,
    ← Polynomial.map_X (e : R →+* S), ← Polynomial.map_add,
    isPermutation_map_iff_of_ringEquiv e, isPermutation_map_iff_of_ringEquiv e]

private lemma eval_fst_eq_eval_map {S : Type*} [Semiring S] (f : (R × S)[X]) (p : R × S) :
    (f.eval p).1 = (f.map (RingHom.fst R S)).eval p.1 := by
  change RingHom.fst R S (f.eval p) = (f.map (RingHom.fst R S)).eval (RingHom.fst R S p)
  rw [eval_map, eval_eq_sum_range, eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow]

private lemma eval_snd_eq_eval_map {S : Type*} [Semiring S] (f : (R × S)[X]) (p : R × S) :
    (f.eval p).2 = (f.map (RingHom.snd R S)).eval p.2 := by
  change RingHom.snd R S (f.eval p) = (f.map (RingHom.snd R S)).eval (RingHom.snd R S p)
  rw [eval_map, eval_eq_sum_range, eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow]

/-- Over a product of semirings $R \times S$, a polynomial $f \in (R \times S)[X]$ is a permutation
polynomial if and only if both coordinate projections $f_1 \in R[X]$ and $f_2 \in S[X]$ are
permutation polynomials. -/
theorem isPermutation_prod_iff {S : Type*} [Semiring S] {f : (R × S)[X]} :
    f.IsPermutation ↔
      (f.map (RingHom.fst R S)).IsPermutation ∧ (f.map (RingHom.snd R S)).IsPermutation := by
  rw [isPermutation_iff, isPermutation_iff, isPermutation_iff]
  have heval : (fun p : R × S ↦ f.eval p) =
      Prod.map (fun r : R ↦ (f.map (RingHom.fst R S)).eval r)
        (fun s : S ↦ (f.map (RingHom.snd R S)).eval s) := by
    ext p
    · exact eval_fst_eq_eval_map f p
    · exact eval_snd_eq_eval_map f p
  rw [heval]
  refine ⟨fun h ↦ ⟨⟨fun r₁ r₂ hr ↦ ?_, fun y ↦ ?_⟩, ⟨fun s₁ s₂ hs ↦ ?_, fun z ↦ ?_⟩⟩,
    fun ⟨h₁, h₂⟩ ↦ h₁.prodMap h₂⟩
  · exact congrArg Prod.fst (@h.1 (r₁, 0) (r₂, 0) (Prod.ext hr rfl))
  · obtain ⟨p, hp⟩ := h.2 (y, 0)
    exact ⟨p.1, congrArg Prod.fst hp⟩
  · exact congrArg Prod.snd (@h.1 (0, s₁) (0, s₂) (Prod.ext rfl hs))
  · obtain ⟨p, hp⟩ := h.2 (0, z)
    exact ⟨p.2, congrArg Prod.snd hp⟩

/-- Over a product of semirings $R \times S$, a polynomial $f \in (R \times S)[X]$ is a complete
permutation polynomial if and only if both coordinate projections are complete permutation
polynomials. -/
theorem isCompletePermutation_prod_iff {S : Type*} [Semiring S] {f : (R × S)[X]} :
    IsCompletePermutation f ↔
      IsCompletePermutation (f.map (RingHom.fst R S)) ∧
        IsCompletePermutation (f.map (RingHom.snd R S)) := by
  rw [isCompletePermutation_iff, isCompletePermutation_iff, isCompletePermutation_iff,
    isPermutation_prod_iff, isPermutation_prod_iff, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_add, Polynomial.map_X]
  exact and_and_and_comm

/-- Over any semiring $R$, the linear monomial $a X \in R[X]$ is a permutation polynomial if and
only if $a \in R^\times$. -/
@[simp]
theorem isPermutation_C_mul_X_iff {a : R} : (C a * X : R[X]).IsPermutation ↔ IsUnit a := by
  refine ⟨fun h ↦ ?_, IsUnit.isPermutation_C_mul_X⟩
  have heval : ∀ x : R, (C a * X : R[X]).eval x = a * x := fun x ↦ by
    rw [← pow_one X, C_mul_X_pow_eq_monomial, eval_monomial, pow_one]
  rw [isPermutation_iff] at h
  obtain ⟨b, hab⟩ := h.2 1
  dsimp only at hab
  rw [heval] at hab
  have hba : b * a = 1 := by
    apply h.1
    change (C a * X : R[X]).eval (b * a) = (C a * X : R[X]).eval 1
    rw [heval, heval, ← mul_assoc, hab, one_mul, mul_one]
  exact ⟨⟨a, b, hab, hba⟩, rfl⟩

/-- Over any semiring $R$, the linear monomial $a X \in R[X]$ is a complete permutation polynomial
if and only if both $a$ and $a + 1$ are units in $R$. -/
@[simp]
theorem isCompletePermutation_C_mul_X_iff {a : R} :
    IsCompletePermutation (C a * X : R[X]) ↔ IsUnit a ∧ IsUnit (a + 1) := by
  have hadd : (C a * X + X : R[X]) = C (a + 1) * X := by
    rw [C_add, C_1, add_mul, one_mul]
  rw [isCompletePermutation_iff, hadd, isPermutation_C_mul_X_iff, isPermutation_C_mul_X_iff]

end Semiring

section Ring

variable {R : Type*} [Ring R]

/-- Shifting a polynomial by a constant $c \in R$ preserves `Polynomial.IsPermutation`. -/
@[simp]
theorem isPermutation_add_C_iff {f : R[X]} (c : R) :
    (f + C c).IsPermutation ↔ f.IsPermutation := by
  rw [isPermutation_iff, isPermutation_iff]
  have hfn : (fun x : R ↦ (f + C c).eval x) = Equiv.addRight c ∘ fun x : R ↦ f.eval x := by
    ext x
    simp
  rw [hfn]
  exact (Equiv.addRight c).comp_bijective _

/-- Shifting a polynomial by a constant $c \in R$ preserves `TQuaternion.IsCompletePermutation`. -/
@[simp]
theorem isCompletePermutation_add_C_iff {f : R[X]} (c : R) :
    IsCompletePermutation (f + C c) ↔ IsCompletePermutation f := by
  rw [isCompletePermutation_iff, isCompletePermutation_iff, isPermutation_add_C_iff,
    add_right_comm f (C c) X, isPermutation_add_C_iff]

/-- Over any ring $R$, the affine polynomial $a X + b \in R[X]$ is a permutation polynomial if and
only if $a \in R^\times$. -/
theorem isPermutation_C_mul_X_add_C_iff {a b : R} :
    (C a * X + C b : R[X]).IsPermutation ↔ IsUnit a := by
  rw [isPermutation_add_C_iff, isPermutation_C_mul_X_iff]

/-- Over any ring $R$, the affine polynomial $a X + b \in R[X]$ is a complete permutation
polynomial if and only if both $a$ and $a + 1$ are units in $R$. -/
theorem isCompletePermutation_C_mul_X_add_C_iff {a b : R} :
    IsCompletePermutation (C a * X + C b : R[X]) ↔ IsUnit a ∧ IsUnit (a + 1) := by
  rw [isCompletePermutation_add_C_iff, isCompletePermutation_C_mul_X_iff]

end Ring

section NilpotentQuadratic

/-- Over any commutative ring $R$, if $\eta \in R$ satisfies $\eta^2 = 0$, then $\eta X^2 + X$ is a
permutation polynomial of $R$ with explicit two-sided polynomial inverse
$y \mapsto y - \eta y^2$. -/
theorem isPermutation_C_mul_X_sq_add_X_of_sq_eq_zero {R : Type*} [CommRing R] {η : R}
    (hη : η ^ 2 = 0) : (C η * X ^ 2 + X : R[X]).IsPermutation := by
  rw [isPermutation_iff]
  refine Function.bijective_iff_has_inverse.mpr ⟨fun y ↦ y - η * y ^ 2, fun x ↦ ?_, fun y ↦ ?_⟩
  · simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linear_combination (-(η * x ^ 4) - 2 * x ^ 3) * hη
  · simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linear_combination (η * y ^ 4 - 2 * y ^ 3) * hη

end NilpotentQuadratic

section DegreeEquiv

variable {R : Type*} [Semiring R]

/-- If $f \in R[X]$ has positive natural degree $d \ge 1$, its degree-$d$ coefficient is nonzero. -/
theorem coeff_ne_zero_of_natDegree_eq {f : R[X]} {d : ℕ} (hd : 1 ≤ d)
    (hf : f.natDegree = d) : f.coeff d ≠ 0 := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hf
    omega
  simpa [leadingCoeff, hf] using leadingCoeff_ne_zero.mpr hf0

/-- Over any semiring $R$, $a X + b \in R[X]$ with $a \ne 0$ has natural degree $1$. -/
theorem natDegree_C_mul_X_add_C_eq_one {a : R} (ha : a ≠ 0) (b : R) :
    (C a * X + C b : R[X]).natDegree = 1 := by
  have heq : (C a * X + C b : R[X]) = monomial 1 a + monomial 0 b := by
    rw [← C_mul_X_pow_eq_monomial, pow_one, monomial_zero_left]
  apply le_antisymm
  · rw [heq]
    exact (natDegree_add_le _ _).trans
      (max_le (natDegree_monomial_le a) ((natDegree_monomial_le b).trans (Nat.zero_le 1)))
  · refine le_natDegree_of_ne_zero ?_
    simpa [heq] using ha

/-- Over any semiring $R$, $a X^2 + b X + c \in R[X]$ with $a \ne 0$ has natural degree $2$. -/
theorem natDegree_quadratic_eq_two {a : R} (ha : a ≠ 0) (b c : R) :
    (C a * X ^ 2 + C b * X + C c : R[X]).natDegree = 2 := by
  have heq : (C a * X ^ 2 + C b * X + C c : R[X]) =
      monomial 2 a + monomial 1 b + monomial 0 c := by
    rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, pow_one, monomial_zero_left]
  apply le_antisymm
  · rw [heq]
    refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_monomial_le c).trans (by omega)))
    exact (natDegree_add_le _ _).trans
      (max_le (natDegree_monomial_le a) ((natDegree_monomial_le b).trans (by omega)))
  · refine le_natDegree_of_ne_zero ?_
    simpa [coeff_monomial] using ha

/-- Over any semiring $R$, $a X^3 + b X^2 + c X + d \in R[X]$ with $a \ne 0$ has natural degree
$3$. -/
theorem natDegree_cubic_eq_three {a : R} (ha : a ≠ 0) (b c d : R) :
    (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d : R[X]).natDegree = 3 := by
  have heq : (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d : R[X]) =
      monomial 3 a + monomial 2 b + monomial 1 c + monomial 0 d := by
    rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
      pow_one, monomial_zero_left]
  apply le_antisymm
  · rw [heq]
    refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_monomial_le d).trans (by omega)))
    refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_monomial_le c).trans (by omega)))
    exact (natDegree_add_le _ _).trans
      (max_le (natDegree_monomial_le a) ((natDegree_monomial_le b).trans (by omega)))
  · refine le_natDegree_of_ne_zero ?_
    simpa [coeff_monomial] using ha

variable (R) in
/-- Equivalence between polynomials $f \in R[X]$ of exact natural degree $1$ and coefficient pairs
$(a, b) \in (R \setminus \{0\}) \times R$ via $f \mapsto (f_1, f_0)$ and
$(a, b) \mapsto a X + b$. -/
noncomputable def linearPolyEquiv : {f : R[X] // f.natDegree = 1} ≃ {a : R // a ≠ 0} × R where
  toFun f := (⟨f.1.coeff 1, coeff_ne_zero_of_natDegree_eq le_rfl f.2⟩, f.1.coeff 0)
  invFun p := ⟨C p.1.1 * X + C p.2, natDegree_C_mul_X_add_C_eq_one p.1.2 p.2⟩
  left_inv f := by
    apply Subtype.ext
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · dsimp only
      have hf0 : f.1.coeff (n + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by rw [f.2]; omega)
      simp [hf0]
  right_inv p := by
    ext <;> simp

/-- Forward application of `TQuaternion.linearPolyEquiv`. -/
@[simp, grind =]
theorem linearPolyEquiv_apply (f : {f : R[X] // f.natDegree = 1}) :
    linearPolyEquiv R f =
      (⟨f.1.coeff 1, coeff_ne_zero_of_natDegree_eq le_rfl f.2⟩, f.1.coeff 0) := rfl

/-- Inverse application of `TQuaternion.linearPolyEquiv`. -/
@[simp, grind =]
theorem linearPolyEquiv_symm_apply (p : {a : R // a ≠ 0} × R) :
    (linearPolyEquiv R).symm p =
      ⟨C p.1.1 * X + C p.2, natDegree_C_mul_X_add_C_eq_one p.1.2 p.2⟩ := rfl

variable (R) in
/-- Equivalence between polynomials $f \in R[X]$ of exact natural degree $2$ and coefficient
triples $(a, b, c) \in (R \setminus \{0\}) \times R \times R$ via $f \mapsto (f_2, f_1, f_0)$ and
$(a, b, c) \mapsto a X^2 + b X + c$. -/
noncomputable def quadraticPolyEquiv :
    {f : R[X] // f.natDegree = 2} ≃ {a : R // a ≠ 0} × R × R where
  toFun f := (⟨f.1.coeff 2, coeff_ne_zero_of_natDegree_eq (by omega) f.2⟩,
    f.1.coeff 1, f.1.coeff 0)
  invFun p := ⟨C p.1.1 * X ^ 2 + C p.2.1 * X + C p.2.2,
    natDegree_quadratic_eq_two p.1.2 p.2.1 p.2.2⟩
  left_inv f := by
    apply Subtype.ext
    ext n
    rcases n with _ | _ | _ | n
    · simp
    · simp
    · simp
    · dsimp only
      have hf0 : f.1.coeff (n + 3) = 0 := coeff_eq_zero_of_natDegree_lt (by rw [f.2]; omega)
      simp [hf0]
  right_inv p := by
    refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ ?_) <;> simp

/-- Forward application of `TQuaternion.quadraticPolyEquiv`. -/
@[simp, grind =]
theorem quadraticPolyEquiv_apply (f : {f : R[X] // f.natDegree = 2}) :
    quadraticPolyEquiv R f =
      (⟨f.1.coeff 2, coeff_ne_zero_of_natDegree_eq (by omega) f.2⟩,
        f.1.coeff 1, f.1.coeff 0) := rfl

/-- Inverse application of `TQuaternion.quadraticPolyEquiv`. -/
@[simp, grind =]
theorem quadraticPolyEquiv_symm_apply (p : {a : R // a ≠ 0} × R × R) :
    (quadraticPolyEquiv R).symm p =
      ⟨C p.1.1 * X ^ 2 + C p.2.1 * X + C p.2.2,
        natDegree_quadratic_eq_two p.1.2 p.2.1 p.2.2⟩ := rfl

variable (R) in
/-- Equivalence between polynomials $f \in R[X]$ of exact natural degree $3$ and coefficient
quadruples $(a, b, c, d) \in (R \setminus \{0\}) \times R \times R \times R$ via
$f \mapsto (f_3, f_2, f_1, f_0)$ and $(a, b, c, d) \mapsto a X^3 + b X^2 + c X + d$. -/
noncomputable def cubicPolyEquiv :
    {f : R[X] // f.natDegree = 3} ≃ {a : R // a ≠ 0} × R × R × R where
  toFun f := (⟨f.1.coeff 3, coeff_ne_zero_of_natDegree_eq (by omega) f.2⟩,
    f.1.coeff 2, f.1.coeff 1, f.1.coeff 0)
  invFun p := ⟨C p.1.1 * X ^ 3 + C p.2.1 * X ^ 2 + C p.2.2.1 * X + C p.2.2.2,
    natDegree_cubic_eq_three p.1.2 p.2.1 p.2.2.1 p.2.2.2⟩
  left_inv f := by
    apply Subtype.ext
    ext n
    rcases n with _ | _ | _ | _ | n
    · simp
    · simp
    · simp
    · simp
    · dsimp only
      have hf0 : f.1.coeff (n + 4) = 0 := coeff_eq_zero_of_natDegree_lt (by rw [f.2]; omega)
      simp [hf0]
  right_inv p := by
    refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp

/-- Forward application of `TQuaternion.cubicPolyEquiv`. -/
@[simp, grind =]
theorem cubicPolyEquiv_apply (f : {f : R[X] // f.natDegree = 3}) :
    cubicPolyEquiv R f =
      (⟨f.1.coeff 3, coeff_ne_zero_of_natDegree_eq (by omega) f.2⟩,
        f.1.coeff 2, f.1.coeff 1, f.1.coeff 0) := rfl

/-- Inverse application of `TQuaternion.cubicPolyEquiv`. -/
@[simp, grind =]
theorem cubicPolyEquiv_symm_apply (p : {a : R // a ≠ 0} × R × R × R) :
    (cubicPolyEquiv R).symm p =
      ⟨C p.1.1 * X ^ 3 + C p.2.1 * X ^ 2 + C p.2.2.1 * X + C p.2.2.2,
        natDegree_cubic_eq_three p.1.2 p.2.1 p.2.2.1 p.2.2.2⟩ := rfl

end DegreeEquiv

section Enumeration

/-- Over any nontrivial commutative ring $R$, the `Nat.card` of linear permutation polynomials
$a X + b \in R[X]$ ($\mathrm{natDegree} = 1$) equals $|R| \cdot |R^\times|$. -/
theorem natCard_linear_isPermutation (R : Type*) [CommRing R] [Nontrivial R] :
    Nat.card {f : R[X] // f.natDegree = 1 ∧ f.IsPermutation} = Nat.card R * Nat.card Rˣ := by
  have hdecomp : ∀ (g : R[X]), g.natDegree = 1 → g = C (g.coeff 1) * X + C (g.coeff 0) :=
    fun g hg ↦ congrArg Subtype.val ((linearPolyEquiv R).symm_apply_apply ⟨g, hg⟩).symm
  let e : {f : R[X] // f.natDegree = 1 ∧ f.IsPermutation} ≃ R × Rˣ :=
    { toFun := fun f ↦
        have hu : IsUnit (f.1.coeff 1) :=
          isPermutation_C_mul_X_add_C_iff.mp (hdecomp f.1 f.2.1 ▸ f.2.2)
        (f.1.coeff 0, hu.unit)
      invFun := fun p ↦
        ⟨C (p.2 : R) * X + C p.1, natDegree_C_mul_X_add_C_eq_one p.2.ne_zero p.1,
          p.2.isUnit.isPermutation_C_mul_X_add_C p.1⟩
      left_inv := fun f ↦ Subtype.ext (hdecomp f.1 f.2.1).symm
      right_inv := fun ⟨b, u⟩ ↦ Prod.ext (by simp) (Units.ext (by simp)) }
  rw [Nat.card_congr e, Nat.card_prod]

/-- Over any nontrivial commutative ring $R$, the `Nat.card` of linear complete permutation
polynomials $a X + b \in R[X]$ ($\mathrm{natDegree} = 1$) equals
$|R| \cdot |\{a \in R \mid a \in R^\times \wedge a + 1 \in R^\times\}|$. -/
theorem natCard_linear_isCompletePermutation (R : Type*) [CommRing R] [Nontrivial R] :
    Nat.card {f : R[X] // f.natDegree = 1 ∧ IsCompletePermutation f} =
      Nat.card R * Nat.card {a : R // IsUnit a ∧ IsUnit (a + 1)} := by
  have hdecomp : ∀ (g : R[X]), g.natDegree = 1 → g = C (g.coeff 1) * X + C (g.coeff 0) :=
    fun g hg ↦ congrArg Subtype.val ((linearPolyEquiv R).symm_apply_apply ⟨g, hg⟩).symm
  let e : {f : R[X] // f.natDegree = 1 ∧ IsCompletePermutation f} ≃
      R × {a : R // IsUnit a ∧ IsUnit (a + 1)} :=
    { toFun := fun f ↦
        have hu : IsUnit (f.1.coeff 1) ∧ IsUnit (f.1.coeff 1 + 1) :=
          isCompletePermutation_C_mul_X_add_C_iff.mp (hdecomp f.1 f.2.1 ▸ f.2.2)
        (f.1.coeff 0, ⟨f.1.coeff 1, hu⟩)
      invFun := fun p ↦
        ⟨C p.2.1 * X + C p.1, natDegree_C_mul_X_add_C_eq_one p.2.2.1.ne_zero p.1,
          isCompletePermutation_C_mul_X_add_C_iff.mpr p.2.2⟩
      left_inv := fun f ↦ Subtype.ext (hdecomp f.1 f.2.1).symm
      right_inv := fun ⟨b, ⟨a, ha⟩⟩ ↦ Prod.ext (by simp) (Subtype.ext (by simp)) }
  rw [Nat.card_congr e, Nat.card_prod]

/-- Over any nontrivial commutative ring $R$, the `Nat.card` of homogeneous ($f_0 = 0$) linear
complete permutation polynomials $a X \in R[X]$ equals the `Nat.card` of twin units
$\{a \in R \mid a \in R^\times \wedge a + 1 \in R^\times\}$. -/
theorem natCard_homog_linear_isCompletePermutation (R : Type*) [CommRing R] [Nontrivial R] :
    Nat.card {f : R[X] // f.natDegree = 1 ∧ f.coeff 0 = 0 ∧ IsCompletePermutation f} =
      Nat.card {a : R // IsUnit a ∧ IsUnit (a + 1)} := by
  have hdecomp : ∀ g : R[X], g.natDegree = 1 → g.coeff 0 = 0 → g = C (g.coeff 1) * X := by
    intro g hg1 hg0
    have hlin := congrArg Subtype.val ((linearPolyEquiv R).symm_apply_apply ⟨g, hg1⟩).symm
    simpa [hg0] using hlin
  let e : {f : R[X] // f.natDegree = 1 ∧ f.coeff 0 = 0 ∧ IsCompletePermutation f} ≃
      {a : R // IsUnit a ∧ IsUnit (a + 1)} :=
    { toFun := fun f ↦
        ⟨f.1.coeff 1, isCompletePermutation_C_mul_X_iff.mp
          ((hdecomp f.1 f.2.1 f.2.2.1) ▸ f.2.2.2)⟩
      invFun := fun a ↦
        ⟨C a.1 * X,
          by simpa using natDegree_C_mul_X_add_C_eq_one a.2.1.ne_zero 0,
          by simp,
          isCompletePermutation_C_mul_X_iff.mpr a.2⟩
      left_inv := fun f ↦ Subtype.ext (hdecomp f.1 f.2.1 f.2.2.1).symm
      right_inv := fun a ↦ Subtype.ext (by simp) }
  exact Nat.card_congr e

private noncomputable def natDegreeConstSplitEquiv {R : Type*} [Ring R] {d : ℕ} (hd : 1 ≤ d)
    (P : R[X] → Prop) (hP : ∀ {f : R[X]} (c : R), P (f + C c) ↔ P f) :
    {f : R[X] // f.natDegree = d ∧ P f} ≃
      R × {g : R[X] // g.natDegree = d ∧ g.coeff 0 = 0 ∧ P g} where
  toFun f :=
    (f.1.coeff 0,
      ⟨f.1 - C (f.1.coeff 0),
        by
          rw [sub_eq_add_neg, ← map_neg C (f.1.coeff 0)]
          exact (natDegree_add_eq_left_of_natDegree_lt
            (by rw [natDegree_C, f.2.1]; omega)).trans f.2.1,
        by rw [coeff_sub, coeff_C_zero, sub_self],
        by
          rw [sub_eq_add_neg, ← map_neg C (f.1.coeff 0), hP]
          exact f.2.2⟩)
  invFun p :=
    ⟨p.2.1 + C p.1,
      (natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C, p.2.2.1]; omega)).trans p.2.2.1,
      (hP p.1).mpr p.2.2.2.2⟩
  left_inv f := Subtype.ext (sub_add_cancel f.1 (C (f.1.coeff 0)))
  right_inv p := by
    have hc : (p.2.1 + C p.1).coeff 0 = p.1 := by
      rw [coeff_add, p.2.2.2.1, zero_add, coeff_C_zero]
    refine Prod.ext hc (Subtype.ext ?_)
    dsimp only
    rw [hc, add_sub_cancel_right]

/-- For every ring $R$ and degree $d \ge 1$, the `Nat.card` of degree-$d$ permutation polynomials
factors as $|R|$ times the `Nat.card` of constant-free ($f_0 = 0$) degree-$d$ permutation
polynomials. -/
theorem natCard_natDegree_isPermutation_eq_mul {R : Type*} [Ring R] {d : ℕ} (hd : 1 ≤ d) :
    Nat.card {f : R[X] // f.natDegree = d ∧ f.IsPermutation} =
      Nat.card R * Nat.card {f : R[X] // f.natDegree = d ∧ f.coeff 0 = 0 ∧ f.IsPermutation} := by
  rw [Nat.card_congr (natDegreeConstSplitEquiv hd IsPermutation isPermutation_add_C_iff),
    Nat.card_prod]

/-- For every ring $R$ and degree $d \ge 1$, the `Nat.card` of degree-$d$ complete permutation
polynomials factors as $|R|$ times the `Nat.card` of constant-free ($f_0 = 0$) degree-$d$ complete
permutation polynomials. -/
theorem natCard_natDegree_isCompletePermutation_eq_mul {R : Type*} [Ring R] {d : ℕ} (hd : 1 ≤ d) :
    Nat.card {f : R[X] // f.natDegree = d ∧ IsCompletePermutation f} =
      Nat.card R *
        Nat.card {f : R[X] // f.natDegree = d ∧ f.coeff 0 = 0 ∧ IsCompletePermutation f} := by
  rw [Nat.card_congr
      (natDegreeConstSplitEquiv hd IsCompletePermutation isCompletePermutation_add_C_iff),
    Nat.card_prod]

/-- Over any ring $R$ and for every $d \ge 1$, `Nat.card R` divides the `Nat.card` of permutation
polynomials of exact natural degree $d$. -/
theorem natCard_dvd_natCard_natDegree_isPermutation {R : Type*} [Ring R] {d : ℕ} (hd : 1 ≤ d) :
    Nat.card R ∣ Nat.card {f : R[X] // f.natDegree = d ∧ f.IsPermutation} := by
  rw [natCard_natDegree_isPermutation_eq_mul hd]
  exact dvd_mul_right _ _

/-- Over any ring $R$ and for every $d \ge 1$, `Nat.card R` divides the `Nat.card` of complete
permutation polynomials of exact natural degree $d$. -/
theorem natCard_dvd_natCard_natDegree_isCompletePermutation {R : Type*} [Ring R] {d : ℕ}
    (hd : 1 ≤ d) :
    Nat.card R ∣ Nat.card {f : R[X] // f.natDegree = d ∧ IsCompletePermutation f} := by
  rw [natCard_natDegree_isCompletePermutation_eq_mul hd]
  exact dvd_mul_right _ _

end Enumeration

end TQuaternion

end Papers.«arxiv_2608_09136»
