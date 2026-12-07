module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Barquero-Sanchez, Jack Heimrath,
   Bernd Sing, Nicolás Sirolli, Caylee Spivey, Michael Wijaya, "The distribution of $k$-free
   ideals in ray class groups", arXiv:2608.13509v2, https://arxiv.org/abs/2608.13509v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13509.Defs
public import Papers.arxiv_2608_13509.ExampleCbrt7Invariants

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import TauCeti.NumberTheory.NumberField.ClassNumber.Minkowski

/-!
# Explicit Ideal Class Group, Class Number $3$, and Zeta Residue of $\mathbb{Q}(\sqrt[3]{7})$

This module determines the ideal class group, the class number $h_K = 3$, the explicit Dedekind
zeta residue $\rho_K$, and the partition of $k$-free integral ideals across the three ideal
classes $\mathfrak{A}_1, \mathfrak{A}_2, \mathfrak{A}_3$ of the pure cubic field
$K = \mathbb{Q}(\sqrt[3]{7})$ studied in `arXiv:2608.13509v2`, proved under standard Lean axioms.

## Main declarations

* `cbrt7Ideal2`, `cbrt7Ideal3`: the explicit prime ideals $\langle 2, \theta + 1 \rangle$ and
  $\langle 3, \theta - 1 \rangle$ of $\mathcal{O}_K$.
* `cbrt7Class1`, `cbrt7Class2`, `cbrt7Class3`: the three ideal classes
  $\mathfrak{A}_1 = [\mathcal{O}_K]$, $\mathfrak{A}_2 = [\langle 2, \theta + 1 \rangle]$, and
  $\mathfrak{A}_3 = [\langle 3, \theta - 1 \rangle]$ in $\mathrm{Cl}_K$.
* `cbrt7_norm_eq`: explicit norm form
  $\mathrm{N}_{K/\mathbb{Q}}(a + b\theta + c\theta^2) = a^3 + 7b^3 + 49c^3 - 21abc$ on
  $\mathcal{O}_K = \mathbb{Z}[\theta]$.
* `cbrt7Ideal2_absNorm`, `cbrt7Ideal3_absNorm`, `cbrt7Ideal2_isPrime`, `cbrt7Ideal3_isPrime`,
  `not_isPrincipal_cbrt7Ideal2`: absolute norms, primality, and non-principality of
  $\langle 2, \theta + 1 \rangle$.
* `cbrt7_classes_pairwise_ne`, `cbrt7_univ_classGroup`, `cbrt7_classNumber_eq_three`:
  pairwise distinctness of $\mathfrak{A}_1, \mathfrak{A}_2, \mathfrak{A}_3$, exhaustion of
  $\mathrm{Cl}_K$ via Minkowski's bound, and $h_K = 3$.
* `cbrt7_dedekindZeta_residue_eq`, `cbrt7_sum_kFreeClassCount`: explicit Dedekind zeta residue
  $\rho_K = \frac{6\pi}{\sqrt{1323}} \log(4 + 2 \cdot 7^{1/3} + 49^{1/3})$ and partition of
  $k$-free ideal counts across $\mathfrak{A}_1, \mathfrak{A}_2, \mathfrak{A}_3$, together with
  concrete instantiations on `RatAdjoinCbrt7`.

## Source correspondence

* `ideals-in-ray-classes.tex` (`arXiv:2608.13509v2`), Section 1.3,
  Example 1.8 (lines 759--823): $h_K = 3$, explicit ideal classes
  $\mathfrak{A}_1 = [\mathcal{O}_K]$, $\mathfrak{A}_2 = [\langle 2, \sqrt[3]{7} + 1 \rangle]$,
  $\mathfrak{A}_3 = [\langle 3, \sqrt[3]{7} - 1 \rangle]$, $k$-free class counts
  $Q_K^k(X; \mathfrak{A}_i)$, and analytic class number residue identity.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_13509

open Ideal IsDedekindDomain NumberField Polynomial
open TauCeti.NumberField
open scoped nonZeroDivisors NumberField

/-! ### 1. Explicit Ideals and Ideal Classes $\mathfrak{A}_1, \mathfrak{A}_2, \mathfrak{A}_3$ -/

section Definitions

private theorem mem_span_pair_left {R : Type*} [Semiring R] (a b : R) :
    a ∈ Ideal.span {a, b} :=
  Ideal.subset_span (Set.mem_insert _ _)

private theorem mem_span_pair_right {R : Type*} [Semiring R] (a b : R) :
    b ∈ Ideal.span {a, b} :=
  Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

/-- The explicit ideal $\langle 2, \theta + 1 \rangle \trianglelefteq \mathcal{O}_K$. -/
def cbrt7Ideal2 {K : Type*} [Field K] (θ : 𝓞 K) : Ideal (𝓞 K) :=
  Ideal.span {(2 : 𝓞 K), θ + 1}

/-- Defining equation for `cbrt7Ideal2`. -/
theorem cbrt7Ideal2_def {K : Type*} [Field K] (θ : 𝓞 K) :
    cbrt7Ideal2 θ = Ideal.span {(2 : 𝓞 K), θ + 1} := by
  rfl

/-- Alternative two-generator presentation
$\langle 2, \theta + 1 \rangle = \langle 2, \theta - 1 \rangle$. -/
theorem cbrt7Ideal2_eq_span_sub_one {K : Type*} [Field K] (θ : 𝓞 K) :
    cbrt7Ideal2 θ = Ideal.span {(2 : 𝓞 K), θ - 1} := by
  rw [cbrt7Ideal2_def]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_) <;> rintro x (rfl | rfl)
  · exact mem_span_pair_left _ _
  · rw [show θ + 1 = (θ - 1) + 2 by ring]
    exact Ideal.add_mem _ (mem_span_pair_right _ _) (mem_span_pair_left _ _)
  · exact mem_span_pair_left _ _
  · rw [show θ - 1 = (θ + 1) - 2 by ring]
    exact Ideal.sub_mem _ (mem_span_pair_right _ _) (mem_span_pair_left _ _)

/-- The explicit ideal $\langle 3, \theta - 1 \rangle \trianglelefteq \mathcal{O}_K$. -/
def cbrt7Ideal3 {K : Type*} [Field K] (θ : 𝓞 K) : Ideal (𝓞 K) :=
  Ideal.span {(3 : 𝓞 K), θ - 1}

/-- Defining equation for `cbrt7Ideal3`. -/
theorem cbrt7Ideal3_def {K : Type*} [Field K] (θ : 𝓞 K) :
    cbrt7Ideal3 θ = Ideal.span {(3 : 𝓞 K), θ - 1} := by
  rfl

/-- The principal ideal class $\mathfrak{A}_1 = [\mathcal{O}_K] = 1 \in \mathrm{Cl}_K$. -/
noncomputable def cbrt7Class1 (K : Type*) [Field K] : ClassGroup (𝓞 K) :=
  1

/-- Defining equation for `cbrt7Class1`. -/
@[simp]
theorem cbrt7Class1_def (K : Type*) [Field K] :
    cbrt7Class1 K = 1 := by
  rfl

variable {K : Type*} [Field K] [NumberField K]

/-- The ideal `cbrt7Ideal2 θ` is nonzero because $2 \neq 0$ in $\mathcal{O}_K$. -/
theorem cbrt7Ideal2_ne_bot (θ : 𝓞 K) : cbrt7Ideal2 θ ≠ ⊥ := by
  intro h
  have hmem : (2 : 𝓞 K) ∈ cbrt7Ideal2 θ := cbrt7Ideal2_def θ ▸ mem_span_pair_left _ _
  rw [h, Ideal.mem_bot] at hmem
  exact (by norm_num : (2 : 𝓞 K) ≠ 0) hmem

/-- The ideal `cbrt7Ideal3 θ` is nonzero because $3 \neq 0$ in $\mathcal{O}_K$. -/
theorem cbrt7Ideal3_ne_bot (θ : 𝓞 K) : cbrt7Ideal3 θ ≠ ⊥ := by
  intro h
  have hmem : (3 : 𝓞 K) ∈ cbrt7Ideal3 θ := cbrt7Ideal3_def θ ▸ mem_span_pair_left _ _
  rw [h, Ideal.mem_bot] at hmem
  exact (by norm_num : (3 : 𝓞 K) ≠ 0) hmem

/-- The ideal class $\mathfrak{A}_2 = [\langle 2, \theta + 1 \rangle] \in \mathrm{Cl}_K$. -/
noncomputable def cbrt7Class2 (θ : 𝓞 K) : ClassGroup (𝓞 K) :=
  ClassGroup.mk0 ⟨cbrt7Ideal2 θ, mem_nonZeroDivisors_of_ne_zero (cbrt7Ideal2_ne_bot θ)⟩

/-- Defining equation for `cbrt7Class2`. -/
theorem cbrt7Class2_def (θ : 𝓞 K) :
    cbrt7Class2 θ =
      ClassGroup.mk0 ⟨cbrt7Ideal2 θ, mem_nonZeroDivisors_of_ne_zero (cbrt7Ideal2_ne_bot θ)⟩ := by
  rfl

/-- The ideal class $\mathfrak{A}_3 = [\langle 3, \theta - 1 \rangle] \in \mathrm{Cl}_K$. -/
noncomputable def cbrt7Class3 (θ : 𝓞 K) : ClassGroup (𝓞 K) :=
  ClassGroup.mk0 ⟨cbrt7Ideal3 θ, mem_nonZeroDivisors_of_ne_zero (cbrt7Ideal3_ne_bot θ)⟩

/-- Defining equation for `cbrt7Class3`. -/
theorem cbrt7Class3_def (θ : 𝓞 K) :
    cbrt7Class3 θ =
      ClassGroup.mk0 ⟨cbrt7Ideal3 θ, mem_nonZeroDivisors_of_ne_zero (cbrt7Ideal3_ne_bot θ)⟩ := by
  rfl

end Definitions

/-! ### 2. Exact Ideal Products, Norm Form on $\mathbb{Z}[\theta]$, and Non-Principality -/

section IdealArithmetic

private theorem cbrt7_span_two_ideal_le {R : Type*} [CommRing R] {a b c d : R} {J : Ideal R}
    (hac : a * c ∈ J) (had : a * d ∈ J) (hbc : b * c ∈ J) (hbd : b * d ∈ J) :
    Ideal.span {a, b} * Ideal.span {c, d} ≤ J := by
  rw [Ideal.span_mul_span]
  refine Ideal.span_le.mpr ?_
  rintro x ⟨u, (rfl | rfl), v, (rfl | rfl), rfl⟩
  · exact hac
  · exact had
  · exact hbc
  · exact hbd

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}

omit [NumberField K] in
/-- In $\mathcal{O}_K$, $\langle 2, \theta + 1 \rangle \langle 3, \theta - 1 \rangle =
\langle \theta - 1 \rangle$. -/
theorem cbrt7Ideal2_mul_cbrt7Ideal3 (hmin : minpoly ℤ θ = X ^ 3 - C 7) :
    cbrt7Ideal2 θ * cbrt7Ideal3 θ = Ideal.span {θ - 1} := by
  rw [cbrt7Ideal2_eq_span_sub_one, cbrt7Ideal3_def]
  refine le_antisymm (cbrt7_span_two_ideal_le ?_ ?_ ?_ ?_)
    ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
  · exact Ideal.mem_span_singleton.mpr
      ⟨θ ^ 2 + θ + 1, by linear_combination -cbrt7_pow_three hmin⟩
  · exact Ideal.mem_span_singleton.mpr ⟨2, by ring⟩
  · exact Ideal.mem_span_singleton.mpr ⟨3, by ring⟩
  · exact Ideal.mem_span_singleton.mpr ⟨θ - 1, by ring⟩
  · have hsub := Ideal.sub_mem _
      (Ideal.mul_mem_mul (mem_span_pair_right (2 : 𝓞 K) (θ - 1)) (mem_span_pair_left 3 (θ - 1)))
      (Ideal.mul_mem_mul (mem_span_pair_left (2 : 𝓞 K) (θ - 1)) (mem_span_pair_right 3 (θ - 1)))
    rwa [show (θ - 1) * (3 : 𝓞 K) - (2 : 𝓞 K) * (θ - 1) = θ - 1 by ring] at hsub

/-- The classes $\mathfrak{A}_2$ and $\mathfrak{A}_3$ satisfy $\mathfrak{A}_2 \mathfrak{A}_3 = 1$
in $\mathrm{Cl}_K$. -/
theorem cbrt7Class2_mul_cbrt7Class3 (hmin : minpoly ℤ θ = X ^ 3 - C 7) :
    cbrt7Class2 θ * cbrt7Class3 θ = 1 := by
  rw [cbrt7Class2_def, cbrt7Class3_def, ← map_mul, ClassGroup.mk0_eq_one_iff]
  change (cbrt7Ideal2 θ * cbrt7Ideal3 θ).IsPrincipal
  rw [cbrt7Ideal2_mul_cbrt7Ideal3 hmin]
  exact ⟨θ - 1, rfl⟩

/-- In $\mathrm{Cl}_K$, $\mathfrak{A}_3 = \mathfrak{A}_2^{-1}$. -/
theorem cbrt7Class3_eq_inv_cbrt7Class2 (hmin : minpoly ℤ θ = X ^ 3 - C 7) :
    cbrt7Class3 θ = (cbrt7Class2 θ)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (cbrt7Class2_mul_cbrt7Class3 hmin)).symm

omit [NumberField K] in
/-- In $\mathcal{O}_K$, $\langle 3, \theta - 1 \rangle^3 = \langle 3 \rangle$. -/
theorem cbrt7Ideal3_pow_three (hmin : minpoly ℤ θ = X ^ 3 - C 7) :
    cbrt7Ideal3 θ ^ 3 = Ideal.span {(3 : 𝓞 K)} := by
  rw [cbrt7Ideal3_def]
  set I := Ideal.span {(3 : 𝓞 K), θ - 1}
  apply le_antisymm
  · have hsq : I ^ 2 ≤ Ideal.span {(9 : 𝓞 K), 3 * (θ - 1), (θ - 1) ^ 2} := by
      rw [sq]
      refine cbrt7_span_two_ideal_le ?_ ?_ ?_ ?_
      · rw [show (3 : 𝓞 K) * 3 = 9 by norm_num]; exact Ideal.subset_span (Set.mem_insert _ _)
      · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · rw [mul_comm]; exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · rw [← sq]; exact Ideal.subset_span
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    refine (show I ^ 3 = I ^ 2 * I by ring) ▸ (Ideal.mul_mono_left hsq).trans ?_
    rw [Ideal.span_mul_span]
    refine Ideal.span_le.mpr fun x ⟨u, hu, v, hv, hxv⟩ ↦ ?_
    subst hxv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    change u * v ∈ Ideal.span {(3 : 𝓞 K)}
    rw [Ideal.mem_span_singleton]
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl
    · exact ⟨9, by ring⟩
    · exact ⟨3 * (θ - 1), by ring⟩
    · exact ⟨3 * (θ - 1), by ring⟩
    · exact ⟨(θ - 1) ^ 2, by ring⟩
    · exact ⟨(θ - 1) ^ 2, by ring⟩
    · exact ⟨2 + θ - θ ^ 2, by linear_combination cbrt7_pow_three hmin⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have h3 : (3 : 𝓞 K) ∈ I := mem_span_pair_left _ _
    have hτ : θ - 1 ∈ I := mem_span_pair_right _ _
    have hb : (3 : 𝓞 K) * ((3 : 𝓞 K) * (θ - 1)) ∈ I ^ 3 :=
      (show I ^ 3 = I * (I * I) by ring) ▸ Ideal.mul_mem_mul h3 (Ideal.mul_mem_mul h3 hτ)
    have hcomb := Ideal.sub_mem _ (Ideal.add_mem _
      (Ideal.mul_mem_left _ (-5 * θ - 5) (Ideal.pow_mem_pow hτ 3))
      (Ideal.mul_mem_left _ 5 hb)) (Ideal.pow_mem_pow h3 3)
    have heq : (3 : 𝓞 K) = (-5 * θ - 5) * (θ - 1) ^ 3 +
        5 * ((3 : 𝓞 K) * ((3 : 𝓞 K) * (θ - 1))) - (3 : 𝓞 K) ^ 3 := by
      linear_combination (5 * θ - 10) * cbrt7_pow_three hmin
    rwa [← heq] at hcomb

/-- The ideal class $\mathfrak{A}_3$ has order dividing $3$ in $\mathrm{Cl}_K$. -/
theorem cbrt7Class3_pow_three (hmin : minpoly ℤ θ = X ^ 3 - C 7) :
    cbrt7Class3 θ ^ 3 = 1 := by
  rw [cbrt7Class3_def, ← map_pow, ClassGroup.mk0_eq_one_iff]
  change (cbrt7Ideal3 θ ^ 3).IsPrincipal
  rw [cbrt7Ideal3_pow_three hmin]
  exact ⟨3, rfl⟩

/-- The ideal class $\mathfrak{A}_2$ has order dividing $3$ in $\mathrm{Cl}_K$. -/
theorem cbrt7Class2_pow_three (hmin : minpoly ℤ θ = X ^ 3 - C 7) :
    cbrt7Class2 θ ^ 3 = 1 := by
  have h : (cbrt7Class2 θ)⁻¹ ^ 3 = 1 := by
    rw [← cbrt7Class3_eq_inv_cbrt7Class2 hmin]
    exact cbrt7Class3_pow_three hmin
  rw [inv_pow, inv_eq_one] at h
  exact h

/-- Every algebraic integer in $\mathcal{O}_K = \mathbb{Z}[\theta]$ is of the form
$a + b\theta + c\theta^2$ with $a, b, c \in \mathbb{Z}$. -/
theorem cbrt7_exists_eq_int_linear (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (z : 𝓞 K) :
    ∃ a b c : ℤ, z = (a : 𝓞 K) + (b : 𝓞 K) * θ + (c : 𝓞 K) * θ ^ 2 := by
  have hz : z ∈ Algebra.adjoin ℤ {θ} := by
    rw [cbrt7_adjoin_eq_top hmin hgen]; trivial
  refine Algebra.adjoin_induction
    (p := fun x _ ↦ ∃ a b c : ℤ, x = (a : 𝓞 K) + (b : 𝓞 K) * θ + (c : 𝓞 K) * θ ^ 2)
    (fun x hx ↦ ?_) (fun a ↦ ?_) (fun x y _ _ hx hy ↦ ?_) (fun x y _ _ hx hy ↦ ?_) hz
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨0, 1, 0, by simp⟩
  · exact ⟨a, 0, 0, by simp⟩
  · obtain ⟨a₁, b₁, c₁, rfl⟩ := hx
    obtain ⟨a₂, b₂, c₂, rfl⟩ := hy
    refine ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, ?_⟩
    push_cast; ring
  · obtain ⟨a₁, b₁, c₁, rfl⟩ := hx
    obtain ⟨a₂, b₂, c₂, rfl⟩ := hy
    refine ⟨a₁ * a₂ + 7 * (b₁ * c₂ + c₁ * b₂),
      a₁ * b₂ + b₁ * a₂ + 7 * c₁ * c₂,
      a₁ * c₂ + b₁ * b₂ + c₁ * a₂, ?_⟩
    push_cast
    linear_combination ((b₁ * c₂ + c₁ * b₂ + c₁ * c₂ * θ : 𝓞 K)) * cbrt7_pow_three hmin

/-- Explicit norm form on $\mathcal{O}_K = \mathbb{Z}[\theta]$:
$\mathrm{N}_{K/\mathbb{Q}}(a + b\theta + c\theta^2) = a^3 + 7b^3 + 49c^3 - 21abc$. -/
theorem cbrt7_norm_eq (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (a b c : ℤ) :
    Algebra.norm ℤ ((a : 𝓞 K) + (b : 𝓞 K) * θ + (c : 𝓞 K) * θ ^ 2) =
      a ^ 3 + 7 * b ^ 3 + 49 * c ^ 3 - 21 * a * b * c := by
  let pb : PowerBasis ℤ (𝓞 K) :=
    PowerBasis.ofAdjoinEqTop' θ.isIntegral (cbrt7_adjoin_eq_top hmin hgen)
  have hgen_pb : pb.gen = θ :=
    PowerBasis.ofAdjoinEqTop'_gen θ.isIntegral (cbrt7_adjoin_eq_top hmin hgen)
  have hdim : pb.dim = 3 := by
    rw [PowerBasis.ofAdjoinEqTop'_dim, hmin]
    have hd : (X ^ 3 - C 7 : ℤ[X]).degree = 3 := by compute_degree!
    exact Polynomial.natDegree_eq_of_degree_eq_some hd
  let B : Module.Basis (Fin 3) ℤ (𝓞 K) := pb.basis.reindex (finCongr hdim)
  have hB : ∀ j : Fin 3, B j = θ ^ (j : ℕ) := fun j ↦ by
    simp [B, hgen_pb]
  have hB0 : B 0 = 1 := by rw [hB]; simp
  have hB1 : B 1 = θ := by rw [hB]; simp
  have hB2 : B 2 = θ ^ 2 := by rw [hB]; simp
  set x : 𝓞 K := (a : 𝓞 K) + (b : 𝓞 K) * θ + (c : 𝓞 K) * θ ^ 2
  have hx0 : x * B 0 = a • B 0 + b • B 1 + c • B 2 := by
    rw [hB0, hB1, hB2]; simp only [x, zsmul_eq_mul]; ring
  have hx1 : x * B 1 = (7 * c) • B 0 + a • B 1 + b • B 2 := by
    rw [hB0, hB1, hB2]; simp only [x, zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat]
    linear_combination (c : 𝓞 K) * cbrt7_pow_three hmin
  have hx2 : x * B 2 = (7 * b) • B 0 + (7 * c) • B 1 + a • B 2 := by
    rw [hB0, hB1, hB2]; simp only [x, zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat]
    linear_combination ((b : 𝓞 K) + (c : 𝓞 K) * θ) * cbrt7_pow_three hmin
  rw [Algebra.norm_eq_matrix_det B, Matrix.det_fin_three]
  have hentry : ∀ i j : Fin 3,
      Algebra.leftMulMatrix B x i j = B.repr (x * B j) i := fun i j ↦ by
    rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    rfl
  simp only [hentry, hx0, hx1, hx2, map_add, map_zsmul, Module.Basis.repr_self,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  norm_num
  ring

private theorem cbrt7_absNorm_span_natCast (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : 𝓞 K)}) = n ^ 3 := by
  have h := cbrt7_norm_eq hmin hgen (n : ℤ) 0 0
  simp only [Int.cast_natCast, Int.cast_zero, zero_mul, add_zero, mul_zero, sub_zero] at h
  rw [Ideal.absNorm_span_singleton, h]
  simp [Int.natAbs_pow]

/-- The ideal $\langle 3, \theta - 1 \rangle$ has absolute norm $3$. -/
theorem cbrt7Ideal3_absNorm (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    Ideal.absNorm (cbrt7Ideal3 θ) = 3 := by
  have hpow : Ideal.absNorm (cbrt7Ideal3 θ) ^ 3 = 3 ^ 3 := by
    rw [← map_pow, cbrt7Ideal3_pow_three hmin]
    simpa using cbrt7_absNorm_span_natCast hmin hgen 3
  exact (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp hpow

/-- The ideal $\langle 2, \theta + 1 \rangle$ has absolute norm $2$. -/
theorem cbrt7Ideal2_absNorm (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    Ideal.absNorm (cbrt7Ideal2 θ) = 2 := by
  have hprod : Ideal.absNorm (cbrt7Ideal2 θ) * Ideal.absNorm (cbrt7Ideal3 θ) = 6 := by
    rw [← map_mul, cbrt7Ideal2_mul_cbrt7Ideal3 hmin, Ideal.absNorm_span_singleton]
    have hn := cbrt7_norm_eq hmin hgen (-1) 1 0
    have hθ1 : ((-1 : ℤ) : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * θ + ((0 : ℤ) : 𝓞 K) * θ ^ 2 = θ - 1 := by
      push_cast; ring
    rw [hθ1] at hn
    rw [hn]; norm_num
  rw [cbrt7Ideal3_absNorm hmin hgen] at hprod
  omega

private theorem eq_of_le_of_absNorm_eq {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥)
    (hle : I ≤ J) (hnorm : Ideal.absNorm I = Ideal.absNorm J) : I = J := by
  obtain ⟨C, hC⟩ := Ideal.dvd_iff_le.mpr hle
  have hJ0 : J ≠ ⊥ := fun h ↦ hI (by rw [hC, h, Ideal.bot_mul])
  have hJpos : 0 < Ideal.absNorm J :=
    Ideal.absNorm_pos_of_nonZeroDivisors ⟨J, mem_nonZeroDivisors_of_ne_zero hJ0⟩
  have hmul : Ideal.absNorm J * Ideal.absNorm C = Ideal.absNorm J * 1 := by
    rw [← map_mul, ← hC, hnorm, mul_one]
  have hC1 : Ideal.absNorm C = 1 := Nat.eq_of_mul_eq_mul_left hJpos hmul
  rw [hC, Ideal.absNorm_eq_one_iff.mp hC1, Ideal.mul_top]

private theorem isMaximal_of_absNorm_prime {I : Ideal (𝓞 K)} (hp : (Ideal.absNorm I).Prime) :
    I.IsMaximal := by
  have hI0 : I ≠ ⊥ := fun h ↦ hp.ne_zero (by simp [h])
  have hItop : I ≠ ⊤ := fun h ↦ hp.ne_one (Ideal.absNorm_eq_one_iff.mpr h)
  obtain ⟨M, hMmax, hIM⟩ := Ideal.exists_le_maximal I hItop
  have hdvd : Ideal.absNorm M ∣ Ideal.absNorm I := Ideal.absNorm_dvd_absNorm_of_le hIM
  have hM1 : Ideal.absNorm M ≠ 1 := fun h ↦ hMmax.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have heq : Ideal.absNorm I = Ideal.absNorm M :=
    (((Nat.dvd_prime hp).mp hdvd).resolve_left hM1).symm
  exact eq_of_le_of_absNorm_eq hI0 hIM heq ▸ hMmax

/-- The ideal $\langle 2, \theta + 1 \rangle$ is a prime ideal of $\mathcal{O}_K$. -/
theorem cbrt7Ideal2_isPrime (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : (cbrt7Ideal2 θ).IsPrime :=
  (isMaximal_of_absNorm_prime
    (by rw [cbrt7Ideal2_absNorm hmin hgen]; exact Nat.prime_two)).isPrime

/-- The ideal $\langle 3, \theta - 1 \rangle$ is a prime ideal of $\mathcal{O}_K$. -/
theorem cbrt7Ideal3_isPrime (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : (cbrt7Ideal3 θ).IsPrime :=
  (isMaximal_of_absNorm_prime
    (by rw [cbrt7Ideal3_absNorm hmin hgen]; exact Nat.prime_three)).isPrime

private theorem zmod7_cube_ne_two :
    ∀ x : ZMod 7, x ^ 3 ≠ (2 : ZMod 7) ∧ x ^ 3 ≠ (-2 : ZMod 7) := by
  decide

/-- The prime ideal $\langle 2, \theta + 1 \rangle$ is not principal in $\mathcal{O}_K$. -/
theorem not_isPrincipal_cbrt7Ideal2 (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : ¬ (cbrt7Ideal2 θ).IsPrincipal := by
  rintro ⟨α, hα⟩
  rw [Ideal.submodule_span_eq] at hα
  have hnorm : (Algebra.norm ℤ α).natAbs = 2 := by
    rw [← Ideal.absNorm_span_singleton, ← hα, cbrt7Ideal2_absNorm hmin hgen]
  obtain ⟨a, b, c, rfl⟩ := cbrt7_exists_eq_int_linear hmin hgen α
  rw [cbrt7_norm_eq hmin hgen a b c, Int.natAbs_eq_iff] at hnorm
  have hmod :
      (((a ^ 3 + 7 * b ^ 3 + 49 * c ^ 3 - 21 * a * b * c : ℤ) : ZMod 7)) =
        (a : ZMod 7) ^ 3 := by
    have h7 : (7 : ZMod 7) = 0 := by decide
    have h49 : (49 : ZMod 7) = 0 := by decide
    have h21 : (21 : ZMod 7) = 0 := by decide
    push_cast
    rw [h7, h49, h21]
    ring
  rcases hnorm with h2 | hm2
  · have hc := (congrArg (Int.cast : ℤ → ZMod 7) h2).symm.trans hmod
    exact (zmod7_cube_ne_two (a : ZMod 7)).1 (by simpa using hc.symm)
  · have hc := (congrArg (Int.cast : ℤ → ZMod 7) hm2).symm.trans hmod
    exact (zmod7_cube_ne_two (a : ZMod 7)).2 (by simpa using hc.symm)

/-- The ideal class $\mathfrak{A}_2 = [\langle 2, \theta + 1 \rangle]$ is nontrivial in
$\mathrm{Cl}_K$. -/
theorem cbrt7Class2_ne_one (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : cbrt7Class2 θ ≠ 1 := by
  rw [cbrt7Class2_def, ne_eq, ClassGroup.mk0_eq_one_iff]
  exact not_isPrincipal_cbrt7Ideal2 hmin hgen

/-- The three ideal classes $\mathfrak{A}_1, \mathfrak{A}_2, \mathfrak{A}_3$ are pairwise
distinct in $\mathrm{Cl}_K$. -/
theorem cbrt7_classes_pairwise_ne (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    cbrt7Class1 K ≠ cbrt7Class2 θ ∧
      cbrt7Class1 K ≠ cbrt7Class3 θ ∧
      cbrt7Class2 θ ≠ cbrt7Class3 θ := by
  have h2ne : cbrt7Class2 θ ≠ 1 := cbrt7Class2_ne_one hmin hgen
  refine ⟨h2ne.symm, ?_, ?_⟩
  · intro h13
    rw [cbrt7Class1_def, cbrt7Class3_eq_inv_cbrt7Class2 hmin, eq_comm, inv_eq_one] at h13
    exact h2ne h13
  · intro h23
    have hsq : cbrt7Class2 θ ^ 2 = 1 := by
      calc
        cbrt7Class2 θ ^ 2 = cbrt7Class2 θ * cbrt7Class3 θ := by rw [sq]; congr 1
        _ = 1 := cbrt7Class2_mul_cbrt7Class3 hmin
    have h1 : cbrt7Class2 θ = 1 := by
      calc
        cbrt7Class2 θ = cbrt7Class2 θ ^ 3 * (cbrt7Class2 θ ^ 2)⁻¹ := by group
        _ = 1 := by rw [cbrt7Class2_pow_three hmin, hsq, inv_one, mul_one]
    exact h2ne h1

/-! ### 3. Minkowski Bound, Small-Prime Factorization, and $h_K = 3$ -/

/-- Minkowski's bound for $\mathbb{Q}(\sqrt[3]{7})$ satisfies
$(4/\pi)^{r_2} \frac{3!}{3^3} \sqrt{|d_K|} \le \frac{21}{2}$. -/
theorem cbrt7_minkowski_bound_le (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K *
      ((Nat.factorial (Module.finrank ℚ K) : ℝ) /
        (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K *
        Real.sqrt |(NumberField.discr K : ℝ)|) ≤ 21 / 2 := by
  rw [cbrt7_nrComplexPlaces_eq_one hmin hgen, cbrt7_finrank_eq_three hmin hgen,
    cbrt7_discr_eq_neg_1323 hmin hgen]
  norm_num [Nat.factorial]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt : Real.sqrt 1323 ≤ 189 * 3.14 / 16 := by
    rw [Real.sqrt_le_iff]
    norm_num
  calc
    4 / Real.pi * (2 / 9 * Real.sqrt 1323) = 8 * Real.sqrt 1323 / (9 * Real.pi) := by ring
    _ ≤ 21 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_gt_d2]

private theorem exists_bijective_zmod_hom {P : Ideal (𝓞 K)} (hPtop : P ≠ ⊤)
    {p : ℕ} (hp : p.Prime) (hpP : (p : 𝓞 K) ∈ P) (hcard : Ideal.absNorm P = p) :
    ∃ φ : ZMod p →+* (𝓞 K ⧸ P), Function.Bijective φ := by
  have hnt : Nontrivial (𝓞 K ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hPtop
  have hRcard : Nat.card (𝓞 K ⧸ P) = p := by
    simpa [Ideal.absNorm_eq_natCard] using hcard
  have hfin : Finite (𝓞 K ⧸ P) := Nat.finite_of_card_ne_zero (hRcard ▸ hp.ne_zero)
  let _ : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite (𝓞 K ⧸ P)
  have hp0 : (p : 𝓞 K ⧸ P) = 0 := by
    change Ideal.Quotient.mk P (p : 𝓞 K) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpP
  have hdiv : ringChar (𝓞 K ⧸ P) ∣ p :=
    (CharP.cast_eq_zero_iff (𝓞 K ⧸ P) (ringChar (𝓞 K ⧸ P)) p).mp hp0
  have hrc : ringChar (𝓞 K ⧸ P) = p :=
    ((Nat.dvd_prime hp).mp hdiv).resolve_left CharP.ringChar_ne_one
  have _ : CharP (𝓞 K ⧸ P) p := hrc ▸ ringChar.charP (𝓞 K ⧸ P)
  have _ : Fact p.Prime := ⟨hp⟩
  let φ : ZMod p →+* (𝓞 K ⧸ P) := ZMod.castHom (dvd_refl p) (𝓞 K ⧸ P)
  refine ⟨φ, (Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨φ.injective, by rw [ZMod.card, ← Nat.card_eq_fintype_card, hRcard]⟩⟩

private theorem eq_asIdeal_of_le_of_absNorm_prime (v : HeightOneSpectrum (𝓞 K))
    {I : Ideal (𝓞 K)} (hle : I ≤ v.asIdeal) (hp : (Ideal.absNorm I).Prime) :
    I = v.asIdeal := by
  have hI0 : I ≠ ⊥ := fun h ↦ hp.ne_zero (by simp [h])
  have hv1 : Ideal.absNorm v.asIdeal ≠ 1 :=
    fun h ↦ v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have hvnorm := ((Nat.dvd_prime hp).mp (Ideal.absNorm_dvd_absNorm_of_le hle)).resolve_left hv1
  exact eq_of_le_of_absNorm_eq hI0 hle hvnorm.symm

private theorem classGroupMk_eq_mk0_of_eq (v : HeightOneSpectrum (𝓞 K))
    {I : Ideal (𝓞 K)} (hI0 : I ∈ (Ideal (𝓞 K))⁰) (heq : I = v.asIdeal) :
    v.classGroupMk = ClassGroup.mk0 ⟨I, hI0⟩ := by
  rw [v.classGroupMk_eq_mk0]; congr 1; exact Subtype.ext heq.symm

private theorem cbrt7_prime_over_two_mem_zpowers (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (v : HeightOneSpectrum (𝓞 K))
    (h2 : (2 : 𝓞 K) ∈ v.asIdeal) :
    v.classGroupMk ∈ Subgroup.zpowers (cbrt7Class2 θ) := by
  let Q₂ : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), θ ^ 2 - θ + 1}
  have hprod : cbrt7Ideal2 θ * Q₂ = Ideal.span {(2 : 𝓞 K)} := by
    rw [cbrt7Ideal2_def]
    refine le_antisymm (cbrt7_span_two_ideal_le ?_ ?_ ?_ ?_)
      ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    · exact Ideal.mem_span_singleton.mpr ⟨2, by ring⟩
    · exact Ideal.mem_span_singleton.mpr ⟨θ ^ 2 - θ + 1, by ring⟩
    · exact Ideal.mem_span_singleton.mpr ⟨θ + 1, by ring⟩
    · exact Ideal.mem_span_singleton.mpr ⟨4, by linear_combination cbrt7_pow_three hmin⟩
    · have ha := Ideal.mul_mem_mul (mem_span_pair_left (2 : 𝓞 K) (θ + 1))
        (mem_span_pair_right (2 : 𝓞 K) (θ ^ 2 - θ + 1))
      have hb := Ideal.mul_mem_mul (mem_span_pair_right (2 : 𝓞 K) (θ + 1))
        (mem_span_pair_left (2 : 𝓞 K) (θ ^ 2 - θ + 1))
      have hc := Ideal.mul_mem_mul (mem_span_pair_left (2 : 𝓞 K) (θ + 1))
        (mem_span_pair_left (2 : 𝓞 K) (θ ^ 2 - θ + 1))
      have hcomb := Ideal.sub_mem _ (Ideal.sub_mem _ ha (Ideal.mul_mem_left _ (θ - 2) hb)) hc
      rwa [show (2 : 𝓞 K) * (θ ^ 2 - θ + 1) - (θ - 2) * ((θ + 1) * (2 : 𝓞 K)) -
        (2 : 𝓞 K) * (2 : 𝓞 K) = 2 by ring] at hcomb
  have hQ₂_ne_bot : Q₂ ≠ ⊥ := fun h ↦
    (by norm_num : (2 : 𝓞 K) ≠ 0) (by rwa [h, Ideal.mul_bot, eq_comm,
      Ideal.span_singleton_eq_bot] at hprod)
  have hQ₂_norm : Ideal.absNorm Q₂ = 4 := by
    have hn : Ideal.absNorm (cbrt7Ideal2 θ) * Ideal.absNorm Q₂ = 8 := by
      rw [← map_mul, hprod]; simpa using cbrt7_absNorm_span_natCast hmin hgen 2
    rw [cbrt7Ideal2_absNorm hmin hgen] at hn; omega
  have hvle : cbrt7Ideal2 θ * Q₂ ≤ v.asIdeal :=
    hprod.symm ▸ (Ideal.span_singleton_le_iff_mem _).mpr h2
  rcases v.isPrime.mul_le.mp hvle with hle2 | hleQ
  · have heq := eq_asIdeal_of_le_of_absNorm_prime v hle2
      (by rw [cbrt7Ideal2_absNorm hmin hgen]; exact Nat.prime_two)
    rw [classGroupMk_eq_mk0_of_eq v (mem_nonZeroDivisors_of_ne_zero (cbrt7Ideal2_ne_bot θ)) heq,
      ← cbrt7Class2_def]
    exact Subgroup.mem_zpowers _
  · have hv1 : Ideal.absNorm v.asIdeal ≠ 1 :=
      fun h ↦ v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    have hvpos : 0 < Ideal.absNorm v.asIdeal :=
      Ideal.absNorm_pos_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
    have hdvd : Ideal.absNorm v.asIdeal ∣ 4 := hQ₂_norm ▸ Ideal.absNorm_dvd_absNorm_of_le hleQ
    have hle4 : Ideal.absNorm v.asIdeal ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
    have hvnorm : Ideal.absNorm v.asIdeal = 4 := by
      have hne2 : Ideal.absNorm v.asIdeal ≠ 2 := fun hn2 ↦ by
        obtain ⟨φ, hbij⟩ := exists_bijective_zmod_hom v.isPrime.ne_top Nat.prime_two h2 hn2
        obtain ⟨x, hx⟩ := hbij.surjective (Ideal.Quotient.mk v.asIdeal θ)
        have h0 : φ (x ^ 2 - x + 1) = φ 0 := by
          simp only [map_add, map_sub, map_pow, map_one, map_zero, hx]
          rw [← map_pow, ← map_sub, ← map_one (Ideal.Quotient.mk v.asIdeal), ← map_add]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (hleQ (mem_span_pair_right _ _))
        exact (by decide : ∀ y : ZMod 2, y ^ 2 - y + 1 ≠ 0) x (hbij.injective h0)
      interval_cases hn : Ideal.absNorm v.asIdeal <;> simp_all
    have heq := eq_of_le_of_absNorm_eq hQ₂_ne_bot hleQ (hQ₂_norm.trans hvnorm.symm)
    have hcls : cbrt7Class2 θ * v.classGroupMk = 1 := by
      rw [cbrt7Class2_def, v.classGroupMk_eq_mk0, ← map_mul, ClassGroup.mk0_eq_one_iff]
      change (cbrt7Ideal2 θ * v.asIdeal).IsPrincipal
      rw [← heq, hprod]; exact ⟨2, rfl⟩
    rw [(inv_eq_of_mul_eq_one_right hcls).symm]
    exact inv_mem (Subgroup.mem_zpowers _)

private theorem cbrt7_prime_over_three_mem_zpowers (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (v : HeightOneSpectrum (𝓞 K))
    (h3 : (3 : 𝓞 K) ∈ v.asIdeal) :
    v.classGroupMk ∈ Subgroup.zpowers (cbrt7Class2 θ) := by
  have hvle : cbrt7Ideal3 θ ^ 3 ≤ v.asIdeal :=
    (cbrt7Ideal3_pow_three hmin).symm ▸ (Ideal.span_singleton_le_iff_mem _).mpr h3
  have hle3 : cbrt7Ideal3 θ ≤ v.asIdeal := by
    rw [pow_succ, pow_two] at hvle
    rcases v.isPrime.mul_le.mp hvle with hsq | h1
    · rcases v.isPrime.mul_le.mp hsq with h1 | h1 <;> exact h1
    · exact h1
  have heq := eq_asIdeal_of_le_of_absNorm_prime v hle3
    (by rw [cbrt7Ideal3_absNorm hmin hgen]; exact Nat.prime_three)
  rw [classGroupMk_eq_mk0_of_eq v (mem_nonZeroDivisors_of_ne_zero (cbrt7Ideal3_ne_bot θ)) heq,
    ← cbrt7Class3_def, cbrt7Class3_eq_inv_cbrt7Class2 hmin]
  exact inv_mem (Subgroup.mem_zpowers _)

private theorem cbrt7_prime_over_five_mem_zpowers (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (v : HeightOneSpectrum (𝓞 K))
    (h5 : (5 : 𝓞 K) ∈ v.asIdeal) (hle10 : Ideal.absNorm v.asIdeal ≤ 10) :
    v.classGroupMk ∈ Subgroup.zpowers (cbrt7Class2 θ) := by
  let I₅ : Ideal (𝓞 K) := Ideal.span {(5 : 𝓞 K), θ - 3}
  let Q₅ : Ideal (𝓞 K) := Ideal.span {(5 : 𝓞 K), θ ^ 2 + 3 * θ + 9}
  have hprod5 : I₅ * Q₅ = Ideal.span {(5 : 𝓞 K)} := by
    refine le_antisymm (cbrt7_span_two_ideal_le ?_ ?_ ?_ ?_)
      ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    · exact Ideal.mem_span_singleton.mpr ⟨5, by ring⟩
    · exact Ideal.mem_span_singleton.mpr ⟨θ ^ 2 + 3 * θ + 9, by ring⟩
    · exact Ideal.mem_span_singleton.mpr ⟨θ - 3, by ring⟩
    · exact Ideal.mem_span_singleton.mpr ⟨-4, by linear_combination cbrt7_pow_three hmin⟩
    · have ha := Ideal.mul_mem_mul (mem_span_pair_left (5 : 𝓞 K) (θ - 3))
        (mem_span_pair_left (5 : 𝓞 K) (θ ^ 2 + 3 * θ + 9))
      have hb := Ideal.mul_mem_mul (mem_span_pair_left (5 : 𝓞 K) (θ - 3))
        (mem_span_pair_right (5 : 𝓞 K) (θ ^ 2 + 3 * θ + 9))
      have hc := Ideal.mul_mem_mul (mem_span_pair_right (5 : 𝓞 K) (θ - 3))
        (mem_span_pair_left (5 : 𝓞 K) (θ ^ 2 + 3 * θ + 9))
      rw [show (5 : 𝓞 K) = 11 * ((5 : 𝓞 K) * (5 : 𝓞 K)) -
        2 * ((5 : 𝓞 K) * (θ ^ 2 + 3 * θ + 9) - (θ + 6) * ((θ - 3) * (5 : 𝓞 K))) by ring]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ 11 ha)
        (Ideal.mul_mem_left _ 2 (Ideal.sub_mem _ hb (Ideal.mul_mem_left _ (θ + 6) hc)))
  have hprod35 : cbrt7Ideal3 θ * I₅ = Ideal.span {θ + 2} := by
    rw [cbrt7Ideal3_def]
    refine le_antisymm (cbrt7_span_two_ideal_le ?_ ?_ ?_ ?_)
      ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    · exact Ideal.mem_span_singleton.mpr ⟨θ ^ 2 - 2 * θ + 4,
        by linear_combination -cbrt7_pow_three hmin⟩
    · exact Ideal.mem_span_singleton.mpr ⟨-θ ^ 2 + 2 * θ - 1,
        by linear_combination cbrt7_pow_three hmin⟩
    · exact Ideal.mem_span_singleton.mpr ⟨-θ ^ 2 + 2 * θ + 1,
        by linear_combination cbrt7_pow_three hmin⟩
    · exact Ideal.mem_span_singleton.mpr ⟨θ ^ 2 - θ - 2,
        by linear_combination -cbrt7_pow_three hmin⟩
    · have hθ2_3 : θ + 2 ∈ Ideal.span {(3 : 𝓞 K), θ - 1} := by
        rw [show θ + 2 = (θ - 1) + 3 by ring]
        exact Ideal.add_mem _ (mem_span_pair_right _ _) (mem_span_pair_left _ _)
      have hθ2_5 : θ + 2 ∈ I₅ := by
        rw [show θ + 2 = (θ - 3) + 5 by ring]
        exact Ideal.add_mem _ (mem_span_pair_right _ _) (mem_span_pair_left _ _)
      have ha := Ideal.mul_mem_mul (mem_span_pair_left (3 : 𝓞 K) (θ - 1)) hθ2_5
      have hb := Ideal.mul_mem_mul hθ2_3 (mem_span_pair_left (5 : 𝓞 K) (θ - 3))
      rw [show θ + 2 = 2 * ((3 : 𝓞 K) * (θ + 2)) - (θ + 2) * (5 : 𝓞 K) by ring]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ 2 ha) hb
  have hI₅_norm : Ideal.absNorm I₅ = 5 := by
    have hn : Ideal.absNorm (cbrt7Ideal3 θ) * Ideal.absNorm I₅ = 15 := by
      rw [← map_mul, hprod35, Ideal.absNorm_span_singleton]
      have h15 := cbrt7_norm_eq hmin hgen 2 1 0
      rw [show ((2 : ℤ) : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * θ + ((0 : ℤ) : 𝓞 K) * θ ^ 2 = θ + 2 by
        push_cast; ring] at h15
      rw [h15]; norm_num
    rw [cbrt7Ideal3_absNorm hmin hgen] at hn; omega
  have hvle : I₅ * Q₅ ≤ v.asIdeal := hprod5.symm ▸ (Ideal.span_singleton_le_iff_mem _).mpr h5
  rcases v.isPrime.mul_le.mp hvle with hleI | hleQ
  · have heq := eq_asIdeal_of_le_of_absNorm_prime v hleI (by rw [hI₅_norm]; exact Nat.prime_five)
    have hcls : cbrt7Class3 θ * v.classGroupMk = 1 := by
      rw [cbrt7Class3_def, v.classGroupMk_eq_mk0, ← map_mul, ClassGroup.mk0_eq_one_iff]
      change (cbrt7Ideal3 θ * v.asIdeal).IsPrincipal
      rw [← heq, hprod35]; exact ⟨θ + 2, rfl⟩
    rw [cbrt7Class3_eq_inv_cbrt7Class2 hmin] at hcls
    rw [show v.classGroupMk = cbrt7Class2 θ from
      inv_inv (cbrt7Class2 θ) ▸ (inv_eq_of_mul_eq_one_right hcls).symm]
    exact Subgroup.mem_zpowers _
  · exfalso
    have hQ₅_norm : Ideal.absNorm Q₅ = 25 := by
      have hn : Ideal.absNorm I₅ * Ideal.absNorm Q₅ = 125 := by
        rw [← map_mul, hprod5]; simpa using cbrt7_absNorm_span_natCast hmin hgen 5
      rw [hI₅_norm] at hn; omega
    have hv1 : Ideal.absNorm v.asIdeal ≠ 1 :=
      fun h ↦ v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    have hvpos : 0 < Ideal.absNorm v.asIdeal :=
      Ideal.absNorm_pos_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
    have hdvd : Ideal.absNorm v.asIdeal ∣ 25 := hQ₅_norm ▸ Ideal.absNorm_dvd_absNorm_of_le hleQ
    have hvnorm : Ideal.absNorm v.asIdeal = 5 := by
      interval_cases hn : Ideal.absNorm v.asIdeal <;> simp_all
    obtain ⟨φ, hbij⟩ := exists_bijective_zmod_hom v.isPrime.ne_top Nat.prime_five h5 hvnorm
    obtain ⟨x, hx⟩ := hbij.surjective (Ideal.Quotient.mk v.asIdeal θ)
    have h0 : φ (x ^ 2 + 3 * x + 9) = φ 0 := by
      simp only [map_add, map_mul, map_pow, map_ofNat, map_zero, hx]
      rw [← map_pow, ← map_ofNat (Ideal.Quotient.mk v.asIdeal) 3, ← map_mul, ← map_add,
        ← map_ofNat (Ideal.Quotient.mk v.asIdeal) 9, ← map_add]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hleQ (mem_span_pair_right _ _))
    exact (by decide : ∀ y : ZMod 5, y ^ 2 + 3 * y + 9 ≠ 0) x (hbij.injective h0)

private theorem cbrt7_prime_over_seven_mem_zpowers (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (v : HeightOneSpectrum (𝓞 K))
    (h7 : (7 : 𝓞 K) ∈ v.asIdeal) :
    v.classGroupMk ∈ Subgroup.zpowers (cbrt7Class2 θ) := by
  have hθmem : θ ∈ v.asIdeal := v.isPrime.mem_of_pow_mem 3 (by rwa [cbrt7_pow_three hmin])
  have hθnorm : Ideal.absNorm (Ideal.span {θ}) = 7 := by
    have hn := cbrt7_norm_eq hmin hgen 0 1 0
    simp only [Int.cast_zero, Int.cast_one, one_mul, zero_add, zero_mul, add_zero] at hn
    rw [Ideal.absNorm_span_singleton, hn]; norm_num
  have heq := eq_asIdeal_of_le_of_absNorm_prime v
    ((Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hθmem)
    (by rw [hθnorm]; decide)
  have hv1_cls : v.classGroupMk = 1 := by
    rw [v.classGroupMk_eq_mk0, ClassGroup.mk0_eq_one_iff, ← heq]
    exact ⟨θ, rfl⟩
  rw [hv1_cls]
  exact one_mem _

/-- The ideal class $\mathfrak{A}_2 = [\langle 2, \theta + 1 \rangle]$ generates the full ideal
class group $\mathrm{Cl}_K$. -/
theorem cbrt7_zpowers_cbrt7Class2_eq_top (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    Subgroup.zpowers (cbrt7Class2 θ) = ⊤ := by
  refine top_unique ?_
  rw [← TauCeti.NumberField.closure_classGroupMk_image_absNorm_le_eq_top K
    (cbrt7_minkowski_bound_le hmin hgen), Subgroup.closure_le]
  rintro C ⟨v, hvB, rfl⟩
  have hvle10 : Ideal.absNorm v.asIdeal ≤ 10 := by
    have hlt : (Ideal.absNorm v.asIdeal : ℝ) < 11 :=
      lt_of_le_of_lt hvB (by norm_num)
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
  have hvpos : 0 < Ideal.absNorm v.asIdeal :=
    Ideal.absNorm_pos_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  have hvne1 : Ideal.absNorm v.asIdeal ≠ 1 :=
    fun h ↦ v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have hdvd2520 : Ideal.absNorm v.asIdeal ∣ 2 ^ 3 * 3 ^ 2 * 5 * 7 := by
    interval_cases hn : Ideal.absNorm v.asIdeal <;> omega
  obtain ⟨m, hm⟩ := hdvd2520
  have hmem2520 : ((2 : 𝓞 K) ^ 3 * (3 : 𝓞 K) ^ 2 * (5 : 𝓞 K) * (7 : 𝓞 K)) ∈ v.asIdeal := by
    have hcast :
        ((2 : 𝓞 K) ^ 3 * (3 : 𝓞 K) ^ 2 * (5 : 𝓞 K) * (7 : 𝓞 K)) =
          (Ideal.absNorm v.asIdeal : 𝓞 K) * (m : 𝓞 K) := by
      exact_mod_cast hm
    rw [hcast]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem v.asIdeal)
  rcases v.isPrime.mem_or_mem hmem2520 with h235 | h7
  · rcases v.isPrime.mem_or_mem h235 with h23 | h5
    · rcases v.isPrime.mem_or_mem h23 with h2 | h3
      · exact cbrt7_prime_over_two_mem_zpowers hmin hgen v (v.isPrime.mem_of_pow_mem 3 h2)
      · exact cbrt7_prime_over_three_mem_zpowers hmin hgen v (v.isPrime.mem_of_pow_mem 2 h3)
    · exact cbrt7_prime_over_five_mem_zpowers hmin hgen v h5 hvle10
  · exact cbrt7_prime_over_seven_mem_zpowers hmin hgen v h7

/-- Every ideal class in $\mathrm{Cl}_K$ equals one of $\mathfrak{A}_1, \mathfrak{A}_2,
\mathfrak{A}_3$. -/
theorem cbrt7_classGroup_eq_or (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (C : ClassGroup (𝓞 K)) :
    C = cbrt7Class1 K ∨ C = cbrt7Class2 θ ∨ C = cbrt7Class3 θ := by
  have hmem : C ∈ Subgroup.zpowers (cbrt7Class2 θ) := by
    rw [cbrt7_zpowers_cbrt7Class2_eq_top hmin hgen]; trivial
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hdiv : n = 3 * (n / 3) + n % 3 := by omega
  have hmod0 : 0 ≤ n % 3 := by omega
  have hmod3 : n % 3 < 3 := by omega
  have hzpow : cbrt7Class2 θ ^ n = cbrt7Class2 θ ^ (n % 3) := by
    conv_lhs => rw [hdiv]
    rw [zpow_add, zpow_mul, zpow_ofNat, cbrt7Class2_pow_three hmin, one_zpow, one_mul]
  rw [hzpow]
  interval_cases hr : n % 3
  · left; simp
  · right; left; simp
  · right; right
    rw [cbrt7Class3_eq_inv_cbrt7Class2 hmin]
    calc
      cbrt7Class2 θ ^ (2 : ℤ) = cbrt7Class2 θ ^ 3 * (cbrt7Class2 θ)⁻¹ := by group
      _ = (cbrt7Class2 θ)⁻¹ := by rw [cbrt7Class2_pow_three hmin, one_mul]

/-- The ideal class group $\mathrm{Cl}_K$ of $\mathbb{Q}(\sqrt[3]{7})$ consists strictly of the
three explicit classes $\mathfrak{A}_1, \mathfrak{A}_2, \mathfrak{A}_3$. -/
theorem cbrt7_univ_classGroup (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    (Set.univ : Set (ClassGroup (𝓞 K))) =
      {cbrt7Class1 K, cbrt7Class2 θ, cbrt7Class3 θ} := by
  ext C
  simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
  exact cbrt7_classGroup_eq_or hmin hgen C

private theorem cbrt7_finset_univ_classGroup [DecidableEq (ClassGroup (𝓞 K))]
    (hmin : minpoly ℤ θ = X ^ 3 - C 7) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    (Finset.univ : Finset (ClassGroup (𝓞 K))) =
      {cbrt7Class1 K, cbrt7Class2 θ, cbrt7Class3 θ} := by
  ext C
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact cbrt7_classGroup_eq_or hmin hgen C

/-- The class number of $\mathbb{Q}(\sqrt[3]{7})$ equals $3$. -/
theorem cbrt7_classNumber_eq_three (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    NumberField.classNumber K = 3 := by
  classical
  obtain ⟨h12, h13, h23⟩ := cbrt7_classes_pairwise_ne hmin hgen
  have hnot1 : cbrt7Class1 K ∉ ({cbrt7Class2 θ, cbrt7Class3 θ} : Finset (ClassGroup (𝓞 K))) := by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h12, h13⟩
  rw [NumberField.classNumber, ← Finset.card_univ, cbrt7_finset_univ_classGroup hmin hgen,
    Finset.card_insert_of_notMem hnot1,
    Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr h23), Finset.card_singleton]

/-- Explicit Dedekind zeta residue of $\mathbb{Q}(\sqrt[3]{7})$:
$\rho_K = \frac{6\pi}{\sqrt{1323}} \log(4 + 2 \cdot 7^{1/3} + 49^{1/3})$. -/
theorem cbrt7_dedekindZeta_residue_eq (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    NumberField.dedekindZeta_residue K =
      6 * Real.pi / Real.sqrt 1323 *
        Real.log (4 + 2 * (7 : ℝ) ^ ((3 : ℝ)⁻¹) + (49 : ℝ) ^ ((3 : ℝ)⁻¹)) := by
  have hdiv := cbrt7_dedekindZeta_residue_div_classNumber hmin hgen
  rw [cbrt7_classNumber_eq_three hmin hgen, Nat.cast_ofNat, div_eq_iff (by norm_num)] at hdiv
  rw [hdiv]
  ring

/-- Partition of $k$-free integral ideals of $\mathbb{Q}(\sqrt[3]{7})$ of norm at most $X$ across
its three ideal classes $\mathfrak{A}_1, \mathfrak{A}_2, \mathfrak{A}_3$. -/
theorem cbrt7_sum_kFreeClassCount (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (k : ℕ) (X : ℝ) :
    kFreeClassCount K k X (cbrt7Class1 K) +
      kFreeClassCount K k X (cbrt7Class2 θ) +
      kFreeClassCount K k X (cbrt7Class3 θ) =
        kFreeIdealCount K k X := by
  classical
  obtain ⟨h12, h13, h23⟩ := cbrt7_classes_pairwise_ne hmin hgen
  have hnot1 : cbrt7Class1 K ∉ ({cbrt7Class2 θ, cbrt7Class3 θ} : Finset (ClassGroup (𝓞 K))) := by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h12, h13⟩
  rw [← sum_kFreeClassCount K k X, cbrt7_finset_univ_classGroup hmin hgen,
    Finset.sum_insert hnot1, Finset.sum_insert (Finset.notMem_singleton.mpr h23),
    Finset.sum_singleton, add_assoc]

end IdealArithmetic

/-! ### 4. Concrete Instantiations on `RatAdjoinCbrt7` -/

/-- The three ideal classes $\mathfrak{A}_1, \mathfrak{A}_2, \mathfrak{A}_3$ of `RatAdjoinCbrt7`
are pairwise distinct. -/
theorem ratAdjoinCbrt7_classes_pairwise_ne :
    cbrt7Class1 RatAdjoinCbrt7 ≠ cbrt7Class2 cbrt7Int ∧
      cbrt7Class1 RatAdjoinCbrt7 ≠ cbrt7Class3 cbrt7Int ∧
      cbrt7Class2 cbrt7Int ≠ cbrt7Class3 cbrt7Int :=
  cbrt7_classes_pairwise_ne minpoly_cbrt7Int adjoin_cbrt7Int

/-- Exhaustion of the ideal class group of `RatAdjoinCbrt7` by
$\mathfrak{A}_1, \mathfrak{A}_2, \mathfrak{A}_3$. -/
theorem ratAdjoinCbrt7_univ_classGroup :
    (Set.univ : Set (ClassGroup (𝓞 RatAdjoinCbrt7))) =
      {cbrt7Class1 RatAdjoinCbrt7, cbrt7Class2 cbrt7Int, cbrt7Class3 cbrt7Int} :=
  cbrt7_univ_classGroup minpoly_cbrt7Int adjoin_cbrt7Int

/-- The concrete cubic field `RatAdjoinCbrt7` has class number $3$. -/
theorem ratAdjoinCbrt7_classNumber_eq_three :
    NumberField.classNumber RatAdjoinCbrt7 = 3 :=
  cbrt7_classNumber_eq_three minpoly_cbrt7Int adjoin_cbrt7Int

/-- Explicit Dedekind zeta residue of the concrete cubic field `RatAdjoinCbrt7`. -/
theorem ratAdjoinCbrt7_dedekindZeta_residue :
    NumberField.dedekindZeta_residue RatAdjoinCbrt7 =
      6 * Real.pi / Real.sqrt 1323 *
        Real.log (4 + 2 * (7 : ℝ) ^ ((3 : ℝ)⁻¹) + (49 : ℝ) ^ ((3 : ℝ)⁻¹)) :=
  cbrt7_dedekindZeta_residue_eq minpoly_cbrt7Int adjoin_cbrt7Int

/-- Partition of $k$-free integral ideals of `RatAdjoinCbrt7` across its three ideal classes. -/
theorem ratAdjoinCbrt7_sum_kFreeClassCount (k : ℕ) (X : ℝ) :
    kFreeClassCount RatAdjoinCbrt7 k X (cbrt7Class1 RatAdjoinCbrt7) +
      kFreeClassCount RatAdjoinCbrt7 k X (cbrt7Class2 cbrt7Int) +
      kFreeClassCount RatAdjoinCbrt7 k X (cbrt7Class3 cbrt7Int) =
        kFreeIdealCount RatAdjoinCbrt7 k X :=
  cbrt7_sum_kFreeClassCount minpoly_cbrt7Int adjoin_cbrt7Int k X

end Papers.arxiv_2608_13509
