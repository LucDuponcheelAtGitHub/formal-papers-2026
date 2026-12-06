module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Linear Operators on
   Polynomials and $K$-Positivity Preserver -- A journey from analysis to algebra and back",
   arXiv:2602.10926 (v1), https://arxiv.org/abs/2602.10926. Original paper copyright (c) 2026
   Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Hamburger
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.RingTheory.Polynomial.DegreeLT

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Eventually Positive Semigroups on Real Polynomials: Definitions and First Example

Formalization of the general definition of eventually positive semigroups and Section 11.1 (the
cubic Euler semigroup $(e^{t (x \partial_x)^3})_{t \ge 0}$ on $\mathbb{R}[x]_{\le 4}$ and its
pointwise eventual positivity on all of $\mathbb{R}[x]$) from Chapter 11 of Philipp J. di Dio,
*Linear Operators on Polynomials and $K$-Positivity Preserver -- A journey from analysis to algebra
and back* (`arXiv:2602.10926v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.10926».degreeLEPosCone`, `Papers.«arxiv-2602.10926».IsEventuallyPositiveOn`,
  `Papers.«arxiv-2602.10926».monomialBasis`,
  `Papers.«arxiv-2602.10926».exists_sq_add_sq_mem_degreeLE_of_mem_degreeLEPosCone`.
* `Papers.«arxiv-2602.10926».eulerOp`, `Papers.«arxiv-2602.10926».eulerCubeOp`,
  `Papers.«arxiv-2602.10926».eulerCubeSemigroup`,
  `Papers.«arxiv-2602.10926».toMatrix_eulerCubeSemigroup_eq_exp`,
  `Papers.«arxiv-2602.10926».eulerCubeHankel`,
  `Papers.«arxiv-2602.10926».eulerCubeSemigroup_preserves_degreeLEPosCone_iff_posSemidef`,
  `Papers.«arxiv-2602.10926».eulerCubeCharPoly`, `Papers.«arxiv-2602.10926».eulerCubeRoot`,
  `Papers.«arxiv-2602.10926».eulerCubeThreshold`,
  `Papers.«arxiv-2602.10926».eulerCubeThreshold_mem_Ioo`,
  `Papers.«arxiv-2602.10926».eulerCubeSemigroup_eventuallyPositive`.
* `Papers.«arxiv-2602.10926».eulerCubePolySemigroup`,
  `Papers.«arxiv-2602.10926».exists_eulerCubePolySemigroup_nonneg_of_eval_nonneg`.

## Source correspondence

* `2026-02-10_MomenteOperators.tex`, Chapter 11
  (lines 5750–5915, `arXiv:2602.10926v1`):
  - Definition (lines 5757–5767): `IsEventuallyPositiveOn`.
  - Section 11.1 (Proposition 138, lines 5774–5860): `eulerCubeOp`, `eulerCubeSemigroup`,
    `eulerCubeHankel`, `eulerCubeThreshold_mem_Ioo`, `eulerCubeSemigroup_eventuallyPositive`.
  - Remark (lines 5887–5899): `eulerCubePolySemigroup`,
    `exists_eulerCubePolySemigroup_nonneg_of_eval_nonneg`.
-/

public section

namespace Papers.arxiv_2602_10926

open Filter Matrix Module NormedSpace Polynomial Set
open scoped Polynomial Topology

section GeneralDefinitions

/-- The cone $\mathrm{pos}(\mathbb{R})_{\le d}$ of univariate real polynomials of degree at most $d$
that are nonnegative on $\mathbb{R}$. -/
@[expose, nolint defsWithUnderscore] def degreeLEPosCone (d : ℕ) : Set (degreeLE ℝ d) :=
  {p | ∀ x : ℝ, 0 ≤ (p : ℝ[X]).eval x}

/-- Definitional unfolding of `degreeLEPosCone`. -/
lemma degreeLEPosCone_def (d : ℕ) :
    degreeLEPosCone d = {p : degreeLE ℝ d | ∀ x : ℝ, 0 ≤ (p : ℝ[X]).eval x} :=
  by rfl

/-- Membership in `degreeLEPosCone d` means pointwise nonnegativity on $\mathbb{R}$. -/
@[simp, grind =]
theorem mem_degreeLEPosCone_iff {d : ℕ} {p : degreeLE ℝ d} :
    p ∈ degreeLEPosCone d ↔ ∀ x : ℝ, 0 ≤ (p : ℝ[X]).eval x :=
  by exact Iff.rfl

/-- A one-parameter family $(T_t)_{t \ge 0}$ of linear operators on a real vector space $E$ is
*eventually positive* on a cone $C \subseteq E$ if $T_0$ preserves $C$ and there exists $\tau > 0$
such that $T_t$ fails to preserve $C$ for all $t \in (0, \tau)$ and preserves $C$ for all
$t \ge \tau$. -/
@[expose, nolint defsWithUnderscore]
def IsEventuallyPositiveOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : Set E) (T : ℝ → (E →ₗ[ℝ] E)) : Prop :=
  (∀ p ∈ C, T 0 p ∈ C) ∧
    ∃ τ > 0, (∀ t ∈ Set.Ioo 0 τ, ¬ ∀ p ∈ C, T t p ∈ C) ∧
      (∀ t ≥ τ, ∀ p ∈ C, T t p ∈ C)

/-- Definitional unfolding of `IsEventuallyPositiveOn`. -/
lemma isEventuallyPositiveOn_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : Set E) (T : ℝ → (E →ₗ[ℝ] E)) :
    IsEventuallyPositiveOn C T =
      ((∀ p ∈ C, T 0 p ∈ C) ∧
        ∃ τ > 0, (∀ t ∈ Set.Ioo 0 τ, ¬ ∀ p ∈ C, T t p ∈ C) ∧
          (∀ t ≥ τ, ∀ p ∈ C, T t p ∈ C)) :=
  by rfl

/-- Characterization of `IsEventuallyPositiveOn`. -/
@[simp, grind =]
theorem isEventuallyPositiveOn_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} {T : ℝ → (E →ₗ[ℝ] E)} :
    IsEventuallyPositiveOn C T ↔
      (∀ p ∈ C, T 0 p ∈ C) ∧
        ∃ τ > 0, (∀ t ∈ Set.Ioo 0 τ, ¬ ∀ p ∈ C, T t p ∈ C) ∧
          (∀ t ≥ τ, ∀ p ∈ C, T t p ∈ C) :=
  by exact Iff.rfl

/-- When $T_0 = \mathrm{id}$, `IsEventuallyPositiveOn C T` reduces to existence of a threshold
$\tau > 0$ separating non-preservation on $(0, \tau)$ from preservation on $[\tau, \infty)$. -/
theorem isEventuallyPositiveOn_of_zero_eq_id {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} {T : ℝ → (E →ₗ[ℝ] E)} (h0 : T 0 = LinearMap.id)
    (hτ : ∃ τ > 0, (∀ t ∈ Set.Ioo 0 τ, ¬ ∀ p ∈ C, T t p ∈ C) ∧
      (∀ t ≥ τ, ∀ p ∈ C, T t p ∈ C)) :
    IsEventuallyPositiveOn C T :=
  ⟨fun p hp ↦ by simpa [h0] using hp, hτ⟩

/-- The standard monomial basis $(1, X, \dots, X^d)$ of `Polynomial.degreeLE ℝ d`. -/
@[nolint defsWithUnderscore]
noncomputable def monomialBasis (d : ℕ) : Basis (Fin (d + 1)) ℝ (degreeLE ℝ d) :=
  (degreeLT.basis ℝ (d + 1)).map (LinearEquiv.ofEq _ _ degreeLT_succ_eq_degreeLE)

@[simp, grind =]
theorem monomialBasis_val (d : ℕ) (k : Fin (d + 1)) :
    (monomialBasis d k : ℝ[X]) = X ^ (k : ℕ) := by
  simp [monomialBasis]

@[simp, grind =]
theorem monomialBasis_repr (d : ℕ) (p : degreeLE ℝ d) (k : Fin (d + 1)) :
    (monomialBasis d).repr p k = (p : ℝ[X]).coeff k := by
  simp [monomialBasis]

/-- A sum of two squares $A^2 + B^2$ in $\mathbb{R}[X]$ has degree at most $2m$ if and only if both
$A$ and $B$ have degree at most $m$. -/
theorem sq_add_sq_mem_degreeLE_iff {m : ℕ} {A B : ℝ[X]} :
    A ^ 2 + B ^ 2 ∈ degreeLE ℝ (2 * m) ↔ A ∈ degreeLE ℝ m ∧ B ∈ degreeLE ℝ m := by
  constructor
  · intro hAB
    rw [mem_degreeLE] at hAB
    have hzero : ∀ k, 2 * m < k → (A ^ 2 + B ^ 2).coeff k = 0 := fun k hk ↦
      coeff_eq_zero_of_degree_lt (hAB.trans_lt (WithBot.coe_lt_coe.mpr hk))
    have hnat_le : ∀ P Q : ℝ[X],
        (∀ k, 2 * m < k → (P ^ 2 + Q ^ 2).coeff k = 0) → P.natDegree ≤ m := by
      intro P Q hz
      by_contra hlt
      push Not at hlt
      set M : ℕ := max P.natDegree Q.natDegree
      have hM : m < M := lt_of_lt_of_le hlt (le_max_left _ _)
      have hP_le : P.natDegree ≤ M := le_max_left _ _
      have hQ_le : Q.natDegree ≤ M := le_max_right _ _
      have hcoeff_sq : ∀ R : ℝ[X], R.natDegree ≤ M → (R ^ 2).coeff (2 * M) = R.coeff M ^ 2 := by
        intro R hR
        rw [sq, coeff_mul, Finset.sum_eq_single (M, M)]
        · ring
        · intro x hx hne
          rw [Finset.mem_antidiagonal] at hx
          have hgt : M < x.1 ∨ M < x.2 := by
            by_contra hle; push Not at hle; exact hne (Prod.ext (by omega) (by omega))
          rcases hgt with h1 | h2
          · rw [coeff_eq_zero_of_natDegree_lt (hR.trans_lt h1), zero_mul]
          · rw [coeff_eq_zero_of_natDegree_lt (hR.trans_lt h2), mul_zero]
        · intro hmem; simp only [Finset.mem_antidiagonal] at hmem; exfalso; omega
      have hsum0 : P.coeff M ^ 2 + Q.coeff M ^ 2 = 0 := by
        have h2M := hz (2 * M) (by omega)
        rwa [coeff_add, hcoeff_sq P hP_le, hcoeff_sq Q hQ_le] at h2M
      have hPM0 : P.coeff M = 0 := by nlinarith [sq_nonneg (P.coeff M), sq_nonneg (Q.coeff M)]
      have hQM0 : Q.coeff M = 0 := by nlinarith [sq_nonneg (P.coeff M), sq_nonneg (Q.coeff M)]
      rcases le_total P.natDegree Q.natDegree with hPQ | hQP
      · have hMeq : M = Q.natDegree := max_eq_right hPQ
        have hQne : Q ≠ 0 := fun h0 ↦ by simp [h0] at hMeq; omega
        exact leadingCoeff_ne_zero.mpr hQne (by simpa [hMeq] using hQM0)
      · have hMeq : M = P.natDegree := max_eq_left hQP
        have hPne : P ≠ 0 := fun h0 ↦ by simp [h0] at hMeq; omega
        exact leadingCoeff_ne_zero.mpr hPne (by simpa [hMeq] using hPM0)
    have hA_nat : A.natDegree ≤ m := hnat_le A B hzero
    have hB_nat : B.natDegree ≤ m := hnat_le B A fun k hk ↦ by rw [add_comm]; exact hzero k hk
    exact ⟨mem_degreeLE.mpr (degree_le_natDegree.trans (Nat.cast_le.mpr hA_nat)),
      mem_degreeLE.mpr (degree_le_natDegree.trans (Nat.cast_le.mpr hB_nat))⟩
  · rintro ⟨hA, hB⟩
    rw [mem_degreeLE] at hA hB ⊢
    have hsq_le : ∀ P : ℝ[X], P.degree ≤ m → (P ^ 2).degree ≤ (2 * m : ℕ) := fun P hP ↦ by
      rw [sq]
      refine (degree_mul_le P P).trans ((add_le_add hP hP).trans_eq ?_)
      norm_cast; ring
    exact (degree_add_le _ _).trans (max_le (hsq_le A hA) (hsq_le B hB))

/-- Every polynomial in $\mathrm{pos}(\mathbb{R})_{\le 2m}$ is a sum of two squares of polynomials
in $\mathbb{R}[X]_{\le m}$. -/
theorem exists_sq_add_sq_mem_degreeLE_of_mem_degreeLEPosCone {m : ℕ} {p : degreeLE ℝ (2 * m)}
    (hp : p ∈ degreeLEPosCone (2 * m)) :
    ∃ A B : degreeLE ℝ m, (p : ℝ[X]) = (A : ℝ[X]) ^ 2 + (B : ℝ[X]) ^ 2 := by
  obtain ⟨A, B, hAB⟩ := exists_sq_add_sq_iff_eval_nonneg.mpr (mem_degreeLEPosCone_iff.mp hp)
  have hmem : A ^ 2 + B ^ 2 ∈ degreeLE ℝ (2 * m) := hAB ▸ p.2
  obtain ⟨hA, hB⟩ := sq_add_sq_mem_degreeLE_iff.mp hmem
  exact ⟨⟨A, hA⟩, ⟨B, hB⟩, hAB⟩

private lemma exp_lower_taylor (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ) ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx n

private lemma exp_upper_taylor (n : ℕ) (hn : 0 < n) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ (∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ)) +
      x ^ n * ((n : ℝ) + 1) / ((n.factorial : ℝ) * n) :=
  Real.exp_bound' hx0 hx1 hn

end GeneralDefinitions

section EulerCubeExample

/-- The Euler operator $x \partial_x$ restricted to $\mathbb{R}[X]_{\le d}$. -/
@[nolint defsWithUnderscore]
noncomputable def eulerOp (d : ℕ) : degreeLE ℝ d →ₗ[ℝ] degreeLE ℝ d where
  toFun p := ⟨X * (p : ℝ[X]).derivative, by
    rw [mem_degreeLE]
    by_cases hp' : (p : ℝ[X]).derivative = 0
    · simp [hp']
    · have hp : (p : ℝ[X]) ≠ 0 := fun h0 ↦ hp' (by simp [h0])
      have hp_nat_ne : (p : ℝ[X]).natDegree ≠ 0 := fun h0 ↦
        hp' (by rw [eq_C_of_natDegree_eq_zero h0, derivative_C])
      have hpdeg : (p : ℝ[X]).natDegree ≤ d := by
        simpa [degree_eq_natDegree hp] using mem_degreeLE.mp p.2
      have hderiv_lt : (p : ℝ[X]).derivative.natDegree < (p : ℝ[X]).natDegree :=
        natDegree_derivative_lt hp_nat_ne
      refine degree_le_natDegree.trans (Nat.cast_le.mpr ?_)
      exact (natDegree_mul_le.trans (by rw [natDegree_X]; omega)).trans hpdeg⟩
  map_add' p q := by ext1; simp [mul_add]
  map_smul' c p := by ext1; simp

/-- Definitional unfolding of `eulerOp`. -/
lemma eulerOp_def (d : ℕ) (p : degreeLE ℝ d) :
    (eulerOp d p : ℝ[X]) = X * (p : ℝ[X]).derivative :=
  by rfl

@[simp, grind =]
theorem eulerOp_monomialBasis (d : ℕ) (k : Fin (d + 1)) :
    eulerOp d (monomialBasis d k) = (k : ℝ) • monomialBasis d k := by
  ext1
  rcases Nat.eq_zero_or_pos (k : ℕ) with hk | hk
  · simp [eulerOp_def, hk]
  · simp only [eulerOp_def, monomialBasis_val, derivative_X_pow, Submodule.coe_smul, smul_eq_C_mul]
    rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hk]

/-- The generator $(x \partial_x)^3$ on $\mathbb{R}[X]_{\le 4}$. -/
@[nolint defsWithUnderscore]
noncomputable def eulerCubeOp : degreeLE ℝ 4 →ₗ[ℝ] degreeLE ℝ 4 :=
  eulerOp 4 * eulerOp 4 * eulerOp 4

/-- Definitional unfolding of `eulerCubeOp`. -/
lemma eulerCubeOp_def : eulerCubeOp = eulerOp 4 * eulerOp 4 * eulerOp 4 :=
  by rfl

/-- Action of `eulerCubeOp` on the monomial basis of `degreeLE ℝ 4`. -/
@[grind =]
theorem eulerCubeOp_monomialBasis (k : Fin 5) :
    eulerCubeOp (monomialBasis 4 k) = ((k : ℝ) ^ 3) • monomialBasis 4 k := by
  rw [eulerCubeOp_def, mul_apply_eq_comp, mul_apply_eq_comp, eulerOp_monomialBasis, map_smul,
    eulerOp_monomialBasis, smul_smul, map_smul, eulerOp_monomialBasis, smul_smul]
  congr 1; ring

/-- The semigroup $T_t = e^{t (x \partial_x)^3}$ on $\mathbb{R}[X]_{\le 4}$, sending
$\sum_{k=0}^4 a_k X^k \mapsto \sum_{k=0}^4 a_k e^{k^3 t} X^k$. -/
@[nolint defsWithUnderscore]
noncomputable def eulerCubeSemigroup (t : ℝ) : degreeLE ℝ 4 →ₗ[ℝ] degreeLE ℝ 4 :=
  (monomialBasis 4).constr ℝ fun k ↦ Real.exp ((k : ℝ) ^ 3 * t) • monomialBasis 4 k

/-- Definitional unfolding of `eulerCubeSemigroup`. -/
lemma eulerCubeSemigroup_def (t : ℝ) :
    eulerCubeSemigroup t =
      (monomialBasis 4).constr ℝ fun k ↦ Real.exp ((k : ℝ) ^ 3 * t) • monomialBasis 4 k :=
  by rfl

/-- Action of `eulerCubeSemigroup t` on the monomial basis of `degreeLE ℝ 4`. -/
@[grind =]
theorem eulerCubeSemigroup_monomialBasis (t : ℝ) (k : Fin 5) :
    eulerCubeSemigroup t (monomialBasis 4 k) = Real.exp ((k : ℝ) ^ 3 * t) • monomialBasis 4 k := by
  rw [eulerCubeSemigroup_def, Basis.constr_basis]

/-- Explicit expansion of `eulerCubeSemigroup t p` in the monomial basis of $\mathbb{R}[X]_{\le 4}$.
-/
theorem eulerCubeSemigroup_apply_val (t : ℝ) (p : degreeLE ℝ 4) :
    (eulerCubeSemigroup t p : ℝ[X]) =
      ∑ k : Fin 5, C ((p : ℝ[X]).coeff k * Real.exp ((k : ℝ) ^ 3 * t)) * X ^ (k : ℕ) := by
  conv_lhs => rw [← (monomialBasis 4).sum_repr p]
  simp only [map_sum, map_smul, eulerCubeSemigroup_monomialBasis, Submodule.coe_sum,
    Submodule.coe_smul, monomialBasis_repr, monomialBasis_val, smul_smul, smul_eq_C_mul]

@[simp]
theorem eulerCubeSemigroup_zero : eulerCubeSemigroup 0 = LinearMap.id := by
  apply (monomialBasis 4).ext
  intro k
  rw [eulerCubeSemigroup_monomialBasis, LinearMap.id_apply]
  simp

/-- One-parameter semigroup law $T_{s + t} = T_s \circ T_t$ for `eulerCubeSemigroup`. -/
theorem eulerCubeSemigroup_add (s t : ℝ) :
    eulerCubeSemigroup (s + t) = (eulerCubeSemigroup s).comp (eulerCubeSemigroup t) := by
  apply (monomialBasis 4).ext
  intro k
  rw [LinearMap.comp_apply, eulerCubeSemigroup_monomialBasis, eulerCubeSemigroup_monomialBasis,
    map_smul, eulerCubeSemigroup_monomialBasis, smul_smul, mul_add, Real.exp_add]
  congr 1; ring

/-- Diagonal matrix representation of `eulerCubeOp` in the monomial basis of
$\mathbb{R}[X]_{\le 4}$. -/
theorem toMatrix_eulerCubeOp :
    LinearMap.toMatrixAlgEquiv (monomialBasis 4) eulerCubeOp =
      Matrix.diagonal fun k : Fin 5 ↦ ((k : ℝ) ^ 3) := by
  ext i j
  rw [LinearMap.toMatrixAlgEquiv_apply, eulerCubeOp_monomialBasis, map_smul, Basis.repr_self,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Diagonal matrix representation of `eulerCubeSemigroup t` in the monomial basis of
$\mathbb{R}[X]_{\le 4}$. -/
theorem toMatrix_eulerCubeSemigroup (t : ℝ) :
    LinearMap.toMatrixAlgEquiv (monomialBasis 4) (eulerCubeSemigroup t) =
      Matrix.diagonal fun k : Fin 5 ↦ Real.exp ((k : ℝ) ^ 3 * t) := by
  ext i j
  rw [LinearMap.toMatrixAlgEquiv_apply, eulerCubeSemigroup_monomialBasis, map_smul,
    Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Matrix exponential identity: in the monomial basis of $\mathbb{R}[X]_{\le 4}$,
`eulerCubeSemigroup t` equals $\exp(t \cdot \mathrm{eulerCubeOp})$. -/
theorem toMatrix_eulerCubeSemigroup_eq_exp (t : ℝ) :
    LinearMap.toMatrixAlgEquiv (monomialBasis 4) (eulerCubeSemigroup t) =
      NormedSpace.exp (t • LinearMap.toMatrixAlgEquiv (monomialBasis 4) eulerCubeOp) := by
  rw [toMatrix_eulerCubeSemigroup, toMatrix_eulerCubeOp, ← Matrix.diagonal_smul,
    Matrix.exp_diagonal]
  congr 1
  rw [NormedSpace.exp_eq_tsum ℝ]
  ext k
  have hsum : HasSum (fun n : ℕ ↦ (n.factorial⁻¹ : ℝ) • ((t • fun j : Fin 5 ↦ (j : ℝ) ^ 3) ^ n))
      (fun j : Fin 5 ↦ Real.exp ((j : ℝ) ^ 3 * t)) :=
    Pi.hasSum.mpr fun j ↦ by
      have hs : HasSum (fun n : ℕ ↦ ((j : ℝ) ^ 3 * t) ^ n / (n.factorial : ℝ))
          (Real.exp ((j : ℝ) ^ 3 * t)) :=
        Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp ((j : ℝ) ^ 3 * t)
      refine hs.congr_fun fun n ↦ ?_
      simp [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, div_eq_inv_mul, mul_pow, mul_comm t]
  exact congrFun hsum.tsum_eq.symm k

/-- Operator exponential identity: `eulerCubeSemigroup t` equals
$\exp(t \cdot \mathrm{eulerCubeOp})$ pulled back through `LinearMap.toMatrixAlgEquiv`. -/
theorem eulerCubeSemigroup_eq_exp (t : ℝ) :
    eulerCubeSemigroup t =
      (LinearMap.toMatrixAlgEquiv (monomialBasis 4)).symm
        (NormedSpace.exp (t • LinearMap.toMatrixAlgEquiv (monomialBasis 4) eulerCubeOp)) := by
  rw [← toMatrix_eulerCubeSemigroup_eq_exp, AlgEquiv.symm_apply_apply]

/-- Pointwise operator-series representation:
$(T_t p)(x) = \sum_{n=0}^{\infty} \frac{t^n}{n!} ((A^n p)(x))$. -/
theorem hasSum_eulerCubeSemigroup_eval (t : ℝ) (p : degreeLE ℝ 4) (x : ℝ) :
    HasSum
      (fun n : ℕ ↦ (t ^ n / (n.factorial : ℝ)) * (((eulerCubeOp ^ n) p : ℝ[X]).eval x))
      ((eulerCubeSemigroup t p : ℝ[X]).eval x) := by
  have hpow : ∀ n : ℕ, (((eulerCubeOp ^ n) p : ℝ[X]).eval x) =
      ∑ k : Fin 5, (p : ℝ[X]).coeff k * ((k : ℝ) ^ 3) ^ n * x ^ (k : ℕ) := by
    intro n
    have hbasis : ∀ k : Fin 5, (eulerCubeOp ^ n) (monomialBasis 4 k) =
        (((k : ℝ) ^ 3) ^ n) • monomialBasis 4 k := by
      induction n with
      | zero => intro k; simp
      | succ m ihm =>
        intro k
        rw [pow_succ', mul_apply_eq_comp, ihm, map_smul, eulerCubeOp_monomialBasis, smul_smul,
          ← pow_succ]
    conv_lhs => rw [← (monomialBasis 4).sum_repr p]
    simp only [map_sum, map_smul, hbasis, Submodule.coe_sum, Submodule.coe_smul,
      monomialBasis_repr, monomialBasis_val, smul_smul, smul_eq_C_mul, eval_finsetSum, eval_mul,
      eval_C, eval_pow, eval_X]
  have hsum_k : ∀ k : Fin 5,
      HasSum (fun n : ℕ ↦ (t ^ n / (n.factorial : ℝ)) *
        ((p : ℝ[X]).coeff k * ((k : ℝ) ^ 3) ^ n * x ^ (k : ℕ)))
        ((p : ℝ[X]).coeff k * Real.exp ((k : ℝ) ^ 3 * t) * x ^ (k : ℕ)) := fun k ↦ by
    have hs : HasSum (fun n : ℕ ↦ ((k : ℝ) ^ 3 * t) ^ n / (n.factorial : ℝ))
        (Real.exp ((k : ℝ) ^ 3 * t)) :=
      Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp ((k : ℝ) ^ 3 * t)
    have hexp := hs.mul_left ((p : ℝ[X]).coeff k * x ^ (k : ℕ))
    rw [show (p : ℝ[X]).coeff k * Real.exp ((k : ℝ) ^ 3 * t) * x ^ (k : ℕ) =
      (p : ℝ[X]).coeff k * x ^ (k : ℕ) * Real.exp ((k : ℝ) ^ 3 * t) by ring]
    refine hexp.congr_fun fun n ↦ ?_
    rw [mul_pow]; ring
  have htot := hasSum_sum (s := Finset.univ) fun k _ ↦ hsum_k k
  have hfn : (fun n : ℕ ↦ (t ^ n / (n.factorial : ℝ)) * (((eulerCubeOp ^ n) p : ℝ[X]).eval x)) =
      (fun n : ℕ ↦ ∑ k : Fin 5, (t ^ n / (n.factorial : ℝ)) *
        ((p : ℝ[X]).coeff k * ((k : ℝ) ^ 3) ^ n * x ^ (k : ℕ))) := by
    ext n; rw [hpow n, Finset.mul_sum]
  have hval : (eulerCubeSemigroup t p : ℝ[X]).eval x =
      ∑ k : Fin 5, (p : ℝ[X]).coeff k * Real.exp ((k : ℝ) ^ 3 * t) * x ^ (k : ℕ) := by
    rw [eulerCubeSemigroup_apply_val, eval_finsetSum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [eval_mul, eval_C, eval_pow, eval_X]
  rw [hfn, hval]
  exact htot

/-- Generator differential equation $\frac{d}{dt} (T_t p)(x) = (A T_t p)(x)$. -/
theorem hasDerivAt_eulerCubeSemigroup_eval (t : ℝ) (p : degreeLE ℝ 4) (x : ℝ) :
    HasDerivAt (fun s ↦ (eulerCubeSemigroup s p : ℝ[X]).eval x)
      ((eulerCubeOp (eulerCubeSemigroup t p) : ℝ[X]).eval x) t := by
  have heval_s : ∀ s : ℝ, (eulerCubeSemigroup s p : ℝ[X]).eval x =
      ∑ k : Fin 5, (p : ℝ[X]).coeff k * Real.exp ((k : ℝ) ^ 3 * s) * x ^ (k : ℕ) := fun s ↦ by
    rw [eulerCubeSemigroup_apply_val, eval_finsetSum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp
  have hderiv_k : ∀ k : Fin 5,
      HasDerivAt (fun s ↦ (p : ℝ[X]).coeff k * Real.exp ((k : ℝ) ^ 3 * s) * x ^ (k : ℕ))
        ((p : ℝ[X]).coeff k * (Real.exp ((k : ℝ) ^ 3 * t) * (k : ℝ) ^ 3) * x ^ (k : ℕ)) t :=
    fun k ↦ by
      have hexp := ((Real.hasDerivAt_exp ((k : ℝ) ^ 3 * t)).comp t
        ((hasDerivAt_id t).const_mul ((k : ℝ) ^ 3))).const_mul ((p : ℝ[X]).coeff k)
      have hmul := hexp.mul_const (x ^ (k : ℕ))
      have hfn : (fun s ↦ (p : ℝ[X]).coeff k * Real.exp ((k : ℝ) ^ 3 * s) * x ^ (k : ℕ)) =
          (fun y ↦ (p : ℝ[X]).coeff k * (Real.exp ∘ HMul.hMul ((k : ℝ) ^ 3)) y * x ^ (k : ℕ)) :=
        rfl
      rw [hfn]
      convert hmul using 1
      ring
  have hsum_deriv :
      HasDerivAt (fun s ↦ ∑ k : Fin 5, (p : ℝ[X]).coeff k * Real.exp ((k : ℝ) ^ 3 * s) *
        x ^ (k : ℕ))
        (∑ k : Fin 5, (p : ℝ[X]).coeff k * (Real.exp ((k : ℝ) ^ 3 * t) * (k : ℝ) ^ 3) *
          x ^ (k : ℕ)) t :=
    HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hderiv_k k
  have hrhs : (eulerCubeOp (eulerCubeSemigroup t p) : ℝ[X]).eval x =
      ∑ k : Fin 5, (p : ℝ[X]).coeff k * (Real.exp ((k : ℝ) ^ 3 * t) * (k : ℝ) ^ 3) *
        x ^ (k : ℕ) := by
    conv_lhs => rw [← (monomialBasis 4).sum_repr p]
    simp only [map_sum, map_smul, eulerCubeSemigroup_monomialBasis, eulerCubeOp_monomialBasis,
      Submodule.coe_sum, Submodule.coe_smul, monomialBasis_repr, monomialBasis_val,
      smul_smul, smul_eq_C_mul, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simpa only [heval_s, hrhs] using hsum_deriv

/-- The $3 \times 3$ Hankel matrix $H_2(t) = (e^{(j+l)^3 t})_{0 \le j,l \le 2}$. -/
@[nolint defsWithUnderscore]
noncomputable def eulerCubeHankel (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun j l : Fin 3 ↦ Real.exp (((j : ℝ) + (l : ℝ)) ^ 3 * t)

/-- Definitional unfolding of `eulerCubeHankel`. -/
lemma eulerCubeHankel_def (t : ℝ) :
    eulerCubeHankel t = Matrix.of fun j l : Fin 3 ↦ Real.exp (((j : ℝ) + (l : ℝ)) ^ 3 * t) :=
  by rfl

@[simp, grind =]
theorem eulerCubeHankel_apply (t : ℝ) (j l : Fin 3) :
    eulerCubeHankel t j l = Real.exp (((j : ℝ) + (l : ℝ)) ^ 3 * t) :=
  by rfl

/-- Symmetry of the $3 \times 3$ Hankel matrix `eulerCubeHankel t`. -/
theorem isHermitian_eulerCubeHankel (t : ℝ) : (eulerCubeHankel t).IsHermitian := by
  ext j l
  simp [eulerCubeHankel_apply, add_comm]

private lemma eulerCubeSemigroup_sq_eval (t : ℝ) (p : degreeLE ℝ 4) (A : degreeLE ℝ 2)
    (hp : (p : ℝ[X]) = (A : ℝ[X]) ^ 2) (x : ℝ) :
    (eulerCubeSemigroup t p : ℝ[X]).eval x =
      star (fun j : Fin 3 ↦ (A : ℝ[X]).coeff j * x ^ (j : ℕ)) ⬝ᵥ
        (eulerCubeHankel t *ᵥ fun j : Fin 3 ↦ (A : ℝ[X]).coeff j * x ^ (j : ℕ)) := by
  have hA_coeff_gt : ∀ n, 2 < n → (A : ℝ[X]).coeff n = 0 := fun n hn ↦
    coeff_eq_zero_of_degree_lt ((mem_degreeLE.mp A.2).trans_lt (WithBot.coe_lt_coe.mpr hn))
  have hcoeff_sq : ∀ k : ℕ, ((A : ℝ[X]) ^ 2).coeff k =
      ∑ m ∈ Finset.range (k + 1), (A : ℝ[X]).coeff m * (A : ℝ[X]).coeff (k - m) := fun k ↦ by
    rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      (A : ℝ[X]).coeff i * (A : ℝ[X]).coeff j) k]
  rw [eulerCubeSemigroup_apply_val, eval_finsetSum, hp, Fin.sum_univ_five]
  simp only [eval_mul, eval_C, eval_pow, eval_X, Fin.val_zero, Fin.val_one,
    show ((2 : Fin 5) : ℕ) = 2 from rfl, show ((3 : Fin 5) : ℕ) = 3 from rfl,
    show ((4 : Fin 5) : ℕ) = 4 from rfl]
  simp only [hcoeff_sq, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hz3 : (A : ℝ[X]).coeff 3 = 0 := hA_coeff_gt 3 (by decide)
  have hz4 : (A : ℝ[X]).coeff 4 = 0 := hA_coeff_gt 4 (by decide)
  simp only [hz3, hz4, zero_mul, mul_zero, add_zero, zero_add]
  simp only [dotProduct, mulVec, Fin.sum_univ_three, Pi.star_apply, star_trivial,
    eulerCubeHankel_apply, Fin.val_zero, Fin.val_one, show ((2 : Fin 3) : ℕ) = 2 from rfl]
  norm_num
  ring

/-- `eulerCubeSemigroup t` preserves $\mathrm{pos}(\mathbb{R})_{\le 4}$ if and only if
$H_2(t)$ is positive semidefinite. -/
theorem eulerCubeSemigroup_preserves_degreeLEPosCone_iff_posSemidef (t : ℝ) :
    (∀ p ∈ degreeLEPosCone 4, eulerCubeSemigroup t p ∈ degreeLEPosCone 4) ↔
      (eulerCubeHankel t).PosSemidef := by
  constructor
  · intro hpres
    refine posSemidef_iff_dotProduct_mulVec.mpr
      ⟨isHermitian_eulerCubeHankel t, fun c ↦ ?_⟩
    let A : degreeLE ℝ 2 := ∑ j : Fin 3, c j • monomialBasis 2 j
    have hA_coeff : ∀ j : Fin 3, (A : ℝ[X]).coeff j = c j := fun j ↦ by
      have hrepr : (monomialBasis 2).repr A = ∑ k : Fin 3, c k • Finsupp.single k 1 := by
        simp [A, map_sum, map_smul]
      rw [← monomialBasis_repr 2 A j, hrepr]
      simp [Finsupp.single_apply, Finset.sum_apply]
    have hp_deg : (A : ℝ[X]) ^ 2 ∈ degreeLE ℝ 4 := by
      have h2 := sq_add_sq_mem_degreeLE_iff (m := 2) (A := (A : ℝ[X])) (B := 0)
      change (A : ℝ[X]) ^ 2 + 0 ^ 2 ∈ degreeLE ℝ (4 : ℕ) ↔ _ at h2
      simpa using h2.mpr ⟨A.2, Submodule.zero_mem _⟩
    let p : degreeLE ℝ 4 := ⟨(A : ℝ[X]) ^ 2, hp_deg⟩
    have hp_mem : p ∈ degreeLEPosCone 4 := fun x ↦ by
      change 0 ≤ ((A : ℝ[X]) ^ 2).eval x
      rw [eval_pow]; exact sq_nonneg _
    have h1 := mem_degreeLEPosCone_iff.mp (hpres p hp_mem) 1
    rw [eulerCubeSemigroup_sq_eval t p A rfl 1] at h1
    simpa [hA_coeff] using h1
  · intro hpsd p hp x
    obtain ⟨A, B, hAB⟩ := exists_sq_add_sq_mem_degreeLE_of_mem_degreeLEPosCone (m := 2) hp
    have hpA_deg : (A : ℝ[X]) ^ 2 ∈ degreeLE ℝ 4 := by
      have h2 := sq_add_sq_mem_degreeLE_iff (m := 2) (A := (A : ℝ[X])) (B := 0)
      change (A : ℝ[X]) ^ 2 + 0 ^ 2 ∈ degreeLE ℝ (4 : ℕ) ↔ _ at h2
      simpa using h2.mpr ⟨A.2, Submodule.zero_mem _⟩
    have hpB_deg : (B : ℝ[X]) ^ 2 ∈ degreeLE ℝ 4 := by
      have h2 := sq_add_sq_mem_degreeLE_iff (m := 2) (A := (B : ℝ[X])) (B := 0)
      change (B : ℝ[X]) ^ 2 + 0 ^ 2 ∈ degreeLE ℝ (4 : ℕ) ↔ _ at h2
      simpa using h2.mpr ⟨B.2, Submodule.zero_mem _⟩
    let pA : degreeLE ℝ 4 := ⟨(A : ℝ[X]) ^ 2, hpA_deg⟩
    let pB : degreeLE ℝ 4 := ⟨(B : ℝ[X]) ^ 2, hpB_deg⟩
    have hp_eq : p = pA + pB := by ext1; exact hAB
    rw [hp_eq, map_add, Submodule.coe_add, eval_add,
      eulerCubeSemigroup_sq_eval t pA A rfl x, eulerCubeSemigroup_sq_eval t pB B rfl x]
    exact add_nonneg (hpsd.dotProduct_mulVec_nonneg _) (hpsd.dotProduct_mulVec_nonneg _)

private lemma exp_ofNat_mul_eq_pow (t : ℝ) (n : ℕ) :
    Real.exp ((n : ℝ) * t) = Real.exp t ^ n :=
  Real.exp_nat_mul t n

/-- Closed-form determinant of $H_2(t)$:
$\det H_2(t) = e^{72t} - e^{66t} - e^{54t} + 2 e^{36t} - e^{24t}$. -/
theorem det_eulerCubeHankel_eq (t : ℝ) :
    (eulerCubeHankel t).det =
      Real.exp (72 * t) - Real.exp (66 * t) - Real.exp (54 * t) +
        2 * Real.exp (36 * t) - Real.exp (24 * t) := by
  rw [Matrix.det_fin_three]
  simp only [eulerCubeHankel_apply]
  norm_num
  rw [show Real.exp (8 * t) = Real.exp t ^ 8 from exp_ofNat_mul_eq_pow t 8,
    show Real.exp (27 * t) = Real.exp t ^ 27 from exp_ofNat_mul_eq_pow t 27,
    show Real.exp (64 * t) = Real.exp t ^ 64 from exp_ofNat_mul_eq_pow t 64,
    show Real.exp (72 * t) = Real.exp t ^ 72 from exp_ofNat_mul_eq_pow t 72,
    show Real.exp (66 * t) = Real.exp t ^ 66 from exp_ofNat_mul_eq_pow t 66,
    show Real.exp (54 * t) = Real.exp t ^ 54 from exp_ofNat_mul_eq_pow t 54,
    show Real.exp (36 * t) = Real.exp t ^ 36 from exp_ofNat_mul_eq_pow t 36,
    show Real.exp (24 * t) = Real.exp t ^ 24 from exp_ofNat_mul_eq_pow t 24]
  ring

/-- Characteristic polynomial $P(u) = u^6 + u^5 + u^4 - u^2 - 2u - 1$ governing the sign of
$\det H_2(t)$. -/
@[nolint defsWithUnderscore]
noncomputable def eulerCubeCharPoly : ℝ[X] :=
  X ^ 6 + X ^ 5 + X ^ 4 - X ^ 2 - 2 * X - 1

/-- Definitional unfolding of `eulerCubeCharPoly`. -/
lemma eulerCubeCharPoly_def :
    eulerCubeCharPoly = X ^ 6 + X ^ 5 + X ^ 4 - X ^ 2 - 2 * X - 1 :=
  by rfl

@[simp, grind =]
theorem eulerCubeCharPoly_eval (u : ℝ) :
    eulerCubeCharPoly.eval u = u ^ 6 + u ^ 5 + u ^ 4 - u ^ 2 - 2 * u - 1 := by
  simp [eulerCubeCharPoly_def]

/-- Factorization $\det H_2(t) = e^{24t} (e^{6t} - 1)^2 P(e^{6t})$. -/
theorem det_eulerCubeHankel_eq_factor (t : ℝ) :
    (eulerCubeHankel t).det =
      Real.exp (24 * t) * (Real.exp (6 * t) - 1) ^ 2 *
        eulerCubeCharPoly.eval (Real.exp (6 * t)) := by
  rw [det_eulerCubeHankel_eq, eulerCubeCharPoly_eval,
    show Real.exp (72 * t) = Real.exp t ^ 72 from exp_ofNat_mul_eq_pow t 72,
    show Real.exp (66 * t) = Real.exp t ^ 66 from exp_ofNat_mul_eq_pow t 66,
    show Real.exp (54 * t) = Real.exp t ^ 54 from exp_ofNat_mul_eq_pow t 54,
    show Real.exp (36 * t) = Real.exp t ^ 36 from exp_ofNat_mul_eq_pow t 36,
    show Real.exp (24 * t) = Real.exp t ^ 24 from exp_ofNat_mul_eq_pow t 24,
    show Real.exp (6 * t) = Real.exp t ^ 6 from exp_ofNat_mul_eq_pow t 6]
  ring

private lemma eulerCube_schur_identity (t : ℝ) (x : Fin 3 → ℝ) :
    (Real.exp (8 * t) - Real.exp (2 * t)) *
        (star x ⬝ᵥ eulerCubeHankel t *ᵥ x) =
      (Real.exp (8 * t) - Real.exp (2 * t)) *
          (x 0 + Real.exp t * x 1 + Real.exp (8 * t) * x 2) ^ 2 +
        ((Real.exp (8 * t) - Real.exp (2 * t)) * x 1 +
          (Real.exp (27 * t) - Real.exp (9 * t)) * x 2) ^ 2 +
        (eulerCubeHankel t).det * x 2 ^ 2 := by
  rw [det_eulerCubeHankel_eq]
  simp only [dotProduct, mulVec, Fin.sum_univ_three, Pi.star_apply, star_trivial,
    eulerCubeHankel_apply]
  norm_num
  rw [show Real.exp (72 * t) = Real.exp t ^ 72 from exp_ofNat_mul_eq_pow t 72,
    show Real.exp (66 * t) = Real.exp t ^ 66 from exp_ofNat_mul_eq_pow t 66,
    show Real.exp (54 * t) = Real.exp t ^ 54 from exp_ofNat_mul_eq_pow t 54,
    show Real.exp (36 * t) = Real.exp t ^ 36 from exp_ofNat_mul_eq_pow t 36,
    show Real.exp (24 * t) = Real.exp t ^ 24 from exp_ofNat_mul_eq_pow t 24,
    show Real.exp (2 * t) = Real.exp t ^ 2 from exp_ofNat_mul_eq_pow t 2,
    show Real.exp (8 * t) = Real.exp t ^ 8 from exp_ofNat_mul_eq_pow t 8,
    show Real.exp (9 * t) = Real.exp t ^ 9 from exp_ofNat_mul_eq_pow t 9,
    show Real.exp (27 * t) = Real.exp t ^ 27 from exp_ofNat_mul_eq_pow t 27,
    show Real.exp (64 * t) = Real.exp t ^ 64 from exp_ofNat_mul_eq_pow t 64]
  ring

/-- For $t > 0$, the $3 \times 3$ Hankel matrix $H_2(t)$ is positive semidefinite if and only if
$\det H_2(t) \ge 0$. -/
theorem eulerCubeHankel_posSemidef_iff_det_nonneg {t : ℝ} (ht : 0 < t) :
    (eulerCubeHankel t).PosSemidef ↔ 0 ≤ (eulerCubeHankel t).det := by
  have hd1 : 0 < Real.exp (8 * t) - Real.exp (2 * t) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  constructor
  · intro hpsd
    let d1 : ℝ := Real.exp (8 * t) - Real.exp (2 * t)
    let x1 : ℝ := -(Real.exp (27 * t) - Real.exp (9 * t)) / d1
    let x : Fin 3 → ℝ := ![-(Real.exp t * x1 + Real.exp (8 * t)), x1, 1]
    have hq := mul_nonneg hd1.le (hpsd.dotProduct_mulVec_nonneg x)
    rw [eulerCube_schur_identity] at hq
    have hx0 : x 0 + Real.exp t * x 1 + Real.exp (8 * t) * x 2 = 0 := by
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hx1 : (Real.exp (8 * t) - Real.exp (2 * t)) * x 1 +
        (Real.exp (27 * t) - Real.exp (9 * t)) * x 2 = 0 := by
      simp only [x, Matrix.cons_val_one, Matrix.cons_val, x1]
      change d1 * (-(Real.exp (27 * t) - Real.exp (9 * t)) / d1) +
        (Real.exp (27 * t) - Real.exp (9 * t)) * 1 = 0
      rw [mul_div_cancel₀ _ hd1.ne']
      ring
    have hx2 : x 2 = 1 := rfl
    rw [hx0, hx1, hx2] at hq
    simpa using hq
  · intro hdet
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨isHermitian_eulerCubeHankel t, fun x ↦ ?_⟩
    have hmul : 0 ≤ (Real.exp (8 * t) - Real.exp (2 * t)) *
        (star x ⬝ᵥ eulerCubeHankel t *ᵥ x) := by
      rw [eulerCube_schur_identity]
      exact add_nonneg (add_nonneg (mul_nonneg hd1.le (sq_nonneg _)) (sq_nonneg _))
        (mul_nonneg hdet (sq_nonneg _))
    exact nonneg_of_mul_nonneg_right hmul hd1

/-- For $t > 0$, `eulerCubeSemigroup t` preserves $\mathrm{pos}(\mathbb{R})_{\le 4}$ if and only if
$P(e^{6t}) \ge 0$. -/
theorem eulerCubeSemigroup_preserves_iff_charPoly_nonneg {t : ℝ} (ht : 0 < t) :
    (∀ p ∈ degreeLEPosCone 4, eulerCubeSemigroup t p ∈ degreeLEPosCone 4) ↔
      0 ≤ eulerCubeCharPoly.eval (Real.exp (6 * t)) := by
  rw [eulerCubeSemigroup_preserves_degreeLEPosCone_iff_posSemidef,
    eulerCubeHankel_posSemidef_iff_det_nonneg ht, det_eulerCubeHankel_eq_factor]
  have hfac : 0 < Real.exp (24 * t) * (Real.exp (6 * t) - 1) ^ 2 :=
    mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero (sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr
      (by linarith)).ne'))
  exact mul_nonneg_iff_of_pos_left hfac

/-- Derivative of $P(u) = u^6 + u^5 + u^4 - u^2 - 2u - 1$:
$P'(u) = 6 u^5 + 5 u^4 + 4 u^3 - 2 u - 2$. -/
theorem hasDerivAt_eulerCubeCharPoly (u : ℝ) :
    HasDerivAt (fun v ↦ eulerCubeCharPoly.eval v)
      (6 * u ^ 5 + 5 * u ^ 4 + 4 * u ^ 3 - 2 * u - 2) u := by
  have heq : (fun v ↦ eulerCubeCharPoly.eval v) =
      fun v ↦ v ^ 6 + v ^ 5 + v ^ 4 - v ^ 2 - 2 * v - 1 := by
    ext v; exact eulerCubeCharPoly_eval v
  rw [heq]
  have hd : HasDerivAt (fun v : ℝ ↦ v ^ 6 + v ^ 5 + v ^ 4 - v ^ 2 - 2 * v - 1)
      (((((6 * u ^ 5 + 5 * u ^ 4) + 4 * u ^ 3) - 2 * u ^ 1) - 2 * 1) - 0) u :=
    (((((hasDerivAt_pow 6 u).add (hasDerivAt_pow 5 u)).add (hasDerivAt_pow 4 u)).sub
      (hasDerivAt_pow 2 u)).sub ((hasDerivAt_id u).const_mul 2)).sub (hasDerivAt_const u 1)
  convert hd using 1
  ring

/-- The characteristic polynomial $P$ is strictly increasing on $[1, \infty)$. -/
theorem strictMonoOn_eulerCubeCharPoly :
    StrictMonoOn (fun u ↦ eulerCubeCharPoly.eval u) (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1)
    eulerCubeCharPoly.continuous.continuousOn fun u hu ↦ ?_
  have hu1 : 1 < u := by simpa [interior_Ici] using hu
  have hu0 : 0 < u := zero_lt_one.trans hu1
  rw [(hasDerivAt_eulerCubeCharPoly u).deriv]
  nlinarith [pow_pos hu0 2, pow_pos hu0 3, pow_pos hu0 4, pow_pos hu0 5]

/-- Existence and uniqueness of the root $u_0 \in (1, \infty)$ of $P(u) = 0$. -/
theorem existsUnique_root_eulerCubeCharPoly :
    ∃! u₀ : ℝ, 1 < u₀ ∧ eulerCubeCharPoly.eval u₀ = 0 := by
  have h1 : eulerCubeCharPoly.eval 1 = -1 := by norm_num [eulerCubeCharPoly_eval]
  have h2 : eulerCubeCharPoly.eval 2 = 103 := by norm_num [eulerCubeCharPoly_eval]
  have hmem : (0 : ℝ) ∈ Set.Icc (eulerCubeCharPoly.eval 1) (eulerCubeCharPoly.eval 2) := by
    rw [h1, h2]; constructor <;> norm_num
  obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2)
    eulerCubeCharPoly.continuous.continuousOn hmem
  dsimp only at hu₀_eq
  have hu₀_gt : 1 < u₀ := lt_of_le_of_ne hu₀_mem.1 fun h ↦ by
    rw [← h, h1] at hu₀_eq; norm_num at hu₀_eq
  refine ⟨u₀, ⟨hu₀_gt, hu₀_eq⟩, fun v ⟨hv_gt, hv_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy v u₀ with hlt | rfl | hgt
  · exfalso
    have hlt' := strictMonoOn_eulerCubeCharPoly hv_gt.le hu₀_gt.le hlt
    linarith
  · rfl
  · exfalso
    have hgt' := strictMonoOn_eulerCubeCharPoly hu₀_gt.le hv_gt.le hgt
    linarith

/-- The unique root $u_0 > 1$ of $P(u) = u^6 + u^5 + u^4 - u^2 - 2u - 1 = 0$. -/
@[nolint defsWithUnderscore]
noncomputable def eulerCubeRoot : ℝ :=
  Classical.choose existsUnique_root_eulerCubeCharPoly

/-- Defining properties $1 < u_0$ and $P(u_0) = 0$ of `eulerCubeRoot`. -/
theorem eulerCubeRoot_spec :
    1 < eulerCubeRoot ∧ eulerCubeCharPoly.eval eulerCubeRoot = 0 :=
  (Classical.choose_spec existsUnique_root_eulerCubeCharPoly).1

/-- Upper bound $u_0 < 2$ on `eulerCubeRoot`. -/
theorem eulerCubeRoot_lt_two : eulerCubeRoot < 2 := by
  by_contra hle
  push Not at hle
  have hmono := strictMonoOn_eulerCubeCharPoly
    (by norm_num : (2 : ℝ) ∈ Set.Ici 1) eulerCubeRoot_spec.1.le
  rcases hle.eq_or_lt with h2 | hgt
  · have := eulerCubeRoot_spec.2
    rw [← h2] at this
    norm_num [eulerCubeCharPoly_eval] at this
  · have hlt := hmono hgt
    have h2v : eulerCubeCharPoly.eval 2 = 103 := by norm_num [eulerCubeCharPoly_eval]
    linarith [eulerCubeRoot_spec.2]

/-- The critical positivity threshold $\tau = \frac{\log u_0}{6} > 0$ for
$(e^{t(x\partial_x)^3})_{t \ge 0}$ on $\mathbb{R}[X]_{\le 4}$. -/
@[nolint defsWithUnderscore]
noncomputable def eulerCubeThreshold : ℝ :=
  Real.log eulerCubeRoot / 6

/-- Definitional unfolding of `eulerCubeThreshold`. -/
lemma eulerCubeThreshold_def : eulerCubeThreshold = Real.log eulerCubeRoot / 6 :=
  by rfl

/-- Strict positivity of `eulerCubeThreshold`. -/
theorem eulerCubeThreshold_pos : 0 < eulerCubeThreshold := by
  rw [eulerCubeThreshold_def]
  exact div_pos (Real.log_pos eulerCubeRoot_spec.1) (by norm_num)

/-- Exponential relation $e^{6\tau} = u_0$ connecting `eulerCubeThreshold` and `eulerCubeRoot`. -/
theorem exp_six_mul_eulerCubeThreshold :
    Real.exp (6 * eulerCubeThreshold) = eulerCubeRoot := by
  rw [eulerCubeThreshold_def, mul_div_cancel₀ _ (by norm_num)]
  exact Real.exp_log (zero_lt_one.trans eulerCubeRoot_spec.1)

/-- Strict negativity $P(e^{6 \cdot 0.0119688}) < 0$ at the lower numerical bracket endpoint. -/
theorem eulerCubeCharPoly_eval_exp_lo_neg :
    eulerCubeCharPoly.eval (Real.exp (6 * (0.0119688 : ℝ))) < 0 := by
  have hx0 : (0 : ℝ) ≤ 6 * 0.0119688 := by norm_num
  have hx1 : 6 * (0.0119688 : ℝ) ≤ 1 := by norm_num
  have hup := exp_upper_taylor 5 (by omega) hx0 hx1
  set uhi : ℝ :=
    (∑ m ∈ Finset.range 5, (6 * (0.0119688 : ℝ)) ^ m / (m.factorial : ℝ)) +
      (6 * (0.0119688 : ℝ)) ^ 5 * ((5 : ℝ) + 1) / ((Nat.factorial 5 : ℝ) * 5)
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (6 * 0.0119688) := Real.one_le_exp hx0
  have hpoly_hi : eulerCubeCharPoly.eval uhi < 0 := by
    simp only [uhi, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num [eulerCubeCharPoly_eval]
  have hmono := strictMonoOn_eulerCubeCharPoly.monotoneOn hexp_ge1 (hexp_ge1.trans hup) hup
  exact lt_of_le_of_lt hmono hpoly_hi

/-- Strict positivity $0 < P(e^{6 \cdot 0.0119689})$ at the upper numerical bracket endpoint. -/
theorem eulerCubeCharPoly_eval_exp_hi_pos :
    0 < eulerCubeCharPoly.eval (Real.exp (6 * (0.0119689 : ℝ))) := by
  have hx0 : (0 : ℝ) ≤ 6 * 0.0119689 := by norm_num
  have hlo := exp_lower_taylor 5 hx0
  set ulo : ℝ := ∑ m ∈ Finset.range 5, (6 * (0.0119689 : ℝ)) ^ m / (m.factorial : ℝ)
  have hulo_ge1 : (1 : ℝ) ≤ ulo := by
    simp only [ulo, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have hpoly_lo : 0 < eulerCubeCharPoly.eval ulo := by
    simp only [ulo, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num [eulerCubeCharPoly_eval]
  have hmono := strictMonoOn_eulerCubeCharPoly.monotoneOn hulo_ge1 (hulo_ge1.trans hlo) hlo
  exact lt_of_lt_of_le hpoly_lo hmono

/-- Quantitative threshold bracket $1.19688 \cdot 10^{-2} < \tau < 1.19689 \cdot 10^{-2}$. -/
theorem eulerCubeThreshold_mem_Ioo :
    eulerCubeThreshold ∈ Set.Ioo (0.0119688 : ℝ) 0.0119689 := by
  have hlo_lt : Real.exp (6 * (0.0119688 : ℝ)) < eulerCubeRoot := by
    by_contra hle
    push Not at hle
    have hmono := strictMonoOn_eulerCubeCharPoly.monotoneOn
      eulerCubeRoot_spec.1.le (eulerCubeRoot_spec.1.le.trans hle) hle
    linarith [eulerCubeRoot_spec.2, eulerCubeCharPoly_eval_exp_lo_neg]
  have hlt_hi : eulerCubeRoot < Real.exp (6 * (0.0119689 : ℝ)) := by
    by_contra hle
    push Not at hle
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (6 * 0.0119689) := Real.one_le_exp (by norm_num)
    have hmono := strictMonoOn_eulerCubeCharPoly.monotoneOn
      hexp_ge1 (hexp_ge1.trans hle) hle
    linarith [eulerCubeRoot_spec.2, eulerCubeCharPoly_eval_exp_hi_pos]
  rw [← exp_six_mul_eulerCubeThreshold] at hlo_lt hlt_hi
  rw [Real.exp_lt_exp] at hlo_lt hlt_hi
  exact ⟨by linarith, by linarith⟩

/-- Eventual positivity of $(e^{t (x \partial_x)^3})_{t \ge 0}$ on $\mathbb{R}[X]_{\le 4}$:
`eulerCubeSemigroup` is eventually positive on `degreeLEPosCone 4` with unique threshold
$\tau = \mathrm{eulerCubeThreshold} \in (0.0119688, 0.0119689)$. -/
theorem eulerCubeSemigroup_eventuallyPositive :
    eulerCubeThreshold ∈ Set.Ioo (0.0119688 : ℝ) 0.0119689 ∧
      (∀ p ∈ degreeLEPosCone 4, eulerCubeSemigroup 0 p ∈ degreeLEPosCone 4) ∧
      (∀ t ∈ Set.Ioo 0 eulerCubeThreshold,
        ¬ ∀ p ∈ degreeLEPosCone 4, eulerCubeSemigroup t p ∈ degreeLEPosCone 4) ∧
      (∀ t ≥ eulerCubeThreshold,
        ∀ p ∈ degreeLEPosCone 4, eulerCubeSemigroup t p ∈ degreeLEPosCone 4) ∧
      IsEventuallyPositiveOn (degreeLEPosCone 4) eulerCubeSemigroup := by
  have h0 : ∀ p ∈ degreeLEPosCone 4, eulerCubeSemigroup 0 p ∈ degreeLEPosCone 4 := fun p hp ↦ by
    simpa [eulerCubeSemigroup_zero] using hp
  have hneg : ∀ t ∈ Set.Ioo 0 eulerCubeThreshold,
      ¬ ∀ p ∈ degreeLEPosCone 4, eulerCubeSemigroup t p ∈ degreeLEPosCone 4 := by
    rintro t ⟨ht0, ht_lt⟩
    rw [eulerCubeSemigroup_preserves_iff_charPoly_nonneg ht0, not_le]
    have hlt : Real.exp (6 * t) < eulerCubeRoot := by
      rw [← exp_six_mul_eulerCubeThreshold, Real.exp_lt_exp]
      linarith
    have hlt_eval := strictMonoOn_eulerCubeCharPoly
      (Real.one_le_exp (by linarith)) eulerCubeRoot_spec.1.le hlt
    linarith [eulerCubeRoot_spec.2]
  have hpos : ∀ t ≥ eulerCubeThreshold,
      ∀ p ∈ degreeLEPosCone 4, eulerCubeSemigroup t p ∈ degreeLEPosCone 4 := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le eulerCubeThreshold_pos ht
    rw [eulerCubeSemigroup_preserves_iff_charPoly_nonneg ht0]
    have hle : eulerCubeRoot ≤ Real.exp (6 * t) := by
      rw [← exp_six_mul_eulerCubeThreshold, Real.exp_le_exp]
      linarith
    have hle_eval := strictMonoOn_eulerCubeCharPoly.monotoneOn
      eulerCubeRoot_spec.1.le (eulerCubeRoot_spec.1.le.trans hle) hle
    linarith [eulerCubeRoot_spec.2]
  exact ⟨eulerCubeThreshold_mem_Ioo, h0, hneg, hpos,
    ⟨h0, eulerCubeThreshold, eulerCubeThreshold_pos, hneg, hpos⟩⟩

/-- The diagonal semigroup $T_t = e^{t(x\partial_x)^3}$ on all of $\mathbb{R}[X]$, sending
$\sum_k a_k X^k \mapsto \sum_k a_k e^{k^3 t} X^k$. -/
@[nolint defsWithUnderscore]
noncomputable def eulerCubePolySemigroup (t : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun p := ∑ k ∈ Finset.range (p.natDegree + 1),
    monomial k (p.coeff k * Real.exp ((k : ℝ) ^ 3 * t))
  map_add' p q := by
    have hsum_eq : ∀ r : ℝ[X], ∀ N, r.natDegree ≤ N →
        (∑ k ∈ Finset.range (r.natDegree + 1),
          monomial k (r.coeff k * Real.exp ((k : ℝ) ^ 3 * t))) =
        ∑ k ∈ Finset.range (N + 1), monomial k (r.coeff k * Real.exp ((k : ℝ) ^ 3 * t)) := by
      intro r N hN
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
      rw [Finset.mem_range] at hnot
      have hlt : r.natDegree < k := by omega
      rw [coeff_eq_zero_of_natDegree_lt hlt, zero_mul, map_zero]
    set N := max (p + q).natDegree (max p.natDegree q.natDegree)
    rw [hsum_eq (p + q) N (le_max_left _ _),
      hsum_eq p N ((le_max_left _ _).trans (le_max_right _ _)),
      hsum_eq q N ((le_max_right _ _).trans (le_max_right _ _)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_add, add_mul, map_add]
  map_smul' c p := by
    rw [RingHom.id_apply, Finset.smul_sum]
    have hsum_eq : ∀ N, (c • p).natDegree ≤ N →
        (∑ k ∈ Finset.range ((c • p).natDegree + 1),
          monomial k ((c • p).coeff k * Real.exp ((k : ℝ) ^ 3 * t))) =
        ∑ k ∈ Finset.range (N + 1),
          monomial k ((c • p).coeff k * Real.exp ((k : ℝ) ^ 3 * t)) := by
      intro N hN
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot ↦ ?_
      rw [Finset.mem_range] at hnot
      have hlt : (c • p).natDegree < k := by omega
      rw [coeff_eq_zero_of_natDegree_lt hlt, zero_mul, map_zero]
    rw [hsum_eq p.natDegree (natDegree_smul_le c p)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_C_mul, coeff_C_mul, mul_assoc, smul_monomial, smul_eq_mul]

/-- Definitional unfolding of `eulerCubePolySemigroup`. -/
lemma eulerCubePolySemigroup_def (t : ℝ) (p : ℝ[X]) :
    eulerCubePolySemigroup t p =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        monomial k (p.coeff k * Real.exp ((k : ℝ) ^ 3 * t)) :=
  by rfl

@[simp, grind =]
theorem eulerCubePolySemigroup_eval (t : ℝ) (p : ℝ[X]) (x : ℝ) :
    (eulerCubePolySemigroup t p).eval x =
      ∑ k ∈ p.support, p.coeff k * Real.exp ((k : ℝ) ^ 3 * t) * x ^ k := by
  rw [eulerCubePolySemigroup_def, eval_finsetSum]
  have h1 : (∑ k ∈ Finset.range (p.natDegree + 1),
      (monomial k (p.coeff k * Real.exp ((k : ℝ) ^ 3 * t))).eval x) =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        p.coeff k * Real.exp ((k : ℝ) ^ 3 * t) * x ^ k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [eval_monomial, mul_assoc]
  rw [h1]
  refine (Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (le_natDegree_of_ne_zero (mem_support_iff.mp hk)))) fun k _ hnot ↦ ?_).symm
  have hk0 : p.coeff k = 0 := notMem_support_iff.mp hnot
  simp [hk0]

private lemma leadingCoeff_pos_of_eval_nonneg {p : ℝ[X]} (hp0 : p ≠ 0)
    (hnonneg : ∀ x : ℝ, 0 ≤ p.eval x) :
    0 < p.leadingCoeff := by
  set d := p.natDegree
  have hlim_pos : Tendsto (fun x : ℝ ↦ p.eval x / x ^ d) atTop (𝓝 p.leadingCoeff) := by
    have heq : (fun x : ℝ ↦ p.eval x / x ^ d) =
        fun x : ℝ ↦ ∑ k ∈ Finset.range (d + 1), p.coeff k * x ^ k / x ^ d := by
      ext x
      dsimp only [d]
      rw [eval_eq_sum_range, Finset.sum_div]
    rw [heq]
    have hterm : ∀ k ∈ Finset.range (d + 1),
        Tendsto (fun x : ℝ ↦ p.coeff k * x ^ k / x ^ d) atTop
          (𝓝 (if k = d then p.coeff d else 0)) := by
      intro k hk
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rcases hkd.eq_or_lt with rfl | hlt
      · simp only [↓reduceIte]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        have hxk : x ^ d ≠ 0 := pow_ne_zero d hx.ne'
        field_simp [hxk]
      · simp only [hlt.ne, ↓reduceIte]
        have heq_k : ∀ᶠ x : ℝ in atTop, p.coeff k * x ^ k / x ^ d =
            p.coeff k * (x ^ (d - k))⁻¹ := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          have hdk : d = k + (d - k) := (Nat.add_sub_cancel' hlt.le).symm
          conv_lhs => rw [hdk, pow_add]
          have hxk : x ^ k ≠ 0 := pow_ne_zero k hx.ne'
          field_simp [hxk]
        refine Tendsto.congr' (Filter.EventuallyEq.symm heq_k) ?_
        rw [← mul_zero (p.coeff k)]
        exact tendsto_const_nhds.mul
          (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega)))
    have hsum := tendsto_finsetSum (Finset.range (d + 1)) hterm
    have hcoeff_sum : (∑ k ∈ Finset.range (d + 1), if k = d then p.coeff d else 0) =
        p.leadingCoeff := by
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_range, Nat.lt_succ_self, ↓reduceIte]
      rfl
    rwa [hcoeff_sum] at hsum
  have hlc_nonneg : 0 ≤ p.leadingCoeff := ge_of_tendsto hlim_pos <| by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_nonneg (hnonneg x) (pow_nonneg hx.le d)
  exact lt_of_le_of_ne hlc_nonneg (Ne.symm (leadingCoeff_ne_zero.mpr hp0))

private lemma even_natDegree_and_leadingCoeff_pos_of_eval_nonneg {p : ℝ[X]} (hp0 : p ≠ 0)
    (hnonneg : ∀ x : ℝ, 0 ≤ p.eval x) :
    Even p.natDegree ∧ 0 < p.leadingCoeff := by
  have hlc := leadingCoeff_pos_of_eval_nonneg hp0 hnonneg
  have hcomp_ne : p.comp (-X) ≠ 0 := fun h0 ↦ hp0 (by
    rcases comp_eq_zero_iff.mp h0 with h | ⟨_, hC⟩
    · exact h
    · have := congrArg natDegree hC
      rw [natDegree_neg, natDegree_X, natDegree_C] at this
      exact absurd this (by decide))
  have hcomp_nonneg : ∀ x : ℝ, 0 ≤ (p.comp (-X)).eval x := fun x ↦ by
    rw [eval_comp, eval_neg, eval_X]
    exact hnonneg (-x)
  have hcomp_lc := leadingCoeff_pos_of_eval_nonneg hcomp_ne hcomp_nonneg
  have hlc_eq : (p.comp (-X)).leadingCoeff = p.leadingCoeff * (-1) ^ p.natDegree := by
    rw [leadingCoeff_comp (by rw [natDegree_neg, natDegree_X]; decide)]
    simp [leadingCoeff_neg]
  rw [hlc_eq] at hcomp_lc
  have hpow_pos : 0 < (-1 : ℝ) ^ p.natDegree := pos_of_mul_pos_right hcomp_lc hlc.le
  refine ⟨?_, hlc⟩
  rcases Nat.even_or_odd p.natDegree with hev | hodd
  · exact hev
  · exfalso
    rw [Odd.neg_one_pow hodd] at hpow_pos
    linarith

/-- On the full polynomial ring $\mathbb{R}[X]$, for every polynomial $p$ that is nonnegative on
$\mathbb{R}$ there exists $\tau_p > 0$ such that $e^{t(x\partial_x)^3} p$ is nonnegative on
$\mathbb{R}$ for all $t \ge \tau_p$. -/
theorem exists_eulerCubePolySemigroup_nonneg_of_eval_nonneg {p : ℝ[X]}
    (hp : ∀ x : ℝ, 0 ≤ p.eval x) :
    ∃ τ > 0, ∀ t ≥ τ, ∀ x : ℝ, 0 ≤ (eulerCubePolySemigroup t p).eval x := by
  by_cases hp0 : p = 0
  · refine ⟨1, one_pos, fun t _ x ↦ ?_⟩
    simp [hp0]
  obtain ⟨hd_even, hd_pos⟩ := even_natDegree_and_leadingCoeff_pos_of_eval_nonneg hp0 hp
  have hrev_ne : p.reverse ≠ 0 := mt reverse_eq_zero.mp hp0
  have hrev_nonneg : ∀ x : ℝ, 0 ≤ p.reverse.eval x := fun x ↦ by
    by_cases hx : x = 0
    · subst hx
      rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse]
      exact hd_pos.le
    · let : Invertible (x⁻¹) := invertibleOfNonzero (inv_ne_zero hx)
      have h1 : p.reverse.eval x * (x⁻¹) ^ p.natDegree = p.eval (x⁻¹) := by
        have := eval₂_reverse_mul_pow (RingHom.id ℝ) (x⁻¹) p
        simpa [invOf_eq_inv] using this
      have hpow_pos : 0 < (x⁻¹) ^ p.natDegree := by
        obtain ⟨m, hm⟩ := hd_even
        rw [hm, ← two_mul, pow_mul]
        exact pow_pos (sq_pos_of_ne_zero (inv_ne_zero hx)) m
      exact nonneg_of_mul_nonneg_left (h1 ▸ hp (x⁻¹)) hpow_pos
  obtain ⟨hrev_even, hrev_pos⟩ :=
    even_natDegree_and_leadingCoeff_pos_of_eval_nonneg hrev_ne hrev_nonneg
  set r := p.natTrailingDegree
  set d := p.natDegree
  have hrd_le : r ≤ d := p.natTrailingDegree_le_natDegree
  have hr_even : Even r := by
    have hsum : d = p.reverse.natDegree + r :=
      p.natDegree_eq_reverse_natDegree_add_natTrailingDegree
    rcases hrev_even with ⟨a, ha⟩
    rcases hd_even with ⟨b, hb⟩
    refine ⟨b - a, ?_⟩
    omega
  have hr_pos : 0 < p.coeff r := by
    rw [← trailingCoeff, ← reverse_leadingCoeff]
    exact hrev_pos
  rcases hrd_le.eq_or_lt with hrd_eq | hrd_lt
  · refine ⟨1, one_pos, fun t _ x ↦ ?_⟩
    rw [eulerCubePolySemigroup_eval]
    refine Finset.sum_nonneg fun k hk ↦ ?_
    have hk_ge : r ≤ k := natTrailingDegree_le_of_ne_zero (mem_support_iff.mp hk)
    have hk_le : k ≤ d := le_natDegree_of_ne_zero (mem_support_iff.mp hk)
    have hkeq : k = d := by omega
    subst hkeq
    have hx_nonneg : 0 ≤ x ^ d := by
      obtain ⟨m, hm⟩ := hd_even
      rw [hm, ← two_mul, pow_mul]
      exact pow_nonneg (sq_nonneg x) m
    exact mul_nonneg (mul_nonneg hd_pos.le (Real.exp_pos _).le) hx_nonneg
  · set M : ℝ := ∑ k ∈ p.support, |p.coeff k|
    set c : ℝ := min (p.coeff r) (p.coeff d)
    have hc_pos : 0 < c := lt_min hr_pos hd_pos
    have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    let τ : ℝ := max 1 (Real.log ((M + 1) / c))
    refine ⟨τ, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t ht x ↦ ?_⟩
    have ht0 : 0 ≤ t := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le.trans ht
    have hexp_le : M * Real.exp (-t) ≤ c := by
      have hlog : Real.log ((M + 1) / c) ≤ t := (le_max_right _ _).trans ht
      have hdiv : (M + 1) / c ≤ Real.exp t := by
        rw [← Real.exp_log (div_pos (by linarith) hc_pos)]
        exact Real.exp_le_exp.mpr hlog
      have hexp_inv : Real.exp (-t) ≤ c / (M + 1) := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos t) (by linarith)]
        have hmul := mul_le_mul_of_nonneg_left hdiv hc_pos.le
        rw [mul_div_cancel₀ _ hc_pos.ne'] at hmul
        linarith
      have hMc : M * Real.exp (-t) ≤ M * (c / (M + 1)) :=
        mul_le_mul_of_nonneg_left hexp_inv hM_nonneg
      have hMle : M * (c / (M + 1)) ≤ c := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < M + 1)]
        nlinarith [hc_pos.le]
      exact hMc.trans hMle
    set U : ℝ := Real.exp ((r : ℝ) ^ 3 * t) * x ^ r
    set V : ℝ := Real.exp ((d : ℝ) ^ 3 * t) * x ^ d
    have hU_nonneg : 0 ≤ U := by
      obtain ⟨m, hm⟩ := hr_even
      refine mul_nonneg (Real.exp_pos _).le ?_
      rw [hm, ← two_mul, pow_mul]; exact pow_nonneg (sq_nonneg x) m
    have hV_nonneg : 0 ≤ V := by
      obtain ⟨m, hm⟩ := hd_even
      refine mul_nonneg (Real.exp_pos _).le ?_
      rw [hm, ← two_mul, pow_mul]; exact pow_nonneg (sq_nonneg x) m
    have hmid_le : ∀ k ∈ p.support, r < k → k < d →
        Real.exp ((k : ℝ) ^ 3 * t) * |x| ^ k ≤ Real.exp (-t) * (U + V) := by
      intro k hk hkr hkd
      have hconvex_nat : (d - r) * k ^ 3 + (d - r) ≤ (d - k) * r ^ 3 + (k - r) * d ^ 3 := by
        have h1 : (1 : ℤ) ≤ (k : ℤ) - r := by omega
        have h2 : (1 : ℤ) ≤ (d : ℤ) - k := by omega
        have h3 : (1 : ℤ) ≤ (d : ℤ) + k + r := by omega
        have h4 : (0 : ℤ) ≤ (d : ℤ) - r := by omega
        have hprod : ((d : ℤ) - r) ≤
            ((k : ℤ) - r) * ((d : ℤ) - k) * ((d : ℤ) - r) * ((d : ℤ) + k + r) := by
          have h12 : (1 : ℤ) ≤ ((k : ℤ) - r) * ((d : ℤ) - k) := by nlinarith
          have h123 : (1 : ℤ) ≤ ((k : ℤ) - r) * ((d : ℤ) - k) * ((d : ℤ) + k + r) := by
            nlinarith
          nlinarith
        have hid : ((d : ℤ) - k) * (r : ℤ) ^ 3 + ((k : ℤ) - r) * (d : ℤ) ^ 3 -
            ((d : ℤ) - r) * (k : ℤ) ^ 3 =
            ((k : ℤ) - r) * ((d : ℤ) - k) * ((d : ℤ) - r) * ((d : ℤ) + k + r) := by ring
        zify [hrd_lt.le, hkd.le, hkr.le]
        linarith
      have hconvex : ((d - r : ℕ) : ℝ) * ((k : ℝ) ^ 3 + 1) ≤
          ((d - k : ℕ) : ℝ) * (r : ℝ) ^ 3 + ((k - r : ℕ) : ℝ) * (d : ℝ) ^ 3 := by
        exact_mod_cast hconvex_nat
      have hexp_pow : (Real.exp ((k : ℝ) ^ 3 * t) * |x| ^ k) ^ (d - r) ≤
          (Real.exp (-t) * max U V) ^ (d - r) := by
        have hLHS_exp : Real.exp ((k : ℝ) ^ 3 * t) ^ (d - r) =
            Real.exp (((d - r : ℕ) : ℝ) * (k : ℝ) ^ 3 * t) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        have hx_abs_r : |x| ^ r = x ^ r := by
          obtain ⟨m, hm⟩ := hr_even
          rw [hm, ← two_mul, pow_mul, pow_mul, sq_abs]
        have hx_abs_d : |x| ^ d = x ^ d := by
          obtain ⟨m, hm⟩ := hd_even
          rw [hm, ← two_mul, pow_mul, pow_mul, sq_abs]
        have hLHS_x : (|x| ^ k) ^ (d - r) = (x ^ r) ^ (d - k) * (x ^ d) ^ (k - r) := by
          rw [← hx_abs_r, ← hx_abs_d, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
          congr 1
          have hsub1 : r * (d - k) + d * (k - r) = k * (d - r) := by
            zify [hrd_lt.le, hkd.le, hkr.le]; ring
          exact hsub1.symm
        have hexp_prod : Real.exp (((d - r : ℕ) : ℝ) * (k : ℝ) ^ 3 * t) ≤
            Real.exp (-t) ^ (d - r) *
              (Real.exp ((r : ℝ) ^ 3 * t) ^ (d - k) * Real.exp ((d : ℝ) ^ 3 * t) ^ (k - r)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
            ← Real.exp_add, Real.exp_le_exp]
          nlinarith [ht0]
        rw [mul_pow, hLHS_exp, hLHS_x]
        have hx_nonneg : 0 ≤ (x ^ r) ^ (d - k) * (x ^ d) ^ (k - r) := by
          obtain ⟨m₁, hm₁⟩ := hr_even
          obtain ⟨m₂, hm₂⟩ := hd_even
          rw [hm₁, hm₂, ← two_mul, ← two_mul, pow_mul, pow_mul]
          positivity
        calc Real.exp (((d - r : ℕ) : ℝ) * (k : ℝ) ^ 3 * t) *
              ((x ^ r) ^ (d - k) * (x ^ d) ^ (k - r))
          _ ≤ Real.exp (-t) ^ (d - r) *
                (Real.exp ((r : ℝ) ^ 3 * t) ^ (d - k) * Real.exp ((d : ℝ) ^ 3 * t) ^ (k - r)) *
                ((x ^ r) ^ (d - k) * (x ^ d) ^ (k - r)) :=
              mul_le_mul_of_nonneg_right hexp_prod hx_nonneg
          _ = Real.exp (-t) ^ (d - r) * (U ^ (d - k) * V ^ (k - r)) := by
              simp only [U, V, mul_pow]; ring
          _ ≤ Real.exp (-t) ^ (d - r) * (max U V ^ (d - k) * max U V ^ (k - r)) := by
              refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Real.exp_pos _).le _)
              exact mul_le_mul (pow_le_pow_left₀ hU_nonneg (le_max_left _ _) _)
                (pow_le_pow_left₀ hV_nonneg (le_max_right _ _) _)
                (pow_nonneg hV_nonneg _) (pow_nonneg (le_trans hU_nonneg (le_max_left _ _)) _)
          _ = (Real.exp (-t) * max U V) ^ (d - r) := by
              rw [← pow_add, show (d - k) + (k - r) = d - r by omega, mul_pow]
      have hroot : Real.exp ((k : ℝ) ^ 3 * t) * |x| ^ k ≤ Real.exp (-t) * max U V :=
        le_of_pow_le_pow_left₀ (by omega : d - r ≠ 0)
          (mul_nonneg (Real.exp_pos _).le (le_trans hU_nonneg (le_max_left _ _))) hexp_pow
      exact hroot.trans (mul_le_mul_of_nonneg_left
        (max_le (le_add_of_nonneg_right hV_nonneg) (le_add_of_nonneg_left hU_nonneg))
        (Real.exp_pos _).le)
    rw [eulerCubePolySemigroup_eval]
    have hr_mem : r ∈ p.support := mem_support_iff.mpr hr_pos.ne'
    have hd_mem : d ∈ p.support := mem_support_iff.mpr hd_pos.ne'
    have hsplit : ∑ k ∈ p.support, p.coeff k * Real.exp ((k : ℝ) ^ 3 * t) * x ^ k =
        p.coeff r * U + p.coeff d * V +
          ∑ k ∈ (p.support.erase d).erase r, p.coeff k * Real.exp ((k : ℝ) ^ 3 * t) * x ^ k := by
      rw [← Finset.add_sum_erase _ _ hr_mem, ← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨hrd_lt.ne', hd_mem⟩), Finset.erase_right_comm]
      simp only [U, V]
      ring
    rw [hsplit]
    have hrest_ge :
        -(∑ k ∈ (p.support.erase d).erase r, |p.coeff k| * (Real.exp (-t) * (U + V))) ≤
        ∑ k ∈ (p.support.erase d).erase r, p.coeff k * Real.exp ((k : ℝ) ^ 3 * t) * x ^ k := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_ne_r : k ≠ r := (Finset.mem_erase.mp hk).1
      have hk_ne_d : k ≠ d := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hk_supp : k ∈ p.support := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
      have hkr : r < k :=
        lt_of_le_of_ne (natTrailingDegree_le_of_ne_zero (mem_support_iff.mp hk_supp))
          (Ne.symm hk_ne_r)
      have hkd : k < d :=
        lt_of_le_of_ne (le_natDegree_of_ne_zero (mem_support_iff.mp hk_supp)) hk_ne_d
      have h1 : -( |p.coeff k| * (Real.exp ((k : ℝ) ^ 3 * t) * |x| ^ k) ) ≤
          p.coeff k * Real.exp ((k : ℝ) ^ 3 * t) * x ^ k := by
        rw [neg_le]
        calc -(p.coeff k * Real.exp ((k : ℝ) ^ 3 * t) * x ^ k)
          _ ≤ |p.coeff k * Real.exp ((k : ℝ) ^ 3 * t) * x ^ k| := neg_le_abs _
          _ = |p.coeff k| * (Real.exp ((k : ℝ) ^ 3 * t) * |x| ^ k) := by
              rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow]; ring
      have h2 : |p.coeff k| * (Real.exp ((k : ℝ) ^ 3 * t) * |x| ^ k) ≤
          |p.coeff k| * (Real.exp (-t) * (U + V)) :=
        mul_le_mul_of_nonneg_left (hmid_le k hk_supp hkr hkd) (abs_nonneg _)
      linarith
    have hsum_abs_le :
        (∑ k ∈ (p.support.erase d).erase r, |p.coeff k|) * (Real.exp (-t) * (U + V)) ≤
          c * (U + V) := by
      have hsub_le : ∑ k ∈ (p.support.erase d).erase r, |p.coeff k| ≤ M :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2)
          (fun _ _ _ ↦ abs_nonneg _)
      calc (∑ k ∈ (p.support.erase d).erase r, |p.coeff k|) * (Real.exp (-t) * (U + V))
        _ ≤ M * (Real.exp (-t) * (U + V)) :=
            mul_le_mul_of_nonneg_right hsub_le (mul_nonneg (Real.exp_pos _).le
              (add_nonneg hU_nonneg hV_nonneg))
        _ = (M * Real.exp (-t)) * (U + V) := by ring
        _ ≤ c * (U + V) := mul_le_mul_of_nonneg_right hexp_le (add_nonneg hU_nonneg hV_nonneg)
    rw [← Finset.sum_mul] at hrest_ge
    have hc_le_r : c ≤ p.coeff r := min_le_left _ _
    have hc_le_d : c ≤ p.coeff d := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_right hc_le_r hU_nonneg,
      mul_le_mul_of_nonneg_right hc_le_d hV_nonneg]

end EulerCubeExample

end Papers.arxiv_2602_10926
