module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Mason Pember, Wayne Rossman,
   "Special cases of the discretization principle via permutability", arXiv:2603.21870,
   https://arxiv.org/abs/2603.21870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21870.SmoothIsothermic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Dual.Lemmas

import Mathlib.Tactic.Ring

/-!
# Polynomial Conserved Quantities and Special Isothermic Surfaces

This module formalizes the polynomial algebra and Definition 2.4 / Remark 2.5 of
Section 2.1.2 of Cho, Pember, and Rossman (`arXiv:2603.21870`):

1. **Vector-valued polynomial identity lemmas**:
   - `fin_real_poly_coeff_eq_zero`, `fin_poly_coeff_eq_zero`, `real_poly_eval_eq_at_point`,
     `real_poly_eval_eq_of_ne_two`, `fin_poly_eq_of_ne`, and `fin_poly_eq_of_ne_two`.
2. **Polynomial conserved quantities and special isothermic surfaces (Definition 2.4)**:
   - `PolynomialConservedQuantity I M eta d`: polynomial sections
     `p(t) = p^{(0)} + p^{(1)} t + ⋯ + p^{(d)} t^d` satisfying `Γ(t) p(t) = 0` for all `t ∈ ℝ`.
   - `IsSpecialIsothermic S d`: smooth isothermic surfaces admitting a pointwise nonzero
     polynomial conserved quantity of degree at most `d`.
   - `PolynomialConservedQuantity.eta_top_eq_zero` and `PolynomialConservedQuantity.top_ortho_lift`:
     orthogonality of the leading coefficient `p^{(d)}` to `f`.
3. **Constant and linear conserved quantities (Remark 2.5)**:
   - `IsConstantConservedQuantity` (`d = 0`), `constantConservedQuantity_mvfderiv_zero`
     (`d p^{(0)} = 0`), and `constantConservedQuantity_eq_const` (`p^{(0)}` is constant on a
     preconnected manifold).
   - `LinearConservedQuantity` (`d = 1`, proving `d p^{(0)} = 0`, `d p^{(1)} + η p^{(0)} = 0`,
     and `η p^{(1)} = 0`).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_21870

open Module Projectivization TauCeti
open scoped ContDiff Manifold BigOperators

section PolynomialAlgebra

/-- A real scalar polynomial `∑ ι : Fin (d + 1), a ι * t ^ ι.1` vanishing for all `t ∈ ℝ` has
all coefficients zero. -/
theorem fin_real_poly_coeff_eq_zero {d : ℕ} (a : Fin (d + 1) → ℝ)
    (h : ∀ t : ℝ, ∑ ι : Fin (d + 1), a ι * t ^ ι.1 = 0) :
    ∀ ι : Fin (d + 1), a ι = 0 := by
  let P : Polynomial ℝ := ∑ ι : Fin (d + 1), Polynomial.C (a ι) * Polynomial.X ^ ι.1
  have hP0 : P = 0 := Polynomial.eq_of_infinite_eval_eq P 0 (by
    refine Set.infinite_univ.mono (fun t _ ↦ ?_)
    simp only [Set.mem_ofPred_eq, P, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
    exact h t)
  intro ι
  have hcoeff := congrArg (fun Q : Polynomial ℝ ↦ Q.coeff ι.1) hP0
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single ι] at hcoeff
  · simpa using hcoeff
  · intro j _ hj
    have hne : ι.1 ≠ j.1 := fun heq ↦ hj (Fin.ext heq.symm)
    simp [hne]
  · intro hmem
    exact (hmem (Finset.mem_univ ι)).elim

/-- If a real polynomial `∑ ι : Fin (d + 1), t ^ ι.1 • c ι` in a real vector space vanishes for
all `t ∈ ℝ`, then every coefficient `c ι` is zero. -/
theorem fin_poly_coeff_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    (c : Fin (d + 1) → V) (h : ∀ t : ℝ, ∑ ι : Fin (d + 1), (t ^ ι.1) • c ι = 0) :
    ∀ ι : Fin (d + 1), c ι = 0 := by
  intro ι
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro φ
  refine fin_real_poly_coeff_eq_zero (fun j ↦ φ (c j)) (fun t ↦ ?_) ι
  have ht := congrArg φ (h t)
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at ht
  convert ht using 2 with j _
  ring

/-- Two polynomials `P, Q : Polynomial ℝ` agreeing for all `t ≠ μ` agree at `t = μ`. -/
theorem real_poly_eval_eq_at_point (P Q : Polynomial ℝ) {μ : ℝ}
    (h : ∀ t : ℝ, t ≠ μ → P.eval t = Q.eval t) :
    P.eval μ = Q.eval μ := by
  have hPQ : P = Q := Polynomial.eq_of_infinite_eval_eq P Q (by
    have hinf : ({μ}ᶜ : Set ℝ).Infinite := by
      rw [Set.compl_eq_univ_sdiff]
      exact Set.infinite_univ.sdiff (Set.finite_singleton μ)
    exact hinf.mono (fun t ht ↦ h t ht))
  exact congrArg (fun R : Polynomial ℝ ↦ R.eval μ) hPQ

/-- Two polynomials `P, Q : Polynomial ℝ` agreeing for all `t ∉ {μ₁, μ₂}` are equal everywhere. -/
theorem real_poly_eval_eq_of_ne_two (P Q : Polynomial ℝ) {μ₁ μ₂ : ℝ}
    (h : ∀ t : ℝ, t ≠ μ₁ → t ≠ μ₂ → P.eval t = Q.eval t) (s : ℝ) :
    P.eval s = Q.eval s := by
  have hPQ : P = Q := Polynomial.eq_of_infinite_eval_eq P Q (by
    have hinf : (({μ₁, μ₂} : Set ℝ)ᶜ).Infinite := by
      rw [Set.compl_eq_univ_sdiff]
      exact Set.infinite_univ.sdiff (Set.toFinite {μ₁, μ₂})
    refine hinf.mono fun t ht ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
    exact h t ht.1 ht.2)
  exact congrArg (fun R : Polynomial ℝ ↦ R.eval s) hPQ

/-- If two polynomial combinations `∑ ι, t ^ ι.1 • a ι` and `∑ ι, t ^ ι.1 • b ι` in a real
vector space agree for all `t ≠ μ`, then all their coefficients agree. -/
theorem fin_poly_eq_of_ne {V : Type*} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    (a b : Fin (d + 1) → V) {μ : ℝ}
    (h : ∀ t : ℝ, t ≠ μ → ∑ ι : Fin (d + 1), (t ^ ι.1) • a ι =
      ∑ ι : Fin (d + 1), (t ^ ι.1) • b ι) :
    a = b := by
  refine funext fun ι ↦ sub_eq_zero.mp (fin_poly_coeff_eq_zero (fun j ↦ a j - b j) (fun t ↦ ?_) ι)
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro φ
  let P : Polynomial ℝ :=
    ∑ ι : Fin (d + 1), Polynomial.C (φ (a ι - b ι)) * Polynomial.X ^ ι.1
  have hP_eval (s : ℝ) : P.eval s = φ (∑ ι : Fin (d + 1), (s ^ ι.1) • (a ι - b ι)) := by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hP0 : P = 0 := Polynomial.eq_of_infinite_eval_eq P 0 (by
    have hinf : ({μ}ᶜ : Set ℝ).Infinite := by
      rw [Set.compl_eq_univ_sdiff]
      exact Set.infinite_univ.sdiff (Set.finite_singleton μ)
    refine hinf.mono fun s hs ↦ ?_
    simp only [Set.mem_ofPred_eq, Polynomial.eval_zero, hP_eval]
    have hsub : ∑ ι : Fin (d + 1), (s ^ ι.1) • (a ι - b ι) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, sub_eq_zero]
      exact h s hs
    rw [hsub, map_zero])
  have ht := congrArg (fun Q : Polynomial ℝ ↦ Q.eval t) hP0
  rw [hP_eval, Polynomial.eval_zero] at ht
  exact ht

/-- If two polynomial combinations `∑ ι, t ^ ι.1 • a ι` and `∑ ι, t ^ ι.1 • b ι` in a real
vector space agree for all `t ∉ {μ₁, μ₂}`, then all their coefficients agree. -/
theorem fin_poly_eq_of_ne_two {V : Type*} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    (a b : Fin (d + 1) → V) {μ₁ μ₂ : ℝ}
    (h : ∀ t : ℝ, t ≠ μ₁ → t ≠ μ₂ → ∑ ι : Fin (d + 1), (t ^ ι.1) • a ι =
      ∑ ι : Fin (d + 1), (t ^ ι.1) • b ι) :
    a = b := by
  refine funext fun ι ↦ sub_eq_zero.mp (fin_poly_coeff_eq_zero (fun j ↦ a j - b j) (fun t ↦ ?_) ι)
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro φ
  let P : Polynomial ℝ :=
    ∑ ι : Fin (d + 1), Polynomial.C (φ (a ι - b ι)) * Polynomial.X ^ ι.1
  have hP_eval (s : ℝ) : P.eval s = φ (∑ ι : Fin (d + 1), (s ^ ι.1) • (a ι - b ι)) := by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hP0 : P.eval t = (0 : Polynomial ℝ).eval t :=
    real_poly_eval_eq_of_ne_two P 0 (fun s hs1 hs2 ↦ by
      rw [hP_eval, Polynomial.eval_zero]
      have hsub : ∑ ι : Fin (d + 1), (s ^ ι.1) • (a ι - b ι) = 0 := by
        simp only [smul_sub, Finset.sum_sub_distrib, sub_eq_zero]
        exact h s hs1 hs2
      rw [hsub, map_zero]) t
  rwa [hP_eval, Polynomial.eval_zero] at hP0

end PolynomialAlgebra

section PolynomialConservedQuantities

variable {E H M V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Definition 2.4 (Polynomial conserved quantity)**: a polynomial section
`p(t) = p^{(0)} + p^{(1)} t + ⋯ + p^{(d)} t^d` with differentiable (`MDifferentiable`) coefficients
`p^{(ι)} : M → V` that is `Γ(t)`-parallel (`Γ(t) p(t) = 0`) for every `t ∈ ℝ`. -/
structure PolynomialConservedQuantity
    (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    (eta : SmoothForm I M (V →L[ℝ] V) 1) (d : ℕ) where
  /-- Polynomial coefficients `p^{(0)}, …, p^{(d)} : M → V`. -/
  coeff : Fin (d + 1) → M → V
  /-- Differentiability (`MDifferentiable`) of each coefficient section `p^{(ι)}`. -/
  coeff_smooth : ∀ ι : Fin (d + 1), MDifferentiable I 𝓘(ℝ, V) (coeff ι)
  /-- Parallelism `Γ(t) p(t) = 0` for all `t ∈ ℝ`. -/
  parallel : ∀ t : ℝ,
    IsConnParallel eta t (fun x ↦ ∑ ι : Fin (d + 1), (t ^ ι.1) • coeff ι x)

variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- Evaluation `p(t)(x) = ∑_{ι=0}^d t^ι p^{(ι)}(x)` of a polynomial conserved quantity. -/
@[expose] def PolynomialConservedQuantity.eval {eta : SmoothForm I M (V →L[ℝ] V) 1} {d : ℕ}
    (p : PolynomialConservedQuantity I M eta d) (t : ℝ) (x : M) : V :=
  ∑ ι : Fin (d + 1), (t ^ ι.1) • p.coeff ι x

/-- Unfolding lemma for `PolynomialConservedQuantity.eval`. -/
theorem PolynomialConservedQuantity.eval_apply {eta : SmoothForm I M (V →L[ℝ] V) 1} {d : ℕ}
    (p : PolynomialConservedQuantity I M eta d) (t : ℝ) (x : M) :
    p.eval t x = ∑ ι : Fin (d + 1), (t ^ ι.1) • p.coeff ι x :=
  rfl

/-- Evaluation at `t = 0` recovers the constant term `p^{(0)}`. -/
@[simp]
theorem PolynomialConservedQuantity.eval_zero {eta : SmoothForm I M (V →L[ℝ] V) 1} {d : ℕ}
    (p : PolynomialConservedQuantity I M eta d) (x : M) :
    p.eval 0 x = p.coeff 0 x := by
  rw [PolynomialConservedQuantity.eval_apply p 0 x, Finset.sum_eq_single (0 : Fin (d + 1))]
  · simp
  · intro ι _ hι
    have hval : ι.1 ≠ 0 := fun h ↦ hι (Fin.ext h)
    simp [zero_pow hval]
  · intro hmem
    exact (hmem (Finset.mem_univ 0)).elim

/-- For any fixed `t ∈ ℝ`, the evaluated section `x ↦ p.eval t x` is manifold-differentiable. -/
theorem PolynomialConservedQuantity.eval_mdifferentiable
    {eta : SmoothForm I M (V →L[ℝ] V) 1} {d : ℕ}
    (p : PolynomialConservedQuantity I M eta d) (t : ℝ) :
    MDifferentiable I 𝓘(ℝ, V) (p.eval t) := by
  intro x
  have hsum : MDifferentiableAt I 𝓘(ℝ, V)
      (∑ ι : Fin (d + 1), (t ^ ι.1) • p.coeff ι) x :=
    MDifferentiableAt.sum fun ι _ ↦ (p.coeff_smooth ι x).const_smul (t ^ ι.1)
  have heq : (∑ ι : Fin (d + 1), (t ^ ι.1) • p.coeff ι) = p.eval t := by
    ext y
    simp [PolynomialConservedQuantity.eval]
  rwa [heq] at hsum

/-- **Definition 2.4 (Special isothermic surface of type `d`)**: an isothermic surface admitting
a pointwise nonzero polynomial conserved quantity of degree at most `d`. -/
@[expose] def IsSpecialIsothermic {B : LinearMap.BilinForm ℝ V}
    (S : SmoothIsothermicSurface B I M) (d : ℕ) : Prop :=
  ∃ p : PolynomialConservedQuantity I M S.eta d, ∀ x : M, ∃ ι : Fin (d + 1), p.coeff ι x ≠ 0

/-- **Remark 2.5 (`d = 0`, constant conserved quantity)**: a polynomial conserved quantity of
degree `0` has `p(t) = p^{(0)}` with `d p^{(0)} = 0` (`mvfderiv I (p.coeff 0) x v = 0`). -/
def IsConstantConservedQuantity {eta : SmoothForm I M (V →L[ℝ] V) 1}
    (p : PolynomialConservedQuantity I M eta 0) : Prop :=
  ∀ (x : M) (v : TangentSpace I x), mvfderiv I (p.coeff 0) x v = 0

/-- Every degree-`0` polynomial conserved quantity satisfies `d p^{(0)} = 0` (Remark 2.5). -/
theorem constantConservedQuantity_mvfderiv_zero {eta : SmoothForm I M (V →L[ℝ] V) 1}
    (p : PolynomialConservedQuantity I M eta 0) :
    IsConstantConservedQuantity p := by
  intro x v
  have h0 := p.parallel 0 x v
  change mvfderiv I (fun x ↦ ∑ ι : Fin 1, (0 ^ ι.1) • p.coeff ι x) x v +
      (0 : ℝ) • (eta.1 x ![v] (∑ ι : Fin 1, (0 ^ ι.1) • p.coeff ι x)) = 0 at h0
  simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul, zero_smul, add_zero] at h0
  exact h0

/-- Every degree-`0` polynomial conserved quantity on a preconnected manifold has constant
coefficient section `p^{(0)}` (Remark 2.5). -/
theorem constantConservedQuantity_eq_const [PreconnectedSpace M]
    {eta : SmoothForm I M (V →L[ℝ] V) 1}
    (p : PolynomialConservedQuantity I M eta 0) (x y : M) :
    p.coeff 0 x = p.coeff 0 y := by
  refine (p.coeff_smooth 0).apply_eq_of_mfderiv_eq_zero (fun z ↦ ?_) x y
  rw [← TauCeti.mvfderiv_eq_zero_iff]
  ext v
  exact constantConservedQuantity_mvfderiv_zero p z v

/-- **Remark 2.5 (`d = 1`, linear conserved quantity)**: `p(t) = p^{(0)} + t p^{(1)}`. -/
abbrev LinearConservedQuantity (eta : SmoothForm I M (V →L[ℝ] V) 1) :=
  PolynomialConservedQuantity I M eta 1

/-- Coefficient differential system for a linear conserved quantity `p(t) = p^{(0)} + t p^{(1)}`:
`d p^{(0)} = 0`, `d p^{(1)} + η p^{(0)} = 0`, and `η p^{(1)} = 0`. -/
theorem linearConservedQuantity_system {eta : SmoothForm I M (V →L[ℝ] V) 1}
    (p : LinearConservedQuantity eta) (x : M) (v : TangentSpace I x) :
    mvfderiv I (p.coeff 0) x v = 0 ∧
      mvfderiv I (p.coeff 1) x v + eta.1 x ![v] (p.coeff 0 x) = 0 ∧
      eta.1 x ![v] (p.coeff 1 x) = 0 := by
  have hcoeff : ∀ t : ℝ,
      (t ^ 0) • mvfderiv I (p.coeff 0) x v +
      (t ^ 1) • (mvfderiv I (p.coeff 1) x v + eta.1 x ![v] (p.coeff 0 x)) +
      (t ^ 2) • eta.1 x ![v] (p.coeff 1 x) = 0 := by
    intro t
    have ht := p.parallel t x v
    have h1 : (fun y ↦ ∑ ι : Fin 2, (t ^ ι.1) • p.coeff ι y) =
        p.coeff 0 + t • p.coeff 1 := by
      ext y
      simp [Fin.sum_univ_two]
    have hderiv : mvfderiv I (fun y ↦ ∑ ι : Fin 2, (t ^ ι.1) • p.coeff ι y) x v =
        mvfderiv I (p.coeff 0) x v + t • mvfderiv I (p.coeff 1) x v := by
      rw [h1, mvfderiv_add (p.coeff_smooth 0 x) ((p.coeff_smooth 1 x).const_smul t)]
      simpa [Pi.smul_def] using
        congrArg (fun L ↦ mvfderiv I (p.coeff 0) x v + L v)
          (mvfderiv_const_smul (p.coeff_smooth 1 x) t)
    change mvfderiv I (fun y ↦ ∑ ι : Fin 2, (t ^ ι.1) • p.coeff ι y) x v +
        t • (eta.1 x ![v] (∑ ι : Fin 2, (t ^ ι.1) • p.coeff ι x)) = 0 at ht
    rw [hderiv] at ht
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, one_smul, pow_one,
      map_add, map_smul] at ht
    calc
      (t ^ 0) • mvfderiv I (p.coeff 0) x v +
          (t ^ 1) • (mvfderiv I (p.coeff 1) x v + eta.1 x ![v] (p.coeff 0 x)) +
          (t ^ 2) • eta.1 x ![v] (p.coeff 1 x)
        = mvfderiv I (p.coeff 0) x v + t • mvfderiv I (p.coeff 1) x v +
            t • (eta.1 x ![v] (p.coeff 0 x) + t • eta.1 x ![v] (p.coeff 1 x)) := by
          rw [pow_zero, one_smul, pow_one, smul_add, smul_add, pow_two, mul_smul]
          module
      _ = 0 := ht
  let c : Fin 3 → V := ![
    mvfderiv I (p.coeff 0) x v,
    mvfderiv I (p.coeff 1) x v + eta.1 x ![v] (p.coeff 0 x),
    eta.1 x ![v] (p.coeff 1 x)
  ]
  have hc_all := fin_poly_coeff_eq_zero c (fun t ↦ by
    simpa [c, Fin.sum_univ_three] using hcoeff t)
  exact ⟨hc_all 0, hc_all 1, hc_all 2⟩

/-- The leading coefficient `p^{(d)}` of any degree-`d` polynomial conserved quantity satisfies
`η(p^{(d)}) = 0` pointwise. -/
theorem PolynomialConservedQuantity.eta_top_eq_zero
    {eta : SmoothForm I M (V →L[ℝ] V) 1} {d : ℕ}
    (p : PolynomialConservedQuantity I M eta d) (x : M) (v : TangentSpace I x) :
    eta.1 x ![v] (p.coeff ⟨d, Nat.lt_succ_self d⟩ x) = 0 := by
  let a : Fin (d + 2) → V := fun j ↦
    if h : j.1 ≤ d then mvfderiv I (p.coeff ⟨j.1, Nat.lt_succ_of_le h⟩) x v else 0
  let b : Fin (d + 2) → V := fun j ↦
    if h : 0 < j.1 then eta.1 x ![v] (p.coeff ⟨j.1 - 1, by omega⟩ x) else 0
  have ha_sum (t : ℝ) :
      ∑ j : Fin (d + 2), (t ^ j.1) • a j =
        ∑ ι : Fin (d + 1), (t ^ ι.1) • mvfderiv I (p.coeff ι) x v := by
    rw [Fin.sum_univ_castSucc]
    have hlast : a (Fin.last (d + 1)) = 0 := dite_eq_right_iff.mpr fun h ↦ by simp at h
    rw [hlast, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun ι _ ↦ ?_
    have hle : ι.1 ≤ d := Nat.lt_succ_iff.mp ι.isLt
    have ha_eq : a (Fin.castSucc ι) = mvfderiv I (p.coeff ι) x v := by
      simp only [a, Fin.val_castSucc, Fin.eta]
      exact dite_eq_left_iff.mpr fun h ↦ absurd hle h
    rw [ha_eq, Fin.val_castSucc]
  have hb_sum (t : ℝ) :
      ∑ j : Fin (d + 2), (t ^ j.1) • b j =
        t • (eta.1 x ![v] (∑ ι : Fin (d + 1), (t ^ ι.1) • p.coeff ι x)) := by
    rw [Fin.sum_univ_succ]
    have h0 : b 0 = 0 := dite_eq_right_iff.mpr fun h ↦ by simp at h
    rw [h0, smul_zero, zero_add, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ι _ ↦ ?_
    have hpos : 0 < ι.succ.1 := Nat.succ_pos ι.1
    have hidx : (⟨ι.succ.1 - 1, by omega⟩ : Fin (d + 1)) = ι := by ext; simp
    have hb_eq : b ι.succ = eta.1 x ![v] (p.coeff ι x) := by
      simp only [b, dite_eq_left_iff.mpr fun h ↦ absurd hpos h, hidx]
    rw [hb_eq, Fin.val_succ, pow_succ', map_smul, mul_smul]
  have hvanish : ∀ t : ℝ, ∑ j : Fin (d + 2), (t ^ j.1) • (a j + b j) = 0 := by
    intro t
    have ht := p.parallel t x v
    have hderiv :
        mvfderiv I (fun y ↦ ∑ ι : Fin (d + 1), (t ^ ι.1) • p.coeff ι y) x v =
          ∑ ι : Fin (d + 1), (t ^ ι.1) • mvfderiv I (p.coeff ι) x v := by
      have hfn : (fun y ↦ ∑ ι : Fin (d + 1), (t ^ ι.1) • p.coeff ι y) =
          fun y ↦ ∑ ι : Fin (d + 1), ((t ^ ι.1) • p.coeff ι) y := rfl
      rw [hfn, TauCeti.mvfderiv_fun_sum fun ι _ ↦ (p.coeff_smooth ι x).const_smul (t ^ ι.1)]
      simp only [sum_apply, TauCeti.mvfderiv_const_smul_field, smul_apply]
    change mvfderiv I (fun y ↦ ∑ ι : Fin (d + 1), (t ^ ι.1) • p.coeff ι y) x v +
        t • (eta.1 x ![v] (∑ ι : Fin (d + 1), (t ^ ι.1) • p.coeff ι x)) = 0 at ht
    rw [hderiv] at ht
    simp only [smul_add, Finset.sum_add_distrib, ha_sum t, hb_sum t]
    exact ht
  have htop := fin_poly_coeff_eq_zero (fun j ↦ a j + b j) hvanish ⟨d + 1, Nat.lt_succ_self _⟩
  have ha_top : a ⟨d + 1, Nat.lt_succ_self _⟩ = 0 :=
    dite_eq_right_iff.mpr fun h ↦ by simp at h
  have hb_top : b ⟨d + 1, Nat.lt_succ_self _⟩ =
      eta.1 x ![v] (p.coeff ⟨d, Nat.lt_succ_self d⟩ x) := by
    have hpos : 0 < (⟨d + 1, Nat.lt_succ_self _⟩ : Fin (d + 2)).1 := Nat.succ_pos d
    have hidx : (⟨(⟨d + 1, Nat.lt_succ_self _⟩ : Fin (d + 2)).1 - 1, by omega⟩ : Fin (d + 1)) =
        ⟨d, Nat.lt_succ_self d⟩ := by ext; simp
    simp only [b, dite_eq_left_iff.mpr fun h ↦ absurd hpos h, hidx]
  rwa [ha_top, hb_top, zero_add] at htop

/-- On a smooth isothermic surface `S`, the leading coefficient `p^{(d)}` of any polynomial
conserved quantity of `S` is everywhere `B`-orthogonal to `S.lift`. -/
theorem PolynomialConservedQuantity.top_ortho_lift {B : LinearMap.BilinForm ℝ V}
    {S : SmoothIsothermicSurface B I M} {d : ℕ}
    (p : PolynomialConservedQuantity I M S.eta d) (x : M) :
    B (p.coeff ⟨d, Nat.lt_succ_self d⟩ x) (S.lift x) = 0 :=
  S.ortho_lift_of_eta_apply_eq_zero x (p.eta_top_eq_zero x)

end PolynomialConservedQuantities

end Papers.arxiv_2603_21870
