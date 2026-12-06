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

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2602_10926.ClassicalMoments
public import Papers.arxiv_2602_10926.OperatorRepresentations

import Mathlib.MeasureTheory.Integral.Prod

/-!
# $K$-Positivity Preservers and Their Moment Characterization

This module formalizes Chapter 5, Sections 5.1–5.2 (*Definition* and *Characterization of
$K$-Positivity Preserver*) of Philipp J. di Dio, *Linear Operators on Polynomials and
$K$-Positivity Preserver -- A journey from analysis to algebra and back* (`arXiv:2602.10926v1`),
proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2602.10926».IsKPositivityPreserver`,
  `Papers.«arxiv-2602.10926».IsPositivityPreserver`: $K$-positivity preservers and
  $\mathbb{R}^n$-positivity preservers, closure under algebraic operations, the empty-set case,
  and rank-one moment-functional examples (`isKPositivityPreserver_momentFunctional_smul`).
- `Papers.«arxiv-2602.10926».frozenCoeffOp`,
  `Papers.«arxiv-2602.10926».eval_frozenCoeffOp_self`: the frozen-coefficient operator $T_y$ at a
  point $y \in \mathbb{R}^n$.
- `Papers.«arxiv-2602.10926».isMvMomentSeq_factorial_mul_eval_of_isKPositivityPreserver`,
  `Papers.«arxiv-2602.10926».eval_frozenCoeffOp_eq_integral_add`,
  `Papers.«arxiv-2602.10926».isKPositivityPreserver_diffOpOfCoeffs_iff`,
  `Papers.«arxiv-2602.10926».isKPositivityPreserver_canonicalCoeffs_iff`: characterization of
  $K$-positivity preservers via $(K - y)$-moment sequences and their integral representation.
- `Papers.«arxiv-2602.10926».eval_diagonalOp_eq_integral_mul`,
  `Papers.«arxiv-2602.10926».isPositivityPreserver_diagonalOp_iff`: Borcea's characterization and
  integral formula for diagonal positivity preservers.
- `Papers.«arxiv-2602.10926».hadamardMeasure`,
  `Papers.«arxiv-2602.10926».isMvMomentMeasure_hadamardMeasure`,
  `Papers.«arxiv-2602.10926».isMvMomentSeq_mul`,
  `Papers.«arxiv-2602.10926».hadamardMeasure_dirac`: Hadamard product of moment sequences and
  multiplicative convolution of representing measures.

## Source correspondence

Corresponds to Chapter 5, Sections 5.1–5.2 (lines 2196–2528) and Problems
Ch. 5, Problems 1–2 and Ch. 5, Problem 7 (lines 2849–2857, 2888–2890) of `arXiv:2602.10926v1`:
- Section 5.1 Definition (lines 2225–2237): `IsKPositivityPreserver`, `IsPositivityPreserver`.
- Example 50 (lines 2243–2255): `isKPositivityPreserver_momentFunctional_smul`.
- Definition 51, Eq. (19) (lines 2258–2280): `frozenCoeffOp`,
  `eval_frozenCoeffOp_self`.
- Lemma 52 (lines 2288–2344):
  `isMvMomentSeq_factorial_mul_eval_of_isKPositivityPreserver`.
- Lemma 53 (lines 2347–2380): `eval_frozenCoeffOp_eq_integral_add`.
- Theorem 54 (lines 2386–2422): `isKPositivityPreserver_diffOpOfCoeffs_iff`,
  `isKPositivityPreserver_canonicalCoeffs_iff`, `eval_diffOpOfCoeffs_eq_integral_add`.
- Diagonal positivity preservers (Eq. (21), lines 2428–2482):
  `isPositivityPreserver_diagonalOp_iff`, `eval_diagonalOp_eq_integral_mul`.
- Corollary 56 and Ch. 5, Problems 1–2 (lines 2485–2510, 2849–2857): `hadamardMeasure`,
  `isMvMomentMeasure_hadamardMeasure`, `isMvMomentSeq_mul`, `hadamardMeasure_dirac`.
- Ch. 5, Problem 7 (lines 2888–2890): `posCone_empty`, `isKPositivityPreserver_empty`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_10926

open MeasureTheory MvPolynomial Set
open scoped Pointwise

/-! ### 1. Definitions, Closure Properties, and Frozen-Coefficient Operators -/

section Definitions

variable {n : ℕ}

/-- A linear operator $T : \mathbb{R}[x_1,\dots,x_n] \to \mathbb{R}[x_1,\dots,x_n]$ is a
*$K$-positivity preserver* if $T(\mathrm{Pos}(K)) \subseteq \mathrm{Pos}(K)$. -/
@[expose, nolint defsWithUnderscore] def IsKPositivityPreserver (K : Set (Fin n → ℝ))
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ f ∈ MvPolynomial.posCone K, T f ∈ MvPolynomial.posCone K

/-- Definitional expansion of `IsKPositivityPreserver`. -/
theorem isKPositivityPreserver_def (K : Set (Fin n → ℝ))
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    IsKPositivityPreserver K T =
      (∀ f ∈ MvPolynomial.posCone K, T f ∈ MvPolynomial.posCone K) := by rfl

/-- Characterization of `IsKPositivityPreserver` via `MvPolynomial.posCone`. -/
theorem isKPositivityPreserver_iff_mapsTo {K : Set (Fin n → ℝ)}
    {T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ} :
    IsKPositivityPreserver K T ↔ ∀ f ∈ MvPolynomial.posCone K, T f ∈ MvPolynomial.posCone K :=
  by exact Iff.rfl

/-- Pointwise characterization of `IsKPositivityPreserver`. -/
@[simp, grind =]
theorem isKPositivityPreserver_iff {K : Set (Fin n → ℝ)}
    {T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ} :
    IsKPositivityPreserver K T ↔
      ∀ f : MvPolynomial (Fin n) ℝ,
        (∀ x ∈ K, 0 ≤ MvPolynomial.eval x f) → ∀ x ∈ K, 0 ≤ MvPolynomial.eval x (T f) :=
  by exact Iff.rfl

/-- Applying a $K$-positivity preserver preserves membership in `MvPolynomial.posCone K`. -/
theorem IsKPositivityPreserver.apply_mem {K : Set (Fin n → ℝ)}
    {T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ}
    (hT : IsKPositivityPreserver K T) {f : MvPolynomial (Fin n) ℝ}
    (hf : f ∈ MvPolynomial.posCone K) : T f ∈ MvPolynomial.posCone K :=
  hT f hf

/-- Evaluating a $K$-positivity preserver on a polynomial nonnegative on $K$ yields a nonnegative
value at every point of $K$. -/
theorem IsKPositivityPreserver.eval_nonneg {K : Set (Fin n → ℝ)}
    {T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ}
    (hT : IsKPositivityPreserver K T) {f : MvPolynomial (Fin n) ℝ}
    (hf : f ∈ MvPolynomial.posCone K) {x : Fin n → ℝ} (hx : x ∈ K) :
    0 ≤ MvPolynomial.eval x (T f) :=
  hT f hf x hx

/-- A linear operator $T : \mathbb{R}[x_1,\dots,x_n] \to \mathbb{R}[x_1,\dots,x_n]$ is a
*positivity preserver* if it is an $\mathbb{R}^n$-positivity preserver. -/
@[expose, nolint defsWithUnderscore] def IsPositivityPreserver
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) : Prop :=
  IsKPositivityPreserver Set.univ T

/-- Definitional expansion of `IsPositivityPreserver`. -/
theorem isPositivityPreserver_def
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    IsPositivityPreserver T = IsKPositivityPreserver Set.univ T := by rfl

/-- Pointwise characterization of `IsPositivityPreserver`. -/
@[simp, grind =]
theorem isPositivityPreserver_iff
    {T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ} :
    IsPositivityPreserver T ↔
      ∀ f : MvPolynomial (Fin n) ℝ,
        (∀ x : Fin n → ℝ, 0 ≤ MvPolynomial.eval x f) →
          ∀ x : Fin n → ℝ, 0 ≤ MvPolynomial.eval x (T f) := by
  simp [IsPositivityPreserver]

/-- The identity operator is a $K$-positivity preserver for every $K \subseteq \mathbb{R}^n$. -/
theorem isKPositivityPreserver_id (K : Set (Fin n → ℝ)) :
    IsKPositivityPreserver K (LinearMap.id : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :=
  fun _ hf ↦ hf

/-- The zero operator is a $K$-positivity preserver for every $K \subseteq \mathbb{R}^n$. -/
theorem isKPositivityPreserver_zero (K : Set (Fin n → ℝ)) :
    IsKPositivityPreserver K (0 : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :=
  fun _ _ ↦ MvPolynomial.zero_mem_posCone K

/-- The sum of two $K$-positivity preservers is a $K$-positivity preserver. -/
theorem IsKPositivityPreserver.add {K : Set (Fin n → ℝ)}
    {S T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ}
    (hS : IsKPositivityPreserver K S) (hT : IsKPositivityPreserver K T) :
    IsKPositivityPreserver K (S + T) := fun f hf ↦
  MvPolynomial.add_mem_posCone (hS f hf) (hT f hf)

/-- The composition of two $K$-positivity preservers is a $K$-positivity preserver. -/
theorem IsKPositivityPreserver.comp {K : Set (Fin n → ℝ)}
    {S T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ}
    (hS : IsKPositivityPreserver K S) (hT : IsKPositivityPreserver K T) :
    IsKPositivityPreserver K (S.comp T) := fun f hf ↦
  hS (T f) (hT f hf)

/-- A nonnegative scalar multiple of a $K$-positivity preserver is a $K$-positivity preserver. -/
theorem IsKPositivityPreserver.smul {K : Set (Fin n → ℝ)} {c : ℝ} (hc : 0 ≤ c)
    {T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ}
    (hT : IsKPositivityPreserver K T) :
    IsKPositivityPreserver K (c • T) := fun f hf ↦
  MvPolynomial.smul_mem_posCone hc (hT f hf)

/-- $K$-positivity preservation depends only on the closure of $K$. -/
theorem isKPositivityPreserver_closure {K : Set (Fin n → ℝ)}
    {T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ} :
    IsKPositivityPreserver (closure K) T ↔ IsKPositivityPreserver K T := by
  simp only [isKPositivityPreserver_iff_mapsTo, MvPolynomial.posCone_closure]

/-- Every polynomial is vacuously nonnegative on the empty set: $\mathrm{Pos}(\emptyset) =
\mathbb{R}[x_1,\dots,x_n]$. -/
theorem posCone_empty :
    MvPolynomial.posCone (∅ : Set (Fin n → ℝ)) = Set.univ := by
  ext p
  simp

/-- Every linear operator on $\mathbb{R}[x_1,\dots,x_n]$ is an $\emptyset$-positivity preserver. -/
theorem isKPositivityPreserver_empty
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    IsKPositivityPreserver (∅ : Set (Fin n → ℝ)) T := by
  simp

/-- Rank-one example: if $p \in \mathrm{Pos}(K)$ and $L$ is a $K$-moment functional, then the
linear operator $f \mapsto L(f) \cdot p$ is a $K$-positivity preserver. -/
theorem isKPositivityPreserver_momentFunctional_smul {K : Set (Fin n → ℝ)}
    {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ MvPolynomial.posCone K)
    {L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    (hL : ∃ μ : Measure (Fin n → ℝ), ProbabilityTheory.IsMvMomentMeasure L K μ) :
    IsKPositivityPreserver K (L.smulRight p) := by
  obtain ⟨μ, hμ⟩ := hL
  intro f hf
  simpa only [LinearMap.smulRight_apply] using
    MvPolynomial.smul_mem_posCone (hμ.nonneg_of_mem_posCone hf) hp

/-- The frozen-coefficient differential operator
$T_y := \sum_{\alpha \in \mathbb{N}_0^n} q_\alpha(y) \cdot \partial^\alpha$ obtained by evaluating
the polynomial coefficients $q_\alpha$ at a fixed point $y \in \mathbb{R}^n$. -/
@[nolint defsWithUnderscore]
noncomputable def frozenCoeffOp (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ)
    (y : Fin n → ℝ) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  diffOpOfCoeffs (fun α ↦ MvPolynomial.C (MvPolynomial.eval y (q α)))

/-- Definitional formula for `frozenCoeffOp`. -/
theorem frozenCoeffOp_def (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) (y : Fin n → ℝ) :
    frozenCoeffOp q y =
      diffOpOfCoeffs (fun α ↦ MvPolynomial.C (MvPolynomial.eval y (q α))) := by rfl

/-- Application formula for `frozenCoeffOp`. -/
theorem frozenCoeffOp_apply (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) (y : Fin n → ℝ)
    (f : MvPolynomial (Fin n) ℝ) :
    frozenCoeffOp q y f =
      ∑ α ∈ multiIndexLe n f.totalDegree,
        MvPolynomial.C (MvPolynomial.eval y (q α)) * iterPDeriv α f := by rfl

/-- Evaluation of `frozenCoeffOp q y f` at any point $x \in \mathbb{R}^n$. -/
theorem eval_frozenCoeffOp (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ)
    (x y : Fin n → ℝ) (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval x (frozenCoeffOp q y f) =
      ∑ α ∈ multiIndexLe n f.totalDegree,
        MvPolynomial.eval y (q α) * MvPolynomial.eval x (iterPDeriv α f) := by
  rw [frozenCoeffOp_apply, map_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [map_mul, MvPolynomial.eval_C]

/-- Evaluating `frozenCoeffOp q x f` at $x$ agrees with evaluating `diffOpOfCoeffs q f` at $x$:
$(T_x f)(x) = (T f)(x)$. -/
@[simp, grind =]
theorem eval_frozenCoeffOp_self (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval x (frozenCoeffOp q x f) =
      MvPolynomial.eval x (diffOpOfCoeffs q f) := by
  rw [eval_frozenCoeffOp, diffOpOfCoeffs_apply, map_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [map_mul]

end Definitions

/-! ### 2. Characterization of $K$-Positivity Preservers -/

section Characterization

variable {n : ℕ}

/-- Pointwise translation identity identifying `(fun x ↦ x - y) '' K` with `K - {y}`. -/
theorem image_sub_eq_sub_singleton (K : Set (Fin n → ℝ)) (y : Fin n → ℝ) :
    (fun x : Fin n → ℝ ↦ x - y) '' K = K - {y} := by
  ext z
  simp only [Set.mem_image, Set.mem_sub, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, y, rfl, rfl⟩
  · rintro ⟨x, hx, _, rfl, rfl⟩
    exact ⟨x, hx, rfl⟩

private lemma isClosed_image_sub {K : Set (Fin n → ℝ)} (hK : IsClosed K) (y : Fin n → ℝ) :
    IsClosed ((fun x : Fin n → ℝ ↦ x - y) '' K) :=
  (Homeomorph.subRight y).isClosed_image.mpr hK

/-- Necessity direction of the $K$-positivity preserver characterization: if $K \subseteq
\mathbb{R}^n$ is closed and $T = \sum_\alpha q_\alpha \partial^\alpha$ is a $K$-positivity
preserver, then for every $y \in K$ the sequence $(\alpha! \cdot q_\alpha(y))_{\alpha}$ is a
$(K - y)$-moment sequence. -/
theorem isMvMomentSeq_factorial_mul_eval_of_isKPositivityPreserver {K : Set (Fin n → ℝ)}
    (hK : IsClosed K) {q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ}
    (hT : IsKPositivityPreserver K (diffOpOfCoeffs q)) {y : Fin n → ℝ} (hy : y ∈ K) :
    IsMvMomentSeq ((fun x : Fin n → ℝ ↦ x - y) '' K)
      (fun α ↦ (multiFactorial α : ℝ) * MvPolynomial.eval y (q α)) := by
  let Ly : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ :=
    (MvPolynomial.aeval (R := ℝ) y).toLinearMap.comp (frozenCoeffOp q y)
  have hLy_pos : ∀ f ∈ MvPolynomial.posCone K, 0 ≤ Ly f := fun f hf ↦ by
    change 0 ≤ MvPolynomial.eval y (frozenCoeffOp q y f)
    rw [eval_frozenCoeffOp_self]
    exact hT.eval_nonneg hf hy
  obtain ⟨μy, hμy⟩ := (ProbabilityTheory.exists_isMvMomentMeasure_iff hK Ly).mpr hLy_pos
  obtain ⟨_, _, hfin, hKc, hrep⟩ := (ProbabilityTheory.isMvMomentMeasure_iff Ly K μy).mp hμy
  let e : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) := Homeomorph.subRight y
  let νy : Measure (Fin n → ℝ) := μy.map e
  have hνfin : IsFiniteMeasure νy := Measure.isFiniteMeasure_map μy e
  rw [isMvMomentSeq_iff_exists_monomial_measure]
  refine ⟨νy, inferInstance, hνfin, ?_, fun β ↦ ?_⟩
  · have hclosed : IsClosed ((fun x : Fin n → ℝ ↦ x - y) '' K) := isClosed_image_sub hK y
    rw [Measure.map_apply e.continuous.measurable hclosed.isOpen_compl.measurableSet]
    have hpre : e ⁻¹' ((fun x : Fin n → ℝ ↦ x - y) '' K)ᶜ = Kᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_image]
      constructor
      · intro h hx
        exact h ⟨x, hx, rfl⟩
      · rintro h ⟨x', hx', hxx'⟩
        have heq : x' = x := sub_left_inj.mp hxx'
        exact h (heq ▸ hx')
    rwa [hpre]
  · let fβ : MvPolynomial (Fin n) ℝ := ∏ i : Fin n, (MvPolynomial.X i - MvPolynomial.C (y i)) ^ β i
    have heval_fβ : ∀ x : Fin n → ℝ,
        MvPolynomial.eval x fβ = (fun z : Fin n → ℝ ↦ ∏ i : Fin n, z i ^ β i) (e x) := fun x ↦ by
      simp [fβ, e]
    obtain ⟨hint_fβ, hLy_eq⟩ := hrep fβ
    have hcomp_int :
        Integrable ((fun z : Fin n → ℝ ↦ ∏ i : Fin n, z i ^ β i) ∘ e) μy := by
      simpa only [Function.comp_def, ← heval_fβ] using hint_fβ
    have hint_ν : Integrable (fun z : Fin n → ℝ ↦ ∏ i : Fin n, z i ^ β i) νy :=
      (e.toMeasurableEquiv.measurableEmbedding.integrable_map_iff
        (g := fun z : Fin n → ℝ ↦ ∏ i : Fin n, z i ^ β i)).mpr hcomp_int
    refine ⟨hint_ν, ?_⟩
    rw [integral_map e.continuous.measurable.aemeasurable
      (by fun_prop : Continuous fun z : Fin n → ℝ ↦ ∏ i : Fin n, z i ^ β i).aestronglyMeasurable]
    have hint_eq :
        ∫ x : Fin n → ℝ, (∏ i : Fin n, (e x) i ^ β i) ∂μy = Ly fβ := by
      rw [hLy_eq]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (heval_fβ x).symm)
    rw [hint_eq]
    change MvPolynomial.eval y (frozenCoeffOp q y fβ) =
      (multiFactorial β : ℝ) * MvPolynomial.eval y (q β)
    let d : ℕ := max fβ.totalDegree (multiDeg β)
    have hd : fβ.totalDegree ≤ d := le_max_left _ _
    rw [frozenCoeffOp_def, diffOpOfCoeffs_eq_sum_le _ fβ hd, map_sum]
    have hterm : ∀ α ∈ multiIndexLe n d,
        MvPolynomial.eval y
            (MvPolynomial.C (MvPolynomial.eval y (q α)) * iterPDeriv α fβ) =
          if α = β then (multiFactorial β : ℝ) * MvPolynomial.eval y (q β) else 0 := fun α _ ↦ by
      rw [map_mul, MvPolynomial.eval_C, eval_iterPDeriv_shifted_monomial]
      split_ifs with h
      · subst h; ring
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have hmem : β ∈ multiIndexLe n d := mem_multiIndexLe.mpr (le_max_right _ _)
    simp [hmem]

/-- Polynomial integrability under shift $x \mapsto f(x + y)$ with respect to a representing
measure $\mu_y$ of $(\alpha! \cdot q_\alpha(y))$. -/
theorem integrable_eval_add_of_isMvMomentMeasure
    {q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ} {y : Fin n → ℝ} {S : Set (Fin n → ℝ)}
    {μy : Measure (Fin n → ℝ)}
    (hμ : ProbabilityTheory.IsMvMomentMeasure
      (mvRieszFunctional (fun α ↦ (multiFactorial α : ℝ) * MvPolynomial.eval y (q α))) S μy)
    (f : MvPolynomial (Fin n) ℝ) :
    Integrable (fun x : Fin n → ℝ ↦ MvPolynomial.eval (x + y) f) μy := by
  obtain ⟨_, _, _, _, hrep⟩ := (ProbabilityTheory.isMvMomentMeasure_iff _ S μy).mp hμ
  have hfun : (fun x : Fin n → ℝ ↦ MvPolynomial.eval (x + y) f) =
      fun x : Fin n → ℝ ↦ ∑ α ∈ multiIndexLe n f.totalDegree,
        (MvPolynomial.eval y (iterPDeriv α f) / (multiFactorial α : ℝ)) *
          (∏ i : Fin n, x i ^ α i) :=
    funext fun x ↦ eval_add_eq_sum_iterPDeriv f x y
  rw [hfun]
  refine integrable_finsetSum (multiIndexLe n f.totalDegree) fun α _ ↦ ?_
  let pα : MvPolynomial (Fin n) ℝ := ∏ i : Fin n, (MvPolynomial.X i) ^ α i
  have hint_α : Integrable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ α i) μy := by
    simpa [pα] using (hrep pα).1
  exact hint_α.const_mul _

/-- Integral representation of the frozen-coefficient operator $T_y$: if $\mu_y$ represents the
moment sequence $(\alpha! \cdot q_\alpha(y))$, then
$(T_y f)(y) = \int f(x + y)\,d\mu_y(x)$ for every polynomial $f$. -/
theorem eval_frozenCoeffOp_eq_integral_add
    {q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ} {y : Fin n → ℝ} {S : Set (Fin n → ℝ)}
    {μy : Measure (Fin n → ℝ)}
    (hμ : ProbabilityTheory.IsMvMomentMeasure
      (mvRieszFunctional (fun α ↦ (multiFactorial α : ℝ) * MvPolynomial.eval y (q α))) S μy)
    (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval y (frozenCoeffOp q y f) =
      ∫ x : Fin n → ℝ, MvPolynomial.eval (x + y) f ∂μy := by
  obtain ⟨_, _, _, _, hrep⟩ := (ProbabilityTheory.isMvMomentMeasure_iff _ S μy).mp hμ
  have hfun : (fun x : Fin n → ℝ ↦ MvPolynomial.eval (x + y) f) =
      fun x : Fin n → ℝ ↦ ∑ α ∈ multiIndexLe n f.totalDegree,
        (MvPolynomial.eval y (iterPDeriv α f) / (multiFactorial α : ℝ)) *
          (∏ i : Fin n, x i ^ α i) :=
    funext fun x ↦ eval_add_eq_sum_iterPDeriv f x y
  have hmon : ∀ α : Fin n →₀ ℕ,
      Integrable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ α i) μy ∧
        ∫ x : Fin n → ℝ, (∏ i : Fin n, x i ^ α i) ∂μy =
          (multiFactorial α : ℝ) * MvPolynomial.eval y (q α) := fun α ↦ by
    let pα : MvPolynomial (Fin n) ℝ := ∏ i : Fin n, (MvPolynomial.X i) ^ α i
    obtain ⟨hint, heq⟩ := hrep pα
    have hev : (fun x : Fin n → ℝ ↦ MvPolynomial.eval x pα) =
        fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ α i := funext fun x ↦ by simp [pα]
    rw [hev] at hint heq
    exact ⟨hint, heq.symm.trans (mvRieszFunctional_X_pow_prod _ α)⟩
  rw [hfun, integral_finsetSum (multiIndexLe n f.totalDegree) fun α _ ↦ (hmon α).1.const_mul _,
    eval_frozenCoeffOp]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [integral_const_mul, (hmon α).2]
  have hne : (multiFactorial α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)
  field_simp [hne]

/-- Integral representation of `diffOpOfCoeffs q` at $y$: if $\mu_y$ represents
$(\alpha! \cdot q_\alpha(y))$, then $(Tf)(y) = \int f(x + y)\,d\mu_y(x)$. -/
theorem eval_diffOpOfCoeffs_eq_integral_add
    {q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ} {y : Fin n → ℝ} {S : Set (Fin n → ℝ)}
    {μy : Measure (Fin n → ℝ)}
    (hμ : ProbabilityTheory.IsMvMomentMeasure
      (mvRieszFunctional (fun α ↦ (multiFactorial α : ℝ) * MvPolynomial.eval y (q α))) S μy)
    (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval y (diffOpOfCoeffs q f) =
      ∫ x : Fin n → ℝ, MvPolynomial.eval (x + y) f ∂μy := by
  rw [← eval_frozenCoeffOp_self, eval_frozenCoeffOp_eq_integral_add hμ f]

/-- **Characterization of $K$-Positivity Preservers**: for any closed $K \subseteq \mathbb{R}^n$,
a differential operator $T = \sum_\alpha q_\alpha \partial^\alpha$ is a $K$-positivity preserver
if and only if for every $y \in K$, the sequence $(\alpha! \cdot q_\alpha(y))_{\alpha}$ is a
$(K - y)$-moment sequence. -/
theorem isKPositivityPreserver_diffOpOfCoeffs_iff {K : Set (Fin n → ℝ)} (hK : IsClosed K)
    (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) :
    IsKPositivityPreserver K (diffOpOfCoeffs q) ↔
      ∀ y ∈ K, IsMvMomentSeq ((fun x : Fin n → ℝ ↦ x - y) '' K)
        (fun α ↦ (multiFactorial α : ℝ) * MvPolynomial.eval y (q α)) := by
  refine ⟨fun hT y hy ↦ isMvMomentSeq_factorial_mul_eval_of_isKPositivityPreserver hK hT hy,
    fun h f hf y hy ↦ ?_⟩
  obtain ⟨μy, hμy⟩ := h y hy
  rw [eval_diffOpOfCoeffs_eq_integral_add hμy f]
  obtain ⟨_, _, _, hKc, _⟩ := (ProbabilityTheory.isMvMomentMeasure_iff _ _ μy).mp hμy
  refine integral_nonneg_of_ae (ae_iff.mpr ?_)
  refine measure_mono_null (t := ((fun x : Fin n → ℝ ↦ x - y) '' K)ᶜ) (fun x hx hmem ↦ ?_) hKc
  obtain ⟨z, hz, rfl⟩ := hmem
  exact hx (by simpa only [Pi.zero_apply, sub_add_cancel] using hf z hz)

/-- **Characterization of $K$-Positivity Preservers** for an arbitrary linear operator $T$ in terms
of its canonical differential coefficients `canonicalCoeffs T`. -/
theorem isKPositivityPreserver_canonicalCoeffs_iff {K : Set (Fin n → ℝ)} (hK : IsClosed K)
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    IsKPositivityPreserver K T ↔
      ∀ y ∈ K, IsMvMomentSeq ((fun x : Fin n → ℝ ↦ x - y) '' K)
        (fun α ↦ (multiFactorial α : ℝ) * MvPolynomial.eval y (canonicalCoeffs T α)) := by
  have h := isKPositivityPreserver_diffOpOfCoeffs_iff hK (canonicalCoeffs T)
  rwa [diffOpOfCoeffs_canonicalCoeffs T] at h

/-- Specialization of the $K$-positivity preserver characterization to $K = \mathbb{R}^n$:
`diffOpOfCoeffs q` is a positivity preserver if and only if $(\alpha! \cdot q_\alpha(y))$ is an
$\mathbb{R}^n$-moment sequence for every $y \in \mathbb{R}^n$. -/
theorem isPositivityPreserver_diffOpOfCoeffs_iff
    (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) :
    IsPositivityPreserver (diffOpOfCoeffs q) ↔
      ∀ y : Fin n → ℝ,
        IsMvMomentSeq Set.univ
          (fun α ↦ (multiFactorial α : ℝ) * MvPolynomial.eval y (q α)) := by
  have himg : ∀ y : Fin n → ℝ,
      (fun x : Fin n → ℝ ↦ x - y) '' (Set.univ : Set (Fin n → ℝ)) = Set.univ := fun y ↦ by
    ext z
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨z + y, trivial, add_sub_cancel_right z y⟩⟩
  rw [isPositivityPreserver_def, isKPositivityPreserver_diffOpOfCoeffs_iff isClosed_univ q]
  simp only [Set.mem_univ, forall_const, himg]

end Characterization

/-! ### 3. Diagonal Positivity Preservers and Hadamard Product of Moment Sequences -/

section DiagonalAndHadamard

variable {n : ℕ}

/-- Polynomial integrability under coordinatewise scaling $y \mapsto f(x \cdot y)$ with respect to
a representing measure $\mu$ of a moment sequence $t$. -/
theorem integrable_eval_mul_of_isMvMomentMeasure {t : (Fin n →₀ ℕ) → ℝ}
    {μ : Measure (Fin n → ℝ)}
    (hμ : ProbabilityTheory.IsMvMomentMeasure (mvRieszFunctional t) Set.univ μ)
    (x : Fin n → ℝ) (f : MvPolynomial (Fin n) ℝ) :
    Integrable (fun y : Fin n → ℝ ↦ MvPolynomial.eval (x * y) f) μ := by
  obtain ⟨_, _, _, _, hrep⟩ := (ProbabilityTheory.isMvMomentMeasure_iff _ Set.univ μ).mp hμ
  induction f using MvPolynomial.induction_on' with
  | monomial α a =>
    let pα : MvPolynomial (Fin n) ℝ := ∏ i : Fin n, (MvPolynomial.X i) ^ α i
    have hint_α : Integrable (fun y : Fin n → ℝ ↦ ∏ i : Fin n, y i ^ α i) μ := by
      simpa [pα] using (hrep pα).1
    have hfun : (fun y : Fin n → ℝ ↦ MvPolynomial.eval (x * y) (MvPolynomial.monomial α a)) =
        fun y : Fin n → ℝ ↦ (a * ∏ i : Fin n, x i ^ α i) * (∏ i : Fin n, y i ^ α i) := by
      funext y
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      simp_rw [Pi.mul_apply, mul_pow, Finset.prod_mul_distrib]
      ring
    rw [hfun]
    exact hint_α.const_mul _
  | add p q hp hq =>
    have hfun : (fun y : Fin n → ℝ ↦ MvPolynomial.eval (x * y) (p + q)) =
        (fun y : Fin n → ℝ ↦ MvPolynomial.eval (x * y) p) +
          (fun y : Fin n → ℝ ↦ MvPolynomial.eval (x * y) q) :=
      funext fun y ↦ by simp
    rw [hfun]
    exact hp.add hq

/-- Integral formula for a diagonal operator associated to a moment sequence $t$ with representing
measure $\mu$: $(T f)(x) = \int f(x_1 y_1, \dots, x_n y_n)\,d\mu(y)$. -/
theorem eval_diagonalOp_eq_integral_mul {t : (Fin n →₀ ℕ) → ℝ} {μ : Measure (Fin n → ℝ)}
    (hμ : ProbabilityTheory.IsMvMomentMeasure (mvRieszFunctional t) Set.univ μ)
    (x : Fin n → ℝ) (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval x (diagonalOp t f) =
      ∫ y : Fin n → ℝ, MvPolynomial.eval (x * y) f ∂μ := by
  obtain ⟨_, _, _, _, hrep⟩ := (ProbabilityTheory.isMvMomentMeasure_iff _ Set.univ μ).mp hμ
  induction f using MvPolynomial.induction_on' with
  | monomial α a =>
    let pα : MvPolynomial (Fin n) ℝ := ∏ i : Fin n, (MvPolynomial.X i) ^ α i
    have hint_eq : ∫ y : Fin n → ℝ, (∏ i : Fin n, y i ^ α i) ∂μ = t α := by
      have heq := (hrep pα).2
      have hev : (fun y : Fin n → ℝ ↦ MvPolynomial.eval y pα) =
          fun y : Fin n → ℝ ↦ ∏ i : Fin n, y i ^ α i := funext fun y ↦ by simp [pα]
      rw [hev] at heq
      exact heq.symm.trans (mvRieszFunctional_X_pow_prod t α)
    have hfun : (fun y : Fin n → ℝ ↦ MvPolynomial.eval (x * y) (MvPolynomial.monomial α a)) =
        fun y : Fin n → ℝ ↦ (a * ∏ i : Fin n, x i ^ α i) * (∏ i : Fin n, y i ^ α i) := by
      funext y
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      simp_rw [Pi.mul_apply, mul_pow, Finset.prod_mul_distrib]
      ring
    rw [hfun, integral_const_mul, hint_eq, diagonalOp_monomial, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    ring
  | add p q hp hq =>
    have hfun : (fun y : Fin n → ℝ ↦ MvPolynomial.eval (x * y) (p + q)) =
        fun y : Fin n → ℝ ↦ MvPolynomial.eval (x * y) p + MvPolynomial.eval (x * y) q :=
      funext fun y ↦ by simp
    rw [map_add, map_add, hp, hq, hfun,
      integral_add (integrable_eval_mul_of_isMvMomentMeasure hμ x p)
        (integrable_eval_mul_of_isMvMomentMeasure hμ x q)]

/-- **Characterization of Diagonal Positivity Preservers**: the diagonal operator `diagonalOp t`
is a positivity preserver on $\mathbb{R}^n$ if and only if $t$ is an $\mathbb{R}^n$-moment
sequence. -/
theorem isPositivityPreserver_diagonalOp_iff (t : (Fin n →₀ ℕ) → ℝ) :
    IsPositivityPreserver (diagonalOp t) ↔ IsMvMomentSeq Set.univ t := by
  constructor
  · intro hT
    rw [haviland_iff isClosed_univ t]
    have hRiesz : ∀ f : MvPolynomial (Fin n) ℝ,
        mvRieszFunctional t f = MvPolynomial.eval (1 : Fin n → ℝ) (diagonalOp t f) := fun f ↦ by
      induction f using MvPolynomial.induction_on' with
      | monomial α a =>
        rw [mvRieszFunctional_monomial, diagonalOp_monomial, MvPolynomial.eval_monomial,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        simp [mul_comm]
      | add p q hp hq =>
        rw [map_add, map_add, map_add, hp, hq]
    intro f hf
    rw [hRiesz f]
    exact hT f hf 1 trivial
  · rintro ⟨μ, hμ⟩ f hf x _
    rw [eval_diagonalOp_eq_integral_mul hμ x f]
    exact integral_nonneg fun y ↦ hf (x * y) trivial

/-- A diagonal operator is a positivity preserver if and only if its diagonal sequence is an
$\mathbb{R}^n$-moment sequence. -/
theorem IsDiagonalOp.isPositivityPreserver_iff
    {T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ} (hT : IsDiagonalOp T) :
    IsPositivityPreserver T ↔ IsMvMomentSeq Set.univ (diagonalSeq T) := by
  rw [← isPositivityPreserver_diagonalOp_iff, hT.diagonalOp_diagonalSeq]

/-- The multiplicative convolution (Hadamard product) $\nu \odot \mu := (\nu \times \mu) \circ
m^{-1}$ of two Borel measures on $\mathbb{R}^n$, pushed forward along coordinatewise multiplication
$m(x, y) = (x_1 y_1, \dots, x_n y_n)$. -/
@[nolint defsWithUnderscore]
noncomputable def hadamardMeasure (ν μ : Measure (Fin n → ℝ)) : Measure (Fin n → ℝ) :=
  (ν.prod μ).map (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.1 * p.2)

/-- Definitional expansion of `hadamardMeasure`. -/
theorem hadamardMeasure_def (ν μ : Measure (Fin n → ℝ)) :
    hadamardMeasure ν μ =
      (ν.prod μ).map (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.1 * p.2) := by rfl

/-- If $\nu$ represents the moment sequence $s$ and $\mu$ represents $t$, then their Hadamard
product measure `hadamardMeasure ν μ` represents the entrywise Hadamard product sequence
$(s_\alpha \cdot t_\alpha)$. -/
theorem isMvMomentMeasure_hadamardMeasure {s t : (Fin n →₀ ℕ) → ℝ}
    {ν μ : Measure (Fin n → ℝ)}
    (hν : ProbabilityTheory.IsMvMomentMeasure (mvRieszFunctional s) Set.univ ν)
    (hμ : ProbabilityTheory.IsMvMomentMeasure (mvRieszFunctional t) Set.univ μ) :
    ProbabilityTheory.IsMvMomentMeasure
      (mvRieszFunctional (fun α ↦ s α * t α)) Set.univ (hadamardMeasure ν μ) := by
  obtain ⟨_, _, hνfin, _, hνrep⟩ := (ProbabilityTheory.isMvMomentMeasure_iff _ Set.univ ν).mp hν
  obtain ⟨_, _, hμfin, _, hμrep⟩ := (ProbabilityTheory.isMvMomentMeasure_iff _ Set.univ μ).mp hμ
  have hprod_fin : IsFiniteMeasure (ν.prod μ) := inferInstance
  have hhad_fin : IsFiniteMeasure (hadamardMeasure ν μ) :=
    Measure.isFiniteMeasure_map (ν.prod μ) _
  let m : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ := fun p ↦ p.1 * p.2
  have hm_cont : Continuous m := continuous_fst.mul continuous_snd
  have hmon : ∀ α : Fin n →₀ ℕ,
      Integrable (fun z : Fin n → ℝ ↦ ∏ i : Fin n, z i ^ α i) (hadamardMeasure ν μ) ∧
        ∫ z : Fin n → ℝ, (∏ i : Fin n, z i ^ α i) ∂(hadamardMeasure ν μ) = s α * t α := by
    intro α
    let pα : MvPolynomial (Fin n) ℝ := ∏ i : Fin n, (MvPolynomial.X i) ^ α i
    have hev : (fun z : Fin n → ℝ ↦ MvPolynomial.eval z pα) =
        fun z : Fin n → ℝ ↦ ∏ i : Fin n, z i ^ α i := funext fun z ↦ by simp [pα]
    obtain ⟨hν_int, hν_eq⟩ := hνrep pα
    obtain ⟨hμ_int, hμ_eq⟩ := hμrep pα
    rw [hev] at hν_int hν_eq hμ_int hμ_eq
    have hν_val : ∫ x : Fin n → ℝ, (∏ i : Fin n, x i ^ α i) ∂ν = s α :=
      hν_eq.symm.trans (mvRieszFunctional_X_pow_prod s α)
    have hμ_val : ∫ y : Fin n → ℝ, (∏ i : Fin n, y i ^ α i) ∂μ = t α :=
      hμ_eq.symm.trans (mvRieszFunctional_X_pow_prod t α)
    have hcomp : (fun z : Fin n → ℝ ↦ ∏ i : Fin n, z i ^ α i) ∘ m =
        fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
          (∏ i : Fin n, p.1 i ^ α i) * (∏ i : Fin n, p.2 i ^ α i) := by
      funext p
      simp [m, mul_pow, Finset.prod_mul_distrib]
    have hprod_int : Integrable ((fun z : Fin n → ℝ ↦ ∏ i : Fin n, z i ^ α i) ∘ m) (ν.prod μ) := by
      rw [hcomp]
      exact hν_int.mul_prod hμ_int
    have hcont_mon : Continuous (fun z : Fin n → ℝ ↦ ∏ i : Fin n, z i ^ α i) := by fun_prop
    refine ⟨(integrable_map_measure hcont_mon.aestronglyMeasurable
      hm_cont.measurable.aemeasurable).mpr hprod_int, ?_⟩
    rw [hadamardMeasure_def, integral_map hm_cont.measurable.aemeasurable
      hcont_mon.aestronglyMeasurable]
    change ∫ p : (Fin n → ℝ) × (Fin n → ℝ),
        ((fun z : Fin n → ℝ ↦ ∏ i : Fin n, z i ^ α i) ∘ m) p ∂(ν.prod μ) = s α * t α
    rw [hcomp]
    dsimp only
    rw [integral_prod_mul (fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ α i)
      (fun y : Fin n → ℝ ↦ ∏ i : Fin n, y i ^ α i), hν_val, hμ_val]
  rw [ProbabilityTheory.isMvMomentMeasure_iff]
  refine ⟨inferInstance, inferInstance, hhad_fin, by simp, fun p ↦ ?_⟩
  have hsum : (fun z : Fin n → ℝ ↦ MvPolynomial.eval z p) =
      fun z : Fin n → ℝ ↦ ∑ α ∈ p.support, p.coeff α * ∏ i : Fin n, z i ^ α i :=
    funext fun z ↦ by rw [MvPolynomial.eval_eq']
  refine ⟨hsum ▸ integrable_finsetSum p.support fun α _ ↦ (hmon α).1.const_mul (p.coeff α), ?_⟩
  rw [hsum, integral_finsetSum p.support fun α _ ↦ (hmon α).1.const_mul (p.coeff α),
    mvRieszFunctional_def]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [integral_const_mul, (hmon α).2]

/-- The Hadamard product $(s_\alpha \cdot t_\alpha)$ of two $\mathbb{R}^n$-moment sequences is an
$\mathbb{R}^n$-moment sequence. -/
theorem isMvMomentSeq_mul {s t : (Fin n →₀ ℕ) → ℝ}
    (hs : IsMvMomentSeq Set.univ s) (ht : IsMvMomentSeq Set.univ t) :
    IsMvMomentSeq Set.univ (fun α ↦ s α * t α) := by
  obtain ⟨ν, hν⟩ := hs
  obtain ⟨μ, hμ⟩ := ht
  exact ⟨hadamardMeasure ν μ, isMvMomentMeasure_hadamardMeasure hν hμ⟩

/-- The Hadamard product of two Dirac measures is the Dirac measure at the coordinatewise product:
$\delta_x \odot \delta_y = \delta_{x \cdot y}$. -/
@[simp, grind =]
theorem hadamardMeasure_dirac (x y : Fin n → ℝ) :
    hadamardMeasure (Measure.dirac x) (Measure.dirac y) = Measure.dirac (x * y) := by
  have hm : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.1 * p.2) :=
    (continuous_fst.mul continuous_snd).measurable
  rw [hadamardMeasure_def, Measure.dirac_prod_dirac, Measure.map_dirac' hm (x, y)]

end DiagonalAndHadamard

end Papers.arxiv_2602_10926
