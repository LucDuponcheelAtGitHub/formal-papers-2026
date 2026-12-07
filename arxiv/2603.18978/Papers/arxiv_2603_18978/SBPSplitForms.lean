module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Hendrik Ranocha, "On
   Affordable High-Order Entropy-Conservative/Stable and Well-Balanced Methods for
   Nonconservative Hyperbolic Systems", arXiv:2603.18978 (v3), https://arxiv.org/abs/2603.18978v3.
   Original paper copyright (c) 2026 Marco Artiano, Hendrik Ranocha, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.Accuracy
public import PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor
public import Papers.arxiv_2603_18978.NonconservativeSystems

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multidimensional SBP Operators, Nonconservative Split Forms, and Volume Accuracy

Formalization of Sections 5.1 and 5.2 of Artiano–Ranocha (`arXiv:2603.18978v3`):
multidimensional summation-by-parts (SBP) operators, the four high-order SBP nonconservative
volume discretizations, scalar split-form equivalences for quadratic products, constant-`g`
vanishing properties, and design-order accuracy in the 1D directional vector-valued setting
without assuming the SBP property (the full `d`-dimensional accuracy theorems for Theorem 5.5
reside in `Papers.arxiv_2603_18978.SBPMultidimAccuracy`).

## Main declarations

* **Multidimensional SBP operators**: `IsMultidimSBPOperator`, `sbp_eq`, `exact_monomial`,
  `mulVec_one_eq_zero`, `row_sum_eq_zero`, `discrete_ibp`, `mono`,
  `isMultidimSBPOperator_of_isFSBPOperator_1d`, `isMultidimSBPOperator_of_isFSBPOperator_poly_1d`,
  `isMultidimSBPOperator_gll`, `isMultidimSBPOperator_trapezoidal`,
  `not_isMultidimSBPOperator_zero_trapezoidal`.
* **SBP nonconservative volume forms and split forms**: `sbpNCVolForm1`–`sbpNCVolForm4`,
  `sbpNCVolForm1_eq_strong`, `sbpNCVolForm1_const_g`, `sbpNCVolForm3_const_g`,
  `sbpNCVolForm4_const_g`, `sbpNCVolForm4_eq_linear_comb`, `discrete_nc_split_form1`–`3`,
  `split_form_fourth_form_arith`, `split_form_fourth_form_prod_arith`,
  `split_form_fourth_form_prodMean`, `split_form_fourth_form_linear_comb`,
  `split_form_fourth_form_two_thirds`.
* **Design-order volume accuracy (1D directional)**: `ncVolForm2_accuracy`, `ncVolForm3_accuracy`,
  `ncVolForm1_accuracy`, `ncVolForm4_accuracy`, `ncVolForm3_accuracy_scaledTrapezoidal_witness`.

## Source correspondence

* `5_sbp_cartesian.tex`:
  - Section 5.1 (Definition 5.1, Eq. (195), L10–23): `IsMultidimSBPOperator`, 1D bridge, GLL and
    trapezoidal witnesses.
  - Section 5.2 (Eqs. (198)–(201), L47–149): `sbpNCVolForm1`–`sbpNCVolForm4`,
    `discrete_nc_split_form1`–`3`, Lemma 5.3 (`split_form_fourth_form_*`), linear-combination and
    constant-`g` remarks.
  - Section 5.2.1 (Theorem 5.5, L191–207): `ncVolForm1_accuracy`–`4_accuracy` and
    `ncVolForm3_accuracy_scaledTrapezoidal_witness` (1D directional reduction); see
    `Papers.arxiv_2603_18978.SBPMultidimAccuracy` for the `d`-dimensional statements.

## Formalization Notes

Theorem 5.5 (`5_sbp_cartesian.tex:191-207`) is formalized both in the 1D directional vector-valued
setting matching the paper's proof reduction at line 195 (`ncVolForm1_accuracy`–`4_accuracy` here)
and in the full `d`-dimensional setting in `Papers.arxiv_2603_18978.SBPMultidimAccuracy`
(`multidim_ncVolForm1_accuracy`–`4_accuracy`).
-/

public section

namespace Papers.arxiv_2603_18978

open NumericalAnalysis.SummationByParts
open scoped ContDiff Matrix Topology

/-! ### 1. Multidimensional Summation-by-Parts Operators -/

section MultidimSBP

variable {d N Nb : ℕ}

/-- Predicate asserting that `(D, M, R, B, N_op)` is a `d`-dimensional nodal summation-by-parts
(SBP) operator of polynomial degree `p` on nodal coordinates `nodes : Fin N → Fin d → ℝ`:
(i) `M * D j + (D j)ᵀ * M = Rᵀ * B * N_op j * R` in every coordinate direction `j`, and
(ii) `D j` differentiates every multivariate monomial of total degree `≤ p` exactly at all nodes. -/
@[expose] def IsMultidimSBPOperator (p : ℕ) (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (R : Matrix (Fin Nb) (Fin N) ℝ)
    (B : Matrix (Fin Nb) (Fin Nb) ℝ) (N_op : Fin d → Matrix (Fin Nb) (Fin Nb) ℝ)
    (nodes : Fin N → Fin d → ℝ) : Prop :=
  (∀ j : Fin d, M * D j + (D j)ᵀ * M = Rᵀ * B * N_op j * R) ∧
    ∀ (j : Fin d) (α : Fin d → ℕ), (∑ l : Fin d, α l) ≤ p → ∀ i : Fin N,
      (D j *ᵥ fun k ↦ ∏ l : Fin d, (nodes k l) ^ (α l)) i =
        (α j : ℝ) * (nodes i j) ^ (α j - 1) * ∏ l ∈ Finset.univ.erase j, (nodes i l) ^ (α l)

theorem isMultidimSBPOperator_def (p : ℕ) (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (R : Matrix (Fin Nb) (Fin N) ℝ)
    (B : Matrix (Fin Nb) (Fin Nb) ℝ) (N_op : Fin d → Matrix (Fin Nb) (Fin Nb) ℝ)
    (nodes : Fin N → Fin d → ℝ) :
    IsMultidimSBPOperator p D M R B N_op nodes =
      ((∀ j : Fin d, M * D j + (D j)ᵀ * M = Rᵀ * B * N_op j * R) ∧
        ∀ (j : Fin d) (α : Fin d → ℕ), (∑ l : Fin d, α l) ≤ p → ∀ i : Fin N,
          (D j *ᵥ fun k ↦ ∏ l : Fin d, (nodes k l) ^ (α l)) i =
            (α j : ℝ) * (nodes i j) ^ (α j - 1) *
              ∏ l ∈ Finset.univ.erase j, (nodes i l) ^ (α l)) := rfl

@[simp, grind =]
theorem isMultidimSBPOperator_iff (p : ℕ) (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (R : Matrix (Fin Nb) (Fin N) ℝ)
    (B : Matrix (Fin Nb) (Fin Nb) ℝ) (N_op : Fin d → Matrix (Fin Nb) (Fin Nb) ℝ)
    (nodes : Fin N → Fin d → ℝ) :
    IsMultidimSBPOperator p D M R B N_op nodes ↔
      (∀ j : Fin d, M * D j + (D j)ᵀ * M = Rᵀ * B * N_op j * R) ∧
        ∀ (j : Fin d) (α : Fin d → ℕ), (∑ l : Fin d, α l) ≤ p → ∀ i : Fin N,
          (D j *ᵥ fun k ↦ ∏ l : Fin d, (nodes k l) ^ (α l)) i =
            (α j : ℝ) * (nodes i j) ^ (α j - 1) *
              ∏ l ∈ Finset.univ.erase j, (nodes i l) ^ (α l) := Iff.rfl

namespace IsMultidimSBPOperator

variable {p : ℕ} {D : Fin d → Matrix (Fin N) (Fin N) ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
  {R : Matrix (Fin Nb) (Fin N) ℝ} {B : Matrix (Fin Nb) (Fin Nb) ℝ}
  {N_op : Fin d → Matrix (Fin Nb) (Fin Nb) ℝ} {nodes : Fin N → Fin d → ℝ}

/-- The summation-by-parts matrix identity `M * D j + (D j)ᵀ * M = Rᵀ * B * N_op j * R`. -/
theorem sbp_eq (h : IsMultidimSBPOperator p D M R B N_op nodes) (j : Fin d) :
    M * D j + (D j)ᵀ * M = Rᵀ * B * N_op j * R := h.1 j

/-- Monomial differentiation exactness of `D j` up to total degree `p`. -/
theorem exact_monomial (h : IsMultidimSBPOperator p D M R B N_op nodes) (j : Fin d)
    {α : Fin d → ℕ} (hα : (∑ l : Fin d, α l) ≤ p) (i : Fin N) :
    (D j *ᵥ fun k ↦ ∏ l : Fin d, (nodes k l) ^ (α l)) i =
      (α j : ℝ) * (nodes i j) ^ (α j - 1) *
        ∏ l ∈ Finset.univ.erase j, (nodes i l) ^ (α l) := h.2 j α hα i

/-- Every directional derivative matrix annihilates the all-ones vector for any degree `p`. -/
theorem mulVec_one_eq_zero (h : IsMultidimSBPOperator p D M R B N_op nodes) (j : Fin d) :
    D j *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  ext i; simpa using h.exact_monomial j (α := fun _ ↦ 0) (by simp) i

/-- Every row sum of `D j` vanishes for a multidimensional SBP operator. -/
theorem row_sum_eq_zero (h : IsMultidimSBPOperator p D M R B N_op nodes) (j : Fin d)
    (i : Fin N) : ∑ k : Fin N, D j i k = 0 := by
  simpa [Matrix.mulVec, dotProduct] using congr_fun (h.mulVec_one_eq_zero j) i

/-- Discrete multidimensional integration by parts in direction `j`:
`uᵀ M D j v + uᵀ (D j)ᵀ M v = (R u)ᵀ B N_op j (R v)`. -/
theorem discrete_ibp (h : IsMultidimSBPOperator p D M R B N_op nodes) (j : Fin d)
    (u v : Fin N → ℝ) :
    u ⬝ᵥ (M *ᵥ (D j *ᵥ v)) + u ⬝ᵥ ((D j)ᵀ *ᵥ (M *ᵥ v)) =
      (R *ᵥ u) ⬝ᵥ (B *ᵥ (N_op j *ᵥ (R *ᵥ v))) := by
  calc
    u ⬝ᵥ (M *ᵥ (D j *ᵥ v)) + u ⬝ᵥ ((D j)ᵀ *ᵥ (M *ᵥ v))
      = u ⬝ᵥ ((M * D j + (D j)ᵀ * M) *ᵥ v) := by
          rw [Matrix.add_mulVec, dotProduct_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = u ⬝ᵥ ((Rᵀ * B * N_op j * R) *ᵥ v) := by rw [h.sbp_eq j]
    _ = (R *ᵥ u) ⬝ᵥ (B *ᵥ (N_op j *ᵥ (R *ᵥ v))) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Monotonicity of `IsMultidimSBPOperator` with respect to decreasing degree `p' ≤ p`. -/
theorem mono (h : IsMultidimSBPOperator p D M R B N_op nodes) {p' : ℕ} (hp : p' ≤ p) :
    IsMultidimSBPOperator p' D M R B N_op nodes :=
  ⟨h.1, fun j α hα ↦ h.2 j α (hα.trans hp)⟩

end IsMultidimSBPOperator

private lemma deriv_pow_nat (m : ℕ) (t : ℝ) :
    deriv (fun s : ℝ ↦ s ^ m) t = (m : ℝ) * t ^ (m - 1) := by cases m <;> simp

/-- Canonical 1D bridge: any diagonal-norm FSBP operator exact on monomials `t ^ m` (`m ≤ p`)
yields a `1`-dimensional `IsMultidimSBPOperator` with `M = diag(w)`, `R = boundaryRestriction N`,
`B = 1`, and `N_op 0 = boundaryMatrix`. -/
theorem isMultidimSBPOperator_of_isFSBPOperator_1d {p : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x w : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hFSBP : IsFSBPOperator F x w D) (hmon : ∀ m ≤ p, (fun t : ℝ ↦ t ^ m) ∈ F) :
    IsMultidimSBPOperator p (fun _ : Fin 1 ↦ D) (Matrix.diagonal w)
      (boundaryRestriction N) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (fun _ : Fin 1 ↦ boundaryMatrix) (fun i _ ↦ x i) := by
  refine ⟨fun _ ↦ ?_, fun j α hα i ↦ ?_⟩
  · dsimp only
    have hQT : (stiffnessMatrix w D)ᵀ = Dᵀ * Matrix.diagonal w := by
      rw [stiffnessMatrix_def, Matrix.transpose_mul, Matrix.diagonal_transpose]
    rw [Matrix.mul_one, ← sbpBoundaryOp_def, ← hFSBP.sbp_eq, hQT, stiffnessMatrix_def]
  · obtain rfl : j = 0 := Subsingleton.elim j 0
    have hexact := congr_fun (hFSBP.exact (hmon (α 0) (by simpa using hα))) i
    have herase : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
    simpa [nodalEval_def, nodalDeriv_apply, herase, deriv_pow_nat] using hexact

/-- Specialization of `isMultidimSBPOperator_of_isFSBPOperator_1d` to `polySubmodule p`. -/
theorem isMultidimSBPOperator_of_isFSBPOperator_poly_1d {p : ℕ}
    {x w : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hFSBP : IsFSBPOperator (polySubmodule p) x w D) :
    IsMultidimSBPOperator p (fun _ : Fin 1 ↦ D) (Matrix.diagonal w)
      (boundaryRestriction N) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (fun _ : Fin 1 ↦ boundaryMatrix) (fun i _ ↦ x i) :=
  isMultidimSBPOperator_of_isFSBPOperator_1d hFSBP fun m hm ↦
    (mem_polySubmodule_iff p _).mpr ⟨Polynomial.X ^ m, by simpa using hm, by ext t; simp⟩

/-- Arbitrary-order (`P ≥ 1`) GLL non-vacuity witness for `IsMultidimSBPOperator`. -/
theorem isMultidimSBPOperator_gll {P : ℕ} (hP : 1 ≤ P) :
    IsMultidimSBPOperator P (fun _ : Fin 1 ↦ gllDiffMatrix P)
      (Matrix.diagonal (NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P))
      (boundaryRestriction (P + 1)) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (fun _ : Fin 1 ↦ boundaryMatrix) (fun i _ ↦ gllRefNodes P i) :=
  isMultidimSBPOperator_of_isFSBPOperator_poly_1d (isFSBPOperator_gll hP)

/-- Degree-`1` trapezoidal non-vacuity witness for `IsMultidimSBPOperator` on `[0, 1]`. -/
theorem isMultidimSBPOperator_trapezoidal :
    IsMultidimSBPOperator 1 (fun _ : Fin 1 ↦ trapezoidalDiff)
      (Matrix.diagonal trapezoidalWeights) (boundaryRestriction 2)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ : Fin 1 ↦ boundaryMatrix)
      (fun i _ ↦ trapezoidalGrid i) := by
  refine isMultidimSBPOperator_of_isFSBPOperator_1d isFSBPOperator_trapezoidal fun m hm ↦ ?_
  interval_cases m
  · simpa using Submodule.subset_span (show (fun _ : ℝ ↦ (1 : ℝ)) ∈
      ({fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t} : Set (ℝ → ℝ)) by simp)
  · simpa using Submodule.subset_span (show (fun t : ℝ ↦ t) ∈
      ({fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t} : Set (ℝ → ℝ)) by simp)

/-- Non-tautology witness: replacing `trapezoidalDiff` by `0` fails `IsMultidimSBPOperator`. -/
theorem not_isMultidimSBPOperator_zero_trapezoidal :
    ¬ IsMultidimSBPOperator 1 (fun _ : Fin 1 ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ))
      (Matrix.diagonal trapezoidalWeights) (boundaryRestriction 2)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ : Fin 1 ↦ boundaryMatrix)
      (fun i _ ↦ trapezoidalGrid i) := by
  intro h
  have h00 := congr_fun (congr_fun (h.sbp_eq 0) 0) 0
  have hsbp : sbpBoundaryOp 2 0 0 = -1 := sbpBoundaryOp_apply_zero_zero (N := 2) le_rfl
  rw [Matrix.mul_one, ← sbpBoundaryOp_def] at h00
  simp [hsbp] at h00

end MultidimSBP

/-! ### 2. Nonconservative Volume Discretizations and Discrete Split Forms -/

section NonconservativeVolumeDiscretizations

variable {N n m : ℕ}

/-- First SBP nonconservative volume discretization at node `i`:
`∑ k, D i k • (H (u i) *ᵥ vecJump (g (u i)) (g (u k)))`. -/
@[expose]
def sbpNCVolForm1 (D : Matrix (Fin N) (Fin N) ℝ) (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin n → ℝ) (i : Fin N) : Fin n → ℝ :=
  ∑ k : Fin N, D i k • (H (u i) *ᵥ vecJump (g (u i)) (g (u k)))

theorem sbpNCVolForm1_def (D : Matrix (Fin N) (Fin N) ℝ)
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin n → ℝ) :
    sbpNCVolForm1 D H g u =
      fun i ↦ ∑ k : Fin N, D i k • (H (u i) *ᵥ vecJump (g (u i)) (g (u k))) := rfl

@[simp, grind =]
theorem sbpNCVolForm1_apply (D : Matrix (Fin N) (Fin N) ℝ)
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin n → ℝ) (i : Fin N) :
    sbpNCVolForm1 D H g u i =
      ∑ k : Fin N, D i k • (H (u i) *ᵥ vecJump (g (u i)) (g (u k))) := rfl

/-- Second SBP nonconservative volume discretization at node `i`:
`∑ k, (2 * D i k) • (H (u i) *ᵥ gVol (u i) (u k))`. -/
@[expose]
def sbpNCVolForm2 (D : Matrix (Fin N) (Fin N) ℝ) (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (gVol : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin n → ℝ) (i : Fin N) :
    Fin n → ℝ :=
  ∑ k : Fin N, (2 * D i k) • (H (u i) *ᵥ gVol (u i) (u k))

theorem sbpNCVolForm2_def (D : Matrix (Fin N) (Fin N) ℝ)
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (gVol : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin n → ℝ) :
    sbpNCVolForm2 D H gVol u =
      fun i ↦ ∑ k : Fin N, (2 * D i k) • (H (u i) *ᵥ gVol (u i) (u k)) := rfl

@[simp, grind =]
theorem sbpNCVolForm2_apply (D : Matrix (Fin N) (Fin N) ℝ)
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (gVol : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin n → ℝ) (i : Fin N) :
    sbpNCVolForm2 D H gVol u i =
      ∑ k : Fin N, (2 * D i k) • (H (u i) *ᵥ gVol (u i) (u k)) := rfl

/-- Third SBP nonconservative volume discretization at node `i`:
`∑ k, D i k • (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k)))`. -/
@[expose] def sbpNCVolForm3 (D : Matrix (Fin N) (Fin N) ℝ)
    (HVol : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin n → ℝ) (i : Fin N) : Fin n → ℝ :=
  ∑ k : Fin N, D i k • (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k)))

theorem sbpNCVolForm3_def (D : Matrix (Fin N) (Fin N) ℝ)
    (HVol : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin n → ℝ) :
    sbpNCVolForm3 D HVol g u =
      fun i ↦ ∑ k : Fin N, D i k • (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k))) := rfl

@[simp, grind =]
theorem sbpNCVolForm3_apply (D : Matrix (Fin N) (Fin N) ℝ)
    (HVol : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin n → ℝ) (i : Fin N) :
    sbpNCVolForm3 D HVol g u i =
      ∑ k : Fin N, D i k • (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k))) := rfl

/-- Fourth SBP nonconservative volume discretization at node `i`:
`∑ k, (2 * D i k) • (HgVol (u i) (u k) - HVol (u i) (u k) *ᵥ g (u i))`. -/
@[expose] def sbpNCVolForm4 (D : Matrix (Fin N) (Fin N) ℝ)
    (HgVol : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HVol : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin n → ℝ) (i : Fin N) : Fin n → ℝ :=
  ∑ k : Fin N, (2 * D i k) • (HgVol (u i) (u k) - HVol (u i) (u k) *ᵥ g (u i))

theorem sbpNCVolForm4_def (D : Matrix (Fin N) (Fin N) ℝ)
    (HgVol : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HVol : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin n → ℝ) :
    sbpNCVolForm4 D HgVol HVol g u = fun i ↦
      ∑ k : Fin N, (2 * D i k) • (HgVol (u i) (u k) - HVol (u i) (u k) *ᵥ g (u i)) := rfl

@[simp, grind =]
theorem sbpNCVolForm4_apply (D : Matrix (Fin N) (Fin N) ℝ)
    (HgVol : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HVol : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin n → ℝ) (i : Fin N) :
    sbpNCVolForm4 D HgVol HVol g u i =
      ∑ k : Fin N, (2 * D i k) • (HgVol (u i) (u k) - HVol (u i) (u k) *ᵥ g (u i)) := rfl

/-- When the rows of `D` sum to zero, the `- g (u i)` shift in `sbpNCVolForm1` cancels and the
first volume discretization coincides with the strong form `H (u i) *ᵥ (D g)_i`. -/
theorem sbpNCVolForm1_eq_strong {D : Matrix (Fin N) (Fin N) ℝ}
    (hD : ∀ i : Fin N, ∑ k : Fin N, D i k = 0)
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin n → ℝ) (i : Fin N) :
    sbpNCVolForm1 D H g u i = H (u i) *ᵥ (fun r : Fin m ↦ (D *ᵥ fun k ↦ g (u k) r) i) := by
  ext c
  simp only [sbpNCVolForm1_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, vecJump_apply, Pi.sub_apply]
  conv_lhs => arg 2; ext k; rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrow : ∑ k : Fin N, D i k * (H (u i) c j * (g (u k) j - g (u i) j)) =
      H (u i) c j * (∑ k : Fin N, D i k * g (u k) j) -
        (H (u i) c j * g (u i) j) * (∑ k : Fin N, D i k) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrow, hD i, mul_zero, sub_zero]

/-- Constant-`g` vanishing of `sbpNCVolForm1` (without requiring vanishing row sums of `D`). -/
theorem sbpNCVolForm1_const_g (D : Matrix (Fin N) (Fin N) ℝ)
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {g₀ : Fin m → ℝ} (hg : ∀ v, g v = g₀) (u : Fin N → Fin n → ℝ) (i : Fin N) :
    sbpNCVolForm1 D H g u i = 0 := by simp [sbpNCVolForm1_apply, vecJump_apply, hg]

/-- Constant-`g` vanishing of `sbpNCVolForm3` (without requiring vanishing row sums of `D`). -/
theorem sbpNCVolForm3_const_g (D : Matrix (Fin N) (Fin N) ℝ)
    (HVol : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    {g : (Fin n → ℝ) → (Fin m → ℝ)} {g₀ : Fin m → ℝ} (hg : ∀ v, g v = g₀)
    (u : Fin N → Fin n → ℝ) (i : Fin N) :
    sbpNCVolForm3 D HVol g u i = 0 := by simp [sbpNCVolForm3_apply, vecJump_apply, hg]

/-- Constant-`g` vanishing of `sbpNCVolForm4` under `HgVol v w = HVol v w *ᵥ g₀`. -/
theorem sbpNCVolForm4_const_g (D : Matrix (Fin N) (Fin N) ℝ)
    {HgVol : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HVol : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {g : (Fin n → ℝ) → (Fin m → ℝ)} {g₀ : Fin m → ℝ} (hg : ∀ v, g v = g₀)
    (hcompat : ∀ v w, HgVol v w = HVol v w *ᵥ g₀) (u : Fin N → Fin n → ℝ) (i : Fin N) :
    sbpNCVolForm4 D HgVol HVol g u i = 0 := by simp [sbpNCVolForm4_apply, hg, hcompat]

/-- Vector-matrix affine linear-combination equivalence: choosing `HVol = arithmeticMeanFlux H` and
`HgVol v w = α • (HVol v w *ᵥ vecMean (g v) (g w)) + (1 - α) • ((2⁻¹ : ℝ) •
(H v *ᵥ g w + H w *ᵥ g v))` in `sbpNCVolForm4` equals `α • sbpNCVolForm3 + (1 - α) • sbpNCVolForm1`
for every `α : ℝ`. -/
theorem sbpNCVolForm4_eq_linear_comb (D : Matrix (Fin N) (Fin N) ℝ) (α : ℝ)
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin n → ℝ) (i : Fin N) :
    sbpNCVolForm4 D
        (fun v w ↦ α • (arithmeticMeanFlux H v w *ᵥ vecMean (g v) (g w)) +
          (1 - α) • ((2⁻¹ : ℝ) • (H v *ᵥ g w + H w *ᵥ g v)))
        (arithmeticMeanFlux H) g u i =
      α • sbpNCVolForm3 D (arithmeticMeanFlux H) g u i +
        (1 - α) • sbpNCVolForm1 D H g u i := by
  ext c
  simp only [sbpNCVolForm4_apply, sbpNCVolForm3_apply, sbpNCVolForm1_apply, Finset.sum_apply,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, arithmeticMeanFlux_apply,
    vecMean_apply, vecJump_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
    Matrix.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [mul_add, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-! #### Scalar Discrete Nonconservative Split-Form Identities -/

/-- Scalar discrete strong-form identity for the first nonconservative volume discretization. -/
theorem discrete_nc_split_form1 {D : Matrix (Fin N) (Fin N) ℝ}
    (hD : ∀ i : Fin N, ∑ k : Fin N, D i k = 0) (h g : Fin N → ℝ) (i : Fin N) :
    ∑ k : Fin N, D i k * (h i * scalarJump (g i) (g k)) = ((Matrix.diagonal h * D) *ᵥ g) i := by
  have h1 : ∑ k : Fin N, D i k * (h i * scalarJump (g i) (g k)) =
      h i * (∑ k : Fin N, D i k * g k) - (h i * g i) * (∑ k : Fin N, D i k) := by
    simp only [scalarJump_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, hD i, mul_zero, sub_zero, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]; rfl

/-- Scalar discrete strong-form identity for the second volume discretization with `{{g}}`. -/
theorem discrete_nc_split_form2 {D : Matrix (Fin N) (Fin N) ℝ}
    (hD : ∀ i : Fin N, ∑ k : Fin N, D i k = 0) (h g : Fin N → ℝ) (i : Fin N) :
    ∑ k : Fin N, 2 * D i k * (h i * scalarMean (g i) (g k)) =
      ((Matrix.diagonal h * D) *ᵥ g) i := by
  have h1 : ∑ k : Fin N, 2 * D i k * (h i * scalarMean (g i) (g k)) =
      h i * (∑ k : Fin N, D i k * g k) + (h i * g i) * (∑ k : Fin N, D i k) := by
    simp only [scalarMean_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, hD i, mul_zero, add_zero, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]; rfl

/-- Scalar discrete split-form identity for the third volume discretization with `{{h}}`:
`∑ k, D i k * ({{h}}_{i,k} * ⟦g⟧_{i,k}) = (1 / 2) * (D(Hg) + H D g - G D h)_i`. -/
theorem discrete_nc_split_form3 {D : Matrix (Fin N) (Fin N) ℝ}
    (hD : ∀ i : Fin N, ∑ k : Fin N, D i k = 0) (h g : Fin N → ℝ) (i : Fin N) :
    ∑ k : Fin N, D i k * (scalarMean (h i) (h k) * scalarJump (g i) (g k)) =
      (1 / 2 : ℝ) * (D *ᵥ (Matrix.diagonal h *ᵥ g) +
        Matrix.diagonal h *ᵥ (D *ᵥ g) - Matrix.diagonal g *ᵥ (D *ᵥ h)) i := by
  have h1 : ∑ k : Fin N, D i k * (scalarMean (h i) (h k) * scalarJump (g i) (g k)) =
      (1 / 2 : ℝ) * ((∑ k : Fin N, D i k * (h k * g k)) +
        h i * (∑ k : Fin N, D i k * g k) - g i * (∑ k : Fin N, D i k * h k)) -
        (1 / 2 : ℝ) * (h i * g i) * (∑ k : Fin N, D i k) := by
    simp only [scalarMean_apply, scalarJump_apply, Finset.mul_sum, mul_add, mul_sub,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, hD i, mul_zero, sub_zero, show Matrix.diagonal h *ᵥ g = fun k ↦ h k * g k from
    funext (Matrix.mulVec_diagonal h g)]
  simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct]

/-- Scalar discrete product-rule identity for the fourth volume discretization with
`(hg)^vol = {{hg}}` and `h^vol = {{h}}` (pointwise cancellation without zero row sums):
`∑ k, (2 D_{i,k} {{hg}}_{i,k} - 2 D_{i,k} {{h}}_{i,k} g_i) = (D(Hg) - G D h)_i`. -/
theorem split_form_fourth_form_arith (D : Matrix (Fin N) (Fin N) ℝ) (h g : Fin N → ℝ) (i : Fin N) :
    ∑ k : Fin N, (2 * D i k * scalarMean (h i * g i) (h k * g k) -
        2 * D i k * scalarMean (h i) (h k) * g i) =
      (D *ᵥ (Matrix.diagonal h *ᵥ g) - Matrix.diagonal g *ᵥ (D *ᵥ h)) i := by
  rw [show Matrix.diagonal h *ᵥ g = fun k ↦ h k * g k from funext (Matrix.mulVec_diagonal h g)]
  simp only [Pi.sub_apply, Matrix.mulVec_diagonal]
  simp only [scalarMean_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Scalar discrete split-form identity for the fourth volume discretization with
`(hg)^vol = {{h}} {{g}}` and `h^vol = {{h}}`. -/
theorem split_form_fourth_form_prod_arith {D : Matrix (Fin N) (Fin N) ℝ}
    (hD : ∀ i : Fin N, ∑ k : Fin N, D i k = 0) (h g : Fin N → ℝ) (i : Fin N) :
    ∑ k : Fin N, (2 * D i k * (scalarMean (h i) (h k) * scalarMean (g i) (g k)) -
        2 * D i k * scalarMean (h i) (h k) * g i) =
      (1 / 2 : ℝ) * (D *ᵥ (Matrix.diagonal h *ᵥ g) +
        Matrix.diagonal h *ᵥ (D *ᵥ g) - Matrix.diagonal g *ᵥ (D *ᵥ h)) i := by
  rw [← discrete_nc_split_form3 hD h g i]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [scalarMean_apply, scalarJump_apply]; ring

/-- Scalar discrete strong-form identity for the fourth volume discretization with
`(hg)^vol = ((h · g))` and `h^vol = {{h}}`. -/
theorem split_form_fourth_form_prodMean {D : Matrix (Fin N) (Fin N) ℝ}
    (hD : ∀ i : Fin N, ∑ k : Fin N, D i k = 0) (h g : Fin N → ℝ) (i : Fin N) :
    ∑ k : Fin N, (2 * D i k * scalarProdMean (h i) (h k) (g i) (g k) -
        2 * D i k * scalarMean (h i) (h k) * g i) = (Matrix.diagonal h *ᵥ (D *ᵥ g)) i := by
  have h1 := discrete_nc_split_form1 hD h g i
  rw [← Matrix.mulVec_mulVec] at h1; rw [← h1]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [scalarProdMean_apply, scalarMean_apply, scalarJump_apply]; ring

/-- Pointwise affine linear-combination equivalence for every `α : ℝ`: taking
`(hg)^vol = α {{h}}{{g}} + (1 - α) ((h · g))` and `h^vol = {{h}}` in the fourth form equals
`α` times the third form (with `{{h}}`) plus `(1 - α)` times the first form. -/
theorem split_form_fourth_form_linear_comb (D : Matrix (Fin N) (Fin N) ℝ)
    (α : ℝ) (h g : Fin N → ℝ) (i : Fin N) :
    ∑ k : Fin N, (2 * D i k *
          (α * (scalarMean (h i) (h k) * scalarMean (g i) (g k)) +
            (1 - α) * scalarProdMean (h i) (h k) (g i) (g k)) -
        2 * D i k * scalarMean (h i) (h k) * g i) =
      α * (∑ k : Fin N, D i k * (scalarMean (h i) (h k) * scalarJump (g i) (g k))) +
        (1 - α) * (∑ k : Fin N, D i k * (h i * scalarJump (g i) (g k))) := by
  simp only [scalarMean_apply, scalarProdMean_apply, scalarJump_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Specialization of `split_form_fourth_form_linear_comb` at `α = 2 / 3`. -/
theorem split_form_fourth_form_two_thirds (D : Matrix (Fin N) (Fin N) ℝ)
    (h g : Fin N → ℝ) (i : Fin N) :
    ∑ k : Fin N, (2 * D i k *
          ((2 / 3 : ℝ) * (scalarMean (h i) (h k) * scalarMean (g i) (g k)) +
            (1 / 3 : ℝ) * scalarProdMean (h i) (h k) (g i) (g k)) -
        2 * D i k * scalarMean (h i) (h k) * g i) =
      (2 / 3 : ℝ) * (∑ k : Fin N, D i k * (scalarMean (h i) (h k) * scalarJump (g i) (g k))) +
        (1 / 3 : ℝ) * (∑ k : Fin N, D i k * (h i * scalarJump (g i) (g k))) := by
  have h13 : (1 : ℝ) - 2 / 3 = 1 / 3 := by norm_num
  simpa only [h13] using split_form_fourth_form_linear_comb D (2 / 3 : ℝ) h g i

end NonconservativeVolumeDiscretizations

/-! ### 3. Order of Accuracy for Nonconservative Volume Terms -/

section NonconservativeVolumeAccuracy

private lemma differentiableAt_of_contDiff_succ {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℕ} {f : E → F}
    (hf : ContDiff ℝ (p + 1) f) (x : E) : DifferentiableAt ℝ f x :=
  (hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le p))).differentiable one_ne_zero x

private lemma iteratedDeriv_snd_eq_iteratedFDeriv {F : ℝ × ℝ → ℝ} {p : ℕ}
    (hF : ContDiff ℝ (p + 1) F) (j : ℕ) (hj : j ≤ p + 1) (y z : ℝ) :
    iteratedDeriv j (fun ξ ↦ F (y, ξ)) z =
      iteratedFDeriv ℝ j F (y, z) (fun _ ↦ ((0 : ℝ), (1 : ℝ))) := by
  have hcomp : (fun ξ : ℝ ↦ F (y, ξ)) =
      (fun q : ℝ × ℝ ↦ F ((y, (0 : ℝ)) + q)) ∘ ContinuousLinearMap.inr ℝ ℝ ℝ := by ext ξ; simp
  have hshift : ContDiff ℝ (p + 1) (fun q : ℝ × ℝ ↦ F ((y, (0 : ℝ)) + q)) :=
    hF.comp (contDiff_const.add contDiff_id)
  rw [hcomp, iteratedDeriv_eq_iteratedFDeriv,
    (ContinuousLinearMap.inr ℝ ℝ ℝ).iteratedFDeriv_comp_right hshift z (by exact_mod_cast hj),
    iteratedFDeriv_comp_add_left j ((y, (0 : ℝ)) : ℝ × ℝ) (ContinuousLinearMap.inr ℝ ℝ ℝ z)]
  simp

private lemma exists_uniform_bound_iteratedDeriv_snd {F : ℝ × ℝ → ℝ} {p : ℕ} {a b : ℝ}
    (hF : ContDiff ℝ (p + 1) F) :
    ∃ B : ℕ → ℝ, (∀ j ≤ p + 1, 0 ≤ B j) ∧
      ∀ j ≤ p + 1, ∀ y ∈ Set.Icc a b, ∀ z ∈ Set.Icc a b,
        |iteratedDeriv j (fun ξ ↦ F (y, ξ)) z| ≤ B j := by
  have hbound : ∀ j : ℕ, ∃ M ≥ 0, j ≤ p + 1 →
      ∀ y ∈ Set.Icc a b, ∀ z ∈ Set.Icc a b, |iteratedDeriv j (fun ξ ↦ F (y, ξ)) z| ≤ M := by
    intro j
    by_cases hj : j ≤ p + 1
    · have hcont : Continuous
          (fun q : ℝ × ℝ ↦ iteratedFDeriv ℝ j F q (fun _ ↦ ((0 : ℝ), (1 : ℝ)))) :=
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ ℝ × ℝ) ℝ
          (fun _ ↦ ((0 : ℝ), (1 : ℝ)))).continuous).comp
          (hF.continuous_iteratedFDeriv (by exact_mod_cast hj))
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (s := Set.Icc a b ×ˢ Set.Icc a b) hcont.continuousOn
      refine ⟨max M 0, le_max_right _ _, fun _ y hy z hz ↦ ?_⟩
      rw [iteratedDeriv_snd_eq_iteratedFDeriv hF j hj y z]
      have hnorm : |iteratedFDeriv ℝ j F (y, z) (fun _ ↦ ((0 : ℝ), (1 : ℝ)))| ≤ M := by
        simpa [Real.norm_eq_abs] using hM (y, z) ⟨hy, hz⟩
      exact hnorm.trans (le_max_left _ _)
    · exact ⟨0, le_rfl, fun h ↦ absurd h hj⟩
  choose B hB0 hB using hbound
  exact ⟨B, fun j _ ↦ hB0 j, fun j hj ↦ hB j hj⟩

/-- Uniform componentwise accuracy engine for any two-point volume operator whose `c`-th component
equals `∑ k, D_{i,k} F_c(x_i, x_k)` with `∂₂ F_c(x_i, x_i) = target_c(x_i)`. -/
private lemma twoPoint_vec_accuracy {ι : Type*} {l : Filter ι} {r p : ℕ} {a b : ℝ}
    {N : ι → ℕ} {xL xR h : ι → ℝ} {x : ∀ n, Fin (N n) → ℝ}
    {D : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ}
    (hgeom : ∀ᶠ n in l, IsClosedGrid (xL n) (xR n) (x n) ∧
      xL n ∈ Set.Icc a b ∧ xR n ∈ Set.Icc a b ∧ xR n - xL n ≤ h n)
    (hNB : IsNormBoundedFamily l N D h) (hord : HasDesignOrder l N x D h p)
    (Fc : Fin r → ℝ × ℝ → ℝ) (hFc : ∀ c, ContDiff ℝ (p + 1) (Fc c))
    (vol target : ∀ n, Fin (N n) → Fin r → ℝ)
    (hsum : ∀ n i c, vol n i c = ∑ k : Fin (N n), D n i k * Fc c (x n i, x n k))
    (hderiv : ∀ n i c, x n i ∈ Set.Icc a b →
      HasDerivAt (fun ξ ↦ Fc c (x n i, ξ)) (target n i c) (x n i)) :
    ∃ C ≥ 0, ∀ᶠ n in l, ∀ (i : Fin (N n)) (c : Fin r),
      |vol n i c - target n i c| ≤ C * |h n| ^ p := by
  have hmon := (hasDesignOrder_iff_monomial hgeom hNB).mp hord
  have hcomp : ∀ c : Fin r, ∃ Cc ≥ 0, ∀ᶠ n in l, ∀ i : Fin (N n),
      |vol n i c - target n i c| ≤ Cc * |h n| ^ p := fun c ↦ by
    obtain ⟨B, hB0, hB⟩ := exists_uniform_bound_iteratedDeriv_snd (a := a) (b := b) (hFc c)
    obtain ⟨Cc, hCc0, hev⟩ := uniform_truncation_bound_of_monomial hgeom hNB hmon B hB0
    refine ⟨Cc, hCc0, (hev.and hgeom).mono fun n ⟨hn, hG, hxL, hxR, _⟩ i ↦ ?_⟩
    have hsub : Set.Icc (xL n) (xR n) ⊆ Set.Icc a b := Set.Icc_subset_Icc hxL.1 hxR.2
    have hxi_ab : x n i ∈ Set.Icc a b := hsub (hG.mem_Icc i)
    rw [hsum n i c, ← (hderiv n i c hxi_ab).deriv]
    simpa only [Matrix.mulVec, dotProduct, nodalEval_apply] using hn (fun ξ ↦ Fc c (x n i, ξ))
      (fun _ _ ↦ ((hFc c).comp (contDiff_const.prodMk contDiff_id)).contDiffAt)
      (fun j hj ↦ hB j (Nat.le_succ_of_le hj) (x n i) hxi_ab (xL n) hxL)
      (fun y hy ↦ hB (p + 1) le_rfl (x n i) hxi_ab y (hsub hy)) i
  choose Cc hCc0 hCc_ev using hcomp
  refine ⟨∑ c : Fin r, Cc c, Finset.sum_nonneg fun c _ ↦ hCc0 c,
    (Filter.eventually_all.mpr hCc_ev).mono fun n hn i c ↦ (hn c i).trans
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun c' _ ↦ hCc0 c') (Finset.mem_univ c))
        (pow_nonneg (abs_nonneg _) _))⟩

section FormsAccuracy

variable {ι : Type*} {l : Filter ι} {r m p : ℕ} {a b : ℝ} {N : ι → ℕ} {xL xR h : ι → ℝ}
  {x : ∀ n, Fin (N n) → ℝ} {D : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ}

/-- Order-`p` accuracy of `sbpNCVolForm2` for any norm-bounded design-order-`p` derivative family
(without assuming the SBP property). -/
theorem ncVolForm2_accuracy {Ω : Set (Fin r → ℝ)}
    {H : (Fin r → ℝ) → Matrix (Fin r) (Fin m) ℝ} {g : (Fin r → ℝ) → (Fin m → ℝ)}
    {gVol : (Fin r → ℝ) → (Fin r → ℝ) → (Fin m → ℝ)} {u : ℝ → Fin r → ℝ}
    (hgeom : ∀ᶠ n in l, IsClosedGrid (xL n) (xR n) (x n) ∧
      xL n ∈ Set.Icc a b ∧ xR n ∈ Set.Icc a b ∧ xR n - xL n ≤ h n)
    (hNB : IsNormBoundedFamily l N D h) (hord : HasDesignOrder l N x D h p)
    (hu : ContDiff ℝ (p + 1) u) (hH : ∀ c j, ContDiff ℝ (p + 1) (fun v ↦ H v c j))
    (hΩ : ∀ y ∈ Set.Icc a b, Ω ∈ 𝓝 (u y)) (hcons : IsConsistentFlux Ω g gVol)
    (hsym : IsSymmetricFlux Ω gVol) (hgVol : ContDiff ℝ (p + 1) (Function.uncurry gVol)) :
    ∃ C ≥ 0, ∀ᶠ n in l, ∀ (i : Fin (N n)) (c : Fin r),
      |sbpNCVolForm2 (D n) H gVol (u ∘ x n) i c -
        (H (u (x n i)) *ᵥ deriv (g ∘ u) (x n i)) c| ≤ C * |h n| ^ p := by
  have hpair := (hu.comp contDiff_fst).prodMk (hu.comp contDiff_snd)
  refine twoPoint_vec_accuracy hgeom hNB hord
    (fun c q ↦ ∑ j : Fin m, H (u q.1) c j * (2 * gVol (u q.1) (u q.2) j))
    (fun c ↦ ContDiff.sum fun j _ ↦ ((hH c j).comp (hu.comp contDiff_fst)).mul
      (contDiff_const.mul (contDiff_pi.mp (hgVol.comp hpair) j)))
    (fun n i c ↦ sbpNCVolForm2 (D n) H gVol (u ∘ x n) i c)
    (fun n i c ↦ (H (u (x n i)) *ᵥ deriv (g ∘ u) (x n i)) c) (fun n i c ↦ ?_) (fun n i c hxi ↦ ?_)
  · simp only [sbpNCVolForm2_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · have hdu := differentiableAt_of_contDiff_succ hu (x n i)
    have hdgVol := differentiableAt_of_contDiff_succ hgVol (u (x n i), u (x n i))
    have hgu : HasDerivAt (g ∘ u) (fderiv ℝ g (u (x n i)) (deriv u (x n i))) (x n i) :=
      hasDerivAt_flux_comp_of_isConsistent_isSymmetric
        hdu.hasDerivAt (hΩ _ hxi) hcons hsym hdgVol.hasFDerivAt
    simpa only [Matrix.mulVec, dotProduct] using HasDerivAt.fun_sum fun j _ ↦ by
      have hg_j : HasDerivAt (fun ξ ↦ 2 * gVol (u (x n i)) (u ξ) j)
          (deriv (g ∘ u) (x n i) j) (x n i) := by
        rw [hgu.deriv]
        simpa only [Pi.smul_apply, smul_eq_mul] using hasDerivAt_pi.mp
          (hasDerivAt_two_smul_flux_right_of_isConsistent_isSymmetric
            hdu.hasDerivAt (hΩ _ hxi) hcons hsym hdgVol.hasFDerivAt) j
      exact hg_j.const_mul (H (u (x n i)) c j)

/-- Order-`p` accuracy of `sbpNCVolForm3` for any norm-bounded design-order-`p` derivative family
(without assuming the SBP property or symmetry of `HVol`). -/
theorem ncVolForm3_accuracy {Ω : Set (Fin r → ℝ)}
    {H : (Fin r → ℝ) → Matrix (Fin r) (Fin m) ℝ}
    {HVol : (Fin r → ℝ) → (Fin r → ℝ) → Matrix (Fin r) (Fin m) ℝ}
    {g : (Fin r → ℝ) → (Fin m → ℝ)} {u : ℝ → Fin r → ℝ}
    (hgeom : ∀ᶠ n in l, IsClosedGrid (xL n) (xR n) (x n) ∧
      xL n ∈ Set.Icc a b ∧ xR n ∈ Set.Icc a b ∧ xR n - xL n ≤ h n)
    (hNB : IsNormBoundedFamily l N D h) (hord : HasDesignOrder l N x D h p)
    (hu : ContDiff ℝ (p + 1) u) (hg : ContDiff ℝ (p + 1) g)
    (hΩ : ∀ y ∈ Set.Icc a b, u y ∈ Ω) (hcons : IsConsistentFlux Ω H HVol)
    (hHVol : ∀ c j, ContDiff ℝ (p + 1) (fun q : (Fin r → ℝ) × (Fin r → ℝ) ↦ HVol q.1 q.2 c j)) :
    ∃ C ≥ 0, ∀ᶠ n in l, ∀ (i : Fin (N n)) (c : Fin r),
      |sbpNCVolForm3 (D n) HVol g (u ∘ x n) i c -
        (H (u (x n i)) *ᵥ deriv (g ∘ u) (x n i)) c| ≤ C * |h n| ^ p := by
  have hpair := (hu.comp contDiff_fst).prodMk (hu.comp contDiff_snd)
  refine twoPoint_vec_accuracy hgeom hNB hord
    (fun c q ↦ ∑ j : Fin m, HVol (u q.1) (u q.2) c j * (g (u q.2) j - g (u q.1) j))
    (fun c ↦ ContDiff.sum fun j _ ↦ ((hHVol c j).comp hpair).mul
      ((contDiff_pi.mp (hg.comp (hu.comp contDiff_snd)) j).sub
        (contDiff_pi.mp (hg.comp (hu.comp contDiff_fst)) j)))
    (fun n i c ↦ sbpNCVolForm3 (D n) HVol g (u ∘ x n) i c)
    (fun n i c ↦ (H (u (x n i)) *ᵥ deriv (g ∘ u) (x n i)) c) (fun n i c ↦ ?_) (fun n i c hxi ↦ ?_)
  · simp only [sbpNCVolForm3_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply, Matrix.mulVec, dotProduct, vecJump_apply, Pi.sub_apply]
  · have hgu_diff := differentiableAt_of_contDiff_succ (hg.comp hu) (x n i)
    simpa only [Matrix.mulVec, dotProduct] using HasDerivAt.fun_sum fun j _ ↦ by
      have hH_diff := differentiableAt_of_contDiff_succ
        ((hHVol c j).comp (contDiff_const (c := u (x n i)) |>.prodMk hu)) (x n i)
      have hg_j : HasDerivAt (fun ξ ↦ g (u ξ) j - g (u (x n i)) j)
          (deriv (g ∘ u) (x n i) j) (x n i) := by
        simpa using (hasDerivAt_pi.mp hgu_diff.hasDerivAt j).sub_const (g (u (x n i)) j)
      have hcons_cj : HVol (u (x n i)) (u (x n i)) c j = H (u (x n i)) c j :=
        congr_fun (congr_fun (hcons.apply (hΩ _ hxi)) c) j
      simpa [hcons_cj] using hH_diff.hasDerivAt.fun_mul hg_j

/-- Order-`p` accuracy of `sbpNCVolForm1`, as the `HVol v _ = H v` special case of
`ncVolForm3_accuracy`. -/
theorem ncVolForm1_accuracy {H : (Fin r → ℝ) → Matrix (Fin r) (Fin m) ℝ}
    {g : (Fin r → ℝ) → (Fin m → ℝ)} {u : ℝ → Fin r → ℝ}
    (hgeom : ∀ᶠ n in l, IsClosedGrid (xL n) (xR n) (x n) ∧
      xL n ∈ Set.Icc a b ∧ xR n ∈ Set.Icc a b ∧ xR n - xL n ≤ h n)
    (hNB : IsNormBoundedFamily l N D h) (hord : HasDesignOrder l N x D h p)
    (hu : ContDiff ℝ (p + 1) u) (hg : ContDiff ℝ (p + 1) g)
    (hH : ∀ c j, ContDiff ℝ (p + 1) (fun v ↦ H v c j)) :
    ∃ C ≥ 0, ∀ᶠ n in l, ∀ (i : Fin (N n)) (c : Fin r),
      |sbpNCVolForm1 (D n) H g (u ∘ x n) i c -
        (H (u (x n i)) *ᵥ deriv (g ∘ u) (x n i)) c| ≤ C * |h n| ^ p :=
  ncVolForm3_accuracy (Ω := Set.univ) (HVol := fun v _ ↦ H v) hgeom hNB hord hu hg
    (fun _ _ ↦ trivial) (fun _ _ ↦ rfl) (fun c j ↦ (hH c j).comp contDiff_fst)

/-- Order-`p` accuracy of `sbpNCVolForm4` for any norm-bounded design-order-`p` derivative family
(without assuming the SBP property). -/
theorem ncVolForm4_accuracy {Ω : Set (Fin r → ℝ)}
    {H : (Fin r → ℝ) → Matrix (Fin r) (Fin m) ℝ}
    {HgVol : (Fin r → ℝ) → (Fin r → ℝ) → (Fin r → ℝ)}
    {HVol : (Fin r → ℝ) → (Fin r → ℝ) → Matrix (Fin r) (Fin m) ℝ}
    {g : (Fin r → ℝ) → (Fin m → ℝ)} {u : ℝ → Fin r → ℝ}
    (hgeom : ∀ᶠ n in l, IsClosedGrid (xL n) (xR n) (x n) ∧
      xL n ∈ Set.Icc a b ∧ xR n ∈ Set.Icc a b ∧ xR n - xL n ≤ h n)
    (hNB : IsNormBoundedFamily l N D h) (hord : HasDesignOrder l N x D h p)
    (hu : ContDiff ℝ (p + 1) u) (hg : ContDiff ℝ (p + 1) g)
    (hΩ : ∀ y ∈ Set.Icc a b, Ω ∈ 𝓝 (u y))
    (hcons_Hg : IsConsistentFlux Ω (fun v ↦ H v *ᵥ g v) HgVol)
    (hsym_Hg : IsSymmetricFlux Ω HgVol)
    (hHgVol : ContDiff ℝ (p + 1) (Function.uncurry HgVol))
    (hcons_H : IsConsistentFlux Ω H HVol) (hsym_H : IsSymmetricFlux Ω HVol)
    (hHVol : ∀ c j, ContDiff ℝ (p + 1) (fun q : (Fin r → ℝ) × (Fin r → ℝ) ↦ HVol q.1 q.2 c j)) :
    ∃ C ≥ 0, ∀ᶠ n in l, ∀ (i : Fin (N n)) (c : Fin r),
      |sbpNCVolForm4 (D n) HgVol HVol g (u ∘ x n) i c -
        (H (u (x n i)) *ᵥ deriv (g ∘ u) (x n i)) c| ≤ C * |h n| ^ p := by
  have hpair := (hu.comp contDiff_fst).prodMk (hu.comp contDiff_snd)
  refine twoPoint_vec_accuracy hgeom hNB hord
    (fun c q ↦ 2 * HgVol (u q.1) (u q.2) c -
      ∑ j : Fin m, (2 * HVol (u q.1) (u q.2) c j) * g (u q.1) j)
    (fun c ↦ (contDiff_const.mul (contDiff_pi.mp (hHgVol.comp hpair) c)).sub
      (ContDiff.sum fun j _ ↦ (contDiff_const.mul ((hHVol c j).comp hpair)).mul
        (contDiff_pi.mp (hg.comp (hu.comp contDiff_fst)) j)))
    (fun n i c ↦ sbpNCVolForm4 (D n) HgVol HVol g (u ∘ x n) i c)
    (fun n i c ↦ (H (u (x n i)) *ᵥ deriv (g ∘ u) (x n i)) c) (fun n i c ↦ ?_) (fun n i c hxi ↦ ?_)
  · simp only [sbpNCVolForm4_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, Function.comp_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1; · ring
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
  · have hdu := differentiableAt_of_contDiff_succ hu (x n i)
    have hgu_diff := differentiableAt_of_contDiff_succ (hg.comp hu) (x n i)
    have hdHgVol := differentiableAt_of_contDiff_succ hHgVol (u (x n i), u (x n i))
    have hH_cj : ∀ j : Fin m,
        HasDerivAt (fun ξ ↦ 2 * HVol (u (x n i)) (u ξ) c j)
          (fderiv ℝ (fun v ↦ H v c j) (u (x n i)) (deriv u (x n i))) (x n i) ∧
        HasDerivAt (fun ξ ↦ H (u ξ) c j)
          (fderiv ℝ (fun v ↦ H v c j) (u (x n i)) (deriv u (x n i))) (x n i) := fun j ↦ by
      have hcons_j : IsConsistentFlux Ω (fun v ↦ H v c j) (fun v w ↦ HVol v w c j) :=
        fun v hv ↦ congr_fun (congr_fun (hcons_H.apply hv) c) j
      have hsym_j : IsSymmetricFlux Ω (fun v w ↦ HVol v w c j) :=
        fun v hv w hw ↦ congr_fun (congr_fun (hsym_H.apply hv hw) c) j
      have hd_j := differentiableAt_of_contDiff_succ (hHVol c j) (u (x n i), u (x n i))
      refine ⟨?_, hasDerivAt_flux_comp_of_isConsistent_isSymmetric
        hdu.hasDerivAt (hΩ _ hxi) hcons_j hsym_j hd_j.hasFDerivAt⟩
      simpa only [smul_eq_mul] using hasDerivAt_two_smul_flux_right_of_isConsistent_isSymmetric
        hdu.hasDerivAt (hΩ _ hxi) hcons_j hsym_j hd_j.hasFDerivAt
    have hprod_sum : HasDerivAt (fun ξ ↦ (H (u ξ) *ᵥ g (u ξ)) c)
        (∑ j : Fin m, (fderiv ℝ (fun v ↦ H v c j) (u (x n i)) (deriv u (x n i)) *
            g (u (x n i)) j + H (u (x n i)) c j * deriv (g ∘ u) (x n i) j)) (x n i) := by
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin m)),
          HasDerivAt (fun ξ ↦ H (u ξ) c j * g (u ξ) j)
            (fderiv ℝ (fun v ↦ H v c j) (u (x n i)) (deriv u (x n i)) * g (u (x n i)) j +
              H (u (x n i)) c j * deriv (g ∘ u) (x n i) j) (x n i) := fun j _ ↦
        (hH_cj j).2.fun_mul (hasDerivAt_pi.mp hgu_diff.hasDerivAt j)
      simpa only [Matrix.mulVec, dotProduct] using HasDerivAt.fun_sum hterm
    have hHg_comp := hasDerivAt_pi.mp (hasDerivAt_flux_comp_of_isConsistent_isSymmetric
      hdu.hasDerivAt (hΩ _ hxi) hcons_Hg hsym_Hg hdHgVol.hasFDerivAt) c
    have hHg_right : HasDerivAt (fun ξ ↦ 2 * HgVol (u (x n i)) (u ξ) c)
        (fderiv ℝ (fun v ↦ H v *ᵥ g v) (u (x n i)) (deriv u (x n i)) c) (x n i) := by
      simpa only [Pi.smul_apply, smul_eq_mul] using hasDerivAt_pi.mp
        (hasDerivAt_two_smul_flux_right_of_isConsistent_isSymmetric
          hdu.hasDerivAt (hΩ _ hxi) hcons_Hg hsym_Hg hdHgVol.hasFDerivAt) c
    rw [hHg_comp.unique hprod_sum] at hHg_right
    have hsub := hHg_right.sub (HasDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) ↦
      (hH_cj j).1.mul_const (g (u (x n i)) j))
    have hval :
        (∑ j : Fin m, (fderiv ℝ (fun v ↦ H v c j) (u (x n i)) (deriv u (x n i)) *
            g (u (x n i)) j + H (u (x n i)) c j * deriv (g ∘ u) (x n i) j)) -
          ∑ j : Fin m, fderiv ℝ (fun v ↦ H v c j) (u (x n i)) (deriv u (x n i)) *
            g (u (x n i)) j = (H (u (x n i)) *ᵥ deriv (g ∘ u) (x n i)) c := by
      simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, add_sub_cancel_left]
    rwa [hval] at hsub

end FormsAccuracy

/-- Concrete nonlinear non-vacuity witness for `ncVolForm3_accuracy`: on the rescaled two-node
trapezoidal SBP family on `[0, (n + 1)⁻¹] ⊆ [0, 1]`, the third volume discretization with
`HVol(v, w) = {{v}}` approximates `u ∂_x (u²)` for `u(x) = x²` to first order `O(h_n)`. -/
theorem ncVolForm3_accuracy_scaledTrapezoidal_witness :
    ∃ C ≥ 0, ∀ᶠ n in Filter.atTop, ∀ (i : Fin 2) (c : Fin 1),
      |sbpNCVolForm3 (scaledTrapezoidalDiff n)
          (fun (v w : Fin 1 → ℝ) ↦ Matrix.of fun (_ _ : Fin 1) ↦ scalarMean (v 0) (w 0))
          (fun (v : Fin 1 → ℝ) (_ : Fin 1) ↦ (v 0) ^ 2)
          ((fun (t : ℝ) (_ : Fin 1) ↦ t ^ 2) ∘ scaledTrapezoidalGrid n) i c -
        ((Matrix.of fun (_ _ : Fin 1) ↦ (scaledTrapezoidalGrid n i) ^ 2) *ᵥ
          deriv ((fun (v : Fin 1 → ℝ) (_ : Fin 1) ↦ (v 0) ^ 2) ∘
            (fun (t : ℝ) (_ : Fin 1) ↦ t ^ 2)) (scaledTrapezoidalGrid n i)) c| ≤
        C * |scaledTrapezoidalStep n| ^ 1 := by
  have hcoord : ContDiff ℝ (1 + 1) (fun v : Fin 1 → ℝ ↦ v 0) := contDiff_pi.mp contDiff_id 0
  refine ncVolForm3_accuracy (Ω := Set.univ) (a := 0) (b := 1)
    (xL := fun _ ↦ 0) (xR := scaledTrapezoidalStep)
    (H := fun (v : Fin 1 → ℝ) ↦ Matrix.of fun (_ _ : Fin 1) ↦ v 0)
    (HVol := fun (v w : Fin 1 → ℝ) ↦ Matrix.of fun (_ _ : Fin 1) ↦ scalarMean (v 0) (w 0))
    (g := fun (v : Fin 1 → ℝ) (_ : Fin 1) ↦ (v 0) ^ 2) (u := fun (t : ℝ) (_ : Fin 1) ↦ t ^ 2)
    ?_ isNormBoundedFamily_scaledTrapezoidal hasDesignOrder_scaledTrapezoidal_one
    (contDiff_pi.mpr fun _ ↦ contDiff_id.pow 2) (contDiff_pi.mpr fun _ ↦ hcoord.pow 2)
    (fun _ _ ↦ trivial) (fun v _ ↦ by ext c j; simp) ?_
  · refine Filter.Eventually.of_forall fun n ↦
      ⟨isClosedGrid_scaledTrapezoidalGrid n, ⟨le_rfl, zero_le_one⟩,
        ⟨(scaledTrapezoidalStep_pos n).le,
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩, by linarith⟩
  · intro c j
    change ContDiff ℝ (1 + 1) (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (q.2 0 + q.1 0) / 2)
    exact ((hcoord.comp contDiff_snd).add (hcoord.comp contDiff_fst)).div_const 2

end NonconservativeVolumeAccuracy

end Papers.arxiv_2603_18978
