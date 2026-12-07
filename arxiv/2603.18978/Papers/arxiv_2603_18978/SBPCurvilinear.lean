module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Hendrik Ranocha, "On
   Affordable High-Order Entropy-Conservative/Stable and Well-Balanced Methods for
   Nonconservative Hyperbolic Systems", arXiv:2603.18978, https://arxiv.org/abs/2603.18978v3.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Hendrik Ranocha,
"On Affordable High-Order Entropy-Conservative/Stable and Well-Balanced Methods for
Nonconservative Hyperbolic Systems", arXiv:2603.18978 (v3), https://arxiv.org/abs/2603.18978v3.
Original paper copyright (c) 2026 Marco Artiano, Hendrik Ranocha, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_2603_18978.SBPCartesian

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Curvilinear SBP Operators and Discrete Metric Identities

Formalization of the curvilinear geometry, discrete metric identities, free-stream preservation,
and curvilinear summation-by-parts (SBP) volume and surface semi-discretization operators in
Section 6 of Artiano–Ranocha (`arXiv:2603.18978` v1) under standard Lean axioms. The curvilinear
entropy balance, stability, and conservation theorems are proved in
`Papers.arxiv-2603.18978.SBPCurvilinearEntropy`, and the 2D tensor-product GLL operator and
witnesses are constructed in `Papers.arxiv-2603.18978.SBPGLL2D`.

## Main declarations

* **Discrete metric identities and 2D contravariant geometry**:
  `IsDiscreteMetricIdentity`, `IsDiscreteMetricIdentity.sum_eq_zero`, `cartesianMetric`,
  `isDiscreteMetricIdentity_cartesianMetric`, `curvilinearMetric2D`, `curvilinearJacobian2D`,
  `isDiscreteMetricIdentity_curvilinearMetric2D_iff`,
  `isDiscreteMetricIdentity_curvilinearMetric2D_of_comm`.
* **Curvilinear SBP volume, surface, and semi-discrete operators**:
  `sbpCurvilinearVolTerm`, `sbpCurvilinearVol`, `sbpCurvilinearVol_cartesianMetric`,
  `sbpCurvilinearVol_const_eq_zero`, `curvilinearBndNormal`,
  `curvilinearBndNormal_cartesianMetric`, `sbpCurvilinearMassSurf`, `sbpCurvilinearSurf`,
  `sbpCurvilinearRHS`, `sbpCurvilinearMassSurf_cartesianMetric`,
  `sbpCurvilinearRHS_cartesianMetric`.

## Source correspondence

* `6_sbp_curvilinear.tex`:
  - Contravariant vectors, Jacobian, and discrete metric identities (lines 21–55):
    `IsDiscreteMetricIdentity`, `curvilinearMetric2D`, `curvilinearJacobian2D`,
    `isDiscreteMetricIdentity_curvilinearMetric2D_iff`,
    `isDiscreteMetricIdentity_curvilinearMetric2D_of_comm`, `sbpCurvilinearVol_const_eq_zero`.
  - Curvilinear volume and surface terms (lines 56–77):
    `sbpCurvilinearVolTerm`, `sbpCurvilinearVol`, `curvilinearBndNormal`,
    `sbpCurvilinearMassSurf`, `sbpCurvilinearSurf`, `sbpCurvilinearRHS`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_18978

open NumericalAnalysis.SummationByParts
open scoped Matrix

/-! ### 1. Discrete Metric Identities and 2D Contravariant Geometry -/

section DiscreteMetricIdentities

variable {d N : ℕ}

/-- Discrete metric identities for nodal differentiation matrices `D : Fin d → Matrix (Fin N)
(Fin N) ℝ` and contravariant metric components `metric j l : Fin N → ℝ` (representing
`Ja^j_l = n̂^j_l`): for every physical coordinate `l` and every node `i`,
`∑ j, (D j *ᵥ metric j l) i = 0`. -/
@[expose] def IsDiscreteMetricIdentity (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (metric : Fin d → Fin d → Fin N → ℝ) : Prop :=
  ∀ (l : Fin d) (i : Fin N), ∑ j : Fin d, (D j *ᵥ metric j l) i = 0

theorem isDiscreteMetricIdentity_def (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (metric : Fin d → Fin d → Fin N → ℝ) :
    IsDiscreteMetricIdentity D metric =
      ∀ (l : Fin d) (i : Fin N), ∑ j : Fin d, (D j *ᵥ metric j l) i = 0 := rfl

@[simp, grind =]
theorem isDiscreteMetricIdentity_iff (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (metric : Fin d → Fin d → Fin N → ℝ) :
    IsDiscreteMetricIdentity D metric ↔
      ∀ (l : Fin d) (i : Fin N), ∑ j : Fin d, (D j *ᵥ metric j l) i = 0 := Iff.rfl

/-- Explicit nodal sum form of `IsDiscreteMetricIdentity`:
`∑ j, ∑ k, D j i k * metric j l k = 0`. -/
theorem IsDiscreteMetricIdentity.sum_eq_zero {D : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {metric : Fin d → Fin d → Fin N → ℝ} (hM : IsDiscreteMetricIdentity D metric)
    (l : Fin d) (i : Fin N) :
    ∑ j : Fin d, ∑ k : Fin N, D j i k * metric j l k = 0 := by
  simpa [Matrix.mulVec, dotProduct] using hM l i

/-- Identity Cartesian metric `metric j l i = δ_{j, l}`. -/
@[expose] def cartesianMetric (d N : ℕ) : Fin d → Fin d → Fin N → ℝ :=
  fun j l _ ↦ if j = l then 1 else 0

theorem cartesianMetric_def (d N : ℕ) :
    cartesianMetric d N = fun j l _ ↦ if j = l then 1 else 0 := rfl

@[simp, grind =]
theorem cartesianMetric_apply (d N : ℕ) (j l : Fin d) (i : Fin N) :
    cartesianMetric d N j l i = if j = l then 1 else 0 := rfl

/-- The identity Cartesian metric satisfies the discrete metric identities whenever every row sum
of `D j` vanishes. -/
theorem isDiscreteMetricIdentity_cartesianMetric {D : Fin d → Matrix (Fin N) (Fin N) ℝ}
    (hD : ∀ (j : Fin d) (i : Fin N), ∑ k : Fin N, D j i k = 0) :
    IsDiscreteMetricIdentity D (cartesianMetric d N) := by
  intro l i
  simp only [Matrix.mulVec, dotProduct, cartesianMetric_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hjl : j = l
  · subst hjl; simpa using hD j i
  · simp [hjl]

/-- Contravariant metric vectors `n̂¹ = (Y_η, -X_η)` and `n̂² = (-Y_ξ, X_ξ)` in two space
dimensions. -/
@[expose] def curvilinearMetric2D (X_ξ X_η Y_ξ Y_η : Fin N → ℝ) : Fin 2 → Fin 2 → Fin N → ℝ :=
  ![![Y_η, -X_η], ![-Y_ξ, X_ξ]]

theorem curvilinearMetric2D_def (X_ξ X_η Y_ξ Y_η : Fin N → ℝ) :
    curvilinearMetric2D X_ξ X_η Y_ξ Y_η = ![![Y_η, -X_η], ![-Y_ξ, X_ξ]] := rfl

@[simp, grind =]
theorem curvilinearMetric2D_apply (X_ξ X_η Y_ξ Y_η : Fin N → ℝ) (j l : Fin 2) (i : Fin N) :
    curvilinearMetric2D X_ξ X_η Y_ξ Y_η j l i =
      (![![Y_η, -X_η], ![-Y_ξ, X_ξ]] : Fin 2 → Fin 2 → Fin N → ℝ) j l i := rfl

/-- Nodal Jacobian `J = X_ξ Y_η - X_η Y_ξ` of a two-dimensional coordinate transformation. -/
@[expose] def curvilinearJacobian2D (X_ξ X_η Y_ξ Y_η : Fin N → ℝ) (i : Fin N) : ℝ :=
  X_ξ i * Y_η i - X_η i * Y_ξ i

theorem curvilinearJacobian2D_def (X_ξ X_η Y_ξ Y_η : Fin N → ℝ) :
    curvilinearJacobian2D X_ξ X_η Y_ξ Y_η = fun i ↦ X_ξ i * Y_η i - X_η i * Y_ξ i := rfl

@[simp, grind =]
theorem curvilinearJacobian2D_apply (X_ξ X_η Y_ξ Y_η : Fin N → ℝ) (i : Fin N) :
    curvilinearJacobian2D X_ξ X_η Y_ξ Y_η i = X_ξ i * Y_η i - X_η i * Y_ξ i := rfl

/-- In 2D, `IsDiscreteMetricIdentity D (curvilinearMetric2D X_ξ X_η Y_ξ Y_η)` is equivalent to the
pair of discrete metric identities `D 0 *ᵥ Y_η - D 1 *ᵥ Y_ξ = 0` and
`-(D 0 *ᵥ X_η) + D 1 *ᵥ X_ξ = 0`. -/
theorem isDiscreteMetricIdentity_curvilinearMetric2D_iff
    (D : Fin 2 → Matrix (Fin N) (Fin N) ℝ) (X_ξ X_η Y_ξ Y_η : Fin N → ℝ) :
    IsDiscreteMetricIdentity D (curvilinearMetric2D X_ξ X_η Y_ξ Y_η) ↔
      D 0 *ᵥ Y_η - D 1 *ᵥ Y_ξ = 0 ∧ -(D 0 *ᵥ X_η) + D 1 *ᵥ X_ξ = 0 := by
  rw [isDiscreteMetricIdentity_iff, curvilinearMetric2D_def]
  constructor
  · intro h
    constructor
    · ext i
      have h0 := h 0 i
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.mulVec_neg, Pi.neg_apply, Pi.sub_apply, Pi.zero_apply] at h0 ⊢
      linarith
    · ext i
      have h1 := h 1 i
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.mulVec_neg, Pi.neg_apply, Pi.add_apply, Pi.zero_apply] at h1 ⊢
      linarith
  · rintro ⟨hY, hX⟩ l i
    fin_cases l
    · have hi := congr_fun hY i
      simp only [Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.mulVec_neg, Pi.neg_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢
      linarith
    · have hi := congr_fun hX i
      simp only [Fin.sum_univ_two, Fin.isValue, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.mulVec_neg, Pi.neg_apply, Pi.add_apply, Pi.zero_apply] at hi ⊢
      linarith

/-- Whenever the reference differentiation matrices commute (`D 0 * D 1 = D 1 * D 0`), approximating
the 2D metric terms by `X_ξ = D 0 *ᵥ X`, `X_η = D 1 *ᵥ X`, `Y_ξ = D 0 *ᵥ Y`, `Y_η = D 1 *ᵥ Y`
automatically satisfies the discrete metric identities for every nodal coordinate mapping
`(X, Y)`. -/
theorem isDiscreteMetricIdentity_curvilinearMetric2D_of_comm
    {D : Fin 2 → Matrix (Fin N) (Fin N) ℝ} (hcomm : D 0 * D 1 = D 1 * D 0)
    (X Y : Fin N → ℝ) :
    IsDiscreteMetricIdentity D
      (curvilinearMetric2D (D 0 *ᵥ X) (D 1 *ᵥ X) (D 0 *ᵥ Y) (D 1 *ᵥ Y)) := by
  rw [isDiscreteMetricIdentity_curvilinearMetric2D_iff]
  constructor
  · rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcomm, sub_self]
  · rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcomm, neg_add_cancel]

end DiscreteMetricIdentities

/-! ### 2. Curvilinear SBP Volume, Surface, and Semi-Discrete Operators -/

section CurvilinearSBPOperators

variable {d N Nb n m : ℕ}

/-- Single reference/physical direction `(j, l)` contribution to the curvilinear SBP volume term
using the symmetric metric arithmetic average `{{n̂^j_l}}_{i, k}`:
`∑ k, (2 D_{i,k} {{n̂^j_l}}_{i,k}) • fVol(u_i, u_k)
  + α ∑ k, (D_{i,k} {{n̂^j_l}}_{i,k}) • (HVol(u_i, u_k) *ᵥ ⟦g⟧_{u_i, u_k})
  + (1 - α) ∑ k, (D_{i,k} {{n̂^j_l}}_{i,k}) • (H(u_i) *ᵥ ⟦g⟧_{u_i, u_k})`. -/
@[expose] noncomputable def sbpCurvilinearVolTerm (α : ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (nJL : Fin N → ℝ)
    (fVol : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HVol : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin n → ℝ) (i : Fin N) : Fin n → ℝ :=
  (∑ k : Fin N, (2 * D i k * scalarMean (nJL i) (nJL k)) • fVol (u i) (u k)) +
    α • (∑ k : Fin N, (D i k * scalarMean (nJL i) (nJL k)) •
      (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k)))) +
    (1 - α) • (∑ k : Fin N, (D i k * scalarMean (nJL i) (nJL k)) •
      (H (u i) *ᵥ vecJump (g (u i)) (g (u k))))

theorem sbpCurvilinearVolTerm_def (α : ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (nJL : Fin N → ℝ) (fVol : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HVol : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin n → ℝ) :
    sbpCurvilinearVolTerm α D nJL fVol H HVol g u = fun i ↦
      (∑ k : Fin N, (2 * D i k * scalarMean (nJL i) (nJL k)) • fVol (u i) (u k)) +
        α • (∑ k : Fin N, (D i k * scalarMean (nJL i) (nJL k)) •
          (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k)))) +
        (1 - α) • (∑ k : Fin N, (D i k * scalarMean (nJL i) (nJL k)) •
          (H (u i) *ᵥ vecJump (g (u i)) (g (u k)))) := rfl

@[simp, grind =]
theorem sbpCurvilinearVolTerm_apply (α : ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (nJL : Fin N → ℝ) (fVol : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HVol : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin n → ℝ) (i : Fin N) :
    sbpCurvilinearVolTerm α D nJL fVol H HVol g u i =
      (∑ k : Fin N, (2 * D i k * scalarMean (nJL i) (nJL k)) • fVol (u i) (u k)) +
        α • (∑ k : Fin N, (D i k * scalarMean (nJL i) (nJL k)) •
          (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k)))) +
        (1 - α) • (∑ k : Fin N, (D i k * scalarMean (nJL i) (nJL k)) •
          (H (u i) *ᵥ vecJump (g (u i)) (g (u k)))) := rfl

/-- Total `d`-dimensional curvilinear SBP volume term summed over reference directions `j` and
physical directions `l`. -/
@[expose] noncomputable def sbpCurvilinearVol (α : ℝ) (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (metric : Fin d → Fin d → Fin N → ℝ)
    (fVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin n → ℝ) (i : Fin N) : Fin n → ℝ :=
  ∑ j : Fin d, ∑ l : Fin d,
    sbpCurvilinearVolTerm α (D j) (metric j l) (fVol l) (H l) (HVol l) (g l) u i

theorem sbpCurvilinearVol_def (α : ℝ) (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (metric : Fin d → Fin d → Fin N → ℝ)
    (fVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin n → ℝ) :
    sbpCurvilinearVol α D metric fVol H HVol g u = fun i ↦
      ∑ j : Fin d, ∑ l : Fin d,
        sbpCurvilinearVolTerm α (D j) (metric j l) (fVol l) (H l) (HVol l) (g l) u i := rfl

@[simp, grind =]
theorem sbpCurvilinearVol_apply (α : ℝ) (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (metric : Fin d → Fin d → Fin N → ℝ)
    (fVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin n → ℝ) (i : Fin N) :
    sbpCurvilinearVol α D metric fVol H HVol g u i =
      ∑ j : Fin d, ∑ l : Fin d,
        sbpCurvilinearVolTerm α (D j) (metric j l) (fVol l) (H l) (HVol l) (g l) u i := rfl

/-- On `cartesianMetric d N`, `sbpCurvilinearVol` coincides identically with `sbpCartesianVol`. -/
theorem sbpCurvilinearVol_cartesianMetric (α : ℝ) (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (fVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ)) (u : Fin N → Fin n → ℝ) :
    sbpCurvilinearVol α D (cartesianMetric d N) fVol H HVol g u =
      sbpCartesianVol α D fVol H HVol g u := by
  ext i c
  simp only [sbpCurvilinearVol_apply, sbpCartesianVol_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp [sbpCurvilinearVolTerm_apply, sbpCartesianVolDir_apply]
  · intro l _ hlj
    simp [sbpCurvilinearVolTerm_apply, Ne.symm hlj]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Free-stream preservation in curvilinear coordinates: whenever every row sum of `D j` vanishes
and `metric` satisfies the discrete metric identities, `sbpCurvilinearVol` vanishes identically on
every constant nodal state `u ≡ u₀`. -/
theorem sbpCurvilinearVol_const_eq_zero (α : ℝ) {D : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {metric : Fin d → Fin d → Fin N → ℝ}
    (hD : ∀ (j : Fin d) (i : Fin N), ∑ k : Fin N, D j i k = 0)
    (hM : IsDiscreteMetricIdentity D metric)
    (fVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ)) (u₀ : Fin n → ℝ) :
    sbpCurvilinearVol α D metric fVol H HVol g (fun _ ↦ u₀) = 0 := by
  ext i c
  simp only [sbpCurvilinearVol_apply, sbpCurvilinearVolTerm_apply, vecJump_self, Matrix.mulVec_zero,
    smul_zero, Finset.sum_const_zero, add_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  have hinner :
      ∑ j : Fin d, ∑ k : Fin N, 2 * D j i k * scalarMean (metric j l i) (metric j l k) *
          fVol l u₀ u₀ c =
        fVol l u₀ u₀ c *
          ((∑ j : Fin d, ∑ k : Fin N, D j i k * metric j l k) +
            ∑ j : Fin d, metric j l i * ∑ k : Fin N, D j i k) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [scalarMean_apply]; ring
  rw [hinner, hM.sum_eq_zero l i, Finset.sum_eq_zero fun j _ ↦ by rw [hD j i, mul_zero], add_zero,
    mul_zero]

/-- Physical scaled outward boundary normal component `n^{phys}_l(b) = ∑ j, n^{ref}_j(b) n̂^j_l(i)`
at boundary node `b` mapped to volume node `i = bndNode b`. -/
@[expose] def curvilinearBndNormal (bndNode : Fin Nb → Fin N) (nRef : Fin d → Fin Nb → ℝ)
    (metric : Fin d → Fin d → Fin N → ℝ) (l : Fin d) (b : Fin Nb) : ℝ :=
  ∑ j : Fin d, nRef j b * metric j l (bndNode b)

theorem curvilinearBndNormal_def (bndNode : Fin Nb → Fin N) (nRef : Fin d → Fin Nb → ℝ)
    (metric : Fin d → Fin d → Fin N → ℝ) :
    curvilinearBndNormal bndNode nRef metric =
      fun l b ↦ ∑ j : Fin d, nRef j b * metric j l (bndNode b) := rfl

@[simp, grind =]
theorem curvilinearBndNormal_apply (bndNode : Fin Nb → Fin N) (nRef : Fin d → Fin Nb → ℝ)
    (metric : Fin d → Fin d → Fin N → ℝ) (l : Fin d) (b : Fin Nb) :
    curvilinearBndNormal bndNode nRef metric l b =
      ∑ j : Fin d, nRef j b * metric j l (bndNode b) := rfl

/-- On `cartesianMetric d N`, `curvilinearBndNormal` equals the reference boundary normal `nRef`. -/
theorem curvilinearBndNormal_cartesianMetric (bndNode : Fin Nb → Fin N)
    (nRef : Fin d → Fin Nb → ℝ) (l : Fin d) (b : Fin Nb) :
    curvilinearBndNormal bndNode nRef (cartesianMetric d N) l b = nRef l b := by
  simp [curvilinearBndNormal_apply]

/-- Mass-weighted curvilinear SBP surface term `M * SURF` at volume node `i`:
the numerical interface flux evaluated along physical normals `curvilinearBndNormal` minus the
contravariant physical boundary flux `∑ j, [Rᵀ B N_j R]_{i,i} • f̃^j(u_i)`. -/
@[expose] noncomputable def sbpCurvilinearMassSurf (α : ℝ) (bndNode : Fin Nb → Fin N)
    (bW : Fin Nb → ℝ) (nRef : Fin d → Fin Nb → ℝ) (metric : Fin d → Fin d → Fin N → ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) (i : Fin N) : Fin n → ℝ :=
  (∑ b : Fin Nb, if bndNode b = i then
      bW b • ∑ l : Fin d,
        sbpBoundaryFluxDir α (curvilinearBndNormal bndNode nRef metric l b)
          (fNum l) (H l) (HNum l) (g l) (u (bndNode b)) (uExt b)
    else 0) -
    ∑ j : Fin d,
      ((nodalBoundaryMatrix bndNode)ᵀ * Matrix.diagonal bW * Matrix.diagonal (nRef j) *
        nodalBoundaryMatrix bndNode) i i •
        (∑ l : Fin d, metric j l i • f l (u i))

theorem sbpCurvilinearMassSurf_def (α : ℝ) (bndNode : Fin Nb → Fin N)
    (bW : Fin Nb → ℝ) (nRef : Fin d → Fin Nb → ℝ) (metric : Fin d → Fin d → Fin N → ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) :
    sbpCurvilinearMassSurf α bndNode bW nRef metric f fNum H HNum g u uExt = fun i ↦
      (∑ b : Fin Nb, if bndNode b = i then
          bW b • ∑ l : Fin d,
            sbpBoundaryFluxDir α (curvilinearBndNormal bndNode nRef metric l b)
              (fNum l) (H l) (HNum l) (g l) (u (bndNode b)) (uExt b)
        else 0) -
        ∑ j : Fin d,
          ((nodalBoundaryMatrix bndNode)ᵀ * Matrix.diagonal bW * Matrix.diagonal (nRef j) *
            nodalBoundaryMatrix bndNode) i i •
            (∑ l : Fin d, metric j l i • f l (u i)) := rfl

@[simp, grind =]
theorem sbpCurvilinearMassSurf_apply (α : ℝ) (bndNode : Fin Nb → Fin N)
    (bW : Fin Nb → ℝ) (nRef : Fin d → Fin Nb → ℝ) (metric : Fin d → Fin d → Fin N → ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) (i : Fin N) :
    sbpCurvilinearMassSurf α bndNode bW nRef metric f fNum H HNum g u uExt i =
      (∑ b : Fin Nb, if bndNode b = i then
          bW b • ∑ l : Fin d,
            sbpBoundaryFluxDir α (curvilinearBndNormal bndNode nRef metric l b)
              (fNum l) (H l) (HNum l) (g l) (u (bndNode b)) (uExt b)
        else 0) -
        ∑ j : Fin d,
          ((nodalBoundaryMatrix bndNode)ᵀ * Matrix.diagonal bW * Matrix.diagonal (nRef j) *
            nodalBoundaryMatrix bndNode) i i •
            (∑ l : Fin d, metric j l i • f l (u i)) := rfl

/-- Curvilinear SBP surface term `SURF = M⁻¹ (M * SURF)` for diagonal mass weights `mW`. -/
@[expose] noncomputable def sbpCurvilinearSurf (α : ℝ) (mW : Fin N → ℝ) (bndNode : Fin Nb → Fin N)
    (bW : Fin Nb → ℝ) (nRef : Fin d → Fin Nb → ℝ) (metric : Fin d → Fin d → Fin N → ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) (i : Fin N) : Fin n → ℝ :=
  (mW i)⁻¹ • sbpCurvilinearMassSurf α bndNode bW nRef metric f fNum H HNum g u uExt i

theorem sbpCurvilinearSurf_def (α : ℝ) (mW : Fin N → ℝ) (bndNode : Fin Nb → Fin N)
    (bW : Fin Nb → ℝ) (nRef : Fin d → Fin Nb → ℝ) (metric : Fin d → Fin d → Fin N → ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) :
    sbpCurvilinearSurf α mW bndNode bW nRef metric f fNum H HNum g u uExt = fun i ↦
      (mW i)⁻¹ • sbpCurvilinearMassSurf α bndNode bW nRef metric f fNum H HNum g u uExt i := rfl

@[simp, grind =]
theorem sbpCurvilinearSurf_apply (α : ℝ) (mW : Fin N → ℝ) (bndNode : Fin Nb → Fin N)
    (bW : Fin Nb → ℝ) (nRef : Fin d → Fin Nb → ℝ) (metric : Fin d → Fin d → Fin N → ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) (i : Fin N) :
    sbpCurvilinearSurf α mW bndNode bW nRef metric f fNum H HNum g u uExt i =
      (mW i)⁻¹ • sbpCurvilinearMassSurf α bndNode bW nRef metric f fNum H HNum g u uExt i := rfl

/-- Full curvilinear SBP semi-discretization right-hand side `J ∂_t u_i = -VOL_i - SURF_i`. -/
@[expose] noncomputable def sbpCurvilinearRHS (α : ℝ) (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (mW : Fin N → ℝ) (bndNode : Fin Nb → Fin N) (bW : Fin Nb → ℝ)
    (nRef : Fin d → Fin Nb → ℝ) (metric : Fin d → Fin d → Fin N → ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (fVol fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HVol HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) (i : Fin N) : Fin n → ℝ :=
  -sbpCurvilinearVol α D metric fVol H HVol g u i -
    sbpCurvilinearSurf α mW bndNode bW nRef metric f fNum H HNum g u uExt i

theorem sbpCurvilinearRHS_def (α : ℝ) (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (mW : Fin N → ℝ) (bndNode : Fin Nb → Fin N) (bW : Fin Nb → ℝ)
    (nRef : Fin d → Fin Nb → ℝ) (metric : Fin d → Fin d → Fin N → ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (fVol fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HVol HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) :
    sbpCurvilinearRHS α D mW bndNode bW nRef metric f fVol fNum H HVol HNum g u uExt = fun i ↦
      -sbpCurvilinearVol α D metric fVol H HVol g u i -
        sbpCurvilinearSurf α mW bndNode bW nRef metric f fNum H HNum g u uExt i := rfl

@[simp, grind =]
theorem sbpCurvilinearRHS_apply (α : ℝ) (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (mW : Fin N → ℝ) (bndNode : Fin Nb → Fin N) (bW : Fin Nb → ℝ)
    (nRef : Fin d → Fin Nb → ℝ) (metric : Fin d → Fin d → Fin N → ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (fVol fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HVol HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) (i : Fin N) :
    sbpCurvilinearRHS α D mW bndNode bW nRef metric f fVol fNum H HVol HNum g u uExt i =
      -sbpCurvilinearVol α D metric fVol H HVol g u i -
        sbpCurvilinearSurf α mW bndNode bW nRef metric f fNum H HNum g u uExt i := rfl

/-- On `cartesianMetric d N`, `sbpCurvilinearMassSurf` coincides with `sbpCartesianMassSurf`. -/
theorem sbpCurvilinearMassSurf_cartesianMetric (α : ℝ) (bndNode : Fin Nb → Fin N)
    (bW : Fin Nb → ℝ) (nRef : Fin d → Fin Nb → ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) :
    sbpCurvilinearMassSurf α bndNode bW nRef (cartesianMetric d N) f fNum H HNum g u uExt =
      sbpCartesianMassSurf α bndNode bW nRef f fNum H HNum g u uExt := by
  ext i c
  simp only [sbpCurvilinearMassSurf_apply, sbpCartesianMassSurf_apply,
    curvilinearBndNormal_cartesianMetric, cartesianMetric_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- On `cartesianMetric d N`, `sbpCurvilinearRHS` coincides with `sbpCartesianRHS`. -/
theorem sbpCurvilinearRHS_cartesianMetric (α : ℝ) (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (mW : Fin N → ℝ) (bndNode : Fin Nb → Fin N) (bW : Fin Nb → ℝ) (nRef : Fin d → Fin Nb → ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (fVol fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HVol HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) :
    sbpCurvilinearRHS α D mW bndNode bW nRef (cartesianMetric d N) f fVol fNum H HVol HNum g u uExt
      = sbpCartesianRHS α D mW bndNode bW nRef f fVol fNum H HVol HNum g u uExt := by
  ext i c
  simp only [sbpCurvilinearRHS_apply, sbpCartesianRHS_apply, sbpCurvilinearVol_cartesianMetric,
    sbpCurvilinearSurf_apply, sbpCartesianSurf_apply, sbpCurvilinearMassSurf_cartesianMetric]

end CurvilinearSBPOperators

end Papers.arxiv_2603_18978
