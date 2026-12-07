module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Semenov, Alexander Fradkov, "A
   Priori Integral Persistent Excitation in Conservative Polynomial ODEs with Higher-Order
   Interactions", arXiv:2607.00091, https://arxiv.org/abs/2607.00091. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Papers.arxiv_2607_00091.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Illustrative Example: Resonant Three-Wave Interaction Model

This module formalizes the illustrative three-wave interaction ODE system on $\mathbb{R}^6$, its
divergence-free property and quadratic Manley–Rowe first integrals $I_{13}^\kappa$ and
$I_{23}^\kappa$, the compactness of the invariant spectral band $K_\kappa$, and the explicit
nondegeneracy verification $\det M(z_*, \kappa^0) \ne 0$ at $z_* = (1, 2, 3, 4, 5, 6)$ and
$\kappa^0 = (1/3, 1/3, 1/3)$.

## Main declarations

- `Papers.arxiv_2607_00091.triadPolyField`: polynomial vector field on $\mathbb{R}^6$ for the
  real three-wave interaction system.
- `Papers.arxiv_2607_00091.triadIntegral13`, `Papers.arxiv_2607_00091.triadIntegral23`:
  Manley–Rowe quadratic first integrals $I_{13}^\kappa$ and $I_{23}^\kappa$.
- `Papers.arxiv_2607_00091.triadBandDomain`: invariant compact band domain $K_\kappa$.
- `Papers.arxiv_2607_00091.triadTestPoint`, `Papers.arxiv_2607_00091.triadTestParam`:
  test point $z_* = (1, 2, 3, 4, 5, 6)$ and parameter $\kappa^0 = (1/3, 1/3, 1/3)$.
- `Papers.arxiv_2607_00091.triad_divergence_zero`: vanishing divergence of the three-wave
  polynomial vector field in $\mathbb{R}^6$.
- `Papers.arxiv_2607_00091.triad_first_integrals`: conservation of $I_{13}^\kappa$ and
  $I_{23}^\kappa$ and invariance of $K_\kappa$ along trajectories.
- `Papers.arxiv_2607_00091.triad_band_isCompact`: compactness of $K_\kappa$ across the
  non-explosive octants with $\kappa_2 > 0$ and $(\kappa_0 > 0 \lor \kappa_1 > 0)$.
- `Papers.arxiv_2607_00091.triad_test_point_nondegenerate`: nonvanishing of the observability
  determinant at $(z_*, \kappa^0)$.

## Source correspondence

Corresponds to `main_34_.tex` (Section 5 and Subsection 5.1):

- Eqs. (7)–(8): `triadPolyField`.
- Proposition 6, Eq. (9): `triadIntegral13`, `triadIntegral23`,
  `triad_divergence_zero`, `triad_first_integrals`.
- Eq. (10): `triadBandDomain`, `triad_band_isCompact`.
- Eqs. (11)–(13):
  `triadTestPoint`, `triadTestParam`, `triad_test_point_nondegenerate`.

## Formalization Notes

- `triad_first_integrals` assumes $\kappa_0, \kappa_1, \kappa_2 \ne 0$ (required by division in
  $I_{13}^\kappa, I_{23}^\kappa$; shown necessary by `not_triad_first_integrals_zero_param`).
- `triad_band_isCompact` covers all three non-explosive octants where $K_\kappa$ can be
  nonempty ($\kappa_2 > 0$ and $\kappa_0 > 0 \lor \kappa_1 > 0$, with $\kappa_0, \kappa_1 \ne 0$);
  when $\kappa_2 < 0$ and $(\kappa_0 < 0 \lor \kappa_1 < 0)$ with $a_1, a_2 > 0$,
  `triad_band_eq_empty_of_neg_kappa2` shows $K_\kappa = \emptyset$.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2607_00091

section Definitions

/-- Real polynomial vector field on $\mathbb{R}^6$ for the reduced three-wave interaction system
(`eq:triad_real_2`), written in coordinates $z = (x_1, y_1, x_2, y_2, x_3, y_3)$. -/
@[expose]
noncomputable def triadPolyField (κ : Fin 3 → ℝ) : Fin 6 → MvPolynomial (Fin 6) ℝ :=
  ![MvPolynomial.C (κ 0) *
      (MvPolynomial.X 2 * MvPolynomial.X 5 - MvPolynomial.X 3 * MvPolynomial.X 4),
    -MvPolynomial.C (κ 0) *
      (MvPolynomial.X 2 * MvPolynomial.X 4 + MvPolynomial.X 3 * MvPolynomial.X 5),
    MvPolynomial.C (κ 1) *
      (MvPolynomial.X 0 * MvPolynomial.X 5 - MvPolynomial.X 1 * MvPolynomial.X 4),
    -MvPolynomial.C (κ 1) *
      (MvPolynomial.X 0 * MvPolynomial.X 4 + MvPolynomial.X 1 * MvPolynomial.X 5),
    MvPolynomial.C (κ 2) *
      (MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 1 * MvPolynomial.X 2),
    -MvPolynomial.C (κ 2) *
      (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 * MvPolynomial.X 3)]

lemma triadPolyField_def (κ : Fin 3 → ℝ) :
    triadPolyField κ =
      ![MvPolynomial.C (κ 0) *
          (MvPolynomial.X 2 * MvPolynomial.X 5 - MvPolynomial.X 3 * MvPolynomial.X 4),
        -MvPolynomial.C (κ 0) *
          (MvPolynomial.X 2 * MvPolynomial.X 4 + MvPolynomial.X 3 * MvPolynomial.X 5),
        MvPolynomial.C (κ 1) *
          (MvPolynomial.X 0 * MvPolynomial.X 5 - MvPolynomial.X 1 * MvPolynomial.X 4),
        -MvPolynomial.C (κ 1) *
          (MvPolynomial.X 0 * MvPolynomial.X 4 + MvPolynomial.X 1 * MvPolynomial.X 5),
        MvPolynomial.C (κ 2) *
          (MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 1 * MvPolynomial.X 2),
        -MvPolynomial.C (κ 2) *
          (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 * MvPolynomial.X 3)] :=
  rfl

@[simp, grind =]
lemma triadPolyField_zero (κ : Fin 3 → ℝ) :
    triadPolyField κ 0 =
      MvPolynomial.C (κ 0) *
        (MvPolynomial.X 2 * MvPolynomial.X 5 - MvPolynomial.X 3 * MvPolynomial.X 4) := rfl

@[simp, grind =]
lemma triadPolyField_one (κ : Fin 3 → ℝ) :
    triadPolyField κ 1 =
      -MvPolynomial.C (κ 0) *
        (MvPolynomial.X 2 * MvPolynomial.X 4 + MvPolynomial.X 3 * MvPolynomial.X 5) := rfl

@[simp, grind =]
lemma triadPolyField_two (κ : Fin 3 → ℝ) :
    triadPolyField κ 2 =
      MvPolynomial.C (κ 1) *
        (MvPolynomial.X 0 * MvPolynomial.X 5 - MvPolynomial.X 1 * MvPolynomial.X 4) := rfl

@[simp, grind =]
lemma triadPolyField_three (κ : Fin 3 → ℝ) :
    triadPolyField κ 3 =
      -MvPolynomial.C (κ 1) *
        (MvPolynomial.X 0 * MvPolynomial.X 4 + MvPolynomial.X 1 * MvPolynomial.X 5) := rfl

@[simp, grind =]
lemma triadPolyField_four (κ : Fin 3 → ℝ) :
    triadPolyField κ 4 =
      MvPolynomial.C (κ 2) *
        (MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 1 * MvPolynomial.X 2) := rfl

@[simp, grind =]
lemma triadPolyField_five (κ : Fin 3 → ℝ) :
    triadPolyField κ 5 =
      -MvPolynomial.C (κ 2) *
        (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 * MvPolynomial.X 3) := rfl

/-- First Manley–Rowe quadratic invariant
$I_{13}^\kappa(z) = \frac{x_1^2 + y_1^2}{\kappa_1} + \frac{x_3^2 + y_3^2}{\kappa_3}$
(`eq:triad_MR_2`). -/
@[expose]
noncomputable def triadIntegral13 (κ : Fin 3 → ℝ) (z : Fin 6 → ℝ) : ℝ :=
  (z 0 ^ 2 + z 1 ^ 2) / κ 0 + (z 4 ^ 2 + z 5 ^ 2) / κ 2

lemma triadIntegral13_def (κ : Fin 3 → ℝ) (z : Fin 6 → ℝ) :
    triadIntegral13 κ z = (z 0 ^ 2 + z 1 ^ 2) / κ 0 + (z 4 ^ 2 + z 5 ^ 2) / κ 2 := rfl

/-- Second Manley–Rowe quadratic invariant
$I_{23}^\kappa(z) = \frac{x_2^2 + y_2^2}{\kappa_2} + \frac{x_3^2 + y_3^2}{\kappa_3}$
(`eq:triad_MR_2`). -/
@[expose]
noncomputable def triadIntegral23 (κ : Fin 3 → ℝ) (z : Fin 6 → ℝ) : ℝ :=
  (z 2 ^ 2 + z 3 ^ 2) / κ 1 + (z 4 ^ 2 + z 5 ^ 2) / κ 2

lemma triadIntegral23_def (κ : Fin 3 → ℝ) (z : Fin 6 → ℝ) :
    triadIntegral23 κ z = (z 2 ^ 2 + z 3 ^ 2) / κ 1 + (z 4 ^ 2 + z 5 ^ 2) / κ 2 := rfl

/-- Invariant spectral band domain
$K_\kappa = \{z \in \mathbb{R}^6 : a_1 \le I_{13}^\kappa(z) \le b_1,\;
a_2 \le I_{23}^\kappa(z) \le b_2,\; |I_{13}^\kappa(z) - I_{23}^\kappa(z)| \ge \delta\}$
(`eq:triad_band_2`). -/
@[expose]
def triadBandDomain (κ : Fin 3 → ℝ) (a₁ b₁ a₂ b₂ δ : ℝ) : Set (Fin 6 → ℝ) :=
  {z | a₁ ≤ triadIntegral13 κ z ∧ triadIntegral13 κ z ≤ b₁ ∧
    a₂ ≤ triadIntegral23 κ z ∧ triadIntegral23 κ z ≤ b₂ ∧
    δ ≤ |triadIntegral13 κ z - triadIntegral23 κ z|}

lemma triadBandDomain_def (κ : Fin 3 → ℝ) (a₁ b₁ a₂ b₂ δ : ℝ) :
    triadBandDomain κ a₁ b₁ a₂ b₂ δ =
      {z | a₁ ≤ triadIntegral13 κ z ∧ triadIntegral13 κ z ≤ b₁ ∧
        a₂ ≤ triadIntegral23 κ z ∧ triadIntegral23 κ z ≤ b₂ ∧
        δ ≤ |triadIntegral13 κ z - triadIntegral23 κ z|} :=
  rfl

@[simp, grind =]
lemma mem_triadBandDomain_iff (κ : Fin 3 → ℝ) (a₁ b₁ a₂ b₂ δ : ℝ) (z : Fin 6 → ℝ) :
    z ∈ triadBandDomain κ a₁ b₁ a₂ b₂ δ ↔
      a₁ ≤ triadIntegral13 κ z ∧ triadIntegral13 κ z ≤ b₁ ∧
      a₂ ≤ triadIntegral23 κ z ∧ triadIntegral23 κ z ≤ b₂ ∧
      δ ≤ |triadIntegral13 κ z - triadIntegral23 κ z| :=
  Iff.rfl

/-- Test point $z_* = (1, 2, 3, 4, 5, 6) \in \mathbb{R}^6$ (`eq:triad_test_point_2`). -/
@[expose]
def triadTestPoint : Fin 6 → ℝ := ![1, 2, 3, 4, 5, 6]

lemma triadTestPoint_def : triadTestPoint = ![1, 2, 3, 4, 5, 6] := rfl

/-- Test parameter $\kappa^0 = (1/3, 1/3, 1/3) \in \mathbb{R}^3$ (`eq:triad_test_point_2`). -/
@[expose]
noncomputable def triadTestParam : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]

lemma triadTestParam_def : triadTestParam = ![1 / 3, 1 / 3, 1 / 3] := rfl

end Definitions

section BasicProperties

@[elab_as_elim]
private lemma fin6_cases {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (i : Fin 6) : P i := by
  rcases i with ⟨_ | _ | _ | _ | _ | _ | _, hi⟩
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · omega

/-- **Divergence-free property** (`prop:triad_basic_2`): for every fixed $\kappa \in \mathbb{R}^3$,
the three-wave polynomial vector field has identically zero divergence on $\mathbb{R}^6$. -/
theorem triad_divergence_zero (κ : Fin 3 → ℝ) (z : Fin 6 → ℝ) :
    ∑ i : Fin 6, MvPolynomial.eval z (MvPolynomial.pderiv i (triadPolyField κ i)) = 0 := by
  simp [Fin.sum_univ_six, MvPolynomial.pderiv_X]

private lemma hasDerivAt_coord_of_pi {z : ℝ → Fin 6 → ℝ} {v : Fin 6 → ℝ} {t : ℝ}
    (hz : HasDerivAt z v t) (i : Fin 6) :
    HasDerivAt (fun s ↦ z s i) (v i) t :=
  (ContinuousLinearMap.proj (R := ℝ) i : (Fin 6 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hz

private lemma hasDerivAt_triadIntegral13 {κ : Fin 3 → ℝ} (hκ0 : κ 0 ≠ 0) (hκ2 : κ 2 ≠ 0)
    {z : ℝ → Fin 6 → ℝ} (hz : ∀ t, HasDerivAt z (polyVecFieldEval (triadPolyField κ) (z t)) t)
    (t : ℝ) :
    HasDerivAt (fun s ↦ triadIntegral13 κ (z s)) 0 t := by
  have hc : ∀ i : Fin 6,
      HasDerivAt (fun s ↦ z s i) (polyVecFieldEval (triadPolyField κ) (z t) i) t :=
    hasDerivAt_coord_of_pi (hz t)
  have h0 := (hc 0).pow 2
  have h1 := (hc 1).pow 2
  have h4 := (hc 4).pow 2
  have h5 := (hc 5).pow 2
  norm_num at h0 h1 h4 h5
  have h13 := ((h0.add h1).div_const (κ 0)).add ((h4.add h5).div_const (κ 2))
  convert h13 using 1
  · ext s
    simp [triadIntegral13, div_eq_mul_inv]
  · field_simp [hκ0, hκ2]
    ring

private lemma hasDerivAt_triadIntegral23 {κ : Fin 3 → ℝ} (hκ1 : κ 1 ≠ 0) (hκ2 : κ 2 ≠ 0)
    {z : ℝ → Fin 6 → ℝ} (hz : ∀ t, HasDerivAt z (polyVecFieldEval (triadPolyField κ) (z t)) t)
    (t : ℝ) :
    HasDerivAt (fun s ↦ triadIntegral23 κ (z s)) 0 t := by
  have hc : ∀ i : Fin 6,
      HasDerivAt (fun s ↦ z s i) (polyVecFieldEval (triadPolyField κ) (z t) i) t :=
    hasDerivAt_coord_of_pi (hz t)
  have h2 := (hc 2).pow 2
  have h3 := (hc 3).pow 2
  have h4 := (hc 4).pow 2
  have h5 := (hc 5).pow 2
  norm_num at h2 h3 h4 h5
  have h23 := ((h2.add h3).div_const (κ 1)).add ((h4.add h5).div_const (κ 2))
  convert h23 using 1
  · ext s
    simp [triadIntegral23, div_eq_mul_inv]
  · field_simp [hκ1, hκ2]
    ring

private lemma eq_zero_val_of_hasDerivAt_zero {g : ℝ → ℝ} (hg : ∀ t, HasDerivAt g 0 t) (t : ℝ) :
    g t = g 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg s)
    ((continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)).intervalIntegrable 0 t)
  rw [intervalIntegral.integral_zero] at h
  linarith

/-- **Manley–Rowe first integrals and invariant band** (`prop:triad_basic_2`, `eq:triad_MR_2`):
for $\kappa_0, \kappa_1, \kappa_2 \ne 0$, along any solution $z(t)$ of the real three-wave system
`triadPolyField κ`, both $I_{13}^\kappa(z(t))$ and $I_{23}^\kappa(z(t))$ have zero derivative
and remain constant, and every spectral band $K_\kappa$ is forward and backward invariant. -/
theorem triad_first_integrals {κ : Fin 3 → ℝ} (hκ0 : κ 0 ≠ 0) (hκ1 : κ 1 ≠ 0) (hκ2 : κ 2 ≠ 0)
    {z : ℝ → Fin 6 → ℝ}
    (hz : ∀ t, HasDerivAt z (polyVecFieldEval (triadPolyField κ) (z t)) t) :
    (∀ t, HasDerivAt (fun s ↦ triadIntegral13 κ (z s)) 0 t) ∧
    (∀ t, HasDerivAt (fun s ↦ triadIntegral23 κ (z s)) 0 t) ∧
    (∀ t, triadIntegral13 κ (z t) = triadIntegral13 κ (z 0)) ∧
    (∀ t, triadIntegral23 κ (z t) = triadIntegral23 κ (z 0)) ∧
    (∀ a₁ b₁ a₂ b₂ δ, z 0 ∈ triadBandDomain κ a₁ b₁ a₂ b₂ δ →
      ∀ t, z t ∈ triadBandDomain κ a₁ b₁ a₂ b₂ δ) := by
  have hd13 : ∀ t, HasDerivAt (fun s ↦ triadIntegral13 κ (z s)) 0 t :=
    hasDerivAt_triadIntegral13 hκ0 hκ2 hz
  have hd23 : ∀ t, HasDerivAt (fun s ↦ triadIntegral23 κ (z s)) 0 t :=
    hasDerivAt_triadIntegral23 hκ1 hκ2 hz
  have hc13 : ∀ t, triadIntegral13 κ (z t) = triadIntegral13 κ (z 0) :=
    eq_zero_val_of_hasDerivAt_zero hd13
  have hc23 : ∀ t, triadIntegral23 κ (z t) = triadIntegral23 κ (z 0) :=
    eq_zero_val_of_hasDerivAt_zero hd23
  refine ⟨hd13, hd23, hc13, hc23, fun a₁ b₁ a₂ b₂ δ hz0 t ↦ ?_⟩
  simpa only [mem_triadBandDomain_iff, hc13 t, hc23 t] using hz0

/-- **Sharpness of nonzero coupling parameters for Manley–Rowe invariants**: when $\kappa_0 = 0$
(e.g. $\kappa = (0, 1, 1)$), the totalized function $I_{13}^\kappa(z) = (z_4^2 + z_5^2) / \kappa_2$
is not conserved along the explicit global solution $z(t) = (1, 0, 0, \cos t, \sin t, 0)$. -/
theorem not_triad_first_integrals_zero_param :
    let κ : Fin 3 → ℝ := ![0, 1, 1]
    let z : ℝ → Fin 6 → ℝ := fun t ↦ ![1, 0, 0, Real.cos t, Real.sin t, 0]
    (∀ t, HasDerivAt z (polyVecFieldEval (triadPolyField κ) (z t)) t) ∧
      triadIntegral13 κ (z (Real.pi / 2)) ≠ triadIntegral13 κ (z 0) := by
  intro κ z
  refine ⟨fun t ↦ ?_, ?_⟩
  · have hpi : HasDerivAt z ![0, 0, 0, -Real.sin t, Real.cos t, 0] t := by
      rw [hasDerivAt_pi]
      intro i
      induction i using fin6_cases
      · simpa [z] using hasDerivAt_const t (1 : ℝ)
      · simpa [z] using hasDerivAt_const t (0 : ℝ)
      · simpa [z] using hasDerivAt_const t (0 : ℝ)
      · simpa [z] using Real.hasDerivAt_cos t
      · simpa [z] using Real.hasDerivAt_sin t
      · simpa [z] using hasDerivAt_const t (0 : ℝ)
    convert hpi using 1
    ext i
    induction i using fin6_cases <;>
      simp [κ, z, polyVecFieldEval_apply, triadPolyField]
  · simp [κ, z, triadIntegral13]

private lemma continuous_triadIntegral13 (κ : Fin 3 → ℝ) :
    Continuous (triadIntegral13 κ) := by
  unfold triadIntegral13
  fun_prop

private lemma continuous_triadIntegral23 (κ : Fin 3 → ℝ) :
    Continuous (triadIntegral23 κ) := by
  unfold triadIntegral23
  fun_prop

private lemma abs_le_max_one_of_sq_le {x C : ℝ} (h : x ^ 2 ≤ C) : |x| ≤ max 1 C := by
  rcases le_or_gt |x| 1 with hx | hx
  · exact hx.trans (le_max_left 1 C)
  · have hsq : |x| ≤ x ^ 2 := by
      have hpos : 0 ≤ |x| := abs_nonneg x
      nlinarith [sq_abs x]
    exact (hsq.trans h).trans (le_max_right 1 C)

/-- **Compactness of the spectral band** (`eq:triad_band_2`): for $\kappa_0, \kappa_1 \ne 0$,
$\kappa_2 > 0$, and at least one of $\kappa_0, \kappa_1$ positive (covering the positive octant
$(+,+,+)$ and the two non-explosive mixed-sign octants $(-,+,+)$ and $(+,-,+)$), the band domain
$K_\kappa \subset \mathbb{R}^6$ is compact. -/
theorem triad_band_isCompact {κ : Fin 3 → ℝ} (hκ0 : κ 0 ≠ 0) (hκ1 : κ 1 ≠ 0)
    (hκ2 : 0 < κ 2) (hκ01 : 0 < κ 0 ∨ 0 < κ 1) (a₁ b₁ a₂ b₂ δ : ℝ) :
    IsCompact (triadBandDomain κ a₁ b₁ a₂ b₂ δ) := by
  have hc13 : Continuous (triadIntegral13 κ) := continuous_triadIntegral13 κ
  have hc23 : Continuous (triadIntegral23 κ) := continuous_triadIntegral23 κ
  have hclosed : IsClosed (triadBandDomain κ a₁ b₁ a₂ b₂ δ) := by
    have hset : triadBandDomain κ a₁ b₁ a₂ b₂ δ =
        (triadIntegral13 κ ⁻¹' Ici a₁) ∩ (triadIntegral13 κ ⁻¹' Iic b₁) ∩
        (triadIntegral23 κ ⁻¹' Ici a₂) ∩ (triadIntegral23 κ ⁻¹' Iic b₂) ∩
        ((fun z ↦ |triadIntegral13 κ z - triadIntegral23 κ z|) ⁻¹' Ici δ) := by
      ext z
      simp [mem_triadBandDomain_iff, and_assoc]
    rw [hset]
    exact ((((isClosed_Ici.preimage hc13).inter (isClosed_Iic.preimage hc13)).inter
      (isClosed_Ici.preimage hc23)).inter (isClosed_Iic.preimage hc23)).inter
      (isClosed_Ici.preimage (hc13.sub hc23).abs)
  let B01 : ℝ := if 0 < κ 0 then κ 0 * b₁ else (-κ 0) * (b₂ - a₁)
  let B23 : ℝ := if 0 < κ 1 then κ 1 * b₂ else (-κ 1) * (b₁ - a₂)
  let B45 : ℝ := κ 2 * max b₁ b₂
  let R : ℝ := max 1 (max B01 (max B23 B45))
  have hR : 0 ≤ R := zero_le_one.trans (le_max_left 1 _)
  have hsub : triadBandDomain κ a₁ b₁ a₂ b₂ δ ⊆ Metric.closedBall 0 R := by
    intro z hz
    rw [mem_triadBandDomain_iff] at hz
    rcases hz with ⟨ha1, hb1, ha2, hb2, _⟩
    have h45 : z 4 ^ 2 + z 5 ^ 2 ≤ B45 := by
      rcases hκ01 with h0 | h1
      · have hnn : 0 ≤ (z 0 ^ 2 + z 1 ^ 2) / κ 0 := by positivity
        have hdiv : (z 4 ^ 2 + z 5 ^ 2) / κ 2 ≤ b₁ := by
          unfold triadIntegral13 at hb1; linarith
        have hle : z 4 ^ 2 + z 5 ^ 2 ≤ κ 2 * b₁ := by
          rw [mul_comm]; exact (div_le_iff₀ hκ2).mp hdiv
        exact hle.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hκ2.le)
      · have hnn : 0 ≤ (z 2 ^ 2 + z 3 ^ 2) / κ 1 := by positivity
        have hdiv : (z 4 ^ 2 + z 5 ^ 2) / κ 2 ≤ b₂ := by
          unfold triadIntegral23 at hb2; linarith
        have hle : z 4 ^ 2 + z 5 ^ 2 ≤ κ 2 * b₂ := by
          rw [mul_comm]; exact (div_le_iff₀ hκ2).mp hdiv
        exact hle.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hκ2.le)
    have h01 : z 0 ^ 2 + z 1 ^ 2 ≤ B01 := by
      by_cases h0 : 0 < κ 0
      · simp only [B01, h0, ↓reduceIte]
        have hnn : 0 ≤ (z 4 ^ 2 + z 5 ^ 2) / κ 2 := by positivity
        have hdiv : (z 0 ^ 2 + z 1 ^ 2) / κ 0 ≤ b₁ := by
          unfold triadIntegral13 at hb1; linarith
        rw [mul_comm]; exact (div_le_iff₀ h0).mp hdiv
      · have h0neg : κ 0 < 0 := lt_of_le_of_ne (not_lt.mp h0) hκ0
        have h1pos : 0 < κ 1 := hκ01.resolve_left h0
        simp only [B01, h0, ↓reduceIte]
        have hnn23 : 0 ≤ (z 2 ^ 2 + z 3 ^ 2) / κ 1 := by positivity
        have hdiv45 : (z 4 ^ 2 + z 5 ^ 2) / κ 2 ≤ b₂ := by
          unfold triadIntegral23 at hb2; linarith
        have hdiv01 : (z 0 ^ 2 + z 1 ^ 2) / (-κ 0) ≤ b₂ - a₁ := by
          unfold triadIntegral13 at ha1
          rw [div_neg]
          linarith
        rw [mul_comm]
        exact (div_le_iff₀ (neg_pos.mpr h0neg)).mp hdiv01
    have h23 : z 2 ^ 2 + z 3 ^ 2 ≤ B23 := by
      by_cases h1 : 0 < κ 1
      · simp only [B23, h1, ↓reduceIte]
        have hnn : 0 ≤ (z 4 ^ 2 + z 5 ^ 2) / κ 2 := by positivity
        have hdiv : (z 2 ^ 2 + z 3 ^ 2) / κ 1 ≤ b₂ := by
          unfold triadIntegral23 at hb2; linarith
        rw [mul_comm]; exact (div_le_iff₀ h1).mp hdiv
      · have h1neg : κ 1 < 0 := lt_of_le_of_ne (not_lt.mp h1) hκ1
        have h0pos : 0 < κ 0 := hκ01.resolve_right h1
        simp only [B23, h1, ↓reduceIte]
        have hnn01 : 0 ≤ (z 0 ^ 2 + z 1 ^ 2) / κ 0 := by positivity
        have hdiv45 : (z 4 ^ 2 + z 5 ^ 2) / κ 2 ≤ b₁ := by
          unfold triadIntegral13 at hb1; linarith
        have hdiv23 : (z 2 ^ 2 + z 3 ^ 2) / (-κ 1) ≤ b₁ - a₂ := by
          unfold triadIntegral23 at ha2
          rw [div_neg]
          linarith
        rw [mul_comm]
        exact (div_le_iff₀ (neg_pos.mpr h1neg)).mp hdiv23
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
    intro i
    rw [Real.norm_eq_abs]
    induction i using fin6_cases
    · exact (abs_le_max_one_of_sq_le (by nlinarith [sq_nonneg (z 1)])).trans
        (max_le_max_left 1 (le_max_left _ _))
    · exact (abs_le_max_one_of_sq_le (by nlinarith [sq_nonneg (z 0)])).trans
        (max_le_max_left 1 (le_max_left _ _))
    · exact (abs_le_max_one_of_sq_le (by nlinarith [sq_nonneg (z 3)])).trans
        (max_le_max_left 1 ((le_max_left _ _).trans (le_max_right _ _)))
    · exact (abs_le_max_one_of_sq_le (by nlinarith [sq_nonneg (z 2)])).trans
        (max_le_max_left 1 ((le_max_left _ _).trans (le_max_right _ _)))
    · exact (abs_le_max_one_of_sq_le (by nlinarith [sq_nonneg (z 5)])).trans
        (max_le_max_left 1 ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (abs_le_max_one_of_sq_le (by nlinarith [sq_nonneg (z 4)])).trans
        (max_le_max_left 1 ((le_max_right _ _).trans (le_max_right _ _)))
  exact Metric.isCompact_of_isClosed_isBounded hclosed (Metric.isBounded_closedBall.subset hsub)

/-- For $\kappa_2 < 0$ and $(\kappa_0 < 0 \lor \kappa_1 < 0)$ with positive lower band bounds
$a_1, a_2 > 0$, at least one Manley–Rowe invariant is everywhere nonpositive, so the spectral
band $K_\kappa$ is empty. -/
theorem triad_band_eq_empty_of_neg_kappa2 {κ : Fin 3 → ℝ} (hκ2 : κ 2 < 0)
    (hκ01 : κ 0 < 0 ∨ κ 1 < 0) {a₁ b₁ a₂ b₂ δ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    triadBandDomain κ a₁ b₁ a₂ b₂ δ = ∅ := by
  ext z
  simp only [mem_triadBandDomain_iff, mem_empty_iff_false, iff_false]
  intro ⟨h1, _, h2, _, _⟩
  rcases hκ01 with h0 | h1neg
  · have : triadIntegral13 κ z ≤ 0 := by
      unfold triadIntegral13
      have hA : (z 0 ^ 2 + z 1 ^ 2) / κ 0 ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
      have hB : (z 4 ^ 2 + z 5 ^ 2) / κ 2 ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (by positivity) hκ2.le
      linarith
    linarith
  · have : triadIntegral23 κ z ≤ 0 := by
      unfold triadIntegral23
      have hA : (z 2 ^ 2 + z 3 ^ 2) / κ 1 ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (by positivity) h1neg.le
      have hB : (z 4 ^ 2 + z 5 ^ 2) / κ 2 ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (by positivity) hκ2.le
      linarith
    linarith

end BasicProperties

section Nondegeneracy

private noncomputable def polyLieDerivStep {n : ℕ} (P : Fin n → MvPolynomial (Fin n) ℝ)
    (q : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ j : Fin n, MvPolynomial.pderiv j q * P j

private lemma polyLieDerivStep_add {n : ℕ} (P : Fin n → MvPolynomial (Fin n) ℝ)
    (p q : MvPolynomial (Fin n) ℝ) :
    polyLieDerivStep P (p + q) = polyLieDerivStep P p + polyLieDerivStep P q := by
  simp [polyLieDerivStep, add_mul, Finset.sum_add_distrib]

private lemma polyLieDerivStep_mul {n : ℕ} (P : Fin n → MvPolynomial (Fin n) ℝ)
    (p q : MvPolynomial (Fin n) ℝ) :
    polyLieDerivStep P (p * q) = polyLieDerivStep P p * q + p * polyLieDerivStep P q := by
  simp only [polyLieDerivStep, MvPolynomial.pderiv_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma polyLieDerivStep_C_mul {n : ℕ} (P : Fin n → MvPolynomial (Fin n) ℝ)
    (c : ℝ) (q : MvPolynomial (Fin n) ℝ) :
    polyLieDerivStep P (MvPolynomial.C c * q) = MvPolynomial.C c * polyLieDerivStep P q := by
  simp [polyLieDerivStep, mul_assoc, Finset.mul_sum]

private noncomputable def polyIterLie {n : ℕ} (P : Fin n → MvPolynomial (Fin n) ℝ) :
    ℕ → Fin n → MvPolynomial (Fin n) ℝ
  | 0 => fun i ↦ MvPolynomial.X i
  | m + 1 => fun i ↦ polyLieDerivStep P (polyIterLie P m i)

private lemma differentiable_eval_mvPolynomial {n : ℕ} (q : MvPolynomial (Fin n) ℝ) :
    Differentiable ℝ (fun x : Fin n → ℝ ↦ MvPolynomial.eval x q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact differentiable_const a
  | add p q ihp ihq =>
    simp only [MvPolynomial.eval_add]
    exact ihp.add ihq
  | mul_X p k ihp =>
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    exact ihp.mul (ContinuousLinearMap.proj (R := ℝ) k : (Fin n → ℝ) →L[ℝ] ℝ).differentiable

private lemma coordDeriv_eval_mvPolynomial {n : ℕ} (j : Fin n) (q : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) :
    MultiIndex.coordDeriv ℝ j (fun y : Fin n → ℝ ↦ MvPolynomial.eval y q) x =
      MvPolynomial.eval x (MvPolynomial.pderiv j q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero]
    exact ODE.coordDeriv_const a j x
  | add p q ihp ihq =>
    simp only [map_add]
    rw [ODE.coordDeriv_add (differentiable_eval_mvPolynomial p x)
      (differentiable_eval_mvPolynomial q x), ihp, ihq]
  | mul_X p k ihp =>
    have hproj : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ y k) x :=
      (ContinuousLinearMap.proj (R := ℝ) k : (Fin n → ℝ) →L[ℝ] ℝ).differentiableAt
    simp only [MvPolynomial.eval_X, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X, map_add, map_mul]
    rw [ODE.coordDeriv_mul (differentiable_eval_mvPolynomial p x) hproj, ihp, ODE.coordDeriv_proj]
    by_cases h : k = j <;> simp [h]

private lemma fderiv_polyVecFieldEval_apply {n : ℕ} (G : Fin n → MvPolynomial (Fin n) ℝ)
    (x w : Fin n → ℝ) (i : Fin n) :
    fderiv ℝ (polyVecFieldEval G) x w i =
      ∑ j : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv j (G i)) * w j := by
  let p : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hg : DifferentiableAt ℝ (polyVecFieldEval G) x :=
    differentiableAt_pi.mpr fun a ↦ differentiable_eval_mvPolynomial (G a) x
  have hcomp : fderiv ℝ (fun y ↦ MvPolynomial.eval y (G i)) x =
      p.comp (fderiv ℝ (polyVecFieldEval G) x) :=
    (p.hasFDerivAt.comp x hg.hasFDerivAt).fderiv
  have hval : fderiv ℝ (polyVecFieldEval G) x w i = p (fderiv ℝ (polyVecFieldEval G) x w) := rfl
  rw [hval, ← ContinuousLinearMap.comp_apply, ← hcomp, ODE.fderiv_apply_eq_sum_coordDeriv_real]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coordDeriv_eval_mvPolynomial]

private lemma autonomousJet_polyVecFieldEval {n : ℕ} (P : Fin n → MvPolynomial (Fin n) ℝ)
    (m : ℕ) (x : Fin n → ℝ) :
    ODE.autonomousJet (polyVecFieldEval P) m x = polyVecFieldEval (polyIterLie P m) x := by
  induction m generalizing x with
  | zero =>
    ext i
    simp [ODE.autonomousJet_zero, polyIterLie]
  | succ m ih =>
    have hfun : ODE.autonomousJet (polyVecFieldEval P) m = polyVecFieldEval (polyIterLie P m) :=
      funext ih
    ext i
    rw [ODE.autonomousJet_succ, hfun, fderiv_polyVecFieldEval_apply]
    simp [polyIterLie, polyLieDerivStep, map_sum, map_mul]

private def vec6 {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) : Fin 6 → α :=
  fun i ↦ match i with
    | 0 => a₀
    | 1 => a₁
    | 2 => a₂
    | 3 => a₃
    | 4 => a₄
    | 5 => a₅

@[simp] private lemma vec6_zero {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    vec6 a₀ a₁ a₂ a₃ a₄ a₅ 0 = a₀ := rfl

@[simp] private lemma vec6_one {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    vec6 a₀ a₁ a₂ a₃ a₄ a₅ 1 = a₁ := rfl

@[simp] private lemma vec6_two {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    vec6 a₀ a₁ a₂ a₃ a₄ a₅ 2 = a₂ := rfl

@[simp] private lemma vec6_three {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    vec6 a₀ a₁ a₂ a₃ a₄ a₅ 3 = a₃ := rfl

@[simp] private lemma vec6_four {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    vec6 a₀ a₁ a₂ a₃ a₄ a₅ 4 = a₄ := rfl

@[simp] private lemma vec6_five {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    vec6 a₀ a₁ a₂ a₃ a₄ a₅ 5 = a₅ := rfl

private noncomputable def triadUnitField : Fin 6 → MvPolynomial (Fin 6) ℝ :=
  vec6
    (MvPolynomial.X 2 * MvPolynomial.X 5 - MvPolynomial.X 3 * MvPolynomial.X 4)
    (-(MvPolynomial.X 2 * MvPolynomial.X 4 + MvPolynomial.X 3 * MvPolynomial.X 5))
    (MvPolynomial.X 0 * MvPolynomial.X 5 - MvPolynomial.X 1 * MvPolynomial.X 4)
    (-(MvPolynomial.X 0 * MvPolynomial.X 4 + MvPolynomial.X 1 * MvPolynomial.X 5))
    (MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 1 * MvPolynomial.X 2)
    (-(MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 * MvPolynomial.X 3))

private noncomputable def triadModeDiff : Fin 6 → MvPolynomial (Fin 6) ℝ :=
  let r1 := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
  let r2 := MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2
  let r3 := MvPolynomial.X 4 ^ 2 + MvPolynomial.X 5 ^ 2
  vec6 (r3 - r2) (r3 - r2) (r3 - r1) (r3 - r1) (-(r1 + r2)) (-(r1 + r2))

private noncomputable def triadCubicJ : MvPolynomial (Fin 6) ℝ :=
  MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 5 -
    MvPolynomial.X 0 * MvPolynomial.X 3 * MvPolynomial.X 4 -
    MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 4 -
    MvPolynomial.X 1 * MvPolynomial.X 3 * MvPolynomial.X 5

private noncomputable def triadQuarticS : MvPolynomial (Fin 6) ℝ :=
  let r1 := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
  let r2 := MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2
  let r3 := MvPolynomial.X 4 ^ 2 + MvPolynomial.X 5 ^ 2
  r2 * r3 + r1 * r3 - r1 * r2

private noncomputable def triadQuadT : MvPolynomial (Fin 6) ℝ :=
  (MvPolynomial.X 4 ^ 2 + MvPolynomial.X 5 ^ 2) -
    (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) -
    (MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2)

private lemma triadPolyField_testParam_eq :
    triadPolyField triadTestParam = fun i ↦ MvPolynomial.C (1 / 3 : ℝ) * triadUnitField i := by
  ext i
  induction i using fin6_cases
  · simp [triadPolyField, triadTestParam, triadUnitField]
  · simp [triadPolyField, triadTestParam, triadUnitField]; ring
  · simp [triadPolyField, triadTestParam, triadUnitField]
  · simp [triadPolyField, triadTestParam, triadUnitField]; ring
  · simp [triadPolyField, triadTestParam, triadUnitField]
  · simp [triadPolyField, triadTestParam, triadUnitField]; ring

private lemma lieStep_X (i : Fin 6) :
    polyLieDerivStep (triadPolyField triadTestParam) (MvPolynomial.X i) =
      MvPolynomial.C (1 / 3 : ℝ) * triadUnitField i := by
  rw [triadPolyField_testParam_eq]
  induction i using fin6_cases <;>
    simp [polyLieDerivStep, Fin.sum_univ_six, MvPolynomial.pderiv_X, triadUnitField]

private lemma lieStep_unitField (i : Fin 6) :
    polyLieDerivStep (triadPolyField triadTestParam) (triadUnitField i) =
      MvPolynomial.C (1 / 3 : ℝ) * (triadModeDiff i * MvPolynomial.X i) := by
  rw [triadPolyField_testParam_eq]
  induction i using fin6_cases <;>
    · simp only [polyLieDerivStep, Fin.sum_univ_six, triadUnitField, triadModeDiff,
        vec6_zero, vec6_one, vec6_two, vec6_three, vec6_four, vec6_five,
        map_neg, map_add, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
        Pi.single_apply, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero, zero_add]
      ring

private lemma lieStep_modeDiff (i : Fin 6) :
    polyLieDerivStep (triadPolyField triadTestParam) (triadModeDiff i) =
      MvPolynomial.C (-4 / 3 : ℝ) * triadCubicJ := by
  rw [triadPolyField_testParam_eq,
    show MvPolynomial.C (-4 / 3 : ℝ) = MvPolynomial.C (1 / 3 : ℝ) * (-4) by
      rw [show (-4 : MvPolynomial (Fin 6) ℝ) = MvPolynomial.C (-4 : ℝ) by
        rw [map_neg, map_ofNat MvPolynomial.C 4], ← MvPolynomial.C_mul]; norm_num]
  induction i using fin6_cases <;>
    · simp only [polyLieDerivStep, Fin.sum_univ_six, triadModeDiff, triadUnitField, triadCubicJ,
        sq, vec6_zero, vec6_one, vec6_two, vec6_three, vec6_four, vec6_five,
        map_neg, map_add, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
        Pi.single_apply, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero, zero_add]
      ring

private lemma lieStep_cubicJ :
    polyLieDerivStep (triadPolyField triadTestParam) triadCubicJ =
      MvPolynomial.C (1 / 3 : ℝ) * triadQuarticS := by
  rw [triadPolyField_testParam_eq]
  simp only [polyLieDerivStep, Fin.sum_univ_six, triadCubicJ, triadUnitField, triadQuarticS,
    sq, vec6_zero, vec6_one, vec6_two, vec6_three, vec6_four, vec6_five,
    map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
    Pi.single_apply, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero, zero_add]
  ring

private lemma lieStep_quarticS :
    polyLieDerivStep (triadPolyField triadTestParam) triadQuarticS =
      MvPolynomial.C (4 / 3 : ℝ) * (triadQuadT * triadCubicJ) := by
  rw [triadPolyField_testParam_eq,
    show MvPolynomial.C (4 / 3 : ℝ) = MvPolynomial.C (1 / 3 : ℝ) * 4 by
      rw [show (4 : MvPolynomial (Fin 6) ℝ) = MvPolynomial.C (4 : ℝ) by
        rw [map_ofNat MvPolynomial.C 4], ← MvPolynomial.C_mul]; norm_num]
  simp only [polyLieDerivStep, Fin.sum_univ_six, triadQuarticS, triadUnitField, triadQuadT,
    triadCubicJ, sq, vec6_zero, vec6_one, vec6_two, vec6_three, vec6_four, vec6_five,
    map_add, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
    Pi.single_apply, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero, zero_add]
  ring

private lemma lieStep_quadT :
    polyLieDerivStep (triadPolyField triadTestParam) triadQuadT =
      MvPolynomial.C (-2 : ℝ) * triadCubicJ := by
  rw [triadPolyField_testParam_eq,
    show MvPolynomial.C (-2 : ℝ) = MvPolynomial.C (1 / 3 : ℝ) * (-6) by
      rw [show (-6 : MvPolynomial (Fin 6) ℝ) = MvPolynomial.C (-6 : ℝ) by
        rw [map_neg, map_ofNat MvPolynomial.C 6], ← MvPolynomial.C_mul]; norm_num]
  simp only [polyLieDerivStep, Fin.sum_univ_six, triadQuadT, triadUnitField, triadCubicJ,
    sq, vec6_zero, vec6_one, vec6_two, vec6_three, vec6_four, vec6_five,
    map_add, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
    Pi.single_apply, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero, zero_add]
  ring

private lemma polyIterLie_one (i : Fin 6) :
    polyIterLie (triadPolyField triadTestParam) 1 i =
      MvPolynomial.C (1 / 3 : ℝ) * triadUnitField i :=
  lieStep_X i

private lemma polyIterLie_two (i : Fin 6) :
    polyIterLie (triadPolyField triadTestParam) 2 i =
      MvPolynomial.C (1 / 9 : ℝ) * (triadModeDiff i * MvPolynomial.X i) := by
  rw [polyIterLie]
  dsimp only
  rw [polyIterLie_one, polyLieDerivStep_C_mul, lieStep_unitField, ← mul_assoc, ← MvPolynomial.C_mul]
  rw [show (1 / 3 : ℝ) * (1 / 3) = 1 / 9 by norm_num]

private lemma polyIterLie_three_alg {R : Type*} [CommRing R] (c₁ c₂ c₃ d₁ d₂ : R)
    (hc₁ : c₁ * c₂ = d₁) (hc₂ : c₁ * c₃ = d₂) (D J F X : R) :
    c₁ * (c₂ * J * X + D * (c₃ * F)) = d₁ * (J * X) + d₂ * (D * F) := by
  subst d₁ d₂
  ring

private lemma polyIterLie_three (i : Fin 6) :
    polyIterLie (triadPolyField triadTestParam) 3 i =
      MvPolynomial.C (-4 / 27 : ℝ) * (triadCubicJ * MvPolynomial.X i) +
        MvPolynomial.C (1 / 27 : ℝ) * (triadModeDiff i * triadUnitField i) := by
  rw [polyIterLie]
  dsimp only
  rw [polyIterLie_two, polyLieDerivStep_C_mul, polyLieDerivStep_mul,
    lieStep_modeDiff, lieStep_X]
  exact polyIterLie_three_alg _ _ _ _ _
    (by rw [← MvPolynomial.C_mul]; norm_num)
    (by rw [← MvPolynomial.C_mul]; norm_num) _ _ _ _

private lemma polyIterLie_four_alg {R : Type*} [CommRing R] (c₁ c₂ c₃ c₄ d₁ d₂ d₃ : R)
    (hc₁ : c₁ * c₃ = d₁) (hc₂ : c₁ * c₃ + c₂ * c₄ = d₂) (hc₃ : c₂ * c₃ = d₃) (D J S F X : R) :
    c₁ * (c₃ * S * X + J * (c₃ * F)) + c₂ * (c₄ * J * F + D * (c₃ * (D * X))) =
      d₁ * (S * X) + d₂ * (J * F) + d₃ * (D ^ 2 * X) := by
  subst d₁ d₂ d₃
  ring

private lemma polyIterLie_four (i : Fin 6) :
    polyIterLie (triadPolyField triadTestParam) 4 i =
      MvPolynomial.C (-4 / 81 : ℝ) * (triadQuarticS * MvPolynomial.X i) +
        MvPolynomial.C (-8 / 81 : ℝ) * (triadCubicJ * triadUnitField i) +
        MvPolynomial.C (1 / 81 : ℝ) * (triadModeDiff i ^ 2 * MvPolynomial.X i) := by
  rw [polyIterLie]
  dsimp only
  rw [polyIterLie_three, polyLieDerivStep_add, polyLieDerivStep_C_mul,
    polyLieDerivStep_C_mul, polyLieDerivStep_mul, polyLieDerivStep_mul, lieStep_cubicJ,
    lieStep_X, lieStep_modeDiff, lieStep_unitField]
  exact polyIterLie_four_alg _ _ _ _ _ _ _
    (by rw [← MvPolynomial.C_mul]; norm_num)
    (by simp only [← MvPolynomial.C_mul, ← MvPolynomial.C_add]; norm_num)
    (by rw [← MvPolynomial.C_mul]; norm_num) _ _ _ _ _

private lemma polyIterLie_five_alg {R : Type*} [CommRing R]
    (a₁ a₂ a₃ b₁ b₂ b₃ e₁ e₂ e₃ : R)
    (he₁ : a₁ * b₁ = e₁) (he₁' : a₂ * b₂ + a₃ * (2 * b₃) = e₁)
    (he₂ : a₁ * b₂ + a₂ * b₂ = e₂)
    (he₃ : a₃ * b₂ = e₃) (T D J S F X : R) :
    a₁ * (b₁ * (T * J) * X + S * (b₂ * F)) +
      a₂ * (b₂ * S * F + J * (b₂ * (D * X))) +
      a₃ * ((b₃ * J * D + D * (b₃ * J)) * X + D * D * (b₂ * F)) =
      e₁ * ((T + D) * (J * X)) + e₂ * (S * F) + e₃ * (D ^ 2 * F) := by
  subst e₁ e₂ e₃
  have h13 : a₃ * (2 * b₃) = a₁ * b₁ - a₂ * b₂ := eq_sub_of_add_eq' he₁'
  calc
    a₁ * (b₁ * (T * J) * X + S * (b₂ * F)) +
        a₂ * (b₂ * S * F + J * (b₂ * (D * X))) +
        a₃ * ((b₃ * J * D + D * (b₃ * J)) * X + D * D * (b₂ * F))
      = a₁ * b₁ * (T * (J * X)) + (a₂ * b₂ + a₃ * (2 * b₃)) * (D * (J * X)) +
          (a₁ * b₂ + a₂ * b₂) * (S * F) + a₃ * b₂ * (D ^ 2 * F) := by ring
    _ = a₁ * b₁ * ((T + D) * (J * X)) + (a₁ * b₂ + a₂ * b₂) * (S * F) +
          a₃ * b₂ * (D ^ 2 * F) := by rw [he₁']; ring

private lemma polyIterLie_five (i : Fin 6) :
    polyIterLie (triadPolyField triadTestParam) 5 i =
      MvPolynomial.C (-16 / 243 : ℝ) * ((triadQuadT + triadModeDiff i) *
          (triadCubicJ * MvPolynomial.X i)) +
        MvPolynomial.C (-12 / 243 : ℝ) * (triadQuarticS * triadUnitField i) +
        MvPolynomial.C (1 / 243 : ℝ) * (triadModeDiff i ^ 2 * triadUnitField i) := by
  rw [polyIterLie]
  dsimp only
  rw [polyIterLie_four, polyLieDerivStep_add, polyLieDerivStep_add,
    polyLieDerivStep_C_mul, polyLieDerivStep_C_mul, polyLieDerivStep_C_mul,
    polyLieDerivStep_mul, polyLieDerivStep_mul, polyLieDerivStep_mul, sq, polyLieDerivStep_mul,
    lieStep_quarticS, lieStep_X, lieStep_cubicJ, lieStep_unitField, lieStep_modeDiff]
  conv_rhs => rw [← sq]
  exact polyIterLie_five_alg
    (MvPolynomial.C (-4 / 81 : ℝ)) (MvPolynomial.C (-8 / 81 : ℝ)) (MvPolynomial.C (1 / 81 : ℝ))
    (MvPolynomial.C (4 / 3 : ℝ)) (MvPolynomial.C (1 / 3 : ℝ)) (MvPolynomial.C (-4 / 3 : ℝ))
    (MvPolynomial.C (-16 / 243 : ℝ)) (MvPolynomial.C (-12 / 243 : ℝ))
    (MvPolynomial.C (1 / 243 : ℝ))
    (by rw [← MvPolynomial.C_mul]; norm_num)
    (by rw [show (2 : MvPolynomial (Fin 6) ℝ) = MvPolynomial.C (2 : ℝ) by
          rw [map_ofNat MvPolynomial.C 2]]
        simp only [← MvPolynomial.C_mul, ← MvPolynomial.C_add]; norm_num)
    (by simp only [← MvPolynomial.C_mul, ← MvPolynomial.C_add]; norm_num)
    (by rw [← MvPolynomial.C_mul]; norm_num)
    triadQuadT (triadModeDiff i) triadCubicJ triadQuarticS (triadUnitField i) (MvPolynomial.X i)

private lemma polyIterLie_six_alg {R : Type*} [CommRing R]
    (a₁ a₂ a₃ b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ c₅ c₆ : R)
    (hc₁ : a₁ * (b₁ + b₄) = c₁)
    (hc₂ : a₁ * b₂ = c₂)
    (hc₃ : a₁ * b₂ + a₂ * b₂ = c₃)
    (hc₄ : a₁ * b₂ + a₂ * b₃ = c₄)
    (hc₅ : a₁ * b₂ + a₃ * (2 * b₄) = c₅)
    (hc₆ : a₃ * b₂ = c₆)
    (T D J S F X : R) :
    a₁ * ((b₁ * J + b₄ * J) * (J * X) +
        (T + D) * (b₂ * S * X + J * (b₂ * F))) +
      a₂ * (b₃ * (T * J) * F + S * (b₂ * (D * X))) +
      a₃ * (((b₄ * J * D + D * (b₄ * J)) * F) + D * D * (b₂ * (D * X))) =
      c₁ * (J ^ 2 * X) + c₂ * (T * (S * X)) + c₃ * (D * (S * X)) +
        c₄ * (T * (J * F)) + c₅ * (D * (J * F)) + c₆ * (D ^ 3 * X) := by
  subst c₁ c₂ c₃ c₄ c₅ c₆
  ring

private lemma polyIterLie_six (i : Fin 6) :
    polyIterLie (triadPolyField triadTestParam) 6 i =
      MvPolynomial.C (160 / 729 : ℝ) * (triadCubicJ ^ 2 * MvPolynomial.X i) +
        MvPolynomial.C (-16 / 729 : ℝ) *
          (triadQuadT * (triadQuarticS * MvPolynomial.X i)) +
        MvPolynomial.C (-28 / 729 : ℝ) *
          (triadModeDiff i * (triadQuarticS * MvPolynomial.X i)) +
        MvPolynomial.C (-64 / 729 : ℝ) *
          (triadQuadT * (triadCubicJ * triadUnitField i)) +
        MvPolynomial.C (-24 / 729 : ℝ) *
          (triadModeDiff i * (triadCubicJ * triadUnitField i)) +
        MvPolynomial.C (1 / 729 : ℝ) * (triadModeDiff i ^ 3 * MvPolynomial.X i) := by
  rw [polyIterLie]
  dsimp only
  rw [polyIterLie_five, polyLieDerivStep_add, polyLieDerivStep_add,
    polyLieDerivStep_C_mul, polyLieDerivStep_C_mul, polyLieDerivStep_C_mul,
    polyLieDerivStep_mul, polyLieDerivStep_add, polyLieDerivStep_mul,
    polyLieDerivStep_mul, sq, polyLieDerivStep_mul, polyLieDerivStep_mul,
    lieStep_quadT, lieStep_modeDiff, lieStep_cubicJ, lieStep_X, lieStep_quarticS,
    lieStep_unitField]
  exact polyIterLie_six_alg
    (MvPolynomial.C (-16 / 243 : ℝ)) (MvPolynomial.C (-12 / 243 : ℝ))
    (MvPolynomial.C (1 / 243 : ℝ))
    (MvPolynomial.C (-2 : ℝ)) (MvPolynomial.C (1 / 3 : ℝ))
    (MvPolynomial.C (4 / 3 : ℝ)) (MvPolynomial.C (-4 / 3 : ℝ))
    (MvPolynomial.C (160 / 729 : ℝ)) (MvPolynomial.C (-16 / 729 : ℝ))
    (MvPolynomial.C (-28 / 729 : ℝ)) (MvPolynomial.C (-64 / 729 : ℝ))
    (MvPolynomial.C (-24 / 729 : ℝ)) (MvPolynomial.C (1 / 729 : ℝ))
    (by simp only [← MvPolynomial.C_add, ← MvPolynomial.C_mul]; norm_num)
    (by rw [← MvPolynomial.C_mul]; norm_num)
    (by simp only [← MvPolynomial.C_mul, ← MvPolynomial.C_add]; norm_num)
    (by simp only [← MvPolynomial.C_mul, ← MvPolynomial.C_add]; norm_num)
    (by rw [show (2 : MvPolynomial (Fin 6) ℝ) = MvPolynomial.C (2 : ℝ) by
          rw [map_ofNat MvPolynomial.C 2]]
        simp only [← MvPolynomial.C_mul, ← MvPolynomial.C_add]; norm_num)
    (by rw [← MvPolynomial.C_mul]; norm_num)
    triadQuadT (triadModeDiff i) triadCubicJ triadQuarticS (triadUnitField i) (MvPolynomial.X i)

private def triadWitnessIntMat : Matrix (Fin 6) (Fin 6) ℤ :=
  vec6
    (vec6 (-486)   2916   6696  (-61236)  372264  (-1949344))
    (vec6 (-9477)  5832  (-20628) (-324072) 2756748 (-11873088))
    (vec6 (-972)   13608  19872 (-122508) 1210128  (-8023472))
    (vec6 (-4131)  18144  8856  (-230544) 2219844 (-13804096))
    (vec6 2430  (-12150)  35100 (-208800) (-567600)   8928800)
    (vec6 1215  (-14580)  47790 (-290880) (-270360)  10006720)

private def triadWitnessUpper : Matrix (Fin 6) (Fin 6) ℤ :=
  vec6
    (vec6 (-1) (-6) 108  138404 48011084   196419020)
    (vec6   0  (-1)  80   16556 (-9189120) (-461608212))
    (vec6   0    0 (-27) (-19881) (-1829052) 67919940)
    (vec6   0    0    0  (-2484)    69120    6338196)
    (vec6   0    0    0       0    178929   (-746415))
    (vec6   0    0    0       0         0   (-847827))

private def triadWitnessLower : Matrix (Fin 6) (Fin 6) ℤ :=
  vec6
    (vec6    486      0        0          0           0           0)
    (vec6   9477  51030        0          0           0           0)
    (vec6    972 (-7776)  447120          0           0           0)
    (vec6   4131   6642   766260  125250300           0           0)
    (vec6 (-2430) (-2430) (-1657260) (-43997580) 48122660520    0)
    (vec6 (-1215)  7290 (-2325510) (-300792690) 36419571540 88969682340)

private lemma triadWitnessIntMat_mul_upper :
    triadWitnessIntMat * triadWitnessUpper = triadWitnessLower := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_six]
  induction i using fin6_cases <;> induction j using fin6_cases <;>
    · simp only [triadWitnessIntMat, triadWitnessUpper, triadWitnessLower,
        vec6_zero, vec6_one, vec6_two, vec6_three, vec6_four, vec6_five]
      norm_num

private lemma triadWitnessIntMat_det_ne_zero : triadWitnessIntMat.det ≠ 0 := by
  have hU_tri : triadWitnessUpper.IsUpperTriangular := by decide
  have hL_tri : triadWitnessLower.IsLowerTriangular := by decide
  have hdet : triadWitnessIntMat.det * triadWitnessUpper.det = triadWitnessLower.det := by
    rw [← Matrix.det_mul, triadWitnessIntMat_mul_upper]
  rw [Matrix.det_of_isUpperTriangular hU_tri,
    Matrix.det_of_isLowerTriangular triadWitnessLower hL_tri,
    Fin.prod_univ_six, Fin.prod_univ_six] at hdet
  simp only [triadWitnessUpper, triadWitnessLower,
    vec6_zero, vec6_one, vec6_two, vec6_three, vec6_four, vec6_five] at hdet
  omega

private lemma eval_triadTestPoint_helpers :
    MvPolynomial.eval triadTestPoint triadCubicJ = -80 ∧
    MvPolynomial.eval triadTestPoint triadQuarticS = 1705 ∧
    MvPolynomial.eval triadTestPoint triadQuadT = 31 ∧
    (∀ i : Fin 6, MvPolynomial.eval triadTestPoint (triadModeDiff i) =
      vec6 36 36 56 56 (-30) (-30) i) ∧
    (∀ i : Fin 6, MvPolynomial.eval triadTestPoint (triadUnitField i) =
      vec6 (-2) (-39) (-4) (-17) 10 5 i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [triadCubicJ, triadTestPoint]; norm_num
  · simp [triadQuarticS, triadTestPoint]; norm_num
  · simp [triadQuadT, triadTestPoint]; norm_num
  · intro i
    induction i using fin6_cases <;>
      · simp [triadModeDiff, triadTestPoint]; norm_num
  · intro i
    induction i using fin6_cases <;>
      · simp [triadUnitField, triadTestPoint]; norm_num

private lemma observabilityMatrix_testPoint_eq :
    observabilityMatrix (triadPolyField triadTestParam) triadTestPoint =
      (1 / 729 : ℝ) • triadWitnessIntMat.map (algebraMap ℤ ℝ) := by
  obtain ⟨hJ, hS, hT, hD, hF⟩ := eval_triadTestPoint_helpers
  ext i k
  simp only [observabilityMatrix_apply, autonomousJet_polyVecFieldEval, polyVecFieldEval_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  induction k using fin6_cases
  · rw [show ((0 : Fin 6).1 + 1) = 1 from rfl]
    simp only [polyIterLie_one, map_mul, MvPolynomial.eval_C, hF]
    induction i using fin6_cases <;>
      · simp only [triadWitnessIntMat, vec6_zero, vec6_one, vec6_two, vec6_three, vec6_four,
          vec6_five]; norm_num
  · rw [show ((1 : Fin 6).1 + 1) = 2 from rfl]
    simp only [polyIterLie_two, map_mul, MvPolynomial.eval_C, hD]
    induction i using fin6_cases <;>
      · simp only [triadWitnessIntMat, triadTestPoint, vec6_zero, vec6_one, vec6_two, vec6_three,
          vec6_four, vec6_five]; norm_num
  · rw [show ((2 : Fin 6).1 + 1) = 3 from rfl]
    simp only [polyIterLie_three, map_add, map_mul, MvPolynomial.eval_C, hJ, hD, hF]
    induction i using fin6_cases <;>
      · simp only [triadWitnessIntMat, triadTestPoint, vec6_zero, vec6_one, vec6_two, vec6_three,
          vec6_four, vec6_five]; norm_num
  · rw [show ((3 : Fin 6).1 + 1) = 4 from rfl]
    simp only [polyIterLie_four, map_add, map_mul, map_pow, MvPolynomial.eval_C, hS, hJ, hD, hF]
    induction i using fin6_cases <;>
      · simp only [triadWitnessIntMat, triadTestPoint, vec6_zero, vec6_one, vec6_two, vec6_three,
          vec6_four, vec6_five]; norm_num
  · rw [show ((4 : Fin 6).1 + 1) = 5 from rfl]
    simp only [polyIterLie_five, map_add, map_mul, map_pow, MvPolynomial.eval_C, hT, hD, hJ, hS, hF]
    induction i using fin6_cases <;>
      · simp only [triadWitnessIntMat, triadTestPoint, vec6_zero, vec6_one, vec6_two, vec6_three,
          vec6_four, vec6_five]; norm_num
  · rw [show ((5 : Fin 6).1 + 1) = 6 from rfl]
    simp only [polyIterLie_six, map_add, map_mul, map_pow, MvPolynomial.eval_C,
      hJ, hT, hD, hS, hF]
    induction i using fin6_cases <;>
      · simp only [triadWitnessIntMat, triadTestPoint, vec6_zero, vec6_one, vec6_two, vec6_three,
          vec6_four, vec6_five]; norm_num

/-- **Nondegeneracy at the test point** (`eq:triad_test_point_2`–`eq:triad_delta_value_2`):
at $z_* = (1, 2, 3, 4, 5, 6)$ and $\kappa^0 = (1/3, 1/3, 1/3)$, the observability determinant
$Q(z_*, \kappa^0) = \det M(z_*, \kappa^0)$ is nonzero. -/
theorem triad_test_point_nondegenerate :
    observabilityDet (triadPolyField triadTestParam) triadTestPoint ≠ 0 := by
  have hmap : (triadWitnessIntMat.map (algebraMap ℤ ℝ)).det =
      algebraMap ℤ ℝ triadWitnessIntMat.det :=
    (RingHom.map_det (algebraMap ℤ ℝ) triadWitnessIntMat).symm
  rw [observabilityDet_def, observabilityMatrix_testPoint_eq, Matrix.det_smul,
    Fintype.card_fin, hmap]
  refine mul_ne_zero (by norm_num) ?_
  exact Int.cast_ne_zero.mpr triadWitnessIntMat_det_ne_zero

end Nondegeneracy

end Papers.arxiv_2607_00091
