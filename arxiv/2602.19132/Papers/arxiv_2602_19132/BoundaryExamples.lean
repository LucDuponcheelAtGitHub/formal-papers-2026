module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Dmitrishin, Daniel Gray, Alexander
   Stokolos, "Reciprocal Polynomials with Zeros on the Unit Circle and Derivatives of Chebyshev
   Polynomials of the Second Kind", arXiv:2602.19132, https://arxiv.org/abs/2602.19132. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2602_19132.CohnCriterion

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Trigonometric Unit-Circle Criteria and Boundary Slices

This module formalizes the general trigonometric unit-circle framework, endpoint derivative
formulas, semicircle multiplicity criterion, and boundary-slice definitions from Section 5
(`main.tex` lines 467–510) of Dmitrishin, Gray, and Stokolos (`arXiv:2602.19132`), proved in Lean
with standard axioms:

1. **Trigonometric representations and endpoint derivatives**: `trigSinSum` ($S(t)$) and
   `trigCosSum` ($C(t)$), continuity and the derivative relation
   $C(t) = \frac{2}{N + s + 1} S'(t)$, unit-circle evaluation formulas for $P(e^{it})$ and
   $P'(e^{it})$, unit-circle critical points and boundary sufficient conditions, and endpoint
   derivative formulas for $P'(1)$ and $P'(-1)$.
2. **Semicircle multiplicity criterion (`Condition A`) and boundary slices**:
   `upperOpenSemicircleRoots`, `closedUpperSemicircleMultSum`, the degree-balance criterion
   `allRootsOnUnitCircle_iff_semicircle_multiplicity`, its specialization under simple endpoints
   (`closedUpperSemicircleMultSum_eq_of_simple_endpoints`), the boundary slices `boundarySetTau`
   ($U_\tau$), `boundarySetZero` ($U_0$), and `boundarySetPi` ($U_\pi$), and injectivity and
   multiplicity bridges relating zeros of `trigSinSum` and `trigCosSum` on $(0, \pi)$ to
   `upperOpenSemicircleRoots`.

## Main declarations

* `Papers.arxiv_2602_19132.trigSinSum`, `Papers.arxiv_2602_19132.trigCosSum`,
  `Papers.arxiv_2602_19132.trigCosSum_eq_two_div_mul_deriv`
* `Papers.arxiv_2602_19132.aeval_exp_I_mul_antisymmetricReciprocalPoly`,
  `Papers.arxiv_2602_19132.aeval_exp_I_mul_derivative_antisymmetricReciprocalPoly`,
  `Papers.arxiv_2602_19132.allRootsOnUnitCircle_of_derivative_closedUnitDisk_of_unit_root`
* `Papers.arxiv_2602_19132.eval_one_derivative_antisymmetricReciprocalPoly`,
  `Papers.arxiv_2602_19132.eval_neg_one_derivative_antisymmetricReciprocalPoly_of_odd`,
  `Papers.arxiv_2602_19132.eval_neg_one_derivative_antisymmetricReciprocalPoly_of_even`
* `Papers.arxiv_2602_19132.upperOpenSemicircleRoots`,
  `Papers.arxiv_2602_19132.closedUpperSemicircleMultSum`,
  `Papers.arxiv_2602_19132.allRootsOnUnitCircle_iff_semicircle_multiplicity`,
  `Papers.arxiv_2602_19132.closedUpperSemicircleMultSum_eq_of_simple_endpoints`
* `Papers.arxiv_2602_19132.boundarySetTau`, `Papers.arxiv_2602_19132.boundarySetZero`,
  `Papers.arxiv_2602_19132.boundarySetPi`
* `Papers.arxiv_2602_19132.injOn_Ioo_exp_I_mul`,
  `Papers.arxiv_2602_19132.exp_I_mul_mem_upperOpenSemicircleRoots_iff`,
  `Papers.arxiv_2602_19132.two_le_rootMultiplicity_exp_I_mul`,
  `Papers.arxiv_2602_19132.sum_rootMultiplicity_exp_I_mul_le_upperOpenSemicircle`

## Source correspondence

* `main.tex` (`arXiv:2602.19132`, Section 5, lines 467–510):
  * Trigonometric evaluation and derivative formulas (`main.tex` lines 469, 475–490): `trigSinSum`,
    `trigCosSum`, `trigCosSum_eq_two_div_mul_deriv`,
    `aeval_exp_I_mul_antisymmetricReciprocalPoly`,
    `aeval_exp_I_mul_derivative_antisymmetricReciprocalPoly`,
    `aeval_eq_zero_of_aeval_derivative_eq_zero_of_norm_eq_one`,
    `allRootsOnUnitCircle_of_derivative_closedUnitDisk_of_unit_root`,
    `allRootsOnUnitCircle_of_derivative_closedUnitDisk_of_exists_unit_root`,
    `eval_one_derivative_antisymmetricReciprocalPoly`,
    `eval_neg_one_derivative_antisymmetricReciprocalPoly_of_odd`,
    `eval_neg_one_derivative_antisymmetricReciprocalPoly_of_even`.
  * Semicircle multiplicity criterion (`Condition A`) and boundary slices (`main.tex` lines 471,
    491–509): `upperOpenSemicircleRoots`, `closedUpperSemicircleMultSum`,
    `allRootsOnUnitCircle_iff_semicircle_multiplicity`,
    `closedUpperSemicircleMultSum_eq_of_simple_endpoints`, `boundarySetTau`, `boundarySetZero`,
    `boundarySetPi`, `mem_boundarySetZero_iff_sum`, `mem_boundarySetPi_iff_odd`,
    `mem_boundarySetPi_iff_even`, `exp_I_mul_mem_upperOpenSemicircleRoots_iff`,
    `two_le_rootMultiplicity_exp_I_mul`.

## Formalization Notes

* **Prefactor and sign conventions in $P'(e^{it})$, $P'(1)$, and $P'(-1)$ (`main.tex` lines 475,
  483, 486–489, `arXiv:2602.19132`)**:
  1. Line 475 writes an extra $i$ factor in $P'(e^{it})$, whereas differentiating $P(z)$ in $z$ and
     evaluating at $z = e^{it}$ gives
     $P'(e^{it}) = -(N + s + 1) e^{i \frac{N + s - 1}{2} t} (i S(t) + C(t))$
     (`aeval_exp_I_mul_derivative_antisymmetricReciprocalPoly`), illustrated at
     $N = 2, s = 1, \gamma = (1, 0), t = 0$ by `aeval_exp_I_mul_derivative_ne_paper_i_prefactor`.
  2. Line 483 carries that $i$ prefactor into $P'(1)$, whereas $P'(1)$ is real
     (`eval_one_derivative_antisymmetricReciprocalPoly`,
     `eval_one_derivative_ne_paper_i_prefactor`).
  3. Lines 487–488 write the opposite sign for $P'(-1)$ when $N - s$ is odd and an extra $-i$
     factor when $N - s$ is even (`eval_neg_one_derivative_antisymmetricReciprocalPoly_of_odd`,
     `eval_neg_one_derivative_antisymmetricReciprocalPoly_of_even`,
     `eval_neg_one_derivative_of_odd_ne_paper_neg`,
     `eval_neg_one_derivative_of_even_ne_paper_i_prefactor`).
* **Endpoint multiplicity hypotheses in Condition A (`main.tex` line 471, `arXiv:2602.19132`)**:
  counting complex zeros on the closed upper semicircle (`t ∈ [0, π]`) yields
  $\lfloor \frac{N + s + 3}{2} \rfloor$ when $z = 1$ is simple and $z = -1$ has multiplicity at
  most $1$ (`closedUpperSemicircleMultSum_eq_of_simple_endpoints`). At boundary points with higher
  endpoint multiplicity—for instance $N = 1, s = 1, \gamma_1 = 3$, where $P(z) = (1 - z)^3$ has all
  roots on the unit circle—the closed upper semicircle root count is $3 \ne 2$
  (`closedUpperSemicircleMultSum_ne_paper_bound_extremal_one_one`). The exact unconditional balance
  identity weights interior upper-semicircle roots by $2$:
  $m_1 + m_{-1} + 2 \sum_{z \in S^1_+} m_z = N + s + 1$
  (`allRootsOnUnitCircle_iff_semicircle_multiplicity`).
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2602_19132

noncomputable section

/-! ### Section 1: Trigonometric Representations and Endpoint Derivatives -/

/-- The trigonometric sine sum $S(t) = \sum_{j=0}^{s} (-1)^j \gamma_j \sin((\frac{N+s+1}{2} - j)t)$
associated with `antisymmetricReciprocalPoly N s γ`. -/
def trigSinSum (N s : ℕ) (γ : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (s + 1),
    (-1 : ℝ) ^ j * γ j * Real.sin ((((N + s + 1 : ℕ) : ℝ) / 2 - (j : ℝ)) * t)

/-- Definitional unfolding of `trigSinSum`. -/
theorem trigSinSum_def (N s : ℕ) (γ : ℕ → ℝ) (t : ℝ) :
    trigSinSum N s γ t =
      ∑ j ∈ Finset.range (s + 1),
        (-1 : ℝ) ^ j * γ j * Real.sin ((((N + s + 1 : ℕ) : ℝ) / 2 - (j : ℝ)) * t) := rfl

/-- The normalized trigonometric cosine sum
$C(t) = \sum_{j=0}^{s} (-1)^j \gamma_j \frac{N+s+1-2j}{N+s+1} \cos((\frac{N+s+1}{2} - j)t)$. -/
def trigCosSum (N s : ℕ) (γ : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (s + 1),
    (-1 : ℝ) ^ j * γ j *
      ((((N + s + 1 : ℕ) : ℝ) - 2 * (j : ℝ)) / ((N + s + 1 : ℕ) : ℝ)) *
      Real.cos ((((N + s + 1 : ℕ) : ℝ) / 2 - (j : ℝ)) * t)

/-- Definitional unfolding of `trigCosSum`. -/
theorem trigCosSum_def (N s : ℕ) (γ : ℕ → ℝ) (t : ℝ) :
    trigCosSum N s γ t =
      ∑ j ∈ Finset.range (s + 1),
        (-1 : ℝ) ^ j * γ j *
          ((((N + s + 1 : ℕ) : ℝ) - 2 * (j : ℝ)) / ((N + s + 1 : ℕ) : ℝ)) *
          Real.cos ((((N + s + 1 : ℕ) : ℝ) / 2 - (j : ℝ)) * t) := rfl

/-- Continuity of `t ↦ trigSinSum N s γ t`. -/
theorem continuous_trigSinSum (N s : ℕ) (γ : ℕ → ℝ) : Continuous (trigSinSum N s γ) := by
  change Continuous (fun t ↦ ∑ j ∈ Finset.range (s + 1),
    (-1 : ℝ) ^ j * γ j * Real.sin ((((N + s + 1 : ℕ) : ℝ) / 2 - (j : ℝ)) * t))
  exact continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id'))

/-- Derivative identity relating `trigCosSum` and `trigSinSum`:
`C(t) = (2 / (N + s + 1)) * deriv (trigSinSum N s γ) t`. -/
theorem trigCosSum_eq_two_div_mul_deriv (N s : ℕ) (γ : ℕ → ℝ) (t : ℝ) :
    trigCosSum N s γ t = (2 / ((N + s + 1 : ℕ) : ℝ)) * deriv (trigSinSum N s γ) t := by
  have hterm : ∀ j ∈ Finset.range (s + 1),
      HasDerivAt
        (fun u : ℝ ↦ (-1 : ℝ) ^ j * γ j *
          Real.sin ((((N + s + 1 : ℕ) : ℝ) / 2 - (j : ℝ)) * u))
        ((-1 : ℝ) ^ j * γ j *
          (Real.cos ((((N + s + 1 : ℕ) : ℝ) / 2 - (j : ℝ)) * t) *
            (((N + s + 1 : ℕ) : ℝ) / 2 - (j : ℝ)))) t := by
    intro j _
    let c : ℝ := ((N + s + 1 : ℕ) : ℝ) / 2 - (j : ℝ)
    have hlin : HasDerivAt (fun u : ℝ ↦ c * u) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    exact ((Real.hasDerivAt_sin (c * t)).comp t hlin).const_mul ((-1 : ℝ) ^ j * γ j)
  have hsum : HasDerivAt (fun u ↦ trigSinSum N s γ u)
      (∑ j ∈ Finset.range (s + 1),
        (-1 : ℝ) ^ j * γ j *
          (Real.cos ((((N + s + 1 : ℕ) : ℝ) / 2 - (j : ℝ)) * t) *
            (((N + s + 1 : ℕ) : ℝ) / 2 - (j : ℝ)))) t :=
    HasDerivAt.fun_sum hterm
  change trigCosSum N s γ t = (2 / ((N + s + 1 : ℕ) : ℝ)) * deriv (fun u ↦ trigSinSum N s γ u) t
  rw [hsum.deriv, trigCosSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hne : ((N + s + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hne]

private lemma exp_neg_I_sub_exp_I_of_real (u : ℝ) :
    Complex.exp (-Complex.I * (u : ℂ)) - Complex.exp (Complex.I * (u : ℂ)) =
      -2 * Complex.I * (Real.sin u : ℂ) := by
  have h1 : Complex.exp (-Complex.I * (u : ℂ)) = Complex.cos u - Complex.sin u * Complex.I := by
    rw [show -Complex.I * (u : ℂ) = ((-u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [Complex.cos_neg, Complex.sin_neg, sub_eq_add_neg]
  have h2 : Complex.exp (Complex.I * (u : ℂ)) = Complex.cos u + Complex.sin u * Complex.I := by
    rw [mul_comm Complex.I (u : ℂ), Complex.exp_mul_I]
  rw [h1, h2, Complex.ofReal_sin]
  ring

private lemma exp_I_add_exp_neg_I_of_real (u : ℝ) :
    Complex.exp (Complex.I * (u : ℂ)) + Complex.exp (-Complex.I * (u : ℂ)) =
      2 * (Real.cos u : ℂ) := by
  have h1 : Complex.exp (-Complex.I * (u : ℂ)) = Complex.cos u - Complex.sin u * Complex.I := by
    rw [show -Complex.I * (u : ℂ) = ((-u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [Complex.cos_neg, Complex.sin_neg, sub_eq_add_neg]
  have h2 : Complex.exp (Complex.I * (u : ℂ)) = Complex.cos u + Complex.sin u * Complex.I := by
    rw [mul_comm Complex.I (u : ℂ), Complex.exp_mul_I]
  rw [h1, h2, Complex.ofReal_cos]
  ring

/-- Trigonometric representation of `antisymmetricReciprocalPoly N s γ` on the unit circle:
$P(e^{it}) = -2 i e^{i \frac{N + s + 1}{2} t} S(t)$. -/
theorem aeval_exp_I_mul_antisymmetricReciprocalPoly (N s : ℕ) (γ : ℕ → ℝ) (t : ℝ) :
    Polynomial.aeval (Complex.exp (Complex.I * t)) (antisymmetricReciprocalPoly N s γ) =
      -2 * Complex.I * Complex.exp (Complex.I * ((((N + s + 1 : ℕ) : ℂ) / 2) * t)) *
        (trigSinSum N s γ t : ℂ) := by
  rw [aeval_antisymmetricReciprocalPoly, trigSinSum_def, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hj_le : j ≤ N + s + 1 := by omega
  let u : ℝ := (((N + s + 1 : ℕ) : ℝ) / 2 - (j : ℝ)) * t
  have hpow1 : Complex.exp (Complex.I * t) ^ j =
      Complex.exp (Complex.I * ((((N + s + 1 : ℕ) : ℂ) / 2) * t)) *
        Complex.exp (-Complex.I * (u : ℂ)) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    simp only [u, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_ofNat]
    ring
  have hpow2 : Complex.exp (Complex.I * t) ^ (N + s + 1 - j) =
      Complex.exp (Complex.I * ((((N + s + 1 : ℕ) : ℂ) / 2) * t)) *
        Complex.exp (Complex.I * (u : ℂ)) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, Nat.cast_sub hj_le]
    congr 1
    simp only [u, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_ofNat]
    ring
  rw [hpow1, hpow2, ← mul_sub, exp_neg_I_sub_exp_I_of_real u]
  simp only [u, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
  ring

/-- Trigonometric representation of the derivative of `antisymmetricReciprocalPoly N s γ` on the
unit circle when `γ 0 = 1`:
$P'(e^{it}) = -(N + s + 1) e^{i \frac{N + s - 1}{2} t} (i S(t) + C(t))$. -/
theorem aeval_exp_I_mul_derivative_antisymmetricReciprocalPoly (N s : ℕ) {γ : ℕ → ℝ}
    (hγ0 : γ 0 = 1) (t : ℝ) :
    Polynomial.aeval (Complex.exp (Complex.I * t))
        (antisymmetricReciprocalPoly N s γ).derivative =
      -((N + s + 1 : ℕ) : ℂ) *
        Complex.exp (Complex.I * ((((N : ℂ) + (s : ℂ) - 1) / 2) * t)) *
        (Complex.I * (trigSinSum N s γ t : ℂ) + (trigCosSum N s γ t : ℂ)) := by
  let E : ℂ := Complex.exp (Complex.I * ((((N : ℂ) + (s : ℂ) - 1) / 2) * t))
  let M : ℂ := ((N + s + 1 : ℕ) : ℂ)
  have hM0 : M ≠ 0 := by
    dsimp [M]; exact_mod_cast Nat.succ_ne_zero (N + s)
  have hsplit : Finset.range (s + 1) = insert 0 (Finset.Icc 1 s) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hlhs : Polynomial.aeval (Complex.exp (Complex.I * t))
      (antisymmetricReciprocalPoly N s γ).derivative =
      -M * Complex.exp (Complex.I * t) ^ (N + s) +
        ∑ j ∈ Finset.Icc 1 s, ((-1 : ℂ) ^ j * (γ j : ℂ)) *
          ((j : ℂ) * Complex.exp (Complex.I * t) ^ (j - 1) -
            ((N + s + 1 - j : ℕ) : ℂ) * Complex.exp (Complex.I * t) ^ (N + s - j)) := by
    rw [derivative_antisymmetricReciprocalPoly N s hγ0]
    simp only [map_add, map_neg, map_mul, map_sum, Polynomial.aeval_C, Polynomial.aeval_X,
      map_pow, map_sub, Complex.coe_algebraMap]
    congr 1
  have hu0 : Complex.I * (((-1 : ℝ) ^ 0 * γ 0 *
      Real.sin ((((N + s + 1 : ℕ) : ℝ) / 2 - ((0 : ℕ) : ℝ)) * t) : ℝ) : ℂ) +
      (((-1 : ℝ) ^ 0 * γ 0 *
        ((((N + s + 1 : ℕ) : ℝ) - 2 * ((0 : ℕ) : ℝ)) / ((N + s + 1 : ℕ) : ℝ)) *
        Real.cos ((((N + s + 1 : ℕ) : ℝ) / 2 - ((0 : ℕ) : ℝ)) * t) : ℝ) : ℂ) =
      Complex.exp (Complex.I * ((M / 2) * t)) := by
    let u0 : ℝ := (((N + s + 1 : ℕ) : ℝ) / 2) * t
    have hdiv : ((N + s + 1 : ℕ) : ℝ) / ((N + s + 1 : ℕ) : ℝ) = 1 :=
      div_self (by positivity)
    have hcos : Complex.cos (u0 : ℂ) = (Real.cos u0 : ℂ) := (Complex.ofReal_cos u0).symm
    have hsin : Complex.sin (u0 : ℂ) = (Real.sin u0 : ℂ) := (Complex.ofReal_sin u0).symm
    have hexp : Complex.exp (Complex.I * ((M / 2) * t)) =
        (Real.cos u0 : ℂ) + Complex.I * (Real.sin u0 : ℂ) := by
      rw [show Complex.I * ((M / 2) * t) = (u0 : ℂ) * Complex.I by
        simp only [u0, M, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
          Complex.ofReal_ofNat]; ring, Complex.exp_mul_I, hcos, hsin]
      ring
    rw [hexp]
    simp only [u0, pow_zero, one_mul, hγ0, Nat.cast_zero, mul_zero, sub_zero, hdiv, mul_one]
    ring
  have hterm0 : -M * Complex.exp (Complex.I * t) ^ (N + s) =
      -M * E * (Complex.I * (((-1 : ℝ) ^ 0 * γ 0 *
        Real.sin ((((N + s + 1 : ℕ) : ℝ) / 2 - ((0 : ℕ) : ℝ)) * t) : ℝ) : ℂ) +
        (((-1 : ℝ) ^ 0 * γ 0 *
          ((((N + s + 1 : ℕ) : ℝ) - 2 * ((0 : ℕ) : ℝ)) / ((N + s + 1 : ℕ) : ℝ)) *
          Real.cos ((((N + s + 1 : ℕ) : ℝ) / 2 - ((0 : ℕ) : ℝ)) * t) : ℝ) : ℂ)) := by
    rw [hu0, ← Complex.exp_nat_mul]
    dsimp [E, M]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hrhs : -M * E * (Complex.I * (trigSinSum N s γ t : ℂ) + (trigCosSum N s γ t : ℂ)) =
      -M * E * (Complex.I * (((-1 : ℝ) ^ 0 * γ 0 *
        Real.sin ((((N + s + 1 : ℕ) : ℝ) / 2 - ((0 : ℕ) : ℝ)) * t) : ℝ) : ℂ) +
        (((-1 : ℝ) ^ 0 * γ 0 *
          ((((N + s + 1 : ℕ) : ℝ) - 2 * ((0 : ℕ) : ℝ)) / ((N + s + 1 : ℕ) : ℝ)) *
          Real.cos ((((N + s + 1 : ℕ) : ℝ) / 2 - ((0 : ℕ) : ℝ)) * t) : ℝ) : ℂ)) +
      ∑ j ∈ Finset.Icc 1 s,
        (-M * E * (Complex.I * (((-1 : ℝ) ^ j * γ j *
          Real.sin ((((N + s + 1 : ℕ) : ℝ) / 2 - (j : ℝ)) * t) : ℝ) : ℂ)) +
        -M * E * (((-1 : ℝ) ^ j * γ j *
          ((((N + s + 1 : ℕ) : ℝ) - 2 * (j : ℝ)) / ((N + s + 1 : ℕ) : ℝ)) *
          Real.cos ((((N + s + 1 : ℕ) : ℝ) / 2 - (j : ℝ)) * t) : ℝ) : ℂ)) := by
    rw [trigSinSum_def, trigCosSum_def, hsplit, Finset.sum_insert (by simp),
      Finset.sum_insert (by simp)]
    simp only [Complex.ofReal_add, Complex.ofReal_sum, mul_add]
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    ring
  rw [hlhs]
  change _ = -M * E * (Complex.I * (trigSinSum N s γ t : ℂ) + (trigCosSum N s γ t : ℂ))
  rw [hrhs, hterm0]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  let u : ℝ := (((N + s + 1 : ℕ) : ℝ) / 2 - (j : ℝ)) * t
  have hj_le1 : 1 ≤ j := hj.1
  have hj_le2 : j ≤ N + s := by omega
  have hj_le3 : j ≤ N + s + 1 := by omega
  have hp1 : Complex.exp (Complex.I * t) ^ (j - 1) =
      E * Complex.exp (-Complex.I * (u : ℂ)) := by
    rw [← Complex.exp_nat_mul, Nat.cast_sub hj_le1]
    dsimp [E, u]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hp2 : Complex.exp (Complex.I * t) ^ (N + s - j) =
      E * Complex.exp (Complex.I * (u : ℂ)) := by
    rw [← Complex.exp_nat_mul, Nat.cast_sub hj_le2]
    dsimp [E, u]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hp1, hp2, Nat.cast_sub hj_le3]
  have hcomb :
      (j : ℂ) * (E * Complex.exp (-Complex.I * (u : ℂ))) -
        (M - (j : ℂ)) * (E * Complex.exp (Complex.I * (u : ℂ))) =
      E * ((M / 2) * (Complex.exp (-Complex.I * (u : ℂ)) - Complex.exp (Complex.I * (u : ℂ))) -
        ((M - 2 * (j : ℂ)) / 2) *
          (Complex.exp (Complex.I * (u : ℂ)) + Complex.exp (-Complex.I * (u : ℂ)))) := by
    ring
  have hM' : ((N + s + 1 : ℕ) : ℂ) - (j : ℂ) = M - (j : ℂ) := rfl
  rw [hM', hcomb, exp_neg_I_sub_exp_I_of_real u, exp_I_add_exp_neg_I_of_real u]
  change ((-1 : ℂ) ^ j * (γ j : ℂ)) *
      (E * (M / 2 * (-2 * Complex.I * (Real.sin u : ℂ)) -
        (M - 2 * (j : ℂ)) / 2 * (2 * (Real.cos u : ℂ)))) =
    -M * E * (Complex.I * (((-1 : ℝ) ^ j * γ j * Real.sin u : ℝ) : ℂ)) +
      -M * E * (((-1 : ℝ) ^ j * γ j *
        ((((N + s + 1 : ℕ) : ℝ) - 2 * (j : ℝ)) / ((N + s + 1 : ℕ) : ℝ)) * Real.cos u : ℝ) : ℂ)
  push_cast
  have hMeq : ((N : ℂ) + (s : ℂ) + 1) = M := by dsimp [M]; push_cast; ring
  rw [hMeq]
  field_simp [hM0]
  ring

/-- Concrete witness at $N = 2, s = 1, \gamma = (1, 0, \dots), t = 0$ showing that
$P'(e^{i \cdot 0}) = -4$ differs from the $-i$-multiplied trigonometric expression $-4i$. -/
theorem aeval_exp_I_mul_derivative_ne_paper_i_prefactor :
    let γ : ℕ → ℝ := fun j ↦ if j = 0 then 1 else 0
    Polynomial.aeval (Complex.exp (Complex.I * (0 : ℝ)))
        (antisymmetricReciprocalPoly 2 1 γ).derivative = (-4 : ℂ) ∧
      Polynomial.aeval (Complex.exp (Complex.I * (0 : ℝ)))
          (antisymmetricReciprocalPoly 2 1 γ).derivative ≠
        -Complex.I * ((2 + 1 + 1 : ℕ) : ℂ) *
          Complex.exp (Complex.I * ((((2 : ℂ) + (1 : ℂ) - 1) / 2) * (0 : ℝ))) *
          (Complex.I * (trigSinSum 2 1 γ 0 : ℂ) + (trigCosSum 2 1 γ 0 : ℂ)) := by
  intro γ
  have hval : Polynomial.aeval (Complex.exp (Complex.I * (0 : ℝ)))
      (antisymmetricReciprocalPoly 2 1 γ).derivative = (-4 : ℂ) := by
    rw [aeval_exp_I_mul_derivative_antisymmetricReciprocalPoly 2 1 (by simp [γ]) 0]
    simp [γ, trigSinSum_def, trigCosSum_def]
  refine ⟨hval, ?_⟩
  rw [hval]
  simp only [γ, trigSinSum_def, trigCosSum_def, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, Nat.cast_ofNat, mul_zero, Complex.ofReal_zero, Complex.exp_zero, Real.sin_zero,
    Real.cos_zero, ↓reduceIte, pow_zero, one_mul, mul_one, zero_mul, add_zero,
    Nat.reduceAdd, one_ne_zero]
  norm_num [Complex.ext_iff]

/-- On the unit circle $z = e^{it}$, $P'(e^{it}) = 0$ holds if and only if both
`trigSinSum N s γ t = 0` and `trigCosSum N s γ t = 0`. -/
theorem aeval_exp_I_mul_derivative_eq_zero_iff (N s : ℕ) {γ : ℕ → ℝ} (hγ0 : γ 0 = 1) (t : ℝ) :
    Polynomial.aeval (Complex.exp (Complex.I * t))
        (antisymmetricReciprocalPoly N s γ).derivative = 0 ↔
      trigSinSum N s γ t = 0 ∧ trigCosSum N s γ t = 0 := by
  rw [aeval_exp_I_mul_derivative_antisymmetricReciprocalPoly N s hγ0 t, mul_eq_zero, mul_eq_zero]
  have hM : -((N + s + 1 : ℕ) : ℂ) ≠ 0 := by
    exact neg_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero (N + s))
  have hexp : Complex.exp (Complex.I * ((((N : ℂ) + (s : ℂ) - 1) / 2) * t)) ≠ 0 :=
    Complex.exp_ne_zero _
  simp only [hM, hexp, false_or]
  constructor
  · intro h
    have him := congr_arg Complex.im h
    have hre := congr_arg Complex.re h
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.mul_re,
      Complex.zero_im, Complex.zero_re] at him hre
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hS, hC⟩
    rw [hS, hC]
    simp

/-- Every unit-circle critical point of `antisymmetricReciprocalPoly N s γ` is also a root. -/
theorem aeval_eq_zero_of_aeval_derivative_eq_zero_of_norm_eq_one (N s : ℕ) {γ : ℕ → ℝ}
    (hγ0 : γ 0 = 1) {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1)
    (hd : Polynomial.aeval z₀ (antisymmetricReciprocalPoly N s γ).derivative = 0) :
    Polynomial.aeval z₀ (antisymmetricReciprocalPoly N s γ) = 0 := by
  obtain ⟨t, ht⟩ := (Complex.norm_eq_one_iff z₀).mp hz₀
  have hzt : Complex.exp (Complex.I * t) = z₀ := by rw [mul_comm, ht]
  rw [← hzt] at hd ⊢
  obtain ⟨hS, _⟩ := (aeval_exp_I_mul_derivative_eq_zero_iff N s hγ0 t).mp hd
  rw [aeval_exp_I_mul_antisymmetricReciprocalPoly, hS, Complex.ofReal_zero, mul_zero]

/-- Boundary sufficient condition: if all zeros of $P'$ lie in the closed unit disk and $z_0$ is a
unit-circle zero of $P'$, then all zeros of $P$ lie on the unit circle and $z_0$ is a root of $P$
of multiplicity at least $2$. -/
theorem allRootsOnUnitCircle_of_derivative_closedUnitDisk_of_unit_root (N s : ℕ) {γ : ℕ → ℝ}
    (hγ0 : γ 0 = 1)
    (hdisk : (antisymmetricReciprocalPoly N s γ).derivative.HasRootsInClosedUnitDisk)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1)
    (hd : Polynomial.aeval z₀ (antisymmetricReciprocalPoly N s γ).derivative = 0) :
    AllRootsOnUnitCircle (antisymmetricReciprocalPoly N s γ) ∧
      2 ≤ ((antisymmetricReciprocalPoly N s γ).map (algebraMap ℝ ℂ)).rootMultiplicity z₀ := by
  let P := antisymmetricReciprocalPoly N s γ
  have hdeg : 1 ≤ P.natDegree := by
    rw [natDegree_antisymmetricReciprocalPoly N s hγ0]; omega
  have hcircle : AllRootsOnUnitCircle P :=
    (allRootsOnUnitCircle_iff_isReciprocal_and_derivative_closedUnitDisk hdeg).mpr
      ⟨(isAntisymmetricReciprocal_antisymmetricReciprocalPoly N s hγ0).isReciprocal, hdisk⟩
  have hP0 : P ≠ 0 := antisymmetricReciprocalPoly_ne_zero N s hγ0
  have hPC0 : P.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hP0
  have hrootP : (P.map (algebraMap ℝ ℂ)).IsRoot z₀ := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
    exact aeval_eq_zero_of_aeval_derivative_eq_zero_of_norm_eq_one N s hγ0 hz₀ hd
  have hrootD : (P.map (algebraMap ℝ ℂ)).derivative.IsRoot z₀ := by
    rw [Polynomial.derivative_map, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
    exact hd
  have hmult : 1 < (P.map (algebraMap ℝ ℂ)).rootMultiplicity z₀ :=
    (Polynomial.one_lt_rootMultiplicity_iff_isRoot hPC0).mpr ⟨hrootP, hrootD⟩
  exact ⟨hcircle, hmult⟩

/-- Existential boundary sufficient condition for unit-circle roots with a multiple root on the
unit circle. -/
theorem allRootsOnUnitCircle_of_derivative_closedUnitDisk_of_exists_unit_root (N s : ℕ)
    {γ : ℕ → ℝ} (hγ0 : γ 0 = 1)
    (hdisk : (antisymmetricReciprocalPoly N s γ).derivative.HasRootsInClosedUnitDisk)
    (hex : ∃ z₀ : ℂ, ‖z₀‖ = 1 ∧
      Polynomial.aeval z₀ (antisymmetricReciprocalPoly N s γ).derivative = 0) :
    AllRootsOnUnitCircle (antisymmetricReciprocalPoly N s γ) ∧
      ∀ z₀ : ℂ, ‖z₀‖ = 1 →
        Polynomial.aeval z₀ (antisymmetricReciprocalPoly N s γ).derivative = 0 →
        2 ≤ ((antisymmetricReciprocalPoly N s γ).map (algebraMap ℝ ℂ)).rootMultiplicity z₀ := by
  obtain ⟨z₀, hz₀, hd⟩ := hex
  refine ⟨(allRootsOnUnitCircle_of_derivative_closedUnitDisk_of_unit_root N s hγ0 hdisk hz₀ hd).1,
    fun w hw hdw ↦
      (allRootsOnUnitCircle_of_derivative_closedUnitDisk_of_unit_root N s hγ0 hdisk hw hdw).2⟩

/-- Real evaluation of $P'(1)$ for `s ≤ N` and `γ 0 = 1`:
$P'(1) = -(N + s + 1) - \sum_{j=1}^s (-1)^j (N + s + 1 - 2j) \gamma_j$. -/
theorem eval_one_derivative_antisymmetricReciprocalPoly {N s : ℕ} (hs : s ≤ N) {γ : ℕ → ℝ}
    (hγ0 : γ 0 = 1) :
    (antisymmetricReciprocalPoly N s γ).derivative.eval 1 =
      -((N + s + 1 : ℕ) : ℝ) -
        ∑ j ∈ Finset.Icc 1 s, (-1 : ℝ) ^ j * ((N + s + 1 - 2 * j : ℕ) : ℝ) * γ j := by
  rw [derivative_antisymmetricReciprocalPoly N s hγ0]
  simp only [Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, Polynomial.eval_finsetSum]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have h2j : 2 * j ≤ N + s + 1 := by omega
  have hj1 : j ≤ N + s + 1 := by omega
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, mul_one]
  rw [Nat.cast_sub h2j, Nat.cast_sub hj1]
  push_cast
  ring

/-- Concrete witness at $N = 2, s = 1, \gamma = (1, 0, \dots)$ showing that $P'(1) = -4 \ne -4i$. -/
theorem eval_one_derivative_ne_paper_i_prefactor :
    let γ : ℕ → ℝ := fun j ↦ if j = 0 then 1 else 0
    (((antisymmetricReciprocalPoly 2 1 γ).derivative.eval 1 : ℝ) : ℂ) = (-4 : ℂ) ∧
      (((antisymmetricReciprocalPoly 2 1 γ).derivative.eval 1 : ℝ) : ℂ) ≠
        Complex.I * (-((2 + 1 + 1 : ℕ) : ℂ) -
          ∑ j ∈ Finset.Icc 1 1, (-1 : ℂ) ^ j * ((2 + 1 + 1 - 2 * j : ℕ) : ℂ) * (γ j : ℂ)) := by
  intro γ
  have hval : (antisymmetricReciprocalPoly 2 1 γ).derivative.eval 1 = -4 := by
    rw [eval_one_derivative_antisymmetricReciprocalPoly (by omega) (by simp [γ])]
    simp [γ]
  refine ⟨by rw [hval]; norm_num, ?_⟩
  rw [hval]
  simp only [Finset.Icc_self, Finset.sum_singleton, one_ne_zero, ↓reduceIte, γ,
    Complex.ofReal_zero, mul_zero, sub_zero, Nat.reduceAdd]
  norm_num [Complex.ext_iff]

/-- Real evaluation of $P'(-1)$ when `s ≤ N`, `Odd (N - s)`, and `γ 0 = 1`:
$P'(-1) = (N + s + 1) + \sum_{j=1}^s (N + s + 1 - 2j) \gamma_j$. -/
theorem eval_neg_one_derivative_antisymmetricReciprocalPoly_of_odd {N s : ℕ} (hs : s ≤ N)
    (hodd : Odd (N - s)) {γ : ℕ → ℝ} (hγ0 : γ 0 = 1) :
    (antisymmetricReciprocalPoly N s γ).derivative.eval (-1) =
      ((N + s + 1 : ℕ) : ℝ) +
        ∑ j ∈ Finset.Icc 1 s, ((N + s + 1 - 2 * j : ℕ) : ℝ) * γ j := by
  obtain ⟨m, hm⟩ := hodd
  have hNs_odd : Odd (N + s) := ⟨m + s, by omega⟩
  rw [derivative_antisymmetricReciprocalPoly N s hγ0]
  simp only [Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, hNs_odd.neg_one_pow, mul_neg_one, neg_neg,
    Polynomial.eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have h2j : 2 * j ≤ N + s + 1 := by omega
  have hj1 : j ≤ N + s + 1 := by omega
  have hpow1 : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (j - 1) = -1 := by
    rw [← pow_add, show j + (j - 1) = 2 * (j - 1) + 1 by omega]
    exact Odd.neg_one_pow ⟨j - 1, by omega⟩
  have hpow2 : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (N + s - j) = -1 := by
    rw [← pow_add, show j + (N + s - j) = N + s by omega, hNs_odd.neg_one_pow]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  rw [Nat.cast_sub h2j, Nat.cast_sub hj1]
  push_cast
  calc (-1 : ℝ) ^ j * γ j * ((j : ℝ) * (-1 : ℝ) ^ (j - 1) -
        (((N : ℝ) + (s : ℝ) + 1 - (j : ℝ)) * (-1 : ℝ) ^ (N + s - j)))
    _ = γ j * ((j : ℝ) * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (j - 1)) -
          ((N : ℝ) + (s : ℝ) + 1 - (j : ℝ)) * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (N + s - j))) := by
        ring
    _ = γ j * ((j : ℝ) * (-1) - ((N : ℝ) + (s : ℝ) + 1 - (j : ℝ)) * (-1)) := by
        rw [hpow1, hpow2]
    _ = ((N : ℝ) + (s : ℝ) + 1 - 2 * (j : ℝ)) * γ j := by ring

/-- Concrete witness at $N = 2, s = 1, \gamma = (1, 0, \dots)$ (`N - s` odd) showing that
$P'(-1) = 4 \ne -4$. -/
theorem eval_neg_one_derivative_of_odd_ne_paper_neg :
    let γ : ℕ → ℝ := fun j ↦ if j = 0 then 1 else 0
    (antisymmetricReciprocalPoly 2 1 γ).derivative.eval (-1) = 4 ∧
      (antisymmetricReciprocalPoly 2 1 γ).derivative.eval (-1) ≠
        -((2 + 1 + 1 : ℕ) : ℝ) -
          ∑ j ∈ Finset.Icc 1 1, ((2 + 1 + 1 - 2 * j : ℕ) : ℝ) * γ j := by
  intro γ
  have hval : (antisymmetricReciprocalPoly 2 1 γ).derivative.eval (-1) = 4 := by
    rw [eval_neg_one_derivative_antisymmetricReciprocalPoly_of_odd (by omega)
      (by decide : Odd (2 - 1)) (by simp [γ])]
    simp [γ]
  refine ⟨hval, ?_⟩
  rw [hval]
  simp [γ]
  norm_num

/-- Real evaluation of $P'(-1)$ when `s ≤ N`, `Even (N - s)`, and `γ 0 = 1`:
$P'(-1) = -(N + s + 1)(1 + \sum_{j=1}^s \gamma_j)$. -/
theorem eval_neg_one_derivative_antisymmetricReciprocalPoly_of_even {N s : ℕ} (hs : s ≤ N)
    (heven : Even (N - s)) {γ : ℕ → ℝ} (hγ0 : γ 0 = 1) :
    (antisymmetricReciprocalPoly N s γ).derivative.eval (-1) =
      -((N + s + 1 : ℕ) : ℝ) * (1 + ∑ j ∈ Finset.Icc 1 s, γ j) := by
  obtain ⟨m, hm⟩ := heven
  have hNs_even : Even (N + s) := ⟨m + s, by omega⟩
  rw [derivative_antisymmetricReciprocalPoly N s hγ0]
  simp only [Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, hNs_even.neg_one_pow, mul_one,
    Polynomial.eval_finsetSum]
  rw [mul_add, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have hj1 : j ≤ N + s + 1 := by omega
  have hpow1 : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (j - 1) = -1 := by
    rw [← pow_add, show j + (j - 1) = 2 * (j - 1) + 1 by omega]
    exact Odd.neg_one_pow ⟨j - 1, by omega⟩
  have hpow2 : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (N + s - j) = 1 := by
    rw [← pow_add, show j + (N + s - j) = N + s by omega, hNs_even.neg_one_pow]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  rw [Nat.cast_sub hj1]
  push_cast
  calc (-1 : ℝ) ^ j * γ j * ((j : ℝ) * (-1 : ℝ) ^ (j - 1) -
        (((N : ℝ) + (s : ℝ) + 1 - (j : ℝ)) * (-1 : ℝ) ^ (N + s - j)))
    _ = γ j * ((j : ℝ) * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (j - 1)) -
          ((N : ℝ) + (s : ℝ) + 1 - (j : ℝ)) * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (N + s - j))) := by
        ring
    _ = γ j * ((j : ℝ) * (-1) - ((N : ℝ) + (s : ℝ) + 1 - (j : ℝ)) * 1) := by
        rw [hpow1, hpow2]
    _ = -((N : ℝ) + (s : ℝ) + 1) * γ j := by ring

/-- Concrete witness at $N = 1, s = 1, \gamma = (1, 0, \dots)$ (`N - s` even) showing that
$P'(-1) = -3 \ne 3i$. -/
theorem eval_neg_one_derivative_of_even_ne_paper_i_prefactor :
    let γ : ℕ → ℝ := fun j ↦ if j = 0 then 1 else 0
    (((antisymmetricReciprocalPoly 1 1 γ).derivative.eval (-1) : ℝ) : ℂ) = (-3 : ℂ) ∧
      (((antisymmetricReciprocalPoly 1 1 γ).derivative.eval (-1) : ℝ) : ℂ) ≠
        Complex.I * ((1 + 1 + 1 : ℕ) : ℂ) * (1 + ∑ j ∈ Finset.Icc 1 1, (γ j : ℂ)) := by
  intro γ
  have hval : (antisymmetricReciprocalPoly 1 1 γ).derivative.eval (-1) = -3 := by
    rw [eval_neg_one_derivative_antisymmetricReciprocalPoly_of_even (by omega)
      (by decide : Even (1 - 1)) (by simp [γ])]
    simp [γ]
  refine ⟨by rw [hval]; norm_num, ?_⟩
  rw [hval]
  simp only [Finset.Icc_self, Finset.sum_singleton, one_ne_zero, ↓reduceIte, γ,
    Complex.ofReal_zero, add_zero, Nat.reduceAdd]
  norm_num [Complex.ext_iff]

/-! ### Section 2: Semicircle Multiplicity Criterion (Condition A) and Boundary Slices -/

/-- The finite set of complex roots of `P : ℝ[X]` in the open upper unit semicircle
`{z : ℂ | ‖z‖ = 1 ∧ 0 < z.im}`. -/
def upperOpenSemicircleRoots (P : ℝ[X]) : Finset ℂ :=
  (P.map (algebraMap ℝ ℂ)).roots.toFinset.filter (fun z ↦ ‖z‖ = 1 ∧ 0 < z.im)

/-- Definitional unfolding of `upperOpenSemicircleRoots`. -/
theorem upperOpenSemicircleRoots_def (P : ℝ[X]) :
    upperOpenSemicircleRoots P =
      (P.map (algebraMap ℝ ℂ)).roots.toFinset.filter (fun z ↦ ‖z‖ = 1 ∧ 0 < z.im) := rfl

/-- The total multiplicity of roots of `P : ℝ[X]` on the closed upper unit semicircle
(counting $z = 1$, $z = -1$, and roots with $0 < \mathrm{Im}(z)$). -/
def closedUpperSemicircleMultSum (P : ℝ[X]) : ℕ :=
  let Pℂ := P.map (algebraMap ℝ ℂ)
  Pℂ.rootMultiplicity 1 + Pℂ.rootMultiplicity (-1) +
    ∑ z ∈ upperOpenSemicircleRoots P, Pℂ.rootMultiplicity z

/-- Definitional unfolding of `closedUpperSemicircleMultSum`. -/
theorem closedUpperSemicircleMultSum_def (P : ℝ[X]) :
    closedUpperSemicircleMultSum P =
      (P.map (algebraMap ℝ ℂ)).rootMultiplicity 1 +
        (P.map (algebraMap ℝ ℂ)).rootMultiplicity (-1) +
        ∑ z ∈ upperOpenSemicircleRoots P, (P.map (algebraMap ℝ ℂ)).rootMultiplicity z := rfl

private lemma map_conj_eq_self_real (P : ℝ[X]) :
    (P.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) = P.map (algebraMap ℝ ℂ) := by
  rw [Polynomial.map_map]; congr 1; ext x; exact Complex.conj_ofReal x

private lemma eval_conj_map_real (P : ℝ[X]) (z : ℂ) :
    (P.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ z) =
      starRingEnd ℂ ((P.map (algebraMap ℝ ℂ)).eval z) := by
  have hm := congr_arg (Polynomial.eval (starRingEnd ℂ z)) (map_conj_eq_self_real P)
  rw [← hm, Polynomial.eval_map, ← Polynomial.eval₂_at_apply]

private lemma rootMultiplicity_conj_eq (P : ℝ[X]) (z : ℂ) :
    (P.map (algebraMap ℝ ℂ)).rootMultiplicity (starRingEnd ℂ z) =
      (P.map (algebraMap ℝ ℂ)).rootMultiplicity z := by
  let Pℂ := P.map (algebraMap ℝ ℂ)
  by_cases h0 : Pℂ = 0
  · simp [Pℂ, h0]
  have hdvd_iff : ∀ k : ℕ, (Polynomial.X - Polynomial.C z) ^ k ∣ Pℂ ↔
      (Polynomial.X - Polynomial.C (starRingEnd ℂ z)) ^ k ∣ Pℂ := fun k ↦ by
    constructor
    · intro h
      have hm := Polynomial.map_dvd (starRingEnd ℂ) h
      simpa [Pℂ, map_conj_eq_self_real] using hm
    · intro h
      have hm := Polynomial.map_dvd (starRingEnd ℂ) h
      simpa [Pℂ, map_conj_eq_self_real] using hm
  exact le_antisymm
    ((Polynomial.le_rootMultiplicity_iff h0).mpr
      ((hdvd_iff _).mpr (Polynomial.pow_rootMultiplicity_dvd Pℂ (starRingEnd ℂ z))))
    ((Polynomial.le_rootMultiplicity_iff h0).mpr
      ((hdvd_iff _).mp (Polynomial.pow_rootMultiplicity_dvd Pℂ z)))

private lemma norm_eq_one_cases {z : ℂ} (hz : ‖z‖ = 1) :
    z = 1 ∨ z = -1 ∨ 0 < z.im ∨ z.im < 0 := by
  rcases lt_trichotomy z.im 0 with him_neg | him0 | him_pos
  · exact Or.inr (Or.inr (Or.inr him_neg))
  · have hnsq : z.re * z.re + z.im * z.im = 1 := by
      have hsq : Complex.normSq z = 1 := by
        rw [Complex.normSq_eq_norm_sq, hz, one_pow]
      simpa [Complex.normSq_apply] using hsq
    rw [him0, mul_zero, add_zero, ← sq, sq_eq_one_iff] at hnsq
    rcases hnsq with hre | hre
    · left; apply Complex.ext <;> simp [hre, him0]
    · right; left; apply Complex.ext <;> simp [hre, him0]
  · exact Or.inr (Or.inr (Or.inl him_pos))

private lemma unit_roots_mult_sum_eq (P : ℝ[X]) :
    let Pℂ := P.map (algebraMap ℝ ℂ)
    ∑ z ∈ Pℂ.roots.toFinset.filter (fun z ↦ ‖z‖ = 1), Pℂ.rootMultiplicity z =
      Pℂ.rootMultiplicity 1 + Pℂ.rootMultiplicity (-1) +
        2 * ∑ z ∈ upperOpenSemicircleRoots P, Pℂ.rootMultiplicity z := by
  intro Pℂ
  let U₁ := Pℂ.roots.toFinset.filter (fun z ↦ ‖z‖ = 1)
  let A1 := U₁.filter (· = (1 : ℂ))
  let An1 := U₁.filter (· = (-1 : ℂ))
  let Up := upperOpenSemicircleRoots P
  let Lo := Pℂ.roots.toFinset.filter (fun z ↦ ‖z‖ = 1 ∧ z.im < 0)
  have hpart : U₁ = A1 ∪ An1 ∪ Up ∪ Lo := by
    ext z
    simp only [Finset.mem_union, Finset.mem_filter, Multiset.mem_toFinset, U₁, A1, An1, Up, Lo,
      upperOpenSemicircleRoots]
    constructor
    · rintro ⟨hz_mem, hz_norm⟩
      rcases norm_eq_one_cases hz_norm with rfl | rfl | him | him
      · exact Or.inl (Or.inl (Or.inl ⟨⟨hz_mem, hz_norm⟩, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨⟨hz_mem, hz_norm⟩, rfl⟩))
      · exact Or.inl (Or.inr ⟨hz_mem, hz_norm, him⟩)
      · exact Or.inr ⟨hz_mem, hz_norm, him⟩
    · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h1, h2, _⟩) | ⟨h1, h2, _⟩)
      · exact h
      · exact h
      · exact ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
  have hd12 : Disjoint A1 An1 := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
    simp only [Finset.mem_filter, A1, An1] at hz1 hz2
    rw [hz1.2] at hz2
    norm_num at hz2
  have hd123 : Disjoint (A1 ∪ An1) Up := Finset.disjoint_left.mpr fun z hz12 hz3 ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, A1, An1, Up,
      upperOpenSemicircleRoots] at hz12 hz3
    rcases hz12 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hz3
  have hd1234 : Disjoint (A1 ∪ An1 ∪ Up) Lo := Finset.disjoint_left.mpr fun z hz123 hz4 ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, A1, An1, Up, Lo,
      upperOpenSemicircleRoots] at hz123 hz4
    rcases hz123 with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, _, hpos⟩
    · simp at hz4
    · simp at hz4
    · linarith [hz4.2.2]
  have hsum_part : ∑ z ∈ U₁, Pℂ.rootMultiplicity z =
      (∑ z ∈ A1, Pℂ.rootMultiplicity z) + (∑ z ∈ An1, Pℂ.rootMultiplicity z) +
        (∑ z ∈ Up, Pℂ.rootMultiplicity z) + (∑ z ∈ Lo, Pℂ.rootMultiplicity z) := by
    rw [hpart, Finset.sum_union hd1234, Finset.sum_union hd123, Finset.sum_union hd12]
  have hA1 : ∑ z ∈ A1, Pℂ.rootMultiplicity z = Pℂ.rootMultiplicity 1 := by
    by_cases h1 : (1 : ℂ) ∈ U₁
    · have heq : A1 = {1} := by
        ext z; simp only [A1, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, by rintro rfl; exact ⟨h1, rfl⟩⟩
      rw [heq, Finset.sum_singleton]
    · have heq : A1 = ∅ := by
        ext z; simp only [A1, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hz, rfl⟩; exact h1 hz
      by_cases hPC0 : Pℂ = 0
      · simp [A1, U₁, Pℂ, hPC0]
      · rw [heq, Finset.sum_empty, Polynomial.rootMultiplicity_eq_zero]
        intro hr
        exact h1 (Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPC0).mpr hr), norm_one⟩)
  have hAn1 : ∑ z ∈ An1, Pℂ.rootMultiplicity z = Pℂ.rootMultiplicity (-1) := by
    by_cases hn1 : (-1 : ℂ) ∈ U₁
    · have heq : An1 = {-1} := by
        ext z; simp only [An1, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, by rintro rfl; exact ⟨hn1, rfl⟩⟩
      rw [heq, Finset.sum_singleton]
    · have heq : An1 = ∅ := by
        ext z; simp only [An1, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hz, rfl⟩; exact hn1 hz
      by_cases hPC0 : Pℂ = 0
      · simp [An1, U₁, Pℂ, hPC0]
      · rw [heq, Finset.sum_empty, Polynomial.rootMultiplicity_eq_zero]
        intro hr
        exact hn1 (Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPC0).mpr hr), by norm_num⟩)
  have hLo_eq : Lo = Up.image (starRingEnd ℂ) := by
    ext z
    simp only [Lo, Up, upperOpenSemicircleRoots, Finset.mem_image, Finset.mem_filter,
      Multiset.mem_toFinset]
    constructor
    · rintro ⟨hz_mem, hz_norm, hz_im⟩
      refine ⟨starRingEnd ℂ z, ⟨?_, ?_, ?_⟩, star_star z⟩
      · by_cases hPC0 : Pℂ = 0
        · simp [Pℂ, hPC0] at hz_mem
        · rw [Polynomial.mem_roots hPC0, Polynomial.IsRoot.def] at hz_mem ⊢
          have hmap := congr_arg (starRingEnd ℂ) hz_mem
          rw [eval_conj_map_real, hmap, map_zero]
      · simpa using hz_norm
      · simpa using neg_pos.mpr hz_im
    · rintro ⟨w, ⟨hw_mem, hw_norm, hw_im⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · by_cases hPC0 : Pℂ = 0
        · simp [Pℂ, hPC0] at hw_mem
        · rw [Polynomial.mem_roots hPC0, Polynomial.IsRoot.def] at hw_mem ⊢
          rw [eval_conj_map_real, hw_mem, map_zero]
      · simpa using hw_norm
      · simpa using neg_neg_iff_pos.mpr hw_im
  have hLo : ∑ z ∈ Lo, Pℂ.rootMultiplicity z = ∑ z ∈ Up, Pℂ.rootMultiplicity z := by
    rw [hLo_eq]
    rw [Finset.sum_image fun x _ y _ (h : starRingEnd ℂ x = starRingEnd ℂ y) ↦ star_injective h]
    refine Finset.sum_congr rfl fun z _ ↦ rootMultiplicity_conj_eq P z
  rw [hsum_part, hA1, hAn1, hLo]
  ring

private lemma semicircle_mult_sum_le_natDegree (P : ℝ[X]) :
    let Pℂ := P.map (algebraMap ℝ ℂ)
    Pℂ.rootMultiplicity 1 + Pℂ.rootMultiplicity (-1) +
        2 * ∑ z ∈ upperOpenSemicircleRoots P, Pℂ.rootMultiplicity z ≤ P.natDegree := by
  intro Pℂ
  have hdegC : Pℂ.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective P
  have hsplit : Pℂ.Splits := IsAlgClosed.splits Pℂ
  have hcard : Pℂ.roots.card = P.natDegree := by
    rw [← hsplit.natDegree_eq_card_roots, hdegC]
  have hsum_all : ∑ z ∈ Pℂ.roots.toFinset, Pℂ.rootMultiplicity z = P.natDegree := by
    calc ∑ z ∈ Pℂ.roots.toFinset, Pℂ.rootMultiplicity z
      _ = ∑ z ∈ Pℂ.roots.toFinset, Pℂ.roots.count z :=
          Finset.sum_congr rfl fun z _ ↦ (Polynomial.count_roots Pℂ).symm
      _ = ∑ z ∈ Pℂ.roots.toFinset, Pℂ.roots.count z * 1 := by simp
      _ = (Pℂ.roots.map fun _ ↦ (1 : ℕ)).sum := by
          symm
          simpa [nsmul_eq_mul] using Finset.sum_multiset_map_count Pℂ.roots (fun _ ↦ (1 : ℕ))
      _ = Pℂ.roots.card := by simp
      _ = P.natDegree := hcard
  rw [← unit_roots_mult_sum_eq P, ← hsum_all]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- General unit-circle semicircle multiplicity criterion for any nonzero real polynomial `P`. -/
theorem allRootsOnUnitCircle_iff_semicircle_multiplicity_of_ne_zero {P : ℝ[X]} (hP0 : P ≠ 0) :
    AllRootsOnUnitCircle P ↔
      (P.map (algebraMap ℝ ℂ)).rootMultiplicity 1 +
        (P.map (algebraMap ℝ ℂ)).rootMultiplicity (-1) +
        2 * ∑ z ∈ upperOpenSemicircleRoots P, (P.map (algebraMap ℝ ℂ)).rootMultiplicity z =
        P.natDegree := by
  let Pℂ := P.map (algebraMap ℝ ℂ)
  have hPC0 : Pℂ ≠ 0 := Polynomial.map_ne_zero hP0
  have hdegC : Pℂ.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective P
  have hsplit : Pℂ.Splits := IsAlgClosed.splits Pℂ
  have hsum_all : ∑ z ∈ Pℂ.roots.toFinset, Pℂ.rootMultiplicity z = P.natDegree := by
    calc ∑ z ∈ Pℂ.roots.toFinset, Pℂ.rootMultiplicity z
      _ = ∑ z ∈ Pℂ.roots.toFinset, Pℂ.roots.count z * 1 := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Polynomial.count_roots, mul_one]
      _ = (Pℂ.roots.map fun _ ↦ (1 : ℕ)).sum := by
          symm
          simpa [nsmul_eq_mul] using Finset.sum_multiset_map_count Pℂ.roots (fun _ ↦ (1 : ℕ))
      _ = Pℂ.roots.card := by simp
      _ = P.natDegree := by rw [← hsplit.natDegree_eq_card_roots, hdegC]
  rw [← unit_roots_mult_sum_eq P, ← hsum_all]
  constructor
  · intro hcircle
    have hfilt : Pℂ.roots.toFinset.filter (fun z ↦ ‖z‖ = 1) = Pℂ.roots.toFinset := by
      rw [Finset.filter_eq_self]
      intro z hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPC0, Polynomial.IsRoot.def,
        Polynomial.eval_map_algebraMap] at hz
      exact hcircle z hz
    rw [hfilt]
  · intro heq z hz
    have hz_mem : z ∈ Pℂ.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPC0, Polynomial.IsRoot.def,
        Polynomial.eval_map_algebraMap]
      exact hz
    have hsub : Pℂ.roots.toFinset.filter (fun w ↦ ‖w‖ = 1) ⊆ Pℂ.roots.toFinset :=
      Finset.filter_subset _ _
    by_contra hne
    have hz_not : z ∉ Pℂ.roots.toFinset.filter (fun w ↦ ‖w‖ = 1) := by
      simp [hne]
    have hpos : 0 < Pℂ.rootMultiplicity z := by
      rw [← Polynomial.count_roots, Multiset.count_pos]
      exact Multiset.mem_toFinset.mp hz_mem
    have hlt : ∑ w ∈ Pℂ.roots.toFinset.filter (fun w ↦ ‖w‖ = 1), Pℂ.rootMultiplicity w <
        ∑ w ∈ Pℂ.roots.toFinset, Pℂ.rootMultiplicity w := by
      have hsplit_z :=
        Finset.add_sum_erase Pℂ.roots.toFinset (fun w ↦ Pℂ.rootMultiplicity w) hz_mem
      have hsub_erase : Pℂ.roots.toFinset.filter (fun w ↦ ‖w‖ = 1) ⊆
          Pℂ.roots.toFinset.erase z :=
        Finset.subset_erase.mpr ⟨hsub, hz_not⟩
      have hle := Finset.sum_le_sum_of_subset (f := fun w ↦ Pℂ.rootMultiplicity w) hsub_erase
      omega
    dsimp only [Pℂ] at heq hlt
    omega

/-- Semicircle multiplicity balance criterion: for `γ 0 = 1`, all complex roots of
$P = \mathrm{antisymmetricReciprocalPoly}\ N\ s\ \gamma$ lie on the unit circle if and only if
$m_1 + m_{-1} + 2 \sum_{z \in S^1_+} m_z = N + s + 1$. -/
theorem allRootsOnUnitCircle_iff_semicircle_multiplicity (N s : ℕ) {γ : ℕ → ℝ} (hγ0 : γ 0 = 1) :
    AllRootsOnUnitCircle (antisymmetricReciprocalPoly N s γ) ↔
      (antisymmetricReciprocalPoly N s γ |>.map (algebraMap ℝ ℂ)).rootMultiplicity 1 +
        (antisymmetricReciprocalPoly N s γ |>.map (algebraMap ℝ ℂ)).rootMultiplicity (-1) +
        2 * ∑ z ∈ upperOpenSemicircleRoots (antisymmetricReciprocalPoly N s γ),
          (antisymmetricReciprocalPoly N s γ |>.map (algebraMap ℝ ℂ)).rootMultiplicity z =
        N + s + 1 := by
  have hP0 := antisymmetricReciprocalPoly_ne_zero N s hγ0
  rw [allRootsOnUnitCircle_iff_semicircle_multiplicity_of_ne_zero hP0,
    natDegree_antisymmetricReciprocalPoly N s hγ0]

/-- Sufficiency helper for proving `AllRootsOnUnitCircle P` from lower bounds on the multiplicities
at `1`, `-1`, and a finite subset of `upperOpenSemicircleRoots P`. -/
theorem allRootsOnUnitCircle_of_semicircle_mult_le {P : ℝ[X]} (hP0 : P ≠ 0)
    {m1 mn1 : ℕ} (hm1 : m1 ≤ (P.map (algebraMap ℝ ℂ)).rootMultiplicity 1)
    (hmn1 : mn1 ≤ (P.map (algebraMap ℝ ℂ)).rootMultiplicity (-1))
    {U : Finset ℂ} (hU : U ⊆ upperOpenSemicircleRoots P)
    (hsum : P.natDegree ≤ m1 + mn1 + 2 * ∑ z ∈ U, (P.map (algebraMap ℝ ℂ)).rootMultiplicity z) :
    AllRootsOnUnitCircle P := by
  have hle_sum : ∑ z ∈ U, (P.map (algebraMap ℝ ℂ)).rootMultiplicity z ≤
      ∑ z ∈ upperOpenSemicircleRoots P, (P.map (algebraMap ℝ ℂ)).rootMultiplicity z :=
    Finset.sum_le_sum_of_subset hU
  have hle_deg := semicircle_mult_sum_le_natDegree P
  rw [allRootsOnUnitCircle_iff_semicircle_multiplicity_of_ne_zero hP0]
  omega

/-- Closed-upper-semicircle root count under simple endpoints: when `s ≤ N`, `γ 0 = 1`, all complex
roots of $P$ lie on the unit circle, $m_1 = 1$, and $m_{-1} \le 1$, the total multiplicity on the
closed upper semicircle equals $\lfloor (N + s + 3) / 2 \rfloor$. -/
theorem closedUpperSemicircleMultSum_eq_of_simple_endpoints {N s : ℕ} (hs : s ≤ N) {γ : ℕ → ℝ}
    (hγ0 : γ 0 = 1) (hcircle : AllRootsOnUnitCircle (antisymmetricReciprocalPoly N s γ))
    (hm1 : ((antisymmetricReciprocalPoly N s γ).map (algebraMap ℝ ℂ)).rootMultiplicity 1 = 1)
    (hmn1 :
      ((antisymmetricReciprocalPoly N s γ).map (algebraMap ℝ ℂ)).rootMultiplicity (-1) ≤ 1) :
    closedUpperSemicircleMultSum (antisymmetricReciprocalPoly N s γ) = (N + s + 3) / 2 := by
  let P := antisymmetricReciprocalPoly N s γ
  let Pℂ := P.map (algebraMap ℝ ℂ)
  have hPC0 : Pℂ ≠ 0 := Polynomial.map_ne_zero (antisymmetricReciprocalPoly_ne_zero N s hγ0)
  have hbal := (allRootsOnUnitCircle_iff_semicircle_multiplicity N s hγ0).mp hcircle
  rw [closedUpperSemicircleMultSum_def]
  change Pℂ.rootMultiplicity 1 + Pℂ.rootMultiplicity (-1) +
      2 * ∑ z ∈ upperOpenSemicircleRoots P, Pℂ.rootMultiplicity z = N + s + 1 at hbal
  change Pℂ.rootMultiplicity 1 + Pℂ.rootMultiplicity (-1) +
      ∑ z ∈ upperOpenSemicircleRoots P, Pℂ.rootMultiplicity z = (N + s + 3) / 2
  rcases Nat.even_or_odd (N - s) with heven | hodd
  · obtain ⟨m, hm⟩ := heven
    have hNs : N + s = 2 * (m + s) := by omega
    have hNs_even : Even (N + s) := ⟨m + s, by omega⟩
    have h1 : Pℂ.rootMultiplicity (-1) +
        2 * ∑ z ∈ upperOpenSemicircleRoots P, Pℂ.rootMultiplicity z = N + s := by
      dsimp only [Pℂ, P] at hm1 hbal ⊢; omega
    have hmn1_even : Even (Pℂ.rootMultiplicity (-1)) := by
      have hsum_even : Even (Pℂ.rootMultiplicity (-1) +
          2 * ∑ z ∈ upperOpenSemicircleRoots P, Pℂ.rootMultiplicity z) := by
        rw [h1]; exact hNs_even
      exact (Nat.even_add.mp hsum_even).mpr (even_two_mul _)
    have hmn1_zero : Pℂ.rootMultiplicity (-1) = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmn1 with h0 | h1'
      · exact h0
      · exfalso; rw [h1'] at hmn1_even; exact Nat.not_even_one hmn1_even
    dsimp only [Pℂ, P] at hm1 hmn1_zero h1 ⊢
    omega
  · obtain ⟨m, hm⟩ := hodd
    have hNs : N + s = 2 * (m + s) + 1 := by omega
    have hroot : Pℂ.IsRoot (-1) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap, Polynomial.aeval_def,
        show (-1 : ℂ) = algebraMap ℝ ℂ (-1) by simp, Polynomial.eval₂_hom,
        eval_neg_one_antisymmetricReciprocalPoly_of_odd ⟨m, hm⟩ γ, map_zero]
    have hmn1_pos : 0 < Pℂ.rootMultiplicity (-1) :=
      (Polynomial.rootMultiplicity_pos hPC0).mpr hroot
    dsimp only [Pℂ, P] at hm1 hbal hmn1_pos ⊢
    omega

/-- Concrete extremal witness at $N = 1, s = 1, \gamma_1 = 3$: $P(z) = (1 - z)^3$ has all roots on
the unit circle and $S(t) = -4 \sin^3(t/2)$, so `closedUpperSemicircleMultSum P = 3 ≠ 2`. -/
theorem closedUpperSemicircleMultSum_ne_paper_bound_extremal_one_one :
    let γ : ℕ → ℝ := fun j ↦ if j = 0 then 1 else 3
    let P := antisymmetricReciprocalPoly 1 1 γ
    P = (1 - Polynomial.X) ^ 3 ∧
      AllRootsOnUnitCircle P ∧
      (∀ t : ℝ, trigSinSum 1 1 γ t = -4 * Real.sin (t / 2) ^ 3) ∧
      closedUpperSemicircleMultSum P = 3 ∧
      closedUpperSemicircleMultSum P ≠ (1 + 1 + 3) / 2 := by
  intro γ P
  have hPeq : P = (1 - Polynomial.X) ^ 3 := by
    simp only [P, antisymmetricReciprocalPoly_def, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, pow_zero, one_mul, pow_one, Nat.sub_zero, ↓reduceIte, one_ne_zero, γ, map_mul,
      map_neg, map_one, map_ofNat]
    ring
  have hcircle : AllRootsOnUnitCircle P := by
    rw [hPeq]; exact allRootsOnUnitCircle_one_sub_X_pow 3
  have hsin : ∀ t : ℝ, trigSinSum 1 1 γ t = -4 * Real.sin (t / 2) ^ 3 := by
    intro t
    simp only [trigSinSum_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      pow_zero, one_mul, pow_one, Nat.cast_zero, sub_zero, Nat.cast_one, ↓reduceIte,
      one_ne_zero, γ]
    have h3 : (1 + 1 + 1 : ℕ) = 3 := rfl
    rw [h3]
    push_cast
    have hsin3 : Real.sin (3 / 2 * t) =
        3 * Real.sin (t / 2) - 4 * Real.sin (t / 2) ^ 3 := by
      have harg : 3 / 2 * t = 3 * (t / 2) := by ring
      rw [harg, Real.sin_three_mul]
    have h1 : (3 / 2 - 1 : ℝ) * t = t / 2 := by ring
    rw [hsin3, h1]
    ring
  have hPℂ : P.map (algebraMap ℝ ℂ) = (1 - Polynomial.X) ^ 3 := by
    rw [hPeq, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X]
  have hPℂ_neg : P.map (algebraMap ℝ ℂ) = Polynomial.C (-1 : ℂ) * (Polynomial.X - 1) ^ 3 := by
    rw [hPℂ, Polynomial.C_neg, Polynomial.C_1]; ring
  have hm1 : (P.map (algebraMap ℝ ℂ)).rootMultiplicity 1 = 3 := by
    rw [hPℂ_neg, Polynomial.rootMultiplicity_C_mul (by norm_num : (-1 : ℂ) ≠ 0),
      ← Polynomial.C_1, Polynomial.rootMultiplicity_X_sub_C_pow]
  have hmn1 : (P.map (algebraMap ℝ ℂ)).rootMultiplicity (-1) = 0 := by
    rw [Polynomial.rootMultiplicity_eq_zero]
    rw [hPℂ_neg, Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    norm_num
  have hUp : upperOpenSemicircleRoots P = ∅ := by
    ext z
    simp only [upperOpenSemicircleRoots, Finset.mem_filter, Multiset.mem_toFinset,
      Finset.notMem_empty, iff_false, not_and]
    intro hz_mem _ him
    have hz_root : (P.map (algebraMap ℝ ℂ)).IsRoot z :=
      (Polynomial.mem_roots (Polynomial.map_ne_zero
        (antisymmetricReciprocalPoly_ne_zero 1 1 (by simp [γ])))).mp hz_mem
    rw [hPℂ_neg, Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one] at hz_root
    have hz1 : z = 1 :=
      sub_eq_zero.mp
        (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hz_root).resolve_left (by norm_num)))
    rw [hz1, Complex.one_im] at him
    exact lt_irrefl 0 him
  have hsum : closedUpperSemicircleMultSum P = 3 := by
    rw [closedUpperSemicircleMultSum_def, hm1, hmn1, hUp, Finset.sum_empty]; rfl
  exact ⟨hPeq, hcircle, hsin, hsum, by omega⟩

/-- Canonical `ℕ → ℝ` extension of `γ : Fin s → ℝ` with `0 ↦ 1` and `i + 1 ↦ γ i`. -/
def coeffExt (s : ℕ) (γ : Fin s → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 1 else if hj : j - 1 < s then γ ⟨j - 1, hj⟩ else 0

/-- Definitional unfolding of `coeffExt`. -/
theorem coeffExt_def (s : ℕ) (γ : Fin s → ℝ) (j : ℕ) :
    coeffExt s γ j =
      if j = 0 then 1 else if hj : j - 1 < s then γ ⟨j - 1, hj⟩ else 0 :=
  rfl

/-- At index `0`, `coeffExt s γ` evaluates to `1`. -/
@[simp, grind =]
theorem coeffExt_zero (s : ℕ) (γ : Fin s → ℝ) : coeffExt s γ 0 = 1 := rfl

/-- At index `i.val + 1` (`i : Fin s`), `coeffExt s γ` evaluates to `γ i`. -/
@[simp, grind =]
theorem coeffExt_succ (s : ℕ) (γ : Fin s → ℝ) (i : Fin s) :
    coeffExt s γ (i.val + 1) = γ i := by
  simp [coeffExt, i.isLt]

/-- Above `s` (`s < j`), `coeffExt s γ j` vanishes. -/
@[simp, grind =]
theorem coeffExt_of_gt {s j : ℕ} (hj : s < j) (γ : Fin s → ℝ) :
    coeffExt s γ j = 0 := by
  have hj0 : j ≠ 0 := by omega
  have hnot : ¬ j - 1 < s := by omega
  simp [coeffExt, hj0, hnot]

/-- Expresses `coeffSpacePoly N s γ` as `antisymmetricReciprocalPoly N s (coeffExt s γ)`. -/
theorem coeffSpacePoly_eq_antisymmetricReciprocalPoly (N s : ℕ) (γ : Fin s → ℝ) :
    coeffSpacePoly N s γ = antisymmetricReciprocalPoly N s (coeffExt s γ) := rfl

private lemma sum_Icc_one_coeffExt (s : ℕ) (γ : Fin s → ℝ) (F : ℕ → ℝ → ℝ) :
    ∑ j ∈ Finset.Icc 1 s, F j (coeffExt s γ j) = ∑ i : Fin s, F (i.val + 1) (γ i) := by
  refine Finset.sum_bij (fun j hj ↦ ⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j₁ hj₁ j₂ hj₂ h ↦ by
      rw [Finset.mem_Icc] at hj₁ hj₂
      have hv := congr_arg Fin.val h; dsimp at hv; omega)
    (fun i _ ↦ ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, i.isLt⟩, by ext; simp⟩)
    (fun j hj ↦ ?_)
  rw [Finset.mem_Icc] at hj
  let i : Fin s := ⟨j - 1, by omega⟩
  have hj_eq : j = i.val + 1 := by simp [i]; omega
  conv_lhs => rw [hj_eq]
  rw [coeffExt_succ]

/-- Boundary slice $U_\tau \subseteq \mathbb{R}^s$ consisting of coefficient vectors `γ` for which
`trigSinSum` and `trigCosSum` both vanish at `τ` and all roots of `coeffSpacePoly N s γ` lie on the
unit circle. -/
def boundarySetTau (N s : ℕ) (τ : ℝ) : Set (Fin s → ℝ) :=
  {γ | trigSinSum N s (coeffExt s γ) τ = 0 ∧
    trigCosSum N s (coeffExt s γ) τ = 0 ∧
    AllRootsOnUnitCircle (coeffSpacePoly N s γ)}

/-- Definitional unfolding of `boundarySetTau`. -/
theorem boundarySetTau_def (N s : ℕ) (τ : ℝ) :
    boundarySetTau N s τ =
      {γ | trigSinSum N s (coeffExt s γ) τ = 0 ∧
        trigCosSum N s (coeffExt s γ) τ = 0 ∧
        AllRootsOnUnitCircle (coeffSpacePoly N s γ)} := rfl

/-- Membership characterization for `boundarySetTau`. -/
@[simp, grind =]
theorem mem_boundarySetTau_iff (N s : ℕ) (τ : ℝ) (γ : Fin s → ℝ) :
    γ ∈ boundarySetTau N s τ ↔
      trigSinSum N s (coeffExt s γ) τ = 0 ∧
      trigCosSum N s (coeffExt s γ) τ = 0 ∧
      AllRootsOnUnitCircle (coeffSpacePoly N s γ) := Iff.rfl

/-- Equivalent characterization of `boundarySetTau` via $P'(e^{i\tau}) = 0$. -/
theorem mem_boundarySetTau_iff_aeval_derivative (N s : ℕ) (τ : ℝ) (γ : Fin s → ℝ) :
    γ ∈ boundarySetTau N s τ ↔
      Polynomial.aeval (Complex.exp (Complex.I * τ)) (coeffSpacePoly N s γ).derivative = 0 ∧
      AllRootsOnUnitCircle (coeffSpacePoly N s γ) := by
  rw [mem_boundarySetTau_iff, coeffSpacePoly_eq_antisymmetricReciprocalPoly,
    aeval_exp_I_mul_derivative_eq_zero_iff N s (coeffExt_zero s γ) τ, and_assoc]

/-- Boundary slice $U_0 \subseteq \mathbb{R}^s$ consisting of coefficient vectors `γ` for which
`P'(1) = 0` and all roots of `coeffSpacePoly N s γ` lie on the unit circle. -/
def boundarySetZero (N s : ℕ) : Set (Fin s → ℝ) :=
  {γ | (coeffSpacePoly N s γ).derivative.eval 1 = 0 ∧
    AllRootsOnUnitCircle (coeffSpacePoly N s γ)}

/-- Definitional unfolding of `boundarySetZero`. -/
theorem boundarySetZero_def (N s : ℕ) :
    boundarySetZero N s =
      {γ | (coeffSpacePoly N s γ).derivative.eval 1 = 0 ∧
        AllRootsOnUnitCircle (coeffSpacePoly N s γ)} := rfl

/-- Membership characterization for `boundarySetZero`. -/
@[simp, grind =]
theorem mem_boundarySetZero_iff (N s : ℕ) (γ : Fin s → ℝ) :
    γ ∈ boundarySetZero N s ↔
      (coeffSpacePoly N s γ).derivative.eval 1 = 0 ∧
      AllRootsOnUnitCircle (coeffSpacePoly N s γ) := Iff.rfl

/-- Explicit coefficient-sum characterization of `boundarySetZero` for `s ≤ N`. -/
theorem mem_boundarySetZero_iff_sum {N s : ℕ} (hs : s ≤ N) (γ : Fin s → ℝ) :
    γ ∈ boundarySetZero N s ↔
      -((N + s + 1 : ℕ) : ℝ) -
          ∑ i : Fin s, (-1 : ℝ) ^ (i.val + 1) *
            ((N + s + 1 - 2 * (i.val + 1) : ℕ) : ℝ) * γ i = 0 ∧
        AllRootsOnUnitCircle (coeffSpacePoly N s γ) := by
  rw [mem_boundarySetZero_iff, coeffSpacePoly_eq_antisymmetricReciprocalPoly,
    eval_one_derivative_antisymmetricReciprocalPoly hs (coeffExt_zero s γ),
    sum_Icc_one_coeffExt s γ (fun j x ↦ (-1 : ℝ) ^ j * ((N + s + 1 - 2 * j : ℕ) : ℝ) * x)]

/-- Boundary slice $U_\pi \subseteq \mathbb{R}^s$ consisting of coefficient vectors `γ` for which
`P'(-1) = 0` and all roots of `coeffSpacePoly N s γ` lie on the unit circle. -/
def boundarySetPi (N s : ℕ) : Set (Fin s → ℝ) :=
  {γ | (coeffSpacePoly N s γ).derivative.eval (-1) = 0 ∧
    AllRootsOnUnitCircle (coeffSpacePoly N s γ)}

/-- Definitional unfolding of `boundarySetPi`. -/
theorem boundarySetPi_def (N s : ℕ) :
    boundarySetPi N s =
      {γ | (coeffSpacePoly N s γ).derivative.eval (-1) = 0 ∧
        AllRootsOnUnitCircle (coeffSpacePoly N s γ)} := rfl

/-- Membership characterization for `boundarySetPi`. -/
@[simp, grind =]
theorem mem_boundarySetPi_iff (N s : ℕ) (γ : Fin s → ℝ) :
    γ ∈ boundarySetPi N s ↔
      (coeffSpacePoly N s γ).derivative.eval (-1) = 0 ∧
      AllRootsOnUnitCircle (coeffSpacePoly N s γ) := Iff.rfl

/-- Explicit coefficient-sum characterization of `boundarySetPi` for `s ≤ N` and `Odd (N - s)`. -/
theorem mem_boundarySetPi_iff_odd {N s : ℕ} (hs : s ≤ N) (hodd : Odd (N - s)) (γ : Fin s → ℝ) :
    γ ∈ boundarySetPi N s ↔
      ((N + s + 1 : ℕ) : ℝ) +
          ∑ i : Fin s, ((N + s + 1 - 2 * (i.val + 1) : ℕ) : ℝ) * γ i = 0 ∧
        AllRootsOnUnitCircle (coeffSpacePoly N s γ) := by
  rw [mem_boundarySetPi_iff, coeffSpacePoly_eq_antisymmetricReciprocalPoly,
    eval_neg_one_derivative_antisymmetricReciprocalPoly_of_odd hs hodd (coeffExt_zero s γ),
    sum_Icc_one_coeffExt s γ (fun j x ↦ ((N + s + 1 - 2 * j : ℕ) : ℝ) * x)]

/-- Explicit coefficient-sum characterization of `boundarySetPi` for `s ≤ N` and `Even (N - s)`. -/
theorem mem_boundarySetPi_iff_even {N s : ℕ} (hs : s ≤ N) (heven : Even (N - s)) (γ : Fin s → ℝ) :
    γ ∈ boundarySetPi N s ↔
      1 + ∑ i : Fin s, γ i = 0 ∧ AllRootsOnUnitCircle (coeffSpacePoly N s γ) := by
  rw [mem_boundarySetPi_iff, coeffSpacePoly_eq_antisymmetricReciprocalPoly,
    eval_neg_one_derivative_antisymmetricReciprocalPoly_of_even hs heven (coeffExt_zero s γ),
    sum_Icc_one_coeffExt s γ (fun _ x ↦ x)]
  have hne : -((N + s + 1 : ℕ) : ℝ) ≠ 0 := neg_ne_zero.mpr (by positivity)
  rw [mul_eq_zero, or_iff_right hne]

/-! ### Section 3: Trigonometric Zero-Counting Bridges on `(0, π)` -/

private lemma exp_I_mul_eq_cos_add_sin_I (t : ℝ) :
    Complex.exp (Complex.I * t) = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
  rw [mul_comm Complex.I (t : ℂ), Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- The parameterization `t ↦ Complex.exp (Complex.I * t)` is injective on `[0, π]`. -/
theorem injOn_Icc_exp_I_mul :
    Set.InjOn (fun t : ℝ ↦ Complex.exp (Complex.I * t)) (Set.Icc 0 Real.pi) := by
  intro t₁ ht₁ t₂ ht₂ h
  have hre := congr_arg Complex.re h
  simp only [exp_I_mul_eq_cos_add_sin_I, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at hre
  exact Real.injOn_cos ht₁ ht₂ hre

/-- The parameterization `t ↦ Complex.exp (Complex.I * t)` is injective on `(0, π)`. -/
theorem injOn_Ioo_exp_I_mul :
    Set.InjOn (fun t : ℝ ↦ Complex.exp (Complex.I * t)) (Set.Ioo 0 Real.pi) :=
  injOn_Icc_exp_I_mul.mono Set.Ioo_subset_Icc_self

/-- On the unit circle $z = e^{it}$, $P(e^{it}) = 0$ holds if and only if
`trigSinSum N s γ t = 0`. -/
theorem aeval_exp_I_mul_eq_zero_iff (N s : ℕ) (γ : ℕ → ℝ) (t : ℝ) :
    Polynomial.aeval (Complex.exp (Complex.I * t)) (antisymmetricReciprocalPoly N s γ) = 0 ↔
      trigSinSum N s γ t = 0 := by
  rw [aeval_exp_I_mul_antisymmetricReciprocalPoly]
  simp

/-- For `γ 0 = 1` and `t ∈ (0, π)`, $e^{it}$ belongs to
`upperOpenSemicircleRoots (antisymmetricReciprocalPoly N s γ)` if and only if
`trigSinSum N s γ t = 0`. -/
theorem exp_I_mul_mem_upperOpenSemicircleRoots_iff (N s : ℕ) {γ : ℕ → ℝ} (hγ0 : γ 0 = 1)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 Real.pi) :
    Complex.exp (Complex.I * t) ∈
        upperOpenSemicircleRoots (antisymmetricReciprocalPoly N s γ) ↔
      trigSinSum N s γ t = 0 := by
  let P := antisymmetricReciprocalPoly N s γ
  have hPC0 : P.map (algebraMap ℝ ℂ) ≠ 0 :=
    Polynomial.map_ne_zero (antisymmetricReciprocalPoly_ne_zero N s hγ0)
  have hnorm : ‖Complex.exp (Complex.I * t)‖ = 1 := by
    rw [mul_comm Complex.I (t : ℂ), Complex.norm_exp_ofReal_mul_I]
  have him : 0 < (Complex.exp (Complex.I * t)).im := by
    rw [exp_I_mul_eq_cos_add_sin_I]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
      Complex.ofReal_re, Complex.I_im, mul_one, zero_add, add_zero]
    exact Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  rw [upperOpenSemicircleRoots_def, Finset.mem_filter, Multiset.mem_toFinset,
    Polynomial.mem_roots hPC0, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap,
    aeval_exp_I_mul_eq_zero_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hnorm, him⟩⟩

/-- Every zero `t` of `trigSinSum N s γ` yields a unit-circle root $e^{it}$ of
`antisymmetricReciprocalPoly N s γ` (`γ 0 = 1`) of multiplicity at least `1`. -/
theorem one_le_rootMultiplicity_exp_I_mul (N s : ℕ) {γ : ℕ → ℝ} (hγ0 : γ 0 = 1) {t : ℝ}
    (hS : trigSinSum N s γ t = 0) :
    1 ≤ ((antisymmetricReciprocalPoly N s γ).map (algebraMap ℝ ℂ)).rootMultiplicity
      (Complex.exp (Complex.I * t)) := by
  let P := antisymmetricReciprocalPoly N s γ
  have hPC0 : P.map (algebraMap ℝ ℂ) ≠ 0 :=
    Polynomial.map_ne_zero (antisymmetricReciprocalPoly_ne_zero N s hγ0)
  refine (Polynomial.rootMultiplicity_pos hPC0).mpr ?_
  rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap, aeval_exp_I_mul_eq_zero_iff]
  exact hS

/-- Every common zero `τ` of `trigSinSum N s γ` and `trigCosSum N s γ` yields a unit-circle root
$e^{i\tau}$ of `antisymmetricReciprocalPoly N s γ` (`γ 0 = 1`) of multiplicity at least `2`. -/
theorem two_le_rootMultiplicity_exp_I_mul (N s : ℕ) {γ : ℕ → ℝ} (hγ0 : γ 0 = 1) {τ : ℝ}
    (hS : trigSinSum N s γ τ = 0) (hC : trigCosSum N s γ τ = 0) :
    2 ≤ ((antisymmetricReciprocalPoly N s γ).map (algebraMap ℝ ℂ)).rootMultiplicity
      (Complex.exp (Complex.I * τ)) := by
  let P := antisymmetricReciprocalPoly N s γ
  have hPC0 : P.map (algebraMap ℝ ℂ) ≠ 0 :=
    Polynomial.map_ne_zero (antisymmetricReciprocalPoly_ne_zero N s hγ0)
  have hrootP : (P.map (algebraMap ℝ ℂ)).IsRoot (Complex.exp (Complex.I * τ)) := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap, aeval_exp_I_mul_eq_zero_iff]
    exact hS
  have hrootD : (P.map (algebraMap ℝ ℂ)).derivative.IsRoot (Complex.exp (Complex.I * τ)) := by
    rw [Polynomial.derivative_map, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap,
      aeval_exp_I_mul_derivative_eq_zero_iff N s hγ0 τ]
    exact ⟨hS, hC⟩
  exact (Polynomial.one_lt_rootMultiplicity_iff_isRoot hPC0).mpr ⟨hrootP, hrootD⟩

/-- For `γ 0 = 1` and `τ ∈ (0, π)` satisfying both `trigSinSum N s γ τ = 0` and
`trigCosSum N s γ τ = 0`, the point $e^{i\tau}$ belongs to
`upperOpenSemicircleRoots (antisymmetricReciprocalPoly N s γ)` with multiplicity at least `2`. -/
theorem exp_I_mul_mem_upperOpenSemicircleRoots_and_two_le_rootMultiplicity (N s : ℕ)
    {γ : ℕ → ℝ} (hγ0 : γ 0 = 1) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 Real.pi)
    (hS : trigSinSum N s γ τ = 0) (hC : trigCosSum N s γ τ = 0) :
    Complex.exp (Complex.I * τ) ∈
        upperOpenSemicircleRoots (antisymmetricReciprocalPoly N s γ) ∧
      2 ≤ ((antisymmetricReciprocalPoly N s γ).map (algebraMap ℝ ℂ)).rootMultiplicity
        (Complex.exp (Complex.I * τ)) :=
  ⟨(exp_I_mul_mem_upperOpenSemicircleRoots_iff N s hγ0 hτ).mpr hS,
    two_le_rootMultiplicity_exp_I_mul N s hγ0 hS hC⟩

/-- Lower bound on the open-semicircle root multiplicity sum from any finite set `T : Finset ℝ`
of zeros of `trigSinSum N s γ` in `(0, π)`. -/
theorem sum_rootMultiplicity_exp_I_mul_le_upperOpenSemicircle (N s : ℕ) {γ : ℕ → ℝ}
    (hγ0 : γ 0 = 1) {T : Finset ℝ}
    (hT : ∀ t ∈ T, t ∈ Set.Ioo 0 Real.pi ∧ trigSinSum N s γ t = 0) :
    ∑ t ∈ T,
        ((antisymmetricReciprocalPoly N s γ).map (algebraMap ℝ ℂ)).rootMultiplicity
          (Complex.exp (Complex.I * t)) ≤
      ∑ z ∈ upperOpenSemicircleRoots (antisymmetricReciprocalPoly N s γ),
        ((antisymmetricReciprocalPoly N s γ).map (algebraMap ℝ ℂ)).rootMultiplicity z := by
  let P := antisymmetricReciprocalPoly N s γ
  let Pℂ := P.map (algebraMap ℝ ℂ)
  let f : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * t)
  have hinj : ∀ t₁ ∈ T, ∀ t₂ ∈ T, f t₁ = f t₂ → t₁ = t₂ :=
    fun t₁ ht₁ t₂ ht₂ h ↦ injOn_Ioo_exp_I_mul (hT t₁ ht₁).1 (hT t₂ ht₂).1 h
  have hsub : T.image f ⊆ upperOpenSemicircleRoots P := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨t, ht, rfl⟩
    exact (exp_I_mul_mem_upperOpenSemicircleRoots_iff N s hγ0 (hT t ht).1).mpr (hT t ht).2
  rw [← Finset.sum_image (f := fun z ↦ Pℂ.rootMultiplicity z) hinj]
  exact Finset.sum_le_sum_of_subset (f := fun z ↦ Pℂ.rootMultiplicity z) hsub

end

end Papers.arxiv_2602_19132
