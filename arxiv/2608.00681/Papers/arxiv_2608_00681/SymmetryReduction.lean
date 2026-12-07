module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Rogers, Sandra Carillo,
   "Ermakov-Painleve' II Symmetry Reduction of a Class of Moving Boundary Problems for a
   Reciprocal Extended mKdV Equation", arXiv:2608.00681 (v2), https://arxiv.org/abs/2608.00681.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00681.Equations

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ermakov–Painlevé II Similarity Reduction of the Extended and Reciprocal mKdV Equations

Similarity reduction of the extended mKdV equation `(2.6)` and the induced similarity reduction
of the reciprocal extended mKdV equation `(2.1)` to the Ermakov–Painlevé II ordinary
differential equations `(2.9)` and `(2.10)`. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_00681.similarityVar`, `similarityAnsatz`:
  similarity variable `ξ = y * (t + a) ^ (-n)` and ansatz `x(y, t) = (t + a) ^ m * Ψ(ξ)` (`(2.7)`).
* `Papers.arxiv_2608_00681.dy_similarityAnsatz`, `dyy_similarityAnsatz`,
  `dyyy_similarityAnsatz`, `dt_similarityAnsatz`:
  partial derivatives of the similarity ansatz for `0 < t + a`.
* `Papers.arxiv_2608_00681.general_similarity_reduction_identity`,
  `third_order_similarity_ode`, `hasDerivAt_ermakovPainleveIIIntegral`:
  general `(m, n)` reduction identity `(2.8)` (including the nonlinear source contribution),
  its specialization `m = -1/3, n = 1/3`, and the first-integral derivative identity.
* `Papers.arxiv_2608_00681.similarityAnsatz_solves_specialized_mkdv_of_ermakovPainleveII`,
  `ermakovPainleveIIProfile_of_similarityAnsatz_sol`:
  forward and converse reduction between `(2.6)` (`ν = -12, μ = -2`) and `(2.9)`.
* `Papers.arxiv_2608_00681.isErmakovPainleveIIProfileOn_zero_iff_canonicalWave`:
  scaling equivalence between `(2.9)` with `ζ = 0` and `(2.10)` with `δ = 3 * λ`.
* `Papers.arxiv_2608_00681.reciprocalSimilarityProfile`,
  `reciprocalSimilarityProfile_solves_pde`:
  induced reciprocal similarity profile `(3.4)`–`(3.5)` solving `(2.1)` (`ν = -12, μ = -2`).

## Source correspondence

* `Colin-San-22ago.tex` (`arXiv:2608.00681v2`):
  * Section 2, Equation `(2.7)`: `similarityVar`, `similarityAnsatz`.
  * Section 2, Equation `(2.8)`: `general_similarity_reduction_identity`.
  * Section 2, Equation `(2.9)`: `third_order_similarity_ode`,
    `hasDerivAt_ermakovPainleveIIIntegral`,
    `similarityAnsatz_solves_specialized_mkdv_of_ermakovPainleveII`,
    `ermakovPainleveIIProfile_of_similarityAnsatz_sol`.
  * Section 2, Equation `(2.10)`: `isErmakovPainleveIIProfileOn_zero_iff_canonicalWave`.
  * Section 3, Equations `(3.4)`–`(3.5)`: `reciprocalSimilarityProfile`,
    `reciprocalSimilarityProfile_solves_pde`.

## Formalization Notes

Equation `(2.8)` in `arXiv:2608.00681v2` omits the nonlinear source contribution
`+ λ * (t + a) ^ (-4 * m - n - 1) * Ψ ^ (-4) * Ψ'` when `λ ≠ 0` (which reduces to
`+ λ * Ψ ^ (-4) * Ψ'` at `m = -1/3, n = 1/3`, matching `(2.9)`). See
`README.md#formalization-notes`.
-/

public section

open Set Filter
open scoped Topology ContDiff

namespace Papers.arxiv_2608_00681

/-! ### 1. Similarity Variable and Ansatz (Equation (2.7)) -/

/-- The similarity variable `ξ = y * (t + a) ^ (-n)` from Equation `(2.7)`. -/
@[expose] noncomputable def similarityVar (a n y t : ℝ) : ℝ :=
  y * Real.rpow (t + a) (-n)

/-- Definitional unfolding of `similarityVar`. -/
theorem similarityVar_def (a n : ℝ) :
    similarityVar a n = fun y t ↦ y * Real.rpow (t + a) (-n) := rfl

/-- Evaluation lemma for `similarityVar`. -/
@[simp]
theorem similarityVar_apply (a n y t : ℝ) :
    similarityVar a n y t = y * Real.rpow (t + a) (-n) := rfl

/-- The similarity reduction ansatz `x(y, t) = (t + a) ^ m * Ψ(y * (t + a) ^ (-n))` from
Equation `(2.7)`. -/
@[expose] noncomputable def similarityAnsatz (a m n : ℝ) (Ψ : ℝ → ℝ) (y t : ℝ) : ℝ :=
  Real.rpow (t + a) m * Ψ (similarityVar a n y t)

/-- Definitional unfolding of `similarityAnsatz`. -/
theorem similarityAnsatz_def (a m n : ℝ) (Ψ : ℝ → ℝ) :
    similarityAnsatz a m n Ψ = fun y t ↦ Real.rpow (t + a) m * Ψ (similarityVar a n y t) := rfl

/-- Evaluation lemma for `similarityAnsatz`. -/
@[simp]
theorem similarityAnsatz_apply (a m n : ℝ) (Ψ : ℝ → ℝ) (y t : ℝ) :
    similarityAnsatz a m n Ψ y t = Real.rpow (t + a) m * Ψ (similarityVar a n y t) := rfl

private theorem rpow_mul_rpow_eq {x : ℝ} (hx : 0 < x) {p q r : ℝ} (h : p + q = r) :
    Real.rpow x p * Real.rpow x q = Real.rpow x r := by
  subst h
  exact (Real.rpow_add hx p q).symm

private theorem rpow_zpow_eq {x : ℝ} (hx : 0 ≤ x) (p : ℝ) (k : ℤ) :
    (Real.rpow x p) ^ k = Real.rpow x (p * k) := by
  simpa [Real.rpow_intCast] using (Real.rpow_mul hx p (k : ℝ)).symm

/-- Evaluating `similarityVar` at `y = ξ * (t + a) ^ n` recovers `ξ` when `0 < t + a`. -/
theorem similarityVar_mul_rpow (a n ξ t : ℝ) (ht : 0 < t + a) :
    similarityVar a n (ξ * Real.rpow (t + a) n) t = ξ := by
  rw [similarityVar_apply, mul_assoc, rpow_mul_rpow_eq ht (add_neg_cancel n)]
  simp

/-- Evaluating `similarityAnsatz` at `y = ξ * (t + a) ^ n` gives `(t + a) ^ m * Ψ ξ` when
`0 < t + a`. -/
theorem similarityAnsatz_at_scaled (a m n : ℝ) (Ψ : ℝ → ℝ) (ξ t : ℝ) (ht : 0 < t + a) :
    similarityAnsatz a m n Ψ (ξ * Real.rpow (t + a) n) t = Real.rpow (t + a) m * Ψ ξ := by
  rw [similarityAnsatz_apply, similarityVar_mul_rpow a n ξ t ht]

/-! ### 2. Spatial and Temporal Derivatives of the Similarity Ansatz -/

private theorem deriv_const_mul_comp_mul_right {c R : ℝ} (hc : c ≠ 0) (hR : R ≠ 0)
    (f : ℝ → ℝ) (η : ℝ) :
    deriv (fun z ↦ c * f (z * R)) η = c * R * deriv f (η * R) := by
  by_cases hf : DifferentiableAt ℝ f (η * R)
  · have hm : HasDerivAt (fun z : ℝ ↦ z * R) R η := by
      simpa using (hasDerivAt_id η).mul_const R
    have hc' : HasDerivAt (fun z ↦ c * f (z * R)) (c * (deriv f (η * R) * R)) η :=
      (hf.hasDerivAt.comp η hm).const_mul c
    rw [hc'.deriv]; ring
  · have hnot : ¬ DifferentiableAt ℝ (fun z ↦ c * f (z * R)) η := by
      intro hg
      have hback : DifferentiableAt ℝ (fun w ↦ c⁻¹ * (c * f ((w * R⁻¹) * R))) (η * R) := by
        have hg' : DifferentiableAt ℝ (fun z ↦ c * f (z * R)) ((η * R) * R⁻¹) := by
          simpa [mul_assoc, mul_inv_cancel₀ hR] using hg
        exact (hg'.comp (η * R) (differentiableAt_id.mul_const R⁻¹)).const_mul c⁻¹
      have heq : (fun w ↦ c⁻¹ * (c * f ((w * R⁻¹) * R))) = f := by
        ext w; field_simp [hc, hR]
      rw [heq] at hback; exact hf hback
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnot, mul_zero]

/-- First spatial partial derivative `x_y` of the similarity ansatz for `0 < t + a`. -/
theorem dy_similarityAnsatz (a m n : ℝ) (Ψ : ℝ → ℝ) (y t : ℝ) (ht : 0 < t + a) :
    dy (similarityAnsatz a m n Ψ) y t =
      Real.rpow (t + a) (m - n) * deriv Ψ (similarityVar a n y t) := by
  rw [dy_apply]
  have hc : Real.rpow (t + a) m ≠ 0 := (Real.rpow_pos_of_pos ht m).ne'
  have hR : Real.rpow (t + a) (-n) ≠ 0 := (Real.rpow_pos_of_pos ht (-n)).ne'
  rw [show (fun η ↦ similarityAnsatz a m n Ψ η t) =
      fun η ↦ Real.rpow (t + a) m * Ψ (η * Real.rpow (t + a) (-n)) from rfl]
  rw [deriv_const_mul_comp_mul_right hc hR Ψ y, rpow_mul_rpow_eq ht (sub_eq_add_neg m n).symm]; rfl

/-- Second spatial partial derivative `x_yy` of the similarity ansatz for `0 < t + a`. -/
theorem dyy_similarityAnsatz (a m n : ℝ) (Ψ : ℝ → ℝ) (y t : ℝ) (ht : 0 < t + a) :
    dyy (similarityAnsatz a m n Ψ) y t =
      Real.rpow (t + a) (m - 2 * n) * deriv (deriv Ψ) (similarityVar a n y t) := by
  rw [dyy_apply]
  have heq : (fun η ↦ dy (similarityAnsatz a m n Ψ) η t) =
      fun η ↦ Real.rpow (t + a) (m - n) * deriv Ψ (η * Real.rpow (t + a) (-n)) := by
    ext η; exact dy_similarityAnsatz a m n Ψ η t ht
  rw [heq]
  have hc : Real.rpow (t + a) (m - n) ≠ 0 := (Real.rpow_pos_of_pos ht (m - n)).ne'
  have hR : Real.rpow (t + a) (-n) ≠ 0 := (Real.rpow_pos_of_pos ht (-n)).ne'
  rw [deriv_const_mul_comp_mul_right hc hR (deriv Ψ) y,
    rpow_mul_rpow_eq ht (by ring : m - n + -n = m - 2 * n)]; rfl

/-- Third spatial partial derivative `x_yyy` of the similarity ansatz for `0 < t + a`. -/
theorem dyyy_similarityAnsatz (a m n : ℝ) (Ψ : ℝ → ℝ) (y t : ℝ) (ht : 0 < t + a) :
    dyyy (similarityAnsatz a m n Ψ) y t =
      Real.rpow (t + a) (m - 3 * n) * deriv (deriv (deriv Ψ)) (similarityVar a n y t) := by
  rw [dyyy_apply]
  have heq : (fun η ↦ dyy (similarityAnsatz a m n Ψ) η t) =
      fun η ↦ Real.rpow (t + a) (m - 2 * n) * deriv (deriv Ψ) (η * Real.rpow (t + a) (-n)) := by
    ext η; exact dyy_similarityAnsatz a m n Ψ η t ht
  rw [heq]
  have hc : Real.rpow (t + a) (m - 2 * n) ≠ 0 := (Real.rpow_pos_of_pos ht (m - 2 * n)).ne'
  have hR : Real.rpow (t + a) (-n) ≠ 0 := (Real.rpow_pos_of_pos ht (-n)).ne'
  rw [deriv_const_mul_comp_mul_right hc hR (deriv (deriv Ψ)) y,
    rpow_mul_rpow_eq ht (by ring : m - 2 * n + -n = m - 3 * n)]; rfl

private theorem hasDerivAt_rpow_add_const {a : ℝ} (p t : ℝ) (hta : t + a ≠ 0) :
    HasDerivAt (fun τ ↦ Real.rpow (τ + a) p) (p * Real.rpow (t + a) (p - 1)) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ τ + a) 1 t := by
    simpa using (hasDerivAt_id t).add_const a
  have hr : HasDerivAt (fun x : ℝ ↦ Real.rpow x p) (p * Real.rpow (t + a) (p - 1)) (t + a) :=
    (Real.hasStrictDerivAt_rpow_const_of_ne hta p).hasDerivAt
  simpa [Function.comp_def] using hr.comp t hlin

/-- Temporal `HasDerivAt` for the similarity ansatz at `t` with `0 < t + a`. -/
theorem hasDerivAt_dt_similarityAnsatz (a m n : ℝ) (Ψ : ℝ → ℝ) (y t : ℝ) (ht : 0 < t + a)
    (hΨ : DifferentiableAt ℝ Ψ (similarityVar a n y t)) :
    HasDerivAt (fun τ ↦ similarityAnsatz a m n Ψ y τ)
      (Real.rpow (t + a) (m - 1) *
        (m * Ψ (similarityVar a n y t) -
          n * similarityVar a n y t * deriv Ψ (similarityVar a n y t))) t := by
  have hta : t + a ≠ 0 := ht.ne'
  have hm := hasDerivAt_rpow_add_const m t hta
  have hn := hasDerivAt_rpow_add_const (-n) t hta
  have hξ : HasDerivAt (fun τ ↦ similarityVar a n y τ)
      (y * ((-n) * Real.rpow (t + a) (-n - 1))) t := hn.const_mul y
  have hcomp : HasDerivAt (fun τ ↦ Ψ (similarityVar a n y τ))
      (deriv Ψ (similarityVar a n y t) * (y * ((-n) * Real.rpow (t + a) (-n - 1)))) t :=
    hΨ.hasDerivAt.comp t hξ
  have hr : Real.rpow (t + a) m * Real.rpow (t + a) (-n - 1) =
      Real.rpow (t + a) (m - 1) * Real.rpow (t + a) (-n) := by
    rw [rpow_mul_rpow_eq ht (rfl : m + (-n - 1) = m + (-n - 1)),
      rpow_mul_rpow_eq ht (by ring : m - 1 + -n = m + (-n - 1))]
  refine (hm.mul hcomp).congr_deriv ?_
  calc m * Real.rpow (t + a) (m - 1) * Ψ (similarityVar a n y t) +
        Real.rpow (t + a) m *
          (deriv Ψ (similarityVar a n y t) * (y * (-n * Real.rpow (t + a) (-n - 1))))
      = m * Real.rpow (t + a) (m - 1) * Ψ (similarityVar a n y t) -
          n * y * (Real.rpow (t + a) m * Real.rpow (t + a) (-n - 1)) *
            deriv Ψ (similarityVar a n y t) := by ring
    _ = Real.rpow (t + a) (m - 1) *
          (m * Ψ (similarityVar a n y t) -
            n * similarityVar a n y t * deriv Ψ (similarityVar a n y t)) := by
        rw [hr]; simp only [similarityVar_apply]; ring

/-- First temporal partial derivative `x_t` of the similarity ansatz for `0 < t + a`. -/
theorem dt_similarityAnsatz (a m n : ℝ) (Ψ : ℝ → ℝ) (y t : ℝ) (ht : 0 < t + a)
    (hΨ : DifferentiableAt ℝ Ψ (similarityVar a n y t)) :
    dt (similarityAnsatz a m n Ψ) y t =
      Real.rpow (t + a) (m - 1) *
        (m * Ψ (similarityVar a n y t) -
          n * similarityVar a n y t * deriv Ψ (similarityVar a n y t)) :=
  (hasDerivAt_dt_similarityAnsatz a m n Ψ y t ht hΨ).deriv

/-! ### 3. General `(m, n)` Reduction (Equation (2.8)) and Specialization -/

/-- General `(m, n)` similarity reduction identity (Equation `(2.8)` corrected by the nonlinear
source term `λ * (t + a) ^ (-4 * m - n - 1) * Ψ(ξ) ^ (-4) * Ψ'(ξ)`). -/
theorem general_similarity_reduction_identity (lam a m n : ℝ) (Ψ : ℝ → ℝ) (y t : ℝ)
    (ht : 0 < t + a) (hΨ : DifferentiableAt ℝ Ψ (similarityVar a n y t)) :
    dt (similarityAnsatz a m n Ψ) y t + dyyy (similarityAnsatz a m n Ψ) y t -
        6 * (similarityAnsatz a m n Ψ y t) ^ 2 * dy (similarityAnsatz a m n Ψ) y t +
        lam * (t + a) ^ (-2 : ℤ) * (similarityAnsatz a m n Ψ y t) ^ (-4 : ℤ) *
          dy (similarityAnsatz a m n Ψ) y t =
      Real.rpow (t + a) (m - 1) *
        (Real.rpow (t + a) (-3 * n + 1) *
            deriv (deriv (deriv Ψ)) (similarityVar a n y t) -
          6 * Real.rpow (t + a) (2 * m - n + 1) *
            (Ψ (similarityVar a n y t)) ^ 2 * deriv Ψ (similarityVar a n y t) +
          m * Ψ (similarityVar a n y t) -
          n * similarityVar a n y t * deriv Ψ (similarityVar a n y t) +
          lam * Real.rpow (t + a) (-4 * m - n - 1) *
            (Ψ (similarityVar a n y t)) ^ (-4 : ℤ) * deriv Ψ (similarityVar a n y t)) := by
  set ξ := similarityVar a n y t
  set τ := t + a
  rw [dt_similarityAnsatz a m n Ψ y t ht hΨ, dyyy_similarityAnsatz a m n Ψ y t ht,
    dy_similarityAnsatz a m n Ψ y t ht, similarityAnsatz_apply]
  have h1 : Real.rpow τ (m - 3 * n) = Real.rpow τ (m - 1) * Real.rpow τ (-3 * n + 1) :=
    (rpow_mul_rpow_eq ht (by ring : m - 1 + (-3 * n + 1) = m - 3 * n)).symm
  have h2 : (Real.rpow τ m) ^ 2 * Real.rpow τ (m - n) =
      Real.rpow τ (m - 1) * Real.rpow τ (2 * m - n + 1) := by
    rw [sq, rpow_mul_rpow_eq ht (rfl : m + m = m + m),
      rpow_mul_rpow_eq ht (rfl : m + m + (m - n) = m + m + (m - n)),
      rpow_mul_rpow_eq ht (by ring : m - 1 + (2 * m - n + 1) = m + m + (m - n))]
  have hzpow : (Real.rpow τ m * Ψ ξ) ^ (-4 : ℤ) =
      Real.rpow τ (-4 * m) * (Ψ ξ) ^ (-4 : ℤ) := by
    rw [mul_zpow, rpow_zpow_eq (le_of_lt ht)]; congr 2; push_cast; ring
  have htau2 : τ ^ (-2 : ℤ) = Real.rpow τ (-2 : ℝ) := by simp
  have h3 : τ ^ (-2 : ℤ) * Real.rpow τ (-4 * m) * Real.rpow τ (m - n) =
      Real.rpow τ (m - 1) * Real.rpow τ (-4 * m - n - 1) := by
    rw [htau2, rpow_mul_rpow_eq ht (rfl : -2 + -4 * m = -2 + -4 * m),
      rpow_mul_rpow_eq ht (rfl : -2 + -4 * m + (m - n) = -2 + -4 * m + (m - n)),
      rpow_mul_rpow_eq ht (by ring : m - 1 + (-4 * m - n - 1) = -2 + -4 * m + (m - n))]
  rw [h1, hzpow]
  calc Real.rpow τ (m - 1) * (m * Ψ ξ - n * ξ * deriv Ψ ξ) +
        Real.rpow τ (m - 1) * Real.rpow τ (-3 * n + 1) * deriv (deriv (deriv Ψ)) ξ -
        6 * (Real.rpow τ m * Ψ ξ) ^ 2 * (Real.rpow τ (m - n) * deriv Ψ ξ) +
        lam * τ ^ (-2 : ℤ) * (Real.rpow τ (-4 * m) * (Ψ ξ) ^ (-4 : ℤ)) *
          (Real.rpow τ (m - n) * deriv Ψ ξ)
      = Real.rpow τ (m - 1) * (m * Ψ ξ - n * ξ * deriv Ψ ξ) +
          Real.rpow τ (m - 1) * Real.rpow τ (-3 * n + 1) * deriv (deriv (deriv Ψ)) ξ -
          6 * ((Real.rpow τ m) ^ 2 * Real.rpow τ (m - n)) * (Ψ ξ) ^ 2 * deriv Ψ ξ +
          lam * (τ ^ (-2 : ℤ) * Real.rpow τ (-4 * m) * Real.rpow τ (m - n)) *
            (Ψ ξ) ^ (-4 : ℤ) * deriv Ψ ξ := by ring
    _ = Real.rpow τ (m - 1) *
          (Real.rpow τ (-3 * n + 1) * deriv (deriv (deriv Ψ)) ξ -
            6 * Real.rpow τ (2 * m - n + 1) * (Ψ ξ) ^ 2 * deriv Ψ ξ +
            m * Ψ ξ - n * ξ * deriv Ψ ξ +
            lam * Real.rpow τ (-4 * m - n - 1) * (Ψ ξ) ^ (-4 : ℤ) * deriv Ψ ξ) := by
        rw [h2, h3]; ring

/-- Specialization of `general_similarity_reduction_identity` to `m = -1 / 3`, `n = 1 / 3`. -/
theorem third_order_similarity_ode (lam a : ℝ) (Ψ : ℝ → ℝ) (y t : ℝ) (ht : 0 < t + a)
    (hΨ : DifferentiableAt ℝ Ψ (similarityVar a (1 / 3 : ℝ) y t)) :
    dt (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) y t +
        dyyy (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) y t -
        6 * (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ y t) ^ 2 *
          dy (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) y t +
        lam * (t + a) ^ (-2 : ℤ) *
          (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ y t) ^ (-4 : ℤ) *
          dy (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) y t =
      Real.rpow (t + a) (-4 / 3 : ℝ) *
        (deriv (deriv (deriv Ψ)) (similarityVar a (1 / 3 : ℝ) y t) -
          6 * (Ψ (similarityVar a (1 / 3 : ℝ) y t)) ^ 2 *
            deriv Ψ (similarityVar a (1 / 3 : ℝ) y t) -
          (1 / 3 : ℝ) * Ψ (similarityVar a (1 / 3 : ℝ) y t) -
          (1 / 3 : ℝ) * similarityVar a (1 / 3 : ℝ) y t *
            deriv Ψ (similarityVar a (1 / 3 : ℝ) y t) +
          lam * (Ψ (similarityVar a (1 / 3 : ℝ) y t)) ^ (-4 : ℤ) *
            deriv Ψ (similarityVar a (1 / 3 : ℝ) y t)) := by
  rw [general_similarity_reduction_identity lam a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ y t ht hΨ]
  have e0 : (-1 / 3 : ℝ) - 1 = -4 / 3 := by norm_num
  have e1 : -3 * (1 / 3 : ℝ) + 1 = 0 := by norm_num
  have e2 : 2 * (-1 / 3 : ℝ) - (1 / 3 : ℝ) + 1 = 0 := by norm_num
  have e3 : -4 * (-1 / 3 : ℝ) - (1 / 3 : ℝ) - 1 = 0 := by norm_num
  have hz : Real.rpow (t + a) 0 = 1 := Real.rpow_zero (t + a)
  rw [e0, e1, e2, e3, hz]; ring

/-- Exact first-integral derivative identity showing that the derivative of the left-hand side of
Equation `(2.9)` equals the third-order similarity ODE operator at `m = -1/3, n = 1/3`. -/
theorem hasDerivAt_ermakovPainleveIIIntegral (lam : ℝ) (Ψ : ℝ → ℝ) (ξ : ℝ)
    (hΨ0 : Ψ ξ ≠ 0) (hΨ1 : DifferentiableAt ℝ Ψ ξ)
    (_hΨ2 : DifferentiableAt ℝ (deriv Ψ) ξ) (hΨ3 : DifferentiableAt ℝ (deriv (deriv Ψ)) ξ) :
    HasDerivAt
      (fun s ↦ deriv (deriv Ψ) s - 2 * (Ψ s) ^ 3 -
        (1 / 3 : ℝ) * s * Ψ s - (lam / 3 : ℝ) * (Ψ s) ^ (-3 : ℤ))
      (deriv (deriv (deriv Ψ)) ξ - 6 * (Ψ ξ) ^ 2 * deriv Ψ ξ -
        (1 / 3 : ℝ) * Ψ ξ - (1 / 3 : ℝ) * ξ * deriv Ψ ξ +
        lam * (Ψ ξ) ^ (-4 : ℤ) * deriv Ψ ξ) ξ := by
  have h1 : HasDerivAt (fun s ↦ 2 * (Ψ s) ^ 3) (2 * (3 * (Ψ ξ) ^ 2 * deriv Ψ ξ)) ξ := by
    simpa [pow_two] using (hΨ1.hasDerivAt.pow 3).const_mul 2
  have h2 : HasDerivAt (fun s ↦ (1 / 3 : ℝ) * s * Ψ s)
      ((1 / 3 : ℝ) * 1 * Ψ ξ + (1 / 3 : ℝ) * ξ * deriv Ψ ξ) ξ :=
    ((hasDerivAt_id ξ).const_mul (1 / 3 : ℝ)).mul hΨ1.hasDerivAt
  have h3 : HasDerivAt (fun s ↦ (lam / 3 : ℝ) * (Ψ s) ^ (-3 : ℤ))
      ((lam / 3 : ℝ) * ((-3 : ℤ) * (Ψ ξ) ^ (-3 - 1 : ℤ) * deriv Ψ ξ)) ξ :=
    ((hasDerivAt_zpow (-3) (Ψ ξ) (Or.inl hΨ0)).comp ξ hΨ1.hasDerivAt).const_mul (lam / 3 : ℝ)
  have hcomb := ((hΨ3.hasDerivAt.sub h1).sub h2).sub h3
  convert hcomb using 1; norm_num; ring

/-! ### 4. Forward and Converse Symmetry Reduction (Equation (2.9)) -/

private theorem contDiffOn_four_of_ermakovPainleveII {lam zeta : ℝ} {Ψ : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hΨ : IsErmakovPainleveIIProfileOn lam zeta Ψ I) :
    ContDiffOn ℝ 4 Ψ I := by
  have hdiff0 : DifferentiableOn ℝ Ψ I := fun ξ hξ ↦ (hΨ ξ hξ).2.1.differentiableWithinAt
  have hdiff1 : DifferentiableOn ℝ (deriv Ψ) I := fun ξ hξ ↦ (hΨ ξ hξ).2.2.1.differentiableWithinAt
  have hode : ∀ ξ ∈ I, deriv (deriv Ψ) ξ =
      2 * (Ψ ξ) ^ 3 + (1 / 3 : ℝ) * ξ * Ψ ξ + (lam / 3 : ℝ) * (Ψ ξ) ^ (-3 : ℤ) + zeta := by
    intro ξ hξ; linarith [(hΨ ξ hξ).2.2.2]
  have hcont0 : ContinuousOn Ψ I := hdiff0.continuousOn
  have hcont2 : ContinuousOn (deriv (deriv Ψ)) I := by
    refine ContinuousOn.congr ?_ hode
    have hpow : ContinuousOn (fun ξ ↦ (Ψ ξ) ^ (-3 : ℤ)) I :=
      ContinuousOn.zpow₀ hcont0 (-3) fun ξ hξ ↦ Or.inl (hΨ ξ hξ).1
    fun_prop
  have hc1_d1 : ContDiffOn ℝ 1 (deriv Ψ) I := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hI]
    exact ⟨hdiff1, by simp, contDiffOn_zero.mpr hcont2⟩
  have hc2 : ContDiffOn ℝ 2 Ψ I := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hI]
    exact ⟨hdiff0, by simp, hc1_d1⟩
  have hc2_d2 : ContDiffOn ℝ 2 (deriv (deriv Ψ)) I := by
    refine ContDiffOn.congr ?_ hode
    have hpow : ContDiffOn ℝ 2 (fun ξ ↦ (Ψ ξ) ^ (-3 : ℤ)) I := by
      have hinv : ContDiffOn ℝ 2 (fun ξ ↦ ((Ψ ξ) ^ 3)⁻¹) I :=
        (hc2.pow 3).inv fun ξ hξ ↦ pow_ne_zero 3 (hΨ ξ hξ).1
      simpa [zpow_neg, zpow_natCast] using hinv
    fun_prop
  have hc3_d1 : ContDiffOn ℝ 3 (deriv Ψ) I := by
    rw [show (3 : ℕ∞ω) = (2 : ℕ) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hI]
    exact ⟨hdiff1, by simp, hc2_d2⟩
  rw [show (4 : ℕ∞ω) = (3 : ℕ) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hI]
  exact ⟨hdiff0, by simp, hc3_d1⟩

private theorem third_order_ode_of_ermakovPainleveII {lam zeta : ℝ} {Ψ : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hΨ : IsErmakovPainleveIIProfileOn lam zeta Ψ I) {ξ : ℝ} (hξ : ξ ∈ I) :
    deriv (deriv (deriv Ψ)) ξ - 6 * (Ψ ξ) ^ 2 * deriv Ψ ξ -
      (1 / 3 : ℝ) * Ψ ξ - (1 / 3 : ℝ) * ξ * deriv Ψ ξ +
      lam * (Ψ ξ) ^ (-4 : ℤ) * deriv Ψ ξ = 0 := by
  have hc4 : ContDiffAt ℝ 4 Ψ ξ :=
    (contDiffOn_four_of_ermakovPainleveII hI hΨ).contDiffAt (hI.mem_nhds hξ)
  have hc2_d2 : ContDiffAt ℝ 2 (deriv (deriv Ψ)) ξ := by
    have h1 : ContDiffAt ℝ 3 (deriv Ψ) ξ := by
      simpa using hc4.derivWithin (m := 3) (by norm_num)
    simpa using h1.derivWithin (m := 2) (by norm_num)
  have hΨ3 : DifferentiableAt ℝ (deriv (deriv Ψ)) ξ := hc2_d2.differentiableAt (by norm_num)
  have hint := hasDerivAt_ermakovPainleveIIIntegral lam Ψ ξ (hΨ ξ hξ).1 (hΨ ξ hξ).2.1
    (hΨ ξ hξ).2.2.1 hΨ3
  have hev : (fun s ↦ deriv (deriv Ψ) s - 2 * (Ψ s) ^ 3 -
      (1 / 3 : ℝ) * s * Ψ s - (lam / 3 : ℝ) * (Ψ s) ^ (-3 : ℤ)) =ᶠ[𝓝 ξ]
      fun _ : ℝ ↦ zeta := by
    filter_upwards [hI.mem_nhds hξ] with s hs; exact (hΨ s hs).2.2.2
  exact (hint.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const ξ zeta)

/-- Forward symmetry reduction: if `Ψ` solves the Ermakov–Painlevé II equation `(2.9)` on an
open set `I` for any constant `ζ ∈ ℝ`, then `x(y, t) = (t + a) ^ (-1/3) * Ψ(y * (t + a) ^ (-1/3))`
solves the specialized extended mKdV equation `(2.6)` (`ν = -12, μ = -2`). -/
theorem similarityAnsatz_solves_specialized_mkdv_of_ermakovPainleveII
    {lam zeta a : ℝ} {Ψ : ℝ → ℝ} {I : Set ℝ} {Ω : Set (ℝ × ℝ)}
    (hI : IsOpen I) (hΨ : IsErmakovPainleveIIProfileOn lam zeta Ψ I)
    (hpos : ∀ p ∈ Ω, 0 < p.2 + a)
    (hmem : ∀ p ∈ Ω, similarityVar a (1 / 3 : ℝ) p.1 p.2 ∈ I) :
    IsSpecializedExtendedMKdVSolOn lam a
      (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) Ω := by
  have hc4 : ContDiffOn ℝ 4 Ψ I := contDiffOn_four_of_ermakovPainleveII hI hΨ
  intro p hp
  have ht : 0 < p.2 + a := hpos p hp
  have hξ : similarityVar a (1 / 3 : ℝ) p.1 p.2 ∈ I := hmem p hp
  obtain ⟨hΨ0, hΨ1, _, _⟩ := hΨ _ hξ
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [similarityAnsatz_apply]
    exact mul_ne_zero (Real.rpow_pos_of_pos ht _).ne' hΨ0
  · have hΨc3 : ContDiffAt ℝ 3 Ψ (similarityVar a (1 / 3 : ℝ) p.1 p.2) :=
      (hc4.contDiffAt (hI.mem_nhds hξ)).of_le (by norm_num)
    have hlin : ContDiffAt ℝ 3 (fun η : ℝ ↦ η * Real.rpow (p.2 + a) (-(1 / 3 : ℝ))) p.1 :=
      contDiffAt_id.mul contDiffAt_const
    exact contDiffAt_const.mul (hΨc3.comp p.1 hlin)
  · exact (hasDerivAt_dt_similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ p.1 p.2 ht
      hΨ1).differentiableAt
  · rw [third_order_similarity_ode lam a Ψ p.1 p.2 ht hΨ1,
      third_order_ode_of_ermakovPainleveII hI hΨ hξ, mul_zero]

/-- Forward symmetry reduction phrased directly in terms of
`IsExtendedMKdVSolOn (-12) lam (-2) a`. -/
theorem similarityAnsatz_solves_extended_mkdv_of_ermakovPainleveII
    {lam zeta a : ℝ} {Ψ : ℝ → ℝ} {I : Set ℝ} {Ω : Set (ℝ × ℝ)}
    (hI : IsOpen I) (hΨ : IsErmakovPainleveIIProfileOn lam zeta Ψ I)
    (hpos : ∀ p ∈ Ω, 0 < p.2 + a)
    (hmem : ∀ p ∈ Ω, similarityVar a (1 / 3 : ℝ) p.1 p.2 ∈ I) :
    IsExtendedMKdVSolOn (-12) lam (-2) a
      (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) Ω :=
  isSpecializedExtendedMKdVSolOn_iff_isExtendedMKdVSolOn.mp
    (similarityAnsatz_solves_specialized_mkdv_of_ermakovPainleveII hI hΨ hpos hmem)

private theorem uniqueDiffOn_of_convex_nontrivial {I : Set ℝ} (hI : Convex ℝ I)
    (hnon : I.Nontrivial) : UniqueDiffOn ℝ I := by
  obtain ⟨x, hx, y, hy, hne⟩ := hnon
  rcases hne.lt_or_gt with hlt | hgt
  · have hsub : Ioo x y ⊆ I := Ioo_subset_Icc_self.trans (hI.ordConnected.out hx hy)
    exact uniqueDiffOn_convex hI
      ⟨(x + y) / 2, interior_maximal hsub isOpen_Ioo ⟨by linarith, by linarith⟩⟩
  · have hsub : Ioo y x ⊆ I := Ioo_subset_Icc_self.trans (hI.ordConnected.out hy hx)
    exact uniqueDiffOn_convex hI
      ⟨(y + x) / 2, interior_maximal hsub isOpen_Ioo ⟨by linarith, by linarith⟩⟩

/-- Converse symmetry reduction: on a convex interval `I`, if the similarity ansatz
`x(y, t) = (t + a) ^ (-1/3) * Ψ(y * (t + a) ^ (-1/3))` solves the specialized extended mKdV
equation at a fixed time `t` with `0 < t + a`, then `Ψ` solves the integrated
Ermakov–Painlevé II equation `(2.9)` on `I` for some integration constant `ζ ∈ ℝ`. -/
theorem ermakovPainleveIIProfile_of_similarityAnsatz_sol
    {lam a t : ℝ} {Ψ : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (ht : 0 < t + a)
    (hsol : IsSpecializedExtendedMKdVSolOn lam a
      (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ)
      {p | p.2 = t ∧ similarityVar a (1 / 3 : ℝ) p.1 p.2 ∈ I}) :
    ∃ zeta : ℝ, IsErmakovPainleveIIProfileOn lam zeta Ψ I := by
  let R : ℝ := Real.rpow (t + a) (1 / 3 : ℝ)
  have hpt : ∀ ξ ∈ I,
      (ξ * R, t) ∈ {p : ℝ × ℝ | p.2 = t ∧ similarityVar a (1 / 3 : ℝ) p.1 p.2 ∈ I} := by
    intro ξ hξ; refine ⟨rfl, ?_⟩; rwa [similarityVar_mul_rpow a (1 / 3 : ℝ) ξ t ht]
  have hΨ_reg : ∀ ξ ∈ I,
      Ψ ξ ≠ 0 ∧ ContDiffAt ℝ 3 Ψ ξ ∧
      deriv (deriv (deriv Ψ)) ξ - 6 * (Ψ ξ) ^ 2 * deriv Ψ ξ -
        (1 / 3 : ℝ) * Ψ ξ - (1 / 3 : ℝ) * ξ * deriv Ψ ξ +
        lam * (Ψ ξ) ^ (-4 : ℤ) * deriv Ψ ξ = 0 := by
    intro ξ hξ
    obtain ⟨hx0, hxc3, _, hpde⟩ := hsol (ξ * R, t) (hpt ξ hξ)
    have hΨ0 : Ψ ξ ≠ 0 := by
      rw [similarityAnsatz_at_scaled a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ ξ t ht] at hx0
      exact right_ne_zero_of_mul hx0
    have hΨc3 : ContDiffAt ℝ 3 Ψ ξ := by
      have hscale : (fun s : ℝ ↦ Real.rpow (t + a) (1 / 3 : ℝ) *
          similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ (s * R) t) = Ψ := by
        ext s
        rw [similarityAnsatz_at_scaled a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ s t ht, ← mul_assoc,
          rpow_mul_rpow_eq ht (by norm_num : (1 / 3 : ℝ) + -1 / 3 = 0)]
        simp
      rw [← hscale]
      have hlin : ContDiffAt ℝ 3 (fun s : ℝ ↦ s * R) ξ := contDiffAt_id.mul contDiffAt_const
      have hcomp : ContDiffAt ℝ 3
          ((fun η ↦ similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ η t) ∘ fun s ↦ s * R) ξ :=
        hxc3.comp ξ hlin
      exact contDiffAt_const.mul hcomp
    have hΨ1 : DifferentiableAt ℝ Ψ ξ := hΨc3.differentiableAt (by norm_num)
    have hΨ1_y : DifferentiableAt ℝ Ψ (similarityVar a (1 / 3 : ℝ) (ξ * R) t) := by
      rwa [similarityVar_mul_rpow a (1 / 3 : ℝ) ξ t ht]
    rw [third_order_similarity_ode lam a Ψ (ξ * R) t ht hΨ1_y,
      similarityVar_mul_rpow a (1 / 3 : ℝ) ξ t ht] at hpde
    have hode : deriv (deriv (deriv Ψ)) ξ - 6 * (Ψ ξ) ^ 2 * deriv Ψ ξ -
        (1 / 3 : ℝ) * Ψ ξ - (1 / 3 : ℝ) * ξ * deriv Ψ ξ +
        lam * (Ψ ξ) ^ (-4 : ℤ) * deriv Ψ ξ = 0 :=
      (mul_eq_zero.mp hpde).resolve_left (Real.rpow_pos_of_pos ht _).ne'
    exact ⟨hΨ0, hΨc3, hode⟩
  let F : ℝ → ℝ := fun s ↦ deriv (deriv Ψ) s - 2 * (Ψ s) ^ 3 -
    (1 / 3 : ℝ) * s * Ψ s - (lam / 3 : ℝ) * (Ψ s) ^ (-3 : ℤ)
  have hF_deriv : ∀ ξ ∈ I, HasDerivAt F 0 ξ := by
    intro ξ hξ
    obtain ⟨hΨ0, hΨc3, hode⟩ := hΨ_reg ξ hξ
    have hΨ1 : DifferentiableAt ℝ Ψ ξ := hΨc3.differentiableAt (by norm_num)
    have hΨ2 : DifferentiableAt ℝ (deriv Ψ) ξ :=
      (by simpa using hΨc3.derivWithin (m := 2) (by norm_num) :
        ContDiffAt ℝ 2 (deriv Ψ) ξ).differentiableAt (by norm_num)
    have hΨ3 : DifferentiableAt ℝ (deriv (deriv Ψ)) ξ := by
      have h1 : ContDiffAt ℝ 2 (deriv Ψ) ξ := by
        simpa using hΨc3.derivWithin (m := 2) (by norm_num)
      exact (by simpa using h1.derivWithin (m := 1) (by norm_num) :
        ContDiffAt ℝ 1 (deriv (deriv Ψ)) ξ).differentiableAt (by norm_num)
    have hint := hasDerivAt_ermakovPainleveIIIntegral lam Ψ ξ hΨ0 hΨ1 hΨ2 hΨ3
    rwa [hode] at hint
  have hF_const : ∀ x ∈ I, ∀ y ∈ I, F x = F y := by
    rcases I.subsingleton_or_nontrivial with hsub | hnon
    · intro x hx y hy; rw [hsub hx hy]
    · have hud : UniqueDiffOn ℝ I := uniqueDiffOn_of_convex_nontrivial hI hnon
      intro x hx y hy
      refine hI.is_const_of_fderivWithin_eq_zero
        (fun z hz ↦ (hF_deriv z hz).differentiableAt.differentiableWithinAt) (fun z hz ↦ ?_) hx hy
      simp [(hF_deriv z hz).hasFDerivAt.hasFDerivWithinAt.fderivWithin (hud z hz)]
  rcases I.eq_empty_or_nonempty with rfl | ⟨ξ₀, hξ₀⟩
  · exact ⟨0, fun _ h ↦ False.elim h⟩
  · refine ⟨F ξ₀, fun ξ hξ ↦ ?_⟩
    obtain ⟨hΨ0, hΨc3, _⟩ := hΨ_reg ξ hξ
    refine ⟨hΨ0, hΨc3.differentiableAt (by norm_num), ?_, hF_const ξ hξ ξ₀ hξ₀⟩
    exact (by simpa using hΨc3.derivWithin (m := 2) (by norm_num) :
      ContDiffAt ℝ 2 (deriv Ψ) ξ).differentiableAt (by norm_num)

/-! ### 5. Scaling to Canonical Wave Ermakov–Painlevé II (Equation (2.10)) -/

private theorem rpow_three_cube : (Real.rpow 3 (1 / 3 : ℝ)) ^ 3 = 3 := by
  simpa [Real.rpow_natCast] using
    (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3) (1 / 3 : ℝ) 3).symm

/-- Scaling equivalence between Equation `(2.9)` with `ζ = 0` and the canonical wave
Ermakov–Painlevé II equation `(2.10)` with `δ = 3 * λ`, under
`w(z) = 3 ^ (1/3) * Ψ(3 ^ (1/3) * z)`. -/
theorem isErmakovPainleveIIProfileOn_zero_iff_canonicalWave
    {lam : ℝ} {Ψ w : ℝ → ℝ} {I : Set ℝ}
    (hscale : ∀ z : ℝ, w z = Real.rpow 3 (1 / 3 : ℝ) * Ψ (Real.rpow 3 (1 / 3 : ℝ) * z)) :
    IsErmakovPainleveIIProfileOn lam 0 Ψ I ↔
      IsCanonicalWaveErmakovPainleveIIOn (3 * lam) w
        ((fun z ↦ Real.rpow 3 (1 / 3 : ℝ) * z) ⁻¹' I) := by
  set ε : ℝ := Real.rpow 3 (1 / 3 : ℝ)
  have hε0 : ε ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hε3 : ε ^ 3 = 3 := rpow_three_cube
  have hΨ_of_w : ∀ ξ : ℝ, Ψ ξ = ε⁻¹ * w (ξ / ε) := by
    intro ξ; have hw := hscale (ξ / ε); rw [mul_div_cancel₀ ξ hε0] at hw
    rw [hw, ← mul_assoc, inv_mul_cancel₀ hε0, one_mul]
  have hd1 : ∀ z : ℝ, deriv w z = ε ^ 2 * deriv Ψ (ε * z) := by
    intro z
    have heq : w = fun s ↦ ε * Ψ (s * ε) := by ext s; rw [hscale s, mul_comm ε s]
    rw [heq, deriv_const_mul_comp_mul_right hε0 hε0 Ψ z, mul_comm z ε]; ring
  have hd2 : ∀ z : ℝ, deriv (deriv w) z = 3 * deriv (deriv Ψ) (ε * z) := by
    intro z
    have heq : deriv w = fun s ↦ ε ^ 2 * deriv Ψ (s * ε) := by ext s; rw [hd1 s, mul_comm ε s]
    rw [heq, deriv_const_mul_comp_mul_right (pow_ne_zero 2 hε0) hε0 (deriv Ψ) z, mul_comm z ε]
    calc ε ^ 2 * ε * deriv (deriv Ψ) (ε * z) = ε ^ 3 * deriv (deriv Ψ) (ε * z) := by ring
      _ = 3 * deriv (deriv Ψ) (ε * z) := by rw [hε3]
  have hdiff1 : ∀ z : ℝ, DifferentiableAt ℝ w z ↔ DifferentiableAt ℝ Ψ (ε * z) := by
    intro z; constructor
    · intro hw; rw [show Ψ = fun ξ ↦ ε⁻¹ * w (ξ / ε) from funext hΨ_of_w]
      have hw' : DifferentiableAt ℝ w ((ε * z) / ε) := by
        simpa [mul_div_cancel_left₀ z hε0] using hw
      exact (hw'.comp (ε * z) (differentiableAt_id.div_const ε)).const_mul ε⁻¹
    · intro hΨ; rw [show w = fun s ↦ ε * Ψ (ε * s) from funext hscale]
      exact (hΨ.comp z (differentiableAt_id.const_mul ε)).const_mul ε
  have hdiff2 : ∀ z : ℝ,
      DifferentiableAt ℝ (deriv w) z ↔ DifferentiableAt ℝ (deriv Ψ) (ε * z) := by
    intro z; constructor
    · intro hw
      have heq : deriv Ψ = fun ξ ↦ (ε ^ 2)⁻¹ * deriv w (ξ / ε) := by
        ext ξ; rw [hd1 (ξ / ε), mul_div_cancel₀ ξ hε0, ← mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero 2 hε0), one_mul]
      rw [heq]
      have hw' : DifferentiableAt ℝ (deriv w) ((ε * z) / ε) := by
        simpa [mul_div_cancel_left₀ z hε0] using hw
      exact (hw'.comp (ε * z) (differentiableAt_id.div_const ε)).const_mul (ε ^ 2)⁻¹
    · intro hΨ; rw [show deriv w = fun s ↦ ε ^ 2 * deriv Ψ (ε * s) from funext hd1]
      exact (hΨ.comp z (differentiableAt_id.const_mul ε)).const_mul (ε ^ 2)
  have hpt : ∀ z : ℝ,
      (Ψ (ε * z) ≠ 0 ∧ DifferentiableAt ℝ Ψ (ε * z) ∧ DifferentiableAt ℝ (deriv Ψ) (ε * z) ∧
        deriv (deriv Ψ) (ε * z) - 2 * (Ψ (ε * z)) ^ 3 - (1 / 3 : ℝ) * (ε * z) * Ψ (ε * z) -
          (lam / 3 : ℝ) * (Ψ (ε * z)) ^ (-3 : ℤ) = 0) ↔
      (w z ≠ 0 ∧ DifferentiableAt ℝ w z ∧ DifferentiableAt ℝ (deriv w) z ∧
        deriv (deriv w) z = 2 * (w z) ^ 3 + z * w z + (3 * lam) * (w z) ^ (-3 : ℤ)) := by
    intro z; rw [hscale z, ← hdiff1 z, ← hdiff2 z, hd2 z]
    refine and_congr (mul_ne_zero_iff_left hε0).symm
      (and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_)
    have hcube : (ε * Ψ (ε * z)) ^ 3 = 3 * (Ψ (ε * z)) ^ 3 := by
      calc (ε * Ψ (ε * z)) ^ 3 = ε ^ 3 * (Ψ (ε * z)) ^ 3 := by ring
        _ = 3 * (Ψ (ε * z)) ^ 3 := by rw [hε3]
    have hneg3 : (ε * Ψ (ε * z)) ^ (-3 : ℤ) = (1 / 3 : ℝ) * (Ψ (ε * z)) ^ (-3 : ℤ) := by
      rw [mul_zpow, show (-3 : ℤ) = -(3 : ℕ) from rfl, zpow_neg, zpow_natCast, hε3]; ring
    rw [hcube, hneg3]; constructor <;> intro h <;> linarith
  simp only [isErmakovPainleveIIProfileOn_iff, isCanonicalWaveErmakovPainleveIIOn_iff, mem_preimage]
  refine ⟨fun h z hz ↦ (hpt z).mp (h (ε * z) hz), fun h ξ hξ ↦ ?_⟩
  have hz : ε * (ξ / ε) ∈ I := by rwa [mul_div_cancel₀ ξ hε0]
  have hres := (hpt (ξ / ε)).mpr (h (ξ / ε) hz)
  rwa [mul_div_cancel₀ ξ hε0] at hres

/-- Counterexample to the source paper's literal Equation `(2.8)` when `λ ≠ 0`:
if `x` is the similarity ansatz `(2.7)` with `a = 0`, `m = -1/3`, `n = 1/3`, `λ = 1`, `t = 1`,
`y = 0`, and `Ψ(ξ) = 1 + ξ`, then `Ψ` is smooth and nonzero near `ξ = 0`, yet the left-hand
side of the specialized extended mKdV PDE `(2.6)` equals `-16 / 3` whereas the un-augmented
right-hand side printed in `(2.8)` equals `-19 / 3`. -/
theorem eq2_8_printed_form_counterexample :
    let Ψ : ℝ → ℝ := fun ξ ↦ 1 + ξ
    let x := similarityAnsatz 0 (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ
    dt x 0 1 + dyyy x 0 1 - 6 * (x 0 1) ^ 2 * dy x 0 1 +
      (1 : ℝ) * (1 + 0 : ℝ) ^ (-2 : ℤ) * (x 0 1) ^ (-4 : ℤ) * dy x 0 1 = -16 / 3 ∧
    Real.rpow (1 + 0 : ℝ) ((-1 / 3 : ℝ) - 1) *
      (Real.rpow (1 + 0 : ℝ) (-3 * (1 / 3 : ℝ) + 1) *
          deriv (deriv (deriv Ψ)) (similarityVar 0 (1 / 3 : ℝ) 0 1) -
        6 * Real.rpow (1 + 0 : ℝ) (2 * (-1 / 3 : ℝ) - (1 / 3 : ℝ) + 1) *
          (Ψ (similarityVar 0 (1 / 3 : ℝ) 0 1)) ^ 2 *
          deriv Ψ (similarityVar 0 (1 / 3 : ℝ) 0 1) +
        (-1 / 3 : ℝ) * Ψ (similarityVar 0 (1 / 3 : ℝ) 0 1) -
        (1 / 3 : ℝ) * similarityVar 0 (1 / 3 : ℝ) 0 1 *
          deriv Ψ (similarityVar 0 (1 / 3 : ℝ) 0 1)) = -19 / 3 := by
  intro Ψ x
  have hΨ_diff : ∀ ξ : ℝ, DifferentiableAt ℝ Ψ ξ := fun ξ ↦
    (differentiableAt_const 1).add differentiableAt_id
  have hd1 : deriv Ψ = fun _ : ℝ ↦ (1 : ℝ) := by
    ext ξ
    exact ((hasDerivAt_id ξ).const_add (1 : ℝ)).deriv
  have hd2 : deriv (deriv Ψ) = fun _ : ℝ ↦ (0 : ℝ) := by
    rw [hd1]; ext ξ; exact (hasDerivAt_const ξ (1 : ℝ)).deriv
  have hd3 : deriv (deriv (deriv Ψ)) = fun _ : ℝ ↦ (0 : ℝ) := by
    rw [hd2]; ext ξ; exact (hasDerivAt_const ξ (0 : ℝ)).deriv
  have hid := general_similarity_reduction_identity 1 0 (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ 0 1
    (by norm_num) (hΨ_diff _)
  have hξ : similarityVar 0 (1 / 3 : ℝ) 0 1 = 0 := by simp [similarityVar_apply]
  have hpde : dt x 0 1 + dyyy x 0 1 - 6 * (x 0 1) ^ 2 * dy x 0 1 +
      (1 : ℝ) * (1 + 0 : ℝ) ^ (-2 : ℤ) * (x 0 1) ^ (-4 : ℤ) * dy x 0 1 = -16 / 3 := by
    change dt (similarityAnsatz 0 (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) 0 1 +
        dyyy (similarityAnsatz 0 (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) 0 1 -
        6 * (similarityAnsatz 0 (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ 0 1) ^ 2 *
          dy (similarityAnsatz 0 (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) 0 1 +
        (1 : ℝ) * (1 + 0 : ℝ) ^ (-2 : ℤ) *
          (similarityAnsatz 0 (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ 0 1) ^ (-4 : ℤ) *
          dy (similarityAnsatz 0 (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) 0 1 = -16 / 3
    rw [hid, hξ, hd3, hd1]
    norm_num [Ψ]
  have hprinted :
      Real.rpow (1 + 0 : ℝ) ((-1 / 3 : ℝ) - 1) *
        (Real.rpow (1 + 0 : ℝ) (-3 * (1 / 3 : ℝ) + 1) *
            deriv (deriv (deriv Ψ)) (similarityVar 0 (1 / 3 : ℝ) 0 1) -
          6 * Real.rpow (1 + 0 : ℝ) (2 * (-1 / 3 : ℝ) - (1 / 3 : ℝ) + 1) *
            (Ψ (similarityVar 0 (1 / 3 : ℝ) 0 1)) ^ 2 *
            deriv Ψ (similarityVar 0 (1 / 3 : ℝ) 0 1) +
          (-1 / 3 : ℝ) * Ψ (similarityVar 0 (1 / 3 : ℝ) 0 1) -
          (1 / 3 : ℝ) * similarityVar 0 (1 / 3 : ℝ) 0 1 *
            deriv Ψ (similarityVar 0 (1 / 3 : ℝ) 0 1)) = -19 / 3 := by
    rw [hξ, hd3, hd1]
    norm_num [Ψ]
  exact ⟨hpde, hprinted⟩

/-- Any non-constant (`Ψ'(ξ) ≠ 0`) solution `Ψ` of the Ermakov–Painlevé II equation `(2.9)`
induces via `(2.7)` a classical solution of `(2.6)` (`ν = -12, μ = -2`) that fails the source
paper's un-augmented Equation `(2.8)` whenever `λ ≠ 0`. -/
theorem ermakovPainleveII_disproves_printed_eq2_8
    {lam zeta a : ℝ} {Ψ : ℝ → ℝ} {I : Set ℝ} {y t : ℝ}
    (hI : IsOpen I) (hΨ : IsErmakovPainleveIIProfileOn lam zeta Ψ I)
    (ht : 0 < t + a) (hlam : lam ≠ 0)
    (hξ : similarityVar a (1 / 3 : ℝ) y t ∈ I)
    (hΨ' : deriv Ψ (similarityVar a (1 / 3 : ℝ) y t) ≠ 0) :
    let x := similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ
    dt x y t + dyyy x y t - 6 * (x y t) ^ 2 * dy x y t +
        lam * (t + a) ^ (-2 : ℤ) * (x y t) ^ (-4 : ℤ) * dy x y t = 0 ∧
      Real.rpow (t + a) (-3 * (1 / 3 : ℝ) + 1) *
          deriv (deriv (deriv Ψ)) (similarityVar a (1 / 3 : ℝ) y t) -
        6 * Real.rpow (t + a) (2 * (-1 / 3 : ℝ) - (1 / 3 : ℝ) + 1) *
          (Ψ (similarityVar a (1 / 3 : ℝ) y t)) ^ 2 *
          deriv Ψ (similarityVar a (1 / 3 : ℝ) y t) +
        (-1 / 3 : ℝ) * Ψ (similarityVar a (1 / 3 : ℝ) y t) -
        (1 / 3 : ℝ) * similarityVar a (1 / 3 : ℝ) y t *
          deriv Ψ (similarityVar a (1 / 3 : ℝ) y t) ≠ 0 := by
  intro x
  set ξ := similarityVar a (1 / 3 : ℝ) y t
  have hode := third_order_ode_of_ermakovPainleveII hI hΨ hξ
  have hΨ0 : Ψ ξ ≠ 0 := (hΨ ξ hξ).1
  have hΨ1 : DifferentiableAt ℝ Ψ ξ := (hΨ ξ hξ).2.1
  have hpde : dt x y t + dyyy x y t - 6 * (x y t) ^ 2 * dy x y t +
      lam * (t + a) ^ (-2 : ℤ) * (x y t) ^ (-4 : ℤ) * dy x y t = 0 := by
    change dt (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) y t +
        dyyy (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) y t -
        6 * (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ y t) ^ 2 *
          dy (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) y t +
        lam * (t + a) ^ (-2 : ℤ) *
          (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ y t) ^ (-4 : ℤ) *
          dy (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) y t = 0
    rw [third_order_similarity_ode lam a Ψ y t ht hΨ1]
    change Real.rpow (t + a) (-4 / 3 : ℝ) *
        (deriv (deriv (deriv Ψ)) ξ - 6 * (Ψ ξ) ^ 2 * deriv Ψ ξ -
          (1 / 3 : ℝ) * Ψ ξ - (1 / 3 : ℝ) * ξ * deriv Ψ ξ +
          lam * (Ψ ξ) ^ (-4 : ℤ) * deriv Ψ ξ) = 0
    rw [hode, mul_zero]
  have e1 : -3 * (1 / 3 : ℝ) + 1 = 0 := by norm_num
  have e2 : 2 * (-1 / 3 : ℝ) - (1 / 3 : ℝ) + 1 = 0 := by norm_num
  have hz : Real.rpow (t + a) 0 = 1 := Real.rpow_zero (t + a)
  refine ⟨hpde, ?_⟩
  rw [e1, e2, hz]
  have heq :
      1 * deriv (deriv (deriv Ψ)) ξ - 6 * 1 * (Ψ ξ) ^ 2 * deriv Ψ ξ +
          (-1 / 3 : ℝ) * Ψ ξ - (1 / 3 : ℝ) * ξ * deriv Ψ ξ =
        -(lam * (Ψ ξ) ^ (-4 : ℤ) * deriv Ψ ξ) := by
    linarith
  rw [heq]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hlam (zpow_ne_zero _ hΨ0)) hΨ')

/-! ### 6. Induced Reciprocal Similarity Reduction (Equations (3.4)–(3.5)) -/

/-- The induced reciprocal similarity profile
`Φ(x, t) = (t + a) ^ (2/3) / Ψ'(Y(x, t) * (t + a) ^ (-1/3))` from Equations `(3.4)`–`(3.5)`. -/
@[expose] noncomputable def reciprocalSimilarityProfile (a : ℝ) (Ψ : ℝ → ℝ) (Y : ℝ → ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  Real.rpow (t + a) (2 / 3 : ℝ) / deriv Ψ (similarityVar a (1 / 3 : ℝ) (Y x t) t)

/-- Definitional unfolding of `reciprocalSimilarityProfile`. -/
theorem reciprocalSimilarityProfile_def (a : ℝ) (Ψ : ℝ → ℝ) (Y : ℝ → ℝ → ℝ) :
    reciprocalSimilarityProfile a Ψ Y = fun x t ↦
      Real.rpow (t + a) (2 / 3 : ℝ) / deriv Ψ (similarityVar a (1 / 3 : ℝ) (Y x t) t) := rfl

/-- Evaluation lemma for `reciprocalSimilarityProfile`. -/
@[simp]
theorem reciprocalSimilarityProfile_apply (a : ℝ) (Ψ : ℝ → ℝ) (Y : ℝ → ℝ → ℝ) (x t : ℝ) :
    reciprocalSimilarityProfile a Ψ Y x t =
      Real.rpow (t + a) (2 / 3 : ℝ) / deriv Ψ (similarityVar a (1 / 3 : ℝ) (Y x t) t) := rfl

private theorem fourth_deriv_of_ermakovPainleveII {lam zeta : ℝ} {Ψ : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hΨ : IsErmakovPainleveIIProfileOn lam zeta Ψ I) {ξ : ℝ} (hξ : ξ ∈ I) :
    HasDerivAt (deriv (deriv (deriv Ψ)))
      (12 * Ψ ξ * (deriv Ψ ξ) ^ 2 + 6 * (Ψ ξ) ^ 2 * deriv (deriv Ψ) ξ +
        (2 / 3 : ℝ) * deriv Ψ ξ + (1 / 3 : ℝ) * ξ * deriv (deriv Ψ) ξ +
        4 * lam * (Ψ ξ) ^ (-5 : ℤ) * (deriv Ψ ξ) ^ 2 -
        lam * (Ψ ξ) ^ (-4 : ℤ) * deriv (deriv Ψ) ξ) ξ := by
  obtain ⟨hΨ0, hΨ1, hΨ2, _⟩ := hΨ ξ hξ
  let g : ℝ → ℝ := fun s ↦ 6 * (Ψ s) ^ 2 * deriv Ψ s + (1 / 3 : ℝ) * Ψ s +
    (1 / 3 : ℝ) * s * deriv Ψ s - lam * (Ψ s) ^ (-4 : ℤ) * deriv Ψ s
  have hev : g =ᶠ[𝓝 ξ] deriv (deriv (deriv Ψ)) := by
    filter_upwards [hI.mem_nhds hξ] with s hs
    have h0 := third_order_ode_of_ermakovPainleveII hI hΨ hs
    change 6 * (Ψ s) ^ 2 * deriv Ψ s + (1 / 3 : ℝ) * Ψ s +
      (1 / 3 : ℝ) * s * deriv Ψ s - lam * (Ψ s) ^ (-4 : ℤ) * deriv Ψ s = _
    linarith
  have hd1 : HasDerivAt (fun s ↦ 6 * (Ψ s) ^ 2 * deriv Ψ s)
      ((6 * (2 * Ψ ξ * deriv Ψ ξ)) * deriv Ψ ξ + 6 * (Ψ ξ) ^ 2 * deriv (deriv Ψ) ξ) ξ :=
    (by simpa [pow_one] using (hΨ1.hasDerivAt.pow 2).const_mul 6 :
      HasDerivAt (fun s ↦ 6 * (Ψ s) ^ 2) _ ξ).mul hΨ2.hasDerivAt
  have hd2 : HasDerivAt (fun s ↦ (1 / 3 : ℝ) * Ψ s) ((1 / 3 : ℝ) * deriv Ψ ξ) ξ :=
    hΨ1.hasDerivAt.const_mul (1 / 3 : ℝ)
  have hd3 : HasDerivAt (fun s ↦ (1 / 3 : ℝ) * s * deriv Ψ s)
      ((1 / 3 : ℝ) * 1 * deriv Ψ ξ + (1 / 3 : ℝ) * ξ * deriv (deriv Ψ) ξ) ξ :=
    ((hasDerivAt_id ξ).const_mul (1 / 3 : ℝ)).mul hΨ2.hasDerivAt
  have hd4 : HasDerivAt (fun s ↦ lam * (Ψ s) ^ (-4 : ℤ) * deriv Ψ s)
      ((lam * ((-4 : ℤ) * (Ψ ξ) ^ (-4 - 1 : ℤ) * deriv Ψ ξ)) * deriv Ψ ξ +
        lam * (Ψ ξ) ^ (-4 : ℤ) * deriv (deriv Ψ) ξ) ξ :=
    (((hasDerivAt_zpow (-4) (Ψ ξ) (Or.inl hΨ0)).comp ξ hΨ1.hasDerivAt).const_mul lam).mul
      hΨ2.hasDerivAt
  have hg : HasDerivAt g
      (((6 * (2 * Ψ ξ * deriv Ψ ξ)) * deriv Ψ ξ + 6 * (Ψ ξ) ^ 2 * deriv (deriv Ψ) ξ) +
        (1 / 3 : ℝ) * deriv Ψ ξ +
        ((1 / 3 : ℝ) * 1 * deriv Ψ ξ + (1 / 3 : ℝ) * ξ * deriv (deriv Ψ) ξ) -
        ((lam * ((-4 : ℤ) * (Ψ ξ) ^ (-4 - 1 : ℤ) * deriv Ψ ξ)) * deriv Ψ ξ +
          lam * (Ψ ξ) ^ (-4 : ℤ) * deriv (deriv Ψ) ξ)) ξ :=
    ((hd1.add hd2).add hd3).sub hd4
  refine (hg.congr_of_eventuallyEq hev.symm).congr_deriv ?_; norm_num; ring

/-- Induced reciprocal similarity reduction (Equations `(3.4)`–`(3.5)`): if `Ψ` solves `(2.9)` on
an open set `I` with `Ψ' ≠ 0` and `Y(x, t)` is the spatial inverse of the similarity ansatz
`x = (t + a) ^ (-1/3) * Ψ(Y(x, t) * (t + a) ^ (-1/3))` on an open set `Ω`, then
`Φ(x, t) = (t + a) ^ (2/3) / Ψ'(Y(x, t) * (t + a) ^ (-1/3))` solves the reciprocal extended
mKdV equation `(2.1)` with `ν = -12, μ = -2`. -/
theorem reciprocalSimilarityProfile_solves_pde
    {lam zeta a : ℝ} {Ψ : ℝ → ℝ} {Y : ℝ → ℝ → ℝ} {I : Set ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hΨ : IsErmakovPainleveIIProfileOn lam zeta Ψ I)
    (hΨ' : ∀ ξ ∈ I, deriv Ψ ξ ≠ 0)
    (hpos : ∀ p ∈ Ω, 0 < p.2 + a)
    (hmem : ∀ p ∈ Ω, similarityVar a (1 / 3 : ℝ) (Y p.1 p.2) p.2 ∈ I)
    (hinv : ∀ p ∈ Ω, similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ (Y p.1 p.2) p.2 = p.1)
    (hYx : ∀ p ∈ Ω, ContDiffAt ℝ 3 (fun ξ ↦ Y ξ p.2) p.1)
    (hYt : ∀ p ∈ Ω, DifferentiableAt ℝ (fun τ ↦ Y p.1 τ) p.2) :
    IsReciprocalExtendedMKdVSolOn (-12) lam (-2) a (reciprocalSimilarityProfile a Ψ Y) Ω := by
  have hc4 : ContDiffOn ℝ 4 Ψ I := contDiffOn_four_of_ermakovPainleveII hI hΨ
  intro p hp
  rcases p with ⟨x, t⟩
  have ht : 0 < t + a := hpos (x, t) hp
  set s : ℝ := t + a
  set ξ₀ : ℝ := similarityVar a (1 / 3 : ℝ) (Y x t) t
  have hξ₀ : ξ₀ ∈ I := hmem (x, t) hp
  obtain ⟨hΨ0, hΨ1, hΨ2, _⟩ := hΨ ξ₀ hξ₀
  have hΨ'0 : deriv Ψ ξ₀ ≠ 0 := hΨ' ξ₀ hξ₀
  have hs0 : s ≠ 0 := ht.ne'
  have hc4_at : ContDiffAt ℝ 4 Ψ ξ₀ := hc4.contDiffAt (hI.mem_nhds hξ₀)
  have hc3_d1 : ContDiffAt ℝ 3 (deriv Ψ) ξ₀ := by
    simpa using hc4_at.derivWithin (m := 3) (by norm_num)
  have hΨ4 := fourth_deriv_of_ermakovPainleveII hI hΨ hξ₀
  have hx0 : x ≠ 0 := by
    have hi := hinv (x, t) hp; simp only [similarityAnsatz_apply] at hi
    rw [← hi]; exact mul_ne_zero (Real.rpow_pos_of_pos ht _).ne' hΨ0
  have hΦ0 : reciprocalSimilarityProfile a Ψ Y x t ≠ 0 :=
    div_ne_zero (Real.rpow_pos_of_pos ht _).ne' hΨ'0
  have hξx_c3 : ContDiffAt ℝ 3 (fun z ↦ similarityVar a (1 / 3 : ℝ) (Y z t) t) x :=
    (hYx (x, t) hp).mul contDiffAt_const
  have hΦx_c3 : ContDiffAt ℝ 3 (fun z ↦ reciprocalSimilarityProfile a Ψ Y z t) x :=
    contDiffAt_const.div
      (show ContDiffAt ℝ 3 (deriv Ψ ∘ fun z ↦ similarityVar a (1 / 3 : ℝ) (Y z t) t) x from
        hc3_d1.comp x hξx_c3) hΨ'0
  have hξt_diff : DifferentiableAt ℝ (fun τ ↦ similarityVar a (1 / 3 : ℝ) (Y x τ) τ) t :=
    (hYt (x, t) hp).mul (hasDerivAt_rpow_add_const (-(1 / 3 : ℝ)) t hs0).differentiableAt
  have hΦt_diff : DifferentiableAt ℝ (fun τ ↦ reciprocalSimilarityProfile a Ψ Y x τ) t :=
    (hasDerivAt_rpow_add_const (2 / 3 : ℝ) t hs0).differentiableAt.div
      (show DifferentiableAt ℝ (deriv Ψ ∘ fun τ ↦ similarityVar a (1 / 3 : ℝ) (Y x τ) τ) t from
        hΨ2.comp t hξt_diff) hΨ'0
  refine ⟨hΦ0, hx0, hΦx_c3, hΦt_diff, ?_⟩
  let ξx : ℝ → ℝ := fun z ↦ similarityVar a (1 / 3 : ℝ) (Y z t) t
  have hξx_mem : ∀ᶠ z in 𝓝 x, ξx z ∈ I :=
    hξx_c3.continuousAt.preimage_mem_nhds (hI.mem_nhds hξ₀)
  have hΩx : ∀ᶠ z in 𝓝 x, (z, t) ∈ Ω :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
  have hξx_deriv : ∀ᶠ z in 𝓝 x,
      HasDerivAt ξx (Real.rpow s (1 / 3 : ℝ) / deriv Ψ (ξx z)) z := by
    filter_upwards [hΩx, hΩx.eventually_nhds, hξx_mem] with z hz hΩz hξz
    have hΨ1z : DifferentiableAt ℝ Ψ (ξx z) := (hΨ _ hξz).2.1
    have hΨ'z : deriv Ψ (ξx z) ≠ 0 := hΨ' _ hξz
    have hξz_diff : DifferentiableAt ℝ ξx z :=
      ((hYx (z, t) hz).differentiableAt (by norm_num)).mul (differentiableAt_const _)
    have hid : (fun w ↦ w) =ᶠ[𝓝 z] fun w ↦ Real.rpow s (-1 / 3 : ℝ) * Ψ (ξx w) := by
      filter_upwards [hΩz] with w hw
      have hi := hinv (w, t) hw; simpa [similarityAnsatz_apply, ξx, s] using hi.symm
    have hcomp : HasDerivAt (fun w ↦ Real.rpow s (-1 / 3 : ℝ) * Ψ (ξx w))
        (Real.rpow s (-1 / 3 : ℝ) * (deriv Ψ (ξx z) * deriv ξx z)) z :=
      (hΨ1z.hasDerivAt.comp z hξz_diff.hasDerivAt).const_mul _
    have h1 : Real.rpow s (-1 / 3 : ℝ) * (deriv Ψ (ξx z) * deriv ξx z) = 1 :=
      (hcomp.congr_of_eventuallyEq hid).unique (hasDerivAt_id z)
    have hval : deriv ξx z = Real.rpow s (1 / 3 : ℝ) / deriv Ψ (ξx z) := by
      have hs1 : Real.rpow s (-1 / 3 : ℝ) * Real.rpow s (1 / 3 : ℝ) = 1 := by
        rw [rpow_mul_rpow_eq ht (by norm_num : (-1 / 3 : ℝ) + 1 / 3 = 0)]
        simp
      have hne : Real.rpow s (-1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
      have h1' : (Real.rpow s (-1 / 3 : ℝ) * deriv Ψ (ξx z)) * deriv ξx z =
          (Real.rpow s (-1 / 3 : ℝ) * deriv Ψ (ξx z)) *
            (Real.rpow s (1 / 3 : ℝ) / deriv Ψ (ξx z)) := by
        calc (Real.rpow s (-1 / 3 : ℝ) * deriv Ψ (ξx z)) * deriv ξx z
            = Real.rpow s (-1 / 3 : ℝ) * (deriv Ψ (ξx z) * deriv ξx z) := by ring
          _ = 1 := h1
          _ = Real.rpow s (-1 / 3 : ℝ) * Real.rpow s (1 / 3 : ℝ) := hs1.symm
          _ = (Real.rpow s (-1 / 3 : ℝ) * deriv Ψ (ξx z)) *
                (Real.rpow s (1 / 3 : ℝ) / deriv Ψ (ξx z)) := by field_simp [hne, hΨ'z]
      exact mul_left_cancel₀ (mul_ne_zero hne hΨ'z) h1'
    rw [← hval]; exact hξz_diff.hasDerivAt
  have hinvSq_eq : ∀ᶠ z in 𝓝 x,
      invSqProfile (reciprocalSimilarityProfile a Ψ Y) z t =
        Real.rpow s (-4 / 3 : ℝ) * (deriv Ψ (ξx z)) ^ 2 := by
    filter_upwards [hξx_mem] with z _
    simp only [invSqProfile_apply, reciprocalSimilarityProfile_apply, ξx, s]
    have hpow : (Real.rpow s (2 / 3 : ℝ)) ^ (-2 : ℤ) = Real.rpow s (-4 / 3 : ℝ) := by
      rw [rpow_zpow_eq (le_of_lt ht)]; congr 1; norm_num
    rw [div_eq_mul_inv, mul_zpow, hpow, inv_zpow, show (-2 : ℤ) = -(2 : ℕ) from rfl,
      zpow_neg, zpow_natCast, inv_inv]
  have hd1_invSq : ∀ᶠ z in 𝓝 x,
      dx (invSqProfile (reciprocalSimilarityProfile a Ψ Y)) z t =
        2 * Real.rpow s (-1 : ℝ) * deriv (deriv Ψ) (ξx z) := by
    filter_upwards [hξx_mem, hξx_deriv, hinvSq_eq.eventually_nhds] with z hξz hξzd hevz
    have hΨ2z : DifferentiableAt ℝ (deriv Ψ) (ξx z) := (hΨ _ hξz).2.2.1
    have hΨ'z : deriv Ψ (ξx z) ≠ 0 := hΨ' _ hξz
    have hcomp : HasDerivAt (fun w ↦ Real.rpow s (-4 / 3 : ℝ) * (deriv Ψ (ξx w)) ^ 2)
        (Real.rpow s (-4 / 3 : ℝ) * (2 * (deriv Ψ (ξx z)) ^ 1 *
          (deriv (deriv Ψ) (ξx z) * (Real.rpow s (1 / 3 : ℝ) / deriv Ψ (ξx z))))) z :=
      ((hΨ2z.hasDerivAt.comp z hξzd).pow 2).const_mul _
    rw [dx_apply, (hcomp.congr_of_eventuallyEq hevz).deriv]
    have hpow := rpow_mul_rpow_eq ht (by norm_num : (-4 / 3 : ℝ) + 1 / 3 = -1)
    calc Real.rpow s (-4 / 3 : ℝ) *
          (2 * (deriv Ψ (ξx z)) ^ 1 *
            (deriv (deriv Ψ) (ξx z) * (Real.rpow s (1 / 3 : ℝ) / deriv Ψ (ξx z))))
        = 2 * (Real.rpow s (-4 / 3 : ℝ) * Real.rpow s (1 / 3 : ℝ)) *
            deriv (deriv Ψ) (ξx z) * (deriv Ψ (ξx z) / deriv Ψ (ξx z)) := by ring
      _ = 2 * Real.rpow s (-1 : ℝ) * deriv (deriv Ψ) (ξx z) := by
          rw [hpow, div_self hΨ'z, mul_one]
  have hd2_invSq : ∀ᶠ z in 𝓝 x,
      dxx (invSqProfile (reciprocalSimilarityProfile a Ψ Y)) z t =
        2 * Real.rpow s (-2 / 3 : ℝ) *
          (deriv (deriv (deriv Ψ)) (ξx z) / deriv Ψ (ξx z)) := by
    filter_upwards [hξx_mem, hξx_deriv, hd1_invSq.eventually_nhds] with z hξz hξzd hevz
    have hΨ3z : DifferentiableAt ℝ (deriv (deriv Ψ)) (ξx z) := by
      have hc : ContDiffAt ℝ 4 Ψ (ξx z) := hc4.contDiffAt (hI.mem_nhds hξz)
      have hc1 : ContDiffAt ℝ 3 (deriv Ψ) (ξx z) := by
        simpa using hc.derivWithin (m := 3) (by norm_num)
      exact (by simpa using hc1.derivWithin (m := 2) (by norm_num) :
        ContDiffAt ℝ 2 (deriv (deriv Ψ)) (ξx z)).differentiableAt (by norm_num)
    have hcomp : HasDerivAt (fun w ↦ 2 * Real.rpow s (-1 : ℝ) * deriv (deriv Ψ) (ξx w))
        (2 * Real.rpow s (-1 : ℝ) *
          (deriv (deriv (deriv Ψ)) (ξx z) * (Real.rpow s (1 / 3 : ℝ) / deriv Ψ (ξx z)))) z :=
      (hΨ3z.hasDerivAt.comp z hξzd).const_mul _
    rw [dxx_apply, (hcomp.congr_of_eventuallyEq hevz).deriv]
    have hpow := rpow_mul_rpow_eq ht (by norm_num : (-1 : ℝ) + 1 / 3 = -2 / 3)
    calc 2 * Real.rpow s (-1 : ℝ) *
          (deriv (deriv (deriv Ψ)) (ξx z) * (Real.rpow s (1 / 3 : ℝ) / deriv Ψ (ξx z)))
        = 2 * (Real.rpow s (-1 : ℝ) * Real.rpow s (1 / 3 : ℝ)) *
            (deriv (deriv (deriv Ψ)) (ξx z) / deriv Ψ (ξx z)) := by ring
      _ = 2 * Real.rpow s (-2 / 3 : ℝ) *
            (deriv (deriv (deriv Ψ)) (ξx z) / deriv Ψ (ξx z)) := by rw [hpow]
  have hξx_deriv0 : HasDerivAt ξx (Real.rpow s (1 / 3 : ℝ) / deriv Ψ ξ₀) x := by
    simpa [ξx, ξ₀] using hξx_deriv.self_of_nhds
  have hd3_invSq :
      dxxx (invSqProfile (reciprocalSimilarityProfile a Ψ Y)) x t =
        2 * Real.rpow s (-1 / 3 : ℝ) *
          (((12 * Ψ ξ₀ * (deriv Ψ ξ₀) ^ 2 + 6 * (Ψ ξ₀) ^ 2 * deriv (deriv Ψ) ξ₀ +
              (2 / 3 : ℝ) * deriv Ψ ξ₀ + (1 / 3 : ℝ) * ξ₀ * deriv (deriv Ψ) ξ₀ +
              4 * lam * (Ψ ξ₀) ^ (-5 : ℤ) * (deriv Ψ ξ₀) ^ 2 -
              lam * (Ψ ξ₀) ^ (-4 : ℤ) * deriv (deriv Ψ) ξ₀) * deriv Ψ ξ₀ -
            deriv (deriv (deriv Ψ)) ξ₀ * deriv (deriv Ψ) ξ₀) / (deriv Ψ ξ₀) ^ 3) := by
    have hnum : HasDerivAt (fun w ↦ deriv (deriv (deriv Ψ)) (ξx w))
        ((12 * Ψ ξ₀ * (deriv Ψ ξ₀) ^ 2 + 6 * (Ψ ξ₀) ^ 2 * deriv (deriv Ψ) ξ₀ +
            (2 / 3 : ℝ) * deriv Ψ ξ₀ + (1 / 3 : ℝ) * ξ₀ * deriv (deriv Ψ) ξ₀ +
            4 * lam * (Ψ ξ₀) ^ (-5 : ℤ) * (deriv Ψ ξ₀) ^ 2 -
            lam * (Ψ ξ₀) ^ (-4 : ℤ) * deriv (deriv Ψ) ξ₀) *
          (Real.rpow s (1 / 3 : ℝ) / deriv Ψ ξ₀)) x :=
      show HasDerivAt (deriv (deriv (deriv Ψ)) ∘ ξx) _ x from hΨ4.comp x hξx_deriv0
    have hden : HasDerivAt (fun w ↦ deriv Ψ (ξx w))
        (deriv (deriv Ψ) ξ₀ * (Real.rpow s (1 / 3 : ℝ) / deriv Ψ ξ₀)) x :=
      show HasDerivAt (deriv Ψ ∘ ξx) _ x from hΨ2.hasDerivAt.comp x hξx_deriv0
    rw [dxxx_apply, ((hnum.div hden hΨ'0).const_mul _ |>.congr_of_eventuallyEq hd2_invSq).deriv]
    have hpow := rpow_mul_rpow_eq ht (by norm_num : (-2 / 3 : ℝ) + 1 / 3 = -1 / 3)
    calc 2 * Real.rpow s (-2 / 3 : ℝ) *
          ((((12 * Ψ ξ₀ * (deriv Ψ ξ₀) ^ 2 + 6 * (Ψ ξ₀) ^ 2 * deriv (deriv Ψ) ξ₀ +
                (2 / 3 : ℝ) * deriv Ψ ξ₀ + (1 / 3 : ℝ) * ξ₀ * deriv (deriv Ψ) ξ₀ +
                4 * lam * (Ψ ξ₀) ^ (-5 : ℤ) * (deriv Ψ ξ₀) ^ 2 -
                lam * (Ψ ξ₀) ^ (-4 : ℤ) * deriv (deriv Ψ) ξ₀) *
              (Real.rpow s (1 / 3 : ℝ) / deriv Ψ ξ₀)) * deriv Ψ ξ₀ -
            deriv (deriv (deriv Ψ)) ξ₀ *
              (deriv (deriv Ψ) ξ₀ * (Real.rpow s (1 / 3 : ℝ) / deriv Ψ ξ₀))) /
            (deriv Ψ ξ₀) ^ 2)
        = 2 * (Real.rpow s (-2 / 3 : ℝ) * Real.rpow s (1 / 3 : ℝ)) *
            (((12 * Ψ ξ₀ * (deriv Ψ ξ₀) ^ 2 + 6 * (Ψ ξ₀) ^ 2 * deriv (deriv Ψ) ξ₀ +
                (2 / 3 : ℝ) * deriv Ψ ξ₀ + (1 / 3 : ℝ) * ξ₀ * deriv (deriv Ψ) ξ₀ +
                4 * lam * (Ψ ξ₀) ^ (-5 : ℤ) * (deriv Ψ ξ₀) ^ 2 -
                lam * (Ψ ξ₀) ^ (-4 : ℤ) * deriv (deriv Ψ) ξ₀) * deriv Ψ ξ₀ -
              deriv (deriv (deriv Ψ)) ξ₀ * deriv (deriv Ψ) ξ₀) / (deriv Ψ ξ₀) ^ 3) := by
          field_simp [hΨ'0]
      _ = 2 * Real.rpow s (-1 / 3 : ℝ) *
            (((12 * Ψ ξ₀ * (deriv Ψ ξ₀) ^ 2 + 6 * (Ψ ξ₀) ^ 2 * deriv (deriv Ψ) ξ₀ +
                (2 / 3 : ℝ) * deriv Ψ ξ₀ + (1 / 3 : ℝ) * ξ₀ * deriv (deriv Ψ) ξ₀ +
                4 * lam * (Ψ ξ₀) ^ (-5 : ℤ) * (deriv Ψ ξ₀) ^ 2 -
                lam * (Ψ ξ₀) ^ (-4 : ℤ) * deriv (deriv Ψ) ξ₀) * deriv Ψ ξ₀ -
              deriv (deriv (deriv Ψ)) ξ₀ * deriv (deriv Ψ) ξ₀) / (deriv Ψ ξ₀) ^ 3) := by
          rw [hpow]
  let ξt : ℝ → ℝ := fun τ ↦ similarityVar a (1 / 3 : ℝ) (Y x τ) τ
  have hΩt : ∀ᶠ τ in 𝓝 t, (x, τ) ∈ Ω :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
  have hξt_deriv : HasDerivAt ξt (Ψ ξ₀ / (3 * s * deriv Ψ ξ₀)) t := by
    have hr_neg : HasDerivAt (fun τ ↦ Real.rpow (τ + a) (-(1 / 3 : ℝ)))
        ((-(1 / 3 : ℝ)) * Real.rpow s (-4 / 3 : ℝ)) t := by
      convert hasDerivAt_rpow_add_const (-(1 / 3 : ℝ)) t hs0 using 1; dsimp [s]; norm_num
    have hξt_raw : HasDerivAt ξt
        (deriv (fun τ ↦ Y x τ) t * Real.rpow s (-(1 / 3 : ℝ)) +
          Y x t * ((-(1 / 3 : ℝ)) * Real.rpow s (-4 / 3 : ℝ))) t :=
      (hYt (x, t) hp).hasDerivAt.mul hr_neg
    have hX_t : HasDerivAt (fun τ ↦ Real.rpow (τ + a) (-1 / 3 : ℝ) * Ψ (ξt τ))
        (((-1 / 3 : ℝ) * Real.rpow s (-4 / 3 : ℝ)) * Ψ ξ₀ +
          Real.rpow s (-1 / 3 : ℝ) * (deriv Ψ ξ₀ * deriv ξt t)) t := by
      have hr1 : HasDerivAt (fun τ ↦ Real.rpow (τ + a) (-1 / 3 : ℝ))
          ((-1 / 3 : ℝ) * Real.rpow s (-4 / 3 : ℝ)) t := by
        convert hasDerivAt_rpow_add_const (-1 / 3 : ℝ) t hs0 using 1; dsimp [s]; norm_num
      exact hr1.mul (hΨ1.hasDerivAt.comp t hξt_diff.hasDerivAt)
    have hid_t : (fun _ : ℝ ↦ x) =ᶠ[𝓝 t] fun τ ↦ Real.rpow (τ + a) (-1 / 3 : ℝ) * Ψ (ξt τ) := by
      filter_upwards [hΩt] with τ hτ
      have hi := hinv (x, τ) hτ; simpa [similarityAnsatz_apply, ξt] using hi.symm
    have h0 : ((-1 / 3 : ℝ) * Real.rpow s (-4 / 3 : ℝ)) * Ψ ξ₀ +
        Real.rpow s (-1 / 3 : ℝ) * (deriv Ψ ξ₀ * deriv ξt t) = 0 :=
      (hX_t.congr_of_eventuallyEq hid_t).unique (hasDerivAt_const t x)
    have hpow := rpow_mul_rpow_eq ht (by norm_num : (-1 / 3 : ℝ) + -1 = -4 / 3)
    have hs1 : Real.rpow s (-1 : ℝ) = s⁻¹ := Real.rpow_neg_one s
    have hne : Real.rpow s (-1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    have hval : deriv ξt t = Ψ ξ₀ / (3 * s * deriv Ψ ξ₀) := by
      rw [← hpow, hs1] at h0
      have h0' : Real.rpow s (-1 / 3 : ℝ) *
          (deriv Ψ ξ₀ * deriv ξt t - Ψ ξ₀ / (3 * s)) = 0 := by
        calc Real.rpow s (-1 / 3 : ℝ) * (deriv Ψ ξ₀ * deriv ξt t - Ψ ξ₀ / (3 * s))
            = ((-1 / 3 : ℝ) * (Real.rpow s (-1 / 3 : ℝ) * s⁻¹)) * Ψ ξ₀ +
                Real.rpow s (-1 / 3 : ℝ) * (deriv Ψ ξ₀ * deriv ξt t) := by
                field_simp [hs0]
                ring
          _ = 0 := h0
      have h0''' : deriv Ψ ξ₀ * deriv ξt t = Ψ ξ₀ / (3 * s) :=
        sub_eq_zero.mp ((mul_eq_zero.mp h0').resolve_left hne)
      calc deriv ξt t = (deriv Ψ ξ₀ * deriv ξt t) / deriv Ψ ξ₀ := by field_simp [hΨ'0]
        _ = (Ψ ξ₀ / (3 * s)) / deriv Ψ ξ₀ := by rw [h0''']
        _ = Ψ ξ₀ / (3 * s * deriv Ψ ξ₀) := by field_simp [hs0, hΨ'0]
    rw [hξt_raw.deriv] at hval; rw [← hval]; exact hξt_raw
  have hdt_Φ :
      dt (reciprocalSimilarityProfile a Ψ Y) x t =
        Real.rpow s (-1 / 3 : ℝ) *
          ((2 / 3 : ℝ) / deriv Ψ ξ₀ - Ψ ξ₀ * deriv (deriv Ψ) ξ₀ / (3 * (deriv Ψ ξ₀) ^ 3)) := by
    have hr23 : HasDerivAt (fun τ ↦ Real.rpow (τ + a) (2 / 3 : ℝ))
        ((2 / 3 : ℝ) * Real.rpow s (-1 / 3 : ℝ)) t := by
      convert hasDerivAt_rpow_add_const (2 / 3 : ℝ) t hs0 using 1; dsimp [s]; norm_num
    have hden : HasDerivAt (fun τ ↦ deriv Ψ (ξt τ))
        (deriv (deriv Ψ) ξ₀ * (Ψ ξ₀ / (3 * s * deriv Ψ ξ₀))) t :=
      show HasDerivAt (deriv Ψ ∘ ξt) _ t from hΨ2.hasDerivAt.comp t hξt_deriv
    have hquot : HasDerivAt (fun τ ↦ reciprocalSimilarityProfile a Ψ Y x τ)
        ((((2 / 3 : ℝ) * Real.rpow s (-1 / 3 : ℝ)) * deriv Ψ ξ₀ -
          Real.rpow s (2 / 3 : ℝ) * (deriv (deriv Ψ) ξ₀ * (Ψ ξ₀ / (3 * s * deriv Ψ ξ₀)))) /
          (deriv Ψ ξ₀) ^ 2) t :=
      hr23.div hden hΨ'0
    rw [dt_apply, hquot.deriv]
    have hs1 : Real.rpow s (-1 : ℝ) = s⁻¹ := Real.rpow_neg_one s
    have hpow := rpow_mul_rpow_eq ht (by norm_num : (2 / 3 : ℝ) + -1 = -1 / 3)
    calc (((2 / 3 : ℝ) * Real.rpow s (-1 / 3 : ℝ)) * deriv Ψ ξ₀ -
          Real.rpow s (2 / 3 : ℝ) * (deriv (deriv Ψ) ξ₀ * (Ψ ξ₀ / (3 * s * deriv Ψ ξ₀)))) /
          (deriv Ψ ξ₀) ^ 2
        = ((2 / 3 : ℝ) * Real.rpow s (-1 / 3 : ℝ) * deriv Ψ ξ₀ -
            (Real.rpow s (2 / 3 : ℝ) * s⁻¹) *
              (deriv (deriv Ψ) ξ₀ * Ψ ξ₀ / (3 * deriv Ψ ξ₀))) / (deriv Ψ ξ₀) ^ 2 := by
          field_simp [hs0, hΨ'0]
      _ = Real.rpow s (-1 / 3 : ℝ) *
            ((2 / 3 : ℝ) / deriv Ψ ξ₀ - Ψ ξ₀ * deriv (deriv Ψ) ξ₀ / (3 * (deriv Ψ ξ₀) ^ 3)) := by
          rw [← hs1, hpow]; field_simp [hΨ'0]
  have hdx_src :
      dx (sourceTerm (-12) lam (-2) a) x t =
        Real.rpow s (-1 / 3 : ℝ) * (-12 * Ψ ξ₀ - 4 * lam * (Ψ ξ₀) ^ (-5 : ℤ)) := by
    rw [dx_sourceTerm (-12) lam (-2) a t hx0]
    have hx_eq : x = Real.rpow s (-1 / 3 : ℝ) * Ψ ξ₀ := by
      have hi := hinv (x, t) hp; simpa [similarityAnsatz_apply, ξ₀, s] using hi.symm
    rw [hx_eq, mul_zpow, rpow_zpow_eq (le_of_lt ht)]
    have hpow := rpow_mul_rpow_eq ht
      (by norm_num : (-2 : ℝ) + (-1 / 3 : ℝ) * (-5 : ℤ) = -1 / 3)
    calc -12 * (Real.rpow s (-1 / 3 : ℝ) * Ψ ξ₀) -
          4 * lam * Real.rpow s (-2 : ℝ) *
            (Real.rpow s ((-1 / 3 : ℝ) * (-5 : ℤ)) * (Ψ ξ₀) ^ (-5 : ℤ))
        = -12 * Real.rpow s (-1 / 3 : ℝ) * Ψ ξ₀ -
            4 * lam * (Real.rpow s (-2 : ℝ) * Real.rpow s ((-1 / 3 : ℝ) * (-5 : ℤ))) *
              (Ψ ξ₀) ^ (-5 : ℤ) := by ring
      _ = Real.rpow s (-1 / 3 : ℝ) * (-12 * Ψ ξ₀ - 4 * lam * (Ψ ξ₀) ^ (-5 : ℤ)) := by
          rw [hpow]; ring
  have hode3 : deriv (deriv (deriv Ψ)) ξ₀ =
      6 * (Ψ ξ₀) ^ 2 * deriv Ψ ξ₀ + (1 / 3 : ℝ) * Ψ ξ₀ +
        (1 / 3 : ℝ) * ξ₀ * deriv Ψ ξ₀ - lam * (Ψ ξ₀) ^ (-4 : ℤ) * deriv Ψ ξ₀ := by
    linarith [third_order_ode_of_ermakovPainleveII hI hΨ hξ₀]
  rw [hdt_Φ, hd3_invSq, hdx_src, hode3]
  field_simp [hΨ'0]
  ring

end Papers.arxiv_2608_00681
