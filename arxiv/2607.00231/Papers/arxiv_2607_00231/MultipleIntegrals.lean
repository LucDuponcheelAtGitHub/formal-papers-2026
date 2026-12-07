module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roozbeh Gharakhloo, Nicholas S. Witte, "The
   $2j-k$ and $j-2k$ Bi-orthogonal Polynomials on the Unit Circle: Further Properties and
   Riemann-Hilbert Characterizations", arXiv:2607.00231, https://arxiv.org/abs/2607.00231.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.CircularMorris
public import Papers.arxiv_2607_00231.BiOrthogonalExistence

import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Slanted Multiple Integrals, Bi-Bordered Determinants, and Pair Reductions

Slanted multiple integral $\mathcal{D}_n[f]$, Andréief determinant evaluation
$\mathcal{D}_n[f] = D_n^{(0)}[f]$, multiple integral formulas for `polyP` and `polyQ`, bi-bordered
determinants `biBorderedQDet` and `biBorderedPDet`, Lemmas 8, 9,
and 10, and the `[GW]` Theorem 5.9 pair reductions
Eq. (47), Eq. (48), and Eq. (173),
following Gharakhloo and Witte (`arXiv:2607.00231v1`). All results in this module are proved under
standard Lean axioms.

## Main declarations

* `slantedMultiInt`, `slantedMultiInt_eq_detD`: slanted multiple integral Eq. (146) and its
  Andréief determinant representation.
* `unnormPolyP_eval_eq_slantedMultiInt`, `polyP_eval_eq_slantedMultiInt`,
  `unnormPolyQ_eval_eq_slantedMultiInt`, `polyQ_eval_eq_slantedMultiInt`: multiple integral
  representations Eq. (142) and
  Eq. (143).
* `biBorderedQMat`, `biBorderedQDet`, `biBorderedQDet_eq_slantedMultiInt`: bi-bordered $Q$-type
  determinant Eq. (144) and Lemma 8.
* `biBorderedQDet_eq_polyQ_det`, `slantedMultiInt_biBorderedQ_eq`,
  `slantedMultiInt_sum_inv_sq_mul`: Lemmas 9 and
  10.
* `biBorderedPMat`, `biBorderedPDet`, `biBorderedPDet_eq_polyP_det`,
  `slantedMultiInt_biBorderedP_eq`, `polyQ_eval_sq_eq_polyP_pair`, `polyR_eval_sq_eq_polyS_pair`,
  `polyQ_sq_eq_polyP_pair`, `polyR_sq_eq_polyS_pair`: $P$-bi-bordered evaluation and
  Eq. (47), Eq. (48), Eq. (173).

## Source correspondence

* Section 4 Eqs. (143)–(168) (Lemmas 8–10).
* Section 1 Eqs. (47)–(48) and Section 5 Eq. (174).
-/

public section

namespace Papers.arxiv_2607_00231

open MeasureTheory ProbabilityTheory Matrix Polynomial

/-! ### Slanted Multiple Integral and Andréief Identity -/

section SlantedMultiInt

/-- The slanted $n$-fold unit-circle multiple integral Eq. (146):
$\mathcal{D}_n[f] = \frac{1}{n!} \int_{\mathbb{T}^n} \prod_{j=1}^n f(\zeta_j)
\prod_{1\le j < k \le n} (\zeta_k - \zeta_j)(\zeta_k^{-2} - \zeta_j^{-2})\,
\prod \frac{d\zeta_j}{2\pi i \zeta_j}$. -/
noncomputable def slantedMultiInt (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * ∫ θ : Fin n → ℝ,
    (∏ j : Fin n, f (Complex.exp (Complex.I * (θ j : ℂ)))) *
    (∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·),
      (Complex.exp (Complex.I * (θ k : ℂ)) - Complex.exp (Complex.I * (θ j : ℂ))) *
      ((Complex.exp (Complex.I * (θ k : ℂ))) ^ (-2 : ℤ) -
        (Complex.exp (Complex.I * (θ j : ℂ))) ^ (-2 : ℤ)))
    ∂(Measure.pi fun _ : Fin n ↦ zeroTwoPiProbMeasure)

/-- Definitional formula for `slantedMultiInt`. -/
theorem slantedMultiInt_def (f : ℂ → ℂ) (n : ℕ) :
    slantedMultiInt f n = (n.factorial : ℂ)⁻¹ * ∫ θ : Fin n → ℝ,
      (∏ j : Fin n, f (Complex.exp (Complex.I * (θ j : ℂ)))) *
      (∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·),
        (Complex.exp (Complex.I * (θ k : ℂ)) - Complex.exp (Complex.I * (θ j : ℂ))) *
        ((Complex.exp (Complex.I * (θ k : ℂ))) ^ (-2 : ℤ) -
          (Complex.exp (Complex.I * (θ j : ℂ))) ^ (-2 : ℤ)))
      ∂(Measure.pi fun _ : Fin n ↦ zeroTwoPiProbMeasure) := by
  unfold slantedMultiInt; rfl

/-- Base case `slantedMultiInt f 0 = 1`. -/
@[simp, grind =] theorem slantedMultiInt_zero (f : ℂ → ℂ) : slantedMultiInt f 0 = 1 := by
  rw [slantedMultiInt_def]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, Finset.univ_eq_empty,
    Finset.prod_empty, mul_one, MeasureTheory.integral_unique, Measure.real_def,
    Measure.pi_univ, ENNReal.toReal_one, one_smul]

/-- Base case `slantedMultiInt f 1 = circleMoment f 0`. -/
@[simp, grind =] theorem slantedMultiInt_one (f : ℂ → ℂ) :
    slantedMultiInt f 1 = circleMoment f 0 := by
  rw [slantedMultiInt_def]
  have hfilter : ∀ j : Fin 1, Finset.univ.filter (j < ·) = ∅ := fun j ↦
    Finset.filter_eq_empty_iff.mpr fun k _ ↦ by simp [Fin.fin_one_eq_zero j, Fin.fin_one_eq_zero k]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, hfilter, Finset.prod_empty,
    Finset.prod_const_one, mul_one]
  rw [MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ : Fin 1 ↦ ℝ)
    (μ := fun _ : Fin 1 ↦ zeroTwoPiProbMeasure)
    (f := fun _ (t : ℝ) ↦ f (Complex.exp (Complex.I * (t : ℂ)))),
    Fin.prod_univ_one, integral_zeroTwoPiProbMeasure, circleMoment_def,
    Complex.circleFourierCoeff_def]
  simp only [neg_zero, zpow_zero, mul_one]

private lemma exp_I_mul_ne_zero (θ : ℝ) : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 :=
  Complex.exp_ne_zero _

private lemma exp_I_mul_mem_sphere (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_exp_I_mul :
    Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma sphere_ne_zero {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) : ζ ≠ 0 := by
  rw [Metric.mem_sphere, dist_zero_right] at hζ
  exact norm_pos_iff.mp (by rw [hζ]; exact zero_lt_one)

private lemma slanted_vandermonde_eq {n : ℕ} (f : ℂ → ℂ) (θ : Fin n → ℝ) :
    (Matrix.of fun i j : Fin n ↦
        f (Complex.exp (Complex.I * (θ i : ℂ))) *
          (Complex.exp (Complex.I * (θ i : ℂ))) ^ (-2 * (j : ℤ))).det *
      (Matrix.of fun i k : Fin n ↦ (Complex.exp (Complex.I * (θ i : ℂ))) ^ (k : ℤ)).det =
      (∏ j : Fin n, f (Complex.exp (Complex.I * (θ j : ℂ)))) *
      (∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·),
        (Complex.exp (Complex.I * (θ k : ℂ)) - Complex.exp (Complex.I * (θ j : ℂ))) *
        ((Complex.exp (Complex.I * (θ k : ℂ))) ^ (-2 : ℤ) -
          (Complex.exp (Complex.I * (θ j : ℂ))) ^ (-2 : ℤ))) := by
  let ζ : Fin n → ℂ := fun i ↦ Complex.exp (Complex.I * (θ i : ℂ))
  have h1 : (Matrix.of fun i j : Fin n ↦ f (ζ i) * (ζ i) ^ (-2 * (j : ℤ))).det =
      (∏ i : Fin n, f (ζ i)) * (Matrix.vandermonde (fun i ↦ (ζ i) ^ (-2 : ℤ))).det := by
    rw [show (Matrix.of fun i j : Fin n ↦ f (ζ i) * (ζ i) ^ (-2 * (j : ℤ))) =
        Matrix.of fun i j : Fin n ↦ f (ζ i) * Matrix.vandermonde (fun i ↦ (ζ i) ^ (-2 : ℤ)) i j by
      ext i j
      simp only [Matrix.of_apply, Matrix.vandermonde_apply,
        ← _root_.zpow_natCast ((ζ i) ^ (-2 : ℤ)), ← _root_.zpow_mul, mul_comm (-2 : ℤ)]]
    exact Matrix.det_mul_column (fun i ↦ f (ζ i)) _
  have h2 : (Matrix.of fun i k : Fin n ↦ (ζ i) ^ (k : ℤ)).det = (Matrix.vandermonde ζ).det := by
    congr 1
  rw [h1, h2, mul_assoc, mul_comm (Matrix.vandermonde (fun i ↦ (ζ i) ^ (-2 : ℤ))).det]
  congr 1
  rw [Matrix.det_vandermonde, Matrix.det_vandermonde, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [show Finset.Ioi j = Finset.univ.filter (j < ·) by ext k; simp, ← Finset.prod_mul_distrib]

private lemma integrable_slanted_pair {f : ℂ → ℂ} (hf : CircleIntegrable f 0 1)
    {n : ℕ} (j k : Fin n) :
    Integrable (fun t : ℝ ↦
      (f (Complex.exp (Complex.I * (t : ℂ))) *
        (Complex.exp (Complex.I * (t : ℂ))) ^ (-2 * (j : ℤ))) *
      (Complex.exp (Complex.I * (t : ℂ))) ^ (k : ℤ)) zeroTwoPiProbMeasure := by
  rw [integrable_zeroTwoPiProbMeasure_iff]
  have hf' : IntervalIntegrable (fun t : ℝ ↦ f (Complex.exp (Complex.I * (t : ℂ))))
      volume 0 (2 * Real.pi) :=
    ((circleIntegrable_def f 0 1).mp hf).congr fun t _ ↦ by simp [circleMap, mul_comm]
  have hc : Continuous (fun t : ℝ ↦
      (Complex.exp (Complex.I * (t : ℂ))) ^ (-2 * (j : ℤ)) *
        (Complex.exp (Complex.I * (t : ℂ))) ^ (k : ℤ)) :=
    (continuous_exp_I_mul.zpow₀ _ fun t ↦ Or.inl (exp_I_mul_ne_zero t)).mul
      (continuous_exp_I_mul.zpow₀ _ fun t ↦ Or.inl (exp_I_mul_ne_zero t))
  simpa only [mul_assoc] using hf'.mul_continuousOn hc.continuousOn

/-- Integrability of the `slantedMultiInt` integrand when `CircleIntegrable f 0 1`. -/
theorem integrable_slantedMultiInt {f : ℂ → ℂ} (hf : CircleIntegrable f 0 1) (n : ℕ) :
    Integrable (fun θ : Fin n → ℝ ↦
      (∏ j : Fin n, f (Complex.exp (Complex.I * (θ j : ℂ)))) *
      (∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·),
        (Complex.exp (Complex.I * (θ k : ℂ)) - Complex.exp (Complex.I * (θ j : ℂ))) *
        ((Complex.exp (Complex.I * (θ k : ℂ))) ^ (-2 : ℤ) -
          (Complex.exp (Complex.I * (θ j : ℂ))) ^ (-2 : ℤ))))
      (Measure.pi fun _ : Fin n ↦ zeroTwoPiProbMeasure) :=
  (integrable_det_mul_det_measure_complex (integrable_slanted_pair hf)).congr
    (Filter.Eventually.of_forall fun θ ↦ slanted_vandermonde_eq f θ)

/-- **Andréief identity** for the slanted multiple integral:
`slantedMultiInt f n = detD (circleMoment f) 0 n` whenever `CircleIntegrable f 0 1`. -/
theorem slantedMultiInt_eq_detD {f : ℂ → ℂ} (hf : CircleIntegrable f 0 1) (n : ℕ) :
    slantedMultiInt f n = detD (circleMoment f) 0 n := by
  rw [slantedMultiInt_def, detD_def, momentMatD_def]
  simp_rw [← slanted_vandermonde_eq f]
  rw [andreief_integral_eq_det_measure_complex (integrable_slanted_pair hf)]
  congr 1; ext j k
  simp only [Matrix.of_apply, integral_zeroTwoPiProbMeasure, circleMoment_def,
    Complex.circleFourierCoeff_def, add_zero]
  congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [mul_assoc (f _), ← zpow_add₀ (exp_I_mul_ne_zero t)]
  congr 2; ring

private lemma circleIntegrable_const_mul {f : ℂ → ℂ} (hf : CircleIntegrable f 0 1) (c : ℂ) :
    CircleIntegrable (fun ζ ↦ c * f ζ) 0 1 :=
  (circleIntegrable_def _ 0 1).mpr (((circleIntegrable_def _ 0 1).mp hf).const_mul c)

/-- Circle integrability under multiplication by a function continuous on the unit circle. -/
theorem circleIntegrable_mul_continuousOn {w g : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    (hg : ContinuousOn g (Metric.sphere (0 : ℂ) 1)) :
    CircleIntegrable (fun ζ ↦ w ζ * g ζ) 0 1 := by
  rw [circleIntegrable_def] at hw ⊢
  exact hw.mul_continuousOn (hg.comp (continuous_circleMap 0 1).continuousOn fun θ _ ↦ by
    simp [circleMap, mul_comm])

/-- Circle integrability of `w ζ * ζ ^ m` when `CircleIntegrable w 0 1`. -/
theorem circleIntegrable_mul_zpow {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) (m : ℤ) :
    CircleIntegrable (fun ζ ↦ w ζ * ζ ^ m) 0 1 :=
  circleIntegrable_mul_continuousOn hw ((continuousOn_zpow₀ m).mono fun _ hζ ↦ sphere_ne_zero hζ)

private lemma continuousOn_const_sub_id (z : ℂ) :
    ContinuousOn (fun ζ : ℂ ↦ z - ζ) (Metric.sphere (0 : ℂ) 1) :=
  (continuous_const.sub continuous_id).continuousOn

private lemma continuousOn_const_sub_inv_sq (z : ℂ) :
    ContinuousOn (fun ζ : ℂ ↦ z - ζ ^ (-2 : ℤ)) (Metric.sphere (0 : ℂ) 1) :=
  continuousOn_const.sub ((continuousOn_zpow₀ (-2)).mono fun _ hζ ↦ sphere_ne_zero hζ)

/-- Circle integrability of `w ζ * ζ ^ (-r) * (z - ζ)`. -/
theorem circleIntegrable_mul_zpow_sub_zeta {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) (r : ℤ)
    (z : ℂ) :
    CircleIntegrable (fun ζ ↦ w ζ * ζ ^ (-r) * (z - ζ)) 0 1 := by
  simpa only [mul_assoc] using
    circleIntegrable_mul_continuousOn (circleIntegrable_mul_zpow hw (-r))
      (continuousOn_const_sub_id z)

/-- Circle integrability of `w ζ * ζ ^ (-r) * (z - ζ ^ (-2))`. -/
theorem circleIntegrable_mul_zpow_sub_inv_sq {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) (r : ℤ)
    (z : ℂ) :
    CircleIntegrable (fun ζ ↦ w ζ * ζ ^ (-r) * (z - ζ ^ (-2 : ℤ))) 0 1 := by
  simpa only [mul_assoc] using
    circleIntegrable_mul_continuousOn (circleIntegrable_mul_zpow hw (-r))
      (continuousOn_const_sub_inv_sq z)

/-- Circle integrability of `w ζ * ζ ^ (-r) * (z₁ - ζ) * (z₂ - ζ)`. -/
theorem circleIntegrable_mul_zpow_sub_zeta_pair {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    (r : ℤ) (z₁ z₂ : ℂ) :
    CircleIntegrable (fun ζ ↦ w ζ * ζ ^ (-r) * (z₁ - ζ) * (z₂ - ζ)) 0 1 := by
  simpa only [mul_assoc] using
    circleIntegrable_mul_continuousOn (circleIntegrable_mul_zpow_sub_zeta hw r z₁)
      (continuousOn_const_sub_id z₂)

/-- Circle integrability of `w ζ * ζ ^ (-r) * (z₁ - ζ ^ (-2)) * (z₂ - ζ ^ (-2))`. -/
theorem circleIntegrable_mul_zpow_sub_inv_sq_pair {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    (r : ℤ) (z₁ z₂ : ℂ) :
    CircleIntegrable (fun ζ ↦ w ζ * ζ ^ (-r) * (z₁ - ζ ^ (-2 : ℤ)) * (z₂ - ζ ^ (-2 : ℤ))) 0 1 := by
  simpa only [mul_assoc] using
    circleIntegrable_mul_continuousOn (circleIntegrable_mul_zpow_sub_inv_sq hw r z₁)
      (continuousOn_const_sub_inv_sq z₂)

/-- Shifted slanted multiple integral `slantedMultiInt (fun ζ ↦ f ζ * ζ ^ (-r)) n = detD ... r n`.
-/
theorem slantedMultiInt_shift_eq_detD {f : ℂ → ℂ} (hf : CircleIntegrable f 0 1) (r : ℤ)
    (n : ℕ) :
    slantedMultiInt (fun ζ ↦ f ζ * ζ ^ (-r)) n = detD (circleMoment f) r n := by
  rw [slantedMultiInt_eq_detD (circleIntegrable_mul_zpow hf (-r)), detD_def, detD_def]
  congr 1; ext j k; simp only [momentMatD_apply, circleMoment_mul_zpow]; congr 1; ring

/-- Moment formula for `fun ζ ↦ w ζ * ζ ^ (-r) * (z - ζ)`. -/
theorem circleMoment_mul_zpow_sub_zeta {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) (r : ℤ)
    (z : ℂ) (ℓ : ℤ) :
    circleMoment (fun ζ ↦ w ζ * ζ ^ (-r) * (z - ζ)) ℓ =
      z * circleMoment w (ℓ + r) - circleMoment w (ℓ + r - 1) := by
  have hcongr : Set.EqOn (fun ζ ↦ w ζ * ζ ^ (-r) * (z - ζ))
      (fun ζ ↦ z * (w ζ * ζ ^ (-r)) + (-1 : ℂ) * (w ζ * ζ ^ (-r + 1)))
      (Metric.sphere (0 : ℂ) 1) := fun ζ hζ ↦ by
    dsimp only; rw [zpow_add₀ (sphere_ne_zero hζ), zpow_one]; ring
  rw [circleMoment_congr_sphere hcongr ℓ,
    circleMoment_add (circleIntegrable_const_mul (circleIntegrable_mul_zpow hw (-r)) z)
      (circleIntegrable_const_mul (circleIntegrable_mul_zpow hw (-r + 1)) (-1)),
    circleMoment_smul, circleMoment_smul, circleMoment_mul_zpow, circleMoment_mul_zpow,
    show ℓ - (-r) = ℓ + r by ring, show ℓ - (-r + 1) = ℓ + r - 1 by ring]
  ring

/-- Moment formula for `fun ζ ↦ w ζ * ζ ^ (-r) * (z - ζ ^ (-2))`. -/
theorem circleMoment_mul_zpow_sub_inv_sq {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) (r : ℤ)
    (z : ℂ) (ℓ : ℤ) :
    circleMoment (fun ζ ↦ w ζ * ζ ^ (-r) * (z - ζ ^ (-2 : ℤ))) ℓ =
      z * circleMoment w (ℓ + r) - circleMoment w (ℓ + r + 2) := by
  have hcongr : Set.EqOn (fun ζ ↦ w ζ * ζ ^ (-r) * (z - ζ ^ (-2 : ℤ)))
      (fun ζ ↦ z * (w ζ * ζ ^ (-r)) + (-1 : ℂ) * (w ζ * ζ ^ (-r - 2)))
      (Metric.sphere (0 : ℂ) 1) := fun ζ hζ ↦ by
    dsimp only
    rw [show (-r - 2 : ℤ) = -r + (-2 : ℤ) by ring, zpow_add₀ (sphere_ne_zero hζ)]; ring
  rw [circleMoment_congr_sphere hcongr ℓ,
    circleMoment_add (circleIntegrable_const_mul (circleIntegrable_mul_zpow hw (-r)) z)
      (circleIntegrable_const_mul (circleIntegrable_mul_zpow hw (-r - 2)) (-1)),
    circleMoment_smul, circleMoment_smul, circleMoment_mul_zpow, circleMoment_mul_zpow,
    show ℓ - (-r) = ℓ + r by ring, show ℓ - (-r - 2) = ℓ + r + 2 by ring]
  ring

/-- Moment formula for `fun ζ ↦ w ζ * ζ ^ (-r) * (z₁ - ζ) * (z₂ - ζ)`. -/
theorem circleMoment_mul_zpow_sub_zeta_pair {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) (r : ℤ)
    (z₁ z₂ : ℂ) (ℓ : ℤ) :
    circleMoment (fun ζ ↦ w ζ * ζ ^ (-r) * (z₁ - ζ) * (z₂ - ζ)) ℓ =
      z₁ * z₂ * circleMoment w (ℓ + r) - (z₁ + z₂) * circleMoment w (ℓ + r - 1) +
        circleMoment w (ℓ + r - 2) := by
  have hcongr : Set.EqOn (fun ζ ↦ w ζ * ζ ^ (-r) * (z₁ - ζ) * (z₂ - ζ))
      (fun ζ ↦ z₂ * (w ζ * ζ ^ (-r) * (z₁ - ζ)) +
        (-1 : ℂ) * (w ζ * ζ ^ (-(r - 1)) * (z₁ - ζ))) (Metric.sphere (0 : ℂ) 1) := fun ζ hζ ↦ by
    dsimp only; rw [show -(r - 1) = -r + 1 by ring, zpow_add₀ (sphere_ne_zero hζ), zpow_one]; ring
  rw [circleMoment_congr_sphere hcongr ℓ,
    circleMoment_add (circleIntegrable_const_mul (circleIntegrable_mul_zpow_sub_zeta hw r z₁) z₂)
      (circleIntegrable_const_mul (circleIntegrable_mul_zpow_sub_zeta hw (r - 1) z₁) (-1)),
    circleMoment_smul, circleMoment_smul, circleMoment_mul_zpow_sub_zeta hw r z₁,
    circleMoment_mul_zpow_sub_zeta hw (r - 1) z₁,
    show ℓ + (r - 1) = ℓ + r - 1 by ring, show ℓ + r - 1 - 1 = ℓ + r - 2 by ring]
  ring

/-- Moment formula for `fun ζ ↦ w ζ * ζ ^ (-r) * (z₁ - ζ ^ (-2)) * (z₂ - ζ ^ (-2))`. -/
theorem circleMoment_mul_zpow_sub_inv_sq_pair {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) (r : ℤ)
    (z₁ z₂ : ℂ) (ℓ : ℤ) :
    circleMoment (fun ζ ↦ w ζ * ζ ^ (-r) * (z₁ - ζ ^ (-2 : ℤ)) * (z₂ - ζ ^ (-2 : ℤ))) ℓ =
      z₁ * z₂ * circleMoment w (ℓ + r) - (z₁ + z₂) * circleMoment w (ℓ + r + 2) +
        circleMoment w (ℓ + r + 4) := by
  have hcongr : Set.EqOn (fun ζ ↦ w ζ * ζ ^ (-r) * (z₁ - ζ ^ (-2 : ℤ)) * (z₂ - ζ ^ (-2 : ℤ)))
      (fun ζ ↦ z₂ * (w ζ * ζ ^ (-r) * (z₁ - ζ ^ (-2 : ℤ))) +
        (-1 : ℂ) * (w ζ * ζ ^ (-(r + 2)) * (z₁ - ζ ^ (-2 : ℤ))))
      (Metric.sphere (0 : ℂ) 1) := fun ζ hζ ↦ by
    dsimp only; rw [show -(r + 2) = -r + (-2 : ℤ) by ring, zpow_add₀ (sphere_ne_zero hζ)]; ring
  rw [circleMoment_congr_sphere hcongr ℓ,
    circleMoment_add
      (circleIntegrable_const_mul (circleIntegrable_mul_zpow_sub_inv_sq hw r z₁) z₂)
      (circleIntegrable_const_mul (circleIntegrable_mul_zpow_sub_inv_sq hw (r + 2) z₁) (-1)),
    circleMoment_smul, circleMoment_smul, circleMoment_mul_zpow_sub_inv_sq hw r z₁,
    circleMoment_mul_zpow_sub_inv_sq hw (r + 2) z₁,
    show ℓ + (r + 2) = ℓ + r + 2 by ring, show ℓ + r + 2 + 2 = ℓ + r + 4 by ring]
  ring

end SlantedMultiInt

/-! ### Multiple Integral Representations of `P_n` and `Q_n` -/

section PolyMultiInt

private lemma det_bidiag_row_elim {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (z : R)
    (h0 : A 0 (Fin.last m) = 1)
    (hsucc : ∀ j : Fin m, A j.succ (Fin.last m) = z * A j.castSucc (Fin.last m)) :
    A.det = (-1 : R) ^ m *
      (Matrix.of fun j k : Fin m ↦ A j.succ k.castSucc - z * A j.castSucc k.castSucc).det := by
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of fun j i ↦ if j = i then 1 else if (j : ℕ) = (i : ℕ) + 1 then -z else 0
  have hL : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L fun j i
        (hji : OrderDual.toDual i < OrderDual.toDual j) ↦ by
      have hlt : j < i := hji; simp [L, hlt.ne, show (j : ℕ) ≠ (i : ℕ) + 1 by omega]]
    exact Finset.prod_eq_one fun i _ ↦ by simp [L]
  have hne : ∀ j : Fin m, j.succ ≠ j.castSucc := fun j h ↦ by
    have := congrArg Fin.val h; simp at this
  have hmul : A.det = (L * A).det := by rw [Matrix.det_mul, hL, one_mul]
  rw [hmul, Matrix.det_succ_column (L * A) (Fin.last m), Finset.sum_eq_single 0]
  · have hLA0 : (L * A) 0 (Fin.last m) = 1 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [L, hi.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [L, h0]
    have hsub : ((L * A).submatrix (0 : Fin (m + 1)).succAbove (Fin.last m).succAbove) =
        Matrix.of fun j k : Fin m ↦ A j.succ k.castSucc - z * A j.castSucc k.castSucc := by
      ext j k; simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succAbove_last,
        Matrix.of_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_add j.succ j.castSucc (hne j) (fun i _ ⟨hi1, hi2⟩ ↦ by
          simp only [L, Matrix.of_apply, show j.succ ≠ i from hi1.symm, ↓reduceIte, Fin.val_succ,
            show (j : ℕ) + 1 = (i : ℕ) + 1 ↔ j.castSucc = i from by simp [Fin.ext_iff],
            hi2.symm, zero_mul]) (fun h ↦ absurd (Finset.mem_univ _) h)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [L, hne j]; ring
    rw [hLA0, hsub]; simp
  · intro j _ hj0; obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hj0
    have hzero : (L * A) j'.succ (Fin.last m) = 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_add j'.succ j'.castSucc (hne j') (fun i _ ⟨hi1, hi2⟩ ↦ by
          simp only [L, Matrix.of_apply, show j'.succ ≠ i from hi1.symm, ↓reduceIte, Fin.val_succ,
            show (j' : ℕ) + 1 = (i : ℕ) + 1 ↔ j'.castSucc = i from by simp [Fin.ext_iff],
            hi2.symm, zero_mul]) (fun h ↦ absurd (Finset.mem_univ _) h)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [L, hne j', hsucc j']
    simp [hzero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma det_bidiag_col_elim {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (z : R)
    (h0 : A (Fin.last m) 0 = 1)
    (hsucc : ∀ k : Fin m, A (Fin.last m) k.succ = z * A (Fin.last m) k.castSucc) :
    A.det = (-1 : R) ^ m *
      (Matrix.of fun j k : Fin m ↦ A j.castSucc k.succ - z * A j.castSucc k.castSucc).det := by
  rw [← Matrix.det_transpose A, det_bidiag_row_elim Aᵀ z h0 hsucc, ← Matrix.det_transpose]
  congr 1

private lemma det_neg_submatrix_cancel {R : Type*} [CommRing R] {m : ℕ}
    (B : Matrix (Fin m) (Fin m) R) :
    (-1 : R) ^ m * ((-1 : R) • B).det = B.det := by
  rw [Matrix.det_smul, Fintype.card_fin, ← mul_assoc, ← mul_pow]; norm_num

/-- Algebraic determinant representation of `(unnormPolyP w r n).eval z` over any `CommRing`. -/
theorem unnormPolyP_eval_eq_detD {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ) (n : ℕ) (z : R) :
    (unnormPolyP w r n).eval z = detD (fun ℓ ↦ z * w ℓ - w (ℓ - 1)) r n := by
  rw [unnormPolyP_eval, det_bidiag_col_elim _ z (by simp) (fun k ↦ by simp [pow_succ']),
    detD_def]
  have hsub : (Matrix.of fun j k : Fin n ↦
      (Matrix.of fun j k : Fin (n + 1) ↦
        if (j : ℕ) < n then w (2 * (j : ℤ) - (k : ℤ) + r) else z ^ (k : ℕ)) j.castSucc k.succ -
      z * (Matrix.of fun j k : Fin (n + 1) ↦
        if (j : ℕ) < n then w (2 * (j : ℤ) - (k : ℤ) + r) else z ^ (k : ℕ))
          j.castSucc k.castSucc) =
      (-1 : R) • momentMatD (fun ℓ ↦ z * w ℓ - w (ℓ - 1)) r n := by
    ext j k
    simp only [Matrix.of_apply, j.isLt, ↓reduceIte, Fin.val_castSucc, Fin.val_succ,
      Matrix.smul_apply, smul_eq_mul, momentMatD_apply]
    rw [show 2 * (j : ℤ) - ((k : ℕ) + 1 : ℕ) + r = 2 * (j : ℤ) - (k : ℤ) + r - 1 by
      push_cast; ring]; ring
  rw [hsub, det_neg_submatrix_cancel]

/-- Algebraic determinant representation of `(unnormPolyQ w r n).eval z` over any `CommRing`. -/
theorem unnormPolyQ_eval_eq_detD {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ) (n : ℕ) (z : R) :
    (unnormPolyQ w r n).eval z = detD (fun ℓ ↦ z * w ℓ - w (ℓ + 2)) r n := by
  rw [unnormPolyQ_eval, det_bidiag_row_elim _ z (by simp) (fun j ↦ by simp [pow_succ']),
    detD_def]
  have hsub : (Matrix.of fun j k : Fin n ↦
      (Matrix.of fun j k : Fin (n + 1) ↦
        if (k : ℕ) < n then w (2 * (j : ℤ) - (k : ℤ) + r) else z ^ (j : ℕ)) j.succ k.castSucc -
      z * (Matrix.of fun j k : Fin (n + 1) ↦
        if (k : ℕ) < n then w (2 * (j : ℤ) - (k : ℤ) + r) else z ^ (j : ℕ))
          j.castSucc k.castSucc) =
      (-1 : R) • momentMatD (fun ℓ ↦ z * w ℓ - w (ℓ + 2)) r n := by
    ext j k
    simp only [Matrix.of_apply, k.isLt, ↓reduceIte, Fin.val_castSucc, Fin.val_succ,
      Matrix.smul_apply, smul_eq_mul, momentMatD_apply]
    rw [show 2 * ((j : ℕ) + 1 : ℕ) - (k : ℤ) + r = 2 * (j : ℤ) - (k : ℤ) + r + 2 by
      push_cast; ring]; ring
  rw [hsub, det_neg_submatrix_cancel]

/-- Multiple integral representation Eq. (142) for `unnormPolyP`. -/
theorem unnormPolyP_eval_eq_slantedMultiInt {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    (r : ℤ) (n : ℕ) (z : ℂ) :
    (unnormPolyP (circleMoment w) r n).eval z =
      slantedMultiInt (fun ζ ↦ w ζ * ζ ^ (-r) * (z - ζ)) n := by
  rw [unnormPolyP_eval_eq_detD, slantedMultiInt_eq_detD (circleIntegrable_mul_zpow_sub_zeta hw r z),
    detD_def, detD_def]
  congr 1; ext j k; simp only [momentMatD_apply, circleMoment_mul_zpow_sub_zeta hw r z]
  congr 1
  · congr 2; ring
  · congr 1; ring

/-- Multiple integral representation Eq. (142) for `polyP`. -/
theorem polyP_eval_eq_slantedMultiInt {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    {r : ℤ} {n : ℕ} (hD : detD (circleMoment w) r n ≠ 0) (z : ℂ) :
    (polyP (circleMoment w) r n).eval z =
      (detD (circleMoment w) r n)⁻¹ *
        slantedMultiInt (fun ζ ↦ w ζ * ζ ^ (-r) * (z - ζ)) n := by
  rw [eq_inv_mul_iff_mul_eq₀ hD, polyP_eval, ← mul_assoc, mul_inv_cancel₀ hD, one_mul,
    unnormPolyP_eval_eq_slantedMultiInt hw]

/-- Multiple integral representation Eq. (143) for `unnormPolyQ`. -/
theorem unnormPolyQ_eval_eq_slantedMultiInt {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    (r : ℤ) (n : ℕ) (z : ℂ) :
    (unnormPolyQ (circleMoment w) r n).eval z =
      slantedMultiInt (fun ζ ↦ w ζ * ζ ^ (-r) * (z - ζ ^ (-2 : ℤ))) n := by
  rw [unnormPolyQ_eval_eq_detD,
    slantedMultiInt_eq_detD (circleIntegrable_mul_zpow_sub_inv_sq hw r z), detD_def, detD_def]
  congr 1; ext j k; simp only [momentMatD_apply, circleMoment_mul_zpow_sub_inv_sq hw r z]
  congr 1
  · congr 2; ring
  · congr 1; ring

/-- Multiple integral representation Eq. (143) for `polyQ`. -/
theorem polyQ_eval_eq_slantedMultiInt {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    {r : ℤ} {n : ℕ} (hD : detD (circleMoment w) r n ≠ 0) (z : ℂ) :
    (polyQ (circleMoment w) r n).eval z =
      (detD (circleMoment w) r n)⁻¹ *
        slantedMultiInt (fun ζ ↦ w ζ * ζ ^ (-r) * (z - ζ ^ (-2 : ℤ))) n := by
  rw [eq_inv_mul_iff_mul_eq₀ hD, polyQ_eval, ← mul_assoc, mul_inv_cancel₀ hD, one_mul,
    unnormPolyQ_eval_eq_slantedMultiInt hw]

end PolyMultiInt

/-! ### Bi-Bordered Determinants and Evaluations -/

section BiBordered

/-- The $(n+2)\times(n+2)$ bi-bordered $Q$-type matrix Eq. (144). -/
def biBorderedQMat {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ) (n : ℕ) (z₁ z₂ : R) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) R :=
  Matrix.of fun j k : Fin (n + 2) ↦
    if (k : ℕ) < n then w (2 * (j : ℤ) - (k : ℤ) + r)
    else if (k : ℕ) = n then z₂ ^ (j : ℕ)
    else z₁ ^ (j : ℕ)

/-- Definitional formula for `biBorderedQMat`. -/
theorem biBorderedQMat_def {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ) (n : ℕ) (z₁ z₂ : R) :
    biBorderedQMat w r n z₁ z₂ = Matrix.of fun j k : Fin (n + 2) ↦
      if (k : ℕ) < n then w (2 * (j : ℤ) - (k : ℤ) + r)
      else if (k : ℕ) = n then z₂ ^ (j : ℕ)
      else z₁ ^ (j : ℕ) := by
  unfold biBorderedQMat; rfl

/-- Entrywise evaluation of `biBorderedQMat`. -/
@[simp, grind =] theorem biBorderedQMat_apply {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ)
    {n : ℕ} (z₁ z₂ : R) (j k : Fin (n + 2)) :
    biBorderedQMat w r n z₁ z₂ j k =
      if (k : ℕ) < n then w (2 * (j : ℤ) - (k : ℤ) + r)
      else if (k : ℕ) = n then z₂ ^ (j : ℕ)
      else z₁ ^ (j : ℕ) := by
  unfold biBorderedQMat; rfl

/-- The bi-bordered $Q$-type determinant $\det M_n$ in Eq. (144)
(without dividing by $z_1 - z_2$). -/
def biBorderedQDet {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ) (n : ℕ) (z₁ z₂ : R) : R :=
  (biBorderedQMat w r n z₁ z₂).det

/-- Definitional formula for `biBorderedQDet`. -/
theorem biBorderedQDet_def {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ) (n : ℕ) (z₁ z₂ : R) :
    biBorderedQDet w r n z₁ z₂ = (biBorderedQMat w r n z₁ z₂).det := by
  unfold biBorderedQDet; rfl

/-- Base case `biBorderedQDet w r 0 z₁ z₂ = z₁ - z₂`. -/
@[simp, grind =] theorem biBorderedQDet_zero {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ)
    (z₁ z₂ : R) :
    biBorderedQDet w r 0 z₁ z₂ = z₁ - z₂ := by
  rw [biBorderedQDet_def, Matrix.det_fin_two]; simp

/-- Division-free reduction of `biBorderedQDet` to `unnormPolyQ` over any `CommRing`. -/
theorem biBorderedQDet_eq_mul_unnormPolyQ {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ) (n : ℕ)
    (z₁ z₂ : R) :
    biBorderedQDet w r n z₁ z₂ =
      (z₁ - z₂) * (unnormPolyQ (fun ℓ ↦ z₁ * w ℓ - w (ℓ + 2)) r n).eval z₂ := by
  rw [biBorderedQDet_def, biBorderedQMat_def,
    det_bidiag_row_elim _ z₁ (by simp) (fun j ↦ by simp [pow_succ']), unnormPolyQ_eval]
  let c : Fin (n + 1) → R := fun k ↦ if (k : ℕ) < n then 1 else z₁ - z₂
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun j k : Fin (n + 1) ↦
    if (k : ℕ) < n then z₁ * w (2 * (j : ℤ) - (k : ℤ) + r) - w (2 * (j : ℤ) - (k : ℤ) + r + 2)
    else z₂ ^ (j : ℕ)
  have hsub : (Matrix.of fun j k : Fin (n + 1) ↦
      (Matrix.of fun j k : Fin (n + 2) ↦ if (k : ℕ) < n then w (2 * (j : ℤ) - (k : ℤ) + r)
        else if (k : ℕ) = n then z₂ ^ (j : ℕ) else z₁ ^ (j : ℕ)) j.succ k.castSucc -
      z₁ * (Matrix.of fun j k : Fin (n + 2) ↦ if (k : ℕ) < n then w (2 * (j : ℤ) - (k : ℤ) + r)
        else if (k : ℕ) = n then z₂ ^ (j : ℕ) else z₁ ^ (j : ℕ)) j.castSucc k.castSucc) =
      (-1 : R) • Matrix.of fun j k : Fin (n + 1) ↦ c k * M j k := by
    ext j k; simp only [Matrix.of_apply, Fin.val_castSucc, Fin.val_succ, Matrix.smul_apply,
      smul_eq_mul, M, c]
    by_cases hk : (k : ℕ) < n
    · simp only [hk, ↓reduceIte]
      rw [show 2 * ((j : ℕ) + 1 : ℕ) - (k : ℤ) + r = 2 * (j : ℤ) - (k : ℤ) + r + 2 by
        push_cast; ring]; ring
    · have hkn : (k : ℕ) = n := by omega
      simp only [hkn, lt_self_iff_false, ↓reduceIte, pow_succ']; ring
  have hprod : ∏ k : Fin (n + 1), c k = z₁ - z₂ := by
    rw [Fin.prod_univ_castSucc, Finset.prod_eq_one (fun k _ ↦ by simp [c, k.isLt])]; simp [c]
  rw [hsub, det_neg_submatrix_cancel, Matrix.det_mul_row, hprod]

/-- Division-free multiple-integral formula for `biBorderedQDet`. -/
theorem biBorderedQDet_eq_mul_slantedMultiInt {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    (r : ℤ) (n : ℕ) (z₁ z₂ : ℂ) :
    biBorderedQDet (circleMoment w) r n z₁ z₂ =
      (z₁ - z₂) * slantedMultiInt
        (fun ζ ↦ w ζ * ζ ^ (-r) * (z₁ - ζ ^ (-2 : ℤ)) * (z₂ - ζ ^ (-2 : ℤ))) n := by
  have hw1 : (fun ℓ ↦ z₁ * circleMoment w ℓ - circleMoment w (ℓ + 2)) =
      circleMoment (fun ζ ↦ w ζ * (z₁ - ζ ^ (-2 : ℤ))) := by
    ext ℓ; simpa using (circleMoment_mul_zpow_sub_inv_sq hw 0 z₁ ℓ).symm
  have hw2 : CircleIntegrable (fun ζ ↦ w ζ * (z₁ - ζ ^ (-2 : ℤ))) 0 1 := by
    simpa using circleIntegrable_mul_zpow_sub_inv_sq hw 0 z₁
  rw [biBorderedQDet_eq_mul_unnormPolyQ, hw1, unnormPolyQ_eval_eq_slantedMultiInt hw2 r n z₂]
  congr 2; ext ζ; ring

/-- **Lemma 8** (Eq. (144)):
`(z₁ - z₂)⁻¹ * biBorderedQDet (circleMoment w) r n z₁ z₂ = slantedMultiInt ...` for `z₁ ≠ z₂`. -/
theorem biBorderedQDet_eq_slantedMultiInt {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    (r : ℤ) (n : ℕ) {z₁ z₂ : ℂ} (hz : z₁ ≠ z₂) :
    (z₁ - z₂)⁻¹ * biBorderedQDet (circleMoment w) r n z₁ z₂ =
      slantedMultiInt
        (fun ζ ↦ w ζ * ζ ^ (-r) * (z₁ - ζ ^ (-2 : ℤ)) * (z₂ - ζ ^ (-2 : ℤ))) n := by
  rw [biBorderedQDet_eq_mul_slantedMultiInt hw r n z₁ z₂, ← mul_assoc,
    inv_mul_cancel₀ (sub_ne_zero.mpr hz), one_mul]

private lemma det_upperBlock_fin_add_two {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (hzero : ∀ j k : Fin (n + 2), (k : ℕ) < n → (k : ℕ) < (j : ℕ) → M j k = 0) :
    M.det = (∏ j : Fin n, M (Fin.castAdd 2 j) (Fin.castAdd 2 j)) *
      (M (Fin.natAdd n 0) (Fin.natAdd n 0) * M (Fin.natAdd n 1) (Fin.natAdd n 1) -
        M (Fin.natAdd n 0) (Fin.natAdd n 1) * M (Fin.natAdd n 1) (Fin.natAdd n 0)) := by
  rw [← Matrix.det_reindex_self finSumFinEquiv.symm M]
  let A : Matrix (Fin n) (Fin n) R := Matrix.of fun j k ↦ M (Fin.castAdd 2 j) (Fin.castAdd 2 k)
  let B : Matrix (Fin n) (Fin 2) R := Matrix.of fun j k ↦ M (Fin.castAdd 2 j) (Fin.natAdd n k)
  let D : Matrix (Fin 2) (Fin 2) R := Matrix.of fun j k ↦ M (Fin.natAdd n j) (Fin.natAdd n k)
  have hblk : M.reindex finSumFinEquiv.symm finSumFinEquiv.symm = Matrix.fromBlocks A B 0 D := by
    ext j k; rcases j with j | j <;> rcases k with k | k
    · simp [A]
    · simp [B]
    · simp [hzero (Fin.natAdd n j) (Fin.castAdd 2 k) k.isLt (by simp; omega)]
    · simp [D]
  have hAut : A.IsUpperTriangular := fun j k hkj ↦ hzero (Fin.castAdd 2 j) (Fin.castAdd 2 k)
    k.isLt (by simpa using hkj)
  rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_of_isUpperTriangular hAut, Matrix.det_fin_two]
  simp [A, D]

private lemma det_lowerBlock_fin_add_two {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (hzero : ∀ j k : Fin (n + 2), (j : ℕ) < n → (j : ℕ) < (k : ℕ) → M j k = 0) :
    M.det = (∏ j : Fin n, M (Fin.castAdd 2 j) (Fin.castAdd 2 j)) *
      (M (Fin.natAdd n 0) (Fin.natAdd n 0) * M (Fin.natAdd n 1) (Fin.natAdd n 1) -
        M (Fin.natAdd n 0) (Fin.natAdd n 1) * M (Fin.natAdd n 1) (Fin.natAdd n 0)) := by
  rw [← Matrix.det_transpose M, det_upperBlock_fin_add_two Mᵀ (fun j k hk hkj ↦ hzero k j hk hkj)]
  simp only [Matrix.transpose_apply]; ring

private lemma polyQ_eval_eq_sum_fin {K : Type*} [Field K] (w : ℤ → K) (r : ℤ)
    {n j : ℕ} (hj : j < n) (z : K) :
    ∑ l : Fin n, (polyQ w r j).coeff l * z ^ (l : ℕ) = (polyQ w r j).eval z := by
  rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (polyQ_natDegree_le w r j) hj),
    Fin.sum_univ_eq_sum_range (fun l ↦ (polyQ w r j).coeff l * z ^ l)]

private lemma polyP_eval_eq_sum_fin {K : Type*} [Field K] (w : ℤ → K) (r : ℤ)
    {n j : ℕ} (hj : j < n) (z : K) :
    ∑ l : Fin n, (polyP w r j).coeff l * z ^ (l : ℕ) = (polyP w r j).eval z := by
  rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (polyP_natDegree_le w r j) hj),
    Fin.sum_univ_eq_sum_range (fun l ↦ (polyP w r j).coeff l * z ^ l)]

/-- Algebraic evaluation of `biBorderedQDet` in terms of `polyQ w r n` and `polyQ w r (n + 1)`. -/
theorem biBorderedQDet_eq_polyQ_det {K : Type*} [Field K] {w : ℤ → K} {r : ℤ} {n : ℕ}
    (hD : ∀ j ≤ n + 1, detD w r j ≠ 0) (z₁ z₂ : K) :
    biBorderedQDet w r n z₁ z₂ = detD w r n *
      ((polyQ w r n).eval z₂ * (polyQ w r (n + 1)).eval z₁ -
        (polyQ w r n).eval z₁ * (polyQ w r (n + 1)).eval z₂) := by
  have hQdet : (coeffMatQ w r (n + 2)).det = 1 :=
    coeffMatQ_det fun j hj ↦ hD j (Nat.lt_succ_iff.mp hj)
  let A := coeffMatQ w r (n + 2) * biBorderedQMat w r n z₁ z₂
  have hA_lt (j k : Fin (n + 2)) (hk : (k : ℕ) < n) (hkj : (k : ℕ) ≤ (j : ℕ)) :
      A j k = if (k : ℕ) = (j : ℕ) then normH w r j else 0 := by
    simp only [A, Matrix.mul_apply, coeffMatQ_apply, biBorderedQMat_apply, hk, ↓reduceIte]
    exact sum_coeff_polyQ_mul_moment j.isLt hkj (hD j (Nat.lt_succ_iff.mp j.isLt))
  have hA_n (j : Fin (n + 2)) : A j (Fin.natAdd n 0) = (polyQ w r j).eval z₂ := by
    simpa [A, Matrix.mul_apply, coeffMatQ_apply] using polyQ_eval_eq_sum_fin w r j.isLt z₂
  have hA_n1 (j : Fin (n + 2)) : A j (Fin.natAdd n 1) = (polyQ w r j).eval z₁ := by
    simpa [A, Matrix.mul_apply, coeffMatQ_apply, show ¬ n + 1 < n by omega,
      show n + 1 ≠ n by omega] using polyQ_eval_eq_sum_fin w r j.isLt z₁
  rw [biBorderedQDet_def, ← one_mul (biBorderedQMat w r n z₁ z₂).det, ← hQdet, ← Matrix.det_mul]
  change A.det = _
  rw [det_upperBlock_fin_add_two A (fun j k hk hkj ↦ by
      rw [hA_lt j k hk hkj.le, ite_eq_right_iff.mpr (fun h ↦ absurd h hkj.ne)]),
    detD_eq_prod_normH fun j hj ↦ hD j (by omega), ← Fin.prod_univ_eq_prod_range,
    show (∏ j : Fin n, A (Fin.castAdd 2 j) (Fin.castAdd 2 j)) = ∏ j : Fin n, normH w r j from
      Finset.prod_congr rfl fun j _ ↦ by
        have hd := hA_lt (Fin.castAdd 2 j) (Fin.castAdd 2 j) j.isLt le_rfl
        simp only [↓reduceIte, Fin.val_castAdd] at hd; exact hd,
    hA_n, hA_n1, hA_n, hA_n1]
  simp only [Fin.val_natAdd, Fin.val_zero, Fin.val_one, Nat.add_zero]

/-- Division-free form of Lemma 9 valid for all `z₁, z₂ : ℂ`. -/
theorem mul_sub_slantedMultiInt_biBorderedQ_eq {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    {r : ℤ} {n : ℕ} (hD : ∀ j ≤ n + 1, detD (circleMoment w) r j ≠ 0) (z₁ z₂ : ℂ) :
    (z₂ - z₁) * slantedMultiInt
        (fun ζ ↦ w ζ * ζ ^ (-r) * (z₁ - ζ ^ (-2 : ℤ)) * (z₂ - ζ ^ (-2 : ℤ))) n =
      detD (circleMoment w) r n *
        ((polyQ (circleMoment w) r n).eval z₁ * (polyQ (circleMoment w) r (n + 1)).eval z₂ -
          (polyQ (circleMoment w) r n).eval z₂ * (polyQ (circleMoment w) r (n + 1)).eval z₁) := by
  have h1 := biBorderedQDet_eq_mul_slantedMultiInt hw r n z₁ z₂
  have h2 := biBorderedQDet_eq_polyQ_det hD z₁ z₂
  linear_combination h1 - h2

/-- **Lemma 9** (Eq. (151)):
evaluation of the bi-bordered slanted multiple integral in terms of `polyQ`. -/
theorem slantedMultiInt_biBorderedQ_eq {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    {r : ℤ} {n : ℕ} (hD : ∀ j ≤ n + 1, detD (circleMoment w) r j ≠ 0)
    {z₁ z₂ : ℂ} (hz : z₁ ≠ z₂) :
    slantedMultiInt
        (fun ζ ↦ w ζ * ζ ^ (-r) * (z₁ - ζ ^ (-2 : ℤ)) * (z₂ - ζ ^ (-2 : ℤ))) n =
      detD (circleMoment w) r n *
        ((polyQ (circleMoment w) r n).eval z₁ * (polyQ (circleMoment w) r (n + 1)).eval z₂ -
          (polyQ (circleMoment w) r n).eval z₂ * (polyQ (circleMoment w) r (n + 1)).eval z₁) /
        (z₂ - z₁) :=
  eq_div_of_mul_eq (sub_ne_zero.mpr hz.symm)
    (by rw [mul_comm]; exact mul_sub_slantedMultiInt_biBorderedQ_eq hw hD z₁ z₂)

private lemma prod_X_sub_C_coeff_card {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    (∏ m ∈ s, (Polynomial.X - Polynomial.C (a m))).natDegree ≤ s.card ∧
      (∏ m ∈ s, (Polynomial.X - Polynomial.C (a m))).coeff s.card = 1 ∧
      (Polynomial.X * ∏ m ∈ s, (Polynomial.X - Polynomial.C (a m))).coeff s.card =
        - ∑ m ∈ s, a m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert m s hm ih =>
    have hmul : ∏ i ∈ insert m s, (Polynomial.X - Polynomial.C (a i)) =
        (Polynomial.X - Polynomial.C (a m)) * ∏ i ∈ s, (Polynomial.X - Polynomial.C (a i)) :=
      Finset.prod_insert hm
    set P := ∏ i ∈ s, (Polynomial.X - Polynomial.C (a i))
    have hdeg1 : (Polynomial.X - Polynomial.C (a m) : Polynomial ℂ).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
    refine ⟨?_, ?_, ?_⟩
    · rw [hmul, Finset.card_insert_of_notMem hm]
      exact Polynomial.natDegree_mul_le.trans (by omega)
    · rw [hmul, Finset.card_insert_of_notMem hm, sub_mul, Polynomial.coeff_sub,
        Polynomial.coeff_X_mul, ih.2.1, Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt (ih.1.trans_lt (Nat.lt_succ_self _)),
        mul_zero, sub_zero]
    · rw [hmul, Finset.card_insert_of_notMem hm, Polynomial.coeff_X_mul, sub_mul,
        Polynomial.coeff_sub, Polynomial.coeff_C_mul, ih.2.1, Finset.sum_insert hm]
      linear_combination ih.2.2

private lemma continuous_bounded_prod_X_sub_C_coeff {n : ℕ} (s : Finset (Fin n)) (d : ℕ) :
    Continuous (fun θ : Fin n → ℝ ↦
      (∏ m ∈ s, (Polynomial.X -
        Polynomial.C ((Complex.exp (Complex.I * (θ m : ℂ))) ^ (-2 : ℤ)))).coeff d) ∧
      ∃ C : ℝ, ∀ θ : Fin n → ℝ,
        ‖(∏ m ∈ s, (Polynomial.X -
          Polynomial.C ((Complex.exp (Complex.I * (θ m : ℂ))) ^ (-2 : ℤ)))).coeff d‖ ≤ C := by
  induction s using Finset.induction_on generalizing d with
  | empty =>
    simp only [Finset.prod_empty, Polynomial.coeff_one]
    exact ⟨continuous_const, ⟨1, fun _ ↦ by split_ifs <;> norm_num⟩⟩
  | @insert m s hm ih =>
    have hmul (θ : Fin n → ℝ) := Finset.prod_insert (f := fun i : Fin n ↦
      Polynomial.X - Polynomial.C ((Complex.exp (Complex.I * (θ i : ℂ))) ^ (-2 : ℤ))) hm
    have ha_cont : Continuous (fun θ : Fin n → ℝ ↦
        (Complex.exp (Complex.I * (θ m : ℂ))) ^ (-2 : ℤ)) :=
      (continuous_exp_I_mul.comp (continuous_apply m)).zpow₀ _ fun θ ↦
        Or.inl (exp_I_mul_ne_zero (θ m))
    have ha_norm (θ : Fin n → ℝ) : ‖(Complex.exp (Complex.I * (θ m : ℂ))) ^ (-2 : ℤ)‖ = 1 := by
      rw [norm_zpow, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, _root_.one_zpow]
    cases d with
    | zero =>
      obtain ⟨hc0, C0, hC0⟩ := ih 0
      have h0 (θ : Fin n → ℝ) :
          (∏ i ∈ insert m s, (Polynomial.X -
            Polynomial.C ((Complex.exp (Complex.I * (θ i : ℂ))) ^ (-2 : ℤ)))).coeff 0 =
            -((Complex.exp (Complex.I * (θ m : ℂ))) ^ (-2 : ℤ)) *
              (∏ i ∈ s, (Polynomial.X -
                Polynomial.C ((Complex.exp (Complex.I * (θ i : ℂ))) ^ (-2 : ℤ)))).coeff 0 := by
        rw [hmul, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, zero_sub,
          Polynomial.coeff_C_mul]; ring
      simp_rw [h0]; refine ⟨(ha_cont.neg).mul hc0, C0, fun θ ↦ ?_⟩
      rw [norm_mul, norm_neg, ha_norm θ, one_mul]; exact hC0 θ
    | succ d =>
      obtain ⟨hc1, C1, hC1⟩ := ih d; obtain ⟨hc2, C2, hC2⟩ := ih (d + 1)
      have h1 (θ : Fin n → ℝ) :
          (∏ i ∈ insert m s, (Polynomial.X -
            Polynomial.C ((Complex.exp (Complex.I * (θ i : ℂ))) ^ (-2 : ℤ)))).coeff (d + 1) =
            (∏ i ∈ s, (Polynomial.X -
              Polynomial.C ((Complex.exp (Complex.I * (θ i : ℂ))) ^ (-2 : ℤ)))).coeff d -
              (Complex.exp (Complex.I * (θ m : ℂ))) ^ (-2 : ℤ) *
                (∏ i ∈ s, (Polynomial.X -
                  Polynomial.C ((Complex.exp (Complex.I * (θ i : ℂ))) ^ (-2 : ℤ)))).coeff
                    (d + 1) := by
        rw [hmul, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      simp_rw [h1]; refine ⟨hc1.sub (ha_cont.mul hc2), C1 + C2, fun θ ↦ (norm_sub_le _ _).trans ?_⟩
      rw [norm_mul, ha_norm θ, one_mul]; exact add_le_add (hC1 θ) (hC2 θ)

/-- **Lemma 10** (Eq. (167)):
multiple integral with an extra $\sum_{l=1}^n \zeta_l^{-2}$ factor. -/
theorem slantedMultiInt_sum_inv_sq_mul {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    {r : ℤ} {n : ℕ} (hD : ∀ j ≤ n + 1, detD (circleMoment w) r j ≠ 0) (z : ℂ) :
    (n.factorial : ℂ)⁻¹ * ∫ θ : Fin n → ℝ,
      (∏ j : Fin n, w (Complex.exp (Complex.I * (θ j : ℂ))) *
        (Complex.exp (Complex.I * (θ j : ℂ))) ^ (-r)) *
      (∑ l : Fin n, (Complex.exp (Complex.I * (θ l : ℂ))) ^ (-2 : ℤ)) *
      (∏ m : Fin n, (z - (Complex.exp (Complex.I * (θ m : ℂ))) ^ (-2 : ℤ))) *
      (∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·),
        (Complex.exp (Complex.I * (θ k : ℂ)) - Complex.exp (Complex.I * (θ j : ℂ))) *
        ((Complex.exp (Complex.I * (θ k : ℂ))) ^ (-2 : ℤ) -
          (Complex.exp (Complex.I * (θ j : ℂ))) ^ (-2 : ℤ)))
      ∂(Measure.pi fun _ : Fin n ↦ zeroTwoPiProbMeasure) =
      -detD (circleMoment w) r n *
        ((z + subLeadQ (circleMoment w) r (n + 1) 1) * (polyQ (circleMoment w) r n).eval z -
          (polyQ (circleMoment w) r (n + 1)).eval z) := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ zeroTwoPiProbMeasure
  let ζ : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (t : ℂ))
  let g : (Fin n → ℝ) → ℂ := fun θ ↦
    (∏ j : Fin n, w (ζ (θ j)) * (ζ (θ j)) ^ (-r) * (z - (ζ (θ j)) ^ (-2 : ℤ))) *
    (∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·),
      (ζ (θ k) - ζ (θ j)) * ((ζ (θ k)) ^ (-2 : ℤ) - (ζ (θ j)) ^ (-2 : ℤ)))
  have hg_int : Integrable g μ :=
    integrable_slantedMultiInt (circleIntegrable_mul_zpow_sub_inv_sq hw r z) n
  have hg_val : (n.factorial : ℂ)⁻¹ * ∫ θ, g θ ∂μ =
      detD (circleMoment w) r n * (polyQ (circleMoment w) r n).eval z := by
    have hq := unnormPolyQ_eval_eq_slantedMultiInt hw r n z
    rw [slantedMultiInt_def] at hq
    rw [← hq, polyQ_eval, ← mul_assoc, mul_inv_cancel₀ (hD n (by omega)), one_mul]
  let Qθ (θ : Fin n → ℝ) : Polynomial ℂ :=
    ∏ m : Fin n, (Polynomial.X - Polynomial.C ((ζ (θ m)) ^ (-2 : ℤ)))
  let Pθ (θ : Fin n → ℝ) : Polynomial ℂ := (Polynomial.X - Polynomial.C z) * Qθ θ
  have hP_deg (θ : Fin n → ℝ) : (Pθ θ).natDegree ≤ n + 1 := by
    have h1 : (Polynomial.X - Polynomial.C z : Polynomial ℂ).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
    have h2 : (Qθ θ).natDegree ≤ n := by
      simpa only [Finset.card_fin] using (prod_X_sub_C_coeff_card Finset.univ
        (fun m ↦ (ζ (θ m)) ^ (-2 : ℤ))).1
    exact Polynomial.natDegree_mul_le.trans (by omega)
  have hP_coeff_n (θ : Fin n → ℝ) :
      (Pθ θ).coeff n = - ∑ l : Fin n, (ζ (θ l)) ^ (-2 : ℤ) - z := by
    have hcard := prod_X_sub_C_coeff_card (Finset.univ : Finset (Fin n))
      (fun m ↦ (ζ (θ m)) ^ (-2 : ℤ))
    simp only [Finset.card_fin] at hcard
    rw [show Pθ θ = (Polynomial.X - Polynomial.C z) * Qθ θ from rfl, sub_mul,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul, hcard.2.2, hcard.2.1, mul_one]
  have hP_cont (d : ℕ) : Continuous (fun θ : Fin n → ℝ ↦ (Pθ θ).coeff d) ∧
      ∃ C : ℝ, ∀ θ : Fin n → ℝ, ‖(Pθ θ).coeff d‖ ≤ C := by
    cases d with
    | zero =>
      obtain ⟨hc, C, hC⟩ := continuous_bounded_prod_X_sub_C_coeff (n := n) Finset.univ 0
      have h0 (θ : Fin n → ℝ) : (Pθ θ).coeff 0 = -z * (Qθ θ).coeff 0 := by
        simp [Pθ, sub_mul]
      simp_rw [h0]
      refine ⟨continuous_const.mul hc, ‖-z‖ * C, fun θ ↦ ?_⟩
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC θ) (norm_nonneg _)
    | succ d =>
      obtain ⟨hc1, C1, hC1⟩ := continuous_bounded_prod_X_sub_C_coeff (n := n) Finset.univ d
      obtain ⟨hc2, C2, hC2⟩ := continuous_bounded_prod_X_sub_C_coeff (n := n) Finset.univ (d + 1)
      have h1 (θ : Fin n → ℝ) :
          (Pθ θ).coeff (d + 1) = (Qθ θ).coeff d - z * (Qθ θ).coeff (d + 1) := by
        simp [Pθ, sub_mul]
      simp_rw [h1]
      refine ⟨hc1.sub (continuous_const.mul hc2), C1 + ‖z‖ * C2, fun θ ↦ (norm_sub_le _ _).trans ?_⟩
      rw [norm_mul]
      exact add_le_add (hC1 θ) (mul_le_mul_of_nonneg_left (hC2 θ) (norm_nonneg _))
  have hgP_int (d : ℕ) : Integrable (fun θ ↦ g θ * (Pθ θ).coeff d) μ := by
    obtain ⟨hc, C, hC⟩ := hP_cont d
    refine (hg_int.norm.const_mul (max C 0)).mono'
      (hg_int.aestronglyMeasurable.mul hc.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun θ ↦ ?_)
    rw [norm_mul, mul_comm (max C 0)]
    exact mul_le_mul_of_nonneg_left ((hC θ).trans (le_max_left _ _)) (norm_nonneg _)
  let L : Polynomial ℂ := ∑ d ∈ Finset.range (n + 2),
    Polynomial.C ((n.factorial : ℂ)⁻¹ * ∫ θ, g θ * (Pθ θ).coeff d ∂μ) * Polynomial.X ^ d
  let R : Polynomial ℂ := Polynomial.C (detD (circleMoment w) r n) *
    (Polynomial.C ((polyQ (circleMoment w) r n).eval z) * polyQ (circleMoment w) r (n + 1) -
      polyQ (circleMoment w) r n * Polynomial.C ((polyQ (circleMoment w) r (n + 1)).eval z))
  have hLR_eval (z₂ : ℂ) : L.eval z₂ = R.eval z₂ := by
    have hL : L.eval z₂ = (n.factorial : ℂ)⁻¹ * ∫ θ, g θ * (Pθ θ).eval z₂ ∂μ := by
      dsimp only [L]
      rw [← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      simp_rw [← integral_mul_const]
      rw [← integral_finsetSum _ fun d _ ↦ (hgP_int d).mul_const (z₂ ^ d)]
      congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
      dsimp only
      rw [Polynomial.eval_eq_sum_range' ((hP_deg θ).trans_lt (Nat.lt_succ_self (n + 1))),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    have hP_eval (θ : Fin n → ℝ) :
        (Pθ θ).eval z₂ = (z₂ - z) * ∏ m : Fin n, (z₂ - (ζ (θ m)) ^ (-2 : ℤ)) := by
      simp [Pθ, Qθ, Polynomial.eval_prod]
    have hRHS : (n.factorial : ℂ)⁻¹ * ∫ θ, g θ * (Pθ θ).eval z₂ ∂μ =
        (z₂ - z) * slantedMultiInt
          (fun η ↦ w η * η ^ (-r) * (z - η ^ (-2 : ℤ)) * (z₂ - η ^ (-2 : ℤ))) n := by
      simp_rw [hP_eval]
      rw [slantedMultiInt_def, mul_comm (z₂ - z), mul_assoc]
      congr 1; rw [← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
      dsimp only [g]
      rw [Finset.prod_mul_distrib (f := fun j : Fin n ↦ w (ζ (θ j)) * (ζ (θ j)) ^ (-r) *
        (z - (ζ (θ j)) ^ (-2 : ℤ))) (g := fun j : Fin n ↦ z₂ - (ζ (θ j)) ^ (-2 : ℤ))]; ring
    rw [hL, hRHS, mul_sub_slantedMultiInt_biBorderedQ_eq hw hD z z₂]; simp [R]
  have hcoeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff n) (Polynomial.funext hLR_eval)
  have hL_coeff : L.coeff n =
      -((n.factorial : ℂ)⁻¹ * ∫ θ, g θ * (∑ l : Fin n, (ζ (θ l)) ^ (-2 : ℤ)) ∂μ) -
        z * (detD (circleMoment w) r n * (polyQ (circleMoment w) r n).eval z) := by
    have hsum : L.coeff n = ∑ d ∈ Finset.range (n + 2),
        ((n.factorial : ℂ)⁻¹ * ∫ θ, g θ * (Pθ θ).coeff d ∂μ) *
          (if n = d then (1 : ℂ) else 0) := by
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      refine Finset.sum_congr rfl fun d _ ↦ by split_ifs <;> simp
    rw [hsum, Finset.sum_eq_single n (fun d _ hdn ↦ by simp [hdn.symm])
      (fun hn ↦ absurd (Finset.mem_range.mpr (by omega)) hn)]
    simp only [↓reduceIte, mul_one]; simp_rw [hP_coeff_n]
    have hint_sum : Integrable (fun θ ↦ g θ * (-∑ l : Fin n, (ζ (θ l)) ^ (-2 : ℤ))) μ := by
      rw [show (fun θ ↦ g θ * (-∑ l : Fin n, (ζ (θ l)) ^ (-2 : ℤ))) =
          fun θ ↦ (g θ * (Pθ θ).coeff n) + z * g θ from funext fun θ ↦ by rw [hP_coeff_n]; ring]
      exact (hgP_int n).add (hg_int.const_mul z)
    rw [show (fun θ ↦ g θ * (-∑ l : Fin n, (ζ (θ l)) ^ (-2 : ℤ) - z)) =
        fun θ ↦ g θ * (-∑ l : Fin n, (ζ (θ l)) ^ (-2 : ℤ)) - z * g θ from funext fun θ ↦ by ring,
      integral_sub hint_sum (hg_int.const_mul z),
      show (fun θ ↦ g θ * (-∑ l : Fin n, (ζ (θ l)) ^ (-2 : ℤ))) =
        fun θ ↦ -(g θ * (∑ l : Fin n, (ζ (θ l)) ^ (-2 : ℤ))) from funext fun θ ↦ by ring,
      integral_neg, integral_const_mul, mul_sub, mul_neg, ← mul_assoc (n.factorial : ℂ)⁻¹ z,
      mul_comm (n.factorial : ℂ)⁻¹ z, mul_assoc z, hg_val]
  have hR_coeff : R.coeff n = detD (circleMoment w) r n *
      ((polyQ (circleMoment w) r n).eval z * subLeadQ (circleMoment w) r (n + 1) 1 -
        (polyQ (circleMoment w) r (n + 1)).eval z) := by
    simp only [R, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_mul_C,
      polyQ_coeff_self (hD n (by omega)), one_mul,
      subLeadQ_of_le (circleMoment w) r (show 1 ≤ n + 1 by omega), Nat.add_sub_cancel]
  rw [hL_coeff, hR_coeff] at hcoeff
  have hint_eq : (n.factorial : ℂ)⁻¹ * ∫ θ : Fin n → ℝ,
      (∏ j : Fin n, w (ζ (θ j)) * (ζ (θ j)) ^ (-r)) *
      (∑ l : Fin n, (ζ (θ l)) ^ (-2 : ℤ)) * (∏ m : Fin n, (z - (ζ (θ m)) ^ (-2 : ℤ))) *
      (∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·),
        (ζ (θ k) - ζ (θ j)) * ((ζ (θ k)) ^ (-2 : ℤ) - (ζ (θ j)) ^ (-2 : ℤ))) ∂μ =
      (n.factorial : ℂ)⁻¹ * ∫ θ, g θ * (∑ l : Fin n, (ζ (θ l)) ^ (-2 : ℤ)) ∂μ := by
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only [g]
    rw [Finset.prod_mul_distrib (f := fun j : Fin n ↦ w (ζ (θ j)) * (ζ (θ j)) ^ (-r))
      (g := fun j : Fin n ↦ z - (ζ (θ j)) ^ (-2 : ℤ))]; ring
  rw [hint_eq]; linear_combination -hcoeff

end BiBordered

/-! ### Bi-Bordered $P$-Determinant and `[GW]` Theorem 5.9 Pair Reductions -/

section PairReductions

/-- The $(n+2)\times(n+2)$ bi-bordered $P$-type matrix. -/
def biBorderedPMat {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ) (n : ℕ) (z₁ z₂ : R) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) R :=
  Matrix.of fun j k : Fin (n + 2) ↦
    if (j : ℕ) < n then w (2 * (j : ℤ) - (k : ℤ) + r)
    else if (j : ℕ) = n then z₂ ^ (k : ℕ)
    else z₁ ^ (k : ℕ)

/-- Definitional formula for `biBorderedPMat`. -/
theorem biBorderedPMat_def {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ) (n : ℕ) (z₁ z₂ : R) :
    biBorderedPMat w r n z₁ z₂ = Matrix.of fun j k : Fin (n + 2) ↦
      if (j : ℕ) < n then w (2 * (j : ℤ) - (k : ℤ) + r)
      else if (j : ℕ) = n then z₂ ^ (k : ℕ)
      else z₁ ^ (k : ℕ) := by
  unfold biBorderedPMat; rfl

/-- Entrywise evaluation of `biBorderedPMat`. -/
@[simp, grind =] theorem biBorderedPMat_apply {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ)
    {n : ℕ} (z₁ z₂ : R) (j k : Fin (n + 2)) :
    biBorderedPMat w r n z₁ z₂ j k =
      if (j : ℕ) < n then w (2 * (j : ℤ) - (k : ℤ) + r)
      else if (j : ℕ) = n then z₂ ^ (k : ℕ)
      else z₁ ^ (k : ℕ) := by
  unfold biBorderedPMat; rfl

/-- The bi-bordered $P$-type determinant `biBorderedPDet w r n z₁ z₂`. -/
def biBorderedPDet {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ) (n : ℕ) (z₁ z₂ : R) : R :=
  (biBorderedPMat w r n z₁ z₂).det

/-- Definitional formula for `biBorderedPDet`. -/
theorem biBorderedPDet_def {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ) (n : ℕ) (z₁ z₂ : R) :
    biBorderedPDet w r n z₁ z₂ = (biBorderedPMat w r n z₁ z₂).det := by
  unfold biBorderedPDet; rfl

/-- Base case `biBorderedPDet w r 0 z₁ z₂ = z₁ - z₂`. -/
@[simp, grind =] theorem biBorderedPDet_zero {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ)
    (z₁ z₂ : R) :
    biBorderedPDet w r 0 z₁ z₂ = z₁ - z₂ := by
  rw [biBorderedPDet_def, Matrix.det_fin_two]; simp

/-- Division-free reduction of `biBorderedPDet` to `unnormPolyP` over any `CommRing`. -/
theorem biBorderedPDet_eq_mul_unnormPolyP {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ) (n : ℕ)
    (z₁ z₂ : R) :
    biBorderedPDet w r n z₁ z₂ =
      (z₁ - z₂) * (unnormPolyP (fun ℓ ↦ z₁ * w ℓ - w (ℓ - 1)) r n).eval z₂ := by
  rw [biBorderedPDet_def, biBorderedPMat_def,
    det_bidiag_col_elim _ z₁ (by simp) (fun k ↦ by simp [pow_succ']), unnormPolyP_eval]
  let c : Fin (n + 1) → R := fun j ↦ if (j : ℕ) < n then 1 else z₁ - z₂
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun j k : Fin (n + 1) ↦
    if (j : ℕ) < n then z₁ * w (2 * (j : ℤ) - (k : ℤ) + r) - w (2 * (j : ℤ) - (k : ℤ) + r - 1)
    else z₂ ^ (k : ℕ)
  have hsub : (Matrix.of fun j k : Fin (n + 1) ↦
      (Matrix.of fun j k : Fin (n + 2) ↦ if (j : ℕ) < n then w (2 * (j : ℤ) - (k : ℤ) + r)
        else if (j : ℕ) = n then z₂ ^ (k : ℕ) else z₁ ^ (k : ℕ)) j.castSucc k.succ -
      z₁ * (Matrix.of fun j k : Fin (n + 2) ↦ if (j : ℕ) < n then w (2 * (j : ℤ) - (k : ℤ) + r)
        else if (j : ℕ) = n then z₂ ^ (k : ℕ) else z₁ ^ (k : ℕ)) j.castSucc k.castSucc) =
      (-1 : R) • Matrix.of fun j k : Fin (n + 1) ↦ c j * M j k := by
    ext j k; simp only [Matrix.of_apply, Fin.val_castSucc, Fin.val_succ, Matrix.smul_apply,
      smul_eq_mul, M, c]
    by_cases hj : (j : ℕ) < n
    · simp only [hj, ↓reduceIte]
      rw [show 2 * (j : ℤ) - ((k : ℕ) + 1 : ℕ) + r = 2 * (j : ℤ) - (k : ℤ) + r - 1 by
        push_cast; ring]; ring
    · have hjn : (j : ℕ) = n := by omega
      simp only [hjn, lt_self_iff_false, ↓reduceIte, pow_succ']; ring
  have hprod : ∏ j : Fin (n + 1), c j = z₁ - z₂ := by
    rw [Fin.prod_univ_castSucc, Finset.prod_eq_one (fun j _ ↦ by simp [c, j.isLt])]; simp [c]
  rw [hsub, det_neg_submatrix_cancel, Matrix.det_mul_column, hprod, mul_comm (z₁ - z₂) M.det]

/-- Pure-algebraic determinant identity for `biBorderedPDet` over any `CommRing`. -/
theorem biBorderedPDet_eq_mul_detD {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ) (n : ℕ)
    (z₁ z₂ : R) :
    biBorderedPDet w r n z₁ z₂ =
      (z₁ - z₂) * detD (fun ℓ ↦ z₁ * z₂ * w ℓ - (z₁ + z₂) * w (ℓ - 1) + w (ℓ - 2)) r n := by
  rw [biBorderedPDet_eq_mul_unnormPolyP, unnormPolyP_eval_eq_detD, detD_def, detD_def]
  congr 2; ext j k
  simp only [momentMatD_apply, show ∀ ℓ : ℤ, ℓ - 1 - 1 = ℓ - 2 from fun _ ↦ by ring]
  ring

/-- Algebraic evaluation of `biBorderedPDet` in terms of `polyP w r n` and `polyP w r (n + 1)`. -/
theorem biBorderedPDet_eq_polyP_det {K : Type*} [Field K] {w : ℤ → K} {r : ℤ} {n : ℕ}
    (hD : ∀ j ≤ n + 1, detD w r j ≠ 0) (z₁ z₂ : K) :
    biBorderedPDet w r n z₁ z₂ = detD w r n *
      ((polyP w r n).eval z₂ * (polyP w r (n + 1)).eval z₁ -
        (polyP w r n).eval z₁ * (polyP w r (n + 1)).eval z₂) := by
  have hPdet : ((coeffMatP w r (n + 2))ᵀ).det = 1 := by
    rw [Matrix.det_transpose]; exact coeffMatP_det fun j hj ↦ hD j (Nat.lt_succ_iff.mp hj)
  let B := biBorderedPMat w r n z₁ z₂ * (coeffMatP w r (n + 2))ᵀ
  have hB_lt (j k : Fin (n + 2)) (hj : (j : ℕ) < n) (hjk : (j : ℕ) ≤ (k : ℕ)) :
      B j k = if (j : ℕ) = (k : ℕ) then normH w r k else 0 := by
    simp only [B, Matrix.mul_apply, Matrix.transpose_apply, coeffMatP_apply, biBorderedPMat_apply,
      hj, ↓reduceIte]
    have hP : polyP w r k = ∑ l : Fin (n + 2), (polyP w r k).coeff l • Polynomial.X ^ (l : ℕ) := by
      conv_lhs =>
        rw [Polynomial.as_sum_range_C_mul_X_pow' (polyP w r k)
          (lt_of_le_of_lt (polyP_natDegree_le w r k) k.isLt),
          ← Fin.sum_univ_eq_sum_range (fun l ↦ Polynomial.C ((polyP w r k).coeff l) *
            Polynomial.X ^ l)]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [Polynomial.smul_eq_C_mul]
    have hsum : slantedPairingPQ w r
        (∑ l : Fin (n + 2), (polyP w r k).coeff l • Polynomial.X ^ (l : ℕ))
        (Polynomial.X ^ (j : ℕ)) =
        ∑ l : Fin (n + 2), w (2 * (j : ℤ) - (l : ℤ) + r) * (polyP w r k).coeff l := by
      induction (Finset.univ : Finset (Fin (n + 2))) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, slantedPairingPQ_add_left, slantedPairingPQ_smul_left,
          slantedPairingPQ_X_pow, ih, Finset.sum_insert ha]; ring
    rw [← hsum, ← hP]; exact slantedPairingPQ_polyP_X_pow (hD k (Nat.lt_succ_iff.mp k.isLt)) hjk
  have hB_n (k : Fin (n + 2)) : B (Fin.natAdd n 0) k = (polyP w r k).eval z₂ := by
    simpa [B, Matrix.mul_apply, Matrix.transpose_apply, coeffMatP_apply, mul_comm] using
      polyP_eval_eq_sum_fin w r k.isLt z₂
  have hB_n1 (k : Fin (n + 2)) : B (Fin.natAdd n 1) k = (polyP w r k).eval z₁ := by
    simpa [B, Matrix.mul_apply, Matrix.transpose_apply, coeffMatP_apply, mul_comm,
      show ¬ n + 1 < n by omega, show n + 1 ≠ n by omega] using
      polyP_eval_eq_sum_fin w r k.isLt z₁
  rw [biBorderedPDet_def, ← mul_one (biBorderedPMat w r n z₁ z₂).det, ← hPdet, ← Matrix.det_mul]
  change B.det = _
  rw [det_lowerBlock_fin_add_two B (fun j k hj hjk ↦ by
      rw [hB_lt j k hj hjk.le, ite_eq_right_iff.mpr (fun h ↦ absurd h hjk.ne)]),
    detD_eq_prod_normH fun j hj ↦ hD j (by omega), ← Fin.prod_univ_eq_prod_range,
    show (∏ j : Fin n, B (Fin.castAdd 2 j) (Fin.castAdd 2 j)) = ∏ j : Fin n, normH w r j from
      Finset.prod_congr rfl fun j _ ↦ by
        have hd := hB_lt (Fin.castAdd 2 j) (Fin.castAdd 2 j) j.isLt le_rfl
        simp only [↓reduceIte, Fin.val_castAdd] at hd; exact hd,
    hB_n, hB_n1, hB_n, hB_n1]
  simp only [Fin.val_natAdd, Fin.val_zero, Fin.val_one, Nat.add_zero]; ring

/-- Division-free multiple-integral formula for `biBorderedPDet`. -/
theorem biBorderedPDet_eq_mul_slantedMultiInt {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    (r : ℤ) (n : ℕ) (z₁ z₂ : ℂ) :
    biBorderedPDet (circleMoment w) r n z₁ z₂ =
      (z₁ - z₂) * slantedMultiInt (fun ζ ↦ w ζ * ζ ^ (-r) * (z₁ - ζ) * (z₂ - ζ)) n := by
  have hw1 : (fun ℓ ↦ z₁ * circleMoment w ℓ - circleMoment w (ℓ - 1)) =
      circleMoment (fun ζ ↦ w ζ * (z₁ - ζ)) := by
    ext ℓ; simpa using (circleMoment_mul_zpow_sub_zeta hw 0 z₁ ℓ).symm
  have hw2 : CircleIntegrable (fun ζ ↦ w ζ * (z₁ - ζ)) 0 1 := by
    simpa using circleIntegrable_mul_zpow_sub_zeta hw 0 z₁
  rw [biBorderedPDet_eq_mul_unnormPolyP, hw1, unnormPolyP_eval_eq_slantedMultiInt hw2 r n z₂]
  congr 2; ext ζ; ring

/-- Multiple-integral evaluation of `biBorderedPDet` for `z₁ ≠ z₂`. -/
theorem biBorderedPDet_eq_slantedMultiInt {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    (r : ℤ) (n : ℕ) {z₁ z₂ : ℂ} (hz : z₁ ≠ z₂) :
    (z₁ - z₂)⁻¹ * biBorderedPDet (circleMoment w) r n z₁ z₂ =
      slantedMultiInt (fun ζ ↦ w ζ * ζ ^ (-r) * (z₁ - ζ) * (z₂ - ζ)) n := by
  rw [biBorderedPDet_eq_mul_slantedMultiInt hw r n z₁ z₂, ← mul_assoc,
    inv_mul_cancel₀ (sub_ne_zero.mpr hz), one_mul]

/-- Evaluation of the $P$-type bi-bordered multiple integral in terms of `polyP`. -/
theorem slantedMultiInt_biBorderedP_eq {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    {r : ℤ} {n : ℕ} (hD : ∀ j ≤ n + 1, detD (circleMoment w) r j ≠ 0)
    {z₁ z₂ : ℂ} (hz : z₁ ≠ z₂) :
    slantedMultiInt (fun ζ ↦ w ζ * ζ ^ (-r) * (z₁ - ζ) * (z₂ - ζ)) n =
      detD (circleMoment w) r n *
        ((polyP (circleMoment w) r n).eval z₁ * (polyP (circleMoment w) r (n + 1)).eval z₂ -
          (polyP (circleMoment w) r n).eval z₂ * (polyP (circleMoment w) r (n + 1)).eval z₁) /
        (z₂ - z₁) := by
  have h1 := biBorderedPDet_eq_mul_slantedMultiInt hw r n z₁ z₂
  have h2 := biBorderedPDet_eq_polyP_det hD z₁ z₂
  refine eq_div_of_mul_eq (sub_ne_zero.mpr hz.symm) ?_
  linear_combination h1 - h2

/-- Pure-algebraic `[GW]` Theorem 5.9 identity Eq. (47) / Eq. (173)
over any field with `2 ≠ 0`. -/
theorem polyQ_eval_sq_eq_polyP_pair {K : Type*} [Field K] {w : ℤ → K} {r : ℤ} {n : ℕ}
    (h2 : (2 : K) ≠ 0) (hDr : detD w r n ≠ 0) (hD : ∀ j ≤ n + 1, detD w (r + 2) j ≠ 0)
    {z : K} (hz : z ≠ 0) :
    (polyQ w r n).eval (z ^ 2) =
      (detD w (r + 2) n / detD w r n) * (z ^ (2 * n + 1) / 2) *
        ((polyP w (r + 2) (n + 1)).eval z⁻¹ * (polyP w (r + 2) n).eval (-z⁻¹) -
          (polyP w (r + 2) (n + 1)).eval (-z⁻¹) * (polyP w (r + 2) n).eval z⁻¹) := by
  have hQ : (unnormPolyQ w r n).eval (z ^ 2) =
      z ^ (2 * n) * detD (fun ℓ ↦ z⁻¹ * (-z⁻¹) * w (ℓ + 2) -
        (z⁻¹ + -z⁻¹) * w (ℓ + 2 - 1) + w (ℓ + 2 - 2)) r n := by
    rw [unnormPolyQ_eval_eq_detD, detD_def, detD_def,
      show z ^ (2 * n) = (z ^ 2) ^ Fintype.card (Fin n) by rw [Fintype.card_fin, ← pow_mul],
      ← Matrix.det_smul]
    congr 1; ext j k
    simp only [momentMatD_apply, Matrix.smul_apply, smul_eq_mul,
      show 2 * (j : ℤ) - (k : ℤ) + r + 2 - 2 = 2 * (j : ℤ) - (k : ℤ) + r by ring]
    field_simp [hz]; ring
  have hP : biBorderedPDet w (r + 2) n z⁻¹ (-z⁻¹) =
      (2 * z⁻¹) * detD (fun ℓ ↦ z⁻¹ * (-z⁻¹) * w (ℓ + 2) -
        (z⁻¹ + -z⁻¹) * w (ℓ + 2 - 1) + w (ℓ + 2 - 2)) r n := by
    rw [biBorderedPDet_eq_mul_detD, show z⁻¹ - (-z⁻¹) = 2 * z⁻¹ by ring, detD_def, detD_def]
    congr 2; ext j k; simp only [momentMatD_apply]; ring_nf
  have hP2 := biBorderedPDet_eq_polyP_det hD z⁻¹ (-z⁻¹)
  have hdet : detD (fun ℓ ↦ z⁻¹ * (-z⁻¹) * w (ℓ + 2) -
      (z⁻¹ + -z⁻¹) * w (ℓ + 2 - 1) + w (ℓ + 2 - 2)) r n =
      (z / 2) * (detD w (r + 2) n *
        ((polyP w (r + 2) n).eval (-z⁻¹) * (polyP w (r + 2) (n + 1)).eval z⁻¹ -
          (polyP w (r + 2) n).eval z⁻¹ * (polyP w (r + 2) (n + 1)).eval (-z⁻¹))) := by
    apply mul_left_cancel₀ (mul_ne_zero h2 (inv_ne_zero hz))
    rw [← hP, hP2]; field_simp [h2, hz]
  rw [polyQ_eval, hQ, hdet]; field_simp [hDr, h2]; rw [pow_succ']; ring

/-- Pure-algebraic `[GW]` Theorem 5.9 identity Eq. (48) over any field
with `2 ≠ 0`. -/
theorem polyR_eval_sq_eq_polyS_pair {K : Type*} [Field K] {w : ℤ → K} {s : ℤ} {n : ℕ}
    (h2 : (2 : K) ≠ 0) (hEs : detE w s n ≠ 0) (hE : ∀ j ≤ n + 1, detE w (s - 2) j ≠ 0)
    {z : K} (hz : z ≠ 0) :
    (polyR w s n).eval (z ^ 2) =
      (detE w (s - 2) n / detE w s n) * (z ^ (2 * n + 1) / 2) *
        ((polyS w (s - 2) (n + 1)).eval z⁻¹ * (polyS w (s - 2) n).eval (-z⁻¹) -
          (polyS w (s - 2) (n + 1)).eval (-z⁻¹) * (polyS w (s - 2) n).eval z⁻¹) := by
  rw [polyR_eq_polyQ_neg, polyS_eq_polyP_neg, polyS_eq_polyP_neg, detE_eq_detD_neg,
    detE_eq_detD_neg, show -(s - 2) = -s + 2 by ring]
  exact polyQ_eval_sq_eq_polyP_pair h2 (by simpa only [detE_eq_detD_neg] using hEs)
    (fun j hj ↦ by simpa only [detE_eq_detD_neg, show -(s - 2) = -s + 2 by ring] using hE j hj) hz

/-- `[GW]` Theorem 5.9 identity Eq. (47) / Eq. (173) for
`circleMoment w`. -/
theorem polyQ_sq_eq_polyP_pair (w : ℂ → ℂ) {r : ℤ} {n : ℕ}
    (hDr : detD (circleMoment w) r n ≠ 0)
    (hD : ∀ j ≤ n + 1, detD (circleMoment w) (r + 2) j ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    (polyQ (circleMoment w) r n).eval (z ^ 2) =
      (detD (circleMoment w) (r + 2) n / detD (circleMoment w) r n) * (z ^ (2 * n + 1) / 2) *
        ((polyP (circleMoment w) (r + 2) (n + 1)).eval z⁻¹ *
            (polyP (circleMoment w) (r + 2) n).eval (-z⁻¹) -
          (polyP (circleMoment w) (r + 2) (n + 1)).eval (-z⁻¹) *
            (polyP (circleMoment w) (r + 2) n).eval z⁻¹) :=
  polyQ_eval_sq_eq_polyP_pair two_ne_zero hDr hD hz

/-- `[GW]` Theorem 5.9 identity Eq. (48) for `circleMoment w`. -/
theorem polyR_sq_eq_polyS_pair (w : ℂ → ℂ) {s : ℤ} {n : ℕ}
    (hEs : detE (circleMoment w) s n ≠ 0)
    (hE : ∀ j ≤ n + 1, detE (circleMoment w) (s - 2) j ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    (polyR (circleMoment w) s n).eval (z ^ 2) =
      (detE (circleMoment w) (s - 2) n / detE (circleMoment w) s n) * (z ^ (2 * n + 1) / 2) *
        ((polyS (circleMoment w) (s - 2) (n + 1)).eval z⁻¹ *
            (polyS (circleMoment w) (s - 2) n).eval (-z⁻¹) -
          (polyS (circleMoment w) (s - 2) (n + 1)).eval (-z⁻¹) *
            (polyS (circleMoment w) (s - 2) n).eval z⁻¹) :=
  polyR_eval_sq_eq_polyS_pair two_ne_zero hEs hE hz

end PairReductions

end Papers.arxiv_2607_00231
