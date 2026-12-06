module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Hachem, "The SK model with a sparse
   variance profile: free energy and AMP-based magnetization estimation at high temperature",
   arXiv:2604.25535 (v2), https://arxiv.org/abs/2604.25535. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25535.FreeEnergyOverlap

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Guerra Interpolation Bounds and Gaussian Integration by Parts

Analytic and Gaussian integration-by-parts infrastructure for Guerra's interpolated free energy
$\varphi(u) = n^{-1} \mathbb{E} \log Z_u^{(n)}$, including the $u = 0$ boundary evaluation,
uniform $\log Z_u^{(n)}$ domination, coordinatewise Gaussian integration by parts on $(W, \eta)$,
and the exact algebraic decomposition of $\varphi'(u)$ used in `FreeEnergyTheorem.lean` to prove
**Theorem 2**.

## Main declarations

- `Papers.arxiv_2604_25535.abs_log_cosh_le`, `integrable_log_cosh_comp`: $\log\cosh$
  growth and Gaussian integrability bounds.
- `Papers.arxiv_2604_25535.interpPartition_zero_eq`, `abs_log_interpPartition_le`,
  `integrable_log_interpPartition_bound`: $u = 0$ decoupling and integrable domination for
  $\log Z_u^{(n)}$.
- `Papers.arxiv_2604_25535.guerraLogDeriv`, `hasDerivAt_log_interpPartition`,
  `guerra_deriv_identity`: derivative $\partial_u \log Z_u^{(n)}$ and Gaussian
  integration-by-parts identity for $\varphi'(u)$.

## Source correspondence

- Walid Hachem, *The SK model with a sparse variance profile: free energy and AMP-based
  magnetization estimation at high temperature*, `arXiv:2604.25535v2`:
  - Section 2.2 (`arxiv.tex`, lines 925--974): Guerra interpolation $\varphi(u)$, $\varphi(0)$,
    and Gaussian integration-by-parts identity for $\varphi'(u)$.

## Formalization Notes

None in this module (`arXiv:2604.25535v2`, lines 948--958, includes the $t/4$ factor in
$U(\sigma^1, \sigma^2)$ and $\varphi'(u)$).
-/

public section

namespace Papers.arxiv_2604_25535

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ENNReal NNReal BigOperators

/-! ### Elementary $\log\cosh$ bounds and symmetric upper-triangular sums -/

theorem abs_log_cosh_le (x : ℝ) :
    0 ≤ Real.log (Real.cosh x) ∧ Real.log (Real.cosh x) ≤ |x| := by
  have h1 : 1 ≤ Real.cosh x := by
    have hcpos := Real.cosh_pos x
    have hid := Real.cosh_sq_sub_sinh_sq x
    nlinarith [sq_nonneg (Real.sinh x)]
  refine ⟨Real.log_nonneg h1, ?_⟩
  have hcosh : Real.cosh x ≤ Real.exp |x| := by
    rw [Real.cosh_eq]
    have ha : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
    have hb : Real.exp (-x) ≤ Real.exp |x| := Real.exp_le_exp.mpr (neg_le_abs x)
    linarith
  calc Real.log (Real.cosh x)
      ≤ Real.log (Real.exp |x|) := Real.log_le_log (Real.cosh_pos x) hcosh
    _ = |x| := Real.log_exp |x|

theorem integrable_log_cosh_comp (a b : ℝ) :
    Integrable (fun ξ : ℝ ↦ Real.log (Real.cosh (a * ξ + b))) (gaussianReal 0 1) := by
  have hcont : Continuous fun ξ : ℝ ↦ Real.log (Real.cosh (a * ξ + b)) :=
    (Real.continuous_cosh.comp ((continuous_const.mul continuous_id).add continuous_const)).log
      fun ξ ↦ (Real.cosh_pos (a * ξ + b)).ne'
  refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul |a| |>.fun_add
    (integrable_const |b|)).mono' hcont.measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  have h := abs_log_cosh_le (a * ξ + b)
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  calc Real.log (Real.cosh (a * ξ + b))
      ≤ |a * ξ + b| := h.2
    _ ≤ |a * ξ| + |b| := abs_add_le _ _
    _ = |a| * |ξ| + |b| := by rw [abs_mul]

theorem sum_symm_diag_zero_eq_two_mul_upperTri {n : ℕ} {f : Fin n → Fin n → ℝ}
    (hsymm : ∀ i j : Fin n, f i j = f j i) (hdiag : ∀ i : Fin n, f i i = 0) :
    ∑ i : Fin n, ∑ j : Fin n, f i j = 2 * ∑ e : UpperTriIdx n, f e.1.1 e.1.2 := by
  classical
  have hprod : ∑ i : Fin n, ∑ j : Fin n, f i j = ∑ p : Fin n × Fin n, f p.1 p.2 :=
    (Fintype.sum_prod_type (fun p : Fin n × Fin n ↦ f p.1 p.2)).symm
  rw [hprod]
  have hsplit : ∀ p : Fin n × Fin n, f p.1 p.2 =
      (if p.1 < p.2 then f p.1 p.2 else 0) + (if p.2 < p.1 then f p.1 p.2 else 0) :=
    fun p ↦ by
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · simp [hlt, lt_asymm hlt]
      · simp [heq, hdiag p.2]
      · simp [lt_asymm hgt, hgt]
  rw [Finset.sum_congr rfl fun p _ ↦ hsplit p, Finset.sum_add_distrib]
  have hgt_eq : (∑ p : Fin n × Fin n, if p.2 < p.1 then f p.1 p.2 else 0) =
      ∑ p : Fin n × Fin n, if p.1 < p.2 then f p.1 p.2 else 0 := by
    rw [← Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, hsymm p.2 p.1]
  rw [hgt_eq, ← two_mul]
  congr 1
  let s : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
  have hflt : (∑ p : Fin n × Fin n, if p.1 < p.2 then f p.1 p.2 else 0) =
      ∑ p ∈ s, f p.1 p.2 := (Finset.sum_filter _ _).symm
  rw [hflt]
  exact Finset.sum_subtype s
    (fun p ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ p)))
    (fun p ↦ f p.1 p.2)

/-! ### Guerra canonical fields, $u = 0$ boundary, and $\log Z_u$ domination -/

/-- Canonical SK coupling matrix extracted from a joint standard Gaussian vector
$z : \mathrm{UpperTriIdx}\ n \oplus \mathrm{Fin}\ n \to \mathbb{R}$. -/
noncomputable def guerraFieldMat {n : ℕ} (t : ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (z : UpperTriIdx n ⊕ Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  canonicalSKMatrix t S₀ (fun e ↦ z (Sum.inl e))

theorem guerraFieldMat_def {n : ℕ} (t : ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (z : UpperTriIdx n ⊕ Fin n → ℝ) :
    guerraFieldMat t S₀ z = canonicalSKMatrix t S₀ (fun e ↦ z (Sum.inl e)) := by rfl

/-- Canonical external-field vector $\eta_i = \sqrt{q_i}\, z_i$ extracted from a joint standard
Gaussian vector $z : \mathrm{UpperTriIdx}\ n \oplus \mathrm{Fin}\ n \to \mathbb{R}$. -/
noncomputable def guerraFieldVec {n : ℕ} (q : Fin n → ℝ)
    (z : UpperTriIdx n ⊕ Fin n → ℝ) : Fin n → ℝ :=
  canonicalSKField q (fun i ↦ z (Sum.inr i))

theorem guerraFieldVec_def {n : ℕ} (q : Fin n → ℝ) (z : UpperTriIdx n ⊕ Fin n → ℝ) :
    guerraFieldVec q z = canonicalSKField q (fun i ↦ z (Sum.inr i)) := by rfl

theorem interpPartition_zero_eq {n : ℕ} (W₀ : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (η₀ : Fin n → ℝ) :
    interpPartition 0 W₀ h η₀ = 2 ^ n * ∏ i : Fin n, Real.cosh (η₀ i + h) := by
  rw [interpPartition_eq_sum]
  have hterm : ∀ σ : Fin n → Bool,
      Real.exp (interpHamiltonian 0 W₀ h η₀ σ) =
        ∏ i : Fin n, Real.exp ((η₀ i + h) * isingSpin (σ i)) := fun σ ↦ by
    rw [interpHamiltonian_eq]
    simp only [Real.sqrt_zero, zero_div, zero_mul, zero_add, sub_zero, Real.sqrt_one, one_mul]
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin n) (s : Bool) ↦ Real.exp ((η₀ i + h) * isingSpin s))]
  have hfac : ∀ i : Fin n,
      (∑ s : Bool, Real.exp ((η₀ i + h) * isingSpin s)) = 2 * Real.cosh (η₀ i + h) :=
    fun i ↦ by
      rw [Fintype.sum_bool, isingSpin_true, isingSpin_false, mul_one, mul_neg_one,
        Real.cosh_eq]
      ring
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem abs_log_interpPartition_le {n : ℕ} {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (W₀ : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (η₀ : Fin n → ℝ) :
    |Real.log (interpPartition u W₀ h η₀)| ≤
      n * Real.log 2 + (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, |W₀ i j|) +
        n * |h| + ∑ i : Fin n, |η₀ i| := by
  let B : ℝ := (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, |W₀ i j|) +
    n * |h| + ∑ i : Fin n, |η₀ i|
  have hsu : |Real.sqrt u| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg u), Real.sqrt_le_one]; exact hu.2
  have hsu1 : |Real.sqrt (1 - u)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg (1 - u)), Real.sqrt_le_one]; linarith [hu.1]
  have hH_bdd : ∀ σ : Fin n → Bool, |interpHamiltonian u W₀ h η₀ σ| ≤ B := fun σ ↦ by
    rw [interpHamiltonian_eq]
    have h1 : |(Real.sqrt u / 2) *
        (∑ i : Fin n, ∑ j : Fin n, W₀ i j * isingSpin (σ i) * isingSpin (σ j))| ≤
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, |W₀ i j| := by
      rw [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg u), abs_of_pos two_pos]
      have hsu' : Real.sqrt u / 2 ≤ 1 / 2 :=
        div_le_div_of_nonneg_right (Real.sqrt_le_one.mpr hu.2) zero_le_two
      refine mul_le_mul hsu' ?_ (abs_nonneg _) (by positivity)
      calc |∑ i : Fin n, ∑ j : Fin n, W₀ i j * isingSpin (σ i) * isingSpin (σ j)|
          ≤ ∑ i : Fin n, |∑ j : Fin n, W₀ i j * isingSpin (σ i) * isingSpin (σ j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, |W₀ i j * isingSpin (σ i) * isingSpin (σ j)| :=
            Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin n, ∑ j : Fin n, |W₀ i j| := Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ by
              rw [abs_mul, abs_mul, abs_isingSpin, abs_isingSpin, mul_one, mul_one]
    have h2 : |h * ∑ i : Fin n, isingSpin (σ i)| ≤ n * |h| := by
      rw [abs_mul]
      calc |h| * |∑ i : Fin n, isingSpin (σ i)|
          ≤ |h| * ∑ i : Fin n, |isingSpin (σ i)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
        _ = n * |h| := by
            simp only [abs_isingSpin, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]; ring
    have h3 : |Real.sqrt (1 - u) * ∑ i : Fin n, η₀ i * isingSpin (σ i)| ≤
        ∑ i : Fin n, |η₀ i| := by
      rw [abs_mul]
      calc |Real.sqrt (1 - u)| * |∑ i : Fin n, η₀ i * isingSpin (σ i)|
          ≤ 1 * ∑ i : Fin n, |η₀ i * isingSpin (σ i)| :=
            mul_le_mul hsu1 (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
        _ = ∑ i : Fin n, |η₀ i| := by
            rw [one_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_isingSpin, mul_one]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
  have hlower : (2 : ℝ) ^ n * Real.exp (-B) ≤ interpPartition u W₀ h η₀ := by
    rw [interpPartition_eq_sum]
    calc (2 : ℝ) ^ n * Real.exp (-B)
        = ∑ _σ : Fin n → Bool, Real.exp (-B) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ ∑ σ : Fin n → Bool, Real.exp (interpHamiltonian u W₀ h η₀ σ) :=
          Finset.sum_le_sum fun σ _ ↦ Real.exp_le_exp.mpr (neg_le_of_abs_le (hH_bdd σ))
  have hupper : interpPartition u W₀ h η₀ ≤ (2 : ℝ) ^ n * Real.exp B := by
    rw [interpPartition_eq_sum]
    calc ∑ σ : Fin n → Bool, Real.exp (interpHamiltonian u W₀ h η₀ σ)
        ≤ ∑ _σ : Fin n → Bool, Real.exp B :=
          Finset.sum_le_sum fun σ _ ↦ Real.exp_le_exp.mpr (le_of_abs_le (hH_bdd σ))
      _ = (2 : ℝ) ^ n * Real.exp B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hlog_lo : (n : ℝ) * Real.log 2 - B ≤ Real.log (interpPartition u W₀ h η₀) := by
    have h1 := Real.log_le_log (by positivity) hlower
    rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow,
      Real.log_exp, ← sub_eq_add_neg] at h1
  have hlog_hi : Real.log (interpPartition u W₀ h η₀) ≤ (n : ℝ) * Real.log 2 + B := by
    have h1 := Real.log_le_log (interpPartition_pos u W₀ h η₀) hupper
    rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at h1
  have hlog2 : 0 ≤ (n : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg one_le_two)
  dsimp only [B] at hlog_lo hlog_hi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem integrable_log_interpPartition_bound {n : ℕ} (t : ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) (h : ℝ) :
    Integrable (fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦
        n * Real.log 2 +
          (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, |guerraFieldMat t S₀ z i j|) +
          n * |h| + ∑ i : Fin n, |guerraFieldVec q z i|)
      (Measure.pi fun _ : UpperTriIdx n ⊕ Fin n ↦ gaussianReal 0 1) := by
  let μ := Measure.pi fun _ : UpperTriIdx n ⊕ Fin n ↦ gaussianReal 0 1
  have hW_int : ∀ i j : Fin n,
      Integrable (fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦ |guerraFieldMat t S₀ z i j|) μ := by
    intro i j
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have heq : (fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦ |guerraFieldMat t S₀ z i j|) =
          fun z ↦ Real.sqrt (t * S₀ i j) * |z (Sum.inl ⟨(i, j), hlt⟩)| := by
        ext z
        simp only [guerraFieldMat_def, canonicalSKMatrix_apply_of_lt _ _ _ hlt, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [heq]
      exact (integrable_pi_gaussianReal_abs_coord
        (Sum.inl ⟨(i, j), hlt⟩ : UpperTriIdx n ⊕ Fin n)).const_mul _
    · have heq : (fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦ |guerraFieldMat t S₀ z i i|) =
          fun _ ↦ 0 := by ext z; simp [guerraFieldMat_def]
      rw [heq]; exact integrable_const 0
    · have heq : (fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦ |guerraFieldMat t S₀ z i j|) =
          fun z ↦ Real.sqrt (t * S₀ j i) * |z (Sum.inl ⟨(j, i), hgt⟩)| := by
        ext z
        simp only [guerraFieldMat_def, canonicalSKMatrix_apply_of_gt _ _ _ hgt, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [heq]
      exact (integrable_pi_gaussianReal_abs_coord
        (Sum.inl ⟨(j, i), hgt⟩ : UpperTriIdx n ⊕ Fin n)).const_mul _
  have hη_int : ∀ i : Fin n,
      Integrable (fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦ |guerraFieldVec q z i|) μ := by
    intro i
    have heq : (fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦ |guerraFieldVec q z i|) =
        fun z ↦ Real.sqrt (q i) * |z (Sum.inr i)| := by
      ext z
      simp only [guerraFieldVec_def, canonicalSKField_apply, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [heq]
    exact (integrable_pi_gaussianReal_abs_coord
      (Sum.inr i : UpperTriIdx n ⊕ Fin n)).const_mul _
  have hsumW : Integrable (fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦
      ∑ i : Fin n, ∑ j : Fin n, |guerraFieldMat t S₀ z i j|) μ :=
    integrable_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun j _ ↦ hW_int i j
  have hsumη : Integrable (fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦
      ∑ i : Fin n, |guerraFieldVec q z i|) μ :=
    integrable_sum_finset _ fun i _ ↦ hη_int i
  exact ((integrable_const (n * Real.log 2)).fun_add (hsumW.const_mul (1 / 2 : ℝ))
    |>.fun_add (integrable_const (n * |h|))).fun_add hsumη

/-! ### Interpolated Gibbs expectations, continuity, and $\partial_u \log Z_u$ -/

/-- Expectation $\langle f(\sigma) \rangle_u$ under the interpolated Gibbs measure
`interpGibbsMeasure u W₀ h η₀`. -/
noncomputable def interpExpect {n : ℕ} (u : ℝ) (W₀ : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (η₀ : Fin n → ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∫ σ, f σ ∂interpGibbsMeasure u W₀ h η₀

theorem interpExpect_eq_div {n : ℕ} (u : ℝ) (W₀ : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (η₀ : Fin n → ℝ) (f : (Fin n → Bool) → ℝ) :
    interpExpect u W₀ h η₀ f =
      (∑ σ : Fin n → Bool, Real.exp (interpHamiltonian u W₀ h η₀ σ) * f σ) /
        interpPartition u W₀ h η₀ := by
  rw [interpExpect, integral_fintype Integrable.of_finite]
  simp_rw [smul_eq_mul, interpGibbsMeasure_real_singleton, div_mul_eq_mul_div, ← Finset.sum_div]

theorem abs_interpExpect_le_one {n : ℕ} (u : ℝ) (W₀ : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (η₀ : Fin n → ℝ) {f : (Fin n → Bool) → ℝ} (hf : ∀ σ, |f σ| ≤ 1) :
    |interpExpect u W₀ h η₀ f| ≤ 1 := by
  rw [interpExpect]
  calc |∫ σ, f σ ∂interpGibbsMeasure u W₀ h η₀|
      ≤ ∫ σ, |f σ| ∂interpGibbsMeasure u W₀ h η₀ := abs_integral_le_integral_abs
    _ ≤ ∫ _σ, (1 : ℝ) ∂interpGibbsMeasure u W₀ h η₀ :=
        integral_mono Integrable.of_finite (integrable_const 1) hf
    _ = 1 := by simp

private lemma continuous_exp_interpHamiltonian_u_pair {n : ℕ} (h : ℝ) (σ : Fin n → Bool) :
    Continuous fun p : ℝ × Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦
      Real.exp (interpHamiltonian p.1 p.2.1 h p.2.2 σ) := by
  simp_rw [interpHamiltonian_eq]
  have hW : ∀ i j : Fin n,
      Continuous fun p : ℝ × Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ p.2.1 i j :=
    fun i j ↦ (continuous_apply j).comp ((continuous_apply i).comp
      (continuous_fst.comp continuous_snd))
  have hη : ∀ i : Fin n,
      Continuous fun p : ℝ × Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ p.2.2 i :=
    fun i ↦ (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  refine Real.continuous_exp.comp ((Continuous.add ?_ continuous_const).add ?_)
  · refine ((Real.continuous_sqrt.comp continuous_fst).div_const 2).mul ?_
    exact continuous_sum_finset _ fun i _ ↦ continuous_sum_finset _ fun j _ ↦
      ((hW i j).mul continuous_const).mul continuous_const
  · refine (Real.continuous_sqrt.comp (continuous_const.sub continuous_fst)).mul ?_
    exact continuous_sum_finset _ fun i _ ↦ (hη i).mul continuous_const

theorem continuous_interpExpect_u_pair {n : ℕ} (h : ℝ) (f : (Fin n → Bool) → ℝ) :
    Continuous fun p : ℝ × Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦
      interpExpect p.1 p.2.1 h p.2.2 f := by
  simp_rw [interpExpect_eq_div, interpPartition_eq_sum]
  refine (continuous_sum_finset _ fun σ _ ↦
      (continuous_exp_interpHamiltonian_u_pair h σ).mul continuous_const).div
    (continuous_sum_finset _ fun σ _ ↦ continuous_exp_interpHamiltonian_u_pair h σ) fun p ↦ ?_
  exact (Finset.sum_pos (fun σ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

theorem continuous_log_interpPartition_u_pair {n : ℕ} (h : ℝ) :
    Continuous fun p : ℝ × Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦
      Real.log (interpPartition p.1 p.2.1 h p.2.2) := by
  simp_rw [interpPartition_eq_sum]
  exact (continuous_sum_finset _ fun σ _ ↦ continuous_exp_interpHamiltonian_u_pair h σ).log
    fun p ↦ (Finset.sum_pos (fun σ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

/-- Explicit derivative $\partial_u \log Z_u(z)$ on $u \in (0, 1)$ in the canonical joint
Gaussian representation $z$. -/
noncomputable def guerraLogDeriv {n : ℕ} (t : ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ) (h u : ℝ) (z : UpperTriIdx n ⊕ Fin n → ℝ) : ℝ :=
  (1 / (2 * Real.sqrt u)) * ∑ e : UpperTriIdx n,
      Real.sqrt (t * S₀ e.1.1 e.1.2) * z (Sum.inl e) *
        interpExpect u (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
          (fun σ ↦ isingSpin (σ e.1.1) * isingSpin (σ e.1.2)) -
    (1 / (2 * Real.sqrt (1 - u))) * ∑ i : Fin n,
      Real.sqrt (q i) * z (Sum.inr i) *
        interpExpect u (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
          (fun σ ↦ isingSpin (σ i))

theorem guerraLogDeriv_def {n : ℕ} (t : ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ) (h u : ℝ) (z : UpperTriIdx n ⊕ Fin n → ℝ) :
    guerraLogDeriv t S₀ q h u z =
      (1 / (2 * Real.sqrt u)) * ∑ e : UpperTriIdx n,
          Real.sqrt (t * S₀ e.1.1 e.1.2) * z (Sum.inl e) *
            interpExpect u (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
              (fun σ ↦ isingSpin (σ e.1.1) * isingSpin (σ e.1.2)) -
        (1 / (2 * Real.sqrt (1 - u))) * ∑ i : Fin n,
          Real.sqrt (q i) * z (Sum.inr i) *
            interpExpect u (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
              (fun σ ↦ isingSpin (σ i)) := by rfl

theorem hasDerivAt_log_interpPartition {n : ℕ} {u₀ t : ℝ} (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) (h : ℝ)
    (z : UpperTriIdx n ⊕ Fin n → ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.log (interpPartition u (guerraFieldMat t S₀ z) h
        (guerraFieldVec q z)))
      (guerraLogDeriv t S₀ q h u₀ z) u₀ := by
  have hW_symm : (guerraFieldMat t S₀ z).IsSymm := isSymm_canonicalSKMatrix t S₀ _
  have hW_diag : ∀ i : Fin n, guerraFieldMat t S₀ z i i = 0 :=
    fun i ↦ canonicalSKMatrix_apply_self t S₀ _ i
  have hquad : ∀ σ : Fin n → Bool,
      (∑ i : Fin n, ∑ j : Fin n, guerraFieldMat t S₀ z i j * isingSpin (σ i) * isingSpin (σ j)) =
        2 * ∑ e : UpperTriIdx n, Real.sqrt (t * S₀ e.1.1 e.1.2) * z (Sum.inl e) *
          (isingSpin (σ e.1.1) * isingSpin (σ e.1.2)) := fun σ ↦ by
    have hsym : ∀ i j : Fin n,
        guerraFieldMat t S₀ z i j * isingSpin (σ i) * isingSpin (σ j) =
          guerraFieldMat t S₀ z j i * isingSpin (σ j) * isingSpin (σ i) := fun i j ↦ by
      rw [hW_symm.apply i j]; ring
    have hdg : ∀ i : Fin n,
        guerraFieldMat t S₀ z i i * isingSpin (σ i) * isingSpin (σ i) = 0 := fun i ↦ by
      rw [hW_diag i, zero_mul, zero_mul]
    rw [sum_symm_diag_zero_eq_two_mul_upperTri hsym hdg]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [guerraFieldMat_def, canonicalSKMatrix_apply_of_lt t S₀ _ e.2, mul_assoc]
  let c₁ : (Fin n → Bool) → ℝ := fun σ ↦
    (1 / (2 * Real.sqrt u₀)) * ∑ e : UpperTriIdx n,
      Real.sqrt (t * S₀ e.1.1 e.1.2) * z (Sum.inl e) *
        (isingSpin (σ e.1.1) * isingSpin (σ e.1.2)) -
    (1 / (2 * Real.sqrt (1 - u₀))) * ∑ i : Fin n,
      Real.sqrt (q i) * z (Sum.inr i) * isingSpin (σ i)
  have hterm : ∀ σ : Fin n → Bool, HasDerivAt
      (fun u : ℝ ↦ Real.exp (interpHamiltonian u (guerraFieldMat t S₀ z) h
        (guerraFieldVec q z) σ))
      (Real.exp (interpHamiltonian u₀ (guerraFieldMat t S₀ z) h
        (guerraFieldVec q z) σ) * c₁ σ) u₀ := fun σ ↦ by
    have hsu : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u₀)) u₀ := by
      simpa [one_div] using Real.hasDerivAt_sqrt hu₀.1.ne'
    have hsu1 : HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 - u))
        (-(1 / (2 * Real.sqrt (1 - u₀)))) u₀ :=
      ((Real.hasDerivAt_sqrt (sub_pos.mpr hu₀.2).ne').comp u₀
        ((hasDerivAt_id u₀).const_sub 1)).congr_deriv (by ring)
    have hA : HasDerivAt (fun u : ℝ ↦ (Real.sqrt u / 2) *
          ∑ i : Fin n, ∑ j : Fin n,
            guerraFieldMat t S₀ z i j * isingSpin (σ i) * isingSpin (σ j))
        ((1 / (2 * Real.sqrt u₀)) * ∑ e : UpperTriIdx n,
          Real.sqrt (t * S₀ e.1.1 e.1.2) * z (Sum.inl e) *
            (isingSpin (σ e.1.1) * isingSpin (σ e.1.2))) u₀ := by
      have heq : (fun u : ℝ ↦ (Real.sqrt u / 2) *
            ∑ i : Fin n, ∑ j : Fin n,
              guerraFieldMat t S₀ z i j * isingSpin (σ i) * isingSpin (σ j)) =
          fun u ↦ Real.sqrt u * ∑ e : UpperTriIdx n,
            Real.sqrt (t * S₀ e.1.1 e.1.2) * z (Sum.inl e) *
              (isingSpin (σ e.1.1) * isingSpin (σ e.1.2)) := by
        ext u; rw [hquad σ]; ring
      rw [heq]; exact hsu.mul_const _
    have hB : HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 - u) *
          ∑ i : Fin n, guerraFieldVec q z i * isingSpin (σ i))
        (-((1 / (2 * Real.sqrt (1 - u₀))) * ∑ i : Fin n,
          Real.sqrt (q i) * z (Sum.inr i) * isingSpin (σ i))) u₀ := by
      have hη_eq : (∑ i : Fin n, guerraFieldVec q z i * isingSpin (σ i)) =
          ∑ i : Fin n, Real.sqrt (q i) * z (Sum.inr i) * isingSpin (σ i) := by
        simp_rw [guerraFieldVec_def, canonicalSKField_apply]
      rw [hη_eq]
      convert hsu1.mul_const (∑ i : Fin n, Real.sqrt (q i) * z (Sum.inr i) * isingSpin (σ i))
        using 1
      ring
    have hH : HasDerivAt (fun u : ℝ ↦ interpHamiltonian u (guerraFieldMat t S₀ z) h
        (guerraFieldVec q z) σ) (c₁ σ) u₀ := by
      have heq : (fun u : ℝ ↦ interpHamiltonian u (guerraFieldMat t S₀ z) h
            (guerraFieldVec q z) σ) = fun u ↦
          ((Real.sqrt u / 2) * ∑ i : Fin n, ∑ j : Fin n,
              guerraFieldMat t S₀ z i j * isingSpin (σ i) * isingSpin (σ j)) +
            h * ∑ i : Fin n, isingSpin (σ i) +
            Real.sqrt (1 - u) * ∑ i : Fin n, guerraFieldVec q z i * isingSpin (σ i) := by
        ext u; exact interpHamiltonian_eq u _ h _ σ
      rw [heq]
      convert (hA.add_const _).add hB using 1
    exact hH.exp
  have hZ : HasDerivAt (fun u : ℝ ↦ interpPartition u (guerraFieldMat t S₀ z) h
        (guerraFieldVec q z))
      (∑ σ : Fin n → Bool, Real.exp (interpHamiltonian u₀ (guerraFieldMat t S₀ z) h
        (guerraFieldVec q z) σ) * c₁ σ) u₀ := by
    have heq : (fun u : ℝ ↦ interpPartition u (guerraFieldMat t S₀ z) h (guerraFieldVec q z)) =
        fun u ↦ ∑ σ : Fin n → Bool, Real.exp (interpHamiltonian u (guerraFieldMat t S₀ z) h
          (guerraFieldVec q z) σ) := by
      ext u; exact interpPartition_eq_sum u _ h _
    rw [heq]
    exact HasDerivAt.fun_sum fun σ _ ↦ hterm σ
  have hlog := hZ.log (interpPartition_pos u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z)).ne'
  convert hlog using 1
  rw [guerraLogDeriv_def]
  simp_rw [interpExpect_eq_div, c₁, mul_sub, Finset.sum_sub_distrib, sub_div]
  congr 1
  · simp_rw [mul_div_assoc', ← Finset.sum_div]
    rw [← mul_div_assoc]
    congr 1
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
  · simp_rw [mul_div_assoc', ← Finset.sum_div]
    rw [← mul_div_assoc]
    congr 1
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-! ### Coordinatewise Gaussian IBP and $\varphi'(u)$ identity -/

private lemma double_sum_pair_eq {n : ℕ} {a b : Fin n} (hab : a ≠ b) (v : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n,
      if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then v i j else 0) = v a b + v b a := by
  have hsplit : ∀ i j : Fin n,
      (if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then v i j else 0) =
        (if i = a ∧ j = b then v a b else 0) + (if i = b ∧ j = a then v b a else 0) :=
    fun i j ↦ by
      by_cases h1 : i = a ∧ j = b
      · rw [h1.1, h1.2]
        have h2 : ¬ (a = b ∧ b = a) := fun h ↦ hab h.1
        rw [ite_eq_left (.inl ⟨rfl, rfl⟩), ite_eq_left ⟨rfl, rfl⟩, ite_eq_right h2, add_zero]
      · by_cases h2 : i = b ∧ j = a
        · rw [h2.1, h2.2]
          have h1' : ¬ (b = a ∧ a = b) := fun h ↦ hab h.1.symm
          rw [ite_eq_left (.inr ⟨rfl, rfl⟩), ite_eq_right h1', ite_eq_left ⟨rfl, rfl⟩,
            zero_add]
        · rw [ite_eq_right (fun h ↦ h.elim h1 h2), ite_eq_right h1, ite_eq_right h2, add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hsingle : ∀ (x y : Fin n) (c : ℝ),
      (∑ i : Fin n, ∑ j : Fin n, if i = x ∧ j = y then c else 0) = c := fun x y c ↦ by
    have hr : ∀ i : Fin n, (∑ j : Fin n, if i = x ∧ j = y then c else 0) =
        if i = x then c else 0 := fun i ↦ by
      by_cases hi : i = x <;> simp [hi]
    simp [hr]
  rw [hsingle a b (v a b), hsingle b a (v b a)]

private lemma guerra_ibp_W_term {n : ℕ} {u₀ t : ℝ} (_hu₀ : 0 < u₀)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) (h : ℝ) (e : UpperTriIdx n) :
    ∫ z : UpperTriIdx n ⊕ Fin n → ℝ,
        z (Sum.inl e) * interpExpect u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
          (fun σ ↦ isingSpin (σ e.1.1) * isingSpin (σ e.1.2))
        ∂(Measure.pi fun _ : UpperTriIdx n ⊕ Fin n ↦ gaussianReal 0 1) =
      Real.sqrt u₀ * Real.sqrt (t * S₀ e.1.1 e.1.2) *
        ∫ z : UpperTriIdx n ⊕ Fin n → ℝ,
          (1 - interpExpect u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
            (fun σ ↦ isingSpin (σ e.1.1) * isingSpin (σ e.1.2)) ^ 2)
          ∂(Measure.pi fun _ : UpperTriIdx n ⊕ Fin n ↦ gaussianReal 0 1) := by
  let μ := Measure.pi fun _ : UpperTriIdx n ⊕ Fin n ↦ gaussianReal 0 1
  let g_spin : (Fin n → Bool) → ℝ := fun σ ↦ isingSpin (σ e.1.1) * isingSpin (σ e.1.2)
  let c : ℝ := Real.sqrt u₀ * Real.sqrt (t * S₀ e.1.1 e.1.2)
  let F : (UpperTriIdx n ⊕ Fin n → ℝ) → ℝ := fun z ↦
    interpExpect u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z) g_spin
  let F' : (UpperTriIdx n ⊕ Fin n → ℝ) → ℝ := fun z ↦ c * (1 - F z ^ 2)
  have hF_meas : Measurable F :=
    (continuous_interpExpect_u_pair h g_spin).measurable.comp
      (measurable_const.prodMk (measurable_canonicalPair t S₀ q))
  have hF'_meas : Measurable F' :=
    measurable_const.mul (measurable_const.sub (hF_meas.pow_const 2))
  have hg_bdd : ∀ σ, |g_spin σ| ≤ 1 := fun σ ↦ by
    dsimp [g_spin]; rw [abs_mul, abs_isingSpin, abs_isingSpin, mul_one]
  have hF_bdd : ∀ z, |F z| ≤ 1 := fun z ↦ abs_interpExpect_le_one _ _ _ _ hg_bdd
  have hF'_bdd : ∀ z, |F' z| ≤ |c| * 2 := fun z ↦ by
    dsimp [F']; rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    have hsq : F z ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hF_bdd z)]
    rw [abs_of_nonneg (by linarith)]; linarith [sq_nonneg (F z)]
  have hderiv : ∀ (z : UpperTriIdx n ⊕ Fin n → ℝ) (x : ℝ),
      HasDerivAt (fun y ↦ F (Function.update z (Sum.inl e) y))
        (F' (Function.update z (Sum.inl e) x)) x := by
    intro z x
    let H₀ : (Fin n → Bool) → ℝ := fun σ ↦
      interpHamiltonian u₀ (guerraFieldMat t S₀ (Function.update z (Sum.inl e) 0)) h
        (guerraFieldVec q z) σ
    let ε : (Fin n → Bool) → ℝ := fun σ ↦ c * g_spin σ
    have htilt : ∀ y σ,
        interpHamiltonian u₀ (guerraFieldMat t S₀ (Function.update z (Sum.inl e) y)) h
          (guerraFieldVec q (Function.update z (Sum.inl e) y)) σ = H₀ σ + y * ε σ := by
      intro y σ
      have hη_upd : guerraFieldVec q (Function.update z (Sum.inl e) y) = guerraFieldVec q z := by
        ext i; simp [guerraFieldVec_def, Function.update]
      rw [hη_upd]
      simp only [H₀, interpHamiltonian_eq, ε]
      have hW_upd : ∀ i j : Fin n,
          guerraFieldMat t S₀ (Function.update z (Sum.inl e) y) i j -
            guerraFieldMat t S₀ (Function.update z (Sum.inl e) 0) i j =
          if (i = e.1.1 ∧ j = e.1.2) ∨ (i = e.1.2 ∧ j = e.1.1) then
            Real.sqrt (t * S₀ e.1.1 e.1.2) * y
          else 0 := by
        intro i j
        have hlt : e.1.1 < e.1.2 := e.2
        rcases lt_trichotomy i j with hij | rfl | hij
        · rw [guerraFieldMat_def, guerraFieldMat_def, canonicalSKMatrix_apply_of_lt _ _ _ hij,
            canonicalSKMatrix_apply_of_lt _ _ _ hij]
          by_cases he : (⟨(i, j), hij⟩ : UpperTriIdx n) = e
          · have h1 : i = e.1.1 := congrArg (fun x : UpperTriIdx n ↦ x.1.1) he
            have h2 : j = e.1.2 := congrArg (fun x : UpperTriIdx n ↦ x.1.2) he
            simp [h1, h2]
          · have hne_sum : (Sum.inl ⟨(i, j), hij⟩ : UpperTriIdx n ⊕ Fin n) ≠ Sum.inl e :=
              fun h0 ↦ he (Sum.inl.inj h0)
            have hnot : ¬ ((i = e.1.1 ∧ j = e.1.2) ∨ (i = e.1.2 ∧ j = e.1.1)) := by
              rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact he rfl
              · exact lt_asymm hlt hij
            simp [Function.update_of_ne hne_sum, hnot]
        · have hnot : ¬ ((i = e.1.1 ∧ i = e.1.2) ∨ (i = e.1.2 ∧ i = e.1.1)) := by
            rintro (⟨rfl, h0⟩ | ⟨rfl, h0⟩) <;> [exact hlt.ne h0; exact hlt.ne' h0]
          simp [guerraFieldMat_def, hnot]
        · rw [guerraFieldMat_def, guerraFieldMat_def, canonicalSKMatrix_apply_of_gt _ _ _ hij,
            canonicalSKMatrix_apply_of_gt _ _ _ hij]
          by_cases he : (⟨(j, i), hij⟩ : UpperTriIdx n) = e
          · have h1 : i = e.1.2 := congrArg (fun x : UpperTriIdx n ↦ x.1.2) he
            have h2 : j = e.1.1 := congrArg (fun x : UpperTriIdx n ↦ x.1.1) he
            simp [h1, h2]
          · have hne_sum : (Sum.inl ⟨(j, i), hij⟩ : UpperTriIdx n ⊕ Fin n) ≠ Sum.inl e :=
              fun h0 ↦ he (Sum.inl.inj h0)
            have hnot : ¬ ((i = e.1.1 ∧ j = e.1.2) ∨ (i = e.1.2 ∧ j = e.1.1)) := by
              rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact lt_asymm hlt hij
              · exact he rfl
            simp [Function.update_of_ne hne_sum, hnot]
      have hsum_diff :
          (∑ i : Fin n, ∑ j : Fin n,
            guerraFieldMat t S₀ (Function.update z (Sum.inl e) y) i j *
              isingSpin (σ i) * isingSpin (σ j)) -
          (∑ i : Fin n, ∑ j : Fin n,
            guerraFieldMat t S₀ (Function.update z (Sum.inl e) 0) i j *
              isingSpin (σ i) * isingSpin (σ j)) =
          2 * Real.sqrt (t * S₀ e.1.1 e.1.2) * y * g_spin σ := by
        rw [← Finset.sum_sub_distrib]
        have hrew : ∀ i : Fin n,
            ((∑ j : Fin n, guerraFieldMat t S₀ (Function.update z (Sum.inl e) y) i j *
                isingSpin (σ i) * isingSpin (σ j)) -
              (∑ j : Fin n, guerraFieldMat t S₀ (Function.update z (Sum.inl e) 0) i j *
                isingSpin (σ i) * isingSpin (σ j))) =
            ∑ j : Fin n,
              (if (i = e.1.1 ∧ j = e.1.2) ∨ (i = e.1.2 ∧ j = e.1.1) then
                Real.sqrt (t * S₀ e.1.1 e.1.2) * y * isingSpin (σ i) * isingSpin (σ j)
              else 0) := fun i ↦ by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hd := hW_upd i j
          have hsub : guerraFieldMat t S₀ (Function.update z (Sum.inl e) y) i j *
              isingSpin (σ i) * isingSpin (σ j) -
              guerraFieldMat t S₀ (Function.update z (Sum.inl e) 0) i j *
              isingSpin (σ i) * isingSpin (σ j) =
              (guerraFieldMat t S₀ (Function.update z (Sum.inl e) y) i j -
                guerraFieldMat t S₀ (Function.update z (Sum.inl e) 0) i j) *
              isingSpin (σ i) * isingSpin (σ j) := by ring
          rw [hsub, hd]
          split_ifs <;> ring
        simp_rw [hrew]
        rw [double_sum_pair_eq e.2.ne
          (fun i j ↦ Real.sqrt (t * S₀ e.1.1 e.1.2) * y * isingSpin (σ i) * isingSpin (σ j))]
        dsimp [g_spin]; ring
      have hs1 := congrArg ((Real.sqrt u₀ / 2) * ·) hsum_diff
      linarith [show (Real.sqrt u₀ / 2) * (2 * Real.sqrt (t * S₀ e.1.1 e.1.2) * y * g_spin σ) =
        y * (c * g_spin σ) by dsimp [c]; ring]
    have hFun : (fun y ↦ F (Function.update z (Sum.inl e) y)) =
        fun y ↦ gibbsTiltExpect H₀ ε y g_spin := by
      ext y
      simp only [F, interpExpect_eq_div, interpPartition_eq_sum, gibbsTiltExpect_def,
        gibbsTiltPartition_def, htilt y]
    rw [hFun]
    have hd := hasDerivAt_gibbsTiltExpect H₀ ε g_spin x
    convert hd using 1
    have hge : gibbsTiltExpect H₀ ε x (fun σ ↦ g_spin σ * ε σ) =
        c * gibbsTiltExpect H₀ ε x (fun _ ↦ (1 : ℝ)) := by
      have h1 : (fun σ ↦ g_spin σ * ε σ) = fun _ ↦ c * (1 : ℝ) := by
        ext σ; dsimp [ε, g_spin]
        have hsq1 : isingSpin (σ e.1.1) * isingSpin (σ e.1.1) = 1 := by
          simpa [sq] using isingSpin_sq (σ e.1.1)
        have hsq2 : isingSpin (σ e.1.2) * isingSpin (σ e.1.2) = 1 := by
          simpa [sq] using isingSpin_sq (σ e.1.2)
        calc isingSpin (σ e.1.1) * isingSpin (σ e.1.2) *
              (c * (isingSpin (σ e.1.1) * isingSpin (σ e.1.2)))
            = c * ((isingSpin (σ e.1.1) * isingSpin (σ e.1.1)) *
                (isingSpin (σ e.1.2) * isingSpin (σ e.1.2))) := by ring
          _ = c * 1 := by rw [hsq1, hsq2, mul_one]
      rw [h1, gibbsTiltExpect_def, gibbsTiltExpect_def, ← mul_div_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun σ _ ↦ by ring
    have hone : gibbsTiltExpect H₀ ε x (fun _ ↦ (1 : ℝ)) = 1 := by
      rw [gibbsTiltExpect_def]; simp_rw [mul_one, ← gibbsTiltPartition_def]
      exact div_self (gibbsTiltPartition_pos H₀ ε x).ne'
    have hge2 : gibbsTiltExpect H₀ ε x ε = c * gibbsTiltExpect H₀ ε x g_spin := by
      rw [gibbsTiltExpect_def, gibbsTiltExpect_def, ← mul_div_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun σ _ ↦ by dsimp [ε]; ring
    have hback : gibbsTiltExpect H₀ ε x g_spin = F (Function.update z (Sum.inl e) x) := by
      simpa using (congrFun hFun x).symm
    rw [hge, hone, mul_one, hge2, hback]
    ring
  have hibp := integral_pi_gaussianReal_mul_coord (Sum.inl e) hF_meas hF'_meas hF_bdd hF'_bdd
    hderiv
  simpa [F', c, μ, integral_const_mul] using hibp

private lemma guerra_ibp_eta_term {n : ℕ} {u₀ t : ℝ} (_hu₀ : u₀ < 1)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) (h : ℝ) (i : Fin n) :
    ∫ z : UpperTriIdx n ⊕ Fin n → ℝ,
        z (Sum.inr i) * interpExpect u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
          (fun σ ↦ isingSpin (σ i))
        ∂(Measure.pi fun _ : UpperTriIdx n ⊕ Fin n ↦ gaussianReal 0 1) =
      Real.sqrt (1 - u₀) * Real.sqrt (q i) *
        ∫ z : UpperTriIdx n ⊕ Fin n → ℝ,
          (1 - interpExpect u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
            (fun σ ↦ isingSpin (σ i)) ^ 2)
          ∂(Measure.pi fun _ : UpperTriIdx n ⊕ Fin n ↦ gaussianReal 0 1) := by
  let μ := Measure.pi fun _ : UpperTriIdx n ⊕ Fin n ↦ gaussianReal 0 1
  let g_spin : (Fin n → Bool) → ℝ := fun σ ↦ isingSpin (σ i)
  let c : ℝ := Real.sqrt (1 - u₀) * Real.sqrt (q i)
  let F : (UpperTriIdx n ⊕ Fin n → ℝ) → ℝ := fun z ↦
    interpExpect u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z) g_spin
  let F' : (UpperTriIdx n ⊕ Fin n → ℝ) → ℝ := fun z ↦ c * (1 - F z ^ 2)
  have hF_meas : Measurable F :=
    (continuous_interpExpect_u_pair h g_spin).measurable.comp
      (measurable_const.prodMk (measurable_canonicalPair t S₀ q))
  have hF'_meas : Measurable F' :=
    measurable_const.mul (measurable_const.sub (hF_meas.pow_const 2))
  have hg_bdd : ∀ σ, |g_spin σ| ≤ 1 := fun σ ↦ by dsimp [g_spin]; rw [abs_isingSpin]
  have hF_bdd : ∀ z, |F z| ≤ 1 := fun z ↦ abs_interpExpect_le_one _ _ _ _ hg_bdd
  have hF'_bdd : ∀ z, |F' z| ≤ |c| * 2 := fun z ↦ by
    dsimp [F']; rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    have hsq : F z ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hF_bdd z)]
    rw [abs_of_nonneg (by linarith)]; linarith [sq_nonneg (F z)]
  have hderiv : ∀ (z : UpperTriIdx n ⊕ Fin n → ℝ) (x : ℝ),
      HasDerivAt (fun y ↦ F (Function.update z (Sum.inr i) y))
        (F' (Function.update z (Sum.inr i) x)) x := by
    intro z x
    let H₀ : (Fin n → Bool) → ℝ := fun σ ↦
      interpHamiltonian u₀ (guerraFieldMat t S₀ z) h
        (guerraFieldVec q (Function.update z (Sum.inr i) 0)) σ
    let ε : (Fin n → Bool) → ℝ := fun σ ↦ c * g_spin σ
    have htilt : ∀ y σ,
        interpHamiltonian u₀ (guerraFieldMat t S₀ (Function.update z (Sum.inr i) y)) h
          (guerraFieldVec q (Function.update z (Sum.inr i) y)) σ = H₀ σ + y * ε σ := by
      intro y σ
      have hW_upd : guerraFieldMat t S₀ (Function.update z (Sum.inr i) y) =
          guerraFieldMat t S₀ z := by
        simp only [guerraFieldMat_def]
        congr 1
      rw [hW_upd]
      simp only [H₀, interpHamiltonian_eq, ε]
      have hsum_diff :
          (∑ k : Fin n, guerraFieldVec q (Function.update z (Sum.inr i) y) k * isingSpin (σ k)) -
          (∑ k : Fin n, guerraFieldVec q (Function.update z (Sum.inr i) 0) k * isingSpin (σ k)) =
          Real.sqrt (q i) * y * g_spin σ := by
        rw [← Finset.sum_sub_distrib]
        have hpt : ∀ k : Fin n,
            guerraFieldVec q (Function.update z (Sum.inr i) y) k * isingSpin (σ k) -
              guerraFieldVec q (Function.update z (Sum.inr i) 0) k * isingSpin (σ k) =
            if k = i then Real.sqrt (q i) * y * g_spin σ else 0 := fun k ↦ by
          simp only [guerraFieldVec_def, canonicalSKField_apply]
          by_cases hk : k = i
          · subst hk; simp [g_spin, mul_assoc]
          · simp [hk]
        simp_rw [hpt]; simp
      have hs1 := congrArg (Real.sqrt (1 - u₀) * ·) hsum_diff
      have hc_eq :
          Real.sqrt (1 - u₀) * (Real.sqrt (q i) * y * g_spin σ) = y * (c * g_spin σ) := by
        dsimp [c]; ring
      linarith
    have hFun : (fun y ↦ F (Function.update z (Sum.inr i) y)) =
        fun y ↦ gibbsTiltExpect H₀ ε y g_spin := by
      ext y
      simp only [F, interpExpect_eq_div, interpPartition_eq_sum, gibbsTiltExpect_def,
        gibbsTiltPartition_def, htilt y]
    rw [hFun]
    have hd := hasDerivAt_gibbsTiltExpect H₀ ε g_spin x
    convert hd using 1
    have hge : gibbsTiltExpect H₀ ε x (fun σ ↦ g_spin σ * ε σ) =
        c * gibbsTiltExpect H₀ ε x (fun _ ↦ (1 : ℝ)) := by
      have h1 : (fun σ ↦ g_spin σ * ε σ) = fun _ ↦ c * (1 : ℝ) := by
        ext σ; dsimp [ε, g_spin]
        have hsq1 : isingSpin (σ i) * isingSpin (σ i) = 1 := by
          simpa [sq] using isingSpin_sq (σ i)
        calc isingSpin (σ i) * (c * isingSpin (σ i))
            = c * (isingSpin (σ i) * isingSpin (σ i)) := by ring
          _ = c * 1 := by rw [hsq1]
      rw [h1, gibbsTiltExpect_def, gibbsTiltExpect_def, ← mul_div_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun σ _ ↦ by ring
    have hone : gibbsTiltExpect H₀ ε x (fun _ ↦ (1 : ℝ)) = 1 := by
      rw [gibbsTiltExpect_def]; simp_rw [mul_one, ← gibbsTiltPartition_def]
      exact div_self (gibbsTiltPartition_pos H₀ ε x).ne'
    have hge2 : gibbsTiltExpect H₀ ε x ε = c * gibbsTiltExpect H₀ ε x g_spin := by
      rw [gibbsTiltExpect_def, gibbsTiltExpect_def, ← mul_div_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun σ _ ↦ by dsimp [ε]; ring
    have hback : gibbsTiltExpect H₀ ε x g_spin = F (Function.update z (Sum.inr i) x) := by
      simpa using (congrFun hFun x).symm
    rw [hge, hone, mul_one, hge2, hback]
    ring
  have hibp := integral_pi_gaussianReal_mul_coord (Sum.inr i) hF_meas hF'_meas hF_bdd hF'_bdd
    hderiv
  simpa [F', c, μ, integral_const_mul] using hibp

private lemma guerra_pt_alg {n : ℕ} {u₀ t : ℝ} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    (hS_vp : IsVarianceProfile S₀) (h : ℝ) {q : Fin n → ℝ} (hq_sol : IsOverlapSolution t h S₀ q)
    (W₀ : Matrix (Fin n) (Fin n) ℝ) (η₀ : Fin n → ℝ) :
    (t / 4) * dotProduct (1 - skOverlapFun h ∘ q) (S₀ *ᵥ (1 - skOverlapFun h ∘ q)) -
      (1 / 4 : ℝ) * ∫ σ₁, ∫ σ₂,
        dotProduct (fun i ↦ isingSpin (σ₁ i) * isingSpin (σ₂ i) - skOverlapFun h (q i))
          (replicaOverlap t S₀ σ₁ σ₂ - q)
        ∂(interpGibbsMeasure u₀ W₀ h η₀) ∂(interpGibbsMeasure u₀ W₀ h η₀) =
    (1 / 2 : ℝ) * ∑ e : UpperTriIdx n, (t * S₀ e.1.1 e.1.2) *
        (1 - interpExpect u₀ W₀ h η₀
          (fun σ ↦ isingSpin (σ e.1.1) * isingSpin (σ e.1.2)) ^ 2) -
      (1 / 2 : ℝ) * ∑ i : Fin n, q i *
        (1 - interpExpect u₀ W₀ h η₀ (fun σ ↦ isingSpin (σ i)) ^ 2) := by
  let G := interpGibbsMeasure u₀ W₀ h η₀
  let a : (Fin n → Bool) → (Fin n → Bool) → Fin n → ℝ :=
    fun σ₁ σ₂ i ↦ isingSpin (σ₁ i) * isingSpin (σ₂ i)
  let b : Fin n → ℝ := fun i ↦ skOverlapFun h (q i)
  have hsq_pair : ∀ i j : Fin n,
      interpExpect u₀ W₀ h η₀ (fun σ ↦ isingSpin (σ i) * isingSpin (σ j)) ^ 2 =
      ∫ σ₁, ∫ σ₂, a σ₁ σ₂ i * a σ₁ σ₂ j ∂G ∂G := fun i j ↦ by
    rw [interpExpect, sq]
    have hsep : ∀ σ₁ σ₂ : Fin n → Bool, a σ₁ σ₂ i * a σ₁ σ₂ j =
        (isingSpin (σ₁ i) * isingSpin (σ₁ j)) *
          (isingSpin (σ₂ i) * isingSpin (σ₂ j)) := fun σ₁ σ₂ ↦ by
      dsimp [a]; ring
    simp_rw [hsep, integral_const_mul, integral_mul_const]; rfl
  have hsq_single : ∀ i : Fin n,
      interpExpect u₀ W₀ h η₀ (fun σ ↦ isingSpin (σ i)) ^ 2 =
      ∫ σ₁, ∫ σ₂, a σ₁ σ₂ i ∂G ∂G := fun i ↦ by
    rw [interpExpect, sq]
    simp_rw [a, integral_const_mul, integral_mul_const]; rfl
  have hW_tri : (1 / 2 : ℝ) * ∑ e : UpperTriIdx n, (t * S₀ e.1.1 e.1.2) *
        (1 - interpExpect u₀ W₀ h η₀
          (fun σ ↦ isingSpin (σ e.1.1) * isingSpin (σ e.1.2)) ^ 2) =
      (t / 4) * ∫ σ₁, ∫ σ₂,
        ∑ i : Fin n, ∑ j : Fin n, S₀ i j * (1 - a σ₁ σ₂ i * a σ₁ σ₂ j) ∂G ∂G := by
    have hsym : ∀ i j : Fin n,
        t * S₀ i j * (1 - ∫ σ₁, ∫ σ₂, a σ₁ σ₂ i * a σ₁ σ₂ j ∂G ∂G) =
        t * S₀ j i * (1 - ∫ σ₁, ∫ σ₂, a σ₁ σ₂ j * a σ₁ σ₂ i ∂G ∂G) := fun i j ↦ by
      rw [hS_vp.isSymm.apply i j]; simp_rw [mul_comm (a _ _ i) (a _ _ j)]
    have hdiag : ∀ i : Fin n,
        t * S₀ i i * (1 - ∫ σ₁, ∫ σ₂, a σ₁ σ₂ i * a σ₁ σ₂ i ∂G ∂G) = 0 := fun i ↦ by
      rw [hS_vp.diag_zero i, mul_zero, zero_mul]
    have h2 := sum_symm_diag_zero_eq_two_mul_upperTri hsym hdiag
    have hsum_eq : (∑ e : UpperTriIdx n, (t * S₀ e.1.1 e.1.2) *
          (1 - interpExpect u₀ W₀ h η₀
            (fun σ ↦ isingSpin (σ e.1.1) * isingSpin (σ e.1.2)) ^ 2)) =
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          t * S₀ i j * (1 - ∫ σ₁, ∫ σ₂, a σ₁ σ₂ i * a σ₁ σ₂ j ∂G ∂G) := by
      simp_rw [hsq_pair]; rw [h2]; ring
    rw [hsum_eq]
    have hin : ∀ σ₁ : Fin n → Bool,
        (∫ σ₂, ∑ i : Fin n, ∑ j : Fin n, S₀ i j * (1 - a σ₁ σ₂ i * a σ₁ σ₂ j) ∂G) =
        ∑ i : Fin n, ∑ j : Fin n, S₀ i j * (1 - ∫ σ₂, a σ₁ σ₂ i * a σ₁ σ₂ j ∂G) :=
      fun σ₁ ↦ by
        rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_const_mul, integral_sub (integrable_const _) Integrable.of_finite,
          integral_const, probReal_univ, one_smul]
    have hint_swap : (∑ i : Fin n, ∑ j : Fin n,
          t * S₀ i j * (1 - ∫ σ₁, ∫ σ₂, a σ₁ σ₂ i * a σ₁ σ₂ j ∂G ∂G)) =
        t * ∫ σ₁, ∫ σ₂, ∑ i : Fin n, ∑ j : Fin n, S₀ i j * (1 - a σ₁ σ₂ i * a σ₁ σ₂ j)
          ∂G ∂G := by
      simp_rw [hin]
      rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, integral_sub (integrable_const _) Integrable.of_finite,
        integral_const, probReal_univ, one_smul]
      ring
    rw [hint_swap]; ring
  have hη_sum : (1 / 2 : ℝ) * ∑ i : Fin n, q i *
        (1 - interpExpect u₀ W₀ h η₀ (fun σ ↦ isingSpin (σ i)) ^ 2) =
      (t / 2) * ∫ σ₁, ∫ σ₂,
        ∑ i : Fin n, ∑ j : Fin n, S₀ i j * b j * (1 - a σ₁ σ₂ i) ∂G ∂G := by
    have hq_step : ∀ i : Fin n, q i = t * ∑ j : Fin n, S₀ i j * b j := fun i ↦ by
      have hs := congrFun hq_sol.eq_step i
      simpa [qIterStep_apply, b] using hs
    simp_rw [hsq_single, hq_step]
    have hin : ∀ σ₁ : Fin n → Bool,
        (∫ σ₂, ∑ i : Fin n, ∑ j : Fin n, S₀ i j * b j * (1 - a σ₁ σ₂ i) ∂G) =
        ∑ i : Fin n, ∑ j : Fin n, S₀ i j * b j * (1 - ∫ σ₂, a σ₁ σ₂ i ∂G) :=
      fun σ₁ ↦ by
        rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_const_mul, integral_sub (integrable_const _) Integrable.of_finite,
          integral_const, probReal_univ, one_smul]
    simp_rw [hin]
    have hleft : (1 / 2 : ℝ) * ∑ i : Fin n, (t * ∑ j : Fin n, S₀ i j * b j) *
          (1 - ∫ σ₁, ∫ σ₂, a σ₁ σ₂ i ∂G ∂G) =
        ∑ i : Fin n, (t / 2) * ∑ j : Fin n, S₀ i j * b j * (1 - ∫ σ₁, ∫ σ₂, a σ₁ σ₂ i ∂G ∂G) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hleft]
    conv_rhs => rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_sub (integrable_const _) Integrable.of_finite,
      integral_const, probReal_univ, one_smul]
  have hrem_exp : (∫ σ₁, ∫ σ₂,
        dotProduct (fun i ↦ isingSpin (σ₁ i) * isingSpin (σ₂ i) - skOverlapFun h (q i))
          (replicaOverlap t S₀ σ₁ σ₂ - q) ∂G ∂G) =
      t * ∫ σ₁, ∫ σ₂,
        ∑ i : Fin n, ∑ j : Fin n, S₀ i j * (a σ₁ σ₂ i - b i) * (a σ₁ σ₂ j - b j) ∂G ∂G := by
    have hpt_dot : ∀ σ₁ σ₂ : Fin n → Bool,
        dotProduct (fun i ↦ isingSpin (σ₁ i) * isingSpin (σ₂ i) - skOverlapFun h (q i))
          (replicaOverlap t S₀ σ₁ σ₂ - q) =
        t * ∑ i : Fin n, ∑ j : Fin n, S₀ i j * (a σ₁ σ₂ i - b i) * (a σ₁ σ₂ j - b j) := by
      intro σ₁ σ₂
      simp only [dotProduct, Pi.sub_apply, replicaOverlap_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hqi : q i = t * ∑ j : Fin n, S₀ i j * b j := by
        have hs := congrFun hq_sol.eq_step i
        simpa [qIterStep_apply, b] using hs
      nth_rw 2 [hqi]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [a, b]; ring
    simp_rw [hpt_dot, integral_const_mul]
  have hquad_const : dotProduct (1 - skOverlapFun h ∘ q) (S₀ *ᵥ (1 - skOverlapFun h ∘ q)) =
      ∑ i : Fin n, ∑ j : Fin n, S₀ i j * (1 - b i) * (1 - b j) := by
    simp only [dotProduct, Pi.sub_apply, Pi.one_apply, Function.comp_apply, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by dsimp [b]; ring
  have hcomb : ∀ σ₁ σ₂ : Fin n → Bool,
      (t / 4) * (∑ i : Fin n, ∑ j : Fin n, S₀ i j * (1 - b i) * (1 - b j)) -
        (1 / 4 : ℝ) * (t * ∑ i : Fin n, ∑ j : Fin n,
          S₀ i j * (a σ₁ σ₂ i - b i) * (a σ₁ σ₂ j - b j)) =
      (t / 4) * (∑ i : Fin n, ∑ j : Fin n, S₀ i j * (1 - a σ₁ σ₂ i * a σ₁ σ₂ j)) -
        (t / 2) * (∑ i : Fin n, ∑ j : Fin n, S₀ i j * b j * (1 - a σ₁ σ₂ i)) := by
    intro σ₁ σ₂
    have hsym1 : ∑ i : Fin n, ∑ j : Fin n, S₀ i j * b i =
        ∑ i : Fin n, ∑ j : Fin n, S₀ i j * b j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hS_vp.isSymm.apply j i]
    have hsym2 : ∑ i : Fin n, ∑ j : Fin n, S₀ i j * b i * a σ₁ σ₂ j =
        ∑ i : Fin n, ∑ j : Fin n, S₀ i j * b j * a σ₁ σ₂ i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hS_vp.isSymm.apply j i]
    have hsub1 : (∑ i : Fin n, ∑ j : Fin n, S₀ i j * (1 - b i) * (1 - b j)) -
        (∑ i : Fin n, ∑ j : Fin n, S₀ i j * (a σ₁ σ₂ i - b i) * (a σ₁ σ₂ j - b j)) =
        (∑ i : Fin n, ∑ j : Fin n, S₀ i j * (1 - a σ₁ σ₂ i * a σ₁ σ₂ j)) -
        ((∑ i : Fin n, ∑ j : Fin n, S₀ i j * b i) +
          (∑ i : Fin n, ∑ j : Fin n, S₀ i j * b j) -
          (∑ i : Fin n, ∑ j : Fin n, S₀ i j * b i * a σ₁ σ₂ j) -
          (∑ i : Fin n, ∑ j : Fin n, S₀ i j * b j * a σ₁ σ₂ i)) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h2b : 2 * ∑ i : Fin n, ∑ j : Fin n, S₀ i j * b j * (1 - a σ₁ σ₂ i) =
        (∑ i : Fin n, ∑ j : Fin n, S₀ i j * b j + ∑ i : Fin n, ∑ j : Fin n, S₀ i j * b j) -
          (∑ i : Fin n, ∑ j : Fin n, S₀ i j * b j * a σ₁ σ₂ i +
            ∑ i : Fin n, ∑ j : Fin n, S₀ i j * b j * a σ₁ σ₂ i) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hsub_assoc : ∀ x y z : ℝ, x - y - z = x - (y + z) := fun _ _ _ ↦ by ring
    have heq_main : (∑ i : Fin n, ∑ j : Fin n, S₀ i j * (1 - b i) * (1 - b j)) -
        (∑ i : Fin n, ∑ j : Fin n, S₀ i j * (a σ₁ σ₂ i - b i) * (a σ₁ σ₂ j - b j)) =
        (∑ i : Fin n, ∑ j : Fin n, S₀ i j * (1 - a σ₁ σ₂ i * a σ₁ σ₂ j)) -
        2 * ∑ i : Fin n, ∑ j : Fin n, S₀ i j * b j * (1 - a σ₁ σ₂ i) := by
      rw [hsub1, hsym1, hsym2, hsub_assoc, ← h2b]
    calc (t / 4) * (∑ i : Fin n, ∑ j : Fin n, S₀ i j * (1 - b i) * (1 - b j)) -
          (1 / 4 : ℝ) * (t * ∑ i : Fin n, ∑ j : Fin n,
            S₀ i j * (a σ₁ σ₂ i - b i) * (a σ₁ σ₂ j - b j))
        = (t / 4) * ((∑ i : Fin n, ∑ j : Fin n, S₀ i j * (1 - b i) * (1 - b j)) -
            (∑ i : Fin n, ∑ j : Fin n, S₀ i j * (a σ₁ σ₂ i - b i) * (a σ₁ σ₂ j - b j))) := by
          ring
      _ = (t / 4) * ((∑ i : Fin n, ∑ j : Fin n, S₀ i j * (1 - a σ₁ σ₂ i * a σ₁ σ₂ j)) -
            2 * ∑ i : Fin n, ∑ j : Fin n, S₀ i j * b j * (1 - a σ₁ σ₂ i)) := by
          rw [heq_main]
      _ = (t / 4) * (∑ i : Fin n, ∑ j : Fin n, S₀ i j * (1 - a σ₁ σ₂ i * a σ₁ σ₂ j)) -
            (t / 2) * (∑ i : Fin n, ∑ j : Fin n, S₀ i j * b j * (1 - a σ₁ σ₂ i)) := by
          ring
  rw [hW_tri, hη_sum, hrem_exp, hquad_const]
  have hconst_int : (t / 4) * ∑ i : Fin n, ∑ j : Fin n, S₀ i j * (1 - b i) * (1 - b j) =
      ∫ _σ₁, ∫ _σ₂, (t / 4) * ∑ i : Fin n, ∑ j : Fin n, S₀ i j * (1 - b i) * (1 - b j) ∂G ∂G :=
    by simp
  rw [hconst_int, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  simp_rw [← integral_const_mul]
  rw [← integral_sub Integrable.of_finite Integrable.of_finite,
    ← integral_sub Integrable.of_finite Integrable.of_finite]
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ₁ ↦ ?_)
  dsimp only
  rw [← integral_sub Integrable.of_finite Integrable.of_finite,
    ← integral_sub Integrable.of_finite Integrable.of_finite]
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ₂ ↦ hcomb σ₁ σ₂)

theorem guerra_deriv_identity {n : ℕ} {u₀ t : ℝ} (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1)
    (ht0 : 0 ≤ t) {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS_vp : IsVarianceProfile S₀)
    (h : ℝ) {q : Fin n → ℝ} (hq_sol : IsOverlapSolution t h S₀ q) :
    (n : ℝ)⁻¹ * ∫ z : UpperTriIdx n ⊕ Fin n → ℝ, guerraLogDeriv t S₀ q h u₀ z
        ∂(Measure.pi fun _ : UpperTriIdx n ⊕ Fin n ↦ gaussianReal 0 1) =
      (t / (4 * (n : ℝ))) * dotProduct (1 - skOverlapFun h ∘ q) (S₀ *ᵥ (1 - skOverlapFun h ∘ q)) -
        (4 * (n : ℝ))⁻¹ * ∫ z : UpperTriIdx n ⊕ Fin n → ℝ,
          ∫ σ₁, ∫ σ₂,
            dotProduct (fun i ↦ isingSpin (σ₁ i) * isingSpin (σ₂ i) - skOverlapFun h (q i))
              (replicaOverlap t S₀ σ₁ σ₂ - q)
            ∂(interpGibbsMeasure u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z))
            ∂(interpGibbsMeasure u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z))
          ∂(Measure.pi fun _ : UpperTriIdx n ⊕ Fin n ↦ gaussianReal 0 1) := by
  let μ := Measure.pi fun _ : UpperTriIdx n ⊕ Fin n ↦ gaussianReal 0 1
  have hq_nn : ∀ i : Fin n, 0 ≤ q i := hq_sol.nonneg
  have hW_int : ∀ e : UpperTriIdx n, Integrable (fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦
      Real.sqrt (t * S₀ e.1.1 e.1.2) * z (Sum.inl e) *
        interpExpect u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
          (fun σ ↦ isingSpin (σ e.1.1) * isingSpin (σ e.1.2))) μ := fun e ↦ by
    refine ((integrable_pi_gaussianReal_abs_coord
        (Sum.inl e : UpperTriIdx n ⊕ Fin n)).const_mul
        (Real.sqrt (t * S₀ e.1.1 e.1.2))).mono' ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
    · have hm : Measurable fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦
          interpExpect u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
            (fun σ ↦ isingSpin (σ e.1.1) * isingSpin (σ e.1.2)) :=
        (continuous_interpExpect_u_pair h _).measurable.comp
          (measurable_const.prodMk (measurable_canonicalPair t S₀ q))
      exact ((measurable_const.mul (measurable_pi_apply (Sum.inl e))).mul hm).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
        (abs_interpExpect_le_one _ _ _ _ fun σ ↦ by
          rw [abs_mul, abs_isingSpin, abs_isingSpin, mul_one])
  have hη_int : ∀ i : Fin n, Integrable (fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦
      Real.sqrt (q i) * z (Sum.inr i) *
        interpExpect u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
          (fun σ ↦ isingSpin (σ i))) μ := fun i ↦ by
    refine ((integrable_pi_gaussianReal_abs_coord
        (Sum.inr i : UpperTriIdx n ⊕ Fin n)).const_mul
        (Real.sqrt (q i))).mono' ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
    · have hm : Measurable fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦
          interpExpect u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
            (fun σ ↦ isingSpin (σ i)) :=
        (continuous_interpExpect_u_pair h _).measurable.comp
          (measurable_const.prodMk (measurable_canonicalPair t S₀ q))
      exact ((measurable_const.mul (measurable_pi_apply (Sum.inr i))).mul hm).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
        (abs_interpExpect_le_one _ _ _ _ fun σ ↦ by rw [abs_isingSpin])
  have hsumW_int : Integrable (fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦
      (1 / (2 * Real.sqrt u₀)) * ∑ e : UpperTriIdx n,
        Real.sqrt (t * S₀ e.1.1 e.1.2) * z (Sum.inl e) *
          interpExpect u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
            (fun σ ↦ isingSpin (σ e.1.1) * isingSpin (σ e.1.2))) μ :=
    (integrable_sum_finset Finset.univ fun e _ ↦ hW_int e).const_mul _
  have hsumη_int : Integrable (fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦
      (1 / (2 * Real.sqrt (1 - u₀))) * ∑ i : Fin n,
        Real.sqrt (q i) * z (Sum.inr i) *
          interpExpect u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
            (fun σ ↦ isingSpin (σ i))) μ :=
    (integrable_sum_finset Finset.univ fun i _ ↦ hη_int i).const_mul _
  have hsplit_int : (∫ z : UpperTriIdx n ⊕ Fin n → ℝ, guerraLogDeriv t S₀ q h u₀ z ∂μ) =
      (1 / (2 * Real.sqrt u₀)) * ∑ e : UpperTriIdx n,
        Real.sqrt (t * S₀ e.1.1 e.1.2) *
          ∫ z : UpperTriIdx n ⊕ Fin n → ℝ, z (Sum.inl e) *
            interpExpect u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
              (fun σ ↦ isingSpin (σ e.1.1) * isingSpin (σ e.1.2)) ∂μ -
      (1 / (2 * Real.sqrt (1 - u₀))) * ∑ i : Fin n,
        Real.sqrt (q i) *
          ∫ z : UpperTriIdx n ⊕ Fin n → ℝ, z (Sum.inr i) *
            interpExpect u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
              (fun σ ↦ isingSpin (σ i)) ∂μ := by
    simp_rw [guerraLogDeriv_def]
    rw [integral_sub hsumW_int hsumη_int, integral_const_mul, integral_const_mul]
    congr 1
    · congr 1
      rw [integral_sum_finset Finset.univ fun e _ ↦ hW_int e]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hrew : (fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦
            Real.sqrt (t * S₀ e.1.1 e.1.2) * z (Sum.inl e) *
              interpExpect u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
                (fun σ ↦ isingSpin (σ e.1.1) * isingSpin (σ e.1.2))) =
          fun z ↦ Real.sqrt (t * S₀ e.1.1 e.1.2) * (z (Sum.inl e) *
            interpExpect u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
              (fun σ ↦ isingSpin (σ e.1.1) * isingSpin (σ e.1.2))) := by
        ext z; ring
      rw [hrew, integral_const_mul]
    · congr 1
      rw [integral_sum_finset Finset.univ fun i _ ↦ hη_int i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrew : (fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦
            Real.sqrt (q i) * z (Sum.inr i) *
              interpExpect u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
                (fun σ ↦ isingSpin (σ i))) =
          fun z ↦ Real.sqrt (q i) * (z (Sum.inr i) *
            interpExpect u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
              (fun σ ↦ isingSpin (σ i))) := by
        ext z; ring
      rw [hrew, integral_const_mul]
  let f_dot : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun σ₁ σ₂ ↦
    dotProduct (fun i ↦ isingSpin (σ₁ i) * isingSpin (σ₂ i) - skOverlapFun h (q i))
      (replicaOverlap t S₀ σ₁ σ₂ - q)
  let remFn (W₀ : Matrix (Fin n) (Fin n) ℝ) (η₀ : Fin n → ℝ) : ℝ :=
    ∫ σ₁, ∫ σ₂, f_dot σ₁ σ₂ ∂(interpGibbsMeasure u₀ W₀ h η₀) ∂(interpGibbsMeasure u₀ W₀ h η₀)
  have hrem_cont : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ remFn p.1 p.2 := by
    have heq : (fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ remFn p.1 p.2) =
        fun p ↦ ∑ σ₁ : Fin n → Bool, ∑ σ₂ : Fin n → Bool,
          f_dot σ₁ σ₂ *
            ((interpGibbsMeasure u₀ p.1 h p.2).real {σ₁} *
              (interpGibbsMeasure u₀ p.1 h p.2).real {σ₂}) := by
      ext p; dsimp only [remFn]
      rw [integral_fintype Integrable.of_finite]
      refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
      rw [smul_eq_mul, integral_fintype Integrable.of_finite, Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ₂ _ ↦ by rw [smul_eq_mul]; ring
    rw [heq]
    exact continuous_sum_finset _ fun σ₁ _ ↦ continuous_sum_finset _ fun σ₂ _ ↦
      continuous_const.mul ((continuous_interpGibbs_singleton u₀ h σ₁).mul
        (continuous_interpGibbs_singleton u₀ h σ₂))
  let M_dot : ℝ := ∑ σ₁ : Fin n → Bool, ∑ σ₂ : Fin n → Bool, |f_dot σ₁ σ₂|
  have hrem_bdd : ∀ W₀ η₀, |remFn W₀ η₀| ≤ M_dot := fun W₀ η₀ ↦ by
    dsimp only [remFn]
    have hpt : ∀ σ₁ σ₂, |f_dot σ₁ σ₂| ≤ M_dot := fun σ₁ σ₂ ↦
      (Finset.single_le_sum (f := fun τ₂ ↦ |f_dot σ₁ τ₂|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ σ₂)).trans
        (Finset.single_le_sum (f := fun τ₁ ↦ ∑ τ₂ : Fin n → Bool, |f_dot τ₁ τ₂|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ σ₁))
    calc |∫ σ₁, ∫ σ₂, f_dot σ₁ σ₂
            ∂(interpGibbsMeasure u₀ W₀ h η₀) ∂(interpGibbsMeasure u₀ W₀ h η₀)|
        ≤ ∫ σ₁, |∫ σ₂, f_dot σ₁ σ₂ ∂(interpGibbsMeasure u₀ W₀ h η₀)|
            ∂(interpGibbsMeasure u₀ W₀ h η₀) := abs_integral_le_integral_abs
      _ ≤ ∫ σ₁, ∫ σ₂, |f_dot σ₁ σ₂|
            ∂(interpGibbsMeasure u₀ W₀ h η₀) ∂(interpGibbsMeasure u₀ W₀ h η₀) :=
          integral_mono Integrable.of_finite Integrable.of_finite
            fun σ₁ ↦ abs_integral_le_integral_abs
      _ ≤ ∫ _σ₁, M_dot ∂(interpGibbsMeasure u₀ W₀ h η₀) :=
          integral_mono Integrable.of_finite (integrable_const _) fun σ₁ ↦
            (integral_mono Integrable.of_finite (integrable_const _)
              (hpt σ₁)).trans_eq (by simp [M_dot])
      _ = M_dot := by simp
  have hrem_int : Integrable (fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦
      remFn (guerraFieldMat t S₀ z) (guerraFieldVec q z)) μ :=
    integrable_all_cont_bound t S₀ q hrem_cont hrem_bdd
  have hW_simp : (1 / (2 * Real.sqrt u₀)) * ∑ e : UpperTriIdx n,
      Real.sqrt (t * S₀ e.1.1 e.1.2) *
        (Real.sqrt u₀ * Real.sqrt (t * S₀ e.1.1 e.1.2) *
          ∫ z : UpperTriIdx n ⊕ Fin n → ℝ,
            (1 - interpExpect u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
              (fun σ ↦ isingSpin (σ e.1.1) * isingSpin (σ e.1.2)) ^ 2) ∂μ) =
      ∫ z : UpperTriIdx n ⊕ Fin n → ℝ,
        (1 / 2 : ℝ) * ∑ e : UpperTriIdx n, (t * S₀ e.1.1 e.1.2) *
          (1 - interpExpect u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
            (fun σ ↦ isingSpin (σ e.1.1) * isingSpin (σ e.1.2)) ^ 2) ∂μ := by
    have hsu_ne : Real.sqrt u₀ ≠ 0 := (Real.sqrt_pos.mpr hu₀.1).ne'
    have hterm_eq : ∀ e : UpperTriIdx n,
        (1 / (2 * Real.sqrt u₀)) * (Real.sqrt (t * S₀ e.1.1 e.1.2) *
          (Real.sqrt u₀ * Real.sqrt (t * S₀ e.1.1 e.1.2) *
            ∫ z : UpperTriIdx n ⊕ Fin n → ℝ,
              (1 - interpExpect u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
                (fun σ ↦ isingSpin (σ e.1.1) * isingSpin (σ e.1.2)) ^ 2) ∂μ)) =
        ∫ z : UpperTriIdx n ⊕ Fin n → ℝ,
          (1 / 2 : ℝ) * ((t * S₀ e.1.1 e.1.2) *
            (1 - interpExpect u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
              (fun σ ↦ isingSpin (σ e.1.1) * isingSpin (σ e.1.2)) ^ 2)) ∂μ := fun e ↦ by
      let I : ℝ := ∫ z : UpperTriIdx n ⊕ Fin n → ℝ,
        (1 - interpExpect u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
          (fun σ ↦ isingSpin (σ e.1.1) * isingSpin (σ e.1.2)) ^ 2) ∂μ
      have hsq : Real.sqrt (t * S₀ e.1.1 e.1.2) ^ 2 = t * S₀ e.1.1 e.1.2 :=
        Real.sq_sqrt (mul_nonneg ht0 (hS_vp.nonneg _ _))
      rw [integral_const_mul, integral_const_mul]
      change (1 / (2 * Real.sqrt u₀)) * (Real.sqrt (t * S₀ e.1.1 e.1.2) *
          (Real.sqrt u₀ * Real.sqrt (t * S₀ e.1.1 e.1.2) * I)) =
        (1 / 2 : ℝ) * ((t * S₀ e.1.1 e.1.2) * I)
      calc (1 / (2 * Real.sqrt u₀)) * (Real.sqrt (t * S₀ e.1.1 e.1.2) *
            (Real.sqrt u₀ * Real.sqrt (t * S₀ e.1.1 e.1.2) * I))
          = (Real.sqrt (t * S₀ e.1.1 e.1.2) ^ 2 * Real.sqrt u₀ / (2 * Real.sqrt u₀)) * I := by
            ring
        _ = (t * S₀ e.1.1 e.1.2 / 2) * I := by rw [hsq]; field_simp [hsu_ne]
        _ = (1 / 2 : ℝ) * ((t * S₀ e.1.1 e.1.2) * I) := by ring
    rw [Finset.mul_sum]
    simp_rw [hterm_eq]
    rw [← integral_sum_finset Finset.univ fun e _ ↦ ?_]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only; rw [Finset.mul_sum]
    · let f_e (W₀ : Matrix (Fin n) (Fin n) ℝ) (η₀ : Fin n → ℝ) : ℝ :=
        (1 / 2 : ℝ) * ((t * S₀ e.1.1 e.1.2) *
          (1 - interpExpect u₀ W₀ h η₀
            (fun σ ↦ isingSpin (σ e.1.1) * isingSpin (σ e.1.2)) ^ 2))
      have hcont : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ f_e p.1 p.2 :=
        continuous_const.mul (continuous_const.mul (continuous_const.sub
          (((continuous_interpExpect_u_pair h _).comp (continuous_const.prodMk continuous_id)).pow
            2)))
      exact integrable_all_cont_bound t S₀ q (F := f_e) hcont
        (B := (1 / 2 : ℝ) * (t * S₀ e.1.1 e.1.2) * 2) fun W₀ η₀ ↦ by
          dsimp only [f_e]
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
            abs_of_nonneg (mul_nonneg ht0 (hS_vp.nonneg _ _))]
          have hc_nn : 0 ≤ (1 / 2 : ℝ) * (t * S₀ e.1.1 e.1.2) :=
            mul_nonneg (by positivity) (mul_nonneg ht0 (hS_vp.nonneg _ _))
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hc_nn
          have hb := abs_interpExpect_le_one u₀ W₀ h η₀ (f := fun σ ↦
            isingSpin (σ e.1.1) * isingSpin (σ e.1.2)) fun σ ↦ by
            rw [abs_mul, abs_isingSpin, abs_isingSpin, mul_one]
          have hsq : interpExpect u₀ W₀ h η₀
              (fun σ ↦ isingSpin (σ e.1.1) * isingSpin (σ e.1.2)) ^ 2 ≤ 1 := by
            nlinarith [abs_le.mp hb]
          rw [abs_of_nonneg (by linarith)]; linarith [sq_nonneg (interpExpect u₀ W₀ h η₀
            (fun σ ↦ isingSpin (σ e.1.1) * isingSpin (σ e.1.2)))]
  have hη_simp : (1 / (2 * Real.sqrt (1 - u₀))) * ∑ i : Fin n,
      Real.sqrt (q i) *
        (Real.sqrt (1 - u₀) * Real.sqrt (q i) *
          ∫ z : UpperTriIdx n ⊕ Fin n → ℝ,
            (1 - interpExpect u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
              (fun σ ↦ isingSpin (σ i)) ^ 2) ∂μ) =
      ∫ z : UpperTriIdx n ⊕ Fin n → ℝ,
        (1 / 2 : ℝ) * ∑ i : Fin n, q i *
          (1 - interpExpect u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
            (fun σ ↦ isingSpin (σ i)) ^ 2) ∂μ := by
    have hsu1_ne : Real.sqrt (1 - u₀) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hu₀.2)).ne'
    have hterm_eq : ∀ i : Fin n,
        (1 / (2 * Real.sqrt (1 - u₀))) * (Real.sqrt (q i) *
          (Real.sqrt (1 - u₀) * Real.sqrt (q i) *
            ∫ z : UpperTriIdx n ⊕ Fin n → ℝ,
              (1 - interpExpect u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
                (fun σ ↦ isingSpin (σ i)) ^ 2) ∂μ)) =
        ∫ z : UpperTriIdx n ⊕ Fin n → ℝ,
          (1 / 2 : ℝ) * (q i *
            (1 - interpExpect u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
              (fun σ ↦ isingSpin (σ i)) ^ 2)) ∂μ := fun i ↦ by
      let I : ℝ := ∫ z : UpperTriIdx n ⊕ Fin n → ℝ,
        (1 - interpExpect u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
          (fun σ ↦ isingSpin (σ i)) ^ 2) ∂μ
      have hsq : Real.sqrt (q i) ^ 2 = q i := Real.sq_sqrt (hq_nn i)
      rw [integral_const_mul, integral_const_mul]
      change (1 / (2 * Real.sqrt (1 - u₀))) * (Real.sqrt (q i) *
          (Real.sqrt (1 - u₀) * Real.sqrt (q i) * I)) =
        (1 / 2 : ℝ) * (q i * I)
      calc (1 / (2 * Real.sqrt (1 - u₀))) * (Real.sqrt (q i) *
            (Real.sqrt (1 - u₀) * Real.sqrt (q i) * I))
          = (Real.sqrt (q i) ^ 2 * Real.sqrt (1 - u₀) / (2 * Real.sqrt (1 - u₀))) * I := by
            ring
        _ = (q i / 2) * I := by rw [hsq]; field_simp [hsu1_ne]
        _ = (1 / 2 : ℝ) * (q i * I) := by ring
    rw [Finset.mul_sum]
    simp_rw [hterm_eq]
    rw [← integral_sum_finset Finset.univ fun i _ ↦ ?_]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only; rw [Finset.mul_sum]
    · let f_i (W₀ : Matrix (Fin n) (Fin n) ℝ) (η₀ : Fin n → ℝ) : ℝ :=
        (1 / 2 : ℝ) * (q i * (1 - interpExpect u₀ W₀ h η₀ (fun σ ↦ isingSpin (σ i)) ^ 2))
      have hcont : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ f_i p.1 p.2 :=
        continuous_const.mul (continuous_const.mul (continuous_const.sub
          (((continuous_interpExpect_u_pair h _).comp (continuous_const.prodMk continuous_id)).pow
            2)))
      exact integrable_all_cont_bound t S₀ q (F := f_i) hcont (B := (1 / 2 : ℝ) * q i * 2)
        fun W₀ η₀ ↦ by
          dsimp only [f_i]
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
            abs_of_nonneg (hq_nn i)]
          have hq_half_nn : 0 ≤ (1 / 2 : ℝ) * q i := mul_nonneg (by positivity) (hq_nn i)
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hq_half_nn
          have hb := abs_interpExpect_le_one u₀ W₀ h η₀ (f := fun σ ↦ isingSpin (σ i)) fun σ ↦ by
            rw [abs_isingSpin]
          have hsq : interpExpect u₀ W₀ h η₀ (fun σ ↦ isingSpin (σ i)) ^ 2 ≤ 1 := by
            nlinarith [abs_le.mp hb]
          rw [abs_of_nonneg (by linarith)]; linarith [sq_nonneg (interpExpect u₀ W₀ h η₀
            (fun σ ↦ isingSpin (σ i)))]
  let F_W (W₀ : Matrix (Fin n) (Fin n) ℝ) (η₀ : Fin n → ℝ) : ℝ :=
    (1 / 2 : ℝ) * ∑ e : UpperTriIdx n, (t * S₀ e.1.1 e.1.2) *
      (1 - interpExpect u₀ W₀ h η₀
        (fun σ ↦ isingSpin (σ e.1.1) * isingSpin (σ e.1.2)) ^ 2)
  have hcont_W : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ F_W p.1 p.2 :=
    continuous_const.mul (continuous_sum_finset _ fun e _ ↦ continuous_const.mul
      (continuous_const.sub (((continuous_interpExpect_u_pair h _).comp
        (continuous_const.prodMk continuous_id)).pow 2)))
  have hint_W_tot : Integrable (fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦
      F_W (guerraFieldMat t S₀ z) (guerraFieldVec q z)) μ := by
    refine integrable_all_cont_bound t S₀ q hcont_W
      (B := (1 / 2 : ℝ) * ∑ e : UpperTriIdx n, (t * S₀ e.1.1 e.1.2) * 2) fun W₀ η₀ ↦ by
        dsimp only [F_W]
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun e _ ↦ ?_)) (by positivity)
        rw [abs_mul, abs_of_nonneg (mul_nonneg ht0 (hS_vp.nonneg _ _))]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ht0 (hS_vp.nonneg _ _))
        have hb := abs_interpExpect_le_one u₀ W₀ h η₀ (f := fun σ ↦
          isingSpin (σ e.1.1) * isingSpin (σ e.1.2)) fun σ ↦ by
          rw [abs_mul, abs_isingSpin, abs_isingSpin, mul_one]
        have hsq : interpExpect u₀ W₀ h η₀
            (fun σ ↦ isingSpin (σ e.1.1) * isingSpin (σ e.1.2)) ^ 2 ≤ 1 := by
          nlinarith [abs_le.mp hb]
        rw [abs_of_nonneg (by linarith)]; linarith [sq_nonneg (interpExpect u₀ W₀ h η₀
          (fun σ ↦ isingSpin (σ e.1.1) * isingSpin (σ e.1.2)))]
  let F_η (W₀ : Matrix (Fin n) (Fin n) ℝ) (η₀ : Fin n → ℝ) : ℝ :=
    (1 / 2 : ℝ) * ∑ i : Fin n, q i *
      (1 - interpExpect u₀ W₀ h η₀ (fun σ ↦ isingSpin (σ i)) ^ 2)
  have hcont_η : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ F_η p.1 p.2 :=
    continuous_const.mul (continuous_sum_finset _ fun i _ ↦ continuous_const.mul
      (continuous_const.sub (((continuous_interpExpect_u_pair h _).comp
        (continuous_const.prodMk continuous_id)).pow 2)))
  have hint_η_tot : Integrable (fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦
      F_η (guerraFieldMat t S₀ z) (guerraFieldVec q z)) μ := by
    refine integrable_all_cont_bound t S₀ q hcont_η
      (B := (1 / 2 : ℝ) * ∑ i : Fin n, q i * 2) fun W₀ η₀ ↦ by
        dsimp only [F_η]
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ ?_)) (by positivity)
        rw [abs_mul, abs_of_nonneg (hq_nn i)]
        refine mul_le_mul_of_nonneg_left ?_ (hq_nn i)
        have hb := abs_interpExpect_le_one u₀ W₀ h η₀ (f := fun σ ↦ isingSpin (σ i)) fun σ ↦ by
          rw [abs_isingSpin]
        have hsq : interpExpect u₀ W₀ h η₀ (fun σ ↦ isingSpin (σ i)) ^ 2 ≤ 1 := by
          nlinarith [abs_le.mp hb]
        rw [abs_of_nonneg (by linarith)]; linarith [sq_nonneg (interpExpect u₀ W₀ h η₀
          (fun σ ↦ isingSpin (σ i)))]
  have hW_ibp :
      (∑ e : UpperTriIdx n, Real.sqrt (t * S₀ e.1.1 e.1.2) *
        ∫ z : UpperTriIdx n ⊕ Fin n → ℝ, z (Sum.inl e) *
          interpExpect u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
            (fun σ ↦ isingSpin (σ e.1.1) * isingSpin (σ e.1.2)) ∂μ) =
      ∑ e : UpperTriIdx n, Real.sqrt (t * S₀ e.1.1 e.1.2) *
        (Real.sqrt u₀ * Real.sqrt (t * S₀ e.1.1 e.1.2) *
          ∫ z : UpperTriIdx n ⊕ Fin n → ℝ,
            (1 - interpExpect u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
              (fun σ ↦ isingSpin (σ e.1.1) * isingSpin (σ e.1.2)) ^ 2) ∂μ) :=
    Finset.sum_congr rfl fun e _ ↦ by rw [guerra_ibp_W_term hu₀.1 S₀ q h e]
  have hη_ibp :
      (∑ i : Fin n, Real.sqrt (q i) *
        ∫ z : UpperTriIdx n ⊕ Fin n → ℝ, z (Sum.inr i) *
          interpExpect u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
            (fun σ ↦ isingSpin (σ i)) ∂μ) =
      ∑ i : Fin n, Real.sqrt (q i) *
        (Real.sqrt (1 - u₀) * Real.sqrt (q i) *
          ∫ z : UpperTriIdx n ⊕ Fin n → ℝ,
            (1 - interpExpect u₀ (guerraFieldMat t S₀ z) h (guerraFieldVec q z)
              (fun σ ↦ isingSpin (σ i)) ^ 2) ∂μ) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [guerra_ibp_eta_term hu₀.2 S₀ q h i]
  rw [hsplit_int, hW_ibp, hη_ibp, hW_simp, hη_simp]
  change (n : ℝ)⁻¹ * (∫ z, F_W (guerraFieldMat t S₀ z) (guerraFieldVec q z) ∂μ -
    ∫ z, F_η (guerraFieldMat t S₀ z) (guerraFieldVec q z) ∂μ) = _
  rw [← integral_sub hint_W_tot hint_η_tot]
  have heq_sub : (∫ z : UpperTriIdx n ⊕ Fin n → ℝ,
      (F_W (guerraFieldMat t S₀ z) (guerraFieldVec q z) -
        F_η (guerraFieldMat t S₀ z) (guerraFieldVec q z)) ∂μ) =
      ∫ z : UpperTriIdx n ⊕ Fin n → ℝ,
        ((t / 4) * dotProduct (1 - skOverlapFun h ∘ q) (S₀ *ᵥ (1 - skOverlapFun h ∘ q)) -
          (1 / 4 : ℝ) * remFn (guerraFieldMat t S₀ z) (guerraFieldVec q z)) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun z ↦
      (guerra_pt_alg hS_vp h hq_sol (guerraFieldMat t S₀ z) (guerraFieldVec q z)).symm)
  rw [heq_sub, integral_sub (integrable_const _) (hrem_int.const_mul (1 / 4 : ℝ)),
    integral_const, probReal_univ, one_smul, integral_const_mul, mul_sub]
  congr 1 <;> ring

end Papers.arxiv_2604_25535
