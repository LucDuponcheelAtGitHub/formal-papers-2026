module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taebong Kim, Youngsik Hong, Minsik Kim,
   Sunyoung Choi, Jaewon Jang, Minseo Kim, "A Numerical Realization of Suzuki's
   Weil-Quadratic-Form Operator: The Archimedean Spectral Law, its Universality, and an Operator
   Form of Weil's Positivity Criterion", arXiv:2607.24830 (v3),
   https://arxiv.org/abs/2607.24830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24830.ArchimedeanMellin
public import Papers.arxiv_2607_24830.FiniteElement
public import Papers.arxiv_2607_24830.WeilForm
public import PaperLib.NumberTheory.SelbergClass.Basic

import Papers.arxiv_2607_24830.PrimeSymbolShift
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Archimedean Spectral Law, Selberg-Class Degree Slope, and Picket-Fence Spacings

Formalizes `arXiv:2607.24830v3` (§§3.1–3.3, §3.5) under standard Lean axioms: Result R1 (Steps
3–6, Eqs. R1 & R1', Protection Theorem, `k = 1` comparison), Result R2 (`ψ(ν)` cancellation and
conductor-only universality), Result R2b (Selberg-class degree as spectral log-slope,
`selbergLFunction_degree_eq_numGamma`), and Result R4(a) (picket-fence spacings and vanishing
empirical variance).
-/

public section
namespace Papers.arxiv_2607_24830
open Asymptotics Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped BigOperators Interval Topology

/-! ### Archimedean Linear Coefficient and `digamma` Cancellation -/

/-- Conductor-dependent linear coefficient `c₁(q) = (γ + log(2π) - 1 - log q) / 2`. -/
noncomputable def archLinearCoeff (q : ℝ) : ℝ :=
  (Real.eulerMascheroniConstant + Real.log (2 * Real.pi) - 1 - Real.log q) / 2
/-- Definitional unfolding of `archLinearCoeff`. -/
theorem archLinearCoeff_def (q : ℝ) : archLinearCoeff q =
    (Real.eulerMascheroniConstant + Real.log (2 * Real.pi) - 1 - Real.log q) / 2 := by rfl
/-- Pointwise evaluation of `archLinearCoeff`. -/
@[simp, grind =] theorem archLinearCoeff_apply (q : ℝ) : archLinearCoeff q =
    (Real.eulerMascheroniConstant + Real.log (2 * Real.pi) - 1 - Real.log q) / 2 := by rfl
/-- At conductor `q = 1`, `archLinearCoeff 1` equals `zetaLinearCoeff`. -/
theorem archLinearCoeff_one_eq_zetaLinearCoeff : archLinearCoeff 1 = zetaLinearCoeff := by
  rw [archLinearCoeff_apply, zetaLinearCoeff_def, Real.log_one, sub_zero]
/-- Linear coefficient of `archScrewKernel ν q` from `headLinearCoeff ν` and the shift. -/
noncomputable def archLinearCoeffFromHead (ν q : ℝ) : ℝ :=
  -(1 / 4 : ℝ) * headLinearCoeff ν - ((Real.digamma ν - Real.log Real.pi + Real.log q) / 2)
/-- Definitional unfolding of `archLinearCoeffFromHead`. -/
theorem archLinearCoeffFromHead_def (ν q : ℝ) : archLinearCoeffFromHead ν q =
    -(1 / 4 : ℝ) * headLinearCoeff ν -
      ((Real.digamma ν - Real.log Real.pi + Real.log q) / 2) := by rfl
/-- Pointwise evaluation of `archLinearCoeffFromHead`. -/
@[simp, grind =] theorem archLinearCoeffFromHead_apply (ν q : ℝ) : archLinearCoeffFromHead ν q =
    -(1 / 4 : ℝ) * headLinearCoeff ν -
      ((Real.digamma ν - Real.log Real.pi + Real.log q) / 2) := by rfl
/-- Exact `ψ(ν)` cancellation: `archLinearCoeffFromHead ν q = archLinearCoeff q`. -/
theorem archLinearCoeffFromHead_eq (ν q : ℝ) :
    archLinearCoeffFromHead ν q = archLinearCoeff q := by
  rw [archLinearCoeffFromHead_apply, headLinearCoeff_apply, archLinearCoeff_apply,
    Real.log_mul two_ne_zero Real.pi_ne_zero]; ring
/-- Small-`t` asymptotic of `archScrewKernel ν q` written in terms of `archLinearCoeff q`. -/
theorem isBigO_archScrewKernel_small_t_linearCoeff {ν q : ℝ} (hν : 0 < ν) (hq : 0 < q) :
    (fun t : ℝ ↦ archScrewKernel ν q t - ((1 / 2 : ℝ) * t * Real.log t +
      archLinearCoeff q * t + ((1 - 2 * ν) / 4) * t ^ 2)) =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ 3) := by
  simpa only [archLinearCoeff_def] using isBigO_archScrewKernel_small_t hν hq

/-! ### Linear Kernel Operator Identity and Quadratic Kernel Protection Theorem -/

private lemma intervalIntegral_conj_eq (a b : ℝ) (f : ℝ → ℂ) :
    ∫ y in a..b, star (f y) = star (∫ y in a..b, f y) := by
  rcases le_total a b with h | h
  · rw [intervalIntegral.integral_of_le h, intervalIntegral.integral_of_le h]; exact integral_conj
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_symm (a := b),
      intervalIntegral.integral_of_le h, intervalIntegral.integral_of_le h, Complex.star_def,
      map_neg, ← integral_conj]
/-- Linear kernel operator identity: for `c : ℝ`, `0 < a`, and `v ∈ H₀¹(-a, a; ℂ)`,
`Q_W^a(c |t|; v) = -2 c ∫_{-a}^a ‖v(x)‖² dx`. -/
theorem weilQuadraticForm_linear_kernel (c : ℝ) {a : ℝ} (ha : 0 < a) {v : ℝ → ℂ}
    (hv : TauCeti.IsInH1ZeroInterval (-a) a v) :
    weilQuadraticForm (fun t ↦ c * |t|) a v = -2 * c * ∫ x in (-a)..a, ‖v x‖ ^ 2 := by
  have haa : -a ≤ a := by linarith
  have h0 := integral_max_zero_sub_abs_deriv_eq_nonneg ha le_rfl hv
  have heq : (fun x : ℝ ↦ zeroExtend a v (x + 0) * star (zeroExtend a v x) +
        star (zeroExtend a v (x + 0)) * zeroExtend a v x) =
      (Set.Icc (-a) a).indicator (fun x : ℝ ↦ 2 * ((‖v x‖ ^ 2 : ℝ) : ℂ)) := by
    ext x; by_cases hx : x ∈ Set.Icc (-a) a <;>
      simp only [zeroExtend_apply, Set.indicator_apply, hx, ↓reduceIte, add_zero, zero_mul,
        mul_zero]
    change v x * (starRingEnd ℂ) (v x) + (starRingEnd ℂ) (v x) * v x = _
    rw [mul_comm ((starRingEnd ℂ) _) _, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← two_mul]
  rw [intervalIntegral.integral_congr (fun _ _ ↦ intervalIntegral.integral_congr fun _ _ ↦ by
      rw [sub_zero, max_eq_right (abs_nonneg _)]), heq,
    MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le haa,
    intervalIntegral.integral_const_mul] at h0
  have hpull : (∫ x in (-a)..a, ∫ y in (-a)..a,
        ((c * |x - y| : ℝ) : ℂ) * deriv v x * star (deriv v y)) =
      (c : ℂ) * ∫ x in (-a)..a, ∫ y in (-a)..a,
        ((|x - y| : ℝ) : ℂ) * deriv v x * star (deriv v y) := by
    rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun _ _ ↦ by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by push_cast; ring
  rw [weilQuadraticForm_apply, weilBilinearForm_apply, hpull, h0,
    intervalIntegral.integral_ofReal, show (c : ℂ) * -(2 * ↑(∫ x in (-a)..a, ‖v x‖ ^ 2)) =
      ((-2 * c * ∫ x in (-a)..a, ‖v x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
/-- Rayleigh quotient of `t ↦ c * |t|` equals `-2 * c` for nonzero `v ∈ H₀¹(-a, a; ℂ)`. -/
theorem femRayleighQuotient_linear_kernel (c : ℝ) {a : ℝ} (ha : 0 < a) {v : ℝ → ℂ}
    (hv : TauCeti.IsInH1ZeroInterval (-a) a v) (hpos : 0 < ∫ x in (-a)..a, ‖v x‖ ^ 2) :
    femRayleighQuotient (fun t ↦ c * |t|) a v = -2 * c := by
  rw [femRayleighQuotient_apply, weilQuadraticForm_linear_kernel c ha hv,
    mul_div_cancel_right₀ _ hpos.ne']
/-- Quadratic kernel rank-1 identity: for `c₂ : ℝ`, `0 < a`, and `v ∈ H₀¹(-a, a; ℂ)`,
`Q_W^a(c₂ t²; v) = -2 c₂ ‖∫_{-a}^a x v'(x) dx‖²`. -/
theorem weilQuadraticForm_quad_eq (c₂ : ℝ) {a : ℝ} (ha : 0 < a) {v : ℝ → ℂ}
    (hv : TauCeti.IsInH1ZeroInterval (-a) a v) :
    weilQuadraticForm (fun t ↦ c₂ * t ^ 2) a v =
      -2 * c₂ * ‖∫ x in (-a)..a, (x : ℂ) * deriv v x‖ ^ 2 := by
  have haa : -a ≤ a := by linarith
  have hl2 := TauCeti.isInL2Interval_iff.mpr hv.isInH1Interval.memLp_deriv
  have hz : ∫ x in (-a)..a, deriv v x = 0 := by
    rw [hv.isInH1Interval.integral_deriv_eq_sub (left_mem_Icc.mpr haa)
      (right_mem_Icc.mpr haa), hv.left_eq_zero, hv.right_eq_zero, sub_zero]
  have hi0 := TauCeti.IsInL2Interval.intervalIntegrable haa hl2.star
  have hi1 : IntervalIntegrable (fun y : ℝ ↦ (y : ℂ) * star (deriv v y)) volume (-a) a :=
    hi0.continuousOn_mul (Complex.continuous_ofReal.continuousOn (s := uIcc (-a) a))
  have hi2 : IntervalIntegrable (fun y : ℝ ↦ (y : ℂ) ^ 2 * star (deriv v y)) volume (-a) a :=
    hi0.continuousOn_mul ((Complex.continuous_ofReal.pow 2).continuousOn (s := uIcc (-a) a))
  have hinner : ∀ x : ℝ, (∫ y in (-a)..a,
        ((c₂ * (x - y) ^ 2 : ℝ) : ℂ) * deriv v x * star (deriv v y)) =
      (-2 * (c₂ : ℂ) * ∫ y in (-a)..a, (y : ℂ) * star (deriv v y)) * ((x : ℂ) * deriv v x) +
        ((c₂ : ℂ) * ∫ y in (-a)..a, (y : ℂ) ^ 2 * star (deriv v y)) * deriv v x := fun x ↦ by
    rw [show (fun y : ℝ ↦ ((c₂ * (x - y) ^ 2 : ℝ) : ℂ) * deriv v x * star (deriv v y)) =
        fun y ↦ ((c₂ : ℂ) * (x : ℂ) ^ 2 * deriv v x * star (deriv v y) + (-2 * (c₂ : ℂ) *
          (x : ℂ) * deriv v x) * ((y : ℂ) * star (deriv v y))) + ((c₂ : ℂ) * deriv v x) *
            ((y : ℂ) ^ 2 * star (deriv v y)) from funext fun y ↦ by push_cast; ring,
      intervalIntegral.integral_add ((hi0.const_mul _).add (hi1.const_mul _)) (hi2.const_mul _),
      intervalIntegral.integral_add (hi0.const_mul _) (hi1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral_conj_eq, hz, star_zero]; ring
  have hbi : weilBilinearForm (fun t ↦ c₂ * t ^ 2) a v v =
      ((-2 * c₂ * ‖∫ x in (-a)..a, (x : ℂ) * deriv v x‖ ^ 2 : ℝ) : ℂ) := by
    rw [weilBilinearForm_apply]; simp_rw [hinner]
    rw [intervalIntegral.integral_add (((hl2.intervalIntegrable haa).continuousOn_mul
        (Complex.continuous_ofReal.continuousOn (s := uIcc (-a) a))).const_mul _)
        ((hl2.intervalIntegrable haa).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hz, mul_zero,
      add_zero, show (∫ y in (-a)..a, (y : ℂ) * star (deriv v y)) =
        star (∫ x in (-a)..a, (x : ℂ) * deriv v x) from
          intervalIntegral_conj_eq (-a) a _ ▸ intervalIntegral.integral_congr fun y _ ↦ by
            rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm],
      mul_assoc, mul_assoc, Complex.star_def, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj',
      ← Complex.ofReal_pow]; push_cast; ring
  rw [weilQuadraticForm_apply, hbi, Complex.ofReal_re]
/-- Integration-by-parts rank-1 form: `Q_W^a(c₂ t²; v) = -2 c₂ ‖∫_{-a}^a v(x) dx‖²`. -/
theorem weilQuadraticForm_quad_eq_integral (c₂ : ℝ) {a : ℝ} (ha : 0 < a) {v : ℝ → ℂ}
    (hv : TauCeti.IsInH1ZeroInterval (-a) a v) :
    weilQuadraticForm (fun t ↦ c₂ * t ^ 2) a v = -2 * c₂ * ‖∫ x in (-a)..a, v x‖ ^ 2 := by
  have h := TauCeti.integral_deriv_mul_star_add_mul_deriv_star (by linarith) hv.isInH1Interval
    (TauCeti.isInH1Interval_of_contDiff Complex.ofRealCLM.contDiff :
      TauCeti.IsInH1Interval (-a) a fun x : ℝ ↦ (x : ℂ))
  have h1 : (∫ x in (-a)..a, deriv v x * star (x : ℂ)) = ∫ x in (-a)..a, (x : ℂ) * deriv v x :=
    intervalIntegral.integral_congr fun x _ ↦ by
      rw [Complex.star_def, Complex.conj_ofReal, mul_comm]
  have h2 : (∫ x in (-a)..a, v x * star (deriv (fun s : ℝ ↦ (s : ℂ)) x)) =
      ∫ x in (-a)..a, v x := intervalIntegral.integral_congr fun x _ ↦ by
    have hdx : deriv (fun s : ℝ ↦ (s : ℂ)) x = 1 := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one] using
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id' x)).deriv
    rw [hdx, star_one, mul_one]
  rw [hv.left_eq_zero, hv.right_eq_zero, zero_mul, zero_mul, sub_self, h1, h2] at h
  rw [weilQuadraticForm_quad_eq c₂ ha hv, eq_neg_of_add_eq_zero_left h, norm_neg]
/-- Odd modes decouple from `c₂ t²`: if `v(-x) = -v(x)` on `[-a, a]`, `Q_W^a(c₂ t²; v) = 0`. -/
theorem weilQuadraticForm_quad_eq_zero_of_odd (c₂ : ℝ) {a : ℝ} (ha : 0 < a) {v : ℝ → ℂ}
    (hv : TauCeti.IsInH1ZeroInterval (-a) a v) (hodd : ∀ x ∈ Set.Icc (-a) a, v (-x) = -v x) :
    weilQuadraticForm (fun t ↦ c₂ * t ^ 2) a v = 0 := by
  have hI : ∫ x in (-a)..a, v x = 0 := (mul_eq_zero.mp (by
    have hcomp : ∫ x in (-a)..a, v (-x) = ∫ x in (-a)..a, v x := by
      simpa only [neg_neg] using intervalIntegral.integral_comp_neg v (a := -a) (b := a)
    have hneg : ∫ x in (-a)..a, v (-x) = -∫ x in (-a)..a, v x := by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun x hx ↦
        hodd x (by rwa [Set.uIcc_of_le (by linarith : -a ≤ a)] at hx)
    linear_combination hcomp.symm.trans hneg : (2 : ℂ) * ∫ x in (-a)..a, v x = 0)).resolve_left
    two_ne_zero
  rw [weilQuadraticForm_quad_eq_integral c₂ ha hv, hI, norm_zero, sq, mul_zero, mul_zero]
/-- Rank-1 Cauchy–Schwarz bound: `|Q_W^a(c₂ t²; v)| ≤ 4 |c₂| a ∫_{-a}^a ‖v(x)‖² dx`. -/
theorem abs_weilQuadraticForm_quad_le (c₂ : ℝ) {a : ℝ} (ha : 0 < a) {v : ℝ → ℂ}
    (hv : TauCeti.IsInH1ZeroInterval (-a) a v) :
    |weilQuadraticForm (fun t ↦ c₂ * t ^ 2) a v| ≤
      4 * |c₂| * a * ∫ x in (-a)..a, ‖v x‖ ^ 2 := by
  have haa : -a ≤ a := by linarith
  have h2a : 0 < 2 * a := by linarith
  have hI : IntervalIntegrable (fun x : ℝ ↦ ‖v x‖) volume (-a) a :=
    (hv.isInH1Interval.continuousOn.norm.congr fun _ _ ↦ rfl).intervalIntegrable_of_Icc haa
  have hJ : IntervalIntegrable (fun x : ℝ ↦ ‖v x‖ ^ 2) volume (-a) a :=
    ((hv.isInH1Interval.continuousOn.norm.pow 2).congr fun _ _ ↦ rfl).intervalIntegrable_of_Icc
      haa
  let I : ℝ := ∫ x in (-a)..a, ‖v x‖; let J : ℝ := ∫ x in (-a)..a, ‖v x‖ ^ 2
  have hsq : (∫ x in (-a)..a, (‖v x‖ - I / (2 * a)) ^ 2) = J - I ^ 2 / (2 * a) := by
    rw [show (fun x : ℝ ↦ (‖v x‖ - I / (2 * a)) ^ 2) = fun x ↦ (‖v x‖ ^ 2 -
        (2 * (I / (2 * a))) * ‖v x‖) + (I / (2 * a)) ^ 2 from funext fun _ ↦ by ring,
      intervalIntegral.integral_add (hJ.sub (hI.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hJ (hI.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, show a - -a = 2 * a by ring, smul_eq_mul]
    dsimp only [I, J]; field_simp [h2a.ne']; ring
  have hnorm_le : ‖∫ x in (-a)..a, v x‖ ^ 2 ≤ (2 * a) * J :=
    (pow_le_pow_left₀ (norm_nonneg _) (intervalIntegral.norm_integral_le_integral_norm haa)
      2).trans (by
      have hnn : 0 ≤ J - I ^ 2 / (2 * a) := hsq ▸ intervalIntegral.integral_nonneg haa
        fun _ _ ↦ sq_nonneg _
      rw [sub_nonneg, div_le_iff₀ h2a] at hnn; linarith)
  rw [weilQuadraticForm_quad_eq_integral c₂ ha hv, abs_mul, abs_mul,
    show |(-2 : ℝ)| = 2 by norm_num, abs_of_nonneg (sq_nonneg ‖∫ x in (-a)..a, v x‖)]
  nlinarith [abs_nonneg c₂]
/-- Rayleigh-quotient protection bound: `|R_W^a(c₂ t²; v)| ≤ 4 |c₂| a`. -/
theorem abs_femRayleighQuotient_quad_le (c₂ : ℝ) {a : ℝ} (ha : 0 < a) {v : ℝ → ℂ}
    (hv : TauCeti.IsInH1ZeroInterval (-a) a v) (hpos : 0 < ∫ x in (-a)..a, ‖v x‖ ^ 2) :
    |femRayleighQuotient (fun t ↦ c₂ * t ^ 2) a v| ≤ 4 * |c₂| * a := by
  rw [femRayleighQuotient_apply, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  exact abs_weilQuadraticForm_quad_le c₂ ha hv

/-! ### Quantization, Closed-Form Spectrum, Weyl Counting, and the `k = 1` Anomaly -/

/-- Dirichlet-plus-Maslov quantization frequency `ξ_k = π (k - 1/2) / (2a)`. -/
noncomputable def dirichletQuantizationFreq (a : ℝ) (k : ℕ) : ℝ :=
  Real.pi * ((k : ℝ) - 1 / 2) / (2 * a)
/-- Definitional unfolding of `dirichletQuantizationFreq`. -/
theorem dirichletQuantizationFreq_def (a : ℝ) (k : ℕ) :
    dirichletQuantizationFreq a k = Real.pi * ((k : ℝ) - 1 / 2) / (2 * a) := by rfl
/-- Pointwise evaluation of `dirichletQuantizationFreq`. -/
@[simp, grind =] theorem dirichletQuantizationFreq_apply (a : ℝ) (k : ℕ) :
    dirichletQuantizationFreq a k = Real.pi * ((k : ℝ) - 1 / 2) / (2 * a) := by rfl
/-- Positivity of `dirichletQuantizationFreq a k` for `0 < a` and `1 ≤ k`. -/
theorem dirichletQuantizationFreq_pos {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    0 < dirichletQuantizationFreq a k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [dirichletQuantizationFreq_apply]
  exact div_pos (mul_pos Real.pi_pos (by linarith)) (by linarith)
/-- Dirichlet-Maslov cosine quantization condition `cos(2a * ξ_k) = 0`. -/
theorem cos_two_mul_dirichletQuantizationFreq {a : ℝ} (ha : a ≠ 0) (k : ℕ) :
    Real.cos (2 * a * dirichletQuantizationFreq a k) = 0 := by
  rw [dirichletQuantizationFreq_apply, show 2 * a * (Real.pi * ((k : ℝ) - 1 / 2) / (2 * a)) =
      (k : ℝ) * Real.pi - Real.pi / 2 by field_simp [ha],
    Real.cos_sub_pi_div_two, Real.sin_nat_mul_pi]
/-- Closed-form Archimedean spectral offset `B₀(q) = log q - 2 log 2`. -/
noncomputable def archClosedFormOffset (q : ℝ) : ℝ := Real.log q - 2 * Real.log 2
/-- Definitional unfolding of `archClosedFormOffset`. -/
theorem archClosedFormOffset_def (q : ℝ) :
    archClosedFormOffset q = Real.log q - 2 * Real.log 2 := by rfl
/-- Pointwise evaluation of `archClosedFormOffset`. -/
@[simp, grind =] theorem archClosedFormOffset_apply (q : ℝ) :
    archClosedFormOffset q = Real.log q - 2 * Real.log 2 := by rfl
/-- Special values `B₀(1) = -2 log 2` (Riemann zeta) and `B₀(4) = 0` (odd character mod `4`). -/
theorem archClosedFormOffset_values :
    archClosedFormOffset 1 = -2 * Real.log 2 ∧ archClosedFormOffset 4 = 0 := by
  rw [archClosedFormOffset_apply, archClosedFormOffset_apply, Real.log_one,
    show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
  exact ⟨by ring, sub_self _⟩
/-- Closed-form Archimedean eigenvalue `λ_k(a) = log(1/a) + log(k - 1/2) + B₀(q)`. -/
noncomputable def archClosedFormEig (q a : ℝ) (k : ℕ) : ℝ :=
  Real.log (1 / a) + Real.log ((k : ℝ) - 1 / 2) + archClosedFormOffset q
/-- Definitional unfolding of `archClosedFormEig`. -/
theorem archClosedFormEig_def (q a : ℝ) (k : ℕ) : archClosedFormEig q a k =
    Real.log (1 / a) + Real.log ((k : ℝ) - 1 / 2) + archClosedFormOffset q := by rfl
/-- Pointwise evaluation of `archClosedFormEig`. -/
@[simp, grind =] theorem archClosedFormEig_apply (q a : ℝ) (k : ℕ) : archClosedFormEig q a k =
    Real.log (1 / a) + Real.log ((k : ℝ) - 1 / 2) + archClosedFormOffset q := by rfl
/-- Exact algebraic assembly: `σ(ξ_k) - 2 c₁(q) = λ_k(a)` for `0 < a` and `1 ≤ k`. -/
theorem archSymbol_sub_two_mul_archLinearCoeff (q : ℝ) {a : ℝ} (ha : 0 < a) {k : ℕ}
    (hk : 1 ≤ k) :
    archSymbol (dirichletQuantizationFreq a k) - 2 * archLinearCoeff q =
      archClosedFormEig q a k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkm : 0 < (k : ℝ) - 1 / 2 := by linarith
  rw [archSymbol_of_pos (dirichletQuantizationFreq_pos ha hk),
    show dirichletQuantizationFreq a k = (1 / a) * ((k : ℝ) - 1 / 2) * (Real.pi / 2) by
      rw [dirichletQuantizationFreq_apply]; ring,
    Real.log_mul (mul_pos (one_div_pos.mpr ha) hkm).ne' (half_pos Real.pi_pos).ne',
    Real.log_mul (one_div_pos.mpr ha).ne' hkm.ne', Real.log_div Real.pi_ne_zero two_ne_zero,
    archLinearCoeff_apply, Real.log_mul two_ne_zero Real.pi_ne_zero,
    archClosedFormEig_apply, archClosedFormOffset_apply]; ring
/-- End-to-end assembly from the differentiated Mellin cosine symbol at `s = 2` to
`archClosedFormEig q a k`. -/
theorem mul_sq_deriv_mellinCosineIntegral_sub_two_mul_archLinearCoeff (q : ℝ) {a : ℝ}
    (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    dirichletQuantizationFreq a k ^ 2 *
        ((Real.log (dirichletQuantizationFreq a k) + Real.eulerMascheroniConstant - 1) /
          dirichletQuantizationFreq a k ^ 2) - 2 * archLinearCoeff q =
      archClosedFormEig q a k := by
  rw [mul_sq_deriv_mellinCosineIntegral_two (dirichletQuantizationFreq_pos ha hk),
    archSymbol_sub_two_mul_archLinearCoeff q ha hk]
/-- Conductor-only offset independence: `[γ - 1 + log(π/2)] - 2 c₁(ν, q) = B₀(q)`. -/
theorem archHeadConst_sub_two_mul_archLinearCoeffFromHead (ν q : ℝ) :
    (Real.eulerMascheroniConstant - 1 + Real.log (Real.pi / 2)) -
        2 * archLinearCoeffFromHead ν q = archClosedFormOffset q := by
  rw [archLinearCoeffFromHead_eq, archLinearCoeff_apply, archClosedFormOffset_apply,
    Real.log_div Real.pi_ne_zero two_ne_zero, Real.log_mul two_ne_zero Real.pi_ne_zero]; ring
/-- Closed-form Suzuki-normalized eigenvalue `μ_k = log(k - 1/2) + γ + log(π/2) + log q`. -/
noncomputable def suzukiClosedFormMu (q : ℝ) (k : ℕ) : ℝ :=
  Real.log ((k : ℝ) - 1 / 2) + Real.eulerMascheroniConstant + Real.log (Real.pi / 2) + Real.log q
/-- Definitional unfolding of `suzukiClosedFormMu`. -/
theorem suzukiClosedFormMu_def (q : ℝ) (k : ℕ) : suzukiClosedFormMu q k =
    Real.log ((k : ℝ) - 1 / 2) + Real.eulerMascheroniConstant +
      Real.log (Real.pi / 2) + Real.log q := by rfl
/-- Pointwise evaluation of `suzukiClosedFormMu`. -/
@[simp, grind =] theorem suzukiClosedFormMu_apply (q : ℝ) (k : ℕ) : suzukiClosedFormMu q k =
    Real.log ((k : ℝ) - 1 / 2) + Real.eulerMascheroniConstant +
      Real.log (Real.pi / 2) + Real.log q := by rfl
/-- Equivalence between the closed-form eigenvalue and Suzuki's normalized form. -/
theorem suzukiNormalizedEig_archClosedForm (q : ℝ) (k : ℕ) :
    suzukiNormalizedEig (Real.log ((k : ℝ) - 1 / 2) + archClosedFormOffset q) =
      suzukiClosedFormMu q k := by
  rw [suzukiNormalizedEig_def, archClosedFormOffset_apply, suzukiClosedFormMu_apply,
    Real.log_mul two_ne_zero Real.pi_ne_zero, Real.log_div Real.pi_ne_zero two_ne_zero]; ring
/-- Weyl spectral counting function `N(μ) = (2 / (π e^γ)) e^μ - 1/2`. -/
noncomputable def weylCounting (μ : ℝ) : ℝ :=
  (2 / (Real.pi * Real.exp Real.eulerMascheroniConstant)) * Real.exp μ - 1 / 2
/-- Definitional unfolding of `weylCounting`. -/
theorem weylCounting_def (μ : ℝ) : weylCounting μ =
    (2 / (Real.pi * Real.exp Real.eulerMascheroniConstant)) * Real.exp μ - 1 / 2 := by rfl
/-- Pointwise evaluation of `weylCounting`. -/
@[simp, grind =] theorem weylCounting_apply (μ : ℝ) : weylCounting μ =
    (2 / (Real.pi * Real.exp Real.eulerMascheroniConstant)) * Real.exp μ - 1 / 2 := by rfl
/-- Exact Weyl inversion on `suzukiClosedFormMu q k` (`0 < q`, `1 ≤ k`; `k - 1` at `q = 1`). -/
theorem weylCounting_suzukiClosedFormMu {q : ℝ} (hq : 0 < q) {k : ℕ} (hk : 1 ≤ k) :
    weylCounting (suzukiClosedFormMu q k) = q * ((k : ℝ) - 1 / 2) - 1 / 2 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [weylCounting_apply, suzukiClosedFormMu_apply, Real.exp_add, Real.exp_add, Real.exp_add,
    Real.exp_log (by linarith), Real.exp_log (half_pos Real.pi_pos), Real.exp_log hq]
  field_simp [Real.pi_ne_zero, (Real.exp_pos _).ne']
/-- Special value `ψ(2) = 1 - γ` of the real digamma function. -/
theorem digamma_two : Real.digamma 2 = 1 - Real.eulerMascheroniConstant := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.digamma_apply_add_one fun m _ ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m], Real.digamma_one, div_one]; ring
/-- Consistency at `k = 1, q = 1`: `log(1/a) + μ₁ - log(2π) + ψ(2) - 1 = log(1/a) - 3 log 2`. -/
theorem suzukiClosedFormMu_one_cancel (a : ℝ) :
    Real.log (1 / a) + suzukiClosedFormMu 1 1 + (-Real.log (2 * Real.pi) + Real.digamma 2 - 1) =
        archClosedFormEig 1 a 1 ∧
      archClosedFormEig 1 a 1 = Real.log (1 / a) - 3 * Real.log 2 :=
  ⟨by rw [digamma_two, ← suzukiNormalizedEig_archClosedForm 1 1, suzukiNormalizedEig_def,
      archClosedFormEig_apply, Nat.cast_one]; ring,
    by rw [archClosedFormEig_apply, archClosedFormOffset_values.1, Nat.cast_one,
      show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring⟩

/-! ### Selberg-Class Degree as Spectral Logarithmic Slope -/

/-- For `F : SelbergClass.SelbergLFunction` with `∀ j, F.gammaScale j = 1/2`,
`F.degree = (F.numGamma : ℝ)`. -/
theorem selbergLFunction_degree_eq_numGamma {F : SelbergClass.SelbergLFunction}
    (hscale : ∀ j, F.gammaScale j = 1 / 2) : F.degree = (F.numGamma : ℝ) := by
  rw [SelbergClass.SelbergLFunction.degree_def]; simp [hscale]; ring
/-- Degree-`d` summed Archimedean screw kernel for shifts `ν : Fin d → ℝ` and conductor `q`. -/
noncomputable def selbergArchScrewSum {d : ℕ} (ν : Fin d → ℝ) (q t : ℝ) : ℝ :=
  ∑ j : Fin d, archScrewKernel (ν j) 1 t - (Real.log q / 2) * |t|
/-- Definitional unfolding of `selbergArchScrewSum`. -/
theorem selbergArchScrewSum_def {d : ℕ} (ν : Fin d → ℝ) (q t : ℝ) : selbergArchScrewSum ν q t =
    ∑ j : Fin d, archScrewKernel (ν j) 1 t - (Real.log q / 2) * |t| := by rfl
/-- Pointwise evaluation of `selbergArchScrewSum`. -/
@[simp, grind =] theorem selbergArchScrewSum_apply {d : ℕ} (ν : Fin d → ℝ) (q t : ℝ) :
    selbergArchScrewSum ν q t =
      ∑ j : Fin d, archScrewKernel (ν j) 1 t - (Real.log q / 2) * |t| := by rfl
/-- Degree-`d` linear coefficient `(d (γ + log(2π) - 1) - log q) / 2`. -/
noncomputable def selbergLinearCoeff (d : ℕ) (q : ℝ) : ℝ :=
  ((d : ℝ) * (Real.eulerMascheroniConstant + Real.log (2 * Real.pi) - 1) - Real.log q) / 2
/-- Definitional unfolding of `selbergLinearCoeff`. -/
theorem selbergLinearCoeff_def (d : ℕ) (q : ℝ) : selbergLinearCoeff d q =
    ((d : ℝ) * (Real.eulerMascheroniConstant + Real.log (2 * Real.pi) - 1) -
      Real.log q) / 2 := by rfl
/-- Pointwise evaluation of `selbergLinearCoeff`. -/
@[simp, grind =] theorem selbergLinearCoeff_apply (d : ℕ) (q : ℝ) : selbergLinearCoeff d q =
    ((d : ℝ) * (Real.eulerMascheroniConstant + Real.log (2 * Real.pi) - 1) -
      Real.log q) / 2 := by rfl
private lemma isBigO_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {g : ℝ → ℝ}
    {l : Filter ℝ} (hf : ∀ i ∈ s, (f i) =O[l] g) : (fun t ↦ ∑ i ∈ s, f i t) =O[l] g := by
  classical
  revert hf; refine Finset.induction_on s (fun _ ↦ by simpa using isBigO_zero g l)
    fun i s hi ih h ↦ ?_
  simp_rw [Finset.sum_insert hi]
  exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
/-- Degree-`d` small-`t` screw expansion: head `(d / 2) t log t`, `selbergLinearCoeff d q * t`,
and quadratic term `(∑ (1 - 2 ν j) / 4) t²` up to `O(t³)`. -/
theorem isBigO_selbergArchScrewSum_small_t {d : ℕ} (ν : Fin d → ℝ) (hν : ∀ j, 0 < ν j) (q : ℝ) :
    (fun t : ℝ ↦ selbergArchScrewSum ν q t -
      (((d : ℝ) / 2) * t * Real.log t + selbergLinearCoeff d q * t +
        ((∑ j : Fin d, (1 - 2 * ν j)) / 4) * t ^ 2)) =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ 3) := by
  refine (isBigO_finset_sum (Finset.univ : Finset (Fin d))
    (f := fun j t ↦ archScrewKernel (ν j) 1 t - ((1 / 2 : ℝ) * t * Real.log t +
      ((Real.eulerMascheroniConstant + Real.log (2 * Real.pi) - 1 - Real.log 1) / 2) * t +
      ((1 - 2 * ν j) / 4) * t ^ 2))
    fun j _ ↦ isBigO_archScrewKernel_small_t (hν j) zero_lt_one).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, nsmul_eq_mul, ← Finset.sum_mul,
    ← Finset.sum_div, selbergArchScrewSum_apply, selbergLinearCoeff_apply, abs_of_pos ht,
    Real.log_one, sub_zero]; ring
/-- Degree-`d` Archimedean pseudodifferential symbol `σ_d(ξ) = d * archSymbol ξ`. -/
noncomputable def selbergDegreeSymbol (d ξ : ℝ) : ℝ := d * archSymbol ξ
/-- Definitional unfolding of `selbergDegreeSymbol`. -/
theorem selbergDegreeSymbol_def (d ξ : ℝ) : selbergDegreeSymbol d ξ = d * archSymbol ξ := by rfl
/-- Pointwise evaluation of `selbergDegreeSymbol`. -/
@[simp, grind =] theorem selbergDegreeSymbol_apply (d ξ : ℝ) :
    selbergDegreeSymbol d ξ = d * archSymbol ξ := by rfl
/-- Degree-`d` closed-form logarithmic spectral ladder `d * log ξ + C`. -/
noncomputable def selbergArchClosedFormLadder (d C ξ : ℝ) : ℝ := d * Real.log ξ + C
/-- Definitional unfolding of `selbergArchClosedFormLadder`. -/
theorem selbergArchClosedFormLadder_def (d C ξ : ℝ) :
    selbergArchClosedFormLadder d C ξ = d * Real.log ξ + C := by rfl
/-- Pointwise evaluation of `selbergArchClosedFormLadder`. -/
@[simp, grind =] theorem selbergArchClosedFormLadder_apply (d C ξ : ℝ) :
    selbergArchClosedFormLadder d C ξ = d * Real.log ξ + C := by rfl
/-- Degree-`d` spectral assembly at `ξ_k = dirichletQuantizationFreq a k`. -/
theorem selbergDegreeSymbol_sub_two_mul_selbergLinearCoeff (d : ℕ) (q : ℝ) {a : ℝ} (ha : 0 < a)
    {k : ℕ} (hk : 1 ≤ k) :
    selbergDegreeSymbol (d : ℝ) (dirichletQuantizationFreq a k) - 2 * selbergLinearCoeff d q =
      selbergArchClosedFormLadder (d : ℝ)
        ((d : ℝ) * Real.log (1 / a) + (Real.log q - 2 * (d : ℝ) * Real.log 2))
        ((k : ℝ) - 1 / 2) := by
  rw [show selbergDegreeSymbol (d : ℝ) (dirichletQuantizationFreq a k) -
      2 * selbergLinearCoeff d q = (d : ℝ) *
        (archSymbol (dirichletQuantizationFreq a k) - 2 * archLinearCoeff 1) + Real.log q by
      rw [selbergDegreeSymbol_apply, selbergLinearCoeff_apply, archLinearCoeff_apply,
        Real.log_one, sub_zero]; ring,
    archSymbol_sub_two_mul_archLinearCoeff 1 ha hk, archClosedFormEig_apply,
    archClosedFormOffset_values.1, selbergArchClosedFormLadder_apply]; ring
/-- Selberg degree as spectral log-slope: for `1 ≤ k₁ < k₂`, the finite-difference logarithmic
slope of `selbergArchClosedFormLadder d C` is `d`. -/
theorem selbergArchClosedFormLadder_slope (d C : ℝ) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ < k₂) :
    (selbergArchClosedFormLadder d C ((k₂ : ℝ) - 1 / 2) -
        selbergArchClosedFormLadder d C ((k₁ : ℝ) - 1 / 2)) /
      (Real.log ((k₂ : ℝ) - 1 / 2) - Real.log ((k₁ : ℝ) - 1 / 2)) = d := by
  have hk₁' : (1 : ℝ) ≤ k₁ := by exact_mod_cast hk₁
  have hne : Real.log ((k₂ : ℝ) - 1 / 2) - Real.log ((k₁ : ℝ) - 1 / 2) ≠ 0 := sub_ne_zero.mpr
    (Real.log_lt_log (by linarith) (sub_lt_sub_right (Nat.cast_lt.mpr hk) _)).ne'
  rw [selbergArchClosedFormLadder_apply, selbergArchClosedFormLadder_apply, show d * Real.log
      ((k₂ : ℝ) - 1 / 2) + C - (d * Real.log ((k₁ : ℝ) - 1 / 2) + C) = d *
      (Real.log ((k₂ : ℝ) - 1 / 2) - Real.log ((k₁ : ℝ) - 1 / 2)) by ring,
    mul_div_cancel_right₀ _ hne]
private lemma selbergArchScrewSum_congr_head {d : ℕ} (ν : Fin d → ℝ) (q hd c₂ : ℝ)
    (hν : ∀ j, 0 < ν j) (hhd : (d : ℝ) / 2 = hd) (hc₂ : (∑ j : Fin d, (1 - 2 * ν j)) / 4 = c₂) :
    (fun t : ℝ ↦ selbergArchScrewSum ν q t - (hd * t * Real.log t + selbergLinearCoeff d q * t +
      c₂ * t ^ 2)) =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ 3) := by
  rw [← hhd, ← hc₂]; exact isBigO_selbergArchScrewSum_small_t ν hν q
/-- Concrete small-`t` heads across degrees `1`–`4` (`riemannZeta` shift `1/4`, odd Dirichlet
shift `3/4`, cusp-form `(3, 7/2)`, sym degree-2 `(1/4, 3/4)`, and degrees `3`, `4`). -/
theorem isBigO_selbergArchScrewSum_families (q : ℝ) :
    SelbergClass.SelbergLFunction.riemannZeta.degree = 1 ∧
      (fun t : ℝ ↦ selbergArchScrewSum ![1 / 4] q t - ((1 / 2 : ℝ) * t * Real.log t +
        selbergLinearCoeff 1 q * t + (1 / 8 : ℝ) * t ^ 2)) =O[𝓝[>] 0] (fun t ↦ t ^ 3) ∧
      (fun t : ℝ ↦ selbergArchScrewSum ![3 / 4] q t - ((1 / 2 : ℝ) * t * Real.log t +
        selbergLinearCoeff 1 q * t + (-(1 / 8 : ℝ)) * t ^ 2)) =O[𝓝[>] 0] (fun t ↦ t ^ 3) ∧
      (fun t : ℝ ↦ selbergArchScrewSum ![3, 7 / 2] q t - (t * Real.log t +
        selbergLinearCoeff 2 q * t + (-(11 / 4 : ℝ)) * t ^ 2)) =O[𝓝[>] 0] (fun t ↦ t ^ 3) ∧
      (fun t : ℝ ↦ selbergArchScrewSum ![1 / 4, 3 / 4] q t - (t * Real.log t +
        selbergLinearCoeff 2 q * t + 0 * t ^ 2)) =O[𝓝[>] 0] (fun t ↦ t ^ 3) ∧
      (fun t : ℝ ↦ selbergArchScrewSum ![1 / 4, 3 / 4, 5 / 4] q t -
        ((3 / 2 : ℝ) * t * Real.log t + selbergLinearCoeff 3 q * t +
          (-(3 / 8 : ℝ)) * t ^ 2)) =O[𝓝[>] 0] (fun t ↦ t ^ 3) ∧
      (fun t : ℝ ↦ selbergArchScrewSum ![1 / 4, 3 / 4, 5 / 4, 7 / 4] q t -
        (2 * t * Real.log t + selbergLinearCoeff 4 q * t + (-1 : ℝ) * t ^ 2)) =O[𝓝[>] 0]
        (fun t ↦ t ^ 3) :=
  ⟨SelbergClass.SelbergLFunction.riemannZeta_degree,
    selbergArchScrewSum_congr_head ![1 / 4] q (1 / 2) (1 / 8)
      (fun j ↦ by fin_cases j; norm_num) (by norm_num) (by norm_num [Fin.sum_univ_one]),
    selbergArchScrewSum_congr_head ![3 / 4] q (1 / 2) (-(1 / 8))
      (fun j ↦ by fin_cases j; norm_num) (by norm_num) (by norm_num [Fin.sum_univ_one]),
    (by
      simpa only [one_mul] using selbergArchScrewSum_congr_head ![3, 7 / 2] q 1 (-(11 / 4))
        (fun j ↦ by fin_cases j <;> norm_num) (by norm_num) (by norm_num [Fin.sum_univ_two])),
    (by
      simpa only [one_mul] using selbergArchScrewSum_congr_head ![1 / 4, 3 / 4] q 1 0
        (fun j ↦ by fin_cases j <;> norm_num) (by norm_num) (by norm_num [Fin.sum_univ_two])),
    selbergArchScrewSum_congr_head ![1 / 4, 3 / 4, 5 / 4] q (3 / 2) (-(3 / 8))
      (fun j ↦ by fin_cases j <;> norm_num) (by norm_num) (by norm_num [Fin.sum_univ_three]),
    selbergArchScrewSum_congr_head ![1 / 4, 3 / 4, 5 / 4, 7 / 4] q 2 (-1)
      (fun j ↦ by fin_cases j <;> norm_num) (by norm_num) (by norm_num [Fin.sum_univ_four])⟩

/-! ### Unfolded Picket-Fence Spacings and Vanishing Variance -/

/-- Exponentially unfolded closed-form level `exp(λ_k(a) - (log(1/a) + B₀(q)))`. -/
noncomputable def unfoldedArchLevel (q a : ℝ) (k : ℕ) : ℝ :=
  Real.exp (archClosedFormEig q a k - (Real.log (1 / a) + archClosedFormOffset q))
/-- Definitional unfolding of `unfoldedArchLevel`. -/
theorem unfoldedArchLevel_def (q a : ℝ) (k : ℕ) : unfoldedArchLevel q a k =
    Real.exp (archClosedFormEig q a k - (Real.log (1 / a) + archClosedFormOffset q)) := by rfl
/-- Pointwise evaluation of `unfoldedArchLevel`. -/
@[simp, grind =] theorem unfoldedArchLevel_apply (q a : ℝ) (k : ℕ) : unfoldedArchLevel q a k =
    Real.exp (archClosedFormEig q a k - (Real.log (1 / a) + archClosedFormOffset q)) := by rfl
/-- Exact evaluation `unfoldedArchLevel q a k = k - 1 / 2` for `1 ≤ k`. -/
theorem unfoldedArchLevel_eq (q a : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    unfoldedArchLevel q a k = (k : ℝ) - 1 / 2 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [unfoldedArchLevel_apply, archClosedFormEig_apply,
    show Real.log (1 / a) + Real.log ((k : ℝ) - 1 / 2) + archClosedFormOffset q -
        (Real.log (1 / a) + archClosedFormOffset q) = Real.log ((k : ℝ) - 1 / 2) by ring,
    Real.exp_log (by linarith)]
/-- Deterministic picket-fence spacing: unit spacing `1` for all `1 ≤ k`. -/
theorem unfoldedArchLevel_succ_sub (q a : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    unfoldedArchLevel q a (k + 1) - unfoldedArchLevel q a k = 1 := by
  rw [unfoldedArchLevel_eq q a (by omega), unfoldedArchLevel_eq q a hk]; push_cast; ring
/-- Local-density normalized raw log-spacing `k * (λ_{k+1}(a) - λ_k(a))`. -/
noncomputable def localArchSpacing (q a : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * (archClosedFormEig q a (k + 1) - archClosedFormEig q a k)
/-- Definitional unfolding of `localArchSpacing`. -/
theorem localArchSpacing_def (q a : ℝ) (k : ℕ) : localArchSpacing q a k =
    (k : ℝ) * (archClosedFormEig q a (k + 1) - archClosedFormEig q a k) := by rfl
/-- Pointwise evaluation of `localArchSpacing`. -/
@[simp, grind =] theorem localArchSpacing_apply (q a : ℝ) (k : ℕ) : localArchSpacing q a k =
    (k : ℝ) * (archClosedFormEig q a (k + 1) - archClosedFormEig q a k) := by rfl
/-- Logarithmic-increment form of `localArchSpacing` for `1 ≤ k`. -/
theorem localArchSpacing_eq (q a : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    localArchSpacing q a k = (k : ℝ) * Real.log (1 + 1 / ((k : ℝ) - 1 / 2)) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkm : 0 < (k : ℝ) - 1 / 2 := by linarith
  have hk1 : 0 < (k + 1 : ℕ) - (1 / 2 : ℝ) := by push_cast; linarith
  rw [localArchSpacing_apply, archClosedFormEig_apply, archClosedFormEig_apply,
    show Real.log (1 / a) + Real.log (((k + 1 : ℕ) : ℝ) - 1 / 2) + archClosedFormOffset q -
        (Real.log (1 / a) + Real.log ((k : ℝ) - 1 / 2) + archClosedFormOffset q) =
      Real.log (((k + 1 : ℕ) : ℝ) - 1 / 2) - Real.log ((k : ℝ) - 1 / 2) by ring,
    ← Real.log_div hk1.ne' hkm.ne', show (((k + 1 : ℕ) : ℝ) - 1 / 2) / ((k : ℝ) - 1 / 2) =
      1 + 1 / ((k : ℝ) - 1 / 2) by rw [eq_comm, add_comm, div_add_one hkm.ne']; push_cast; ring]
/-- Convergence of local unfolded spacings: `localArchSpacing q a k → 1`. -/
theorem tendsto_localArchSpacing (q a : ℝ) :
    Filter.Tendsto (localArchSpacing q a) Filter.atTop (𝓝 1) := by
  have ht : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) - 1 / 2)) Filter.atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop
      (R := ℝ)).atTop_add (tendsto_const_nhds (x := -(1 / 2 : ℝ))))).congr fun _ ↦ by
        simp [one_div, sub_eq_add_neg],
      Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ one_div_ne_zero (by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith)⟩⟩
  have hlog : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) - 1 / 2) *
      Real.log (1 + 1 / ((k : ℝ) - 1 / 2))) Filter.atTop (𝓝 1) :=
    ((by simpa only [smul_eq_mul, Real.log_one, sub_zero, inv_one] using
      (Real.hasDerivAt_log one_ne_zero).tendsto_slope_zero :
        Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (1 + t)) (𝓝[≠] 0) (𝓝 1)).comp ht).congr'
      (Eventually.of_forall fun _ ↦ by simp only [Function.comp_apply, one_div, inv_inv])
  have hinv : Filter.Tendsto (fun k : ℕ ↦ 1 - (1 / 2 : ℝ) * (k : ℝ)⁻¹) Filter.atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.mul (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop)
  have hratio : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) - 1 / 2)) Filter.atTop (𝓝 1) :=
    (by simpa only [Pi.div_def, div_one] using
      (tendsto_const_nhds (x := (1 : ℝ))).div hinv one_ne_zero : Filter.Tendsto
        (fun k : ℕ ↦ (1 : ℝ) / (1 - (1 / 2 : ℝ) * (k : ℝ)⁻¹)) Filter.atTop (𝓝 1)).congr'
      (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ by
        have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        rw [show 1 - (1 / 2 : ℝ) * (k : ℝ)⁻¹ = ((k : ℝ) - 1 / 2) / k by field_simp [hk'.ne'],
          one_div_div]⟩)
  have hprod : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) / ((k : ℝ) - 1 / 2)) *
      (((k : ℝ) - 1 / 2) * Real.log (1 + 1 / ((k : ℝ) - 1 / 2)))) Filter.atTop (𝓝 1) := by
    simpa only [mul_one] using hratio.mul hlog
  refine hprod.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [localArchSpacing_eq q a hk, ← mul_assoc, div_mul_cancel₀ _ (by linarith)]
/-- Empirical mean of spacings `(∑_{k=1}^M s(k)) / M`. -/
noncomputable def empiricalSpacingMean (s : ℕ → ℝ) (M : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 M, s k) / (M : ℝ)
/-- Definitional unfolding of `empiricalSpacingMean`. -/
theorem empiricalSpacingMean_def (s : ℕ → ℝ) (M : ℕ) :
    empiricalSpacingMean s M = (∑ k ∈ Finset.Icc 1 M, s k) / (M : ℝ) := by rfl
/-- Pointwise evaluation of `empiricalSpacingMean`. -/
@[simp, grind =] theorem empiricalSpacingMean_apply (s : ℕ → ℝ) (M : ℕ) :
    empiricalSpacingMean s M = (∑ k ∈ Finset.Icc 1 M, s k) / (M : ℝ) := by rfl
/-- Empirical spacing variance `(∑_{k=1}^M (s(k) - mean)²) / M`. -/
noncomputable def empiricalSpacingVar (s : ℕ → ℝ) (M : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 M, (s k - empiricalSpacingMean s M) ^ 2) / (M : ℝ)
/-- Definitional unfolding of `empiricalSpacingVar`. -/
theorem empiricalSpacingVar_def (s : ℕ → ℝ) (M : ℕ) : empiricalSpacingVar s M =
    (∑ k ∈ Finset.Icc 1 M, (s k - empiricalSpacingMean s M) ^ 2) / (M : ℝ) := by rfl
/-- Pointwise evaluation of `empiricalSpacingVar`. -/
@[simp, grind =] theorem empiricalSpacingVar_apply (s : ℕ → ℝ) (M : ℕ) : empiricalSpacingVar s M =
    (∑ k ∈ Finset.Icc 1 M, (s k - empiricalSpacingMean s M) ^ 2) / (M : ℝ) := by rfl
/-- The exponentially unfolded picket-fence spacings have empirical mean `1` for `M ≥ 1`. -/
theorem empiricalSpacingMean_unfolded_eq_one (q a : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    empiricalSpacingMean (fun k ↦ unfoldedArchLevel q a (k + 1) - unfoldedArchLevel q a k) M =
      1 := by
  rw [empiricalSpacingMean_apply, Finset.sum_congr rfl fun k hk ↦ unfoldedArchLevel_succ_sub q a
      (Finset.mem_Icc.mp hk).1, Finset.sum_const, Nat.card_Icc, show M + 1 - 1 = M by omega,
    nsmul_eq_mul, mul_one, div_self (Nat.cast_ne_zero.mpr (by omega))]
/-- The exponentially unfolded picket-fence spacings have empirical variance `0` for `M ≥ 1`. -/
theorem empiricalSpacingVar_unfolded_eq_zero (q a : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    empiricalSpacingVar (fun k ↦ unfoldedArchLevel q a (k + 1) - unfoldedArchLevel q a k) M =
      0 := by
  rw [empiricalSpacingVar_apply, empiricalSpacingMean_unfolded_eq_one q a hM, Finset.sum_eq_zero
    fun k hk ↦ by rw [unfoldedArchLevel_succ_sub q a (Finset.mem_Icc.mp hk).1, sub_self,
      zero_pow two_ne_zero], zero_div]
private lemma tendsto_cesaro_Icc {f : ℕ → ℝ} {L : ℝ} (hf : Filter.Tendsto f Filter.atTop (𝓝 L)) :
    Filter.Tendsto (empiricalSpacingMean f) Filter.atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hf) (ε / 2) (half_pos hε)
  let C : ℝ := ∑ k ∈ Finset.Icc 1 K, |f k - L|
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (C + 1) / ε)
  refine ⟨max (K + 1) N, fun M hM ↦ ?_⟩
  have hMK : K + 1 ≤ M := (le_max_left _ _).trans hM
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have h1 : |∑ k ∈ Finset.Icc 1 M, (f k - L)| ≤ C + ∑ k ∈ Finset.Icc (K + 1) M, |f k - L| :=
    (Finset.abs_sum_le_sum_abs _ _).trans_eq (by rw [show Finset.Icc 1 M = Finset.Icc 1 K ∪
      Finset.Icc (K + 1) M by ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega)])
  have h2 : ∑ k ∈ Finset.Icc (K + 1) M, |f k - L| ≤ (M : ℝ) * (ε / 2) :=
    (Finset.sum_le_sum fun k hk ↦ le_of_lt (by
      simpa [Real.dist_eq] using hK k (by have := (Finset.mem_Icc.mp hk).1; omega))).trans (by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : M + 1 - (K + 1) ≤ M))
        (half_pos hε).le)
  have hNM : 2 * (C + 1) < (M : ℝ) * ε :=
    (div_lt_iff₀ hε).mp (hN.trans_le (by exact_mod_cast (le_max_right _ _).trans hM))
  rw [Real.dist_eq, show empiricalSpacingMean f M - L = (∑ k ∈ Finset.Icc 1 M, (f k - L)) / M by
      rw [empiricalSpacingMean_apply, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
        show M + 1 - 1 = M by omega, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hMpos.ne'],
    abs_div, abs_of_pos hMpos, div_lt_iff₀ hMpos]; linarith
/-- Empirical mean of local unfolded spacings equals `1` in the limit. -/
theorem tendsto_empiricalSpacingMean_localArchSpacing (q a : ℝ) :
    Filter.Tendsto (empiricalSpacingMean (localArchSpacing q a)) Filter.atTop (𝓝 1) :=
  tendsto_cesaro_Icc (tendsto_localArchSpacing q a)
/-- Vanishing empirical variance of local unfolded spacings as `M → ∞`. -/
theorem tendsto_empiricalSpacingVar_localArchSpacing (q a : ℝ) :
    Filter.Tendsto (empiricalSpacingVar (localArchSpacing q a)) Filter.atTop (𝓝 0) := by
  have hsub : Filter.Tendsto (fun M : ℕ ↦
      empiricalSpacingMean (fun k ↦ (localArchSpacing q a k - 1) ^ 2) M -
        (empiricalSpacingMean (localArchSpacing q a) M - 1) ^ 2) Filter.atTop (𝓝 0) := by
    simpa only [sub_zero, sub_self, zero_pow two_ne_zero] using
      (tendsto_cesaro_Icc (((tendsto_localArchSpacing q a).sub
        (tendsto_const_nhds (x := (1 : ℝ)))).pow 2)).sub
        (((tendsto_empiricalSpacingMean_localArchSpacing q a).sub
          (tendsto_const_nhds (x := (1 : ℝ)))).pow 2)
  refine hsub.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let s := localArchSpacing q a; let μ := empiricalSpacingMean s M
  have hid : (∑ k ∈ Finset.Icc 1 M, (s k - 1) ^ 2) =
      (∑ k ∈ Finset.Icc 1 M, (s k - μ) ^ 2) + (M : ℝ) * (μ - 1) ^ 2 := by
    rw [Finset.sum_congr rfl fun k _ ↦ show (s k - 1) ^ 2 = (s k - μ) ^ 2 +
        2 * (μ - 1) * (s k - μ) + (μ - 1) ^ 2 by ring, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Nat.card_Icc, show M + 1 - 1 = M by omega, nsmul_eq_mul,
      show μ = (∑ k ∈ Finset.Icc 1 M, s k) / M from rfl, mul_div_cancel₀ _ hMne, sub_self,
      mul_zero, add_zero, Finset.sum_const, Nat.card_Icc, show M + 1 - 1 = M by omega,
      nsmul_eq_mul]
  rw [empiricalSpacingVar_apply, empiricalSpacingMean_apply (fun k ↦ (s k - 1) ^ 2)]
  dsimp only [s, μ] at hid ⊢; rw [hid, add_div, mul_div_cancel_left₀ _ hMne, add_sub_cancel_right]

end Papers.arxiv_2607_24830
