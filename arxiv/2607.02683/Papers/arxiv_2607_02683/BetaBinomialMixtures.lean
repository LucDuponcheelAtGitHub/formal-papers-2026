module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonino Favano, Mohammadamin Baniasadi,
   Ian Zieder, Luca Barletta, Alex Dytso, "The Binomial Channel: On Capacity, Optimal Inputs,
   and Beta-Binomial Approximation", arXiv:2607.02683 (v2), https://arxiv.org/abs/2607.02683v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2607_02683.Defs

import PaperLib.Probability.Distributions.EquilibriumArcsine
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.Probability.Distributions.Beta.Basic
/-!
# Beta-Binomial Reference Laws, Orthogonal Polynomials, and Mixture Approximation Bounds

Beta/Beta-Binomial identities, Jeffreys-prior Fisher information, reference output ratio and tail
bounds (Proposition 2), shifted and discrete Chebyshev orthogonality (Section III-D), Parseval
$\chi^2$ identity (Proposition 4), mixture lower bounds (Theorem 1, Proposition 5), and support
inversion (Proposition 13) for `arXiv:2607.02683v2`, formalized under standard Lean axioms.
-/
public section
namespace Papers.arxiv_2607_02683
open Filter InformationTheory MeasureTheory Polynomial ProbabilityTheory Real Set
  TauCeti.Probability
open scoped Papers.arxiv_2607_02683 ENNReal NNReal Polynomial ProbabilityTheory Real
  RealInnerProductSpace Topology unitInterval
local notation "refIn" => refInputMeasure
local notation "refOut" => refOutputMeasure
local notation "binOut" => binomialOutput
local notation "Eucl" m => EuclideanSpace ℝ (Fin m)
private lemma int_cont {μ : Measure I} [IsFiniteMeasure μ] {f : I → ℝ} (hf : Continuous f) :
    Integrable f μ := hf.integrable_of_hasCompactSupport (.of_compactSpace _)
private lemma ae_le_refOut (n : ℕ) : ∀ᵐ y ∂refOut n, y ≤ n :=
  refOutputMeasure_def n ▸ ae_le_betaBinomialMeasure n (1 / 2) (1 / 2)
theorem betaBinomialMeasure_real_singleton_eq_gamma {n y : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hy : y ≤ n) : (betaBinomialMeasure n a b).real {y} = (n.choose y : ℝ) * (Gamma ((y : ℝ) + a) *
      Gamma (((n - y : ℕ) : ℝ) + b) * Gamma (a + b) / (Gamma ((n : ℝ) + a + b) * Gamma a *
        Gamma b)) := by
  rw [betaBinomialMeasure_real_singleton ha hb, ← Nat.cast_sub hy, beta, beta, add_comm a (y : ℝ),
    add_comm b (((n - y : ℕ) : ℝ)), show (y : ℝ) + a + (((n - y : ℕ) : ℝ) + b) = (n : ℝ) + a + b by
      rw [Nat.cast_sub hy]; ring]; field_simp [(Gamma_pos_of_pos ha).ne', (Gamma_pos_of_pos hb).ne',
    (Gamma_pos_of_pos (add_pos ha hb)).ne', (Gamma_pos_of_pos (by positivity : 0 <
      (n : ℝ) + a + b)).ne']
theorem betaPDFReal_one_half {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    betaPDFReal (1 / 2) (1 / 2) x = 1 / (π * √(x * (1 - x))) := by
  rw [betaPDFReal, ite_eq_left ⟨hx.1, hx.2⟩, show beta (1 / 2) (1 / 2) = π by
      norm_num [beta, Gamma_one_half_eq, mul_self_sqrt pi_pos.le],
    show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, rpow_neg hx.1.le, rpow_neg (sub_pos.mpr
      hx.2).le, ← sqrt_eq_rpow, ← sqrt_eq_rpow, mul_assoc (1 / π), ← mul_inv, ← sqrt_mul hx.1.le]
  field_simp [pi_ne_zero]
private lemma ascPoch_prod : ∀ (k : ℕ) (s : ℝ),
    (ascPochhammer ℝ k).eval s = ∏ i ∈ Finset.range k, (s + i)
  | 0, _ => by simp
  | k + 1, s => by rw [ascPochhammer_succ_eval, ascPoch_prod k s, Finset.prod_range_succ]
theorem integral_pow_binomialPosterior_refInputMeasure {n y : ℕ} (hy : y ≤ n) (k : ℕ) :
    ∫ x : unitInterval, (x : ℝ) ^ k ∂binomialPosterior n refInputMeasure y =
      (ascPochhammer ℝ k).eval ((y : ℝ) + 1 / 2) / (ascPochhammer ℝ k).eval ((n : ℝ) + 1) := by
  rw [binomialPosterior_refInputMeasure hy, integral_subtype_val_betaInputMeasure _ _ (· ^ k),
    integral_pow_betaMeasure_eq_prod (by positivity) (by positivity) k, ascPoch_prod, ascPoch_prod,
    ← Finset.prod_div_distrib]; refine Finset.prod_congr rfl fun _ _ ↦ by
      rw [Nat.cast_sub hy]; congr 1 <;> ring
private lemma sum_bin_descPoch (n j : ℕ) (x : ℝ) : (∑ y ∈ Finset.Iic n, (n.choose y : ℝ) * x ^ y *
    (1 - x) ^ (n - y) * (descPochhammer ℝ j).eval (y : ℝ)) = (n.descFactorial j : ℝ) * x ^ j := by
  rcases le_or_gt j n with hj | hj
  · rw [← Finset.sum_subset (s₁ := Finset.Ico j (n + 1)) (fun _ hy ↦ Finset.mem_Iic.mpr
        (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hy).2)) (fun y hy hny ↦ by
        rw [descPochhammer_eval_natCast_of_lt (by
          simp only [Finset.mem_Iic, Finset.mem_Ico, not_and, not_lt] at hy hny; omega), mul_zero]),
      Finset.sum_Ico_eq_sum_range, show n + 1 - j = n - j + 1 by omega]
    have hbin : (∑ i ∈ Finset.range (n - j + 1), ((n - j).choose i : ℝ) * x ^ i *
        (1 - x) ^ (n - j - i)) = 1 := (Finset.sum_congr rfl fun _ _ ↦ by ring).trans
      ((add_pow x (1 - x) (n - j)).symm.trans (by rw [add_sub_cancel, one_pow]))
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (by rw [← Finset.mul_sum, hbin, mul_one])
    have hc : (n.choose (j + i) : ℝ) * (j + i).descFactorial j =
        n.descFactorial j * (n - j).choose i :=
      mod_cast (mul_comm _ _).trans ((Nat.descFactorial_mul_choose (by omega) n).trans (by simp))
    rw [descPochhammer_eval_eq_descFactorial, show n - (j + i) = n - j - i by omega, pow_add]
    linear_combination (x ^ j * x ^ i * (1 - x) ^ (n - j - i)) * hc
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hj, Nat.cast_zero, zero_mul]; exact Finset.sum_eq_zero
      fun y hy ↦ by simp [descPochhammer_eval_natCast_of_lt ((Finset.mem_Iic.mp hy).trans_lt hj)]
/-- Fisher information $I(x)$ of the `n`-trial binomial family at parameter `x : ℝ`. -/
noncomputable def binomialFisherInfo (n : ℕ) (x : ℝ) : ℝ := ∑ y ∈ Finset.Iic n, (n.choose y : ℝ) *
  x ^ y * (1 - x) ^ (n - y) *
    (deriv (fun t ↦ log ((n.choose y : ℝ) * t ^ y * (1 - t) ^ (n - y))) x) ^ 2
theorem binomialFisherInfo_def (n : ℕ) (x : ℝ) : binomialFisherInfo n x = ∑ y ∈ Finset.Iic n,
    (n.choose y : ℝ) * x ^ y * (1 - x) ^ (n - y) * (deriv (fun t ↦ log ((n.choose y : ℝ) * t ^ y *
      (1 - t) ^ (n - y))) x) ^ 2 := by rfl
theorem binomialFisherInfo_eq {n : ℕ} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    binomialFisherInfo n x = (n : ℝ) / (x * (1 - x)) := by
  have hx0 : 0 < x := hx.1; have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  let b y (t : ℝ) : ℝ := (n.choose y : ℝ) * t ^ y * (1 - t) ^ (n - y)
  have hderiv y (hy : y ≤ n) : deriv (fun t ↦ log (b y t)) x = ((y : ℝ) - n * x) / (x * (1 - x)) :=
    by
    have hch : 0 < (n.choose y : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hy)
    let g (t : ℝ) : ℝ := log (n.choose y : ℝ) + y * log t + ↑(n - y) * log (1 - t)
    have heq : (fun t ↦ log (b y t)) =ᶠ[𝓝 x] g := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht; dsimp [b]; rw [log_mul (mul_pos hch
        (pow_pos ht.1 y)).ne' (pow_pos (sub_pos.mpr ht.2) _).ne', log_mul hch.ne'
        (pow_pos ht.1 y).ne', log_pow, log_pow]
    have hd : HasDerivAt g (0 + (y : ℝ) * x⁻¹ + ↑(n - y) * (-1 / (1 - x))) x :=
      ((hasDerivAt_const x _).add ((hasDerivAt_log hx0.ne').const_mul _)).add
        ((((hasDerivAt_id x).const_sub 1).log hx1.ne').const_mul _)
    rw [(hd.congr_of_eventuallyEq heq).deriv, Nat.cast_sub hy]; field_simp [hx0.ne', hx1.ne']; ring
  have h0 := sum_bin_descPoch n 0 x; have h1 := sum_bin_descPoch n 1 x
  have h2 := sum_bin_descPoch n 2 x; simp only [descPochhammer_zero, eval_one, mul_one,
    Nat.descFactorial_zero, Nat.cast_one, pow_zero] at h0; simp only [descPochhammer_one, eval_X,
    pow_one, Nat.descFactorial_one] at h1; rw [← descPochhammer_eval_eq_descFactorial ℝ n 2] at h2
  have hd2 (r : ℝ) : (descPochhammer ℝ 2).eval r = r * (r - 1) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, descPochhammer_succ_eval, descPochhammer_one, eval_X]; ring
  simp_rw [hd2] at h2; let S (q : ℕ → ℝ) := ∑ y ∈ Finset.Iic n, b y x * q y
  have hvar : S (fun y ↦ ((y : ℝ) - n * x) ^ 2) = n * x * (1 - x) :=
    (show _ = S (fun y ↦ y * (y - 1)) + (1 - 2 * n * x) * S (fun y ↦ y) + (n * x) ^ 2 *
        ∑ y ∈ Finset.Iic n, b y x by
      simp_rw [S, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring).trans (by dsimp [S, b]; rw [h2, h1, h0]; ring)
  rw [binomialFisherInfo_def]; change S (fun y ↦ (deriv (fun t ↦ log (b y t)) x) ^ 2) = _; exact
    (show _ = S (fun y ↦ ((y : ℝ) - n * x) ^ 2) / (x * (1 - x)) ^ 2 by
      dsimp [S]; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun y hy ↦ by
        rw [hderiv y (Finset.mem_Iic.mp hy), div_pow, mul_div_assoc]).trans
      (by rw [hvar]; field_simp [hx0.ne', hx1.ne'])
theorem betaPDFReal_one_half_eq_sqrt_binomialFisherInfo {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    betaPDFReal (1 / 2) (1 / 2) x = (π * √(n : ℝ))⁻¹ * √(binomialFisherInfo n x) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hx01 : 0 < x * (1 - x) :=
    mul_pos hx.1 (sub_pos.mpr hx.2)
  rw [betaPDFReal_one_half hx, binomialFisherInfo_eq hx, sqrt_div hn0.le]
  field_simp [pi_ne_zero, (sqrt_pos.mpr hn0).ne', (sqrt_pos.mpr hx01).ne']
private noncomputable def gHalf (m : ℕ) : ℝ := Gamma ((m : ℝ) + 1 / 2) / Gamma ((m : ℝ) + 1)
private lemma gHalf_pos (m : ℕ) : 0 < gHalf m :=
  div_pos (Gamma_pos_of_pos (by positivity)) (Gamma_pos_of_pos (by positivity))
private lemma gHalf_succ (m : ℕ) : gHalf (m + 1) = (((m : ℝ) + 1 / 2) / ((m : ℝ) + 1)) * gHalf m :=
  by rw [gHalf, gHalf, Nat.cast_add, Nat.cast_one, show (m : ℝ) + 1 + 1 / 2 = (m + 1 / 2) + 1 by
       ring, Gamma_add_one (by positivity), Gamma_add_one (by positivity), mul_div_mul_comm]
private lemma refOut_eq_gHalf {n y : ℕ} (hy : y ≤ n) :
    (refOut n).real {y} = π⁻¹ * (gHalf y * gHalf (n - y)) := by
  rw [refOutputMeasure_real_singleton hy, gHalf, gHalf]; ring
/-- **Proposition 2 (Ratio)**: consecutive mass ratio of `refOutputMeasure n` for `y < n`. -/
theorem refOutputMeasure_ratio {n y : ℕ} (hy : y < n) :
    (refOutputMeasure n).real {y + 1} / (refOutputMeasure n).real {y} =
      ((y : ℝ) + 1 / 2) / ((y : ℝ) + 1) * (((n - y : ℕ) : ℝ) / (((n - y : ℕ) : ℝ) - 1 / 2)) := by
  set m : ℕ := n - (y + 1); have hm : n - y = m + 1 := by omega
  rw [refOut_eq_gHalf (by omega), refOut_eq_gHalf hy.le, show n - (y + 1) = m from rfl, hm,
    gHalf_succ y, gHalf_succ m, Nat.cast_add, Nat.cast_one, show (m : ℝ) + 1 - 1 / 2 = m + 1 / 2 by
      ring]; field_simp [pi_ne_zero, (gHalf_pos y).ne', (gHalf_pos m).ne']
theorem refOutputMeasure_mid_le {n y : ℕ} (hy : y ≤ n) :
    (refOutputMeasure n).real {n / 2} ≤ (refOutputMeasure n).real {y} := by
  have hdown {k : ℕ} (hk : k < n / 2) : (refOut n).real {k + 1} ≤ (refOut n).real {k} := by
    have hkn := lt_of_lt_of_le hk (Nat.div_le_self n 2)
    have hnyk : (k : ℝ) + 1 ≤ ↑(n - k) := mod_cast (by omega : k + 1 ≤ n - k)
    have hpos : 0 < (refOut n).real {k} := ENNReal.toReal_pos
      ((refOutputMeasure_singleton_ne_zero_iff n k).mpr hkn.le) (measure_ne_top _ _)
    rw [← div_le_one hpos, refOutputMeasure_ratio hkn, div_mul_div_comm,
      div_le_one (mul_pos (by positivity) (by linarith))]; linarith
  have hle_half {m : ℕ} (hm : m ≤ n / 2) : (refOut n).real {n / 2} ≤ (refOut n).real {m} :=
    (Nat.le_induction (m := m) (motive := fun k _ ↦ k ≤ n / 2 → (refOut n).real {k} ≤
      (refOut n).real {m}) (fun _ ↦ le_rfl) (fun k _ ih hk ↦ (hdown (by omega)).trans
      (ih (by omega))) (n / 2) hm) le_rfl
  rcases le_or_gt y (n / 2) with hle | hgt; · exact hle_half hle
  rw [show (refOut n).real {y} = (refOut n).real {n - y} by
    rw [refOut_eq_gHalf hy, refOut_eq_gHalf (Nat.sub_le n y), Nat.sub_sub_self hy]; ring]
  exact hle_half (by omega)
private lemma mul_sq_gHalf : ∀ m : ℕ, ((m : ℝ) + 1 / 2) * (gHalf m) ^ 2 = π / (2 * Wallis.W m)
  | 0 => by rw [gHalf, Wallis.W]; simp only [Nat.cast_zero, zero_add, Gamma_one, div_one,
      Finset.range_zero, Finset.prod_empty, mul_one, Gamma_one_half_eq, sq_sqrt pi_pos.le]; ring
  | m + 1 => by
    rw [gHalf_succ, Wallis.W_succ, Nat.cast_add, Nat.cast_one]; exact (show _ = (((m : ℝ) + 3 / 2) *
      (m + 1 / 2) / (m + 1) ^ 2) * ((m + 1 / 2) * (gHalf m) ^ 2) by field_simp; ring).trans
      (by rw [mul_sq_gHalf m]; field_simp [(Wallis.W_pos m).ne'])
private lemma inv_sqrt_le_gHalf (m : ℕ) : 1 / √((m : ℝ) + 1 / 2) ≤ gHalf m := by
  have hm : 0 < (m : ℝ) + 1 / 2 := by positivity
  refine le_of_pow_le_pow_left₀ two_ne_zero (gHalf_pos m).le (by
    rw [div_pow, one_pow, sq_sqrt hm.le, div_le_iff₀ hm, mul_comm, mul_sq_gHalf,
      one_le_div (mul_pos two_pos (Wallis.W_pos m))]; linarith [Wallis.W_le m])
private lemma gHalf_le_inv_sqrt (m : ℕ) : gHalf m ≤ 1 / √((m : ℝ) + 1 / 4) := by
  let v (k : ℕ) : ℝ := ((k : ℝ) + 1 / 4) * (gHalf k) ^ 2
  have hv_mono : Monotone v := (strictMono_nat_of_lt_succ fun k ↦ by
    dsimp only [v]; rw [gHalf_succ, Nat.cast_add, Nat.cast_one]
    suffices (k : ℝ) + 1 / 4 < ((k : ℝ) + 5 / 4) * (((k : ℝ) + 1 / 2) / ((k : ℝ) + 1)) ^ 2 from
      (mul_lt_mul_of_pos_right this (sq_pos_of_pos (gHalf_pos k))).trans_eq (by ring)
    rw [div_pow, ← mul_div_assoc, lt_div_iff₀ (by positivity)]; nlinarith).monotone
  have hv_lim : Tendsto v atTop (𝓝 1) := by
    rw [show v = fun k : ℕ ↦ (1 - (1 / 4 : ℝ) / ((k : ℝ) + 1 / 2)) * (π / (2 * Wallis.W k)) by
      ext k; dsimp [v]; rw [← mul_sq_gHalf]; field_simp [show (k : ℝ) + 1 / 2 ≠ 0 by positivity]
      ring]
    (conv_rhs => rw [show (1 : ℝ) = (1 - 0) * (π / (2 * (π / 2))) by field_simp [pi_ne_zero]; ring])
    exact (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).mul (tendsto_const_nhds.div
      (tendsto_const_nhds.mul Wallis.tendsto_W_nhds_pi_div_two) (by positivity))
  have hm : 0 < (m : ℝ) + 1 / 4 := by positivity
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by
    rw [div_pow, one_pow, sq_sqrt hm.le, le_div_iff₀ hm, mul_comm]
    exact hv_mono.ge_of_tendsto hv_lim m)
theorem inv_pi_sqrt_half_le_refOutputMeasure {n y : ℕ} (hy : y ≤ n) : 1 /
    (π * √(((y : ℝ) + 1 / 2) * (((n - y : ℕ) : ℝ) + 1 / 2))) ≤ (refOutputMeasure n).real {y} := by
  rw [refOut_eq_gHalf hy, sqrt_mul (by positivity), one_div, mul_inv, mul_inv]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (one_div (√_) ▸ inv_sqrt_le_gHalf y)
    (one_div (√_) ▸ inv_sqrt_le_gHalf (n - y)) (by positivity) (gHalf_pos y).le) (by positivity)
theorem refOutputMeasure_le_inv_pi_sqrt_quarter {n y : ℕ} (hy : y ≤ n) :
    (refOutputMeasure n).real {y} ≤
      1 / (π * √(((y : ℝ) + 1 / 4) * (((n - y : ℕ) : ℝ) + 1 / 4))) := by
  rw [refOut_eq_gHalf hy, sqrt_mul (by positivity), one_div, mul_inv, mul_inv]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (one_div (√_) ▸ gHalf_le_inv_sqrt y)
    (one_div (√_) ▸ gHalf_le_inv_sqrt (n - y)) (gHalf_pos _).le (by positivity)) (by positivity)
theorem two_div_pi_mul_le_refOutputMeasure_mid (n : ℕ) :
    2 / (π * ((n : ℝ) + 2)) ≤ (refOutputMeasure n).real {n / 2} := by
  have hmid := Nat.div_le_self n 2; refine le_trans ?_ (inv_pi_sqrt_half_le_refOutputMeasure hmid)
  set a : ℝ := ((n / 2 : ℕ) : ℝ) + 1 / 2; set b : ℝ := ((n - n / 2 : ℕ) : ℝ) + 1 / 2
  have hab : a + b = (n : ℝ) + 1 := by dsimp [a, b]; rw [Nat.cast_sub hmid]; ring
  have : √(a * b) ≤ (n + 2) / 2 := sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (a - b)]⟩
  rw [div_le_div_iff₀ (mul_pos pi_pos (by positivity))
    (mul_pos pi_pos (sqrt_pos.mpr (mul_pos (by positivity) (by positivity))))]; nlinarith [pi_pos]
/-- Shifted Chebyshev polynomial of the first kind $\tilde{T}_k(x) = T_k(2x - 1)$. -/
noncomputable def shiftedChebyshev (k : ℕ) : ℝ[X] := (Chebyshev.T ℝ k).comp (2 * X - 1)
theorem shiftedChebyshev_def (k : ℕ) : shiftedChebyshev k = (Chebyshev.T ℝ k).comp (2 * X - 1) :=
  by rfl
local notation "sCheb" => shiftedChebyshev
theorem shiftedChebyshev_eval (k : ℕ) (x : ℝ) : (shiftedChebyshev k).eval x =
    (Chebyshev.T ℝ k).eval (2 * x - 1) := by simp [shiftedChebyshev_def]
@[simp] theorem shiftedChebyshev_zero : shiftedChebyshev 0 = 1 := by simp [shiftedChebyshev_def]
private lemma natDeg_twoX : (2 * X - 1 : ℝ[X]).natDegree = 1 := by
  rw [← C_ofNat, ← C_1]; exact natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
      rcases j with _ | _ | j <;> simp [coeff_one] at hj ⊢) (by simp [coeff_one])
@[simp] theorem shiftedChebyshev_natDegree (k : ℕ) : (shiftedChebyshev k).natDegree = k := by
  simp [shiftedChebyshev_def, natDegree_comp, Chebyshev.natDegree_T, natDeg_twoX]
private lemma sCheb_coeff_ne_zero (k : ℕ) : (sCheb k).coeff k ≠ 0 := by
  rw [show (sCheb k).coeff k = (sCheb k).leadingCoeff by
      rw [← coeff_natDegree, shiftedChebyshev_natDegree], shiftedChebyshev_def,
    leadingCoeff_comp (by rw [natDeg_twoX]; norm_num), Chebyshev.leadingCoeff_T,
    show (2 * X - 1 : ℝ[X]).leadingCoeff = 2 by
      rw [← coeff_natDegree, natDeg_twoX]; simp [coeff_one]]; positivity
theorem shiftedChebyshev_eval_cos {k : ℕ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (shiftedChebyshev k).eval x = cos ((k : ℝ) * arccos (2 * x - 1)) := by
  have h := Chebyshev.T_real_cos (θ := arccos (2 * x - 1)) (n := k); rw [shiftedChebyshev_eval]
  rwa [cos_arccos (by linarith [hx.1]) (by linarith [hx.2]), Int.cast_natCast] at h
theorem shiftedChebyshev_mul_shiftedChebyshev (i j : ℕ) : shiftedChebyshev i * shiftedChebyshev j =
    C (1 / 2) * (shiftedChebyshev (i + j) + shiftedChebyshev ((i : ℤ) - j).natAbs) := by
  have h0 := Chebyshev.T_mul_T ℝ i j; rw [← C_ofNat, ← Chebyshev.T_natAbs ℝ ((i : ℤ) - j),
    show ((i : ℤ) + (j : ℤ)) = ((i + j : ℕ) : ℤ) by push_cast; rfl] at h0
  have h := congrArg (fun p : ℝ[X] ↦ p.comp (2 * X - 1)) h0
  simp only [mul_comp, add_comp, C_comp, ← shiftedChebyshev_def] at h
  rw [← h, ← mul_assoc, ← mul_assoc, ← C_mul]; norm_num
theorem shiftedChebyshev_eval_mul (i j : ℕ) (x : ℝ) : (shiftedChebyshev i).eval x *
    (shiftedChebyshev j).eval x = (1 / 2 : ℝ) * ((shiftedChebyshev (i + j)).eval x +
      (shiftedChebyshev ((i : ℤ) - j).natAbs).eval x) := by
  simpa using congrArg (eval x) (shiftedChebyshev_mul_shiftedChebyshev i j)
/-- Orthogonality of `shiftedChebyshev` under the Jeffreys/arcsine prior `refInputMeasure`. -/
theorem integral_shiftedChebyshev_mul_refInputMeasure (k m : ℕ) : ∫ x : unitInterval,
    (shiftedChebyshev k).eval (x : ℝ) * (shiftedChebyshev m).eval (x : ℝ) ∂refInputMeasure =
      if k = m then (if k = 0 then 1 else 1 / 2) else 0 := by
  rw [refInputMeasure_def, integral_subtype_val_betaInputMeasure _ _ (fun t ↦
    (sCheb k).eval t * (sCheb m).eval t), ← arcsineMeasure_eq_betaMeasure]
  simp_rw [shiftedChebyshev_eval]
  rw [← integral_map (by fun_prop : Measurable (fun t : ℝ ↦ 2 * t - 1)).aemeasurable
      (by fun_prop : Continuous (fun u : ℝ ↦ (Chebyshev.T ℝ k).eval u *
        (Chebyshev.T ℝ m).eval u)).aestronglyMeasurable,
    ← equilibriumArcsineMeasure_eq_map_arcsineMeasure,
    integral_equilibriumArcsineMeasure_eq_inv_pi_mul,
    TauCeti.integral_eval_T_real_mul_eval_T_real_measureT_eq_ite]; by_cases hkm : k = m
  · subst hkm; rcases eq_or_ne k 0 with rfl | hk0
    · simp [TauCeti.chebyshevTNormSq_zero, pi_ne_zero]
    · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hk0,
        TauCeti.chebyshevTNormSq_of_ne_zero hk0]; field_simp [pi_ne_zero]
  · simp [hkm]
theorem integral_shiftedChebyshev_sq_refInputMeasure (k : ℕ) : ∫ x : unitInterval,
    ((shiftedChebyshev k).eval (x : ℝ)) ^ 2 ∂refInputMeasure = if k = 0 then 1 else 1 / 2 := by
  simpa [sq] using integral_shiftedChebyshev_mul_refInputMeasure k k
/-- Discrete polynomial $H_k(y) = \sum_{j = 0}^k a_j y^{\underline{j}} / n^{\underline{j}}$. -/
noncomputable def discreteChebyshev (n k : ℕ) : ℝ[X] := ∑ j ∈ Finset.range (k + 1),
  C ((shiftedChebyshev k).coeff j / (n.descFactorial j : ℝ)) * descPochhammer ℝ j
theorem discreteChebyshev_def (n k : ℕ) : discreteChebyshev n k = ∑ j ∈ Finset.range (k + 1),
    C ((shiftedChebyshev k).coeff j / (n.descFactorial j : ℝ)) * descPochhammer ℝ j := by rfl
local notation "dCheb" => discreteChebyshev
@[simp] theorem discreteChebyshev_zero (n : ℕ) : discreteChebyshev n 0 = 1 := by
  simp [discreteChebyshev_def]
theorem discreteChebyshev_natDegree_le (n k : ℕ) : (discreteChebyshev n k).natDegree ≤ k := by
  rw [discreteChebyshev_def]; refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦
    (natDegree_C_mul_le _ _).trans (by
      rw [descPochhammer_natDegree]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
private lemma dCheb_coeff_top (n k : ℕ) :
    (dCheb n k).coeff k = (sCheb k).coeff k / (n.descFactorial k : ℝ) := by
  have hc := (monic_descPochhammer ℝ k).coeff_natDegree; rw [descPochhammer_natDegree] at hc
  rw [discreteChebyshev_def, finsetSum_coeff, Finset.sum_eq_single k (fun j hj hjk ↦
    coeff_eq_zero_of_natDegree_lt ((natDegree_C_mul_le _ _).trans_lt (by
      rw [descPochhammer_natDegree]; have := Finset.mem_range.mp hj; omega)))
    (fun hk ↦ (hk (Finset.mem_range.mpr (Nat.lt_succ_self k))).elim), coeff_C_mul, hc, mul_one]
theorem integral_descPochhammer_binomialKernel (n j : ℕ) (x : unitInterval) :
    ∫ y, (descPochhammer ℝ j).eval (y : ℝ) ∂binomialKernel n x =
      (n.descFactorial j : ℝ) * (x : ℝ) ^ j := by
  rw [binomialKernel_apply, integral_binomial]; simpa [smul_eq_mul] using sum_bin_descPoch n j x
theorem integral_discreteChebyshev_binomialKernel {n k : ℕ} (hk : k ≤ n) (x : unitInterval) :
    ∫ y, (discreteChebyshev n k).eval (y : ℝ) ∂binomialKernel n x =
      (shiftedChebyshev k).eval (x : ℝ) := by
  simp_rw [discreteChebyshev_def, eval_finsetSum, eval_mul, eval_C]
  rw [integral_finsetSum _ fun _ _ ↦ by rw [binomialKernel_apply]; exact integrable_binomial _,
    eval_eq_sum_range' (by rw [shiftedChebyshev_natDegree]; exact Nat.lt_succ_self k)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_; have := Finset.mem_range.mp hj
  have hne : (n.descFactorial j : ℝ) ≠ 0 := mod_cast (Nat.descFactorial_pos.mpr (by omega)).ne'
  rw [integral_const_mul, integral_descPochhammer_binomialKernel, div_mul_eq_mul_div, mul_div_assoc,
    mul_div_cancel_left₀ _ hne]
private lemma int_binOut_eq (n : ℕ) (μ : Measure I) [IsFiniteMeasure μ] (f : ℕ → ℝ) :
    ∫ y, f y ∂binOut n μ = ∫ x, (∫ y, f y ∂binomialKernel n x) ∂μ := by
  rw [integral_binomialOutput]; simp_rw [smul_eq_mul, binomialOutput_real_singleton,
    ← integral_mul_const]; rw [← integral_finsetSum _ fun _ _ ↦ int_cont (by fun_prop)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [binomialKernel_apply, integral_binomial]; simp [smul_eq_mul])
private lemma int_refOut_post (n : ℕ) (f : ℕ → ℝ) {g : I → ℝ} (hg : Continuous g) :
    ∫ y, f y * (∫ x, g x ∂binomialPosterior n refIn y) ∂refOut n =
      ∫ x, (∫ y, f y ∂binomialKernel n x) * g x ∂refIn := by
  rw [← binomialOutput_refInputMeasure n, integral_binomialOutput]
  simp_rw [smul_eq_mul, binomialOutput_refInputMeasure]
  have hterm (y : ℕ) (hy : y ∈ Finset.Iic n) : (refOut n).real {y} * (f y * ∫ x, g x
      ∂binomialPosterior n refIn y) = ∫ x, (f y * (binomialKernel n x).real {y}) * g x ∂refIn := by
    have hy0 := (refOutputMeasure_singleton_ne_zero_iff n y).mpr (Finset.mem_Iic.mp hy)
    have hrne : (refOut n).real {y} ≠ 0 := (ENNReal.toReal_pos hy0 (measure_ne_top _ _)).ne'
    rw [integral_binomialPosterior refIn (by rwa [binomialOutput_refInputMeasure]) g,
      binomialOutput_refInputMeasure, ← mul_assoc, mul_comm ((refOut n).real {y}) (f y), mul_assoc,
      mul_inv_cancel_left₀ hrne, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  rw [Finset.sum_congr rfl hterm, ← integral_finsetSum _ fun y _ ↦ int_cont
    (by simp_rw [binomialKernel_real_singleton]; fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only; rw [← Finset.sum_mul,
    binomialKernel_apply, integral_binomial]; congr 1
  exact Finset.sum_congr rfl fun y _ ↦ by rw [smul_eq_mul, binomial_real_singleton]; ring
private lemma natDeg_sub_le {p P : ℝ[X]} {d : ℕ} (hp : p.natDegree ≤ d + 1)
    (hP : P.natDegree = d + 1) (hP0 : P.coeff (d + 1) ≠ 0) :
    (p - C (p.coeff (d + 1) / P.coeff (d + 1)) * P).natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]; intro j hj
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with rfl | hgt
  · rw [coeff_sub, coeff_C_mul, div_mul_cancel₀ _ hP0, sub_self]
  · rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (hp.trans_lt hgt),
      coeff_eq_zero_of_natDegree_lt ((natDegree_C_mul_le _ _).trans_lt (by rwa [hP])), sub_zero]
private lemma exists_poly_post (n : ℕ) : ∀ (d : ℕ) (R : ℝ[X]), R.natDegree ≤ d → ∃ q : ℝ[X],
    q.natDegree ≤ d ∧ q.coeff d = R.coeff d * (ascPochhammer ℝ d).eval ((n : ℝ) + 1) ∧
      ∀ y ≤ n, ∫ x, q.eval (x : ℝ) ∂binomialPosterior n refIn y = R.eval (y : ℝ)
  | 0, R, hR => ⟨C (R.coeff 0), (natDegree_C _).le, by simp, fun y _ ↦ by
      rw [eq_C_of_natDegree_le_zero hR]; simp⟩
  | d + 1, R, hR => by
    let P : ℝ[X] := (ascPochhammer ℝ (d + 1)).comp (X + C (1 / 2))
    have hP_deg : P.natDegree = d + 1 := by
      dsimp [P]; rw [natDegree_comp, ascPochhammer_natDegree, natDegree_X_add_C, mul_one]
    have hP_c : P.coeff (d + 1) = 1 :=
      hP_deg ▸ ((monic_ascPochhammer ℝ (d + 1)).comp_X_add_C (1 / 2)).coeff_natDegree
    let R' : ℝ[X] := R - C (R.coeff (d + 1) / P.coeff (d + 1)) * P
    obtain ⟨q₀, hq₀_deg, _, hq₀_int⟩ := exists_poly_post n d R'
      (natDeg_sub_le hR hP_deg (by rw [hP_c]; exact one_ne_zero))
    let c : ℝ := R.coeff (d + 1) * (ascPochhammer ℝ (d + 1)).eval ((n : ℝ) + 1)
    let q : ℝ[X] := C c * X ^ (d + 1) + q₀
    refine ⟨q, (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp))
      (hq₀_deg.trans (Nat.le_succ d))), by
        dsimp only [q]; rw [coeff_add, coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one,
          coeff_eq_zero_of_natDegree_lt (hq₀_deg.trans_lt (Nat.lt_succ_self d)), add_zero],
      fun y hy ↦ ?_⟩; simp_rw [q, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    rw [integral_add (int_cont (by fun_prop)) (int_cont (by fun_prop)), integral_const_mul,
      integral_pow_binomialPosterior_refInputMeasure hy, hq₀_int y hy]; dsimp [c, R', P]
    rw [hP_c, div_one]; simp only [eval_sub, eval_mul, eval_C, eval_comp, eval_add, eval_X]
    field_simp [(ascPochhammer_pos (d + 1) ((n : ℝ) + 1) (by positivity)).ne']; ring
private lemma int_sCheb_poly : ∀ (d : ℕ) {k : ℕ}, d ≤ k → ∀ (p : ℝ[X]), p.natDegree ≤ d →
    ∫ x, (sCheb k).eval (x : ℝ) * p.eval (x : ℝ) ∂refIn =
      (p.coeff k / (sCheb k).coeff k) * ∫ x, ((sCheb k).eval (x : ℝ)) ^ 2 ∂refIn
  | 0, k, _, p, hp => by
    rw [eq_C_of_natDegree_le_zero hp]; simp_rw [eval_C, mul_comm _ (p.coeff 0), integral_const_mul]
    rcases eq_or_ne k 0 with rfl | hk0; · simp
    simpa [hk0, coeff_C] using congrArg (p.coeff 0 * ·)
      (integral_shiftedChebyshev_mul_refInputMeasure k 0)
  | d + 1, k, hdk, p, hp => by
    let b := p.coeff (d + 1) / (sCheb (d + 1)).coeff (d + 1); let r := p - C b * sCheb (d + 1)
    have hr : r.natDegree ≤ d :=
      natDeg_sub_le hp (shiftedChebyshev_natDegree _) (sCheb_coeff_ne_zero _)
    have hs (x : I) : (sCheb k).eval (x : ℝ) * p.eval (x : ℝ) = b * ((sCheb k).eval (x : ℝ) *
      (sCheb (d + 1)).eval (x : ℝ)) + (sCheb k).eval (x : ℝ) * r.eval (x : ℝ) := by simp [r]; ring
    simp_rw [hs]; rw [integral_add (int_cont (by fun_prop)) (int_cont (by fun_prop)),
      integral_const_mul, int_sCheb_poly d (Nat.le_of_succ_le hdk) r hr]
    rcases eq_or_lt_of_le hdk with rfl | hlt
    · rw [coeff_eq_zero_of_natDegree_lt (hr.trans_lt (Nat.lt_succ_self d)), zero_div, zero_mul,
        add_zero]; simp_rw [← sq]; rfl
    · rw [integral_shiftedChebyshev_mul_refInputMeasure, ite_eq_right hlt.ne', mul_zero, zero_add,
        coeff_eq_zero_of_natDegree_lt (hr.trans_lt (Nat.lt_of_succ_lt hlt)),
        coeff_eq_zero_of_natDegree_lt (hp.trans_lt hlt)]
private lemma int_dCheb_poly {n k : ℕ} (hk : k ≤ n) {R : ℝ[X]} (hR : R.natDegree ≤ k) :
    ∫ y, (dCheb n k).eval (y : ℝ) * R.eval (y : ℝ) ∂refOut n = R.coeff k *
      ((ascPochhammer ℝ k).eval ((n : ℝ) + 1) / (sCheb k).coeff k) *
        ∫ x : I, ((sCheb k).eval (x : ℝ)) ^ 2 ∂refIn := by
  obtain ⟨q, hq_deg, hq_coeff, hq_post⟩ := exists_poly_post n k R hR
  have hae : (fun y : ℕ ↦ (dCheb n k).eval (y : ℝ) * R.eval (y : ℝ)) =ᵐ[refOut n]
      fun y ↦ (dCheb n k).eval (y : ℝ) * ∫ x, q.eval (x : ℝ) ∂binomialPosterior n refIn y := by
    filter_upwards [ae_le_refOut n] with y hy; rw [hq_post y hy]
  rw [integral_congr_ae hae, int_refOut_post n _ (by fun_prop)]
  simp_rw [integral_discreteChebyshev_binomialKernel hk]
  rw [int_sCheb_poly k le_rfl q hq_deg, hq_coeff, mul_div_assoc]
theorem integral_discreteChebyshev_mul_pow_refOutputMeasure {n k m : ℕ} (hmk : m < k) (hk : k ≤ n) :
    ∫ y, (discreteChebyshev n k).eval (y : ℝ) * (y : ℝ) ^ m ∂refOutputMeasure n = 0 := by
  simpa [hmk.ne'] using int_dCheb_poly hk (R := X ^ m) (by simp [hmk.le])
theorem integral_discreteChebyshev_mul_refOutputMeasure {n k m : ℕ} (hk : k ≤ n) (hm : m ≤ n)
    (hkm : k ≠ m) : ∫ y, (discreteChebyshev n k).eval (y : ℝ) *
      (discreteChebyshev n m).eval (y : ℝ) ∂refOutputMeasure n = 0 := by
  have hlt {a b : ℕ} (hab : b < a) (ha : a ≤ n) :
      ∫ y, (dCheb n a).eval (y : ℝ) * (dCheb n b).eval (y : ℝ) ∂refOut n = 0 := by
    have hd := discreteChebyshev_natDegree_le n b
    rw [int_dCheb_poly ha (hd.trans hab.le), coeff_eq_zero_of_natDegree_lt (hd.trans_lt hab)]; ring
  exact (lt_or_gt_of_ne hkm).elim (fun h ↦ by simpa only [mul_comm] using hlt h hm) (hlt · hk)
theorem integral_discreteChebyshev_sq_refOutputMeasure_eq_mul {n k : ℕ} (hk : k ≤ n) :
    ∫ y, ((discreteChebyshev n k).eval (y : ℝ)) ^ 2 ∂refOutputMeasure n =
      ((ascPochhammer ℝ k).eval ((n : ℝ) + 1) / (n.descFactorial k : ℝ)) *
        ∫ x : unitInterval, ((shiftedChebyshev k).eval (x : ℝ)) ^ 2 ∂refInputMeasure := by
  (conv_lhs => simp only [sq]); rw [int_dCheb_poly hk (discreteChebyshev_natDegree_le n k),
    dCheb_coeff_top]; congr 1; field_simp [sCheb_coeff_ne_zero k]
private lemma Icc_one_succ (m : ℕ) : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
  ext; simp; omega
private lemma ascPoch_div_prod {n : ℕ} : ∀ {k : ℕ}, k ≤ n →
    (ascPochhammer ℝ k).eval ((n : ℝ) + 1) / (n.descFactorial k : ℝ) =
      ∏ j ∈ Finset.Icc 1 k, (((n : ℝ) + j) / ((n : ℝ) - j + 1))
  | 0, _ => by simp
  | k + 1, hkn => by
    rw [ascPochhammer_succ_eval, Nat.descFactorial_succ, Nat.cast_mul, mul_comm ((n - k : ℕ) : ℝ),
      mul_div_mul_comm, ascPoch_div_prod (Nat.le_of_succ_le hkn), Icc_one_succ,
      Finset.prod_insert (by simp), mul_comm]; congr 1; rw [Nat.cast_sub (by omega : k ≤ n)]
    push_cast; congr 1 <;> ring
theorem integral_discreteChebyshev_sq_refOutputMeasure {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∫ y, ((discreteChebyshev n k).eval (y : ℝ)) ^ 2 ∂refOutputMeasure n =
      (1 / 2 : ℝ) * ∏ j ∈ Finset.Icc 1 k, (((n : ℝ) + j) / ((n : ℝ) - j + 1)) := by
  rw [integral_discreteChebyshev_sq_refOutputMeasure_eq_mul hkn, ascPoch_div_prod hkn,
    integral_shiftedChebyshev_sq_refInputMeasure, ite_eq_right (by omega : k ≠ 0), mul_comm]
theorem integral_discreteChebyshev_zero_sq_ne_half_prod (n : ℕ) :
    ∫ y, ((discreteChebyshev n 0).eval (y : ℝ)) ^ 2 ∂refOutputMeasure n = 1 ∧
      (1 / 2 : ℝ) * (∏ j ∈ Finset.Icc (1 : ℕ) 0, (((n : ℝ) + j) / ((n : ℝ) - j + 1))) = 1 / 2 ∧
      ∫ y, ((discreteChebyshev n 0).eval (y : ℝ)) ^ 2 ∂refOutputMeasure n ≠
        (1 / 2 : ℝ) * ∏ j ∈ Finset.Icc (1 : ℕ) 0, (((n : ℝ) + j) / ((n : ℝ) - j + 1)) := by
  refine ⟨by simp, by simp, ?_⟩; simp
/-- Squared norm $h_k = \mathbb{E}[H_k(Y_r)^2]$ of `discreteChebyshev n k` on `refOutputMeasure`. -/
noncomputable def discreteChebyshevNormSq (n k : ℕ) : ℝ :=
  ∫ y, ((discreteChebyshev n k).eval (y : ℝ)) ^ 2 ∂refOutputMeasure n
theorem discreteChebyshevNormSq_def (n k : ℕ) : discreteChebyshevNormSq n k =
    ∫ y, ((discreteChebyshev n k).eval (y : ℝ)) ^ 2 ∂refOutputMeasure n := by rfl
local notation "dNormSq" => discreteChebyshevNormSq
@[simp] theorem discreteChebyshevNormSq_zero (n : ℕ) : discreteChebyshevNormSq n 0 = 1 := by
  simp [discreteChebyshevNormSq_def]
theorem discreteChebyshevNormSq_eq_prod {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    discreteChebyshevNormSq n k =
      (1 / 2 : ℝ) * ∏ j ∈ Finset.Icc 1 k, (((n : ℝ) + j) / ((n : ℝ) - j + 1)) :=
  integral_discreteChebyshev_sq_refOutputMeasure hk1 hkn
theorem discreteChebyshevNormSq_pos {n k : ℕ} (hkn : k ≤ n) : 0 < discreteChebyshevNormSq n k := by
  rcases eq_or_ne k 0 with rfl | hk0; · simp
  rw [discreteChebyshevNormSq_eq_prod (Nat.one_le_iff_ne_zero.mpr hk0) hkn]
  refine mul_pos (by norm_num) (Finset.prod_pos fun j hj ↦ ?_); have hj_m := Finset.mem_Icc.mp hj
  have hj1 : (1 : ℝ) ≤ j := mod_cast hj_m.1; have hjn : (j : ℝ) ≤ n := mod_cast hj_m.2.trans hkn
  exact div_pos (by linarith) (by linarith)
theorem strictMonoOn_discreteChebyshevNormSq (n : ℕ) :
    StrictMonoOn (discreteChebyshevNormSq n) (Icc 1 n) := by
  intro k₁ hk₁ k₂ hk₂ hlt
  have hstep (m : ℕ) (hm1 : 1 ≤ m) (hmn : m + 1 ≤ n) : dNormSq n m < dNormSq n (m + 1) := by
    rw [discreteChebyshevNormSq_eq_prod (by omega) hmn, Icc_one_succ, Finset.prod_insert (by simp),
      mul_comm (((n : ℝ) + _) / _), ← mul_assoc, ← discreteChebyshevNormSq_eq_prod hm1 (by omega)]
    refine lt_mul_of_one_lt_right (discreteChebyshevNormSq_pos (by omega)) ((one_lt_div (by
      linarith [show ((m + 1 : ℕ) : ℝ) ≤ n from mod_cast hmn])).mpr (by push_cast; linarith))
  exact Nat.le_induction (fun hk ↦ hstep k₁ hk₁.1 hk) (fun k _ ih hkn ↦
    (ih (by omega)).trans (hstep k (by omega) hkn)) k₂ (Nat.succ_le_of_lt hlt) hk₂.2
private lemma chiSq_ofReal_sum {n : ℕ} {ν₁ ν₂ : Measure ℕ} [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂] (hν₁ : ∀ᵐ y ∂ν₁, y ≤ n) (hν₂' : ∀ᵐ y ∂ν₂, y ≤ n)
    (hν₂ : ∀ y ≤ n, ν₂ {y} ≠ 0) : chiSqDiv ν₁ ν₂ =
      ENNReal.ofReal (∑ y ∈ Finset.Iic n, ν₂.real {y} * (ν₁.real {y} / ν₂.real {y} - 1) ^ 2) := by
  rw [chiSqDiv_of_ac (Measure.AbsolutelyContinuous.mk fun s _ hs ↦ measure_mono_null (t := {y : ℕ |
    ¬ y ≤ n}) (fun y hys hy ↦ hν₂ y hy (measure_mono_null (singleton_subset_iff.mpr hys) hs))
    (ae_iff.mp hν₁))]; (conv_lhs => arg 1; rw [Measure.ae_mem_finset_iff.mp
    (hν₂'.mono fun _ ↦ Finset.mem_Iic.mpr)]); rw [lintegral_finsetSum_measure,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _)]
  refine Finset.sum_congr rfl fun y hy ↦ ?_; rw [lintegral_smul_measure,
    lintegral_dirac' _ (by fun_prop), smul_eq_mul, Measure.rnDeriv_eq_measure_singleton_div
    (hν₂ y (Finset.mem_Iic.mp hy)) (measure_ne_top ν₂ _),
    ← ofReal_measureReal (measure_ne_top ν₁ _), ← ofReal_measureReal (measure_ne_top ν₂ _),
    ENNReal.toReal_div, ENNReal.toReal_ofReal measureReal_nonneg,
    ENNReal.toReal_ofReal measureReal_nonneg, ← ENNReal.ofReal_mul measureReal_nonneg]
theorem chiSqDiv_ne_top_of_ae_le {n : ℕ} {ν₁ ν₂ : Measure ℕ} [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂] (hν₁ : ∀ᵐ y ∂ν₁, y ≤ n) (hν₂_ae : ∀ᵐ y ∂ν₂, y ≤ n)
    (hν₂ : ∀ y ≤ n, ν₂ {y} ≠ 0) : chiSqDiv ν₁ ν₂ ≠ ⊤ :=
  chiSq_ofReal_sum hν₁ hν₂_ae hν₂ ▸ ENNReal.ofReal_ne_top
theorem toReal_chiSqDiv_eq_sum {n : ℕ} {ν₁ ν₂ : Measure ℕ} [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂] (hν₁ : ∀ᵐ y ∂ν₁, y ≤ n) (hν₂_ae : ∀ᵐ y ∂ν₂, y ≤ n)
    (hν₂ : ∀ y ≤ n, ν₂ {y} ≠ 0) : (chiSqDiv ν₁ ν₂).toReal =
      ∑ y ∈ Finset.Iic n, ν₂.real {y} * (ν₁.real {y} / ν₂.real {y} - 1) ^ 2 := by
  rw [chiSq_ofReal_sum hν₁ hν₂_ae hν₂,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _))]
theorem chiSqDiv_binomialOutput_refOutputMeasure_ne_top (n : ℕ) (μ : Measure unitInterval)
    [IsFiniteMeasure μ] : chiSqDiv (binomialOutput n μ) (refOutputMeasure n) ≠ ⊤ :=
  chiSqDiv_ne_top_of_ae_le (ae_le_binomialOutput n μ) (ae_le_refOut n) fun y hy ↦
    (refOutputMeasure_singleton_ne_zero_iff n y).mpr hy
theorem toReal_chiSqDiv_binomialOutput_refOutputMeasure_eq_sum (n : ℕ) (μ : Measure unitInterval)
    [IsFiniteMeasure μ] : (chiSqDiv (binomialOutput n μ) (refOutputMeasure n)).toReal = ∑ y ∈
      Finset.Iic n, (refOutputMeasure n).real {y} * ((binomialOutput n μ).real {y} /
        (refOutputMeasure n).real {y} - 1) ^ 2 :=
  toReal_chiSqDiv_eq_sum (ae_le_binomialOutput n μ) (ae_le_refOut n) fun y hy ↦
    (refOutputMeasure_singleton_ne_zero_iff n y).mpr hy
private lemma eucl_norm_sq {m : ℕ} (x : Eucl m) : ‖x‖ ^ 2 = ∑ i, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; simp [sq_abs]
private lemma sum_fin_Iic (n : ℕ) (f : ℕ → ℝ) : (∑ y : Fin (n + 1), f y.1) =
    ∑ y ∈ Finset.Iic n, f y := by rw [Fin.sum_univ_eq_sum_range f (n + 1), Nat.range_succ_eq_Iic]
/-- **Proposition 4**: Parseval expansion of $\chi^2(P_Y \Vert P_{Y_r})$ in shifted Chebyshev. -/
theorem toReal_chiSqDiv_binomialOutput_refOutputMeasure (n : ℕ) (μ : Measure unitInterval)
    [IsProbabilityMeasure μ] : (chiSqDiv (binomialOutput n μ) (refOutputMeasure n)).toReal =
      ∑ k ∈ Finset.Icc 1 n, (∫ x : unitInterval, (shiftedChebyshev k).eval (x : ℝ) ∂μ) ^ 2 /
        discreteChebyshevNormSq n k := by
  let q y := (refOut n).real {y}; let p y := (binOut n μ).real {y}; let h k := dNormSq n k
  let H (k y : ℕ) : ℝ := (dCheb n k).eval (y : ℝ); have hq_nn y : 0 ≤ q y := measureReal_nonneg
  have hq_pos {y} (hy : y ≤ n) : 0 < q y :=
    ENNReal.toReal_pos ((refOutputMeasure_singleton_ne_zero_iff n y).mpr hy) (measure_ne_top _ _)
  let u (k : Fin (n + 1)) : Eucl (n + 1) := WithLp.toLp 2 fun y ↦ √(q y.1) * H k.1 y.1 / √(h k.1)
  have hsum (μ' : Measure I) [IsProbabilityMeasure μ'] (f : ℕ → ℝ) :
      (∑ y : Fin (n + 1), (binOut n μ').real {y.1} * f y.1) = ∫ y, f y ∂binOut n μ' := by
    rw [sum_fin_Iic n (fun y ↦ (binOut n μ').real {y} * f y), integral_binomialOutput]
    simp [smul_eq_mul]
  have hsum_ref (f : ℕ → ℝ) : (∑ y : Fin (n + 1), q y.1 * f y.1) = ∫ y, f y ∂refOut n := by
    simp_rw [q, ← binomialOutput_refInputMeasure n, hsum]
  have hon : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]; intro k m
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hu : (∑ y, u m y * u k y) =
        (√(h k.1) * √(h m.1))⁻¹ * ∫ y, H k.1 y * H m.1 y ∂refOut n := by
      rw [← hsum_ref, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_; dsimp [u]
      rw [div_mul_div_comm, mul_mul_mul_comm (√(q y.1)), mul_self_sqrt (hq_nn y.1)]; ring
    rw [hu]; by_cases hkm : k = m
    · subst hkm; have hp := discreteChebyshevNormSq_pos (Nat.lt_succ_iff.mp k.2)
      rw [ite_eq_left rfl, mul_self_sqrt hp.le]; dsimp [h, H]; simp_rw [← sq]
      exact inv_mul_cancel₀ hp.ne'
    · rw [ite_eq_right hkm, integral_discreteChebyshev_mul_refOutputMeasure (Nat.lt_succ_iff.mp k.2)
        (Nat.lt_succ_iff.mp m.2) (Fin.val_ne_of_ne hkm), mul_zero]
  let b : OrthonormalBasis (Fin (n + 1)) ℝ (Eucl (n + 1)) :=
    (basisOfLinearIndependentOfCardEqFinrank hon.linearIndependent (by simp)).toOrthonormalBasis
      (by rwa [coe_basisOfLinearIndependentOfCardEqFinrank])
  let w : Eucl (n + 1) := WithLp.toLp 2 fun y ↦ (p y.1 - q y.1) / √(q y.1)
  have hw_norm : ‖w‖ ^ 2 = (chiSqDiv (binOut n μ) (refOut n)).toReal := by
    rw [eucl_norm_sq, toReal_chiSqDiv_binomialOutput_refOutputMeasure_eq_sum,
      ← sum_fin_Iic n (fun y ↦ q y * (p y / q y - 1) ^ 2)]
    refine Finset.sum_congr rfl fun i _ ↦ by
      dsimp [w]; rw [div_pow, sq_sqrt (hq_nn i.1)]; field_simp [(hq_pos (by omega : i.1 ≤ n)).ne']
  have hinner (k : Fin (n + 1)) :
      ⟪b k, w⟫ = if k.1 = 0 then 0 else (∫ x, (sCheb k.1).eval (x : ℝ) ∂μ) / √(h k.1) := by
    rw [show b k = u k by
      simp [b, Module.Basis.coe_toOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank],
      PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
    have hw : (∑ y, w y * u k y) =
        (√(h k.1))⁻¹ * ((∫ y, H k.1 y ∂binOut n μ) - ∫ y, H k.1 y ∂refOut n) := by
      rw [← hsum, ← hsum_ref, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hsq : √(q y.1) ≠ 0 := (sqrt_pos.mpr (hq_pos (Nat.lt_succ_iff.mp y.2))).ne'
      have hhk : √(h k.1) ≠ 0 := (sqrt_pos.mpr (discreteChebyshevNormSq_pos (by omega))).ne'
      dsimp only [w, u]; change (p y.1 - q y.1) / √(q y.1) * (√(q y.1) * H k.1 y.1 / √(h k.1)) =
        (√(h k.1))⁻¹ * (p y.1 * H k.1 y.1 - q y.1 * H k.1 y.1); field_simp [hsq, hhk]
    rw [hw, int_binOut_eq, ← binomialOutput_refInputMeasure n, int_binOut_eq]; dsimp [H]
    simp_rw [integral_discreteChebyshev_binomialKernel (Nat.lt_succ_iff.mp k.2)]
    by_cases hk0 : k.1 = 0; · simp [hk0]
    rw [ite_eq_right hk0, show (∫ x, (sCheb k.1).eval (x : ℝ) ∂refIn) = 0 by
      simpa only [shiftedChebyshev_zero, eval_one, mul_one, ite_eq_right hk0] using
        integral_shiftedChebyshev_mul_refInputMeasure k.1 0, sub_zero, inv_mul_eq_div]
  let s k := (if k = 0 then (0 : ℝ) else (∫ x, (sCheb k).eval (x : ℝ) ∂μ) / √(h k)) ^ 2
  rw [← hw_norm, ← b.sum_sq_inner_right w]; simp_rw [hinner]; rw [Fin.sum_univ_eq_sum_range s
    (n + 1), show Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) by ext; simp; omega,
    Finset.sum_insert (by simp)]; dsimp [s]; rw [sq, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ by
    rw [ite_eq_right (by have := (Finset.mem_Icc.mp hk).1; omega), div_pow,
      sq_sqrt (discreteChebyshevNormSq_pos (Finset.mem_Icc.mp hk).2).le]
/-- Best finite-mixture approximation lower-bound quantity $B_n(L)$ from Theorem 1. -/
noncomputable def mixtureApproxLowerBound (n K L : ℕ) : ℝ := ((L : ℝ) - K) /
    (2 * (L : ℝ) * ∏ j ∈ Finset.Icc 1 (2 * L - 2), (((n : ℝ) + j) / ((n : ℝ) - j + 1)))
theorem mixtureApproxLowerBound_def (n K L : ℕ) : mixtureApproxLowerBound n K L = ((L : ℝ) - K) /
    (2 * (L : ℝ) * ∏ j ∈ Finset.Icc 1 (2 * L - 2), (((n : ℝ) + j) / ((n : ℝ) - j + 1))) := by rfl
private lemma int_sum_supp {μ : Measure I} [IsFiniteMeasure μ] (hfin : μ.support.Finite)
    (f : I → ℝ) : ∫ x, f x ∂μ = ∑ x ∈ hfin.toFinset, μ.real {x} * f x := by
  classical (conv_lhs => rw [Measure.ae_mem_finset_iff.mp
    (Eventually.mono μ.support_mem_ae fun _ ↦ hfin.mem_toFinset.mpr)])
  rw [integral_finsetSum_measure fun _ _ ↦ (integrable_dirac (by simp)).smul_measure
    (measure_ne_top _ _)]; simp [Measure.real]
private lemma supp_ncard_pos (μ : Measure I) [IsProbabilityMeasure μ] (hfin : μ.support.Finite) :
    1 ≤ μ.support.ncard := by
  have h1 := int_sum_supp hfin (fun _ ↦ (1 : ℝ)); rw [ncard_eq_toFinset_card _ hfin]
  exact Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr fun he ↦ by
    simp [he, probReal_univ] at h1)
private lemma card_fibers_le {L : ℕ} (hL : 1 ≤ L) (k : ℕ) :
    (Finset.univ.filter (fun p : Fin L × Fin L ↦ p.1.1 + p.2.1 = k)).card +
      (Finset.univ.filter (fun p : Fin L × Fin L ↦ ((p.1.1 : ℤ) - p.2.1).natAbs = k)).card ≤
        2 * L := by
  let P := Fin L × Fin L; let F₁ := Finset.univ.filter (fun p : P ↦ p.1.1 + p.2.1 = k)
  let F₂ := Finset.univ.filter (fun p : P ↦ ((p.1.1 : ℤ) - p.2.1).natAbs = k)
  let φ : P ⊕ P → Fin L × Bool
    | Sum.inl p => (p.1, false)
    | Sum.inr p => if p.1.1 < p.2.1 then (p.1, true)
        else if p.2.1 = 0 then (⟨L - 1, Nat.sub_lt hL zero_lt_one⟩, true) else (p.1, false)
  have hinj : InjOn φ ((F₁.disjSum F₂ : Finset _) : Set _) := by
    rintro (p₁ | p₁) hp₁ (p₂ | p₂) hp₂ heq <;> simp only [Finset.mem_coe, Finset.inl_mem_disjSum,
      Finset.inr_mem_disjSum, F₁, F₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂ <;>
      dsimp only [φ] at heq <;> try split_ifs at heq
    all_goals simp only [Prod.mk.injEq, Fin.ext_iff, reduceCtorEq, and_false, and_true] at heq
    all_goals have := p₁.2.2; have := p₂.2.2; try omega
    all_goals exact congrArg _ (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  exact (Finset.card_disjSum F₁ F₂).symm.trans_le ((Finset.card_le_card_of_injOn φ
    (fun _ _ ↦ Finset.mem_univ _) hinj).trans_eq (by simp [mul_comm]))
/-- **Theorem 1**: lower bound `mixtureApproxLowerBound n K L` on $\chi^2(P_Y \Vert P_{Y_r})$. -/
theorem mixtureApproxLowerBound_le_toReal_chiSqDiv {n K L : ℕ} {μ : Measure unitInterval}
    [IsProbabilityMeasure μ] (hfin : μ.support.Finite) (hK : μ.support.ncard ≤ K) (hKL : K < L)
    (hLn : 2 * L - 2 ≤ n) : mixtureApproxLowerBound n K L ≤
      (chiSqDiv (binomialOutput n μ) (refOutputMeasure n)).toReal := by
  set m : ℕ := 2 * L - 2; have hK1 := (supp_ncard_pos μ hfin).trans hK; have hm1 : 1 ≤ m := by omega
  let T k (x : I) := (sCheb k).eval (x : ℝ); let v (x : I) : Eucl L := WithLp.toLp 2 fun i ↦ T i.1 x
  let M (i j : Fin L) := ∫ x, T i.1 x * T j.1 x ∂μ; let V := Submodule.span ℝ (v '' μ.support)
  let D (i j : Fin L) : ℝ := if i = j then (if i.1 = 0 then 1 else 1 / 2) else 0
  have hV_orth : L - K ≤ Module.finrank ℝ ↥(Vᗮ) := by
    have hd : Module.finrank ℝ V ≤ K := (finrank_span_le_ncard _ (hfin.image v)).trans
      ((ncard_image_le hfin).trans hK)
    have hfr := Submodule.finrank_add_finrank_orthogonal V
    rw [finrank_euclideanSpace_fin] at hfr; omega
  have hM_orth (w : Eucl L) (hw : w ∈ Vᗮ) (i : Fin L) : (∑ j, M i j * w j) = 0 := by
    simp_rw [show ∀ j, M i j = ∑ x ∈ hfin.toFinset, μ.real {x} * (v x i * v x j) from
      fun _ ↦ int_sum_supp hfin _, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have h0 : ⟪v x, w⟫ = 0 := (Submodule.mem_orthogonal V w).mp hw (v x)
      (Submodule.subset_span ⟨x, hfin.mem_toFinset.mp hx, rfl⟩)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h0
    rw [← mul_zero (μ.real {x} * v x i), ← h0, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let bOrth := stdOrthonormalBasis ℝ ↥(Vᗮ); let e r : Eucl L := (bOrth r : _)
  have he_on : Orthonormal ℝ e := bOrth.orthonormal.comp_linearIsometry Vᗮ.subtypeₗᵢ
  let S : ℝ := ∑ i, ∑ j, (M i j - D i j) ^ 2; let ε k := ∫ x, T k x ∂μ
  have hfrob_lb : ((L : ℝ) - K) / 4 ≤ S := by
    let row i : Eucl L := WithLp.toLp 2 fun j ↦ M i j - D i j
    let z r (i : Fin L) : ℝ := ∑ j, (M i j - D i j) * e r j
    have hbessel i : (∑ r, z r i ^ 2) ≤ ∑ j, (M i j - D i j) ^ 2 := by
      have h := he_on.sum_inner_products_le (s := Finset.univ) (x := row i)
      rw [eucl_norm_sq] at h; simpa [Real.norm_eq_abs, sq_abs, PiLp.inner_apply, row, z] using h
    have hdiag r : (1 / 4 : ℝ) ≤ ∑ i, z r i ^ 2 := by
      have hval i : z r i = -D i i * e r i := by
        dsimp [z]; simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, hM_orth (e r) (bOrth r).2 i,
          zero_sub, Finset.sum_eq_single i (fun j _ hji ↦ by simp [D, Ne.symm hji]) (by simp)]; ring
      have hnorm : (∑ i, (e r i) ^ 2) = 1 := by rw [← eucl_norm_sq, he_on.norm_eq_one r, one_pow]
      simp_rw [hval]; rw [show (1 / 4 : ℝ) = ∑ i, (1 / 4 : ℝ) * (e r i) ^ 2 by
        rw [← Finset.mul_sum, hnorm, mul_one]]; refine Finset.sum_le_sum fun i _ ↦ ?_; rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (by dsimp [D]; rw [ite_eq_left rfl]; split_ifs <;> norm_num) (sq_nonneg _)
    have hlb1 : ((L : ℝ) - K) / 4 ≤ ∑ _r : Fin (Module.finrank ℝ ↥(Vᗮ)), (1 / 4 : ℝ) := by
      have := Nat.cast_le (α := ℝ).mpr hV_orth; rw [Nat.cast_sub hKL.le] at this
      simp [div_eq_mul_inv]; linarith
    exact hlb1.trans ((Finset.sum_le_sum fun r _ ↦ hdiag r).trans
      (Finset.sum_comm.trans_le (Finset.sum_le_sum fun i _ ↦ hbessel i)))
  let ε0 k := if k = 0 then (0 : ℝ) else ε k
  have hMD_eq (i j : Fin L) :
      M i j - D i j = (1 / 2 : ℝ) * (ε0 (i.1 + j.1) + ε0 ((i.1 : ℤ) - j.1).natAbs) := by
    rw [show M i j = (1 / 2 : ℝ) * (ε (i.1 + j.1) + ε ((i.1 : ℤ) - j.1).natAbs) by
      dsimp [M, ε, T]; simp_rw [shiftedChebyshev_eval_mul]; rw [integral_const_mul, integral_add
        (int_cont (by fun_prop)) (int_cont (by fun_prop))]]; have h0 : ε 0 = 1 := by simp [ε, T]
    by_cases hij : i = j
    · subst hij; rcases eq_or_ne i.1 0 with hi | hi; · simp [D, ε0, hi, h0]; norm_num
      simp only [D, ε0, ite_true, hi, show i.1 + i.1 ≠ 0 by omega, ite_false, sub_self,
        Int.natAbs_zero, h0]; ring
    · simp only [D, ε0, hij, show i.1 + j.1 ≠ 0 from fun h ↦ hij (Fin.ext (by omega)),
        show ((i.1 : ℤ) - j.1).natAbs ≠ 0 from fun h ↦ hij (Fin.ext (by omega)), ite_false]; ring
  have hfrob_ub : S ≤ (L : ℝ) * ∑ k ∈ Finset.Icc 1 m, (ε k) ^ 2 := by
    let P := Fin L × Fin L
    let g₁ (p : P) := p.1.1 + p.2.1; let g₂ (p : P) := ((p.1.1 : ℤ) - p.2.1).natAbs
    let F (g : P → ℕ) k := ((Finset.univ.filter (fun p ↦ g p = k)).card : ℝ)
    have hpair : S ≤ (1 / 2 : ℝ) * ((∑ p, ε0 (g₁ p) ^ 2) + ∑ p, ε0 (g₂ p) ^ 2) :=
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ show (M i j - D i j) ^ 2 ≤
          (1 / 2 : ℝ) * (ε0 (g₁ (i, j)) ^ 2 + ε0 (g₂ (i, j)) ^ 2) by
        rw [hMD_eq]; dsimp [g₁, g₂]
        nlinarith [sq_nonneg (ε0 (i.1 + j.1) - ε0 ((i.1 : ℤ) - j.1).natAbs)]).trans_eq
        (by rw [← Fintype.sum_prod_type', ← Finset.mul_sum, Finset.sum_add_distrib])
    have hfib (g : P → ℕ) (hg : ∀ p, g p ≤ m) :
        (∑ p, ε0 (g p) ^ 2) = ∑ k ∈ Finset.Icc 0 m, F g k * ε0 k ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 0 m)
        (fun p _ ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, hg p⟩)]; exact Finset.sum_congr rfl fun k _ ↦
        by rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2],
             Finset.sum_const, nsmul_eq_mul]
    refine hpair.trans ?_; rw [hfib g₁ (fun p ↦ by
        dsimp [g₁, m]; have := p.1.2; have := p.2.2; omega), hfib g₂ (fun p ↦ by
        dsimp [g₂, m]; have := p.1.2; have := p.2.2; omega), ← Finset.sum_add_distrib,
      show Finset.Icc 0 m = insert 0 (Finset.Icc 1 m) by ext; simp; omega,
      Finset.sum_insert (by simp), show F g₁ 0 * ε0 0 ^ 2 + F g₂ 0 * ε0 0 ^ 2 = 0 by simp [ε0],
      zero_add, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
    have hc : F g₁ k + F g₂ k ≤ 2 * (L : ℝ) := by
      dsimp [F, g₁, g₂]; exact_mod_cast card_fibers_le (L := L) (by omega) k
    rw [show ε0 k = ε k from ite_eq_right (by have := (Finset.mem_Icc.mp hk).1; omega), ← add_mul,
      ← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hε_lb : ((L : ℝ) - K) / (4 * (L : ℝ)) ≤ ∑ k ∈ Finset.Icc 1 m, (ε k) ^ 2 := by
    rw [div_le_iff₀ (mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < L))]
    linarith [hfrob_lb.trans hfrob_ub]
  rw [toReal_chiSqDiv_binomialOutput_refOutputMeasure, show mixtureApproxLowerBound n K L =
      (((L : ℝ) - K) / (4 * (L : ℝ))) / dNormSq n m by
    rw [mixtureApproxLowerBound_def, discreteChebyshevNormSq_eq_prod hm1 hLn]; field_simp; ring]
  refine (div_le_div_of_nonneg_right hε_lb (discreteChebyshevNormSq_pos hLn).le).trans ?_
  rw [Finset.sum_div]; refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hLn) fun k hk _ ↦
      div_nonneg (sq_nonneg _) (discreteChebyshevNormSq_pos (Finset.mem_Icc.mp hk).2).le)
  have hk_m := Finset.mem_Icc.mp hk; exact div_le_div_of_nonneg_left (sq_nonneg _)
    (discreteChebyshevNormSq_pos (hk_m.2.trans hLn)) ((strictMonoOn_discreteChebyshevNormSq
      n).monotoneOn ⟨hk_m.1, hk_m.2.trans hLn⟩ ⟨hm1, hLn⟩ hk_m.2)
theorem mixtureApproxLowerBound_le_toReal_chiSqDiv_of_ncard_eq {n K L : ℕ}
    {μ : Measure unitInterval} [IsProbabilityMeasure μ] (hfin : μ.support.Finite)
    (hK : μ.support.ncard = K) (hKL : K < L) (hLn : (L : ℝ) ≤ ((n : ℝ) + 2) / 2) :
    mixtureApproxLowerBound n K L ≤
      (chiSqDiv (binomialOutput n μ) (refOutputMeasure n)).toReal := by
  have : 2 * L ≤ n + 2 := by exact_mod_cast (show 2 * (L : ℝ) ≤ (n : ℝ) + 2 by linarith)
  exact mixtureApproxLowerBound_le_toReal_chiSqDiv hfin hK.le hKL (by omega)
private lemma sum_two_mul_sub_one : ∀ m : ℕ, (∑ j ∈ Finset.Icc 1 m, (2 * (j : ℝ) - 1)) = (m : ℝ) ^ 2
  | 0 => by simp
  | m + 1 => by rw [Icc_one_succ, Finset.sum_insert (by simp), sum_two_mul_sub_one m, Nat.cast_add,
      Nat.cast_one]; ring
/-- **Proposition 5 (Explicit exponential lower bound on $B_n(L)$)** (`K < L`, `2 * L - 2 ≤ n`). -/
theorem exp_mul_le_mixtureApproxLowerBound {n K L : ℕ} (hKL : K < L) (hLn : 2 * L - 2 ≤ n) :
    ((L : ℝ) - K) / (2 * L) * exp (-(((2 * (L : ℝ) - 2) ^ 2) / ((n : ℝ) - 2 * L + 3))) ≤
      mixtureApproxLowerBound n K L := by
  set m : ℕ := 2 * L - 2; let P : ℝ := ∏ j ∈ Finset.Icc 1 m, (((n : ℝ) + j) / ((n : ℝ) - j + 1))
  have hm_cast : (m : ℝ) = 2 * (L : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hden_m : 0 < (n : ℝ) - m + 1 := by linarith [show (m : ℝ) ≤ n from Nat.cast_le.mpr hLn]
  have hprod_pos : 0 < P := Finset.prod_pos fun j hj ↦ by
    have hj_m := Finset.mem_Icc.mp hj; have hj1 : (1 : ℝ) ≤ j := mod_cast hj_m.1
    have hjn : (j : ℝ) ≤ n := mod_cast hj_m.2.trans hLn; exact div_pos (by linarith) (by linarith)
  have hprod_le : P ≤ exp ((m : ℝ) ^ 2 / ((n : ℝ) - m + 1)) := by
    rw [show exp ((m : ℝ) ^ 2 / ((n : ℝ) - m + 1)) = ∏ j ∈ Finset.Icc 1 m,
      exp ((2 * (j : ℝ) - 1) / ((n : ℝ) - m + 1)) by
        rw [← exp_sum, ← Finset.sum_div, sum_two_mul_sub_one]]
    refine Finset.prod_le_prod₀ (fun j hj ↦ div_nonneg (by positivity) (by
      linarith [show (j : ℝ) ≤ n from Nat.cast_le.mpr ((Finset.mem_Icc.mp hj).2.trans hLn)]))
      fun j hj ↦ ?_
    have hj_m := Finset.mem_Icc.mp hj; have hj_le : (j : ℝ) ≤ m := Nat.cast_le.mpr hj_m.2
    have hj1 : 0 ≤ 2 * (j : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ j from mod_cast hj_m.1]
    rw [show ((n : ℝ) + j) / ((n : ℝ) - j + 1) = (2 * (j : ℝ) - 1) / ((n : ℝ) - j + 1) + 1 by
      field_simp [(by linarith : 0 < (n : ℝ) - j + 1).ne']; ring]
    linarith [div_le_div_of_nonneg_left hj1 hden_m (by linarith : (n : ℝ) - m + 1 ≤ n - j + 1),
      add_one_le_exp ((2 * (j : ℝ) - 1) / ((n : ℝ) - m + 1))]
  rw [mixtureApproxLowerBound_def, ← hm_cast, show (n : ℝ) - 2 * L + 3 = (n : ℝ) - m + 1 by
    rw [hm_cast]; ring, exp_neg]
  have hLK : 0 ≤ (L : ℝ) - K := sub_nonneg.mpr (Nat.cast_le.mpr hKL.le)
  have h2L : (0 : ℝ) < 2 * L := by linarith [show (1 : ℝ) ≤ L from mod_cast (show 1 ≤ L by omega)]
  rw [show ((L : ℝ) - K) / (2 * (L : ℝ)) * (exp ((m : ℝ) ^ 2 / ((n : ℝ) - m + 1)))⁻¹ =
    ((L : ℝ) - K) / (2 * (L : ℝ) * exp ((m : ℝ) ^ 2 / ((n : ℝ) - m + 1))) by ring]
  exact div_le_div_of_nonneg_left hLK (mul_pos h2L hprod_pos)
    (mul_le_mul_of_nonneg_left hprod_le h2L.le)
/-- **Proposition 13**: support size lower bound from $\chi^2(P_Y \Vert P_{Y_r}) \le \delta$. -/
theorem support_ncard_ge_of_chiSqDiv_le {n : ℕ} {μ : Measure unitInterval} [IsProbabilityMeasure μ]
    (hfin : μ.support.Finite) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 4))
    (hchi : (chiSqDiv (binomialOutput n μ) (refOutputMeasure n)).toReal ≤ δ) :
    (1 / 8 : ℝ) * min (√((n : ℝ) * log (1 / (4 * δ)))) (n : ℝ) ≤ (μ.support.ncard : ℝ) := by
  set K : ℕ := μ.support.ncard; set α : ℝ := log (1 / (4 * δ)); have hK1 := supp_ncard_pos μ hfin
  have hα_pos : 0 < α := log_pos (by rw [one_lt_div (by linarith [hδ.1])]; linarith [hδ.2])
  rcases lt_or_ge (n + 2) (4 * K) with hlarge | hle
  · linarith [show (n : ℝ) + 2 < 4 * (K : ℝ) from mod_cast hlarge,
      min_le_right (√((n : ℝ) * α)) (n : ℝ), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · have hKL : K < 2 * K := (by omega); have hLn : 2 * (2 * K) - 2 ≤ n := by omega
    let E : ℝ := ((4 * (K : ℝ) - 2) ^ 2) / ((n : ℝ) - 4 * K + 3)
    have hexp_le : (1 / 4 : ℝ) * exp (-E) ≤ δ := by
      have h1 := (exp_mul_le_mixtureApproxLowerBound hKL hLn).trans
        (mixtureApproxLowerBound_le_toReal_chiSqDiv hfin (le_refl K) hKL hLn); push_cast at h1
      rw [show (2 * (K : ℝ) - K) / (2 * (2 * (K : ℝ))) = 1 / 4 by
          field_simp [Nat.cast_ne_zero (R := ℝ).mpr (by omega : K ≠ 0)]; ring,
        show -(((2 * (2 * (K : ℝ)) - 2) ^ 2) / ((n : ℝ) - 2 * (2 * (K : ℝ)) + 3)) = -E by
          dsimp [E]; ring] at h1; exact h1.trans hchi
    have hlog := log_le_log (exp_pos _) (show exp (-E) ≤ 4 * δ by linarith)
    rw [log_exp, show log (4 * δ) = -α by dsimp [α]; rw [one_div, log_inv, neg_neg]] at hlog
    have hle_c : 4 * (K : ℝ) ≤ n + 2 := mod_cast hle; have hK1_c : (1 : ℝ) ≤ K := mod_cast hK1
    have hmul : α * ((n : ℝ) - 4 * K + 3) ≤ (4 * (K : ℝ) - 2) ^ 2 :=
      (le_div_iff₀ (by linarith : 0 < (n : ℝ) - 4 * K + 3)).mp (by dsimp [E] at hlog; linarith)
    have hsq : √(α * (4 * n + α + 4)) ≤ 8 * K + α - 4 := sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    set M : ℝ := min (√((n : ℝ) * α)) (n : ℝ)
    have hM_sq : M ^ 2 ≤ n * α := (pow_le_pow_left₀ (le_min (sqrt_nonneg _) (Nat.cast_nonneg _))
      (min_le_left _ _) 2).trans_eq (sq_sqrt (by positivity))
    linarith [le_sqrt_of_sq_le (show (M + α) ^ 2 ≤ α * (4 * n + α + 4) by
      nlinarith [min_le_right (√((n : ℝ) * α)) (n : ℝ), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])]
theorem le_of_support_ncard_le_of_chiSqDiv_le {n K : ℕ} {μ : Measure unitInterval}
    [IsProbabilityMeasure μ] (hfin : μ.support.Finite) (hK : μ.support.ncard ≤ K) {δ : ℝ}
    (hδ : δ ∈ Ioo (0 : ℝ) (1 / 4))
    (hchi : (chiSqDiv (binomialOutput n μ) (refOutputMeasure n)).toReal ≤ δ) :
    (1 / 8 : ℝ) * min (√((n : ℝ) * log (1 / (4 * δ)))) (n : ℝ) ≤ (K : ℝ) :=
  (support_ncard_ge_of_chiSqDiv_le hfin hδ hchi).trans (Nat.cast_le.mpr hK)
end Papers.arxiv_2607_02683
