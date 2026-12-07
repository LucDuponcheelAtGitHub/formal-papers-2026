module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyad Ahmed, Paul Sheridan, Michael
   McIsaac, Aitazaz A. Farooque, "Common TF-IDF variants arise as key components in the test
   statistic of a penalized likelihood-ratio test for word burstiness", arXiv:2604.00672 (v2),
   https://arxiv.org/abs/2604.00672. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import Papers.arxiv_2604_00672.BagOfWords
public import Papers.arxiv_2604_00672.LanguageModels
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Beta-Binomial Burstiness Asymptotics and Document Likelihood Approximation

This module formalizes the Taylor and Laurent asymptotics of the Gamma and digamma functions
(Appendix A.1), the large-parameter Gamma-quotient expansion and swapped-exponent counterexample,
and the bursty-term approximation to the beta-binomial document probability mass function
(Section 4.1, Claim 1) of Ahmed, Sheridan, McIsaac, and Farooque (`arXiv:2604.00672v2`).

## Main declarations

* `Papers.arxiv_2604_00672.hasDerivAt_log_Gamma_eq_digamma`,
  `isBigO_log_Gamma_add_sub_linear`, `hasDerivAt_Gamma_eq_mul_digamma`,
  `isBigO_Gamma_add_sub_linear`, and `isBigO_Gamma_add_sub`: digamma logarithmic derivative and
  first- and second-order Taylor expansions of $\log \Gamma(x + a)$ and $\Gamma(x + a)$ around
  $a = 0$.
* `Papers.arxiv_2604_00672.tendsto_Gamma_sub_inv_nhdsWithin_zero`,
  `isBigO_Gamma_sub_inv_add_eulerMascheroni`, `gammaOneRem`, and `gammaShiftRem`: Laurent and
  Taylor asymptotics $\Gamma(\alpha) = \alpha^{-1} - \gamma + O(\alpha)$ as $\alpha \to 0^+$.
* `Papers.arxiv_2604_00672.gammaLargeRem`, `isBigO_gamma_add_nat_div_pow_sub_one`, and
  `not_isBigO_gamma_quotient_swapped_pow`: large-parameter asymptotic expansion
  $(\Gamma(r + z) / \Gamma(z)) / z^r - 1 = O(1 / z)$ and counterexample refuting the transposed
  expression $r^z + O(1 / z)$ for $r \ge 1$.
* `Papers.arxiv_2604_00672.betaBinomialPMF_eq_indicator_exp`,
  `betaBinomialPMF_doc_eq_indicator_exp`, and `betaBinomialPMF_eq_special_case_exact`: exact
  indicator-exponential and remainder-factored representations of the beta-binomial PMF.
* `Papers.arxiv_2604_00672.betaBinomialApproxPMF`, `betaBinomialApproxPMF_doc_eq`,
  `betaBinomialPMF_div_approx_tendsto_one`, and `prod_betaBinomialPMF_div_approx_tendsto_one`:
  approximate beta-binomial PMF for bursty terms and asymptotic ratio limit `1` at both the
  document and collection levels.

## Source correspondence

* Section 4.1 (`\label{subsec:bb-approximation}`, Claim 1 `\label{claim:cl1}`,
  Eqs. `\label{eq:bcb-approx-1}`).
* Appendix A.1.

## Formalization Notes

In Section 4.1 (`arXiv:2604.00672v2`, derivation of Claim 1), the prose writes
$n_{\neg ij}^{\alpha_{\neg i}} + O(1 / \alpha_{\neg i})$ and
$n_j^{\alpha_{0i}} + O(1 / \alpha_{0i})$ with base and exponent transposed relative to
DLMF (5.11.12); theorem `not_isBigO_gamma_quotient_swapped_pow` disproves the transposed bound for
all $r \ge 1$, while `isBigO_gamma_add_nat_div_pow_sub_one` and
`betaBinomialPMF_eq_special_case_exact` prove the intended expansion used in Eq.
`\label{eq:bcb-special-case-exact}` and Claim 1.
-/

public section

namespace Papers.arxiv_2604_00672

open Asymptotics Filter Topology

section DigammaAndGammaTaylor

private lemma ne_neg_nat_of_pos {x : ℝ} (hx : 0 < x) : ∀ m : ℕ, x ≠ -(m : ℝ) := fun m h ↦ by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

private lemma differentiableAt_digamma_of_pos {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ Real.digamma x := by
  have hpoles : ∀ n : ℕ, (x : ℂ) ≠ -(n : ℂ) := fun n hn ↦
    ne_neg_nat_of_pos hx n (by exact_mod_cast hn)
  have ha : AnalyticAt ℂ Complex.Gamma (x : ℂ) := Complex.analyticAt_Gamma hpoles
  have hdig_c : DifferentiableAt ℂ Complex.digamma (x : ℂ) := by
    have heq : Complex.digamma = fun z : ℂ ↦ deriv Complex.Gamma z / Complex.Gamma z := by
      ext z
      rw [Complex.digamma_def, logDeriv_apply]
    rw [heq]
    exact (ha.deriv.div ha (Complex.Gamma_ne_zero hpoles)).differentiableAt
  have hreal := hdig_c.hasDerivAt.real_of_complex.differentiableAt
  have hfun : (fun y : ℝ ↦ (Complex.digamma (y : ℂ)).re) = Real.digamma := by
    ext y
    rw [Complex.digamma_ofReal, Complex.ofReal_re]
  rwa [hfun] at hreal

private lemma isBigO_sub_linear_of_hasDerivAt {f g : ℝ → ℝ} {x r : ℝ} (hr : 0 < r)
    (hf : ∀ y, |y - x| < r → HasDerivAt f (g y) y) (hg : DifferentiableAt ℝ g x) :
    (fun a : ℝ ↦ f (x + a) - (f x + a * g x)) =O[nhds 0] (fun a : ℝ ↦ a ^ 2) := by
  have hg_shift : HasDerivAt (fun t : ℝ ↦ g (x + t)) (deriv g x) 0 := by
    have h0 : HasDerivAt g (deriv g x) (x + 0) := by simpa using hg.hasDerivAt
    simpa [add_comm] using h0.comp_const_add x (0 : ℝ)
  have hg_O : (fun t : ℝ ↦ g (x + t) - g (x + 0)) =O[nhds 0] (fun t : ℝ ↦ t - 0) :=
    hg_shift.isBigO_sub
  rw [Asymptotics.isBigO_iff] at hg_O
  obtain ⟨C, hC⟩ := hg_O
  rw [Metric.eventually_nhds_iff] at hC
  obtain ⟨δ, hδ_pos, hδ⟩ := hC
  set K : ℝ := max C 0
  have hK_nonneg : 0 ≤ K := le_max_right _ _
  rw [Asymptotics.isBigO_iff]
  refine ⟨K, Metric.eventually_nhds_iff.mpr ⟨min r δ, lt_min hr hδ_pos, ?_⟩⟩
  intro a ha
  rw [dist_zero_right, Real.norm_eq_abs] at ha
  have ha_r : |a| < r := ha.trans_le (min_le_left _ _)
  have ha_δ : |a| < δ := ha.trans_le (min_le_right _ _)
  let φ : ℝ → ℝ := fun t ↦ f (x + t) - (f x + t * g x)
  have hmem_abs : ∀ t ∈ Set.uIcc (0 : ℝ) a, |t| ≤ |a| := by
    intro t ht
    rw [Set.mem_uIcc] at ht
    rcases ht with ⟨ht0, hta⟩ | ⟨hta, ht0⟩
    · rw [abs_of_nonneg ht0, abs_of_nonneg (ht0.trans hta)]
      exact hta
    · rw [abs_of_nonpos ht0, abs_of_nonpos (hta.trans ht0)]
      linarith
  have hderiv_φ : ∀ t ∈ Set.uIcc (0 : ℝ) a,
      HasDerivWithinAt φ (g (x + t) - g x) (Set.uIcc 0 a) t := by
    intro t ht
    have ht_r : |(x + t) - x| < r := by
      simpa using (hmem_abs t ht).trans_lt ha_r
    have hd1 : HasDerivAt (fun u : ℝ ↦ f (x + u)) (g (x + t)) t := by
      simpa [add_comm] using (hf (x + t) ht_r).comp_const_add x t
    have hd2 : HasDerivAt (fun u : ℝ ↦ f x + u * g x) (g x) t := by
      simpa using ((hasDerivAt_id t).mul_const (g x)).const_add (f x)
    exact (hd1.sub hd2).hasDerivWithinAt
  have hbound_φ : ∀ t ∈ Set.uIcc (0 : ℝ) a, ‖g (x + t) - g x‖ ≤ K * |a| := by
    intro t ht
    have ht_δ : dist t 0 < δ := by
      rw [dist_zero_right, Real.norm_eq_abs]
      exact (hmem_abs t ht).trans_lt ha_δ
    have ht_step := hδ ht_δ
    simp only [add_zero, sub_zero, Real.norm_eq_abs] at ht_step
    calc
      ‖g (x + t) - g x‖ = |g (x + t) - g x| := Real.norm_eq_abs _
      _ ≤ C * |t| := ht_step
      _ ≤ K * |t| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg t)
      _ ≤ K * |a| := mul_le_mul_of_nonneg_left (hmem_abs t ht) hK_nonneg
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv_φ hbound_φ
    (convex_uIcc 0 a) Set.left_mem_uIcc Set.right_mem_uIcc
  have hφ0 : φ 0 = 0 := by simp [φ]
  rw [hφ0, sub_zero, sub_zero, Real.norm_eq_abs a] at hmvt
  simpa [φ, Real.norm_eq_abs, sq, mul_assoc, abs_mul] using hmvt

/-- Logarithmic derivative of `Real.Gamma` at a positive real `x`:
$\frac{d}{dx} \log \Gamma(x) = \psi(x)$. -/
theorem hasDerivAt_log_Gamma_eq_digamma {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ Real.log (Real.Gamma y)) (Real.digamma x) x := by
  exact Real.hasDerivAt_log_Gamma (ne_neg_nat_of_pos hx)

/-- Second-order Taylor remainder for $\log \Gamma(x + a)$ around $a = 0$ at $x > 0$:
$\log \Gamma(x + a) = \log \Gamma(x) + a \psi(x) + O(a^2)$. -/
theorem isBigO_log_Gamma_add_sub_linear {x : ℝ} (hx : 0 < x) :
    (fun a : ℝ ↦ Real.log (Real.Gamma (x + a)) - (Real.log (Real.Gamma x) + a * Real.digamma x))
      =O[nhds 0] (fun a : ℝ ↦ a ^ 2) := by
  refine isBigO_sub_linear_of_hasDerivAt (f := fun y : ℝ ↦ Real.log (Real.Gamma y))
    (g := Real.digamma) (r := x / 2) (half_pos hx) ?_
    (differentiableAt_digamma_of_pos hx)
  intro y hy
  rw [abs_lt] at hy
  exact hasDerivAt_log_Gamma_eq_digamma (by linarith)

/-- First-order derivative of `Real.Gamma` at a positive real `x` in terms of `Real.digamma`:
$\Gamma'(x) = \Gamma(x) \psi(x)$. -/
theorem hasDerivAt_Gamma_eq_mul_digamma {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.Gamma (Real.Gamma x * Real.digamma x) x := by
  have hne := ne_neg_nat_of_pos hx
  have hd : HasDerivAt Real.Gamma (deriv Real.Gamma x) x :=
    (Real.differentiableAt_Gamma hne).hasDerivAt
  have h_eq : Real.Gamma x * Real.digamma x = deriv Real.Gamma x := by
    rw [Real.digamma_def, logDeriv_apply, mul_div_cancel₀ _ (Real.Gamma_ne_zero hne)]
  rwa [h_eq]

/-- Second-order Taylor remainder for $\Gamma(x + a)$ around $a = 0$ at $x > 0$:
$\Gamma(x + a) = \Gamma(x) + a \Gamma(x) \psi(x) + O(a^2)$. -/
theorem isBigO_Gamma_add_sub_linear {x : ℝ} (hx : 0 < x) :
    (fun a : ℝ ↦ Real.Gamma (x + a) - (Real.Gamma x + a * (Real.Gamma x * Real.digamma x)))
      =O[nhds 0] (fun a : ℝ ↦ a ^ 2) := by
  have hg_diff : DifferentiableAt ℝ (fun y : ℝ ↦ Real.Gamma y * Real.digamma y) x :=
    (Real.differentiableAt_Gamma (ne_neg_nat_of_pos hx)).mul (differentiableAt_digamma_of_pos hx)
  refine isBigO_sub_linear_of_hasDerivAt (f := Real.Gamma)
    (g := fun y : ℝ ↦ Real.Gamma y * Real.digamma y) (r := x / 2) (half_pos hx) ?_ hg_diff
  intro y hy
  rw [abs_lt] at hy
  exact hasDerivAt_Gamma_eq_mul_digamma (by linarith)

/-- First-order Taylor remainder for $\Gamma(x + a)$ as $a \to 0$ with $x > 0$:
$\Gamma(x + a) = \Gamma(x) + O(a)$. -/
theorem isBigO_Gamma_add_sub {x : ℝ} (hx : 0 < x) :
    (fun a : ℝ ↦ Real.Gamma (x + a) - Real.Gamma x) =O[nhds 0] (fun a : ℝ ↦ a) := by
  have hd : HasDerivAt (fun a : ℝ ↦ Real.Gamma (x + a))
      (Real.Gamma x * Real.digamma x) 0 := by
    have hx0 : HasDerivAt Real.Gamma (Real.Gamma x * Real.digamma x) (x + 0) := by
      simpa using hasDerivAt_Gamma_eq_mul_digamma hx
    simpa [add_comm] using hx0.comp_const_add x (0 : ℝ)
  simpa using hd.isBigO_sub

end DigammaAndGammaTaylor

section SmallAndLargeGammaQuotients

/-- Remainder term $\alpha \Gamma(\alpha) - (1 - \gamma \alpha)$ near $\alpha = 0^+$. -/
noncomputable def gammaOneRem (α : ℝ) : ℝ :=
  α * Real.Gamma α - (1 - Real.eulerMascheroniConstant * α)

/-- Unfolding lemma for `gammaOneRem`. -/
theorem gammaOneRem_def (α : ℝ) :
    gammaOneRem α = α * Real.Gamma α - (1 - Real.eulerMascheroniConstant * α) := by
  rfl

/-- Quadratic bound $\alpha \Gamma(\alpha) = 1 - \gamma \alpha + O(\alpha^2)$ as
$\alpha \to 0^+$. -/
theorem isBigO_gammaOneRem :
    gammaOneRem =O[nhdsWithin 0 (Set.Ioi 0)] (fun α : ℝ ↦ α ^ 2) := by
  have h1 := (isBigO_Gamma_add_sub_linear zero_lt_one).mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have h_eq : (fun a : ℝ ↦
      Real.Gamma (1 + a) - (Real.Gamma 1 + a * (Real.Gamma 1 * Real.digamma 1)))
        =ᶠ[nhdsWithin 0 (Set.Ioi 0)] gammaOneRem := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    rw [gammaOneRem_def, add_comm 1 α, Real.Gamma_add_one hα.ne',
      Real.Gamma_one, Real.digamma_one]
    ring
  exact h1.congr' h_eq EventuallyEq.rfl

/-- Laurent expansion $\Gamma(\alpha) = \alpha^{-1} - \gamma + O(\alpha)$ as $\alpha \to 0^+$. -/
theorem isBigO_Gamma_sub_inv_add_eulerMascheroni :
    (fun α : ℝ ↦ Real.Gamma α - (1 / α - Real.eulerMascheroniConstant))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun α : ℝ ↦ α) := by
  have hO := isBigO_gammaOneRem
  rw [Asymptotics.isBigO_iff] at hO ⊢
  obtain ⟨C, hC⟩ := hO
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with α hα_le (hα : 0 < α)
  have hne : α ≠ 0 := hα.ne'
  have hrel : Real.Gamma α - (1 / α - Real.eulerMascheroniConstant) = gammaOneRem α / α := by
    rw [gammaOneRem_def]
    field_simp
  rw [hrel, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hα, div_le_iff₀ hα]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos hα] at hα_le
  nlinarith

/-- Laurent constant term of $\Gamma(\alpha)$ near $\alpha = 0^+$:
$\Gamma(\alpha) - \alpha^{-1} \to -\gamma$ as $\alpha \to 0^+$. -/
theorem tendsto_Gamma_sub_inv_nhdsWithin_zero :
    Tendsto (fun α : ℝ ↦ Real.Gamma α - 1 / α)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-Real.eulerMascheroniConstant)) := by
  have hO := isBigO_Gamma_sub_inv_add_eulerMascheroni
  have hid : Tendsto (fun α : ℝ ↦ α) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h0 := hO.trans_tendsto hid
  have h_eq : ∀ α : ℝ,
      Real.Gamma α - 1 / α =
        (Real.Gamma α - (1 / α - Real.eulerMascheroniConstant)) -
          Real.eulerMascheroniConstant := fun α ↦ by ring
  simp_rw [h_eq]
  simpa using h0.sub tendsto_const_nhds

/-- Remainder term $\Gamma(k + \alpha) / k! - 1 / k$ for positive integer counts $k \ge 1$. -/
noncomputable def gammaShiftRem (k : ℕ) (α : ℝ) : ℝ :=
  Real.Gamma ((k : ℝ) + α) / (k.factorial : ℝ) - 1 / (k : ℝ)

/-- Unfolding lemma for `gammaShiftRem`. -/
theorem gammaShiftRem_def (k : ℕ) (α : ℝ) :
    gammaShiftRem k α = Real.Gamma ((k : ℝ) + α) / (k.factorial : ℝ) - 1 / (k : ℝ) := by
  rfl

/-- For every integer $k \ge 1$, $\Gamma(k + \alpha) / k! = 1 / k + O(\alpha)$ as $\alpha \to 0$. -/
theorem isBigO_gammaShiftRem {k : ℕ} (hk : 1 ≤ k) :
    gammaShiftRem k =O[nhds 0] (fun α : ℝ ↦ α) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hgam_k : (k.factorial : ℝ) = (k : ℝ) * Real.Gamma (k : ℝ) := by
    cases k with
    | zero => omega
    | succ m =>
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, Real.Gamma_nat_eq_factorial]
  have h_eq : gammaShiftRem k = fun α : ℝ ↦
      ((k.factorial : ℝ))⁻¹ * (Real.Gamma ((k : ℝ) + α) - Real.Gamma (k : ℝ)) := by
    ext α
    rw [gammaShiftRem_def, hgam_k]
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hgk_ne : Real.Gamma (k : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hk_pos).ne'
    field_simp
  rw [h_eq]
  exact (isBigO_Gamma_add_sub hk_pos).const_mul_left _

/-- Relative remainder $(\Gamma(r + z) / \Gamma(z)) / z^r - 1$ for large parameter
$z \to \infty$. -/
noncomputable def gammaLargeRem (r : ℕ) (z : ℝ) : ℝ :=
  (Real.Gamma ((r : ℝ) + z) / Real.Gamma z) / z ^ r - 1

/-- Unfolding lemma for `gammaLargeRem`. -/
theorem gammaLargeRem_def (r : ℕ) (z : ℝ) :
    gammaLargeRem r z = (Real.Gamma ((r : ℝ) + z) / Real.Gamma z) / z ^ r - 1 := by
  rfl

/-- Large-parameter asymptotic expansion for the Gamma quotient:
$(\Gamma(r + z) / \Gamma(z)) / z^r - 1 = O(1 / z)$ as $z \to \infty$. -/
theorem isBigO_gamma_add_nat_div_pow_sub_one (r : ℕ) :
    gammaLargeRem r =O[atTop] (fun z : ℝ ↦ 1 / z) := by
  induction r with
  | zero =>
    have h0 : gammaLargeRem 0 =ᶠ[atTop] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      simp [gammaLargeRem_def, (Real.Gamma_pos_of_pos hz).ne']
    exact (Asymptotics.isBigO_zero (fun z : ℝ ↦ 1 / z) atTop).congr' h0.symm EventuallyEq.rfl
  | succ m ih =>
    have h_decomp : gammaLargeRem (m + 1) =ᶠ[atTop]
        (fun z : ℝ ↦ gammaLargeRem m z * (1 + (m : ℝ) / z) + (m : ℝ) * (1 / z)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      have hmz_pos : 0 < (m : ℝ) + z := by positivity
      have h1 : (((m + 1 : ℕ) : ℝ) + z) = ((m : ℝ) + z) + 1 := by push_cast; ring
      rw [gammaLargeRem_def, gammaLargeRem_def, h1, Real.Gamma_add_one hmz_pos.ne', pow_succ]
      have hgz : Real.Gamma z ≠ 0 := (Real.Gamma_pos_of_pos hz).ne'
      field_simp
      ring
    have h_bdd : (fun z : ℝ ↦ 1 + (m : ℝ) / z) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
      have hlim : Tendsto (fun z : ℝ ↦ 1 + (m : ℝ) / z) atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
      exact hlim.isBigO_one ℝ
    have h1 : (fun z : ℝ ↦ gammaLargeRem m z * (1 + (m : ℝ) / z)) =O[atTop]
        (fun z : ℝ ↦ 1 / z) := by
      simpa only [mul_one] using ih.mul h_bdd
    have h2 : (fun z : ℝ ↦ (m : ℝ) * (1 / z)) =O[atTop] (fun z : ℝ ↦ 1 / z) :=
      (Asymptotics.isBigO_refl (fun z : ℝ ↦ 1 / z) atTop).const_mul_left (m : ℝ)
    exact (h1.add h2).congr' h_decomp.symm EventuallyEq.rfl

private lemma gamma_quotient_eq_prod {z : ℝ} (hz : 0 < z) (r : ℕ) :
    Real.Gamma ((r : ℝ) + z) / Real.Gamma z = ∏ s ∈ Finset.range r, (z + (s : ℝ)) := by
  induction r with
  | zero => simp [(Real.Gamma_pos_of_pos hz).ne']
  | succ m ih =>
    have hmz : 0 < (m : ℝ) + z := by positivity
    have h1 : (((m + 1 : ℕ) : ℝ) + z) = ((m : ℝ) + z) + 1 := by push_cast; ring
    rw [h1, Real.Gamma_add_one hmz.ne', Finset.prod_range_succ, ← ih]
    have hgz : Real.Gamma z ≠ 0 := (Real.Gamma_pos_of_pos hz).ne'
    field_simp
    ring

/-- For every integer $r \ge 1$, the swapped base-and-exponent expression $r^z$ fails to
approximate $\Gamma(r + z) / \Gamma(z)$ to order $O(1 / z)$ as $z \to \infty$. -/
theorem not_isBigO_gamma_quotient_swapped_pow {r : ℕ} (hr : 1 ≤ r) :
    ¬ ((fun z : ℝ ↦ Real.Gamma ((r : ℝ) + z) / Real.Gamma z - (r : ℝ) ^ z) =O[atTop]
        (fun z : ℝ ↦ 1 / z)) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨c, hc⟩ := hO
  rw [Filter.eventually_atTop] at hc
  obtain ⟨M, hM⟩ := hc
  have hc_nonneg : 0 ≤ |c| := abs_nonneg c
  by_cases hr1 : r = 1
  · subst hr1
    set z : ℝ := max M (max 2 (|c| + 2))
    have hzM : M ≤ z := le_max_left _ _
    have hz2 : 2 ≤ z := (le_max_left _ _).trans (le_max_right _ _)
    have hzc : |c| + 2 ≤ z := (le_max_right _ _).trans (le_max_right _ _)
    have hz_pos : 0 < z := by linarith
    have h_step := hM z hzM
    have hgam : Real.Gamma (((1 : ℕ) : ℝ) + z) / Real.Gamma z = z := by
      rw [gamma_quotient_eq_prod hz_pos 1]
      simp
    rw [hgam, Nat.cast_one, Real.one_rpow, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ z - 1),
      abs_of_pos (one_div_pos.mpr hz_pos)] at h_step
    have hc_le : c * (1 / z) ≤ |c| := by
      calc
        c * (1 / z) ≤ |c| * (1 / z) :=
          mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
        _ ≤ |c| * 1 := by
          gcongr
          rw [div_le_one hz_pos]
          linarith
        _ = |c| := mul_one _
    linarith
  · have hr_gt1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
    set L : ℝ := Real.log (r : ℝ)
    have hL_pos : 0 < L := Real.log_pos hr_gt1
    have hL_pow_pos : 0 < L ^ (r + 1) := pow_pos hL_pos _
    set K : ℝ := ((2 ^ r + |c| + 1) * ((r + 1).factorial : ℝ)) / L ^ (r + 1)
    set z : ℝ := max M (max (r : ℝ) (max 1 K))
    have hzM : M ≤ z := le_max_left _ _
    have hzr : (r : ℝ) ≤ z := (le_max_left _ _).trans (le_max_right _ _)
    have hz1 : 1 ≤ z := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hzK : K ≤ z := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hz_pos : 0 < z := by linarith
    have h_step := hM z hzM
    have hgam_eq := gamma_quotient_eq_prod hz_pos r
    have hrp_le : (∏ s ∈ Finset.range r, (z + (s : ℝ))) ≤ (2 : ℝ) ^ r * z ^ r := by
      calc
        (∏ s ∈ Finset.range r, (z + (s : ℝ))) ≤ ∏ _s ∈ Finset.range r, (2 * z) := by
          gcongr with s hs
          have hs_lt : (s : ℝ) ≤ (r : ℝ) :=
            Nat.cast_le.mpr (Nat.le_of_lt (Finset.mem_range.mp hs))
          linarith
        _ = (2 * z) ^ r := by simp
        _ = (2 : ℝ) ^ r * z ^ r := mul_pow 2 z r
    have hexp_ge : (2 ^ r + |c| + 1) * z ^ r ≤ (r : ℝ) ^ z := by
      have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
      rw [Real.rpow_def_of_pos hr_pos]
      have hLz_nonneg : 0 ≤ L * z := mul_nonneg hL_pos.le hz_pos.le
      have hpow_le := Real.pow_div_factorial_le_exp (L * z) hLz_nonneg (r + 1)
      have hKz : 2 ^ r + |c| + 1 ≤ (L ^ (r + 1) / ((r + 1).factorial : ℝ)) * z := by
        have h1 : K * L ^ (r + 1) ≤ z * L ^ (r + 1) :=
          mul_le_mul_of_nonneg_right hzK hL_pow_pos.le
        have hK_def : K * L ^ (r + 1) = (2 ^ r + |c| + 1) * ((r + 1).factorial : ℝ) :=
          div_mul_cancel₀ _ hL_pow_pos.ne'
        rw [hK_def] at h1
        have hfact_pos : (0 : ℝ) < ((r + 1).factorial : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos _)
        calc
          2 ^ r + |c| + 1 = ((2 ^ r + |c| + 1) * ((r + 1).factorial : ℝ)) /
              ((r + 1).factorial : ℝ) := (mul_div_cancel_right₀ _ hfact_pos.ne').symm
          _ ≤ (z * L ^ (r + 1)) / ((r + 1).factorial : ℝ) :=
            div_le_div_of_nonneg_right h1 hfact_pos.le
          _ = (L ^ (r + 1) / ((r + 1).factorial : ℝ)) * z := by ring
      calc
        (2 ^ r + |c| + 1) * z ^ r ≤
            ((L ^ (r + 1) / ((r + 1).factorial : ℝ)) * z) * z ^ r :=
          mul_le_mul_of_nonneg_right hKz (by positivity)
        _ = (L * z) ^ (r + 1) / ((r + 1).factorial : ℝ) := by
          rw [mul_pow, pow_succ]
          ring
        _ ≤ Real.exp (L * z) := hpow_le
    have hz_pow_ge1 : (1 : ℝ) ≤ z ^ r := one_le_pow₀ hz1
    have hdiff_ge : |c| + 1 ≤ (r : ℝ) ^ z - (∏ s ∈ Finset.range r, (z + (s : ℝ))) := by
      have h1 : (|c| + 1) * 1 ≤ (|c| + 1) * z ^ r :=
        mul_le_mul_of_nonneg_left hz_pow_ge1 (by positivity)
      linarith
    have hdiff_nonneg : 0 ≤ (r : ℝ) ^ z - (∏ s ∈ Finset.range r, (z + (s : ℝ))) := by linarith
    rw [hgam_eq, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_sub_comm, abs_of_nonneg hdiff_nonneg,
      abs_of_pos (one_div_pos.mpr hz_pos)] at h_step
    have hc_le : c * (1 / z) ≤ |c| := by
      calc
        c * (1 / z) ≤ |c| * (1 / z) :=
          mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
        _ ≤ |c| * 1 := by
          gcongr
          rw [div_le_one hz_pos]
          exact hz1
        _ = |c| := mul_one _
    linarith

end SmallAndLargeGammaQuotients

section BurstyBetaBinomialApproximation

/-- Exponential-indicator rewrite of the beta-binomial probability mass function for
$0 \le k \le n_j$, where $b = \mathbf{1}_{k > 0} \in \{0, 1\}$. -/
theorem betaBinomialPMF_eq_indicator_exp {α_i α_neg : ℝ} (ha : 0 < α_i) (hb : 0 < α_neg)
    {n_j k : ℕ} (hkn : k ≤ n_j) :
    let b : ℝ := if 0 < k then 1 else 0
    betaBinomialPMF n_j k α_i α_neg =
      ((n_j.factorial : ℝ) /
          (Real.exp (b * Real.log (k.factorial : ℝ)) * ((n_j - k).factorial : ℝ))) *
        (Real.Gamma (α_i + α_neg) / Real.Gamma ((n_j : ℝ) + (α_i + α_neg))) *
        Real.exp (b * Real.log (Real.Gamma ((k : ℝ) + α_i) / Real.Gamma α_i)) *
        (Real.Gamma (((n_j - k : ℕ) : ℝ) + α_neg) / Real.Gamma α_neg) := by
  intro b
  rw [betaBinomialPMF_eq_gamma ha hb hkn]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [b, (Real.Gamma_pos_of_pos ha).ne']
  · have hb1 : b = 1 := by simp [b, hk]
    have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hgam_pos : 0 < Real.Gamma ((k : ℝ) + α_i) / Real.Gamma α_i :=
      div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos ha)
    rw [hb1, one_mul, one_mul, Real.exp_log hfact_pos, Real.exp_log hgam_pos]

/-- Document-level exponential-indicator identity for `betaBinomialPMF` in terms of `docLen`,
`compCount`, and `btf`. -/
theorem betaBinomialPMF_doc_eq_indicator_exp {m d : ℕ} (n : Fin m → Fin d → ℕ)
    (i : Fin m) (j : Fin d) {α_i α_neg : ℝ} (ha : 0 < α_i) (hb : 0 < α_neg) :
    betaBinomialPMF (docLen n j) (n i j) α_i α_neg =
      (((docLen n j).factorial : ℝ) /
          (Real.exp ((btf n i j : ℝ) * Real.log ((n i j).factorial : ℝ)) *
            ((compCount n i j).factorial : ℝ))) *
        (Real.Gamma (α_i + α_neg) / Real.Gamma ((docLen n j : ℝ) + (α_i + α_neg))) *
        Real.exp ((btf n i j : ℝ) *
          Real.log (Real.Gamma ((n i j : ℝ) + α_i) / Real.Gamma α_i)) *
        (Real.Gamma ((compCount n i j : ℝ) + α_neg) / Real.Gamma α_neg) := by
  have hb_cast : (btf n i j : ℝ) = if 0 < n i j then 1 else 0 := by
    rw [btf_def]
    split_ifs <;> simp
  rw [compCount_def, hb_cast]
  exact betaBinomialPMF_eq_indicator_exp ha hb (tf_le_docLen n i j)

/-- Exact remainder-factored decomposition of `betaBinomialPMF` isolating the leading bursty-term
approximation and the four asymptotic remainders `gammaShiftRem`, `gammaOneRem`, and
`gammaLargeRem`:
$$\Pr(k \mid \boldsymbol{\alpha}) =
  \frac{n_j!}{(n_j - k)!}
  \left(\left(\frac{1}{k} + E_1(k, \alpha_i)\right)
    \frac{\alpha_i}{1 - \gamma \alpha_i + E_2(\alpha_i)}\right)^{b}
  \frac{\alpha_{\neg i}^{n_j - k} (1 + E_3(n_j - k, \alpha_{\neg i}))}
       {\alpha_{0i}^{n_j} (1 + E_3(n_j, \alpha_{0i}))}.$$ -/
theorem betaBinomialPMF_eq_special_case_exact {α_i α_neg : ℝ} (ha : 0 < α_i) (hb : 0 < α_neg)
    {n_j k : ℕ} (hkn : k ≤ n_j) :
    betaBinomialPMF n_j k α_i α_neg =
      ((n_j.factorial : ℝ) / ((n_j - k).factorial : ℝ)) *
        (((1 / (k : ℝ) + gammaShiftRem k α_i) *
            (α_i / (1 - Real.eulerMascheroniConstant * α_i + gammaOneRem α_i))) ^
          (if 0 < k then 1 else 0)) *
        ((α_neg ^ (n_j - k) * (1 + gammaLargeRem (n_j - k) α_neg)) /
          ((α_i + α_neg) ^ n_j * (1 + gammaLargeRem n_j (α_i + α_neg)))) := by
  have hab : 0 < α_i + α_neg := add_pos ha hb
  have hlarge_neg :
      α_neg ^ (n_j - k) * (1 + gammaLargeRem (n_j - k) α_neg) =
        Real.Gamma (((n_j - k : ℕ) : ℝ) + α_neg) / Real.Gamma α_neg := by
    rw [gammaLargeRem_def]
    have hb_pow : α_neg ^ (n_j - k) ≠ 0 := pow_ne_zero _ hb.ne'
    field_simp
    ring
  have hlarge_tot :
      (α_i + α_neg) ^ n_j * (1 + gammaLargeRem n_j (α_i + α_neg)) =
        Real.Gamma ((n_j : ℝ) + (α_i + α_neg)) / Real.Gamma (α_i + α_neg) := by
    rw [gammaLargeRem_def]
    have hab_pow : (α_i + α_neg) ^ n_j ≠ 0 := pow_ne_zero _ hab.ne'
    field_simp
    ring
  have hone_eq : 1 - Real.eulerMascheroniConstant * α_i + gammaOneRem α_i =
      α_i * Real.Gamma α_i := by
    rw [gammaOneRem_def]
    ring
  rw [betaBinomialPMF_eq_gamma ha hb hkn, hlarge_neg, hlarge_tot, hone_eq]
  have hga : Real.Gamma α_i ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hgb : Real.Gamma α_neg ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  have hgab : Real.Gamma (α_i + α_neg) ≠ 0 := (Real.Gamma_pos_of_pos hab).ne'
  have hgnab : Real.Gamma ((n_j : ℝ) + (α_i + α_neg)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [lt_self_iff_false, ↓reduceIte, pow_zero, mul_one, Nat.cast_zero, zero_add,
      Nat.factorial_zero, Nat.cast_one, one_mul]
    field_simp
  · simp only [hk, ↓reduceIte, pow_one]
    have hshift_eq : 1 / (k : ℝ) + gammaShiftRem k α_i =
        Real.Gamma ((k : ℝ) + α_i) / (k.factorial : ℝ) := by
      rw [gammaShiftRem_def]
      ring
    rw [hshift_eq]
    have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have ha_ne : α_i ≠ 0 := ha.ne'
    field_simp

/-- Approximate beta-binomial probability mass function:
$$\hat{p}_{\mathrm{approx}}(k \mid \alpha_i, \alpha_{\neg i}) =
  \frac{n_j!}{n_{\neg ij}!} \left(\frac{\alpha_i}{k}\right)^{b_{ij}}
  \frac{\alpha_{\neg i}^{n_{\neg ij}}}{\alpha_{0i}^{n_j}}.$$ -/
noncomputable def betaBinomialApproxPMF (n_j k : ℕ) (α_i α_neg : ℝ) : ℝ :=
  ((n_j.factorial : ℝ) / ((n_j - k).factorial : ℝ)) *
    ((α_i / (k : ℝ)) ^ (if 0 < k then 1 else 0)) *
    (α_neg ^ (n_j - k) / (α_i + α_neg) ^ n_j)

/-- Unfolding lemma for `betaBinomialApproxPMF`. -/
theorem betaBinomialApproxPMF_def (n_j k : ℕ) (α_i α_neg : ℝ) :
    betaBinomialApproxPMF n_j k α_i α_neg =
      ((n_j.factorial : ℝ) / ((n_j - k).factorial : ℝ)) *
        ((α_i / (k : ℝ)) ^ (if 0 < k then 1 else 0)) *
        (α_neg ^ (n_j - k) / (α_i + α_neg) ^ n_j) := by
  rfl

/-- Document-level expression of `betaBinomialApproxPMF` in terms of `docLen`, `compCount`,
and `btf`. -/
theorem betaBinomialApproxPMF_doc_eq {m d : ℕ} (n : Fin m → Fin d → ℕ)
    (i : Fin m) (j : Fin d) (α_i α_neg : ℝ) :
    betaBinomialApproxPMF (docLen n j) (n i j) α_i α_neg =
      (((docLen n j).factorial : ℝ) / ((compCount n i j).factorial : ℝ)) *
        ((α_i / (n i j : ℝ)) ^ btf n i j) *
        (α_neg ^ compCount n i j / (α_i + α_neg) ^ docLen n j) := by
  rw [betaBinomialApproxPMF_def, ← compCount_def, btf_def]

/-- When $k = 0$, `betaBinomialApproxPMF` simplifies to $\alpha_{\neg i}^{n_j} / \alpha_{0i}^{n_j}$
with zero dependence on division by `k`. -/
@[simp]
theorem betaBinomialApproxPMF_zero (n_j : ℕ) (α_i α_neg : ℝ) :
    betaBinomialApproxPMF n_j 0 α_i α_neg = α_neg ^ n_j / (α_i + α_neg) ^ n_j := by
  have hfn : (n_j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n_j)
  simp [betaBinomialApproxPMF_def, div_self hfn]

/-- When $k > 0$, `betaBinomialApproxPMF` evaluates the positive factor $\alpha_i / k$. -/
theorem betaBinomialApproxPMF_of_pos {n_j k : ℕ} (hk : 0 < k) (α_i α_neg : ℝ) :
    betaBinomialApproxPMF n_j k α_i α_neg =
      ((n_j.factorial : ℝ) / ((n_j - k).factorial : ℝ)) *
        (α_i / (k : ℝ)) * (α_neg ^ (n_j - k) / (α_i + α_neg) ^ n_j) := by
  simp [betaBinomialApproxPMF_def, hk]

private theorem gamma_shift_ratio_small_tendsto_one {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun α_i : ℝ ↦
        Real.Gamma ((k : ℝ) + α_i) / ((k.factorial : ℝ) * Real.Gamma α_i * (α_i / (k : ℝ))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have h_eq : ∀ᶠ α_i : ℝ in nhdsWithin 0 (Set.Ioi 0),
      Real.Gamma ((k : ℝ) + α_i) / ((k.factorial : ℝ) * Real.Gamma α_i * (α_i / (k : ℝ))) =
        Real.Gamma ((k : ℝ) + α_i) / (Real.Gamma (k : ℝ) * Real.Gamma (α_i + 1)) := by
    filter_upwards [self_mem_nhdsWithin] with α_i (hα : 0 < α_i)
    have hα_ne : α_i ≠ 0 := hα.ne'
    have hgam_k : (k.factorial : ℝ) = (k : ℝ) * Real.Gamma (k : ℝ) := by
      cases k with
      | zero => omega
      | succ m =>
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, Real.Gamma_nat_eq_factorial]
    rw [Real.Gamma_add_one hα_ne, hgam_k]
    field_simp
  rw [tendsto_congr' h_eq]
  have hcont_k : ContinuousAt (fun α_i : ℝ ↦ Real.Gamma ((k : ℝ) + α_i)) 0 := by
    refine (Real.differentiableAt_Gamma (ne_neg_nat_of_pos (by positivity))).continuousAt.comp
      (continuous_const.add continuous_id).continuousAt
  have hcont_1 : ContinuousAt (fun α_i : ℝ ↦ Real.Gamma (α_i + 1)) 0 := by
    refine (Real.differentiableAt_Gamma (ne_neg_nat_of_pos (by positivity))).continuousAt.comp
      (continuous_id.add continuous_const).continuousAt
  have hnum : Tendsto (fun α_i : ℝ ↦ Real.Gamma ((k : ℝ) + α_i))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.Gamma (k : ℝ))) := by
    simpa using hcont_k.tendsto.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun α_i : ℝ ↦ Real.Gamma (k : ℝ) * Real.Gamma (α_i + 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.Gamma (k : ℝ) * Real.Gamma 1)) := by
    simpa using (hcont_1.tendsto.mono_left nhdsWithin_le_nhds).const_mul (Real.Gamma (k : ℝ))
  have hden_ne : Real.Gamma (k : ℝ) * Real.Gamma 1 ≠ 0 := by
    rw [Real.Gamma_one, mul_one]
    exact (Real.Gamma_pos_of_pos hk_pos).ne'
  have hdiv := hnum.div hden hden_ne
  rw [Real.Gamma_one, mul_one, div_self (Real.Gamma_pos_of_pos hk_pos).ne'] at hdiv
  exact hdiv

/-- For any target count $0 \le k \le n_j$, the ratio of the exact beta-binomial probability mass
function to `betaBinomialApproxPMF` converges to `1` as $\alpha_i \to 0^+$ and
$\alpha_{\neg i} \to \infty$. -/
theorem betaBinomialPMF_div_approx_tendsto_one {n_j k : ℕ} (hle : k ≤ n_j) :
    Tendsto
      (fun p : ℝ × ℝ ↦
        betaBinomialPMF n_j k p.1 p.2 / betaBinomialApproxPMF n_j k p.1 p.2)
      (nhdsWithin 0 (Set.Ioi 0) ×ˢ atTop) (nhds 1) := by
  have h_eq : ∀ᶠ p : ℝ × ℝ in nhdsWithin 0 (Set.Ioi 0) ×ˢ atTop,
      betaBinomialPMF n_j k p.1 p.2 / betaBinomialApproxPMF n_j k p.1 p.2 =
        (if 0 < k then
            Real.Gamma ((k : ℝ) + p.1) / ((k.factorial : ℝ) * Real.Gamma p.1 * (p.1 / (k : ℝ)))
          else 1) *
          ((Real.Gamma (((n_j - k : ℕ) : ℝ) + p.2) / Real.Gamma p.2) / p.2 ^ (n_j - k)) *
          ((Real.Gamma ((n_j : ℝ) + (p.1 + p.2)) / Real.Gamma (p.1 + p.2)) /
            (p.1 + p.2) ^ n_j)⁻¹ := by
    have h1 : ∀ᶠ α_i : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < α_i := self_mem_nhdsWithin
    have h2 : ∀ᶠ α_neg : ℝ in atTop, 0 < α_neg := eventually_gt_atTop 0
    filter_upwards [h1.prod_mk h2] with ⟨α_i, α_neg⟩ ⟨ha, hb⟩
    have hab : 0 < α_i + α_neg := add_pos ha hb
    rw [betaBinomialPMF_eq_gamma ha hb hle, betaBinomialApproxPMF_def]
    have hg_b : Real.Gamma α_neg ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
    have hg_ab : Real.Gamma (α_i + α_neg) ≠ 0 := (Real.Gamma_pos_of_pos hab).ne'
    have hg_nab : Real.Gamma ((n_j : ℝ) + (α_i + α_neg)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hfact_n : (n_j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n_j)
    have hfact_nk : ((n_j - k).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n_j - k))
    have hb_pow : α_neg ^ (n_j - k) ≠ 0 := pow_ne_zero _ hb.ne'
    have hab_pow : (α_i + α_neg) ^ n_j ≠ 0 := pow_ne_zero _ hab.ne'
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [lt_self_iff_false, ↓reduceIte, Nat.cast_zero, zero_add, pow_zero, one_mul,
        Nat.factorial_zero, Nat.cast_one]
      have hg_a : Real.Gamma α_i ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
      field_simp
    · simp only [hk, ↓reduceIte, pow_one]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have hg_a : Real.Gamma α_i ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
      have hfact_k : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have ha_ne : α_i ≠ 0 := ha.ne'
      field_simp
  rw [tendsto_congr' h_eq]
  have h_term1 : Tendsto
      (fun p : ℝ × ℝ ↦
        if 0 < k then
          Real.Gamma ((k : ℝ) + p.1) / ((k.factorial : ℝ) * Real.Gamma p.1 * (p.1 / (k : ℝ)))
        else 1)
      (nhdsWithin 0 (Set.Ioi 0) ×ˢ atTop) (nhds 1) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · simp only [hk, ↓reduceIte]
      exact (gamma_shift_ratio_small_tendsto_one hk).comp tendsto_fst
  have h_term2 : Tendsto
      (fun p : ℝ × ℝ ↦
        (Real.Gamma (((n_j - k : ℕ) : ℝ) + p.2) / Real.Gamma p.2) / p.2 ^ (n_j - k))
      (nhdsWithin 0 (Set.Ioi 0) ×ˢ atTop) (nhds 1) :=
    (tendsto_gamma_add_nat_div_gamma_div_pow_atTop (n_j - k)).comp tendsto_snd
  have h_sum_atTop : Tendsto (fun p : ℝ × ℝ ↦ p.1 + p.2)
      (nhdsWithin 0 (Set.Ioi 0) ×ˢ (atTop : Filter ℝ)) atTop := by
    have h1 : ∀ᶠ α_i : ℝ in nhdsWithin 0 (Set.Ioi 0), (-1 : ℝ) ≤ α_i := by
      filter_upwards [self_mem_nhdsWithin] with α_i (hα : 0 < α_i)
      linarith
    have h2 : ∀ᶠ p : ℝ × ℝ in nhdsWithin 0 (Set.Ioi 0) ×ˢ (atTop : Filter ℝ),
        -1 + p.2 ≤ p.1 + p.2 := by
      filter_upwards [h1.prod_mk Filter.univ_mem] with ⟨α_i, α_neg⟩ ⟨hα, _⟩
      linarith
    exact tendsto_atTop_mono' (nhdsWithin 0 (Set.Ioi 0) ×ˢ (atTop : Filter ℝ)) h2
      (tendsto_atTop_add_const_left
        (nhdsWithin (0 : ℝ) (Set.Ioi 0) ×ˢ (atTop : Filter ℝ)) (-1 : ℝ) tendsto_snd)
  have h_term3 : Tendsto
      (fun p : ℝ × ℝ ↦
        ((Real.Gamma ((n_j : ℝ) + (p.1 + p.2)) / Real.Gamma (p.1 + p.2)) /
          (p.1 + p.2) ^ n_j)⁻¹)
      (nhdsWithin 0 (Set.Ioi 0) ×ˢ atTop) (nhds 1) := by
    simpa using ((tendsto_gamma_add_nat_div_gamma_div_pow_atTop n_j).comp h_sum_atTop).inv₀
      one_ne_zero
  simpa using (h_term1.mul h_term2).mul h_term3

/-- Document-level bursty-term approximation for a document `j` in a target-complement collection:
the ratio of $\Pr(n_{ij} \mid \boldsymbol{\alpha})$ to
$\frac{n_j!}{n_{\neg ij}!} (\frac{\alpha_i}{n_{ij}})^{b_{ij}}
\frac{\alpha_{\neg i}^{n_{\neg ij}}}{\alpha_{0i}^{n_j}}$ converges to `1` as $\alpha_i \to 0^+$
and $\alpha_{\neg i} \to \infty$. -/
theorem betaBinomialPMF_doc_div_approx_tendsto_one {m d : ℕ}
    (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) :
    Tendsto
      (fun p : ℝ × ℝ ↦
        betaBinomialPMF (docLen n j) (n i j) p.1 p.2 /
          ((((docLen n j).factorial : ℝ) / ((compCount n i j).factorial : ℝ)) *
            ((p.1 / (n i j : ℝ)) ^ btf n i j) *
            (p.2 ^ compCount n i j / (p.1 + p.2) ^ docLen n j)))
      (nhdsWithin 0 (Set.Ioi 0) ×ˢ atTop) (nhds 1) := by
  simp_rw [← betaBinomialApproxPMF_doc_eq]
  exact betaBinomialPMF_div_approx_tendsto_one (tf_le_docLen n i j)

/-- Collection-level asymptotic equivalence for a bag-of-words document collection: the ratio of
the exact beta-binomial collection likelihood $\prod_{j=1}^d \Pr(n_{ij} \mid \boldsymbol{\alpha})$
to $\prod_{j=1}^d \hat{p}_{\mathrm{approx}}(n_{ij} \mid \boldsymbol{\alpha})$ converges to `1` as
$\alpha_i \to 0^+$ and $\alpha_{\neg i} \to \infty$. -/
theorem prod_betaBinomialPMF_div_approx_tendsto_one {m d : ℕ}
    (n : Fin m → Fin d → ℕ) (i : Fin m) :
    Tendsto
      (fun p : ℝ × ℝ ↦
        (∏ j : Fin d, betaBinomialPMF (docLen n j) (n i j) p.1 p.2) /
          (∏ j : Fin d, betaBinomialApproxPMF (docLen n j) (n i j) p.1 p.2))
      (nhdsWithin 0 (Set.Ioi 0) ×ˢ atTop) (nhds 1) := by
  have h_finset : ∀ s : Finset (Fin d),
      Tendsto
        (fun p : ℝ × ℝ ↦
          (∏ j ∈ s, betaBinomialPMF (docLen n j) (n i j) p.1 p.2) /
            (∏ j ∈ s, betaBinomialApproxPMF (docLen n j) (n i j) p.1 p.2))
        (nhdsWithin 0 (Set.Ioi 0) ×ˢ atTop) (nhds 1) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert j s hj ih =>
      simp_rw [Finset.prod_insert hj, mul_div_mul_comm]
      simpa using (betaBinomialPMF_div_approx_tendsto_one (tf_le_docLen n i j)).mul ih
  exact h_finset Finset.univ

end BurstyBetaBinomialApproximation

end Papers.arxiv_2604_00672
