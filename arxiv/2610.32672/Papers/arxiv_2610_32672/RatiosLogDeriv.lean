module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SeungJu Lee, "The Hardy-Littlewood
   asymptotic for prime pairs of fixed even difference from a uniform zeta-ratios conjecture",
   arXiv:2610.32672, https://arxiv.org/abs/2610.32672. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32672.RatiosZeroFree

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Differentiated Zeta-Ratios Mean (`Lemma \ref{lem:logderivative}`, `(2.11)`--`(2.13)`)

Formalization of Section 2 (`\label{sec:ratios}`, equations `(2.11)`--`(2.13)`) of SeungJu Lee,
*The Hardy--Littlewood asymptotic for prime pairs of fixed even difference from a uniform
zeta-ratios conjecture* (`arXiv:2610.32672`):

1. **Arithmetic Dirichlet series & Euler product (`(2.11)`--`(2.12)`)**:
   `vonMangoldtSqDirichletSeries` (`D(z)`), `primePairEulerProduct` (`A(z)`), and
   `ratiosConstantFactor` (`C(z) = ζ(1 + z) ζ(1 - z) A(z)`), together with the shifted
   von Mangoldt Dirichlet series expansion (`(2.13)`).
2. **Differentiated zeta-ratios mean (`Lemma \ref{lem:logderivative}`, `(2.11)`)**:
   `exists_norm_logDeriv_mean_sub_le`, bounding
   `∫_0^U (ζ'/ζ)(1/2 + a + i t) (ζ'/ζ)(1/2 + b - i t) dt - U (D(a + b) + C(a + b))` by
   `C U^{ϑ + ε}` uniformly for `|a - η|, |b - η| ≤ 1/128`.

## Main definitions and theorems

- `Papers.«arxiv-2610.32672».vonMangoldtSqDirichletSeries`: `D(z) = ∑_{n ≥ 1} Λ(n)^2 / n^{1 + z}`.
- `Papers.«arxiv-2610.32672».primePairEulerProduct`: `A(z) = ∏_p (1 - (p^{-z} - 1)^2 / (p - 1)^2)`.
- `Papers.«arxiv-2610.32672».ratiosConstantFactor`: `C(z) = ζ(1 + z) ζ(1 - z) A(z)`.
- `Papers.«arxiv-2610.32672».exists_norm_logDeriv_mean_sub_le`:
  `Lemma \ref{lem:logderivative}` (`(2.11)`).

## Formalization notes

None.
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators ComplexOrder

namespace Papers.arxiv_2610_32672

private lemma ne_one_of_re_ne {s : ℂ} (hs : s.re ≠ 1) : s ≠ 1 := fun h ↦ hs (by simp [h])

private lemma summable_primes_rpow_neg {s : ℝ} (hs : 1 < s) :
    Summable (fun p : Nat.Primes ↦ ((p : ℕ) : ℝ) ^ (-s)) :=
  (Real.summable_nat_rpow.mpr (by linarith)).comp_injective Subtype.val_injective
private lemma prod_norm_le_prod {ι : Type*} (S : Finset ι) {f : ι → ℂ} {m : ι → ℝ}
    (hf : ∀ i ∈ S, ‖f i‖ ≤ m i) : ∏ i ∈ S, ‖f i‖ ≤ ∏ i ∈ S, m i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hf a (mem_insert_self a s)) (ih fun i hi ↦ hf i (mem_insert_of_mem hi))
        (prod_nonneg fun _ _ ↦ norm_nonneg _) ((norm_nonneg _).trans (hf a (mem_insert_self a s)))
private lemma norm_prime_cpow_le {p : Nat.Primes} {s : ℂ} {σ : ℝ} (hσ : σ ≤ s.re) :
    ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ ((p : ℕ) : ℝ) ^ (-σ) := by
  rw [show (((p : ℕ) : ℂ)) = (((p : ℕ) : ℝ) : ℂ) by simp,
    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr p.prop.pos), Complex.neg_re]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.prop.one_lt.le) (by linarith)
private lemma norm_prime_cpow_lt_one {p : Nat.Primes} {s : ℂ} (hs : 0 < s.re) :
    ‖((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
  rw [show (((p : ℕ) : ℂ)) = (((p : ℕ) : ℝ) : ℂ) by simp,
    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr p.prop.pos), Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by linarith)
private lemma one_sub_prime_cpow_ne_zero {p : Nat.Primes} {s : ℂ} (hs : 0 < s.re) :
    1 - ((p : ℕ) : ℂ) ^ (-s) ≠ 0 := fun h0 ↦
  (norm_prime_cpow_lt_one (p := p) hs).ne' (by rw [← sub_eq_zero.mp h0, norm_one])
private lemma one_fourth_le_norm_one_sub_prime_cpow {p : Nat.Primes} {s : ℂ}
    (hs : (127 / 128 : ℝ) ≤ s.re) : (1 / 4 : ℝ) ≤ ‖1 - ((p : ℕ) : ℂ) ^ (-s)‖ := by
  have hsq : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (3 / 4 : ℝ) ^ 2 := by
    rw [← Real.rpow_add (by norm_num), show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num,
      Real.rpow_neg_one]; norm_num
  have hnorm : ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ 3 / 4 := (norm_prime_cpow_le hs).trans
    ((Real.rpow_le_rpow_of_nonpos (by norm_num)
      (by exact_mod_cast p.prop.two_le : (2 : ℝ) ≤ (p : ℕ))
      (by norm_num : (-(127 / 128 : ℝ)) ≤ 0)).trans ((Real.rpow_le_rpow_of_exponent_le
      (by norm_num) (by norm_num : (-(127 / 128 : ℝ)) ≤ -(1 / 2))).trans (by
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(1 / 2 : ℝ))])))
  have htri := norm_add_le (1 - ((p : ℕ) : ℂ) ^ (-s)) (((p : ℕ) : ℂ) ^ (-s))
  rw [sub_add_cancel, norm_one] at htri; linarith
private lemma norm_ratioEulerFactor_sub_one_le {α β γ δ : ℂ} {σ : ℝ} (hσ : (127 / 128 : ℝ) ≤ σ)
    (hβγ : σ ≤ (1 + β + γ).re) (hαδ : σ ≤ (1 + α + δ).re) (hγδ : σ ≤ (1 + γ + δ).re)
    (p : Nat.Primes) : ‖ratioEulerFactor α β γ δ p - 1‖ ≤ 64 * ((p : ℕ) : ℝ) ^ (-2 * σ) := by
  rw [ratioEulerFactor_def]; dsimp only
  rw [show (-1 - β - γ : ℂ) = -(1 + β + γ) by ring, show (-1 - α - δ : ℂ) = -(1 + α + δ) by ring,
    show (-1 - γ - δ : ℂ) = -(1 + γ + δ) by ring]
  set u : ℂ := ((p : ℕ) : ℂ) ^ (-(1 + β + γ)); set v : ℂ := ((p : ℕ) : ℂ) ^ (-(1 + α + δ))
  set w : ℂ := ((p : ℕ) : ℂ) ^ (-(1 + γ + δ))
  have hu1 : 1 - u ≠ 0 := one_sub_prime_cpow_ne_zero (s := 1 + β + γ) (by linarith)
  have hv1 : 1 - v ≠ 0 := one_sub_prime_cpow_ne_zero (s := 1 + α + δ) (by linarith)
  rw [show ((1 - w) * (1 - u - v + w)) / ((1 - u) * (1 - v)) - 1 =
      (u * w + v * w - u * v - w ^ 2) / ((1 - u) * (1 - v)) by
        field_simp [hu1, hv1]; ring, norm_div, norm_mul]
  have hu : ‖u‖ ≤ ((p : ℕ) : ℝ) ^ (-σ) := norm_prime_cpow_le hβγ
  have hv : ‖v‖ ≤ ((p : ℕ) : ℝ) ^ (-σ) := norm_prime_cpow_le hαδ
  have hw : ‖w‖ ≤ ((p : ℕ) : ℝ) ^ (-σ) := norm_prime_cpow_le hγδ
  have hsq : ((p : ℕ) : ℝ) ^ (-σ) * ((p : ℕ) : ℝ) ^ (-σ) = ((p : ℕ) : ℝ) ^ (-2 * σ) := by
    rw [← Real.rpow_add (Nat.cast_pos.mpr p.prop.pos)]; ring_nf
  have hnum : ‖u * w + v * w - u * v - w ^ 2‖ ≤ 4 * ((p : ℕ) : ℝ) ^ (-2 * σ) := by
    have h1 := norm_sub_le (u * w + v * w - u * v) (w ^ 2)
    have h2 := norm_sub_le (u * w + v * w) (u * v); have h3 := norm_add_le (u * w) (v * w)
    have hnn := Real.rpow_nonneg (Nat.cast_nonneg (p : ℕ)) (-σ)
    have := mul_le_mul hu hw (norm_nonneg _) hnn; have := mul_le_mul hv hw (norm_nonneg _) hnn
    have := mul_le_mul hu hv (norm_nonneg _) hnn; have := mul_le_mul hw hw (norm_nonneg _) hnn
    simp only [norm_mul, sq] at h1 h2 h3 ⊢; linarith
  have hden : (1 / 16 : ℝ) ≤ ‖1 - u‖ * ‖1 - v‖ := by
    have := one_fourth_le_norm_one_sub_prime_cpow (p := p) (hσ.trans hβγ)
    have := one_fourth_le_norm_one_sub_prime_cpow (p := p) (hσ.trans hαδ); nlinarith
  exact (div_le_div₀ (by positivity) hnum (by norm_num) hden).trans_eq (by ring)


private lemma abs_re_sub_lt {z c : ℂ} {r : ℝ} (hz : z ∈ Metric.ball c r) : |z.re - c.re| < r :=
  (Complex.abs_re_le_norm (z - c)).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
private lemma eta_ball_re {c z : ℂ} {R : ℝ} (hc : c.re = eta) (hR : 2 * R ≤ 1 / 128)
    (hz : z ∈ Metric.ball c (2 * R)) : (7 / 128 : ℝ) < z.re ∧ z.re < 9 / 128 := by
  have h := abs_lt.mp (hc ▸ (abs_re_sub_lt hz).trans_le hR); rw [eta_def] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩
private lemma eta_closedBand_lo {z : ℂ} (hz : |z.re - eta| ≤ 1 / 128) : (3 / 64 : ℝ) ≤ z.re := by
  have := (abs_le.mp hz).1; rw [eta_def] at this; linarith
private lemma eta_closedBand_hi {z : ℂ} (hz : |z.re - eta| ≤ 1 / 128) : z.re ≤ 5 / 64 := by
  have := (abs_le.mp hz).2; rw [eta_def] at this; linarith
private lemma eta_re_bounds {c : ℂ} (hc : c.re = eta) : (3 / 64 : ℝ) ≤ c.re ∧ c.re ≤ 5 / 64 :=
  ⟨eta_closedBand_lo (by simp [hc]), eta_closedBand_hi (by simp [hc])⟩
private lemma mem_ball_of_cl {c z : ℂ} {R : ℝ} (hR : 0 < R) (hz : z ∈ Metric.closedBall c R) :
    z ∈ Metric.ball c (2 * R) := by rw [Metric.mem_closedBall] at hz; rw [Metric.mem_ball]; linarith
private lemma diffContOnCl_of_two_mul {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball c (2 * R))) : DiffContOnCl ℂ f (Metric.ball c R) :=
  ⟨hf.mono (Metric.ball_subset_ball (by linarith)), hf.continuousOn.mono
    (by rw [closure_ball _ hR.ne']; exact fun _ hz ↦ mem_ball_of_cl hR hz)⟩
private lemma evEq_ball {f g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (h : ∀ z ∈ Metric.ball c (2 * R), f z = g z) : f =ᶠ[𝓝 c] g := by
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity : 0 < 2 * R))]
    with z hz; exact h z hz
private lemma diffAt_ball {f : ℂ → ℂ} {c z : ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball c r)) (hz : z ∈ Metric.ball c r) :
    DifferentiableAt ℂ f z := (hf z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
private lemma add_ofReal_mul_I_ne_one {c : ℂ} (hc : c.re ≠ 1) (t : ℝ) : c + (t : ℂ) * I ≠ 1 :=
  ne_one_of_re_ne (by simpa using hc)
private lemma sub_ofReal_mul_I_ne_one {c : ℂ} (hc : c.re ≠ 1) (t : ℝ) : c - (t : ℂ) * I ≠ 1 :=
  ne_one_of_re_ne (by simpa using hc)
private lemma cont_zeta_add (c : ℂ) (hc : c.re ≠ 1) :
    Continuous (fun t : ℝ ↦ riemannZeta (c + (t : ℂ) * I)) :=
  differentiableOn_riemannZeta.continuousOn.comp_continuous (by fun_prop)
    (add_ofReal_mul_I_ne_one hc)
private lemma cont_zeta_sub (c : ℂ) (hc : c.re ≠ 1) :
    Continuous (fun t : ℝ ↦ riemannZeta (c - (t : ℂ) * I)) :=
  differentiableOn_riemannZeta.continuousOn.comp_continuous (by fun_prop)
    (sub_ofReal_mul_I_ne_one hc)
private lemma differentiableAt_logDeriv_zeta {s : ℂ} (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    DifferentiableAt ℂ (logDeriv riemannZeta) s :=
  ((differentiableOn_riemannZeta.deriv isOpen_ne).differentiableAt (isOpen_ne.mem_nhds hs1)).div
    (differentiableAt_riemannZeta hs1) hζ
private lemma hasDerivAt_const_add_add (c d z : ℂ) : HasDerivAt (fun w : ℂ ↦ c + w + d) 1 z := by
  simpa using ((hasDerivAt_id z).const_add c).add_const d
private lemma diffAt_cpow_shift {c : ℂ} (hc : c ≠ 0) {g : ℂ → ℂ} {g' z : ℂ}
    (hg : HasDerivAt g g' z) : DifferentiableAt ℂ (fun w ↦ c ^ g w) z :=
  (((hasDerivAt_id (g z)).const_cpow (Or.inl hc)).comp z hg).differentiableAt
private lemma continuousOn_uncurry_mul_div {U : Set ℂ} {a b : ℝ} {f₁ f₂ : ℂ × ℝ → ℂ} {g : ℝ → ℂ}
    (hf₁ : ContinuousOn f₁ (U ×ˢ Set.uIcc a b)) (hf₂ : ContinuousOn f₂ (U ×ˢ Set.uIcc a b))
    (hg : Continuous g) (hg0 : ∀ t, g t ≠ 0) :
    ContinuousOn (fun z t ↦ f₁ (z, t) * f₂ (z, t) / g t).uncurry (U ×ˢ Set.uIcc a b) :=
  fun p hp ↦ ((hf₁ p hp).mul (hf₂ p hp)).div
    ((hg.comp continuous_snd).continuousAt.continuousWithinAt) (hg0 p.2)


private lemma hasDerivAt_intervalIntegral_complex {U : Set ℂ} (hU : IsOpen U) {a b : ℝ}
    {F F' : ℂ → ℝ → ℂ} (hF_cont : ContinuousOn F.uncurry (U ×ˢ uIcc a b))
    (hF_deriv : ∀ z ∈ U, ∀ t ∈ uIcc a b, HasDerivAt (fun w ↦ F w t) (F' z t) z)
    (hF'_cont : ContinuousOn F'.uncurry (U ×ˢ uIcc a b)) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    HasDerivAt (fun z ↦ ∫ t in a..b, F z t) (∫ t in a..b, F' z₀ t) z₀ := by
  have hfderiv : ContinuousOn (fun p : ℂ × ℝ ↦ fderiv ℂ (fun w ↦ F w p.2) p.1) (U ×ˢ uIcc a b) :=
    (hF'_cont.smul (continuousOn_const (c := ContinuousLinearMap.id ℂ ℂ))).congr fun p hp ↦ by
      rw [(hF_deriv p.1 hp.1 p.2 hp.2).hasFDerivAt.fderiv]; ext; simp [Function.uncurry]
  have hd := (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
    (hU.mem_nhds hz₀) hF_cont (fun t ht z hz ↦
      (hF_deriv z hz t ht).differentiableAt.differentiableWithinAt) hfderiv).hasDerivAt
  have hint : IntervalIntegrable (fun t ↦ fderiv ℂ (fun w ↦ F w t) z₀) volume a b :=
    (hfderiv.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht ↦ ⟨hz₀, ht⟩)).intervalIntegrable
  have hval : (∫ t in a..b, fderiv ℂ (fun w ↦ F w t) z₀) 1 = ∫ t in a..b, F' z₀ t := by
    simp only [intervalIntegral, sub_apply, ContinuousLinearMap.integral_apply hint.1 1,
      ContinuousLinearMap.integral_apply hint.2 1]
    congr 1 <;> refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    · rw [(hF_deriv z₀ hz₀ t (uIoc_subset_uIcc (Ioc_subset_uIoc ht))).hasFDerivAt.fderiv]
      simp [ContinuousLinearMap.toSpanSingleton_apply]
    · rw [(hF_deriv z₀ hz₀ t (uIoc_subset_uIcc (Ioc_subset_uIoc' ht))).hasFDerivAt.fderiv]
      simp [ContinuousLinearMap.toSpanSingleton_apply]
  rwa [← hval]

private lemma hasDerivAt_zetaRatio_shift_integral {U_set : Set ℂ} (hU : IsOpen U_set) {U : ℝ}
    {g : ℂ → ℝ → ℂ} {k den : ℝ → ℂ} (hg_c : Continuous g.uncurry)
    (hg_d : ∀ z ∈ U_set, ∀ t, HasDerivAt (fun w ↦ g w t) 1 z)
    (hg_ne1 : ∀ z ∈ U_set, ∀ t, g z t ≠ 1) (hk : Continuous k)
    (hden_c : Continuous den) (hden_ne : ∀ t, den t ≠ 0) {z₀ : ℂ} (hz₀ : z₀ ∈ U_set) :
    HasDerivAt (fun z ↦ ∫ t in (0 : ℝ)..U, riemannZeta (g z t) * k t / den t)
      (∫ t in (0 : ℝ)..U, deriv riemannZeta (g z₀ t) * k t / den t) z₀ :=
  hasDerivAt_intervalIntegral_complex hU (F := fun z t ↦ riemannZeta (g z t) * k t / den t)
    (F' := fun z t ↦ deriv riemannZeta (g z t) * k t / den t)
    (continuousOn_uncurry_mul_div (differentiableOn_riemannZeta.continuousOn.comp
      hg_c.continuousOn fun p hp ↦ hg_ne1 p.1 hp.1 p.2)
      (hk.continuousOn.comp continuous_snd.continuousOn (fun _ _ ↦ mem_univ _)) hden_c hden_ne)
    (fun w hw t _ ↦ by simpa only [Function.comp_def, mul_one] using
      (((differentiableAt_riemannZeta (hg_ne1 w hw t)).hasDerivAt.comp w (hg_d w hw t)).mul_const
        (k t)).div_const (den t))
    (continuousOn_uncurry_mul_div ((differentiableOn_riemannZeta.deriv isOpen_ne).continuousOn.comp
      hg_c.continuousOn fun p hp ↦ hg_ne1 p.1 hp.1 p.2)
      (hk.continuousOn.comp continuous_snd.continuousOn (fun _ _ ↦ mem_univ _)) hden_c hden_ne)
    hz₀


/-! ### Section 5: Differentiated Two-Ratio Mean (`(2.11)`--`(2.13)`) -/

/-- The Dirichlet series `D(z) = ∑_{n ≥ 1} Λ(n)^2 / n^{1 + z}` in `(2.11)`. -/
@[expose] noncomputable def vonMangoldtSqDirichletSeries (z : ℂ) : ℂ :=
  ∑' n : ℕ, ((Λ n : ℂ) ^ 2) * (n : ℂ) ^ (-1 - z)

/-- Definitional unfolding of `vonMangoldtSqDirichletSeries`. -/
theorem vonMangoldtSqDirichletSeries_def (z : ℂ) :
    vonMangoldtSqDirichletSeries z = ∑' n : ℕ, ((Λ n : ℂ) ^ 2) * (n : ℂ) ^ (-1 - z) := rfl

/-- Local Euler factor `1 - (p^{-z} - 1)^2 / (p - 1)^2` at prime `p` of `A(z)` in `(2.12)`. -/
@[expose] noncomputable def primePairEulerFactor (z : ℂ) (p : Nat.Primes) : ℂ :=
  1 - (((p : ℕ) : ℂ) ^ (-z) - 1) ^ 2 / (((p : ℕ) : ℂ) - 1) ^ 2

/-- Definitional unfolding of `primePairEulerFactor`. -/
theorem primePairEulerFactor_def (z : ℂ) (p : Nat.Primes) : primePairEulerFactor z p =
      1 - (((p : ℕ) : ℂ) ^ (-z) - 1) ^ 2 / (((p : ℕ) : ℂ) - 1) ^ 2 := rfl

/-- The arithmetic Euler product `A(z) = ∏_p (1 - (p^{-z} - 1)^2 / (p - 1)^2)` in `(2.12)`. -/
@[expose] noncomputable def primePairEulerProduct (z : ℂ) : ℂ :=
  ∏' p : Nat.Primes, primePairEulerFactor z p

/-- Definitional unfolding of `primePairEulerProduct`. -/
theorem primePairEulerProduct_def (z : ℂ) :
    primePairEulerProduct z = ∏' p : Nat.Primes, primePairEulerFactor z p := rfl

/-- The arithmetic factor `C(z) = ζ(1 + z) ζ(1 - z) A(z)` in `(2.12)`. -/
@[expose] noncomputable def ratiosConstantFactor (z : ℂ) : ℂ :=
  riemannZeta (1 + z) * riemannZeta (1 - z) * primePairEulerProduct z

/-- Definitional unfolding of `ratiosConstantFactor`. -/
theorem ratiosConstantFactor_def (z : ℂ) :
    ratiosConstantFactor z = riemannZeta (1 + z) * riemannZeta (1 - z) * primePairEulerProduct z :=
  rfl

private lemma summable_vonMangoldt_mul_log_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ ↦ Λ n * Real.log n * (n : ℝ) ^ (-σ)) := by
  set δ : ℝ := (σ - 1) / 2; have hδ : 0 < δ := half_pos (sub_pos.mpr hσ)
  have hL : Summable (fun n : ℕ ↦ Λ n * (n : ℝ) ^ (-(1 + δ))) := by
    refine (ArithmeticFunction.LSeriesSummable_vonMangoldt
      (by simp; linarith : (1 : ℝ) < ((1 + δ : ℝ) : ℂ).re)).norm.congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn; · simp
    · rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)),
        ofReal_re, div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg n)]
  refine (hL.mul_left (1 / δ)).of_nonneg_of_le (fun n ↦
    mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_natCast_nonneg n))
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)) fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn; · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.log_le_rpow_div hn_pos.le hδ) ArithmeticFunction.vonMangoldt_nonneg)
      (by positivity)).trans_eq ?_
    rw [div_eq_mul_inv, mul_comm ((n : ℝ) ^ δ), ← mul_assoc, mul_assoc (Λ n * _),
      ← Real.rpow_add hn_pos, show δ + -σ = -(1 + δ) by dsimp only [δ]; ring]; ring

private lemma deriv_logDeriv_riemannZeta_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    deriv (logDeriv riemannZeta) s =
      ∑' n : ℕ, (Λ n : ℂ) * (Real.log n : ℂ) * ((n : ℝ) : ℂ) ^ (-s) := by
  set σ₀ : ℝ := (1 + s.re) / 2
  have hσ₀_gt1 : 1 < σ₀ := by dsimp only [σ₀]; linarith
  have hσ₀_lt : σ₀ < s.re := by dsimp only [σ₀]; linarith
  let F : ℕ → ℂ → ℂ := fun n w ↦ -LSeries.term (fun k ↦ (Λ k : ℂ)) w n
  let u : ℕ → ℝ := fun n ↦ ‖LSeries.term (fun k ↦ (Λ k : ℂ)) (σ₀ : ℂ) n‖
  have hu_sum : Summable u := (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa)).norm
  have hF_bd : ∀ (n : ℕ) (w : ℂ), w ∈ {z : ℂ | σ₀ < z.re} → ‖F n w‖ ≤ u n := fun n w hw ↦ by
    dsimp only [F, u]; rw [norm_neg]; rcases eq_or_ne n 0 with rfl | hn; · simp
    · simp only [LSeries.term_of_ne_zero hn, norm_div, show ((n : ℂ)) = ((n : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)), ofReal_re]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast Nat.one_le_of_lt (Nat.pos_of_ne_zero hn)) hw.le)
  have hF_eq : ∀ n (hn : n ≠ 0), (fun z : ℂ ↦ -LSeries.term (fun k ↦ (Λ k : ℂ)) z n) =
      fun z : ℂ ↦ -(Λ n : ℂ) * ((n : ℝ) : ℂ) ^ (-z) := fun n hn ↦ by
    ext z; rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv]; push_cast; rw [← Complex.cpow_neg]; ring
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) {z : ℂ | σ₀ < z.re} := fun n w _ ↦ by
    dsimp only [F]; rcases eq_or_ne n 0 with rfl | hn; · simp [differentiableWithinAt_const]
    · rw [hF_eq n hn]; exact ((diffAt_cpow_shift (Complex.ofReal_ne_zero.mpr
        (by positivity : (0 : ℝ) < n).ne')
        (hasDerivAt_id w).neg).const_mul _).differentiableWithinAt
  have hF_deriv : ∀ n : ℕ, deriv (F n) s =
      (Λ n : ℂ) * (Real.log n : ℂ) * ((n : ℝ) : ℂ) ^ (-s) := fun n ↦ by
    dsimp only [F]; rcases eq_or_ne n 0 with rfl | hn; · simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn); rw [hF_eq n hn]
      have hd := (((hasDerivAt_id (-s)).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hn_pos.ne'))).comp s
        (hasDerivAt_id s).neg |>.const_mul (-(Λ n : ℂ))).deriv
      rw [← Complex.ofReal_log hn_pos.le] at hd
      change deriv (fun z ↦ -(Λ n : ℂ) * ((n : ℝ) : ℂ) ^ (-z)) s = _ at hd
      rw [hd]; simp only [id_eq]; ring
  have hsum_d := Complex.hasSum_deriv_of_summable_norm hu_sum hF_diff
    (isOpen_lt continuous_const continuous_re) hF_bd hσ₀_lt
  simp_rw [hF_deriv] at hsum_d
  have hev : (fun w : ℂ ↦ ∑' n : ℕ, F n w) =ᶠ[𝓝 s] logDeriv riemannZeta := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hσ₀_lt] with w hw
    dsimp only [F]; rw [tsum_neg, show (∑' n : ℕ, LSeries.term (fun k ↦ (Λ k : ℂ)) w n) =
      LSeries (fun k ↦ (Λ k : ℂ)) w from rfl,
      ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (hσ₀_gt1.trans hw),
      logDeriv_apply]; ring
  rw [← hev.deriv_eq, hsum_d.tsum_eq]
private lemma prime_inv_sub_one_sq_eq_tsum {s : ℂ} (hs : 1 < s.re) (p : Nat.Primes) :
    ((Real.log (p : ℕ) : ℂ) / (((p : ℕ) : ℂ) ^ s - 1)) ^ 2 =
      ∑' k : ℕ, (k : ℂ) * (Real.log (p : ℕ) : ℂ) ^ 2 * (((p : ℕ) ^ (k + 1) : ℕ) : ℂ) ^ (-s) := by
  have hp_cast : (((p : ℕ) : ℂ)) = ((p : ℝ) : ℂ) := by push_cast; rfl
  set q : ℂ := ((p : ℕ) : ℂ) ^ (-s)
  have hq_norm : ‖q‖ < 1 := by simpa only [q] using norm_prime_cpow_lt_one (zero_lt_one.trans hs)
  have hq_val : ∑' m : ℕ, q ^ (m + 1) = (((p : ℕ) : ℂ) ^ s - 1)⁻¹ := by
    rw [show (∑' m : ℕ, q ^ (m + 1)) = q * ∑' m : ℕ, q ^ m by
        simp_rw [pow_succ']; exact tsum_mul_left, tsum_geometric_of_norm_lt_one hq_norm]
    have h1q : 1 - q ≠ 0 := by
      simpa only [q] using one_sub_prime_cpow_ne_zero (zero_lt_one.trans hs)
    have hq_inv : ((p : ℕ) : ℂ) ^ s = q⁻¹ := by dsimp only [q]; rw [Complex.cpow_neg, inv_inv]
    have hq_ne : q ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr p.prop.ne_zero))
    rw [hq_inv, ← div_eq_mul_inv, div_eq_iff h1q]; field_simp [hq_ne, (fun h0 ↦
      h1q (by rw [sub_eq_zero] at h0; rw [← inv_inv q, h0, inv_one, sub_self]) : q⁻¹ - 1 ≠ 0)]
  have hsq : (((p : ℕ) : ℂ) ^ s - 1)⁻¹ ^ 2 = ∑' k : ℕ, (k : ℂ) * q ^ (k + 1) := by
    rw [← hq_val, sq]; have hnorm_q : Summable (fun m : ℕ ↦ ‖q ^ (m + 1)‖) := by
      simp_rw [norm_pow]; exact ((summable_geometric_of_lt_one (norm_nonneg q) hq_norm).mul_left
        ‖q‖).congr fun m ↦ (pow_succ' ‖q‖ m).symm
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm_q hnorm_q]
    simp_rw [fun k : ℕ ↦ show (∑ ab ∈ antidiagonal k, q ^ (ab.1 + 1) * q ^ (ab.2 + 1)) =
        ((k + 1 : ℕ) : ℂ) * q ^ (k + 2) by
      rw [sum_eq_card_nsmul (b := q ^ (k + 2)) fun ab hab ↦ by
        rw [mem_antidiagonal] at hab; rw [← pow_add]; congr 1; omega,
        Nat.card_antidiagonal, nsmul_eq_mul]]
    have h1 : Summable (fun k : ℕ ↦ (k : ℝ) * ‖q‖ ^ k) :=
      (summable_pow_mul_geometric_of_norm_lt_one (k := 1) (r := ‖q‖)
        (by simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)] using hq_norm)).congr
        fun k ↦ by simp
    have hsumm : Summable (fun k : ℕ ↦ (k : ℂ) * q ^ (k + 1)) := Summable.of_norm
      ((h1.mul_left ‖q‖).congr fun k ↦ by
        simp only [norm_mul, Complex.norm_natCast, norm_pow, pow_succ']; ring)
    rw [hsumm.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_add]
  have hpow_nat : ∀ k : ℕ, (((p : ℕ) ^ (k + 1) : ℕ) : ℂ) ^ (-s) = q ^ (k + 1) := fun k ↦ by
    induction k with
    | zero => dsimp only [q]; rw [pow_one, pow_one]
    | succ k ih =>
        rw [show (((p : ℕ) ^ (k + 1 + 1) : ℕ) : ℂ) =
          ((((p : ℕ) ^ (k + 1) : ℕ) : ℝ) * ((p : ℕ) : ℝ) : ℂ) by
            rw [pow_succ, Nat.cast_mul]; push_cast; rfl,
          Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          show ((((p : ℕ) ^ (k + 1) : ℕ) : ℝ) : ℂ) = (((p : ℕ) ^ (k + 1) : ℕ) : ℂ) by simp,
          ih, ← hp_cast, ← pow_succ]
  rw [div_eq_mul_inv, mul_pow, hsq, ← tsum_mul_left]
  exact tsum_congr fun k ↦ by rw [hpow_nat k]; ring

private lemma deriv_logDeriv_riemannZeta_sub_tsum_prime_eq {s : ℂ} (hs : 1 < s.re) :
    deriv (logDeriv riemannZeta) s -
        ∑' p : Nat.Primes, ((Real.log (p : ℕ) : ℂ) / (((p : ℕ) : ℂ) ^ s - 1)) ^ 2 =
      vonMangoldtSqDirichletSeries (s - 1) := by
  let φ : Nat.Primes × ℕ → ℕ := fun pk ↦ (pk.1 : ℕ) ^ (pk.2 + 1)
  have hφ_inj : Function.Injective φ := fun ⟨p₁, k₁⟩ ⟨p₂, k₂⟩ h ↦ by
    have heq := Nat.Prime.pow_inj p₁.prop p₂.prop h; exact Prod.ext (Subtype.ext heq.1) heq.2
  let h_nat : ℕ → ℂ := fun n ↦ ((Λ n : ℂ) * (Real.log n : ℂ) - (Λ n : ℂ) ^ 2) * ((n : ℝ) : ℂ) ^ (-s)
  have hg_eq_hφ : ∀ pk : Nat.Primes × ℕ,
      (pk.2 : ℂ) * (Real.log (pk.1 : ℕ) : ℂ) ^ 2 * ((φ pk : ℕ) : ℂ) ^ (-s) = h_nat (φ pk) :=
    fun ⟨p, k⟩ ↦ by
      dsimp only [h_nat, φ]
      have hlogp : Real.log (((p : ℕ) ^ (k + 1) : ℕ) : ℝ) = (k + 1 : ℝ) * Real.log (p : ℕ) := by
        rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
      rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero k),
        ArithmeticFunction.vonMangoldt_apply_prime p.prop, hlogp]; push_cast; ring
  have hh_norm_sum : Summable (fun n : ℕ ↦ ‖h_nat n‖) := by
    refine ((summable_vonMangoldt_mul_log_rpow hs).mul_left 2).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn; · simp [h_nat]
    · have hΛ_le : Λ n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
      dsimp only [h_nat]; rw [norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)), neg_re]
      have ht := norm_sub_le ((Λ n : ℂ) * (Real.log n : ℂ)) ((Λ n : ℂ) ^ 2)
      simp only [norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Real.norm_of_nonneg (Real.log_natCast_nonneg n)] at ht
      calc ‖((Λ n : ℂ) * (Real.log n : ℂ) - (Λ n : ℂ) ^ 2)‖ * (n : ℝ) ^ (-s.re)
          ≤ (2 * (Λ n * Real.log n)) * (n : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right
              (by nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n), hΛ_le]) (by positivity)
        _ = 2 * (Λ n * Real.log n * (n : ℝ) ^ (-s.re)) := by ring
  have hg_sum : Summable (fun pk : Nat.Primes × ℕ ↦
      (pk.2 : ℂ) * (Real.log (pk.1 : ℕ) : ℂ) ^ 2 * ((φ pk : ℕ) : ℂ) ^ (-s)) :=
    Summable.of_norm (by simp_rw [hg_eq_hφ]; exact hh_norm_sum.comp_injective hφ_inj)
  have hprime_tsum :
      (∑' p : Nat.Primes, ((Real.log (p : ℕ) : ℂ) / (((p : ℕ) : ℂ) ^ s - 1)) ^ 2) =
        ∑' n : ℕ, h_nat n := by
    simp_rw [prime_inv_sub_one_sq_eq_tsum hs]; rw [← hg_sum.tsum_prod]; simp_rw [hg_eq_hφ]
    refine hφ_inj.tsum_eq fun n hn ↦ ?_; by_contra hmem
    have hnot_pp : ¬ IsPrimePow n := by
      rw [isPrimePow_nat_iff]; rintro ⟨p, m, hp, hm, rfl⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'; exact hmem ⟨⟨⟨p, hp⟩, k⟩, rfl⟩
    exact Function.mem_support.mp hn
      (by simp [h_nat, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot_pp])
  have h1_sum : Summable (fun n : ℕ ↦ (Λ n : ℂ) * (Real.log n : ℂ) * ((n : ℝ) : ℂ) ^ (-s)) :=
    Summable.of_norm ((summable_vonMangoldt_mul_log_rpow hs).congr fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn; · simp
      · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Real.norm_of_nonneg (Real.log_natCast_nonneg n),
          Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)), neg_re])
  rw [deriv_logDeriv_riemannZeta_eq_tsum hs, hprime_tsum, ← h1_sum.tsum_sub hh_norm_sum.of_norm,
    vonMangoldtSqDirichletSeries_def]
  exact tsum_congr fun n ↦ by
    dsimp only [h_nat]; rw [show -1 - (s - 1) = -s by ring]; push_cast; ring

private lemma integral_div_two_pi_cpow {U : ℝ} (hU : 0 ≤ U) {w : ℂ} (hw_lo : -1 < w.re) :
    (∫ t in (0 : ℝ)..U, ((t : ℂ) / (2 * (Real.pi : ℂ))) ^ w) =
      (2 * (Real.pi : ℂ)) ^ (-w) * ((U : ℂ) ^ (1 + w) / (1 + w)) := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hcongr : (∫ t in (0 : ℝ)..U, ((t : ℂ) / (2 * (Real.pi : ℂ))) ^ w) =
      ∫ t in (0 : ℝ)..U, (t : ℂ) ^ w * (2 * (Real.pi : ℂ)) ^ (-w) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
    rw [uIoc_of_le hU, Set.mem_Ioc] at ht
    have hlog_eq : Complex.log ((t : ℂ) / (2 * (Real.pi : ℂ))) =
        Complex.log (t : ℂ) - Complex.log (2 * (Real.pi : ℂ)) := by
      rw [show (t : ℂ) / (2 * (Real.pi : ℂ)) = (((t / (2 * Real.pi)) : ℝ) : ℂ) by push_cast; rfl,
        show (2 * (Real.pi : ℂ)) = (((2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_log (div_nonneg ht.1.le h2pi_pos.le), ← Complex.ofReal_log ht.1.le,
        ← Complex.ofReal_log h2pi_pos.le, Real.log_div ht.1.ne' h2pi_pos.ne', Complex.ofReal_sub]
    rw [Complex.cpow_def_of_ne_zero (div_ne_zero (Complex.ofReal_ne_zero.mpr ht.1.ne') h2pi_ne),
      hlog_eq, sub_mul, Complex.exp_sub, ← Complex.cpow_def_of_ne_zero h2pi_ne,
      ← Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.1.ne'), div_eq_mul_inv,
      ← Complex.cpow_neg]
  rw [hcongr, intervalIntegral.integral_mul_const, integral_cpow (Or.inl hw_lo),
    Complex.ofReal_zero, Complex.zero_cpow (fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith), sub_zero, add_comm w 1]; ring

private noncomputable def primeBoundTerm (c σ : ℝ) (p : Nat.Primes) : ℝ :=
  c * ((p : ℕ) : ℝ) ^ (-(2 * σ))

private lemma one_sub_prime_cpow_sub_ne_zero (p : Nat.Primes) {x y : ℂ}
    (h : 0 < (1 + x + y).re) : 1 - ((p : ℕ) : ℂ) ^ (-1 - x - y) ≠ 0 := by
  rw [show -1 - x - y = -(1 + x + y) by ring]; exact one_sub_prime_cpow_ne_zero h

private lemma hasDerivAt_prime_cpow_shift (p : Nat.Primes) (c z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ ((p : ℕ) : ℂ) ^ (-1 - w - c))
      (-(Real.log (p : ℕ) : ℂ) * ((p : ℕ) : ℂ) ^ (-1 - z - c)) z := by
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  have hcp := ((hasDerivAt_id (-1 - z - c)).const_cpow (Or.inl hp0)).comp z
    (by simpa using (((hasDerivAt_id z).const_sub (-1 : ℂ)).sub_const c) :
      HasDerivAt (fun w : ℂ ↦ -1 - w - c) (-1) z)
  change HasDerivAt (fun w : ℂ ↦ ((p : ℕ) : ℂ) ^ (-1 - w - c)) _ z at hcp
  rw [show (((p : ℕ) : ℂ)) = (((p : ℕ) : ℝ) : ℂ) by simp,
    ← Complex.ofReal_log (Nat.cast_nonneg (p : ℕ))] at hcp
  simpa [mul_comm, mul_left_comm, mul_assoc] using hcp

private lemma prime_mixedDeriv_term_eq (p : Nat.Primes) {z : ℂ} (hz : 1 < (1 + z).re) :
    -((-(Real.log (p : ℕ) : ℂ) * ((p : ℕ) : ℂ) ^ (-1 - z)) / (1 - ((p : ℕ) : ℂ) ^ (-1 - z)) *
      ((-(Real.log (p : ℕ) : ℂ) * ((p : ℕ) : ℂ) ^ (-1 - z)) / (1 - ((p : ℕ) : ℂ) ^ (-1 - z)))) =
      -((Real.log (p : ℕ) : ℂ) / (((p : ℕ) : ℂ) ^ (1 + z) - 1)) ^ 2 := by
  set P : ℂ := ((p : ℕ) : ℂ); have hP0 : P ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  have hinv : P ^ (-1 - z) = (P ^ (1 + z))⁻¹ := by
    rw [show -1 - z = -(1 + z) by ring, Complex.cpow_neg]
  have h1sub : 1 - P ^ (-1 - z) ≠ 0 := by
    rw [show -1 - z = -(1 + z) by ring]; exact one_sub_prime_cpow_ne_zero (zero_lt_one.trans hz)
  change -((-(Real.log (p : ℕ) : ℂ) * P ^ (-1 - z)) / (1 - P ^ (-1 - z)) *
    ((-(Real.log (p : ℕ) : ℂ) * P ^ (-1 - z)) / (1 - P ^ (-1 - z)))) =
    -((Real.log (p : ℕ) : ℂ) / (P ^ (1 + z) - 1)) ^ 2
  rw [hinv]; field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl hP0), h1sub, (fun h0 ↦
    h1sub (by rw [hinv, sub_eq_zero.mp h0, inv_one, sub_self]) : P ^ (1 + z) - 1 ≠ 0)]

private lemma norm_prime_shift_quot_le {a b w : ℂ} {σ : ℝ} (hσ : (127 / 128 : ℝ) ≤ σ)
    (hw : σ ≤ (1 + w + a).re) (hab : σ ≤ (1 + a + b).re) (p : Nat.Primes) :
    ‖(((p : ℕ) : ℂ) ^ (-1 - w - a) - ((p : ℕ) : ℂ) ^ (-1 - a - b)) /
      (1 - ((p : ℕ) : ℂ) ^ (-1 - w - a))‖ ≤ 8 * ((p : ℕ) : ℝ) ^ (-σ) := by
  have hv : ‖((p : ℕ) : ℂ) ^ (-1 - w - a)‖ ≤ ((p : ℕ) : ℝ) ^ (-σ) := by
    rw [show -1 - w - a = -(1 + w + a) by ring]; exact norm_prime_cpow_le (s := 1 + w + a) hw
  have hw' : ‖((p : ℕ) : ℂ) ^ (-1 - a - b)‖ ≤ ((p : ℕ) : ℝ) ^ (-σ) := by
    rw [show -1 - a - b = -(1 + a + b) by ring]; exact norm_prime_cpow_le (s := 1 + a + b) hab
  have hden : (1 / 4 : ℝ) ≤ ‖1 - ((p : ℕ) : ℂ) ^ (-1 - w - a)‖ := by
    rw [show -1 - w - a = -(1 + w + a) by ring]
    exact one_fourth_le_norm_one_sub_prime_cpow (s := 1 + w + a) (hσ.trans hw)
  have hnum : ‖((p : ℕ) : ℂ) ^ (-1 - w - a) - ((p : ℕ) : ℂ) ^ (-1 - a - b)‖ ≤
      2 * ((p : ℕ) : ℝ) ^ (-σ) := (norm_sub_le _ _).trans (by linarith)
  rw [norm_div]; exact (div_le_div₀ (by positivity) hnum (by norm_num) hden).trans_eq (by ring)

private lemma norm_prime_shift_quot_mul_const_le {a b w : ℂ} {σ C : ℝ} (hσ : (127 / 128 : ℝ) ≤ σ)
    (_hC : 0 ≤ C) (hw : σ ≤ (1 + w + b).re) (hab : σ ≤ (1 + a + b).re) (p : Nat.Primes)
    {c : ℂ} (hc : ‖c‖ ≤ C * ((p : ℕ) : ℝ) ^ (-σ)) :
    ‖-((((p : ℕ) : ℂ) ^ (-1 - w - b) - ((p : ℕ) : ℂ) ^ (-1 - a - b)) /
        (1 - ((p : ℕ) : ℂ) ^ (-1 - w - b))) * c‖ ≤ primeBoundTerm (8 * C) σ p := by
  rw [norm_mul, norm_neg, show (-1 - a - b : ℂ) = -1 - b - a by ring]
  have hsq : ((p : ℕ) : ℝ) ^ (-σ) * ((p : ℕ) : ℝ) ^ (-σ) = ((p : ℕ) : ℝ) ^ (-(2 * σ)) := by
    rw [← Real.rpow_add (Nat.cast_pos.mpr p.prop.pos)]; congr 1; ring
  refine (mul_le_mul (norm_prime_shift_quot_le (a := b) (b := a) hσ hw
    (by rwa [show 1 + b + a = 1 + a + b by ring]) p) hc (norm_nonneg _)
    (by positivity)).trans_eq ?_; dsimp only [primeBoundTerm]; rw [← hsq]; ring

private lemma hasDerivAt_prime_shift_quot {a b z : ℂ} {σ : ℝ} (hσ : 1 ≤ σ)
    (hz : σ ≤ (1 + z + a).re) (p : Nat.Primes) :
    HasDerivAt (fun w : ℂ ↦ (((p : ℕ) : ℂ) ^ (-1 - w - a) - ((p : ℕ) : ℂ) ^ (-1 - a - b)) /
        (1 - ((p : ℕ) : ℂ) ^ (-1 - w - a)))
      ((-(Real.log (p : ℕ) : ℂ) * ((p : ℕ) : ℂ) ^ (-1 - z - a)) *
        (1 - ((p : ℕ) : ℂ) ^ (-1 - a - b)) / (1 - ((p : ℕ) : ℂ) ^ (-1 - z - a)) ^ 2) z := by
  have h1u := one_sub_prime_cpow_sub_ne_zero p (lt_of_lt_of_le zero_lt_one (hσ.trans hz))
  convert ((hasDerivAt_prime_cpow_shift p a z).sub_const (((p : ℕ) : ℂ) ^ (-1 - a - b))).div
    ((hasDerivAt_prime_cpow_shift p a z).const_sub (1 : ℂ)) h1u using 1; field_simp [h1u]; ring

private lemma differentiableOn_finset_prod {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ} {U : Set ℂ}
    (hf : ∀ i ∈ S, DifferentiableOn ℂ (f i) U) : DifferentiableOn ℂ (fun w ↦ ∏ i ∈ S, f i w) U := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      exact ((hf a (mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (mem_insert_of_mem hi))).congr fun w _ ↦ by simp [Finset.prod_insert ha]

private lemma differentiableOn_tprod_one_add {U : Set ℂ} (hU : IsOpen U)
    {f : Nat.Primes → ℂ → ℂ} {m : Nat.Primes → ℝ} (hm : Summable m) (hm_nn : ∀ p, 0 ≤ m p)
    (hf_diff : ∀ p, DifferentiableOn ℂ (f p) U) (hf_bd : ∀ p w, w ∈ U → ‖f p w‖ ≤ m p) :
    DifferentiableOn ℂ (fun w ↦ ∏' p : Nat.Primes, (1 + f p w)) U := by
  have hM : Summable (fun S : Finset Nat.Primes ↦ ∏ p ∈ S, m p) :=
    summable_finsetProd_of_summable_norm (hm.congr fun p ↦ (Real.norm_of_nonneg (hm_nn p)).symm)
  let F : Finset Nat.Primes → ℂ → ℂ := fun S w ↦ ∏ p ∈ S, f p w
  have hF_bd : ∀ S w, w ∈ U → ‖F S w‖ ≤ ∏ p ∈ S, m p :=
    fun S w hw ↦ (Finset.norm_prod_le _ _).trans (prod_norm_le_prod S fun p _ ↦ hf_bd p w hw)
  have hP_eq : ∀ w ∈ U, (∏' p : Nat.Primes, (1 + f p w)) = ∑' S, F S w :=
    fun w hw ↦ tprod_one_add (hM.of_norm_bounded fun S ↦ hF_bd S w hw)
  exact (Complex.differentiableOn_tsum_of_summable_norm hM
    (fun S ↦ differentiableOn_finset_prod S fun p _ ↦ hf_diff p) hU hF_bd).congr hP_eq

private lemma hasDeriv_tprod_one_add_sub {U : Set ℂ} (hU : IsOpen U) {b : ℂ} (hb : b ∈ U)
    {g : Nat.Primes → ℂ} {h : Nat.Primes → ℂ → ℂ} {m : Nat.Primes → ℝ}
    (hm : Summable m) (hm_nn : ∀ p, 0 ≤ m p) (hh_diff : ∀ p, DifferentiableOn ℂ (h p) U)
    (hh_b : ∀ p, h p b = 0) (hf_bd : ∀ p β, β ∈ U → ‖-g p * h p β‖ ≤ m p) :
    DifferentiableOn ℂ (fun β ↦ ∏' p : Nat.Primes, (1 + -g p * h p β)) U ∧
    deriv (fun β ↦ ∏' p : Nat.Primes, (1 + -g p * h p β)) b =
      ∑' p : Nat.Primes, -g p * deriv (h p) b := by
  have hM_sum : Summable (fun S : Finset Nat.Primes ↦ ∏ p ∈ S, m p) :=
    summable_finsetProd_of_summable_norm (hm.congr fun p ↦ (Real.norm_of_nonneg (hm_nn p)).symm)
  let F : Finset Nat.Primes → ℂ → ℂ := fun S β ↦ ∏ p ∈ S, (-g p * h p β)
  have hF_diff : ∀ S, DifferentiableOn ℂ (F S) U :=
    fun S ↦ differentiableOn_finset_prod S fun p _ ↦ (hh_diff p).const_mul (-g p)
  have hF_bd : ∀ S β, β ∈ U → ‖F S β‖ ≤ ∏ p ∈ S, m p := fun S β hβ ↦
    (Finset.norm_prod_le _ _).trans (prod_norm_le_prod S fun p _ ↦ hf_bd p β hβ)
  have hP_eq : ∀ β ∈ U, (∏' p : Nat.Primes, (1 + -g p * h p β)) = ∑' S, F S β :=
    fun β hβ ↦ tprod_one_add (hM_sum.of_norm_bounded fun S ↦ hF_bd S β hβ)
  refine ⟨differentiableOn_tprod_one_add hU hm hm_nn
    (fun p ↦ (hh_diff p).const_mul (-g p)) hf_bd, ?_⟩
  rw [(eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hb, hP_eq⟩).deriv_eq,
    ← (Complex.hasSum_deriv_of_summable_norm hM_sum hF_diff hU hF_bd hb).tsum_eq]
  have hsingle : ∀ p : Nat.Primes, deriv (F {p}) b = -g p * deriv (h p) b := fun p ↦ by
    rw [show F {p} = fun β ↦ -g p * h p β from funext fun β ↦ by simp [F],
      deriv_const_mul _ ((hh_diff p b hb).differentiableAt (hU.mem_nhds hb))]
  refine tsum_eq_tsum_of_ne_zero_bij (fun p ↦ ({p.1} : Finset Nat.Primes))
    (fun p₁ p₂ hp ↦ Subtype.ext (singleton_inj.mp hp)) ?_ (fun p ↦ hsingle p.1)
  intro S hS; rw [Function.mem_support] at hS; have hcard1 : S.card = 1 := by
    by_contra hne; rcases eq_or_ne S ∅ with rfl | hne0; · exact hS (by simp [F])
    · obtain ⟨p₁, hp₁, p₂, hp₂, hp12⟩ := one_lt_card.mp (lt_of_le_of_ne
        (card_pos.mpr (nonempty_iff_ne_empty.mpr hne0)) (Ne.symm hne))
      have hmul := ((((hh_diff p₁).const_mul (-g p₁) b hb).differentiableAt
        (hU.mem_nhds hb)).hasDerivAt.mul ((hF_diff (S.erase p₁) b hb).differentiableAt
          (hU.mem_nhds hb)).hasDerivAt).congr_of_eventuallyEq (Eventually.of_forall
            fun β ↦ (mul_prod_erase S (fun i ↦ -g i * h i β) hp₁).symm)
      exact hS (by
        rw [hmul.deriv, hh_b p₁, mul_zero, zero_mul]; dsimp only [F]
        rw [prod_eq_zero (mem_erase.mpr ⟨hp12.symm, hp₂⟩) (by simp [hh_b p₂]), mul_zero, add_zero])
  obtain ⟨p, rfl⟩ := card_eq_one.mp hcard1; exact ⟨⟨p, fun hp0 ↦ hS (hsingle p ▸ hp0)⟩, rfl⟩

private noncomputable def primeShiftMulTerm (a b : ℂ) (c : Nat.Primes → ℂ)
    (p : Nat.Primes) (α : ℂ) : ℂ :=
  -((((p : ℕ) : ℂ) ^ (-1 - α - b) - ((p : ℕ) : ℂ) ^ (-1 - a - b)) /
    (1 - ((p : ℕ) : ℂ) ^ (-1 - α - b))) * c p

private lemma hasDeriv_ratioEulerProduct_snd {a b : ℂ} {R : ℝ}
    (ha_lo : (3 / 64 : ℝ) ≤ a.re) (hb_lo : (3 / 64 : ℝ) ≤ b.re)
    (hR_pos : 0 < R) (hR_le : 2 * R ≤ 1 / 128) {α : ℂ} (hα : α ∈ ball a (2 * R)) :
    DifferentiableOn ℂ (fun β ↦ ratioEulerProduct α β a b) (ball b (2 * R)) ∧
    deriv (fun β ↦ ratioEulerProduct α β a b) b = ∑' p : Nat.Primes, primeShiftMulTerm a b
        (fun q ↦ (-(Real.log (q : ℕ) : ℂ) * ((q : ℕ) : ℂ) ^ (-1 - b - a)) /
          (1 - ((q : ℕ) : ℂ) ^ (-1 - b - a))) p α := by
  have hα_re : (139 / 128 : ℝ) ≤ (1 + α + b).re := by
    have := (abs_lt.mp (abs_re_sub_lt hα)).1; simp only [add_re, one_re]; linarith
  have hβ_re : ∀ β ∈ ball b (2 * R), (139 / 128 : ℝ) ≤ (1 + β + a).re := fun β hβ ↦ by
    have := (abs_lt.mp (abs_re_sub_lt hβ)).1; simp only [add_re, one_re]; linarith
  have hab_re : (139 / 128 : ℝ) ≤ (1 + a + b).re := by simp only [add_re, one_re]; linarith
  let g_p : Nat.Primes → ℂ := fun p ↦ (((p : ℕ) : ℂ) ^ (-1 - α - b) -
    ((p : ℕ) : ℂ) ^ (-1 - a - b)) / (1 - ((p : ℕ) : ℂ) ^ (-1 - α - b))
  let h : Nat.Primes → ℂ → ℂ := fun p β ↦ (((p : ℕ) : ℂ) ^ (-1 - β - a) -
    ((p : ℕ) : ℂ) ^ (-1 - a - b)) / (1 - ((p : ℕ) : ℂ) ^ (-1 - β - a))
  have hmain := hasDeriv_tprod_one_add_sub isOpen_ball (mem_ball_self (by positivity))
    ((summable_primes_rpow_neg (by norm_num)).mul_left _)
    (fun p ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (fun p β hβ ↦ (hasDerivAt_prime_shift_quot (by norm_num)
      (hβ_re β hβ) p).differentiableAt.differentiableWithinAt)
    (fun p ↦ by rw [show -1 - b - a = -1 - a - b by ring, sub_self, zero_div])
    (fun p β hβ ↦ norm_prime_shift_quot_mul_const_le (w := α) (by norm_num) (by norm_num)
      hα_re hab_re p (norm_prime_shift_quot_le (w := β) (by norm_num) (hβ_re β hβ) hab_re p))
  have hP_eq : ∀ β ∈ ball b (2 * R),
      ratioEulerProduct α β a b = ∏' p : Nat.Primes, (1 + -g_p p * h p β) := fun β hβ ↦ by
    rw [ratioEulerProduct_def]; refine tprod_congr fun p ↦ ?_; rw [ratioEulerFactor_def]
    dsimp only [g_p, h]
    have hg_den : 1 - ((p : ℕ) : ℂ) ^ (-1 - α - b) ≠ 0 :=
      one_sub_prime_cpow_sub_ne_zero p (by linarith [hα_re])
    have hh_den : 1 - ((p : ℕ) : ℂ) ^ (-1 - β - a) ≠ 0 :=
      one_sub_prime_cpow_sub_ne_zero p (by linarith [hβ_re β hβ])
    field_simp [hg_den, hh_den]; ring
  refine ⟨hmain.1.congr hP_eq, ?_⟩
  rw [(evEq_ball hR_pos hP_eq).deriv_eq, hmain.2]; refine tsum_congr fun p ↦ ?_
  dsimp only [primeShiftMulTerm, g_p, h]
  have hba_re : (139 / 128 : ℝ) ≤ (1 + b + a).re := by
    rw [show 1 + b + a = 1 + a + b by ring]; exact hab_re
  rw [(hasDerivAt_prime_shift_quot (by linarith [hab_re]) hba_re p).deriv,
    show -1 - a - b = -1 - b - a by ring, sq, mul_div_mul_right _ _
      (one_sub_prime_cpow_sub_ne_zero p (by simp only [add_re, one_re] at hab_re ⊢; linarith))]

private lemma hasMixedDeriv_ratioEulerProduct {a b : ℂ} {R : ℝ}
    (ha_lo : (3 / 64 : ℝ) ≤ a.re) (hb_lo : (3 / 64 : ℝ) ≤ b.re)
    (hR_pos : 0 < R) (hR_le : 2 * R ≤ 1 / 128) :
    (∀ α ∈ ball a (2 * R),
      DifferentiableOn ℂ (fun β ↦ ratioEulerProduct α β a b) (ball b (2 * R))) ∧
    DifferentiableOn ℂ (fun α ↦ deriv (fun β ↦ ratioEulerProduct α β a b) b) (ball a (2 * R)) ∧
    deriv (fun α ↦ deriv (fun β ↦ ratioEulerProduct α β a b) b) a = - ∑' p : Nat.Primes,
        ((Real.log (p : ℕ) : ℂ) / (((p : ℕ) : ℂ) ^ (1 + a + b) - 1)) ^ 2 := by
  let U_α := ball a (2 * R); have ha₀ : a ∈ U_α := mem_ball_self (by positivity)
  have hα_re : ∀ α ∈ U_α, (139 / 128 : ℝ) ≤ (1 + α + b).re := fun α hα ↦ by
    have := (abs_lt.mp (abs_re_sub_lt hα)).1; simp only [add_re, one_re]; linarith
  have hab_re : (139 / 128 : ℝ) ≤ (1 + a + b).re := by simp only [add_re, one_re]; linarith
  let c_p : Nat.Primes → ℂ := fun p ↦
    (-(Real.log (p : ℕ) : ℂ) * ((p : ℕ) : ℂ) ^ (-1 - b - a)) / (1 - ((p : ℕ) : ℂ) ^ (-1 - b - a))
  have hGp_hd : ∀ p, ∀ α ∈ U_α, HasDerivAt (primeShiftMulTerm a b c_p p)
      (-((-(Real.log (p : ℕ) : ℂ) * ((p : ℕ) : ℂ) ^ (-1 - α - b)) *
        (1 - ((p : ℕ) : ℂ) ^ (-1 - b - a)) / (1 - ((p : ℕ) : ℂ) ^ (-1 - α - b)) ^ 2) * c_p p) α :=
    fun p α hα ↦ ((hasDerivAt_prime_shift_quot (a := b) (b := a) (z := α) (by norm_num) (hα_re α hα)
      p).neg.mul_const (c_p p)).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
        dsimp only [primeShiftMulTerm, Pi.neg_apply]; rw [show -1 - b - a = -1 - a - b by ring])
  have hc_bd : ∀ p : Nat.Primes, ‖c_p p‖ ≤ (512 / 11 : ℝ) * ((p : ℕ) : ℝ) ^ (-(1 : ℝ)) := fun p ↦ by
    dsimp only [c_p]; rw [norm_div, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_natCast_nonneg _), show -1 - b - a = -(1 + a + b) by ring]
    refine (div_le_div₀ (by positivity) (mul_le_mul
      (Real.log_le_rpow_div (Nat.cast_nonneg (p : ℕ)) (by norm_num : (0 : ℝ) < 11 / 128))
      (norm_prime_cpow_le hab_re) (norm_nonneg _) (by positivity)) (by norm_num)
      (one_fourth_le_norm_one_sub_prime_cpow (p := p) (s := 1 + a + b) (by linarith))).trans_eq ?_
    rw [← show ((p : ℕ) : ℝ) ^ (11 / 128 : ℝ) * ((p : ℕ) : ℝ) ^ (-(139 / 128 : ℝ)) =
      ((p : ℕ) : ℝ) ^ (-(1 : ℝ)) by rw [← Real.rpow_add (Nat.cast_pos.mpr p.prop.pos)]; norm_num]
    ring
  have hM : Summable (primeBoundTerm (8 * (512 / 11)) 1) :=
    (summable_primes_rpow_neg (by norm_num)).mul_left _
  have hGp_diff : ∀ p, DifferentiableOn ℂ (primeShiftMulTerm a b c_p p) U_α :=
    fun p α hα ↦ (hGp_hd p α hα).differentiableAt.differentiableWithinAt
  have hGp_bd : ∀ p α, α ∈ U_α →
      ‖primeShiftMulTerm a b c_p p α‖ ≤ primeBoundTerm (8 * (512 / 11)) 1 p := fun p α hα ↦
    norm_prime_shift_quot_mul_const_le (σ := 1) (C := 512 / 11) (w := α) (by norm_num)
      (by positivity) (by linarith [hα_re α hα]) (by linarith) p (hc_bd p)
  have hsnd := fun α (hα : α ∈ U_α) ↦ hasDeriv_ratioEulerProduct_snd ha_lo hb_lo hR_pos hR_le hα
  refine ⟨fun α hα ↦ (hsnd α hα).1,
    (Complex.differentiableOn_tsum_of_summable_norm hM hGp_diff isOpen_ball hGp_bd).congr
      fun α hα ↦ (hsnd α hα).2, ?_⟩
  rw [(evEq_ball hR_pos fun α hα ↦ (hsnd α hα).2).deriv_eq,
    ← (Complex.hasSum_deriv_of_summable_norm hM hGp_diff isOpen_ball hGp_bd ha₀).tsum_eq,
    ← tsum_neg]
  refine tsum_congr fun p ↦ ?_
  have h_eq := prime_mixedDeriv_term_eq p (by rw [show 1 + (a + b) = 1 + a + b by ring]; linarith)
  rw [(hGp_hd p a ha₀).deriv, show -1 - b - a = -1 - a - b by ring, sq,
    mul_div_mul_right _ _ (one_sub_prime_cpow_sub_ne_zero p (by linarith))]; dsimp only [c_p]
  rw [show -1 - b - a = -1 - (a + b) by ring, show -1 - a - b = -1 - (a + b) by ring]
  exact (neg_mul _ _).trans (h_eq.trans (by rw [← add_assoc (1 : ℂ) a b]))

private lemma differentiableOn_ratioEulerProduct_of_shifts {U : Set ℂ} (hU : IsOpen U) {a b : ℂ}
    {γ₁ γ₂ : ℂ → ℂ} (hγ₁ : DifferentiableOn ℂ γ₁ U) (hγ₂ : DifferentiableOn ℂ γ₂ U)
    (h1 : ∀ w ∈ U, (127 / 128 : ℝ) ≤ (1 + γ₂ w + a).re)
    (h2 : ∀ w ∈ U, (127 / 128 : ℝ) ≤ (1 + γ₁ w + b).re)
    (h3 : (127 / 128 : ℝ) ≤ (1 + a + b).re) :
    DifferentiableOn ℂ (fun w ↦ ratioEulerProduct (γ₁ w) (γ₂ w) a b) U := by
  have hf_diff : ∀ p, DifferentiableOn ℂ (fun w ↦ ratioEulerFactor (γ₁ w) (γ₂ w) a b p - 1) U :=
    fun p w hw ↦ by
      have hp0 : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
      let c : ℂ := ((p : ℕ) : ℂ) ^ (-1 - a - b)
      have hdv := diffAt_cpow_shift hp0
        (((hγ₁ w hw).differentiableAt (hU.mem_nhds hw)).hasDerivAt.const_sub (-1) |>.sub_const b)
      have hu := (diffAt_cpow_shift hp0 (((hγ₂ w hw).differentiableAt
        (hU.mem_nhds hw)).hasDerivAt.const_sub (-1) |>.sub_const a)).const_sub (1 : ℂ)
      exact ((((((hu.sub hdv).add_const c).const_mul (1 - c)).div
        (hu.mul (hdv.const_sub (1 : ℂ)))
        (mul_ne_zero (one_sub_prime_cpow_sub_ne_zero p (by linarith [h1 w hw]))
          (one_sub_prime_cpow_sub_ne_zero p (by linarith [h2 w hw])))).sub_const
        (1 : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
          rw [ratioEulerFactor_def]; rfl)).differentiableWithinAt
  exact (differentiableOn_tprod_one_add hU
    ((summable_primes_rpow_neg (s := 2 * (127 / 128 : ℝ)) (by norm_num)).mul_left (64 : ℝ))
    (fun _ ↦ by positivity) hf_diff (fun p w hw ↦
      (norm_ratioEulerFactor_sub_one_le (by norm_num) (h1 w hw) (h2 w hw) h3 p).trans_eq
        (by norm_num))).congr fun w _ ↦ by
    rw [ratioEulerProduct_def]; exact tprod_congr fun p ↦ (add_sub_cancel 1 _).symm

private lemma deriv_mul_of_diffOn_ball {f g : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (ball c r)) (hg : DifferentiableOn ℂ g (ball c r))
    (hc : c ∈ ball c r) : deriv (fun w ↦ f w * g w) c = deriv f c * g c + f c * deriv g c :=
  ((diffAt_ball hf hc).hasDerivAt.mul (diffAt_ball hg hc).hasDerivAt).deriv

private lemma deriv_invRiemannZetaCont_one_sub_add (a : ℂ) :
    deriv (fun w : ℂ ↦ invRiemannZetaCont (1 - w + a)) a = -1 := by
  have hmul := ((hasDerivAt_id (1 : ℂ)).sub_const 1).mul
    ((differentiable_riemannZeta₁.differentiableAt.hasDerivAt (x := (1 : ℂ))).inv
      (by rw [riemannZeta₁_one]; exact one_ne_zero))
  simp only [id_eq, sub_self, zero_mul, add_zero, one_mul, Pi.inv_apply, riemannZeta₁_one,
    inv_one] at hmul
  have hbase : HasDerivAt invRiemannZetaCont 1 (1 - a + a) := by
    rw [show (1 : ℂ) - a + a = 1 by ring]
    exact hmul.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
      rw [invRiemannZetaCont_def, div_eq_mul_inv]; rfl)
  rw [show (fun w : ℂ ↦ invRiemannZetaCont (1 - w + a)) =
      (invRiemannZetaCont ∘ fun w : ℂ ↦ 1 - w + a) from rfl,
    (HasDerivAt.comp (h := fun w : ℂ ↦ 1 - w + a) a hbase
      (by simpa using ((hasDerivAt_id a).const_sub 1).add_const a :
        HasDerivAt (fun w : ℂ ↦ 1 - w + a) (-1) a)).deriv]; ring

private lemma hasMixedDeriv_ratioMainFactor {a b : ℂ} {R : ℝ}
    (ha_re : a.re = eta) (hb_re : b.re = eta) (hR_pos : 0 < R) (hR_le : 2 * R ≤ 1 / 128) :
    (∀ α ∈ ball a (2 * R), DifferentiableOn ℂ (fun β ↦ ratioMainFactor α β a b) (ball b (2 * R))) ∧
    DifferentiableOn ℂ (fun α ↦ deriv (fun β ↦ ratioMainFactor α β a b) b) (ball a (2 * R)) ∧
    deriv (fun α ↦ deriv (fun β ↦ ratioMainFactor α β a b) b) a =
      vonMangoldtSqDirichletSeries (a + b) := by
  let U_α := ball a (2 * R); let U_β := ball b (2 * R)
  have ha₀ : a ∈ U_α := mem_ball_self (by positivity)
  have hb₀ : b ∈ U_β := mem_ball_self (by positivity)
  obtain ⟨hP_β_diff, hP_α_diff, hP_mixed⟩ := hasMixedDeriv_ratioEulerProduct
    (by rw [ha_re, eta_def]; norm_num) (by rw [hb_re, eta_def]; norm_num) hR_pos hR_le
  have h1αb : ∀ α ∈ U_α, 1 < (1 + α + b).re := fun α hα ↦ by
    have := (eta_ball_re ha_re hR_le hα).1; simp [hb_re, eta_def] at *; linarith
  have h1aβ : ∀ β ∈ U_β, 1 < (1 + a + β).re := fun β hβ ↦ by
    have := (eta_ball_re hb_re hR_le hβ).1; simp [ha_re, eta_def] at *; linarith
  let K₂ : ℂ → ℂ := fun β ↦ riemannZeta (1 + a + b) * (riemannZeta (1 + β + a))⁻¹
  have hK₂_diff : DifferentiableOn ℂ K₂ U_β := fun β hβ ↦ by
    have hre : 1 < (1 + β + a).re := by have := h1aβ β hβ; simp at *; linarith
    exact ((((differentiableAt_riemannZeta (ne_one_of_re_ne hre.ne')).hasDerivAt.comp β
      (hasDerivAt_const_add_add 1 a β)).differentiableAt.inv
        (riemannZeta_ne_zero_of_one_le_re hre.le)).const_mul _).differentiableWithinAt
  have hK₂_b : K₂ b = 1 := by
    dsimp only [K₂]; rw [show 1 + b + a = 1 + a + b by ring]
    exact mul_inv_cancel₀ (riemannZeta_ne_zero_of_one_le_re (h1αb a ha₀).le)
  have hM₁_β : ∀ α ∈ U_α, DifferentiableOn ℂ (fun β ↦ ratioMainFactor α β a b) U_β ∧
      deriv (fun β ↦ ratioMainFactor α β a b) b = logDeriv riemannZeta (1 + α + b) +
        deriv K₂ b + deriv (fun β ↦ ratioEulerProduct α β a b) b := fun α hα ↦ by
    let F₁ : ℂ → ℂ := fun β ↦ riemannZeta (1 + α + β) * (riemannZeta (1 + α + b))⁻¹
    let G₁ : ℂ → ℂ := fun β ↦ K₂ β * ratioEulerProduct α β a b
    have hF₁_hd : ∀ β ∈ U_β, HasDerivAt F₁
        (deriv riemannZeta (1 + α + β) * (riemannZeta (1 + α + b))⁻¹) β := fun β hβ ↦ by
      have hre : 1 < (1 + α + β).re := by
        have := (eta_ball_re ha_re hR_le hα).1; have := (eta_ball_re hb_re hR_le hβ).1
        simp at *; linarith
      simpa using ((differentiableAt_riemannZeta (ne_one_of_re_ne hre.ne')).hasDerivAt.comp β
        ((hasDerivAt_id β).const_add (1 + α))).mul_const ((riemannZeta (1 + α + b))⁻¹)
    have hG₁_diff : DifferentiableOn ℂ G₁ U_β := hK₂_diff.mul (hP_β_diff α hα)
    have hMF_eq : ∀ β ∈ U_β, ratioMainFactor α β a b = F₁ β * G₁ β := fun β hβ ↦ by
      dsimp only [F₁, G₁, K₂]; rw [ratioMainFactor_def,
        invRiemannZetaCont_of_ne_one (ne_one_of_re_ne (h1αb α hα).ne'),
        invRiemannZetaCont_of_ne_one (ne_one_of_re_ne (by have := h1aβ β hβ; simp at *; linarith)),
        show 1 + β + a = 1 + a + β by ring]; ring
    have hP1 : ratioEulerProduct α b a b = 1 := by
      rw [ratioEulerProduct_def]; suffices ∀ p, ratioEulerFactor α b a b p = 1 by simp [this]
      intro p; rw [ratioEulerFactor_def]; dsimp only
      have h1u := one_sub_prime_cpow_sub_ne_zero p (x := b) (y := a)
        (by have := h1αb a ha₀; simp only [add_re, one_re] at this ⊢; linarith)
      have h1v := one_sub_prime_cpow_sub_ne_zero p (x := α) (y := b) (by linarith [h1αb α hα])
      rw [show (-1 - a - b : ℂ) = -1 - b - a by ring]; field_simp [h1u, h1v]; ring
    have hd_b := ((hF₁_hd b hb₀).mul (diffAt_ball hG₁_diff hb₀).hasDerivAt).deriv
    rw [deriv_mul_of_diffOn_ball hK₂_diff (hP_β_diff α hα) hb₀] at hd_b
    simp only [F₁, G₁, hK₂_b, hP1, mul_one, one_mul,
      mul_inv_cancel₀ (riemannZeta_ne_zero_of_one_le_re (h1αb α hα).le)] at hd_b
    rw [← div_eq_mul_inv, ← logDeriv_apply] at hd_b
    refine ⟨(DifferentiableOn.mul (fun β hβ ↦
      (hF₁_hd β hβ).differentiableAt.differentiableWithinAt) hG₁_diff).congr hMF_eq, ?_⟩
    rw [(evEq_ball hR_pos hMF_eq).deriv_eq, show (fun z ↦ F₁ z * G₁ z) = F₁ * G₁ from rfl, hd_b]
    ring
  have hlogd_hd : ∀ α ∈ U_α, HasDerivAt (fun w ↦ logDeriv riemannZeta (1 + w + b))
      (deriv (logDeriv riemannZeta) (1 + α + b)) α := fun α hα ↦ by
    simpa only [Function.comp_def, mul_one] using
      (differentiableAt_logDeriv_zeta (ne_one_of_re_ne (h1αb α hα).ne')
        (riemannZeta_ne_zero_of_one_le_re (h1αb α hα).le)).hasDerivAt.comp α
        (hasDerivAt_const_add_add 1 b α)
  have hlogd_α : DifferentiableOn ℂ (fun α ↦ logDeriv riemannZeta (1 + α + b)) U_α :=
    fun α hα ↦ (hlogd_hd α hα).differentiableAt.differentiableWithinAt
  refine ⟨fun α hα ↦ (hM₁_β α hα).1,
    ((hlogd_α.add_const (deriv K₂ b)).add hP_α_diff).congr fun α hα ↦ (hM₁_β α hα).2, ?_⟩
  rw [(evEq_ball hR_pos fun α hα ↦ (hM₁_β α hα).2).deriv_eq,
    show (fun α ↦ logDeriv riemannZeta (1 + α + b) + deriv K₂ b +
      deriv (fun β ↦ ratioEulerProduct α β a b) b) =
      ((fun α ↦ logDeriv riemannZeta (1 + α + b) + deriv K₂ b) +
        (fun α ↦ deriv (fun β ↦ ratioEulerProduct α β a b) b)) from rfl,
    (((diffAt_ball hlogd_α ha₀).hasDerivAt.add_const (deriv K₂ b)).add
      (diffAt_ball hP_α_diff ha₀).hasDerivAt).deriv, (hlogd_hd a ha₀).deriv, add_assoc, hP_mixed]
  have h_ident := deriv_logDeriv_riemannZeta_sub_tsum_prime_eq
    (by simpa only [add_assoc] using h1αb a ha₀)
  rw [sub_eq_add_neg, show (1 : ℂ) + (a + b) - 1 = a + b by ring] at h_ident
  rwa [add_assoc (1 : ℂ) a b]

private lemma differentiableAt_Q_aux {U : Set ℂ} (hU : IsOpen U) {a b : ℂ} {U_val : ℝ}
    (hU_ne : (U_val : ℂ) ≠ 0) {L : ℂ → ℂ} {L' : ℂ} {w : ℂ} (hw : w ∈ U)
    (hL : HasDerivAt L L' w) (hL_ne0 : L w ≠ 0) (hL_ne1 : L w ≠ 1)
    {γ₁ γ₂ : ℂ → ℂ} (hγ₁ : DifferentiableOn ℂ γ₁ U) (hγ₂ : DifferentiableOn ℂ γ₂ U)
    (h1 : ∀ z ∈ U, (127 / 128 : ℝ) ≤ (1 + γ₂ z + a).re)
    (h2 : ∀ z ∈ U, (127 / 128 : ℝ) ≤ (1 + γ₁ z + b).re)
    (h3 : (127 / 128 : ℝ) ≤ (1 + a + b).re) :
    DifferentiableAt ℂ (fun z ↦ ((2 * (Real.pi : ℂ)) ^ (1 - L z) * ((U_val : ℂ) ^ L z / L z)) *
      (riemannZeta (L z) * riemannZeta (1 + a + b) * ratioEulerProduct (γ₁ z) (γ₂ z) a b)) w :=
  ((diffAt_cpow_shift (by positivity) (hL.const_sub 1)).mul
    ((diffAt_cpow_shift hU_ne hL).div hL.differentiableAt hL_ne0)).mul
    ((((differentiableAt_riemannZeta hL_ne1).hasDerivAt.comp w hL).differentiableAt.mul_const
      _).mul ((differentiableOn_ratioEulerProduct_of_shifts hU hγ₁ hγ₂ h1 h2 h3 w
      hw).differentiableAt (hU.mem_nhds hw)))

private lemma hasMixedDeriv_swappedTerm {a b : ℂ} {U R r₁ : ℝ}
    (ha_re : a.re = eta) (hb_re : b.re = eta) (hU_pos : 0 < U)
    (hR_pos : 0 < R) (hR_le : 2 * R ≤ 1 / 128) (hR_inv : 2 * R < r₁)
    (hr₁ : ball (1 : ℂ) r₁ ⊆ {w : ℂ | riemannZeta₁ w ≠ 0}) :
    let S : ℂ → ℂ → ℂ := fun α β ↦
      (∫ t in (0 : ℝ)..U, ((t : ℂ) / (2 * (Real.pi : ℂ))) ^ (-α - β)) *
        ratioMainFactor (-β) (-α) a b
    (∀ α ∈ ball a (2 * R), DifferentiableOn ℂ (S α) (ball b (2 * R))) ∧
    DifferentiableOn ℂ (fun α ↦ deriv (S α) b) (ball a (2 * R)) ∧
    deriv (fun α ↦ deriv (S α) b) a = (2 * (Real.pi : ℂ)) ^ (a + b) *
      ratiosConstantFactor (a + b) * ((U : ℂ) ^ (1 - (a + b)) / (1 - (a + b))) := by
  intro S; have ha₀ : a ∈ ball a (2 * R) := mem_ball_self (by positivity)
  have hb₀ : b ∈ ball b (2 * R) := mem_ball_self (by positivity)
  let Q : ℂ → ℂ → ℂ := fun α β ↦
    ((2 * (Real.pi : ℂ)) ^ (α + β) * ((U : ℂ) ^ (1 - α - β) / (1 - α - β))) *
      (riemannZeta (1 - α - β) * riemannZeta (1 + a + b) * ratioEulerProduct (-β) (-α) a b)
  have hQ_eq : ∀ α ∈ ball a (2 * R), ∀ β ∈ ball b (2 * R),
      S α β = invRiemannZetaCont (1 - α + a) * (invRiemannZetaCont (1 - β + b) * Q α β) := by
    intro α hα β hβ; have := (eta_ball_re ha_re hR_le hα).2
    have := (eta_ball_re hb_re hR_le hβ).2; dsimp only [S, Q]
    rw [integral_div_two_pi_cpow hU_pos.le (by simp only [sub_re, neg_re] at *; linarith),
      ratioMainFactor_def, show -(-α - β) = α + β by ring, show 1 + (-α - β) = 1 - α - β by ring,
      show 1 + (-β) + (-α) = 1 - α - β by ring, show 1 + (-β) + b = 1 - β + b by ring,
      show 1 + (-α) + a = 1 - α + a by ring]; ring
  have hinv_diff : ∀ {c w : ℂ}, w ∈ ball c (2 * R) →
      DifferentiableAt ℂ (fun z ↦ invRiemannZetaCont (1 - z + c)) w := fun {c w} hw ↦ by
    have hc : DifferentiableAt ℂ (fun z : ℂ ↦ 1 - z + c) w :=
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).add_const c
    exact ((hc.sub_const 1).div (differentiable_riemannZeta₁.differentiableAt.comp w hc) (hr₁ (by
      rw [mem_ball, dist_eq_norm, show (1 - w + c) - 1 = -(w - c) by ring, norm_neg]
      rw [mem_ball, dist_eq_norm] at hw; exact hw.trans hR_inv))).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [invRiemannZetaCont_def])
  have h1_ne : ∀ α ∈ ball a (2 * R), ∀ β ∈ ball b (2 * R), 1 - α - β ≠ 0 ∧ 1 - α - β ≠ 1 :=
    fun α hα β hβ ↦ by
      obtain ⟨_, hα_hi⟩ := eta_ball_re ha_re hR_le hα
      obtain ⟨_, hβ_hi⟩ := eta_ball_re hb_re hR_le hβ
      exact ⟨fun h0 ↦ by have := congrArg Complex.re h0; simp at *; linarith,
        fun h1 ↦ by have := congrArg Complex.re h1; simp at *; linarith⟩
  have hU_ne : (U : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hU_pos.ne'
  have h1ab : (127 / 128 : ℝ) ≤ (1 + a + b).re := by simp [ha_re, hb_re, eta_def]; norm_num
  have hQ_β : ∀ α ∈ ball a (2 * R), DifferentiableOn ℂ (Q α) (ball b (2 * R)) := fun α hα β hβ ↦
    ((differentiableAt_Q_aux isOpen_ball hU_ne hβ ((hasDerivAt_id β).const_sub (1 - α))
      (h1_ne α hα β hβ).1 (h1_ne α hα β hβ).2 differentiableOn_id.neg (differentiableOn_const (-α))
      (fun _ _ ↦ by have := (eta_ball_re ha_re hR_le hα).2; simp [ha_re, eta_def] at *; linarith)
      (fun w hw ↦ by have := (eta_ball_re hb_re hR_le hw).2; simp [hb_re, eta_def] at *; linarith)
      h1ab).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
        dsimp only [Q]; simp only [Pi.neg_apply, id_eq]; ring_nf)).differentiableWithinAt
  have hQ_α : DifferentiableOn ℂ (fun α ↦ Q α b) (ball a (2 * R)) := fun α hα ↦
    ((differentiableAt_Q_aux isOpen_ball hU_ne hα
      (((hasDerivAt_id α).const_sub (1 : ℂ)).sub_const b)
      (h1_ne α hα b hb₀).1 (h1_ne α hα b hb₀).2 (differentiableOn_const (-b))
      differentiableOn_id.neg
      (fun w hw ↦ by have := (eta_ball_re ha_re hR_le hw).2; simp [ha_re, eta_def] at *; linarith)
      (fun _ _ ↦ by simp; norm_num) h1ab).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
        dsimp only [Q]; simp only [Pi.neg_apply, id_eq]; ring_nf)).differentiableWithinAt
  have hS_β : ∀ α ∈ ball a (2 * R), DifferentiableOn ℂ (S α) (ball b (2 * R)) ∧
      deriv (S α) b = -invRiemannZetaCont (1 - α + a) * Q α b := fun α hα ↦
    ⟨((DifferentiableOn.mul (fun _ hβ ↦ (hinv_diff hβ).differentiableWithinAt)
        (hQ_β α hα)).const_mul _).congr (hQ_eq α hα),
      ((evEq_ball hR_pos (hQ_eq α hα)).deriv_eq).trans ((((hinv_diff hb₀).hasDerivAt.mul
        (diffAt_ball (hQ_β α hα) hb₀).hasDerivAt).const_mul _).deriv.trans (by
          rw [deriv_invRiemannZetaCont_one_sub_add, show (1 : ℂ) - b + b = 1 by ring,
            invRiemannZetaCont_one]; ring))⟩
  have hinv_α : DifferentiableOn ℂ (fun α ↦ -invRiemannZetaCont (1 - α + a)) (ball a (2 * R)) :=
    fun _ hα ↦ (hinv_diff hα).neg.differentiableWithinAt
  refine ⟨fun α hα ↦ (hS_β α hα).1, (hinv_α.mul hQ_α).congr fun α hα ↦ (hS_β α hα).2, ?_⟩
  rw [(evEq_ball hR_pos fun α hα ↦ (hS_β α hα).2).deriv_eq,
    deriv_mul_of_diffOn_ball hinv_α hQ_α ha₀,
    show (fun α ↦ -invRiemannZetaCont (1 - α + a)) = -(fun z ↦ invRiemannZetaCont (1 - z + a))
      from rfl, ((hinv_diff ha₀).hasDerivAt.neg).deriv, deriv_invRiemannZetaCont_one_sub_add,
    show (1 : ℂ) - a + a = 1 by ring, invRiemannZetaCont_one]
  have heuler_swap : ratioEulerProduct (-b) (-a) a b = primePairEulerProduct (a + b) := by
    rw [ratioEulerProduct_def, primePairEulerProduct_def]; congr 1; ext p
    rw [ratioEulerFactor_def, primePairEulerFactor_def]; dsimp only; set P : ℂ := ((p : ℕ) : ℂ)
    have hP0 : P ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
    have hP1 : P - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr p.prop.ne_one)
    rw [show -1 - a - b = -1 - (a + b) by ring, show -1 - -a - a = (-1 : ℂ) by ring,
      show -1 - -b - b = (-1 : ℂ) by ring, Complex.cpow_neg_one,
      show -1 - (a + b) = (-1 : ℂ) + (-(a + b)) by ring, Complex.cpow_add _ _ hP0,
      Complex.cpow_neg_one]; field_simp [hP0, hP1, (fun h ↦ hP1 (by
        rw [sub_eq_zero] at h; rw [inv_eq_one.mp h.symm, sub_self]) : 1 - P⁻¹ ≠ 0)]; ring
  dsimp only [Q]; rw [heuler_swap, ratiosConstantFactor_def, show 1 + a + b = 1 + (a + b) by ring,
    show 1 - a - b = 1 - (a + b) by ring]; ring

private lemma hasMixedDeriv_zetaRatioIntegral {ϑ ν : ℝ} (hrat : ZetaRatiosHypothesis ϑ ν)
    {a b : ℂ} {U R : ℝ} (ha_re : a.re = eta) (hb_re : b.re = eta)
    (hR_pos : 0 < R) (hR_le : 2 * R ≤ 1 / 128) :
    let I₁ : ℂ → ℂ → ℂ := fun α β ↦ ∫ t in (0 : ℝ)..U, zetaRatioIntegrand α β a b t
    (∀ α ∈ ball a (2 * R), DifferentiableOn ℂ (I₁ α) (ball b (2 * R))) ∧
    DifferentiableOn ℂ (fun α ↦ deriv (I₁ α) b) (ball a (2 * R)) ∧
    deriv (fun α ↦ deriv (I₁ α) b) a = ∫ t in (0 : ℝ)..U,
      logDeriv riemannZeta ((1 / 2 : ℂ) + a + t * I) *
        logDeriv riemannZeta ((1 / 2 : ℂ) + b - t * I) := by
  intro I₁; let den : ℝ → ℂ := fun t ↦
    riemannZeta ((1 / 2 : ℂ) + a + t * I) * riemannZeta ((1 / 2 : ℂ) + b - t * I)
  have hden_ne : ∀ t : ℝ, den t ≠ 0 := fun _ ↦ mul_ne_zero
    (riemannZeta_ne_zero_of_ratios hrat (by simp [ha_re, eta_def]; norm_num)
      (by simp [ha_re, eta_def]; norm_num))
    (riemannZeta_ne_zero_of_ratios hrat (by simp [hb_re, eta_def]; norm_num)
      (by simp [hb_re, eta_def]; norm_num))
  have hden_cont : Continuous den := (cont_zeta_add _ (by simp [ha_re, eta_def]; norm_num)).mul
    (cont_zeta_sub _ (by simp [hb_re, eta_def]; norm_num))
  have hα_ne1 : ∀ α ∈ ball a (2 * R), ∀ t : ℝ, (1 / 2 : ℂ) + α + t * I ≠ 1 := fun α hα t ↦
    add_ofReal_mul_I_ne_one (fun h ↦ by
      have := (eta_ball_re ha_re hR_le hα).2; simp at *; linarith) t
  have hβ_ne1 : ∀ β ∈ ball b (2 * R), ∀ t : ℝ, (1 / 2 : ℂ) + β - t * I ≠ 1 := fun β hβ t ↦
    sub_ofReal_mul_I_ne_one (fun h ↦ by
      have := (eta_ball_re hb_re hR_le hβ).2; simp at *; linarith) t
  let I₁_β : ℂ → ℝ → ℂ := fun α t ↦
    (riemannZeta ((1 / 2 : ℂ) + α + t * I) * deriv riemannZeta ((1 / 2 : ℂ) + b - t * I)) / den t
  have hI₁_β : ∀ α ∈ ball a (2 * R), DifferentiableOn ℂ (I₁ α) (ball b (2 * R)) ∧
      deriv (I₁ α) b = ∫ t in (0 : ℝ)..U, I₁_β α t := fun α hα ↦ by
    have hhd : ∀ β ∈ ball b (2 * R), HasDerivAt (I₁ α) (∫ t in (0 : ℝ)..U,
        (deriv riemannZeta ((1 / 2 : ℂ) + β - t * I) * riemannZeta ((1 / 2 : ℂ) + α + t * I)) /
          den t) β := fun β hβ ↦
      (hasDerivAt_zetaRatio_shift_integral (g := fun w t ↦ (1 / 2 : ℂ) + w - t * I) isOpen_ball
        (by fun_prop) (fun w _ t ↦ by
          simpa using ((hasDerivAt_id w).const_add (1 / 2 : ℂ)).sub_const ((t : ℂ) * I))
        hβ_ne1 (differentiableOn_riemannZeta.continuousOn.comp_continuous (by fun_prop)
          (fun t ↦ hα_ne1 α hα t)) hden_cont hden_ne hβ).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ intervalIntegral.integral_congr fun t _ ↦ by
          change (riemannZeta ((1 / 2 : ℂ) + α + t * I) * riemannZeta ((1 / 2 : ℂ) + w - t * I)) /
            den t = _
          dsimp only [Function.comp_def]; rw [mul_comm (riemannZeta ((1 / 2 : ℂ) + α + t * I))])
    exact ⟨fun β hβ ↦ (hhd β hβ).differentiableAt.differentiableWithinAt,
      (hhd b (mem_ball_self (by positivity))).deriv.trans
        (intervalIntegral.integral_congr fun t _ ↦ by dsimp only [I₁_β]; ring)⟩
  have hhd_α : ∀ α ∈ ball a (2 * R), HasDerivAt (fun w ↦ ∫ t in (0 : ℝ)..U, I₁_β w t)
      (∫ t in (0 : ℝ)..U, (deriv riemannZeta ((1 / 2 : ℂ) + α + t * I) *
        deriv riemannZeta ((1 / 2 : ℂ) + b - t * I)) / den t) α := fun α hα ↦
    hasDerivAt_zetaRatio_shift_integral (g := fun w t ↦ (1 / 2 : ℂ) + w + t * I)
      isOpen_ball (by fun_prop) (fun w _ t ↦ hasDerivAt_const_add_add (1 / 2 : ℂ) (t * I) w)
      hα_ne1 ((differentiableOn_riemannZeta.deriv isOpen_ne).continuousOn.comp_continuous
        (by fun_prop) (fun t ↦ hβ_ne1 b (mem_ball_self (by positivity)) t)) hden_cont hden_ne hα
  refine ⟨fun α hα ↦ (hI₁_β α hα).1, DifferentiableOn.congr (fun α hα ↦
    (hhd_α α hα).differentiableAt.differentiableWithinAt) fun α hα ↦ (hI₁_β α hα).2, ?_⟩
  rw [(evEq_ball hR_pos fun α hα ↦ (hI₁_β α hα).2).deriv_eq,
    (hhd_α a (mem_ball_self (by positivity))).deriv]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    dsimp only [den]; simp only [logDeriv_apply]; ring

private lemma norm_mixedDeriv_le_of_bound {E : ℂ → ℂ → ℂ} {a b : ℂ} {R B : ℝ} (hR_pos : 0 < R)
    (hE_β : ∀ α ∈ ball a (2 * R), DifferentiableOn ℂ (E α) (ball b (2 * R)))
    (hE_α : DifferentiableOn ℂ (fun α ↦ deriv (E α) b) (ball a (2 * R)))
    (hE_bd : ∀ α ∈ closedBall a R, ∀ β ∈ closedBall b R, ‖E α β‖ ≤ B) :
    ‖deriv (fun α ↦ deriv (E α) b) a‖ ≤ B / R ^ 2 := by
  have hg : ∀ α ∈ ball a (2 * R), Complex.cderiv R (E α) b = deriv (E α) b := fun α hα ↦
    Complex.cderiv_eq_deriv isOpen_ball (hE_β α hα) hR_pos (fun _ hβ ↦ mem_ball_of_cl hR_pos hβ)
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR_pos
    (diffContOnCl_of_two_mul hR_pos (hE_α.congr hg))
    (fun α hα ↦ Complex.norm_cderiv_le hR_pos fun β hβ ↦
      hE_bd α (sphere_subset_closedBall hα) β (sphere_subset_closedBall hβ))
  rw [(evEq_ball hR_pos hg).deriv_eq] at hc; exact hc.trans_eq (by ring)

/-- **`Lemma \ref{lem:logderivative}`, `(2.13)`**: Differentiated two-over-two
logarithmic-derivative mean formula on `Re a = Re b = η` with `|Im a|, |Im b| ≤ U^{ν / 2}`. -/
theorem exists_norm_logDeriv_mean_sub_le {ϑ ν : ℝ} (hν : 0 < ν)
    (hrat : ZetaRatiosHypothesis ϑ ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ C U₀ : ℝ, 0 < C ∧ 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U → ∀ a b : ℂ, a.re = eta → b.re = eta →
      |a.im| ≤ U ^ (ν / 2) → |b.im| ≤ U ^ (ν / 2) → let z := a + b
      ‖(∫ t in (0 : ℝ)..U, logDeriv riemannZeta ((1 / 2 : ℂ) + a + t * I) *
          logDeriv riemannZeta ((1 / 2 : ℂ) + b - t * I)) -
        ((U : ℂ) * vonMangoldtSqDirichletSeries z + (2 * (Real.pi : ℂ)) ^ z *
          ratiosConstantFactor z * ((U : ℂ) ^ (1 - z) / (1 - z)))‖ ≤ C * U ^ (ϑ + ε) := by
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (differentiable_riemannZeta₁.continuous.continuousAt.eventually_ne
      (by rw [riemannZeta₁_one]; exact one_ne_zero))
  set R : ℝ := min (1 / 256) (r₁ / 4); have hR_pos : 0 < R := by positivity
  have hR_le : 2 * R ≤ 1 / 128 := by linarith [min_le_left (1 / 256 : ℝ) (r₁ / 4)]
  have hR_inv : 2 * R < r₁ := by linarith [min_le_right (1 / 256 : ℝ) (r₁ / 4)]
  obtain ⟨C₀, U₀_rat, hC₀, hU₀_rat, hbound⟩ := hrat ε hε
  set U₀ : ℝ := max (max U₀_rat 2) ((128 : ℝ) ^ (2 / ν) + 1)
  refine ⟨C₀ / R ^ 2, U₀, by positivity, (le_max_right _ _).trans (le_max_left _ _),
    fun U hU a b ha_re hb_re ha_im hb_im ↦ ?_⟩
  dsimp only
  have hU_pos : 0 < U := by linarith [((le_max_right _ _).trans (le_max_left _ _)).trans hU]
  have hU_shift : U ^ (ν / 2) + 1 / 128 ≤ U ^ ν := by
    have h128 : (128 : ℝ) ≤ U ^ (ν / 2) := by
      simpa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 128), div_mul_div_cancel₀ hν.ne'] using
        Real.rpow_le_rpow (by positivity) (show (128 : ℝ) ^ (2 / ν) ≤ U by
          linarith [(le_max_right (max U₀_rat 2) ((128 : ℝ) ^ (2 / ν) + 1)).trans hU])
          (half_pos hν).le
    have hsq : U ^ (ν / 2) * U ^ (ν / 2) = U ^ ν := by rw [← Real.rpow_add hU_pos]; congr 1; ring
    nlinarith
  let I₁ : ℂ → ℂ → ℂ := fun α β ↦ ∫ t in (0 : ℝ)..U, zetaRatioIntegrand α β a b t
  let M : ℂ → ℂ → ℂ := fun α β ↦ ratioMainFactor α β a b
  let S : ℂ → ℂ → ℂ := fun α β ↦ (∫ t in (0 : ℝ)..U,
    ((t : ℂ) / (2 * (Real.pi : ℂ))) ^ (-α - β)) * ratioMainFactor (-β) (-α) a b
  let E : ℂ → ℂ → ℂ := fun α β ↦ I₁ α β - ((U : ℂ) * M α β + S α β)
  obtain ⟨hI₁_β, hI₁_α, hI₁_mixed⟩ := hasMixedDeriv_zetaRatioIntegral hrat ha_re hb_re hR_pos hR_le
  obtain ⟨hM₁_β, hM₁_α, hM₁_mixed⟩ := hasMixedDeriv_ratioMainFactor ha_re hb_re hR_pos hR_le
  obtain ⟨hS_β, hS_α, hS_mixed⟩ := hasMixedDeriv_swappedTerm ha_re hb_re hU_pos hR_pos hR_le
    hR_inv hr₁
  have hE_b : ∀ α ∈ ball a (2 * R),
      deriv (E α) b = deriv (I₁ α) b - ((U : ℂ) * deriv (M α) b + deriv (S α) b) := fun α hα ↦
    ((diffAt_ball (hI₁_β α hα) (mem_ball_self (by positivity))).hasDerivAt.sub
      (((diffAt_ball (hM₁_β α hα) (mem_ball_self (by positivity))).hasDerivAt.const_mul (U : ℂ)).add
        (diffAt_ball (hS_β α hα) (mem_ball_self (by positivity))).hasDerivAt)).deriv
  have hpt : ∀ x c : ℂ, c.re = eta → |c.im| ≤ U ^ (ν / 2) → x ∈ closedBall c R →
      (3 / 64 : ℝ) ≤ x.re ∧ x.re ≤ 5 / 64 ∧ |x.im| ≤ U ^ ν := fun x c hc hc_im hx ↦ by
    have hd : ‖x - c‖ ≤ 1 / 128 := by rw [mem_closedBall, dist_eq_norm] at hx; linarith
    have hb : |x.re - eta| ≤ 1 / 128 :=
      hc ▸ (Complex.abs_re_le_norm (x - c)).trans (by simpa using hd)
    have h1 := (Complex.abs_im_le_norm (x - c)).trans hd; simp only [sub_im] at h1
    have := abs_sub_abs_le_abs_sub x.im c.im
    exact ⟨eta_closedBand_lo hb, eta_closedBand_hi hb, by linarith⟩
  have hca := norm_mixedDeriv_le_of_bound (E := E) hR_pos
    (fun α hα ↦ (hI₁_β α hα).sub (((hM₁_β α hα).const_mul (U : ℂ)).add (hS_β α hα)))
    ((hI₁_α.sub ((hM₁_α.const_mul (U : ℂ)).add hS_α)).congr hE_b) fun α hα β hβ ↦ by
      obtain ⟨hα1, hα2, hα3⟩ := hpt α a ha_re ha_im hα
      obtain ⟨hβ1, hβ2, hβ3⟩ := hpt β b hb_re hb_im hβ
      dsimp only [E, I₁, M, S]
      rw [← intervalIntegral.integral_mul_const]
      exact (hbound U (((le_max_left _ _).trans (le_max_left _ _)).trans hU) α β a b
        hα1 hα2 hβ1 hβ2 (eta_re_bounds ha_re).1 (eta_re_bounds ha_re).2
        (eta_re_bounds hb_re).1 (eta_re_bounds hb_re).2 hα3 hβ3
        (by linarith) (by linarith)).2
  have hE_a : deriv (fun z ↦ deriv (E z) b) a = deriv (fun z ↦ deriv (I₁ z) b) a -
      ((U : ℂ) * deriv (fun z ↦ deriv (M z) b) a + deriv (fun z ↦ deriv (S z) b) a) := by
    rw [(evEq_ball hR_pos hE_b).deriv_eq]
    exact ((diffAt_ball hI₁_α (mem_ball_self (by positivity))).hasDerivAt.sub
      (((diffAt_ball hM₁_α (mem_ball_self (by positivity))).hasDerivAt.const_mul (U : ℂ)).add
        (diffAt_ball hS_α (mem_ball_self (by positivity))).hasDerivAt)).deriv
  rw [hE_a, hI₁_mixed, hM₁_mixed, hS_mixed] at hca; exact hca.trans_eq (by ring)

end Papers.arxiv_2610_32672
