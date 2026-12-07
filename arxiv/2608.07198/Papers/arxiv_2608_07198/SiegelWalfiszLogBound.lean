module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, "Heath-Brown identities for
   fractional powers of $\zeta$", arXiv:2608.07198, https://arxiv.org/abs/2608.07198. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Papers.arxiv_2608_07198.FractionalDivisor
public import TauCeti.NumberTheory.LSeries.DirichletEulerLog

import PaperLib.NumberTheory.Analytic.SelbergDelange.ZetaPower
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Contractible
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.EulerProduct.ExpLog
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds

/-!
# Euler Product Logarithm and Borel–Carathéodory Bound for Twisted $d_z$ Series

Formalizes the Euler product identity, holomorphic continuation of
$\log L(s, \chi)$ on zero-free half-strips, and uniform Borel–Carathéodory bounds used in the
proof of Proposition 5.2 (`prop:SW`, Section 5.1 and Appendix A) of Nicolas Robles,
"Heath-Brown identities for fractional powers of $\zeta$" (`arXiv:2608.07198`).

## Main declarations

- `LSeries_generalizedDivisor_mul_char`: Euler product logarithm identity
  $\sum_{n \ge 1} d_z(n)\chi(n) n^{-s} = \exp(z \log L(s, \chi))$ for $\mathrm{Re} s > 1$
  and $|z| \le 1$.
- `logLRect`, `logLRect_def`, `differentiableOn_logLRect`, `exp_logLRect`,
  `logLRect_eq_LSeries_eulerLogCoeff`, `norm_LSeries_eulerLogCoeff_le`: holomorphic logarithm of
  $L(s, \chi)$ on a zero-free half-strip and its vertical-line norm bound.
- `swParamC2`, `swThreshold`, `norm_logLRect_le_borelCaratheodory`: uniform Borel–Carathéodory
  bound for `logLRect` on the Siegel–Walfisz contour rectangle.
-/

public section

namespace Papers.arxiv_2608_07198

open Complex Finset Filter MeasureTheory Metric Real Set Topology

/-! ### Part 1: Euler product identity (`eq:twist-series`) -/

private lemma natCast_pow_cpow (p e : ℕ) (w : ℂ) :
    ((p ^ e : ℕ) : ℂ) ^ w = ((p : ℂ) ^ w) ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) w,
      Complex.ofReal_natCast, Complex.ofReal_natCast, ih, pow_succ]

/-- Euler product identity (`eq:twist-series`): for real $z$ with $|z| \le 1$, any Dirichlet
character $\chi$, and $\mathrm{Re} s > 1$,
$\sum_{n \ge 1} d_z(n)\,\chi(n)\,n^{-s} = \exp(z \sum_{n \ge 2} \chi(n)\,\Lambda(n)(\log n)^{-1}
n^{-s})$. -/
theorem LSeries_generalizedDivisor_mul_char {z : ℝ} (hz : |z| ≤ 1) {q : ℕ}
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ generalizedDivisor (z : ℂ) n * χ n) s =
      Complex.exp ((z : ℂ) * LSeries χ.eulerLogCoeff s) := by
  let a : ℕ → ℂ := fun n ↦ generalizedDivisor (z : ℂ) n * χ n
  let f : ℕ → ℂ := LSeries.term a s
  have ha_le : ∀ n : ℕ, ‖a n‖ ≤ 1 := fun n ↦ by
    dsimp only [a]
    rw [norm_mul]
    calc ‖generalizedDivisor (z : ℂ) n‖ * ‖χ n‖ ≤ 1 * 1 :=
          mul_le_mul (norm_generalizedDivisor_le_one hz n) (χ.norm_le_one n)
            (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hsum : Summable (‖f ·‖) :=
    summable_norm_iff.mpr (LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ ha_le n) hs)
  have hf₀ : f 0 = 0 := LSeries.term_zero a s
  have hf₁ : f 1 = 1 := by simp [f, a]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n hcop
    rcases eq_or_ne m 0 with rfl | hm
    · simp [f]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [f]
    have hcpow : ((m * n : ℕ) : ℂ) ^ s = (m : ℂ) ^ s * (n : ℂ) ^ s := by
      simpa only [Nat.cast_mul, Complex.ofReal_natCast] using
        Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n) s
    rw [show f (m * n) = a (m * n) / ((m * n : ℕ) : ℂ) ^ s from
        LSeries.term_of_ne_zero (mul_ne_zero hm hn) a s,
      show f m = a m / (m : ℂ) ^ s from LSeries.term_of_ne_zero hm a s,
      show f n = a n / (n : ℂ) ^ s from LSeries.term_of_ne_zero hn a s]
    dsimp only [a]
    rw [(generalizedDivisor_isMultiplicative (z : ℂ)).2 hcop, hcpow, Nat.cast_mul, map_mul]
    ring
  have heuler : ∏' p : Nat.Primes, ∑' e : ℕ, f (p ^ e) = LSeries a s :=
    EulerProduct.eulerProduct_tprod hf₁ hmul hsum hf₀
  have hprime_fac : ∀ p : Nat.Primes,
      ∑' e : ℕ, f (p ^ e) =
        Complex.exp ((z : ℂ) * (-Complex.log (1 - χ p * (p : ℂ) ^ (-s)))) := by
    intro p
    set t : ℂ := χ p * (p : ℂ) ^ (-s)
    have ht : ‖t‖ < 1 := by
      dsimp only [t]
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re]
      calc ‖χ p‖ * (p : ℝ) ^ (-s.re) ≤ 1 * (p : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right (χ.norm_le_one p) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = (p : ℝ) ^ (-s.re) := one_mul _
        _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by linarith)
    have hterm : ∀ e : ℕ, f (p ^ e) = (binomCoeff e z : ℂ) * t ^ e := by
      intro e
      have hpe : (p : ℕ) ^ e ≠ 0 := pow_ne_zero e p.prop.ne_zero
      simp only [f, a, LSeries.term_of_ne_zero hpe, generalizedDivisor_prime_pow (z : ℂ) p.prop e,
        binomCoeffC_ofReal, Nat.cast_pow, map_pow, div_eq_mul_inv, ← Complex.cpow_neg, t, mul_pow]
      rw [← Nat.cast_pow, natCast_pow_cpow (p : ℕ) e (-s)]
      ring
    simp_rw [hterm]
    rw [(hasSum_binomSeriesFun z ht).tsum_eq, binomSeriesFun_def]
    congr 1; ring
  have hlog_sum : Summable (fun p : Nat.Primes ↦ -Complex.log (1 - χ p * (p : ℂ) ^ (-s))) := by
    have hinj : Function.Injective (fun p : Nat.Primes ↦ (p : ℕ)) := fun _ _ h ↦ Subtype.ext h
    have h1 := (summable_dirichletSummand χ hs).of_norm.clog_one_sub.neg.comp_injective hinj
    simpa [Function.comp_def, dirichletSummandHom] using h1
  have hexp_prod :
      ∏' p : Nat.Primes, Complex.exp ((z : ℂ) * (-Complex.log (1 - χ p * (p : ℂ) ^ (-s)))) =
        Complex.exp ((z : ℂ) * LSeries χ.eulerLogCoeff s) := by
    have hhas := (hlog_sum.mul_left (z : ℂ)).hasSum.cexp.tprod_eq
    rw [tsum_mul_left, DirichletCharacter.eulerProduct_log_eq_LSeries χ hs] at hhas
    simpa only [Function.comp_apply, funext χ.eulerLogCoeff_apply] using hhas
  rw [← heuler]
  simp_rw [hprime_fac]
  exact hexp_prod

/-! ### Part 2: Holomorphic logarithm of $L(s, \chi)$ on a zero-free half-strip -/

/-- Horizontal-integral logarithm of $L(s, \chi)$ continued from $\mathrm{Re} s = 2$:
$\log L(s, \chi) = \sum_{n \ge 2} \frac{\chi(n)\Lambda(n)}{\log n} n^{-(2 + i\mathrm{Im} s)}$
minus $\int_{\mathrm{Re} s}^2 \frac{L'}{L}(\sigma + i\mathrm{Im} s)\,d\sigma$. -/
noncomputable def logLRect {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  LSeries χ.eulerLogCoeff ((2 : ℂ) + (s.im : ℂ) * Complex.I) -
    ∫ σ in s.re..(2 : ℝ), logDeriv χ.LFunction ((σ : ℂ) + (s.im : ℂ) * Complex.I)

/-- Definitional equality for `logLRect`. -/
theorem logLRect_def {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) :
    logLRect χ s =
      LSeries χ.eulerLogCoeff ((2 : ℂ) + (s.im : ℂ) * Complex.I) -
        ∫ σ in s.re..(2 : ℝ), logDeriv χ.LFunction ((σ : ℂ) + (s.im : ℂ) * Complex.I) := by rfl

private lemma convex_halfStrip (σ₁ T₀ : ℝ) : Convex ℝ {s : ℂ | σ₁ < s.re ∧ |s.im| < T₀} := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy.1
    · have h1 : a * σ₁ < a * x.re := mul_lt_mul_of_pos_left hx.1 ha_pos
      have h2 : b * σ₁ ≤ b * y.re := mul_le_mul_of_nonneg_left hy.1.le hb
      have hsum : a * σ₁ + b * σ₁ = σ₁ := by linear_combination σ₁ * hab
      linarith
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    calc |a * x.im + b * y.im| ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
      _ = a * |x.im| + b * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < T₀ := by
        rcases ha.eq_or_lt with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hy.2
        · have h1 : a * |x.im| < a * T₀ := mul_lt_mul_of_pos_left hx.2 ha_pos
          have h2 : b * |y.im| ≤ b * T₀ := mul_le_mul_of_nonneg_left hy.2.le hb
          have hsum : a * T₀ + b * T₀ = T₀ := by linear_combination T₀ * hab
          linarith

private lemma isOpen_halfStrip (σ₁ T₀ : ℝ) : IsOpen {s : ℂ | σ₁ < s.re ∧ |s.im| < T₀} :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)

private lemma logLRect_spec {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {σ₁ T₀ : ℝ} (hσ₁ : σ₁ < 1) (hT₀ : 0 < T₀)
    (hzf : ∀ s : ℂ, σ₁ < s.re → |s.im| < T₀ → χ.LFunction s ≠ 0) :
    DifferentiableOn ℂ (logLRect χ) {s : ℂ | σ₁ < s.re ∧ |s.im| < T₀} ∧
      (∀ s : ℂ, σ₁ < s.re → |s.im| < T₀ → Complex.exp (logLRect χ s) = χ.LFunction s) ∧
      (∀ s : ℂ, 1 < s.re → |s.im| < T₀ → logLRect χ s = LSeries χ.eulerLogCoeff s) := by
  set U : Set ℂ := {s : ℂ | σ₁ < s.re ∧ |s.im| < T₀}
  have hUo : IsOpen U := isOpen_halfStrip σ₁ T₀
  have hUconv : Convex ℝ U := convex_halfStrip σ₁ T₀
  have h2U : (2 : ℂ) ∈ U := ⟨by simp; linarith, by simpa using hT₀⟩
  have hUsc : IsSimplyConnected U := by
    have : ContractibleSpace U := hUconv.contractibleSpace ⟨2, h2U⟩
    exact SimplyConnectedSpace.ofContractible U
  have h0 : (0 : ℂ) ∉ χ.LFunction '' U := by
    rintro ⟨s, hs, hs0⟩
    exact hzf s hs.1 hs.2 hs0
  obtain ⟨F₀, hF₀d, hF₀exp⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hUsc hUo
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn h0
  let F : ℂ → ℂ := fun s ↦ F₀ s + (LSeries χ.eulerLogCoeff 2 - F₀ 2)
  have hFd : DifferentiableOn ℂ F U := hF₀d.add_const _
  have hFexp : Set.EqOn (Complex.exp ∘ F) χ.LFunction U := by
    intro s hs
    have h2exp : Complex.exp (LSeries χ.eulerLogCoeff 2) = Complex.exp (F₀ 2) :=
      (χ.exp_LSeries_eulerLogCoeff (s := 2) (by norm_num)).trans (hF₀exp h2U).symm
    simp only [Function.comp_apply, F, Complex.exp_add, Complex.exp_sub, h2exp,
      div_self (Complex.exp_ne_zero _), mul_one]
    exact hF₀exp hs
  have hFeq_right : Set.EqOn F (LSeries χ.eulerLogCoeff) {s : ℂ | 1 < s.re ∧ |s.im| < T₀} := by
    set V : Set ℂ := {s : ℂ | 1 < s.re ∧ |s.im| < T₀}
    have hVsub : V ⊆ U := fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩
    have hVsubR : V ⊆ {s : ℂ | 1 < s.re} := fun _ hs ↦ hs.1
    refine TauCeti.eqOn_of_eqOn_exp_comp (z₀ := (2 : ℂ)) (isOpen_halfStrip 1 T₀)
      (convex_halfStrip 1 T₀).isPreconnected (hFd.mono hVsub)
      (χ.differentiableOn_LSeries_eulerLogCoeff.mono hVsubR) (hFexp.mono hVsub)
      (fun s hs ↦ χ.exp_LSeries_eulerLogCoeff hs.1) ⟨by norm_num, by simpa using hT₀⟩ (by simp [F])
  have hderiv_cont : Continuous (deriv χ.LFunction) := by
    have hcd : ContDiff ℂ ⊤ χ.LFunction := contDiffOn_univ.mp
      ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn.contDiffOn isOpen_univ)
    exact hcd.continuous_deriv le_top
  have hF_eq_log : Set.EqOn (logLRect χ) F U := by
    intro s hs
    let γ : ℝ → ℂ := fun σ ↦ (σ : ℂ) + (s.im : ℂ) * Complex.I
    have hγ_mem : ∀ σ ∈ Set.uIcc s.re (2 : ℝ), γ σ ∈ U := fun σ hσ ↦ by
      have hlo : min s.re 2 ≤ σ := hσ.1
      refine ⟨?_, ?_⟩
      · simp only [γ, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
        exact lt_of_lt_of_le (lt_min hs.1 (by linarith)) hlo
      · simpa [γ] using hs.2
    have hγ_deriv : ∀ σ ∈ Set.uIcc s.re (2 : ℝ),
        HasDerivAt (fun x : ℝ ↦ F (γ x)) (logDeriv χ.LFunction (γ σ)) σ := by
      intro σ hσ
      have hFat : DifferentiableAt ℂ F (γ σ) := hFd.differentiableAt (hUo.mem_nhds (hγ_mem σ hσ))
      have hd1 : HasDerivAt (fun z : ℂ ↦ F (z + (s.im : ℂ) * Complex.I))
          (deriv F (γ σ) * 1) (σ : ℂ) := by
        simpa [Function.comp_def] using
          hFat.hasDerivAt.comp (σ : ℂ)
            ((hasDerivAt_id (σ : ℂ)).add_const ((s.im : ℂ) * Complex.I))
      rw [mul_one, TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp hUo hFd hFexp (hγ_mem σ hσ)] at hd1
      exact hd1.comp_ofReal
    have hγ_cont : Continuous γ := Complex.continuous_ofReal.add continuous_const
    have hγ_int : IntervalIntegrable (fun σ : ℝ ↦ logDeriv χ.LFunction (γ σ)) volume s.re 2 := by
      have hcont : ContinuousOn (fun σ : ℝ ↦ logDeriv χ.LFunction (γ σ)) (Set.uIcc s.re 2) := by
        refine (hderiv_cont.comp hγ_cont).continuousOn.div
          ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp hγ_cont).continuousOn
          fun σ hσ ↦ hzf (γ σ) (hγ_mem σ hσ).1 (hγ_mem σ hσ).2
      exact hcont.intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ_deriv hγ_int
    have h2mem : γ 2 ∈ {w : ℂ | 1 < w.re ∧ |w.im| < T₀} := ⟨by simp [γ], by simpa [γ] using hs.2⟩
    have hγs : γ s.re = s := Complex.re_add_im s
    rw [logLRect_def, show (2 : ℂ) + (s.im : ℂ) * Complex.I = γ 2 by simp [γ], hftc,
      ← hFeq_right h2mem, hγs]
    ring
  refine ⟨hFd.congr hF_eq_log, fun s hre him ↦ ?_, fun s hre him ↦ ?_⟩
  · rw [hF_eq_log ⟨hre, him⟩]; exact hFexp ⟨hre, him⟩
  · rw [hF_eq_log ⟨by linarith, him⟩]; exact hFeq_right ⟨hre, him⟩

/-- `logLRect χ` is complex differentiable on any zero-free half-strip
$\{\mathrm{Re} s > \sigma_1,\, |\mathrm{Im} s| < T_0\}$. -/
theorem differentiableOn_logLRect {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {σ₁ T₀ : ℝ} (hσ₁ : σ₁ < 1) (hT₀ : 0 < T₀)
    (hzf : ∀ s : ℂ, σ₁ < s.re → |s.im| < T₀ → χ.LFunction s ≠ 0) :
    DifferentiableOn ℂ (logLRect χ) {s : ℂ | σ₁ < s.re ∧ |s.im| < T₀} :=
  (logLRect_spec hχ hσ₁ hT₀ hzf).1

/-- On a zero-free half-strip, `Complex.exp (logLRect χ s) = χ.LFunction s`. -/
theorem exp_logLRect {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {σ₁ T₀ : ℝ} (hσ₁ : σ₁ < 1) (hT₀ : 0 < T₀)
    (hzf : ∀ s : ℂ, σ₁ < s.re → |s.im| < T₀ → χ.LFunction s ≠ 0)
    {s : ℂ} (hre : σ₁ < s.re) (him : |s.im| < T₀) :
    Complex.exp (logLRect χ s) = χ.LFunction s :=
  (logLRect_spec hχ hσ₁ hT₀ hzf).2.1 s hre him

/-- On $\mathrm{Re} s > 1$ inside a zero-free half-strip, `logLRect χ` agrees with the
Euler logarithm `LSeries χ.eulerLogCoeff`. -/
theorem logLRect_eq_LSeries_eulerLogCoeff {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {σ₁ T₀ : ℝ} (hσ₁ : σ₁ < 1) (hT₀ : 0 < T₀)
    (hzf : ∀ s : ℂ, σ₁ < s.re → |s.im| < T₀ → χ.LFunction s ≠ 0)
    {s : ℂ} (hre : 1 < s.re) (him : |s.im| < T₀) :
    logLRect χ s = LSeries χ.eulerLogCoeff s :=
  (logLRect_spec hχ hσ₁ hT₀ hzf).2.2 s hre him

/-- Logarithmic upper bound on `‖LSeries χ.eulerLogCoeff s‖` for `1 < s.re`. -/
theorem norm_LSeries_eulerLogCoeff_le {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) :
    ‖LSeries χ.eulerLogCoeff s‖ ≤ Real.log (1 / (s.re - 1) + 2) + 2 := by
  have hsum_ζ := (1 : DirichletCharacter ℂ 1).LSeriesSummable_eulerLogCoeff
    (s := (s.re : ℂ)) (by simpa using hs)
  have hcoeff1 : (1 : DirichletCharacter ℂ 1).eulerLogCoeff =
      fun n : ℕ ↦ ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ) := by
    funext n
    rw [DirichletCharacter.eulerLogCoeff_apply, MulChar.one_apply (isUnit_of_subsingleton _),
      one_mul, Complex.ofReal_div]
  have hhas_re :
      HasSum (fun n : ℕ ↦
        ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) / (n : ℝ) ^ s.re)
        (Complex.logRiemannZeta (s.re : ℂ)).re := by
    have h1 := Complex.hasSum_re hsum_ζ.hasSum
    rw [← LSeries, ← Complex.logRiemannZeta_eq_LSeries_eulerLogCoeff] at h1
    refine h1.congr_fun fun n ↦ ?_
    rw [hcoeff1]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [LSeries.term_of_ne_zero hn0, ← Complex.ofReal_natCast,
        ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_div, Complex.ofReal_re]
  have hnorm_le : ‖LSeries χ.eulerLogCoeff s‖ ≤
      (Complex.logRiemannZeta (s.re : ℂ)).re := by
    rw [LSeries]
    refine tsum_of_norm_bounded hhas_re fun n ↦ ?_
    rcases le_or_gt n 1 with hn | hn
    · interval_cases n <;> simp
    · have hn0 : n ≠ 0 := by omega
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
      rw [LSeries.norm_term_eq, ite_eq_right hn0, DirichletCharacter.eulerLogCoeff_apply,
        norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Real.norm_of_nonneg hlog_pos.le]
      have h1 : ‖χ n‖ * ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) ≤
          ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hlog_pos.le
        simpa using mul_le_mul_of_nonneg_right (χ.norm_le_one n)
          ArithmeticFunction.vonMangoldt_nonneg
      exact div_le_div_of_nonneg_right h1 (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hζ := AnalyticNumberTheory.norm_logRiemannZeta_le (s := (s.re : ℂ)) (by simpa using hs)
  simp only [Complex.ofReal_re] at hζ
  exact hnorm_le.trans ((Complex.re_le_norm _).trans hζ)

/-! ### Part 3: Borel–Carathéodory bound on the contour rectangle -/

/-- Scaled zero-free constant $c_2 = \sqrt{\min(c_0, 1/4)/64}$ used for the Siegel–Walfisz
contour rectangle. -/
noncomputable def swParamC2 (c₀ : ℝ) : ℝ :=
  Real.sqrt (min c₀ (1 / 4) / 64)

/-- Definitional equality for `swParamC2`. -/
theorem swParamC2_def (c₀ : ℝ) : swParamC2 c₀ = Real.sqrt (min c₀ (1 / 4) / 64) := by rfl

/-- Explicit fourth-root threshold $w_0(c_0, B)$ for the Borel–Carathéodory contour bound. -/
noncomputable def swThreshold (c₀ B : ℝ) : ℝ :=
  let c₂ : ℝ := swParamC2 c₀
  max 2 (max (25 / (2 * c₂)) (max ((8 * B + 4) / c₂)
    (max (50 * c₂ / c₀) (max (1200 / c₂) (300 * (2 * Real.log (25 / c₂) + 4) / c₂)))))

/-- Definitional equality for `swThreshold`. -/
theorem swThreshold_def (c₀ B : ℝ) :
    swThreshold c₀ B =
      let c₂ : ℝ := swParamC2 c₀
      max 2 (max (25 / (2 * c₂)) (max ((8 * B + 4) / c₂)
        (max (50 * c₂ / c₀) (max (1200 / c₂) (300 * (2 * Real.log (25 / c₂) + 4) / c₂))))) := by
  rfl

/-- Positivity of `swParamC2 c₀` for `0 < c₀`. -/
theorem swParamC2_pos {c₀ : ℝ} (hc₀ : 0 < c₀) : 0 < swParamC2 c₀ := by
  rw [swParamC2_def]
  have : 0 < min c₀ (1 / 4) := lt_min hc₀ (by norm_num)
  exact Real.sqrt_pos.mpr (by positivity)

/-- Upper bound `swParamC2 c₀ ≤ 1 / 16`. -/
theorem swParamC2_le (c₀ : ℝ) : swParamC2 c₀ ≤ 1 / 16 := by
  rw [swParamC2_def]
  have h1 : min c₀ (1 / 4) / 64 ≤ (1 / 16 : ℝ) ^ 2 := by
    linarith [min_le_right c₀ (1 / 4 : ℝ)]
  exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq (by norm_num)])

/-- Lower bound `2 ≤ swThreshold c₀ B`. -/
theorem two_le_swThreshold (c₀ B : ℝ) : 2 ≤ swThreshold c₀ B := le_max_left _ _

/-- Lower bound `25 / (2 * swParamC2 c₀) ≤ swThreshold c₀ B`. -/
theorem div_two_swParamC2_le_swThreshold (c₀ B : ℝ) :
    25 / (2 * swParamC2 c₀) ≤ swThreshold c₀ B :=
  (le_max_left _ _).trans (le_max_right _ _)

private lemma log_two_mul_le_five_mul {w u : ℝ} (hw : 2 ≤ w) (hu : u = w ^ 4) :
    Real.log (2 * u) ≤ 5 * w := by
  have hw0 : 0 < w := by linarith
  have hu0 : 0 < u := by rw [hu]; positivity
  rw [Real.log_mul two_ne_zero hu0.ne', hu, Real.log_pow]
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlogw : Real.log w ≤ w := (Real.log_le_sub_one_of_pos hw0).trans (by linarith)
  push_cast; linarith

private lemma rpow_inv_four_le_two_mul {q : ℕ} {B w u : ℝ} (hB : 0 < B)
    (hw : 2 ≤ w) (hu : u = w ^ 4) (hq : (q : ℝ) ≤ (2 * u) ^ B) :
    (q : ℝ) ^ (1 / (4 * B)) ≤ 2 * w := by
  have hw0 : 0 < w := by linarith
  have hu0 : 0 < u := by rw [hu]; positivity
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h1 : (q : ℝ) ^ (1 / (4 * B)) ≤ ((2 * u) ^ B) ^ (1 / (4 * B)) :=
    Real.rpow_le_rpow hq0 hq (by positivity)
  rw [← Real.rpow_mul (by positivity),
    show B * (1 / (4 * B)) = (1 / 4 : ℝ) by field_simp,
    Real.mul_rpow zero_le_two hu0.le] at h1
  have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      _ = 2 := Real.rpow_one 2
  have huw : u ^ (1 / 4 : ℝ) = w := by
    rw [hu, ← Real.rpow_natCast w 4, ← Real.rpow_mul hw0.le]
    norm_num
  rw [huw] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right h2 hw0.le)

private lemma sw_zeroFree_halfStrip {c₀ B u : ℝ} {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hc₀ : 0 < c₀) (hB : 0 < B)
    (hzf : ∀ s : ℂ,
      1 - min (c₀ / (Real.log ((q : ℝ) * (|s.im| + 3)) + 2))
        (c₀ * (q : ℝ) ^ (-(1 / (4 * B)))) ≤ s.re → χ.LFunction s ≠ 0)
    (hq : (q : ℝ) ≤ (2 * u) ^ B) (hu_ge : (swThreshold c₀ B) ^ 4 ≤ u) :
    let c₂ : ℝ := swParamC2 c₀
    let T : ℝ := Real.exp (c₂ * Real.sqrt u)
    let σ₁ : ℝ := 1 - 25 * c₂ / Real.sqrt u
    Real.log ((q : ℝ) * (T + 4)) + 2 ≤ 2 * c₂ * Real.sqrt u ∧
      (∀ s : ℂ, σ₁ < s.re → |s.im| < T + 1 → χ.LFunction s ≠ 0) := by
  dsimp only
  set c₂ : ℝ := swParamC2 c₀
  set T : ℝ := Real.exp (c₂ * Real.sqrt u)
  set σ₁ : ℝ := 1 - 25 * c₂ / Real.sqrt u
  have hc₂_pos : 0 < c₂ := swParamC2_pos hc₀
  have hc₂_sq : c₂ ^ 2 = min c₀ (1 / 4) / 64 := by
    dsimp only [c₂]; rw [swParamC2_def, Real.sq_sqrt (by positivity)]
  have hw₀_ge2 : 2 ≤ swThreshold c₀ B := two_le_swThreshold c₀ B
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_ge
  set w : ℝ := Real.sqrt (Real.sqrt u)
  have hsqrt_u_eq : Real.sqrt u = w ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg u)).symm
  have hu_eq_w4 : u = w ^ 4 := by
    calc u = (Real.sqrt u) ^ 2 := (Real.sq_sqrt hu_pos.le).symm
      _ = (w ^ 2) ^ 2 := by rw [hsqrt_u_eq]
      _ = w ^ 4 := by ring
  have hw_ge_w₀ : swThreshold c₀ B ≤ w :=
    le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (Real.sqrt_nonneg _) (hu_eq_w4 ▸ hu_ge)
  have hw_ge2 : 2 ≤ w := hw₀_ge2.trans hw_ge_w₀
  have hw_pos : 0 < w := by linarith
  have hw_ge_25 : 25 / (2 * c₂) ≤ w :=
    (div_two_swParamC2_le_swThreshold c₀ B).trans hw_ge_w₀
  have hw_ge_B : (8 * B + 4) / c₂ ≤ w :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hw_ge_w₀
  have hw_ge_S : 50 * c₂ / c₀ ≤ w :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hw_ge_w₀
  have hT_ge4 : 4 ≤ T := by
    have hmul : 25 ≤ w * (2 * c₂) := (div_le_iff₀ (by positivity)).mp hw_ge_25
    have h1 : 2 ≤ c₂ * w ^ 2 := by nlinarith
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have he := Real.exp_one_gt_d9
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    exact he2.trans (Real.exp_le_exp.mpr (by rwa [hsqrt_u_eq]))
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hlog_qT : Real.log ((q : ℝ) * (T + 4)) + 2 ≤ 2 * c₂ * Real.sqrt u := by
    have hT4 : Real.log (T + 4) ≤ 1 + c₂ * w ^ 2 := by
      have h1 : Real.log (T + 4) ≤ Real.log (2 * T) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul two_ne_zero (by linarith), Real.log_exp, hsqrt_u_eq] at h1
      linarith [Real.log_two_lt_d9]
    have hqlog : Real.log (q : ℝ) ≤ 5 * B * w := by
      have h1 : Real.log (q : ℝ) ≤ Real.log ((2 * u) ^ B) := Real.log_le_log hq_pos hq
      rw [Real.log_rpow (by positivity)] at h1
      have h2 := log_two_mul_le_five_mul hw_ge2 hu_eq_w4
      nlinarith
    have hB_le : 5 * B * w + 3 ≤ c₂ * w ^ 2 := by
      have hmul : 8 * B + 4 ≤ w * c₂ := (div_le_iff₀ hc₂_pos).mp hw_ge_B
      nlinarith
    rw [Real.log_mul hq_pos.ne' (by linarith), hsqrt_u_eq]
    linarith
  refine ⟨hlog_qT, fun s hre him ↦ hzf s ?_⟩
  have hdvp : 25 * c₂ / Real.sqrt u ≤ c₀ / (Real.log ((q : ℝ) * (|s.im| + 3)) + 2) := by
    have hden_pos : 0 < Real.log ((q : ℝ) * (|s.im| + 3)) + 2 := by
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ (q : ℝ) * (|s.im| + 3) by
        nlinarith [abs_nonneg s.im])]
    have hden_le : Real.log ((q : ℝ) * (|s.im| + 3)) + 2 ≤ 2 * c₂ * Real.sqrt u := by
      have h1 : Real.log ((q : ℝ) * (|s.im| + 3)) ≤ Real.log ((q : ℝ) * (T + 4)) :=
        Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hq_pos.le)
      linarith
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hu_pos) hden_pos]
    have h64 : 50 * c₂ ^ 2 ≤ c₀ := by nlinarith [hc₂_sq, min_le_left c₀ (1 / 4 : ℝ)]
    have hmul := mul_le_mul_of_nonneg_left hden_le (show 0 ≤ 25 * c₂ by positivity)
    nlinarith [Real.sq_sqrt hu_pos.le, Real.sqrt_pos.mpr hu_pos]
  have hsiegel : 25 * c₂ / Real.sqrt u ≤ c₀ * (q : ℝ) ^ (-(1 / (4 * B))) := by
    have hqpow := rpow_inv_four_le_two_mul hB hw_ge2 hu_eq_w4 hq
    have hqpow_pos : 0 < (q : ℝ) ^ (1 / (4 * B)) := Real.rpow_pos_of_pos hq_pos _
    rw [Real.rpow_neg hq_pos.le, hsqrt_u_eq, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) hqpow_pos]
    have hS : 50 * c₂ ≤ w * c₀ := (div_le_iff₀ hc₀).mp hw_ge_S
    calc 25 * c₂ * (q : ℝ) ^ (1 / (4 * B)) ≤ 25 * c₂ * (2 * w) :=
          mul_le_mul_of_nonneg_left hqpow (by positivity)
      _ = (50 * c₂) * w := by ring
      _ ≤ (w * c₀) * w := mul_le_mul_of_nonneg_right hS hw_pos.le
      _ = c₀ * w ^ 2 := by ring
  linarith [le_min hdvp hsiegel]

/-- Uniform Borel–Carathéodory bound for `logLRect χ` on the contour rectangle
$[1 - \delta, 1 + \delta] \times [-T, T]$ under a Siegel-type zero-free region. -/
theorem norm_logLRect_le_borelCaratheodory {c₀ B u : ℝ} {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hc₀ : 0 < c₀) (hB : 0 < B)
    (hzf : ∀ s : ℂ,
      1 - min (c₀ / (Real.log ((q : ℝ) * (|s.im| + 3)) + 2))
        (c₀ * (q : ℝ) ^ (-(1 / (4 * B)))) ≤ s.re → χ.LFunction s ≠ 0)
    (hq : (q : ℝ) ≤ (2 * u) ^ B) (hu_ge : (swThreshold c₀ B) ^ 4 ≤ u) :
    let c₂ : ℝ := swParamC2 c₀
    let T : ℝ := Real.exp (c₂ * Real.sqrt u)
    let δ : ℝ := (2 / 25) * c₂ / Real.sqrt u
    let σ₁ : ℝ := 1 - 25 * c₂ / Real.sqrt u
    (∀ s : ℂ, σ₁ < s.re → |s.im| < T + 1 → χ.LFunction s ≠ 0) ∧
      (∀ s : ℂ, 1 - δ ≤ s.re → s.re ≤ 1 + δ → |s.im| ≤ T →
        ‖logLRect χ s‖ ≤ (1 / 25) * c₂ * Real.sqrt u) := by
  dsimp only
  obtain ⟨hlog_qT, hzf_rect⟩ := sw_zeroFree_halfStrip hc₀ hB hzf hq hu_ge
  refine ⟨hzf_rect, fun s hs_lo hs_hi hs_im ↦ ?_⟩
  set c₂ : ℝ := swParamC2 c₀
  set T : ℝ := Real.exp (c₂ * Real.sqrt u)
  set r : ℝ := 8 * c₂ / Real.sqrt u
  set R : ℝ := 3 * r
  set δ : ℝ := (2 / 25) * c₂ / Real.sqrt u
  set σ₁ : ℝ := 1 - 25 * c₂ / Real.sqrt u
  have hc₂_pos : 0 < c₂ := swParamC2_pos hc₀
  have hc₂_le : c₂ ≤ 1 / 16 := swParamC2_le c₀
  have hw₀_ge2 : 2 ≤ swThreshold c₀ B := two_le_swThreshold c₀ B
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_ge
  set w : ℝ := Real.sqrt (Real.sqrt u)
  have hsqrt_u_eq : Real.sqrt u = w ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg u)).symm
  have hu_eq_w4 : u = w ^ 4 := by
    calc u = (Real.sqrt u) ^ 2 := (Real.sq_sqrt hu_pos.le).symm
      _ = (w ^ 2) ^ 2 := by rw [hsqrt_u_eq]
      _ = w ^ 4 := by ring
  have hw_ge_w₀ : swThreshold c₀ B ≤ w :=
    le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (Real.sqrt_nonneg _) (hu_eq_w4 ▸ hu_ge)
  have hw_ge2 : 2 ≤ w := hw₀_ge2.trans hw_ge_w₀
  have hw_pos : 0 < w := by linarith
  have hw2_ge4 : 4 ≤ w ^ 2 := by nlinarith
  have hw_ge_1200 : 1200 / c₂ ≤ w :=
    (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hw_ge_w₀
  have hw_ge_log : 300 * (2 * Real.log (25 / c₂) + 4) / c₂ ≤ w :=
    (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hw_ge_w₀
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hT_pos : 0 < T := Real.exp_pos _
  have hσ₁_lt1 : σ₁ < 1 := by
    dsimp only [σ₁]
    linarith [div_pos (show 0 < 25 * c₂ by positivity) (Real.sqrt_pos.mpr hu_pos)]
  have hσ₁_gt_half : (1 / 2 : ℝ) < σ₁ := by
    dsimp only [σ₁]; rw [hsqrt_u_eq]
    have : 25 * c₂ / w ^ 2 < 1 / 2 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have hR_pos : 0 < R := by dsimp only [R, r]; positivity
  have hR_eq : R = 24 * c₂ / Real.sqrt u := by dsimp only [R, r]; ring
  have hR_lt1 : R < 1 := by rw [hR_eq, hsqrt_u_eq, div_lt_one (by positivity)]; nlinarith
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  let s₀ : ℂ := ((1 + δ : ℝ) : ℂ) + (s.im : ℂ) * Complex.I
  let f : ℂ → ℂ := fun z ↦ logLRect χ (s₀ + z)
  have hball_mem : ∀ z ∈ Metric.ball (0 : ℂ) R,
      σ₁ < (s₀ + z).re ∧ (s₀ + z).re < 2 ∧ |(s₀ + z).im| < T + 1 := by
    intro z hz
    have hz_norm : ‖z‖ < R := by simpa [Metric.mem_ball] using hz
    have hz_re := abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt hz_norm)
    have hz_im := (Complex.abs_im_le_norm z).trans_lt hz_norm
    have hre_eq : (s₀ + z).re = 1 + δ + z.re := by simp [s₀]
    have him_eq : (s₀ + z).im = s.im + z.im := by simp [s₀]
    have hδ_lt : δ < c₂ / Real.sqrt u := by
      dsimp only [δ]; exact div_lt_div_of_pos_right (by linarith) (Real.sqrt_pos.mpr hu_pos)
    have hR_le : R ≤ 24 * c₂ / Real.sqrt u := hR_eq.le
    have h24 : 24 * c₂ / Real.sqrt u + c₂ / Real.sqrt u = 25 * c₂ / Real.sqrt u := by ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hre_eq]; dsimp only [σ₁]; linarith
    · rw [hre_eq]; have : c₂ / Real.sqrt u < 1 / 2 := by
        rw [hsqrt_u_eq, div_lt_iff₀ (by positivity)]; nlinarith
      linarith
    · rw [him_eq]; linarith [abs_add_le s.im z.im]
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R) := by
    have hlog_d := differentiableOn_logLRect hχ hσ₁_lt1 (by linarith : 0 < T + 1) hzf_rect
    intro z hz
    have hm := hball_mem z hz
    have h1 := hlog_d.differentiableAt ((isOpen_halfStrip σ₁ (T + 1)).mem_nhds ⟨hm.1, hm.2.2⟩)
    exact (h1.comp z ((differentiableAt_const s₀).add differentiableAt_id)).differentiableWithinAt
  let M : ℝ := 2 * c₂ * Real.sqrt u
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hf_maps : Set.MapsTo f (Metric.ball (0 : ℂ) R) {u : ℂ | u.re ≤ M} := by
    intro z hz
    obtain ⟨hre_lo, hre_hi, him_lt⟩ := hball_mem z hz
    set v : ℂ := s₀ + z
    have hv_re_gt : (1 / 2 : ℝ) < v.re := hσ₁_gt_half.trans hre_lo
    have hv_norm : ‖v‖ ≤ T + 4 := by
      have h1 := Complex.norm_le_abs_re_add_abs_im v
      rw [abs_of_pos (by linarith : 0 < v.re)] at h1; linarith
    have hL_bd : ‖χ.LFunction v‖ ≤ 2 * (q : ℝ) * (T + 4) := by
      have h1 := χ.norm_LFunction_le_level_mul_norm_div_re hχ (by linarith : 0 < v.re)
      have h2 : (q : ℝ) * ‖v‖ / v.re ≤ (q : ℝ) * (T + 4) / (1 / 2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hv_norm hq_pos.le)
          (by norm_num) hv_re_gt.le
      linarith
    have hexp : Real.exp (f z).re = ‖χ.LFunction v‖ := by
      rw [← Complex.norm_exp, show f z = logLRect χ v from rfl,
        exp_logLRect hχ hσ₁_lt1 (by linarith : 0 < T + 1) hzf_rect hre_lo him_lt]
    change (f z).re ≤ M
    have h1 : (f z).re ≤ Real.log (2 * (q : ℝ) * (T + 4)) := by
      rw [← Real.log_exp (f z).re, hexp]
      exact Real.log_le_log (by rw [← hexp]; exact Real.exp_pos _) hL_bd
    rw [mul_assoc, Real.log_mul two_ne_zero (by positivity)] at h1
    linarith [Real.log_two_lt_d9, hlog_qT]
  let z₀ : ℂ := s - s₀
  have hz₀_norm : ‖z₀‖ ≤ R / 150 := by
    have hz₀_eq : z₀ = ((s.re - (1 + δ) : ℝ) : ℂ) :=
      Complex.ext (by simp [z₀, s₀]) (by simp [z₀, s₀])
    rw [hz₀_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    have hR150 : R / 150 = 2 * δ := by dsimp only [R, r, δ]; ring
    linarith
  have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hbc := Complex.borelCaratheodory hM_pos hf_diff hf_maps hR_pos hz₀_ball
  have hfz₀ : f z₀ = logLRect χ s := by dsimp only [f, z₀]; congr 1; ring
  have hf0_eq : f 0 = LSeries χ.eulerLogCoeff s₀ := by
    simp only [f, add_zero]
    exact logLRect_eq_LSeries_eulerLogCoeff hχ hσ₁_lt1 (by linarith : 0 < T + 1) hzf_rect
      (by simp [s₀, hδ_pos]) (by simp [s₀]; linarith)
  have hf0_bd : ‖f 0‖ ≤ (1 / 300) * c₂ * Real.sqrt u := by
    have h1 := norm_LSeries_eulerLogCoeff_le χ (s := s₀) (by simp [s₀, hδ_pos])
    rw [← hf0_eq, show s₀.re - 1 = δ by simp [s₀]] at h1
    have hinv_le : 1 / δ + 2 ≤ (25 / c₂) * w ^ 2 := by
      have hinv : 1 / δ = (25 / (2 * c₂)) * w ^ 2 := by
        dsimp only [δ]; rw [hsqrt_u_eq]; field_simp [hc₂_pos.ne']
      have h2le : (2 : ℝ) ≤ (25 / (2 * c₂)) * w ^ 2 := by
        have hc25 : (2 : ℝ) ≤ 25 / (2 * c₂) := by rw [le_div_iff₀ (by positivity)]; linarith
        have hw1 : (1 : ℝ) ≤ w ^ 2 := by linarith
        calc (2 : ℝ) = 2 * 1 := (mul_one 2).symm
          _ ≤ (25 / (2 * c₂)) * w ^ 2 := mul_le_mul hc25 hw1 zero_le_one (by positivity)
      have hadd : (25 / (2 * c₂)) * w ^ 2 + (25 / (2 * c₂)) * w ^ 2 = (25 / c₂) * w ^ 2 := by ring
      linarith
    have hlog_inv : Real.log (1 / δ + 2) ≤ Real.log (25 / c₂) + 2 * w := by
      calc Real.log (1 / δ + 2) ≤ Real.log ((25 / c₂) * w ^ 2) :=
            Real.log_le_log (by positivity) hinv_le
        _ = Real.log (25 / c₂) + 2 * Real.log w := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
        _ ≤ Real.log (25 / c₂) + 2 * w := by linarith [Real.log_le_sub_one_of_pos hw_pos]
    have hpart1 : 2 * w ≤ (1 / 600) * c₂ * w ^ 2 := by
      have hmul : 1200 ≤ w * c₂ := (div_le_iff₀ hc₂_pos).mp hw_ge_1200
      have hstep := mul_le_mul_of_nonneg_right hmul (show (0 : ℝ) ≤ w / 600 by positivity)
      linarith [show 1200 * (w / 600) = 2 * w by ring,
        show w * c₂ * (w / 600) = (1 / 600) * c₂ * w ^ 2 by ring]
    have hpart2 : Real.log (25 / c₂) + 2 ≤ (1 / 600) * c₂ * w ^ 2 := by
      have hmul : 300 * (2 * Real.log (25 / c₂) + 4) ≤ w * c₂ :=
        (div_le_iff₀ hc₂_pos).mp hw_ge_log
      have hlog_nn : 0 ≤ 2 * Real.log (25 / c₂) + 4 := by
        have h25ge1 : (1 : ℝ) ≤ 25 / c₂ := by rw [le_div_iff₀ hc₂_pos]; linarith
        linarith [Real.log_nonneg h25ge1]
      have hmul2 : 300 * (2 * Real.log (25 / c₂) + 4) ≤ (w * c₂) * w :=
        hmul.trans (le_mul_of_one_le_right (by positivity) (by linarith : (1 : ℝ) ≤ w))
      linarith [show (w * c₂) * w = c₂ * w ^ 2 by ring]
    rw [hsqrt_u_eq]; linarith
  have hden_ge : (4 / 5 : ℝ) * R ≤ R - ‖z₀‖ := by linarith
  have hterm1 : 2 * M * ‖z₀‖ / (R - ‖z₀‖) ≤ (1 / 30) * c₂ * Real.sqrt u := by
    have h1 : 2 * M * ‖z₀‖ / (R - ‖z₀‖) ≤ 2 * M * (R / 150) / ((4 / 5) * R) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hz₀_norm (by positivity))
        (by positivity) hden_ge
    have h2 : 2 * M * (R / 150) / ((4 / 5) * R) = (1 / 30) * c₂ * Real.sqrt u := by
      dsimp only [M]; field_simp [hR_pos.ne']; ring
    linarith
  have hterm2 : ‖f 0‖ * (R + ‖z₀‖) / (R - ‖z₀‖) ≤ 2 * ‖f 0‖ := by
    have h1 : ‖f 0‖ * (R + ‖z₀‖) / (R - ‖z₀‖) ≤ ‖f 0‖ * ((6 / 5) * R) / ((4 / 5) * R) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
        (by positivity) hden_ge
    have h2 : ‖f 0‖ * ((6 / 5) * R) / ((4 / 5) * R) = (3 / 2) * ‖f 0‖ := by
      field_simp [hR_pos.ne']; ring
    linarith [norm_nonneg (f 0)]
  rw [← hfz₀]
  linarith

end Papers.arxiv_2608_07198
