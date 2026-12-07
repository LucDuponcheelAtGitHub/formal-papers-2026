module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Verreault, "Almost sure upper bound
   for sums of random multiplicative functions and critical chaos", arXiv:2608.21354 (v2),
   https://arxiv.org/abs/2608.21354. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Multiplicative.Random.CriticalChaosPillars
public import PaperLib.NumberTheory.Multiplicative.Random.SparseGrid
public import Papers.arxiv_2608_21354.Arithmetic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sparse-Grid Interpolation, Critical Chaos Energy, and Fractional Moments (Sections 1.4, 2.4–2.5)

This module formalizes Conjecture 1.4 and Sections 2.4–2.5 of William Verreault, *"Almost sure
upper bound for sums of random multiplicative functions and critical chaos"* (`arXiv:2608.21354v2`),
under standard Lean axioms and the registered published critical-chaos moment inputs from
A. J. Harper (*Forum Math. Pi* 8 (2020), e1):

* Conjecture 1.4 (`SteinhausCriticalChaosLILConjecture` and
  `steinhausCriticalChaosLIL_unique_ae`): conjectural critical-chaos law of the iterated logarithm
  in the Steinhaus model as a pure `Prop` definition, together with almost-everywhere uniqueness of
  the limiting critical chaos mass `V_infty`;
* Lemma 2.4 (`lemma_sparse_grid` and `lemma_sparse_grid_sSup`): Lau–Tenenbaum–Wu sparse-grid
  reduction in both Steinhaus and Rademacher models;
* Lemma 2.5 (`lemma_critical_energy`): Parseval vertical-line formula for `smoothEnergy`,
  nonnegative mean-one `(ℱ_y)`-martingale structure of `criticalEnergy`, and uniform prime-jump
  bound `Z_p ≤ C Z_{p⁻}`;
* Lemma 2.6 (`lemma_critical_moment`): uniform fractional-moment bound `𝔼[Z_y^q] ≪ D_q(y)^q` for
  large `y` and `2/3 ≤ q < 1` in both Steinhaus and Rademacher models.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2608_21354

/-! ### Section 1.4: Conjectural critical-chaos law of the iterated logarithm -/

/-- **Conjecture 1.4 (Critical-chaos law of the iterated logarithm for Steinhaus RMFs).**
Asserts the existence of an almost surely positive measurable random variable `V_infty` such that
`√(log₂ y) · Z_y → V_infty` in probability as `y → ∞` and almost surely
`limsup_{x → ∞} ‖M_f(x)‖ / (√x · (log₂ x)^{1/4}) = √V_infty`. -/
def SteinhausCriticalChaosLILConjecture {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℕ → Ω → ℂ) : Prop :=
  RandomMultiplicative.SteinhausCriticalChaosLILConjecture μ f

/-- Unapplied definitional equation for `SteinhausCriticalChaosLILConjecture`. -/
theorem steinhausCriticalChaosLILConjecture_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℕ → Ω → ℂ) :
    SteinhausCriticalChaosLILConjecture μ f =
      RandomMultiplicative.SteinhausCriticalChaosLILConjecture μ f := by rfl

/-- Explicit expansion of `SteinhausCriticalChaosLILConjecture` in terms of `log2`. -/
@[simp]
theorem steinhausCriticalChaosLILConjecture_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℂ} :
    SteinhausCriticalChaosLILConjecture μ f ↔
      ∃ V_infty : Ω → ℝ, Measurable V_infty ∧ (∀ᵐ ω ∂μ, 0 < V_infty ω) ∧
        TendstoInMeasure μ (fun y : ℝ ↦ fun ω ↦
          Real.sqrt (log2 y) * RandomMultiplicative.criticalEnergy μ f y ω) atTop V_infty ∧
        ∀ᵐ ω ∂μ, Filter.limsup (fun x : ℝ ↦ (((‖RandomMultiplicative.partialSum f x ω‖ /
          (Real.sqrt x * (log2 x) ^ (1 / 4 : ℝ)) : ℝ) : EReal))) atTop =
          ((Real.sqrt (V_infty ω) : ℝ) : EReal) := by
  rw [steinhausCriticalChaosLILConjecture_def,
    RandomMultiplicative.steinhausCriticalChaosLILConjecture_iff]
  simp only [log2_apply]

/-- Almost-everywhere uniqueness of the critical-chaos mass `V_infty` in Conjecture 1.4: any two
random variables `V₁, V₂` to which `√(log₂ y) · Z_y` converges in `μ`-measure coincide `μ`-a.e. -/
theorem steinhausCriticalChaosLIL_unique_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℂ} {V₁ V₂ : Ω → ℝ}
    (h₁ : TendstoInMeasure μ (fun y : ℝ ↦ fun ω ↦
      Real.sqrt (log2 y) * RandomMultiplicative.criticalEnergy μ f y ω) atTop V₁)
    (h₂ : TendstoInMeasure μ (fun y : ℝ ↦ fun ω ↦
      Real.sqrt (log2 y) * RandomMultiplicative.criticalEnergy μ f y ω) atTop V₂) :
    V₁ =ᵐ[μ] V₂ :=
  tendstoInMeasure_ae_unique h₁ h₂

/-! ### Section 2.4: Reduction to test points by interpolation (Lemma 2.4) -/

/-- **Sparse-grid interpolation (Lemma 2.4).** For every `A > 0`, there exist `c₀ ∈ (0, 1)` and
`C > 0` (in fact `C = 1` suffices for `c₀ = 1 / (24 A + 114)`) such that, setting
`x_i = ⌊exp(i^{c₀})⌋₊`, almost surely for all sufficiently large `i` and all
`x ∈ (x_{i-1}, x_i]`, `‖M_f(x) - M_f(x_{i-1})‖ ≤ C √x_i / (log x_i)^A`. -/
theorem lemma_sparse_grid {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℂ}
    (hf : RandomMultiplicative.IsRandomMultiplicative μ f) {A : ℝ} (hA : 0 < A) :
    ∃ c₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ),
      ∀ᵐ ω ∂μ, ∀ᶠ i : ℕ in atTop,
        ∀ x : ℝ, (RandomMultiplicative.sparseGridPoint c₀ (i - 1) : ℝ) < x →
          x ≤ (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) →
          ‖RandomMultiplicative.partialSum f x ω -
              RandomMultiplicative.partialSum f
                (RandomMultiplicative.sparseGridPoint c₀ (i - 1) : ℝ) ω‖ ≤
            C * Real.sqrt (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) /
              (Real.log (RandomMultiplicative.sparseGridPoint c₀ i : ℝ)) ^ A := by
  obtain ⟨c₀, hc₀, hae⟩ := hf.exists_sparseGrid_interpolation hA
  refine ⟨c₀, hc₀, 1, zero_lt_one, ?_⟩
  filter_upwards [hae] with ω hω
  filter_upwards [hω] with i hi x hx1 hx2
  simpa only [one_mul] using hi x hx1 hx2

/-- Supremum formulation of **Lemma 2.4**: almost surely for all sufficiently large `i`,
`sSup ((fun x ↦ ‖M_f(x) - M_f(x_{i-1})‖) '' Ioc x_{i-1} x_i) ≤ C √x_i / (log x_i)^A`. -/
theorem lemma_sparse_grid_sSup {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℂ}
    (hf : RandomMultiplicative.IsRandomMultiplicative μ f) {A : ℝ} (hA : 0 < A) :
    ∃ c₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ),
      ∀ᵐ ω ∂μ, ∀ᶠ i : ℕ in atTop,
        sSup ((fun x : ℝ ↦ ‖RandomMultiplicative.partialSum f x ω -
            RandomMultiplicative.partialSum f
              (RandomMultiplicative.sparseGridPoint c₀ (i - 1) : ℝ) ω‖) ''
          Set.Ioc (RandomMultiplicative.sparseGridPoint c₀ (i - 1) : ℝ)
            (RandomMultiplicative.sparseGridPoint c₀ i : ℝ)) ≤
          C * Real.sqrt (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) /
            (Real.log (RandomMultiplicative.sparseGridPoint c₀ i : ℝ)) ^ A := by
  obtain ⟨c₀, hc₀, C, hC, hae⟩ := lemma_sparse_grid hf hA
  refine ⟨c₀, hc₀, C, hC, ?_⟩
  have hexp_lim : Tendsto (fun i : ℕ ↦ (i : ℝ) ^ c₀) atTop atTop :=
    (tendsto_rpow_atTop hc₀.1).comp tendsto_natCast_atTop_atTop
  have hgrid_ge3 : ∀ᶠ i : ℕ in atTop, 3 ≤ RandomMultiplicative.sparseGridPoint c₀ i := by
    filter_upwards [tendsto_atTop.mp hexp_lim 2] with i (hi : (2 : ℝ) ≤ (i : ℝ) ^ c₀)
    rw [RandomMultiplicative.sparseGridPoint_def]
    have h3 : (3 : ℝ) ≤ Real.exp ((i : ℝ) ^ c₀) := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have hp := pow_le_pow_left₀ (zero_le_two : (0 : ℝ) ≤ 2) h2 2
        rw [← Real.exp_nat_mul] at hp; norm_num at hp; exact hp
      linarith [Real.exp_le_exp.mpr hi]
    exact (Nat.le_floor_iff (Real.exp_pos _).le).mpr (by exact_mod_cast h3)
  filter_upwards [hae] with ω hω
  filter_upwards [hω, hgrid_ge3] with i hi hge3
  set x₁ := (RandomMultiplicative.sparseGridPoint c₀ (i - 1) : ℝ)
  set x₂ := (RandomMultiplicative.sparseGridPoint c₀ i : ℝ)
  have hx₂_ge3 : (3 : ℝ) ≤ x₂ := Nat.cast_le.mpr hge3
  have hlog_pos : 0 < Real.log x₂ := Real.log_pos (by linarith)
  have hrhs_nn : 0 ≤ C * Real.sqrt x₂ / (Real.log x₂) ^ A :=
    div_nonneg (mul_nonneg hC.le (Real.sqrt_nonneg _)) (Real.rpow_pos_of_pos hlog_pos A).le
  by_cases hlt : x₁ < x₂
  · refine csSup_le ((Set.nonempty_Ioc.mpr hlt).image _) ?_
    rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
    exact hi x hx1 hx2
  · have hemp : Set.Ioc x₁ x₂ = ∅ := Set.Ioc_eq_empty hlt
    rw [hemp, Set.image_empty, Real.sSup_empty]
    exact hrhs_nn

/-! ### Section 2.5: Critical chaos energy and fractional moments (Lemmas 2.5–2.6) -/

/-- **Critical energy Parseval identity, martingale structure, and prime-jump bound (Lemma 2.5).**
For any Steinhaus or Rademacher random multiplicative function `f`:
1. For every `y ≥ 1`, `𝓔_y = (2π)⁻¹ ∫_ℝ ‖F_y(1/2 + it) / (1/2 + it)‖² dt`;
2. `(Z_y)_{y ≥ 1}` (`criticalEnergy μ f y`) is nonnegative, `ℱ_y`-measurable, integrable, mean-one,
   and satisfies the martingale identity `𝔼[Z_y | ℱ_u] = Z_u` a.e. for `1 ≤ u ≤ y` (and
   `𝔼[Z_p | ℱ_{p⁻}] = Z_{p-1}` a.e. at every prime `p`);
3. There is an absolute constant `C > 0` (`C = 6`) such that `Z_p ≤ C Z_{p-1}` pointwise for every
   prime `p`. -/
theorem lemma_critical_energy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℂ}
    (hf : RandomMultiplicative.IsRandomMultiplicative μ f) :
    (∀ ⦃y : ℝ⦄, 1 ≤ y → ∀ ω : Ω,
      RandomMultiplicative.smoothEnergy f y ω =
        (1 / (2 * Real.pi)) * ∫ t : ℝ,
          ‖RandomMultiplicative.eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω /
            ((1 / 2 : ℝ) + (t : ℂ) * Complex.I)‖ ^ 2) ∧
    (∀ y : ℝ, ∀ ω : Ω, 0 ≤ RandomMultiplicative.criticalEnergy μ f y ω) ∧
    (∀ ⦃y : ℝ⦄, 1 ≤ y →
      Measurable[RandomMultiplicative.primeSigma f y]
        (RandomMultiplicative.criticalEnergy μ f y) ∧
      Integrable (RandomMultiplicative.criticalEnergy μ f y) μ ∧
      ∫ ω, RandomMultiplicative.criticalEnergy μ f y ω ∂μ = 1) ∧
    (∀ ⦃u y : ℝ⦄, 1 ≤ u → u ≤ y →
      μ[RandomMultiplicative.criticalEnergy μ f y | RandomMultiplicative.primeSigma f u] =ᵐ[μ]
        RandomMultiplicative.criticalEnergy μ f u) ∧
    (∀ ⦃p : ℕ⦄, p.Prime →
      μ[RandomMultiplicative.criticalEnergy μ f (p : ℝ) |
          RandomMultiplicative.strictPrimeSigma f p] =ᵐ[μ]
        RandomMultiplicative.criticalEnergy μ f ((p - 1 : ℕ) : ℝ)) ∧
    (∃ C > (0 : ℝ), ∀ ⦃p : ℕ⦄, p.Prime → ∀ ω : Ω,
      RandomMultiplicative.criticalEnergy μ f (p : ℝ) ω ≤
        C * RandomMultiplicative.criticalEnergy μ f ((p - 1 : ℕ) : ℝ) ω) :=
  ⟨fun _ hy ω ↦ hf.smoothEnergy_eq_spectral_integral hy ω,
    fun y ω ↦ RandomMultiplicative.criticalEnergy_nonneg μ f y ω,
    fun _ hy ↦ ⟨hf.measurable_criticalEnergy_primeSigma hy, hf.integrable_criticalEnergy hy,
      hf.integral_criticalEnergy_eq_one hy⟩,
    fun _ _ hu huy ↦ hf.condExp_criticalEnergy_primeSigma hu huy,
    fun _ hp ↦ hf.condExp_criticalEnergy_prime_strictPrimeSigma hp,
    ⟨6, by norm_num, fun _ hp ω ↦ hf.criticalEnergy_prime_le_mul_pred hp ω⟩⟩

/-! #### Private helpers for Lemma 2.6 -/

private lemma integrable_inv_quarter_add_sq_aux :
    Integrable (fun t : ℝ ↦ ((1 / 4 : ℝ) + t ^ 2)⁻¹) := by
  have heq : (fun t : ℝ ↦ ((1 / 4 : ℝ) + t ^ 2)⁻¹) = fun t ↦ 4 * (1 + (2 * t) ^ 2)⁻¹ := by
    ext t
    have hpos : (0 : ℝ) < 1 / 4 + t ^ 2 := by positivity
    have hpos2 : (0 : ℝ) < 1 + (2 * t) ^ 2 := by positivity
    field_simp [hpos.ne', hpos2.ne']; ring
  rw [heq]
  exact (integrable_inv_one_add_mul_sq two_ne_zero).const_mul 4

private def twistedSteinhaus {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℤ) (n : ℕ) (ω : Ω) : ℂ :=
  if n = 0 then 0 else f n ω * (n : ℂ) ^ (-((N : ℂ) * Complex.I))

private lemma natCast_cpow_imag_eq_exp {n : ℕ} (hn : n ≠ 0) (s : ℂ) :
    (n : ℂ) ^ s = Complex.exp (((Real.log (n : ℝ) : ℝ) : ℂ) * s) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
    ← Complex.ofReal_log hn_pos.le]

private lemma continuous_eulerProd_vertical {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    {y : ℝ} (hy : 1 ≤ y) (ω : Ω) :
    Continuous (fun t : ℝ ↦
      RandomMultiplicative.eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω) := by
  have hcpow : ∀ p ∈ Nat.primesLE ⌊y⌋₊,
      Continuous (fun t : ℝ ↦ (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) :=
    fun p hp ↦ by
      have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.ne_zero
      have hfn : (fun t : ℝ ↦ (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) =
          fun t : ℝ ↦ Complex.exp
            (Complex.log (p : ℂ) * (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) :=
        funext fun _ ↦ Complex.cpow_def_of_ne_zero hp0 _
      rw [hfn]; fun_prop
  rcases RandomMultiplicative.isRandomMultiplicative_iff.mp hf with hS | hR
  · have hfn : (fun t : ℝ ↦ RandomMultiplicative.eulerProd f y
        ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω) =
        fun t : ℝ ↦ ∏ p ∈ Nat.primesLE ⌊y⌋₊,
          (1 - f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹ :=
      funext fun t ↦
        hS.eulerProd_eq_prod hy (s := (1 / 2 : ℝ) + (t : ℂ) * Complex.I) (by simp) ω
    rw [hfn]
    refine continuous_finsetProd _ fun p hp ↦
      Continuous.inv₀ (continuous_const.sub (continuous_const.mul (hcpow p hp))) fun t h0 ↦ ?_
    have hp_p := (Nat.mem_primesLE.mp hp).2
    have hlt1 : ‖f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ < 1 := by
      rw [norm_mul, hS.norm_prime hp_p ω, one_mul,
        natCast_cpow_imag_eq_exp hp_p.ne_zero, Complex.norm_exp]
      have hre : (((Real.log (p : ℝ) : ℝ) : ℂ) *
          -((1 / 2 : ℝ) + (t : ℂ) * Complex.I)).re = -(1 / 2 : ℝ) * Real.log (p : ℝ) := by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
          Complex.neg_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
        ring
      rw [hre, Real.exp_lt_one_iff]
      have : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_p.one_lt)
      linarith
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt1
    exact lt_irrefl 1 hlt1
  · have hfn : (fun t : ℝ ↦ RandomMultiplicative.eulerProd f y
        ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω) =
        fun t : ℝ ↦ ∏ p ∈ Nat.primesLE ⌊y⌋₊,
          (1 + f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) :=
      funext fun t ↦ hR.eulerProd_eq_prod hy _ ω
    rw [hfn]
    exact continuous_finsetProd _ fun p hp ↦
      continuous_const.add (continuous_const.mul (hcpow p hp))

private lemma isSteinhausRandomMult_twistedSteinhaus {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsSteinhausRandomMult μ f)
    (N : ℤ) :
    RandomMultiplicative.IsSteinhausRandomMult μ (twistedSteinhaus f N) := by
  rw [RandomMultiplicative.isSteinhausRandomMult_iff]
  refine ⟨?_, fun _ ↦ by simp [twistedSteinhaus], ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    by_cases hn : n = 0
    · subst hn; exact measurable_const
    · have heq : twistedSteinhaus f N n = fun ω ↦ f n ω * (n : ℂ) ^ (-((N : ℂ) * Complex.I)) :=
        funext fun _ ↦ by simp [twistedSteinhaus, hn]
      rw [heq]
      exact (hf.measurable n).mul_const _
  · intro ω
    simp [twistedSteinhaus, hf.apply_one]
  · intro m n ω
    rcases eq_or_ne m 0 with rfl | hm
    · simp [twistedSteinhaus]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [twistedSteinhaus]
    have hmn : m * n ≠ 0 := mul_ne_zero hm hn
    simp only [twistedSteinhaus, hm, hn, hmn, ↓reduceIte, hf.map_mul]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [natCast_cpow_imag_eq_exp hmn, natCast_cpow_imag_eq_exp hm, natCast_cpow_imag_eq_exp hn]
    have hlog : ((Real.log ((m * n : ℕ) : ℝ) : ℝ) : ℂ) =
        ((Real.log (m : ℝ) : ℝ) : ℂ) + ((Real.log (n : ℝ) : ℝ) : ℂ) := by
      rw [Nat.cast_mul, Real.log_mul hm_pos.ne' hn_pos.ne', Complex.ofReal_add]
    rw [hlog, add_mul, Complex.exp_add]
    ring
  · intro p hp ω
    simp only [twistedSteinhaus, hp.ne_zero, ↓reduceIte, norm_mul, hf.norm_prime hp ω, one_mul]
    rw [natCast_cpow_imag_eq_exp hp.ne_zero, Complex.norm_exp]
    have hre : (((Real.log (p : ℝ) : ℝ) : ℂ) * -((N : ℂ) * Complex.I)).re = 0 := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
        Complex.neg_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre, Real.exp_zero]
  · have heq : (fun p : {p : ℕ // p.Prime} ↦ twistedSteinhaus f N p.1) =
        fun p ↦ (fun z : ℂ ↦ z * (p.1 : ℂ) ^ (-((N : ℂ) * Complex.I))) ∘ f p.1 :=
      funext fun p ↦ funext fun ω ↦ by simp [twistedSteinhaus, p.2.ne_zero]
    rw [heq]
    exact hf.iIndepFun_prime.comp (fun p z ↦ z * (p.1 : ℂ) ^ (-((N : ℂ) * Complex.I)))
      (fun _ ↦ measurable_id.mul_const _)
  · intro p
    let u₀ : Circle := Circle.exp (-(N : ℝ) * Real.log (p.1 : ℝ))
    have hu₀ : (u₀ : ℂ) = (p.1 : ℂ) ^ (-((N : ℂ) * Complex.I)) := by
      rw [Circle.coe_exp, natCast_cpow_imag_eq_exp p.2.ne_zero]
      congr 1
      rw [show (N : ℂ) = ((N : ℝ) : ℂ) by simp]
      push_cast
      ring
    have hfN_eq : twistedSteinhaus f N p.1 = (fun z : ℂ ↦ (u₀ : ℂ) * z) ∘ f p.1 :=
      funext fun ω ↦ by
        simp only [twistedSteinhaus, p.2.ne_zero, ↓reduceIte, Function.comp_apply, hu₀, mul_comm]
    have hmul_meas : Measurable (fun z : ℂ ↦ (u₀ : ℂ) * z) := measurable_const_mul _
    have hmap_p : Measure.map (f p.1) μ =
        Measure.map (fun u : Circle ↦ (u : ℂ)) (TauCeti.haarProb Circle) := hf.map_prime p.2
    rw [hfN_eq, ← Measure.map_map hmul_meas (hf.measurable p.1), hmap_p,
      Measure.map_map hmul_meas Circle.measurable_coe]
    have hcoe_comp : ((fun z : ℂ ↦ (u₀ : ℂ) * z) ∘ (fun u : Circle ↦ (u : ℂ))) =
        ((fun u : Circle ↦ (u : ℂ)) ∘ (fun u : Circle ↦ u₀ * u)) :=
      funext fun u ↦ (Circle.coe_mul u₀ u).symm
    rw [hcoe_comp, ← Measure.map_map Circle.measurable_coe (measurable_const_mul u₀)]
    congr 1
    exact Measure.ext fun s hs ↦ by
      rw [Measure.map_apply (measurable_const_mul u₀) hs, measure_preimage_mul]

private lemma localEulerEnergy_twistedSteinhaus {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsSteinhausRandomMult μ f)
    {y : ℝ} (hy : 1 ≤ y) (N : ℤ) (ω : Ω) :
    RandomMultiplicative.localEulerEnergy (twistedSteinhaus f N) y 0 ω =
      RandomMultiplicative.localEulerEnergy f y N ω := by
  have hfN := isSteinhausRandomMult_twistedSteinhaus hf N
  have heuler : ∀ t : ℝ,
      RandomMultiplicative.eulerProd (twistedSteinhaus f N) y
        ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω =
      RandomMultiplicative.eulerProd f y
        ((1 / 2 : ℝ) + (((t + (N : ℝ) : ℝ) : ℂ)) * Complex.I) ω := fun t ↦ by
    rw [hfN.eulerProd_eq_prod hy (s := (1 / 2 : ℝ) + (t : ℂ) * Complex.I) (by simp) ω,
      hf.eulerProd_eq_prod hy (s := (1 / 2 : ℝ) + (((t + (N : ℝ) : ℝ) : ℂ)) * Complex.I)
        (by simp) ω]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_ne : p ≠ 0 := (Nat.mem_primesLE.mp hp).2.ne_zero
    simp only [twistedSteinhaus, hp_ne, ↓reduceIte, mul_assoc]
    congr 2
    rw [natCast_cpow_imag_eq_exp hp_ne, natCast_cpow_imag_eq_exp hp_ne,
      natCast_cpow_imag_eq_exp hp_ne, ← Complex.exp_add]
    congr 1
    simp only [Complex.ofReal_add, Complex.ofReal_intCast]
    ring
  rw [RandomMultiplicative.localEulerEnergy_def, RandomMultiplicative.localEulerEnergy_def]
  congr 1
  simp_rw [heuler]
  let g : ℝ → ℝ := fun u ↦
    ‖RandomMultiplicative.eulerProd f y ((1 / 2 : ℝ) + (u : ℂ) * Complex.I) ω‖ ^ 2
  change (∫ t in Set.Icc ((0 : ℤ) - 1 / 2 : ℝ) ((0 : ℤ) + 1 / 2 : ℝ), g (t + (N : ℝ))) =
    ∫ u in Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2), g u
  rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_add_right g (N : ℝ)]
  have hL : ((0 : ℤ) - 1 / 2 : ℝ) + (N : ℝ) = (N : ℝ) - 1 / 2 := by push_cast; ring
  have hR : ((0 : ℤ) + 1 / 2 : ℝ) + (N : ℝ) = (N : ℝ) + 1 / 2 := by push_cast; ring
  rw [hL, hR]

private lemma add_rpow_le_rpow_add {x y q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hq0 : 0 < q)
    (hq1 : q ≤ 1) :
    (x + y) ^ q ≤ x ^ q + y ^ q := by
  by_cases hxy : x + y = 0
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0, Real.zero_rpow hq0.ne']
  · have hpos : 0 < x + y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hxy)
    have hunit : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u ≤ u ^ q := fun u hu0 hu1 ↦ by
      rcases eq_or_lt_of_le hu0 with rfl | hupos
      · simp [Real.zero_rpow hq0.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge hupos hu1 hq1
    have hu := hunit (x / (x + y)) (div_nonneg hx hpos.le) ((div_le_one hpos).mpr (by linarith))
    have hv := hunit (y / (x + y)) (div_nonneg hy hpos.le) ((div_le_one hpos).mpr (by linarith))
    rw [Real.div_rpow hx hpos.le] at hu
    rw [Real.div_rpow hy hpos.le] at hv
    have hsum1 : x / (x + y) + y / (x + y) = 1 := by rw [← add_div, div_self hpos.ne']
    have hdiv_ge : 1 ≤ (x ^ q + y ^ q) / (x + y) ^ q := by
      rw [add_div]
      linarith
    exact (one_le_div (Real.rpow_pos_of_pos hpos q)).mp hdiv_ge

private lemma finset_sum_rpow_le {ι : Type*} (s : Finset ι) {a : ι → ℝ} {q : ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (∑ i ∈ s, a i) ^ q ≤ ∑ i ∈ s, (a i) ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hq0.ne']
  | insert i t hit ih =>
    rw [Finset.sum_insert hit, Finset.sum_insert hit]
    have hi : 0 ≤ a i := ha i (Finset.mem_insert_self i t)
    have ht_elem : ∀ j ∈ t, 0 ≤ a j := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have ht_sum : 0 ≤ ∑ j ∈ t, a j := Finset.sum_nonneg ht_elem
    exact (add_rpow_le_rpow_add hi ht_sum hq0 hq1).trans (add_le_add le_rfl (ih ht_elem))

private lemma sum_Icc_rpow_neg_four_thirds_le (M K : ℕ) (hM : 1 ≤ M) :
    (∑ n ∈ Finset.Icc (M + 1) K, (n : ℝ) ^ (-(4 / 3 : ℝ))) ≤
      3 * (M : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have hstep : ∀ a : ℕ, 1 ≤ a →
      ((a + 1 : ℕ) : ℝ) ^ (-(4 / 3 : ℝ)) ≤
        3 * ((a : ℝ) ^ (-(1 / 3 : ℝ)) - ((a + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) := by
    intro a ha
    let φ : ℝ → ℝ := fun x ↦ -3 * x ^ (-(1 / 3 : ℝ))
    let φ' : ℝ → ℝ := fun x ↦ x ^ (-(4 / 3 : ℝ))
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have hderiv : ∀ x ∈ Set.Ioo (a : ℝ) ((a + 1 : ℕ) : ℝ), HasDerivAt φ (φ' x) x := by
      intro x hx
      have hx_pos : 0 < x := ha_pos.trans hx.1
      have hd := (Real.hasDerivAt_rpow_const (p := -(1 / 3 : ℝ)) (Or.inl hx_pos.ne')).const_mul (-3)
      refine hd.congr_deriv ?_
      dsimp [φ']
      rw [show -(1 / 3 : ℝ) - 1 = -(4 / 3 : ℝ) by norm_num]
      ring
    have hcont : ContinuousOn φ (Set.Icc (a : ℝ) ((a + 1 : ℕ) : ℝ)) := by
      refine ContinuousOn.const_mul (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ ?_) _
      exact Or.inl (ha_pos.trans_le hx.1).ne'
    have hlt : (a : ℝ) < ((a + 1 : ℕ) : ℝ) := by push_cast; linarith
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hlt hcont hderiv
    have hsub1 : ((a + 1 : ℕ) : ℝ) - (a : ℝ) = 1 := by push_cast; ring
    rw [hsub1, div_one] at hslope
    have hc_le : ((a + 1 : ℕ) : ℝ) ^ (-(4 / 3 : ℝ)) ≤ c ^ (-(4 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (ha_pos.trans hc.1) hc.2.le (by norm_num)
    dsimp [φ, φ'] at hslope
    linarith
  by_cases hMK : K < M + 1
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg M) _)
  · obtain ⟨d, rfl⟩ : ∃ d, K = M + d := ⟨K - M, by omega⟩
    clear hMK
    have htel : (∑ n ∈ Finset.Icc (M + 1) (M + d), (n : ℝ) ^ (-(4 / 3 : ℝ))) ≤
        3 * ((M : ℝ) ^ (-(1 / 3 : ℝ)) - ((M + d : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) := by
      induction d with
      | zero =>
        rw [Nat.add_zero, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        simp
      | succ d ih =>
        have hsplit : Finset.Icc (M + 1) (M + (d + 1)) =
            insert (M + d + 1) (Finset.Icc (M + 1) (M + d)) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : M + d + 1 ∉ Finset.Icc (M + 1) (M + d) := by simp [Finset.mem_Icc]
        rw [hsplit, Finset.sum_insert hnot]
        have hst := hstep (M + d) (by omega)
        have hcast : ((M + (d + 1) : ℕ) : ℝ) = ((M + d + 1 : ℕ) : ℝ) := rfl
        rw [hcast]
        linarith
    have hnn : 0 ≤ ((M + d : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    linarith

private lemma sum_Icc_neg_to_pos (K : ℕ) (φ : ℤ → ℝ) :
    (∑ N ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), φ N) =
      φ 0 + (∑ n ∈ Finset.Icc (1 : ℕ) K, φ (n : ℤ)) +
        ∑ n ∈ Finset.Icc (1 : ℕ) K, φ (-(n : ℤ)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hIcc_Z : Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) =
        insert ((K + 1 : ℕ) : ℤ)
          (insert (-((K + 1 : ℕ) : ℤ)) (Finset.Icc (-(K : ℤ)) (K : ℤ))) := by
      ext N; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : ((K + 1 : ℕ) : ℤ) ∉
        insert (-((K + 1 : ℕ) : ℤ)) (Finset.Icc (-(K : ℤ)) (K : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : -((K + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    have hIcc_N : Finset.Icc (1 : ℕ) (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotN : K + 1 ∉ Finset.Icc 1 K := by simp [Finset.mem_Icc]
    rw [hIcc_Z, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih, hIcc_N,
      Finset.sum_insert hnotN, Finset.sum_insert hnotN]
    ring

private lemma integrable_localEulerEnergy_rpow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    {y q : ℝ} (hy : 1 < y) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (N : ℤ) :
    Integrable (fun ω ↦ (RandomMultiplicative.localEulerEnergy f y N ω) ^ q) μ := by
  have := hf.isProbabilityMeasure
  have hH_int : Integrable (RandomMultiplicative.localEulerEnergy f y N) μ := by
    refine Integrable.of_bound (hf.measurable_localEulerEnergy hy.le N).aestronglyMeasurable
      ((1 / Real.log y) * (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) ^ 2)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (RandomMultiplicative.localEulerEnergy_nonneg f hy.le N ω),
      RandomMultiplicative.localEulerEnergy_def]
    refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (Real.log_nonneg hy.le))
    set B := ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
    have hcont : Continuous (fun t : ℝ ↦
        ‖RandomMultiplicative.eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2) :=
      (continuous_eulerProd_vertical hf hy.le ω).norm.pow 2
    calc (∫ t in Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2),
          ‖RandomMultiplicative.eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2)
        ≤ ∫ _t in Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2), B ^ 2 := by
          refine setIntegral_mono (hcont.continuousOn.integrableOn_compact isCompact_Icc)
            (integrableOn_const (by simp [Real.volume_Icc])) fun t ↦ ?_
          have hle := hf.norm_eulerProd_le_prod hy.le
            (s := (1 / 2 : ℝ) + (t : ℂ) * Complex.I) (by simp) ω
          have hs_re : ((1 / 2 : ℝ) + (t : ℂ) * Complex.I).re = 1 / 2 := by simp
          rw [hs_re] at hle
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = B ^ 2 := by
          rw [setIntegral_const, Measure.real, Real.volume_Icc]
          have hlen : ((N : ℝ) + 1 / 2) - ((N : ℝ) - 1 / 2) = 1 := by ring
          rw [hlen, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
  have hmaj : Integrable (fun ω ↦ q * RandomMultiplicative.localEulerEnergy f y N ω + (1 - q)) μ :=
    (hH_int.const_mul q).add (integrable_const (1 - q))
  refine hmaj.mono' ((hf.measurable_localEulerEnergy hy.le N).pow_const q).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg
    (RandomMultiplicative.localEulerEnergy_nonneg f hy.le N ω) q)]
  simpa using Real.geom_mean_le_arith_mean2_weighted hq0 (sub_nonneg.mpr hq1)
    (RandomMultiplicative.localEulerEnergy_nonneg f hy.le N ω) zero_le_one (by ring)

private lemma rademacher_center_energy_moment_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRademacherRandomMult μ f)
    {y q : ℝ} (hy : Real.exp (Real.exp 5) ≤ y) (hq0 : 2 / 3 ≤ q) (hq1 : q < 1)
    {C_Cf : ℝ} (hC_Cf_pos : 0 < C_Cf)
    (hCf_le : RandomMultiplicative.eulerMeanSq μ f y ≤ C_Cf * Real.log y) :
    ∫ ω, (RandomMultiplicative.localEulerEnergy f y 0 ω) ^ q ∂μ ≤
      ∫ ω, (RandomMultiplicative.puncturedLocalEulerEnergy f y 0 ω) ^ q ∂μ +
        max 1 (2 * C_Cf) * (RandomMultiplicative.criticalChaosScale q y) ^ q := by
  have := hf.isProbabilityMeasure
  have hq_nn : 0 ≤ q := by linarith
  have hy_gt1 : 1 < y := by
    have : (1 : ℝ) < Real.exp (Real.exp 5) := Real.one_lt_exp_iff.mpr (Real.exp_pos 5)
    linarith
  have hll_ge5 : 5 ≤ Real.log (Real.log y) := by
    have h1 : Real.exp 5 ≤ Real.log y :=
      (Real.le_log_iff_exp_le (zero_lt_one.trans hy_gt1)).mpr hy
    exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 5) h1)).mpr h1
  set δ := (Real.log (Real.log y)) ^ (-(1 / 2 : ℝ))
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by linarith) _
  have hδ_lt_half : δ < 1 / 2 := by
    calc δ < (4 : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_lt_rpow_of_neg (by norm_num) (by linarith) (by norm_num)
      _ = 1 / 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
          norm_num
  have hδ_le_Dq : δ ≤ RandomMultiplicative.criticalChaosScale q y := by
    rw [RandomMultiplicative.criticalChaosScale_def, le_min_iff]
    refine ⟨by linarith, ?_⟩
    have hsqrt_inv : δ = 1 / Real.sqrt (Real.log (Real.log y)) := by
      dsimp [δ]
      rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow, one_div]
    rw [hsqrt_inv]
    have hsqrt_pos : 0 < Real.sqrt (Real.log (Real.log y)) := Real.sqrt_pos.mpr (by linarith)
    refine one_div_le_one_div_of_le (mul_pos (sub_pos.mpr hq1) hsqrt_pos) ?_
    exact mul_le_of_le_one_left hsqrt_pos.le (by linarith)
  let centerE : Ω → ℝ := fun ω ↦
    (1 / Real.log y) * ∫ t in Set.Icc (-δ) δ,
      ‖RandomMultiplicative.eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2
  have hcenter_nn : ∀ ω, 0 ≤ centerE ω := fun ω ↦
    mul_nonneg (one_div_nonneg.mpr (Real.log_nonneg hy_gt1.le))
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have hcont_ω : ∀ ω : Ω, Continuous (fun t : ℝ ↦
      ‖RandomMultiplicative.eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2) :=
    fun ω ↦ (continuous_eulerProd_vertical hf.isRandomMultiplicative hy_gt1.le ω).norm.pow 2
  have hH0_le : ∀ ω : Ω, RandomMultiplicative.localEulerEnergy f y 0 ω ≤
      RandomMultiplicative.puncturedLocalEulerEnergy f y 0 ω + centerE ω := by
    intro ω
    rw [RandomMultiplicative.localEulerEnergy_def,
      RandomMultiplicative.puncturedLocalEulerEnergy_def]
    dsimp [centerE]
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (Real.log_nonneg hy_gt1.le))
    set g := fun t : ℝ ↦
      ‖RandomMultiplicative.eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2
    let I0 := Set.Icc ((0 : ℤ) - 1 / 2 : ℝ) ((0 : ℤ) + 1 / 2 : ℝ)
    let P0 := {t : ℝ | t ∈ I0 ∧ δ < |t|}
    have hP0_sub : P0 ⊆ I0 := fun _ h ↦ (Set.mem_ofPred_eq.mp h).1
    have hP0_meas : MeasurableSet P0 :=
      measurableSet_Icc.inter (measurableSet_lt measurable_const continuous_abs.measurable)
    have hsub_I0 : Set.Icc (-δ) δ ⊆ I0 := fun t ht ↦ by
      simp only [I0, Int.cast_zero, zero_sub, zero_add, Set.mem_Icc] at ht ⊢
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hg_int : IntegrableOn g I0 := (hcont_ω ω).continuousOn.integrableOn_compact isCompact_Icc
    rw [← integral_indicator measurableSet_Icc, ← integral_indicator hP0_meas,
      ← integral_indicator measurableSet_Icc,
      ← integral_add ((hg_int.mono_set hP0_sub).integrable_indicator hP0_meas)
        ((hg_int.mono_set hsub_I0).integrable_indicator measurableSet_Icc)]
    refine integral_mono (hg_int.integrable_indicator measurableSet_Icc)
      (((hg_int.mono_set hP0_sub).integrable_indicator hP0_meas).add
        ((hg_int.mono_set hsub_I0).integrable_indicator measurableSet_Icc)) fun t ↦ ?_
    change I0.indicator g t ≤ P0.indicator g t + (Set.Icc (-δ) δ).indicator g t
    by_cases ht : t ∈ I0
    · by_cases habs : δ < |t|
      · have hp : t ∈ P0 := ⟨ht, habs⟩
        have hc : 0 ≤ (Set.Icc (-δ) δ).indicator g t :=
          Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) t
        rw [Set.indicator_of_mem ht, Set.indicator_of_mem hp]
        linarith
      · push Not at habs
        have hmem_δ : t ∈ Set.Icc (-δ) δ := abs_le.mp habs
        have hp : 0 ≤ P0.indicator g t := Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) t
        rw [Set.indicator_of_mem ht, Set.indicator_of_mem hmem_δ]
        linarith
    · rw [Set.indicator_of_notMem ht]
      exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) t)
        (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) t)
  have hprod_meas : Measurable (fun p_ωt : Ω × ℝ ↦
      ‖RandomMultiplicative.eulerProd f y
        ((1 / 2 : ℝ) + (p_ωt.2 : ℂ) * Complex.I) p_ωt.1‖ ^ 2) := by
    rw [show (fun p_ωt : Ω × ℝ ↦
        ‖RandomMultiplicative.eulerProd f y
          ((1 / 2 : ℝ) + (p_ωt.2 : ℂ) * Complex.I) p_ωt.1‖ ^ 2) =
        fun p_ωt ↦ ‖∏ p ∈ Nat.primesLE ⌊y⌋₊,
          (1 + f p p_ωt.1 * (p : ℂ) ^ (-((1 / 2 : ℝ) + (p_ωt.2 : ℂ) * Complex.I)))‖ ^ 2 from
        funext fun ⟨ω, t⟩ ↦ by rw [hf.eulerProd_eq_prod hy_gt1.le _ ω]]
    refine ((Finset.measurable_prod _ fun p hp ↦ measurable_const.add ?_).norm).pow_const 2
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.ne_zero
    rw [show (fun p_ωt : Ω × ℝ ↦
        f p p_ωt.1 * (p : ℂ) ^ (-((1 / 2 : ℝ) + (p_ωt.2 : ℂ) * Complex.I))) =
        fun p_ωt ↦ f p p_ωt.1 * Complex.exp (Complex.log (p : ℂ) *
          (-((1 / 2 : ℝ) + (p_ωt.2 : ℂ) * Complex.I))) from
        funext fun _ ↦ by rw [Complex.cpow_def_of_ne_zero hp0]]
    exact ((hf.measurable p).comp measurable_fst).mul
      (Complex.continuous_exp.measurable.comp
        (measurable_const.mul ((measurable_const.add
          ((Complex.continuous_ofReal.measurable.comp measurable_snd).mul_const _)).neg)))
  let ν_δ : Measure ℝ := volume.restrict (Set.Icc (-δ) δ)
  have hν_univ : ν_δ Set.univ = ENNReal.ofReal (2 * δ) := by
    simp only [ν_δ, Measure.restrict_apply_univ, Real.volume_Icc]
    congr 1; ring
  have hν_fin : IsFiniteMeasure ν_δ := ⟨by rw [hν_univ]; exact ENNReal.ofReal_lt_top⟩
  have hcenter_meas : StronglyMeasurable centerE := by
    dsimp [centerE]
    exact (hprod_meas.stronglyMeasurable.integral_prod_right' (ν := ν_δ)).const_mul _
  set B := ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
  have hprod_int : Integrable (fun p_ωt : Ω × ℝ ↦
      ‖RandomMultiplicative.eulerProd f y ((1 / 2 : ℝ) + (p_ωt.2 : ℂ) * Complex.I) p_ωt.1‖ ^ 2)
      (μ.prod ν_δ) := by
    refine Integrable.of_bound hprod_meas.aestronglyMeasurable (B ^ 2)
      (Eventually.of_forall fun ⟨ω, t⟩ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle := hf.isRandomMultiplicative.norm_eulerProd_le_prod hy_gt1.le
      (s := (1 / 2 : ℝ) + (t : ℂ) * Complex.I) (by simp) ω
    have hs_re : ((1 / 2 : ℝ) + (t : ℂ) * Complex.I).re = 1 / 2 := by simp
    rw [hs_re] at hle
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hcenter_int_eq : ∫ ω, centerE ω ∂μ =
      (2 * δ) * (RandomMultiplicative.eulerMeanSq μ f y / Real.log y) := by
    dsimp [centerE]
    rw [integral_const_mul, MeasureTheory.integral_integral_swap hprod_int]
    have hconst : (fun t : ℝ ↦ ∫ ω,
        ‖RandomMultiplicative.eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2 ∂μ) =
        fun _ ↦ RandomMultiplicative.eulerMeanSq μ f y :=
      funext fun t ↦ hf.isRandomMultiplicative.integral_norm_eulerProd_sq_eq_eulerMeanSq hy_gt1.le t
    rw [hconst, setIntegral_const, Measure.real, Real.volume_Icc]
    have hlen : δ - -δ = 2 * δ := by ring
    rw [hlen, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    ring
  have hcenter_int : Integrable centerE μ := by
    dsimp [centerE]
    exact (hprod_int.integral_prod_left).const_mul _
  set A := 2 * C_Cf * δ
  have hA_pos : 0 < A := by positivity
  have hcenter_int_le : ∫ ω, centerE ω ∂μ ≤ A := by
    rw [hcenter_int_eq]
    have hdiv_le : RandomMultiplicative.eulerMeanSq μ f y / Real.log y ≤ C_Cf :=
      (div_le_iff₀ (Real.log_pos hy_gt1)).mpr hCf_le
    dsimp [A]
    nlinarith
  have hcenter_q_pt : ∀ ω : Ω, (centerE ω) ^ q ≤ A ^ q * (q * (centerE ω / A) + (1 - q)) :=
    fun ω ↦ by
      have hnn : 0 ≤ centerE ω / A := div_nonneg (hcenter_nn ω) hA_pos.le
      have hamgm := Real.geom_mean_le_arith_mean2_weighted hq_nn (sub_nonneg.mpr hq1.le)
        hnn zero_le_one (by ring)
      have h1 : (centerE ω / A) ^ q ≤ q * (centerE ω / A) + (1 - q) := by simpa using hamgm
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hA_pos q).le
      rwa [← Real.mul_rpow hA_pos.le hnn, mul_div_cancel₀ _ hA_pos.ne'] at h2
  have hmaj_c : Integrable (fun ω ↦ A ^ q * (q * (centerE ω / A) + (1 - q))) μ :=
    (((hcenter_int.div_const A).const_mul q).add (integrable_const (1 - q))).const_mul (A ^ q)
  have hcenter_q_int : Integrable (fun ω ↦ (centerE ω) ^ q) μ :=
    hmaj_c.mono' (hcenter_meas.measurable.pow_const q).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hcenter_nn ω) q)]
        exact hcenter_q_pt ω)
  have hcenter_q_bound : ∫ ω, (centerE ω) ^ q ∂μ ≤
      max 1 (2 * C_Cf) * (RandomMultiplicative.criticalChaosScale q y) ^ q := by
    have hint1 : ∫ ω, (centerE ω) ^ q ∂μ ≤ A ^ q := by
      calc ∫ ω, (centerE ω) ^ q ∂μ
          ≤ ∫ ω, A ^ q * (q * (centerE ω / A) + (1 - q)) ∂μ :=
            integral_mono hcenter_q_int hmaj_c hcenter_q_pt
        _ = A ^ q * (q * ((∫ ω, centerE ω ∂μ) / A) + (1 - q)) := by
            rw [integral_const_mul, integral_add ((hcenter_int.div_const A).const_mul q)
              (integrable_const (1 - q)), integral_const_mul, integral_div, integral_const]
            simp
        _ ≤ A ^ q * (q * 1 + (1 - q)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hA_pos q).le
            have hdiv1 : (∫ ω, centerE ω ∂μ) / A ≤ 1 := (div_le_one hA_pos).mpr hcenter_int_le
            nlinarith
        _ = A ^ q := by ring
    have hAq : A ^ q ≤ max 1 (2 * C_Cf) * (RandomMultiplicative.criticalChaosScale q y) ^ q := by
      dsimp [A]
      rw [Real.mul_rpow (by positivity) hδ_pos.le]
      have hconst_q : (2 * C_Cf) ^ q ≤ max 1 (2 * C_Cf) := by
        by_cases h1 : 2 * C_Cf ≤ 1
        · exact (Real.rpow_le_one (by positivity) h1 hq_nn).trans (le_max_left _ _)
        · push Not at h1
          exact (Real.rpow_le_rpow_of_exponent_le h1.le hq1.le).trans
            (by rw [Real.rpow_one]; exact le_max_right _ _)
      exact mul_le_mul hconst_q (Real.rpow_le_rpow hδ_pos.le hδ_le_Dq hq_nn)
        (Real.rpow_nonneg hδ_pos.le _) (by positivity)
    exact hint1.trans hAq
  have hpunc_int : Integrable
      (fun ω ↦ (RandomMultiplicative.puncturedLocalEulerEnergy f y 0 ω) ^ q) μ := by
    refine (integrable_localEulerEnergy_rpow hf.isRandomMultiplicative hy_gt1 hq_nn
      hq1.le 0).mono'
      ((hf.isRandomMultiplicative.measurable_puncturedLocalEulerEnergy hy_gt1.le 0).pow_const
        q).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg
      (RandomMultiplicative.puncturedLocalEulerEnergy_nonneg f hy_gt1.le 0 ω) q)]
    exact Real.rpow_le_rpow
      (RandomMultiplicative.puncturedLocalEulerEnergy_nonneg f hy_gt1.le 0 ω)
      (hf.isRandomMultiplicative.puncturedLocalEulerEnergy_le_localEulerEnergy hy_gt1.le 0 ω)
      hq_nn
  have hH0_q_pt : ∀ ω : Ω, (RandomMultiplicative.localEulerEnergy f y 0 ω) ^ q ≤
      (RandomMultiplicative.puncturedLocalEulerEnergy f y 0 ω) ^ q + (centerE ω) ^ q := fun ω ↦ by
    calc (RandomMultiplicative.localEulerEnergy f y 0 ω) ^ q
        ≤ (RandomMultiplicative.puncturedLocalEulerEnergy f y 0 ω + centerE ω) ^ q :=
          Real.rpow_le_rpow (RandomMultiplicative.localEulerEnergy_nonneg f hy_gt1.le 0 ω)
            (hH0_le ω) hq_nn
      _ ≤ (RandomMultiplicative.puncturedLocalEulerEnergy f y 0 ω) ^ q + (centerE ω) ^ q :=
          add_rpow_le_rpow_add
            (RandomMultiplicative.puncturedLocalEulerEnergy_nonneg f hy_gt1.le 0 ω)
            (hcenter_nn ω) (by linarith) hq1.le
  calc ∫ ω, (RandomMultiplicative.localEulerEnergy f y 0 ω) ^ q ∂μ
      ≤ ∫ ω, ((RandomMultiplicative.puncturedLocalEulerEnergy f y 0 ω) ^ q + (centerE ω) ^ q) ∂μ :=
        integral_mono (integrable_localEulerEnergy_rpow hf.isRandomMultiplicative hy_gt1
          hq_nn hq1.le 0) (hpunc_int.add hcenter_q_int) hH0_q_pt
    _ = ∫ ω, (RandomMultiplicative.puncturedLocalEulerEnergy f y 0 ω) ^ q ∂μ +
          ∫ ω, (centerE ω) ^ q ∂μ := integral_add hpunc_int hcenter_q_int
    _ ≤ ∫ ω, (RandomMultiplicative.puncturedLocalEulerEnergy f y 0 ω) ^ q ∂μ +
          max 1 (2 * C_Cf) * (RandomMultiplicative.criticalChaosScale q y) ^ q := by
        linarith

private lemma weighted_sum_localEulerEnergy_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    {C_Cf : ℝ} (hC_Cf_pos : 0 < C_Cf) :
    ∃ K_sum > (0 : ℝ), ∀ (μ : Measure Ω) (f : ℕ → Ω → ℂ),
      RandomMultiplicative.IsRandomMultiplicative μ f →
      ∀ ⦃y q : ℝ⦄, Real.exp (Real.exp 5) ≤ y → 16 ≤ y → 2 / 3 ≤ q → q < 1 →
      RandomMultiplicative.eulerMeanSq μ f y ≤ C_Cf * Real.log y →
      ∀ K : ℕ,
        (∑ N ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          ((1 + (N : ℝ) ^ 2)⁻¹) ^ q *
            ∫ ω, (RandomMultiplicative.localEulerEnergy f y N ω) ^ q ∂μ) ≤
          K_sum * (RandomMultiplicative.criticalChaosScale q y) ^ q := by
  obtain ⟨C_S, hC_S_pos, hHarper_S⟩ :=
    RandomMultiplicative.harper_steinhaus_localEulerEnergy_moment (Ω := Ω)
  obtain ⟨C_R, hC_R_pos, hHarper_R⟩ :=
    RandomMultiplicative.harper_rademacher_puncturedLocalEulerEnergy_moment (Ω := Ω)
  have hsumm_43 : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(4 / 3 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hsumm_1312 : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(13 / 12 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  set S_43 : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-(4 / 3 : ℝ))
  set S_1312 : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-(13 / 12 : ℝ))
  have hS_43_nn : 0 ≤ S_43 := tsum_nonneg fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hS_1312_nn : 0 ≤ S_1312 := tsum_nonneg fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _
  set K_S : ℝ := C_S * (1 + 2 * S_43)
  set K_R : ℝ := C_R + max 1 (2 * C_Cf) + 4 * C_R * S_1312 + 12 * max 1 C_Cf
  refine ⟨max K_S K_R + 1, by positivity,
    fun μ f hf y q hy hy16 hq0 hq1 hCf_ub K ↦ ?_⟩
  have hy_gt1 : 1 < y := by linarith
  have hq_pos : 0 < q := by linarith
  have hll_ge5 : 5 ≤ Real.log (Real.log y) := by
    have h1 : Real.exp 5 ≤ Real.log y :=
      (Real.le_log_iff_exp_le (zero_lt_one.trans hy_gt1)).mpr hy
    exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 5) h1)).mpr h1
  have hDq_pos : 0 < RandomMultiplicative.criticalChaosScale q y :=
    RandomMultiplicative.criticalChaosScale_pos hq1 (lt_of_lt_of_le
      (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 16)) hy16)
  rcases RandomMultiplicative.isRandomMultiplicative_iff.mp hf with hS | hR
  · have hN_S : ∀ N : ℤ,
        ∫ ω, (RandomMultiplicative.localEulerEnergy f y N ω) ^ q ∂μ ≤
          C_S * (RandomMultiplicative.criticalChaosScale q y) ^ q := by
      intro N
      have heq : (fun ω ↦ (RandomMultiplicative.localEulerEnergy f y N ω) ^ q) =
          fun ω ↦ (RandomMultiplicative.localEulerEnergy (twistedSteinhaus f N) y 0 ω) ^ q :=
        funext fun ω ↦ by rw [localEulerEnergy_twistedSteinhaus hS hy_gt1.le N ω]
      rw [heq]
      exact hHarper_S μ (twistedSteinhaus f N) (isSteinhausRandomMult_twistedSteinhaus hS N)
        hy16 hq0 hq1
    have hweight_sum : (∑ N ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ((1 + (N : ℝ) ^ 2)⁻¹) ^ q) ≤
        1 + 2 * S_43 := by
      rw [sum_Icc_neg_to_pos K (fun N : ℤ ↦ ((1 + (N : ℝ) ^ 2)⁻¹) ^ q)]
      have h0_val : ((1 + ((0 : ℤ) : ℝ) ^ 2)⁻¹) ^ q = 1 := by norm_num
      have hpos_term : ∀ n ∈ Finset.Icc (1 : ℕ) K,
          ((1 + ((n : ℤ) : ℝ) ^ 2)⁻¹) ^ q ≤ (n : ℝ) ^ (-(4 / 3 : ℝ)) := by
        intro n hn
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        calc ((1 + ((n : ℤ) : ℝ) ^ 2)⁻¹) ^ q
            ≤ (((n : ℝ) ^ 2)⁻¹) ^ q := by
              refine Real.rpow_le_rpow (by positivity) ?_ hq_pos.le
              exact inv_anti₀ (by positivity) (by push_cast; linarith)
          _ = (n : ℝ) ^ (-2 * q) := by
              rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast (n : ℝ) 2,
                ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
              congr 1; ring
          _ ≤ (n : ℝ) ^ (-(4 / 3 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      have hneg_eq : (∑ n ∈ Finset.Icc (1 : ℕ) K,
            ((1 + ((-(n : ℤ) : ℤ) : ℝ) ^ 2)⁻¹) ^ q) =
          ∑ n ∈ Finset.Icc (1 : ℕ) K, ((1 + ((n : ℤ) : ℝ) ^ 2)⁻¹) ^ q :=
        Finset.sum_congr rfl fun n _ ↦ by push_cast; ring_nf
      have hfin_le : (∑ n ∈ Finset.Icc (1 : ℕ) K, (n : ℝ) ^ (-(4 / 3 : ℝ))) ≤ S_43 :=
        hsumm_43.sum_le_tsum _ fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _
      have h1_le := (Finset.sum_le_sum hpos_term).trans hfin_le
      rw [h0_val, hneg_eq]
      linarith
    calc ∑ N ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          ((1 + (N : ℝ) ^ 2)⁻¹) ^ q *
            ∫ ω, (RandomMultiplicative.localEulerEnergy f y N ω) ^ q ∂μ
        ≤ ∑ N ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
            ((1 + (N : ℝ) ^ 2)⁻¹) ^ q *
              (C_S * (RandomMultiplicative.criticalChaosScale q y) ^ q) :=
          Finset.sum_le_sum fun N _ ↦ mul_le_mul_of_nonneg_left (hN_S N) (by positivity)
      _ = (∑ N ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ((1 + (N : ℝ) ^ 2)⁻¹) ^ q) *
            (C_S * (RandomMultiplicative.criticalChaosScale q y) ^ q) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (1 + 2 * S_43) * (C_S * (RandomMultiplicative.criticalChaosScale q y) ^ q) :=
          mul_le_mul_of_nonneg_right hweight_sum (by positivity)
      _ = K_S * (RandomMultiplicative.criticalChaosScale q y) ^ q := by dsimp [K_S]; ring
      _ ≤ (max K_S K_R + 1) * (RandomMultiplicative.criticalChaosScale q y) ^ q :=
          mul_le_mul_of_nonneg_right (by linarith [le_max_left K_S K_R])
            (Real.rpow_pos_of_pos hDq_pos q).le
  · set M : ℕ := ⌊(Real.log (Real.log y)) ^ 2⌋₊
    have hll_sq_ge25 : 25 ≤ (Real.log (Real.log y)) ^ 2 := by nlinarith
    have hM_ge25 : 25 ≤ M :=
      (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hll_sq_ge25)
    rw [sum_Icc_neg_to_pos K (fun N : ℤ ↦
      ((1 + (N : ℝ) ^ 2)⁻¹) ^ q *
        ∫ ω, (RandomMultiplicative.localEulerEnergy f y N ω) ^ q ∂μ)]
    have h0_term : ((1 + ((0 : ℤ) : ℝ) ^ 2)⁻¹) ^ q *
        (∫ ω, (RandomMultiplicative.localEulerEnergy f y 0 ω) ^ q ∂μ) ≤
        (C_R + max 1 (2 * C_Cf)) * (RandomMultiplicative.criticalChaosScale q y) ^ q := by
      have h1 : ((1 + ((0 : ℤ) : ℝ) ^ 2)⁻¹) ^ q = 1 := by norm_num
      rw [h1, one_mul]
      have hcent := rademacher_center_energy_moment_le hR hy hq0 hq1 hC_Cf_pos hCf_ub
      have hpunc0 := hHarper_R μ f hR hy16 hq0 hq1 0
        (by simp only [Int.cast_zero, abs_zero]; positivity)
      simp only [Int.cast_zero, abs_zero, add_zero, Real.one_rpow, mul_one] at hpunc0
      linarith
    have hside_bound : ∀ sgn : ℕ → ℤ, (∀ n : ℕ, 1 ≤ n → sgn n ≠ 0 ∧ |(sgn n : ℝ)| = (n : ℝ)) →
        (∑ n ∈ Finset.Icc (1 : ℕ) K, ((1 + ((sgn n : ℤ) : ℝ) ^ 2)⁻¹) ^ q *
          ∫ ω, (RandomMultiplicative.localEulerEnergy f y (sgn n) ω) ^ q ∂μ) ≤
        (2 * C_R * S_1312 + 6 * max 1 C_Cf) *
          (RandomMultiplicative.criticalChaosScale q y) ^ q := by
      intro sgn hsgn
      have hpart : Finset.Icc (1 : ℕ) K ⊆ Finset.Icc 1 (min K M) ∪ Finset.Icc (M + 1) K :=
        fun n hn ↦ by
          rw [Finset.mem_Icc] at hn
          rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
          omega
      have hdisj_KM : Disjoint (Finset.Icc 1 (min K M)) (Finset.Icc (M + 1) K) := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        rw [Finset.mem_Icc] at h1 h2
        omega
      have hsum_split : (∑ n ∈ Finset.Icc (1 : ℕ) K, ((1 + ((sgn n : ℤ) : ℝ) ^ 2)⁻¹) ^ q *
            ∫ ω, (RandomMultiplicative.localEulerEnergy f y (sgn n) ω) ^ q ∂μ) ≤
          (∑ n ∈ Finset.Icc 1 (min K M), ((1 + ((sgn n : ℤ) : ℝ) ^ 2)⁻¹) ^ q *
            ∫ ω, (RandomMultiplicative.localEulerEnergy f y (sgn n) ω) ^ q ∂μ) +
          (∑ n ∈ Finset.Icc (M + 1) K, ((1 + ((sgn n : ℤ) : ℝ) ^ 2)⁻¹) ^ q *
            ∫ ω, (RandomMultiplicative.localEulerEnergy f y (sgn n) ω) ^ q ∂μ) := by
        rw [← Finset.sum_union hdisj_KM]
        exact Finset.sum_le_sum_of_subset_of_nonneg hpart fun n _ _ ↦ mul_nonneg (by positivity)
          (integral_nonneg fun ω ↦ Real.rpow_nonneg
            (RandomMultiplicative.localEulerEnergy_nonneg f hy_gt1.le (sgn n) ω) q)
      have hmid_le : (∑ n ∈ Finset.Icc 1 (min K M), ((1 + ((sgn n : ℤ) : ℝ) ^ 2)⁻¹) ^ q *
            ∫ ω, (RandomMultiplicative.localEulerEnergy f y (sgn n) ω) ^ q ∂μ) ≤
          2 * C_R * S_1312 * (RandomMultiplicative.criticalChaosScale q y) ^ q := by
        have hterm : ∀ n ∈ Finset.Icc 1 (min K M),
            ((1 + ((sgn n : ℤ) : ℝ) ^ 2)⁻¹) ^ q *
              (∫ ω, (RandomMultiplicative.localEulerEnergy f y (sgn n) ω) ^ q ∂μ) ≤
            2 * C_R * (RandomMultiplicative.criticalChaosScale q y) ^ q *
              (n : ℝ) ^ (-(13 / 12 : ℝ)) := by
          intro n hn
          rcases Finset.mem_Icc.mp hn with ⟨hn1, hnKM⟩
          have hnM : n ≤ M := hnKM.trans (min_le_right K M)
          obtain ⟨hsgn_ne, hsgn_abs⟩ := hsgn n hn1
          have habs_le : |(sgn n : ℝ)| ≤ (Real.log (Real.log y)) ^ 2 := by
            rw [hsgn_abs]
            exact (Nat.cast_le.mpr hnM).trans (Nat.floor_le (by positivity))
          have heq_punc : (fun ω ↦ (RandomMultiplicative.localEulerEnergy f y (sgn n) ω) ^ q) =
              fun ω ↦ (RandomMultiplicative.puncturedLocalEulerEnergy f y (sgn n) ω) ^ q :=
            funext fun ω ↦ by
              rw [RandomMultiplicative.puncturedLocalEulerEnergy_eq_localEulerEnergy_of_ne_zero
                f (by linarith) hsgn_ne ω]
          have hHR := hHarper_R μ f hR hy16 hq0 hq1 (sgn n) habs_le
          rw [← heq_punc, hsgn_abs] at hHR
          have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          have hw1 : ((1 + ((sgn n : ℤ) : ℝ) ^ 2)⁻¹) ^ q ≤ (n : ℝ) ^ (-(4 / 3 : ℝ)) := by
            have hsq : ((sgn n : ℤ) : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
              rw [← sq_abs ((sgn n : ℝ)), hsgn_abs]
            rw [hsq]
            calc ((1 + (n : ℝ) ^ 2)⁻¹) ^ q
                ≤ (((n : ℝ) ^ 2)⁻¹) ^ q :=
                  Real.rpow_le_rpow (by positivity)
                    (inv_anti₀ (by positivity) (by linarith)) hq_pos.le
              _ = (n : ℝ) ^ (-2 * q) := by
                  rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast (n : ℝ) 2,
                    ← Real.rpow_mul hn_pos.le, ← Real.rpow_neg hn_pos.le]
                  congr 1; ring
              _ ≤ (n : ℝ) ^ (-(4 / 3 : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le hn1_r (by linarith)
          have hw2 : (1 + (n : ℝ)) ^ (q / 4) ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
            calc (1 + (n : ℝ)) ^ (q / 4)
                ≤ (2 * (n : ℝ)) ^ (q / 4) :=
                  Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
              _ = (2 : ℝ) ^ (q / 4) * (n : ℝ) ^ (q / 4) :=
                  Real.mul_rpow zero_le_two hn_pos.le
              _ ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
                  refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hn1_r (by linarith))
                    (Real.rpow_nonneg hn_pos.le _) zero_le_two
                  calc (2 : ℝ) ^ (q / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
                    _ = 2 := Real.rpow_one 2
          calc ((1 + ((sgn n : ℤ) : ℝ) ^ 2)⁻¹) ^ q *
                (∫ ω, (RandomMultiplicative.localEulerEnergy f y (sgn n) ω) ^ q ∂μ)
              ≤ (n : ℝ) ^ (-(4 / 3 : ℝ)) *
                  (C_R * (RandomMultiplicative.criticalChaosScale q y) ^ q *
                    (2 * (n : ℝ) ^ (1 / 4 : ℝ))) := by
                refine mul_le_mul hw1 (hHR.trans ?_)
                  (integral_nonneg fun ω ↦ Real.rpow_nonneg
                    (RandomMultiplicative.localEulerEnergy_nonneg f hy_gt1.le _ ω) q)
                  (Real.rpow_nonneg hn_pos.le _)
                exact mul_le_mul_of_nonneg_left hw2 (by positivity)
            _ = 2 * C_R * (RandomMultiplicative.criticalChaosScale q y) ^ q *
                  ((n : ℝ) ^ (-(4 / 3 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
            _ = 2 * C_R * (RandomMultiplicative.criticalChaosScale q y) ^ q *
                  (n : ℝ) ^ (-(13 / 12 : ℝ)) := by
                rw [← Real.rpow_add hn_pos]; congr 2; norm_num
        calc ∑ n ∈ Finset.Icc 1 (min K M), ((1 + ((sgn n : ℤ) : ℝ) ^ 2)⁻¹) ^ q *
              ∫ ω, (RandomMultiplicative.localEulerEnergy f y (sgn n) ω) ^ q ∂μ
            ≤ ∑ n ∈ Finset.Icc 1 (min K M),
                2 * C_R * (RandomMultiplicative.criticalChaosScale q y) ^ q *
                  (n : ℝ) ^ (-(13 / 12 : ℝ)) := Finset.sum_le_sum hterm
          _ = 2 * C_R * (RandomMultiplicative.criticalChaosScale q y) ^ q *
                ∑ n ∈ Finset.Icc 1 (min K M), (n : ℝ) ^ (-(13 / 12 : ℝ)) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ 2 * C_R * (RandomMultiplicative.criticalChaosScale q y) ^ q * S_1312 :=
              mul_le_mul_of_nonneg_left
                (hsumm_1312.sum_le_tsum _ fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _)
                (by positivity)
          _ = 2 * C_R * S_1312 * (RandomMultiplicative.criticalChaosScale q y) ^ q := by ring
      have htail_le : (∑ n ∈ Finset.Icc (M + 1) K, ((1 + ((sgn n : ℤ) : ℝ) ^ 2)⁻¹) ^ q *
            ∫ ω, (RandomMultiplicative.localEulerEnergy f y (sgn n) ω) ^ q ∂μ) ≤
          6 * max 1 C_Cf * (RandomMultiplicative.criticalChaosScale q y) ^ q := by
        have htriv : ∀ n ∈ Finset.Icc (M + 1) K,
            ((1 + ((sgn n : ℤ) : ℝ) ^ 2)⁻¹) ^ q *
              (∫ ω, (RandomMultiplicative.localEulerEnergy f y (sgn n) ω) ^ q ∂μ) ≤
            max 1 C_Cf * (n : ℝ) ^ (-(4 / 3 : ℝ)) := by
          intro n hn
          have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
          obtain ⟨_, hsgn_abs⟩ := hsgn n hn1
          have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          have hw1 : ((1 + ((sgn n : ℤ) : ℝ) ^ 2)⁻¹) ^ q ≤ (n : ℝ) ^ (-(4 / 3 : ℝ)) := by
            have hsq : ((sgn n : ℤ) : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
              rw [← sq_abs ((sgn n : ℝ)), hsgn_abs]
            rw [hsq]
            calc ((1 + (n : ℝ) ^ 2)⁻¹) ^ q
                ≤ (((n : ℝ) ^ 2)⁻¹) ^ q :=
                  Real.rpow_le_rpow (by positivity)
                    (inv_anti₀ (by positivity) (by linarith)) hq_pos.le
              _ = (n : ℝ) ^ (-2 * q) := by
                  rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast (n : ℝ) 2,
                    ← Real.rpow_mul hn_pos.le, ← Real.rpow_neg hn_pos.le]
                  congr 1; ring
              _ ≤ (n : ℝ) ^ (-(4 / 3 : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le hn1_r (by linarith)
          have hconc := hR.isRandomMultiplicative.integral_localEulerEnergy_rpow_le
            hy_gt1 hq_pos.le hq1.le (sgn n)
          have hCf_q :
              (RandomMultiplicative.eulerMeanSq μ f y / Real.log y) ^ q ≤ max 1 C_Cf := by
            have hdiv_le : RandomMultiplicative.eulerMeanSq μ f y / Real.log y ≤ C_Cf :=
              (div_le_iff₀ (Real.log_pos hy_gt1)).mpr hCf_ub
            have hdiv_nn : 0 ≤ RandomMultiplicative.eulerMeanSq μ f y / Real.log y :=
              div_nonneg (hf.eulerMeanSq_pos hy_gt1.le).le (Real.log_pos hy_gt1).le
            calc (RandomMultiplicative.eulerMeanSq μ f y / Real.log y) ^ q
                ≤ (max 1 C_Cf) ^ q :=
                  Real.rpow_le_rpow hdiv_nn (hdiv_le.trans (le_max_right 1 C_Cf)) hq_pos.le
              _ ≤ (max 1 C_Cf) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (le_max_left 1 C_Cf) hq1.le
              _ = max 1 C_Cf := Real.rpow_one _
          calc ((1 + ((sgn n : ℤ) : ℝ) ^ 2)⁻¹) ^ q *
                (∫ ω, (RandomMultiplicative.localEulerEnergy f y (sgn n) ω) ^ q ∂μ)
              ≤ (n : ℝ) ^ (-(4 / 3 : ℝ)) * max 1 C_Cf :=
                mul_le_mul hw1 (hconc.trans hCf_q)
                  (integral_nonneg fun ω ↦ Real.rpow_nonneg
                    (RandomMultiplicative.localEulerEnergy_nonneg f hy_gt1.le _ ω) q)
                  (Real.rpow_nonneg hn_pos.le _)
            _ = max 1 C_Cf * (n : ℝ) ^ (-(4 / 3 : ℝ)) := mul_comm _ _
        have hM_half : (1 / 2 : ℝ) * (Real.log (Real.log y)) ^ 2 ≤ (M : ℝ) := by
          have hgt : (Real.log (Real.log y)) ^ 2 - 1 < (M : ℝ) := by
            have := Nat.lt_floor_add_one ((Real.log (Real.log y)) ^ 2)
            linarith
          linarith
        have hM_rpow : 3 * (M : ℝ) ^ (-(1 / 3 : ℝ)) ≤
            6 * (RandomMultiplicative.criticalChaosScale q y) ^ q := by
          have hll_pos : 0 < Real.log (Real.log y) := by linarith
          have hδ_le_Dq : (Real.log (Real.log y)) ^ (-(1 / 2 : ℝ)) ≤
              RandomMultiplicative.criticalChaosScale q y := by
            rw [RandomMultiplicative.criticalChaosScale_def, le_min_iff]
            have hlt1 : (Real.log (Real.log y)) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
            refine ⟨hlt1, ?_⟩
            rw [Real.rpow_neg hll_pos.le, ← Real.sqrt_eq_rpow, ← one_div]
            have hsqrt_pos : 0 < Real.sqrt (Real.log (Real.log y)) := Real.sqrt_pos.mpr hll_pos
            exact one_div_le_one_div_of_le (mul_pos (sub_pos.mpr hq1) hsqrt_pos)
              (mul_le_of_le_one_left hsqrt_pos.le (by linarith))
          calc 3 * (M : ℝ) ^ (-(1 / 3 : ℝ))
              ≤ 3 * ((1 / 2 : ℝ) * (Real.log (Real.log y)) ^ 2) ^ (-(1 / 3 : ℝ)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                exact Real.rpow_le_rpow_of_nonpos (by positivity) hM_half (by norm_num)
            _ = 3 * (1 / 2 : ℝ) ^ (-(1 / 3 : ℝ)) *
                  ((Real.log (Real.log y)) ^ 2) ^ (-(1 / 3 : ℝ)) := by
                rw [Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
            _ ≤ 6 * (Real.log (Real.log y)) ^ (-(2 / 3 : ℝ)) := by
                have hmul_exp : ((Real.log (Real.log y)) ^ 2) ^ (-(1 / 3 : ℝ)) =
                    (Real.log (Real.log y)) ^ (-(2 / 3 : ℝ)) := by
                  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hll_pos.le]
                  congr 1; norm_num
                rw [hmul_exp]
                have h2_3 : (1 / 2 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 2 := by
                  rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
                  exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans
                    (Real.rpow_one 2).le
                nlinarith [Real.rpow_nonneg hll_pos.le (-(2 / 3 : ℝ))]
            _ ≤ 6 * (Real.log (Real.log y)) ^ (-q / 2) := by
                refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
            _ = 6 * ((Real.log (Real.log y)) ^ (-(1 / 2 : ℝ))) ^ q := by
                rw [← Real.rpow_mul hll_pos.le]; congr 2; ring
            _ ≤ 6 * (RandomMultiplicative.criticalChaosScale q y) ^ q :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (Real.rpow_nonneg hll_pos.le _) hδ_le_Dq hq_pos.le)
                  (by norm_num)
        calc ∑ n ∈ Finset.Icc (M + 1) K, ((1 + ((sgn n : ℤ) : ℝ) ^ 2)⁻¹) ^ q *
              ∫ ω, (RandomMultiplicative.localEulerEnergy f y (sgn n) ω) ^ q ∂μ
            ≤ ∑ n ∈ Finset.Icc (M + 1) K, max 1 C_Cf * (n : ℝ) ^ (-(4 / 3 : ℝ)) :=
              Finset.sum_le_sum htriv
          _ = max 1 C_Cf * ∑ n ∈ Finset.Icc (M + 1) K, (n : ℝ) ^ (-(4 / 3 : ℝ)) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ max 1 C_Cf * (3 * (M : ℝ) ^ (-(1 / 3 : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (sum_Icc_rpow_neg_four_thirds_le M K (by omega)) (by positivity)
          _ ≤ max 1 C_Cf * (6 * (RandomMultiplicative.criticalChaosScale q y) ^ q) :=
              mul_le_mul_of_nonneg_left hM_rpow (by positivity)
          _ = 6 * max 1 C_Cf * (RandomMultiplicative.criticalChaosScale q y) ^ q := by ring
      linarith
    have hpos_side := hside_bound (fun n : ℕ ↦ (n : ℤ)) fun n hn ↦
      ⟨by omega, by simp only [Int.cast_natCast, Nat.abs_cast]⟩
    have hneg_side := hside_bound (fun n : ℕ ↦ -(n : ℤ)) fun n hn ↦
      ⟨by omega, by simp only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]⟩
    calc ((1 + ((0 : ℤ) : ℝ) ^ 2)⁻¹) ^ q *
            (∫ ω, (RandomMultiplicative.localEulerEnergy f y 0 ω) ^ q ∂μ) +
          (∑ n ∈ Finset.Icc (1 : ℕ) K, ((1 + ((n : ℤ) : ℝ) ^ 2)⁻¹) ^ q *
            ∫ ω, (RandomMultiplicative.localEulerEnergy f y (n : ℤ) ω) ^ q ∂μ) +
          (∑ n ∈ Finset.Icc (1 : ℕ) K, ((1 + ((-(n : ℤ) : ℤ) : ℝ) ^ 2)⁻¹) ^ q *
            ∫ ω, (RandomMultiplicative.localEulerEnergy f y (-(n : ℤ)) ω) ^ q ∂μ)
        ≤ K_R * (RandomMultiplicative.criticalChaosScale q y) ^ q := by
          dsimp [K_R]; linarith
      _ ≤ (max K_S K_R + 1) * (RandomMultiplicative.criticalChaosScale q y) ^ q :=
          mul_le_mul_of_nonneg_right (by linarith [le_max_right K_S K_R])
            (Real.rpow_pos_of_pos hDq_pos q).le

/-- **Uniform critical-chaos fractional moment bound (Lemma 2.6).** There exist constants `C > 0`
and `Y₀ ≥ 16` such that for every Steinhaus or Rademacher random multiplicative function `f` under
`μ`, every `y ≥ Y₀`, and every `2/3 ≤ q < 1`,
`∫ ω, (Z_y(ω))^q dμ ≤ C · D_q(y)^q`. -/
theorem lemma_critical_moment {Ω : Type*} [MeasurableSpace Ω] :
    ∃ C > (0 : ℝ), ∃ Y₀ ≥ (16 : ℝ),
      ∀ (μ : Measure Ω) (f : ℕ → Ω → ℂ),
        RandomMultiplicative.IsRandomMultiplicative μ f →
        ∀ ⦃y q : ℝ⦄, Y₀ ≤ y → 2 / 3 ≤ q → q < 1 →
          ∫ ω, (RandomMultiplicative.criticalEnergy μ f y ω) ^ q ∂μ ≤
            C * (RandomMultiplicative.criticalChaosScale q y) ^ q := by
  obtain ⟨c₁, hc₁_pos, C₁, hC₁_pos, hprod_add⟩ := lemma_arithmetic_prod_one_add_inv
  obtain ⟨c₂, hc₂_pos, C₂, hC₂_pos, hprod_sub⟩ := lemma_arithmetic_prod_inv_one_sub_inv
  set c_Cf : ℝ := min c₁ c₂
  set C_Cf : ℝ := max C₁ C₂
  have hc_Cf_pos : 0 < c_Cf := lt_min hc₁_pos hc₂_pos
  have hC_Cf_pos : 0 < C_Cf := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  obtain ⟨K_sum, hK_sum_pos, hweighted⟩ :=
    weighted_sum_localEulerEnergy_rpow_le (Ω := Ω) hC_Cf_pos
  set C_dom : ℝ := 8 / (2 * Real.pi * c_Cf)
  have hC_dom_pos : 0 < C_dom := by positivity
  set C_total : ℝ := max 1 C_dom * K_sum
  have hC_total_pos : 0 < C_total := by positivity
  set Y₀ : ℝ := Real.exp (Real.exp 5)
  have hY₀_ge16 : 16 ≤ Y₀ := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h16 : (16 : ℝ) ≤ Real.exp 4 := by
      have hp := pow_le_pow_left₀ (zero_le_two : (0 : ℝ) ≤ 2) h2 4
      rw [← Real.exp_nat_mul] at hp; norm_num at hp; exact hp
    have h4 : (4 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp (5 : ℝ)]
    exact h16.trans (Real.exp_le_exp.mpr h4)
  refine ⟨C_total, hC_total_pos, Y₀, hY₀_ge16, fun μ f hf y q hy hq0 hq1 ↦ ?_⟩
  have := hf.isProbabilityMeasure
  have hy16 : 16 ≤ y := hY₀_ge16.trans hy
  have hy3 : 3 ≤ y := by linarith
  have hy_gt1 : 1 < y := by linarith
  have hq_pos : 0 < q := by linarith
  have hCf_bounds : c_Cf * Real.log y ≤ RandomMultiplicative.eulerMeanSq μ f y ∧
      RandomMultiplicative.eulerMeanSq μ f y ≤ C_Cf * Real.log y := by
    rcases RandomMultiplicative.isRandomMultiplicative_iff.mp hf with hS | hR
    · rw [hS.eulerMeanSq_eq_prod hy_gt1.le]
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.log_nonneg hy_gt1.le)).trans
          (hprod_sub y hy3).1,
        (hprod_sub y hy3).2.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.log_nonneg hy_gt1.le))⟩
    · rw [hR.eulerMeanSq_eq_prod hy_gt1.le]
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.log_nonneg hy_gt1.le)).trans
          (hprod_add y hy3).1,
        (hprod_add y hy3).2.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_nonneg hy_gt1.le))⟩
  let g : Ω → ℝ → ℝ := fun ω t ↦
    ‖RandomMultiplicative.eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω /
      ((1 / 2 : ℝ) + (t : ℂ) * Complex.I)‖ ^ 2
  let S_int : ℕ → Set ℝ := fun K ↦ Set.Ioc (-(K : ℝ) - 1 / 2) ((K : ℝ) + 1 / 2)
  let Z_trunc : ℕ → Ω → ℝ := fun K ω ↦
    (1 / (2 * Real.pi * RandomMultiplicative.eulerMeanSq μ f y)) * ∫ t in S_int K, g ω t
  have hg_cont : ∀ ω : Ω, Continuous (g ω) := fun ω ↦
    (Continuous.div (continuous_eulerProd_vertical hf hy_gt1.le ω) (by fun_prop) fun t h0 ↦ by
      have := congrArg Complex.re h0; simp at this).norm.pow 2
  have hg_int : ∀ ω : Ω, Integrable (g ω) volume := by
    intro ω
    set B := ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
    refine (integrable_inv_quarter_add_sq_aux.const_mul (B ^ 2)).mono'
      (hg_cont ω).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_div, div_pow]
    have hden : ‖((1 / 2 : ℝ) + (t : ℂ) * Complex.I)‖ ^ 2 = (1 / 4 : ℝ) + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    rw [hden, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (by positivity))
    have hle := hf.norm_eulerProd_le_prod hy_gt1.le
      (s := (1 / 2 : ℝ) + (t : ℂ) * Complex.I) (by simp) ω
    have hs_re : ((1 / 2 : ℝ) + (t : ℂ) * Complex.I).re = 1 / 2 := by simp
    rw [hs_re] at hle
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hZ_eq : ∀ ω : Ω, RandomMultiplicative.criticalEnergy μ f y ω =
      (1 / (2 * Real.pi * RandomMultiplicative.eulerMeanSq μ f y)) * ∫ t : ℝ, g ω t := fun ω ↦ by
    rw [RandomMultiplicative.criticalEnergy_def, hf.smoothEnergy_eq_spectral_integral hy_gt1.le ω]
    dsimp [g]; ring
  have hZ_trunc_nn : ∀ K ω, 0 ≤ Z_trunc K ω := fun K ω ↦
    mul_nonneg (one_div_nonneg.mpr (mul_nonneg (by positivity) (hf.eulerMeanSq_pos hy_gt1.le).le))
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have hZ_trunc_le : ∀ K ω, Z_trunc K ω ≤ RandomMultiplicative.criticalEnergy μ f y ω :=
    fun K ω ↦ by
      rw [hZ_eq ω]
      refine mul_le_mul_of_nonneg_left ?_
        (one_div_nonneg.mpr (mul_nonneg (by positivity) (hf.eulerMeanSq_pos hy_gt1.le).le))
      exact setIntegral_le_integral (hg_int ω) (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hZ_trunc_tendsto : ∀ ω : Ω,
      Tendsto (fun K : ℕ ↦ (Z_trunc K ω) ^ q) atTop
        (𝓝 ((RandomMultiplicative.criticalEnergy μ f y ω) ^ q)) := by
    intro ω
    refine (Continuous.tendsto (Real.continuous_rpow_const hq_pos.le) _).comp ?_
    dsimp only [Z_trunc]
    rw [hZ_eq ω]
    refine Tendsto.const_mul _ ?_
    have hind_eq : (fun K : ℕ ↦ ∫ t in S_int K, g ω t) =
        fun K : ℕ ↦ ∫ t : ℝ, (S_int K).indicator (g ω) t :=
      funext fun K ↦ (integral_indicator measurableSet_Ioc).symm
    rw [hind_eq]
    refine tendsto_integral_of_dominated_convergence (g ω)
      (fun K ↦ ((hg_cont ω).aestronglyMeasurable).indicator measurableSet_Ioc) (hg_int ω)
      (fun K ↦ Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun t ↦ ?_)
    · by_cases ht : t ∈ S_int K
      · rw [Set.indicator_of_mem ht, Real.norm_of_nonneg (sq_nonneg _)]
      · rw [Set.indicator_of_notMem ht, norm_zero]
        exact sq_nonneg _
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨K₀, hK₀⟩ := exists_nat_gt |t|
      filter_upwards [Filter.Ici_mem_atTop K₀] with K (hK : K₀ ≤ K)
      have hK_real : (K₀ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have habs := abs_le.mp (hK₀.le.trans hK_real)
      have hmem : t ∈ S_int K := ⟨by linarith [habs.1], by linarith [habs.2]⟩
      exact (Set.indicator_of_mem hmem (g ω)).symm
  have hZ_trunc_sum : ∀ (K : ℕ) (ω : Ω),
      Z_trunc K ω ≤ C_dom * ∑ N ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (1 + (N : ℝ) ^ 2)⁻¹ * RandomMultiplicative.localEulerEnergy f y N ω := by
    intro K ω
    have hadj : (∫ t in S_int K, g ω t) =
        ∑ k ∈ Finset.range (2 * K + 1),
          ∫ t in ((-(K : ℝ) - 1 / 2) + (k : ℝ))..((-(K : ℝ) - 1 / 2) + ((k + 1 : ℕ) : ℝ)),
            g ω t := by
      dsimp [S_int]
      rw [← intervalIntegral.integral_of_le (by linarith)]
      have hsum := intervalIntegral.sum_integral_adjacent_intervals
        (μ := volume) (f := g ω) (a := fun k : ℕ ↦ (-(K : ℝ) - 1 / 2) + (k : ℝ))
        (n := 2 * K + 1) (fun k _ ↦ (hg_cont ω).intervalIntegrable _ _)
      have ha0 : (-(K : ℝ) - 1 / 2) + ((0 : ℕ) : ℝ) = -(K : ℝ) - 1 / 2 := by simp
      have haN : (-(K : ℝ) - 1 / 2) + ((2 * K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 / 2 := by
        push_cast; ring
      rw [ha0, haN] at hsum
      exact hsum.symm
    have hbij : (∑ k ∈ Finset.range (2 * K + 1),
          ∫ t in ((-(K : ℝ) - 1 / 2) + (k : ℝ))..((-(K : ℝ) - 1 / 2) + ((k + 1 : ℕ) : ℝ)),
            g ω t) =
        ∑ N ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          ∫ t in Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2), g ω t := by
      refine Finset.sum_bij (fun (k : ℕ) _ ↦ -(K : ℤ) + (k : ℤ))
        (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
        (fun k₁ _ k₂ _ h ↦ by omega)
        (fun N hN ↦ ⟨(N + (K : ℤ)).toNat,
          Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hN; omega),
          by rw [Finset.mem_Icc] at hN; omega⟩)
        fun k _ ↦ ?_
      rw [intervalIntegral.integral_of_le (by push_cast; linarith),
        setIntegral_congr_set Ioc_ae_eq_Icc]
      have hI : Set.Icc ((-(K : ℝ) - 1 / 2) + (k : ℝ)) ((-(K : ℝ) - 1 / 2) + ((k + 1 : ℕ) : ℝ)) =
          Set.Icc (((-(K : ℤ) + (k : ℤ) : ℤ) : ℝ) - 1 / 2)
            (((-(K : ℤ) + (k : ℤ) : ℤ) : ℝ) + 1 / 2) := by
        congr 1 <;> (push_cast; ring)
      rw [hI]
    have hterm_dom : ∀ N : ℤ,
        (∫ t in Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2), g ω t) ≤
          8 * (1 + (N : ℝ) ^ 2)⁻¹ * Real.log y * RandomMultiplicative.localEulerEnergy f y N ω := by
      intro N
      rw [RandomMultiplicative.localEulerEnergy_def]
      have hlog_ne : Real.log y ≠ 0 := (Real.log_pos hy_gt1).ne'
      have hcancel : 8 * (1 + (N : ℝ) ^ 2)⁻¹ * Real.log y *
          ((1 / Real.log y) * ∫ t in Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2),
            ‖RandomMultiplicative.eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2) =
          ∫ t in Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2),
            8 * (1 + (N : ℝ) ^ 2)⁻¹ *
              ‖RandomMultiplicative.eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2 := by
        rw [← mul_assoc, mul_assoc (8 * (1 + (N : ℝ) ^ 2)⁻¹) (Real.log y) (1 / Real.log y),
          mul_one_div_cancel hlog_ne, mul_one, ← integral_const_mul]
      rw [hcancel]
      have hcont_num : Continuous (fun t : ℝ ↦
          ‖RandomMultiplicative.eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2) :=
        (continuous_eulerProd_vertical hf hy_gt1.le ω).norm.pow 2
      refine setIntegral_mono_on ((hg_cont ω).continuousOn.integrableOn_compact isCompact_Icc)
        ((hcont_num.const_mul _).continuousOn.integrableOn_compact isCompact_Icc)
        measurableSet_Icc fun t ht ↦ ?_
      dsimp [g]
      rw [norm_div, div_pow]
      have hden : ‖((1 / 2 : ℝ) + (t : ℂ) * Complex.I)‖ ^ 2 = (1 / 4 : ℝ) + t ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
      rw [hden, div_eq_mul_inv, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hquad : 1 + (N : ℝ) ^ 2 ≤ 8 * ((1 / 4 : ℝ) + t ^ 2) := by
        have hdiff : ((N : ℝ) - t) ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
        nlinarith [sq_nonneg ((N : ℝ) - 2 * t)]
      have h1N_pos : (0 : ℝ) < 1 + (N : ℝ) ^ 2 := by positivity
      have hqt_pos : (0 : ℝ) < (1 / 4 : ℝ) + t ^ 2 := by positivity
      rw [inv_le_iff_one_le_mul₀ hqt_pos]
      have hdiv_ge1 : (1 : ℝ) ≤ 8 * ((1 / 4 : ℝ) + t ^ 2) / (1 + (N : ℝ) ^ 2) :=
        (one_le_div h1N_pos).mpr hquad
      linarith [show 8 * (1 + (N : ℝ) ^ 2)⁻¹ * ((1 / 4 : ℝ) + t ^ 2) =
        8 * ((1 / 4 : ℝ) + t ^ 2) / (1 + (N : ℝ) ^ 2) by ring]
    dsimp [Z_trunc]
    rw [hadj, hbij]
    have hCf_pos := hf.eulerMeanSq_pos hy_gt1.le
    have hlog_pos := Real.log_pos hy_gt1
    calc (1 / (2 * Real.pi * RandomMultiplicative.eulerMeanSq μ f y)) *
          ∑ N ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
            ∫ t in Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2), g ω t
        ≤ (1 / (2 * Real.pi * (c_Cf * Real.log y))) *
            ∑ N ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
              8 * (1 + (N : ℝ) ^ 2)⁻¹ * Real.log y *
                RandomMultiplicative.localEulerEnergy f y N ω := by
          refine mul_le_mul ?_ (Finset.sum_le_sum fun N _ ↦ hterm_dom N)
            (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
          exact one_div_le_one_div_of_le (mul_pos (by positivity) (mul_pos hc_Cf_pos hlog_pos))
            (mul_le_mul_of_nonneg_left hCf_bounds.1 (by positivity))
      _ = C_dom * ∑ N ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
            (1 + (N : ℝ) ^ 2)⁻¹ * RandomMultiplicative.localEulerEnergy f y N ω := by
          dsimp [C_dom]
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun N _ ↦ ?_
          field_simp [hlog_pos.ne', hc_Cf_pos.ne', Real.pi_ne_zero]
  have hZq_int : Integrable (fun ω ↦ (RandomMultiplicative.criticalEnergy μ f y ω) ^ q) μ := by
    have hmaj := (hf.integrable_criticalEnergy hy_gt1.le).const_mul q |>.add
      (integrable_const (1 - q))
    have hm : Measurable (fun ω ↦ (RandomMultiplicative.criticalEnergy μ f y ω) ^ q) :=
      ((hf.measurable_criticalEnergy_primeSigma hy_gt1.le).mono
        (RandomMultiplicative.primeSigma_le hf.measurable y) le_rfl).pow_const q
    refine hmaj.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg
      (RandomMultiplicative.criticalEnergy_nonneg μ f y ω) q)]
    simpa using Real.geom_mean_le_arith_mean2_weighted hq_pos.le (sub_nonneg.mpr hq1.le)
      (RandomMultiplicative.criticalEnergy_nonneg μ f y ω) zero_le_one (by ring)
  have hZ_trunc_meas : ∀ K : ℕ, AEStronglyMeasurable (fun ω ↦ (Z_trunc K ω) ^ q) μ := by
    intro K
    let ν_K : Measure ℝ := volume.restrict (S_int K)
    have hν_K : IsFiniteMeasure ν_K := by
      refine ⟨?_⟩
      simp only [ν_K, Measure.restrict_apply_univ, S_int, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    have hgm : Measurable (fun p_ωt : Ω × ℝ ↦ g p_ωt.1 p_ωt.2) := by
      have hnum : Measurable (fun p_ωt : Ω × ℝ ↦
          RandomMultiplicative.eulerProd f y
            ((1 / 2 : ℝ) + (p_ωt.2 : ℂ) * Complex.I) p_ωt.1) := by
        have hterm : ∀ p ∈ Nat.primesLE ⌊y⌋₊, Measurable (fun p_ωt : Ω × ℝ ↦
            f p p_ωt.1 * (p : ℂ) ^ (-((1 / 2 : ℝ) + (p_ωt.2 : ℂ) * Complex.I))) := fun p hp ↦ by
          have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.ne_zero
          rw [show (fun p_ωt : Ω × ℝ ↦
              f p p_ωt.1 * (p : ℂ) ^ (-((1 / 2 : ℝ) + (p_ωt.2 : ℂ) * Complex.I))) =
              fun p_ωt ↦ f p p_ωt.1 * Complex.exp (Complex.log (p : ℂ) *
                (-((1 / 2 : ℝ) + (p_ωt.2 : ℂ) * Complex.I))) from
              funext fun _ ↦ by rw [Complex.cpow_def_of_ne_zero hp0]]
          exact ((hf.measurable p).comp measurable_fst).mul
            (Complex.continuous_exp.measurable.comp
              (measurable_const.mul ((measurable_const.add
                ((Complex.continuous_ofReal.measurable.comp measurable_snd).mul_const _)).neg)))
        rcases RandomMultiplicative.isRandomMultiplicative_iff.mp hf with hS | hR
        · rw [show (fun p_ωt : Ω × ℝ ↦ RandomMultiplicative.eulerProd f y
              ((1 / 2 : ℝ) + (p_ωt.2 : ℂ) * Complex.I) p_ωt.1) =
              fun p_ωt ↦ ∏ p ∈ Nat.primesLE ⌊y⌋₊,
                (1 - f p p_ωt.1 * (p : ℂ) ^ (-((1 / 2 : ℝ) + (p_ωt.2 : ℂ) * Complex.I)))⁻¹ from
              funext fun ⟨ω, t⟩ ↦
                hS.eulerProd_eq_prod hy_gt1.le (s := (1 / 2 : ℝ) + (t : ℂ) * Complex.I)
                  (by simp) ω]
          exact Finset.measurable_prod _ fun p hp ↦ (measurable_const.sub (hterm p hp)).inv
        · rw [show (fun p_ωt : Ω × ℝ ↦ RandomMultiplicative.eulerProd f y
              ((1 / 2 : ℝ) + (p_ωt.2 : ℂ) * Complex.I) p_ωt.1) =
              fun p_ωt ↦ ∏ p ∈ Nat.primesLE ⌊y⌋₊,
                (1 + f p p_ωt.1 * (p : ℂ) ^ (-((1 / 2 : ℝ) + (p_ωt.2 : ℂ) * Complex.I))) from
              funext fun ⟨ω, t⟩ ↦ hR.eulerProd_eq_prod hy_gt1.le _ ω]
          exact Finset.measurable_prod _ fun p hp ↦ measurable_const.add (hterm p hp)
      exact ((hnum.div (measurable_const.add
        ((Complex.continuous_ofReal.measurable.comp measurable_snd).mul_const _))).norm).pow_const 2
    have hZm : StronglyMeasurable (Z_trunc K) :=
      (hgm.stronglyMeasurable.integral_prod_right' (ν := ν_K)).const_mul _
    exact (hZm.measurable.pow_const q).aestronglyMeasurable
  have htrunc_bound : ∀ K : ℕ,
      ∫ ω, (Z_trunc K ω) ^ q ∂μ ≤ C_total * (RandomMultiplicative.criticalChaosScale q y) ^ q := by
    intro K
    have hpt_K : ∀ ω : Ω, (Z_trunc K ω) ^ q ≤ max 1 C_dom *
        ∑ N ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          ((1 + (N : ℝ) ^ 2)⁻¹) ^ q * (RandomMultiplicative.localEulerEnergy f y N ω) ^ q := by
      intro ω
      have hCdom_q : C_dom ^ q ≤ max 1 C_dom := by
        by_cases h1 : C_dom ≤ 1
        · exact (Real.rpow_le_one hC_dom_pos.le h1 hq_pos.le).trans (le_max_left _ _)
        · push Not at h1
          exact (Real.rpow_le_rpow_of_exponent_le h1.le hq1.le).trans
            (by rw [Real.rpow_one]; exact le_max_right _ _)
      have hsum_nn : 0 ≤ ∑ N ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          (1 + (N : ℝ) ^ 2)⁻¹ * RandomMultiplicative.localEulerEnergy f y N ω :=
        Finset.sum_nonneg fun N _ ↦ mul_nonneg (by positivity)
          (RandomMultiplicative.localEulerEnergy_nonneg f hy_gt1.le N ω)
      calc (Z_trunc K ω) ^ q
          ≤ (C_dom * ∑ N ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
              (1 + (N : ℝ) ^ 2)⁻¹ * RandomMultiplicative.localEulerEnergy f y N ω) ^ q :=
            Real.rpow_le_rpow (hZ_trunc_nn K ω) (hZ_trunc_sum K ω) hq_pos.le
        _ = C_dom ^ q * (∑ N ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
              (1 + (N : ℝ) ^ 2)⁻¹ * RandomMultiplicative.localEulerEnergy f y N ω) ^ q :=
            Real.mul_rpow hC_dom_pos.le hsum_nn
        _ ≤ max 1 C_dom * ∑ N ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
              ((1 + (N : ℝ) ^ 2)⁻¹) ^ q * (RandomMultiplicative.localEulerEnergy f y N ω) ^ q := by
            refine mul_le_mul hCdom_q ?_ (Real.rpow_nonneg hsum_nn q) (by positivity)
            have hle_sum := finset_sum_rpow_le (Finset.Icc (-(K : ℤ)) (K : ℤ))
              (a := fun N : ℤ ↦
                (1 + (N : ℝ) ^ 2)⁻¹ * RandomMultiplicative.localEulerEnergy f y N ω)
              (fun N _ ↦ mul_nonneg (by positivity)
                (RandomMultiplicative.localEulerEnergy_nonneg f hy_gt1.le N ω)) hq_pos hq1.le
            refine hle_sum.trans ?_
            exact Finset.sum_le_sum fun N _ ↦ le_of_eq (Real.mul_rpow (by positivity)
              (RandomMultiplicative.localEulerEnergy_nonneg f hy_gt1.le N ω))
    have hZ_trunc_int : Integrable (fun ω ↦ (Z_trunc K ω) ^ q) μ :=
      hZq_int.mono' (hZ_trunc_meas K) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hZ_trunc_nn K ω) q)]
        exact Real.rpow_le_rpow (hZ_trunc_nn K ω) (hZ_trunc_le K ω) hq_pos.le)
    have hrhs_int : Integrable (fun ω ↦ max 1 C_dom *
        ∑ N ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          ((1 + (N : ℝ) ^ 2)⁻¹) ^ q * (RandomMultiplicative.localEulerEnergy f y N ω) ^ q) μ :=
      (integrable_finsetSum _ fun N _ ↦
        (integrable_localEulerEnergy_rpow hf hy_gt1 hq_pos.le hq1.le N).const_mul _).const_mul _
    have hint_le : ∫ ω, (Z_trunc K ω) ^ q ∂μ ≤ max 1 C_dom *
        ∑ N ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          ((1 + (N : ℝ) ^ 2)⁻¹) ^ q *
            ∫ ω, (RandomMultiplicative.localEulerEnergy f y N ω) ^ q ∂μ := by
      calc ∫ ω, (Z_trunc K ω) ^ q ∂μ
          ≤ ∫ ω, max 1 C_dom * ∑ N ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
              ((1 + (N : ℝ) ^ 2)⁻¹) ^ q *
                (RandomMultiplicative.localEulerEnergy f y N ω) ^ q ∂μ :=
            integral_mono hZ_trunc_int hrhs_int hpt_K
        _ = max 1 C_dom * ∑ N ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
              ((1 + (N : ℝ) ^ 2)⁻¹) ^ q *
                ∫ ω, (RandomMultiplicative.localEulerEnergy f y N ω) ^ q ∂μ := by
            rw [integral_const_mul, integral_finsetSum _ fun N _ ↦
              (integrable_localEulerEnergy_rpow hf hy_gt1 hq_pos.le hq1.le N).const_mul _]
            congr 1
            exact Finset.sum_congr rfl fun N _ ↦ integral_const_mul _ _
    have hsum_bound := hweighted μ f hf hy hy16 hq0 hq1 hCf_bounds.2 K
    calc ∫ ω, (Z_trunc K ω) ^ q ∂μ
        ≤ max 1 C_dom * (K_sum * (RandomMultiplicative.criticalChaosScale q y) ^ q) :=
          hint_le.trans (mul_le_mul_of_nonneg_left hsum_bound (by positivity))
      _ = C_total * (RandomMultiplicative.criticalChaosScale q y) ^ q := by dsimp [C_total]; ring
  have hint_tendsto : Tendsto (fun K : ℕ ↦ ∫ ω, (Z_trunc K ω) ^ q ∂μ) atTop
      (𝓝 (∫ ω, (RandomMultiplicative.criticalEnergy μ f y ω) ^ q ∂μ)) :=
    tendsto_integral_of_dominated_convergence
      (fun ω ↦ (RandomMultiplicative.criticalEnergy μ f y ω) ^ q) hZ_trunc_meas hZq_int
      (fun K ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hZ_trunc_nn K ω) q)]
        exact Real.rpow_le_rpow (hZ_trunc_nn K ω) (hZ_trunc_le K ω) hq_pos.le)
      (Eventually.of_forall hZ_trunc_tendsto)
  exact le_of_tendsto hint_tendsto (Eventually.of_forall htrunc_bound)

end Papers.arxiv_2608_21354

end
