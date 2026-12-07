module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Platon Promyslov, "Viscosity solutions of the integro-differential equation for the
Cramér--Lundberg model with annuity payments and investments", arXiv:2604.02518 (v2),
https://arxiv.org/abs/2604.02518. Original paper copyright (c) 2026 Platon Promyslov, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import PaperLib.Probability.FunctionalLimit.Donsker
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Exponential.Support
public import TauCeti.Probability.Independence.InfinitePi

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cramér–Lundberg Risk Model with Annuity Payments and Investments

Canonical probability space, parameters, net profit condition, compound Poisson and Brownian
drivers, exact Doléans-Dade / variation-of-constants strong solution $X^u_t$ to the SDE
$$\mathrm{d}X_t = (a X_t - c)\,\mathrm{d}t + \sigma X_t\,\mathrm{d}W_t + \mathrm{d}P_t,$$
ruin time $\tau = \inf\{t \ge 0 : X_t \le 0\}$, and survival probability $\Phi(u)$.

## Main declarations

* `Papers.«arxiv-2604.02518».ModelParams`, `ModelParams.gamma`, `ModelParams.SatisfiesNetProfit`,
  `ModelParams.satisfiesNetProfit_iff_one_lt_gamma`, `ModelParams.HasFullPositiveSupport`,
  `ModelParams.expStandard`.
* `Papers.«arxiv-2604.02518».SampleSpace`, `ModelParams.sampleMeasure`,
  `Papers.«arxiv-2604.02518».brownianDriver`, `Papers.«arxiv-2604.02518».interarrivalTime`,
  `Papers.«arxiv-2604.02518».arrivalTime`, `Papers.«arxiv-2604.02518».jumpSize`,
  `Papers.«arxiv-2604.02518».compoundPoissonProcess`.
* `Papers.«arxiv-2604.02518».gbmFactor`, `Papers.«arxiv-2604.02518».jumpFreeProcess`,
  `Papers.«arxiv-2604.02518».capitalProcess`, `Papers.«arxiv-2604.02518».ruinTime`,
  `Papers.«arxiv-2604.02518».survivalProb`.

## Source correspondence

* `Pro_VSandR_L_20260406_1.tex` (`\label{sec:model}`):
  - `\label{eq:net_profit}`: `ModelParams.SatisfiesNetProfit`,
    `ModelParams.satisfiesNetProfit_iff_one_lt_gamma`.
  - Section 2 definitions: `ModelParams`, `capitalProcess`, `ruinTime`, `survivalProb`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_02518

/-- Parameters of the Cramér–Lundberg risk model with continuous annuity payouts at rate `c > 0`,
compound Poisson upward jumps of intensity `lam > 0` and positive jump distribution `jumpMeasure`
with finite first moment, and investment in a geometric Brownian motion with return `a` and
volatility `σ > 0`. -/
structure ModelParams where
  /-- Expected rate of return of the risky asset. -/
  a : ℝ
  /-- Volatility of the risky asset. -/
  σ : ℝ
  /-- Continuous annuity payout rate. -/
  c : ℝ
  /-- Intensity of the Poisson jump arrival process. -/
  lam : ℝ
  /-- Probability distribution of positive jump sizes. -/
  jumpMeasure : Measure ℝ
  /-- Positivity of volatility. -/
  σ_pos : 0 < σ
  /-- Positivity of annuity payout rate. -/
  c_pos : 0 < c
  /-- Positivity of Poisson jump intensity. -/
  lam_pos : 0 < lam
  /-- The jump size law is a probability measure. -/
  isProbabilityMeasure_jumpMeasure : IsProbabilityMeasure jumpMeasure
  /-- Jumps are concentrated on `(0, ∞)`. -/
  jumpMeasure_nonpos_eq_zero : jumpMeasure (Iic 0) = 0
  /-- The jump size distribution has finite first moment. -/
  integrable_jumpMeasure : Integrable id jumpMeasure

attribute [instance] ModelParams.isProbabilityMeasure_jumpMeasure

namespace ModelParams

/-- Net-profit ratio `γ := 2 a / σ^2`. -/
def gamma (p : ModelParams) : ℝ :=
  2 * p.a / p.σ ^ 2

/-- Definitional unfolding of `ModelParams.gamma`. -/
theorem gamma_def (p : ModelParams) : p.gamma = 2 * p.a / p.σ ^ 2 := by
  rw [gamma]

/-- The net profit condition `a > σ^2 / 2`, ensuring positive expected capital growth for large
reserves. -/
def SatisfiesNetProfit (p : ModelParams) : Prop :=
  p.σ ^ 2 / 2 < p.a

/-- Definitional unfolding of `ModelParams.SatisfiesNetProfit`. -/
theorem satisfiesNetProfit_def (p : ModelParams) :
    p.SatisfiesNetProfit = (p.σ ^ 2 / 2 < p.a) := by
  rw [SatisfiesNetProfit]

/-- Equivalence between `a > σ^2 / 2` and `γ = 2a / σ^2 > 1`. -/
theorem satisfiesNetProfit_iff_one_lt_gamma (p : ModelParams) :
    p.SatisfiesNetProfit ↔ 1 < p.gamma := by
  rw [satisfiesNetProfit_def, gamma_def]
  have hσ2 : 0 < p.σ ^ 2 := sq_pos_of_pos p.σ_pos
  rw [lt_div_iff₀ hσ2, div_lt_iff₀ zero_lt_two]
  constructor <;> intro h <;> linarith

/-- Full topological support of the jump distribution on `(0, ∞)`: every nonempty open interval
`(x, y) ⊆ (0, ∞)` receives strictly positive measure. -/
def HasFullPositiveSupport (p : ModelParams) : Prop :=
  ∀ x y : ℝ, 0 < x → x < y → 0 < p.jumpMeasure (Ioo x y)

/-- Definitional unfolding of `ModelParams.HasFullPositiveSupport`. -/
theorem hasFullPositiveSupport_def (p : ModelParams) :
    p.HasFullPositiveSupport =
      (∀ x y : ℝ, 0 < x → x < y → 0 < p.jumpMeasure (Ioo x y)) := by
  rw [HasFullPositiveSupport]

/-- Benchmark parameter instance with unit volatility, unit annuity rate, unit jump intensity,
expected return `a = 1 > 1/2`, and standard exponential jump sizes `Exp(1)`. -/
def expStandard : ModelParams where
  a := 1
  σ := 1
  c := 1
  lam := 1
  jumpMeasure := expMeasure 1
  σ_pos := zero_lt_one
  c_pos := zero_lt_one
  lam_pos := zero_lt_one
  isProbabilityMeasure_jumpMeasure := isProbabilityMeasure_expMeasure zero_lt_one
  jumpMeasure_nonpos_eq_zero := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp (ae_pos_expMeasure 1))
    simp only [mem_Iic] at hx
    simp only [mem_ofPred_eq, not_lt]
    exact hx
  integrable_jumpMeasure := by
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
    exact (memLp_id_expMeasure zero_lt_one).integrable one_le_two

/-- `ModelParams.expStandard` satisfies the net profit condition `1 > 1^2 / 2`. -/
theorem satisfiesNetProfit_expStandard : expStandard.SatisfiesNetProfit := by
  rw [satisfiesNetProfit_def]
  dsimp [expStandard]
  norm_num

/-- `ModelParams.expStandard` has full topological support on `(0, ∞)`. -/
theorem hasFullPositiveSupport_expStandard : expStandard.HasFullPositiveSupport := by
  intro x y hx hxy
  have hsub : Ioi x ⊆ Ioo x y ∪ Ici y := fun z hz ↦ by
    rcases lt_or_ge z y with hlt | hge
    · exact Or.inl ⟨hz, hlt⟩
    · exact Or.inr hge
  have hIci : expMeasure 1 (Ici y) = expMeasure 1 (Ioi y) := by
    have hset : Ici y = {y} ∪ Ioi y := by ext z; simp [le_iff_eq_or_lt]
    refine le_antisymm ?_ (measure_mono Ioi_subset_Ici_self)
    rw [hset]
    exact (measure_union_le _ _).trans_eq (by simp [measure_singleton])
  have hle : expMeasure 1 (Ioi x) ≤ expMeasure 1 (Ioo x y) + expMeasure 1 (Ioi y) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hIci]))
  rw [measure_Ioi_expMeasure zero_lt_one x, measure_Ioi_expMeasure zero_lt_one y,
    ite_eq_left hx.le, ite_eq_left (hx.trans hxy).le] at hle
  have hexp_lt : ENNReal.ofReal (Real.exp (-(1 * y))) < ENNReal.ofReal (Real.exp (-(1 * x))) :=
    (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr (Real.exp_lt_exp.mpr (by linarith))
  by_contra hzero
  push Not at hzero
  dsimp [expStandard] at hzero
  rw [le_zero_iff] at hzero
  rw [hzero, zero_add] at hle
  exact not_lt_of_ge hle hexp_lt

end ModelParams

/-- Canonical sample space supporting an independent standard Brownian motion on `[0, ∞)` and
sequences of i.i.d. exponential interarrival times and jump sizes. -/
abbrev SampleSpace : Type :=
  (ℕ → C(unitInterval, ℝ)) × ((ℕ → ℝ) × (ℕ → ℝ))

namespace ModelParams

/-- Product probability measure on `SampleSpace` making the Brownian motion, Poisson arrival times,
and jump sizes mutually independent with the prescribed laws. -/
def sampleMeasure (p : ModelParams) : Measure SampleSpace :=
  stdWienerInfinitePi.prod
    ((Measure.infinitePi (fun _ : ℕ ↦ expMeasure p.lam)).prod
      (Measure.infinitePi (fun _ : ℕ ↦ p.jumpMeasure)))

/-- Definitional unfolding of `ModelParams.sampleMeasure`. -/
theorem sampleMeasure_def (p : ModelParams) :
    p.sampleMeasure =
      stdWienerInfinitePi.prod
        ((Measure.infinitePi (fun _ : ℕ ↦ expMeasure p.lam)).prod
          (Measure.infinitePi (fun _ : ℕ ↦ p.jumpMeasure))) := by
  rw [sampleMeasure]

/-- Canonical product sample measure `p.sampleMeasure` is a probability measure. -/
instance instIsProbabilityMeasureSampleMeasure (p : ModelParams) :
    IsProbabilityMeasure p.sampleMeasure := by
  have : IsProbabilityMeasure (expMeasure p.lam) := isProbabilityMeasure_expMeasure p.lam_pos
  rw [sampleMeasure_def]
  infer_instance

end ModelParams

/-- Standard Brownian motion coordinate `W_t` on `SampleSpace`. -/
def brownianDriver (ω : SampleSpace) (t : ℝ≥0) : ℝ :=
  gluedWienerProcess t ω.1

/-- Definitional unfolding of `brownianDriver`. -/
theorem brownianDriver_def (ω : SampleSpace) (t : ℝ≥0) :
    brownianDriver ω t = gluedWienerProcess t ω.1 := by
  rw [brownianDriver]

/-- Pointwise evaluation of `brownianDriver`. -/
@[simp, grind =]
theorem brownianDriver_apply (ω : SampleSpace) (t : ℝ≥0) :
    brownianDriver ω t = gluedWienerProcess t ω.1 := by
  rw [brownianDriver_def]

/-- Sample paths of `brownianDriver` are continuous everywhere on `ℝ≥0`. -/
theorem continuous_brownianDriver (ω : SampleSpace) : Continuous (brownianDriver ω) :=
  continuous_gluedWienerProcess ω.1

/-- Nonnegative `k`-th interarrival time `η_k` of the Poisson jump process. -/
def interarrivalTime (ω : SampleSpace) (k : ℕ) : ℝ :=
  max 0 (ω.2.1 k)

/-- Definitional unfolding of `interarrivalTime`. -/
theorem interarrivalTime_def (ω : SampleSpace) (k : ℕ) :
    interarrivalTime ω k = max 0 (ω.2.1 k) := by
  rw [interarrivalTime]

/-- Interarrival times are always nonnegative. -/
theorem interarrivalTime_nonneg (ω : SampleSpace) (k : ℕ) :
    0 ≤ interarrivalTime ω k :=
  le_max_left 0 _

/-- Arrival time `T_k = ∑_{j ≤ k} η_j` of the `(k + 1)`-st jump. -/
def arrivalTime (ω : SampleSpace) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), interarrivalTime ω j

/-- Definitional unfolding of `arrivalTime`. -/
theorem arrivalTime_def (ω : SampleSpace) (k : ℕ) :
    arrivalTime ω k = ∑ j ∈ Finset.range (k + 1), interarrivalTime ω j := by
  rw [arrivalTime]

/-- Arrival times are always nonnegative. -/
theorem arrivalTime_nonneg (ω : SampleSpace) (k : ℕ) :
    0 ≤ arrivalTime ω k :=
  Finset.sum_nonneg fun j _ ↦ interarrivalTime_nonneg ω j

/-- Arrival times are monotone in the jump index `k`. -/
theorem arrivalTime_mono (ω : SampleSpace) : Monotone (arrivalTime ω) := by
  intro m n hmn
  rw [arrivalTime_def, arrivalTime_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hmn 1))
    fun j _ _ ↦ interarrivalTime_nonneg ω j

/-- Size `ξ_k` of the `(k + 1)`-st jump. -/
def jumpSize (ω : SampleSpace) (k : ℕ) : ℝ :=
  ω.2.2 k

/-- Definitional unfolding of `jumpSize`. -/
theorem jumpSize_def (ω : SampleSpace) (k : ℕ) :
    jumpSize ω k = ω.2.2 k := by
  rw [jumpSize]

/-- Compound Poisson process `P_t = ∑_{T_k ≤ t} ξ_k`. -/
def compoundPoissonProcess (ω : SampleSpace) (t : ℝ) : ℝ :=
  ∑' k : ℕ, if arrivalTime ω k ≤ t then jumpSize ω k else 0

/-- Definitional unfolding of `compoundPoissonProcess`. -/
theorem compoundPoissonProcess_def (ω : SampleSpace) (t : ℝ) :
    compoundPoissonProcess ω t =
      ∑' k : ℕ, if arrivalTime ω k ≤ t then jumpSize ω k else 0 := by
  rw [compoundPoissonProcess]

/-- Doléans-Dade geometric Brownian motion exponential factor
`E_t = exp((a - σ^2 / 2) t + σ W_t)`. -/
def gbmFactor (p : ModelParams) (t : ℝ) (ω : SampleSpace) : ℝ :=
  Real.exp ((p.a - p.σ ^ 2 / 2) * t + p.σ * brownianDriver ω t.toNNReal)

/-- Definitional unfolding of `gbmFactor`. -/
theorem gbmFactor_def (p : ModelParams) (t : ℝ) (ω : SampleSpace) :
    gbmFactor p t ω =
      Real.exp ((p.a - p.σ ^ 2 / 2) * t + p.σ * brownianDriver ω t.toNNReal) := by
  rw [gbmFactor]

/-- `gbmFactor` is strictly positive everywhere. -/
theorem gbmFactor_pos (p : ModelParams) (t : ℝ) (ω : SampleSpace) :
    0 < gbmFactor p t ω :=
  Real.exp_pos _

/-- `gbmFactor` equals `1` at `t = 0`. -/
@[simp]
theorem gbmFactor_zero (p : ModelParams) (ω : SampleSpace) :
    gbmFactor p 0 ω = 1 := by
  rw [gbmFactor_def, Real.toNNReal_zero, brownianDriver_apply, gluedWienerProcess_zero]
  simp

/-- Sample paths `t ↦ gbmFactor p t ω` are continuous on `ℝ`. -/
theorem continuous_gbmFactor (p : ModelParams) (ω : SampleSpace) :
    Continuous (fun t : ℝ ↦ gbmFactor p t ω) := by
  have h1 : Continuous (fun t : ℝ ↦
      (p.a - p.σ ^ 2 / 2) * t + p.σ * brownianDriver ω t.toNNReal) :=
    (continuous_const.mul continuous_id).add
      (continuous_const.mul ((continuous_brownianDriver ω).comp continuous_real_toNNReal))
  exact Real.continuous_exp.comp h1

/-- Auxiliary jump-free diffusion process `Y^u_t` solving
`dY_t = (a Y_t - c) dt + σ Y_t dW_t`, `Y_0 = u`. -/
def jumpFreeProcess (p : ModelParams) (u t : ℝ) (ω : SampleSpace) : ℝ :=
  gbmFactor p t ω * (u - p.c * (∫ s in (0 : ℝ)..t, (gbmFactor p s ω)⁻¹))

/-- Definitional unfolding of `jumpFreeProcess`. -/
theorem jumpFreeProcess_def (p : ModelParams) (u t : ℝ) (ω : SampleSpace) :
    jumpFreeProcess p u t ω =
      gbmFactor p t ω * (u - p.c * (∫ s in (0 : ℝ)..t, (gbmFactor p s ω)⁻¹)) := by
  rw [jumpFreeProcess]

/-- `jumpFreeProcess` equals `u` at `t = 0`. -/
@[simp]
theorem jumpFreeProcess_zero (p : ModelParams) (u : ℝ) (ω : SampleSpace) :
    jumpFreeProcess p u 0 ω = u := by
  simp [jumpFreeProcess_def]

/-- Sample paths `t ↦ jumpFreeProcess p u t ω` are continuous on `ℝ`. -/
theorem continuous_jumpFreeProcess (p : ModelParams) (u : ℝ) (ω : SampleSpace) :
    Continuous (fun t : ℝ ↦ jumpFreeProcess p u t ω) := by
  have hinv_cont : Continuous (fun s : ℝ ↦ (gbmFactor p s ω)⁻¹) :=
    (continuous_gbmFactor p ω).inv₀ fun s ↦ (gbmFactor_pos p s ω).ne'
  have hint_cont : Continuous (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, (gbmFactor p s ω)⁻¹) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hinv_cont.intervalIntegrable a b) 0
  exact (continuous_gbmFactor p ω).mul (continuous_const.sub (continuous_const.mul hint_cont))

/-- Capital dynamics process `X^u_t` starting at `X_0 = u`, given by the variation-of-constants
strong solution of `dX_t = (a X_t - c) dt + σ X_t dW_t + dP_t`. -/
def capitalProcess (p : ModelParams) (u t : ℝ) (ω : SampleSpace) : ℝ :=
  gbmFactor p t ω *
    (u - p.c * (∫ s in (0 : ℝ)..t, (gbmFactor p s ω)⁻¹) +
      ∑' k : ℕ, if arrivalTime ω k ≤ t then
        (gbmFactor p (arrivalTime ω k) ω)⁻¹ * jumpSize ω k else 0)

/-- Definitional unfolding of `capitalProcess`. -/
theorem capitalProcess_def (p : ModelParams) (u t : ℝ) (ω : SampleSpace) :
    capitalProcess p u t ω =
      gbmFactor p t ω *
        (u - p.c * (∫ s in (0 : ℝ)..t, (gbmFactor p s ω)⁻¹) +
          ∑' k : ℕ, if arrivalTime ω k ≤ t then
            (gbmFactor p (arrivalTime ω k) ω)⁻¹ * jumpSize ω k else 0) := by
  rw [capitalProcess]

/-- When `t < arrivalTime ω 0`, no jumps have occurred by time `t` and `capitalProcess` coincides
with `jumpFreeProcess`. -/
theorem capitalProcess_eq_jumpFreeProcess_of_lt_firstArrival (p : ModelParams) (u t : ℝ)
    (ω : SampleSpace) (ht : t < arrivalTime ω 0) :
    capitalProcess p u t ω = jumpFreeProcess p u t ω := by
  have hzero : ∀ k : ℕ, ¬ arrivalTime ω k ≤ t := fun k hle ↦
    not_le_of_gt ht ((arrivalTime_mono ω (Nat.zero_le k)).trans hle)
  rw [capitalProcess_def, jumpFreeProcess_def]
  have hsum : (∑' k : ℕ, if arrivalTime ω k ≤ t then
      (gbmFactor p (arrivalTime ω k) ω)⁻¹ * jumpSize ω k else 0) = 0 := by
    simp [hzero]
  rw [hsum, add_zero]

/-- On the event `0 < arrivalTime ω 0`, `capitalProcess p u 0 ω = u`. -/
theorem capitalProcess_zero_of_firstArrival_pos (p : ModelParams) (u : ℝ) (ω : SampleSpace)
    (h0 : 0 < arrivalTime ω 0) :
    capitalProcess p u 0 ω = u := by
  rw [capitalProcess_eq_jumpFreeProcess_of_lt_firstArrival p u 0 ω h0, jumpFreeProcess_zero]

/-- When all jump sizes are nonnegative, `jumpFreeProcess` is a pathwise lower bound for
`capitalProcess`. -/
theorem jumpFreeProcess_le_capitalProcess (p : ModelParams) (u t : ℝ) (ω : SampleSpace)
    (hjump : ∀ k : ℕ, 0 ≤ jumpSize ω k) :
    jumpFreeProcess p u t ω ≤ capitalProcess p u t ω := by
  have hnonneg : 0 ≤ ∑' k : ℕ, if arrivalTime ω k ≤ t then
      (gbmFactor p (arrivalTime ω k) ω)⁻¹ * jumpSize ω k else 0 := by
    refine tsum_nonneg fun k ↦ ?_
    split_ifs
    · exact mul_nonneg (inv_nonneg.mpr (gbmFactor_pos p _ ω).le) (hjump k)
    · exact le_rfl
  rw [jumpFreeProcess_def, capitalProcess_def]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnonneg) (gbmFactor_pos p t ω).le

/-- Monotonicity of `capitalProcess` with respect to initial capital `u`. -/
theorem capitalProcess_mono_init (p : ModelParams) {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) (t : ℝ)
    (ω : SampleSpace) :
    capitalProcess p u₁ t ω ≤ capitalProcess p u₂ t ω := by
  rw [capitalProcess_def, capitalProcess_def]
  refine mul_le_mul_of_nonneg_left ?_ (gbmFactor_pos p t ω).le
  linarith

/-- Ruin time `τ = inf {t ≥ 0 : X^u_t ≤ 0}` valued in `WithTop ℝ≥0` (`⊤` when ruin never occurs). -/
def ruinTime (p : ModelParams) (u : ℝ) (ω : SampleSpace) : WithTop ℝ≥0 :=
  sInf {τ : WithTop ℝ≥0 | ∃ t : ℝ≥0, τ = (t : WithTop ℝ≥0) ∧ capitalProcess p u t ω ≤ 0}

/-- Definitional unfolding of `ruinTime`. -/
theorem ruinTime_def (p : ModelParams) (u : ℝ) (ω : SampleSpace) :
    ruinTime p u ω =
      sInf {τ : WithTop ℝ≥0 | ∃ t : ℝ≥0, τ = (t : WithTop ℝ≥0) ∧ capitalProcess p u t ω ≤ 0} := by
  rw [ruinTime]

/-- `ruinTime p u ω = ⊤` if and only if `capitalProcess p u t ω > 0` for all `t : ℝ≥0`. -/
theorem ruinTime_eq_top_iff (p : ModelParams) (u : ℝ) (ω : SampleSpace) :
    ruinTime p u ω = ⊤ ↔ ∀ t : ℝ≥0, 0 < capitalProcess p u t ω := by
  rw [ruinTime_def, sInf_eq_top]
  constructor
  · intro h t
    by_contra hle
    push Not at hle
    exact WithTop.coe_ne_top (h (t : WithTop ℝ≥0) ⟨t, rfl, hle⟩)
  · intro h τ ⟨t, hτ, hle⟩
    subst hτ
    exact absurd (h t) (not_lt_of_ge hle)

/-- Ruin time is monotone with respect to initial capital `u`. -/
theorem ruinTime_mono_init (p : ModelParams) {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) (ω : SampleSpace) :
    ruinTime p u₁ ω ≤ ruinTime p u₂ ω := by
  rw [ruinTime_def, ruinTime_def]
  refine sInf_le_sInf ?_
  rintro τ ⟨t, hτ, hle⟩
  exact ⟨t, hτ, (capitalProcess_mono_init p hu t ω).trans hle⟩

/-- Survival probability `Φ(u) = P(τ = ∞ | X_0 = u)` for `u > 0`, extended by `Φ(x) = 0` for
`x ≤ 0`. -/
def survivalProb (p : ModelParams) (u : ℝ) : ℝ :=
  if 0 < u then p.sampleMeasure.real {ω | ruinTime p u ω = ⊤} else 0

/-- Definitional unfolding of `survivalProb`. -/
theorem survivalProb_def (p : ModelParams) (u : ℝ) :
    survivalProb p u =
      if 0 < u then p.sampleMeasure.real {ω | ruinTime p u ω = ⊤} else 0 := by
  rw [survivalProb]

/-- `survivalProb` vanishes on `(-∞, 0]`. -/
@[simp]
theorem survivalProb_of_nonpos (p : ModelParams) {u : ℝ} (hu : u ≤ 0) :
    survivalProb p u = 0 := by
  simp [survivalProb_def, not_lt_of_ge hu]

/-- `survivalProb` is nonnegative everywhere. -/
theorem survivalProb_nonneg (p : ModelParams) (u : ℝ) :
    0 ≤ survivalProb p u := by
  rw [survivalProb_def]
  split_ifs
  · exact measureReal_nonneg
  · exact le_rfl

/-- `survivalProb` is bounded above by `1` everywhere. -/
theorem survivalProb_le_one (p : ModelParams) (u : ℝ) :
    survivalProb p u ≤ 1 := by
  rw [survivalProb_def]
  split_ifs
  · exact measureReal_le_one
  · exact zero_le_one

/-- `survivalProb` is monotone nondecreasing on `ℝ`. -/
theorem survivalProb_mono (p : ModelParams) : Monotone (survivalProb p) := by
  intro u₁ u₂ hu
  by_cases h1 : 0 < u₁
  · have h2 : 0 < u₂ := lt_of_lt_of_le h1 hu
    simp only [survivalProb_def, h1, h2, ↓reduceIte]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    exact top_unique (hω ▸ ruinTime_mono_init p hu ω)
  · rw [survivalProb_of_nonpos p (not_lt.mp h1)]
    exact survivalProb_nonneg p u₂

end Papers.arxiv_2604_02518
