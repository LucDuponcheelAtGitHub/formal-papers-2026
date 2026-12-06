module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Rovira, "Uniform transport processes
   and the Brownian sheet: the one-parameter rate of convergence is preserved", arXiv:2610.23347,
   https://arxiv.org/abs/2610.23347. Original paper copyright (c) 2026 Carles Rovira, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.BrownianMotion.Basic
public import Papers.arxiv_2610_23347.PoissonThinning
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Process.FiniteDimensionalLaws
import TauCeti.Probability.BrownianMotion.Filtered
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Skorohod Embedding Realization of Uniform Transport Processes

Realizes the speed-`n` uniform transport process on the same probability space as a standard
Brownian motion `W` by evaluating `W` along independent `Exp(2 n^2)` stopping/holding increments
`τ` (`rateBrownian.tex`, Section 2, citing Gorostiza–Griego and Bardina–Ferrante–Rovira):

1. **Measurable dyadic evaluation (`evalCont`)**: `liminf` along dyadic approximations
   `⌊2^k u⌋₊ / 2^k` provides a jointly measurable map `(ℝ≥0 → ℝ) × ℝ≥0 → ℝ` agreeing with
   `f u` on every continuous path `f`.
2. **Skorohod transport construction and `(H2)` bounds**: defines `skorohodArrival`,
   `skorohodIncrement`, `skorohodSign`, `skorohodDuration`, and `skorohodTransport`, establishing
   measurability, pathwise continuity, deterministic `(H2)` bounds (`|X_n(t)| ≤ n`,
   `|X_n(t) - X_n(t')| ≤ n |t - t'|`), and arrival-time interpolation `X_n(A_m) = W(T_m) - W(0)`.
3. **Joint Laplace law and `HasUniformTransportLaw`**: evaluates the joint characteristic function
   of `(Δ_m)_{m < M}` via Fubini and Gaussian/exponential transforms, deduces that the signs `σ`
   and holding times `E` are independent i.i.d. `fairBoolMeasure` and `Exp(2 n^2)` sequences,
   concludes `HasUniformTransportLawOnHalfLine`, `HasUniformTransportLaw`, zero mean, and `(H1)`
   law-invariance `IdentDistrib (W₁, X_n^{(1)}) (W₂, X_n^{(2)})`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_23347

/-! ### 1. Measurable path evaluation and Skorohod definitions -/

/-- Measurable path evaluation on `ℝ≥0 → ℝ`, given by the `liminf` along dyadic approximations
`(⌊2^k u⌋₊ : ℝ≥0) / 2^k`. Agrees with `f u` for every continuous function `f : ℝ≥0 → ℝ`. -/
def evalCont (f : ℝ≥0 → ℝ) (u : ℝ≥0) : ℝ :=
  liminf (fun k : ℕ ↦ f ((⌊(2 : ℝ) ^ k * (u : ℝ)⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ k)) atTop

/-- Definitional expansion of `evalCont`. -/
theorem evalCont_def (f : ℝ≥0 → ℝ) (u : ℝ≥0) :
    evalCont f u =
      liminf (fun k : ℕ ↦ f ((⌊(2 : ℝ) ^ k * (u : ℝ)⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ k)) atTop := by
  rfl

/-- Joint measurability of `evalCont` on `(ℝ≥0 → ℝ) × ℝ≥0`. -/
theorem measurable_evalCont :
    Measurable (fun p : (ℝ≥0 → ℝ) × ℝ≥0 ↦ evalCont p.1 p.2) := by
  simp_rw [evalCont_def]
  refine Measurable.liminf fun k ↦ ?_
  intro s hs
  let fl : ℝ≥0 → ℕ := fun u ↦ ⌊(2 : ℝ) ^ k * (u : ℝ)⌋₊
  have hfl : Measurable fl :=
    Nat.measurable_floor.comp (measurable_const.mul measurable_coe_nnreal_real)
  have hpre :
      (fun p : (ℝ≥0 → ℝ) × ℝ≥0 ↦ p.1 ((⌊(2 : ℝ) ^ k * (p.2 : ℝ)⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ k)) ⁻¹' s =
        ⋃ m : ℕ,
          (Prod.snd ⁻¹' (fl ⁻¹' {m})) ∩
            (Prod.fst ⁻¹' ((fun f : ℝ≥0 → ℝ ↦ f ((m : ℝ≥0) / (2 : ℝ≥0) ^ k)) ⁻¹' s)) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff, fl]
    constructor
    · intro hp
      exact ⟨⌊(2 : ℝ) ^ k * (p.2 : ℝ)⌋₊, rfl, hp⟩
    · rintro ⟨m, hm, hp⟩
      rwa [hm]
  rw [hpre]
  exact MeasurableSet.iUnion fun m ↦
    (measurable_snd (hfl (measurableSet_singleton m))).inter
      (measurable_fst ((measurable_pi_apply ((m : ℝ≥0) / (2 : ℝ≥0) ^ k)) hs))

/-- On every continuous path `f : ℝ≥0 → ℝ`, `evalCont f u` agrees with pointwise evaluation
`f u`. -/
theorem evalCont_eq_of_continuous {f : ℝ≥0 → ℝ} (hf : Continuous f) (u : ℝ≥0) :
    evalCont f u = f u := by
  let d : ℕ → ℝ≥0 := fun k ↦ (⌊(2 : ℝ) ^ k * (u : ℝ)⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ k
  have h_coe : Tendsto (fun k : ℕ ↦ (d k : ℝ)) atTop (𝓝 (u : ℝ)) := by
    have hpow : Tendsto (fun k : ℕ ↦ (u : ℝ) - (1 / 2 : ℝ) ^ k) atTop (𝓝 (u : ℝ)) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hpow tendsto_const_nhds (fun k ↦ ?_)
      (fun k ↦ ?_)
    · have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hlt : (2 : ℝ) ^ k * (u : ℝ) < (⌊(2 : ℝ) ^ k * (u : ℝ)⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hdiv : (u : ℝ) - (1 / 2 : ℝ) ^ k < (d k : ℝ) := by
        simp only [d, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat,
          one_div, inv_pow, lt_div_iff₀ h2k]
        rw [sub_mul, inv_mul_cancel₀ h2k.ne', mul_comm (u : ℝ) ((2 : ℝ) ^ k)]
        linarith
      exact hdiv.le
    · have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hle : (⌊(2 : ℝ) ^ k * (u : ℝ)⌋₊ : ℝ) ≤ (2 : ℝ) ^ k * (u : ℝ) :=
        Nat.floor_le (by positivity)
      simp only [d, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
      rw [div_le_iff₀ h2k, mul_comm (u : ℝ) ((2 : ℝ) ^ k)]
      exact hle
  have hd : Tendsto d atTop (𝓝 u) := NNReal.tendsto_coe.mp h_coe
  exact ((hf.continuousAt.tendsto).comp hd).liminf_eq

private lemma measurable_evalCont_comp {Ω : Type*} [MeasurableSpace Ω]
    {F : Ω → ℝ≥0 → ℝ} {T : Ω → ℝ≥0}
    (hF : ∀ t, Measurable (fun ω ↦ F ω t)) (hT : Measurable T) :
    Measurable (fun ω ↦ evalCont (F ω) (T ω)) :=
  measurable_evalCont.comp ((measurable_pi_iff.mpr hF).prodMk hT)

/-- Cumulative Brownian clock arrival time `T_m = ∑_{j < m} τ_j`. -/
def skorohodArrival {Ω : Type*} (τ : ℕ → Ω → ℝ≥0) (m : ℕ) (ω : Ω) : ℝ≥0 :=
  TauCeti.Probability.arrival τ m ω

/-- Definitional expansion of `skorohodArrival`. -/
theorem skorohodArrival_def {Ω : Type*} (τ : ℕ → Ω → ℝ≥0) (m : ℕ) (ω : Ω) :
    skorohodArrival τ m ω = TauCeti.Probability.arrival τ m ω := by rfl

/-- Pointwise evaluation of `skorohodArrival`. -/
@[simp] theorem skorohodArrival_apply {Ω : Type*} (τ : ℕ → Ω → ℝ≥0) (m : ℕ) (ω : Ω) :
    skorohodArrival τ m ω = TauCeti.Probability.arrival τ m ω := by rfl

/-- Brownian increment `Δ_m = W(T_{m+1}) - W(T_m)` across the `m`-th stopping interval. -/
def skorohodIncrement {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0) (m : ℕ) (ω : Ω) : ℝ :=
  W (skorohodArrival τ (m + 1) ω) ω - W (skorohodArrival τ m ω) ω

/-- Definitional expansion of `skorohodIncrement`. -/
theorem skorohodIncrement_def {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0) (m : ℕ)
    (ω : Ω) :
    skorohodIncrement W τ m ω =
      W (skorohodArrival τ (m + 1) ω) ω - W (skorohodArrival τ m ω) ω := by rfl

/-- Pointwise evaluation of `skorohodIncrement`. -/
@[simp] theorem skorohodIncrement_apply {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0)
    (m : ℕ) (ω : Ω) :
    skorohodIncrement W τ m ω =
      W (skorohodArrival τ (m + 1) ω) ω - W (skorohodArrival τ m ω) ω := by rfl

/-- Direction bit `σ_m = decide (Δ_m < 0)` (`true` for `-1`, `false` for `+1`). -/
def skorohodSign {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0) (m : ℕ) (ω : Ω) : Bool :=
  decide (skorohodIncrement W τ m ω < 0)

/-- Definitional expansion of `skorohodSign`. -/
theorem skorohodSign_def {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0) (m : ℕ) (ω : Ω) :
    skorohodSign W τ m ω = decide (skorohodIncrement W τ m ω < 0) := by rfl

/-- Pointwise evaluation of `skorohodSign`. -/
@[simp] theorem skorohodSign_apply {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0) (m : ℕ)
    (ω : Ω) :
    skorohodSign W τ m ω = decide (skorohodIncrement W τ m ω < 0) := by rfl

/-- Holding duration `E_m = |Δ_m| / n` spent traveling across the `m`-th increment at speed `n`. -/
def skorohodDuration {Ω : Type*} (n : ℕ) (W : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0) (m : ℕ)
    (ω : Ω) : ℝ≥0 :=
  (|skorohodIncrement W τ m ω| / (n : ℝ)).toNNReal

/-- Definitional expansion of `skorohodDuration`. -/
theorem skorohodDuration_def {Ω : Type*} (n : ℕ) (W : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0)
    (m : ℕ) (ω : Ω) :
    skorohodDuration n W τ m ω = (|skorohodIncrement W τ m ω| / (n : ℝ)).toNNReal := by rfl

/-- Pointwise evaluation of `skorohodDuration`. -/
@[simp] theorem skorohodDuration_apply {Ω : Type*} (n : ℕ) (W : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0)
    (m : ℕ) (ω : Ω) :
    skorohodDuration n W τ m ω = (|skorohodIncrement W τ m ω| / (n : ℝ)).toNNReal := by rfl

/-- Speed-`n` uniform transport process realized via Skorohod embedding on `(W, τ)`. Returns `0`
when `n = 0`. -/
def skorohodTransport {Ω : Type*} (n : ℕ) (W : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0) (t : ℝ≥0)
    (ω : Ω) : ℝ :=
  if n = 0 then 0
  else piecewiseTransport n (skorohodSign W τ) (skorohodDuration n W τ) (t : ℝ) ω

/-- Definitional expansion of `skorohodTransport`. -/
theorem skorohodTransport_def {Ω : Type*} (n : ℕ) (W : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0)
    (t : ℝ≥0) (ω : Ω) :
    skorohodTransport n W τ t ω =
      if n = 0 then 0
      else piecewiseTransport n (skorohodSign W τ) (skorohodDuration n W τ) (t : ℝ) ω := by rfl

/-- Pointwise evaluation of `skorohodTransport`. -/
@[simp] theorem skorohodTransport_apply {Ω : Type*} (n : ℕ) (W : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0)
    (t : ℝ≥0) (ω : Ω) :
    skorohodTransport n W τ t ω =
      if n = 0 then 0
      else piecewiseTransport n (skorohodSign W τ) (skorohodDuration n W τ) (t : ℝ) ω := by rfl

/-- At speed `n = 0`, `skorohodTransport` vanishes identically. -/
theorem skorohodTransport_zero_speed {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0) (t : ℝ≥0)
    (ω : Ω) : skorohodTransport 0 W τ t ω = 0 := by simp

/-! ### 2. Measurability, continuity, and deterministic (H2) bounds -/

/-- Measurability of `skorohodIncrement W τ m` for continuous measurable `W` and measurable `τ`. -/
theorem measurable_skorohodIncrement {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ} {τ : ℕ → Ω → ℝ≥0}
    (hW_meas : ∀ t, Measurable (W t)) (hW_cont : ∀ ω, Continuous (W · ω))
    (hτ_meas : ∀ m, Measurable (τ m)) (m : ℕ) :
    Measurable (skorohodIncrement W τ m) := by
  have heq : skorohodIncrement W τ m = fun ω ↦
      evalCont (fun t ↦ W t ω) (TauCeti.Probability.arrival τ (m + 1) ω) -
        evalCont (fun t ↦ W t ω) (TauCeti.Probability.arrival τ m ω) := by
    ext ω
    simp only [skorohodIncrement_apply, skorohodArrival_apply,
      evalCont_eq_of_continuous (hW_cont ω)]
  rw [heq]
  exact (measurable_evalCont_comp hW_meas
      (TauCeti.Probability.measurable_arrival hτ_meas (m + 1))).sub
    (measurable_evalCont_comp hW_meas (TauCeti.Probability.measurable_arrival hτ_meas m))

/-- Measurability of `skorohodSign W τ m`. -/
theorem measurable_skorohodSign {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ} {τ : ℕ → Ω → ℝ≥0}
    (hW_meas : ∀ t, Measurable (W t)) (hW_cont : ∀ ω, Continuous (W · ω))
    (hτ_meas : ∀ m, Measurable (τ m)) (m : ℕ) :
    Measurable (skorohodSign W τ m) := by
  have heq : skorohodSign W τ m =
      fun ω ↦ if skorohodIncrement W τ m ω < 0 then true else false := by
    ext ω; simp [skorohodSign_apply]
  rw [heq]
  exact Measurable.ite
    (measurableSet_lt (measurable_skorohodIncrement hW_meas hW_cont hτ_meas m) measurable_const)
    measurable_const measurable_const

/-- Measurability of `skorohodDuration n W τ m`. -/
theorem measurable_skorohodDuration {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    {W : ℝ≥0 → Ω → ℝ} {τ : ℕ → Ω → ℝ≥0}
    (hW_meas : ∀ t, Measurable (W t)) (hW_cont : ∀ ω, Continuous (W · ω))
    (hτ_meas : ∀ m, Measurable (τ m)) (m : ℕ) :
    Measurable (skorohodDuration n W τ m) := by
  simp_rw [funext (skorohodDuration_apply n W τ m)]
  exact measurable_real_toNNReal.comp
    ((continuous_abs.measurable.comp
      (measurable_skorohodIncrement hW_meas hW_cont hτ_meas m)).div_const (n : ℝ))

/-- Measurability of `skorohodTransport n W τ t`. -/
theorem measurable_skorohodTransport {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    {W : ℝ≥0 → Ω → ℝ} {τ : ℕ → Ω → ℝ≥0}
    (hW_meas : ∀ t, Measurable (W t)) (hW_cont : ∀ ω, Continuous (W · ω))
    (hτ_meas : ∀ m, Measurable (τ m)) (t : ℝ≥0) :
    Measurable (skorohodTransport n W τ t) := by
  by_cases hn : n = 0
  · subst hn
    simp_rw [funext (skorohodTransport_zero_speed W τ t)]
    exact measurable_const
  · simp_rw [funext (fun ω ↦ ite_eq_right hn ▸ skorohodTransport_apply n W τ t ω)]
    exact measurable_piecewiseTransport n
      (measurable_skorohodSign hW_meas hW_cont hτ_meas)
      (measurable_skorohodDuration n hW_meas hW_cont hτ_meas) (t : ℝ)

/-- Pathwise continuity of `skorohodTransport n W τ · ω` on `ℝ≥0`. -/
theorem continuous_skorohodTransport {Ω : Type*} (n : ℕ) (W : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0)
    (ω : Ω) : Continuous (skorohodTransport n W τ · ω) := by
  by_cases hn : n = 0
  · subst hn
    simp_rw [funext (fun t ↦ skorohodTransport_zero_speed W τ t ω)]
    exact continuous_const
  · simp_rw [funext (fun t ↦ ite_eq_right hn ▸ skorohodTransport_apply n W τ t ω)]
    exact (continuous_piecewiseTransport n (skorohodSign W τ) (skorohodDuration n W τ) ω).comp
      NNReal.continuous_coe

/-- Deterministic amplitude bound `|skorohodTransport n W τ t ω| ≤ n` on `[0, 1]` (`(H2)`). -/
theorem abs_skorohodTransport_le {Ω : Type*} (n : ℕ) (W : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0)
    {t : ℝ≥0} (ht : t ≤ 1) (ω : Ω) :
    |skorohodTransport n W τ t ω| ≤ (n : ℝ) := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [skorohodTransport_apply, ite_eq_right hn]
    exact abs_piecewiseTransport_le n (skorohodSign W τ) (skorohodDuration n W τ)
      ⟨t.coe_nonneg, NNReal.coe_le_one.mpr ht⟩ ω

/-- Deterministic speed-`n` Lipschitz bound
`|skorohodTransport n W τ t ω - skorohodTransport n W τ t' ω| ≤ n |t - t'|` (`(H2)`). -/
theorem abs_skorohodTransport_sub_le {Ω : Type*} (n : ℕ) (W : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0)
    (t t' : ℝ≥0) (ω : Ω) :
    |skorohodTransport n W τ t ω - skorohodTransport n W τ t' ω| ≤
      (n : ℝ) * |(t : ℝ) - (t' : ℝ)| := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [skorohodTransport_apply, ite_eq_right hn, skorohodTransport_apply, ite_eq_right hn]
    exact abs_piecewiseTransport_sub_le n (skorohodSign W τ) (skorohodDuration n W τ)
      (t : ℝ) (t' : ℝ) ω

/-- On nonexplosive holding-time paths (`0 < n`), `skorohodTransport` interpolates the Brownian
increments at the renewal arrival times of `skorohodDuration`. -/
theorem skorohodTransport_arrival_eq {Ω : Type*} {n : ℕ} (hn : 0 < n)
    (W : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0) {ω : Ω}
    (hω : Tendsto (fun k ↦ TauCeti.Probability.arrival (skorohodDuration n W τ) k ω)
      atTop atTop)
    (m : ℕ) :
    skorohodTransport n W τ (TauCeti.Probability.arrival (skorohodDuration n W τ) m ω) ω =
      W (TauCeti.Probability.arrival τ m ω) ω - W 0 ω := by
  have hn_ne : n ≠ 0 := hn.ne'
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [skorohodTransport_apply, ite_eq_right hn_ne,
    piecewiseTransport_arrival n (skorohodSign W τ) (skorohodDuration n W τ) hω m,
    Finset.mul_sum]
  have hterm (j : ℕ) :
      (n : ℝ) * ((if skorohodSign W τ j ω then (-1 : ℝ) else 1) *
          (skorohodDuration n W τ j ω : ℝ)) =
        W (TauCeti.Probability.arrival τ (j + 1) ω) ω -
          W (TauCeti.Probability.arrival τ j ω) ω := by
    have hnn : 0 ≤ |skorohodIncrement W τ j ω| / (n : ℝ) := by positivity
    rw [skorohodDuration_apply, Real.coe_toNNReal _ hnn, skorohodSign_apply]
    have hsign : (if decide (skorohodIncrement W τ j ω < 0) then (-1 : ℝ) else 1) *
        |skorohodIncrement W τ j ω| = skorohodIncrement W τ j ω := by
      by_cases h : skorohodIncrement W τ j ω < 0
      · rw [decide_eq_true h, abs_of_neg h]; simp
      · rw [decide_eq_false h, abs_of_nonneg (not_lt.mp h)]; simp
    calc (n : ℝ) * ((if decide (skorohodIncrement W τ j ω < 0) then (-1 : ℝ) else 1) *
          (|skorohodIncrement W τ j ω| / (n : ℝ)))
        = ((if decide (skorohodIncrement W τ j ω < 0) then (-1 : ℝ) else 1) *
            |skorohodIncrement W τ j ω|) * ((n : ℝ) / (n : ℝ)) := by ring
      _ = skorohodIncrement W τ j ω := by rw [hsign, div_self hn_pos.ne', mul_one]
      _ = W (TauCeti.Probability.arrival τ (j + 1) ω) ω -
            W (TauCeti.Probability.arrival τ j ω) ω := by simp
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j,
    Finset.sum_range_sub (fun k ↦ W (TauCeti.Probability.arrival τ k ω) ω) m,
    TauCeti.Probability.arrival_zero]

/-! ### 3. Joint Laplace law, (σ, E) independence, and `HasUniformTransportLaw` -/

private lemma charFun_rademacher_prod_expMeasure {n : ℕ} (hn : 0 < n) (ξ : ℝ) :
    ∫ p : ℝ × ℝ, Complex.exp ((ξ * (p.1 * p.2) : ℝ) * Complex.I)
        ∂(TauCeti.Probability.rademacherMeasure.prod (expMeasure (2 * (n : ℝ)))) =
      ((4 * (n : ℝ) ^ 2 / (4 * (n : ℝ) ^ 2 + ξ ^ 2) : ℝ) : ℂ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have : IsProbabilityMeasure TauCeti.Probability.rademacherMeasure := inferInstance
  have : IsProbabilityMeasure (expMeasure (2 * (n : ℝ))) := isProbabilityMeasure_expMeasure h2n_pos
  have hint : Integrable (fun p : ℝ × ℝ ↦ Complex.exp ((ξ * (p.1 * p.2) : ℝ) * Complex.I))
      (TauCeti.Probability.rademacherMeasure.prod (expMeasure (2 * (n : ℝ)))) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
      (Eventually.of_forall fun p ↦ ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [integral_prod _ hint]
  have h_inner (ε : ℝ) :
      ∫ y : ℝ, Complex.exp ((ξ * (ε * y) : ℝ) * Complex.I) ∂(expMeasure (2 * (n : ℝ))) =
        ((2 * (n : ℝ) : ℝ) : ℂ) /
          (((2 * (n : ℝ) : ℝ) : ℂ) - Complex.I * ((ξ * ε : ℝ) : ℂ)) := by
    have hmul : ∀ y : ℝ, ((ξ * (ε * y) : ℝ) : ℂ) * Complex.I =
        ((ξ * ε : ℝ) : ℂ) * (y : ℂ) * Complex.I := by
      intro y; push_cast; ring
    simp_rw [hmul, ← charFun_apply_real, TauCeti.Probability.charFun_expMeasure h2n_pos (ξ * ε)]
  simp_rw [h_inner]
  rw [TauCeti.Probability.integral_rademacherMeasure]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_neg,
    Complex.ofReal_natCast]
  have hne_pos : (n : ℂ) * 2 + Complex.I * (ξ : ℂ) ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have hne_neg : (n : ℂ) * 2 - Complex.I * (ξ : ℂ) ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have hne_sum : (n : ℂ) ^ 2 * 4 + (ξ : ℂ) ^ 2 ≠ 0 := by
    have hr : (0 : ℝ) < (n : ℝ) ^ 2 * 4 + ξ ^ 2 := by positivity
    exact_mod_cast hr.ne'
  have h1 : (2 : ℂ) * (n : ℂ) - Complex.I * ((ξ : ℂ) * (-1)) =
      (n : ℂ) * 2 + Complex.I * (ξ : ℂ) := by ring
  have h2 : (2 : ℂ) * (n : ℂ) - Complex.I * ((ξ : ℂ) * 1) =
      (n : ℂ) * 2 - Complex.I * (ξ : ℂ) := by ring
  rw [show 1 / 2 * (2 * (n : ℂ) / (2 * (n : ℂ) - Complex.I * ((ξ : ℂ) * -1))) +
        1 / 2 * (2 * (n : ℂ) / (2 * (n : ℂ) - Complex.I * ((ξ : ℂ) * 1))) =
      (n : ℂ) / ((n : ℂ) * 2 + Complex.I * (ξ : ℂ)) +
        (n : ℂ) / ((n : ℂ) * 2 - Complex.I * (ξ : ℂ)) from by rw [h1, h2]; ring]
  rw [div_add_div _ _ hne_pos hne_neg]
  rw [show (4 * (n : ℂ) ^ 2 / (4 * (n : ℂ) ^ 2 + (ξ : ℂ) ^ 2)) =
      (4 * (n : ℂ) ^ 2) / ((n : ℂ) ^ 2 * 4 + (ξ : ℂ) ^ 2) from by ring]
  have hprod : ((n : ℂ) * 2 + Complex.I * (ξ : ℂ)) * ((n : ℂ) * 2 - Complex.I * (ξ : ℂ)) =
      (n : ℂ) ^ 2 * 4 + (ξ : ℂ) ^ 2 := by
    calc ((n : ℂ) * 2 + Complex.I * (ξ : ℂ)) * ((n : ℂ) * 2 - Complex.I * (ξ : ℂ))
        = 4 * (n : ℂ) ^ 2 - (Complex.I * Complex.I) * (ξ : ℂ) ^ 2 := by ring
      _ = (n : ℂ) ^ 2 * 4 + (ξ : ℂ) ^ 2 := by rw [Complex.I_mul_I]; ring
  rw [div_eq_div_iff (mul_ne_zero hne_pos hne_neg) hne_sum, hprod]
  ring

private lemma map_skorohodIncrement_fin_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) {W : ℝ≥0 → Ω → ℝ} {τ : ℕ → Ω → ℝ≥0}
    (hW : IsBrownianReal W P) (hW_meas : ∀ t, Measurable (W t))
    (hW_cont : ∀ ω, Continuous (W · ω))
    (hτ_meas : ∀ m, Measurable (τ m)) (hτ_indep : iIndepFun τ P)
    (hτ_law : ∀ m, HasLaw (fun ω ↦ (τ m ω : ℝ)) (expMeasure (2 * (n : ℝ) ^ 2)) P)
    (hWτ_indep : IndepFun (fun ω t ↦ W t ω) (fun ω m ↦ τ m ω) P) (M : ℕ) :
    P.map (fun ω (m : Fin M) ↦ skorohodIncrement W τ m ω) =
      (Measure.pi fun _ : Fin M ↦
        TauCeti.Probability.rademacherMeasure.prod (expMeasure (2 * (n : ℝ)))).map
        (fun q m ↦ (q m).1 * (q m).2) := by
  have : IsProbabilityMeasure P := hτ_indep.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have h2n2_pos : (0 : ℝ) < 2 * (n : ℝ) ^ 2 := by positivity
  have : IsProbabilityMeasure TauCeti.Probability.rademacherMeasure := inferInstance
  have : IsProbabilityMeasure (expMeasure (2 * (n : ℝ))) := isProbabilityMeasure_expMeasure h2n_pos
  have hm_inc : Measurable (fun ω (m : Fin M) ↦ skorohodIncrement W τ m ω) :=
    measurable_pi_iff.mpr fun m ↦ measurable_skorohodIncrement hW_meas hW_cont hτ_meas m
  have hm_mul : Measurable (fun (q : Fin M → ℝ × ℝ) m ↦ (q m).1 * (q m).2) :=
    measurable_pi_iff.mpr fun m ↦
      (measurable_fst.comp (measurable_pi_apply m)).mul
        (measurable_snd.comp (measurable_pi_apply m))
  have : IsFiniteMeasure (P.map (fun ω (m : Fin M) ↦ skorohodIncrement W τ m ω)) :=
    Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure
      ((Measure.pi fun _ : Fin M ↦
        TauCeti.Probability.rademacherMeasure.prod (expMeasure (2 * (n : ℝ)))).map
        (fun q m ↦ (q m).1 * (q m).2)) :=
    Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  let ξ : Fin M → ℝ := fun m ↦ L (Pi.single m 1)
  have hL : ∀ x : Fin M → ℝ, L x = ∑ m : Fin M, ξ m * x m := fun x ↦ by
    conv_lhs => rw [show x = ∑ m : Fin M, x m • Pi.single m (1 : ℝ) by
      ext q; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  have h_rhs :
      charFunDual ((Measure.pi fun _ : Fin M ↦
        TauCeti.Probability.rademacherMeasure.prod (expMeasure (2 * (n : ℝ)))).map
        (fun q m ↦ (q m).1 * (q m).2)) L =
        ∏ m : Fin M, ((4 * (n : ℝ) ^ 2 / (4 * (n : ℝ) ^ 2 + (ξ m) ^ 2) : ℝ) : ℂ) := by
    rw [charFunDual_apply, integral_map hm_mul.aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))]
    simp_rw [hL, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    rw [integral_fintype_prod_eq_prod
      (fun (m : Fin M) (q : ℝ × ℝ) ↦ Complex.exp ((ξ m * (q.1 * q.2) : ℝ) * Complex.I))]
    exact Finset.prod_congr rfl fun m _ ↦ charFun_rademacher_prod_expMeasure hn (ξ m)
  let P_W : Measure (ℝ≥0 → ℝ) := P.map (fun ω t ↦ W t ω)
  let P_τ : Measure (ℕ → ℝ≥0) := P.map (fun ω j ↦ τ j ω)
  have hm_W : Measurable (fun ω (t : ℝ≥0) ↦ W t ω) := measurable_pi_iff.mpr hW_meas
  have hm_τ : Measurable (fun ω (j : ℕ) ↦ τ j ω) := measurable_pi_iff.mpr hτ_meas
  have : IsProbabilityMeasure P_W := by dsimp only [P_W]; infer_instance
  have : IsProbabilityMeasure P_τ := by dsimp only [P_τ]; infer_instance
  let arr₀ : ℕ → (ℕ → ℝ≥0) → ℝ≥0 := TauCeti.Probability.arrival (fun k (u : ℕ → ℝ≥0) ↦ u k)
  have harr₀_meas (k : ℕ) : Measurable (arr₀ k) :=
    TauCeti.Probability.measurable_arrival (fun j ↦ measurable_pi_apply j) k
  let F : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0) → ℂ := fun p ↦
    Complex.exp ((∑ m : Fin M, ξ m *
      (evalCont p.1 (arr₀ (m + 1) p.2) - evalCont p.1 (arr₀ m p.2)) : ℝ) * Complex.I)
  have hF_meas : Measurable F := by
    refine Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp ?_).mul measurable_const)
    refine Finset.measurable_sum _ fun m _ ↦ measurable_const.mul ?_
    exact (measurable_evalCont.comp
      (measurable_fst.prodMk ((harr₀_meas _).comp measurable_snd))).sub
      (measurable_evalCont.comp
        (measurable_fst.prodMk ((harr₀_meas _).comp measurable_snd)))
  have hF_int : Integrable F (P_W.prod P_τ) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ ?_)
    dsimp only [F]; rw [Complex.norm_exp_ofReal_mul_I]
  have hprod_map : P.map (fun ω ↦ ((fun t ↦ W t ω), (fun j ↦ τ j ω))) = P_W.prod P_τ :=
    hWτ_indep.map_prod_eq_prod_map_map hm_W.aemeasurable hm_τ.aemeasurable
  have h_lhs_F :
      charFunDual (P.map (fun ω (m : Fin M) ↦ skorohodIncrement W τ m ω)) L =
        ∫ p, F p ∂(P_W.prod P_τ) := by
    rw [charFunDual_apply, integral_map hm_inc.aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))]
    simp_rw [hL]
    have hF_omega (ω : Ω) :
        F (fun t ↦ W t ω, fun j ↦ τ j ω) =
          Complex.exp ((∑ m : Fin M, ξ m * skorohodIncrement W τ m ω : ℝ) * Complex.I) := by
      simp only [F, skorohodIncrement_apply, skorohodArrival_apply,
        evalCont_eq_of_continuous (hW_cont ω), arr₀, TauCeti.Probability.arrival_def]
    simp_rw [← hF_omega, ← hprod_map]
    exact (integral_map (hm_W.prodMk hm_τ).aemeasurable
      (hprod_map ▸ hF_meas.aestronglyMeasurable)).symm
  have h_inner (t_seq : ℕ → ℝ≥0) :
      ∫ f, F (f, t_seq) ∂P_W =
        ∏ m : Fin M, ((Real.exp (-((ξ m) ^ 2 / 2) * (t_seq m : ℝ)) : ℝ) : ℂ) := by
    let a : ℕ → ℝ≥0 := fun k ↦ arr₀ k t_seq
    let S_eq : Set (ℝ≥0 → ℝ) :=
      ⋂ k : ℕ, {f : ℝ≥0 → ℝ | evalCont f (a k) = f (a k)}
    have hS_meas : MeasurableSet S_eq := by
      refine MeasurableSet.iInter fun k ↦ ?_
      have heq_pre : {f : ℝ≥0 → ℝ | evalCont f (a k) = f (a k)} =
          (fun f : ℝ≥0 → ℝ ↦ evalCont f (a k) - f (a k)) ⁻¹' {0} := by
        ext f; simp [sub_eq_zero]
      rw [heq_pre]
      exact ((measurable_evalCont.comp (measurable_id.prodMk measurable_const)).sub
        (measurable_pi_apply (a k))) (measurableSet_singleton 0)
    have hae_W : ∀ᵐ f ∂P_W, f ∈ S_eq := by
      rw [ae_iff]
      change P_W S_eqᶜ = 0
      rw [show P_W = P.map (fun ω t ↦ W t ω) from rfl, Measure.map_apply hm_W hS_meas.compl]
      have hempty : (fun ω t ↦ W t ω) ⁻¹' S_eqᶜ = ∅ := by
        ext ω; simp only [Set.mem_preimage, Set.mem_compl_iff, S_eq, Set.mem_iInter,
          Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        exact fun k ↦ evalCont_eq_of_continuous (hW_cont ω) (a k)
      rw [hempty, measure_empty]
    have hcongr : ∫ f, F (f, t_seq) ∂P_W =
        ∫ f, Complex.exp ((∑ m : Fin M, ξ m * (f (a (m + 1)) - f (a m)) : ℝ) * Complex.I)
          ∂P_W := by
      refine integral_congr_ae (hae_W.mono fun f hf ↦ ?_)
      simp only [S_eq, Set.mem_iInter, Set.mem_ofPred_eq] at hf
      simp only [F, a]
      congr 3; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hf (m + 1), hf m]
    rw [hcongr, show P_W = P.map (fun ω t ↦ W t ω) from rfl,
      integral_map hm_W.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
    simp_rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    let t_fin : Fin (M + 1) → ℝ≥0 := fun k ↦ a k.1
    have ht_mono : Monotone t_fin := fun j k hjk ↦
      TauCeti.Probability.monotone_arrival _ t_seq hjk
    let ΔW : Fin M → Ω → ℝ := fun m ω ↦ W (t_fin m.succ) ω - W (t_fin m.castSucc) ω
    have hΔW_indep : iIndepFun ΔW P := hW.toIsPreBrownianReal.hasIndepIncrements M t_fin ht_mono
    have hΔW_meas (m : Fin M) : Measurable (ΔW m) := (hW_meas _).sub (hW_meas _)
    have h_ind_exp : iIndepFun
        (fun (m : Fin M) ω ↦ Complex.exp ((ξ m * ΔW m ω : ℝ) * Complex.I)) P :=
      hΔW_indep.comp (fun m x ↦ Complex.exp ((ξ m * x : ℝ) * Complex.I))
        (fun m ↦ Complex.continuous_exp.measurable.comp
          ((Complex.continuous_ofReal.measurable.comp
            (measurable_const.mul measurable_id)).mul measurable_const))
    have h_meas_exp (m : Fin M) :
        AEStronglyMeasurable (fun ω ↦ Complex.exp ((ξ m * ΔW m ω : ℝ) * Complex.I)) P :=
      (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp
          (measurable_const.mul (hΔW_meas m))).mul measurable_const)).aestronglyMeasurable
    have h_prod_int := h_ind_exp.integral_fun_prod_eq_prod_integral h_meas_exp
    simp only [ΔW, t_fin, Fin.val_castSucc, Fin.val_succ] at h_prod_int
    change ∫ ω, ∏ m : Fin M,
        Complex.exp (((ξ m * (W (a (m + 1)) ω - W (a m) ω) : ℝ)) * Complex.I) ∂P = _
    rw [h_prod_int]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    have h_char :
        ∫ ω, Complex.exp (((ξ m * (W (a (m + 1)) ω - W (a m) ω) : ℝ)) * Complex.I) ∂P =
          charFun (P.map (W (a (m + 1)) - W (a m))) (ξ m) := by
      rw [charFun_apply_real, integral_map ((hW_meas _).sub (hW_meas _)).aemeasurable
        (Measurable.aestronglyMeasurable (by fun_prop))]
      simp only [Pi.sub_apply, Complex.ofReal_mul, mul_assoc]
    have hlaw_sub := hW.toIsPreBrownianReal.hasLaw_sub_of_le
      (TauCeti.Probability.monotone_arrival (fun k (u : ℕ → ℝ≥0) ↦ u k) t_seq (Nat.le_succ m.1))
    have ha_diff : a (m + 1) - a m = t_seq m := by
      simp only [a, arr₀, TauCeti.Probability.arrival_succ, add_tsub_cancel_left]
    rw [h_char, hlaw_sub.map_eq, ha_diff, charFun_gaussianReal]
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [h_lhs_F, integral_prod_symm _ hF_int]
  simp_rw [h_inner]
  rw [show P_τ = P.map (fun ω j ↦ τ j ω) from rfl,
    integral_map hm_τ.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  let G : Fin M → Ω → ℂ := fun m ω ↦ ((Real.exp (-((ξ m) ^ 2 / 2) * (τ m ω : ℝ)) : ℝ) : ℂ)
  have hG_indep : iIndepFun G P :=
    (hτ_indep.precomp Fin.val_injective).comp
      (fun m (x : ℝ≥0) ↦ ((Real.exp (-((ξ m) ^ 2 / 2) * (x : ℝ)) : ℝ) : ℂ))
      (fun m ↦ Complex.continuous_ofReal.measurable.comp
        ((Real.continuous_exp.measurable.comp
          (measurable_const.mul measurable_coe_nnreal_real))))
  have hG_meas (m : Fin M) : AEStronglyMeasurable (G m) P :=
    (Complex.continuous_ofReal.measurable.comp
      ((Real.continuous_exp.measurable.comp
        (measurable_const.mul
          (measurable_coe_nnreal_real.comp (hτ_meas m)))))).aestronglyMeasurable
  rw [hG_indep.integral_fun_prod_eq_prod_integral hG_meas, h_rhs]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  have hmgf :
      ∫ ω, Real.exp (-((ξ m) ^ 2 / 2) * (τ m ω : ℝ)) ∂P =
        4 * (n : ℝ) ^ 2 / (4 * (n : ℝ) ^ 2 + (ξ m) ^ 2) := by
    have hlt : -((ξ m) ^ 2 / 2) < 2 * (n : ℝ) ^ 2 := by
      have hle : -((ξ m) ^ 2 / 2) ≤ 0 := neg_nonpos.mpr (by positivity)
      linarith
    have hmgf_eq : ∫ ω, Real.exp (-((ξ m) ^ 2 / 2) * (τ m ω : ℝ)) ∂P =
        mgf id (expMeasure (2 * (n : ℝ) ^ 2)) (-((ξ m) ^ 2 / 2)) := by
      rw [mgf, ← (hτ_law m).map_eq,
        integral_map (hτ_law m).aemeasurable
          (f := fun x : ℝ ↦ Real.exp (-((ξ m) ^ 2 / 2) * id x))
          ((by fun_prop : Continuous fun x : ℝ ↦
            Real.exp (-((ξ m) ^ 2 / 2) * id x)).aestronglyMeasurable)]
      rfl
    rw [hmgf_eq, TauCeti.Probability.mgf_id_expMeasure h2n2_pos hlt]
    have hsimp : 2 * (n : ℝ) ^ 2 - -((ξ m) ^ 2 / 2) = (4 * (n : ℝ) ^ 2 + (ξ m) ^ 2) / 2 := by ring
    rw [hsimp]
    have hden : 4 * (n : ℝ) ^ 2 + (ξ m) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [show (∫ ω, G m ω ∂P) = ((∫ ω, Real.exp (-((ξ m) ^ 2 / 2) * (τ m ω : ℝ)) ∂P : ℝ) : ℂ) from
    integral_ofReal]
  rw [hmgf]

private lemma map_rademacher_decide :
    TauCeti.Probability.rademacherMeasure.map (fun ε : ℝ ↦ decide (ε = -1)) = fairBoolMeasure := by
  have hm : Measurable (fun ε : ℝ ↦ decide (ε = -1)) := by
    have heq : (fun ε : ℝ ↦ decide (ε = -1)) =
        fun ε : ℝ ↦ if ε = -1 then true else false := by
      ext ε; simp
    rw [heq]
    exact Measurable.ite (measurableSet_singleton (-1 : ℝ)) measurable_const measurable_const
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [Measure.map_apply hm (measurableSet_singleton b), fairBoolMeasure_singleton]
  cases b
  · have hpre : (fun ε : ℝ ↦ decide (ε = -1)) ⁻¹' {false} = {(-1 : ℝ)}ᶜ := by
      ext ε; simp
    have : IsProbabilityMeasure TauCeti.Probability.rademacherMeasure := inferInstance
    rw [hpre, prob_compl_eq_one_sub (measurableSet_singleton (-1 : ℝ)),
      TauCeti.Probability.rademacherMeasure_singleton]
    norm_num
  · have hpre : (fun ε : ℝ ↦ decide (ε = -1)) ⁻¹' {true} = {(-1 : ℝ)} := by
      ext ε; simp
    rw [hpre, TauCeti.Probability.rademacherMeasure_singleton]
    norm_num

private lemma map_expMeasure_div_toNNReal {n : ℕ} (hn : 0 < n) :
    (expMeasure (2 * (n : ℝ))).map (fun y : ℝ ↦ (y / (n : ℝ)).toNNReal) =
      TauCeti.Probability.nnrealExpMeasure (2 * (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hinv_pos : (0 : ℝ) < (1 / (n : ℝ)) := by positivity
  have hfun : (fun y : ℝ ↦ (y / (n : ℝ)).toNNReal) =
      Real.toNNReal ∘ (fun y : ℝ ↦ (1 / (n : ℝ)) * y) := by
    ext y; simp [div_eq_mul_inv, mul_comm]
  rw [hfun, ← Measure.map_map measurable_real_toNNReal (measurable_const_mul _),
    TauCeti.Probability.expMeasure_map_const_mul hinv_pos,
    TauCeti.Probability.nnrealExpMeasure_def]
  congr 2
  field_simp [hn_pos.ne']

private lemma map_prod_infinitePi_eq_infinitePi {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {ν₁ : Measure α} {ν₂ : Measure β}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    ((Measure.infinitePi fun _ : ℕ ↦ ν₁).prod (Measure.infinitePi fun _ : ℕ ↦ ν₂)).map
      (fun p : (ℕ → α) × (ℕ → β) ↦ fun m ↦ (p.1 m, p.2 m)) =
      Measure.infinitePi (fun _ : ℕ ↦ ν₁.prod ν₂) := by
  let Φ : (ℕ → α) × (ℕ → β) → (ℕ → α × β) := fun p m ↦ (p.1 m, p.2 m)
  have hΦ : Measurable Φ := measurable_pi_iff.mpr fun m ↦
    ((measurable_pi_apply m).comp measurable_fst).prodMk
      ((measurable_pi_apply m).comp measurable_snd)
  refine Measure.eq_infinitePi (fun _ : ℕ ↦ ν₁.prod ν₂) fun s t ht ↦ ?_
  rw [Measure.map_apply hΦ (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
  have hpre : Φ ⁻¹' ((s : Set ℕ).pi t) =
      (Prod.map s.restrict s.restrict) ⁻¹'
        ((MeasurableEquiv.arrowProdEquivProdArrow α β s).symm ⁻¹'
          ((Set.univ : Set s).pi fun i ↦ t i.1)) := by
    ext ⟨a, b⟩
    simp [Φ, Finset.restrict_def, MeasurableEquiv.arrowProdEquivProdArrow]
  let P₁ : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ ↦ ν₁
  let P₂ : Measure (ℕ → β) := Measure.infinitePi fun _ : ℕ ↦ ν₂
  have hm_res1 : Measurable (s.restrict : (ℕ → α) → s → α) := Finset.measurable_restrict s
  have hm_res2 : Measurable (s.restrict : (ℕ → β) → s → β) := Finset.measurable_restrict s
  have hmp_res1 : MeasurePreserving (s.restrict : (ℕ → α) → s → α) P₁
      (Measure.pi fun _ : s ↦ ν₁) :=
    ⟨hm_res1, Measure.infinitePi_map_restrict (fun _ : ℕ ↦ ν₁)⟩
  have hmp_res2 : MeasurePreserving (s.restrict : (ℕ → β) → s → β) P₂
      (Measure.pi fun _ : s ↦ ν₂) :=
    ⟨hm_res2, Measure.infinitePi_map_restrict (fun _ : ℕ ↦ ν₂)⟩
  have hmp_prod := hmp_res1.prod hmp_res2
  have hmp_eq := (measurePreserving_arrowProdEquivProdArrow α β s
    (fun _ ↦ ν₁) (fun _ ↦ ν₂)).symm
  rw [hpre, ← Measure.map_apply (hm_res1.prodMap hm_res2)
      ((MeasurableSet.univ_pi fun i ↦ ht i.1).preimage hmp_eq.measurable),
    hmp_prod.map_eq,
    ← Measure.map_apply hmp_eq.measurable (MeasurableSet.univ_pi fun i ↦ ht i.1),
    hmp_eq.map_eq, Measure.pi_pi,
    Finset.univ_eq_attach, Finset.prod_attach s (fun i ↦ (ν₁.prod ν₂) (t i))]

private lemma map_skorohodSign_prod_skorohodDuration {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 0 < n) {W : ℝ≥0 → Ω → ℝ} {τ : ℕ → Ω → ℝ≥0}
    (hW : IsBrownianReal W P) (hW_meas : ∀ t, Measurable (W t))
    (hW_cont : ∀ ω, Continuous (W · ω))
    (hτ_meas : ∀ m, Measurable (τ m)) (hτ_indep : iIndepFun τ P)
    (hτ_law : ∀ m, HasLaw (fun ω ↦ (τ m ω : ℝ)) (expMeasure (2 * (n : ℝ) ^ 2)) P)
    (hWτ_indep : IndepFun (fun ω t ↦ W t ω) (fun ω m ↦ τ m ω) P) :
    P.map (fun ω ↦ (fun m ↦ skorohodSign W τ m ω, fun m ↦ skorohodDuration n W τ m ω)) =
      fairBoolSeqMeasure.prod
        (Measure.infinitePi fun _ : ℕ ↦
          TauCeti.Probability.nnrealExpMeasure (2 * (n : ℝ) ^ 2)) := by
  have : IsProbabilityMeasure P := hτ_indep.isProbabilityMeasure
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  have : IsProbabilityMeasure fairBoolSeqMeasure := isProbabilityMeasure_fairBoolSeqMeasure
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have h2n2_pos : (0 : ℝ) < 2 * (n : ℝ) ^ 2 := by positivity
  have : IsProbabilityMeasure TauCeti.Probability.rademacherMeasure := inferInstance
  have : IsProbabilityMeasure (expMeasure (2 * (n : ℝ))) := isProbabilityMeasure_expMeasure h2n_pos
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure (2 * (n : ℝ) ^ 2)) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure h2n2_pos
  let ν₁ : Measure Bool := fairBoolMeasure
  let ν₂ : Measure ℝ≥0 := TauCeti.Probability.nnrealExpMeasure (2 * (n : ℝ) ^ 2)
  let φ : ℝ → Bool × ℝ≥0 := fun x ↦ (decide (x < 0), (|x| / (n : ℝ)).toNNReal)
  have hφ : Measurable φ := by
    have h1 : Measurable (fun x : ℝ ↦ decide (x < 0)) := by
      have heq : (fun x : ℝ ↦ decide (x < 0)) = fun x : ℝ ↦ if x < 0 then true else false := by
        ext x; simp
      rw [heq]
      exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const
    exact h1.prodMk (measurable_real_toNNReal.comp (continuous_abs.measurable.div_const (n : ℝ)))
  let μ_radExp : Measure (ℝ × ℝ) :=
    TauCeti.Probability.rademacherMeasure.prod (expMeasure (2 * (n : ℝ)))
  have hsingle :
      μ_radExp.map (fun p : ℝ × ℝ ↦ φ (p.1 * p.2)) = ν₁.prod ν₂ := by
    let ψ₁ : ℝ → Bool := fun ε ↦ decide (ε = -1)
    let ψ₂ : ℝ → ℝ≥0 := fun y ↦ (y / (n : ℝ)).toNNReal
    have hψ₁ : Measurable ψ₁ := by
      have heq : ψ₁ = fun ε : ℝ ↦ if ε = -1 then true else false := by
        ext ε; simp [ψ₁]
      rw [heq]
      exact Measurable.ite (measurableSet_singleton (-1 : ℝ)) measurable_const measurable_const
    have hψ₂ : Measurable ψ₂ := measurable_real_toNNReal.comp (measurable_id.div_const (n : ℝ))
    have hae_rad : ∀ᵐ p : ℝ × ℝ ∂μ_radExp, p.1 = 1 ∨ p.1 = -1 := by
      have h1 := TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (μ := TauCeti.Probability.rademacherMeasure) (ε := id) Measure.map_id
      exact MeasureTheory.measurePreserving_fst.quasiMeasurePreserving.ae h1
    have hae_exp : ∀ᵐ p : ℝ × ℝ ∂μ_radExp, 0 < p.2 :=
      MeasureTheory.measurePreserving_snd.quasiMeasurePreserving.ae
        (TauCeti.Probability.ae_pos_expMeasure (2 * (n : ℝ)))
    have hae_eq : (fun p : ℝ × ℝ ↦ φ (p.1 * p.2)) =ᵐ[μ_radExp] Prod.map ψ₁ ψ₂ := by
      filter_upwards [hae_rad, hae_exp] with p hp1 hp2
      rcases hp1 with h1 | hneg1
      · simp [φ, ψ₁, ψ₂, Prod.map, h1, not_lt.mpr hp2.le, abs_of_pos hp2,
          decide_eq_false (by norm_num : ¬((1 : ℝ) = -1))]
      · simp [φ, ψ₁, ψ₂, Prod.map, hneg1, abs_of_pos hp2, decide_eq_true hp2]
    rw [Measure.map_congr hae_eq]
    have hmp₁ : MeasurePreserving ψ₁ TauCeti.Probability.rademacherMeasure ν₁ :=
      ⟨hψ₁, map_rademacher_decide⟩
    have hmp₂ : MeasurePreserving ψ₂ (expMeasure (2 * (n : ℝ))) ν₂ :=
      ⟨hψ₂, map_expMeasure_div_toNNReal hn⟩
    exact (hmp₁.prod hmp₂).map_eq
  have hfin (M : ℕ) :
      P.map (fun ω (m : Fin M) ↦ (skorohodSign W τ m ω, skorohodDuration n W τ m ω)) =
        Measure.pi fun _ : Fin M ↦ ν₁.prod ν₂ := by
    have h_comp :
        (fun ω (m : Fin M) ↦ (skorohodSign W τ m ω, skorohodDuration n W τ m ω)) =
          (fun v (m : Fin M) ↦ φ (v m)) ∘
            (fun ω (m : Fin M) ↦ skorohodIncrement W τ m ω) := rfl
    have hm_inc : Measurable (fun ω (m : Fin M) ↦ skorohodIncrement W τ m ω) :=
      measurable_pi_iff.mpr fun m ↦ measurable_skorohodIncrement hW_meas hW_cont hτ_meas m
    have hm_φpi : Measurable (fun (v : Fin M → ℝ) (m : Fin M) ↦ φ (v m)) :=
      measurable_pi_iff.mpr fun m ↦ hφ.comp (measurable_pi_apply m)
    have hm_mul : Measurable (fun (q : Fin M → ℝ × ℝ) (m : Fin M) ↦ (q m).1 * (q m).2) :=
      measurable_pi_iff.mpr fun m ↦
        (measurable_fst.comp (measurable_pi_apply m)).mul
          (measurable_snd.comp (measurable_pi_apply m))
    rw [h_comp, ← Measure.map_map hm_φpi hm_inc,
      map_skorohodIncrement_fin_eq hn hW hW_meas hW_cont hτ_meas hτ_indep hτ_law hWτ_indep M,
      Measure.map_map hm_φpi hm_mul]
    have hmp_pi : MeasurePreserving
        (fun (q : Fin M → ℝ × ℝ) (m : Fin M) ↦ φ ((q m).1 * (q m).2))
        (Measure.pi fun _ : Fin M ↦ μ_radExp)
        (Measure.pi fun _ : Fin M ↦ ν₁.prod ν₂) :=
      measurePreserving_pi _ _ fun _ ↦
        ⟨hφ.comp (measurable_fst.mul measurable_snd), hsingle⟩
    exact hmp_pi.map_eq
  have hm_sig (m : ℕ) : Measurable (skorohodSign W τ m) :=
    measurable_skorohodSign hW_meas hW_cont hτ_meas m
  have hm_dur (m : ℕ) : Measurable (skorohodDuration n W τ m) :=
    measurable_skorohodDuration n hW_meas hW_cont hτ_meas m
  have hpair_inf :
      P.map (fun ω (m : ℕ) ↦ (skorohodSign W τ m ω, skorohodDuration n W τ m ω)) =
        Measure.infinitePi (fun _ : ℕ ↦ ν₁.prod ν₂) := by
    refine Measure.eq_infinitePi (fun _ : ℕ ↦ ν₁.prod ν₂) fun s t ht ↦ ?_
    let M : ℕ := s.sup id + 1
    let ιs : s → Fin M := fun i ↦ ⟨i.1, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2)⟩
    have hιs_inj : Function.Injective ιs := fun i j hij ↦ by
      ext; exact congrArg Fin.val hij
    let res : (Fin M → Bool × ℝ≥0) → (s → Bool × ℝ≥0) := fun v i ↦ v (ιs i)
    have hres_meas : Measurable res := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (ιs i)
    have h_pi_res : (Measure.pi fun _ : Fin M ↦ ν₁.prod ν₂).map res =
        Measure.pi fun _ : s ↦ ν₁.prod ν₂ := by
      have hind := (iIndepFun_pi (μ := fun _ : Fin M ↦ ν₁.prod ν₂)
        (fun _ ↦ measurable_id.aemeasurable)).precomp hιs_inj
      rw [hind.map_fun_eq_pi_map (fun i ↦ (measurable_pi_apply (ιs i)).aemeasurable)]
      congr 1; funext i
      exact (measurePreserving_eval (fun _ : Fin M ↦ ν₁.prod ν₂) (ιs i)).map_eq
    have h_pre_pi :
        (fun ω (m : ℕ) ↦ (skorohodSign W τ m ω, skorohodDuration n W τ m ω)) ⁻¹'
          ((s : Set ℕ).pi t) =
        (res ∘ fun ω (m : Fin M) ↦ (skorohodSign W τ m ω, skorohodDuration n W τ m ω)) ⁻¹'
          ((Set.univ : Set s).pi fun i ↦ t i.1) := by
      ext ω; simp [res, ιs]
    have hm_fin : Measurable
        (fun ω (m : Fin M) ↦ (skorohodSign W τ m ω, skorohodDuration n W τ m ω)) :=
      measurable_pi_iff.mpr fun m ↦ (hm_sig m).prodMk (hm_dur m)
    rw [Measure.map_apply (measurable_pi_iff.mpr fun m ↦ (hm_sig m).prodMk (hm_dur m))
        (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i),
      h_pre_pi, ← Measure.map_apply (hres_meas.comp hm_fin) (MeasurableSet.univ_pi fun i ↦ ht i.1),
      ← Measure.map_map hres_meas hm_fin, hfin M, h_pi_res, Measure.pi_pi,
      Finset.univ_eq_attach, Finset.prod_attach s (fun i ↦ (ν₁.prod ν₂) (t i))]
  let Φ : (ℕ → Bool × ℝ≥0) → (ℕ → Bool) × (ℕ → ℝ≥0) :=
    fun q ↦ (fun m ↦ (q m).1, fun m ↦ (q m).2)
  let Ψ : (ℕ → Bool) × (ℕ → ℝ≥0) → (ℕ → Bool × ℝ≥0) :=
    fun p m ↦ (p.1 m, p.2 m)
  have hΦ : Measurable Φ :=
    (measurable_pi_iff.mpr fun m ↦ measurable_fst.comp (measurable_pi_apply m)).prodMk
      (measurable_pi_iff.mpr fun m ↦ measurable_snd.comp (measurable_pi_apply m))
  have hΨ : Measurable Ψ := measurable_pi_iff.mpr fun m ↦
    ((measurable_pi_apply m).comp measurable_fst).prodMk
      ((measurable_pi_apply m).comp measurable_snd)
  have hΦΨ : Φ ∘ Ψ = id := by ext p <;> rfl
  have hinf_prod :
      (Measure.infinitePi (fun _ : ℕ ↦ ν₁.prod ν₂)).map Φ =
        fairBoolSeqMeasure.prod (Measure.infinitePi fun _ : ℕ ↦ ν₂) := by
    rw [fairBoolSeqMeasure_def, ← map_prod_infinitePi_eq_infinitePi (ν₁ := ν₁) (ν₂ := ν₂),
      Measure.map_map hΦ hΨ, hΦΨ, Measure.map_id]
  have hm_pair :
      Measurable (fun ω (m : ℕ) ↦ (skorohodSign W τ m ω, skorohodDuration n W τ m ω)) :=
    measurable_pi_iff.mpr fun m ↦ (hm_sig m).prodMk (hm_dur m)
  change P.map (Φ ∘ fun ω (m : ℕ) ↦ (skorohodSign W τ m ω, skorohodDuration n W τ m ω)) = _
  rw [← Measure.map_map hΦ hm_pair, hpair_inf, hinf_prod]

private lemma map_skorohodSign_and_duration_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) {W : ℝ≥0 → Ω → ℝ} {τ : ℕ → Ω → ℝ≥0}
    (hW : IsBrownianReal W P) (hW_meas : ∀ t, Measurable (W t))
    (hW_cont : ∀ ω, Continuous (W · ω))
    (hτ_meas : ∀ m, Measurable (τ m)) (hτ_indep : iIndepFun τ P)
    (hτ_law : ∀ m, HasLaw (fun ω ↦ (τ m ω : ℝ)) (expMeasure (2 * (n : ℝ) ^ 2)) P)
    (hWτ_indep : IndepFun (fun ω t ↦ W t ω) (fun ω m ↦ τ m ω) P) :
    P.map (fun ω m ↦ skorohodSign W τ m ω) = fairBoolSeqMeasure ∧
      P.map (fun ω m ↦ skorohodDuration n W τ m ω) =
        Measure.infinitePi
          (fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure (2 * (n : ℝ) ^ 2)) := by
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  have : IsProbabilityMeasure fairBoolSeqMeasure := isProbabilityMeasure_fairBoolSeqMeasure
  have h2n2_pos : (0 : ℝ) < 2 * (n : ℝ) ^ 2 := by positivity
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure (2 * (n : ℝ) ^ 2)) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure h2n2_pos
  have hm_sig : Measurable (fun ω m ↦ skorohodSign W τ m ω) :=
    measurable_pi_iff.mpr fun m ↦ measurable_skorohodSign hW_meas hW_cont hτ_meas m
  have hm_dur : Measurable (fun ω m ↦ skorohodDuration n W τ m ω) :=
    measurable_pi_iff.mpr fun m ↦ measurable_skorohodDuration n hW_meas hW_cont hτ_meas m
  have hpair :=
    map_skorohodSign_prod_skorohodDuration hn hW hW_meas hW_cont hτ_meas hτ_indep hτ_law hWτ_indep
  refine ⟨?_, ?_⟩
  · change P.map (Prod.fst ∘ fun ω ↦
        (fun m ↦ skorohodSign W τ m ω, fun m ↦ skorohodDuration n W τ m ω)) = _
    rw [← Measure.map_map measurable_fst (hm_sig.prodMk hm_dur), hpair, ← Measure.fst,
      Measure.fst_prod]
  · change P.map (Prod.snd ∘ fun ω ↦
        (fun m ↦ skorohodSign W τ m ω, fun m ↦ skorohodDuration n W τ m ω)) = _
    rw [← Measure.map_map measurable_snd (hm_sig.prodMk hm_dur), hpair, ← Measure.snd,
      Measure.snd_prod]

/-- The Skorohod direction sequence `skorohodSign W τ` is mutually independent under `P`. -/
theorem iIndepFun_skorohodSign {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (hn : 0 < n) {W : ℝ≥0 → Ω → ℝ} {τ : ℕ → Ω → ℝ≥0}
    (hW : IsBrownianReal W P) (hW_meas : ∀ t, Measurable (W t))
    (hW_cont : ∀ ω, Continuous (W · ω))
    (hτ_meas : ∀ m, Measurable (τ m)) (hτ_indep : iIndepFun τ P)
    (hτ_law : ∀ m, HasLaw (fun ω ↦ (τ m ω : ℝ)) (expMeasure (2 * (n : ℝ) ^ 2)) P)
    (hWτ_indep : IndepFun (fun ω t ↦ W t ω) (fun ω m ↦ τ m ω) P) :
    iIndepFun (skorohodSign W τ) P := by
  have : IsProbabilityMeasure P := hτ_indep.isProbabilityMeasure
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  have hm_sig (m : ℕ) : Measurable (skorohodSign W τ m) :=
    measurable_skorohodSign hW_meas hW_cont hτ_meas m
  have hmap_sig : P.map (fun ω m ↦ skorohodSign W τ m ω) =
      Measure.infinitePi (fun _ : ℕ ↦ fairBoolMeasure) := by
    rw [(map_skorohodSign_and_duration_eq hn hW hW_meas hW_cont hτ_meas hτ_indep hτ_law
      hWτ_indep).1, fairBoolSeqMeasure_def]
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm_sig, hmap_sig]
  refine congrArg Measure.infinitePi (funext fun m ↦ ?_)
  symm
  change P.map ((fun f : ℕ → Bool ↦ f m) ∘ fun ω j ↦ skorohodSign W τ j ω) = _
  rw [← Measure.map_map (measurable_pi_apply m) (measurable_pi_iff.mpr hm_sig), hmap_sig,
    Measure.infinitePi_map_eval]

/-- Each Skorohod sign `skorohodSign W τ m` has law `fairBoolMeasure`. -/
theorem hasLaw_skorohodSign {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (hn : 0 < n) {W : ℝ≥0 → Ω → ℝ} {τ : ℕ → Ω → ℝ≥0}
    (hW : IsBrownianReal W P) (hW_meas : ∀ t, Measurable (W t))
    (hW_cont : ∀ ω, Continuous (W · ω))
    (hτ_meas : ∀ m, Measurable (τ m)) (hτ_indep : iIndepFun τ P)
    (hτ_law : ∀ m, HasLaw (fun ω ↦ (τ m ω : ℝ)) (expMeasure (2 * (n : ℝ) ^ 2)) P)
    (hWτ_indep : IndepFun (fun ω t ↦ W t ω) (fun ω m ↦ τ m ω) P) (m : ℕ) :
    HasLaw (skorohodSign W τ m) fairBoolMeasure P := by
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  have hm_sig (j : ℕ) : Measurable (skorohodSign W τ j) :=
    measurable_skorohodSign hW_meas hW_cont hτ_meas j
  refine ⟨(hm_sig m).aemeasurable, ?_⟩
  change P.map ((fun f : ℕ → Bool ↦ f m) ∘ fun ω j ↦ skorohodSign W τ j ω) = _
  rw [← Measure.map_map (measurable_pi_apply m) (measurable_pi_iff.mpr hm_sig),
    (map_skorohodSign_and_duration_eq hn hW hW_meas hW_cont hτ_meas hτ_indep hτ_law hWτ_indep).1,
    fairBoolSeqMeasure_def, Measure.infinitePi_map_eval]

/-- The Skorohod holding-time sequence `skorohodDuration n W τ` is mutually independent
under `P`. -/
theorem iIndepFun_skorohodDuration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (hn : 0 < n) {W : ℝ≥0 → Ω → ℝ} {τ : ℕ → Ω → ℝ≥0}
    (hW : IsBrownianReal W P) (hW_meas : ∀ t, Measurable (W t))
    (hW_cont : ∀ ω, Continuous (W · ω))
    (hτ_meas : ∀ m, Measurable (τ m)) (hτ_indep : iIndepFun τ P)
    (hτ_law : ∀ m, HasLaw (fun ω ↦ (τ m ω : ℝ)) (expMeasure (2 * (n : ℝ) ^ 2)) P)
    (hWτ_indep : IndepFun (fun ω t ↦ W t ω) (fun ω m ↦ τ m ω) P) :
    iIndepFun (skorohodDuration n W τ) P := by
  have : IsProbabilityMeasure P := hτ_indep.isProbabilityMeasure
  have h2n2_pos : (0 : ℝ) < 2 * (n : ℝ) ^ 2 := by positivity
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure (2 * (n : ℝ) ^ 2)) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure h2n2_pos
  have hm_dur (m : ℕ) : Measurable (skorohodDuration n W τ m) :=
    measurable_skorohodDuration n hW_meas hW_cont hτ_meas m
  have hmap_dur :=
    (map_skorohodSign_and_duration_eq hn hW hW_meas hW_cont hτ_meas hτ_indep hτ_law hWτ_indep).2
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm_dur, hmap_dur]
  refine congrArg Measure.infinitePi (funext fun m ↦ ?_)
  symm
  change P.map ((fun f : ℕ → ℝ≥0 ↦ f m) ∘ fun ω j ↦ skorohodDuration n W τ j ω) = _
  rw [← Measure.map_map (measurable_pi_apply m) (measurable_pi_iff.mpr hm_dur), hmap_dur,
    Measure.infinitePi_map_eval]

/-- Each Skorohod holding time `skorohodDuration n W τ m` has exponential law `Exp(2 n^2)`. -/
theorem hasLaw_skorohodDuration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (hn : 0 < n) {W : ℝ≥0 → Ω → ℝ} {τ : ℕ → Ω → ℝ≥0}
    (hW : IsBrownianReal W P) (hW_meas : ∀ t, Measurable (W t))
    (hW_cont : ∀ ω, Continuous (W · ω))
    (hτ_meas : ∀ m, Measurable (τ m)) (hτ_indep : iIndepFun τ P)
    (hτ_law : ∀ m, HasLaw (fun ω ↦ (τ m ω : ℝ)) (expMeasure (2 * (n : ℝ) ^ 2)) P)
    (hWτ_indep : IndepFun (fun ω t ↦ W t ω) (fun ω m ↦ τ m ω) P) (m : ℕ) :
    HasLaw (fun ω ↦ (skorohodDuration n W τ m ω : ℝ)) (expMeasure (2 * (n : ℝ) ^ 2)) P := by
  have h2n2_pos : (0 : ℝ) < 2 * (n : ℝ) ^ 2 := by positivity
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure (2 * (n : ℝ) ^ 2)) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure h2n2_pos
  have hm_dur (j : ℕ) : Measurable (skorohodDuration n W τ j) :=
    measurable_skorohodDuration n hW_meas hW_cont hτ_meas j
  have hmap_nn : P.map (skorohodDuration n W τ m) =
      TauCeti.Probability.nnrealExpMeasure (2 * (n : ℝ) ^ 2) := by
    change P.map ((fun f : ℕ → ℝ≥0 ↦ f m) ∘ fun ω j ↦ skorohodDuration n W τ j ω) = _
    rw [← Measure.map_map (measurable_pi_apply m) (measurable_pi_iff.mpr hm_dur),
      (map_skorohodSign_and_duration_eq hn hW hW_meas hW_cont hτ_meas hτ_indep hτ_law hWτ_indep).2,
      Measure.infinitePi_map_eval]
  refine ⟨(measurable_coe_nnreal_real.comp (hm_dur m)).aemeasurable, ?_⟩
  change P.map (((↑) : ℝ≥0 → ℝ) ∘ skorohodDuration n W τ m) = expMeasure (2 * (n : ℝ) ^ 2)
  rw [← Measure.map_map measurable_coe_nnreal_real (hm_dur m), hmap_nn,
    TauCeti.Probability.nnrealExpMeasure_def,
    Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
  have hae : (NNReal.toReal ∘ Real.toNNReal) =ᵐ[expMeasure (2 * (n : ℝ) ^ 2)] id := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure (2 * (n : ℝ) ^ 2)] with x hx
    exact Real.coe_toNNReal x hx.le
  rw [Measure.map_congr hae, Measure.map_id]

/-- The direction sequence `skorohodSign W τ` and holding-time sequence
`skorohodDuration n W τ` are independent as sequences under `P`. -/
theorem indepFun_skorohodSign_skorohodDuration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) {W : ℝ≥0 → Ω → ℝ} {τ : ℕ → Ω → ℝ≥0}
    (hW : IsBrownianReal W P) (hW_meas : ∀ t, Measurable (W t))
    (hW_cont : ∀ ω, Continuous (W · ω))
    (hτ_meas : ∀ m, Measurable (τ m)) (hτ_indep : iIndepFun τ P)
    (hτ_law : ∀ m, HasLaw (fun ω ↦ (τ m ω : ℝ)) (expMeasure (2 * (n : ℝ) ^ 2)) P)
    (hWτ_indep : IndepFun (fun ω t ↦ W t ω) (fun ω m ↦ τ m ω) P) :
    IndepFun (fun ω m ↦ skorohodSign W τ m ω)
      (fun ω m ↦ skorohodDuration n W τ m ω) P := by
  have : IsProbabilityMeasure P := hτ_indep.isProbabilityMeasure
  have hm_sig : Measurable (fun ω m ↦ skorohodSign W τ m ω) :=
    measurable_pi_iff.mpr fun m ↦ measurable_skorohodSign hW_meas hW_cont hτ_meas m
  have hm_dur : Measurable (fun ω m ↦ skorohodDuration n W τ m ω) :=
    measurable_pi_iff.mpr fun m ↦ measurable_skorohodDuration n hW_meas hW_cont hτ_meas m
  have hm_laws :=
    map_skorohodSign_and_duration_eq hn hW hW_meas hW_cont hτ_meas hτ_indep hτ_law hWτ_indep
  rw [indepFun_iff_map_prod_eq_prod_map_map hm_sig.aemeasurable hm_dur.aemeasurable,
    map_skorohodSign_prod_skorohodDuration hn hW hW_meas hW_cont hτ_meas hτ_indep hτ_law hWτ_indep,
    hm_laws.1, hm_laws.2]

/-- `skorohodTransport n W τ` has the canonical uniform transport law on `ℝ≥0` for every
`n : ℕ` (including `n = 0`). -/
theorem hasUniformTransportLawOnHalfLine_skorohodTransport {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {W : ℝ≥0 → Ω → ℝ} {τ : ℕ → Ω → ℝ≥0}
    (hW : IsBrownianReal W P) (hW_meas : ∀ t, Measurable (W t))
    (hW_cont : ∀ ω, Continuous (W · ω))
    (hτ_meas : ∀ m, Measurable (τ m)) (hτ_indep : iIndepFun τ P)
    (hτ_law : 0 < n → ∀ m, HasLaw (fun ω ↦ (τ m ω : ℝ)) (expMeasure (2 * (n : ℝ) ^ 2)) P)
    (hWτ_indep : IndepFun (fun ω t ↦ W t ω) (fun ω m ↦ τ m ω) P) :
    HasUniformTransportLawOnHalfLine P n (skorohodTransport n W τ) := by
  have : IsProbabilityMeasure P := hτ_indep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : skorohodTransport 0 W τ = fun _ _ ↦ 0 := by
      ext t ω; exact skorohodTransport_zero_speed W τ t ω
    rw [hzero]
    exact hasUniformTransportLawOnHalfLine_zero
  · have hpiece : skorohodTransport n W τ = fun (t : ℝ≥0) ω ↦
        piecewiseTransport n (skorohodSign W τ) (skorohodDuration n W τ) (t : ℝ) ω := by
      ext t ω; rw [skorohodTransport_apply, ite_eq_right hn.ne']
    rw [hpiece]
    exact hasUniformTransportLawOnHalfLine_piecewiseTransport
      (measurable_skorohodSign hW_meas hW_cont hτ_meas)
      (iIndepFun_skorohodSign hn hW hW_meas hW_cont hτ_meas hτ_indep (hτ_law hn) hWτ_indep)
      (hasLaw_skorohodSign hn hW hW_meas hW_cont hτ_meas hτ_indep (hτ_law hn) hWτ_indep)
      (measurable_skorohodDuration n hW_meas hW_cont hτ_meas)
      (iIndepFun_skorohodDuration hn hW hW_meas hW_cont hτ_meas hτ_indep (hτ_law hn) hWτ_indep)
      (fun hn' ↦ hasLaw_skorohodDuration hn' hW hW_meas hW_cont hτ_meas hτ_indep (hτ_law hn')
        hWτ_indep)
      (indepFun_skorohodSign_skorohodDuration hn hW hW_meas hW_cont hτ_meas hτ_indep (hτ_law hn)
        hWτ_indep)

/-- `skorohodTransport n W τ` has the canonical uniform transport law on `[0, 1]` for every
`n : ℕ` (including `n = 0`). -/
theorem hasUniformTransportLaw_skorohodTransport {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {W : ℝ≥0 → Ω → ℝ} {τ : ℕ → Ω → ℝ≥0}
    (hW : IsBrownianReal W P) (hW_meas : ∀ t, Measurable (W t))
    (hW_cont : ∀ ω, Continuous (W · ω))
    (hτ_meas : ∀ m, Measurable (τ m)) (hτ_indep : iIndepFun τ P)
    (hτ_law : 0 < n → ∀ m, HasLaw (fun ω ↦ (τ m ω : ℝ)) (expMeasure (2 * (n : ℝ) ^ 2)) P)
    (hWτ_indep : IndepFun (fun ω t ↦ W t ω) (fun ω m ↦ τ m ω) P) :
    HasUniformTransportLaw P n (skorohodTransport n W τ) :=
  (hasUniformTransportLawOnHalfLine_skorohodTransport
    hW hW_meas hW_cont hτ_meas hτ_indep hτ_law hWτ_indep).hasUniformTransportLaw

/-- Zero-mean property (`(H2)`): `𝔼[skorohodTransport n W τ t] = 0` for all `t ≤ 1`. -/
theorem integral_skorohodTransport_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {W : ℝ≥0 → Ω → ℝ} {τ : ℕ → Ω → ℝ≥0}
    (hW : IsBrownianReal W P) (hW_meas : ∀ t, Measurable (W t))
    (hW_cont : ∀ ω, Continuous (W · ω))
    (hτ_meas : ∀ m, Measurable (τ m)) (hτ_indep : iIndepFun τ P)
    (hτ_law : 0 < n → ∀ m, HasLaw (fun ω ↦ (τ m ω : ℝ)) (expMeasure (2 * (n : ℝ) ^ 2)) P)
    (hWτ_indep : IndepFun (fun ω t ↦ W t ω) (fun ω m ↦ τ m ω) P)
    {t : ℝ≥0} (ht : t ≤ 1) :
    P[skorohodTransport n W τ t] = 0 :=
  (hasUniformTransportLaw_skorohodTransport
    hW hW_meas hW_cont hτ_meas hτ_indep hτ_law hWτ_indep).integral_eq_zero ht

private lemma renewalCountNat_congr {Ω₁ Ω₂ : Type*}
    {E₁ : ℕ → Ω₁ → ℝ≥0} {E₂ : ℕ → Ω₂ → ℝ≥0} {ω₁ : Ω₁} {ω₂ : Ω₂}
    (hE : ∀ m, E₁ m ω₁ = E₂ m ω₂) (t : ℝ≥0) :
    TauCeti.Probability.renewalCountNat E₁ t ω₁ =
      TauCeti.Probability.renewalCountNat E₂ t ω₂ := by
  have harr (m : ℕ) :
      TauCeti.Probability.arrival E₁ m ω₁ = TauCeti.Probability.arrival E₂ m ω₂ := by
    simp only [TauCeti.Probability.arrival_def]
    exact Finset.sum_congr rfl fun i _ ↦ hE i
  have hrc : TauCeti.Probability.renewalCount E₁ t ω₁ =
      TauCeti.Probability.renewalCount E₂ t ω₂ := by
    simp only [TauCeti.Probability.renewalCount_def, harr]
  rw [TauCeti.Probability.renewalCountNat_def, TauCeti.Probability.renewalCountNat_def,
    hrc, show (fun n ↦ TauCeti.Probability.arrival E₁ n ω₁) =
      (fun n ↦ TauCeti.Probability.arrival E₂ n ω₂) from funext harr]

private lemma piecewiseTransport_congr {Ω₁ Ω₂ : Type*} (n : ℕ)
    {b₁ : ℕ → Ω₁ → Bool} {b₂ : ℕ → Ω₂ → Bool}
    {E₁ : ℕ → Ω₁ → ℝ≥0} {E₂ : ℕ → Ω₂ → ℝ≥0} {ω₁ : Ω₁} {ω₂ : Ω₂}
    (hb : ∀ m, b₁ m ω₁ = b₂ m ω₂) (hE : ∀ m, E₁ m ω₁ = E₂ m ω₂) (t : ℝ) :
    piecewiseTransport n b₁ E₁ t ω₁ = piecewiseTransport n b₂ E₂ t ω₂ := by
  simp only [piecewiseTransport_apply]
  congr 1
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [renewalCountNat_congr hE r.toNNReal, hb]

private lemma identDistrib_brownian {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {W₁ : ℝ≥0 → Ω₁ → ℝ} {W₂ : ℝ≥0 → Ω₂ → ℝ}
    (hW₁ : IsBrownianReal W₁ P₁) (hW₁_meas : ∀ t, Measurable (W₁ t))
    (hW₂ : IsBrownianReal W₂ P₂) (hW₂_meas : ∀ t, Measurable (W₂ t)) :
    IdentDistrib (fun ω t ↦ W₁ t ω) (fun ω' t ↦ W₂ t ω') P₁ P₂ := by
  have hm₁ : AEMeasurable (fun ω (t : ℝ≥0) ↦ W₁ t ω) P₁ :=
    (measurable_pi_iff.mpr hW₁_meas).aemeasurable
  have hm₂ : AEMeasurable (fun ω' (t : ℝ≥0) ↦ W₂ t ω') P₂ :=
    (measurable_pi_iff.mpr hW₂_meas).aemeasurable
  have h1 := isProjectiveLimit_map hm₁
  have h2 := isProjectiveLimit_map hm₂
  have heq : ∀ J : Finset ℝ≥0,
      P₁.map (fun ω ↦ J.restrict (W₁ · ω)) = P₂.map (fun ω' ↦ J.restrict (W₂ · ω')) :=
    fun J ↦ ((hW₁.hasLaw J).identDistrib (hW₂.hasLaw J)).map_eq
  simp_rw [heq] at h1
  exact ⟨hm₁, hm₂, h1.unique h2⟩

private lemma skorohodTransport_eq_comp {Ω' : Type*} (n : ℕ) (hn : n ≠ 0)
    (W' : ℝ≥0 → Ω' → ℝ) (τ' : ℕ → Ω' → ℝ≥0)
    (hW'_cont : ∀ ω, Continuous (W' · ω)) :
    (fun ω (t : ℝ≥0) ↦ (W' t ω, skorohodTransport n W' τ' t ω)) =
      (fun (p : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0)) (t : ℝ≥0) ↦
        (p.1 t, skorohodTransport n (fun u q ↦ evalCont q.1 u) (fun m q ↦ q.2 m) t p)) ∘
        fun ω ↦ (fun t ↦ W' t ω, fun m ↦ τ' m ω) := by
  let W₀ : ℝ≥0 → (ℝ≥0 → ℝ) × (ℕ → ℝ≥0) → ℝ := fun u q ↦ evalCont q.1 u
  let τ₀ : ℕ → (ℝ≥0 → ℝ) × (ℕ → ℝ≥0) → ℝ≥0 := fun m q ↦ q.2 m
  ext ω t
  · rfl
  · have harr_eq (m : ℕ) :
        TauCeti.Probability.arrival τ₀ m (fun u ↦ W' u ω, fun j ↦ τ' j ω) =
          TauCeti.Probability.arrival τ' m ω := by
      simp only [TauCeti.Probability.arrival_def, τ₀]
    have hinc_eq (m : ℕ) :
        skorohodIncrement W₀ τ₀ m (fun u ↦ W' u ω, fun j ↦ τ' j ω) =
          skorohodIncrement W' τ' m ω := by
      simp only [skorohodIncrement_apply, skorohodArrival_apply, harr_eq, W₀,
        evalCont_eq_of_continuous (hW'_cont ω)]
    have hsig_eq (m : ℕ) :
        skorohodSign W₀ τ₀ m (fun u ↦ W' u ω, fun j ↦ τ' j ω) =
          skorohodSign W' τ' m ω := by
      simp only [skorohodSign_apply, hinc_eq m]
    have hdur_eq (m : ℕ) :
        skorohodDuration n W₀ τ₀ m (fun u ↦ W' u ω, fun j ↦ τ' j ω) =
          skorohodDuration n W' τ' m ω := by
      simp only [skorohodDuration_apply, hinc_eq m]
    simp only [Function.comp_apply, skorohodTransport_apply, ite_eq_right hn]
    exact (piecewiseTransport_congr n hsig_eq hdur_eq (t : ℝ)).symm

/-- Law invariance `(H1)` for the joint pair `(W, skorohodTransport n W τ)`: any two
independent `(Wᵢ, τᵢ)` realizations on probability spaces `(Ω₁, P₁)` and `(Ω₂, P₂)` induce
identically distributed joint pairs `(W₁, X_n^{(1)})` and `(W₂, X_n^{(2)})`. -/
theorem identDistrib_pair_skorohodTransport
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {n : ℕ}
    {W₁ : ℝ≥0 → Ω₁ → ℝ} {W₂ : ℝ≥0 → Ω₂ → ℝ}
    {τ₁ : ℕ → Ω₁ → ℝ≥0} {τ₂ : ℕ → Ω₂ → ℝ≥0}
    (hW₁ : IsBrownianReal W₁ P₁) (hW₁_meas : ∀ t, Measurable (W₁ t))
    (hW₁_cont : ∀ ω, Continuous (W₁ · ω)) (hτ₁_indep : iIndepFun τ₁ P₁)
    (hτ₁_law : 0 < n → ∀ m, HasLaw (fun ω ↦ (τ₁ m ω : ℝ)) (expMeasure (2 * (n : ℝ) ^ 2)) P₁)
    (hW₁τ₁_indep : IndepFun (fun ω t ↦ W₁ t ω) (fun ω m ↦ τ₁ m ω) P₁)
    (hW₂ : IsBrownianReal W₂ P₂) (hW₂_meas : ∀ t, Measurable (W₂ t))
    (hW₂_cont : ∀ ω, Continuous (W₂ · ω)) (hτ₂_indep : iIndepFun τ₂ P₂)
    (hτ₂_law : 0 < n → ∀ m, HasLaw (fun ω ↦ (τ₂ m ω : ℝ)) (expMeasure (2 * (n : ℝ) ^ 2)) P₂)
    (hW₂τ₂_indep : IndepFun (fun ω t ↦ W₂ t ω) (fun ω m ↦ τ₂ m ω) P₂) :
    IdentDistrib (fun ω (t : ℝ≥0) ↦ (W₁ t ω, skorohodTransport n W₁ τ₁ t ω))
      (fun ω (t : ℝ≥0) ↦ (W₂ t ω, skorohodTransport n W₂ τ₂ t ω)) P₁ P₂ := by
  have : IsProbabilityMeasure P₁ := hτ₁_indep.isProbabilityMeasure
  have : IsProbabilityMeasure P₂ := hτ₂_indep.isProbabilityMeasure
  have hW_id := identDistrib_brownian hW₁ hW₁_meas hW₂ hW₂_meas
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let Φ₀ : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ × ℝ) := fun f t ↦ (f t, 0)
    have hΦ₀ : Measurable Φ₀ :=
      measurable_pi_iff.mpr fun t ↦ (measurable_pi_apply t).prodMk measurable_const
    have h1 : (fun ω (t : ℝ≥0) ↦ (W₁ t ω, skorohodTransport 0 W₁ τ₁ t ω)) =
        Φ₀ ∘ fun ω t ↦ W₁ t ω := by
      ext ω t <;> simp [Φ₀]
    have h2 : (fun ω (t : ℝ≥0) ↦ (W₂ t ω, skorohodTransport 0 W₂ τ₂ t ω)) =
        Φ₀ ∘ fun ω t ↦ W₂ t ω := by
      ext ω t <;> simp [Φ₀]
    rw [h1, h2]
    exact hW_id.comp hΦ₀
  · have hτ_id : IdentDistrib (fun ω m ↦ τ₁ m ω) (fun ω' m ↦ τ₂ m ω') P₁ P₂ :=
      IdentDistrib.pi (fun m ↦ (hτ₁_law hn m).identDistrib_nnreal (hτ₂_law hn m))
        hτ₁_indep hτ₂_indep
    have hpair_id := hW_id.prodMk hτ_id hW₁τ₁_indep hW₂τ₂_indep
    let W₀ : ℝ≥0 → (ℝ≥0 → ℝ) × (ℕ → ℝ≥0) → ℝ := fun t p ↦ evalCont p.1 t
    let τ₀ : ℕ → (ℝ≥0 → ℝ) × (ℕ → ℝ≥0) → ℝ≥0 := fun m p ↦ p.2 m
    let Ψ : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0) → (ℝ≥0 → ℝ × ℝ) :=
      fun p t ↦ (p.1 t, skorohodTransport n W₀ τ₀ t p)
    have hinc₀_meas (m : ℕ) : Measurable (skorohodIncrement W₀ τ₀ m) := by
      let arr : ℕ → (ℝ≥0 → ℝ) × (ℕ → ℝ≥0) → ℝ≥0 := TauCeti.Probability.arrival τ₀
      have harr_meas (k : ℕ) : Measurable (arr k) :=
        TauCeti.Probability.measurable_arrival
          (fun j ↦ (measurable_pi_apply j).comp measurable_snd) k
      have heq : skorohodIncrement W₀ τ₀ m = fun p ↦
          evalCont p.1 (arr (m + 1) p) - evalCont p.1 (arr m p) := rfl
      rw [heq]
      exact (measurable_evalCont.comp (measurable_fst.prodMk (harr_meas (m + 1)))).sub
        (measurable_evalCont.comp (measurable_fst.prodMk (harr_meas m)))
    have hsig₀_meas (m : ℕ) : Measurable (skorohodSign W₀ τ₀ m) := by
      have heq : skorohodSign W₀ τ₀ m =
          fun p ↦ if skorohodIncrement W₀ τ₀ m p < 0 then true else false := by
        ext p; simp [skorohodSign_apply]
      rw [heq]
      exact Measurable.ite (measurableSet_lt (hinc₀_meas m) measurable_const)
        measurable_const measurable_const
    have hdur₀_meas (m : ℕ) : Measurable (skorohodDuration n W₀ τ₀ m) := by
      simp_rw [funext (skorohodDuration_apply n W₀ τ₀ m)]
      exact measurable_real_toNNReal.comp
        ((continuous_abs.measurable.comp (hinc₀_meas m)).div_const (n : ℝ))
    have hΨ_meas : Measurable Ψ := by
      refine measurable_pi_iff.mpr fun t ↦
        ((measurable_pi_apply t).comp measurable_fst).prodMk ?_
      simp_rw [funext (fun p ↦ ite_eq_right hn.ne' ▸ skorohodTransport_apply n W₀ τ₀ t p)]
      exact measurable_piecewiseTransport n hsig₀_meas hdur₀_meas (t : ℝ)
    rw [skorohodTransport_eq_comp n hn.ne' W₁ τ₁ hW₁_cont,
      skorohodTransport_eq_comp n hn.ne' W₂ τ₂ hW₂_cont]
    exact hpair_id.comp hΨ_meas

end Papers.arxiv_2610_23347
