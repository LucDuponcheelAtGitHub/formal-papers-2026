module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junghoon Seo, "Sharp Stationary Gaussian
   Approximation for Constant-Stepsize SGD", arXiv:2609.39144 (v2),
   https://arxiv.org/abs/2609.39144v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.MaximalCoupling
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Papers.arxiv_2609_39144.Setup
public import TauCeti.Probability.Kernel.Composition.Power

import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.RadonNikodym
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.Probability.Kernel.IonescuTulcea.Traj
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Geometric Coalescent Coupling from Uniform Ergodicity (`arxiv-2609.39144`)

Formalization of Lemma `lem:uniform-coupling` (`\eqref{eq:derived-coupling}`) from Junghoon Seo,
*Sharp Stationary Gaussian Approximation for Constant-Stepsize SGD* (`arXiv:2609.39144v2`,
Appendix C, `app:poisson`, `main.tex` L612--659):

## Main declarations

- `couplingBlockLength`, `couplingConst`, `couplingRate`: block length `r ≥ 1` and geometric decay
  constants `C_cpl = 2`, `ρ_cpl = 2 ^ (-(r : ℝ)⁻¹)` depending only on `C_Z` and `ρ`.
- `maxStepKernel`: measurable Dobrushin maximal coupling kernel of `K z` and `K z'` constructed
  via `ProbabilityTheory.Kernel.rnDerivAux`.
- `bridgeKernel`, `coupledBridgeKernel`: measurable `r`-step Markov bridge kernel constructed via
  standard Borel disintegration (`ProbabilityTheory.Kernel.condKernel`), coupled synchronously on
  the diagonal.
- `blockStepKernel`, `blockChainKernel`, `blockSeqKernel`, `coalescentCouplingKernel`:
  block-Markov path-coupling kernel on `Z × Z → (ℕ → Z) × (ℕ → Z)` with exact
  `P.markovChainKernel` marginals, synchronous invariance after meeting at block boundaries, and
  geometric tail bound `\eqref{eq:derived-coupling}`.
- `coalescenceTime`, `exists_coalescentCoupling`: path coalescence time (`main.tex` L616) and
  existential packaging matching `lem:uniform-coupling`.

## Source correspondence

- Appendix C (`app:poisson`, `main.tex` L612--659): `lem:uniform-coupling` (`L613`) and
  `\eqref{eq:derived-coupling}` (`L624`), with coalescence time `L616`.

## Formalization Notes

None. All proofs use only standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_39144

/-! ### 1. Block Length, Coupling Constants, and `r`-Step Total Variation Contraction -/

section BlockParameters

private lemma exists_blockLength (C_Z ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ r : ℕ, 1 ≤ r ∧ 2 * C_Z * ρ ^ r ≤ 1 / 2 := by
  have ht : Tendsto (fun n : ℕ ↦ 2 * C_Z * ρ ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul (2 * C_Z)
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  exact ⟨max 1 N, le_max_left 1 N, hN (max 1 N) (le_max_right 1 N)⟩

/-- Block length `r ≥ 1` chosen from `(C_Z, ρ)` alone so that `2 * C_Z * ρ ^ r ≤ 1 / 2` whenever
`ρ ∈ (0, 1)`. -/
def couplingBlockLength (C_Z ρ : ℝ) : ℕ := by
  classical
  exact if h : 0 < ρ ∧ ρ < 1 then Nat.find (exists_blockLength C_Z ρ h.1 h.2) else 1

/-- Positivity lower bound `1 ≤ couplingBlockLength C_Z ρ`. -/
theorem one_le_couplingBlockLength (C_Z ρ : ℝ) : 1 ≤ couplingBlockLength C_Z ρ := by
  classical
  unfold couplingBlockLength
  split_ifs with h <;> [exact (Nat.find_spec (exists_blockLength C_Z ρ h.1 h.2)).1; exact le_rfl]

/-- Strict positivity `0 < couplingBlockLength C_Z ρ`. -/
theorem couplingBlockLength_pos (C_Z ρ : ℝ) : 0 < couplingBlockLength C_Z ρ :=
  lt_of_lt_of_le Nat.zero_lt_one (one_le_couplingBlockLength C_Z ρ)

/-- Defining contraction inequality `2 * C_Z * ρ ^ r ≤ 1 / 2` for `r = couplingBlockLength C_Z ρ`.
-/
theorem two_mul_pow_couplingBlockLength_le (C_Z : ℝ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    2 * C_Z * ρ ^ couplingBlockLength C_Z ρ ≤ 1 / 2 := by
  classical
  unfold couplingBlockLength
  split_ifs with h
  · exact (Nat.find_spec (exists_blockLength C_Z ρ hρ0 hρ1)).2
  · exact absurd ⟨hρ0, hρ1⟩ h

/-- Pre-factor `C_cpl = 2` in the uniform coalescent coupling bound. -/
def couplingConst : ℝ := 2

/-- Unfolding formula for `couplingConst`. -/
theorem couplingConst_def : couplingConst = 2 := by unfold couplingConst; rfl

/-- Geometric decay rate `ρ_cpl = 2 ^ (-(r : ℝ)⁻¹)` depending only on `C_Z` and `ρ`. -/
def couplingRate (C_Z ρ : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(couplingBlockLength C_Z ρ : ℝ)⁻¹)

/-- Unfolding formula for `couplingRate`. -/
theorem couplingRate_def (C_Z ρ : ℝ) :
    couplingRate C_Z ρ = (2 : ℝ) ^ (-(couplingBlockLength C_Z ρ : ℝ)⁻¹) := by
  unfold couplingRate; rfl

/-- The geometric decay rate `couplingRate C_Z ρ` lies strictly in `(0, 1)`. -/
theorem couplingRate_mem_Ioo (C_Z ρ : ℝ) : couplingRate C_Z ρ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hr : (0 : ℝ) < (couplingBlockLength C_Z ρ : ℝ) := by
    exact_mod_cast couplingBlockLength_pos C_Z ρ
  rw [couplingRate_def]
  exact ⟨Real.rpow_pos_of_pos zero_lt_two _,
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (inv_pos.mpr hr))⟩

/-- Conversion from block-step decay `(2⁻¹) ^ (k / r)` to `C_cpl * ρ_cpl ^ k`. -/
theorem half_pow_div_couplingBlockLength_le (C_Z ρ : ℝ) (k : ℕ) :
    (2⁻¹ : ℝ) ^ (k / couplingBlockLength C_Z ρ) ≤
      couplingConst * couplingRate C_Z ρ ^ k := by
  have hr0 : 0 < couplingBlockLength C_Z ρ := couplingBlockLength_pos C_Z ρ
  have hrR : (0 : ℝ) < (couplingBlockLength C_Z ρ : ℝ) := by exact_mod_cast hr0
  have hdiv : k < (k / couplingBlockLength C_Z ρ + 1) * couplingBlockLength C_Z ρ := by
    have := Nat.mod_lt k hr0; have := Nat.div_add_mod k (couplingBlockLength C_Z ρ); nlinarith
  have hk_le : (k : ℝ) / (couplingBlockLength C_Z ρ : ℝ) ≤
      (k / couplingBlockLength C_Z ρ : ℕ) + 1 := by
    rw [div_le_iff₀ hrR]
    have hdivR : (k : ℝ) ≤
        ((k / couplingBlockLength C_Z ρ + 1) * couplingBlockLength C_Z ρ : ℕ) := by
      exact_mod_cast hdiv.le
    push_cast at hdivR; linarith
  have hexp : -((k / couplingBlockLength C_Z ρ : ℕ) : ℝ) ≤
      1 - (k : ℝ) * (couplingBlockLength C_Z ρ : ℝ)⁻¹ := by
    rw [div_eq_mul_inv] at hk_le; linarith
  have hlhs : (2⁻¹ : ℝ) ^ (k / couplingBlockLength C_Z ρ) =
      (2 : ℝ) ^ (-((k / couplingBlockLength C_Z ρ : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
  have hrhs : (2 : ℝ) ^ (1 - (k : ℝ) * (couplingBlockLength C_Z ρ : ℝ)⁻¹) =
      couplingConst * couplingRate C_Z ρ ^ k := by
    rw [sub_eq_add_neg, Real.rpow_add zero_lt_two, Real.rpow_one, couplingConst_def,
      couplingRate_def, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    ring_nf
  linarith [Real.rpow_le_rpow_of_exponent_le one_le_two hexp]

/-- Pairwise `r`-step total variation bound `tvDist ((P ^ r) z) ((P ^ r) z') ≤ 1` under
`MarkovNoiseAssumptions`. -/
theorem tvDist_pow_couplingBlockLength_le {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (z z' : Z) :
    tvDist ((P ^ couplingBlockLength C_Z ρ) z) ((P ^ couplingBlockLength C_Z ρ) z') ≤ 1 := by
  set r := couplingBlockLength C_Z ρ
  have h1 := hnoise.hTV r z; have h2 := hnoise.hTV r z'
  have hr := two_mul_pow_couplingBlockLength_le C_Z hnoise.hρ.1 hnoise.hρ.2
  have htri := tvDist_triangle ((P ^ r) z) π ((P ^ r) z')
  rw [tvDist_comm π ((P ^ r) z')] at htri; linarith

/-- Extended total variation bound `etvDist ((P ^ r) z) ((P ^ r) z') ≤ 1`. -/
theorem etvDist_pow_couplingBlockLength_le_one {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (z z' : Z) :
    etvDist ((P ^ couplingBlockLength C_Z ρ) z) ((P ^ couplingBlockLength C_Z ρ) z') ≤ 1 := by
  rw [← ofReal_tvDist]
  exact ENNReal.ofReal_le_one.mpr (tvDist_pow_couplingBlockLength_le hnoise z z')

end BlockParameters

/-! ### 2. Measurable Maximal Coupling Kernel via `Kernel.rnDerivAux` -/

section MaxStepKernel

variable {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]

private def stepPairLeft (K : Kernel Z Z) : Kernel (Z × Z) Z :=
  K.comap (Prod.fst : Z × Z → Z) measurable_fst

private def stepPairRight (K : Kernel Z Z) : Kernel (Z × Z) Z :=
  K.comap (Prod.snd : Z × Z → Z) measurable_snd

private instance instIsMarkovKernel_stepPairLeft (K : Kernel Z Z) [IsMarkovKernel K] :
    IsMarkovKernel (stepPairLeft K) := by unfold stepPairLeft; infer_instance

private instance instIsMarkovKernel_stepPairRight (K : Kernel Z Z) [IsMarkovKernel K] :
    IsMarkovKernel (stepPairRight K) := by unfold stepPairRight; infer_instance

private abbrev stepPairSum (K : Kernel Z Z) : Kernel (Z × Z) Z :=
  stepPairLeft K + stepPairRight K

private def stepDensityLeft (K : Kernel Z Z) (p : Z × Z) (x : Z) : ℝ≥0 :=
  Real.toNNReal (Kernel.rnDerivAux (stepPairLeft K) (stepPairSum K) p x)

private def stepDensityRight (K : Kernel Z Z) (p : Z × Z) (x : Z) : ℝ≥0 :=
  Real.toNNReal (1 - Kernel.rnDerivAux (stepPairLeft K) (stepPairSum K) p x)

private lemma measurable_stepDensityLeft (K : Kernel Z Z) :
    Measurable (Function.uncurry (stepDensityLeft K)) := by
  unfold stepDensityLeft
  exact (Kernel.measurable_rnDerivAux (stepPairLeft K) (stepPairSum K)).real_toNNReal

private lemma measurable_stepDensityRight (K : Kernel Z Z) :
    Measurable (Function.uncurry (stepDensityRight K)) := by
  unfold stepDensityRight
  exact (measurable_const.sub
    (Kernel.measurable_rnDerivAux (stepPairLeft K) (stepPairSum K))).real_toNNReal

private lemma measurable_stepDensityLeft_right (K : Kernel Z Z) (p : Z × Z) :
    Measurable (stepDensityLeft K p) := by
  unfold stepDensityLeft
  exact (Kernel.measurable_rnDerivAux_right (stepPairLeft K) (stepPairSum K) p).real_toNNReal

private lemma measurable_stepDensityRight_right (K : Kernel Z Z) (p : Z × Z) :
    Measurable (stepDensityRight K p) := by
  unfold stepDensityRight
  exact (measurable_const.sub
    (Kernel.measurable_rnDerivAux_right (stepPairLeft K) (stepPairSum K) p)).real_toNNReal

private def overlapKernel (K : Kernel Z Z) [IsMarkovKernel K] : Kernel (Z × Z) Z :=
  Kernel.withDensity (stepPairSum K)
    (fun p x ↦ (min (stepDensityLeft K p x) (stepDensityRight K p x) : ℝ≥0∞))

private def resLeftKernel (K : Kernel Z Z) [IsMarkovKernel K] : Kernel (Z × Z) Z :=
  Kernel.withDensity (stepPairSum K)
    (fun p x ↦ (stepDensityLeft K p x -
      min (stepDensityLeft K p x) (stepDensityRight K p x) : ℝ≥0∞))

private def resRightKernel (K : Kernel Z Z) [IsMarkovKernel K] : Kernel (Z × Z) Z :=
  Kernel.withDensity (stepPairSum K)
    (fun p x ↦ (stepDensityRight K p x -
      min (stepDensityLeft K p x) (stepDensityRight K p x) : ℝ≥0∞))

private lemma overlapKernel_add_resLeftKernel (K : Kernel Z Z) [IsMarkovKernel K] :
    overlapKernel K + resLeftKernel K = stepPairLeft K := by
  have hm : Measurable (Function.uncurry fun p x ↦
      (min (stepDensityLeft K p x) (stepDensityRight K p x) : ℝ≥0∞)) :=
    ((measurable_stepDensityLeft K).min (measurable_stepDensityRight K)).coe_nnreal_ennreal
  have hr : Measurable (Function.uncurry fun p x ↦
      (stepDensityLeft K p x -
        min (stepDensityLeft K p x) (stepDensityRight K p x) : ℝ≥0∞)) :=
    ((measurable_stepDensityLeft K).sub
      ((measurable_stepDensityLeft K).min (measurable_stepDensityRight K))).coe_nnreal_ennreal
  rw [overlapKernel, resLeftKernel, ← Kernel.withDensity_add_right hm hr]
  have hfun : (fun p x ↦ (min (stepDensityLeft K p x) (stepDensityRight K p x) : ℝ≥0∞)) +
      (fun p x ↦ (stepDensityLeft K p x -
        min (stepDensityLeft K p x) (stepDensityRight K p x) : ℝ≥0∞)) =
      fun p x ↦
        (Real.toNNReal (Kernel.rnDerivAux (stepPairLeft K) (stepPairSum K) p x) : ℝ≥0∞) := by
    ext p x
    simp only [Pi.add_apply, ENNReal.coe_min]
    rw [add_tsub_cancel_of_le (min_le_left _ _), stepDensityLeft]
  rw [hfun]
  exact Kernel.withDensity_rnDerivAux (stepPairLeft K) (stepPairRight K)

private lemma overlapKernel_add_resRightKernel (K : Kernel Z Z) [IsMarkovKernel K] :
    overlapKernel K + resRightKernel K = stepPairRight K := by
  have hm : Measurable (Function.uncurry fun p x ↦
      (min (stepDensityLeft K p x) (stepDensityRight K p x) : ℝ≥0∞)) :=
    ((measurable_stepDensityLeft K).min (measurable_stepDensityRight K)).coe_nnreal_ennreal
  have hr : Measurable (Function.uncurry fun p x ↦
      (stepDensityRight K p x -
        min (stepDensityLeft K p x) (stepDensityRight K p x) : ℝ≥0∞)) :=
    ((measurable_stepDensityRight K).sub
      ((measurable_stepDensityLeft K).min (measurable_stepDensityRight K))).coe_nnreal_ennreal
  rw [overlapKernel, resRightKernel, ← Kernel.withDensity_add_right hm hr]
  have hfun : (fun p x ↦ (min (stepDensityLeft K p x) (stepDensityRight K p x) : ℝ≥0∞)) +
      (fun p x ↦ (stepDensityRight K p x -
        min (stepDensityLeft K p x) (stepDensityRight K p x) : ℝ≥0∞)) =
      fun p x ↦
        (Real.toNNReal (1 - Kernel.rnDerivAux (stepPairLeft K) (stepPairSum K) p x) : ℝ≥0∞) := by
    ext p x
    simp only [Pi.add_apply, ENNReal.coe_min]
    rw [add_tsub_cancel_of_le (min_le_right _ _), stepDensityRight]
  rw [hfun]
  exact Kernel.withDensity_one_sub_rnDerivAux (stepPairLeft K) (stepPairRight K)

private instance instIsFiniteKernel_resLeftKernel (K : Kernel Z Z) [IsMarkovKernel K] :
    IsFiniteKernel (resLeftKernel K) := by
  refine isFiniteKernel_of_le (ν := stepPairLeft K) ?_
  rw [← overlapKernel_add_resLeftKernel K]; exact le_add_of_nonneg_left bot_le

private instance instIsFiniteKernel_resRightKernel (K : Kernel Z Z) [IsMarkovKernel K] :
    IsFiniteKernel (resRightKernel K) := by
  refine isFiniteKernel_of_le (ν := stepPairRight K) ?_
  rw [← overlapKernel_add_resRightKernel K]; exact le_add_of_nonneg_left bot_le

private lemma setLIntegral_stepDensityLeft (K : Kernel Z Z) [IsMarkovKernel K] (p : Z × Z)
    {s : Set Z} (hs : MeasurableSet s) :
    ∫⁻ x in s, (stepDensityLeft K p x : ℝ≥0∞) ∂(stepPairSum K p) = K p.1 s := by
  have h := Kernel.setLIntegral_rnDerivAux (stepPairLeft K) (stepPairRight K) p hs
  have hstep : stepPairLeft K p s = K p.1 s := by rw [stepPairLeft, Kernel.comap_apply]
  rw [hstep] at h
  simpa only [stepDensityLeft, ENNReal.ofNNReal_toNNReal] using h

private lemma setLIntegral_stepDensityRight (K : Kernel Z Z) [IsMarkovKernel K] (p : Z × Z)
    {s : Set Z} (hs : MeasurableSet s) :
    ∫⁻ x in s, (stepDensityRight K p x : ℝ≥0∞) ∂(stepPairSum K p) = K p.2 s := by
  have h_le : stepPairLeft K ≤ stepPairSum K := le_add_of_nonneg_right bot_le
  have h_sum_ae : ∀ᵐ x ∂(stepPairSum K p),
      (stepDensityLeft K p x : ℝ≥0∞) + (stepDensityRight K p x : ℝ≥0∞) = 1 := by
    filter_upwards [Kernel.rnDerivAux_le_one h_le (a := p)] with x hx
    have h0 : 0 ≤ Kernel.rnDerivAux (stepPairLeft K) (stepPairSum K) p x :=
      Kernel.rnDerivAux_nonneg h_le
    have hx' : Kernel.rnDerivAux (stepPairLeft K) (stepPairSum K) p x ≤ 1 := hx
    simp_rw [stepDensityLeft, stepDensityRight, ENNReal.ofNNReal_toNNReal]
    rw [← ENNReal.ofReal_add h0 (sub_nonneg.mpr hx'), add_sub_cancel, ENNReal.ofReal_one]
  have htot :
      ∫⁻ x in s, ((stepDensityLeft K p x : ℝ≥0∞) + (stepDensityRight K p x : ℝ≥0∞))
        ∂(stepPairSum K p) = K p.1 s + K p.2 s := by
    calc ∫⁻ x in s, ((stepDensityLeft K p x : ℝ≥0∞) + (stepDensityRight K p x : ℝ≥0∞))
          ∂(stepPairSum K p)
        = ∫⁻ _ in s, (1 : ℝ≥0∞) ∂(stepPairSum K p) :=
          setLIntegral_congr_fun_ae hs (h_sum_ae.mono fun _ hx _ ↦ hx)
      _ = (stepPairSum K p) s := by simp
      _ = K p.1 s + K p.2 s := by
          simp only [add_apply, stepPairLeft, stepPairRight, Kernel.comap_apply]
  rw [lintegral_add_left (measurable_stepDensityLeft_right K p).coe_nnreal_ennreal,
    setLIntegral_stepDensityLeft K p hs] at htot
  exact (ENNReal.add_right_inj (measure_ne_top (K p.1) s)).mp htot

private lemma overlapKernel_apply (K : Kernel Z Z) [IsMarkovKernel K] (p : Z × Z) (s : Set Z) :
    overlapKernel K p s =
      ∫⁻ x in s, (min (stepDensityLeft K p x) (stepDensityRight K p x) : ℝ≥0∞)
        ∂(stepPairSum K p) := by
  have hm : Measurable (Function.uncurry fun p x ↦
      (min (stepDensityLeft K p x) (stepDensityRight K p x) : ℝ≥0∞)) :=
    ((measurable_stepDensityLeft K).min (measurable_stepDensityRight K)).coe_nnreal_ennreal
  rw [overlapKernel, Kernel.withDensity_apply' (stepPairSum K) hm p s]

private lemma overlapKernel_le_left (K : Kernel Z Z) [IsMarkovKernel K] (p : Z × Z) :
    overlapKernel K p ≤ K p.1 := by
  have hle : overlapKernel K ≤ stepPairLeft K := by
    rw [← overlapKernel_add_resLeftKernel K]; exact le_add_of_nonneg_right bot_le
  simpa only [stepPairLeft, Kernel.comap_apply] using hle p

private lemma overlapKernel_le_right (K : Kernel Z Z) [IsMarkovKernel K] (p : Z × Z) :
    overlapKernel K p ≤ K p.2 := by
  have hle : overlapKernel K ≤ stepPairRight K := by
    rw [← overlapKernel_add_resRightKernel K]; exact le_add_of_nonneg_right bot_le
  simpa only [stepPairRight, Kernel.comap_apply] using hle p

private def overlapSet (K : Kernel Z Z) (p : Z × Z) : Set Z :=
  {x : Z | stepDensityLeft K p x ≤ stepDensityRight K p x}

private lemma measurableSet_overlapSet (K : Kernel Z Z) (p : Z × Z) :
    MeasurableSet (overlapSet K p) := by
  unfold overlapSet
  exact measurableSet_le (measurable_stepDensityLeft_right K p)
    (measurable_stepDensityRight_right K p)

private lemma inf_inter_overlapSet_le (K : Kernel Z Z) [IsMarkovKernel K] (p : Z × Z)
    {B : Set Z} (hB : MeasurableSet B) :
    (K p.1 ⊓ K p.2) (B ∩ overlapSet K p) ≤ overlapKernel K p (B ∩ overlapSet K p) := by
  have hS : MeasurableSet (B ∩ overlapSet K p) := hB.inter (measurableSet_overlapSet K p)
  rw [overlapKernel_apply]
  calc (K p.1 ⊓ K p.2) (B ∩ overlapSet K p)
      ≤ K p.1 (B ∩ overlapSet K p) := Measure.measure_mono_left inf_le_left _
    _ = ∫⁻ x in B ∩ overlapSet K p, (stepDensityLeft K p x : ℝ≥0∞) ∂(stepPairSum K p) :=
        (setLIntegral_stepDensityLeft K p hS).symm
    _ = ∫⁻ x in B ∩ overlapSet K p,
          (min (stepDensityLeft K p x) (stepDensityRight K p x) : ℝ≥0∞) ∂(stepPairSum K p) :=
        setLIntegral_congr_fun hS fun x hx ↦ by
          have hle : stepDensityLeft K p x ≤ stepDensityRight K p x := hx.2
          rw [min_eq_left (ENNReal.coe_le_coe.mpr hle)]

private lemma inf_inter_compl_overlapSet_le (K : Kernel Z Z) [IsMarkovKernel K] (p : Z × Z)
    {B : Set Z} (hB : MeasurableSet B) :
    (K p.1 ⊓ K p.2) (B ∩ (overlapSet K p)ᶜ) ≤ overlapKernel K p (B ∩ (overlapSet K p)ᶜ) := by
  have hS : MeasurableSet (B ∩ (overlapSet K p)ᶜ) :=
    hB.inter (measurableSet_overlapSet K p).compl
  rw [overlapKernel_apply]
  calc (K p.1 ⊓ K p.2) (B ∩ (overlapSet K p)ᶜ)
      ≤ K p.2 (B ∩ (overlapSet K p)ᶜ) := Measure.measure_mono_left inf_le_right _
    _ = ∫⁻ x in B ∩ (overlapSet K p)ᶜ, (stepDensityRight K p x : ℝ≥0∞) ∂(stepPairSum K p) :=
        (setLIntegral_stepDensityRight K p hS).symm
    _ = ∫⁻ x in B ∩ (overlapSet K p)ᶜ,
          (min (stepDensityLeft K p x) (stepDensityRight K p x) : ℝ≥0∞) ∂(stepPairSum K p) :=
        setLIntegral_congr_fun hS fun x hx ↦ by
          have hlt : stepDensityRight K p x ≤ stepDensityLeft K p x := le_of_not_ge hx.2
          rw [min_eq_right (ENNReal.coe_le_coe.mpr hlt)]

private lemma overlapKernel_apply_eq_inf (K : Kernel Z Z) [IsMarkovKernel K] (p : Z × Z) :
    overlapKernel K p = K p.1 ⊓ K p.2 := by
  refine le_antisymm (le_inf (overlapKernel_le_left K p) (overlapKernel_le_right K p))
    (Measure.le_iff.2 fun B hB ↦ ?_)
  have hA := measurableSet_overlapSet K p
  rw [← measure_inter_add_sdiff B hA, ← measure_inter_add_sdiff B hA, Set.sdiff_eq]
  exact add_le_add (inf_inter_overlapSet_le K p hB) (inf_inter_compl_overlapSet_le K p hB)

private lemma resLeftKernel_apply (K : Kernel Z Z) [IsMarkovKernel K] (p : Z × Z) :
    resLeftKernel K p = K p.1 - (K p.1 ⊓ K p.2) := by
  have hsum : overlapKernel K p + resLeftKernel K p = K p.1 := by
    simpa only [add_apply, stepPairLeft, Kernel.comap_apply] using
      congrArg (· p) (overlapKernel_add_resLeftKernel K)
  have hfin : IsFiniteMeasure (overlapKernel K p) := by
    rw [overlapKernel_apply_eq_inf]; exact isFiniteMeasure_of_le (K p.1) inf_le_left
  rw [← overlapKernel_apply_eq_inf K p, ← hsum, add_comm, Measure.add_sub_cancel]

private lemma resRightKernel_apply (K : Kernel Z Z) [IsMarkovKernel K] (p : Z × Z) :
    resRightKernel K p = K p.2 - (K p.1 ⊓ K p.2) := by
  have hsum : overlapKernel K p + resRightKernel K p = K p.2 := by
    simpa only [add_apply, stepPairRight, Kernel.comap_apply] using
      congrArg (· p) (overlapKernel_add_resRightKernel K)
  have hfin : IsFiniteMeasure (overlapKernel K p) := by
    rw [overlapKernel_apply_eq_inf]; exact isFiniteMeasure_of_le (K p.2) inf_le_right
  rw [← overlapKernel_apply_eq_inf K p, ← hsum, add_comm, Measure.add_sub_cancel]

private def dobrushinResKernel (K : Kernel Z Z) [IsMarkovKernel K] : Kernel (Z × Z) (Z × Z) where
  toFun p := (resLeftKernel K p Set.univ)⁻¹ • ((resLeftKernel K ×ₖ resRightKernel K) p)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp only [smul_apply, smul_eq_mul]
    exact ((Kernel.measurable_coe (resLeftKernel K) MeasurableSet.univ).inv).mul
      (Kernel.measurable_coe (resLeftKernel K ×ₖ resRightKernel K) hs)

private lemma dobrushinResKernel_apply (K : Kernel Z Z) [IsMarkovKernel K] (p : Z × Z) :
    dobrushinResKernel K p =
      (resLeftKernel K p Set.univ)⁻¹ • ((resLeftKernel K p).prod (resRightKernel K p)) := by
  rw [dobrushinResKernel, Kernel.coe_mk, Kernel.prod_apply]

private def dobrushinPairKernel (K : Kernel Z Z) [IsMarkovKernel K] : Kernel (Z × Z) (Z × Z) :=
  (overlapKernel K).map (fun x ↦ (x, x)) + dobrushinResKernel K

/-- Measurable Dobrushin maximal coupling kernel of `K z` and `K z'` on a Polish Borel space `Z`.
-/
def maxStepKernel (K : Kernel Z Z) [IsMarkovKernel K] : Kernel (Z × Z) (Z × Z) := by
  classical
  exact Kernel.piecewise measurableSet_diagonal
    ((stepPairLeft K).map (fun y ↦ (y, y))) (dobrushinPairKernel K)

/-- `maxStepKernel K (z, z')` equals `dobrushinCoupling (K z) (K z')` for every pair `(z, z')`. -/
theorem maxStepKernel_apply (K : Kernel Z Z) [IsMarkovKernel K] (p : Z × Z) :
    maxStepKernel K p = dobrushinCoupling (K p.1) (K p.2) := by
  classical
  unfold maxStepKernel
  rw [Kernel.piecewise_apply]
  split_ifs with hp
  · rw [Kernel.map_apply _ (by fun_prop), stepPairLeft, Kernel.comap_apply, hp,
      dobrushinCoupling_self]
    exact (K p.2).measurePreserving_diagonal.map_eq
  · rw [dobrushinPairKernel, add_apply, Kernel.map_apply _ (by fun_prop),
      dobrushinResKernel_apply, dobrushinCoupling_def, overlapKernel_apply_eq_inf,
      resLeftKernel_apply, resRightKernel_apply]
    congr 1
    exact (K p.1 ⊓ K p.2).measurePreserving_diagonal.map_eq

instance instIsMarkovKernel_maxStepKernel (K : Kernel Z Z) [IsMarkovKernel K] :
    IsMarkovKernel (maxStepKernel K) := by
  refine ⟨fun p ↦ ?_⟩; rw [maxStepKernel_apply]; infer_instance

/-- Left marginal of `maxStepKernel K (z, z')` equals `K z`. -/
@[simp]
theorem maxStepKernel_apply_fst (K : Kernel Z Z) [IsMarkovKernel K] (p : Z × Z) :
    (maxStepKernel K p).fst = K p.1 := by
  rw [maxStepKernel_apply]; exact (isCoupling_dobrushinCoupling (by simp)).fst_eq

/-- Right marginal of `maxStepKernel K (z, z')` equals `K z'`. -/
@[simp]
theorem maxStepKernel_apply_snd (K : Kernel Z Z) [IsMarkovKernel K] (p : Z × Z) :
    (maxStepKernel K p).snd = K p.2 := by
  rw [maxStepKernel_apply]; exact (isCoupling_dobrushinCoupling (by simp)).snd_eq

/-- `maxStepKernel K (z, z')` is a maximal coupling of `K z` and `K z'`. -/
theorem isMaximalCoupling_maxStepKernel (K : Kernel Z Z) [IsMarkovKernel K] (p : Z × Z) :
    IsMaximalCoupling (maxStepKernel K p) (K p.1) (K p.2) := by
  rw [maxStepKernel_apply]; exact isMaximalCoupling_dobrushinCoupling (by simp)

/-- On the diagonal `(z, z)`, `maxStepKernel K (z, z)` couples synchronously. -/
theorem maxStepKernel_self (K : Kernel Z Z) [IsMarkovKernel K] (z : Z) :
    maxStepKernel K (z, z) = (K z).map (fun y ↦ (y, y)) := by
  rw [maxStepKernel_apply, dobrushinCoupling_self]
  exact (K z).measurePreserving_diagonal.map_eq.symm

/-- On `(z, z)`, `maxStepKernel K (z, z)` assigns zero off-diagonal mass. -/
theorem maxStepKernel_compl_diagonal_self (K : Kernel Z Z) [IsMarkovKernel K] (z : Z) :
    maxStepKernel K (z, z) (Set.diagonal Z)ᶜ = 0 := by
  rw [maxStepKernel_self, Measure.map_apply (by fun_prop) measurableSet_diagonal.compl,
    show (fun y : Z ↦ (y, y)) ⁻¹' (Set.diagonal Z)ᶜ = ∅ by ext y; simp, measure_empty]

/-- Whenever `tvDist (K z) (K z') ≤ 1`, `maxStepKernel K (z, z')` has off-diagonal mass at most
`2⁻¹`. -/
theorem maxStepKernel_compl_diagonal_le (K : Kernel Z Z) [IsMarkovKernel K] {p : Z × Z}
    (htv : tvDist (K p.1) (K p.2) ≤ 1) :
    maxStepKernel K p (Set.diagonal Z)ᶜ ≤ 2⁻¹ := by
  have hle1 : 2 * maxStepKernel K p (Set.diagonal Z)ᶜ ≤ 1 := by
    rw [maxStepKernel_apply, two_mul_dobrushinCoupling_compl_diagonal (by simp), ← ofReal_tvDist]
    exact ENNReal.ofReal_le_one.mpr htv
  calc maxStepKernel K p (Set.diagonal Z)ᶜ
      = 2⁻¹ * (2 * maxStepKernel K p (Set.diagonal Z)ᶜ) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2⁻¹ * 1 := mul_le_mul_of_nonneg_left hle1 zero_le
    _ = 2⁻¹ := mul_one _

/-- Whenever `tvDist (K z) (K z') ≤ 1`, `maxStepKernel K (z, z')` has diagonal mass at least
`2⁻¹`. -/
theorem maxStepKernel_diagonal_ge (K : Kernel Z Z) [IsMarkovKernel K] {p : Z × Z}
    (htv : tvDist (K p.1) (K p.2) ≤ 1) :
    2⁻¹ ≤ maxStepKernel K p (Set.diagonal Z) := by
  have hsum : maxStepKernel K p (Set.diagonal Z) + maxStepKernel K p (Set.diagonal Z)ᶜ = 1 := by
    rw [measure_add_measure_compl measurableSet_diagonal, measure_univ]
  have h12 : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
    rw [← ENNReal.inv_two_add_inv_two,
      ENNReal.add_sub_cancel_right (ENNReal.inv_ne_top.mpr two_ne_zero)]
  rw [show maxStepKernel K p (Set.diagonal Z) = 1 - maxStepKernel K p (Set.diagonal Z)ᶜ from
    by rw [← hsum, ENNReal.add_sub_cancel_right (measure_ne_top _ _)], ← h12]
  exact tsub_le_tsub_left (maxStepKernel_compl_diagonal_le K htv) 1

end MaxStepKernel

/-! ### 3. `r`-Step Markov Bridge Kernel via Standard Borel Disintegration -/

section BridgeKernel

variable {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]

private lemma measurableSet_and {α : Type*} [MeasurableSpace α] {P Q : α → Prop}
    (hP : MeasurableSet {x | P x}) (hQ : MeasurableSet {x | Q x}) :
    MeasurableSet {x | P x ∧ Q x} :=
  hP.inter hQ

private lemma measurableSet_imp {α : Type*} [MeasurableSpace α] {P Q : α → Prop}
    (hP : MeasurableSet {x | P x}) (hQ : MeasurableSet {x | Q x}) :
    MeasurableSet {x | P x → Q x} := by
  rw [show {x | P x → Q x} = {x | P x}ᶜ ∪ {x | Q x} by ext x; simp [imp_iff_not_or]]
  exact hP.compl.union hQ

/-- Forward `r`-step path law sending `z` to the joint distribution of
`(Z_r, (Z_0, ..., Z_{r-1}))` under `P.markovChainKernel z`. -/
def fwdBlockPathKernel (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) :
    Kernel Z (Z × (Fin r → Z)) :=
  P.markovChainKernel.map (fun ω : ℕ → Z ↦ (ω r, fun i : Fin r ↦ ω i.1))

omit [TopologicalSpace Z] [PolishSpace Z] [BorelSpace Z] in
theorem fwdBlockPathKernel_apply (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) (z : Z) :
    fwdBlockPathKernel P r z =
      (P.markovChainKernel z).map (fun ω : ℕ → Z ↦ (ω r, fun i : Fin r ↦ ω i.1)) := by
  rw [fwdBlockPathKernel, Kernel.map_apply _ (by fun_prop)]

instance instIsMarkovKernel_fwdBlockPathKernel (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) :
    IsMarkovKernel (fwdBlockPathKernel P r) := by
  unfold fwdBlockPathKernel; exact Kernel.IsMarkovKernel.map P.markovChainKernel (by fun_prop)

/-- Single-chain `r`-step block distribution sending `z` to the joint distribution of
`((Z_0, ..., Z_{r-1}), Z_r)` under `P.markovChainKernel z`. -/
def singleBlockPathKernel (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) :
    Kernel Z ((Fin r → Z) × Z) :=
  P.markovChainKernel.map (fun ω : ℕ → Z ↦ ((fun i : Fin r ↦ ω i.1), ω r))

omit [TopologicalSpace Z] [PolishSpace Z] [BorelSpace Z] in
theorem singleBlockPathKernel_apply (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) (z : Z) :
    singleBlockPathKernel P r z =
      (P.markovChainKernel z).map (fun ω : ℕ → Z ↦ ((fun i : Fin r ↦ ω i.1), ω r)) := by
  rw [singleBlockPathKernel, Kernel.map_apply _ (by fun_prop)]

instance instIsMarkovKernel_singleBlockPathKernel (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) :
    IsMarkovKernel (singleBlockPathKernel P r) := by
  unfold singleBlockPathKernel; exact Kernel.IsMarkovKernel.map P.markovChainKernel (by fun_prop)

omit [TopologicalSpace Z] [PolishSpace Z] [BorelSpace Z] in
theorem singleBlockPathKernel_eq_map_swap (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) :
    singleBlockPathKernel P r = (fwdBlockPathKernel P r).map Prod.swap := by
  rw [singleBlockPathKernel, fwdBlockPathKernel,
    ← Kernel.map_comp_right _ (by fun_prop) measurable_swap]
  rfl

omit [TopologicalSpace Z] [PolishSpace Z] [BorelSpace Z] in
theorem fst_fwdBlockPathKernel (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) :
    (fwdBlockPathKernel P r).fst = P ^ r := by
  rw [fwdBlockPathKernel, Kernel.fst_eq, ← Kernel.map_comp_right _ (by fun_prop) measurable_fst]
  exact Kernel.markovChainKernel_map_eval P r

/-- Regular conditional law of `(Z_0, ..., Z_{r-1})` given `(Z_0, Z_r) = (z, y)` on the Polish
Borel space `Z`. -/
def bridgeKernel (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) :
    Kernel (Z × Z) (Fin r → Z) := by
  classical
  exact if hZ : Nonempty Z then
    let _ := hZ
    Kernel.condKernel (fwdBlockPathKernel P r)
  else 0

instance instIsMarkovKernel_bridgeKernel (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) :
    IsMarkovKernel (bridgeKernel P r) := by
  classical
  unfold bridgeKernel
  split_ifs with hZ
  · exact Kernel.instIsMarkovKernelCondKernel _
  · have : IsEmpty (Z × Z) := ⟨fun p ↦ hZ ⟨p.1⟩⟩; infer_instance

/-- Disintegration identity: sampling `y ~ (P ^ r) z` and then `w ~ bridgeKernel P r (z, y)`
recovers the joint law of `(Z_r, (Z_0, ..., Z_{r-1}))` under `P.markovChainKernel z`. -/
theorem compProd_pow_bridgeKernel (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) (z : Z) :
    ((P ^ r) z) ⊗ₘ (Kernel.sectR (bridgeKernel P r) z) = fwdBlockPathKernel P r z := by
  classical
  have hZ : Nonempty Z := ⟨z⟩
  have hbridge : bridgeKernel P r = Kernel.condKernel (fwdBlockPathKernel P r) := by
    unfold bridgeKernel; split_ifs; rfl
  have hdis := Kernel.disintegrate (fwdBlockPathKernel P r)
    (Kernel.condKernel (fwdBlockPathKernel P r))
  rw [fst_fwdBlockPathKernel] at hdis
  rw [hbridge, ← Kernel.compProd_apply_eq_compProd_sectR, hdis]

private def coupledBridgeDiagKernel (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) :
    Kernel ((Z × Z) × (Z × Z)) ((Fin r → Z) × (Fin r → Z)) :=
  ((bridgeKernel P r).comap (fun q ↦ (q.1.1, q.2.1))
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).map
      (fun w ↦ (w, w))

private instance instIsMarkovKernel_coupledBridgeDiagKernel (P : Kernel Z Z) [IsMarkovKernel P]
    (r : ℕ) : IsMarkovKernel (coupledBridgeDiagKernel P r) := by
  unfold coupledBridgeDiagKernel; exact Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- Coupled bridge kernel on `((z, z'), (y, y'))`: draws a shared path
`w ~ bridgeKernel P r (z, y)` on the diagonal `z = z' ∧ y = y'`, and independent bridges off
the diagonal. -/
def coupledBridgeKernel (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) :
    Kernel ((Z × Z) × (Z × Z)) ((Fin r → Z) × (Fin r → Z)) := by
  classical
  exact Kernel.piecewise
    ((measurableSet_eq_fun (measurable_fst.comp measurable_fst)
        (measurable_snd.comp measurable_fst)).inter
      (measurableSet_eq_fun (measurable_fst.comp measurable_snd)
        (measurable_snd.comp measurable_snd)))
    (coupledBridgeDiagKernel P r)
    ((bridgeKernel P r).comap (fun q ↦ (q.1.1, q.2.1))
        ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)) ×ₖ
      (bridgeKernel P r).comap (fun q ↦ (q.1.2, q.2.2))
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))

instance instIsMarkovKernel_coupledBridgeKernel (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) :
    IsMarkovKernel (coupledBridgeKernel P r) := by
  unfold coupledBridgeKernel; infer_instance

/-- Left marginal of `coupledBridgeKernel P r ((z, z'), (y, y'))` is `bridgeKernel P r (z, y)`. -/
@[simp]
theorem coupledBridgeKernel_fst (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ)
    (q : (Z × Z) × (Z × Z)) :
    (coupledBridgeKernel P r q).fst = bridgeKernel P r (q.1.1, q.2.1) := by
  classical
  unfold coupledBridgeKernel; rw [Kernel.piecewise_apply]
  split_ifs with hq
  · rw [coupledBridgeDiagKernel, Kernel.map_apply _ (by fun_prop)]
    ext s hs
    rw [Measure.fst_apply hs, Measure.map_apply (by fun_prop) (hs.preimage measurable_fst)]; rfl
  · rw [Kernel.prod_apply, Measure.fst_prod]; rfl

/-- Right marginal of `coupledBridgeKernel P r ((z, z'), (y, y'))` is `bridgeKernel P r (z', y')`.
-/
@[simp]
theorem coupledBridgeKernel_snd (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ)
    (q : (Z × Z) × (Z × Z)) :
    (coupledBridgeKernel P r q).snd = bridgeKernel P r (q.1.2, q.2.2) := by
  classical
  unfold coupledBridgeKernel; rw [Kernel.piecewise_apply]
  split_ifs with hq
  · rw [coupledBridgeDiagKernel, Kernel.map_apply _ (by fun_prop)]
    ext s hs
    rw [Measure.snd_apply hs, Measure.map_apply (by fun_prop) (hs.preimage measurable_snd),
      show (fun w : Fin r → Z ↦ (w, w)) ⁻¹' (Prod.snd ⁻¹' s) = s from rfl, Kernel.comap_apply]
    rw [show (q.1.1, q.2.1) = (q.1.2, q.2.2) from Prod.ext hq.1 hq.2]
  · rw [Kernel.prod_apply, Measure.snd_prod]; rfl

/-- On equal endpoints `(z, z)` and `(y, y)`, `coupledBridgeKernel` draws a single shared bridge.
-/
theorem coupledBridgeKernel_apply_of_eq (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) (z y : Z) :
    coupledBridgeKernel P r ((z, z), (y, y)) =
      (bridgeKernel P r (z, y)).map (fun w ↦ (w, w)) := by
  classical
  unfold coupledBridgeKernel
  rw [Kernel.piecewise_apply]
  split_ifs with h
  · rw [coupledBridgeDiagKernel, Kernel.map_apply _ (by fun_prop), Kernel.comap_apply]
  · exact absurd ⟨rfl, rfl⟩ h

end BridgeKernel

/-! ### 4. Block-Markov Coupling Process and Path Kernel -/

section PathCoupling

variable {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]

private abbrev BlockPair (Z : Type*) (r : ℕ) := ((Fin r → Z) × (Fin r → Z)) × (Z × Z)

private lemma map_prodMap_compProd {α α' β β' : Type*} [MeasurableSpace α] [MeasurableSpace α']
    [MeasurableSpace β] [MeasurableSpace β'] (μ : Measure α) [IsFiniteMeasure μ]
    (κ : Kernel α β) [IsMarkovKernel κ] (κ' : Kernel α' β') [IsMarkovKernel κ']
    {f : α → α'} {g : β → β'} (hf : Measurable f) (hg : Measurable g)
    (hκ : ∀ a, (κ a).map g = κ' (f a)) :
    (μ ⊗ₘ κ).map (Prod.map f g) = (μ.map f) ⊗ₘ κ' := by
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  have hpre : Prod.map f g ⁻¹' (A ×ˢ B) = (f ⁻¹' A) ×ˢ (g ⁻¹' B) := by ext ⟨a, b⟩; simp
  rw [Measure.map_apply (hf.prodMap hg) (hA.prod hB), hpre,
    Measure.compProd_apply_prod (hf hA) (hg hB), Measure.compProd_apply_prod hA hB,
    setLIntegral_map hA (κ'.measurable_coe hB) hf]
  refine setLIntegral_congr_fun (hf hA) fun a _ ↦ ?_
  rw [← Measure.map_apply hg hB, hκ a]

/-- One-block coupling kernel from `(z, z')` to `((w, w'), (y, y'))`, where `(y, y')` is sampled
from `maxStepKernel (P ^ r) (z, z')` and `(w, w')` from `coupledBridgeKernel P r`. -/
def blockStepKernel (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) :
    Kernel (Z × Z) (((Fin r → Z) × (Fin r → Z)) × (Z × Z)) :=
  (maxStepKernel (P ^ r) ⊗ₖ coupledBridgeKernel P r).map Prod.swap

instance instIsMarkovKernel_blockStepKernel (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) :
    IsMarkovKernel (blockStepKernel P r) := by
  unfold blockStepKernel; exact Kernel.IsMarkovKernel.map _ measurable_swap

/-- Left block marginal of `blockStepKernel P r (z, z')` equals `singleBlockPathKernel P r z`. -/
theorem blockStepKernel_map_left (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) (p : Z × Z) :
    (blockStepKernel P r p).map (fun x ↦ (x.1.1, x.2.1)) = singleBlockPathKernel P r p.1 := by
  have hfst : Measure.map Prod.fst (maxStepKernel (P ^ r) p) = (P ^ r) p.1 :=
    maxStepKernel_apply_fst (P ^ r) p
  rw [blockStepKernel, Kernel.map_apply _ measurable_swap,
    Measure.map_map (by fun_prop) measurable_swap,
    show (fun x : BlockPair Z r ↦ (x.1.1, x.2.1)) ∘ Prod.swap =
      Prod.swap ∘ Prod.map Prod.fst Prod.fst from rfl,
    ← Measure.map_map measurable_swap (measurable_fst.prodMap measurable_fst),
    Kernel.compProd_apply_eq_compProd_sectR,
    map_prodMap_compProd (maxStepKernel (P ^ r) p)
      (Kernel.sectR (coupledBridgeKernel P r) p) (Kernel.sectR (bridgeKernel P r) p.1)
      measurable_fst measurable_fst (fun q ↦ coupledBridgeKernel_fst P r (p, q)),
    hfst, compProd_pow_bridgeKernel, singleBlockPathKernel_eq_map_swap,
    Kernel.map_apply _ measurable_swap]

/-- Right block marginal of `blockStepKernel P r (z, z')` equals `singleBlockPathKernel P r z'`.
-/
theorem blockStepKernel_map_right (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) (p : Z × Z) :
    (blockStepKernel P r p).map (fun x ↦ (x.1.2, x.2.2)) = singleBlockPathKernel P r p.2 := by
  have hsnd : Measure.map Prod.snd (maxStepKernel (P ^ r) p) = (P ^ r) p.2 :=
    maxStepKernel_apply_snd (P ^ r) p
  rw [blockStepKernel, Kernel.map_apply _ measurable_swap,
    Measure.map_map (by fun_prop) measurable_swap,
    show (fun x : BlockPair Z r ↦ (x.1.2, x.2.2)) ∘ Prod.swap =
      Prod.swap ∘ Prod.map Prod.snd Prod.snd from rfl,
    ← Measure.map_map measurable_swap (measurable_snd.prodMap measurable_snd),
    Kernel.compProd_apply_eq_compProd_sectR,
    map_prodMap_compProd (maxStepKernel (P ^ r) p)
      (Kernel.sectR (coupledBridgeKernel P r) p) (Kernel.sectR (bridgeKernel P r) p.2)
      measurable_snd measurable_snd (fun q ↦ coupledBridgeKernel_snd P r (p, q)),
    hsnd, compProd_pow_bridgeKernel, singleBlockPathKernel_eq_map_swap,
    Kernel.map_apply _ measurable_swap]

/-- Endpoint marginal of `blockStepKernel P r (z, z')` equals `maxStepKernel (P ^ r) (z, z')`. -/
theorem blockStepKernel_map_snd (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) (p : Z × Z) :
    (blockStepKernel P r p).map Prod.snd = maxStepKernel (P ^ r) p := by
  rw [blockStepKernel, Kernel.map_apply _ measurable_swap,
    Measure.map_map measurable_snd measurable_swap]
  exact congrArg (· p) (Kernel.fst_compProd (maxStepKernel (P ^ r)) (coupledBridgeKernel P r))

private lemma blockStepKernel_ae_eq_self (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) (z : Z) :
    ∀ᵐ x ∂blockStepKernel P r (z, z), x.1.1 = x.1.2 ∧ x.2.1 = x.2.2 := by
  rw [blockStepKernel, Kernel.map_apply _ measurable_swap]
  have hp : MeasurableSet {x : BlockPair Z r | x.1.1 = x.1.2 ∧ x.2.1 = x.2.2} :=
    measurableSet_and (measurableSet_eq_fun (by fun_prop) (by fun_prop))
      (measurableSet_eq_fun (by fun_prop) (by fun_prop))
  rw [ae_map_iff measurable_swap.aemeasurable hp, Kernel.compProd_apply_eq_compProd_sectR]
  have hdiag : ∀ᵐ q ∂maxStepKernel (P ^ r) (z, z), q.1 = q.2 := by
    rw [ae_iff]; exact maxStepKernel_compl_diagonal_self (P ^ r) z
  have hcomp_set : MeasurableSet {q : (Z × Z) × ((Fin r → Z) × (Fin r → Z)) |
      q.2.1 = q.2.2 ∧ q.1.1 = q.1.2} :=
    measurableSet_and (measurableSet_eq_fun (by fun_prop) (by fun_prop))
      (measurableSet_eq_fun (by fun_prop) (by fun_prop))
  refine Measure.ae_compProd_of_ae_ae hcomp_set ?_
  filter_upwards [hdiag] with q hq
  rcases q with ⟨y, y'⟩
  obtain rfl : y = y' := hq
  rw [Kernel.sectR_apply, coupledBridgeKernel_apply_of_eq]
  have hset : MeasurableSet {b : (Fin r → Z) × (Fin r → Z) |
      ((y, y), b).swap.1.1 = ((y, y), b).swap.1.2 ∧
      ((y, y), b).swap.2.1 = ((y, y), b).swap.2.2} :=
    measurableSet_and (measurableSet_eq_fun (by fun_prop) (by fun_prop))
      (measurableSet_eq_fun (by fun_prop) (by fun_prop))
  rw [ae_map_iff (by fun_prop : Measurable fun w : Fin r → Z ↦ (w, w)).aemeasurable hset]
  exact Filter.Eventually.of_forall fun _ ↦ ⟨rfl, rfl⟩

/-- Markov transition kernel on block triples `((w, w'), (y, y'))`. -/
def blockChainKernel (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) :
    Kernel (((Fin r → Z) × (Fin r → Z)) × (Z × Z))
      (((Fin r → Z) × (Fin r → Z)) × (Z × Z)) :=
  (blockStepKernel P r).comap Prod.snd measurable_snd

theorem blockChainKernel_apply (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ)
    (x : ((Fin r → Z) × (Fin r → Z)) × (Z × Z)) :
    blockChainKernel P r x = blockStepKernel P r x.2 := by
  rw [blockChainKernel, Kernel.comap_apply]

instance instIsMarkovKernel_blockChainKernel (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) :
    IsMarkovKernel (blockChainKernel P r) := by unfold blockChainKernel; infer_instance

/-- Infinite sequence of coupled blocks generated by iterating `blockChainKernel P r` after an
initial draw from `blockStepKernel P r (z, z')`. -/
def blockSeqKernel (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) :
    Kernel (Z × Z) (ℕ → ((Fin r → Z) × (Fin r → Z)) × (Z × Z)) :=
  (blockChainKernel P r).markovChainKernel ∘ₖ blockStepKernel P r

instance instIsMarkovKernel_blockSeqKernel (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) :
    IsMarkovKernel (blockSeqKernel P r) := by unfold blockSeqKernel; infer_instance

theorem blockSeqKernel_apply (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) (p : Z × Z) :
    blockSeqKernel P r p =
      markovChainLaw (blockStepKernel P r p) (blockChainKernel P r) := by
  rw [blockSeqKernel, Kernel.comp_apply, ← Measure.markovChainLaw_eq_comp]

/-- Reassemble a sequence of coupled length-`r` blocks into a pair of `ℕ → Z` trajectories. -/
def assembleCoupledPaths (r : ℕ) (hr : 0 < r)
    (X : ℕ → ((Fin r → Z) × (Fin r → Z)) × (Z × Z)) : (ℕ → Z) × (ℕ → Z) :=
  (fun t ↦ (X (t / r)).1.1 ⟨t % r, Nat.mod_lt t hr⟩,
   fun t ↦ (X (t / r)).1.2 ⟨t % r, Nat.mod_lt t hr⟩)

omit [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] in
@[simp]
theorem assembleCoupledPaths_fst (r : ℕ) (hr : 0 < r)
    (X : ℕ → ((Fin r → Z) × (Fin r → Z)) × (Z × Z)) (t : ℕ) :
    (assembleCoupledPaths r hr X).1 t = (X (t / r)).1.1 ⟨t % r, Nat.mod_lt t hr⟩ := by
  unfold assembleCoupledPaths; rfl

omit [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] in
@[simp]
theorem assembleCoupledPaths_snd (r : ℕ) (hr : 0 < r)
    (X : ℕ → ((Fin r → Z) × (Fin r → Z)) × (Z × Z)) (t : ℕ) :
    (assembleCoupledPaths r hr X).2 t = (X (t / r)).1.2 ⟨t % r, Nat.mod_lt t hr⟩ := by
  unfold assembleCoupledPaths; rfl

private def assembleSinglePath (r : ℕ) (hr : 0 < r) (Y : ℕ → (Fin r → Z) × Z) (t : ℕ) : Z :=
  (Y (t / r)).1 ⟨t % r, Nat.mod_lt t hr⟩

omit [TopologicalSpace Z] [PolishSpace Z] [BorelSpace Z] in
private lemma measurable_assembleSinglePath (r : ℕ) (hr : 0 < r) :
    Measurable (assembleSinglePath (Z := Z) r hr) := by
  refine measurable_pi_iff.2 fun t ↦ ?_
  exact (measurable_pi_apply (⟨t % r, Nat.mod_lt t hr⟩ : Fin r)).comp
    (measurable_fst.comp (measurable_pi_apply (t / r)))

omit [TopologicalSpace Z] [PolishSpace Z] [BorelSpace Z] in
private lemma measurable_assembleCoupledPaths (r : ℕ) (hr : 0 < r) :
    Measurable (assembleCoupledPaths (Z := Z) r hr) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun t ↦ ?_) (measurable_pi_iff.2 fun t ↦ ?_)
  · exact (measurable_pi_apply (⟨t % r, Nat.mod_lt t hr⟩ : Fin r)).comp
      (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply (t / r))))
  · exact (measurable_pi_apply (⟨t % r, Nat.mod_lt t hr⟩ : Fin r)).comp
      (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply (t / r))))

/-- Measurable coalescent coupling kernel on `(Z × Z) → (ℕ → Z) × (ℕ → Z)` with block length `r`.
-/
def coalescentCouplingKernel (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) (hr : 0 < r) :
    Kernel (Z × Z) ((ℕ → Z) × (ℕ → Z)) :=
  (blockSeqKernel P r).map (assembleCoupledPaths r hr)

theorem coalescentCouplingKernel_apply (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) (hr : 0 < r)
    (p : Z × Z) :
    coalescentCouplingKernel P r hr p =
      (blockSeqKernel P r p).map (assembleCoupledPaths r hr) := by
  rw [coalescentCouplingKernel, Kernel.map_apply _ (measurable_assembleCoupledPaths r hr)]

instance instIsMarkovKernel_coalescentCouplingKernel (P : Kernel Z Z) [IsMarkovKernel P]
    (r : ℕ) (hr : 0 < r) : IsMarkovKernel (coalescentCouplingKernel P r hr) := by
  unfold coalescentCouplingKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_assembleCoupledPaths r hr)

private def singleChainBlockKernel (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) :
    Kernel ((Fin r → Z) × Z) ((Fin r → Z) × Z) :=
  (singleBlockPathKernel P r).comap Prod.snd measurable_snd

private instance instIsMarkovKernel_singleChainBlockKernel (P : Kernel Z Z) [IsMarkovKernel P]
    (r : ℕ) : IsMarkovKernel (singleChainBlockKernel P r) := by
  unfold singleChainBlockKernel; infer_instance

private def pathToSingleBlocks (r : ℕ) (ω : ℕ → Z) (m : ℕ) : (Fin r → Z) × Z :=
  ((fun i : Fin r ↦ ω (m * r + i.1)), ω ((m + 1) * r))

omit [TopologicalSpace Z] [PolishSpace Z] [BorelSpace Z] in
private lemma measurable_pathToSingleBlocks (r : ℕ) :
    Measurable (pathToSingleBlocks (Z := Z) r) :=
  measurable_pi_iff.2 fun _ ↦
    (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _).prodMk (measurable_pi_apply _)

omit [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] in
private lemma assembleSinglePath_pathToSingleBlocks (r : ℕ) (hr : 0 < r) (ω : ℕ → Z) :
    assembleSinglePath r hr (pathToSingleBlocks r ω) = ω := by
  funext t
  simp only [assembleSinglePath, pathToSingleBlocks]
  congr 1; rw [mul_comm (t / r) r]; exact Nat.div_add_mod t r

omit [TopologicalSpace Z] [PolishSpace Z] [BorelSpace Z] in
private lemma map_pathToSingleBlocks_markovChainKernel (P : Kernel Z Z) [IsMarkovKernel P]
    (r : ℕ) (z : Z) :
    (P.markovChainKernel z).map (pathToSingleBlocks r) =
      markovChainLaw (singleBlockPathKernel P r z) (singleChainBlockKernel P r) := by
  rw [Kernel.markovChainKernel_apply]
  refine Measure.eq_markovChainLaw _ _ ?_ fun m ↦ ?_
  · rw [Measure.map_map (measurable_pi_apply 0) (measurable_pathToSingleBlocks r)]
    simp only [Function.comp_def, pathToSingleBlocks, zero_mul, zero_add, one_mul]
    rw [singleBlockPathKernel_apply, Kernel.markovChainKernel_apply]
  · set N := (m + 1) * r
    let g : (Fin (N + 1) → Z) → (Fin (m + 1) → (Fin r → Z) × Z) :=
      fun w j ↦ ((fun i : Fin r ↦ w ⟨j.1 * r + i.1, by
        have hj : j.1 ≤ m := Nat.lt_succ_iff.mp j.2
        calc j.1 * r + i.1 < j.1 * r + r := Nat.add_lt_add_left i.2 _
          _ = (j.1 + 1) * r := by ring
          _ ≤ (m + 1) * r := Nat.mul_le_mul_right r j.2
          _ < N + 1 := Nat.lt_succ_self _⟩), w ⟨(j.1 + 1) * r,
        Nat.lt_succ_of_le (Nat.mul_le_mul_right r j.2)⟩)
    let h : (ℕ → Z) → (Fin r → Z) × Z := fun ω ↦ ((fun i : Fin r ↦ ω i.1), ω r)
    have hg : Measurable g :=
      measurable_pi_iff.2 fun _ ↦
        (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have hh : Measurable h :=
      (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _).prodMk (measurable_pi_apply r)
    have hpre_eq : (fun ω : ℕ → Z ↦
        ((fun j : Fin (m + 1) ↦ pathToSingleBlocks r ω j.1), pathToSingleBlocks r ω (m + 1))) =
        Prod.map g h ∘ (fun ω : ℕ → Z ↦ ((fun k : Fin (N + 1) ↦ ω k.1), (shift Z)^[N] ω)) := by
      funext ω
      dsimp only [Function.comp_apply, Prod.map, pathToSingleBlocks, g, h, N]
      simp only [shift_iterate_apply]
      exact Prod.ext rfl
        (Prod.ext (funext fun i ↦ congrArg ω (add_comm _ _)) (congrArg ω (by ring)))
    have hpref_eq : (fun ω : ℕ → Z ↦ fun j : Fin (m + 1) ↦ pathToSingleBlocks r ω j.1) =
        g ∘ (fun ω : ℕ → Z ↦ fun k : Fin (N + 1) ↦ ω k.1) := rfl
    have hk_eq : ∀ w : Fin (N + 1) → Z,
        ((P.markovChainKernel.comap (fun w : Fin (N + 1) → Z ↦ w (Fin.last N))
          (measurable_pi_apply _)) w).map h =
          ((singleChainBlockKernel P r).comap
            (fun v : Fin (m + 1) → (Fin r → Z) × Z ↦ v (Fin.last m))
            (measurable_pi_apply _)) (g w) := fun w ↦ by
      rw [Kernel.comap_apply, Kernel.comap_apply, singleChainBlockKernel, Kernel.comap_apply,
        singleBlockPathKernel_apply]
      have hlast : w (Fin.last N) = (g w (Fin.last m)).2 := congrArg w (Fin.ext rfl)
      rw [hlast]
    have hpair_m : Measurable fun ω : ℕ → Z ↦
        ((fun k : Fin (N + 1) ↦ ω k.1), (shift Z)^[N] ω) :=
      (measurable_pi_iff.2 fun k ↦ measurable_pi_apply k.1).prodMk (measurable_shift_iterate N)
    rw [Measure.map_map (by fun_prop) (measurable_pathToSingleBlocks r),
      Measure.map_map (by fun_prop) (measurable_pathToSingleBlocks r),
      show ((fun x : ℕ → (Fin r → Z) × Z ↦
          ((fun i : Fin (m + 1) ↦ x i.1), x (m + 1))) ∘ pathToSingleBlocks r) =
        fun ω ↦ ((fun j : Fin (m + 1) ↦ pathToSingleBlocks r ω j.1),
          pathToSingleBlocks r ω (m + 1)) from rfl,
      show ((fun x : ℕ → (Fin r → Z) × Z ↦ fun i : Fin (m + 1) ↦ x i.1) ∘
          pathToSingleBlocks r) =
        fun ω j ↦ pathToSingleBlocks r ω j.1 from rfl,
      hpre_eq, hpref_eq, ← Measure.map_map (hg.prodMap hh) hpair_m,
      ← Measure.map_map hg (by fun_prop),
      Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd (Measure.dirac z) P N,
      map_prodMap_compProd _ _ ((singleChainBlockKernel P r).comap
        (fun w : Fin (m + 1) → (Fin r → Z) × Z ↦ w (Fin.last m)) (measurable_pi_apply _))
        hg hh hk_eq]

private lemma blockSeqKernel_map_left (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) (p : Z × Z) :
    (blockSeqKernel P r p).map (fun X m ↦ ((X m).1.1, (X m).2.1)) =
      markovChainLaw (singleBlockPathKernel P r p.1) (singleChainBlockKernel P r) := by
  rw [blockSeqKernel_apply]
  have hmap := Measure.markovChainLaw_map_comp (blockStepKernel P r p) (blockChainKernel P r)
    (singleChainBlockKernel P r) (f := fun x : BlockPair Z r ↦ (x.1.1, x.2.1))
    (by fun_prop) fun x ↦ by
      rw [blockChainKernel_apply, blockStepKernel_map_left, singleChainBlockKernel,
        Kernel.comap_apply]
  rwa [blockStepKernel_map_left] at hmap

private lemma blockSeqKernel_map_right (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) (p : Z × Z) :
    (blockSeqKernel P r p).map (fun X m ↦ ((X m).1.2, (X m).2.2)) =
      markovChainLaw (singleBlockPathKernel P r p.2) (singleChainBlockKernel P r) := by
  rw [blockSeqKernel_apply]
  have hmap := Measure.markovChainLaw_map_comp (blockStepKernel P r p) (blockChainKernel P r)
    (singleChainBlockKernel P r) (f := fun x : BlockPair Z r ↦ (x.1.2, x.2.2))
    (by fun_prop) fun x ↦ by
      rw [blockChainKernel_apply, blockStepKernel_map_right, singleChainBlockKernel,
        Kernel.comap_apply]
  rwa [blockStepKernel_map_right] at hmap

/-- The left marginal of `coalescentCouplingKernel P r hr (z, z')` is `P.markovChainKernel z`. -/
@[simp]
theorem coalescentCouplingKernel_fst (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) (hr : 0 < r)
    (p : Z × Z) :
    (coalescentCouplingKernel P r hr p).fst = P.markovChainKernel p.1 := by
  rw [coalescentCouplingKernel_apply, Measure.fst,
    Measure.map_map measurable_fst (measurable_assembleCoupledPaths r hr),
    show Prod.fst ∘ assembleCoupledPaths (Z := Z) r hr =
      assembleSinglePath r hr ∘ fun X m ↦ ((X m).1.1, (X m).2.1) from rfl,
    ← Measure.map_map (measurable_assembleSinglePath r hr) (by fun_prop),
    blockSeqKernel_map_left, ← map_pathToSingleBlocks_markovChainKernel P r p.1,
    Measure.map_map (measurable_assembleSinglePath r hr) (measurable_pathToSingleBlocks r),
    show assembleSinglePath (Z := Z) r hr ∘ pathToSingleBlocks r = id from
      funext (assembleSinglePath_pathToSingleBlocks r hr),
    Measure.map_id]

/-- The right marginal of `coalescentCouplingKernel P r hr (z, z')` is
`P.markovChainKernel z'`. -/
@[simp]
theorem coalescentCouplingKernel_snd (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) (hr : 0 < r)
    (p : Z × Z) :
    (coalescentCouplingKernel P r hr p).snd = P.markovChainKernel p.2 := by
  rw [coalescentCouplingKernel_apply, Measure.snd,
    Measure.map_map measurable_snd (measurable_assembleCoupledPaths r hr),
    show Prod.snd ∘ assembleCoupledPaths (Z := Z) r hr =
      assembleSinglePath r hr ∘ fun X m ↦ ((X m).1.2, (X m).2.2) from rfl,
    ← Measure.map_map (measurable_assembleSinglePath r hr) (by fun_prop),
    blockSeqKernel_map_right, ← map_pathToSingleBlocks_markovChainKernel P r p.2,
    Measure.map_map (measurable_assembleSinglePath r hr) (measurable_pathToSingleBlocks r),
    show assembleSinglePath (Z := Z) r hr ∘ pathToSingleBlocks r = id from
      funext (assembleSinglePath_pathToSingleBlocks r hr),
    Measure.map_id]

/-- `coalescentCouplingKernel P r hr (z, z')` is a coupling of `P.markovChainKernel z` and
`P.markovChainKernel z'`. -/
theorem coalescentCouplingKernel_isCoupling (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ)
    (hr : 0 < r) (p : Z × Z) :
    IsCoupling (coalescentCouplingKernel P r hr p)
      (P.markovChainKernel p.1) (P.markovChainKernel p.2) :=
  ⟨coalescentCouplingKernel_fst P r hr p, coalescentCouplingKernel_snd P r hr p⟩

/-- Boundary sequence `(X m).2` under `blockSeqKernel P r p` is a Markov chain with transition
kernel `maxStepKernel (P ^ r)`. -/
theorem blockSeqKernel_map_boundary (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ) (p : Z × Z) :
    (blockSeqKernel P r p).map (fun X m ↦ (X m).2) =
      markovChainLaw (maxStepKernel (P ^ r) p) (maxStepKernel (P ^ r)) := by
  rw [blockSeqKernel_apply]
  have hmap := Measure.markovChainLaw_map_comp (blockStepKernel P r p) (blockChainKernel P r)
    (maxStepKernel (P ^ r)) measurable_snd fun x ↦ by
      rw [blockChainKernel_apply, blockStepKernel_map_snd]
  rwa [blockStepKernel_map_snd] at hmap

end PathCoupling

/-! ### 5. Synchronous Invariance, Geometric Tail Bound, and Coupling Existence -/

section TailAndSync

variable {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]

private lemma measurableSet_forall {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {P : ι → α → Prop} (hP : ∀ i, MeasurableSet {x | P i x}) :
    MeasurableSet {x | ∀ i, P i x} := by
  rw [show {x | ∀ i, P i x} = ⋂ i, {x | P i x} by ext x; simp]
  exact MeasurableSet.iInter hP

private lemma singleBlockPathKernel_ae_eval_zero (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ)
    (hr : 0 < r) (z : Z) :
    ∀ᵐ b ∂singleBlockPathKernel P r z, b.1 ⟨0, hr⟩ = z := by
  rw [singleBlockPathKernel_apply]
  have hm : MeasurableSet {b : (Fin r → Z) × Z | b.1 ⟨0, hr⟩ = z} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  rw [ae_map_iff (by fun_prop) hm, Kernel.markovChainKernel_apply]
  exact markovChainLaw_dirac_ae_apply_zero P z

private lemma blockStepKernel_ae_eval_zero (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ)
    (hr : 0 < r) (p : Z × Z) :
    ∀ᵐ x ∂blockStepKernel P r p, x.1.1 ⟨0, hr⟩ = p.1 ∧ x.1.2 ⟨0, hr⟩ = p.2 := by
  have hm1 : MeasurableSet {b : (Fin r → Z) × Z | b.1 ⟨0, hr⟩ = p.1} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have hm2 : MeasurableSet {b : (Fin r → Z) × Z | b.1 ⟨0, hr⟩ = p.2} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have h1 := singleBlockPathKernel_ae_eval_zero P r hr p.1
  have h2 := singleBlockPathKernel_ae_eval_zero P r hr p.2
  rw [← blockStepKernel_map_left P r p, ae_map_iff (by fun_prop) hm1] at h1
  rw [← blockStepKernel_map_right P r p, ae_map_iff (by fun_prop) hm2] at h2
  exact h1.and h2

private lemma blockSeqKernel_ae_sync_step (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ)
    (p : Z × Z) (s : ℕ) :
    ∀ᵐ X ∂blockSeqKernel P r p,
      (X s).2.1 = (X s).2.2 → (X (s + 1)).1.1 = (X (s + 1)).1.2 ∧
        (X (s + 1)).2.1 = (X (s + 1)).2.2 := by
  have hR : MeasurableSet {q : BlockPair Z r × BlockPair Z r |
      q.1.2.1 = q.1.2.2 → q.2.1.1 = q.2.1.2 ∧ q.2.2.1 = q.2.2.2} :=
    measurableSet_imp (measurableSet_eq_fun (by fun_prop) (by fun_prop))
      (measurableSet_and (measurableSet_eq_fun (by fun_prop) (by fun_prop))
        (measurableSet_eq_fun (by fun_prop) (by fun_prop)))
  have hm : Measurable (fun X : ℕ → BlockPair Z r ↦ (X s, X (s + 1))) :=
    (measurable_pi_apply s).prodMk (measurable_pi_apply (s + 1))
  rw [← ae_map_iff hm.aemeasurable hR, blockSeqKernel_apply,
    markovChainLaw_map_pair_succ (blockStepKernel P r p) (blockChainKernel P r) s]
  refine Measure.ae_compProd_of_ae_ae hR (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [blockChainKernel_apply]
  by_cases hx : x.2.1 = x.2.2
  · rw [show x.2 = (x.2.1, x.2.1) from Prod.ext rfl hx.symm]
    filter_upwards [blockStepKernel_ae_eq_self P r x.2.1] with x' hx' _
    exact hx'
  · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hx

private lemma blockSeqKernel_ae_eval_zero_step (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ)
    (hr : 0 < r) (p : Z × Z) (s : ℕ) :
    ∀ᵐ X ∂blockSeqKernel P r p,
      (X (s + 1)).1.1 ⟨0, hr⟩ = (X s).2.1 ∧ (X (s + 1)).1.2 ⟨0, hr⟩ = (X s).2.2 := by
  have hR : MeasurableSet {q : BlockPair Z r × BlockPair Z r |
      q.2.1.1 ⟨0, hr⟩ = q.1.2.1 ∧ q.2.1.2 ⟨0, hr⟩ = q.1.2.2} :=
    measurableSet_and (measurableSet_eq_fun (by fun_prop) (by fun_prop))
      (measurableSet_eq_fun (by fun_prop) (by fun_prop))
  have hm : Measurable (fun X : ℕ → BlockPair Z r ↦ (X s, X (s + 1))) :=
    (measurable_pi_apply s).prodMk (measurable_pi_apply (s + 1))
  rw [← ae_map_iff hm.aemeasurable hR, blockSeqKernel_apply,
    markovChainLaw_map_pair_succ (blockStepKernel P r p) (blockChainKernel P r) s]
  refine Measure.ae_compProd_of_ae_ae hR (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [blockChainKernel_apply]
  exact blockStepKernel_ae_eval_zero P r hr x.2

private lemma blockSeqKernel_ae_good (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ)
    (hr : 0 < r) (p : Z × Z) :
    ∀ᵐ X ∂blockSeqKernel P r p,
      ((X 0).1.1 ⟨0, hr⟩ = p.1 ∧ (X 0).1.2 ⟨0, hr⟩ = p.2) ∧
      (p.1 = p.2 → (X 0).1.1 = (X 0).1.2 ∧ (X 0).2.1 = (X 0).2.2) ∧
      (∀ s : ℕ, (X s).2.1 = (X s).2.2 →
        (X (s + 1)).1.1 = (X (s + 1)).1.2 ∧ (X (s + 1)).2.1 = (X (s + 1)).2.2) ∧
      (∀ s : ℕ, (X (s + 1)).1.1 ⟨0, hr⟩ = (X s).2.1 ∧
        (X (s + 1)).1.2 ⟨0, hr⟩ = (X s).2.2) := by
  have hmap0 : (blockSeqKernel P r p).map (fun X : ℕ → BlockPair Z r ↦ X 0) =
      blockStepKernel P r p := by rw [blockSeqKernel_apply, markovChainLaw_map_eval_zero]
  have h0_eval : ∀ᵐ X ∂blockSeqKernel P r p,
      (X 0).1.1 ⟨0, hr⟩ = p.1 ∧ (X 0).1.2 ⟨0, hr⟩ = p.2 := by
    have hS : MeasurableSet {x : BlockPair Z r | x.1.1 ⟨0, hr⟩ = p.1 ∧ x.1.2 ⟨0, hr⟩ = p.2} :=
      measurableSet_and (measurableSet_eq_fun (by fun_prop) measurable_const)
        (measurableSet_eq_fun (by fun_prop) measurable_const)
    have hae := blockStepKernel_ae_eval_zero P r hr p
    rw [← hmap0] at hae
    exact (ae_map_iff (measurable_pi_apply 0).aemeasurable hS).mp hae
  have h0_self : ∀ᵐ X ∂blockSeqKernel P r p,
      p.1 = p.2 → (X 0).1.1 = (X 0).1.2 ∧ (X 0).2.1 = (X 0).2.2 := by
    by_cases hp : p.1 = p.2
    · have hS : MeasurableSet {x : BlockPair Z r | x.1.1 = x.1.2 ∧ x.2.1 = x.2.2} :=
        measurableSet_and (measurableSet_eq_fun (by fun_prop) (by fun_prop))
          (measurableSet_eq_fun (by fun_prop) (by fun_prop))
      have hae : ∀ᵐ x ∂blockStepKernel P r p, x.1.1 = x.1.2 ∧ x.2.1 = x.2.2 := by
        rw [show p = (p.1, p.1) from Prod.ext rfl hp.symm]
        exact blockStepKernel_ae_eq_self P r p.1
      rw [← hmap0] at hae
      filter_upwards [(ae_map_iff (measurable_pi_apply 0).aemeasurable hS).mp hae] with X hX _
      exact hX
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hp
  have hsync : ∀ᵐ X ∂blockSeqKernel P r p, ∀ s : ℕ, (X s).2.1 = (X s).2.2 →
      (X (s + 1)).1.1 = (X (s + 1)).1.2 ∧ (X (s + 1)).2.1 = (X (s + 1)).2.2 :=
    ae_all_iff.mpr fun s ↦ blockSeqKernel_ae_sync_step P r p s
  have hzero : ∀ᵐ X ∂blockSeqKernel P r p, ∀ s : ℕ,
      (X (s + 1)).1.1 ⟨0, hr⟩ = (X s).2.1 ∧ (X (s + 1)).1.2 ⟨0, hr⟩ = (X s).2.2 :=
    ae_all_iff.mpr fun s ↦ blockSeqKernel_ae_eval_zero_step P r hr p s
  exact h0_eval.and (h0_self.and (hsync.and hzero))

omit [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] in
private lemma block_sync_propagation {r : ℕ} {X : ℕ → ((Fin r → Z) × (Fin r → Z)) × (Z × Z)}
    (hsync : ∀ s : ℕ, (X s).2.1 = (X s).2.2 →
      (X (s + 1)).1.1 = (X (s + 1)).1.2 ∧ (X (s + 1)).2.1 = (X (s + 1)).2.2)
    {m : ℕ} (hm : (X m).2.1 = (X m).2.2) :
    ∀ k ≥ m + 1, (X k).1.1 = (X k).1.2 ∧ (X k).2.1 = (X k).2.2 := by
  intro k hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction n with
  | zero => simpa using hsync m hm
  | succ n ih =>
    have hprev := ih (by omega)
    rw [show m + 1 + (n + 1) = (m + 1 + n) + 1 by ring]
    exact hsync (m + 1 + n) hprev.2

private lemma measurableSet_tailEvent (m : ℕ) :
    MeasurableSet {ω : (ℕ → Z) × (ℕ → Z) | ∃ k ≥ m, ω.1 k ≠ ω.2 k} := by
  rw [show {ω : (ℕ → Z) × (ℕ → Z) | ∃ k ≥ m, ω.1 k ≠ ω.2 k} =
      ⋃ k : ℕ, ⋃ (_ : m ≤ k), {ω : (ℕ → Z) × (ℕ → Z) | ω.1 k ≠ ω.2 k} by ext ω; simp]
  exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
    (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl

/-- Synchronous coupling invariance at block boundaries: almost surely under
`coalescentCouplingKernel P r hr (z, z')`, once `ω.1 (j * r) = ω.2 (j * r)` at any block boundary
`j * r`, the two paths agree identically for all `k ≥ j * r`. -/
theorem coalescentCouplingKernel_ae_sync (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ)
    (hr : 0 < r) (p : Z × Z) :
    ∀ᵐ ω ∂coalescentCouplingKernel P r hr p,
      ∀ j : ℕ, ω.1 (j * r) = ω.2 (j * r) → ∀ k ≥ j * r, ω.1 k = ω.2 k := by
  have hset : MeasurableSet {ω : (ℕ → Z) × (ℕ → Z) |
      ∀ j : ℕ, ω.1 (j * r) = ω.2 (j * r) → ∀ k ≥ j * r, ω.1 k = ω.2 k} := by
    refine measurableSet_forall fun j ↦
      measurableSet_imp (measurableSet_eq_fun (by fun_prop) (by fun_prop)) ?_
    refine measurableSet_forall fun k ↦ measurableSet_imp ?_
      (measurableSet_eq_fun (by fun_prop) (by fun_prop))
    by_cases hjk : j * r ≤ k <;> simp [hjk]
  rw [coalescentCouplingKernel_apply,
    ae_map_iff (measurable_assembleCoupledPaths r hr).aemeasurable hset]
  filter_upwards [blockSeqKernel_ae_good P r hr p] with
    X ⟨h0_eval, h0_self, hsync, hzero⟩ j hj k hk
  have hk_div : j ≤ k / r := (Nat.le_div_iff_mul_le hr).mpr hk
  simp only [assembleCoupledPaths] at hj ⊢
  have hblk_j : (X j).1.1 ⟨0, hr⟩ = (X j).1.2 ⟨0, hr⟩ := by
    convert hj using 2 <;> simp [Nat.mul_div_left j hr, Nat.mul_mod_left j r]
  cases j with
  | zero =>
    have hp : p.1 = p.2 := by rw [← h0_eval.1, ← h0_eval.2]; exact hblk_j
    have h0 := h0_self hp
    have hblk_all : ∀ q : ℕ, (X q).1.1 = (X q).1.2 := by
      intro q; cases q with
      | zero => exact h0.1
      | succ q => exact (block_sync_propagation hsync h0.2 (q + 1) (by omega)).1
    rw [hblk_all (k / r)]
  | succ m =>
    have hm_eq : (X m).2.1 = (X m).2.2 := by
      rw [← (hzero m).1, ← (hzero m).2]; exact hblk_j
    rw [(block_sync_propagation hsync hm_eq (k / r) hk_div).1]

/-- Started on the diagonal `(z, z)`, the two paths under `coalescentCouplingKernel P r hr (z, z)`
agree identically for all `k : ℕ` almost surely. -/
theorem coalescentCouplingKernel_ae_sync_self (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ)
    (hr : 0 < r) (z : Z) :
    ∀ᵐ ω ∂coalescentCouplingKernel P r hr (z, z), ∀ k : ℕ, ω.1 k = ω.2 k := by
  have hset : MeasurableSet {ω : (ℕ → Z) × (ℕ → Z) | ∀ k : ℕ, ω.1 k = ω.2 k} :=
    measurableSet_forall fun k ↦ measurableSet_eq_fun (by fun_prop) (by fun_prop)
  rw [coalescentCouplingKernel_apply,
    ae_map_iff (measurable_assembleCoupledPaths r hr).aemeasurable hset]
  filter_upwards [blockSeqKernel_ae_good P r hr (z, z)] with X ⟨_, h0_self, hsync, _⟩ k
  have h0 := h0_self rfl
  simp only [assembleCoupledPaths]
  cases hq : k / r with
  | zero => rw [h0.1]
  | succ q => rw [(block_sync_propagation hsync h0.2 (q + 1) (by omega)).1]

private lemma blockSeqKernel_boundary_ne_le (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ)
    (htv : ∀ z z' : Z, tvDist ((P ^ r) z) ((P ^ r) z') ≤ 1) (p : Z × Z) (j : ℕ) :
    blockSeqKernel P r p {X | (X j).2.1 ≠ (X j).2.2} ≤
      (2⁻¹ : ℝ≥0∞) ^ (j + 1) * (by classical exact if p.1 = p.2 then 0 else 1) := by
  classical
  induction j with
  | zero =>
    have hm0 : Measurable (fun X : ℕ → BlockPair Z r ↦ X 0) := measurable_pi_apply 0
    have hpre : {X : ℕ → BlockPair Z r | (X 0).2.1 ≠ (X 0).2.2} =
        (Prod.snd ∘ fun X : ℕ → BlockPair Z r ↦ X 0) ⁻¹' (Set.diagonal Z)ᶜ := rfl
    rw [hpre, ← Measure.map_apply (measurable_snd.comp hm0) measurableSet_diagonal.compl,
      ← Measure.map_map measurable_snd hm0, blockSeqKernel_apply, markovChainLaw_map_eval_zero,
      blockStepKernel_map_snd]
    by_cases hp : p.1 = p.2
    · have hpair : p = (p.1, p.1) := Prod.ext rfl hp.symm
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h, mul_zero, hpair,
        maxStepKernel_compl_diagonal_self]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp, pow_one, mul_one]
      exact maxStepKernel_compl_diagonal_le (P ^ r) (htv p.1 p.2)
  | succ j ih =>
    have hbdry : Measurable (fun (X : ℕ → BlockPair Z r) (m : ℕ) ↦ (X m).2) := by fun_prop
    have hmeas : MeasurableSet
        ((fun b : ℕ → Z × Z ↦ b (j + 1)) ⁻¹' (Set.diagonal Z)ᶜ) :=
      measurableSet_diagonal.compl.preimage (measurable_pi_apply (j + 1))
    have heval : blockSeqKernel P r p {X | (X (j + 1)).2.1 ≠ (X (j + 1)).2.2} =
        ((blockSeqKernel P r p).map (fun X m ↦ (X m).2))
          ((fun b : ℕ → Z × Z ↦ b (j + 1)) ⁻¹' (Set.diagonal Z)ᶜ) := by
      rw [Measure.map_apply hbdry hmeas]; rfl
    have hstep_meas : ((blockSeqKernel P r p).map (fun X m ↦ (X m).2))
        ((fun b : ℕ → Z × Z ↦ b (j + 1)) ⁻¹' (Set.diagonal Z)ᶜ) =
        ∫⁻ q, maxStepKernel (P ^ r) q (Set.diagonal Z)ᶜ
          ∂((blockSeqKernel P r p).map (fun X ↦ (X j).2)) := by
      rw [blockSeqKernel_map_boundary,
        ← Measure.map_apply (measurable_pi_apply (j + 1)) measurableSet_diagonal.compl,
        markovChainLaw_map_eval_succ,
        Measure.bind_apply measurableSet_diagonal.compl (Kernel.aemeasurable _),
        ← blockSeqKernel_map_boundary, Measure.map_map (measurable_pi_apply j) hbdry]; rfl
    have hpt : ∀ q : Z × Z, maxStepKernel (P ^ r) q (Set.diagonal Z)ᶜ ≤
        (Set.diagonal Z)ᶜ.indicator (fun _ ↦ (2⁻¹ : ℝ≥0∞)) q := fun q ↦ by
      by_cases hq : q ∈ Set.diagonal Z
      · rw [show q = (q.1, q.1) from Prod.ext rfl hq.symm, maxStepKernel_compl_diagonal_self]
        exact zero_le
      · rw [Set.indicator_of_mem hq]; exact maxStepKernel_compl_diagonal_le (P ^ r) (htv q.1 q.2)
    rw [heval, hstep_meas]
    calc ∫⁻ q, maxStepKernel (P ^ r) q (Set.diagonal Z)ᶜ
          ∂((blockSeqKernel P r p).map (fun X ↦ (X j).2))
        ≤ ∫⁻ q, (Set.diagonal Z)ᶜ.indicator (fun _ ↦ (2⁻¹ : ℝ≥0∞)) q
            ∂((blockSeqKernel P r p).map (fun X ↦ (X j).2)) := lintegral_mono hpt
      _ = 2⁻¹ * ((blockSeqKernel P r p).map (fun X ↦ (X j).2)) (Set.diagonal Z)ᶜ := by
          rw [lintegral_indicator measurableSet_diagonal.compl, setLIntegral_const]
      _ = 2⁻¹ * blockSeqKernel P r p {X | (X j).2.1 ≠ (X j).2.2} := by
          rw [Measure.map_apply (by fun_prop) measurableSet_diagonal.compl]; rfl
      _ ≤ 2⁻¹ * ((2⁻¹ : ℝ≥0∞) ^ (j + 1) * (if p.1 = p.2 then 0 else 1)) :=
          mul_le_mul_of_nonneg_left ih zero_le
      _ = (2⁻¹ : ℝ≥0∞) ^ (j + 1 + 1) * (if p.1 = p.2 then 0 else 1) := by
          rw [pow_succ', pow_succ']; ring

/-- Block-boundary geometric tail bound: for any `j : ℕ`, the probability that the two coupled
paths differ at some time `k ≥ j * r` is at most `(2⁻¹) ^ j * 1_{z ≠ z'}`. -/
theorem coalescentCouplingKernel_tail_block (P : Kernel Z Z) [IsMarkovKernel P] (r : ℕ)
    (hr : 0 < r) (htv : ∀ z z' : Z, tvDist ((P ^ r) z) ((P ^ r) z') ≤ 1)
    (p : Z × Z) (j : ℕ) :
    coalescentCouplingKernel P r hr p {ω | ∃ k ≥ j * r, ω.1 k ≠ ω.2 k} ≤
      (2⁻¹ : ℝ≥0∞) ^ j * (by classical exact if p.1 = p.2 then 0 else 1) := by
  classical
  by_cases hp : p.1 = p.2
  · have hsync0 : coalescentCouplingKernel P r hr (p.1, p.1)
        {ω : (ℕ → Z) × (ℕ → Z) | ¬ ∀ k : ℕ, ω.1 k = ω.2 k} = 0 :=
      ae_iff.mp (coalescentCouplingKernel_ae_sync_self P r hr p.1)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h, mul_zero,
      show p = (p.1, p.1) from Prod.ext rfl hp.symm]
    have hsub : {ω : (ℕ → Z) × (ℕ → Z) | ∃ k ≥ j * r, ω.1 k ≠ ω.2 k} ⊆
        {ω | ¬ ∀ k : ℕ, ω.1 k = ω.2 k} := fun _ ⟨k, _, hk⟩ h ↦ hk (h k)
    exact le_of_eq (measure_mono_null hsub hsync0)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp, mul_one]
    cases j with
    | zero => rw [pow_zero]; exact prob_le_one
    | succ m =>
      rw [coalescentCouplingKernel_apply,
        Measure.map_apply (measurable_assembleCoupledPaths r hr)
          (measurableSet_tailEvent ((m + 1) * r))]
      have hae : ∀ᵐ X ∂blockSeqKernel P r p,
          X ∈ (assembleCoupledPaths r hr) ⁻¹' {ω | ∃ k ≥ (m + 1) * r, ω.1 k ≠ ω.2 k} →
            X ∈ {X : ℕ → BlockPair Z r | (X m).2.1 ≠ (X m).2.2} := by
        filter_upwards [blockSeqKernel_ae_good P r hr p] with X ⟨_, _, hsync, _⟩ ⟨k, hk, hne⟩ hEq
        have hblk := (block_sync_propagation hsync hEq (k / r)
          ((Nat.le_div_iff_mul_le hr).mpr hk)).1
        apply hne; simp only [assembleCoupledPaths]; rw [hblk]
      have hbd := blockSeqKernel_boundary_ne_le P r htv p m
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp, mul_one] at hbd
      exact (measure_mono_ae hae).trans hbd

/-- Geometric tail bound in `ℝ≥0∞` under `MarkovNoiseAssumptions`. -/
theorem coalescentCouplingKernel_tail_ennreal {d : ℕ} {P : Kernel Z Z} [IsMarkovKernel P]
    {π : Measure Z} [IsProbabilityMeasure π] {ξ : Z → EuclideanSpace ℝ (Fin d)}
    {C_Z ρ b : ℝ} (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (p : Z × Z) (k : ℕ) :
    coalescentCouplingKernel P (couplingBlockLength C_Z ρ) (couplingBlockLength_pos C_Z ρ) p
        {ω | ∃ j ≥ k, ω.1 j ≠ ω.2 j} ≤
      ENNReal.ofReal (couplingConst * couplingRate C_Z ρ ^ k *
        (by classical exact if p.1 = p.2 then 0 else 1)) := by
  classical
  set r := couplingBlockLength C_Z ρ
  have hr := couplingBlockLength_pos C_Z ρ
  have hsub : {ω : (ℕ → Z) × (ℕ → Z) | ∃ j ≥ k, ω.1 j ≠ ω.2 j} ⊆
      {ω : (ℕ → Z) × (ℕ → Z) | ∃ j ≥ (k / r) * r, ω.1 j ≠ ω.2 j} :=
    fun _ ⟨j, hj, hne⟩ ↦ ⟨j, (Nat.div_mul_le_self k r).trans hj, hne⟩
  have hblk := (measure_mono hsub).trans (coalescentCouplingKernel_tail_block P r hr
    (tvDist_pow_couplingBlockLength_le hnoise) p (k / r))
  split_ifs at hblk ⊢ with hp
  · simpa only [mul_zero, ENNReal.ofReal_zero] using hblk
  · rw [mul_one] at hblk ⊢
    refine hblk.trans ?_
    have hpow : (2⁻¹ : ℝ≥0∞) ^ (k / r) = ENNReal.ofReal ((2⁻¹ : ℝ) ^ (k / r)) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat]
    rw [hpow]
    exact ENNReal.ofReal_le_ofReal (half_pow_div_couplingBlockLength_le C_Z ρ k)

/-- Geometric tail bound in `ℝ` (`Measure.real`) under `MarkovNoiseAssumptions`. -/
theorem coalescentCouplingKernel_tail_real {d : ℕ} {P : Kernel Z Z} [IsMarkovKernel P]
    {π : Measure Z} [IsProbabilityMeasure π] {ξ : Z → EuclideanSpace ℝ (Fin d)}
    {C_Z ρ b : ℝ} (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (p : Z × Z) (k : ℕ) :
    (coalescentCouplingKernel P (couplingBlockLength C_Z ρ)
        (couplingBlockLength_pos C_Z ρ) p).real {ω | ∃ j ≥ k, ω.1 j ≠ ω.2 j} ≤
      couplingConst * couplingRate C_Z ρ ^ k *
        (by classical exact if p.1 = p.2 then 0 else 1) := by
  classical
  have hnn : 0 ≤ couplingConst * couplingRate C_Z ρ ^ k * (if p.1 = p.2 then 0 else 1) := by
    have hrate := (couplingRate_mem_Ioo C_Z ρ).1.le
    rw [couplingConst_def]
    split_ifs <;> positivity
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (coalescentCouplingKernel_tail_ennreal hnoise p k)
  rwa [ENNReal.toReal_ofReal hnn, ← measureReal_def] at hle

/-- Coalescence time `τ = inf {k ≥ 0 : Z_j = Z'_j for every j ≥ k}` in `ℕ∞`. -/
def coalescenceTime (ω : (ℕ → Z) × (ℕ → Z)) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : ∀ j ≥ k, ω.1 j = ω.2 j), (k : ℕ∞)

omit [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] in
theorem coalescenceTime_def (ω : (ℕ → Z) × (ℕ → Z)) :
    coalescenceTime ω = ⨅ (k : ℕ) (_ : ∀ j ≥ k, ω.1 j = ω.2 j), (k : ℕ∞) := by
  unfold coalescenceTime; rfl

omit [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] in
/-- Characterization of `{k < τ}`: `k < coalescenceTime ω` iff `∃ j ≥ k, ω.1 j ≠ ω.2 j`. -/
theorem lt_coalescenceTime_iff (ω : (ℕ → Z) × (ℕ → Z)) (k : ℕ) :
    (k : ℕ∞) < coalescenceTime ω ↔ ∃ j ≥ k, ω.1 j ≠ ω.2 j := by
  rw [coalescenceTime_def]
  constructor
  · intro hlt
    by_contra hnot
    push Not at hnot
    exact not_le_of_gt hlt (iInf₂_le k hnot)
  · rintro ⟨j, hj, hne⟩
    have hle : (k + 1 : ℕ∞) ≤ ⨅ (m : ℕ) (_ : ∀ i ≥ m, ω.1 i = ω.2 i), (m : ℕ∞) := by
      refine le_iInf₂ fun m hm ↦ Nat.cast_le.mpr ?_
      by_contra hnot
      exact hne (hm j (le_trans (Nat.le_of_lt_succ (lt_of_not_ge hnot)) hj))
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) hle

/-- Measurability of `coalescenceTime` on `(ℕ → Z) × (ℕ → Z)`. -/
theorem measurable_coalescenceTime :
    Measurable (coalescenceTime (Z := Z)) := by
  have hlt_meas : ∀ k : ℕ,
      MeasurableSet {ω : (ℕ → Z) × (ℕ → Z) | (k : ℕ∞) < coalescenceTime ω} := fun k ↦ by
    rw [show {ω : (ℕ → Z) × (ℕ → Z) | (k : ℕ∞) < coalescenceTime ω} =
        {ω : (ℕ → Z) × (ℕ → Z) | ∃ j ≥ k, ω.1 j ≠ ω.2 j} by
      ext ω; exact lt_coalescenceTime_iff ω k]
    exact measurableSet_tailEvent k
  have hpt : ∀ a : ℕ∞, MeasurableSet (coalescenceTime (Z := Z) ⁻¹' {a}) := by
    intro a
    rcases eq_or_ne a ⊤ with rfl | ha
    · have hset : coalescenceTime (Z := Z) ⁻¹' {⊤} =
          ⋂ k : ℕ, {ω : (ℕ → Z) × (ℕ → Z) | (k : ℕ∞) < coalescenceTime ω} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
        constructor
        · intro h k; rw [h]; exact WithTop.coe_lt_top k
        · intro h
          by_contra hne
          set τ := coalescenceTime ω
          lift τ to ℕ using hne with m
          exact absurd (h m) (by simp)
      rw [hset]
      exact MeasurableSet.iInter hlt_meas
    · lift a to ℕ using ha with k
      cases k with
      | zero =>
        have hset : coalescenceTime (Z := Z) ⁻¹' {((0 : ℕ) : ℕ∞)} =
            {ω : (ℕ → Z) × (ℕ → Z) | (0 : ℕ∞) < coalescenceTime ω}ᶜ := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff,
            Set.mem_ofPred_eq, not_lt, Nat.cast_zero, nonpos_iff_eq_zero]
        rw [hset]
        exact (hlt_meas 0).compl
      | succ k =>
        have hset : coalescenceTime (Z := Z) ⁻¹' {((k + 1 : ℕ) : ℕ∞)} =
            {ω : (ℕ → Z) × (ℕ → Z) | (k : ℕ∞) < coalescenceTime ω} ∩
              {ω : (ℕ → Z) × (ℕ → Z) | ((k + 1 : ℕ) : ℕ∞) < coalescenceTime ω}ᶜ := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
            Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
          constructor
          · intro h; rw [h]; exact ⟨by exact_mod_cast Nat.lt_succ_self k, le_rfl⟩
          · rintro ⟨hlt, hle⟩
            have hne : coalescenceTime ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
            set τ := coalescenceTime ω
            lift τ to ℕ using hne with m
            have hkm : k < m := by exact_mod_cast hlt
            have hmk : m ≤ k + 1 := by exact_mod_cast hle
            have heq : m = k + 1 := by omega
            simp [heq]
        rw [hset]
        exact (hlt_meas k).inter (hlt_meas (k + 1)).compl
  intro s _
  rw [show coalescenceTime (Z := Z) ⁻¹' s =
      ⋃ a ∈ s, coalescenceTime (Z := Z) ⁻¹' {a} by ext ω; simp]
  exact MeasurableSet.biUnion s.to_countable fun a _ ↦ hpt a

/-- Coalescence-time tail bound under `MarkovNoiseAssumptions`. -/
theorem coalescentCouplingKernel_coalescenceTime_tail_real {d : ℕ} {P : Kernel Z Z}
    [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (p : Z × Z) (k : ℕ) :
    (coalescentCouplingKernel P (couplingBlockLength C_Z ρ)
        (couplingBlockLength_pos C_Z ρ) p).real {ω | (k : ℕ∞) < coalescenceTime ω} ≤
      couplingConst * couplingRate C_Z ρ ^ k *
        (by classical exact if p.1 = p.2 then 0 else 1) := by
  rw [show {ω : (ℕ → Z) × (ℕ → Z) | (k : ℕ∞) < coalescenceTime ω} =
      {ω : (ℕ → Z) × (ℕ → Z) | ∃ j ≥ k, ω.1 j ≠ ω.2 j} by
    ext ω; exact lt_coalescenceTime_iff ω k]
  exact coalescentCouplingKernel_tail_real hnoise p k

/-- Existence of a measurable coalescent coupling kernel with constants `C_cpl, ρ_cpl` depending
only on `C_Z` and `ρ`, exact `P.markovChainKernel` marginals, synchronous coupling after meeting
at block boundaries, and the geometric coalescence-time tail bound. -/
theorem exists_coalescentCoupling {d : ℕ} {P : Kernel Z Z} [IsMarkovKernel P]
    {π : Measure Z} [IsProbabilityMeasure π] {ξ : Z → EuclideanSpace ℝ (Fin d)}
    {C_Z ρ b : ℝ} (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) :
    ∃ (κ : Kernel (Z × Z) ((ℕ → Z) × (ℕ → Z))),
      IsMarkovKernel κ ∧
      (∀ p : Z × Z, IsCoupling (κ p) (P.markovChainKernel p.1) (P.markovChainKernel p.2)) ∧
      (∀ p : Z × Z, ∀ᵐ ω ∂κ p,
        ∀ j : ℕ, ω.1 (j * couplingBlockLength C_Z ρ) = ω.2 (j * couplingBlockLength C_Z ρ) →
          ∀ k ≥ j * couplingBlockLength C_Z ρ, ω.1 k = ω.2 k) ∧
      (∀ (p : Z × Z) (k : ℕ),
        (κ p).real {ω | (k : ℕ∞) < coalescenceTime ω} ≤
          couplingConst * couplingRate C_Z ρ ^ k *
            (by classical exact if p.1 = p.2 then 0 else 1)) := by
  refine ⟨coalescentCouplingKernel P (couplingBlockLength C_Z ρ)
    (couplingBlockLength_pos C_Z ρ), inferInstance, ?_, ?_, ?_⟩
  · exact coalescentCouplingKernel_isCoupling P _ _
  · exact coalescentCouplingKernel_ae_sync P _ _
  · exact coalescentCouplingKernel_coalescenceTime_tail_real hnoise

end TailAndSync

end Papers.arxiv_2609_39144
