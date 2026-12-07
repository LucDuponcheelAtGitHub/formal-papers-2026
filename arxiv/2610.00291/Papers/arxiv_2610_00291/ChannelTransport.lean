module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xuening Wu, "When Information Is Not Enough: Accuracy-Constrained Thermodynamic Costs of Binary
Classification", arXiv:2610.00291 (v1), https://arxiv.org/abs/2610.00291v1. Original paper copyright
(c) 2026 Xuening Wu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Papers.arxiv_2610_00291.ObservationSetup
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Induced Channels, Bayes Risk, Target Mutual Information, and Sector Transport

Formalization of joint laws, induced binary source--memory channels, Hamming Bayes risk,
target mutual information $I(Y; M)$, conditional independence $M \perp Y \mid D$, sector-restricted
Wasserstein transport cost $\mathcal{W}_1(p_0, p_K) = q(K)$, and the feasibility sets
$\mathcal{F}_\varepsilon$, $\mathcal{G}_R$, and $R_D^Y(\varepsilon)$ from Sections 3 and 4.1 of
*When Information Is Not Enough:
Accuracy-Constrained Thermodynamic Costs of Binary Classification* (`arXiv:2610.00291v1`).

## Main declarations

- `jointTriplePMF`, `jointTriplePMF_apply`, `map_fst_jointTriplePMF`, `inducedSourceChannel`,
  `inducedSourceChannel_apply`, `toReal_inducedSourceChannel_false_true`,
  `toReal_inducedSourceChannel_true_true`, `map_fst_snd_snd_jointTriplePMF`.
- `decoderRisk`, `bayesRisk`, `bayesRisk_eq_half_sub_abs_encoderContrast`,
  `exists_decoder_bayesRisk`, `bayesRisk_nonneg`, `bayesRisk_le_half`, `bayesRiskKernel`,
  `bayesRisk_encoderChannel`, `bayesFloor_le_bayesRisk`, `bayesRisk_channelComplement`,
  `bayesRisk_bayesOptimalEncoder`.
- `targetMI`, `targetMI_eq_toReal_mutualInfoRV`, `targetMI_nonneg`, `targetMI_le_log_two`,
  `targetMI_eq`, `targetMI_encoderChannel`, `targetMI_channelComplement`,
  `log_two_sub_binEntropy_bayesRisk_le_targetMI`, `condMutualInfoRVReal_jointTriplePMF`.
- `SectorState`, `SectorState.equivProd`, `instFintypeSectorState`,
  `instMeasurableSpaceSectorState`, `instMeasurableSingletonClassSectorState`,
  `sectorEdist`, `instEMetricSpaceSectorState`, `resetSectorPMF`, `resetSectorMeasure`,
  `terminalSectorPMF`, `terminalSectorMeasure`,
  `wassersteinEDist_resetSectorMeasure_terminalSectorMeasure`,
  `wassersteinEDist_resetSectorMeasure_encoderChannel`.
- `taskFeasible`, `infoFeasible`, `minTargetInfo`, `taskFeasible_subset_infoFeasible`,
  `taskFeasible_nonempty_iff`.

## Source correspondence

In `main.tex` (`arXiv:2610.00291v1`):

- Section 3: `jointTriplePMF`, `decoderRisk`, `bayesRisk`, `targetMI`,
  `taskFeasible`, `infoFeasible`, `minTargetInfo`, `taskFeasible_subset_infoFeasible`,
  `SectorState`, `resetSectorMeasure`, `terminalSectorMeasure`, and Eq. (4)
  (`wassersteinEDist_resetSectorMeasure_terminalSectorMeasure`).
- Section 4.1: `inducedSourceChannel`,
  `bayesRisk_eq_half_sub_abs_encoderContrast`, Eq. (10) (`targetMI_eq`,
  `targetMI_encoderChannel`), and conditional independence $M \perp Y \mid D$
  (`condMutualInfoRVReal_jointTriplePMF`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2610_00291

section JointLawRiskAndInfo

variable {D : Type*}

private lemma toReal_uniformBool (b : Bool) : (PMF.uniformFintype Bool b).toReal = 1 / 2 := by
  rw [PMF.uniformFintype_apply, Fintype.card_bool, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  norm_num

private lemma bool_add_eq_sum (f : Bool → ℝ) : ∑ b : Bool, f b = f false + f true := by
  rw [Fintype.sum_bool, add_comm]

private lemma bool_add_eq_sum_ennreal (f : Bool → ℝ≥0∞) :
    ∑ b : Bool, f b = f false + f true := by
  rw [Fintype.sum_bool, add_comm]

/-- Joint law on `(Y, D, M) : Bool × D × Bool` induced by `PMF.uniformFintype Bool`, `W`, `K`. -/
def jointTriplePMF (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) :
    PMF (Bool × D × Bool) :=
  (PMF.uniformFintype Bool).bind fun y ↦ (W y).bind fun d ↦ (K d).map fun m ↦ (y, d, m)

/-- Definitional expansion of `jointTriplePMF`. -/
lemma jointTriplePMF_def (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) :
    jointTriplePMF W K =
      (PMF.uniformFintype Bool).bind fun y ↦ (W y).bind fun d ↦ (K d).map fun m ↦ (y, d, m) := by
  rfl

private lemma map_triple_apply [DecidableEq D] (K : DiscreteChannel D Bool) (y' y : Bool)
    (d' d : D) (m : Bool) :
    ((K d').map fun m' ↦ (y', d', m')) (y, d, m) =
      if y' = y ∧ d' = d then K d m else 0 := by
  rw [PMF.map_apply]
  by_cases hyd : y' = y ∧ d' = d
  · obtain ⟨rfl, rfl⟩ := hyd
    simp only [and_self, ↓reduceIte]
    rw [tsum_eq_single m] <;> [simp; exact fun m' hm' ↦ by simp [hm'.symm]]
  · simp only [hyd, ↓reduceIte]
    refine tsum_eq_zero_iff.mpr fun m' ↦ ?_
    have hne : (y, d, m) ≠ (y', d', m') := fun h ↦
      hyd ⟨(congrArg Prod.fst h).symm, (congrArg (fun z ↦ z.2.1) h).symm⟩
    simp [hne]

@[simp, grind =]
theorem jointTriplePMF_apply (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool)
    (y : Bool) (d : D) (m : Bool) :
    jointTriplePMF W K (y, d, m) = (2 : ℝ≥0∞)⁻¹ * W y d * K d m := by
  classical
  rw [jointTriplePMF_def, PMF.bind_apply]
  have hinner : ∀ y' : Bool,
      ((W y').bind fun d' ↦ (K d').map fun m' ↦ (y', d', m')) (y, d, m) =
        if y' = y then W y d * K d m else 0 := fun y' ↦ by
    rw [PMF.bind_apply]; simp_rw [map_triple_apply]
    by_cases hy : y' = y
    · subst hy; simp only [↓reduceIte, true_and]
      rw [tsum_eq_single d] <;> [simp; exact fun d' hd' ↦ by simp [hd']]
    · simp [hy]
  simp_rw [hinner]
  rw [tsum_eq_single y]
  · simp [PMF.uniformFintype_apply, Fintype.card_bool, mul_assoc]
  · intro y' hy'; simp [hy']

/-- First marginal of `jointTriplePMF W K` is `PMF.uniformFintype Bool`. -/
@[simp]
theorem map_fst_jointTriplePMF (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) :
    (jointTriplePMF W K).map Prod.fst = PMF.uniformFintype Bool := by
  rw [jointTriplePMF_def, PMF.map_bind]
  have hrow : (fun y : Bool ↦ ((W y).bind fun d ↦ (K d).map fun m ↦ (y, d, m)).map Prod.fst) =
      PMF.pure := funext fun y ↦ by
    rw [PMF.map_bind]
    have hinner : (fun d : D ↦ ((K d).map fun m ↦ (y, d, m)).map Prod.fst) =
        fun _ ↦ PMF.pure y := funext fun d ↦ by
      rw [PMF.map_comp, show Prod.fst ∘ (fun m : Bool ↦ (y, d, m)) = Function.const Bool y from rfl,
        PMF.map_const]
    rw [hinner, PMF.bind_const]
  rw [hrow, PMF.bind_pure]

/-- Induced binary source--memory channel $P(M \mid Y)$. -/
def inducedSourceChannel (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) :
    DiscreteChannel Bool Bool := fun y ↦ channelOutputPMF (W y) K

/-- Definitional expansion of `inducedSourceChannel`. -/
lemma inducedSourceChannel_def (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) :
    inducedSourceChannel W K = fun y ↦ channelOutputPMF (W y) K := by rfl

@[simp, grind =]
theorem inducedSourceChannel_apply (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool)
    (y : Bool) : inducedSourceChannel W K y = channelOutputPMF (W y) K := by rfl

/-- Real-valued transition probability of `inducedSourceChannel W K` on finite `D`. -/
theorem toReal_inducedSourceChannel_apply [Fintype D] (W : DiscreteChannel Bool D)
    (K : DiscreteChannel D Bool) (y m : Bool) :
    (inducedSourceChannel W K y m).toReal = ∑ d : D, (W y d).toReal * (K d m).toReal := by
  rw [inducedSourceChannel_apply, toReal_channelOutputPMF_apply]

/-- Induced crossover probability $a = P(M = 1 \mid Y = 0) = q - A$. -/
theorem toReal_inducedSourceChannel_false_true [Fintype D] (W : DiscreteChannel Bool D)
    (K : DiscreteChannel D Bool) :
    (inducedSourceChannel W K false true).toReal =
      encoderMass W (encoderProb K) - encoderContrast W (encoderProb K) := by
  rw [toReal_inducedSourceChannel_apply, encoderMass_sub_encoderContrast_eq]
  simp [encoderProb_def]

/-- Induced true-to-true probability $b = P(M = 1 \mid Y = 1) = q + A$. -/
theorem toReal_inducedSourceChannel_true_true [Fintype D] (W : DiscreteChannel Bool D)
    (K : DiscreteChannel D Bool) :
    (inducedSourceChannel W K true true).toReal =
      encoderMass W (encoderProb K) + encoderContrast W (encoderProb K) := by
  rw [toReal_inducedSourceChannel_apply, encoderMass_add_encoderContrast_eq]
  simp [encoderProb_def]

/-- Marginalizing `jointTriplePMF W K` onto `(Y, M)` yields
`channelJointPMF (PMF.uniformFintype Bool) (inducedSourceChannel W K)`. -/
theorem map_fst_snd_snd_jointTriplePMF (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) :
    (jointTriplePMF W K).map (fun z ↦ (z.1, z.2.2)) =
      channelJointPMF (PMF.uniformFintype Bool) (inducedSourceChannel W K) := by
  classical
  ext ⟨y, m⟩
  let e : (Bool × Bool) × D ≃ Bool × D × Bool :=
    ⟨fun p ↦ (p.1.1, p.2, p.1.2), fun z ↦ ((z.1, z.2.2), z.2.1),
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  rw [PMF.map_apply, ← e.tsum_eq, _root_.tsum_prod']
  trans ∑' p : Bool × Bool, if (y, m) = p then (2 : ℝ≥0∞)⁻¹ * ∑' d : D, W y d * K d m else 0
  · refine tsum_congr fun p ↦ ?_
    rcases p with ⟨py, pm⟩
    dsimp [e]
    by_cases hp : (y, m) = (py, pm)
    · cases hp
      simp only [↓reduceIte]
      simp_rw [jointTriplePMF_apply, mul_assoc]
      exact ENNReal.tsum_mul_left
    · simp [hp]
  · rw [tsum_eq_single (y, m)]
    · simp [channelJointPMF_apply, PMF.uniformFintype_apply, Fintype.card_bool,
        inducedSourceChannel_apply, channelOutputPMF_def, PMF.bind_apply]
    · intro p hp; simp [hp.symm]

/-- Hamming decoding risk $\mathbb{P}(g(M) \neq Y)$ under `jointTriplePMF W K`. -/
def decoderRisk (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool)
    (g : Bool → Bool) : ℝ :=
  let _ : MeasurableSpace D := ⊤
  (jointTriplePMF W K).toMeasure.real {z : Bool × D × Bool | g z.2.2 ≠ z.1}

/-- Definitional expansion of `decoderRisk`. -/
lemma decoderRisk_def (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool)
    (g : Bool → Bool) :
    decoderRisk W K g =
      let _ : MeasurableSpace D := ⊤
      (jointTriplePMF W K).toMeasure.real {z : Bool × D × Bool | g z.2.2 ≠ z.1} := by rfl

private lemma jointTriplePMF_real_preimage (instD : MeasurableSpace D) (W : DiscreteChannel Bool D)
    (K : DiscreteChannel D Bool) (g : Bool → Bool) :
    (jointTriplePMF W K).toMeasure.real {z : Bool × D × Bool | g z.2.2 ≠ z.1} =
      (channelJointPMF (PMF.uniformFintype Bool) (inducedSourceChannel W K)).toMeasure.real
        {p : Bool × Bool | g p.2 ≠ p.1} := by
  let π : Bool × D × Bool → Bool × Bool := fun z ↦ (z.1, z.2.2)
  have hπ : Measurable π := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hpre : {z : Bool × D × Bool | g z.2.2 ≠ z.1} =
      π ⁻¹' {p : Bool × Bool | g p.2 ≠ p.1} := by rfl
  rw [hpre, Measure.real, Measure.real, ← Measure.map_apply hπ MeasurableSet.of_discrete,
    PMF.toMeasure_map _ _ hπ, map_fst_snd_snd_jointTriplePMF]

/-- For any measurable structure on `D`, `decoderRisk W K g` equals the `toMeasure.real`
probability of `{z | g z.2.2 ≠ z.1}` under `jointTriplePMF W K`. -/
theorem decoderRisk_eq_measureReal [instD : MeasurableSpace D] (W : DiscreteChannel Bool D)
    (K : DiscreteChannel D Bool) (g : Bool → Bool) :
    decoderRisk W K g =
      (jointTriplePMF W K).toMeasure.real {z : Bool × D × Bool | g z.2.2 ≠ z.1} := by
  rw [decoderRisk_def]; dsimp only
  rw [jointTriplePMF_real_preimage ⊤ W K g, jointTriplePMF_real_preimage instD W K g]

/-- `decoderRisk W K g` expressed via `inducedSourceChannel W K` on `Bool × Bool`. -/
theorem decoderRisk_eq_sum_inducedSourceChannel (W : DiscreteChannel Bool D)
    (K : DiscreteChannel D Bool) (g : Bool → Bool) :
    decoderRisk W K g = ∑ p : Bool × Bool,
      if g p.2 ≠ p.1 then
        (channelJointPMF (PMF.uniformFintype Bool) (inducedSourceChannel W K) p).toReal
      else 0 := by
  rw [decoderRisk_def]; dsimp only; rw [jointTriplePMF_real_preimage ⊤ W K g]
  let ρ := channelJointPMF (PMF.uniformFintype Bool) (inducedSourceChannel W K)
  change (ρ.toMeasure {p : Bool × Bool | g p.2 ≠ p.1}).toReal = _
  rw [PMF.toMeasure_apply_fintype, ENNReal.toReal_sum fun p _ ↦ by
    by_cases hp : p ∈ {p : Bool × Bool | g p.2 ≠ p.1} <;> simp [hp, ρ.apply_ne_top p]]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : g p.2 ≠ p.1 <;> simp [hp, ρ]

/-- On finite `D`, `decoderRisk W K g` equals the finite sum over `(y, d, m)` with `g m ≠ y`. -/
theorem decoderRisk_eq_sum [Fintype D] (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool)
    (g : Bool → Bool) :
    decoderRisk W K g = ∑ z : Bool × D × Bool,
      if g z.2.2 ≠ z.1 then (jointTriplePMF W K z).toReal else 0 := by
  let _ : MeasurableSpace D := ⊤
  have _ : MeasurableSingletonClass D := ⟨fun _ ↦ trivial⟩
  rw [decoderRisk_eq_measureReal, Measure.real, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum fun z _ ↦ by
      by_cases hz : z ∈ {z : Bool × D × Bool | g z.2.2 ≠ z.1} <;>
        simp [hz, (jointTriplePMF W K).apply_ne_top z]]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : g z.2.2 ≠ z.1 <;> simp [hz]

/-- Every decoding risk is nonnegative. -/
theorem decoderRisk_nonneg (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool)
    (g : Bool → Bool) : 0 ≤ decoderRisk W K g := by
  let _ : MeasurableSpace D := ⊤
  rw [decoderRisk_eq_measureReal]; exact measureReal_nonneg

private lemma inducedSourceChannel_row_sum (W : DiscreteChannel Bool D)
    (K : DiscreteChannel D Bool) (y : Bool) :
    (inducedSourceChannel W K y false).toReal + (inducedSourceChannel W K y true).toReal = 1 := by
  rw [← bool_add_eq_sum (fun m ↦ (inducedSourceChannel W K y m).toReal),
    (inducedSourceChannel W K y).sum_toReal_eq_one]

/-- Decoding risk of the constant-`false` decoder is $1/2$. -/
theorem decoderRisk_const_false (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) :
    decoderRisk W K (fun _ ↦ false) = 1 / 2 := by
  rw [decoderRisk_eq_sum_inducedSourceChannel, Fintype.sum_prod_type, bool_add_eq_sum]
  simp only [bool_add_eq_sum, ne_eq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte,
    not_true_eq_false, add_zero, channelJointPMF_apply, ENNReal.toReal_mul, toReal_uniformBool]
  linarith [inducedSourceChannel_row_sum W K true]

/-- Decoding risk of the constant-`true` decoder is $1/2$. -/
theorem decoderRisk_const_true (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) :
    decoderRisk W K (fun _ ↦ true) = 1 / 2 := by
  rw [decoderRisk_eq_sum_inducedSourceChannel, Fintype.sum_prod_type, bool_add_eq_sum]
  simp only [bool_add_eq_sum, ne_eq, Bool.true_eq_false, not_false_eq_true, ↓reduceIte,
    not_true_eq_false, add_zero, channelJointPMF_apply, ENNReal.toReal_mul, toReal_uniformBool]
  linarith [inducedSourceChannel_row_sum W K false]

private lemma decoderRisk_id_eq_induced (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) :
    decoderRisk W K id =
      ((inducedSourceChannel W K false true).toReal +
        (1 - (inducedSourceChannel W K true true).toReal)) / 2 := by
  rw [decoderRisk_eq_sum_inducedSourceChannel, Fintype.sum_prod_type, bool_add_eq_sum]
  simp only [bool_add_eq_sum, id_eq, ne_eq, not_true_eq_false, ↓reduceIte, Bool.true_eq_false,
    not_false_eq_true, Bool.false_eq_true, zero_add, add_zero, channelJointPMF_apply,
    ENNReal.toReal_mul, toReal_uniformBool]
  linarith [inducedSourceChannel_row_sum W K true]

private lemma decoderRisk_not_eq_induced (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) :
    decoderRisk W K Bool.not =
      ((1 - (inducedSourceChannel W K false true).toReal) +
        (inducedSourceChannel W K true true).toReal) / 2 := by
  rw [decoderRisk_eq_sum_inducedSourceChannel, Fintype.sum_prod_type, bool_add_eq_sum]
  simp only [bool_add_eq_sum, Bool.not_false, Bool.not_true, ne_eq, Bool.true_eq_false,
    not_false_eq_true, ↓reduceIte, not_true_eq_false, Bool.false_eq_true, add_zero, zero_add,
    channelJointPMF_apply, ENNReal.toReal_mul, toReal_uniformBool]
  linarith [inducedSourceChannel_row_sum W K false]

/-- Decoding risk of the identity decoder `id` is $\frac{1}{2} - A$. -/
theorem decoderRisk_id [Fintype D] (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) :
    decoderRisk W K id = 1 / 2 - encoderContrast W (encoderProb K) := by
  rw [decoderRisk_id_eq_induced, toReal_inducedSourceChannel_false_true,
    toReal_inducedSourceChannel_true_true]; ring

/-- Decoding risk of the negated decoder `Bool.not` is $\frac{1}{2} + A$. -/
theorem decoderRisk_not [Fintype D] (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) :
    decoderRisk W K Bool.not = 1 / 2 + encoderContrast W (encoderProb K) := by
  rw [decoderRisk_not_eq_induced, toReal_inducedSourceChannel_false_true,
    toReal_inducedSourceChannel_true_true]; ring

private lemma bool_fun_cases (g : Bool → Bool) :
    g = id ∨ g = Bool.not ∨ g = (fun _ ↦ false) ∨ g = (fun _ ↦ true) := by
  cases h0 : g false <;> cases h1 : g true
  · right; right; left; funext b; cases b <;> simp [h0, h1]
  · left; funext b; cases b <;> simp [h0, h1]
  · right; left; funext b; cases b <;> simp [h0, h1]
  · right; right; right; funext b; cases b <;> simp [h0, h1]

/-- Optimized Hamming Bayes classification risk $e(K) = \min_g \mathbb{P}(g(M) \neq Y)$. -/
def bayesRisk (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) : ℝ :=
  ⨅ g : Bool → Bool, decoderRisk W K g

/-- Definitional expansion of `bayesRisk`. -/
lemma bayesRisk_def (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) :
    bayesRisk W K = ⨅ g : Bool → Bool, decoderRisk W K g := by rfl

/-- `bayesRisk` equals `sInf (Set.range (decoderRisk W K))`. -/
theorem bayesRisk_eq_sInf (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) :
    bayesRisk W K = sInf (Set.range (decoderRisk W K)) := by rfl

/-- `bayesRisk W K` is bounded below by every decoder's risk. -/
theorem bayesRisk_le_decoderRisk (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool)
    (g : Bool → Bool) : bayesRisk W K ≤ decoderRisk W K g := by
  rw [bayesRisk_def]; exact ciInf_le (Finite.bddBelow_range _) g

/-- `bayesRisk W K` equals the minimum over the four Boolean decoders. -/
theorem bayesRisk_eq_min (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) :
    bayesRisk W K =
      min (min (decoderRisk W K id) (decoderRisk W K Bool.not))
        (min (decoderRisk W K (fun _ ↦ false)) (decoderRisk W K (fun _ ↦ true))) := by
  refine le_antisymm ?_ ?_
  · exact le_min (le_min (bayesRisk_le_decoderRisk W K id)
      (bayesRisk_le_decoderRisk W K Bool.not))
      (le_min (bayesRisk_le_decoderRisk W K (fun _ ↦ false))
        (bayesRisk_le_decoderRisk W K (fun _ ↦ true)))
  · rw [bayesRisk_def]; refine le_ciInf fun g ↦ ?_
    rcases bool_fun_cases g with rfl | rfl | rfl | rfl
    · exact min_le_of_left_le (min_le_left _ _)
    · exact min_le_of_left_le (min_le_right _ _)
    · exact min_le_of_right_le (min_le_left _ _)
    · exact min_le_of_right_le (min_le_right _ _)

/-- `bayesRisk W K = min (decoderRisk W K id) (decoderRisk W K Bool.not)`. -/
theorem bayesRisk_eq_min_id_not (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) :
    bayesRisk W K = min (decoderRisk W K id) (decoderRisk W K Bool.not) := by
  rw [bayesRisk_eq_min, decoderRisk_const_false, decoderRisk_const_true, min_self,
    decoderRisk_id_eq_induced, decoderRisk_not_eq_induced]
  refine min_eq_left ?_
  rcases le_total (inducedSourceChannel W K false true).toReal
      (inducedSourceChannel W K true true).toReal with h | h
  · exact min_le_of_left_le (by linarith)
  · exact min_le_of_right_le (by linarith)

/-- Exact contrast formula for Bayes risk: $e(K) = \frac{1}{2} - |A(K)|$. -/
theorem bayesRisk_eq_half_sub_abs_encoderContrast [Fintype D] (W : DiscreteChannel Bool D)
    (K : DiscreteChannel D Bool) :
    bayesRisk W K = 1 / 2 - |encoderContrast W (encoderProb K)| := by
  rw [bayesRisk_eq_min_id_not, decoderRisk_id, decoderRisk_not]
  rcases le_total (encoderContrast W (encoderProb K)) 0 with h | h
  · rw [abs_of_nonpos h]; exact (min_eq_right (by linarith)).trans (by ring)
  · rw [abs_of_nonneg h]; exact min_eq_left (by linarith)

/-- Some deterministic Boolean decoder attains `bayesRisk W K`. -/
theorem exists_decoder_bayesRisk (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) :
    ∃ g : Bool → Bool, decoderRisk W K g = bayesRisk W K := by
  rw [bayesRisk_eq_min]
  rcases le_total (min (decoderRisk W K id) (decoderRisk W K Bool.not))
      (min (decoderRisk W K (fun _ ↦ false)) (decoderRisk W K (fun _ ↦ true))) with h | h
  · rw [min_eq_left h]
    rcases le_total (decoderRisk W K id) (decoderRisk W K Bool.not) with h1 | h1
    · exact ⟨id, (min_eq_left h1).symm⟩
    · exact ⟨Bool.not, (min_eq_right h1).symm⟩
  · rw [min_eq_right h]
    rcases le_total (decoderRisk W K (fun _ ↦ false)) (decoderRisk W K (fun _ ↦ true)) with
        h2 | h2
    · exact ⟨fun _ ↦ false, (min_eq_left h2).symm⟩
    · exact ⟨fun _ ↦ true, (min_eq_right h2).symm⟩

/-- Bayes risk is nonnegative. -/
theorem bayesRisk_nonneg (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) :
    0 ≤ bayesRisk W K := by
  obtain ⟨g, hg⟩ := exists_decoder_bayesRisk W K
  exact hg ▸ decoderRisk_nonneg W K g

/-- Bayes risk is at most chance ($\frac{1}{2}$). -/
theorem bayesRisk_le_half (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) :
    bayesRisk W K ≤ 1 / 2 :=
  (bayesRisk_le_decoderRisk W K (fun _ ↦ false)).trans_eq (decoderRisk_const_false W K)

/-- Kernel-parameterized Bayes risk $e(k) = \frac{1}{2} - |A(k)|$. -/
def bayesRiskKernel [Fintype D] (W : DiscreteChannel Bool D) (k : D → ℝ) : ℝ :=
  1 / 2 - |encoderContrast W k|

/-- Definitional expansion of `bayesRiskKernel`. -/
lemma bayesRiskKernel_def [Fintype D] (W : DiscreteChannel Bool D) (k : D → ℝ) :
    bayesRiskKernel W k = 1 / 2 - |encoderContrast W k| := by rfl

/-- Exact agreement between `bayesRisk` of `encoderChannel k hk` and `bayesRiskKernel W k`. -/
theorem bayesRisk_encoderChannel [Fintype D] (W : DiscreteChannel Bool D) {k : D → ℝ}
    (hk : IsEncoder k) : bayesRisk W (encoderChannel k hk) = bayesRiskKernel W k := by
  rw [bayesRisk_eq_half_sub_abs_encoderContrast, encoderProb_encoderChannel, bayesRiskKernel_def]

/-- Every encoder has Bayes risk at least the observation Bayes floor: $r \le e(K)$. -/
theorem bayesFloor_le_bayesRisk [Fintype D] (W : DiscreteChannel Bool D)
    (K : DiscreteChannel D Bool) : bayesFloor W ≤ bayesRisk W K := by
  rw [bayesFloor_def, bayesRisk_eq_half_sub_abs_encoderContrast]
  linarith [abs_encoderContrast_le_totalContrast W (isEncoder_encoderProb K)]

private lemma inducedSourceChannel_channelComplement (W : DiscreteChannel Bool D)
    (K : DiscreteChannel D Bool) (y : Bool) :
    inducedSourceChannel W (channelComplement K) y = (inducedSourceChannel W K y).map Bool.not := by
  rw [inducedSourceChannel_apply, channelOutputPMF_def, inducedSourceChannel_apply,
    channelOutputPMF_def, PMF.map_bind, channelComplement_def]

/-- Complementing an encoder preserves `bayesRisk`. -/
theorem bayesRisk_channelComplement (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) :
    bayesRisk W (channelComplement K) = bayesRisk W K := by
  have hind : ∀ y : Bool, (inducedSourceChannel W (channelComplement K) y true).toReal =
      1 - (inducedSourceChannel W K y true).toReal := fun y ↦ by
    rw [inducedSourceChannel_channelComplement, PMF.map_apply, tsum_eq_single false]
    · simp only [Bool.not_false, ↓reduceIte]; linarith [inducedSourceChannel_row_sum W K y]
    · intro b hb; cases b <;> simp_all
  rw [bayesRisk_eq_min_id_not, bayesRisk_eq_min_id_not, decoderRisk_id_eq_induced,
    decoderRisk_not_eq_induced, decoderRisk_id_eq_induced, decoderRisk_not_eq_induced,
    hind false, hind true, min_comm]
  congr 1 <;> ring

/-- Complementing a kernel preserves `bayesRiskKernel`. -/
theorem bayesRiskKernel_encoderComplement [Fintype D] (W : DiscreteChannel Bool D) (k : D → ℝ) :
    bayesRiskKernel W (encoderComplement k) = bayesRiskKernel W k := by
  rw [bayesRiskKernel_def, bayesRiskKernel_def, encoderContrast_encoderComplement, abs_neg]

/-- `bayesOptimalEncoder W` attains the observation Bayes floor `bayesFloor W`. -/
theorem bayesRisk_bayesOptimalEncoder [Fintype D] (W : DiscreteChannel Bool D) :
    bayesRisk W (encoderChannel (bayesOptimalEncoder W) (isEncoder_bayesOptimalEncoder W)) =
      bayesFloor W := by
  rw [bayesRisk_encoderChannel, bayesRiskKernel_def, encoderContrast_bayesOptimalEncoder,
    abs_of_nonneg (totalContrast_nonneg W), bayesFloor_def]

/-- Target mutual information $I(Y; M)$ (in nats) under `jointTriplePMF W K`. -/
def targetMI (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) : ℝ :=
  let _ : MeasurableSpace D := ⊤
  (mutualInfoRV (fun z : Bool × D × Bool ↦ z.1) (fun z ↦ z.2.2)
    (jointTriplePMF W K).toMeasure).toReal

/-- Definitional expansion of `targetMI`. -/
lemma targetMI_def (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) :
    targetMI W K =
      let _ : MeasurableSpace D := ⊤
      (mutualInfoRV (fun z : Bool × D × Bool ↦ z.1) (fun z ↦ z.2.2)
        (jointTriplePMF W K).toMeasure).toReal := by rfl

private lemma mutualInfoRV_jointTriplePMF_eq (instD : MeasurableSpace D)
    (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) :
    mutualInfoRV (fun z : Bool × D × Bool ↦ z.1) (fun z ↦ z.2.2)
        (jointTriplePMF W K).toMeasure =
      mutualInfo
        (channelJointPMF (PMF.uniformFintype Bool) (inducedSourceChannel W K)).toMeasure := by
  let π : Bool × D × Bool → Bool × Bool := fun z ↦ (z.1, z.2.2)
  have hπ : Measurable π := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  rw [mutualInfoRV_def]
  change mutualInfo ((jointTriplePMF W K).toMeasure.map π) = _
  rw [PMF.toMeasure_map _ _ hπ, map_fst_snd_snd_jointTriplePMF]

/-- For any measurable structure on `D`, `targetMI W K` equals
`(mutualInfoRV (fun z ↦ z.1) (fun z ↦ z.2.2) (jointTriplePMF W K).toMeasure).toReal`. -/
theorem targetMI_eq_toReal_mutualInfoRV [instD : MeasurableSpace D] (W : DiscreteChannel Bool D)
    (K : DiscreteChannel D Bool) :
    targetMI W K =
      (mutualInfoRV (fun z : Bool × D × Bool ↦ z.1) (fun z ↦ z.2.2)
        (jointTriplePMF W K).toMeasure).toReal := by
  rw [targetMI_def]; dsimp only
  rw [mutualInfoRV_jointTriplePMF_eq ⊤ W K, mutualInfoRV_jointTriplePMF_eq instD W K]

/-- `targetMI W K` equals the mutual information of the induced binary joint law. -/
theorem targetMI_eq_toReal_mutualInfo_induced (W : DiscreteChannel Bool D)
    (K : DiscreteChannel D Bool) :
    targetMI W K =
      (mutualInfo
        (channelJointPMF (PMF.uniformFintype Bool)
          (inducedSourceChannel W K)).toMeasure).toReal := by
  rw [targetMI_def]; dsimp only; rw [mutualInfoRV_jointTriplePMF_eq ⊤ W K]

/-- Target mutual information is nonnegative. -/
theorem targetMI_nonneg (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) :
    0 ≤ targetMI W K := by
  rw [targetMI_eq_toReal_mutualInfo_induced]; exact ENNReal.toReal_nonneg

/-- Target mutual information is at most $\ln 2$. -/
theorem targetMI_le_log_two (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) :
    targetMI W K ≤ Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [targetMI_eq_toReal_mutualInfo_induced]
  have h1 := toReal_mutualInfo_channelJointPMF (PMF.uniformFintype Bool) (inducedSourceChannel W K)
  have h2 := channelMutualInfo_le_logb_card_left (PMF.uniformFintype Bool)
    (inducedSourceChannel W K)
  rw [Fintype.card_bool, Nat.cast_ofNat, Real.logb, div_self hlog2.ne'] at h2
  exact (div_le_one hlog2).mp (h1 ▸ h2)

private lemma pmfShannonEntropyReal_bool_eq (p : PMF Bool) :
    pmfShannonEntropyReal p = Real.binEntropy (p true).toReal := by
  have hp0 : 0 ≤ (p true).toReal := ENNReal.toReal_nonneg
  have hp1 : (p true).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one true)
  rw [← toReal_pmfShannonEntropy, pmfShannonEntropy_bool,
    ENNReal.toReal_ofReal (Real.binEntropy_nonneg hp0 hp1)]

/-- **Exact target mutual information formula**:
$I(Y; M) = h_2(q) - \frac{1}{2} h_2(q - A) - \frac{1}{2} h_2(q + A)$ in nats. -/
theorem targetMI_eq [Fintype D] (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) :
    targetMI W K =
      Real.binEntropy (encoderMass W (encoderProb K)) -
        (Real.binEntropy (encoderMass W (encoderProb K) - encoderContrast W (encoderProb K)) +
          Real.binEntropy (encoderMass W (encoderProb K) + encoderContrast W (encoderProb K))) /
          2 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hmi := congrArg (· * Real.log 2)
    (toReal_mutualInfo_channelJointPMF (PMF.uniformFintype Bool) (inducedSourceChannel W K))
  rw [div_mul_cancel₀ _ hlog2] at hmi
  rw [targetMI_eq_toReal_mutualInfo_induced, hmi, channelMutualInfo_def, div_mul_cancel₀ _ hlog2]
  have hout : (channelOutputPMF (PMF.uniformFintype Bool) (inducedSourceChannel W K) true).toReal =
      encoderMass W (encoderProb K) := by
    rw [toReal_channelOutputPMF_apply, bool_add_eq_sum, toReal_uniformBool, toReal_uniformBool,
      toReal_inducedSourceChannel_false_true, toReal_inducedSourceChannel_true_true]; ring
  rw [pmfShannonEntropyReal_bool_eq, hout, bool_add_eq_sum, toReal_uniformBool, toReal_uniformBool,
    pmfShannonEntropyReal_bool_eq, pmfShannonEntropyReal_bool_eq,
    toReal_inducedSourceChannel_false_true, toReal_inducedSourceChannel_true_true]
  ring

/-- Exact target mutual information formula for `encoderChannel k hk`. -/
theorem targetMI_encoderChannel [Fintype D] (W : DiscreteChannel Bool D) {k : D → ℝ}
    (hk : IsEncoder k) :
    targetMI W (encoderChannel k hk) =
      Real.binEntropy (encoderMass W k) -
        (Real.binEntropy (encoderMass W k - encoderContrast W k) +
          Real.binEntropy (encoderMass W k + encoderContrast W k)) / 2 := by
  rw [targetMI_eq, encoderProb_encoderChannel]

/-- Complementing an encoder preserves target mutual information: $I(Y; M)$ is invariant under
$k \mapsto 1 - k$. -/
theorem targetMI_channelComplement (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) :
    targetMI W (channelComplement K) = targetMI W K := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hmi1 := congrArg (· * Real.log 2) (toReal_mutualInfo_channelJointPMF
    (PMF.uniformFintype Bool) (inducedSourceChannel W (channelComplement K)))
  have hmi2 := congrArg (· * Real.log 2)
    (toReal_mutualInfo_channelJointPMF (PMF.uniformFintype Bool) (inducedSourceChannel W K))
  rw [div_mul_cancel₀ _ hlog2] at hmi1 hmi2
  rw [targetMI_eq_toReal_mutualInfo_induced, targetMI_eq_toReal_mutualInfo_induced, hmi1, hmi2,
    channelMutualInfo_def, channelMutualInfo_def, div_mul_cancel₀ _ hlog2, div_mul_cancel₀ _ hlog2]
  have hout :
      channelOutputPMF (PMF.uniformFintype Bool) (inducedSourceChannel W (channelComplement K)) =
        (channelOutputPMF (PMF.uniformFintype Bool) (inducedSourceChannel W K)).map Bool.not := by
    rw [channelOutputPMF_def, channelOutputPMF_def, PMF.map_bind]
    congr 1; funext y; exact inducedSourceChannel_channelComplement W K y
  have hmap_ent : ∀ p : PMF Bool, pmfShannonEntropyReal (p.map Bool.not) =
      pmfShannonEntropyReal p := fun p ↦ by
    rw [pmfShannonEntropyReal_bool_eq, pmfShannonEntropyReal_bool_eq, PMF.map_apply,
      tsum_eq_single false]
    · simp only [Bool.not_false, ↓reduceIte]
      rw [← Real.binEntropy_one_sub]
      have hsum : (p false).toReal + (p true).toReal = 1 := by
        rw [← bool_add_eq_sum (fun m ↦ (p m).toReal), p.sum_toReal_eq_one]
      rw [show 1 - (p false).toReal = (p true).toReal by linarith]
    · intro b hb; cases b <;> simp_all
  rw [hout, hmap_ent]; simp_rw [inducedSourceChannel_channelComplement, hmap_ent]

/-- **Binary Fano inequality for `targetMI`**: $\ln 2 - h_2(e(K)) \le I(Y; M)$. -/
theorem log_two_sub_binEntropy_bayesRisk_le_targetMI (W : DiscreteChannel Bool D)
    (K : DiscreteChannel D Bool) :
    Real.log 2 - Real.binEntropy (bayesRisk W K) ≤ targetMI W K := by
  let _ : MeasurableSpace D := ⊤
  have _ : MeasurableSingletonClass D := ⟨fun _ ↦ trivial⟩
  obtain ⟨g, hg⟩ := exists_decoder_bayesRisk W K
  let P := (jointTriplePMF W K).toMeasure
  have hcard : 2 ≤ Fintype.card Bool := by simp
  have hU : AEMeasurable (fun z : Bool × D × Bool ↦ z.1) P := measurable_fst.aemeasurable
  have hV : AEMeasurable (fun z : Bool × D × Bool ↦ z.2.2) P :=
    (measurable_snd.comp measurable_snd).aemeasurable
  have hunif : ∀ y : Bool, P.map (fun z : Bool × D × Bool ↦ z.1) {y} =
      (Fintype.card Bool : ℝ≥0∞)⁻¹ := fun y ↦ by
    rw [PMF.toMeasure_map _ _ measurable_fst, map_fst_jointTriplePMF,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), PMF.uniformFintype_apply]
  have hfano := log_card_sub_toReal_mutualInfoRV_le_qaryEntropy hcard hU hV hunif
    (gHat := g) Measurable.of_discrete
  rw [Fintype.card_bool, Nat.cast_ofNat, Real.qaryEntropy_two] at hfano
  have herr : P.real {z : Bool × D × Bool | g z.2.2 ≠ z.1} = bayesRisk W K := by
    rw [← hg, decoderRisk_eq_measureReal]
  rw [herr, ← targetMI_eq_toReal_mutualInfoRV] at hfano; linarith

private lemma jointTriplePMF_toReal_sum_indicator [Fintype D] [MeasurableSpace D]
    [MeasurableSingletonClass D] (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool)
    (s : Set (Bool × D × Bool)) :
    (jointTriplePMF W K).toMeasure.real s =
      ∑ y' : Bool, ∑ d' : D, ∑ m' : Bool,
        s.indicator (fun z ↦ (jointTriplePMF W K z).toReal) (y', d', m') := by
  classical
  rw [Measure.real, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum fun z _ ↦ by
      by_cases hz : z ∈ s <;> simp [hz, (jointTriplePMF W K).apply_ne_top z]]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y' _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d' _ ↦ Finset.sum_congr rfl fun m' _ ↦ ?_
  by_cases hz : (y', d', m') ∈ s <;> simp [hz]

/-- **Conditional independence** $M \perp Y \mid D$: $I(Y; M \mid D) = 0$ under
`jointTriplePMF W K`. -/
theorem condMutualInfoRVReal_jointTriplePMF [Fintype D] [MeasurableSpace D]
    [MeasurableSingletonClass D] (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) :
    condMutualInfoRVReal (fun z : Bool × D × Bool ↦ z.1) (fun z ↦ z.2.2) (fun z ↦ z.2.1)
      (jointTriplePMF W K).toMeasure = 0 := by
  classical
  let P := (jointTriplePMF W K).toMeasure
  have hU : AEMeasurable (fun z : Bool × D × Bool ↦ z.1) P := measurable_fst.aemeasurable
  have hV : AEMeasurable (fun z : Bool × D × Bool ↦ z.2.2) P :=
    (measurable_snd.comp measurable_snd).aemeasurable
  have hZ : AEMeasurable (fun z : Bool × D × Bool ↦ z.2.1) P :=
    (measurable_fst.comp measurable_snd).aemeasurable
  rw [condMutualInfoRVReal_eq_zero_iff hU hV hZ]
  intro y m d
  have hpoint : ∀ y' d' m', (jointTriplePMF W K (y', d', m')).toReal =
      1 / 2 * (W y' d').toReal * (K d' m').toReal := fun y' d' m' ↦ by
    simp only [jointTriplePMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    ring
  have hK : ∀ d', (K d' false).toReal + (K d' true).toReal = 1 := fun d' ↦ by
    rw [← bool_add_eq_sum (fun m' ↦ (K d' m').toReal), (K d').sum_toReal_eq_one]
  have h1 : P.real ((fun z : Bool × D × Bool ↦ z.1) ⁻¹' {y} ∩
      ((fun z ↦ z.2.2) ⁻¹' {m} ∩ (fun z ↦ z.2.1) ⁻¹' {d})) =
      1 / 2 * (W y d).toReal * (K d m).toReal := by
    rw [jointTriplePMF_toReal_sum_indicator]
    simp_rw [Set.indicator_apply, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      hpoint]
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single d]
      · rw [Finset.sum_eq_single m] <;> simp +contextual
      · intro d' _ hd'; exact Finset.sum_eq_zero fun m' _ ↦ by simp [hd']
      · intro hd; exact (hd (Finset.mem_univ _)).elim
    · intro y' _ hy'
      exact Finset.sum_eq_zero fun d' _ ↦ Finset.sum_eq_zero fun m' _ ↦ by simp [hy']
    · intro hy; exact (hy (Finset.mem_univ _)).elim
  have h2 : P.real ((fun z : Bool × D × Bool ↦ z.2.1) ⁻¹' {d}) = obsWeight W d := by
    rw [jointTriplePMF_toReal_sum_indicator]
    simp_rw [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, hpoint]
    rw [bool_add_eq_sum]; simp_rw [bool_add_eq_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hrow : ∀ y', 1 / 2 * (W y' d).toReal * (K d false).toReal +
        1 / 2 * (W y' d).toReal * (K d true).toReal = 1 / 2 * (W y' d).toReal := fun y' ↦ by
      calc _ = 1 / 2 * (W y' d).toReal * ((K d false).toReal + (K d true).toReal) := by ring
        _ = 1 / 2 * (W y' d).toReal := by rw [hK d, mul_one]
    rw [hrow false, hrow true, obsWeight_def]; ring
  have h3 : P.real ((fun z : Bool × D × Bool ↦ z.1) ⁻¹' {y} ∩
      (fun z ↦ z.2.1) ⁻¹' {d}) = 1 / 2 * (W y d).toReal := by
    rw [jointTriplePMF_toReal_sum_indicator]
    simp_rw [Set.indicator_apply, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      hpoint, ite_and]
    rw [Finset.sum_eq_single y]
    · simp_rw [bool_add_eq_sum]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      calc _ = 1 / 2 * (W y d).toReal * ((K d false).toReal + (K d true).toReal) := by ring
        _ = 1 / 2 * (W y d).toReal := by rw [hK d, mul_one]
    · intro y' _ hy'
      exact Finset.sum_eq_zero fun d' _ ↦ Finset.sum_eq_zero fun m' _ ↦ by simp [hy']
    · intro hy; exact (hy (Finset.mem_univ _)).elim
  have h4 : P.real ((fun z : Bool × D × Bool ↦ z.2.2) ⁻¹' {m} ∩
      (fun z ↦ z.2.1) ⁻¹' {d}) = obsWeight W d * (K d m).toReal := by
    rw [jointTriplePMF_toReal_sum_indicator]
    simp_rw [Set.indicator_apply, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      hpoint, ite_and]
    rw [bool_add_eq_sum]
    have hrow : ∀ y', (∑ d' : D, ∑ m' : Bool,
        if m' = m then if d' = d then 1 / 2 * (W y' d').toReal * (K d' m').toReal else 0
        else 0) = 1 / 2 * (W y' d).toReal * (K d m).toReal := fun y' ↦ by
      rw [Finset.sum_eq_single d]
      · rw [Finset.sum_eq_single m] <;> simp +contextual
      · intro d' _ hd'; exact Finset.sum_eq_zero fun m' _ ↦ by simp [hd']
      · intro hd; exact (hd (Finset.mem_univ _)).elim
    rw [hrow false, hrow true, obsWeight_def]; ring
  rw [h1, h2, h3, h4]; ring

end JointLawRiskAndInfo

section SectorTransport

variable {D : Type*}

/-- State space $D \times \{0, 1\}$ for data-frozen physical memory writing. -/
@[ext]
structure SectorState (D : Type*) where
  /-- Frozen observed data coordinate. -/
  data : D
  /-- Binary physical memory coordinate (`false` = 0, `true` = 1). -/
  mem : Bool
  deriving DecidableEq

/-- Equivalence between `SectorState D` and `D × Bool`. -/
def SectorState.equivProd (D : Type*) : SectorState D ≃ D × Bool where
  toFun x := (x.data, x.mem)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite type instance on `SectorState D`. -/
instance instFintypeSectorState [Fintype D] : Fintype (SectorState D) :=
  Fintype.ofEquiv (D × Bool) (SectorState.equivProd D).symm

/-- Discrete measurable space on `SectorState D`. -/
instance instMeasurableSpaceSectorState : MeasurableSpace (SectorState D) := ⊤

/-- Measurable singleton class on `SectorState D`. -/
instance instMeasurableSingletonClassSectorState : MeasurableSingletonClass (SectorState D) :=
  ⟨fun _ ↦ trivial⟩

/-- Extended distance on `SectorState D`: `0` on equal states, `1` for a flip within the same
data sector, and `⊤` across distinct data sectors. -/
def sectorEdist (x y : SectorState D) : ℝ≥0∞ :=
  by
    classical
    exact if x.data ≠ y.data then ⊤ else if x.mem = y.mem then 0 else 1

/-- Extended metric space on `SectorState D`. -/
instance instEMetricSpaceSectorState : EMetricSpace (SectorState D) where
  edist := sectorEdist
  edist_self x := by
    classical
    simp [sectorEdist]
  edist_comm x y := by
    classical
    by_cases hd : x.data = y.data <;> simp [sectorEdist, hd, Ne.symm, eq_comm]
  edist_triangle x y z := by
    classical
    simp only [sectorEdist]
    by_cases hxz : x.data = z.data
    · by_cases hxy : x.data = y.data
      · have hyz : y.data = z.data := hxy.symm.trans hxz
        simp only [hxz, hyz, ne_eq, not_true_eq_false, ↓reduceIte]
        by_cases hmxz : x.mem = z.mem
        · simp [hmxz]
        · by_cases hmxy : x.mem = y.mem
          · simp [hmxy, hmxy.symm ▸ hmxz]
          · simp [hmxz, hmxy]
      · simp [hxy]
    · by_cases hxy : x.data = y.data
      · have hyz : y.data ≠ z.data := fun hyz ↦ hxz (hxy.trans hyz)
        simp [hxz, hyz]
      · simp [hxz, hxy]
  eq_of_edist_eq_zero {x y} h := by
    classical
    simp only [sectorEdist] at h
    by_cases hd : x.data = y.data
    · simp only [hd, ne_eq, not_true_eq_false, ↓reduceIte] at h
      by_cases hm : x.mem = y.mem
      · exact SectorState.ext hd hm
      · simp [hm] at h
    · simp [hd] at h

/-- Definitional expansion of `edist` on `SectorState D`. -/
lemma sectorState_edist_def (x y : SectorState D) : edist x y = sectorEdist x y := by rfl

/-- Distance between states in distinct data sectors is `⊤`. -/
theorem sectorState_edist_of_data_ne {x y : SectorState D} (h : x.data ≠ y.data) :
    edist x y = ⊤ := by
  classical
  simp [sectorState_edist_def, sectorEdist, h]

/-- Distance between states with equal data and memory coordinates is `0`. -/
theorem sectorState_edist_of_eq_eq {x y : SectorState D} (hd : x.data = y.data)
    (hm : x.mem = y.mem) : edist x y = 0 := by
  classical
  simp [sectorState_edist_def, sectorEdist, hd, hm]

/-- Distance between states in the same data sector with opposite memory coordinates is `1`. -/
theorem sectorState_edist_of_eq_ne {x y : SectorState D} (hd : x.data = y.data)
    (hm : x.mem ≠ y.mem) : edist x y = 1 := by
  classical
  simp [sectorState_edist_def, sectorEdist, hd, hm]

/-- Any two states with different memory coordinates have distance at least `1`. -/
theorem sectorState_one_le_edist_of_mem_ne {x y : SectorState D} (hm : x.mem ≠ y.mem) :
    1 ≤ edist x y := by
  classical
  by_cases hd : x.data = y.data
  · simp [sectorState_edist_of_eq_ne hd hm]
  · simp [sectorState_edist_of_data_ne hd]

/-- Reset joint PMF $p_0(d, m) = w_d \mathbf{1}_{\{m = 0\}}$ on `SectorState D`. -/
def resetSectorPMF (W : DiscreteChannel Bool D) : PMF (SectorState D) :=
  (channelOutputPMF (PMF.uniformFintype Bool) W).map fun d ↦ ⟨d, false⟩

/-- Definitional expansion of `resetSectorPMF`. -/
lemma resetSectorPMF_def (W : DiscreteChannel Bool D) :
    resetSectorPMF W = (channelOutputPMF (PMF.uniformFintype Bool) W).map fun d ↦ ⟨d, false⟩ := by
  rfl

@[simp, grind =]
theorem resetSectorPMF_apply (W : DiscreteChannel Bool D) (x : SectorState D) :
    resetSectorPMF W x =
      if x.mem then 0 else channelOutputPMF (PMF.uniformFintype Bool) W x.data := by
  classical
  rcases x with ⟨dx, mx⟩; rw [resetSectorPMF_def, PMF.map_apply]
  cases mx
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [tsum_eq_single dx]
    · simp
    · intro d hd
      have hne : (⟨dx, false⟩ : SectorState D) ≠ ⟨d, false⟩ := fun h ↦
        hd (congrArg SectorState.data h).symm
      simp [hne]
  · simp only [↓reduceIte]
    refine tsum_eq_zero_iff.mpr fun d ↦ ?_
    have hne : (⟨dx, true⟩ : SectorState D) ≠ ⟨d, false⟩ := fun h ↦
      Bool.false_ne_true.symm (congrArg SectorState.mem h)
    simp [hne]

/-- Reset joint measure $p_0(d, m) = w_d \mathbf{1}_{\{m = 0\}}$ on `SectorState D`. -/
def resetSectorMeasure (W : DiscreteChannel Bool D) : Measure (SectorState D) :=
  (resetSectorPMF W).toMeasure

/-- Definitional expansion of `resetSectorMeasure`. -/
lemma resetSectorMeasure_def (W : DiscreteChannel Bool D) :
    resetSectorMeasure W = (resetSectorPMF W).toMeasure := by rfl

/-- `resetSectorMeasure W` is a probability measure. -/
instance instIsProbabilityMeasureResetSectorMeasure (W : DiscreteChannel Bool D) :
    IsProbabilityMeasure (resetSectorMeasure W) := by
  rw [resetSectorMeasure_def]; infer_instance

/-- Terminal joint PMF $p_K(d, m) = w_d K(m \mid d)$ on `SectorState D`. -/
def terminalSectorPMF (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) :
    PMF (SectorState D) :=
  (channelJointPMF (channelOutputPMF (PMF.uniformFintype Bool) W) K).map fun p ↦ ⟨p.1, p.2⟩

/-- Definitional expansion of `terminalSectorPMF`. -/
lemma terminalSectorPMF_def (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) :
    terminalSectorPMF W K =
      (channelJointPMF (channelOutputPMF (PMF.uniformFintype Bool) W) K).map
        fun p ↦ ⟨p.1, p.2⟩ := by rfl

@[simp, grind =]
theorem terminalSectorPMF_apply (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool)
    (x : SectorState D) :
    terminalSectorPMF W K x =
      channelOutputPMF (PMF.uniformFintype Bool) W x.data * K x.data x.mem := by
  classical
  rcases x with ⟨dx, mx⟩; rw [terminalSectorPMF_def, PMF.map_apply, tsum_eq_single (dx, mx)]
  · simp [channelJointPMF_apply]
  · intro p hp
    have hne : (⟨dx, mx⟩ : SectorState D) ≠ ⟨p.1, p.2⟩ := fun h ↦
      hp (Prod.ext (congrArg SectorState.data h).symm (congrArg SectorState.mem h).symm)
    simp [hne]

/-- Terminal joint measure $p_K(d, m) = w_d K(m \mid d)$ on `SectorState D`. -/
def terminalSectorMeasure (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) :
    Measure (SectorState D) := (terminalSectorPMF W K).toMeasure

/-- Definitional expansion of `terminalSectorMeasure`. -/
lemma terminalSectorMeasure_def (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) :
    terminalSectorMeasure W K = (terminalSectorPMF W K).toMeasure := by rfl

/-- `terminalSectorMeasure W K` is a probability measure. -/
instance instIsProbabilityMeasureTerminalSectorMeasure (W : DiscreteChannel Bool D)
    (K : DiscreteChannel D Bool) : IsProbabilityMeasure (terminalSectorMeasure W K) := by
  rw [terminalSectorMeasure_def]; infer_instance

/-- **Sector-restricted Wasserstein transport cost identity**:
$\mathcal{W}_1(p_0, p_K) = \sum_d w_d k_d = q(K)$. -/
theorem wassersteinEDist_resetSectorMeasure_terminalSectorMeasure [Fintype D]
    (W : DiscreteChannel Bool D) (K : DiscreteChannel D Bool) :
    TauCeti.wassersteinEDist 1 (resetSectorMeasure W) (terminalSectorMeasure W K) =
      ENNReal.ofReal (encoderMass W (encoderProb K)) := by
  classical
  have hd : Measurable fun z : SectorState D × SectorState D ↦ edist z.1 z.2 :=
    Measurable.of_discrete
  rw [TauCeti.wassersteinEDist_one_eq_transportCost hd]
  have hmass_eq : (∑ d : D, channelOutputPMF (PMF.uniformFintype Bool) W d * K d true) =
      ENNReal.ofReal (encoderMass W (encoderProb K)) := by
    rw [encoderMass_def]; simp_rw [encoderProb_def]
    rw [ENNReal.ofReal_sum_of_nonneg fun d _ ↦ mul_nonneg (obsWeight_nonneg W d)
      ENNReal.toReal_nonneg]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [obsWeight_eq_toReal_channelOutputPMF, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ((channelOutputPMF _ _).apply_ne_top d),
      ENNReal.ofReal_toReal ((K d).apply_ne_top true)]
  have hmem_int : (∫⁻ y : SectorState D, (if y.mem then (1 : ℝ≥0∞) else 0) ∂
      terminalSectorMeasure W K) = ENNReal.ofReal (encoderMass W (encoderProb K)) := by
    rw [terminalSectorMeasure_def, lintegral_fintype]
    have hterm : ∀ x : SectorState D,
        (if x.mem then (1 : ℝ≥0∞) else 0) * (terminalSectorPMF W K).toMeasure {x} =
          if x.mem then channelOutputPMF (PMF.uniformFintype Bool) W x.data * K x.data true
          else 0 := fun x ↦ by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), terminalSectorPMF_apply]
      cases hx : x.mem <;> simp
    simp_rw [hterm, ← (SectorState.equivProd D).symm.sum_comp, Fintype.sum_prod_type]
    have hsum_d : ∀ d : D, (∑ b : Bool,
        if ((SectorState.equivProd D).symm (d, b)).mem then
          channelOutputPMF (PMF.uniformFintype Bool) W
            ((SectorState.equivProd D).symm (d, b)).data *
            K ((SectorState.equivProd D).symm (d, b)).data true
        else 0) = channelOutputPMF (PMF.uniformFintype Bool) W d * K d true := fun d ↦ by
      rw [bool_add_eq_sum_ennreal]; simp [SectorState.equivProd]
    simp_rw [hsum_d, hmass_eq]
  refine le_antisymm ?_ ?_
  · let T : SectorState D → SectorState D × SectorState D := fun y ↦ (⟨y.data, false⟩, y)
    have hT : Measurable T := Measurable.of_discrete
    let π : Measure (SectorState D × SectorState D) := (terminalSectorMeasure W K).map T
    have hfst : π.fst = resetSectorMeasure W := by
      rw [Measure.fst, Measure.map_map measurable_fst hT, resetSectorMeasure_def,
        terminalSectorMeasure_def, PMF.toMeasure_map _ _ (measurable_fst.comp hT)]
      congr 1; ext x; rcases x with ⟨dx, mx⟩
      rw [PMF.map_apply, resetSectorPMF_apply]
      cases mx
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← (SectorState.equivProd D).symm.tsum_eq, _root_.tsum_prod', tsum_eq_single dx]
        · rw [tsum_fintype, bool_add_eq_sum_ennreal]
          simp only [Function.comp_apply, T, SectorState.equivProd, Equiv.coe_fn_symm_mk,
            ↓reduceIte, terminalSectorPMF_apply]
          have hK : K dx false + K dx true = 1 := by
            rw [← bool_add_eq_sum_ennreal (K dx), ← tsum_fintype (L := .unconditional _) (K dx),
              (K dx).tsum_coe]
          rw [← mul_add, hK, mul_one]
        · intro d hd'
          exact tsum_eq_zero_iff.mpr fun m ↦ by
            have hne : (⟨dx, false⟩ : SectorState D) ≠ ⟨d, false⟩ := fun h ↦
              hd' (congrArg SectorState.data h).symm
            simp [T, SectorState.equivProd, hne]
      · simp only [↓reduceIte]
        exact tsum_eq_zero_iff.mpr fun y ↦ by
          have hne : (⟨dx, true⟩ : SectorState D) ≠ ⟨y.data, false⟩ := fun h ↦
            Bool.false_ne_true.symm (congrArg SectorState.mem h)
          simp [T, hne]
    have hsnd : π.snd = terminalSectorMeasure W K := by
      rw [Measure.snd, Measure.map_map measurable_snd hT,
        show Prod.snd ∘ T = (id : SectorState D → SectorState D) from rfl, Measure.map_id]
    refine (TauCeti.transportCost_le_lintegral ⟨hfst, hsnd⟩ _).trans_eq ?_
    rw [lintegral_map hd hT]
    calc ∫⁻ y : SectorState D, edist (⟨y.data, false⟩ : SectorState D) y ∂
          terminalSectorMeasure W K
        = ∫⁻ y : SectorState D, (if y.mem then (1 : ℝ≥0∞) else 0) ∂
            terminalSectorMeasure W K := by
          refine lintegral_congr fun y ↦ ?_
          rcases y with ⟨dy, my⟩; cases my
          · simp
          · dsimp only
            rw [sectorState_edist_of_eq_ne (x := ⟨dy, false⟩) (y := ⟨dy, true⟩) rfl
              Bool.false_ne_true]
            simp
      _ = ENNReal.ofReal (encoderMass W (encoderProb K)) := hmem_int
  · refine TauCeti.le_transportCost fun π hπ ↦ ?_
    have hnull : π {z : SectorState D × SectorState D | z.1.mem = true} = 0 := by
      have hpre : {z : SectorState D × SectorState D | z.1.mem = true} =
          Prod.fst ⁻¹' {x : SectorState D | x.mem = true} := by rfl
      rw [hpre, ← Measure.fst_apply MeasurableSet.of_discrete, hπ.fst_eq, resetSectorMeasure_def,
        PMF.toMeasure_apply_fintype]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hx : x ∈ ({y : SectorState D | y.mem = true} : Set (SectorState D))
      · have hxm : x.mem = true := hx; simp [hx, hxm]
      · simp [hx]
    have hae : ∀ᵐ z ∂π, z.1.mem = false := by
      rw [ae_iff]; convert hnull using 2; ext z; simp
    have hle : (fun z : SectorState D × SectorState D ↦ if z.2.mem then (1 : ℝ≥0∞) else 0) ≤ᵐ[π]
        (fun z : SectorState D × SectorState D ↦ edist z.1 z.2) :=
      hae.mono fun z hz ↦ by
        cases hzm : z.2.mem
        · simp [hzm]
        · simp only [hzm, ↓reduceIte]
          exact sectorState_one_le_edist_of_mem_ne (show z.1.mem ≠ z.2.mem by simp [hz, hzm])
    calc ENNReal.ofReal (encoderMass W (encoderProb K))
        = ∫⁻ y : SectorState D, (if y.mem then (1 : ℝ≥0∞) else 0) ∂
            terminalSectorMeasure W K := hmem_int.symm
      _ = ∫⁻ z : SectorState D × SectorState D, (if z.2.mem then (1 : ℝ≥0∞) else 0) ∂π :=
          (hπ.lintegral_comp_snd Measurable.of_discrete.aemeasurable).symm
      _ ≤ ∫⁻ z : SectorState D × SectorState D, edist z.1 z.2 ∂π := lintegral_mono_ae hle

/-- Sector-restricted Wasserstein transport cost of `encoderChannel k hk` equals `q(k)`. -/
theorem wassersteinEDist_resetSectorMeasure_encoderChannel [Fintype D]
    (W : DiscreteChannel Bool D) {k : D → ℝ} (hk : IsEncoder k) :
    TauCeti.wassersteinEDist 1 (resetSectorMeasure W)
        (terminalSectorMeasure W (encoderChannel k hk)) =
      ENNReal.ofReal (encoderMass W k) := by
  rw [wassersteinEDist_resetSectorMeasure_terminalSectorMeasure, encoderProb_encoderChannel]

end SectorTransport

section FeasibilitySets

variable {D : Type*}

/-- Task-feasible encoder set $\mathcal{F}_\varepsilon = \{K : e(K) \le \varepsilon\}$. -/
def taskFeasible (W : DiscreteChannel Bool D) (ε : ℝ) : Set (DiscreteChannel D Bool) :=
  {K | bayesRisk W K ≤ ε}

/-- Definitional expansion of `taskFeasible`. -/
lemma taskFeasible_def (W : DiscreteChannel Bool D) (ε : ℝ) :
    taskFeasible W ε = {K | bayesRisk W K ≤ ε} := by rfl

@[simp, grind =]
theorem mem_taskFeasible_iff {W : DiscreteChannel Bool D} {ε : ℝ} {K : DiscreteChannel D Bool} :
    K ∈ taskFeasible W ε ↔ bayesRisk W K ≤ ε := Iff.rfl

/-- Information-feasible encoder set $\mathcal{G}_R = \{K : I(Y; M) \ge R\}$. -/
def infoFeasible (W : DiscreteChannel Bool D) (R : ℝ) : Set (DiscreteChannel D Bool) :=
  {K | R ≤ targetMI W K}

/-- Definitional expansion of `infoFeasible`. -/
lemma infoFeasible_def (W : DiscreteChannel Bool D) (R : ℝ) :
    infoFeasible W R = {K | R ≤ targetMI W K} := by rfl

@[simp, grind =]
theorem mem_infoFeasible_iff {W : DiscreteChannel Bool D} {R : ℝ} {K : DiscreteChannel D Bool} :
    K ∈ infoFeasible W R ↔ R ≤ targetMI W K := Iff.rfl

/-- Minimum target mutual information threshold
$R_D^Y(\varepsilon) = \inf_{K \in \mathcal{F}_\varepsilon} I(Y; M)$ (in nats). -/
def minTargetInfo (W : DiscreteChannel Bool D) (ε : ℝ) : ℝ :=
  sInf (targetMI W '' taskFeasible W ε)

/-- Definitional expansion of `minTargetInfo`. -/
lemma minTargetInfo_def (W : DiscreteChannel Bool D) (ε : ℝ) :
    minTargetInfo W ε = sInf (targetMI W '' taskFeasible W ε) := by rfl

/-- The image of any encoder set under `targetMI W` is bounded below by `0`. -/
theorem bddBelow_targetMI_image (W : DiscreteChannel Bool D) (S : Set (DiscreteChannel D Bool)) :
    BddBelow (targetMI W '' S) :=
  ⟨0, by rintro _ ⟨K, _, rfl⟩; exact targetMI_nonneg W K⟩

/-- Lower bound characterization for `minTargetInfo` when `taskFeasible W ε` is nonempty. -/
theorem le_minTargetInfo_of_nonempty (W : DiscreteChannel Bool D) (ε : ℝ)
    (h : (taskFeasible W ε).Nonempty) {R : ℝ} (hR : ∀ K ∈ taskFeasible W ε, R ≤ targetMI W K) :
    R ≤ minTargetInfo W ε :=
  le_csInf (h.image _) (by rintro _ ⟨K, hK, rfl⟩; exact hR K hK)

/-- **Task-to-information feasibility inclusion**: $\mathcal{F}_\varepsilon \subseteq
\mathcal{G}_{R_D^Y(\varepsilon)}$. -/
theorem taskFeasible_subset_infoFeasible (W : DiscreteChannel Bool D) (ε : ℝ) :
    taskFeasible W ε ⊆ infoFeasible W (minTargetInfo W ε) := by
  intro K hK
  rw [mem_infoFeasible_iff, minTargetInfo_def]
  exact csInf_le (bddBelow_targetMI_image W (taskFeasible W ε)) ⟨K, hK, rfl⟩

/-- **Statistical feasibility characterization**: on a finite observation alphabet,
`taskFeasible W ε` is nonempty iff $\varepsilon \ge r$. -/
theorem taskFeasible_nonempty_iff [Fintype D] (W : DiscreteChannel Bool D) (ε : ℝ) :
    (taskFeasible W ε).Nonempty ↔ bayesFloor W ≤ ε := by
  refine ⟨fun ⟨K, hK⟩ ↦ (bayesFloor_le_bayesRisk W K).trans hK, fun hε ↦ ?_⟩
  refine ⟨encoderChannel (bayesOptimalEncoder W) (isEncoder_bayesOptimalEncoder W), ?_⟩
  rw [mem_taskFeasible_iff, bayesRisk_bayesOptimalEncoder]
  exact hε

end FeasibilitySets

end Papers.arxiv_2610_00291
