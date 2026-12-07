module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xuening Wu, "When Information Is Not Enough: Accuracy-Constrained Thermodynamic Costs of Binary
Classification", arXiv:2610.00291 (v1), https://arxiv.org/abs/2610.00291v1. Original paper copyright
(c) 2026 Xuening Wu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2610_00291.ChannelTransport
public import Papers.arxiv_2610_00291.EntropyCalculus

/-!
# Direct Observation Binary Representation Gap

Formalization of Section 5 and Appendix A of
*When Information Is Not Enough: Accuracy-Constrained Thermodynamic Costs of Binary Classification*
(`arXiv:2610.00291v1`).

For direct observation $D = Y$ (`discreteChannelId Bool`), a binary-memory encoder $K$ is
parameterized by crossover probabilities $a = \mathbb{P}(M = 1 \mid Y = 0)$ and
$b = \mathbb{P}(M = 1 \mid Y = 1)$, with transport cost $q = (a + b)/2$, Bayes classification
error $e(K) = (1 - |b - a|)/2$, and target mutual information
$I(K) = h_2(q) - \frac{1}{2} h_2(a) - \frac{1}{2} h_2(b)$.

## Main declarations

- `directObsChannel`: direct observation channel `discreteChannelId Bool`.
- `directMass`, `directRisk`, `directMI`, and agreement lemmas with `encoderMass`, `bayesRisk`,
  `targetMI`, and `wassersteinEDist_resetSectorMeasure_terminalSectorMeasure`.
- `directTaskOptTransport` ($W^*_{\mathrm{task}}(\varepsilon)$) and
  `directInfoOptTransport` ($W^*_{\mathrm{info}}(R)$).
- `directRDOptEncoder` ($(\varepsilon, 1 - \varepsilon)$),
  `directTaskOptEncoder` ($(0, 1 - 2\varepsilon)$), and
  `directInfoOptEncoder` ($(0, 2 q_\varepsilon)$).
- `minTargetInfo_directObsChannel`:
  $R_Y^Y(\varepsilon) = R(\varepsilon) = \ln 2 - h_2(\varepsilon)$.
- `directTaskOptTransport_eq`: $W^*_{\mathrm{task}}(\varepsilon) = 1/2 - \varepsilon$.
- `directInfoOptTransport_rateDistortion`: $W^*_{\mathrm{info}}(R(\varepsilon)) = q_\varepsilon$.
- `direct_binary_representation_gap` (Theorem 4): strict representation gap
  $\Delta_W(\varepsilon) = 1/2 - \varepsilon - q_\varepsilon > 0$, characterization of optimal and
  label-swapped encoders, and error violation
  $e(0, 2 q_\varepsilon) = 1/2 - q_\varepsilon > \varepsilon$.
- `direct_three_objectives_comparison` (Table 1): comparison of rate-distortion, task-transport,
  and information-transport optimal encoders.

## Source correspondence

In `main.tex` (`arXiv:2610.00291v1`):

- Section 5, Eqs. (22)–(32),
  Theorem 4, and Table 1 (Section 5.2).
- Appendix A, Steps 1–4.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2610_00291

section DirectObservationChannel

/-- Direct observation channel $D = Y$ on `Bool`. -/
abbrev directObsChannel : DiscreteChannel Bool Bool := PMF.pure

private lemma toReal_directObsChannel_apply (y d : Bool) :
    (directObsChannel y d).toReal = if y = d then 1 else 0 := by
  rw [directObsChannel, PMF.pure_apply]
  by_cases h : d = y
  · subst h; simp
  · have hy : y ≠ d := Ne.symm h
    simp [h, hy]

/-- Under `directObsChannel`, every observation weight equals $1/2$. -/
@[simp, grind =]
theorem obsWeight_directObsChannel (d : Bool) : obsWeight directObsChannel d = 1 / 2 := by
  cases d <;> simp [obsWeight_def]

/-- Under `directObsChannel`, `postScore false = -1` and `postScore true = 1`. -/
@[simp, grind =]
theorem postScore_directObsChannel (d : Bool) :
    postScore directObsChannel d = if d then 1 else -1 := by
  cases d <;>
    · simp only [postScore_def, toReal_directObsChannel_apply]; norm_num

/-- Under `directObsChannel`, total posterior contrast equals $1/2$. -/
@[simp, grind =]
theorem totalContrast_directObsChannel : totalContrast directObsChannel = 1 / 2 := by
  rw [totalContrast_def, Fintype.sum_bool]
  simp only [obsWeight_directObsChannel, postScore_directObsChannel]
  norm_num

/-- Under `directObsChannel`, the Bayes error floor equals $0$. -/
@[simp, grind =]
theorem bayesFloor_directObsChannel : bayesFloor directObsChannel = 0 := by
  rw [bayesFloor_def, totalContrast_directObsChannel]; norm_num

/-- `directObsChannel` with `Bool.not` is an informative symmetric binary experiment. -/
theorem isSymmBinaryExperiment_directObsChannel :
    IsSymmBinaryExperiment directObsChannel Bool.not := by
  refine isSymmBinaryExperiment_iff.mpr ⟨Bool.not_not, fun d ↦ ?_, fun d ↦ ?_, ?_⟩
  · cases d <;> simp [directObsChannel, PMF.pure_apply]
  · simp
  · simp

/-- Direct-observation transport cost $q = (a + b) / 2$. -/
def directMass (a b : ℝ) : ℝ := (a + b) / 2

/-- Definitional expansion of `directMass`. -/
lemma directMass_def (a b : ℝ) : directMass a b = (a + b) / 2 := by rfl

/-- Direct-observation Bayes error $e(a, b) = (1 - |b - a|) / 2$. -/
def directRisk (a b : ℝ) : ℝ := (1 - |b - a|) / 2

/-- Definitional expansion of `directRisk`. -/
lemma directRisk_def (a b : ℝ) : directRisk a b = (1 - |b - a|) / 2 := by rfl

/-- Direct-observation target mutual information
$I(a, b) = h_2((a + b)/2) - \frac{1}{2} h_2(a) - \frac{1}{2} h_2(b)$. -/
def directMI (a b : ℝ) : ℝ :=
  Real.binEntropy ((a + b) / 2) - (Real.binEntropy a + Real.binEntropy b) / 2

/-- Definitional expansion of `directMI`. -/
lemma directMI_def (a b : ℝ) :
    directMI a b = Real.binEntropy ((a + b) / 2) - (Real.binEntropy a + Real.binEntropy b) / 2 := by
  rfl

/-- `directMI a b` equals `miCurve ((a + b) / 2) ((b - a) / 2)`. -/
theorem directMI_eq_miCurve (a b : ℝ) :
    directMI a b = miCurve ((a + b) / 2) ((b - a) / 2) := by
  rw [directMI_def, miCurve_def]
  have h1 : (a + b) / 2 - (b - a) / 2 = a := by ring
  have h2 : (a + b) / 2 + (b - a) / 2 = b := by ring
  rw [h1, h2]

/-- Transport mass under `directObsChannel` equals `directMass (k false) (k true)`. -/
theorem encoderMass_directObsChannel (k : Bool → ℝ) :
    encoderMass directObsChannel k = directMass (k false) (k true) := by
  rw [encoderMass_def, Fintype.sum_bool, obsWeight_directObsChannel, obsWeight_directObsChannel,
    directMass_def]
  ring

/-- Posterior contrast under `directObsChannel` equals `(k true - k false) / 2`. -/
theorem encoderContrast_directObsChannel (k : Bool → ℝ) :
    encoderContrast directObsChannel k = (k true - k false) / 2 := by
  rw [encoderContrast_def, Fintype.sum_bool, obsWeight_directObsChannel,
    obsWeight_directObsChannel, postScore_directObsChannel, postScore_directObsChannel]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

/-- Bayes risk under `directObsChannel` equals
`directRisk (encoderProb K false) (encoderProb K true)`. -/
theorem bayesRisk_directObsChannel (K : DiscreteChannel Bool Bool) :
    bayesRisk directObsChannel K = directRisk (encoderProb K false) (encoderProb K true) := by
  rw [bayesRisk_eq_half_sub_abs_encoderContrast, encoderContrast_directObsChannel, directRisk_def,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

/-- Target mutual information under `directObsChannel` equals
`directMI (encoderProb K false) (encoderProb K true)`. -/
theorem targetMI_directObsChannel (K : DiscreteChannel Bool Bool) :
    targetMI directObsChannel K = directMI (encoderProb K false) (encoderProb K true) := by
  rw [targetMI_eq, encoderMass_directObsChannel, encoderContrast_directObsChannel, directMass_def,
    directMI_def]
  have h1 : (encoderProb K false + encoderProb K true) / 2 -
      (encoderProb K true - encoderProb K false) / 2 = encoderProb K false := by ring
  have h2 : (encoderProb K false + encoderProb K true) / 2 +
      (encoderProb K true - encoderProb K false) / 2 = encoderProb K true := by ring
  rw [h1, h2]

/-- Sector Wasserstein transport cost under `directObsChannel` equals `directMass a b`. -/
theorem wassersteinEDist_directObsChannel (K : DiscreteChannel Bool Bool) :
    TauCeti.wassersteinEDist 1 (resetSectorMeasure directObsChannel)
        (terminalSectorMeasure directObsChannel K) =
      ENNReal.ofReal (directMass (encoderProb K false) (encoderProb K true)) := by
  rw [wassersteinEDist_resetSectorMeasure_terminalSectorMeasure, encoderMass_directObsChannel]

/-- Binary-parameter encoder `Bool → ℝ` with `k false = a` and `k true = b`. -/
def binaryPairKernel (a b : ℝ) : Bool → ℝ := fun y ↦ if y then b else a

/-- Definitional expansion of `binaryPairKernel`. -/
lemma binaryPairKernel_def (a b : ℝ) : binaryPairKernel a b = fun y ↦ if y then b else a := by rfl

@[simp, grind =]
theorem binaryPairKernel_false (a b : ℝ) : binaryPairKernel a b false = a := by rfl

@[simp, grind =]
theorem binaryPairKernel_true (a b : ℝ) : binaryPairKernel a b true = b := by rfl

/-- `binaryPairKernel a b` is a valid encoder iff `a, b ∈ [0, 1]`. -/
theorem isEncoder_binaryPairKernel_iff {a b : ℝ} :
    IsEncoder (binaryPairKernel a b) ↔ a ∈ Icc (0 : ℝ) 1 ∧ b ∈ Icc (0 : ℝ) 1 := by
  rw [isEncoder_iff, Bool.forall_bool]
  simp [mem_Icc]

/-- Minimum transport cost among task-feasible direct-observation encoders:
$W^*_{\mathrm{task}}(\varepsilon) = \inf_{K \in \mathcal{F}_\varepsilon} q(K)$. -/
def directTaskOptTransport (ε : ℝ) : ℝ :=
  sInf {q : ℝ | ∃ K ∈ taskFeasible directObsChannel ε,
    encoderMass directObsChannel (encoderProb K) = q}

/-- Definitional expansion of `directTaskOptTransport`. -/
lemma directTaskOptTransport_def (ε : ℝ) :
    directTaskOptTransport ε =
      sInf {q : ℝ | ∃ K ∈ taskFeasible directObsChannel ε,
        encoderMass directObsChannel (encoderProb K) = q} := by rfl

/-- Minimum transport cost among information-feasible direct-observation encoders:
$W^*_{\mathrm{info}}(R) = \inf_{K \in \mathcal{G}_R} q(K)$. -/
def directInfoOptTransport (R : ℝ) : ℝ :=
  sInf {q : ℝ | ∃ K ∈ infoFeasible directObsChannel R,
    encoderMass directObsChannel (encoderProb K) = q}

/-- Definitional expansion of `directInfoOptTransport`. -/
lemma directInfoOptTransport_def (R : ℝ) :
    directInfoOptTransport R =
      sInf {q : ℝ | ∃ K ∈ infoFeasible directObsChannel R,
        encoderMass directObsChannel (encoderProb K) = q} := by rfl

private lemma bddBelow_directTaskSet (ε : ℝ) :
    BddBelow {q : ℝ | ∃ K ∈ taskFeasible directObsChannel ε,
      encoderMass directObsChannel (encoderProb K) = q} :=
  ⟨0, by rintro _ ⟨K, _, rfl⟩; exact encoderMass_nonneg directObsChannel (isEncoder_encoderProb K)⟩

private lemma bddBelow_directInfoSet (R : ℝ) :
    BddBelow {q : ℝ | ∃ K ∈ infoFeasible directObsChannel R,
      encoderMass directObsChannel (encoderProb K) = q} :=
  ⟨0, by rintro _ ⟨K, _, rfl⟩; exact encoderMass_nonneg directObsChannel (isEncoder_encoderProb K)⟩

/-- Rate-distortion symmetric encoder `(a, b) = (ε, 1 - ε)`. -/
def directRDOptEncoder (ε : ℝ) : Bool → ℝ := binaryPairKernel ε (1 - ε)

/-- Task-transport optimal Z-channel encoder `(a, b) = (0, 1 - 2ε)`. -/
def directTaskOptEncoder (ε : ℝ) : Bool → ℝ := binaryPairKernel 0 (1 - 2 * ε)

/-- Information-transport optimal Z-channel encoder `(a, b) = (0, 2 q_ε)`. -/
def directInfoOptEncoder (ε : ℝ) : Bool → ℝ := binaryPairKernel 0 (2 * directInfoOptCost ε)

/-- `directRDOptEncoder ε` is a valid encoder for `ε ∈ [0, 1]`. -/
theorem isEncoder_directRDOptEncoder {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsEncoder (directRDOptEncoder ε) :=
  isEncoder_binaryPairKernel_iff.mpr ⟨⟨hε0, hε1⟩, ⟨by linarith, by linarith⟩⟩

/-- `directTaskOptEncoder ε` is a valid encoder for `ε ∈ [0, 1 / 2]`. -/
theorem isEncoder_directTaskOptEncoder {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    IsEncoder (directTaskOptEncoder ε) :=
  isEncoder_binaryPairKernel_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, ⟨by linarith, by linarith⟩⟩

/-- `directInfoOptEncoder ε` is a valid encoder for `ε ∈ [0, 1 / 2]`. -/
theorem isEncoder_directInfoOptEncoder {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 2)) :
    IsEncoder (directInfoOptEncoder ε) := by
  have hq := directInfoOptCost_mem_Icc hε
  exact isEncoder_binaryPairKernel_iff.mpr
    ⟨⟨le_rfl, zero_le_one⟩, ⟨by linarith [hq.1], by linarith [hq.2]⟩⟩

/-- Properties of `directRDOptEncoder ε` for `ε ∈ [0, 1 / 2]`. -/
theorem directRDOptEncoder_props {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    let hK := isEncoder_directRDOptEncoder hε0 (hε1.trans (by norm_num))
    bayesRisk directObsChannel (encoderChannel (directRDOptEncoder ε) hK) = ε ∧
      targetMI directObsChannel (encoderChannel (directRDOptEncoder ε) hK) = rateDistortion ε ∧
      encoderMass directObsChannel (directRDOptEncoder ε) = 1 / 2 := by
  dsimp only
  have hK := isEncoder_directRDOptEncoder hε0 (hε1.trans (by norm_num))
  refine ⟨?_, ?_, ?_⟩
  · rw [bayesRisk_directObsChannel, encoderProb_encoderChannel, directRDOptEncoder,
      binaryPairKernel_false, binaryPairKernel_true, directRisk_def,
      abs_of_nonneg (by linarith)]
    ring
  · rw [targetMI_directObsChannel, encoderProb_encoderChannel, directRDOptEncoder,
      binaryPairKernel_false, binaryPairKernel_true, directMI_def, rateDistortion_def,
      show (ε + (1 - ε)) / 2 = 2⁻¹ by norm_num, Real.binEntropy_two_inv,
      Real.binEntropy_one_sub]
    ring
  · rw [encoderMass_directObsChannel, directRDOptEncoder, binaryPairKernel_false,
      binaryPairKernel_true, directMass_def]
    ring

/-- Properties of `directTaskOptEncoder ε` for `ε ∈ [0, 1 / 2]`. -/
theorem directTaskOptEncoder_props {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    let hK := isEncoder_directTaskOptEncoder hε0 hε1
    bayesRisk directObsChannel (encoderChannel (directTaskOptEncoder ε) hK) = ε ∧
      targetMI directObsChannel (encoderChannel (directTaskOptEncoder ε) hK) =
        directInfoBoundary (1 / 2 - ε) ∧
      encoderMass directObsChannel (directTaskOptEncoder ε) = 1 / 2 - ε := by
  dsimp only
  have hK := isEncoder_directTaskOptEncoder hε0 hε1
  refine ⟨?_, ?_, ?_⟩
  · rw [bayesRisk_directObsChannel, encoderProb_encoderChannel, directTaskOptEncoder,
      binaryPairKernel_false, binaryPairKernel_true, directRisk_def,
      abs_of_nonneg (by linarith)]
    ring
  · rw [targetMI_directObsChannel, encoderProb_encoderChannel, directTaskOptEncoder,
      binaryPairKernel_false, binaryPairKernel_true, directMI_def, directInfoBoundary_def,
      Real.binEntropy_zero, show (0 + (1 - 2 * ε)) / 2 = 1 / 2 - ε by ring,
      show 2 * (1 / 2 - ε) = 1 - 2 * ε by ring]
    ring
  · rw [encoderMass_directObsChannel, directTaskOptEncoder, binaryPairKernel_false,
      binaryPairKernel_true, directMass_def]
    ring

/-- Properties of `directInfoOptEncoder ε` for `ε ∈ [0, 1 / 2]`. -/
theorem directInfoOptEncoder_props {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 2)) :
    let hK := isEncoder_directInfoOptEncoder hε
    bayesRisk directObsChannel (encoderChannel (directInfoOptEncoder ε) hK) =
        1 / 2 - directInfoOptCost ε ∧
      targetMI directObsChannel (encoderChannel (directInfoOptEncoder ε) hK) =
        rateDistortion ε ∧
      encoderMass directObsChannel (directInfoOptEncoder ε) = directInfoOptCost ε := by
  dsimp only
  have hK := isEncoder_directInfoOptEncoder hε
  have hq := directInfoOptCost_mem_Icc hε
  refine ⟨?_, ?_, ?_⟩
  · rw [bayesRisk_directObsChannel, encoderProb_encoderChannel, directInfoOptEncoder,
      binaryPairKernel_false, binaryPairKernel_true, directRisk_def,
      abs_of_nonneg (by linarith [hq.1])]
    ring
  · rw [targetMI_directObsChannel, encoderProb_encoderChannel, directInfoOptEncoder,
      binaryPairKernel_false, binaryPairKernel_true, directMI_def,
      ← directInfoBoundary_directInfoOptCost hε, directInfoBoundary_def,
      Real.binEntropy_zero, show (0 + 2 * directInfoOptCost ε) / 2 =
        directInfoOptCost ε by ring]
    ring
  · rw [encoderMass_directObsChannel, directInfoOptEncoder, binaryPairKernel_false,
      binaryPairKernel_true, directMass_def]
    ring

/-- **Step 1 of Appendix A**: for $\varepsilon \in [0, 1/2]$, the minimum target mutual information
among task-feasible direct-observation encoders equals $R(\varepsilon) = \ln 2 - h_2(\varepsilon)$.
-/
theorem minTargetInfo_directObsChannel {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    minTargetInfo directObsChannel ε = rateDistortion ε := by
  have hK_rd := isEncoder_directRDOptEncoder hε0 (hε1.trans (by norm_num))
  obtain ⟨hrisk, hmi, _⟩ := directRDOptEncoder_props hε0 hε1
  have hmem : encoderChannel (directRDOptEncoder ε) hK_rd ∈ taskFeasible directObsChannel ε := by
    rw [mem_taskFeasible_iff]; exact hrisk.le
  refine le_antisymm ?_ ?_
  · rw [minTargetInfo_def, ← hmi]
    exact csInf_le (bddBelow_targetMI_image directObsChannel (taskFeasible directObsChannel ε))
      ⟨encoderChannel (directRDOptEncoder ε) hK_rd, hmem, rfl⟩
  · refine le_minTargetInfo_of_nonempty directObsChannel ε ⟨_, hmem⟩ fun K hK ↦ ?_
    rw [mem_taskFeasible_iff] at hK
    have hfano := log_two_sub_binEntropy_bayesRisk_le_targetMI directObsChannel K
    have herr_nonneg : 0 ≤ bayesRisk directObsChannel K := bayesRisk_nonneg directObsChannel K
    have hrd_mono : rateDistortion ε ≤ rateDistortion (bayesRisk directObsChannel K) :=
      rateDistortion_strictAntiOn.antitoneOn ⟨herr_nonneg, hK.trans hε1⟩ ⟨hε0, hε1⟩ hK
    rw [← rateDistortion_def] at hfano
    exact hrd_mono.trans hfano

/-- **Step 2 of Appendix A**: for $\varepsilon \in [0, 1/2]$, the optimal task-constrained
transport cost equals $W^*_{\mathrm{task}}(\varepsilon) = 1/2 - \varepsilon$. -/
theorem directTaskOptTransport_eq {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    directTaskOptTransport ε = 1 / 2 - ε := by
  have hK_task := isEncoder_directTaskOptEncoder hε0 hε1
  obtain ⟨hrisk, _, hmass⟩ := directTaskOptEncoder_props hε0 hε1
  have hmem : encoderChannel (directTaskOptEncoder ε) hK_task ∈
      taskFeasible directObsChannel ε := by
    rw [mem_taskFeasible_iff]; exact hrisk.le
  refine le_antisymm ?_ ?_
  · rw [directTaskOptTransport_def, ← hmass,
      ← encoderProb_encoderChannel (directTaskOptEncoder ε) hK_task]
    exact csInf_le (bddBelow_directTaskSet ε) ⟨_, hmem, rfl⟩
  · rw [directTaskOptTransport_def]
    refine le_csInf ⟨_, ⟨_, hmem, rfl⟩⟩ ?_
    rintro q ⟨K, hK, rfl⟩
    rw [mem_taskFeasible_iff, bayesRisk_directObsChannel, directRisk_def] at hK
    have ha0 : 0 ≤ encoderProb K false := (isEncoder_encoderProb K).nonneg false
    have hb0 : 0 ≤ encoderProb K true := (isEncoder_encoderProb K).nonneg true
    have habs : 1 - 2 * ε ≤ |encoderProb K true - encoderProb K false| := by linarith
    have hab_le : |encoderProb K true - encoderProb K false| ≤
        encoderProb K false + encoderProb K true := by
      rw [abs_le]; constructor <;> linarith
    rw [encoderMass_directObsChannel, directMass_def]
    linarith

/-- **Step 3 of Appendix A**: for $\varepsilon \in [0, 1/2]$, the optimal information-constrained
transport cost at threshold $R(\varepsilon)$ equals
$W^*_{\mathrm{info}}(R(\varepsilon)) = q_\varepsilon$. -/
theorem directInfoOptTransport_rateDistortion {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    directInfoOptTransport (rateDistortion ε) = directInfoOptCost ε := by
  have hε_mem : ε ∈ Icc (0 : ℝ) (1 / 2) := ⟨hε0, hε1⟩
  have hK_info := isEncoder_directInfoOptEncoder hε_mem
  obtain ⟨_, hmi, hmass⟩ := directInfoOptEncoder_props hε_mem
  have hmem : encoderChannel (directInfoOptEncoder ε) hK_info ∈
      infoFeasible directObsChannel (rateDistortion ε) := by
    rw [mem_infoFeasible_iff]; exact hmi.ge
  refine le_antisymm ?_ ?_
  · rw [directInfoOptTransport_def, ← hmass,
      ← encoderProb_encoderChannel (directInfoOptEncoder ε) hK_info]
    exact csInf_le (bddBelow_directInfoSet (rateDistortion ε)) ⟨_, hmem, rfl⟩
  · rw [directInfoOptTransport_def]
    refine le_csInf ⟨_, ⟨_, hmem, rfl⟩⟩ ?_
    rintro q ⟨K, hK, rfl⟩
    rw [mem_infoFeasible_iff, targetMI_directObsChannel] at hK
    set a := encoderProb K false
    set b := encoderProb K true
    have ha : a ∈ Icc (0 : ℝ) 1 :=
      ⟨(isEncoder_encoderProb K).nonneg false, (isEncoder_encoderProb K).le_one false⟩
    have hb : b ∈ Icc (0 : ℝ) 1 :=
      ⟨(isEncoder_encoderProb K).nonneg true, (isEncoder_encoderProb K).le_one true⟩
    rw [encoderMass_directObsChannel, directMass_def]
    set qK := (a + b) / 2
    have hqK_nonneg : 0 ≤ qK := by dsimp [qK]; linarith [ha.1, hb.1]
    rcases le_total qK (1 / 2) with hq_le | hq_ge
    · have habs_le : |(b - a) / 2| ≤ qK := by
        rw [abs_le]; dsimp [qK]; constructor <;> linarith [ha.1, hb.1]
      have hmi_le : directMI a b ≤ directInfoBoundary qK := by
        rw [directMI_eq_miCurve]
        exact miCurve_le_directInfoBoundary hq_le habs_le
      exact directInfoOptCost_le_of_rateDistortion_le hε_mem ⟨hqK_nonneg, hq_le⟩ (hK.trans hmi_le)
    · exact (directInfoOptCost_mem_Icc hε_mem).2.trans hq_ge

/-- **Theorem 4 (Exact binary representation gap)**:
for $0 < \varepsilon < 1/2$,
1. $W^*_{\mathrm{task}}(\varepsilon) = 1/2 - \varepsilon$ and
   $W^*_{\mathrm{info}}(R(\varepsilon)) = q_\varepsilon$ with $q_\varepsilon \in (0, 1/2)$,
2. $\Delta_W(\varepsilon) = W^*_{\mathrm{task}}(\varepsilon) - W^*_{\mathrm{info}}(R(\varepsilon))
   = 1/2 - \varepsilon - q_\varepsilon > 0$,
3. the task-optimal Z-channel $(0, 1 - 2\varepsilon)$ and its source-label-swapped counterpart
   $(1 - 2\varepsilon, 0)$ achieve risk $\varepsilon$ at transport $1/2 - \varepsilon$,
4. the information-optimal Z-channel $(0, 2 q_\varepsilon)$ and its source-label-swapped counterpart
   $(2 q_\varepsilon, 0)$ achieve target information $R(\varepsilon)$ at transport $q_\varepsilon$,
   while incurring Bayes error $1/2 - q_\varepsilon > \varepsilon$. -/
theorem direct_binary_representation_gap {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    let qε := directInfoOptCost ε
    qε ∈ Ioo (0 : ℝ) (1 / 2) ∧
      directInfoBoundary qε = rateDistortion ε ∧
      directTaskOptTransport ε = 1 / 2 - ε ∧
      directInfoOptTransport (rateDistortion ε) = qε ∧
      0 < directTaskOptTransport ε - directInfoOptTransport (rateDistortion ε) ∧
      (let hT := isEncoder_directTaskOptEncoder hε0.le hε1.le
       let hT_swap : IsEncoder (binaryPairKernel (1 - 2 * ε) 0) :=
         isEncoder_binaryPairKernel_iff.mpr ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, zero_le_one⟩⟩
       bayesRisk directObsChannel (encoderChannel (directTaskOptEncoder ε) hT) = ε ∧
         encoderMass directObsChannel (directTaskOptEncoder ε) = 1 / 2 - ε ∧
         bayesRisk directObsChannel (encoderChannel (binaryPairKernel (1 - 2 * ε) 0) hT_swap) = ε ∧
         encoderMass directObsChannel (binaryPairKernel (1 - 2 * ε) 0) = 1 / 2 - ε) ∧
      (let hI := isEncoder_directInfoOptEncoder ⟨hε0.le, hε1.le⟩
       let hq := directInfoOptCost_mem_Icc ⟨hε0.le, hε1.le⟩
       let hI_swap : IsEncoder (binaryPairKernel (2 * qε) 0) :=
         isEncoder_binaryPairKernel_iff.mpr
           ⟨⟨by linarith [hq.1], by linarith [hq.2]⟩, ⟨le_rfl, zero_le_one⟩⟩
       targetMI directObsChannel (encoderChannel (directInfoOptEncoder ε) hI) = rateDistortion ε ∧
         bayesRisk directObsChannel (encoderChannel (directInfoOptEncoder ε) hI) = 1 / 2 - qε ∧
         ε < bayesRisk directObsChannel (encoderChannel (directInfoOptEncoder ε) hI) ∧
         encoderMass directObsChannel (directInfoOptEncoder ε) = qε ∧
         targetMI directObsChannel (encoderChannel (binaryPairKernel (2 * qε) 0) hI_swap) =
           rateDistortion ε ∧
         bayesRisk directObsChannel (encoderChannel (binaryPairKernel (2 * qε) 0) hI_swap) =
           1 / 2 - qε ∧
         encoderMass directObsChannel (binaryPairKernel (2 * qε) 0) = qε) := by
  dsimp only
  have hε_mem : ε ∈ Icc (0 : ℝ) (1 / 2) := ⟨hε0.le, hε1.le⟩
  have hT_props := directTaskOptEncoder_props hε0.le hε1.le
  have hI_props := directInfoOptEncoder_props hε_mem
  have hq := directInfoOptCost_mem_Icc hε_mem
  have hq_lt : directInfoOptCost ε < 1 / 2 - ε := directInfoOptCost_lt_half_sub hε0 hε1
  have htask_eq := directTaskOptTransport_eq hε0.le hε1.le
  have hinfo_eq := directInfoOptTransport_rateDistortion hε0.le hε1.le
  refine ⟨directInfoOptCost_mem_Ioo hε0 hε1, directInfoBoundary_directInfoOptCost hε_mem,
    htask_eq, hinfo_eq, by linarith, ?_, ?_⟩
  · refine ⟨hT_props.1, hT_props.2.2, ?_, ?_⟩
    · rw [bayesRisk_directObsChannel, encoderProb_encoderChannel,
        binaryPairKernel_false, binaryPairKernel_true, directRisk_def,
        abs_of_nonpos (by linarith)]
      ring
    · rw [encoderMass_directObsChannel, binaryPairKernel_false, binaryPairKernel_true,
        directMass_def]
      ring
  · refine ⟨hI_props.2.1, hI_props.1, by linarith [hI_props.1], hI_props.2.2, ?_, ?_, ?_⟩
    · rw [targetMI_directObsChannel, encoderProb_encoderChannel,
        binaryPairKernel_false, binaryPairKernel_true, directMI_def,
        ← directInfoBoundary_directInfoOptCost hε_mem, directInfoBoundary_def,
        Real.binEntropy_zero, show (2 * directInfoOptCost ε + 0) / 2 =
          directInfoOptCost ε by ring]
      ring
    · rw [bayesRisk_directObsChannel, encoderProb_encoderChannel,
        binaryPairKernel_false, binaryPairKernel_true, directRisk_def,
        abs_of_nonpos (by linarith [hq.1])]
      ring
    · rw [encoderMass_directObsChannel, binaryPairKernel_false, binaryPairKernel_true,
        directMass_def]
      ring

/-- **Table 1 comparison (Section 5.2)**: comparison of the rate-distortion encoder
$(\varepsilon, 1 - \varepsilon)$, task-transport encoder $(0, 1 - 2\varepsilon)$, and
information-transport encoder $(0, 2 q_\varepsilon)$ for $0 < \varepsilon < 1/2$. -/
theorem direct_three_objectives_comparison {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    let hRD := isEncoder_directRDOptEncoder hε0.le (hε1.le.trans (by norm_num))
    let hT := isEncoder_directTaskOptEncoder hε0.le hε1.le
    let hI := isEncoder_directInfoOptEncoder ⟨hε0.le, hε1.le⟩
    let K_RD := encoderChannel (directRDOptEncoder ε) hRD
    let K_T := encoderChannel (directTaskOptEncoder ε) hT
    let K_I := encoderChannel (directInfoOptEncoder ε) hI
    bayesRisk directObsChannel K_RD = ε ∧
      targetMI directObsChannel K_RD = rateDistortion ε ∧
      encoderMass directObsChannel (encoderProb K_RD) = 1 / 2 ∧
      bayesRisk directObsChannel K_T = ε ∧
      rateDistortion ε < targetMI directObsChannel K_T ∧
      encoderMass directObsChannel (encoderProb K_T) = 1 / 2 - ε ∧
      ε < bayesRisk directObsChannel K_I ∧
      targetMI directObsChannel K_I = rateDistortion ε ∧
      encoderMass directObsChannel (encoderProb K_I) = directInfoOptCost ε := by
  dsimp only
  have hRD_props := directRDOptEncoder_props hε0.le hε1.le
  have hT_props := directTaskOptEncoder_props hε0.le hε1.le
  have hI_props := directInfoOptEncoder_props ⟨hε0.le, hε1.le⟩
  have hq_lt : directInfoOptCost ε < 1 / 2 - ε := directInfoOptCost_lt_half_sub hε0 hε1
  refine ⟨hRD_props.1, hRD_props.2.1, ?_, hT_props.1, ?_, ?_, ?_, hI_props.2.1, ?_⟩
  · rw [encoderProb_encoderChannel]; exact hRD_props.2.2
  · rw [hT_props.2.1]; exact rateDistortion_lt_directInfoBoundary_half_sub hε0 hε1
  · rw [encoderProb_encoderChannel]; exact hT_props.2.2
  · linarith [hI_props.1]
  · rw [encoderProb_encoderChannel]; exact hI_props.2.2

end DirectObservationChannel

end Papers.arxiv_2610_00291
