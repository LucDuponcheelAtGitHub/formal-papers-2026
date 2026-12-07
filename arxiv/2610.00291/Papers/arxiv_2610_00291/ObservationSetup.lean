module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xuening Wu, "When Information Is Not Enough: Accuracy-Constrained Thermodynamic Costs of Binary
Classification", arXiv:2610.00291 (v1), https://arxiv.org/abs/2610.00291v1. Original paper copyright
(c) 2026 Xuening Wu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.InformationTheory.ChannelCapacity.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Symmetric Binary Observation Geometry and Randomized Encoders

Formalization of observation weights, posterior confidence scores, symmetric experiments, and
randomized binary-memory encoders from Sections 3 and 4.1
of *When Information Is Not Enough: Accuracy-Constrained Thermodynamic Costs of Binary
Classification* (`arXiv:2610.00291v1`).

## Main declarations

- `obsWeight`, `obsWeight_def`, `obsWeight_nonneg`, `obsWeight_le_one`,
  `obsWeight_eq_toReal_channelOutputPMF`, `obsWeight_sum_eq_one`.
- `postScore`, `postScore_def`, `obsWeight_mul_postScore`, `abs_postScore_le_one`,
  `neg_one_le_postScore`, `postScore_le_one`, `postScore_eq_two_mul_div`,
  `postScore_eq_two_mul_fiberCond_sub_one`.
- `totalContrast`, `totalContrast_def`, `totalContrast_nonneg`,
  `sum_obsWeight_mul_postScore_eq_zero`, `sum_obsWeight_abs_postScore_eq`, `totalContrast_le_half`,
  `bayesFloor`, `bayesFloor_def`, `bayesFloor_nonneg`, `bayesFloor_le_half`.
- `IsSymmBinaryExperiment`, `isSymmBinaryExperiment_def`, `isSymmBinaryExperiment_iff`,
  `channel_true_involutive`, `obsWeight_involutive`, `postScore_involutive`,
  `bayesFloor_lt_half`, `nonempty_of_isSymmBinaryExperiment`, `exists_isSymmBinaryExperiment_bool`.
- `IsEncoder`, `isEncoder_def`, `isEncoder_iff`, `encoderChannel`, `encoderChannel_apply`,
  `encoderProb`, `isEncoder_encoderProb`, `encoderProb_encoderChannel`,
  `encoderChannel_encoderProb`, `encoderComplement`, `channelComplement`,
  `bayesOptimalEncoder`, `isEncoder_bayesOptimalEncoder`.
- `encoderMass`, `encoderContrast`, `encoderMass_encoderComplement`,
  `encoderContrast_encoderComplement`, `encoderMass_sub_encoderContrast_eq`,
  `encoderMass_add_encoderContrast_eq`, `encoderMass_nonneg`, `encoderMass_le_one`,
  `abs_encoderContrast_le_totalContrast`, `encoderMass_sub_encoderContrast_nonneg`,
  `encoderMass_sub_encoderContrast_le_one`, `encoderMass_add_encoderContrast_nonneg`,
  `encoderMass_add_encoderContrast_le_one`, `neg_encoderMass_le_encoderContrast`,
  `encoderContrast_le_encoderMass`, `neg_one_sub_encoderMass_le_encoderContrast`,
  `encoderContrast_le_one_sub_encoderMass`, `encoderContrast_bayesOptimalEncoder`,
  `encoderMass_bayesOptimalEncoder_of_symm`.

## Source correspondence

In `main.tex` (`arXiv:2610.00291v1`):

- Section 3: `IsEncoder`, `encoderChannel`, `encoderProb`,
  `encoderComplement`, `channelComplement`, `encoderMass`.
- Section 4.1: `obsWeight`, `postScore`, `totalContrast`, `bayesFloor`,
  `IsSymmBinaryExperiment`, `obsWeight_involutive`, `postScore_involutive`, `encoderContrast`,
  and the channel-row identities $q - A = \sum_d W(d \mid 0) k_d$,
  $q + A = \sum_d W(d \mid 1) k_d$.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2610_00291

section ObservationGeometry

variable {D : Type*}

private lemma toReal_uniformBool (b : Bool) : (PMF.uniformFintype Bool b).toReal = 1 / 2 := by
  rw [PMF.uniformFintype_apply, Fintype.card_bool, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  norm_num

private lemma bool_add_eq_sum (f : Bool → ℝ) : ∑ b : Bool, f b = f false + f true := by
  rw [Fintype.sum_bool, add_comm]

/-- Marginal observation probability $w_d = \frac{1}{2}(W(d \mid 0) + W(d \mid 1))$. -/
def obsWeight (W : DiscreteChannel Bool D) (d : D) : ℝ :=
  ((W false d).toReal + (W true d).toReal) / 2

/-- Definitional expansion of `obsWeight`. -/
lemma obsWeight_def (W : DiscreteChannel Bool D) (d : D) :
    obsWeight W d = ((W false d).toReal + (W true d).toReal) / 2 := by rfl

/-- Observation weights are nonnegative. -/
theorem obsWeight_nonneg (W : DiscreteChannel Bool D) (d : D) : 0 ≤ obsWeight W d := by
  rw [obsWeight_def]
  exact div_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (by norm_num)

/-- Observation weights are at most `1`. -/
theorem obsWeight_le_one (W : DiscreteChannel Bool D) (d : D) : obsWeight W d ≤ 1 := by
  rw [obsWeight_def]
  have hf : (W false d).toReal ≤ 1 :=
    ENNReal.toReal_mono ENNReal.one_ne_top ((W false).coe_le_one d)
  have ht : (W true d).toReal ≤ 1 :=
    ENNReal.toReal_mono ENNReal.one_ne_top ((W true).coe_le_one d)
  linarith

/-- `obsWeight W d` coincides with `(channelOutputPMF (PMF.uniformFintype Bool) W d).toReal`. -/
theorem obsWeight_eq_toReal_channelOutputPMF (W : DiscreteChannel Bool D) (d : D) :
    obsWeight W d = (channelOutputPMF (PMF.uniformFintype Bool) W d).toReal := by
  rw [toReal_channelOutputPMF_apply, bool_add_eq_sum, toReal_uniformBool, toReal_uniformBool,
    obsWeight_def]; ring

/-- Posterior confidence score $s_d = \frac{W(d \mid 1) - W(d \mid 0)}{W(d \mid 0) + W(d \mid 1)}$
(equal to $2\,\mathbb{P}(Y = 1 \mid D = d) - 1$ when $w_d > 0$). -/
def postScore (W : DiscreteChannel Bool D) (d : D) : ℝ :=
  ((W true d).toReal - (W false d).toReal) / ((W false d).toReal + (W true d).toReal)

/-- Definitional expansion of `postScore`. -/
lemma postScore_def (W : DiscreteChannel Bool D) (d : D) :
    postScore W d =
      ((W true d).toReal - (W false d).toReal) / ((W false d).toReal + (W true d).toReal) := by rfl

/-- Product identity $w_d s_d = \frac{1}{2}(W(d \mid 1) - W(d \mid 0))$. -/
theorem obsWeight_mul_postScore (W : DiscreteChannel Bool D) (d : D) :
    obsWeight W d * postScore W d = ((W true d).toReal - (W false d).toReal) / 2 := by
  rw [obsWeight_def, postScore_def]
  set f := (W false d).toReal; set t := (W true d).toReal
  have hf : 0 ≤ f := ENNReal.toReal_nonneg; have ht : 0 ≤ t := ENNReal.toReal_nonneg
  rcases eq_or_lt_of_le (add_nonneg hf ht) with h0 | hpos
  · have hf0 : f = 0 := by linarith
    have ht0 : t = 0 := by linarith
    simp [hf0, ht0]
  · have hne : f + t ≠ 0 := hpos.ne'; field_simp

/-- Posterior scores satisfy $|s_d| \le 1$. -/
theorem abs_postScore_le_one (W : DiscreteChannel Bool D) (d : D) : |postScore W d| ≤ 1 := by
  rw [postScore_def]
  set f := (W false d).toReal; set t := (W true d).toReal
  have hf : 0 ≤ f := ENNReal.toReal_nonneg; have ht : 0 ≤ t := ENNReal.toReal_nonneg
  rcases eq_or_lt_of_le (add_nonneg hf ht) with h0 | hpos
  · simp [← h0]
  · rw [abs_div, abs_of_pos hpos]
    exact div_le_one_of_le₀ (abs_le.mpr ⟨by linarith, by linarith⟩) hpos.le

/-- Posterior scores satisfy $-1 \le s_d$. -/
theorem neg_one_le_postScore (W : DiscreteChannel Bool D) (d : D) : -1 ≤ postScore W d :=
  (abs_le.mp (abs_postScore_le_one W d)).1

/-- Posterior scores satisfy $s_d \le 1$. -/
theorem postScore_le_one (W : DiscreteChannel Bool D) (d : D) : postScore W d ≤ 1 :=
  (abs_le.mp (abs_postScore_le_one W d)).2

/-- When $w_d > 0$, $s_d = 2 \frac{W(d \mid 1)}{W(d \mid 0) + W(d \mid 1)} - 1$. -/
theorem postScore_eq_two_mul_div (W : DiscreteChannel Bool D) {d : D} (hw : 0 < obsWeight W d) :
    postScore W d = 2 * ((W true d).toReal / ((W false d).toReal + (W true d).toReal)) - 1 := by
  rw [obsWeight_def] at hw
  have hpos : (W false d).toReal + (W true d).toReal ≠ 0 := by linarith
  rw [postScore_def]; field_simp; ring

/-- Posterior score equals $2\,\mathbb{P}(Y = 1 \mid D = d) - 1$ whenever the marginal
observation probability at `d` is nonzero. -/
theorem postScore_eq_two_mul_fiberCond_sub_one (W : DiscreteChannel Bool D) {d : D}
    (hd : (channelJointPMF (PMF.uniformFintype Bool) W).map Prod.snd d ≠ 0) :
    postScore W d =
      2 * ((channelJointPMF (PMF.uniformFintype Bool) W).fiberCond Prod.snd d hd (true, d)).toReal -
        1 := by
  have hm_eq : (channelJointPMF (PMF.uniformFintype Bool) W).map Prod.snd =
      channelOutputPMF (PMF.uniformFintype Bool) W := map_snd_channelJointPMF _ _
  have hw_pos : 0 < obsWeight W d := by
    rw [obsWeight_eq_toReal_channelOutputPMF, ← hm_eq]
    exact ENNReal.toReal_pos hd
      (((channelJointPMF (PMF.uniformFintype Bool) W).map Prod.snd).apply_ne_top d)
  have hfib : ((channelJointPMF (PMF.uniformFintype Bool) W).fiberCond Prod.snd d hd
      (true, d)).toReal = (W true d).toReal / ((W false d).toReal + (W true d).toReal) := by
    rw [PMF.fiberCond_apply, Set.indicator_of_mem rfl, ENNReal.toReal_mul, ENNReal.toReal_inv,
      channelJointPMF_apply, ENNReal.toReal_mul, toReal_uniformBool, hm_eq,
      ← obsWeight_eq_toReal_channelOutputPMF, obsWeight_def]
    have hsum_pos : (W false d).toReal + (W true d).toReal ≠ 0 := by
      rw [obsWeight_def] at hw_pos; linarith
    field_simp
  rw [hfib]; exact postScore_eq_two_mul_div W hw_pos

/-- Marginal observation weights sum to `1` over any finite observation alphabet. -/
theorem obsWeight_sum_eq_one [Fintype D] (W : DiscreteChannel Bool D) :
    ∑ d : D, obsWeight W d = 1 := by
  simp_rw [obsWeight_def, ← Finset.sum_div, Finset.sum_add_distrib, (W false).sum_toReal_eq_one,
    (W true).sum_toReal_eq_one]; norm_num

/-- Total posterior contrast $S = \sum_d w_d (s_d)_+$. -/
def totalContrast [Fintype D] (W : DiscreteChannel Bool D) : ℝ :=
  ∑ d : D, obsWeight W d * max (postScore W d) 0

/-- Definitional expansion of `totalContrast`. -/
lemma totalContrast_def [Fintype D] (W : DiscreteChannel Bool D) :
    totalContrast W = ∑ d : D, obsWeight W d * max (postScore W d) 0 := by rfl

/-- Total posterior contrast is nonnegative. -/
theorem totalContrast_nonneg [Fintype D] (W : DiscreteChannel Bool D) : 0 ≤ totalContrast W :=
  Finset.sum_nonneg fun d _ ↦ mul_nonneg (obsWeight_nonneg W d) (le_max_right _ _)

/-- Weighted posterior scores sum to `0`: $\sum_d w_d s_d = 0$. -/
theorem sum_obsWeight_mul_postScore_eq_zero [Fintype D] (W : DiscreteChannel Bool D) :
    ∑ d : D, obsWeight W d * postScore W d = 0 := by
  simp_rw [obsWeight_mul_postScore, ← Finset.sum_div, Finset.sum_sub_distrib,
    (W true).sum_toReal_eq_one, (W false).sum_toReal_eq_one]; norm_num

/-- Absolute weighted posterior contrast identity: $\sum_d w_d |s_d| = 2 S$. -/
theorem sum_obsWeight_abs_postScore_eq [Fintype D] (W : DiscreteChannel Bool D) :
    ∑ d : D, obsWeight W d * |postScore W d| = 2 * totalContrast W := by
  have hpoint : ∀ d : D, obsWeight W d * |postScore W d| =
      2 * (obsWeight W d * max (postScore W d) 0) - obsWeight W d * postScore W d := fun d ↦ by
    rcases le_total (postScore W d) 0 with hs | hs
    · rw [abs_of_nonpos hs, max_eq_right hs]; ring
    · rw [abs_of_nonneg hs, max_eq_left hs]; ring
  simp_rw [hpoint, Finset.sum_sub_distrib, ← Finset.mul_sum, ← totalContrast_def,
    sum_obsWeight_mul_postScore_eq_zero, sub_zero]

/-- Total posterior contrast satisfies $S \le \frac{1}{2}$. -/
theorem totalContrast_le_half [Fintype D] (W : DiscreteChannel Bool D) :
    totalContrast W ≤ 1 / 2 := by
  have h2 : 2 * totalContrast W ≤ 1 := by
    rw [← sum_obsWeight_abs_postScore_eq W, ← obsWeight_sum_eq_one W]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    have hmul := mul_le_mul_of_nonneg_left (abs_postScore_le_one W d) (obsWeight_nonneg W d)
    simpa [mul_one] using hmul
  linarith

/-- All-observation Bayes error floor $r = \frac{1}{2} - S$. -/
def bayesFloor [Fintype D] (W : DiscreteChannel Bool D) : ℝ := 1 / 2 - totalContrast W

/-- Definitional expansion of `bayesFloor`. -/
lemma bayesFloor_def [Fintype D] (W : DiscreteChannel Bool D) :
    bayesFloor W = 1 / 2 - totalContrast W := by rfl

/-- The all-observation Bayes error floor is nonnegative. -/
theorem bayesFloor_nonneg [Fintype D] (W : DiscreteChannel Bool D) : 0 ≤ bayesFloor W := by
  rw [bayesFloor_def]; linarith [totalContrast_le_half W]

/-- The all-observation Bayes error floor is at most $\frac{1}{2}$. -/
theorem bayesFloor_le_half [Fintype D] (W : DiscreteChannel Bool D) : bayesFloor W ≤ 1 / 2 := by
  rw [bayesFloor_def]; linarith [totalContrast_nonneg W]

/-- Informative finite symmetric binary observation experiment: involution `T` with
$W(T(d) \mid 0) = W(d \mid 1)$, strictly positive weights $w_d > 0$, and $S > 0$. -/
def IsSymmBinaryExperiment [Fintype D] (W : DiscreteChannel Bool D) (T : D → D) : Prop :=
  Function.Involutive T ∧ (∀ d : D, W false (T d) = W true d) ∧
    (∀ d : D, 0 < obsWeight W d) ∧ 0 < totalContrast W

/-- Definitional expansion of `IsSymmBinaryExperiment`. -/
lemma isSymmBinaryExperiment_def [Fintype D] (W : DiscreteChannel Bool D) (T : D → D) :
    IsSymmBinaryExperiment W T =
      (Function.Involutive T ∧ (∀ d : D, W false (T d) = W true d) ∧
        (∀ d : D, 0 < obsWeight W d) ∧ 0 < totalContrast W) := by rfl

@[simp, grind =]
theorem isSymmBinaryExperiment_iff [Fintype D] {W : DiscreteChannel Bool D} {T : D → D} :
    IsSymmBinaryExperiment W T ↔
      Function.Involutive T ∧ (∀ d : D, W false (T d) = W true d) ∧
        (∀ d : D, 0 < obsWeight W d) ∧ 0 < totalContrast W := Iff.rfl

section SymmetricExperimentProperties
variable [Fintype D] {W : DiscreteChannel Bool D} {T : D → D}

lemma IsSymmBinaryExperiment.involutive (h : IsSymmBinaryExperiment W T) :
    Function.Involutive T := h.1

lemma IsSymmBinaryExperiment.channel_symm (h : IsSymmBinaryExperiment W T) (d : D) :
    W false (T d) = W true d := h.2.1 d

lemma IsSymmBinaryExperiment.obsWeight_pos (h : IsSymmBinaryExperiment W T) (d : D) :
    0 < obsWeight W d := h.2.2.1 d

lemma IsSymmBinaryExperiment.totalContrast_pos (h : IsSymmBinaryExperiment W T) :
    0 < totalContrast W := h.2.2.2

/-- Symmetry of the conditional law for label `true`: $W(T(d) \mid 1) = W(d \mid 0)$. -/
theorem channel_true_involutive (h : IsSymmBinaryExperiment W T) (d : D) :
    W true (T d) = W false d := by rw [← h.channel_symm (T d), h.involutive d]

/-- Observation weights are invariant under `T`: $w_{T(d)} = w_d$. -/
theorem obsWeight_involutive (h : IsSymmBinaryExperiment W T) (d : D) :
    obsWeight W (T d) = obsWeight W d := by
  rw [obsWeight_def, obsWeight_def, h.channel_symm d, channel_true_involutive h d, add_comm]

/-- Posterior scores negate under `T`: $s_{T(d)} = -s_d$. -/
theorem postScore_involutive (h : IsSymmBinaryExperiment W T) (d : D) :
    postScore W (T d) = -postScore W d := by
  rw [postScore_def, postScore_def, h.channel_symm d, channel_true_involutive h d]; ring

/-- An informative symmetric experiment has Bayes error floor strictly below $\frac{1}{2}$. -/
theorem bayesFloor_lt_half (h : IsSymmBinaryExperiment W T) : bayesFloor W < 1 / 2 := by
  rw [bayesFloor_def]; linarith [h.totalContrast_pos]

/-- An informative symmetric experiment has a nonempty observation alphabet. -/
theorem nonempty_of_isSymmBinaryExperiment (h : IsSymmBinaryExperiment W T) : Nonempty D := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have hzero : totalContrast W = 0 := by
    rw [totalContrast_def, Finset.sum_eq_zero]; exact fun d _ ↦ (hne.false d).elim
  linarith [h.totalContrast_pos]

end SymmetricExperimentProperties

/-- Non-vacuity witness for `IsSymmBinaryExperiment` via `binarySymmetricChannel (4⁻¹)`. -/
theorem exists_isSymmBinaryExperiment_bool :
    ∃ (W : DiscreteChannel Bool Bool) (T : Bool → Bool), IsSymmBinaryExperiment W T := by
  let W := binarySymmetricChannel (4⁻¹ : ℝ) (by norm_num) (by norm_num)
  refine ⟨W, Bool.not, fun b ↦ by cases b <;> rfl, fun d ↦ ?_, fun d ↦ ?_, ?_⟩
  · cases d <;> simp [W, binarySymmetricChannel_apply]
  · cases d <;>
      · rw [obsWeight_def, toReal_binarySymmetricChannel_apply,
          toReal_binarySymmetricChannel_apply]; norm_num
  · rw [totalContrast_def, Fintype.sum_bool]
    have hscore : ∀ b : Bool, postScore W b = if b then 1 / 2 else -(1 / 2) := fun b ↦ by
      cases b <;>
        · rw [postScore_def, toReal_binarySymmetricChannel_apply,
            toReal_binarySymmetricChannel_apply]; norm_num
    have hwt : ∀ b : Bool, obsWeight W b = 1 / 2 := fun b ↦ by
      cases b <;>
        · rw [obsWeight_def, toReal_binarySymmetricChannel_apply,
            toReal_binarySymmetricChannel_apply]; norm_num
    simp [hscore, hwt]

end ObservationGeometry

section EncodersAndContrast

variable {D : Type*}

/-- Predicate asserting that `k : D → ℝ` defines valid conditional write probabilities in `[0, 1]`.
-/
def IsEncoder (k : D → ℝ) : Prop := ∀ d : D, 0 ≤ k d ∧ k d ≤ 1

/-- Definitional expansion of `IsEncoder`. -/
lemma isEncoder_def (k : D → ℝ) : IsEncoder k = ∀ d : D, 0 ≤ k d ∧ k d ≤ 1 := by rfl

@[simp, grind =]
theorem isEncoder_iff {k : D → ℝ} : IsEncoder k ↔ ∀ d : D, 0 ≤ k d ∧ k d ≤ 1 := Iff.rfl

lemma IsEncoder.nonneg {k : D → ℝ} (hk : IsEncoder k) (d : D) : 0 ≤ k d := (hk d).1
lemma IsEncoder.le_one {k : D → ℝ} (hk : IsEncoder k) (d : D) : k d ≤ 1 := (hk d).2

/-- Discrete binary-memory encoder channel `D → PMF Bool` determined by `k : D → ℝ` with
`IsEncoder k`, assigning `true ↦ ENNReal.ofReal (k d)` and `false ↦ ENNReal.ofReal (1 - k d)`. -/
def encoderChannel (k : D → ℝ) (hk : IsEncoder k) : DiscreteChannel D Bool :=
  fun d ↦ PMF.ofFintype
    (fun m : Bool ↦ if m then ENNReal.ofReal (k d) else ENNReal.ofReal (1 - k d))
    (by
      rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add (hk.nonneg d) (sub_nonneg.mpr (hk.le_one d)), add_sub_cancel,
        ENNReal.ofReal_one])

/-- Definitional expansion of `encoderChannel`. -/
lemma encoderChannel_def (k : D → ℝ) (hk : IsEncoder k) :
    encoderChannel k hk = fun d ↦ PMF.ofFintype
      (fun m : Bool ↦ if m then ENNReal.ofReal (k d) else ENNReal.ofReal (1 - k d))
      (by
        rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
        rw [← ENNReal.ofReal_add (hk.nonneg d) (sub_nonneg.mpr (hk.le_one d)), add_sub_cancel,
          ENNReal.ofReal_one]) := by rfl

@[simp, grind =]
theorem encoderChannel_apply (k : D → ℝ) (hk : IsEncoder k) (d : D) (m : Bool) :
    encoderChannel k hk d m = if m then ENNReal.ofReal (k d) else ENNReal.ofReal (1 - k d) := by rfl

/-- Pointwise evaluation of `encoderChannel k hk` at `true`. -/
theorem encoderChannel_true (k : D → ℝ) (hk : IsEncoder k) (d : D) :
    encoderChannel k hk d true = ENNReal.ofReal (k d) := by rfl

/-- Pointwise evaluation of `encoderChannel k hk` at `false`. -/
theorem encoderChannel_false (k : D → ℝ) (hk : IsEncoder k) (d : D) :
    encoderChannel k hk d false = ENNReal.ofReal (1 - k d) := by rfl

/-- Real-valued transition probability of `encoderChannel k hk`. -/
theorem toReal_encoderChannel_apply (k : D → ℝ) (hk : IsEncoder k) (d : D) (m : Bool) :
    (encoderChannel k hk d m).toReal = if m then k d else 1 - k d := by
  cases m
  · simp [ENNReal.toReal_ofReal (sub_nonneg.mpr (hk.le_one d))]
  · simp [ENNReal.toReal_ofReal (hk.nonneg d)]

/-- Real-valued write probability `(encoderChannel k hk d true).toReal = k d`. -/
theorem toReal_encoderChannel_true (k : D → ℝ) (hk : IsEncoder k) (d : D) :
    (encoderChannel k hk d true).toReal = k d := toReal_encoderChannel_apply k hk d true

/-- Real-valued non-write probability `(encoderChannel k hk d false).toReal = 1 - k d`. -/
theorem toReal_encoderChannel_false (k : D → ℝ) (hk : IsEncoder k) (d : D) :
    (encoderChannel k hk d false).toReal = 1 - k d := toReal_encoderChannel_apply k hk d false

/-- Conditional write probability $k_d = K(1 \mid d)$ extracted from `K : DiscreteChannel D Bool`.
-/
def encoderProb (K : DiscreteChannel D Bool) (d : D) : ℝ := (K d true).toReal

/-- Definitional expansion of `encoderProb`. -/
lemma encoderProb_def (K : DiscreteChannel D Bool) (d : D) :
    encoderProb K d = (K d true).toReal := by rfl

/-- Extracted write probabilities satisfy `IsEncoder`. -/
theorem isEncoder_encoderProb (K : DiscreteChannel D Bool) : IsEncoder (encoderProb K) := fun d ↦
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono ENNReal.one_ne_top ((K d).coe_le_one true)⟩

/-- Real-valued probability of outputting `false` under `K` at observation `d`. -/
theorem toReal_apply_false_eq_one_sub_encoderProb (K : DiscreteChannel D Bool) (d : D) :
    (K d false).toReal = 1 - encoderProb K d := by
  have hsum : (K d false).toReal + (K d true).toReal = 1 := by
    rw [← bool_add_eq_sum (fun m ↦ (K d m).toReal), (K d).sum_toReal_eq_one]
  rw [encoderProb_def]; linarith

@[simp, grind =]
theorem encoderProb_encoderChannel_apply (k : D → ℝ) (hk : IsEncoder k) (d : D) :
    encoderProb (encoderChannel k hk) d = k d := by
  rw [encoderProb_def, toReal_encoderChannel_true]

/-- Extracting write probabilities from `encoderChannel k hk` recovers `k`. -/
theorem encoderProb_encoderChannel (k : D → ℝ) (hk : IsEncoder k) :
    encoderProb (encoderChannel k hk) = k := funext (encoderProb_encoderChannel_apply k hk)

@[simp, grind =]
theorem encoderChannel_encoderProb (K : DiscreteChannel D Bool) :
    encoderChannel (encoderProb K) (isEncoder_encoderProb K) = K := by
  ext d m; cases m
  · rw [encoderChannel_false, ← toReal_apply_false_eq_one_sub_encoderProb,
      ENNReal.ofReal_toReal ((K d).apply_ne_top false)]
  · rw [encoderChannel_true, encoderProb_def, ENNReal.ofReal_toReal ((K d).apply_ne_top true)]

/-- Pointwise complement $k^{\mathrm{c}}_d = 1 - k_d$ of `k : D → ℝ`. -/
def encoderComplement (k : D → ℝ) (d : D) : ℝ := 1 - k d

/-- Definitional expansion of `encoderComplement`. -/
lemma encoderComplement_def (k : D → ℝ) (d : D) : encoderComplement k d = 1 - k d := by rfl

@[simp, grind =]
theorem encoderComplement_apply (k : D → ℝ) (d : D) : encoderComplement k d = 1 - k d := by rfl

@[simp, grind =]
theorem encoderComplement_involutive (k : D → ℝ) :
    encoderComplement (encoderComplement k) = k := by funext d; simp

/-- Complementing an encoder preserves `IsEncoder`. -/
theorem isEncoder_encoderComplement {k : D → ℝ} (hk : IsEncoder k) :
    IsEncoder (encoderComplement k) := fun d ↦ by
  rw [encoderComplement_apply]; exact ⟨sub_nonneg.mpr (hk.le_one d), sub_le_self 1 (hk.nonneg d)⟩

/-- Complementing `K : DiscreteChannel D Bool` by swapping memory labels `false ↔ true`. -/
def channelComplement (K : DiscreteChannel D Bool) : DiscreteChannel D Bool :=
  fun d ↦ (K d).map Bool.not

/-- Definitional expansion of `channelComplement`. -/
lemma channelComplement_def (K : DiscreteChannel D Bool) :
    channelComplement K = fun d ↦ (K d).map Bool.not := by rfl

@[simp, grind =]
theorem channelComplement_apply (K : DiscreteChannel D Bool) (d : D) (m : Bool) :
    channelComplement K d m = K d (!m) := by
  rw [channelComplement_def, PMF.map_apply, tsum_eq_single (!m)]
  · cases m <;> simp
  · intro b hb; cases m <;> cases b <;> simp_all

@[simp, grind =]
theorem channelComplement_involutive (K : DiscreteChannel D Bool) :
    channelComplement (channelComplement K) = K := by ext d m; simp

/-- Write probabilities of `channelComplement K` equal `encoderComplement (encoderProb K)`. -/
theorem encoderProb_channelComplement (K : DiscreteChannel D Bool) :
    encoderProb (channelComplement K) = encoderComplement (encoderProb K) := by
  funext d
  rw [encoderProb_def, channelComplement_apply, Bool.not_true,
    toReal_apply_false_eq_one_sub_encoderProb, encoderComplement_apply]

/-- `channelComplement` on `encoderChannel k hk` agrees with `encoderChannel (encoderComplement k)`.
-/
theorem channelComplement_encoderChannel (k : D → ℝ) (hk : IsEncoder k) :
    channelComplement (encoderChannel k hk) =
      encoderChannel (encoderComplement k) (isEncoder_encoderComplement hk) := by
  ext d m; cases m <;> simp

/-- Symmetric Bayes-optimal rule assigning `1` on positive scores, `1/2` on zero ties, and `0`
on negative scores. -/
def bayesOptimalEncoder (W : DiscreteChannel Bool D) (d : D) : ℝ :=
  if 0 < postScore W d then 1 else if postScore W d = 0 then 1 / 2 else 0

/-- Definitional expansion of `bayesOptimalEncoder`. -/
lemma bayesOptimalEncoder_def (W : DiscreteChannel Bool D) (d : D) :
    bayesOptimalEncoder W d =
      if 0 < postScore W d then 1 else if postScore W d = 0 then 1 / 2 else 0 := by rfl

/-- `bayesOptimalEncoder W` is a valid encoder. -/
theorem isEncoder_bayesOptimalEncoder (W : DiscreteChannel Bool D) :
    IsEncoder (bayesOptimalEncoder W) := fun d ↦ by
  rw [bayesOptimalEncoder_def]; split_ifs <;> constructor <;> norm_num

section MassAndContrast

variable [Fintype D]

/-- Total transported memory mass $q(k) = \sum_d w_d k_d$. -/
def encoderMass (W : DiscreteChannel Bool D) (k : D → ℝ) : ℝ := ∑ d : D, obsWeight W d * k d

/-- Definitional expansion of `encoderMass`. -/
lemma encoderMass_def (W : DiscreteChannel Bool D) (k : D → ℝ) :
    encoderMass W k = ∑ d : D, obsWeight W d * k d := by rfl

/-- Posterior-weighted encoder contrast $A(k) = \sum_d w_d s_d k_d$. -/
def encoderContrast (W : DiscreteChannel Bool D) (k : D → ℝ) : ℝ :=
  ∑ d : D, obsWeight W d * postScore W d * k d

/-- Definitional expansion of `encoderContrast`. -/
lemma encoderContrast_def (W : DiscreteChannel Bool D) (k : D → ℝ) :
    encoderContrast W k = ∑ d : D, obsWeight W d * postScore W d * k d := by rfl

/-- Complementing an encoder flips $q \mapsto 1 - q$. -/
theorem encoderMass_encoderComplement (W : DiscreteChannel Bool D) (k : D → ℝ) :
    encoderMass W (encoderComplement k) = 1 - encoderMass W k := by
  simp_rw [encoderMass_def, encoderComplement_apply, mul_sub, mul_one, Finset.sum_sub_distrib,
    obsWeight_sum_eq_one]

/-- Complementing an encoder negates contrast $A \mapsto -A$. -/
theorem encoderContrast_encoderComplement (W : DiscreteChannel Bool D) (k : D → ℝ) :
    encoderContrast W (encoderComplement k) = -encoderContrast W k := by
  simp_rw [encoderContrast_def, encoderComplement_apply, mul_sub, mul_one, Finset.sum_sub_distrib,
    sum_obsWeight_mul_postScore_eq_zero, zero_sub]

/-- Channel-row identity $q(k) - A(k) = \sum_d W(d \mid 0) k_d$. -/
theorem encoderMass_sub_encoderContrast_eq (W : DiscreteChannel Bool D) (k : D → ℝ) :
    encoderMass W k - encoderContrast W k = ∑ d : D, (W false d).toReal * k d := by
  rw [encoderMass_def, encoderContrast_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hid : obsWeight W d - obsWeight W d * postScore W d = (W false d).toReal := by
    rw [obsWeight_mul_postScore, obsWeight_def]; ring
  rw [← hid]; ring

/-- Channel-row identity $q(k) + A(k) = \sum_d W(d \mid 1) k_d$. -/
theorem encoderMass_add_encoderContrast_eq (W : DiscreteChannel Bool D) (k : D → ℝ) :
    encoderMass W k + encoderContrast W k = ∑ d : D, (W true d).toReal * k d := by
  rw [encoderMass_def, encoderContrast_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hid : obsWeight W d + obsWeight W d * postScore W d = (W true d).toReal := by
    rw [obsWeight_mul_postScore, obsWeight_def]; ring
  rw [← hid]; ring

/-- Nonnegativity of `encoderMass W k` for any valid encoder `k`. -/
theorem encoderMass_nonneg (W : DiscreteChannel Bool D) {k : D → ℝ} (hk : IsEncoder k) :
    0 ≤ encoderMass W k :=
  Finset.sum_nonneg fun d _ ↦ mul_nonneg (obsWeight_nonneg W d) (hk.nonneg d)

/-- Upper bound `encoderMass W k ≤ 1` for any valid encoder `k`. -/
theorem encoderMass_le_one (W : DiscreteChannel Bool D) {k : D → ℝ} (hk : IsEncoder k) :
    encoderMass W k ≤ 1 := by
  rw [encoderMass_def, ← obsWeight_sum_eq_one W]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  simpa [mul_one] using mul_le_mul_of_nonneg_left (hk.le_one d) (obsWeight_nonneg W d)

private lemma encoderContrast_le_totalContrast_of_isEncoder (W : DiscreteChannel Bool D)
    {k : D → ℝ} (hk : IsEncoder k) : encoderContrast W k ≤ totalContrast W := by
  rw [encoderContrast_def, totalContrast_def]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  have hw : 0 ≤ obsWeight W d := obsWeight_nonneg W d
  rcases le_total (postScore W d) 0 with hs | hs
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hw hs)
      (hk.nonneg d)).trans (mul_nonneg hw (le_max_right _ _))
  · rw [max_eq_left hs, mul_assoc]
    have hmul := mul_le_mul_of_nonneg_left (hk.le_one d) hs
    rw [mul_one] at hmul; exact mul_le_mul_of_nonneg_left hmul hw

/-- Absolute contrast bound $|A(k)| \le S$ for every valid encoder `k`. -/
theorem abs_encoderContrast_le_totalContrast (W : DiscreteChannel Bool D) {k : D → ℝ}
    (hk : IsEncoder k) : |encoderContrast W k| ≤ totalContrast W := by
  rw [abs_le]
  refine ⟨?_, encoderContrast_le_totalContrast_of_isEncoder W hk⟩
  have hcomp := encoderContrast_le_totalContrast_of_isEncoder W (isEncoder_encoderComplement hk)
  rw [encoderContrast_encoderComplement] at hcomp; linarith

/-- Lower bound $0 \le q(k) - A(k)$ for every valid encoder `k`. -/
theorem encoderMass_sub_encoderContrast_nonneg (W : DiscreteChannel Bool D) {k : D → ℝ}
    (hk : IsEncoder k) : 0 ≤ encoderMass W k - encoderContrast W k := by
  rw [encoderMass_sub_encoderContrast_eq]
  exact Finset.sum_nonneg fun d _ ↦ mul_nonneg ENNReal.toReal_nonneg (hk.nonneg d)

/-- Upper bound $q(k) - A(k) \le 1$ for every valid encoder `k`. -/
theorem encoderMass_sub_encoderContrast_le_one (W : DiscreteChannel Bool D) {k : D → ℝ}
    (hk : IsEncoder k) : encoderMass W k - encoderContrast W k ≤ 1 := by
  rw [encoderMass_sub_encoderContrast_eq, ← (W false).sum_toReal_eq_one]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  simpa [mul_one] using mul_le_mul_of_nonneg_left (hk.le_one d)
    (ENNReal.toReal_nonneg (a := W false d))

/-- Lower bound $0 \le q(k) + A(k)$ for every valid encoder `k`. -/
theorem encoderMass_add_encoderContrast_nonneg (W : DiscreteChannel Bool D) {k : D → ℝ}
    (hk : IsEncoder k) : 0 ≤ encoderMass W k + encoderContrast W k := by
  rw [encoderMass_add_encoderContrast_eq]
  exact Finset.sum_nonneg fun d _ ↦ mul_nonneg ENNReal.toReal_nonneg (hk.nonneg d)

/-- Upper bound $q(k) + A(k) \le 1$ for every valid encoder `k`. -/
theorem encoderMass_add_encoderContrast_le_one (W : DiscreteChannel Bool D) {k : D → ℝ}
    (hk : IsEncoder k) : encoderMass W k + encoderContrast W k ≤ 1 := by
  rw [encoderMass_add_encoderContrast_eq, ← (W true).sum_toReal_eq_one]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  simpa [mul_one] using mul_le_mul_of_nonneg_left (hk.le_one d)
    (ENNReal.toReal_nonneg (a := W true d))

/-- Lower contrast bound $-q(k) \le A(k)$ for every valid encoder `k`. -/
theorem neg_encoderMass_le_encoderContrast (W : DiscreteChannel Bool D) {k : D → ℝ}
    (hk : IsEncoder k) : -encoderMass W k ≤ encoderContrast W k := by
  linarith [encoderMass_add_encoderContrast_nonneg W hk]

/-- Upper contrast bound $A(k) \le q(k)$ for every valid encoder `k`. -/
theorem encoderContrast_le_encoderMass (W : DiscreteChannel Bool D) {k : D → ℝ}
    (hk : IsEncoder k) : encoderContrast W k ≤ encoderMass W k := by
  linarith [encoderMass_sub_encoderContrast_nonneg W hk]

/-- Lower complement-mass bound $-(1 - q(k)) \le A(k)$ for every valid encoder `k`. -/
theorem neg_one_sub_encoderMass_le_encoderContrast (W : DiscreteChannel Bool D) {k : D → ℝ}
    (hk : IsEncoder k) : -(1 - encoderMass W k) ≤ encoderContrast W k := by
  linarith [encoderMass_sub_encoderContrast_le_one W hk]

/-- Upper complement-mass bound $A(k) \le 1 - q(k)$ for every valid encoder `k`. -/
theorem encoderContrast_le_one_sub_encoderMass (W : DiscreteChannel Bool D) {k : D → ℝ}
    (hk : IsEncoder k) : encoderContrast W k ≤ 1 - encoderMass W k := by
  linarith [encoderMass_add_encoderContrast_le_one W hk]

/-- `bayesOptimalEncoder W` attains the full posterior contrast `totalContrast W`. -/
theorem encoderContrast_bayesOptimalEncoder (W : DiscreteChannel Bool D) :
    encoderContrast W (bayesOptimalEncoder W) = totalContrast W := by
  rw [encoderContrast_def, totalContrast_def]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [bayesOptimalEncoder_def]
  rcases lt_trichotomy (postScore W d) 0 with hlt | heq | hgt
  · simp [not_lt_of_gt hlt, hlt.ne, max_eq_right hlt.le]
  · simp [heq]
  · simp [hgt, max_eq_left hgt.le]

/-- Under a symmetric experiment, `bayesOptimalEncoder W` has transport mass $1/2$. -/
theorem encoderMass_bayesOptimalEncoder_of_symm {W : DiscreteChannel Bool D} {T : D → D}
    (h : IsSymmBinaryExperiment W T) : encoderMass W (bayesOptimalEncoder W) = 1 / 2 := by
  have hcomp : ∀ d : D, bayesOptimalEncoder W d + bayesOptimalEncoder W (T d) = 1 := fun d ↦ by
    rw [bayesOptimalEncoder_def, bayesOptimalEncoder_def, postScore_involutive h d]
    rcases lt_trichotomy (postScore W d) 0 with hlt | heq | hgt
    · simp [not_lt_of_gt hlt, hlt.ne, neg_pos.mpr hlt]
    · simp [heq]; norm_num
    · simp [hgt, not_lt.mpr (neg_nonpos.mpr hgt.le), neg_ne_zero.mpr hgt.ne']
  have heq_sum : encoderMass W (bayesOptimalEncoder W) =
      ∑ d : D, obsWeight W d * bayesOptimalEncoder W (T d) := by
    rw [encoderMass_def, ← Equiv.sum_comp (h.involutive.toPerm T : D ≃ D)
      fun d ↦ obsWeight W d * bayesOptimalEncoder W d]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    change obsWeight W (T d) * bayesOptimalEncoder W (T d) =
      obsWeight W d * bayesOptimalEncoder W (T d)
    rw [obsWeight_involutive h d]
  have hdouble : 2 * encoderMass W (bayesOptimalEncoder W) = 1 := by
    calc 2 * encoderMass W (bayesOptimalEncoder W)
        = (∑ d : D, obsWeight W d * bayesOptimalEncoder W d) +
            ∑ d : D, obsWeight W d * bayesOptimalEncoder W (T d) := by
          rw [← heq_sum, encoderMass_def]; ring
      _ = ∑ d : D, obsWeight W d * (bayesOptimalEncoder W d + bayesOptimalEncoder W (T d)) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun d _ ↦ by ring
      _ = ∑ d : D, obsWeight W d := Finset.sum_congr rfl fun d _ ↦ by rw [hcomp d, mul_one]
      _ = 1 := obsWeight_sum_eq_one W
  linarith

end MassAndContrast

end EncodersAndContrast

end Papers.arxiv_2610_00291
