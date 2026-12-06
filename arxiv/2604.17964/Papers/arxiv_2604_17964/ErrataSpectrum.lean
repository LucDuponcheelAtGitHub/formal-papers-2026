module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesc Molina, Albert Guillen i Fabregas,
   "Mismatch Capacity under Stochastic Decoding", arXiv:2604.17964 (v1),
   https://arxiv.org/abs/2604.17964. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_17964.ProbabilityLimits

/-!
# Counterexamples for Information-Spectrum `plimsup` and Zero Decoding Metric

Constructs explicit counterexamples under standard Lean axioms for two source-statement errata:

1. **Literal Eq. (7) (`liminf`) strong-converse criterion**:
   `plimsup_lit_strong_converse_false` exhibits an alternating noiseless/uniform binary channel
   with matched metric satisfying `⨆ P, spectralInfMismatchRate = ⨆ P, spectralSupMismatchRate`
   and `mismatchCapacity = 0`, yet rate `log 2` codes achieve `0` error at all odd blocklengths.
2. **Unrestricted achievability for zero decoding metric (`q ≡ 0`)**:
   `stochErrorProb_zero_metric`, `spectralInfMismatchRate_zero_metric`,
   `mismatchCapacity_zero_metric`, and `thCM_achievability_zero_metric_false` show that when
   `q ≡ 0`, every code has `stochErrorProb = 1` at every blocklength and
   `spectralInfMismatchRate = mismatchCapacity = ⊥`, refuting unrestricted achievability in
   Theorem 3.

## Main declarations

- `Papers.arxiv_2604_17964.plimsup_lit_strong_converse_false`.
- `Papers.arxiv_2604_17964.stochErrorProb_zero_metric`,
  `Papers.arxiv_2604_17964.spectralInfMismatchRate_zero_metric`,
  `Papers.arxiv_2604_17964.mismatchCapacity_zero_metric`,
  `Papers.arxiv_2604_17964.thCM_achievability_zero_metric_false`.

## Source correspondence

In `TIT_vsub.tex`:
- Eq. (7), Section 3 Observation 3: `plimsup_lit_strong_converse_false`.
- Theorem 3 (Achievability): `stochErrorProb_zero_metric`,
  `spectralInfMismatchRate_zero_metric`, `mismatchCapacity_zero_metric`,
  `thCM_achievability_zero_metric_false`.

## Formalization Notes

- Definition 4 (Eq. (7), `TIT_vsub.tex`, line 234) writes `liminf` instead of
  `limsup`; under that literal definition, equality of the suprema of inf- and sup-spectral rates
  fails to imply `HasStrongConverse`.
- Theorem 3 (`TIT_vsub.tex`, line 404) states an unrestricted achievability
  clause with `liminf (1/n) log M_n ≤ ⨆ P, I_q` and `limsup Pe = 0`; when `q ≡ 0`,
  `⨆ P, I_q = ⊥` (so `⊥ ≤ ⊥` holds trivially for a trivial or impossible rate bound, yet
  every code has `Pe = 1`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2604_17964

section Helpers

private lemma log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

private lemma ereal_sSup_Iio_zero :
    sSup ((fun α : ℝ ↦ (α : EReal)) '' Set.Iio 0) = 0 := by
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨α, hα, rfl⟩
    exact EReal.coe_le_coe_iff.mpr hα.le
  · by_contra hlt
    obtain ⟨y, hy1, hy2⟩ := EReal.exists_between_coe_real (not_le.mp hlt)
    have hy_mem : (y : EReal) ∈ (fun α : ℝ ↦ (α : EReal)) '' Set.Iio 0 :=
      ⟨y, EReal.coe_lt_coe_iff.mp hy2, rfl⟩
    exact not_lt_of_ge (le_sSup hy_mem) hy1

private lemma ereal_sInf_Ioi_zero :
    sInf ((fun α : ℝ ↦ (α : EReal)) '' Set.Ioi 0) = 0 := by
  refine le_antisymm ?_ (le_sInf ?_)
  · by_contra hlt
    obtain ⟨y, hy1, hy2⟩ := EReal.exists_between_coe_real (not_le.mp hlt)
    have hy_mem : (y : EReal) ∈ (fun α : ℝ ↦ (α : EReal)) '' Set.Ioi 0 :=
      ⟨y, EReal.coe_lt_coe_iff.mp hy1, rfl⟩
    exact not_lt_of_ge (sInf_le hy_mem) hy2
  · rintro _ ⟨α, hα, rfl⟩
    exact EReal.coe_le_coe_iff.mpr hα.le

private noncomputable def equivFinPowTwo (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Bool) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

private lemma codeRate_pow_two {n : ℕ} (hn : 1 ≤ n) :
    codeRate n (2 ^ n) = Real.log 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  rw [codeRate_def, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, ← mul_assoc,
    inv_mul_cancel₀ hn0, one_mul]

private lemma liminf_codeRate_pow_two :
    Filter.liminf (fun n ↦ (codeRate n (2 ^ n) : EReal)) atTop = (Real.log 2 : EReal) := by
  have hev : ∀ᶠ n in atTop, (codeRate n (2 ^ n) : EReal) = (Real.log 2 : EReal) :=
    Filter.Eventually.mono (eventually_ge_atTop 1) fun n hn ↦ congrArg _ (codeRate_pow_two hn)
  rw [Filter.liminf_congr hev, Filter.liminf_const]

end Helpers

/-! ### Literal Eq. (7) (`liminf`) strong converse failure -/

section LiteralPlimsupStrongConverse

private noncomputable def scChannel : ChannelSeq Bool Bool
  | n => if Even n then fun _ ↦ PMF.uniformFintype (Fin n → Bool)
         else fun x ↦ PMF.pure x

private noncomputable def scMetric : MetricSeq Bool Bool :=
  fun n ↦ matchedMetric (scChannel n)

private lemma scMetric_eq : scMetric = fun n ↦ matchedMetric (scChannel n) := rfl

private lemma scMetric_apply (n : ℕ) : scMetric n = matchedMetric (scChannel n) := rfl

private lemma sc_normDensity_nonneg_on_support (P : InputDistSeq Bool) (n : ℕ) (_hn : 1 ≤ n)
    {z : (Fin n → Bool) × (Fin n → Bool)} (hz : channelJointPMF (P n) (scChannel n) z ≠ 0) :
    0 ≤ normMismatchDensity scMetric P n z := by
  rw [scMetric_eq, normMismatchDensity_matched, normMatchedDensity_def]
  have hinv_nn : (0 : EReal) ≤ ((n : ℝ)⁻¹ : EReal) :=
    EReal.coe_le_coe_iff.mpr (inv_nonneg.mpr (Nat.cast_nonneg n))
  refine mul_nonneg hinv_nn ?_
  by_cases hev : Even n
  · have hW : scChannel n = fun _ ↦ PMF.uniformFintype (Fin n → Bool) := by simp [scChannel, hev]
    rw [matchedInfoDensity_def, hW]
    have hout : channelOutputPMF (P n) (fun _ ↦ PMF.uniformFintype (Fin n → Bool)) z.2 =
        PMF.uniformFintype (Fin n → Bool) z.2 := by
      rw [channelOutputPMF_def, PMF.bind_const]
    rw [hout, ENNReal.div_self (by simp) (PMF.apply_ne_top _ _), ENNReal.log_one]
  · have hW : scChannel n = fun x ↦ PMF.pure x := by simp [scChannel, hev]
    rw [channelJointPMF_apply_prod, mul_ne_zero_iff] at hz
    have hy : z.2 = z.1 := by
      by_contra hne
      apply hz.2
      simp [hW, PMF.pure_apply, hne]
    rw [matchedInfoDensity_def, hW, hy]
    have hout : channelOutputPMF (P n) (fun x ↦ PMF.pure x) z.1 = P n z.1 := by
      rw [channelOutputPMF_def, PMF.bind_apply, tsum_eq_single z.1]
      · simp
      · intro x hx; simp [PMF.pure_apply, hx.symm]
    rw [hout, PMF.pure_apply_self, ENNReal.zero_le_log_iff,
      ENNReal.le_div_iff_mul_le (Or.inl hz.1) (Or.inl ((P n).apply_ne_top z.1)), one_mul]
    exact (P n).coe_le_one z.1

private lemma sc_even_density_zero (P : InputDistSeq Bool) {n : ℕ} (hev : Even n)
    (z : (Fin n → Bool) × (Fin n → Bool)) :
    normMismatchDensity scMetric P n z = 0 := by
  rw [scMetric_eq, normMismatchDensity_matched, normMatchedDensity_def]
  have hW : scChannel n = fun _ ↦ PMF.uniformFintype (Fin n → Bool) := by simp [scChannel, hev]
  rw [matchedInfoDensity_def, hW]
  have hout : channelOutputPMF (P n) (fun _ ↦ PMF.uniformFintype (Fin n → Bool)) z.2 =
      PMF.uniformFintype (Fin n → Bool) z.2 := by
    rw [channelOutputPMF_def, PMF.bind_const]
  rw [hout, ENNReal.div_self (by simp) (PMF.apply_ne_top _ _), ENNReal.log_one, mul_zero]

private lemma sc_spectralInf_eq_zero (P : InputDistSeq Bool) :
    spectralInfMismatchRate scChannel scMetric P = 0 := by
  rw [spectralInfMismatchRate_def, pliminf_def]
  have hset : {α : ℝ | Filter.limsup (fun n ↦ probLe (channelJointPMF (P n) (scChannel n))
      (normMismatchDensity scMetric P n) α) atTop = 0} = Set.Iio 0 := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_Iio]
    constructor
    · intro hsup
      by_contra hge
      have hα : 0 ≤ α := not_lt.mp hge
      have hev1 : ∀ m : ℕ, probLe (channelJointPMF (P (2 * m)) (scChannel (2 * m)))
          (normMismatchDensity scMetric P (2 * m)) α = 1 := fun m ↦ by
        rw [probLe_def]
        have huniv : {z | normMismatchDensity scMetric P (2 * m) z ≤ (α : EReal)} =
            Set.univ := by
          ext z
          simp [sc_even_density_zero P (even_two_mul m) z, EReal.coe_nonneg.mpr hα]
        rw [huniv, PMF.toOuterMeasure_apply]
        simp_rw [Set.indicator_univ]
        rw [(channelJointPMF _ _).tsum_coe, ENNReal.toReal_one]
      have hfreq : ∃ᶠ n in atTop,
          (1 : ℝ) ≤ probLe (channelJointPMF (P n) (scChannel n))
            (normMismatchDensity scMetric P n) α :=
        frequently_atTop.mpr fun N ↦ ⟨2 * N, by omega, (hev1 N).ge⟩
      have ht : Tendsto (fun n ↦ probLe (channelJointPMF (P n) (scChannel n))
          (normMismatchDensity scMetric P n) α) atTop (𝓝 0) :=
        (limsup_eq_zero_iff_tendsto_of_nonneg (fun _ ↦ probLe_nonneg _ _ _)
          (fun _ ↦ probLe_le_one _ _ _)).mp hsup
      have hev_lt : ∀ᶠ n in atTop, probLe (channelJointPMF (P n) (scChannel n))
          (normMismatchDensity scMetric P n) α < 1 :=
        (tendsto_order.1 ht).2 1 zero_lt_one
      obtain ⟨n, hn1, hn2⟩ := (hfreq.and_eventually hev_lt).exists
      exact not_lt_of_ge hn1 hn2
    · intro hα
      have hev0 : ∀ᶠ n in atTop, probLe (channelJointPMF (P n) (scChannel n))
          (normMismatchDensity scMetric P n) α = 0 := by
        refine Filter.Eventually.mono (eventually_ge_atTop 1) fun n hn ↦ ?_
        rw [probLe_def, PMF.toOuterMeasure_apply]
        have h0 : ∀ z, {z | normMismatchDensity scMetric P n z ≤ (α : EReal)}.indicator
            (⇑(channelJointPMF (P n) (scChannel n))) z = 0 := fun z ↦ by
          by_cases hz : channelJointPMF (P n) (scChannel n) z = 0
          · by_cases hm : normMismatchDensity scMetric P n z ≤ (α : EReal) <;>
              simp [Set.indicator_of_mem, Set.indicator_of_notMem, hm, hz]
          · have hge0 := sc_normDensity_nonneg_on_support P n hn hz
            have hnot : ¬ normMismatchDensity scMetric P n z ≤ (α : EReal) :=
              not_le_of_gt (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hα) hge0)
            simp [Set.indicator_of_notMem, hnot]
        simp [h0]
      exact (Tendsto.congr' (Filter.Eventually.mono hev0 fun _ h ↦ h.symm)
        tendsto_const_nhds).limsup_eq
  rw [hset, ereal_sSup_Iio_zero]

private lemma sc_spectralSup_eq_zero (P : InputDistSeq Bool) :
    spectralSupMismatchRate scChannel scMetric P = 0 := by
  rw [spectralSupMismatchRate_def, plimsup_def]
  have hset : {α : ℝ | Filter.liminf (fun n ↦ probGe (channelJointPMF (P n) (scChannel n))
      (normMismatchDensity scMetric P n) α) atTop = 0} = Set.Ioi 0 := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
    constructor
    · intro hinf
      by_contra hle
      have hα : α ≤ 0 := not_lt.mp hle
      have hev1 : ∀ᶠ n in atTop, probGe (channelJointPMF (P n) (scChannel n))
          (normMismatchDensity scMetric P n) α = 1 := by
        refine Filter.Eventually.mono (eventually_ge_atTop 1) fun n hn ↦ ?_
        have hlt0 : probLt (channelJointPMF (P n) (scChannel n))
            (normMismatchDensity scMetric P n) α = 0 := by
          rw [probLt_def, PMF.toOuterMeasure_apply]
          have h0 : ∀ z, {z | normMismatchDensity scMetric P n z < (α : EReal)}.indicator
              (⇑(channelJointPMF (P n) (scChannel n))) z = 0 := fun z ↦ by
            by_cases hz : channelJointPMF (P n) (scChannel n) z = 0
            · by_cases hm : normMismatchDensity scMetric P n z < (α : EReal) <;>
                simp [Set.indicator_of_mem, Set.indicator_of_notMem, hm, hz]
            · have hge0 := sc_normDensity_nonneg_on_support P n hn hz
              have hnot : ¬ normMismatchDensity scMetric P n z < (α : EReal) :=
                not_lt_of_ge (le_trans (EReal.coe_le_coe_iff.mpr hα) hge0)
              simp [Set.indicator_of_notMem, hnot]
          simp [h0]
        linarith [probLt_add_probGe (channelJointPMF (P n) (scChannel n))
          (normMismatchDensity scMetric P n) α]
      have hlim1 : Filter.liminf (fun n ↦ probGe (channelJointPMF (P n) (scChannel n))
          (normMismatchDensity scMetric P n) α) atTop = 1 := by
        rw [Filter.liminf_congr hev1, Filter.liminf_const]
      linarith [hinf]
    · intro hα
      have hfreq0 : ∃ᶠ n in atTop, probGe (channelJointPMF (P n) (scChannel n))
          (normMismatchDensity scMetric P n) α ≤ 0 := by
        refine frequently_atTop.mpr fun N ↦ ⟨2 * N, by omega, ?_⟩
        rw [probGe_def, PMF.toOuterMeasure_apply]
        have hempty : {z | (α : EReal) ≤ normMismatchDensity scMetric P (2 * N) z} = ∅ := by
          ext z
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          rw [sc_even_density_zero P (even_two_mul N) z]
          exact EReal.coe_pos.mpr hα
        simp [hempty]
      have hbd : IsBoundedUnder (· ≥ ·) atTop
          (fun n : ℕ ↦ probGe (channelJointPMF (P n) (scChannel n))
            (normMismatchDensity scMetric P n) α) :=
        Filter.isBoundedUnder_of_eventually_ge
          (Eventually.of_forall fun _ ↦ probGe_nonneg _ _ _)
      have hbd_le : IsBoundedUnder (· ≤ ·) atTop
          (fun n : ℕ ↦ probGe (channelJointPMF (P n) (scChannel n))
            (normMismatchDensity scMetric P n) α) :=
        Filter.isBoundedUnder_of_eventually_le
          (Eventually.of_forall fun _ ↦ probGe_le_one _ _ _)
      have hle0 := Filter.liminf_le_of_frequently_le hfreq0 hbd
      have hge0 := Filter.le_liminf_of_le hbd_le.isCoboundedUnder_ge
        (Eventually.of_forall fun n : ℕ ↦
          probGe_nonneg (channelJointPMF (P n) (scChannel n))
            (normMismatchDensity scMetric P n) α)
      exact le_antisymm hle0 hge0
  rw [hset, ereal_sInf_Ioi_zero]

private lemma sc_mismatchCapacity_eq_zero :
    mismatchCapacity scChannel scMetric = 0 := by
  have hprob_even : ∀ (m M : ℕ) (hM : 0 < M) (enc : Fin M → (Fin (2 * m) → Bool)),
      stochErrorProb (scChannel (2 * m)) (scMetric (2 * m)) hM enc = 1 - (M : ℝ)⁻¹ :=
    fun m M hM enc ↦ by
      have hev : Even (2 * m) := even_two_mul m
      have hW : scChannel (2 * m) = fun _ ↦ PMF.uniformFintype (Fin (2 * m) → Bool) := by
        simp [scChannel, hev]
      rw [stochErrorProb_def, stochCorrectProb_def]
      have hdec : ∀ msg y,
          stochDecoderProb (scMetric (2 * m)) enc msg y = (M : ℝ≥0∞)⁻¹ := fun msg y ↦ by
        rw [stochDecoderProb_def, stochDecoderDenom_def]
        have hq : ∀ m', (scMetric (2 * m) (enc m') y : ℝ≥0∞) = (2 ^ (2 * m) : ℝ≥0∞)⁻¹ :=
          fun m' ↦ by
            rw [scMetric_apply, coe_matchedMetric_apply, hW, PMF.uniformFintype_apply,
              Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
              Nat.cast_ofNat]
        rw [hq msg, ENNReal.ofNNReal_finsetSum]
        simp_rw [hq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hM.ne'))
          (Or.inl (ENNReal.natCast_ne_top _)), inv_inv, mul_assoc,
          ENNReal.mul_inv_cancel (pow_ne_zero (2 * m) (by norm_num))
            (ENNReal.pow_ne_top (by norm_num)),
          mul_one]
      have hrow : ∀ msg : Fin M,
          ∑' y, scChannel (2 * m) (enc msg) y * stochDecoderProb (scMetric (2 * m)) enc msg y =
            (M : ℝ≥0∞)⁻¹ := fun msg ↦ by
        simp_rw [hdec msg]
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      have hsum : (∑ msg : Fin M, ∑' y,
            scChannel (2 * m) (enc msg) y * stochDecoderProb (scMetric (2 * m)) enc msg y) =
          ∑ _msg : Fin M, (M : ℝ≥0∞)⁻¹ :=
        Finset.sum_congr rfl fun msg _ ↦ hrow msg
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hM.ne')
          (ENNReal.natCast_ne_top _), one_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  refine le_antisymm ?_ ?_
  · rw [mismatchCapacity_def]
    refine sSup_le ?_
    rintro _ ⟨R, hR, rfl⟩
    rw [Set.mem_ofPred_eq, isStochAchievableRate_def] at hR
    rcases hR with ⟨hR0, M, hM, C, hR_lim, herr⟩
    by_contra hlt
    have hR_pos : 0 < R := not_le.mp fun h ↦ hlt (EReal.coe_le_coe_iff.mpr h)
    have hev_err : ∀ᶠ n in atTop,
        stochErrorProb (scChannel n) (scMetric n) (hM n) (C n).encoder < 1 / 2 :=
      (tendsto_order.1 herr).2 (1 / 2) (by norm_num)
    have hM_even : ∀ᶠ m in atTop, M (2 * m) = 1 := by
      have hev_even : ∀ᶠ m in atTop,
          stochErrorProb (scChannel (2 * m)) (scMetric (2 * m))
            (hM (2 * m)) (C (2 * m)).encoder < 1 / 2 :=
        (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩).eventually hev_err
      exact Filter.Eventually.mono hev_even fun m hm ↦ by
        rw [hprob_even m (M (2 * m)) (hM (2 * m)) (C (2 * m)).encoder] at hm
        have hM_pos_r : (0 : ℝ) < M (2 * m) := Nat.cast_pos.mpr (hM (2 * m))
        have hlt2 : (M (2 * m) : ℝ) < 2 := by
          have h2inv : 1 < 2 * (M (2 * m) : ℝ)⁻¹ := by linarith
          calc (M (2 * m) : ℝ) = (M (2 * m) : ℝ) * 1 := (mul_one _).symm
            _ < (M (2 * m) : ℝ) * (2 * (M (2 * m) : ℝ)⁻¹) :=
                mul_lt_mul_of_pos_left h2inv hM_pos_r
            _ = 2 := by field_simp
        have hM_lt2 : M (2 * m) < 2 := by exact_mod_cast hlt2
        have hM_pos := hM (2 * m)
        omega
    have hfreq_rate : ∃ᶠ n in atTop, (codeRate n (M n) : EReal) ≤ 0 := by
      rw [frequently_atTop]
      intro N
      obtain ⟨m, hm⟩ := eventually_atTop.mp hM_even
      refine ⟨2 * max N m, by omega, ?_⟩
      have hm_eq := hm (max N m) (le_max_right N m)
      simp [codeRate_def, hm_eq]
    have hlim0 : Filter.liminf (fun n ↦ (codeRate n (M n) : EReal)) atTop ≤ 0 :=
      Filter.liminf_le_of_frequently_le' hfreq_rate
    exact not_lt_of_ge (EReal.coe_le_coe_iff.mp (hR_lim.trans hlim0)) hR_pos
  · rw [mismatchCapacity_def]
    refine le_sSup ⟨0, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, isStochAchievableRate_def]
    refine ⟨le_rfl, fun _ ↦ 1, fun _ ↦ Nat.one_pos, fun n ↦ ⟨fun _ _ ↦ false⟩, ?_, ?_⟩
    · have h0 : ∀ n, (codeRate n 1 : EReal) = 0 := fun n ↦ by simp [codeRate_def]
      simp_rw [h0, Filter.liminf_const]; exact le_rfl
    · have herr0 : ∀ n, stochErrorProb (scChannel n) (scMetric n) Nat.one_pos
          (fun _ _ ↦ false) = 0 := fun n ↦ by
        rw [stochErrorProb_def, stochCorrectProb_def]
        have hdec : ∀ y, stochDecoderProb (scMetric n) (fun _ : Fin 1 ↦ fun _ ↦ false) 0 y =
            if scMetric n (fun _ ↦ false) y = 0 then 0 else 1 := fun y ↦ by
          rw [stochDecoderProb_def, stochDecoderDenom_def]
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
          by_cases hq : scMetric n (fun _ ↦ false) y = 0
          · simp [hq]
          · simp [hq, ENNReal.div_self]
        have htsum : ∑' y, scChannel n (fun _ ↦ false) y *
            stochDecoderProb (scMetric n) (fun _ : Fin 1 ↦ fun _ ↦ false) 0 y = 1 := by
          have hpt : ∀ y, scChannel n (fun _ ↦ false) y *
              stochDecoderProb (scMetric n) (fun _ : Fin 1 ↦ fun _ ↦ false) 0 y =
              scChannel n (fun _ ↦ false) y := fun y ↦ by
            rw [hdec y]
            split_ifs with hq
            · have hW0 : scChannel n (fun _ ↦ false) y = 0 := by
                have := coe_matchedMetric_apply (scChannel n) (fun _ ↦ false) y
                rw [← scMetric_apply, hq] at this
                simpa using this.symm
              simp [hW0]
            · simp
          simp_rw [hpt]
          exact (scChannel n _).tsum_coe
        rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, htsum]
        simp
      simp_rw [herr0]
      exact tendsto_const_nhds

/-- Explicit counterexample (Eq. (7) strong-converse criterion): under the
literal `liminf` definition of `plimsup`, an alternating noiseless/uniform binary channel with
matched metric satisfies `⨆ P, spectralInfMismatchRate = ⨆ P, spectralSupMismatchRate = 0` and
`mismatchCapacity = 0`, yet rate `Real.log 2` codes achieve zero error at all odd blocklengths,
refuting `HasStrongConverse W q`. -/
theorem plimsup_lit_strong_converse_false :
    ∃ (W : ChannelSeq Bool Bool) (q : MetricSeq Bool Bool),
      q = (fun n ↦ matchedMetric (W n)) ∧
      (⨆ P : InputDistSeq Bool, spectralInfMismatchRate W q P) = 0 ∧
      (⨆ P : InputDistSeq Bool, spectralSupMismatchRate W q P) = 0 ∧
      (⨆ P : InputDistSeq Bool, spectralInfMismatchRate W q P) =
        (⨆ P : InputDistSeq Bool, spectralSupMismatchRate W q P) ∧
      mismatchCapacity W q = 0 ∧
      (∃ (M : ℕ → ℕ) (hM : ∀ n, 0 < M n) (C : ∀ n, StochasticCode Bool n (M n)),
        mismatchCapacity W q < Filter.liminf (fun n ↦ (codeRate n (M n) : EReal)) atTop ∧
        ∀ m : ℕ, stochErrorProb (W (2 * m + 1)) (q (2 * m + 1))
          (hM (2 * m + 1)) (C (2 * m + 1)).encoder = 0) ∧
      ¬ HasStrongConverse W q := by
  refine ⟨scChannel, scMetric, rfl, ?_, ?_, ?_, sc_mismatchCapacity_eq_zero, ?_⟩
  · simp_rw [sc_spectralInf_eq_zero]; exact iSup_const
  · simp_rw [sc_spectralSup_eq_zero]; exact iSup_const
  · simp_rw [sc_spectralInf_eq_zero, sc_spectralSup_eq_zero]
  · let M : ℕ → ℕ := fun n ↦ 2 ^ n
    have hM : ∀ n, 0 < M n := fun n ↦ pow_pos (by norm_num) n
    let C : ∀ n, StochasticCode Bool n (M n) := fun n ↦ ⟨equivFinPowTwo n⟩
    have hrate_gt : mismatchCapacity scChannel scMetric <
        Filter.liminf (fun n ↦ (codeRate n (M n) : EReal)) atTop := by
      rw [sc_mismatchCapacity_eq_zero, liminf_codeRate_pow_two]
      exact EReal.coe_pos.mpr log_two_pos
    have hodd_err0 : ∀ m : ℕ, stochErrorProb (scChannel (2 * m + 1)) (scMetric (2 * m + 1))
        (hM (2 * m + 1)) (C (2 * m + 1)).encoder = 0 := fun m ↦ by
      set n := 2 * m + 1
      have hodd : ¬ Even n := Nat.not_even_two_mul_add_one m
      have hW : scChannel n = fun x ↦ PMF.pure x := by simp [scChannel, hodd]
      rw [stochErrorProb_def, stochCorrectProb_def]
      have hrow : ∀ msg : Fin (M n), ∑' y : Fin n → Bool,
          scChannel n ((C n).encoder msg) y *
            stochDecoderProb (scMetric n) (C n).encoder msg y = 1 := fun msg ↦ by
        rw [hW, tsum_eq_single ((C n).encoder msg)]
        · rw [PMF.pure_apply_self, one_mul, stochDecoderProb_def, stochDecoderDenom_def]
          have hq1 : scMetric n ((C n).encoder msg) ((C n).encoder msg) = 1 := by
            simp [scMetric_apply, matchedMetric_apply, hW]
          have hsum1 : stochDecoderDenom (scMetric n) (C n).encoder ((C n).encoder msg) = 1 := by
            rw [stochDecoderDenom_def, Finset.sum_eq_single msg]
            · exact hq1
            · intro m' _ hm'
              have hne : (C n).encoder msg ≠ (C n).encoder m' :=
                fun h ↦ hm' ((equivFinPowTwo n).injective h).symm
              simp [scMetric_apply, matchedMetric_apply, hW, PMF.pure_apply, hne]
            · intro h; exact absurd (Finset.mem_univ msg) h
          rw [stochDecoderDenom_def] at hsum1
          simp [hq1, hsum1]
        · intro y hy
          simp [PMF.pure_apply, hy]
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (hM n).ne') (ENNReal.natCast_ne_top _),
        ENNReal.toReal_one, sub_self]
    refine ⟨⟨M, hM, C, hrate_gt, hodd_err0⟩, fun hsc ↦ ?_⟩
    rw [hasStrongConverse_def] at hsc
    have ht := hsc M hM C hrate_gt
    have ht_odd : Tendsto (fun m ↦ stochErrorProb (scChannel (2 * m + 1)) (scMetric (2 * m + 1))
        (hM (2 * m + 1)) (C (2 * m + 1)).encoder) atTop (𝓝 1) :=
      ht.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩)
    simp_rw [hodd_err0] at ht_odd
    exact zero_ne_one (tendsto_const_nhds_iff.mp ht_odd)

end LiteralPlimsupStrongConverse

/-! ### Unrestricted achievability failure for `q ≡ 0` -/

section ZeroMetricThCM

/-- When `q ≡ 0`, every code sequence has `stochErrorProb = 1`. -/
theorem stochErrorProb_zero_metric {α β : Type*} (W : DiscreteChannel α β) {M : ℕ}
    (hM : 0 < M) (enc : Fin M → α) :
    stochErrorProb W (fun _ _ ↦ 0) hM enc = 1 := by
  rw [stochErrorProb_def, stochCorrectProb_def]
  simp

/-- When `q ≡ 0`, the spectral mismatched inf-information rate equals `⊥` for every `P`. -/
theorem spectralInfMismatchRate_zero_metric {X Y : Type*} (W : ChannelSeq X Y)
    (P : InputDistSeq X) : spectralInfMismatchRate W (fun _ _ _ ↦ 0) P = ⊥ := by
  rw [spectralInfMismatchRate_def, pliminf_def]
  let q0 : MetricSeq X Y := fun _ _ _ ↦ 0
  have hbot : ∀ n : ℕ, 1 ≤ n → ∀ z, normMismatchDensity q0 P n z = ⊥ := fun n hn z ↦ by
    rw [normMismatchDensity_def, mismatchedInfoDensity_def]
    simp only [q0, ENNReal.coe_zero, ENNReal.zero_div, ENNReal.log_zero]
    exact EReal.coe_mul_bot_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))
  have hempty : {α : ℝ | Filter.limsup (fun n ↦ probLe (channelJointPMF (P n) (W n))
      (normMismatchDensity q0 P n) α) atTop = 0} = ∅ := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    have hev1 : ∀ᶠ n in atTop, probLe (channelJointPMF (P n) (W n))
        (normMismatchDensity q0 P n) α = 1 :=
      Filter.Eventually.mono (eventually_ge_atTop 1) fun n hn ↦ by
        rw [probLe_def]
        have huniv : {z | normMismatchDensity q0 P n z ≤ (α : EReal)} = Set.univ := by
          ext z; simp [hbot n hn z]
        rw [huniv, PMF.toOuterMeasure_apply]
        simp_rw [Set.indicator_univ]
        rw [(channelJointPMF _ _).tsum_coe, ENNReal.toReal_one]
    have hlim1 : Filter.limsup (fun n ↦ probLe (channelJointPMF (P n) (W n))
        (normMismatchDensity q0 P n) α) atTop = 1 := by
      rw [Filter.limsup_congr hev1, Filter.limsup_const]
    rw [hlim1]; norm_num
  rw [hempty, Set.image_empty, sSup_empty]

/-- When `q ≡ 0`, the operational mismatch capacity equals `⊥`. -/
theorem mismatchCapacity_zero_metric {X Y : Type*} (W : ChannelSeq X Y) :
    mismatchCapacity W (fun _ _ _ ↦ 0) = ⊥ := by
  rw [mismatchCapacity_def]
  have hempty : {R : ℝ | IsStochAchievableRate W (fun _ _ _ ↦ 0) R} = ∅ := by
    ext R
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, isStochAchievableRate_def]
    rintro ⟨_, M, hM, C, _, herr⟩
    have herr1 : ∀ n, stochErrorProb (W n) (fun _ _ ↦ 0) (hM n) (C n).encoder = 1 := fun n ↦
      stochErrorProb_zero_metric (W n) (hM n) (C n).encoder
    simp_rw [herr1] at herr
    exact one_ne_zero (tendsto_const_nhds_iff.mp herr)
  rw [hempty, Set.image_empty, sSup_empty]

/-- Explicit counterexample (Theorem 3 achievability for `q ≡ 0`): for the constant binary
channel and zero decoding metric `q ≡ 0`, every code sequence has error probability `1` at every
blocklength and `⨆ P, spectralInfMismatchRate = ⊥`, refuting unrestricted achievability without
positive metric / finite rate assumptions. -/
theorem thCM_achievability_zero_metric_false :
    let W : ChannelSeq Bool Bool := fun _ _ ↦ PMF.pure (fun _ ↦ false)
    let q : MetricSeq Bool Bool := fun _ _ _ ↦ 0
    (∀ P : InputDistSeq Bool, spectralInfMismatchRate W q P = ⊥) ∧
      mismatchCapacity W q = ⊥ ∧
      (∀ (M : ℕ → ℕ) (hM : ∀ n, 0 < M n)
        (C : ∀ n, StochasticCode Bool n (M n)) (n : ℕ),
        stochErrorProb (W n) (q n) (hM n) (C n).encoder = 1) ∧
      ¬ (∃ (M : ℕ → ℕ) (hM : ∀ n, 0 < M n)
        (C : ∀ n, StochasticCode Bool n (M n)),
        Filter.liminf (fun n ↦ (codeRate n (M n) : EReal)) atTop ≤
          (⨆ P : InputDistSeq Bool, spectralInfMismatchRate W q P) ∧
        Filter.limsup (fun n ↦ stochErrorProb (W n) (q n) (hM n) (C n).encoder) atTop = 0) ∧
      ¬ (∃ (M : ℕ → ℕ) (hM : ∀ n, 0 < M n)
        (C : ∀ n, StochasticCode Bool n (M n)),
        Tendsto (fun n ↦ stochErrorProb (W n) (q n) (hM n) (C n).encoder)
          atTop (𝓝 0)) := by
  intro W q
  have h1 : ∀ (M : ℕ → ℕ) (hM : ∀ n, 0 < M n) (C : ∀ n, StochasticCode Bool n (M n)) (n : ℕ),
      stochErrorProb (W n) (q n) (hM n) (C n).encoder = 1 := fun M hM C n ↦
    stochErrorProb_zero_metric (W n) (hM n) (C n).encoder
  refine ⟨spectralInfMismatchRate_zero_metric W, mismatchCapacity_zero_metric W, h1, ?_, ?_⟩
  · rintro ⟨M, hM, C, _, hsup⟩
    simp_rw [h1 M hM C, Filter.limsup_const] at hsup
    norm_num at hsup
  · rintro ⟨M, hM, C, ht⟩
    simp_rw [h1 M hM C] at ht
    exact one_ne_zero (tendsto_const_nhds_iff.mp ht)

end ZeroMetricThCM

end Papers.arxiv_2604_17964
