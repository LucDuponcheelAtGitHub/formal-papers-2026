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

public import Papers.arxiv_2604_17964.DMCCCScaling

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Mismatch Capacity of Discrete-Memoryless Channels and Observations 1–6

Formalizes Theorem 4 (Eqs. (90)–(92)) and Section 4.C Observations
1–6 of Molina and Guillén i Fàbregas, *Mismatch Capacity under Stochastic Decoding*
(`arXiv:2604.17964v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_17964.mismatchCapacity_dmc_le_iSup_supExpectedMismatchRate`,
  `Papers.arxiv_2604_17964.supExpectedMismatchRate_le_mismatchCapacity`,
  `Papers.arxiv_2604_17964.mismatchCapacity_dmc_eq`,
  `Papers.arxiv_2604_17964.toReal_mismatchCapacity_dmc_eq`,
  `Papers.arxiv_2604_17964.tendsto_supExpectedMismatchRate_dmc`,
  `Papers.arxiv_2604_17964.tendsto_gmiCapacity_dmc`,
  `Papers.arxiv_2604_17964.tendsto_lmCapacity_dmc`,
  `Papers.arxiv_2604_17964.thCM_DMCadd`.
- `Papers.arxiv_2604_17964.exists_blockPMF_tendsto_mismatchCapacity`,
  `Papers.arxiv_2604_17964.exists_iid_o_n_achievable`,
  `Papers.arxiv_2604_17964.exists_cc_o_log_n_achievable`,
  `Papers.arxiv_2604_17964.tendsto_lmCapacity_sub_supExpectedMismatchRate_zero`,
  `Papers.arxiv_2604_17964.tendsto_gmiCapacity_sub_supExpectedMismatchRate_zero`.
- `Papers.arxiv_2604_17964.prodMetric_matchedMetric`,
  `Papers.arxiv_2604_17964.channelCapacity_dmc_eq_infoCapacity`,
  `Papers.arxiv_2604_17964.mismatchCapacity_bsc_eq_channelCapacity`,
  `Papers.arxiv_2604_17964.limsup_lmRateSup_nonpos_of_subexp_support`,
  `Papers.arxiv_2604_17964.eventually_exp_support_of_achieving_pos_capacity`.
- `Papers.arxiv_2604_17964.mismatchGap`,
  `Papers.arxiv_2604_17964.zero_le_mismatchGap`,
  `Papers.arxiv_2604_17964.mismatchCapacity_dmc_eq_lim_sub_klDiv`,
  `Papers.arxiv_2604_17964.mismatchGap_le_inv_mul_klDiv_of_mem_optimalInputSet`,
  `Papers.arxiv_2604_17964.mismatchGap_le_liminf_optimalInputSet`,
  `Papers.arxiv_2604_17964.mismatchCapacity_matchedMetric_dmc`,
  `Papers.arxiv_2604_17964.mismatchCapacity_erasureOnlyMetric_dmc`.

## Source correspondence

In `TIT_vsub.tex`:
- Theorem 4 (Eqs. (90)–(92)):
  `mismatchCapacity_dmc_eq`, `tendsto_gmiCapacity_dmc`, `tendsto_lmCapacity_dmc`,
  `tendsto_supExpectedMismatchRate_dmc`, `thCM_DMCadd`.
- Section 4.C Observation 1: `exists_iid_o_n_achievable`, `exists_cc_o_log_n_achievable`.
- Section 4.C Observation 2: `tendsto_lmCapacity_sub_supExpectedMismatchRate_zero`,
  `tendsto_gmiCapacity_sub_supExpectedMismatchRate_zero`.
- Section 4.C Observation 3: `channelCapacity_dmc_eq_infoCapacity`,
  `mismatchCapacity_bsc_eq_channelCapacity`, `mismatchCapacity_bsc_half`.
- Section 4.C Observation 4: `limsup_lmRateSup_nonpos_of_subexp_support`,
  `eventually_exp_support_of_achieving_pos_capacity`.
- Section 4.C Observation 5: `mismatchGap`, `zero_le_mismatchGap`,
  `mismatchCapacity_dmc_eq_lim_sub_klDiv`, `mismatchGap_le_inv_mul_klDiv_of_mem_optimalInputSet`,
  `mismatchGap_le_liminf_optimalInputSet`.
- Section 4.C Observation 6: `mismatchCapacity_matchedMetric_dmc`,
  `mismatchCapacity_erasureOnlyMetric_dmc`.

## Formalization Notes

- Section 4.C Observation 3 omits the strict boundary restrictions `0 < p'` and `p < 1/2` in its
  tilted-exponent formula; `mismatchCapacity_bsc_eq_channelCapacity` states the sharp open regime
  and `mismatchCapacity_bsc_half` records the zero-capacity boundary `p = 1/2`.
- Section 4.C Observation 5 states an unrestricted infimum over all `k`-letter input distributions;
  `mismatchGap_le_inv_mul_klDiv_of_mem_optimalInputSet` and `mismatchGap_le_liminf_optimalInputSet`
  formalize the repaired bound restricted to capacity-achieving inputs `optimalInputSet`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_17964

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

/-! ### Common DMC capacity helpers -/

section Helpers

variable {X Y : Type*}

private lemma nonempty_output_of_channel [Nonempty X] (W : DiscreteChannel X Y) :
    Nonempty Y :=
  let ⟨y, _⟩ := (W (Classical.arbitrary X)).support_nonempty
  ⟨y⟩

private lemma bddAbove_supExpectedMismatchRate [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) :
    BddAbove (Set.range fun k : {k : ℕ // 1 ≤ k} ↦ supExpectedMismatchRate W q k.1) :=
  ⟨infoCapacity W * Real.log 2, by
    rintro _ ⟨k, rfl⟩
    exact supExpectedMismatchRate_le_infoCapacity_mul_log_two W q hq_pos k.2⟩

private lemma nonneg_iSup_supExpectedMismatchRate [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) :
    0 ≤ ⨆ k : {k : ℕ // 1 ≤ k}, supExpectedMismatchRate W q k.1 :=
  (zero_le_supExpectedMismatchRate W q hq_pos 1).trans
    (le_ciSup (bddAbove_supExpectedMismatchRate W q hq_pos) ⟨1, le_rfl⟩)

private lemma iSup_supExpectedMismatchRate_le_infoCapacity [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) :
    (⨆ k : {k : ℕ // 1 ≤ k}, supExpectedMismatchRate W q k.1) ≤
      infoCapacity W * Real.log 2 :=
  ciSup_le fun k ↦ supExpectedMismatchRate_le_infoCapacity_mul_log_two W q hq_pos k.2

private lemma isStochAchievableRate_of_lt_mismatchCapacity
    (W : ChannelSeq X Y) (q : MetricSeq X Y) {R : ℝ} (hR : 0 ≤ R)
    (hR_lt : (R : EReal) < mismatchCapacity W q) :
    IsStochAchievableRate W q R := by
  rw [mismatchCapacity_eq_iSup_spectralInf] at hR_lt
  obtain ⟨P, hP⟩ := lt_iSup_iff.mp hR_lt
  exact isStochAchievableRate_of_lt_spectralInf W q P hR hP

end Helpers

/-! ### DMC capacity theorem (Theorem 4, Eqs. (90)–(92)) -/

section TheoremCMDMCAdd

variable {X Y : Type*}

/-- Converse for DMCs and product metrics satisfying `hq_pos`: the operational mismatch capacity
is upper-bounded by the multi-letter supremum of `supExpectedMismatchRate W q k`. -/
theorem mismatchCapacity_dmc_le_iSup_supExpectedMismatchRate
    [Fintype X] [Nonempty X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) :
    mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q) ≤
      ((⨆ k : {k : ℕ // 1 ≤ k}, supExpectedMismatchRate W q k.1 : ℝ) : EReal) := by
  have _ : Nonempty Y := nonempty_output_of_channel W
  have hUI : ∀ P : InputDistSeq X,
      IsNormMismatchUI (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q) P :=
    lemma_UI_of_finite W q hq_pos
  have hconv := (corExp_repaired_liminf_of_finite
    (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q) hUI).2
  have hev : (fun n ↦ ⨆ P_n : PMF (Fin n → X),
      (n : ℝ)⁻¹ * ∑' z : (Fin n → X) × (Fin n → Y),
        (channelJointPMF P_n (dmcExtend n W) z).toReal *
          (mismatchedInfoDensity P_n (prodMetric n q) z.1 z.2).toReal) =ᶠ[atTop]
      supExpectedMismatchRate W q :=
    (eventually_ge_atTop 1).mono fun n _ ↦ by
      rw [supExpectedMismatchRate_def]
      exact iSup_congr fun P_n ↦ (expectedMismatchRate_eq_tsum W q hq_pos n P_n).symm
  rw [Filter.liminf_congr hev, (tendsto_supExpectedMismatchRate W q hq_pos).liminf_eq] at hconv
  exact hconv

/-- For every `1 ≤ k`, `((supExpectedMismatchRate W q k : ℝ) : EReal)` never exceeds the
operational mismatch capacity of `(dmcExtend · W, prodMetric · q)`. -/
theorem supExpectedMismatchRate_le_mismatchCapacity [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) {k : ℕ} (hk : 1 ≤ k) :
    ((supExpectedMismatchRate W q k : ℝ) : EReal) ≤
      mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q) := by
  have _ : Nonempty Y := nonempty_output_of_channel W
  exact (EReal.coe_le_coe_iff.mpr (supExpectedMismatchRate_le_gmiCapacity W q hq_pos k)).trans
    (gmiCapacity_le_mismatchCapacity W q hq_pos hk)

/-- **Theorem 4**: for a DMC `W` and bounded metric `q` positive where
`W(y | x) > 0`, the operational mismatch capacity equals
`((⨆ k : {k : ℕ // 1 ≤ k}, supExpectedMismatchRate W q k.1 : ℝ) : EReal)`. -/
theorem mismatchCapacity_dmc_eq [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) :
    mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q) =
      ((⨆ k : {k : ℕ // 1 ≤ k}, supExpectedMismatchRate W q k.1 : ℝ) : EReal) := by
  let C_m : EReal := mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q)
  refine le_antisymm (mismatchCapacity_dmc_le_iSup_supExpectedMismatchRate W q hq_pos) ?_
  have hne_top : C_m ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _)
    (mismatchCapacity_dmc_le_iSup_supExpectedMismatchRate W q hq_pos)
  have hne_bot : C_m ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
    ((EReal.coe_le_coe_iff.mpr (zero_le_supExpectedMismatchRate W q hq_pos 1)).trans
      (supExpectedMismatchRate_le_mismatchCapacity W q hq_pos le_rfl))
  change _ ≤ C_m
  rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff]
  refine ciSup_le fun k ↦ ?_
  have hk_le : ((supExpectedMismatchRate W q k.1 : ℝ) : EReal) ≤ C_m :=
    supExpectedMismatchRate_le_mismatchCapacity W q hq_pos k.2
  rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff] at hk_le
  exact hk_le

/-- Real-valued formula for the DMC mismatch capacity. -/
theorem toReal_mismatchCapacity_dmc_eq [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) :
    (mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q)).toReal =
      ⨆ k : {k : ℕ // 1 ≤ k}, supExpectedMismatchRate W q k.1 := by
  rw [mismatchCapacity_dmc_eq W q hq_pos, EReal.toReal_coe]

/-- Nonnegativity of the real-valued DMC mismatch capacity. -/
theorem zero_le_toReal_mismatchCapacity_dmc [Finite X] [Nonempty X] [Finite Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) :
    0 ≤ (mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q)).toReal := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  rw [toReal_mismatchCapacity_dmc_eq W q hq_pos]
  exact nonneg_iSup_supExpectedMismatchRate W q hq_pos

/-- For `1 ≤ k`, `gmiCapacity W q k` never exceeds the real-valued DMC mismatch capacity. -/
theorem gmiCapacity_le_toReal_mismatchCapacity [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) {k : ℕ} (hk : 1 ≤ k) :
    gmiCapacity W q k ≤
      (mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q)).toReal := by
  have _ : Nonempty Y := nonempty_output_of_channel W
  have hle := gmiCapacity_le_mismatchCapacity W q hq_pos hk
  rw [mismatchCapacity_dmc_eq W q hq_pos, EReal.coe_le_coe_iff] at hle
  rwa [toReal_mismatchCapacity_dmc_eq W q hq_pos]

/-- For `1 ≤ k`, `lmCapacity W q k` never exceeds the real-valued DMC mismatch capacity. -/
theorem lmCapacity_le_toReal_mismatchCapacity [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) {k : ℕ} (hk : 1 ≤ k) :
    lmCapacity W q k ≤
      (mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q)).toReal := by
  have _ : Nonempty Y := nonempty_output_of_channel W
  have hle := lmCapacity_le_mismatchCapacity W q hq_pos hk
  rw [mismatchCapacity_dmc_eq W q hq_pos, EReal.coe_le_coe_iff] at hle
  rwa [toReal_mismatchCapacity_dmc_eq W q hq_pos]

/-- Convergence of `supExpectedMismatchRate W q k` to the real-valued DMC mismatch capacity
(Eqs. (90)–(92)). -/
theorem tendsto_supExpectedMismatchRate_dmc [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) :
    Tendsto (fun k ↦ supExpectedMismatchRate W q k) atTop
      (𝓝 (mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q)).toReal) := by
  rw [toReal_mismatchCapacity_dmc_eq W q hq_pos]
  exact tendsto_supExpectedMismatchRate W q hq_pos

/-- Convergence of `gmiCapacity W q k` to the real-valued DMC mismatch capacity. -/
theorem tendsto_gmiCapacity_dmc [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) :
    Tendsto (fun k ↦ gmiCapacity W q k) atTop
      (𝓝 (mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q)).toReal) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_supExpectedMismatchRate_dmc W q hq_pos)
    tendsto_const_nhds
    (Eventually.of_forall fun k ↦ supExpectedMismatchRate_le_gmiCapacity W q hq_pos k)
    ((eventually_ge_atTop 1).mono fun _ hk ↦ gmiCapacity_le_toReal_mismatchCapacity W q hq_pos hk)

/-- Convergence of `lmCapacity W q k` to the real-valued DMC mismatch capacity. -/
theorem tendsto_lmCapacity_dmc [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) :
    Tendsto (fun k ↦ lmCapacity W q k) atTop
      (𝓝 (mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q)).toReal) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_gmiCapacity_dmc W q hq_pos)
    tendsto_const_nhds
    (Eventually.of_forall fun k ↦ gmiCapacity_le_lmCapacity W q hq_pos k)
    ((eventually_ge_atTop 1).mono fun _ hk ↦ lmCapacity_le_toReal_mismatchCapacity W q hq_pos hk)

/-- **Theorem 4 (Eqs. (90)–(92))**: complete characterization of
the DMC mismatch capacity via the limiting `k`-letter GMI, LM, and expected mismatched rates,
with both `EReal` and `ℝ` limits and fixed-`k` i.i.d. and constant-composition achievability. -/
theorem thCM_DMCadd [Fintype X] [Nonempty X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) :
    let Wseq : ChannelSeq X Y := fun n ↦ dmcExtend n W
    let qseq : MetricSeq X Y := fun n ↦ prodMetric n q
    mismatchCapacity Wseq qseq = ((mismatchCapacity Wseq qseq).toReal : EReal) ∧
      Tendsto (fun k ↦ (gmiCapacity W q k : EReal)) atTop (𝓝 (mismatchCapacity Wseq qseq)) ∧
      Tendsto (fun k ↦ (lmCapacity W q k : EReal)) atTop (𝓝 (mismatchCapacity Wseq qseq)) ∧
      Tendsto (fun k ↦ (supExpectedMismatchRate W q k : EReal)) atTop
        (𝓝 (mismatchCapacity Wseq qseq)) ∧
      Tendsto (fun k ↦ gmiCapacity W q k) atTop (𝓝 (mismatchCapacity Wseq qseq).toReal) ∧
      Tendsto (fun k ↦ lmCapacity W q k) atTop (𝓝 (mismatchCapacity Wseq qseq).toReal) ∧
      Tendsto (fun k ↦ supExpectedMismatchRate W q k) atTop
        (𝓝 (mismatchCapacity Wseq qseq).toReal) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ R : ℝ, 0 ≤ R → R < gmiCapacity W q k →
        IsStochAchievableRate Wseq qseq R) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ R : ℝ, 0 ≤ R → R < lmCapacity W q k →
        IsStochAchievableRate Wseq qseq R) := by
  intro Wseq qseq
  have hcap_eq : mismatchCapacity Wseq qseq = ((mismatchCapacity Wseq qseq).toReal : EReal) := by
    rw [toReal_mismatchCapacity_dmc_eq W q hq_pos, ← mismatchCapacity_dmc_eq W q hq_pos]
  have hlim_gmi := tendsto_gmiCapacity_dmc W q hq_pos
  have hlim_lm := tendsto_lmCapacity_dmc W q hq_pos
  have hlim_exp := tendsto_supExpectedMismatchRate_dmc W q hq_pos
  refine ⟨hcap_eq, ?_, ?_, ?_, hlim_gmi, hlim_lm, hlim_exp, ?_, ?_⟩
  · exact hcap_eq ▸ (continuous_coe_real_ereal.tendsto _).comp hlim_gmi
  · exact hcap_eq ▸ (continuous_coe_real_ereal.tendsto _).comp hlim_lm
  · exact hcap_eq ▸ (continuous_coe_real_ereal.tendsto _).comp hlim_exp
  · intro k hk R hR hlt
    exact isStochAchievableRate_of_lt_mismatchCapacity Wseq qseq hR
      (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlt)
        (by rw [hcap_eq, EReal.coe_le_coe_iff]
            exact gmiCapacity_le_toReal_mismatchCapacity W q hq_pos hk))
  · intro k hk R hR hlt
    exact isStochAchievableRate_of_lt_mismatchCapacity Wseq qseq hR
      (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlt)
        (by rw [hcap_eq, EReal.coe_le_coe_iff]
            exact lmCapacity_le_toReal_mismatchCapacity W q hq_pos hk))

end TheoremCMDMCAdd

/-! ### Section 4.C Observations 1–2: scaling rates and vanishing `(s, a^k)` gap -/

section DMCObservationsOneTwo

variable {X Y : Type*}

/-- Existence of a sequence of `k`-letter input distributions `Q k` whose expected mismatched
rates converge to the DMC mismatch capacity. -/
theorem exists_blockPMF_tendsto_mismatchCapacity [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) :
    ∃ Q : ∀ k : ℕ, PMF (Fin k → X),
      Tendsto (fun k ↦ expectedMismatchRate W q k (Q k)) atTop
        (𝓝 (mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q)).toReal) := by
  have hex : ∀ k : ℕ, 1 ≤ k → ∃ P : PMF (Fin k → X),
      supExpectedMismatchRate W q k - (k : ℝ)⁻¹ ≤ expectedMismatchRate W q k P ∧
        expectedMismatchRate W q k P ≤ supExpectedMismatchRate W q k := fun k hk ↦ by
    have hlt : supExpectedMismatchRate W q k - (k : ℝ)⁻¹ <
        ⨆ P : PMF (Fin k → X), expectedMismatchRate W q k P := by
      rw [← supExpectedMismatchRate_def]
      exact sub_lt_self _ (inv_pos.mpr (Nat.cast_pos.mpr hk))
    obtain ⟨P, hP⟩ := exists_lt_of_lt_ciSup hlt
    exact ⟨P, hP.le, by
      rw [supExpectedMismatchRate_def]
      exact le_ciSup (bddAbove_expectedMismatchRate_range W q hq_pos k) P⟩
  let Q : ∀ k : ℕ, PMF (Fin k → X)
    | 0 => PMF.pure Fin.elim0
    | k + 1 => (hex (k + 1) (Nat.succ_pos k)).choose
  refine ⟨Q, ?_⟩
  have hlo : Tendsto (fun k : ℕ ↦ supExpectedMismatchRate W q k - (k : ℝ)⁻¹) atTop
      (𝓝 (mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q)).toReal) := by
    have ht0 : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using (tendsto_supExpectedMismatchRate_dmc W q hq_pos).sub ht0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo
    (tendsto_supExpectedMismatchRate_dmc W q hq_pos)
    ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
  · rcases k with _ | k'
    · omega
    · exact (hex (k' + 1) (Nat.succ_pos k')).choose_spec.1
  · rcases k with _ | k'
    · omega
    · exact (hex (k' + 1) (Nat.succ_pos k')).choose_spec.2

/-- **Section 4.C Observation 1 (`k_n = o(n)` i.i.d. scaling)**: for every diverging blocklength
sequence `k : ℕ → ℕ` with `∀ n, 1 ≤ k n` and `k n / n → 0`, there exist `k n`-letter input
distributions `Q n` whose expected mismatched rates converge to `C_q(W)` and whose `o(n)`
block-padded i.i.d. random codes achieve every rate `0 ≤ R < C_q(W)` (`IsBlockIIDAchievableRate`).
-/
theorem exists_iid_o_n_achievable [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) (k : ℕ → ℕ) (hk : ∀ n, 1 ≤ k n)
    (hk_top : Tendsto k atTop atTop)
    (hk_o : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∃ Q : ∀ n : ℕ, PMF (Fin (k n) → X),
      Tendsto (fun n ↦ expectedMismatchRate W q (k n) (Q n)) atTop
        (𝓝 (mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q)).toReal) ∧
      ∀ R : ℝ, 0 ≤ R →
        R < (mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q)).toReal →
        IsBlockIIDAchievableRate W q k Q R := by
  have _ : Nonempty Y := nonempty_output_of_channel W
  obtain ⟨Q_blk, hQ_blk⟩ := exists_blockPMF_tendsto_mismatchCapacity W q hq_pos
  have hQ_lim : Tendsto (fun n ↦ expectedMismatchRate W q (k n) (Q_blk (k n))) atTop
      (𝓝 (mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q)).toReal) :=
    hQ_blk.comp hk_top
  refine ⟨fun n ↦ Q_blk (k n), hQ_lim, fun R hR hR_lt ↦ ?_⟩
  refine isStochAchievableRate_of_iid_o_n W q hq_pos k hk hk_o (fun n ↦ Q_blk (k n)) hR ?_
  rwa [hQ_lim.liminf_eq]

/-- **Section 4.C Observation 1 (`k_n = o(log n)` constant-composition scaling)**: for every
diverging blocklength sequence `k : ℕ → ℕ` with `∀ n, 1 ≤ k n` and `k n / Real.log n → 0`,
there exist `k n`-letter input distributions `Q n` whose expected mismatched rates converge to
`C_q(W)` and whose `o(log n)` constant-composition random codes achieve every rate `0 ≤ R < C_q(W)`
(`IsBlockCCAchievableRate`). -/
theorem exists_cc_o_log_n_achievable [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) (k : ℕ → ℕ) (hk : ∀ n, 1 ≤ k n)
    (hk_top : Tendsto k atTop atTop)
    (hk_o : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0)) :
    ∃ Q : ∀ n : ℕ, PMF (Fin (k n) → X),
      Tendsto (fun n ↦ expectedMismatchRate W q (k n) (Q n)) atTop
        (𝓝 (mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q)).toReal) ∧
      ∀ R : ℝ, 0 ≤ R →
        R < (mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q)).toReal →
        IsBlockCCAchievableRate W q k Q R := by
  have _ : Nonempty Y := nonempty_output_of_channel W
  obtain ⟨Q_blk, hQ_blk⟩ := exists_blockPMF_tendsto_mismatchCapacity W q hq_pos
  have hQ_lim : Tendsto (fun n ↦ expectedMismatchRate W q (k n) (Q_blk (k n))) atTop
      (𝓝 (mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q)).toReal) :=
    hQ_blk.comp hk_top
  refine ⟨fun n ↦ Q_blk (k n), hQ_lim, fun R hR hR_lt ↦ ?_⟩
  refine isStochAchievableRate_of_cc_o_log_n W q hq_pos k hk hk_o (fun n ↦ Q_blk (k n)) hR ?_
  rwa [hQ_lim.liminf_eq]

/-- **Section 4.C Observation 2**: the gain of optimizing `(s, a^k)` over `P_{X^k}` alone in
`lmCapacity W q k` vanishes as `k → ∞`. -/
theorem tendsto_lmCapacity_sub_supExpectedMismatchRate_zero
    [Fintype X] [Nonempty X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) :
    Tendsto (fun k ↦ lmCapacity W q k - supExpectedMismatchRate W q k) atTop (𝓝 0) := by
  simpa using (tendsto_lmCapacity_dmc W q hq_pos).sub
    (tendsto_supExpectedMismatchRate_dmc W q hq_pos)

/-- **Section 4.C Observation 2**: the gain of optimizing `s ∈ (0, 1]` over `P_{X^k}` alone in
`gmiCapacity W q k` vanishes as `k → ∞`. -/
theorem tendsto_gmiCapacity_sub_supExpectedMismatchRate_zero
    [Fintype X] [Nonempty X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) :
    Tendsto (fun k ↦ gmiCapacity W q k - supExpectedMismatchRate W q k) atTop (𝓝 0) := by
  simpa using (tendsto_gmiCapacity_dmc W q hq_pos).sub
    (tendsto_supExpectedMismatchRate_dmc W q hq_pos)

end DMCObservationsOneTwo

/-! ### Section 4.C Observations 3–4: BSC witness, matched DMC capacity, and support growth -/

section DMCObservationsThreeFour

variable {X Y : Type*}

/-- The `n`-fold product of the single-letter matched metric `matchedMetric W` coincides with the
matched metric of `dmcExtend n W`. -/
theorem prodMetric_matchedMetric (n : ℕ) (W : DiscreteChannel X Y) :
    prodMetric n (matchedMetric W) = matchedMetric (dmcExtend n W) := by
  funext x y
  apply ENNReal.coe_injective
  rw [coe_prodMetric_matchedMetric, coe_matchedMetric_apply]

/-- Operational deterministic channel capacity of a finite-alphabet DMC `(fun n ↦ dmcExtend n W)`
equals `infoCapacity W * Real.log 2` nats per channel use. -/
theorem channelCapacity_dmc_eq_infoCapacity [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    channelCapacity (fun n ↦ dmcExtend n W) = ((infoCapacity W * Real.log 2 : ℝ) : EReal) := by
  have _ : Nonempty Y := nonempty_output_of_channel W
  rw [← mismatchCapacity_matched (fun n ↦ dmcExtend n W)]
  have hq : (fun n ↦ matchedMetric (dmcExtend n W)) = fun n ↦ prodMetric n (matchedMetric W) :=
    funext fun n ↦ (prodMetric_matchedMetric n W).symm
  rw [hq, mismatchCapacity_dmc_eq W (matchedMetric W) (fun _ _ hw ↦ matchedMetric_pos W hw)]
  congr 1
  have hconst : ∀ k : {k : ℕ // 1 ≤ k},
      supExpectedMismatchRate W (matchedMetric W) k.1 = infoCapacity W * Real.log 2 :=
    fun k ↦ supExpectedMismatchRate_matchedMetric W k.2
  simp_rw [hconst]
  have _ : Nonempty {k : ℕ // 1 ≤ k} := ⟨⟨1, le_rfl⟩⟩
  exact ciSup_const

/-- Real-valued operational channel capacity of a finite-alphabet DMC. -/
theorem toReal_channelCapacity_dmc_eq [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    (channelCapacity (fun n ↦ dmcExtend n W)).toReal = infoCapacity W * Real.log 2 := by
  rw [channelCapacity_dmc_eq_infoCapacity W, EReal.toReal_coe]

/-- **Section 4.C Observation 3**: for `W = BSC(p)` and `q = BSC(p')` with `0 < p' ≤ p < 1 / 2`,
the mismatch capacity equals the channel capacity `(1 - H_2(p)) * log 2`, is already achieved at
`k = 1` by GMI with `s = log ((1 - p) / p) / log ((1 - p') / p') ∈ (0, 1]`, and is asymptotically
achieved at `s = 1` as `k → ∞`. -/
theorem mismatchCapacity_bsc_eq_channelCapacity {p p' : ℝ} (hp'_pos : 0 < p') (hpp' : p' ≤ p)
    (hp_half : p < 1 / 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let W : DiscreteChannel Bool Bool := binarySymmetricChannel p hp0 hp1
    let q : StochasticMetric Bool Bool :=
      fun x y ↦ if y = x then (1 - p').toNNReal else p'.toNNReal
    let s : ℝ := Real.log ((1 - p) / p) / Real.log ((1 - p') / p')
    (∀ x y, W x y ≠ 0 → 0 < q x y) ∧
      s ∈ Set.Ioc (0 : ℝ) 1 ∧
      mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q) =
        channelCapacity (fun n ↦ dmcExtend n W) ∧
      (mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q)).toReal =
        (1 - Real.qaryEntropyBase 2 p) * Real.log 2 ∧
      gmiCapacity W q 1 = (1 - Real.qaryEntropyBase 2 p) * Real.log 2 ∧
      Tendsto (fun k ↦ supExpectedMismatchRate W q k) atTop
        (𝓝 ((1 - Real.qaryEntropyBase 2 p) * Real.log 2)) := by
  intro W q s
  obtain ⟨hq_pos, hs_mem, hgmi_unif⟩ := gmiRate_bsc_uniform hp'_pos hpp' hp_half hp0 hp1
  have hinfo : infoCapacity W = 1 - Real.qaryEntropyBase 2 p :=
    infoCapacity_binarySymmetricChannel p hp0 hp1
  have hgmi1_ge : infoCapacity W * Real.log 2 ≤ gmiCapacity W q 1 := by
    rw [← hgmi_unif, gmiCapacity_def]
    refine le_trans ?_
      (le_ciSup (bddAbove_gmiRateSup_range W q hq_pos 1) (PMF.uniformFintype (Fin 1 → Bool)))
    rw [gmiRateSup_def]
    exact le_ciSup (f := fun s' : Set.Ioc (0 : ℝ) 1 ↦
      gmiRate W q 1 (PMF.uniformFintype (Fin 1 → Bool)) s'.1)
      ⟨Real.log (Fintype.card Bool : ℝ), by
        rintro _ ⟨s', rfl⟩
        dsimp only
        rw [gmiRate_def]
        exact lmRate_le_log_card W q hq_pos 1 _ s'.1 0⟩ ⟨s, hs_mem⟩
  have hgmi1_le : gmiCapacity W q 1 ≤ infoCapacity W * Real.log 2 :=
    (gmiCapacity_le_lmCapacity W q hq_pos 1).trans (lmCapacity_le_infoCapacity W q hq_pos le_rfl)
  have hgmi1 : gmiCapacity W q 1 = infoCapacity W * Real.log 2 := le_antisymm hgmi1_le hgmi1_ge
  have hcap_eq :
      mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q) =
        channelCapacity (fun n ↦ dmcExtend n W) := by
    refine le_antisymm (mismatchCapacity_le_channelCapacity _ _) ?_
    rw [channelCapacity_dmc_eq_infoCapacity W, ← hgmi1]
    exact gmiCapacity_le_mismatchCapacity W q hq_pos le_rfl
  have htoReal :
      (mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q)).toReal =
        (1 - Real.qaryEntropyBase 2 p) * Real.log 2 := by
    rw [hcap_eq, toReal_channelCapacity_dmc_eq W, hinfo]
  have hlim := tendsto_supExpectedMismatchRate_dmc W q hq_pos
  rw [htoReal] at hlim
  exact ⟨hq_pos, hs_mem, hcap_eq, htoReal, hgmi1.trans (hinfo ▸ rfl), hlim⟩

/-- Boundary case `p = 1 / 2` for Observation 3: a symmetric binary channel with crossover
probability `1 / 2` has zero channel capacity and zero mismatch capacity for any metric `q`
positive on the channel support. -/
theorem mismatchCapacity_bsc_half (q : StochasticMetric Bool Bool)
    (hq_pos : ∀ x y, binarySymmetricChannel (1 / 2) (by norm_num) (by norm_num) x y ≠ 0 →
      0 < q x y) :
    let W := binarySymmetricChannel (1 / 2) (by norm_num) (by norm_num)
    infoCapacity W = 0 ∧
      channelCapacity (fun n ↦ dmcExtend n W) = 0 ∧
      mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q) = 0 := by
  intro W
  have hinfo : infoCapacity W = 0 := by
    rw [infoCapacity_binarySymmetricChannel, Real.qaryEntropyBase_two_half, sub_self]
  have hchan : channelCapacity (fun n ↦ dmcExtend n W) = 0 := by
    rw [channelCapacity_dmc_eq_infoCapacity W, hinfo, zero_mul, EReal.coe_zero]
  have hmcap : mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q) = 0 := by
    refine le_antisymm ?_ ?_
    · exact hchan ▸ mismatchCapacity_le_channelCapacity _ _
    · exact (EReal.coe_le_coe_iff.mpr (zero_le_supExpectedMismatchRate W q hq_pos 1)).trans
        (supExpectedMismatchRate_le_mismatchCapacity W q hq_pos le_rfl)
  exact ⟨hinfo, hchan, hmcap⟩

/-- **Section 4.C Observation 4**: if the normalized support logarithm `k⁻¹ log |supp(P_k)|`
vanishes as `k → ∞`, then `limsup_{k → ∞} lmRateSup W q k (P k) ≤ 0` (and likewise for
`gmiRateSup`). -/
theorem limsup_lmRateSup_nonpos_of_subexp_support [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) (P : ∀ k : ℕ, PMF (Fin k → X))
    (hsub : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ * Real.log ((P k).support.ncard : ℝ))
      atTop (𝓝 0)) :
    Filter.limsup (fun k ↦ lmRateSup W q k (P k)) atTop ≤ 0 ∧
      Filter.limsup (fun k ↦ gmiRateSup W q k (P k)) atTop ≤ 0 := by
  have _ : Nonempty Y := nonempty_output_of_channel W
  obtain ⟨m_q, M_q, hmq0, hmq1, hMq, hqM, hqm⟩ := exists_metric_envelope W q hq_pos
  have hge_bd : ∀ k : ℕ, 1 ≤ k →
      -(Real.log M_q - Real.log m_q) ≤ lmRateSup W q k (P k) := fun k hk ↦ by
    have h1 := lmRate_ge_neg_envelope hmq0 hmq1 hMq le_rfl W q hqM hqm hk (P k)
      ⟨zero_lt_one, le_rfl⟩ 0 (fun _ ↦ by simp)
    rw [mul_zero, add_zero] at h1
    rw [lmRateSup_def]
    refine h1.trans (le_trans (le_ciSup (f := fun a : (Fin k → X) → ℝ ↦
        lmRate W q k (P k) 1 a) ⟨Real.log (Fintype.card X : ℝ), by
        rintro _ ⟨a, rfl⟩
        exact lmRate_le_log_card W q hq_pos k (P k) 1 a⟩ 0) ?_)
    exact le_ciSup (f := fun s : Set.Ioc (0 : ℝ) 1 ↦ ⨆ a, lmRate W q k (P k) s.1 a)
      ⟨Real.log (Fintype.card X : ℝ), by
        rintro _ ⟨s, rfl⟩
        exact ciSup_le fun a ↦ lmRate_le_log_card W q hq_pos k (P k) s.1 a⟩
      ⟨1, zero_lt_one, le_rfl⟩
  have hcobdd_lm :
      IsCoboundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ lmRateSup W q k (P k)) :=
    (Filter.isBoundedUnder_of_eventually_ge
      ((eventually_ge_atTop 1).mono hge_bd)).isCoboundedUnder_le
  have hge_gmi : ∀ k : ℕ, 1 ≤ k →
      -(Real.log M_q - Real.log m_q) ≤ gmiRateSup W q k (P k) := fun k hk ↦ by
    have h1 := lmRate_ge_neg_envelope hmq0 hmq1 hMq le_rfl W q hqM hqm hk (P k)
      ⟨zero_lt_one, le_rfl⟩ 0 (fun _ ↦ by simp)
    rw [mul_zero, add_zero, ← gmiRate_def] at h1
    rw [gmiRateSup_def]
    exact h1.trans (le_ciSup (f := fun s : Set.Ioc (0 : ℝ) 1 ↦ gmiRate W q k (P k) s.1)
      ⟨Real.log (Fintype.card X : ℝ), by
        rintro _ ⟨s, rfl⟩
        dsimp only
        rw [gmiRate_def]
        exact lmRate_le_log_card W q hq_pos k (P k) s.1 0⟩ ⟨1, zero_lt_one, le_rfl⟩)
  have hcobdd_gmi :
      IsCoboundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ gmiRateSup W q k (P k)) :=
    (Filter.isBoundedUnder_of_eventually_ge
      ((eventually_ge_atTop 1).mono hge_gmi)).isCoboundedUnder_le
  refine ⟨?_, ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ k : ℕ in atTop, lmRateSup W q k (P k) ≤ 0 + ε :=
      (hsub.eventually (Iic_mem_nhds hε)).mono fun k hk ↦
        (lmRateSup_le_inv_mul_log_ncard_support W q hq_pos k (P k)).trans (by linarith)
    exact Filter.limsup_le_of_le hcobdd_lm hev
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ k : ℕ in atTop, gmiRateSup W q k (P k) ≤ 0 + ε :=
      (hsub.eventually (Iic_mem_nhds hε)).mono fun k hk ↦
        (gmiRateSup_le_inv_mul_log_ncard_support W q hq_pos k (P k)).trans (by linarith)
    exact Filter.limsup_le_of_le hcobdd_gmi hev

/-- **Section 4.C Observation 4**: any sequence of `k`-letter input distributions achieving a
positive rate `r ≤ lmRateSup W q k (P k)` eventually has exponentially growing support
`Real.exp (k * r) ≤ (P k).support.ncard`. -/
theorem eventually_exp_support_of_achieving_pos_capacity [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) (P : ∀ k : ℕ, PMF (Fin k → X)) {r : ℝ}
    (hr_ach : ∀ᶠ k : ℕ in atTop, r ≤ lmRateSup W q k (P k)) :
    ∀ᶠ k : ℕ in atTop, Real.exp ((k : ℝ) * r) ≤ ((P k).support.ncard : ℝ) := by
  refine ((eventually_ge_atTop 1).and hr_ach).mono fun k ⟨hk, hrate⟩ ↦ ?_
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlog_le := hrate.trans (lmRateSup_le_inv_mul_log_ncard_support W q hq_pos k (P k))
  have hmul : (k : ℝ) * r ≤ Real.log ((P k).support.ncard : ℝ) :=
    (le_inv_mul_iff₀ hk_pos).mp hlog_le
  have hsupp_pos : (0 : ℝ) < ((P k).support.ncard : ℝ) :=
    Nat.cast_pos.mpr (P k).support_nonempty.ncard_pos
  calc Real.exp ((k : ℝ) * r) ≤ Real.exp (Real.log ((P k).support.ncard : ℝ)) :=
        Real.exp_le_exp.mpr hmul
    _ = ((P k).support.ncard : ℝ) := Real.exp_log hsupp_pos

end DMCObservationsThreeFour

/-! ### Section 4.C Observations 5–6: mismatch gap and particular cases -/

section DMCObservationsFiveSix

variable {X Y : Type*}

/-- Mismatch capacity gap `\eta = C(W) - \widetilde{C}_q(W)` in nats per channel use
(Section 4.C Observation 5). -/
@[nolint defsWithUnderscore]
def mismatchGap [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) : ℝ :=
  infoCapacity W * Real.log 2 -
    (mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q)).toReal

/-- Definitional unfolding of `mismatchGap`. -/
theorem mismatchGap_def [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) :
    mismatchGap W q = infoCapacity W * Real.log 2 -
      (mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q)).toReal := by rfl

/-- The mismatch capacity gap is unconditionally non-negative: `0 ≤ mismatchGap W q`. -/
theorem zero_le_mismatchGap [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y) :
    0 ≤ mismatchGap W q := by
  rw [mismatchGap_def, sub_nonneg]
  let C_m := mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q)
  have hle : C_m ≤ ((infoCapacity W * Real.log 2 : ℝ) : EReal) :=
    (mismatchCapacity_le_channelCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q)).trans_eq
      (channelCapacity_dmc_eq_infoCapacity W)
  by_cases hbot : C_m = ⊥
  · change C_m.toReal ≤ infoCapacity W * Real.log 2
    rw [hbot, EReal.toReal_bot]
    exact mul_nonneg (infoCapacity_nonneg W) (Real.log_pos (by norm_num)).le
  · have htr := EReal.toReal_le_toReal hle hbot (EReal.coe_ne_top _)
    rw [EReal.toReal_coe] at htr
    exact htr

/-- **Section 4.C Observation 5 (Eqs. (90)–(92) in `I - D` form)**: under `hq_pos`,
`sup_{P_{X^k}} (k⁻¹ I(X^k; Y^k) - k⁻¹ D(P_{X^k} W^k || \widetilde{P}_{X^k Y^k}))` converges to
the real-valued DMC mismatch capacity. -/
theorem mismatchCapacity_dmc_eq_lim_sub_klDiv [Fintype X] [Nonempty X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) :
    Tendsto (fun k : ℕ ↦ ⨆ P : PMF (Fin k → X),
        ((k : ℝ)⁻¹ * (channelMutualInfo P (dmcExtend k W) * Real.log 2) -
          (k : ℝ)⁻¹ * (klDiv (channelJointPMF P (dmcExtend k W)).toMeasure
            (metricJointPMF P (dmcExtend k W) (prodMetric k q)).toMeasure).toReal))
      atTop (𝓝 (mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q)).toReal) := by
  have hev : (fun k : ℕ ↦ ⨆ P : PMF (Fin k → X),
      ((k : ℝ)⁻¹ * (channelMutualInfo P (dmcExtend k W) * Real.log 2) -
        (k : ℝ)⁻¹ * (klDiv (channelJointPMF P (dmcExtend k W)).toMeasure
          (metricJointPMF P (dmcExtend k W) (prodMetric k q)).toMeasure).toReal)) =ᶠ[atTop]
      supExpectedMismatchRate W q :=
    (eventually_ge_atTop 1).mono fun k hk ↦ by
      rw [supExpectedMismatchRate_def]
      exact iSup_congr fun P ↦ (expectedMismatchRate_eq_sub_klDiv W q hq_pos hk P).symm
  exact (tendsto_supExpectedMismatchRate_dmc W q hq_pos).congr' hev.symm

/-- **Section 4.C Observation 5 (repaired finite-order gap bound)**: for every `1 ≤ k` and any
capacity-achieving input `P ∈ optimalInputSet (dmcExtend k W)`,
`0 ≤ mismatchGap W q ≤ k⁻¹ * D(P W^k || \widetilde{P}_{X^k Y^k})`. -/
theorem mismatchGap_le_inv_mul_klDiv_of_mem_optimalInputSet
    [Fintype X] [Nonempty X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) {k : ℕ} (hk : 1 ≤ k)
    {P : PMF (Fin k → X)} (hP : P ∈ optimalInputSet (dmcExtend k W)) :
    0 ≤ mismatchGap W q ∧
      mismatchGap W q ≤
        (k : ℝ)⁻¹ * (klDiv (channelJointPMF P (dmcExtend k W)).toMeasure
          (metricJointPMF P (dmcExtend k W) (prodMetric k q)).toMeasure).toReal := by
  refine ⟨zero_le_mismatchGap W q, ?_⟩
  rw [mismatchGap_def, toReal_mismatchCapacity_dmc_eq W q hq_pos]
  have h1 := sub_div_klDiv_le_supExpectedMismatchRate W q hq_pos hk hP
  have h2 : supExpectedMismatchRate W q k ≤
      ⨆ k' : {k' : ℕ // 1 ≤ k'}, supExpectedMismatchRate W q k'.1 :=
    le_ciSup (bddAbove_supExpectedMismatchRate W q hq_pos) ⟨k, hk⟩
  linarith

/-- **Section 4.C Observation 5 (repaired asymptotic gap bound)**: along any sequence of
capacity-achieving `k`-letter input distributions `P_k ∈ optimalInputSet (dmcExtend k W)`,
`0 ≤ mismatchGap W q ≤ liminf_{k → ∞} k⁻¹ * D(P_k W^k || \widetilde{P}_{X^k Y^k})`. -/
theorem mismatchGap_le_liminf_optimalInputSet
    [Fintype X] [Nonempty X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y)
    (P : ∀ k : ℕ, PMF (Fin k → X))
    (hP : ∀ k : ℕ, 1 ≤ k → P k ∈ optimalInputSet (dmcExtend k W)) :
    0 ≤ mismatchGap W q ∧
      mismatchGap W q ≤ Filter.liminf (fun k : ℕ ↦
        (k : ℝ)⁻¹ * (klDiv (channelJointPMF (P k) (dmcExtend k W)).toMeasure
          (metricJointPMF (P k) (dmcExtend k W) (prodMetric k q)).toMeasure).toReal) atTop := by
  have _ : Nonempty Y := nonempty_output_of_channel W
  obtain ⟨m_q, M_q, hmq0, hmq1, hMq, hqM, hqm⟩ := exists_metric_envelope W q hq_pos
  have hub : ∀ k : ℕ, 1 ≤ k →
      (k : ℝ)⁻¹ * (klDiv (channelJointPMF (P k) (dmcExtend k W)).toMeasure
        (metricJointPMF (P k) (dmcExtend k W) (prodMetric k q)).toMeasure).toReal ≤
      infoCapacity W * Real.log 2 + (Real.log M_q - Real.log m_q) := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hid := expectedMismatchRate_eq_sub_klDiv W q hq_pos hk (P k)
    have hmi := hP k hk
    rw [mem_optimalInputSet_iff, infoCapacity_dmcExtend k W] at hmi
    rw [hmi, show (k : ℝ)⁻¹ * ((k : ℝ) * infoCapacity W * Real.log 2) =
      infoCapacity W * Real.log 2 from by field_simp [hk_pos.ne']] at hid
    have hlow := lmRate_ge_neg_envelope hmq0 hmq1 hMq le_rfl W q hqM hqm hk (P k)
      ⟨zero_lt_one, le_rfl⟩ 0 (fun _ ↦ by simp)
    rw [mul_zero, add_zero, ← gmiRate_def, ← expectedMismatchRate_def] at hlow
    linarith
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun k : ℕ ↦
      (k : ℝ)⁻¹ * (klDiv (channelJointPMF (P k) (dmcExtend k W)).toMeasure
        (metricJointPMF (P k) (dmcExtend k W) (prodMetric k q)).toMeasure).toReal) :=
    (Filter.isBoundedUnder_of_eventually_le ((eventually_ge_atTop 1).mono hub)).isCoboundedUnder_ge
  refine ⟨zero_le_mismatchGap W q, Filter.le_liminf_of_le hcobdd ?_⟩
  exact (eventually_ge_atTop 1).mono fun k hk ↦
    (mismatchGap_le_inv_mul_klDiv_of_mem_optimalInputSet W q hq_pos hk (hP k hk)).2

/-- **Section 4.C Observation 6(i)**: for the matched metric `q = matchedMetric W`, the DMC
mismatch capacity reduces to single-letter mutual information maximization. -/
theorem mismatchCapacity_matchedMetric_dmc [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    let q := matchedMetric W
    (mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q)).toReal =
        supExpectedMismatchRate W q 1 ∧
      (mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q)).toReal =
        infoCapacity W * Real.log 2 ∧
      (mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q)).toReal =
        ⨆ P : PMF (Fin 1 → X), expectedMismatchRate W q 1 P ∧
      (mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q)).toReal =
        ⨆ p : PMF X, channelMutualInfo p W * Real.log 2 := by
  intro q
  have _ : Nonempty Y := nonempty_output_of_channel W
  have hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y := fun _ _ hw ↦ matchedMetric_pos W hw
  have hcap_eq :
      (mismatchCapacity (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q)).toReal =
        infoCapacity W * Real.log 2 := by
    have hq_seq : (fun n ↦ prodMetric n q) = fun n ↦ matchedMetric (dmcExtend n W) :=
      funext fun n ↦ prodMetric_matchedMetric n W
    rw [hq_seq, mismatchCapacity_matched, toReal_channelCapacity_dmc_eq]
  have hsup1 : supExpectedMismatchRate W q 1 = infoCapacity W * Real.log 2 :=
    supExpectedMismatchRate_matchedMetric W le_rfl
  have hpi : (⨆ p : PMF X, channelMutualInfo p W * Real.log 2) = infoCapacity W * Real.log 2 := by
    have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    refine le_antisymm ?_ ?_
    · exact ciSup_le fun p ↦
        mul_le_mul_of_nonneg_right (channelMutualInfo_le_infoCapacity p W) hlog2
    · obtain ⟨p_opt, hp_opt⟩ := optimalInputSet_nonempty W
      rw [mem_optimalInputSet_iff] at hp_opt
      rw [← hp_opt]
      exact le_ciSup ⟨infoCapacity W * Real.log 2, by
        rintro _ ⟨p, rfl⟩
        exact mul_le_mul_of_nonneg_right (channelMutualInfo_le_infoCapacity p W) hlog2⟩ p_opt
  refine ⟨hcap_eq.trans hsup1.symm, hcap_eq, ?_, hcap_eq.trans hpi.symm⟩
  rw [← supExpectedMismatchRate_def]
  exact hcap_eq.trans hsup1.symm

/-- **Section 4.C Observation 6(ii)**: for the erasures-only metric `erasureOnlyMetric W`,
the DMC mismatch capacity is the `k → ∞` limit of the explicit erasures-only multi-letter rates.
-/
theorem mismatchCapacity_erasureOnlyMetric_dmc [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    Tendsto (fun k : ℕ ↦ ⨆ P : PMF (Fin k → X),
        (k : ℝ)⁻¹ * ∑ x : Fin k → X, ∑ y : Fin k → Y,
          (P x).toReal * (dmcExtend k W x y).toReal *
            (if P x * dmcExtend k W x y = 0 then 0
             else -Real.log (∑ x' : Fin k → X,
               if dmcExtend k W x' y = 0 then 0 else (P x').toReal)))
      atTop
      (𝓝 (mismatchCapacity (fun n ↦ dmcExtend n W)
        (fun n ↦ prodMetric n (erasureOnlyMetric W))).toReal) := by
  have hq_pos : ∀ x y, W x y ≠ 0 → 0 < erasureOnlyMetric W x y := fun _ _ hw ↦
    erasureOnlyMetric_pos W hw
  have hlim := tendsto_supExpectedMismatchRate_dmc W (erasureOnlyMetric W) hq_pos
  have heq : (fun k : ℕ ↦ ⨆ P : PMF (Fin k → X),
      (k : ℝ)⁻¹ * ∑ x : Fin k → X, ∑ y : Fin k → Y,
        (P x).toReal * (dmcExtend k W x y).toReal *
          (if P x * dmcExtend k W x y = 0 then 0
           else -Real.log (∑ x' : Fin k → X,
             if dmcExtend k W x' y = 0 then 0 else (P x').toReal))) =
      supExpectedMismatchRate W (erasureOnlyMetric W) := by
    funext k
    rw [supExpectedMismatchRate_def]
    exact iSup_congr fun P ↦ (expectedMismatchRate_erasureOnlyMetric W k P).symm
  rwa [heq]

end DMCObservationsFiveSix

end Papers.arxiv_2604_17964
