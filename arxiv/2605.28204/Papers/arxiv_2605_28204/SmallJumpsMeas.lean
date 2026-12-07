module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Khamzin, Mikhail Lifshits,
   "Estimates of $mm$-entropy of a stable Lévy process", arXiv:2605.28204v1,
   https://arxiv.org/abs/2605.28204. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28204.SmallJumps

/-!
# Unit-Truncated Process API and Exit-Time Measurability (`Section 4.3`)

This module defines the unit-truncated stable Lévy process
$X_1(t) = \int_0^t \int_{|u| \le 1} u\,N(du, ds)$ (`unitTruncProcess`), establishes its pathwise
restriction invariance on `(0, T]` (`tau_eq_restrict_Ioc_of_lt`), and proves Borel measurability
of the stopped exit times `min (tau (unitTruncProcess · μ) T_hor j) T` and the adapted exit
predicate `validLt` via right-continuity and countable rational sampling.

## Main declarations

- `Papers.arxiv_2605_28204.unitTruncProcess`:
  unit-truncated Lévy process $X_1(t, \omega) = \mathrm{fvPrmProcess}\;0\;\{|u| \le 1\}\;t\;\omega$.
- `Papers.arxiv_2605_28204.abs_pathJump_unitTruncProcess_le`:
  bound $|\Delta X_1(t)| \le 1$ on good time-simple configurations.
- `Papers.arxiv_2605_28204.tau_eq_restrict_Ioc_of_lt`:
  restriction invariance of $\tau_j < T$ to $\omega|_{(0, T] \times \mathbb{R}}$.
- `Papers.arxiv_2605_28204.validLt`, `Papers.arxiv_2605_28204.validLt_iff_tau_lt`,
  `Papers.arxiv_2605_28204.measurable_min_tau`,
  `Papers.arxiv_2605_28204.measurableSet_validLt`:
  adapted characterization and measurability of exit events for `T ≤ T_hor + 1`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped unitInterval ENNReal NNReal

namespace Papers.arxiv_2605_28204

public section

section SmallJumpMeasurability

/-- Unit-truncated Lévy process `X₁(t) = ∫₀ᵗ ∫_{|u| ≤ 1} u N(du, ds)`. -/
noncomputable def unitTruncProcess (t : ℝ) (ω : Measure (ℝ × ℝ)) : ℝ :=
  fvPrmProcess 0 {u : ℝ | |u| ≤ 1} t ω

/-- Definitional unfolding of `unitTruncProcess`. -/
lemma unitTruncProcess_def (t : ℝ) (ω : Measure (ℝ × ℝ)) :
    unitTruncProcess t ω = fvPrmProcess 0 {u : ℝ | |u| ≤ 1} t ω := by rfl

/-- Pointwise evaluation simp lemma for `unitTruncProcess`. -/
@[simp]
lemma unitTruncProcess_apply (t : ℝ) (ω : Measure (ℝ × ℝ)) :
    unitTruncProcess t ω = fvPrmProcess 0 {u : ℝ | |u| ≤ 1} t ω := by rfl

private lemma measurableSet_abs_le_one : MeasurableSet {u : ℝ | |u| ≤ 1} :=
  measurableSet_le continuous_abs.measurable measurable_const

/-- All jumps of `unitTruncProcess · ω` have magnitude at most `1` on good time-simple
configurations. -/
lemma abs_pathJump_unitTruncProcess_le {ω : Measure (ℝ × ℝ)}
    (hω : fvPrmGood ω) (hs : fvPrmTimeSimple ω) (t : ℝ) :
    |pathJump (unitTruncProcess · ω) t| ≤ 1 :=
  abs_pathJump_fvPrmProcess_le zero_le_one measurableSet_abs_le_one Subset.rfl t hω hs

private lemma tendsto_toNNReal_nhdsGE {u : ℕ → ℝ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hlim : Tendsto u atTop (𝓝 t₀)) (hge : ∀ n, t₀ ≤ u n) :
    Tendsto (fun n ↦ Real.toNNReal (u n)) atTop (𝓝[≥] Real.toNNReal t₀) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨continuous_real_toNNReal.continuousAt.tendsto.comp hlim, Eventually.of_forall fun n ↦ ?_⟩
  exact (Real.toNNReal_le_toNNReal_iff (ht₀.trans (hge n))).mpr (hge n)

/-- Right-continuity of `s ↦ |unitTruncProcess s μ - c|` on `[t, ∞)` for `t ≥ 0`. -/
lemma continuousWithinAt_abs_unitTruncProcess_sub (μ : Measure (ℝ × ℝ)) (c : ℝ)
    {t : ℝ} (ht0 : 0 ≤ t) :
    ContinuousWithinAt (fun s ↦ |unitTruncProcess s μ - c|) (Ici t) t := by
  have hrc := continuousWithinAt_Ioi_iff_Ici.mp
    ((isCadlag_fvPrmProcess 0 {u : ℝ | |u| ≤ 1} μ).1 (Real.toNNReal t))
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rcases Metric.tendsto_nhdsWithin_nhds.mp hrc ε hε with ⟨δ, hδ, hmap⟩
  refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
  have hs0 : 0 ≤ s := ht0.trans hs
  have hle_nn : Real.toNNReal t ≤ Real.toNNReal s :=
    (Real.toNNReal_le_toNNReal_iff hs0).mpr hs
  have hdist_nn : dist (Real.toNNReal s) (Real.toNNReal t) < δ := by
    rw [NNReal.dist_eq, Real.coe_toNNReal s hs0, Real.coe_toNNReal t ht0]
    exact hdist
  have h1 := hmap hle_nn hdist_nn
  dsimp only at h1
  rw [Real.coe_toNNReal s hs0, Real.coe_toNNReal t ht0, Real.dist_eq] at h1
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans_lt ?_
  rw [sub_sub_sub_cancel_right]
  exact h1

private lemma unitTruncProcess_eq_restrict_Ioc {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    {ω : Measure (ℝ × ℝ)} (hω : fvPrmGood ω) :
    unitTruncProcess t ω = unitTruncProcess t (ω.restrict (Ioc (0 : ℝ) T ×ˢ Set.univ)) := by
  have hS := measurableSet_abs_le_one
  have h1 := fvPrmProcess_sub_eq_restrict_time 0 hS le_rfl ht0 hω
  rw [fvPrmProcess_zero, sub_zero, zero_mul, zero_add] at h1
  have hω_res : fvPrmGood (ω.restrict (Ioc (0 : ℝ) T ×ˢ Set.univ)) :=
    hω.restrict (Ioc (0 : ℝ) T ×ˢ Set.univ)
  have h2 := fvPrmProcess_sub_eq_restrict_time 0 hS le_rfl ht0 hω_res
  rw [fvPrmProcess_zero, sub_zero, zero_mul, zero_add,
    Measure.restrict_restrict (measurableSet_Ioc.prod MeasurableSet.univ),
    Set.prod_inter_prod, Set.inter_univ,
    Set.inter_eq_self_of_subset_left (Ioc_subset_Ioc_right htT)] at h2
  dsimp only [unitTruncProcess]
  rw [h1, h2]

/-- On `fvPrmGood ω`, any exit time `tau (unitTruncProcess · ω) T_hor j < T` agrees with the
exit time of the restricted measure `ω.restrict (Ioc 0 T ×ˢ Set.univ)`. -/
lemma tau_eq_restrict_Ioc_of_lt (T_hor : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∀ (j : ℕ) {ω : Measure (ℝ × ℝ)}, fvPrmGood ω →
      tau (unitTruncProcess · ω) T_hor j < T →
      tau (unitTruncProcess · ω) T_hor j =
        tau (unitTruncProcess · (ω.restrict (Ioc (0 : ℝ) T ×ˢ Set.univ))) T_hor j
  | 0, ω, _, _ => by simp
  | j + 1, ω, hω, hlt1 => by
    let μ := ω.restrict (Ioc (0 : ℝ) T ×ˢ Set.univ)
    have hω' : fvPrmGood μ := hω.restrict (Ioc (0 : ℝ) T ×ˢ Set.univ)
    have hcad_f := isCadlag_fvPrmProcess 0 {u : ℝ | |u| ≤ 1} ω
    let f := fun t ↦ unitTruncProcess t ω
    let g := fun t ↦ unitTruncProcess t μ
    have hTj : tau f T_hor j < T := (tau_lt_succ (f := f) hcad_f T_hor j).trans hlt1
    have htau_eq : tau f T_hor j = tau g T_hor j := tau_eq_restrict_Ioc_of_lt T_hor hT j hω hTj
    have hf_eq_g : ∀ s, 0 ≤ s → s ≤ T → f s = g s :=
      fun s hs0 hsT ↦ unitTruncProcess_eq_restrict_Ioc hs0 hsT hω
    have hfj_eq : f (tau f T_hor j) = g (tau g T_hor j) := by
      rw [← htau_eq]; exact hf_eq_g _ (tau_nonneg f T_hor j) hTj.le
    let K : ℝ := (roundHalf (f (tau f T_hor j)) : ℝ)
    have hK' : (roundHalf (g (tau g T_hor j)) : ℝ) = K := by dsimp only [K]; rw [hfj_eq]
    by_cases hexT : ∃ s ∈ Icc (tau f T_hor j) T, 1 < |f s - K|
    · obtain ⟨w, ⟨hw1, hwT⟩, hwK⟩ := hexT
      let Sf : Set ℝ := {s ≥ tau f T_hor j | 1 < |f s - K|}
      let Sg : Set ℝ := {s ≥ tau g T_hor j | 1 < |g s - K|}
      have hex1 : ∃ s ≥ tau f T_hor j, 1 < |f s - K| := ⟨w, hw1, hwK⟩
      have hex2 : ∃ s ≥ tau g T_hor j, 1 < |g s - K| :=
        ⟨w, htau_eq ▸ hw1, by rwa [← hf_eq_g w ((tau_nonneg f T_hor j).trans hw1) hwT]⟩
      have hsub_eq : Sf ∩ Iic T = Sg ∩ Iic T := by
        ext s
        simp only [Sf, Sg, mem_inter_iff, mem_ofPred_eq, mem_Iic, ← htau_eq]
        refine ⟨fun ⟨⟨hs1, hsK⟩, hsT⟩ ↦ ?_, fun ⟨⟨hs1, hsK⟩, hsT⟩ ↦ ?_⟩
        · rw [hf_eq_g s ((tau_nonneg f T_hor j).trans hs1) hsT] at hsK; exact ⟨⟨hs1, hsK⟩, hsT⟩
        · rw [← hf_eq_g s ((tau_nonneg f T_hor j).trans hs1) hsT] at hsK; exact ⟨⟨hs1, hsK⟩, hsT⟩
      have hle1 : sInf Sf ≤ T :=
        (csInf_le (s := Sf) ⟨tau f T_hor j, fun _ hs ↦ hs.1⟩ ⟨hw1, hwK⟩).trans hwT
      have hle2 : sInf Sg ≤ T :=
        (csInf_le (s := Sg) ⟨tau g T_hor j, fun _ hs ↦ hs.1⟩
          ⟨htau_eq ▸ hw1, by rwa [← hf_eq_g w ((tau_nonneg f T_hor j).trans hw1) hwT]⟩).trans hwT
      have hinf_eq : sInf Sf = sInf Sg := by
        refine le_antisymm ?_ ?_
        · refine le_csInf hex2 fun s hs ↦ ?_
          by_cases hsT : s ≤ T
          · have hm : s ∈ Sf ∩ Iic T := by rw [hsub_eq]; exact ⟨hs, hsT⟩
            exact csInf_le (s := Sf) ⟨tau f T_hor j, fun _ ht ↦ ht.1⟩ hm.1
          · exact hle1.trans (le_of_not_ge hsT)
        · refine le_csInf hex1 fun s hs ↦ ?_
          by_cases hsT : s ≤ T
          · have hm : s ∈ Sg ∩ Iic T := by rw [← hsub_eq]; exact ⟨hs, hsT⟩
            exact csInf_le (s := Sg) ⟨tau g T_hor j, fun _ ht ↦ ht.1⟩ hm.1
          · exact hle2.trans (le_of_not_ge hsT)
      have hnext1 : tau f T_hor (j + 1) = sInf Sf := by rw [tau_succ]; exact nextExit_eq_sInf hex1
      have hnext2 : tau g T_hor (j + 1) = sInf Sg := by
        rw [tau_succ]
        have hex2' : ∃ s ≥ tau g T_hor j, 1 < |g s - (roundHalf (g (tau g T_hor j)) : ℝ)| := by
          rwa [hK']
        exact (nextExit_eq_sInf (T_hor := T_hor) hex2').trans
          (congrArg sInf (by ext s; simp [Sg, hK']))
      rw [hnext1, hnext2, hinf_eq]
    · push Not at hexT
      have hg_const : ∀ s ≥ T, g s = g T := by
        intro s hsT
        have hsub := fvPrmProcess_sub_eq_restrict_time 0 measurableSet_abs_le_one hT hsT hω'
        rw [zero_mul, zero_add] at hsub
        have hrest_zero : μ.restrict (Ioc T s ×ˢ Set.univ) = 0 := by
          dsimp only [μ]
          rw [Measure.restrict_restrict (measurableSet_Ioc.prod MeasurableSet.univ),
            Set.prod_inter_prod, Ioc_inter_Ioc,
            Ioc_eq_empty_of_le ((min_le_right s T).trans (le_max_left T 0)),
            Set.empty_prod, Measure.restrict_empty]
        have h0_res : fvPrmProcess 0 {u : ℝ | |u| ≤ 1} s
            (μ.restrict (Ioc T s ×ˢ Set.univ)) = 0 := by
          rw [hrest_zero]
          have hgood0 : fvPrmGood (0 : Measure (ℝ × ℝ)) := ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
          simpa using fvPrmProcess_pos (a := 0) measurableSet_abs_le_one (hT.trans hsT) hgood0
        dsimp only [g, unitTruncProcess]; rw [h0_res] at hsub; linarith
      have hno2 : ¬ ∃ s ≥ tau g T_hor j, 1 < |g s - (roundHalf (g (tau g T_hor j)) : ℝ)| := by
        rintro ⟨s, hs1, hs2⟩
        rw [hK'] at hs2
        by_cases hsT : s ≤ T
        · have hsK := hexT s ⟨htau_eq ▸ hs1, hsT⟩
          rw [hf_eq_g s ((tau_nonneg g T_hor j).trans hs1) hsT] at hsK; linarith
        · push Not at hsT
          have hsK := hexT T ⟨hTj.le, le_rfl⟩
          rw [hf_eq_g T hT le_rfl, ← hg_const s hsT.le] at hsK; linarith
      have hno1 : ¬ ∃ s ≥ tau f T_hor j, 1 < |f s - (roundHalf (f (tau f T_hor j)) : ℝ)| := by
        rintro ⟨s, hs1, hs2⟩
        rw [show (roundHalf (f (tau f T_hor j)) : ℝ) = K from rfl] at hs2
        by_cases hsT : s ≤ T
        · exact not_lt_of_ge (hexT s ⟨hs1, hsT⟩) hs2
        · push Not at hsT
          have hex1 : ∃ u ≥ tau f T_hor j, 1 < |f u - K| := ⟨s, hs1, hs2⟩
          have hgeT : T ≤ tau f T_hor (j + 1) := by
            rw [tau_succ, nextExit_eq_sInf hex1]
            refine le_csInf hex1 fun u hu ↦ ?_
            by_contra! huT
            exact not_lt_of_ge (hexT u ⟨hu.1, huT.le⟩) hu.2
          dsimp only [f] at hgeT; linarith
      rw [tau_succ, tau_succ, nextExit_eq_max (T_hor := T_hor) hno1,
        nextExit_eq_max (T_hor := T_hor) hno2, htau_eq]

/-- Observable path predicate on `μ` expressing that exit times `0, …, j` all occur strictly
before `T` via genuine unit-threshold crossings in `[0, T]`. -/
def validLt (T_hor T : ℝ) (μ : Measure (ℝ × ℝ)) : ℕ → Prop
  | 0 => 0 < T
  | m + 1 =>
      validLt T_hor T μ m ∧
      tau (unitTruncProcess · μ) T_hor (m + 1) < T ∧
      ∃ s ∈ Icc (tau (unitTruncProcess · μ) T_hor m) T,
        1 < |unitTruncProcess s μ -
          (roundHalf (unitTruncProcess (tau (unitTruncProcess · μ) T_hor m) μ) : ℝ)|

/-- On `fvPrmGood ω` with `T ≤ T_hor + 1`, `tau (unitTruncProcess · ω) T_hor j < T` holds iff the
restricted measure `ω.restrict (Ioc 0 T ×ˢ Set.univ)` satisfies `validLt T_hor T · j`. -/
lemma validLt_iff_tau_lt (T_hor : ℝ) {T : ℝ} (hT : 0 ≤ T) (hTT : T ≤ T_hor + 1)
    {ω : Measure (ℝ × ℝ)} (hω : fvPrmGood ω) :
    ∀ j : ℕ,
      validLt T_hor T (ω.restrict (Ioc (0 : ℝ) T ×ˢ Set.univ)) j ↔
        tau (unitTruncProcess · ω) T_hor j < T
  | 0 => by simp [validLt]
  | m + 1 => by
    let μ := ω.restrict (Ioc (0 : ℝ) T ×ˢ Set.univ)
    have hcad_f := isCadlag_fvPrmProcess 0 {u : ℝ | |u| ≤ 1} ω
    let f := fun t ↦ unitTruncProcess t ω
    let g := fun t ↦ unitTruncProcess t μ
    have hf_eq_g : ∀ s, 0 ≤ s → s ≤ T → f s = g s :=
      fun s hs0 hsT ↦ unitTruncProcess_eq_restrict_Ioc hs0 hsT hω
    constructor
    · rintro ⟨hm_val, hlt_g1, w, ⟨hw1, hwT⟩, hwK⟩
      have hlt_f0 : tau f T_hor m < T := (validLt_iff_tau_lt T_hor hT hTT hω m).mp hm_val
      have htau_0 : tau f T_hor m = tau g T_hor m :=
        tau_eq_restrict_Ioc_of_lt T_hor hT m hω hlt_f0
      have hfm_eq : f (tau f T_hor m) = g (tau g T_hor m) := by
        rw [htau_0]; exact hf_eq_g _ (tau_nonneg g T_hor m) (htau_0 ▸ hlt_f0.le)
      have hwK_f : 1 < |f w - (roundHalf (f (tau f T_hor m)) : ℝ)| := by
        rw [hfm_eq, hf_eq_g w ((tau_nonneg g T_hor m).trans hw1) hwT]
        exact hwK
      have hex1 : ∃ s ≥ tau f T_hor m, 1 < |f s - (roundHalf (f (tau f T_hor m)) : ℝ)| :=
        ⟨w, htau_0 ▸ hw1, hwK_f⟩
      have hle_T : tau f T_hor (m + 1) ≤ T := by
        rw [tau_succ, nextExit_eq_sInf hex1]
        exact (csInf_le
          (s := {s ≥ tau f T_hor m | 1 < |f s - (roundHalf (f (tau f T_hor m)) : ℝ)|})
          ⟨tau f T_hor m, fun _ hs ↦ hs.1⟩ ⟨htau_0 ▸ hw1, hwK_f⟩).trans hwT
      by_cases heqT : tau f T_hor (m + 1) = T
      · let K : ℝ := (roundHalf (f (tau f T_hor m)) : ℝ)
        have hK' : (roundHalf (g (tau g T_hor m)) : ℝ) = K := by dsimp [K]; rw [hfm_eq]
        let Sf : Set ℝ := {s ≥ tau f T_hor m | 1 < |f s - K|}
        let Sg : Set ℝ := {s ≥ tau g T_hor m | 1 < |g s - K|}
        have hsub_eq : Sf ∩ Iic T = Sg ∩ Iic T := by
          ext s
          simp only [Sf, Sg, mem_inter_iff, mem_ofPred_eq, mem_Iic, ← htau_0]
          refine ⟨fun ⟨⟨hs1, hsK⟩, hsT⟩ ↦ ?_, fun ⟨⟨hs1, hsK⟩, hsT⟩ ↦ ?_⟩
          · rw [hf_eq_g s ((tau_nonneg f T_hor m).trans hs1) hsT] at hsK; exact ⟨⟨hs1, hsK⟩, hsT⟩
          · rw [← hf_eq_g s ((tau_nonneg f T_hor m).trans hs1) hsT] at hsK; exact ⟨⟨hs1, hsK⟩, hsT⟩
        have hwSg : 1 < |g w - K| := by
          change 1 < |g w - (roundHalf (g (tau g T_hor m)) : ℝ)| at hwK
          rwa [hK'] at hwK
        have hle_g : sInf Sg ≤ T :=
          (csInf_le (s := Sg) ⟨tau g T_hor m, fun _ hs ↦ hs.1⟩ ⟨hw1, hwSg⟩).trans hwT
        have hinf_le : sInf Sf ≤ sInf Sg := by
          refine le_csInf ⟨w, hw1, hwSg⟩ fun s hs ↦ ?_
          by_cases hsT : s ≤ T
          · have hm : s ∈ Sf ∩ Iic T := by rw [hsub_eq]; exact ⟨hs, hsT⟩
            exact csInf_le (s := Sf) ⟨tau f T_hor m, fun _ ht ↦ ht.1⟩ hm.1
          · have hf_sInf : sInf Sf = tau f T_hor (m + 1) := by
              rw [tau_succ]
              exact (nextExit_eq_sInf (T_hor := T_hor) hex1).symm
            linarith [le_of_not_ge hsT]
        have hg_ge : T ≤ tau g T_hor (m + 1) := by
          have hex2 : ∃ s ≥ tau g T_hor m, 1 < |g s - (roundHalf (g (tau g T_hor m)) : ℝ)| :=
            ⟨w, hw1, hwK⟩
          rw [tau_succ, nextExit_eq_sInf hex2,
            show {s ≥ tau g T_hor m | 1 < |g s - (roundHalf (g (tau g T_hor m)) : ℝ)|} = Sg by
              ext s; simp [Sg, hK']]
          have hf_sInf : tau f T_hor (m + 1) = sInf Sf := by
            rw [tau_succ]; exact nextExit_eq_sInf hex1
          linarith
        linarith
      · exact lt_of_le_of_ne hle_T heqT
    · intro hlt1
      have hlt0 : tau f T_hor m < T := (tau_lt_succ (f := f) hcad_f T_hor m).trans hlt1
      have htau_0 : tau f T_hor m = tau g T_hor m := tau_eq_restrict_Ioc_of_lt T_hor hT m hω hlt0
      have htau_1 : tau f T_hor (m + 1) = tau g T_hor (m + 1) :=
        tau_eq_restrict_Ioc_of_lt T_hor hT (m + 1) hω hlt1
      refine ⟨(validLt_iff_tau_lt T_hor hT hTT hω m).mpr hlt0, htau_1 ▸ hlt1, ?_⟩
      by_cases hexT : ∃ s ∈ Icc (tau f T_hor m) T,
          1 < |f s - (roundHalf (f (tau f T_hor m)) : ℝ)|
      · obtain ⟨w, ⟨hw1, hwT⟩, hwK⟩ := hexT
        have hfm_eq : f (tau f T_hor m) = g (tau g T_hor m) := by
          rw [← htau_0]; exact hf_eq_g _ (tau_nonneg f T_hor m) hlt0.le
        refine ⟨w, ⟨htau_0 ▸ hw1, hwT⟩, ?_⟩
        change 1 < |g w - (roundHalf (g (tau g T_hor m)) : ℝ)|
        rw [← hfm_eq, ← hf_eq_g w ((tau_nonneg f T_hor m).trans hw1) hwT]
        exact hwK
      · push Not at hexT
        exfalso
        by_cases hex1 : ∃ s ≥ tau f T_hor m, 1 < |f s - (roundHalf (f (tau f T_hor m)) : ℝ)|
        · have hgeT : T ≤ tau f T_hor (m + 1) := by
            rw [tau_succ, nextExit_eq_sInf hex1]
            refine le_csInf hex1 fun s hs ↦ ?_
            by_contra! hsT
            exact not_lt_of_ge (hexT s ⟨hs.1, hsT.le⟩) hs.2
          dsimp only [f] at hgeT; linarith
        · have heq : tau f T_hor (m + 1) = max (tau f T_hor m + 1) (T_hor + 1) := by
            rw [tau_succ, nextExit_eq_max hex1]
          have hge_hor : T_hor + 1 ≤ tau f T_hor (m + 1) := heq ▸ le_max_right _ _
          have hlt1' : tau f T_hor (m + 1) < T := hlt1
          linarith

private lemma measurable_roundHalf_unitTruncProcess_min_tau (T_hor : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (j : ℕ)
    (hTj_meas : Measurable (fun μ : Measure (ℝ × ℝ) ↦ min (tau (unitTruncProcess · μ) T_hor j) T)) :
    Measurable (fun μ : Measure (ℝ × ℝ) ↦
      (roundHalf (unitTruncProcess (min (tau (unitTruncProcess · μ) T_hor j) T) μ) : ℝ)) := by
  let Tj (μ : Measure (ℝ × ℝ)) : ℝ := min (tau (unitTruncProcess · μ) T_hor j) T
  let approxTime (n : ℕ) (x : ℝ) : ℝ :=
    min (((⌊(2 : ℝ) ^ n * x⌋₊ + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n) T
  have h_approx_lim : ∀ μ, Tendsto (fun n ↦ unitTruncProcess (approxTime n (Tj μ)) μ) atTop
      (𝓝 (unitTruncProcess (Tj μ) μ)) := by
    intro μ
    have hTj0 : 0 ≤ Tj μ := le_min (tau_nonneg _ T_hor j) hT
    have hTjT : Tj μ ≤ T := min_le_right _ _
    rcases eq_or_lt_of_le hTjT with hEqT | hLtT
    · have hconst : ∀ n, approxTime n (Tj μ) = T := by
        intro n
        dsimp only [approxTime]
        rw [hEqT, min_eq_right]
        have hfl : (2 : ℝ) ^ n * T < ((⌊(2 : ℝ) ^ n * T⌋₊ + 1 : ℕ) : ℝ) := by
          push_cast; exact Nat.lt_floor_add_one _
        have hmul := mul_lt_mul_of_pos_right hfl (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n)
        have hpow : (2 : ℝ) ^ n * T * (1 / 2 : ℝ) ^ n = T := by
          rw [mul_comm ((2 : ℝ) ^ n) T, mul_assoc, ← mul_pow]; norm_num
        linarith
      simp_rw [hconst, hEqT]
      exact tendsto_const_nhds
    · have hrc := continuousWithinAt_Ioi_iff_Ici.mp
        ((isCadlag_fvPrmProcess 0 {u : ℝ | |u| ≤ 1} μ).1 (Real.toNNReal (Tj μ)))
      have h_approx_ge : ∀ n, Tj μ ≤ approxTime n (Tj μ) := by
        intro n
        refine le_min ?_ hTjT
        have hfl : (2 : ℝ) ^ n * Tj μ ≤ ((⌊(2 : ℝ) ^ n * Tj μ⌋₊ + 1 : ℕ) : ℝ) := by
          push_cast; exact (Nat.lt_floor_add_one _).le
        have hmul := mul_le_mul_of_nonneg_right hfl (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)
        have hpow : (2 : ℝ) ^ n * Tj μ * (1 / 2 : ℝ) ^ n = Tj μ := by
          rw [mul_comm ((2 : ℝ) ^ n) (Tj μ), mul_assoc, ← mul_pow]; norm_num
        linarith
      have h_approx_tend : Tendsto (fun n ↦ approxTime n (Tj μ)) atTop (𝓝 (Tj μ)) := by
        refine tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun n ↦
            lt_of_lt_of_le ha (h_approx_ge n),
          fun b hb ↦ ?_⟩
        have hlim0 : Tendsto (fun n : ℕ ↦ Tj μ + (1 / 2 : ℝ) ^ n) atTop (𝓝 (Tj μ)) := by
          simpa using tendsto_const_nhds.add
            (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
        obtain ⟨N, hN⟩ := (hlim0.eventually (gt_mem_nhds hb)).exists
        filter_upwards [eventually_ge_atTop N] with n hn
        have hle1 : approxTime n (Tj μ) ≤ Tj μ + (1 / 2 : ℝ) ^ n := by
          refine (min_le_left _ _).trans ?_
          have hfl : ((⌊(2 : ℝ) ^ n * Tj μ⌋₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ n * Tj μ :=
            Nat.floor_le (by positivity)
          push_cast
          have hmul := mul_le_mul_of_nonneg_right (add_le_add_right hfl 1)
            (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)
          have hpow : ((2 : ℝ) ^ n * Tj μ + 1) * (1 / 2 : ℝ) ^ n =
              Tj μ + (1 / 2 : ℝ) ^ n := by
            rw [add_mul, one_mul, mul_comm ((2 : ℝ) ^ n) (Tj μ), mul_assoc, ← mul_pow]
            norm_num
          linarith
        have hpow_anti : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
        linarith
      have hcomp := hrc.tendsto.comp (tendsto_toNNReal_nhdsGE hTj0 h_approx_tend h_approx_ge)
      rw [Real.coe_toNNReal _ hTj0] at hcomp
      refine hcomp.congr' ?_
      filter_upwards with n
      have hnn : 0 ≤ approxTime n (Tj μ) := hTj0.trans (h_approx_ge n)
      change fvPrmProcess 0 {u : ℝ | |u| ≤ 1} (Real.toNNReal (approxTime n (Tj μ)) : ℝ) μ =
        unitTruncProcess (approxTime n (Tj μ)) μ
      rw [Real.coe_toNNReal _ hnn]; rfl
  have h_approx_meas : ∀ n, Measurable (fun μ ↦ unitTruncProcess (approxTime n (Tj μ)) μ) := by
    intro n
    let N_max : ℕ := ⌊(2 : ℝ) ^ n * T⌋₊ + 1
    let pt (k : ℕ) : ℝ := min (((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n) T
    have hsum_eq : (fun μ ↦ unitTruncProcess (approxTime n (Tj μ)) μ) =
        fun μ ↦ ∑ k ∈ Finset.range (N_max + 1),
          if ⌊(2 : ℝ) ^ n * Tj μ⌋₊ = k then unitTruncProcess (pt k) μ else 0 := by
      ext μ
      have hTj0 : 0 ≤ Tj μ := le_min (tau_nonneg _ T_hor j) hT
      have hTjT : Tj μ ≤ T := min_le_right _ _
      have hfl_lt : ⌊(2 : ℝ) ^ n * Tj μ⌋₊ < N_max + 1 := by
        have h1 : ⌊(2 : ℝ) ^ n * Tj μ⌋₊ ≤ ⌊(2 : ℝ) ^ n * T⌋₊ :=
          Nat.floor_mono (mul_le_mul_of_nonneg_left hTjT (by positivity))
        dsimp only [N_max]; omega
      rw [Finset.sum_eq_single ⌊(2 : ℝ) ^ n * Tj μ⌋₊
        (fun k _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)
        (fun hnot ↦ absurd (Finset.mem_range.mpr hfl_lt) hnot)]
      simp [approxTime, pt]
    rw [hsum_eq]
    refine Finset.measurable_sum _ fun k _ ↦ Measurable.ite ?_
      (measurable_fvPrmProcess 0 {u : ℝ | |u| ≤ 1} (pt k)) measurable_const
    have hfl_eq : {μ | ⌊(2 : ℝ) ^ n * Tj μ⌋₊ = k} =
        {μ | (k : ℝ) ≤ (2 : ℝ) ^ n * Tj μ} ∩ {μ | (2 : ℝ) ^ n * Tj μ < (k : ℝ) + 1} := by
      ext μ
      have hnn : 0 ≤ (2 : ℝ) ^ n * Tj μ := by
        have : 0 ≤ Tj μ := le_min (tau_nonneg _ T_hor j) hT
        positivity
      simp only [mem_ofPred_eq, mem_inter_iff, Nat.floor_eq_iff hnn]
    change MeasurableSet {μ | ⌊(2 : ℝ) ^ n * Tj μ⌋₊ = k}
    rw [hfl_eq]
    exact (measurableSet_le measurable_const (measurable_const.mul hTj_meas)).inter
      (measurableSet_lt (measurable_const.mul hTj_meas) measurable_const)
  have hX_Tj_meas : Measurable (fun μ ↦ unitTruncProcess (Tj μ) μ) :=
    measurable_of_tendsto_metrizable' atTop h_approx_meas (tendsto_pi_nhds.mpr h_approx_lim)
  have hK_int : Measurable (fun μ ↦ roundHalf (unitTruncProcess (Tj μ) μ)) := by
    refine measurable_to_countable' fun z ↦ ?_
    have hpre_eq : (fun μ ↦ roundHalf (unitTruncProcess (Tj μ) μ)) ⁻¹' {z} =
        {μ | (z : ℝ) - 1 / 2 ≤ unitTruncProcess (Tj μ) μ} ∩
          {μ | unitTruncProcess (Tj μ) μ < (z : ℝ) + 1 / 2} := by
      ext μ
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, roundHalf_def]
      set x := unitTruncProcess (Tj μ) μ
      have hfl1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
      have hfl2 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
      split_ifs with hlt
      · constructor
        · intro hz
          have hz' : (⌊x⌋ : ℝ) = (z : ℝ) := congrArg Int.cast hz
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩
          have hle_z : z ≤ ⌊x⌋ := by
            have hlt1 : (z - 1 : ℤ) < ⌊x⌋ := by
              have : ((z - 1 : ℤ) : ℝ) < (⌊x⌋ : ℝ) := by push_cast; linarith
              exact Int.cast_lt.mp this
            omega
          have hlt_z : ⌊x⌋ < z + 1 := by
            have : (⌊x⌋ : ℝ) < (z + 1 : ℤ) := by push_cast; linarith
            exact Int.cast_lt.mp this
          omega
      · push Not at hlt
        constructor
        · intro hz
          have hz' : (⌊x⌋ : ℝ) + 1 = (z : ℝ) := by exact_mod_cast hz
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩
          have hle_z : z - 1 ≤ ⌊x⌋ := by
            have hlt1 : (z - 2 : ℤ) < ⌊x⌋ := by
              have : ((z - 2 : ℤ) : ℝ) < (⌊x⌋ : ℝ) := by push_cast; linarith
              exact Int.cast_lt.mp this
            omega
          have hlt_z : ⌊x⌋ < z := by
            have : (⌊x⌋ : ℝ) < (z : ℝ) := by linarith
            exact Int.cast_lt.mp this
          omega
    rw [hpre_eq]
    exact (measurableSet_le measurable_const hX_Tj_meas).inter
      (measurableSet_lt hX_Tj_meas measurable_const)
  exact measurable_from_top.comp hK_int

/-- Measurability of `μ ↦ min (tau (unitTruncProcess · μ) T_hor j) T` on `Measure (ℝ × ℝ)`. -/
lemma measurable_min_tau (T_hor : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∀ j : ℕ, Measurable (fun μ : Measure (ℝ × ℝ) ↦ min (tau (unitTruncProcess · μ) T_hor j) T)
  | 0 => by
    have : (fun μ : Measure (ℝ × ℝ) ↦ min (tau (unitTruncProcess · μ) T_hor 0) T) =
        fun _ ↦ min 0 T := by
      ext μ; simp
    rw [this]
    exact measurable_const
  | j + 1 => by
    let Tj (μ : Measure (ℝ × ℝ)) : ℝ := min (tau (unitTruncProcess · μ) T_hor j) T
    have hTj_meas : Measurable Tj := measurable_min_tau T_hor hT j
    have hK_meas := measurable_roundHalf_unitTruncProcess_min_tau T_hor hT j hTj_meas
    refine measurable_of_Iio fun r ↦ ?_
    change MeasurableSet
      {μ : Measure (ℝ × ℝ) | min (tau (unitTruncProcess · μ) T_hor (j + 1)) T < r}
    by_cases hrT : T < r
    · have huniv : {μ | min (tau (unitTruncProcess · μ) T_hor (j + 1)) T < r} = Set.univ := by
        ext μ; simp [(min_le_right _ _).trans_lt hrT]
      rw [huniv]; exact MeasurableSet.univ
    · push Not at hrT
      let E_rat_lt : Set (Measure (ℝ × ℝ)) :=
        ⋃ q : ℚ, {μ | Tj μ ≤ (q : ℝ) ∧ (q : ℝ) < r ∧
          1 < |unitTruncProcess (q : ℝ) μ - (roundHalf (unitTruncProcess (Tj μ) μ) : ℝ)|}
      let E_no_exit : Set (Measure (ℝ × ℝ)) :=
        ⋂ q : ℚ, {μ | (q : ℝ) < Tj μ ∨
          |unitTruncProcess (q : ℝ) μ - (roundHalf (unitTruncProcess (Tj μ) μ) : ℝ)| ≤ 1}
      have hset_eq : {μ : Measure (ℝ × ℝ) | min (tau (unitTruncProcess · μ) T_hor (j + 1)) T < r} =
          E_rat_lt ∪ ({μ | max (Tj μ + 1) (T_hor + 1) < r} ∩ E_no_exit) := by
        ext μ
        simp only [mem_ofPred_eq, mem_union, mem_inter_iff, E_rat_lt, E_no_exit, mem_iUnion,
          mem_iInter]
        have hcad := isCadlag_fvPrmProcess 0 {u : ℝ | |u| ≤ 1} μ
        have hno_iff : (∀ q : ℚ, (q : ℝ) < Tj μ ∨
              |unitTruncProcess (q : ℝ) μ - (roundHalf (unitTruncProcess (Tj μ) μ) : ℝ)| ≤ 1) ↔
            ¬ ∃ t ≥ Tj μ,
              1 < |unitTruncProcess t μ - (roundHalf (unitTruncProcess (Tj μ) μ) : ℝ)| := by
          constructor
          · rintro hq ⟨t, ht1, ht2⟩
            have ht0 : 0 ≤ t := (le_min (tau_nonneg _ T_hor j) hT).trans ht1
            have hcont := continuousWithinAt_abs_unitTruncProcess_sub μ
              (roundHalf (unitTruncProcess (Tj μ) μ) : ℝ) ht0
            rcases Metric.continuousWithinAt_iff.mp hcont
              ((|unitTruncProcess t μ - (roundHalf (unitTruncProcess (Tj μ) μ) : ℝ)| - 1) / 2)
              (by linarith) with ⟨δ, hδ, hclose⟩
            obtain ⟨q, hqt, _⟩ := exists_rat_btwn (show t < t + δ by linarith)
            have hcl := hclose hqt.le
              (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
            rw [Real.dist_eq, abs_lt] at hcl
            rcases hq q with hq_lt | hq_le <;> linarith
          · intro hno q
            by_cases hq : (q : ℝ) < Tj μ
            · exact Or.inl hq
            · exact Or.inr (le_of_not_gt fun hgt ↦ hno ⟨q, not_lt.mp hq, hgt⟩)
        constructor
        · intro hmin
          have hlt_r : tau (unitTruncProcess · μ) T_hor (j + 1) < r := by
            by_contra! hge
            exact not_lt_of_ge (le_min hge hrT) hmin
          have hTj_eq : Tj μ = tau (unitTruncProcess · μ) T_hor j :=
            min_eq_left ((tau_lt_succ hcad T_hor j).le.trans (hlt_r.le.trans hrT))
          by_cases hex : ∃ t ≥ tau (unitTruncProcess · μ) T_hor j,
              1 < |unitTruncProcess t μ -
                (roundHalf (unitTruncProcess (tau (unitTruncProcess · μ) T_hor j) μ) : ℝ)|
          · refine Or.inl ?_
            have hS_ne : {t ≥ tau (unitTruncProcess · μ) T_hor j |
                1 < |unitTruncProcess t μ -
                  (roundHalf (unitTruncProcess (tau (unitTruncProcess · μ) T_hor j) μ) :
                    ℝ)|}.Nonempty := by
              rcases hex with ⟨w, hw1, hw2⟩; exact ⟨w, hw1, hw2⟩
            have hinf_lt : sInf {t ≥ tau (unitTruncProcess · μ) T_hor j |
                1 < |unitTruncProcess t μ -
                  (roundHalf (unitTruncProcess (tau (unitTruncProcess · μ) T_hor j) μ) : ℝ)|} <
                r := by
              rw [tau_succ, nextExit_eq_sInf hex] at hlt_r
              exact hlt_r
            obtain ⟨t, htS, htr⟩ := exists_lt_of_csInf_lt hS_ne hinf_lt
            have ht0 : 0 ≤ t := (tau_nonneg _ T_hor j).trans htS.1
            have hcont := continuousWithinAt_abs_unitTruncProcess_sub μ
              (roundHalf (unitTruncProcess (tau (unitTruncProcess · μ) T_hor j) μ) : ℝ) ht0
            rcases Metric.continuousWithinAt_iff.mp hcont
              ((|unitTruncProcess t μ -
                (roundHalf (unitTruncProcess (tau (unitTruncProcess · μ) T_hor j) μ) : ℝ)| - 1) /
                2)
              (by linarith [htS.2]) with ⟨δ, hδ, hclose⟩
            obtain ⟨q, hqt, hqmin⟩ := exists_rat_btwn (lt_min htr (show t < t + δ by linarith))
            have hcl := hclose hqt.le (by
              rw [Real.dist_eq, abs_of_nonneg (by linarith)]
              linarith [(lt_min_iff.mp hqmin).2])
            rw [Real.dist_eq, abs_lt] at hcl
            refine ⟨q, hTj_eq ▸ htS.1.trans hqt.le, (lt_min_iff.mp hqmin).1, ?_⟩
            rw [hTj_eq]; linarith [htS.2]
          · refine Or.inr ⟨?_, hno_iff.mpr (by rwa [hTj_eq])⟩
            rw [tau_succ, nextExit_eq_max hex, ← hTj_eq] at hlt_r
            exact hlt_r
        · rintro (⟨q, hq1, hq2, hq3⟩ | ⟨hmax, hno_q⟩)
          · have hTj_lt_T : Tj μ < T := hq1.trans_lt (hq2.trans_le hrT)
            have hTj_eq : Tj μ = tau (unitTruncProcess · μ) T_hor j := by
              dsimp only [Tj] at hTj_lt_T ⊢
              by_cases hge : T ≤ tau (unitTruncProcess · μ) T_hor j
              · rw [min_eq_right hge] at hTj_lt_T; linarith
              · exact min_eq_left (le_of_not_ge hge)
            rw [hTj_eq] at hq1 hq3
            let S_q : Set ℝ := {t ≥ tau (unitTruncProcess · μ) T_hor j |
              1 < |unitTruncProcess t μ -
                (roundHalf (unitTruncProcess (tau (unitTruncProcess · μ) T_hor j) μ) : ℝ)|}
            have hex : ∃ t ≥ tau (unitTruncProcess · μ) T_hor j,
                1 < |unitTruncProcess t μ -
                  (roundHalf (unitTruncProcess (tau (unitTruncProcess · μ) T_hor j) μ) : ℝ)| :=
              ⟨q, hq1, hq3⟩
            have htau1_lt : tau (unitTruncProcess · μ) T_hor (j + 1) < r := by
              rw [tau_succ, nextExit_eq_sInf hex]
              exact (csInf_le (s := S_q) ⟨tau (unitTruncProcess · μ) T_hor j, fun _ hs ↦ hs.1⟩
                ⟨hq1, hq3⟩).trans_lt hq2
            exact (min_le_left _ _).trans_lt htau1_lt
          · have hTj_lt_T : Tj μ < T := by
              have : Tj μ + 1 < r := (le_max_left _ _).trans_lt hmax
              linarith
            have hTj_eq : Tj μ = tau (unitTruncProcess · μ) T_hor j := by
              dsimp only [Tj] at hTj_lt_T ⊢
              by_cases hge : T ≤ tau (unitTruncProcess · μ) T_hor j
              · rw [min_eq_right hge] at hTj_lt_T; linarith
              · exact min_eq_left (le_of_not_ge hge)
            have hno := hno_iff.mp hno_q
            rw [hTj_eq] at hno hmax
            have htau1_eq : tau (unitTruncProcess · μ) T_hor (j + 1) =
                max (tau (unitTruncProcess · μ) T_hor j + 1) (T_hor + 1) := by
              rw [tau_succ]
              exact nextExit_eq_max hno
            rw [htau1_eq]
            exact (min_le_left _ _).trans_lt hmax
      rw [hset_eq]
      refine MeasurableSet.union ?_ ?_
      · refine MeasurableSet.iUnion fun q ↦ ?_
        rw [Set.ofPred_and]
        refine (measurableSet_le hTj_meas measurable_const).inter ?_
        by_cases hqr : (q : ℝ) < r
        · simp only [hqr, true_and]
          exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
            ((measurable_fvPrmProcess 0 {u : ℝ | |u| ≤ 1} (q : ℝ)).sub hK_meas))
        · have hempty : {μ | (q : ℝ) < r ∧
              1 < |unitTruncProcess (q : ℝ) μ - (roundHalf (unitTruncProcess (Tj μ) μ) : ℝ)|} =
              ∅ := by
            ext μ; simp [hqr]
          rw [hempty]; exact MeasurableSet.empty
      · refine (measurableSet_lt ((hTj_meas.add measurable_const).max measurable_const)
            measurable_const).inter ?_
        refine MeasurableSet.iInter fun q ↦ ?_
        exact (measurableSet_lt measurable_const hTj_meas).union
          (measurableSet_le (continuous_abs.measurable.comp
            ((measurable_fvPrmProcess 0 {u : ℝ | |u| ≤ 1} (q : ℝ)).sub hK_meas))
            measurable_const)

private lemma validLt_imp_tau_lt (T_hor T : ℝ) (μ : Measure (ℝ × ℝ)) :
    ∀ j : ℕ, validLt T_hor T μ j → tau (unitTruncProcess · μ) T_hor j < T
  | 0, h => by simpa [validLt] using h
  | _ + 1, h => h.2.1

/-- Measurability of `{μ : Measure (ℝ × ℝ) | validLt T_hor T μ j}` for `0 ≤ T`. -/
lemma measurableSet_validLt (T_hor : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∀ j : ℕ, MeasurableSet {μ : Measure (ℝ × ℝ) | validLt T_hor T μ j}
  | 0 => by
    change MeasurableSet {μ : Measure (ℝ × ℝ) | 0 < T}
    by_cases h0T : 0 < T
    · have : {μ : Measure (ℝ × ℝ) | 0 < T} = Set.univ := by ext μ; simp [h0T]
      rw [this]; exact MeasurableSet.univ
    · have : {μ : Measure (ℝ × ℝ) | 0 < T} = ∅ := by ext μ; simp [h0T]
      rw [this]; exact MeasurableSet.empty
  | m + 1 => by
    let Tm (μ : Measure (ℝ × ℝ)) : ℝ := min (tau (unitTruncProcess · μ) T_hor m) T
    have hTm_meas : Measurable Tm := measurable_min_tau T_hor hT m
    have hK_meas := measurable_roundHalf_unitTruncProcess_min_tau T_hor hT m hTm_meas
    let K' (μ : Measure (ℝ × ℝ)) : ℝ := (roundHalf (unitTruncProcess (Tm μ) μ) : ℝ)
    let E_end : Set (Measure (ℝ × ℝ)) :=
      {μ | Tm μ ≤ T ∧ 1 < |unitTruncProcess T μ - K' μ|}
    let E_rat : Set (Measure (ℝ × ℝ)) :=
      ⋃ q : ℚ, {μ | Tm μ ≤ (q : ℝ) ∧ (q : ℝ) ≤ T ∧ 1 < |unitTruncProcess (q : ℝ) μ - K' μ|}
    have hset_eq : {μ : Measure (ℝ × ℝ) | validLt T_hor T μ (m + 1)} =
        {μ | validLt T_hor T μ m} ∩
          {μ | min (tau (unitTruncProcess · μ) T_hor (m + 1)) T < T} ∩
          (E_end ∪ E_rat) := by
      ext μ
      simp only [mem_ofPred_eq, mem_inter_iff, mem_union, validLt, E_end, E_rat, mem_iUnion]
      constructor
      · rintro ⟨hm, hlt1, s, ⟨hs1, hsT⟩, hsK⟩
        have hlt0 : tau (unitTruncProcess · μ) T_hor m < T := validLt_imp_tau_lt T_hor T μ m hm
        have hTm_eq : Tm μ = tau (unitTruncProcess · μ) T_hor m := min_eq_left hlt0.le
        have hK_eq : K' μ = (roundHalf (unitTruncProcess (tau (unitTruncProcess · μ) T_hor m) μ) :
            ℝ) := by dsimp only [K']; rw [hTm_eq]
        refine ⟨⟨hm, (min_le_left _ _).trans_lt hlt1⟩, ?_⟩
        rcases eq_or_lt_of_le hsT with rfl | hs_lt
        · exact Or.inl ⟨hTm_eq ▸ hs1, by rwa [hK_eq]⟩
        · have hs0 : 0 ≤ s := (tau_nonneg _ T_hor m).trans hs1
          have hcont := continuousWithinAt_abs_unitTruncProcess_sub μ (K' μ) hs0
          rcases Metric.continuousWithinAt_iff.mp hcont
            ((|unitTruncProcess s μ - K' μ| - 1) / 2)
            (by rw [hK_eq]; linarith) with ⟨δ, hδ, hclose⟩
          obtain ⟨q, hsq, hqmin⟩ := exists_rat_btwn (lt_min hs_lt (show s < s + δ by linarith))
          have hcl := hclose hsq.le (by
            rw [Real.dist_eq, abs_of_nonneg (by linarith)]
            linarith [(lt_min_iff.mp hqmin).2])
          rw [Real.dist_eq, abs_lt] at hcl
          refine Or.inr ⟨q, hTm_eq ▸ hs1.trans hsq.le, (lt_min_iff.mp hqmin).1.le, ?_⟩
          rw [← hK_eq] at hsK
          linarith
      · rintro ⟨⟨hm, hmin_lt⟩, hex⟩
        have hlt1 : tau (unitTruncProcess · μ) T_hor (m + 1) < T := by
          by_contra! hge
          rw [min_eq_right hge] at hmin_lt
          exact lt_irrefl T hmin_lt
        have hlt0 : tau (unitTruncProcess · μ) T_hor m < T := validLt_imp_tau_lt T_hor T μ m hm
        have hTm_eq : Tm μ = tau (unitTruncProcess · μ) T_hor m := min_eq_left hlt0.le
        have hK_eq : K' μ = (roundHalf (unitTruncProcess (tau (unitTruncProcess · μ) T_hor m) μ) :
            ℝ) := by dsimp only [K']; rw [hTm_eq]
        refine ⟨hm, hlt1, ?_⟩
        rcases hex with ⟨h1, h2⟩ | ⟨q, hq1, hqT, hqK⟩
        · exact ⟨T, ⟨hTm_eq ▸ h1, le_rfl⟩, by rwa [← hK_eq]⟩
        · exact ⟨q, ⟨hTm_eq ▸ hq1, hqT⟩, by rwa [← hK_eq]⟩
    rw [hset_eq]
    refine ((measurableSet_validLt T_hor hT m).inter
      (measurableSet_lt (measurable_min_tau T_hor hT (m + 1)) measurable_const)).inter ?_
    refine MeasurableSet.union ?_ ?_
    · exact (measurableSet_le hTm_meas measurable_const).inter
        (measurableSet_lt measurable_const (continuous_abs.measurable.comp
          ((measurable_fvPrmProcess 0 {u : ℝ | |u| ≤ 1} T).sub hK_meas)))
    · refine MeasurableSet.iUnion fun q ↦ ?_
      rw [Set.ofPred_and]
      refine (measurableSet_le hTm_meas measurable_const).inter ?_
      by_cases hqT : (q : ℝ) ≤ T
      · simp only [hqT, true_and]
        exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
          ((measurable_fvPrmProcess 0 {u : ℝ | |u| ≤ 1} (q : ℝ)).sub hK_meas))
      · have hempty : {μ | (q : ℝ) ≤ T ∧ 1 < |unitTruncProcess (q : ℝ) μ - K' μ|} = ∅ := by
          ext μ; simp [hqT]
        rw [hempty]; exact MeasurableSet.empty

end SmallJumpMeasurability

end

end Papers.arxiv_2605_28204
