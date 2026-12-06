module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39637.LogEquidistKR
public import Papers.arxiv_2610_39637.LogEquidistWeyl

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Drift-Phase Counterexample to Question 3.24 (`thm_324`)

This module formalizes the drift-phase counterexample
`A = {n ∈ ℕ_{≥ 1} : {f(log₂ n)} ∈ [0, 1 / 2 - η)}` (`0 < η < 1 / 2`, `f(x) = x / 2 + √x`) and
completes the unconditional proof of `thm_324` and the negative resolution of Question 3.24 from
Subsection 9.3 (`sections/integers_A2.tex`,
lines 706–765) of Shisheng Li and Yong Su, *Solutions to several problems on infinite sumset
configurations* (`arXiv:2610.39637v1`), under standard Lean axioms:

* **Interval decomposition (`driftFractSet`, `driftFractPiece`,
  `driftFractPiece_endpoint_count_le`)**: for `0 < c < 1`,
  `{x ≥ 0 : {driftPhase x} ∈ [0, c)} = ⋃_{m ≥ 0} [driftPhaseInv m, driftPhaseInv (m + c))` is a
  union of pairwise disjoint intervals with at most `2 (L + 1)` left endpoints in `[0, L]`.
* **Logarithmic density and linear-phase equidistribution (`hasHarmonicLogDensity_driftSet`,
  `isLogEquidistributed_driftSet`)**: combining `lem_logsum_of_family`,
  `inter_interval_endpoint_count_le`, `linearFractPiece_endpoint_count_le`, and the two-dimensional
  Weyl box-volume limits `tendsto_volume_driftFractSet` and `tendsto_volume_driftLinearBoxSet`
  yields `HasHarmonicLogDensity (driftSet η) (1 / 2 - η)` and
  `IsLogEquidistributed (driftSet η) (1 / 2 - η)`.
* **Avoidance of all integer shifts `B + B + t` (`driftSet_not_contains_sumset_int`, `thm_324`,
  `question_3_24_negative`)**: because `driftPhase (log₂ (2b + t)) - driftPhase (log₂ (b + b' + t))`
  tends to `1 / 2` as `b → ∞`, `driftSet η` contains no `B + B + t` for any `t ∈ ℤ` and any
  infinite `B ⊆ ℕ_{≥ 1}`.

## Main declarations

* `Papers.arxiv_2610_39637.driftSet`: the set `{n ∈ ℕ_{≥ 1} : {f(log₂ n)} ∈ [0, 1 / 2 - η)}`.
* `Papers.arxiv_2610_39637.isLogEquidistributed_driftSet`: logarithmic density `1 / 2 - η` and
  linear-phase logarithmic equidistribution of `driftSet η`.
* `Papers.arxiv_2610_39637.driftSet_not_contains_sumset_int`: avoidance of `B + B + t` for all
  `t ∈ ℤ` and infinite `B ⊆ ℕ`.
* `Papers.arxiv_2610_39637.thm_324`: main theorem of Subsection 9.3.
* `Papers.arxiv_2610_39637.question_3_24_negative`: negative resolution of Question 3.24 via
  `thm_324`.

## Source correspondence

* `sections/integers_A2.tex` (`\label{IA:thm:324}`, lines 706–765):
  `driftSet`, `thm_324`, `question_3_24_negative`.

## Formalization Notes

None.
-/

public section

open Asymptotics Filter Finset Function MeasureTheory Set
open scoped Pointwise Topology

namespace Papers.arxiv_2610_39637

/-! ### 1. Drift-Phase Set and Real Interval Decomposition -/

/-- The drift-phase set `A = {n ∈ ℕ_{≥ 1} : {driftPhase (log₂ n)} ∈ [0, 1 / 2 - η)}`
from `thm_324`. -/
noncomputable def driftSet (η : ℝ) : Set ℕ :=
  {n ∈ posNatSet | Int.fract (driftPhase (Real.logb 2 (n : ℝ))) ∈ Set.Ico 0 (1 / 2 - η)}

theorem driftSet_def (η : ℝ) :
    driftSet η =
      {n ∈ posNatSet | Int.fract (driftPhase (Real.logb 2 (n : ℝ))) ∈ Set.Ico 0 (1 / 2 - η)} := by
  rfl

/-- `driftSet η` consists of positive integers. -/
theorem driftSet_subset_posNatSet (η : ℝ) : driftSet η ⊆ posNatSet :=
  fun _ hn ↦ hn.1

/-- Real sublevel set `F = {x ≥ 0 : {driftPhase x} ∈ [0, c)}`. -/
noncomputable def driftFractSet (c : ℝ) : Set ℝ :=
  {x : ℝ | 0 ≤ x ∧ Int.fract (driftPhase x) ∈ Set.Ico 0 c}

theorem driftFractSet_def (c : ℝ) :
    driftFractSet c = {x : ℝ | 0 ≤ x ∧ Int.fract (driftPhase x) ∈ Set.Ico 0 c} := by
  rfl

/-- The `m`-th component `[driftPhaseInv m, driftPhaseInv (m + c))` of `driftFractSet c`. -/
noncomputable def driftFractPiece (c : ℝ) (m : ℕ) : Set ℝ :=
  Set.Ico (driftPhaseInv (m : ℝ)) (driftPhaseInv ((m : ℝ) + c))

theorem driftFractPiece_def (c : ℝ) (m : ℕ) :
    driftFractPiece c m = Set.Ico (driftPhaseInv (m : ℝ)) (driftPhaseInv ((m : ℝ) + c)) := by
  rfl

/-- Disjoint-interval decomposition and linear left-endpoint bound for `driftFractSet c`. -/
theorem driftFractPiece_endpoint_count_le {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    driftFractSet c = ⋃ m : ℕ, driftFractPiece c m ∧
      (∀ m, driftFractPiece c m ⊆ Set.Ici 0) ∧
      (∀ m, (driftFractPiece c m).OrdConnected) ∧
      Pairwise (Disjoint on driftFractPiece c) ∧
      ∀ L : ℝ, 0 ≤ L →
        {m : ℕ | (driftFractPiece c m).Nonempty ∧ sInf (driftFractPiece c m) ≤ L}.Finite ∧
          ({m : ℕ | (driftFractPiece c m).Nonempty ∧ sInf (driftFractPiece c m) ≤ L}.ncard : ℝ) ≤
            2 * (L + 1) := by
  refine ⟨?_, ?_, fun _ ↦ Set.ordConnected_Ico, ?_, ?_⟩
  · ext x
    simp only [driftFractSet_def, Set.mem_ofPred, Set.mem_iUnion, driftFractPiece_def, Set.mem_Ico]
    constructor
    · rintro ⟨hx0, hfr0, hfrc⟩
      have hfx0 : 0 ≤ driftPhase x := driftPhase_nonneg hx0
      set m : ℕ := ⌊driftPhase x⌋₊
      have hm_fl : (m : ℤ) = ⌊driftPhase x⌋ :=
        (Int.floor_eq_iff.mpr ⟨Nat.floor_le hfx0, Nat.lt_floor_add_one (driftPhase x)⟩).symm
      have hsum := Int.floor_add_fract (driftPhase x)
      rw [← hm_fl, Int.cast_natCast] at hsum
      refine ⟨m, ?_, ?_⟩
      · exact (le_driftPhase_iff hx0 (Nat.cast_nonneg m)).mp (by linarith)
      · exact (driftPhase_lt_iff hx0 (by positivity)).mp (by linarith)
    · rintro ⟨m, hx_lo, hx_hi⟩
      have hx0 : 0 ≤ x := (driftPhaseInv_nonneg (m : ℝ)).trans hx_lo
      have hfx_lo : (m : ℝ) ≤ driftPhase x :=
        (le_driftPhase_iff hx0 (Nat.cast_nonneg m)).mpr hx_lo
      have hfx_hi : driftPhase x < (m : ℝ) + c :=
        (driftPhase_lt_iff hx0 (by positivity)).mpr hx_hi
      have hfl : ⌊driftPhase x⌋ = (m : ℤ) := by
        rw [Int.floor_eq_iff, Int.cast_natCast]
        exact ⟨hfx_lo, by linarith⟩
      refine ⟨hx0, Int.fract_nonneg _, ?_⟩
      rw [Int.fract, hfl, Int.cast_natCast]
      linarith
  · intro m x hx
    exact (driftPhaseInv_nonneg (m : ℝ)).trans hx.1
  · intro m₁ m₂ hne
    wlog hlt : m₁ < m₂ generalizing m₁ m₂
    · exact (this hne.symm (Nat.lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    rw [Function.onFun, Set.disjoint_iff]
    rintro x ⟨hx₁, hx₂⟩
    have hm12 : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hlt
    have hinv_lt : driftPhaseInv ((m₁ : ℝ) + c) < driftPhaseInv (m₂ : ℝ) :=
      strictMonoOn_driftPhaseInv (Set.mem_Ici.mpr (by positivity)) (Nat.cast_nonneg m₂)
        (by linarith)
    linarith [hx₁.2, hx₂.1]
  · intro L hL
    set M : ℕ := ⌊2 * L + 1⌋₊
    have hsub : {m : ℕ | (driftFractPiece c m).Nonempty ∧ sInf (driftFractPiece c m) ≤ L} ⊆
        ↑(Finset.Icc 0 M) := by
      rintro m ⟨_, hsL⟩
      rw [Finset.mem_coe, Finset.mem_Icc]
      refine ⟨Nat.zero_le m, ?_⟩
      have hlt_inv : driftPhaseInv (m : ℝ) < driftPhaseInv ((m : ℝ) + c) :=
        strictMonoOn_driftPhaseInv (Nat.cast_nonneg m) (Set.mem_Ici.mpr (by positivity))
          (by linarith)
      have hs_eq : sInf (driftFractPiece c m) = driftPhaseInv (m : ℝ) := by
        rw [driftFractPiece_def]
        exact csInf_Ico hlt_inv
      rw [hs_eq] at hsL
      have hm_le_f : (m : ℝ) ≤ driftPhase L :=
        (le_driftPhase_iff hL (Nat.cast_nonneg m)).mpr hsL
      have hsqrt_le : Real.sqrt L ≤ L + 1 := by
        have hsq : L ≤ (L + 1) ^ 2 := by nlinarith
        calc Real.sqrt L ≤ Real.sqrt ((L + 1) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = L + 1 := Real.sqrt_sq (by linarith)
      have hm_le_2L : (m : ℝ) ≤ 2 * L + 1 := by
        rw [driftPhase_def] at hm_le_f
        linarith
      exact Nat.le_floor hm_le_2L
    have hfin := (Finset.Icc 0 M).finite_toSet.subset hsub
    refine ⟨hfin, ?_⟩
    have hncard_le :
        {m : ℕ | (driftFractPiece c m).Nonempty ∧ sInf (driftFractPiece c m) ≤ L}.ncard ≤
          (Finset.Icc 0 M).card := by
      have h := Set.ncard_le_ncard hsub (Finset.Icc 0 M).finite_toSet
      rwa [Set.ncard_coe_finset] at h
    have hcard : (Finset.Icc 0 M).card = M + 1 := by simp
    have hM_le : (M : ℝ) ≤ 2 * L + 1 := Nat.floor_le (by positivity)
    have hcast :
        ({m : ℕ | (driftFractPiece c m).Nonempty ∧ sInf (driftFractPiece c m) ≤ L}.ncard : ℝ) ≤
          (M : ℝ) + 1 := by
      rw [hcard] at hncard_le
      exact_mod_cast hncard_le
    linarith

/-! ### 2. Logarithmic Density and Linear-Phase Equidistribution of `driftSet η` -/

private theorem tendsto_div_log_of_isBigO_one {g : ℕ → ℝ} (hg : g =O[atTop] (1 : ℕ → ℝ)) :
    Tendsto (fun N : ℕ ↦ g N / Real.log (N : ℝ)) atTop (𝓝 0) := by
  rw [isBigO_iff] at hg
  obtain ⟨C, hC⟩ := hg
  have hC0 : 0 ≤ |C| := abs_nonneg C
  refine squeeze_zero_norm' ?_
    (show Tendsto (fun N : ℕ ↦ |C| / Real.log (N : ℝ)) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [hC, eventually_ge_atTop 2] with N hCN hN2
  simp only [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs] at hCN ⊢
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
  rw [abs_div, abs_of_pos hlog_pos]
  exact div_le_div_of_nonneg_right (hCN.trans (le_abs_self C)) hlog_pos.le

private theorem tendsto_harmonicRatio_of_logsum_and_vol {A : Set ℕ} {F : Set ℝ} {d : ℝ}
    (hAF : A = {n ∈ posNatSet | Real.logb 2 (n : ℝ) ∈ F})
    (hbigO : (fun N : ℕ ↦
        harmonicPrefixSum {n ∈ posNatSet | Real.logb 2 (n : ℝ) ∈ F} N -
          Real.log 2 * volume.real (F ∩ Set.Icc 0 (Real.logb 2 (N : ℝ))))
      =O[atTop] (1 : ℕ → ℝ))
    (hvol : Tendsto (fun L : ℝ ↦ (1 / L) * volume.real (F ∩ Set.Icc 0 L)) atTop (𝓝 d)) :
    HasHarmonicLogDensity A d := by
  rw [hasHarmonicLogDensity_iff, hAF]
  have herr := tendsto_div_log_of_isBigO_one hbigO
  have hL_atTop : Tendsto (fun N : ℕ ↦ Real.logb 2 (N : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  have hmain := hvol.comp hL_atTop
  have hsum := herr.add hmain
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN2
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN2
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hlogN_ne : Real.log (N : ℝ) ≠ 0 := (Real.log_pos hN_gt1).ne'
  have hlogb_eq : Real.log 2 * Real.logb 2 (N : ℝ) = Real.log (N : ℝ) := by
    rw [Real.logb, mul_div_cancel₀ _ hlog2_ne]
  have hlogb_ne : Real.logb 2 (N : ℝ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hlogb_eq
    exact hlogN_ne hlogb_eq.symm
  dsimp only [Function.comp_def]
  rw [← hlogb_eq]
  field_simp [hlog2_ne, hlogb_ne]
  ring

/-- `driftSet η` has exact logarithmic density `1 / 2 - η` for `0 < η < 1 / 2`. -/
theorem hasHarmonicLogDensity_driftSet {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    HasHarmonicLogDensity (driftSet η) (1 / 2 - η) := by
  set c : ℝ := 1 / 2 - η
  have hc0 : 0 < c := by dsimp [c]; linarith
  have hc1 : c < 1 := by dsimp [c]; linarith
  obtain ⟨hF_eq, hF0, hFord, hFdisj, hFcount⟩ := driftFractPiece_endpoint_count_le hc0 hc1
  have hbigO := (lem_logsum_of_family hF_eq hF0 hFord hFdisj hFcount le_rfl 0).1
  have hAF : driftSet η = {n ∈ posNatSet | Real.logb 2 (n : ℝ) ∈ driftFractSet c} := by
    ext n
    simp only [driftSet_def, driftFractSet_def, Set.mem_ofPred, c]
    refine and_congr_right fun hn ↦ ?_
    have hl0 : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr hn)
    exact ⟨fun h ↦ ⟨hl0, h⟩, fun h ↦ h.2⟩
  exact tendsto_harmonicRatio_of_logsum_and_vol hAF hbigO
    (tendsto_volume_driftFractSet hc0.le hc1.le)

/-- `driftSet η` satisfies `IsLogEquidistributed` with logarithmic density `1 / 2 - η` for
`0 < η < 1 / 2`. -/
theorem isLogEquidistributed_driftSet {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    IsLogEquidistributed (driftSet η) (1 / 2 - η) := by
  rw [isLogEquidistributed_iff]
  refine ⟨hasHarmonicLogDensity_driftSet hη0 hη1, fun θ hθ a b ha hab hb ↦ ?_⟩
  set c : ℝ := 1 / 2 - η
  have hc0 : 0 < c := by dsimp [c]; linarith
  have hc1 : c < 1 := by dsimp [c]; linarith
  set θ' : ℝ := θ * Real.log 2
  have hθ' : 0 < θ' := mul_pos hθ (Real.log_pos one_lt_two)
  obtain ⟨hF_eq, hF0, hFord, hFdisj, hFcount⟩ := driftFractPiece_endpoint_count_le hc0 hc1
  obtain ⟨hL_eq, hL0, hLord, hLdisj, hLcount⟩ := linearFractPiece_endpoint_count_le hθ' ha hab hb
  let F' : Set ℝ := driftFractSet c ∩ linearFractSet θ' a b
  let I : ℕ × ℤ → Set ℝ := fun p ↦ driftFractPiece c p.1 ∩ linearFractPiece θ' a b p.2
  have hF'_union : F' = ⋃ p : ℕ × ℤ, I p := by
    ext x
    simp only [F', hF_eq, hL_eq, Set.mem_inter_iff, Set.mem_iUnion, I, Prod.exists]
    exact ⟨fun ⟨⟨m, hm⟩, ⟨k, hk⟩⟩ ↦ ⟨m, k, hm, hk⟩, fun ⟨m, k, hm, hk⟩ ↦ ⟨⟨m, hm⟩, ⟨k, hk⟩⟩⟩
  have hI_disj : Pairwise (Disjoint on I) := by
    rintro ⟨m₁, k₁⟩ ⟨m₂, k₂⟩ hne
    rw [Function.onFun]
    by_cases hm : m₁ = m₂
    · subst hm
      have hk : k₁ ≠ k₂ := fun h ↦ hne (Prod.ext rfl h)
      exact (hLdisj hk).mono Set.inter_subset_right Set.inter_subset_right
    · exact (hFdisj hm).mono Set.inter_subset_left Set.inter_subset_left
  have hI_count : ∀ L : ℝ, 0 ≤ L →
      {p : ℕ × ℤ | (I p).Nonempty ∧ sInf (I p) ≤ L}.Finite ∧
        ({p : ℕ × ℤ | (I p).Nonempty ∧ sInf (I p) ≤ L}.ncard : ℝ) ≤
          (2 * 2 + 2 * (θ' + 1)) * (L + 1) :=
    fun L hL ↦ inter_interval_endpoint_count_le hF0 hFord hFdisj hFcount hL0 hLord hLdisj hLcount hL
  have hbigO := (lem_logsum_of_family hF'_union (fun p ↦ Set.inter_subset_left.trans (hF0 p.1))
    (fun p ↦ (hFord p.1).inter (hLord p.2)) hI_disj hI_count le_rfl 0).1
  have hAF' : {n ∈ driftSet η | Int.fract (θ * Real.log (n : ℝ)) ∈ Set.Ioo a b} =
      {n ∈ posNatSet | Real.logb 2 (n : ℝ) ∈ F'} := by
    ext n
    simp only [driftSet_def, F', driftFractSet_def, linearFractSet_def,
      Set.mem_inter_iff, Set.mem_ofPred, c]
    have hmul : θ' * Real.logb 2 (n : ℝ) = θ * Real.log (n : ℝ) := by
      dsimp [θ']
      rw [Real.logb, mul_assoc, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']
    rw [hmul]
    constructor
    · rintro ⟨⟨hn1, hfr1⟩, hfr2⟩
      have hl0 : 0 ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr hn1)
      exact ⟨hn1, ⟨hl0, hfr1⟩, ⟨hl0, hfr2⟩⟩
    · rintro ⟨hn1, ⟨_, hfr1⟩, ⟨_, hfr2⟩⟩
      exact ⟨⟨hn1, hfr1⟩, hfr2⟩
  have hF'_box : F' =
      {x : ℝ | 0 ≤ x ∧ Int.fract (driftPhase x) ∈ Set.Ico 0 c ∧
        Int.fract (θ' * x) ∈ Set.Ioo a b} := by
    ext x
    simp only [F', driftFractSet_def, linearFractSet_def, Set.mem_inter_iff, Set.mem_ofPred]
    tauto
  have hvol := hF'_box ▸ tendsto_volume_driftLinearBoxSet hθ' hc0.le hc1.le ha hab.le hb
  exact tendsto_harmonicRatio_of_logsum_and_vol hAF' hbigO hvol

/-! ### 3. Avoidance of Shifted Sumsets `B + B + t` (`t ∈ ℤ`) and Resolution of Question 3.24 -/

private theorem tendsto_ratio_double (c d : ℝ) :
    Tendsto (fun b : ℕ ↦ (2 * (b : ℝ) + c) / (2 * ((b : ℝ) + d))) atTop (𝓝 1) := by
  have h0 : Tendsto (fun b : ℕ ↦ 1 / (b : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have h1 : Tendsto (fun b : ℕ ↦ (1 + c / 2 * (1 / (b : ℝ))) / (1 + d * (1 / (b : ℝ))))
      atTop (𝓝 ((1 + c / 2 * 0) / (1 + d * 0))) :=
    (tendsto_const_nhds.add (h0.const_mul _)).div
      (tendsto_const_nhds.add (h0.const_mul _)) (by norm_num)
  simp only [mul_zero, add_zero, div_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp [hb']

/-- As `b → ∞`, `driftPhase (log₂ (2b + t)) - driftPhase (log₂ (b + b' + t)) → 1 / 2`. -/
theorem tendsto_driftPhase_logb_diff (b' : ℕ) (t : ℤ) :
    Tendsto
      (fun b : ℕ ↦
        driftPhase (Real.logb 2 (2 * (b : ℝ) + (t : ℝ))) -
          driftPhase (Real.logb 2 ((b : ℝ) + (b' : ℝ) + (t : ℝ))))
      atTop (𝓝 (1 / 2)) := by
  set X₁ : ℕ → ℝ := fun b ↦ Real.logb 2 ((b : ℝ) + (b' : ℝ) + (t : ℝ))
  set X₂ : ℕ → ℝ := fun b ↦ Real.logb 2 (2 * (b : ℝ) + (t : ℝ))
  have hpos : ∀ᶠ b : ℕ in atTop,
      0 < (b : ℝ) + (b' : ℝ) + (t : ℝ) ∧ 0 < 2 * (b : ℝ) + (t : ℝ) := by
    filter_upwards [eventually_gt_atTop t.natAbs] with b hb
    have hbt : (t.natAbs : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have htn : -(t : ℝ) ≤ (t.natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact neg_le_abs _
    have hb'0 : (0 : ℝ) ≤ (b' : ℝ) := Nat.cast_nonneg b'
    constructor <;> linarith
  have hd : Tendsto (fun b ↦ X₂ b - X₁ b) atTop (𝓝 1) := by
    have hl : Tendsto
        (fun b : ℕ ↦
          1 + Real.logb 2 ((2 * (b : ℝ) + (t : ℝ)) / (2 * ((b : ℝ) + ((b' : ℝ) + (t : ℝ))))))
        atTop (𝓝 (1 + Real.logb 2 1)) :=
      tendsto_const_nhds.add
        ((Real.continuousAt_logb (by norm_num)).tendsto.comp
          (tendsto_ratio_double (t : ℝ) ((b' : ℝ) + (t : ℝ))))
    rw [Real.logb_one, add_zero] at hl
    refine hl.congr' ?_
    filter_upwards [hpos] with b ⟨h1, h2⟩
    dsimp [X₁, X₂]
    rw [Real.logb_div h2.ne' (by linarith : 2 * ((b : ℝ) + ((b' : ℝ) + (t : ℝ))) ≠ 0),
      Real.logb_mul two_ne_zero (by linarith), Real.logb_self_eq_one one_lt_two]
    ring_nf
  have hX₁ : Tendsto X₁ atTop atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp
      (tendsto_atTop_add_const_right _ _
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  have hs : Tendsto (fun b ↦ Real.sqrt (X₂ b) - Real.sqrt (X₁ b)) atTop (𝓝 0) := by
    have hq : Tendsto (fun b ↦ |X₂ b - X₁ b| / Real.sqrt (X₁ b)) atTop (𝓝 0) :=
      hd.abs.div_atTop (Real.tendsto_sqrt_atTop.comp hX₁)
    refine squeeze_zero_norm' ?_ hq
    filter_upwards [hX₁.eventually_gt_atTop 0,
      hd.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with b hb1 hb2
    have h2 : 0 < X₂ b := by linarith
    have hs1 : 0 < Real.sqrt (X₁ b) := Real.sqrt_pos.mpr hb1
    have hs2 : 0 < Real.sqrt (X₂ b) := Real.sqrt_pos.mpr h2
    have heq : Real.sqrt (X₂ b) - Real.sqrt (X₁ b) =
        (X₂ b - X₁ b) / (Real.sqrt (X₂ b) + Real.sqrt (X₁ b)) := by
      field_simp [(by positivity : Real.sqrt (X₂ b) + Real.sqrt (X₁ b) ≠ 0)]
      linear_combination Real.sq_sqrt h2.le - Real.sq_sqrt hb1.le
    have hsum_pos : 0 < Real.sqrt (X₂ b) + Real.sqrt (X₁ b) := add_pos hs2 hs1
    rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos hsum_pos]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hs1 (by linarith)
  have htot := (hd.div_const 2).add hs
  rw [add_zero] at htot
  refine htot.congr fun b ↦ ?_
  dsimp [X₁, X₂]
  rw [driftPhase_def, driftPhase_def]
  ring

/-- For `0 < η < 1 / 2`, `driftSet η` contains no shifted sumset `B + B + t` with `t ∈ ℤ` and
`B ⊆ ℕ` infinite. -/
theorem driftSet_not_contains_sumset_int {η : ℝ} (hη0 : 0 < η) (_hη1 : η < 1 / 2) (t : ℤ)
    {B : Set ℕ} (hB : B.Infinite) :
    ¬ ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∃ m ∈ driftSet η, (m : ℤ) = (b₁ : ℤ) + (b₂ : ℤ) + t := by
  intro hS
  obtain ⟨b', hb'⟩ := hB.nonempty
  have hev := (tendsto_driftPhase_logb_diff b' t).eventually
    (Metric.ball_mem_nhds (1 / 2 : ℝ) (by positivity : 0 < η / 2))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  obtain ⟨b, hb, hbN⟩ := hB.exists_gt N₀
  have hΔ := hN₀ b hbN.le
  rw [Real.dist_eq] at hΔ
  obtain ⟨m₁, ⟨_, hm₁⟩, e₁⟩ := hS b hb b' hb'
  obtain ⟨m₂, ⟨_, hm₂⟩, e₂⟩ := hS b hb b hb
  have e₁' : (m₁ : ℝ) = (b : ℝ) + (b' : ℝ) + (t : ℝ) := by exact_mod_cast e₁
  have e₂' : (m₂ : ℝ) = 2 * (b : ℝ) + (t : ℝ) := by
    have hcast : ((m₂ : ℤ) : ℝ) = (((b : ℤ) + (b : ℤ) + t : ℤ) : ℝ) := by rw [e₂]
    push_cast at hcast
    linarith
  rw [e₁'] at hm₁
  rw [e₂'] at hm₂
  set y₁ := driftPhase (Real.logb 2 ((b : ℝ) + (b' : ℝ) + (t : ℝ)))
  set y₂ := driftPhase (Real.logb 2 (2 * (b : ℝ) + (t : ℝ)))
  set u := Int.fract y₁
  rw [Set.mem_Ico] at hm₁ hm₂
  have hw : Int.fract y₂ = u + 1 / 2 + (y₂ - y₁ - 1 / 2) := by
    rw [Int.fract_eq_iff]
    refine ⟨?_, ?_, ⌊y₁⌋, ?_⟩
    · have := abs_lt.mp hΔ
      linarith [hm₁.1]
    · have := abs_lt.mp hΔ
      linarith [hm₁.2]
    · have := Int.floor_add_fract y₁
      dsimp [u] at *
      linarith
  rw [hw] at hm₂
  have := abs_lt.mp hΔ
  linarith [hm₁.1, hm₂.2]

/-- **Main theorem of Subsection 9.3 (`thm_324`)**: for `0 < η < 1 / 2`,
`driftSet η ⊆ ℕ_{≥ 1}` has exact logarithmic density `1 / 2 - η`
(`upperHarmonicLogDensity = 1 / 2 - η` and `lowerHarmonicLogDensity = 1 / 2 - η`), satisfies
linear-phase logarithmic equidistribution (`IsLogEquidistributed`), and contains no shifted
sumset `B + B + t` for any `t ∈ ℤ` and any infinite `B ⊆ ℕ_{≥ 1}` (stated in both elementwise and
set-inclusion forms). -/
theorem thm_324 {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    HasHarmonicLogDensity (driftSet η) (1 / 2 - η) ∧
      upperHarmonicLogDensity (driftSet η) = 1 / 2 - η ∧
      lowerHarmonicLogDensity (driftSet η) = 1 / 2 - η ∧
      IsLogEquidistributed (driftSet η) (1 / 2 - η) ∧
      (∀ B : Set ℕ, B ⊆ posNatSet → B.Infinite → ∀ t : ℤ,
        ¬ ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∃ m ∈ driftSet η, (m : ℤ) = (b₁ : ℤ) + (b₂ : ℤ) + t) ∧
      ∀ B : Set ℕ, B ⊆ posNatSet → B.Infinite → ∀ t : ℤ,
        ¬ ((((↑) : ℕ → ℤ) '' sumset B B) + ({t} : Set ℤ) ⊆ ((↑) : ℕ → ℤ) '' driftSet η) := by
  have hd := hasHarmonicLogDensity_driftSet hη0 hη1
  have hlu := (hasHarmonicLogDensity_iff_upper_lower _ _).mp hd
  refine ⟨hd, hlu.1, hlu.2, isLogEquidistributed_driftSet hη0 hη1,
    fun _ _ hB t ↦ driftSet_not_contains_sumset_int hη0 hη1 t hB,
    fun B _ hB t hsub ↦ driftSet_not_contains_sumset_int hη0 hη1 t hB fun b₁ hb₁ b₂ hb₂ ↦ ?_⟩
  have hmem : ((b₁ + b₂ : ℕ) : ℤ) + t ∈ (((↑) : ℕ → ℤ) '' sumset B B) + ({t} : Set ℤ) :=
    Set.add_mem_add ⟨b₁ + b₂, ⟨b₁, hb₁, b₂, hb₂, rfl⟩, rfl⟩ (Set.mem_singleton t)
  obtain ⟨m, hm, hm_eq⟩ := hsub hmem
  exact ⟨m, hm, by push_cast at hm_eq; linarith⟩

/-- Negative resolution of Question 3.24 via `thm_324` (taking `η = 1 / 4`, density `1 / 4 > 0`). -/
theorem question_3_24_negative : ¬ Question324 := by
  intro hQ
  rw [question324_def] at hQ
  have h324 := thm_324 (η := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨B, hBpos, hBinf, t, hsub⟩ := hQ (driftSet (1 / 4)) (driftSet_subset_posNatSet _)
    (1 / 2 - 1 / 4) (by norm_num) h324.2.2.2.1
  exact h324.2.2.2.2.1 B hBpos hBinf (t : ℤ) fun b₁ hb₁ b₂ hb₂ ↦
    ⟨b₁ + b₂ + t, hsub b₁ hb₁ b₂ hb₂, by push_cast; ring⟩

end Papers.arxiv_2610_39637
