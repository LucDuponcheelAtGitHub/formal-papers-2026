module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Dépernet, Engel Lefaucheux,
   "Execution-Time Opacity in (Controllable) Timed Automata is Hard", arXiv:2610.15478,
   https://arxiv.org/abs/2610.15478, DOI: https://doi.org/10.4204/EPTCS.454.7. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15478.Regions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Delay Decomposition on Alur–Dill Regions

This module proves backward completeness of `timeSucc` (`exists_timeSucc_iter_of_delay`) and the
integer-boundary transition lemmas (`timeSucc_of_isInt`, `timeSucc_isInt_of_tick`,
`timeSucc_not_isInt_of_not_tick`) building on `Regions.lean`.
-/

open scoped NNReal BigOperators

public section

namespace Papers.arxiv_2610_15478

/-- Termination measure for decomposing any delay `d` into `timeSucc` steps. -/
private noncomputable def delayMeasure (K : ℕ) {C : ℕ} (μ : Fin C → ℝ≥0) (t d : ℝ≥0) : ℕ :=
  2 * (∑ i : Fin (C + 1), Nat.floor (fracVal K μ t i + d)) +
    if (regionOf K μ t).hasActiveZero then 1 else 0

private lemma sum_floor_add_le_and_lt {C : ℕ} (f g : Fin (C + 1) → ℕ)
    (hle : ∀ i, f i ≤ g i) (hlt : ∃ i, f i < g i) :
    ∑ i : Fin (C + 1), f i < ∑ i : Fin (C + 1), g i := by
  obtain ⟨i₀, hi₀⟩ := hlt
  exact Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩

private lemma hasActiveZero_shift_of_small_pos (K : ℕ) {C : ℕ} (μ : Fin C → ℝ≥0) (t ε : ℝ≥0)
    (hε0 : 0 < ε) (hε1 : maxFracVal K μ t + ε < 1) :
    (regionOf K (shiftVal μ ε) (t + ε)).hasActiveZero = false := by
  rw [Bool.eq_false_iff]; intro h1
  obtain ⟨i, hi_le, hi_f0⟩ := (regionOf_hasActiveZero_iff K _ _).mp h1
  by_cases hi : i.val < C
  · let c : Fin C := ⟨i.val, hi⟩
    have hsd_le : shiftVal μ ε c ≤ (K : ℝ≥0) := hi_le hi
    have hμ_le : μ c ≤ (K : ℝ≥0) := le_self_add.trans hsd_le
    have hfc_lt : nnFract (μ c) + ε < 1 := by
      have hle_m := fracVal_le_maxFracVal K μ t i
      simp only [fracVal_def, hi, c, hμ_le, ↓reduceDIte, ↓reduceIte] at hle_m
      exact lt_of_le_of_lt (add_le_add_left hle_m ε) hε1
    simp only [fracVal_def, hi, c, hsd_le, ↓reduceDIte, ↓reduceIte] at hi_f0
    dsimp only [shiftVal_def] at hi_f0
    rw [(floor_and_nnFract_add_of_lt_one hfc_lt).2] at hi_f0
    exact (add_pos_of_nonneg_of_pos zero_le hε0).ne' hi_f0
  · have ht_lt : nnFract t + ε < 1 :=
      lt_of_le_of_lt (add_le_add_left (nnFract_le_maxFracVal K μ t) ε) hε1
    simp only [fracVal_def, hi, ↓reduceDIte, (floor_and_nnFract_add_of_lt_one ht_lt).2] at hi_f0
    exact (add_pos_of_nonneg_of_pos zero_le hε0).ne' hi_f0

/-- **Backward completeness of `timeSucc`**: any concrete delay `d ≥ 0` from `(μ, t)` keeping
constraint `I` (with bounds `≤ K`) satisfied along `[0, d]` decomposes into `m` iterations of
`timeSucc`, all satisfying `I`, with `⌊t + d⌋ - ⌊t⌋` equal to the number of `tick` steps. -/
theorem exists_timeSucc_iter_of_delay (K : ℕ) {C : ℕ} (I : ClockConstraint (Fin C))
    (hI : ∀ a ∈ I, a.bound ≤ K) (μ : Fin C → ℝ≥0) (t d : ℝ≥0)
    (hinv : ∀ d' ≤ d, satisfies (shiftVal μ d') I) :
    ∃ m : ℕ,
      (timeSucc^[m]) (regionOf K μ t) = regionOf K (shiftVal μ d) (t + d) ∧
      (∀ j ≤ m, regionConstraintSat K ((timeSucc^[j]) (regionOf K μ t)) I = true) ∧
      Nat.floor (t + d) = Nat.floor t +
        ∑ j : Fin m, if tick ((timeSucc^[j.val]) (regionOf K μ t)) then 1 else 0 := by
  have hmain : ∀ N : ℕ, ∀ (μ : Fin C → ℝ≥0) (t d : ℝ≥0),
      delayMeasure K μ t d ≤ N →
      (∀ d' ≤ d, satisfies (shiftVal μ d') I) →
      ∃ m : ℕ,
        (timeSucc^[m]) (regionOf K μ t) = regionOf K (shiftVal μ d) (t + d) ∧
        (∀ j ≤ m, regionConstraintSat K ((timeSucc^[j]) (regionOf K μ t)) I = true) ∧
        Nat.floor (t + d) = Nat.floor t +
          ∑ j : Fin m, if tick ((timeSucc^[j.val]) (regionOf K μ t)) then 1 else 0 := by
    intro N; induction N with
    | zero =>
      intro μ t d hmeas hinv
      have hnz : (regionOf K μ t).hasActiveZero = false := by
        cases h : (regionOf K μ t).hasActiveZero
        · rfl
        · exfalso; simp [delayMeasure, h] at hmeas
      have hsum0 : ∑ i : Fin (C + 1), Nat.floor (fracVal K μ t i + d) = 0 := by
        simp only [delayMeasure, hnz, Bool.false_eq_true, ↓reduceIte, add_zero] at hmeas; omega
      have hall0 : ∀ i : Fin (C + 1), fracVal K μ t i + d < 1 := by
        intro i
        have hfl0 : Nat.floor (fracVal K μ t i + d) = 0 := by
          have := Finset.single_le_sum (f := fun j : Fin (C + 1) ↦ Nat.floor (fracVal K μ t j + d))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          omega
        exact (Nat.floor_eq_zero).mp hfl0
      have hd1 : maxFracVal K μ t + d < 1 := by
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          (fracVal K μ t)
        rw [maxFracVal_def, hi]; exact hall0 i
      obtain ⟨hreg, hfl⟩ := regionOf_shift_same_of_noZero K μ t hnz hd1
      refine ⟨0, by simpa using hreg.symm, fun j hj ↦ ?_, by simp [hfl]⟩
      have : j = 0 := by omega
      subst this
      exact (regionConstraintSat_iff K μ t I hI).mpr (by simpa [shiftVal_zero] using hinv 0 zero_le)
    | succ N ih =>
      intro μ t d hmeas hinv
      have hsat0 : regionConstraintSat K (regionOf K μ t) I = true :=
        (regionConstraintSat_iff K μ t I hI).mpr (by simpa [shiftVal_zero] using hinv 0 zero_le)
      rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ d) with hd0 | hd_pos
      · rw [← hd0]
        refine ⟨0, by simp [shiftVal_zero], fun j hj ↦ ?_, by simp⟩
        have : j = 0 := by omega
        subst this; exact hsat0
      · have hmax_lt : maxFracVal K μ t < 1 := maxFracVal_lt_one K μ t
        have hgap_pos : 0 < 1 - maxFracVal K μ t := tsub_pos_of_lt hmax_lt
        cases hz : (regionOf K μ t).hasActiveZero with
        | true =>
          by_cases hd_small : maxFracVal K μ t + d < 1
          · obtain ⟨hreg, hfl⟩ := regionOf_shift_of_hasActiveZero K μ t hz hd_pos hd_small
            have hnt : tick (regionOf K μ t) = false := by simp [tick_def, hz]
            refine ⟨1, by simpa using hreg.symm, fun j hj ↦ ?_, by simp [hnt, hfl]⟩
            interval_cases j
            · exact hsat0
            · simpa [← hreg] using
                (regionConstraintSat_iff K (shiftVal μ d) (t + d) I hI).mpr (hinv d le_rfl)
          · push Not at hd_small
            let ε : ℝ≥0 := (1 - maxFracVal K μ t) / 2
            have hε0 : 0 < ε := half_pos hgap_pos
            have hε_lt_gap : ε < 1 - maxFracVal K μ t := half_lt_self hgap_pos
            have hε1 : maxFracVal K μ t + ε < 1 := by
              have := add_lt_add_right hε_lt_gap (maxFracVal K μ t)
              rwa [add_tsub_cancel_of_le hmax_lt.le] at this
            have hε_le_d : ε ≤ d := hε_lt_gap.le.trans (tsub_le_iff_left.mpr hd_small)
            obtain ⟨hreg1, hfl1⟩ := regionOf_shift_of_hasActiveZero K μ t hz hε0 hε1
            have hnz1 := hasActiveZero_shift_of_small_pos K μ t ε hε0 hε1
            have hsum_le : ∑ i : Fin (C + 1),
                  Nat.floor (fracVal K (shiftVal μ ε) (t + ε) i + (d - ε)) ≤
                ∑ i : Fin (C + 1), Nat.floor (fracVal K μ t i + d) := by
              apply Finset.sum_le_sum; intro i _; apply Nat.floor_mono
              by_cases hi : i.val < C
              · let c : Fin C := ⟨i.val, hi⟩
                by_cases hsd : shiftVal μ ε c ≤ (K : ℝ≥0)
                · have hμ_le : μ c ≤ (K : ℝ≥0) := le_self_add.trans hsd
                  have hfc_lt : nnFract (μ c) + ε < 1 := by
                    have hle_m := fracVal_le_maxFracVal K μ t i
                    simp only [fracVal_def, hi, c, hμ_le, ↓reduceDIte, ↓reduceIte] at hle_m
                    exact lt_of_le_of_lt (add_le_add_left hle_m ε) hε1
                  simp only [fracVal_def, hi, c, hsd, hμ_le, ↓reduceDIte, ↓reduceIte]
                  dsimp only [shiftVal_def]
                  rw [(floor_and_nnFract_add_of_lt_one hfc_lt).2, add_assoc,
                    add_tsub_cancel_of_le hε_le_d]
                · simp only [fracVal_def, hi, c, hsd, ↓reduceDIte, ↓reduceIte, zero_add]
                  exact tsub_le_self.trans le_add_self
              · have ht_lt : nnFract t + ε < 1 :=
                  lt_of_le_of_lt (add_le_add_left (nnFract_le_maxFracVal K μ t) ε) hε1
                simp only [fracVal_def, hi, ↓reduceDIte, (floor_and_nnFract_add_of_lt_one ht_lt).2]
                rw [add_assoc, add_tsub_cancel_of_le hε_le_d]
            have hmeas1 : delayMeasure K (shiftVal μ ε) (t + ε) (d - ε) ≤ N := by
              simp only [delayMeasure, hnz1, Bool.false_eq_true, ↓reduceIte, add_zero]
              simp only [delayMeasure, hz, ↓reduceIte] at hmeas; omega
            have hinv1 : ∀ d' ≤ d - ε, satisfies (shiftVal (shiftVal μ ε) d') I := by
              intro d' hd'; rw [shiftVal_add]
              exact hinv (ε + d')
                (by rw [← add_tsub_cancel_of_le hε_le_d]; exact add_le_add_right hd' ε)
            obtain ⟨m', hm'_eq, hm'_inv, hm'_fl⟩ := ih (shiftVal μ ε) (t + ε) (d - ε) hmeas1 hinv1
            have hnt : tick (regionOf K μ t) = false := by simp [tick_def, hz]
            refine ⟨m' + 1, ?_, ?_, ?_⟩
            · rw [Function.iterate_succ_apply, ← hreg1, hm'_eq, shiftVal_add,
                add_assoc, add_tsub_cancel_of_le hε_le_d]
            · intro j hj
              cases j with
              | zero => exact hsat0
              | succ j' => rw [Function.iterate_succ_apply, ← hreg1]; exact hm'_inv j' (by omega)
            · rw [show t + d = (t + ε) + (d - ε) by rw [add_assoc, add_tsub_cancel_of_le hε_le_d],
                hm'_fl, hfl1, Fin.sum_univ_succ]
              simp only [Fin.val_zero, Function.iterate_zero_apply, hnt, Bool.false_eq_true,
                ↓reduceIte, zero_add, Fin.val_succ, Function.iterate_succ_apply, ← hreg1]
        | false =>
          by_cases hd_small : maxFracVal K μ t + d < 1
          · obtain ⟨hreg, hfl⟩ := regionOf_shift_same_of_noZero K μ t hz hd_small
            refine ⟨0, by simpa using hreg.symm, fun j hj ↦ ?_, by simp [hfl]⟩
            have : j = 0 := by omega
            subst this; exact hsat0
          · push Not at hd_small
            let δ : ℝ≥0 := 1 - maxFracVal K μ t
            have hδ_le_d : δ ≤ d := tsub_le_iff_left.mpr hd_small
            obtain ⟨hreg1, hfl1⟩ := regionOf_shift_hit_of_noZero K μ t hz
            have hreg1' : regionOf K (shiftVal μ δ) (t + δ) = timeSucc (regionOf K μ t) := hreg1
            have hmax_add : maxFracVal K μ t + δ = 1 := add_tsub_cancel_of_le hmax_lt.le
            have hle_i : ∀ i : Fin (C + 1),
                Nat.floor (fracVal K (shiftVal μ δ) (t + δ) i + (d - δ)) ≤
                Nat.floor (fracVal K μ t i + d) := by
              intro i; by_cases hi : i.val < C
              · let c : Fin C := ⟨i.val, hi⟩
                by_cases hsd : shiftVal μ δ c ≤ (K : ℝ≥0)
                · have hμ_le : μ c ≤ (K : ℝ≥0) := le_self_add.trans hsd
                  have hfv_c : fracVal K μ t i = nnFract (μ c) := by simp [fracVal_def, hi, c,
                    hμ_le]
                  have hle_m : nnFract (μ c) ≤ maxFracVal K μ t :=
                    hfv_c ▸ fracVal_le_maxFracVal K μ t i
                  simp only [fracVal_def, hi, c, hsd, hμ_le, ↓reduceDIte, ↓reduceIte]
                  dsimp only [shiftVal_def]
                  rcases eq_or_lt_of_le hle_m with hm | hm
                  · rw [(floor_and_nnFract_add_of_eq_one (by rw [hm, hmax_add])).2, zero_add]
                    exact Nat.floor_mono (tsub_le_self.trans le_add_self)
                  · rw [(floor_and_nnFract_add_of_lt_one
                      (by rw [← hmax_add]; exact add_lt_add_left hm δ)).2, add_assoc,
                      add_tsub_cancel_of_le hδ_le_d]
                · simp only [fracVal_def, hi, c, hsd, ↓reduceDIte, ↓reduceIte, zero_add]
                  exact Nat.floor_mono (tsub_le_self.trans le_add_self)
              · have hle_m : nnFract t ≤ maxFracVal K μ t := nnFract_le_maxFracVal K μ t
                rcases eq_or_lt_of_le hle_m with hm | hm
                · simp only [fracVal_def, hi, ↓reduceDIte,
                    (floor_and_nnFract_add_of_eq_one (by rw [hm, hmax_add])).2, zero_add]
                  exact Nat.floor_mono (tsub_le_self.trans le_add_self)
                · simp only [fracVal_def, hi, ↓reduceDIte, (floor_and_nnFract_add_of_lt_one
                    (by rw [← hmax_add]; exact add_lt_add_left hm δ)).2]
                  rw [add_assoc, add_tsub_cancel_of_le hδ_le_d]
            have hlt_ex : ∃ i : Fin (C + 1),
                Nat.floor (fracVal K (shiftVal μ δ) (t + δ) i + (d - δ)) <
                Nat.floor (fracVal K μ t i + d) := by
              obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
                (fracVal K μ t)
              have hfv_i₀ : fracVal K μ t i₀ = maxFracVal K μ t := hi₀.symm
              have hfv_new0 : fracVal K (shiftVal μ δ) (t + δ) i₀ = 0 := by
                by_cases hi : i₀.val < C
                · let c : Fin C := ⟨i₀.val, hi⟩
                  by_cases hsd : shiftVal μ δ c ≤ (K : ℝ≥0)
                  · have hμ_le : μ c ≤ (K : ℝ≥0) := le_self_add.trans hsd
                    have hfr_eq : nnFract (μ c) = maxFracVal K μ t := by
                      simpa [fracVal_def, hi, c, hμ_le] using hfv_i₀
                    simp only [fracVal_def, hi, c, hsd, ↓reduceDIte, ↓reduceIte]
                    exact (floor_and_nnFract_add_of_eq_one (by rw [hfr_eq, hmax_add])).2
                  · simp [fracVal_def, hi, c, hsd]
                · have hfr_eq : nnFract t = maxFracVal K μ t := by
                    simpa [fracVal_def, hi] using hfv_i₀
                  simp [fracVal_def, hi,
                    (floor_and_nnFract_add_of_eq_one (by rw [hfr_eq, hmax_add])).2]
              refine ⟨i₀, ?_⟩
              rw [hfv_new0, zero_add, hfv_i₀]
              have heq : maxFracVal K μ t + d = (d - δ) + 1 := by
                calc maxFracVal K μ t + d = maxFracVal K μ t + (δ + (d - δ)) := by
                      rw [add_tsub_cancel_of_le hδ_le_d]
                  _ = (maxFracVal K μ t + δ) + (d - δ) := (add_assoc ..).symm
                  _ = 1 + (d - δ) := by rw [hmax_add]
                  _ = (d - δ) + 1 := add_comm _ _
              rw [heq, Nat.floor_add_one zero_le]; exact Nat.lt_succ_self _
            have hsum_lt := sum_floor_add_le_and_lt _ _ hle_i hlt_ex
            have hmeas1 : delayMeasure K (shiftVal μ δ) (t + δ) (d - δ) ≤ N := by
              unfold delayMeasure at hmeas ⊢
              simp only [hz, Bool.false_eq_true, ↓reduceIte, add_zero] at hmeas
              split_ifs <;> omega
            have hinv1 : ∀ d' ≤ d - δ, satisfies (shiftVal (shiftVal μ δ) d') I := by
              intro d' hd'; rw [shiftVal_add]
              exact hinv (δ + d')
                (by rw [← add_tsub_cancel_of_le hδ_le_d]; exact add_le_add_right hd' δ)
            obtain ⟨m', hm'_eq, hm'_inv, hm'_fl⟩ := ih (shiftVal μ δ) (t + δ) (d - δ) hmeas1 hinv1
            refine ⟨m' + 1, ?_, ?_, ?_⟩
            · rw [Function.iterate_succ_apply, ← hreg1', hm'_eq, shiftVal_add,
                add_assoc, add_tsub_cancel_of_le hδ_le_d]
            · intro j hj
              cases j with
              | zero => exact hsat0
              | succ j' => rw [Function.iterate_succ_apply, ← hreg1']; exact hm'_inv j' (by omega)
            · rw [show t + d = (t + δ) + (d - δ) by rw [add_assoc, add_tsub_cancel_of_le hδ_le_d],
                hm'_fl, hfl1, add_assoc, Fin.sum_univ_succ]
              simp only [Fin.val_zero, Function.iterate_zero_apply, Fin.val_succ,
                Function.iterate_succ_apply, hreg1']; rfl
  exact hmain (delayMeasure K μ t d) μ t d le_rfl hinv

/-- After taking `timeSucc` from an integer-time region (`isInt = true`), the resulting region is
in the open unit interval (`isInt = false`), has `hasActiveZero = false`, and `tick = false`. -/
theorem timeSucc_of_isInt {K C : ℕ} (μ : Fin C → ℝ≥0) (t : ℝ≥0)
    (hint : (regionOf K μ t).isInt = true) :
    (timeSucc (regionOf K μ t)).isInt = false ∧
    (timeSucc (regionOf K μ t)).hasActiveZero = false ∧
    tick (regionOf K μ t) = false := by
  have ht0 : nnFract t = 0 := (regionOf_isInt_iff K μ t).mp hint
  have hz : (regionOf K μ t).hasActiveZero = true :=
    (regionOf_hasActiveZero_iff K μ t).mpr
      ⟨Fin.last C, fun h ↦ by simp at h, by simp [fracVal_def, ht0]⟩
  have hnt : tick (regionOf K μ t) = false := by simp [tick_def, hz]
  have hmax_lt : maxFracVal K μ t < 1 := maxFracVal_lt_one K μ t
  let ε : ℝ≥0 := (1 - maxFracVal K μ t) / 2
  have hε0 : 0 < ε := half_pos (tsub_pos_of_lt hmax_lt)
  have hε1 : maxFracVal K μ t + ε < 1 := by
    have := add_lt_add_right (half_lt_self (tsub_pos_of_lt hmax_lt)) (maxFracVal K μ t)
    rwa [add_tsub_cancel_of_le hmax_lt.le] at this
  obtain ⟨hregε, _⟩ := regionOf_shift_of_hasActiveZero K μ t hz hε0 hε1
  have hni : (timeSucc (regionOf K μ t)).isInt = false := by
    rw [← hregε, Bool.eq_false_iff, ne_eq, regionOf_isInt_iff]
    have ht_lt : nnFract t + ε < 1 :=
      lt_of_le_of_lt (add_le_add_left (nnFract_le_maxFracVal K μ t) ε) hε1
    rw [(floor_and_nnFract_add_of_lt_one ht_lt).2, ht0, zero_add]; exact hε0.ne'
  exact ⟨hni, hregε ▸ hasActiveZero_shift_of_small_pos K μ t ε hε0 hε1, hnt⟩

/-- If `tick (regionOf K μ t) = true`, then `timeSucc (regionOf K μ t)` has `isInt = true`. -/
theorem timeSucc_isInt_of_tick {K C : ℕ} (μ : Fin C → ℝ≥0) (t : ℝ≥0)
    (htk : tick (regionOf K μ t) = true) :
    (timeSucc (regionOf K μ t)).isInt = true := by
  have hnz : (regionOf K μ t).hasActiveZero = false := by
    simp only [tick_def, Bool.and_eq_true, Bool.not_eq_true'] at htk; exact htk.1
  have hm : nnFract t = maxFracVal K μ t := by
    simp only [tick_def, hnz, Bool.not_false, Bool.true_and, decide_eq_true_eq] at htk
    simpa [fracVal_def] using (fracVal_eq_max_iff_rank_eq_max K μ t (Fin.last C)).mpr htk
  obtain ⟨hreg, _⟩ := regionOf_shift_hit_of_noZero K μ t hnz
  rw [← hreg, regionOf_isInt_iff]
  exact (floor_and_nnFract_add_of_eq_one
    (by rw [hm, add_tsub_cancel_of_le (maxFracVal_lt_one K μ t).le])).2

/-- If `tick (regionOf K μ t) = false` and `(regionOf K μ t).isInt = false`, then
`timeSucc (regionOf K μ t)` still has `isInt = false`. -/
theorem timeSucc_not_isInt_of_not_tick {K C : ℕ} (μ : Fin C → ℝ≥0) (t : ℝ≥0)
    (hni : (regionOf K μ t).isInt = false) (hnt : tick (regionOf K μ t) = false) :
    (timeSucc (regionOf K μ t)).isInt = false := by
  have ht_pos : 0 < nnFract t := pos_iff_ne_zero.mpr fun h0 ↦ by
    have := (regionOf_isInt_iff K μ t).mpr h0; rw [hni] at this; cases this
  have hmax_lt : maxFracVal K μ t < 1 := maxFracVal_lt_one K μ t
  cases hz : (regionOf K μ t).hasActiveZero with
  | true =>
    let ε : ℝ≥0 := (1 - maxFracVal K μ t) / 2
    have hε0 : 0 < ε := half_pos (tsub_pos_of_lt hmax_lt)
    have hε1 : maxFracVal K μ t + ε < 1 := by
      have := add_lt_add_right (half_lt_self (tsub_pos_of_lt hmax_lt)) (maxFracVal K μ t)
      rwa [add_tsub_cancel_of_le hmax_lt.le] at this
    obtain ⟨hreg, _⟩ := regionOf_shift_of_hasActiveZero K μ t hz hε0 hε1
    have ht_lt : nnFract t + ε < 1 :=
      lt_of_le_of_lt (add_le_add_left (nnFract_le_maxFracVal K μ t) ε) hε1
    rw [← hreg, Bool.eq_false_iff, ne_eq, regionOf_isInt_iff,
      (floor_and_nnFract_add_of_lt_one ht_lt).2]
    exact (add_pos_of_nonneg_of_pos zero_le hε0).ne'
  | false =>
    have hne : nnFract t ≠ maxFracVal K μ t := fun heq ↦ by
      have htk : tick (regionOf K μ t) = true := by
        simp only [tick_def, hz, Bool.not_false, Bool.true_and, decide_eq_true_eq]
        exact (fracVal_eq_max_iff_rank_eq_max K μ t (Fin.last C)).mp (by simpa [fracVal_def] using
          heq)
      rw [hnt] at htk; cases htk
    have hlt : nnFract t < maxFracVal K μ t := lt_of_le_of_ne (nnFract_le_maxFracVal K μ t) hne
    obtain ⟨hreg, _⟩ := regionOf_shift_hit_of_noZero K μ t hz
    have ht_lt : nnFract t + (1 - maxFracVal K μ t) < 1 := by
      have := add_lt_add_left hlt (1 - maxFracVal K μ t)
      rwa [add_tsub_cancel_of_le hmax_lt.le] at this
    rw [← hreg, Bool.eq_false_iff, ne_eq, regionOf_isInt_iff,
      (floor_and_nnFract_add_of_lt_one ht_lt).2]
    exact (add_pos_of_pos_of_nonneg ht_pos zero_le).ne'

end Papers.arxiv_2610_15478
