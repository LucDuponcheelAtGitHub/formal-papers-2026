module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Moeller, "Gelfand and sampling
   numbers of weighted Wiener spaces", arXiv:2611.12558 (v1), https://arxiv.org/abs/2611.12558.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12558.SamplingAux

import Mathlib.Data.Nat.Log

/-!
# Upper Bounds for Best $m$-Term Approximation in Weighted Wiener Spaces

This file completes the proof of Proposition `prop:bestm_ca` (`bestMTerm_wiener_asymp`) from
Section 7 of arXiv:2611.12558v1:
- `bestMTerm_wiener_upper_ge_eta`: upper bound when `η ≤ θ` via hyperbolic-cross truncation
  (`eBestTrigApprox_wiener_hypCross_asymp`).
- `bestMTerm_wiener_upper_lt_eta`: upper bound when `θ < η` via dyadic-layer Stechkin thresholding
  (`stechkin_finset`) and geometric-series layer allocation.
- `bestMTerm_wiener_asymp` (`prop:bestm_ca`): full two-sided asymptotic equivalence
  `σ_m(A^r_θ)_{A_η} ≍ m^{1/η - 1/θ - r} (log m)^{(d - 1) r}` for all `0 < θ, η ≤ ∞` and
  `r > (1/η - 1/θ)_+`.
-/

noncomputable section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2611_12558

public section

private theorem finset_sum_single_finsupp {α : Type*} [DecidableEq α] (S : Finset α)
    (g : α → ℂ) :
    let c : α →₀ ℂ := ∑ k ∈ S, Finsupp.single k (g k)
    (∀ k : α, c k = if k ∈ S then g k else 0) ∧ (c.support ⊆ S) := by
  intro c
  have hval : ∀ k : α, c k = if k ∈ S then g k else 0 := by
    intro k
    dsimp [c]
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply, ih]
      by_cases hka : a = k
      · subst hka; simp [ha]
      · simp [hka, Ne.symm hka]
  refine ⟨hval, fun k hk ↦ ?_⟩
  by_contra hnot
  exact Finsupp.mem_support_iff.mp hk (by simp [hval k, hnot])

private theorem eNorm_sub_trigToWiener_eq {d : ℕ} {r : ℝ} {θ η : ℝ≥0∞}
    (hθ : 0 < θ) (hη : 0 < η) (hEmb0 : HasWeightedEmbedding θ η (r - 0))
    (f : WeightedWienerSpace d r θ) (S : Finset (Fin d → ℤ)) :
    let c : (Fin d → ℤ) →₀ ℂ :=
      ∑ k ∈ S, Finsupp.single k (UnitAddTorus.mFourierCoeff f.toLpOne k)
    ENNReal.ofReal ‖embedSpace d hθ hη hEmb0 f - trigToWiener d 0 hη c‖ =
    eLpNorm (fun k : Fin d → ℤ ↦
      if k ∈ S then 0 else ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖) η Measure.count := by
  intro c
  have hc := finset_sum_single_finsupp S (fun k ↦ UnitAddTorus.mFourierCoeff f.toLpOne k)
  rw [WeightedWienerSpace.ofReal_norm_eq, wienerWeightedENorm_def]
  congr 1; ext k
  rw [Real.rpow_zero, one_mul, mFourierCoeff_sub_trigToWiener hη, embedSpace_apply, hc.1 k]
  split_ifs <;> simp

private theorem bestMTerm_wiener_upper_ge_eta {d : ℕ} (hd : 1 ≤ d) {r : ℝ}
    {θ η : ℝ≥0∞} (hθ : 0 < θ) (hη : 0 < η) (hηθ : η ≤ θ)
    (hr : PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ < r)
    (hEmb0 : HasWeightedEmbedding θ η (r - 0)) :
    AsympLe
      (fun m ↦ (eBestMTermWienerTo d r hθ hη hEmb0 m).toReal)
      (fun m ↦ (m : ℝ) ^ (PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ -
        r) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := by
  have h_inv_le : PaperLib.NormedSpace.invExponent θ ≤ PaperLib.NormedSpace.invExponent η := by
    by_cases hθtop : θ = ⊤
    · subst hθtop; rw [PaperLib.NormedSpace.invExponent_top]
      by_cases hηtop : η = ⊤
      · subst hηtop; simp
      · rw [PaperLib.NormedSpace.invExponent_of_ne_top hηtop]; positivity
    · by_cases hηtop : η = ⊤
      · subst hηtop; exact absurd (top_le_iff.mp hηθ) hθtop
      · rw [PaperLib.NormedSpace.invExponent_of_ne_top hθtop,
        PaperLib.NormedSpace.invExponent_of_ne_top hηtop]
        exact one_div_le_one_div_of_le (ENNReal.toReal_pos hη.ne' hηtop)
          (ENNReal.toReal_mono hθtop hηθ)
  have hr_max : max 0 (PaperLib.NormedSpace.invExponent η -
    PaperLib.NormedSpace.invExponent θ) < r :=
    max_lt (lt_of_le_of_lt (sub_nonneg.mpr h_inv_le) hr) hr
  have hr_pos : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr_max
  have hhc := ((asympEq_iff _ _).mp
    (eBestTrigApprox_wiener_hypCross_asymp hd (r := r) (s := 0) hθ hη le_rfl hr_max)).1
  have h_eq : ∀ (r' : ℝ) (hE : HasWeightedEmbedding θ η (r' - 0)), r' = r →
      eBestTrigApprox (embedSpace d hθ hη hE) (trigToWiener d 0 hη) =
      eBestTrigApprox (embedSpace d hθ hη hEmb0) (trigToWiener d 0 hη) := by
    rintro r' hE rfl; rfl
  rw [h_eq (r + 0) _ (add_zero r)] at hhc
  obtain ⟨C_hc, hC_hc, L₀, hL₀⟩ := (asympLe_iff _ _).mp hhc
  have hL_tail : ∀ L : ℕ, L₀ ≤ L → ∀ f : WeightedWienerSpace d r θ, ‖f‖ ≤ 1 →
      eLpNorm (fun k : Fin d → ℤ ↦
        if k ∈ hypCross d L then 0 else ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖)
          η Measure.count ≤
        ENNReal.ofReal (C_hc *
          ((2 : ℝ) ^ (-(L : ℝ) *
              (r - PaperLib.NormedSpace.invExponent η + PaperLib.NormedSpace.invExponent θ)) *
            (L : ℝ) ^ ((PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ) *
              ((d - 1 : ℕ) : ℝ)))) := by
    intro L hL f hf
    have hbd := hL₀ L hL
    have heq_norm : (if θ ≤ η then (2 : ℝ) ^ (-(L : ℝ) * r)
        else (2 : ℝ) ^ (-(L : ℝ) *
              (r - PaperLib.NormedSpace.invExponent η + PaperLib.NormedSpace.invExponent θ)) *
          (L : ℝ) ^ ((PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ) *
            ((d - 1 : ℕ) : ℝ))) =
        (2 : ℝ) ^ (-(L : ℝ) * (r - PaperLib.NormedSpace.invExponent η +
          PaperLib.NormedSpace.invExponent θ)) *
          (L : ℝ) ^ ((PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ) *
            ((d - 1 : ℕ) : ℝ)) := by
      split_ifs with hle
      · have heq : θ = η := le_antisymm hle hηθ
        subst heq; simp
      · rfl
    rw [heq_norm] at hbd
    have hfin : eBestTrigApprox (embedSpace d hθ hη hEmb0) (trigToWiener d 0 hη)
        (hypCross d L : Set (Fin d → ℤ)) < ⊤ := by
      rw [eLpNorm_wiener_tail_eq hθ hη hEmb0]
      refine lt_of_le_of_lt (iSup_mono fun g ↦ ?_)
        ((PaperLib.NormedSpace.quasiOpENorm_def (embedSpace d hθ hη hEmb0)).symm ▸
          quasiOpENorm_embedSpace_lt_top d hθ hη hEmb0)
      calc eLpNorm (fun k ↦ if k ∈ hypCross d L then 0 else
              omegaWeight k ^ (0 : ℝ) * ‖UnitAddTorus.mFourierCoeff g.1.toLpOne k‖)
                η Measure.count
          ≤ eLpNorm (fun k ↦ omegaWeight k ^ (0 : ℝ) *
              ‖UnitAddTorus.mFourierCoeff (embedSpace d hθ hη hEmb0 g.1).toLpOne k‖)
                η Measure.count := by
            refine eLpNorm_mono (measurable_of_countable _).aestronglyMeasurable fun k ↦ ?_
            rw [Real.rpow_zero, one_mul, embedSpace_apply]
            split_ifs <;> simp
        _ ≤ ENNReal.ofReal ‖embedSpace d hθ hη hEmb0 g.1‖ := by
            rw [← wienerWeightedENorm_def, WeightedWienerSpace.ofReal_norm_eq]
    have h_en : eBestTrigApprox (embedSpace d hθ hη hEmb0) (trigToWiener d 0 hη)
        (hypCross d L : Set (Fin d → ℤ)) ≤
        ENNReal.ofReal (C_hc *
          ((2 : ℝ) ^ (-(L : ℝ) *
              (r - PaperLib.NormedSpace.invExponent η + PaperLib.NormedSpace.invExponent θ)) *
            (L : ℝ) ^ ((PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ) *
              ((d - 1 : ℕ) : ℝ)))) := by
      rw [← ENNReal.ofReal_toReal hfin.ne]; exact ENNReal.ofReal_le_ofReal hbd
    have hsup := le_iSup (fun g : {g : WeightedWienerSpace d r θ // ‖g‖ ≤ 1} ↦
      eLpNorm (fun k ↦ if k ∈ hypCross d L then 0 else
        omegaWeight k ^ (0 : ℝ) * ‖UnitAddTorus.mFourierCoeff g.1.toLpOne k‖)
          η Measure.count) ⟨f, hf⟩
    have ht_eq : eLpNorm (fun k : Fin d → ℤ ↦ if k ∈ hypCross d L then 0 else
        ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖) η Measure.count =
        eLpNorm (fun k : Fin d → ℤ ↦ if k ∈ hypCross d L then 0 else
          omegaWeight k ^ (0 : ℝ) *
            ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖) η Measure.count := by
      congr 1; ext k; split_ifs <;> simp
    rw [ht_eq]
    rw [eLpNorm_wiener_tail_eq hθ hη hEmb0] at h_en
    exact hsup.trans h_en
  obtain ⟨C_lc, hC_lc, hlc_u⟩ := layerCard_upper_bound hd
  obtain ⟨Ca_u, hCa_u, na_u, hna_u⟩ := (asympLe_iff _ _).mp
    ((asympEq_iff _ _).mp (rpow_invLayerIndex_asymp d hd (-1))).1
  obtain ⟨Cd_u, hCd_u, nd_u, hnd_u⟩ := (asympLe_iff _ _).mp
    ((asympEq_iff _ _).mp (invLayerIndex_rpow_asymp d hd ((d - 1 : ℕ) : ℝ))).1
  let t : ℝ := r - PaperLib.NormedSpace.invExponent η + PaperLib.NormedSpace.invExponent θ
  have ht_pos : 0 < t := by dsimp [t]; linarith
  obtain ⟨C_t, hCt, nt, hnt⟩ := (asympLe_iff _ _).mp
    ((asympEq_iff _ _).mp (rpow_invLayerIndex_asymp d hd t)).1
  obtain ⟨C_d, hCd, nd, hnd⟩ := (asympLe_iff _ _).mp
    ((asympEq_iff _ _).mp
      (invLayerIndex_rpow_asymp d hd
        ((PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ) * ((d -
          1 : ℕ) : ℝ)))).1
  obtain ⟨n₀, hn₀⟩ := invLayerIndex_bounds d hd
  let C_card : ℝ := 2 * C_lc * (Ca_u * Cd_u)
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (Real.logb 2 C_card + 1)
  have h2k0 : C_card ≤ (2 : ℝ) ^ (k₀ : ℕ) := by
    have h1 : Real.logb 2 C_card < (k₀ : ℝ) := by linarith
    have hCc_pos : 0 < C_card := by positivity
    have h2 : C_card < (2 : ℝ) ^ (k₀ : ℝ) := by
      rw [← Real.rpow_logb two_pos (by norm_num) hCc_pos]
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two h1
    simpa [Real.rpow_natCast] using h2.le
  let N_star : ℕ := max (max (max n₀ na_u) (max nd_u nt)) (max (max nd (2 * L₀)) 4)
  let m₀ : ℕ := max (2 ^ (N_star + k₀)) 4
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_tot : ℝ := C_hc * (C_t * C_d) * (2 : ℝ) ^ (((k₀ + 1 : ℕ) : ℝ) * t) *
    (Real.log 2) ^ (-((d - 1 : ℕ) : ℝ) * r)
  refine (asympLe_iff _ _).mpr ⟨C_tot, by positivity, m₀, fun m hm ↦ ?_⟩
  have hm4 : 4 ≤ m := le_trans (le_max_right _ _) hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlog_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hm_pow : 2 ^ (N_star + k₀) ≤ m := le_trans (le_max_left _ _) hm
  have hlog_ge : N_star + k₀ ≤ Nat.log 2 m := Nat.le_log_of_pow_le one_lt_two hm_pow
  let n : ℕ := Nat.log 2 m - k₀
  have hn_N : N_star ≤ n := by omega
  have hn₀_le : n₀ ≤ n := by dsimp [N_star] at hn_N; omega
  have hnau_le : na_u ≤ n := by dsimp [N_star] at hn_N; omega
  have hndu_le : nd_u ≤ n := by dsimp [N_star] at hn_N; omega
  have hnt_le : nt ≤ n := by dsimp [N_star] at hn_N; omega
  have hnd_le : nd ≤ n := by dsimp [N_star] at hn_N; omega
  have hL₀_2 : 2 * L₀ ≤ n := by dsimp [N_star] at hn_N; omega
  set L : ℕ := invLayerIndex d n
  have hL1 : 1 ≤ L := (hn₀ n hn₀_le).1
  have hL_ge : L₀ ≤ L := by
    have : (L₀ : ℝ) ≤ L := by
      have : (2 * L₀ : ℝ) ≤ n := by exact_mod_cast hL₀_2
      linarith [(hn₀ n hn₀_le).2.1]
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < n := by linarith [(hn₀ n hn₀_le).2.2.2.2.2]
  have h2n_le : (2 : ℝ) ^ (k₀ : ℝ) * (2 : ℝ) ^ (n : ℝ) ≤ m := by
    have hpow : 2 ^ (n + k₀) ≤ m := by
      have : n + k₀ ≤ Nat.log 2 m := by omega
      exact (Nat.pow_le_pow_right (by norm_num) this).trans (Nat.pow_log_le_self 2 (by omega))
    have hpow_r : (2 : ℝ) ^ (n + k₀ : ℕ) ≤ m := by exact_mod_cast hpow
    rw [← Real.rpow_natCast, Nat.cast_add, Real.rpow_add two_pos] at hpow_r
    linarith
  have h2L_le :
      (2 : ℝ) ^ (L : ℝ) * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) ≤
        (Ca_u * Cd_u) * (2 : ℝ) ^ (n : ℝ) := by
    have hA :
        (2 : ℝ) ^ (L : ℝ) ≤
          Ca_u * ((2 : ℝ) ^ (n : ℝ) * (n : ℝ) ^ (-((d - 1 : ℕ) : ℝ))) := by
      simpa [L, Real.rpow_natCast, Real.rpow_neg hn_pos.le] using hna_u n hnau_le
    have hB : (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) ≤ Cd_u * (n : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by
      simpa [L] using hnd_u n hndu_le
    calc (2 : ℝ) ^ (L : ℝ) * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ)
        ≤ (Ca_u * ((2 : ℝ) ^ (n : ℝ) * (n : ℝ) ^ (-((d - 1 : ℕ) : ℝ)))) *
            (Cd_u * (n : ℝ) ^ ((d - 1 : ℕ) : ℝ)) :=
          mul_le_mul hA hB (by positivity) (by positivity)
      _ = (Ca_u * Cd_u) * (2 : ℝ) ^ (n : ℝ) *
            ((n : ℝ) ^ (-((d - 1 : ℕ) : ℝ)) * (n : ℝ) ^ ((d - 1 : ℕ) : ℝ)) := by ring
      _ = (Ca_u * Cd_u) * (2 : ℝ) ^ (n : ℝ) := by
          rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  have hcard_le : (hypCross d L).card ≤ m := by
    have h1 : ((hypCross d L).card : ℝ) ≤ 2 * (layerCard d L : ℝ) := by
      exact_mod_cast card_hypCross_le d L hd
    have h2 : (layerCard d L : ℝ) ≤
        C_lc * (2 : ℝ) ^ (L : ℝ) * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by
      simpa [Real.rpow_natCast] using hlc_u L hL1
    have hreal : ((hypCross d L).card : ℝ) ≤ m := by
      calc ((hypCross d L).card : ℝ)
          ≤ 2 * (C_lc * (2 : ℝ) ^ (L : ℝ) * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ)) := by linarith
        _ = 2 * C_lc * ((2 : ℝ) ^ (L : ℝ) * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ)) := by ring
        _ ≤ 2 * C_lc * ((Ca_u * Cd_u) * (2 : ℝ) ^ (n : ℝ)) := by gcongr
        _ = C_card * (2 : ℝ) ^ (n : ℝ) := by dsimp [C_card]; ring
        _ ≤ (2 : ℝ) ^ (k₀ : ℝ) * (2 : ℝ) ^ (n : ℝ) := by
            gcongr; simpa [Real.rpow_natCast] using h2k0
        _ ≤ m := h2n_le
    exact_mod_cast hreal
  let rhs_L : ℝ := C_hc *
    ((2 : ℝ) ^ (-(L : ℝ) * t) *
      (L : ℝ) ^ ((PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ) *
        ((d - 1 : ℕ) : ℝ)))
  have heBest_le : eBestMTermWienerTo d r hθ hη hEmb0 m ≤ ENNReal.ofReal rhs_L := by
    rw [eBestMTermWienerTo_def]
    refine iSup_le fun f ↦ ?_
    let c : (Fin d → ℤ) →₀ ℂ := ∑ k ∈ hypCross d L,
      Finsupp.single k (UnitAddTorus.mFourierCoeff f.1.toLpOne k)
    have hsupp : c.support.card ≤ m :=
      (Finset.card_le_card (finset_sum_single_finsupp _ _).2).trans hcard_le
    refine iInf_le_of_le ⟨c, hsupp⟩ ?_
    rw [eNorm_sub_trigToWiener_eq hθ hη hEmb0 f.1 (hypCross d L)]
    exact hL_tail L hL_ge f.1 f.2
  have hreal_le : (eBestMTermWienerTo d r hθ hη hEmb0 m).toReal ≤ rhs_L :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) heBest_le
  have h2Lt : (2 : ℝ) ^ (-(L : ℝ) * t) ≤
      C_t * ((2 : ℝ) ^ (-t * (n : ℝ)) * (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * t)) := by
    have h := hnt n hnt_le
    calc (2 : ℝ) ^ (-(L : ℝ) * t) = (2 : ℝ) ^ (-t * (invLayerIndex d n : ℝ)) := by
          congr 1; ring
      _ ≤ C_t * ((2 : ℝ) ^ (-t * (n : ℝ)) * (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * t)) := h
  have hLd_e : (L : ℝ) ^ ((PaperLib.NormedSpace.invExponent η -
    PaperLib.NormedSpace.invExponent θ) *
        ((d - 1 : ℕ) : ℝ)) ≤
      C_d * (n : ℝ) ^ ((PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ) *
        ((d - 1 : ℕ) : ℝ)) := by
    simpa [L] using hnd n hnd_le
  have hm_lt_2' : (m : ℝ) ≤ (2 : ℝ) ^ ((k₀ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n : ℝ) := by
    have hlt : m ≤ 2 ^ (Nat.log 2 m + 1) := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m).le
    have hpow_eq : Nat.log 2 m + 1 = n + (k₀ + 1) := by omega
    rw [hpow_eq] at hlt
    have h1 : (m : ℝ) ≤ (2 : ℝ) ^ ((n + (k₀ + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by simpa [Real.rpow_natCast] using hlt)
    rw [Nat.cast_add, Real.rpow_add two_pos] at h1
    linarith
  have h2nt_le : (2 : ℝ) ^ (-t * (n : ℝ)) ≤
      (2 : ℝ) ^ (((k₀ + 1 : ℕ) : ℝ) * t) * (m : ℝ) ^ (-t) := by
    have h := Real.rpow_le_rpow_of_nonpos hm_pos hm_lt_2' (neg_nonpos.mpr ht_pos.le)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two,
      ← Real.rpow_mul zero_le_two] at h
    have h2 : (2 : ℝ) ^ (((k₀ + 1 : ℕ) : ℝ) * (-t)) * (2 : ℝ) ^ ((n : ℝ) * (-t)) ≤
        (m : ℝ) ^ (-t) := h
    have hm1 := mul_le_mul_of_nonneg_left h2
      (by positivity : 0 ≤ (2 : ℝ) ^ (((k₀ + 1 : ℕ) : ℝ) * t))
    rw [← mul_assoc, ← Real.rpow_add two_pos,
      show ((k₀ + 1 : ℕ) : ℝ) * t + ((k₀ + 1 : ℕ) : ℝ) * (-t) = 0 by ring,
      Real.rpow_zero, one_mul] at hm1
    calc (2 : ℝ) ^ (-t * (n : ℝ)) = (2 : ℝ) ^ ((n : ℝ) * (-t)) := by congr 1; ring
      _ ≤ (2 : ℝ) ^ (((k₀ + 1 : ℕ) : ℝ) * t) * (m : ℝ) ^ (-t) := hm1
  have hn_le_log : (n : ℝ) ≤ (Real.log 2)⁻¹ * Real.log m := by
    have h2n : 2 ^ n ≤ m :=
      (Nat.pow_le_pow_right (by norm_num) (by omega : n ≤ Nat.log 2 m)).trans
        (Nat.pow_log_le_self 2 (by omega))
    have h1 : (n : ℝ) * Real.log 2 ≤ Real.log m := by
      calc (n : ℝ) * Real.log 2
          = Real.log ((2 ^ n : ℕ) : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        _ ≤ Real.log m := Real.log_le_log (by positivity) (by exact_mod_cast h2n)
    calc (n : ℝ) = (n : ℝ) * Real.log 2 * (Real.log 2)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hlog2_pos.ne', mul_one]
      _ ≤ Real.log m * (Real.log 2)⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (Real.log 2)⁻¹ * Real.log m := by ring
  have hn_r_le : (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * r) ≤
      (Real.log 2) ^ (-((d - 1 : ℕ) : ℝ) * r) * (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r) := by
    have hrp := Real.rpow_le_rpow hn_pos.le hn_le_log
      (by positivity : 0 ≤ ((d - 1 : ℕ) : ℝ) * r)
    rw [Real.mul_rpow (by positivity) hlog_pos.le, ← Real.rpow_neg_one (Real.log 2),
      ← Real.rpow_mul hlog2_pos.le, neg_one_mul] at hrp
    simpa [neg_mul] using hrp
  have hn_exp_eq : (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * t) *
      (n : ℝ) ^ ((PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ) *
        ((d - 1 : ℕ) : ℝ)) =
      (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * r) := by
    rw [← Real.rpow_add hn_pos]
    congr 1; dsimp [t]; ring
  have ht_neg_eq : -t =
    PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ - r := by
    dsimp [t]; ring
  calc (eBestMTermWienerTo d r hθ hη hEmb0 m).toReal
      ≤ rhs_L := hreal_le
    _ ≤ C_hc * ((C_t * ((2 : ℝ) ^ (-t * (n : ℝ)) * (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * t))) *
          (C_d * (n : ℝ) ^ ((PaperLib.NormedSpace.invExponent η -
            PaperLib.NormedSpace.invExponent θ) *
            ((d - 1 : ℕ) : ℝ)))) := by
        dsimp [rhs_L]; gcongr
    _ = C_hc * (C_t * C_d) * (2 : ℝ) ^ (-t * (n : ℝ)) *
          ((n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * t) *
            (n : ℝ) ^ ((PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ) *
              ((d - 1 : ℕ) : ℝ))) := by ring
    _ = C_hc * (C_t * C_d) * (2 : ℝ) ^ (-t * (n : ℝ)) *
          (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * r) := by
        rw [hn_exp_eq]
    _ ≤ C_hc * (C_t * C_d) * ((2 : ℝ) ^ (((k₀ + 1 : ℕ) : ℝ) * t) * (m : ℝ) ^ (-t)) *
          ((Real.log 2) ^ (-((d - 1 : ℕ) : ℝ) * r) *
            (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := by
        gcongr
    _ = C_tot * ((m : ℝ) ^ (PaperLib.NormedSpace.invExponent η -
      PaperLib.NormedSpace.invExponent θ - r) *
          (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := by
        rw [ht_neg_eq]; dsimp [C_tot]; ring

private theorem ltheta_sum_rpow_le {α : Type*} (S : Finset α) (x : α → ℂ)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    (∑ k ∈ S, ‖x k‖ ^ q) ^ (1 / q) ≤ (∑ k ∈ S, ‖x k‖ ^ p) ^ (1 / p) := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  set M := (∑ k ∈ S, ‖x k‖ ^ p) ^ (1 / p)
  have hM_nn : 0 ≤ M := Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _
  by_cases hM0 : M = 0
  · have hsum0 : ∑ k ∈ S, ‖x k‖ ^ p = 0 := by
      by_contra hne
      have hpos : 0 < ∑ k ∈ S, ‖x k‖ ^ p :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ by positivity) (Ne.symm hne)
      exact absurd hM0 (Real.rpow_pos_of_pos hpos (1 / p)).ne'
    have hpt0 : ∀ k ∈ S, ‖x k‖ = 0 := fun k hk ↦ by
      have hk0 : ‖x k‖ ^ p = 0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ ↦ by positivity)).mp hsum0 k hk
      exact (Real.rpow_eq_zero (norm_nonneg _) hp.ne').mp hk0
    have hq0 : ∑ k ∈ S, ‖x k‖ ^ q = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hpt0 k hk, Real.zero_rpow hq.ne']
    rw [hq0, Real.zero_rpow (one_div_ne_zero hq.ne'), hM0]
  · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
    have hpt : ∀ k ∈ S, ‖x k‖ ≤ M := fun k hk ↦ by
      have h1 : ‖x k‖ ^ p ≤ ∑ i ∈ S, ‖x i‖ ^ p :=
        Finset.single_le_sum (f := fun i ↦ ‖x i‖ ^ p) (fun _ _ ↦ by positivity) hk
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ 1 / p)
      rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one] at h2
    have hterm (k : α) (hk : k ∈ S) : ‖x k‖ ^ q ≤ M ^ (q - p) * ‖x k‖ ^ p := by
      by_cases hxk : ‖x k‖ = 0
      · simp [hxk, hq.ne', hp.ne']
      · have hx_pos : 0 < ‖x k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxk)
        calc ‖x k‖ ^ q = ‖x k‖ ^ (q - p) * ‖x k‖ ^ p := by
              rw [← Real.rpow_add hx_pos]; congr 1; ring
          _ ≤ M ^ (q - p) * ‖x k‖ ^ p :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (norm_nonneg _) (hpt k hk) (sub_nonneg.mpr hpq))
                (by positivity)
    have hsum_q : ∑ k ∈ S, ‖x k‖ ^ q ≤ M ^ (q - p) * (∑ k ∈ S, ‖x k‖ ^ p) := by
      calc ∑ k ∈ S, ‖x k‖ ^ q
          ≤ ∑ k ∈ S, M ^ (q - p) * ‖x k‖ ^ p := Finset.sum_le_sum hterm
        _ = M ^ (q - p) * ∑ k ∈ S, ‖x k‖ ^ p := (Finset.mul_sum _ _ _).symm
    have hS_eq : ∑ k ∈ S, ‖x k‖ ^ p = M ^ p := by
      dsimp [M]; rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
        one_div_mul_cancel hp.ne', Real.rpow_one]
    rw [hS_eq, ← Real.rpow_add hM_pos, show (q - p) + p = q by ring] at hsum_q
    have hrp := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
      hsum_q (by positivity : 0 ≤ 1 / q)
    rwa [← Real.rpow_mul hM_nn, mul_one_div_cancel hq.ne', Real.rpow_one] at hrp

private theorem layer_ltheta_norm_le {d j : ℕ} {r : ℝ} {θ : ℝ≥0∞}
    (hθ : 0 < θ) (hθtop : θ ≠ ⊤) (hr : 0 < r)
    (f : WeightedWienerSpace d r θ) (hf : ‖f‖ ≤ 1) :
    ∑ k ∈ hypLayer d j, ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ ^ θ.toReal ≤
      (2 : ℝ) ^ (r * θ.toReal * (d : ℝ)) * (2 : ℝ) ^ (-r * θ.toReal * (j : ℝ)) := by
  have hθt : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθtop
  have hnorm_sum :
      ∑' k : Fin d → ℤ, ‖WeightedWienerSpace.coeffMap d r hθ f k‖ ^ θ.toReal ≤ 1 := by
    rw [← WeightedWienerSpace.norm_coeffMap hθ] at hf
    have h0 : 0 ≤ ‖WeightedWienerSpace.coeffMap d r hθ f‖ := by
      rw [lp.norm_eq_tsum_rpow hθt]; positivity
    have h1 := Real.rpow_le_rpow h0 hf hθt.le
    rw [Real.one_rpow, lp.norm_eq_tsum_rpow hθt,
      ← Real.rpow_mul (tsum_nonneg fun _ ↦ by positivity), one_div_mul_cancel hθt.ne',
      Real.rpow_one] at h1
    exact h1
  have hlayer_le :
      ∑ k ∈ hypLayer d j, ‖WeightedWienerSpace.coeffMap d r hθ f k‖ ^ θ.toReal ≤ 1 := by
    have hmem := lp.memℓp (WeightedWienerSpace.coeffMap d r hθ f)
    rw [memℓp_gen_iff hθt] at hmem
    exact (Summable.sum_le_tsum (hypLayer d j) (fun _ _ ↦ by positivity) hmem).trans hnorm_sum
  have hterm (k : Fin d → ℤ) (hk : k ∈ hypLayer d j) :
      (2 : ℝ) ^ (r * θ.toReal * ((j : ℝ) - (d : ℝ))) *
          ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ ^ θ.toReal ≤
        ‖WeightedWienerSpace.coeffMap d r hθ f k‖ ^ θ.toReal := by
    rw [WeightedWienerSpace.coeffMap_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (omegaWeight_pos k).le _),
      Real.mul_rpow (Real.rpow_nonneg (omegaWeight_pos k).le _) (norm_nonneg _)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hwk : (2 : ℝ) ^ ((j : ℝ) - (d : ℝ)) ≤ omegaWeight k :=
      (omegaWeight_mem_hypLayer_bounds hk).1
    have h1 : (2 : ℝ) ^ (r * ((j : ℝ) - (d : ℝ))) ≤ omegaWeight k ^ r := by
      calc (2 : ℝ) ^ (r * ((j : ℝ) - (d : ℝ)))
          = ((2 : ℝ) ^ ((j : ℝ) - (d : ℝ))) ^ r := by
            rw [← Real.rpow_mul zero_le_two]; congr 1; ring
        _ ≤ omegaWeight k ^ r := Real.rpow_le_rpow (by positivity) hwk hr.le
    have h2 := Real.rpow_le_rpow (by positivity) h1 hθt.le
    rwa [← Real.rpow_mul zero_le_two,
      show (r * ((j : ℝ) - (d : ℝ))) * θ.toReal =
        r * θ.toReal * ((j : ℝ) - (d : ℝ)) by ring] at h2
  have hmul : (2 : ℝ) ^ (r * θ.toReal * ((j : ℝ) - (d : ℝ))) *
      ∑ k ∈ hypLayer d j, ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ ^ θ.toReal ≤ 1 := by
    calc (2 : ℝ) ^ (r * θ.toReal * ((j : ℝ) - (d : ℝ))) *
          ∑ k ∈ hypLayer d j, ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ ^ θ.toReal
        = ∑ k ∈ hypLayer d j, (2 : ℝ) ^ (r * θ.toReal * ((j : ℝ) - (d : ℝ))) *
            ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ ^ θ.toReal := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ hypLayer d j, ‖WeightedWienerSpace.coeffMap d r hθ f k‖ ^ θ.toReal :=
          Finset.sum_le_sum hterm
      _ ≤ 1 := hlayer_le
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (r * θ.toReal * ((j : ℝ) - (d : ℝ))) := by positivity
  calc ∑ k ∈ hypLayer d j, ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ ^ θ.toReal
      ≤ ((2 : ℝ) ^ (r * θ.toReal * ((j : ℝ) - (d : ℝ))))⁻¹ * 1 := by
        rw [inv_mul_eq_div, le_div_iff₀ h2pos, mul_comm]; exact hmul
    _ = (2 : ℝ) ^ (r * θ.toReal * (d : ℝ)) * (2 : ℝ) ^ (-r * θ.toReal * (j : ℝ)) := by
        rw [mul_one, ← Real.rpow_neg zero_le_two, ← Real.rpow_add two_pos]
        congr 1; ring

private theorem eLpNorm_sdiff_keep_le {d L K : ℕ} {ηt : ℝ} (hηt : 0 < ηt)
    (a : (Fin d → ℤ) → ℝ) (ha_nn : ∀ k, 0 ≤ a k)
    (T_fn : ∀ j ∈ Finset.Icc (L + 1) K, Finset (Fin d → ℤ))
    (S_keep : Finset (Fin d → ℤ))
    (hS_hc : hypCross d L ⊆ S_keep)
    (hS_T : ∀ j (hj : j ∈ Finset.Icc (L + 1) K), T_fn j hj ⊆ S_keep)
    {A B_base q_hi : ℝ} (hq_hi0 : 0 < q_hi) (hq_hi1 : q_hi < 1) (hB_nn : 0 ≤ B_base)
    (hmid_bd : ∑ j ∈ Finset.Icc (L + 1) K,
      (if hj : j ∈ Finset.Icc (L + 1) K then ∑ k ∈ hypLayer d j \ T_fn j hj, a k ^ ηt
      else 0) ≤ A)
    (hterm_hi : ∀ j : ℕ, K + 1 ≤ j →
      ∑ k ∈ hypLayer d j, a k ^ ηt ≤ B_base * q_hi ^ (j - (K + 1) : ℕ)) :
    (⨆ F' : Finset (Fin d → ℤ),
      ∑ k ∈ F', ‖if k ∈ S_keep then (0 : ℝ) else a k‖ₑ ^ ηt) ≤
      ENNReal.ofReal (A + (1 - q_hi)⁻¹ * B_base) := by
  refine iSup_le fun F' ↦ ?_
  let J : ℕ := max K (F'.sup (hyperIndex d))
  have hF'_sub : F' \ S_keep ⊆
      (Finset.Icc (L + 1) K).biUnion (fun j ↦ if hj : j ∈ Finset.Icc (L + 1) K
        then hypLayer d j \ T_fn j hj else ∅) ∪
      (Finset.Icc (K + 1) J).biUnion (fun j ↦ hypLayer d j) := by
    intro k hk
    rw [Finset.mem_sdiff] at hk
    have hkF : k ∈ F' := hk.1
    have hkS : k ∉ S_keep := hk.2
    have hk_not_hc : k ∉ hypCross d L := fun h ↦ hkS (hS_hc h)
    obtain ⟨j, hj, hkj⟩ := mem_hypLayer_of_notMem_hypCross' hk_not_hc
    have hj_eq : j = hyperIndex d k := by
      by_contra hne
      exact Finset.disjoint_left.mp (hypLayer_disjoint_of_ne (d := d) hne) hkj
        (mem_hypLayer_hyperIndex d k)
    have hjJ : j ≤ J := by
      rw [hj_eq]; exact le_trans (Finset.le_sup hkF) (le_max_right _ _)
    by_cases hjK : j ≤ K
    · refine Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj, hjK⟩, ?_⟩)
      have hjIcc := Finset.mem_Icc.mpr ⟨hj, hjK⟩
      split_ifs
      exact Finset.mem_sdiff.mpr ⟨hkj, fun hT ↦ hkS (hS_T j hjIcc hT)⟩
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_Icc.mpr ⟨by omega, hjJ⟩, hkj⟩)
  have hsum_F' : ∑ k ∈ F',
      ‖if k ∈ S_keep then (0 : ℝ) else a k‖ ^ ηt ≤ A + (1 - q_hi)⁻¹ * B_base := by
    have hsplit : ∑ k ∈ F', ‖if k ∈ S_keep then (0 : ℝ) else a k‖ ^ ηt =
        ∑ k ∈ F' \ S_keep, a k ^ ηt := by
      rw [← Finset.sum_sdiff (s₁ := F' ∩ S_keep) (s₂ := F') Finset.inter_subset_left]
      have hzero :
          ∑ k ∈ F' ∩ S_keep, ‖if k ∈ S_keep then (0 : ℝ) else a k‖ ^ ηt = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_inter.mp hk).2 h]
          simp [hηt.ne']
      have hsdiff : F' \ (F' ∩ S_keep) = F' \ S_keep := by ext k; simp
      rw [hzero, add_zero, hsdiff]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_sdiff.mp hk).2,
        Real.norm_of_nonneg (ha_nn k)]
    rw [hsplit]
    have hle1 : ∑ k ∈ F' \ S_keep, a k ^ ηt ≤
        ∑ j ∈ Finset.Icc (L + 1) K,
          (if hj : j ∈ Finset.Icc (L + 1) K then ∑ k ∈ hypLayer d j \ T_fn j hj, a k ^ ηt
          else 0) +
        ∑ j ∈ Finset.Icc (K + 1) J, ∑ k ∈ hypLayer d j, a k ^ ηt := by
      have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k ↦ a k ^ ηt) hF'_sub
        (fun k _ _ ↦ Real.rpow_nonneg (ha_nn k) _)
      have hunion : ∀ s₁ s₂ : Finset (Fin d → ℤ),
          ∑ k ∈ s₁ ∪ s₂, a k ^ ηt ≤
            (∑ k ∈ s₁, a k ^ ηt) + ∑ k ∈ s₂, a k ^ ηt := by
        intro s₁ s₂
        have hu := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := fun k ↦ a k ^ ηt)
        have hnn : 0 ≤ ∑ k ∈ s₁ ∩ s₂, a k ^ ηt :=
          Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (ha_nn k) _
        linarith
      have hbi_le : ∀ (I : Finset ℕ) (g : ℕ → Finset (Fin d → ℤ)),
          ∑ k ∈ I.biUnion g, a k ^ ηt ≤ ∑ j ∈ I, ∑ k ∈ g j, a k ^ ηt := by
        intro I g
        induction I using Finset.induction_on with
        | empty => simp
        | @insert j I hj ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert hj]
          exact (hunion _ _).trans (add_le_add le_rfl ih)
      refine hs.trans ((hunion _ _).trans (add_le_add ?_ (hbi_le _ _)))
      refine (hbi_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      split_ifs; exact le_rfl
    have hhi_bd : ∑ j ∈ Finset.Icc (K + 1) J, ∑ k ∈ hypLayer d j, a k ^ ηt ≤
        (1 - q_hi)⁻¹ * B_base := by
      calc ∑ j ∈ Finset.Icc (K + 1) J, ∑ k ∈ hypLayer d j, a k ^ ηt
          ≤ ∑ j ∈ Finset.Icc (K + 1) J, B_base * q_hi ^ (j - (K + 1) : ℕ) :=
            Finset.sum_le_sum fun j hj ↦ hterm_hi j (Finset.mem_Icc.mp hj).1
        _ = B_base * ∑ j ∈ Finset.Icc (K + 1) J, q_hi ^ (j - (K + 1) : ℕ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ B_base * (1 - q_hi)⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ hB_nn
            have hIcc : Finset.Icc (K + 1) J = Finset.Ico (K + 1) (J + 1) := by
              ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
            rw [hIcc, Finset.sum_Ico_eq_sum_range]
            calc ∑ u ∈ Finset.range (J + 1 - (K + 1)), q_hi ^ (K + 1 + u - (K + 1))
                = ∑ u ∈ Finset.range (J + 1 - (K + 1)), q_hi ^ u := by
                  refine Finset.sum_congr rfl fun u _ ↦ ?_; congr 1; omega
              _ ≤ ∑' u : ℕ, q_hi ^ u :=
                  Summable.sum_le_tsum _ (fun _ _ ↦ by positivity)
                    (summable_geometric_of_lt_one hq_hi0.le hq_hi1)
              _ = (1 - q_hi)⁻¹ := tsum_geometric_of_lt_one hq_hi0.le hq_hi1
        _ = (1 - q_hi)⁻¹ * B_base := mul_comm _ _
    exact hle1.trans (add_le_add hmid_bd hhi_bd)
  have hsum_enorm : (∑ k ∈ F', ‖if k ∈ S_keep then (0 : ℝ) else a k‖ₑ ^ ηt) =
      ENNReal.ofReal (∑ k ∈ F', ‖if k ∈ S_keep then (0 : ℝ) else a k‖ ^ ηt) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hηt.le,
      Real.norm_eq_abs]
  rw [hsum_enorm]
  exact ENNReal.ofReal_le_ofReal hsum_F'

private theorem eLpNorm_sdiff_fin_le {d L K : ℕ} {η : ℝ≥0∞}
    (hη : 0 < η) (hηtop : η ≠ ⊤) (hL1 : 1 ≤ L)
    {r θt δ C_rd C_L_fac tail_scale C_tot : ℝ}
    (hr : 0 < r) (hθt : 0 < θt) (hθηt : θt ≤ η.toReal)
    (hδ_fin : δ = 1 / θt - 1 / η.toReal)
    (hCrd_pos : 0 < C_rd)
    (hC_eq : C_tot = (2 : ℝ) ^ (1 / η.toReal) * C_rd *
      ((((1 - (2 : ℝ) ^ (-r * η.toReal / 2))⁻¹) ^ (1 / η.toReal)) * C_L_fac +
        ((1 - (2 : ℝ) ^ (-r * η.toReal))⁻¹) ^ (1 / η.toReal)))
    (a : (Fin d → ℤ) → ℝ) (ha_nn : ∀ k, 0 ≤ a k)
    (m_fn : ℕ → ℕ)
    (T_fn : ∀ j ∈ Finset.Icc (L + 1) K, Finset (Fin d → ℤ))
    (S_keep : Finset (Fin d → ℤ))
    (hS_hc : hypCross d L ⊆ S_keep)
    (hS_T : ∀ j (hj : j ∈ Finset.Icc (L + 1) K), T_fn j hj ⊆ S_keep)
    (hlt_layer : ∀ j : ℕ,
      (∑ k ∈ hypLayer d j, a k ^ θt) ^ (1 / θt) ≤ C_rd * (2 : ℝ) ^ (-r * (j : ℝ)))
    (hm_exp_bd : ∀ j ∈ Finset.Icc (L + 1) K,
      (m_fn j : ℝ) ^ (-δ) * (2 : ℝ) ^ (-r * (j : ℝ)) ≤
        (2 : ℝ) ^ (-(r + δ) * (L : ℝ)) * (L : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ)) *
          (2 : ℝ) ^ (-((j : ℝ) - (L : ℝ)) * (r / 2)))
    (hT_fin : ∀ j (hj : j ∈ Finset.Icc (L + 1) K),
      (∑ k ∈ hypLayer d j \ T_fn j hj, a k ^ η.toReal) ^ (1 / η.toReal) ≤
        (m_fn j : ℝ) ^ (1 / η.toReal - 1 / θt) *
          (∑ i ∈ hypLayer d j, a i ^ θt) ^ (1 / θt))
    (hL_scale : (2 : ℝ) ^ (-(r + δ) * (L : ℝ)) * (L : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ)) ≤
      C_L_fac * tail_scale)
    (hK_scale : (2 : ℝ) ^ (-r * (K : ℝ)) ≤ tail_scale) :
    eLpNorm (fun k : Fin d → ℤ ↦ if k ∈ S_keep then (0 : ℝ) else a k) η Measure.count ≤
      ENNReal.ofReal (C_tot * tail_scale) := by
  have hηt : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηtop
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL1
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hη.ne' hηtop
    (measurable_of_countable _).aestronglyMeasurable, lintegral_count, tsum_eq_iSup_sum]
  set M_L : ℝ := (2 : ℝ) ^ (-(r + δ) * (L : ℝ)) * (L : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ))
  have hM_L_pos : 0 < M_L := by positivity
  set q_mid : ℝ := (2 : ℝ) ^ (-r * η.toReal / 2)
  have hq_mid0 : 0 < q_mid := by positivity
  have hq_mid1 : q_mid < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [mul_pos hr hηt])
  set q_hi : ℝ := (2 : ℝ) ^ (-r * η.toReal)
  have hq_hi0 : 0 < q_hi := by positivity
  have hq_hi1 : q_hi < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [mul_pos hr hηt])
  have hmid_bd : ∑ j ∈ Finset.Icc (L + 1) K,
      (if hj : j ∈ Finset.Icc (L + 1) K then
        ∑ k ∈ hypLayer d j \ T_fn j hj, a k ^ η.toReal
      else 0) ≤ (1 - q_mid)⁻¹ * (C_rd * M_L) ^ η.toReal := by
    have hterm_j (j : ℕ) (hj : j ∈ Finset.Icc (L + 1) K) :
        (if hj : j ∈ Finset.Icc (L + 1) K then
          ∑ k ∈ hypLayer d j \ T_fn j hj, a k ^ η.toReal
        else 0) ≤ (C_rd * M_L) ^ η.toReal * q_mid ^ (j - (L + 1) : ℕ) := by
      split_ifs
      have hst_j := hT_fin j hj
      have h1 : (∑ k ∈ hypLayer d j \ T_fn j hj, a k ^ η.toReal) ^ (1 / η.toReal) ≤
          (C_rd * M_L) * (2 : ℝ) ^ (-((j : ℝ) - (L : ℝ)) * (r / 2)) := by
        calc (∑ k ∈ hypLayer d j \ T_fn j hj, a k ^ η.toReal) ^ (1 / η.toReal)
            ≤ (m_fn j : ℝ) ^ (1 / η.toReal - 1 / θt) *
                (C_rd * (2 : ℝ) ^ (-r * (j : ℝ))) :=
              hst_j.trans (mul_le_mul_of_nonneg_left (hlt_layer j) (by positivity))
          _ = C_rd * ((m_fn j : ℝ) ^ (-δ) * (2 : ℝ) ^ (-r * (j : ℝ))) := by
              rw [hδ_fin, show -(1 / θt - 1 / η.toReal) = 1 / η.toReal - 1 / θt by ring]; ring
          _ ≤ C_rd * (M_L * (2 : ℝ) ^ (-((j : ℝ) - (L : ℝ)) * (r / 2))) :=
              mul_le_mul_of_nonneg_left (hm_exp_bd j hj) hCrd_pos.le
          _ = (C_rd * M_L) * (2 : ℝ) ^ (-((j : ℝ) - (L : ℝ)) * (r / 2)) := by ring
      have hsum_nn : 0 ≤ ∑ k ∈ hypLayer d j \ T_fn j hj, a k ^ η.toReal :=
        Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (ha_nn k) _
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn _) h1 hηt.le
      rw [← Real.rpow_mul hsum_nn, one_div_mul_cancel hηt.ne', Real.rpow_one,
        Real.mul_rpow (by positivity) (by positivity)] at h2
      refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hjL : L + 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [← Real.rpow_mul zero_le_two, ← Real.rpow_natCast q_mid,
        show q_mid = (2 : ℝ) ^ (-r * η.toReal / 2) from rfl, ← Real.rpow_mul zero_le_two]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have hsub : ((j - (L + 1) : ℕ) : ℝ) = (j : ℝ) - (L : ℝ) - 1 := by
        rw [Nat.cast_sub hjL, Nat.cast_add, Nat.cast_one]; ring
      rw [hsub, show -((j : ℝ) - (L : ℝ)) * (r / 2) * η.toReal =
        -r * η.toReal / 2 * ((j : ℝ) - (L : ℝ) - 1) - r * η.toReal / 2 by ring]
      linarith [show 0 ≤ r * η.toReal / 2 by positivity]
    calc ∑ j ∈ Finset.Icc (L + 1) K, _
        ≤ ∑ j ∈ Finset.Icc (L + 1) K,
            (C_rd * M_L) ^ η.toReal * q_mid ^ (j - (L + 1) : ℕ) :=
          Finset.sum_le_sum hterm_j
      _ = (C_rd * M_L) ^ η.toReal * ∑ j ∈ Finset.Icc (L + 1) K, q_mid ^ (j - (L + 1) : ℕ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (C_rd * M_L) ^ η.toReal * (1 - q_mid)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hIcc : Finset.Icc (L + 1) K = Finset.Ico (L + 1) (K + 1) := by
            ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
          rw [hIcc, Finset.sum_Ico_eq_sum_range]
          calc ∑ u ∈ Finset.range (K + 1 - (L + 1)), q_mid ^ (L + 1 + u - (L + 1))
              = ∑ u ∈ Finset.range (K + 1 - (L + 1)), q_mid ^ u := by
                refine Finset.sum_congr rfl fun u _ ↦ ?_; congr 1; omega
            _ ≤ ∑' u : ℕ, q_mid ^ u :=
                Summable.sum_le_tsum _ (fun _ _ ↦ by positivity)
                  (summable_geometric_of_lt_one hq_mid0.le hq_mid1)
            _ = (1 - q_mid)⁻¹ := tsum_geometric_of_lt_one hq_mid0.le hq_mid1
      _ = (1 - q_mid)⁻¹ * (C_rd * M_L) ^ η.toReal := mul_comm _ _
  have hterm_hi (j : ℕ) (hjK : K + 1 ≤ j) :
      ∑ k ∈ hypLayer d j, a k ^ η.toReal ≤
        (C_rd * (2 : ℝ) ^ (-r * (K : ℝ))) ^ η.toReal * q_hi ^ (j - (K + 1) : ℕ) := by
    have h1 := ltheta_sum_rpow_le (hypLayer d j) (fun k ↦ (a k : ℂ)) hθt hθηt
    have h1' : (∑ k ∈ hypLayer d j, a k ^ η.toReal) ^ (1 / η.toReal) ≤
        (∑ k ∈ hypLayer d j, a k ^ θt) ^ (1 / θt) := by
      simpa only [Complex.norm_real, Real.norm_of_nonneg (ha_nn _)] using h1
    have h2 := h1'.trans (hlt_layer j)
    have hsum_nn : 0 ≤ ∑ k ∈ hypLayer d j, a k ^ η.toReal :=
      Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (ha_nn k) _
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn _) h2 hηt.le
    rw [← Real.rpow_mul hsum_nn, one_div_mul_cancel hηt.ne', Real.rpow_one,
      Real.mul_rpow hCrd_pos.le (by positivity)] at h3
    rw [Real.mul_rpow hCrd_pos.le (by positivity), mul_assoc]
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast q_hi,
      show q_hi = (2 : ℝ) ^ (-r * η.toReal) from rfl, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have hsub : ((j - (K + 1) : ℕ) : ℝ) = (j : ℝ) - (K : ℝ) - 1 := by
      rw [Nat.cast_sub hjK, Nat.cast_add, Nat.cast_one]; ring
    rw [hsub, show -r * (K : ℝ) * η.toReal + -r * η.toReal * ((j : ℝ) - (K : ℝ) - 1) =
      -r * (j : ℝ) * η.toReal + r * η.toReal by ring]
    linarith [mul_pos hr hηt]
  have hsup_le := eLpNorm_sdiff_keep_le hηt a ha_nn T_fn S_keep hS_hc hS_T
    hq_hi0 hq_hi1 (by positivity) hmid_bd hterm_hi
  have hA_nn : 0 ≤ (1 - q_mid)⁻¹ * (C_rd * M_L) ^ η.toReal :=
    mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hq_mid1.le)) (by positivity)
  have hB_nn : 0 ≤ (1 - q_hi)⁻¹ * (C_rd * (2 : ℝ) ^ (-r * (K : ℝ))) ^ η.toReal :=
    mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hq_hi1.le)) (by positivity)
  have h1_eta : ((1 - q_mid)⁻¹ * (C_rd * M_L) ^ η.toReal +
        (1 - q_hi)⁻¹ * (C_rd * (2 : ℝ) ^ (-r * (K : ℝ))) ^ η.toReal) ^ (1 / η.toReal) ≤
      C_tot * tail_scale := by
    have hadd_le : (1 - q_mid)⁻¹ * (C_rd * M_L) ^ η.toReal +
        (1 - q_hi)⁻¹ * (C_rd * (2 : ℝ) ^ (-r * (K : ℝ))) ^ η.toReal ≤
        2 * max ((1 - q_mid)⁻¹ * (C_rd * M_L) ^ η.toReal)
          ((1 - q_hi)⁻¹ * (C_rd * (2 : ℝ) ^ (-r * (K : ℝ))) ^ η.toReal) := by
      have := le_max_left ((1 - q_mid)⁻¹ * (C_rd * M_L) ^ η.toReal)
        ((1 - q_hi)⁻¹ * (C_rd * (2 : ℝ) ^ (-r * (K : ℝ))) ^ η.toReal)
      have := le_max_right ((1 - q_mid)⁻¹ * (C_rd * M_L) ^ η.toReal)
        ((1 - q_hi)⁻¹ * (C_rd * (2 : ℝ) ^ (-r * (K : ℝ))) ^ η.toReal)
      linarith
    have hrp := Real.rpow_le_rpow (add_nonneg hA_nn hB_nn) hadd_le
      (by positivity : 0 ≤ 1 / η.toReal)
    rw [Real.mul_rpow zero_le_two (le_max_of_le_left hA_nn)] at hrp
    have hmax_le : (max ((1 - q_mid)⁻¹ * (C_rd * M_L) ^ η.toReal)
        ((1 - q_hi)⁻¹ * (C_rd * (2 : ℝ) ^ (-r * (K : ℝ))) ^ η.toReal)) ^ (1 / η.toReal) ≤
        (((1 - q_mid)⁻¹) ^ (1 / η.toReal) * (C_rd * M_L) +
          ((1 - q_hi)⁻¹) ^ (1 / η.toReal) * (C_rd * (2 : ℝ) ^ (-r * (K : ℝ)))) := by
      have h1 : ((1 - q_mid)⁻¹ * (C_rd * M_L) ^ η.toReal) ^ (1 / η.toReal) =
          ((1 - q_mid)⁻¹) ^ (1 / η.toReal) * (C_rd * M_L) := by
        rw [Real.mul_rpow (inv_nonneg.mpr (sub_nonneg.mpr hq_mid1.le)) (by positivity),
          ← Real.rpow_mul (by positivity), mul_one_div_cancel hηt.ne', Real.rpow_one]
      have h2 :
          ((1 - q_hi)⁻¹ * (C_rd * (2 : ℝ) ^ (-r * (K : ℝ))) ^ η.toReal) ^ (1 / η.toReal) =
            ((1 - q_hi)⁻¹) ^ (1 / η.toReal) * (C_rd * (2 : ℝ) ^ (-r * (K : ℝ))) := by
        rw [Real.mul_rpow (inv_nonneg.mpr (sub_nonneg.mpr hq_hi1.le)) (by positivity),
          ← Real.rpow_mul (by positivity), mul_one_div_cancel hηt.ne', Real.rpow_one]
      rcases le_total ((1 - q_mid)⁻¹ * (C_rd * M_L) ^ η.toReal)
          ((1 - q_hi)⁻¹ * (C_rd * (2 : ℝ) ^ (-r * (K : ℝ))) ^ η.toReal) with hle | hle
      · rw [max_eq_right hle, h2]
        linarith [show 0 ≤ ((1 - q_mid)⁻¹) ^ (1 / η.toReal) * (C_rd * M_L) by
          exact mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hq_mid1.le)) _)
            (by positivity)]
      · rw [max_eq_left hle, h1]
        linarith [show 0 ≤ ((1 - q_hi)⁻¹) ^ (1 / η.toReal) *
            (C_rd * (2 : ℝ) ^ (-r * (K : ℝ))) by
          exact mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hq_hi1.le)) _)
            (by positivity)]
    refine hrp.trans ((mul_le_mul_of_nonneg_left hmax_le (Real.rpow_nonneg zero_le_two _)).trans ?_)
    calc (2 : ℝ) ^ (1 / η.toReal) *
          (((1 - q_mid)⁻¹) ^ (1 / η.toReal) * (C_rd * M_L) +
            ((1 - q_hi)⁻¹) ^ (1 / η.toReal) * (C_rd * (2 : ℝ) ^ (-r * (K : ℝ))))
        = (2 : ℝ) ^ (1 / η.toReal) * C_rd *
            (((1 - q_mid)⁻¹) ^ (1 / η.toReal) * M_L +
              ((1 - q_hi)⁻¹) ^ (1 / η.toReal) * (2 : ℝ) ^ (-r * (K : ℝ))) := by ring
      _ ≤ (2 : ℝ) ^ (1 / η.toReal) * C_rd *
            (((1 - q_mid)⁻¹) ^ (1 / η.toReal) * (C_L_fac * tail_scale) +
              ((1 - q_hi)⁻¹) ^ (1 / η.toReal) * tail_scale) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · exact mul_le_mul_of_nonneg_left hL_scale
              (Real.rpow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hq_mid1.le)) _)
          · exact mul_le_mul_of_nonneg_left hK_scale
              (Real.rpow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hq_hi1.le)) _)
      _ = C_tot * tail_scale := by rw [hC_eq]; ring
  refine (ENNReal.rpow_le_rpow hsup_le (by positivity : 0 ≤ 1 / η.toReal)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (add_nonneg hA_nn hB_nn) (by positivity)]
  exact ENNReal.ofReal_le_ofReal h1_eta

private theorem bestMTerm_wiener_upper_lt_eta {d : ℕ} (hd : 1 ≤ d) {r : ℝ}
    {θ η : ℝ≥0∞} (hθ : 0 < θ) (hη : 0 < η) (hθη : θ < η) (hr : 0 < r)
    (hEmb0 : HasWeightedEmbedding θ η (r - 0)) :
    AsympLe
      (fun m ↦ (eBestMTermWienerTo d r hθ hη hEmb0 m).toReal)
      (fun m ↦ (m : ℝ) ^ (PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ -
        r) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := by
  have hθtop : θ ≠ ⊤ := (lt_of_lt_of_le hθη le_top).ne
  have hθt : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθtop
  let δ : ℝ := PaperLib.NormedSpace.invExponent θ - PaperLib.NormedSpace.invExponent η
  have hδ : 0 < δ := by
    dsimp [δ]
    by_cases hηtop : η = ⊤
    · subst hηtop
      rw [PaperLib.NormedSpace.invExponent_top, PaperLib.NormedSpace.invExponent_of_ne_top hθtop,
        sub_zero]
      positivity
    · rw [PaperLib.NormedSpace.invExponent_of_ne_top hθtop,
      PaperLib.NormedSpace.invExponent_of_ne_top hηtop]
      have hlt : θ.toReal < η.toReal := ENNReal.toReal_strict_mono hηtop hθη
      exact sub_pos.mpr (one_div_lt_one_div_of_lt hθt hlt)
  let κ : ℝ := 1 + r / (2 * δ)
  have hκ1 : 1 < κ := by dsimp [κ]; linarith [show 0 < r / (2 * δ) by positivity]
  let ρ : ℝ := (2 : ℝ) ^ (1 - κ)
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  obtain ⟨C_geo_mid, hC_geo_pos, hC_geo_eq⟩ : ∃ C > 0,
      C = ρ * (2 : ℝ) ^ ((d - 1 : ℕ) : ℝ) *
        max (∑' u : ℕ, ρ ^ u * ((u + 1 : ℕ) : ℝ) ^ ((d - 1 : ℕ) : ℝ)) 1 :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_lc, hC_lc, hlc_u⟩ := layerCard_upper_bound hd
  obtain ⟨Ca_u, hCa_u, na_u, hna_u⟩ := (asympLe_iff _ _).mp
    ((asympEq_iff _ _).mp (rpow_invLayerIndex_asymp d hd (-1))).1
  obtain ⟨Cd_u, hCd_u, nd_u, hnd_u⟩ := (asympLe_iff _ _).mp
    ((asympEq_iff _ _).mp (invLayerIndex_rpow_asymp d hd ((d - 1 : ℕ) : ℝ))).1
  obtain ⟨C_rL, hCrL, nrL, hnrL⟩ := (asympLe_iff _ _).mp
    ((asympEq_iff _ _).mp (rpow_invLayerIndex_asymp d hd (r + δ))).1
  obtain ⟨C_dL, hCdL, ndL, hndL⟩ := (asympLe_iff _ _).mp
    ((asympEq_iff _ _).mp (invLayerIndex_rpow_asymp d hd (-δ * ((d - 1 : ℕ) : ℝ)))).1
  obtain ⟨n₀, hn₀⟩ := invLayerIndex_bounds d hd
  obtain ⟨C_pack, hC_pack_pos, hC_pack_eq⟩ : ∃ C > 0,
      C = (2 * C_lc + C_geo_mid) * (Ca_u * Cd_u) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (Real.logb 2 (4 * C_pack) + 1)
  have h2k0 : 4 * C_pack ≤ (2 : ℝ) ^ (k₀ : ℕ) := by
    have h1 : Real.logb 2 (4 * C_pack) < (k₀ : ℝ) := by linarith
    have h4C_pos : 0 < 4 * C_pack := by positivity
    have h2 : 4 * C_pack < (2 : ℝ) ^ (k₀ : ℝ) := by
      rw [← Real.rpow_logb two_pos (by norm_num) h4C_pos]
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two h1
    simpa [Real.rpow_natCast] using h2.le
  let A_K : ℝ := (r + δ) / r
  have hAK_ge1 : 1 ≤ A_K := by dsimp [A_K]; rw [le_div_iff₀ hr]; linarith
  obtain ⟨n_lin, hn_lin⟩ := exists_nat_gt (8 * (A_K + 4))
  let N_star : ℕ := max (max (max n₀ na_u) (max nd_u nrL)) (max ndL 4)
  let m₀ : ℕ := max (2 ^ (max (N_star + k₀) n_lin)) 16
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨C_L_fac, hCL_pos, hCL_eq⟩ : ∃ C > 0,
      C = C_rL * C_dL * (2 : ℝ) ^ (((k₀ + 1 : ℕ) : ℝ) * (r + δ)) *
        (Real.log 2) ^ (-((d - 1 : ℕ) : ℝ) * r) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_rd, hCrd_pos, hCrd_eq⟩ : ∃ C > 0, C = (2 : ℝ) ^ (r * (d : ℝ)) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_tot, hC_tot_pos, hC_tot_top, hC_tot_fin⟩ : ∃ C > 0,
      (η = ⊤ → C = C_rd * max C_L_fac 1) ∧
      (∀ (hηtop : η ≠ ⊤), C = (2 : ℝ) ^ (1 / η.toReal) * C_rd *
        ((((1 - (2 : ℝ) ^ (-r * η.toReal / 2))⁻¹) ^ (1 / η.toReal)) * C_L_fac +
          ((1 - (2 : ℝ) ^ (-r * η.toReal))⁻¹) ^ (1 / η.toReal))) := by
    refine ⟨if hηtop : η = ⊤ then C_rd * max C_L_fac 1
      else (2 : ℝ) ^ (1 / η.toReal) * C_rd *
        ((((1 - (2 : ℝ) ^ (-r * η.toReal / 2))⁻¹) ^ (1 / η.toReal)) * C_L_fac +
          ((1 - (2 : ℝ) ^ (-r * η.toReal))⁻¹) ^ (1 / η.toReal)), ?_, ?_, ?_⟩
    · split_ifs with hηtop
      · positivity
      · have hηt : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηtop
        have hq1 : (2 : ℝ) ^ (-r * η.toReal / 2) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [mul_pos hr hηt])
        have hq2 : (2 : ℝ) ^ (-r * η.toReal) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [mul_pos hr hηt])
        have h1 : 0 < 1 - (2 : ℝ) ^ (-r * η.toReal / 2) := sub_pos.mpr hq1
        have h2 : 0 < 1 - (2 : ℝ) ^ (-r * η.toReal) := sub_pos.mpr hq2
        positivity
    · intro hηtop; simp [hηtop]
    · intro hηtop; simp [hηtop]
  refine (asympLe_iff _ _).mpr ⟨C_tot, hC_tot_pos, m₀, fun m hm ↦ ?_⟩
  have hm16 : 16 ≤ m := le_trans (le_max_right _ _) hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlog_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlog_ge1 : 1 ≤ Real.log m := by
    have hhalf_exp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h := Real.add_one_le_exp (-1 / 2 : ℝ)
      have hpos : (0 : ℝ) < Real.exp (-1 / 2 : ℝ) := Real.exp_pos _
      rw [show (1 / 2 : ℝ) = -(-1 / 2 : ℝ) by ring, Real.exp_neg]
      rw [show (-1 / 2 : ℝ) + 1 = (2 : ℝ)⁻¹ by norm_num] at h
      exact inv_le_of_inv_le₀ (by norm_num) (by simpa using h)
    have hhalf_log : (1 / 2 : ℝ) ≤ Real.log 2 := by
      calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
        _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hhalf_exp
    have h16 : (2 : ℝ) ^ 4 ≤ m := by exact_mod_cast hm16
    calc (1 : ℝ) ≤ 4 * (1 / 2 : ℝ) := by norm_num
      _ ≤ 4 * Real.log 2 := by linarith
      _ = Real.log ((2 : ℝ) ^ 4) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log m := Real.log_le_log (by positivity) h16
  have hm_pow : 2 ^ (max (N_star + k₀) n_lin) ≤ m := le_trans (le_max_left _ _) hm
  have hlog_m_ge : max (N_star + k₀) n_lin ≤ Nat.log 2 m :=
    Nat.le_log_of_pow_le one_lt_two hm_pow
  let n : ℕ := Nat.log 2 m - k₀
  have hn_N : N_star ≤ n := by omega
  have hn₀_le : n₀ ≤ n := by dsimp [N_star] at hn_N; omega
  have hnau_le : na_u ≤ n := by dsimp [N_star] at hn_N; omega
  have hndu_le : nd_u ≤ n := by dsimp [N_star] at hn_N; omega
  have hnrL_le : nrL ≤ n := by dsimp [N_star] at hn_N; omega
  have hndL_le : ndL ≤ n := by dsimp [N_star] at hn_N; omega
  set L : ℕ := invLayerIndex d n
  have hL1 : 1 ≤ L := (hn₀ n hn₀_le).1
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hL_le_n : L ≤ n := by exact_mod_cast (hn₀ n hn₀_le).2.2.2.2.1
  have hn_pos : (0 : ℝ) < n := by linarith [(hn₀ n hn₀_le).2.2.2.2.2]
  let K : ℕ := Nat.ceil (A_K * ((Nat.log 2 m + 1 : ℕ) : ℝ) + 1)
  have hKL : L + 1 ≤ K := by
    have h1 : ((L + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 m + 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : L + 1 ≤ Nat.log 2 m + 2)
    have h2 :
        ((Nat.log 2 m + 1 : ℕ) : ℝ) + 1 ≤ A_K * ((Nat.log 2 m + 1 : ℕ) : ℝ) + 1 := by
      nlinarith [hAK_ge1, show (0 : ℝ) ≤ (Nat.log 2 m + 1 : ℕ) by positivity]
    exact Nat.cast_le.mp ((h1.trans h2).trans (Nat.le_ceil _))
  let m_fn : ℕ → ℕ := fun j ↦
    Nat.ceil ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (((L : ℝ) - (j : ℝ)) * κ) *
      (j : ℝ) ^ ((d - 1 : ℕ) : ℝ))
  have hm_fn_ge1 : ∀ j : ℕ, L + 1 ≤ j → 1 ≤ m_fn j := fun j hj ↦ by
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
    exact Nat.ceil_pos.mpr (by positivity)
  have h2n_le : (2 : ℝ) ^ (k₀ : ℝ) * (2 : ℝ) ^ (n : ℝ) ≤ m := by
    have hpow : 2 ^ (n + k₀) ≤ m := by
      have : n + k₀ ≤ Nat.log 2 m := by omega
      exact (Nat.pow_le_pow_right (by norm_num) this).trans (Nat.pow_log_le_self 2 (by omega))
    have hpow_r : (2 : ℝ) ^ (n + k₀ : ℕ) ≤ m := by exact_mod_cast hpow
    rw [← Real.rpow_natCast, Nat.cast_add, Real.rpow_add two_pos] at hpow_r
    linarith
  have h2L_le :
      (2 : ℝ) ^ (L : ℝ) * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) ≤
        (Ca_u * Cd_u) * (2 : ℝ) ^ (n : ℝ) := by
    have hA :
        (2 : ℝ) ^ (L : ℝ) ≤
          Ca_u * ((2 : ℝ) ^ (n : ℝ) * (n : ℝ) ^ (-((d - 1 : ℕ) : ℝ))) := by
      simpa [L, Real.rpow_natCast, Real.rpow_neg hn_pos.le] using hna_u n hnau_le
    have hB : (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) ≤ Cd_u * (n : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by
      simpa [L] using hnd_u n hndu_le
    calc (2 : ℝ) ^ (L : ℝ) * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ)
        ≤ (Ca_u * ((2 : ℝ) ^ (n : ℝ) * (n : ℝ) ^ (-((d - 1 : ℕ) : ℝ)))) *
            (Cd_u * (n : ℝ) ^ ((d - 1 : ℕ) : ℝ)) :=
          mul_le_mul hA hB (by positivity) (by positivity)
      _ = (Ca_u * Cd_u) * (2 : ℝ) ^ (n : ℝ) *
            ((n : ℝ) ^ (-((d - 1 : ℕ) : ℝ)) * (n : ℝ) ^ ((d - 1 : ℕ) : ℝ)) := by ring
      _ = (Ca_u * Cd_u) * (2 : ℝ) ^ (n : ℝ) := by
          rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  have hmid_sum_le : (∑ j ∈ Finset.Icc (L + 1) K, (m_fn j : ℝ)) ≤
      C_geo_mid * (2 : ℝ) ^ (L : ℝ) * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) + (K : ℝ) := by
    have hterm : ∀ j ∈ Finset.Icc (L + 1) K, (m_fn j : ℝ) ≤
        (2 : ℝ) ^ (κ * (L : ℝ)) *
          (ρ ^ (j : ℝ) * (j : ℝ) ^ ((d - 1 : ℕ) : ℝ)) + 1 := by
      intro j _
      have hceil : (m_fn j : ℝ) ≤
          (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (((L : ℝ) - (j : ℝ)) * κ) *
            (j : ℝ) ^ ((d - 1 : ℕ) : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      refine hceil.trans_eq ?_
      have h2eq : (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (((L : ℝ) - (j : ℝ)) * κ) =
          (2 : ℝ) ^ (κ * (L : ℝ)) * ρ ^ (j : ℝ) := by
        dsimp [ρ]
        rw [← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1; ring
      rw [h2eq]; ring
    have hsum1 : ∑ j ∈ Finset.Icc (L + 1) K, (m_fn j : ℝ) ≤
        (2 : ℝ) ^ (κ * (L : ℝ)) *
          (∑ j ∈ Finset.Icc (L + 1) K, ρ ^ (j : ℝ) * (j : ℝ) ^ ((d - 1 : ℕ) : ℝ)) +
          (K : ℝ) := by
      calc ∑ j ∈ Finset.Icc (L + 1) K, (m_fn j : ℝ)
          ≤ ∑ j ∈ Finset.Icc (L + 1) K,
              ((2 : ℝ) ^ (κ * (L : ℝ)) *
                (ρ ^ (j : ℝ) * (j : ℝ) ^ ((d - 1 : ℕ) : ℝ)) + 1) :=
            Finset.sum_le_sum hterm
        _ = (2 : ℝ) ^ (κ * (L : ℝ)) *
              (∑ j ∈ Finset.Icc (L + 1) K, ρ ^ (j : ℝ) * (j : ℝ) ^ ((d - 1 : ℕ) : ℝ)) +
              ∑ _j ∈ Finset.Icc (L + 1) K, (1 : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ (2 : ℝ) ^ (κ * (L : ℝ)) *
              (∑ j ∈ Finset.Icc (L + 1) K, ρ ^ (j : ℝ) * (j : ℝ) ^ ((d - 1 : ℕ) : ℝ)) +
              (K : ℝ) := by
            refine add_le_add (le_refl _) ?_
            simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
            exact_mod_cast (by omega : K + 1 - (L + 1) ≤ K)
    have hgeo := sum_geom_mul_rpow_Icc hρ0 hρ1 le_rfl
      (by positivity : 0 ≤ ((d - 1 : ℕ) : ℝ)) L K hL1
    simp only [Real.rpow_zero, one_mul, zero_add] at hgeo
    rw [← hC_geo_eq] at hgeo
    have h2L_eq : (2 : ℝ) ^ (κ * (L : ℝ)) * ρ ^ (L : ℝ) = (2 : ℝ) ^ (L : ℝ) := by
      dsimp [ρ]
      rw [← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
      congr 1; ring
    calc ∑ j ∈ Finset.Icc (L + 1) K, (m_fn j : ℝ)
        ≤ (2 : ℝ) ^ (κ * (L : ℝ)) *
            (∑ j ∈ Finset.Icc (L + 1) K, ρ ^ (j : ℝ) * (j : ℝ) ^ ((d - 1 : ℕ) : ℝ)) +
            (K : ℝ) :=
          hsum1
      _ ≤ (2 : ℝ) ^ (κ * (L : ℝ)) *
            (C_geo_mid * (ρ ^ (L : ℝ) * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ))) + (K : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hgeo (Real.rpow_nonneg zero_le_two _))
            (le_refl (K : ℝ))
      _ = C_geo_mid * ((2 : ℝ) ^ (κ * (L : ℝ)) * ρ ^ (L : ℝ)) *
            (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) + (K : ℝ) := by ring
      _ = C_geo_mid * (2 : ℝ) ^ (L : ℝ) * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) + (K : ℝ) := by
          rw [h2L_eq]
  have hK_le_m4 : (K : ℝ) ≤ (m : ℝ) / 4 := by
    have hN_log : n_lin ≤ Nat.log 2 m := le_trans (le_max_right _ _) hlog_m_ge
    have hu_sq : ∀ u : ℕ, 4 ≤ u → u * u ≤ 2 ^ u := by
      intro u hu
      induction u, hu using Nat.le_induction with
      | base => norm_num
      | succ u hu ih =>
        have hstep : (u + 1) * (u + 1) ≤ 2 * (u * u) := by nlinarith
        rw [pow_succ']
        exact hstep.trans (Nat.mul_le_mul_left 2 ih)
    have hlog4 : 4 ≤ Nat.log 2 m := Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 4 ≤ m)
    have h2log : ((Nat.log 2 m : ℝ) * (Nat.log 2 m : ℝ)) ≤ (m : ℝ) := by
      have h1 : Nat.log 2 m * Nat.log 2 m ≤ m :=
        (hu_sq _ hlog4).trans (Nat.pow_log_le_self 2 (by omega))
      exact_mod_cast h1
    have hK_bd : (K : ℝ) ≤ (2 * (A_K + 4)) * (Nat.log 2 m : ℝ) := by
      have hceil : (K : ℝ) ≤ A_K * ((Nat.log 2 m + 1 : ℕ) : ℝ) + 2 :=
        (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
      have hlog_r : (1 : ℝ) ≤ Nat.log 2 m := by exact_mod_cast (by omega : 1 ≤ Nat.log 2 m)
      have hA_nonneg : 0 ≤ A_K := by positivity
      calc (K : ℝ) ≤ A_K * ((Nat.log 2 m : ℝ) + 1) + 2 := by push_cast at hceil; linarith
        _ ≤ A_K * (2 * (Nat.log 2 m : ℝ)) + 2 * (Nat.log 2 m : ℝ) := by
            have h_add : (Nat.log 2 m : ℝ) + 1 ≤ 2 * (Nat.log 2 m : ℝ) := by linarith
            have h_two : (2 : ℝ) ≤ 2 * (Nat.log 2 m : ℝ) := by linarith
            exact add_le_add (mul_le_mul_of_nonneg_left h_add hA_nonneg) h_two
        _ ≤ (2 * (A_K + 4)) * (Nat.log 2 m : ℝ) := by
            have hle :
                (2 * A_K + 2) * (Nat.log 2 m : ℝ) ≤
                  (2 * (A_K + 4)) * (Nat.log 2 m : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            linarith
    have h8 : 8 * (A_K + 4) < (Nat.log 2 m : ℝ) :=
      lt_of_lt_of_le hn_lin (by exact_mod_cast hN_log)
    have hlog_nn : (0 : ℝ) ≤ Nat.log 2 m := by positivity
    calc (K : ℝ) ≤ (2 * (A_K + 4)) * (Nat.log 2 m : ℝ) := hK_bd
      _ = ((8 * (A_K + 4)) * (Nat.log 2 m : ℝ)) / 4 := by ring
      _ ≤ ((Nat.log 2 m : ℝ) * (Nat.log 2 m : ℝ)) / 4 := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h8.le hlog_nn)
            (by norm_num)
      _ ≤ (m : ℝ) / 4 := div_le_div_of_nonneg_right h2log (by norm_num)
  have hbudget : (hypCross d L).card + ∑ j ∈ Finset.Icc (L + 1) K, m_fn j ≤ m := by
    have h1 : ((hypCross d L).card : ℝ) ≤ 2 * (layerCard d L : ℝ) := by
      exact_mod_cast card_hypCross_le d L hd
    have h2 : (layerCard d L : ℝ) ≤
        C_lc * (2 : ℝ) ^ (L : ℝ) * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by
      simpa [Real.rpow_natCast] using hlc_u L hL1
    have h12 : ((hypCross d L).card : ℝ) ≤
        2 * (C_lc * (2 : ℝ) ^ (L : ℝ) * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ)) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
    have hk_prod : ((2 : ℝ) ^ (k₀ : ℝ) / 4) * (2 : ℝ) ^ (n : ℝ) ≤ (m : ℝ) / 4 := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h2n_le (by norm_num)
    have hreal :
        ((hypCross d L).card : ℝ) + ∑ j ∈ Finset.Icc (L + 1) K, (m_fn j : ℝ) ≤ m := by
      calc ((hypCross d L).card : ℝ) + ∑ j ∈ Finset.Icc (L + 1) K, (m_fn j : ℝ)
          ≤ 2 * (C_lc * (2 : ℝ) ^ (L : ℝ) * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ)) +
              (C_geo_mid * (2 : ℝ) ^ (L : ℝ) * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) + (K : ℝ)) :=
            add_le_add h12 hmid_sum_le
        _ = (2 * C_lc + C_geo_mid) *
              ((2 : ℝ) ^ (L : ℝ) * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ)) + (K : ℝ) := by ring
        _ ≤ (2 * C_lc + C_geo_mid) *
              ((Ca_u * Cd_u) * (2 : ℝ) ^ (n : ℝ)) + (K : ℝ) := by gcongr
        _ = C_pack * (2 : ℝ) ^ (n : ℝ) + (K : ℝ) := by rw [hC_pack_eq]; ring
        _ ≤ ((2 : ℝ) ^ (k₀ : ℝ) / 4) * (2 : ℝ) ^ (n : ℝ) + (m : ℝ) / 4 := by
            refine add_le_add ?_ hK_le_m4
            have h4 : C_pack ≤ (2 : ℝ) ^ (k₀ : ℝ) / 4 := by
              have h4' : 4 * C_pack ≤ (2 : ℝ) ^ (k₀ : ℝ) := by
                simpa [Real.rpow_natCast] using h2k0
              linarith
            exact mul_le_mul_of_nonneg_right h4 (by positivity)
        _ ≤ (m : ℝ) / 4 + (m : ℝ) / 4 := add_le_add hk_prod (le_refl _)
        _ ≤ m := by linarith
    exact_mod_cast hreal
  have hL_scale :
      (2 : ℝ) ^ (-(r + δ) * (L : ℝ)) * (L : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ)) ≤
        C_L_fac * ((m : ℝ) ^ (PaperLib.NormedSpace.invExponent η -
          PaperLib.NormedSpace.invExponent θ - r) *
          (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := by
    have hA : (2 : ℝ) ^ (-(r + δ) * (L : ℝ)) ≤
        C_rL * ((2 : ℝ) ^ (-(r + δ) * (n : ℝ)) *
          (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (r + δ))) := by
      simpa [L] using hnrL n hnrL_le
    have hB : (L : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ)) ≤
        C_dL * (n : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ)) := by
      simpa [L] using hndL n hndL_le
    have hm_lt_2' : (m : ℝ) ≤ (2 : ℝ) ^ ((k₀ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n : ℝ) := by
      have hlt : m ≤ 2 ^ (Nat.log 2 m + 1) :=
        (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m).le
      have hpow_eq : Nat.log 2 m + 1 = n + (k₀ + 1) := by omega
      rw [hpow_eq] at hlt
      have h1 : (m : ℝ) ≤ (2 : ℝ) ^ ((n + (k₀ + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by simpa [Real.rpow_natCast] using hlt)
      rw [Nat.cast_add, Real.rpow_add two_pos] at h1
      linarith
    have h2n_rd : (2 : ℝ) ^ (-(r + δ) * (n : ℝ)) ≤
        (2 : ℝ) ^ (((k₀ + 1 : ℕ) : ℝ) * (r + δ)) * (m : ℝ) ^ (-(r + δ)) := by
      have h := Real.rpow_le_rpow_of_nonpos hm_pos hm_lt_2' (by linarith : -(r + δ) ≤ 0)
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_mul zero_le_two] at h
      have hm1 := mul_le_mul_of_nonneg_left h
        (by positivity : 0 ≤ (2 : ℝ) ^ (((k₀ + 1 : ℕ) : ℝ) * (r + δ)))
      have hexp0 : ((k₀ + 1 : ℕ) : ℝ) * (r + δ) +
          ((k₀ + 1 : ℕ) : ℝ) * (-(r + δ)) = 0 := by ring
      rw [← mul_assoc, ← Real.rpow_add two_pos, hexp0, Real.rpow_zero, one_mul] at hm1
      calc (2 : ℝ) ^ (-(r + δ) * (n : ℝ))
          = (2 : ℝ) ^ ((n : ℝ) * (-(r + δ))) := by congr 1; ring
        _ ≤ (2 : ℝ) ^ (((k₀ + 1 : ℕ) : ℝ) * (r + δ)) * (m : ℝ) ^ (-(r + δ)) := hm1
    have hn_le_log : (n : ℝ) ≤ (Real.log 2)⁻¹ * Real.log m := by
      have h2n : 2 ^ n ≤ m :=
        (Nat.pow_le_pow_right (by norm_num) (by omega : n ≤ Nat.log 2 m)).trans
          (Nat.pow_log_le_self 2 (by omega))
      have h1 : (n : ℝ) * Real.log 2 ≤ Real.log m := by
        calc (n : ℝ) * Real.log 2
            = Real.log ((2 ^ n : ℕ) : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
          _ ≤ Real.log m := Real.log_le_log (by positivity) (by exact_mod_cast h2n)
      calc (n : ℝ) = (n : ℝ) * Real.log 2 * (Real.log 2)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hlog2_pos.ne', mul_one]
        _ ≤ Real.log m * (Real.log 2)⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (Real.log 2)⁻¹ * Real.log m := by ring
    have hn_r_le : (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * r) ≤
        (Real.log 2) ^ (-((d - 1 : ℕ) : ℝ) * r) *
          (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r) := by
      have hrp := Real.rpow_le_rpow hn_pos.le hn_le_log
        (by positivity : 0 ≤ ((d - 1 : ℕ) : ℝ) * r)
      rw [Real.mul_rpow (by positivity) hlog_pos.le, ← Real.rpow_neg_one (Real.log 2),
        ← Real.rpow_mul hlog2_pos.le, neg_one_mul] at hrp
      simpa [neg_mul] using hrp
    have hn_exp :
        (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (r + δ)) * (n : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ)) =
          (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * r) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hδ_neg : -(r + δ) =
      PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ - r := by
      dsimp [δ]; ring
    calc (2 : ℝ) ^ (-(r + δ) * (L : ℝ)) * (L : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ))
        ≤ (C_rL * ((2 : ℝ) ^ (-(r + δ) * (n : ℝ)) *
              (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (r + δ)))) *
            (C_dL * (n : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ))) :=
          mul_le_mul hA hB (by positivity) (by positivity)
      _ = C_rL * C_dL * (2 : ℝ) ^ (-(r + δ) * (n : ℝ)) *
            ((n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (r + δ)) *
              (n : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ))) := by ring
      _ = C_rL * C_dL * (2 : ℝ) ^ (-(r + δ) * (n : ℝ)) *
            (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * r) := by
          rw [hn_exp]
      _ ≤ C_rL * C_dL *
            ((2 : ℝ) ^ (((k₀ + 1 : ℕ) : ℝ) * (r + δ)) * (m : ℝ) ^ (-(r + δ))) *
            ((Real.log 2) ^ (-((d - 1 : ℕ) : ℝ) * r) *
              (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := by
          gcongr
      _ = C_L_fac * ((m : ℝ) ^ (PaperLib.NormedSpace.invExponent η -
        PaperLib.NormedSpace.invExponent θ - r) *
            (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := by
          rw [hδ_neg, hCL_eq]; ring
  have hK_scale : (2 : ℝ) ^ (-r * (K : ℝ)) ≤
      (m : ℝ) ^ (PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ - r) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r) := by
    have hlogm_le : (m : ℝ) ≤ (2 : ℝ) ^ ((Nat.log 2 m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by simpa [Real.rpow_natCast] using
        (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m).le)
    have hK_ge : A_K * ((Nat.log 2 m + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
      exact (Nat.le_ceil _).trans' (by linarith)
    have hrK_ge : (r + δ) * ((Nat.log 2 m + 1 : ℕ) : ℝ) ≤ r * (K : ℝ) := by
      have := mul_le_mul_of_nonneg_left hK_ge hr.le
      dsimp [A_K] at this
      rwa [← mul_assoc, mul_div_cancel₀ _ hr.ne'] at this
    have h2rK :
        (2 : ℝ) ^ (-r * (K : ℝ)) ≤
          (2 : ℝ) ^ (-(r + δ) * ((Nat.log 2 m + 1 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have hm_rd :
        (2 : ℝ) ^ (-(r + δ) * ((Nat.log 2 m + 1 : ℕ) : ℝ)) ≤ (m : ℝ) ^ (-(r + δ)) := by
      have h := Real.rpow_le_rpow_of_nonpos hm_pos hlogm_le (by linarith : -(r + δ) ≤ 0)
      rwa [← Real.rpow_mul zero_le_two, show ((Nat.log 2 m + 1 : ℕ) : ℝ) * (-(r + δ)) =
        -(r + δ) * ((Nat.log 2 m + 1 : ℕ) : ℝ) by ring] at h
    have hlog_r1 : 1 ≤ (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r) :=
      Real.one_le_rpow hlog_ge1 (by positivity)
    have hδ_neg : -(r + δ) =
      PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ - r := by
      dsimp [δ]; ring
    calc (2 : ℝ) ^ (-r * (K : ℝ)) ≤ (m : ℝ) ^ (-(r + δ)) := h2rK.trans hm_rd
      _ = (m : ℝ) ^ (PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ -
        r) * 1 := by
          rw [hδ_neg, mul_one]
      _ ≤ (m : ℝ) ^ (PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ - r) *
            (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r) := by gcongr
  let rhs_target : ℝ := C_tot *
    ((m : ℝ) ^ (PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ - r) *
      (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r))
  have heBest_le : eBestMTermWienerTo d r hθ hη hEmb0 m ≤ ENNReal.ofReal rhs_target := by
    rw [eBestMTermWienerTo_def]
    refine iSup_le fun f ↦ ?_
    have hst : ∀ j ∈ Finset.Icc (L + 1) K, ∃ T ⊆ hypLayer d j, T.card ≤ m_fn j ∧
        (∀ (_hηtop : η = ⊤), ∀ k ∈ hypLayer d j \ T,
          ‖UnitAddTorus.mFourierCoeff f.1.toLpOne k‖ ≤ (m_fn j : ℝ) ^ (-1 / θ.toReal) *
            (∑ i ∈ hypLayer d j, ‖UnitAddTorus.mFourierCoeff f.1.toLpOne i‖ ^ θ.toReal) ^
              (1 / θ.toReal)) ∧
        (∀ (_hηtop : η ≠ ⊤),
          (∑ k ∈ hypLayer d j \ T,
              ‖UnitAddTorus.mFourierCoeff f.1.toLpOne k‖ ^ η.toReal) ^ (1 / η.toReal) ≤
            (m_fn j : ℝ) ^ (1 / η.toReal - 1 / θ.toReal) *
              (∑ i ∈ hypLayer d j,
                ‖UnitAddTorus.mFourierCoeff f.1.toLpOne i‖ ^ θ.toReal) ^ (1 / θ.toReal)) :=
      fun j hj ↦
        stechkin_finset (hypLayer d j) (fun k ↦ UnitAddTorus.mFourierCoeff f.1.toLpOne k)
          hθ hθη (hm_fn_ge1 j (Finset.mem_Icc.mp hj).1)
    choose T_fn hT_sub hT_card hT_top hT_fin using hst
    let S_keep : Finset (Fin d → ℤ) :=
      hypCross d L ∪ (Finset.Icc (L + 1) K).biUnion
        (fun j ↦ if hj : j ∈ Finset.Icc (L + 1) K then T_fn j hj else ∅)
    have hS_card : S_keep.card ≤ m := by
      have hbu : ((Finset.Icc (L + 1) K).biUnion (fun j ↦
          if hj : j ∈ Finset.Icc (L + 1) K then T_fn j hj else ∅)).card ≤
          ∑ j ∈ Finset.Icc (L + 1) K, m_fn j := by
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j hj ↦ ?_)
        split_ifs
        exact hT_card j hj
      exact (Finset.card_union_le _ _).trans ((Nat.add_le_add_left hbu _).trans hbudget)
    let c : (Fin d → ℤ) →₀ ℂ := ∑ k ∈ S_keep,
      Finsupp.single k (UnitAddTorus.mFourierCoeff f.1.toLpOne k)
    have hsupp : c.support.card ≤ m :=
      (Finset.card_le_card (finset_sum_single_finsupp _ _).2).trans hS_card
    refine iInf_le_of_le ⟨c, hsupp⟩ ?_
    rw [eNorm_sub_trigToWiener_eq hθ hη hEmb0 f.1 S_keep]
    have hlt_layer (j : ℕ) :
        (∑ k ∈ hypLayer d j, ‖UnitAddTorus.mFourierCoeff f.1.toLpOne k‖ ^ θ.toReal) ^
          (1 / θ.toReal) ≤ C_rd * (2 : ℝ) ^ (-r * (j : ℝ)) := by
      have h1 := layer_ltheta_norm_le (j := j) hθ hθtop hr f.1 f.2
      have h2 := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
        h1 (by positivity : 0 ≤ 1 / θ.toReal)
      refine h2.trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, hCrd_eq]
      congr 1 <;> congr 1 <;> field_simp [hθt.ne']
    have hm_fn_lo (j : ℕ) (_hj : j ∈ Finset.Icc (L + 1) K) :
        (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (((L : ℝ) - (j : ℝ)) * κ) *
          (j : ℝ) ^ ((d - 1 : ℕ) : ℝ) ≤ (m_fn j : ℝ) := Nat.le_ceil _
    have hm_exp_bd (j : ℕ) (hj : j ∈ Finset.Icc (L + 1) K) :
        (m_fn j : ℝ) ^ (-δ) * (2 : ℝ) ^ (-r * (j : ℝ)) ≤
          (2 : ℝ) ^ (-(r + δ) * (L : ℝ)) * (L : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ)) *
            (2 : ℝ) ^ (-((j : ℝ) - (L : ℝ)) * (r / 2)) := by
      have hjL : L ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
      have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
      have hm_pos_j : (0 : ℝ) <
          (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (((L : ℝ) - (j : ℝ)) * κ) *
            (j : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by positivity
      have hrp := Real.rpow_le_rpow_of_nonpos hm_pos_j (hm_fn_lo j hj) (neg_nonpos.mpr hδ.le)
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_mul hj_pos.le] at hrp
      have hL_j :
          (L : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ)) ≥
            (j : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (-δ)) := by
        have hLe : (L : ℝ) ≤ j := by exact_mod_cast hjL
        have h1 := Real.rpow_le_rpow_of_nonpos hL_pos hLe
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) (Nat.cast_nonneg (d - 1)))
        simpa [mul_comm] using h1
      have h2eq :
          (2 : ℝ) ^ ((j : ℝ) * (-δ)) * (2 : ℝ) ^ ((((L : ℝ) - (j : ℝ)) * κ) * (-δ)) *
            (2 : ℝ) ^ (-r * (j : ℝ)) =
          (2 : ℝ) ^ (-(r + δ) * (L : ℝ)) *
            (2 : ℝ) ^ (-((j : ℝ) - (L : ℝ)) * (r / 2)) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1; dsimp [κ]
        have hδne : δ ≠ 0 := hδ.ne'
        field_simp [hδne]; ring
      calc (m_fn j : ℝ) ^ (-δ) * (2 : ℝ) ^ (-r * (j : ℝ))
          ≤ ((2 : ℝ) ^ ((j : ℝ) * (-δ)) *
              (2 : ℝ) ^ ((((L : ℝ) - (j : ℝ)) * κ) * (-δ)) *
              (j : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (-δ))) * (2 : ℝ) ^ (-r * (j : ℝ)) :=
            mul_le_mul_of_nonneg_right hrp (by positivity)
        _ = ((2 : ℝ) ^ ((j : ℝ) * (-δ)) *
              (2 : ℝ) ^ ((((L : ℝ) - (j : ℝ)) * κ) * (-δ)) *
              (2 : ℝ) ^ (-r * (j : ℝ))) *
              (j : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (-δ)) := by ring
        _ ≤ ((2 : ℝ) ^ (-(r + δ) * (L : ℝ)) *
              (2 : ℝ) ^ (-((j : ℝ) - (L : ℝ)) * (r / 2))) *
              (L : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ)) := by
            rw [h2eq]
            exact mul_le_mul_of_nonneg_left hL_j (by positivity)
        _ = _ := by ring
    by_cases hηtop : η = ⊤
    · subst hηtop
      have hC_ge : C_rd * max C_L_fac 1 = C_tot := (hC_tot_top rfl).symm
      rw [eLpNorm_exponent_top, eLpNormEssSup_count]
      · refine iSup_le fun k ↦ ?_
        by_cases hkS : k ∈ S_keep
        · simp [hkS]
        · simp only [hkS, ↓reduceIte, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hk_not_hc : k ∉ hypCross d L := fun h ↦ hkS (Finset.mem_union_left _ h)
          obtain ⟨j, hj, hkj⟩ := mem_hypLayer_of_notMem_hypCross' hk_not_hc
          by_cases hjK : j ≤ K
          · have hjIcc : j ∈ Finset.Icc (L + 1) K := Finset.mem_Icc.mpr ⟨hj, hjK⟩
            have hkT : k ∉ T_fn j hjIcc := fun h ↦ hkS (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨j, hjIcc, by split_ifs; exact h⟩))
            have hpt := hT_top j hjIcc rfl k (Finset.mem_sdiff.mpr ⟨hkj, hkT⟩)
            have hδ_top : δ = 1 / θ.toReal := by
              dsimp [δ]
              rw [PaperLib.NormedSpace.invExponent_top,
                PaperLib.NormedSpace.invExponent_of_ne_top hθtop, sub_zero]
            have hj_pow : (2 : ℝ) ^ (-((j : ℝ) - (L : ℝ)) * (r / 2)) ≤ 1 := by
              refine Real.rpow_le_one_of_one_le_of_nonpos one_le_two ?_
              have hLj : (L : ℝ) ≤ j := by exact_mod_cast (by omega : L ≤ j)
              exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hLj))
                (by positivity)
            calc ‖UnitAddTorus.mFourierCoeff f.1.toLpOne k‖
                ≤ (m_fn j : ℝ) ^ (-1 / θ.toReal) * (C_rd * (2 : ℝ) ^ (-r * (j : ℝ))) :=
                  hpt.trans (mul_le_mul_of_nonneg_left (hlt_layer j) (by positivity))
              _ = C_rd * ((m_fn j : ℝ) ^ (-δ) * (2 : ℝ) ^ (-r * (j : ℝ))) := by
                  rw [hδ_top, neg_div]; ring
              _ ≤ C_rd * ((2 : ℝ) ^ (-(r + δ) * (L : ℝ)) *
                    (L : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ)) *
                    (2 : ℝ) ^ (-((j : ℝ) - (L : ℝ)) * (r / 2))) :=
                  mul_le_mul_of_nonneg_left (hm_exp_bd j hjIcc) hCrd_pos.le
              _ ≤ C_rd * ((2 : ℝ) ^ (-(r + δ) * (L : ℝ)) *
                    (L : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ)) * 1) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hj_pow (by positivity)) hCrd_pos.le
              _ ≤ C_rd * (C_L_fac * ((m : ℝ) ^
                    (PaperLib.NormedSpace.invExponent ⊤ - PaperLib.NormedSpace.invExponent θ - r) *
                    (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r))) := by
                  rw [mul_one]; exact mul_le_mul_of_nonneg_left hL_scale hCrd_pos.le
              _ ≤ rhs_target := by
                  dsimp [rhs_target]; rw [← hC_ge]
                  calc C_rd * (C_L_fac * ((m : ℝ) ^ (PaperLib.NormedSpace.invExponent ⊤ -
                          PaperLib.NormedSpace.invExponent θ - r) *
                        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)))
                      = (C_rd * C_L_fac) * ((m : ℝ) ^ (PaperLib.NormedSpace.invExponent ⊤ -
                          PaperLib.NormedSpace.invExponent θ - r) *
                        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := by ring
                    _ ≤ (C_rd * max C_L_fac 1) * _ :=
                        mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_left (le_max_left _ _) hCrd_pos.le)
                          (by positivity)
          · have hjK' : K ≤ j := by omega
            have hpt :
                ‖UnitAddTorus.mFourierCoeff f.1.toLpOne k‖ ≤
                  C_rd * (2 : ℝ) ^ (-r * (j : ℝ)) := by
              have hsum_k : ‖UnitAddTorus.mFourierCoeff f.1.toLpOne k‖ ^ θ.toReal ≤
                  ∑ i ∈ hypLayer d j,
                    ‖UnitAddTorus.mFourierCoeff f.1.toLpOne i‖ ^ θ.toReal :=
                Finset.single_le_sum
                  (f := fun i ↦ ‖UnitAddTorus.mFourierCoeff f.1.toLpOne i‖ ^ θ.toReal)
                  (fun _ _ ↦ by positivity) hkj
              have hrp := Real.rpow_le_rpow (by positivity) hsum_k
                (by positivity : 0 ≤ 1 / θ.toReal)
              rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hθt.ne',
                Real.rpow_one] at hrp
              exact hrp.trans (hlt_layer j)
            have h2jK : (2 : ℝ) ^ (-r * (j : ℝ)) ≤ (2 : ℝ) ^ (-r * (K : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two
                (mul_le_mul_of_nonpos_left (by exact_mod_cast hjK') (neg_nonpos.mpr hr.le))
            calc ‖UnitAddTorus.mFourierCoeff f.1.toLpOne k‖
                ≤ C_rd * (2 : ℝ) ^ (-r * (K : ℝ)) :=
                  hpt.trans (mul_le_mul_of_nonneg_left h2jK hCrd_pos.le)
              _ ≤ C_rd * ((m : ℝ) ^
                    (PaperLib.NormedSpace.invExponent ⊤ - PaperLib.NormedSpace.invExponent θ - r) *
                    (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) :=
                  mul_le_mul_of_nonneg_left hK_scale hCrd_pos.le
              _ ≤ rhs_target := by
                  dsimp [rhs_target]; rw [← hC_ge]
                  calc C_rd * ((m : ℝ) ^ (PaperLib.NormedSpace.invExponent ⊤ -
                          PaperLib.NormedSpace.invExponent θ - r) *
                        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r))
                      = (C_rd * 1) * _ := by ring
                    _ ≤ (C_rd * max C_L_fac 1) * _ :=
                        mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_left (le_max_right _ _) hCrd_pos.le)
                          (by positivity)
      · exact (measurable_of_countable _).aestronglyMeasurable
    · have hδ_fin : δ = 1 / θ.toReal - 1 / η.toReal := by
        dsimp [δ]
        rw [PaperLib.NormedSpace.invExponent_of_ne_top hθtop,
          PaperLib.NormedSpace.invExponent_of_ne_top hηtop]
      exact eLpNorm_sdiff_fin_le hη hηtop hL1 hr hθt
        (ENNReal.toReal_mono hηtop hθη.le) hδ_fin hCrd_pos (hC_tot_fin hηtop)
        (fun k ↦ ‖UnitAddTorus.mFourierCoeff f.1.toLpOne k‖) (fun _ ↦ norm_nonneg _)
        m_fn T_fn S_keep Finset.subset_union_left
        (fun j hj k hkT ↦ Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨j, hj, by split_ifs; exact hkT⟩))
        hlt_layer hm_exp_bd (fun j hj ↦ hT_fin j hj hηtop) hL_scale hK_scale
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) heBest_le

/-- **Proposition `prop:bestm_ca`** (Moeller--Stasyuk--Ullrich 2026, Theorem 4.5):
for all `d ≥ 1`, `0 < θ, η ≤ ∞`, and `r > (1/η - 1/θ)_+`,
`σ_m(A^r_θ)_{A_η} ≍ m^{1/η - 1/θ - r} (log m)^{(d - 1) r}`. -/
theorem bestMTerm_wiener_asymp {d : ℕ} (hd : 1 ≤ d) {r : ℝ} {θ η : ℝ≥0∞}
    (hθ : 0 < θ) (hη : 0 < η)
    (hr : max 0 (PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ) < r) :
    let hEmb0 : HasWeightedEmbedding θ η (r - 0) := by
      rw [hasWeightedEmbedding_iff, sub_zero]
      by_cases hle : θ ≤ η
      · exact Or.inl ⟨hle, (le_max_left _ _).trans hr.le⟩
      · exact Or.inr ⟨lt_of_not_ge hle, lt_of_le_of_lt (le_max_right _ _) hr⟩
    AsympEq
      (fun m ↦ (eBestMTermWienerTo d r hθ hη hEmb0 m).toReal)
      (fun m ↦ (m : ℝ) ^ (PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ -
        r) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := by
  intro hEmb0
  have hr_pos : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr
  have hup : AsympLe
      (fun m ↦ (eBestMTermWienerTo d r hθ hη hEmb0 m).toReal)
      (fun m ↦ (m : ℝ) ^ (PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ -
        r) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := by
    by_cases hle : η ≤ θ
    · exact bestMTerm_wiener_upper_ge_eta hd hθ hη hle
        (lt_of_le_of_lt (le_max_right _ _) hr) hEmb0
    · exact bestMTerm_wiener_upper_lt_eta hd hθ hη (lt_of_not_ge hle) hr_pos hEmb0
  exact (asympEq_iff _ _).mpr ⟨hup, bestMTerm_wiener_lower hd hθ hη hr_pos hEmb0⟩

end

end Papers.arxiv_2611_12558
