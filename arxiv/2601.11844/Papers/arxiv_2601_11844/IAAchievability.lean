module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Bi, Michèle Wigger, "Necessity of
   Cooperative Transmissions for Wireless MapReduce", arXiv:2601.11844 (v1),
   https://arxiv.org/abs/2601.11844. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
public import Papers.arxiv_2601_11844.CooperativeBounds
public import Papers.arxiv_2601_11844.IACodingBridge
public import Papers.arxiv_2601_11844.JacobianHigherK

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Section IV-B IA/ZF Achievability, Cooperative SDoF Lower Bound, and Theorem 1

Combines the algebraic independence of the post-ZF effective channel coefficients for
`5 ≤ K ≤ 15` (`JacobianHigherK.algebraicIndependent_effectiveChannelPoly`), Cadambe–Jafar
interference alignment (`IAReceiverPoly`, `IAReceiverMatrix`), quantized QAM constellations
(`IAConstellation`), and the blockwise cooperative DMC bridge (`IACodingBridge`) with the
channel coding theorem (`PaperLib.InformationTheory.ChannelCapacity.CodingTheorem`) to
establish:

1. **Per-block IA/ZF rate ratio (`iaRateRatio`, `tendsto_iaRateRatio`)**:
   `K * sigBlockCount K η / iaBlockLen K η → schemeSDoF K` as `η → ∞`.
2. **Fixed-`η` achievable cooperative SDoF ratio (`exists_achievable_coopSumRate_of_eta`)**:
   for every `η ≥ 1` and `ε > 0`, at sufficiently large SNR `P` there exists an achievable
   cooperative rate tuple whose rate sum normalized by `log₂ P` exceeds
   `iaRateRatio K η - ε`.
3. **Cooperative SDoF achievability (`schemeSDoF_le_sdof`)**:
   `schemeSDoF K ≤ sdof K (halfLoad K) μ`.
4. **Theorem 1 (`combinatorialNDT_le_achievableNDTBound`, `optimalNDT_le_achievableNDTBound`)**:
   for all `5 ≤ K ≤ 15`, `r = ⌊(K - 1)/2⌋`, and bounded fading `IsBoundedFadingLaw H_max μ`,
   `combinatorialNDT K (halfLoad K) μ ≤ achievableNDTBound K (halfLoad K)` and
   `optimalNDT K (halfLoad K : ℝ) μ ≤ achievableNDTBound K (halfLoad K)`.

## Source correspondence

In `isit2026_ver7.tex` (`arXiv:2601.11844v1`):
- Section IV-B, node DoF identity (`isit2026_ver7.tex:478–481`): `iaRateRatio`,
  `tendsto_iaRateRatio`, `schemeSDoF_le_sdof`.
- Section III, Theorem 1, Eq. (12) (`isit2026_ver7.tex:258–270`):
  `combinatorialNDT_le_achievableNDTBound`, `optimalNDT_le_achievableNDTBound`.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_11844

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal BigOperators

/-! ### 1. IA/ZF Asymptotic Rate Ratio -/

/-- Cooperative SDoF achieved at Cadambe–Jafar monomial parameter `η`: total desired-stream
coordinates `K * sigBlockCount K η` divided by the blocklength `iaBlockLen K η`. -/
def iaRateRatio (K η : ℕ) : ℝ :=
  ((K * sigBlockCount K η : ℕ) : ℝ) / (iaBlockLen K η : ℝ)

lemma iaRateRatio_def (K η : ℕ) :
    iaRateRatio K η = ((K * sigBlockCount K η : ℕ) : ℝ) / (iaBlockLen K η : ℝ) := by
  rfl

private lemma choose_interfCard_eq (K : ℕ) :
    Nat.choose (K - 1) (interfCard K) =
      Nat.choose (K - 1) (K - 2 * halfLoad K) := by
  rw [interfCard_def]

private lemma choose_interfCard_sub_one_eq (K : ℕ) :
    Nat.choose (K - 1) (interfCard K - 1) =
      Nat.choose (K - 1) (K - 2 * halfLoad K - 1) := by
  rw [interfCard_def]

private lemma colCount_eq_ite {K : ℕ} :
    colCount K = if Even K then halfLoad K else K - 2 := by
  rcases Nat.even_or_odd K with he | ho
  · simp [colCount_of_even he, he]
  · simp [colCount_of_odd ho, Nat.not_even_iff_odd.mpr ho]

/-- Exact closed-form limit as `η → ∞` of `iaRateRatio K η`: `iaRateRatio K η → schemeSDoF K`. -/
theorem tendsto_iaRateRatio {K : ℕ} (hK : 5 ≤ K) :
    Filter.Tendsto (fun η : ℕ ↦ iaRateRatio K η) Filter.atTop (nhds (schemeSDoF K)) := by
  let r := halfLoad K
  let c := if Even K then r else K - 2
  let des : ℝ := (Nat.choose (K - 1) (K - 2 * r) : ℝ) * (c : ℝ)
  let intf : ℝ := (Nat.choose (K - 1) (K - 2 * r - 1) : ℝ)
  let Γ := intfCoeffCount K
  have hΓ : 1 ≤ Γ := by
    have hr2 : 2 ≤ r := two_le_halfLoad hK
    have hr_pos : 0 < halfLoad K := lt_of_lt_of_le (by decide) hr2
    have hic : 1 ≤ interfCard K := by
      rcases Nat.even_or_odd K with he | ho
      · rw [interfCard_of_even (by omega) he]; omega
      · rw [interfCard_of_odd ho]
    have hcol : 1 ≤ colCount K := by
      rcases Nat.even_or_odd K with he | ho
      · rw [colCount_of_even he]; exact le_trans (by decide) hr2
      · rw [colCount_of_odd ho]; omega
    dsimp only [Γ]
    rw [intfCoeffCount_def]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hr_pos) hcol) hic
  have hc_pos : 0 < c := by
    rcases Nat.even_or_odd K with he | ho
    · simp only [c, he, ↓reduceIte]; exact lt_of_lt_of_le (by decide) (two_le_halfLoad hK)
    · simp only [c, Nat.not_even_iff_odd.mpr ho, ↓reduceIte]; omega
  have hic_le : K - 2 * r ≤ K - 1 := by
    rcases Nat.even_or_odd K with he | ho
    · have : interfCard K = 2 := interfCard_of_even (by omega) he
      rw [interfCard_def] at this; omega
    · have : interfCard K = 1 := interfCard_of_odd ho
      rw [interfCard_def] at this; omega
  have hic1_le : K - 2 * r - 1 ≤ K - 1 := by omega
  have hdes_pos : 0 < des := by
    dsimp only [des]
    exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hic_le)) (Nat.cast_pos.mpr hc_pos)
  have hintf_pos : 0 < intf := by
    dsimp only [intf]
    exact Nat.cast_pos.mpr (Nat.choose_pos hic1_le)
  have hratio_eq : ∀ η : ℕ, 1 ≤ η →
      iaRateRatio K η =
        ((K : ℝ) * des) /
          (des + intf * ((((η : ℝ) + 1) / (η : ℝ)) ^ Γ - 1 / (η : ℝ) ^ Γ)) := fun η hη ↦ by
    have hη_pos : (0 : ℝ) < η := Nat.cast_pos.mpr hη
    have hpow_ne : (η : ℝ) ^ Γ ≠ 0 := (pow_pos hη_pos Γ).ne'
    have hsub1 : 1 ≤ (η + 1) ^ intfCoeffCount K :=
      Nat.one_le_pow (intfCoeffCount K) (η + 1) (by omega)
    rw [iaRateRatio_def, iaBlockLen_def, sigBlockCount_def, intfBlockCount_def]
    push_cast [hsub1]
    change (K : ℝ) * ((Nat.choose (K - 1) (interfCard K) : ℝ) * (colCount K : ℝ) * (η : ℝ) ^ Γ) /
        (((Nat.choose (K - 1) (interfCard K) : ℝ) * (colCount K : ℝ) * (η : ℝ) ^ Γ) +
          (Nat.choose (K - 1) (interfCard K - 1) : ℝ) * (((η : ℝ) + 1) ^ Γ - 1)) = _
    have hnum_eq :
        (K : ℝ) * ((Nat.choose (K - 1) (interfCard K) : ℝ) * (colCount K : ℝ) * (η : ℝ) ^ Γ) =
          ((K : ℝ) * des) * (η : ℝ) ^ Γ := by
      dsimp only [des, r, c]
      rw [interfCard_def, colCount_eq_ite]
      ring
    have hden_eq :
        ((Nat.choose (K - 1) (interfCard K) : ℝ) * (colCount K : ℝ) * (η : ℝ) ^ Γ) +
          (Nat.choose (K - 1) (interfCard K - 1) : ℝ) * (((η : ℝ) + 1) ^ Γ - 1) =
          (des + intf * ((((η : ℝ) + 1) / (η : ℝ)) ^ Γ - 1 / (η : ℝ) ^ Γ)) * (η : ℝ) ^ Γ := by
      have hdiv_pow : (((η : ℝ) + 1) / (η : ℝ)) ^ Γ * (η : ℝ) ^ Γ = ((η : ℝ) + 1) ^ Γ := by
        rw [div_pow, div_mul_cancel₀ _ hpow_ne]
      have hdiv_one : (1 / (η : ℝ) ^ Γ) * (η : ℝ) ^ Γ = 1 := div_mul_cancel₀ 1 hpow_ne
      have hrhs :
          (des + intf * ((((η : ℝ) + 1) / (η : ℝ)) ^ Γ - 1 / (η : ℝ) ^ Γ)) * (η : ℝ) ^ Γ =
            des * (η : ℝ) ^ Γ +
              intf * ((((η : ℝ) + 1) / (η : ℝ)) ^ Γ * (η : ℝ) ^ Γ -
                (1 / (η : ℝ) ^ Γ) * (η : ℝ) ^ Γ) := by
        ring
      rw [hrhs, hdiv_pow, hdiv_one]
      dsimp only [des, intf, r, c]
      rw [interfCard_def, colCount_eq_ite]
    rw [hnum_eq, hden_eq, mul_div_mul_right _ _ hpow_ne]
  have h1 : Filter.Tendsto (fun η : ℕ ↦ ((η : ℝ) + 1) / (η : ℝ)) Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun η : ℕ ↦ 1 + (η : ℝ)⁻¹) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add tendsto_inv_atTop_nhds_zero_nat
    rw [add_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with η hη
    have hη_ne : (η : ℝ) ≠ 0 := (Nat.cast_pos.mpr hη).ne'
    field_simp [hη_ne]
  have h2 : Filter.Tendsto (fun η : ℕ ↦ (((η : ℝ) + 1) / (η : ℝ)) ^ Γ) Filter.atTop (nhds 1) := by
    simpa using h1.pow Γ
  have h3 : Filter.Tendsto (fun η : ℕ ↦ (1 : ℝ) / (η : ℝ) ^ Γ) Filter.atTop (nhds 0) := by
    have hpow_top : Filter.Tendsto (fun η : ℕ ↦ (η : ℝ) ^ Γ) Filter.atTop Filter.atTop := by
      have hid : Filter.Tendsto (fun η : ℕ ↦ (η : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop
      exact (Filter.tendsto_pow_atTop (by omega : Γ ≠ 0)).comp hid
    exact tendsto_const_nhds.div_atTop hpow_top
  have hden_lim :
      Filter.Tendsto
        (fun η : ℕ ↦ des + intf * ((((η : ℝ) + 1) / (η : ℝ)) ^ Γ - 1 / (η : ℝ) ^ Γ))
        Filter.atTop (nhds (des + intf * (1 - 0))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (h2.sub h3))
  rw [sub_zero, mul_one] at hden_lim
  have hlim_aux :
      Filter.Tendsto
        (fun η : ℕ ↦
          ((K : ℝ) * des) /
            (des + intf * ((((η : ℝ) + 1) / (η : ℝ)) ^ Γ - 1 / (η : ℝ) ^ Γ)))
        Filter.atTop (nhds (((K : ℝ) * des) / (des + intf))) :=
    tendsto_const_nhds.div hden_lim (by positivity)
  have htarget : ((K : ℝ) * des) / (des + intf) = schemeSDoF K := by
    rw [schemeSDoF_def, ← schemeNodeDoF_eq_binom_ratio hK]
    ring
  rw [htarget] at hlim_aux
  refine hlim_aux.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with η hη
  exact (hratio_eq η hη).symm

/-! ### 2. Fixed-`η` Achievable Cooperative SDoF Ratio -/

private lemma exists_achievable_coopSumRate_of_eta {K H_max : ℕ} (hK5 : 5 ≤ K) (hK15 : K ≤ 15)
    {μ : Measure ℝ} (hμ : IsBoundedFadingLaw H_max μ) (η : ℕ) (hη : 1 ≤ η)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ P : ℝ in Filter.atTop,
      ∃ R : CoopMsgIdx K (halfLoad K) → ℝ,
        IsAchievableCoopRateTuple K (halfLoad K) μ P R ∧
        (iaRateRatio K η - ε) * Real.logb 2 P ≤ ∑ m : CoopMsgIdx K (halfLoad K), R m := by
  have : IsProbabilityMeasure μ := hμ.isProb
  have h_indep : ∀ L : LSet K, AlgebraicIndependent ℂ (effectiveChannelPoly ℂ K L.1) := fun L ↦
    algebraicIndependent_effectiveChannelPoly hK5 hK15 L.2
  obtain ⟨s₀, hs₀_b, hs₀_det⟩ := exists_bounded_allRxDetPoly_ne_zero hK5 (η := η) h_indep
  have hs₀ : ∀ t s, |s₀ t s| ≤ 1 := fun t s ↦
    abs_le.mpr ⟨by linarith [(hs₀_b t s).1], (hs₀_b t s).2⟩
  let B : ℕ := iaBlockLen K η
  have hB_pos : 0 < B := zero_lt_iaBlockLen hK5 hη
  let N : ℕ := K * sigBlockCount K η
  have hN_eq : Fintype.card (CoordIdx K η) = N := card_coordIdx hK5
  have hN_pos : 0 < N := by
    have : 0 < sigBlockCount K η := by
      rw [sigBlockCount_def]
      refine Nat.mul_pos (Nat.mul_pos (Nat.choose_pos ?_) ?_) (pow_pos hη _)
      · rcases Nat.even_or_odd K with he | ho
        · rw [interfCard_of_even (by omega) he]; omega
        · rw [interfCard_of_odd ho]; omega
      · rcases Nat.even_or_odd K with he | ho
        · rw [colCount_of_even he]; exact lt_of_lt_of_le (by decide) (two_le_halfLoad hK5)
        · rw [colCount_of_odd ho]; omega
    exact Nat.mul_pos (by omega) this
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN_pos).ne'
  have hB_ne : (B : ℝ) ≠ 0 := (Nat.cast_pos.mpr hB_pos).ne'
  let ε_out : ℝ := min (1 / 4) ((ε * (B : ℝ)) / (4 * (N : ℝ)))
  have hε_out_pos : 0 < ε_out := by positivity
  obtain ⟨δ, hδ_pos, hbad_lt⟩ := exists_pos_delta_goodFading_compl_lt hμ hK5 hs₀_det
    (H_max := H_max) (ε := ε_out / 2) (by linarith)
  let B_H : ℝ := Real.sqrt 2 * (H_max : ℝ)
  have hBH_nn : 0 ≤ B_H := by positivity
  have hH_nat_pos : 0 < H_max := by
    let _ : NullSingletonClass μ := hμ.nullSingletonClass_real
    by_contra h0
    have hH0 : H_max = 0 := by omega
    subst hH0
    have hsub := hμ.support_subset
    have hIcc : Set.Icc (-((0 : ℕ) : ℝ)) ((0 : ℕ) : ℝ) = {0} := by
      ext x; simp [le_antisymm_iff]
    rw [hIcc] at hsub
    have huniv : μ Set.univ ≤ 0 := calc
      μ Set.univ ≤ μ {0} + μ ({0}ᶜ) := by
        rw [← Set.union_compl_self ({0} : Set ℝ)]; exact measure_union_le _ _
      _ = 0 := by simp [hsub]
    rw [measure_univ] at huniv
    exact one_ne_zero (le_antisymm huniv zero_le)
  have hBH_pos : 0 < B_H := by
    have hH_pos : (0 : ℝ) < H_max := Nat.cast_pos.mpr hH_nat_pos
    positivity
  let G : ℝ := iaSlotTxGainBound K η B_H
  have hG_pos : 0 < G := by
    dsimp only [G]
    rw [iaSlotTxGainBound_def, zfWeightNormBound_def, iaPrecoderNormBound_def]
    have hcol : 0 < colCount K := by
      rcases Nat.even_or_odd K with he | ho
      · rw [colCount_of_even he]; exact lt_of_lt_of_le (by decide) (two_le_halfLoad hK5)
      · rw [colCount_of_odd ho]; omega
    have hic : 0 < interfCard K := by
      rcases Nat.even_or_odd K with he | ho
      · rw [interfCard_of_even (by omega) he]; omega
      · rw [interfCard_of_odd ho]; omega
    have hch : 0 < Nat.choose (K - 1) (interfCard K) := by
      rcases Nat.even_or_odd K with he | ho
      · rw [interfCard_of_even (by omega) he]; exact Nat.choose_pos (by omega)
      · rw [interfCard_of_odd ho]; exact Nat.choose_pos (by omega)
    have hnat_pos : 0 < K * (Nat.choose (K - 1) (interfCard K) * colCount K) :=
      Nat.mul_pos (by omega) (Nat.mul_pos hch hcol)
    have h1 : 0 < (Nat.factorial (halfLoad K - 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hnatR : (0 : ℝ) < (K * (Nat.choose (K - 1) (interfCard K) * colCount K) : ℕ) :=
      Nat.cast_pos.mpr hnat_pos
    have hη_pow : (0 : ℝ) < ((η ^ intfCoeffCount K : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (pow_pos hη _)
    have hmax_pow : 0 < (max 1 (effCoeffNormBound K B_H)) ^ (intfCoeffCount K * η) :=
      pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
    exact mul_pos (mul_pos (mul_pos hnatR (mul_pos h1 (pow_pos hBH_pos _))) hη_pow) hmax_pow
  let C_n : ℝ := ((B : ℝ) ^ 2 * (invEntryBound K η B_H δ) ^ 2) / (ε_out / 2)
  have hC_n_nonneg : 0 ≤ C_n := by
    have hinv : 0 ≤ invEntryBound K η B_H δ := by
      rw [invEntryBound_def]
      exact mul_nonneg (inv_nonneg.mpr hδ_pos.le) (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _))
    positivity
  let d₀ : ℝ := max 1 (Real.sqrt C_n)
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let A_G : ℝ := 4 * (G * Real.sqrt 2 * d₀) ^ 2
  have hA_G_pos : 0 < A_G := by positivity
  let tailConst : ℝ := ((N : ℝ) / (B : ℝ)) * ((1 - ε_out) * Real.logb 2 (1 / A_G) - 2)
  have hlogP_top : Filter.Tendsto (fun P : ℝ ↦ Real.logb 2 P) Filter.atTop Filter.atTop := by
    simp only [Real.logb]
    exact Filter.Tendsto.atTop_div_const (Real.log_pos (by norm_num)) Real.tendsto_log_atTop
  have hev1 : ∀ᶠ P : ℝ in Filter.atTop, 8 * A_G ≤ P := Filter.eventually_ge_atTop (8 * A_G)
  have hev2 : ∀ᶠ P : ℝ in Filter.atTop, 2 ≤ Real.logb 2 P :=
    hlogP_top.eventually (Filter.eventually_ge_atTop (2 : ℝ))
  have hev3 : ∀ᶠ P : ℝ in Filter.atTop, -(ε / 2) * Real.logb 2 P ≤ tailConst := by
    have hconst : Filter.Tendsto (fun P : ℝ ↦ -(ε / 2) * Real.logb 2 P) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) hlogP_top
    exact hconst.eventually (Filter.eventually_le_atBot tailConst)
  filter_upwards [hev1, hev2, hev3] with P hP_AG hlogP2 hP_tail
  have hP_pos : 0 < P := lt_of_lt_of_le (by positivity) hP_AG
  let Q : ℕ := Nat.floor (Real.sqrt P / (G * Real.sqrt 2 * d₀))
  have hQ_real_ge : 2 ≤ Real.sqrt P / (G * Real.sqrt 2 * d₀) := by
    have hsq : (2 * (G * Real.sqrt 2 * d₀)) ^ 2 ≤ P := by
      dsimp only [A_G] at hP_AG
      linarith [hA_G_pos]
    have hsqrt : 2 * (G * Real.sqrt 2 * d₀) ≤ Real.sqrt P := by
      calc 2 * (G * Real.sqrt 2 * d₀) = Real.sqrt ((2 * (G * Real.sqrt 2 * d₀)) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt P := Real.sqrt_le_sqrt hsq
    exact (le_div_iff₀ (by positivity)).mpr hsqrt
  have hQ_ge2 : 2 ≤ Q := by
    have hfloor := Nat.le_floor (a := (Real.sqrt P / (G * Real.sqrt 2 * d₀))) (n := 2)
      (by exact_mod_cast hQ_real_ge)
    exact hfloor
  have hQ1 : 1 ≤ Q := le_trans (by decide) hQ_ge2
  have hQ_half : Real.sqrt P / (2 * (G * Real.sqrt 2 * d₀)) ≤ (Q : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.sqrt P / (G * Real.sqrt 2 * d₀))
    change Real.sqrt P / (G * Real.sqrt 2 * d₀) < (Q : ℝ) + 1 at hlt
    have hQ2R : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge2
    have hdiv_ge : 2 ≤ Real.sqrt P / (G * Real.sqrt 2 * d₀) := hQ_real_ge
    have hhalf_le1 : (1 : ℝ) ≤ Real.sqrt P / (2 * (G * Real.sqrt 2 * d₀)) := by
      have : Real.sqrt P / (2 * (G * Real.sqrt 2 * d₀)) =
          (Real.sqrt P / (G * Real.sqrt 2 * d₀)) / 2 := by ring
      linarith
    have hq_ge : Real.sqrt P / (2 * (G * Real.sqrt 2 * d₀)) ≤
        Real.sqrt P / (G * Real.sqrt 2 * d₀) - 1 := by
      have : Real.sqrt P / (2 * (G * Real.sqrt 2 * d₀)) =
          (Real.sqrt P / (G * Real.sqrt 2 * d₀)) / 2 := by ring
      linarith
    linarith
  have hQ_le_sqrt : (Q : ℝ) ≤ Real.sqrt P / (G * Real.sqrt 2 * d₀) :=
    Nat.floor_le (by positivity)
  let d : ℝ := Real.sqrt P / (G * Real.sqrt 2 * (Q : ℝ))
  have hd_ge_d0 : d₀ ≤ d := by
    have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ1
    have hmul : (Q : ℝ) * (G * Real.sqrt 2 * d₀) ≤ Real.sqrt P :=
      (le_div_iff₀ (by positivity)).mp hQ_le_sqrt
    dsimp only [d]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hd_pos : 0 < d := lt_of_lt_of_le hd₀_pos hd_ge_d0
  have hnoise_le : ((B : ℝ) ^ 2 * (invEntryBound K η B_H δ) ^ 2) / d ^ 2 ≤ ε_out / 2 := by
    have hC_le_d0sq : C_n ≤ d₀ ^ 2 := by
      have hsq : Real.sqrt C_n ≤ d₀ := le_max_right _ _
      calc C_n = (Real.sqrt C_n) ^ 2 := (Real.sq_sqrt hC_n_nonneg).symm
        _ ≤ d₀ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
    have hd_sq : C_n ≤ d ^ 2 := hC_le_d0sq.trans (pow_le_pow_left₀ hd₀_pos.le hd_ge_d0 2)
    have hmul : ((B : ℝ) ^ 2 * (invEntryBound K η B_H δ) ^ 2) ≤ (ε_out / 2) * d ^ 2 := by
      have hC_mul : ((B : ℝ) ^ 2 * (invEntryBound K η B_H δ) ^ 2) = (ε_out / 2) * C_n := by
        dsimp only [C_n]
        field_simp [hε_out_pos.ne']
      rw [hC_mul]
      exact mul_le_mul_of_nonneg_left hd_sq (by positivity)
    exact (div_le_iff₀ (pow_pos hd_pos 2)).mpr hmul
  have hpow_bnd : (G * (Real.sqrt 2 * (Q : ℝ) * d)) ^ 2 ≤ P := by
    have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ1
    have hval : G * (Real.sqrt 2 * (Q : ℝ) * d) = Real.sqrt P := by
      dsimp only [d]
      field_simp [hG_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne', hQ_pos.ne']
    rw [hval, Real.sq_sqrt hP_pos.le]
  have hQ_sq_ge : P / A_G ≤ ((Q * Q : ℕ) : ℝ) := by
    have h1 : (Real.sqrt P / (2 * (G * Real.sqrt 2 * d₀))) ^ 2 ≤ (Q : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hQ_half 2
    have h2 : (Real.sqrt P / (2 * (G * Real.sqrt 2 * d₀))) ^ 2 = P / A_G := by
      dsimp only [A_G]
      rw [div_pow, Real.sq_sqrt hP_pos.le]
      ring
    rw [h2] at h1
    simpa [Nat.cast_mul, pow_two] using h1
  let r_coord : ℝ := (1 - ε_out) * Real.logb 2 (P / A_G) - 2
  have hr_coord_pos : 0 ≤ r_coord := by
    have hP_ge_8AG : 8 ≤ P / A_G := (le_div_iff₀ hA_G_pos).mpr hP_AG
    have hlog_ge3 : 3 ≤ Real.logb 2 (P / A_G) := by
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hP_ge_8AG
      have h2 : Real.logb 2 (8 : ℝ) = 3 := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num,
          Real.logb_rpow (by norm_num) (by norm_num)]
      linarith
    have hε_le : ε_out ≤ 1 / 4 := min_le_left _ _
    have h1m : (3 : ℝ) / 4 ≤ 1 - ε_out := by linarith
    have hprod : (9 : ℝ) / 4 ≤ (1 - ε_out) * Real.logb 2 (P / A_G) := by
      calc (9 : ℝ) / 4 = ((3 : ℝ) / 4) * 3 := by norm_num
        _ ≤ (1 - ε_out) * Real.logb 2 (P / A_G) :=
          mul_le_mul h1m hlog_ge3 (by norm_num) (by linarith)
    dsimp only [r_coord]
    linarith
  have hdiag : ∀ (k : Fin K) (i : Fin (iaBlockLen K η)) (x : Fin Q × Fin Q),
      1 - ε_out ≤
        (iaDiscreteChannel K η hK5 s₀ B_H δ Q hQ1 d μ k i x x).toReal := fun k i x ↦ by
    have hge := iaDiscreteChannel_diag_ge hK5 hs₀ hBH_nn hδ_pos hQ1 hd_pos μ k i x
    have hbad : (channelFadingMeasure K (iaBlockLen K η) μ).real
          {H | ¬ goodFading K η hK5 s₀ B_H δ H} ≤ ε_out / 2 := hbad_lt.le
    linarith
  have hr_lt_cap : ∀ p : CoordIdx K η,
      r_coord < infoCapacity (iaDiscreteChannel K η hK5 s₀ B_H δ Q hQ1 d μ
        p.1.2.1.1 (coordRxCol hK5 p)) := fun p ↦ by
    have hcap := le_infoCapacity_iaDiscreteChannel hK5 s₀ B_H δ hQ1 d μ
      p.1.2.1.1 (coordRxCol hK5 p) (hdiag p.1.2.1.1 (coordRxCol hK5 p))
    have hPA_pos : 0 < P / A_G := div_pos hP_pos hA_G_pos
    have hlog_mono : Real.logb 2 (P / A_G) ≤ Real.logb 2 ((Q * Q : ℕ) : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) hPA_pos hQ_sq_ge
    have h1m_nn : 0 ≤ 1 - ε_out := by
      have : ε_out ≤ 1 / 4 := min_le_left _ _
      linarith
    have hmul : (1 - ε_out) * Real.logb 2 (P / A_G) ≤
        (1 - ε_out) * Real.logb 2 ((Q * Q : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_mono h1m_nn
    dsimp only [r_coord]
    linarith
  have hach_p : ∀ p : CoordIdx K η,
      IsAchievableAvgRate (iaDiscreteChannel K η hK5 s₀ B_H δ Q hQ1 d μ
        p.1.2.1.1 (coordRxCol hK5 p)) r_coord := fun p ↦ by
    have : Nonempty (Fin Q × Fin Q) := ⟨(⟨0, hQ1⟩, ⟨0, hQ1⟩)⟩
    exact isAchievableAvgRate_of_lt_infoCapacity hr_coord_pos (hr_lt_cap p)
  choose M_p C_p hM_rate hC_err using fun p : CoordIdx K η ↦
    isAchievableAvgRate_iff.mp (hach_p p) |>.2
  let l_to_n : ℕ → ℕ := fun l ↦ (l + 1) * B
  let L_seq : ℕ → CoopMsgIdx K (halfLoad K) → ℕ := fun l ↦ iaMsgCard hK5 (fun p ↦ M_p p (l + 1))
  have hL_ge : ∀ l m, 1 ≤ L_seq l m := fun l m ↦
    one_le_iaMsgCard hK5 (fun p ↦ (hM_rate p (l + 1) (Nat.succ_pos l)).1) m
  let code_seq : ∀ l, CoopBlockCode K (halfLoad K) (l_to_n l) (L_seq l) := fun l ↦
    iaCoopBlockCode hK5 hQ1 B_H δ d s₀ (fun p ↦ M_p p (l + 1)) (fun p ↦ C_p p (l + 1))
  let R : CoopMsgIdx K (halfLoad K) → ℝ := fun m ↦
    ∑ _p : MsgFiber K η hK5 m, r_coord / (B : ℝ)
  have hR_nonneg : ∀ m, 0 ≤ R m := fun m ↦
    Finset.sum_nonneg fun _ _ ↦ div_nonneg hr_coord_pos (Nat.cast_nonneg B)
  have hR_ach : IsAchievableCoopRateTuple K (halfLoad K) μ P R := by
    refine isAchievableCoopRateTuple_iff.mpr ⟨hR_nonneg, l_to_n, L_seq, hL_ge, code_seq,
      ?_, ?_, ?_, ?_, ?_⟩
    · have hten : Filter.Tendsto (fun l : ℕ ↦ l + 1) Filter.atTop Filter.atTop :=
        Filter.tendsto_add_atTop_nat 1
      exact hten.atTop_mul_const' hB_pos
    · exact fun l ↦ Nat.mul_pos (Nat.succ_pos l) hB_pos
    · intro l
      exact iaCoopBlockCode_satisfiesPower hK5 hQ1 hBH_nn hd_pos.le
        hP_pos.le hs₀ (fun p ↦ M_p p (l + 1))
        (fun p ↦ (hM_rate p (l + 1) (Nat.succ_pos l)).1)
        (fun p ↦ C_p p (l + 1)) μ hpow_bnd
    · intro m
      have hpt : ∀ l : ℕ,
          R m ≤ Real.logb 2 (L_seq l m : ℝ) / (l_to_n l : ℝ) := fun l ↦ by
        dsimp only [R, L_seq, l_to_n]
        rw [iaMsgCard_def, Nat.cast_prod]
        have hpos_prod : ∀ p ∈ (Finset.univ : Finset (MsgFiber K η hK5 m)),
            (M_p p.1 (l + 1) : ℝ) ≠ 0 := fun p _ ↦
          (Nat.cast_pos.mpr (hM_rate p.1 (l + 1) (Nat.succ_pos l)).1).ne'
        rw [Real.logb_prod _ _ hpos_prod, Nat.cast_mul, Finset.sum_div]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have hp_rate := (hM_rate p.1 (l + 1) (Nat.succ_pos l)).2
        have hl1_pos : (0 : ℝ) < (l + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos l)
        calc r_coord / (B : ℝ)
            ≤ (Real.logb 2 (M_p p.1 (l + 1) : ℝ) / ((l + 1 : ℕ) : ℝ)) / (B : ℝ) :=
              div_le_div_of_nonneg_right hp_rate (Nat.cast_nonneg B)
          _ = Real.logb 2 (M_p p.1 (l + 1) : ℝ) / (((l + 1 : ℕ) : ℝ) * (B : ℝ)) := by
              rw [div_div]
      exact Filter.le_liminf_of_le (by isBoundedDefault)
        (Filter.Eventually.of_forall fun l ↦ EReal.coe_le_coe_iff.mpr (hpt l))
    · have hsum_tendsto :
          Filter.Tendsto (fun l : ℕ ↦ ∑ p : CoordIdx K η,
              avgBlockError (iaDiscreteChannel K η hK5 s₀ B_H δ Q hQ1 d μ
                p.1.2.1.1 (coordRxCol hK5 p)) (C_p p (l + 1)))
            Filter.atTop (nhds 0) := by
        classical
        have hsum_tendsto_aux : ∀ s : Finset (CoordIdx K η),
            Filter.Tendsto (fun l : ℕ ↦ ∑ p ∈ s,
                avgBlockError (iaDiscreteChannel K η hK5 s₀ B_H δ Q hQ1 d μ
                  p.1.2.1.1 (coordRxCol hK5 p)) (C_p p (l + 1)))
              Filter.atTop (nhds 0) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert p s hp ih =>
            simp_rw [Finset.sum_insert hp]
            simpa using ((hC_err p).comp (Filter.tendsto_add_atTop_nat 1)).add ih
        exact hsum_tendsto_aux Finset.univ
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tendsto
        (fun l ↦ ?_) (fun l ↦ ?_)
      · rw [CoopBlockCode.errorProb_def]
        exact measureReal_nonneg
      · exact iaCoopBlockCode_errorProb_le hK5 hQ1 hδ_pos s₀ (fun p ↦ M_p p (l + 1))
          (fun p ↦ (hM_rate p (l + 1) (Nat.succ_pos l)).1) (fun p ↦ C_p p (l + 1)) μ
  refine ⟨R, hR_ach, ?_⟩
  have hcoordSigma :
      (∑ m : CoopMsgIdx K (halfLoad K), R m) = (N : ℝ) * (r_coord / (B : ℝ)) := by
    let e : CoordIdx K η ≃ Σ m : CoopMsgIdx K (halfLoad K), MsgFiber K η hK5 m :=
      { toFun := fun p ↦ ⟨p.1.toCoopMsg hK5, ⟨p, rfl⟩⟩
        invFun := fun q ↦ q.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨m, ⟨p, hp⟩⟩ ↦ by subst hp; rfl }
    dsimp only [R]
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul]
    congr 1
    norm_cast
    rw [← hN_eq, Fintype.card_congr e, Fintype.card_sigma]
  rw [hcoordSigma]
  have hlogP_pos : 0 < Real.logb 2 P := by linarith
  have hr_expand : r_coord =
      (1 - ε_out) * Real.logb 2 P + ((1 - ε_out) * Real.logb 2 (1 / A_G) - 2) := by
    dsimp only [r_coord]
    rw [div_eq_mul_inv, ← one_div, Real.logb_mul hP_pos.ne' (one_div_pos.mpr hA_G_pos).ne']
    ring
  have hbound_eps_out : (N : ℝ) / (B : ℝ) * (ε_out * Real.logb 2 P) ≤ (ε / 2) * Real.logb 2 P := by
    have hε_out_le : ε_out ≤ (ε * (B : ℝ)) / (4 * (N : ℝ)) := min_le_right _ _
    have h1 : (N : ℝ) / (B : ℝ) * ε_out ≤ ε / 4 := by
      calc (N : ℝ) / (B : ℝ) * ε_out
          ≤ (N : ℝ) / (B : ℝ) * ((ε * (B : ℝ)) / (4 * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hε_out_le (by positivity)
        _ = ε / 4 := by field_simp [hN_ne, hB_ne]
    calc (N : ℝ) / (B : ℝ) * (ε_out * Real.logb 2 P)
        = ((N : ℝ) / (B : ℝ) * ε_out) * Real.logb 2 P := by ring
      _ ≤ (ε / 4) * Real.logb 2 P := mul_le_mul_of_nonneg_right h1 hlogP_pos.le
      _ ≤ (ε / 2) * Real.logb 2 P := mul_le_mul_of_nonneg_right (by linarith) hlogP_pos.le
  have hia_eq : iaRateRatio K η = (N : ℝ) / (B : ℝ) := by
    rw [iaRateRatio_def]
  calc (iaRateRatio K η - ε) * Real.logb 2 P
      = ((N : ℝ) / (B : ℝ)) * Real.logb 2 P - ε * Real.logb 2 P := by rw [hia_eq]; ring
    _ = ((N : ℝ) / (B : ℝ)) * Real.logb 2 P -
          (ε / 2) * Real.logb 2 P - (ε / 2) * Real.logb 2 P := by
        ring
    _ ≤ ((N : ℝ) / (B : ℝ)) * Real.logb 2 P - (N : ℝ) / (B : ℝ) * (ε_out * Real.logb 2 P) +
          ((N : ℝ) / (B : ℝ)) * ((1 - ε_out) * Real.logb 2 (1 / A_G) - 2) := by
        linarith [hbound_eps_out, hP_tail]
    _ = (N : ℝ) * (r_coord / (B : ℝ)) := by
        rw [hr_expand]
        ring

/-! ### 3. Cooperative SDoF Lower Bound and Theorem 1 -/

/-- Cooperative SDoF achieved by the Section IV-B IA/ZF coding scheme for `5 ≤ K ≤ 15` and
`r = ⌊(K - 1)/2⌋`: `schemeSDoF K ≤ sdof K (halfLoad K) μ`. -/
theorem schemeSDoF_le_sdof {K H_max : ℕ} (hK5 : 5 ≤ K) (hK15 : K ≤ 15)
    {μ : Measure ℝ} (hμ : IsBoundedFadingLaw H_max μ) :
    schemeSDoF K ≤ sdof K (halfLoad K) μ := by
  have : IsProbabilityMeasure μ := hμ.isProb
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hten := tendsto_iaRateRatio hK5
  obtain ⟨η, hη_diff, hη1⟩ :=
    ((hten.eventually (Metric.ball_mem_nhds (schemeSDoF K) (by linarith : 0 < δ / 2))).and
      (Filter.eventually_ge_atTop 1)).exists
  have hia_ge : schemeSDoF K - δ / 2 ≤ iaRateRatio K η := by
    rw [Real.dist_eq, abs_lt] at hη_diff
    linarith [hη_diff.1]
  have hev_R := exists_achievable_coopSumRate_of_eta hK5 hK15 hμ η hη1 (ε := δ / 2) (by linarith)
  have hev_ratio : ∀ᶠ P : ℝ in Filter.atTop,
      schemeSDoF K - δ ≤
        sSup ((fun R : CoopMsgIdx K (halfLoad K) → ℝ ↦ ∑ m, R m) ''
          achievableCoopRates K (halfLoad K) μ P) / Real.logb 2 P := by
    filter_upwards [hev_R, Filter.eventually_gt_atTop (1 : ℝ)] with P ⟨R, hR, hR_sum⟩ hP1
    have hlogP : 0 < Real.logb 2 P := Real.logb_pos (by norm_num) hP1
    have hmem : (∑ m : CoopMsgIdx K (halfLoad K), R m) ∈
        (fun R : CoopMsgIdx K (halfLoad K) → ℝ ↦ ∑ m, R m) ''
          achievableCoopRates K (halfLoad K) μ P :=
      ⟨R, mem_achievableCoopRates_iff.mpr hR, rfl⟩
    have hle_sSup : (∑ m : CoopMsgIdx K (halfLoad K), R m) ≤
        sSup ((fun R : CoopMsgIdx K (halfLoad K) → ℝ ↦ ∑ m, R m) ''
          achievableCoopRates K (halfLoad K) μ P) :=
      le_csSup (bddAbove_sum_achievableCoopRates hμ P) hmem
    have hdiv : iaRateRatio K η - δ / 2 ≤
        sSup ((fun R : CoopMsgIdx K (halfLoad K) → ℝ ↦ ∑ m, R m) ''
          achievableCoopRates K (halfLoad K) μ P) / Real.logb 2 P := by
      rw [le_div_iff₀ hlogP]
      exact hR_sum.trans hle_sSup
    linarith
  have hle_limsup : schemeSDoF K - δ ≤ sdof K (halfLoad K) μ := by
    rw [sdof_def]
    exact Filter.le_limsup_of_frequently_le hev_ratio.frequently
      (isBoundedUnder_sdofRatio_le (K := K) (r := halfLoad K) hμ)
  linarith

/-- **Theorem 1 (Eq. (12), `isit2026_ver7.tex:258–270`)**: for all `5 ≤ K ≤ 15`,
`r = ⌊(K - 1)/2⌋`, and bounded fading `IsBoundedFadingLaw H_max μ`, the combinatorial NDT is
achievable and satisfies `combinatorialNDT K (halfLoad K) μ ≤ achievableNDTBound K (halfLoad K)`. -/
theorem combinatorialNDT_le_achievableNDTBound {K H_max : ℕ} (hK5 : 5 ≤ K) (hK15 : K ≤ 15)
    {μ : Measure ℝ} (hμ : IsBoundedFadingLaw H_max μ) :
    {Δ | IsAchievableCombinatorialNDT K (halfLoad K) μ Δ}.Nonempty ∧
      combinatorialNDT K (halfLoad K) μ ≤ achievableNDTBound K (halfLoad K) := by
  have hr1 : 1 ≤ halfLoad K := le_trans (by decide) (two_le_halfLoad hK5)
  have hrK : halfLoad K < K := by rw [halfLoad_def]; omega
  have hscheme_pos : 0 < schemeSDoF K := by
    have hKR : (5 : ℝ) ≤ K := by exact_mod_cast hK5
    rw [schemeSDoF_def]
    rcases Nat.even_or_odd K with he | ho
    · rw [schemeNodeDoF_of_even he]
      have hKm2 : 0 < (K : ℝ) - 2 := by linarith
      positivity
    · rw [schemeNodeDoF_of_odd ho]
      have hKm1 : 0 < (K : ℝ) - 1 := by linarith
      have hKm2 : 0 < (K : ℝ) - 2 := by linarith
      positivity
  have hbridge := combinatorialNDT_le_div_of_le_sdof hr1 hrK hμ hscheme_pos
    (schemeSDoF_le_sdof hK5 hK15 hμ)
  rwa [one_sub_div_div_schemeSDoF_eq_achievableNDTBound hK5] at hbridge

/-- **Theorem 1 (Eq. (12), `isit2026_ver7.tex:258–270`) on operational NDT**: for all
`5 ≤ K ≤ 15`, `r = ⌊(K - 1)/2⌋`, and bounded fading `IsBoundedFadingLaw H_max μ`,
`optimalNDT K (halfLoad K : ℝ) μ ≤ achievableNDTBound K (halfLoad K)`. -/
theorem optimalNDT_le_achievableNDTBound {K H_max : ℕ} (hK5 : 5 ≤ K) (hK15 : K ≤ 15)
    {μ : Measure ℝ} (hμ : IsBoundedFadingLaw H_max μ) :
    optimalNDT K (halfLoad K : ℝ) μ ≤ achievableNDTBound K (halfLoad K) := by
  have hrK : halfLoad K ≤ K := by rw [halfLoad_def]; omega
  obtain ⟨hne, hle⟩ := combinatorialNDT_le_achievableNDTBound hK5 hK15 hμ
  exact (optimalNDT_le_combinatorialNDT hrK hne).trans hle

/-- Concrete non-vacuity and specialization of Theorem 1 and Corollary 1 under the uniform
fading law on `(-1, 1]` (`H_max = 1`) for `K = 5` and `K = 6`. -/
theorem uniformMeasure_theorem1_corollary1_witness :
    let μ := TauCeti.Probability.uniformMeasure (-1 : ℝ) (1 : ℝ)
    IsBoundedFadingLaw 1 μ ∧
      optimalNDT 5 (halfLoad 5 : ℝ) μ ≤ achievableNDTBound 5 (halfLoad 5) ∧
      optimalNDT 6 (halfLoad 6 : ℝ) μ ≤ achievableNDTBound 6 (halfLoad 6) ∧
      achievableNDTBound 5 (halfLoad 5) < nonCoopConverseNDTBound 5 (halfLoad 5) ∧
      achievableNDTBound 6 (halfLoad 6) < nonCoopConverseNDTBound 6 (halfLoad 6) := by
  have hμ :
      IsBoundedFadingLaw 1 (TauCeti.Probability.uniformMeasure (-(1 : ℕ) : ℝ) ((1 : ℕ) : ℝ)) :=
    isBoundedFadingLaw_uniformMeasure Nat.one_pos
  norm_num only [Nat.cast_one] at hμ
  exact ⟨hμ,
    optimalNDT_le_achievableNDTBound (by decide) (by decide) hμ,
    optimalNDT_le_achievableNDTBound (by decide) (by decide) hμ,
    achievableNDTBound_lt_nonCoopConverseNDTBound (by decide),
    achievableNDTBound_lt_nonCoopConverseNDTBound (by decide)⟩

end Papers.arxiv_2601_11844
