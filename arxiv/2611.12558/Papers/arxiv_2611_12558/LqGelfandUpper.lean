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

public import Papers.arxiv_2611_12558.LqGelfandUpperAux
public import Papers.arxiv_2611_12558.LqGelfandAux
public import Papers.arxiv_2611_12558.WienerGelfandSubtwo

import Papers.arxiv_2611_12558.Defs
import Papers.arxiv_2611_12558.Embeddings
import Papers.arxiv_2611_12558.HarmonicAnalysis
import Papers.arxiv_2611_12558.TrigApproxTail
import Papers.arxiv_2611_12558.HarmonicAndApprox
import Papers.arxiv_2611_12558.GelfandProps
import Papers.arxiv_2611_12558.GelfandBlocks
import Papers.arxiv_2611_12558.WienerGelfand
import Papers.arxiv_2611_12558.WienerGelfandSubtwoAux

/-!
# Upper Bound for Gelfand Numbers in $L_q(\mathbb{T}^d)$ ($2 \leq q < \infty$)

This file proves the upper bound of Theorem `thm:gel_L_q>2`
(`quasiGelfandNumber_wiener_lq_gt_two_upper`)
for `0 < θ ≤ 2 ≤ q < ∞` and `r > 1/2 - 1/q + (1 - 1/θ)_+`, covering the cases `q = 2`,
`0 < θ ≤ 1`, `1 < θ < 2`, and `θ = 2`.
-/

noncomputable section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2611_12558

public section

private theorem lq_gt_two_upper_mid {d : ℕ} (hd : 1 ≤ d) {r : ℝ} {θ q : ℝ≥0∞}
    (h1θ : 1 < θ) (hθ2 : θ < 2) (hq2 : 2 < q) (hqtop : q ≠ ⊤) [Fact (1 ≤ q)]
    (hEmb : HasWeightedEmbedding θ 1 r)
    (hr : 1 / 2 - 1 / q.toReal + max 0 (1 - PaperLib.NormedSpace.invExponent θ) < r) :
    let α : ℝ := r - 1 + 1 / q.toReal + PaperLib.NormedSpace.invExponent θ
    let β : ℝ := ((d - 1 : ℕ) : ℝ) * (r - 1 / 2 + 1 / q.toReal)
    AsympLe
      (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber (toLp d r (lt_trans zero_lt_one h1θ)
        hEmb (q := q)) m).toReal)
      (powLog α β) := by
  intro α β
  have hθ : 0 < θ := lt_trans zero_lt_one h1θ
  have hθtop : θ ≠ ⊤ := (lt_trans hθ2 (by norm_num)).ne
  have h1θ_r : 1 < θ.toReal := by simpa using ENNReal.toReal_strict_mono hθtop h1θ
  have hθ2_r : θ.toReal < 2 := by simpa using ENNReal.toReal_strict_mono (by norm_num) hθ2
  have h2_lt_qR : 2 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqtop hq2
  have hqR_pos : 0 < q.toReal := lt_trans two_pos h2_lt_qR
  have h2_pos : (0 : ℝ≥0∞) < 2 := by norm_num
  have hinv_θ : PaperLib.NormedSpace.invExponent θ = 1 / θ.toReal :=
    PaperLib.NormedSpace.invExponent_of_ne_top hθtop
  set δ₂ : ℝ := 1 / θ.toReal - 1 / 2
  have hδ₂ : 0 < δ₂ := sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) hθ2_r)
  set γ : ℝ := 1 - 1 / θ.toReal
  have hγ_pos : 0 < γ :=
    sub_pos.mpr ((one_div_lt_one_div_of_lt zero_lt_one h1θ_r).trans_eq one_div_one)
  have hr_sub : 0 < r - 3 / 2 + 1 / q.toReal + 1 / θ.toReal := by
    have h1 : 1 - PaperLib.NormedSpace.invExponent θ ≤
      max 0 (1 - PaperLib.NormedSpace.invExponent θ) :=
      le_max_right _ _
    have hr' := hr
    rw [hinv_θ] at h1 hr'
    linarith
  have hα_eq : α = 1 / 2 + (r - 3 / 2 + 1 / q.toReal + 1 / θ.toReal) := by
    dsimp [α]; rw [hinv_θ]; ring
  have hα_eq2 : α = r - 1 / 2 + 1 / q.toReal + δ₂ := by
    dsimp [α, δ₂]; rw [hinv_θ]; ring
  obtain ⟨K_fn, C_t, n_t, hCt, hK_props, htail⟩ :=
    tail_bound_of_hypCross_asymp hd hθ hq2 hqtop hEmb hr
  obtain ⟨cL, hcL, nL, hLcard⟩ :=
    (asympLe_iff _ _).mp ((asympEq_iff _ _).mp (invLayerIndex_asymp d hd).1).1
  obtain ⟨Cu, hCu, hCu_bound⟩ := layerCard_upper_bound hd
  obtain ⟨Cl, hCl, nl, hnl_card⟩ := two_rpow_invLayerIndex_mul_rpow d hd
  obtain ⟨_c₁, c₂, _hc₁, hc₂, hvyb⟩ := vybiral_lpFiniteId_lt_two_bounds h1θ_r hθ2_r le_rfl
  obtain ⟨C_inv, hC_inv, n_inv, hn_inv⟩ := (asympLe_iff _ _).mp
    ((asympEq_iff _ _).mp (rpow_invLayerIndex_asymp d hd α)).1
  obtain ⟨C_inv_log, hC_inv_log, n_inv_log, hn_inv_log⟩ := (asympLe_iff _ _).mp
    ((asympEq_iff _ _).mp (invLayerIndex_rpow_asymp d hd (-δ₂ * ((d - 1 : ℕ) : ℝ)))).1
  obtain ⟨C₀, hC₀_ge, hC₀_val⟩ : ∃ C₀ : ℕ, 1 ≤ C₀ ∧
      2 * cL + 1 + 2 * Cl ≤ (C₀ : ℝ) := by
    refine ⟨Nat.ceil (max 1 (2 * cL + 1 + 2 * Cl)), Nat.ceil_pos.mpr (by positivity),
      (le_max_right _ _).trans (Nat.le_ceil _)⟩
  let ρ_g : ℝ := (2 : ℝ) ^ (-(r - 3 / 2 + 1 / q.toReal + 1 / θ.toReal) * q.toReal)
  have hρ_g0 : 0 < ρ_g := Real.rpow_pos_of_pos two_pos _
  have hρ_g1 : ρ_g < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by nlinarith)
  let S_g_inf : ℝ := ∑' u : ℕ, ρ_g ^ u * ((u + 1 : ℕ) : ℝ) ^ (q.toReal +
    ((d - 1 : ℕ) : ℝ) * γ * q.toReal)
  let S_g : ℝ := ρ_g * (2 : ℝ) ^ (((d - 1 : ℕ) : ℝ) * γ * q.toReal) * max S_g_inf 1
  have hS_g_pos : 0 < S_g := by positivity
  let K_c : ℝ := (2 : ℝ) ^ (r * (d : ℝ)) * c₂ * Cu ^ γ
  let C_b' : ℝ := K_c * S_g ^ (1 / q.toReal)
  let C_b : ℝ := C_b' * C_inv * C_inv_log
  have hCb : 0 < C_b := by positivity
  let m_mid : ℕ → ℕ → ℕ := fun n j ↦
    ⌈((j - invLayerIndex d n : ℕ) : ℝ) ^ (-2 : ℝ) *
      (2 : ℝ) ^ (invLayerIndex d n : ℝ) *
      (invLayerIndex d n : ℝ) ^ ((d - 1 : ℕ) : ℝ)⌉₊
  let B_mid : ℕ → ℕ → ℝ := fun n j ↦
    K_c * (2 : ℝ) ^ (-(invLayerIndex d n : ℝ) / 2) *
      (invLayerIndex d n : ℝ) ^ (-((d - 1 : ℕ) : ℝ) / 2) *
      ((j - invLayerIndex d n : ℕ) : ℝ) *
      (2 : ℝ) ^ (-(r - γ) * (j : ℝ)) *
      (j : ℝ) ^ (((d - 1 : ℕ) : ℝ) * γ)
  obtain ⟨nL1, hnL1_all⟩ := invLayerIndex_bounds d hd
  have hnL1 : ∀ n : ℕ, nL1 ≤ n → 1 ≤ invLayerIndex d n := fun n hn ↦ (hnL1_all n hn).1
  let n₀ := max (max (max nL nl) (max n_t nL1)) (max n_inv n_inv_log)
  refine AsympLe.trans (wiener_lq_gt_two_dyadic_upper hθ hq2 hqtop hEmb α β C₀ n₀ hC₀_ge
      m_mid B_mid K_fn C_b C_t hCb hCt ?_) ?_
  · intro n hn
    have hnL : nL ≤ n :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn))
    have hnl : nl ≤ n :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn))
    have hnt : n_t ≤ n :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
    have hnL1' : nL1 ≤ n :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
    have hn_inv' : n_inv ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
    have hn_inv_log' : n_inv_log ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
    set L := invLayerIndex d n
    set K := K_fn n
    have hL1 : 1 ≤ L := hnL1 n hnL1'
    have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
    obtain ⟨hLK, hK2n⟩ := hK_props n hnt
    refine ⟨hLK, ?_, ?_, ?_, htail n hnt⟩
    · have h_sum1 : ∑ j ∈ Finset.range (L + 1), (layerCard d j : ℝ) ≤ 2 * cL * (2 : ℝ) ^ n := by
        have hlc : (layerCard d L : ℝ) ≤ cL * (2 : ℝ) ^ n := hLcard n hnL
        have hsum_nat : ∑ j ∈ Finset.range (L + 1), layerCard d j ≤ 2 * layerCard d L := by
          have := sum_layerCard_le d L hd
          simpa [Nat.succ_eq_add_one] using this
        calc (∑ j ∈ Finset.range (L + 1), (layerCard d j : ℝ))
            = ((∑ j ∈ Finset.range (L + 1), layerCard d j : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ (2 * layerCard d L : ℕ) := by exact_mod_cast hsum_nat
          _ = 2 * (layerCard d L : ℝ) := by push_cast; rfl
          _ ≤ 2 * (cL * (2 : ℝ) ^ n) := by gcongr
          _ = 2 * cL * (2 : ℝ) ^ n := by ring
      have h_sum2 : ∑ j ∈ Finset.Icc (L + 1) K, (m_mid n j : ℝ) ≤ (1 + 2 * Cl) * (2 : ℝ) ^ n := by
        have hm_le (j : ℕ) (hj : j ∈ Finset.Icc (L + 1) K) :
            (m_mid n j : ℝ) ≤ 1 + ((j - L : ℕ) : ℝ) ^ (-2 : ℝ) *
              ((2 : ℝ) ^ (L : ℝ) * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ)) := by
          have harg_nn : 0 ≤ ((j - L : ℕ) : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ (L : ℝ) *
              (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by positivity
          exact (Nat.ceil_lt_add_one harg_nn).le.trans_eq (by ring)
        have h_invsq : ∑ j ∈ Finset.Icc (L + 1) K, ((j - L : ℕ) : ℝ) ^ (-2 : ℝ) ≤ 2 := by
          have h_nat : ∑ j ∈ Finset.Icc (L + 1) K, ((j - L : ℕ) : ℝ) ^ (-2 : ℝ) ≤
              ∑ u ∈ Finset.range (K - L), ((u + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
            rw [sum_Icc_eq_sum_range_add]
            refine Finset.sum_le_sum fun u _ ↦ le_of_eq ?_
            rw [show L + 1 + u - L = u + 1 by omega]
          have h_range_le : ∑ u ∈ Finset.range (K - L), ((u + 1 : ℕ) : ℝ) ^ (-2 : ℝ) ≤ 2 := by
            clear * -
            have h1 : ∀ m : ℕ, 1 ≤ m → ∑ u ∈ Finset.range m, ((u + 1 : ℕ) : ℝ) ^ (-2 : ℝ) ≤
                2 - 1 / (m : ℝ) := by
              intro m hm
              induction m with
              | zero => omega
              | succ m' ihm =>
                rcases eq_or_lt_of_le hm with h0 | h1'
                · have hm0 : m' = 0 := by omega
                  subst hm0; norm_num
                · rw [Finset.sum_range_succ]
                  have hm'_ge : 1 ≤ m' := by omega
                  have hpos1 : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'_ge
                  have hpos2 : (0 : ℝ) < ((m' + 1 : ℕ) : ℝ) := by positivity
                  have hterm : ((m' + 1 : ℕ) : ℝ) ^ (-2 : ℝ) ≤
                      1 / (m' : ℝ) - 1 / ((m' + 1 : ℕ) : ℝ) := by
                    have hpow : ((m' + 1 : ℕ) : ℝ) ^ (-2 : ℝ) =
                        (((m' + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
                      rw [Real.rpow_neg hpos2.le, ← Real.rpow_natCast]; norm_num
                    rw [hpow, one_div, one_div, inv_sub_inv hpos1.ne' hpos2.ne',
                      le_div_iff₀ (mul_pos hpos1 hpos2), inv_mul_le_iff₀ (pow_pos hpos2 2)]
                    push_cast; nlinarith
                  linarith [ihm hm'_ge]
            rcases Nat.eq_zero_or_pos (K - L) with h0 | hpos
            · rw [h0]; norm_num
            · exact (h1 (K - L) hpos).trans (sub_le_self 2 (by positivity))
          exact h_nat.trans h_range_le
        have hnl' : (2 : ℝ) ^ L * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) ≤ Cl * (2 : ℝ) ^ n := hnl_card n hnl
        calc ∑ j ∈ Finset.Icc (L + 1) K, (m_mid n j : ℝ)
            ≤ ∑ j ∈ Finset.Icc (L + 1) K, (1 + ((j - L : ℕ) : ℝ) ^ (-2 : ℝ) *
                ((2 : ℝ) ^ (L : ℝ) * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ))) := Finset.sum_le_sum hm_le
          _ = ((Finset.Icc (L + 1) K).card : ℝ) +
                (∑ j ∈ Finset.Icc (L + 1) K, ((j - L : ℕ) : ℝ) ^ (-2 : ℝ)) *
                  ((2 : ℝ) ^ (L : ℝ) * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ)) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
                  ← Finset.sum_mul]
          _ ≤ (K : ℝ) + 2 * ((2 : ℝ) ^ (L : ℝ) * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ)) := by
                have hcard : ((Finset.Icc (L + 1) K).card : ℝ) ≤ K := by
                  have hsub : (Finset.Icc (L + 1) K).card ≤ K := by
                    rw [Nat.card_Icc]; omega
                  exact_mod_cast hsub
                gcongr
          _ ≤ (2 : ℝ) ^ n + 2 * (Cl * (2 : ℝ) ^ n) := by
                have h2Ln : (2 : ℝ) ^ (L : ℝ) = (2 : ℝ) ^ L := Real.rpow_natCast 2 L
                rw [h2Ln]
                exact add_le_add hK2n (mul_le_mul_of_nonneg_left hnl' zero_le_two)
          _ = (1 + 2 * Cl) * (2 : ℝ) ^ n := by ring
      have htot_real : ((∑ j ∈ Finset.range (L + 1), layerCard d j +
          ∑ j ∈ Finset.Icc (L + 1) K, m_mid n j : ℕ) : ℝ) ≤ ((C₀ * 2 ^ n : ℕ) : ℝ) := by
        push_cast
        calc ∑ j ∈ Finset.range (L + 1), (layerCard d j : ℝ) +
              ∑ j ∈ Finset.Icc (L + 1) K, (m_mid n j : ℝ)
            ≤ 2 * cL * (2 : ℝ) ^ n + (1 + 2 * Cl) * (2 : ℝ) ^ n := add_le_add h_sum1 h_sum2
          _ = (2 * cL + 1 + 2 * Cl) * (2 : ℝ) ^ n := by ring
          _ ≤ (C₀ : ℝ) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hC₀_val (by positivity)
      exact_mod_cast htot_real
    · intro j hj
      have hj_lo : L + 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj1 : 1 ≤ j := le_trans (by omega : 1 ≤ L + 1) hj_lo
      have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
      have hjL_pos : (0 : ℝ) < ((j - L : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j - L)
      refine ⟨by positivity, ?_⟩
      set N := layerCard d j
      have hN_le : (N : ℝ) ≤ Cu * (2 : ℝ) ^ j * (j : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by
        have := hCu_bound j hj1; simpa [N] using this
      have hm_arg_pos : 0 < ((j - L : ℕ) : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ (L : ℝ) *
          (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by positivity
      have hm_ge : ((j - L : ℕ) : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ (L : ℝ) *
          (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) ≤ (m_mid n j : ℝ) := Nat.le_ceil _
      have hm1 : 1 ≤ m_mid n j := Nat.ceil_pos.mpr hm_arg_pos
      by_cases hmN : m_mid n j < N
      · have hr_pos_nn : 0 ≤ r := by
          have : 0 ≤ 1 / 2 - 1 / q.toReal := by
            linarith [one_div_lt_one_div_of_lt two_pos h2_lt_qR]
          linarith [le_max_left (0 : ℝ) (1 - PaperLib.NormedSpace.invExponent θ)]
        have hb : ∀ k ∈ hypLayer d j,
            omegaWeight k ^ (-r) ≤ (2 : ℝ) ^ (r * (d : ℝ)) * (2 : ℝ) ^ (-r * (j : ℝ)) := by
          intro k hk
          obtain ⟨hlow, _⟩ := omegaWeight_mem_hypLayer_bounds hk
          have h1 : omegaWeight k ^ (-r) ≤ ((2 : ℝ) ^ ((j : ℝ) - (d : ℝ))) ^ (-r) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos zero_lt_two _)
              hlow (neg_nonpos.mpr hr_pos_nn)
          calc omegaWeight k ^ (-r)
              ≤ ((2 : ℝ) ^ ((j : ℝ) - (d : ℝ))) ^ (-r) := h1
            _ = (2 : ℝ) ^ (((j : ℝ) - (d : ℝ)) * (-r)) := by rw [← Real.rpow_mul zero_le_two]
            _ = (2 : ℝ) ^ (r * (d : ℝ) + -r * (j : ℝ)) := by congr 1; ring
            _ = (2 : ℝ) ^ (r * (d : ℝ)) * (2 : ℝ) ^ (-r * (j : ℝ)) := Real.rpow_add two_pos _ _
        have hblk := quasiGelfandNumber_blockDiagOp_le (hypLayer d j) hθ h2_pos
          (by positivity : 0 ≤ (2 : ℝ) ^ (r * (d : ℝ)) * (2 : ℝ) ^ (-r * (j : ℝ))) hb (m_mid n j)
        rw [card_hypLayer] at hblk
        have hvy := (hvyb N (m_mid n j) hm1 hmN).2
        have h2_eq : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
        rw [ENNReal.ofReal_toReal hθtop, h2_eq] at hvy
        have hprod_le := mul_le_mul' (le_refl (ENNReal.ofReal ((2 : ℝ) ^ (r * (d : ℝ)) *
            (2 : ℝ) ^ (-r * (j : ℝ))))) hvy
        rw [← ENNReal.ofReal_mul (by positivity)] at hprod_le
        refine (hblk.trans hprod_le).trans (ENNReal.ofReal_le_ofReal ?_)
        have hexp_one : (1 / θ.toReal - 1 / (2 : ℝ)) / (1 / θ.toReal - 1 / (2 : ℝ)) = 1 :=
          div_self hδ₂.ne'
        rw [hexp_one, Real.rpow_one]
        have h_min : min 1 ((N : ℝ) ^ (1 - 1 / θ.toReal) * (m_mid n j : ℝ) ^ (-(1 / 2 : ℝ))) ≤
            (N : ℝ) ^ γ * (m_mid n j : ℝ) ^ (-(1 / 2 : ℝ)) := by
          simp only [γ]
          exact min_le_right 1 ((N : ℝ) ^ (1 - 1 / θ.toReal) * (m_mid n j : ℝ) ^ (-(1 / 2 : ℝ)))
        have hN_pow : (N : ℝ) ^ γ ≤ Cu ^ γ * (2 : ℝ) ^ (γ * (j : ℝ)) *
            (j : ℝ) ^ (((d - 1 : ℕ) : ℝ) * γ) := by
          calc (N : ℝ) ^ γ
              ≤ (Cu * (2 : ℝ) ^ j * (j : ℝ) ^ ((d - 1 : ℕ) : ℝ)) ^ γ :=
                Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le hγ_pos.le
            _ = Cu ^ γ * ((2 : ℝ) ^ j) ^ γ * ((j : ℝ) ^ ((d - 1 : ℕ) : ℝ)) ^ γ := by
                rw [Real.mul_rpow (by positivity) (by positivity),
                  Real.mul_rpow (by positivity) (by positivity)]
            _ = Cu ^ γ * (2 : ℝ) ^ (γ * (j : ℝ)) * (j : ℝ) ^ (((d - 1 : ℕ) : ℝ) * γ) := by
                rw [← Real.rpow_natCast 2 j, ← Real.rpow_mul zero_le_two,
                  ← Real.rpow_mul hj_pos.le, mul_comm (j : ℝ) γ]
        have hm_pow : (m_mid n j : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((j - L : ℕ) : ℝ) *
            (2 : ℝ) ^ (-(L : ℝ) / 2) * (L : ℝ) ^ (-((d - 1 : ℕ) : ℝ) / 2) := by
          have hm_le' : (m_mid n j : ℝ) ^ (-(1 / 2 : ℝ)) ≤
              (((j - L : ℕ) : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ (L : ℝ) *
                (L : ℝ) ^ ((d - 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hm_arg_pos hm_ge (by norm_num)
          refine hm_le'.trans_eq ?_
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul hjL_pos.le, ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hLpos.le]
          have h1 : (-2 : ℝ) * -(1 / 2 : ℝ) = 1 := by norm_num
          have h2 : (L : ℝ) * -(1 / 2 : ℝ) = -(L : ℝ) / 2 := by ring
          have h3 : ((d - 1 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -((d - 1 : ℕ) : ℝ) / 2 := by ring
          rw [h1, Real.rpow_one, h2, h3]
        calc (2 : ℝ) ^ (r * (d : ℝ)) * (2 : ℝ) ^ (-r * (j : ℝ)) *
              (c₂ * min 1 ((N : ℝ) ^ (1 - 1 / θ.toReal) * (m_mid n j : ℝ) ^ (-(1 / 2 : ℝ))))
            ≤ (2 : ℝ) ^ (r * (d : ℝ)) * (2 : ℝ) ^ (-r * (j : ℝ)) *
                (c₂ * ((N : ℝ) ^ γ * (m_mid n j : ℝ) ^ (-(1 / 2 : ℝ)))) := by gcongr
          _ ≤ (2 : ℝ) ^ (r * (d : ℝ)) * (2 : ℝ) ^ (-r * (j : ℝ)) *
                (c₂ * ((Cu ^ γ * (2 : ℝ) ^ (γ * (j : ℝ)) * (j : ℝ) ^ (((d - 1 : ℕ) : ℝ) * γ)) *
                  (((j - L : ℕ) : ℝ) * (2 : ℝ) ^ (-(L : ℝ) / 2) *
                    (L : ℝ) ^ (-((d - 1 : ℕ) : ℝ) / 2)))) := by gcongr
          _ = K_c * (2 : ℝ) ^ (-(L : ℝ) / 2) * (L : ℝ) ^ (-((d - 1 : ℕ) : ℝ) / 2) *
                ((j - L : ℕ) : ℝ) * ((2 : ℝ) ^ (-r * (j : ℝ)) * (2 : ℝ) ^ (γ * (j : ℝ))) *
                (j : ℝ) ^ (((d - 1 : ℕ) : ℝ) * γ) := by dsimp [K_c]; ring
          _ = B_mid n j := by
                rw [← Real.rpow_add two_pos,
                  show -r * (j : ℝ) + γ * (j : ℝ) = -(r - γ) * (j : ℝ) by ring]
      · have hNm : N ≤ m_mid n j := le_of_not_gt hmN
        have hzero : PaperLib.NormedSpace.quasiGelfandNumber
            (blockDiagOp d r (hypLayer d j) hθ h2_pos) (m_mid n j) = 0 := by
          have := PaperLib.NormedSpace.antitone_quasiGelfandNumber
            (blockDiagOp d r (hypLayer d j) hθ h2_pos) hNm
          rw [blockDiagOp_hypLayer_quasiGelfandNumber_zero hθ h2_pos j] at this
          exact le_antisymm this bot_le
        rw [hzero]
        exact bot_le
    · have hsum_term (j : ℕ) (hj : j ∈ Finset.Icc (L + 1) K) :
          ((2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) * B_mid n j) ^ q.toReal =
          (K_c * (2 : ℝ) ^ (-(L : ℝ) / 2) * (L : ℝ) ^ (-((d - 1 : ℕ) : ℝ) / 2)) ^ q.toReal *
            (((j - L : ℕ) : ℝ) ^ q.toReal * ρ_g ^ (j : ℝ) *
              (j : ℝ) ^ (((d - 1 : ℕ) : ℝ) * γ * q.toReal)) := by
        have hjpos : (0 : ℝ) < j := by
          have := (Finset.mem_Icc.mp hj).1; exact_mod_cast (by omega : 0 < j)
        have hjL_nn : (0 : ℝ) ≤ ((j - L : ℕ) : ℝ) := Nat.cast_nonneg _
        have hcomb : (2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) *
            (2 : ℝ) ^ (-(r - γ) * (j : ℝ)) =
            (2 : ℝ) ^ (-(r - 3 / 2 + 1 / q.toReal + 1 / θ.toReal) * (j : ℝ)) := by
          rw [← Real.rpow_add two_pos]
          congr 1; dsimp [γ]; ring
        have hρj : ρ_g ^ (j : ℝ) =
            ((2 : ℝ) ^ (-(r - 3 / 2 + 1 / q.toReal + 1 / θ.toReal) * (j : ℝ))) ^ q.toReal := by
          dsimp [ρ_g]
          rw [← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
          congr 1; ring
        have hrearr : (2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) * B_mid n j =
            (K_c * (2 : ℝ) ^ (-(L : ℝ) / 2) * (L : ℝ) ^ (-((d - 1 : ℕ) : ℝ) / 2)) *
              (((j - L : ℕ) : ℝ) *
                (2 : ℝ) ^ (-(r - 3 / 2 + 1 / q.toReal + 1 / θ.toReal) * (j : ℝ)) *
                (j : ℝ) ^ (((d - 1 : ℕ) : ℝ) * γ)) := by
          dsimp only [B_mid]
          calc (2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) *
                (K_c * (2 : ℝ) ^ (-(L : ℝ) / 2) * (L : ℝ) ^ (-((d - 1 : ℕ) : ℝ) / 2) *
                  ((j - L : ℕ) : ℝ) * (2 : ℝ) ^ (-(r - γ) * (j : ℝ)) *
                  (j : ℝ) ^ (((d - 1 : ℕ) : ℝ) * γ))
              = (K_c * (2 : ℝ) ^ (-(L : ℝ) / 2) * (L : ℝ) ^ (-((d - 1 : ℕ) : ℝ) / 2)) *
                  (((j - L : ℕ) : ℝ) *
                    ((2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) *
                      (2 : ℝ) ^ (-(r - γ) * (j : ℝ))) *
                    (j : ℝ) ^ (((d - 1 : ℕ) : ℝ) * γ)) := by ring
            _ = _ := by rw [hcomb]
        rw [hrearr, Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← hρj, ← Real.rpow_mul hjpos.le]
      have hgeom := sum_geom_mul_rpow_Icc hρ_g0 hρ_g1 hqR_pos.le
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg (d - 1)) hγ_pos.le) hqR_pos.le) L K hL1
      have hρL : ρ_g ^ (L : ℝ) =
          ((2 : ℝ) ^ (-(r - 3 / 2 + 1 / q.toReal + 1 / θ.toReal) * (L : ℝ))) ^ q.toReal := by
        dsimp only [ρ_g]
        rw [← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
        congr 1; ring
      have h_Sg_eq : S_g = (S_g ^ (1 / q.toReal)) ^ q.toReal := by
        rw [← Real.rpow_mul hS_g_pos.le, one_div_mul_cancel hqR_pos.ne', Real.rpow_one]
      have h2_comb : (2 : ℝ) ^ (-(L : ℝ) / 2) *
          (2 : ℝ) ^ (-(r - 3 / 2 + 1 / q.toReal + 1 / θ.toReal) * (L : ℝ)) =
          (2 : ℝ) ^ (-α * (L : ℝ)) := by
        rw [← Real.rpow_add two_pos]
        congr 1; rw [hα_eq]; ring
      have hL_comb : (L : ℝ) ^ (-((d - 1 : ℕ) : ℝ) / 2) * (L : ℝ) ^ (((d - 1 : ℕ) : ℝ) * γ) =
          (L : ℝ) ^ (-δ₂ * ((d - 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hLpos]
        congr 1; dsimp only [δ₂, γ]; ring
      have hsum_L : (∑ j ∈ Finset.Icc (L + 1) K,
          ((2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) * B_mid n j) ^ q.toReal) ^
            (1 / q.toReal) ≤
          C_b' * ((2 : ℝ) ^ (-α * (L : ℝ)) * (L : ℝ) ^ (-δ₂ * ((d - 1 : ℕ) : ℝ))) := by
        have hinner : ∑ j ∈ Finset.Icc (L + 1) K,
            ((2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) * B_mid n j) ^ q.toReal ≤
            (C_b' * ((2 : ℝ) ^ (-α * (L : ℝ)) *
              (L : ℝ) ^ (-δ₂ * ((d - 1 : ℕ) : ℝ)))) ^ q.toReal := by
          rw [Finset.sum_congr rfl hsum_term, ← Finset.mul_sum]
          calc (K_c * (2 : ℝ) ^ (-(L : ℝ) / 2) * (L : ℝ) ^ (-((d - 1 : ℕ) : ℝ) / 2)) ^ q.toReal *
                ∑ j ∈ Finset.Icc (L + 1) K,
                  ((j - L : ℕ) : ℝ) ^ q.toReal * ρ_g ^ (j : ℝ) *
                    (j : ℝ) ^ (((d - 1 : ℕ) : ℝ) * γ * q.toReal)
              ≤ (K_c * (2 : ℝ) ^ (-(L : ℝ) / 2) * (L : ℝ) ^ (-((d - 1 : ℕ) : ℝ) / 2)) ^ q.toReal *
                  (S_g * (ρ_g ^ (L : ℝ) *
                    (L : ℝ) ^ (((d - 1 : ℕ) : ℝ) * γ * q.toReal))) :=
                mul_le_mul_of_nonneg_left hgeom (by positivity)
            _ = (K_c * (2 : ℝ) ^ (-(L : ℝ) / 2) * (L : ℝ) ^ (-((d - 1 : ℕ) : ℝ) / 2)) ^ q.toReal *
                  ((S_g ^ (1 / q.toReal)) ^ q.toReal *
                    (((2 : ℝ) ^ (-(r - 3 / 2 + 1 / q.toReal + 1 / θ.toReal) * (L : ℝ))) ^ q.toReal *
                      ((L : ℝ) ^ (((d - 1 : ℕ) : ℝ) * γ)) ^ q.toReal)) := by
                  rw [← h_Sg_eq, hρL, ← Real.rpow_mul hLpos.le]
            _ = (C_b' * ((2 : ℝ) ^ (-α * (L : ℝ)) *
                  (L : ℝ) ^ (-δ₂ * ((d - 1 : ℕ) : ℝ)))) ^ q.toReal := by
                  have hA : 0 ≤ K_c * (2 : ℝ) ^ (-(L : ℝ) / 2) *
                      (L : ℝ) ^ (-((d - 1 : ℕ) : ℝ) / 2) := by positivity
                  have hB : 0 ≤ S_g ^ (1 / q.toReal) := by positivity
                  have hC : 0 ≤ (2 : ℝ) ^
                      (-(r - 3 / 2 + 1 / q.toReal + 1 / θ.toReal) * (L : ℝ)) := by positivity
                  have hD : 0 ≤ (L : ℝ) ^ (((d - 1 : ℕ) : ℝ) * γ) := by positivity
                  rw [← Real.mul_rpow hC hD, ← Real.mul_rpow hB (mul_nonneg hC hD),
                    ← Real.mul_rpow hA (mul_nonneg hB (mul_nonneg hC hD))]
                  dsimp only [C_b']
                  congr 1
                  calc K_c * (2 : ℝ) ^ (-(L : ℝ) / 2) * (L : ℝ) ^ (-((d - 1 : ℕ) : ℝ) / 2) *
                        (S_g ^ (1 / q.toReal) *
                          ((2 : ℝ) ^ (-(r - 3 / 2 + 1 / q.toReal + 1 / θ.toReal) * (L : ℝ)) *
                            (L : ℝ) ^ (((d - 1 : ℕ) : ℝ) * γ)))
                      = K_c * S_g ^ (1 / q.toReal) *
                          (((2 : ℝ) ^ (-(L : ℝ) / 2) *
                            (2 : ℝ) ^ (-(r - 3 / 2 + 1 / q.toReal + 1 / θ.toReal) * (L : ℝ))) *
                            ((L : ℝ) ^ (-((d - 1 : ℕ) : ℝ) / 2) *
                              (L : ℝ) ^ (((d - 1 : ℕ) : ℝ) * γ))) := by ring
                    _ = _ := by rw [h2_comb, hL_comb]
        refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hinner
          (by positivity)).trans_eq ?_
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hqR_pos.ne', Real.rpow_one]
      have h_inv_bd := hn_inv n hn_inv'
      have h_inv_log_bd := hn_inv_log n hn_inv_log'
      have h_pow_L : (2 : ℝ) ^ (-α * (L : ℝ)) ≤
          C_inv * ((2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * α)) := h_inv_bd
      have h_L_log : (L : ℝ) ^ (-δ₂ * ((d - 1 : ℕ) : ℝ)) ≤
          C_inv_log * (n : ℝ) ^ (-δ₂ * ((d - 1 : ℕ) : ℝ)) := h_inv_log_bd
      calc (∑ j ∈ Finset.Icc (L + 1) K,
            ((2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) * B_mid n j) ^ q.toReal) ^
              (1 / q.toReal)
          ≤ C_b' * ((2 : ℝ) ^ (-α * (L : ℝ)) * (L : ℝ) ^ (-δ₂ * ((d - 1 : ℕ) : ℝ))) := hsum_L
        _ ≤ C_b' * ((C_inv * ((2 : ℝ) ^ (-α * (n : ℝ)) *
              (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * α))) *
              (C_inv_log * (n : ℝ) ^ (-δ₂ * ((d - 1 : ℕ) : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h_pow_L h_L_log (by positivity)
              (by positivity)) (by positivity)
        _ = C_b * ((2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ β) := by
            have hn_pos : (0 : ℝ) < n := by linarith [(hnL1_all n hnL1').2.2.2.2.2]
            have hn_comb : (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * α) *
                (n : ℝ) ^ (-δ₂ * ((d - 1 : ℕ) : ℝ)) = (n : ℝ) ^ β := by
              rw [← Real.rpow_add hn_pos]
              congr 1; rw [hα_eq2]; dsimp [β]; ring
            calc C_b' * ((C_inv * ((2 : ℝ) ^ (-α * (n : ℝ)) *
                  (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * α))) *
                  (C_inv_log * (n : ℝ) ^ (-δ₂ * ((d - 1 : ℕ) : ℝ))))
                = (C_b' * C_inv * C_inv_log) * ((2 : ℝ) ^ (-α * (n : ℝ)) *
                    ((n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * α) *
                      (n : ℝ) ^ (-δ₂ * ((d - 1 : ℕ) : ℝ)))) := by ring
              _ = C_b * ((2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ β) := by rw [hn_comb]
  · exact AsympLe.of_forall_le fun _ ↦ le_rfl

private theorem lq_gt_two_upper_two {d : ℕ} (hd : 1 ≤ d) {r : ℝ} {q : ℝ≥0∞}
    (hq2 : 2 < q) (hqtop : q ≠ ⊤) [Fact (1 ≤ q)]
    (hEmb : HasWeightedEmbedding 2 1 r)
    (hr : 1 / 2 - 1 / q.toReal + max 0 (1 - PaperLib.NormedSpace.invExponent 2) < r) :
    let α : ℝ := r - 1 + 1 / q.toReal + PaperLib.NormedSpace.invExponent 2
    let β : ℝ := ((d - 1 : ℕ) : ℝ) * (r - 1 / 2 + 1 / q.toReal)
    AsympLe
      (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber (toLp d r two_pos hEmb (q := q)) m).toReal)
      (powLog α β) := by
  intro α β
  have h2_lt_qR : 2 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqtop hq2
  have hqR_pos : 0 < q.toReal := lt_trans two_pos h2_lt_qR
  have hinv2 : PaperLib.NormedSpace.invExponent 2 = 1 / 2 := by
    rw [PaperLib.NormedSpace.invExponent_of_ne_top (by norm_num)]; norm_num
  have hα_eq : α = r - 1 / 2 + 1 / q.toReal := by dsimp [α]; rw [hinv2]; ring
  have hα_pos : 0 < α := by
    rw [hinv2] at hr
    have := le_max_right (0 : ℝ) (1 - (1 / 2 : ℝ))
    linarith
  obtain ⟨K_fn, C_t, n_t, hCt, hK_props, htail⟩ :=
    tail_bound_of_hypCross_asymp hd two_pos hq2 hqtop hEmb hr
  obtain ⟨cL, hcL, nL, hLcard⟩ :=
    (asympLe_iff _ _).mp ((asympEq_iff _ _).mp (invLayerIndex_asymp d hd).1).1
  obtain ⟨C_inv, hC_inv, n_inv, hn_inv⟩ := (asympLe_iff _ _).mp
    ((asympEq_iff _ _).mp (rpow_invLayerIndex_asymp d hd α)).1
  obtain ⟨C₀, hC₀_ge, hC₀_val⟩ : ∃ C₀ : ℕ, 1 ≤ C₀ ∧ 2 * cL ≤ (C₀ : ℝ) := by
    refine ⟨Nat.ceil (max 1 (2 * cL)), Nat.ceil_pos.mpr (by positivity),
      (le_max_right _ _).trans (Nat.le_ceil _)⟩
  let ρ_g : ℝ := (2 : ℝ) ^ (-α * q.toReal)
  have hρ_g0 : 0 < ρ_g := Real.rpow_pos_of_pos two_pos _
  have hρ_g1 : ρ_g < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by nlinarith)
  let S_g_inf : ℝ := ∑' u : ℕ, ρ_g ^ u * ((u + 1 : ℕ) : ℝ) ^ (0 : ℝ)
  let S_g : ℝ := ρ_g * max S_g_inf 1
  have hS_g_pos : 0 < S_g := by positivity
  let K_c : ℝ := (2 : ℝ) ^ (r * (d : ℝ))
  let C_b' : ℝ := K_c * S_g ^ (1 / q.toReal)
  let C_b : ℝ := C_b' * C_inv
  have hCb : 0 < C_b := by positivity
  let m_mid : ℕ → ℕ → ℕ := fun _ _ ↦ 0
  let B_mid : ℕ → ℕ → ℝ := fun _ j ↦ K_c * (2 : ℝ) ^ (-r * (j : ℝ))
  obtain ⟨nL1, hnL1_all⟩ := invLayerIndex_bounds d hd
  have hnL1 : ∀ n : ℕ, nL1 ≤ n → 1 ≤ invLayerIndex d n := fun n hn ↦ (hnL1_all n hn).1
  let n₀ := max (max nL n_t) (max nL1 n_inv)
  refine AsympLe.trans (wiener_lq_gt_two_dyadic_upper two_pos hq2 hqtop hEmb α β C₀ n₀ hC₀_ge
      m_mid B_mid K_fn C_b C_t hCb hCt ?_) ?_
  · intro n hn
    have hnL : nL ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
    have hnt : n_t ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
    have hnL1' : nL1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
    have hn_inv' : n_inv ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
    set L := invLayerIndex d n
    set K := K_fn n
    have hL1 : 1 ≤ L := hnL1 n hnL1'
    obtain ⟨hLK, _⟩ := hK_props n hnt
    refine ⟨hLK, ?_, ?_, ?_, htail n hnt⟩
    · have h_sum1 : ∑ j ∈ Finset.range (L + 1), (layerCard d j : ℝ) ≤ 2 * cL * (2 : ℝ) ^ n := by
        have hlc : (layerCard d L : ℝ) ≤ cL * (2 : ℝ) ^ n := hLcard n hnL
        have hsum_nat : ∑ j ∈ Finset.range (L + 1), layerCard d j ≤ 2 * layerCard d L := by
          have := sum_layerCard_le d L hd
          simpa [Nat.succ_eq_add_one] using this
        calc (∑ j ∈ Finset.range (L + 1), (layerCard d j : ℝ))
            = ((∑ j ∈ Finset.range (L + 1), layerCard d j : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ (2 * layerCard d L : ℕ) := by exact_mod_cast hsum_nat
          _ = 2 * (layerCard d L : ℝ) := by push_cast; rfl
          _ ≤ 2 * (cL * (2 : ℝ) ^ n) := by gcongr
          _ = 2 * cL * (2 : ℝ) ^ n := by ring
      have htot_real : ((∑ j ∈ Finset.range (L + 1), layerCard d j +
          ∑ j ∈ Finset.Icc (L + 1) K, m_mid n j : ℕ) : ℝ) ≤ ((C₀ * 2 ^ n : ℕ) : ℝ) := by
        push_cast
        simp only [m_mid, Nat.cast_zero, Finset.sum_const_zero, add_zero]
        exact h_sum1.trans (mul_le_mul_of_nonneg_right hC₀_val (by positivity))
      exact_mod_cast htot_real
    · intro j _
      refine ⟨by positivity, ?_⟩
      have hr_pos_nn : 0 ≤ r := by
        have : 0 ≤ 1 / 2 - 1 / q.toReal := by
          linarith [one_div_lt_one_div_of_lt two_pos h2_lt_qR]
        linarith [le_max_left (0 : ℝ) (1 - PaperLib.NormedSpace.invExponent 2)]
      have hb : ∀ k ∈ hypLayer d j,
          omegaWeight k ^ (-r) ≤ (2 : ℝ) ^ (r * (d : ℝ)) * (2 : ℝ) ^ (-r * (j : ℝ)) := by
        intro k hk
        obtain ⟨hlow, _⟩ := omegaWeight_mem_hypLayer_bounds hk
        have h1 : omegaWeight k ^ (-r) ≤ ((2 : ℝ) ^ ((j : ℝ) - (d : ℝ))) ^ (-r) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos zero_lt_two _)
            hlow (neg_nonpos.mpr hr_pos_nn)
        calc omegaWeight k ^ (-r)
            ≤ ((2 : ℝ) ^ ((j : ℝ) - (d : ℝ))) ^ (-r) := h1
          _ = (2 : ℝ) ^ (((j : ℝ) - (d : ℝ)) * (-r)) := by rw [← Real.rpow_mul zero_le_two]
          _ = (2 : ℝ) ^ (r * (d : ℝ) + -r * (j : ℝ)) := by congr 1; ring
          _ = (2 : ℝ) ^ (r * (d : ℝ)) * (2 : ℝ) ^ (-r * (j : ℝ)) := Real.rpow_add two_pos _ _
      have hblk := quasiGelfandNumber_blockDiagOp_le (hypLayer d j) two_pos two_pos
        (by positivity : 0 ≤ (2 : ℝ) ^ (r * (d : ℝ)) * (2 : ℝ) ^ (-r * (j : ℝ))) hb 0
      have hid_le : PaperLib.NormedSpace.quasiGelfandNumber
          (PaperLib.NormedSpace.lpFiniteId ℂ (hypLayer d j).card 2 2) 0 ≤ 1 := by
        rw [quasiGelfandNumber_zero_eq]
        refine (PaperLib.NormedSpace.quasiOpENorm_le_of_forall (r := 1) fun x hx ↦ ?_).trans_eq
          ENNReal.ofReal_one
        refine le_trans (le_of_eq ?_) hx
        simp only [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
        congr 2; ext i; rw [PaperLib.NormedSpace.lpFiniteId_apply]
      exact hblk.trans (mul_le_of_le_one_right zero_le hid_le)
    · have hsum_term (j : ℕ) (hj : j ∈ Finset.Icc (L + 1) K) :
          ((2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) * B_mid n j) ^ q.toReal =
          K_c ^ q.toReal *
            (((j - L : ℕ) : ℝ) ^ (0 : ℝ) * ρ_g ^ (j : ℝ) * (j : ℝ) ^ (-(0 : ℝ))) := by
        have hjpos : (0 : ℝ) < j := by
          have := (Finset.mem_Icc.mp hj).1; exact_mod_cast (by omega : 0 < j)
        have hjL_pos : (0 : ℝ) < ((j - L : ℕ) : ℝ) := by
          have := (Finset.mem_Icc.mp hj).1; exact_mod_cast (by omega : 0 < j - L)
        have hcomb : (2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) * (2 : ℝ) ^ (-r * (j : ℝ)) =
            (2 : ℝ) ^ (-α * (j : ℝ)) := by
          rw [← Real.rpow_add two_pos]; congr 1; rw [hα_eq]; ring
        have hρj : ρ_g ^ (j : ℝ) = ((2 : ℝ) ^ (-α * (j : ℝ))) ^ q.toReal := by
          dsimp [ρ_g]
          rw [← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
          congr 1; ring
        have hrearr : (2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) * B_mid n j =
            K_c * (2 : ℝ) ^ (-α * (j : ℝ)) := by
          dsimp [B_mid]; rw [mul_left_comm, hcomb]
        rw [hrearr, Real.mul_rpow (by positivity) (by positivity), ← hρj]
        simp
      have hgeom := sum_geom_neg_rpow_Icc hρ_g0 hρ_g1 le_rfl le_rfl L K hL1
      have hρL : ρ_g ^ (L : ℝ) = ((2 : ℝ) ^ (-α * (L : ℝ))) ^ q.toReal := by
        dsimp [ρ_g]
        rw [← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
        congr 1; ring
      have h_Sg_eq : S_g = (S_g ^ (1 / q.toReal)) ^ q.toReal := by
        rw [← Real.rpow_mul hS_g_pos.le, one_div_mul_cancel hqR_pos.ne', Real.rpow_one]
      have hsum_L : (∑ j ∈ Finset.Icc (L + 1) K,
          ((2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) * B_mid n j) ^ q.toReal) ^
            (1 / q.toReal) ≤
          C_b' * (2 : ℝ) ^ (-α * (L : ℝ)) := by
        have hinner : ∑ j ∈ Finset.Icc (L + 1) K,
            ((2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) * B_mid n j) ^ q.toReal ≤
            (C_b' * (2 : ℝ) ^ (-α * (L : ℝ))) ^ q.toReal := by
          rw [Finset.sum_congr rfl hsum_term, ← Finset.mul_sum]
          calc K_c ^ q.toReal * ∑ j ∈ Finset.Icc (L + 1) K,
                  ((j - L : ℕ) : ℝ) ^ (0 : ℝ) * ρ_g ^ (j : ℝ) * (j : ℝ) ^ (-(0 : ℝ))
              ≤ K_c ^ q.toReal * (S_g * (ρ_g ^ (L : ℝ) * (L : ℝ) ^ (-(0 : ℝ)))) :=
                mul_le_mul_of_nonneg_left hgeom (by positivity)
            _ = K_c ^ q.toReal * ((S_g ^ (1 / q.toReal)) ^ q.toReal *
                  ((2 : ℝ) ^ (-α * (L : ℝ))) ^ q.toReal) := by
                  rw [← h_Sg_eq, hρL, neg_zero, Real.rpow_zero, mul_one]
            _ = (C_b' * (2 : ℝ) ^ (-α * (L : ℝ))) ^ q.toReal := by
                  have hA : 0 ≤ K_c := by positivity
                  have hB : 0 ≤ S_g ^ (1 / q.toReal) := by positivity
                  have hC : 0 ≤ (2 : ℝ) ^ (-α * (L : ℝ)) := by positivity
                  rw [← Real.mul_rpow hB hC, ← Real.mul_rpow hA (mul_nonneg hB hC)]
                  dsimp [C_b']; ring_nf
        refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hinner
          (by positivity)).trans_eq ?_
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hqR_pos.ne', Real.rpow_one]
      have h_inv_bd := hn_inv n hn_inv'
      calc (∑ j ∈ Finset.Icc (L + 1) K,
            ((2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) * B_mid n j) ^ q.toReal) ^
              (1 / q.toReal)
          ≤ C_b' * (2 : ℝ) ^ (-α * (L : ℝ)) := hsum_L
        _ ≤ C_b' * (C_inv * ((2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * α))) :=
            mul_le_mul_of_nonneg_left h_inv_bd (by positivity)
        _ = C_b * ((2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ β) := by
            dsimp [C_b, β]; rw [← hα_eq]; ring
  · exact AsympLe.of_forall_le fun _ ↦ le_rfl

theorem quasiGelfandNumber_wiener_lq_gt_two_upper {d : ℕ} (hd : 1 ≤ d) {r : ℝ}
    {θ q : ℝ≥0∞} (hθ : 0 < θ) (hθ2 : θ ≤ 2) (h2q : 2 ≤ q) (hqtop : q ≠ ⊤)
    (hr : 1 / 2 - 1 / q.toReal + max 0 (1 - PaperLib.NormedSpace.invExponent θ) < r) :
    have : Fact (1 ≤ q) := ⟨le_trans one_le_two h2q⟩
    let hEmb : HasWeightedEmbedding θ 1 r := by
      rw [hasWeightedEmbedding_iff]
      have h12 : 0 ≤ 1 / 2 - 1 / q.toReal := by
        have h2_le_qR : 2 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqtop h2q
        have : 1 / q.toReal ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h2_le_qR
        linarith
      rcases le_or_gt θ 1 with hθ1 | h1θ
      · exact Or.inl ⟨hθ1, (lt_of_le_of_lt (add_nonneg h12 (le_max_left _ _)) hr).le⟩
      · exact Or.inr ⟨h1θ, by
          have hinv1 : PaperLib.NormedSpace.invExponent (1 : ℝ≥0∞) = 1 := by
            rw [PaperLib.NormedSpace.invExponent_of_ne_top ENNReal.one_ne_top]; norm_num
          rw [hinv1]
          have hmr : 1 - PaperLib.NormedSpace.invExponent θ ≤
            max 0 (1 - PaperLib.NormedSpace.invExponent θ) :=
            le_max_right _ _
          linarith⟩
    AsympLe
      (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber (toLp d r hθ hEmb (q := q)) m).toReal)
      (fun m ↦ (m : ℝ) ^ (-(r - 1 + 1 / q.toReal + PaperLib.NormedSpace.invExponent θ)) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * (r - 1 / 2 + 1 / q.toReal))) := by
  intro _ hEmb
  rcases eq_or_lt_of_le h2q with rfl | hq2_lt
  · have hqR2 : (2 : ℝ≥0∞).toReal = 2 := by simp
    have hinv2 : PaperLib.NormedSpace.invExponent 2 = 1 / 2 := by
      rw [PaperLib.NormedSpace.invExponent_of_ne_top (by norm_num)]; norm_num
    rw [hqR2, show (1 / 2 - 1 / (2 : ℝ) = 0) by norm_num, zero_add] at hr
    have hr_pos : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr
    have hEmb2 : HasWeightedEmbedding θ 2 ((r + 0) - 0) := by
      rw [hasWeightedEmbedding_iff, add_sub_cancel_right]
      exact Or.inl ⟨hθ2, hr_pos.le⟩
    have hEmb2' : HasWeightedEmbedding θ 2 (r - 0) := by simpa using hEmb2
    have hnorm_up : ∀ f : WeightedWienerSpace d r θ,
        ‖toLp d r hθ hEmb (q := 2) f‖ ≤ ‖embedSpace d hθ two_pos hEmb2' f‖ := fun f ↦ by
      let f0 := embedSpace d hθ two_pos hEmb2' f
      let f0Lp := (memLp_wienerZero d (q' := 2) one_le_two le_rfl f0).toLp (f0.toLpOne : _)
      have h2eq : toLp d r hθ hEmb (q := 2) f = f0Lp := by
        have h1 : (toLp d r hθ hEmb (q := 2) f : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
            toCont d r hθ hEmb f := by
          rw [toLp_apply]; exact ContinuousMap.coeFn_toLp _ _
        have h2 : (f0Lp : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] (f0.toLpOne : _ → ℂ) :=
          (memLp_wienerZero d (q' := 2) one_le_two le_rfl f0).coeFn_toLp
        let lhs1 : Lp ℂ 1 (volume : Measure (UnitAddTorus (Fin d))) :=
          ((Lp.memLp (toLp d r hθ hEmb (q := 2) f)).mono_exponent one_le_two).toLp _
        let rhs1 : Lp ℂ 1 (volume : Measure (UnitAddTorus (Fin d))) :=
          ((Lp.memLp f0Lp).mono_exponent one_le_two).toLp _
        have hl1 : lhs1 = rhs1 := by
          rw [← sub_eq_zero, ← mFourierCoeff_eq_zero_iff]
          intro k
          have hsub : ((lhs1 - rhs1 : Lp ℂ 1 volume) : _ → ℂ) =ᵐ[volume]
              (toCont d r hθ hEmb f : _ → ℂ) - (f0.toLpOne : _ → ℂ) := by
            filter_upwards [Lp.coeFn_sub lhs1 rhs1,
              (((Lp.memLp (toLp d r hθ hEmb (q := 2) f)).mono_exponent one_le_two).coeFn_toLp),
              (((Lp.memLp f0Lp).mono_exponent one_le_two).coeFn_toLp),
              h1, h2] with x hx hl hr h1x h2x
            rw [hx, Pi.sub_apply, hl, hr, h1x, h2x]; rfl
          rw [WeightedWienerSpace.mFourierCoeff_ae_eq hsub k,
            mFourierCoeff_sub_eq ((toCont d r hθ hEmb f).continuous.integrable_of_hasCompactSupport
              (.of_compactSpace _)) ((Lp.memLp _).integrable le_rfl) k]
          have hc1 : UnitAddTorus.mFourierCoeff (toCont d r hθ hEmb f : _ → ℂ) k =
              UnitAddTorus.mFourierCoeff f.toLpOne k := by
            rw [← WeightedWienerSpace.mFourierCoeff_ae_eq
              (ContinuousMap.coeFn_toLp (p := 1) (μ := volume) (𝕜 := ℂ) (toCont d r hθ hEmb f)) k,
              toLp_one_toCont]
          rw [hc1]; dsimp [f0]; rw [embedSpace_apply, sub_self]
        apply Lp.ext
        filter_upwards [
          (((Lp.memLp (toLp d r hθ hEmb (q := 2) f)).mono_exponent one_le_two).coeFn_toLp),
          (((Lp.memLp f0Lp).mono_exponent one_le_two).coeFn_toLp)] with x hx1 hx2
        dsimp only [lhs1, rhs1] at hl1
        rw [← hx1, ← hx2, hl1]
      rw [h2eq]
      exact norm_toLp_wienerZero_le d (q' := 2) one_le_two le_rfl f0
    have hqn_up : ∀ m : ℕ,
        (PaperLib.NormedSpace.quasiGelfandNumber (toLp d r hθ hEmb (q := 2)) m).toReal ≤
          (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ two_pos hEmb2') m).toReal :=
            fun m ↦ by
      have hlt : PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ two_pos hEmb2') m < ⊤ :=
        ((PaperLib.NormedSpace.antitone_quasiGelfandNumber _ (Nat.zero_le m)).trans_eq
          (quasiGelfandNumber_zero_eq _)).trans_lt (by
          rw [← quasiGelfandNumber_zero_eq,
            quasiGelfandNumber_embedSpace_eq d hθ two_pos le_rfl hEmb2',
            quasiGelfandNumber_zero_eq]
          exact quasiOpENorm_diagOp_lt_top d (r - 0) hθ two_pos hEmb2')
      refine ENNReal.toReal_mono hlt.ne
        (PaperLib.NormedSpace.le_quasiGelfandNumber_iff.mpr fun M hM ↦ ?_)
      refine (PaperLib.NormedSpace.quasiGelfandNumber_le (toLp d r hθ hEmb (q := 2)) hM).trans ?_
      rw [PaperLib.NormedSpace.quasiSubmoduleENorm_def,
        PaperLib.NormedSpace.quasiSubmoduleENorm_def]
      refine iSup_le fun x ↦ le_trans (ENNReal.ofReal_le_ofReal (hnorm_up x.1)) ?_
      exact le_iSup (fun y : {y : WeightedWienerSpace d r θ // y ∈ M ∧ ‖y‖ ≤ 1} ↦
        ENNReal.ofReal ‖embedSpace d hθ two_pos hEmb2' y.1‖) x
    have h_emb_qn_eq : ∀ m : ℕ,
        PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ two_pos hEmb2') m =
          PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ two_pos hEmb2) m := fun m ↦ by
      rw [quasiGelfandNumber_embedSpace_eq d hθ two_pos le_rfl hEmb2',
        quasiGelfandNumber_embedSpace_eq d hθ two_pos le_rfl hEmb2]
      simp only [add_zero]
    have h_asymp : AsympLe
        (fun m ↦
          (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ two_pos hEmb2') m).toReal)
        (fun m ↦ (m : ℝ) ^ (-(r - 1 + 1 / (2 : ℝ) + PaperLib.NormedSpace.invExponent θ)) *
          (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * (r - 1 / 2 + 1 / (2 : ℝ)))) := by
      have hexp1 : -(r - 1 + 1 / (2 : ℝ) + PaperLib.NormedSpace.invExponent θ) =
          -(r - 1 / 2 + PaperLib.NormedSpace.invExponent θ) := by ring
      have hexp2 : r - 1 / 2 + 1 / (2 : ℝ) = r := by ring
      rw [hexp1, hexp2]
      rcases eq_or_lt_of_le hθ2 with rfl | hθ2_lt
      · have h2 := ((asympEq_iff _ _).mp
            (quasiGelfandNumber_wiener_two_le hd (r := r) (s := 0) le_rfl hr_pos le_rfl le_rfl)).1
        rw [hinv2, show -(r - 1 / 2 + (1 / 2 : ℝ)) = -r by ring]
        simpa only [h_emb_qn_eq] using h2
      · have hθtop : θ ≠ ⊤ := (lt_trans hθ2_lt (by norm_num)).ne
        have hθt : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθtop
        have hθ2_r : θ.toReal < 2 := by simpa using ENNReal.toReal_strict_mono (by norm_num) hθ2_lt
        have hne : PaperLib.NormedSpace.invExponent θ - 1 / 2 ≠ 0 := by
          rw [PaperLib.NormedSpace.invExponent_of_ne_top hθtop, sub_ne_zero]
          exact (one_div_lt_one_div_of_lt hθt hθ2_r).ne'
        have hlt := ((asympEq_iff _ _).mp
            (quasiGelfandNumber_wiener_lt_two hd (r := r) (s := 0) le_rfl hθ hθ2 le_rfl (by
              rw [hinv2, div_self hne, mul_one]
              exact max_lt hr_pos ((le_max_right _ _).trans_lt hr)))).1
        have hlt' : AsympLe
            (fun m ↦
              (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ two_pos hEmb2') m).toReal)
            (fun m ↦ (m : ℝ) ^ (-(r - PaperLib.NormedSpace.invExponent 2 +
              PaperLib.NormedSpace.invExponent θ)) *
              (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := by
          simpa only [h_emb_qn_eq] using hlt
        exact AsympLe.trans hlt' (AsympLe.of_forall_le fun m ↦ le_of_eq (by rw [hinv2]))
    exact AsympLe.trans (AsympLe.of_forall_le hqn_up)
      (by simpa [hqR2] using h_asymp)
  · rcases le_or_gt θ 1 with hθ1 | h1θ
    · exact AsympLe.trans (lq_gt_two_upper_le_one hd hθ hθ1 hq2_lt hqtop hEmb hr)
        (AsympLe.of_forall_le fun m ↦ (powLog_def _ _ m).le)
    · rcases eq_or_lt_of_le hθ2 with rfl | hθ2_lt
      · exact AsympLe.trans (lq_gt_two_upper_two hd hq2_lt hqtop hEmb hr)
          (AsympLe.of_forall_le fun m ↦ (powLog_def _ _ m).le)
      · exact AsympLe.trans (lq_gt_two_upper_mid hd h1θ hθ2_lt hq2_lt hqtop hEmb hr)
          (AsympLe.of_forall_le fun m ↦ (powLog_def _ _ m).le)

end

end Papers.arxiv_2611_12558
