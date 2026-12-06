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

public import Papers.arxiv_2611_12558.WienerGelfandSubtwoAux

import Papers.arxiv_2611_12558.Defs
import Papers.arxiv_2611_12558.GelfandProps
import Papers.arxiv_2611_12558.Embeddings
import Papers.arxiv_2611_12558.WienerGelfand

/-!
# Gelfand Numbers Between Weighted Wiener Spaces (`θ < η ≤ 2` and `1 ≤ θ ≤ 2 ≤ η ≤ ∞`)

Formalizes Theorems `thm:gel_th<eta<2` and `thm:gel_th<2<eta` of Section 5 in `main.tex`:
the three-part hyperbolic-layer decomposition for `0 < θ ≤ η ≤ 2`
(`quasiGelfandNumber_wiener_lt_two`) and the `1 ≤ θ ≤ 2 ≤ η ≤ ∞` intermediate regime
(`quasiGelfandNumber_wiener_one_le_two_le`).
-/

noncomputable section

open scoped ENNReal BigOperators

namespace Papers.arxiv_2611_12558

public section

private theorem quasiGelfandNumber_wiener_lt_two_mid_gt_one {d : ℕ} (hd : 1 ≤ d) {r s : ℝ}
    {θ η : ℝ≥0∞} (hθ : 0 < θ) (h1θ : 1 < θ) (hθη : θ < η) (hη2 : η ≤ 2)
    (hr : max 0 ((1 - PaperLib.NormedSpace.invExponent θ) *
      ((PaperLib.NormedSpace.invExponent θ - PaperLib.NormedSpace.invExponent η) /
        (PaperLib.NormedSpace.invExponent θ - 1 / 2))) < r)
    (nt : ℕ) :
    let δ : ℝ := PaperLib.NormedSpace.invExponent θ - PaperLib.NormedSpace.invExponent η
    let α : ℝ := r - PaperLib.NormedSpace.invExponent η + PaperLib.NormedSpace.invExponent θ
    let K_fn : ℕ → ℕ := fun n ↦
      Nat.ceil ((n : ℝ) * (1 + δ / r) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n)
    ∃ (C_m : ℕ) (n_m : ℕ) (m_mid : ℕ → ℕ → ℕ) (C_b : ℝ),
      1 ≤ C_m ∧ 0 < C_b ∧ ∀ n : ℕ, n_m ≤ n →
        (∑ j ∈ Finset.range (invLayerIndex d n + 1), layerCard d j +
          ∑ j ∈ Finset.Icc (invLayerIndex d n + 1) (K_fn n), m_mid n j ≤ C_m * 2 ^ n) ∧
        (∑ j ∈ Finset.Icc (invLayerIndex d n + 1) (K_fn n),
          PaperLib.NormedSpace.quasiGelfandNumber
            (blockDiagOp d ((r + s) - s) (hypLayer d j) hθ (lt_trans hθ hθη)) (m_mid n j) ^
            lpSubaddExp η ≤
          (ENNReal.ofReal (C_b * ((2 : ℝ) ^ (-α * (invLayerIndex d n : ℝ)) *
            (invLayerIndex d n : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ))))) ^ lpSubaddExp η) := by
  intro δ α K_fn
  have hη : 0 < η := lt_trans hθ hθη
  have hθ2 : θ < 2 := lt_of_lt_of_le hθη hη2
  have hθtop : θ ≠ ⊤ := (lt_of_lt_of_le hθ2 (by norm_num)).ne
  have hηtop : η ≠ ⊤ := (lt_of_le_of_lt hη2 (by norm_num)).ne
  have hθt : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθtop
  have hηt : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηtop
  have hθη_real : θ.toReal < η.toReal := ENNReal.toReal_strict_mono hηtop hθη
  have hη2_real : η.toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by norm_num) hη2
  have hθ2_real : θ.toReal < 2 := lt_of_lt_of_le hθη_real hη2_real
  have h1θ_real : 1 < θ.toReal := by simpa using ENNReal.toReal_strict_mono hθtop h1θ
  have hr_pos : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr
  have hδ : 0 < δ := by
    dsimp [δ]
    rw [PaperLib.NormedSpace.invExponent_of_ne_top hθtop,
      PaperLib.NormedSpace.invExponent_of_ne_top hηtop, sub_pos]
    exact one_div_lt_one_div_of_lt hθt hθη_real
  have hα_eq : α = r + δ := by dsimp [α, δ]; ring
  have hp := lpSubaddExp_pos hη
  obtain ⟨cL, hcL, nL, hLcard⟩ :=
    (asympLe_iff _ _).mp ((asympEq_iff _ _).mp (invLayerIndex_asymp d hd).1).1
  obtain ⟨Cu, hCu, hCu_bound⟩ := layerCard_upper_bound hd
  obtain ⟨Cl, hCl, nl, hnl_card⟩ := two_rpow_invLayerIndex_mul_rpow d hd
  obtain ⟨n_k, hn_k⟩ := K_fn_bounds d hd hδ hr_pos nt
  obtain ⟨_c₁, c₂, _hc₁, hc₂, hvyb⟩ :=
    vybiral_lpFiniteId_lt_two_bounds h1θ_real hθη_real hη2_real
  have h1θ_pos : 0 < 1 - 1 / θ.toReal := by
    rw [sub_pos, div_lt_one hθt]; exact h1θ_real
  have hθhalf_pos : 0 < 1 / θ.toReal - 1 / 2 := by
    rw [sub_pos]; exact one_div_lt_one_div_of_lt hθt hθ2_real
  set γ : ℝ := (1 / θ.toReal - 1 / η.toReal) / (1 / θ.toReal - 1 / 2)
  have hγ_pos : 0 < γ := by
    refine div_pos ?_ hθhalf_pos
    rw [sub_pos]; exact one_div_lt_one_div_of_lt hθt hθη_real
  have hδ_eq : δ = 1 / θ.toReal - 1 / η.toReal := by
    dsimp [δ]
    rw [PaperLib.NormedSpace.invExponent_of_ne_top hθtop,
      PaperLib.NormedSpace.invExponent_of_ne_top hηtop]
  have hr_rem_pos : 0 < r - (1 - 1 / θ.toReal) * γ := by
    have hhr : (1 - PaperLib.NormedSpace.invExponent θ) *
        ((PaperLib.NormedSpace.invExponent θ - PaperLib.NormedSpace.invExponent η) /
          (PaperLib.NormedSpace.invExponent θ - 1 / 2)) < r :=
      lt_of_le_of_lt (le_max_right _ _) hr
    rw [PaperLib.NormedSpace.invExponent_of_ne_top hθtop,
      PaperLib.NormedSpace.invExponent_of_ne_top hηtop] at hhr
    linarith
  let r_rem : ℝ := r - (1 - 1 / θ.toReal) * γ
  let m_mid : ℕ → ℕ → ℕ := fun n j ↦
    Nat.ceil (((j - invLayerIndex d n : ℕ) : ℝ) ^ (-2 : ℝ) *
      (2 : ℝ) ^ invLayerIndex d n * (invLayerIndex d n : ℝ) ^ ((d - 1 : ℕ) : ℝ))
  obtain ⟨C₀, hC₀_ge, hC₀_val⟩ : ∃ C₀ : ℕ, 1 ≤ C₀ ∧ 2 * cL + 1 + 2 * Cl ≤ C₀ :=
    ⟨max (Nat.ceil (2 * cL + 1 + 2 * Cl)) 1, le_max_right _ _,
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)⟩
  let ρ_g : ℝ := (2 : ℝ) ^ (-r_rem * lpSubaddExp η)
  have hρ_g0 : 0 < ρ_g := Real.rpow_pos_of_pos zero_lt_two _
  have hρ_g1 : ρ_g < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (mul_neg_of_neg_of_pos (by linarith) hp)
  let μ_g : ℝ := ((d - 1 : ℕ) : ℝ) * (1 - 1 / θ.toReal) * γ * lpSubaddExp η
  have hμ_g : 0 ≤ μ_g := by positivity
  let S_g_inf : ℝ := ∑' u : ℕ, ρ_g ^ u * ((u + 1 : ℕ) : ℝ) ^ (γ * lpSubaddExp η + μ_g)
  let S_g : ℝ := ρ_g * (2 : ℝ) ^ μ_g * max S_g_inf 1
  have hS_g_pos : 0 < S_g := by positivity
  let K_c : ℝ := (2 : ℝ) ^ (r * d) * c₂ * Cu ^ ((1 - 1 / θ.toReal) * γ)
  let C_b : ℝ := K_c * S_g ^ (lpSubaddExp η)⁻¹
  refine ⟨C₀, max (max nL nl) n_k, m_mid, C_b, hC₀_ge, by positivity, fun n hn ↦ ?_⟩
  have hnL : nL ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnl : nl ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnk : n_k ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hL1, hLK, _hKnt, hK2n, _hK_low⟩ := hn_k n hnk
  set L := invLayerIndex d n
  set K := K_fn n
  have h_sum1 : (∑ j ∈ Finset.range (L + 1), layerCard d j : ℝ) ≤ (2 * cL) * (2 : ℝ) ^ n := by
    calc (∑ j ∈ Finset.range (L + 1), layerCard d j : ℝ)
        ≤ 2 * (layerCard d L : ℝ) := by exact_mod_cast sum_layerCard_le d L hd
      _ ≤ 2 * (cL * (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left (hLcard n hnL) zero_le_two
      _ = (2 * cL) * (2 : ℝ) ^ n := by ring
  have h_sum2 : (∑ j ∈ Finset.Icc (L + 1) K, m_mid n j : ℝ) ≤ (1 + 2 * Cl) * (2 : ℝ) ^ n := by
    have hm_le (j : ℕ) (_hj : j ∈ Finset.Icc (L + 1) K) :
        (m_mid n j : ℝ) ≤ 1 + ((2 : ℝ) ^ L * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ)) *
          ((j - L : ℕ) : ℝ) ^ (-2 : ℝ) := by
      have harg : 0 ≤ ((j - L : ℕ) : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ L *
          (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by positivity
      linarith [(Nat.ceil_lt_add_one harg).le]
    have hsum_sq : ∑ j ∈ Finset.Icc (L + 1) K, ((j - L : ℕ) : ℝ) ^ (-2 : ℝ) ≤ 2 := by
      rw [sum_Icc_eq_sum_range_add]
      have heq : ∑ u ∈ Finset.range (K - L), ((L + 1 + u - L : ℕ) : ℝ) ^ (-2 : ℝ) =
          ∑ u ∈ Finset.Icc 1 (K - L), ((u : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_bij (fun u _ ↦ u + 1) ?_ ?_ ?_ ?_
        · intro u hu; rw [Finset.mem_range] at hu; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro a _ b _ h; omega
        · intro x hx
          rw [Finset.mem_Icc] at hx
          exact ⟨x - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro u _
          have hsub : L + 1 + u - L = u + 1 := by omega
          rw [hsub, Real.rpow_neg (by positivity)]
          norm_cast
      rw [heq]; exact finset_sum_inv_sq_le_two (K - L)
    have hnl' : (2 : ℝ) ^ L * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) ≤ Cl * (2 : ℝ) ^ n :=
      hnl_card n hnl
    calc ∑ j ∈ Finset.Icc (L + 1) K, (m_mid n j : ℝ)
        ≤ ∑ j ∈ Finset.Icc (L + 1) K, (1 + ((2 : ℝ) ^ L * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ)) *
            ((j - L : ℕ) : ℝ) ^ (-2 : ℝ)) := Finset.sum_le_sum hm_le
      _ = ((Finset.Icc (L + 1) K).card : ℝ) +
            ((2 : ℝ) ^ L * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ)) *
              ∑ j ∈ Finset.Icc (L + 1) K, ((j - L : ℕ) : ℝ) ^ (-2 : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
      _ ≤ (K : ℝ) + ((2 : ℝ) ^ L * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ)) * 2 := by
            have hcard : ((Finset.Icc (L + 1) K).card : ℝ) ≤ K := by
              rw [Nat.card_Icc]; exact_mod_cast (by omega : K + 1 - (L + 1) ≤ K)
            gcongr
      _ ≤ (2 : ℝ) ^ n + (Cl * (2 : ℝ) ^ n) * 2 :=
            add_le_add (mod_cast hK2n) (mul_le_mul_of_nonneg_right hnl' zero_le_two)
      _ = (1 + 2 * Cl) * (2 : ℝ) ^ n := by ring
  refine ⟨?_, ?_⟩
  · have htot : ((∑ j ∈ Finset.range (L + 1), layerCard d j +
        ∑ j ∈ Finset.Icc (L + 1) K, m_mid n j : ℕ) : ℝ) ≤ ((C₀ * 2 ^ n : ℕ) : ℝ) := by
      push_cast
      calc (∑ j ∈ Finset.range (L + 1), (layerCard d j : ℝ)) +
            (∑ j ∈ Finset.Icc (L + 1) K, (m_mid n j : ℝ))
          ≤ (2 * cL) * (2 : ℝ) ^ n + (1 + 2 * Cl) * (2 : ℝ) ^ n := add_le_add h_sum1 h_sum2
        _ = (2 * cL + 1 + 2 * Cl) * (2 : ℝ) ^ n := by ring
        _ ≤ (C₀ : ℝ) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hC₀_val (by positivity)
    exact_mod_cast htot
  · have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
    have hterm_en (j : ℕ) (hj : j ∈ Finset.Icc (L + 1) K) :
        PaperLib.NormedSpace.quasiGelfandNumber
          (blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη) (m_mid n j) ≤
        ENNReal.ofReal (K_c * (2 : ℝ) ^ (-(L : ℝ) * (γ / 2)) *
          (L : ℝ) ^ (-(((d - 1 : ℕ) : ℝ) * (γ / 2))) *
          (((j - L : ℕ) : ℝ) ^ γ * (2 : ℝ) ^ (-r_rem * (j : ℝ)) *
            (j : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (1 - 1 / θ.toReal) * γ))) := by
      have hj_ge1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
      have hLj : L + 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjL_pos : (0 : ℝ) < ((j - L : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < j - L)
      have hm_arg_pos : 0 < ((j - L : ℕ) : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ L *
          (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by positivity
      have hm1 : 1 ≤ m_mid n j := Nat.ceil_pos.mpr hm_arg_pos
      rcases le_or_gt (layerCard d j) (m_mid n j) with hle | hmN
      · have h0 : PaperLib.NormedSpace.quasiGelfandNumber
            (blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη) (m_mid n j) = 0 := by
          have := PaperLib.NormedSpace.antitone_quasiGelfandNumber
            (blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη) hle
          rw [blockDiagOp_hypLayer_quasiGelfandNumber_zero hθ hη j] at this
          exact le_antisymm this bot_le
        rw [h0]; exact bot_le
      · have hb : ∀ k ∈ hypLayer d j,
            omegaWeight k ^ (-((r + s) - s)) ≤
              (2 : ℝ) ^ (r * d) * (2 : ℝ) ^ (-r * (j : ℝ)) := by
          intro k hk
          obtain ⟨hlow, _⟩ := omegaWeight_mem_hypLayer_bounds hk
          have h1 : omegaWeight k ^ (-((r + s) - s)) ≤
              ((2 : ℝ) ^ ((j : ℝ) - d)) ^ (-r) := by
            have hrw : -((r + s) - s) = -r := by ring
            rw [hrw]
            exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos zero_lt_two _)
              hlow (neg_nonpos.mpr hr_pos.le)
          calc omegaWeight k ^ (-((r + s) - s))
              ≤ ((2 : ℝ) ^ ((j : ℝ) - d)) ^ (-r) := h1
            _ = (2 : ℝ) ^ (((j : ℝ) - d) * (-r)) := by rw [← Real.rpow_mul zero_le_two]
            _ = (2 : ℝ) ^ (r * d + -r * (j : ℝ)) := by congr 1; ring
            _ = (2 : ℝ) ^ (r * d) * (2 : ℝ) ^ (-r * (j : ℝ)) := Real.rpow_add two_pos _ _
        have hblk := quasiGelfandNumber_blockDiagOp_le (hypLayer d j) hθ hη
          (by positivity : 0 ≤ (2 : ℝ) ^ (r * d) * (2 : ℝ) ^ (-r * (j : ℝ))) hb (m_mid n j)
        rw [card_hypLayer] at hblk
        have hvy := (hvyb (layerCard d j) (m_mid n j) hm1 hmN).2
        have hθeq : ENNReal.ofReal θ.toReal = θ := ENNReal.ofReal_toReal hθtop
        have hηeq : ENNReal.ofReal η.toReal = η := ENNReal.ofReal_toReal hηtop
        rw [hθeq, hηeq] at hvy
        have hjpos : (0 : ℝ) < j := by exact_mod_cast hj_ge1
        have hN_up : (layerCard d j : ℝ) ^ (1 - 1 / θ.toReal) ≤
            Cu ^ (1 - 1 / θ.toReal) * (2 : ℝ) ^ ((1 - 1 / θ.toReal) * (j : ℝ)) *
              (j : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (1 - 1 / θ.toReal)) := by
          have hCu_j := hCu_bound j hj_ge1
          calc (layerCard d j : ℝ) ^ (1 - 1 / θ.toReal)
              ≤ (Cu * (2 : ℝ) ^ j * (j : ℝ) ^ ((d - 1 : ℕ) : ℝ)) ^ (1 - 1 / θ.toReal) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hCu_j h1θ_pos.le
            _ = Cu ^ (1 - 1 / θ.toReal) * ((2 : ℝ) ^ (j : ℝ)) ^ (1 - 1 / θ.toReal) *
                  ((j : ℝ) ^ ((d - 1 : ℕ) : ℝ)) ^ (1 - 1 / θ.toReal) := by
                rw [Real.mul_rpow (by positivity) (by positivity),
                  Real.mul_rpow (by positivity) (by positivity), Real.rpow_natCast (2 : ℝ) j]
            _ = Cu ^ (1 - 1 / θ.toReal) * (2 : ℝ) ^ ((1 - 1 / θ.toReal) * (j : ℝ)) *
                  (j : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (1 - 1 / θ.toReal)) := by
                rw [← Real.rpow_mul zero_le_two, ← Real.rpow_mul hjpos.le]
                have h1 : (j : ℝ) * (1 - 1 / θ.toReal) = (1 - 1 / θ.toReal) * (j : ℝ) := by ring
                have h2 : ((d - 1 : ℕ) : ℝ) * (1 - 1 / θ.toReal) =
                    ((d - 1 : ℕ) : ℝ) * (1 - 1 / θ.toReal) := rfl
                rw [h1]
        have hm_low : ((j - L : ℕ) : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ (L : ℝ) *
            (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) ≤ (m_mid n j : ℝ) := by
          rw [Real.rpow_natCast (2 : ℝ) L]
          exact Nat.le_ceil _
        have hm_neg_half : (m_mid n j : ℝ) ^ (-(1 / 2 : ℝ)) ≤
            ((j - L : ℕ) : ℝ) * (2 : ℝ) ^ (-(L : ℝ) / 2) *
              (L : ℝ) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) := by
          have harg_pos : 0 < ((j - L : ℕ) : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ (L : ℝ) *
              (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by positivity
          have h1 := Real.rpow_le_rpow_of_nonpos harg_pos hm_low (by norm_num : -(1 / 2 : ℝ) ≤ 0)
          refine h1.trans_eq ?_
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul hjL_pos.le, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_mul hLpos.le]
          have hpow1 : (-2 : ℝ) * -(1 / 2 : ℝ) = 1 := by norm_num
          have hpow2 : (L : ℝ) * -(1 / 2 : ℝ) = -(L : ℝ) / 2 := by ring
          have hpow3 : ((d - 1 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -(((d - 1 : ℕ) : ℝ) / 2) := by ring
          rw [hpow1, Real.rpow_one, hpow2, hpow3]
        have hmin_le : min 1 ((layerCard d j : ℝ) ^ (1 - 1 / θ.toReal) *
              (m_mid n j : ℝ) ^ (-(1 / 2 : ℝ))) ≤
            Cu ^ (1 - 1 / θ.toReal) * (2 : ℝ) ^ (-(L : ℝ) / 2) *
              (L : ℝ) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) *
              (((j - L : ℕ) : ℝ) * (2 : ℝ) ^ ((1 - 1 / θ.toReal) * (j : ℝ)) *
                (j : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (1 - 1 / θ.toReal))) := by
          refine (min_le_right _ _).trans ?_
          calc (layerCard d j : ℝ) ^ (1 - 1 / θ.toReal) * (m_mid n j : ℝ) ^ (-(1 / 2 : ℝ))
              ≤ (Cu ^ (1 - 1 / θ.toReal) * (2 : ℝ) ^ ((1 - 1 / θ.toReal) * (j : ℝ)) *
                  (j : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (1 - 1 / θ.toReal))) *
                  (((j - L : ℕ) : ℝ) * (2 : ℝ) ^ (-(L : ℝ) / 2) *
                    (L : ℝ) ^ (-(((d - 1 : ℕ) : ℝ) / 2))) :=
                mul_le_mul hN_up hm_neg_half (by positivity) (by positivity)
            _ = _ := by ring
        have hrpow_γ : (min 1 ((layerCard d j : ℝ) ^ (1 - 1 / θ.toReal) *
              (m_mid n j : ℝ) ^ (-(1 / 2 : ℝ)))) ^ γ ≤
            Cu ^ ((1 - 1 / θ.toReal) * γ) * (2 : ℝ) ^ (-(L : ℝ) * (γ / 2)) *
              (L : ℝ) ^ (-(((d - 1 : ℕ) : ℝ) * (γ / 2))) *
              (((j - L : ℕ) : ℝ) ^ γ * (2 : ℝ) ^ (((1 - 1 / θ.toReal) * γ) * (j : ℝ)) *
                (j : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (1 - 1 / θ.toReal) * γ)) := by
          have hmin_nn : 0 ≤ min 1 ((layerCard d j : ℝ) ^ (1 - 1 / θ.toReal) *
              (m_mid n j : ℝ) ^ (-(1 / 2 : ℝ))) := le_min zero_le_one (by positivity)
          refine (Real.rpow_le_rpow hmin_nn hmin_le hγ_pos.le).trans_eq ?_
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul hCu.le, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_mul hLpos.le, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_mul hjpos.le]
          have h1 : -(L : ℝ) / 2 * γ = -(L : ℝ) * (γ / 2) := by ring
          have h2 : -(((d - 1 : ℕ) : ℝ) / 2) * γ = -(((d - 1 : ℕ) : ℝ) * (γ / 2)) := by ring
          have h3 : (1 - 1 / θ.toReal) * (j : ℝ) * γ =
              ((1 - 1 / θ.toReal) * γ) * (j : ℝ) := by ring
          rw [h1, h2, h3]
        have h_real_term :
            ((2 : ℝ) ^ (r * d) * (2 : ℝ) ^ (-r * (j : ℝ))) *
              (c₂ * (min 1 ((layerCard d j : ℝ) ^ (1 - 1 / θ.toReal) *
                (m_mid n j : ℝ) ^ (-(1 / 2 : ℝ)))) ^ γ) ≤
            K_c * (2 : ℝ) ^ (-(L : ℝ) * (γ / 2)) *
              (L : ℝ) ^ (-(((d - 1 : ℕ) : ℝ) * (γ / 2))) *
              (((j - L : ℕ) : ℝ) ^ γ * (2 : ℝ) ^ (-r_rem * (j : ℝ)) *
                (j : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (1 - 1 / θ.toReal) * γ)) := by
          calc ((2 : ℝ) ^ (r * d) * (2 : ℝ) ^ (-r * (j : ℝ))) *
                (c₂ * (min 1 ((layerCard d j : ℝ) ^ (1 - 1 / θ.toReal) *
                  (m_mid n j : ℝ) ^ (-(1 / 2 : ℝ)))) ^ γ)
              ≤ ((2 : ℝ) ^ (r * d) * (2 : ℝ) ^ (-r * (j : ℝ))) *
                  (c₂ * (Cu ^ ((1 - 1 / θ.toReal) * γ) * (2 : ℝ) ^ (-(L : ℝ) * (γ / 2)) *
                    (L : ℝ) ^ (-(((d - 1 : ℕ) : ℝ) * (γ / 2))) *
                    (((j - L : ℕ) : ℝ) ^ γ * (2 : ℝ) ^ (((1 - 1 / θ.toReal) * γ) * (j : ℝ)) *
                      (j : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (1 - 1 / θ.toReal) * γ)))) := by gcongr
            _ = K_c * (2 : ℝ) ^ (-(L : ℝ) * (γ / 2)) *
                  (L : ℝ) ^ (-(((d - 1 : ℕ) : ℝ) * (γ / 2))) *
                  (((j - L : ℕ) : ℝ) ^ γ *
                    ((2 : ℝ) ^ (-r * (j : ℝ)) * (2 : ℝ) ^ (((1 - 1 / θ.toReal) * γ) * (j : ℝ))) *
                    (j : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (1 - 1 / θ.toReal) * γ)) := by
                dsimp [K_c]; ring
            _ = _ := by
                rw [← Real.rpow_add two_pos]
                have hexp : -r * (j : ℝ) + ((1 - 1 / θ.toReal) * γ) * (j : ℝ) =
                    -r_rem * (j : ℝ) := by dsimp [r_rem]; ring
                rw [hexp]
        calc PaperLib.NormedSpace.quasiGelfandNumber
              (blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη) (m_mid n j)
            ≤ ENNReal.ofReal ((2 : ℝ) ^ (r * d) * (2 : ℝ) ^ (-r * (j : ℝ))) *
                PaperLib.NormedSpace.quasiGelfandNumber
                  (PaperLib.NormedSpace.lpFiniteId ℂ (layerCard d j) θ η) (m_mid n j) := hblk
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (r * d) * (2 : ℝ) ^ (-r * (j : ℝ))) *
                ENNReal.ofReal (c₂ * (min 1 ((layerCard d j : ℝ) ^ (1 - 1 / θ.toReal) *
                  (m_mid n j : ℝ) ^ (-(1 / 2 : ℝ)))) ^ γ) := by gcongr
          _ = ENNReal.ofReal (((2 : ℝ) ^ (r * d) * (2 : ℝ) ^ (-r * (j : ℝ))) *
                (c₂ * (min 1 ((layerCard d j : ℝ) ^ (1 - 1 / θ.toReal) *
                  (m_mid n j : ℝ) ^ (-(1 / 2 : ℝ)))) ^ γ)) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
          _ ≤ ENNReal.ofReal _ := ENNReal.ofReal_le_ofReal h_real_term
    have hp_nn : 0 ≤ lpSubaddExp η := hp.le
    have hsum_ofReal := finset_sum_ofReal_rpow_le (Finset.Icc (L + 1) K) hp
      (fun j ↦ PaperLib.NormedSpace.quasiGelfandNumber
        (blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη) (m_mid n j))
      (fun j ↦ K_c * (2 : ℝ) ^ (-(L : ℝ) * (γ / 2)) *
        (L : ℝ) ^ (-(((d - 1 : ℕ) : ℝ) * (γ / 2))) *
        (((j - L : ℕ) : ℝ) ^ γ * (2 : ℝ) ^ (-r_rem * (j : ℝ)) *
          (j : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (1 - 1 / θ.toReal) * γ)))
      (fun _ _ ↦ by positivity) hterm_en
    have hpow_rhs :
        (ENNReal.ofReal (C_b * ((2 : ℝ) ^ (-α * (L : ℝ)) *
          (L : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ))))) ^ lpSubaddExp η =
        ENNReal.ofReal ((C_b * ((2 : ℝ) ^ (-α * (L : ℝ)) *
          (L : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ)))) ^ lpSubaddExp η) :=
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_nn
    refine hsum_ofReal.trans (hpow_rhs ▸ ENNReal.ofReal_le_ofReal ?_)
    have hgeom := sum_geom_mul_rpow_Icc hρ_g0 hρ_g1 (mul_nonneg hγ_pos.le hp_nn) hμ_g L K hL1
    have hterm_pow (j : ℕ) (hj : j ∈ Finset.Icc (L + 1) K) :
        (K_c * (2 : ℝ) ^ (-(L : ℝ) * (γ / 2)) *
          (L : ℝ) ^ (-(((d - 1 : ℕ) : ℝ) * (γ / 2))) *
          (((j - L : ℕ) : ℝ) ^ γ * (2 : ℝ) ^ (-r_rem * (j : ℝ)) *
            (j : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (1 - 1 / θ.toReal) * γ))) ^ lpSubaddExp η =
        (K_c * (2 : ℝ) ^ (-(L : ℝ) * (γ / 2)) *
          (L : ℝ) ^ (-(((d - 1 : ℕ) : ℝ) * (γ / 2)))) ^ lpSubaddExp η *
          (((j - L : ℕ) : ℝ) ^ (γ * lpSubaddExp η) * ρ_g ^ (j : ℝ) * (j : ℝ) ^ μ_g) := by
      have hjpos : (0 : ℝ) < j := by
        have := (Finset.mem_Icc.mp hj).1
        exact_mod_cast (by omega : 0 < j)
      have hjL_nn : (0 : ℝ) ≤ ((j - L : ℕ) : ℝ) := Nat.cast_nonneg _
      have hρj : ρ_g ^ (j : ℝ) = ((2 : ℝ) ^ (-r_rem * (j : ℝ))) ^ lpSubaddExp η := by
        dsimp [ρ_g]
        rw [← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
        congr 1; ring
      rw [Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hjL_nn, ← hρj, ← Real.rpow_mul hjpos.le]
    have hsum_eq :
        ∑ j ∈ Finset.Icc (L + 1) K,
          (K_c * (2 : ℝ) ^ (-(L : ℝ) * (γ / 2)) *
            (L : ℝ) ^ (-(((d - 1 : ℕ) : ℝ) * (γ / 2))) *
            (((j - L : ℕ) : ℝ) ^ γ * (2 : ℝ) ^ (-r_rem * (j : ℝ)) *
              (j : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (1 - 1 / θ.toReal) * γ))) ^ lpSubaddExp η =
        (K_c * (2 : ℝ) ^ (-(L : ℝ) * (γ / 2)) *
          (L : ℝ) ^ (-(((d - 1 : ℕ) : ℝ) * (γ / 2)))) ^ lpSubaddExp η *
          ∑ j ∈ Finset.Icc (L + 1) K,
            ((j - L : ℕ) : ℝ) ^ (γ * lpSubaddExp η) * ρ_g ^ (j : ℝ) * (j : ℝ) ^ μ_g := by
      rw [Finset.sum_congr rfl hterm_pow, ← Finset.mul_sum]
    rw [hsum_eq]
    have hρL : ρ_g ^ (L : ℝ) = ((2 : ℝ) ^ (-r_rem * (L : ℝ))) ^ lpSubaddExp η := by
      dsimp [ρ_g]
      rw [← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
      congr 1; ring
    have h_S_g_eq : S_g = (S_g ^ (lpSubaddExp η)⁻¹) ^ lpSubaddExp η := by
      rw [← Real.rpow_mul hS_g_pos.le, inv_mul_cancel₀ hp.ne', Real.rpow_one]
    have hLμ : (L : ℝ) ^ μ_g =
        ((L : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (1 - 1 / θ.toReal) * γ)) ^ lpSubaddExp η := by
      rw [← Real.rpow_mul hLpos.le]
    have h_alg1 : -(L : ℝ) * (γ / 2) + -r_rem * (L : ℝ) = -α * (L : ℝ) := by
      have hγ_half : (1 / θ.toReal - 1 / 2) * γ = δ := by
        dsimp [γ]; rw [hδ_eq]; field_simp [hθhalf_pos.ne']
      calc -(L : ℝ) * (γ / 2) + -r_rem * (L : ℝ)
          = (-r - (1 / θ.toReal - 1 / 2) * γ) * (L : ℝ) := by dsimp [r_rem]; ring
        _ = -(r + δ) * (L : ℝ) := by rw [hγ_half]; ring
        _ = -α * (L : ℝ) := by rw [hα_eq]
    have h_alg2 : -(((d - 1 : ℕ) : ℝ) * (γ / 2)) +
        ((d - 1 : ℕ) : ℝ) * (1 - 1 / θ.toReal) * γ = -δ * ((d - 1 : ℕ) : ℝ) := by
      have hγ_half : (1 / θ.toReal - 1 / 2) * γ = δ := by
        dsimp [γ]; rw [hδ_eq]; field_simp [hθhalf_pos.ne']
      calc -(((d - 1 : ℕ) : ℝ) * (γ / 2)) + ((d - 1 : ℕ) : ℝ) * (1 - 1 / θ.toReal) * γ
          = -((1 / θ.toReal - 1 / 2) * γ) * ((d - 1 : ℕ) : ℝ) := by ring
        _ = -δ * ((d - 1 : ℕ) : ℝ) := by rw [hγ_half]
    calc (K_c * (2 : ℝ) ^ (-(L : ℝ) * (γ / 2)) *
          (L : ℝ) ^ (-(((d - 1 : ℕ) : ℝ) * (γ / 2)))) ^ lpSubaddExp η *
          ∑ j ∈ Finset.Icc (L + 1) K,
            ((j - L : ℕ) : ℝ) ^ (γ * lpSubaddExp η) * ρ_g ^ (j : ℝ) * (j : ℝ) ^ μ_g
        ≤ (K_c * (2 : ℝ) ^ (-(L : ℝ) * (γ / 2)) *
            (L : ℝ) ^ (-(((d - 1 : ℕ) : ℝ) * (γ / 2)))) ^ lpSubaddExp η *
            (S_g * (ρ_g ^ (L : ℝ) * (L : ℝ) ^ μ_g)) := by
          gcongr
      _ = (K_c * (2 : ℝ) ^ (-(L : ℝ) * (γ / 2)) *
            (L : ℝ) ^ (-(((d - 1 : ℕ) : ℝ) * (γ / 2)))) ^ lpSubaddExp η *
            ((S_g ^ (lpSubaddExp η)⁻¹) ^ lpSubaddExp η *
              (((2 : ℝ) ^ (-r_rem * (L : ℝ))) ^ lpSubaddExp η *
                ((L : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (1 - 1 / θ.toReal) * γ)) ^ lpSubaddExp η)) := by
          rw [← h_S_g_eq, hρL, hLμ]
      _ = (C_b * ((2 : ℝ) ^ (-α * (L : ℝ)) *
            (L : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ)))) ^ lpSubaddExp η := by
          rw [← Real.mul_rpow (by positivity) (by positivity),
            ← Real.mul_rpow (by positivity) (by positivity),
            ← Real.mul_rpow (by positivity) (by positivity)]
          congr 1
          have h2_comb : (2 : ℝ) ^ (-(L : ℝ) * (γ / 2)) * (2 : ℝ) ^ (-r_rem * (L : ℝ)) =
              (2 : ℝ) ^ (-α * (L : ℝ)) := by
            rw [← Real.rpow_add two_pos, h_alg1]
          have hL_comb : (L : ℝ) ^ (-(((d - 1 : ℕ) : ℝ) * (γ / 2))) *
              (L : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (1 - 1 / θ.toReal) * γ) =
              (L : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_add hLpos, h_alg2]
          dsimp [C_b]
          calc K_c * (2 : ℝ) ^ (-(L : ℝ) * (γ / 2)) *
                (L : ℝ) ^ (-(((d - 1 : ℕ) : ℝ) * (γ / 2))) *
                (S_g ^ (lpSubaddExp η)⁻¹ *
                  ((2 : ℝ) ^ (-r_rem * (L : ℝ)) *
                    (L : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (1 - 1 / θ.toReal) * γ)))
              = K_c * S_g ^ (lpSubaddExp η)⁻¹ *
                  (((2 : ℝ) ^ (-(L : ℝ) * (γ / 2)) * (2 : ℝ) ^ (-r_rem * (L : ℝ))) *
                    ((L : ℝ) ^ (-(((d - 1 : ℕ) : ℝ) * (γ / 2))) *
                      (L : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (1 - 1 / θ.toReal) * γ))) := by ring
            _ = _ := by rw [h2_comb, hL_comb]

private theorem quasiGelfandNumber_wiener_lt_two_strict {d : ℕ} (hd : 1 ≤ d) {r s : ℝ}
    (hs : 0 ≤ s) {θ η : ℝ≥0∞} (hθ : 0 < θ) (hθη : θ < η) (hη2 : η ≤ 2)
    (hr : max 0 ((1 - PaperLib.NormedSpace.invExponent θ) *
      ((PaperLib.NormedSpace.invExponent θ - PaperLib.NormedSpace.invExponent η) /
        (PaperLib.NormedSpace.invExponent θ - 1 / 2))) < r) :
    let hEmb : HasWeightedEmbedding θ η ((r + s) - s) := by
      rw [hasWeightedEmbedding_iff, add_sub_cancel_right]
      exact Or.inl ⟨hθη.le, (lt_of_le_of_lt (le_max_left _ _) hr).le⟩
    AsympEq
      (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber
        (embedSpace d hθ (lt_trans hθ hθη) hEmb) m).toReal)
      (fun m ↦ (m : ℝ) ^ (-(r - PaperLib.NormedSpace.invExponent η +
        PaperLib.NormedSpace.invExponent θ)) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := by
  intro hEmb
  have hη : 0 < η := lt_trans hθ hθη
  have hθ2 : θ < 2 := lt_of_lt_of_le hθη hη2
  have hθtop : θ ≠ ⊤ := (lt_of_lt_of_le hθ2 (by norm_num)).ne
  have hηtop : η ≠ ⊤ := (lt_of_le_of_lt hη2 (by norm_num)).ne
  have hθt : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθtop
  have hηt : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηtop
  have hθη_real : θ.toReal < η.toReal := ENNReal.toReal_strict_mono hηtop hθη
  have hr_pos : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr
  have hδ : 0 < PaperLib.NormedSpace.invExponent θ - PaperLib.NormedSpace.invExponent η := by
    rw [PaperLib.NormedSpace.invExponent_of_ne_top hθtop,
      PaperLib.NormedSpace.invExponent_of_ne_top hηtop,
      sub_pos]
    exact one_div_lt_one_div_of_lt hθt hθη_real
  set δ : ℝ := PaperLib.NormedSpace.invExponent θ - PaperLib.NormedSpace.invExponent η
  set α : ℝ := r - PaperLib.NormedSpace.invExponent η + PaperLib.NormedSpace.invExponent θ
  set β : ℝ := ((d - 1 : ℕ) : ℝ) * r
  have hα_eq : α = r + δ := by dsimp [α, δ]; ring
  have hEmb0 : HasWeightedEmbedding θ η (r - 0) := by convert hEmb using 1; ring
  have hpow_eq : (fun m : ℕ ↦ (m : ℝ) ^ (-α) * (Real.log m) ^ β) = powLog α β :=
    funext fun m ↦ (powLog_def α β m).symm
  rw [hpow_eq, asympEq_iff]
  have hanti := quasiGelfandNumber_embedSpace_toReal_antitone d hs hθ hη hEmb
  have hupper : AsympLe
      (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) m).toReal)
      (powLog α β) := by
    obtain ⟨n₀, hn₀⟩ := invLayerIndex_bounds d hd
    have hpow_alpha := ((asympEq_iff _ _).mp (rpow_invLayerIndex_asymp d hd α)).1
    obtain ⟨Ca, hCa, na, hna⟩ := (asympLe_iff _ _).mp hpow_alpha
    have hpow_neg := ((asympEq_iff _ _).mp
      (invLayerIndex_rpow_asymp d hd (-δ * ((d - 1 : ℕ) : ℝ)))).1
    obtain ⟨Cd, hCd, nd, hnd⟩ := (asympLe_iff _ _).mp hpow_neg
    have hr_tail : max 0 (PaperLib.NormedSpace.invExponent η -
      PaperLib.NormedSpace.invExponent θ) < r := by
      rw [max_eq_left (by linarith : PaperLib.NormedSpace.invExponent η -
        PaperLib.NormedSpace.invExponent θ ≤ 0)]
      exact hr_pos
    have htail_asymp := ((asympEq_iff _ _).mp
      (eBestTrigApprox_wiener_hypCross_asymp hd hθ hη hs (r := r) (s := s) hr_tail)).1
    obtain ⟨Ct, hCt, nt, hnt⟩ := (asympLe_iff _ _).mp htail_asymp
    have hp := lpSubaddExp_pos hη
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    obtain ⟨n_k, hn_k⟩ := K_fn_bounds d hd hδ hr_pos nt
    let K_fn : ℕ → ℕ := fun n ↦
      Nat.ceil ((n : ℝ) * (1 + δ / r) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n)
    have h_mid_exist : ∃ (C_m : ℕ) (n_m : ℕ) (m_mid : ℕ → ℕ → ℕ) (C_b : ℝ),
        1 ≤ C_m ∧ 0 < C_b ∧ ∀ n : ℕ, n_m ≤ n →
          (∑ j ∈ Finset.range (invLayerIndex d n + 1), layerCard d j +
            ∑ j ∈ Finset.Icc (invLayerIndex d n + 1) (K_fn n), m_mid n j ≤ C_m * 2 ^ n) ∧
          (∑ j ∈ Finset.Icc (invLayerIndex d n + 1) (K_fn n),
            PaperLib.NormedSpace.quasiGelfandNumber
              (blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη) (m_mid n j) ^
              lpSubaddExp η ≤
            (ENNReal.ofReal (C_b * ((2 : ℝ) ^ (-α * (invLayerIndex d n : ℝ)) *
              (invLayerIndex d n : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ))))) ^ lpSubaddExp η) := by
      rcases le_or_gt θ 1 with hθ1 | h1θ
      · exact quasiGelfandNumber_wiener_lt_two_mid_le_one hd hθ hθ1 hθη hη2 hr_pos nt
      · exact quasiGelfandNumber_wiener_lt_two_mid_gt_one hd hθ h1θ hθη hη2 hr nt
    obtain ⟨C₀, n_m, m_mid, C_b, hC₀_ge, hC_b_pos, h_mid⟩ := h_mid_exist
    refine asympLe_of_antitone_dyadic hanti hC₀_ge α β ?_
    set N₀ := max (max n_m n_k) (max (max na nd) (max n₀ 2))
    let C_tot : ℝ := (2 : ℝ) ^ (lpSubaddExp η)⁻¹ *
      (C_b * (Ca * Cd) + Ct) * (Real.log 2) ^ (-β)
    refine (asympLe_iff _ _).mpr ⟨C_tot, by positivity, N₀, fun n hn ↦ ?_⟩
    have hnm : n_m ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hnk : n_k ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hna' : na ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
      (le_max_right _ _))) hn
    have hnd' : nd ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
      (le_max_right _ _))) hn
    have hn₀' : n₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_max_right _ _))) hn
    obtain ⟨_hL1, hLK, hKnt, _hK2n, hK_low⟩ := hn_k n hnk
    obtain ⟨hm_sum, hm_mid_sum⟩ := h_mid n hnm
    set L := invLayerIndex d n
    set K := K_fn n
    let dimFn : ℕ → ℕ := fun j ↦ if j ≤ L then layerCard d j else m_mid n j
    have hdisj : Disjoint (Finset.range (L + 1)) (Finset.Icc (L + 1) K) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      rw [Finset.mem_range] at hj1; rw [Finset.mem_Icc] at hj2; omega
    have hunion : Finset.range (K + 1) = Finset.range (L + 1) ∪ Finset.Icc (L + 1) K := by
      have hLK' : L + 1 ≤ K := hLK
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdim_sum : ∑ j ∈ Finset.range (K + 1), dimFn j ≤ C₀ * 2 ^ n := by
      rw [hunion, Finset.sum_union hdisj]
      have h1 : ∑ j ∈ Finset.range (L + 1), dimFn j = ∑ j ∈ Finset.range (L + 1), layerCard d j :=
        Finset.sum_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun hnot ↦
          absurd (by rw [Finset.mem_range] at hj; omega) hnot
      have h2 : ∑ j ∈ Finset.Icc (L + 1) K, dimFn j = ∑ j ∈ Finset.Icc (L + 1) K, m_mid n j :=
        Finset.sum_congr rfl fun j hj ↦ ite_eq_right_iff.mpr fun hle ↦
          absurd hle (by rw [Finset.mem_Icc] at hj; omega)
      rw [h1, h2]; exact hm_sum
    have hgn_decomp :
        PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb)
          (C₀ * 2 ^ n) ^ lpSubaddExp η ≤
        (ENNReal.ofReal (C_b * ((2 : ℝ) ^ (-α * (L : ℝ)) *
          (L : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ))))) ^ lpSubaddExp η +
        eBestTrigApprox (embedSpace d hθ hη hEmb) (trigToWiener d s hη)
          (hypCross d K : Set (Fin d → ℤ)) ^ lpSubaddExp η := by
      rw [quasiGelfandNumber_embedSpace_eq d hθ hη hs hEmb]
      have hanti_pow : PaperLib.NormedSpace.quasiGelfandNumber (diagOp d ((r + s) - s) hθ hη hEmb)
          (C₀ * 2 ^ n) ^ lpSubaddExp η ≤
          PaperLib.NormedSpace.quasiGelfandNumber (diagOp d ((r + s) - s) hθ hη hEmb)
            (∑ j ∈ Finset.range (K + 1), dimFn j) ^ lpSubaddExp η :=
        ENNReal.rpow_le_rpow (PaperLib.NormedSpace.antitone_quasiGelfandNumber _ hdim_sum) hp.le
      refine hanti_pow.trans ?_
      have hdiag_eq : diagOp d ((r + s) - s) hθ hη hEmb =
          (∑ j ∈ Finset.range (K + 1), blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη) +
            (diagOp d ((r + s) - s) hθ hη hEmb -
              ∑ j ∈ Finset.range (K + 1), blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη) :=
        (add_sub_cancel _ _).symm
      have hq_pow := quasiGelfandNumber_sum_add_tail_le hp
        (by simp : ‖(0 : lp (fun _ : Fin d → ℤ ↦ ℂ) η)‖ = 0)
        (fun x ↦ (lp_isQuasiNorm _ hη).norm_nonneg x) (lp_norm_add_rpow_le _ hη)
        (Finset.range (K + 1)) (fun j ↦ blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη)
        (diagOp d ((r + s) - s) hθ hη hEmb -
          ∑ j ∈ Finset.range (K + 1), blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη)
        dimFn
      rw [← hdiag_eq] at hq_pow
      refine hq_pow.trans ?_
      have hsum_split :
          ∑ j ∈ Finset.range (K + 1),
            PaperLib.NormedSpace.quasiGelfandNumber
              (blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη) (dimFn j) ^ lpSubaddExp η ≤
          (ENNReal.ofReal (C_b * ((2 : ℝ) ^ (-α * (L : ℝ)) *
            (L : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ))))) ^ lpSubaddExp η := by
        rw [hunion, Finset.sum_union hdisj]
        have h_low : ∑ j ∈ Finset.range (L + 1),
            PaperLib.NormedSpace.quasiGelfandNumber
              (blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη) (dimFn j) ^ lpSubaddExp η = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hdim : dimFn j = layerCard d j :=
              ite_eq_left_iff.mpr fun hnot ↦ absurd (by rw [Finset.mem_range] at hj; omega) hnot
            rw [hdim, blockDiagOp_hypLayer_quasiGelfandNumber_zero hθ hη j,
              ENNReal.zero_rpow_of_pos hp]
        have h_mid_eq : ∑ j ∈ Finset.Icc (L + 1) K,
            PaperLib.NormedSpace.quasiGelfandNumber
              (blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη) (dimFn j) ^ lpSubaddExp η =
            ∑ j ∈ Finset.Icc (L + 1) K,
              PaperLib.NormedSpace.quasiGelfandNumber
                (blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη) (m_mid n j) ^
                lpSubaddExp η :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hdim : dimFn j = m_mid n j :=
              ite_eq_right_iff.mpr fun hle ↦ absurd hle (by rw [Finset.mem_Icc] at hj; omega)
            rw [hdim]
        rw [h_low, zero_add, h_mid_eq]
        exact hm_mid_sum
      have htail_le :
          PaperLib.NormedSpace.quasiOpENorm (diagOp d ((r + s) - s) hθ hη hEmb -
            ∑ j ∈ Finset.range (K + 1), blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη) ^
            lpSubaddExp η ≤
          eBestTrigApprox (embedSpace d hθ hη hEmb) (trigToWiener d s hη)
            (hypCross d K : Set (Fin d → ℤ)) ^ lpSubaddExp η := by
        refine ENNReal.rpow_le_rpow ?_ hp.le
        have hEmb_r : diagOp d ((r + s) - s) hθ hη hEmb = diagOp d (r - 0) hθ hη hEmb0 := by
          ext x k; simp [diagOp_apply]
        have hblk_r : (∑ j ∈ Finset.range (K + 1),
            blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη) =
            ∑ j ∈ Finset.range (K + 1), blockDiagOp d (r - 0) (hypLayer d j) hθ hη :=
          Finset.sum_congr rfl fun j _ ↦ by ext x k; simp [blockDiagOp_apply]
        rw [hEmb_r, hblk_r]
        exact quasiOpENorm_diagOp_sub_hypCross_le hθ hη hEmb hEmb0 K
      exact add_le_add hsum_split htail_le
    have htail_nt := hnt K hKnt
    have htail_le_real : (eBestTrigApprox (embedSpace d hθ hη hEmb) (trigToWiener d s hη)
        (hypCross d K : Set (Fin d → ℤ))).toReal ≤ Ct * (2 : ℝ) ^ (-r * (K : ℝ)) := by
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hθη.le h)] at htail_nt
      simpa [mul_comm] using htail_nt
    have htail_lt_top : eBestTrigApprox (embedSpace d hθ hη hEmb) (trigToWiener d s hη)
        (hypCross d K : Set (Fin d → ℤ)) < ⊤ := by
      obtain ⟨C_e, hCe, hbe⟩ := exists_embedSpace_bound d hθ hη hEmb
      rw [eBestTrigApprox_def]
      refine (iSup_le (a := ENNReal.ofReal C_e) fun f ↦
        iInf_le_of_le ⟨0, by simp⟩ ?_).trans_lt ENNReal.ofReal_lt_top
      rw [map_zero, sub_zero]
      exact ENNReal.ofReal_le_ofReal ((hbe f.1).trans (mul_le_of_le_one_right hCe.le f.2))
    have htail_en : eBestTrigApprox (embedSpace d hθ hη hEmb) (trigToWiener d s hη)
        (hypCross d K : Set (Fin d → ℤ)) ≤ ENNReal.ofReal (Ct * (2 : ℝ) ^ (-r * (K : ℝ))) := by
      rw [← ENNReal.ofReal_toReal htail_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal htail_le_real
    have h2K_le : (2 : ℝ) ^ (-r * (K : ℝ)) ≤ (2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ β := by
      have hn_pos : (0 : ℝ) < n := by
        have : (4 : ℝ) < n := (hn₀ n hn₀').2.2.2.2.2
        linarith
      have hexp : -r * (K : ℝ) ≤
          -r * ((n : ℝ) * (1 + δ / r) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n) := by
        nlinarith
      calc (2 : ℝ) ^ (-r * (K : ℝ))
          ≤ (2 : ℝ) ^ (-r * ((n : ℝ) * (1 + δ / r) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two hexp
        _ = (2 : ℝ) ^ (-α * (n : ℝ) + ((d - 1 : ℕ) : ℝ) * r * Real.logb 2 n) := by
            congr 1; rw [hα_eq]; field_simp [hr_pos.ne']; ring
        _ = (2 : ℝ) ^ (-α * (n : ℝ)) * (2 : ℝ) ^ (Real.logb 2 n * β) := by
            rw [Real.rpow_add two_pos]; congr 2; dsimp [β]; ring
        _ = (2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ β := by
            congr 1
            rw [Real.rpow_mul zero_le_two, Real.rpow_logb two_pos one_lt_two.ne' hn_pos]
    have h2L_alpha : (2 : ℝ) ^ (-α * (L : ℝ)) ≤
        Ca * ((2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * α)) := hna n hna'
    have hL_neg : (L : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ)) ≤
        Cd * (n : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ)) := hnd n hnd'
    have hn_pos : (0 : ℝ) < n := by
      have : (4 : ℝ) < n := (hn₀ n hn₀').2.2.2.2.2
      linarith
    have hmid_real : C_b * ((2 : ℝ) ^ (-α * (L : ℝ)) * (L : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ))) ≤
        (C_b * (Ca * Cd)) * ((2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ β) := by
      have hpow_comb : (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * α) * (n : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ)) =
          (n : ℝ) ^ β := by
        rw [← Real.rpow_add hn_pos]
        congr 1; dsimp [β]; rw [hα_eq]; ring
      calc C_b * ((2 : ℝ) ^ (-α * (L : ℝ)) * (L : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ)))
          ≤ C_b * ((Ca * ((2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * α))) *
              (Cd * (n : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ)))) := by gcongr
        _ = (C_b * (Ca * Cd)) * ((2 : ℝ) ^ (-α * (n : ℝ)) *
              ((n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * α) * (n : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ)))) := by
            ring
        _ = (C_b * (Ca * Cd)) * ((2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ β) := by rw [hpow_comb]
    let M_r : ℝ := (C_b * (Ca * Cd) + Ct) * ((2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ β)
    have h1_le_M : C_b * ((2 : ℝ) ^ (-α * (L : ℝ)) * (L : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ))) ≤ M_r :=
      hmid_real.trans (by
        have : 0 ≤ Ct * ((2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ β) := by positivity
        dsimp [M_r]; linarith)
    have h2_le_M : Ct * (2 : ℝ) ^ (-r * (K : ℝ)) ≤ M_r :=
      (mul_le_mul_of_nonneg_left h2K_le hCt.le).trans (by
        have : 0 ≤ (C_b * (Ca * Cd)) * ((2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ β) := by positivity
        dsimp [M_r]; linarith)
    have hgn_pow :
        PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb)
          (C₀ * 2 ^ n) ^ lpSubaddExp η ≤
        2 * (ENNReal.ofReal M_r) ^ lpSubaddExp η := by
      calc PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb)
            (C₀ * 2 ^ n) ^ lpSubaddExp η
          ≤ (ENNReal.ofReal (C_b * ((2 : ℝ) ^ (-α * (L : ℝ)) *
              (L : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ))))) ^ lpSubaddExp η +
            eBestTrigApprox (embedSpace d hθ hη hEmb) (trigToWiener d s hη)
              (hypCross d K : Set (Fin d → ℤ)) ^ lpSubaddExp η := hgn_decomp
        _ ≤ (ENNReal.ofReal M_r) ^ lpSubaddExp η + (ENNReal.ofReal M_r) ^ lpSubaddExp η :=
            add_le_add (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h1_le_M) hp.le)
              (ENNReal.rpow_le_rpow (htail_en.trans (ENNReal.ofReal_le_ofReal h2_le_M)) hp.le)
        _ = 2 * (ENNReal.ofReal M_r) ^ lpSubaddExp η := by ring
    have hgn_en :
        PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) (C₀ * 2 ^ n) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (lpSubaddExp η)⁻¹ * M_r) := by
      have hp_inv : 0 ≤ (lpSubaddExp η)⁻¹ := by positivity
      have hrp := ENNReal.rpow_le_rpow hgn_pow hp_inv
      rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ hp_inv, ← ENNReal.rpow_mul,
        mul_inv_cancel₀ hp.ne', ENNReal.rpow_one] at hrp
      refine hrp.trans_eq ?_
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp_inv,
        ← ENNReal.ofReal_mul (by positivity)]
    have hgn_real :
        (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) (C₀ * 2 ^ n)).toReal ≤
        (2 : ℝ) ^ (lpSubaddExp η)⁻¹ * M_r :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hgn_en
    have hlog2n : Real.log ((2 ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hpow2_eq : ((2 ^ n : ℕ) : ℝ) ^ (-α) = (2 : ℝ) ^ (-α * (n : ℝ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 n, ← Real.rpow_mul zero_le_two,
        mul_comm]
    have hn_log : (n : ℝ) ^ β = (Real.log 2) ^ (-β) * (Real.log ((2 ^ n : ℕ) : ℝ)) ^ β := by
      rw [hlog2n, Real.mul_rpow hn_pos.le hlog2_pos.le, mul_left_comm,
        ← Real.rpow_add hlog2_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    refine hgn_real.trans_eq ?_
    dsimp [M_r, C_tot]
    rw [powLog_def, ← hpow2_eq, hn_log]
    ring
  exact ⟨hupper,
    quasiGelfandNumber_wiener_lt_two_lower hd hs hθ hθη hη2 hr_pos hEmb⟩

/-- **Theorem `thm:gel_th<eta<2`**: for `0 < θ ≤ η ≤ 2`, `s ≥ 0`, and
`r > ((2 (η - θ)(θ - 1)) / (η (2 - θ) θ))_+`,
`c_m(id : A^{r+s}_θ(𝕋^d) → A^s_η(𝕋^d)) ≍ m^{-(r - 1/η + 1/θ)} (log m)^{(d - 1) r}`. -/
theorem quasiGelfandNumber_wiener_lt_two {d : ℕ} (hd : 1 ≤ d) {r s : ℝ} (hs : 0 ≤ s)
    {θ η : ℝ≥0∞} (hθ : 0 < θ) (hθη : θ ≤ η) (hη2 : η ≤ 2)
    (hr : max 0 ((1 - PaperLib.NormedSpace.invExponent θ) *
      ((PaperLib.NormedSpace.invExponent θ - PaperLib.NormedSpace.invExponent η) /
        (PaperLib.NormedSpace.invExponent θ - 1 / 2))) < r) :
    let hEmb : HasWeightedEmbedding θ η ((r + s) - s) := by
      rw [hasWeightedEmbedding_iff, add_sub_cancel_right]
      exact Or.inl ⟨hθη, (lt_of_le_of_lt (le_max_left _ _) hr).le⟩
    AsympEq
      (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber
        (embedSpace d hθ (lt_of_lt_of_le hθ hθη) hEmb) m).toReal)
      (fun m ↦ (m : ℝ) ^ (-(r - PaperLib.NormedSpace.invExponent η +
        PaperLib.NormedSpace.invExponent θ)) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := by
  intro hEmb
  rcases eq_or_lt_of_le hθη with rfl | hlt
  · have hr_ge : PaperLib.NormedSpace.invExponent θ - PaperLib.NormedSpace.invExponent θ < r := by
      rw [sub_self]
      exact lt_of_le_of_lt (le_max_left _ _) hr
    exact quasiGelfandNumber_wiener_ge_eta hd hs hθ hθ le_rfl hr_ge
  · exact quasiGelfandNumber_wiener_lt_two_strict hd hs hθ hlt hη2 hr

/-- **Theorem `thm:gel_th<2<eta`**: for `1 ≤ θ ≤ 2 ≤ η ≤ ∞`, `s ≥ 0`, and `r > 1 - 1/θ`,
`c_m(id : A^{r+s}_θ(𝕋^d) → A^s_η(𝕋^d)) ≍ m^{-(r - 1/2 + 1/θ)} (log m)^{(d - 1) r}`. -/
theorem quasiGelfandNumber_wiener_one_le_two_le {d : ℕ} (hd : 1 ≤ d) {r s : ℝ} (hs : 0 ≤ s)
    {θ η : ℝ≥0∞} (h1θ : 1 ≤ θ) (hθ2 : θ ≤ 2) (h2η : 2 ≤ η)
    (hr : 1 - PaperLib.NormedSpace.invExponent θ < r) :
    let hEmb : HasWeightedEmbedding θ η ((r + s) - s) := by
      rw [hasWeightedEmbedding_iff, add_sub_cancel_right]
      have h1_nonneg : 0 ≤ 1 - PaperLib.NormedSpace.invExponent θ := by
        have hle : PaperLib.NormedSpace.invExponent θ ≤ 1 := by
          have := invExponent_le_of_le zero_lt_one h1θ
          simpa [PaperLib.NormedSpace.invExponent_def] using this
        linarith
      exact Or.inl ⟨hθ2.trans h2η, (lt_of_le_of_lt h1_nonneg hr).le⟩
    AsympEq
      (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber
        (embedSpace d (lt_of_lt_of_le zero_lt_one h1θ)
          (lt_of_lt_of_le (by norm_num) h2η) hEmb) m).toReal)
      (fun m ↦ (m : ℝ) ^ (-(r - 1 / 2 + PaperLib.NormedSpace.invExponent θ)) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := by
  intro hEmb
  have hθ : 0 < θ := lt_of_lt_of_le zero_lt_one h1θ
  have h2_pos : (0 : ℝ≥0∞) < 2 := by norm_num
  have hη : 0 < η := lt_of_lt_of_le h2_pos h2η
  have hθtop : θ ≠ ⊤ := (lt_of_le_of_lt hθ2 (by norm_num)).ne
  have hθt : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθtop
  have hr_pos : 0 < r := by
    have hle : PaperLib.NormedSpace.invExponent θ ≤ 1 := by
      have := invExponent_le_of_le zero_lt_one h1θ
      simpa [PaperLib.NormedSpace.invExponent_def] using this
    linarith
  set α : ℝ := r - 1 / 2 + PaperLib.NormedSpace.invExponent θ
  set β : ℝ := ((d - 1 : ℕ) : ℝ) * r
  have hpow_eq : (fun m : ℕ ↦ (m : ℝ) ^ (-α) * (Real.log m) ^ β) = powLog α β :=
    funext fun m ↦ (powLog_def α β m).symm
  rw [hpow_eq, asympEq_iff]
  have hanti := quasiGelfandNumber_embedSpace_toReal_antitone d hs hθ hη hEmb
  have hupper : AsympLe
      (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) m).toReal)
      (powLog α β) := by
    have hEmb1 : HasWeightedEmbedding θ 2 ((r + s) - s) := by
      rw [hasWeightedEmbedding_iff, add_sub_cancel_right]
      exact Or.inl ⟨hθ2, hr_pos.le⟩
    have hEmb2 : HasWeightedEmbedding 2 η (s - s) := by
      rw [hasWeightedEmbedding_iff, sub_self]
      exact Or.inl ⟨h2η, le_rfl⟩
    have hEmb2_0 : HasWeightedEmbedding 2 η 0 := by simpa using hEmb2
    have hinv2 : PaperLib.NormedSpace.invExponent 2 = 1 / 2 := by
      rw [PaperLib.NormedSpace.invExponent_of_ne_top (by norm_num)]; norm_num
    have hr2 : max 0 ((1 - PaperLib.NormedSpace.invExponent θ) *
        ((PaperLib.NormedSpace.invExponent θ - PaperLib.NormedSpace.invExponent 2) /
          (PaperLib.NormedSpace.invExponent θ - 1 / 2))) < r := by
      rw [hinv2]
      rcases eq_or_lt_of_le hθ2 with rfl | hlt
      · rw [hinv2, sub_self, zero_div, mul_zero, max_self]
        exact hr_pos
      · have hne : PaperLib.NormedSpace.invExponent θ - 1 / 2 ≠ 0 := by
          rw [PaperLib.NormedSpace.invExponent_of_ne_top hθtop, sub_ne_zero]
          have hθ2_real : θ.toReal < 2 := by
            simpa using ENNReal.toReal_strict_mono (by norm_num) hlt
          exact (one_div_lt_one_div_of_lt hθt hθ2_real).ne'
        rw [div_self hne, mul_one]
        exact max_lt hr_pos hr
    have hup2 := ((asympEq_iff _ _).mp
      (quasiGelfandNumber_wiener_lt_two hd hs hθ hθ2 le_rfl hr2)).1
    rw [hinv2] at hup2
    obtain ⟨C, hC, N, hN⟩ := (asympLe_iff _ _).mp hup2
    refine (asympLe_iff _ _).mpr ⟨C, hC, N, fun m hm ↦ ?_⟩
    have hcomp_op : embedSpace d hθ hη hEmb =
        (embedSpace d h2_pos hη hEmb2).comp (embedSpace d hθ h2_pos hEmb1) := by
      ext f; simp
    have hlt_R : PaperLib.NormedSpace.quasiOpENorm (embedSpace d h2_pos hη hEmb2) ≤ 1 := by
      have hdiag : PaperLib.NormedSpace.quasiOpENorm (embedSpace d h2_pos hη hEmb2) =
          PaperLib.NormedSpace.quasiOpENorm (diagOp d (s - s) h2_pos hη hEmb2) := by
        rw [← quasiGelfandNumber_zero_eq (embedSpace d h2_pos hη hEmb2),
          ← quasiGelfandNumber_zero_eq (diagOp d (s - s) h2_pos hη hEmb2),
          quasiGelfandNumber_embedSpace_eq d h2_pos hη hs hEmb2]
      rw [hdiag]
      have hdiag0 : diagOp d (s - s) h2_pos hη hEmb2 =
          diagOp d 0 h2_pos hη hEmb2_0 := by
        ext x k; simp [diagOp_apply]
      rw [hdiag0]
      exact quasiOpENorm_diagOp_zero_le_one d h2_pos h2η hEmb2_0
    have hlt_S : PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ h2_pos hEmb1) m < ⊤ := by
      rw [quasiGelfandNumber_embedSpace_eq d hθ h2_pos hs hEmb1]
      have h0 : PaperLib.NormedSpace.quasiGelfandNumber (diagOp d ((r +
        s) - s) hθ h2_pos hEmb1) 0 < ⊤ := by
        rw [quasiGelfandNumber_zero_eq]
        exact quasiOpENorm_diagOp_lt_top d ((r + s) - s) hθ h2_pos hEmb1
      exact (PaperLib.NormedSpace.antitone_quasiGelfandNumber
        (diagOp d ((r + s) - s) hθ h2_pos hEmb1) (Nat.zero_le m)).trans_lt h0
    have hgn_le : PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) m ≤
        PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ h2_pos hEmb1) m := by
      rw [hcomp_op]
      refine (quasiGelfandNumber_comp_le_left
        (WeightedWienerSpace.isQuasiNorm (d := d) (r := s) h2_pos)
        (WeightedWienerSpace.isQuasiNorm (d := d) (r := s) hη) _ _ m
        (hlt_R.trans_lt ENNReal.one_lt_top) hlt_S).trans ?_
      exact mul_le_of_le_one_left bot_le hlt_R
    have hreal_le :
        (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) m).toReal ≤
        (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ h2_pos hEmb1) m).toReal :=
      ENNReal.toReal_mono hlt_S.ne hgn_le
    rw [powLog_def]
    exact hreal_le.trans (hN m hm)
  have hlower : AsympLe (powLog α β)
      (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) m).toReal) := by
    refine asympLe_dyadic_of_antitone hanti α β ?_
    obtain ⟨c_d, n_cd, hcd⟩ := (invLayerIndex_asymp d hd).2
    obtain ⟨n₀, hn₀⟩ := invLayerIndex_bounds d hd
    have hpow_r := ((asympEq_iff _ _).mp (rpow_invLayerIndex_asymp d hd r)).2
    obtain ⟨Cr, hCr, nr, hnr⟩ := (asympLe_iff _ _).mp hpow_r
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h_lp_lower : ∃ c_l : ℝ, 0 < c_l ∧ ∀ N m : ℕ, 1 ≤ m → 2 * m ≤ N →
        ENNReal.ofReal (c_l * (m : ℝ) ^ (-(PaperLib.NormedSpace.invExponent θ - 1 / 2))) ≤
          PaperLib.NormedSpace.quasiGelfandNumber (PaperLib.NormedSpace.lpFiniteId ℂ N θ η) m := by
      rcases eq_or_lt_of_le h1θ with rfl | hlt
      · obtain ⟨c₁, hc₁, hvyb⟩ := vybiral_lpFiniteId_one_ge_two_lower (q := η) h2η
        refine ⟨c₁ * Real.sqrt (1 / 2), mul_pos hc₁ (Real.sqrt_pos.mpr (by norm_num)),
          fun N m hm h2mN ↦ ?_⟩
        have hmN : m < N := by omega
        have hvy := hvyb N m hm hmN
        have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_trans hm hmN)
        have h2N : (m : ℝ) ≤ (N : ℝ) / 2 := by
          have : 2 * (m : ℝ) ≤ N := by exact_mod_cast h2mN
          linarith
        have hsqrt_ge : Real.sqrt (1 / 2) ≤ Real.sqrt (1 - (m : ℝ) / N) := by
          refine Real.sqrt_le_sqrt ?_
          have hdiv : (m : ℝ) / N ≤ 1 / 2 := (div_le_iff₀ hNpos).mpr (by linarith)
          linarith
        have hinv1 : -(PaperLib.NormedSpace.invExponent 1 - 1 / 2) = -(1 / 2 : ℝ) := by
          rw [PaperLib.NormedSpace.invExponent_of_ne_top ENNReal.one_ne_top]; norm_num
        rw [hinv1]
        have hrhs : (c₁ * Real.sqrt (1 / 2)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤
            c₁ * max ((N : ℝ) ^ (PaperLib.NormedSpace.invExponent η - 1))
              ((m : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 - (m : ℝ) / N)) := by
          calc (c₁ * Real.sqrt (1 / 2)) * (m : ℝ) ^ (-(1 / 2 : ℝ))
              = c₁ * ((m : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 / 2)) := by ring
            _ ≤ c₁ * ((m : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 - (m : ℝ) / N)) := by gcongr
            _ ≤ c₁ * max ((N : ℝ) ^ (PaperLib.NormedSpace.invExponent η - 1))
                  ((m : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 - (m : ℝ) / N)) := by
                gcongr; exact le_max_right _ _
        exact (ENNReal.ofReal_le_ofReal hrhs).trans hvy
      · have h1θ_real : 1 < θ.toReal := by simpa using ENNReal.toReal_strict_mono hθtop hlt
        have hθ2_real : θ.toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by norm_num) hθ2
        obtain ⟨c₁, _c₂, hc₁, _hc₂, hvyb⟩ :=
          vybiral_lpFiniteId_ge_two_bounds h1θ_real hθ2_real h2η
        refine ⟨c₁ * Real.sqrt (1 / 2), mul_pos hc₁ (Real.sqrt_pos.mpr (by norm_num)),
          fun N m hm h2mN ↦ ?_⟩
        have hmN : m < N := by omega
        have hvy := (hvyb N m hm hmN).1
        have hθeq : ENNReal.ofReal θ.toReal = θ := ENNReal.ofReal_toReal hθtop
        rw [hθeq] at hvy
        have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_trans hm hmN)
        have hN_ge : (m : ℝ) ≤ N := by exact_mod_cast hmN.le
        have h1θ_pos : 0 ≤ 1 - 1 / θ.toReal := by
          rw [sub_nonneg, div_le_one hθt]; exact h1θ_real.le
        have hhalf_le : 1 / 2 - 1 / θ.toReal ≤ 0 := by
          rw [sub_nonpos]; exact one_div_le_one_div_of_le hθt hθ2_real
        have hmin_ge : (m : ℝ) ^ (1 / 2 - 1 / θ.toReal) ≤
            min 1 ((N : ℝ) ^ (1 - 1 / θ.toReal) * (m : ℝ) ^ (-(1 / 2 : ℝ))) := by
          refine le_min (Real.rpow_le_one_of_one_le_of_nonpos hm1 hhalf_le) ?_
          calc (m : ℝ) ^ (1 / 2 - 1 / θ.toReal)
              = (m : ℝ) ^ (1 - 1 / θ.toReal) * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
                rw [← Real.rpow_add hmpos]; congr 1; ring
            _ ≤ (N : ℝ) ^ (1 - 1 / θ.toReal) * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by gcongr
        have hsqrt_ge : Real.sqrt (1 / 2) ≤ Real.sqrt (1 - (m : ℝ) / N) := by
          refine Real.sqrt_le_sqrt ?_
          have h2N : (m : ℝ) ≤ (N : ℝ) / 2 := by
            have : 2 * (m : ℝ) ≤ N := by exact_mod_cast h2mN
            linarith
          have hdiv : (m : ℝ) / N ≤ 1 / 2 := (div_le_iff₀ hNpos).mpr (by linarith)
          linarith
        have hinv_eq : -(PaperLib.NormedSpace.invExponent θ - 1 / 2) = 1 / 2 - 1 / θ.toReal := by
          rw [PaperLib.NormedSpace.invExponent_of_ne_top hθtop]; ring
        rw [hinv_eq]
        have hrhs : (c₁ * Real.sqrt (1 / 2)) * (m : ℝ) ^ (1 / 2 - 1 / θ.toReal) ≤
            c₁ * max ((N : ℝ) ^ (PaperLib.NormedSpace.invExponent η - 1 / θ.toReal))
              (min 1 ((N : ℝ) ^ (1 - 1 / θ.toReal) * (m : ℝ) ^ (-(1 / 2 : ℝ))) *
                Real.sqrt (1 - (m : ℝ) / N)) := by
          calc (c₁ * Real.sqrt (1 / 2)) * (m : ℝ) ^ (1 / 2 - 1 / θ.toReal)
              = c₁ * ((m : ℝ) ^ (1 / 2 - 1 / θ.toReal) * Real.sqrt (1 / 2)) := by ring
            _ ≤ c₁ * (min 1 ((N : ℝ) ^ (1 - 1 / θ.toReal) * (m : ℝ) ^ (-(1 / 2 : ℝ))) *
                  Real.sqrt (1 - (m : ℝ) / N)) := by gcongr
            _ ≤ c₁ * max ((N : ℝ) ^ (PaperLib.NormedSpace.invExponent η - 1 / θ.toReal))
                  (min 1 ((N : ℝ) ^ (1 - 1 / θ.toReal) * (m : ℝ) ^ (-(1 / 2 : ℝ))) *
                    Real.sqrt (1 - (m : ℝ) / N)) := by gcongr; exact le_max_right _ _
        exact (ENNReal.ofReal_le_ofReal hrhs).trans hvy
    obtain ⟨c_l, hc_l, h_lp⟩ := h_lp_lower
    have hEmb0 : HasWeightedEmbedding θ η (r - 0) := by convert hEmb using 1; ring
    set δ : ℝ := PaperLib.NormedSpace.invExponent θ - 1 / 2
    have hα_eq : α = r + δ := by dsimp [α, δ]; ring
    set n₁ := max (max n_cd n₀) (max nr 2)
    refine (asympLe_iff _ _).mpr
      ⟨Cr * (2 : ℝ) ^ (r * ((c_d + 1 : ℕ) : ℝ)) * (Real.log 2) ^ β * c_l⁻¹,
        by positivity, n₁, fun n hn ↦ ?_⟩
    have hncd : n_cd ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn₀' : n₀ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hnr' : nr ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    set J := invLayerIndex d n + c_d
    set N := layerCard d J
    have hN_ge : 2 * 2 ^ n ≤ N := by
      have := hcd n hncd
      rwa [pow_succ'] at this
    have hm_ge1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hc_S : ∀ k ∈ hypLayer d J,
        (2 : ℝ) ^ (-r * ((J + 1 : ℕ) : ℝ)) ≤ omegaWeight k ^ (-(r - 0)) :=
      fun k hk ↦ by
        obtain ⟨_, hhigh⟩ := omegaWeight_mem_hypLayer_bounds hk
        have h := Real.rpow_le_rpow_of_nonpos (omegaWeight_pos k) hhigh (neg_nonpos.mpr hr_pos.le)
        rw [← Real.rpow_mul zero_le_two, mul_comm (J : ℝ)] at h
        have hstep : (2 : ℝ) ^ (-r * ((J + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-r * (J : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          push_cast; nlinarith
        simpa using hstep.trans h
    have hblk_le := quasiGelfandNumber_lpFiniteId_le_diagOp (hypLayer d J) hθ hη hEmb0
      (c_S := (2 : ℝ) ^ (-r * ((J + 1 : ℕ) : ℝ))) (by positivity) hc_S (2 ^ n)
    rw [card_hypLayer] at hblk_le
    have hlow_en :
        ENNReal.ofReal ((2 : ℝ) ^ (-r * ((J + 1 : ℕ) : ℝ)) * (c_l * ((2 ^ n : ℕ) : ℝ) ^ (-δ))) ≤
          PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) (2 ^ n) := by
      have hdiag_eq : PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) (2 ^ n) =
          PaperLib.NormedSpace.quasiGelfandNumber (diagOp d (r - 0) hθ hη hEmb0) (2 ^ n) := by
        rw [quasiGelfandNumber_embedSpace_eq d hθ hη hs hEmb]
        congr 1; ext x k; simp [diagOp_apply]
      rw [hdiag_eq, ENNReal.ofReal_mul (by positivity)]
      exact (mul_le_mul_of_nonneg_left (h_lp N (2 ^ n) hm_ge1 hN_ge) bot_le).trans hblk_le
    have hne_top : PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) (2 ^ n) ≠
      ⊤ := by
      rw [quasiGelfandNumber_embedSpace_eq d hθ hη hs hEmb]
      have h0 : PaperLib.NormedSpace.quasiGelfandNumber (diagOp d ((r +
        s) - s) hθ hη hEmb) 0 < ⊤ := by
        rw [quasiGelfandNumber_zero_eq]
        exact quasiOpENorm_diagOp_lt_top d ((r + s) - s) hθ hη hEmb
      have h_ant := PaperLib.NormedSpace.antitone_quasiGelfandNumber
        (diagOp d ((r + s) - s) hθ hη hEmb) (Nat.zero_le (2 ^ n))
      exact (h_ant.trans_lt h0).ne
    have hreal_le : (2 : ℝ) ^ (-r * ((J + 1 : ℕ) : ℝ)) * (c_l * ((2 ^ n : ℕ) : ℝ) ^ (-δ)) ≤
        (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) (2 ^ n)).toReal :=
      (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
        (hlow_en.trans (ENNReal.ofReal_toReal hne_top).ge)
    have h2J_eq : (2 : ℝ) ^ (-r * (invLayerIndex d n : ℝ)) =
        (2 : ℝ) ^ (r * ((c_d + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-r * ((J + 1 : ℕ) : ℝ)) := by
      have hJ : ((J + 1 : ℕ) : ℝ) = (invLayerIndex d n : ℝ) + ((c_d + 1 : ℕ) : ℝ) := by
        dsimp [J]; push_cast; ring
      rw [← Real.rpow_add two_pos]; congr 1; rw [hJ]; ring
    have hnr_le := hnr n hnr'
    have hlog2n : Real.log ((2 ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hn_pos : (0 : ℝ) < n := by
      have : (4 : ℝ) < n := (hn₀ n hn₀').2.2.2.2.2
      linarith
    have hpow2_eq : ((2 ^ n : ℕ) : ℝ) ^ (-r) = (2 : ℝ) ^ (-r * (n : ℝ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 n, ← Real.rpow_mul zero_le_two,
        mul_comm]
    have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast pow_pos zero_lt_two n
    calc powLog α β (2 ^ n)
        = ((2 : ℝ) ^ (-r * (n : ℝ)) * (n : ℝ) ^ β) *
            ((2 ^ n : ℕ) : ℝ) ^ (-δ) * (Real.log 2) ^ β := by
          rw [powLog_def, hlog2n, Real.mul_rpow hn_pos.le hlog2_pos.le, hα_eq, neg_add,
            Real.rpow_add h2n_pos, hpow2_eq]
          ring
      _ ≤ (Cr * (2 : ℝ) ^ (-r * (invLayerIndex d n : ℝ))) *
            ((2 ^ n : ℕ) : ℝ) ^ (-δ) * (Real.log 2) ^ β := by gcongr
      _ = (Cr * (2 : ℝ) ^ (r * ((c_d + 1 : ℕ) : ℝ)) * (Real.log 2) ^ β * c_l⁻¹) *
            ((2 : ℝ) ^ (-r * ((J + 1 : ℕ) : ℝ)) * (c_l * ((2 ^ n : ℕ) : ℝ) ^ (-δ))) := by
          rw [h2J_eq]
          field_simp [hc_l.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hreal_le (by positivity)
  exact ⟨hupper, hlower⟩

end

end Papers.arxiv_2611_12558
