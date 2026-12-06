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

private theorem quasiGelfandNumber_toLp_antitone' (d : ℕ) {r : ℝ} {θ q : ℝ≥0∞}
    (hθ : 0 < θ) [Fact (1 ≤ q)] (hEmb : HasWeightedEmbedding θ 1 r)
    {m n : ℕ} (hmn : m ≤ n) :
    (PaperLib.NormedSpace.quasiGelfandNumber (toLp d r hθ hEmb (q := q)) n).toReal ≤
      (PaperLib.NormedSpace.quasiGelfandNumber (toLp d r hθ hEmb (q := q)) m).toReal := by
  obtain ⟨B, _, hB⟩ := exists_toCont_bound d r hθ hEmb
  have hlt : PaperLib.NormedSpace.quasiGelfandNumber (toLp d r hθ hEmb (q := q)) m < ⊤ := by
    refine (PaperLib.NormedSpace.antitone_quasiGelfandNumber _ (Nat.zero_le m)).trans_lt ?_
    rw [quasiGelfandNumber_zero_eq]
    refine (PaperLib.NormedSpace.quasiOpENorm_le_of_forall (r := max B 0) fun f hf ↦ ?_).trans_lt
      ENNReal.ofReal_lt_top
    rw [toLp_apply, Lp.norm_def]
    refine ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) ?_
    rw [eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := q) (μ := volume) (𝕜 := ℂ) _)]
    exact (eLpNorm_le_eLpNorm_of_exponent_le (le_top : q ≤ ⊤)).trans (by
        rw [eLpNorm_exponent_top (toCont d r hθ hEmb f).continuous.aestronglyMeasurable]
        refine eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun x ↦ ?_)
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (((ContinuousMap.norm_coe_le_norm _ x).trans
          (hB f)).trans ((mul_le_of_le_one_right (by positivity) hf).trans (le_max_left _ _))))
  exact ENNReal.toReal_mono hlt.ne (PaperLib.NormedSpace.antitone_quasiGelfandNumber _ hmn)

theorem wiener_lq_gt_two_dyadic_upper {d : ℕ} {r : ℝ} {θ q : ℝ≥0∞}
    (hθ : 0 < θ) (hq2 : 2 < q) (hqtop : q ≠ ⊤) [Fact (1 ≤ q)] (hEmb : HasWeightedEmbedding θ 1 r)
    (α β : ℝ) (C₀ n₀ : ℕ) (hC₀ : 1 ≤ C₀)
    (m_mid : ℕ → ℕ → ℕ) (B_mid : ℕ → ℕ → ℝ) (K_fn : ℕ → ℕ)
    (C_b C_t : ℝ) (hCb : 0 < C_b) (hCt : 0 < C_t)
    (h_cond : ∀ n : ℕ, n₀ ≤ n →
      let L := invLayerIndex d n
      L + 1 ≤ K_fn n ∧
      (∑ j ∈ Finset.range (L + 1), layerCard d j +
        ∑ j ∈ Finset.Icc (L + 1) (K_fn n), m_mid n j ≤ C₀ * 2 ^ n) ∧
      (∀ j ∈ Finset.Icc (L + 1) (K_fn n), 0 < B_mid n j ∧
        PaperLib.NormedSpace.quasiGelfandNumber
          (blockDiagOp d r (hypLayer d j) hθ (by norm_num : (0 : ℝ≥0∞) < 2)) (m_mid n j) ≤
          ENNReal.ofReal (B_mid n j)) ∧
      (∑ j ∈ Finset.Icc (L + 1) (K_fn n),
        ((2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) * B_mid n j) ^ q.toReal) ^
          (1 / q.toReal) ≤ C_b * ((2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ β) ∧
      ∀ f : WeightedWienerSpace d r θ, ‖f‖ ≤ 1 →
        ‖toLp d r hθ hEmb (q := q) f -
          ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin d))) ℂ
            (trigSumHypCross hθ hEmb (K_fn n) f)‖ ≤
          C_t * ((2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ β)) :
    AsympLe
      (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber (toLp d r hθ hEmb (q := q)) m).toReal)
      (powLog α β) := by
  have h2_lt_qR : 2 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqtop hq2
  have hqR_pos : 0 < q.toReal := lt_trans two_pos h2_lt_qR
  obtain ⟨C_tem, hC_tem, hTem⟩ := temlyakov_trigSumHypCross_le (d := d) (r := r) hθ hq2 hqtop hEmb
  have hanti : ∀ m n : ℕ, 1 ≤ m → m ≤ n →
      (PaperLib.NormedSpace.quasiGelfandNumber (toLp d r hθ hEmb (q := q)) n).toReal ≤
        (PaperLib.NormedSpace.quasiGelfandNumber (toLp d r hθ hEmb (q := q)) m).toReal :=
    fun _ _ _ hmn ↦ quasiGelfandNumber_toLp_antitone' d hθ hEmb hmn
  refine asympLe_of_antitone_dyadic hanti hC₀ α β ?_
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_tot : ℝ := (C_t + 2 * C_tem * C_b) * (Real.log 2) ^ (-β)
  refine (asympLe_iff _ _).mpr ⟨C_tot, by positivity, max n₀ 2, fun n hn ↦ ?_⟩
  have hn₀ : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set L := invLayerIndex d n
  set K := K_fn n
  obtain ⟨hLK, hcodim_sum, hblk, htem_sum, htail_bd⟩ := h_cond n hn₀
  have hN_exists : ∀ j ∈ Finset.Icc (L + 1) K, ∃ N : Submodule ℂ (lp (fun _ : Fin d → ℤ ↦ ℂ) θ),
      Module.rank ℂ (lp (fun _ : Fin d → ℤ ↦ ℂ) θ ⧸ N) ≤ m_mid n j ∧
      ∀ x ∈ N, ‖x‖ ≤ 1 →
        ‖blockDiagOp d r (hypLayer d j) hθ (by norm_num : (0 : ℝ≥0∞) < 2) x‖ ≤
          2 * B_mid n j := fun j hj ↦
    exists_subspace_of_quasiGelfandNumber_lt _ (m_mid n j) (B_mid n j)
      (hblk j hj).1 (hblk j hj).2
  choose N_mid hN_rank hN_bd using hN_exists
  let M_low : Submodule ℂ (WeightedWienerSpace d r θ) :=
    ⨅ j ∈ Finset.range (L + 1),
      LinearMap.ker (hypLayerProj (hypLayer d j) r θ)
  let M_mid : Submodule ℂ (WeightedWienerSpace d r θ) :=
    ⨅ j ∈ Finset.Icc (L + 1) K,
      if hj : j ∈ Finset.Icc (L + 1) K then
        (N_mid j hj).comap (WeightedWienerSpace.coeffMap d r hθ)
      else ⊤
  let M : Submodule ℂ (WeightedWienerSpace d r θ) := M_low ⊓ M_mid
  have hM_codim : Module.rank ℂ (WeightedWienerSpace d r θ ⧸ M) ≤ ↑(C₀ * 2 ^ n) := by
    have h1 : Module.rank ℂ (WeightedWienerSpace d r θ ⧸ M_low) ≤
        ∑ j ∈ Finset.range (L + 1), (layerCard d j : Cardinal) := by
      refine (rank_quotient_iInf_le (Finset.range (L + 1)) _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [← card_hypLayer d j]
      exact rank_quotient_ker_hypLayerProj_le (hypLayer d j) r θ
    have h2 : Module.rank ℂ (WeightedWienerSpace d r θ ⧸ M_mid) ≤
        ∑ j ∈ Finset.Icc (L + 1) K, (m_mid n j : Cardinal) := by
      refine (rank_quotient_iInf_le (Finset.Icc (L + 1) K) _).trans
        (Finset.sum_le_sum fun j hj ↦ ?_)
      have h_eq : (if hj' : j ∈ Finset.Icc (L + 1) K then
            Submodule.comap (WeightedWienerSpace.coeffMap d r hθ) (N_mid j hj') else ⊤) =
          Submodule.comap (WeightedWienerSpace.coeffMap d r hθ) (N_mid j hj) :=
        dite_eq_left_of_eq_true (eq_true hj)
      rw [h_eq]
      exact (rank_quotient_comap_le _ _).trans (hN_rank j hj)
    have h12 := (rank_quotient_inf_le M_low M_mid).trans (add_le_add h1 h2)
    exact h12.trans (by exact_mod_cast hcodim_sum)
  have hgn_le : PaperLib.NormedSpace.quasiGelfandNumber (toLp d r hθ hEmb (q := q)) (C₀ * 2 ^ n) ≤
      ENNReal.ofReal (C_t * ((2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ β) +
        2 * C_tem * C_b * ((2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ β)) := by
    refine (PaperLib.NormedSpace.quasiGelfandNumber_le _ hM_codim).trans ?_
    rw [PaperLib.NormedSpace.quasiSubmoduleENorm_def]
    refine iSup_le fun f ↦ ENNReal.ofReal_le_ofReal ?_
    have hfM : f.1 ∈ M := f.2.1
    have hf1 : ‖f.1‖ ≤ 1 := f.2.2
    have hzero : ∀ j ∈ Finset.range (L + 1), ∀ k ∈ hypLayer d j,
        UnitAddTorus.mFourierCoeff f.1.toLpOne k = 0 := by
      intro j hj k hk
      have hf_low : f.1 ∈ M_low := (Submodule.mem_inf.mp hfM).1
      have hf_j : f.1 ∈ LinearMap.ker (hypLayerProj (hypLayer d j) r θ) :=
        (iInf₂_le j hj : M_low ≤ _) hf_low
      exact mem_ker_hypLayerProj_iff.mp hf_j k hk
    have hTem_f :
        (eLpNorm (trigSumHypCross hθ hEmb K f.1 : UnitAddTorus (Fin d) → ℂ) q volume).toReal ≤
          2 * C_tem * C_b * ((2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ β) := by
      have hT := hTem L K f.1 hzero
      have hblock_le (j : ℕ) (hj : j ∈ Finset.Icc (L + 1) K) :
          ‖blockDiagOp d r (hypLayer d j) hθ (by norm_num : (0 : ℝ≥0∞) < 2)
            (WeightedWienerSpace.coeffMap d r hθ f.1)‖ ≤ 2 * B_mid n j := by
        have hf_mid : f.1 ∈ M_mid := (Submodule.mem_inf.mp hfM).2
        have hf_j : f.1 ∈ (if hj : j ∈ Finset.Icc (L + 1) K then
            (N_mid j hj).comap (WeightedWienerSpace.coeffMap d r hθ) else ⊤) :=
          (iInf₂_le j hj : M_mid ≤ _) hf_mid
        have h_eq : (if hj' : j ∈ Finset.Icc (L + 1) K then
              (N_mid j hj').comap (WeightedWienerSpace.coeffMap d r hθ) else ⊤) =
            (N_mid j hj).comap (WeightedWienerSpace.coeffMap d r hθ) :=
          dite_eq_left_of_eq_true (eq_true hj)
        rw [h_eq, Submodule.mem_comap] at hf_j
        have hcf_norm : ‖WeightedWienerSpace.coeffMap d r hθ f.1‖ ≤ 1 := by
          rw [WeightedWienerSpace.norm_coeffMap hθ]; exact hf1
        exact hN_bd j hj _ hf_j hcf_norm
      have hsum_le :
          (∑ j ∈ Finset.Icc (L + 1) K,
            ((2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) *
              ‖blockDiagOp d r (hypLayer d j) hθ (by norm_num : (0 : ℝ≥0∞) < 2)
                (WeightedWienerSpace.coeffMap d r hθ f.1)‖) ^ q.toReal) ^ (1 / q.toReal) ≤
            2 * (∑ j ∈ Finset.Icc (L + 1) K,
              ((2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) * B_mid n j) ^ q.toReal) ^
                (1 / q.toReal) := by
        have hterm_le (j : ℕ) (hj : j ∈ Finset.Icc (L + 1) K) :
            ((2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) *
              ‖blockDiagOp d r (hypLayer d j) hθ (by norm_num : (0 : ℝ≥0∞) < 2)
                (WeightedWienerSpace.coeffMap d r hθ f.1)‖) ^ q.toReal ≤
              (2 : ℝ) ^ q.toReal *
                ((2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) * B_mid n j) ^ q.toReal := by
          rw [← Real.mul_rpow zero_le_two (by have := (hblk j hj).1; positivity)]
          refine Real.rpow_le_rpow (by positivity) ?_ hqR_pos.le
          calc (2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) *
                ‖blockDiagOp d r (hypLayer d j) hθ (by norm_num : (0 : ℝ≥0∞) < 2)
                  (WeightedWienerSpace.coeffMap d r hθ f.1)‖
              ≤ (2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) * (2 * B_mid n j) :=
                mul_le_mul_of_nonneg_left (hblock_le j hj) (Real.rpow_nonneg zero_le_two _)
            _ = 2 * ((2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) * B_mid n j) := by ring
        calc (∑ j ∈ Finset.Icc (L + 1) K,
              ((2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) *
                ‖blockDiagOp d r (hypLayer d j) hθ (by norm_num : (0 : ℝ≥0∞) < 2)
                  (WeightedWienerSpace.coeffMap d r hθ f.1)‖) ^ q.toReal) ^ (1 / q.toReal)
            ≤ (∑ j ∈ Finset.Icc (L + 1) K, (2 : ℝ) ^ q.toReal *
                ((2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) * B_mid n j) ^ q.toReal) ^
                  (1 / q.toReal) :=
              Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
                (Finset.sum_le_sum hterm_le) (by positivity)
          _ = 2 * (∑ j ∈ Finset.Icc (L + 1) K,
                ((2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) * B_mid n j) ^ q.toReal) ^
                  (1 / q.toReal) := by
              rw [← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg zero_le_two _)
                (Finset.sum_nonneg fun j hj ↦ Real.rpow_nonneg
                  (mul_nonneg (Real.rpow_nonneg zero_le_two _) (hblk j hj).1.le) _),
                ← Real.rpow_mul zero_le_two, mul_one_div_cancel hqR_pos.ne', Real.rpow_one]
      calc (eLpNorm (trigSumHypCross hθ hEmb K f.1 : UnitAddTorus (Fin d) → ℂ) q volume).toReal
          ≤ C_tem * (2 * (∑ j ∈ Finset.Icc (L + 1) K,
              ((2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) * B_mid n j) ^ q.toReal) ^
                (1 / q.toReal)) := hT.trans (mul_le_mul_of_nonneg_left hsum_le hC_tem.le)
        _ ≤ C_tem * (2 * (C_b * ((2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ β))) := by gcongr
        _ = 2 * C_tem * C_b * ((2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ β) := by ring
    calc ‖toLp d r hθ hEmb (q := q) f.1‖
        = ‖(toLp d r hθ hEmb (q := q) f.1 -
            ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin d))) ℂ
              (trigSumHypCross hθ hEmb K f.1)) +
            ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin d))) ℂ
              (trigSumHypCross hθ hEmb K f.1)‖ := by abel_nf
      _ ≤ ‖toLp d r hθ hEmb (q := q) f.1 -
            ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin d))) ℂ
              (trigSumHypCross hθ hEmb K f.1)‖ +
          ‖ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin d))) ℂ
              (trigSumHypCross hθ hEmb K f.1)‖ := norm_add_le _ _
      _ ≤ C_t * ((2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ β) +
            2 * C_tem * C_b * ((2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ β) := by
          refine add_le_add (htail_bd f.1 hf1) ?_
          rw [Lp.norm_def,
            eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := q) (μ := volume) (𝕜 := ℂ) _)]
          exact hTem_f
  have hgn_real :
      (PaperLib.NormedSpace.quasiGelfandNumber (toLp d r hθ hEmb (q := q)) (C₀ * 2 ^ n)).toReal ≤
      C_t * ((2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ β) +
        2 * C_tem * C_b * ((2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ β) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hgn_le
  have hlog2n : Real.log ((2 ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hpow2_eq : ((2 ^ n : ℕ) : ℝ) ^ (-α) = (2 : ℝ) ^ (-α * (n : ℝ)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 n, ← Real.rpow_mul zero_le_two,
      mul_comm]
  have hn_log : (n : ℝ) ^ β = (Real.log 2) ^ (-β) * (Real.log ((2 ^ n : ℕ) : ℝ)) ^ β := by
    rw [hlog2n, Real.mul_rpow hn_pos.le hlog2_pos.le, mul_left_comm,
      ← Real.rpow_add hlog2_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  refine hgn_real.trans_eq ?_
  dsimp [C_tot]
  rw [powLog_def, ← hpow2_eq, hn_log]
  ring

theorem tail_bound_of_hypCross_asymp {d : ℕ} {r : ℝ} {θ q : ℝ≥0∞}
    (hd : 1 ≤ d) (hθ : 0 < θ) (hq2 : 2 < q) (hqtop : q ≠ ⊤) [Fact (1 ≤ q)]
    (hEmb : HasWeightedEmbedding θ 1 r)
    (hr : 1 / 2 - 1 / q.toReal + max 0 (1 - PaperLib.NormedSpace.invExponent θ) < r) :
    let α : ℝ := r - 1 + 1 / q.toReal + PaperLib.NormedSpace.invExponent θ
    let β : ℝ := ((d - 1 : ℕ) : ℝ) * (r - 1 / 2 + 1 / q.toReal)
    ∃ (K_fn : ℕ → ℕ) (C_t : ℝ) (n_t : ℕ), 0 < C_t ∧
      (∀ n : ℕ, n_t ≤ n → invLayerIndex d n + 1 ≤ K_fn n ∧ (K_fn n : ℝ) ≤ (2 : ℝ) ^ n) ∧
      ∀ n : ℕ, n_t ≤ n → ∀ f : WeightedWienerSpace d r θ, ‖f‖ ≤ 1 →
        ‖toLp d r hθ hEmb (q := q) f -
          ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin d))) ℂ
            (trigSumHypCross hθ hEmb (K_fn n) f)‖ ≤
          C_t * ((2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ β) := by
  intro α β
  have h1q : 1 ≤ q := le_trans one_le_two hq2.le
  have h2_lt_qR : 2 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqtop hq2
  have hqR_pos : 0 < q.toReal := lt_trans two_pos h2_lt_qR
  have hr_pos : 0 < r := by
    have h1 : 0 ≤ 1 / 2 - 1 / q.toReal := by
      have : 1 / q.toReal < 1 / 2 := one_div_lt_one_div_of_lt two_pos h2_lt_qR
      linarith
    have := le_max_left (0 : ℝ) (1 - PaperLib.NormedSpace.invExponent θ)
    linarith
  have hβ_nn : 0 ≤ β := mul_nonneg (Nat.cast_nonneg _)
    (by linarith [le_max_left (0 : ℝ) (1 - PaperLib.NormedSpace.invExponent θ)])
  let q' : ℝ≥0∞ := (1 - q⁻¹)⁻¹
  have hconj : q'.HolderConjugate q := by
    rw [ENNReal.holderConjugate_iff, inv_inv, tsub_add_cancel_of_le (ENNReal.inv_le_one.mpr h1q)]
  have hq'1 : 1 ≤ q' := by
    rw [← ENNReal.inv_le_one, inv_inv]
    exact tsub_le_self
  have hq'2 : q' ≤ 2 := by
    have hq_inv : q⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr hq2.le
    have hhalf : (2 : ℝ≥0∞)⁻¹ ≤ 1 - q⁻¹ := by
      have : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ :=
        ENNReal.sub_eq_of_eq_add (by norm_num) ENNReal.inv_two_add_inv_two.symm
      rw [← this]
      exact tsub_le_tsub_left hq_inv 1
    simpa [q'] using ENNReal.inv_le_inv.mpr hhalf
  have hq'0 : 0 < q' := lt_of_lt_of_le zero_lt_one hq'1
  have hq'top : q' ≠ ⊤ := (lt_of_le_of_lt hq'2 (by norm_num)).ne
  have hinv_q' : PaperLib.NormedSpace.invExponent q' = 1 - 1 / q.toReal := by
    rw [PaperLib.NormedSpace.invExponent_of_ne_top hq'top]
    have hsum_real : 1 / q'.toReal + 1 / q.toReal = 1 := by
      rw [one_div, one_div, ← ENNReal.toReal_inv, ← ENNReal.toReal_inv,
        ← ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hq'0.ne')
          (ENNReal.inv_ne_top.mpr (lt_trans two_pos hq2).ne'),
        hconj.inv_add_inv_eq_one, ENNReal.toReal_one]
    linarith
  have hEmb_q' : HasWeightedEmbedding θ q' (r - 0) := by
    rw [hasWeightedEmbedding_iff, sub_zero]
    rcases le_or_gt θ q' with hle | hgt
    · exact Or.inl ⟨hle, hr_pos.le⟩
    · refine Or.inr ⟨hgt, ?_⟩
      rw [hinv_q']
      linarith [le_max_right (0 : ℝ) (1 - PaperLib.NormedSpace.invExponent θ)]
  have hEmb_q'_em : HasWeightedEmbedding θ q' ((r + 0) - 0) := by simpa using hEmb_q'
  have hr_tail : max 0 (PaperLib.NormedSpace.invExponent q' -
    PaperLib.NormedSpace.invExponent θ) < r := by
    refine max_lt hr_pos ?_
    rw [hinv_q']
    linarith [le_max_right (0 : ℝ) (1 - PaperLib.NormedSpace.invExponent θ)]
  have htail_eq := ((asympEq_iff _ _).mp
    (eBestTrigApprox_wiener_hypCross_asymp hd hθ hq'0 le_rfl (r := r) (s := 0) hr_tail)).1
  obtain ⟨Ct, hCt, nt, hnt⟩ := (asympLe_iff _ _).mp htail_eq
  by_cases hθq' : θ ≤ q'
  · let K_fn : ℕ → ℕ := fun n ↦
      max (max (invLayerIndex d n + 1) n) (Nat.ceil ((α * (n : ℝ) - β * Real.logb 2 n) / r))
    have hα_nn : 0 ≤ α := by
      dsimp [α]
      have h1 : 1 - PaperLib.NormedSpace.invExponent θ ≤
        max 0 (1 - PaperLib.NormedSpace.invExponent θ) :=
        le_max_right _ _
      linarith [show 0 < 1 / q.toReal by positivity]
    obtain ⟨n_lin, hn_lin⟩ : ∃ n_lin : ℕ, ∀ n : ℕ, n_lin ≤ n →
        (K_fn n : ℝ) ≤ (2 : ℝ) ^ n := by
      let c_lin : ℕ := Nat.ceil (α / r) + 2
      have hlin_pow : ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → (c_lin : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ n := by
        obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp
          ((tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two).eventually_lt_const
            (by positivity : (0 : ℝ) < 1 / ((c_lin : ℝ) + 1)))
        refine ⟨max N0 2, fun n hn ↦ ?_⟩
        have hlt := hN0 n (le_trans (le_max_left _ _) hn)
        rw [pow_one, div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hlt
        nlinarith [show (0 : ℝ) ≤ n by positivity, hlt]
      obtain ⟨N0, hN0⟩ := hlin_pow
      refine ⟨max N0 2, fun n hn ↦ ?_⟩
      have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
      have hL_le : invLayerIndex d n ≤ n := by
        rw [invLayerIndex_def]
        exact Nat.floor_le_of_le (by
          have : 0 ≤ ((d - 1 : ℕ) : ℝ) * Real.logb 2 n :=
            mul_nonneg (Nat.cast_nonneg _)
              (Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ n)))
          linarith)
      have hceil_le : (Nat.ceil ((α * (n : ℝ) - β * Real.logb 2 n) / r) : ℝ) ≤
          (c_lin : ℝ) * (n : ℝ) := by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        have hlog_nn : 0 ≤ Real.logb 2 n := Real.logb_nonneg one_lt_two hn1
        have hval_le : (α * (n : ℝ) - β * Real.logb 2 n) / r ≤ (α / r) * (n : ℝ) := by
          rw [show (α / r) * (n : ℝ) = (α * (n : ℝ)) / r by ring,
            div_le_div_iff_of_pos_right hr_pos]
          nlinarith [mul_nonneg hβ_nn hlog_nn]
        have hc1 : (Nat.ceil ((α * (n : ℝ) - β * Real.logb 2 n) / r) : ℝ) ≤
            (α / r) * (n : ℝ) + 1 := by
          rcases le_or_gt ((α * (n : ℝ) - β * Real.logb 2 n) / r) 0 with hle0 | hpos0
          · rw [Nat.ceil_eq_zero.mpr hle0]; norm_num; positivity
          · exact (Nat.ceil_lt_add_one hpos0.le).le.trans (by linarith)
        refine hc1.trans ?_
        have hcr : α / r + 1 ≤ c_lin := by
          have := Nat.le_ceil (α / r)
          have : (c_lin : ℝ) = (Nat.ceil (α / r) : ℝ) + 2 := by dsimp [c_lin]; push_cast; rfl
          linarith
        nlinarith [hn1, hcr]
      have hK_le_cl : (K_fn n : ℝ) ≤ (c_lin : ℝ) * (n : ℝ) := by
        dsimp [K_fn]
        push_cast
        have hc2 : (2 : ℝ) ≤ c_lin := by
          dsimp [c_lin]; exact_mod_cast (by omega : 2 ≤ Nat.ceil (α / r) + 2)
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        refine max_le (max_le ?_ (by nlinarith)) hceil_le
        have hL1 : (invLayerIndex d n + 1 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega)
        nlinarith
      exact hK_le_cl.trans (hN0 n (le_trans (le_max_left _ _) hn))
    refine ⟨K_fn, Ct, max (max nt n_lin) 2, hCt, fun n hn ↦
        ⟨le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩, fun n hn f hf ↦ ?_⟩
    · exact hn_lin n (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
    · have hn_nt : nt ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
      have hK_nt : nt ≤ K_fn n := by
        dsimp [K_fn]
        exact le_trans hn_nt (le_trans (le_max_right _ _) (le_max_left _ _))
      refine (toLp_sub_trigSumHypCross_le hθ hq'1 hq'2 hEmb hEmb_q' (K_fn n) f).trans ?_
      refine (mul_le_of_le_one_right ENNReal.toReal_nonneg hf).trans ?_
      have hshift :=
        eBestTrigApprox_wiener_shift_eq hθ hq'0 hEmb_q'_em hEmb_q' (hypCross d (K_fn n))
      rw [← hshift]
      have hK_bd := hnt (K_fn n) hK_nt
      simp only [hθq', ↓reduceIte] at hK_bd
      refine hK_bd.trans (mul_le_mul_of_nonneg_left ?_ hCt.le)
      have hK_low : (α * (n : ℝ) - β * Real.logb 2 n) / r ≤ (K_fn n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
      have hrK : α * (n : ℝ) - β * Real.logb 2 n ≤ (K_fn n : ℝ) * r := by
        rwa [div_le_iff₀ hr_pos] at hK_low
      have hn_pos : (0 : ℝ) < n := by
        have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
        exact_mod_cast (by omega : 0 < n)
      calc (2 : ℝ) ^ (-(K_fn n : ℝ) * r)
          ≤ (2 : ℝ) ^ (-(α * (n : ℝ) - β * Real.logb 2 n)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        _ = (2 : ℝ) ^ (-α * (n : ℝ)) * (2 : ℝ) ^ (β * Real.logb 2 n) := by
            rw [← Real.rpow_add two_pos]; congr 1; ring
        _ = (2 : ℝ) ^ (-α * (n : ℝ)) * ((2 : ℝ) ^ Real.logb 2 n) ^ β := by
            rw [← Real.rpow_mul zero_le_two, mul_comm β]
        _ = (2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ β := by
            rw [Real.rpow_logb two_pos (by norm_num) hn_pos]
  · have hq'θ : q' < θ := lt_of_not_ge hθq'
    let K_fn : ℕ → ℕ := fun n ↦ n + 1
    refine ⟨K_fn, Ct * (2 : ℝ) ^ β, max nt 2, by positivity, fun n hn ↦ ?_,
        fun n hn f hf ↦ ?_⟩
    · have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
      have hL_le : invLayerIndex d n ≤ n := by
        rw [invLayerIndex_def]
        exact Nat.floor_le_of_le (by
          have : 0 ≤ ((d - 1 : ℕ) : ℝ) * Real.logb 2 n :=
            mul_nonneg (Nat.cast_nonneg _)
              (Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ n)))
          linarith)
      refine ⟨by dsimp [K_fn]; omega, ?_⟩
      exact_mod_cast (Nat.lt_two_pow_self : n < 2 ^ n)
    · have hn_nt : nt ≤ n := le_trans (le_max_left _ _) hn
      have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
      refine (toLp_sub_trigSumHypCross_le hθ hq'1 hq'2 hEmb hEmb_q' (K_fn n) f).trans ?_
      refine (mul_le_of_le_one_right ENNReal.toReal_nonneg hf).trans ?_
      have hshift :=
        eBestTrigApprox_wiener_shift_eq hθ hq'0 hEmb_q'_em hEmb_q' (hypCross d (K_fn n))
      rw [← hshift]
      have hK_bd := hnt (K_fn n) (by dsimp [K_fn]; omega)
      simp only [hθq', ↓reduceIte, hinv_q'] at hK_bd
      have hexp_eq : r - (1 - 1 / q.toReal) + PaperLib.NormedSpace.invExponent θ = α := by
        dsimp [α]; ring
      rw [hexp_eq] at hK_bd
      refine hK_bd.trans ?_
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hK_pos : (0 : ℝ) < (K_fn n : ℝ) := by positivity
      have hK1 : (1 : ℝ) ≤ (K_fn n : ℝ) := by exact_mod_cast (by dsimp [K_fn]; omega : 1 ≤ K_fn n)
      have hα_pos : 0 < α := by
        dsimp [α]
        linarith [le_max_right (0 : ℝ) (1 - PaperLib.NormedSpace.invExponent θ)]
      have hpow2 : (2 : ℝ) ^ (-α * (K_fn n : ℝ)) ≤ (2 : ℝ) ^ (-α * (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by
          have : (n : ℝ) ≤ (K_fn n : ℝ) := by exact_mod_cast (by dsimp [K_fn]; omega : n ≤ K_fn n)
          nlinarith)
      have hexp_le : ((d - 1 : ℕ) : ℝ) * (1 - 1 / q.toReal - PaperLib.NormedSpace.invExponent θ) ≤
        β := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have h1 : 1 - PaperLib.NormedSpace.invExponent θ ≤
          max 0 (1 - PaperLib.NormedSpace.invExponent θ) :=
          le_max_right _ _
        have h2 : 0 < 1 / q.toReal := by positivity
        linarith
      have hK_le_2n : (K_fn n : ℝ) ≤ 2 * (n : ℝ) := by
        have hKeq : (K_fn n : ℝ) = (n : ℝ) + 1 := by dsimp [K_fn]; push_cast; rfl
        have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        linarith
      have hpowK : (K_fn n : ℝ) ^ (((d - 1 : ℕ) : ℝ) *
          (1 - 1 / q.toReal - PaperLib.NormedSpace.invExponent θ)) ≤ (2 : ℝ) ^ β * (n : ℝ) ^ β := by
        calc (K_fn n : ℝ) ^ (((d - 1 : ℕ) : ℝ) *
              (1 - 1 / q.toReal - PaperLib.NormedSpace.invExponent θ))
            ≤ (K_fn n : ℝ) ^ β := Real.rpow_le_rpow_of_exponent_le hK1 hexp_le
          _ ≤ (2 * (n : ℝ)) ^ β := Real.rpow_le_rpow hK_pos.le hK_le_2n hβ_nn
          _ = (2 : ℝ) ^ β * (n : ℝ) ^ β := Real.mul_rpow zero_le_two hn_pos.le
      calc Ct * ((2 : ℝ) ^ (-(K_fn n : ℝ) * α) * (K_fn n : ℝ) ^ ((1 - 1 / q.toReal -
              PaperLib.NormedSpace.invExponent θ) * ((d - 1 : ℕ) : ℝ)))
          = Ct * ((2 : ℝ) ^ (-α * (K_fn n : ℝ)) * (K_fn n : ℝ) ^ (((d - 1 : ℕ) : ℝ) *
              (1 - 1 / q.toReal - PaperLib.NormedSpace.invExponent θ))) := by ring_nf
        _ ≤ Ct * ((2 : ℝ) ^ (-α * (n : ℝ)) * ((2 : ℝ) ^ β * (n : ℝ) ^ β)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hpow2 hpowK (by positivity) (by positivity)) hCt.le
        _ = Ct * (2 : ℝ) ^ β * ((2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ β) := by ring

private theorem lq_gt_two_block_bound {d : ℕ} {r : ℝ} {θ : ℝ≥0∞}
    (hθ : 0 < θ) (hθtop : θ ≠ ⊤) (hr_nn : 0 ≤ r)
    {Cu _c₁ c₂ C_log δ₂ κ r_rem : ℝ}
    (hδ₂_eq : 1 / θ.toReal - 1 / 2 = δ₂) (hδ₂ : 0 < δ₂) (hr_rem_eq : r_rem = r - (κ - 1) * δ₂)
    (hCu_bound : ∀ j : ℕ, 1 ≤ j →
      (layerCard d j : ℝ) ≤ Cu * (2 : ℝ) ^ j * (j : ℝ) ^ ((d - 1 : ℕ) : ℝ))
    (hfpru : ∀ N m : ℕ, 1 ≤ m → m < N →
      have c := PaperLib.NormedSpace.quasiGelfandNumber
        (PaperLib.NormedSpace.lpFiniteId ℂ N (ENNReal.ofReal θ.toReal) (ENNReal.ofReal 2)) m
      have rhs :=
        (min 1 (Real.log (Real.exp 1 * (N : ℝ) / (m : ℝ)) / (m : ℝ))) ^ (1 / θ.toReal - 1 / 2)
      ENNReal.ofReal (_c₁ * rhs) ≤ c ∧ c ≤ ENNReal.ofReal (c₂ * rhs))
    (hc₂ : 0 < c₂) (hCu : 0 < Cu) (hC_log : 0 < C_log)
    (h_log_bd : ∀ x : ℝ, 1 ≤ x → Real.log (Real.exp 1 * Cu) + κ * Real.log 2 * x ≤ C_log * x)
    {L j : ℕ} (hL1 : 1 ≤ L) (hj_lo : L + 1 ≤ j) :
    let m := ⌈(2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (((L : ℝ) - (j : ℝ)) * κ) *
      (j : ℝ) ^ ((d - 1 : ℕ) : ℝ)⌉₊
    let B := ((2 : ℝ) ^ (r * (d : ℝ)) * c₂ * C_log ^ δ₂) *
      (2 : ℝ) ^ (-((L : ℝ) * κ * δ₂)) *
      (((j - L : ℕ) : ℝ) ^ δ₂ * (2 : ℝ) ^ (-r_rem * (j : ℝ)) *
        (j : ℝ) ^ (-(δ₂ * ((d - 1 : ℕ) : ℝ))))
    PaperLib.NormedSpace.quasiGelfandNumber
        (blockDiagOp d r (hypLayer d j) hθ (by norm_num : (0 : ℝ≥0∞) < 2)) m ≤
      ENNReal.ofReal B := by
  intro m B
  have h2_pos : (0 : ℝ≥0∞) < 2 := by norm_num
  have hj1 : 1 ≤ j := le_trans (by omega : 1 ≤ L + 1) hj_lo
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
  have hjL_pos : (0 : ℝ) < ((j - L : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j - L)
  set N := layerCard d j
  have hN_le : (N : ℝ) ≤ Cu * (2 : ℝ) ^ j * (j : ℝ) ^ ((d - 1 : ℕ) : ℝ) := hCu_bound j hj1
  have hm_arg_pos : 0 < (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (((L : ℝ) - (j : ℝ)) * κ) *
      (j : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by positivity
  have hm_ge : (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (((L : ℝ) - (j : ℝ)) * κ) *
      (j : ℝ) ^ ((d - 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hm1 : 1 ≤ m := Nat.ceil_pos.mpr hm_arg_pos
  by_cases hmN : m < N
  · have hb : ∀ k ∈ hypLayer d j,
        omegaWeight k ^ (-r) ≤ (2 : ℝ) ^ (r * (d : ℝ)) * (2 : ℝ) ^ (-r * (j : ℝ)) := by
      intro k hk
      obtain ⟨hlow, _⟩ := omegaWeight_mem_hypLayer_bounds hk
      have h1 : omegaWeight k ^ (-r) ≤ ((2 : ℝ) ^ ((j : ℝ) - (d : ℝ))) ^ (-r) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos zero_lt_two _)
          hlow (neg_nonpos.mpr hr_nn)
      calc omegaWeight k ^ (-r)
          ≤ ((2 : ℝ) ^ ((j : ℝ) - (d : ℝ))) ^ (-r) := h1
        _ = (2 : ℝ) ^ (((j : ℝ) - (d : ℝ)) * (-r)) := by rw [← Real.rpow_mul zero_le_two]
        _ = (2 : ℝ) ^ (r * (d : ℝ) + -r * (j : ℝ)) := by congr 1; ring
        _ = (2 : ℝ) ^ (r * (d : ℝ)) * (2 : ℝ) ^ (-r * (j : ℝ)) := Real.rpow_add two_pos _ _
    have hblk := quasiGelfandNumber_blockDiagOp_le (hypLayer d j) hθ h2_pos
      (by positivity : 0 ≤ (2 : ℝ) ^ (r * (d : ℝ)) * (2 : ℝ) ^ (-r * (j : ℝ))) hb m
    rw [card_hypLayer] at hblk
    have hlog_pos : 0 < Real.log (Real.exp 1 * (N : ℝ) / (m : ℝ)) := by
      have h1 : (1 : ℝ) < Real.exp 1 * (N : ℝ) / (m : ℝ) := by
        rw [lt_div_iff₀ (by exact_mod_cast hm1 : (0 : ℝ) < m)]
        have hNm : (m : ℝ) < (N : ℝ) := by exact_mod_cast hmN
        nlinarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      exact Real.log_pos h1
    have hfp := (hfpru N m hm1 hmN).2
    have h2_eq : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    have h_theta_eq : ENNReal.ofReal θ.toReal = θ := ENNReal.ofReal_toReal hθtop
    rw [h_theta_eq, h2_eq] at hfp
    have hfp' :
        PaperLib.NormedSpace.quasiGelfandNumber (PaperLib.NormedSpace.lpFiniteId ℂ N θ 2) m ≤
        ENNReal.ofReal (c₂ * (Real.log (Real.exp 1 * (N : ℝ) / (m : ℝ)) / (m : ℝ)) ^
          (1 / θ.toReal - 1 / 2)) :=
      hfp.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (le_min zero_le_one (div_nonneg hlog_pos.le (Nat.cast_nonneg m)))
          (min_le_right 1 _) (hδ₂_eq.symm ▸ hδ₂.le)) hc₂.le))
    have hprod_le := mul_le_mul' (le_refl (ENNReal.ofReal ((2 : ℝ) ^ (r * (d : ℝ)) *
        (2 : ℝ) ^ (-r * (j : ℝ))))) hfp'
    rw [← ENNReal.ofReal_mul (by positivity)] at hprod_le
    refine (hblk.trans hprod_le).trans (ENNReal.ofReal_le_ofReal ?_)
    have hm_ge' : (2 : ℝ) ^ (-((j - L : ℕ) : ℝ) * κ) *
        ((2 : ℝ) ^ (j : ℝ) * (j : ℝ) ^ ((d - 1 : ℕ) : ℝ)) ≤ (m : ℝ) := by
      refine hm_ge.trans' (le_of_eq ?_)
      have hsub : ((j - L : ℕ) : ℝ) = (j : ℝ) - (L : ℝ) := by
        rw [Nat.cast_sub (by omega : L ≤ j)]
      rw [hsub]
      have heq_p : (2 : ℝ) ^ (-((j : ℝ) - (L : ℝ)) * κ) * (2 : ℝ) ^ (j : ℝ) =
          (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (((L : ℝ) - (j : ℝ)) * κ) := by
        rw [mul_comm]; congr 2; ring
      rw [← mul_assoc, heq_p]
    have hlog_bound : Real.log (Real.exp 1 * (N : ℝ) / (m : ℝ)) ≤
        C_log * ((j - L : ℕ) : ℝ) := by
      have hratio : Real.exp 1 * (N : ℝ) / (m : ℝ) ≤
          Real.exp 1 * Cu * (2 : ℝ) ^ (((j - L : ℕ) : ℝ) * κ) := by
        rw [div_le_iff₀ (by exact_mod_cast hm1 : (0 : ℝ) < m)]
        have h2j : (2 : ℝ) ^ (j : ℝ) = (2 : ℝ) ^ j := Real.rpow_natCast 2 j
        have h1 : (2 : ℝ) ^ (((j - L : ℕ) : ℝ) * κ) *
            (2 : ℝ) ^ (-((j - L : ℕ) : ℝ) * κ) = 1 := by
          rw [← Real.rpow_add two_pos, neg_mul, add_neg_cancel, Real.rpow_zero]
        calc Real.exp 1 * (N : ℝ)
            ≤ Real.exp 1 * (Cu * (2 : ℝ) ^ j * (j : ℝ) ^ ((d - 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hN_le (Real.exp_pos 1).le
          _ = Real.exp 1 * Cu * ((2 : ℝ) ^ (((j - L : ℕ) : ℝ) * κ) *
                (2 : ℝ) ^ (-((j - L : ℕ) : ℝ) * κ)) *
                ((2 : ℝ) ^ j * (j : ℝ) ^ ((d - 1 : ℕ) : ℝ)) := by
              rw [h1, mul_one]; ring
          _ = Real.exp 1 * Cu * (2 : ℝ) ^ (((j - L : ℕ) : ℝ) * κ) *
                ((2 : ℝ) ^ (-((j - L : ℕ) : ℝ) * κ) *
                  ((2 : ℝ) ^ j * (j : ℝ) ^ ((d - 1 : ℕ) : ℝ))) := by ring
          _ = Real.exp 1 * Cu * (2 : ℝ) ^ (((j - L : ℕ) : ℝ) * κ) *
                ((2 : ℝ) ^ (-((j - L : ℕ) : ℝ) * κ) *
                  ((2 : ℝ) ^ (j : ℝ) * (j : ℝ) ^ ((d - 1 : ℕ) : ℝ))) := by rw [← h2j]
          _ ≤ Real.exp 1 * Cu * (2 : ℝ) ^ (((j - L : ℕ) : ℝ) * κ) * (m : ℝ) :=
              mul_le_mul_of_nonneg_left hm_ge' (by positivity)
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      calc Real.log (Real.exp 1 * (N : ℝ) / (m : ℝ))
          ≤ Real.log (Real.exp 1 * Cu * (2 : ℝ) ^ (((j - L : ℕ) : ℝ) * κ)) :=
            Real.log_le_log (by positivity) hratio
        _ = Real.log (Real.exp 1 * Cu) + κ * Real.log 2 * ((j - L : ℕ) : ℝ) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow two_pos]; ring
        _ ≤ C_log * ((j - L : ℕ) : ℝ) :=
            h_log_bd ((j - L : ℕ) : ℝ) (by exact_mod_cast (by omega : 1 ≤ j - L))
    have hquot_le : Real.log (Real.exp 1 * (N : ℝ) / (m : ℝ)) / (m : ℝ) ≤
        C_log * ((j - L : ℕ) : ℝ) * (2 : ℝ) ^ (-((L : ℝ) * κ)) *
          (2 : ℝ) ^ ((j : ℝ) * (κ - 1)) * (j : ℝ) ^ (-((d - 1 : ℕ) : ℝ)) := by
      have hm_inv : ((m : ℝ))⁻¹ ≤
          (2 : ℝ) ^ (-((L : ℝ) * κ)) * (2 : ℝ) ^ ((j : ℝ) * (κ - 1)) *
            (j : ℝ) ^ (-((d - 1 : ℕ) : ℝ)) := by
        rw [← one_div, div_le_iff₀ (by exact_mod_cast hm1 : (0 : ℝ) < m)]
        have hprod1 : (2 : ℝ) ^ (-((L : ℝ) * κ)) * (2 : ℝ) ^ ((j : ℝ) * (κ - 1)) *
            ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (((L : ℝ) - (j : ℝ)) * κ)) = 1 := by
          rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          have hexp : -((L : ℝ) * κ) + (j : ℝ) * (κ - 1) +
              ((j : ℝ) + ((L : ℝ) - (j : ℝ)) * κ) = 0 := by ring
          rw [hexp, Real.rpow_zero]
        have hprod2 : (j : ℝ) ^ (-((d - 1 : ℕ) : ℝ)) * (j : ℝ) ^ ((d - 1 : ℕ) : ℝ) = 1 := by
          rw [← Real.rpow_add hj_pos, neg_add_cancel, Real.rpow_zero]
        calc (1 : ℝ)
            = 1 * 1 := (mul_one 1).symm
          _ = ((2 : ℝ) ^ (-((L : ℝ) * κ)) * (2 : ℝ) ^ ((j : ℝ) * (κ - 1)) *
                ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (((L : ℝ) - (j : ℝ)) * κ))) *
                ((j : ℝ) ^ (-((d - 1 : ℕ) : ℝ)) * (j : ℝ) ^ ((d - 1 : ℕ) : ℝ)) := by
              rw [hprod1, hprod2]
          _ = ((2 : ℝ) ^ (-((L : ℝ) * κ)) * (2 : ℝ) ^ ((j : ℝ) * (κ - 1)) *
                (j : ℝ) ^ (-((d - 1 : ℕ) : ℝ))) *
                ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (((L : ℝ) - (j : ℝ)) * κ) *
                  (j : ℝ) ^ ((d - 1 : ℕ) : ℝ)) := by ring
          _ ≤ ((2 : ℝ) ^ (-((L : ℝ) * κ)) * (2 : ℝ) ^ ((j : ℝ) * (κ - 1)) *
                (j : ℝ) ^ (-((d - 1 : ℕ) : ℝ))) * (m : ℝ) :=
              mul_le_mul_of_nonneg_left hm_ge (by positivity)
      calc Real.log (Real.exp 1 * (N : ℝ) / (m : ℝ)) / (m : ℝ)
          = Real.log (Real.exp 1 * (N : ℝ) / (m : ℝ)) * ((m : ℝ))⁻¹ := div_eq_mul_inv _ _
        _ ≤ (C_log * ((j - L : ℕ) : ℝ)) * ((2 : ℝ) ^ (-((L : ℝ) * κ)) *
              (2 : ℝ) ^ ((j : ℝ) * (κ - 1)) * (j : ℝ) ^ (-((d - 1 : ℕ) : ℝ))) :=
            mul_le_mul hlog_bound hm_inv (by positivity) (by positivity)
        _ = _ := by ring
    rw [hδ₂_eq]
    have hrpow := Real.rpow_le_rpow (by positivity) hquot_le hδ₂.le
    have h_comb_j : (2 : ℝ) ^ (-r * (j : ℝ)) * (2 : ℝ) ^ ((j : ℝ) * (κ - 1) * δ₂) =
        (2 : ℝ) ^ (-r_rem * (j : ℝ)) := by
      rw [← Real.rpow_add two_pos]
      congr 1; rw [hr_rem_eq]; ring
    have he1 : -((L : ℝ) * κ) * δ₂ = -((L : ℝ) * κ * δ₂) := by ring
    have he2 : -((d - 1 : ℕ) : ℝ) * δ₂ = -(δ₂ * ((d - 1 : ℕ) : ℝ)) := by ring
    have h_rhs_eq :
        (C_log * ((j - L : ℕ) : ℝ) * (2 : ℝ) ^ (-((L : ℝ) * κ)) *
          (2 : ℝ) ^ ((j : ℝ) * (κ - 1)) * (j : ℝ) ^ (-((d - 1 : ℕ) : ℝ))) ^ δ₂ =
        C_log ^ δ₂ * ((j - L : ℕ) : ℝ) ^ δ₂ * (2 : ℝ) ^ (-((L : ℝ) * κ * δ₂)) *
          (2 : ℝ) ^ ((j : ℝ) * (κ - 1) * δ₂) * (j : ℝ) ^ (-(δ₂ * ((d - 1 : ℕ) : ℝ))) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_mul hj_pos.le, he1, he2]
    rw [h_rhs_eq] at hrpow
    calc (2 : ℝ) ^ (r * (d : ℝ)) * (2 : ℝ) ^ (-r * (j : ℝ)) *
          (c₂ * (Real.log (Real.exp 1 * (N : ℝ) / (m : ℝ)) / (m : ℝ)) ^ δ₂)
        ≤ (2 : ℝ) ^ (r * (d : ℝ)) * (2 : ℝ) ^ (-r * (j : ℝ)) *
            (c₂ * (C_log ^ δ₂ * ((j - L : ℕ) : ℝ) ^ δ₂ * (2 : ℝ) ^ (-((L : ℝ) * κ * δ₂)) *
              (2 : ℝ) ^ ((j : ℝ) * (κ - 1) * δ₂) *
              (j : ℝ) ^ (-(δ₂ * ((d - 1 : ℕ) : ℝ))))) := by gcongr
      _ = ((2 : ℝ) ^ (r * (d : ℝ)) * c₂ * C_log ^ δ₂) * (2 : ℝ) ^ (-((L : ℝ) * κ * δ₂)) *
            (((j - L : ℕ) : ℝ) ^ δ₂ *
              ((2 : ℝ) ^ (-r * (j : ℝ)) * (2 : ℝ) ^ ((j : ℝ) * (κ - 1) * δ₂)) *
              (j : ℝ) ^ (-(δ₂ * ((d - 1 : ℕ) : ℝ)))) := by ring
      _ = B := by rw [h_comb_j]
  · have hNm : N ≤ m := le_of_not_gt hmN
    have hzero : PaperLib.NormedSpace.quasiGelfandNumber
        (blockDiagOp d r (hypLayer d j) hθ h2_pos) m = 0 := by
      have := PaperLib.NormedSpace.antitone_quasiGelfandNumber
        (blockDiagOp d r (hypLayer d j) hθ h2_pos) hNm
      rw [blockDiagOp_hypLayer_quasiGelfandNumber_zero hθ h2_pos j] at this
      exact le_antisymm this bot_le
    rw [hzero]
    exact bot_le

theorem lq_gt_two_upper_le_one {d : ℕ} (hd : 1 ≤ d) {r : ℝ} {θ q : ℝ≥0∞}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hq2 : 2 < q) (hqtop : q ≠ ⊤) [Fact (1 ≤ q)]
    (hEmb : HasWeightedEmbedding θ 1 r)
    (hr : 1 / 2 - 1 / q.toReal + max 0 (1 - PaperLib.NormedSpace.invExponent θ) < r) :
    let α : ℝ := r - 1 + 1 / q.toReal + PaperLib.NormedSpace.invExponent θ
    let β : ℝ := ((d - 1 : ℕ) : ℝ) * (r - 1 / 2 + 1 / q.toReal)
    AsympLe
      (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber (toLp d r hθ hEmb (q := q)) m).toReal)
      (powLog α β) := by
  intro α β
  have h2_lt_qR : 2 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqtop hq2
  have hqR_pos : 0 < q.toReal := lt_trans two_pos h2_lt_qR
  have hθtop : θ ≠ ⊤ := (lt_of_le_of_lt hθ1 (by norm_num)).ne
  have hθt : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθtop
  have hθ1_real : θ.toReal ≤ 1 := by simpa using ENNReal.toReal_mono (by norm_num) hθ1
  have h2_pos : (0 : ℝ≥0∞) < 2 := by norm_num
  have hinv_θ : PaperLib.NormedSpace.invExponent θ = 1 / θ.toReal :=
    PaperLib.NormedSpace.invExponent_of_ne_top hθtop
  set δ₂ : ℝ := 1 / θ.toReal - 1 / 2
  have hδ₂ : 0 < δ₂ := by
    have : 1 ≤ 1 / θ.toReal := one_le_one_div hθt hθ1_real
    dsimp [δ₂]; linarith
  have hr_plus : 0 < r - 1 / 2 + 1 / q.toReal := by
    have hmax0 : (0 : ℝ) ≤ max 0 (1 - PaperLib.NormedSpace.invExponent θ) := le_max_left _ _
    linarith
  have hα_eq : α = r - 1 / 2 + 1 / q.toReal + δ₂ := by
    dsimp [α, δ₂]; rw [hinv_θ]; ring
  set κ : ℝ := 1 + (r - 1 / 2 + 1 / q.toReal) / (2 * δ₂)
  have hκ1 : 1 < κ := lt_add_of_pos_right _ (div_pos hr_plus (by positivity))
  set r_rem : ℝ := r - (κ - 1) * δ₂
  have hr_rem_sub : r_rem - 1 / 2 + 1 / q.toReal = (r - 1 / 2 + 1 / q.toReal) / 2 := by
    dsimp [r_rem, κ]; field_simp [hδ₂.ne']; ring
  have hr_rem_pos : 0 < r_rem - 1 / 2 + 1 / q.toReal := by linarith
  have hκδ : κ * δ₂ = δ₂ + (r - 1 / 2 + 1 / q.toReal) / 2 := by
    dsimp only [κ]; field_simp [hδ₂.ne']
  have hr_nn : 0 ≤ r := by
    have : 0 ≤ 1 / 2 - 1 / q.toReal := by
      linarith [one_div_lt_one_div_of_lt two_pos h2_lt_qR]
    linarith [le_max_left (0 : ℝ) (1 - PaperLib.NormedSpace.invExponent θ)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨K_fn, C_t, n_t, hCt, hK_props, htail⟩ :=
    tail_bound_of_hypCross_asymp hd hθ hq2 hqtop hEmb hr
  obtain ⟨cL, hcL, nL, hLcard⟩ :=
    (asympLe_iff _ _).mp ((asympEq_iff _ _).mp (invLayerIndex_asymp d hd).1).1
  obtain ⟨Cu, hCu, hCu_bound⟩ := layerCard_upper_bound hd
  obtain ⟨Cl, hCl, nl, hnl_card⟩ := two_rpow_invLayerIndex_mul_rpow d hd
  obtain ⟨_c₁, c₂, _hc₁, hc₂, hfpru⟩ := fpru_lpFiniteId_bounds hθt hθ1_real
    (lt_of_le_of_lt hθ1_real (by norm_num : (1 : ℝ) < 2)) le_rfl
  obtain ⟨C_inv, hC_inv, n_inv, hn_inv⟩ := (asympLe_iff _ _).mp
    ((asympEq_iff _ _).mp (rpow_invLayerIndex_asymp d hd (r - 1 / 2 + 1 / q.toReal + δ₂))).1
  obtain ⟨C_inv_log, hC_inv_log, n_inv_log, hn_inv_log⟩ := (asympLe_iff _ _).mp
    ((asympEq_iff _ _).mp (invLayerIndex_rpow_asymp d hd (-δ₂ * ((d - 1 : ℕ) : ℝ)))).1
  let ρ_dim : ℝ := (2 : ℝ) ^ (1 - κ)
  have hρ_dim0 : 0 < ρ_dim := Real.rpow_pos_of_pos two_pos _
  have hρ_dim1 : ρ_dim < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let S_dim_inf : ℝ := ∑' u : ℕ, ρ_dim ^ u * ((u + 1 : ℕ) : ℝ) ^ ((d - 1 : ℕ) : ℝ)
  let C_dim_c : ℝ := ρ_dim * (2 : ℝ) ^ ((d - 1 : ℕ) : ℝ) * max S_dim_inf 1
  have hC_dim_pos : 0 < C_dim_c := by positivity
  obtain ⟨C₀, hC₀_ge, hC₀_val⟩ : ∃ C₀ : ℕ, 1 ≤ C₀ ∧
      2 * cL + 1 + C_dim_c * Cl ≤ (C₀ : ℝ) := by
    refine ⟨Nat.ceil (max 1 (2 * cL + 1 + C_dim_c * Cl)), Nat.ceil_pos.mpr (by positivity),
      (le_max_right _ _).trans (Nat.le_ceil _)⟩
  obtain ⟨C_log, hC_log, h_log_bd⟩ : ∃ C_log : ℝ, 0 < C_log ∧
      ∀ x : ℝ, 1 ≤ x → Real.log (Real.exp 1 * Cu) + κ * Real.log 2 * x ≤ C_log * x :=
    ⟨max 0 (Real.log (Real.exp 1 * Cu)) + κ * Real.log 2 + 1, by positivity, fun x hx ↦ by
      have h1 : Real.log (Real.exp 1 * Cu) ≤ max 0 (Real.log (Real.exp 1 * Cu)) * x :=
        (le_max_right _ _).trans (le_mul_of_one_le_right (le_max_left _ _) hx)
      nlinarith⟩
  let ρ_g : ℝ := (2 : ℝ) ^ (-((r - 1 / 2 + 1 / q.toReal) / 2) * q.toReal)
  have hρ_g0 : 0 < ρ_g := Real.rpow_pos_of_pos two_pos _
  have hρ_g1 : ρ_g < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by nlinarith)
  let S_g_inf : ℝ := ∑' u : ℕ, ρ_g ^ u * ((u + 1 : ℕ) : ℝ) ^ (δ₂ * q.toReal)
  let S_g : ℝ := ρ_g * max S_g_inf 1
  have hS_g_pos : 0 < S_g := by positivity
  let K_c : ℝ := (2 : ℝ) ^ (r * (d : ℝ)) * c₂ * C_log ^ δ₂
  let C_b' : ℝ := K_c * S_g ^ (1 / q.toReal)
  let C_b : ℝ := C_b' * C_inv * C_inv_log
  have hCb : 0 < C_b := by positivity
  let m_mid : ℕ → ℕ → ℕ := fun n j ↦
    ⌈(2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (((invLayerIndex d n : ℝ) - (j : ℝ)) * κ) *
      (j : ℝ) ^ ((d - 1 : ℕ) : ℝ)⌉₊
  let B_mid : ℕ → ℕ → ℝ := fun n j ↦
    K_c * (2 : ℝ) ^ (-((invLayerIndex d n : ℝ) * κ * δ₂)) *
      (((j - invLayerIndex d n : ℕ) : ℝ) ^ δ₂ * (2 : ℝ) ^ (-r_rem * (j : ℝ)) *
        (j : ℝ) ^ (-(δ₂ * ((d - 1 : ℕ) : ℝ))))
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
      have h_sum2 : ∑ j ∈ Finset.Icc (L + 1) K, (m_mid n j : ℝ) ≤
          (1 + C_dim_c * Cl) * (2 : ℝ) ^ n := by
        have hm_le (j : ℕ) (hj : j ∈ Finset.Icc (L + 1) K) :
            (m_mid n j : ℝ) ≤ 1 + (2 : ℝ) ^ ((L : ℝ) * κ) *
              (ρ_dim ^ (j : ℝ) * (j : ℝ) ^ ((d - 1 : ℕ) : ℝ)) := by
          have hjpos : 0 < j := by have := (Finset.mem_Icc.mp hj).1; omega
          have harg_nn : 0 ≤ (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (((L : ℝ) - (j : ℝ)) * κ) *
              (j : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by positivity
          have hceil := (Nat.ceil_lt_add_one harg_nn).le
          have hpow_eq : (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (((L : ℝ) - (j : ℝ)) * κ) =
              (2 : ℝ) ^ ((L : ℝ) * κ) * ρ_dim ^ (j : ℝ) := by
            dsimp [ρ_dim]
            rw [← Real.rpow_add two_pos, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
            congr 1; ring
          refine hceil.trans_eq ?_
          rw [hpow_eq]; ring
        have hgeom_dim :=
          sum_geom_mul_rpow_Icc hρ_dim0 hρ_dim1 le_rfl (Nat.cast_nonneg (d - 1)) L K hL1
        have h2L_eq : (2 : ℝ) ^ ((L : ℝ) * κ) *
            (ρ_dim ^ (L : ℝ) * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ)) =
            (2 : ℝ) ^ (L : ℝ) * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by
          dsimp [ρ_dim]
          rw [← Real.rpow_mul zero_le_two, ← mul_assoc, ← Real.rpow_add two_pos]
          congr 2; ring
        have hnl' : (2 : ℝ) ^ L * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) ≤ Cl * (2 : ℝ) ^ n := hnl_card n hnl
        calc ∑ j ∈ Finset.Icc (L + 1) K, (m_mid n j : ℝ)
            ≤ ∑ j ∈ Finset.Icc (L + 1) K, (1 + (2 : ℝ) ^ ((L : ℝ) * κ) *
                (ρ_dim ^ (j : ℝ) * (j : ℝ) ^ ((d - 1 : ℕ) : ℝ))) := Finset.sum_le_sum hm_le
          _ = ((Finset.Icc (L + 1) K).card : ℝ) +
                (2 : ℝ) ^ ((L : ℝ) * κ) *
                  ∑ j ∈ Finset.Icc (L + 1) K, ρ_dim ^ (j : ℝ) * (j : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
                  ← Finset.mul_sum]
          _ ≤ (K : ℝ) + (2 : ℝ) ^ ((L : ℝ) * κ) *
                (C_dim_c * (ρ_dim ^ (L : ℝ) * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ))) := by
                have hcard : ((Finset.Icc (L + 1) K).card : ℝ) ≤ K := by
                  have hsub : (Finset.Icc (L + 1) K).card ≤ K := by
                    rw [Nat.card_Icc]; omega
                  exact_mod_cast hsub
                gcongr
                have hgeom_dim' : ∑ j ∈ Finset.Icc (L + 1) K,
                    ρ_dim ^ (j : ℝ) * (j : ℝ) ^ ((d - 1 : ℕ) : ℝ) ≤
                    C_dim_c * (ρ_dim ^ (L : ℝ) * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ)) := by
                  simpa [C_dim_c, S_dim_inf, mul_assoc] using hgeom_dim
                exact hgeom_dim'
          _ = (K : ℝ) + C_dim_c * ((2 : ℝ) ^ (L : ℝ) * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ)) := by
                rw [← mul_assoc, mul_comm ((2 : ℝ) ^ ((L : ℝ) * κ)) C_dim_c, mul_assoc, h2L_eq]
          _ ≤ (2 : ℝ) ^ n + C_dim_c * (Cl * (2 : ℝ) ^ n) := by
                have h2Ln : (2 : ℝ) ^ (L : ℝ) = (2 : ℝ) ^ L := Real.rpow_natCast 2 L
                rw [h2Ln]
                exact add_le_add hK2n (mul_le_mul_of_nonneg_left hnl' hC_dim_pos.le)
          _ = (1 + C_dim_c * Cl) * (2 : ℝ) ^ n := by ring
      have htot_real : ((∑ j ∈ Finset.range (L + 1), layerCard d j +
          ∑ j ∈ Finset.Icc (L + 1) K, m_mid n j : ℕ) : ℝ) ≤ ((C₀ * 2 ^ n : ℕ) : ℝ) := by
        push_cast
        calc ∑ j ∈ Finset.range (L + 1), (layerCard d j : ℝ) +
              ∑ j ∈ Finset.Icc (L + 1) K, (m_mid n j : ℝ)
            ≤ 2 * cL * (2 : ℝ) ^ n + (1 + C_dim_c * Cl) * (2 : ℝ) ^ n := add_le_add h_sum1 h_sum2
          _ = (2 * cL + 1 + C_dim_c * Cl) * (2 : ℝ) ^ n := by ring
          _ ≤ (C₀ : ℝ) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hC₀_val (by positivity)
      exact_mod_cast htot_real
    · intro j hj
      have hj_lo : L + 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
      have hjL_pos : (0 : ℝ) < ((j - L : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j - L)
      refine ⟨by dsimp only [B_mid]; positivity, ?_⟩
      exact lq_gt_two_block_bound hθ hθtop hr_nn (show 1 / θ.toReal - 1 / 2 = δ₂ from rfl)
        hδ₂ rfl hCu_bound hfpru hc₂ hCu hC_log h_log_bd hL1 hj_lo
    · have hsum_term (j : ℕ) (hj : j ∈ Finset.Icc (L + 1) K) :
          ((2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) * B_mid n j) ^ q.toReal =
          (K_c * (2 : ℝ) ^ (-((L : ℝ) * κ * δ₂))) ^ q.toReal *
            (((j - L : ℕ) : ℝ) ^ (δ₂ * q.toReal) * ρ_g ^ (j : ℝ) *
              (j : ℝ) ^ (-(δ₂ * ((d - 1 : ℕ) : ℝ) * q.toReal))) := by
        have hjpos : (0 : ℝ) < j := by
          have := (Finset.mem_Icc.mp hj).1; exact_mod_cast (by omega : 0 < j)
        have hjL_nn : (0 : ℝ) ≤ ((j - L : ℕ) : ℝ) := Nat.cast_nonneg _
        have hcomb : (2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) * (2 : ℝ) ^ (-r_rem * (j : ℝ)) =
            (2 : ℝ) ^ (-((r - 1 / 2 + 1 / q.toReal) / 2) * (j : ℝ)) := by
          rw [← Real.rpow_add two_pos]
          congr 1
          calc (j : ℝ) * (1 / 2 - 1 / q.toReal) + -r_rem * (j : ℝ)
              = -(r_rem - 1 / 2 + 1 / q.toReal) * (j : ℝ) := by ring
            _ = -((r - 1 / 2 + 1 / q.toReal) / 2) * (j : ℝ) := by rw [hr_rem_sub]
        have hρj : ρ_g ^ (j : ℝ) =
            ((2 : ℝ) ^ (-((r - 1 / 2 + 1 / q.toReal) / 2) * (j : ℝ))) ^ q.toReal := by
          dsimp only [ρ_g]
          rw [← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
          congr 1; ring
        have hrearr : (2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) * B_mid n j =
            (K_c * (2 : ℝ) ^ (-((L : ℝ) * κ * δ₂))) *
              (((j - L : ℕ) : ℝ) ^ δ₂ *
                (2 : ℝ) ^ (-((r - 1 / 2 + 1 / q.toReal) / 2) * (j : ℝ)) *
                (j : ℝ) ^ (-(δ₂ * ((d - 1 : ℕ) : ℝ)))) := by
          dsimp only [B_mid]
          calc (2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) *
                (K_c * (2 : ℝ) ^ (-((L : ℝ) * κ * δ₂)) * (((j - L : ℕ) : ℝ) ^ δ₂ *
                  (2 : ℝ) ^ (-r_rem * (j : ℝ)) * (j : ℝ) ^ (-(δ₂ * ((d - 1 : ℕ) : ℝ)))))
              = K_c * (2 : ℝ) ^ (-((L : ℝ) * κ * δ₂)) * (((j - L : ℕ) : ℝ) ^ δ₂ *
                  ((2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) * (2 : ℝ) ^ (-r_rem * (j : ℝ))) *
                  (j : ℝ) ^ (-(δ₂ * ((d - 1 : ℕ) : ℝ)))) := by ring
            _ = _ := by rw [hcomb]
        rw [hrearr, Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hjL_nn, ← hρj, ← Real.rpow_mul hjpos.le]
        have h3 : -(δ₂ * ((d - 1 : ℕ) : ℝ)) * q.toReal =
            -(δ₂ * ((d - 1 : ℕ) : ℝ) * q.toReal) := by ring
        rw [h3]
      have hgeom := sum_geom_neg_rpow_Icc hρ_g0 hρ_g1 (mul_nonneg hδ₂.le hqR_pos.le)
        (mul_nonneg (mul_nonneg hδ₂.le (Nat.cast_nonneg (d - 1))) hqR_pos.le) L K hL1
      have hρL : ρ_g ^ (L : ℝ) =
          ((2 : ℝ) ^ (-((r - 1 / 2 + 1 / q.toReal) / 2) * (L : ℝ))) ^ q.toReal := by
        dsimp only [ρ_g]
        rw [← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
        congr 1; ring
      have h_Sg_eq : S_g = (S_g ^ (1 / q.toReal)) ^ q.toReal := by
        rw [← Real.rpow_mul hS_g_pos.le, one_div_mul_cancel hqR_pos.ne', Real.rpow_one]
      have h2_comb : (2 : ℝ) ^ (-((L : ℝ) * κ * δ₂)) *
          (2 : ℝ) ^ (-((r - 1 / 2 + 1 / q.toReal) / 2) * (L : ℝ)) =
          (2 : ℝ) ^ (-α * (L : ℝ)) := by
        rw [← Real.rpow_add two_pos]
        congr 1
        calc -((L : ℝ) * κ * δ₂) + -((r - 1 / 2 + 1 / q.toReal) / 2) * (L : ℝ)
            = -(κ * δ₂ + (r - 1 / 2 + 1 / q.toReal) / 2) * (L : ℝ) := by ring
          _ = -(r - 1 / 2 + 1 / q.toReal + δ₂) * (L : ℝ) := by rw [hκδ]; ring
          _ = -α * (L : ℝ) := by rw [← hα_eq]
      have hsum_L : (∑ j ∈ Finset.Icc (L + 1) K,
          ((2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) * B_mid n j) ^ q.toReal) ^
            (1 / q.toReal) ≤
          C_b' * ((2 : ℝ) ^ (-α * (L : ℝ)) * (L : ℝ) ^ (-δ₂ * ((d - 1 : ℕ) : ℝ))) := by
        have hinner : ∑ j ∈ Finset.Icc (L + 1) K,
            ((2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) * B_mid n j) ^ q.toReal ≤
            (C_b' * ((2 : ℝ) ^ (-α * (L : ℝ)) *
              (L : ℝ) ^ (-δ₂ * ((d - 1 : ℕ) : ℝ)))) ^ q.toReal := by
          rw [Finset.sum_congr rfl hsum_term, ← Finset.mul_sum]
          calc (K_c * (2 : ℝ) ^ (-((L : ℝ) * κ * δ₂))) ^ q.toReal *
                ∑ j ∈ Finset.Icc (L + 1) K,
                  ((j - L : ℕ) : ℝ) ^ (δ₂ * q.toReal) * ρ_g ^ (j : ℝ) *
                    (j : ℝ) ^ (-(δ₂ * ((d - 1 : ℕ) : ℝ) * q.toReal))
              ≤ (K_c * (2 : ℝ) ^ (-((L : ℝ) * κ * δ₂))) ^ q.toReal *
                  (S_g * (ρ_g ^ (L : ℝ) *
                    (L : ℝ) ^ (-(δ₂ * ((d - 1 : ℕ) : ℝ) * q.toReal)))) :=
                mul_le_mul_of_nonneg_left hgeom (by positivity)
            _ = (K_c * (2 : ℝ) ^ (-((L : ℝ) * κ * δ₂))) ^ q.toReal *
                  ((S_g ^ (1 / q.toReal)) ^ q.toReal *
                    (((2 : ℝ) ^ (-((r - 1 / 2 + 1 / q.toReal) / 2) * (L : ℝ))) ^ q.toReal *
                      ((L : ℝ) ^ (-δ₂ * ((d - 1 : ℕ) : ℝ))) ^ q.toReal)) := by
                  rw [← h_Sg_eq, hρL, ← Real.rpow_mul hLpos.le]
                  have h4 : -δ₂ * ((d - 1 : ℕ) : ℝ) * q.toReal =
                      -(δ₂ * ((d - 1 : ℕ) : ℝ) * q.toReal) := by ring
                  rw [h4]
            _ = (C_b' * ((2 : ℝ) ^ (-α * (L : ℝ)) *
                  (L : ℝ) ^ (-δ₂ * ((d - 1 : ℕ) : ℝ)))) ^ q.toReal := by
                  have hA : 0 ≤ K_c * (2 : ℝ) ^ (-((L : ℝ) * κ * δ₂)) := by positivity
                  have hB : 0 ≤ S_g ^ (1 / q.toReal) := by positivity
                  have hC : 0 ≤ (2 : ℝ) ^ (-((r - 1 / 2 + 1 / q.toReal) / 2) * (L : ℝ)) := by
                    positivity
                  have hD : 0 ≤ (L : ℝ) ^ (-δ₂ * ((d - 1 : ℕ) : ℝ)) := by positivity
                  rw [← Real.mul_rpow hC hD, ← Real.mul_rpow hB (mul_nonneg hC hD),
                    ← Real.mul_rpow hA (mul_nonneg hB (mul_nonneg hC hD))]
                  dsimp only [C_b']
                  congr 1
                  calc K_c * (2 : ℝ) ^ (-((L : ℝ) * κ * δ₂)) *
                        (S_g ^ (1 / q.toReal) *
                          ((2 : ℝ) ^ (-((r - 1 / 2 + 1 / q.toReal) / 2) * (L : ℝ)) *
                            (L : ℝ) ^ (-δ₂ * ((d - 1 : ℕ) : ℝ))))
                      = K_c * S_g ^ (1 / q.toReal) *
                          (((2 : ℝ) ^ (-((L : ℝ) * κ * δ₂)) *
                            (2 : ℝ) ^ (-((r - 1 / 2 + 1 / q.toReal) / 2) * (L : ℝ))) *
                            (L : ℝ) ^ (-δ₂ * ((d - 1 : ℕ) : ℝ))) := by ring
                    _ = _ := by rw [h2_comb]
        have h_sum_nn : 0 ≤ ∑ j ∈ Finset.Icc (L + 1) K,
            ((2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) * B_mid n j) ^ q.toReal :=
          Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _
        have h_inv_q_nn : 0 ≤ 1 / q.toReal := by positivity
        have h_Cb'_nn : 0 ≤ C_b' *
            ((2 : ℝ) ^ (-α * (L : ℝ)) * (L : ℝ) ^ (-δ₂ * ((d - 1 : ℕ) : ℝ))) := by positivity
        refine (Real.rpow_le_rpow h_sum_nn hinner h_inv_q_nn).trans_eq ?_
        rw [← Real.rpow_mul h_Cb'_nn, mul_one_div_cancel hqR_pos.ne', Real.rpow_one]
      have h_inv_bd := hn_inv n hn_inv'
      have h_inv_log_bd := hn_inv_log n hn_inv_log'
      have h_pow_L : (2 : ℝ) ^ (-α * (L : ℝ)) ≤
          C_inv * ((2 : ℝ) ^ (-(r - 1 / 2 + 1 / q.toReal + δ₂) * (n : ℝ)) *
            (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (r - 1 / 2 + 1 / q.toReal + δ₂))) := by
        have h_exp_eq : -α * (L : ℝ) =
            -(r - 1 / 2 + 1 / q.toReal + δ₂) * (invLayerIndex d n : ℝ) := by
          dsimp only [L]; rw [hα_eq]
        rw [h_exp_eq]
        exact h_inv_bd
      have h_L_log : (L : ℝ) ^ (-δ₂ * ((d - 1 : ℕ) : ℝ)) ≤
          C_inv_log * (n : ℝ) ^ (-δ₂ * ((d - 1 : ℕ) : ℝ)) := h_inv_log_bd
      calc (∑ j ∈ Finset.Icc (L + 1) K,
            ((2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) * B_mid n j) ^ q.toReal) ^
              (1 / q.toReal)
          ≤ C_b' * ((2 : ℝ) ^ (-α * (L : ℝ)) * (L : ℝ) ^ (-δ₂ * ((d - 1 : ℕ) : ℝ))) := hsum_L
        _ ≤ C_b' * ((C_inv * ((2 : ℝ) ^ (-(r - 1 / 2 + 1 / q.toReal + δ₂) * (n : ℝ)) *
              (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (r - 1 / 2 + 1 / q.toReal + δ₂)))) *
              (C_inv_log * (n : ℝ) ^ (-δ₂ * ((d - 1 : ℕ) : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h_pow_L h_L_log (by positivity) (by positivity))
              (by positivity)
        _ = C_b * ((2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ β) := by
            have hn_pos : (0 : ℝ) < n := by linarith [(hnL1_all n hnL1').2.2.2.2.2]
            have hn_comb : (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (r - 1 / 2 + 1 / q.toReal + δ₂)) *
                (n : ℝ) ^ (-δ₂ * ((d - 1 : ℕ) : ℝ)) = (n : ℝ) ^ β := by
              rw [← Real.rpow_add hn_pos]
              congr 1; dsimp [β]; ring
            calc C_b' * ((C_inv * ((2 : ℝ) ^ (-(r - 1 / 2 + 1 / q.toReal + δ₂) * (n : ℝ)) *
                  (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (r - 1 / 2 + 1 / q.toReal + δ₂)))) *
                  (C_inv_log * (n : ℝ) ^ (-δ₂ * ((d - 1 : ℕ) : ℝ))))
                = (C_b' * C_inv * C_inv_log) *
                    ((2 : ℝ) ^ (-(r - 1 / 2 + 1 / q.toReal + δ₂) * (n : ℝ)) *
                      ((n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (r - 1 / 2 + 1 / q.toReal + δ₂)) *
                        (n : ℝ) ^ (-δ₂ * ((d - 1 : ℕ) : ℝ)))) := by ring
              _ = C_b * ((2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ β) := by
                    rw [hn_comb, ← hα_eq]
  · exact AsympLe.of_forall_le fun _ ↦ le_rfl


end

end Papers.arxiv_2611_12558
