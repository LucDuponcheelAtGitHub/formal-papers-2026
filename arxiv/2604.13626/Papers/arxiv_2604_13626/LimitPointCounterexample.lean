module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. S. Behmanush, M. Küçükaslan, "A
   generalization of the Lebesgue density theorem via modulus density", arXiv:2604.13626v1,
   https://arxiv.org/abs/2604.13626. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13626.DensityTopology
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counterexample to the Unqualified Forward Direction of Theorem 13

This module constructs an explicit open set `A ⊆ ℝ` and modulus `γ = logModulus` showing that the
unqualified forward implication of Theorem 13 (`main.tex:806–937`) fails in general when `A` is
not Euclidean-closed and `γ` does not satisfy Condition (A): `0` is a `τ_γ`-limit point of `A`
even though `limsup_{α → 0⁺} γ(|(-α, α) ∩ (A \ {0})|) / γ(2α) = 0`.

## Main declarations

* `Papers.arxiv_2604_13626.limitPointCounterexampleSet`: explicit countable union of tiny open
  intervals near `0`.
* `Papers.arxiv_2604_13626.exists_accPt_modulusDensitySpace_limsup_eq_zero`: `0` is a
  `τ_{logModulus}`-limit point of `limitPointCounterexampleSet` while the outer-measure `limsup`
  vanishes.
* `Papers.arxiv_2604_13626.not_forall_accPt_imp_limsup_sdiff_pos`: formal refutation of the
  unqualified forward implication of Theorem 13.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2604_13626

private noncomputable def layerLeft (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 2)

private def layerGridCount (k m : ℕ) : ℕ := 2 ^ (4 ^ (k + 2) + m)

private noncomputable def layerStep (k m : ℕ) : ℝ :=
  layerLeft k / (layerGridCount k m : ℝ)

private noncomputable def layerGridPt (k m : ℕ) (j : Fin (layerGridCount k m)) : ℝ :=
  layerLeft k + (j : ℝ) * layerStep k m

private noncomputable def layerGapLen (k m : ℕ) : ℝ := (layerStep k m) ^ 2

private noncomputable def layerGapInt (k m : ℕ) (j : Fin (layerGridCount k m)) : Set ℝ :=
  Ioo (layerGridPt k m j - layerGapLen k m / 2) (layerGridPt k m j + layerGapLen k m / 2)

private noncomputable def counterexampleLayer (k : ℕ) : Set ℝ :=
  ⋃ m : ℕ, ⋃ j : Fin (layerGridCount k m), layerGapInt k m j

/-- Explicit open subset `A ⊆ (0, 1)` used to refute the unqualified forward implication of
Theorem 13 (`main.tex:806–937`) for `γ = logModulus`. -/
noncomputable def limitPointCounterexampleSet : Set ℝ :=
  ⋃ k : ℕ, counterexampleLayer k

private lemma layerLeft_pos (k : ℕ) : 0 < layerLeft k := by
  unfold layerLeft; positivity

private lemma layerGridCount_pos (k m : ℕ) : 0 < layerGridCount k m := by
  unfold layerGridCount; positivity

private lemma layerStep_pos (k m : ℕ) : 0 < layerStep k m :=
  div_pos (layerLeft_pos k) (Nat.cast_pos.2 (layerGridCount_pos k m))

private lemma layerStep_eq (k m : ℕ) :
    layerStep k m = (1 / 2 : ℝ) ^ (k + 2 + (4 ^ (k + 2) + m)) := by
  unfold layerStep layerLeft layerGridCount
  rw [Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, ← inv_pow, ← one_div, pow_add]
  ring

private lemma layerStep_le_half (k m : ℕ) : layerStep k m ≤ 1 / 2 := by
  rw [layerStep_eq]
  have hle : 1 ≤ k + 2 + (4 ^ (k + 2) + m) := by
    calc
      1 ≤ k + 2 := by omega
      _ ≤ k + 2 + (4 ^ (k + 2) + m) := Nat.le_add_right _ _
  simpa only [pow_one] using
    pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hle

private lemma layerGapLen_pos (k m : ℕ) : 0 < layerGapLen k m :=
  sq_pos_of_pos (layerStep_pos k m)

private lemma layerGapLen_le_step (k m : ℕ) : layerGapLen k m ≤ layerStep k m := by
  unfold layerGapLen
  have h1 : layerStep k m ≤ 1 := (layerStep_le_half k m).trans (by norm_num)
  nlinarith [layerStep_pos k m]

private lemma layerStep_le_layerLeft (k m : ℕ) : layerStep k m ≤ layerLeft k := by
  unfold layerStep
  exact div_le_self (layerLeft_pos k).le (by exact_mod_cast layerGridCount_pos k m)

private lemma counterexampleLayer_subset_Ioi (k : ℕ) :
    counterexampleLayer k ⊆ Ioi ((1 / 2 : ℝ) ^ (k + 3)) := by
  rintro y hy
  simp only [counterexampleLayer, mem_iUnion] at hy
  obtain ⟨m, j, hyI⟩ := hy
  have hgap : layerGapLen k m / 2 ≤ layerLeft k / 2 := by
    have h1 := (layerGapLen_le_step k m).trans (layerStep_le_layerLeft k m)
    linarith
  have hpt : layerLeft k ≤ layerGridPt k m j := by
    unfold layerGridPt
    linarith [mul_nonneg (Nat.cast_nonneg (j : ℕ)) (layerStep_pos k m).le]
  have hgt : layerLeft k / 2 < y := by linarith [hyI.1, hgap, hpt]
  have heq : layerLeft k / 2 = (1 / 2 : ℝ) ^ (k + 3) := by
    unfold layerLeft; rw [pow_succ']; ring
  rwa [mem_Ioi, ← heq]

private lemma zero_notMem_limitPointCounterexampleSet :
    (0 : ℝ) ∉ limitPointCounterexampleSet := by
  intro h0
  obtain ⟨k, hk⟩ := mem_iUnion.1 h0
  have hpos := mem_Ioi.1 (counterexampleLayer_subset_Ioi k hk)
  linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (k + 3)]

private lemma volume_counterexampleLayer_le (k : ℕ) :
    volume (counterexampleLayer k) ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ (4 ^ (k + 2))) := by
  refine (measure_iUnion_le _).trans ?_
  have hm_le : ∀ m : ℕ,
      volume (⋃ j : Fin (layerGridCount k m), layerGapInt k m j) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (4 ^ (k + 2)) * (1 / 2 : ℝ) ^ m) := by
    intro m
    refine (measure_iUnion_le _).trans ?_
    have hj_vol : ∀ j : Fin (layerGridCount k m),
        volume (layerGapInt k m j) = ENNReal.ofReal (layerGapLen k m) := by
      intro j
      rw [layerGapInt, Real.volume_Ioo]
      congr 1; ring
    simp only [hj_vol, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmul : (layerGridCount k m : ℝ) * layerGapLen k m = layerLeft k * layerStep k m := by
      unfold layerGapLen layerStep
      have hc : (layerGridCount k m : ℝ) ≠ 0 := (Nat.cast_pos.2 (layerGridCount_pos k m)).ne'
      field_simp [hc]
    rw [hmul, layerStep_eq, layerLeft, ← pow_add]
    have hpow_le : (1 / 2 : ℝ) ^ (k + 2 + (k + 2 + (4 ^ (k + 2) + m))) ≤
        (1 / 2 : ℝ) ^ (4 ^ (k + 2) + m) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    simpa [pow_add] using hpow_le
  refine (tsum_le_tsum hm_le).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (4 ^ (k + 2))]

private lemma four_pow_add_le_four_pow_add (k r : ℕ) :
    4 ^ (k + 3) + r ≤ 4 ^ (k + 3 + r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h4 : 1 ≤ 4 ^ (k + 3 + r) := Nat.one_le_pow _ _ (by omega)
    rw [show k + 3 + (r + 1) = (k + 3 + r) + 1 by omega, pow_succ (4 : ℕ) (k + 3 + r)]
    linarith

private lemma volume_iUnion_counterexampleLayer_tail_le (k : ℕ) :
    volume (⋃ r : ℕ, counterexampleLayer (k + 1 + r)) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (4 ^ (k + 2))) := by
  have hterm : ∀ r : ℕ,
      volume (counterexampleLayer (k + 1 + r)) ≤
        ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ (4 ^ (k + 3)) * (1 / 2 : ℝ) ^ r) := by
    intro r
    refine (volume_counterexampleLayer_le (k + 1 + r)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc, ← pow_add]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by simpa [show k + 1 + r + 2 = k + 3 + r by omega] using four_pow_add_le_four_pow_add k r)
  refine (measure_iUnion_le _).trans ((tsum_le_tsum hterm).trans ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  have hpow : (1 / 2 : ℝ) ^ (4 ^ (k + 3)) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (4 ^ (k + 2)) := by
    have hexp : 4 ^ (k + 2) + 2 ≤ 4 ^ (k + 3) := by
      rw [pow_succ 4 (k + 2)]; have h1 : 1 ≤ 4 ^ (k + 2) := Nat.one_le_pow _ _ (by omega); linarith
    calc
      (1 / 2 : ℝ) ^ (4 ^ (k + 3)) ≤ (1 / 2 : ℝ) ^ (4 ^ (k + 2) + 2) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
      _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (4 ^ (k + 2)) := by rw [pow_add]; ring
  nlinarith

private lemma limsup_logModulus_limitPointCounterexampleSet_eq_zero :
    Filter.limsup (fun α : ℝ ↦
      logModulus ((volume (Ioo ((0 : ℝ) - α) ((0 : ℝ) + α) ∩
        (limitPointCounterexampleSet \ {0}))).toReal) / logModulus (2 * α)) (𝓝[>] 0) = 0 := by
  have hlim0 : Tendsto (fun α : ℝ ↦
      logModulus ((volume (Ioo ((0 : ℝ) - α) ((0 : ℝ) + α) ∩
        (limitPointCounterexampleSet \ {0}))).toReal) / logModulus (2 * α)) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have htend_k : Tendsto (fun k : ℕ ↦ (1 + ((k : ℝ) + 3) * Real.log 2) /
        (1 + ((4 : ℝ) ^ (k + 2)) * Real.log 2)) atTop (𝓝 0) := by
      have hle : ∀ k : ℕ,
          (1 + ((k : ℝ) + 3) * Real.log 2) / (1 + ((4 : ℝ) ^ (k + 2)) * Real.log 2) ≤
            (4 + Real.log 2) * ((k : ℝ) + 3) / (4 : ℝ) ^ k := by
        intro k
        have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
        have h4_ge : (4 : ℝ) ^ (k + 2) = 16 * (4 : ℝ) ^ k := by rw [pow_add]; ring
        have hden : (0 : ℝ) < 1 + ((4 : ℝ) ^ (k + 2)) * Real.log 2 := by positivity
        rw [div_le_div_iff₀ hden h4pos]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hlog2_lt : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
        have hstep1 : (1 + ((k : ℝ) + 3) * Real.log 2) * (4 : ℝ) ^ k ≤
            ((k : ℝ) + 3) * (1 + Real.log 2) * (4 : ℝ) ^ k := by
          nlinarith
        have hstep2 : ((k : ℝ) + 3) * (1 + Real.log 2) * (4 : ℝ) ^ k ≤
            (4 + Real.log 2) * ((k : ℝ) + 3) * (1 + ((4 : ℝ) ^ (k + 2)) * Real.log 2) := by
          have hlog_ge : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
          have hpoly : 1 + Real.log 2 ≤ (4 + Real.log 2) * (16 * Real.log 2) := by nlinarith
          have hmul4 : (1 + Real.log 2) * (4 : ℝ) ^ k ≤
              (4 + Real.log 2) * (1 + 16 * (4 : ℝ) ^ k * Real.log 2) := by
            calc
              (1 + Real.log 2) * (4 : ℝ) ^ k ≤
                  (4 + Real.log 2) * (16 * Real.log 2) * (4 : ℝ) ^ k :=
                mul_le_mul_of_nonneg_right hpoly h4pos.le
              _ ≤ (4 + Real.log 2) * (1 + 16 * (4 : ℝ) ^ k * Real.log 2) := by
                have hnn : 0 ≤ (4 + Real.log 2) := by positivity
                nlinarith
          rw [h4_ge]
          nlinarith
        exact hstep1.trans hstep2
      have hrat : Tendsto (fun k : ℕ ↦ (4 + Real.log 2) * ((k : ℝ) + 3) / (4 : ℝ) ^ k)
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 3) / (4 : ℝ) ^ k) atTop (𝓝 0) := by
          have hmul : ∀ k : ℕ, ((k : ℝ) + 3) / (4 : ℝ) ^ k =
              (k : ℝ) * (1 / 4 : ℝ) ^ k + 3 * (1 / 4 : ℝ) ^ k := by
            intro k; rw [one_div_pow]; ring
          simp_rw [hmul]
          have ht1 : Tendsto (fun k : ℕ ↦ (k : ℝ) * (1 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
            tendsto_self_mul_const_pow_of_lt_one (by norm_num) (by norm_num)
          have ht2 : Tendsto (fun k : ℕ ↦ (3 : ℝ) * (1 / 4 : ℝ) ^ k) atTop (𝓝 0) := by
            simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
              (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (3 : ℝ)
          simpa using ht1.add ht2
        simpa [mul_div_assoc] using h1.const_mul (4 + Real.log 2)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrat
        (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall hle)
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 htend_k ε hε)
    let δ : ℝ := (1 / 2 : ℝ) ^ (K + 4)
    have hδ : 0 < δ := by positivity
    refine ⟨δ, hδ, fun α hα0 hdist ↦ ?_⟩
    have hα_pos : 0 < α := mem_Ioi.1 hα0
    have hα_lt_δ : α < δ := by
      rwa [Real.dist_eq, sub_zero, abs_of_pos hα_pos] at hdist
    have hex_k : ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 4) ≤ α ∧ α < (1 / 2 : ℝ) ^ (k + 3) := by
      have hlim : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim α hα_pos
      have hN_le : (1 / 2 : ℝ) ^ N ≤ α := by
        have hlt : (1 / 2 : ℝ) ^ N < α := by
          have := hN N le_rfl
          rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this
        exact hlt.le
      classical
      let m₀ := Nat.find (⟨N, hN_le⟩ : ∃ m, (1 / 2 : ℝ) ^ m ≤ α)
      have hm₀ : (1 / 2 : ℝ) ^ m₀ ≤ α := Nat.find_spec (⟨N, hN_le⟩ : ∃ m, (1 / 2 : ℝ) ^ m ≤ α)
      have hm₀_ge : K + 5 ≤ m₀ := by
        by_contra hlt
        have hm_le : m₀ ≤ K + 4 := by omega
        have hpow : δ ≤ (1 / 2 : ℝ) ^ m₀ :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_le
        linarith
      refine ⟨m₀ - 4, ?_, ?_⟩
      · rwa [show m₀ - 4 + 4 = m₀ by omega]
      · have hmin := Nat.find_min (⟨N, hN_le⟩ : ∃ m, (1 / 2 : ℝ) ^ m ≤ α)
          (show m₀ - 1 < m₀ by omega)
        rw [show m₀ - 4 + 3 = m₀ - 1 by omega]
        exact lt_of_not_ge hmin
    obtain ⟨k, hk_low, hk_high⟩ := hex_k
    have hk_ge_K : K ≤ k := by
      by_contra hlt
      have hk1 : k + 4 ≤ K + 3 := by omega
      have hpow : (1 / 2 : ℝ) ^ (K + 3) ≤ (1 / 2 : ℝ) ^ (k + 4) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk1
      have hpow2 : δ < (1 / 2 : ℝ) ^ (K + 3) := by
        dsimp only [δ]; rw [pow_succ']; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (K + 3)]
      linarith
    have hinter_sub : Ioo ((0 : ℝ) - α) ((0 : ℝ) + α) ∩ (limitPointCounterexampleSet \ {0}) ⊆
        ⋃ r : ℕ, counterexampleLayer (k + 1 + r) := by
      rintro y ⟨⟨_, hy2⟩, hyA, _⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hyA
      have hy_gt := mem_Ioi.1 (counterexampleLayer_subset_Ioi j hj)
      have hj_gt : k + 1 ≤ j := by
        by_contra hle
        have hj1 : j + 3 ≤ k + 3 := by omega
        have hpow : (1 / 2 : ℝ) ^ (k + 3) ≤ (1 / 2 : ℝ) ^ (j + 3) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hj1
        linarith
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj_gt
      exact mem_iUnion.2 ⟨r, hj⟩
    set v := (volume (Ioo ((0 : ℝ) - α) ((0 : ℝ) + α) ∩
      (limitPointCounterexampleSet \ {0}))).toReal
    have hv_nonneg : 0 ≤ v := ENNReal.toReal_nonneg
    have hv_le : v ≤ (1 / 2 : ℝ) ^ (4 ^ (k + 2)) := by
      have hvol : volume (Ioo ((0 : ℝ) - α) ((0 : ℝ) + α) ∩
          (limitPointCounterexampleSet \ {0})) ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (4 ^ (k + 2))) :=
        (measure_mono hinter_sub).trans (volume_iUnion_counterexampleLayer_tail_le k)
      simpa [v, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (1 / 2) ^ (4 ^ (k + 2)))]
        using ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
    have h2α_pos : 0 < 2 * α := by linarith
    have h2α_ge : (1 / 2 : ℝ) ^ (k + 3) ≤ 2 * α := by
      have : (1 / 2 : ℝ) ^ (k + 3) = 2 * (1 / 2 : ℝ) ^ (k + 4) := by rw [pow_succ']; ring
      linarith
    have h2α_le_exp : 2 * α ≤ Real.exp (-1) := by
      have hk1 : 2 * α ≤ (1 / 2 : ℝ) ^ 2 := by
        have hle : (1 / 2 : ℝ) ^ (k + 3) ≤ (1 / 2 : ℝ) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith [show 2 * (1 / 2 : ℝ) ^ 3 = (1 / 2 : ℝ) ^ 2 by norm_num]
      have hexp : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
      linarith
    have hpow_le_exp : (1 / 2 : ℝ) ^ (4 ^ (k + 2)) ≤ Real.exp (-1) := by
      have h4_ge : 2 ≤ 4 ^ (k + 2) := by
        have : 4 ^ (0 + 2) ≤ 4 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hpow : (1 / 2 : ℝ) ^ (4 ^ (k + 2)) ≤ (1 / 4 : ℝ) := by
        calc
          (1 / 2 : ℝ) ^ (4 ^ (k + 2)) ≤ (1 / 2 : ℝ) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) h4_ge
          _ = 1 / 4 := by norm_num
      have hexp : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
      exact hpow.trans hexp
    have hnum_le : logModulus v ≤ 1 / (1 + ((4 : ℝ) ^ (k + 2)) * Real.log 2) := by
      calc
        logModulus v ≤ logModulus ((1 / 2 : ℝ) ^ (4 ^ (k + 2))) :=
          logModulus.mono hv_nonneg hv_le
        _ = 1 / Real.log (Real.exp 1 / (1 / 2 : ℝ) ^ (4 ^ (k + 2))) :=
          logModulus_apply_of_pos_le (by positivity) hpow_le_exp
        _ = 1 / (1 + ((4 : ℝ) ^ (k + 2)) * Real.log 2) := by
          rw [Real.log_div (Real.exp_ne_zero 1) (by positivity), Real.log_exp, Real.log_pow,
            show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
          push_cast; ring_nf
    have hden_ge : 1 / (1 + ((k : ℝ) + 3) * Real.log 2) ≤ logModulus (2 * α) := by
      calc
        1 / (1 + ((k : ℝ) + 3) * Real.log 2)
          = 1 / Real.log (Real.exp 1 / (1 / 2 : ℝ) ^ (k + 3)) := by
            rw [Real.log_div (Real.exp_ne_zero 1) (by positivity), Real.log_exp, Real.log_pow,
              show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
            push_cast; ring_nf
        _ = logModulus ((1 / 2 : ℝ) ^ (k + 3)) :=
            (logModulus_apply_of_pos_le (by positivity)
              (h2α_ge.trans h2α_le_exp)).symm
        _ ≤ logModulus (2 * α) := logModulus.mono (by positivity) h2α_ge
    have hlog_pos : 0 < logModulus (2 * α) := logModulus.pos_of_pos h2α_pos
    have hden_pos : 0 < 1 / (1 + ((k : ℝ) + 3) * Real.log 2) := by positivity
    have hratio_le : logModulus v / logModulus (2 * α) ≤
        (1 + ((k : ℝ) + 3) * Real.log 2) / (1 + ((4 : ℝ) ^ (k + 2)) * Real.log 2) := by
      calc
        logModulus v / logModulus (2 * α)
          ≤ (1 / (1 + ((4 : ℝ) ^ (k + 2)) * Real.log 2)) /
              (1 / (1 + ((k : ℝ) + 3) * Real.log 2)) :=
            div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
        _ = (1 + ((k : ℝ) + 3) * Real.log 2) / (1 + ((4 : ℝ) ^ (k + 2)) * Real.log 2) := by
            field_simp
    have hk_bound := hK k hk_ge_K
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk_bound
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (div_nonneg (logModulus.nonneg hv_nonneg) (logModulus.nonneg h2α_pos.le))]
    exact hratio_le.trans_lt hk_bound
  exact hlim0.limsup_eq

private lemma notMem_modulusDensityPoints_compl_of_mem_Ioo {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) (1 / 2)) :
    z ∉ modulusDensityPoints logModulus limitPointCounterexampleSetᶜ := by
  have hex_k : ∃ k : ℕ, layerLeft k ≤ z ∧ z < 2 * layerLeft k := by
    have hlim : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim z hz.1
    have hN_le : (1 / 2 : ℝ) ^ N ≤ z := by
      have hlt : (1 / 2 : ℝ) ^ N < z := by
        have := hN N le_rfl
        rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this
      exact hlt.le
    classical
    let m₀ := Nat.find (⟨N, hN_le⟩ : ∃ m, (1 / 2 : ℝ) ^ m ≤ z)
    have hm₀ : (1 / 2 : ℝ) ^ m₀ ≤ z := Nat.find_spec (⟨N, hN_le⟩ : ∃ m, (1 / 2 : ℝ) ^ m ≤ z)
    have hm₀_ge : 2 ≤ m₀ := by
      by_contra hlt
      have hm_le : m₀ ≤ 1 := by omega
      have hpow : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ m₀ := by
        rcases eq_or_lt_of_le hm_le with hm1 | hm0
        · rw [hm1, pow_one]
        · rw [Nat.lt_one_iff.1 hm0, pow_zero]; norm_num
      linarith [hz.2]
    refine ⟨m₀ - 2, ?_, ?_⟩
    · unfold layerLeft
      rwa [show m₀ - 2 + 2 = m₀ by omega]
    · have hmin := Nat.find_min (⟨N, hN_le⟩ : ∃ m, (1 / 2 : ℝ) ^ m ≤ z)
        (show m₀ - 1 < m₀ by omega)
      have hz_lt : z < (1 / 2 : ℝ) ^ (m₀ - 1) := lt_of_not_ge hmin
      unfold layerLeft
      have heq : 2 * (1 / 2 : ℝ) ^ (m₀ - 2 + 2) = (1 / 2 : ℝ) ^ (m₀ - 1) := by
        rw [show m₀ - 2 + 2 = (m₀ - 1) + 1 by omega, pow_succ']; ring
      rwa [heq]
  obtain ⟨k, hk_low, hk_high⟩ := hex_k
  intro hzD
  rw [mem_modulusDensityPoints, compl_compl] at hzD
  let r : ℕ → ℝ := fun m ↦ 2 * layerStep k m
  have hr_pos : ∀ m : ℕ, 0 < r m := fun m ↦ by dsimp only [r]; linarith [layerStep_pos k m]
  have hr_tendsto : Tendsto r atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun m ↦ mem_Ioi.2 (hr_pos m)⟩
    have heq : r = fun m : ℕ ↦ 2 * (1 / 2 : ℝ) ^ (k + 2 + 4 ^ (k + 2)) * (1 / 2 : ℝ) ^ m := by
      ext m; dsimp only [r]; rw [layerStep_eq, pow_add]; ring
    rw [heq]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * (1 / 2 : ℝ) ^ (k + 2 + 4 ^ (k + 2)))
  have hcomp := hzD.comp hr_tendsto
  have hbound : ∀ m : ℕ,
      logModulus ((r m) ^ 2 / 4) / logModulus (2 * r m) ≤
        logModulus (volume.real (Ioo (z - r m) (z + r m) ∩ limitPointCounterexampleSet)) /
          logModulus (2 * r m) := by
    intro m
    let jNat := Nat.floor ((z - layerLeft k) / layerStep k m)
    have hnonneg : 0 ≤ (z - layerLeft k) / layerStep k m :=
      div_nonneg (by linarith) (layerStep_pos k m).le
    have hlt_N : jNat < layerGridCount k m := by
      have hj_le : (jNat : ℝ) ≤ (z - layerLeft k) / layerStep k m := Nat.floor_le hnonneg
      have hdiv_lt : (z - layerLeft k) / layerStep k m < (layerGridCount k m : ℝ) := by
        rw [div_lt_iff₀ (layerStep_pos k m)]
        have heq : (layerGridCount k m : ℝ) * layerStep k m = layerLeft k := by
          unfold layerStep
          have hc : (layerGridCount k m : ℝ) ≠ 0 := (Nat.cast_pos.2 (layerGridCount_pos k m)).ne'
          field_simp [hc]
        linarith
      exact_mod_cast hj_le.trans_lt hdiv_lt
    let j : Fin (layerGridCount k m) := ⟨jNat, hlt_N⟩
    have hz_ge : layerGridPt k m j ≤ z := by
      unfold layerGridPt
      have hj_le : (jNat : ℝ) ≤ (z - layerLeft k) / layerStep k m := Nat.floor_le hnonneg
      have h1 := (le_div_iff₀ (layerStep_pos k m)).1 hj_le
      linarith
    have hz_lt : z < layerGridPt k m j + layerStep k m := by
      unfold layerGridPt
      have hj_lt : (z - layerLeft k) / layerStep k m < (jNat : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1 := (div_lt_iff₀ (layerStep_pos k m)).1 hj_lt
      linarith
    have hgap_sub : layerGapInt k m j ⊆
        Ioo (z - r m) (z + r m) ∩ limitPointCounterexampleSet := by
      intro y hy
      refine ⟨⟨?_, ?_⟩, mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨j, hy⟩⟩⟩⟩
      · have h1 := layerGapLen_le_step k m
        dsimp only [r]; linarith [hy.1, hz_lt, layerStep_pos k m]
      · have h1 := layerGapLen_le_step k m
        dsimp only [r]; linarith [hy.2, hz_ge, layerStep_pos k m]
    have hvol_ge : (r m) ^ 2 / 4 ≤
        volume.real (Ioo (z - r m) (z + r m) ∩ limitPointCounterexampleSet) := by
      have h1 : volume (layerGapInt k m j) ≤
          volume (Ioo (z - r m) (z + r m) ∩ limitPointCounterexampleSet) := measure_mono hgap_sub
      have hreal := ENNReal.toReal_mono
        (volume_Ioo_inter_ne_top z (r m) limitPointCounterexampleSet) h1
      have hgap_vol : volume.real (layerGapInt k m j) = (r m) ^ 2 / 4 := by
        rw [measureReal_def, layerGapInt, Real.volume_Ioo]
        have heq1 : layerGridPt k m j + layerGapLen k m / 2 -
            (layerGridPt k m j - layerGapLen k m / 2) = layerGapLen k m := by ring
        rw [heq1, ENNReal.toReal_ofReal (layerGapLen_pos k m).le, layerGapLen]
        dsimp only [r]; ring
      rw [← hgap_vol]
      exact hreal
    refine div_le_div_of_nonneg_right (logModulus.mono (by positivity) hvol_ge)
      (logModulus.nonneg (by linarith [hr_pos m]))
  have hratio_lim : Tendsto (fun m : ℕ ↦ logModulus ((r m) ^ 2 / 4) / logModulus (2 * r m))
      atTop (𝓝 (1 / 2)) := by
    have hr_le : ∀ᶠ m in atTop, 2 * r m ≤ Real.exp (-1) ∧ (r m) ^ 2 / 4 ≤ Real.exp (-1) := by
      have h0 : Tendsto r atTop (𝓝 0) := hr_tendsto.mono_right nhdsWithin_le_nhds
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h0 (1 / 8) (by norm_num)
      refine eventually_atTop.2 ⟨N, fun m hm ↦ ?_⟩
      have hm' : r m < 1 / 8 := by
        have hlt := hN m hm
        rwa [Real.dist_eq, sub_zero, abs_of_pos (hr_pos m)] at hlt
      have hexp : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
      refine ⟨by linarith, by nlinarith [hr_pos m]⟩
    have hlog_eq : ∀ᶠ m in atTop,
        logModulus ((r m) ^ 2 / 4) / logModulus (2 * r m) =
          (1 - Real.log 2 - Real.log (r m)) / (1 + 2 * Real.log 2 - 2 * Real.log (r m)) := by
      refine hr_le.mono fun m ⟨h2r, hr2⟩ ↦ ?_
      have hrm : 0 < r m := hr_pos m
      rw [logModulus_apply_of_pos_le (by positivity) hr2,
        logModulus_apply_of_pos_le (by positivity) h2r,
        Real.log_div (Real.exp_ne_zero 1) (by positivity),
        Real.log_div (Real.exp_ne_zero 1) (by positivity), Real.log_exp,
        Real.log_mul (by norm_num) hrm.ne',
        Real.log_div (pow_pos hrm 2).ne' (by norm_num),
        Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; field_simp; ring
    have hlog_neg_inf : Tendsto (fun m : ℕ ↦ -Real.log (r m)) atTop atTop := by
      have hinv : Tendsto (fun m : ℕ ↦ (r m)⁻¹) atTop atTop :=
        tendsto_inv_nhdsGT_zero.comp hr_tendsto
      simpa only [Function.comp_def, Real.log_inv] using Real.tendsto_log_atTop.comp hinv
    have hquot : Tendsto (fun m : ℕ ↦
        (1 - Real.log 2 + (-Real.log (r m))) / (1 + 2 * Real.log 2 + 2 * (-Real.log (r m))))
        atTop (𝓝 (1 / 2)) := by
      have hnum : Tendsto (fun m : ℕ ↦ (1 - Real.log 2) / (-Real.log (r m)) + 1)
          atTop (𝓝 (0 + 1)) :=
        (tendsto_const_nhds.div_atTop hlog_neg_inf).add tendsto_const_nhds
      have hden : Tendsto (fun m : ℕ ↦ (1 + 2 * Real.log 2) / (-Real.log (r m)) + 2)
          atTop (𝓝 (0 + 2)) :=
        (tendsto_const_nhds.div_atTop hlog_neg_inf).add tendsto_const_nhds
      have hdiv := hnum.div hden (by norm_num)
      rw [zero_add, zero_add] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [hlog_neg_inf.eventually_gt_atTop 0] with m hm
      have hne : -Real.log (r m) ≠ 0 := hm.ne'
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hden1 : (1 + 2 * Real.log 2) / (-Real.log (r m)) + 2 ≠ 0 := by positivity
      have hden2 : 1 + 2 * Real.log 2 + 2 * -Real.log (r m) ≠ 0 := by linarith
      rw [Pi.div_apply, div_eq_div_iff hden1 hden2]
      apply mul_right_cancel₀ hne
      have hnum_mul : ((1 - Real.log 2) / -Real.log (r m) + 1) * -Real.log (r m) =
          1 - Real.log 2 + -Real.log (r m) := by
        rw [add_mul, div_mul_cancel₀ _ hne, one_mul]
      have hden_mul : ((1 + 2 * Real.log 2) / -Real.log (r m) + 2) * -Real.log (r m) =
          1 + 2 * Real.log 2 + 2 * -Real.log (r m) := by
        rw [add_mul, div_mul_cancel₀ _ hne, mul_comm 2]
      calc
        ((1 - Real.log 2) / -Real.log (r m) + 1) * (1 + 2 * Real.log 2 + 2 * -Real.log (r m)) *
            -Real.log (r m)
          = ((1 - Real.log 2) / -Real.log (r m) + 1) * -Real.log (r m) *
              (1 + 2 * Real.log 2 + 2 * -Real.log (r m)) := by ring
        _ = (1 - Real.log 2 + -Real.log (r m)) *
              (((1 + 2 * Real.log 2) / -Real.log (r m) + 2) * -Real.log (r m)) := by
              rw [hnum_mul, ← hden_mul]
        _ = (1 - Real.log 2 + -Real.log (r m)) *
              ((1 + 2 * Real.log 2) / -Real.log (r m) + 2) * -Real.log (r m) := by ring
    refine hquot.congr' (hlog_eq.mono fun m hm ↦ ?_)
    dsimp only; rw [hm]; ring
  have hle_lim : (1 / 2 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto' hratio_lim hcomp hbound
  linarith

/-- **Counterexample to the unqualified forward implication of Theorem 13 (`main.tex:806–937`)**:
For `γ = logModulus`, `0` is a `τ_γ`-limit point of `limitPointCounterexampleSet`, even though
`limsup_{α → 0⁺} γ(|(-α, α) ∩ (A \ {0})|) / γ(2α) = 0`. -/
theorem exists_accPt_modulusDensitySpace_limsup_eq_zero :
    ∃ A : Set ℝ,
      AccPt (toModulusDensitySpace (γ := logModulus) 0)
        (Filter.principal (toModulusDensitySpace (γ := logModulus) '' A)) ∧
      Filter.limsup (fun α : ℝ ↦
        logModulus ((volume (Ioo ((0 : ℝ) - α) ((0 : ℝ) + α) ∩ (A \ {0}))).toReal) /
          logModulus (2 * α)) (𝓝[>] 0) = 0 := by
  refine ⟨limitPointCounterexampleSet, ?_, limsup_logModulus_limitPointCounterexampleSet_eq_zero⟩
  rw [accPt_iff_frequently_nhdsNE, frequently_iff]
  intro W hW
  obtain ⟨G', hG'_open, h0G', hG'W⟩ := mem_nhdsWithin.1 hW
  let G : Set ℝ := ofModulusDensitySpace '' G'
  have hG_open : IsModulusDensityOpen logModulus G := isOpen_modulusDensitySpace_iff.1 hG'_open
  have h0G : (0 : ℝ) ∈ G := ⟨toModulusDensitySpace (γ := logModulus) 0, h0G', rfl⟩
  by_contra hdisj
  push Not at hdisj
  have hG_sub : G ⊆ limitPointCounterexampleSetᶜ := by
    intro y hyG hyA
    have hyn0 : y ≠ 0 := fun h0 ↦ zero_notMem_limitPointCounterexampleSet (h0 ▸ hyA)
    let z : ModulusDensitySpace logModulus := toModulusDensitySpace (γ := logModulus) y
    have hzG' : z ∈ G' := by
      obtain ⟨w, hw, hwy⟩ := hyG
      rwa [show z = w from ofModulusDensitySpace_inj.1 hwy.symm]
    have hz_ne : z ≠ toModulusDensitySpace (γ := logModulus) 0 :=
      fun h ↦ hyn0 (toModulusDensitySpace_inj.1 h)
    exact hdisj z (hG'W ⟨hzG', mem_compl_singleton_iff.2 hz_ne⟩) ⟨y, hyA, rfl⟩
  have hG_disj_Ioo : G ∩ Ioo (0 : ℝ) (1 / 2) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro y ⟨hyG, hyI⟩
    have hyD : y ∈ modulusDensityPoints logModulus limitPointCounterexampleSetᶜ :=
      modulusDensityPoints_mono logModulus hG_sub (hG_open.2 hyG)
    exact notMem_modulusDensityPoints_compl_of_mem_Ioo hyI hyD
  have h0_leb : (0 : ℝ) ∈ TauCeti.essentialInterior volume G :=
    modulusDensityPoints_subset_lebesgueDensityPoints logModulus hG_open.1 (hG_open.2 h0G)
  rw [TauCeti.mem_essentialInterior,
    ← mem_modulusDensityPoints_idModulus_iff_hasDensityAt_one hG_open.1,
    mem_modulusDensityPoints] at h0_leb
  have hev_ge : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      1 / 2 ≤ volume.real (Ioo ((0 : ℝ) - α) ((0 : ℝ) + α) ∩ Gᶜ) / (2 * α) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with α ⟨hα0, hα_half⟩
    have hsub : Ioo (0 : ℝ) α ⊆ Ioo ((0 : ℝ) - α) ((0 : ℝ) + α) ∩ Gᶜ := by
      intro y hy
      refine ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, fun hyG ↦ ?_⟩
      have hyI : y ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hy.1, hy.2.trans hα_half⟩
      have hmem : y ∈ G ∩ Ioo (0 : ℝ) (1 / 2) := ⟨hyG, hyI⟩
      rw [hG_disj_Ioo] at hmem
      exact notMem_empty y hmem
    have hvol_ge : α ≤ volume.real (Ioo ((0 : ℝ) - α) ((0 : ℝ) + α) ∩ Gᶜ) := by
      have hle : volume (Ioo (0 : ℝ) α) ≤ volume (Ioo ((0 : ℝ) - α) ((0 : ℝ) + α) ∩ Gᶜ) :=
        measure_mono hsub
      have hreal := ENNReal.toReal_mono (volume_Ioo_inter_ne_top 0 α Gᶜ) hle
      rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hα0.le] at hreal
      simpa only [measureReal_def] using hreal
    have h2α_pos : 0 < 2 * α := by linarith
    rw [div_le_div_iff₀ (by norm_num) h2α_pos]
    linarith
  have hlim_ge : (1 / 2 : ℝ) ≤ 0 :=
    ge_of_tendsto (by simpa only [idModulus_apply, id_eq] using h0_leb) hev_ge
  linarith

/-- Formal refutation of the unqualified forward implication of Theorem 13 (`main.tex:806–937`)
without Euclidean closedness of `A` or Condition (A) on `γ`. -/
theorem not_forall_accPt_imp_limsup_sdiff_pos :
    ¬ (∀ (γ : ModulusFunction) (A : Set ℝ) (x : ℝ),
      AccPt (toModulusDensitySpace (γ := γ) x)
        (Filter.principal (toModulusDensitySpace (γ := γ) '' A)) →
      0 < Filter.limsup (fun α : ℝ ↦
        γ ((volume (Ioo (x - α) (x + α) ∩ (A \ {x}))).toReal) / γ (2 * α)) (𝓝[>] 0)) := by
  intro h
  obtain ⟨A, hacc, hsup⟩ := exists_accPt_modulusDensitySpace_limsup_eq_zero
  have hpos := h logModulus A 0 hacc
  linarith

end Papers.arxiv_2604_13626
