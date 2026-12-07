module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawyer Jack Robertson, "Mixing Times of
   Switch Chains via High-Dimensional Expansion", arXiv:2610.09506 (v1),
   https://arxiv.org/abs/2610.09506v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09506.LiftedPairingWalk

/-!
# Relative Entropy Bounds and Mixing Times of Simplicial Switch Chains

This module proves the relative-entropy decay and total variation mixing time bounds for the
two-edge simplicial switch chain $\mathbf{P}_2$ from `v4.tex` (`arXiv:2610.09506v1`).

## Main declarations

- `Papers.arxiv_2610_09506.relEntropy_extLiftedWalk_le`,
  `Papers.arxiv_2610_09506.relEntropy_extLiftedWalk_pow_le`,
  `Papers.arxiv_2610_09506.two_edge_entropy_bound`.
- `Papers.arxiv_2610_09506.two_edge_mixing`,
  `Papers.arxiv_2610_09506.intro_salez_sharp_switch_mixing`.

## Source correspondence

- `v4.tex` (`arXiv:2610.09506v1`):
  - `\label{prop:two-edge-entropy-bound}`,
    `\label{eq:pairing-path-kl}`:
    `relEntropy_extLiftedWalk_le`, `relEntropy_extLiftedWalk_pow_le`, `two_edge_entropy_bound`.
  - `\label{thm:two-edge-mixing}`: `two_edge_mixing`.
  - `\label{cor:intro-salez-sharp-switch-mixing}`: `intro_salez_sharp_switch_mixing`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix ENNReal
open Finset ProbabilityTheory

namespace Papers.arxiv_2610_09506

/-! ### 1. One-Step and Path KL Bounds for $\widehat{\mathbf{P}}$ vs $\mathbf{K}$ -/

section LiftedWalkKL
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma extLiftedWalk_term_kl_le {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    (hm : 2 ≤ edgeCount d) (X : ValidPairing d ∅) (Y : Pairing (Stub d ∅)) :
    let m := edgeCount d
    extLiftedWalk d X.1 Y *
      Real.log (extLiftedWalk d X.1 Y / pairingResampleKernel (Stub d ∅) X.1 Y) ≤
    if IsValidPairing d ∅ Y then
      ∑ U ∈ powersetCard (m - 2) X.1.pairs,
        if U ⊆ Y.pairs then
          (1 / ((Nat.choose m 2 : ℝ) * (validSupersetCount d U : ℝ))) *
            Real.log (3 / (validSupersetCount d U : ℝ))
        else 0
    else 0 := by
  intro m
  have hP_stoch := isStochasticMatrix_extLiftedWalk hd hm
  have hch_pos : 0 < (Nat.choose m 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hempty : (∅ : Finset (Sym2 V)) ∈ (switchComplex d).level (m - m) := by simp
  have hS : Fintype.card (Stub d ∅) = 2 * m := card_stub hd le_rfl hempty
  by_cases hpos : 0 < extLiftedWalk d X.1 Y
  · have hY_val : IsValidPairing d ∅ Y := by
      by_contra hnot
      have h0 : extLiftedWalk d X.1 Y = 0 := by
        rw [extLiftedWalk_apply, ite_eq_left X.2, ite_eq_right hnot]
      linarith
    rw [ite_eq_left hY_val]
    let TU := (powersetCard (m - 2) X.1.pairs).filter (fun U ↦ U ⊆ Y.pairs)
    have hP_sum : extLiftedWalk d X.1 Y =
        ∑ U ∈ TU, (1 / ((Nat.choose m 2 : ℝ) * (validSupersetCount d U : ℝ))) := by
      rw [extLiftedWalk_apply, ite_eq_left X.2, ite_eq_left hY_val]
      change (1 / (Nat.choose m 2 : ℝ)) *
          (∑ U ∈ powersetCard (m - 2) X.1.pairs,
            if U ⊆ Y.pairs then 1 / (validSupersetCount d U : ℝ) else 0) = _
      rw [mul_sum]
      simp only [mul_ite, mul_zero]
      rw [← sum_filter]
      exact sum_congr rfl fun U _ ↦ one_div_mul_one_div _ _
    have hK_sum : pairingResampleKernel (Stub d ∅) X.1 Y =
        ∑ U ∈ TU, (1 / ((Nat.choose m 2 : ℝ) * 3)) := by
      rw [pairingResampleKernel_apply, show Fintype.card (Stub d ∅) / 2 = m by omega, mul_sum]
      simp only [mul_ite, mul_zero]
      rw [← sum_filter]
      exact sum_congr rfl fun U _ ↦ by ring
    have ha_pos : ∀ U ∈ TU,
        0 < (1 / ((Nat.choose m 2 : ℝ) * (validSupersetCount d U : ℝ))) := fun U hU ↦ by
      have hc := (validSupersetCount_bounds hd hm X (mem_filter.mp hU).1).1
      have hc_pos : 0 < (validSupersetCount d U : ℝ) := Nat.cast_pos.mpr hc
      positivity
    have hb_pos : ∀ U ∈ TU, 0 < (1 / ((Nat.choose m 2 : ℝ) * 3)) := fun _ _ ↦ by positivity
    have hls := finset_log_sum_inequality TU ha_pos hb_pos
    rw [← hP_sum, ← hK_sum] at hls
    refine hls.trans_eq ?_
    rw [← sum_filter]
    refine sum_congr rfl fun U hU ↦ ?_
    have hc := (validSupersetCount_bounds hd hm X (mem_filter.mp hU).1).1
    have hc_pos : 0 < (validSupersetCount d U : ℝ) := Nat.cast_pos.mpr hc
    congr 2
    field_simp [hch_pos.ne', hc_pos.ne']
  · have h0 : extLiftedWalk d X.1 Y = 0 :=
      le_antisymm (not_lt.mp hpos) (hP_stoch.nonneg X.1 Y)
    rw [h0, zero_mul]
    by_cases hY_val : IsValidPairing d ∅ Y
    · rw [ite_eq_left hY_val]
      refine sum_nonneg fun U hU ↦ ?_
      by_cases hUY : U ⊆ Y.pairs
      · rw [ite_eq_left hUY]
        obtain ⟨hc1, hc3⟩ := validSupersetCount_bounds hd hm X hU
        have hc_pos : 0 < (validSupersetCount d U : ℝ) := Nat.cast_pos.mpr hc1
        have hge1 : 1 ≤ 3 / (validSupersetCount d U : ℝ) :=
          (one_le_div hc_pos).mpr (by exact_mod_cast hc3)
        exact mul_nonneg (by positivity) (Real.log_nonneg hge1)
      · rw [ite_eq_right hUY]
    · rw [ite_eq_right hY_val]

/-- One-step KL divergence bound between `extLiftedWalk d` and `pairingResampleKernel`:
$$D(\widehat{\mathbf{P}}(Z, \cdot) \,\Vert\, \mathbf{K}(Z, \cdot)) \le \frac{24 \Delta^2}{m}.$$ -/
theorem relEntropy_extLiftedWalk_le {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    (hm : 2 ≤ edgeCount d) (Z : Pairing (Stub d ∅)) :
    relEntropy (extLiftedWalk d Z) (pairingResampleKernel (Stub d ∅) Z) ≤
      ENNReal.ofReal (24 * (maxDegree d : ℝ) ^ 2 / (edgeCount d : ℝ)) := by
  let m := edgeCount d
  have hempty : (∅ : Finset (Sym2 V)) ∈ (switchComplex d).level (m - m) := by simp
  have hS : Fintype.card (Stub d ∅) = 2 * m := card_stub hd le_rfl hempty
  have hK_stoch := isStochasticMatrix_pairingResampleKernel hm hS
  have hch_pos : 0 < (Nat.choose m 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  by_cases hZ : IsValidPairing d ∅ Z
  · let X : ValidPairing d ∅ := ⟨Z, hZ⟩
    have hac : ∀ Y : Pairing (Stub d ∅),
        0 < extLiftedWalk d Z Y → 0 < pairingResampleKernel (Stub d ∅) Z Y := by
      intro Y hpos
      rw [extLiftedWalk_apply, ite_eq_left hZ] at hpos
      by_cases hY : IsValidPairing d ∅ Y
      · rw [ite_eq_left hY] at hpos
        change 0 < (1 / (Nat.choose m 2 : ℝ)) *
          ∑ U ∈ powersetCard (m - 2) Z.pairs,
            if U ⊆ Y.pairs then 1 / (validSupersetCount d U : ℝ) else 0 at hpos
        obtain ⟨U, hU, hU_pos⟩ : ∃ U ∈ powersetCard (m - 2) Z.pairs,
            0 < (if U ⊆ Y.pairs then 1 / (validSupersetCount d U : ℝ) else 0) := by
          by_contra hall; push Not at hall
          have hle0 := mul_nonpos_of_nonneg_of_nonpos
            (by positivity : 0 ≤ 1 / (Nat.choose m 2 : ℝ)) (sum_nonpos hall)
          linarith
        have hUY : U ⊆ Y.pairs := by by_contra hnot; simp [hnot] at hU_pos
        rw [pairingResampleKernel_apply, show Fintype.card (Stub d ∅) / 2 = m by omega]
        exact mul_pos (by positivity) (sum_pos' (fun _ _ ↦ by split_ifs <;> norm_num)
          ⟨U, hU, by simp [hUY]⟩)
      · rw [ite_eq_right hY] at hpos; linarith
    rw [relEntropy_of_ac hac]
    refine ENNReal.ofReal_le_ofReal ?_
    have hswap :
        (∑ Y : Pairing (Stub d ∅),
          if IsValidPairing d ∅ Y then
            ∑ U ∈ powersetCard (m - 2) Z.pairs,
              if U ⊆ Y.pairs then
                (1 / ((Nat.choose m 2 : ℝ) * (validSupersetCount d U : ℝ))) *
                  Real.log (3 / (validSupersetCount d U : ℝ))
              else 0
          else 0) =
        (1 / (Nat.choose m 2 : ℝ)) *
          ∑ U ∈ powersetCard (m - 2) Z.pairs, Real.log (3 / (validSupersetCount d U : ℝ)) := by
      rw [← sum_filter, sum_comm, mul_sum]
      refine sum_congr rfl fun U hU ↦ ?_
      have hc1 := (validSupersetCount_bounds hd hm X hU).1
      have hc_pos : 0 < (validSupersetCount d U : ℝ) := Nat.cast_pos.mpr hc1
      rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul]
      have hcard_eq :
          (univ.filter (fun Y : Pairing (Stub d ∅) ↦
            IsValidPairing d ∅ Y ∧ U ⊆ Y.pairs)).card = validSupersetCount d U := by
        rw [validSupersetCount_def]; congr 1; ext Y; simp [and_comm]
      rw [hcard_eq]
      field_simp [hch_pos.ne', hc_pos.ne']
    have hlog_sub : ∀ U ∈ powersetCard (m - 2) Z.pairs,
        Real.log (3 / (validSupersetCount d U : ℝ)) ≤ 3 - (validSupersetCount d U : ℝ) :=
      fun U hU ↦ by
        obtain ⟨hc1, hc3⟩ := validSupersetCount_bounds hd hm X hU
        let u : ℝ := (validSupersetCount d U : ℝ)
        have hu1 : (1 : ℝ) ≤ u := Nat.one_le_cast.mpr hc1
        have hu3 : u ≤ 3 := by
          change (validSupersetCount d U : ℝ) ≤ (3 : ℕ)
          exact Nat.cast_le.mpr hc3
        have hu_pos : 0 < u := by linarith
        have hdiv_pos : 0 < 3 / u := div_pos (by norm_num) hu_pos
        have h1 := Real.log_le_sub_one_of_pos hdiv_pos
        have h2 : 3 / u - 1 ≤ 3 - u := by
          rw [sub_le_iff_le_add, div_le_iff₀ hu_pos]; nlinarith
        exact h1.trans h2
    have hinv_id :
        (1 / (Nat.choose m 2 : ℝ)) *
          (∑ U ∈ powersetCard (m - 2) Z.pairs, (3 - (validSupersetCount d U : ℝ))) =
        3 * ∑ Y ∈ univ.filter (fun Y : Pairing (Stub d ∅) ↦ ¬ IsValidPairing d ∅ Y),
          pairingResampleKernel (Stub d ∅) Z Y := by
      have hU_inv : ∀ U ∈ powersetCard (m - 2) Z.pairs,
          3 - (validSupersetCount d U : ℝ) =
            ∑ Y ∈ univ.filter (fun Y : Pairing (Stub d ∅) ↦ ¬ IsValidPairing d ∅ Y),
              if U ⊆ Y.pairs then (1 : ℝ) else 0 := fun U hU ↦ by
        have h3 := card_pairings_superset_eq_three hm hS Z hU
        have hpart :
            (univ.filter (fun Y : Pairing (Stub d ∅) ↦ U ⊆ Y.pairs)).card =
              validSupersetCount d U +
                (univ.filter (fun Y : Pairing (Stub d ∅) ↦
                  U ⊆ Y.pairs ∧ ¬ IsValidPairing d ∅ Y)).card := by
          rw [validSupersetCount_def, ← card_union_of_disjoint
            (disjoint_left.mpr fun Y h1 h2 ↦ (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2)]
          congr 1; ext Y; simp only [mem_filter, mem_univ, true_and, mem_union]; tauto
        rw [h3] at hpart
        rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_one]
        have hbad_eq :
            (univ.filter (fun Y : Pairing (Stub d ∅) ↦
              ¬ IsValidPairing d ∅ Y ∧ U ⊆ Y.pairs)).card =
            3 - validSupersetCount d U := by
          have heq_s : univ.filter (fun Y : Pairing (Stub d ∅) ↦
              ¬ IsValidPairing d ∅ Y ∧ U ⊆ Y.pairs) =
              univ.filter (fun Y : Pairing (Stub d ∅) ↦
                U ⊆ Y.pairs ∧ ¬ IsValidPairing d ∅ Y) := by
            ext Y; simp [and_comm]
          rw [heq_s]; omega
        rw [hbad_eq, Nat.cast_sub (validSupersetCount_bounds hd hm X hU).2]
        norm_num
      rw [sum_congr rfl hU_inv, sum_comm, mul_sum, mul_sum]
      refine sum_congr rfl fun Y _ ↦ ?_
      rw [pairingResampleKernel_apply, show Fintype.card (Stub d ∅) / 2 = m by omega]
      ring
    calc (∑ Y : Pairing (Stub d ∅),
          extLiftedWalk d Z Y *
            Real.log (extLiftedWalk d Z Y / pairingResampleKernel (Stub d ∅) Z Y))
        ≤ _ := sum_le_sum fun Y _ ↦ extLiftedWalk_term_kl_le hd hm X Y
      _ = (1 / (Nat.choose m 2 : ℝ)) *
            ∑ U ∈ powersetCard (m - 2) Z.pairs, Real.log (3 / (validSupersetCount d U : ℝ)) :=
          hswap
      _ ≤ (1 / (Nat.choose m 2 : ℝ)) *
            ∑ U ∈ powersetCard (m - 2) Z.pairs, (3 - (validSupersetCount d U : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hlog_sub) (by positivity)
      _ = 3 * ∑ Y ∈ univ.filter (fun Y : Pairing (Stub d ∅) ↦ ¬ IsValidPairing d ∅ Y),
            pairingResampleKernel (Stub d ∅) Z Y := hinv_id
      _ ≤ 3 * (8 * (maxDegree d : ℝ) ^ 2 / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left (invalid_pairingResample_mass_le hd hm X) (by norm_num)
      _ = 24 * (maxDegree d : ℝ) ^ 2 / (m : ℝ) := by ring
  · have heq_row : extLiftedWalk d Z = pairingResampleKernel (Stub d ∅) Z := by
      ext Y; rw [extLiftedWalk_apply, ite_eq_right hZ]
    rw [heq_row, (relEntropy_eq_zero_iff ⟨hK_stoch.nonneg Z, hK_stoch.row_sum Z⟩
      ⟨hK_stoch.nonneg Z, hK_stoch.row_sum Z⟩).mpr rfl]
    exact zero_le

/-- Iterated path KL bound:
$$D(\widehat{\mathbf{P}}^s(Z, \cdot) \,\Vert\, \mathbf{K}^s(Z, \cdot)) \le
s \cdot \frac{24 \Delta^2}{m}.$$ -/
theorem relEntropy_extLiftedWalk_pow_le {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    (hm : 2 ≤ edgeCount d) (Z : Pairing (Stub d ∅)) (s : ℕ) :
    relEntropy ((extLiftedWalk d ^ s) Z) ((pairingResampleKernel (Stub d ∅) ^ s) Z) ≤
      ENNReal.ofReal ((s : ℝ) * (24 * (maxDegree d : ℝ) ^ 2 / (edgeCount d : ℝ))) := by
  let m := edgeCount d
  have hempty : (∅ : Finset (Sym2 V)) ∈ (switchComplex d).level (m - m) := by simp
  have hS : Fintype.card (Stub d ∅) = 2 * m := card_stub hd le_rfl hempty
  have hK_stoch := isStochasticMatrix_pairingResampleKernel hm hS
  have hP_stoch := isStochasticMatrix_extLiftedWalk hd hm
  let B : ℝ := 24 * (maxDegree d : ℝ) ^ 2 / (m : ℝ)
  have hB_nn : 0 ≤ B := by positivity
  induction s with
  | zero =>
    have h0 : IsProbDist ((extLiftedWalk d ^ 0) Z) :=
      ⟨(hP_stoch.pow 0).nonneg Z, (hP_stoch.pow 0).row_sum Z⟩
    simp only [pow_zero] at h0 ⊢
    rw [(relEntropy_eq_zero_iff h0 h0).mpr rfl]
    simp
  | succ s ih =>
    have hμ : IsProbDist ((extLiftedWalk d ^ s) Z) :=
      ⟨(hP_stoch.pow s).nonneg Z, (hP_stoch.pow s).row_sum Z⟩
    have hν : IsProbDist ((pairingResampleKernel (Stub d ∅) ^ s) Z) :=
      ⟨(hK_stoch.pow s).nonneg Z, (hK_stoch.pow s).row_sum Z⟩
    have hp1 : (extLiftedWalk d ^ (s + 1)) Z = ((extLiftedWalk d ^ s) Z) ᵥ* extLiftedWalk d := by
      ext Y; simp [pow_succ, Matrix.mul_apply, Matrix.vecMul, dotProduct]
    have hk1 : (pairingResampleKernel (Stub d ∅) ^ (s + 1)) Z =
        ((pairingResampleKernel (Stub d ∅) ^ s) Z) ᵥ* pairingResampleKernel (Stub d ∅) := by
      ext Y; simp [pow_succ, Matrix.mul_apply, Matrix.vecMul, dotProduct]
    rw [hp1, hk1]
    refine (entropy_chain_rule hP_stoch hK_stoch hμ hν).trans ?_
    let pRow : Pairing (Stub d ∅) → ℝ := fun W ↦ (extLiftedWalk d ^ s) Z W
    have hpRow_nn : ∀ W ∈ (univ : Finset (Pairing (Stub d ∅))), 0 ≤ pRow W :=
      fun W _ ↦ hμ.nonneg W
    have hpRow_sum : ∑ W : Pairing (Stub d ∅), pRow W = 1 := hμ.sum_eq_one
    have hstep_sum :
        (∑ W : Pairing (Stub d ∅),
          ENNReal.ofReal ((extLiftedWalk d ^ s) Z W) *
            relEntropy (extLiftedWalk d W) (pairingResampleKernel (Stub d ∅) W)) ≤
        ENNReal.ofReal B := by
      calc (∑ W : Pairing (Stub d ∅),
            ENNReal.ofReal (pRow W) *
              relEntropy (extLiftedWalk d W) (pairingResampleKernel (Stub d ∅) W))
          ≤ ∑ W : Pairing (Stub d ∅),
              ENNReal.ofReal (pRow W) * ENNReal.ofReal B :=
            sum_le_sum fun W _ ↦ mul_le_mul_of_nonneg_left (relEntropy_extLiftedWalk_le hd hm W)
              zero_le
        _ = (∑ W : Pairing (Stub d ∅), ENNReal.ofReal (pRow W)) * ENNReal.ofReal B :=
            (sum_mul _ _ _).symm
        _ = ENNReal.ofReal 1 * ENNReal.ofReal B := by
            rw [← ENNReal.ofReal_sum_of_nonneg hpRow_nn, hpRow_sum]
        _ = ENNReal.ofReal B := by simp
    calc relEntropy ((extLiftedWalk d ^ s) Z) ((pairingResampleKernel (Stub d ∅) ^ s) Z) +
          ∑ W : Pairing (Stub d ∅),
            ENNReal.ofReal ((extLiftedWalk d ^ s) Z W) *
              relEntropy (extLiftedWalk d W) (pairingResampleKernel (Stub d ∅) W)
        ≤ ENNReal.ofReal ((s : ℝ) * B) + ENNReal.ofReal B := add_le_add ih hstep_sum
      _ = ENNReal.ofReal (((s + 1 : ℕ) : ℝ) * B) := by
          rw [← ENNReal.ofReal_add (by positivity) hB_nn]
          congr 1; push_cast; ring

end LiftedWalkKL

/-! ### 2. Relative-Entropy Decay and Mixing Time of $\mathbf{P}_2$ -/

section SimplicialEntropyAndMixing

/-- Projection contraction $D(\mathbf{P}_2^s(\Phi(X), \cdot) \,\Vert\, \pi_m) \le
D(\widehat{\mathbf{P}}^s(X, \cdot) \,\Vert\, \pi_{\mathcal{P}})$. -/
private theorem relEntropy_downUpWalk_le_extLiftedWalk {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (hd : SimpleGraph.IsGraphical d) (hm : 2 ≤ edgeCount d)
    (X : ValidPairing d ∅) {σ : (switchComplex d).Level (edgeCount d)}
    (hX_proj : projPairing X.1 = σ.1) (s : ℕ) :
    relEntropy (((switchComplex d).downUpWalk (edgeCount d) 2 ^ s) σ)
      ((switchComplex d).faceProb (edgeCount d) (edgeCount d)) ≤
      relEntropy ((extLiftedWalk d ^ s) X.1) (Pairing.uniformProb (Stub d ∅)) := by
  let m := edgeCount d
  have hempty : (∅ : Finset (Sym2 V)) ∈ (switchComplex d).level (m - m) := by simp
  have hne_Q : Nonempty (ValidPairing d ∅) := validPairing_nonempty hd le_rfl hempty
  have hne_P : Nonempty (Pairing (Stub d ∅)) := ⟨X.1⟩
  let Φ₀ : ValidPairing d ∅ → (switchComplex d).Level m := projToTop hd
  have hΦ₀_X : Φ₀ X = σ := Subtype.ext ((projToTop_coe hd X).trans hX_proj)
  obtain ⟨hsupp_s, hfib_s⟩ := pow_extLiftedWalk_fiber hd hm X s
  let μQ : ValidPairing d ∅ → ℝ := fun Y ↦ (extLiftedWalk d ^ s) X.1 Y.1
  have hP_stoch := isStochasticMatrix_extLiftedWalk hd hm
  have hμQ_prob : IsProbDist μQ := by
    refine ⟨fun Y ↦ (hP_stoch.pow s).nonneg X.1 Y.1, ?_⟩
    have hsum1 := (hP_stoch.pow s).row_sum X.1
    rw [← sum_subset (subset_univ (univ.filter (IsValidPairing d ∅)))
      (fun Y _ hnot ↦ hsupp_s Y (fun hv ↦ hnot (mem_filter.mpr ⟨mem_univ _, hv⟩)))] at hsum1
    rw [← hsum1]
    exact sum_bij (fun Y _ ↦ Y.1) (fun Y _ ↦ mem_filter.mpr ⟨mem_univ _, Y.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun Y hY ↦ ⟨⟨Y, (mem_filter.mp hY).2⟩, mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have hpush_μQ : pushforwardProb Φ₀ μQ = ((switchComplex d).downUpWalk m 2 ^ s) σ := by
    ext τ
    rw [pushforwardProb_apply, ← hΦ₀_X, ← hfib_s τ]
    exact sum_bij (fun Y _ ↦ Y.1)
      (fun Y hY ↦ mem_filter.mpr ⟨mem_univ _, Y.2,
        (projToTop_coe hd Y).symm.trans (congrArg Subtype.val (mem_filter.mp hY).2)⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun Y hY ↦ ⟨⟨Y, (mem_filter.mp hY).2.1⟩,
        mem_filter.mpr ⟨mem_univ _, Subtype.ext
          ((projToTop_coe hd ⟨Y, (mem_filter.mp hY).2.1⟩).trans (mem_filter.mp hY).2.2)⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hpush_πQ : pushforwardProb Φ₀ (validPairingProb d ∅) = (switchComplex d).faceProb m m := by
    ext τ
    rw [pushforwardProb_apply]
    let ind : ((switchComplex d).link ∅).Level m → ℝ := fun η ↦ if η.1 = τ.1 then 1 else 0
    have hexp := probExpect_projPairing hd le_rfl hempty ind
    have hl : probExpect (validPairingProb d ∅)
        (fun Z ↦ ind ⟨projPairing Z.1, projPairing_mem_link_level hd le_rfl hempty Z.2⟩) =
        ∑ Z ∈ univ.filter (fun Z : ValidPairing d ∅ ↦ Φ₀ Z = τ), validPairingProb d ∅ Z := by
      rw [probExpect_def]
      simp_rw [show ∀ Z : ValidPairing d ∅,
        ind ⟨projPairing Z.1, projPairing_mem_link_level hd le_rfl hempty Z.2⟩ =
          if Φ₀ Z = τ then 1 else 0 from fun Z ↦ by simp [ind, Φ₀, projToTop_coe, Subtype.ext_iff]]
      simp only [mul_ite, mul_one, mul_zero]
      rw [← sum_filter]
    have hr_eq : probExpect (((switchComplex d).link ∅).faceProb m m) ind =
        (switchComplex d).faceProb m m τ := by
      let τ_l : ((switchComplex d).link ∅).Level m :=
        ⟨τ.1, by let t0 := τ.1; have ht : t0 ∈ (switchComplex d).level m := τ.2
                 rwa [SimplicialComplex.link_empty]⟩
      rw [probExpect_def, sum_eq_single τ_l]
      · have hc : (((switchComplex d).link ∅).level m).card = ((switchComplex d).level m).card := by
          rw [SimplicialComplex.link_empty]
        simp only [ind, τ_l, ↓reduceIte, mul_one, SimplicialComplex.faceProb_top, hc]
      · intro η _ hne
        have hne_val : η.1 ≠ τ.1 := fun h ↦ hne (Subtype.ext h)
        simp [ind, hne_val]
      · intro habs; exact absurd (mem_univ τ_l) habs
    rw [← hl, hexp, hr_eq]
  have hπQ_pos : ∀ Y : ValidPairing d ∅, 0 < validPairingProb d ∅ Y := fun Y ↦ by
    rw [validPairingProb_apply]
    exact div_pos one_pos (Nat.cast_pos.mpr Fintype.card_pos)
  have hπP_pos : ∀ Y : Pairing (Stub d ∅), 0 < Pairing.uniformProb (Stub d ∅) Y := fun Y ↦ by
    rw [Pairing.uniformProb_apply]
    exact div_pos one_pos (Nat.cast_pos.mpr Fintype.card_pos)
  have hdp := relEntropy_pushforward_le Φ₀ hμQ_prob isProbDist_validPairingProb
    (fun Y _ ↦ hπQ_pos Y)
  rw [hpush_μQ, hpush_πQ] at hdp
  refine hdp.trans ?_
  rw [relEntropy_of_ac (fun Y _ ↦ hπQ_pos Y), relEntropy_of_ac (fun Y _ ↦ hπP_pos Y)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hrhs_sub :
      (∑ Y : Pairing (Stub d ∅),
        (extLiftedWalk d ^ s) X.1 Y *
          Real.log ((extLiftedWalk d ^ s) X.1 Y / Pairing.uniformProb (Stub d ∅) Y)) =
      ∑ Y : ValidPairing d ∅,
        μQ Y * Real.log (μQ Y / Pairing.uniformProb (Stub d ∅) Y.1) := by
    rw [← sum_subset (subset_univ (univ.filter (IsValidPairing d ∅)))
      (fun Y _ hnot ↦ by
        rw [hsupp_s Y (fun hv ↦ hnot (mem_filter.mpr ⟨mem_univ _, hv⟩)), zero_mul])]
    exact sum_bij (fun Y hY ↦ ⟨Y, (mem_filter.mp hY).2⟩) (fun _ _ ↦ mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
      (fun W _ ↦ ⟨W.1, mem_filter.mpr ⟨mem_univ _, W.2⟩, rfl⟩) (fun _ _ ↦ rfl)
  rw [hrhs_sub]
  refine sum_le_sum fun Y _ ↦ ?_
  by_cases hpos : 0 < μQ Y
  · refine mul_le_mul_of_nonneg_left ?_ hpos.le
    have hcard_le : (Fintype.card (ValidPairing d ∅) : ℝ) ≤
        (Fintype.card (Pairing (Stub d ∅)) : ℝ) := by exact_mod_cast Fintype.card_subtype_le _
    have hQ_pos : 0 < (Fintype.card (ValidPairing d ∅) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [validPairingProb_apply, Pairing.uniformProb_apply, one_div, div_inv_eq_mul,
      one_div, div_inv_eq_mul]
    exact Real.log_le_log (mul_pos hpos hQ_pos) (mul_le_mul_of_nonneg_left hcard_le hpos.le)
  · have h0 : μQ Y = 0 := le_antisymm (not_lt.mp hpos) (hμQ_prob.nonneg Y)
    rw [h0]; simp

/-- Relative-entropy bound for the two-edge simplicial switch chain $\mathbf{P}_2$:
for every graphical degree sequence $\mathbf{d}$ with $m \ge 2$, every integer
$r \ge 3 m \log(2m)$, and every realization $\sigma \in \mathcal{R}_{\mathbf{d}}(m)$,
$$D(\mathbf{P}_2^r(\sigma, \cdot) \,\Vert\, \pi_m) \le 193 \Delta^2 \log(2m).$$ -/
theorem two_edge_entropy_bound {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    (hm : 2 ≤ edgeCount d) {r : ℕ}
    (hr : 3 * (edgeCount d : ℝ) * Real.log (2 * (edgeCount d : ℝ)) ≤ (r : ℝ))
    (σ : (switchComplex d).Level (edgeCount d)) :
    relEntropy (((switchComplex d).downUpWalk (edgeCount d) 2 ^ r) σ)
      ((switchComplex d).faceProb (edgeCount d) (edgeCount d)) ≤
      ENNReal.ofReal (193 * (maxDegree d : ℝ) ^ 2 * Real.log (2 * (edgeCount d : ℝ))) := by
  have hpure := isPureOfDim_switchComplex hd
  let m := edgeCount d
  have hch_pos : 0 < (Nat.choose m 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hempty : (∅ : Finset (Sym2 V)) ∈ (switchComplex d).level (m - m) := by simp
  have hS : Fintype.card (Stub d ∅) = 2 * m := card_stub hd le_rfl hempty
  have hΔ : 1 ≤ maxDegree d := one_le_maxDegree_of_edgeCount_pos (by omega)
  let σ_link : ((switchComplex d).link ∅).Level m :=
    ⟨σ.1, by
      let s0 := σ.1
      have hs : s0 ∈ (switchComplex d).level m := σ.2
      rwa [SimplicialComplex.link_empty]⟩
  have hX_exists : ∃ X : ValidPairing d ∅, projPairing X.1 = σ.1 := by
    have hpos : 0 < (univ.filter (fun X : ValidPairing d ∅ ↦ projPairing X.1 = σ_link.1)).card := by
      rw [card_validPairing_fiber hd le_rfl hempty σ_link]
      exact prod_pos fun v _ ↦ Nat.factorial_pos _
    obtain ⟨X, hX⟩ := card_pos.mp hpos
    exact ⟨X, (mem_filter.mp hX).2⟩
  obtain ⟨X, hX_proj⟩ := hX_exists
  have hne_P : Nonempty (Pairing (Stub d ∅)) := ⟨X.1⟩
  let r₀ : ℕ := Nat.ceil (3 * (m : ℝ) * Real.log (2 * (m : ℝ)))
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 := Real.add_one_le_exp (- (1 / 2 : ℝ))
      have hprod : Real.exp (- (1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 := by
        rw [← Real.exp_add]; norm_num
      linarith [mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le]
    have hl := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at hl
  have hlog4 : (1 : ℝ) ≤ Real.log (2 * (m : ℝ)) := by
    have h4 : (4 : ℝ) ≤ 2 * (m : ℝ) := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have h4_eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]; ring
    linarith [Real.log_le_log (by norm_num) h4]
  have hr₀_ge : 3 * (m : ℝ) * Real.log (2 * (m : ℝ)) ≤ (r₀ : ℝ) := Nat.le_ceil _
  have hr₀_le : (r₀ : ℝ) ≤ 4 * (m : ℝ) * Real.log (2 * (m : ℝ)) := by
    have hlt := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * (m : ℝ) * Real.log (2 * (m : ℝ)))).le
    have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hr₀_le_r : r₀ ≤ r := Nat.ceil_le.mpr hr
  have hP_stoch := isStochasticMatrix_extLiftedWalk hd hm
  have hK_stoch := isStochasticMatrix_pairingResampleKernel hm hS
  have hac_pow : ∀ (s : ℕ) (Z Y : Pairing (Stub d ∅)),
      0 < (extLiftedWalk d ^ s) Z Y → 0 < (pairingResampleKernel (Stub d ∅) ^ s) Z Y := by
    intro s; induction s with
    | zero => intro Z Y h; simpa using h
    | succ s ih =>
      intro Z Y h
      rw [pow_succ, Matrix.mul_apply] at h ⊢
      obtain ⟨W, _, hW_pos⟩ : ∃ W ∈ univ,
          0 < (extLiftedWalk d ^ s) Z W * extLiftedWalk d W Y := by
        by_contra hall; push Not at hall; linarith [sum_nonpos hall]
      have h1 : 0 < (extLiftedWalk d ^ s) Z W := pos_of_mul_pos_left hW_pos (hP_stoch.nonneg W Y)
      have h2 : 0 < extLiftedWalk d W Y := pos_of_mul_pos_right hW_pos ((hP_stoch.pow s).nonneg Z W)
      have hk2 : 0 < pairingResampleKernel (Stub d ∅) W Y := by
        by_cases hW : IsValidPairing d ∅ W
        · rw [extLiftedWalk_apply, ite_eq_left hW] at h2
          by_cases hY : IsValidPairing d ∅ Y
          · rw [ite_eq_left hY] at h2
            change 0 < (1 / (Nat.choose m 2 : ℝ)) *
              ∑ U ∈ powersetCard (m - 2) W.pairs,
                if U ⊆ Y.pairs then 1 / (validSupersetCount d U : ℝ) else 0 at h2
            obtain ⟨U, hU, hUp⟩ : ∃ U ∈ powersetCard (m - 2) W.pairs,
                0 < (if U ⊆ Y.pairs then 1 / (validSupersetCount d U : ℝ) else 0) := by
              by_contra hall; push Not at hall
              have hle0 := mul_nonpos_of_nonneg_of_nonpos
                (by positivity : 0 ≤ 1 / (Nat.choose m 2 : ℝ)) (sum_nonpos hall)
              linarith
            have hUY : U ⊆ Y.pairs := by by_contra hn; simp [hn] at hUp
            rw [pairingResampleKernel_apply, show Fintype.card (Stub d ∅) / 2 = m by omega]
            exact mul_pos (by positivity) (sum_pos' (fun _ _ ↦ by split_ifs <;> norm_num)
              ⟨U, hU, by simp [hUY]⟩)
          · rw [ite_eq_right hY] at h2; linarith
        · rwa [extLiftedWalk_apply, ite_eq_right hW] at h2
      exact sum_pos' (fun A _ ↦ mul_nonneg ((hK_stoch.pow s).nonneg Z A) (hK_stoch.nonneg A Y))
        ⟨W, mem_univ W, mul_pos (ih Z W h1) hk2⟩
  have hπP_pos : ∀ Y : Pairing (Stub d ∅), 0 < Pairing.uniformProb (Stub d ∅) Y := fun Y ↦ by
    rw [Pairing.uniformProb_apply]
    exact div_pos one_pos (Nat.cast_pos.mpr Fintype.card_pos)
  have hwti := weak_triangle_inequality
    ⟨(hP_stoch.pow r₀).nonneg X.1, (hP_stoch.pow r₀).row_sum X.1⟩
    ⟨(hK_stoch.pow r₀).nonneg X.1, (hK_stoch.pow r₀).row_sum X.1⟩
    Pairing.isProbDist_uniformProb hπP_pos (hac_pow r₀ X.1)
  have hl2_r₀ :
      weightedNormSq (Pairing.uniformProb (Stub d ∅))
        (fun Y ↦ (pairingResampleKernel (Stub d ∅) ^ r₀) X.1 Y /
          Pairing.uniformProb (Stub d ∅) Y - 1) ≤ 1 := by
    rw [← lazyPairingResampleKernel_one]
    exact lazyPairingResampleKernel_pow_l2_le_one hm hS one_pos le_rfl X.1 (by simpa using hr₀_ge)
  have hlog_l2 :
      Real.log (1 + weightedNormSq (Pairing.uniformProb (Stub d ∅))
        (fun Y ↦ (pairingResampleKernel (Stub d ∅) ^ r₀) X.1 Y /
          Pairing.uniformProb (Stub d ∅) Y - 1)) ≤ 1 := by
    have hnn := weightedNormSq_nonneg Pairing.isProbDist_uniformProb.nonneg
      (fun Y ↦ (pairingResampleKernel (Stub d ∅) ^ r₀) X.1 Y /
        Pairing.uniformProb (Stub d ∅) Y - 1)
    have hl2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (Real.log_le_log (by linarith) (by linarith)).trans hl2
  have hkl_r₀ := relEntropy_extLiftedWalk_pow_le hd hm X.1 r₀
  have hcomb_r₀ :
      relEntropy (((switchComplex d).downUpWalk m 2 ^ r₀) σ) ((switchComplex d).faceProb m m) ≤
        ENNReal.ofReal (193 * (maxDegree d : ℝ) ^ 2 * Real.log (2 * (m : ℝ))) := by
    refine (relEntropy_downUpWalk_le_extLiftedWalk hd hm X hX_proj r₀).trans (hwti.trans ?_)
    calc 2 * relEntropy ((extLiftedWalk d ^ r₀) X.1) ((pairingResampleKernel (Stub d ∅) ^ r₀) X.1) +
          ENNReal.ofReal (Real.log (1 + weightedNormSq (Pairing.uniformProb (Stub d ∅))
            (fun Y ↦ (pairingResampleKernel (Stub d ∅) ^ r₀) X.1 Y /
              Pairing.uniformProb (Stub d ∅) Y - 1)))
        ≤ ENNReal.ofReal 2 * ENNReal.ofReal
            ((r₀ : ℝ) * (24 * (maxDegree d : ℝ) ^ 2 / (m : ℝ))) + ENNReal.ofReal 1 := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
          exact add_le_add (mul_le_mul_of_nonneg_left hkl_r₀ zero_le)
            (ENNReal.ofReal_le_ofReal hlog_l2)
      _ = ENNReal.ofReal (2 * ((r₀ : ℝ) * (24 * (maxDegree d : ℝ) ^ 2 / (m : ℝ))) + 1) := by
          rw [← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) zero_le_one]
      _ ≤ ENNReal.ofReal (193 * (maxDegree d : ℝ) ^ 2 * Real.log (2 * (m : ℝ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hm_pos : 0 < (m : ℝ) := by positivity
          have h192 :
              2 * ((r₀ : ℝ) * (24 * (maxDegree d : ℝ) ^ 2 / (m : ℝ))) ≤
                192 * (maxDegree d : ℝ) ^ 2 * Real.log (2 * (m : ℝ)) := by
            calc 2 * ((r₀ : ℝ) * (24 * (maxDegree d : ℝ) ^ 2 / (m : ℝ)))
                = (48 * (maxDegree d : ℝ) ^ 2 / (m : ℝ)) * (r₀ : ℝ) := by ring
              _ ≤ (48 * (maxDegree d : ℝ) ^ 2 / (m : ℝ)) *
                    (4 * (m : ℝ) * Real.log (2 * (m : ℝ))) :=
                  mul_le_mul_of_nonneg_left hr₀_le (by positivity)
              _ = 192 * (maxDegree d : ℝ) ^ 2 * Real.log (2 * (m : ℝ)) := by
                  field_simp [hm_pos.ne']; ring
          have hΔ2 : (1 : ℝ) ≤ (maxDegree d : ℝ) ^ 2 := by
            have : 1 ≤ maxDegree d ^ 2 := one_le_pow₀ hΔ
            exact_mod_cast this
          nlinarith
  have hP2_stoch := (switchComplex d).isStochasticMatrix_downUpWalk hpure hm
  have hP2_stat := ((switchComplex d).isReversibleMeasure_downUpWalk m 2).isStationaryMeasure
    hP2_stoch
  have hπm_prob := (switchComplex d).isProbDist_faceProb hpure le_rfl
  exact (relEntropy_pow_antitone hP2_stoch hP2_stat hπm_prob σ hr₀_le_r).trans hcomb_r₀

/-- Total variation mixing time bound for the two-edge simplicial switch chain $\mathbf{P}_2$:
there exists an absolute constant $C > 0$ such that for any graphical degree sequence $\mathbf{d}$
with at least two realizations satisfying $m \ge C \Delta^8$,
$$t_{\mathrm{mix}}(\mathbf{P}_2, 1/4) \le C \Delta^2 m \log m.$$ -/
theorem two_edge_mixing.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {d : V → ℕ},
        HasTwoRealizations d →
        C * (maxDegree d : ℝ) ^ 8 ≤ (edgeCount d : ℝ) →
        ((tvMixingTime ((switchComplex d).downUpWalk (edgeCount d) 2)
          ((switchComplex d).faceProb (edgeCount d) (edgeCount d)) (1 / 4) : ℕ∞) : EReal) ≤
          ((C * (maxDegree d : ℝ) ^ 2 * (edgeCount d : ℝ) *
            Real.log (edgeCount d : ℝ) : ℝ) : EReal) := by
  obtain ⟨C₀, hC₀_pos, heig⟩ := two_edge_eigenvalue.{u}
  let C : ℝ := max (max C₀ 4) (2 * (4 + 780 * C₀))
  have hC_pos : 0 < C := lt_of_lt_of_le (lt_of_lt_of_le hC₀_pos (le_max_left _ _)) (le_max_left _ _)
  have hC_ge0 : C₀ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC_ge4 : 4 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC_ge_main : 2 * (4 + 780 * C₀) ≤ C := le_max_right _ _
  refine ⟨C, hC_pos, ?_⟩
  intro V instFV instDV d hd2 hmC
  have hd : SimpleGraph.IsGraphical d := (hasTwoRealizations_def d ▸ hd2).1
  let m := edgeCount d
  have hcard2 : 2 ≤ ((switchComplex d).level m).card :=
    (hasTwoRealizations_def d ▸ hd2).2
  have hnt : Nontrivial ((switchComplex d).Level (edgeCount d)) :=
    nontrivial_switchComplex_top_of_hasTwoRealizations hd2
  have hpure := isPureOfDim_switchComplex hd
  have hm_pos_nat : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    have hsub : ((switchComplex d).level m) ⊆ {∅} := fun τ hτ ↦
      mem_singleton.mpr
        (card_eq_zero.mp (hm_zero ▸ ((switchComplex d).mem_level_iff m τ).mp hτ |>.2))
    have hle1 : ((switchComplex d).level m).card ≤ 1 :=
      (card_le_card hsub).trans (card_singleton ∅).le
    omega
  have hΔ : 1 ≤ maxDegree d := one_le_maxDegree_of_edgeCount_pos hm_pos_nat
  have hm4 : 4 ≤ m := by
    have h1 : 1 ≤ maxDegree d ^ 8 := one_le_pow₀ hΔ
    have h1r : (1 : ℝ) ≤ (maxDegree d : ℝ) ^ 8 := by exact_mod_cast h1
    have hreal : (4 : ℝ) ≤ (m : ℝ) := by
      calc (4 : ℝ) ≤ C * 1 := by linarith
        _ ≤ C * (maxDegree d : ℝ) ^ 8 := mul_le_mul_of_nonneg_left h1r hC_pos.le
        _ ≤ (m : ℝ) := hmC
    exact_mod_cast hreal
  have hm2 : 2 ≤ m := by omega
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hm_C0 : C₀ * (maxDegree d : ℝ) ^ 8 ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_right hC_ge0 (by positivity)).trans hmC
  have heig_m := (heig hd2 hm_C0).2
  have hgap_ge : 1 / (C₀ * (m : ℝ)) ≤
      1 - ((switchComplex d).downUpWalk m 2).secondEigenvalue := by linarith
  have hgap_pos : 0 < 1 - ((switchComplex d).downUpWalk m 2).secondEigenvalue :=
    lt_of_lt_of_le (by positivity) hgap_ge
  have hP2_stoch := (switchComplex d).isStochasticMatrix_downUpWalk hpure hm2
  have hP2_rev := (switchComplex d).isReversibleMeasure_downUpWalk m 2
  have hπm_prob := (switchComplex d).isProbDist_faceProb hpure le_rfl
  have hπm_pos := (switchComplex d).faceProb_pos hpure le_rfl
  have hP2_psd := (switchComplex d).isPSDMarkov_downUpWalk hpure hm2
  have hP2_irr := isIrreducible_of_secondEigenvalue_lt_one hP2_stoch hP2_rev hπm_prob hπm_pos
    (by linarith)
  let r := Nat.ceil (3 * (m : ℝ) * Real.log (2 * (m : ℝ)))
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 := Real.add_one_le_exp (- (1 / 2 : ℝ))
      have hprod : Real.exp (- (1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 := by
        rw [← Real.exp_add]; norm_num
      linarith [mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le]
    have hl := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at hl
  have hlogm_ge : Real.log 2 ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hm2)
  have hlog2m_le : Real.log (2 * (m : ℝ)) ≤ 2 * Real.log (m : ℝ) := by
    rw [Real.log_mul two_ne_zero hm_pos.ne']; linarith
  have hlog2m_ge1 : (1 : ℝ) ≤ Real.log (2 * (m : ℝ)) := by
    have h4 : (4 : ℝ) ≤ 2 * (m : ℝ) := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have h4_eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]; ring
    linarith [Real.log_le_log (by norm_num) h4]
  have hr_ge : 3 * (m : ℝ) * Real.log (2 * (m : ℝ)) ≤ (r : ℝ) := Nat.le_ceil _
  have hr_le : (r : ℝ) ≤ 4 * (m : ℝ) * Real.log (2 * (m : ℝ)) := by
    have hlt := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * (m : ℝ) * Real.log (2 * (m : ℝ)))).le
    have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    nlinarith
  let K : ℝ := 193 * (maxDegree d : ℝ) ^ 2 * Real.log (2 * (m : ℝ))
  have hK_nn : 0 ≤ K := by positivity
  have hsalez := salez_entropy_gap hP2_stoch hP2_irr hP2_rev hπm_prob hP2_psd hK_nn
    (fun σ ↦ two_edge_entropy_bound hd hm2 hr_ge σ)
  refine hsalez.trans (EReal.coe_le_coe_iff.mpr ?_)
  have hΔ2_ge1 : (1 : ℝ) ≤ (maxDegree d : ℝ) ^ 2 := by
    have : 1 ≤ maxDegree d ^ 2 := one_le_pow₀ hΔ
    exact_mod_cast this
  have h4K1_le : 4 * (K + 1) ≤ 780 * (maxDegree d : ℝ) ^ 2 * Real.log (2 * (m : ℝ)) := by
    dsimp [K]; nlinarith
  have hfrac_le :
      4 * (K + 1) / (1 - ((switchComplex d).downUpWalk m 2).secondEigenvalue) ≤
        780 * C₀ * (maxDegree d : ℝ) ^ 2 * (m : ℝ) * Real.log (2 * (m : ℝ)) := by
    calc 4 * (K + 1) / (1 - ((switchComplex d).downUpWalk m 2).secondEigenvalue)
        ≤ (780 * (maxDegree d : ℝ) ^ 2 * Real.log (2 * (m : ℝ))) / (1 / (C₀ * (m : ℝ))) :=
          div_le_div₀ (by positivity) h4K1_le (by positivity) hgap_ge
      _ = 780 * C₀ * (maxDegree d : ℝ) ^ 2 * (m : ℝ) * Real.log (2 * (m : ℝ)) := by
          field_simp [hC₀_pos.ne', hm_pos.ne']
  have hsum_2m :
      (r : ℝ) + 4 * (K + 1) / (1 - ((switchComplex d).downUpWalk m 2).secondEigenvalue) ≤
        (4 + 780 * C₀) * (maxDegree d : ℝ) ^ 2 * (m : ℝ) * Real.log (2 * (m : ℝ)) := by
    have hr_Δ : (r : ℝ) ≤ 4 * (maxDegree d : ℝ) ^ 2 * (m : ℝ) * Real.log (2 * (m : ℝ)) := by
      nlinarith
    linarith
  calc (r : ℝ) + 4 * (K + 1) / (1 - ((switchComplex d).downUpWalk m 2).secondEigenvalue)
      ≤ (4 + 780 * C₀) * (maxDegree d : ℝ) ^ 2 * (m : ℝ) * Real.log (2 * (m : ℝ)) := hsum_2m
    _ ≤ (4 + 780 * C₀) * (maxDegree d : ℝ) ^ 2 * (m : ℝ) * (2 * Real.log (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog2m_le (by positivity)
    _ = (2 * (4 + 780 * C₀)) * ((maxDegree d : ℝ) ^ 2 * (m : ℝ) * Real.log (m : ℝ)) := by ring
    _ ≤ C * ((maxDegree d : ℝ) ^ 2 * (m : ℝ) * Real.log (m : ℝ)) :=
        mul_le_mul_of_nonneg_right hC_ge_main (by positivity)
    _ = C * (maxDegree d : ℝ) ^ 2 * (m : ℝ) * Real.log (m : ℝ) := by ring

/-- Introduction corollary for the mixing time of the two-edge simplicial switch chain
$\mathbf{P}_2$. -/
theorem intro_salez_sharp_switch_mixing.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {d : V → ℕ},
        HasTwoRealizations d →
        C * (maxDegree d : ℝ) ^ 8 ≤ (edgeCount d : ℝ) →
        ((tvMixingTime ((switchComplex d).downUpWalk (edgeCount d) 2)
          ((switchComplex d).faceProb (edgeCount d) (edgeCount d)) (1 / 4) : ℕ∞) : EReal) ≤
          ((C * (maxDegree d : ℝ) ^ 2 * (edgeCount d : ℝ) *
            Real.log (edgeCount d : ℝ) : ℝ) : EReal) :=
  two_edge_mixing

end SimplicialEntropyAndMixing

end Papers.arxiv_2610_09506
