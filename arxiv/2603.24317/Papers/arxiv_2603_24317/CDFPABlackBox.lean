module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aris Filos-Ratsikas, Yiannis
   Giannakopoulos, Alexandros Hollender, Charalampos Kokkalis, "Efficient Equilibrium
   Computation in Symmetric First-Price Auctions", arXiv:2603.24317,
   https://arxiv.org/abs/2603.24317. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24317.CDFPAAlgorithm

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 (Part 2b): Lemma 4.6 and Black-Box Adaptive Query Bound (Theorem 4.1)

This module proves Lemma 4.6 (`cdfpa_outer_correct`) and the black-box adaptive query-complexity
bound of **Theorem 4.1** (`cdfpa_blackBox_main`) of Filos-Ratsikas, Giannakopoulos, Hollender, and
Kokkalis (`arXiv:2603.24317`).
-/

public section

open MeasureTheory PaperLib PaperLib.FirstPriceAuction ProbabilityTheory Set
open scoped NNReal

namespace Papers.arxiv_2603_24317

/-! ### 4. Lemma 4.6 (`arxiv-FPA.tex:935`): Correctness of `Algorithm 1` -/

/-- Precision parameter `δ = ((ε ^ (5 * n) * α ^ (3 * n)) / (100 * n ^ 3 * L ^ 4)) ^ m` of
`Algorithm 1` (`arxiv-FPA.tex:822`). -/
noncomputable def cdfpaDelta (n m : ℕ) (L : ℝ≥0) (ε α : ℝ) : ℝ :=
  ((ε ^ (5 * n) * α ^ (3 * n)) / (100 * (n : ℝ) ^ 3 * (L : ℝ) ^ 4)) ^ m

private lemma pow_half_le_inv_nat (k : ℕ) : ((1 / 2 : ℝ) ^ k) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
  have h1 : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (by
      induction k with
      | zero => decide
      | succ k ih => rw [pow_succ]; omega : k + 1 ≤ 2 ^ k)
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) h1

/-- **Lemma 4.6 (unlabelled lemma at `arxiv-FPA.tex:935`)**: For `n ≥ 2`, `0 < ε ≤ 1`, and an
`L`-Lipschitz, `ε`-strongly increasing `ContinuousCDF` `F`, whenever `1 / 2 ^ T_out ≤ δ` and
`n * L / 2 ^ T_in ≤ δ` for `δ = cdfpaDelta n (m₁ + 1) L ε B.minGap`, the output
`s* = cdfpaOuterJumps n F B T_in T_out` of `Algorithm 1` defines a valid `JumpStrategy m₁` whose
strategy function `S.eval` is a monotone, no-overbidding `ε`-approximate symmetric BNE under
`F.measure`. -/
theorem cdfpa_outer_correct {n m₁ : ℕ} (hn : 2 ≤ n) (F : ContinuousCDF) {L : ℝ≥0}
    (hF_lip : LipschitzOnWith L F (Icc (0 : ℝ) 1))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hstrong : IsStronglyIncreasingOn ε (Icc 0 1) F)
    (B : DiscreteBids m₁) {T_in T_out : ℕ}
    (hT_out : 1 / (2 : ℝ) ^ T_out ≤ cdfpaDelta n (m₁ + 1) L ε B.minGap)
    (hT_in : (n : ℝ) * (L : ℝ) / (2 : ℝ) ^ T_in ≤ cdfpaDelta n (m₁ + 1) L ε B.minGap) :
    ∃ (hs0 : cdfpaOuterJumps n F B T_in T_out 0 = 0)
      (hsl : cdfpaOuterJumps n F B T_in T_out (Fin.last (m₁ + 1)) = 1)
      (hsm : Monotone (cdfpaOuterJumps n F B T_in T_out)),
      IsMonotoneNoOverbiddingApproxBNE n F.measure B.bidSet ε
        (B.toJumpStrategy (cdfpaOuterJumps n F B T_in T_out) hs0 hsl hsm).eval := by
  set m := m₁ + 1
  set α := B.minGap
  set δ := cdfpaDelta n m L ε α
  have hL1 : 1 ≤ (L : ℝ) := one_le_of_lipschitz_continuousCDF F hF_lip
  have hα_pos : 0 < α := B.minGap_pos
  have hα_le1 : α ≤ 1 := B.minGap_le_one
  have hδ_pos : 0 < δ := by dsimp [δ, cdfpaDelta]; positivity
  -- Endpoint invariant from Lemma 4.4:
  obtain ⟨_, _, hend⟩ := cdfpa_algo_endpoints (n := n) (by omega) F hε0 hstrong B T_in
  obtain ⟨hUlo0, hUlt, hUhi1, hUlen, hsr_eq, hslo0, hsr0_pos⟩ := hend T_out
  set st := cdfpaOuterState n F B T_in T_out
  set U_r := st.2.1
  set s_r := compStratJumps n F B T_in U_r
  have hsr0_pos' : 0 < s_r 0 := by rw [← hsr_eq]; exact hsr0_pos
  have hU_r_mem : U_r ∈ Icc (0 : ℝ) 1 := ⟨hUlo0.trans hUlt.le, hUhi1⟩
  have hU_l_mem : st.1 ∈ Icc (0 : ℝ) 1 := ⟨hUlo0, hUlt.le.trans hUhi1⟩
  have hdiff_U : |st.1 - U_r| ≤ δ := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hUlt), hUlen]
    exact hT_out
  -- Apply Lemma 4.5 to `(st.1, U_r)`:
  have hlip_s0 := cdfpa_algo_lipschitz hn F hF_lip hε0 hε1 hstrong B hδ_pos hT_in
    hU_l_mem hU_r_mem hdiff_U
  rw [hslo0, zero_sub, abs_neg, abs_of_pos hsr0_pos'] at hlip_s0
  -- Simplify `(6 * n^2 * L^3 * ε^(-4n) * α^(-2n))^m * δ = (6 * ε^n * α^n / (100 * n * L))^m`:
  set q := (6 * ε ^ n * α ^ n) / (100 * (n : ℝ) * (L : ℝ))
  have hprod_eq :
      (6 * (n : ℝ) ^ 2 * (L : ℝ) ^ 3 * ε ^ (-(4 * n : ℤ)) * α ^ (-(2 * n : ℤ))) ^ m * δ =
        q ^ m := by
    dsimp [δ, cdfpaDelta, q]
    rw [← mul_pow]
    congr 1
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hL0 : (L : ℝ) ≠ 0 := by linarith
    have hε_z : ε ^ (-(4 * n : ℤ)) * ε ^ (5 * n) = ε ^ n := by
      rw [← zpow_natCast ε (5 * n), ← zpow_add₀ hε0.ne']
      have : -(4 * n : ℤ) + ((5 * n : ℕ) : ℤ) = (n : ℤ) := by push_cast; ring
      rw [this, zpow_natCast]
    have hα_z : α ^ (-(2 * n : ℤ)) * α ^ (3 * n) = α ^ n := by
      rw [← zpow_natCast α (3 * n), ← zpow_add₀ hα_pos.ne']
      have : -(2 * n : ℤ) + ((3 * n : ℕ) : ℤ) = (n : ℤ) := by push_cast; ring
      rw [this, zpow_natCast]
    calc 6 * (n : ℝ) ^ 2 * (L : ℝ) ^ 3 * ε ^ (-(4 * n : ℤ)) * α ^ (-(2 * n : ℤ)) *
          (ε ^ (5 * n) * α ^ (3 * n) / (100 * (n : ℝ) ^ 3 * (L : ℝ) ^ 4))
        = (6 * (n : ℝ) ^ 2 * (L : ℝ) ^ 3 *
            (ε ^ (-(4 * n : ℤ)) * ε ^ (5 * n)) *
            (α ^ (-(2 * n : ℤ)) * α ^ (3 * n))) /
          (100 * (n : ℝ) ^ 3 * (L : ℝ) ^ 4) := by ring
      _ = (6 * (n : ℝ) ^ 2 * (L : ℝ) ^ 3 * ε ^ n * α ^ n) /
          (100 * (n : ℝ) ^ 3 * (L : ℝ) ^ 4) := by rw [hε_z, hα_z]
      _ = 6 * ε ^ n * α ^ n / (100 * (n : ℝ) * (L : ℝ)) := by field_simp
  have hs_r0_le_qm : s_r 0 ≤ q ^ m := hlip_s0.trans_eq hprod_eq
  -- Three key bounds on `q ^ m` and `δ` (`arxiv-FPA.tex:944`):
  have hq_nn : 0 ≤ q := by dsimp [q]; positivity
  have hq_le_half : q ≤ 1 / 2 := by
    dsimp [q]
    have hεn : ε ^ n ≤ 1 := pow_le_one₀ hε0.le hε1
    have hαn : α ^ n ≤ 1 := pow_le_one₀ hα_pos.le hα_le1
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)]
    have : 6 * ε ^ n * α ^ n ≤ 6 := by
      calc 6 * ε ^ n * α ^ n ≤ 6 * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hεn (by norm_num)) hαn (by positivity)
              (by norm_num)
        _ = 6 := by ring
    nlinarith
  have hsr0_le_half_α : s_r 0 ≤ α / 2 := by
    have hqm_le_q : q ^ m ≤ q := by
      rw [show m = 1 + m₁ by omega, pow_add, pow_one]
      exact (mul_le_mul_of_nonneg_left
        (pow_le_one₀ hq_nn (hq_le_half.trans (by norm_num))) hq_nn).trans_eq (mul_one q)
    have hq_le_α2 : q ≤ α / 2 := by
      dsimp [q]
      have hεn : ε ^ n ≤ 1 := pow_le_one₀ hε0.le hε1
      have hαn : α ^ n ≤ α := by
        rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
        exact (mul_le_mul_of_nonneg_left
          (pow_le_one₀ hα_pos.le hα_le1) hα_pos.le).trans_eq (mul_one α)
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      rw [div_le_iff₀ (by positivity)]
      have hnum : 6 * ε ^ n * α ^ n ≤ 6 * α := by
        calc 6 * ε ^ n * α ^ n ≤ 6 * 1 * α :=
              mul_le_mul (mul_le_mul_of_nonneg_left hεn (by norm_num)) hαn (by positivity)
                (by norm_num)
          _ = 6 * α := by ring
      have h200 : (200 : ℝ) ≤ 100 * (n : ℝ) * (L : ℝ) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h200 hα_pos.le]
    exact hs_r0_le_qm.trans (hqm_le_q.trans hq_le_α2)
  have hqm_le_eps : q ^ m ≤ ε / (4 * (m : ℝ) * (n : ℝ) * (L : ℝ)) := by
    have hpow : q ^ m = q * q ^ m₁ := by rw [show m = 1 + m₁ by omega, pow_add, pow_one]
    have hqm1 : q ^ m₁ ≤ 1 / (m : ℝ) :=
      (pow_le_pow_left₀ hq_nn hq_le_half m₁).trans (by simpa [m] using pow_half_le_inv_nat m₁)
    have hq_eps : q ≤ ε / (4 * (n : ℝ) * (L : ℝ)) := by
      dsimp [q]
      have hεn : ε ^ n ≤ ε := by
        rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
        exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hε0.le hε1) hε0.le).trans_eq (mul_one ε)
      have hαn : α ^ n ≤ 1 := pow_le_one₀ hα_pos.le hα_le1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hnum : 6 * ε ^ n * α ^ n ≤ 6 * ε := by
        calc 6 * ε ^ n * α ^ n ≤ 6 * ε * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hεn (by norm_num)) hαn (by positivity)
                (by positivity)
          _ = 6 * ε := by ring
      have hnl_pos : 0 < (n : ℝ) * (L : ℝ) := by positivity
      nlinarith
    calc q ^ m = q * q ^ m₁ := hpow
      _ ≤ (ε / (4 * (n : ℝ) * (L : ℝ))) * (1 / (m : ℝ)) :=
          mul_le_mul hq_eps hqm1 (by positivity) (by positivity)
      _ = ε / (4 * (m : ℝ) * (n : ℝ) * (L : ℝ)) := by field_simp
  have hsr0_le_eps : s_r 0 ≤ ε / (4 * (m : ℝ) * (n : ℝ) * (L : ℝ)) :=
    hs_r0_le_qm.trans hqm_le_eps
  have hδ_le_qm : δ ≤ q ^ m := by
    rw [← hprod_eq]
    have h1 : 1 ≤ 6 * (n : ℝ) ^ 2 * (L : ℝ) ^ 3 * ε ^ (-(4 * n : ℤ)) * α ^ (-(2 * n : ℤ)) := by
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have he1 := one_le_zpow_of_nonpos₀ hε0 hε1 (by omega : -(4 * n : ℤ) ≤ 0)
      have ha1 := one_le_zpow_of_nonpos₀ hα_pos hα_le1 (by omega : -(2 * n : ℤ) ≤ 0)
      have hn_sq : 1 ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by linarith)
      have hL3 : 1 ≤ (L : ℝ) ^ 3 := one_le_pow₀ hL1
      have hb : 1 ≤ 6 * (n : ℝ) ^ 2 * (L : ℝ) ^ 3 := by nlinarith
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul hb he1 zero_le_one (by positivity))
            ha1 zero_le_one (by positivity)
    exact (one_mul δ).symm.trans_le (mul_le_mul_of_nonneg_right (one_le_pow₀ h1) hδ_pos.le)
  have hδ_le_eps : δ ≤ ε / (4 * (m : ℝ)) := by
    have hnL_ge1 : 1 ≤ (n : ℝ) * (L : ℝ) := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    calc δ ≤ ε / (4 * (m : ℝ) * (n : ℝ) * (L : ℝ)) := hδ_le_qm.trans hqm_le_eps
      _ ≤ ε / (4 * (m : ℝ)) := by
          refine div_le_div_of_nonneg_left hε0.le (by positivity) ?_
          calc 4 * (m : ℝ) = 4 * (m : ℝ) * 1 := by ring
            _ ≤ 4 * (m : ℝ) * ((n : ℝ) * (L : ℝ)) :=
                mul_le_mul_of_nonneg_left hnL_ge1 (by positivity)
            _ = 4 * (m : ℝ) * (n : ℝ) * (L : ℝ) := by ring
  -- Valid jump-strategy properties of `s* = cdfpaOuterJumps n F B T_in T_out`:
  obtain ⟨hsr_inv, hsr_mono⟩ := compStrat_invariants n F B T_in hU_r_mem
  have hs_star_eq : ∀ i : Fin (m₁ + 2),
      cdfpaOuterJumps n F B T_in T_out i = if i = 0 then 0 else s_r i := by
    intro i; rw [cdfpaOuterJumps_eq_ite]; simp [st, hsr_eq, s_r]
  have hs0 : cdfpaOuterJumps n F B T_in T_out 0 = 0 := by simp [hs_star_eq]
  have hsl : cdfpaOuterJumps n F B T_in T_out (Fin.last (m₁ + 1)) = 1 := by
    simp only [hs_star_eq, Fin.last_pos.ne', ↓reduceIte]
    exact (compStrat_last n F B T_in U_r).1
  have hsm : Monotone (cdfpaOuterJumps n F B T_in T_out) := by
    intro i j hij
    rw [hs_star_eq i, hs_star_eq j]
    by_cases hi0 : i = 0
    · subst hi0; simp only [↓reduceIte]
      split_ifs
      · exact le_rfl
      · exact (B.extBid_zero ▸ (B.extBid_strictMono.monotone (Fin.zero_le j))).trans (hsr_inv j).1
    · have hj0 : j ≠ 0 := fun h0 ↦ hi0 (Fin.le_zero_iff.mp (h0 ▸ hij))
      simp only [hi0, hj0, ↓reduceIte]
      exact hsr_mono hij
  refine ⟨hs0, hsl, hsm, ?_⟩
  let S := B.toJumpStrategy (cdfpaOuterJumps n F B T_in T_out) hs0 hsl hsm
  set U_r_vec := compStratUtils n F B T_in U_r
  -- Crucial observation (`arxiv-FPA.tex:947`): Branch 2 NEVER triggers in `compStrat(U_r)` because
  -- `s_r 0 > 0`!
  have hUr_zero_imp : ∀ k : ℕ, (hk : k ≤ m₁ + 1) →
      (compStratState n F B T_in U_r k).2 = 0 → s_r 0 = 0 := by
    intro k hk hU0_k
    have hdown : ∀ d : ℕ, (hd : k + d ≤ m₁ + 1) →
        (compStratState n F B T_in U_r (k + d)).2 = 0 ∧
          (∀ _ : 0 < d, (compStratState n F B T_in U_r (k + d)).1 =
            B.bids ⟨m₁ + 1 - (k + d), by omega⟩) := by
      intro d
      induction d with
      | zero => intro _; simp [hU0_k]
      | succ d ih =>
        intro hd
        obtain ⟨hUz, -⟩ := ih (by omega)
        have hkd_le : k + d ≤ m₁ := by omega
        have hstep_eq : compStratState n F B T_in U_r (k + (d + 1)) =
            compStratStep n F T_in (compStratState n F B T_in U_r (k + d))
              (B.bids ⟨m₁ - (k + d), by omega⟩) := by
          rw [show k + (d + 1) = (k + d) + 1 by omega]
          exact compStratState_succ_of_le n F B T_in U_r hkd_le
        set s_next := (compStratState n F B T_in U_r (k + d)).1
        let i : Fin (m₁ + 1) := ⟨m₁ - (k + d), by omega⟩
        have hidx_s : m₁ + 1 - i.succ.val = k + d := by dsimp [i]; omega
        have hinv_s := hsr_inv i.succ
        simp only [compStratJumps_apply, hidx_s] at hinv_s
        have hs_gt : B.bids i < s_next :=
          (B.extBid_castSucc i ▸ B.extBid_strictMono Fin.castSucc_lt_succ).trans_le hinv_s.1
        have hs_pos : 0 < s_next :=
          (B.bids_zero ▸ B.bids_strictMono.monotone (Fin.zero_le i)).trans_lt hs_gt
        have hFs_pos : 0 < F s_next := by
          have h := hstrong 0 ⟨le_rfl, zero_le_one⟩ s_next ⟨hs_pos.le, hinv_s.2.1⟩ hs_pos.le
          rw [F.zero_eq, zero_add, sub_zero] at h
          exact (mul_pos hε0 hs_pos).trans_le h
        have htop_pos : 0 < (s_next - B.bids i) * cdfWinProb n F s_next s_next := by
          rw [cdfWinProb_self (by omega)]
          exact mul_pos (sub_pos.mpr hs_gt) (pow_pos hFs_pos _)
        have hbi_01 : B.bids i ∈ Icc (0 : ℝ) 1 :=
          ⟨B.bids_zero ▸ B.bids_strictMono.monotone (Fin.zero_le i),
            (B.bids_strictMono.monotone (Fin.le_last i)).trans B.bids_last_lt_one.le⟩
        have hbot_nn : 0 ≤ (s_next - B.bids i) * cdfWinProb n F (B.bids i) s_next :=
          mul_nonneg (sub_pos.mpr hs_gt).le
            (cdfWinProb_nonneg n (F.mem_Icc hbi_01).1 (F.mem_Icc ⟨hs_pos.le, hinv_s.2.1⟩).1)
        have hbr2 := compStratStep_of_not_le_of_le (T_in := T_in)
          (sU := compStratState n F B T_in U_r (k + d))
          (b_i := B.bids ⟨m₁ - (k + d), by omega⟩)
          (by rw [hUz]; exact not_le.mpr htop_pos)
          (by rw [hUz]; exact hbot_nn)
        rw [hstep_eq, hbr2]
        exact ⟨rfl, fun _ ↦ congrArg B.bids (Fin.ext (by dsimp; omega))⟩
    rcases eq_or_lt_of_le hk with rfl | hlt_k
    · exfalso; exact hsr0_pos'.ne' (by
        have hstep0 := compStrat_step_eq n F B T_in U_r 0
        have hinv1 := hsr_inv (0 : Fin (m₁ + 1)).succ
        have hs1_pos : 0 < s_r (0 : Fin (m₁ + 1)).succ :=
          (B.extBid_zero ▸ B.extBid_strictMono (Fin.castSucc_lt_succ (i :=
            (0 : Fin (m₁ + 1))))).trans_le hinv1.1
        have hFs1_pos : 0 < F (s_r (0 : Fin (m₁ + 1)).succ) := by
          have h := hstrong 0 ⟨le_rfl, zero_le_one⟩ _ ⟨hs1_pos.le, hinv1.2.1⟩ hs1_pos.le
          rw [F.zero_eq, zero_add, sub_zero] at h
          exact (mul_pos hε0 hs1_pos).trans_le h
        by_cases hc1 :
            (s_r (0 : Fin (m₁ + 1)).succ - B.bids 0) *
              cdfWinProb n F (s_r (0 : Fin (m₁ + 1)).succ) (s_r (0 : Fin (m₁ + 1)).succ) ≤
              U_r_vec (0 : Fin (m₁ + 1)).succ
        · rw [compStratStep_of_le hc1] at hstep0
          have hU_eq0 : U_r_vec (0 : Fin (m₁ + 1)).castSucc = 0 := by
            dsimp only [U_r_vec]; rw [compStratUtils_apply]; simpa using hU0_k
          have hU1_eq0 : U_r_vec (0 : Fin (m₁ + 1)).succ = 0 :=
            (congrArg Prod.snd hstep0).symm.trans hU_eq0
          rw [hU1_eq0, B.bids_zero, sub_zero, cdfWinProb_self (by omega)] at hc1
          linarith [mul_pos hs1_pos (pow_pos hFs1_pos (n - 1))]
        · by_cases hc2 :
              U_r_vec (0 : Fin (m₁ + 1)).succ ≤
                (s_r (0 : Fin (m₁ + 1)).succ - B.bids 0) *
                  cdfWinProb n F (B.bids 0) (s_r (0 : Fin (m₁ + 1)).succ)
          · rw [compStratStep_of_not_le_of_le hc1 hc2] at hstep0
            have hs_eq : s_r 0 = B.bids 0 := congrArg Prod.fst hstep0
            rwa [B.bids_zero] at hs_eq
          · rw [compStratStep_of_not_le_of_not_le hc1 hc2] at hstep0
            have hs_eq : s_r 0 = bisectInner n F (B.bids 0) (s_r (0 : Fin (m₁ + 1)).succ)
                (U_r_vec (0 : Fin (m₁ + 1)).succ) T_in := congrArg Prod.fst hstep0
            have hU_eq0 : U_r_vec (0 : Fin (m₁ + 1)).castSucc = 0 := by
              dsimp only [U_r_vec]; rw [compStratUtils_apply]; simpa using hU0_k
            have hU_prod :
                (s_r 0 - B.bids 0) * cdfWinProb n F (s_r 0) (s_r (0 : Fin (m₁ + 1)).succ) = 0 := by
              have h2 : U_r_vec (0 : Fin (m₁ + 1)).castSucc =
                  (bisectInner n F (B.bids 0) (s_r (0 : Fin (m₁ + 1)).succ)
                    (U_r_vec (0 : Fin (m₁ + 1)).succ) T_in - B.bids 0) *
                  cdfWinProb n F (bisectInner n F (B.bids 0) (s_r (0 : Fin (m₁ + 1)).succ)
                    (U_r_vec (0 : Fin (m₁ + 1)).succ) T_in) (s_r (0 : Fin (m₁ + 1)).succ) :=
                congrArg Prod.snd hstep0
              rw [← hs_eq, hU_eq0] at h2
              exact h2.symm
            have hwin_pos : 0 < cdfWinProb n F (s_r 0) (s_r (0 : Fin (m₁ + 1)).succ) :=
              cdfWinProb_pos_of_pos_right (by omega)
                (F.mem_Icc ⟨hsr0_pos'.le, (hsr_inv 0).2.1⟩).1 hFs1_pos
            rw [B.bids_zero, sub_zero] at hU_prod
            linarith [mul_pos hsr0_pos' hwin_pos])
    · have hfin := (hdown (m₁ + 1 - k) (by omega)).2 (by omega)
      have hsum : k + (m₁ + 1 - k) = m₁ + 1 := by omega
      rw [show s_r 0 = (compStratState n F B T_in U_r (m₁ + 1)).1 from
        compStratJumps_apply n F B T_in U_r 0, ← hsum, hfin]
      have h0idx : (⟨m₁ + 1 - (k + (m₁ + 1 - k)), by omega⟩ : Fin (m₁ + 1)) = 0 := by
        ext; dsimp; omega
      rw [h0idx, B.bids_zero]
  -- Hence for EVERY `i : Fin (m₁ + 1)`, Branch 2 is NOT entered at step `i`!
  have hno_branch2 : ∀ i : Fin (m₁ + 1),
      (s_r i.succ - B.bids i) * cdfWinProb n F (s_r i.succ) (s_r i.succ) ≤ U_r_vec i.succ ∨
        ((s_r i.succ - B.bids i) * cdfWinProb n F (B.bids i) (s_r i.succ) < U_r_vec i.succ ∧
          U_r_vec i.succ < (s_r i.succ - B.bids i) * cdfWinProb n F (s_r i.succ) (s_r i.succ)) := by
    intro i
    by_cases hc1 : (s_r i.succ - B.bids i) * cdfWinProb n F (s_r i.succ) (s_r i.succ) ≤
      U_r_vec i.succ
    · exact Or.inl hc1
    · refine Or.inr ⟨?_, not_le.mp hc1⟩
      by_contra hc2
      have hstep := compStrat_step_eq n F B T_in U_r i
      rw [compStratStep_of_not_le_of_le hc1 (not_lt.mp hc2)] at hstep
      have hU_cast0 : U_r_vec i.castSucc = 0 := congrArg Prod.snd hstep
      dsimp only [U_r_vec] at hU_cast0
      rw [compStratUtils_apply] at hU_cast0
      have hs0_z := hUr_zero_imp (m₁ + 1 - i.castSucc.val) (by omega) hU_cast0
      exact hsr0_pos'.ne' hs0_z
  -- Define `U_star : Fin (m₁ + 2) → ℝ` with `U_star 0 = 0` and `U_star k = U_r_vec k` for `k ≠ 0`,
  -- and apply Proposition 4.7 with `γ := ε / (2 * m)`!
  let U_star (k : Fin (m₁ + 2)) : ℝ := if k = 0 then 0 else U_r_vec k
  set γ := ε / (2 * (m : ℝ))
  have hγ_nn : 0 ≤ γ := by dsimp [γ]; positivity
  have h2γm : 2 * γ * ((m₁ + 1 : ℕ) : ℝ) = ε := by
    dsimp [γ, m]
    have hm0 : ((m₁ + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m₁)
    field_simp
  have hS_bids : S.bids = B.bids := B.bids_toJumpStrategy _ hs0 hsl hsm
  have hij_s : ∀ r : Fin (m₁ + 2), S.jumps r = if r = 0 then 0 else s_r r := fun r ↦ by
    rw [B.jumps_toJumpStrategy]; exact hs_star_eq r
  rw [← h2γm, ← B.bidSet_toJumpStrategy _ hs0 hsl hsm]
  refine cdfpa_characterize_approx_equilibrium (by omega) F.support_subset hγ_nn S U_star
    (fun k ↦ ?_) (fun i hlt ↦ ?_) (fun i heq ↦ ?_) (fun i ↦ ?_)
  · dsimp [U_star]
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact (hsr_inv k).2.2
  · -- Condition (1) when `S.jumps i.castSucc < S.jumps i.succ`:
    have hutil_hi : interimUtility n F.measure S.eval (S.bids i) (S.jumps i.succ) =
        (s_r i.succ - B.bids i) * cdfWinProb n F (S.jumps i.castSucc) (s_r i.succ) := by
      rw [cdfpa_utility_deltafunc (by omega) F.support_subset S i (S.jumps i.succ)]
      have hs1 := S.jumps_mem_Icc i.castSucc
      have hs2 := S.jumps_mem_Icc i.succ
      rw [cdfWinProb_congr (F.cdf_eq hs1) (F.cdf_eq hs2)]
      have hjump_succ : S.jumps i.succ = s_r i.succ := by simp [hij_s]
      rw [hjump_succ, hS_bids]
    have hutil_lo : interimUtility n F.measure S.eval (S.bids i) (S.jumps i.castSucc) =
        (S.jumps i.castSucc - B.bids i) * cdfWinProb n F (S.jumps i.castSucc) (s_r i.succ) := by
      rw [cdfpa_utility_deltafunc (by omega) F.support_subset S i (S.jumps i.castSucc)]
      have hs1 := S.jumps_mem_Icc i.castSucc
      have hs2 := S.jumps_mem_Icc i.succ
      rw [cdfWinProb_congr (F.cdf_eq hs1) (F.cdf_eq hs2)]
      have hjump_succ : S.jumps i.succ = s_r i.succ := by simp [hij_s]
      rw [hjump_succ, hS_bids]
    by_cases hi0 : i = 0
    · -- `i = 0`: `S.bids 0 = 0`, `S.jumps 0 = 0`, `U_star 0 = 0`, `U_star 1 = U_r_vec 1`!
      subst hi0
      have hc0 : (0 : Fin (m₁ + 1)).castSucc = 0 := rfl
      rw [hutil_hi, hutil_lo, hc0, hij_s 0]
      simp only [↓reduceIte]
      rw [B.bids_zero, sub_self, zero_mul, sub_zero]
      have hUs1 : U_star (0 : Fin (m₁ + 1)).succ = U_r_vec (0 : Fin (m₁ + 1)).succ := by
        simp [U_star]
      have hUs0 : U_star 0 = 0 := rfl
      rw [hUs1, hUs0, sub_self, abs_zero]
      refine ⟨?_, hγ_nn⟩
      -- Show `|s_r 1 * cdfWinProb n F 0 (s_r 1) - U_r_vec 1| ≤ δ + n * L * s_r 0 ≤ γ`:
      have hsr0_lt_sr1 : s_r 0 < s_r (0 : Fin (m₁ + 1)).succ := by
        rcases Nat.eq_zero_or_pos m₁ with rfl | hm_pos
        · have h1 : (0 : Fin 1).succ = Fin.last 1 := rfl
          dsimp only [s_r]
          rw [h1, (compStrat_last n F B T_in U_r).1]
          exact hsr0_le_half_α.trans_lt (by linarith [hα_le1])
        · have hα_lt_b1 : α / 2 < B.bids ⟨1, by omega⟩ := by
            have hle : α ≤ B.extBid (0 : Fin (m₁ + 1)).succ - B.extBid 0 := B.minGap_le 0
            have hext1 : B.extBid (0 : Fin (m₁ + 1)).succ = B.bids ⟨1, by omega⟩ :=
              B.extBid_of_lt (by simp [hm_pos])
            rw [hext1, B.extBid_zero, sub_zero] at hle
            linarith
          have hb1_le_sr1 : B.bids ⟨1, by omega⟩ ≤ s_r (0 : Fin (m₁ + 1)).succ := by
            have h := (hsr_inv (0 : Fin (m₁ + 1)).succ).1
            rwa [B.extBid_of_lt (by simp [hm_pos])] at h
          exact hsr0_le_half_α.trans_lt (hα_lt_b1.trans_le hb1_le_sr1)
      -- Since `s_r 0 < s_r 1`, step `0` entered Branch 3!
      have hstep0 := compStrat_step_eq n F B T_in U_r 0
      rcases hno_branch2 0 with hc1 | ⟨hc2_gt, hc1_lt⟩
      · rw [compStratStep_of_le hc1] at hstep0
        exact False.elim (hsr0_lt_sr1.ne (congrArg Prod.fst hstep0))
      · rw [compStratStep_of_not_le_of_not_le (not_le.mpr hc1_lt) (not_le.mpr hc2_gt)] at hstep0
        have hs0_eq : s_r 0 = bisectInner n F (B.bids 0) (s_r (0 : Fin (m₁ + 1)).succ)
            (U_r_vec (0 : Fin (m₁ + 1)).succ) T_in := congrArg Prod.fst hstep0
        have hbs := bisectInner_spec F hF_lip (by simp [B.bids_zero])
          ((B.extBid_castSucc 0 ▸ B.extBid_strictMono (Fin.castSucc_lt_succ (i :=
            (0 : Fin (m₁ + 1))))).trans_le (hsr_inv (0 : Fin (m₁ + 1)).succ).1)
          (hsr_inv (0 : Fin (m₁ + 1)).succ).2.1 hc2_gt hc1_lt T_in
        have herr0 : |s_r (0 : Fin (m₁ + 1)).succ *
            cdfWinProb n F (s_r 0) (s_r (0 : Fin (m₁ + 1)).succ) -
            U_r_vec (0 : Fin (m₁ + 1)).succ| ≤ δ := by
          have herr_raw : |(s_r (0 : Fin (m₁ + 1)).succ - B.bids 0) *
              cdfWinProb n F (bisectInner n F (B.bids 0) (s_r (0 : Fin (m₁ + 1)).succ)
                (U_r_vec (0 : Fin (m₁ + 1)).succ) T_in)
                (s_r (0 : Fin (m₁ + 1)).succ) -
            U_r_vec (0 : Fin (m₁ + 1)).succ| ≤ δ := hbs.2.trans hT_in
          rwa [← hs0_eq, B.bids_zero, sub_zero] at herr_raw
        have hdlip := lipschitzOnWith_iff_dist_le_mul.mp
          (lipschitzOnWith_cdfWinProb n (fun x hx ↦ F.mem_Icc hx) hF_lip)
          (0, s_r (0 : Fin (m₁ + 1)).succ)
          ⟨⟨le_rfl, zero_le_one⟩, ⟨(hsr0_pos'.trans hsr0_lt_sr1).le,
            (hsr_inv (0 : Fin (m₁ + 1)).succ).2.1⟩⟩
          (s_r 0, s_r (0 : Fin (m₁ + 1)).succ)
          ⟨⟨hsr0_pos'.le, (hsr_inv 0).2.1⟩,
            ⟨(hsr0_pos'.trans hsr0_lt_sr1).le, (hsr_inv (0 : Fin (m₁ + 1)).succ).2.1⟩⟩
        have hdist0 : dist ((0 : ℝ), s_r (0 : Fin (m₁ + 1)).succ)
            (s_r 0, s_r (0 : Fin (m₁ + 1)).succ) = s_r 0 := by
          simp [Prod.dist_eq, Real.dist_eq, abs_of_pos hsr0_pos', hsr0_pos'.le]
        rw [Real.dist_eq, hdist0, NNReal.coe_mul, NNReal.coe_natCast] at hdlip
        have hs1_le1 : |s_r (0 : Fin (m₁ + 1)).succ| ≤ 1 := by
          rw [abs_of_pos (hsr0_pos'.trans hsr0_lt_sr1)]
          exact (hsr_inv (0 : Fin (m₁ + 1)).succ).2.1
        have hshift : |s_r (0 : Fin (m₁ + 1)).succ *
              cdfWinProb n F 0 (s_r (0 : Fin (m₁ + 1)).succ) -
            s_r (0 : Fin (m₁ + 1)).succ *
              cdfWinProb n F (s_r 0) (s_r (0 : Fin (m₁ + 1)).succ)| ≤
            (n : ℝ) * (L : ℝ) * s_r 0 := by
          rw [← mul_sub, abs_mul]
          exact (mul_le_mul hs1_le1 hdlip (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hnLsr0 : (n : ℝ) * (L : ℝ) * s_r 0 ≤ ε / (4 * (m : ℝ)) := by
          have hm_mul := mul_le_mul_of_nonneg_left hsr0_le_eps
            (by positivity : 0 ≤ (n : ℝ) * (L : ℝ))
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hL0 : (L : ℝ) ≠ 0 := by linarith
          have hrhs : (n : ℝ) * (L : ℝ) * (ε / (4 * (m : ℝ) * (n : ℝ) * (L : ℝ))) =
              ε / (4 * (m : ℝ)) := by field_simp
          linarith
        calc |s_r (0 : Fin (m₁ + 1)).succ * cdfWinProb n F 0 (s_r (0 : Fin (m₁ + 1)).succ) -
                U_r_vec (0 : Fin (m₁ + 1)).succ|
            ≤ |s_r (0 : Fin (m₁ + 1)).succ *
                  cdfWinProb n F 0 (s_r (0 : Fin (m₁ + 1)).succ) -
                s_r (0 : Fin (m₁ + 1)).succ *
                  cdfWinProb n F (s_r 0) (s_r (0 : Fin (m₁ + 1)).succ)| +
              |s_r (0 : Fin (m₁ + 1)).succ *
                  cdfWinProb n F (s_r 0) (s_r (0 : Fin (m₁ + 1)).succ) -
                U_r_vec (0 : Fin (m₁ + 1)).succ| := by
              simpa using abs_sub_le
                (s_r (0 : Fin (m₁ + 1)).succ * cdfWinProb n F 0 (s_r (0 : Fin (m₁ + 1)).succ))
                (s_r (0 : Fin (m₁ + 1)).succ *
                  cdfWinProb n F (s_r 0) (s_r (0 : Fin (m₁ + 1)).succ))
                (U_r_vec (0 : Fin (m₁ + 1)).succ)
          _ ≤ ε / (4 * (m : ℝ)) + ε / (4 * (m : ℝ)) :=
              add_le_add (hshift.trans hnLsr0) (herr0.trans hδ_le_eps)
          _ = γ := by dsimp [γ]; ring
    · -- `i ≠ 0`: `S.jumps i.castSucc = s_r i.castSucc`, `U_star i.castSucc = U_r_vec i.castSucc`,
      -- and since `s_r i.castSucc < s_r i.succ`, step `i` entered Branch 3!
      have hc_ne0 : i.castSucc ≠ 0 := Fin.castSucc_ne_zero_iff.mpr hi0
      have hjump_c : S.jumps i.castSucc = s_r i.castSucc := by simp [hij_s, hc_ne0]
      have hjump_s : S.jumps i.succ = s_r i.succ := by simp [hij_s]
      rw [hjump_c, hjump_s] at hlt
      rw [hutil_hi, hutil_lo, hjump_c]
      dsimp [U_star]
      simp only [hc_ne0, ↓reduceIte]
      have hstep := compStrat_step_eq n F B T_in U_r i
      rcases hno_branch2 i with hc1 | ⟨hc2_gt, hc1_lt⟩
      · rw [compStratStep_of_le hc1] at hstep
        exact False.elim (hlt.ne (congrArg Prod.fst hstep))
      · rw [compStratStep_of_not_le_of_not_le (not_le.mpr hc1_lt) (not_le.mpr hc2_gt)] at hstep
        have hsc_eq : s_r i.castSucc =
            bisectInner n F (B.bids i) (s_r i.succ) (U_r_vec i.succ) T_in :=
          congrArg Prod.fst hstep
        have hUc_eq : U_r_vec i.castSucc =
            (s_r i.castSucc - B.bids i) * cdfWinProb n F (s_r i.castSucc) (s_r i.succ) := by
          have := congrArg Prod.snd hstep
          rwa [← hsc_eq] at this
        have hbi_0 : 0 ≤ B.bids i := B.bids_zero ▸ B.bids_strictMono.monotone (Fin.zero_le i)
        have hbs := bisectInner_spec F hF_lip hbi_0
          ((B.extBid_castSucc i ▸ B.extBid_strictMono Fin.castSucc_lt_succ).trans_le
            (hsr_inv i.succ).1)
          (hsr_inv i.succ).2.1 hc2_gt hc1_lt T_in
        have herr_i : |(s_r i.succ - B.bids i) * cdfWinProb n F (s_r i.castSucc) (s_r i.succ) -
            U_r_vec i.succ| ≤ (n : ℝ) * (L : ℝ) / (2 : ℝ) ^ T_in := by
          have hb2 : |(s_r i.succ - B.bids i) *
              cdfWinProb n F (bisectInner n F (B.bids i) (s_r i.succ) (U_r_vec i.succ) T_in)
                (s_r i.succ) - U_r_vec i.succ| ≤ (n : ℝ) * (L : ℝ) / (2 : ℝ) ^ T_in := hbs.2
          rwa [← hsc_eq] at hb2
        refine ⟨(herr_i.trans hT_in).trans (hδ_le_eps.trans ?_), ?_⟩
        · dsimp [γ]
          exact div_le_div_of_nonneg_left hε0.le (by positivity)
            (by linarith [show (0 : ℝ) < m by positivity])
        · rw [hUc_eq, sub_self, abs_zero]
          exact hγ_nn
  · -- Condition (2) when `S.jumps i.castSucc = S.jumps i.succ`:
    -- Note `i ≠ 0` because `S.jumps 0 = 0 < s_r 1 = S.jumps 1`!
    by_cases hi0 : i = 0
    · subst hi0
      exfalso
      have hs0_z : S.jumps (0 : Fin (m₁ + 1)).castSucc = 0 := by
        rw [B.jumps_toJumpStrategy]; exact hs0
      have hs1_eq : S.jumps (0 : Fin (m₁ + 1)).succ = s_r (0 : Fin (m₁ + 1)).succ := by
        simp [hij_s]
      have hs1_pos : 0 < s_r (0 : Fin (m₁ + 1)).succ :=
        (B.extBid_zero ▸ B.extBid_strictMono (Fin.castSucc_lt_succ (i :=
          (0 : Fin (m₁ + 1))))).trans_le (hsr_inv (0 : Fin (m₁ + 1)).succ).1
      linarith [heq]
    · have hc_ne0 : i.castSucc ≠ 0 := Fin.castSucc_ne_zero_iff.mpr hi0
      have hjump_c : S.jumps i.castSucc = s_r i.castSucc := by simp [hij_s, hc_ne0]
      have hjump_s : S.jumps i.succ = s_r i.succ := by simp [hij_s]
      rw [hjump_c, hjump_s] at heq
      have hstep := compStrat_step_eq n F B T_in U_r i
      rcases hno_branch2 i with hc1 | ⟨hc2_gt, hc1_lt⟩
      · rw [compStratStep_of_le hc1] at hstep
        have hU_eq : U_r_vec i.castSucc = U_r_vec i.succ := congrArg Prod.snd hstep
        dsimp [U_star]
        simp only [hc_ne0, ↓reduceIte]
        refine ⟨hU_eq, ?_⟩
        rw [cdfpa_utility_deltafunc (by omega) F.support_subset S i (S.jumps i.succ)]
        have hs1 := S.jumps_mem_Icc i.castSucc
        have hs2 := S.jumps_mem_Icc i.succ
        rw [cdfWinProb_congr (F.cdf_eq hs1) (F.cdf_eq hs2), hS_bids, hjump_c, hjump_s, heq]
        linarith
      · rw [compStratStep_of_not_le_of_not_le (not_le.mpr hc1_lt) (not_le.mpr hc2_gt)] at hstep
        have hbi_0 : 0 ≤ B.bids i := B.bids_zero ▸ B.bids_strictMono.monotone (Fin.zero_le i)
        have hbs := bisectInner_spec F hF_lip hbi_0
          ((B.extBid_castSucc i ▸ B.extBid_strictMono Fin.castSucc_lt_succ).trans_le
            (hsr_inv i.succ).1)
          (hsr_inv i.succ).2.1 hc2_gt hc1_lt T_in
        have hsc_eq : s_r i.castSucc =
            bisectInner n F (B.bids i) (s_r i.succ) (U_r_vec i.succ) T_in :=
          congrArg Prod.fst hstep
        have hlt_bs : bisectInner n F (B.bids i) (s_r i.succ) (U_r_vec i.succ) T_in <
            s_r i.succ := hbs.1.2
        rw [← hsc_eq] at hlt_bs
        exact False.elim (hlt_bs.ne heq)
  · -- Condition (3): `S.bids i ≤ S.jumps i.castSucc`:
    rw [hS_bids, B.jumps_toJumpStrategy]
    by_cases hi0 : i = 0
    · subst hi0; simp [B.bids_zero, hs0]
    · have hc_ne0 : i.castSucc ≠ 0 := Fin.castSucc_ne_zero_iff.mpr hi0
      simp only [hs_star_eq, hc_ne0, ↓reduceIte, ← B.extBid_castSucc]
      exact (hsr_inv i.castSucc).1

/-! ### 5. Black-Box `OracleComp` Implementation and Theorem 4.1 (Black-Box Half) -/

/-- Canonical outer bisection step count `T_out` guaranteeing `1 / 2 ^ T_out ≤ cdfpaDelta`
(`Algorithm 1`). -/
noncomputable def cdfpaOuterSteps (n m : ℕ) (L : ℝ≥0) (ε α : ℝ) : ℕ :=
  m * (7 + 3 * Nat.clog 2 n + 4 * Nat.clog 2 ⌈(L : ℝ)⌉₊ +
    5 * n * Nat.clog 2 ⌈1 / ε⌉₊ + 3 * n * Nat.clog 2 ⌈1 / α⌉₊)

/-- Canonical inner bisection step count `T_in` guaranteeing `n * L / 2 ^ T_in ≤ cdfpaDelta`
(`Algorithm 2`). -/
noncomputable def cdfpaInnerSteps (n m : ℕ) (L : ℝ≥0) (ε α : ℝ) : ℕ :=
  cdfpaOuterSteps n m L ε α + Nat.clog 2 n + Nat.clog 2 ⌈(L : ℝ)⌉₊ + 1

theorem cdfpaSteps_bounds_of_pow {n m en eL eε eα : ℕ}
    {L : ℝ≥0} {ε α : ℝ} (hn : 2 ≤ n) (hL1 : 1 ≤ (L : ℝ)) (hε : 0 < ε) (hα : 0 < α)
    (hn_pow : (n : ℝ) ≤ (2 : ℝ) ^ en)
    (hL_pow : (L : ℝ) ≤ (2 : ℝ) ^ eL)
    (hε_pow : 1 / ε ≤ (2 : ℝ) ^ eε)
    (hα_pow : 1 / α ≤ (2 : ℝ) ^ eα) :
    let T_out := m * (7 + 3 * en + 4 * eL + 5 * n * eε + 3 * n * eα)
    let T_in := T_out + en + eL + 1
    1 / (2 : ℝ) ^ T_out ≤ cdfpaDelta n m L ε α ∧
      (n : ℝ) * (L : ℝ) / (2 : ℝ) ^ T_in ≤ cdfpaDelta n m L ε α := by
  intro T_out T_in
  set K : ℕ := 7 + 3 * en + 4 * eL + 5 * n * eε + 3 * n * eα
  have hbase_inv : (100 * (n : ℝ) ^ 3 * (L : ℝ) ^ 4) / (ε ^ (5 * n) * α ^ (3 * n)) ≤
      (2 : ℝ) ^ K := by
    have h100 : (100 : ℝ) ≤ (2 : ℝ) ^ 7 := by norm_num
    have hn3 : (n : ℝ) ^ 3 ≤ (2 : ℝ) ^ (3 * en) := by
      rw [Nat.mul_comm 3 en, pow_mul (2 : ℝ) en 3]
      exact pow_le_pow_left₀ (Nat.cast_nonneg n) hn_pow 3
    have hL4 : (L : ℝ) ^ 4 ≤ (2 : ℝ) ^ (4 * eL) := by
      rw [Nat.mul_comm 4 eL, pow_mul (2 : ℝ) eL 4]
      exact pow_le_pow_left₀ L.coe_nonneg hL_pow 4
    have hε5n : (1 / ε) ^ (5 * n) ≤ (2 : ℝ) ^ (5 * n * eε) := by
      rw [Nat.mul_comm (5 * n) eε, pow_mul (2 : ℝ) eε (5 * n)]
      exact pow_le_pow_left₀ (by positivity) hε_pow (5 * n)
    have hα3n : (1 / α) ^ (3 * n) ≤ (2 : ℝ) ^ (3 * n * eα) := by
      rw [Nat.mul_comm (3 * n) eα, pow_mul (2 : ℝ) eα (3 * n)]
      exact pow_le_pow_left₀ (by positivity) hα_pow (3 * n)
    calc (100 * (n : ℝ) ^ 3 * (L : ℝ) ^ 4) / (ε ^ (5 * n) * α ^ (3 * n))
        = 100 * (n : ℝ) ^ 3 * (L : ℝ) ^ 4 * (1 / ε) ^ (5 * n) * (1 / α) ^ (3 * n) := by
          rw [one_div_pow, one_div_pow]; ring
      _ ≤ (2 : ℝ) ^ 7 * (2 : ℝ) ^ (3 * en) * (2 : ℝ) ^ (4 * eL) *
            (2 : ℝ) ^ (5 * n * eε) * (2 : ℝ) ^ (3 * n * eα) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul
            (mul_le_mul h100 hn3 (by positivity) (by positivity))
            hL4 (by positivity) (by positivity)) hε5n (by positivity) (by positivity))
            hα3n (by positivity) (by positivity)
      _ = (2 : ℝ) ^ K := by
          dsimp [K]; rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
  have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le zero_lt_one hL1
  have hout : 1 / (2 : ℝ) ^ T_out ≤ cdfpaDelta n m L ε α := by
    dsimp [T_out, cdfpaDelta]
    rw [Nat.mul_comm m K, pow_mul (2 : ℝ) K m]
    have hbase_pos :
        0 < (100 * (n : ℝ) ^ 3 * (L : ℝ) ^ 4) / (ε ^ (5 * n) * α ^ (3 * n)) := by positivity
    have hpow_m := pow_le_pow_left₀ hbase_pos.le hbase_inv m
    have hinv_eq : (1 / ((100 * (n : ℝ) ^ 3 * (L : ℝ) ^ 4) / (ε ^ (5 * n) * α ^ (3 * n)))) ^ m =
        ((ε ^ (5 * n) * α ^ (3 * n)) / (100 * (n : ℝ) ^ 3 * (L : ℝ) ^ 4)) ^ m := by
      rw [one_div_div]
    rw [← hinv_eq, one_div_pow]
    exact one_div_le_one_div_of_le (pow_pos hbase_pos m) hpow_m
  refine ⟨hout, ?_⟩
  dsimp [T_in]
  rw [pow_add, pow_add, pow_add, pow_one]
  have hnL_le : (n : ℝ) * (L : ℝ) ≤ (2 : ℝ) ^ en * (2 : ℝ) ^ eL * 2 := by
    calc (n : ℝ) * (L : ℝ)
        ≤ (2 : ℝ) ^ en * (2 : ℝ) ^ eL :=
          mul_le_mul hn_pow hL_pow L.coe_nonneg (by positivity)
      _ ≤ _ := by linarith [show 0 < (2 : ℝ) ^ en * (2 : ℝ) ^ eL by positivity]
  calc (n : ℝ) * (L : ℝ) / ((2 : ℝ) ^ T_out * (2 : ℝ) ^ en * (2 : ℝ) ^ eL * 2)
      = ((n : ℝ) * (L : ℝ) / ((2 : ℝ) ^ en * (2 : ℝ) ^ eL * 2)) *
          (1 / (2 : ℝ) ^ T_out) := by ring
    _ ≤ 1 * cdfpaDelta n m L ε α :=
        mul_le_mul ((div_le_one (by positivity)).mpr hnL_le) hout (by positivity) zero_le_one
    _ = cdfpaDelta n m L ε α := one_mul _

theorem cdfpaSteps_bounds {n m : ℕ} (hn : 2 ≤ n) {L : ℝ≥0} (hL1 : 1 ≤ (L : ℝ))
    {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) :
    1 / (2 : ℝ) ^ cdfpaOuterSteps n m L ε α ≤ cdfpaDelta n m L ε α ∧
      (n : ℝ) * (L : ℝ) / (2 : ℝ) ^ cdfpaInnerSteps n m L ε α ≤ cdfpaDelta n m L ε α := by
  have hclog_bound : ∀ r : ℝ, 0 < r → r ≤ (2 : ℝ) ^ Nat.clog 2 ⌈r⌉₊ := fun r _ ↦ by
    calc r ≤ (⌈r⌉₊ : ℝ) := Nat.le_ceil r
      _ ≤ ((2 ^ Nat.clog 2 ⌈r⌉₊ : ℕ) : ℝ) := by exact_mod_cast Nat.le_pow_clog (by decide) ⌈r⌉₊
      _ = (2 : ℝ) ^ Nat.clog 2 ⌈r⌉₊ := by push_cast; rfl
  exact cdfpaSteps_bounds_of_pow hn hL1 hε hα
    (by exact_mod_cast Nat.le_pow_clog (by decide) n)
    (hclog_bound (L : ℝ) (by linarith))
    (hclog_bound (1 / ε) (by positivity))
    (hclog_bound (1 / α) (by positivity))

/-- Query the perturbed CDF `F'(x) = δ₀ * projIcc(x) + (1 - δ₀) * F(x)` via `1` oracle query to
`F`. -/
noncomputable def queryPerturbedCDF (δ₀ x : ℝ) : Cslib.OracleComp CDFOracleSpec ℝ :=
  queryCDF x >>= fun fx ↦
    pure (δ₀ * (projIcc (0 : ℝ) 1 zero_le_one x : ℝ) + (1 - δ₀) * fx)

/-- Evaluate `cdfWinProb n F' x y` via `2` oracle queries to `F`. -/
noncomputable def queryCDFWinProb (n : ℕ) (δ₀ x y : ℝ) : Cslib.OracleComp CDFOracleSpec ℝ :=
  queryPerturbedCDF δ₀ x >>= fun fx ↦
    queryPerturbedCDF δ₀ y >>= fun fy ↦
      pure (tieWinPoly n fx fy)

/-- Oracle computation implementing `T_in` steps of `bisectInner` (`2 * T_in` queries). -/
noncomputable def bisectInnerOracle (n : ℕ) (δ₀ b_lo s_hi U_hi : ℝ) :
    ℕ → ℝ × ℝ → Cslib.OracleComp CDFOracleSpec (ℝ × ℝ)
  | 0, lh => pure lh
  | t + 1, lh =>
      let mid := (lh.1 + lh.2) / 2
      queryCDFWinProb n δ₀ mid s_hi >>= fun w ↦
        let next := @ite (ℝ × ℝ) ((s_hi - b_lo) * w ≤ U_hi) (Classical.propDecidable _)
          (mid, lh.2) (lh.1, mid)
        bisectInnerOracle n δ₀ b_lo s_hi U_hi t next

/-- Oracle computation implementing a single backward step of `compStrat`
(`≤ 2 * T_in + 6` queries). -/
noncomputable def compStratStepOracle (n : ℕ) (δ₀ : ℝ) (T_in : ℕ) (sU : ℝ × ℝ) (b_i : ℝ) :
    Cslib.OracleComp CDFOracleSpec (ℝ × ℝ) :=
  let s_next := sU.1
  let U_next := sU.2
  queryCDFWinProb n δ₀ s_next s_next >>= fun w_top ↦
    @ite _ ((s_next - b_i) * w_top ≤ U_next) (Classical.propDecidable _)
      (pure (s_next, U_next))
      (queryCDFWinProb n δ₀ b_i s_next >>= fun w_bot ↦
        @ite _ (U_next ≤ (s_next - b_i) * w_bot) (Classical.propDecidable _)
          (pure (b_i, 0))
          (bisectInnerOracle n δ₀ b_i s_next U_next T_in (b_i, s_next) >>= fun lh ↦
            let s_i := (lh.1 + lh.2) / 2
            queryCDFWinProb n δ₀ s_i s_next >>= fun w_mid ↦
              pure (s_i, (s_i - b_i) * w_mid)))

/-- Oracle computation computing `(compStratJumps, s_curr, U_curr)` after `k` backward steps. -/
noncomputable def compStratOracleAux (n : ℕ) (δ₀ : ℝ) {m₁ : ℕ} (B : DiscreteBids m₁)
    (T_in : ℕ) (U_top : ℝ) :
    ℕ → Cslib.OracleComp CDFOracleSpec ((Fin (m₁ + 2) → ℝ) × ℝ × ℝ)
  | 0 => pure (fun _ ↦ 1, 1, U_top)
  | k + 1 =>
      compStratOracleAux n δ₀ B T_in U_top k >>= fun prev ↦
        if hk : k ≤ m₁ then
          compStratStepOracle n δ₀ T_in prev.2 (B.bids ⟨m₁ - k, by omega⟩) >>= fun next ↦
            pure (fun j ↦ if j.val = m₁ - k then next.1 else prev.1 j, next.1, next.2)
        else
          pure prev

/-- Oracle computation implementing `compStratJumps`. -/
noncomputable def compStratOracle (n : ℕ) (δ₀ : ℝ) {m₁ : ℕ} (B : DiscreteBids m₁)
    (T_in : ℕ) (U_top : ℝ) : Cslib.OracleComp CDFOracleSpec (Fin (m₁ + 2) → ℝ) :=
  compStratOracleAux n δ₀ B T_in U_top (m₁ + 1) >>= fun res ↦ pure res.1

/-- Oracle computation implementing `t` iterations of `cdfpaOuterState`. -/
noncomputable def cdfpaOuterOracleLoop (n : ℕ) (δ₀ : ℝ) {m₁ : ℕ} (B : DiscreteBids m₁)
    (T_in : ℕ) :
    ℕ → ℝ × ℝ × (Fin (m₁ + 2) → ℝ) →
      Cslib.OracleComp CDFOracleSpec (ℝ × ℝ × (Fin (m₁ + 2) → ℝ))
  | 0, st => pure st
  | t + 1, st =>
      let U_mid := (st.1 + st.2.1) / 2
      compStratOracle n δ₀ B T_in U_mid >>= fun s_mid ↦
        let next := @ite (ℝ × ℝ × (Fin (m₁ + 2) → ℝ)) (s_mid 0 = 0) (Classical.propDecidable _)
          (U_mid, st.2.1, st.2.2) (st.1, U_mid, s_mid)
        cdfpaOuterOracleLoop n δ₀ B T_in t next

/-- Complete Black-Box adaptive oracle algorithm for **Theorem 4.1** (`arxiv-FPA.tex:745`):
* for `1 ≤ ε`, returns `B.trivialJumpStrategy` with `0` queries;
* for `0 < ε < 1`, runs `Algorithm 1` on the `δ₀`-perturbed oracle `F'` (`δ₀ = ε / (3 * n)`). -/
noncomputable def cdfpaBlackBoxOracleProg (n : ℕ) {m₁ : ℕ} (B : DiscreteBids m₁) (L : ℝ≥0)
    (ε : ℝ) : Cslib.OracleComp CDFOracleSpec (Fin (m₁ + 2) → ℝ) :=
  @ite _ (1 ≤ ε) (Classical.propDecidable _)
    (pure B.trivialJumpStrategy.jumps)
    (let δ₀ := ε / (3 * (n : ℝ))
     let T_out := cdfpaOuterSteps n (m₁ + 1) L δ₀ B.minGap
     let T_in := cdfpaInnerSteps n (m₁ + 1) L δ₀ B.minGap
     compStratOracle n δ₀ B T_in 1 >>= fun s_init ↦
       cdfpaOuterOracleLoop n δ₀ B T_in T_out (0, 1, s_init) >>= fun st ↦
         pure (fun i ↦ if i = 0 then 0 else st.2.2 i))

/-- Polynomial-in-`(n, m, log L, log(1/ε), log(1/α))` query budget of `cdfpaBlackBoxOracleProg`. -/
noncomputable def cdfpaBlackBoxQueryBound (n m : ℕ) (L : ℝ≥0) (ε α : ℝ) : ℕ :=
  let δ₀ := ε / (3 * (n : ℝ))
  let T_out := cdfpaOuterSteps n m L δ₀ α
  let T_in := cdfpaInnerSteps n m L δ₀ α
  (T_out + 1) * (m * (2 * T_in + 6))

private lemma isQueryBounded_compStratOracle (n : ℕ) (δ₀ : ℝ) {m₁ : ℕ} (B : DiscreteBids m₁)
    (T_in : ℕ) (U_top : ℝ) :
    (compStratOracle n δ₀ B T_in U_top).IsQueryBounded ((m₁ + 1) * (2 * T_in + 6)) := by
  have hq_pert : ∀ x, (queryPerturbedCDF δ₀ x).IsQueryBounded 1 := fun x ↦ by
    simpa [queryPerturbedCDF] using (isQueryBounded_queryCDF x).bind fun fx ↦
      Cslib.OracleComp.IsCostBounded.pure
        (δ₀ * (projIcc (0 : ℝ) 1 zero_le_one x : ℝ) + (1 - δ₀) * fx) 0
  have hq_win : ∀ x y, (queryCDFWinProb n δ₀ x y).IsQueryBounded 2 := fun x y ↦ by
    simpa [queryCDFWinProb] using (hq_pert x).bind fun fx ↦
      (hq_pert y).bind fun fy ↦
        Cslib.OracleComp.IsCostBounded.pure (tieWinPoly n fx fy) 0
  have hq_bis : ∀ b_lo s_hi U_hi t lh,
      (bisectInnerOracle n δ₀ b_lo s_hi U_hi t lh).IsQueryBounded (2 * t) := by
    intro b_lo s_hi U_hi t
    induction t with
    | zero => intro lh; exact Cslib.OracleComp.IsCostBounded.pure lh _
    | succ t ih =>
      intro lh
      dsimp only [bisectInnerOracle]
      exact ((hq_win ((lh.1 + lh.2) / 2) s_hi).bind fun w ↦
        ih (@ite (ℝ × ℝ) ((s_hi - b_lo) * w ≤ U_hi) (Classical.propDecidable _)
          ((lh.1 + lh.2) / 2, lh.2) (lh.1, (lh.1 + lh.2) / 2))).mono (by omega)
  have hq_step : ∀ sU b_i,
      (compStratStepOracle n δ₀ T_in sU b_i).IsQueryBounded (2 * T_in + 6) := by
    intro sU b_i
    dsimp only [compStratStepOracle]
    refine ((hq_win sU.1 sU.1).bind (m := 2 + (2 * T_in + 2)) fun w_top ↦ ?_).mono (by omega)
    by_cases h1 : (sU.1 - b_i) * w_top ≤ sU.2
    · simp only [h1, ↓reduceIte]
      exact Cslib.OracleComp.IsCostBounded.pure _ (2 + (2 * T_in + 2))
    · simp only [h1, ↓reduceIte]
      refine (hq_win b_i sU.1).bind (m := 2 * T_in + 2) fun w_bot ↦ ?_
      by_cases h2 : sU.2 ≤ (sU.1 - b_i) * w_bot
      · simp only [h2, ↓reduceIte]
        exact Cslib.OracleComp.IsCostBounded.pure _ (2 * T_in + 2)
      · simp only [h2, ↓reduceIte]
        simpa [Nat.add_assoc] using
          (hq_bis b_i sU.1 sU.2 T_in (b_i, sU.1)).bind fun lh ↦
            (hq_win ((lh.1 + lh.2) / 2) sU.1).bind fun w_mid ↦
              Cslib.OracleComp.IsCostBounded.pure (((lh.1 + lh.2) / 2),
                (((lh.1 + lh.2) / 2) - b_i) * w_mid) 0
  have hq_aux : ∀ k : ℕ,
      (compStratOracleAux n δ₀ B T_in U_top k).IsQueryBounded (k * (2 * T_in + 6)) := by
    intro k
    induction k with
    | zero => exact Cslib.OracleComp.IsCostBounded.pure _ _
    | succ k ih =>
      dsimp only [compStratOracleAux]
      refine (ih.bind (m := 2 * T_in + 6 + 0) fun prev ↦ ?_).mono (by ring_nf; omega)
      by_cases hk : k ≤ m₁
      · simp only [hk, ↓reduceDIte]
        exact (hq_step prev.2 _).bind fun next ↦
          Cslib.OracleComp.IsCostBounded.pure _ 0
      · simp only [hk, ↓reduceDIte]
        exact Cslib.OracleComp.IsCostBounded.pure prev (2 * T_in + 6 + 0)
  dsimp only [compStratOracle]
  simpa using (hq_aux (m₁ + 1)).bind fun res ↦ Cslib.OracleComp.IsCostBounded.pure res.1 0

/-- **Theorem 4.1, Black-Box Model (`arxiv-FPA.tex:745`)**: In the black-box CDF query model, for
every `n ≥ 2`, `B : DiscreteBids m₁` (`m = m₁ + 1` bids, minimum gap `α = B.minGap`), `L`-Lipschitz
`F : ContinuousCDF`, and `ε > 0`, `cdfpaBlackBoxOracleProg n B L ε` makes at most
`cdfpaBlackBoxQueryBound n (m₁ + 1) L ε B.minGap = poly(n, m, log L, log(1/ε), log(1/α))` adaptive
queries to `F` and outputs jump points defining a monotone, no-overbidding `ε`-approximate
symmetric BNE under `F.measure`. -/
theorem cdfpa_blackBox_main {n m₁ : ℕ} (hn : 2 ≤ n) (B : DiscreteBids m₁) (F : ContinuousCDF)
    {L : ℝ≥0} (hF_lip : LipschitzOnWith L F (Icc (0 : ℝ) 1)) {ε : ℝ} (hε : 0 < ε) :
    let prog := cdfpaBlackBoxOracleProg n B L ε
    let s := runCDFOracle F prog
    prog.IsQueryBounded (cdfpaBlackBoxQueryBound n (m₁ + 1) L ε B.minGap) ∧
      ∃ (hs0 : s 0 = 0) (hsl : s (Fin.last (m₁ + 1)) = 1) (hsm : Monotone s),
        IsMonotoneNoOverbiddingApproxBNE n F.measure B.bidSet ε
          (B.toJumpStrategy s hs0 hsl hsm).eval := by
  dsimp only
  by_cases hε1_ge : 1 ≤ ε
  · refine ⟨?_, ?_⟩
    · simp only [cdfpaBlackBoxOracleProg, hε1_ge, ↓reduceIte]
      exact Cslib.OracleComp.IsCostBounded.pure _ _
    · have hrun : runCDFOracle F (cdfpaBlackBoxOracleProg n B L ε) =
          B.trivialJumpStrategy.jumps := by
        simp only [cdfpaBlackBoxOracleProg, hε1_ge, ↓reduceIte, runCDFOracle_pure]
      rw [hrun]
      refine ⟨B.trivialJumpStrategy.jumps_zero, B.trivialJumpStrategy.jumps_last,
        B.trivialJumpStrategy.jumps_mono, ?_⟩
      rw [B.toJumpStrategy_jumps_trivialJumpStrategy]
      exact cdfpa_trivial_bne_of_one_le (n := n) (by omega) F.support_subset B hε1_ge
  · have hε1 : ε < 1 := not_le.mp hε1_ge
    set δ₀ := ε / (3 * (n : ℝ))
    have hδ0 : 0 < δ₀ := by positivity
    have hδ1 : δ₀ < 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      rw [div_lt_one (by positivity)]; linarith
    let F' := perturbedStronglyIncCDF F hδ0 hδ1
    obtain ⟨_, hF'_lip, hF'_strong, htransfer⟩ :=
      cdfpa_wlog_strongly_increasing (m₁ := m₁) hn F hF_lip hε hε1
    set T_out := cdfpaOuterSteps n (m₁ + 1) L δ₀ B.minGap
    set T_in := cdfpaInnerSteps n (m₁ + 1) L δ₀ B.minGap
    -- 1. Query bound:
    have hqb : (cdfpaBlackBoxOracleProg n B L ε).IsQueryBounded
        (cdfpaBlackBoxQueryBound n (m₁ + 1) L ε B.minGap) := by
      simp only [cdfpaBlackBoxOracleProg, hε1_ge, ↓reduceIte]
      have hloop : ∀ t st,
          (cdfpaOuterOracleLoop n δ₀ B T_in t st).IsQueryBounded
            (t * ((m₁ + 1) * (2 * T_in + 6))) := by
        intro t
        induction t with
        | zero => intro st; exact Cslib.OracleComp.IsCostBounded.pure st _
        | succ t ih =>
          intro st
          dsimp only [cdfpaOuterOracleLoop]
          exact ((isQueryBounded_compStratOracle n δ₀ B T_in
            ((st.1 + st.2.1) / 2)).bind fun s_mid ↦ ih _).mono (by ring_nf; omega)
      refine (((isQueryBounded_compStratOracle n δ₀ B T_in 1).bind fun s_init ↦
        (hloop T_out (0, 1, s_init)).bind fun st ↦
          Cslib.OracleComp.IsCostBounded.pure
            (fun i : Fin (m₁ + 2) ↦ if i = 0 then (0 : ℝ) else st.2.2 i) 0)).mono ?_
      dsimp [cdfpaBlackBoxQueryBound, δ₀, T_out, T_in]
      ring_nf; omega
    -- 2. Exact equivalence of `runCDFOracle F` with `cdfpaOuterJumps n F' B T_in T_out`:
    have hrun_win : ∀ x y, runCDFOracle F (queryCDFWinProb n δ₀ x y) = cdfWinProb n F' x y := by
      intro x y
      simp only [queryCDFWinProb, queryPerturbedCDF, runCDFOracle_bind,
        runCDFOracle_queryCDF, runCDFOracle_pure]
      exact (cdfWinProb_eq_tieWinPoly_of_eq (F := F') (x := x) (y := y)
        (perturbedStronglyIncCDF_apply F hδ0 hδ1 x)
        (perturbedStronglyIncCDF_apply F hδ0 hδ1 y)).symm
    have hrun_bis : ∀ b_lo s_hi U_hi t lh,
        runCDFOracle F (bisectInnerOracle n δ₀ b_lo s_hi U_hi t lh) =
          (bisectInnerStep n F' b_lo s_hi U_hi)^[t] lh := by
      intro b_lo s_hi U_hi t
      induction t with
      | zero => intro lh; simp [bisectInnerOracle]
      | succ t ih =>
        intro lh
        rw [Function.iterate_succ_apply]
        simp only [bisectInnerOracle, runCDFOracle_bind, hrun_win]
        by_cases hle : (s_hi - b_lo) * cdfWinProb n F' ((lh.1 + lh.2) / 2) s_hi ≤ U_hi
        · simp only [hle, ↓reduceIte, ih, bisectInnerStep_of_le hle]
        · simp only [hle, ↓reduceIte, ih, bisectInnerStep_of_not_le hle]
    have hrun_step : ∀ sU b_i,
        runCDFOracle F (compStratStepOracle n δ₀ T_in sU b_i) =
          compStratStep n F' T_in sU b_i := by
      intro sU b_i
      dsimp only [compStratStepOracle]
      rw [runCDFOracle_bind, hrun_win]
      by_cases h1 : (sU.1 - b_i) * cdfWinProb n F' sU.1 sU.1 ≤ sU.2
      · simp only [h1, ↓reduceIte, runCDFOracle_pure, compStratStep_of_le h1]
      · simp only [h1, ↓reduceIte, runCDFOracle_bind, hrun_win]
        by_cases h2 : sU.2 ≤ (sU.1 - b_i) * cdfWinProb n F' b_i sU.1
        · simp only [h2, ↓reduceIte, runCDFOracle_pure, compStratStep_of_not_le_of_le h1 h2]
        · simp only [h2, ↓reduceIte, runCDFOracle_bind, hrun_bis, hrun_win,
            runCDFOracle_pure, compStratStep_of_not_le_of_not_le h1 h2, bisectInner_eq]
    have hrun_aux : ∀ k : ℕ, k ≤ m₁ + 1 →
        ∀ U_top : ℝ,
          (runCDFOracle F (compStratOracleAux n δ₀ B T_in U_top k)).2 =
            compStratState n F' B T_in U_top k ∧
          ∀ j : Fin (m₁ + 2), m₁ + 1 - k ≤ j.val →
            (runCDFOracle F (compStratOracleAux n δ₀ B T_in U_top k)).1 j =
              compStratJumps n F' B T_in U_top j := by
      intro k
      induction k with
      | zero =>
        intro _ U_top
        simp only [compStratOracleAux, runCDFOracle_pure]
        refine ⟨(compStratState_zero n F' B T_in U_top).symm, fun j hj ↦ ?_⟩
        have hlast : j = Fin.last (m₁ + 1) := by ext; have := j.is_lt; dsimp; omega
        subst hlast
        exact (compStrat_last n F' B T_in U_top).1.symm
      | succ k ih =>
        intro hk U_top
        have hk_le : k ≤ m₁ := by omega
        obtain ⟨hprev_st, hprev_vec⟩ := ih (by omega) U_top
        simp only [compStratOracleAux, runCDFOracle_bind, hk_le, ↓reduceDIte,
          runCDFOracle_pure, hrun_step, hprev_st]
        refine ⟨(compStratState_succ_of_le n F' B T_in U_top hk_le).symm, fun j hj ↦ ?_⟩
        by_cases hj_eq : j.val = m₁ - k
        · simp only [hj_eq, ↓reduceIte, compStratJumps_apply]
          have hsub : m₁ + 1 - (m₁ - k) = k + 1 := by omega
          rw [hsub, compStratState_succ_of_le n F' B T_in U_top hk_le]
        · simp only [hj_eq, ↓reduceIte]
          exact hprev_vec j (by omega)
    have hrun_comp : ∀ U_top : ℝ,
        runCDFOracle F (compStratOracle n δ₀ B T_in U_top) =
          compStratJumps n F' B T_in U_top := by
      intro U_top
      ext j
      simpa only [compStratOracle, runCDFOracle_bind, runCDFOracle_pure] using
        (hrun_aux (m₁ + 1) le_rfl U_top).2 j (by omega)
    have hrun_loop : ∀ t st,
        runCDFOracle F (cdfpaOuterOracleLoop n δ₀ B T_in t st) =
          (cdfpaOuterStep n F' B T_in)^[t] st := by
      intro t
      induction t with
      | zero => intro st; simp [cdfpaOuterOracleLoop]
      | succ t ih =>
        intro st
        rw [Function.iterate_succ_apply]
        simp only [cdfpaOuterOracleLoop, runCDFOracle_bind, hrun_comp]
        by_cases hz : compStratJumps n F' B T_in ((st.1 + st.2.1) / 2) 0 = 0
        · simp only [hz, ↓reduceIte, ih, cdfpaOuterStep_of_eq_zero hz]
        · simp only [hz, ↓reduceIte, ih, cdfpaOuterStep_of_ne_zero hz]
    have hstate_eq : ∀ t,
        (cdfpaOuterStep n F' B T_in)^[t] (0, 1, compStratJumps n F' B T_in 1) =
          cdfpaOuterState n F' B T_in t := by
      intro t; induction t with
      | zero => rw [cdfpaOuterState_zero]; rfl
      | succ t ih => rw [Function.iterate_succ_apply', ih, cdfpaOuterState_succ]
    have hrun_prog : runCDFOracle F (cdfpaBlackBoxOracleProg n B L ε) =
        cdfpaOuterJumps n F' B T_in T_out := by
      ext i
      simp only [cdfpaBlackBoxOracleProg, hε1_ge, ↓reduceIte, runCDFOracle_bind,
        runCDFOracle_pure]
      rw [show ε / (3 * (n : ℝ)) = δ₀ from rfl,
        show cdfpaOuterSteps n (m₁ + 1) L δ₀ B.minGap = T_out from rfl,
        show cdfpaInnerSteps n (m₁ + 1) L δ₀ B.minGap = T_in from rfl,
        hrun_comp, hrun_loop, hstate_eq, cdfpaOuterJumps_eq_ite]
    -- 3. Correctness via `cdfpa_outer_correct` + `htransfer`:
    have hL1 : 1 ≤ (L : ℝ) := one_le_of_lipschitz_continuousCDF F hF_lip
    obtain ⟨hT_out_bd, hT_in_bd⟩ := cdfpaSteps_bounds (m := m₁ + 1) hn hL1 hδ0 B.minGap_pos
    obtain ⟨hs0, hsl, hsm, hbne_F'⟩ :=
      cdfpa_outer_correct hn F' hF'_lip hδ0 hδ1.le hF'_strong B hT_out_bd hT_in_bd
    rw [hrun_prog]
    refine ⟨hqb, hs0, hsl, hsm, ?_⟩
    let S_out := B.toJumpStrategy (cdfpaOuterJumps n F' B T_in T_out) hs0 hsl hsm
    have hbne_F : IsSymmetricApproxBNE n F.measure B.bidSet ε S_out.eval := by
      have h := htransfer S_out (by rw [B.bidSet_toJumpStrategy]; exact hbne_F'.1)
      rwa [B.bidSet_toJumpStrategy] at h
    exact ⟨hbne_F, hbne_F'.2.1, hbne_F'.2.2⟩

end Papers.arxiv_2603_24317
