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

public import Papers.arxiv_2603_24317.Lipschitz

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Cdf

/-!
# Section 4 (Part 1): Discrete-Bid First-Price Auction Characterization and WLOG Perturbation

This module formalizes the structural results of Section 4 (`sec:CDFPA`) of Filos-Ratsikas,
Giannakopoulos, Hollender, and Kokkalis (`arXiv:2603.24317`):

* **Discrete bidding space (`DiscreteBids`)**: `m = m₁ + 1` strictly increasing bids
  `0 = b₀ < b₁ < ⋯ < b_{m₁} < 1` with auxiliary top endpoint `b_{m₁ + 1} = 1` and minimum gap
  `α = min_{0 ≤ i ≤ m₁} (b_{i+1} - b_i) > 0` (`minGap_pos`, `minGap_le_one`, `minGap_le_half`).
* **Lemma 4.2 (`lem:utility-deltafunc`, `arxiv-FPA.tex:761`)**: `cdfpa_utility_deltafunc`, recalling
  Chwe's closed-form interim utility formula from `PaperLib`.
* **Proposition 4.7 (`prop:characterize-approx-equilibrium`, `arxiv-FPA.tex:955`)**:
  `cdfpa_characterize_approx_equilibrium` — jump-point approximate indifference conditions imply a
  monotone, no-overbidding `2 * γ * m`-BNE.
* **Lemma 4.3 (`lem:wlog-strongly-increasing`, `arxiv-FPA.tex:792`)**:
  `cdfpa_trivial_bne_of_one_le` (for `ε ≥ 1`) and `cdfpa_wlog_strongly_increasing` (for
  `0 < ε < 1`, reducing general `L`-Lipschitz priors to `δ₀`-strongly increasing `L`-Lipschitz
  priors `F'(x) = δ₀ x + (1 - δ₀) F(x)` with `δ₀ = ε / (3 * n)`).
-/

public section

open MeasureTheory PaperLib PaperLib.FirstPriceAuction ProbabilityTheory Set
open scoped NNReal

namespace Papers.arxiv_2603_24317

/-! ### 1. Discrete bidding space and minimum bid gap `α` -/

/-- Ordered finite bidding space `B = {b₀, ..., b_{m₁}}` of size `m = m₁ + 1 ≥ 1` satisfying
`0 = b₀ < b₁ < ⋯ < b_{m₁} < 1` (§4, p. 15). -/
@[ext]
structure DiscreteBids (m₁ : ℕ) where
  /-- Strictly increasing bid levels `b₀, ..., b_{m₁}`. -/
  bids : Fin (m₁ + 1) → ℝ
  /-- Lowest bid is `0`. -/
  bids_zero : bids 0 = 0
  /-- Highest bid is strictly less than `1`. -/
  bids_last_lt_one : bids (Fin.last m₁) < 1
  /-- Bids are strictly increasing. -/
  bids_strictMono : StrictMono bids

namespace DiscreteBids

variable {m₁ : ℕ}

/-- Finite set of bids `{b₀, ..., b_{m₁}}`. -/
@[expose]
def bidSet (B : DiscreteBids m₁) : Set ℝ :=
  Set.range B.bids

/-- Extended bid array `b₀, ..., b_{m₁}, b_{m₁ + 1} := 1` (§4.2, `arxiv-FPA.tex:812`). -/
def extBid (B : DiscreteBids m₁) (i : Fin (m₁ + 2)) : ℝ :=
  if h : i.val < m₁ + 1 then B.bids ⟨i.val, h⟩ else 1

theorem extBid_of_lt (B : DiscreteBids m₁) {i : Fin (m₁ + 2)} (hi : i.val < m₁ + 1) :
    B.extBid i = B.bids ⟨i.val, hi⟩ := by
  simp [extBid, hi]

theorem extBid_of_not_lt (B : DiscreteBids m₁) {i : Fin (m₁ + 2)} (hi : ¬i.val < m₁ + 1) :
    B.extBid i = 1 := by
  simp [extBid, hi]

@[simp]
theorem extBid_castSucc (B : DiscreteBids m₁) (i : Fin (m₁ + 1)) :
    B.extBid i.castSucc = B.bids i := by
  simp [extBid, i.is_lt]

@[simp]
theorem extBid_zero (B : DiscreteBids m₁) : B.extBid 0 = 0 := by
  simpa [extBid] using B.bids_zero

@[simp]
theorem extBid_last (B : DiscreteBids m₁) : B.extBid (Fin.last (m₁ + 1)) = 1 := by
  simp [extBid]

theorem extBid_strictMono (B : DiscreteBids m₁) : StrictMono B.extBid := by
  intro i j hij
  dsimp [extBid]
  by_cases hi : i.val < m₁ + 1
  · by_cases hj : j.val < m₁ + 1
    · simp only [hi, hj, ↓reduceDIte]
      exact B.bids_strictMono (Fin.lt_def.mpr hij)
    · simp only [hi, hj, ↓reduceDIte]
      exact (B.bids_strictMono.monotone (Fin.le_last ⟨i.val, hi⟩)).trans_lt B.bids_last_lt_one
  · exfalso
    have : j.val < m₁ + 2 := j.is_lt
    have : i.val < j.val := hij
    omega

/-- Minimum bid gap `α := min_{0 ≤ i ≤ m₁} (b_{i+1} - b_i)` (`arxiv-FPA.tex:821`). -/
noncomputable def minGap (B : DiscreteBids m₁) : ℝ :=
  (Finset.univ : Finset (Fin (m₁ + 1))).inf' Finset.univ_nonempty
    fun i ↦ B.extBid i.succ - B.extBid i.castSucc

theorem le_minGap_iff (B : DiscreteBids m₁) {r : ℝ} :
    r ≤ B.minGap ↔ ∀ i : Fin (m₁ + 1), r ≤ B.extBid i.succ - B.extBid i.castSucc := by
  simp [minGap, Finset.le_inf'_iff]

theorem minGap_le (B : DiscreteBids m₁) (i : Fin (m₁ + 1)) :
    B.minGap ≤ B.extBid i.succ - B.extBid i.castSucc :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem minGap_pos (B : DiscreteBids m₁) : 0 < B.minGap :=
  (Finset.lt_inf'_iff _).mpr fun _ _ ↦ sub_pos.mpr (B.extBid_strictMono Fin.castSucc_lt_succ)

theorem minGap_le_one (B : DiscreteBids m₁) : B.minGap ≤ 1 := by
  calc B.minGap
      ≤ B.extBid (0 : Fin (m₁ + 1)).succ - B.extBid (0 : Fin (m₁ + 1)).castSucc := B.minGap_le 0
    _ ≤ B.extBid (Fin.last (m₁ + 1)) - B.extBid 0 :=
        sub_le_sub_right (B.extBid_strictMono.monotone (Fin.le_last _)) _
    _ = 1 := by simp

/-- When there are at least `2` bids (`1 ≤ m₁`), `minGap ≤ 1 / 2` because the first two bid gaps
sum to `b₂ - b₀ ≤ 1`. -/
theorem minGap_le_half (B : DiscreteBids m₁) (hm : 1 ≤ m₁) : B.minGap ≤ 1 / 2 := by
  let i₀ : Fin (m₁ + 1) := ⟨0, by omega⟩
  let i₁ : Fin (m₁ + 1) := ⟨1, by omega⟩
  have h0 : B.minGap ≤ B.extBid i₀.succ - B.extBid i₀.castSucc := B.minGap_le i₀
  have h1 : B.minGap ≤ B.extBid i₁.succ - B.extBid i₁.castSucc := B.minGap_le i₁
  have hmid : i₀.succ = i₁.castSucc := by ext; simp [i₀, i₁]
  have htop : B.extBid i₁.succ ≤ 1 := by
    rw [← B.extBid_last]
    exact B.extBid_strictMono.monotone (Fin.le_last _)
  have hbot : B.extBid i₀.castSucc = 0 := B.extBid_zero
  rw [hmid] at h0
  linarith

/-- Package jump points `s : Fin (m₁ + 2) → ℝ` with `B` into a `JumpStrategy m₁`. -/
def toJumpStrategy (B : DiscreteBids m₁) (s : Fin (m₁ + 2) → ℝ)
    (hs0 : s 0 = 0) (hsl : s (Fin.last (m₁ + 1)) = 1) (hsm : Monotone s) :
    JumpStrategy m₁ where
  bids := B.bids
  jumps := s
  bids_zero := B.bids_zero
  bids_last_lt_one := B.bids_last_lt_one
  bids_strictMono := B.bids_strictMono
  jumps_zero := hs0
  jumps_last := hsl
  jumps_mono := hsm

@[simp]
theorem bidSet_toJumpStrategy (B : DiscreteBids m₁) (s : Fin (m₁ + 2) → ℝ)
    (hs0 : s 0 = 0) (hsl : s (Fin.last (m₁ + 1)) = 1) (hsm : Monotone s) :
    (B.toJumpStrategy s hs0 hsl hsm).bidSet = B.bidSet := by
  rfl

@[simp]
theorem bids_toJumpStrategy (B : DiscreteBids m₁) (s : Fin (m₁ + 2) → ℝ)
    (hs0 : s 0 = 0) (hsl : s (Fin.last (m₁ + 1)) = 1) (hsm : Monotone s) :
    (B.toJumpStrategy s hs0 hsl hsm).bids = B.bids := by
  rfl

@[simp]
theorem jumps_toJumpStrategy (B : DiscreteBids m₁) (s : Fin (m₁ + 2) → ℝ)
    (hs0 : s 0 = 0) (hsl : s (Fin.last (m₁ + 1)) = 1) (hsm : Monotone s) :
    (B.toJumpStrategy s hs0 hsl hsm).jumps = s := by
  rfl

/-- Trivial all-zero jump strategy `s = (0, 1, ..., 1)` where every valuation in `[0, 1]` bids `0`
(`Lemma 4.3` case `ε ≥ 1`). -/
def trivialJumpStrategy (B : DiscreteBids m₁) : JumpStrategy m₁ :=
  B.toJumpStrategy (fun k ↦ if k = 0 then 0 else 1) (by simp)
    (by simp [Fin.ext_iff])
    (fun i j hij ↦ by
      dsimp
      by_cases hi : i = 0
      · subst hi; simp only [↓reduceIte]; split_ifs <;> norm_num
      · have hj : j ≠ 0 := fun hj0 ↦ hi (Fin.le_zero_iff.mp (hj0 ▸ hij))
        simp [hi, hj])

theorem jumps_trivialJumpStrategy (B : DiscreteBids m₁) (k : Fin (m₁ + 2)) :
    B.trivialJumpStrategy.jumps k = if k = 0 then 0 else 1 := by
  rfl

@[simp]
theorem toJumpStrategy_jumps_trivialJumpStrategy (B : DiscreteBids m₁)
    (hs0 : B.trivialJumpStrategy.jumps 0 = 0)
    (hsl : B.trivialJumpStrategy.jumps (Fin.last (m₁ + 1)) = 1)
    (hsm : Monotone B.trivialJumpStrategy.jumps) :
    B.toJumpStrategy B.trivialJumpStrategy.jumps hs0 hsl hsm = B.trivialJumpStrategy := by
  rfl

end DiscreteBids

/-- Rational discrete bidding space `RationalDiscreteBids m₁` (with `DiscreteBids m₁` real cast). -/
@[ext]
structure RationalDiscreteBids (m₁ : ℕ) where
  /-- Rational bids `0 = b_0 < b_1 < ... < b_{m₁} < 1`. -/
  bids : Fin (m₁ + 1) → ℚ
  /-- Lowest bid is `0`. -/
  bids_zero : bids 0 = 0
  /-- Highest bid is `< 1`. -/
  bids_last_lt_one : bids (Fin.last m₁) < 1
  /-- Bids are strictly increasing. -/
  bids_strictMono : StrictMono bids

/-- Induced real `DiscreteBids m₁` of `RationalDiscreteBids m₁`. -/
def RationalDiscreteBids.toDiscreteBids {m₁ : ℕ} (B : RationalDiscreteBids m₁) :
    DiscreteBids m₁ where
  bids i := (B.bids i : ℝ)
  bids_zero := by simp [B.bids_zero]
  bids_last_lt_one := by exact_mod_cast B.bids_last_lt_one
  bids_strictMono := fun _ _ hij ↦ Rat.cast_lt.mpr (B.bids_strictMono hij)

@[simp]
theorem RationalDiscreteBids.bids_toDiscreteBids {m₁ : ℕ} (B : RationalDiscreteBids m₁)
    (i : Fin (m₁ + 1)) :
    B.toDiscreteBids.bids i = (B.bids i : ℝ) := by
  rfl

/-- Common-denominator lower bound on `B.toDiscreteBids.minGap`: the reciprocal of the product of
denominators of `List.ofFn B.bids` is at most `B.toDiscreteBids.minGap`. -/
theorem RationalDiscreteBids.inv_prod_den_le_minGap {m₁ : ℕ} (B_q : RationalDiscreteBids m₁) :
    (1 : ℝ) / (((List.ofFn B_q.bids).map Rat.den).prod : ℝ) ≤ B_q.toDiscreteBids.minGap := by
  let B := B_q.toDiscreteBids
  set bids_list := List.ofFn B_q.bids
  set D_b : ℕ := (bids_list.map Rat.den).prod
  have hDb_pos : 1 ≤ D_b := List.one_le_prod_of_one_le fun d hd ↦ by
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hd; exact q.pos
  rw [DiscreteBids.le_minGap_iff]
  intro i
  let lo_q : ℚ := B_q.bids i
  let hi_q : ℚ := if h : i.succ.val < m₁ + 1 then B_q.bids ⟨i.succ.val, h⟩ else 1
  have hcast_diff : B.extBid i.succ - B.extBid i.castSucc = ((hi_q - lo_q : ℚ) : ℝ) := by
    rw [B.extBid_castSucc]
    dsimp [B, DiscreteBids.extBid, hi_q, lo_q]
    split_ifs with h <;> simp
  have hlt_q : lo_q < hi_q := by
    dsimp [lo_q, hi_q]
    split_ifs with h
    · exact B_q.bids_strictMono (Fin.lt_def.mpr (by dsimp; omega))
    · exact (B_q.bids_strictMono.monotone (Fin.le_last i)).trans_lt B_q.bids_last_lt_one
  have hlo_dvd : lo_q.den ∣ D_b :=
    List.dvd_prod (List.mem_map_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩))
  have hhi_dvd : hi_q.den ∣ D_b := by
    dsimp [hi_q]
    split_ifs with h
    · exact List.dvd_prod (List.mem_map_of_mem (List.mem_ofFn.mpr ⟨⟨i.succ.val, h⟩, rfl⟩))
    · simp
  obtain ⟨k₁, hk₁⟩ := hlo_dvd
  obtain ⟨k₂, hk₂⟩ := hhi_dvd
  have hk₁_pos : 0 < k₁ := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hk₁; omega
  have hk₂_pos : 0 < k₂ := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hk₂; omega
  have hlo_eq : lo_q = ((lo_q.num * (k₁ : ℤ)) : ℚ) / (D_b : ℚ) := by
    have hk : (k₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk₁_pos.ne'
    rw [hk₁]
    push_cast
    rw [mul_div_mul_right _ _ hk, Rat.num_div_den]
  have hhi_eq : hi_q = ((hi_q.num * (k₂ : ℤ)) : ℚ) / (D_b : ℚ) := by
    have hk : (k₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk₂_pos.ne'
    rw [hk₂]
    push_cast
    rw [mul_div_mul_right _ _ hk, Rat.num_div_den]
  have hlt_z : lo_q.num * (k₁ : ℤ) < hi_q.num * (k₂ : ℤ) := by
    rw [hlo_eq, hhi_eq, div_lt_div_iff_of_pos_right (by positivity)] at hlt_q
    exact_mod_cast hlt_q
  have hge1 : (1 : ℚ) / (D_b : ℚ) ≤ hi_q - lo_q := by
    rw [hlo_eq, hhi_eq, ← sub_div, div_le_div_iff_of_pos_right (by positivity)]
    exact_mod_cast Int.sub_pos.mpr hlt_z
  rw [hcast_diff]
  have hreal : (((1 : ℚ) / (D_b : ℚ) : ℚ) : ℝ) ≤ ((hi_q - lo_q : ℚ) : ℝ) :=
    Rat.cast_le.mpr hge1
  simpa using hreal

/-! ### 2. Lemma 4.2 (`lem:utility-deltafunc`) -/

/-- **Lemma 4.2 (`lem:utility-deltafunc`, `arxiv-FPA.tex:761`)**: Under an atomless i.i.d. prior
`μ` supported in `[0, 1]` and a canonical jump-point strategy `S : JumpStrategy m₁`, a bidder's
interim utility from bidding `S.bids i` at valuation `v` is
`(v - S.bids i) * cdfWinProb n (cdf μ) (S.jumps i.castSucc) (S.jumps i.succ)`. -/
theorem cdfpa_utility_deltafunc {n m₁ : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hsupp : μ.support ⊆ Icc (0 : ℝ) 1)
    (S : JumpStrategy m₁) (i : Fin (m₁ + 1)) (v : ℝ) :
    interimUtility n μ S.eval (S.bids i) v =
      (v - S.bids i) * cdfWinProb n (cdf μ) (S.jumps i.castSucc) (S.jumps i.succ) :=
  PaperLib.FirstPriceAuction.interimUtility_jumpStrategy_eq hn hsupp S i v

/-! ### 3. Proposition 4.7 (`prop:characterize-approx-equilibrium`) -/

/-- **Proposition 4.7 (`prop:characterize-approx-equilibrium`, `arxiv-FPA.tex:955`)**: Let `γ ≥ 0`,
`n ≥ 1`, and `S : JumpStrategy m₁` (`m = m₁ + 1` bids). Suppose there exist utility values
`U : Fin (m₁ + 2) → ℝ` (with `U k ∈ [0, 1]`) such that for every `i : Fin (m₁ + 1)`:
1. If `S.jumps i.castSucc < S.jumps i.succ`, then
   `|interimUtility n μ S.eval (S.bids i) (S.jumps i.succ) - U i.succ| ≤ γ` and
   `|interimUtility n μ S.eval (S.bids i) (S.jumps i.castSucc) - U i.castSucc| ≤ γ`.
2. If `S.jumps i.castSucc = S.jumps i.succ`, then `U i.castSucc = U i.succ` and
   `interimUtility n μ S.eval (S.bids i) (S.jumps i.succ) ≤ U i.succ + γ`.
3. `S.bids i ≤ S.jumps i.castSucc`.

Then `S.eval` is a monotone, no-overbidding `(2 * γ * (m₁ + 1))`-approximate symmetric BNE. -/
theorem cdfpa_characterize_approx_equilibrium {n m₁ : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hsupp : μ.support ⊆ Icc (0 : ℝ) 1)
    {γ : ℝ} (hγ : 0 ≤ γ) (S : JumpStrategy m₁) (U : Fin (m₁ + 2) → ℝ)
    (hU_mem : ∀ k : Fin (m₁ + 2), U k ∈ Icc (0 : ℝ) 1)
    (hcond1 : ∀ i : Fin (m₁ + 1), S.jumps i.castSucc < S.jumps i.succ →
      |interimUtility n μ S.eval (S.bids i) (S.jumps i.succ) - U i.succ| ≤ γ ∧
      |interimUtility n μ S.eval (S.bids i) (S.jumps i.castSucc) - U i.castSucc| ≤ γ)
    (hcond2 : ∀ i : Fin (m₁ + 1), S.jumps i.castSucc = S.jumps i.succ →
      U i.castSucc = U i.succ ∧
      interimUtility n μ S.eval (S.bids i) (S.jumps i.succ) ≤ U i.succ + γ)
    (hcond3 : ∀ i : Fin (m₁ + 1), S.bids i ≤ S.jumps i.castSucc) :
    IsMonotoneNoOverbiddingApproxBNE n μ S.bidSet (2 * γ * ((m₁ + 1 : ℕ) : ℝ)) S.eval := by
  let _ := hU_mem
  refine ⟨⟨S.isBiddingStrategy_eval, ?_⟩, S.isNoOverbidding_eval fun i _ ↦ hcond3 i,
    S.monotone_eval.monotoneOn (Icc 0 1)⟩
  intro v hv_supp b hb_mem
  have hv01 : v ∈ Icc (0 : ℝ) 1 := hsupp hv_supp
  obtain ⟨i, rfl⟩ := hb_mem
  let Δ (r : Fin (m₁ + 1)) : ℝ :=
    cdfWinProb n (cdf μ) (S.jumps r.castSucc) (S.jumps r.succ)
  have hΔ_nonneg : ∀ r : Fin (m₁ + 1), 0 ≤ Δ r := fun r ↦
    cdfWinProb_nonneg n (cdf_nonneg μ _) (cdf_nonneg μ _)
  have hΔ_mono : Monotone Δ := fun r₁ r₂ hr ↦ by
    refine cdfWinProb_mono n (cdf_nonneg μ _) (cdf_nonneg μ _) ?_ ?_
    · exact monotone_cdf μ (S.jumps_mono (Fin.castSucc_le_castSucc_iff.mpr hr))
    · exact monotone_cdf μ (S.jumps_mono (Fin.succ_le_succ_iff.mpr hr))
  have hutil_eq : ∀ (r : Fin (m₁ + 1)) (w : ℝ),
      interimUtility n μ S.eval (S.bids r) w = (w - S.bids r) * Δ r :=
    fun r w ↦ cdfpa_utility_deltafunc hn hsupp S r w
  -- Handle `v = 0` directly: `S.eval 0 = 0 = S.bids 0` gives utility `0`, and `(0 - b_i) Δ_i ≤ 0`.
  rcases eq_or_lt_of_le hv01.1 with rfl | hv_pos
  · have hb0 : S.eval 0 = S.bids 0 := (S.eval_of_nonpos le_rfl).trans S.bids_zero.symm
    change interimUtility n μ S.eval (S.bids i) 0 - 2 * γ * ((m₁ + 1 : ℕ) : ℝ) ≤
      interimUtility n μ S.eval (S.eval 0) 0
    rw [hb0, hutil_eq 0 0, S.bids_zero, sub_self, zero_mul, hutil_eq i 0]
    have hbi_nn : 0 ≤ S.bids i := (S.bids_mem_Ico i).1
    have hnonpos : (0 - S.bids i) * Δ i ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (hΔ_nonneg i)
    have h2γ_nn : 0 ≤ 2 * γ * ((m₁ + 1 : ℕ) : ℝ) := by positivity
    linarith
  · -- Now `v ∈ (0, 1]`; pick the unique active interval `ℓ` with `v ∈ (s_ℓ, s_{ℓ+1}]`.
    obtain ⟨ℓ, hℓ_mem, -⟩ := S.existsUnique_mem_Ioc hv_pos hv01.2
    rw [S.eval_of_mem_Ioc hℓ_mem]
    change interimUtility n μ S.eval (S.bids i) v - 2 * γ * ((m₁ + 1 : ℕ) : ℝ) ≤
      interimUtility n μ S.eval (S.bids ℓ) v
    have hℓ_act : S.jumps ℓ.castSucc < S.jumps ℓ.succ := hℓ_mem.1.trans_le hℓ_mem.2
    rcases lt_trichotomy i ℓ with hiℓ | rfl | hℓi
    · -- Case 1 (`i < ℓ`, underbidding deviation): telescope `A r = U r.succ + (v - s_{r+1}) * Δ r`.
      let A (r : Fin (m₁ + 1)) : ℝ := U r.succ + (v - S.jumps r.succ) * Δ r
      have hstart : interimUtility n μ S.eval (S.bids i) v ≤ A i + γ := by
        rw [hutil_eq i v]
        rcases eq_or_lt_of_le (S.jumps_mono (Fin.castSucc_lt_succ (i := i)).le) with heq | hlt
        · have h2 := (hcond2 i heq).2
          rw [hutil_eq i] at h2
          dsimp [A]; linarith
        · have h1 := (abs_sub_le_iff.mp (hcond1 i hlt).1).1
          rw [hutil_eq i] at h1
          dsimp [A]; linarith
      have hstep_A : ∀ (r : ℕ) (hr : r < ℓ.val),
          A ⟨r, by omega⟩ ≤ A ⟨r + 1, by omega⟩ + 2 * γ := by
        intro r hr
        let r₀ : Fin (m₁ + 1) := ⟨r, by omega⟩
        let r₁ : Fin (m₁ + 1) := ⟨r + 1, by omega⟩
        have hr₀_succ : r₀.succ = r₁.castSucc := by ext; simp [r₀, r₁]
        have hs_le_v : S.jumps r₀.succ ≤ v := by
          have hle_ℓ : r₀.succ ≤ ℓ.castSucc := by
            rw [Fin.le_def]; dsimp [r₀]; omega
          exact (S.jumps_mono hle_ℓ).trans hℓ_mem.1.le
        have hslope : (v - S.jumps r₀.succ) * Δ r₀ ≤ (v - S.jumps r₀.succ) * Δ r₁ :=
          mul_le_mul_of_nonneg_left (hΔ_mono (Fin.le_def.mpr (by dsimp [r₀, r₁]; omega)))
            (sub_nonneg.mpr hs_le_v)
        rcases eq_or_lt_of_le (S.jumps_mono (Fin.castSucc_lt_succ (i := r₁)).le) with heq | hlt
        · obtain ⟨hU_eq, -⟩ := hcond2 r₁ heq
          dsimp [A]
          change U r₀.succ + (v - S.jumps r₀.succ) * Δ r₀ ≤
            U r₁.succ + (v - S.jumps r₁.succ) * Δ r₁ + 2 * γ
          rw [hr₀_succ, heq] at hslope ⊢
          rw [hU_eq]
          linarith
        · obtain ⟨hhi, hlo⟩ := hcond1 r₁ hlt
          have hhi' := (abs_sub_le_iff.mp hhi).1
          have hlo' := (abs_sub_le_iff.mp hlo).2
          rw [hutil_eq r₁] at hhi' hlo'
          dsimp [A]
          change U r₀.succ + (v - S.jumps r₀.succ) * Δ r₀ ≤
            U r₁.succ + (v - S.jumps r₁.succ) * Δ r₁ + 2 * γ
          rw [hr₀_succ] at hslope ⊢
          have hid : (v - S.jumps r₁.castSucc) * Δ r₁ =
              (v - S.jumps r₁.succ) * Δ r₁ +
                ((S.jumps r₁.succ - S.bids r₁) * Δ r₁ -
                  (S.jumps r₁.castSucc - S.bids r₁) * Δ r₁) := by ring
          linarith [hid]
      -- Induction from `i.val` up to `ℓ.val - 1`:
      have hchain_A : ∀ (d : ℕ) (hd : i.val + d < ℓ.val),
          A i ≤ A ⟨i.val + d, by omega⟩ + 2 * γ * (d : ℝ) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have hprev := ih (by omega)
          have hst := hstep_A (i.val + d) (by omega)
          have hidx_succ : (⟨i.val + (d + 1), by omega⟩ : Fin (m₁ + 1)) =
              ⟨(i.val + d) + 1, by omega⟩ := by ext; simp; omega
          rw [hidx_succ]
          push_cast
          linarith
      have hmid_A := hchain_A (ℓ.val - 1 - i.val) (by omega)
      let r_last : Fin (m₁ + 1) := ⟨ℓ.val - 1, by omega⟩
      have hidx_eq : (⟨i.val + (ℓ.val - 1 - i.val), by omega⟩ : Fin (m₁ + 1)) = r_last := by
        ext; dsimp [r_last]; have : i.val < ℓ.val := hiℓ; omega
      rw [hidx_eq] at hmid_A
      have hr_last_succ : r_last.succ = ℓ.castSucc := by
        ext; dsimp [r_last]; have : i.val < ℓ.val := hiℓ; omega
      have hend_A : A r_last ≤ interimUtility n μ S.eval (S.bids ℓ) v + γ := by
        dsimp [A]
        rw [hr_last_succ, hutil_eq ℓ v]
        have hslope : (v - S.jumps ℓ.castSucc) * Δ r_last ≤ (v - S.jumps ℓ.castSucc) * Δ ℓ :=
          mul_le_mul_of_nonneg_left
            (hΔ_mono (Fin.le_def.mpr (by dsimp [r_last]; omega)))
            (sub_nonneg.mpr hℓ_mem.1.le)
        have hℓ_lo := (abs_sub_le_iff.mp (hcond1 ℓ hℓ_act).2).2
        rw [hutil_eq ℓ] at hℓ_lo
        linarith
      have hcount : ((ℓ.val - 1 - i.val : ℕ) : ℝ) + 1 ≤ ((m₁ + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by have := ℓ.is_lt; omega : (ℓ.val - 1 - i.val) + 1 ≤ m₁ + 1)
      have hmul_count : 2 * γ * ((ℓ.val - 1 - i.val : ℕ) : ℝ) + 2 * γ ≤
          2 * γ * ((m₁ + 1 : ℕ) : ℝ) := by
        calc 2 * γ * ((ℓ.val - 1 - i.val : ℕ) : ℝ) + 2 * γ
            = 2 * γ * (((ℓ.val - 1 - i.val : ℕ) : ℝ) + 1) := by ring
          _ ≤ 2 * γ * ((m₁ + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hcount (by positivity)
      linarith
    · -- Case 2 (`i = ℓ`): trivial since `2 * γ * (m₁ + 1) ≥ 0`.
      have : 0 ≤ 2 * γ * ((m₁ + 1 : ℕ) : ℝ) := by positivity
      linarith
    · -- Case 3 (`ℓ < i`, overbidding deviation): telescope `B r = U r.castSucc + (v - s_r) * Δ r`.
      let P (r : Fin (m₁ + 1)) : ℝ := U r.castSucc + (v - S.jumps r.castSucc) * Δ r
      have hstart_P : interimUtility n μ S.eval (S.bids i) v ≤ P i + γ := by
        rw [hutil_eq i v]
        rcases eq_or_lt_of_le (S.jumps_mono (Fin.castSucc_lt_succ (i := i)).le) with heq | hlt
        · obtain ⟨hU_eq, h2⟩ := hcond2 i heq
          rw [hutil_eq i, ← heq, ← hU_eq] at h2
          dsimp [P]; linarith
        · have h1 := (abs_sub_le_iff.mp (hcond1 i hlt).2).1
          rw [hutil_eq i] at h1
          dsimp [P]; linarith
      have hstep_P : ∀ (r : ℕ) (_ : ℓ.val < r) (hr2 : r < i.val),
          P ⟨r + 1, by omega⟩ ≤ P ⟨r, by omega⟩ + 2 * γ := by
        intro r hr1 hr2
        let r₀ : Fin (m₁ + 1) := ⟨r, by omega⟩
        let r₁ : Fin (m₁ + 1) := ⟨r + 1, by omega⟩
        have hr₁_cast : r₁.castSucc = r₀.succ := by ext; simp [r₀, r₁]
        have hv_le_s : v ≤ S.jumps r₁.castSucc := by
          have hℓ_le : ℓ.succ ≤ r₁.castSucc := by
            rw [Fin.le_def]; dsimp [r₁]; omega
          exact hℓ_mem.2.trans (S.jumps_mono hℓ_le)
        have hslope : (v - S.jumps r₁.castSucc) * Δ r₁ ≤ (v - S.jumps r₁.castSucc) * Δ r₀ :=
          mul_le_mul_of_nonpos_left (hΔ_mono (Fin.le_def.mpr (by dsimp [r₀, r₁]; omega)))
            (sub_nonpos.mpr hv_le_s)
        rcases eq_or_lt_of_le (S.jumps_mono (Fin.castSucc_lt_succ (i := r₀)).le) with heq | hlt
        · obtain ⟨hU_eq, -⟩ := hcond2 r₀ heq
          dsimp [P]
          change U r₁.castSucc + (v - S.jumps r₁.castSucc) * Δ r₁ ≤
            U r₀.castSucc + (v - S.jumps r₀.castSucc) * Δ r₀ + 2 * γ
          rw [hr₁_cast, ← heq] at hslope ⊢
          rw [← hU_eq]
          linarith
        · obtain ⟨hhi, hlo⟩ := hcond1 r₀ hlt
          have hhi' := (abs_sub_le_iff.mp hhi).2
          have hlo' := (abs_sub_le_iff.mp hlo).1
          rw [hutil_eq r₀] at hhi' hlo'
          dsimp [P]
          change U r₁.castSucc + (v - S.jumps r₁.castSucc) * Δ r₁ ≤
            U r₀.castSucc + (v - S.jumps r₀.castSucc) * Δ r₀ + 2 * γ
          rw [hr₁_cast] at hslope ⊢
          have hid : (v - S.jumps r₀.succ) * Δ r₀ =
              (v - S.jumps r₀.castSucc) * Δ r₀ -
                ((S.jumps r₀.succ - S.bids r₀) * Δ r₀ -
                  (S.jumps r₀.castSucc - S.bids r₀) * Δ r₀) := by ring
          linarith [hid]
      -- Induction downward from `i` to `ℓ + 1`:
      have hchain_P : ∀ (d : ℕ) (hd : ℓ.val + 1 + d ≤ i.val),
          P ⟨ℓ.val + 1 + d, by have := i.is_lt; omega⟩ ≤
            P ⟨ℓ.val + 1, by have := i.is_lt; omega⟩ + 2 * γ * (d : ℝ) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have hprev := ih (by omega)
          have hst := hstep_P (ℓ.val + 1 + d) (by omega) (by omega)
          have hidx_succ : (⟨ℓ.val + 1 + (d + 1), by have := i.is_lt; omega⟩ : Fin (m₁ + 1)) =
              ⟨(ℓ.val + 1 + d) + 1, by have := i.is_lt; omega⟩ := by ext; simp; omega
          rw [hidx_succ]
          push_cast
          linarith
      have hmid_P := hchain_P (i.val - (ℓ.val + 1)) (by have : ℓ.val < i.val := hℓi; omega)
      have hidx_i : (⟨ℓ.val + 1 + (i.val - (ℓ.val + 1)), by have := i.is_lt; omega⟩ :
          Fin (m₁ + 1)) = i := by
        ext; dsimp; have : ℓ.val < i.val := hℓi; omega
      rw [hidx_i] at hmid_P
      let r_first : Fin (m₁ + 1) :=
        ⟨ℓ.val + 1, by have := i.is_lt; have : ℓ.val < i.val := hℓi; omega⟩
      have hr_first_cast : r_first.castSucc = ℓ.succ := by ext; simp [r_first]
      have hend_P : P r_first ≤ interimUtility n μ S.eval (S.bids ℓ) v + γ := by
        dsimp [P]
        rw [hr_first_cast, hutil_eq ℓ v]
        have hslope : (v - S.jumps ℓ.succ) * Δ r_first ≤ (v - S.jumps ℓ.succ) * Δ ℓ :=
          mul_le_mul_of_nonpos_left
            (hΔ_mono (Fin.le_def.mpr (by dsimp [r_first]; omega)))
            (sub_nonpos.mpr hℓ_mem.2)
        have hℓ_hi := (abs_sub_le_iff.mp (hcond1 ℓ hℓ_act).1).2
        rw [hutil_eq ℓ] at hℓ_hi
        linarith
      have hcount : ((i.val - (ℓ.val + 1) : ℕ) : ℝ) + 1 ≤ ((m₁ + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by have := i.is_lt; omega : (i.val - (ℓ.val + 1)) + 1 ≤ m₁ + 1)
      have hmul_count : 2 * γ * ((i.val - (ℓ.val + 1) : ℕ) : ℝ) + 2 * γ ≤
          2 * γ * ((m₁ + 1 : ℕ) : ℝ) := by
        calc 2 * γ * ((i.val - (ℓ.val + 1) : ℕ) : ℝ) + 2 * γ
            = 2 * γ * (((i.val - (ℓ.val + 1) : ℕ) : ℝ) + 1) := by ring
          _ ≤ 2 * γ * ((m₁ + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hcount (by positivity)
      linarith

/-! ### 4. Lemma 4.3 (`lem:wlog-strongly-increasing`): WLOG strong monotonicity -/

/-- Any `L`-Lipschitz `ContinuousCDF` on `[0, 1]` necessarily has Lipschitz constant `1 ≤ L`,
since `F(1) - F(0) = 1`. -/
theorem one_le_of_lipschitz_continuousCDF (F : ContinuousCDF) {L : ℝ≥0}
    (hF_lip : LipschitzOnWith L F (Icc (0 : ℝ) 1)) :
    1 ≤ (L : ℝ) := by
  have h := lipschitzOnWith_iff_dist_le_mul.mp hF_lip 0 ⟨le_rfl, zero_le_one⟩
    1 ⟨zero_le_one, le_rfl⟩
  simpa [Real.dist_eq, F.zero_eq, F.one_eq] using h

/-- **Lemma 4.3, large-`ε` case (`arxiv-FPA.tex:797`)**: When `1 ≤ ε`, the trivial all-zero
strategy `B.trivialJumpStrategy.eval` (where every bidder bids `b₀ = 0`) is already a monotone,
no-overbidding `ε`-BNE for any atomless prior supported in `[0, 1]`. -/
theorem cdfpa_trivial_bne_of_one_le {n m₁ : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hsupp : μ.support ⊆ Icc (0 : ℝ) 1)
    (B : DiscreteBids m₁) {ε : ℝ} (hε : 1 ≤ ε) :
    IsMonotoneNoOverbiddingApproxBNE n μ B.bidSet ε B.trivialJumpStrategy.eval := by
  let S := B.trivialJumpStrategy
  refine ⟨⟨S.isBiddingStrategy_eval, ?_⟩, S.isNoOverbidding_eval fun i hi ↦ ?_,
    S.monotone_eval.monotoneOn (Icc 0 1)⟩
  · intro v hv_supp b hb_mem
    have hv01 : v ∈ Icc (0 : ℝ) 1 := hsupp hv_supp
    obtain ⟨j, rfl⟩ := hb_mem
    have hutil_j : interimUtility n μ S.eval (S.bids j) v ≤ 1 := by
      rw [cdfpa_utility_deltafunc hn hsupp S j v]
      have hvb : v - S.bids j ≤ 1 := by linarith [hv01.2, (S.bids_mem_Ico j).1]
      have hwin_le : cdfWinProb n (cdf μ) (S.jumps j.castSucc) (S.jumps j.succ) ≤ 1 :=
        cdfWinProb_le_one n (cdf_nonneg μ _) (cdf_le_one μ _) (cdf_nonneg μ _) (cdf_le_one μ _)
      have hwin_nn : 0 ≤ cdfWinProb n (cdf μ) (S.jumps j.castSucc) (S.jumps j.succ) :=
        cdfWinProb_nonneg n (cdf_nonneg μ _) (cdf_nonneg μ _)
      rcases le_or_gt (v - S.bids j) 0 with hle | _
      · exact (mul_nonpos_of_nonpos_of_nonneg hle hwin_nn).trans zero_le_one
      · exact (mul_le_mul hvb hwin_le hwin_nn zero_le_one).trans (by norm_num)
    have hutil_0 : 0 ≤ interimUtility n μ S.eval (S.eval v) v := by
      rcases eq_or_lt_of_le hv01.1 with rfl | hv_pos
      · have hb0 : S.eval 0 = S.bids 0 := (S.eval_of_nonpos le_rfl).trans S.bids_zero.symm
        rw [hb0, cdfpa_utility_deltafunc hn hsupp S 0 0, S.bids_zero, sub_self, zero_mul]
      · have hv_mem : v ∈ Ioc (S.jumps (0 : Fin (m₁ + 1)).castSucc)
            (S.jumps (0 : Fin (m₁ + 1)).succ) := by
          simp [S, DiscreteBids.trivialJumpStrategy, DiscreteBids.toJumpStrategy, hv_pos, hv01.2]
        rw [S.eval_of_mem_Ioc hv_mem, cdfpa_utility_deltafunc hn hsupp S 0 v, S.bids_zero,
          sub_zero]
        exact mul_nonneg hv_pos.le (cdfWinProb_nonneg n (cdf_nonneg μ _) (cdf_nonneg μ _))
    change interimUtility n μ S.eval (S.bids j) v - ε ≤ interimUtility n μ S.eval (S.eval v) v
    linarith
  · by_cases hi0 : i = 0
    · subst hi0
      simp [S, DiscreteBids.trivialJumpStrategy, DiscreteBids.toJumpStrategy, B.bids_zero]
    · exfalso
      have hc0 : i.castSucc ≠ 0 := Fin.castSucc_ne_zero_iff.mpr hi0
      have hs0 : i.succ ≠ 0 := Fin.succ_ne_zero i
      simp [S, DiscreteBids.trivialJumpStrategy, DiscreteBids.toJumpStrategy, hc0, hs0] at hi

/-- Perturbed CDF `F'(x) = δ₀ * projIcc(x) + (1 - δ₀) * F(x)` of Lemma 4.3
(`lem:wlog-strongly-increasing`, `arxiv-FPA.tex:798`). -/
noncomputable def perturbedStronglyIncCDF (F : ContinuousCDF) {δ₀ : ℝ}
    (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1) : ContinuousCDF where
  toFun x := δ₀ * (projIcc (0 : ℝ) 1 zero_le_one x : ℝ) + (1 - δ₀) * F x
  zero_eq := by simp [F.zero_eq]
  one_eq := by simp [F.one_eq]
  mono := fun x hx y hy hxy ↦ by
    dsimp
    rw [congrArg Subtype.val (projIcc_of_mem zero_le_one hx),
      congrArg Subtype.val (projIcc_of_mem zero_le_one hy)]
    exact add_le_add (mul_le_mul_of_nonneg_left hxy hδ0.le)
      (mul_le_mul_of_nonneg_left (F.mono hx hy hxy) (by linarith))
  cont :=
    ((continuous_const.mul (continuous_subtype_val.comp continuous_projIcc)).continuousOn).add
      (continuous_const.continuousOn.mul F.cont)

@[simp]
theorem perturbedStronglyIncCDF_apply (F : ContinuousCDF) {δ₀ : ℝ}
    (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1) (x : ℝ) :
    perturbedStronglyIncCDF F hδ0 hδ1 x =
      δ₀ * (projIcc (0 : ℝ) 1 zero_le_one x : ℝ) + (1 - δ₀) * F x := by
  rfl

/-- **Lemma 4.3 (`lem:wlog-strongly-increasing`, `arxiv-FPA.tex:792`)**: For `n ≥ 2`,
`0 < ε < 1`, and any `L`-Lipschitz `F : ContinuousCDF`, setting `δ₀ := ε / (3 * n)` yields a
`ContinuousCDF` `F' = perturbedStronglyIncCDF F` that:
1. satisfies `F'(x) = δ₀ * x + (1 - δ₀) * F(x)` on `[0, 1]`,
2. is `L`-Lipschitz on `[0, 1]`,
3. is `δ₀`-strongly increasing on `[0, 1]`, and
4. satisfies equilibrium transfer: every `JumpStrategy m₁` that is a `δ₀`-BNE under `F'.measure`
   is an `ε`-BNE under `F.measure`. -/
theorem cdfpa_wlog_strongly_increasing {n m₁ : ℕ} (hn : 2 ≤ n) (F : ContinuousCDF) {L : ℝ≥0}
    (hF_lip : LipschitzOnWith L F (Icc (0 : ℝ) 1))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let δ₀ : ℝ := ε / (3 * (n : ℝ))
    have hδ0 : 0 < δ₀ := by positivity
    have hδ1 : δ₀ < 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      rw [div_lt_one (by positivity)]; linarith
    let F' : ContinuousCDF := perturbedStronglyIncCDF F hδ0 hδ1
    (∀ x ∈ Icc (0 : ℝ) 1, F' x = δ₀ * x + (1 - δ₀) * F x) ∧
      LipschitzOnWith L F' (Icc (0 : ℝ) 1) ∧
      IsStronglyIncreasingOn δ₀ (Icc (0 : ℝ) 1) F' ∧
      ∀ S : JumpStrategy m₁,
        IsSymmetricApproxBNE n F'.measure S.bidSet δ₀ S.eval →
        IsSymmetricApproxBNE n F.measure S.bidSet ε S.eval := by
  intro δ₀ hδ0 hδ1 F'
  have hL1 : 1 ≤ (L : ℝ) := one_le_of_lipschitz_continuousCDF F hF_lip
  have hF'_val : ∀ x ∈ Icc (0 : ℝ) 1, F' x = δ₀ * x + (1 - δ₀) * F x := fun x hx ↦ by
    change δ₀ * (projIcc (0 : ℝ) 1 zero_le_one x : ℝ) + (1 - δ₀) * F x = _
    rw [congrArg Subtype.val (projIcc_of_mem zero_le_one hx)]
  have hF'_lip : LipschitzOnWith L F' (Icc (0 : ℝ) 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul] at hF_lip ⊢
    intro x hx y hy
    rw [hF'_val x hx, hF'_val y hy, Real.dist_eq]
    have hFx_y := hF_lip x hx y hy
    rw [Real.dist_eq] at hFx_y
    calc |(δ₀ * x + (1 - δ₀) * F x) - (δ₀ * y + (1 - δ₀) * F y)|
        = |δ₀ * (x - y) + (1 - δ₀) * (F x - F y)| := by ring_nf
      _ ≤ |δ₀ * (x - y)| + |(1 - δ₀) * (F x - F y)| := abs_add_le _ _
      _ = δ₀ * |x - y| + (1 - δ₀) * |F x - F y| := by
          rw [abs_mul, abs_mul, abs_of_pos hδ0, abs_of_pos (sub_pos.mpr hδ1)]
      _ ≤ δ₀ * ((L : ℝ) * |x - y|) + (1 - δ₀) * ((L : ℝ) * |x - y|) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left hFx_y (by linarith))
          exact mul_le_mul_of_nonneg_left
            (by simpa using mul_le_mul_of_nonneg_right hL1 (abs_nonneg (x - y))) hδ0.le
      _ = (L : ℝ) * |x - y| := by ring
  have hF'_strong : IsStronglyIncreasingOn δ₀ (Icc (0 : ℝ) 1) F' := by
    intro x hx y hy hxy
    rw [hF'_val x hx, hF'_val y hy]
    have hF_mono : 0 ≤ (1 - δ₀) * (F y - F x) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr (F.mono hx hy hxy))
    linarith
  refine ⟨hF'_val, hF'_lip, hF'_strong, fun S hS_bne ↦ ⟨S.isBiddingStrategy_eval, ?_⟩⟩
  -- Prove `F'.measure.support = Icc 0 1` from strict monotonicity of `F'`:
  have hsupp_F' : F'.measure.support = Icc (0 : ℝ) 1 := by
    refine Subset.antisymm F'.support_subset fun x hx ↦ ?_
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
    let a := max (0 : ℝ) (x - r / 2)
    let b := min (1 : ℝ) (x + r / 2)
    have hab : a < b := by
      dsimp [a, b]
      rcases le_or_gt (x - r / 2) 0 with hle | hgt
      · rw [max_eq_left hle]
        exact lt_min zero_lt_one (by linarith [hx.1])
      · rw [max_eq_right hgt.le]
        exact lt_min (by linarith [hx.2]) (by linarith)
    have hsub : Ioc a b ⊆ U := fun z hz ↦ by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right (0 : ℝ) (x - r / 2), hz.1],
        by linarith [min_le_right (1 : ℝ) (x + r / 2), hz.2]⟩
    by_contra hnot
    have hnull : F'.measure U = 0 := le_antisymm (not_lt.mp hnot) zero_le
    have h0 : F'.measure (Ioc a b) = 0 := measure_mono_null hsub hnull
    have hr_eq := Measure.measureReal_Ioc_eq_cdf_sub F'.measure hab.le
    have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, (max_le hx.1 (by linarith)).trans hx.2⟩
    have hb_mem : b ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans (le_min hx.2 (by linarith)), min_le_left _ _⟩
    rw [measureReal_def, h0, ENNReal.toReal_zero, F'.cdf_eq hb_mem, F'.cdf_eq ha_mem] at hr_eq
    have hstr := hF'_strong a ha_mem b hb_mem hab.le
    linarith [mul_pos hδ0 (sub_pos.mpr hab)]
  -- Pointwise utility closeness `|u_{F'}(b_j; v) - u_F(b_j; v)| ≤ ε / 3` on `[0, 1]`:
  have hutil_close : ∀ (j : Fin (m₁ + 1)) (v : ℝ), v ∈ Icc (0 : ℝ) 1 →
      |interimUtility n F'.measure S.eval (S.bids j) v -
          interimUtility n F.measure S.eval (S.bids j) v| ≤ ε / 3 := by
    intro j v hv
    rw [cdfpa_utility_deltafunc (by omega) F'.support_subset S j v,
      cdfpa_utility_deltafunc (by omega) F.support_subset S j v]
    have hs1 := S.jumps_mem_Icc j.castSucc
    have hs2 := S.jumps_mem_Icc j.succ
    rw [cdfWinProb_eq_tieWinPoly_of_eq (F'.cdf_eq hs1) (F'.cdf_eq hs2),
      cdfWinProb_eq_tieWinPoly_of_eq (F.cdf_eq hs1) (F.cdf_eq hs2)]
    have hF_close : ∀ z ∈ Icc (0 : ℝ) 1, |F' z - F z| ≤ δ₀ := fun z hz ↦ by
      rw [hF'_val z hz]
      have hid : δ₀ * z + (1 - δ₀) * F z - F z = δ₀ * (z - F z) := by ring
      rw [hid, abs_mul, abs_of_pos hδ0]
      have hFz := F.mem_Icc hz
      have hdiff : |z - F z| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hz.1, hFz.2], by linarith [hz.2, hFz.1]⟩
      linarith [mul_le_mul_of_nonneg_left hdiff hδ0.le]
    have hlip_phi := lipschitzOnWith_iff_dist_le_mul.mp (lipschitzOnWith_tieWinPoly n)
      (F' (S.jumps j.castSucc), F' (S.jumps j.succ)) ⟨F'.mem_Icc hs1, F'.mem_Icc hs2⟩
      (F (S.jumps j.castSucc), F (S.jumps j.succ)) ⟨F.mem_Icc hs1, F.mem_Icc hs2⟩
    have hdist_le : dist (F' (S.jumps j.castSucc), F' (S.jumps j.succ))
        (F (S.jumps j.castSucc), F (S.jumps j.succ)) ≤ δ₀ :=
      max_le (by simpa [Real.dist_eq] using hF_close _ hs1)
        (by simpa [Real.dist_eq] using hF_close _ hs2)
    rw [Real.dist_eq, NNReal.coe_natCast] at hlip_phi
    have hphi_le : |tieWinPoly n (F' (S.jumps j.castSucc)) (F' (S.jumps j.succ)) -
        tieWinPoly n (F (S.jumps j.castSucc)) (F (S.jumps j.succ))| ≤ (n : ℝ) * δ₀ :=
      hlip_phi.trans (mul_le_mul_of_nonneg_left hdist_le (Nat.cast_nonneg n))
    have hvb_le : |v - S.bids j| ≤ 1 := by
      have hb_mem := S.bids_mem_Ico j
      exact abs_le.mpr ⟨by linarith [hv.1, hb_mem.2], by linarith [hv.2, hb_mem.1]⟩
    have hnδ : (n : ℝ) * δ₀ = ε / 3 := by
      dsimp [δ₀]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    change |(v - S.bids j) * tieWinPoly n (F' (S.jumps j.castSucc)) (F' (S.jumps j.succ)) -
        (v - S.bids j) * tieWinPoly n (F (S.jumps j.castSucc)) (F (S.jumps j.succ))| ≤ ε / 3
    calc |(v - S.bids j) * tieWinPoly n (F' (S.jumps j.castSucc)) (F' (S.jumps j.succ)) -
            (v - S.bids j) * tieWinPoly n (F (S.jumps j.castSucc)) (F (S.jumps j.succ))|
        = |v - S.bids j| *
            |tieWinPoly n (F' (S.jumps j.castSucc)) (F' (S.jumps j.succ)) -
              tieWinPoly n (F (S.jumps j.castSucc)) (F (S.jumps j.succ))| := by
          rw [← mul_sub, abs_mul]
      _ ≤ 1 * ((n : ℝ) * δ₀) := mul_le_mul hvb_le hphi_le (abs_nonneg _) zero_le_one
      _ = ε / 3 := by rw [one_mul, hnδ]
  intro v hv_supp b hb_mem
  have hv01 : v ∈ Icc (0 : ℝ) 1 := F.support_subset hv_supp
  obtain ⟨j, rfl⟩ := hb_mem
  obtain ⟨j_ev, hj_ev⟩ := S.isBiddingStrategy_eval v hv01
  have h1 := hS_bne.2 v (hsupp_F' ▸ hv01) (S.bids j) ⟨j, rfl⟩
  change interimUtility n F'.measure S.eval (S.bids j) v - δ₀ ≤
    interimUtility n F'.measure S.eval (S.eval v) v at h1
  have hclose_j := (abs_sub_le_iff.mp (hutil_close j v hv01)).2
  have hclose_ev := (abs_sub_le_iff.mp (hutil_close j_ev v hv01)).1
  rw [hj_ev] at hclose_ev
  have hδ_le_third : δ₀ ≤ ε / 3 := by
    dsimp [δ₀]
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    exact div_le_div_of_nonneg_left hε0.le (by positivity) (by linarith)
  change interimUtility n F.measure S.eval (S.bids j) v - ε ≤
    interimUtility n F.measure S.eval (S.eval v) v
  linarith

end Papers.arxiv_2603_24317
