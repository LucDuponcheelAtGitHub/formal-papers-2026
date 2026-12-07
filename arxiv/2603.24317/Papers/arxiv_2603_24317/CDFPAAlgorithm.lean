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

public import Papers.arxiv_2603_24317.CDFPACharacterization

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 (Part 2): Algorithms 1 & 2 and Lemmas 4.4–4.5

This module formalizes Algorithms 1 & 2 (`alg:cdfpa-outer`, `alg:cdfpa-inner`) and Lemmas 4.4–4.5
(`lem:cdfpa-algo-endpoints`, `lem:cdfpa-algo-lipschitz`) of Filos-Ratsikas, Giannakopoulos,
Hollender, and Kokkalis (`arXiv:2603.24317`):

* **Algorithm 2 (`compStratState`, `compStratJumps`, `compStratUtils`)**: backward induction over
  the `m = m₁ + 1` discrete bids with `T_in`-step dyadic bisection (`bisectInner`).
* **Algorithm 1 (`cdfpaOuterState`, `cdfpaOuterJumps`)**: `T_out`-step outer dyadic binary search on
  top utility `U ∈ [0, 1]` maintaining `s^ℓ_0 = 0` and `s^r_0 > 0`.
* **Lemma 4.4 (`cdfpa_algo_endpoints`)**: `s_0(0) = 0`, `s_0(1) = 1 > 0`, and invariant preservation
  `s^ℓ_0 = 0 ∧ 0 < s^r_0` throughout the outer loop.
* **Lemma 4.5 (`cdfpa_algo_lipschitz`)**: `|s_0(U) - s_0(U')| ≤ (6 n² L³ ε^{-4n} α^{-2n})^m δ` for
  `|U - U'| ≤ δ`, established with the exact constant stated in the paper.
-/

public section

open MeasureTheory PaperLib PaperLib.FirstPriceAuction ProbabilityTheory Set
open scoped NNReal

namespace Papers.arxiv_2603_24317

/-! ### 1. Algorithm 2 (`alg:cdfpa-inner`): `bisectInner` and `compStrat` -/

/-- Single dyadic bisection step on `[lh.1, lh.2]` testing
`(s_hi - b_lo) * cdfWinProb n F mid s_hi ≤ U_hi` (`Algorithm 2`, line 11). -/
noncomputable def bisectInnerStep (n : ℕ) (F : ℝ → ℝ) (b_lo s_hi U_hi : ℝ)
    (lh : ℝ × ℝ) : ℝ × ℝ :=
  let mid := (lh.1 + lh.2) / 2
  @ite (ℝ × ℝ) ((s_hi - b_lo) * cdfWinProb n F mid s_hi ≤ U_hi)
    (Classical.propDecidable _) (mid, lh.2) (lh.1, mid)

theorem bisectInnerStep_of_le {n : ℕ} {F : ℝ → ℝ} {b_lo s_hi U_hi : ℝ} {lh : ℝ × ℝ}
    (h : (s_hi - b_lo) * cdfWinProb n F ((lh.1 + lh.2) / 2) s_hi ≤ U_hi) :
    bisectInnerStep n F b_lo s_hi U_hi lh = ((lh.1 + lh.2) / 2, lh.2) := by
  simp [bisectInnerStep, h]

theorem bisectInnerStep_of_not_le {n : ℕ} {F : ℝ → ℝ} {b_lo s_hi U_hi : ℝ} {lh : ℝ × ℝ}
    (h : ¬((s_hi - b_lo) * cdfWinProb n F ((lh.1 + lh.2) / 2) s_hi ≤ U_hi)) :
    bisectInnerStep n F b_lo s_hi U_hi lh = (lh.1, (lh.1 + lh.2) / 2) := by
  simp [bisectInnerStep, h]

/-- `T_in` steps of dyadic bisection on `[b_lo, s_hi]`, returning the final midpoint
`(lo + hi) / 2 ∈ (b_lo, s_hi)` (`Algorithm 2`, line 11). -/
noncomputable def bisectInner (n : ℕ) (F : ℝ → ℝ) (b_lo s_hi U_hi : ℝ) (T_in : ℕ) : ℝ :=
  let lh := (bisectInnerStep n F b_lo s_hi U_hi)^[T_in] (b_lo, s_hi)
  (lh.1 + lh.2) / 2

theorem bisectInner_eq (n : ℕ) (F : ℝ → ℝ) (b_lo s_hi U_hi : ℝ) (T_in : ℕ) :
    bisectInner n F b_lo s_hi U_hi T_in =
      (((bisectInnerStep n F b_lo s_hi U_hi)^[T_in] (b_lo, s_hi)).1 +
        ((bisectInnerStep n F b_lo s_hi U_hi)^[T_in] (b_lo, s_hi)).2) / 2 := by
  rfl

theorem bisectInner_spec {n : ℕ} (F : ContinuousCDF) {L : ℝ≥0}
    (hF_lip : LipschitzOnWith L F (Icc (0 : ℝ) 1))
    {b_lo s_hi U_hi : ℝ} (hblo0 : 0 ≤ b_lo) (hbs : b_lo < s_hi) (hshi1 : s_hi ≤ 1)
    (hlo_lt : (s_hi - b_lo) * cdfWinProb n F b_lo s_hi < U_hi)
    (hhi_gt : U_hi < (s_hi - b_lo) * cdfWinProb n F s_hi s_hi) (T_in : ℕ) :
    let s := bisectInner n F b_lo s_hi U_hi T_in
    s ∈ Ioo b_lo s_hi ∧
      |(s_hi - b_lo) * cdfWinProb n F s s_hi - U_hi| ≤
        (n : ℝ) * (L : ℝ) / (2 : ℝ) ^ T_in := by
  have hinv : ∀ t : ℕ,
      let lh := (bisectInnerStep n F b_lo s_hi U_hi)^[t] (b_lo, s_hi)
      b_lo ≤ lh.1 ∧ lh.1 < lh.2 ∧ lh.2 ≤ s_hi ∧
        lh.2 - lh.1 = (s_hi - b_lo) / (2 : ℝ) ^ t ∧
        (s_hi - b_lo) * cdfWinProb n F lh.1 s_hi ≤ U_hi ∧
        U_hi ≤ (s_hi - b_lo) * cdfWinProb n F lh.2 s_hi := by
    intro t
    induction t with
    | zero =>
      simp [hbs, hlo_lt.le, hhi_gt.le]
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      set lh := (bisectInnerStep n F b_lo s_hi U_hi)^[t] (b_lo, s_hi)
      obtain ⟨h1, hlt, h2, hlen, hg_lo, hg_hi⟩ := ih
      set mid := (lh.1 + lh.2) / 2
      by_cases hcond : (s_hi - b_lo) * cdfWinProb n F mid s_hi ≤ U_hi
      · rw [bisectInnerStep_of_le hcond]
        refine ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith, h2, ?_, hcond, hg_hi⟩
        have hdiff : lh.2 - mid = (lh.2 - lh.1) / 2 := by dsimp [mid]; ring
        rw [hdiff, hlen, div_div, ← pow_succ]
      · rw [bisectInnerStep_of_not_le hcond]
        refine ⟨h1, by dsimp [mid]; linarith, by dsimp [mid]; linarith, ?_, hg_lo,
          le_of_not_ge hcond⟩
        have hdiff : mid - lh.1 = (lh.2 - lh.1) / 2 := by dsimp [mid]; ring
        rw [hdiff, hlen, div_div, ← pow_succ]
  obtain ⟨h1, hlt, h2, hlen, hg_lo, hg_hi⟩ := hinv T_in
  set lh := (bisectInnerStep n F b_lo s_hi U_hi)^[T_in] (b_lo, s_hi)
  set s := (lh.1 + lh.2) / 2
  have hs_lo : lh.1 < s := by dsimp [s]; linarith
  have hs_hi : s < lh.2 := by dsimp [s]; linarith
  refine ⟨⟨h1.trans_lt hs_lo, hs_hi.trans_le h2⟩, ?_⟩
  have hshi_01 : s_hi ∈ Icc (0 : ℝ) 1 := ⟨hblo0.trans hbs.le, hshi1⟩
  have hlo_01 : lh.1 ∈ Icc (0 : ℝ) 1 := ⟨hblo0.trans h1, (hlt.le.trans h2).trans hshi1⟩
  have hhi_01 : lh.2 ∈ Icc (0 : ℝ) 1 := ⟨hblo0.trans (h1.trans hlt.le), h2.trans hshi1⟩
  have hs_01 : s ∈ Icc (0 : ℝ) 1 :=
    ⟨hblo0.trans (h1.trans hs_lo.le), hs_hi.le.trans (h2.trans hshi1)⟩
  have hg_mono : ∀ u v : ℝ, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → u ≤ v →
      (s_hi - b_lo) * cdfWinProb n F u s_hi ≤ (s_hi - b_lo) * cdfWinProb n F v s_hi := by
    intro u v hu hv huv
    refine mul_le_mul_of_nonneg_left ?_ (sub_pos.mpr hbs).le
    exact cdfWinProb_mono n (F.mem_Icc hu).1 (F.mem_Icc hshi_01).1
      (F.mono hu hv huv) le_rfl
  have hg_s_lo : (s_hi - b_lo) * cdfWinProb n F lh.1 s_hi ≤
      (s_hi - b_lo) * cdfWinProb n F s s_hi := hg_mono lh.1 s hlo_01 hs_01 hs_lo.le
  have hg_s_hi : (s_hi - b_lo) * cdfWinProb n F s s_hi ≤
      (s_hi - b_lo) * cdfWinProb n F lh.2 s_hi := hg_mono s lh.2 hs_01 hhi_01 hs_hi.le
  have habs_le : |(s_hi - b_lo) * cdfWinProb n F s s_hi - U_hi| ≤
      (s_hi - b_lo) * (cdfWinProb n F lh.2 s_hi - cdfWinProb n F lh.1 s_hi) := by
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hlip_delta := lipschitzOnWith_iff_dist_le_mul.mp
    (lipschitzOnWith_cdfWinProb n (fun x hx ↦ F.mem_Icc hx) hF_lip)
    (lh.2, s_hi) ⟨hhi_01, hshi_01⟩ (lh.1, s_hi) ⟨hlo_01, hshi_01⟩
  have hdist_eq : dist (lh.2, s_hi) (lh.1, s_hi) = lh.2 - lh.1 := by
    simp [Prod.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hlt), sub_nonneg.mpr hlt.le]
  rw [Real.dist_eq, hdist_eq, NNReal.coe_mul, NNReal.coe_natCast] at hlip_delta
  have hgap_le1 : s_hi - b_lo ≤ 1 := by linarith
  calc |(s_hi - b_lo) * cdfWinProb n F s s_hi - U_hi|
      ≤ (s_hi - b_lo) * |cdfWinProb n F lh.2 s_hi - cdfWinProb n F lh.1 s_hi| :=
        habs_le.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (sub_pos.mpr hbs).le)
    _ ≤ 1 * ((n : ℝ) * (L : ℝ) * (lh.2 - lh.1)) :=
        mul_le_mul hgap_le1 hlip_delta (abs_nonneg _) zero_le_one
    _ = (n : ℝ) * (L : ℝ) * ((s_hi - b_lo) / (2 : ℝ) ^ T_in) := by rw [one_mul, hlen]
    _ ≤ (n : ℝ) * (L : ℝ) * (1 / (2 : ℝ) ^ T_in) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact div_le_div_of_nonneg_right hgap_le1 (by positivity)
    _ = (n : ℝ) * (L : ℝ) / (2 : ℝ) ^ T_in := mul_one_div _ _

/-- Single backward step of `compStrat` (`Algorithm 2`, lines 4–13). -/
noncomputable def compStratStep (n : ℕ) (F : ℝ → ℝ) (T_in : ℕ) (sU : ℝ × ℝ) (b_i : ℝ) :
    ℝ × ℝ :=
  let s_next := sU.1
  let U_next := sU.2
  @ite (ℝ × ℝ) ((s_next - b_i) * cdfWinProb n F s_next s_next ≤ U_next)
    (Classical.propDecidable _) (s_next, U_next)
    (@ite (ℝ × ℝ) (U_next ≤ (s_next - b_i) * cdfWinProb n F b_i s_next)
      (Classical.propDecidable _) (b_i, 0)
      (let s_i := bisectInner n F b_i s_next U_next T_in
       (s_i, (s_i - b_i) * cdfWinProb n F s_i s_next)))

theorem compStratStep_of_le {n : ℕ} {F : ℝ → ℝ} {T_in : ℕ} {sU : ℝ × ℝ} {b_i : ℝ}
    (h1 : (sU.1 - b_i) * cdfWinProb n F sU.1 sU.1 ≤ sU.2) :
    compStratStep n F T_in sU b_i = (sU.1, sU.2) := by
  simp [compStratStep, h1]

theorem compStratStep_of_not_le_of_le {n : ℕ} {F : ℝ → ℝ} {T_in : ℕ} {sU : ℝ × ℝ} {b_i : ℝ}
    (h1 : ¬((sU.1 - b_i) * cdfWinProb n F sU.1 sU.1 ≤ sU.2))
    (h2 : sU.2 ≤ (sU.1 - b_i) * cdfWinProb n F b_i sU.1) :
    compStratStep n F T_in sU b_i = (b_i, 0) := by
  simp [compStratStep, h1, h2]

theorem compStratStep_of_not_le_of_not_le {n : ℕ} {F : ℝ → ℝ} {T_in : ℕ} {sU : ℝ × ℝ} {b_i : ℝ}
    (h1 : ¬((sU.1 - b_i) * cdfWinProb n F sU.1 sU.1 ≤ sU.2))
    (h2 : ¬(sU.2 ≤ (sU.1 - b_i) * cdfWinProb n F b_i sU.1)) :
    compStratStep n F T_in sU b_i =
      (bisectInner n F b_i sU.1 sU.2 T_in,
        (bisectInner n F b_i sU.1 sU.2 T_in - b_i) *
          cdfWinProb n F (bisectInner n F b_i sU.1 sU.2 T_in) sU.1) := by
  simp [compStratStep, h1, h2]

/-- State `(s_{m₁ + 1 - k}, U_{m₁ + 1 - k})` after `k` backward steps of `Algorithm 2`
(`alg:cdfpa-inner`). -/
noncomputable def compStratState (n : ℕ) (F : ℝ → ℝ) {m₁ : ℕ} (B : DiscreteBids m₁)
    (T_in : ℕ) (U_top : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, U_top)
  | k + 1 =>
      if hk : k ≤ m₁ then
        compStratStep n F T_in (compStratState n F B T_in U_top k) (B.bids ⟨m₁ - k, by omega⟩)
      else
        compStratState n F B T_in U_top k

@[simp]
theorem compStratState_zero (n : ℕ) (F : ℝ → ℝ) {m₁ : ℕ} (B : DiscreteBids m₁)
    (T_in : ℕ) (U_top : ℝ) :
    compStratState n F B T_in U_top 0 = (1, U_top) := by
  rfl

theorem compStratState_succ_of_le (n : ℕ) (F : ℝ → ℝ) {m₁ : ℕ} (B : DiscreteBids m₁)
    (T_in : ℕ) (U_top : ℝ) {k : ℕ} (hk : k ≤ m₁) :
    compStratState n F B T_in U_top (k + 1) =
      compStratStep n F T_in (compStratState n F B T_in U_top k) (B.bids ⟨m₁ - k, by omega⟩) := by
  simp [compStratState, hk]

/-- Jump vector `s = (s_0, ..., s_{m₁ + 1})` computed by `Algorithm 2` (`alg:cdfpa-inner`). -/
noncomputable def compStratJumps (n : ℕ) (F : ℝ → ℝ) {m₁ : ℕ} (B : DiscreteBids m₁)
    (T_in : ℕ) (U_top : ℝ) (i : Fin (m₁ + 2)) : ℝ :=
  (compStratState n F B T_in U_top (m₁ + 1 - i.val)).1

theorem compStratJumps_apply (n : ℕ) (F : ℝ → ℝ) {m₁ : ℕ} (B : DiscreteBids m₁)
    (T_in : ℕ) (U_top : ℝ) (i : Fin (m₁ + 2)) :
    compStratJumps n F B T_in U_top i =
      (compStratState n F B T_in U_top (m₁ + 1 - i.val)).1 := by
  rfl

/-- Auxiliary utility vector `U = (U_0, ..., U_{m₁ + 1})` computed by `Algorithm 2`. -/
noncomputable def compStratUtils (n : ℕ) (F : ℝ → ℝ) {m₁ : ℕ} (B : DiscreteBids m₁)
    (T_in : ℕ) (U_top : ℝ) (i : Fin (m₁ + 2)) : ℝ :=
  (compStratState n F B T_in U_top (m₁ + 1 - i.val)).2

theorem compStratUtils_apply (n : ℕ) (F : ℝ → ℝ) {m₁ : ℕ} (B : DiscreteBids m₁)
    (T_in : ℕ) (U_top : ℝ) (i : Fin (m₁ + 2)) :
    compStratUtils n F B T_in U_top i =
      (compStratState n F B T_in U_top (m₁ + 1 - i.val)).2 := by
  rfl

theorem compStrat_last (n : ℕ) (F : ℝ → ℝ) {m₁ : ℕ} (B : DiscreteBids m₁) (T_in : ℕ)
    (U_top : ℝ) :
    compStratJumps n F B T_in U_top (Fin.last (m₁ + 1)) = 1 ∧
      compStratUtils n F B T_in U_top (Fin.last (m₁ + 1)) = U_top := by
  simp [compStratJumps, compStratUtils]

theorem compStrat_step_eq (n : ℕ) (F : ℝ → ℝ) {m₁ : ℕ} (B : DiscreteBids m₁) (T_in : ℕ)
    (U_top : ℝ) (i : Fin (m₁ + 1)) :
    (compStratJumps n F B T_in U_top i.castSucc, compStratUtils n F B T_in U_top i.castSucc) =
      compStratStep n F T_in
        (compStratJumps n F B T_in U_top i.succ, compStratUtils n F B T_in U_top i.succ)
        (B.bids i) := by
  have hk_eq : m₁ + 1 - i.castSucc.val = (m₁ - i.val) + 1 := by
    have := i.is_lt; dsimp; omega
  have hsucc_eq : m₁ + 1 - i.succ.val = m₁ - i.val := by
    have := i.is_lt; dsimp; omega
  have hk_le : m₁ - i.val ≤ m₁ := Nat.sub_le m₁ i.val
  have hbid_idx : (⟨m₁ - (m₁ - i.val), by omega⟩ : Fin (m₁ + 1)) = i := by
    ext; have := i.is_lt; dsimp; omega
  simp only [compStratJumps, compStratUtils, hk_eq, hsucc_eq, compStratState, hk_le, ↓reduceDIte,
    hbid_idx, Prod.mk.eta]

/-- Fundamental range and monotonicity invariants of `compStrat`: for any `ContinuousCDF` `F`,
`U_top ∈ [0, 1]`, and `T_in : ℕ`, `B.extBid i ≤ s_i ≤ 1`, `s` is monotone, and `U_i ∈ [0, 1]`. -/
theorem compStrat_invariants (n : ℕ) (F : ContinuousCDF) {m₁ : ℕ} (B : DiscreteBids m₁)
    (T_in : ℕ) {U_top : ℝ} (hU : U_top ∈ Icc (0 : ℝ) 1) :
    (∀ i : Fin (m₁ + 2), B.extBid i ≤ compStratJumps n F B T_in U_top i ∧
      compStratJumps n F B T_in U_top i ≤ 1 ∧
      compStratUtils n F B T_in U_top i ∈ Icc (0 : ℝ) 1) ∧
    Monotone (compStratJumps n F B T_in U_top) := by
  have hstate : ∀ k : ℕ, (hk : k ≤ m₁ + 1) →
      let idx : Fin (m₁ + 2) := ⟨m₁ + 1 - k, by omega⟩
      B.extBid idx ≤ (compStratState n F B T_in U_top k).1 ∧
        (compStratState n F B T_in U_top k).1 ≤ 1 ∧
        (compStratState n F B T_in U_top k).2 ∈ Icc (0 : ℝ) 1 ∧
        ∀ (_ : 0 < k), (compStratState n F B T_in U_top k).1 ≤
          (compStratState n F B T_in U_top (k - 1)).1 := by
    intro k
    induction k with
    | zero =>
      intro _
      change B.extBid (Fin.last (m₁ + 1)) ≤ (compStratState n F B T_in U_top 0).1 ∧ _
      simp [hU]
    | succ k ih =>
      intro hk
      have hk_le : k ≤ m₁ := by omega
      obtain ⟨hprev_lo, hprev_hi, hprev_U, -⟩ := ih (by omega)
      simp only [compStratState, hk_le, ↓reduceDIte, Nat.add_sub_cancel]
      set s_next := (compStratState n F B T_in U_top k).1
      set U_next := (compStratState n F B T_in U_top k).2
      let i : Fin (m₁ + 1) := ⟨m₁ - k, by omega⟩
      have hidx_prev : (⟨m₁ + 1 - k, by omega⟩ : Fin (m₁ + 2)) = i.succ := by
        ext; dsimp [i]; omega
      have hidx_curr : (⟨m₁ + 1 - (k + 1), by omega⟩ : Fin (m₁ + 2)) = i.castSucc := by
        ext; dsimp [i]; omega
      rw [hidx_prev] at hprev_lo
      rw [hidx_curr, B.extBid_castSucc]
      have hbi_lt : B.bids i < s_next :=
        (B.extBid_castSucc i ▸ B.extBid_strictMono (Fin.castSucc_lt_succ (i := i))).trans_le
          hprev_lo
      have hbi_0 : 0 ≤ B.bids i := B.bids_zero ▸ B.bids_strictMono.monotone (Fin.zero_le i)
      by_cases hc1 : (s_next - B.bids i) * cdfWinProb n F s_next s_next ≤ U_next
      · rw [compStratStep_of_le hc1]
        exact ⟨hbi_lt.le, hprev_hi, hprev_U, fun _ ↦ le_rfl⟩
      · by_cases hc2 : U_next ≤ (s_next - B.bids i) * cdfWinProb n F (B.bids i) s_next
        · rw [compStratStep_of_not_le_of_le hc1 hc2]
          exact ⟨le_rfl, hbi_lt.le.trans hprev_hi, ⟨le_rfl, zero_le_one⟩, fun _ ↦ hbi_lt.le⟩
        · rw [compStratStep_of_not_le_of_not_le hc1 hc2]
          -- `bisectInner` stays strictly inside `(B.bids i, s_next)` by interval halving:
          have hbs_mem : bisectInner n F (B.bids i) s_next U_next T_in ∈ Ioo (B.bids i) s_next := by
            have hinv_lh : ∀ t : ℕ,
                let lh := (bisectInnerStep n F (B.bids i) s_next U_next)^[t] (B.bids i, s_next)
                B.bids i ≤ lh.1 ∧ lh.1 < lh.2 ∧ lh.2 ≤ s_next := by
              intro t; induction t with
              | zero => exact ⟨le_rfl, hbi_lt, le_rfl⟩
              | succ t iht =>
                rw [Function.iterate_succ_apply']
                set lh := (bisectInnerStep n F (B.bids i) s_next U_next)^[t] (B.bids i, s_next)
                obtain ⟨h1, hlt, h2⟩ := iht
                by_cases hb_c :
                    (s_next - B.bids i) * cdfWinProb n F ((lh.1 + lh.2) / 2) s_next ≤ U_next
                · rw [bisectInnerStep_of_le hb_c]
                  exact ⟨by linarith, by linarith, h2⟩
                · rw [bisectInnerStep_of_not_le hb_c]
                  exact ⟨h1, by linarith, by linarith⟩
            obtain ⟨h1, hlt, h2⟩ := hinv_lh T_in
            dsimp [bisectInner]
            exact ⟨by linarith, by linarith⟩
          set s_i := bisectInner n F (B.bids i) s_next U_next T_in
          have hs_i_01 : s_i ∈ Icc (0 : ℝ) 1 :=
            ⟨hbi_0.trans hbs_mem.1.le, hbs_mem.2.le.trans hprev_hi⟩
          have hs_next_01 : s_next ∈ Icc (0 : ℝ) 1 := ⟨hbi_0.trans hbi_lt.le, hprev_hi⟩
          have hwin_nn : 0 ≤ cdfWinProb n F s_i s_next :=
            cdfWinProb_nonneg n (F.mem_Icc hs_i_01).1 (F.mem_Icc hs_next_01).1
          have hwin_le1 : cdfWinProb n F s_i s_next ≤ 1 :=
            cdfWinProb_le_one n (F.mem_Icc hs_i_01).1 (F.mem_Icc hs_i_01).2
              (F.mem_Icc hs_next_01).1 (F.mem_Icc hs_next_01).2
          have hU_i_nn : 0 ≤ (s_i - B.bids i) * cdfWinProb n F s_i s_next :=
            mul_nonneg (sub_pos.mpr hbs_mem.1).le hwin_nn
          have hU_i_le1 : (s_i - B.bids i) * cdfWinProb n F s_i s_next ≤ 1 :=
            (mul_le_mul (by linarith [hs_i_01.2]) hwin_le1 hwin_nn zero_le_one).trans (by norm_num)
          exact ⟨hbs_mem.1.le, hs_i_01.2, ⟨hU_i_nn, hU_i_le1⟩, fun _ ↦ hbs_mem.2.le⟩
  refine ⟨fun i ↦ ?_, ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := hstate (m₁ + 1 - i.val) (by omega)
    have hidx : (⟨m₁ + 1 - (m₁ + 1 - i.val), by omega⟩ : Fin (m₁ + 2)) = i := by
      ext; have := i.is_lt; dsimp; omega
    rw [hidx] at h1
    exact ⟨h1, h2, h3⟩
  · -- Monotonicity of `compStratJumps`:
    have hchain : ∀ d k : ℕ, k + d ≤ m₁ + 1 →
        (compStratState n F B T_in U_top (k + d)).1 ≤
          (compStratState n F B T_in U_top k).1 := by
      intro d
      induction d with
      | zero => intro k _; simp
      | succ d ih =>
        intro k hkd
        have hstep := (hstate (k + d + 1) hkd).2.2.2 (by omega)
        exact hstep.trans (ih k (by omega))
    intro i j hij
    have hsub_le : m₁ + 1 - j.val ≤ m₁ + 1 - i.val := Nat.sub_le_sub_left hij (m₁ + 1)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hsub_le
    dsimp [compStratJumps]
    rw [hd]
    exact hchain d (m₁ + 1 - j.val) (by omega)

/-! ### 2. Algorithm 1 (`alg:cdfpa-outer`) and Lemma 4.4 (`lem:cdfpa-algo-endpoints`) -/

/-- Single outer binary search step on `(U_lo, U_hi, s_r)` (`Algorithm 1`, lines 6–14). -/
noncomputable def cdfpaOuterStep (n : ℕ) (F : ℝ → ℝ) {m₁ : ℕ} (B : DiscreteBids m₁)
    (T_in : ℕ) (st : ℝ × ℝ × (Fin (m₁ + 2) → ℝ)) : ℝ × ℝ × (Fin (m₁ + 2) → ℝ) :=
  let U_mid := (st.1 + st.2.1) / 2
  let s_mid := compStratJumps n F B T_in U_mid
  @ite (ℝ × ℝ × (Fin (m₁ + 2) → ℝ)) (s_mid 0 = 0) (Classical.propDecidable _)
    (U_mid, st.2.1, st.2.2) (st.1, U_mid, s_mid)

theorem cdfpaOuterStep_of_eq_zero {n : ℕ} {F : ℝ → ℝ} {m₁ : ℕ} {B : DiscreteBids m₁}
    {T_in : ℕ} {st : ℝ × ℝ × (Fin (m₁ + 2) → ℝ)}
    (h : compStratJumps n F B T_in ((st.1 + st.2.1) / 2) 0 = 0) :
    cdfpaOuterStep n F B T_in st = ((st.1 + st.2.1) / 2, st.2.1, st.2.2) := by
  simp [cdfpaOuterStep, h]

theorem cdfpaOuterStep_of_ne_zero {n : ℕ} {F : ℝ → ℝ} {m₁ : ℕ} {B : DiscreteBids m₁}
    {T_in : ℕ} {st : ℝ × ℝ × (Fin (m₁ + 2) → ℝ)}
    (h : compStratJumps n F B T_in ((st.1 + st.2.1) / 2) 0 ≠ 0) :
    cdfpaOuterStep n F B T_in st =
      (st.1, (st.1 + st.2.1) / 2, compStratJumps n F B T_in ((st.1 + st.2.1) / 2)) := by
  simp [cdfpaOuterStep, h]

/-- Outer state `(U_lo, U_hi, s_r)` after `t` iterations of `Algorithm 1` (`alg:cdfpa-outer`). -/
noncomputable def cdfpaOuterState (n : ℕ) (F : ℝ → ℝ) {m₁ : ℕ} (B : DiscreteBids m₁)
    (T_in T_out : ℕ) : ℝ × ℝ × (Fin (m₁ + 2) → ℝ) :=
  (cdfpaOuterStep n F B T_in)^[T_out] (0, 1, compStratJumps n F B T_in 1)

theorem cdfpaOuterState_zero (n : ℕ) (F : ℝ → ℝ) {m₁ : ℕ} (B : DiscreteBids m₁) (T_in : ℕ) :
    cdfpaOuterState n F B T_in 0 = (0, 1, compStratJumps n F B T_in 1) := by
  rfl

theorem cdfpaOuterState_succ (n : ℕ) (F : ℝ → ℝ) {m₁ : ℕ} (B : DiscreteBids m₁)
    (T_in t : ℕ) :
    cdfpaOuterState n F B T_in (t + 1) =
      cdfpaOuterStep n F B T_in (cdfpaOuterState n F B T_in t) := by
  exact Function.iterate_succ_apply' _ _ _

/-- Final jump vector `s* = (0, s^r_1, ..., s^r_{m₁ + 1})` returned by `Algorithm 1`
(`arxiv-FPA.tex:837`). -/
noncomputable def cdfpaOuterJumps (n : ℕ) (F : ℝ → ℝ) {m₁ : ℕ} (B : DiscreteBids m₁)
    (T_in T_out : ℕ) (i : Fin (m₁ + 2)) : ℝ :=
  if i = 0 then 0 else (cdfpaOuterState n F B T_in T_out).2.2 i

theorem cdfpaOuterJumps_eq_ite (n : ℕ) (F : ℝ → ℝ) {m₁ : ℕ} (B : DiscreteBids m₁)
    (T_in T_out : ℕ) (i : Fin (m₁ + 2)) :
    cdfpaOuterJumps n F B T_in T_out i =
      if i = 0 then 0 else (cdfpaOuterState n F B T_in T_out).2.2 i := by
  rfl

/-- **Lemma 4.4 (`lem:cdfpa-algo-endpoints`, `arxiv-FPA.tex:883`)**: Under `n ≥ 1` and an
`ε`-strongly increasing (`0 < ε`) `ContinuousCDF` `F`, `compStrat` at `U = 0` gives `s_0 = 0`,
`compStrat` at `U = 1` gives `s_0 = 1 > 0`, and every iteration `t` of the outer loop maintains
`0 ≤ U^ℓ < U^r ≤ 1`, `U^r - U^ℓ = 1 / 2 ^ t`, `s^r = compStratJumps ... U^r`, `s^ℓ_0 = 0`, and
`0 < s^r_0`. -/
theorem cdfpa_algo_endpoints {n m₁ : ℕ} (hn : 1 ≤ n) (F : ContinuousCDF) {ε : ℝ}
    (hε : 0 < ε) (hstrong : IsStronglyIncreasingOn ε (Icc 0 1) F)
    (B : DiscreteBids m₁) (T_in : ℕ) :
    compStratJumps n F B T_in 0 0 = 0 ∧
      compStratJumps n F B T_in 1 0 = 1 ∧
      ∀ t : ℕ,
        let st := cdfpaOuterState n F B T_in t
        0 ≤ st.1 ∧ st.1 < st.2.1 ∧ st.2.1 ≤ 1 ∧
          st.2.1 - st.1 = 1 / (2 : ℝ) ^ t ∧
          st.2.2 = compStratJumps n F B T_in st.2.1 ∧
          compStratJumps n F B T_in st.1 0 = 0 ∧
          0 < st.2.2 0 := by
  -- 1. At `U = 0`, every backward step enters Branch 2 (`s_i = b_i`, `U_i = 0`):
  have hU0 : ∀ k : ℕ, (hk : k ≤ m₁ + 1) →
      (compStratState n F B T_in 0 k).2 = 0 ∧
        ∀ (hpos : 0 < k),
          (compStratState n F B T_in 0 k).1 = B.bids ⟨m₁ + 1 - k, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; simp [compStratState]
    | succ k ih =>
      intro hk
      have hk_le : k ≤ m₁ := by omega
      obtain ⟨hU_prev, _⟩ := ih (by omega)
      simp only [compStratState, hk_le, ↓reduceDIte]
      set s_next := (compStratState n F B T_in 0 k).1
      let i : Fin (m₁ + 1) := ⟨m₁ - k, by omega⟩
      have hs_next_gt : B.bids i < s_next := by
        have hinv := (compStrat_invariants n F B T_in ⟨le_rfl, zero_le_one⟩).1 i.succ
        have hidx : m₁ + 1 - i.succ.val = k := by dsimp [i]; omega
        rw [compStratJumps_apply, hidx] at hinv
        exact (B.extBid_castSucc i ▸ B.extBid_strictMono (Fin.castSucc_lt_succ (i := i))).trans_le
          hinv.1
      have hs_next_pos : 0 < s_next :=
        (B.bids_zero ▸ B.bids_strictMono.monotone (Fin.zero_le i)).trans_lt hs_next_gt
      have hs_next_le1 : s_next ≤ 1 := by
        have hinv := (compStrat_invariants n F B T_in ⟨le_rfl, zero_le_one⟩).1 i.succ
        have hidx : m₁ + 1 - i.succ.val = k := by dsimp [i]; omega
        rw [compStratJumps_apply, hidx] at hinv
        exact hinv.2.1
      have hFs_pos : 0 < F s_next := by
        have h := hstrong 0 ⟨le_rfl, zero_le_one⟩ s_next ⟨hs_next_pos.le, hs_next_le1⟩
          hs_next_pos.le
        rw [F.zero_eq, zero_add, sub_zero] at h
        exact (mul_pos hε hs_next_pos).trans_le h
      have htop_pos : 0 < (s_next - B.bids i) * cdfWinProb n F s_next s_next := by
        rw [cdfWinProb_self hn]
        exact mul_pos (sub_pos.mpr hs_next_gt) (pow_pos hFs_pos _)
      have hbot_nn : 0 ≤ (s_next - B.bids i) * cdfWinProb n F (B.bids i) s_next := by
        have hbi_01 : B.bids i ∈ Icc (0 : ℝ) 1 :=
          ⟨B.bids_zero ▸ B.bids_strictMono.monotone (Fin.zero_le i),
            (B.bids_strictMono.monotone (Fin.le_last i)).trans B.bids_last_lt_one.le⟩
        exact mul_nonneg (sub_pos.mpr hs_next_gt).le
          (cdfWinProb_nonneg n (F.mem_Icc hbi_01).1 (F.mem_Icc ⟨hs_next_pos.le, hs_next_le1⟩).1)
      have hc1 : ¬((s_next - B.bids i) * cdfWinProb n F s_next s_next ≤
          (compStratState n F B T_in 0 k).2) := by
        rw [hU_prev]; exact not_le.mpr htop_pos
      have hc2 : (compStratState n F B T_in 0 k).2 ≤
          (s_next - B.bids i) * cdfWinProb n F (B.bids i) s_next := by
        rw [hU_prev]; exact hbot_nn
      rw [compStratStep_of_not_le_of_le hc1 hc2]
      refine ⟨rfl, fun _ ↦ ?_⟩
      refine congrArg B.bids ?_
      ext; dsimp [i]; omega
  have hs0_zero : compStratJumps n F B T_in 0 0 = 0 := by
    dsimp [compStratJumps]
    rw [(hU0 (m₁ + 1) le_rfl).2 (by omega)]
    simpa using B.bids_zero
  -- 2. At `U = 1`, every backward step enters Branch 1 (`s_i = 1`, `U_i = 1`):
  have hU1 : ∀ k : ℕ, k ≤ m₁ + 1 → compStratState n F B T_in 1 k = (1, 1) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hk_le : k ≤ m₁ := by omega
      simp only [compStratState, hk_le, ↓reduceDIte, ih (by omega)]
      let i : Fin (m₁ + 1) := ⟨m₁ - k, by omega⟩
      have hbi_nn : 0 ≤ B.bids i := B.bids_zero ▸ B.bids_strictMono.monotone (Fin.zero_le i)
      have hle1 : ((1, (1 : ℝ)).1 - B.bids i) * cdfWinProb n F (1, (1 : ℝ)).1 (1, (1 : ℝ)).1 ≤
          (1, (1 : ℝ)).2 := by
        dsimp
        rw [cdfWinProb_self hn, F.one_eq, one_pow, mul_one]
        linarith [hbi_nn]
      exact compStratStep_of_le hle1
  have hs1_one : compStratJumps n F B T_in 1 0 = 1 := by
    dsimp [compStratJumps]
    rw [hU1 (m₁ + 1) le_rfl]
  refine ⟨hs0_zero, hs1_one, fun t ↦ ?_⟩
  induction t with
  | zero =>
    simp [cdfpaOuterState, hs0_zero, hs1_one]
  | succ t ih =>
    dsimp only
    rw [cdfpaOuterState_succ]
    set st := cdfpaOuterState n F B T_in t
    obtain ⟨hlo0, hlt, hhi1, hlen, hsr_eq, hslo0, hsr_pos⟩ := ih
    set U_mid := (st.1 + st.2.1) / 2
    set s_mid := compStratJumps n F B T_in U_mid
    by_cases hmid0 : s_mid 0 = 0
    · rw [cdfpaOuterStep_of_eq_zero hmid0]
      refine ⟨by dsimp [U_mid]; linarith, by dsimp [U_mid]; linarith, hhi1, ?_, hsr_eq, hmid0,
        hsr_pos⟩
      have hdiff : st.2.1 - U_mid = (st.2.1 - st.1) / 2 := by dsimp [U_mid]; ring
      rw [hdiff, hlen, div_div, ← pow_succ]
    · rw [cdfpaOuterStep_of_ne_zero hmid0]
      have hU_mid_mem : U_mid ∈ Icc (0 : ℝ) 1 :=
        ⟨by dsimp [U_mid]; linarith, by dsimp [U_mid]; linarith⟩
      have hs_mid_nn : 0 ≤ s_mid 0 := by
        have h := (compStrat_invariants n F B T_in hU_mid_mem).1 0
        simpa using h.1
      refine ⟨hlo0, by dsimp [U_mid]; linarith, by dsimp [U_mid]; linarith, ?_, rfl, hslo0,
        lt_of_le_of_ne hs_mid_nn (Ne.symm hmid0)⟩
      have hdiff : U_mid - st.1 = (st.2.1 - st.1) / 2 := by dsimp [U_mid]; ring
      rw [hdiff, hlen, div_div, ← pow_succ]

/-! ### 3. Lemma 4.5 (`lem:cdfpa-algo-lipschitz`) -/

private lemma two_mul_add_one_le_two_pow_succ (n : ℕ) : 2 * (n + 1) ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

private lemma abs_max_sub_max_le (a₁ a₂ b₁ b₂ : ℝ) :
    |max a₁ b₁ - max a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  rcases le_total a₁ b₁ with h1 | h1 <;> rcases le_total a₂ b₂ with h2 | h2
  · simp only [max_eq_right h1, max_eq_right h2, le_max_right]
  · rw [max_eq_right h1, max_eq_left h2, abs_le]
    exact ⟨by linarith [neg_abs_le (a₁ - a₂), le_max_left |a₁ - a₂| |b₁ - b₂|],
      by linarith [le_abs_self (b₁ - b₂), le_max_right |a₁ - a₂| |b₁ - b₂|]⟩
  · rw [max_eq_left h1, max_eq_right h2, abs_le]
    exact ⟨by linarith [neg_abs_le (b₁ - b₂), le_max_right |a₁ - a₂| |b₁ - b₂|],
      by linarith [le_abs_self (a₁ - a₂), le_max_left |a₁ - a₂| |b₁ - b₂|]⟩
  · simp only [max_eq_left h1, max_eq_left h2, le_max_left]

private lemma abs_min_sub_min_le (a₁ a₂ b₁ b₂ : ℝ) :
    |min a₁ b₁ - min a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  rcases le_total a₁ b₁ with h1 | h1 <;> rcases le_total a₂ b₂ with h2 | h2
  · simp only [min_eq_left h1, min_eq_left h2, le_max_left]
  · rw [min_eq_left h1, min_eq_right h2, abs_le]
    exact ⟨by linarith [neg_abs_le (a₁ - a₂), le_max_left |a₁ - a₂| |b₁ - b₂|],
      by linarith [le_abs_self (b₁ - b₂), le_max_right |a₁ - a₂| |b₁ - b₂|]⟩
  · rw [min_eq_right h1, min_eq_left h2, abs_le]
    exact ⟨by linarith [neg_abs_le (b₁ - b₂), le_max_right |a₁ - a₂| |b₁ - b₂|],
      by linarith [le_abs_self (a₁ - a₂), le_max_left |a₁ - a₂| |b₁ - b₂|]⟩
  · simp only [min_eq_right h1, min_eq_right h2, le_max_right]

private lemma compStratStep_eq4 {n m₁ : ℕ} (F : ContinuousCDF) {L : ℝ≥0}
    (hF_lip : LipschitzOnWith L F (Icc (0 : ℝ) 1)) (B : DiscreteBids m₁)
    {δ : ℝ} (hδ : 0 < δ) {T_in : ℕ} (hT_in : (n : ℝ) * (L : ℝ) / (2 : ℝ) ^ T_in ≤ δ)
    (i : Fin (m₁ + 1)) (s_hi U_hi : ℝ)
    (hshi_lo : B.extBid i.succ ≤ s_hi) (hshi_hi : s_hi ≤ 1) :
    let res := compStratStep n F T_in (s_hi, U_hi) (B.bids i)
    let U_hat := max ((s_hi - B.bids i) * cdfWinProb n F (B.bids i) s_hi)
      (min U_hi ((s_hi - B.bids i) * cdfWinProb n F s_hi s_hi))
    let U_tilde := (s_hi - B.bids i) * cdfWinProb n F res.1 s_hi
    res.1 ∈ Icc (B.bids i) s_hi ∧
      U_tilde ∈ Icc (0 : ℝ) 1 ∧
      |U_tilde - U_hat| ≤ δ ∧
      res.2 = (res.1 - B.bids i) * cdfWinProb n F res.1 s_hi +
        max 0 (U_hi - (s_hi - B.bids i) * cdfWinProb n F s_hi s_hi) := by
  have hbi_lt : B.bids i < s_hi :=
    (B.extBid_castSucc i ▸ B.extBid_strictMono (Fin.castSucc_lt_succ (i := i))).trans_le hshi_lo
  have hbi_0 : 0 ≤ B.bids i := B.bids_zero ▸ B.bids_strictMono.monotone (Fin.zero_le i)
  have hbi_01 : B.bids i ∈ Icc (0 : ℝ) 1 :=
    ⟨hbi_0, (B.bids_strictMono.monotone (Fin.le_last i)).trans B.bids_last_lt_one.le⟩
  have hshi_01 : s_hi ∈ Icc (0 : ℝ) 1 := ⟨hbi_0.trans hbi_lt.le, hshi_hi⟩
  have hg_mono : (s_hi - B.bids i) * cdfWinProb n F (B.bids i) s_hi ≤
      (s_hi - B.bids i) * cdfWinProb n F s_hi s_hi :=
    mul_le_mul_of_nonneg_left
      (cdfWinProb_mono n (F.mem_Icc hbi_01).1 (F.mem_Icc hshi_01).1
        (F.mono hbi_01 hshi_01 hbi_lt.le) le_rfl)
      (sub_pos.mpr hbi_lt).le
  have htilde_01 : ∀ z ∈ Icc (B.bids i) s_hi,
      (s_hi - B.bids i) * cdfWinProb n F z s_hi ∈ Icc (0 : ℝ) 1 := fun z hz ↦ by
    have hz_01 : z ∈ Icc (0 : ℝ) 1 := ⟨hbi_0.trans hz.1, hz.2.trans hshi_hi⟩
    have hw_nn := cdfWinProb_nonneg n (F.mem_Icc hz_01).1 (F.mem_Icc hshi_01).1
    have hw_le1 := cdfWinProb_le_one n (F.mem_Icc hz_01).1 (F.mem_Icc hz_01).2
      (F.mem_Icc hshi_01).1 (F.mem_Icc hshi_01).2
    exact ⟨mul_nonneg (sub_pos.mpr hbi_lt).le hw_nn,
      (mul_le_mul (by linarith [hshi_01.2]) hw_le1 hw_nn zero_le_one).trans (by norm_num)⟩
  dsimp only
  by_cases hc1 : (s_hi - B.bids i) * cdfWinProb n F s_hi s_hi ≤ U_hi
  · rw [compStratStep_of_le hc1]
    dsimp only
    have hmin : min U_hi ((s_hi - B.bids i) * cdfWinProb n F s_hi s_hi) =
        (s_hi - B.bids i) * cdfWinProb n F s_hi s_hi := min_eq_right hc1
    have hmax : max ((s_hi - B.bids i) * cdfWinProb n F (B.bids i) s_hi)
        ((s_hi - B.bids i) * cdfWinProb n F s_hi s_hi) =
        (s_hi - B.bids i) * cdfWinProb n F s_hi s_hi := max_eq_right hg_mono
    refine ⟨⟨hbi_lt.le, le_rfl⟩, htilde_01 s_hi ⟨hbi_lt.le, le_rfl⟩,
      by rw [hmin, hmax, sub_self, abs_zero]; exact hδ.le, ?_⟩
    rw [max_eq_right (sub_nonneg.mpr hc1)]; ring
  · by_cases hc2 : U_hi ≤ (s_hi - B.bids i) * cdfWinProb n F (B.bids i) s_hi
    · rw [compStratStep_of_not_le_of_le hc1 hc2]
      dsimp only
      have hmin : min U_hi ((s_hi - B.bids i) * cdfWinProb n F s_hi s_hi) = U_hi :=
        min_eq_left (le_of_not_ge hc1)
      have hmax : max ((s_hi - B.bids i) * cdfWinProb n F (B.bids i) s_hi) U_hi =
          (s_hi - B.bids i) * cdfWinProb n F (B.bids i) s_hi := max_eq_left hc2
      refine ⟨⟨le_rfl, hbi_lt.le⟩, htilde_01 (B.bids i) ⟨le_rfl, hbi_lt.le⟩,
        by rw [hmin, hmax, sub_self, abs_zero]; exact hδ.le, ?_⟩
      rw [sub_self, zero_mul, zero_add, max_eq_left (by linarith [le_of_not_ge hc1])]
    · rw [compStratStep_of_not_le_of_not_le hc1 hc2]
      dsimp only
      obtain ⟨hs_mem, hs_err⟩ := bisectInner_spec F hF_lip hbi_0 hbi_lt hshi_hi
        (not_le.mp hc2) (not_le.mp hc1) T_in
      set s_i := bisectInner n F (B.bids i) s_hi U_hi T_in
      have hmin : min U_hi ((s_hi - B.bids i) * cdfWinProb n F s_hi s_hi) = U_hi :=
        min_eq_left (le_of_not_ge hc1)
      have hmax : max ((s_hi - B.bids i) * cdfWinProb n F (B.bids i) s_hi) U_hi = U_hi :=
        max_eq_right (le_of_not_ge hc2)
      refine ⟨Ioo_subset_Icc_self hs_mem, htilde_01 s_i (Ioo_subset_Icc_self hs_mem),
        by rw [hmin, hmax]; exact hs_err.trans hT_in, ?_⟩
      rw [max_eq_left (by linarith [le_of_not_ge hc1]), add_zero]

private lemma compStrat_step_lip_core {n m₁ : ℕ} (hn : 2 ≤ n) (F : ContinuousCDF) {L : ℝ≥0}
    (hF_lip : LipschitzOnWith L F (Icc (0 : ℝ) 1))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hstrong : IsStronglyIncreasingOn ε (Icc 0 1) F)
    (B : DiscreteBids m₁) (hm₁_pos : 0 < m₁) {δ : ℝ}
    (i : Fin (m₁ + 1)) (s_hi U_hi s'_hi U'_hi M_k : ℝ) (res res' : ℝ × ℝ)
    (hMk_nn : 0 ≤ M_k) (hδ_le_Mk : δ ≤ M_k)
    (hs_ih : |s_hi - s'_hi| ≤ M_k) (hU_ih : |U_hi - U'_hi| ≤ M_k)
    (hshi_lo : B.extBid i.succ ≤ s_hi) (hshi_hi : s_hi ≤ 1)
    (hs'hi_lo : B.extBid i.succ ≤ s'_hi) (hs'hi_hi : s'_hi ≤ 1)
    (hs_mem : res.1 ∈ Icc (B.bids i) s_hi) (hs'_mem : res'.1 ∈ Icc (B.bids i) s'_hi)
    (htilde_01 : (s_hi - B.bids i) * cdfWinProb n F res.1 s_hi ∈ Icc (0 : ℝ) 1)
    (htilde'_01 : (s'_hi - B.bids i) * cdfWinProb n F res'.1 s'_hi ∈ Icc (0 : ℝ) 1)
    (htilde_err : |(s_hi - B.bids i) * cdfWinProb n F res.1 s_hi -
      max ((s_hi - B.bids i) * cdfWinProb n F (B.bids i) s_hi)
        (min U_hi ((s_hi - B.bids i) * cdfWinProb n F s_hi s_hi))| ≤ δ)
    (htilde'_err : |(s'_hi - B.bids i) * cdfWinProb n F res'.1 s'_hi -
      max ((s'_hi - B.bids i) * cdfWinProb n F (B.bids i) s'_hi)
        (min U'_hi ((s'_hi - B.bids i) * cdfWinProb n F s'_hi s'_hi))| ≤ δ)
    (hU_eq : res.2 = (res.1 - B.bids i) * cdfWinProb n F res.1 s_hi +
      max 0 (U_hi - (s_hi - B.bids i) * cdfWinProb n F s_hi s_hi))
    (hU'_eq : res'.2 = (res'.1 - B.bids i) * cdfWinProb n F res'.1 s'_hi +
      max 0 (U'_hi - (s'_hi - B.bids i) * cdfWinProb n F s'_hi s'_hi))
    (hcase : (s_hi = 1 ∧ s'_hi = 1) ∨ B.extBid i.succ < 1) :
    let R := 6 * (n : ℝ) ^ 2 * (L : ℝ) ^ 3 * ε ^ (-(4 * n : ℤ)) * B.minGap ^ (-(2 * n : ℤ))
    |res.1 - res'.1| ≤ R * M_k ∧ |res.2 - res'.2| ≤ R * M_k := by
  have hL1 : 1 ≤ (L : ℝ) := one_le_of_lipschitz_continuousCDF F hF_lip
  have hα_pos : 0 < B.minGap := B.minGap_pos
  have hα_le1 : B.minGap ≤ 1 := B.minGap_le_one
  have hα_half : B.minGap ≤ 1 / 2 := B.minGap_le_half hm₁_pos
  have h2_pow_α : (2 * ((n : ℝ) + 1)) * B.minGap ^ (-((n - 1 : ℕ) : ℤ)) ≤
      B.minGap ^ (-(2 * n : ℤ)) := by
    have hnat_ineq : (2 * ((n : ℝ) + 1)) ≤ (2 : ℝ) ^ (n + 1) := by
      exact_mod_cast two_mul_add_one_le_two_pow_succ n
    have h2_le_inv : (2 : ℝ) ≤ B.minGap⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hα_pos]; linarith
    have hpow_inv : (2 : ℝ) ^ (n + 1) ≤ B.minGap ^ (-((n + 1 : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact pow_le_pow_left₀ (by norm_num) h2_le_inv _
    calc (2 * ((n : ℝ) + 1)) * B.minGap ^ (-((n - 1 : ℕ) : ℤ))
        ≤ B.minGap ^ (-((n + 1 : ℕ) : ℤ)) * B.minGap ^ (-((n - 1 : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_right (hnat_ineq.trans hpow_inv) (by positivity)
      _ = B.minGap ^ (-(2 * n : ℤ)) := by
          rw [← zpow_add₀ hα_pos.ne']; congr 1; omega
  set R : ℝ := 6 * (n : ℝ) ^ 2 * (L : ℝ) ^ 3 * ε ^ (-(4 * n : ℤ)) * B.minGap ^ (-(2 * n : ℤ))
  have hbi_01 : B.bids i ∈ Icc (0 : ℝ) 1 :=
    ⟨B.bids_zero ▸ B.bids_strictMono.monotone (Fin.zero_le i),
      (B.bids_strictMono.monotone (Fin.le_last i)).trans B.bids_last_lt_one.le⟩
  have hbi_lt_succ : B.bids i < B.extBid i.succ :=
    B.extBid_castSucc i ▸ B.extBid_strictMono Fin.castSucc_lt_succ
  have hshi_01 : s_hi ∈ Icc (0 : ℝ) 1 :=
    ⟨hbi_01.1.trans (hbi_lt_succ.le.trans hshi_lo), hshi_hi⟩
  have hs'hi_01 : s'_hi ∈ Icc (0 : ℝ) 1 :=
    ⟨hbi_01.1.trans (hbi_lt_succ.le.trans hs'hi_lo), hs'hi_hi⟩
  have hlip_prod : ∀ z₁ z₂ w₁ w₂ : ℝ,
      z₁ ∈ Icc (0 : ℝ) 1 → z₂ ∈ Icc (0 : ℝ) 1 → w₁ ∈ Icc (0 : ℝ) 1 → w₂ ∈ Icc (0 : ℝ) 1 →
      |(z₁ - B.bids i) * cdfWinProb n F w₁ z₁ - (z₂ - B.bids i) * cdfWinProb n F w₂ z₂| ≤
        |z₁ - z₂| + ((n - 1 : ℕ) : ℝ) * (L : ℝ) * max |w₁ - w₂| |z₁ - z₂| := by
    intro z₁ z₂ w₁ w₂ hz₁ hz₂ hw₁ hw₂
    have hdlip := lipschitzOnWith_iff_dist_le_mul.mp
      (lipschitzOnWith_cdfWinProb_sharp n (fun x hx ↦ F.mem_Icc hx) hF_lip)
      (w₁, z₁) ⟨hw₁, hz₁⟩ (w₂, z₂) ⟨hw₂, hz₂⟩
    have hcast : ((n - 1 : ℝ≥0) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
      rcases n with _ | m; · omega
      · simp
    rw [Real.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, NNReal.coe_mul, hcast] at hdlip
    have hw_le1 : |cdfWinProb n F w₁ z₁| ≤ 1 := by
      rw [abs_of_nonneg (cdfWinProb_nonneg n (F.mem_Icc hw₁).1 (F.mem_Icc hz₁).1)]
      exact cdfWinProb_le_one n (F.mem_Icc hw₁).1 (F.mem_Icc hw₁).2
        (F.mem_Icc hz₁).1 (F.mem_Icc hz₁).2
    have hz_le1 : |z₂ - B.bids i| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hz₂.1, hbi_01.2], by linarith [hz₂.2, hbi_01.1]⟩
    calc |(z₁ - B.bids i) * cdfWinProb n F w₁ z₁ - (z₂ - B.bids i) * cdfWinProb n F w₂ z₂|
        = |(z₁ - z₂) * cdfWinProb n F w₁ z₁ +
            (z₂ - B.bids i) * (cdfWinProb n F w₁ z₁ - cdfWinProb n F w₂ z₂)| := by ring_nf
      _ ≤ |z₁ - z₂| * |cdfWinProb n F w₁ z₁| +
            |z₂ - B.bids i| * |cdfWinProb n F w₁ z₁ - cdfWinProb n F w₂ z₂| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ |z₁ - z₂| * 1 + 1 * (((n - 1 : ℕ) : ℝ) * (L : ℝ) * max |w₁ - w₂| |z₁ - z₂|) :=
          add_le_add (mul_le_mul_of_nonneg_left hw_le1 (abs_nonneg _))
            (mul_le_mul hz_le1 hdlip (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  have hcast_n1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h1n1L_le : 1 + ((n - 1 : ℕ) : ℝ) * (L : ℝ) ≤ (n : ℝ) * (L : ℝ) := by
    rw [hcast_n1, sub_mul, one_mul]; linarith [hL1]
  have hf_bot : |(s_hi - B.bids i) * cdfWinProb n F (B.bids i) s_hi -
      (s'_hi - B.bids i) * cdfWinProb n F (B.bids i) s'_hi| ≤ (n : ℝ) * (L : ℝ) * M_k :=
    (hlip_prod s_hi s'_hi (B.bids i) (B.bids i) hshi_01 hs'hi_01 hbi_01 hbi_01).trans
      (by rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
          calc |s_hi - s'_hi| + ((n - 1 : ℕ) : ℝ) * (L : ℝ) * |s_hi - s'_hi|
              = (1 + ((n - 1 : ℕ) : ℝ) * (L : ℝ)) * |s_hi - s'_hi| := by ring
            _ ≤ ((n : ℝ) * (L : ℝ)) * M_k :=
                mul_le_mul h1n1L_le hs_ih (abs_nonneg _) (by positivity))
  have hf_top : |(s_hi - B.bids i) * cdfWinProb n F s_hi s_hi -
      (s'_hi - B.bids i) * cdfWinProb n F s'_hi s'_hi| ≤ (n : ℝ) * (L : ℝ) * M_k :=
    (hlip_prod s_hi s'_hi s_hi s'_hi hshi_01 hs'hi_01 hshi_01 hs'hi_01).trans
      (by rw [max_self]
          calc |s_hi - s'_hi| + ((n - 1 : ℕ) : ℝ) * (L : ℝ) * |s_hi - s'_hi|
              = (1 + ((n - 1 : ℕ) : ℝ) * (L : ℝ)) * |s_hi - s'_hi| := by ring
            _ ≤ ((n : ℝ) * (L : ℝ)) * M_k :=
                mul_le_mul h1n1L_le hs_ih (abs_nonneg _) (by positivity))
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by linarith [hn2]
  have hnL_ge1 : 1 ≤ (n : ℝ) * (L : ℝ) := by
    calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ (n : ℝ) * (L : ℝ) := mul_le_mul hn1 hL1 zero_le_one (Nat.cast_nonneg n)
  have hhat_diff :
      |max ((s_hi - B.bids i) * cdfWinProb n F (B.bids i) s_hi)
          (min U_hi ((s_hi - B.bids i) * cdfWinProb n F s_hi s_hi)) -
        max ((s'_hi - B.bids i) * cdfWinProb n F (B.bids i) s'_hi)
          (min U'_hi ((s'_hi - B.bids i) * cdfWinProb n F s'_hi s'_hi))| ≤
        (n : ℝ) * (L : ℝ) * M_k := by
    refine (abs_max_sub_max_le _ _ _ _).trans (max_le hf_bot ?_)
    refine (abs_min_sub_min_le _ _ _ _).trans (max_le ?_ hf_top)
    exact hU_ih.trans (le_mul_of_one_le_left hMk_nn hnL_ge1)
  have htilde_diff :
      |(s_hi - B.bids i) * cdfWinProb n F res.1 s_hi -
        (s'_hi - B.bids i) * cdfWinProb n F res'.1 s'_hi| ≤
        ((n : ℝ) * (L : ℝ) + 2) * M_k := by
    set A := (s_hi - B.bids i) * cdfWinProb n F res.1 s_hi
    set B1 := max ((s_hi - B.bids i) * cdfWinProb n F (B.bids i) s_hi)
      (min U_hi ((s_hi - B.bids i) * cdfWinProb n F s_hi s_hi))
    set B2 := max ((s'_hi - B.bids i) * cdfWinProb n F (B.bids i) s'_hi)
      (min U'_hi ((s'_hi - B.bids i) * cdfWinProb n F s'_hi s'_hi))
    set C := (s'_hi - B.bids i) * cdfWinProb n F res'.1 s'_hi
    have htri := abs_sub_le A B1 C
    have htri2 := abs_sub_le B1 B2 C
    have hcomm : |B2 - C| = |C - B2| := abs_sub_comm B2 C
    linarith
  have hgap_pos : 0 < B.extBid i.succ - B.bids i := sub_pos.mpr hbi_lt_succ
  have hgap_ge_α : B.minGap ≤ B.extBid i.succ - B.bids i := by
    simpa [B.extBid_castSucc] using B.minGap_le i
  have hexp_b : (B.extBid i.succ - B.bids i) ^ (-((n - 1 : ℕ) : ℤ)) ≤
      B.minGap ^ (-((n - 1 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast,
      inv_le_inv₀ (pow_pos hgap_pos _) (pow_pos hα_pos _)]
    exact pow_le_pow_left₀ hα_pos.le hgap_ge_α _
  have hexp_ε : ε ^ (-((n - 1 : ℕ) : ℤ)) ≤ ε ^ (-(4 * n : ℤ)) :=
    zpow_le_zpow_right_of_le_one₀ hε0 hε1 (by omega)
  have h2n1L : ((n : ℝ) * (L : ℝ) + 2) + (n : ℝ) * (L : ℝ) ≤
      2 * ((n : ℝ) + 1) * (L : ℝ) := by
    have heq : 2 * ((n : ℝ) + 1) * (L : ℝ) = 2 * ((n : ℝ) * (L : ℝ)) + 2 * (L : ℝ) := by ring
    linarith [hL1, heq]
  have hs_step_bound :
      |res.1 - res'.1| ≤
        (n : ℝ) * (L : ℝ) * ε ^ (-(4 * n : ℤ)) * B.minGap ^ (-(2 * n : ℤ)) * M_k := by
    rcases hcase with ⟨rfl, rfl⟩ | hbhi_lt1
    · have hstr0 := stronglyIncreasingOn_cdfWinProb_left
        (b_lo := B.bids i) (b_hi := B.extBid i.succ) (x := 1) hn F hε0
        hbi_01.1 hbi_lt_succ ⟨hshi_lo, le_rfl⟩ hstrong
      set γ₀ := (1 / (n : ℝ)) * ε ^ (n - 1) * (B.extBid i.succ - B.bids i) ^ (n - 1)
      have hγ₀_pos : 0 < γ₀ := by positivity
      have hlow0 : γ₀ * |res.1 - res'.1| ≤
          |(1 - B.bids i) * cdfWinProb n F res.1 1 -
            (1 - B.bids i) * cdfWinProb n F res'.1 1| := by
        rcases le_total res.1 res'.1 with hle | hge
        · have h := hstr0 res.1 hs_mem res'.1 hs'_mem hle
          dsimp only at h
          have hnn : 0 ≤ (1 - B.bids i) * cdfWinProb n F res'.1 1 -
              (1 - B.bids i) * cdfWinProb n F res.1 1 := by
            linarith [mul_nonneg hγ₀_pos.le (sub_nonneg.mpr hle)]
          rw [abs_sub_comm res.1, abs_of_nonneg (sub_nonneg.mpr hle),
            abs_sub_comm ((1 - B.bids i) * _), abs_of_nonneg hnn]
          linarith
        · have h := hstr0 res'.1 hs'_mem res.1 hs_mem hge
          dsimp only at h
          have hnn : 0 ≤ (1 - B.bids i) * cdfWinProb n F res.1 1 -
              (1 - B.bids i) * cdfWinProb n F res'.1 1 := by
            linarith [mul_nonneg hγ₀_pos.le (sub_nonneg.mpr hge)]
          rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_of_nonneg hnn]
          linarith
      have hrec0 : 1 / γ₀ = (n : ℝ) * ε ^ (-((n - 1 : ℕ) : ℤ)) *
          (B.extBid i.succ - B.bids i) ^ (-((n - 1 : ℕ) : ℤ)) := by
        dsimp [γ₀]
        rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hε_ne : ε ^ (n - 1) ≠ 0 := pow_ne_zero _ hε0.ne'
        have hb_ne : (B.extBid i.succ - B.bids i) ^ (n - 1) ≠ 0 := pow_ne_zero _ hgap_pos.ne'
        field_simp
      have hdiv : |res.1 - res'.1| ≤ ((n : ℝ) * (L : ℝ) + 2) * M_k / γ₀ :=
        (le_div_iff₀ hγ₀_pos).mpr (by rw [mul_comm]; exact hlow0.trans htilde_diff)
      have hcoef_le : (n : ℝ) * (L : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) * (L : ℝ) := by
        linarith [h2n1L, mul_nonneg (Nat.cast_nonneg n) L.coe_nonneg]
      calc |res.1 - res'.1|
          ≤ ((n : ℝ) * (L : ℝ) + 2) * M_k / γ₀ := hdiv
        _ = (1 / γ₀) * (((n : ℝ) * (L : ℝ) + 2) * M_k) := by ring
        _ = (n : ℝ) * ε ^ (-((n - 1 : ℕ) : ℤ)) *
              (B.extBid i.succ - B.bids i) ^ (-((n - 1 : ℕ) : ℤ)) *
              (((n : ℝ) * (L : ℝ) + 2) * M_k) := by rw [hrec0]
        _ ≤ (n : ℝ) * ε ^ (-(4 * n : ℤ)) * B.minGap ^ (-((n - 1 : ℕ) : ℤ)) *
              (2 * ((n : ℝ) + 1) * (L : ℝ) * M_k) := by
            refine mul_le_mul ?_ (mul_le_mul_of_nonneg_right hcoef_le hMk_nn)
              (by positivity) (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_ε (Nat.cast_nonneg n))
              hexp_b (by positivity) (by positivity)
        _ = (n : ℝ) * (L : ℝ) * ε ^ (-(4 * n : ℤ)) *
              ((2 * ((n : ℝ) + 1)) * B.minGap ^ (-((n - 1 : ℕ) : ℤ))) * M_k := by ring
        _ ≤ (n : ℝ) * (L : ℝ) * ε ^ (-(4 * n : ℤ)) * B.minGap ^ (-(2 * n : ℤ)) * M_k :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2_pow_α (by positivity)) hMk_nn
    · have hp₁ :
          (s_hi, (s_hi - B.bids i) * cdfWinProb n F res.1 s_hi) ∈
            invertAlgoDomain n F (B.bids i) (B.extBid i.succ) :=
        ⟨⟨hshi_lo, hshi_hi⟩, htilde_01, res.1, hs_mem, rfl⟩
      have hp₂ :
          (s'_hi, (s'_hi - B.bids i) * cdfWinProb n F res'.1 s'_hi) ∈
            invertAlgoDomain n F (B.bids i) (B.extBid i.succ) :=
        ⟨⟨hs'hi_lo, hs'hi_hi⟩, htilde'_01, res'.1, hs'_mem, rfl⟩
      have hg₁ :
          invertAlgoFun n F (B.bids i) (B.extBid i.succ)
            (s_hi, (s_hi - B.bids i) * cdfWinProb n F res.1 s_hi) = res.1 :=
        invertAlgoFun_eq_of_eq (b_lo := B.bids i) (b_hi := B.extBid i.succ)
          hn F hε0 hbi_01.1 hbi_lt_succ hstrong hp₁ hs_mem rfl
      have hg₂ :
          invertAlgoFun n F (B.bids i) (B.extBid i.succ)
            (s'_hi, (s'_hi - B.bids i) * cdfWinProb n F res'.1 s'_hi) = res'.1 :=
        invertAlgoFun_eq_of_eq (b_lo := B.bids i) (b_hi := B.extBid i.succ)
          hn F hε0 hbi_01.1 hbi_lt_succ hstrong hp₂ hs'_mem rfl
      have hpt := abs_invertAlgoFun_sub_le (b_lo := B.bids i) (b_hi := B.extBid i.succ)
        hn F hF_lip hε0 hbi_01.1 hbi_lt_succ hbhi_lt1 hstrong hp₁ hp₂
      rw [hg₁, hg₂] at hpt
      dsimp only at hpt
      have hinner_sum :
          |(s_hi - B.bids i) * cdfWinProb n F res.1 s_hi -
              (s'_hi - B.bids i) * cdfWinProb n F res'.1 s'_hi| +
            (1 + ((n - 1 : ℕ) : ℝ) * (L : ℝ)) * |s_hi - s'_hi| ≤
            2 * ((n : ℝ) + 1) * (L : ℝ) * M_k := by
        have h1 : (1 + ((n - 1 : ℕ) : ℝ) * (L : ℝ)) * |s_hi - s'_hi| ≤
            (n : ℝ) * (L : ℝ) * M_k :=
          mul_le_mul h1n1L_le hs_ih (abs_nonneg _) (by positivity)
        calc |(s_hi - B.bids i) * cdfWinProb n F res.1 s_hi -
                (s'_hi - B.bids i) * cdfWinProb n F res'.1 s'_hi| +
              (1 + ((n - 1 : ℕ) : ℝ) * (L : ℝ)) * |s_hi - s'_hi|
            ≤ ((n : ℝ) * (L : ℝ) + 2) * M_k + (n : ℝ) * (L : ℝ) * M_k :=
              add_le_add htilde_diff h1
          _ = (((n : ℝ) * (L : ℝ) + 2) + (n : ℝ) * (L : ℝ)) * M_k := by ring
          _ ≤ 2 * ((n : ℝ) + 1) * (L : ℝ) * M_k :=
              mul_le_mul_of_nonneg_right h2n1L hMk_nn
      have hinner_nn :
          0 ≤ |(s_hi - B.bids i) * cdfWinProb n F res.1 s_hi -
                (s'_hi - B.bids i) * cdfWinProb n F res'.1 s'_hi| +
              (1 + ((n - 1 : ℕ) : ℝ) * (L : ℝ)) * |s_hi - s'_hi| :=
        add_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (abs_nonneg _))
      calc |res.1 - res'.1|
          ≤ (n : ℝ) * ε ^ (-(4 * n : ℤ)) * B.minGap ^ (-((n - 1 : ℕ) : ℤ)) *
              (2 * ((n : ℝ) + 1) * (L : ℝ) * M_k) := by
            refine hpt.trans (mul_le_mul ?_ hinner_sum hinner_nn (by positivity))
            exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_ε (Nat.cast_nonneg n))
              hexp_b (by positivity) (by positivity)
        _ = (n : ℝ) * (L : ℝ) * ε ^ (-(4 * n : ℤ)) *
              ((2 * ((n : ℝ) + 1)) * B.minGap ^ (-((n - 1 : ℕ) : ℤ))) * M_k := by ring
        _ ≤ (n : ℝ) * (L : ℝ) * ε ^ (-(4 * n : ℤ)) * B.minGap ^ (-(2 * n : ℤ)) * M_k :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2_pow_α (by positivity)) hMk_nn
  set S_step := (n : ℝ) * (L : ℝ) * ε ^ (-(4 * n : ℤ)) * B.minGap ^ (-(2 * n : ℤ)) * M_k
  have hS_nn : 0 ≤ S_step := by positivity
  have hMk_le_S : M_k ≤ S_step := by
    have h1 : 1 ≤ (n : ℝ) * (L : ℝ) * ε ^ (-(4 * n : ℤ)) * B.minGap ^ (-(2 * n : ℤ)) := by
      have he1 := one_le_zpow_of_nonpos₀ hε0 hε1 (by omega : -(4 * n : ℤ) ≤ 0)
      have ha1 := one_le_zpow_of_nonpos₀ hα_pos hα_le1 (by omega : -(2 * n : ℤ) ≤ 0)
      calc (1 : ℝ) ≤ (n : ℝ) * (L : ℝ) * 1 * 1 := by simpa only [mul_one] using hnL_ge1
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left he1 (by positivity)) ha1
            zero_le_one (by positivity)
    simpa [S_step] using mul_le_mul_of_nonneg_right h1 hMk_nn
  have hS_le_R : S_step ≤ R * M_k := by
    dsimp [S_step, R]
    have hcoef : (n : ℝ) * (L : ℝ) ≤ 6 * (n : ℝ) ^ 2 * (L : ℝ) ^ 3 := by
      have hn_le : (n : ℝ) ≤ 6 * (n : ℝ) ^ 2 := by
        calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
          _ ≤ (n : ℝ) * (6 * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith [hn1]) (Nat.cast_nonneg n)
          _ = 6 * (n : ℝ) ^ 2 := by ring
      have hL2 : 1 ≤ (L : ℝ) ^ 2 := one_le_pow₀ hL1
      have hL_le : (L : ℝ) ≤ (L : ℝ) ^ 3 := by
        calc (L : ℝ) = (L : ℝ) * 1 := (mul_one _).symm
          _ ≤ (L : ℝ) * (L : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hL2 L.coe_nonneg
          _ = (L : ℝ) ^ 3 := by ring
      exact mul_le_mul hn_le hL_le L.coe_nonneg (by positivity)
    calc (n : ℝ) * (L : ℝ) * ε ^ (-(4 * n : ℤ)) * B.minGap ^ (-(2 * n : ℤ)) * M_k
        = ((n : ℝ) * (L : ℝ)) *
            (ε ^ (-(4 * n : ℤ)) * B.minGap ^ (-(2 * n : ℤ)) * M_k) := by ring
      _ ≤ (6 * (n : ℝ) ^ 2 * (L : ℝ) ^ 3) *
            (ε ^ (-(4 * n : ℤ)) * B.minGap ^ (-(2 * n : ℤ)) * M_k) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = _ := by ring
  refine ⟨hs_step_bound.trans hS_le_R, ?_⟩
  rw [hU_eq, hU'_eq]
  have hres_01 : res.1 ∈ Icc (0 : ℝ) 1 := ⟨hbi_01.1.trans hs_mem.1, hs_mem.2.trans hshi_01.2⟩
  have hres'_01 : res'.1 ∈ Icc (0 : ℝ) 1 :=
    ⟨hbi_01.1.trans hs'_mem.1, hs'_mem.2.trans hs'hi_01.2⟩
  have hterm1 : |(res.1 - B.bids i) * cdfWinProb n F res.1 s_hi -
      (res'.1 - B.bids i) * cdfWinProb n F res'.1 s'_hi| ≤ (n : ℝ) * (L : ℝ) * S_step := by
    have hmax_le_S : max |res.1 - res'.1| |s_hi - s'_hi| ≤ S_step :=
      max_le hs_step_bound (hs_ih.trans hMk_le_S)
    have hdlip := lipschitzOnWith_iff_dist_le_mul.mp
      (lipschitzOnWith_cdfWinProb_sharp n (fun x hx ↦ F.mem_Icc hx) hF_lip)
      (res.1, s_hi) ⟨hres_01, hshi_01⟩ (res'.1, s'_hi) ⟨hres'_01, hs'hi_01⟩
    have hcast : ((n - 1 : ℝ≥0) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
      rcases n with _ | m; · omega
      · simp
    rw [Real.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, NNReal.coe_mul, hcast] at hdlip
    have hw_le1 : |cdfWinProb n F res.1 s_hi| ≤ 1 := by
      rw [abs_of_nonneg (cdfWinProb_nonneg n (F.mem_Icc hres_01).1 (F.mem_Icc hshi_01).1)]
      exact cdfWinProb_le_one n (F.mem_Icc hres_01).1 (F.mem_Icc hres_01).2
        (F.mem_Icc hshi_01).1 (F.mem_Icc hshi_01).2
    have hz_le1 : |res'.1 - B.bids i| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hs'_mem.1], by linarith [hres'_01.2, hbi_01.1]⟩
    calc |(res.1 - B.bids i) * cdfWinProb n F res.1 s_hi -
            (res'.1 - B.bids i) * cdfWinProb n F res'.1 s'_hi|
        = |(res.1 - res'.1) * cdfWinProb n F res.1 s_hi +
            (res'.1 - B.bids i) *
              (cdfWinProb n F res.1 s_hi - cdfWinProb n F res'.1 s'_hi)| := by ring_nf
      _ ≤ |res.1 - res'.1| * 1 +
            1 * (((n - 1 : ℕ) : ℝ) * (L : ℝ) * max |res.1 - res'.1| |s_hi - s'_hi|) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left hw_le1 (abs_nonneg _))
            (mul_le_mul hz_le1 hdlip (abs_nonneg _) zero_le_one)
      _ ≤ S_step * 1 + 1 * (((n - 1 : ℕ) : ℝ) * (L : ℝ) * S_step) :=
          add_le_add (mul_le_mul_of_nonneg_right hs_step_bound zero_le_one)
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hmax_le_S (by positivity)) zero_le_one)
      _ = (1 + ((n - 1 : ℕ) : ℝ) * (L : ℝ)) * S_step := by ring
      _ ≤ (n : ℝ) * (L : ℝ) * S_step := mul_le_mul_of_nonneg_right h1n1L_le hS_nn
  have hterm2 : |max 0 (U_hi - (s_hi - B.bids i) * cdfWinProb n F s_hi s_hi) -
      max 0 (U'_hi - (s'_hi - B.bids i) * cdfWinProb n F s'_hi s'_hi)| ≤
        (1 + (n : ℝ) * (L : ℝ)) * M_k := by
    have hmax_0 : ∀ x y : ℝ, |max (0 : ℝ) x - max 0 y| ≤ |x - y| := fun x y ↦ by
      simpa using abs_max_sub_max_le 0 0 x y
    refine (hmax_0 _ _).trans ?_
    calc |(U_hi - (s_hi - B.bids i) * cdfWinProb n F s_hi s_hi) -
            (U'_hi - (s'_hi - B.bids i) * cdfWinProb n F s'_hi s'_hi)|
        = |(U_hi - U'_hi) -
            ((s_hi - B.bids i) * cdfWinProb n F s_hi s_hi -
              (s'_hi - B.bids i) * cdfWinProb n F s'_hi s'_hi)| := by ring_nf
      _ ≤ |U_hi - U'_hi| +
            |(s_hi - B.bids i) * cdfWinProb n F s_hi s_hi -
              (s'_hi - B.bids i) * cdfWinProb n F s'_hi s'_hi| := abs_sub _ _
      _ ≤ M_k + (n : ℝ) * (L : ℝ) * M_k := add_le_add hU_ih hf_top
      _ = (1 + (n : ℝ) * (L : ℝ)) * M_k := by ring
  have hsum_U : (n : ℝ) * (L : ℝ) * S_step + (1 + (n : ℝ) * (L : ℝ)) * M_k ≤ R * M_k := by
    have htot_S : (n : ℝ) * (L : ℝ) * S_step + (1 + (n : ℝ) * (L : ℝ)) * M_k ≤
        (2 * (n : ℝ) * (L : ℝ) + 1) * S_step := by
      calc (n : ℝ) * (L : ℝ) * S_step + (1 + (n : ℝ) * (L : ℝ)) * M_k
          ≤ (n : ℝ) * (L : ℝ) * S_step + (1 + (n : ℝ) * (L : ℝ)) * S_step :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hMk_le_S (by positivity))
        _ = (2 * (n : ℝ) * (L : ℝ) + 1) * S_step := by ring
    have hcoef6 : (2 * (n : ℝ) * (L : ℝ) + 1) * ((n : ℝ) * (L : ℝ)) ≤
        6 * (n : ℝ) ^ 2 * (L : ℝ) ^ 3 := by
      have h1 : 2 * (n : ℝ) * (L : ℝ) + 1 ≤ 3 * ((n : ℝ) * (L : ℝ)) := by linarith
      have h2 : 3 * ((n : ℝ) * (L : ℝ)) * ((n : ℝ) * (L : ℝ)) =
          3 * (n : ℝ) ^ 2 * (L : ℝ) ^ 2 := by ring
      have h3 : 3 * (n : ℝ) ^ 2 * (L : ℝ) ^ 2 ≤ 6 * (n : ℝ) ^ 2 * (L : ℝ) ^ 3 := by
        have h36 : 3 * (n : ℝ) ^ 2 ≤ 6 * (n : ℝ) ^ 2 := by linarith [sq_nonneg (n : ℝ)]
        have hL23 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 3 := by
          rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) hL1
        exact mul_le_mul h36 hL23 (sq_nonneg _) (by positivity)
      exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (h2.trans_le h3)
    refine htot_S.trans ?_
    dsimp [S_step, R]
    calc (2 * (n : ℝ) * (L : ℝ) + 1) *
          ((n : ℝ) * (L : ℝ) * ε ^ (-(4 * n : ℤ)) * B.minGap ^ (-(2 * n : ℤ)) * M_k)
        = ((2 * (n : ℝ) * (L : ℝ) + 1) * ((n : ℝ) * (L : ℝ))) *
            (ε ^ (-(4 * n : ℤ)) * B.minGap ^ (-(2 * n : ℤ)) * M_k) := by ring
      _ ≤ (6 * (n : ℝ) ^ 2 * (L : ℝ) ^ 3) *
            (ε ^ (-(4 * n : ℤ)) * B.minGap ^ (-(2 * n : ℤ)) * M_k) :=
          mul_le_mul_of_nonneg_right hcoef6 (by positivity)
      _ = _ := by ring
  calc |(res.1 - B.bids i) * cdfWinProb n F res.1 s_hi +
          max 0 (U_hi - (s_hi - B.bids i) * cdfWinProb n F s_hi s_hi) -
          ((res'.1 - B.bids i) * cdfWinProb n F res'.1 s'_hi +
            max 0 (U'_hi - (s'_hi - B.bids i) * cdfWinProb n F s'_hi s'_hi))|
      = |((res.1 - B.bids i) * cdfWinProb n F res.1 s_hi -
            (res'.1 - B.bids i) * cdfWinProb n F res'.1 s'_hi) +
          (max 0 (U_hi - (s_hi - B.bids i) * cdfWinProb n F s_hi s_hi) -
            max 0 (U'_hi - (s'_hi - B.bids i) * cdfWinProb n F s'_hi s'_hi))| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    _ ≤ R * M_k := hsum_U

/-- **Lemma 4.5 (`lem:cdfpa-algo-lipschitz`, `arxiv-FPA.tex:900`)**: Let `δ > 0`, `n ≥ 2`, `F` an
`L`-Lipschitz and `ε`-strongly increasing (`0 < ε ≤ 1`) `ContinuousCDF`, `B : DiscreteBids m₁`
(`m = m₁ + 1`, `α = B.minGap`), and `T_in : ℕ` satisfying `n * L / 2 ^ T_in ≤ δ`. Then for all
`U, U' ∈ [0, 1]` with `|U - U'| ≤ δ`,
`|compStratJumps n F B T_in U 0 - compStratJumps n F B T_in U' 0| ≤
  (6 * n ^ 2 * L ^ 3 * ε ^ (-4 * n) * α ^ (-2 * n)) ^ (m₁ + 1) * δ`. -/
theorem cdfpa_algo_lipschitz {n m₁ : ℕ} (hn : 2 ≤ n) (F : ContinuousCDF) {L : ℝ≥0}
    (hF_lip : LipschitzOnWith L F (Icc (0 : ℝ) 1))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hstrong : IsStronglyIncreasingOn ε (Icc 0 1) F)
    (B : DiscreteBids m₁) {δ : ℝ} (hδ : 0 < δ) {T_in : ℕ}
    (hT_in : (n : ℝ) * (L : ℝ) / (2 : ℝ) ^ T_in ≤ δ)
    {U U' : ℝ} (hU : U ∈ Icc (0 : ℝ) 1) (hU' : U' ∈ Icc (0 : ℝ) 1)
    (hUU' : |U - U'| ≤ δ) :
    |compStratJumps n F B T_in U 0 - compStratJumps n F B T_in U' 0| ≤
      (6 * (n : ℝ) ^ 2 * (L : ℝ) ^ 3 * ε ^ (-(4 * n : ℤ)) *
        B.minGap ^ (-(2 * n : ℤ))) ^ (m₁ + 1) * δ := by
  have hL1 : 1 ≤ (L : ℝ) := one_le_of_lipschitz_continuousCDF F hF_lip
  have hα_pos : 0 < B.minGap := B.minGap_pos
  have hα_le1 : B.minGap ≤ 1 := B.minGap_le_one
  set R : ℝ := 6 * (n : ℝ) ^ 2 * (L : ℝ) ^ 3 * ε ^ (-(4 * n : ℤ)) * B.minGap ^ (-(2 * n : ℤ))
  have hR_ge1 : 1 ≤ R := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : 1 ≤ ε ^ (-(4 * n : ℤ)) := one_le_zpow_of_nonpos₀ hε0 hε1 (by omega)
    have h2 : 1 ≤ B.minGap ^ (-(2 * n : ℤ)) := one_le_zpow_of_nonpos₀ hα_pos hα_le1 (by omega)
    have hL3 : 1 ≤ (L : ℝ) ^ 3 := one_le_pow₀ hL1
    have hbase : 1 ≤ 6 * (n : ℝ) ^ 2 * (L : ℝ) ^ 3 := by
      have hn2_ge : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by linarith)
      calc (1 : ℝ) ≤ 6 * 1 * 1 := by norm_num
        _ ≤ 6 * (n : ℝ) ^ 2 * (L : ℝ) ^ 3 :=
            mul_le_mul (by linarith [hn2_ge]) hL3 zero_le_one (by positivity)
    dsimp [R]
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ (6 * (n : ℝ) ^ 2 * (L : ℝ) ^ 3) * ε ^ (-(4 * n : ℤ)) * B.minGap ^ (-(2 * n : ℤ)) :=
          mul_le_mul (mul_le_mul hbase h1 zero_le_one (by positivity))
            h2 zero_le_one (by positivity)
  rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁_pos
  · have h0_eq : ∀ V, compStratJumps n F B T_in V 0 =
        (compStratStep n F T_in (1, V) (B.bids 0)).1 := fun V ↦ by
      simp [compStratJumps, compStratState]
    rw [h0_eq U, h0_eq U', pow_one]
    have hext0_succ : B.extBid (0 : Fin 1).succ ≤ 1 := by
      rw [show (0 : Fin 1).succ = Fin.last 1 from rfl, B.extBid_last]
    obtain ⟨hs_mem, _, htilde_err, -⟩ :=
      compStratStep_eq4 F hF_lip B hδ hT_in 0 1 U hext0_succ le_rfl
    obtain ⟨hs'_mem, _, htilde'_err, -⟩ :=
      compStratStep_eq4 F hF_lip B hδ hT_in 0 1 U' hext0_succ le_rfl
    set s₀ := (compStratStep n F T_in (1, U) (B.bids 0)).1
    set s'₀ := (compStratStep n F T_in (1, U') (B.bids 0)).1
    have hstr := stronglyIncreasingOn_cdfWinProb_left
      (b_lo := B.bids 0) (b_hi := B.extBid (1 : Fin 2)) (x := 1) hn F hε0
      (by rw [B.bids_zero])
      (by rw [show (1 : Fin 2) =
        Fin.last 1 from rfl, B.extBid_last, B.bids_zero]; exact zero_lt_one)
      ⟨by rw [show (1 : Fin 2) = Fin.last 1 from rfl, B.extBid_last], le_rfl⟩ hstrong
    set γ := (1 / (n : ℝ)) * ε ^ (n - 1) * (B.extBid (1 : Fin 2) - B.bids 0) ^ (n - 1)
    have hgap_1 : B.extBid (1 : Fin 2) - B.bids 0 = 1 := by
      rw [show (1 : Fin 2) = Fin.last 1 from rfl, B.extBid_last, B.bids_zero, sub_zero]
    have hγ_eq : γ = (1 / (n : ℝ)) * ε ^ (n - 1) := by simp [γ, hgap_1]
    have hγ_pos : 0 < γ := by rw [hγ_eq]; positivity
    have hlow : γ * |s₀ - s'₀| ≤
        |(1 - B.bids 0) * cdfWinProb n F s₀ 1 - (1 - B.bids 0) * cdfWinProb n F s'₀ 1| := by
      rcases le_total s₀ s'₀ with hle | hge
      · have h := hstr s₀ hs_mem s'₀ hs'_mem hle
        have hnn : 0 ≤ (1 - B.bids 0) * cdfWinProb n F s'₀ 1 -
            (1 - B.bids 0) * cdfWinProb n F s₀ 1 := by
          linarith [mul_nonneg hγ_pos.le (sub_nonneg.mpr hle)]
        rw [abs_sub_comm s₀, abs_of_nonneg (sub_nonneg.mpr hle),
          abs_sub_comm ((1 - B.bids 0) * _), abs_of_nonneg hnn]
        linarith
      · have h := hstr s'₀ hs'_mem s₀ hs_mem hge
        have hnn : 0 ≤ (1 - B.bids 0) * cdfWinProb n F s₀ 1 -
            (1 - B.bids 0) * cdfWinProb n F s'₀ 1 := by
          linarith [mul_nonneg hγ_pos.le (sub_nonneg.mpr hge)]
        rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_of_nonneg hnn]
        linarith
    set a := (1 - B.bids 0) * cdfWinProb n F (B.bids 0) 1
    set b := (1 - B.bids 0) * cdfWinProb n F 1 1
    have hhat_diff : |max a (min U b) - max a (min U' b)| ≤ |U - U'| := by
      have h1 := abs_max_sub_max_le a a (min U b) (min U' b)
      have h2 := abs_min_sub_min_le U U' b b
      simp only [sub_self, abs_zero] at h1 h2
      exact (h1.trans (max_eq_right (abs_nonneg _)).le).trans
        (h2.trans (max_eq_left (abs_nonneg _)).le)
    have htilde_diff :
        |(1 - B.bids 0) * cdfWinProb n F s₀ 1 - (1 - B.bids 0) * cdfWinProb n F s'₀ 1| ≤ 3 * δ := by
      set A := (1 - B.bids 0) * cdfWinProb n F s₀ 1
      set B1 := max a (min U b)
      set B2 := max a (min U' b)
      set C := (1 - B.bids 0) * cdfWinProb n F s'₀ 1
      have htri := abs_sub_le A B1 C
      have htri2 := abs_sub_le B1 B2 C
      have hcomm : |B2 - C| = |C - B2| := abs_sub_comm B2 C
      linarith [hhat_diff.trans hUU']
    have hs_le : |s₀ - s'₀| ≤ 3 * (n : ℝ) * ε ^ (-((n - 1 : ℕ) : ℤ)) * δ := by
      have hcomb := hlow.trans htilde_diff
      have hrec : 1 / γ = (n : ℝ) * ε ^ (-((n - 1 : ℕ) : ℤ)) := by
        rw [hγ_eq, zpow_neg, zpow_natCast]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hε_ne : ε ^ (n - 1) ≠ 0 := pow_ne_zero _ hε0.ne'
        field_simp
      have hdiv : |s₀ - s'₀| ≤ 3 * δ / γ :=
        (le_div_iff₀ hγ_pos).mpr (by rw [mul_comm]; exact hcomb)
      calc |s₀ - s'₀| ≤ 3 * δ / γ := hdiv
        _ = (1 / γ) * (3 * δ) := by ring
        _ = 3 * (n : ℝ) * ε ^ (-((n - 1 : ℕ) : ℤ)) * δ := by rw [hrec]; ring
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h3n_le : 3 * (n : ℝ) ≤ 6 * (n : ℝ) ^ 2 * (L : ℝ) ^ 3 := by
      have hn_le : 3 * (n : ℝ) ≤ 6 * (n : ℝ) ^ 2 := by
        calc 3 * (n : ℝ) = (n : ℝ) * 3 := mul_comm _ _
          _ ≤ (n : ℝ) * (6 * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith [hn2]) (Nat.cast_nonneg n)
          _ = 6 * (n : ℝ) ^ 2 := by ring
      have hL3 : 1 ≤ (L : ℝ) ^ 3 := one_le_pow₀ hL1
      exact (mul_one (3 * (n : ℝ))).symm.trans_le
        (mul_le_mul hn_le hL3 zero_le_one (by positivity))
    have hexp_ε : ε ^ (-((n - 1 : ℕ) : ℤ)) ≤ ε ^ (-(4 * n : ℤ)) :=
      zpow_le_zpow_right_of_le_one₀ hε0 hε1 (by omega)
    have hexp_α : 1 ≤ B.minGap ^ (-(2 * n : ℤ)) :=
      one_le_zpow_of_nonpos₀ hα_pos hα_le1 (by omega)
    refine hs_le.trans ?_
    dsimp [R]
    calc 3 * (n : ℝ) * ε ^ (-((n - 1 : ℕ) : ℤ)) * δ
        ≤ (6 * (n : ℝ) ^ 2 * (L : ℝ) ^ 3) * ε ^ (-(4 * n : ℤ)) * 1 * δ := by
          refine mul_le_mul_of_nonneg_right ?_ hδ.le
          rw [mul_one]
          exact mul_le_mul h3n_le hexp_ε (by positivity) (by positivity)
      _ ≤ 6 * (n : ℝ) ^ 2 * (L : ℝ) ^ 3 * ε ^ (-(4 * n : ℤ)) *
            B.minGap ^ (-(2 * n : ℤ)) * δ := by
          refine mul_le_mul_of_nonneg_right ?_ hδ.le
          exact mul_le_mul_of_nonneg_left hexp_α (by positivity)
  · have hind : ∀ k : ℕ, k ≤ m₁ + 1 →
        |(compStratState n F B T_in U k).1 - (compStratState n F B T_in U' k).1| ≤ R ^ k * δ ∧
          |(compStratState n F B T_in U k).2 - (compStratState n F B T_in U' k).2| ≤ R ^ k * δ := by
      intro k
      induction k with
      | zero =>
        intro _
        simp [compStratState, hδ.le, hUU']
      | succ k ih =>
        intro hk
        have hk_le : k ≤ m₁ := by omega
        obtain ⟨hs_ih, hU_ih⟩ := ih (by omega)
        simp only [compStratState, hk_le, ↓reduceDIte]
        let i : Fin (m₁ + 1) := ⟨m₁ - k, by omega⟩
        have hidx_succ : m₁ + 1 - i.succ.val = k := by dsimp [i]; omega
        have hinv_U := (compStrat_invariants n F B T_in hU).1 i.succ
        have hinv_U' := (compStrat_invariants n F B T_in hU').1 i.succ
        rw [compStratJumps_apply, compStratUtils_apply, hidx_succ] at hinv_U hinv_U'
        have hMk_nn : 0 ≤ R ^ k * δ := mul_nonneg (pow_nonneg (by linarith [hR_ge1]) k) hδ.le
        have hδ_le_Mk : δ ≤ R ^ k * δ :=
          (one_mul δ).symm.trans_le (mul_le_mul_of_nonneg_right (one_le_pow₀ hR_ge1) hδ.le)
        obtain ⟨hs_mem, htilde_01, htilde_err, hU_eq⟩ :=
          compStratStep_eq4 F hF_lip B hδ hT_in i
            (compStratState n F B T_in U k).1 (compStratState n F B T_in U k).2
            hinv_U.1 hinv_U.2.1
        obtain ⟨hs'_mem, htilde'_01, htilde'_err, hU'_eq⟩ :=
          compStratStep_eq4 F hF_lip B hδ hT_in i
            (compStratState n F B T_in U' k).1 (compStratState n F B T_in U' k).2
            hinv_U'.1 hinv_U'.2.1
        have hcase :
            ((compStratState n F B T_in U k).1 = 1 ∧ (compStratState n F B T_in U' k).1 = 1) ∨
              B.extBid i.succ < 1 := by
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · exact Or.inl ⟨rfl, rfl⟩
          · refine Or.inr ?_
            rw [← B.extBid_last]
            exact B.extBid_strictMono (Fin.lt_def.mpr (by dsimp [i]; omega))
        have hstep_res := compStrat_step_lip_core hn F hF_lip hε0 hε1 hstrong B hm₁_pos i
          (compStratState n F B T_in U k).1 (compStratState n F B T_in U k).2
          (compStratState n F B T_in U' k).1 (compStratState n F B T_in U' k).2
          (R ^ k * δ)
          (compStratStep n F T_in (compStratState n F B T_in U k) (B.bids i))
          (compStratStep n F T_in (compStratState n F B T_in U' k) (B.bids i))
          hMk_nn hδ_le_Mk hs_ih hU_ih hinv_U.1 hinv_U.2.1 hinv_U'.1 hinv_U'.2.1
          hs_mem hs'_mem htilde_01 htilde'_01 htilde_err htilde'_err hU_eq hU'_eq hcase
        change _ ≤ R * (R ^ k * δ) ∧ _ ≤ R * (R ^ k * δ) at hstep_res
        have hR_pow : R * (R ^ k * δ) = R ^ (k + 1) * δ := by rw [pow_succ']; ring
        rwa [hR_pow] at hstep_res
    simpa [compStratJumps, R] using (hind (m₁ + 1) le_rfl).1

end Papers.arxiv_2603_24317
