module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Scholten,
   "Long Time Behaviour of the Two-Component Becker--Döring System",
   arXiv:2609.29891 (v2), https://arxiv.org/abs/2609.29891v2.
   Original paper copyright (c) 2026 Jens Scholten, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/


public import Papers.arxiv_2609_29891.CutoffIndices

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Concavity and Left-Maximum Properties of the Cut-off Profile $\hat{c}$

This module proves level log-concavity, threshold monotonicity, domination by $\bar{c}$,
right-maximum preservation, lower exponential bounds, and the left-maximum recursion for the
supercritical cut-off profile $\hat{c}_{r,s}$ from Section 2.4.1--2.4.2 (`Supercriticality.tex`)
of Jens Scholten, *Long Time Behaviour of the Two-Component Becker--Döring System*,
`arXiv:2609.29891v2`.

## Main declarations

* `chat_pos`, `chat_level_i`, `chat_level_ii_bdry`,
  `chat_level_ii_int`, `chat_level_ii_ge_exp`,
  `chat_level_iii`: positivity and case-by-case level evaluation lemmas for `chat`.
* `constructionIsConcave`: positivity, level log-concavity, $r_*(n+1) \le r_*(n) + 1$,
  $\hat{c} \le \bar{c}$, right-maximum preservation, and plateau lower bound for $\hat{c}$.
* `constructionLeftMaximum`: left-maximum bound
  $r_m(n + 1, \hat{c}) \le \max(r_*(n + 1), r_m(n, \hat{c}))$ for $n \ge M$.

## Source correspondence

* Concavity and structural properties of $\hat{c}$ (`constructionIsConcave`):
  `lemmas/constructionIsConcave.tex`, `proofs/constructionIsConcave.tex`,
  `pictures/constructionFull.tex`.
* Left-maximum recursion (`constructionLeftMaximum`):
  `lemmas/constructionLeftMaximum.tex`, `proofs/constructionLeftMaximum.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_29891

private lemma pos_on_level {d : ℕ × ℕ → ℝ} {m : ℕ} (hd : ∀ p ∈ Omega, 0 < d p) (hm : 1 ≤ m)
    {r : ℕ} (hr : r ≤ m) : 0 < d (r, m - r) :=
  hd (r, m - r) (mem_Omega_iff.mpr (by omega))

/-! ### Concavity and Structural Estimates for $\hat{c}$ -/

private lemma equil_pos {Q : ℕ × ℕ → ℝ} {z w : ℝ} (hQ : ∀ p ∈ Omega, 0 < Q p)
    (hz : 0 < z) (hw : 0 < w) {p : ℕ × ℕ} (hp : p ∈ Omega) : 0 < equil Q z w p := by
  rw [equil_apply]; exact mul_pos (mul_pos (pow_pos hz _) (pow_pos hw _)) (hQ p hp)

/-- Positivity of $\hat{c}_{r,s}$ on $\Omega$ whenever $Q > 0$ on $\Omega$ and $z, w > 0$. -/
theorem chat_pos {Q : ℕ × ℕ → ℝ} {z w : ℝ} (δ₁ : ℝ) (M : ℕ)
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hz : 0 < z) (hw : 0 < w) {p : ℕ × ℕ} (hp : p ∈ Omega) :
    0 < chat Q z w δ₁ M p := by
  have hp_sum : 1 ≤ p.1 + p.2 := mem_Omega_iff.mp hp
  rw [chat_def]
  split_ifs with hM h1 h2 h3
  · exact equil_pos hQ hz hw hp
  · exact equil_pos hQ hz hw hp
  · exact Real.exp_pos _
  · exact (Real.exp_pos _).trans_le (le_max_right _ _)
  · have hp1 : 0 < p.1 := lt_of_le_of_lt (Nat.zero_le _) (not_le.mp h2)
    have hp' : (p.1 - 1, p.2 + 1) ∈ Omega := mem_Omega_iff.mpr (by omega)
    have ih := chat_pos δ₁ M hQ hz hw hp'
    have hc1 := equil_pos hQ hz hw hp
    have hc2 := equil_pos hQ hz hw hp'
    exact mul_pos ih (lt_min (div_pos hc1 hc2) zero_lt_one)
termination_by (p.1 + p.2, p.1)
  decreasing_by
  have : 0 < p.1 := lt_of_le_of_lt (Nat.zero_le _) (not_le.mp h2)
  rw [show p.1 - 1 + (p.2 + 1) = p.1 + p.2 by omega]
  exact Prod.Lex.right _ (by omega)

/-- Case `construction.i` unfolding of `chat` on level $n + 1$ for $r < r_*(n + 1)$. -/
lemma chat_level_i {Q : ℕ × ℕ → ℝ} {z w δ₁ : ℝ} {M n r : ℕ}
    (hn : M ≤ n) (hr : r ≤ n + 1) (h1 : r < rStarLower (equil Q z w) δ₁ (n + 1)) :
    chat Q z w δ₁ M (r, n + 1 - r) = equil Q z w (r, n + 1 - r) := by
  rw [chat_def]
  have hnM : ¬ r + (n + 1 - r) ≤ M := by omega
  simp only [hnM, ↓reduceIte, show r + (n + 1 - r) - 1 + 1 = n + 1 by omega, h1]

/-- Case `construction.ii` boundary unfolding of `chat` on level $n + 1$ when $r = 0$ or
$r = n + 1$. -/
lemma chat_level_ii_bdry {Q : ℕ × ℕ → ℝ} {z w δ₁ : ℝ} {M n r : ℕ}
    (hn : M ≤ n) (hr : r ≤ n + 1) (hlo : rStarLower (equil Q z w) δ₁ (n + 1) ≤ r)
    (hhi : r ≤ max (rMaxRight (equil Q z w) n) (rStarLower (equil Q z w) δ₁ (n + 1)))
    (hbd : r = 0 ∨ n + 1 - r = 0) :
    chat Q z w δ₁ M (r, n + 1 - r) = Real.exp (-δ₁ * ((n + 1 : ℕ) : ℝ)) := by
  rw [chat_def]
  have hnM : ¬ r + (n + 1 - r) ≤ M := by omega
  have hn1 : ¬ r < rStarLower (equil Q z w) δ₁ (n + 1) := not_lt.mpr hlo
  have hsum : r + (n + 1 - r) - 1 = n := by omega
  simp only [hnM, ↓reduceIte, hsum, hn1, hhi, hbd]

/-- Case `construction.ii` interior unfolding of `chat` on level $n + 1$ for $1 \le r \le n$. -/
lemma chat_level_ii_int {Q : ℕ × ℕ → ℝ} {z w δ₁ : ℝ} {M n r : ℕ}
    (hn : M ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (hlo : rStarLower (equil Q z w) δ₁ (n + 1) ≤ r)
    (hhi : r ≤ max (rMaxRight (equil Q z w) n) (rStarLower (equil Q z w) δ₁ (n + 1))) :
    chat Q z w δ₁ M (r, n + 1 - r) =
      max (chat Q z w δ₁ M (r - 1, n + 2 - r) *
          (chat Q z w δ₁ M (r, n - r) / chat Q z w δ₁ M (r - 1, n + 1 - r)))
        (Real.exp (-δ₁ * ((n + 1 : ℕ) : ℝ))) := by
  rw [chat_def]
  have hnM : ¬ r + (n + 1 - r) ≤ M := by omega
  have hn1 : ¬ r < rStarLower (equil Q z w) δ₁ (n + 1) := not_lt.mpr hlo
  have hnbd : ¬ (r = 0 ∨ n + 1 - r = 0) := by omega
  have hsum : r + (n + 1 - r) - 1 = n := by omega
  simp only [hnM, ↓reduceIte, hsum, hn1, hhi, hnbd,
    show n + 1 - r + 1 = n + 2 - r by omega, show n + 1 - r - 1 = n - r by omega]

/-- Lower bound $\hat{c}_{r,n+1-r} \ge e^{-\delta_1(n+1)}$ in case `construction.ii`. -/
lemma chat_level_ii_ge_exp {Q : ℕ × ℕ → ℝ} {z w δ₁ : ℝ} {M n r : ℕ}
    (hn : M ≤ n) (hr : r ≤ n + 1) (hlo : rStarLower (equil Q z w) δ₁ (n + 1) ≤ r)
    (hhi : r ≤ max (rMaxRight (equil Q z w) n) (rStarLower (equil Q z w) δ₁ (n + 1))) :
    Real.exp (-δ₁ * ((n + 1 : ℕ) : ℝ)) ≤ chat Q z w δ₁ M (r, n + 1 - r) := by
  by_cases hbd : r = 0 ∨ n + 1 - r = 0
  · rw [chat_level_ii_bdry hn hr hlo hhi hbd]
  · rw [chat_level_ii_int hn (by omega) (by omega) hlo hhi]
    exact le_max_right _ _

/-- Case `construction.iii` unfolding of `chat` on level $n + 1$ for
$r > \max(r^m(n), r_*(n + 1))$. -/
lemma chat_level_iii {Q : ℕ × ℕ → ℝ} {z w δ₁ : ℝ} {M n r : ℕ}
    (hn : M ≤ n) (hr : r ≤ n + 1)
    (hgt : max (rMaxRight (equil Q z w) n) (rStarLower (equil Q z w) δ₁ (n + 1)) < r) :
    chat Q z w δ₁ M (r, n + 1 - r) =
      chat Q z w δ₁ M (r - 1, n + 2 - r) *
        min (equil Q z w (r, n + 1 - r) / equil Q z w (r - 1, n + 2 - r)) 1 := by
  rw [chat_def]
  have hnM : ¬ r + (n + 1 - r) ≤ M := by omega
  have hn1 : ¬ r < rStarLower (equil Q z w) δ₁ (n + 1) := by omega
  have hn2 : ¬ r ≤ max (rMaxRight (equil Q z w) n) (rStarLower (equil Q z w) δ₁ (n + 1)) :=
    not_le.mpr hgt
  have hsum : r + (n + 1 - r) - 1 = n := by omega
  simp only [hnM, ↓reduceIte, hsum, hn1, hn2, show n + 1 - r + 1 = n + 2 - r by omega]

private lemma rStarLower_succ_le_aux {Q : ℕ × ℕ → ℝ} {z w δ₁ : ℝ} {M n : ℕ}
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hz : 0 < z) (hw : 0 < w) (hM : 1 ≤ M)
    (hConc : ∀ m ≥ M, IsLogConcaveLevel Q m)
    (hSuper : ∀ m ≥ M, HasSuperThreshold (equil Q z w) δ₁ m)
    (hGrowth : ∀ m > M, 0 < rStarLower (equil Q z w) δ₁ m →
      Real.exp (-δ₁) ≤
        equil Q z w (rStarLower (equil Q z w) δ₁ m, m - rStarLower (equil Q z w) δ₁ m) /
          equil Q z w (rStarLower (equil Q z w) δ₁ m - 1, m - rStarLower (equil Q z w) δ₁ m))
    (hn : M ≤ n) :
    rStarLower (equil Q z w) δ₁ (n + 1) ≤ rStarLower (equil Q z w) δ₁ n + 1 := by
  let cbar := equil Q z w
  have hcbar_pos : ∀ p ∈ Omega, 0 < cbar p := fun _ hp ↦ equil_pos hQ hz hw hp
  let rStar := rStarLower cbar δ₁ (n + 1)
  let k := rStarLower cbar δ₁ n
  by_contra hgt
  push Not at hgt
  have hrStar_le : rStar ≤ n + 1 := rStarLower_le cbar δ₁ (n + 1)
  have hk_lt : k + 1 < rStar := hgt
  have hlt_exp : cbar (k + 1, n - k) < Real.exp (-δ₁ * ((n + 1 : ℕ) : ℝ)) := by
    simpa [show n + 1 - (k + 1) = n - k by omega] using lt_exp_of_lt_rStarLower hk_lt
  have hConc_cb : IsLogConcaveLevel cbar n := (isLogConcaveLevel_equil_iff hz hw).mpr (hConc n hn)
  have h2 := (isLogConcaveLevel_def.mp hConc_cb).2 k (rStar - 1) (by omega) (by omega)
  rw [show rStar - 1 + 1 = rStar by omega, show n - (rStar - 1) = n + 1 - rStar by omega] at h2
  have hgr := hGrowth (n + 1) (by omega) (by omega)
  have p_prev : 0 < cbar (rStar - 1, n + 1 - rStar) :=
    hcbar_pos _ (mem_Omega_iff.mpr (by omega))
  have p_k : 0 < cbar (k, n - k) := pos_on_level hcbar_pos (by omega) (r := k) (by omega)
  have hgr_mul : Real.exp (-δ₁) * cbar (rStar - 1, n + 1 - rStar) ≤ cbar (rStar, n + 1 - rStar) :=
    (le_div_iff₀ p_prev).mp hgr
  have hchain : Real.exp (-δ₁) * cbar (rStar - 1, n + 1 - rStar) * cbar (k, n - k) <
      cbar (rStar - 1, n + 1 - rStar) * Real.exp (-δ₁ * ((n + 1 : ℕ) : ℝ)) := by
    calc Real.exp (-δ₁) * cbar (rStar - 1, n + 1 - rStar) * cbar (k, n - k)
        ≤ cbar (rStar, n + 1 - rStar) * cbar (k, n - k) :=
          mul_le_mul_of_nonneg_right hgr_mul p_k.le
      _ ≤ cbar (rStar - 1, n + 1 - rStar) * cbar (k + 1, n - k) := h2
      _ < cbar (rStar - 1, n + 1 - rStar) * Real.exp (-δ₁ * ((n + 1 : ℕ) : ℝ)) :=
          mul_lt_mul_of_pos_left hlt_exp p_prev
  have hexp_split : Real.exp (-δ₁ * ((n + 1 : ℕ) : ℝ)) =
      Real.exp (-δ₁) * Real.exp (-δ₁ * (n : ℝ)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [hexp_split] at hchain
  have hk_ge := (rStarLower_spec (hSuper n hn)).2.1
  have hpos_fac : 0 < Real.exp (-δ₁) * cbar (rStar - 1, n + 1 - rStar) :=
    mul_pos (Real.exp_pos _) p_prev
  nlinarith

private def chatLevelProps (Q : ℕ × ℕ → ℝ) (z w δ₁ : ℝ) (M n : ℕ) : Prop :=
  let cbar := equil Q z w
  let ĉ := chat Q z w δ₁ M
  (∀ r : ℕ, r < rMaxRight cbar n → ĉ (r, n - r) ≤ ĉ (r + 1, n - (r + 1))) ∧
  (∀ r : ℕ, rMaxRight cbar n ≤ r → r < n → ĉ (r + 1, n - (r + 1)) < ĉ (r, n - r)) ∧
  rMaxRight cbar n = rMaxRight ĉ n ∧
  (∀ r : ℕ, rStarLower cbar δ₁ n ≤ r → r ≤ rMaxRight cbar n →
    Real.exp (-δ₁ * (n : ℝ)) ≤ ĉ (r, n - r)) ∧
  (∀ r : ℕ, r < n →
    ĉ (r + 1, n - (r + 1)) / ĉ (r, n - r) ≤ cbar (r + 1, n - (r + 1)) / cbar (r, n - r)) ∧
  (∀ r ≤ n, ĉ (r, n - r) ≤ cbar (r, n - r))

private lemma rMaxRight_eq_of_unimodal_profile {cbar d : ℕ × ℕ → ℝ} {m : ℕ}
    (hUp : ∀ r : ℕ, r < rMaxRight cbar m → d (r, m - r) ≤ d (r + 1, m - (r + 1)))
    (hDown : ∀ r : ℕ, rMaxRight cbar m ≤ r → r < m → d (r + 1, m - (r + 1)) < d (r, m - r)) :
    rMaxRight cbar m = rMaxRight d m := by
  let rm := rMaxRight cbar m
  have hrm_le : rm ≤ m := rMaxRight_le cbar m
  have hle_left : ∀ k ≤ rm, d (k, m - k) ≤ d (rm, m - rm) := by
    intro k hk
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hk
    have hstep : ∀ u : ℕ, k + u ≤ rm → d (k, m - k) ≤ d (k + u, m - (k + u)) := by
      intro u hu
      induction u with
      | zero => simp
      | succ u ih => exact (ih (by omega)).trans (hUp (k + u) (by omega))
    simpa [← ht] using hstep t (by omega)
  have hlt_right : ∀ k : ℕ, rm < k → k ≤ m → d (k, m - k) < d (rm, m - rm) := by
    intro k hgt hkm
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hgt
    have hstep : ∀ u : ℕ, rm + u + 1 ≤ m → d (rm + u + 1, m - (rm + u + 1)) < d (rm, m - rm) := by
      intro u hu
      induction u with
      | zero => simpa using hDown rm le_rfl (by omega)
      | succ u ih =>
        have h1 : d (rm + (u + 1) + 1, m - (rm + (u + 1) + 1)) <
            d (rm + u + 1, m - (rm + u + 1)) := by
          simpa [show rm + u + 1 + 1 = rm + (u + 1) + 1 by omega] using
            hDown (rm + u + 1) (by omega) (by omega)
        exact h1.trans (ih (by omega))
    simpa [← ht] using hstep t (by omega)
  have hmax : ∀ k ≤ m, d (k, m - k) ≤ d (rm, m - rm) := fun k hk ↦
    if hle : k ≤ rm then hle_left k hle else (hlt_right k (by omega) hk).le
  have hge : rm ≤ rMaxRight d m := (rMaxRight_spec d m).2.2 rm hrm_le hmax
  by_contra hne
  have hgt : rm < rMaxRight d m := lt_of_le_of_ne hge hne
  linarith [hlt_right (rMaxRight d m) hgt (rMaxRight_le d m), le_at_rMaxRight d hrm_le]

private lemma chatLevelProps_of_ge {Q : ℕ × ℕ → ℝ} {z w δ₁ : ℝ} {M n : ℕ}
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hz : 0 < z) (hw : 0 < w) (hM : 1 ≤ M)
    (hConc : ∀ m ≥ M, IsLogConcaveLevel Q m)
    (hSuper : ∀ m ≥ M, HasSuperThreshold (equil Q z w) δ₁ m)
    (hn : M ≤ n) : chatLevelProps Q z w δ₁ M n := by
  have hcbar_pos : ∀ p ∈ Omega, 0 < equil Q z w p := fun _ hp ↦ equil_pos hQ hz hw hp
  have hchat_pos : ∀ p ∈ Omega, 0 < chat Q z w δ₁ M p := fun _ hp ↦ chat_pos δ₁ M hQ hz hw hp
  induction n, hn using Nat.le_induction with
  | base =>
    have heq : ∀ r ≤ M, chat Q z w δ₁ M (r, M - r) = equil Q z w (r, M - r) := fun r hr ↦
      chat_of_le Q z w δ₁ (p := (r, M - r)) (by omega)
    have huni := ((isLogConcaveLevel_equil_iff hz hw).mpr (hConc M le_rfl)).unimodal_self
      hcbar_pos hM
    have hUp : ∀ r < rMaxRight (equil Q z w) M,
        chat Q z w δ₁ M (r, M - r) ≤ chat Q z w δ₁ M (r + 1, M - (r + 1)) := fun r hr ↦ by
      have hrM : r + 1 ≤ M := hr.trans_le (rMaxRight_le (equil Q z w) M)
      rw [heq r (by omega), heq (r + 1) hrM]
      exact huni.1 r (r + 1) (by omega) hr
    have hDown : ∀ r, rMaxRight (equil Q z w) M ≤ r → r < M →
        chat Q z w δ₁ M (r + 1, M - (r + 1)) < chat Q z w δ₁ M (r, M - r) :=
      fun r hge hrM ↦ by
        rw [heq (r + 1) (by omega), heq r hrM.le]
        exact huni.2.1 r (r + 1) hge (Nat.lt_succ_self r) (by omega)
    refine ⟨hUp, hDown, rMaxRight_eq_of_unimodal_profile hUp hDown,
      fun r hlo hhi ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ (heq r hr).le⟩
    · rw [heq r (hhi.trans (rMaxRight_le (equil Q z w) M))]
      exact (rStarLower_spec (hSuper M le_rfl)).2.1.trans (huni.1 _ r hlo hhi)
    · rw [heq (r + 1) (by omega), heq r hr.le]
  | succ n hn ih =>
    obtain ⟨ihUp, ihDown, ihRm, ihExp, ihFlat, ihLe⟩ := ih
    have hn1 : 1 ≤ n := hM.trans hn
    have hConc_n : IsLogConcaveLevel (equil Q z w) n :=
      (isLogConcaveLevel_equil_iff hz hw).mpr (hConc n hn)
    have huni_s := hConc_n.unimodal_succ hcbar_pos hn1
    obtain ⟨hstep_lo, hstep_hi⟩ := hConc_n.rMaxRight_step hcbar_pos hn1
    have hrStar'_le_rm' : rStarLower (equil Q z w) δ₁ (n + 1) ≤ rMaxRight (equil Q z w) (n + 1) :=
      rStarLower_le_rMaxRight (hSuper (n + 1) (by omega))
    have hmax_le_rm' :
        max (rMaxRight (equil Q z w) n) (rStarLower (equil Q z w) δ₁ (n + 1)) ≤
          rMaxRight (equil Q z w) (n + 1) := max_le hstep_lo hrStar'_le_rm'
    have hUp : ∀ r < rMaxRight (equil Q z w) (n + 1),
        chat Q z w δ₁ M (r, n + 1 - r) ≤ chat Q z w δ₁ M (r + 1, n + 1 - (r + 1)) := by
      intro r hr
      have hr_le : r + 1 ≤ n + 1 := hr.trans_le (rMaxRight_le (equil Q z w) (n + 1))
      by_cases hc1 : r + 1 < rStarLower (equil Q z w) δ₁ (n + 1)
      · rw [chat_level_i hn (by omega) (by omega), chat_level_i hn hr_le hc1]
        exact huni_s.1 r (r + 1) (by omega) hr
      · by_cases hc2 : r + 1 ≤
            max (rMaxRight (equil Q z w) n) (rStarLower (equil Q z w) δ₁ (n + 1))
        · by_cases hsub : r + 1 ≤ rMaxRight (equil Q z w) n
          · have hrn : r + 1 ≤ n := hsub.trans (rMaxRight_le (equil Q z w) n)
            have hint := chat_level_ii_int (Q := Q) (z := z) (w := w) (δ₁ := δ₁) (M := M) hn
              (r := r + 1) (by omega) hrn (by omega) hc2
            have p_prev : 0 < chat Q z w δ₁ M (r, n - r) :=
              pos_on_level hchat_pos hn1 (r := r) (by omega)
            have p_cur : 0 < chat Q z w δ₁ M (r, n + 1 - r) :=
              pos_on_level hchat_pos (by omega) (r := r) (by omega)
            have hge1 : 1 ≤ chat Q z w δ₁ M (r + 1, n - (r + 1)) / chat Q z w δ₁ M (r, n - r) :=
              (one_le_div p_prev).mpr (ihUp r (by omega))
            have hprod : chat Q z w δ₁ M (r, n + 1 - r) ≤
                chat Q z w δ₁ M (r, n + 1 - r) *
                  (chat Q z w δ₁ M (r + 1, n - (r + 1)) / chat Q z w δ₁ M (r, n - r)) :=
              le_mul_of_one_le_right p_cur.le hge1
            have he1 : r + 1 - 1 = r := by omega
            have he2 : n + 2 - (r + 1) = n + 1 - r := by omega
            have he3 : n + 1 - (r + 1) = n - r := by omega
            simp only [he1, he2, he3] at hint
            have hmaxl : chat Q z w δ₁ M (r, n + 1 - r) *
                (chat Q z w δ₁ M (r + 1, n - (r + 1)) / chat Q z w δ₁ M (r, n - r)) ≤
                chat Q z w δ₁ M (r + 1, n - r) := by
              rw [hint]; exact le_max_left _ _
            simpa [he3] using hprod.trans hmaxl
          · have hr_lt : r < rStarLower (equil Q z w) δ₁ (n + 1) := by omega
            have h_i := chat_level_i (Q := Q) (z := z) (w := w) (δ₁ := δ₁) (M := M) hn (r := r)
              (by omega) hr_lt
            have hlt_e := lt_exp_of_lt_rStarLower hr_lt
            have hge_e := chat_level_ii_ge_exp (Q := Q) (z := z) (w := w) (δ₁ := δ₁) (M := M) hn
              hr_le (by omega) hc2
            linarith
        · have h_iii := chat_level_iii (Q := Q) (z := z) (w := w) (δ₁ := δ₁) (M := M) hn hr_le
            (not_le.mp hc2)
          have hcb_up : equil Q z w (r, n + 1 - r) ≤ equil Q z w (r + 1, n + 1 - (r + 1)) :=
            huni_s.1 r (r + 1) (by omega) hr
          have p_cb : 0 < equil Q z w (r, n + 1 - r) :=
            pos_on_level hcbar_pos (by omega) (r := r) (by omega)
          have hmin : min (equil Q z w (r + 1, n + 1 - (r + 1)) /
              equil Q z w (r, n + 1 - r)) 1 = 1 :=
            min_eq_right ((one_le_div p_cb).mpr hcb_up)
          have he1 : r + 1 - 1 = r := by omega
          have he2 : n + 2 - (r + 1) = n + 1 - r := by omega
          rw [he1, he2, hmin, mul_one] at h_iii
          exact h_iii.ge
    have hDown : ∀ r, rMaxRight (equil Q z w) (n + 1) ≤ r → r < n + 1 →
        chat Q z w δ₁ M (r + 1, n + 1 - (r + 1)) < chat Q z w δ₁ M (r, n + 1 - r) := by
      intro r hge hr
      have hgt_max : max (rMaxRight (equil Q z w) n) (rStarLower (equil Q z w) δ₁ (n + 1)) <
          r + 1 := by omega
      have h_iii := chat_level_iii (Q := Q) (z := z) (w := w) (δ₁ := δ₁) (M := M) hn (r := r + 1)
        (by omega) hgt_max
      have he1 : r + 1 - 1 = r := by omega
      have he2 : n + 2 - (r + 1) = n + 1 - r := by omega
      rw [he1, he2] at h_iii
      have hcb_lt : equil Q z w (r + 1, n + 1 - (r + 1)) < equil Q z w (r, n + 1 - r) :=
        huni_s.2.1 r (r + 1) hge (Nat.lt_succ_self r) (by omega)
      have p_cb : 0 < equil Q z w (r, n + 1 - r) :=
        pos_on_level hcbar_pos (by omega) (r := r) (by omega)
      have p_ch : 0 < chat Q z w δ₁ M (r, n + 1 - r) :=
        pos_on_level hchat_pos (by omega) (r := r) (by omega)
      have hmin_lt : min (equil Q z w (r + 1, n + 1 - (r + 1)) /
          equil Q z w (r, n + 1 - r)) 1 < 1 :=
        min_lt_of_left_lt ((div_lt_one p_cb).mpr hcb_lt)
      rw [h_iii]
      exact mul_lt_of_lt_one_right p_ch hmin_lt
    have hRm : rMaxRight (equil Q z w) (n + 1) = rMaxRight (chat Q z w δ₁ M) (n + 1) :=
      rMaxRight_eq_of_unimodal_profile hUp hDown
    have hExp : ∀ r, rStarLower (equil Q z w) δ₁ (n + 1) ≤ r →
        r ≤ rMaxRight (equil Q z w) (n + 1) →
        Real.exp (-δ₁ * ((n + 1 : ℕ) : ℝ)) ≤ chat Q z w δ₁ M (r, n + 1 - r) := by
      intro r hlo hhi
      have hat_star : Real.exp (-δ₁ * ((n + 1 : ℕ) : ℝ)) ≤
          chat Q z w δ₁ M (rStarLower (equil Q z w) δ₁ (n + 1),
            n + 1 - rStarLower (equil Q z w) δ₁ (n + 1)) :=
        chat_level_ii_ge_exp hn (rStarLower_le (equil Q z w) δ₁ (n + 1)) le_rfl (le_max_right _ _)
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hlo
      have hmono : ∀ u : ℕ, rStarLower (equil Q z w) δ₁ (n + 1) + u ≤
          rMaxRight (equil Q z w) (n + 1) →
          chat Q z w δ₁ M (rStarLower (equil Q z w) δ₁ (n + 1),
            n + 1 - rStarLower (equil Q z w) δ₁ (n + 1)) ≤
          chat Q z w δ₁ M (rStarLower (equil Q z w) δ₁ (n + 1) + u,
            n + 1 - (rStarLower (equil Q z w) δ₁ (n + 1) + u)) := by
        intro u hu
        induction u with
        | zero => simp
        | succ u iht =>
          have h1 := iht (by omega)
          have h2 := hUp (rStarLower (equil Q z w) δ₁ (n + 1) + u) (by omega)
          simpa only [show rStarLower (equil Q z w) δ₁ (n + 1) + u + 1 =
            rStarLower (equil Q z w) δ₁ (n + 1) + (u + 1) by omega] using h1.trans h2
      exact hat_star.trans (by simpa [← ht] using hmono t (by omega))
    have hFlat : ∀ r < n + 1,
        chat Q z w δ₁ M (r + 1, n + 1 - (r + 1)) / chat Q z w δ₁ M (r, n + 1 - r) ≤
        equil Q z w (r + 1, n + 1 - (r + 1)) / equil Q z w (r, n + 1 - r) := by
      intro r hr
      have p_ch : 0 < chat Q z w δ₁ M (r, n + 1 - r) :=
        pos_on_level hchat_pos (by omega) (r := r) (by omega)
      have p_cb : 0 < equil Q z w (r, n + 1 - r) :=
        pos_on_level hcbar_pos (by omega) (r := r) (by omega)
      obtain ⟨hAss1, _⟩ := (isLogConcaveLevel_iff_concavityAss hcbar_pos hn1).mp hConc_n
      by_cases hc1 : r + 1 < rStarLower (equil Q z w) δ₁ (n + 1)
      · rw [chat_level_i hn (by omega) hc1, chat_level_i hn (by omega) (by omega)]
      · by_cases hc2 : r + 1 = rStarLower (equil Q z w) δ₁ (n + 1)
        · have hr_i : chat Q z w δ₁ M (r, n + 1 - r) = equil Q z w (r, n + 1 - r) :=
            chat_level_i hn (by omega) (by omega)
          have hstar_ge : Real.exp (-δ₁ * ((n + 1 : ℕ) : ℝ)) ≤
              equil Q z w (r + 1, n + 1 - (r + 1)) := by
            rw [hc2]; exact (rStarLower_spec (hSuper (n + 1) (by omega))).2.1
          by_cases hbd : r + 1 = 0 ∨ n + 1 - (r + 1) = 0
          · rw [chat_level_ii_bdry hn (by omega) hc2.symm.le (by omega) hbd, hr_i]
            exact div_le_div_of_nonneg_right hstar_ge p_cb.le
          · rw [chat_level_ii_int hn (by omega) (by omega) hc2.symm.le (by omega)]
            have he1 : r + 1 - 1 = r := by omega
            have he2 : n + 2 - (r + 1) = n + 1 - r := by omega
            rw [he1, he2, hr_i, div_le_iff₀ p_cb]
            refine max_le ?_ (by rw [div_mul_cancel₀ _ p_cb.ne']; exact hstar_ge)
            have hrn : r < n := by omega
            have hbr : chat Q z w δ₁ M (r + 1, n - (r + 1)) / chat Q z w δ₁ M (r, n - r) ≤
                equil Q z w (r + 1, n + 1 - (r + 1)) / equil Q z w (r, n + 1 - r) := by
              calc chat Q z w δ₁ M (r + 1, n - (r + 1)) / chat Q z w δ₁ M (r, n - r)
                  ≤ equil Q z w (r + 1, n - (r + 1)) / equil Q z w (r, n - r) := ihFlat r hrn
                _ ≤ equil Q z w (r + 1, n + 1 - (r + 1)) / equil Q z w (r, n + 1 - r) := by
                  simpa [show n - (r + 1) = n - r - 1 by omega,
                    show n + 1 - (r + 1) = n - r by omega] using hAss1 r hrn
            have := mul_le_mul_of_nonneg_left hbr p_cb.le
            have he3 : n + 1 - (r + 1) = n - r := by omega
            have he2' : n + 2 - (r + 1) = n + 1 - r := by omega
            rw [he3] at this ⊢
            linarith
        · by_cases hc3 : r + 1 ≤
              max (rMaxRight (equil Q z w) n) (rStarLower (equil Q z w) δ₁ (n + 1))
          · have hr_lo : rStarLower (equil Q z w) δ₁ (n + 1) ≤ r := by omega
            have hr_hi : r < rMaxRight (equil Q z w) n := by omega
            have hrn : r + 1 ≤ n := hr_hi.trans_le (rMaxRight_le (equil Q z w) n)
            have hint := chat_level_ii_int (Q := Q) (z := z) (w := w) (δ₁ := δ₁) (M := M) hn
              (r := r + 1) (by omega) hrn (by omega) hc3
            have he1 : r + 1 - 1 = r := by omega
            have he2 : n + 2 - (r + 1) = n + 1 - r := by omega
            have he3 : n + 1 - (r + 1) = n - r := by omega
            rw [he1, he2, he3] at hint
            have hexp_r : Real.exp (-δ₁ * ((n + 1 : ℕ) : ℝ)) ≤
                chat Q z w δ₁ M (r, n + 1 - r) :=
              hExp r hr_lo (hr_hi.le.trans hstep_lo)
            have p_prev : 0 < chat Q z w δ₁ M (r, n - r) :=
              pos_on_level hchat_pos hn1 (r := r) (by omega)
            have hge1 : 1 ≤ chat Q z w δ₁ M (r + 1, n - (r + 1)) / chat Q z w δ₁ M (r, n - r) :=
              (one_le_div p_prev).mpr (ihUp r hr_hi)
            have hdom : Real.exp (-δ₁ * ((n + 1 : ℕ) : ℝ)) ≤
                chat Q z w δ₁ M (r, n + 1 - r) *
                  (chat Q z w δ₁ M (r + 1, n - (r + 1)) / chat Q z w δ₁ M (r, n - r)) :=
              hexp_r.trans (le_mul_of_one_le_right p_ch.le hge1)
            have he4 : n - (r + 1) = n - r - 1 := by omega
            have h_eq : chat Q z w δ₁ M (r + 1, n + 1 - (r + 1)) =
                chat Q z w δ₁ M (r, n + 1 - r) *
                  (chat Q z w δ₁ M (r + 1, n - (r + 1)) / chat Q z w δ₁ M (r, n - r)) := by
              rw [he3, hint, max_eq_left hdom]
            rw [h_eq, mul_div_cancel_left₀ _ p_ch.ne']
            exact (ihFlat r (by omega)).trans (by
              simpa [he4, he3] using hAss1 r (by omega))
          · have h_iii := chat_level_iii (Q := Q) (z := z) (w := w) (δ₁ := δ₁) (M := M) hn
              (r := r + 1) (by omega) (not_le.mp hc3)
            have he1 : r + 1 - 1 = r := by omega
            have he2 : n + 2 - (r + 1) = n + 1 - r := by omega
            rw [he1, he2] at h_iii
            rw [h_iii, mul_div_cancel_left₀ _ p_ch.ne']
            exact min_le_left _ _
    have hLe : ∀ r ≤ n + 1, chat Q z w δ₁ M (r, n + 1 - r) ≤ equil Q z w (r, n + 1 - r) := by
      intro r hr
      induction r with
      | zero =>
        by_cases h0 : 0 < rStarLower (equil Q z w) δ₁ (n + 1)
        · exact (chat_level_i hn (by omega) h0).le
        · have hr0 : rStarLower (equil Q z w) δ₁ (n + 1) = 0 := by omega
          rw [chat_level_ii_bdry hn (by omega) (by omega) (by omega) (Or.inl rfl)]
          simpa [hr0] using (rStarLower_spec (hSuper (n + 1) (by omega))).2.1
      | succ r ihr =>
        have hprev := ihr (by omega)
        have hfl := hFlat r (by omega)
        have p_ch : 0 < chat Q z w δ₁ M (r, n + 1 - r) :=
          pos_on_level hchat_pos (by omega) (r := r) (by omega)
        have p_cb : 0 < equil Q z w (r, n + 1 - r) :=
          pos_on_level hcbar_pos (by omega) (r := r) (by omega)
        rw [div_le_iff₀ p_ch] at hfl
        calc chat Q z w δ₁ M (r + 1, n + 1 - (r + 1))
            ≤ equil Q z w (r + 1, n + 1 - (r + 1)) / equil Q z w (r, n + 1 - r) *
                chat Q z w δ₁ M (r, n + 1 - r) := hfl
          _ ≤ equil Q z w (r + 1, n + 1 - (r + 1)) / equil Q z w (r, n + 1 - r) *
                equil Q z w (r, n + 1 - r) :=
            mul_le_mul_of_nonneg_left hprev (div_nonneg (pos_on_level hcbar_pos (by omega)
              (r := r + 1) hr).le p_cb.le)
          _ = equil Q z w (r + 1, n + 1 - (r + 1)) := div_mul_cancel₀ _ p_cb.ne'
    exact ⟨hUp, hDown, hRm, hExp, hFlat, hLe⟩

private lemma chat_eq_equil_of_lt_rStarLower_level {Q : ℕ × ℕ → ℝ} {z w δ₁ : ℝ} {M n r : ℕ}
    (hr : r < rStarLower (equil Q z w) δ₁ n) :
    chat Q z w δ₁ M (r, n - r) = equil Q z w (r, n - r) := by
  have hrn : r ≤ n := hr.le.trans (rStarLower_le (equil Q z w) δ₁ n)
  by_cases hle : n ≤ M
  · exact chat_of_le Q z w δ₁ (p := (r, n - r)) (by omega)
  · have hn1 : M ≤ n - 1 := by omega
    have heq : n - 1 + 1 = n := by omega
    simpa [heq] using chat_level_i (Q := Q) (z := z) (w := w) (δ₁ := δ₁) hn1
      (r := r) (by omega) (by simpa [heq] using hr)

private lemma isLogConcaveLevel_chat_step {Q : ℕ × ℕ → ℝ} {z w δ₁ : ℝ} {M n : ℕ}
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hz : 0 < z) (hw : 0 < w) (hM : 1 ≤ M)
    (hConc : ∀ m ≥ M, IsLogConcaveLevel Q m)
    (hSuper : ∀ m ≥ M, HasSuperThreshold (equil Q z w) δ₁ m)
    (hGrowth : ∀ m > M, 0 < rStarLower (equil Q z w) δ₁ m →
      Real.exp (-δ₁) ≤
        equil Q z w (rStarLower (equil Q z w) δ₁ m, m - rStarLower (equil Q z w) δ₁ m) /
          equil Q z w (rStarLower (equil Q z w) δ₁ m - 1, m - rStarLower (equil Q z w) δ₁ m))
    (hn : M ≤ n)
    (hMono : ∀ r : ℕ, 2 ≤ r → r ≤ n →
      chat Q z w δ₁ M (r, n - r) / chat Q z w δ₁ M (r - 1, n + 1 - r) ≤
        chat Q z w δ₁ M (r - 1, n + 1 - r) / chat Q z w δ₁ M (r - 2, n + 2 - r)) :
    IsLogConcaveLevel (chat Q z w δ₁ M) n := by
  have hn1 : 1 ≤ n := hM.trans hn
  have hcbar_pos : ∀ p ∈ Omega, 0 < equil Q z w p := fun _ hp ↦ equil_pos hQ hz hw hp
  have hchat_pos : ∀ p ∈ Omega, 0 < chat Q z w δ₁ M p := fun _ hp ↦ chat_pos δ₁ M hQ hz hw hp
  have hConc_n : IsLogConcaveLevel (equil Q z w) n :=
    (isLogConcaveLevel_equil_iff hz hw).mpr (hConc n hn)
  obtain ⟨hAss1, hAss2⟩ := (isLogConcaveLevel_iff_concavityAss hcbar_pos hn1).mp hConc_n
  have huni_s := hConc_n.unimodal_succ hcbar_pos hn1
  obtain ⟨hstep_lo, hstep_hi⟩ := hConc_n.rMaxRight_step hcbar_pos hn1
  have hP_n := chatLevelProps_of_ge hQ hz hw hM hConc hSuper hn
  have hP_s := chatLevelProps_of_ge hQ hz hw hM hConc hSuper (show M ≤ n + 1 by omega)
  have hrStar_step := rStarLower_succ_le_aux hQ hz hw hM hConc hSuper hGrowth hn
  have hrStar'_le_rm' : rStarLower (equil Q z w) δ₁ (n + 1) ≤ rMaxRight (equil Q z w) (n + 1) :=
    rStarLower_le_rMaxRight (hSuper (n + 1) (by omega))
  have hmax_le_rm' :
      max (rMaxRight (equil Q z w) n) (rStarLower (equil Q z w) δ₁ (n + 1)) ≤
        rMaxRight (equil Q z w) (n + 1) := max_le hstep_lo hrStar'_le_rm'
  rw [isLogConcaveLevel_iff_constructionConcave hchat_pos hn1]
  refine ⟨fun r hr1 hrn ↦ ?_, fun r hr2 hrn ↦ ?_⟩
  · have p_prev : 0 < chat Q z w δ₁ M (r - 1, n + 2 - r) :=
      hchat_pos _ (mem_Omega_iff.mpr (by omega))
    rw [← le_div_iff₀' p_prev]
    by_cases hc1 : r < rStarLower (equil Q z w) δ₁ (n + 1)
    · have e_rs : chat Q z w δ₁ M (r, n + 1 - r) = equil Q z w (r, n + 1 - r) :=
        chat_level_i hn (by omega) hc1
      have e_rmsp : chat Q z w δ₁ M (r - 1, n + 2 - r) = equil Q z w (r - 1, n + 2 - r) := by
        simpa [show n + 1 - (r - 1) = n + 2 - r by omega] using
          chat_level_i (Q := Q) (z := z) (w := w) (δ₁ := δ₁) (M := M) hn (r := r - 1)
            (by omega) (by omega)
      have e_rms : chat Q z w δ₁ M (r - 1, n + 1 - r) = equil Q z w (r - 1, n + 1 - r) := by
        simpa [show n - (r - 1) = n + 1 - r by omega] using
          chat_eq_equil_of_lt_rStarLower_level (Q := Q) (z := z) (w := w) (δ₁ := δ₁) (M := M)
            (n := n) (r := r - 1) (by omega)
      have p_cb_rms : 0 < equil Q z w (r - 1, n + 1 - r) :=
        hcbar_pos _ (mem_Omega_iff.mpr (by omega))
      have hle_rsm : chat Q z w δ₁ M (r, n - r) ≤ equil Q z w (r, n - r) := hP_n.2.2.2.2.2 r hrn
      have hstep_cb := hAss1 (r - 1) (by omega)
      have he1 : r - 1 + 1 = r := by omega
      have he2 : n - (r - 1) - 1 = n - r := by omega
      have he3 : n - (r - 1) = n + 1 - r := by omega
      have he4 : n + 1 - (r - 1) = n + 2 - r := by omega
      rw [he1, he2, he3, he4] at hstep_cb
      rw [e_rs, e_rmsp, e_rms]
      exact (div_le_div_of_nonneg_right hle_rsm p_cb_rms.le).trans hstep_cb
    · by_cases hc2 : r ≤ max (rMaxRight (equil Q z w) n) (rStarLower (equil Q z w) δ₁ (n + 1))
      · have hint := chat_level_ii_int (Q := Q) (z := z) (w := w) (δ₁ := δ₁) (M := M) hn hr1 hrn
          (by omega) hc2
        rw [le_div_iff₀' p_prev, hint]
        exact le_max_left _ _
      · have h_iii := chat_level_iii (Q := Q) (z := z) (w := w) (δ₁ := δ₁) (M := M) hn
          (by omega) (not_le.mp hc2)
        rw [h_iii, mul_div_cancel_left₀ _ p_prev.ne']
        by_cases hrm_eq : r = rMaxRight (equil Q z w) (n + 1)
        · have hr_eq : r = rMaxRight (equil Q z w) n + 1 := by omega
          have hcb_up : equil Q z w (r - 1, n + 2 - r) ≤ equil Q z w (r, n + 1 - r) := by
            simpa [show n + 1 - (r - 1) = n + 2 - r by omega] using
              huni_s.1 (r - 1) r (by omega) (by omega)
          have p_cb : 0 < equil Q z w (r - 1, n + 2 - r) :=
            hcbar_pos _ (mem_Omega_iff.mpr (by omega))
          rw [min_eq_right ((one_le_div p_cb).mpr hcb_up)]
          have hdown_n := hP_n.2.1 (rMaxRight (equil Q z w) n) le_rfl (by omega)
          have p_ch_rms : 0 < chat Q z w δ₁ M (r - 1, n + 1 - r) :=
            hchat_pos _ (mem_Omega_iff.mpr (by omega))
          refine ((div_lt_one p_ch_rms).mpr ?_).le
          simpa [hr_eq, show n - (rMaxRight (equil Q z w) n + 1) =
            n - rMaxRight (equil Q z w) n - 1 by omega] using hdown_n
        · have hr_gt : rMaxRight (equil Q z w) (n + 1) < r := by omega
          have hcb_down : equil Q z w (r, n + 1 - r) < equil Q z w (r - 1, n + 2 - r) := by
            simpa [show n + 1 - (r - 1) = n + 2 - r by omega] using
              huni_s.2.1 (r - 1) r (by omega) (by omega) (by omega)
          have p_cb : 0 < equil Q z w (r - 1, n + 2 - r) :=
            hcbar_pos _ (mem_Omega_iff.mpr (by omega))
          rw [min_eq_left ((div_lt_one p_cb).mpr hcb_down).le]
          have hfl := hP_n.2.2.2.2.1 (r - 1) (by omega)
          have hstep_cb := hAss1 (r - 1) (by omega)
          have he1 : r - 1 + 1 = r := by omega
          have he2 : n - (r - 1) - 1 = n - r := by omega
          have he3 : n - (r - 1) = n + 1 - r := by omega
          have he4 : n + 1 - (r - 1) = n + 2 - r := by omega
          rw [he1, he2, he3, he4] at hstep_cb
          rw [he1, he3] at hfl
          exact hfl.trans hstep_cb
  · have p_prev : 0 < chat Q z w δ₁ M (r - 1, n + 2 - r) :=
      hchat_pos _ (mem_Omega_iff.mpr (by omega))
    rw [← div_le_iff₀' p_prev]
    have hstep_cb := hAss2 (r - 1) (by omega) (by omega)
    simp only [show r - 1 + 1 = r by omega, show n - (r - 1) = n + 1 - r by omega,
      show n + 1 - (r - 1) = n + 2 - r by omega, show r - 1 - 1 = r - 2 by omega] at hstep_cb
    by_cases hc1 : r < rStarLower (equil Q z w) δ₁ (n + 1)
    · have e1 : chat Q z w δ₁ M (r, n + 1 - r) = equil Q z w (r, n + 1 - r) :=
        chat_level_i hn hrn hc1
      have e2 : chat Q z w δ₁ M (r - 1, n + 2 - r) = equil Q z w (r - 1, n + 2 - r) := by
        simpa [show n + 1 - (r - 1) = n + 2 - r by omega] using
          chat_level_i (Q := Q) (z := z) (w := w) (δ₁ := δ₁) (M := M) hn (r := r - 1)
            (by omega) (by omega)
      have e3 : chat Q z w δ₁ M (r - 1, n + 1 - r) = equil Q z w (r - 1, n + 1 - r) := by
        simpa [show n - (r - 1) = n + 1 - r by omega] using
          chat_eq_equil_of_lt_rStarLower_level (Q := Q) (z := z) (w := w) (δ₁ := δ₁) (M := M)
            (n := n) (r := r - 1) (by omega)
      have e4 : chat Q z w δ₁ M (r - 2, n + 2 - r) = equil Q z w (r - 2, n + 2 - r) := by
        simpa [show n - (r - 2) = n + 2 - r by omega] using
          chat_eq_equil_of_lt_rStarLower_level (Q := Q) (z := z) (w := w) (δ₁ := δ₁) (M := M)
            (n := n) (r := r - 2) (by omega)
      rw [e1, e2, e3, e4]
      exact hstep_cb
    · by_cases hc2 : r = rStarLower (equil Q z w) δ₁ (n + 1)
      · have e_rmsp : chat Q z w δ₁ M (r - 1, n + 2 - r) = equil Q z w (r - 1, n + 2 - r) := by
          simpa [show n + 1 - (r - 1) = n + 2 - r by omega] using
            chat_level_i (Q := Q) (z := z) (w := w) (δ₁ := δ₁) (M := M) hn (r := r - 1)
              (by omega) (by omega)
        have e_rmmsp : chat Q z w δ₁ M (r - 2, n + 2 - r) = equil Q z w (r - 2, n + 2 - r) := by
          simpa [show n - (r - 2) = n + 2 - r by omega] using
            chat_eq_equil_of_lt_rStarLower_level (Q := Q) (z := z) (w := w) (δ₁ := δ₁) (M := M)
              (n := n) (r := r - 2) (by omega)
        have hexp_bound : Real.exp (-δ₁ * ((n + 1 : ℕ) : ℝ)) /
            chat Q z w δ₁ M (r - 1, n + 2 - r) ≤
            chat Q z w δ₁ M (r - 1, n + 1 - r) / chat Q z w δ₁ M (r - 2, n + 2 - r) := by
          rw [e_rmsp, e_rmmsp]
          have p_cb1 : 0 < equil Q z w (r - 1, n + 2 - r) :=
            hcbar_pos _ (mem_Omega_iff.mpr (by omega))
          have p_cb2 : 0 < equil Q z w (r - 2, n + 2 - r) :=
            hcbar_pos _ (mem_Omega_iff.mpr (by omega))
          have p_cb3 : 0 < equil Q z w (r - 1, n + 1 - r) :=
            hcbar_pos _ (mem_Omega_iff.mpr (by omega))
          rw [div_le_div_iff₀ p_cb1 p_cb2]
          rw [div_le_div_iff₀ p_cb1 p_cb2] at hstep_cb
          have htarget : Real.exp (-δ₁ * ((n + 1 : ℕ) : ℝ)) * equil Q z w (r - 1, n + 1 - r) ≤
              equil Q z w (r, n + 1 - r) * chat Q z w δ₁ M (r - 1, n + 1 - r) := by
            by_cases hlt_n : r - 1 < rStarLower (equil Q z w) δ₁ n
            · have e_rms : chat Q z w δ₁ M (r - 1, n + 1 - r) =
                  equil Q z w (r - 1, n + 1 - r) := by
                simpa [show n - (r - 1) = n + 1 - r by omega] using
                  chat_eq_equil_of_lt_rStarLower_level (Q := Q) (z := z) (w := w) (δ₁ := δ₁)
                    (M := M) (n := n) (r := r - 1) hlt_n
              rw [e_rms]
              have hge_s : Real.exp (-δ₁ * ((n + 1 : ℕ) : ℝ)) ≤ equil Q z w (r, n + 1 - r) := by
                rw [hc2]; exact (rStarLower_spec (hSuper (n + 1) (by omega))).2.1
              exact mul_le_mul_of_nonneg_right hge_s p_cb3.le
            · have heq_n : r - 1 = rStarLower (equil Q z w) δ₁ n := by omega
              have hexp_n : Real.exp (-δ₁ * (n : ℝ)) ≤ chat Q z w δ₁ M (r - 1, n + 1 - r) := by
                simpa [heq_n, show n - rStarLower (equil Q z w) δ₁ n = n + 1 - r by omega] using
                  hP_n.2.2.2.1 (rStarLower (equil Q z w) δ₁ n) le_rfl
                    (rStarLower_le_rMaxRight (hSuper n hn))
              have hgr := hGrowth (n + 1) (by omega) (by omega)
              rw [← hc2] at hgr
              have hgr_mul : Real.exp (-δ₁) * equil Q z w (r - 1, n + 1 - r) ≤
                  equil Q z w (r, n + 1 - r) :=
                (le_div_iff₀ p_cb3).mp hgr
              have hexp_split : Real.exp (-δ₁ * ((n + 1 : ℕ) : ℝ)) =
                  Real.exp (-δ₁) * Real.exp (-δ₁ * (n : ℝ)) := by
                rw [← Real.exp_add]; congr 1; push_cast; ring
              rw [hexp_split]
              calc Real.exp (-δ₁) * Real.exp (-δ₁ * (n : ℝ)) * equil Q z w (r - 1, n + 1 - r)
                  = (Real.exp (-δ₁) * equil Q z w (r - 1, n + 1 - r)) *
                      Real.exp (-δ₁ * (n : ℝ)) := by ring
                _ ≤ equil Q z w (r, n + 1 - r) * chat Q z w δ₁ M (r - 1, n + 1 - r) :=
                    mul_le_mul hgr_mul hexp_n (Real.exp_pos _).le
                      (pos_on_level hcbar_pos (by omega) (r := r) hrn).le
          have hmul_cb := mul_le_mul_of_nonneg_right hstep_cb
            (hchat_pos (r - 1, n + 1 - r) (mem_Omega_iff.mpr (by omega))).le
          have hmul_t := mul_le_mul_of_nonneg_right htarget p_cb2.le
          have : Real.exp (-δ₁ * ((n + 1 : ℕ) : ℝ)) * equil Q z w (r - 2, n + 2 - r) *
              equil Q z w (r - 1, n + 1 - r) ≤
              chat Q z w δ₁ M (r - 1, n + 1 - r) * equil Q z w (r - 1, n + 2 - r) *
                equil Q z w (r - 1, n + 1 - r) := by
            linarith
          exact le_of_mul_le_mul_right this p_cb3
        by_cases hbd : r = 0 ∨ n + 1 - r = 0
        · rw [chat_level_ii_bdry hn hrn hc2.symm.le (by omega) hbd]
          exact hexp_bound
        · rw [chat_level_ii_int hn (by omega) (by omega) hc2.symm.le (by omega)]
          rw [div_le_iff₀' p_prev]
          refine max_le ?_ ((div_le_iff₀' p_prev).mp hexp_bound)
          exact mul_le_mul_of_nonneg_left (hMono r hr2 (by omega)) p_prev.le
      · by_cases hc3 : r ≤
            max (rMaxRight (equil Q z w) n) (rStarLower (equil Q z w) δ₁ (n + 1))
        · have hr_lo : rStarLower (equil Q z w) δ₁ (n + 1) ≤ r - 1 := by omega
          have hr_hi : r ≤ rMaxRight (equil Q z w) n := by omega
          have hrn' : r ≤ n := hr_hi.trans (rMaxRight_le (equil Q z w) n)
          have hint := chat_level_ii_int (Q := Q) (z := z) (w := w) (δ₁ := δ₁) (M := M) hn
            (by omega) hrn' (by omega) hc3
          have hexp_prev : Real.exp (-δ₁ * ((n + 1 : ℕ) : ℝ)) ≤
              chat Q z w δ₁ M (r - 1, n + 2 - r) := by
            simpa [show n + 1 - (r - 1) = n + 2 - r by omega] using
              hP_s.2.2.2.1 (r - 1) hr_lo (by omega)
          have p_rms : 0 < chat Q z w δ₁ M (r - 1, n + 1 - r) :=
            hchat_pos _ (mem_Omega_iff.mpr (by omega))
          have hge1 : 1 ≤ chat Q z w δ₁ M (r, n - r) / chat Q z w δ₁ M (r - 1, n + 1 - r) := by
            refine (one_le_div p_rms).mpr ?_
            simpa [show r - 1 + 1 = r by omega, show n - (r - 1) = n + 1 - r by omega] using
              hP_n.1 (r - 1) (by omega)
          have hdom : Real.exp (-δ₁ * ((n + 1 : ℕ) : ℝ)) ≤
              chat Q z w δ₁ M (r - 1, n + 2 - r) *
                (chat Q z w δ₁ M (r, n - r) / chat Q z w δ₁ M (r - 1, n + 1 - r)) :=
            hexp_prev.trans (le_mul_of_one_le_right p_prev.le hge1)
          rw [hint, max_eq_left hdom, mul_div_cancel_left₀ _ p_prev.ne']
          exact hMono r hr2 hrn'
        · have h_iii := chat_level_iii (Q := Q) (z := z) (w := w) (δ₁ := δ₁) (M := M) hn hrn
            (not_le.mp hc3)
          rw [h_iii, mul_div_cancel_left₀ _ p_prev.ne']
          by_cases hsub : r - 1 = rMaxRight (equil Q z w) n
          · have p_rmmsp : 0 < chat Q z w δ₁ M (r - 2, n + 2 - r) :=
              hchat_pos _ (mem_Omega_iff.mpr (by omega))
            have hge1 : 1 ≤ chat Q z w δ₁ M (r - 1, n + 1 - r) /
                chat Q z w δ₁ M (r - 2, n + 2 - r) := by
              refine (one_le_div p_rmmsp).mpr ?_
              simpa [show r - 2 + 1 = r - 1 by omega, show n - (r - 2) = n + 2 - r by omega,
                show n - (r - 1) = n + 1 - r by omega] using hP_n.1 (r - 2) (by omega)
            exact (min_le_right _ 1).trans hge1
          · have hr_gt_n : rMaxRight (equil Q z w) n < r - 1 := by omega
            have hr_gt_s : rMaxRight (equil Q z w) (n + 1) < r := by omega
            have hcb_down_s : equil Q z w (r, n + 1 - r) < equil Q z w (r - 1, n + 2 - r) := by
              simpa [show n + 1 - (r - 1) = n + 2 - r by omega] using
                huni_s.2.1 (r - 1) r (by omega) (by omega) hrn
            have p_cb_s : 0 < equil Q z w (r - 1, n + 2 - r) :=
              hcbar_pos _ (mem_Omega_iff.mpr (by omega))
            rw [min_eq_left ((div_lt_one p_cb_s).mpr hcb_down_s).le]
            have heq_rhs : chat Q z w δ₁ M (r - 1, n + 1 - r) /
                chat Q z w δ₁ M (r - 2, n + 2 - r) =
                equil Q z w (r - 1, n + 1 - r) / equil Q z w (r - 2, n + 2 - r) := by
              rcases eq_or_lt_of_le hn with rfl | hMn
              · rw [chat_of_le Q z w δ₁ (p := (r - 1, M + 1 - r)) (by omega),
                  chat_of_le Q z w δ₁ (p := (r - 2, M + 2 - r)) (by omega)]
              · have hConc_prev : IsLogConcaveLevel (equil Q z w) (n - 1) :=
                  (isLogConcaveLevel_equil_iff hz hw).mpr (hConc (n - 1) (by omega))
                have hstep_prev := (hConc_prev.rMaxRight_step hcbar_pos (by omega)).1
                have huni_n := hConc_n.unimodal_self hcbar_pos hn1
                have hrStar_le_n := rStarLower_le_rMaxRight (hSuper n hn)
                have he_n : n - 1 + 1 = n := by omega
                rw [he_n] at hstep_prev
                have h_iii_n := chat_level_iii (Q := Q) (z := z) (w := w) (δ₁ := δ₁) (M := M)
                  (n := n - 1) (r := r - 1) (by omega) (by omega)
                  (by rw [he_n]; exact (max_le hstep_prev hrStar_le_n).trans_lt hr_gt_n)
                simp only [he_n, show n - (r - 1) = n + 1 - r by omega,
                  show r - 1 - 1 = r - 2 by omega, show n - 1 + 2 - (r - 1) = n + 2 - r by omega]
                  at h_iii_n
                have hcb_down_n : equil Q z w (r - 1, n + 1 - r) <
                    equil Q z w (r - 2, n + 2 - r) := by
                  simpa [show n - (r - 2) = n + 2 - r by omega,
                    show n - (r - 1) = n + 1 - r by omega] using
                    huni_n.2.1 (r - 2) (r - 1) (by omega) (by omega) (by omega)
                have p_cb_n : 0 < equil Q z w (r - 2, n + 2 - r) :=
                  hcbar_pos _ (mem_Omega_iff.mpr (by omega))
                have p_ch_n : 0 < chat Q z w δ₁ M (r - 2, n + 2 - r) :=
                  hchat_pos _ (mem_Omega_iff.mpr (by omega))
                rw [h_iii_n, mul_div_cancel_left₀ _ p_ch_n.ne',
                  min_eq_left ((div_lt_one p_cb_n).mpr hcb_down_n).le]
            rw [heq_rhs]
            exact hstep_cb

/-- Concavity and structural properties of the supercritical cut-off construction $\hat{c}$:
positivity on $\Omega$, discrete level log-concavity for $n \ge M$, one-step shift bound on
$r_*(n)$, pointwise domination by $\bar{c}^{z,w}$ (with equality for $r + s \le M$ or
$r < r_*(r + s)$), preservation of the rightmost level maximum $r^m(n)$, and the exponential lower
bound on $[r_*(n), r^m(n)]$. -/
theorem constructionIsConcave {Q : ℕ × ℕ → ℝ} {z w δ₁ : ℝ} {M : ℕ}
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hz : 0 < z) (hw : 0 < w) (hM : 1 ≤ M)
    (hConc : ∀ n ≥ M, IsLogConcaveLevel Q n)
    (hSuper : ∀ n ≥ M, HasSuperThreshold (equil Q z w) δ₁ n)
    (hGrowth : ∀ n > M, 0 < rStarLower (equil Q z w) δ₁ n →
      Real.exp (-δ₁) ≤
        equil Q z w (rStarLower (equil Q z w) δ₁ n, n - rStarLower (equil Q z w) δ₁ n) /
          equil Q z w (rStarLower (equil Q z w) δ₁ n - 1, n - rStarLower (equil Q z w) δ₁ n)) :
    (∀ p ∈ Omega, 0 < chat Q z w δ₁ M p) ∧
    (∀ n ≥ M, IsLogConcaveLevel (chat Q z w δ₁ M) n) ∧
    (∀ n ≥ M, rStarLower (equil Q z w) δ₁ (n + 1) ≤ rStarLower (equil Q z w) δ₁ n + 1) ∧
    (∀ p ∈ Omega, chat Q z w δ₁ M p ≤ equil Q z w p) ∧
    (∀ p : ℕ × ℕ, p.1 + p.2 ≤ M ∨ p.1 < rStarLower (equil Q z w) δ₁ (p.1 + p.2) →
      chat Q z w δ₁ M p = equil Q z w p) ∧
    (∀ n ≥ M, rMaxRight (equil Q z w) n = rMaxRight (chat Q z w δ₁ M) n) ∧
    (∀ n ≥ M, ∀ r, rStarLower (equil Q z w) δ₁ n ≤ r → r ≤ rMaxRight (equil Q z w) n →
      Real.exp (-δ₁ * (n : ℝ)) ≤ chat Q z w δ₁ M (r, n - r)) := by
  have hcbar_pos : ∀ p ∈ Omega, 0 < equil Q z w p := fun _ hp ↦ equil_pos hQ hz hw hp
  have hchat_pos : ∀ p ∈ Omega, 0 < chat Q z w δ₁ M p := fun _ hp ↦ chat_pos δ₁ M hQ hz hw hp
  have hMono_all : ∀ n ≥ M, ∀ r : ℕ, 2 ≤ r → r ≤ n →
      chat Q z w δ₁ M (r, n - r) / chat Q z w δ₁ M (r - 1, n + 1 - r) ≤
        chat Q z w δ₁ M (r - 1, n + 1 - r) / chat Q z w δ₁ M (r - 2, n + 2 - r) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro r hr2 hrM
      rw [chat_of_le Q z w δ₁ (p := (r, M - r)) (by omega),
        chat_of_le Q z w δ₁ (p := (r - 1, M + 1 - r)) (by omega),
        chat_of_le Q z w δ₁ (p := (r - 2, M + 2 - r)) (by omega)]
      have hConc_M := (isLogConcaveLevel_equil_iff hz hw).mpr (hConc M le_rfl)
      have hw_self := hConc_M.within_self hcbar_pos (show r - 2 < r - 1 by omega)
        (show r - 1 < M by omega)
      have p1 : 0 < equil Q z w (r - 1, M + 1 - r) := hcbar_pos _ (mem_Omega_iff.mpr (by omega))
      have p2 : 0 < equil Q z w (r - 2, M + 2 - r) := hcbar_pos _ (mem_Omega_iff.mpr (by omega))
      rw [div_le_div_iff₀ p1 p2]
      have e1 : r - 1 + 1 = r := by omega
      have e2 : M - (r - 1) - 1 = M - r := by omega
      have e3 : M - (r - 1) = M + 1 - r := by omega
      have e4 : M - (r - 2) = M + 2 - r := by omega
      have e5 : r - 2 + 1 = r - 1 := by omega
      rw [e1, e2, e3, e4, e5] at hw_self
      rw [show M + 2 - r - 1 = M + 1 - r by omega] at hw_self
      linarith
    | succ n hn ih =>
      have hLC_n := isLogConcaveLevel_chat_step hQ hz hw hM hConc hSuper hGrowth hn ih
      intro r hr2 hr_le
      have hw_s := hLC_n.within_succ hchat_pos (hM.trans hn)
        (show r - 2 < r - 1 by omega) (show r - 1 ≤ n by omega)
      have p1 : 0 < chat Q z w δ₁ M (r - 1, n + 2 - r) :=
        hchat_pos _ (mem_Omega_iff.mpr (by omega))
      have p2 : 0 < chat Q z w δ₁ M (r - 2, n + 3 - r) :=
        hchat_pos _ (mem_Omega_iff.mpr (by omega))
      have e1 : n + 1 + 1 - r = n + 2 - r := by omega
      have e2 : n + 1 + 2 - r = n + 3 - r := by omega
      rw [e1, e2, div_le_div_iff₀ p1 p2]
      simpa [show r - 1 + 1 = r by omega, show n - (r - 1) = n + 1 - r by omega,
        show n + 1 - (r - 1) = n + 2 - r by omega, show n + 1 - (r - 2) = n + 3 - r by omega,
        show r - 2 + 1 = r - 1 by omega, show n - (r - 2) = n + 2 - r by omega,
        mul_comm] using hw_s
  refine ⟨hchat_pos,
    fun n hn ↦ isLogConcaveLevel_chat_step hQ hz hw hM hConc hSuper hGrowth hn (hMono_all n hn),
    fun n hn ↦ rStarLower_succ_le_aux hQ hz hw hM hConc hSuper hGrowth hn,
    fun p _ ↦ ?_, fun p hp ↦ ?_,
    fun n hn ↦ (chatLevelProps_of_ge hQ hz hw hM hConc hSuper hn).2.2.1,
    fun n hn ↦ (chatLevelProps_of_ge hQ hz hw hM hConc hSuper hn).2.2.2.1⟩
  · by_cases hle : p.1 + p.2 ≤ M
    · exact (chat_of_le Q z w δ₁ hle).le
    · simpa [show p.1 + p.2 - p.1 = p.2 by omega] using
        (chatLevelProps_of_ge hQ hz hw hM hConc hSuper (n := p.1 + p.2) (by omega)).2.2.2.2.2
          p.1 (by omega)
  · rcases hp with hle | hlt
    · exact chat_of_le Q z w δ₁ hle
    · simpa [show p.1 + p.2 - p.1 = p.2 by omega] using
        chat_eq_equil_of_lt_rStarLower_level (M := M) hlt

/-- Left-maximum recursion for $\hat{c}$:
$r_m(n + 1, \hat{c}) \le \max(r_*(n + 1), r_m(n, \hat{c}))$ for all $n \ge M$. -/
theorem constructionLeftMaximum {Q : ℕ × ℕ → ℝ} {z w δ₁ : ℝ} {M : ℕ}
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hz : 0 < z) (hw : 0 < w) (hM : 1 ≤ M)
    (hConc : ∀ n ≥ M, IsLogConcaveLevel Q n)
    (hSuper : ∀ n ≥ M, HasSuperThreshold (equil Q z w) δ₁ n)
    (hGrowth : ∀ n > M, 0 < rStarLower (equil Q z w) δ₁ n →
      Real.exp (-δ₁) ≤
        equil Q z w (rStarLower (equil Q z w) δ₁ n, n - rStarLower (equil Q z w) δ₁ n) /
          equil Q z w (rStarLower (equil Q z w) δ₁ n - 1, n - rStarLower (equil Q z w) δ₁ n))
    {n : ℕ} (hn : M ≤ n) :
    rMaxLeft (chat Q z w δ₁ M) (n + 1) ≤
      max (rStarLower (equil Q z w) δ₁ (n + 1)) (rMaxLeft (chat Q z w δ₁ M) n) := by
  let cbar := equil Q z w
  let ĉ := chat Q z w δ₁ M
  obtain ⟨hpos, hLC, _, _, _, hRm, hExp⟩ :=
    constructionIsConcave hQ hz hw hM hConc hSuper hGrowth
  let r := max (rStarLower cbar δ₁ (n + 1)) (rMaxLeft ĉ n)
  by_cases hr_ge : n + 1 ≤ r
  · exact (rMaxLeft_le ĉ (n + 1)).trans hr_ge
  · have hr_lt : r < n + 1 := not_le.mp hr_ge
    refine rMaxLeft_le_of_step_down (m := n + 1) (by simpa using hLC n hn) hpos (by omega) hr_lt ?_
    have p_cur : 0 < chat Q z w δ₁ M (r, n + 1 - r) :=
      pos_on_level hpos (by omega) (r := r) (by omega)
    rw [show n + 1 - r - 1 = n - r by omega]
    by_cases hgt : max (rMaxRight (equil Q z w) n) (rStarLower (equil Q z w) δ₁ (n + 1)) < r + 1
    · have h_iii := chat_level_iii (Q := Q) (z := z) (w := w) (δ₁ := δ₁) (M := M) hn
        (r := r + 1) (by omega) hgt
      simp only [show n + 1 - (r + 1) = n - r by omega, show r + 1 - 1 = r by omega,
        show n + 2 - (r + 1) = n + 1 - r by omega] at h_iii
      rw [h_iii]
      exact mul_le_of_le_one_right p_cur.le (min_le_right _ 1)
    · have hle_max : r + 1 ≤
          max (rMaxRight (equil Q z w) n) (rStarLower (equil Q z w) δ₁ (n + 1)) := not_lt.mp hgt
      have hr_lo : rStarLower (equil Q z w) δ₁ (n + 1) ≤ r := le_max_left _ _
      have hr_lt_rm : r < rMaxRight (equil Q z w) n := by omega
      have hrn : r + 1 ≤ n := hr_lt_rm.trans_le (rMaxRight_le (equil Q z w) n)
      have hint := chat_level_ii_int (Q := Q) (z := z) (w := w) (δ₁ := δ₁) (M := M) hn
        (r := r + 1) (by omega) hrn (by omega) hle_max
      simp only [show n + 1 - (r + 1) = n - r by omega, show r + 1 - 1 = r by omega,
        show n + 2 - (r + 1) = n + 1 - r by omega] at hint
      have hConc_cb := (isLogConcaveLevel_equil_iff hz hw).mpr (hConc n hn)
      have hstep_rm := (hConc_cb.rMaxRight_step (fun _ hp ↦ equil_pos hQ hz hw hp)
        (hM.trans hn)).1
      have hexp_r : Real.exp (-δ₁ * ((n + 1 : ℕ) : ℝ)) ≤ chat Q z w δ₁ M (r, n + 1 - r) :=
        hExp (n + 1) (by omega) r hr_lo (hr_lt_rm.le.trans hstep_rm)
      have huni_n := (hLC n hn).unimodal_self hpos (hM.trans hn)
      have hdown_n : chat Q z w δ₁ M (r + 1, n - (r + 1)) ≤ chat Q z w δ₁ M (r, n - r) :=
        huni_n.2.2.1 r (r + 1) (le_max_right _ _) (by omega) hrn
      have p_prev : 0 < chat Q z w δ₁ M (r, n - r) :=
        pos_on_level hpos (hM.trans hn) (r := r) (by omega)
      have hdiv_le : chat Q z w δ₁ M (r + 1, n - (r + 1)) / chat Q z w δ₁ M (r, n - r) ≤ 1 :=
        (div_le_one p_prev).mpr hdown_n
      rw [hint]
      exact max_le (mul_le_of_le_one_right p_cur.le hdiv_le) hexp_r


end Papers.arxiv_2609_29891
