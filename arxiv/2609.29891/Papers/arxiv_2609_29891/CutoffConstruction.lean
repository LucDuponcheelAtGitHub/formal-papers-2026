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


public import Papers.arxiv_2609_29891.CutoffConcavity

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Level-Ratio and Uniform Product-Sum Bounds for $\hat{c}$ and $\mathring{c}$

This module proves the level-sum ratio bound $m_{n+1}(\hat{c})$, the uniform product-sum
estimates for $\hat{c}$, and all four coordinate-swap dual theorems for $\mathring{c}$ from
Section 2.4.2 (`Supercriticality.tex`) of Jens Scholten, *Long Time Behaviour of the Two-Component
Becker--Döring System*, `arXiv:2609.29891v2`.

## Main declarations

* `constructionmnBound`: level-sum ratio bound for $\hat{c}$.
* `constructionMNEstimate`: uniform product-sum bounds for $\hat{c}$.
* `constructionIsConcaveCirc`, `constructionLeftMaximumCirc`,
  `constructionmnBoundCirc`, `constructionMNEstimateCirc`: dual
  concavity, left-maximum recursion, level-sum ratio bound, and uniform product-sum bounds for
  $\mathring{c}$.

## Source correspondence

* Bound on $m_{n+1}(\hat{c})$ (`constructionmnBound`):
  `lemmas/constructionmnBound.tex`, `proofs/constructionmnBound.tex`.
* Uniform product-sum bounds for $\hat{c}$ (`constructionMNEstimate`):
  `lemmas/constructionMNEstimate.tex`, `proofs/constructionMNEstimate.tex`.
* Dual results for $\mathring{c}$ (`constructionIsConcaveCirc`, `constructionLeftMaximumCirc`,
  `constructionmnBoundCirc`, `constructionMNEstimateCirc`):
  `lemmas/constructionIsConcaveCirc.tex`, `lemmas/constructionLeftMaximumCirc.tex`,
  `lemmas/constructionmnBoundCirc.tex`, `lemmas/constructionMNEstimateCirc.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_29891

private lemma pos_on_level {d : ℕ × ℕ → ℝ} {m : ℕ} (hd : ∀ p ∈ Omega, 0 < d p) (hm : 1 ≤ m)
    {r : ℕ} (hr : r ≤ m) : 0 < d (r, m - r) :=
  hd (r, m - r) (mem_Omega_iff.mpr (by omega))

private lemma equil_pos {Q : ℕ × ℕ → ℝ} {z w : ℝ} (hQ : ∀ p ∈ Omega, 0 < Q p)
    (hz : 0 < z) (hw : 0 < w) {p : ℕ × ℕ} (hp : p ∈ Omega) : 0 < equil Q z w p := by
  rw [equil_apply]; exact mul_pos (mul_pos (pow_pos hz _) (pow_pos hw _)) (hQ p hp)

private lemma equil_swap_eq (Q : ℕ × ℕ → ℝ) (z w : ℝ) :
    equil (fun p ↦ Q p.swap) w z = fun p ↦ equil Q z w p.swap := by
  ext ⟨s, r⟩; simp only [equil_apply, Prod.swap]; ring

/-- Level-sum ratio bound for $\hat{c}$:
$m_{n+1}(\hat{c}) \le e^{-\varepsilon} \frac{r^m(n,\hat{c}) - r_m(n,\hat{c}) + 2}
{r^m(n,\hat{c}) - r_m(n,\hat{c}) + 1}$ for all $n \ge M$. -/
theorem constructionmnBound {Q : ℕ × ℕ → ℝ} {z w δ₁ ε : ℝ} {M : ℕ}
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hz : 0 < z) (hw : 0 < w) (hM : 1 ≤ M)
    (hConc : ∀ n ≥ M, IsLogConcaveLevel Q n)
    (hSuper : ∀ n ≥ M, HasSuperThreshold (equil Q z w) δ₁ n)
    (hGrowth : ∀ n > M, 0 < rStarLower (equil Q z w) δ₁ n →
      Real.exp (-δ₁) ≤
        equil Q z w (rStarLower (equil Q z w) δ₁ n, n - rStarLower (equil Q z w) δ₁ n) /
          equil Q z w (rStarLower (equil Q z w) δ₁ n - 1, n - rStarLower (equil Q z w) δ₁ n))
    (hεδ : ε ≤ δ₁)
    (hSmall : ∀ n ≥ M,
      equil Q z w (rStarLower (equil Q z w) δ₁ n, n - rStarLower (equil Q z w) δ₁ n + 1) /
        equil Q z w (rStarLower (equil Q z w) δ₁ n, n - rStarLower (equil Q z w) δ₁ n) ≤
          Real.exp (-ε))
    {n : ℕ} (hn : M ≤ n) :
    levelSumRatio (chat Q z w δ₁ M) 1 1 (n + 1) ≤
      Real.exp (-ε) * ((rMaxRight (chat Q z w δ₁ M) n - rMaxLeft (chat Q z w δ₁ M) n + 2 : ℕ) : ℝ) /
        ((rMaxRight (chat Q z w δ₁ M) n - rMaxLeft (chat Q z w δ₁ M) n + 1 : ℕ) : ℝ) := by
  let ĉ := chat Q z w δ₁ M
  have hn1 : 1 ≤ n := hM.trans hn
  have hcbar_pos : ∀ p ∈ Omega, 0 < equil Q z w p := fun _ hp ↦ equil_pos hQ hz hw hp
  obtain ⟨hpos, hLC, _, hLe, hEq_lt, hRm, hExp⟩ :=
    constructionIsConcave hQ hz hw hM hConc hSuper hGrowth
  let rStar_n := rStarLower (equil Q z w) δ₁ n
  let rStar' := rStarLower (equil Q z w) δ₁ (n + 1)
  let R := rMaxRight ĉ n
  let L := rMaxLeft ĉ n
  have hR_eq : R = rMaxRight (equil Q z w) n := (hRm n hn).symm
  have hR_le : R ≤ n := rMaxRight_le ĉ n
  have hLR : L ≤ R := rMaxLeft_le_rMaxRight ĉ n
  have hexp_δ_le : Real.exp (-δ₁) ≤ Real.exp (-ε) := Real.exp_le_exp.mpr (by linarith)
  have hexp_step : ∀ {a : ℝ}, Real.exp (-δ₁ * (n : ℝ)) ≤ a → 0 < a →
      Real.exp (-δ₁ * ((n + 1 : ℕ) : ℝ)) / a ≤ Real.exp (-ε) := by
    intro a ha ha_pos
    have hsplit : Real.exp (-δ₁ * ((n + 1 : ℕ) : ℝ)) =
        Real.exp (-δ₁) * Real.exp (-δ₁ * (n : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [hsplit, div_le_iff₀ ha_pos]
    exact (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right hexp_δ_le ha_pos.le)
  have hVert : ∀ r ≤ R, ĉ (r, n + 1 - r) / ĉ (r, n - r) ≤ Real.exp (-ε) := by
    intro r hrR
    induction r with
    | zero =>
      have p0 : 0 < ĉ (0, n) := pos_on_level hpos hn1 (r := 0) (by omega)
      by_cases hlt_n : 0 < rStar_n
      · have e0 : ĉ (0, n) = equil Q z w (0, n) :=
          hEq_lt (0, n) (Or.inr (by simpa using hlt_n))
        have hle0 : ĉ (0, n + 1) ≤ equil Q z w (0, n + 1) :=
          hLe (0, n + 1) (mem_Omega_iff.mpr (by omega))
        have p_cb0 : 0 < equil Q z w (0, n) := pos_on_level hcbar_pos hn1 (r := 0) (by omega)
        have p_cbs : 0 < equil Q z w (rStar_n, n - rStar_n) :=
          pos_on_level hcbar_pos hn1 (r := rStar_n) (rStarLower_le (equil Q z w) δ₁ n)
        have hConc_cb := (isLogConcaveLevel_equil_iff hz hw).mpr (hConc n hn)
        have h1_cb := (isLogConcaveLevel_def.mp hConc_cb).1 0 rStar_n hlt_n
          (rStarLower_le (equil Q z w) δ₁ n)
        have hdiv_cb : equil Q z w (0, n + 1) / equil Q z w (0, n) ≤
            equil Q z w (rStar_n, n + 1 - rStar_n) / equil Q z w (rStar_n, n - rStar_n) := by
          rw [div_le_div_iff₀ p_cb0 p_cbs]
          simp only [Nat.sub_zero] at h1_cb
          linarith
        have hsm := hSmall n hn
        rw [show n - rStar_n + 1 = n + 1 - rStar_n by
          have := rStarLower_le (equil Q z w) δ₁ n; omega] at hsm
        rw [show n + 1 - 0 = n + 1 by omega, show n - 0 = n by omega, e0]
        exact ((div_le_div_of_nonneg_right hle0 p_cb0.le).trans hdiv_cb).trans hsm
      · have hr0 : rStar_n = 0 := by omega
        have hexp0 : Real.exp (-δ₁ * (n : ℝ)) ≤ ĉ (0, n) := by
          have h := hExp n hn 0 (by omega) (by omega)
          simpa only [Nat.sub_zero] using h
        by_cases hlt_s : 0 < rStar'
        · have e_s : ĉ (0, n + 1) = equil Q z w (0, n + 1) :=
            chat_level_i hn (r := 0) (by omega) hlt_s
          have hlt_e : equil Q z w (0, n + 1) < Real.exp (-δ₁ * ((n + 1 : ℕ) : ℝ)) :=
            lt_exp_of_lt_rStarLower (r := 0) hlt_s
          simp only [Nat.sub_zero]
          rw [e_s]
          exact ((div_le_div_of_nonneg_right hlt_e.le p0.le).trans (hexp_step hexp0 p0))
        · have he_bd := chat_level_ii_bdry (Q := Q) (z := z) (w := w) (δ₁ := δ₁) (M := M) hn
            (r := 0) (by omega) (by omega) (by omega) (Or.inl rfl)
          simp only [Nat.sub_zero] at he_bd ⊢
          dsimp only [ĉ]; rw [he_bd]
          exact hexp_step hexp0 p0
    | succ r ihr =>
      let j := r + 1
      have hjR : j ≤ R := hrR
      have hjn : j ≤ n := hjR.trans hR_le
      have pj : 0 < ĉ (j, n - j) := pos_on_level hpos hn1 (r := j) hjn
      by_cases hlt_n : j < rStar_n
      · have ej : ĉ (j, n - j) = equil Q z w (j, n - j) :=
          hEq_lt (j, n - j) (Or.inr (by simpa [show j + (n - j) = n by omega] using hlt_n))
        have hlej : ĉ (j, n + 1 - j) ≤ equil Q z w (j, n + 1 - j) :=
          hLe (j, n + 1 - j) (mem_Omega_iff.mpr (by omega))
        have p_cbj : 0 < equil Q z w (j, n - j) := pos_on_level hcbar_pos hn1 (r := j) hjn
        have p_cbs : 0 < equil Q z w (rStar_n, n - rStar_n) :=
          pos_on_level hcbar_pos hn1 (r := rStar_n) (rStarLower_le (equil Q z w) δ₁ n)
        have hConc_cb := (isLogConcaveLevel_equil_iff hz hw).mpr (hConc n hn)
        have h1_cb := (isLogConcaveLevel_def.mp hConc_cb).1 j rStar_n hlt_n
          (rStarLower_le (equil Q z w) δ₁ n)
        have hdiv_cb : equil Q z w (j, n + 1 - j) / equil Q z w (j, n - j) ≤
            equil Q z w (rStar_n, n + 1 - rStar_n) / equil Q z w (rStar_n, n - rStar_n) := by
          rw [div_le_div_iff₀ p_cbj p_cbs]; linarith
        have hsm := hSmall n hn
        rw [show n - rStar_n + 1 = n + 1 - rStar_n by
          have := rStarLower_le (equil Q z w) δ₁ n; omega] at hsm
        rw [ej]
        exact ((div_le_div_of_nonneg_right hlej p_cbj.le).trans hdiv_cb).trans hsm
      · have hexpj : Real.exp (-δ₁ * (n : ℝ)) ≤ ĉ (j, n - j) :=
          hExp n hn j (by omega) (by omega)
        by_cases hlt_s : j < rStar'
        · have e_s := chat_level_i (Q := Q) (z := z) (w := w) (δ₁ := δ₁) (M := M) hn
            (r := j) (by omega) hlt_s
          have hlt_e := lt_exp_of_lt_rStarLower hlt_s
          dsimp only [ĉ]; rw [e_s]
          exact (div_le_div_of_nonneg_right hlt_e.le pj.le).trans (hexp_step hexpj pj)
        · have hint := chat_level_ii_int (Q := Q) (z := z) (w := w) (δ₁ := δ₁) (M := M) hn
            (r := j) (by omega) hjn (by omega) (by omega)
          dsimp only [ĉ]; rw [hint, div_le_iff₀ pj]
          refine max_le ?_ ((div_le_iff₀ pj).mp (hexp_step hexpj pj))
          have hprev := ihr (by omega)
          have p_prev : 0 < ĉ (r, n - r) := pos_on_level hpos hn1 (r := r) (by omega)
          have he1 : j - 1 = r := by omega
          have he2 : n + 2 - j = n + 1 - r := by omega
          have he3 : n + 1 - j = n - r := by omega
          rw [he1, he2, he3]
          have hmul : ĉ (r, n + 1 - r) * (ĉ (j, n - j) / ĉ (r, n - r)) =
              (ĉ (r, n + 1 - r) / ĉ (r, n - r)) * ĉ (j, n - j) := by ring
          rw [hmul]
          exact mul_le_mul_of_nonneg_right hprev pj.le
  let R' := rMaxRight ĉ (n + 1)
  have hR'_step := (hLC n hn).rMaxRight_step hpos hn1
  have pR : 0 < ĉ (R, n - R) := pos_on_level hpos hn1 (r := R) hR_le
  have hMaxRatio : ĉ (R', n + 1 - R') ≤ Real.exp (-ε) * ĉ (R, n - R) := by
    have hV_R : ĉ (R, n + 1 - R) ≤ Real.exp (-ε) * ĉ (R, n - R) :=
      (div_le_iff₀ pR).mp (hVert R le_rfl)
    have hR'_cases : R' = R ∨ R' = R + 1 := by
      have hlo : R ≤ R' := hR'_step.1
      have hhi : R' ≤ R + 1 := hR'_step.2
      omega
    rcases hR'_cases with hEq | hSucc
    · simpa [hEq] using hV_R
    · have hR'_val : R' = R + 1 := hSucc
      rw [hR'_val]
      have hexpR : Real.exp (-δ₁ * (n : ℝ)) ≤ ĉ (R, n - R) :=
        hExp n hn R (hR_eq ▸ rStarLower_le_rMaxRight (hSuper n hn)) (hR_eq ▸ le_rfl)
      by_cases hgt : max (rMaxRight (equil Q z w) n) rStar' < R + 1
      · have h_iii := chat_level_iii (Q := Q) (z := z) (w := w) (δ₁ := δ₁) (M := M) hn
          (r := R + 1) (by omega) hgt
        simp only [show R + 1 - 1 = R by omega, show n + 2 - (R + 1) = n + 1 - R by omega] at h_iii
        have pR_s : 0 < ĉ (R, n + 1 - R) := pos_on_level hpos (by omega) (r := R) (by omega)
        dsimp only [ĉ]; rw [h_iii]
        exact (mul_le_of_le_one_right pR_s.le (min_le_right _ 1)).trans hV_R
      · have hle_max : R + 1 ≤ max (rMaxRight (equil Q z w) n) rStar' := not_lt.mp hgt
        have hRm'_eq : rMaxRight (equil Q z w) (n + 1) = R + 1 := by
          rw [hRm (n + 1) (by omega)]; exact hR'_val
        have hrStar_le' : rStar' ≤ rMaxRight (equil Q z w) (n + 1) :=
          rStarLower_le_rMaxRight (hSuper (n + 1) (by omega))
        have hrStar_eq : R + 1 = rStar' := by
          have h1 : rMaxRight (equil Q z w) n = R := hR_eq.symm
          have h2 : rStar' ≤ R + 1 := hRm'_eq ▸ hrStar_le'
          omega
        by_cases hbd : R + 1 = 0 ∨ n + 1 - (R + 1) = 0
        · dsimp only [ĉ]
          rw [chat_level_ii_bdry hn (by omega) hrStar_eq.symm.le hle_max hbd]
          exact (div_le_iff₀ pR).mp (hexp_step hexpR pR)
        · dsimp only [ĉ]
          rw [chat_level_ii_int hn (by omega) (by omega) hrStar_eq.symm.le hle_max]
          refine max_le ?_ ((div_le_iff₀ pR).mp (hexp_step hexpR pR))
          simp only [show R + 1 - 1 = R by omega, show n + 2 - (R + 1) = n + 1 - R by omega,
            show n + 1 - (R + 1) = n - R by omega]
          have pR_s : 0 < ĉ (R, n + 1 - R) := pos_on_level hpos (by omega) (r := R) (by omega)
          have hle1 : ĉ (R + 1, n - (R + 1)) / ĉ (R, n - R) ≤ 1 :=
            (div_le_one pR).mpr (le_at_rMaxRight ĉ (by omega))
          exact (mul_le_of_le_one_right pR_s.le hle1).trans hV_R
  -- Step 3: diagonal ratio bound `ĉ (r + 1, n - r) ≤ exp (-ε) * ĉ (r, n - r)` for `R < r ≤ n`
  have hDiag : ∀ r : ℕ, R < r → r ≤ n → ĉ (r + 1, n - r) ≤ Real.exp (-ε) * ĉ (r, n - r) := by
    intro r hgt hrn
    have h2_ch := (isLogConcaveLevel_def.mp (hLC n hn)).2 R r hgt hrn
    have pr : 0 < ĉ (r, n - r) := pos_on_level hpos hn1 (r := r) hrn
    have hR1_le : ĉ (R + 1, n - R) ≤ ĉ (R', n + 1 - R') := by
      simpa [show n + 1 - (R + 1) = n - R by omega] using
        le_at_rMaxRight ĉ (n := n + 1) (k := R + 1) (by omega)
    have hR1_exp : ĉ (R + 1, n - R) ≤ Real.exp (-ε) * ĉ (R, n - R) := hR1_le.trans hMaxRatio
    have hmul := mul_le_mul_of_nonneg_right hR1_exp pr.le
    have : ĉ (r + 1, n - r) * ĉ (R, n - R) ≤ Real.exp (-ε) * ĉ (r, n - r) * ĉ (R, n - R) := by
      linarith
    exact le_of_mul_le_mul_right this pR
  -- Step 4: partition of level sums and assembly
  let factor := ((R - L + 2 : ℕ) : ℝ) / ((R - L + 1 : ℕ) : ℝ)
  have hden_pos : (0 : ℝ) < ((R - L + 1 : ℕ) : ℝ) := by positivity
  have hfac_ge1 : 1 ≤ factor := (one_le_div hden_pos).mpr (by exact_mod_cast (by omega))
  have hsum_eq : ∀ m : ℕ, ∑ p ∈ omegaEq m, equil ĉ 1 1 p =
      ∑ r ∈ Finset.range (m + 1), ĉ (r, m - r) := by
    intro m
    rw [sum_omegaEq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [equil_apply, one_pow, one_mul]
  rw [levelSumRatio_def, show n + 1 - 1 = n by omega, hsum_eq (n + 1), hsum_eq n]
  have hden_sum_pos : 0 < ∑ r ∈ Finset.range (n + 1), ĉ (r, n - r) :=
    Finset.sum_pos (fun r hr ↦ pos_on_level hpos hn1 (r := r)
      (by simp only [Finset.mem_range] at hr; omega))
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
  rw [div_le_iff₀ hden_sum_pos]
  -- Split `Finset.range (n + 2)` into `range L`, `Icc L (R + 1)`, and `Icc (R + 2) (n + 1)`
  have hsplit_num : ∑ j ∈ Finset.range (n + 2), ĉ (j, n + 1 - j) =
      (∑ j ∈ Finset.range L, ĉ (j, n + 1 - j)) +
      (∑ j ∈ Finset.Icc L (R + 1), ĉ (j, n + 1 - j)) +
      (∑ j ∈ Finset.Icc (R + 2) (n + 1), ĉ (j, n + 1 - j)) := by
    have h12 : Disjoint (Finset.range L) (Finset.Icc L (R + 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Icc] at hx1 hx2; omega
    have h123 : Disjoint (Finset.range L ∪ Finset.Icc L (R + 1)) (Finset.Icc (R + 2) (n + 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc] at hx1 hx2; omega
    have hunion : Finset.range (n + 2) =
        (Finset.range L ∪ Finset.Icc L (R + 1)) ∪ Finset.Icc (R + 2) (n + 1) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    rw [hunion, Finset.sum_union h123, Finset.sum_union h12]
  have hsplit_den : ∑ r ∈ Finset.range (n + 1), ĉ (r, n - r) =
      (∑ r ∈ Finset.range L, ĉ (r, n - r)) +
      (∑ r ∈ Finset.Icc L R, ĉ (r, n - r)) +
      (∑ r ∈ Finset.Icc (R + 1) n, ĉ (r, n - r)) := by
    have h12 : Disjoint (Finset.range L) (Finset.Icc L R) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Icc] at hx1 hx2; omega
    have h123 : Disjoint (Finset.range L ∪ Finset.Icc L R) (Finset.Icc (R + 1) n) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc] at hx1 hx2; omega
    have hunion : Finset.range (n + 1) =
        (Finset.range L ∪ Finset.Icc L R) ∪ Finset.Icc (R + 1) n := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    rw [hunion, Finset.sum_union h123, Finset.sum_union h12]
  have hB1 : ∑ j ∈ Finset.range L, ĉ (j, n + 1 - j) ≤
      (Real.exp (-ε) * factor) * ∑ r ∈ Finset.range L, ĉ (r, n - r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    simp only [Finset.mem_range] at hr
    have pr : 0 < ĉ (r, n - r) := pos_on_level hpos hn1 (r := r) (by omega)
    have hv := (div_le_iff₀ pr).mp (hVert r (by omega))
    exact hv.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (Real.exp_pos _).le hfac_ge1) pr.le)
  have hB2 : ∑ j ∈ Finset.Icc L (R + 1), ĉ (j, n + 1 - j) ≤
      (Real.exp (-ε) * factor) * ∑ r ∈ Finset.Icc L R, ĉ (r, n - r) := by
    have hplat : ∑ r ∈ Finset.Icc L R, ĉ (r, n - r) =
        ((R - L + 1 : ℕ) : ℝ) * ĉ (R, n - R) := by
      have huni_n := (hLC n hn).unimodal_self hpos hn1
      have hcongr : ∑ r ∈ Finset.Icc L R, ĉ (r, n - r) =
          ∑ _r ∈ Finset.Icc L R, ĉ (R, n - R) :=
        Finset.sum_congr rfl fun r hr ↦ by
          simp only [Finset.mem_Icc] at hr
          exact huni_n.2.2.2 r hr.1 hr.2
      rw [hcongr, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      congr 1; exact_mod_cast (show R + 1 - L = R - L + 1 by omega)
    have hupper : ∑ j ∈ Finset.Icc L (R + 1), ĉ (j, n + 1 - j) ≤
        ((R - L + 2 : ℕ) : ℝ) * ĉ (R', n + 1 - R') := by
      have hle_each : ∑ j ∈ Finset.Icc L (R + 1), ĉ (j, n + 1 - j) ≤
          ∑ _j ∈ Finset.Icc L (R + 1), ĉ (R', n + 1 - R') :=
        Finset.sum_le_sum fun j hj ↦ by
          simp only [Finset.mem_Icc] at hj
          exact le_at_rMaxRight ĉ (by omega)
      refine hle_each.trans_eq ?_
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      congr 1; exact_mod_cast (show R + 1 + 1 - L = R - L + 2 by omega)
    rw [hplat]
    calc ∑ j ∈ Finset.Icc L (R + 1), ĉ (j, n + 1 - j)
        ≤ ((R - L + 2 : ℕ) : ℝ) * (Real.exp (-ε) * ĉ (R, n - R)) :=
          hupper.trans (mul_le_mul_of_nonneg_left hMaxRatio (Nat.cast_nonneg _))
      _ = (Real.exp (-ε) * factor) * (((R - L + 1 : ℕ) : ℝ) * ĉ (R, n - R)) := by
          dsimp only [factor]; field_simp [hden_pos.ne']
  have hB3 : ∑ j ∈ Finset.Icc (R + 2) (n + 1), ĉ (j, n + 1 - j) ≤
      (Real.exp (-ε) * factor) * ∑ r ∈ Finset.Icc (R + 1) n, ĉ (r, n - r) := by
    have hshift : ∑ j ∈ Finset.Icc (R + 2) (n + 1), ĉ (j, n + 1 - j) =
        ∑ r ∈ Finset.Icc (R + 1) n, ĉ (r + 1, n - r) := by
      refine Finset.sum_bij (fun j _ ↦ j - 1) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
        (fun r hr ↦ ⟨r + 1, ?_, by omega⟩) (fun j hj ↦ ?_)
      · simp only [Finset.mem_Icc] at hj ⊢; omega
      · simp only [Finset.mem_Icc] at hj₁ hj₂; omega
      · simp only [Finset.mem_Icc] at hr ⊢; omega
      · simp only [Finset.mem_Icc] at hj
        rw [show j - 1 + 1 = j by omega, show n - (j - 1) = n + 1 - j by omega]
    rw [hshift, Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    simp only [Finset.mem_Icc] at hr
    have pr : 0 < ĉ (r, n - r) := pos_on_level hpos hn1 (r := r) hr.2
    exact (hDiag r hr.1 hr.2).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (Real.exp_pos _).le hfac_ge1) pr.le)
  have heq_fac : Real.exp (-ε) * ((R - L + 2 : ℕ) : ℝ) / ((R - L + 1 : ℕ) : ℝ) =
      Real.exp (-ε) * factor := mul_div_assoc _ _ _
  rw [heq_fac, hsplit_num, hsplit_den]
  linarith

private lemma geom_sum_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    ∑ i ∈ Finset.range m, q ^ i ≤ 1 / (1 - q) := by
  have h1q : 0 < 1 - q := by linarith
  have hid : (1 - q) * ∑ i ∈ Finset.range m, q ^ i = 1 - q ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  rw [le_div_iff₀' h1q, hid]
  linarith [pow_nonneg hq0 m]

/-- Uniform product-sum estimate for $\hat{c}$: there exists a constant $C > 0$ depending only on
$(Q, \rho, \sigma, M, \delta_1, \varepsilon, g)$ (uniform in $z, w$ and $N$) bounding both the
upward and downward level-ratio product sums for all $(r, s) \in \Omega$. -/
theorem constructionMNEstimate {Q : ℕ × ℕ → ℝ} (ρ σ δ₁ : ℝ) {ε : ℝ} {M : ℕ} {g : ℕ → ℕ}
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hM : 1 ≤ M)
    (hConc : ∀ n ≥ M, IsLogConcaveLevel Q n)
    (hε : 0 < ε) (hεδ : ε ≤ δ₁)
    (hg : Filter.Tendsto g Filter.atTop Filter.atTop) :
    ∃ C > 0, ∀ z w : ℝ, 0 < z → 0 < w → z ≤ ρ → w ≤ σ →
      (∀ n ≥ M, HasSuperThreshold (equil Q z w) δ₁ n) →
      (∀ n > M, 0 < rStarLower (equil Q z w) δ₁ n →
        Real.exp (-δ₁) ≤
          equil Q z w (rStarLower (equil Q z w) δ₁ n, n - rStarLower (equil Q z w) δ₁ n) /
            equil Q z w (rStarLower (equil Q z w) δ₁ n - 1, n - rStarLower (equil Q z w) δ₁ n)) →
      (∀ n ≥ M,
        equil Q z w (rStarLower (equil Q z w) δ₁ n, n - rStarLower (equil Q z w) δ₁ n + 1) /
          equil Q z w (rStarLower (equil Q z w) δ₁ n, n - rStarLower (equil Q z w) δ₁ n) ≤
            Real.exp (-ε)) →
      (∀ n ≥ M,
        (g n : ℤ) ≤ (rMaxRight (equil Q z w) n : ℤ) - (rStarLower (equil Q z w) δ₁ n : ℤ)) →
      ∀ (N : ℕ) {p : ℕ × ℕ}, p ∈ Omega →
        (∑ m ∈ Finset.Icc (p.1 + p.2) N,
            ∏ n ∈ Finset.Icc (p.1 + p.2 + 1) m,
              levelSumRatio (chat Q z w δ₁ M) 1 1 n ≤ C) ∧
        (∑ m ∈ Finset.Icc 2 (p.1 + p.2),
            ∏ n ∈ Finset.Icc (m + 1) (p.1 + p.2),
              levelSumRatio (chat Q z w δ₁ M) 1 1 n ≤ C) := by
  have hexp_gt1 : 1 < Real.exp (ε / 2) := Real.one_lt_exp_iff.mpr (by linarith)
  obtain ⟨K₀, hK₀_gt⟩ := exists_nat_gt (1 / (Real.exp (ε / 2) - 1))
  have hK₀_frac : ∀ d : ℕ, K₀ ≤ d → ((d + 2 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) ≤ Real.exp (ε / 2) := by
    intro d hd
    have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    have hsub_pos : 0 < Real.exp (ε / 2) - 1 := by linarith
    have hgt : 1 / (Real.exp (ε / 2) - 1) ≤ ((d + 1 : ℕ) : ℝ) :=
      hK₀_gt.le.trans (by exact_mod_cast (by omega : K₀ ≤ d + 1))
    have hmul : 1 ≤ ((d + 1 : ℕ) : ℝ) * (Real.exp (ε / 2) - 1) :=
      (div_le_iff₀ hsub_pos).mp hgt
    rw [div_le_iff₀ hd_pos]
    push_cast at hmul ⊢
    linarith
  obtain ⟨M₁_raw, hM₁_raw⟩ := (Filter.tendsto_atTop.mp hg K₀).exists_forall_of_atTop
  let M₁ := max (M + 1) M₁_raw
  have hM₁_gt : M < M₁ := by omega
  have hM₁_g : ∀ n ≥ M₁, K₀ ≤ g n := fun n hn ↦ hM₁_raw n (le_trans (le_max_right _ _) hn)
  obtain ⟨M₂_raw, hM₂_raw⟩ := (Filter.tendsto_atTop.mp hg (K₀ + M₁)).exists_forall_of_atTop
  let M₂ := max (M₁ + 1) M₂_raw
  have hM₂_gt : M₁ < M₂ := by omega
  have hM₂_g : K₀ + M₁ ≤ g M₂ := hM₂_raw M₂ (le_max_right _ _)
  let R_mass := max (max ρ σ) 1
  let smallBound : ℕ → ℝ := fun k ↦
    if 2 ≤ k then R_mass * (∑ q ∈ omegaEq k, Q q) / min (Q (k - 1, 0)) (Q (0, k - 1)) else 2
  let B₀ := (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ M)⟩
    (fun k ↦ max 2 (smallBound k))
  have hB₀_ge2 : 2 ≤ B₀ := by
    have hmem : 0 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ M)
    exact (le_max_left 2 (smallBound 0)).trans (Finset.le_sup' (fun k ↦ max 2 (smallBound k)) hmem)
  let A := B₀ * Real.exp (ε / 2)
  have hA_ge1 : 1 ≤ A := by nlinarith
  let q := Real.exp (-ε / 2)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let C := A ^ M₂ * (1 / (1 - q))
  have hC_pos : 0 < C := mul_pos (pow_pos (by linarith) _) (div_pos zero_lt_one (by linarith))
  refine ⟨C, hC_pos, fun z w hz hw hzρ hwσ hSuper hGrowth hSmall hWidth N p hp ↦ ?_⟩
  let cbar := equil Q z w
  let ĉ := chat Q z w δ₁ M
  obtain ⟨hpos, hLC, _, _, _, hRm, _⟩ :=
    constructionIsConcave hQ hz hw hM hConc hSuper hGrowth
  have hWidth_nat : ∀ n ≥ M, rStarLower (equil Q z w) δ₁ n + g n ≤ rMaxRight ĉ n := by
    intro n hn
    have hrm_eq : rMaxRight (equil Q z w) n = rMaxRight ĉ n := hRm n hn
    have hle := rStarLower_le_rMaxRight (hSuper n hn)
    have hw_z := hWidth n hn
    omega
  have hex_M₃ : ∃ M₃ : ℕ, M₁ ≤ M₃ ∧ M₃ ≤ M₂ ∧ K₀ ≤ rMaxRight ĉ M₃ - rMaxLeft ĉ M₃ := by
    let S := (Finset.Icc M₁ M₂).filter (fun n ↦ rMaxLeft ĉ n ≤ rStarLower (equil Q z w) δ₁ n)
    by_cases hS : S.Nonempty
    · let M₃ := S.min' hS
      have hmem := Finset.mem_filter.mp (Finset.min'_mem S hS)
      have hIcc := Finset.mem_Icc.mp hmem.1
      have hw3 := hWidth_nat M₃ (by omega)
      have hg3 := hM₁_g M₃ hIcc.1
      have hle3 : rMaxLeft ĉ M₃ ≤ rStarLower (equil Q z w) δ₁ M₃ := hmem.2
      exact ⟨M₃, hIcc.1, hIcc.2, by omega⟩
    · refine ⟨M₂, hM₂_gt.le, le_rfl, ?_⟩
      have hgt_all : ∀ n ∈ Finset.Icc M₁ M₂, rStarLower (equil Q z w) δ₁ n < rMaxLeft ĉ n := by
        intro n hn_mem
        by_contra hle
        exact hS ⟨n, Finset.mem_filter.mpr ⟨hn_mem, not_lt.mp hle⟩⟩
      have hlm_le : ∀ t : ℕ, M₁ + t ≤ M₂ → rMaxLeft ĉ (M₁ + t) ≤ rMaxLeft ĉ M₁ := by
        intro t ht
        induction t with
        | zero => simp
        | succ t iht =>
          have hrec : rMaxLeft ĉ (M₁ + t + 1) ≤
              max (rStarLower (equil Q z w) δ₁ (M₁ + t + 1)) (rMaxLeft ĉ (M₁ + t)) :=
            constructionLeftMaximum hQ hz hw hM hConc hSuper hGrowth (n := M₁ + t) (by omega)
          have hstrict := hgt_all (M₁ + t + 1) (Finset.mem_Icc.mpr ⟨by omega, ht⟩)
          have hstep : rMaxLeft ĉ (M₁ + t + 1) ≤ rMaxLeft ĉ (M₁ + t) := by omega
          exact hstep.trans (iht (by omega))
      have hlm_M₂ : rMaxLeft ĉ M₂ ≤ M₁ := by
        have h1 := hlm_le (M₂ - M₁) (by omega)
        rw [show M₁ + (M₂ - M₁) = M₂ by omega] at h1
        exact h1.trans (rMaxLeft_le ĉ M₁)
      have hw2 := hWidth_nat M₂ (by omega)
      omega
  obtain ⟨M₃, hM₃_lo, hM₃_hi, hM₃_gap⟩ := hex_M₃
  have hGap_ge : ∀ n ≥ M₃, K₀ ≤ rMaxRight ĉ n - rMaxLeft ĉ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hM₃_gap
    | succ n hn ih =>
      by_cases hle : rMaxLeft ĉ (n + 1) ≤ rStarLower (equil Q z w) δ₁ (n + 1)
      · have hw_s := hWidth_nat (n + 1) (by omega)
        have hg_s := hM₁_g (n + 1) (by omega)
        omega
      · have hrec : rMaxLeft ĉ (n + 1) ≤
            max (rStarLower (equil Q z w) δ₁ (n + 1)) (rMaxLeft ĉ n) :=
          constructionLeftMaximum hQ hz hw hM hConc hSuper hGrowth (n := n) (by omega)
        have hstrict : rStarLower (equil Q z w) δ₁ (n + 1) < rMaxLeft ĉ (n + 1) := not_le.mp hle
        have hlm_step : rMaxLeft ĉ (n + 1) ≤ rMaxLeft ĉ n := by omega
        have hrm_step : rMaxRight ĉ n ≤ rMaxRight ĉ (n + 1) :=
          ((hLC n (by omega)).rMaxRight_step hpos (by omega)).1
        have := rMaxLeft_le_rMaxRight ĉ (n + 1)
        omega
  have hm_nonneg : ∀ k ≥ 2, 0 ≤ levelSumRatio ĉ 1 1 k := by
    intro k hk
    rw [levelSumRatio_def]
    refine div_nonneg (Finset.sum_nonneg fun q hq ↦ ?_) (Finset.sum_nonneg fun q hq ↦ ?_)
    · rw [mem_omegaEq_iff] at hq
      simp only [equil_apply, one_pow, one_mul]
      exact (hpos q (mem_Omega_iff.mpr (by omega))).le
    · rw [mem_omegaEq_iff] at hq
      simp only [equil_apply, one_pow, one_mul]
      exact (hpos q (mem_Omega_iff.mpr (by omega))).le
  have hm_small : ∀ k : ℕ, 2 ≤ k → k ≤ M → levelSumRatio ĉ 1 1 k ≤ B₀ := by
    intro k hk2 hkM
    have hnum_eq : ∑ q ∈ omegaEq k, equil ĉ 1 1 q = ∑ q ∈ omegaEq k, cbar q := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [mem_omegaEq_iff] at hq
      simp only [equil_apply, one_pow, one_mul]
      exact chat_of_le Q z w δ₁ (by omega)
    have hden_eq : ∑ q ∈ omegaEq (k - 1), equil ĉ 1 1 q = ∑ q ∈ omegaEq (k - 1), cbar q := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [mem_omegaEq_iff] at hq
      simp only [equil_apply, one_pow, one_mul]
      exact chat_of_le Q z w δ₁ (by omega)
    let mzw := max z w
    have hmzw_pos : 0 < mzw := hz.trans_le (le_max_left z w)
    have hmzw_le : mzw ≤ R_mass := (max_le_max hzρ hwσ).trans (le_max_left _ 1)
    have hnum_le : ∑ q ∈ omegaEq k, cbar q ≤ mzw ^ k * ∑ q ∈ omegaEq k, Q q := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq ↦ ?_
      have hq_sum : q.1 + q.2 = k := mem_omegaEq_iff.mp hq
      have hQ_pos : 0 < Q q := hQ q (mem_Omega_iff.mpr (by omega))
      dsimp only [cbar]; rw [equil_apply]
      have hz_le : z ^ q.1 ≤ mzw ^ q.1 := pow_le_pow_left₀ hz.le (le_max_left z w) q.1
      have hw_le : w ^ q.2 ≤ mzw ^ q.2 := pow_le_pow_left₀ hw.le (le_max_right z w) q.2
      have hpow : z ^ q.1 * w ^ q.2 ≤ mzw ^ k := by
        rw [← hq_sum, pow_add]
        exact mul_le_mul hz_le hw_le (pow_nonneg hw.le _) (pow_nonneg hmzw_pos.le _)
      exact mul_le_mul_of_nonneg_right hpow hQ_pos.le
    have hmin_pos : 0 < min (Q (k - 1, 0)) (Q (0, k - 1)) :=
      lt_min (hQ _ (mem_Omega_iff.mpr (by omega))) (hQ _ (mem_Omega_iff.mpr (by omega)))
    have hden_ge : mzw ^ (k - 1) * min (Q (k - 1, 0)) (Q (0, k - 1)) ≤
        ∑ q ∈ omegaEq (k - 1), cbar q := by
      have hnonneg : ∀ q ∈ omegaEq (k - 1), 0 ≤ cbar q := fun q hq ↦ by
        rw [mem_omegaEq_iff] at hq
        exact (equil_pos hQ hz hw (mem_Omega_iff.mpr (by omega))).le
      by_cases hzw : w ≤ z
      · have hm_z : mzw = z := max_eq_left hzw
        have hmem : (k - 1, 0) ∈ omegaEq (k - 1) := mem_omegaEq_iff.mpr (by omega)
        refine (?_ : _ ≤ cbar (k - 1, 0)).trans (Finset.single_le_sum hnonneg hmem)
        dsimp only [cbar]; rw [equil_apply, pow_zero, mul_one, hm_z]
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) (pow_nonneg hz.le _)
      · have hm_w : mzw = w := max_eq_right (le_of_not_ge hzw)
        have hmem : (0, k - 1) ∈ omegaEq (k - 1) := mem_omegaEq_iff.mpr (by omega)
        refine (?_ : _ ≤ cbar (0, k - 1)).trans (Finset.single_le_sum hnonneg hmem)
        dsimp only [cbar]; rw [equil_apply, pow_zero, one_mul, hm_w]
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) (pow_nonneg hw.le _)
    have hden_pos : 0 < mzw ^ (k - 1) * min (Q (k - 1, 0)) (Q (0, k - 1)) :=
      mul_pos (pow_pos hmzw_pos _) hmin_pos
    have hQ_sum_nonneg : 0 ≤ ∑ q ∈ omegaEq k, Q q := Finset.sum_nonneg fun q hq ↦ by
      rw [mem_omegaEq_iff] at hq
      exact (hQ q (mem_Omega_iff.mpr (by omega))).le
    have hratio : levelSumRatio ĉ 1 1 k ≤ smallBound k := by
      rw [levelSumRatio_def, hnum_eq, hden_eq]
      simp only [smallBound, hk2, ↓reduceIte]
      have hk_eq : k - 1 + 1 = k := by omega
      have hmid : (mzw ^ k * ∑ q ∈ omegaEq k, Q q) /
            (mzw ^ (k - 1) * min (Q (k - 1, 0)) (Q (0, k - 1))) =
          mzw * (∑ q ∈ omegaEq k, Q q) / min (Q (k - 1, 0)) (Q (0, k - 1)) := by
        have hpow_k : mzw ^ k = mzw ^ (k - 1) * mzw := by
          rw [← hk_eq, pow_succ]
          simp only [hk_eq]
        rw [hpow_k]
        have hne : mzw ^ (k - 1) ≠ 0 := pow_ne_zero _ hmzw_pos.ne'
        field_simp [hne, hmin_pos.ne']
      calc (∑ q ∈ omegaEq k, cbar q) / (∑ q ∈ omegaEq (k - 1), cbar q)
          ≤ (mzw ^ k * ∑ q ∈ omegaEq k, Q q) /
              (mzw ^ (k - 1) * min (Q (k - 1, 0)) (Q (0, k - 1))) :=
            div_le_div₀ (mul_nonneg (pow_nonneg hmzw_pos.le _) hQ_sum_nonneg) hnum_le hden_pos
              hden_ge
        _ = mzw * (∑ q ∈ omegaEq k, Q q) / min (Q (k - 1, 0)) (Q (0, k - 1)) := hmid
        _ ≤ R_mass * (∑ q ∈ omegaEq k, Q q) / min (Q (k - 1, 0)) (Q (0, k - 1)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmzw_le hQ_sum_nonneg)
              hmin_pos.le
    have hmem_k : k ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
    exact hratio.trans ((le_max_right 2 (smallBound k)).trans
      (Finset.le_sup' (fun j ↦ max 2 (smallBound j)) hmem_k))
  have hm_mid : ∀ k : ℕ, M + 1 ≤ k → k ≤ M₃ → levelSumRatio ĉ 1 1 k ≤ B₀ := by
    intro k hk_lo hk_hi
    have hbd := constructionmnBound hQ hz hw hM hConc hSuper hGrowth hεδ hSmall
      (n := k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at hbd
    let d := rMaxRight ĉ (k - 1) - rMaxLeft ĉ (k - 1)
    have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    have h2 : ((d + 2 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hd_pos]; push_cast; linarith
    have hexp_le1 : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hle2 : Real.exp (-ε) * ((d + 2 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) ≤ 2 := by
      rw [mul_div_assoc]
      nlinarith [Real.exp_pos (-ε)]
    exact (hbd.trans hle2).trans hB₀_ge2
  have hm_tail : ∀ k : ℕ, M₃ + 1 ≤ k → levelSumRatio ĉ 1 1 k ≤ q := by
    intro k hk
    have hbd := constructionmnBound hQ hz hw hM hConc hSuper hGrowth hεδ hSmall
      (n := k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at hbd
    have hgap := hGap_ge (k - 1) (by omega)
    have hfrac := hK₀_frac _ hgap
    have hmul : Real.exp (-ε) *
        (((rMaxRight ĉ (k - 1) - rMaxLeft ĉ (k - 1) + 2 : ℕ) : ℝ) /
          ((rMaxRight ĉ (k - 1) - rMaxLeft ĉ (k - 1) + 1 : ℕ) : ℝ)) ≤
        Real.exp (-ε) * Real.exp (ε / 2) :=
      mul_le_mul_of_nonneg_left hfrac (Real.exp_pos _).le
    have hexp_prod : Real.exp (-ε) * Real.exp (ε / 2) = q := by
      dsimp only [q]; rw [← Real.exp_add]; congr 1; ring
    rw [mul_div_assoc] at hbd
    exact hbd.trans (hexp_prod ▸ hmul)
  have hm_factor : ∀ k ≥ 2, levelSumRatio ĉ 1 1 k ≤ (if k ≤ M₂ then A else 1) * q := by
    intro k hk2
    by_cases hk_le : k ≤ M₂
    · simp only [hk_le, ↓reduceIte]
      have hAq : A * q = B₀ := by
        dsimp only [A, q]
        rw [mul_assoc, ← Real.exp_add, show ε / 2 + -ε / 2 = 0 by ring, Real.exp_zero, mul_one]
      rw [hAq]
      by_cases hkM : k ≤ M
      · exact hm_small k hk2 hkM
      · by_cases hkM₃ : k ≤ M₃
        · exact hm_mid k (by omega) hkM₃
        · exact (hm_tail k (by omega)).trans (hq1.le.trans (by linarith))
    · simp only [hk_le, ↓reduceIte, one_mul]
      exact hm_tail k (by omega)
  have hprod_bound : ∀ k₁ k₂ : ℕ, 2 ≤ k₁ →
      ∏ n ∈ Finset.Icc k₁ k₂, levelSumRatio ĉ 1 1 n ≤ A ^ M₂ * q ^ (Finset.Icc k₁ k₂).card := by
    intro k₁ k₂ hk₁
    have h1 : ∏ n ∈ Finset.Icc k₁ k₂, levelSumRatio ĉ 1 1 n ≤
        ∏ n ∈ Finset.Icc k₁ k₂, ((if n ≤ M₂ then A else 1) * q) := by
      have hgen : ∀ S : Finset ℕ, (∀ n ∈ S, 2 ≤ n) →
          ∏ n ∈ S, levelSumRatio ĉ 1 1 n ≤ ∏ n ∈ S, ((if n ≤ M₂ then A else 1) * q) := by
        intro S hS
        induction S using Finset.induction with
        | empty => simp
        | insert a s ha ihs =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          refine mul_le_mul (hm_factor a (hS a (Finset.mem_insert_self a s)))
            (ihs fun n hn ↦ hS n (Finset.mem_insert_of_mem hn))
            (Finset.prod_nonneg fun n hn ↦ hm_nonneg n (hS n (Finset.mem_insert_of_mem hn)))
            (mul_nonneg (by split_ifs <;> linarith) hq0)
      exact hgen (Finset.Icc k₁ k₂) fun n hn ↦ by simp only [Finset.mem_Icc] at hn; omega
    rw [Finset.prod_mul_distrib, Finset.prod_const] at h1
    have hA_prod : ∏ n ∈ Finset.Icc k₁ k₂, (if n ≤ M₂ then A else 1) ≤ A ^ M₂ := by
      have hsub : (Finset.Icc k₁ k₂).filter (fun n ↦ n ≤ M₂) ⊆ Finset.Icc 1 M₂ := by
        intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; omega
      have hcard : ((Finset.Icc k₁ k₂).filter (fun n ↦ n ≤ M₂)).card ≤ M₂ :=
        (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
      have heq_p : ∏ n ∈ Finset.Icc k₁ k₂, (if n ≤ M₂ then A else 1) =
          A ^ ((Finset.Icc k₁ k₂).filter (fun n ↦ n ≤ M₂)).card := by
        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc k₁ k₂) (fun n ↦ n ≤ M₂)]
        have hp1 : ∏ n ∈ (Finset.Icc k₁ k₂).filter (fun n ↦ n ≤ M₂),
            (if n ≤ M₂ then A else 1) =
            ∏ _n ∈ (Finset.Icc k₁ k₂).filter (fun n ↦ n ≤ M₂), A :=
          Finset.prod_congr rfl fun n hn ↦ by
            simp only [Finset.mem_filter] at hn; simp only [hn.2, ↓reduceIte]
        have hp2 : ∏ n ∈ (Finset.Icc k₁ k₂).filter (fun n ↦ ¬ n ≤ M₂),
            (if n ≤ M₂ then A else 1) = 1 :=
          Finset.prod_eq_one fun n hn ↦ by
            simp only [Finset.mem_filter] at hn; simp only [hn.2, ↓reduceIte]
        rw [hp1, hp2, mul_one, Finset.prod_const]
      rw [heq_p]
      exact pow_le_pow_right₀ hA_ge1 hcard
    exact h1.trans (mul_le_mul_of_nonneg_right hA_prod (pow_nonneg hq0 _))
  have hp1 : 1 ≤ p.1 + p.2 := mem_Omega_iff.mp hp
  constructor
  · -- Upward sum: `∑ m ∈ Icc (p.1 + p.2) N, ∏ n ∈ Icc (p.1 + p.2 + 1) m, m_n ≤ C`
    by_cases hN : p.1 + p.2 ≤ N
    · have hle_sum : ∑ m ∈ Finset.Icc (p.1 + p.2) N,
          ∏ n ∈ Finset.Icc (p.1 + p.2 + 1) m, levelSumRatio ĉ 1 1 n ≤
          A ^ M₂ * ∑ m ∈ Finset.Icc (p.1 + p.2) N, q ^ (m - (p.1 + p.2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm ↦ ?_
        simp only [Finset.mem_Icc] at hm
        have hcard : (Finset.Icc (p.1 + p.2 + 1) m).card = m - (p.1 + p.2) := by
          rw [Nat.card_Icc]; omega
        simpa [hcard] using hprod_bound (p.1 + p.2 + 1) m (by omega)
      have hreindex : ∑ m ∈ Finset.Icc (p.1 + p.2) N, q ^ (m - (p.1 + p.2)) =
          ∑ i ∈ Finset.range (N - (p.1 + p.2) + 1), q ^ i := by
        refine Finset.sum_bij (fun m _ ↦ m - (p.1 + p.2)) (fun m hm ↦ ?_)
          (fun m₁ hm₁ m₂ hm₂ h ↦ ?_) (fun i hi ↦ ⟨p.1 + p.2 + i, ?_, by omega⟩) (fun _ _ ↦ rfl)
        · simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
        · simp only [Finset.mem_Icc] at hm₁ hm₂; omega
        · simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
      rw [hreindex] at hle_sum
      exact hle_sum.trans (mul_le_mul_of_nonneg_left
        (geom_sum_le_inv_one_sub hq0 hq1 _) (pow_nonneg (by linarith) _))
    · rw [Finset.Icc_eq_empty hN, Finset.sum_empty]
      exact hC_pos.le
  · -- Downward sum: `∑ m ∈ Icc 2 (p.1 + p.2), ∏ n ∈ Icc (m + 1) (p.1 + p.2), m_n ≤ C`
    by_cases h2 : 2 ≤ p.1 + p.2
    · have hle_sum : ∑ m ∈ Finset.Icc 2 (p.1 + p.2),
          ∏ n ∈ Finset.Icc (m + 1) (p.1 + p.2), levelSumRatio ĉ 1 1 n ≤
          A ^ M₂ * ∑ m ∈ Finset.Icc 2 (p.1 + p.2), q ^ (p.1 + p.2 - m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm ↦ ?_
        simp only [Finset.mem_Icc] at hm
        have hcard : (Finset.Icc (m + 1) (p.1 + p.2)).card = p.1 + p.2 - m := by
          rw [Nat.card_Icc]; omega
        simpa [hcard] using hprod_bound (m + 1) (p.1 + p.2) (by omega)
      have hreindex : ∑ m ∈ Finset.Icc 2 (p.1 + p.2), q ^ (p.1 + p.2 - m) =
          ∑ i ∈ Finset.range (p.1 + p.2 - 1), q ^ i := by
        refine Finset.sum_bij (fun m _ ↦ p.1 + p.2 - m) (fun m hm ↦ ?_)
          (fun m₁ hm₁ m₂ hm₂ h ↦ ?_) (fun i hi ↦ ⟨p.1 + p.2 - i, ?_, ?_⟩) (fun _ _ ↦ rfl)
        · simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
        · simp only [Finset.mem_Icc] at hm₁ hm₂; omega
        · simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
        · simp only [Finset.mem_range] at hi; omega
      rw [hreindex] at hle_sum
      exact hle_sum.trans (mul_le_mul_of_nonneg_left
        (geom_sum_le_inv_one_sub hq0 hq1 _) (pow_nonneg (by linarith) _))
    · rw [Finset.Icc_eq_empty h2, Finset.sum_empty]
      exact hC_pos.le

/-! ### Dual Concavity and Structural Estimates for $\mathring{c}$ -/

private lemma levelSumRatio_swap (d : ℕ × ℕ → ℝ) (k : ℕ) :
    levelSumRatio (fun p ↦ d p.swap) 1 1 k = levelSumRatio d 1 1 k := by
  have hsum : ∀ m : ℕ, ∑ p ∈ omegaEq m, equil (fun q ↦ d q.swap) 1 1 p =
      ∑ p ∈ omegaEq m, equil d 1 1 p := by
    intro m
    rw [sum_omegaEq, sum_omegaEq]
    refine Finset.sum_bij (fun r _ ↦ m - r) (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ h ↦ ?_)
      (fun s hs ↦ ⟨m - s, ?_, ?_⟩) (fun r hr ↦ ?_)
    · simp only [Finset.mem_range] at hr ⊢; omega
    · simp only [Finset.mem_range] at hr₁ hr₂; omega
    · simp only [Finset.mem_range] at hs ⊢; omega
    · simp only [Finset.mem_range] at hs; omega
    · simp only [Finset.mem_range] at hr
      simp only [equil_apply, one_pow, one_mul, Prod.swap, show m - (m - r) = r by omega]
  rw [levelSumRatio_def, levelSumRatio_def, hsum k, hsum (k - 1)]

private lemma ccirc_eq_swap_chat (Q : ℕ × ℕ → ℝ) (z w δ₁ : ℝ) (M : ℕ) :
    ccirc Q z w δ₁ M = fun p ↦ chat (fun q ↦ Q q.swap) w z δ₁ M p.swap := by
  ext ⟨r, s⟩; exact ccirc_eq_chat_swap Q z w δ₁ M r s

private lemma swap_pos_of_pos {Q : ℕ × ℕ → ℝ} (hQ : ∀ p ∈ Omega, 0 < Q p) :
    ∀ p ∈ Omega, 0 < (fun q ↦ Q q.swap) p := fun p hp ↦
  hQ p.swap (mem_Omega_iff.mpr (by have := mem_Omega_iff.mp hp; simp only [Prod.swap]; omega))

private lemma swap_super_of_super {Q : ℕ × ℕ → ℝ} {z w δ₁ : ℝ} {M : ℕ}
    (hSuper : ∀ n ≥ M, HasSuperThreshold (equil Q z w) δ₁ n) :
    ∀ n ≥ M, HasSuperThreshold (equil (fun q ↦ Q q.swap) w z) δ₁ n := fun n hn ↦ by
  rw [equil_swap_eq Q z w, hasSuperThreshold_swap_iff]; exact hSuper n hn

private lemma swap_growth_of_growth {Q : ℕ × ℕ → ℝ} {z w δ₁ : ℝ} {M : ℕ}
    (hGrowth : ∀ n > M, 0 < sStarLower (equil Q z w) δ₁ n →
      Real.exp (-δ₁) ≤
        equil Q z w (n - sStarLower (equil Q z w) δ₁ n, sStarLower (equil Q z w) δ₁ n) /
          equil Q z w (n - sStarLower (equil Q z w) δ₁ n, sStarLower (equil Q z w) δ₁ n - 1)) :
    ∀ n > M, 0 < rStarLower (equil (fun q ↦ Q q.swap) w z) δ₁ n →
      Real.exp (-δ₁) ≤
        equil (fun q ↦ Q q.swap) w z
          (rStarLower (equil (fun q ↦ Q q.swap) w z) δ₁ n,
            n - rStarLower (equil (fun q ↦ Q q.swap) w z) δ₁ n) /
          equil (fun q ↦ Q q.swap) w z
            (rStarLower (equil (fun q ↦ Q q.swap) w z) δ₁ n - 1,
              n - rStarLower (equil (fun q ↦ Q q.swap) w z) δ₁ n) := by
  intro n hn hpos_s
  have hs : rStarLower (equil (fun q ↦ Q q.swap) w z) δ₁ n = sStarLower (equil Q z w) δ₁ n := by
    rw [equil_swap_eq Q z w, sStarLower_eq_rStarLower_swap]
  rw [hs] at hpos_s ⊢
  rw [equil_swap_eq Q z w]
  exact hGrowth n hn hpos_s

private lemma swap_small_of_small {Q : ℕ × ℕ → ℝ} {z w δ₁ ε : ℝ} {M : ℕ}
    (hSmall : ∀ n ≥ M,
      equil Q z w (n - sStarLower (equil Q z w) δ₁ n + 1, sStarLower (equil Q z w) δ₁ n) /
        equil Q z w (n - sStarLower (equil Q z w) δ₁ n, sStarLower (equil Q z w) δ₁ n) ≤
          Real.exp (-ε)) :
    ∀ n ≥ M,
      equil (fun q ↦ Q q.swap) w z
          (rStarLower (equil (fun q ↦ Q q.swap) w z) δ₁ n,
            n - rStarLower (equil (fun q ↦ Q q.swap) w z) δ₁ n + 1) /
        equil (fun q ↦ Q q.swap) w z
          (rStarLower (equil (fun q ↦ Q q.swap) w z) δ₁ n,
            n - rStarLower (equil (fun q ↦ Q q.swap) w z) δ₁ n) ≤
          Real.exp (-ε) := by
  intro n hn
  have hs : rStarLower (equil (fun q ↦ Q q.swap) w z) δ₁ n = sStarLower (equil Q z w) δ₁ n := by
    rw [equil_swap_eq Q z w, sStarLower_eq_rStarLower_swap]
  rw [hs, equil_swap_eq Q z w]
  exact hSmall n hn

/-- Dual concavity and structural properties of the right-hand cut-off construction $\mathring{c}$:
positivity on $\Omega$, discrete level log-concavity for $n \ge M$, one-step shift bound on
$s^*(n)$, pointwise domination by $\bar{c}^{z,w}$ (with equality for $r + s \le M$ or
$s < s^*(r + s)$), preservation of $s_m(n)$, and the exponential lower bound on
$[s^*(n), s_m(n)]$. -/
theorem constructionIsConcaveCirc {Q : ℕ × ℕ → ℝ} {z w δ₁ : ℝ} {M : ℕ}
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hz : 0 < z) (hw : 0 < w) (hM : 1 ≤ M)
    (hConc : ∀ n ≥ M, IsLogConcaveLevel Q n)
    (hSuper : ∀ n ≥ M, HasSuperThreshold (equil Q z w) δ₁ n)
    (hGrowth : ∀ n > M, 0 < sStarLower (equil Q z w) δ₁ n →
      Real.exp (-δ₁) ≤
        equil Q z w (n - sStarLower (equil Q z w) δ₁ n, sStarLower (equil Q z w) δ₁ n) /
          equil Q z w (n - sStarLower (equil Q z w) δ₁ n, sStarLower (equil Q z w) δ₁ n - 1)) :
    (∀ p ∈ Omega, 0 < ccirc Q z w δ₁ M p) ∧
    (∀ n ≥ M, IsLogConcaveLevel (ccirc Q z w δ₁ M) n) ∧
    (∀ n ≥ M, sStarLower (equil Q z w) δ₁ (n + 1) ≤ sStarLower (equil Q z w) δ₁ n + 1) ∧
    (∀ p ∈ Omega, ccirc Q z w δ₁ M p ≤ equil Q z w p) ∧
    (∀ p : ℕ × ℕ, p.1 + p.2 ≤ M ∨ p.2 < sStarLower (equil Q z w) δ₁ (p.1 + p.2) →
      ccirc Q z w δ₁ M p = equil Q z w p) ∧
    (∀ n ≥ M, sMaxRight (equil Q z w) n = sMaxRight (ccirc Q z w δ₁ M) n) ∧
    (∀ n ≥ M, ∀ s, sStarLower (equil Q z w) δ₁ n ≤ s → s ≤ sMaxRight (equil Q z w) n →
      Real.exp (-δ₁ * (n : ℝ)) ≤ ccirc Q z w δ₁ M (n - s, s)) := by
  have heq_cb := equil_swap_eq Q z w
  have hsStar : ∀ m : ℕ,
      rStarLower (equil (fun q ↦ Q q.swap) w z) δ₁ m = sStarLower (equil Q z w) δ₁ m :=
    fun m ↦ by rw [heq_cb, sStarLower_eq_rStarLower_swap]
  obtain ⟨hpos, hLC, hStep, hLe, hEq_lt, hRm, hExp⟩ :=
    constructionIsConcave (swap_pos_of_pos hQ) hw hz hM
      (fun n hn ↦ isLogConcaveLevel_swap_iff.mpr (hConc n hn))
      (swap_super_of_super hSuper) (swap_growth_of_growth hGrowth)
  have hcc_eq := ccirc_eq_swap_chat Q z w δ₁ M
  refine ⟨fun p hp ↦ ?_, fun n hn ↦ ?_, fun n hn ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_,
    fun n hn ↦ ?_, fun n hn s hlo hhi ↦ ?_⟩
  · rw [hcc_eq]
    exact hpos p.swap
      (mem_Omega_iff.mpr (by have := mem_Omega_iff.mp hp; simp only [Prod.swap]; omega))
  · rw [hcc_eq, isLogConcaveLevel_swap_iff]; exact hLC n hn
  · simpa only [hsStar] using hStep n hn
  · rw [hcc_eq]
    have hle' := hLe p.swap
      (mem_Omega_iff.mpr (by have := mem_Omega_iff.mp hp; simp only [Prod.swap]; omega))
    simpa only [heq_cb, Prod.swap_swap] using hle'
  · rw [hcc_eq]
    have hp' : p.swap.1 + p.swap.2 ≤ M ∨
        p.swap.1 < rStarLower (equil (fun q ↦ Q q.swap) w z) δ₁ (p.swap.1 + p.swap.2) := by
      simpa only [Prod.swap, show p.2 + p.1 = p.1 + p.2 by omega] using
        (by rwa [hsStar (p.1 + p.2)] : p.1 + p.2 ≤ M ∨
          p.2 < rStarLower (equil (fun q ↦ Q q.swap) w z) δ₁ (p.1 + p.2))
    have heq' := hEq_lt p.swap hp'
    simpa only [heq_cb, Prod.swap_swap] using heq'
  · rw [hcc_eq, sMaxRight_eq_rMaxRight_swap, sMaxRight_eq_rMaxRight_swap]
    have hswap : (fun p : ℕ × ℕ ↦ chat (fun q ↦ Q q.swap) w z δ₁ M p.swap.swap) =
        chat (fun q ↦ Q q.swap) w z δ₁ M := rfl
    rw [hswap, ← heq_cb]
    exact hRm n hn
  · rw [ccirc_eq_chat_swap]
    have hhi' : s ≤ rMaxRight (equil (fun q ↦ Q q.swap) w z) n := by
      rwa [heq_cb, ← sMaxRight_eq_rMaxRight_swap]
    exact hExp n hn s (by rwa [hsStar]) hhi'

/-- Dual left-maximum recursion for $\mathring{c}$:
$s^m(n + 1, \mathring{c}) \le \max(s^*(n + 1), s^m(n, \mathring{c}))$ for all $n \ge M$. -/
theorem constructionLeftMaximumCirc {Q : ℕ × ℕ → ℝ} {z w δ₁ : ℝ} {M : ℕ}
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hz : 0 < z) (hw : 0 < w) (hM : 1 ≤ M)
    (hConc : ∀ n ≥ M, IsLogConcaveLevel Q n)
    (hSuper : ∀ n ≥ M, HasSuperThreshold (equil Q z w) δ₁ n)
    (hGrowth : ∀ n > M, 0 < sStarLower (equil Q z w) δ₁ n →
      Real.exp (-δ₁) ≤
        equil Q z w (n - sStarLower (equil Q z w) δ₁ n, sStarLower (equil Q z w) δ₁ n) /
          equil Q z w (n - sStarLower (equil Q z w) δ₁ n, sStarLower (equil Q z w) δ₁ n - 1))
    {n : ℕ} (hn : M ≤ n) :
    sMaxLeft (ccirc Q z w δ₁ M) (n + 1) ≤
      max (sStarLower (equil Q z w) δ₁ (n + 1)) (sMaxLeft (ccirc Q z w δ₁ M) n) := by
  have h := constructionLeftMaximum (swap_pos_of_pos hQ) hw hz hM
    (fun m hm ↦ isLogConcaveLevel_swap_iff.mpr (hConc m hm))
    (swap_super_of_super hSuper) (swap_growth_of_growth hGrowth) hn
  have hswap : (fun p : ℕ × ℕ ↦ (ccirc Q z w δ₁ M) p.swap) =
      chat (fun q ↦ Q q.swap) w z δ₁ M := by
    ext ⟨s, r⟩; exact ccirc_eq_chat_swap Q z w δ₁ M r s
  have hsStar : rStarLower (equil (fun q ↦ Q q.swap) w z) δ₁ (n + 1) =
      sStarLower (equil Q z w) δ₁ (n + 1) := by
    rw [equil_swap_eq Q z w, sStarLower_eq_rStarLower_swap]
  rw [sMaxLeft_eq_rMaxLeft_swap, sMaxLeft_eq_rMaxLeft_swap, hswap, ← hsStar]
  exact h

/-- Dual level-sum ratio bound for $\mathring{c}$:
$m_{n+1}(\mathring{c}) \le e^{-\varepsilon} \frac{r^m(n,\mathring{c}) - r_m(n,\mathring{c}) + 2}
{r^m(n,\mathring{c}) - r_m(n,\mathring{c}) + 1}$ for all $n \ge M$. -/
theorem constructionmnBoundCirc {Q : ℕ × ℕ → ℝ} {z w δ₁ ε : ℝ} {M : ℕ}
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hz : 0 < z) (hw : 0 < w) (hM : 1 ≤ M)
    (hConc : ∀ n ≥ M, IsLogConcaveLevel Q n)
    (hSuper : ∀ n ≥ M, HasSuperThreshold (equil Q z w) δ₁ n)
    (hGrowth : ∀ n > M, 0 < sStarLower (equil Q z w) δ₁ n →
      Real.exp (-δ₁) ≤
        equil Q z w (n - sStarLower (equil Q z w) δ₁ n, sStarLower (equil Q z w) δ₁ n) /
          equil Q z w (n - sStarLower (equil Q z w) δ₁ n, sStarLower (equil Q z w) δ₁ n - 1))
    (hεδ : ε ≤ δ₁)
    (hSmall : ∀ n ≥ M,
      equil Q z w (n - sStarLower (equil Q z w) δ₁ n + 1, sStarLower (equil Q z w) δ₁ n) /
        equil Q z w (n - sStarLower (equil Q z w) δ₁ n, sStarLower (equil Q z w) δ₁ n) ≤
          Real.exp (-ε))
    {n : ℕ} (hn : M ≤ n) :
    levelSumRatio (ccirc Q z w δ₁ M) 1 1 (n + 1) ≤
      Real.exp (-ε) *
        ((rMaxRight (ccirc Q z w δ₁ M) n - rMaxLeft (ccirc Q z w δ₁ M) n + 2 : ℕ) : ℝ) /
        ((rMaxRight (ccirc Q z w δ₁ M) n - rMaxLeft (ccirc Q z w δ₁ M) n + 1 : ℕ) : ℝ) := by
  have h := constructionmnBound (swap_pos_of_pos hQ) hw hz hM
    (fun m hm ↦ isLogConcaveLevel_swap_iff.mpr (hConc m hm))
    (swap_super_of_super hSuper) (swap_growth_of_growth hGrowth)
    hεδ (swap_small_of_small hSmall) hn
  have hswap : (fun p : ℕ × ℕ ↦ (ccirc Q z w δ₁ M) p.swap) =
      chat (fun q ↦ Q q.swap) w z δ₁ M := by
    ext ⟨s, r⟩; exact ccirc_eq_chat_swap Q z w δ₁ M r s
  have hdiff : rMaxRight (chat (fun q ↦ Q q.swap) w z δ₁ M) n -
        rMaxLeft (chat (fun q ↦ Q q.swap) w z δ₁ M) n =
      rMaxRight (ccirc Q z w δ₁ M) n - rMaxLeft (ccirc Q z w δ₁ M) n := by
    rw [← hswap, ← sMaxRight_eq_rMaxRight_swap, ← sMaxLeft_eq_rMaxLeft_swap,
      sMaxRight_sub_sMaxLeft]
  rw [← hswap, levelSumRatio_swap, hswap] at h
  simpa only [hdiff] using h

/-- Dual uniform product-sum estimate for $\mathring{c}$: there exists a constant $C > 0$ depending
only on $(Q, \rho, \sigma, M, \delta_1, \varepsilon, g)$ (uniform in $z, w$ and $N$) bounding both
the upward and downward level-ratio product sums for all $(r, s) \in \Omega$. -/
theorem constructionMNEstimateCirc {Q : ℕ × ℕ → ℝ} (ρ σ δ₁ : ℝ) {ε : ℝ} {M : ℕ} {g : ℕ → ℕ}
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hM : 1 ≤ M)
    (hConc : ∀ n ≥ M, IsLogConcaveLevel Q n)
    (hε : 0 < ε) (hεδ : ε ≤ δ₁)
    (hg : Filter.Tendsto g Filter.atTop Filter.atTop) :
    ∃ C > 0, ∀ z w : ℝ, 0 < z → 0 < w → z ≤ ρ → w ≤ σ →
      (∀ n ≥ M, HasSuperThreshold (equil Q z w) δ₁ n) →
      (∀ n > M, 0 < sStarLower (equil Q z w) δ₁ n →
        Real.exp (-δ₁) ≤
          equil Q z w (n - sStarLower (equil Q z w) δ₁ n, sStarLower (equil Q z w) δ₁ n) /
            equil Q z w (n - sStarLower (equil Q z w) δ₁ n, sStarLower (equil Q z w) δ₁ n - 1)) →
      (∀ n ≥ M,
        equil Q z w (n - sStarLower (equil Q z w) δ₁ n + 1, sStarLower (equil Q z w) δ₁ n) /
          equil Q z w (n - sStarLower (equil Q z w) δ₁ n, sStarLower (equil Q z w) δ₁ n) ≤
            Real.exp (-ε)) →
      (∀ n ≥ M,
        (g n : ℤ) ≤ (sMaxRight (equil Q z w) n : ℤ) - (sStarLower (equil Q z w) δ₁ n : ℤ)) →
      ∀ (N : ℕ) {p : ℕ × ℕ}, p ∈ Omega →
        (∑ m ∈ Finset.Icc (p.1 + p.2) N,
            ∏ n ∈ Finset.Icc (p.1 + p.2 + 1) m,
              levelSumRatio (ccirc Q z w δ₁ M) 1 1 n ≤ C) ∧
        (∑ m ∈ Finset.Icc 2 (p.1 + p.2),
            ∏ n ∈ Finset.Icc (m + 1) (p.1 + p.2),
              levelSumRatio (ccirc Q z w δ₁ M) 1 1 n ≤ C) := by
  obtain ⟨C, hC_pos, hEst⟩ := constructionMNEstimate σ ρ δ₁ (swap_pos_of_pos hQ) hM
    (fun m hm ↦ isLogConcaveLevel_swap_iff.mpr (hConc m hm)) hε hεδ hg
  refine ⟨C, hC_pos, fun z w hz hw hzρ hwσ hSuper hGrowth hSmall hWidth N p hp ↦ ?_⟩
  have hWidth' : ∀ m ≥ M,
      (g m : ℤ) ≤ (rMaxRight (equil (fun q ↦ Q q.swap) w z) m : ℤ) -
        (rStarLower (equil (fun q ↦ Q q.swap) w z) δ₁ m : ℤ) := by
    intro m hm
    rw [equil_swap_eq Q z w, ← sStarLower_eq_rStarLower_swap, ← sMaxRight_eq_rMaxRight_swap]
    exact hWidth m hm
  have hswap : (fun q : ℕ × ℕ ↦ (ccirc Q z w δ₁ M) q.swap) =
      chat (fun q ↦ Q q.swap) w z δ₁ M := by
    ext ⟨s, r⟩; exact ccirc_eq_chat_swap Q z w δ₁ M r s
  have hres := hEst w z hw hz hwσ hzρ (swap_super_of_super hSuper)
    (swap_growth_of_growth hGrowth) (swap_small_of_small hSmall) hWidth' N hp
  simpa only [← hswap, levelSumRatio_swap] using hres

end Papers.arxiv_2609_29891

