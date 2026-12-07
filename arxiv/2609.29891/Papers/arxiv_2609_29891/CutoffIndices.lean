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


public import Papers.arxiv_2609_29891.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Extremal Level Indices, Log-Concavity Equivalences, and Cut-off Profiles

This module formalizes the discrete level log-concavity equivalences, threshold-crossing and
level-maximum extremal indices, unimodality lemmas, and the recursive supercritical cut-off
constructions $\hat{c}_{r,s}$ and $\mathring{c}_{r,s}$ from Section 2.4.1--2.4.2
(`Supercriticality.tex`) of Jens Scholten, *Long Time Behaviour of the Two-Component
Becker--Döring System*, `arXiv:2609.29891v2`.

## Main declarations

* `isLogConcaveLevel_iff_concavityAss`,
  `isLogConcaveLevel_iff_constructionConcave`,
  `IsLogConcaveLevel.within_succ`, `IsLogConcaveLevel.within_self`,
  `isLogConcaveLevel_swap_iff`, `isLogConcaveLevel_equil_iff`:
  equivalences between discrete level log-concavity formulations and swap/equilibrium invariance.
* `HasSuperThreshold`, `rStarLower`, `rStarUpper`,
  `rMaxRight`, `rMaxLeft`, `sStarLower`,
  `sMaxRight`, `sMaxLeft`, `rMaxLeft_le_of_step_down`:
  threshold-crossing indices $r_*(n), r^*(n), s^*(n)$ and extremal level-maximum indices
  $r^m(n), r_m(n), s_m(n), s^m(n)$, together with swap identities and unimodality properties.
* `chat`, `ccirc`, `ccirc_eq_chat_swap`: recursive level
  cut-off constructions $\hat{c}_{r,s}$ and $\mathring{c}_{r,s}$ and their coordinate-swap
  duality $\mathring{c}_{r,s}(Q, z, w) = \hat{c}_{s,r}(Q^{\mathrm{swap}}, w, z)$.

## Source correspondence

* Equivalent concavity conditions `(2.6)`, `(2.16)`, and `(2.17)`:
  `LogSobolevInequality.tex` lines 72--74 and `Supercriticality.tex` lines 31--38.
* Cut-off constructions $\hat{c}_{r,s}$ `(2.18)` and $\mathring{c}_{r,s}$ `(2.23)`, and swap
  symmetry: `Supercriticality.tex` lines 39--53, 81--101.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_29891

/-! ### Equivalent Formulations of Level Log-Concavity -/

private lemma antitone_on_le_iff_adj {n : ℕ} {f : ℕ → ℝ} :
    (∀ k r : ℕ, k < r → r ≤ n → f r ≤ f k) ↔ ∀ r : ℕ, r < n → f (r + 1) ≤ f r := by
  constructor
  · intro h r hr
    exact h r (r + 1) (Nat.lt_succ_self r) hr
  · intro h k r hkr hr
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hkr
    induction m with
    | zero => exact h k (by omega)
    | succ m ih => exact (h (k + m + 1) (by omega)).trans (ih (by omega) (by omega))

private lemma pos_on_level {d : ℕ × ℕ → ℝ} {m : ℕ} (hd : ∀ p ∈ Omega, 0 < d p) (hm : 1 ≤ m)
    {r : ℕ} (hr : r ≤ m) : 0 < d (r, m - r) :=
  hd (r, m - r) (mem_Omega_iff.mpr (by omega))

/-- For positive cluster profiles on $\Omega$ and $n \ge 1$, `IsLogConcaveLevel d n` is equivalent
to the adjacent ratio inequalities
$\frac{d_{r+1,n-r-1}}{d_{r,n-r}} \le \frac{d_{r+1,n-r}}{d_{r,n+1-r}} \le
\frac{d_{r,n-r}}{d_{r-1,n+1-r}}$. -/
theorem isLogConcaveLevel_iff_concavityAss {d : ℕ × ℕ → ℝ} {n : ℕ}
    (hd : ∀ p ∈ Omega, 0 < d p) (hn : 1 ≤ n) :
    IsLogConcaveLevel d n ↔
      (∀ r : ℕ, r < n →
        d (r + 1, n - r - 1) / d (r, n - r) ≤ d (r + 1, n - r) / d (r, n + 1 - r)) ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ n →
        d (r + 1, n - r) / d (r, n + 1 - r) ≤ d (r, n - r) / d (r - 1, n + 1 - r)) := by
  rw [isLogConcaveLevel_def]
  have h1 : (∀ k r : ℕ, k < r → r ≤ n →
      d (r, n - r) * d (k, n + 1 - k) ≤ d (r, n + 1 - r) * d (k, n - k)) ↔
      ∀ r : ℕ, r < n →
        d (r + 1, n - r - 1) / d (r, n - r) ≤ d (r + 1, n - r) / d (r, n + 1 - r) := by
    have hanti := antitone_on_le_iff_adj (n := n) (f := fun j ↦ d (j, n - j) / d (j, n + 1 - j))
    refine ⟨fun h r hr ↦ ?_, fun h k r hkr hr ↦ ?_⟩
    · have hadj : d (r + 1, n - (r + 1)) / d (r + 1, n + 1 - (r + 1)) ≤
          d (r, n - r) / d (r, n + 1 - r) := by
        refine (hanti.mp (fun i j hij hj ↦ ?_)) r hr
        have pi1 : 0 < d (i, n + 1 - i) := pos_on_level hd (by omega) (r := i) (by omega)
        have pj1 : 0 < d (j, n + 1 - j) := pos_on_level hd (by omega) (r := j) (by omega)
        rw [div_le_div_iff₀ pj1 pi1]
        linarith [h i j hij hj]
      have p1 : 0 < d (r, n - r) := pos_on_level hd hn (r := r) (by omega)
      have p2 : 0 < d (r, n + 1 - r) := pos_on_level hd (by omega) (r := r) (by omega)
      have p3 : 0 < d (r + 1, n - r) :=
        hd (r + 1, n - r) (mem_Omega_iff.mpr (by omega))
      have heq1 : n - (r + 1) = n - r - 1 := by omega
      have heq2 : n + 1 - (r + 1) = n - r := by omega
      rw [heq1, heq2, div_le_div_iff₀ p3 p2] at hadj
      rw [div_le_div_iff₀ p1 p2]
      linarith
    · have hk1 : 0 < d (k, n + 1 - k) := pos_on_level hd (by omega) (r := k) (by omega)
      have hr1 : 0 < d (r, n + 1 - r) := pos_on_level hd (by omega) (r := r) (by omega)
      have hdiv : d (r, n - r) / d (r, n + 1 - r) ≤ d (k, n - k) / d (k, n + 1 - k) := by
        refine hanti.mpr (fun j hj ↦ ?_) k r hkr hr
        have hstep := h j hj
        have q1 : 0 < d (j, n - j) := pos_on_level hd hn (r := j) (by omega)
        have q2 : 0 < d (j, n + 1 - j) := pos_on_level hd (by omega) (r := j) (by omega)
        have q3 : 0 < d (j + 1, n - j) := hd (j + 1, n - j) (mem_Omega_iff.mpr (by omega))
        have heq1 : n - (j + 1) = n - j - 1 := by omega
        have heq2 : n + 1 - (j + 1) = n - j := by omega
        rw [heq1, heq2, div_le_div_iff₀ q3 q2]
        rw [div_le_div_iff₀ q1 q2] at hstep
        linarith
      linarith [(div_le_div_iff₀ hr1 hk1).mp hdiv]
  have h2 : (∀ k r : ℕ, k < r → r ≤ n →
      d (r + 1, n - r) * d (k, n - k) ≤ d (r, n - r) * d (k + 1, n - k)) ↔
      ∀ r : ℕ, 1 ≤ r → r ≤ n →
        d (r + 1, n - r) / d (r, n + 1 - r) ≤ d (r, n - r) / d (r - 1, n + 1 - r) := by
    have hanti := antitone_on_le_iff_adj (n := n) (f := fun j ↦ d (j + 1, n - j) / d (j, n - j))
    refine ⟨fun h r hr1 hrn ↦ ?_, fun h k r hkr hr ↦ ?_⟩
    · have hadj : d (r - 1 + 1 + 1, n - (r - 1 + 1)) / d (r - 1 + 1, n - (r - 1 + 1)) ≤
          d (r - 1 + 1, n - (r - 1)) / d (r - 1, n - (r - 1)) := by
        refine hanti.mp (fun i j hij hj ↦ ?_) (r - 1) (by omega)
        have pi : 0 < d (i, n - i) := pos_on_level hd hn (r := i) (by omega)
        have pj : 0 < d (j, n - j) := pos_on_level hd hn (r := j) hj
        rw [div_le_div_iff₀ pj pi]
        linarith [h i j hij hj]
      have heq0 : r - 1 + 1 + 1 = r + 1 := by omega
      have heq1 : r - 1 + 1 = r := by omega
      have heq2 : n - (r - 1) = n + 1 - r := by omega
      rw [heq0, heq1, heq2] at hadj
      have p1 : 0 < d (r, n - r) := pos_on_level hd hn (r := r) hrn
      have p2 : 0 < d (r - 1, n + 1 - r) := hd (r - 1, n + 1 - r) (mem_Omega_iff.mpr (by omega))
      have p3 : 0 < d (r, n + 1 - r) := pos_on_level hd (by omega) (r := r) (by omega)
      rw [div_le_div_iff₀ p1 p2] at hadj
      rw [div_le_div_iff₀ p3 p2]
      linarith
    · have hk : 0 < d (k, n - k) := pos_on_level hd hn (r := k) (by omega)
      have hr0 : 0 < d (r, n - r) := pos_on_level hd hn (r := r) hr
      have hdiv : d (r + 1, n - r) / d (r, n - r) ≤ d (k + 1, n - k) / d (k, n - k) := by
        refine hanti.mpr (fun j hj ↦ ?_) k r hkr hr
        have hstep := h (j + 1) (by omega) (by omega)
        have heq1 : j + 1 - 1 = j := by omega
        have heq2 : n + 1 - (j + 1) = n - j := by omega
        rw [heq1, heq2] at hstep
        have q1 : 0 < d (j + 1, n - (j + 1)) := pos_on_level hd hn (r := j + 1) (by omega)
        have q2 : 0 < d (j, n - j) := pos_on_level hd hn (r := j) (by omega)
        have q3 : 0 < d (j + 1, n - j) := hd (j + 1, n - j) (mem_Omega_iff.mpr (by omega))
        rw [div_le_div_iff₀ q3 q2] at hstep
        rw [div_le_div_iff₀ q1 q2]
        linarith
      linarith [(div_le_div_iff₀ hr0 hk).mp hdiv]
  exact and_congr h1 h2

/-- For positive cluster profiles on $\Omega$ and $n \ge 1$, `IsLogConcaveLevel d n` is equivalent
to the two-sided recursive interval condition on level $n + 1$:
$d_{r-1,n+2-r}\frac{d_{r,n-r}}{d_{r-1,n+1-r}} \le d_{r,n+1-r} \le
d_{r-1,n+2-r}\frac{d_{r-1,n+1-r}}{d_{r-2,n+2-r}}$. -/
theorem isLogConcaveLevel_iff_constructionConcave {d : ℕ × ℕ → ℝ} {n : ℕ}
    (hd : ∀ p ∈ Omega, 0 < d p) (hn : 1 ≤ n) :
    IsLogConcaveLevel d n ↔
      (∀ r : ℕ, 1 ≤ r → r ≤ n →
        d (r - 1, n + 2 - r) * (d (r, n - r) / d (r - 1, n + 1 - r)) ≤ d (r, n + 1 - r)) ∧
      (∀ r : ℕ, 2 ≤ r → r ≤ n + 1 →
        d (r, n + 1 - r) ≤
          d (r - 1, n + 2 - r) * (d (r - 1, n + 1 - r) / d (r - 2, n + 2 - r))) := by
  rw [isLogConcaveLevel_iff_concavityAss hd hn]
  refine and_congr ⟨fun h r hr1 hrn ↦ ?_, fun h r hrn ↦ ?_⟩
    ⟨fun h r hr2 hrn ↦ ?_, fun h r hr1 hrn ↦ ?_⟩
  · have hstep := h (r - 1) (by omega)
    have hp : 0 < d (r - 1, n + 2 - r) := hd _ (mem_Omega_iff.mpr (by omega))
    have heq1 : r - 1 + 1 = r := by omega
    have heq2 : n - (r - 1) - 1 = n - r := by omega
    have heq3 : n - (r - 1) = n + 1 - r := by omega
    have heq4 : n + 1 - (r - 1) = n + 2 - r := by omega
    rw [heq1, heq2, heq3, heq4, le_div_iff₀ hp] at hstep
    linarith
  · have hstep := h (r + 1) (by omega) (by omega)
    have hp : 0 < d (r, n + 1 - r) := pos_on_level hd (by omega) (r := r) (by omega)
    have heq1 : r + 1 - 1 = r := by omega
    have heq2 : n + 2 - (r + 1) = n + 1 - r := by omega
    have heq3 : n - (r + 1) = n - r - 1 := by omega
    have heq4 : n + 1 - (r + 1) = n - r := by omega
    rw [heq1, heq2, heq3, heq4] at hstep
    rw [le_div_iff₀ hp]
    linarith
  · have hstep := h (r - 1) (by omega) (by omega)
    have hp : 0 < d (r - 1, n + 2 - r) := hd _ (mem_Omega_iff.mpr (by omega))
    have heq1 : r - 1 + 1 = r := by omega
    have heq2 : n - (r - 1) = n + 1 - r := by omega
    have heq3 : n + 1 - (r - 1) = n + 2 - r := by omega
    have heq4 : r - 1 - 1 = r - 2 := by omega
    rw [heq1, heq2, heq3, heq4, div_le_iff₀ hp] at hstep
    linarith
  · have hstep := h (r + 1) (by omega) (by omega)
    have hp : 0 < d (r, n + 1 - r) := pos_on_level hd (by omega) (r := r) (by omega)
    have heq1 : r + 1 - 1 = r := by omega
    have heq2 : n + 2 - (r + 1) = n + 1 - r := by omega
    have heq3 : n + 1 - (r + 1) = n - r := by omega
    have heq4 : r + 1 - 2 = r - 1 := by omega
    rw [heq1, heq2, heq3, heq4] at hstep
    rw [div_le_iff₀ hp]
    linarith

/-- Level-$n$ log-concavity implies within-level-$(n + 1)$ log-concavity
$d_{r+1,n-r} d_{k,n+1-k} \le d_{r,n+1-r} d_{k+1,n-k}$ for $0 \le k < r \le n$. -/
theorem IsLogConcaveLevel.within_succ {d : ℕ × ℕ → ℝ} {n : ℕ}
    (hConc : IsLogConcaveLevel d n) (hd : ∀ p ∈ Omega, 0 < d p) (hn : 1 ≤ n)
    {k r : ℕ} (hkr : k < r) (hr : r ≤ n) :
    d (r + 1, n - r) * d (k, n + 1 - k) ≤ d (r, n + 1 - r) * d (k + 1, n - k) := by
  obtain ⟨h1, h2⟩ := (isLogConcaveLevel_iff_concavityAss hd hn).mp hConc
  have hanti := antitone_on_le_iff_adj (n := n)
    (f := fun j ↦ d (j + 1, n - j) / d (j, n + 1 - j))
  have hdiv : d (r + 1, n - r) / d (r, n + 1 - r) ≤ d (k + 1, n - k) / d (k, n + 1 - k) := by
    refine hanti.mpr (fun j hj ↦ ?_) k r hkr hr
    have step2 := h2 (j + 1) (by omega) (by omega)
    have step1 := h1 j hj
    have heq1 : j + 1 - 1 = j := by omega
    have heq2 : n + 1 - (j + 1) = n - j := by omega
    rw [heq1, heq2] at step2
    rw [heq2]
    exact step2.trans step1
  have pr : 0 < d (r, n + 1 - r) := pos_on_level hd (by omega) (r := r) (by omega)
  have pk : 0 < d (k, n + 1 - k) := pos_on_level hd (by omega) (r := k) (by omega)
  linarith [(div_le_div_iff₀ pr pk).mp hdiv]

/-- Level-$n$ log-concavity implies within-level-$n$ log-concavity
$d_{r+1,n-r-1} d_{k,n-k} \le d_{r,n-r} d_{k+1,n-k-1}$ for $0 \le k < r < n$. -/
theorem IsLogConcaveLevel.within_self {d : ℕ × ℕ → ℝ} {n : ℕ}
    (hConc : IsLogConcaveLevel d n) (hd : ∀ p ∈ Omega, 0 < d p)
    {k r : ℕ} (hkr : k < r) (hr : r < n) :
    d (r + 1, n - r - 1) * d (k, n - k) ≤ d (r, n - r) * d (k + 1, n - k - 1) := by
  have hn : 1 ≤ n := by omega
  obtain ⟨h1, h2⟩ := (isLogConcaveLevel_iff_concavityAss hd hn).mp hConc
  have hanti := antitone_on_le_iff_adj (n := n - 1)
    (f := fun j ↦ d (j + 1, n - j - 1) / d (j, n - j))
  have hdiv : d (r + 1, n - r - 1) / d (r, n - r) ≤
      d (k + 1, n - k - 1) / d (k, n - k) := by
    refine hanti.mpr (fun j hj ↦ ?_) k r hkr (by omega)
    have step1 := h1 (j + 1) (by omega)
    have step2 := h2 (j + 1) (by omega) (by omega)
    have heq1 : j + 1 - 1 = j := by omega
    have heq2 : n + 1 - (j + 1) = n - j := by omega
    have heq3 : n - (j + 1) = n - j - 1 := by omega
    rw [heq2] at step1
    rw [heq1, heq2, heq3] at step2
    exact step1.trans step2
  have pr : 0 < d (r, n - r) := pos_on_level hd hn (r := r) (by omega)
  have pk : 0 < d (k, n - k) := pos_on_level hd hn (r := k) (by omega)
  linarith [(div_le_div_iff₀ pr pk).mp hdiv]

/-- Coordinate swap $(r, s) \mapsto (s, r)$ preserves `IsLogConcaveLevel` on every level $n$. -/
@[simp]
theorem isLogConcaveLevel_swap_iff {Q : ℕ × ℕ → ℝ} {n : ℕ} :
    IsLogConcaveLevel (fun p ↦ Q p.swap) n ↔ IsLogConcaveLevel Q n := by
  suffices ∀ D : ℕ × ℕ → ℝ, IsLogConcaveLevel D n → IsLogConcaveLevel (fun p ↦ D p.swap) n by
    exact ⟨fun h ↦ by simpa using this (fun p ↦ Q p.swap) h, this Q⟩
  intro D hD
  rw [isLogConcaveLevel_def] at hD ⊢
  refine ⟨fun k r hkr hr ↦ ?_, fun k r hkr hr ↦ ?_⟩
  · have hstep := hD.2 (n - r) (n - k) (by omega) (by omega)
    have e1 : n - k + 1 = n + 1 - k := by omega
    have e2 : n - (n - k) = k := by omega
    have e3 : n - (n - r) = r := by omega
    have e4 : n - r + 1 = n + 1 - r := by omega
    simp only [Prod.swap]
    rw [e1, e2, e3, e4] at hstep
    linarith
  · have hstep := hD.1 (n - r) (n - k) (by omega) (by omega)
    have e1 : n - (n - k) = k := by omega
    have e2 : n + 1 - (n - r) = r + 1 := by omega
    have e3 : n + 1 - (n - k) = k + 1 := by omega
    have e4 : n - (n - r) = r := by omega
    simp only [Prod.swap]
    rw [e1, e2, e3, e4] at hstep
    linarith

/-- For $z, w > 0$, the equilibrium profile $\bar{c}^{z,w}$ satisfies `IsLogConcaveLevel` on level
$n$ if and only if $Q$ does. -/
theorem isLogConcaveLevel_equil_iff {Q : ℕ × ℕ → ℝ} {z w : ℝ} {n : ℕ} (hz : 0 < z) (hw : 0 < w) :
    IsLogConcaveLevel (equil Q z w) n ↔ IsLogConcaveLevel Q n := by
  rw [isLogConcaveLevel_def, isLogConcaveLevel_def]
  refine and_congr
    ⟨fun h k r hkr hr ↦ ?_, fun h k r hkr hr ↦ ?_⟩
    ⟨fun h k r hkr hr ↦ ?_, fun h k r hkr hr ↦ ?_⟩
  · have hstep := h k r hkr hr
    simp only [equil_apply] at hstep
    have hpow : 0 < z ^ (r + k) * w ^ (2 * n + 1 - r - k) := by positivity
    have he1 : (n - r) + (n + 1 - k) = 2 * n + 1 - r - k := by omega
    have he2 : (n + 1 - r) + (n - k) = 2 * n + 1 - r - k := by omega
    have hmul : z ^ (r + k) * w ^ (2 * n + 1 - r - k) * (Q (r, n - r) * Q (k, n + 1 - k)) ≤
        z ^ (r + k) * w ^ (2 * n + 1 - r - k) * (Q (r, n + 1 - r) * Q (k, n - k)) := by
      calc z ^ (r + k) * w ^ (2 * n + 1 - r - k) * (Q (r, n - r) * Q (k, n + 1 - k))
          = (z ^ r * w ^ (n - r) * Q (r, n - r)) *
              (z ^ k * w ^ (n + 1 - k) * Q (k, n + 1 - k)) := by
            rw [← he1, pow_add, pow_add]; ring
        _ ≤ (z ^ r * w ^ (n + 1 - r) * Q (r, n + 1 - r)) *
              (z ^ k * w ^ (n - k) * Q (k, n - k)) := hstep
        _ = z ^ (r + k) * w ^ (2 * n + 1 - r - k) * (Q (r, n + 1 - r) * Q (k, n - k)) := by
            rw [← he2, pow_add, pow_add]; ring
    exact le_of_mul_le_mul_left hmul hpow
  · have hstep := h k r hkr hr
    simp only [equil_apply]
    have hpow : 0 ≤ z ^ (r + k) * w ^ (2 * n + 1 - r - k) := by positivity
    have he1 : (n - r) + (n + 1 - k) = 2 * n + 1 - r - k := by omega
    have he2 : (n + 1 - r) + (n - k) = 2 * n + 1 - r - k := by omega
    calc (z ^ r * w ^ (n - r) * Q (r, n - r)) * (z ^ k * w ^ (n + 1 - k) * Q (k, n + 1 - k))
        = z ^ (r + k) * w ^ (2 * n + 1 - r - k) * (Q (r, n - r) * Q (k, n + 1 - k)) := by
          rw [← he1, pow_add, pow_add]; ring
      _ ≤ z ^ (r + k) * w ^ (2 * n + 1 - r - k) * (Q (r, n + 1 - r) * Q (k, n - k)) :=
          mul_le_mul_of_nonneg_left hstep hpow
      _ = (z ^ r * w ^ (n + 1 - r) * Q (r, n + 1 - r)) * (z ^ k * w ^ (n - k) * Q (k, n - k)) := by
          rw [← he2, pow_add, pow_add]; ring
  · have hstep := h k r hkr hr
    simp only [equil_apply] at hstep
    have hpow : 0 < z ^ (r + k + 1) * w ^ ((n - r) + (n - k)) := by positivity
    have hmul : z ^ (r + k + 1) * w ^ ((n - r) + (n - k)) * (Q (r + 1, n - r) * Q (k, n - k)) ≤
        z ^ (r + k + 1) * w ^ ((n - r) + (n - k)) * (Q (r, n - r) * Q (k + 1, n - k)) := by
      calc z ^ (r + k + 1) * w ^ ((n - r) + (n - k)) * (Q (r + 1, n - r) * Q (k, n - k))
          = (z ^ (r + 1) * w ^ (n - r) * Q (r + 1, n - r)) *
              (z ^ k * w ^ (n - k) * Q (k, n - k)) := by
            rw [show r + k + 1 = (r + 1) + k by omega, pow_add, pow_add]; ring
        _ ≤ (z ^ r * w ^ (n - r) * Q (r, n - r)) *
              (z ^ (k + 1) * w ^ (n - k) * Q (k + 1, n - k)) := hstep
        _ = z ^ (r + k + 1) * w ^ ((n - r) + (n - k)) * (Q (r, n - r) * Q (k + 1, n - k)) := by
            rw [show r + k + 1 = r + (k + 1) by omega, pow_add, pow_add]; ring
    exact le_of_mul_le_mul_left hmul hpow
  · have hstep := h k r hkr hr
    simp only [equil_apply]
    have hpow : 0 ≤ z ^ (r + k + 1) * w ^ ((n - r) + (n - k)) := by positivity
    calc (z ^ (r + 1) * w ^ (n - r) * Q (r + 1, n - r)) * (z ^ k * w ^ (n - k) * Q (k, n - k))
        = z ^ (r + k + 1) * w ^ ((n - r) + (n - k)) * (Q (r + 1, n - r) * Q (k, n - k)) := by
          rw [show r + k + 1 = (r + 1) + k by omega, pow_add, pow_add]; ring
      _ ≤ z ^ (r + k + 1) * w ^ ((n - r) + (n - k)) * (Q (r, n - r) * Q (k + 1, n - k)) :=
          mul_le_mul_of_nonneg_left hstep hpow
      _ = (z ^ r * w ^ (n - r) * Q (r, n - r)) *
          (z ^ (k + 1) * w ^ (n - k) * Q (k + 1, n - k)) := by
          rw [show r + k + 1 = r + (k + 1) by omega, pow_add, pow_add]; ring

/-! ### Threshold-Crossing and Level-Maximum Extremal Indices -/

/-- Existence on level $n$ of a cluster index $r \le n$ above the exponential threshold
$e^{-\delta_1 n} \le d_{r,n-r}$. -/
@[expose]
def HasSuperThreshold (d : ℕ × ℕ → ℝ) (δ₁ : ℝ) (n : ℕ) : Prop :=
  ∃ r ≤ n, Real.exp (-δ₁ * (n : ℝ)) ≤ d (r, n - r)

lemma hasSuperThreshold_def {d : ℕ × ℕ → ℝ} {δ₁ : ℝ} {n : ℕ} :
    HasSuperThreshold d δ₁ n ↔ ∃ r ≤ n, Real.exp (-δ₁ * (n : ℝ)) ≤ d (r, n - r) := Iff.rfl

@[simp]
lemma hasSuperThreshold_swap_iff {d : ℕ × ℕ → ℝ} {δ₁ : ℝ} {n : ℕ} :
    HasSuperThreshold (fun p ↦ d p.swap) δ₁ n ↔ HasSuperThreshold d δ₁ n := by
  constructor
  · rintro ⟨s, hs, hle⟩
    exact ⟨n - s, by omega, by simpa [Prod.swap, show n - (n - s) = s by omega] using hle⟩
  · rintro ⟨r, hr, hle⟩
    exact ⟨n - r, by omega, by simpa [Prod.swap, show n - (n - r) = r by omega] using hle⟩

/-- Lower threshold-crossing index $r_*(n) = \min\{r \le n \mid e^{-\delta_1 n} \le d_{r,n-r}\}$,
defaulting to $0$ when no such index exists. -/
@[expose]
noncomputable def rStarLower (d : ℕ × ℕ → ℝ) (δ₁ : ℝ) (n : ℕ) : ℕ :=
  let s := @Finset.filter ℕ (fun r ↦ Real.exp (-δ₁ * (n : ℝ)) ≤ d (r, n - r))
    (Classical.decPred _) (Finset.range (n + 1))
  if h : s.Nonempty then s.min' h else 0

lemma rStarLower_def (d : ℕ × ℕ → ℝ) (δ₁ : ℝ) (n : ℕ) :
    rStarLower d δ₁ n =
      if h : (@Finset.filter ℕ (fun r ↦ Real.exp (-δ₁ * (n : ℝ)) ≤ d (r, n - r))
        (Classical.decPred _) (Finset.range (n + 1))).Nonempty then
        (@Finset.filter ℕ (fun r ↦ Real.exp (-δ₁ * (n : ℝ)) ≤ d (r, n - r))
          (Classical.decPred _) (Finset.range (n + 1))).min' h
      else 0 := rfl

/-- Upper threshold-crossing index $r^*(n) = \max\{r \le n \mid e^{-\delta_1 n} \le d_{r,n-r}\}$,
defaulting to $n$ when no such index exists. -/
@[expose]
noncomputable def rStarUpper (d : ℕ × ℕ → ℝ) (δ₁ : ℝ) (n : ℕ) : ℕ :=
  let s := @Finset.filter ℕ (fun r ↦ Real.exp (-δ₁ * (n : ℝ)) ≤ d (r, n - r))
    (Classical.decPred _) (Finset.range (n + 1))
  if h : s.Nonempty then s.max' h else n

lemma rStarUpper_def (d : ℕ × ℕ → ℝ) (δ₁ : ℝ) (n : ℕ) :
    rStarUpper d δ₁ n =
      if h : (@Finset.filter ℕ (fun r ↦ Real.exp (-δ₁ * (n : ℝ)) ≤ d (r, n - r))
        (Classical.decPred _) (Finset.range (n + 1))).Nonempty then
        (@Finset.filter ℕ (fun r ↦ Real.exp (-δ₁ * (n : ℝ)) ≤ d (r, n - r))
          (Classical.decPred _) (Finset.range (n + 1))).max' h
      else n := rfl

lemma rStarLower_le (d : ℕ × ℕ → ℝ) (δ₁ : ℝ) (n : ℕ) : rStarLower d δ₁ n ≤ n := by
  rw [rStarLower_def]
  split_ifs with h
  · have hmem := Finset.min'_mem _ h
    simp only [Finset.mem_filter, Finset.mem_range] at hmem
    omega
  · exact Nat.zero_le n

lemma rStarUpper_le (d : ℕ × ℕ → ℝ) (δ₁ : ℝ) (n : ℕ) : rStarUpper d δ₁ n ≤ n := by
  rw [rStarUpper_def]
  split_ifs with h
  · have hmem := Finset.max'_mem _ h
    simp only [Finset.mem_filter, Finset.mem_range] at hmem
    omega
  · exact le_rfl

/-- Specification of `rStarLower` when `HasSuperThreshold d δ₁ n` holds. -/
theorem rStarLower_spec {d : ℕ × ℕ → ℝ} {δ₁ : ℝ} {n : ℕ} (h : HasSuperThreshold d δ₁ n) :
    rStarLower d δ₁ n ≤ n ∧
      Real.exp (-δ₁ * (n : ℝ)) ≤ d (rStarLower d δ₁ n, n - rStarLower d δ₁ n) ∧
      ∀ r ≤ n, Real.exp (-δ₁ * (n : ℝ)) ≤ d (r, n - r) → rStarLower d δ₁ n ≤ r := by
  obtain ⟨r₀, hr₀, hge₀⟩ := h
  rw [rStarLower_def]
  split_ifs with hne
  · have hmem := Finset.min'_mem _ hne
    simp only [Finset.mem_filter, Finset.mem_range] at hmem
    exact ⟨by omega, hmem.2, fun r hr hle ↦ Finset.min'_le _ r (by
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hle⟩)⟩
  · exfalso
    exact hne ⟨r₀, by
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hge₀⟩⟩

lemma lt_exp_of_lt_rStarLower {d : ℕ × ℕ → ℝ} {δ₁ : ℝ} {n r : ℕ}
    (hr : r < rStarLower d δ₁ n) : d (r, n - r) < Real.exp (-δ₁ * (n : ℝ)) := by
  have hrn : r ≤ n := hr.le.trans (rStarLower_le d δ₁ n)
  by_contra hge
  push Not at hge
  have hST : HasSuperThreshold d δ₁ n := ⟨r, hrn, hge⟩
  exact absurd ((rStarLower_spec hST).2.2 r hrn hge) (not_le.mpr hr)

/-- Specification of `rStarUpper` when `HasSuperThreshold d δ₁ n` holds. -/
theorem rStarUpper_spec {d : ℕ × ℕ → ℝ} {δ₁ : ℝ} {n : ℕ} (h : HasSuperThreshold d δ₁ n) :
    rStarUpper d δ₁ n ≤ n ∧
      Real.exp (-δ₁ * (n : ℝ)) ≤ d (rStarUpper d δ₁ n, n - rStarUpper d δ₁ n) ∧
      ∀ r ≤ n, Real.exp (-δ₁ * (n : ℝ)) ≤ d (r, n - r) → r ≤ rStarUpper d δ₁ n := by
  obtain ⟨r₀, hr₀, hge₀⟩ := h
  rw [rStarUpper_def]
  split_ifs with hne
  · have hmem := Finset.max'_mem _ hne
    simp only [Finset.mem_filter, Finset.mem_range] at hmem
    exact ⟨by omega, hmem.2, fun r hr hle ↦ Finset.le_max' _ r (by
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hle⟩)⟩
  · exfalso
    exact hne ⟨r₀, by
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hge₀⟩⟩

/-- Symmetric lower $s$-threshold index $s^*(n) = \min\{s \le n \mid e^{-\delta_1 n} \le
d_{n-s,s}\}$, defaulting to $0$ when empty. -/
@[expose]
noncomputable def sStarLower (d : ℕ × ℕ → ℝ) (δ₁ : ℝ) (n : ℕ) : ℕ :=
  let s := @Finset.filter ℕ (fun j ↦ Real.exp (-δ₁ * (n : ℝ)) ≤ d (n - j, j))
    (Classical.decPred _) (Finset.range (n + 1))
  if h : s.Nonempty then s.min' h else 0

lemma sStarLower_def (d : ℕ × ℕ → ℝ) (δ₁ : ℝ) (n : ℕ) :
    sStarLower d δ₁ n =
      if h : (@Finset.filter ℕ (fun j ↦ Real.exp (-δ₁ * (n : ℝ)) ≤ d (n - j, j))
        (Classical.decPred _) (Finset.range (n + 1))).Nonempty then
        (@Finset.filter ℕ (fun j ↦ Real.exp (-δ₁ * (n : ℝ)) ≤ d (n - j, j))
          (Classical.decPred _) (Finset.range (n + 1))).min' h
      else 0 := rfl

/-- Exact swap identity $s^*(n, d) = r_*(n, d^{\mathrm{swap}})$. -/
@[simp]
theorem sStarLower_eq_rStarLower_swap (d : ℕ × ℕ → ℝ) (δ₁ : ℝ) (n : ℕ) :
    sStarLower d δ₁ n = rStarLower (fun p ↦ d p.swap) δ₁ n := by
  have hset : @Finset.filter ℕ (fun j ↦ Real.exp (-δ₁ * (n : ℝ)) ≤ d (n - j, j))
      (Classical.decPred _) (Finset.range (n + 1)) =
      @Finset.filter ℕ (fun r ↦ Real.exp (-δ₁ * (n : ℝ)) ≤ d (r, n - r).swap)
      (Classical.decPred _) (Finset.range (n + 1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Prod.swap]
  simp only [sStarLower_def, rStarLower_def, hset]

/-- Complementarity identity $s^*(n, d) = n - r^*(n, d)$. -/
theorem sStarLower_eq_sub_rStarUpper (d : ℕ × ℕ → ℝ) (δ₁ : ℝ) (n : ℕ) :
    sStarLower d δ₁ n = n - rStarUpper d δ₁ n := by
  rw [sStarLower_eq_rStarLower_swap]
  by_cases h : HasSuperThreshold d δ₁ n
  · have h' : HasSuperThreshold (fun p ↦ d p.swap) δ₁ n := hasSuperThreshold_swap_iff.mpr h
    obtain ⟨hs_le, hs_ge, hs_min⟩ := rStarLower_spec h'
    obtain ⟨hr_le, hr_ge, hr_max⟩ := rStarUpper_spec h
    have hle1 : rStarLower (fun p ↦ d p.swap) δ₁ n ≤ n - rStarUpper d δ₁ n := by
      refine hs_min (n - rStarUpper d δ₁ n) (by omega) ?_
      have heq : n - (n - rStarUpper d δ₁ n) = rStarUpper d δ₁ n := by omega
      simp only [Prod.swap, heq]
      exact hr_ge
    have hle2 : n - rStarLower (fun p ↦ d p.swap) δ₁ n ≤ rStarUpper d δ₁ n := by
      refine hr_max (n - rStarLower (fun p ↦ d p.swap) δ₁ n) (by omega) ?_
      have heq : n - (n - rStarLower (fun p ↦ d p.swap) δ₁ n) =
          rStarLower (fun p ↦ d p.swap) δ₁ n := by omega
      rw [heq]
      exact hs_ge
    omega
  · have hne1 : ¬ (@Finset.filter ℕ
        (fun r ↦ Real.exp (-δ₁ * (n : ℝ)) ≤ d (r, n - r).swap)
        (Classical.decPred _) (Finset.range (n + 1))).Nonempty := by
      rintro ⟨r, hr⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      exact h (hasSuperThreshold_swap_iff.mp ⟨r, by omega, hr.2⟩)
    have hne2 : ¬ (@Finset.filter ℕ
        (fun r ↦ Real.exp (-δ₁ * (n : ℝ)) ≤ d (r, n - r))
        (Classical.decPred _) (Finset.range (n + 1))).Nonempty := by
      rintro ⟨r, hr⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      exact h ⟨r, by omega, hr.2⟩
    simp only [rStarLower_def, hne1, ↓reduceDIte, rStarUpper_def, hne2, Nat.sub_self]

private lemma rMaxFilter_nonempty (d : ℕ × ℕ → ℝ) (n : ℕ) :
    (@Finset.filter ℕ (fun r ↦ ∀ k ≤ n, d (k, n - k) ≤ d (r, n - r))
      (Classical.decPred _) (Finset.range (n + 1))).Nonempty := by
  have hne : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image (Finset.range (n + 1)) (fun k ↦ d (k, n - k)) hne
  refine ⟨r, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
  exact ⟨hr, fun k hk ↦ hmax k (Finset.mem_range.mpr (by omega))⟩

/-- Rightmost level-maximum index $r^m(n, d) = \max\{r \le n \mid \forall k \le n,\;
d_{k,n-k} \le d_{r,n-r}\}$. -/
@[expose]
noncomputable def rMaxRight (d : ℕ × ℕ → ℝ) (n : ℕ) : ℕ :=
  let s := @Finset.filter ℕ (fun r ↦ ∀ k ≤ n, d (k, n - k) ≤ d (r, n - r))
    (Classical.decPred _) (Finset.range (n + 1))
  if h : s.Nonempty then s.max' h else 0

lemma rMaxRight_def (d : ℕ × ℕ → ℝ) (n : ℕ) :
    rMaxRight d n =
      if h : (@Finset.filter ℕ (fun r ↦ ∀ k ≤ n, d (k, n - k) ≤ d (r, n - r))
        (Classical.decPred _) (Finset.range (n + 1))).Nonempty then
        (@Finset.filter ℕ (fun r ↦ ∀ k ≤ n, d (k, n - k) ≤ d (r, n - r))
          (Classical.decPred _) (Finset.range (n + 1))).max' h
      else 0 := rfl

/-- Leftmost level-maximum index $r_m(n, d) = \min\{r \le n \mid \forall k \le n,\;
d_{k,n-k} \le d_{r,n-r}\}$. -/
@[expose]
noncomputable def rMaxLeft (d : ℕ × ℕ → ℝ) (n : ℕ) : ℕ :=
  let s := @Finset.filter ℕ (fun r ↦ ∀ k ≤ n, d (k, n - k) ≤ d (r, n - r))
    (Classical.decPred _) (Finset.range (n + 1))
  if h : s.Nonempty then s.min' h else 0

lemma rMaxLeft_def (d : ℕ × ℕ → ℝ) (n : ℕ) :
    rMaxLeft d n =
      if h : (@Finset.filter ℕ (fun r ↦ ∀ k ≤ n, d (k, n - k) ≤ d (r, n - r))
        (Classical.decPred _) (Finset.range (n + 1))).Nonempty then
        (@Finset.filter ℕ (fun r ↦ ∀ k ≤ n, d (k, n - k) ≤ d (r, n - r))
          (Classical.decPred _) (Finset.range (n + 1))).min' h
      else 0 := rfl

/-- Specification of the rightmost level-maximum index `rMaxRight`. -/
theorem rMaxRight_spec (d : ℕ × ℕ → ℝ) (n : ℕ) :
    rMaxRight d n ≤ n ∧
      (∀ k ≤ n, d (k, n - k) ≤ d (rMaxRight d n, n - rMaxRight d n)) ∧
      ∀ r ≤ n, (∀ k ≤ n, d (k, n - k) ≤ d (r, n - r)) → r ≤ rMaxRight d n := by
  rw [rMaxRight_def]
  split_ifs with hne
  · have hmem := Finset.max'_mem _ hne
    simp only [Finset.mem_filter, Finset.mem_range] at hmem
    exact ⟨by omega, hmem.2, fun r hr hmax ↦ Finset.le_max' _ r (by
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hmax⟩)⟩
  · exact absurd (rMaxFilter_nonempty d n) hne

/-- Specification of the leftmost level-maximum index `rMaxLeft`. -/
theorem rMaxLeft_spec (d : ℕ × ℕ → ℝ) (n : ℕ) :
    rMaxLeft d n ≤ n ∧
      (∀ k ≤ n, d (k, n - k) ≤ d (rMaxLeft d n, n - rMaxLeft d n)) ∧
      ∀ r ≤ n, (∀ k ≤ n, d (k, n - k) ≤ d (r, n - r)) → rMaxLeft d n ≤ r := by
  rw [rMaxLeft_def]
  split_ifs with hne
  · have hmem := Finset.min'_mem _ hne
    simp only [Finset.mem_filter, Finset.mem_range] at hmem
    exact ⟨by omega, hmem.2, fun r hr hmax ↦ Finset.min'_le _ r (by
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hmax⟩)⟩
  · exact absurd (rMaxFilter_nonempty d n) hne

lemma rMaxRight_le (d : ℕ × ℕ → ℝ) (n : ℕ) : rMaxRight d n ≤ n := (rMaxRight_spec d n).1
lemma rMaxLeft_le (d : ℕ × ℕ → ℝ) (n : ℕ) : rMaxLeft d n ≤ n := (rMaxLeft_spec d n).1

lemma rMaxLeft_le_rMaxRight (d : ℕ × ℕ → ℝ) (n : ℕ) : rMaxLeft d n ≤ rMaxRight d n :=
  (rMaxLeft_spec d n).2.2 _ (rMaxRight_le d n) (rMaxRight_spec d n).2.1

lemma le_at_rMaxRight (d : ℕ × ℕ → ℝ) {n k : ℕ} (hk : k ≤ n) :
    d (k, n - k) ≤ d (rMaxRight d n, n - rMaxRight d n) :=
  (rMaxRight_spec d n).2.1 k hk

lemma le_at_rMaxLeft (d : ℕ × ℕ → ℝ) {n k : ℕ} (hk : k ≤ n) :
    d (k, n - k) ≤ d (rMaxLeft d n, n - rMaxLeft d n) :=
  (rMaxLeft_spec d n).2.1 k hk

lemma at_rMaxLeft_eq_at_rMaxRight (d : ℕ × ℕ → ℝ) (n : ℕ) :
    d (rMaxLeft d n, n - rMaxLeft d n) = d (rMaxRight d n, n - rMaxRight d n) :=
  le_antisymm (le_at_rMaxRight d (rMaxLeft_le d n)) (le_at_rMaxLeft d (rMaxRight_le d n))

lemma lt_at_rMaxRight_of_gt {d : ℕ × ℕ → ℝ} {n r : ℕ} (hgt : rMaxRight d n < r) (hr : r ≤ n) :
    d (r, n - r) < d (rMaxRight d n, n - rMaxRight d n) := by
  refine lt_of_le_of_ne (le_at_rMaxRight d hr) fun heq ↦ ?_
  have hmax : ∀ k ≤ n, d (k, n - k) ≤ d (r, n - r) := fun k hk ↦ heq ▸ le_at_rMaxRight d hk
  exact absurd ((rMaxRight_spec d n).2.2 r hr hmax) (not_le.mpr hgt)

lemma lt_at_rMaxLeft_of_lt {d : ℕ × ℕ → ℝ} {n r : ℕ} (hlt : r < rMaxLeft d n) :
    d (r, n - r) < d (rMaxLeft d n, n - rMaxLeft d n) := by
  have hr : r ≤ n := hlt.le.trans (rMaxLeft_le d n)
  refine lt_of_le_of_ne (le_at_rMaxLeft d hr) fun heq ↦ ?_
  have hmax : ∀ k ≤ n, d (k, n - k) ≤ d (r, n - r) := fun k hk ↦ heq ▸ le_at_rMaxLeft d hk
  exact absurd ((rMaxLeft_spec d n).2.2 r hr hmax) (not_le.mpr hlt)

lemma rStarLower_le_rMaxRight {d : ℕ × ℕ → ℝ} {δ₁ : ℝ} {n : ℕ} (h : HasSuperThreshold d δ₁ n) :
    rStarLower d δ₁ n ≤ rMaxRight d n := by
  obtain ⟨hr_le, hr_ge, hr_min⟩ := rStarLower_spec h
  exact hr_min (rMaxRight d n) (rMaxRight_le d n) (hr_ge.trans (le_at_rMaxRight d hr_le))

private lemma sMaxFilter_eq_rMaxFilter_swap (d : ℕ × ℕ → ℝ) (n : ℕ) :
    @Finset.filter ℕ (fun s ↦ ∀ k ≤ n, d (k, n - k) ≤ d (n - s, s))
      (Classical.decPred _) (Finset.range (n + 1)) =
    @Finset.filter ℕ (fun r ↦ ∀ k ≤ n, d (k, n - k).swap ≤ d (r, n - r).swap)
      (Classical.decPred _) (Finset.range (n + 1)) := by
  ext s
  simp only [Finset.mem_filter, Finset.mem_range, Prod.swap]
  refine ⟨fun ⟨hs, hmax⟩ ↦ ⟨hs, fun k hk ↦ ?_⟩, fun ⟨hs, hmax⟩ ↦ ⟨hs, fun k hk ↦ ?_⟩⟩
  · have hstep := hmax (n - k) (by omega)
    rwa [show n - (n - k) = k by omega] at hstep
  · have hstep := hmax (n - k) (by omega)
    rwa [show n - (n - k) = k by omega] at hstep

/-- Rightmost $s$-maximum index $s_m(n, d) = \max\{s \le n \mid \forall k \le n,\;
d_{k,n-k} \le d_{n-s,s}\}$. -/
@[expose]
noncomputable def sMaxRight (d : ℕ × ℕ → ℝ) (n : ℕ) : ℕ :=
  let s := @Finset.filter ℕ (fun j ↦ ∀ k ≤ n, d (k, n - k) ≤ d (n - j, j))
    (Classical.decPred _) (Finset.range (n + 1))
  if h : s.Nonempty then s.max' h else 0

lemma sMaxRight_def (d : ℕ × ℕ → ℝ) (n : ℕ) :
    sMaxRight d n =
      if h : (@Finset.filter ℕ (fun j ↦ ∀ k ≤ n, d (k, n - k) ≤ d (n - j, j))
        (Classical.decPred _) (Finset.range (n + 1))).Nonempty then
        (@Finset.filter ℕ (fun j ↦ ∀ k ≤ n, d (k, n - k) ≤ d (n - j, j))
          (Classical.decPred _) (Finset.range (n + 1))).max' h
      else 0 := rfl

/-- Leftmost $s$-maximum index $s^m(n, d) = \min\{s \le n \mid \forall k \le n,\;
d_{k,n-k} \le d_{n-s,s}\}$. -/
@[expose]
noncomputable def sMaxLeft (d : ℕ × ℕ → ℝ) (n : ℕ) : ℕ :=
  let s := @Finset.filter ℕ (fun j ↦ ∀ k ≤ n, d (k, n - k) ≤ d (n - j, j))
    (Classical.decPred _) (Finset.range (n + 1))
  if h : s.Nonempty then s.min' h else 0

lemma sMaxLeft_def (d : ℕ × ℕ → ℝ) (n : ℕ) :
    sMaxLeft d n =
      if h : (@Finset.filter ℕ (fun j ↦ ∀ k ≤ n, d (k, n - k) ≤ d (n - j, j))
        (Classical.decPred _) (Finset.range (n + 1))).Nonempty then
        (@Finset.filter ℕ (fun j ↦ ∀ k ≤ n, d (k, n - k) ≤ d (n - j, j))
          (Classical.decPred _) (Finset.range (n + 1))).min' h
      else 0 := rfl

/-- Exact swap identity $s_m(n, d) = r^m(n, d^{\mathrm{swap}})$. -/
@[simp]
theorem sMaxRight_eq_rMaxRight_swap (d : ℕ × ℕ → ℝ) (n : ℕ) :
    sMaxRight d n = rMaxRight (fun p ↦ d p.swap) n := by
  simp only [sMaxRight_def, rMaxRight_def, sMaxFilter_eq_rMaxFilter_swap]

/-- Exact swap identity $s^m(n, d) = r_m(n, d^{\mathrm{swap}})$. -/
@[simp]
theorem sMaxLeft_eq_rMaxLeft_swap (d : ℕ × ℕ → ℝ) (n : ℕ) :
    sMaxLeft d n = rMaxLeft (fun p ↦ d p.swap) n := by
  simp only [sMaxLeft_def, rMaxLeft_def, sMaxFilter_eq_rMaxFilter_swap]

/-- Complementarity identity $s_m(n, d) = n - r_m(n, d)$. -/
theorem sMaxRight_eq_sub_rMaxLeft (d : ℕ × ℕ → ℝ) (n : ℕ) :
    sMaxRight d n = n - rMaxLeft d n := by
  rw [sMaxRight_eq_rMaxRight_swap]
  obtain ⟨hr_le, hr_max, hr_hi⟩ := rMaxRight_spec (fun p ↦ d p.swap) n
  obtain ⟨hl_le, hl_max, hl_lo⟩ := rMaxLeft_spec d n
  have h1 : rMaxRight (fun p ↦ d p.swap) n ≤ n - rMaxLeft d n := by
    suffices rMaxLeft d n ≤ n - rMaxRight (fun p ↦ d p.swap) n by omega
    refine hl_lo (n - rMaxRight (fun p ↦ d p.swap) n) (by omega) fun k hk ↦ ?_
    have hstep := hr_max (n - k) (by omega)
    simp only [Prod.swap] at hstep
    rw [show n - (n - k) = k by omega] at hstep
    rw [show n - (n - rMaxRight (fun p ↦ d p.swap) n) = rMaxRight (fun p ↦ d p.swap) n by omega]
    exact hstep
  have h2 : n - rMaxLeft d n ≤ rMaxRight (fun p ↦ d p.swap) n := by
    refine hr_hi (n - rMaxLeft d n) (by omega) fun k hk ↦ ?_
    have hstep := hl_max (n - k) (by omega)
    simp only [Prod.swap]
    rw [show n - (n - k) = k by omega] at hstep
    rw [show n - (n - rMaxLeft d n) = rMaxLeft d n by omega]
    exact hstep
  omega

/-- Complementarity identity $s^m(n, d) = n - r^m(n, d)$. -/
theorem sMaxLeft_eq_sub_rMaxRight (d : ℕ × ℕ → ℝ) (n : ℕ) :
    sMaxLeft d n = n - rMaxRight d n := by
  have h := sMaxRight_eq_sub_rMaxLeft (fun p ↦ d p.swap) n
  rw [sMaxRight_eq_rMaxRight_swap] at h
  have hswap : (fun p : ℕ × ℕ ↦ d p.swap.swap) = d := rfl
  rw [hswap] at h
  rw [sMaxLeft_eq_rMaxLeft_swap]
  have hle := rMaxLeft_le (fun p ↦ d p.swap) n
  omega

lemma sMaxRight_sub_sMaxLeft (d : ℕ × ℕ → ℝ) (n : ℕ) :
    sMaxRight d n - sMaxLeft d n = rMaxRight d n - rMaxLeft d n := by
  rw [sMaxRight_eq_sub_rMaxLeft, sMaxLeft_eq_sub_rMaxRight]
  have h1 := rMaxLeft_le_rMaxRight d n
  have h2 := rMaxRight_le d n
  omega

/-! ### Unimodality and Adjacent-Level Maximum Shifts under Log-Concavity -/

private lemma unimodal_of_within_logConcave {d : ℕ × ℕ → ℝ} {m : ℕ}
    (hd : ∀ r ≤ m, 0 < d (r, m - r))
    (hLC : ∀ k r : ℕ, k < r → r < m →
      d (r + 1, m - r - 1) * d (k, m - k) ≤ d (r, m - r) * d (k + 1, m - k - 1)) :
    (∀ k r : ℕ, k ≤ r → r ≤ rMaxRight d m → d (k, m - k) ≤ d (r, m - r)) ∧
    (∀ k r : ℕ, rMaxRight d m ≤ k → k < r → r ≤ m → d (r, m - r) < d (k, m - k)) ∧
    (∀ k r : ℕ, rMaxLeft d m ≤ k → k ≤ r → r ≤ m → d (r, m - r) ≤ d (k, m - k)) ∧
    (∀ r : ℕ, rMaxLeft d m ≤ r → r ≤ rMaxRight d m →
      d (r, m - r) = d (rMaxRight d m, m - rMaxRight d m)) := by
  have hstep_down : ∀ j k : ℕ, j < k → k ≤ m → d (j + 1, m - j - 1) ≤ d (j, m - j) →
      d (k, m - k) ≤ d (j, m - j) := by
    intro j k hjk hkm hj
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hjk
    induction t with
    | zero =>
      have e1 : j + 0 + 1 = j + 1 := by omega
      have e2 : m - (j + 1) = m - j - 1 := by omega
      rw [e1, e2]; exact hj
    | succ t ih =>
      have hprev := ih (by omega) (by omega)
      have hlc := hLC j (j + t + 1) (by omega) (by omega)
      have pj : 0 < d (j, m - j) := hd j (by omega)
      have pt : 0 < d (j + t + 1, m - (j + t + 1)) := hd (j + t + 1) (by omega)
      have hcur : d (j + (t + 1) + 1, m - (j + (t + 1) + 1)) ≤
          d (j + t + 1, m - (j + t + 1)) := by
        have e1 : j + t + 1 + 1 = j + (t + 1) + 1 := by omega
        have e2 : m - (j + t + 1) - 1 = m - (j + (t + 1) + 1) := by omega
        rw [e1, e2] at hlc
        nlinarith
      exact hcur.trans hprev
  have hstep_strict_down : ∀ j k : ℕ, j < k → k ≤ m → d (j + 1, m - j - 1) < d (j, m - j) →
      d (k, m - k) < d (j, m - j) := by
    intro j k hjk hkm hj
    have h1 : d (k, m - k) ≤ d (j + 1, m - (j + 1)) := by
      rcases eq_or_lt_of_le (show j + 1 ≤ k by omega) with rfl | hlt
      · exact le_rfl
      · have hlc := hLC j (j + 1) (by omega) (by omega)
        have pj : 0 < d (j, m - j) := hd j (by omega)
        have pj1 : 0 < d (j + 1, m - (j + 1)) := hd (j + 1) (by omega)
        have hj1 : d (j + 1 + 1, m - (j + 1) - 1) ≤ d (j + 1, m - (j + 1)) := by
          have e0 : m - j - 1 = m - (j + 1) := by omega
          rw [e0] at hlc hj
          nlinarith
        exact hstep_down (j + 1) k hlt hkm hj1
    exact h1.trans_lt (by simpa [show m - (j + 1) = m - j - 1 by omega] using hj)
  have hadj_up : ∀ j : ℕ, j < rMaxRight d m → d (j, m - j) ≤ d (j + 1, m - (j + 1)) := by
    intro j hj
    by_contra hlt
    push Not at hlt
    have hrm_le := rMaxRight_le d m
    have hcon := hstep_strict_down j (rMaxRight d m) hj hrm_le
      (by simpa [show m - j - 1 = m - (j + 1) by omega] using hlt)
    linarith [le_at_rMaxRight d (show j ≤ m by omega)]
  have h1 : ∀ k r : ℕ, k ≤ r → r ≤ rMaxRight d m → d (k, m - k) ≤ d (r, m - r) := by
    intro k r hkr hr
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hkr
    induction t with
    | zero => simp
    | succ t ih => exact (ih (by omega) (by omega)).trans (hadj_up (k + t) (by omega))
  have hadj_strict_down : ∀ j : ℕ, rMaxRight d m ≤ j → j < m →
      d (j + 1, m - (j + 1)) < d (j, m - j) := by
    intro j hge hjm
    rcases eq_or_lt_of_le hge with rfl | hgt
    · exact lt_at_rMaxRight_of_gt (Nat.lt_succ_self _) (by omega)
    · have h0 := lt_at_rMaxRight_of_gt (Nat.lt_succ_self (rMaxRight d m)) (by omega)
      have hlc := hLC (rMaxRight d m) j hgt hjm
      have p1 : 0 < d (rMaxRight d m, m - rMaxRight d m) := hd _ (by omega)
      have p2 : 0 < d (j, m - j) := hd j (by omega)
      have e1 : m - rMaxRight d m - 1 = m - (rMaxRight d m + 1) := by omega
      have e2 : m - j - 1 = m - (j + 1) := by omega
      rw [e1, e2] at hlc
      nlinarith
  have h2 : ∀ k r : ℕ, rMaxRight d m ≤ k → k < r → r ≤ m → d (r, m - r) < d (k, m - k) := by
    intro k r hgk hkr hrm
    exact hstep_strict_down k r hkr hrm
      (by simpa [show m - k - 1 = m - (k + 1) by omega] using hadj_strict_down k hgk (by omega))
  have hadj_down_left : ∀ j : ℕ, rMaxLeft d m ≤ j → j < m →
      d (j + 1, m - (j + 1)) ≤ d (j, m - j) := by
    intro j hge hjm
    by_cases hle : j < rMaxRight d m
    · have hup1 : d (rMaxLeft d m, m - rMaxLeft d m) ≤ d (j, m - j) := h1 _ j hge hle.le
      have hup2 : d (j, m - j) ≤ d (j + 1, m - (j + 1)) := hadj_up j hle
      have hup3 : d (j + 1, m - (j + 1)) ≤ d (rMaxRight d m, m - rMaxRight d m) :=
        h1 (j + 1) _ (by omega) le_rfl
      linarith [at_rMaxLeft_eq_at_rMaxRight d m]
    · exact (hadj_strict_down j (by omega) hjm).le
  have h3 : ∀ k r : ℕ, rMaxLeft d m ≤ k → k ≤ r → r ≤ m → d (r, m - r) ≤ d (k, m - k) := by
    intro k r hgk hkr hrm
    rcases eq_or_lt_of_le hkr with rfl | hlt
    · exact le_rfl
    · exact hstep_down k r hlt hrm
        (by simpa [show m - k - 1 = m - (k + 1) by omega] using hadj_down_left k hgk (by omega))
  have h4 : ∀ r : ℕ, rMaxLeft d m ≤ r → r ≤ rMaxRight d m →
      d (r, m - r) = d (rMaxRight d m, m - rMaxRight d m) := by
    intro r hlo hhi
    refine le_antisymm (le_at_rMaxRight d (hhi.trans (rMaxRight_le d m))) ?_
    rw [← at_rMaxLeft_eq_at_rMaxRight d m]
    exact h1 (rMaxLeft d m) r hlo hhi
  exact ⟨h1, h2, h3, h4⟩

/-- Unimodality on level $n + 1$ implied by `IsLogConcaveLevel d n` for $n \ge 1$. -/
theorem IsLogConcaveLevel.unimodal_succ {d : ℕ × ℕ → ℝ} {n : ℕ}
    (hConc : IsLogConcaveLevel d n) (hd : ∀ p ∈ Omega, 0 < d p) (hn : 1 ≤ n) :
    (∀ k r : ℕ, k ≤ r → r ≤ rMaxRight d (n + 1) → d (k, n + 1 - k) ≤ d (r, n + 1 - r)) ∧
    (∀ k r : ℕ, rMaxRight d (n + 1) ≤ k → k < r → r ≤ n + 1 →
      d (r, n + 1 - r) < d (k, n + 1 - k)) ∧
    (∀ k r : ℕ, rMaxLeft d (n + 1) ≤ k → k ≤ r → r ≤ n + 1 →
      d (r, n + 1 - r) ≤ d (k, n + 1 - k)) ∧
    (∀ r : ℕ, rMaxLeft d (n + 1) ≤ r → r ≤ rMaxRight d (n + 1) →
      d (r, n + 1 - r) = d (rMaxRight d (n + 1), n + 1 - rMaxRight d (n + 1))) := by
  refine unimodal_of_within_logConcave
    (fun r hr ↦ pos_on_level hd (by omega) (r := r) hr) fun k r hkr hr ↦ ?_
  have h := hConc.within_succ hd hn hkr (show r ≤ n by omega)
  have e1 : n + 1 - r - 1 = n - r := by omega
  have e2 : n + 1 - k - 1 = n - k := by omega
  rw [e1, e2]
  exact h

/-- Unimodality on level $n$ implied by `IsLogConcaveLevel d n` for $n \ge 1$. -/
theorem IsLogConcaveLevel.unimodal_self {d : ℕ × ℕ → ℝ} {n : ℕ}
    (hConc : IsLogConcaveLevel d n) (hd : ∀ p ∈ Omega, 0 < d p) (hn : 1 ≤ n) :
    (∀ k r : ℕ, k ≤ r → r ≤ rMaxRight d n → d (k, n - k) ≤ d (r, n - r)) ∧
    (∀ k r : ℕ, rMaxRight d n ≤ k → k < r → r ≤ n → d (r, n - r) < d (k, n - k)) ∧
    (∀ k r : ℕ, rMaxLeft d n ≤ k → k ≤ r → r ≤ n → d (r, n - r) ≤ d (k, n - k)) ∧
    (∀ r : ℕ, rMaxLeft d n ≤ r → r ≤ rMaxRight d n →
      d (r, n - r) = d (rMaxRight d n, n - rMaxRight d n)) :=
  unimodal_of_within_logConcave (fun r hr ↦ pos_on_level hd hn (r := r) hr)
    fun _ _ hkr hr ↦ hConc.within_self hd hkr hr

/-- Under `IsLogConcaveLevel d n`, the rightmost maximum shifts by $0$ or $+1$ between levels $n$
and $n + 1$: $r^m(n, d) \le r^m(n + 1, d) \le r^m(n, d) + 1$. -/
theorem IsLogConcaveLevel.rMaxRight_step {d : ℕ × ℕ → ℝ} {n : ℕ}
    (hConc : IsLogConcaveLevel d n) (hd : ∀ p ∈ Omega, 0 < d p) (hn : 1 ≤ n) :
    rMaxRight d n ≤ rMaxRight d (n + 1) ∧ rMaxRight d (n + 1) ≤ rMaxRight d n + 1 := by
  obtain ⟨h1, h2⟩ := (isLogConcaveLevel_iff_concavityAss hd hn).mp hConc
  have huni_n := hConc.unimodal_self hd hn
  have huni_s := hConc.unimodal_succ hd hn
  constructor
  · by_contra hlt
    push Not at hlt
    let r := rMaxRight d (n + 1)
    have hrn : r < n := lt_of_lt_of_le hlt (rMaxRight_le d n)
    have hup_n : d (r, n - r) ≤ d (r + 1, n - (r + 1)) := huni_n.1 r (r + 1) (by omega) hlt
    have hstep := h1 r hrn
    have p1 : 0 < d (r, n - r) := pos_on_level hd hn (r := r) hrn.le
    have p2 : 0 < d (r, n + 1 - r) := pos_on_level hd (by omega) (r := r) (by omega)
    have hge1 : 1 ≤ d (r + 1, n - r - 1) / d (r, n - r) :=
      (one_le_div p1).mpr (by simpa [show n - r - 1 = n - (r + 1) by omega] using hup_n)
    have hup_s : d (r, n + 1 - r) ≤ d (r + 1, n - r) :=
      (one_le_div p2).mp (hge1.trans hstep)
    have hdown_s := huni_s.2.1 r (r + 1) le_rfl (Nat.lt_succ_self r) (by omega)
    have heq : n + 1 - (r + 1) = n - r := by omega
    rw [heq] at hdown_s
    linarith
  · by_contra hgt
    push Not at hgt
    let r := rMaxRight d n + 1
    have hr1 : 1 ≤ r := by omega
    have hrn : r ≤ n := by
      have := rMaxRight_le d (n + 1)
      omega
    have hup_s : d (r, n + 1 - r) ≤ d (r + 1, n - r) := by
      simpa [show n + 1 - (r + 1) = n - r by omega] using huni_s.1 r (r + 1) (by omega) hgt
    have hstep := h2 r hr1 hrn
    have p1 : 0 < d (r, n + 1 - r) := pos_on_level hd (by omega) (r := r) (by omega)
    have p2 : 0 < d (r - 1, n + 1 - r) := hd (r - 1, n + 1 - r) (mem_Omega_iff.mpr (by omega))
    have hge1 : 1 ≤ d (r, n - r) / d (r - 1, n + 1 - r) :=
      ((one_le_div p1).mpr hup_s).trans hstep
    have hup_n : d (r - 1, n + 1 - r) ≤ d (r, n - r) := (one_le_div p2).mp hge1
    have hdown_n := huni_n.2.1 (rMaxRight d n) r (by omega) (by omega) hrn
    have heq1 : r - 1 = rMaxRight d n := by omega
    have heq2 : n + 1 - r = n - rMaxRight d n := by omega
    rw [heq1, heq2] at hup_n
    linarith

/-- Under level log-concavity, any non-increasing adjacent step bounds `rMaxLeft` from above. -/
lemma rMaxLeft_le_of_step_down {d : ℕ × ℕ → ℝ} {m r : ℕ}
    (hConc : IsLogConcaveLevel d (m - 1)) (hd : ∀ p ∈ Omega, 0 < d p) (hm : 2 ≤ m)
    (hr : r < m) (hstep : d (r + 1, m - r - 1) ≤ d (r, m - r)) :
    rMaxLeft d m ≤ r := by
  have hLC : ∀ k j : ℕ, k < j → j < m →
      d (j + 1, m - j - 1) * d (k, m - k) ≤ d (j, m - j) * d (k + 1, m - k - 1) := by
    intro k j hkj hjm
    have h := hConc.within_succ hd (by omega) hkj (show j ≤ m - 1 by omega)
    have e0 : m - 1 + 1 = m := by omega
    have e1 : m - 1 - j = m - j - 1 := by omega
    have e2 : m - 1 - k = m - k - 1 := by omega
    rw [e0, e1, e2] at h
    exact h
  by_contra hgt
  push Not at hgt
  have hrm_le : rMaxLeft d m ≤ m := rMaxLeft_le d m
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hgt
  have hdown : ∀ u : ℕ, r + u < m → d (r + 1 + u, m - (r + 1 + u)) ≤ d (r, m - r) := by
    intro u hru
    induction u with
    | zero =>
      have e1 : r + 1 + 0 = r + 1 := by omega
      have e2 : m - (r + 1) = m - r - 1 := by omega
      rw [e1, e2]; exact hstep
    | succ u ih =>
      have hprev := ih (by omega)
      have hlc := hLC r (r + 1 + u) (by omega) (by omega)
      have pr : 0 < d (r, m - r) := pos_on_level hd (by omega) (r := r) hr.le
      have pu : 0 < d (r + 1 + u, m - (r + 1 + u)) :=
        pos_on_level hd (by omega) (r := r + 1 + u) (by omega)
      have hcur : d (r + 1 + (u + 1), m - (r + 1 + (u + 1))) ≤
          d (r + 1 + u, m - (r + 1 + u)) := by
        have e1 : r + 1 + u + 1 = r + 1 + (u + 1) := by omega
        have e2 : m - (r + 1 + u) - 1 = m - (r + 1 + (u + 1)) := by omega
        rw [e1, e2] at hlc
        nlinarith
      exact hcur.trans hprev
  have hle_at := hdown t (by omega)
  rw [show r + 1 + t = rMaxLeft d m by omega] at hle_at
  linarith [lt_at_rMaxLeft_of_lt hgt]

/-! ### Cut-off Constructions $\hat{c}$ and $\mathring{c}$ and Swap Duality -/

/-- Recursive supercritical cut-off construction $\hat{c}_{r,s}$ starting from
$\hat{c}_{r,s} = \bar{c}^{z,w}_{r,s}$ on $r + s \le M$ and evolving level-by-level for
$r + s = n + 1 > M$. -/
@[expose]
noncomputable def chat (Q : ℕ × ℕ → ℝ) (z w δ₁ : ℝ) (M : ℕ) (p : ℕ × ℕ) : ℝ :=
  if p.1 + p.2 ≤ M then
    equil Q z w p
  else if p.1 < rStarLower (equil Q z w) δ₁ (p.1 + p.2 - 1 + 1) then
    equil Q z w p
  else if p.1 ≤ max (rMaxRight (equil Q z w) (p.1 + p.2 - 1))
      (rStarLower (equil Q z w) δ₁ (p.1 + p.2 - 1 + 1)) then
    if p.1 = 0 ∨ p.2 = 0 then
      Real.exp (-δ₁ * ((p.1 + p.2 - 1 + 1 : ℕ) : ℝ))
    else
      max (chat Q z w δ₁ M (p.1 - 1, p.2 + 1) *
          (chat Q z w δ₁ M (p.1, p.2 - 1) / chat Q z w δ₁ M (p.1 - 1, p.2)))
        (Real.exp (-δ₁ * ((p.1 + p.2 - 1 + 1 : ℕ) : ℝ)))
  else
    chat Q z w δ₁ M (p.1 - 1, p.2 + 1) *
      min (equil Q z w p / equil Q z w (p.1 - 1, p.2 + 1)) 1
termination_by (p.1 + p.2, p.1)
decreasing_by
  · rw [show p.1 - 1 + (p.2 + 1) = p.1 + p.2 by omega]
    exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)
  · have hp1 : 0 < p.1 := lt_of_le_of_lt (Nat.zero_le _) (not_le.mp ‹_›)
    rw [show p.1 - 1 + (p.2 + 1) = p.1 + p.2 by omega]
    exact Prod.Lex.right _ (by omega)

lemma chat_def (Q : ℕ × ℕ → ℝ) (z w δ₁ : ℝ) (M : ℕ) (p : ℕ × ℕ) :
    chat Q z w δ₁ M p =
      if p.1 + p.2 ≤ M then
        equil Q z w p
      else if p.1 < rStarLower (equil Q z w) δ₁ (p.1 + p.2 - 1 + 1) then
        equil Q z w p
      else if p.1 ≤ max (rMaxRight (equil Q z w) (p.1 + p.2 - 1))
          (rStarLower (equil Q z w) δ₁ (p.1 + p.2 - 1 + 1)) then
        if p.1 = 0 ∨ p.2 = 0 then
          Real.exp (-δ₁ * ((p.1 + p.2 - 1 + 1 : ℕ) : ℝ))
        else
          max (chat Q z w δ₁ M (p.1 - 1, p.2 + 1) *
              (chat Q z w δ₁ M (p.1, p.2 - 1) / chat Q z w δ₁ M (p.1 - 1, p.2)))
            (Real.exp (-δ₁ * ((p.1 + p.2 - 1 + 1 : ℕ) : ℝ)))
      else
        chat Q z w δ₁ M (p.1 - 1, p.2 + 1) *
          min (equil Q z w p / equil Q z w (p.1 - 1, p.2 + 1)) 1 := by
  rw [chat]

lemma chat_of_le (Q : ℕ × ℕ → ℝ) (z w δ₁ : ℝ) {M : ℕ} {p : ℕ × ℕ} (hp : p.1 + p.2 ≤ M) :
    chat Q z w δ₁ M p = equil Q z w p := by
  simp only [chat_def, hp, ↓reduceIte]

/-- Dual supercritical cut-off construction $\mathring{c}_{r,s}$ starting from
$\mathring{c}_{r,s} = \bar{c}^{z,w}_{r,s}$ on $r + s \le M$ and cutting off from the right via
$s^*(n + 1)$ and $s_m(n)$ for $r + s = n + 1 > M$. -/
@[expose]
noncomputable def ccirc (Q : ℕ × ℕ → ℝ) (z w δ₁ : ℝ) (M : ℕ) (p : ℕ × ℕ) : ℝ :=
  if p.1 + p.2 ≤ M then
    equil Q z w p
  else if p.2 < sStarLower (equil Q z w) δ₁ (p.1 + p.2 - 1 + 1) then
    equil Q z w p
  else if p.2 ≤ max (sMaxRight (equil Q z w) (p.1 + p.2 - 1))
      (sStarLower (equil Q z w) δ₁ (p.1 + p.2 - 1 + 1)) then
    if p.1 = 0 ∨ p.2 = 0 then
      Real.exp (-δ₁ * ((p.1 + p.2 - 1 + 1 : ℕ) : ℝ))
    else
      max (ccirc Q z w δ₁ M (p.1 + 1, p.2 - 1) *
          (ccirc Q z w δ₁ M (p.1 - 1, p.2) / ccirc Q z w δ₁ M (p.1, p.2 - 1)))
        (Real.exp (-δ₁ * ((p.1 + p.2 - 1 + 1 : ℕ) : ℝ)))
  else
    ccirc Q z w δ₁ M (p.1 + 1, p.2 - 1) *
      min (equil Q z w p / equil Q z w (p.1 + 1, p.2 - 1)) 1
termination_by (p.1 + p.2, p.2)
decreasing_by
  · rw [show p.1 + 1 + (p.2 - 1) = p.1 + p.2 by omega]
    exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)
  · have hp2 : 0 < p.2 := lt_of_le_of_lt (Nat.zero_le _) (not_le.mp ‹_›)
    rw [show p.1 + 1 + (p.2 - 1) = p.1 + p.2 by omega]
    exact Prod.Lex.right _ (by omega)

lemma ccirc_def (Q : ℕ × ℕ → ℝ) (z w δ₁ : ℝ) (M : ℕ) (p : ℕ × ℕ) :
    ccirc Q z w δ₁ M p =
      if p.1 + p.2 ≤ M then
        equil Q z w p
      else if p.2 < sStarLower (equil Q z w) δ₁ (p.1 + p.2 - 1 + 1) then
        equil Q z w p
      else if p.2 ≤ max (sMaxRight (equil Q z w) (p.1 + p.2 - 1))
          (sStarLower (equil Q z w) δ₁ (p.1 + p.2 - 1 + 1)) then
        if p.1 = 0 ∨ p.2 = 0 then
          Real.exp (-δ₁ * ((p.1 + p.2 - 1 + 1 : ℕ) : ℝ))
        else
          max (ccirc Q z w δ₁ M (p.1 + 1, p.2 - 1) *
              (ccirc Q z w δ₁ M (p.1 - 1, p.2) / ccirc Q z w δ₁ M (p.1, p.2 - 1)))
            (Real.exp (-δ₁ * ((p.1 + p.2 - 1 + 1 : ℕ) : ℝ)))
      else
        ccirc Q z w δ₁ M (p.1 + 1, p.2 - 1) *
          min (equil Q z w p / equil Q z w (p.1 + 1, p.2 - 1)) 1 := by
  rw [ccirc]

lemma ccirc_of_le (Q : ℕ × ℕ → ℝ) (z w δ₁ : ℝ) {M : ℕ} {p : ℕ × ℕ} (hp : p.1 + p.2 ≤ M) :
    ccirc Q z w δ₁ M p = equil Q z w p := by
  simp only [ccirc_def, hp, ↓reduceIte]

private lemma equil_swap_eq (Q : ℕ × ℕ → ℝ) (z w : ℝ) :
    equil (fun p ↦ Q p.swap) w z = fun p ↦ equil Q z w p.swap := by
  ext ⟨s, r⟩
  simp only [equil_apply, Prod.swap]
  ring

/-- Exact coordinate-swap duality between $\mathring{c}$ and $\hat{c}$:
$\mathring{c}_{r,s}(Q, z, w, \delta_1, M) = \hat{c}_{s,r}(Q^{\mathrm{swap}}, w, z, \delta_1, M)$. -/
theorem ccirc_eq_chat_swap (Q : ℕ × ℕ → ℝ) (z w δ₁ : ℝ) (M r s : ℕ) :
    ccirc Q z w δ₁ M (r, s) = chat (fun p ↦ Q p.swap) w z δ₁ M (s, r) := by
  rw [ccirc_def, chat_def]
  have hcomm : s + r = r + s := by omega
  have heq_eq : equil (fun p ↦ Q p.swap) w z = fun p ↦ equil Q z w p.swap :=
    equil_swap_eq Q z w
  have hsStar : sStarLower (equil Q z w) δ₁ (r + s - 1 + 1) =
      rStarLower (equil (fun p ↦ Q p.swap) w z) δ₁ (r + s - 1 + 1) := by
    rw [heq_eq, sStarLower_eq_rStarLower_swap]
  have hsMax : sMaxRight (equil Q z w) (r + s - 1) =
      rMaxRight (equil (fun p ↦ Q p.swap) w z) (r + s - 1) := by
    rw [heq_eq, sMaxRight_eq_rMaxRight_swap]
  simp only [hcomm, hsStar, hsMax]
  split_ifs with hM h1 h2 h3 h3'
  · simp only [equil_apply, Prod.swap]; ring
  · simp only [equil_apply, Prod.swap]; ring
  · rfl
  · exfalso; tauto
  · exfalso; tauto
  · have ih1 := ccirc_eq_chat_swap Q z w δ₁ M (r + 1) (s - 1)
    have ih2 := ccirc_eq_chat_swap Q z w δ₁ M (r - 1) s
    have ih3 := ccirc_eq_chat_swap Q z w δ₁ M r (s - 1)
    rw [ih1, ih2, ih3]
  · have ih1 := ccirc_eq_chat_swap Q z w δ₁ M (r + 1) (s - 1)
    rw [ih1, heq_eq]
    rfl
termination_by (r + s, s)
decreasing_by
  · rw [show r + 1 + (s - 1) = r + s by omega]
    exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)
  · have hs : 0 < s := lt_of_le_of_lt (Nat.zero_le _) (not_le.mp ‹_›)
    rw [show r + 1 + (s - 1) = r + s by omega]
    exact Prod.Lex.right _ (by omega)


end Papers.arxiv_2609_29891
