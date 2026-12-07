module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Tavakoli, Thinh Nguyen, Bella Bose,
   "Combinatorial Capacity Bounds for the $q$-ary Deletion Channel", arXiv:2607.19559 (v2),
   https://arxiv.org/abs/2607.19559v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19559.EntropyCorrection

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FinCases

/-!
# Closed-Form Correction Bounds and Tightened Sandwich (`arXiv:2607.19559v2`)

This module formalizes the second half of Section 4 (`\label{sec:tighter}`, *Main Results 2:
Tightening via the Entropy Correction $\Phi$*) of Hassan Tavakoli, Thinh Nguyen, and Bella Bose,
*"Combinatorial Capacity Bounds for the $q$-ary Deletion Channel"* (`arXiv:2607.19559v2`), under
standard Lean axioms on top of `Papers.arxiv_2607_19559.EntropyCorrection`:

1. **Recursive and closed-form bounds**: proves super-additivity of $u \log_2 u$ to obtain the
   Pascal-style recurrences `sumEntropyLog_rec` and `avgCorrection_rec`, deduces the closed-form
   lower bound $\Phi_{k,n} \ge \frac{2}{q} \frac{k(n-k)}{n(n-1)}$ (`avgCorrection_closed_form`),
   and derives $\Delta_n(d) \ge \frac{2d(1-d)}{q}$ (`deltaCorrection_ge_two_mul_div`).
2. **Positivity certificate and tightened sandwich**: certifies $\Delta_n(d) > 0$ via strings with
   repeated adjacent symbols (`deltaCorrection_cert_pos`), establishes the tightened capacity
   sandwiches `tightened_capacity_sandwich` and `tightened_capacity_sandwich_n2q2`, and checks a
   non-degenerate witness at $q = 3, n = 4, d = 1 / 5$ (`witness_q3_n4_correction`).

## Main declarations

* `Papers.arxiv_2607_19559.sumEntropyLog_rec`,
  `Papers.arxiv_2607_19559.avgCorrection_rec`,
  `Papers.arxiv_2607_19559.avgCorrection_closed_form`,
  `Papers.arxiv_2607_19559.deltaCorrection_ge_two_mul_div`:
  recursive and closed-form lower bounds on $\Phi_{k,n}$ and $\Delta_n(d)$.
* `Papers.arxiv_2607_19559.deltaCorrection_cert_pos`,
  `Papers.arxiv_2607_19559.tightened_capacity_sandwich`,
  `Papers.arxiv_2607_19559.tightened_capacity_sandwich_n2q2`,
  `Papers.arxiv_2607_19559.witness_q3_n4_correction`:
  positivity certificate, tightened capacity sandwiches, and $q = 3, n = 4$ witness.

## Source correspondence

Corresponds to Section 4 of
`CameraReadyDC.tex` (`arXiv:2607.19559v2`):

* `\label{lem:Phi_rec}`: `sumEntropyLog_rec`, `avgCorrection_rec`.
* `\label{thm:Phi_closed_form}`: `avgCorrection_closed_form`.
* `\label{lem:Delta_bound}`: `deltaCorrection_ge_two_mul_div`.
* `\label{lem:positivity}`: `deltaCorrection_cert_pos`.
* `\label{eq:full_sandwich1}` and $q = 2, n = 2$ specialization:
  `tightened_capacity_sandwich`, `tightened_capacity_sandwich_n2q2`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open InformationTheory PaperLib.InformationTheory

namespace Papers.arxiv_2607_19559

/-! ### 1. Recursive and closed-form bounds on $\Phi_{k,n}$ and $\Delta_n(d)$ -/

section RecursiveAndClosedFormBounds

private lemma nat_mul_logb_two_nonneg (c : ℕ) :
    0 ≤ (c : ℝ) * Real.logb 2 (c : ℝ) := by
  cases c with
  | zero => simp
  | succ m =>
    have hge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    exact mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num) hge1)

private lemma mul_logb_two_superadd {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.logb 2 a + b * Real.logb 2 b ≤ (a + b) * Real.logb 2 (a + b) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp
  have h1 : Real.logb 2 a ≤ Real.logb 2 (a + b) :=
    Real.logb_le_logb_of_le (by norm_num) ha_pos (by linarith)
  have h2 : Real.logb 2 b ≤ Real.logb 2 (a + b) :=
    Real.logb_le_logb_of_le (by norm_num) hb_pos (by linarith)
  nlinarith

private lemma list_ofFn_cons {α : Type*} {n : ℕ} (a : α) (f : Fin n → α) :
    List.ofFn (Fin.cons a f) = a :: List.ofFn f := by
  rw [List.ofFn_succ]
  simp

/-- Super-additivity recursion for `sumEntropyLog`:
$q S_{j+1, m} + q S_{j, m} \le S_{j+1, m+1}$. -/
theorem sumEntropyLog_rec (q m j : ℕ) :
    (q : ℝ) * sumEntropyLog q m (j + 1) + (q : ℝ) * sumEntropyLog q m j ≤
      sumEntropyLog q (m + 1) (j + 1) := by
  let f : ℕ → ℝ := fun c ↦ (c : ℝ) * Real.logb 2 (c : ℝ)
  have hf_super : ∀ a b : ℕ, f a + f b ≤ f (a + b) := fun a b ↦ by
    simpa [f, Nat.cast_add] using
      mul_logb_two_superadd (Nat.cast_nonneg a) (Nat.cast_nonneg b)
  let eX := Fin.consEquiv (fun _ : Fin (m + 1) ↦ Fin q)
  let eY := Fin.consEquiv (fun _ : Fin (j + 1) ↦ Fin q)
  have hLHS1 :
      (q : ℝ) * sumEntropyLog q m (j + 1) =
        ∑ s : Fin q, ∑ x' : Fin m → Fin q, ∑ p : Fin q × (Fin j → Fin q),
          f (deletionPatternCount x' (p.1 :: List.ofFn p.2)) := by
    rw [sumEntropyLog_def]
    simp_rw [← eY.sum_comp]
    have hinner : ∀ x' : Fin m → Fin q, ∀ p : Fin q × (Fin j → Fin q),
        (deletionPatternCount x' (List.ofFn (eY p)) : ℝ) *
            Real.logb 2 (deletionPatternCount x' (List.ofFn (eY p))) =
          f (deletionPatternCount x' (p.1 :: List.ofFn p.2)) := fun x' p ↦ by
      have hof : List.ofFn (eY p) = p.1 :: List.ofFn p.2 := list_ofFn_cons p.1 p.2
      simp only [f]
      rw [hof]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hLHS2 :
      (q : ℝ) * sumEntropyLog q m j =
        ∑ s : Fin q, ∑ x' : Fin m → Fin q, ∑ p : Fin q × (Fin j → Fin q),
          if s = p.1 then f (deletionPatternCount x' (List.ofFn p.2)) else 0 := by
    rw [sumEntropyLog_def]
    dsimp only [f]
    conv_rhs => rw [Finset.sum_comm]
    have hterm : ∀ x' : Fin m → Fin q,
        (∑ s : Fin q, ∑ p : Fin q × (Fin j → Fin q),
          if s = p.1 then
            (deletionPatternCount x' (List.ofFn p.2) : ℝ) *
              Real.logb 2 (deletionPatternCount x' (List.ofFn p.2))
          else 0) =
          (q : ℝ) * ∑ y' : Fin j → Fin q,
            (deletionPatternCount x' (List.ofFn y') : ℝ) *
              Real.logb 2 (deletionPatternCount x' (List.ofFn y')) := by
      intro x'
      rw [Finset.sum_comm]
      simp_rw [Fintype.sum_prod_type]
      have hby_t : ∀ t : Fin q,
          (∑ y' : Fin j → Fin q, ∑ s : Fin q,
            if s = t then
              (deletionPatternCount x' (List.ofFn y') : ℝ) *
                Real.logb 2 (deletionPatternCount x' (List.ofFn y'))
            else 0) =
            ∑ y' : Fin j → Fin q,
              (deletionPatternCount x' (List.ofFn y') : ℝ) *
                Real.logb 2 (deletionPatternCount x' (List.ofFn y')) := fun t ↦ by
        refine Finset.sum_congr rfl fun y' _ ↦ ?_
        rw [Finset.sum_ite_eq']
        simp
      simp_rw [hby_t]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hterm, ← Finset.mul_sum]
  have hRHS :
      sumEntropyLog q (m + 1) (j + 1) =
        ∑ s : Fin q, ∑ x' : Fin m → Fin q, ∑ p : Fin q × (Fin j → Fin q),
          f (deletionPatternCount (Fin.cons s x') (p.1 :: List.ofFn p.2)) := by
    rw [sumEntropyLog_def, ← eX.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [← eY.sum_comp]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hof : List.ofFn (eY p) = p.1 :: List.ofFn p.2 := list_ofFn_cons p.1 p.2
    simp only [f]
    rw [hof]
    rfl
  rw [hLHS1, hLHS2, hRHS, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x' _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [patternCount_recursion_succ s p.1 x' p.2]
  split_ifs with hsp
  · exact hf_super _ _
  · simp

private lemma mul_choose_sub_add_one (m j : ℕ) (hjm : j + 1 ≤ m) :
    (m - j) * (m + 1).choose (j + 1) = (m + 1) * m.choose (j + 1) := by
  let r := m - (j + 1)
  have hr1 : r + 1 = m - j := by omega
  have hsym1 : (m + 1).choose (j + 1) = (m + 1).choose (r + 1) := by
    rw [← Nat.choose_symm (by omega : j + 1 ≤ m + 1)]
    congr 1
    omega
  have hsym2 : m.choose (j + 1) = m.choose r := by
    rw [← Nat.choose_symm hjm]
  rw [← hr1, hsym1, hsym2, Nat.add_one_mul_choose_eq m r, mul_comm]

/-- Recursive lower bound on `avgCorrection`: for `0 < q`, `1 ≤ k`, and `k ≤ n - 1`,
$\frac{n - k}{n} \Phi_{k, n - 1} + \frac{k}{n} \Phi_{k - 1, n - 1} \le \Phi_{k, n}$. -/
theorem avgCorrection_rec {q n k : ℕ} (hq : 0 < q) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    ((n - k : ℕ) : ℝ) / (n : ℝ) * avgCorrection q (n - 1) k +
        (k : ℝ) / (n : ℝ) * avgCorrection q (n - 1) (k - 1) ≤
      avgCorrection q n k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have hjm : j + 1 ≤ m := by omega
  have hsub_n : m + 1 - 1 = m := by omega
  have hsub_k : j + 1 - 1 = j := by omega
  have hsub_nk : m + 1 - (j + 1) = m - j := by omega
  rw [hsub_n, hsub_k, hsub_nk]
  have hrec := sumEntropyLog_rec q m j
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ (m + 1) := pow_pos hq_pos _
  have hqm_pos : (0 : ℝ) < (q : ℝ) ^ m := pow_pos hq_pos _
  have hch_n : (0 : ℝ) < ((m + 1).choose (j + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hch_m1 : (0 : ℝ) < (m.choose (j + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hjm)
  have hch_m0 : (0 : ℝ) < (m.choose j : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega : j ≤ m))
  have hdiv :
      ((q : ℝ) * sumEntropyLog q m (j + 1) + (q : ℝ) * sumEntropyLog q m j) /
          ((q : ℝ) ^ (m + 1) * ((m + 1).choose (j + 1) : ℝ)) ≤
        avgCorrection q (m + 1) (j + 1) := by
    rw [avgCorrection_def]
    exact div_le_div_of_nonneg_right hrec (mul_pos hqn_pos hch_n).le
  have hident1 : ((m - j : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ) =
      ((m + 1 : ℕ) : ℝ) * (m.choose (j + 1) : ℝ) := by
    exact_mod_cast mul_choose_sub_add_one m j hjm
  have hident2 : ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) =
      ((j + 1 : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq m j).trans (mul_comm _ _)
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have ht1 :
      ((m - j : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) * avgCorrection q m (j + 1) =
        ((q : ℝ) * sumEntropyLog q m (j + 1)) /
          ((q : ℝ) ^ (m + 1) * ((m + 1).choose (j + 1) : ℝ)) := by
    rw [avgCorrection_def, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hm1_ne (mul_ne_zero hqm_pos.ne' hch_m1.ne'))
        (mul_ne_zero hqn_pos.ne' hch_n.ne'),
      pow_succ]
    linear_combination (sumEntropyLog q m (j + 1) * (q : ℝ) ^ m * (q : ℝ)) * hident1
  have ht2 :
      ((j + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) * avgCorrection q m j =
        ((q : ℝ) * sumEntropyLog q m j) /
          ((q : ℝ) ^ (m + 1) * ((m + 1).choose (j + 1) : ℝ)) := by
    rw [avgCorrection_def, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hm1_ne (mul_ne_zero hqm_pos.ne' hch_m0.ne'))
        (mul_ne_zero hqn_pos.ne' hch_n.ne'),
      pow_succ]
    linear_combination -(sumEntropyLog q m j * (q : ℝ) ^ m * (q : ℝ)) * hident2
  rw [ht1, ht2, ← add_div]
  exact hdiv

private def psi (q n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * avgCorrection q n k

private lemma psi_rec {q m k : ℕ} (hq : 0 < q) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    psi q m k + psi q m (k - 1) ≤ psi q (m + 1) k := by
  have hrec := avgCorrection_rec (n := m + 1) hq hk1 (by omega : k ≤ m + 1 - 1)
  have hsub : m + 1 - 1 = m := by omega
  rw [hsub] at hrec
  have hch_pos : (0 : ℝ) < ((m + 1).choose k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hmul := mul_le_mul_of_nonneg_left hrec hch_pos.le
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have h1 : ((m + 1).choose (j + 1) : ℝ) *
      (((m + 1 - (j + 1) : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) * avgCorrection q m (j + 1)) =
      psi q m (j + 1) := by
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hnk : m + 1 - (j + 1) = m - j := by omega
    have hid : ((m - j : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * (m.choose (j + 1) : ℝ) := by
      exact_mod_cast mul_choose_sub_add_one m j hkm
    rw [psi, hnk]
    field_simp [hm1_ne]
    linear_combination avgCorrection q m (j + 1) * hid
  have h2 : ((m + 1).choose (j + 1) : ℝ) *
      (((j + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) * avgCorrection q m (j + 1 - 1)) =
      psi q m j := by
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hjk : j + 1 - 1 = j := by omega
    have hid : ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) =
        ((j + 1 : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq m j).trans (mul_comm _ _)
    rw [psi, hjk]
    field_simp [hm1_ne]
    linear_combination -avgCorrection q m j * hid
  rw [mul_add, h1, h2] at hmul
  exact hmul

private lemma psi_lower_bound {q : ℕ} (hq : 2 ≤ q) :
    ∀ {n k : ℕ}, 2 ≤ n → 1 ≤ k → k ≤ n - 1 →
      (2 / (q : ℝ)) * ((n - 2).choose (k - 1) : ℝ) ≤ psi q n k
  | 0, _, hn, _, _ => by omega
  | 1, _, hn, _, _ => by omega
  | 2, k, _, hk1, hkn => by
    have hk : k = 1 := by omega
    subst hk
    rw [psi, avgCorrection_one_two (by omega)]
    norm_num [Nat.choose]; ring_nf; exact le_rfl
  | m + 3, k, _, hk1, hkn => by
    have hkm : k ≤ m + 2 := hkn
    have hq_pos : 0 < q := by omega
    have hrec := psi_rec (q := q) (m := m + 2) hq_pos hk1 hkm
    rw [show m + 3 - 2 = m + 1 by omega]
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · have ih1 := psi_lower_bound hq (n := m + 2) (k := 1) (by omega) le_rfl (by omega)
      have h0 : psi q (m + 2) (1 - 1) = 0 := by simp [psi]
      rw [h0, add_zero] at hrec
      rw [show m + 2 - 2 = m by omega] at ih1
      simpa [Nat.choose] using ih1.trans hrec
    · rcases eq_or_lt_of_le hkm with rfl | hkm_lt
      · have ih2 := psi_lower_bound hq (n := m + 2) (k := m + 1) (by omega) (by omega) (by omega)
        have hself : psi q (m + 2) (m + 2) = 0 := by simp [psi]
        rw [hself, zero_add] at hrec
        rw [show m + 2 - 2 = m by omega, show m + 1 - 1 = m by omega, Nat.choose_self] at ih2
        rw [show m + 2 - 1 = m + 1 by omega, Nat.choose_self]
        exact ih2.trans (hrec.trans_eq (by simp))
      · have ih1 := psi_lower_bound hq (n := m + 2) (k := k) (by omega) hk1 (by omega)
        have ih2 := psi_lower_bound hq (n := m + 2) (k := k - 1) (by omega) (by omega) (by omega)
        rw [show m + 2 - 2 = m by omega] at ih1 ih2
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ k)
        rw [show r + 2 - 1 = r + 1 by omega] at ih1 ih2 ⊢
        rw [show r + 1 - 1 = r by omega] at ih2
        calc
          (2 / (q : ℝ)) * ((m + 1).choose (r + 1) : ℝ)
              = (2 / (q : ℝ)) * (m.choose (r + 1) : ℝ) + (2 / (q : ℝ)) * (m.choose r : ℝ) := by
                  rw [Nat.choose_succ_succ, add_comm (m.choose r)]; push_cast; ring
          _ ≤ psi q (m + 2) (r + 2) + psi q (m + 2) (r + 1) := add_le_add ih1 ih2
          _ ≤ psi q (m + 3) (r + 2) := hrec

private lemma mul_choose_eq_choose_sub_two {m j : ℕ} (hjm : j ≤ m) :
    (j + 1) * (m + 1 - j) * (m + 2).choose (j + 1) = (m + 2) * (m + 1) * m.choose j := by
  have h1 : (j + 1) * (m + 2).choose (j + 1) = (m + 2) * (m + 1).choose j := by
    rw [mul_comm, Nat.add_one_mul_choose_eq (m + 1) j]
  have h2 : (m + 1 - j) * (m + 1).choose j = (m + 1) * m.choose j := by
    rcases Nat.eq_or_lt_of_le hjm with rfl | hlt
    · simp
    · let r := m - j
      have hsym1 : (m + 1).choose j = (m + 1).choose (r + 1) := by
        rw [← Nat.choose_symm (by omega : j ≤ m + 1)]; congr 1; omega
      have hsym2 : m.choose j = m.choose r := by rw [← Nat.choose_symm hlt.le]
      rw [show m + 1 - j = r + 1 by omega, hsym1, hsym2, Nat.add_one_mul_choose_eq m r, mul_comm]
  calc
    (j + 1) * (m + 1 - j) * (m + 2).choose (j + 1)
        = (m + 1 - j) * ((j + 1) * (m + 2).choose (j + 1)) := by ring
    _ = (m + 2) * ((m + 1 - j) * (m + 1).choose j) := by rw [h1]; ring
    _ = (m + 2) * (m + 1) * m.choose j := by rw [h2]; ring

/-- Closed-form lower bound on `avgCorrection`: for `2 ≤ q`, `2 ≤ n`, `1 ≤ k`, and `k ≤ n - 1`,
$\frac{2}{q} \frac{k(n - k)}{n(n - 1)} \le \Phi_{k, n}$. -/
theorem avgCorrection_closed_form {q n k : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n - 1) :
    (2 / (q : ℝ)) * (((k * (n - k) : ℕ) : ℝ) / ((n * (n - 1) : ℕ) : ℝ)) ≤
      avgCorrection q n k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have hjm : j ≤ m := by omega
  have hpsi := psi_lower_bound hq (n := m + 2) (k := j + 1) (by omega) (by omega) (by omega)
  have hch_pos : (0 : ℝ) < ((m + 2).choose (j + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hdiv : ((2 / (q : ℝ)) * (m.choose j : ℝ)) / ((m + 2).choose (j + 1) : ℝ) ≤
      avgCorrection q (m + 2) (j + 1) := by
    rw [psi] at hpsi; rw [div_le_iff₀ hch_pos]; simpa [mul_comm] using hpsi
  have hid :
      (((j + 1) * (m + 2 - (j + 1)) : ℕ) : ℝ) * ((m + 2).choose (j + 1) : ℝ) =
        (((m + 2) * (m + 2 - 1) : ℕ) : ℝ) * (m.choose j : ℝ) := by
    rw [show m + 2 - (j + 1) = m + 1 - j by omega, show m + 2 - 1 = m + 1 by omega]
    exact_mod_cast mul_choose_eq_choose_sub_two hjm
  have hq_ne : (q : ℝ) ≠ 0 := by positivity
  have hden_ne : (((m + 2) * (m + 2 - 1) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (by omega) (by omega)
  have heq :
      (2 / (q : ℝ)) * ((((j + 1) * (m + 2 - (j + 1)) : ℕ) : ℝ) /
          (((m + 2) * (m + 2 - 1) : ℕ) : ℝ)) =
        ((2 / (q : ℝ)) * (m.choose j : ℝ)) / ((m + 2).choose (j + 1) : ℝ) := by
    field_simp [hq_ne, hden_ne, hch_pos.ne']; linarith
  exact heq ▸ hdiv

/-- Closed-form lower bound on `deltaCorrection`: for `2 ≤ q`, `2 ≤ n`, and `0 ≤ d ≤ 1`,
$\frac{2d(1 - d)}{q} \le \Delta_n(d)$. -/
theorem deltaCorrection_ge_two_mul_div {q n : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    2 * d * (1 - d) / (q : ℝ) ≤ deltaCorrection q n d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsum_ge :
      (∑ k ∈ Finset.Ico 1 (m + 2),
        binWeight (m + 2) k d *
          ((2 / (q : ℝ)) * (((k * (m + 2 - k) : ℕ) : ℝ) / (((m + 2) * (m + 1) : ℕ) : ℝ)))) ≤
        deltaCorrection q (m + 2) d := by
    rw [deltaCorrection_def]
    refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (binWeight_nonneg hd0 hd1)
    have hk1 := (Finset.mem_Ico.mp hk).1
    have hkn : k ≤ m + 2 - 1 := by have := (Finset.mem_Ico.mp hk).2; omega
    simpa [show m + 2 - 1 = m + 1 by omega] using
      avgCorrection_closed_form hq (n := m + 2) (by omega) hk1 hkn
  have hshift :
      (∑ k ∈ Finset.Ico 1 (m + 2),
        binWeight (m + 2) k d *
          ((2 / (q : ℝ)) * (((k * (m + 2 - k) : ℕ) : ℝ) / (((m + 2) * (m + 1) : ℕ) : ℝ)))) =
        ∑ j ∈ Finset.range (m + 1), (2 * d * (1 - d) / (q : ℝ)) * binWeight m j d := by
    rw [show (m + 2 : ℕ) = 1 + (m + 1) by omega, Finset.sum_Ico_eq_sum_range,
      show 1 + (m + 1) - 1 = m + 1 by omega]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : d ^ (1 + (m + 1) - (1 + j)) * (1 - d) ^ (1 + j) =
        d * (1 - d) * (d ^ (m - j) * (1 - d) ^ j) := by
      rw [show 1 + (m + 1) - (1 + j) = (m - j) + 1 by omega, show 1 + j = j + 1 by omega,
        pow_succ, pow_succ]; ring
    have hden_ne : (((m + 2) * (m + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    have hid : (((1 + j) * (1 + (m + 1) - (1 + j)) : ℕ) : ℝ) *
        ((1 + (m + 1)).choose (1 + j) : ℝ) =
        (((m + 2) * (m + 1) : ℕ) : ℝ) * (m.choose j : ℝ) := by
      rw [show 1 + (m + 1) - (1 + j) = m + 1 - j by omega, show 1 + j = j + 1 by omega,
        show 1 + (m + 1) = m + 2 by omega]
      exact_mod_cast mul_choose_eq_choose_sub_two hjm
    rw [binWeight_def, binWeight_def, show 1 + (m + 1) = m + 2 by omega]
    calc
      (((m + 2).choose (1 + j) : ℝ) * d ^ (m + 2 - (1 + j)) * (1 - d) ^ (1 + j)) *
            ((2 / (q : ℝ)) * ((((1 + j) * (m + 2 - (1 + j)) : ℕ) : ℝ) /
              (((m + 2) * (m + 1) : ℕ) : ℝ)))
          = (2 / (q : ℝ)) *
              (((((1 + j) * (1 + (m + 1) - (1 + j)) : ℕ) : ℝ) *
                ((1 + (m + 1)).choose (1 + j) : ℝ)) / (((m + 2) * (m + 1) : ℕ) : ℝ)) *
              (d ^ (1 + (m + 1) - (1 + j)) * (1 - d) ^ (1 + j)) := by
            have h3 : m + 2 = 1 + (m + 1) := by omega
            rw [h3]
            ring
      _ = (2 / (q : ℝ)) * (m.choose j : ℝ) *
            (d * (1 - d) * (d ^ (m - j) * (1 - d) ^ j)) := by
            rw [hid, mul_div_cancel_left₀ _ hden_ne, hpow]
      _ = (2 * d * (1 - d) / (q : ℝ)) * ((m.choose j : ℝ) * d ^ (m - j) * (1 - d) ^ j) := by
            ring
  rw [hshift, ← Finset.mul_sum, sum_binWeight_eq_one, mul_one] at hsum_ge
  exact hsum_ge

end RecursiveAndClosedFormBounds

/-! ### 2. Positivity certificate, tightened capacity sandwiches, and `q = 3, n = 4` witness -/

section PositivityAndTightenedSandwich

private lemma filter_succ_eq_empty_zero {m : ℕ} :
    (Finset.univ.filter fun k : Fin (m + 1) ↦ k.succ ∈ ({0} : Finset (Fin (m + 2)))) = ∅ := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Finset.notMem_empty, iff_false]
  intro h
  have := congrArg Fin.val h
  simp at this

private lemma filter_succ_eq_singleton {m j : ℕ} (hj : j < m + 1) :
    (Finset.univ.filter fun k : Fin (m + 1) ↦
        k.succ ∈ ({⟨j + 1, by omega⟩} : Finset (Fin (m + 2)))) =
      {⟨j, hj⟩} := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor <;> intro h <;> have hv := congrArg Fin.val h <;> ext <;> simp at hv ⊢ <;> omega

private lemma deletePositions_adjacent_eq {α : Type*} :
    ∀ {n : ℕ} (x : Fin n → α) (i : ℕ) (hi1 : i < n) (hi2 : i + 1 < n),
      x ⟨i, hi1⟩ = x ⟨i + 1, hi2⟩ →
        deletePositions x {⟨i, hi1⟩} = deletePositions x {⟨i + 1, hi2⟩}
  | 0, _, _, _, hi2, _ => by omega
  | 1, _, _, _, hi2, _ => by omega
  | m + 2, x, 0, hi1, hi2, heq => by
    let x' := Fin.tail x
    have h0_mem : (0 : Fin (m + 2)) ∈ ({⟨0, hi1⟩} : Finset (Fin (m + 2))) := by simp
    have h1_nmem : (0 : Fin (m + 2)) ∉ ({⟨1, hi2⟩} : Finset (Fin (m + 2))) := by
      intro h; have := congrArg Fin.val (Finset.mem_singleton.mp h); simp at this
    have h0f :
        (Finset.univ.filter fun k : Fin (m + 1) ↦
            k.succ ∈ ({⟨0, hi1⟩} : Finset (Fin (m + 2)))) = ∅ :=
      filter_succ_eq_empty_zero
    have h1f :
        (Finset.univ.filter fun k : Fin (m + 1) ↦
            k.succ ∈ ({⟨0 + 1, hi2⟩} : Finset (Fin (m + 2)))) = {0} :=
      filter_succ_eq_singleton (m := m) (j := 0) (by omega)
    rw [← Fin.cons_self_tail x, deletePositions_cons, deletePositions_cons]
    simp only [h0_mem, h1_nmem, ↓reduceIte, h0f, h1f, deletePositions_empty]
    have hx0_eq : x 0 = x' 0 := by simpa [x', Fin.tail] using heq
    have hcons : deletePositions x' {0} = List.ofFn (Fin.tail x') := by
      conv_lhs => rw [← Fin.cons_self_tail x', deletePositions_cons]
      have hm : (0 : Fin (m + 1)) ∈ ({0} : Finset (Fin (m + 1))) := by simp
      simp only [hm, ↓reduceIte]
      cases m with
      | zero => simp [deletePositions_def]
      | succ k => rw [filter_succ_eq_empty_zero, deletePositions_empty]
    rw [hcons]
    conv_lhs => rw [show Fin.tail x = x' from rfl, ← Fin.cons_self_tail x', list_ofFn_cons]
    rw [← hx0_eq]
  | m + 2, x, j + 1, hi1, hi2, heq => by
    let x' := Fin.tail x
    have h1_nmem : (0 : Fin (m + 2)) ∉ ({⟨j + 1, hi1⟩} : Finset (Fin (m + 2))) := by
      intro h; have := congrArg Fin.val (Finset.mem_singleton.mp h); simp at this
    have h2_nmem : (0 : Fin (m + 2)) ∉ ({⟨j + 1 + 1, hi2⟩} : Finset (Fin (m + 2))) := by
      intro h; have := congrArg Fin.val (Finset.mem_singleton.mp h); simp at this
    have heq' : x' ⟨j, by omega⟩ = x' ⟨j + 1, by omega⟩ := by
      simpa [x', Fin.tail, Fin.succ] using heq
    rw [← Fin.cons_self_tail x, deletePositions_cons, deletePositions_cons]
    simp only [h1_nmem, h2_nmem, ↓reduceIte]
    rw [filter_succ_eq_singleton (m := m) (j := j) (by omega),
      filter_succ_eq_singleton (m := m) (j := j + 1) (by omega),
      deletePositions_adjacent_eq x' j (by omega) (by omega) heq']

/-- Positivity certificate for `deltaCorrection`: for `2 ≤ q`, `2 ≤ n`, and `0 < d < 1`,
$2 d (1 - d)^{n - 1} \bigl(1 - ((q - 1) / q)^{n - 1}\bigr) \le \Delta_n(d)$ and both sides are
strictly positive. -/
theorem deltaCorrection_cert_pos (q n : ℕ) (hq : 2 ≤ q) (hn : 2 ≤ n) (d : ℝ) (hd0 : 0 < d)
    (hd1 : d < 1) :
    2 * d * (1 - d) ^ (n - 1) * (1 - (((q : ℝ) - 1) / (q : ℝ)) ^ (n - 1)) ≤
        deltaCorrection q n d ∧
      0 < 2 * d * (1 - d) ^ (n - 1) * (1 - (((q : ℝ) - 1) / (q : ℝ)) ^ (n - 1)) ∧
      0 < deltaCorrection q n d := by
  let Srep : Finset (Fin n → Fin q) := Finset.univ \ adjacentDistinctWords (Fin q) n
  have hrep_ge2 : ∀ x ∈ Srep,
      (2 : ℝ) ≤ ∑ y : Fin (n - 1) → Fin q,
        (deletionPatternCount x (List.ofFn y) : ℝ) *
          Real.logb 2 (deletionPatternCount x (List.ofFn y)) := by
    intro x hx
    have hx_not : x ∉ adjacentDistinctWords (Fin q) n := (Finset.mem_sdiff.mp hx).2
    rw [mem_adjacentDistinctWords] at hx_not
    push Not at hx_not
    obtain ⟨i, hi_eq⟩ := hx_not
    let S₁ : Finset (Fin n) := {⟨i.1, by omega⟩}
    let S₂ : Finset (Fin n) := {⟨i.1 + 1, by omega⟩}
    have hdel_eq : deletePositions x S₁ = deletePositions x S₂ :=
      deletePositions_adjacent_eq x i.1 (by omega) (by omega) hi_eq
    have hlen : (deletePositions x S₁).length = n - 1 := by
      rw [length_deletePositions, Finset.card_singleton]
    let y : Fin (n - 1) → Fin q := fun j ↦ (deletePositions x S₁)[Fin.cast hlen.symm j]
    have hy_ofFn : List.ofFn y = deletePositions x S₁ :=
      List.ext_getElem (by simp [hlen]) fun j _ _ ↦ by simp [y]
    let filt := Finset.univ.filter fun S : Finset (Fin n) ↦ deletePositions x S = List.ofFn y
    have hS₁ : S₁ ∈ filt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_ofFn.symm⟩
    have hS₂ : S₂ ∈ filt :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdel_eq.symm.trans hy_ofFn.symm⟩
    have hne : S₁ ≠ S₂ := fun h ↦ by
      have hmem : (⟨i.1, by omega⟩ : Fin n) ∈ S₂ := h ▸ Finset.mem_singleton_self _
      have hval := congrArg Fin.val (Finset.mem_singleton.mp hmem)
      dsimp only at hval; omega
    have hcount_ge2 : 2 ≤ deletionPatternCount x (List.ofFn y) := by
      rw [deletionPatternCount_eq_card_filter_eq]
      exact Finset.one_lt_card.mpr ⟨S₁, hS₁, S₂, hS₂, hne⟩
    have hterm_ge2 :
        (2 : ℝ) ≤ (deletionPatternCount x (List.ofFn y) : ℝ) *
          Real.logb 2 (deletionPatternCount x (List.ofFn y)) := by
      have hge2 : (2 : ℝ) ≤ deletionPatternCount x (List.ofFn y) := by exact_mod_cast hcount_ge2
      have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (deletionPatternCount x (List.ofFn y)) := by
        rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hge2
      nlinarith
    exact hterm_ge2.trans (Finset.single_le_sum
      (f := fun z : Fin (n - 1) → Fin q ↦
        (deletionPatternCount x (List.ofFn z) : ℝ) *
          Real.logb 2 (deletionPatternCount x (List.ofFn z)))
      (fun _ _ ↦ nat_mul_logb_two_nonneg _) (Finset.mem_univ y))
  have hsum_rep : 2 * (Srep.card : ℝ) ≤ sumEntropyLog q n (n - 1) := by
    calc 2 * (Srep.card : ℝ) = ∑ _x ∈ Srep, (2 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ x ∈ Srep, ∑ y : Fin (n - 1) → Fin q,
            (deletionPatternCount x (List.ofFn y) : ℝ) *
              Real.logb 2 (deletionPatternCount x (List.ofFn y)) := Finset.sum_le_sum hrep_ge2
      _ ≤ sumEntropyLog q n (n - 1) := by
            rw [sumEntropyLog_def]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ nat_mul_logb_two_nonneg _
  have hSrep_card : (Srep.card : ℝ) = (q : ℝ) ^ n - (q : ℝ) * ((q : ℝ) - 1) ^ (n - 1) := by
    have hcard_nat : Srep.card = q ^ n - q * (q - 1) ^ (n - 1) := by
      dsimp [Srep]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, card_adjacentDistinctWords (Fin q) (by omega),
        Fintype.card_fin]
    have hle_nat : q * (q - 1) ^ (n - 1) ≤ q ^ n := by
      calc q * (q - 1) ^ (n - 1) ≤ q * q ^ (n - 1) :=
            Nat.mul_le_mul_left q (Nat.pow_le_pow_left (Nat.sub_le q 1) _)
        _ = q ^ n := by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n); simp [pow_succ']
    rw [hcard_nat, Nat.cast_sub hle_nat]; push_cast [show 1 ≤ q by omega]; rfl
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := pow_pos hq_pos n
  have hch_eq : n.choose (n - 1) = n := by
    rw [← Nat.choose_symm (by omega : n - 1 ≤ n), show n - (n - 1) = 1 by omega,
      Nat.choose_one_right]
  have hphi_ge :
      (2 / (n : ℝ)) * (1 - (((q : ℝ) - 1) / (q : ℝ)) ^ (n - 1)) ≤ avgCorrection q n (n - 1) := by
    rw [avgCorrection_def, hch_eq]
    have hdiv := div_le_div_of_nonneg_right (hSrep_card ▸ hsum_rep) (mul_pos hqn_pos hn_pos).le
    have hlhs :
        (2 * ((q : ℝ) ^ n - (q : ℝ) * ((q : ℝ) - 1) ^ (n - 1))) / ((q : ℝ) ^ n * (n : ℝ)) =
          (2 / (n : ℝ)) * (1 - (((q : ℝ) - 1) / (q : ℝ)) ^ (n - 1)) := by
      have hqn_eq : (q : ℝ) ^ n = (q : ℝ) * (q : ℝ) ^ (n - 1) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n); simp [pow_succ']
      rw [div_pow, hqn_eq]
      have hqm_ne : (q : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ hq_pos.ne'
      field_simp [hq_pos.ne', hqm_ne, hn_pos.ne']
    exact hlhs ▸ hdiv
  have hw_eq : binWeight n (n - 1) d = (n : ℝ) * d * (1 - d) ^ (n - 1) := by
    rw [binWeight_def, hch_eq, show n - (n - 1) = 1 by omega, pow_one]
  have hsingle :
      binWeight n (n - 1) d * avgCorrection q n (n - 1) ≤ deltaCorrection q n d := by
    rw [deltaCorrection_def]
    exact Finset.single_le_sum (f := fun k ↦ binWeight n k d * avgCorrection q n k)
      (fun _ _ ↦ mul_nonneg (binWeight_nonneg hd0.le hd1.le) (avgCorrection_nonneg _ _ _))
      (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  have hmain :
      2 * d * (1 - d) ^ (n - 1) * (1 - (((q : ℝ) - 1) / (q : ℝ)) ^ (n - 1)) ≤
        deltaCorrection q n d := by
    have hmul := mul_le_mul_of_nonneg_left hphi_ge
      (binWeight_nonneg (n := n) (k := n - 1) hd0.le hd1.le)
    rw [hw_eq] at hmul hsingle
    have heq :
        ((n : ℝ) * d * (1 - d) ^ (n - 1)) *
            ((2 / (n : ℝ)) * (1 - (((q : ℝ) - 1) / (q : ℝ)) ^ (n - 1))) =
          2 * d * (1 - d) ^ (n - 1) * (1 - (((q : ℝ) - 1) / (q : ℝ)) ^ (n - 1)) := by
      field_simp [hn_pos.ne']
    exact (heq ▸ hmul).trans hsingle
  have hpow_lt : (((q : ℝ) - 1) / (q : ℝ)) ^ (n - 1) < 1 := by
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    refine pow_lt_one₀ (div_nonneg (by linarith) hq_pos.le) ?_ (by omega)
    rw [div_lt_one hq_pos]
    linarith
  have hcert_pos :
      0 < 2 * d * (1 - d) ^ (n - 1) * (1 - (((q : ℝ) - 1) / (q : ℝ)) ^ (n - 1)) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hd0) (pow_pos (sub_pos.mpr hd1) _))
      (sub_pos.mpr hpow_lt)
  exact ⟨hmain, hcert_pos, hcert_pos.trans_le hmain⟩

/-- Tightened finite-block capacity sandwich: for `2 ≤ q`, `2 ≤ n`, and `0 < d < 1`,
`lbPlus q n d ≤ deletionPerSymbolCapacity (Fin q) n d hd0.le hd1.le ≤ ub q d`, together with the
certified explicit lower bound obtained from `deltaCorrection_cert_pos`. -/
theorem tightened_capacity_sandwich (q n : ℕ) (hq : 2 ≤ q) (hn : 2 ≤ n) (d : ℝ) (hd0 : 0 < d)
    (hd1 : d < 1) :
    lbPlus q n d ≤ deletionPerSymbolCapacity (Fin q) n d hd0.le hd1.le ∧
      deletionPerSymbolCapacity (Fin q) n d hd0.le hd1.le ≤ ub q d ∧
      (1 - d) * Real.logb 2 q + binomialEntropyBase2 n (1 - d) / (n : ℝ) - binEntropyBase2 d +
          (2 * d * (1 - d) ^ (n - 1) * (1 - (((q : ℝ) - 1) / (q : ℝ)) ^ (n - 1))) / (n : ℝ) ≤
        deletionPerSymbolCapacity (Fin q) n d hd0.le hd1.le := by
  have hlo := exact_uniform_lower_bound q n (by omega) (by omega) d hd0.le hd1.le
  have hhi := (finiteBlock_capacity_sandwich q n (by omega) (by omega) d hd0.le hd1.le).2
  have hcert := (deltaCorrection_cert_pos q n hq hn d hd0 hd1).1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hdiv : (2 * d * (1 - d) ^ (n - 1) * (1 - (((q : ℝ) - 1) / (q : ℝ)) ^ (n - 1))) /
      (n : ℝ) ≤ deltaCorrection q n d / (n : ℝ) :=
    div_le_div_of_nonneg_right hcert hn_pos.le
  refine ⟨hlo, hhi, ?_⟩
  rw [lbPlus_def] at hlo
  linarith

/-- Specialization of the tightened finite-block capacity sandwich to `n = 2`, `q = 2` for
`0 < d < 1`. -/
theorem tightened_capacity_sandwich_n2q2 (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) :
    (1 - d) + binomialEntropyBase2 2 (1 - d) / 2 - binEntropyBase2 d + d * (1 - d) / 2 ≤
        deletionPerSymbolCapacity (Fin 2) 2 d hd0.le hd1.le ∧
      deletionPerSymbolCapacity (Fin 2) 2 d hd0.le hd1.le ≤ 1 - d := by
  have hs := tightened_capacity_sandwich 2 2 (by decide) (by decide) d hd0 hd1
  have hlog2 : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by simp
  have hdelta : deltaCorrection 2 2 d = d * (1 - d) := example_phi_n2q2.2.2.2.2.2.1 d
  refine ⟨?_, ?_⟩
  · have hlo := hs.1
    rw [lbPlus_def, hlog2, hdelta] at hlo
    simpa [mul_one] using hlo
  · have hhi := hs.2.1
    rw [ub_def, hlog2, mul_one] at hhi
    exact hhi

/-- Non-degenerate benchmark witness at `q = 3`, `n = 4`, `d = 1 / 5` verifying the closed-form
bounds on `avgCorrection 3 4 2` and `deltaCorrection 3 4 (1 / 5)`, positivity of `deltaCorrection`,
and the tightened finite-block capacity sandwich. -/
theorem witness_q3_n4_correction :
    (2 : ℝ) / 9 ≤ avgCorrection 3 4 2 ∧
      (8 : ℝ) / 75 ≤ deltaCorrection 3 4 (1 / 5) ∧
      0 < deltaCorrection 3 4 (1 / 5) ∧
      lbPlus 3 4 (1 / 5) ≤
        deletionPerSymbolCapacity (Fin 3) 4 (1 / 5) (by norm_num) (by norm_num) ∧
      deletionPerSymbolCapacity (Fin 3) 4 (1 / 5) (by norm_num) (by norm_num) ≤
        ub 3 (1 / 5) := by
  have hphi : (2 : ℝ) / 9 ≤ avgCorrection 3 4 2 := by
    have h := avgCorrection_closed_form (q := 3) (n := 4) (k := 2)
      (by decide) (by decide) (by decide) (by decide)
    norm_num at h
    exact h
  have hdelta_ge : (8 : ℝ) / 75 ≤ deltaCorrection 3 4 (1 / 5) := by
    have h := deltaCorrection_ge_two_mul_div (q := 3) (n := 4)
      (by decide) (by decide) (d := 1 / 5) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have hdelta_pos : 0 < deltaCorrection 3 4 (1 / 5) :=
    (deltaCorrection_cert_pos 3 4 (by decide) (by decide) (1 / 5) (by norm_num) (by norm_num)).2.2
  have hs := tightened_capacity_sandwich 3 4 (by decide) (by decide) (1 / 5)
    (by norm_num) (by norm_num)
  exact ⟨hphi, hdelta_ge, hdelta_pos, hs.1, hs.2.1⟩

end PositivityAndTightenedSandwich

end Papers.arxiv_2607_19559

end
