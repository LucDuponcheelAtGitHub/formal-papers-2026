module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Liubomir Chiriac and Andrei Jorza,
"Lacunary recurrences and 2-adic properties of Eisenstein series", arXiv:2605.09738
(2026-06-02), https://arxiv.org/abs/2605.09738v2. Original paper copyright (c) 2026 Liubomir
Chiriac and Andrei Jorza, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensors is implied. See README.md. -/

public import Papers.arxiv_2605_09738.EisensteinCoeff

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Powers-of-Two Base Cases and Unique 2-Adic Unit Inductive Step

This module establishes the base cases ($k = 4$ and $k = 6$) and the inductive step of
Proposition `Powers-of-2` for the Hurwitz-normalized Eisenstein expansion coefficients $w(a, k)$
and $W_{k, b}$.

## Main declarations

- `v2_wCoeff_one_four`, `lt_v2_wCoeff_four_of_ne`, `WCoeff_four_zero`, `v2_WCoeff_four_zero`:
  base case $k = 4$.
- `WCoeff_six_one`, `v2_WCoeff_six_one`, `v2_WCoeff_six_mu`: on-support base case $k = 6$.
- `powers_of_two_step`: inductive step via Hurwitz's recurrence at $n = 2^{m + 2}$.

## Source correspondence

- `EisenRecCoefv3.tex`:
  - Section 2 (`\label{Powers-of-2}`, lines 104–126).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2605_09738

open UpperHalfPlane _root_.ModularForm

/-! ### 1. Valuation Helpers -/

private lemma one_le_v2_of_pos {q : ℚ} (hq : (0 : WithTop ℤ) < v2 q) :
    (1 : WithTop ℤ) ≤ v2 q := by
  rw [show (0 : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) from rfl, coe_lt_v2_iff] at hq
  rw [show (1 : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) from rfl, coe_le_v2_iff]
  rcases hq with rfl | hq
  · exact Or.inl rfl
  · exact Or.inr (by omega)

private lemma pos_v2_of_one_le {q : ℚ} (hq : (1 : WithTop ℤ) ≤ v2 q) :
    (0 : WithTop ℤ) < v2 q :=
  lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by decide : (0 : ℤ) < 1)) hq

private lemma zero_le_v2_intCast (z : ℤ) : (0 : WithTop ℤ) ≤ v2 (z : ℚ) := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [v2_intCast hz]
    exact WithTop.coe_le_coe.mpr (by exact_mod_cast Nat.zero_le _)

private lemma v2_intCast_of_odd {z : ℤ} (hz : Odd z) : v2 (z : ℚ) = 0 := by
  have hz_ne : z ≠ 0 := by
    rintro rfl
    exact (by decide : ¬ Odd (0 : ℤ)) hz
  have hnot : ¬ 2 ∣ z.natAbs := by
    intro h
    rcases hz with ⟨k, hk⟩
    have h2 : (2 : ℤ) ∣ z := Int.natCast_dvd.mpr h
    omega
  have hm0 : multiplicity 2 z.natAbs = 0 := by
    by_contra hne
    have h1 : 1 ≤ multiplicity 2 z.natAbs := Nat.pos_of_ne_zero hne
    have hdvd : 2 ^ 1 ∣ z.natAbs :=
      (multiplicity_dvd_iff_le (Int.natAbs_ne_zero.mpr hz_ne)).mpr h1
    rw [pow_one] at hdvd
    exact hnot hdvd
  rw [v2_intCast hz_ne, hm0]
  rfl

private lemma v2_div_intCast_of_odd {x : ℤ} {y : ℤ} (hy : Odd y) :
    (0 : WithTop ℤ) ≤ v2 ((x : ℚ) / (y : ℚ)) := by
  have hy_ne : (y : ℚ) ≠ 0 := by
    intro h
    have hy0 : y = 0 := Int.cast_eq_zero.mp h
    subst hy0
    exact (by decide : ¬ Odd (0 : ℤ)) hy
  have hv_y : v2 (y : ℚ) = 0 := v2_intCast_of_odd hy
  have hp_y : padicValRat 2 (y : ℚ) = 0 :=
    (v2_eq_coe_iff.mp hv_y).2
  rw [v2_div (x : ℚ) hy_ne, hp_y, neg_zero]
  simpa using zero_le_v2_intCast x

private lemma v2_div_odd_eq_zero {x y : ℤ} (hx : Odd x) (hy : Odd y) :
    v2 ((x : ℚ) / (y : ℚ)) = 0 := by
  have hy_ne : (y : ℚ) ≠ 0 := by
    intro h
    have hy0 : y = 0 := Int.cast_eq_zero.mp h
    subst hy0
    exact (by decide : ¬ Odd (0 : ℤ)) hy
  have hp_y : padicValRat 2 (y : ℚ) = 0 :=
    (v2_eq_coe_iff.mp (v2_intCast_of_odd hy)).2
  rw [v2_div (x : ℚ) hy_ne, hp_y, neg_zero, v2_intCast_of_odd hx]
  rfl

private lemma one_le_v2_two_mul {q : ℚ} (hq : (0 : WithTop ℤ) ≤ v2 q) :
    (1 : WithTop ℤ) ≤ v2 (2 * q) := by
  rw [v2_mul, v2_two]
  simpa using add_le_add_right hq (1 : WithTop ℤ)

private lemma zero_le_v2_mul {x y : ℚ} (hx : (0 : WithTop ℤ) ≤ v2 x)
    (hy : (0 : WithTop ℤ) ≤ v2 y) : (0 : WithTop ℤ) ≤ v2 (x * y) := by
  rw [v2_mul]
  simpa using add_le_add hx hy

/-! ### 2. Base Cases $k = 4$ and $k = 6$ -/

/-- At weight $4$, $v_2(w(1, 4)) = 0$. -/
theorem v2_wCoeff_one_four : v2 (wCoeff 1 4) = 0 := by
  rw [wCoeff_four, v2_one]

/-- At weight $4$, $v_2(w(a, 4)) > 0$ for every $a \neq 1$. -/
theorem lt_v2_wCoeff_four_of_ne {a : ℕ} (ha : a ≠ 1) : (0 : WithTop ℤ) < v2 (wCoeff a 4) := by
  rw [wCoeff_eq_zero_of_not_exists (fun ⟨b, hb⟩ ↦ ha (by omega)), v2_zero]
  exact WithTop.coe_lt_top 0

/-- At weight $4$, $W_{4, 0} = 1$. -/
theorem WCoeff_four_zero : WCoeff 4 0 = 1 := by
  rw [WCoeff_eq_wCoeff (a := 1) (b := 0) (k := 4) rfl, wCoeff_four]

/-- At weight $4$, $v_2(W_{4, 0}) = 0$. -/
theorem v2_WCoeff_four_zero : v2 (WCoeff 4 0) = 0 := by
  rw [WCoeff_four_zero, v2_one]

/-- At weight $6$, $W_{6, 1} = 1$. -/
theorem WCoeff_six_one : WCoeff 6 1 = 1 := by
  rw [WCoeff_eq_wCoeff (a := 0) (b := 1) (k := 6) rfl, wCoeff_six]

/-- At weight $6$, $v_2(W_{6, 1}) = 0$. -/
theorem v2_WCoeff_six_one : v2 (WCoeff 6 1) = 0 := by
  rw [WCoeff_six_one, v2_one]

private lemma not_isPowerOfTwo_six : ¬ IsPowerOfTwo 6 := by
  rw [isPowerOfTwo_def]
  rintro ⟨m, hm⟩
  rcases Nat.lt_trichotomy m 2 with hm2 | rfl | hm2
  · have : 2 ^ m ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · norm_num at hm
  · have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    omega

private lemma lambda_six_eq : lambda 6 = 0 := by
  rw [lambda_of_not_isPowerOfTwo not_isPowerOfTwo_six, show (6 : ℕ) = 2 * (2 * 1 + 1) by norm_num,
    Nat.popcount_two_mul, Nat.popcount_two_mul_add_one, Nat.popcount_one]

private lemma mu_six_eq : mu 6 = 1 := by
  have hm : multiplicity 2 6 = 1 := by
    have h1 : 1 ≤ multiplicity 2 6 :=
      (multiplicity_dvd_iff_le (by decide : (6 : ℕ) ≠ 0)).mp (by decide : 2 ^ 1 ∣ 6)
    have h2 : ¬ 2 ≤ multiplicity 2 6 := fun h ↦
      (by decide : ¬ 2 ^ 2 ∣ 6)
        ((multiplicity_dvd_iff_le (by decide : (6 : ℕ) ≠ 0)).mpr h)
    omega
  rw [mu_of_not_isPowerOfTwo not_isPowerOfTwo_six, hm]
  norm_num

/-- At weight $6$, $v_2(W_{6, \mu(6)}) = \lambda(6)$. -/
theorem v2_WCoeff_six_mu : v2 (WCoeff 6 (mu 6)) = (lambda 6 : WithTop ℤ) := by
  rw [mu_six_eq, lambda_six_eq, v2_WCoeff_six_one]
  rfl

/-! ### 3. Inductive Step for Powers of Two -/

/-- **Inductive step for powers of two**: assuming nonnegativity below $2^{m + 3}$ and the
unique $2$-adic unit property at weight $2^{m + 2}$, the same unique unit property holds at
weight $2^{m + 3}$. -/
theorem powers_of_two_step (m : ℕ)
    (hnonneg : ∀ k' a' : ℕ, Even k' → 4 ≤ k' → k' < 2 ^ (m + 3) →
      (0 : WithTop ℤ) ≤ v2 (wCoeff a' k'))
    (hdiag0 : v2 (wCoeff (2 ^ m) (2 ^ (m + 2))) = 0)
    (hdiag_gt : ∀ a' : ℕ, a' ≠ 2 ^ m → (0 : WithTop ℤ) < v2 (wCoeff a' (2 ^ (m + 2)))) :
    v2 (wCoeff (2 ^ (m + 1)) (2 ^ (m + 3))) = 0 ∧
      ∀ a : ℕ, a ≠ 2 ^ (m + 1) → (0 : WithTop ℤ) < v2 (wCoeff a (2 ^ (m + 3))) := by
  classical
  let n : ℕ := 2 ^ (m + 2)
  have hn_eq : n = 2 ^ (m + 2) := rfl
  have hm_pow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have hn4 : 4 ≤ n := by
    have : n = 4 * 2 ^ m := by dsimp only [n]; rw [pow_add]; ring
    omega
  have hn3 : 3 ≤ n := by omega
  have h2n_eq : 2 * n = 2 ^ (m + 3) := by
    dsimp only [n]; rw [pow_succ']; ring
  have h2m1_eq : 2 * 2 ^ (m + 1) = n := by
    dsimp only [n]; rw [pow_succ']; ring
  have hn_even : Even n := ⟨2 ^ (m + 1), by omega⟩
  let L : ℤ := ((n : ℤ) - 3) * (2 * (n : ℤ) - 1) * (2 * (n : ℤ) + 1)
  have hL_odd : Odd L := by
    rcases hn_even with ⟨t, ht⟩
    have ht' : (n : ℤ) = 2 * (t : ℤ) := by exact_mod_cast (by omega : n = 2 * t)
    dsimp only [L]
    rw [ht']
    refine ⟨((t : ℤ) - 2) * (4 * (t : ℤ) - 1) * (4 * (t : ℤ) + 1) +
      (4 * (t : ℤ) - 1) * (2 * (t : ℤ)) + (2 * (t : ℤ) - 1), ?_⟩
    ring
  have hL_ne : (L : ℚ) ≠ 0 := by
    intro h0
    have hL0 : L = 0 := Int.cast_eq_zero.mp h0
    rw [hL0] at hL_odd
    exact (by decide : ¬ Odd (0 : ℤ)) hL_odd
  have hL_c_ne : ((L : ℚ) : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hL_ne
  let s : Finset (ℕ × ℕ) :=
    (Finset.HasAntidiagonal.antidiagonal n).filter (fun pq ↦ 2 ≤ pq.1 ∧ 2 ≤ pq.2)
  let d : ℕ × ℕ → ℚ := fun pq ↦
    ((3 * (2 * (pq.1 : ℤ) - 1) * (2 * (pq.2 : ℤ) - 1) : ℤ) : ℚ) / (L : ℚ)
  have hd_symm : ∀ p q : ℕ, d (q, p) = d (p, q) := fun p q ↦ by
    dsimp only [d]; ring
  have hd_nonneg : ∀ pq : ℕ × ℕ, (0 : WithTop ℤ) ≤ v2 (d pq) := fun pq ↦
    v2_div_intCast_of_odd hL_odd
  have hrec : ∀ τ : ℍ, _root_.ModularForm.eisensteinG (by omega : 3 ≤ 2 ^ (m + 3)) τ =
      ∑ pq ∈ s.attach, ((d pq.1 : ℚ) : ℂ) *
        _root_.ModularForm.eisensteinG (by
          have := (Finset.mem_filter.mp pq.2).2; omega : 3 ≤ 2 * pq.1.1) τ *
        _root_.ModularForm.eisensteinG (by
          have := (Finset.mem_filter.mp pq.2).2; omega : 3 ≤ 2 * pq.1.2) τ := by
    intro τ
    have hhur := _root_.ModularForm.hurwitz_eisensteinG_recurrence_antidiagonal hn3 τ
    have hL_c : ((n : ℂ) - 3) * (2 * (n : ℂ) - 1) * (2 * (n : ℂ) + 1) = ((L : ℚ) : ℂ) := by
      dsimp only [L]
      push_cast
      ring
    have heis : _root_.ModularForm.eisensteinG (by omega : 3 ≤ 2 ^ (m + 3)) τ =
        _root_.ModularForm.eisensteinG (by omega : 3 ≤ 2 * n) τ := by
      have hc : ∀ {k₁ k₂ : ℕ} (h1 : 3 ≤ k₁) (h2 : 3 ≤ k₂), k₁ = k₂ →
          _root_.ModularForm.eisensteinG h1 τ = _root_.ModularForm.eisensteinG h2 τ :=
        fun _ _ h ↦ by subst h; rfl
      exact hc _ _ h2n_eq.symm
    rw [heis]
    apply mul_left_cancel₀ hL_c_ne
    rw [← hL_c, hhur, hL_c, Finset.mul_sum]
    have hlhs : ∑ pq ∈ s.attach, 3 * ((2 * (pq.1.1 : ℂ) - 1) * (2 * (pq.1.2 : ℂ) - 1) *
          _root_.ModularForm.eisensteinG (by
            have := (Finset.mem_filter.mp pq.2).2; omega : 3 ≤ 2 * pq.1.1) τ *
          _root_.ModularForm.eisensteinG (by
            have := (Finset.mem_filter.mp pq.2).2; omega : 3 ≤ 2 * pq.1.2) τ) =
        ((L : ℚ) : ℂ) * ∑ pq ∈ s.attach, ((d pq.1 : ℚ) : ℂ) *
          _root_.ModularForm.eisensteinG (by
            have := (Finset.mem_filter.mp pq.2).2; omega : 3 ≤ 2 * pq.1.1) τ *
          _root_.ModularForm.eisensteinG (by
            have := (Finset.mem_filter.mp pq.2).2; omega : 3 ≤ 2 * pq.1.2) τ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun pq _ ↦ ?_
      let g1 : ℂ := _root_.ModularForm.eisensteinG (by
        have := (Finset.mem_filter.mp pq.2).2; omega : 3 ≤ 2 * pq.1.1) τ
      let g2 : ℂ := _root_.ModularForm.eisensteinG (by
        have := (Finset.mem_filter.mp pq.2).2; omega : 3 ≤ 2 * pq.1.2) τ
      have hd_c : ((L : ℚ) : ℂ) * ((d pq.1 : ℚ) : ℂ) =
          3 * (2 * (pq.1.1 : ℂ) - 1) * (2 * (pq.1.2 : ℂ) - 1) := by
        dsimp only [d]
        have hL_c' : (L : ℂ) ≠ 0 := by simpa using hL_c_ne
        push_cast
        rw [mul_div_cancel₀ _ hL_c']
      change 3 * ((2 * (pq.1.1 : ℂ) - 1) * (2 * (pq.1.2 : ℂ) - 1) * g1 * g2) =
        ((L : ℚ) : ℂ) * (((d pq.1 : ℚ) : ℂ) * g1 * g2)
      calc 3 * ((2 * (pq.1.1 : ℂ) - 1) * (2 * (pq.1.2 : ℂ) - 1) * g1 * g2)
        _ = (3 * (2 * (pq.1.1 : ℂ) - 1) * (2 * (pq.1.2 : ℂ) - 1)) * (g1 * g2) := by ring
        _ = (((L : ℚ) : ℂ) * ((d pq.1 : ℚ) : ℂ)) * (g1 * g2) := by rw [hd_c]
        _ = ((L : ℚ) : ℂ) * (((d pq.1 : ℚ) : ℂ) * g1 * g2) := by ring
    exact hlhs
  have hw_conv : ∀ a b : ℕ, 4 * a + 6 * b = 2 ^ (m + 3) →
      wCoeff a (2 ^ (m + 3)) = ∑ pq ∈ s, d pq *
        ∑ uv ∈ _root_.ModularForm.monomialBasisFinset (2 * pq.1) ×ˢ
            _root_.ModularForm.monomialBasisFinset (2 * pq.2),
          if uv.1.1 + uv.2.1 = a ∧ uv.1.2 + uv.2.2 = b then
            wCoeff uv.1.1 (2 * pq.1) * wCoeff uv.2.1 (2 * pq.2)
          else 0 := by
    intro a b hab
    refine wCoeff_of_eisensteinG_eq_sum_mul s ⟨2 ^ (m + 2), by rw [pow_succ']; omega⟩
      (by omega) d (fun pq ↦ 2 * pq.1) (fun pq ↦ 2 * pq.2)
      (fun pq _ ↦ ⟨pq.1, by ring⟩)
      (fun pq hpq ↦ by have := (Finset.mem_filter.mp hpq).2; omega)
      (fun pq _ ↦ ⟨pq.2, by ring⟩)
      (fun pq hpq ↦ by have := (Finset.mem_filter.mp hpq).2; omega)
      (fun pq hpq ↦ by
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hpq).1
        omega)
      hrec hab
  let innerSum : ℕ → ℕ → ℕ × ℕ → ℚ := fun a b pq ↦
    ∑ uv ∈ _root_.ModularForm.monomialBasisFinset (2 * pq.1) ×ˢ
        _root_.ModularForm.monomialBasisFinset (2 * pq.2),
      if uv.1.1 + uv.2.1 = a ∧ uv.1.2 + uv.2.2 = b then
        wCoeff uv.1.1 (2 * pq.1) * wCoeff uv.2.1 (2 * pq.2)
      else 0
  have innerSum_symm : ∀ a b p q : ℕ, innerSum a b (q, p) = innerSum a b (p, q) := by
    intro a b p q
    dsimp only [innerSum]
    refine Finset.sum_bij (fun uv _ ↦ (uv.2, uv.1)) ?_ ?_ ?_ ?_
    · intro uv huv
      rw [Finset.mem_product] at huv ⊢
      exact ⟨huv.2, huv.1⟩
    · intro uv₁ _ uv₂ _ heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro uv huv
      rw [Finset.mem_product] at huv
      exact ⟨(uv.2, uv.1), Finset.mem_product.mpr ⟨huv.2, huv.1⟩, rfl⟩
    · intro uv _
      dsimp only
      split_ifs
      · ring
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · rfl
  have hinner_nonneg : ∀ a b : ℕ, ∀ pq ∈ s, (0 : WithTop ℤ) ≤ v2 (innerSum a b pq) := by
    intro a b pq hpq
    have hpq_ant := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hpq).1
    have hpq_ge := (Finset.mem_filter.mp hpq).2
    refine v2_sum_ge _ _ fun uv _ ↦ ?_
    split_ifs
    · refine zero_le_v2_mul ?_ ?_
      · exact hnonneg (2 * pq.1) uv.1.1 ⟨pq.1, by ring⟩ (by omega) (by omega)
      · exact hnonneg (2 * pq.2) uv.2.1 ⟨pq.2, by ring⟩ (by omega) (by omega)
    · simp
  let diag : ℕ × ℕ := (2 ^ (m + 1), 2 ^ (m + 1))
  have hdiag_mem : diag ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_, ?_, ?_⟩
    · change 2 ^ (m + 1) + 2 ^ (m + 1) = n; omega
    · change 2 ≤ 2 ^ (m + 1); have : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m; omega
    · change 2 ≤ 2 ^ (m + 1); have : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m; omega
  have hoff_ge_one : ∀ a b : ℕ,
      (1 : WithTop ℤ) ≤ v2 (∑ pq ∈ s.erase diag, d pq * innerSum a b pq) := by
    intro a b
    let s_lt : Finset (ℕ × ℕ) := (s.erase diag).filter (fun pq ↦ pq.1 < pq.2)
    let s_gt : Finset (ℕ × ℕ) := (s.erase diag).filter (fun pq ↦ pq.2 < pq.1)
    have hdisj : Disjoint s_lt s_gt := by
      rw [Finset.disjoint_filter]
      intro pq _ h1 h2
      omega
    have hunion : s.erase diag = s_lt ∪ s_gt := by
      ext pq
      simp only [s_lt, s_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · intro h
        have hpq_ant := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp h.2).1
        have hne : pq.1 ≠ pq.2 := by
          intro heq
          apply h.1
          apply Prod.ext
          · change pq.1 = 2 ^ (m + 1); omega
          · change pq.2 = 2 ^ (m + 1); omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, hgt⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hswap : ∑ pq ∈ s_gt, d pq * innerSum a b pq = ∑ pq ∈ s_lt, d pq * innerSum a b pq := by
      refine Finset.sum_bij (fun pq _ ↦ (pq.2, pq.1)) ?_ ?_ ?_ ?_
      · intro pq hpq
        simp only [s_gt, s_lt, Finset.mem_filter, Finset.mem_erase] at hpq ⊢
        rcases hpq with ⟨⟨hne, hs⟩, hgt⟩
        have hs' := Finset.mem_filter.mp hs
        have hant := Finset.HasAntidiagonal.mem_antidiagonal.mp hs'.1
        refine ⟨⟨fun heq ↦ hne (Prod.ext (by
            have := congrArg Prod.snd heq; exact this) (by
            have := congrArg Prod.fst heq; exact this)),
          Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega),
            hs'.2.2, hs'.2.1⟩⟩, hgt⟩
      · intro pq₁ _ pq₂ _ heq
        exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      · intro pq hpq
        simp only [s_lt, s_gt, Finset.mem_filter, Finset.mem_erase] at hpq ⊢
        rcases hpq with ⟨⟨hne, hs⟩, hlt⟩
        have hs' := Finset.mem_filter.mp hs
        have hant := Finset.HasAntidiagonal.mem_antidiagonal.mp hs'.1
        exact ⟨(pq.2, pq.1), ⟨⟨fun heq ↦ hne (Prod.ext (by
            have := congrArg Prod.snd heq; exact this) (by
            have := congrArg Prod.fst heq; exact this)),
          Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega),
            hs'.2.2, hs'.2.1⟩⟩, hlt⟩, rfl⟩
      · intro pq _
        rw [hd_symm pq.2 pq.1, innerSum_symm a b pq.2 pq.1]
    rw [hunion, Finset.sum_union hdisj, hswap, ← two_mul]
    refine one_le_v2_two_mul (v2_sum_ge s_lt _ fun pq hpq ↦ ?_)
    have hpq_s : pq ∈ s := ((Finset.mem_erase.mp (Finset.mem_filter.mp hpq).1).2)
    exact zero_le_v2_mul (hd_nonneg pq) (hinner_nonneg a b pq hpq_s)
  have hd_diag_v2 : v2 (d diag) = 0 := by
    dsimp only [d, diag]
    have hnum_odd : Odd (3 * (2 * (2 ^ (m + 1) : ℤ) - 1) * (2 * (2 ^ (m + 1) : ℤ) - 1)) := by
      let t : ℤ := 2 ^ (m + 1)
      change Odd (3 * (2 * t - 1) * (2 * t - 1))
      refine ⟨6 * t * t - 6 * t + 1, ?_⟩
      ring
    exact v2_div_odd_eq_zero hnum_odd hL_odd
  let M := _root_.ModularForm.monomialBasisFinset (2 ^ (m + 2))
  let f : ℕ → ℕ → (ℕ × ℕ) × (ℕ × ℕ) → ℚ := fun a b uv ↦
    if uv.1.1 + uv.2.1 = a ∧ uv.1.2 + uv.2.2 = b then
      wCoeff uv.1.1 (2 ^ (m + 2)) * wCoeff uv.2.1 (2 ^ (m + 2))
    else 0
  have hf_symm : ∀ a b uv, f a b (uv.2, uv.1) = f a b uv := fun a b uv ↦ by
    dsimp only [f]
    split_ifs
    · ring
    · exact False.elim (by omega)
    · exact False.elim (by omega)
    · rfl
  have hf_nonneg : ∀ a b uv, (0 : WithTop ℤ) ≤ v2 (f a b uv) := fun a b uv ↦ by
    dsimp only [f]
    split_ifs
    · refine zero_le_v2_mul ?_ ?_
      · exact hnonneg (2 ^ (m + 2)) uv.1.1 ⟨2 ^ (m + 1), by omega⟩ hn4 (by omega)
      · exact hnonneg (2 ^ (m + 2)) uv.2.1 ⟨2 ^ (m + 1), by omega⟩ hn4 (by omega)
    · simp
  let P_lt := (M ×ˢ M).filter (fun uv ↦ uv.1.1 < uv.2.1)
  let P_gt := (M ×ˢ M).filter (fun uv ↦ uv.2.1 < uv.1.1)
  let P_eq := (M ×ˢ M).filter (fun uv ↦ uv.1.1 = uv.2.1)
  have hdiag_split : ∀ a b : ℕ,
      innerSum a b diag = 2 * (∑ uv ∈ P_lt, f a b uv) + ∑ uv ∈ P_eq, f a b uv := by
    intro a b
    have heq_sum : innerSum a b diag = ∑ uv ∈ M ×ˢ M, f a b uv := by
      dsimp only [innerSum, diag, M, f]
      rw [show 2 * 2 ^ (m + 1) = 2 ^ (m + 2) by rw [← pow_succ']]
    rw [heq_sum]
    have hpart1 : M ×ˢ M = (P_lt ∪ P_gt) ∪ P_eq := by
      ext uv
      simp only [P_lt, P_gt, P_eq, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h
        rcases lt_trichotomy uv.1.1 uv.2.1 with hlt | heq | hgt
        · exact Or.inl (Or.inl ⟨h, hlt⟩)
        · exact Or.inr ⟨h, heq⟩
        · exact Or.inl (Or.inr ⟨h, hgt⟩)
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hdisj12 : Disjoint P_lt P_gt := by
      rw [Finset.disjoint_filter]
      intro _ _ h1 h2; omega
    have hdisj123 : Disjoint (P_lt ∪ P_gt) P_eq := by
      rw [Finset.disjoint_left]
      intro uv h12 h3
      simp only [P_lt, P_gt, P_eq, Finset.mem_union, Finset.mem_filter] at h12 h3
      rcases h12 with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> omega
    have hswap_P : ∑ uv ∈ P_gt, f a b uv = ∑ uv ∈ P_lt, f a b uv := by
      refine Finset.sum_bij (fun uv _ ↦ (uv.2, uv.1)) ?_ ?_ ?_ ?_
      · intro uv huv
        simp only [P_gt, P_lt, Finset.mem_filter, Finset.mem_product] at huv ⊢
        exact ⟨⟨huv.1.2, huv.1.1⟩, huv.2⟩
      · intro uv₁ _ uv₂ _ heq
        exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      · intro uv huv
        simp only [P_lt, P_gt, Finset.mem_filter, Finset.mem_product] at huv ⊢
        exact ⟨(uv.2, uv.1), ⟨⟨huv.1.2, huv.1.1⟩, huv.2⟩, rfl⟩
      · intro uv _; exact (hf_symm a b uv).symm
    rw [hpart1, Finset.sum_union hdisj123, Finset.sum_union hdisj12, hswap_P, two_mul]
  have hP_lt_ge_one : ∀ a b : ℕ, (1 : WithTop ℤ) ≤ v2 (2 * ∑ uv ∈ P_lt, f a b uv) := fun a b ↦
    one_le_v2_two_mul (v2_sum_ge P_lt _ fun uv _ ↦ hf_nonneg a b uv)
  refine ⟨?_, ?_⟩
  · have hw_eq := hw_conv (2 ^ (m + 1)) 0 (by rw [pow_succ']; omega)
    change wCoeff (2 ^ (m + 1)) (2 ^ (m + 3)) = ∑ pq ∈ s, d pq * innerSum (2 ^ (m + 1)) 0 pq
      at hw_eq
    rw [hw_eq, ← Finset.add_sum_erase s _ hdiag_mem, hdiag_split (2 ^ (m + 1)) 0]
    let u₀ : (ℕ × ℕ) × (ℕ × ℕ) := ((2 ^ m, 0), (2 ^ m, 0))
    have hu₀_mem : u₀ ∈ P_eq := by
      simp only [P_eq, M, Finset.mem_filter, Finset.mem_product,
        _root_.ModularForm.mem_monomialBasisFinset_iff, u₀]
      have h4m : 4 * 2 ^ m = 2 ^ (m + 2) := by rw [pow_add]; ring
      exact ⟨⟨by omega, by omega⟩, trivial⟩
    have hP_eq_eval : ∑ uv ∈ P_eq, f (2 ^ (m + 1)) 0 uv =
        wCoeff (2 ^ m) (2 ^ (m + 2)) * wCoeff (2 ^ m) (2 ^ (m + 2)) := by
      rw [Finset.sum_eq_single u₀]
      · dsimp only [f, u₀]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by rw [pow_succ']; ring, rfl⟩ h)]
      · intro uv huv hne
        simp only [P_eq, M, Finset.mem_filter, Finset.mem_product,
          _root_.ModularForm.mem_monomialBasisFinset_iff] at huv
        dsimp only [f]
        split_ifs with hcond
        · exfalso
          apply hne
          have h11 : uv.1.1 = 2 ^ m := by
            have : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
            omega
          have h21 : uv.2.1 = 2 ^ m := by omega
          have h4m : 4 * 2 ^ m = 2 ^ (m + 2) := by rw [pow_add]; ring
          have h12 : uv.1.2 = 0 := by omega
          have h22 : uv.2.2 = 0 := by omega
          exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)
        · rfl
      · intro hnot; exact False.elim (hnot hu₀_mem)
    have hv_peq : v2 (∑ uv ∈ P_eq, f (2 ^ (m + 1)) 0 uv) = 0 := by
      rw [hP_eq_eval, v2_mul, hdiag0, zero_add]
    have hv_inner : v2 (2 * ∑ uv ∈ P_lt, f (2 ^ (m + 1)) 0 uv +
        ∑ uv ∈ P_eq, f (2 ^ (m + 1)) 0 uv) = 0 := by
      rw [add_comm, v2_add_eq_min_of_lt]
      · exact hv_peq
      · rw [hv_peq]
        exact pos_v2_of_one_le (hP_lt_ge_one (2 ^ (m + 1)) 0)
    have hv_diag : v2 (d diag * (2 * ∑ uv ∈ P_lt, f (2 ^ (m + 1)) 0 uv +
        ∑ uv ∈ P_eq, f (2 ^ (m + 1)) 0 uv)) = 0 := by
      rw [v2_mul, hd_diag_v2, hv_inner, zero_add]
    rw [v2_add_eq_min_of_lt]
    · exact hv_diag
    · rw [hv_diag]
      exact pos_v2_of_one_le (hoff_ge_one (2 ^ (m + 1)) 0)
  · intro a ha
    by_cases hex : ∃ b : ℕ, 4 * a + 6 * b = 2 ^ (m + 3)
    · rcases hex with ⟨b, hab⟩
      have hw_eq := hw_conv a b hab
      change wCoeff a (2 ^ (m + 3)) = ∑ pq ∈ s, d pq * innerSum a b pq at hw_eq
      rw [hw_eq, ← Finset.add_sum_erase s _ hdiag_mem, hdiag_split a b]
      have hv_peq : (1 : WithTop ℤ) ≤ v2 (∑ uv ∈ P_eq, f a b uv) := by
        refine v2_sum_ge P_eq _ fun uv huv ↦ ?_
        have heq_fst : uv.1.1 = uv.2.1 := (Finset.mem_filter.mp huv).2
        dsimp only [f]
        split_ifs with hcond
        · have hu_ne : uv.1.1 ≠ 2 ^ m := by
            intro heq
            apply ha
            have : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
            omega
          have h1 : (1 : WithTop ℤ) ≤ v2 (wCoeff uv.1.1 (2 ^ (m + 2))) :=
            one_le_v2_of_pos (hdiag_gt uv.1.1 hu_ne)
          have h2 : (0 : WithTop ℤ) ≤ v2 (wCoeff uv.2.1 (2 ^ (m + 2))) :=
            hnonneg (2 ^ (m + 2)) uv.2.1 ⟨2 ^ (m + 1), by omega⟩ hn4 (by omega)
          rw [v2_mul]
          simpa using add_le_add h1 h2
        · simp
      have hv_inner : (1 : WithTop ℤ) ≤
          v2 (2 * ∑ uv ∈ P_lt, f a b uv + ∑ uv ∈ P_eq, f a b uv) := by
        refine le_trans (le_min (hP_lt_ge_one a b) hv_peq) (min_v2_le_v2_add _ _)
      have hv_diag : (1 : WithTop ℤ) ≤ v2 (d diag *
          (2 * ∑ uv ∈ P_lt, f a b uv + ∑ uv ∈ P_eq, f a b uv)) := by
        rw [v2_mul, hd_diag_v2, zero_add]
        exact hv_inner
      exact pos_v2_of_one_le
        (le_trans (le_min hv_diag (hoff_ge_one a b)) (min_v2_le_v2_add _ _))
    · rw [wCoeff_eq_zero_of_not_exists hex, v2_zero]
      exact WithTop.coe_lt_top 0

end Papers.arxiv_2605_09738

end
