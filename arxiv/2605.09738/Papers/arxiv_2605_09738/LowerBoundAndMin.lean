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

public import Papers.arxiv_2605_09738.PowersOfTwo
public import Papers.arxiv_2605_09738.ModSixOneFour
public import Papers.arxiv_2605_09738.ModSixZero

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower Bound, Minimal Valuation Witnesses, and `MainResult`

This module combines the powers-of-two step and the lacunary recurrence analyses across all three
even residue classes modulo $6$ into a single strong induction over even $k \ge 4$, proving:

- `powers_of_two`: unconditional Proposition `Powers-of-2` for all $k = 2^{m + 2}$.
- `v2_wCoeff_ge_lambda`: universal lower bound $v_2(w(a, k)) \ge \lambda(k)$ for all even
  $k \ge 4$.
- `min_witness_part_a`: Proposition `Min-Witness` (a), including strictness below $\mu(k)$.
- `WCoeff_six_zero`, `v2_WCoeff_six_zero_ne_one`, `min_witness_part_b_false_at_six`: concrete
  counterexample at $n = 1$ ($k = 6$) to the unrestricted $v_2(W_{6n, 0}) = 1$ claim in
  Proposition `Min-Witness` (b), together with the sharp repair `min_witness_part_b` for all
  powers of two $n \ge 2$.
- `main_result` (plus `main_result_cases`, `main_result_padicValRat`, `main_result_finset_inf`):
  Theorem `MainResult`, $\min_a v_2(w(a, k)) = \lambda(k)$ for every even $k \ge 4$.

## Main declarations

- `WCoeff_of_eisensteinG_eq_sum_mul`: convolution extraction for $W_{k, b}$ across quadratic
  Eisenstein recurrences.
- `six_mul_mu_le_and_four_dvd`: admissibility of $b = \mu(k)$ in the $G_4^a G_6^b$ basis for every
  even non-power-of-two $k \ge 6$.
- `powers_of_two`, `v2_wCoeff_ge_lambda`, `min_witness_part_a`, `min_witness_part_b`,
  `WCoeff_six_zero`, `v2_WCoeff_six_zero_ne_one`, `min_witness_part_b_false_at_six`,
  `main_result`, `main_result_cases`, `main_result_padicValRat`, `main_result_finset_inf`.

## Source correspondence

- `EisenRecCoefv3.tex`:
  - Section 1 (`\label{MainResult}`, lines 69–78).
  - Section 2 (`\label{Powers-of-2}`, lines 104–126).
  - Section 3 (lines 131–317): inductive proof of $v_2(w(a, k)) \ge \lambda(k)$.
  - Section 4 (`\label{attain-min}`, lines 319–394).

## Formalization Notes

- `EisenRecCoefv3.tex` (`\label{Min-Witness}`(b), lines 345–346,
  381): Proposition `Min-Witness`(b) states $v_2(W_{6n, 0}) = 1$ for every power of two $n$,
  which fails at $n = 1$ ($k = 6$) because $4 \nmid 6$ gives $W_{6, 0} = 0$ and
  $v_2(W_{6, 0}) = \infty \neq 1$. See `WCoeff_six_zero`, `v2_WCoeff_six_zero_ne_one`,
  `min_witness_part_b_false_at_six`, and the sharp statement `min_witness_part_b` requiring
  $n \ge 2$ (as used inside the paper's own proof at line 381 and in Section 5).
-/

public noncomputable section

namespace Papers.arxiv_2605_09738

open UpperHalfPlane _root_.ModularForm

/-- Decidability of `IsPowerOfTwo` via `Nat.popcount`. -/
instance instDecidableIsPowerOfTwo : DecidablePred IsPowerOfTwo :=
  fun n ↦ decidable_of_iff (n.popcount = 1) popcount_eq_one_iff_isPowerOfTwo

/-! ### 1. Convolution Formula for $W_{k, b}$ and Valuation Helpers -/

private lemma coe_add_one_le_iff {q : ℚ} {a : ℤ} :
    (((a + 1 : ℤ) : ℤ) : WithTop ℤ) ≤ v2 q ↔ (a : WithTop ℤ) < v2 q := by
  rw [coe_le_v2_iff, coe_lt_v2_iff]
  constructor <;> rintro (rfl | h)
  · exact Or.inl rfl
  · exact Or.inr (by omega)
  · exact Or.inl rfl
  · exact Or.inr (by omega)

private lemma coe_le_add_three_of_le {c x y : ℚ} {lc ax bx : ℤ}
    (hc : (lc : WithTop ℤ) ≤ v2 c) (hx : (ax : WithTop ℤ) ≤ v2 x)
    (hy : (bx : WithTop ℤ) ≤ v2 y) :
    ((lc + ax + bx : ℤ) : WithTop ℤ) ≤ v2 (c * (x * y)) := by
  rw [v2_mul, v2_mul, ← add_assoc, WithTop.coe_add, WithTop.coe_add]
  exact add_le_add (add_le_add hc hx) hy

private lemma coe_lt_add_three_of_lt_mid {c x y : ℚ} {lc ax bx : ℤ}
    (hc : (lc : WithTop ℤ) ≤ v2 c) (hx : (ax : WithTop ℤ) < v2 x)
    (hy : (bx : WithTop ℤ) ≤ v2 y) :
    ((lc + ax + bx : ℤ) : WithTop ℤ) < v2 (c * (x * y)) := by
  have hx1 : ((ax + 1 : ℤ) : WithTop ℤ) ≤ v2 x := coe_add_one_le_iff.mpr hx
  have hle := coe_le_add_three_of_le hc hx1 hy
  exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hle

private lemma coe_lt_add_three_of_lt_right {c x y : ℚ} {lc ax bx : ℤ}
    (hc : (lc : WithTop ℤ) ≤ v2 c) (hx : (ax : WithTop ℤ) ≤ v2 x)
    (hy : (bx : WithTop ℤ) < v2 y) :
    ((lc + ax + bx : ℤ) : WithTop ℤ) < v2 (c * (x * y)) := by
  have hy1 : ((bx + 1 : ℤ) : WithTop ℤ) ≤ v2 y := coe_add_one_le_iff.mpr hy
  have hle := coe_le_add_three_of_le hc hx hy1
  exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hle

private lemma v2_eq_coe_sub_of_add_eq {c : ℚ} {a m : ℤ}
    (h : v2 c + (a : WithTop ℤ) = (m : WithTop ℤ)) :
    v2 c = ((m - a : ℤ) : WithTop ℤ) := by
  by_cases hc : c = 0
  · simp [hc] at h
  · rw [v2_of_ne_zero hc, ← WithTop.coe_add, WithTop.coe_inj] at h
    rw [v2_of_ne_zero hc, WithTop.coe_inj]
    omega

private lemma v2_eq_coe_sub_two_of_add_eq {c : ℚ} {a b m : ℤ}
    (h : v2 c + (a : WithTop ℤ) + (b : WithTop ℤ) = (m : WithTop ℤ)) :
    v2 c = ((m - a - b : ℤ) : WithTop ℤ) := by
  by_cases hc : c = 0
  · simp [hc] at h
  · rw [v2_of_ne_zero hc, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_inj] at h
    rw [v2_of_ne_zero hc, WithTop.coe_inj]
    omega

private lemma coe_le_v2_of_coe_add_one_le {c : ℚ} {a b m : ℤ}
    (h : (m : WithTop ℤ) + 1 ≤ v2 c + (a : WithTop ℤ) + (b : WithTop ℤ)) :
    ((m + 1 - a - b : ℤ) : WithTop ℤ) ≤ v2 c := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [v2_of_ne_zero hc, show (1 : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) from rfl,
      ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at h
    rw [v2_of_ne_zero hc, WithTop.coe_le_coe]
    omega

private lemma one_le_v2_two_mul {q : ℚ} (hq : (0 : WithTop ℤ) ≤ v2 q) :
    (1 : WithTop ℤ) ≤ v2 (2 * q) := by
  rw [v2_mul, v2_two]
  simpa using add_le_add_right hq (1 : WithTop ℤ)

private lemma two_le_v2_two_mul {q : ℚ} (hq : (1 : WithTop ℤ) ≤ v2 q) :
    (2 : WithTop ℤ) ≤ v2 (2 * q) := by
  rw [v2_mul, v2_two]
  exact add_le_add (le_refl (1 : WithTop ℤ)) hq

/-- **Convolution formula for $W_{k, b}$**: whenever $G_k = \sum_{i \in s} d_i G_{A_i} G_{B_i}$
with $A_i + B_i = k$ even $\ge 4$, every on-support $W_{k, b}$ expands as the antidiagonal
convolution over $u + v = b$ of $W_{A_i, u} W_{B_i, v}$. -/
theorem WCoeff_of_eisensteinG_eq_sum_mul {ι : Type*} (s : Finset ι) {k : ℕ}
    (hk : Even k) (hk4 : 4 ≤ k) (d : ι → ℚ) (A B : ι → ℕ)
    (hA_even : ∀ i ∈ s, Even (A i)) (hA_four : ∀ i ∈ s, 4 ≤ A i)
    (hB_even : ∀ i ∈ s, Even (B i)) (hB_four : ∀ i ∈ s, 4 ≤ B i)
    (hAB : ∀ i ∈ s, A i + B i = k)
    (hrec : ∀ τ : ℍ, _root_.ModularForm.eisensteinG (by omega : 3 ≤ k) τ =
      ∑ i ∈ s.attach, ((d i.1 : ℚ) : ℂ) *
        _root_.ModularForm.eisensteinG (by have := hA_four i.1 i.2; omega : 3 ≤ A i.1) τ *
        _root_.ModularForm.eisensteinG (by have := hB_four i.1 i.2; omega : 3 ≤ B i.1) τ)
    {b : ℕ} (hb : 6 * b ≤ k) (h4 : 4 ∣ k - 6 * b) :
    WCoeff k b = ∑ i ∈ s, d i *
      ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal b, WCoeff (A i) uv.1 * WCoeff (B i) uv.2 := by
  classical
  let a : ℕ := (k - 6 * b) / 4
  have hab : 4 * a + 6 * b = k := by dsimp [a]; omega
  rw [WCoeff_eq_wCoeff hab,
    wCoeff_of_eisensteinG_eq_sum_mul s hk hk4 d A B hA_even hA_four hB_even hB_four hAB hrec hab]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  congr 1
  let P := _root_.ModularForm.monomialBasisFinset (A i) ×ˢ
    _root_.ModularForm.monomialBasisFinset (B i)
  let S₁ := P.filter (fun uv ↦ uv.1.1 + uv.2.1 = a ∧ uv.1.2 + uv.2.2 = b)
  let S₂ := (Finset.HasAntidiagonal.antidiagonal b).filter
    (fun uv : ℕ × ℕ ↦ (6 * uv.1 ≤ A i ∧ 4 ∣ A i - 6 * uv.1) ∧
      (6 * uv.2 ≤ B i ∧ 4 ∣ B i - 6 * uv.2))
  have hL : (∑ uv ∈ P,
      if uv.1.1 + uv.2.1 = a ∧ uv.1.2 + uv.2.2 = b then
        wCoeff uv.1.1 (A i) * wCoeff uv.2.1 (B i)
      else 0) = ∑ uv ∈ S₁, wCoeff uv.1.1 (A i) * wCoeff uv.2.1 (B i) := by
    rw [Finset.sum_filter]
  have hR : (∑ uv ∈ Finset.HasAntidiagonal.antidiagonal b, WCoeff (A i) uv.1 * WCoeff (B i) uv.2) =
      ∑ uv ∈ S₂, WCoeff (A i) uv.1 * WCoeff (B i) uv.2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.HasAntidiagonal.antidiagonal b)
      (fun uv : ℕ × ℕ ↦ (6 * uv.1 ≤ A i ∧ 4 ∣ A i - 6 * uv.1) ∧
        (6 * uv.2 ≤ B i ∧ 4 ∣ B i - 6 * uv.2))]
    have hzero : ∑ uv ∈ (Finset.HasAntidiagonal.antidiagonal b).filter
        (fun uv : ℕ × ℕ ↦ ¬ ((6 * uv.1 ≤ A i ∧ 4 ∣ A i - 6 * uv.1) ∧
          (6 * uv.2 ≤ B i ∧ 4 ∣ B i - 6 * uv.2))),
        WCoeff (A i) uv.1 * WCoeff (B i) uv.2 = 0 := by
      refine Finset.sum_eq_zero fun uv huv ↦ ?_
      rw [Finset.mem_filter, not_and_or] at huv
      rcases huv.2 with hno | hno
      · rw [WCoeff_eq_zero_of_not hno, zero_mul]
      · rw [WCoeff_eq_zero_of_not hno, mul_zero]
    rw [hzero, add_zero]
  rw [hL, hR]
  refine Finset.sum_bij (fun uv _ ↦ (uv.1.2, uv.2.2)) ?_ ?_ ?_ ?_
  · intro uv huv
    rw [Finset.mem_filter, Finset.mem_product, _root_.ModularForm.mem_monomialBasisFinset_iff,
      _root_.ModularForm.mem_monomialBasisFinset_iff] at huv
    refine Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr huv.2.2,
      ⟨by omega, ⟨uv.1.1, by omega⟩⟩, ⟨by omega, ⟨uv.2.1, by omega⟩⟩⟩
  · intro uv₁ huv₁ uv₂ huv₂ heq
    rw [Finset.mem_filter, Finset.mem_product, _root_.ModularForm.mem_monomialBasisFinset_iff,
      _root_.ModularForm.mem_monomialBasisFinset_iff] at huv₁ huv₂
    obtain ⟨h12, h22⟩ := Prod.mk.inj heq
    exact Prod.ext (Prod.ext (by omega) h12) (Prod.ext (by omega) h22)
  · intro uv huv
    rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at huv
    have hAB_eq := hAB i hi
    rcases huv.2.1.2 with ⟨qa, hqa⟩
    rcases huv.2.2.2 with ⟨qb, hqb⟩
    refine ⟨(((A i - 6 * uv.1) / 4, uv.1), ((B i - 6 * uv.2) / 4, uv.2)), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product, _root_.ModularForm.mem_monomialBasisFinset_iff,
      _root_.ModularForm.mem_monomialBasisFinset_iff]
    dsimp only
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, huv.1⟩⟩
  · intro uv huv
    rw [Finset.mem_filter, Finset.mem_product, _root_.ModularForm.mem_monomialBasisFinset_iff,
      _root_.ModularForm.mem_monomialBasisFinset_iff] at huv
    rw [wCoeff_eq_WCoeff huv.1.1, wCoeff_eq_WCoeff huv.1.2]

/-- For every even non-power-of-two $k \ge 6$, the exponent $b = \mu(k)$ is admissible in the
$G_4^a G_6^b$ basis: $6 \mu(k) \le k$ and $4 \mid k - 6 \mu(k)$. -/
theorem six_mul_mu_le_and_four_dvd {k : ℕ} (hk : Even k) (hk6 : 6 ≤ k)
    (hk2 : ¬ IsPowerOfTwo k) : 6 * mu k ≤ k ∧ 4 ∣ k - 6 * mu k := by
  have hk0 : k ≠ 0 := by omega
  have hv1 : 1 ≤ multiplicity 2 k := by
    rcases hk with ⟨m, rfl⟩
    exact (multiplicity_dvd_iff_le hk0).mp ⟨m, by ring⟩
  set v : ℕ := multiplicity 2 k
  obtain ⟨q, hq⟩ : 2 ^ v ∣ k := (multiplicity_dvd_iff_le hk0).mpr le_rfl
  have hq_odd : q % 2 = 1 := by
    by_contra h
    rcases (by omega : 2 ∣ q) with ⟨t, rfl⟩
    have hd : 2 ^ (v + 1) ∣ k := ⟨t, by rw [hq, pow_succ']; ring⟩
    have hle := (multiplicity_dvd_iff_le hk0).mp hd
    omega
  have hq_ne1 : q ≠ 1 := fun h1 ↦ hk2 ((isPowerOfTwo_def k).mpr ⟨v, by rw [hq, h1, mul_one]⟩)
  have hq3 : 3 ≤ q := by omega
  rw [mu_of_not_isPowerOfTwo hk2]
  have h2pow : 2 * 2 ^ (v - 1) = 2 ^ v := by
    rw [← pow_succ', show v - 1 + 1 = v by omega]
  have h6mu : 6 * 2 ^ (v - 1) = 3 * 2 ^ v := by omega
  have hle : 6 * 2 ^ (v - 1) ≤ k := by rw [h6mu, hq]; nlinarith
  have hdvd : 4 ∣ k - 6 * 2 ^ (v - 1) := by
    rcases (by omega : 2 ∣ q - 3) with ⟨r, hr⟩
    rcases (by omega : 2 ∣ 2 ^ v) with ⟨s, hs⟩
    refine ⟨r * s, ?_⟩
    have hsub : k - 6 * 2 ^ (v - 1) = 2 ^ v * (q - 3) := by
      rw [h6mu, hq, Nat.mul_sub, mul_comm 3 (2 ^ v)]
    rw [hsub, hs, hr]
    ring
  exact ⟨hle, hdvd⟩

/-! ### 2. Generic Non-Power-of-Two Step and Dyadic $6n$ Step -/

private lemma symm_antidiagonal_sum (P Q b : ℕ) :
    ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal b, WCoeff P uv.1 * WCoeff Q uv.2 =
      ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal b, WCoeff Q uv.1 * WCoeff P uv.2 := by
  refine Finset.sum_bij (fun uv _ ↦ (uv.2, uv.1)) ?_ ?_ ?_ ?_
  · intro uv huv
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv ⊢; omega
  · intro uv₁ _ uv₂ _ heq
    exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
  · intro uv huv
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    exact ⟨(uv.2, uv.1), Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), rfl⟩
  · intro _ _; ring

private lemma nonpow2_step_of_paired_analysis (s : Finset ℕ) {k : ℕ} (hk : Even k) (hk6 : 6 ≤ k)
    (hk2 : ¬ IsPowerOfTwo k) (c : ℕ → ℚ) (A B : ℕ → ℕ)
    (hA_even : ∀ j ∈ s, Even (A j)) (hA_four : ∀ j ∈ s, 4 ≤ A j) (hA_lt : ∀ j ∈ s, A j < k)
    (hB_even : ∀ j ∈ s, Even (B j)) (hB_four : ∀ j ∈ s, 4 ≤ B j) (hB_lt : ∀ j ∈ s, B j < k)
    (hAB : ∀ j ∈ s, A j + B j = k)
    (hrec : ∀ τ : ℍ, _root_.ModularForm.eisensteinG (by omega : 3 ≤ k) τ =
      ∑ j ∈ s.attach, ((c j.1 : ℚ) : ℂ) *
        _root_.ModularForm.eisensteinG (by have := hA_four j.1 j.2; omega : 3 ≤ A j.1) τ *
        _root_.ModularForm.eisensteinG (by have := hB_four j.1 j.2; omega : 3 ≤ B j.1) τ)
    (hih_ge : ∀ k' : ℕ, Even k' → 4 ≤ k' → k' < k → ∀ b : ℕ,
      ((lambda k' : ℤ) : WithTop ℤ) ≤ v2 (WCoeff k' b))
    (hih_pow2 : ∀ k' : ℕ, Even k' → 4 ≤ k' → k' < k → IsPowerOfTwo k' →
      v2 (WCoeff k' 0) = 0 ∧ ∀ b : ℕ, b ≠ 0 → (0 : WithTop ℤ) < v2 (WCoeff k' b))
    (hih_npow2 : ∀ k' : ℕ, Even k' → 6 ≤ k' → k' < k → ¬ IsPowerOfTwo k' →
      v2 (WCoeff k' (mu k')) = ((lambda k' : ℤ) : WithTop ℤ) ∧
        ∀ b : ℕ, b < mu k' → ((lambda k' : ℤ) : WithTop ℤ) < v2 (WCoeff k' b))
    {j₀ : ℕ} (hj₀ : j₀ ∈ s) {P Q : ℕ}
    (hP_pow : IsPowerOfTwo P) (hQ_npow : ¬ IsPowerOfTwo Q)
    (hPQ : (A j₀ = P ∧ B j₀ = Q) ∨ (A j₀ = Q ∧ B j₀ = P))
    (hmu_eq : mu Q = mu k)
    (hc_j0 : v2 (c j₀) + ((lambda Q : ℤ) : WithTop ℤ) = ((lambda k : ℤ) : WithTop ℤ))
    (hother : ∀ j ∈ s, j ≠ j₀ →
      ((lambda k : ℤ) + 1 : WithTop ℤ) ≤
          v2 (c j) + ((lambda (A j) : ℤ) : WithTop ℤ) + ((lambda (B j) : ℤ) : WithTop ℤ) ∨
        (v2 (c j) + ((lambda (A j) : ℤ) : WithTop ℤ) + ((lambda (B j) : ℤ) : WithTop ℤ) =
            ((lambda k : ℤ) : WithTop ℤ) ∧
          mu k < mu (A j) + mu (B j))) :
    (∀ b : ℕ, ((lambda k : ℤ) : WithTop ℤ) ≤ v2 (WCoeff k b)) ∧
      v2 (WCoeff k (mu k)) = ((lambda k : ℤ) : WithTop ℤ) ∧
      ∀ b : ℕ, b < mu k → ((lambda k : ℤ) : WithTop ℤ) < v2 (WCoeff k b) := by
  have hP_prop : Even P ∧ 4 ≤ P ∧ P < k := by
    rcases hPQ with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact ⟨hA_even j₀ hj₀, hA_four j₀ hj₀, hA_lt j₀ hj₀⟩
    · exact ⟨hB_even j₀ hj₀, hB_four j₀ hj₀, hB_lt j₀ hj₀⟩
  have hQ_prop : Even Q ∧ 4 ≤ Q ∧ Q < k := by
    rcases hPQ with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact ⟨hB_even j₀ hj₀, hB_four j₀ hj₀, hB_lt j₀ hj₀⟩
    · exact ⟨hA_even j₀ hj₀, hA_four j₀ hj₀, hA_lt j₀ hj₀⟩
  have hQ6 : 6 ≤ Q := by
    rcases hQ_prop.1 with ⟨m, hm⟩
    have h4ne : Q ≠ 4 := fun h4 ↦ hQ_npow (h4 ▸ isPowerOfTwo_two_pow 2)
    omega
  obtain ⟨hP0, hP_pos⟩ := hih_pow2 P hP_prop.1 hP_prop.2.1 hP_prop.2.2 hP_pow
  obtain ⟨hQ_mu, hQ_lt⟩ := hih_npow2 Q hQ_prop.1 hQ6 hQ_prop.2.2 hQ_npow
  have hcj₀_eq := v2_eq_coe_sub_of_add_eq hc_j0
  have hcj₀_le : (((lambda k : ℤ) - (lambda Q : ℤ) : ℤ) : WithTop ℤ) ≤ v2 (c j₀) := by
    rw [hcj₀_eq]
  let term : ℕ → ℕ → ℚ := fun b j ↦
    c j * ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal b, WCoeff (A j) uv.1 * WCoeff (B j) uv.2
  have hterm_j0_eq : ∀ b : ℕ, term b j₀ =
      ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal b, c j₀ * (WCoeff P uv.1 * WCoeff Q uv.2) := by
    intro b
    dsimp [term]
    rcases hPQ with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · rw [hA, hB, Finset.mul_sum]
    · rw [hA, hB, symm_antidiagonal_sum, Finset.mul_sum]
  have hterm_j0_ge : ∀ b : ℕ, ((lambda k : ℤ) : WithTop ℤ) ≤ v2 (term b j₀) := by
    intro b
    rw [hterm_j0_eq b]
    refine v2_sum_ge _ _ fun uv _ ↦ ?_
    have h1 : ((0 : ℤ) : WithTop ℤ) ≤ v2 (WCoeff P uv.1) := by
      simpa [lambda_of_isPowerOfTwo hP_pow] using
        hih_ge P hP_prop.1 hP_prop.2.1 hP_prop.2.2 uv.1
    have h2 := hih_ge Q hQ_prop.1 hQ_prop.2.1 hQ_prop.2.2 uv.2
    simpa [sub_add_cancel] using coe_le_add_three_of_le hcj₀_le h1 h2
  have hterm_other_ge : ∀ b : ℕ, ∀ j ∈ s, j ≠ j₀ →
      ((lambda k : ℤ) : WithTop ℤ) ≤ v2 (term b j) ∧
        (b ≤ mu k → (((lambda k : ℤ) + 1 : ℤ) : WithTop ℤ) ≤ v2 (term b j)) := by
    intro b j hj hjne
    have hle_j : ∀ lc : ℤ, (lc : WithTop ℤ) ≤ v2 (c j) →
        ((lc + (lambda (A j) : ℤ) + (lambda (B j) : ℤ) : ℤ) : WithTop ℤ) ≤ v2 (term b j) := by
      intro lc hlc
      dsimp [term]
      rw [Finset.mul_sum]
      refine v2_sum_ge _ _ fun uv _ ↦ coe_le_add_three_of_le hlc
        (hih_ge (A j) (hA_even j hj) (hA_four j hj) (hA_lt j hj) uv.1)
        (hih_ge (B j) (hB_even j hj) (hB_four j hj) (hB_lt j hj) uv.2)
    rcases hother j hj hjne with hgt | ⟨heq, hmu_lt⟩
    · have hlc := coe_le_v2_of_coe_add_one_le hgt
      have h1 := hle_j _ hlc
      have hsum_eq :
          (lambda k : ℤ) + 1 - (lambda (A j) : ℤ) - (lambda (B j) : ℤ) +
            (lambda (A j) : ℤ) + (lambda (B j) : ℤ) = (lambda k : ℤ) + 1 := by ring
      rw [hsum_eq] at h1
      exact ⟨le_trans (WithTop.coe_le_coe.mpr (by omega)) h1, fun _ ↦ h1⟩
    · have hlc_eq := v2_eq_coe_sub_two_of_add_eq heq
      have hlc_le :
          (((lambda k : ℤ) - (lambda (A j) : ℤ) - (lambda (B j) : ℤ) : ℤ) : WithTop ℤ) ≤
            v2 (c j) := by rw [hlc_eq]
      have hge := hle_j _ hlc_le
      have hsum_eq :
          (lambda k : ℤ) - (lambda (A j) : ℤ) - (lambda (B j) : ℤ) +
            (lambda (A j) : ℤ) + (lambda (B j) : ℤ) = (lambda k : ℤ) := by ring
      rw [hsum_eq] at hge
      refine ⟨hge, fun hb_le ↦ ?_⟩
      dsimp [term]
      rw [Finset.mul_sum]
      refine v2_sum_ge _ _ fun uv huv ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
      have hlt_or : uv.1 < mu (A j) ∨ uv.2 < mu (B j) := by omega
      apply coe_add_one_le_iff.mpr
      rw [← hsum_eq]
      rcases hlt_or with hu | hv
      · have hAnp : ¬ IsPowerOfTwo (A j) := fun hp ↦ by rw [mu_of_isPowerOfTwo hp] at hu; omega
        have hA6 : 6 ≤ A j := by
          rcases hA_even j hj with ⟨m, hm⟩
          have h4ne : A j ≠ 4 := fun h4 ↦ hAnp (h4 ▸ isPowerOfTwo_two_pow 2)
          have h4 := hA_four j hj
          omega
        exact coe_lt_add_three_of_lt_mid hlc_le
          ((hih_npow2 (A j) (hA_even j hj) hA6 (hA_lt j hj) hAnp).2 uv.1 hu)
          (hih_ge (B j) (hB_even j hj) (hB_four j hj) (hB_lt j hj) uv.2)
      · have hBnp : ¬ IsPowerOfTwo (B j) := fun hp ↦ by rw [mu_of_isPowerOfTwo hp] at hv; omega
        have hB6 : 6 ≤ B j := by
          rcases hB_even j hj with ⟨m, hm⟩
          have h4ne : B j ≠ 4 := fun h4 ↦ hBnp (h4 ▸ isPowerOfTwo_two_pow 2)
          have h4 := hB_four j hj
          omega
        exact coe_lt_add_three_of_lt_right hlc_le
          (hih_ge (A j) (hA_even j hj) (hA_four j hj) (hA_lt j hj) uv.1)
          ((hih_npow2 (B j) (hB_even j hj) hB6 (hB_lt j hj) hBnp).2 uv.2 hv)
  refine ⟨?_, ?_, ?_⟩
  · intro b
    by_cases hsupp : 6 * b ≤ k ∧ 4 ∣ k - 6 * b
    · rw [WCoeff_of_eisensteinG_eq_sum_mul s hk (by omega) c A B
        hA_even hA_four hB_even hB_four hAB hrec hsupp.1 hsupp.2]
      refine v2_sum_ge s (term b) fun j hj ↦ ?_
      by_cases hj_eq : j = j₀
      · subst hj_eq; exact hterm_j0_ge b
      · exact (hterm_other_ge b j hj hj_eq).1
    · rw [WCoeff_eq_zero_of_not hsupp, v2_zero]
      exact le_top
  · obtain ⟨hmu_le, hmu_dvd⟩ := six_mul_mu_le_and_four_dvd hk hk6 hk2
    rw [WCoeff_of_eisensteinG_eq_sum_mul s hk (by omega) c A B
      hA_even hA_four hB_even hB_four hAB hrec hmu_le hmu_dvd]
    refine v2_sum_eq_of_unique_min s (term (mu k)) hj₀ ?_ fun j hj hjne ↦
      coe_add_one_le_iff.mp ((hterm_other_ge (mu k) j hj hjne).2 le_rfl)
    rw [hterm_j0_eq (mu k)]
    refine v2_sum_eq_of_unique_min _ _ (i₀ := (0, mu k))
      (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add (mu k))) ?_ ?_
    · rw [v2_mul, v2_mul, hP0, ← hmu_eq, hQ_mu, zero_add, hc_j0]
    · intro uv huv hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
      have hu0 : uv.1 ≠ 0 := by
        intro h0
        apply hne
        exact Prod.ext h0 (by omega)
      simpa [sub_add_cancel] using coe_lt_add_three_of_lt_mid hcj₀_le (hP_pos uv.1 hu0)
        (hih_ge Q hQ_prop.1 hQ_prop.2.1 hQ_prop.2.2 uv.2)
  · intro b hb
    by_cases hsupp : 6 * b ≤ k ∧ 4 ∣ k - 6 * b
    · rw [WCoeff_of_eisensteinG_eq_sum_mul s hk (by omega) c A B
        hA_even hA_four hB_even hB_four hAB hrec hsupp.1 hsupp.2]
      apply coe_add_one_le_iff.mp
      refine v2_sum_ge s (term b) fun j hj ↦ ?_
      by_cases hj_eq : j = j₀
      · subst hj_eq
        rw [hterm_j0_eq b]
        refine v2_sum_ge _ _ fun uv huv ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
        apply coe_add_one_le_iff.mpr
        rw [← show (lambda k : ℤ) - (lambda Q : ℤ) + 0 + (lambda Q : ℤ) = (lambda k : ℤ) by ring]
        by_cases hu0 : uv.1 = 0
        · have hv_eq : uv.2 = b := by omega
          rw [hu0, hv_eq]
          exact coe_lt_add_three_of_lt_right hcj₀_le (le_of_eq hP0.symm)
            (hQ_lt b (hmu_eq.symm ▸ hb))
        · exact coe_lt_add_three_of_lt_mid hcj₀_le (hP_pos uv.1 hu0)
            (hih_ge Q hQ_prop.1 hQ_prop.2.1 hQ_prop.2.2 uv.2)
      · exact (hterm_other_ge b j hj hj_eq).2 hb.le
    · rw [WCoeff_eq_zero_of_not hsupp, v2_zero]
      exact WithTop.coe_lt_top _

private lemma six_mul_pow2_step {m : ℕ} (hm : 1 ≤ m)
    (hih_ge : ∀ k' : ℕ, Even k' → 4 ≤ k' → k' < 6 * 2 ^ m → ∀ b : ℕ,
      ((lambda k' : ℤ) : WithTop ℤ) ≤ v2 (WCoeff k' b))
    (hih_pow2 : ∀ k' : ℕ, Even k' → 4 ≤ k' → k' < 6 * 2 ^ m → IsPowerOfTwo k' →
      v2 (WCoeff k' 0) = 0 ∧ ∀ b : ℕ, b ≠ 0 → (0 : WithTop ℤ) < v2 (WCoeff k' b))
    (hih_six_pow2 : ∀ k' : ℕ, Even k' → 4 ≤ k' → k' < 6 * 2 ^ m →
      ∀ n' : ℕ, IsPowerOfTwo n' → 2 ≤ n' → k' = 6 * n' →
        v2 (WCoeff k' n') = 0 ∧ v2 (WCoeff k' 0) = 1 ∧
          ∀ b : ℕ, b ≠ 0 → b ≠ n' → (1 : WithTop ℤ) < v2 (WCoeff k' b)) :
    let n := 2 ^ m
    v2 (WCoeff (6 * n) n) = 0 ∧ v2 (WCoeff (6 * n) 0) = 1 ∧
      ∀ b : ℕ, b ≠ 0 → b ≠ n → (1 : WithTop ℤ) < v2 (WCoeff (6 * n) b) := by
  intro n
  have hn_pow : IsPowerOfTwo n := isPowerOfTwo_two_pow m
  have hn2 : 2 ≤ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have h2n_pow : IsPowerOfTwo (2 * n) := isPowerOfTwo_two_mul_iff.mpr hn_pow
  have h4n_pow : IsPowerOfTwo (4 * n) := by
    rw [show 4 * n = 2 * (2 * n) by ring]
    exact isPowerOfTwo_two_mul_iff.mpr h2n_pow
  have h2m_split : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ', show m - 1 + 1 = m by omega]
  have h6n_even : Even (6 * n) := ⟨3 * n, by ring⟩
  have h3n_even : Even (3 * n) := ⟨3 * 2 ^ (m - 1), by dsimp only [n]; rw [h2m_split]; ring⟩
  have h3n_prop :
      v2 (WCoeff (3 * n) (n / 2)) = 0 ∧
      (1 : WithTop ℤ) ≤ v2 (WCoeff (3 * n) 0) ∧
      (∀ u : ℕ, u ≠ 0 → u ≠ n / 2 → (1 : WithTop ℤ) < v2 (WCoeff (3 * n) u)) ∧
      (∀ u : ℕ, (0 : WithTop ℤ) ≤ v2 (WCoeff (3 * n) u)) := by
    have h0 : ∀ u : ℕ, (0 : WithTop ℤ) ≤ v2 (WCoeff (3 * n) u) := fun u ↦ by
      have hlam := (lambda_and_mu_three_mul_two_pow hm).1
      have hge := hih_ge (3 * n) h3n_even (by omega) (by omega) u
      dsimp only [n] at hge
      rwa [hlam] at hge
    by_cases hm1 : m = 1
    · have hn_eq : n = 2 := by dsimp [n]; rw [hm1]; norm_num
      rw [hn_eq]
      refine ⟨v2_WCoeff_six_one, ?_, ?_, ?_⟩
      · have hnot : ¬ (6 * 0 ≤ 6 ∧ 4 ∣ 6 - 6 * 0) := by omega
        rw [WCoeff_eq_zero_of_not hnot, v2_zero]
        exact le_top
      · intro u hu0 hu1
        have hnot : ¬ (6 * u ≤ 6 ∧ 4 ∣ 6 - 6 * u) := by omega
        rw [WCoeff_eq_zero_of_not hnot, v2_zero]
        exact WithTop.coe_lt_top 1
      · simpa [hn_eq] using h0
    · have hm2 : 2 ≤ m := by omega
      let n' : ℕ := 2 ^ (m - 1)
      have hn'_eq : n' = n / 2 := by
        dsimp [n', n]
        omega
      have hn'2 : 2 ≤ n' := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h3n_eq : 3 * n = 6 * n' := by dsimp [n, n']; rw [h2m_split]; ring
      obtain ⟨h_mid, h_z, h_gt⟩ :=
        hih_six_pow2 (3 * n) h3n_even (by omega) (by omega) n' (isPowerOfTwo_two_pow (m - 1))
          hn'2 h3n_eq
      rw [← hn'_eq]
      exact ⟨h_mid, le_of_eq h_z.symm, h_gt, h0⟩
  rcases h3n_prop with ⟨h3n_mid, h3n_zero, h3n_gt, h3n_ge⟩
  have h3n_pos : ∀ u : ℕ, u < n / 2 → (0 : WithTop ℤ) < v2 (WCoeff (3 * n) u) := fun u hu ↦ by
    by_cases hu0 : u = 0
    · subst hu0
      exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by decide : (0 : ℤ) < 1)) h3n_zero
    · exact lt_trans (WithTop.coe_lt_coe.mpr (by decide : (0 : ℤ) < 1)) (h3n_gt u hu0 hu.ne)
  obtain ⟨_, hmu6, _, hmu3, ⟨hmid_mem, h2half, hA_mid, hB_mid, hv_mid⟩,
      ⟨hbnd_mem, hA_bnd, hB_bnd, _, _, hv_bnd⟩, hpair⟩ := six_mul_recurrence_analysis_pow2 hm
  let s : Finset ℕ := insert n (Finset.Icc 1 (n / 2))
  let c : ℕ → ℚ := mrZeroPairedCoeff n
  let A : ℕ → ℕ := fun j ↦ 2 * n + 2 * j
  let B : ℕ → ℕ := fun j ↦ 4 * n - 2 * j
  have hA_even : ∀ j ∈ s, Even (A j) := fun j _ ↦ ⟨n + j, by dsimp [A]; omega⟩
  have hA_four : ∀ j ∈ s, 4 ≤ A j := fun j hj ↦ by
    dsimp [s] at hj; simp only [Finset.mem_insert, Finset.mem_Icc] at hj; dsimp [A]; omega
  have hA_lt : ∀ j ∈ s, A j < 6 * n := fun j hj ↦ by
    dsimp [s] at hj; simp only [Finset.mem_insert, Finset.mem_Icc] at hj; dsimp [A]; omega
  have hB_even : ∀ j ∈ s, Even (B j) := fun j _ ↦ ⟨2 * n - j, by dsimp [B]; omega⟩
  have hB_four : ∀ j ∈ s, 4 ≤ B j := fun j hj ↦ by
    dsimp [s] at hj; simp only [Finset.mem_insert, Finset.mem_Icc] at hj; dsimp [B]; omega
  have hB_lt : ∀ j ∈ s, B j < 6 * n := fun j hj ↦ by
    dsimp [s] at hj; simp only [Finset.mem_insert, Finset.mem_Icc] at hj; dsimp [B]; omega
  have hAB : ∀ j ∈ s, A j + B j = 6 * n := fun j hj ↦ by
    dsimp [s] at hj; simp only [Finset.mem_insert, Finset.mem_Icc] at hj; dsimp [A, B]; omega
  have hrec : ∀ τ : ℍ, _root_.ModularForm.eisensteinG (by omega : 3 ≤ 6 * n) τ =
      ∑ j ∈ s.attach, ((c j.1 : ℚ) : ℂ) *
        _root_.ModularForm.eisensteinG (by have := hA_four j.1 j.2; omega : 3 ≤ A j.1) τ *
        _root_.ModularForm.eisensteinG (by have := hB_four j.1 j.2; omega : 3 ≤ B j.1) τ :=
    eisensteinG_six_mul_eq_paired_sum hn2
  let term : ℕ → ℕ → ℚ := fun b j ↦
    c j * ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal b, WCoeff (A j) uv.1 * WCoeff (B j) uv.2
  have hterm_pair_ge : ∀ b : ℕ, ∀ j ∈ s, j ≠ n → j ≠ n / 2 →
      (2 : WithTop ℤ) ≤ v2 (term b j) := by
    intro b j hj hj_ne hj_half
    obtain ⟨hv_cj, hlam_sum, _⟩ := hpair j hj hj_ne hj_half
    have hlc : ((1 : ℤ) : WithTop ℤ) ≤ v2 (c j) := by
      dsimp only [c, n]; rw [hv_cj]; rfl
    dsimp [term]
    rw [Finset.mul_sum]
    refine v2_sum_ge _ _ fun uv _ ↦ ?_
    have h1 := hih_ge (A j) (hA_even j hj) (hA_four j hj) (hA_lt j hj) uv.1
    have h2 := hih_ge (B j) (hB_even j hj) (hB_four j hj) (hB_lt j hj) uv.2
    have hle3 := coe_le_add_three_of_le hlc h1 h2
    have h2le : ((2 : ℤ) : WithTop ℤ) ≤
        ((1 + (lambda (A j) : ℤ) + (lambda (B j) : ℤ) : ℤ) : WithTop ℤ) :=
      WithTop.coe_le_coe.mpr (by dsimp only [A, B, n] at hlam_sum ⊢; omega)
    exact le_trans h2le hle3
  obtain ⟨h4n0, h4n_pos⟩ := hih_pow2 (4 * n) ⟨2 * n, by ring⟩ (by omega) (by omega) h4n_pow
  obtain ⟨h2n0, h2n_pos⟩ := hih_pow2 (2 * n) ⟨n, by ring⟩ (by omega) (by omega) h2n_pow
  have hterm_bnd_0 : v2 (term 0 n) = 1 := by
    dsimp [term, c, A, B, n]
    dsimp [n] at h4n0 h2n0
    rw [Finset.sum_singleton, hA_bnd, hB_bnd, v2_mul, v2_mul, hv_bnd, h4n0, h2n0]
    simp
  have hterm_bnd_nz : ∀ b : ℕ, b ≠ 0 → (2 : WithTop ℤ) ≤ v2 (term b n) := by
    intro b hb0
    have hcb : ((1 : ℤ) : WithTop ℤ) ≤ v2 (c n) := by dsimp [c, n]; rw [hv_bnd]
    dsimp [term]
    rw [show A n = 4 * n from hA_bnd, show B n = 2 * n from hB_bnd, Finset.mul_sum]
    refine v2_sum_ge _ _ fun uv huv ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    have hne_or : uv.1 ≠ 0 ∨ uv.2 ≠ 0 := by omega
    rcases hne_or with hu | hv
    · have h1 : ((0 : ℤ) : WithTop ℤ) < v2 (WCoeff (4 * n) uv.1) := h4n_pos uv.1 hu
      have h2 : ((0 : ℤ) : WithTop ℤ) ≤ v2 (WCoeff (2 * n) uv.2) := by
        simpa [lambda_of_isPowerOfTwo h2n_pow] using
          hih_ge (2 * n) ⟨n, by ring⟩ (by omega) (by omega) uv.2
      have hlt := coe_lt_add_three_of_lt_mid hcb h1 h2
      rw [show (1 + 0 + 0 : ℤ) = 1 by ring] at hlt
      exact coe_add_one_le_iff.mpr hlt
    · have h1 : ((0 : ℤ) : WithTop ℤ) ≤ v2 (WCoeff (4 * n) uv.1) := by
        simpa [lambda_of_isPowerOfTwo h4n_pow] using
          hih_ge (4 * n) ⟨2 * n, by ring⟩ (by omega) (by omega) uv.1
      have h2 : ((0 : ℤ) : WithTop ℤ) < v2 (WCoeff (2 * n) uv.2) := h2n_pos uv.2 hv
      have hlt := coe_lt_add_three_of_lt_right hcb h1 h2
      rw [show (1 + 0 + 0 : ℤ) = 1 by ring] at hlt
      exact coe_add_one_le_iff.mpr hlt
  have hterm_mid_n : v2 (term n (n / 2)) = 0 := by
    have hcm : v2 (c (n / 2)) = 0 := by dsimp [c, n]; exact hv_mid
    dsimp [term]
    rw [show A (n / 2) = 3 * n from hA_mid, show B (n / 2) = 3 * n from hB_mid,
      v2_mul, hcm, zero_add]
    refine v2_sum_eq_of_unique_min _ _ (i₀ := (n / 2, n / 2))
      (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) ?_ ?_
    · rw [v2_mul, h3n_mid, zero_add]; rfl
    · intro uv huv hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
      have hlt_or : uv.1 < n / 2 ∨ uv.2 < n / 2 := by
        by_contra hge
        rw [not_or] at hge
        exact hne (Prod.ext (by omega) (by omega))
      rcases hlt_or with hu | hv
      · simpa using coe_lt_add_three_of_lt_mid (lc := 0) (c := 1) (by simp)
          (h3n_pos uv.1 hu) (h3n_ge uv.2)
      · simpa using coe_lt_add_three_of_lt_right (lc := 0) (c := 1) (by simp)
          (h3n_ge uv.1) (h3n_pos uv.2 hv)
  have hterm_mid_0 : (2 : WithTop ℤ) ≤ v2 (term 0 (n / 2)) := by
    have hcm : ((0 : ℤ) : WithTop ℤ) ≤ v2 (c (n / 2)) := by dsimp [c, n]; rw [hv_mid]
    dsimp [term]
    rw [Finset.sum_singleton, show A (n / 2) = 3 * n from hA_mid,
      show B (n / 2) = 3 * n from hB_mid]
    simpa using coe_le_add_three_of_le hcm h3n_zero h3n_zero
  have hterm_mid_other : ∀ b : ℕ, b ≠ 0 → b ≠ n → (2 : WithTop ℤ) ≤ v2 (term b (n / 2)) := by
    intro b hb0 hbn
    have hcm : v2 (c (n / 2)) = 0 := by dsimp [c, n]; exact hv_mid
    dsimp [term]
    rw [show A (n / 2) = 3 * n from hA_mid, show B (n / 2) = 3 * n from hB_mid,
      v2_mul, hcm, zero_add]
    let M := Finset.HasAntidiagonal.antidiagonal b
    let f : ℕ × ℕ → ℚ := fun uv ↦ WCoeff (3 * n) uv.1 * WCoeff (3 * n) uv.2
    let P_lt := M.filter (fun uv ↦ uv.1 < uv.2)
    let P_gt := M.filter (fun uv ↦ uv.2 < uv.1)
    let P_eq := M.filter (fun uv ↦ uv.1 = uv.2)
    have hsplit : ∑ uv ∈ M, f uv = 2 * (∑ uv ∈ P_lt, f uv) + ∑ uv ∈ P_eq, f uv := by
      have hpart : M = (P_lt ∪ P_gt) ∪ P_eq := by
        ext uv
        simp only [P_lt, P_gt, P_eq, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro h
          rcases lt_trichotomy uv.1 uv.2 with h1 | h2 | h3
          · exact Or.inl (Or.inl ⟨h, h1⟩)
          · exact Or.inr ⟨h, h2⟩
          · exact Or.inl (Or.inr ⟨h, h3⟩)
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      have hd12 : Disjoint P_lt P_gt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
      have hd123 : Disjoint (P_lt ∪ P_gt) P_eq := by
        rw [Finset.disjoint_left]
        intro uv h12 h3
        simp only [P_lt, P_gt, P_eq, Finset.mem_union, Finset.mem_filter] at h12 h3
        rcases h12 with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> omega
      have hswap : ∑ uv ∈ P_gt, f uv = ∑ uv ∈ P_lt, f uv := by
        refine Finset.sum_bij (fun uv _ ↦ (uv.2, uv.1)) ?_ ?_ ?_ ?_
        · intro uv huv
          simp only [P_gt, P_lt, Finset.mem_filter, M,
            Finset.HasAntidiagonal.mem_antidiagonal] at huv ⊢
          exact ⟨by omega, huv.2⟩
        · intro _ _ _ _ heq
          exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
        · intro uv huv
          simp only [P_lt, P_gt, Finset.mem_filter, M,
            Finset.HasAntidiagonal.mem_antidiagonal] at huv ⊢
          exact ⟨(uv.2, uv.1), ⟨by omega, huv.2⟩, rfl⟩
        · intro uv _; dsimp [f]; ring
      rw [hpart, Finset.sum_union hd123, Finset.sum_union hd12, hswap, two_mul]
    rw [show (∑ uv ∈ M, f uv) = 2 * (∑ uv ∈ P_lt, f uv) + ∑ uv ∈ P_eq, f uv from hsplit]
    have hv_lt : (2 : WithTop ℤ) ≤ v2 (2 * ∑ uv ∈ P_lt, f uv) := by
      refine two_le_v2_two_mul (v2_sum_ge P_lt f fun uv huv ↦ ?_)
      simp only [P_lt, Finset.mem_filter, M, Finset.HasAntidiagonal.mem_antidiagonal] at huv
      dsimp [f]
      by_cases hu0 : uv.1 = 0
      · rw [hu0]
        simpa using coe_le_add_three_of_le (lc := 0) (c := 1) (by simp) h3n_zero (h3n_ge uv.2)
      · by_cases hu_half : uv.1 = n / 2
        · have hv0 : uv.2 ≠ 0 := by omega
          have hv_half : uv.2 ≠ n / 2 := by omega
          have h2le : (2 : WithTop ℤ) ≤ v2 (WCoeff (3 * n) uv.2) :=
            coe_add_one_le_iff.mpr (h3n_gt uv.2 hv0 hv_half)
          refine le_trans (WithTop.coe_le_coe.mpr (by decide : (1 : ℤ) ≤ 2)) ?_
          simpa using coe_le_add_three_of_le (lc := 0) (c := 1) (by simp) (h3n_ge uv.1) h2le
        · have h2le : (2 : WithTop ℤ) ≤ v2 (WCoeff (3 * n) uv.1) :=
            coe_add_one_le_iff.mpr (h3n_gt uv.1 hu0 hu_half)
          refine le_trans (WithTop.coe_le_coe.mpr (by decide : (1 : ℤ) ≤ 2)) ?_
          simpa using coe_le_add_three_of_le (lc := 0) (c := 1) (by simp) h2le (h3n_ge uv.2)
    have hv_eq : (2 : WithTop ℤ) ≤ v2 (∑ uv ∈ P_eq, f uv) := by
      refine v2_sum_ge P_eq f fun uv huv ↦ ?_
      simp only [P_eq, Finset.mem_filter, M, Finset.HasAntidiagonal.mem_antidiagonal] at huv
      dsimp [f]
      have hu0 : uv.1 ≠ 0 := by omega
      have hu_half : uv.1 ≠ n / 2 := by omega
      have h2le : (2 : WithTop ℤ) ≤ v2 (WCoeff (3 * n) uv.1) :=
        coe_add_one_le_iff.mpr (h3n_gt uv.1 hu0 hu_half)
      simpa using coe_le_add_three_of_le (lc := 0) (c := 1) (by simp) h2le (h3n_ge uv.2)
    exact le_trans (le_min hv_lt hv_eq) (min_v2_le_v2_add _ _)
  have hmid_ne_bnd : n / 2 ≠ n := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [WCoeff_of_eisensteinG_eq_sum_mul s h6n_even (by omega) c A B
      hA_even hA_four hB_even hB_four hAB hrec (by omega) ⟨0, by omega⟩]
    refine v2_sum_eq_of_unique_min s (term n) hmid_mem hterm_mid_n fun j hj hjne ↦ ?_
    by_cases hj_bnd : j = n
    · subst hj_bnd
      exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by decide : (0 : ℤ) < 2))
        (hterm_bnd_nz n (by omega))
    · exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by decide : (0 : ℤ) < 2))
        (hterm_pair_ge n j hj hj_bnd hjne)
  · rw [WCoeff_of_eisensteinG_eq_sum_mul s h6n_even (by omega) c A B
      hA_even hA_four hB_even hB_four hAB hrec (by omega)
      ⟨3 * 2 ^ (m - 1), by dsimp [n]; rw [h2m_split]; ring⟩]
    refine v2_sum_eq_of_unique_min s (term 0) hbnd_mem hterm_bnd_0 fun j hj hjne ↦ ?_
    apply coe_add_one_le_iff.mp
    by_cases hj_mid : j = n / 2
    · subst hj_mid; exact hterm_mid_0
    · exact hterm_pair_ge 0 j hj hjne hj_mid
  · intro b hb0 hbn
    by_cases hsupp : 6 * b ≤ 6 * n ∧ 4 ∣ 6 * n - 6 * b
    · rw [WCoeff_of_eisensteinG_eq_sum_mul s h6n_even (by omega) c A B
        hA_even hA_four hB_even hB_four hAB hrec hsupp.1 hsupp.2]
      apply coe_add_one_le_iff.mp
      refine v2_sum_ge s (term b) fun j hj ↦ ?_
      by_cases hj_bnd : j = n
      · subst hj_bnd; exact hterm_bnd_nz b hb0
      · by_cases hj_mid : j = n / 2
        · subst hj_mid; exact hterm_mid_other b hb0 hbn
        · exact hterm_pair_ge b j hj hj_bnd hj_mid
    · rw [WCoeff_eq_zero_of_not hsupp, v2_zero]
      exact WithTop.coe_lt_top 1

/-! ### 3. Combined Strong Induction and Main Theorems -/

private lemma mu_six_eq_one : mu 6 = 1 := by
  have hk2 : ¬ IsPowerOfTwo 6 := by
    rw [isPowerOfTwo_def]
    rintro ⟨r, hr⟩
    rcases lt_trichotomy r 2 with hr2 | rfl | hr2
    · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : r ≤ 1); omega
    · norm_num at hr
    · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 3 ≤ r); omega
  have hm : multiplicity 2 6 = 1 := by
    have h1 := (multiplicity_dvd_iff_le (by decide : (6 : ℕ) ≠ 0)).mp (by decide : 2 ^ 1 ∣ 6)
    have h2 : ¬ 2 ≤ multiplicity 2 6 := fun h ↦ (by decide : ¬ 2 ^ 2 ∣ 6)
      ((multiplicity_dvd_iff_le (by decide : (6 : ℕ) ≠ 0)).mpr h)
    omega
  rw [mu_of_not_isPowerOfTwo hk2, hm]; norm_num

private lemma strong_induction_core :
    ∀ k : ℕ, Even k → 4 ≤ k →
      (∀ b : ℕ, ((lambda k : ℤ) : WithTop ℤ) ≤ v2 (WCoeff k b)) ∧
      (IsPowerOfTwo k →
        v2 (WCoeff k 0) = 0 ∧ ∀ b : ℕ, b ≠ 0 → (0 : WithTop ℤ) < v2 (WCoeff k b)) ∧
      (6 ≤ k → ¬ IsPowerOfTwo k → (¬ ∃ n : ℕ, IsPowerOfTwo n ∧ k = 6 * n) →
        v2 (WCoeff k (mu k)) = ((lambda k : ℤ) : WithTop ℤ) ∧
          ∀ b : ℕ, b < mu k → ((lambda k : ℤ) : WithTop ℤ) < v2 (WCoeff k b)) ∧
      (∀ n : ℕ, IsPowerOfTwo n → 2 ≤ n → k = 6 * n →
        v2 (WCoeff k n) = 0 ∧ v2 (WCoeff k 0) = 1 ∧
          ∀ b : ℕ, b ≠ 0 → b ≠ n → (1 : WithTop ℤ) < v2 (WCoeff k b)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hk4
    have hih_ge : ∀ k' : ℕ, Even k' → 4 ≤ k' → k' < k → ∀ b : ℕ,
        ((lambda k' : ℤ) : WithTop ℤ) ≤ v2 (WCoeff k' b) :=
      fun k' hke hk4' hlt ↦ (ih k' hlt hke hk4').1
    have hih_pow2 : ∀ k' : ℕ, Even k' → 4 ≤ k' → k' < k → IsPowerOfTwo k' →
        v2 (WCoeff k' 0) = 0 ∧ ∀ b : ℕ, b ≠ 0 → (0 : WithTop ℤ) < v2 (WCoeff k' b) :=
      fun k' hke hk4' hlt hp ↦ (ih k' hlt hke hk4').2.1 hp
    have hih_six_pow2 : ∀ k' : ℕ, Even k' → 4 ≤ k' → k' < k →
        ∀ n' : ℕ, IsPowerOfTwo n' → 2 ≤ n' → k' = 6 * n' →
          v2 (WCoeff k' n') = 0 ∧ v2 (WCoeff k' 0) = 1 ∧
            ∀ b : ℕ, b ≠ 0 → b ≠ n' → (1 : WithTop ℤ) < v2 (WCoeff k' b) :=
      fun k' hke hk4' hlt ↦ (ih k' hlt hke hk4').2.2.2
    have hih_npow2 : ∀ k' : ℕ, Even k' → 6 ≤ k' → k' < k → ¬ IsPowerOfTwo k' →
        v2 (WCoeff k' (mu k')) = ((lambda k' : ℤ) : WithTop ℤ) ∧
          ∀ b : ℕ, b < mu k' → ((lambda k' : ℤ) : WithTop ℤ) < v2 (WCoeff k' b) := by
      intro k' hke hk6' hlt hnp
      by_cases hex6 : ∃ n' : ℕ, IsPowerOfTwo n' ∧ k' = 6 * n'
      · rcases hex6 with ⟨n', hn'_pow, hk'_eq⟩
        have hn'1 : 1 ≤ n' := hn'_pow.pos
        rcases eq_or_lt_of_le hn'1 with hn'_eq1 | hn'2
        · have hk'6 : k' = 6 := by omega
          rw [hk'6]
          refine ⟨v2_WCoeff_six_mu, fun b hb ↦ ?_⟩
          rw [mu_six_eq_one] at hb
          have hb0 : b = 0 := by omega
          subst hb0
          rw [WCoeff_eq_zero_of_not (by omega), v2_zero]
          exact WithTop.coe_lt_top _
        · rcases (isPowerOfTwo_def n').mp hn'_pow with ⟨r, rfl⟩
          have hr1 : 1 ≤ r := by
            by_contra hr0
            have : 2 ^ r = 1 := by rw [show r = 0 by omega]; rfl
            omega
          obtain ⟨h_mid, h_z, h_gt⟩ := hih_six_pow2 k' hke (by omega) hlt (2 ^ r)
            (isPowerOfTwo_two_pow r) hn'2 hk'_eq
          obtain ⟨hlam6, hmu6, _, _, _, _, _⟩ := six_mul_recurrence_analysis_pow2 hr1
          rw [hk'_eq] at h_mid h_z h_gt ⊢
          rw [hmu6, hlam6]
          refine ⟨h_mid, fun b hb ↦ ?_⟩
          by_cases hb0 : b = 0
          · subst hb0; rw [h_z]; exact WithTop.coe_lt_coe.mpr (by decide : (0 : ℤ) < 1)
          · exact lt_trans (WithTop.coe_lt_coe.mpr (by decide : (0 : ℤ) < 1)) (h_gt b hb0 hb.ne)
      · exact (ih k' hlt hke (by omega)).2.2.1 hk6' hnp hex6
    by_cases hk_pow : IsPowerOfTwo k
    · have hnot_6n : ∀ n : ℕ, IsPowerOfTwo n → 2 ≤ n → k ≠ 6 * n := by
        intro n _ _ heq
        rcases (isPowerOfTwo_def k).mp hk_pow with ⟨r, hr⟩
        have h3 : 3 ∣ 2 ^ r := ⟨2 * n, by omega⟩
        have hp3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
        omega
      have hpow_part : v2 (WCoeff k 0) = 0 ∧
          ∀ b : ℕ, b ≠ 0 → (0 : WithTop ℤ) < v2 (WCoeff k b) := by
        rcases (isPowerOfTwo_def k).mp hk_pow with ⟨r, rfl⟩
        have hr2 : 2 ≤ r := by
          by_contra hr
          have : 2 ^ r ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        rcases eq_or_lt_of_le hr2 with rfl | hr3
        · refine ⟨v2_WCoeff_four_zero, fun b hb0 ↦ ?_⟩
          rw [WCoeff_eq_zero_of_not (by omega), v2_zero]
          exact WithTop.coe_lt_top 0
        · obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, r = m + 3 := ⟨r - 3, by omega⟩
          subst hm_eq
          have hpow2m : 2 ^ (m + 2) < 2 ^ (m + 3) :=
            Nat.pow_lt_pow_right (by decide) (by omega)
          have h2m_even : Even (2 ^ (m + 2)) := ⟨2 ^ (m + 1), by rw [pow_succ']; ring⟩
          have h2m_4 : 4 ≤ 2 ^ (m + 2) := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by decide) (by omega)
          have hprev := hih_pow2 (2 ^ (m + 2)) h2m_even h2m_4 hpow2m (isPowerOfTwo_two_pow (m + 2))
          have h4m : 4 * 2 ^ m = 2 ^ (m + 2) := by rw [pow_add]; ring
          have hdiag0 : v2 (wCoeff (2 ^ m) (2 ^ (m + 2))) = 0 := by
            rw [wCoeff_eq_WCoeff (b := 0) (by omega), hprev.1]
          have hdiag_gt : ∀ a' : ℕ, a' ≠ 2 ^ m →
              (0 : WithTop ℤ) < v2 (wCoeff a' (2 ^ (m + 2))) := by
            intro a' ha'
            by_cases hex : ∃ b' : ℕ, 4 * a' + 6 * b' = 2 ^ (m + 2)
            · rcases hex with ⟨b', hb'⟩
              have hb0 : b' ≠ 0 := by intro hb0; apply ha'; omega
              rw [wCoeff_eq_WCoeff hb']
              exact hprev.2 b' hb0
            · rw [wCoeff_eq_zero_of_not_exists hex, v2_zero]
              exact WithTop.coe_lt_top 0
          have hnonneg : ∀ k' a' : ℕ, Even k' → 4 ≤ k' → k' < 2 ^ (m + 3) →
              (0 : WithTop ℤ) ≤ v2 (wCoeff a' k') := by
            intro k' a' hk' hk4' hlt'
            by_cases hex : ∃ b' : ℕ, 4 * a' + 6 * b' = k'
            · rcases hex with ⟨b', hb'⟩
              rw [wCoeff_eq_WCoeff hb']
              exact le_trans (WithTop.coe_le_coe.mpr (by exact_mod_cast Nat.zero_le (lambda k')))
                (hih_ge k' hk' hk4' hlt' b')
            · rw [wCoeff_eq_zero_of_not_exists hex, v2_zero]
              exact le_top
          obtain ⟨hstep0, hstep_gt⟩ := powers_of_two_step m hnonneg hdiag0 hdiag_gt
          have h4m1 : 4 * 2 ^ (m + 1) = 2 ^ (m + 3) := by rw [pow_add]; ring
          refine ⟨?_, fun b hb0 ↦ ?_⟩
          · rw [WCoeff_eq_wCoeff (a := 2 ^ (m + 1)) (by omega), hstep0]
          · by_cases hsupp : 6 * b ≤ 2 ^ (m + 3) ∧ 4 ∣ 2 ^ (m + 3) - 6 * b
            · rw [WCoeff_eq_wCoeff (a := (2 ^ (m + 3) - 6 * b) / 4) (by omega)]
              exact hstep_gt _ (by omega)
            · rw [WCoeff_eq_zero_of_not hsupp, v2_zero]
              exact WithTop.coe_lt_top 0
      refine ⟨fun b ↦ ?_, fun _ ↦ hpow_part, fun _ hnp _ ↦ absurd hk_pow hnp,
        fun n hn h2 heq ↦ absurd heq (hnot_6n n hn h2)⟩
      rw [lambda_of_isPowerOfTwo hk_pow]
      by_cases hb0 : b = 0
      · subst hb0; exact le_of_eq hpow_part.1.symm
      · exact (hpow_part.2 b hb0).le
    · have hk6 : 6 ≤ k := by
        rcases hk with ⟨m, rfl⟩
        have hne4 : m + m ≠ 4 := fun h4 ↦ hk_pow (h4 ▸ isPowerOfTwo_two_pow 2)
        omega
      rcases hk with ⟨m, rfl⟩
      have hk_even : Even (m + m) := ⟨m, rfl⟩
      have hmod : (m + m) % 6 = 0 ∨ (m + m) % 6 = 2 ∨ (m + m) % 6 = 4 := by omega
      rcases hmod with h0 | h2 | h4
      · let n : ℕ := (m + m) / 6
        have hk_eq : m + m = 6 * n := by dsimp [n]; omega
        rw [hk_eq] at hk_pow hk6 hk_even hih_ge hih_pow2 hih_npow2 hih_six_pow2 ⊢
        have hn1 : 1 ≤ n := by omega
        by_cases hn_pow : IsPowerOfTwo n
        · rcases eq_or_lt_of_le hn1 with hn1_eq | hn2
          · have hn_one : n = 1 := hn1_eq.symm
            rw [hn_one]
            refine ⟨fun b ↦ ?_, fun hp ↦ absurd hp (hn_one ▸ hk_pow),
              fun _ _ hn6 ↦ absurd ⟨1, isPowerOfTwo_two_pow 0, rfl⟩ hn6,
              fun n' _ hn'2 heq ↦ absurd (by omega : 1 = n') (by omega)⟩
            by_cases hb1 : b = 1
            · subst hb1
              have hv6 := v2_WCoeff_six_mu
              rw [mu_six_eq_one] at hv6
              exact hv6.symm.le
            · have hnot : ¬ (6 * b ≤ 6 * 1 ∧ 4 ∣ 6 * 1 - 6 * b) := by omega
              rw [WCoeff_eq_zero_of_not hnot, v2_zero]
              exact le_top
          · rcases (isPowerOfTwo_def n).mp hn_pow with ⟨r, hr⟩
            have hr1 : 1 ≤ r := by
              by_contra hr0
              have : 2 ^ r = 1 := by rw [show r = 0 by omega]; rfl
              omega
            rw [hr] at hn2 hk_pow hk6 hk_even hih_ge hih_pow2 hih_npow2 hih_six_pow2 ⊢
            have hstep := six_mul_pow2_step hr1 hih_ge hih_pow2 hih_six_pow2
            dsimp only at hstep
            obtain ⟨hlam6, _, _, _, _, _, _⟩ := six_mul_recurrence_analysis_pow2 hr1
            refine ⟨fun b ↦ ?_, fun hp ↦ absurd hp hk_pow,
              fun _ _ hn6 ↦ absurd ⟨2 ^ r, isPowerOfTwo_two_pow r, rfl⟩ hn6,
              fun n' _ _ heq ↦ ?_⟩
            · rw [hlam6]
              by_cases hb0 : b = 0
              · subst hb0
                exact le_trans (WithTop.coe_le_coe.mpr (by decide : (0 : ℤ) ≤ 1))
                  (le_of_eq hstep.2.1.symm)
              · by_cases hbn : b = 2 ^ r
                · subst hbn; exact le_of_eq hstep.1.symm
                · exact le_trans (WithTop.coe_le_coe.mpr (by decide : (0 : ℤ) ≤ 1))
                    (hstep.2.2 b hb0 hbn).le
            · have hn'_eq : n' = 2 ^ r := by omega
              subst hn'_eq
              exact hstep
        · have hn2 : 2 ≤ n := by
            rcases eq_or_lt_of_le hn1 with hn1_eq | hn2
            · exact absurd (hn1_eq ▸ isPowerOfTwo_two_pow 0) hn_pow
            · exact hn2
          obtain ⟨_, j₀, hj₀, hjn, hj_half, ⟨hP_pow, hQ_npow, _, _, hmu_eq, hc_j0⟩, hother⟩ :=
            six_mul_recurrence_analysis_not_pow2 hn2 hn_pow
          let s : Finset ℕ := insert n (Finset.Icc 1 (n / 2))
          let A : ℕ → ℕ := fun j ↦ 2 * n + 2 * j
          let B : ℕ → ℕ := fun j ↦ 4 * n - 2 * j
          have hstep := nonpow2_step_of_paired_analysis s hk_even hk6 hk_pow
            (mrZeroPairedCoeff n) A B
            (fun j _ ↦ ⟨n + j, by dsimp [A]; omega⟩)
            (fun j hj ↦ by
              dsimp [s] at hj; simp only [Finset.mem_insert, Finset.mem_Icc] at hj
              dsimp [A]; omega)
            (fun j hj ↦ by
              dsimp [s] at hj; simp only [Finset.mem_insert, Finset.mem_Icc] at hj
              dsimp [A]; omega)
            (fun j _ ↦ ⟨2 * n - j, by dsimp [B]; omega⟩)
            (fun j hj ↦ by
              dsimp [s] at hj; simp only [Finset.mem_insert, Finset.mem_Icc] at hj
              dsimp [B]; omega)
            (fun j hj ↦ by
              dsimp [s] at hj; simp only [Finset.mem_insert, Finset.mem_Icc] at hj
              dsimp [B]; omega)
            (fun j hj ↦ by
              dsimp [s] at hj; simp only [Finset.mem_insert, Finset.mem_Icc] at hj
              dsimp [A, B]; omega)
            (eisensteinG_six_mul_eq_paired_sum hn2) hih_ge hih_pow2 hih_npow2 hj₀
            hP_pow hQ_npow
            (by
              dsimp [A, B]
              by_cases hp : IsPowerOfTwo (2 * n + 2 * j₀)
              · exact Or.inl ⟨(ite_eq_left hp).symm, (ite_eq_left hp).symm⟩
              · exact Or.inr ⟨(ite_eq_right hp).symm, (ite_eq_right hp).symm⟩)
            hmu_eq hc_j0 hother
          exact ⟨hstep.1, fun hp ↦ absurd hp hk_pow, fun _ _ _ ↦ hstep.2,
            fun n' hn'_pow _ heq ↦ absurd (by omega : n = n') (by rintro rfl; exact hn_pow hn'_pow)⟩
      · let n : ℕ := (m + m) / 6
        have hk_eq : m + m = 6 * n + 2 := by dsimp [n]; omega
        rw [hk_eq] at hk_pow hk6 hk_even hih_ge hih_pow2 hih_npow2 ⊢
        have hn1 : 1 ≤ n := by omega
        obtain ⟨j₀, hj₀, _, hP_pow, hQ_npow, _, _, hmu_eq, hc_j0, hother⟩ :=
          six_mul_add_two_recurrence_analysis hn1 hk_pow
        let s : Finset ℕ := Finset.Icc 1 ((n + 1) / 2)
        let A : ℕ → ℕ := fun j ↦ 2 * n + 2 * j
        let B : ℕ → ℕ := fun j ↦ 4 * n - 2 * j + 2
        have hstep := nonpow2_step_of_paired_analysis s hk_even hk6 hk_pow
          (romikPairedCoeff n) A B
          (fun j _ ↦ ⟨n + j, by dsimp [A]; omega⟩)
          (fun j hj ↦ by dsimp [s] at hj; have := Finset.mem_Icc.mp hj; dsimp [A]; omega)
          (fun j hj ↦ by dsimp [s] at hj; have := Finset.mem_Icc.mp hj; dsimp [A]; omega)
          (fun j _ ↦ ⟨2 * n - j + 1, by dsimp [B]; omega⟩)
          (fun j hj ↦ by dsimp [s] at hj; have := Finset.mem_Icc.mp hj; dsimp [B]; omega)
          (fun j hj ↦ by dsimp [s] at hj; have := Finset.mem_Icc.mp hj; dsimp [B]; omega)
          (fun j hj ↦ by dsimp [s] at hj; have := Finset.mem_Icc.mp hj; dsimp [A, B]; omega)
          (eisensteinG_six_mul_add_two_eq_paired_sum hn1) hih_ge hih_pow2 hih_npow2 hj₀
          hP_pow hQ_npow
          (by
            dsimp [A, B]
            by_cases hp : IsPowerOfTwo (2 * n + 2 * j₀)
            · exact Or.inl ⟨(ite_eq_left hp).symm, (ite_eq_left hp).symm⟩
            · exact Or.inr ⟨(ite_eq_right hp).symm, (ite_eq_right hp).symm⟩)
          hmu_eq hc_j0 hother
        exact ⟨hstep.1, fun hp ↦ absurd hp hk_pow, fun _ _ _ ↦ hstep.2,
          fun n' _ _ heq ↦ absurd heq (by omega)⟩
      · let n : ℕ := (m + m) / 6
        have hk_eq : m + m = 6 * n + 4 := by dsimp [n]; omega
        rw [hk_eq] at hk_pow hk6 hk_even hih_ge hih_pow2 hih_npow2 ⊢
        have hn1 : 1 ≤ n := by omega
        obtain ⟨j₀, hj₀, _, hP_pow, hQ_npow, _, _, hmu_eq, hc_j0, hother⟩ :=
          six_mul_add_four_recurrence_analysis hn1 hk_pow
        let s : Finset ℕ := Finset.Icc 1 (n / 2 + 1)
        let A : ℕ → ℕ := fun j ↦ 2 * n + 2 * j
        let B : ℕ → ℕ := fun j ↦ 4 * n - 2 * j + 4
        have hstep := nonpow2_step_of_paired_analysis s hk_even hk6 hk_pow
          (mrFourPairedCoeff n) A B
          (fun j _ ↦ ⟨n + j, by dsimp [A]; omega⟩)
          (fun j hj ↦ by dsimp [s] at hj; have := Finset.mem_Icc.mp hj; dsimp [A]; omega)
          (fun j hj ↦ by dsimp [s] at hj; have := Finset.mem_Icc.mp hj; dsimp [A]; omega)
          (fun j _ ↦ ⟨2 * n - j + 2, by dsimp [B]; omega⟩)
          (fun j hj ↦ by dsimp [s] at hj; have := Finset.mem_Icc.mp hj; dsimp [B]; omega)
          (fun j hj ↦ by dsimp [s] at hj; have := Finset.mem_Icc.mp hj; dsimp [B]; omega)
          (fun j hj ↦ by dsimp [s] at hj; have := Finset.mem_Icc.mp hj; dsimp [A, B]; omega)
          (eisensteinG_six_mul_add_four_eq_paired_sum hn1) hih_ge hih_pow2 hih_npow2 hj₀
          hP_pow hQ_npow
          (by
            dsimp [A, B]
            by_cases hp : IsPowerOfTwo (2 * n + 2 * j₀)
            · exact Or.inl ⟨(ite_eq_left hp).symm, (ite_eq_left hp).symm⟩
            · exact Or.inr ⟨(ite_eq_right hp).symm, (ite_eq_right hp).symm⟩)
          hmu_eq hc_j0 hother
        exact ⟨hstep.1, fun hp ↦ absurd hp hk_pow, fun _ _ _ ↦ hstep.2,
          fun n' _ _ heq ↦ absurd heq (by omega)⟩

/-- **Proposition `Powers-of-2`**: for every $m \ge 0$ and $k = 2^{m + 2}$,
$v_2(w(2^m, k)) = 0$ and $v_2(w(a, k)) > 0$ whenever $a \neq 2^m$. -/
theorem powers_of_two (m : ℕ) :
    v2 (wCoeff (2 ^ m) (2 ^ (m + 2))) = 0 ∧
      ∀ a : ℕ, a ≠ 2 ^ m → (0 : WithTop ℤ) < v2 (wCoeff a (2 ^ (m + 2))) := by
  have hk_even : Even (2 ^ (m + 2)) := ⟨2 ^ (m + 1), by rw [pow_succ']; ring⟩
  have hk4 : 4 ≤ 2 ^ (m + 2) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have h4m : 4 * 2 ^ m = 2 ^ (m + 2) := by rw [pow_add]; ring
  obtain ⟨h0, hgt⟩ := (strong_induction_core (2 ^ (m + 2)) hk_even hk4).2.1
    (isPowerOfTwo_two_pow (m + 2))
  refine ⟨?_, fun a ha ↦ ?_⟩
  · rw [wCoeff_eq_WCoeff (b := 0) (by omega), h0]
  · by_cases hex : ∃ b : ℕ, 4 * a + 6 * b = 2 ^ (m + 2)
    · rcases hex with ⟨b, hb⟩
      have hb0 : b ≠ 0 := by intro h; apply ha; omega
      rw [wCoeff_eq_WCoeff hb]
      exact hgt b hb0
    · rw [wCoeff_eq_zero_of_not_exists hex, v2_zero]
      exact WithTop.coe_lt_top 0

/-- **Universal lower bound**: for every even $k \ge 4$ and every $a \in \mathbb{N}$,
$v_2(w(a, k)) \ge \lambda(k)$. -/
theorem v2_wCoeff_ge_lambda {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) (a : ℕ) :
    ((lambda k : ℤ) : WithTop ℤ) ≤ v2 (wCoeff a k) := by
  by_cases hex : ∃ b : ℕ, 4 * a + 6 * b = k
  · rcases hex with ⟨b, hb⟩
    rw [wCoeff_eq_WCoeff hb]
    exact (strong_induction_core k hk hk4).1 b
  · rw [wCoeff_eq_zero_of_not_exists hex, v2_zero]
    exact le_top

/-- **Proposition `Min-Witness` (a)**: for every even non-power-of-two $k \ge 6$ not of the form
$6n$ with $n$ a power of two, $v_2(W_{k, \mu(k)}) = \lambda(k)$ and $v_2(W_{k, b}) > \lambda(k)$
whenever $b < \mu(k)$. -/
theorem min_witness_part_a {k : ℕ} (hk : Even k) (hk6 : 6 ≤ k) (hk2 : ¬ IsPowerOfTwo k)
    (hn6 : ¬ ∃ n : ℕ, IsPowerOfTwo n ∧ k = 6 * n) :
    v2 (WCoeff k (mu k)) = ((lambda k : ℤ) : WithTop ℤ) ∧
      ∀ b : ℕ, b < mu k → ((lambda k : ℤ) : WithTop ℤ) < v2 (WCoeff k b) :=
  (strong_induction_core k hk (by omega)).2.2.1 hk6 hk2 hn6

/-! ### 4. Proposition `Min-Witness` (b): $k = 6$ Counterexample and Sharp $n \ge 2$ Repair -/

/-- Erratum witness at $k = 6$ ($n = 1$): $W_{6, 0} = 0$ because $4 \nmid 6$. -/
theorem WCoeff_six_zero : WCoeff 6 0 = 0 :=
  WCoeff_eq_zero_of_not (by omega)

/-- Erratum witness at $k = 6$ ($n = 1$): $v_2(W_{6, 0}) = \infty \neq 1$. -/
theorem v2_WCoeff_six_zero_ne_one : v2 (WCoeff 6 0) ≠ (1 : WithTop ℤ) := by
  rw [WCoeff_six_zero, v2_zero]
  exact WithTop.top_ne_coe

/-- Disproof of Proposition `Min-Witness` (b) as stated without $n \ge 2$: for $n = 1$ (which is
a power of two), $k = 6n = 6$ violates $v_2(W_{6n, 0}) = 1$. -/
theorem min_witness_part_b_false_at_six :
    IsPowerOfTwo 1 ∧ v2 (WCoeff (6 * 1) 0) ≠ (1 : WithTop ℤ) ∧
      ¬ (∀ n : ℕ, IsPowerOfTwo n →
          v2 (WCoeff (6 * n) n) = 0 ∧ v2 (WCoeff (6 * n) 0) = 1 ∧
            ∀ b : ℕ, b ≠ 0 → b ≠ n → (1 : WithTop ℤ) < v2 (WCoeff (6 * n) b)) := by
  refine ⟨isPowerOfTwo_two_pow 0, v2_WCoeff_six_zero_ne_one, fun h ↦ ?_⟩
  exact v2_WCoeff_six_zero_ne_one (h 1 (isPowerOfTwo_two_pow 0)).2.1

/-- **Proposition `Min-Witness` (b) (sharp repair for $n \ge 2$)**: for every power of two $n \ge 2$
and $k = 6n$, $v_2(W_{k, n}) = 0$, $v_2(W_{k, 0}) = 1$, and $v_2(W_{k, b}) > 1$ whenever
$b \notin \{0, n\}$. -/
theorem min_witness_part_b {n : ℕ} (hn2 : 2 ≤ n) (hn_pow : IsPowerOfTwo n) :
    v2 (WCoeff (6 * n) n) = 0 ∧ v2 (WCoeff (6 * n) 0) = 1 ∧
      ∀ b : ℕ, b ≠ 0 → b ≠ n → (1 : WithTop ℤ) < v2 (WCoeff (6 * n) b) :=
  (strong_induction_core (6 * n) ⟨3 * n, by ring⟩ (by omega)).2.2.2 n hn_pow hn2 rfl

/-- Combined minimal-witness property across all even non-power-of-two weights $k \ge 6$
(unifying `min_witness_part_a`, `min_witness_part_b`, and $k = 6$). -/
theorem v2_WCoeff_mu_eq_lambda {k : ℕ} (hk : Even k) (hk6 : 6 ≤ k) (hk2 : ¬ IsPowerOfTwo k) :
    v2 (WCoeff k (mu k)) = ((lambda k : ℤ) : WithTop ℤ) ∧
      ∀ b : ℕ, b < mu k → ((lambda k : ℤ) : WithTop ℤ) < v2 (WCoeff k b) := by
  by_cases hn6 : ∃ n : ℕ, IsPowerOfTwo n ∧ k = 6 * n
  · rcases hn6 with ⟨n, hn_pow, hk_eq⟩
    have hn1 : 1 ≤ n := hn_pow.pos
    rcases eq_or_lt_of_le hn1 with hn1_eq | hn2
    · have hk_six : k = 6 := by omega
      rw [hk_six]
      refine ⟨v2_WCoeff_six_mu, fun b hb ↦ ?_⟩
      rw [mu_six_eq_one] at hb
      have hb0 : b = 0 := by omega
      subst hb0
      rw [WCoeff_eq_zero_of_not (by omega), v2_zero]
      exact WithTop.coe_lt_top _
    · rcases (isPowerOfTwo_def n).mp hn_pow with ⟨r, rfl⟩
      have hr1 : 1 ≤ r := by
        by_contra hr0
        have : 2 ^ r = 1 := by rw [show r = 0 by omega]; rfl
        omega
      obtain ⟨h_mid, h_z, h_gt⟩ := min_witness_part_b hn2 (isPowerOfTwo_two_pow r)
      obtain ⟨hlam6, hmu6, _, _, _, _, _⟩ := six_mul_recurrence_analysis_pow2 hr1
      rw [hk_eq, hmu6, hlam6]
      refine ⟨h_mid, fun b hb ↦ ?_⟩
      by_cases hb0 : b = 0
      · subst hb0; rw [h_z]; exact WithTop.coe_lt_coe.mpr (by decide : (0 : ℤ) < 1)
      · exact lt_trans (WithTop.coe_lt_coe.mpr (by decide : (0 : ℤ) < 1)) (h_gt b hb0 hb.ne)
  · exact min_witness_part_a hk hk6 hk2 hn6

/-! ### 5. Theorem `MainResult` -/

/-- **Theorem `MainResult`**: for every even $k \ge 4$, $v_2(w(a, k)) \ge \lambda(k)$ for all $a$,
and equality is attained by an admissible basis index $a$ ($4a \le k$, $6 \mid k - 4a$). -/
theorem main_result {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) :
    (∀ a : ℕ, ((lambda k : ℤ) : WithTop ℤ) ≤ v2 (wCoeff a k)) ∧
      ∃ a : ℕ, 4 * a ≤ k ∧ 6 ∣ k - 4 * a ∧ v2 (wCoeff a k) = ((lambda k : ℤ) : WithTop ℤ) := by
  refine ⟨v2_wCoeff_ge_lambda hk hk4, ?_⟩
  by_cases hk_pow : IsPowerOfTwo k
  · rcases (isPowerOfTwo_def k).mp hk_pow with ⟨r, rfl⟩
    have hr2 : 2 ≤ r := by
      by_contra hr
      have : 2 ^ r ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 2 := ⟨r - 2, by omega⟩
    have h4m : 4 * 2 ^ m = 2 ^ (m + 2) := by rw [pow_add]; ring
    refine ⟨2 ^ m, by omega, ⟨0, by omega⟩, ?_⟩
    rw [lambda_of_isPowerOfTwo (isPowerOfTwo_two_pow (m + 2))]
    exact (powers_of_two m).1
  · have hk6 : 6 ≤ k := by
      rcases hk with ⟨m, rfl⟩
      have h4ne : m + m ≠ 4 := fun h4 ↦ hk_pow (h4 ▸ isPowerOfTwo_two_pow 2)
      omega
    obtain ⟨hle, hdvd⟩ := six_mul_mu_le_and_four_dvd hk hk6 hk_pow
    refine ⟨(k - 6 * mu k) / 4, by omega, ⟨mu k, by omega⟩, ?_⟩
    rw [wCoeff_eq_WCoeff (a := (k - 6 * mu k) / 4) (b := mu k) (k := k) (by omega)]
    exact (v2_WCoeff_mu_eq_lambda hk hk6 hk_pow).1

/-- Explicit piecewise form of **Theorem `MainResult`** showing $0$ for powers of two and
$s(k) - 2$ otherwise. -/
theorem main_result_cases {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) :
    (∀ a : ℕ, ((if IsPowerOfTwo k then (0 : ℤ) else (k.popcount - 2 : ℕ) : ℤ) : WithTop ℤ) ≤
        v2 (wCoeff a k)) ∧
      ∃ a : ℕ, 4 * a ≤ k ∧ 6 ∣ k - 4 * a ∧
        v2 (wCoeff a k) =
          ((if IsPowerOfTwo k then (0 : ℤ) else (k.popcount - 2 : ℕ) : ℤ) : WithTop ℤ) := by
  have hm := main_result hk hk4
  by_cases hp : IsPowerOfTwo k
  · simpa [lambda_of_isPowerOfTwo hp, hp] using hm
  · simpa [lambda_of_not_isPowerOfTwo hp, hp] using hm

/-- Nonzero-coefficient `padicValRat 2` form of **Theorem `MainResult`**. -/
theorem main_result_padicValRat {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) :
    (∀ a : ℕ, wCoeff a k ≠ 0 → (lambda k : ℤ) ≤ padicValRat 2 (wCoeff a k)) ∧
      ∃ a : ℕ, 4 * a ≤ k ∧ 6 ∣ k - 4 * a ∧ wCoeff a k ≠ 0 ∧
        padicValRat 2 (wCoeff a k) = lambda k := by
  obtain ⟨hge, a₀, ha0_le, ha0_dvd, ha0_eq⟩ := main_result hk hk4
  refine ⟨fun a ha ↦ ?_, ⟨a₀, ha0_le, ha0_dvd, ?_⟩⟩
  · have h := hge a
    rwa [v2_of_ne_zero ha, WithTop.coe_le_coe] at h
  · obtain ⟨ha0_ne, hval⟩ := v2_eq_coe_iff.mp ha0_eq
    exact ⟨ha0_ne, hval⟩

/-- For every even weight $k \ge 4$, `ModularForm.monomialBasisFinset k` is nonempty. -/
theorem monomialBasisFinset_nonempty {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) :
    (_root_.ModularForm.monomialBasisFinset k).Nonempty := by
  rcases hk with ⟨m, rfl⟩
  rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact ⟨(q, 0), _root_.ModularForm.mem_monomialBasisFinset_iff.mpr (by omega)⟩
  · exact ⟨(q - 1, 1), _root_.ModularForm.mem_monomialBasisFinset_iff.mpr (by omega)⟩

/-- Exact `Finset.inf'` minimum formulation of **Theorem `MainResult`** over
`ModularForm.monomialBasisFinset k`:
$\min_{(a, b) \in \mathrm{monomialBasisFinset}(k)} v_2(w(a, k)) = \lambda(k)$. -/
theorem main_result_finset_inf {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) :
    (_root_.ModularForm.monomialBasisFinset k).inf'
        (monomialBasisFinset_nonempty hk hk4) (fun ab ↦ v2 (wCoeff ab.1 k)) =
      ((if IsPowerOfTwo k then (0 : ℤ) else (k.popcount - 2 : ℕ) : ℤ) : WithTop ℤ) := by
  obtain ⟨hge, a₀, ha0_le, ha0_dvd, ha0_eq⟩ := main_result_cases hk hk4
  refine le_antisymm ?_ ?_
  · refine Finset.inf'_le_of_le _ (_root_.ModularForm.mem_monomialBasisFinset_iff.mpr (by
      rcases ha0_dvd with ⟨b, hb⟩; omega) : (a₀, (k - 4 * a₀) / 6) ∈ _) (le_of_eq ha0_eq)
  · exact (Finset.le_inf'_iff _ _).mpr fun ab _ ↦ hge ab.1

end Papers.arxiv_2605_09738

end
