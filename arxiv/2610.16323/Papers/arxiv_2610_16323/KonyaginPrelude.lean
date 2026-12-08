module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tan, "A Lean formalisation of the
   disproof of Ramaekers's conjecture", arXiv:2610.16323 (v1), https://arxiv.org/abs/2610.16323v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2610_16323.Prerequisites.NumberTheory.UnitEquation.NConjecture.Conjectures

/-!
# Konyagin's Warm-Up Lower Bound for Five-Tuples

This module formalizes Section 4.3 (`KonyaginPrelude.lean`, Theorem 2.1 of Hölzl, Kleine, and
Stephan, 2025) from Jeremy Tan, *A Lean formalisation of the disproof of Ramaekers's conjecture*
(`arXiv:2610.16323v1`), proving directly via Konyagin's cubic polynomial splitting
$(x - 1)^3 + 6 x^2 - (x + 1)^3 = -2$ and evaluation along $x_k = 2 \cdot 36^{k+1}$ that the set
quality of `DiophantineQuality.ramaekersTuples 5` is at least $3 / 2$.

## Main declarations

* `Papers.arxiv_2610_16323.KonyaginPrelude.tup`,
  `Papers.arxiv_2610_16323.KonyaginPrelude.sum_tup`: the parametric $5$-tuple
  `(-5, 7, (x - 1)^3, 6 x^2, -(x + 1)^3)` summing identically to $0$.
* `Papers.arxiv_2610_16323.KonyaginPrelude.evalSeq`,
  `Papers.arxiv_2610_16323.KonyaginPrelude.strongSSC_tup_evalSeq`,
  `Papers.arxiv_2610_16323.KonyaginPrelude.pairwiseCoprime_tup_evalSeq`,
  `Papers.arxiv_2610_16323.KonyaginPrelude.tup_evalSeq_mem_ramaekersTuples`:
  the evaluation sequence $x_k = 2 \cdot 36^{k+1}$ satisfying $x_k \equiv 2 \pmod{35}$, its strong
  subsum property via tail subsum-block contraction onto `(-5, 7, -2)`, pairwise coprimality, and
  membership in `DiophantineQuality.ramaekersTuples 5`.
* `Papers.arxiv_2610_16323.quality_ramaekersTuples_five_ge_three_halves`:
  Theorem 2.1 of Hölzl, Kleine, and Stephan (2025), establishing
  $3 / 2 \le \mathrm{quality}(R(5))$.

## Source correspondence

* Section 4.3 (line 615 of `main.tex`, `arXiv:2610.16323v1`):
  `Papers.arxiv_2610_16323.KonyaginPrelude.tup`,
  `Papers.arxiv_2610_16323.KonyaginPrelude.evalSeq`,
  `Papers.arxiv_2610_16323.KonyaginPrelude.tup_evalSeq_mem_ramaekersTuples`,
  `Papers.arxiv_2610_16323.quality_ramaekersTuples_five_ge_three_halves`.

## Formalization Notes

None.
-/

public section

open DiophantineQuality UniqueFactorizationMonoid

namespace Papers.arxiv_2610_16323

namespace KonyaginPrelude

/-- Konyagin's parametric zero-sum $5$-tuple `(-5, 7, (x - 1)^3, 6 * x^2, -(x + 1)^3)`. -/
def tup (x : ℤ) : Fin 5 → ℤ :=
  ![-5, 7, (x - 1) ^ 3, 6 * x ^ 2, -(x + 1) ^ 3]

/-- Definitional expansion of `Papers.arxiv_2610_16323.KonyaginPrelude.tup`. -/
theorem tup_def (x : ℤ) :
    tup x = ![-5, 7, (x - 1) ^ 3, 6 * x ^ 2, -(x + 1) ^ 3] := by
  rfl

@[simp]
theorem tup_zero (x : ℤ) : tup x 0 = -5 := by
  rfl

@[simp]
theorem tup_one (x : ℤ) : tup x 1 = 7 := by
  rfl

@[simp]
theorem tup_two (x : ℤ) : tup x 2 = (x - 1) ^ 3 := by
  rfl

@[simp]
theorem tup_three (x : ℤ) : tup x 3 = 6 * x ^ 2 := by
  rfl

@[simp]
theorem tup_four (x : ℤ) : tup x 4 = -(x + 1) ^ 3 := by
  rfl

/-- For every integer `x`, the coordinates of `tup x` sum to `0`. -/
@[simp]
theorem sum_tup (x : ℤ) : ∑ i, tup x i = 0 := by
  rw [Fin.sum_univ_five]
  simp only [tup_zero, tup_one, tup_two, tup_three, tup_four]
  ring

/-- The evaluation sequence $x_k = 2 \cdot 36^{k+1}$ whose prime factors are $\{2, 3\}$ and which
satisfies $x_k \equiv 2 \pmod{35}$. -/
def evalSeq (k : ℕ) : ℕ :=
  2 * 36 ^ (k + 1)

/-- Definitional expansion of `Papers.arxiv_2610_16323.KonyaginPrelude.evalSeq`. -/
theorem evalSeq_def (k : ℕ) : evalSeq k = 2 * 36 ^ (k + 1) := by
  rfl

/-- Every evaluation point `evalSeq k` is at least $72$. -/
theorem seventy_two_le_evalSeq (k : ℕ) : 72 ≤ evalSeq k := by
  rw [evalSeq_def]
  have h1 : 36 ≤ 36 ^ (k + 1) := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 36) (by omega : 1 ≤ k + 1)
  omega

/-- Congruence `evalSeq k % 35 = 2` for every `k : ℕ`. -/
theorem evalSeq_mod_thirty_five (k : ℕ) : evalSeq k % 35 = 2 := by
  rw [evalSeq_def]
  have hpow : 36 ^ (k + 1) % 35 = 1 := by
    induction k with
    | zero => decide
    | succ m ih => rw [pow_succ, Nat.mul_mod, ih]
  rw [Nat.mul_mod, hpow]

private lemma seven_mul_sq_le_sub_one_cubed {a : ℤ} (ha : 12 ≤ a) :
    7 * a ^ 2 ≤ (a - 1) ^ 3 := by
  set t : ℤ := a - 12
  have ht : 0 ≤ t := by omega
  have ha1_eq : a - 1 = t + 11 := by omega
  have ha_eq : a = t + 12 := by omega
  rw [ha1_eq, ha_eq]
  have hdiff : (t + 11) ^ 3 - 7 * (t + 12) ^ 2 =
      t ^ 3 + 26 * t ^ 2 + 195 * t + 323 := by ring
  have hpos : 0 ≤ t ^ 3 + 26 * t ^ 2 + 195 * t + 323 := by positivity
  linarith

private lemma thirteen_le_signed_cubic_sum {A B C M2 : ℤ} (hM2 : 72 ≤ M2)
    (hABC : A + B + C = -2) (hA : 7 * M2 ≤ A) (hB : B = 6 * M2) (hC : C ≤ -7 * M2)
    (b : Fin 3 → SignType) (hnot : ¬(b 0 = b 1 ∧ b 1 = b 2)) :
    13 ≤ ((b 0 : ℤ) * A + (b 1 : ℤ) * B + (b 2 : ℤ) * C).natAbs := by
  cases hb0 : b 0 <;> cases hb1 : b 1 <;> cases hb2 : b 2
  all_goals simp only [hb0, hb1, hb2, not_true_eq_false, and_self] at hnot
  all_goals
    simp only [SignType.neg_eq_neg_one, SignType.zero_eq_zero, SignType.pos_eq_one,
      SignType.coe_neg_one, SignType.coe_zero, SignType.coe_one]
    omega

/-- For every integer $x \ge 12$, Konyagin's $5$-tuple `tup x` satisfies the strong subsum
condition. -/
theorem strongSSC_tup {x : ℤ} (hx : 12 ≤ x) : StrongSSC (tup x) := by
  let head : Fin 2 → ℤ := ![-5, 7]
  let tail : Fin 3 → ℤ := ![(x - 1) ^ 3, 6 * x ^ 2, -(x + 1) ^ 3]
  let e : Fin (2 + 3) ≃ Fin 5 := finCongr rfl
  have hcomp : tup x ∘ e = Fin.addCases head tail := by
    ext idx
    fin_cases idx <;> (simp [e, head, tail]; rfl)
  have hblock : IsSubsumBlock (Fin.addCases head tail)
      (Finset.univ.map (Fin.natAddEmb 2)) := by
    refine IsSubsumBlock.of_sum_natAbs_lt fun b hnb ↦ ?_
    have hhead : ∑ i : Fin 2, (head i).natAbs = 12 := by decide
    rw [hhead, Fin.sum_univ_three]
    have hnot : ¬(b 0 = b 1 ∧ b 1 = b 2) := by
      rintro ⟨h01, h12⟩
      refine hnb ⟨b 0, fun j ↦ ?_⟩
      fin_cases j
      · rfl
      · exact h01.symm
      · exact (h01.trans h12).symm
    set M2 : ℤ := x ^ 2
    have hM2 : 72 ≤ M2 := by nlinarith
    have hABC : (x - 1) ^ 3 + 6 * x ^ 2 + -(x + 1) ^ 3 = -2 := by ring
    have hA : 7 * M2 ≤ (x - 1) ^ 3 := seven_mul_sq_le_sub_one_cubed hx
    have hC : -(x + 1) ^ 3 ≤ -7 * M2 := by linarith
    change 12 < ((b 0 : ℤ) * (x - 1) ^ 3 + (b 1 : ℤ) * (6 * x ^ 2) +
      (b 2 : ℤ) * -(x + 1) ^ 3).natAbs
    have h13 := thirteen_le_signed_cubic_sum hM2 hABC hA rfl hC b hnot
    omega
  have hsnoc : Fin.snoc head (∑ r : Fin 3, tail r) = ![-5, 7, -2] := by
    have htail_sum : ∑ r : Fin 3, tail r = -2 := by
      rw [Fin.sum_univ_three]
      change (x - 1) ^ 3 + 6 * x ^ 2 + -(x + 1) ^ 3 = -2
      ring
    rw [htail_sum]
    ext idx
    fin_cases idx <;> rfl
  have hbase : StrongSSC (![-5, 7, -2] : Fin 3 → ℤ) := by
    rw [strongSSC_iff]
    intro b hb
    rw [Fin.sum_univ_three] at hb
    change (b 0 : ℤ) * -5 + (b 1 : ℤ) * 7 + (b 2 : ℤ) * -2 = 0 at hb
    refine ⟨b 0, fun j ↦ ?_⟩
    cases hb0 : b 0 <;> cases hb1 : b 1 <;> cases hb2 : b 2 <;>
      simp only [hb0, hb1, hb2, SignType.neg_eq_neg_one, SignType.zero_eq_zero,
        SignType.pos_eq_one, SignType.coe_neg_one, SignType.coe_zero, SignType.coe_one] at hb
    all_goals first | omega | (fin_cases j <;> simp [hb0, hb1, hb2])
  rw [← strongSSC_comp_equiv_iff e, hcomp]
  apply strongSSC_addCases_of_isSubsumBlock hblock
  rwa [hsnoc]

/-- Every tuple `tup (evalSeq k)` satisfies the strong subsum condition. -/
theorem strongSSC_tup_evalSeq (k : ℕ) : StrongSSC (tup (evalSeq k)) :=
  strongSSC_tup (by have := seventy_two_le_evalSeq k; omega)

private lemma pairwiseCoprime_tup_of_mod_of_dvd {x : ℤ} (hmod35 : x % 35 = 2)
    (h6_x : (6 : ℤ) ∣ x) : PairwiseCoprime (tup x) := by
  have hmod5 : x % 5 = 2 := by omega
  have hmod7 : x % 7 = 2 := by omega
  have h2_x : (2 : ℤ) ∣ x := dvd_trans (by decide : (2 : ℤ) ∣ 6) h6_x
  have hcop_5 : ∀ z : ℤ, z % 5 ≠ 0 → IsCoprime (-5 : ℤ) z := fun z hz ↦ by
    refine Int.isCoprime_iff_gcd_eq_one.mpr ?_
    have hcop_nat : Nat.Coprime 5 z.natAbs := by
      rw [(by decide : Nat.Prime 5).coprime_iff_not_dvd]
      intro hd
      have hdz : (5 : ℤ) ∣ z := Int.ofNat_dvd_left.mpr hd
      omega
    simpa [Int.gcd] using hcop_nat
  have hcop_7 : ∀ z : ℤ, z % 7 ≠ 0 → IsCoprime (7 : ℤ) z := fun z hz ↦ by
    refine Int.isCoprime_iff_gcd_eq_one.mpr ?_
    have hcop_nat : Nat.Coprime 7 z.natAbs := by
      rw [(by decide : Nat.Prime 7).coprime_iff_not_dvd]
      intro hd
      have hdz : (7 : ℤ) ∣ z := Int.ofNat_dvd_left.mpr hd
      omega
    simpa [Int.gcd] using hcop_nat
  have hx1_mod5 : (x - 1) % 5 ≠ 0 := by omega
  have hx2_mod5 : (6 * x ^ 2) % 5 ≠ 0 := by
    have hsq : x ^ 2 % 5 = 4 := by
      calc x ^ 2 % 5 = ((x % 5) * (x % 5)) % 5 := by rw [sq, Int.mul_emod]
        _ = 4 := by rw [hmod5]; decide
    have hmul : (6 * x ^ 2) % 5 = 4 := by
      calc (6 * x ^ 2) % 5 = ((6 % 5) * (x ^ 2 % 5)) % 5 := Int.mul_emod _ _ _
        _ = 4 := by rw [hsq]; decide
    omega
  have hxp1_mod5 : (x + 1) % 5 ≠ 0 := by omega
  have hx1_mod7 : (x - 1) % 7 ≠ 0 := by omega
  have hx2_mod7 : (6 * x ^ 2) % 7 ≠ 0 := by
    have hsq : x ^ 2 % 7 = 4 := by
      calc x ^ 2 % 7 = ((x % 7) * (x % 7)) % 7 := by rw [sq, Int.mul_emod]
        _ = 4 := by rw [hmod7]; decide
    have hmul : (6 * x ^ 2) % 7 = 3 := by
      calc (6 * x ^ 2) % 7 = ((6 % 7) * (x ^ 2 % 7)) % 7 := Int.mul_emod _ _ _
        _ = 3 := by rw [hsq]; decide
    omega
  have hxp1_mod7 : (x + 1) % 7 ≠ 0 := by omega
  have hcop_6x2_xm1 : IsCoprime (6 * x ^ 2) (x - 1) :=
    (IsCoprime.sub_one_right_of_dvd h6_x).mul_left
      ((IsCoprime.sub_one_right_of_dvd (dvd_refl x)).pow_left)
  have hcop_6x2_xp1 : IsCoprime (6 * x ^ 2) (x + 1) :=
    (IsCoprime.add_one_right_of_dvd h6_x).mul_left
      ((IsCoprime.add_one_right_of_dvd (dvd_refl x)).pow_left)
  have hlt : ∀ i j : Fin 5, i < j → IsCoprime (tup x i) (tup x j) := by
    intro i j hij
    obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
      fin_cases i <;> simp
    all_goals
      obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
        fin_cases j <;> simp
    all_goals try exact absurd hij (by decide)
    · rw [tup_zero, tup_one]
      exact Int.isCoprime_iff_gcd_eq_one.mpr (by decide)
    · rw [tup_zero, tup_two]
      exact (hcop_5 _ hx1_mod5).pow_right
    · rw [tup_zero, tup_three]
      exact hcop_5 _ hx2_mod5
    · rw [tup_zero, tup_four]
      exact ((hcop_5 _ hxp1_mod5).pow_right).neg_right
    · rw [tup_one, tup_two]
      exact (hcop_7 _ hx1_mod7).pow_right
    · rw [tup_one, tup_three]
      exact hcop_7 _ hx2_mod7
    · rw [tup_one, tup_four]
      exact ((hcop_7 _ hxp1_mod7).pow_right).neg_right
    · rw [tup_two, tup_three]
      exact hcop_6x2_xm1.symm.pow_left
    · rw [tup_two, tup_four]
      exact (IsCoprime.add_one_sub_one_of_two_dvd h2_x).symm.pow_left.pow_right.neg_right
    · rw [tup_three, tup_four]
      exact hcop_6x2_xp1.pow_right.neg_right
  rw [pairwiseCoprime_def]
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt i j h
  · exact (hlt j i h).symm

/-- Every tuple `tup (evalSeq k)` has pairwise coprime coordinates. -/
theorem pairwiseCoprime_tup_evalSeq (k : ℕ) : PairwiseCoprime (tup (evalSeq k)) := by
  have hmod35 : (evalSeq k : ℤ) % 35 = 2 := by
    change (evalSeq k : ℤ) % ((35 : ℕ) : ℤ) = ((2 : ℕ) : ℤ)
    rw [← Int.natCast_emod, evalSeq_mod_thirty_five]
  have h6_x : (6 : ℤ) ∣ (evalSeq k : ℤ) := by
    refine ⟨(12 * 36 ^ k : ℕ), ?_⟩
    simp only [evalSeq_def, pow_succ]
    push_cast
    ring
  exact pairwiseCoprime_tup_of_mod_of_dvd hmod35 h6_x

/-- Every tuple `tup (evalSeq k)` belongs to `ramaekersTuples 5`. -/
theorem tup_evalSeq_mem_ramaekersTuples (k : ℕ) :
    tup (evalSeq k) ∈ ramaekersTuples 5 :=
  mem_ramaekersTuples_iff.mpr
    ⟨sum_tup _, (strongSSC_tup_evalSeq k).ssc, pairwiseCoprime_tup_evalSeq k⟩

end KonyaginPrelude

/-- **Theorem 2.1 of Hölzl, Kleine, and Stephan (2025)**: Konyagin's cubic warm-up construction
shows that the set quality of `ramaekersTuples 5` is at least $3 / 2$. -/
theorem quality_ramaekersTuples_five_ge_three_halves :
    (3 / 2 : ENNReal) ≤ quality (ramaekersTuples 5) := by
  let xN : ℕ → ℕ := KonyaginPrelude.evalSeq
  let xZ : ℕ → ℤ := fun k ↦ (xN k : ℤ)
  let xR : ℕ → ℝ := fun k ↦ (xN k : ℝ)
  let seq : ℕ → Fin 5 → ℤ := fun k ↦ KonyaginPrelude.tup (xZ k)
  have hxR_tendsto : Filter.Tendsto xR Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun k : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
    have hk : k ≤ xN k := by
      dsimp only [xN]
      rw [KonyaginPrelude.evalSeq_def]
      have hpow : k ≤ 2 ^ (k + 1) :=
        (Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
      have h36 : 2 ^ (k + 1) ≤ 36 ^ (k + 1) := Nat.pow_le_pow_left (by decide) (k + 1)
      omega
    change (k : ℝ) ≤ ((xN k : ℕ) : ℝ)
    exact_mod_cast hk
  have hxZ_ge : ∀ k, (72 : ℤ) ≤ xZ k := fun k ↦
    Int.ofNat_le.mpr (KonyaginPrelude.seventy_two_le_evalSeq k)
  have hmem : ∀ᶠ k in Filter.atTop, seq k ∈ ramaekersTuples 5 :=
    Filter.Eventually.of_forall KonyaginPrelude.tup_evalSeq_mem_ramaekersTuples
  have hprod : ∀ᶠ k in Filter.atTop, 1 < (∏ i, seq k i).natAbs := by
    refine Filter.Eventually.of_forall fun k ↦ ?_
    have hx_ge := hxZ_ge k
    have h0 : 1 < (seq k 0).natAbs := by simp [seq]
    have h1 : 1 ≤ (seq k 1).natAbs := by simp [seq]
    have h2 : 1 ≤ (seq k 2).natAbs :=
      Int.natAbs_pos.mpr (pow_ne_zero 3 (by omega : xZ k - 1 ≠ 0))
    have h3 : 1 ≤ (seq k 3).natAbs := by
      have hpos : 0 < 6 * (xZ k) ^ 2 := by nlinarith
      exact Int.natAbs_pos.mpr hpos.ne'
    have h4 : 1 ≤ (seq k 4).natAbs :=
      Int.natAbs_pos.mpr (neg_ne_zero.mpr (pow_ne_zero 3 (by omega : xZ k + 1 ≠ 0)))
    rw [Fin.prod_univ_five]
    simp only [Int.natAbs_mul]
    have h01 : 2 ≤ (seq k 0).natAbs * (seq k 1).natAbs := by nlinarith
    have h012 : 2 ≤ (seq k 0).natAbs * (seq k 1).natAbs * (seq k 2).natAbs := by nlinarith
    have h0123 : 2 ≤ (seq k 0).natAbs * (seq k 1).natAbs * (seq k 2).natAbs *
        (seq k 3).natAbs := by nlinarith
    nlinarith
  have hmax : ∀ᶠ k in Filter.atTop, xR k ^ (3 : ℝ) ≤ (maxAbs (seq k) : ℝ) := by
    refine Filter.Eventually.of_forall fun k ↦ ?_
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hx_ge := hxZ_ge k
    have hle_max : (seq k 4).natAbs ≤ maxAbs (seq k) := natAbs_le_maxAbs (seq k) 4
    have hval : ((seq k 4).natAbs : ℤ) = (xZ k + 1) ^ 3 := by
      simp only [seq, KonyaginPrelude.tup_four, Int.natAbs_neg]
      exact Int.natAbs_of_nonneg (pow_nonneg (by omega) 3)
    have hpow_le : xN k ^ 3 ≤ (seq k 4).natAbs := by
      have hZ : ((xN k ^ 3 : ℕ) : ℤ) ≤ ((seq k 4).natAbs : ℤ) := by
        rw [hval, Nat.cast_pow]
        change (xZ k) ^ 3 ≤ (xZ k + 1) ^ 3
        exact pow_le_pow_left₀ (by omega) (by omega) 3
      exact Int.ofNat_le.mp hZ
    have hN_le : xN k ^ 3 ≤ maxAbs (seq k) := le_trans hpow_le hle_max
    change ((xN k : ℝ) ^ 3) ≤ (maxAbs (seq k) : ℝ)
    exact_mod_cast hN_le
  have hrad : ∀ᶠ k in Filter.atTop,
      ((radical (∏ i, seq k i) : ℤ) : ℝ) ≤ 420 * xR k ^ (2 : ℝ) := by
    refine Filter.Eventually.of_forall fun k ↦ ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hx_ge := hxZ_ge k
    have h6x2 : 6 * (xZ k) ^ 2 = (2 : ℤ) ^ (4 * k + 7) * (3 : ℤ) ^ (4 * k + 5) := by
      simp only [xZ, xN, KonyaginPrelude.evalSeq_def]
      push_cast
      have h36 : (36 : ℤ) ^ (k + 1) = (2 : ℤ) ^ (2 * k + 2) * (3 : ℤ) ^ (2 * k + 2) := by
        calc (36 : ℤ) ^ (k + 1) = ((2 ^ 2 : ℤ) * (3 ^ 2 : ℤ)) ^ (k + 1) := by norm_num
          _ = ((2 : ℤ) ^ 2) ^ (k + 1) * ((3 : ℤ) ^ 2) ^ (k + 1) := mul_pow _ _ _
          _ = (2 : ℤ) ^ (2 * k + 2) * (3 : ℤ) ^ (2 * k + 2) := by
              have hexp : 2 * (k + 1) = 2 * k + 2 := by omega
              rw [← pow_mul, ← pow_mul, hexp]
      rw [h36]
      calc 6 * (2 * ((2 : ℤ) ^ (2 * k + 2) * (3 : ℤ) ^ (2 * k + 2))) ^ 2
          = (2 ^ 3 * ((2 : ℤ) ^ (2 * k + 2)) ^ 2) * (3 ^ 1 * ((3 : ℤ) ^ (2 * k + 2)) ^ 2) := by
              ring
        _ = (2 : ℤ) ^ (4 * k + 7) * (3 : ℤ) ^ (4 * k + 5) := by
            have he1 : 3 + (2 * k + 2) * 2 = 4 * k + 7 := by omega
            have he2 : 1 + (2 * k + 2) * 2 = 4 * k + 5 := by omega
            rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, he1, he2]
    have hrad_6x2 : radical (6 * (xZ k) ^ 2) ≤ 6 := by
      rw [h6x2]
      have hle := Int.radical_mul_le ((2 : ℤ) ^ (4 * k + 7)) ((3 : ℤ) ^ (4 * k + 5))
      rw [Int.radical_pow_eq 2 (by omega), Int.radical_pow_eq 3 (by omega)] at hle
      have hr2 : radical (2 : ℤ) ≤ 2 := Int.radical_le_natAbs (by decide : (2 : ℤ) ≠ 0)
      have hr3 : radical (3 : ℤ) ≤ 3 := Int.radical_le_natAbs (by decide : (3 : ℤ) ≠ 0)
      have hp2 : 0 ≤ radical (2 : ℤ) := (Int.radical_pos 2).le
      have hp3 : 0 ≤ radical (3 : ℤ) := (Int.radical_pos 3).le
      nlinarith
    have hprod_eq : ∏ i, seq k i =
        (35 : ℤ) * (6 * (xZ k) ^ 2) * (xZ k - 1) ^ 3 * (xZ k + 1) ^ 3 := by
      dsimp only [seq]
      rw [Fin.prod_univ_five]
      simp only [KonyaginPrelude.tup_zero, KonyaginPrelude.tup_one, KonyaginPrelude.tup_two,
        KonyaginPrelude.tup_three, KonyaginPrelude.tup_four]
      ring
    have hrad_Z : radical (∏ i, seq k i) ≤ 420 * (xZ k) ^ 2 := by
      rw [hprod_eq]
      set B1 := 6 * (xZ k) ^ 2
      set B2 := (xZ k - 1) ^ 3
      set B3 := (xZ k + 1) ^ 3
      have h1 := Int.radical_mul_le (35 * B1 * B2) B3
      have h2 := Int.radical_mul_le (35 * B1) B2
      have h3 := Int.radical_mul_le 35 B1
      have hr35 : radical (35 : ℤ) ≤ 35 := Int.radical_le_natAbs (by decide : (35 : ℤ) ≠ 0)
      have hrB2 : radical B2 ≤ xZ k := by
        dsimp only [B2]
        rw [Int.radical_pow_eq _ (by decide)]
        have hle := Int.radical_le_natAbs (show xZ k - 1 ≠ 0 by omega)
        have hn := Int.natAbs_of_nonneg (show 0 ≤ xZ k - 1 by omega)
        omega
      have hrB3 : radical B3 ≤ 2 * xZ k := by
        dsimp only [B3]
        rw [Int.radical_pow_eq _ (by decide)]
        have hle := Int.radical_le_natAbs (show xZ k + 1 ≠ 0 by omega)
        have hn := Int.natAbs_of_nonneg (show 0 ≤ xZ k + 1 by omega)
        omega
      have hp35 : 0 ≤ radical (35 : ℤ) := (Int.radical_pos 35).le
      have hp1 : 0 ≤ radical B1 := (Int.radical_pos B1).le
      have hp2 : 0 ≤ radical B2 := (Int.radical_pos B2).le
      have hp3 : 0 ≤ radical B3 := (Int.radical_pos B3).le
      have hstep1 : radical (35 * B1) ≤ 210 := by
        have hm := mul_le_mul hr35 hrad_6x2 hp1 (by decide)
        linarith
      have hstep2 : radical (35 * B1 * B2) ≤ 210 * xZ k :=
        le_trans h2 (mul_le_mul hstep1 hrB2 hp2 (by decide))
      have hstep3 : radical (35 * B1 * B2 * B3) ≤ (210 * xZ k) * (2 * xZ k) :=
        le_trans h1 (mul_le_mul hstep2 hrB3 hp3 (by omega))
      calc radical (35 * B1 * B2 * B3)
          ≤ (210 * xZ k) * (2 * xZ k) := hstep3
        _ = 420 * (xZ k) ^ 2 := by ring
    have hcast : (((420 * (xZ k) ^ 2 : ℤ)) : ℝ) = 420 * xR k ^ 2 := by
      simp [xZ, xR]
    rw [← hcast]
    exact_mod_cast hrad_Z
  have hseq := div_le_quality_of_seq_bound seq xR hxR_tendsto
    (c := 3) (d := 2) (C := 420) (by norm_num) (by norm_num) (by norm_num) hmem hprod hmax hrad
  have hofReal : ENNReal.ofReal ((3 : ℝ) / 2) = (3 / 2 : ENNReal) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rwa [hofReal] at hseq

end Papers.arxiv_2610_16323
