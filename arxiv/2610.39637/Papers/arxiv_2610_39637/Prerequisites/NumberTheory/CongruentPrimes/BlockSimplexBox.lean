module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39637.Prerequisites.NumberTheory.CongruentPrimes.BlockSimplexWeight

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Multi-Block Dyadic Cutoffs and Good-Tuple Box Concentration

This module defines dyadically scaled multi-block sieve cutoffs `Nat.blockCutoff`, proves basic
coprime-squarefree divisor tail bounds, establishes the half-mass good-tuple concentration theorem
`Nat.exists_blockSimplexGood_subset` inside dependent coordinate boxes, and evaluates
`Nat.blockSimplexWeight` on good tuples under standard Lean axioms.

## Main declarations

* `Nat.blockCutoff`, `Nat.blockCutoff_def`, `Nat.blockCutoffProd`, `Nat.blockCutoffProd_def`,
  `Nat.prod_blockCutoff_eq_blockCutoffProd`, `Nat.le_blockCutoff`,
  `Nat.blockCutoff_le_blockCutoffProd`, `Nat.log_blockCutoff_ge_div_pow_two_mul_log_prod`,
  `Nat.log_blockCutoff_le_div_pow_two_mul_log_prod`: dyadic block cutoffs
  $R_b = R_{\mathrm{base}}^{2^{M - 1 - b}}$ with product
  $R_{\mathrm{all}} = R_{\mathrm{base}}^{2^M - 1}$, monotonicity, and logarithmic bounds.
* `Nat.sum_sqfreeCoprimeFinset_dvd_le`, `Nat.sum_sqfreeCoprimeFinset_primeInvTotientSum_mul_le`:
  antitone weighted divisor and prime reciprocal totient bounds over `Nat.sqfreeCoprimeFinset`.
* `Nat.exists_blockSimplexGood_subset`: Chebyshev concentration showing that pairwise coprime,
  log-bounded, small-prime-divisor tuples capture at least half the $L^2$ mass of any coordinate
  sub-box.
* `Nat.blockSimplexWeight_eq_prod_step_of_good`, `Nat.blockSimplexWeight_pair_support`: exact
  product evaluation on good tuples and six-part `PairUpperSieve` support property.
-/

public section

namespace Nat

/-! ### 1. Dyadic block cutoffs and logarithmic ratios -/

/-- Dyadically scaled block sieve cutoff $R_{\mathrm{base}}^{2^{M - 1 - b}}$ for block
$b : \mathrm{Fin}\,M$. -/
def blockCutoff (M R_base : ℕ) (b : Fin M) : ℕ :=
  R_base ^ (2 ^ (M - 1 - b.1))

/-- Definitional unfolding of `Nat.blockCutoff`. -/
theorem blockCutoff_def (M R_base : ℕ) (b : Fin M) :
    blockCutoff M R_base b = R_base ^ (2 ^ (M - 1 - b.1)) := by
  rfl

/-- Total multi-block sieve cutoff $R_{\mathrm{all}} = R_{\mathrm{base}}^{2^M - 1}$. -/
def blockCutoffProd (M R_base : ℕ) : ℕ :=
  R_base ^ (2 ^ M - 1)

/-- Definitional unfolding of `Nat.blockCutoffProd`. -/
theorem blockCutoffProd_def (M R_base : ℕ) :
    blockCutoffProd M R_base = R_base ^ (2 ^ M - 1) := by
  rfl

private lemma sum_fin_pow_two_rev (M : ℕ) :
    ∑ b : Fin M, 2 ^ (M - 1 - b.1) = 2 ^ M - 1 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Fin.sum_univ_succ]
    have h0 : (M + 1 - 1 - (0 : Fin (M + 1)).1) = M := by simp
    have htail : ∀ i : Fin M, (M + 1 - 1 - i.succ.1) = M - 1 - i.1 := fun i ↦ by
      simp only [Fin.val_succ]; omega
    simp only [h0, htail, ih]
    have h1 : 1 ≤ 2 ^ M := Nat.one_le_pow M 2 (by norm_num)
    have hpow : 2 ^ (M + 1) = 2 ^ M + 2 ^ M := by rw [pow_succ]; ring
    omega

/-- Product of `Nat.blockCutoff M R_base` over `b : Fin M` equals `Nat.blockCutoffProd M R_base`. -/
theorem prod_blockCutoff_eq_blockCutoffProd (M R_base : ℕ) :
    ∏ b : Fin M, blockCutoff M R_base b = blockCutoffProd M R_base := by
  rw [blockCutoffProd_def]
  simp only [blockCutoff_def, Finset.prod_pow_eq_pow_sum, sum_fin_pow_two_rev]

/-- Lower bound `R_base ≤ Nat.blockCutoff M R_base b`. -/
theorem le_blockCutoff (M R_base : ℕ) (b : Fin M) :
    R_base ≤ blockCutoff M R_base b := by
  rw [blockCutoff_def]
  rcases eq_or_ne R_base 0 with rfl | hR0
  · exact Nat.zero_le _
  · have hexp : 1 ≤ 2 ^ (M - 1 - b.1) := Nat.one_le_pow _ 2 (by norm_num)
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.pos_of_ne_zero hR0) hexp

/-- Upper bound `Nat.blockCutoff M R_base b ≤ Nat.blockCutoffProd M R_base` for `1 ≤ R_base`. -/
theorem blockCutoff_le_blockCutoffProd {M R_base : ℕ} (hR : 1 ≤ R_base) (b : Fin M) :
    blockCutoff M R_base b ≤ blockCutoffProd M R_base := by
  rw [blockCutoff_def, blockCutoffProd_def]
  have hM : 1 ≤ M := Nat.pos_of_ne_zero (by rintro rfl; exact b.elim0)
  have hexp1 : 2 ^ (M - 1 - b.1) ≤ 2 ^ (M - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hexp2 : 2 ^ (M - 1) ≤ 2 ^ M - 1 := by
    have h1 : 1 ≤ 2 ^ (M - 1) := Nat.one_le_pow _ 2 (by norm_num)
    have hpow : 2 ^ M = 2 * 2 ^ (M - 1) := by
      conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ]
      ring
    omega
  exact Nat.pow_le_pow_right hR (hexp1.trans hexp2)

/-- Lower logarithmic ratio `log (blockCutoffProd) / 2^(b+1) ≤ log (blockCutoff b)`. -/
theorem log_blockCutoff_ge_div_pow_two_mul_log_prod {M R_base : ℕ} (hR : 2 ≤ R_base)
    (b : Fin M) :
    (1 / ((2 ^ (b.1 + 1) : ℕ) : ℝ)) * Real.log (blockCutoffProd M R_base : ℝ) ≤
      Real.log (blockCutoff M R_base b : ℝ) := by
  have hlogR : 0 ≤ Real.log (R_base : ℝ) :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < R_base))).le
  simp only [blockCutoffProd_def, blockCutoff_def, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  have hM_mul : 2 ^ M = 2 ^ (b.1 + 1) * 2 ^ (M - 1 - b.1) := by
    rw [← _root_.pow_add]
    congr 1; omega
  have hnat : 2 ^ M - 1 ≤ 2 ^ (b.1 + 1) * 2 ^ (M - 1 - b.1) := by omega
  have hreal : ((2 ^ M - 1 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (b.1 + 1) * (2 : ℝ) ^ (M - 1 - b.1) := by
    exact_mod_cast hnat
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (b.1 + 1) := by positivity
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hpos2]
  have h1 := mul_le_mul_of_nonneg_right hreal hlogR
  linarith

/-- Upper logarithmic ratio `log (blockCutoff b) ≤ log (blockCutoffProd) / 2^b`. -/
theorem log_blockCutoff_le_div_pow_two_mul_log_prod {M R_base : ℕ} (hR : 2 ≤ R_base)
    (b : Fin M) :
    Real.log (blockCutoff M R_base b : ℝ) ≤
      (1 / ((2 ^ b.1 : ℕ) : ℝ)) * Real.log (blockCutoffProd M R_base : ℝ) := by
  have hM : 1 ≤ M := Nat.pos_of_ne_zero (by rintro rfl; exact b.elim0)
  have hlogR : 0 ≤ Real.log (R_base : ℝ) :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < R_base))).le
  simp only [blockCutoffProd_def, blockCutoff_def, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  have hM_mul : 2 ^ (M - 1) = 2 ^ b.1 * 2 ^ (M - 1 - b.1) := by
    rw [← _root_.pow_add]
    congr 1; omega
  have hexp2 : 2 ^ (M - 1) ≤ 2 ^ M - 1 := by
    have h1 : 1 ≤ 2 ^ (M - 1) := Nat.one_le_pow _ 2 (by norm_num)
    have hpow : 2 ^ M = 2 * 2 ^ (M - 1) := by
      conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ]
      ring
    omega
  have hreal : (2 : ℝ) ^ b.1 * (2 : ℝ) ^ (M - 1 - b.1) ≤ ((2 ^ M - 1 : ℕ) : ℝ) := by
    exact_mod_cast (hM_mul ▸ hexp2 : 2 ^ b.1 * 2 ^ (M - 1 - b.1) ≤ 2 ^ M - 1)
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ b.1 := by positivity
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos2]
  have h1 := mul_le_mul_of_nonneg_right hreal hlogR
  linarith

/-! ### 2. Dependent product-box identities and Chebyshev block concentration -/

private lemma sum_piFinset_prod_dep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset ℕ) (w : ι → ℕ → ℝ) :
    (∑ u ∈ Fintype.piFinset S, ∏ l : ι, w l (u l)) = ∏ l : ι, ∑ a ∈ S l, w l a := by
  classical
  set S_all : Finset ℕ := Finset.univ.biUnion S
  let g : ι → ℕ → ℝ := fun l a ↦ if a ∈ S l then w l a else 0
  have hsub : Fintype.piFinset S ⊆ Fintype.piFinset (fun _ : ι ↦ S_all) := by
    intro u hu
    rw [Fintype.mem_piFinset] at hu ⊢
    intro l
    exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, hu l⟩
  have hlhs : (∑ u ∈ Fintype.piFinset S, ∏ l : ι, w l (u l)) =
      ∑ u ∈ Fintype.piFinset (fun _ : ι ↦ S_all), ∏ l : ι, g l (u l) := by
    calc ∑ u ∈ Fintype.piFinset S, ∏ l : ι, w l (u l)
        = ∑ u ∈ Fintype.piFinset S, ∏ l : ι, g l (u l) :=
          Finset.sum_congr rfl fun u hu ↦ Finset.prod_congr rfl fun l _ ↦ by
            simp [g, Fintype.mem_piFinset.mp hu l]
      _ = ∑ u ∈ Fintype.piFinset (fun _ : ι ↦ S_all), ∏ l : ι, g l (u l) := by
          refine Finset.sum_subset hsub fun u _ hnot ↦ ?_
          rw [Fintype.mem_piFinset] at hnot
          push Not at hnot
          rcases hnot with ⟨l, hl⟩
          exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [g, hl])
  have hrhs : (∏ l : ι, ∑ a ∈ S l, w l a) = ∏ l : ι, ∑ a ∈ S_all, g l a := by
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    have hSl : S l ⊆ S_all := fun a ha ↦ Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, ha⟩
    calc ∑ a ∈ S l, w l a
        = ∑ a ∈ S l, g l a :=
          Finset.sum_congr rfl fun a ha ↦ by simp [g, ha]
      _ = ∑ a ∈ S_all, g l a :=
          Finset.sum_subset hSl fun a _ hna ↦ by simp [g, hna]
  rw [hlhs, hrhs, Finset.sum_prod_piFinset]

private lemma sum_piFinset_coord_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset ℕ) (w : ι → ℕ → ℝ) (f : ℕ → ℝ) (j : ι) :
    (∑ u ∈ Fintype.piFinset S, f (u j) * ∏ l : ι, w l (u l)) =
      (∑ a ∈ S j, f a * w j a) * ∏ l ∈ Finset.univ.erase j, ∑ a ∈ S l, w l a := by
  have hrew : ∀ u : ι → ℕ,
      f (u j) * ∏ l : ι, w l (u l) =
        ∏ l : ι, (if l = j then f (u l) * w l (u l) else w l (u l)) := fun u ↦ by
    rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ w l (u l)) (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ
        (fun l ↦ if l = j then f (u l) * w l (u l) else w l (u l)) (Finset.mem_univ j),
      ite_eq_left rfl, ← mul_assoc]
    congr 1
    exact Finset.prod_congr rfl fun l hl ↦ (ite_eq_right (Finset.mem_erase.mp hl).1).symm
  simp_rw [hrew]
  rw [sum_piFinset_prod_dep S (fun l a ↦ if l = j then f a * w l a else w l a),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  congr 1
  · exact Finset.sum_congr rfl fun a _ ↦ ite_eq_left rfl
  · exact Finset.prod_congr rfl fun l hl ↦
      Finset.sum_congr rfl fun a _ ↦ ite_eq_right (Finset.mem_erase.mp hl).1

private lemma sum_piFinset_two_coord_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset ℕ) (w : ι → ℕ → ℝ) (g₁ g₂ : ℕ → ℝ) {i j : ι} (hij : i ≠ j) :
    (∑ u ∈ Fintype.piFinset S, g₁ (u i) * g₂ (u j) * ∏ l : ι, w l (u l)) =
      (∑ a ∈ S i, g₁ a * w i a) * (∑ b ∈ S j, g₂ b * w j b) *
        ∏ l ∈ (Finset.univ.erase i).erase j, ∑ a ∈ S l, w l a := by
  have hj_mem : j ∈ (Finset.univ : Finset ι).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  let h : ι → ℕ → ℝ := fun l a ↦
    if l = i then g₁ a * w l a else if l = j then g₂ a * w l a else w l a
  have hrew : ∀ u : ι → ℕ, g₁ (u i) * g₂ (u j) * ∏ l : ι, w l (u l) = ∏ l : ι, h l (u l) := by
    intro u
    rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ w l (u l)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun l ↦ w l (u l)) hj_mem,
      ← Finset.mul_prod_erase Finset.univ (fun l ↦ h l (u l)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun l ↦ h l (u l)) hj_mem]
    have hi_val : h i (u i) = g₁ (u i) * w i (u i) := by simp [h]
    have hj_val : h j (u j) = g₂ (u j) * w j (u j) := by simp [h, hij.symm]
    have hrest : ∏ l ∈ (Finset.univ.erase i).erase j, h l (u l) =
        ∏ l ∈ (Finset.univ.erase i).erase j, w l (u l) :=
      Finset.prod_congr rfl fun l hl ↦ by
        rcases Finset.mem_erase.mp hl with ⟨hlj, hl1⟩
        have hli := (Finset.mem_erase.mp hl1).1
        simp [h, hli, hlj]
    rw [hi_val, hj_val, hrest]; ring
  simp_rw [hrew]
  rw [sum_piFinset_prod_dep S h,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
  have hsi : ∑ a ∈ S i, h i a = ∑ a ∈ S i, g₁ a * w i a :=
    Finset.sum_congr rfl fun a _ ↦ by simp [h]
  have hsj : ∑ b ∈ S j, h j b = ∑ b ∈ S j, g₂ b * w j b :=
    Finset.sum_congr rfl fun b _ ↦ by simp [h, hij.symm]
  have hsrest : ∏ l ∈ (Finset.univ.erase i).erase j, ∑ a ∈ S l, h l a =
      ∏ l ∈ (Finset.univ.erase i).erase j, ∑ a ∈ S l, w l a :=
    Finset.prod_congr rfl fun l hl ↦ Finset.sum_congr rfl fun a _ ↦ by
      rcases Finset.mem_erase.mp hl with ⟨hlj, hl1⟩
      have hli := (Finset.mem_erase.mp hl1).1
      simp [h, hli, hlj]
  rw [hsi, hsj, hsrest]; ring

private lemma sum_piFinset_two_coord_filter_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset ℕ) (w : ι → ℕ → ℝ) (P : ℕ → Prop) [DecidablePred P]
    {c : ℝ} (hw : ∀ l a, a ∈ S l → 0 ≤ w l a) (hc : 0 ≤ c)
    (hP : ∀ l, ∑ a ∈ (S l).filter P, w l a ≤ c * ∑ a ∈ S l, w l a)
    {i j : ι} (hij : i ≠ j) :
    (∑ u ∈ (Fintype.piFinset S).filter (fun u ↦ P (u i) ∧ P (u j)), ∏ l : ι, w l (u l)) ≤
      c ^ 2 * ∏ l : ι, ∑ a ∈ S l, w l a := by
  let g : ℕ → ℝ := fun a ↦ if P a then 1 else 0
  have hflt : (∑ u ∈ (Fintype.piFinset S).filter (fun u ↦ P (u i) ∧ P (u j)), ∏ l : ι, w l (u l)) =
      ∑ u ∈ Fintype.piFinset S, g (u i) * g (u j) * ∏ l : ι, w l (u l) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h1 : P (u i) <;> by_cases h2 : P (u j) <;> simp [g, h1, h2]
  rw [hflt, sum_piFinset_two_coord_eq S w g g hij]
  have hgi : ∑ a ∈ S i, g a * w i a = ∑ a ∈ (S i).filter P, w i a := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [g]
  have hgj : ∑ b ∈ S j, g b * w j b = ∑ b ∈ (S j).filter P, w j b := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun b _ ↦ by simp [g]
  rw [hgi, hgj]
  have hj_mem : j ∈ (Finset.univ : Finset ι).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hprod_eq : (∏ l : ι, ∑ a ∈ S l, w l a) =
      (∑ a ∈ S i, w i a) * (∑ b ∈ S j, w j b) *
        ∏ l ∈ (Finset.univ.erase i).erase j, ∑ a ∈ S l, w l a := by
    rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ ∑ a ∈ S l, w l a) (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun l ↦ ∑ a ∈ S l, w l a) hj_mem]
    ring
  rw [hprod_eq]
  have hMi : 0 ≤ ∑ a ∈ S i, w i a := Finset.sum_nonneg fun a ha ↦ hw i a ha
  have hMj : 0 ≤ ∑ b ∈ S j, w j b := Finset.sum_nonneg fun b hb ↦ hw j b hb
  have hMrest : 0 ≤ ∏ l ∈ (Finset.univ.erase i).erase j, ∑ a ∈ S l, w l a :=
    Finset.prod_nonneg fun l _ ↦ Finset.sum_nonneg fun a ha ↦ hw l a ha
  have hmul := mul_le_mul (hP i) (hP j) (Finset.sum_nonneg fun b hb ↦
    hw j b (Finset.mem_filter.mp hb).1) (mul_nonneg hc hMi)
  calc (∑ a ∈ (S i).filter P, w i a) * (∑ b ∈ (S j).filter P, w j b) *
          ∏ l ∈ (Finset.univ.erase i).erase j, ∑ a ∈ S l, w l a
      ≤ (c * ∑ a ∈ S i, w i a) * (c * ∑ b ∈ S j, w j b) *
          ∏ l ∈ (Finset.univ.erase i).erase j, ∑ a ∈ S l, w l a :=
        mul_le_mul_of_nonneg_right hmul hMrest
    _ = c ^ 2 * ((∑ a ∈ S i, w i a) * (∑ b ∈ S j, w j b) *
          ∏ l ∈ (Finset.univ.erase i).erase j, ∑ a ∈ S l, w l a) := by ring

/-- Divisor restriction bound for antitone weights over `Nat.sqfreeCoprimeFinset`. -/
theorem sum_sqfreeCoprimeFinset_dvd_le {W R p : ℕ} {g : ℕ → ℝ} (hp : p.Prime)
    (hg_nn : ∀ u, 0 ≤ g u) (hg_anti : ∀ u₁ u₂, 1 ≤ u₁ → u₁ ≤ u₂ → g u₂ ≤ g u₁) :
    (∑ u ∈ (sqfreeCoprimeFinset W R).filter (p ∣ ·), g u / (u.totient : ℝ)) ≤
      (p.totient : ℝ)⁻¹ * ∑ a ∈ sqfreeCoprimeFinset W R, g a / (a.totient : ℝ) := by
  set S := sqfreeCoprimeFinset W R
  set Sp := S.filter (p ∣ ·)
  have hinj : Set.InjOn (· / p) (Sp : Set ℕ) := by
    intro u₁ hu₁ u₂ hu₂ hdiv
    dsimp at hdiv
    have hd₁ : p ∣ u₁ := (Finset.mem_filter.mp hu₁).2
    have hd₂ : p ∣ u₂ := (Finset.mem_filter.mp hu₂).2
    rw [← Nat.div_mul_cancel hd₁, hdiv, Nat.div_mul_cancel hd₂]
  have himg : Sp.image (· / p) ⊆ S := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
    rcases Finset.mem_filter.mp hu with ⟨huS, hdvd⟩
    rw [mem_sqfreeCoprimeFinset_iff] at huS ⊢
    rcases huS with ⟨hu1, huR, hsq, hcop⟩
    have hmul : u / p * p = u := Nat.div_mul_cancel hdvd
    have ha1 : 1 ≤ u / p := Nat.div_pos (Nat.le_of_dvd hu1 hdvd) hp.pos
    exact ⟨ha1, (Nat.div_le_self u p).trans huR,
      (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hsq)).2.1,
      (Nat.coprime_mul_iff_left.mp (hmul.symm ▸ hcop)).1⟩
  have hterm : ∀ u ∈ Sp,
      g u / (u.totient : ℝ) ≤ (p.totient : ℝ)⁻¹ * (g (u / p) / ((u / p).totient : ℝ)) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huS, hdvd⟩
    rw [mem_sqfreeCoprimeFinset_iff] at huS
    rcases huS with ⟨hu1, _, hsq, _⟩
    have hmul : u / p * p = u := Nat.div_mul_cancel hdvd
    have ha1 : 1 ≤ u / p := Nat.div_pos (Nat.le_of_dvd hu1 hdvd) hp.pos
    have hcop_ap : (u / p).Coprime p := (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hsq)).1
    have htot : u.totient = (u / p).totient * p.totient := by
      conv_lhs => rw [← hmul]
      exact Nat.totient_mul hcop_ap
    have hg_le : g u ≤ g (u / p) := hg_anti (u / p) u ha1 (Nat.div_le_self u p)
    rw [htot, Nat.cast_mul, div_eq_mul_inv, mul_inv,
      show g (u / p) / ((u / p).totient : ℝ) = g (u / p) * ((u / p).totient : ℝ)⁻¹ by
        rw [div_eq_mul_inv],
      show g u * (((u / p).totient : ℝ)⁻¹ * (p.totient : ℝ)⁻¹) =
        (p.totient : ℝ)⁻¹ * (g u * ((u / p).totient : ℝ)⁻¹) by ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hg_le (by positivity)) (by positivity)
  calc ∑ u ∈ Sp, g u / (u.totient : ℝ)
      ≤ ∑ u ∈ Sp, (p.totient : ℝ)⁻¹ * (g (u / p) / ((u / p).totient : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (p.totient : ℝ)⁻¹ * ∑ u ∈ Sp, g (u / p) / ((u / p).totient : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ = (p.totient : ℝ)⁻¹ * ∑ a ∈ Sp.image (· / p), g a / (a.totient : ℝ) := by
        rw [Finset.sum_image (f := fun a : ℕ ↦ g a / (a.totient : ℝ)) hinj]
    _ ≤ (p.totient : ℝ)⁻¹ * ∑ a ∈ S, g a / (a.totient : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg himg fun a _ _ ↦
            div_nonneg (hg_nn a) (by positivity))
          (by positivity)

/-- Weighted prime reciprocal-totient bound over `Nat.sqfreeCoprimeFinset`. -/
theorem sum_sqfreeCoprimeFinset_primeInvTotientSum_mul_le {B₀ W R : ℕ} {g : ℕ → ℝ}
    (hB₀ : 3 ≤ B₀) (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    (hg_nn : ∀ u, 0 ≤ g u) (hg_anti : ∀ u₁ u₂, 1 ≤ u₁ → u₁ ≤ u₂ → g u₂ ≤ g u₁) :
    (∑ a ∈ sqfreeCoprimeFinset W R, primeInvTotientSum a * (g a / (a.totient : ℝ))) ≤
      (2 / ((B₀ : ℝ) - 1)) * ∑ a ∈ sqfreeCoprimeFinset W R, g a / (a.totient : ℝ) := by
  set S := sqfreeCoprimeFinset W R
  set PS := (S.erase 1).filter Nat.Prime
  let w : ℕ → ℝ := fun a ↦ g a / (a.totient : ℝ)
  have hw_nn : ∀ a, 0 ≤ w a := fun a ↦ div_nonneg (hg_nn a) (by positivity)
  have hPS_sum : ∑ p ∈ PS, ((p.totient : ℝ)⁻¹) ^ 2 ≤ 2 / ((B₀ : ℝ) - 1) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ by positivity).trans
      (sum_sqfreeCoprimeFinset_erase_one_inv_totient_sq_le hB₀ hW_primes)
  have hterm : ∀ a ∈ S, primeInvTotientSum a * w a =
      ∑ p ∈ PS, if p ∣ a then (p.totient : ℝ)⁻¹ * w a else 0 := fun a ha ↦ by
    rw [primeInvTotientSum_def, Finset.sum_mul, ← Finset.sum_filter]
    have hflt : PS.filter (· ∣ a) = a.primeFactors := by
      ext p
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_erase, mem_sqfreeCoprimeFinset_iff,
        Nat.mem_primeFactors]
      rcases mem_sqfreeCoprimeFinset_iff.mp ha with ⟨ha1, haR, _, hcop⟩
      exact ⟨fun ⟨⟨_, hp⟩, hdvd⟩ ↦ ⟨hp, hdvd, by omega⟩, fun ⟨hp, hdvd, _⟩ ↦
        ⟨⟨⟨hp.ne_one, hp.one_le, (Nat.le_of_dvd ha1 hdvd).trans haR, hp.squarefree,
          hcop.coprime_dvd_left hdvd⟩, hp⟩, hdvd⟩⟩
    rw [hflt]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  calc ∑ p ∈ PS, ∑ a ∈ S, (if p ∣ a then (p.totient : ℝ)⁻¹ * w a else 0)
      = ∑ p ∈ PS, (p.totient : ℝ)⁻¹ * ∑ a ∈ S.filter (p ∣ ·), w a :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_filter, Finset.mul_sum]
    _ ≤ ∑ p ∈ PS, (p.totient : ℝ)⁻¹ * ((p.totient : ℝ)⁻¹ * ∑ a ∈ S, w a) :=
        Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
          (sum_sqfreeCoprimeFinset_dvd_le (Finset.mem_filter.mp hp).2 hg_nn hg_anti)
          (by positivity)
    _ = (∑ p ∈ PS, ((p.totient : ℝ)⁻¹) ^ 2) * ∑ a ∈ S, w a := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (2 / ((B₀ : ℝ) - 1)) * ∑ a ∈ S, w a :=
        mul_le_mul_of_nonneg_right hPS_sum (Finset.sum_nonneg fun a _ ↦ hw_nn a)

private lemma finset_sum_union_le {α : Type*} [DecidableEq α] (s₁ s₂ : Finset α) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  have h1 := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have h2 : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg fun x _ ↦ hf x
  linarith

private lemma finset_sum_biUnion_le {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (finset_sum_union_le (t a) (s.biUnion t) hf).trans (add_le_add_right ih _)

private lemma chebyshev_block_tail_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset ι) (S : ι → Finset ℕ) (w : ι → ℕ → ℝ) (W k R : ℕ)
    (hk : 8 ≤ k) (hR : 2 ≤ R) (hI_card : I.card ≤ k)
    (hw_nn : ∀ l a, 0 ≤ w l a)
    (hIS : ∀ l ∈ I, S l = sqfreeCoprimeFinset W R)
    (hIw : ∀ l ∈ I, w l = fun a ↦ (simplexStepWeight k R a) ^ 2 / (a.totient : ℝ))
    (hmu2_pos : 0 < simplexMu2 W k R)
    (hmuLog : simplexMuLog W k R ≤ (1 / (4 * (k : ℝ))) * simplexMu2 W k R) :
    let X : ℕ → ℝ := fun a ↦ Real.log (a : ℝ) / Real.log (R : ℝ)
    (∑ u ∈ (Fintype.piFinset S).filter (fun u ↦ (3 / 4 : ℝ) ≤ ∑ l ∈ I, X (u l)),
        ∏ l : ι, w l (u l)) ≤
      (1 / (40 * Real.log (k : ℝ))) * ∏ l : ι, ∑ a ∈ S l, w l a := by
  intro X
  set S₀ := sqfreeCoprimeFinset W R
  let w₀ : ℕ → ℝ := fun a ↦ (simplexStepWeight k R a) ^ 2 / (a.totient : ℝ)
  let μ₂ := simplexMu2 W k R
  let μL := simplexMuLog W k R
  let mean := μL / μ₂
  set Pbox := ∏ l : ι, ∑ a ∈ S l, w l a
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast hR)
  have hlogk_pos : 0 < Real.log (k : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hμL_nn : 0 ≤ μL := by
    dsimp [μL]; rw [simplexMuLog_def]
    exact Finset.sum_nonneg fun a _ ↦
      div_nonneg (mul_nonneg (div_nonneg (Real.log_natCast_nonneg a) hlogR_pos.le) (sq_nonneg _))
        (Nat.cast_nonneg _)
  have hmean_nn : 0 ≤ mean := div_nonneg hμL_nn hmu2_pos.le
  have hmean_le : mean ≤ 1 / (4 * (k : ℝ)) := by
    dsimp [mean]
    rw [div_le_iff₀ hmu2_pos]
    exact hmuLog
  have hsum_w0_eq : ∑ a ∈ S₀, w₀ a = μ₂ := (simplexMu2_def W k R).symm
  have hsum_Xw0_eq : ∑ a ∈ S₀, X a * w₀ a = μL := by
    dsimp [μL]; rw [simplexMuLog_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp [X, w₀]; ring
  have hcenter_zero : ∀ l ∈ I, ∑ a ∈ S l, (X a - mean) * w l a = 0 := fun l hl ↦ by
    rw [hIS l hl, hIw l hl]
    have hsplit : ∑ a ∈ S₀, (X a - mean) * w₀ a =
        (∑ a ∈ S₀, X a * w₀ a) - mean * ∑ a ∈ S₀, w₀ a := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hsplit, hsum_Xw0_eq, hsum_w0_eq]
    dsimp [mean]
    rw [div_mul_cancel₀ _ hmu2_pos.ne', sub_self]
  have hdiag_le : ∀ l ∈ I,
      (∑ a ∈ S l, (X a - mean) ^ 2 * w l a) * (∏ l' ∈ Finset.univ.erase l, ∑ a ∈ S l', w l' a) ≤
        (1 / (160 * (k : ℝ) * Real.log (k : ℝ))) * Pbox := by
    intro l hl
    have h1d_sq : ∑ a ∈ S₀, (X a - mean) ^ 2 * w₀ a ≤ ∑ a ∈ S₀, (X a) ^ 2 * w₀ a := by
      have hexp : ∑ a ∈ S₀, (X a - mean) ^ 2 * w₀ a =
          (∑ a ∈ S₀, (X a) ^ 2 * w₀ a) - 2 * mean * (∑ a ∈ S₀, X a * w₀ a) +
            mean ^ 2 * (∑ a ∈ S₀, w₀ a) := by
        have hpt : ∀ a, (X a - mean) ^ 2 * w₀ a =
            (X a) ^ 2 * w₀ a - 2 * mean * (X a * w₀ a) + mean ^ 2 * w₀ a := fun a ↦ by ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [hexp, hsum_Xw0_eq, hsum_w0_eq]
      have hsq : mean ^ 2 * μ₂ = mean * μL := by
        dsimp [mean]
        rw [sq, mul_assoc, div_mul_cancel₀ _ hmu2_pos.ne']
      nlinarith [mul_nonneg hmean_nn hμL_nn]
    have h1d_bnd : ∑ a ∈ S₀, (X a) ^ 2 * w₀ a ≤ (1 / (40 * Real.log (k : ℝ))) * μL := by
      dsimp [μL]; rw [simplexMuLog_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      by_cases hfa : simplexStepWeight k R a = 0
      · simp [w₀, hfa]
      · have hXa_nn : 0 ≤ X a := div_nonneg (Real.log_natCast_nonneg a) hlogR_pos.le
        have hXa_le := simplexStepWeight_log_ratio_le hk hR hfa
        have hw0_nn : 0 ≤ w₀ a := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
        rw [show (X a) ^ 2 * w₀ a = X a * (X a * w₀ a) by ring,
          show (1 / (40 * Real.log (k : ℝ))) * ((Real.log (a : ℝ) / Real.log (R : ℝ)) *
              (simplexStepWeight k R a) ^ 2 / (a.totient : ℝ)) =
            (1 / (40 * Real.log (k : ℝ))) * (X a * w₀ a) by dsimp [X, w₀]; ring]
        exact mul_le_mul_of_nonneg_right hXa_le (mul_nonneg hXa_nn hw0_nn)
    have h1d_full : ∑ a ∈ S₀, (X a - mean) ^ 2 * w₀ a ≤
        (1 / (160 * (k : ℝ) * Real.log (k : ℝ))) * μ₂ := by
      calc ∑ a ∈ S₀, (X a - mean) ^ 2 * w₀ a
          ≤ (1 / (40 * Real.log (k : ℝ))) * μL := h1d_bnd.trans' h1d_sq
        _ ≤ (1 / (40 * Real.log (k : ℝ))) * ((1 / (4 * (k : ℝ))) * μ₂) :=
            mul_le_mul_of_nonneg_left hmuLog (by positivity)
        _ = (1 / (160 * (k : ℝ) * Real.log (k : ℝ))) * μ₂ := by ring
    have hrest_nn : 0 ≤ ∏ l' ∈ Finset.univ.erase l, ∑ a ∈ S l', w l' a :=
      Finset.prod_nonneg fun l' _ ↦ Finset.sum_nonneg fun a _ ↦ hw_nn l' a
    have hPbox_eq : μ₂ * (∏ l' ∈ Finset.univ.erase l, ∑ a ∈ S l', w l' a) = Pbox := by
      dsimp [Pbox]
      rw [← Finset.mul_prod_erase Finset.univ (fun l' ↦ ∑ a ∈ S l', w l' a) (Finset.mem_univ l),
        hIS l hl, hIw l hl, hsum_w0_eq]
    calc (∑ a ∈ S l, (X a - mean) ^ 2 * w l a) *
            (∏ l' ∈ Finset.univ.erase l, ∑ a ∈ S l', w l' a)
        = (∑ a ∈ S₀, (X a - mean) ^ 2 * w₀ a) *
            (∏ l' ∈ Finset.univ.erase l, ∑ a ∈ S l', w l' a) := by rw [hIS l hl, hIw l hl]
      _ ≤ ((1 / (160 * (k : ℝ) * Real.log (k : ℝ))) * μ₂) *
            (∏ l' ∈ Finset.univ.erase l, ∑ a ∈ S l', w l' a) :=
          mul_le_mul_of_nonneg_right h1d_full hrest_nn
      _ = (1 / (160 * (k : ℝ) * Real.log (k : ℝ))) * Pbox := by rw [mul_assoc, hPbox_eq]
  have hvar_eq :
      (∑ u ∈ Fintype.piFinset S, (∑ l ∈ I, (X (u l) - mean)) ^ 2 * ∏ l : ι, w l (u l)) =
        ∑ l ∈ I, (∑ a ∈ S l, (X a - mean) ^ 2 * w l a) *
          (∏ l' ∈ Finset.univ.erase l, ∑ a ∈ S l', w l' a) := by
    have hexp : ∀ u : ι → ℕ,
        (∑ l ∈ I, (X (u l) - mean)) ^ 2 * ∏ l : ι, w l (u l) =
          ∑ l₁ ∈ I, ∑ l₂ ∈ I, (X (u l₁) - mean) * (X (u l₂) - mean) * ∏ l : ι, w l (u l) :=
      fun u ↦ by rw [sq, Finset.sum_mul_sum, Finset.sum_mul]; simp_rw [Finset.sum_mul]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l₁ hl₁ ↦ ?_
    rw [Finset.sum_comm]
    have hinner : ∀ l₂ ∈ I,
        (∑ u ∈ Fintype.piFinset S,
          (X (u l₁) - mean) * (X (u l₂) - mean) * ∏ l : ι, w l (u l)) =
        if l₂ = l₁ then
          (∑ a ∈ S l₁, (X a - mean) ^ 2 * w l₁ a) *
            (∏ l' ∈ Finset.univ.erase l₁, ∑ a ∈ S l', w l' a)
        else 0 := fun l₂ hl₂ ↦ by
      by_cases heq : l₂ = l₁
      · subst heq
        rw [ite_eq_left rfl, ← sum_piFinset_coord_eq S w (fun a ↦ (X a - mean) ^ 2) l₂]
        exact Finset.sum_congr rfl fun u _ ↦ by ring
      · rw [ite_eq_right heq,
          sum_piFinset_two_coord_eq S w (fun a ↦ X a - mean) (fun a ↦ X a - mean)
            (Ne.symm heq),
          hcenter_zero l₁ hl₁, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', ite_eq_left hl₁]
  have hvar_le :
      (∑ u ∈ Fintype.piFinset S, (∑ l ∈ I, (X (u l) - mean)) ^ 2 * ∏ l : ι, w l (u l)) ≤
        (1 / (160 * Real.log (k : ℝ))) * Pbox := by
    rw [hvar_eq]
    have hPbox_nn : 0 ≤ Pbox :=
      Finset.prod_nonneg fun l _ ↦ Finset.sum_nonneg fun a _ ↦ hw_nn l a
    calc ∑ l ∈ I, (∑ a ∈ S l, (X a - mean) ^ 2 * w l a) *
            (∏ l' ∈ Finset.univ.erase l, ∑ a ∈ S l', w l' a)
        ≤ ∑ _l ∈ I, (1 / (160 * (k : ℝ) * Real.log (k : ℝ))) * Pbox :=
          Finset.sum_le_sum hdiag_le
      _ = (I.card : ℝ) * ((1 / (160 * (k : ℝ) * Real.log (k : ℝ))) * Pbox) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * ((1 / (160 * (k : ℝ) * Real.log (k : ℝ))) * Pbox) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hI_card) (by positivity)
      _ = (1 / (160 * Real.log (k : ℝ))) * Pbox := by
          have hk0 : (k : ℝ) ≠ 0 := by positivity
          field_simp [hk0]
  have hmarkov :
      (1 / 4 : ℝ) * ∑ u ∈ (Fintype.piFinset S).filter (fun u ↦ (3 / 4 : ℝ) ≤ ∑ l ∈ I, X (u l)),
          ∏ l : ι, w l (u l) ≤
        (1 / (160 * Real.log (k : ℝ))) * Pbox := by
    calc (1 / 4 : ℝ) * ∑ u ∈ (Fintype.piFinset S).filter
            (fun u ↦ (3 / 4 : ℝ) ≤ ∑ l ∈ I, X (u l)), ∏ l : ι, w l (u l)
        = ∑ u ∈ (Fintype.piFinset S).filter (fun u ↦ (3 / 4 : ℝ) ≤ ∑ l ∈ I, X (u l)),
            (1 / 4 : ℝ) * ∏ l : ι, w l (u l) := Finset.mul_sum _ _ _
      _ ≤ ∑ u ∈ (Fintype.piFinset S).filter (fun u ↦ (3 / 4 : ℝ) ≤ ∑ l ∈ I, X (u l)),
            (∑ l ∈ I, (X (u l) - mean)) ^ 2 * ∏ l : ι, w l (u l) := by
          refine Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_right ?_
            (Finset.prod_nonneg fun l _ ↦ hw_nn l (u l))
          have hsum_ge : (3 / 4 : ℝ) ≤ ∑ l ∈ I, X (u l) := (Finset.mem_filter.mp hu).2
          have hmean_sum : ∑ _l ∈ I, mean ≤ 1 / 4 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            calc (I.card : ℝ) * mean ≤ (k : ℝ) * (1 / (4 * (k : ℝ))) :=
                  mul_le_mul (by exact_mod_cast hI_card) hmean_le hmean_nn (by positivity)
              _ = 1 / 4 := by
                  have hk0 : (k : ℝ) ≠ 0 := by positivity
                  field_simp [hk0]
          have hsub : (1 / 2 : ℝ) ≤ ∑ l ∈ I, (X (u l) - mean) := by
            rw [Finset.sum_sub_distrib]; linarith
          calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
            _ ≤ (∑ l ∈ I, (X (u l) - mean)) ^ 2 := pow_le_pow_left₀ (by norm_num) hsub 2
      _ ≤ ∑ u ∈ Fintype.piFinset S, (∑ l ∈ I, (X (u l) - mean)) ^ 2 * ∏ l : ι, w l (u l) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ ↦
            mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun l _ ↦ hw_nn l (u l))
      _ ≤ (1 / (160 * Real.log (k : ℝ))) * Pbox := hvar_le
  calc ∑ u ∈ (Fintype.piFinset S).filter (fun u ↦ (3 / 4 : ℝ) ≤ ∑ l ∈ I, X (u l)),
          ∏ l : ι, w l (u l)
      = 4 * ((1 / 4 : ℝ) * ∑ u ∈ (Fintype.piFinset S).filter
          (fun u ↦ (3 / 4 : ℝ) ≤ ∑ l ∈ I, X (u l)), ∏ l : ι, w l (u l)) := by ring
    _ ≤ 4 * ((1 / (160 * Real.log (k : ℝ))) * Pbox) :=
        mul_le_mul_of_nonneg_left hmarkov (by norm_num)
    _ = (1 / (40 * Real.log (k : ℝ))) * Pbox := by ring

private lemma sum_inv_pow_two_fin_le_two (M : ℕ) :
    ∑ b : Fin M, (1 : ℝ) / ((2 ^ b.1 : ℕ) : ℝ) ≤ 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Fin.sum_univ_succ]
    have h0 : (1 : ℝ) / ((2 ^ (0 : Fin (M + 1)).1 : ℕ) : ℝ) = 1 := by simp
    have htail : ∑ i : Fin M, (1 : ℝ) / ((2 ^ i.succ.1 : ℕ) : ℝ) =
        (1 / 2 : ℝ) * ∑ i : Fin M, (1 : ℝ) / ((2 ^ i.1 : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.val_succ, pow_succ]; push_cast; ring
    rw [h0, htail]
    linarith

private lemma nat_coprime_prod_right {ι : Type*} {a : ℕ} {s : Finset ι} {u : ι → ℕ}
    (h : ∀ i ∈ s, a.Coprime (u i)) : a.Coprime (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    rw [Finset.prod_insert hb]
    exact (h b (Finset.mem_insert_self b s)).mul_right
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma squarefree_prod_of_pairwise_coprime {ι : Type*} (s : Finset ι) (u : ι → ℕ)
    (hsq : ∀ i ∈ s, Squarefree (u i))
    (hcop : (s : Set ι).Pairwise (fun i j ↦ (u i).Coprime (u j))) :
    Squarefree (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.squarefree_mul_iff]
    exact ⟨nat_coprime_prod_right fun i hi ↦
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun heq ↦ ha (heq ▸ hi)),
      hsq a (Finset.mem_insert_self a s),
      ih (fun i hi ↦ hsq i (Finset.mem_insert_of_mem hi))
        (hcop.mono fun _ hx ↦ Finset.mem_insert_of_mem hx)⟩

private lemma prod_lt_of_sum_log_div_lt_one {ι : Type*} (s : Finset ι) {R : ℕ}
    (hR : 2 ≤ R) {u : ι → ℕ} (hu : ∀ i ∈ s, 1 ≤ u i)
    (hsum : ∑ i ∈ s, Real.log (u i : ℝ) / Real.log (R : ℝ) < 1) :
    (∏ i ∈ s, u i) < R := by
  have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast hR)
  have hprod_pos : 0 < ∏ i ∈ s, u i := Finset.prod_pos hu
  have hlog_prod : Real.log ((∏ i ∈ s, u i : ℕ) : ℝ) = ∑ i ∈ s, Real.log (u i : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod fun i hi ↦ Nat.cast_ne_zero.mpr (by have := hu i hi; omega)]
  have hlog_lt : Real.log ((∏ i ∈ s, u i : ℕ) : ℝ) < Real.log (R : ℝ) := by
    rw [hlog_prod, ← div_lt_one hlogR, Finset.sum_div]
    exact hsum
  have hltR : ((∏ i ∈ s, u i : ℕ) : ℝ) < (R : ℝ) := by
    by_contra hge
    exact not_le_of_gt hlog_lt (Real.log_le_log (by positivity) (not_lt.mp hge))
  exact_mod_cast hltR

/-- Good-tuple box concentration theorem: pairwise coprime tuples satisfying the block-sum
logarithmic ratio bound `< 3 / 4` and prime reciprocal-totient bound `≤ cutoff` capture at least
half of the total box $L^2$-mass. -/
theorem exists_blockSimplexGood_subset {M B₀ W R_base : ℕ} (hM : 1 ≤ M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (emb : ι → Fin (blockDim M + 1)) (hemb : Function.Injective emb)
    (hB₀ : max (100 * (blockDim M + 1) ^ 2) (1600 * (blockDim M + 1)) ≤ B₀)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    (hR_base : 2 ≤ R_base)
    (hmom : ∀ b : Fin M,
      0 < simplexMu2 W (blockSize b.1) (blockCutoff M R_base b) ∧
      simplexMuLog W (blockSize b.1) (blockCutoff M R_base b) ≤
        (1 / (4 * (blockSize b.1 : ℝ))) * simplexMu2 W (blockSize b.1) (blockCutoff M R_base b))
    {cutoff : ℝ} (hcut : (1 / 32 : ℝ) ≤ cutoff) :
    let bcoord : Fin (blockDim M + 1) → Fin M := fun l ↦ ((blockCoordEquiv hM).symm l).1
    let R_b := blockCutoff M R_base
    let S : ι → Finset ℕ := fun l ↦ sqfreeCoprimeFinset W (R_b (bcoord (emb l)))
    let w : ι → ℕ → ℝ := fun l a ↦
      (simplexStepWeight (blockSize (bcoord (emb l)).1) (R_b (bcoord (emb l))) a) ^ 2 /
        (a.totient : ℝ)
    ∃ Good : Finset (ι → ℕ), Good ⊆ Fintype.piFinset S ∧
      (∀ u ∈ Good, Pairwise (fun l₁ l₂ : ι ↦ (u l₁).Coprime (u l₂)) ∧
        (∀ b : Fin M, (∑ l ∈ Finset.univ.filter (fun l ↦ bcoord (emb l) = b),
          Real.log (u l : ℝ) / Real.log (R_b b : ℝ)) < 3 / 4) ∧
        (∑ l : ι, primeInvTotientSum (u l)) ≤ cutoff) ∧
      (1 / 2 : ℝ) * (∏ l : ι, ∑ a ∈ S l, w l a) ≤
        ∑ u ∈ Good, ∏ l : ι, w l (u l) := by
  classical
  intro bcoord R_b S w
  let K := blockDim M + 1
  set R_all := blockCutoffProd M R_base
  set Ω := Fintype.piFinset S
  set Pbox := ∏ l : ι, ∑ a ∈ S l, w l a
  have hK8 : 8 ≤ K := by
    dsimp [K]; rw [blockDim_add_one hM]; exact eight_le_factorialBlockStart_blockSize hM
  have hB₀_sq : 100 * K ^ 2 ≤ B₀ := (le_max_left _ _).trans hB₀
  have hB₀_lin : 1600 * K ≤ B₀ := (le_max_right _ _).trans hB₀
  have hKsq : 64 ≤ K ^ 2 := by
    calc 64 = 8 ^ 2 := by norm_num
      _ ≤ K ^ 2 := Nat.pow_le_pow_left hK8 2
  have hB₀_ge : 6400 ≤ B₀ := (by omega : 6400 ≤ 100 * K ^ 2).trans hB₀_sq
  have hcard_le : Fintype.card ι ≤ K :=
    (Fintype.card_le_of_injective emb hemb).trans_eq (Fintype.card_fin K)
  have hw_nn : ∀ l a, 0 ≤ w l a := fun l a ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hW_nn : ∀ u : ι → ℕ, 0 ≤ ∏ l : ι, w l (u l) :=
    fun u ↦ Finset.prod_nonneg fun l _ ↦ hw_nn l (u l)
  have hPbox_nn : 0 ≤ Pbox :=
    Finset.prod_nonneg fun l _ ↦ Finset.sum_nonneg fun a _ ↦ hw_nn l a
  have htotal : (∑ u ∈ Ω, ∏ l : ι, w l (u l)) = Pbox := sum_piFinset_prod_dep S w
  have hR_b2 : ∀ b : Fin M, 2 ≤ R_b b := fun b ↦ hR_base.trans (le_blockCutoff M R_base b)
  have hR_b_le : ∀ b : Fin M, R_b b ≤ R_all :=
    fun b ↦ blockCutoff_le_blockCutoffProd (by omega) b
  set PS_all := ((sqfreeCoprimeFinset W R_all).erase 1).filter Nat.Prime
  have hPS_sum : ∑ p ∈ PS_all, ((p.totient : ℝ)⁻¹) ^ 2 ≤ 2 / ((B₀ : ℝ) - 1) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ by positivity).trans
      (sum_sqfreeCoprimeFinset_erase_one_inv_totient_sq_le (by omega) hW_primes)
  have hp_dvd_le : ∀ p : ℕ, p.Prime → ∀ l : ι,
      (∑ a ∈ (S l).filter (p ∣ ·), w l a) ≤ (p.totient : ℝ)⁻¹ * ∑ a ∈ S l, w l a := by
    intro p hp l
    exact sum_sqfreeCoprimeFinset_dvd_le hp (fun _ ↦ sq_nonneg _) fun u₁ u₂ hu₁ hu ↦
      pow_le_pow_left₀ (simplexStepWeight_nonneg _ _ u₂)
        (simplexStepWeight_antitone hu₁ hu (hR_b2 (bcoord (emb l)))) 2
  have hB₀_tail : (K : ℝ) ^ 2 * (2 / ((B₀ : ℝ) - 1)) ≤ 1 / 20 := by
    have hKR : (8 : ℝ) ≤ K := by exact_mod_cast hK8
    have hKsqR : (64 : ℝ) ≤ (K : ℝ) ^ 2 := by exact_mod_cast hKsq
    have hB₀R : 100 * (K : ℝ) ^ 2 ≤ (B₀ : ℝ) := by exact_mod_cast hB₀_sq
    have hden : 0 < (B₀ : ℝ) - 1 := by linarith
    rw [show (K : ℝ) ^ 2 * (2 / ((B₀ : ℝ) - 1)) = (2 * (K : ℝ) ^ 2) / ((B₀ : ℝ) - 1) by ring,
      div_le_div_iff₀ hden (by norm_num)]
    linarith
  let Good : Finset (ι → ℕ) := Ω.filter (fun u ↦
    Pairwise (fun l₁ l₂ : ι ↦ (u l₁).Coprime (u l₂)) ∧
    (∀ b : Fin M, (∑ l ∈ Finset.univ.filter (fun l ↦ bcoord (emb l) = b),
      Real.log (u l : ℝ) / Real.log (R_b b : ℝ)) < 3 / 4) ∧
    (∑ l : ι, primeInvTotientSum (u l)) ≤ cutoff)
  let B₁ := Ω.filter (fun u : ι → ℕ ↦ ¬ Pairwise (fun l₁ l₂ : ι ↦ (u l₁).Coprime (u l₂)))
  have hB₁ : (∑ u ∈ B₁, ∏ l : ι, w l (u l)) ≤ (1 / 20 : ℝ) * Pbox := by
    let pairs := (Finset.univ ×ˢ (Finset.univ : Finset ι)).filter (fun q ↦ q.1 ≠ q.2)
    have hsub : B₁ ⊆ pairs.biUnion (fun q ↦
        PS_all.biUnion (fun p ↦ Ω.filter (fun u ↦ p ∣ u q.1 ∧ p ∣ u q.2))) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huΩ, hnpair⟩
      unfold Pairwise at hnpair; push Not at hnpair
      rcases hnpair with ⟨l₁, l₂, hne, hncop⟩
      obtain ⟨p, hp, hdvd_gcd⟩ := Nat.exists_prime_and_dvd
        (by rwa [ne_eq, ← Nat.coprime_iff_gcd_eq_one])
      have hd1 : p ∣ u l₁ := hdvd_gcd.trans (Nat.gcd_dvd_left _ _)
      have hd2 : p ∣ u l₂ := hdvd_gcd.trans (Nat.gcd_dvd_right _ _)
      rcases mem_sqfreeCoprimeFinset_iff.mp ((Fintype.mem_piFinset.mp huΩ) l₁) with
        ⟨hu1, huR, _, hcop⟩
      have hpS : p ∈ PS_all := Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hp.ne_one, mem_sqfreeCoprimeFinset_iff.mpr
          ⟨hp.one_le, (Nat.le_of_dvd hu1 hd1).trans (huR.trans (hR_b_le _)), hp.squarefree,
            hcop.coprime_dvd_left hd1⟩⟩, hp⟩
      exact Finset.mem_biUnion.mpr ⟨(l₁, l₂),
        Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne⟩,
        Finset.mem_biUnion.mpr ⟨p, hpS, Finset.mem_filter.mpr ⟨huΩ, hd1, hd2⟩⟩⟩
    calc ∑ u ∈ B₁, ∏ l : ι, w l (u l)
        ≤ ∑ u ∈ pairs.biUnion (fun q ↦
            PS_all.biUnion (fun p ↦ Ω.filter (fun u ↦ p ∣ u q.1 ∧ p ∣ u q.2))),
              ∏ l : ι, w l (u l) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ hW_nn u
      _ ≤ ∑ q ∈ pairs, ∑ p ∈ PS_all,
            ∑ u ∈ Ω.filter (fun u ↦ p ∣ u q.1 ∧ p ∣ u q.2), ∏ l : ι, w l (u l) :=
          (finset_sum_biUnion_le pairs _ hW_nn).trans
            (Finset.sum_le_sum fun _ _ ↦ finset_sum_biUnion_le PS_all _ hW_nn)
      _ ≤ ∑ _q ∈ pairs, ∑ p ∈ PS_all, ((p.totient : ℝ)⁻¹) ^ 2 * Pbox :=
          Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun p hp ↦
            sum_piFinset_two_coord_filter_le S w (p ∣ ·) (fun l a _ ↦ hw_nn l a) (by positivity)
              (hp_dvd_le p (Finset.mem_filter.mp hp).2) (Finset.mem_filter.mp hq).2
      _ = (pairs.card : ℝ) * (∑ p ∈ PS_all, ((p.totient : ℝ)⁻¹) ^ 2) * Pbox := by
          rw [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ (K : ℝ) ^ 2 * (2 / ((B₀ : ℝ) - 1)) * Pbox := by
          have hc : pairs.card ≤ Fintype.card ι * Fintype.card ι :=
            (Finset.card_filter_le _ _).trans_eq (by simp)
          have hcard_K : (pairs.card : ℝ) ≤ (K : ℝ) ^ 2 :=
            ((by exact_mod_cast hc : (pairs.card : ℝ) ≤
                ((Fintype.card ι * Fintype.card ι : ℕ) : ℝ)).trans_eq
              (by push_cast; ring)).trans
              (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hcard_le) 2)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hcard_K hPS_sum (by positivity) (by positivity)) hPbox_nn
      _ ≤ (1 / 20 : ℝ) * Pbox := mul_le_mul_of_nonneg_right hB₀_tail hPbox_nn
  let B₂_b : Fin M → Finset (ι → ℕ) := fun b ↦
    Ω.filter (fun u ↦ (3 / 4 : ℝ) ≤ ∑ l ∈ Finset.univ.filter (fun l ↦ bcoord (emb l) = b),
      Real.log (u l : ℝ) / Real.log (R_b b : ℝ))
  let B₂ := (Finset.univ : Finset (Fin M)).biUnion B₂_b
  have hB₂_b : ∀ b : Fin M,
      (∑ u ∈ B₂_b b, ∏ l : ι, w l (u l)) ≤ (1 / (160 * ((2 ^ b.1 : ℕ) : ℝ))) * Pbox := by
    intro b
    set I_b := Finset.univ.filter (fun l : ι ↦ bcoord (emb l) = b)
    have hI_card : I_b.card ≤ blockSize b.1 := by
      have himg_sub : I_b.image emb ⊆
          (Finset.univ : Finset (Fin (blockSize b.1))).image (blockCoordIndex M b) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
        have hb : ((blockCoordEquiv hM).symm (emb l)).1 = b := (Finset.mem_filter.mp hl).2
        rcases hpair : (blockCoordEquiv hM).symm (emb l) with ⟨b', i'⟩
        have hbb' : b' = b := by rw [← hb, hpair]
        subst hbb'
        refine Finset.mem_image.mpr ⟨i', Finset.mem_univ _, ?_⟩
        have h1 := congrArg (blockCoordEquiv hM) hpair
        simpa only [blockCoordEquiv_apply, Equiv.apply_symm_apply] using h1.symm
      calc I_b.card = (I_b.image emb).card := (Finset.card_image_of_injective I_b hemb).symm
        _ ≤ ((Finset.univ : Finset (Fin (blockSize b.1))).image (blockCoordIndex M b)).card :=
            Finset.card_le_card himg_sub
        _ ≤ (Finset.univ : Finset (Fin (blockSize b.1))).card := Finset.card_image_le
        _ = blockSize b.1 := Finset.card_fin _
    have hcheb := chebyshev_block_tail_le I_b S w W (blockSize b.1) (R_b b)
      (eight_le_blockSize b.1) (hR_b2 b) hI_card hw_nn
      (fun l hl ↦ by dsimp [S]; rw [(Finset.mem_filter.mp hl).2])
      (fun l hl ↦ by dsimp [w]; rw [(Finset.mem_filter.mp hl).2])
      (hmom b).1 (hmom b).2
    have hlogk_ge : (4 : ℝ) * ((2 ^ b.1 : ℕ) : ℝ) ≤ Real.log (blockSize b.1 : ℝ) := by
      have h1 := pow_two_le_log_blockSize b.1
      have hpow : 2 ^ (b.1 + 2) = 4 * 2 ^ b.1 := by rw [pow_add]; ring
      rw [hpow, Nat.cast_mul, Nat.cast_ofNat] at h1
      exact h1
    have hlogk_pos : 0 < Real.log (blockSize b.1 : ℝ) := by
      have h4pos : (0 : ℝ) < 4 * ((2 ^ b.1 : ℕ) : ℝ) := by positivity
      linarith
    have hinv_le : 1 / (40 * Real.log (blockSize b.1 : ℝ)) ≤
        1 / (160 * ((2 ^ b.1 : ℕ) : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact hcheb.trans (mul_le_mul_of_nonneg_right hinv_le hPbox_nn)
  have hB₂ : (∑ u ∈ B₂, ∏ l : ι, w l (u l)) ≤ (1 / 80 : ℝ) * Pbox := by
    calc ∑ u ∈ B₂, ∏ l : ι, w l (u l)
        ≤ ∑ b : Fin M, ∑ u ∈ B₂_b b, ∏ l : ι, w l (u l) :=
          finset_sum_biUnion_le Finset.univ B₂_b hW_nn
      _ ≤ ∑ b : Fin M, (1 / (160 * ((2 ^ b.1 : ℕ) : ℝ))) * Pbox :=
          Finset.sum_le_sum fun b _ ↦ hB₂_b b
      _ = ((1 / 160 : ℝ) * ∑ b : Fin M, (1 : ℝ) / ((2 ^ b.1 : ℕ) : ℝ)) * Pbox := by
          rw [← Finset.sum_mul, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun b _ ↦ by ring
      _ ≤ ((1 / 160 : ℝ) * 2) * Pbox :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (sum_inv_pow_two_fin_le_two M) (by norm_num)) hPbox_nn
      _ = (1 / 80 : ℝ) * Pbox := by ring
  let B₃ := Ω.filter (fun u : ι → ℕ ↦ cutoff < ∑ l : ι, primeInvTotientSum (u l))
  have hB₃ : (∑ u ∈ B₃, ∏ l : ι, w l (u l)) ≤ (1 / 20 : ℝ) * Pbox := by
    have h1d_pit : ∀ l : ι,
        (∑ a ∈ S l, primeInvTotientSum a * w l a) ≤
          (2 / ((B₀ : ℝ) - 1)) * ∑ a ∈ S l, w l a := fun l ↦
      sum_sqfreeCoprimeFinset_primeInvTotientSum_mul_le (by omega) hW_primes
        (fun _ ↦ sq_nonneg _) fun u₁ u₂ hu₁ hu ↦
        pow_le_pow_left₀ (simplexStepWeight_nonneg _ _ u₂)
          (simplexStepWeight_antitone hu₁ hu (hR_b2 (bcoord (emb l)))) 2
    have hcut_pos : 0 < cutoff := by linarith
    have hB₀_pit : (1 / cutoff) * ((K : ℝ) * (2 / ((B₀ : ℝ) - 1))) ≤ 1 / 20 := by
      have hcut_inv : 1 / cutoff ≤ 32 := by rw [div_le_iff₀ hcut_pos]; linarith
      have hKR : (8 : ℝ) ≤ K := by exact_mod_cast hK8
      have hB₀R : 1600 * (K : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast hB₀_lin
      have hden : 0 < (B₀ : ℝ) - 1 := by linarith
      have h2 : (64 * (K : ℝ)) / ((B₀ : ℝ) - 1) ≤ 1 / 20 := by
        rw [div_le_div_iff₀ hden (by norm_num)]; linarith
      have hfac : (1 / cutoff) * ((K : ℝ) * (2 / ((B₀ : ℝ) - 1))) ≤
          (64 * (K : ℝ)) / ((B₀ : ℝ) - 1) := by
        rw [show (1 / cutoff) * ((K : ℝ) * (2 / ((B₀ : ℝ) - 1))) =
            (1 / cutoff) * ((2 * (K : ℝ)) / ((B₀ : ℝ) - 1)) by ring,
          show (64 * (K : ℝ)) / ((B₀ : ℝ) - 1) =
            32 * ((2 * (K : ℝ)) / ((B₀ : ℝ) - 1)) by ring]
        exact mul_le_mul_of_nonneg_right hcut_inv (by positivity)
      exact hfac.trans h2
    have hmarkov : cutoff * ∑ u ∈ B₃, ∏ l : ι, w l (u l) ≤
        ((K : ℝ) * (2 / ((B₀ : ℝ) - 1))) * Pbox := by
      calc cutoff * ∑ u ∈ B₃, ∏ l : ι, w l (u l)
          = ∑ u ∈ B₃, cutoff * ∏ l : ι, w l (u l) := Finset.mul_sum _ _ _
        _ ≤ ∑ u ∈ B₃, (∑ j : ι, primeInvTotientSum (u j)) * ∏ l : ι, w l (u l) :=
            Finset.sum_le_sum fun u hu ↦
              mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hu).2.le (hW_nn u)
        _ ≤ ∑ u ∈ Ω, (∑ j : ι, primeInvTotientSum (u j)) * ∏ l : ι, w l (u l) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ ↦
              mul_nonneg (Finset.sum_nonneg fun _ _ ↦ primeInvTotientSum_nonneg _) (hW_nn u)
        _ = ∑ j : ι, ∑ u ∈ Ω, primeInvTotientSum (u j) * ∏ l : ι, w l (u l) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        _ ≤ ∑ _j : ι, (2 / ((B₀ : ℝ) - 1)) * Pbox := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [sum_piFinset_coord_eq S w primeInvTotientSum j]
            have hrest_nn : 0 ≤ ∏ l ∈ Finset.univ.erase j, ∑ a ∈ S l, w l a :=
              Finset.prod_nonneg fun l _ ↦ Finset.sum_nonneg fun a ha ↦ hw_nn l a
            have hPbox_eq : (∑ a ∈ S j, w j a) *
                (∏ l ∈ Finset.univ.erase j, ∑ a ∈ S l, w l a) = Pbox :=
              Finset.mul_prod_erase Finset.univ (fun l ↦ ∑ a ∈ S l, w l a) (Finset.mem_univ j)
            calc (∑ a ∈ S j, primeInvTotientSum a * w j a) *
                    (∏ l ∈ Finset.univ.erase j, ∑ a ∈ S l, w l a)
                ≤ ((2 / ((B₀ : ℝ) - 1)) * ∑ a ∈ S j, w j a) *
                    (∏ l ∈ Finset.univ.erase j, ∑ a ∈ S l, w l a) :=
                  mul_le_mul_of_nonneg_right (h1d_pit j) hrest_nn
              _ = (2 / ((B₀ : ℝ) - 1)) * Pbox := by rw [mul_assoc, hPbox_eq]
        _ = (Fintype.card ι : ℝ) * (2 / ((B₀ : ℝ) - 1)) * Pbox := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
        _ ≤ (K : ℝ) * (2 / ((B₀ : ℝ) - 1)) * Pbox := by
            have hB₀R : (6400 : ℝ) ≤ B₀ := by exact_mod_cast hB₀_ge
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le)
                (div_nonneg (by norm_num) (by linarith))) hPbox_nn
    have hmul_inv := mul_le_mul_of_nonneg_left hmarkov (div_nonneg zero_le_one hcut_pos.le)
    have hL : (1 / cutoff) * (cutoff * ∑ u ∈ B₃, ∏ l : ι, w l (u l)) =
        ∑ u ∈ B₃, ∏ l : ι, w l (u l) := by field_simp [hcut_pos.ne']
    rw [hL] at hmul_inv
    exact hmul_inv.trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hB₀_pit hPbox_nn)
  have hcover : Ω ⊆ Good ∪ (B₁ ∪ B₂ ∪ B₃) := by
    intro u huΩ
    by_cases h1 : Pairwise (fun l₁ l₂ : ι ↦ (u l₁).Coprime (u l₂))
    · by_cases h2 : ∀ b : Fin M,
          (∑ l ∈ Finset.univ.filter (fun l ↦ bcoord (emb l) = b),
            Real.log (u l : ℝ) / Real.log (R_b b : ℝ)) < 3 / 4
      · by_cases h3 : (∑ l : ι, primeInvTotientSum (u l)) ≤ cutoff
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huΩ, h1, h2, h3⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨huΩ, lt_of_not_ge h3⟩))
      · push Not at h2
        rcases h2 with ⟨b, hb⟩
        exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, Finset.mem_filter.mpr ⟨huΩ, hb⟩⟩)))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨huΩ, h1⟩)))
  have hcov_sum : Pbox ≤ (∑ u ∈ Good, ∏ l : ι, w l (u l)) +
      ((∑ u ∈ B₁, ∏ l : ι, w l (u l)) +
       (∑ u ∈ B₂, ∏ l : ι, w l (u l)) +
       (∑ u ∈ B₃, ∏ l : ι, w l (u l))) := by
    have hu1 := finset_sum_union_le Good (B₁ ∪ B₂ ∪ B₃) hW_nn
    have hu2 := finset_sum_union_le (B₁ ∪ B₂) B₃ hW_nn
    have hu3 := finset_sum_union_le B₁ B₂ hW_nn
    linarith [Finset.sum_le_sum_of_subset_of_nonneg hcover fun u _ _ ↦ hW_nn u]
  exact ⟨Good, Finset.filter_subset _ _, fun u hu ↦ (Finset.mem_filter.mp hu).2, by linarith⟩


/-! ### 3. Support property for two-point completion and main concentration theorem -/

/-- Six-part `PairUpperSieve` support property for `Nat.blockSimplexWeight` with
$R_p = R_{\mathrm{all}} = \prod_{b < M} R_b(b)$. -/
theorem blockSimplexWeight_pair_support {M W : ℕ} {R_b : Fin M → ℕ}
    {ι₁ ι₂ : Fin (blockDim M + 1)} {r : Fin (blockDim M + 1) → ℕ}
    (hne : blockSimplexWeight M W R_b r ≠ 0) :
    let R_all := ∏ b : Fin M, R_b b
    (∏ l, r l) < R_all ∧ Squarefree (∏ l, r l) ∧ (∏ l, r l).Coprime W ∧
      r ι₁ ≤ R_all ∧ r ι₂ ≤ R_all ∧
      primeInvTotientSum (∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, r l) ≤ 1 / 4 := by
  obtain ⟨_, hprod_lt, hsq, hcop, hpit, _⟩ := blockSimplexWeight_support hne
  have hpos : 0 < ∏ l, r l := Nat.pos_of_ne_zero hsq.ne_zero
  have hr₁ : r ι₁ ≤ ∏ l, r l :=
    Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem r (Finset.mem_univ ι₁))
  have hr₂ : r ι₂ ≤ ∏ l, r l :=
    Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem r (Finset.mem_univ ι₂))
  have hdvd : (∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, r l) ∣ ∏ l, r l :=
    Finset.prod_dvd_prod_of_subset _ Finset.univ r (Finset.subset_univ _)
  exact ⟨hprod_lt, hsq, hcop, hr₁.trans hprod_lt.le, hr₂.trans hprod_lt.le,
    (primeInvTotientSum_dvd_le hpos.ne' hdvd).trans (by linarith)⟩


private lemma prod_block_coord_eq {M : ℕ} (hM : 1 ≤ M) (g : Fin (blockDim M + 1) → ℝ) :
    (∏ l : Fin (blockDim M + 1), g l) =
      ∏ b : Fin M, ∏ i : Fin (blockSize b.1), g (blockCoordIndex M b i) := by
  rw [← Fintype.prod_equiv (blockCoordEquiv hM)
    (fun p : Σ b : Fin M, Fin (blockSize b.1) ↦ g (blockCoordIndex M p.1 p.2))
    g (fun p ↦ by simp only [blockCoordEquiv_apply]), Fintype.prod_sigma]


/-- Exact product evaluation of `Nat.blockSimplexWeight` on good box tuples. -/
theorem blockSimplexWeight_eq_prod_step_of_good {M W R_base : ℕ} (hM : 1 ≤ M)
    (hR_base : 2 ≤ R_base) {u : Fin (blockDim M + 1) → ℕ}
    (hu_mem : ∀ l,
      u l ∈ sqfreeCoprimeFinset W (blockCutoff M R_base ((blockCoordEquiv hM).symm l).1))
    (hpair : Pairwise (fun l₁ l₂ ↦ (u l₁).Coprime (u l₂)))
    (hlog_lt : ∀ b : Fin M,
      (∑ l ∈ Finset.univ.filter (fun l ↦ ((blockCoordEquiv hM).symm l).1 = b),
        Real.log (u l : ℝ) / Real.log (blockCutoff M R_base b : ℝ)) < 1)
    (hpit : (∑ l : Fin (blockDim M + 1), primeInvTotientSum (u l)) ≤ 1 / 16) :
    blockSimplexWeight M W (blockCutoff M R_base) u =
      ∏ l : Fin (blockDim M + 1),
        simplexStepWeight (blockSize ((blockCoordEquiv hM).symm l).1)
          (blockCutoff M R_base ((blockCoordEquiv hM).symm l).1) (u l) := by
  have hsq_l : ∀ l, Squarefree (u l) := fun l ↦ (mem_sqfreeCoprimeFinset_iff.mp (hu_mem l)).2.2.1
  have hcopW_l : ∀ l, (u l).Coprime W :=
    fun l ↦ (mem_sqfreeCoprimeFinset_iff.mp (hu_mem l)).2.2.2
  have hpos_l : ∀ l, 1 ≤ u l := fun l ↦ (mem_sqfreeCoprimeFinset_iff.mp (hu_mem l)).1
  have hsq_all : Squarefree (∏ l, u l) :=
    squarefree_prod_of_pairwise_coprime Finset.univ u (fun l _ ↦ hsq_l l) (hpair.set_pairwise _)
  have hpit_all : primeInvTotientSum (∏ l, u l) ≤ 1 / 16 :=
    (primeInvTotientSum_prod_le_sum Finset.univ u).trans hpit
  rw [blockSimplexWeight_def, ite_eq_left ⟨hM, hsq_all, hpit_all⟩]
  have hblock : ∀ b : Fin M,
      maynardSimplexTuple (blockSize b.1) W (blockCutoff M R_base b)
        (fun i ↦ u (blockCoordIndex M b i)) =
        ∏ i : Fin (blockSize b.1),
          simplexStepWeight (blockSize b.1) (blockCutoff M R_base b)
            (u (blockCoordIndex M b i)) := by
    intro b
    let u_b : Fin (blockSize b.1) → ℕ := fun i ↦ u (blockCoordIndex M b i)
    have hinj_b : Function.Injective (blockCoordIndex M b) := fun i₁ i₂ heq ↦ by
      have h1 : (⟨b, i₁⟩ : Σ b' : Fin M, Fin (blockSize b'.1)) = ⟨b, i₂⟩ :=
        blockCoordIndex_injective M heq
      exact eq_of_heq (Sigma.ext_iff.mp h1).2
    have hpair_b : Pairwise (fun i₁ i₂ ↦ (u_b i₁).Coprime (u_b i₂)) :=
      fun i₁ i₂ hne ↦ hpair fun heq ↦ hne (hinj_b heq)
    have hsq_b : Squarefree (∏ i, u_b i) :=
      squarefree_prod_of_pairwise_coprime Finset.univ u_b (fun i _ ↦ hsq_l _)
        (hpair_b.set_pairwise _)
    have hcop_b : (∏ i, u_b i).Coprime W := Nat.Coprime.prod_left fun i _ ↦ hcopW_l _
    have hsum_log_eq :
        ∑ i : Fin (blockSize b.1),
          Real.log (u_b i : ℝ) / Real.log (blockCutoff M R_base b : ℝ) =
        ∑ l ∈ Finset.univ.filter (fun l ↦ ((blockCoordEquiv hM).symm l).1 = b),
          Real.log (u l : ℝ) / Real.log (blockCutoff M R_base b : ℝ) := by
      refine Finset.sum_bij (fun i _ ↦ blockCoordIndex M b i)
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [blockCoordEquiv_symm_apply]⟩)
        (fun i₁ _ i₂ _ h ↦ hinj_b h) ?_ (fun _ _ ↦ rfl)
      intro l hl
      rcases hp : (blockCoordEquiv hM).symm l with ⟨b', i'⟩
      have hbb' : b' = b := by have := (Finset.mem_filter.mp hl).2; rw [hp] at this; exact this
      subst hbb'
      refine ⟨i', Finset.mem_univ _, ?_⟩
      have h1 := congrArg (blockCoordEquiv hM) hp
      simpa only [blockCoordEquiv_apply, Equiv.apply_symm_apply] using h1.symm
    have hlt_b : (∏ i, u_b i) < blockCutoff M R_base b :=
      prod_lt_of_sum_log_div_lt_one Finset.univ (hR_base.trans (le_blockCutoff M R_base b))
        (fun i _ ↦ hpos_l _) (hsum_log_eq ▸ hlog_lt b)
    rw [maynardSimplexTuple_def, ite_eq_left ⟨hlt_b, hsq_b, hcop_b⟩]
  rw [Finset.prod_congr rfl fun b _ ↦ hblock b, prod_block_coord_eq hM]
  refine Finset.prod_congr rfl fun b _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [blockCoordEquiv_symm_apply]


end Nat
