module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Liangxun Li, "On a conjecture
   on Romanoff type sumsets", arXiv:2606.06118, https://arxiv.org/abs/2606.06118. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.Data.ZMod.Units

/-!
# Multiplicative Order of $2$ and the Erdős–Turán Convergence Lemma

Formalization of Lemma 3.3 from Yuchen Ding and Liangxun Li, *On a conjecture
on Romanoff type sumsets* (`arXiv:2606.06118v2`), establishing the convergence of
$$\sum_{\substack{d \ge 1 \\ 2 \nmid d}} \frac{\mu(d)^2 B^{\omega(d)}}{d \cdot e_2(d)^\varepsilon}$$
for all $B > 0$ and $\varepsilon > 0$, where $e_2(d)$ denotes the multiplicative order of $2$
modulo $d$.

## Main declarations

- `Papers.arxiv_2606_06118.ordTwo`: multiplicative order $e_2(d) = \mathrm{ord}_d(2)$
  defined via `orderOf (2 : ZMod d)`.
- `Papers.arxiv_2606_06118.erdosTuranOrderTerm`: the summand
  $\mu(d)^2 B^{\omega(d)} / (d \cdot e_2(d)^\varepsilon)$ supported on odd $d \ge 1$.
- `Papers.arxiv_2606_06118.summable_erdosTuranOrderTerm`,
  `Papers.arxiv_2606_06118.tsum_erdosTuranOrderTerm_nonneg`: summability and nonnegativity of the
  Erdős–Turán series (Ding–Li, Lemma 3.3).

## Source correspondence

- `Ding-Li.tex`:
  - Lemma 3.3 (`Ding-Li.tex:349-387`): `ordTwo`, `erdosTuranOrderTerm`,
    `summable_erdosTuranOrderTerm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_06118

open Finset Filter
open scoped Topology

/-! ### 1. Multiplicative Order $e_2(d)$ Modulo Odd Integers -/

section OrderTwo

/-- The multiplicative order $e_2(d)$ of $2$ modulo $d$, defined as `orderOf (2 : ZMod d)`. -/
@[expose] noncomputable def ordTwo (d : ℕ) : ℕ :=
  orderOf (2 : ZMod d)

/-- Definitional unfolding of `ordTwo`. -/
lemma ordTwo_def (d : ℕ) : ordTwo d = orderOf (2 : ZMod d) := rfl

/-- At $d = 1$, $e_2(1) = 1$. -/
@[simp] lemma ordTwo_one : ordTwo 1 = 1 := by
  rw [ordTwo_def, Subsingleton.elim (2 : ZMod 1) 1, orderOf_one]

/-- For every odd $d \ge 1$, $2$ is a unit in `ZMod d` and $e_2(d) \ge 1$. -/
theorem one_le_ordTwo_of_odd {d : ℕ} (_ : 1 ≤ d) (hodd : ¬ 2 ∣ d) : 1 ≤ ordTwo d := by
  have : NeZero d := ⟨fun h0 ↦ hodd (h0 ▸ dvd_zero 2)⟩
  have hcop : Nat.Coprime 2 d := (Nat.prime_two.coprime_iff_not_dvd).mpr hodd
  let u : (ZMod d)ˣ := ZMod.unitOfCoprime 2 hcop
  have hu : (u : ZMod d) = (2 : ZMod d) := ZMod.coe_unitOfCoprime 2 hcop
  rw [ordTwo_def, ← hu, orderOf_units]
  exact Nat.succ_le_of_lt (orderOf_pos_iff.mpr (isOfFinOrder_of_finite u))

/-- For every odd $d \ge 1$, $d \mid 2^{e_2(d)} - 1$. -/
theorem dvd_two_pow_ordTwo_sub_one {d : ℕ} (hodd : ¬ 2 ∣ d) : d ∣ 2 ^ ordTwo d - 1 := by
  rcases eq_or_ne d 0 with rfl | hd0
  · exact absurd (dvd_zero 2) hodd
  have : NeZero d := ⟨hd0⟩
  have hpow : (2 : ZMod d) ^ ordTwo d = 1 := pow_orderOf_eq_one (2 : ZMod d)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one, hpow, sub_self]

/-- If $d \ge 1$ is odd and $e_2(d) = 1$, then $d = 1$. -/
theorem eq_one_of_ordTwo_eq_one {d : ℕ} (hodd : ¬ 2 ∣ d) (h1 : ordTwo d = 1) : d = 1 := by
  have hdvd := dvd_two_pow_ordTwo_sub_one hodd
  rw [h1, pow_one] at hdvd
  exact Nat.dvd_one.mp hdvd

/-- For every odd $d \ge 3$, $e_2(d) \ge 2$. -/
theorem two_le_ordTwo_of_odd {d : ℕ} (hd : 3 ≤ d) (hodd : ¬ 2 ∣ d) : 2 ≤ ordTwo d := by
  have h1 := one_le_ordTwo_of_odd (by omega) hodd
  have hne : ordTwo d ≠ 1 := fun heq ↦ by
    have := eq_one_of_ordTwo_eq_one hodd heq
    omega
  omega

end OrderTwo

/-! ### 2. Erdős–Turán Convergence Lemma (Lemma 3.3) -/

section ErdosTuranSummability

/-- Summand of the Erdős–Turán series in Ding–Li Lemma 3.3:
$$\frac{\mu(d)^2 B^{\omega(d)}}{d \cdot e_2(d)^\varepsilon}$$
for odd $d \ge 1$, and $0$ otherwise. -/
@[expose] noncomputable def erdosTuranOrderTerm (B ε : ℝ) (d : ℕ) : ℝ :=
  if 1 ≤ d ∧ ¬ 2 ∣ d then
    ((ArithmeticFunction.moebius d : ℝ) ^ 2 * B ^ (ArithmeticFunction.cardDistinctFactors d)) /
      ((d : ℝ) * (ordTwo d : ℝ) ^ ε)
  else 0

/-- Definitional unfolding of `erdosTuranOrderTerm`. -/
lemma erdosTuranOrderTerm_def (B ε : ℝ) (d : ℕ) :
    erdosTuranOrderTerm B ε d =
      if 1 ≤ d ∧ ¬ 2 ∣ d then
        ((ArithmeticFunction.moebius d : ℝ) ^ 2 * B ^ (ArithmeticFunction.cardDistinctFactors d)) /
          ((d : ℝ) * (ordTwo d : ℝ) ^ ε)
      else 0 := rfl

/-- Nonnegativity of `erdosTuranOrderTerm` when $B \ge 0$. -/
theorem erdosTuranOrderTerm_nonneg {B : ℝ} (hB : 0 ≤ B) (ε : ℝ) (d : ℕ) :
    0 ≤ erdosTuranOrderTerm B ε d := by
  rw [erdosTuranOrderTerm_def]
  split_ifs
  · positivity
  · exact le_rfl

private lemma moebius_sq_eq_ite_squarefree (d : ℕ) :
    ((ArithmeticFunction.moebius d : ℝ) ^ 2) = if Squarefree d then 1 else 0 := by
  by_cases hsq : Squarefree d
  · rw [ite_eq_left hsq, ArithmeticFunction.moebius_apply_of_squarefree hsq]
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  · rw [ite_eq_right hsq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp

private lemma rpow_card_primeFactors_div_eq_prod {B : ℝ} {d : ℕ} (hd : Squarefree d) :
    B ^ d.primeFactors.card / (d : ℝ) = ∏ p ∈ d.primeFactors, (B / (p : ℝ)) := by
  have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    have hN : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd
    simpa [Nat.cast_prod] using (congrArg (Nat.cast : ℕ → ℝ) hN).symm
  rw [hd_prod, ← Finset.prod_const, ← Finset.prod_div_distrib]

/-- Upper bound for a squarefree divisor sum by the Euler product $\prod_{p \mid M} (1 + B / p)$. -/
lemma sum_squarefree_dvd_le_prod {M : ℕ} (hM : 1 ≤ M) {B : ℝ} (hB : 0 ≤ B)
    (F : Finset ℕ) (hF : ∀ d ∈ F, Squarefree d ∧ d ∣ M) :
    ∑ d ∈ F, (B ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) ≤
      ∏ p ∈ M.primeFactors, (1 + B / (p : ℝ)) := by
  have hM0 : M ≠ 0 := by omega
  have hinj : Set.InjOn Nat.primeFactors (F : Set ℕ) := by
    intro d₁ hd₁ d₂ hd₂ heq
    have h1 := Nat.prod_primeFactors_of_squarefree (hF d₁ hd₁).1
    have h2 := Nat.prod_primeFactors_of_squarefree (hF d₂ hd₂).1
    rw [← h1, ← h2, heq]
  have hsub : F.image Nat.primeFactors ⊆ M.primeFactors.powerset := by
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨d, hd, rfl⟩
    refine Finset.mem_powerset.mpr fun p hp ↦ Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans (hF d hd).2, hM0⟩
  calc ∑ d ∈ F, (B ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ))
      = ∑ d ∈ F, ∏ p ∈ d.primeFactors, (B / (p : ℝ)) :=
        Finset.sum_congr rfl fun d hd ↦ rpow_card_primeFactors_div_eq_prod (hF d hd).1
    _ = ∑ T ∈ F.image Nat.primeFactors, ∏ p ∈ T, (B / (p : ℝ)) := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ T ∈ M.primeFactors.powerset, ∏ p ∈ T, (B / (p : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          Finset.prod_nonneg fun _ _ ↦ by positivity
    _ = ∏ p ∈ M.primeFactors, (1 + B / (p : ℝ)) :=
        (Finset.prod_one_add (f := fun p : ℕ ↦ B / (p : ℝ)) (s := M.primeFactors)).symm

private lemma prod_one_add_div_primeFactors_le {M T : ℕ} (hM1 : 1 ≤ M) (hT2 : 2 ≤ T)
    (hM_le : M ≤ 2 ^ (T ^ 2)) {B : ℝ} (hB : 0 ≤ B) :
    ∏ p ∈ M.primeFactors, (1 + B / (p : ℝ)) ≤
      Real.exp (B * (1 + EulerProduct.mertensSecondSum ((T : ℝ) ^ 2))) := by
  have hM0 : M ≠ 0 := by omega
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have homega : M.primeFactors.card ≤ T ^ 2 := by
    have hpow : 2 ^ M.primeFactors.card ≤ M := by
      calc 2 ^ M.primeFactors.card
          = ∏ _p ∈ M.primeFactors, 2 := (Finset.prod_const 2).symm
        _ ≤ ∏ p ∈ M.primeFactors, p :=
          Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
        _ ≤ M := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd M)
    exact (Nat.pow_le_pow_iff_right one_lt_two).mp (hpow.trans hM_le)
  have hprod_exp : ∏ p ∈ M.primeFactors, (1 + B / (p : ℝ)) ≤
      Real.exp (∑ p ∈ M.primeFactors, B / (p : ℝ)) := by
    calc ∏ p ∈ M.primeFactors, (1 + B / (p : ℝ))
        ≤ ∏ p ∈ M.primeFactors, Real.exp (B / (p : ℝ)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p _ ↦
            by linarith [Real.add_one_le_exp (B / (p : ℝ))]
      _ = Real.exp (∑ p ∈ M.primeFactors, B / (p : ℝ)) := (Real.exp_sum _ _).symm
  let S_lo := M.primeFactors.filter fun p ↦ p ≤ T ^ 2
  let S_hi := M.primeFactors.filter fun p ↦ ¬ p ≤ T ^ 2
  have hsum_split : (∑ p ∈ M.primeFactors, B / (p : ℝ)) =
      (∑ p ∈ S_lo, B / (p : ℝ)) + ∑ p ∈ S_hi, B / (p : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not M.primeFactors (fun p ↦ p ≤ T ^ 2) _).symm
  have hlo_bound : ∑ p ∈ S_lo, B / (p : ℝ) ≤
      B * EulerProduct.mertensSecondSum ((T : ℝ) ^ 2) := by
    rw [EulerProduct.mertensSecondSum_eq, Finset.mul_sum]
    have hsub : S_lo ⊆ Nat.primesLE ⌊(T : ℝ) ^ 2⌋₊ := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Nat.mem_primesLE]
      refine ⟨?_, Nat.prime_of_mem_primeFactors hp.1⟩
      exact Nat.le_floor (by exact_mod_cast hp.2)
    have hcongr : ∑ p ∈ S_lo, B / (p : ℝ) = ∑ p ∈ S_lo, B * (1 / (p : ℝ)) :=
      Finset.sum_congr rfl fun _ _ ↦ div_eq_mul_one_div _ _
    rw [hcongr]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hhi_bound : ∑ p ∈ S_hi, B / (p : ℝ) ≤ B := by
    have hterm : ∀ p ∈ S_hi, B / (p : ℝ) ≤ B / ((T : ℝ) ^ 2) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hp_gt : T ^ 2 < p := Nat.lt_of_not_ge hp.2
      have hp_gtR : (T : ℝ) ^ 2 < (p : ℝ) := by exact_mod_cast hp_gt
      exact div_le_div_of_nonneg_left hB (by positivity) hp_gtR.le
    calc ∑ p ∈ S_hi, B / (p : ℝ)
        ≤ ∑ _p ∈ S_hi, (B / ((T : ℝ) ^ 2)) := Finset.sum_le_sum hterm
      _ = (S_hi.card : ℝ) * (B / ((T : ℝ) ^ 2)) := by simp
      _ ≤ ((T : ℝ) ^ 2) * (B / ((T : ℝ) ^ 2)) := by
          have hcard_le : (S_hi.card : ℝ) ≤ (T : ℝ) ^ 2 := by
            exact_mod_cast (Finset.card_filter_le _ _).trans homega
          exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = B := by field_simp [hT_pos.ne']
  refine hprod_exp.trans (Real.exp_le_exp.mpr ?_)
  linarith

private lemma partial_sum_ordTwo_le_bound {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℕ, 2 ≤ T →
      ∀ F : Finset ℕ, (∀ d ∈ F, 1 ≤ d ∧ ¬ 2 ∣ d ∧ Squarefree d ∧ ordTwo d ≤ T) →
        ∑ d ∈ F, (B ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) ≤
          C * (Real.log (T : ℝ)) ^ B := by
  let γ : ℝ := EulerProduct.meisselMertensConstant
  let K : ℝ := 1 + |γ| + 15 + Real.log 2
  have hK_pos : 0 < K := by
    dsimp [K]
    have : 0 ≤ |γ| := abs_nonneg _
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    linarith
  refine ⟨Real.exp (B * K), Real.exp_pos _, fun T hT F hF ↦ ?_⟩
  let M : ℕ := ∏ k ∈ Finset.Icc 1 T, (2 ^ k - 1)
  have hM_pos : 1 ≤ M := Finset.one_le_prod fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
    omega
  have hM_le : M ≤ 2 ^ (T ^ 2) := by
    calc M ≤ ∏ k ∈ Finset.Icc 1 T, 2 ^ k :=
          Finset.prod_le_prod fun k _ ↦ Nat.sub_le _ _
      _ = 2 ^ (∑ k ∈ Finset.Icc 1 T, k) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ 2 ^ (T ^ 2) := by
          refine Nat.pow_le_pow_right (by decide) ?_
          calc ∑ k ∈ Finset.Icc 1 T, k
              ≤ ∑ _k ∈ Finset.Icc 1 T, T := Finset.sum_le_sum fun k hk ↦ (Finset.mem_Icc.mp hk).2
            _ = T * T := by simp [Nat.card_Icc]
            _ = T ^ 2 := (sq T).symm
  have hF_dvd : ∀ d ∈ F, Squarefree d ∧ d ∣ M := by
    intro d hd
    rcases hF d hd with ⟨hd1, hodd, hsq, hord⟩
    refine ⟨hsq, ?_⟩
    have hmem : ordTwo d ∈ Finset.Icc 1 T :=
      Finset.mem_Icc.mpr ⟨one_le_ordTwo_of_odd hd1 hodd, hord⟩
    exact (dvd_two_pow_ordTwo_sub_one hodd).trans (Finset.dvd_prod_of_mem _ hmem)
  have hT_real : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hlogT_ge : Real.log 2 ≤ Real.log (T : ℝ) := Real.log_le_log two_pos hT_real
  have hlogT_pos : 0 < Real.log (T : ℝ) := lt_of_lt_of_le (Real.log_pos one_lt_two) hlogT_ge
  have hT2_ge2 : 2 ≤ (T : ℝ) ^ 2 := by nlinarith
  have hlogT2_ge1 : 1 ≤ Real.log ((T : ℝ) ^ 2) := by
    rw [Real.log_pow]; push_cast
    have : 1 ≤ 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  have hmertens :=
    EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hT2_ge2
  rw [abs_le] at hmertens
  have hm2_le : EulerProduct.mertensSecondSum ((T : ℝ) ^ 2) ≤
      Real.log (Real.log ((T : ℝ) ^ 2)) + |γ| + 15 := by
    have h1 : 15 / Real.log ((T : ℝ) ^ 2) ≤ 15 :=
      div_le_self (by norm_num) hlogT2_ge1
    have h2 : EulerProduct.meisselMertensConstant ≤ |γ| := le_abs_self γ
    linarith [hmertens.2]
  have hloglog : Real.log (Real.log ((T : ℝ) ^ 2)) ≤ Real.log (Real.log (T : ℝ)) + Real.log 2 := by
    rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul two_ne_zero hlogT_pos.ne']
    ring_nf; exact le_rfl
  have hexp_bound : 1 + EulerProduct.mertensSecondSum ((T : ℝ) ^ 2) ≤
      K + Real.log (Real.log (T : ℝ)) := by
    change 1 + EulerProduct.mertensSecondSum ((T : ℝ) ^ 2) ≤
      (1 + |γ| + 15 + Real.log 2) + Real.log (Real.log (T : ℝ))
    linarith
  calc ∑ d ∈ F, (B ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ))
      ≤ ∏ p ∈ M.primeFactors, (1 + B / (p : ℝ)) :=
        sum_squarefree_dvd_le_prod hM_pos hB F hF_dvd
    _ ≤ Real.exp (B * (1 + EulerProduct.mertensSecondSum ((T : ℝ) ^ 2))) :=
        prod_one_add_div_primeFactors_le hM_pos hT hM_le hB
    _ ≤ Real.exp (B * (K + Real.log (Real.log (T : ℝ)))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hexp_bound hB)
    _ = Real.exp (B * K) * Real.exp (Real.log (Real.log (T : ℝ)) * B) := by
        rw [mul_add, Real.exp_add, mul_comm B (Real.log (Real.log (T : ℝ)))]
    _ = Real.exp (B * K) * (Real.log (T : ℝ)) ^ B := by
        rw [Real.rpow_def_of_pos hlogT_pos]

private lemma block_sum_ordTwo_le {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ j : ℕ, ∀ F : Finset ℕ,
      (∀ d ∈ F, 2 ^ j ≤ ordTwo d ∧ ordTwo d < 2 ^ (j + 1)) →
        ∑ d ∈ F, erdosTuranOrderTerm B ε d ≤
          C₀ * ((j + 1 : ℝ) ^ B * (2 ^ (-ε)) ^ j) := by
  obtain ⟨C, hC_pos, hC⟩ := partial_sum_ordTwo_le_bound hB
  let C₀ : ℝ := max 1 (C * (Real.log 2) ^ B)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C₀, hC₀_pos, fun j F hF ↦ ?_⟩
  let F' := F.filter fun d ↦ (1 ≤ d ∧ ¬ 2 ∣ d) ∧ Squarefree d
  have hsum_F : ∑ d ∈ F, erdosTuranOrderTerm B ε d =
      ∑ d ∈ F', (B ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
        ((ordTwo d : ℝ) ^ (-ε)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [erdosTuranOrderTerm_def, moebius_sq_eq_ite_squarefree]
    by_cases h1 : 1 ≤ d ∧ ¬ 2 ∣ d
    · by_cases h2 : Squarefree d
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩, one_mul,
          Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv, div_eq_mul_inv, mul_inv]
        ring
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h ↦ h2 h.2), zero_mul, zero_div]
    · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 h.1)]
  have hord_le : ∀ d ∈ F', ((ordTwo d : ℝ) ^ (-ε)) ≤ (2 ^ (-ε)) ^ j := by
    intro d hd
    have hdj := (hF d (Finset.mem_filter.mp hd).1).1
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos two_pos j
    have h2j_le : (2 : ℝ) ^ j ≤ (ordTwo d : ℝ) := by exact_mod_cast hdj
    calc ((ordTwo d : ℝ) ^ (-ε))
        ≤ ((2 : ℝ) ^ j) ^ (-ε) :=
          Real.rpow_le_rpow_of_nonpos h2j_pos h2j_le (neg_nonpos.mpr hε.le)
      _ = (2 ^ (-ε)) ^ j := by
          rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul two_pos.le, mul_comm,
            Real.rpow_mul two_pos.le, Real.rpow_natCast]
  have hstep1 : ∑ d ∈ F', (B ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
      ((ordTwo d : ℝ) ^ (-ε)) ≤
      (∑ d ∈ F', (B ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ))) * (2 ^ (-ε)) ^ j := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    exact mul_le_mul_of_nonneg_left (hord_le d hd) (by positivity)
  have hT_ge2 : 2 ≤ 2 ^ (j + 1) := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hF'_props : ∀ d ∈ F', 1 ≤ d ∧ ¬ 2 ∣ d ∧ Squarefree d ∧ ordTwo d ≤ 2 ^ (j + 1) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdF, ⟨hd1, hodd⟩, hsq⟩
    exact ⟨hd1, hodd, hsq, (hF d hdF).2.le⟩
  have hsum_F'_le : ∑ d ∈ F', (B ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) ≤
      C₀ * ((j + 1 : ℝ) ^ B) := by
    have h1 := hC (2 ^ (j + 1)) hT_ge2 F' hF'_props
    have hlog_eq : Real.log ((2 ^ (j + 1) : ℕ) : ℝ) = ((j + 1 : ℝ)) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      push_cast; ring
    rw [hlog_eq, Real.mul_rpow (by positivity) hlog2.le, ← mul_assoc,
      mul_right_comm C ((j + 1 : ℝ) ^ B) ((Real.log 2) ^ B)] at h1
    refine h1.trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 (C * (Real.log 2) ^ B)) (by positivity))
  calc ∑ d ∈ F, erdosTuranOrderTerm B ε d
      = ∑ d ∈ F', (B ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
          ((ordTwo d : ℝ) ^ (-ε)) := hsum_F
    _ ≤ (∑ d ∈ F', (B ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ))) *
          (2 ^ (-ε)) ^ j := hstep1
    _ ≤ (C₀ * ((j + 1 : ℝ) ^ B)) * (2 ^ (-ε)) ^ j :=
        mul_le_mul_of_nonneg_right hsum_F'_le (by positivity)
    _ = C₀ * ((j + 1 : ℝ) ^ B * (2 ^ (-ε)) ^ j) := by ring

private lemma summable_nat_add_one_rpow_mul_geom {B r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun j : ℕ ↦ ((j + 1 : ℝ) ^ B * r ^ j) := by
  by_cases hr_zero : r = 0
  · subst hr_zero
    refine summable_of_ne_finset_zero (s := {0}) fun j hj ↦ ?_
    simp only [Finset.mem_singleton] at hj
    simp [hj]
  have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
  let q : ℝ := (r + 1) / 2
  have hq_lt1 : q < 1 := by dsimp [q]; linarith
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hratio_lim : Tendsto (fun j : ℕ ↦ (((j + 1 + 1 : ℝ) / (j + 1 : ℝ)) ^ B) * r)
      atTop (𝓝 r) := by
    have hdiv : Tendsto (fun j : ℕ ↦ (j + 1 + 1 : ℝ) / (j + 1 : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun j : ℕ ↦ (1 : ℝ) + ((j : ℝ) + 1)⁻¹) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [add_zero] at h1
      refine h1.congr fun j ↦ ?_
      have hj : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    have hpow : Tendsto (fun j : ℕ ↦ ((j + 1 + 1 : ℝ) / (j + 1 : ℝ)) ^ B) atTop (𝓝 ((1 : ℝ) ^ B)) :=
      (Real.continuousAt_rpow_const 1 B (Or.inl one_ne_zero)).tendsto.comp hdiv
    rw [Real.one_rpow] at hpow
    simpa using hpow.mul_const r
  have hev : ∀ᶠ j : ℕ in atTop,
      ((j + 1 + 1 : ℝ) ^ B * r ^ (j + 1)) ≤ q * ((j + 1 : ℝ) ^ B * r ^ j) := by
    have hq_gt_r : r < q := by dsimp [q]; linarith
    have hlt : ∀ᶠ j : ℕ in atTop, (((j + 1 + 1 : ℝ) / (j + 1 : ℝ)) ^ B) * r < q :=
      (tendsto_order.mp hratio_lim).2 q hq_gt_r
    filter_upwards [hlt] with j hj
    rw [pow_succ]
    calc (j + 1 + 1 : ℝ) ^ B * (r ^ j * r)
        = (((j + 1 + 1 : ℝ) / (j + 1 : ℝ)) ^ B * r) * ((j + 1 : ℝ) ^ B * r ^ j) := by
          have : (j + 1 : ℝ) ^ B ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
          rw [Real.div_rpow (by positivity) (by positivity)]
          field_simp
      _ ≤ q * ((j + 1 : ℝ) ^ B * r ^ j) :=
          mul_le_mul_of_nonneg_right hj.le (by positivity)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  rw [← summable_nat_add_iff N]
  have hgeom : Summable fun m : ℕ ↦ ((N + 1 : ℝ) ^ B * r ^ N) * q ^ m :=
    (summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hgeom
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := hN (m + N) (Nat.le_add_left N m)
    have hcast : ((m + 1 + N : ℕ) : ℝ) + 1 = ((m + N : ℕ) : ℝ) + 1 + 1 := by push_cast; ring
    have hpow : m + 1 + N = (m + N) + 1 := by omega
    rw [hcast, hpow]
    calc (((m + N : ℕ) : ℝ) + 1 + 1) ^ B * r ^ ((m + N) + 1)
        ≤ q * ((((m + N : ℕ) : ℝ) + 1) ^ B * r ^ (m + N)) := hstep
      _ ≤ q * (((N + 1 : ℝ) ^ B * r ^ N) * q ^ m) := mul_le_mul_of_nonneg_left ih hq_pos.le
      _ = ((N + 1 : ℝ) ^ B * r ^ N) * q ^ (m + 1) := by rw [pow_succ]; ring

/-- **Erdős–Turán convergence lemma** (Ding–Li, Lemma 3.3): for all $B > 0$ and
$\varepsilon > 0$, the series
$$\sum_{\substack{d \ge 1 \\ 2 \nmid d}} \frac{\mu(d)^2 B^{\omega(d)}}{d \cdot e_2(d)^\varepsilon}$$
is summable. -/
theorem summable_erdosTuranOrderTerm {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    Summable (erdosTuranOrderTerm B ε) := by
  obtain ⟨C₀, _, hblock⟩ := block_sum_ordTwo_le hB.le hε
  have hr_lt1 : (2 : ℝ) ^ (-ε) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hε)
  have hgeom_sum : Summable fun j : ℕ ↦ C₀ * ((j + 1 : ℝ) ^ B * (2 ^ (-ε)) ^ j) :=
    (summable_nat_add_one_rpow_mul_geom (by positivity) hr_lt1).mul_left C₀
  have hfin : ∀ s : Finset ℕ, ∑ d ∈ s, erdosTuranOrderTerm B ε d ≤
      ∑' j : ℕ, C₀ * ((j + 1 : ℝ) ^ B * (2 ^ (-ε)) ^ j) := by
    intro s
    let J : ℕ := s.sup ordTwo + 1
    have hpart : ∀ d ∈ s, erdosTuranOrderTerm B ε d ≠ 0 →
        ∃ j ∈ Finset.range J, 2 ^ j ≤ ordTwo d ∧ ordTwo d < 2 ^ (j + 1) := by
      intro d hd hne
      rw [erdosTuranOrderTerm_def] at hne
      rcases em (1 ≤ d ∧ ¬ 2 ∣ d) with hodd | hodd
      · have h1 : 1 ≤ ordTwo d := one_le_ordTwo_of_odd hodd.1 hodd.2
        let j := Nat.log 2 (ordTwo d)
        have hj_lo : 2 ^ j ≤ ordTwo d := Nat.pow_log_le_self 2 (by omega)
        have hj_hi : ordTwo d < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self one_lt_two (ordTwo d)
        have hj_lt_J : j < J := by
          have hj_le_ord : j ≤ ordTwo d := (Nat.lt_pow_self (n := j) one_lt_two).le.trans hj_lo
          have hord_le_sup : ordTwo d ≤ s.sup ordTwo := Finset.le_sup hd
          omega
        exact ⟨j, Finset.mem_range.mpr hj_lt_J, hj_lo, hj_hi⟩
      · rw [ite_eq_right hodd] at hne
        exact absurd rfl hne
    have hsum_le : ∑ d ∈ s, erdosTuranOrderTerm B ε d ≤
        ∑ j ∈ Finset.range J,
          ∑ d ∈ s.filter (fun d ↦ 2 ^ j ≤ ordTwo d ∧ ordTwo d < 2 ^ (j + 1)),
            erdosTuranOrderTerm B ε d := by
      have hcomm : (∑ j ∈ Finset.range J,
            ∑ d ∈ s.filter (fun d ↦ 2 ^ j ≤ ordTwo d ∧ ordTwo d < 2 ^ (j + 1)),
              erdosTuranOrderTerm B ε d) =
          ∑ d ∈ s, ∑ j ∈ Finset.range J,
            if 2 ^ j ≤ ordTwo d ∧ ordTwo d < 2 ^ (j + 1) then erdosTuranOrderTerm B ε d else 0 := by
        simp only [Finset.sum_filter]
        exact Finset.sum_comm
      rw [hcomm]
      refine Finset.sum_le_sum fun d hd ↦ ?_
      by_cases hzero : erdosTuranOrderTerm B ε d = 0
      · calc erdosTuranOrderTerm B ε d = 0 := hzero
          _ ≤ ∑ j ∈ Finset.range J,
                if 2 ^ j ≤ ordTwo d ∧ ordTwo d < 2 ^ (j + 1) then
                  erdosTuranOrderTerm B ε d else 0 :=
              Finset.sum_nonneg fun _ _ ↦ by
                split_ifs
                · exact erdosTuranOrderTerm_nonneg hB.le ε d
                · exact le_rfl
      · obtain ⟨j₀, hj₀, hrange₀⟩ := hpart d hd hzero
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun j ↦ if 2 ^ j ≤ ordTwo d ∧ ordTwo d < 2 ^ (j + 1) then
            erdosTuranOrderTerm B ε d else 0)
          (fun _ _ ↦ by split_ifs <;> [exact erdosTuranOrderTerm_nonneg hB.le ε d; exact le_rfl])
          hj₀)
        rw [ite_eq_left hrange₀]
    calc ∑ d ∈ s, erdosTuranOrderTerm B ε d
        ≤ ∑ j ∈ Finset.range J,
            ∑ d ∈ s.filter (fun d ↦ 2 ^ j ≤ ordTwo d ∧ ordTwo d < 2 ^ (j + 1)),
              erdosTuranOrderTerm B ε d := hsum_le
      _ ≤ ∑ j ∈ Finset.range J, C₀ * ((j + 1 : ℝ) ^ B * (2 ^ (-ε)) ^ j) :=
          Finset.sum_le_sum fun j _ ↦ hblock j _ fun d hd ↦ (Finset.mem_filter.mp hd).2
      _ ≤ ∑' j : ℕ, C₀ * ((j + 1 : ℝ) ^ B * (2 ^ (-ε)) ^ j) :=
          hgeom_sum.sum_le_tsum (Finset.range J) fun _ _ ↦ by positivity
  exact summable_of_sum_range_le (erdosTuranOrderTerm_nonneg hB.le ε)
    fun n ↦ hfin (Finset.range n)

/-- Nonnegativity of the infinite Erdős–Turán series sum for $B > 0$ and $\varepsilon > 0$. -/
theorem tsum_erdosTuranOrderTerm_nonneg {B ε : ℝ} (hB : 0 < B) (_hε : 0 < ε) :
    0 ≤ ∑' d : ℕ, erdosTuranOrderTerm B ε d :=
  tsum_nonneg (erdosTuranOrderTerm_nonneg hB.le ε)

end ErdosTuranSummability

end Papers.arxiv_2606_06118
