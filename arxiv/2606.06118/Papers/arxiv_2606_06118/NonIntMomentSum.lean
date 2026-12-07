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

public import Papers.arxiv_2606_06118.ExponentPairBound

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Weighted Smooth Squarefree Congruence Sum for Non-Integer Exponents

Formalization of Lemma 3.5 from Yuchen Ding and Liangxun Li, *On a conjecture
on Romanoff type sumsets* (`arXiv:2606.06118v2`), bounding the weighted sum over odd squarefree
integers $d$ with largest prime factor $P^+(d) \le \log x$ for non-integer $r_1 > 1$:
$$\sum_{\substack{d \ge 1,\ 2 \nmid d \\ P^+(d) \le \log x}}
  \frac{\mu(d)^2 k^{3\omega(d)}}{d}
  \max_{f} \#\bigl\{1 \le m_1 \le (\log(2x)/\log 2)^{1/r_1} :
    2^{\lfloor m_1^{r_1} \rfloor} \equiv f \pmod{d}\bigr\}
  \ll_{k, r_1} (\log x)^{1/r_1}.$$

## Main declarations

- `Papers.arxiv_2606_06118.oddSmoothSquarefree`: the finite set of odd squarefree positive
  integers all of whose prime factors are at most $y$.
- `Papers.arxiv_2606_06118.sum_twoPowRpowCongruenceMax_le`: Ding–Li Lemma 3.5.

## Source correspondence

- `Ding-Li.tex`:
  - Lemma 3.5 (`Ding-Li.tex:400-505`): `oddSmoothSquarefree`,
    `sum_twoPowRpowCongruenceMax_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_06118

open Finset
open scoped ArithmeticFunction

/-! ### 1. Odd Smooth Squarefree Integers and Mertens Product Estimates -/

section SmoothSquarefree

/-- The finite set of odd squarefree positive integers all of whose prime factors are at most $y$,
constructed as subset products of `(Nat.primesLE y).erase 2`. -/
@[expose]
def oddSmoothSquarefree (y : ℕ) : Finset ℕ :=
  ((Nat.primesLE y).erase 2).powerset.image fun S ↦ ∏ p ∈ S, p

/-- Definitional unfolding of `oddSmoothSquarefree`. -/
lemma oddSmoothSquarefree_def (y : ℕ) :
    oddSmoothSquarefree y = ((Nat.primesLE y).erase 2).powerset.image fun S ↦ ∏ p ∈ S, p := rfl

private lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) {S : Finset ℕ}
    (hdvd : p ∣ ∏ q ∈ S, q) : ∃ q ∈ S, p ∣ q := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Nat.dvd_one] at hdvd; exact absurd hdvd hp.ne_one
  | @insert a s hnot ih =>
    rw [Finset.prod_insert hnot] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨q, hq, hpq⟩ := ih hps
      exact ⟨q, Finset.mem_insert_of_mem hq, hpq⟩

private lemma prod_primes_inj_on {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun S : Finset ℕ ↦ ∏ p ∈ S, p) P.powerset := by
  intro S₁ hS₁ S₂ hS₂ heq
  dsimp only at heq
  rw [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
  ext p
  constructor
  · intro hp
    have hp_pr := hP p (hS₁ hp)
    have hdvd : p ∣ ∏ q ∈ S₂, q := by
      rw [← heq]; exact Finset.dvd_prod_of_mem _ hp
    obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp_pr hdvd
    exact (Nat.prime_dvd_prime_iff_eq hp_pr (hP q (hS₂ hq))).mp hpq ▸ hq
  · intro hp
    have hp_pr := hP p (hS₂ hp)
    have hdvd : p ∣ ∏ q ∈ S₁, q := by
      rw [heq]; exact Finset.dvd_prod_of_mem _ hp
    obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp_pr hdvd
    exact (Nat.prime_dvd_prime_iff_eq hp_pr (hP q (hS₁ hq))).mp hpq ▸ hq

private lemma primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_pr := hS a (Finset.mem_insert_self a s)
    have hs_pr : ∀ p ∈ s, p.Prime := fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)
    have hprod_ne : (∏ p ∈ s, p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hs_pr p hp).ne_zero
    rw [Nat.primeFactors_mul ha_pr.ne_zero hprod_ne, ha_pr.primeFactors, ih hs_pr]
    ext p; simp

private lemma squarefree_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hsq
  have hp_dvd : p ∣ ∏ q ∈ S, q := (dvd_mul_right p p).trans hsq
  obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp hp_dvd
  have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hS q hq)).mp hpq
  subst hpeq
  rw [← Finset.mul_prod_erase S _ hq] at hsq
  have hp_dvd2 : p ∣ ∏ r ∈ S.erase p, r := (mul_dvd_mul_iff_left hp.ne_zero).mp hsq
  obtain ⟨r, hr, hpr⟩ := prime_dvd_finset_prod hp hp_dvd2
  have hreq := (Nat.prime_dvd_prime_iff_eq hp (hS r (Finset.mem_of_mem_erase hr))).mp hpr
  exact (Finset.ne_of_mem_erase hr) hreq.symm

lemma mem_oddSmoothSquarefree_iff {y d : ℕ} :
    d ∈ oddSmoothSquarefree y ↔
      1 ≤ d ∧ ¬ 2 ∣ d ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, p ≤ y := by
  rw [oddSmoothSquarefree_def, Finset.mem_image]
  constructor
  · rintro ⟨S, hS, rfl⟩
    rw [Finset.mem_powerset] at hS
    have hS_pr : ∀ p ∈ S, p.Prime := fun p hp ↦
      (Nat.mem_primesLE.mp (Finset.mem_of_mem_erase (hS hp))).2
    refine ⟨Finset.one_le_prod fun p hp ↦ (hS_pr p hp).one_le, ?_,
      squarefree_prod_primes hS_pr, ?_⟩
    · intro h2
      obtain ⟨q, hq, h2q⟩ := prime_dvd_finset_prod Nat.prime_two h2
      have hq2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS_pr q hq)).mp h2q
      rw [← hq2] at hq
      exact Finset.notMem_erase 2 _ (hS hq)
    · rw [primeFactors_prod_primes hS_pr]
      intro p hp
      exact (Nat.mem_primesLE.mp (Finset.mem_of_mem_erase (hS hp))).1
  · rintro ⟨hd1, hodd, hsq, hsmooth⟩
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr fun p hp ↦ ?_,
      Nat.prod_primeFactors_of_squarefree hsq⟩
    rw [Finset.mem_erase, Nat.mem_primesLE]
    refine ⟨fun hp2 ↦ hodd (hp2 ▸ Nat.dvd_of_mem_primeFactors hp),
      hsmooth p hp, Nat.prime_of_mem_primeFactors hp⟩

lemma sum_oddSmoothSquarefree_eq_prod (y : ℕ) (B : ℝ) :
    (∑ d ∈ oddSmoothSquarefree y,
      ((ArithmeticFunction.moebius d : ℝ) ^ 2 *
        B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) =
      ∏ p ∈ (Nat.primesLE y).erase 2, (1 + B / (p : ℝ)) := by
  let P := (Nat.primesLE y).erase 2
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp ↦
    (Nat.mem_primesLE.mp (Finset.mem_of_mem_erase hp)).2
  rw [oddSmoothSquarefree_def, Finset.sum_image (prod_primes_inj_on hP_pr)]
  have hcongr : ∀ S ∈ P.powerset,
      ((ArithmeticFunction.moebius (∏ p ∈ S, p) : ℝ) ^ 2 *
        B ^ ArithmeticFunction.cardDistinctFactors (∏ p ∈ S, p)) /
        ((∏ p ∈ S, p : ℕ) : ℝ) = ∏ p ∈ S, (B / (p : ℝ)) := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    have hS_pr : ∀ p ∈ S, p.Prime := fun p hp ↦ hP_pr p (hS hp)
    have hsq := squarefree_prod_primes hS_pr
    have hμ : ((ArithmeticFunction.moebius (∏ p ∈ S, p) : ℝ) ^ 2) = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      push_cast
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hω : ArithmeticFunction.cardDistinctFactors (∏ p ∈ S, p) = S.card := by
      change (∏ p ∈ S, p).primeFactorsList.dedup.length = S.card
      rw [← List.card_toFinset]
      exact congrArg Finset.card (primeFactors_prod_primes hS_pr)
    rw [hμ, one_mul, hω, Nat.cast_prod, ← Finset.prod_const, ← Finset.prod_div_distrib]
  rw [Finset.sum_congr rfl hcongr, Finset.prod_one_add]

lemma prod_primesLE_one_add_div_le {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, Real.exp (Real.exp 2) ≤ x →
      ∏ p ∈ Nat.primesLE ⌊Real.log x⌋₊, (1 + B / (p : ℝ)) ≤
        C * (Real.log (Real.log x)) ^ B := by
  let γ : ℝ := EulerProduct.meisselMertensConstant
  obtain ⟨C, hC_def⟩ : ∃ C : ℝ, C = Real.exp (B * (|γ| + 16)) := ⟨_, rfl⟩
  refine ⟨C, by rw [hC_def]; positivity, fun x hx ↦ ?_⟩
  have h2_le_e1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have h4_le_e2 : (4 : ℝ) ≤ Real.exp 2 := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (Real.exp 1) ^ 2 := by gcongr
      _ = Real.exp 2 := by rw [sq, ← Real.exp_add]; norm_num
  have he2_le_logx : Real.exp 2 ≤ Real.log x := by
    calc Real.exp 2 = Real.log (Real.exp (Real.exp 2)) := (Real.log_exp _).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos _) hx
  have hlogx_ge4 : (4 : ℝ) ≤ Real.log x := h4_le_e2.trans he2_le_logx
  set y : ℕ := ⌊Real.log x⌋₊
  have hy_ge4 : 4 ≤ y := Nat.le_floor hlogx_ge4
  have hy_ge2 : 2 ≤ y := by omega
  have hy_real : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_ge2
  have hy_real4 : (4 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_ge4
  have hy_le_logx : (y : ℝ) ≤ Real.log x := Nat.floor_le (by linarith)
  have hlogy_ge1 : 1 ≤ Real.log (y : ℝ) := by
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_gt_d9]
    exact hlog4.trans (Real.log_le_log (by norm_num) hy_real4)
  have hprod_le_exp_set : ∀ S : Finset ℕ,
      ∏ p ∈ S, (1 + B / (p : ℝ)) ≤ ∏ p ∈ S, Real.exp (B / (p : ℝ)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S hnot ih =>
      rw [Finset.prod_insert hnot, Finset.prod_insert hnot]
      exact mul_le_mul (by linarith [Real.add_one_le_exp (B / (a : ℝ))]) ih
        (Finset.prod_nonneg fun _ _ ↦ by positivity) (Real.exp_nonneg _)
  have hprod_exp : ∏ p ∈ Nat.primesLE y, (1 + B / (p : ℝ)) ≤
      Real.exp (B * EulerProduct.mertensSecondSum (y : ℝ)) := by
    calc ∏ p ∈ Nat.primesLE y, (1 + B / (p : ℝ))
        ≤ ∏ p ∈ Nat.primesLE y, Real.exp (B / (p : ℝ)) := hprod_le_exp_set _
      _ = Real.exp (∑ p ∈ Nat.primesLE y, B / (p : ℝ)) := (Real.exp_sum _ _).symm
      _ = Real.exp (B * EulerProduct.mertensSecondSum (y : ℝ)) := by
          congr 1
          rw [EulerProduct.mertensSecondSum_eq, Nat.floor_natCast, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ div_eq_mul_one_div _ _
  have hmertens :=
    EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hy_real
  rw [abs_le] at hmertens
  have hm_le : EulerProduct.mertensSecondSum (y : ℝ) ≤
      Real.log (Real.log (y : ℝ)) + (|γ| + 16) := by
    have h1 : 15 / Real.log (y : ℝ) ≤ 15 := div_le_self (by norm_num) hlogy_ge1
    have h2 : EulerProduct.meisselMertensConstant ≤ |γ| := le_abs_self γ
    linarith [hmertens.2]
  have hlogy_le_loglogx : Real.log (y : ℝ) ≤ Real.log (Real.log x) :=
    Real.log_le_log (zero_lt_two.trans_le hy_real) hy_le_logx
  have hloglogx_pos : 0 < Real.log (Real.log x) :=
    (zero_lt_one.trans_le hlogy_ge1).trans_le hlogy_le_loglogx
  have hloglogy_le : Real.log (Real.log (y : ℝ)) ≤ Real.log (Real.log (Real.log x)) :=
    Real.log_le_log (zero_lt_one.trans_le hlogy_ge1) hlogy_le_loglogx
  calc ∏ p ∈ Nat.primesLE y, (1 + B / (p : ℝ))
      ≤ Real.exp (B * EulerProduct.mertensSecondSum (y : ℝ)) := hprod_exp
    _ ≤ Real.exp (B * (Real.log (Real.log (Real.log x)) + (|γ| + 16))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hB)
    _ = Real.exp (B * (|γ| + 16)) * Real.exp (Real.log (Real.log (Real.log x)) * B) := by
        rw [mul_add, add_comm, Real.exp_add, mul_comm B (Real.log (Real.log (Real.log x)))]
    _ = C * (Real.log (Real.log x)) ^ B := by
        conv_rhs => rw [hC_def, Real.rpow_def_of_pos hloglogx_pos]

end SmoothSquarefree

/-! ### 2. Multiplicative Order Upper Bound for Large-Count Moduli -/

section LargeCountOrderBound

private lemma log_rpow_le_const_mul_rpow {u α β : ℝ} (hu : 1 < u) (hα : 0 < α) (hβ : 0 < β) :
    (Real.log u) ^ α ≤ (α / β) ^ α * u ^ β := by
  set δ : ℝ := β / α
  have hδ : 0 < δ := div_pos hβ hα
  have hu_pos : 0 < u := by linarith
  have hlog_u_pos : 0 < Real.log u := Real.log_pos hu
  have hlog_le : Real.log u ≤ (α / β) * u ^ δ := by
    have h1 : δ * Real.log u ≤ u ^ δ := by
      calc δ * Real.log u = Real.log (u ^ δ) := (Real.log_rpow hu_pos δ).symm
        _ ≤ u ^ δ - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ ≤ u ^ δ := by linarith
    have h2 : Real.log u ≤ u ^ δ / δ := (le_div_iff₀' hδ).mpr h1
    rwa [div_eq_mul_inv, inv_div, mul_comm] at h2
  calc (Real.log u) ^ α
      ≤ ((α / β) * u ^ δ) ^ α := Real.rpow_le_rpow hlog_u_pos.le hlog_le hα.le
    _ = (α / β) ^ α * (u ^ δ) ^ α := Real.mul_rpow (by positivity) (by positivity)
    _ = (α / β) ^ α * u ^ β := by
        rw [← Real.rpow_mul hu_pos.le]
        congr 2
        dsimp [δ]; field_simp [hα.ne']

private lemma ordTwo_le_of_twoPowRpowCongruenceCount_gt {k r₁ : ℝ} (hk : 0 < k) (hr₁ : 1 < r₁) :
    ∃ C_ord X₀ : ℝ, 0 < C_ord ∧ Real.exp (Real.exp 2) ≤ X₀ ∧
      ∀ (d : ℕ) (f : ℤ) (x : ℝ), 3 ≤ d → ¬ 2 ∣ d → X₀ ≤ x →
        (Real.log x) ^ (1 / r₁) / (Real.log (Real.log x)) ^ (k ^ 3) <
          (twoPowRpowCongruenceCount d r₁ f x : ℝ) →
        (ordTwo d : ℝ) ≤
          C_ord * ((Real.log x) ^ (1 - 1 / r₁) * (Real.log (Real.log x)) ^ (k ^ 3)) := by
  set B : ℝ := k ^ 3
  have hB : 0 < B := by dsimp [B]; positivity
  set C_ll : ℝ := (B / (1 / (4 * r₁))) ^ B
  have hCll_pos : 0 < C_ll := by dsimp [C_ll]; positivity
  set K_x : ℝ := (2 / Real.log 2) ^ (1 / r₁)
  have hKx_pos : 0 < K_x := by
    dsimp [K_x]; exact Real.rpow_pos_of_pos (div_pos two_pos (Real.log_pos one_lt_two)) _
  set L₀ : ℝ := max (Real.exp 2) ((8 * C_ll) ^ (4 * r₁))
  obtain ⟨X₀, hX₀_def⟩ : ∃ X₀ : ℝ, X₀ = Real.exp L₀ := ⟨_, rfl⟩
  have hX₀_ge : Real.exp (Real.exp 2) ≤ X₀ := by
    rw [hX₀_def]; exact Real.exp_le_exp.mpr (le_max_left _ _)
  obtain ⟨C_ord, hCord_def⟩ : ∃ C_ord : ℝ, C_ord = 4 * r₁ * K_x ^ r₁ + 1 := ⟨_, rfl⟩
  refine ⟨C_ord, X₀, by rw [hCord_def]; positivity, hX₀_ge,
    fun d f x hd3 hodd hx hcnt_gt ↦ ?_⟩
  change (Real.log x) ^ (1 / r₁) / (Real.log (Real.log x)) ^ B < _ at hcnt_gt
  have hx_ge2 : (2 : ℝ) ≤ x := by
    have h2_e2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have he_ee : Real.exp 2 ≤ Real.exp (Real.exp 2) := Real.exp_le_exp.mpr h2_e2
    linarith
  have hlogx_ge_L₀ : L₀ ≤ Real.log x := by
    calc L₀ = Real.log (Real.exp L₀) := (Real.log_exp L₀).symm
      _ = Real.log X₀ := by rw [hX₀_def]
      _ ≤ Real.log x := Real.log_le_log (by rw [hX₀_def]; positivity) hx
  have hexp2_le_logx : Real.exp 2 ≤ Real.log x := (le_max_left _ _).trans hlogx_ge_L₀
  have hlogx_ge2 : (2 : ℝ) ≤ Real.log x := by
    have h2_e2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    exact h2_e2.trans hexp2_le_logx
  have hlogx_pos : 0 < Real.log x := by linarith
  have hloglogx_ge2 : (2 : ℝ) ≤ Real.log (Real.log x) := by
    rw [← Real.log_exp 2]
    exact Real.log_le_log (Real.exp_pos 2) hexp2_le_logx
  have hloglogx_pos : 0 < Real.log (Real.log x) := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hloglog_le : (Real.log (Real.log x)) ^ B ≤ C_ll * (Real.log x) ^ (1 / (4 * r₁)) :=
    log_rpow_le_const_mul_rpow (by linarith) hB (by positivity)
  have h8Cll_le : 8 * C_ll ≤ (Real.log x) ^ (1 / (4 * r₁)) := by
    have h1 : (8 * C_ll) ^ (4 * r₁) ≤ Real.log x := (le_max_right _ _).trans hlogx_ge_L₀
    calc 8 * C_ll = ((8 * C_ll) ^ (4 * r₁)) ^ (1 / (4 * r₁)) := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by positivity), Real.rpow_one]
      _ ≤ (Real.log x) ^ (1 / (4 * r₁)) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have h2ll_le : 2 * (Real.log (Real.log x)) ^ B ≤ (Real.log x) ^ (1 / (2 * r₁)) := by
    have hsplit4 : (Real.log x) ^ (1 / (2 * r₁)) =
        (Real.log x) ^ (1 / (4 * r₁)) * (Real.log x) ^ (1 / (4 * r₁)) := by
      rw [← Real.rpow_add hlogx_pos]; congr 1; field_simp [hr₁.ne']; ring
    rw [hsplit4]
    calc 2 * (Real.log (Real.log x)) ^ B
        ≤ 2 * (C_ll * (Real.log x) ^ (1 / (4 * r₁))) := by gcongr
      _ = (2 * C_ll) * (Real.log x) ^ (1 / (4 * r₁)) := by ring
      _ ≤ (Real.log x) ^ (1 / (4 * r₁)) * (Real.log x) ^ (1 / (4 * r₁)) := by
          have : 2 * C_ll ≤ (Real.log x) ^ (1 / (4 * r₁)) := by linarith
          gcongr
  have hquot_ge4 : 4 ≤ (Real.log x) ^ (1 / r₁) / (Real.log (Real.log x)) ^ B := by
    have hsplit : (Real.log x) ^ (1 / r₁) =
        (Real.log x) ^ (1 / (2 * r₁)) * (Real.log x) ^ (1 / (2 * r₁)) := by
      rw [← Real.rpow_add hlogx_pos]; congr 1; field_simp [hr₁.ne']; ring
    rw [le_div_iff₀ (by positivity), hsplit]
    have h1_le : (2 : ℝ) ≤ (Real.log x) ^ (1 / (2 * r₁)) := by
      have : (1 : ℝ) ≤ (Real.log (Real.log x)) ^ B :=
        Real.one_le_rpow (by linarith) hB.le
      linarith
    calc 4 * (Real.log (Real.log x)) ^ B
        = 2 * (2 * (Real.log (Real.log x)) ^ B) := by ring
      _ ≤ 2 * (Real.log x) ^ (1 / (2 * r₁)) := by gcongr
      _ ≤ (Real.log x) ^ (1 / (2 * r₁)) * (Real.log x) ^ (1 / (2 * r₁)) := by gcongr
  have hhalf_le : (Real.log x) ^ (1 / (2 * r₁)) ≤
      (1 / 2) * ((Real.log x) ^ (1 / r₁) / (Real.log (Real.log x)) ^ B) := by
    have hsplit : (Real.log x) ^ (1 / r₁) =
        (Real.log x) ^ (1 / (2 * r₁)) * (Real.log x) ^ (1 / (2 * r₁)) := by
      rw [← Real.rpow_add hlogx_pos]; congr 1; field_simp [hr₁.ne']; ring
    rw [show (1 / 2) * ((Real.log x) ^ (1 / r₁) / (Real.log (Real.log x)) ^ B) =
      (Real.log x) ^ (1 / r₁) / (2 * (Real.log (Real.log x)) ^ B) by ring,
      le_div_iff₀ (by positivity), hsplit]
    gcongr
  set X₁ : ℝ := (Real.log (2 * x) / Real.log 2) ^ (1 / r₁)
  have hX₁_pos : 0 < X₁ := by
    dsimp [X₁]; exact Real.rpow_pos_of_pos (div_pos (Real.log_pos (by linarith)) hlog2_pos) _
  have hX₁_le : X₁ ≤ K_x * (Real.log x) ^ (1 / r₁) := by
    have hlog2x : Real.log (2 * x) ≤ 2 * Real.log x := by
      rw [Real.log_mul two_ne_zero (by linarith)]
      linarith [Real.log_le_log two_pos hx_ge2]
    dsimp [X₁, K_x]
    calc (Real.log (2 * x) / Real.log 2) ^ (1 / r₁)
        ≤ ((2 / Real.log 2) * Real.log x) ^ (1 / r₁) := by
          refine Real.rpow_le_rpow (div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le) ?_
            (by positivity)
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right hlog2x hlog2_pos.le
      _ = (2 / Real.log 2) ^ (1 / r₁) * (Real.log x) ^ (1 / r₁) :=
          Real.mul_rpow (by positivity) hlogx_pos.le
  set N₁ : ℕ := ⌊X₁⌋₊
  set S_f : Finset ℕ := (Finset.Icc 1 N₁).filter fun m : ℕ ↦
    ((2 : ℤ) ^ ⌊(m : ℝ) ^ r₁⌋₊ - f) % (d : ℤ) = 0
  set K₀ : ℕ := ⌊(Real.log x) ^ (1 / (2 * r₁))⌋₊ + 1
  set S'_f : Finset ℕ := S_f.filter fun m ↦ K₀ ≤ m
  have hS'_card_gt : (1 / 2) * ((Real.log x) ^ (1 / r₁) / (Real.log (Real.log x)) ^ B) <
      (S'_f.card : ℝ) := by
    have hsplit : S_f.card = S'_f.card + (S_f.filter fun m ↦ ¬ K₀ ≤ m).card := by
      have h := Finset.sum_filter_add_sum_filter_not S_f (fun m ↦ K₀ ≤ m) (fun _ ↦ (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
      exact h.symm
    have hlow_sub : (S_f.filter fun m ↦ ¬ K₀ ≤ m) ⊆ Finset.Icc 1 (K₀ - 1) := by
      intro m hm
      rw [Finset.mem_filter, not_le] at hm
      have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm.1).1).1
      exact Finset.mem_Icc.mpr ⟨hm1, by omega⟩
    have hlow_card : ((S_f.filter fun m ↦ ¬ K₀ ≤ m).card : ℝ) ≤ (Real.log x) ^ (1 / (2 * r₁)) := by
      calc ((S_f.filter fun m ↦ ¬ K₀ ≤ m).card : ℝ)
          ≤ ((Finset.Icc 1 (K₀ - 1)).card : ℝ) := by exact_mod_cast Finset.card_le_card hlow_sub
        _ = (⌊(Real.log x) ^ (1 / (2 * r₁))⌋₊ : ℝ) := by simp [K₀]
        _ ≤ (Real.log x) ^ (1 / (2 * r₁)) := Nat.floor_le (by positivity)
    have hSf_eq : (S_f.card : ℝ) = (twoPowRpowCongruenceCount d r₁ f x : ℝ) := rfl
    have hsplitR : (S_f.card : ℝ) = (S'_f.card : ℝ) + ((S_f.filter fun m ↦ ¬ K₀ ≤ m).card : ℝ) := by
      exact_mod_cast hsplit
    linarith
  set s : ℕ := S'_f.card
  have hs_ge2 : 2 ≤ s := by
    have hs_gt2 : (2 : ℝ) < (s : ℝ) := by dsimp [s]; linarith
    exact_mod_cast hs_gt2.le
  have hs_pos : 0 < s := by omega
  let e : Fin s ↪o ℕ := S'_f.orderEmbOfFin rfl
  let gap : ℕ → ℕ := fun i ↦
    if hi : i + 1 < s then e ⟨i + 1, hi⟩ - e ⟨i, by omega⟩ else 1
  have htel : ∀ (m : ℕ) (hm : m ≤ s - 1),
      (∑ i ∈ Finset.range m, gap i) + e ⟨0, hs_pos⟩ = e ⟨m, by omega⟩ := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_right_comm, ih (by omega)]
      dsimp [gap]
      have hmono : e ⟨m, by omega⟩ ≤ e ⟨m + 1, by omega⟩ :=
        e.monotone (Fin.mk_le_mk.mpr (Nat.le_succ m))
      split_ifs with hi <;> omega
  have hsum_gaps : (∑ i ∈ Finset.range (s - 1), gap i) ≤ N₁ := by
    have h1 := htel (s - 1) le_rfl
    have hmem : e ⟨s - 1, by omega⟩ ∈ S'_f := Finset.orderEmbOfFin_mem S'_f rfl _
    have hle_N₁ : e ⟨s - 1, by omega⟩ ≤ N₁ :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).1).2
    omega
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image (Finset.range (s - 1)) gap
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  rw [Finset.mem_range] at hi₀_mem
  set M : ℕ := gap i₀
  have hM_ge1 : 1 ≤ M := by
    dsimp [M, gap]
    have hlt : e ⟨i₀, by omega⟩ < e ⟨i₀ + 1, by omega⟩ :=
      e.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i₀))
    split_ifs with hi <;> omega
  have hM_mul_le : ((s - 1 : ℕ) : ℝ) * (M : ℝ) ≤ K_x * (Real.log x) ^ (1 / r₁) := by
    have hnat : (s - 1) * M ≤ N₁ := by
      calc (s - 1) * M = ∑ _i ∈ Finset.range (s - 1), M := by simp
        _ ≤ ∑ i ∈ Finset.range (s - 1), gap i :=
            Finset.sum_le_sum fun i hi ↦ hi₀_min i hi
        _ ≤ N₁ := hsum_gaps
    have hreal : ((s - 1 : ℕ) : ℝ) * (M : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hnat
    exact hreal.trans ((Nat.floor_le hX₁_pos.le).trans hX₁_le)
  have hs_sub1_ge : (1 / 4) * ((Real.log x) ^ (1 / r₁) / (Real.log (Real.log x)) ^ B) ≤
      ((s - 1 : ℕ) : ℝ) := by
    have hcast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ s by omega), Nat.cast_one]
    rw [hcast]
    dsimp [s] at hS'_card_gt
    linarith
  have hM_le : (M : ℝ) ≤ 4 * K_x * (Real.log (Real.log x)) ^ B := by
    have hq_pos : 0 < (Real.log x) ^ (1 / r₁) / (Real.log (Real.log x)) ^ B := by positivity
    have h1 : ((1 / 4) * ((Real.log x) ^ (1 / r₁) / (Real.log (Real.log x)) ^ B)) * (M : ℝ) ≤
        K_x * (Real.log x) ^ (1 / r₁) :=
      (mul_le_mul_of_nonneg_right hs_sub1_ge (Nat.cast_nonneg M)).trans hM_mul_le
    have h2 : (M : ℝ) * (Real.log x) ^ (1 / r₁) ≤
        (4 * K_x * (Real.log (Real.log x)) ^ B) * (Real.log x) ^ (1 / r₁) := by
      have h3 : ((Real.log x) ^ (1 / r₁) * (M : ℝ)) / (Real.log (Real.log x)) ^ B ≤
          4 * K_x * (Real.log x) ^ (1 / r₁) := by
        rw [← div_mul_eq_mul_div]; linarith
      have h4 := (div_le_iff₀ (by positivity : 0 < (Real.log (Real.log x)) ^ B)).mp h3
      calc (M : ℝ) * (Real.log x) ^ (1 / r₁)
          = (Real.log x) ^ (1 / r₁) * (M : ℝ) := mul_comm _ _
        _ ≤ 4 * K_x * (Real.log x) ^ (1 / r₁) * (Real.log (Real.log x)) ^ B := h4
        _ = (4 * K_x * (Real.log (Real.log x)) ^ B) * (Real.log x) ^ (1 / r₁) := by ring
    exact le_of_mul_le_mul_right h2 (by positivity)
  set a : ℕ := e ⟨i₀, by omega⟩
  set b : ℕ := e ⟨i₀ + 1, by omega⟩
  have ha_mem : a ∈ S_f := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S'_f rfl _)).1
  have hb_mem : b ∈ S_f := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S'_f rfl _)).1
  have hab_lt : a < b := e.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i₀))
  have hb_eq : b = a + M := by
    dsimp [a, b, M, gap]; split_ifs with h <;> omega
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha_mem).1).1
  have hb_le_N₁ : b ≤ N₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb_mem).1).2
  have hb_real_le : (b : ℝ) ≤ K_x * (Real.log x) ^ (1 / r₁) :=
    (Nat.cast_le.mpr hb_le_N₁).trans ((Nat.floor_le hX₁_pos.le).trans hX₁_le)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have hab_real_lt : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab_lt
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ t ^ r₁) hab_real_lt
    (fun t ht ↦ (Real.continuousAt_rpow_const t r₁
      (Or.inl (lt_of_lt_of_le ha_pos ht.1).ne')).continuousWithinAt)
    (fun t ht ↦ (Real.hasDerivAt_rpow_const
      (Or.inl (lt_of_lt_of_le ha_pos ht.1.le).ne')).differentiableAt.differentiableWithinAt)
  have hderiv_ξ : deriv (fun t : ℝ ↦ t ^ r₁) ξ = r₁ * ξ ^ (r₁ - 1) :=
    (Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le ha_pos hξ.1.le).ne')).deriv
  rw [hderiv_ξ] at hslope
  have hdiff_eq : (b : ℝ) ^ r₁ - (a : ℝ) ^ r₁ = r₁ * ξ ^ (r₁ - 1) * (M : ℝ) := by
    have hba : (b : ℝ) - (a : ℝ) = (M : ℝ) := by rw [hb_eq]; push_cast; ring
    rw [hba] at hslope
    exact ((eq_div_iff (by positivity : (M : ℝ) ≠ 0)).mp hslope).symm
  have hξ_ge1 : 1 ≤ ξ := (by exact_mod_cast ha1 : (1 : ℝ) ≤ (a : ℝ)).trans hξ.1.le
  have hdiff_ge1 : 1 ≤ (b : ℝ) ^ r₁ - (a : ℝ) ^ r₁ := by
    rw [hdiff_eq]
    have h1 : 1 ≤ ξ ^ (r₁ - 1) := Real.one_le_rpow hξ_ge1 (by linarith)
    have h2 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge1
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hr₁.le h1) h2
  have hfl_lt : ⌊(a : ℝ) ^ r₁⌋₊ < ⌊(b : ℝ) ^ r₁⌋₊ := by
    have h1 : (⌊(a : ℝ) ^ r₁⌋₊ + 1 : ℝ) ≤ (b : ℝ) ^ r₁ := by
      linarith [Nat.floor_le (by positivity : 0 ≤ (a : ℝ) ^ r₁)]
    exact Nat.lt_of_succ_le (Nat.le_floor (by exact_mod_cast h1))
  have hdvd_sub : d ∣ 2 ^ ⌊(b : ℝ) ^ r₁⌋₊ - 2 ^ ⌊(a : ℝ) ^ r₁⌋₊ := by
    have ha_cong := (Finset.mem_filter.mp ha_mem).2
    have hb_cong := (Finset.mem_filter.mp hb_mem).2
    rw [← Int.dvd_iff_emod_eq_zero] at ha_cong hb_cong
    have hsubZ : (d : ℤ) ∣ (2 : ℤ) ^ ⌊(b : ℝ) ^ r₁⌋₊ - (2 : ℤ) ^ ⌊(a : ℝ) ^ r₁⌋₊ := by
      have : ((2 : ℤ) ^ ⌊(b : ℝ) ^ r₁⌋₊ - f) - ((2 : ℤ) ^ ⌊(a : ℝ) ^ r₁⌋₊ - f) =
          (2 : ℤ) ^ ⌊(b : ℝ) ^ r₁⌋₊ - (2 : ℤ) ^ ⌊(a : ℝ) ^ r₁⌋₊ := by ring
      rw [← this]; exact dvd_sub hb_cong ha_cong
    have hle_pow : 2 ^ ⌊(a : ℝ) ^ r₁⌋₊ ≤ 2 ^ ⌊(b : ℝ) ^ r₁⌋₊ :=
      Nat.pow_le_pow_right (by decide) hfl_lt.le
    rw [← Int.natCast_dvd_natCast, Nat.cast_sub hle_pow, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat]
    exact hsubZ
  have hdvd_pow_sub : d ∣ 2 ^ (⌊(b : ℝ) ^ r₁⌋₊ - ⌊(a : ℝ) ^ r₁⌋₊) - 1 := by
    have hfac : 2 ^ ⌊(b : ℝ) ^ r₁⌋₊ - 2 ^ ⌊(a : ℝ) ^ r₁⌋₊ =
        2 ^ ⌊(a : ℝ) ^ r₁⌋₊ * (2 ^ (⌊(b : ℝ) ^ r₁⌋₊ - ⌊(a : ℝ) ^ r₁⌋₊) - 1) := by
      rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hfl_lt.le]
    rw [hfac] at hdvd_sub
    have hcop : Nat.Coprime d (2 ^ ⌊(a : ℝ) ^ r₁⌋₊) :=
      ((Nat.prime_two.coprime_iff_not_dvd).mpr hodd).symm.pow_right _
    exact hcop.dvd_of_dvd_mul_left hdvd_sub
  have hord_dvd : ordTwo d ∣ ⌊(b : ℝ) ^ r₁⌋₊ - ⌊(a : ℝ) ^ r₁⌋₊ := by
    have : NeZero d := ⟨by omega⟩
    rw [ordTwo_def, orderOf_dvd_iff_pow_eq_one]
    have h1 : 1 ≤ 2 ^ (⌊(b : ℝ) ^ r₁⌋₊ - ⌊(a : ℝ) ^ r₁⌋₊) := Nat.one_le_two_pow
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, sub_eq_zero] at hdvd_pow_sub
    exact hdvd_pow_sub
  have hord_le_diff : (ordTwo d : ℝ) ≤ (b : ℝ) ^ r₁ - (a : ℝ) ^ r₁ + 1 := by
    have hnat : ordTwo d ≤ ⌊(b : ℝ) ^ r₁⌋₊ - ⌊(a : ℝ) ^ r₁⌋₊ :=
      Nat.le_of_dvd (by omega) hord_dvd
    have hreal : (ordTwo d : ℝ) ≤ (⌊(b : ℝ) ^ r₁⌋₊ : ℝ) - (⌊(a : ℝ) ^ r₁⌋₊ : ℝ) := by
      have : ((ordTwo d + ⌊(a : ℝ) ^ r₁⌋₊ : ℕ) : ℝ) ≤ (⌊(b : ℝ) ^ r₁⌋₊ : ℝ) := by
        exact_mod_cast (show ordTwo d + ⌊(a : ℝ) ^ r₁⌋₊ ≤ ⌊(b : ℝ) ^ r₁⌋₊ by omega)
      push_cast at this; linarith
    have hfl_b : (⌊(b : ℝ) ^ r₁⌋₊ : ℝ) ≤ (b : ℝ) ^ r₁ := Nat.floor_le (by positivity)
    have hfl_a : (a : ℝ) ^ r₁ - 1 ≤ (⌊(a : ℝ) ^ r₁⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((a : ℝ) ^ r₁)]
    linarith
  have hdiff_le : (b : ℝ) ^ r₁ - (a : ℝ) ^ r₁ ≤
      (4 * r₁ * K_x ^ r₁) * ((Real.log x) ^ (1 - 1 / r₁) * (Real.log (Real.log x)) ^ B) := by
    rw [hdiff_eq]
    have hξ_pow : ξ ^ (r₁ - 1) ≤ (K_x * (Real.log x) ^ (1 / r₁)) ^ (r₁ - 1) :=
      Real.rpow_le_rpow (by positivity) (hξ.2.le.trans hb_real_le) (by linarith)
    have hK_pow : (K_x * (Real.log x) ^ (1 / r₁)) ^ (r₁ - 1) =
        K_x ^ (r₁ - 1) * (Real.log x) ^ (1 - 1 / r₁) := by
      rw [Real.mul_rpow hKx_pos.le (by positivity), ← Real.rpow_mul hlogx_pos.le]
      congr 2; field_simp [hr₁.ne']
    have hξ_pow' : ξ ^ (r₁ - 1) ≤ K_x ^ (r₁ - 1) * (Real.log x) ^ (1 - 1 / r₁) :=
      hξ_pow.trans_eq hK_pow
    have hK_comb : K_x ^ (r₁ - 1) * K_x = K_x ^ r₁ := by
      conv_lhs => rhs; rw [← Real.rpow_one K_x]
      rw [← Real.rpow_add hKx_pos, sub_add_cancel]
    calc r₁ * ξ ^ (r₁ - 1) * (M : ℝ)
        ≤ r₁ * (K_x ^ (r₁ - 1) * (Real.log x) ^ (1 - 1 / r₁)) *
            (4 * K_x * (Real.log (Real.log x)) ^ B) := by gcongr
      _ = (4 * r₁ * (K_x ^ (r₁ - 1) * K_x)) *
            ((Real.log x) ^ (1 - 1 / r₁) * (Real.log (Real.log x)) ^ B) := by ring
      _ = (4 * r₁ * K_x ^ r₁) *
            ((Real.log x) ^ (1 - 1 / r₁) * (Real.log (Real.log x)) ^ B) := by rw [hK_comb]
  have hll_ge1 : (1 : ℝ) ≤ Real.log (Real.log x) := by
    have hexp2 : Real.exp 2 ≤ Real.log x := by
      rw [← Real.log_exp (Real.exp 2)]
      exact Real.log_le_log (Real.exp_pos _) (hX₀_ge.trans hx)
    calc (1 : ℝ) ≤ 2 := one_le_two
      _ = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log (Real.log x) := Real.log_le_log (Real.exp_pos 2) hexp2
  have h1_le_rhs : (1 : ℝ) ≤ (Real.log x) ^ (1 - 1 / r₁) * (Real.log (Real.log x)) ^ B :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (by linarith) (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hr₁.le)))
      (Real.one_le_rpow hll_ge1 hB.le)
  calc (ordTwo d : ℝ)
      ≤ (b : ℝ) ^ r₁ - (a : ℝ) ^ r₁ + 1 := hord_le_diff
    _ ≤ (4 * r₁ * K_x ^ r₁) *
          ((Real.log x) ^ (1 - 1 / r₁) * (Real.log (Real.log x)) ^ B) +
          1 * ((Real.log x) ^ (1 - 1 / r₁) * (Real.log (Real.log x)) ^ B) :=
        add_le_add hdiff_le (by simpa using h1_le_rhs)
    _ = C_ord * ((Real.log x) ^ (1 - 1 / r₁) * (Real.log (Real.log x)) ^ B) := by
        rw [hCord_def]; ring

end LargeCountOrderBound

/-! ### 3. Main Non-Integer Weighted Sum Bound (Lemma 3.5) -/

section Lemma34

/-- **Weighted smooth squarefree congruence sum for non-integer exponents**
(Ding–Li, Lemma 3.5): for any $k > 0$ and non-integer $r_1 > 1$, there exist
constants $C > 0$ and $X_0 > 0$ such that for all $x \ge X_0$,
$$\sum_{\substack{d \ge 1,\ 2 \nmid d \\ P^+(d) \le \log x}}
  \frac{\mu(d)^2 k^{3\omega(d)}}{d}
  \max_{f} \#\bigl\{1 \le m_1 \le (\log(2x)/\log 2)^{1/r_1} :
    2^{\lfloor m_1^{r_1} \rfloor} \equiv f \pmod{d}\bigr\}
  \le C (\log x)^{1/r_1}.$$ -/
theorem sum_twoPowRpowCongruenceMax_le {k r₁ : ℝ} (hk : 0 < k)
    (hr₁ : 1 < r₁) (hr₁_not_nat : ∀ n : ℕ, r₁ ≠ (n : ℝ)) :
    ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      (∑ d ∈ oddSmoothSquarefree ⌊Real.log x⌋₊,
        (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
          (k ^ 3) ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
          (twoPowRpowCongruenceMax d r₁ x : ℝ)) ≤
        C * (Real.log x) ^ (1 / r₁) := by
  set B : ℝ := k ^ 3
  have hB : 0 < B := by positivity
  set q : ℕ := ⌊r₁⌋₊ + 1
  set Q : ℝ := (2 : ℝ) ^ q
  have hQ_ge1 : 1 ≤ Q := one_le_pow₀ one_le_two
  have h4Q_pos : 0 < 4 * Q - 2 := by linarith
  set κ : ℝ := 1 / (4 * Q - 2)
  set lam : ℝ := 1 - ((q : ℝ) + 1) / (4 * Q - 2)
  have hκ_pos : 0 < κ := div_pos zero_lt_one h4Q_pos
  have hq_le_Q : (q : ℝ) + 1 ≤ 2 * Q := by
    have h1 : (q + 1 : ℝ) ≤ 2 ^ (q + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := q + 1)).le
    dsimp [Q]; rw [pow_succ'] at h1; linarith
  have hlam_nn : 0 ≤ lam := by dsimp [lam]; rw [sub_nonneg, div_le_one h4Q_pos]; linarith
  have hfrac_lt1 : (r₁ * κ + lam) / (1 + κ) < 1 := by
    have h_num_lt1 : r₁ * κ + lam < 1 := by
      have hfloor_gt : r₁ - 1 < (⌊r₁⌋₊ : ℝ) := Nat.sub_one_lt_floor r₁
      have hq_gt : r₁ < (q : ℝ) := by dsimp [q]; push_cast; linarith
      have hid : r₁ * κ + lam = 1 - ((q : ℝ) + 1 - r₁) / (4 * Q - 2) := by
        dsimp [κ, lam]; ring
      rw [hid, sub_lt_self_iff]
      exact div_pos (by linarith) h4Q_pos
    rw [div_lt_one (by positivity)]
    linarith
  have hnum_lt_denom : r₁ * κ + lam < 1 + κ := (div_lt_one (by positivity)).mp hfrac_lt1
  set α_exp : ℝ := (r₁ * κ + lam) / (r₁ * (1 + κ))
  set β_exp : ℝ := κ / (1 + κ)
  have hα_lt : α_exp < 1 / r₁ := by
    dsimp [α_exp]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hβ_pos : 0 < β_exp := div_pos hκ_pos (by positivity)
  obtain ⟨C_ep, hCep_pos, h_ep⟩ := twoPowRpowCongruenceMax_le_of_aProcess q hr₁ hr₁_not_nat
  obtain ⟨C_mert, hCmert_pos, h_mert⟩ := prod_primesLE_one_add_div_le hB.le
  obtain ⟨C_ord₀, X₀, hCord₀_pos, hX₀_e2, h_ord₀⟩ :=
    ordTwo_le_of_twoPowRpowCongruenceCount_gt hk hr₁
  set C_ord : ℝ := max C_ord₀ ((2 / Real.log 2) ^ (1 / r₁))
  have hCord_ge1 : 1 ≤ C_ord := by
    refine le_trans ?_ (le_max_right _ _)
    refine Real.one_le_rpow ?_ (by positivity)
    rw [one_le_div (Real.log_pos one_lt_two)]
    exact Real.log_two_lt_d9.le.trans (by norm_num)
  have hCord_pos : 0 < C_ord := zero_lt_one.trans_le hCord_ge1
  have h_ord : ∀ (d : ℕ) (f : ℤ) (x : ℝ), 3 ≤ d → ¬ 2 ∣ d → X₀ ≤ x →
      (Real.log x) ^ (1 / r₁) / (Real.log (Real.log x)) ^ (k ^ 3) <
        (twoPowRpowCongruenceCount d r₁ f x : ℝ) →
      (ordTwo d : ℝ) ≤
        C_ord * ((Real.log x) ^ (1 - 1 / r₁) * (Real.log (Real.log x)) ^ (k ^ 3)) := by
    intro d f x hd3 hodd hx hf
    exact (h_ord₀ d f x hd3 hodd hx hf).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by
        have hlogx0 : 0 < Real.log x := by
          have h2e : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
          calc (0 : ℝ) < 2 := zero_lt_two
            _ ≤ Real.exp 2 := h2e
            _ = Real.log (Real.exp (Real.exp 2)) := (Real.log_exp _).symm
            _ ≤ Real.log x := Real.log_le_log (Real.exp_pos _) (hX₀_e2.trans hx)
        have hll0 : 0 < Real.log (Real.log x) := by
          refine Real.log_pos ?_
          have h2e : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
          calc (1 : ℝ) < 2 := one_lt_two
            _ ≤ Real.exp 2 := h2e
            _ = Real.log (Real.exp (Real.exp 2)) := (Real.log_exp _).symm
            _ ≤ Real.log x := Real.log_le_log (Real.exp_pos _) (hX₀_e2.trans hx)
        positivity))
  set C_ll3 : ℝ := ((B * (1 + 1 / r₁)) / (1 / r₁ ^ 2)) ^ (B * (1 + 1 / r₁))
  have hCll3_pos : 0 < C_ll3 := by dsimp [C_ll3]; positivity
  set S₁_sum : ℝ := ∑' d : ℕ, erdosTuranOrderTerm B 1 d
  set S₂_sum : ℝ := ∑' d : ℕ, erdosTuranOrderTerm B β_exp d
  have hS₁_nn : 0 ≤ S₁_sum := tsum_erdosTuranOrderTerm_nonneg hB zero_lt_one
  have hS₂_nn : 0 ≤ S₂_sum := tsum_erdosTuranOrderTerm_nonneg hB hβ_pos
  obtain ⟨C_tot, hCtot_def⟩ : ∃ C_tot : ℝ,
      C_tot = C_mert + C_ep * (S₁_sum + S₂_sum + C_ord ^ (1 / r₁) * C_mert * C_ll3) := ⟨_, rfl⟩
  have hX₀_ge2 : 2 ≤ X₀ := by
    have h2_e : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have he_ee : Real.exp 2 ≤ Real.exp (Real.exp 2) := Real.exp_le_exp.mpr h2_e
    linarith
  refine ⟨C_tot, X₀, by rw [hCtot_def]; positivity, hX₀_ge2, fun x hx ↦ ?_⟩
  have hx_e2 : Real.exp (Real.exp 2) ≤ x := hX₀_e2.trans hx
  have h2_e : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hexp2_le_logx : Real.exp 2 ≤ Real.log x := by
    rw [← Real.log_exp (Real.exp 2)]
    exact Real.log_le_log (Real.exp_pos _) hx_e2
  have hlogx_ge2 : (2 : ℝ) ≤ Real.log x := h2_e.trans hexp2_le_logx
  have hlogx_pos : 0 < Real.log x := by linarith
  have hloglogx_ge2 : (2 : ℝ) ≤ Real.log (Real.log x) := by
    rw [← Real.log_exp 2]
    exact Real.log_le_log (Real.exp_pos 2) hexp2_le_logx
  have hloglogx_pos : 0 < Real.log (Real.log x) := by linarith
  set y : ℕ := ⌊Real.log x⌋₊
  set D_all := oddSmoothSquarefree y
  have hprod_erase_le :
      (∑ d ∈ D_all, ((ArithmeticFunction.moebius d : ℝ) ^ 2 *
        B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) ≤
        C_mert * (Real.log (Real.log x)) ^ B := by
    rw [sum_oddSmoothSquarefree_eq_prod]
    calc ∏ p ∈ (Nat.primesLE y).erase 2, (1 + B / (p : ℝ))
        ≤ ∏ p ∈ Nat.primesLE y, (1 + B / (p : ℝ)) := by
          by_cases h2 : 2 ∈ Nat.primesLE y
          · rw [← Finset.mul_prod_erase (Nat.primesLE y) _ h2]
            exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ by positivity)
              (by linarith [show 0 ≤ B / (2 : ℝ) by positivity])
          · rw [Finset.erase_eq_of_notMem h2]
      _ ≤ C_mert * (Real.log (Real.log x)) ^ B := h_mert x hx_e2
  let isSmall : ℕ → Prop := fun d ↦
    (twoPowRpowCongruenceMax d r₁ x : ℝ) ≤
      (Real.log x) ^ (1 / r₁) / (Real.log (Real.log x)) ^ B
  let D_small := D_all.filter isSmall
  let D_large := D_all.filter fun d ↦ ¬ isSmall d
  have hpart_D :
      (∑ d ∈ D_all, (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
        B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
        (twoPowRpowCongruenceMax d r₁ x : ℝ)) =
      (∑ d ∈ D_small, (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
        B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
        (twoPowRpowCongruenceMax d r₁ x : ℝ)) +
      (∑ d ∈ D_large, (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
        B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
        (twoPowRpowCongruenceMax d r₁ x : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not D_all isSmall _).symm
  have hsmall_bound :
      (∑ d ∈ D_small, (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
        B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
        (twoPowRpowCongruenceMax d r₁ x : ℝ)) ≤
        C_mert * (Real.log x) ^ (1 / r₁) := by
    calc (∑ d ∈ D_small, (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
          B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
          (twoPowRpowCongruenceMax d r₁ x : ℝ))
        ≤ ∑ d ∈ D_small, (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
            B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
            ((Real.log x) ^ (1 / r₁) / (Real.log (Real.log x)) ^ B) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hd).2 (by positivity)
      _ = (∑ d ∈ D_small, ((ArithmeticFunction.moebius d : ℝ) ^ 2 *
            B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
            ((Real.log x) ^ (1 / r₁) / (Real.log (Real.log x)) ^ B) := by rw [Finset.sum_mul]
      _ ≤ (∑ d ∈ D_all, ((ArithmeticFunction.moebius d : ℝ) ^ 2 *
            B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
            ((Real.log x) ^ (1 / r₁) / (Real.log (Real.log x)) ^ B) := by
          gcongr
          exact Finset.filter_subset _ _
      _ ≤ (C_mert * (Real.log (Real.log x)) ^ B) *
            ((Real.log x) ^ (1 / r₁) / (Real.log (Real.log x)) ^ B) := by gcongr
      _ = C_mert * (Real.log x) ^ (1 / r₁) := by
          have : (Real.log (Real.log x)) ^ B ≠ 0 := (Real.rpow_pos_of_pos hloglogx_pos _).ne'
          field_simp
  have hord_large : ∀ d ∈ D_large,
      (ordTwo d : ℝ) ≤ C_ord * ((Real.log x) ^ (1 - 1 / r₁) * (Real.log (Real.log x)) ^ B) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hd_all, hnot⟩
    dsimp [isSmall] at hnot; push Not at hnot
    rcases mem_oddSmoothSquarefree_iff.mp hd_all with ⟨hd1, hodd, _, _⟩
    rcases eq_or_lt_of_le hd1 with rfl | hd_gt1
    · simp only [ordTwo_one, Nat.cast_one]
      have h1 : (1 : ℝ) ≤ (Real.log x) ^ (1 - 1 / r₁) :=
        Real.one_le_rpow (by linarith) (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hr₁.le))
      have h2 : (1 : ℝ) ≤ (Real.log (Real.log x)) ^ B :=
        Real.one_le_rpow (by linarith) hB.le
      have h3 : (1 : ℝ) ≤ (Real.log x) ^ (1 - 1 / r₁) * (Real.log (Real.log x)) ^ B :=
        one_le_mul_of_one_le_of_one_le h1 h2
      nlinarith [hCord_ge1]
    · have hd3 : 3 ≤ d := by
        have : d ≠ 2 := fun h2 ↦ hodd (h2 ▸ dvd_rfl)
        omega
      obtain ⟨f, _, hsup_eq⟩ := Finset.exists_mem_eq_sup (Finset.range d)
        (Finset.nonempty_range_iff.mpr (by omega))
        (fun f ↦ twoPowRpowCongruenceCount d r₁ (f : ℤ) x)
      rw [twoPowRpowCongruenceMax_def, hsup_eq] at hnot
      exact h_ord d (f : ℤ) x hd3 hodd hx hnot
  have hS₁_le :
      (∑ d ∈ D_large, (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
        B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
        ((Real.log x) ^ (1 / r₁) / (ordTwo d : ℝ))) ≤
        S₁_sum * (Real.log x) ^ (1 / r₁) := by
    have hterm : ∀ d ∈ D_large,
        (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
          B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
          ((Real.log x) ^ (1 / r₁) / (ordTwo d : ℝ)) =
        erdosTuranOrderTerm B 1 d * (Real.log x) ^ (1 / r₁) := by
      intro d hd
      rcases mem_oddSmoothSquarefree_iff.mp (Finset.mem_filter.mp hd).1 with ⟨hd1, hodd, _, _⟩
      rw [erdosTuranOrderTerm_def, ite_eq_left ⟨hd1, hodd⟩, Real.rpow_one]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      ((summable_erdosTuranOrderTerm hB zero_lt_one).sum_le_tsum D_large
        fun _ _ ↦ erdosTuranOrderTerm_nonneg hB.le 1 _)
      (by positivity)
  have hS₂_le :
      (∑ d ∈ D_large, (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
        B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
        ((Real.log x) ^ α_exp * (ordTwo d : ℝ) ^ (-β_exp))) ≤
        S₂_sum * (Real.log x) ^ (1 / r₁) := by
    have hterm : ∀ d ∈ D_large,
        (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
          B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
          ((Real.log x) ^ α_exp * (ordTwo d : ℝ) ^ (-β_exp)) =
        erdosTuranOrderTerm B β_exp d * (Real.log x) ^ α_exp := by
      intro d hd
      rcases mem_oddSmoothSquarefree_iff.mp (Finset.mem_filter.mp hd).1 with ⟨hd1, hodd, _, _⟩
      rw [erdosTuranOrderTerm_def, ite_eq_left ⟨hd1, hodd⟩,
        Real.rpow_neg (Nat.cast_nonneg (ordTwo d)), div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hα_pow : (Real.log x) ^ α_exp ≤ (Real.log x) ^ (1 / r₁) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hα_lt.le
    exact mul_le_mul ((summable_erdosTuranOrderTerm hB hβ_pos).sum_le_tsum D_large
        fun _ _ ↦ erdosTuranOrderTerm_nonneg hB.le β_exp _)
      hα_pow (Real.rpow_nonneg hlogx_pos.le _) hS₂_nn
  have hS₃_le :
      (∑ d ∈ D_large, (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
        B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
        (ordTwo d : ℝ) ^ (1 / r₁)) ≤
        (C_ord ^ (1 / r₁) * C_mert * C_ll3) * (Real.log x) ^ (1 / r₁) := by
    set U : ℝ := C_ord * ((Real.log x) ^ (1 - 1 / r₁) * (Real.log (Real.log x)) ^ B)
    have hterm : ∀ d ∈ D_large,
        (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
          B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
          (ordTwo d : ℝ) ^ (1 / r₁) ≤
        (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
          B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) * U ^ (1 / r₁) := by
      intro d hd
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (hord_large d hd) (by positivity)) (by positivity)
    have hU_rpow : U ^ (1 / r₁) =
        C_ord ^ (1 / r₁) * ((Real.log x) ^ (1 / r₁ - 1 / r₁ ^ 2) *
          (Real.log (Real.log x)) ^ (B * (1 / r₁))) := by
      dsimp [U]
      rw [Real.mul_rpow hCord_pos.le (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hlogx_pos.le, ← Real.rpow_mul hloglogx_pos.le]
      congr 3; field_simp [hr₁.ne']
    have hll_comb : (Real.log (Real.log x)) ^ B * (Real.log (Real.log x)) ^ (B * (1 / r₁)) ≤
        C_ll3 * (Real.log x) ^ (1 / r₁ ^ 2) := by
      rw [← Real.rpow_add hloglogx_pos, show B + B * (1 / r₁) = B * (1 + 1 / r₁) by ring]
      exact log_rpow_le_const_mul_rpow (by linarith) (by positivity) (by positivity)
    calc (∑ d ∈ D_large, (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
          B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
          (ordTwo d : ℝ) ^ (1 / r₁))
        ≤ (∑ d ∈ D_large, ((ArithmeticFunction.moebius d : ℝ) ^ 2 *
            B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) * U ^ (1 / r₁) := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
      _ ≤ (∑ d ∈ D_all, ((ArithmeticFunction.moebius d : ℝ) ^ 2 *
            B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) * U ^ (1 / r₁) := by
          gcongr
          exact Finset.filter_subset _ _
      _ ≤ (C_mert * (Real.log (Real.log x)) ^ B) * U ^ (1 / r₁) := by gcongr
      _ = C_ord ^ (1 / r₁) * C_mert *
            ((Real.log x) ^ (1 / r₁ - 1 / r₁ ^ 2) *
              ((Real.log (Real.log x)) ^ B * (Real.log (Real.log x)) ^ (B * (1 / r₁)))) := by
          rw [hU_rpow]; ring
      _ ≤ C_ord ^ (1 / r₁) * C_mert *
            ((Real.log x) ^ (1 / r₁ - 1 / r₁ ^ 2) * (C_ll3 * (Real.log x) ^ (1 / r₁ ^ 2))) := by
          gcongr
      _ = (C_ord ^ (1 / r₁) * C_mert * C_ll3) *
            ((Real.log x) ^ (1 / r₁ - 1 / r₁ ^ 2) * (Real.log x) ^ (1 / r₁ ^ 2)) := by ring
      _ = (C_ord ^ (1 / r₁) * C_mert * C_ll3) * (Real.log x) ^ (1 / r₁) := by
          rw [← Real.rpow_add hlogx_pos, sub_add_cancel]
  have hlarge_bound :
      (∑ d ∈ D_large, (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
        B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
        (twoPowRpowCongruenceMax d r₁ x : ℝ)) ≤
        (C_ep * (S₁_sum + S₂_sum + C_ord ^ (1 / r₁) * C_mert * C_ll3)) *
          (Real.log x) ^ (1 / r₁) := by
    calc (∑ d ∈ D_large, (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
          B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
          (twoPowRpowCongruenceMax d r₁ x : ℝ))
        ≤ ∑ d ∈ D_large, (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
            B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
            (C_ep * ((Real.log x) ^ (1 / r₁) / (ordTwo d : ℝ) +
              (Real.log x) ^ α_exp * (ordTwo d : ℝ) ^ (-β_exp) +
              (ordTwo d : ℝ) ^ (1 / r₁))) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          rcases mem_oddSmoothSquarefree_iff.mp (Finset.mem_filter.mp hd).1 with ⟨hd1, hodd, _, _⟩
          exact mul_le_mul_of_nonneg_left (h_ep d hd1 hodd x (by linarith)) (by positivity)
      _ = C_ep * ((∑ d ∈ D_large, (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
              B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
              ((Real.log x) ^ (1 / r₁) / (ordTwo d : ℝ))) +
            (∑ d ∈ D_large, (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
              B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
              ((Real.log x) ^ α_exp * (ordTwo d : ℝ) ^ (-β_exp))) +
            (∑ d ∈ D_large, (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
              B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
              (ordTwo d : ℝ) ^ (1 / r₁))) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ C_ep * (S₁_sum * (Real.log x) ^ (1 / r₁) + S₂_sum * (Real.log x) ^ (1 / r₁) +
            (C_ord ^ (1 / r₁) * C_mert * C_ll3) * (Real.log x) ^ (1 / r₁)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (add_le_add hS₁_le hS₂_le) hS₃_le) hCep_pos.le
      _ = (C_ep * (S₁_sum + S₂_sum + C_ord ^ (1 / r₁) * C_mert * C_ll3)) *
            (Real.log x) ^ (1 / r₁) := by ring
  calc (∑ d ∈ D_all, (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
        B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
        (twoPowRpowCongruenceMax d r₁ x : ℝ))
      = (∑ d ∈ D_small, (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
          B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
          (twoPowRpowCongruenceMax d r₁ x : ℝ)) +
        (∑ d ∈ D_large, (((ArithmeticFunction.moebius d : ℝ) ^ 2 *
          B ^ ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
          (twoPowRpowCongruenceMax d r₁ x : ℝ)) := hpart_D
    _ ≤ C_mert * (Real.log x) ^ (1 / r₁) +
          (C_ep * (S₁_sum + S₂_sum + C_ord ^ (1 / r₁) * C_mert * C_ll3)) *
            (Real.log x) ^ (1 / r₁) := add_le_add hsmall_bound hlarge_bound
    _ = C_tot * (Real.log x) ^ (1 / r₁) := by rw [hCtot_def]; ring

end Lemma34

end Papers.arxiv_2606_06118
