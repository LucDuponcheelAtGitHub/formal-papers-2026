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
public import PaperLib.NumberTheory.Sieve.LinearFormSieve
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.NumberTheory.Sieve.PrimeModulusEquidistribution
import Papers.arxiv_2606_06118.MultiDivisor
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Chebyshev

/-!
# Halberstam–Richert Selberg Upper-Bound Sieve for Linear Forms

Formalization of Lemma 3.2 (`Ding-Li.tex:331-345`, Halberstam–Richert Theorem 2.4) from Yuchen
Ding and Liangxun Li, *On a conjecture on Romanoff type sumsets* (`arXiv:2606.06118v2`).

## Main declarations

- `Papers.arxiv_2606_06118.primeLinearFormsCount_le_eulerProd_mul_div_log`: Halberstam–Richert
  Selberg upper bound for $g$ linear forms $q_i p + b_i \in \mathbb{P}$ (Ding–Li, Lemma 3.2).
- `Papers.arxiv_2606_06118.not_primeLinearFormsCount_le_eulerProd_of_b_eq_zero`: counterexample
  showing the non-degeneracy hypothesis $b_i \neq 0$ is necessary.

## Source correspondence

- `Ding-Li.tex`:
  - Lemma 3.2 (`Ding-Li.tex:331-345`):
    `primeLinearFormsCount_le_eulerProd_mul_div_log`.

## Formalization Notes

- **Non-degeneracy $b_i \neq 0$ in Lemma 3.2**: The preprint statement (citing Halberstam–Richert,
  Theorem 2.4) writes $\prod_{p \mid b_1 \cdots b_g} (1 - 1/p)^{-1}$ without explicitly stating
  $b_i \neq 0$. Without $b_i \neq 0$, Mathlib's totalized `Nat.primeFactors 0 = ∅` collapses this
  product to $1$, making the bound false (e.g., at $g = 1, q_0 = 1, b_0 = 0$, where $E = 1 \neq 0$,
  the left-hand side is $\pi(y) \gg y / \log y$ whereas the right-hand side is $C y / (\log y)^2$;
  see `not_primeLinearFormsCount_le_eulerProd_of_b_eq_zero`). Conversely, no coprimality condition
  $\gcd(q_i, b_i) = 1$ is needed: if $\gcd(q_i, b_i) > 1$ for some $i$, then at most one prime
  $p$ can make $q_i p + b_i$ prime, and the bound holds unconditionally.
-/

public section

namespace Papers.arxiv_2606_06118

open Finset

section LinearFormSieveBound

private lemma div_totient_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) / (n.totient : ℝ) = ∏ p ∈ n.primeFactors, ((1 : ℝ) - 1 / (p : ℝ))⁻¹ := by
  have htot : (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, ((1 : ℝ) - 1 / (p : ℝ)) := by
    simpa [one_div] using congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors n)
  have htot_pos : (0 : ℝ) < (n.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hprod_ne : (∏ p ∈ n.primeFactors, ((1 : ℝ) - 1 / (p : ℝ))) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at htot; exact htot_pos.ne' htot
  rw [Finset.prod_inv_distrib, inv_eq_one_div, div_eq_div_iff htot_pos.ne' hprod_ne,
    htot, one_mul, mul_comm]

private lemma prime_le_of_dvd_factorial {p : ℕ} (hp : p.Prime) :
    ∀ {n : ℕ}, p ∣ n.factorial → p ≤ n
  | 0, hd => absurd (Nat.dvd_one.mp hd) hp.ne_one
  | n + 1, hd => by
    rcases hp.dvd_mul.mp hd with h1 | h2
    · exact Nat.le_of_dvd (Nat.succ_pos n) h1
    · exact (prime_le_of_dvd_factorial hp h2).trans (Nat.le_succ n)

private lemma linearFormSolutionCount_cons_prime_bounds {g : ℕ} {q b : Fin g → ℤ}
    (hcop : ∀ i : Fin g, IsCoprime (q i) (b i)) {p : ℕ} (hp : p.Prime) :
    1 ≤ Int.linearFormSolutionCount (g + 1) (Fin.cons 1 q) (Fin.cons 0 b) p ∧
      Int.linearFormSolutionCount (g + 1) (Fin.cons 1 q) (Fin.cons 0 b) p ≤ g + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Int.linearFormSolutionCount_eq_card_zmod]
  let S := Finset.univ.filter fun x : ZMod p ↦
    ∏ i : Fin (g + 1), (((Fin.cons 1 q : Fin (g + 1) → ℤ) i : ZMod p) * x +
      ((Fin.cons 0 b : Fin (g + 1) → ℤ) i : ZMod p)) = 0
  have h0_mem : (0 : ZMod p) ∈ S := by
    simp [S, Fin.prod_univ_succ]
  have hsub : S ⊆ insert (0 : ZMod p)
      (Finset.univ.image fun i : Fin g ↦ -(b i : ZMod p) * (q i : ZMod p)⁻¹) := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, Int.cast_one, one_mul, Int.cast_zero, add_zero,
      mul_eq_zero, Finset.prod_eq_zero_iff] at hx
    by_cases hx0 : x = 0
    · exact Finset.mem_insert.mpr (Or.inl hx0)
    · apply Finset.mem_insert_of_mem
      rcases hx.resolve_left hx0 with ⟨i, hi⟩
      have hqi : (q i : ZMod p) ≠ 0 := by
        intro hq0
        have hdvd_q : (p : ℤ) ∣ q i := (ZMod.intCast_zmod_eq_zero_iff_dvd (q i) p).mp hq0
        rw [hq0, zero_mul, zero_add] at hi
        have hdvd_b : (p : ℤ) ∣ b i := (ZMod.intCast_zmod_eq_zero_iff_dvd (b i) p).mp hi
        have hu : IsUnit (p : ℤ) := (hcop i).isUnit_of_dvd' hdvd_q hdvd_b
        rcases Int.isUnit_iff.mp hu with h1 | hm1 <;> exact hp.ne_one (by omega)
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
      have hqx : (q i : ZMod p) * x = -(b i : ZMod p) := eq_neg_of_add_eq_zero_left hi
      calc -(b i : ZMod p) * (q i : ZMod p)⁻¹
          = ((q i : ZMod p) * x) * (q i : ZMod p)⁻¹ := by rw [hqx]
        _ = (q i : ZMod p)⁻¹ * ((q i : ZMod p) * x) := mul_comm _ _
        _ = x := inv_mul_cancel_left₀ hqi x
  refine ⟨Finset.one_le_card.mpr ⟨0, h0_mem⟩, ?_⟩
  calc S.card
      ≤ (insert (0 : ZMod p)
          (Finset.univ.image fun i : Fin g ↦ -(b i : ZMod p) * (q i : ZMod p)⁻¹)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ.image fun i : Fin g ↦ -(b i : ZMod p) * (q i : ZMod p)⁻¹).card + 1 :=
        Finset.card_insert_le _ _
    _ ≤ g + 1 := Nat.add_le_add_right
        ((Finset.card_image_le).trans_eq (Finset.card_fin g)) 1

private lemma linearFormSolutionCount_cons_prime_of_dvd_prod_b {g : ℕ} {q b : Fin g → ℤ}
    {p : ℕ} (hp : p.Prime) (hpb : (p : ℤ) ∣ ∏ i : Fin g, b i) :
    Int.linearFormSolutionCount (g + 1) (Fin.cons 1 q) (Fin.cons 0 b) p =
      Int.linearFormSolutionCount g q b p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Int.linearFormSolutionCount_eq_card_zmod, Int.linearFormSolutionCount_eq_card_zmod]
  congr 1; ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ, Int.cast_one, one_mul, Int.cast_zero, add_zero, mul_eq_zero]
  refine ⟨?_, fun h ↦ Or.inr h⟩
  rintro (rfl | h)
  · have h0 : ((∏ i : Fin g, b i : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpb
    simpa [mul_zero, zero_add] using h0
  · exact h

private lemma linearFormSolutionCount_cons_prime_of_not_dvd_prod_b {g : ℕ} {q b : Fin g → ℤ}
    {p : ℕ} (hp : p.Prime) (hpb : ¬ (p : ℤ) ∣ ∏ i : Fin g, b i) :
    Int.linearFormSolutionCount (g + 1) (Fin.cons 1 q) (Fin.cons 0 b) p =
      Int.linearFormSolutionCount g q b p + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Int.linearFormSolutionCount_eq_card_zmod, Int.linearFormSolutionCount_eq_card_zmod]
  have hset : (Finset.univ.filter fun x : ZMod p ↦
      ∏ i : Fin (g + 1), (((Fin.cons 1 q : Fin (g + 1) → ℤ) i : ZMod p) * x +
        ((Fin.cons 0 b : Fin (g + 1) → ℤ) i : ZMod p)) = 0) =
      insert (0 : ZMod p) (Finset.univ.filter fun x : ZMod p ↦
        ∏ i : Fin g, ((q i : ZMod p) * x + (b i : ZMod p)) = 0) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, Int.cast_one, one_mul, Int.cast_zero, add_zero,
      mul_eq_zero, Finset.mem_insert]
  have h0_notMem : (0 : ZMod p) ∉ Finset.univ.filter fun x : ZMod p ↦
      ∏ i : Fin g, ((q i : ZMod p) * x + (b i : ZMod p)) = 0 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_zero, zero_add]
    intro h0
    apply hpb
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using h0
  rw [hset, Finset.card_insert_of_notMem h0_notMem]

private lemma linearFormSolutionCount_prime_of_not_dvd_disc {g : ℕ} {q b : Fin g → ℤ}
    {p : ℕ} (hp : p.Prime) (hpE : ¬ (p : ℤ) ∣ Int.linearFormDiscriminant g q b) :
    Int.linearFormSolutionCount g q b p = g := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Int.linearFormSolutionCount_eq_card_zmod]
  have hnot_dvd_q : ∀ i : Fin g, (q i : ZMod p) ≠ 0 := by
    intro i h0
    have hdvd : (p : ℤ) ∣ q i := (ZMod.intCast_zmod_eq_zero_iff_dvd (q i) p).mp h0
    apply hpE
    rw [Int.linearFormDiscriminant_def]
    exact hdvd.trans (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem q (Finset.mem_univ i)) _)
  have hnot_dvd_det : ∀ h s : Fin g, h < s →
      (q h : ZMod p) * (b s : ZMod p) - (q s : ZMod p) * (b h : ZMod p) ≠ 0 := by
    intro h s hhs h0
    have hdetZ : (p : ℤ) ∣ q h * b s - q s * b h := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact h0
    apply hpE
    rw [Int.linearFormDiscriminant_def]
    exact hdetZ.trans (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem
        (fun p : {p : Fin g × Fin g // p.1 < p.2} ↦ q p.1.1 * b p.1.2 - q p.1.2 * b p.1.1)
        (Finset.mem_univ ⟨(h, s), hhs⟩)) _)
  let root : Fin g → ZMod p := fun i ↦ -(b i : ZMod p) * (q i : ZMod p)⁻¹
  have hroot_inj : Function.Injective root := by
    intro h s heq
    by_contra hne
    have hq_h := hnot_dvd_q h
    have hq_s := hnot_dvd_q s
    have hcross : (q h : ZMod p) * (b s : ZMod p) - (q s : ZMod p) * (b h : ZMod p) = 0 := by
      have hmul : (q h : ZMod p) * (q s : ZMod p) * root h =
          (q h : ZMod p) * (q s : ZMod p) * root s := by rw [heq]
      dsimp [root] at hmul
      have h1 : (q h : ZMod p) * (q s : ZMod p) * (-(b h : ZMod p) * (q h : ZMod p)⁻¹) =
          -(q s : ZMod p) * (b h : ZMod p) := by
        calc (q h : ZMod p) * (q s : ZMod p) * (-(b h : ZMod p) * (q h : ZMod p)⁻¹)
            = ((q h : ZMod p) * (q h : ZMod p)⁻¹) * (-(q s : ZMod p) * (b h : ZMod p)) := by ring
          _ = -(q s : ZMod p) * (b h : ZMod p) := by rw [mul_inv_cancel₀ hq_h, one_mul]
      have h2 : (q h : ZMod p) * (q s : ZMod p) * (-(b s : ZMod p) * (q s : ZMod p)⁻¹) =
          -(q h : ZMod p) * (b s : ZMod p) := by
        calc (q h : ZMod p) * (q s : ZMod p) * (-(b s : ZMod p) * (q s : ZMod p)⁻¹)
            = ((q s : ZMod p) * (q s : ZMod p)⁻¹) * (-(q h : ZMod p) * (b s : ZMod p)) := by ring
          _ = -(q h : ZMod p) * (b s : ZMod p) := by rw [mul_inv_cancel₀ hq_s, one_mul]
      rw [h1, h2] at hmul
      linear_combination hmul
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hnot_dvd_det h s hlt hcross
    · exact hnot_dvd_det s h hgt (by linear_combination -hcross)
  have hset : (Finset.univ.filter fun x : ZMod p ↦
      ∏ i : Fin g, ((q i : ZMod p) * x + (b i : ZMod p)) = 0) =
      Finset.univ.image root := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.prod_eq_zero_iff,
      Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hxi⟩
      refine ⟨i, ?_⟩
      dsimp [root]
      have hqi := hnot_dvd_q i
      calc -(b i : ZMod p) * (q i : ZMod p)⁻¹
          = -((q i : ZMod p)⁻¹ * ((q i : ZMod p) * x + (b i : ZMod p)) - x) := by
            rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hqi, one_mul]; ring
        _ = x := by rw [hxi, mul_zero, zero_sub, neg_neg]
    · rintro ⟨i, hri⟩
      refine ⟨i, ?_⟩
      rw [← hri]; dsimp [root]
      have hqi := hnot_dvd_q i
      calc (q i : ZMod p) * (-(b i : ZMod p) * (q i : ZMod p)⁻¹) + (b i : ZMod p)
          = -((b i : ZMod p) * ((q i : ZMod p) * (q i : ZMod p)⁻¹)) + (b i : ZMod p) := by ring
        _ = 0 := by rw [mul_inv_cancel₀ hqi, mul_one, neg_add_cancel]
  rw [hset, Finset.card_image_of_injective _ hroot_inj, Finset.card_univ, Fintype.card_fin]

private lemma linearFormSolutionCount_cons_prime_eq {g : ℕ} {q b : Fin g → ℤ}
    {p : ℕ} (hp : p.Prime)
    (hpE : ¬ p ∣ (Int.primeLinearFormDiscriminant g q b).natAbs) :
    Int.linearFormSolutionCount (g + 1) (Fin.cons 1 q) (Fin.cons 0 b) p = g + 1 := by
  have hnot_b : ¬ (p : ℤ) ∣ ∏ i : Fin g, b i := by
    intro hd
    apply hpE
    apply Int.natCast_dvd.mp
    rw [Int.primeLinearFormDiscriminant_eq_prod_mul]
    exact dvd_mul_of_dvd_left hd _
  have hnot_E : ¬ (p : ℤ) ∣ Int.linearFormDiscriminant g q b := by
    intro hd
    apply hpE
    apply Int.natCast_dvd.mp
    rw [Int.primeLinearFormDiscriminant_eq_prod_mul]
    exact dvd_mul_of_dvd_right hd _
  rw [linearFormSolutionCount_cons_prime_of_not_dvd_prod_b hp hnot_b,
    linearFormSolutionCount_prime_of_not_dvd_disc hp hnot_E]

private lemma sum_range_multWeight_prime_pow_le (γ : ℕ → ℕ) {p : ℕ} (hp : p.Prime) (N : ℕ) :
    (∑ e ∈ Finset.range (N + 1), (multWeight γ (p ^ e) : ℝ) / ((p : ℝ) ^ e)) ≤
      ((1 : ℝ) - 1 / (p : ℝ)) ^ (-(γ p : ℤ)) := by
  rcases eq_or_ne (γ p) 0 with hγ0 | hγ_ne0
  · have hterm : ∀ e ∈ Finset.range (N + 1),
        (multWeight γ (p ^ e) : ℝ) / ((p : ℝ) ^ e) = if e = 0 then (1 : ℝ) else 0 := by
      intro e _
      rw [multWeight_prime_pow γ hp e]
      split_ifs with he0
      · subst he0; simp
      · simp [hγ0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hγ0]
  · obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hγ_ne0)
    have hγ1 : 1 ≤ γ p := by omega
    let S_p : Finset ℕ := {p}
    have hsub : (Finset.range (N + 1)).image (fun e : ℕ ↦ p ^ e) ⊆
        (Finset.Icc 1 (p ^ N)).filter (fun m : ℕ ↦ m.primeFactors ⊆ S_p) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨e, he, rfl⟩
      have he_le : e ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.one_le_pow e p hp.pos, Nat.pow_le_pow_right hp.pos he_le⟩, ?_⟩
      rcases eq_or_ne e 0 with rfl | he0
      · simp [S_p]
      · simp [S_p, Nat.primeFactors_pow p he0, Nat.Prime.primeFactors hp]
    have hinj : Set.InjOn (fun e : ℕ ↦ p ^ e) (Finset.range (N + 1)) :=
      fun _ _ _ _ h ↦ Nat.pow_right_injective hp.two_le h
    have hsum_eq : (∑ e ∈ Finset.range (N + 1), (multWeight γ (p ^ e) : ℝ) / ((p : ℝ) ^ e)) =
        ∑ m ∈ (Finset.range (N + 1)).image (fun e : ℕ ↦ p ^ e),
          (multiDivisorCount (u + 1) m : ℝ) / (m : ℝ) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [multWeight_prime_pow_of_one_le γ hp hγ1 e, hu, Nat.cast_pow]
    rw [hsum_eq]
    have hle := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (sum_multiDivisorCount_div_primeFactors_subset_le u (by simp [S_p, hp]) (p ^ N))
    have hprod_p : (∏ q ∈ S_p, ((1 : ℝ) - (q : ℝ)⁻¹)⁻¹ ^ (u + 1)) =
        ((1 : ℝ) - 1 / (p : ℝ)) ^ (-(γ p : ℤ)) := by
      rw [Finset.prod_singleton, zpow_neg, zpow_natCast, inv_pow, one_div, hu]
    exact hle.trans_eq hprod_p

private lemma prod_primeFactors_zpow_solutionCount_sub_eq
    {g : ℕ} {q b : Fin g → ℤ} (hE : Int.linearFormDiscriminant g q b ≠ 0)
    (hb : ∀ i : Fin g, b i ≠ 0) :
    (∏ p ∈ (Int.linearFormDiscriminant g q b).natAbs.primeFactors,
      ((1 : ℝ) - 1 / (p : ℝ)) ^ ((Int.linearFormSolutionCount g q b p : ℤ) - (g : ℤ))) *
    (∏ p ∈ (∏ i : Fin g, b i).natAbs.primeFactors,
      ((1 : ℝ) - 1 / (p : ℝ)) ^ (-1 : ℤ)) =
    ∏ p ∈ (Int.primeLinearFormDiscriminant g q b).natAbs.primeFactors,
      ((1 : ℝ) - 1 / (p : ℝ)) ^
        ((Int.linearFormSolutionCount (g + 1) (Fin.cons 1 q) (Fin.cons 0 b) p : ℤ) -
          ((g + 1 : ℕ) : ℤ)) := by
  let S_E := (Int.linearFormDiscriminant g q b).natAbs.primeFactors
  let S_B := (∏ i : Fin g, b i).natAbs.primeFactors
  have hS_star : (Int.primeLinearFormDiscriminant g q b).natAbs.primeFactors = S_B ∪ S_E := by
    dsimp [S_B, S_E]
    rw [Int.primeLinearFormDiscriminant_eq_prod_mul, Int.natAbs_mul]
    exact Nat.primeFactors_mul (Int.natAbs_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hb i))
      (Int.natAbs_ne_zero.mpr hE)
  rw [hS_star]
  have hprod_E : (∏ p ∈ S_E,
      ((1 : ℝ) - 1 / (p : ℝ)) ^ ((Int.linearFormSolutionCount g q b p : ℤ) - (g : ℤ))) =
      ∏ p ∈ S_B ∪ S_E, if p ∈ S_E then
        ((1 : ℝ) - 1 / (p : ℝ)) ^ ((Int.linearFormSolutionCount g q b p : ℤ) - (g : ℤ))
      else 1 := by
    rw [← Finset.prod_subset Finset.subset_union_right (fun p _ hpE ↦ by simp [hpE])]
    exact Finset.prod_congr rfl fun p hp ↦ by simp [hp]
  have hprod_B : (∏ p ∈ S_B, ((1 : ℝ) - 1 / (p : ℝ)) ^ (-1 : ℤ)) =
      ∏ p ∈ S_B ∪ S_E, if p ∈ S_B then ((1 : ℝ) - 1 / (p : ℝ)) ^ (-1 : ℤ) else 1 := by
    rw [← Finset.prod_subset Finset.subset_union_left (fun p _ hpB ↦ by simp [hpB])]
    exact Finset.prod_congr rfl fun p hp ↦ by simp [hp]
  rw [hprod_E, hprod_B, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (hS_star ▸ hp)
  have hbase_ne : ((1 : ℝ) - 1 / (p : ℝ)) ≠ 0 := by
    have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
    have hpos : 0 < 1 - 1 / (p : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
    exact hpos.ne'
  by_cases hpB : p ∈ S_B
  · have hpb_dvd : (p : ℤ) ∣ ∏ i : Fin g, b i :=
      Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hpB)
    rw [linearFormSolutionCount_cons_prime_of_dvd_prod_b hp_pr hpb_dvd]
    by_cases hpE : p ∈ S_E
    · simp only [hpE, hpB, ↓reduceIte, ← zpow_add₀ hbase_ne]
      congr 1; push_cast; ring
    · have hpE_not : ¬ (p : ℤ) ∣ Int.linearFormDiscriminant g q b := fun hd ↦
        hpE (Nat.mem_primeFactors.mpr ⟨hp_pr, Int.natCast_dvd.mp hd, Int.natAbs_ne_zero.mpr hE⟩)
      rw [linearFormSolutionCount_prime_of_not_dvd_disc hp_pr hpE_not]
      simp only [hpE, hpB, ↓reduceIte, one_mul]
      congr 1; push_cast; ring
  · have hpE : p ∈ S_E := (Finset.mem_union.mp hp).resolve_left hpB
    have hpb_not : ¬ (p : ℤ) ∣ ∏ i : Fin g, b i := fun hd ↦
      hpB (Nat.mem_primeFactors.mpr ⟨hp_pr, Int.natCast_dvd.mp hd,
        Int.natAbs_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hb i)⟩)
    rw [linearFormSolutionCount_cons_prime_of_not_dvd_prod_b hp_pr hpb_not]
    simp only [hpE, hpB, ↓reduceIte, mul_one]
    congr 1; push_cast; ring

private lemma one_div_four_le_one_sub_inv_pow {p : ℕ} (hp : 2 ≤ p) :
    (1 / 4 : ℝ) ≤ (1 - 1 / (p : ℝ)) ^ p := by
  rcases eq_or_lt_of_le hp with rfl | hp3; · norm_num
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp3) with rfl | hp4; · norm_num
  have hpR : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hp4
  have hpos : 0 < 1 - 1 / (p : ℝ) := by
    rw [sub_pos, one_div]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have hinv_eq : (1 - 1 / (p : ℝ))⁻¹ = 1 + 1 / ((p : ℝ) - 1) := by
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]; ring
  have hexp_le : (1 - 1 / (p : ℝ))⁻¹ ≤ Real.exp (1 / ((p : ℝ) - 1)) := by
    rw [hinv_eq, add_comm]; exact Real.add_one_le_exp _
  have hpow_exp : ((1 - 1 / (p : ℝ))⁻¹) ^ p ≤ Real.exp (4 / 3 : ℝ) := by
    calc ((1 - 1 / (p : ℝ))⁻¹) ^ p
        ≤ (Real.exp (1 / ((p : ℝ) - 1))) ^ p :=
          pow_le_pow_left₀ (inv_pos.mpr hpos).le hexp_le p
      _ = Real.exp ((p : ℝ) / ((p : ℝ) - 1)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (4 / 3 : ℝ) := Real.exp_le_exp.mpr (by
          rw [div_le_div_iff₀ (by linarith) three_pos]; linarith)
  have hexp43 : Real.exp (4 / 3 : ℝ) < 4 := by
    have h3 : (Real.exp (4 / 3 : ℝ)) ^ 3 < 4 ^ 3 := by
      calc (Real.exp (4 / 3 : ℝ)) ^ 3 = (Real.exp 1) ^ 4 := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
        _ < (2.72 : ℝ) ^ 4 := pow_lt_pow_left₀ (Real.exp_one_lt_d9.trans (by norm_num))
            (Real.exp_pos 1).le (by decide)
        _ < 4 ^ 3 := by norm_num
    exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) h3
  have hinv_le : ((1 - 1 / (p : ℝ)) ^ p)⁻¹ ≤ 4 := by
    rw [← inv_pow]; exact hpow_exp.trans hexp43.le
  exact (by norm_num : (1 / 4 : ℝ) = (4 : ℝ)⁻¹).trans_le
    ((inv_le_comm₀ (pow_pos hpos p) (by norm_num)).mp hinv_le)

private lemma linearFormSolutionCount_le_of_not_common_dvd {g : ℕ} {q b : Fin g → ℤ}
    {p : ℕ} (hp : p.Prime) (hnc : ∀ i : Fin g, ¬ ((p : ℤ) ∣ q i ∧ (p : ℤ) ∣ b i)) :
    Int.linearFormSolutionCount g q b p ≤ g := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Int.linearFormSolutionCount_eq_card_zmod]
  refine (Finset.card_le_card (t := Finset.univ.image fun i : Fin g ↦
      -(b i : ZMod p) * (q i : ZMod p)⁻¹) fun x hx ↦ ?_).trans
    (Finset.card_image_le.trans_eq (Finset.card_fin g))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  rw [Finset.prod_eq_zero_iff] at hx
  rcases hx with ⟨i, -, hi⟩
  have hqi : (q i : ZMod p) ≠ 0 := fun hq0 ↦ by
    rw [hq0, zero_mul, zero_add] at hi
    exact hnc i ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hq0,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hi⟩
  refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
  have hqx : (q i : ZMod p) * x = -(b i : ZMod p) := eq_neg_of_add_eq_zero_left hi
  calc -(b i : ZMod p) * (q i : ZMod p)⁻¹
      = (q i : ZMod p) * x * (q i : ZMod p)⁻¹ := by rw [hqx]
    _ = (q i : ZMod p)⁻¹ * ((q i : ZMod p) * x) := mul_comm _ _
    _ = x := inv_mul_cancel_left₀ hqi x

private lemma one_div_pow_le_div_log_pow {y : ℝ} (hy : 2 ≤ y) {w : ℕ} (hw : 1 ≤ w) :
    1 / (w : ℝ) ^ w ≤ y / (Real.log y) ^ w := by
  have hy_pos : 0 < y := by linarith
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlog_le : Real.log y ≤ (w : ℝ) * y ^ (1 / (w : ℝ)) := by
    have h1 : Real.log (y ^ (1 / (w : ℝ))) ≤ y ^ (1 / (w : ℝ)) :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy_pos _)).trans (by linarith)
    rw [Real.log_rpow hy_pos, one_div_mul_eq_div] at h1
    exact (div_le_iff₀' hw_pos).mp h1
  have hpow_le : (Real.log y) ^ w ≤ (w : ℝ) ^ w * y := by
    calc (Real.log y) ^ w ≤ ((w : ℝ) * y ^ (1 / (w : ℝ))) ^ w :=
          pow_le_pow_left₀ hlogy_pos.le hlog_le w
      _ = (w : ℝ) ^ w * y := by
          rw [mul_pow, ← Real.rpow_natCast (_ ^ _) w, ← Real.rpow_mul hy_pos.le,
            one_div_mul_cancel hw_pos.ne', Real.rpow_one]
  rw [div_le_div_iff₀ (by positivity) (pow_pos hlogy_pos w)]
  nlinarith [pow_pos hw_pos w]

/-- **Halberstam–Richert linear-form sieve upper bound** (Ding–Li, Lemma 3.2):
let $g \in \mathbb{N}$ and $q_i, b_i \in \mathbb{Z}$ ($1 \le i \le g$) satisfy
$E = (\prod_i q_i) \prod_{h < s} (q_h b_s - q_s b_h) \ne 0$ and $b_i \ne 0$ for all $i$. Then there
exists $C > 0$ depending only on $g$ such that for all $y \ge 2$,
$$\#\{p \le y : q_i p + b_i \in \mathbb{P},\ 1 \le i \le g\} \le
  C \Bigl(\prod_{p \mid E} \bigl(1 - \frac{1}{p}\bigr)^{\rho(p) - g}\Bigr)
  \Bigl(\prod_{p \mid b_1 \cdots b_g} \bigl(1 - \frac{1}{p}\bigr)^{-1}\Bigr)
  \frac{y}{(\log y)^{g + 1}}.$$ -/
theorem primeLinearFormsCount_le_eulerProd_mul_div_log (g : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q b : Fin g → ℤ},
      Int.linearFormDiscriminant g q b ≠ 0 → (∀ i : Fin g, b i ≠ 0) →
        ∀ y : ℝ, 2 ≤ y →
          (Int.primeLinearFormsCount g q b y : ℝ) ≤
            C *
              (∏ p ∈ (Int.linearFormDiscriminant g q b).natAbs.primeFactors,
                ((1 : ℝ) - 1 / (p : ℝ)) ^ ((Int.linearFormSolutionCount g q b p : ℤ) - (g : ℤ))) *
              (∏ p ∈ (∏ i : Fin g, b i).natAbs.primeFactors,
                ((1 : ℝ) - 1 / (p : ℝ)) ^ (-1 : ℤ)) *
              (y / (Real.log y) ^ (g + 1)) := by
  rcases eq_or_ne g 0 with rfl | hg0
  · refine ⟨8, by norm_num, fun {q b} _ _ y hy ↦ ?_⟩
    have hdisc0 : Int.linearFormDiscriminant 0 q b = 1 := by
      have : IsEmpty {p : Fin 0 × Fin 0 // p.1 < p.2} := ⟨fun ⟨⟨i, _⟩, _⟩ ↦ Fin.elim0 i⟩
      simp [Int.linearFormDiscriminant_def]
    have hcnt0 : Int.primeLinearFormsCount 0 q b y = Nat.primeCounting ⌊y⌋₊ := by
      rw [Int.primeLinearFormsCount_def]
      have hset0 : Int.primeLinearFormsFinset 0 q b y = Nat.primesLE ⌊y⌋₊ := by
        ext p
        simp only [Int.mem_primeLinearFormsFinset_iff, Nat.mem_primesLE, IsEmpty.forall_iff,
          and_true]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.2, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h2.one_le, h1⟩, h2⟩⟩
      rw [hset0, Nat.primesLE_card_eq_primeCounting]
    rw [hcnt0, hdisc0]
    simp only [Int.natAbs_one, Nat.primeFactors_one, Finset.prod_empty, Finset.univ_eq_empty,
      zero_add, pow_one, mul_one]
    rcases le_or_gt 4 y with hy4 | hy4
    · exact (Nat.primeCounting_floor_le_mul_div_log hy4).trans_eq (mul_div_assoc _ _ _)
    · have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
      have hlogy_le : Real.log y ≤ 8 :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hcard_le : (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ (⌊y⌋₊ : ℝ) := by
        rw [← Nat.primesLE_card_eq_primeCounting]
        have hsub : Nat.primesLE ⌊y⌋₊ ⊆ Finset.Icc 1 ⌊y⌋₊ := fun p hp ↦
          Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.one_le, (Nat.mem_primesLE.mp hp).1⟩
        exact_mod_cast (Finset.card_le_card hsub).trans_eq (by simp [Nat.card_Icc])
      have hcnt_le : (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ y :=
        hcard_le.trans (Nat.floor_le (by linarith))
      calc (Nat.primeCounting ⌊y⌋₊ : ℝ)
          ≤ y := hcnt_le
        _ ≤ y * (8 / Real.log y) := le_mul_of_one_le_right (by linarith)
            ((one_le_div hlogy_pos).mpr hlogy_le)
        _ = 8 * (y / Real.log y) := by ring
  let w : ℕ := g + 1
  have hw_pos : 1 ≤ w := by omega
  have hw_ge2 : 2 ≤ w := by omega
  let C_fact : ℝ := ((w.factorial : ℝ) / (w.factorial.totient : ℝ)) ^ w
  have hC_fact_pos : 0 < C_fact := by
    dsimp [C_fact]
    have : 0 < w.factorial.totient := Nat.totient_pos.mpr (Nat.factorial_pos w)
    positivity
  let C_rem : ℝ := ((2 * (w : ℝ) + 1) ^ (2 * w)) *
    ((6 * (w : ℝ)) ^ (3 * w) * ((3 * w).factorial : ℝ))
  let C_lin : ℝ := (w : ℝ) * ((2 * (w : ℝ)) ^ w * (w.factorial : ℝ))
  let C_tot : ℝ := C_fact * ((4 * (w : ℝ) ^ 2) ^ w + C_rem + C_lin)
  let C_noncop : ℝ := (4 : ℝ) ^ g * (w : ℝ) ^ w
  refine ⟨max C_tot C_noncop, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun {q b} hE hb y hy ↦ ?_⟩
  let E_prod : ℝ :=
    (∏ p ∈ (Int.linearFormDiscriminant g q b).natAbs.primeFactors,
      ((1 : ℝ) - 1 / (p : ℝ)) ^ ((Int.linearFormSolutionCount g q b p : ℤ) - (g : ℤ))) *
    (∏ p ∈ (∏ i : Fin g, b i).natAbs.primeFactors,
      ((1 : ℝ) - 1 / (p : ℝ)) ^ (-1 : ℤ))
  have hy_pos : 0 < y := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogy_ge : Real.log 2 ≤ Real.log y := Real.log_le_log two_pos hy
  have hlogy_pos : 0 < Real.log y := lt_of_lt_of_le hlog2 hlogy_ge
  have hE_prod_nn : 0 ≤ E_prod := by
    refine mul_nonneg (Finset.prod_nonneg fun p hp ↦ ?_) (Finset.prod_nonneg fun p hp ↦ ?_)
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact zpow_nonneg (by rw [sub_nonneg, one_div]; exact inv_le_one_of_one_le₀ (by linarith)) _
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact zpow_nonneg (by rw [sub_nonneg, one_div]; exact inv_le_one_of_one_le₀ (by linarith)) _
  have hgoal_eq :
      max C_tot C_noncop * E_prod * (y / (Real.log y) ^ w) =
        max C_tot C_noncop *
          (∏ p ∈ (Int.linearFormDiscriminant g q b).natAbs.primeFactors,
            ((1 : ℝ) - 1 / (p : ℝ)) ^ ((Int.linearFormSolutionCount g q b p : ℤ) - (g : ℤ))) *
          (∏ p ∈ (∏ i : Fin g, b i).natAbs.primeFactors,
            ((1 : ℝ) - 1 / (p : ℝ)) ^ (-1 : ℤ)) *
          (y / (Real.log y) ^ (g + 1)) := by
    dsimp [E_prod, w]; ring
  have hq_ne0 : ∀ i : Fin g, q i ≠ 0 := by
    have hq_prod : (∏ i : Fin g, q i) ≠ 0 := by
      rw [Int.linearFormDiscriminant_def] at hE; exact left_ne_zero_of_mul hE
    exact fun i ↦ Finset.prod_ne_zero_iff.mp hq_prod i (Finset.mem_univ i)
  by_cases hcop : ∀ i : Fin g, IsCoprime (q i) (b i)
  swap
  · rw [← hgoal_eq]
    obtain ⟨i₀, hnot_cop⟩ := not_forall.mp hcop
    let d : ℕ := Int.gcd (q i₀) (b i₀)
    have hd_ne1 : d ≠ 1 := fun hd1 ↦ hnot_cop ⟨Int.gcdA (q i₀) (b i₀), Int.gcdB (q i₀) (b i₀), by
      have hbez := Int.gcd_eq_gcd_ab (q i₀) (b i₀)
      rw [show Int.gcd (q i₀) (b i₀) = 1 from hd1, Nat.cast_one] at hbez
      linarith⟩
    have hd_ne0 : d ≠ 0 := fun hd0 ↦ hb i₀ ((Int.gcd_eq_zero_iff.mp hd0).2)
    have hd2 : 2 ≤ d := by omega
    have hcard_le1 : Int.primeLinearFormsCount g q b y ≤ 1 := by
      rw [Int.primeLinearFormsCount_def]
      refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
      obtain ⟨r₁, hr₁, hform₁⟩ := (Int.mem_primeLinearFormsFinset_iff.mp hp₁).2.2 i₀
      obtain ⟨r₂, hr₂, hform₂⟩ := (Int.mem_primeLinearFormsFinset_iff.mp hp₂).2.2 i₀
      have hdvd₁ : d ∣ r₁ := Int.ofNat_dvd.mp
        (hform₁ ▸ dvd_add ((Int.gcd_dvd_left (q i₀) (b i₀)).mul_right _)
          (Int.gcd_dvd_right (q i₀) (b i₀)))
      have hdvd₂ : d ∣ r₂ := Int.ofNat_dvd.mp
        (hform₂ ▸ dvd_add ((Int.gcd_dvd_left (q i₀) (b i₀)).mul_right _)
          (Int.gcd_dvd_right (q i₀) (b i₀)))
      have hr₁_eq : d = r₁ := ((Nat.dvd_prime hr₁).mp hdvd₁).resolve_left hd_ne1
      have hr₂_eq : d = r₂ := ((Nat.dvd_prime hr₂).mp hdvd₂).resolve_left hd_ne1
      have hlin : q i₀ * (p₁ : ℤ) + b i₀ = q i₀ * (p₂ : ℤ) + b i₀ := by
        rw [hform₁, hform₂, ← hr₁_eq, ← hr₂_eq]
      have hpZ : (p₁ : ℤ) = (p₂ : ℤ) := mul_left_cancel₀ (hq_ne0 i₀) (by linarith)
      exact_mod_cast hpZ
    rcases (Int.primeLinearFormsFinset g q b y).eq_empty_or_nonempty with hemp | ⟨p₀, hp₀⟩
    · have h0 : Int.primeLinearFormsCount g q b y = 0 := by
        rw [Int.primeLinearFormsCount_def, hemp, Finset.card_empty]
      rw [h0, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (lt_of_lt_of_le (by positivity)
        (le_max_left C_tot C_noncop)).le hE_prod_nn) (by positivity)
    · let r : Fin g → ℕ := fun i ↦
        Classical.choose ((Int.mem_primeLinearFormsFinset_iff.mp hp₀).2.2 i)
      let Bad : Finset ℕ := Finset.univ.image r
      let S_E := (Int.linearFormDiscriminant g q b).natAbs.primeFactors
      have hE_split : (∏ p ∈ S_E, ((1 : ℝ) - 1 / (p : ℝ)) ^
          ((Int.linearFormSolutionCount g q b p : ℤ) - (g : ℤ))) =
          (∏ p ∈ S_E.filter (· ∈ Bad), ((1 : ℝ) - 1 / (p : ℝ)) ^
            ((Int.linearFormSolutionCount g q b p : ℤ) - (g : ℤ))) *
          (∏ p ∈ S_E.filter (· ∉ Bad), ((1 : ℝ) - 1 / (p : ℝ)) ^
            ((Int.linearFormSolutionCount g q b p : ℤ) - (g : ℤ))) :=
        (Finset.prod_filter_mul_prod_filter_not S_E (· ∈ Bad) _).symm
      have hBad_part : (1 / 4 : ℝ) ^ g ≤ ∏ p ∈ S_E.filter (· ∈ Bad),
          ((1 : ℝ) - 1 / (p : ℝ)) ^ ((Int.linearFormSolutionCount g q b p : ℤ) - (g : ℤ)) := by
        have hterm : ∀ p ∈ S_E.filter (· ∈ Bad), (1 / 4 : ℝ) ≤
            ((1 : ℝ) - 1 / (p : ℝ)) ^ ((Int.linearFormSolutionCount g q b p : ℤ) - (g : ℤ)) := by
          intro p hp
          have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
          have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
          have hpos : 0 < 1 - 1 / (p : ℝ) := by
            rw [sub_pos, one_div]; exact inv_lt_one_of_one_lt₀ (by linarith)
          have hle1 : 1 - 1 / (p : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
          have hsol_le : Int.linearFormSolutionCount g q b p ≤ p := by
            rw [Int.linearFormSolutionCount_def]
            exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range p)
          calc (1 / 4 : ℝ) ≤ (1 - 1 / (p : ℝ)) ^ p := one_div_four_le_one_sub_inv_pow hp_pr.two_le
            _ = (1 - 1 / (p : ℝ)) ^ (p : ℤ) := (zpow_natCast _ p).symm
            _ ≤ (1 - 1 / (p : ℝ)) ^ ((Int.linearFormSolutionCount g q b p : ℤ) - (g : ℤ)) :=
                zpow_le_zpow_right_of_le_one₀ hpos hle1 (by omega)
        have hprod_le : ∀ (T : Finset ℕ), (∀ p ∈ T, (1 / 4 : ℝ) ≤
            ((1 : ℝ) - 1 / (p : ℝ)) ^ ((Int.linearFormSolutionCount g q b p : ℤ) - (g : ℤ))) →
            ∏ _p ∈ T, (1 / 4 : ℝ) ≤ ∏ p ∈ T, ((1 : ℝ) - 1 / (p : ℝ)) ^
              ((Int.linearFormSolutionCount g q b p : ℤ) - (g : ℤ)) := by
          intro T hT
          induction T using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hT a (Finset.mem_insert_self a s))
              (ih fun p hp ↦ hT p (Finset.mem_insert_of_mem hp))
              (Finset.prod_nonneg fun _ _ ↦ by norm_num)
              ((by norm_num : (0 : ℝ) ≤ 1 / 4).trans (hT a (Finset.mem_insert_self a s)))
        calc (1 / 4 : ℝ) ^ g
            ≤ (1 / 4 : ℝ) ^ (S_E.filter (· ∈ Bad)).card :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num)
                ((Finset.card_le_card (fun p hp ↦ (Finset.mem_filter.mp hp).2)).trans
                  ((Finset.card_image_le).trans_eq (Finset.card_fin g)))
          _ = ∏ _p ∈ S_E.filter (· ∈ Bad), (1 / 4 : ℝ) := by simp
          _ ≤ ∏ p ∈ S_E.filter (· ∈ Bad), ((1 : ℝ) - 1 / (p : ℝ)) ^
                ((Int.linearFormSolutionCount g q b p : ℤ) - (g : ℤ)) :=
              hprod_le _ hterm
      have hGood_part : (1 : ℝ) ≤ ∏ p ∈ S_E.filter (· ∉ Bad),
          ((1 : ℝ) - 1 / (p : ℝ)) ^ ((Int.linearFormSolutionCount g q b p : ℤ) - (g : ℤ)) := by
        refine Finset.prod_induction _ (fun x : ℝ ↦ 1 ≤ x)
          (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun p hp ↦ ?_
        rw [Finset.mem_filter] at hp
        have hp_pr := Nat.prime_of_mem_primeFactors hp.1
        have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
        have hpos : 0 < 1 - 1 / (p : ℝ) := by
          rw [sub_pos, one_div]; exact inv_lt_one_of_one_lt₀ (by linarith)
        have hnc : ∀ i : Fin g, ¬ ((p : ℤ) ∣ q i ∧ (p : ℤ) ∣ b i) := by
          intro i ⟨hpq, hpb⟩
          have hr_spec := Classical.choose_spec ((Int.mem_primeLinearFormsFinset_iff.mp hp₀).2.2 i)
          have hpr : p ∣ r i := Int.ofNat_dvd.mp
            (hr_spec.2 ▸ dvd_add (hpq.mul_right _) hpb)
          have hpeq : p = r i := ((Nat.dvd_prime hr_spec.1).mp hpr).resolve_left hp_pr.ne_one
          exact hp.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hpeq.symm⟩)
        have hsol_le := linearFormSolutionCount_le_of_not_common_dvd hp_pr hnc
        exact one_le_zpow_of_nonpos₀ hpos (sub_le_self 1 (by positivity)) (by omega)
      have hB_part : (1 : ℝ) ≤ ∏ p ∈ (∏ i : Fin g, b i).natAbs.primeFactors,
          ((1 : ℝ) - 1 / (p : ℝ)) ^ (-1 : ℤ) := by
        refine Finset.prod_induction _ (fun x : ℝ ↦ 1 ≤ x)
          (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun p hp ↦ ?_
        have hp2R : (2 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have hpos : 0 < 1 - 1 / (p : ℝ) := by
          rw [sub_pos, one_div]; exact inv_lt_one_of_one_lt₀ (by linarith)
        exact one_le_zpow_of_nonpos₀ hpos (sub_le_self 1 (by positivity)) (by decide)
      have hBad_nn : 0 ≤ ∏ p ∈ S_E.filter (· ∈ Bad), ((1 : ℝ) - 1 / (p : ℝ)) ^
          ((Int.linearFormSolutionCount g q b p : ℤ) - (g : ℤ)) :=
        (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ g).trans hBad_part
      have hE_ge : (1 / 4 : ℝ) ^ g ≤ E_prod := by
        dsimp [E_prod]; rw [hE_split]
        have h12 := (mul_one _).symm.trans_le (mul_le_mul hBad_part hGood_part zero_le_one hBad_nn)
        exact (mul_one _).symm.trans_le
          (mul_le_mul h12 hB_part zero_le_one (mul_nonneg hBad_nn (zero_le_one.trans hGood_part)))
      have hy_ge := one_div_pow_le_div_log_pow hy hw_pos
      have h1_le_noncop : 1 ≤ C_noncop * E_prod * (y / (Real.log y) ^ w) := by
        calc (1 : ℝ) = ((4 : ℝ) * (1 / 4)) ^ g * ((w : ℝ) ^ w * (1 / (w : ℝ) ^ w)) := by
              rw [mul_one_div_cancel (pow_pos (by positivity : (0 : ℝ) < w) w).ne', mul_one]
              norm_num
          _ = C_noncop * ((1 / 4 : ℝ) ^ g) * (1 / (w : ℝ) ^ w) := by
              dsimp [C_noncop]; rw [mul_pow]; ring
          _ ≤ C_noncop * E_prod * (y / (Real.log y) ^ w) := by gcongr
      exact (by exact_mod_cast hcard_le1 : (Int.primeLinearFormsCount g q b y : ℝ) ≤ 1).trans
        (h1_le_noncop.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right C_tot C_noncop) hE_prod_nn) (by positivity)))
  suffices hbound_cop : (Int.primeLinearFormsCount g q b y : ℝ) ≤
      C_tot * E_prod * (y / (Real.log y) ^ w) by
    rw [← hgoal_eq]
    exact hbound_cop.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hE_prod_nn) (by positivity))
  let a' : Fin w → ℤ := Fin.cons 1 q
  let b' : Fin w → ℤ := Fin.cons 0 b
  have hE_star : Int.primeLinearFormDiscriminant g q b ≠ 0 :=
    (Int.primeLinearFormDiscriminant_ne_zero_iff g q b).mpr ⟨hb, hE⟩
  let E_star_abs : ℕ := (Int.primeLinearFormDiscriminant g q b).natAbs
  have hE_star_pos : 1 ≤ E_star_abs := Int.natAbs_pos.mpr hE_star
  let R : ℝ := y ^ (1 / (2 * (w : ℝ)))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hy_pos _
  have hR_gt1 : 1 < R := Real.one_lt_rpow (by linarith) (by positivity)
  let z : ℕ := ⌊R⌋₊
  have hz_ge1 : 1 ≤ z := Nat.le_floor (by exact_mod_cast hR_gt1.le)
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz_ge1
  have hz_le_R : (z : ℝ) ≤ R := Nat.floor_le hR_pos.le
  let S_P := (Finset.Icc 1 z).filter fun p : ℕ ↦ p.Prime ∧ ¬ p ∣ w.factorial
  let P : ℕ := ∏ p ∈ S_P, p
  have hP_sq : Squarefree P := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun _ hp _ hr hne ↦ Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hr).2.1).mpr hne))
    fun _ hp ↦ (Finset.mem_filter.mp hp).2.1.squarefree
  have hP_pos : 1 ≤ P := Finset.one_le_prod fun _ hp ↦ (Finset.mem_filter.mp hp).2.1.one_le
  have hP_prime_props : ∀ p : ℕ, p.Prime → p ∣ P →
      w < p ∧ 1 ≤ Int.linearFormSolutionCount w a' b' p ∧
        Int.linearFormSolutionCount w a' b' p ≤ w := by
    intro p hp hpP
    rcases (hp.prime.dvd_finsetProd_iff id).mp hpP with ⟨r, hrS, hpr⟩
    have hpeq : p = r := ((Finset.mem_filter.mp hrS).2.1.dvd_iff_eq hp.ne_one).mp hpr |>.symm
    have hnot_fact : ¬ p ∣ w.factorial := hpeq ▸ (Finset.mem_filter.mp hrS).2.2
    have hw_lt_p : w < p := by
      by_contra hle; push Not at hle; exact hnot_fact (Nat.dvd_factorial hp.pos hle)
    rcases linearFormSolutionCount_cons_prime_bounds hcop hp with ⟨h1, hw_le⟩
    exact ⟨hw_lt_p, h1, hw_le⟩
  have hsol_le_tau : ∀ d : ℕ, d ∣ P →
      Int.linearFormSolutionCount w a' b' d ≤ multiDivisorCount w d := by
    intro d hdP
    have hd_sq : Squarefree d := hP_sq.squarefree_of_dvd hdP
    have hpf : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ∣ P) →
        Int.linearFormSolutionCount w a' b' (∏ p ∈ S, p) ≤ w ^ S.card := by
      intro S
      induction S using Finset.cons_induction with
      | empty => intro _; simp
      | cons p T hpT ih =>
        intro hST
        have hp_i := hST p (Finset.mem_cons_self p T)
        have hT_i : ∀ q ∈ T, q.Prime ∧ q ∣ P := fun q hq ↦ hST q (Finset.mem_cons_of_mem hq)
        have hcop_T : p.Coprime (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq ↦
          (Nat.coprime_primes hp_i.1 (hT_i q hq).1).mpr fun heq ↦ hpT (heq ▸ hq)
        rw [Finset.prod_cons, Int.linearFormSolutionCount_mul_of_coprime w a' b' hcop_T,
          Finset.card_cons, pow_succ, mul_comm (w ^ T.card) w]
        exact Nat.mul_le_mul (hP_prime_props p hp_i.1 hp_i.2).2.2 (ih hT_i)
    have hkey := hpf d.primeFactors fun p hp ↦
      ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hdP⟩
    rw [Nat.prod_primeFactors_of_squarefree hd_sq] at hkey
    rwa [multiDivisorCount_eq_pow_of_squarefree hw_pos hd_sq]
  have hpos_sieve : ∀ p : ℕ, p.Prime → p ∣ P → 0 < Int.linearFormSolutionCount w a' b' p :=
    fun p hp hpP ↦ Nat.lt_of_lt_of_le Nat.zero_lt_one (hP_prime_props p hp hpP).2.1
  have hlt_sieve : ∀ p : ℕ, p.Prime → p ∣ P → Int.linearFormSolutionCount w a' b' p < p :=
    fun p hp hpP ↦ by
      rcases hP_prime_props p hp hpP with ⟨hw_lt, _, hle_w⟩
      exact Nat.lt_of_le_of_lt hle_w hw_lt
  let s := Int.linearFormsBoundingSieve w a' b' y P hP_sq hpos_sieve hlt_sieve
  have hselbergTerms_eq : ∀ l : ℕ, l ∣ P →
      s.selbergTerms l = ∏ p ∈ l.primeFactors,
        (((Int.linearFormSolutionCount w a' b' p : ℝ) / (p : ℝ)) *
          (1 - (Int.linearFormSolutionCount w a' b' p : ℝ) / (p : ℝ))⁻¹) := by
    intro l hlP
    have hl_sq : Squarefree l := hP_sq.squarefree_of_dvd hlP
    rw [BoundingSieve.selbergTerms_apply, Finset.prod_mul_distrib]
    have hnu_l : s.nu l = ∏ p ∈ l.primeFactors,
        ((Int.linearFormSolutionCount w a' b' p : ℝ) / (p : ℝ)) := by
      have hmult : s.nu l = ∏ p ∈ l.primeFactors, s.nu p := by
        dsimp [s]
        simp only [Int.linearFormsBoundingSieve_nu]
        simpa [Nat.prod_primeFactors_of_squarefree hl_sq] using
          (Int.isMultiplicative_linearFormNu w a' b').map_prod_of_subset_primeFactors
            l l.primeFactors subset_rfl
      rw [hmult]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      rw [Int.linearFormsBoundingSieve_nu, Int.linearFormNu_apply, ite_eq_right hp_pr.ne_zero]
    have hnu_p : (∏ p ∈ l.primeFactors, (1 - s.nu p)⁻¹) =
        ∏ p ∈ l.primeFactors,
          (1 - (Int.linearFormSolutionCount w a' b' p : ℝ) / (p : ℝ))⁻¹ := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      rw [Int.linearFormsBoundingSieve_nu, Int.linearFormNu_apply, ite_eq_right hp_pr.ne_zero]
    rw [hnu_l, hnu_p]
  let z₀ : ℕ := ⌊(z : ℝ) ^ (1 / (w : ℝ))⌋₊
  have hz₀_ge1 : 1 ≤ z₀ := Nat.le_floor (by
    exact_mod_cast Real.one_le_rpow (by exact_mod_cast hz_ge1) (by positivity))
  have hz₀_pow_le : z₀ ^ w ≤ z := by
    have h1 : ((z₀ ^ w : ℕ) : ℝ) ≤ (z : ℝ) := by
      push_cast
      calc (z₀ : ℝ) ^ w
          ≤ ((z : ℝ) ^ (1 / (w : ℝ))) ^ w :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) w
        _ = (z : ℝ) := by
            rw [← Real.rpow_natCast (_ ^ _) w, ← Real.rpow_mul hz_pos.le,
              one_div_mul_cancel (by positivity), Real.rpow_one]
    exact_mod_cast h1
  have hlog_z₀_ge : Real.log y / (4 * (w : ℝ) ^ 2) ≤ Real.log ((z₀ : ℝ) + 1) := by
    have h1 : R < ((z₀ : ℝ) + 1) ^ (2 * w) := by
      have hz_lt : R < (z : ℝ) + 1 := Nat.lt_floor_add_one R
      have hz0_lt : (z : ℝ) < ((z₀ : ℝ) + 1) ^ w := by
        have hfl_lt : (z : ℝ) ^ (1 / (w : ℝ)) < (z₀ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hpow := pow_lt_pow_left₀ hfl_lt (by positivity) (by omega : w ≠ 0)
        rwa [← Real.rpow_natCast (_ ^ _) w, ← Real.rpow_mul hz_pos.le,
          one_div_mul_cancel (by positivity), Real.rpow_one] at hpow
      have hz1 : (2 : ℝ) ≤ (z₀ : ℝ) + 1 := by
        have : (1 : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast hz₀_ge1
        linarith
      have hpow_ge : (1 : ℝ) ≤ ((z₀ : ℝ) + 1) ^ w := one_le_pow₀ (by linarith)
      calc R < (z : ℝ) + 1 := hz_lt
        _ ≤ ((z₀ : ℝ) + 1) ^ w + 1 := by linarith
        _ ≤ 2 * ((z₀ : ℝ) + 1) ^ w := by linarith
        _ ≤ ((z₀ : ℝ) + 1) * ((z₀ : ℝ) + 1) ^ w :=
            mul_le_mul_of_nonneg_right hz1 (by positivity)
        _ = ((z₀ : ℝ) + 1) ^ (w + 1) := (pow_succ' _ _).symm
        _ ≤ ((z₀ : ℝ) + 1) ^ (2 * w) :=
            pow_le_pow_right₀ (by linarith) (by omega)
    have hlog_R := Real.log_lt_log hR_pos h1
    dsimp [R] at hlog_R
    rw [Real.log_rpow hy_pos, Real.log_pow] at hlog_R
    push_cast at hlog_R
    have hmul := mul_lt_mul_of_pos_left hlog_R (by positivity : (0 : ℝ) < 2 * (w : ℝ))
    have hcancel : (2 * (w : ℝ)) * (1 / (2 * (w : ℝ)) * Real.log y) = Real.log y := by
      field_simp
    rw [hcancel] at hmul
    rw [div_le_iff₀ (by positivity)]
    linarith [show 2 * (w : ℝ) * (2 * (w : ℝ) * Real.log ((z₀ : ℝ) + 1)) =
      Real.log ((z₀ : ℝ) + 1) * (4 * (w : ℝ) ^ 2) by ring]
  have hselberg_lower : (Real.log ((z₀ : ℝ) + 1)) ^ w ≤ (C_fact * E_prod) * s.selbergSum z := by
    have hharm : (Real.log ((z₀ : ℝ) + 1)) ^ w ≤
        ∑ m ∈ Finset.Icc 1 z, (multiDivisorCount w m : ℝ) / (m : ℝ) := by
      have hlog_nn : 0 ≤ Real.log ((z₀ : ℝ) + 1) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) z₀])
      have h1 := pow_le_pow_left₀ hlog_nn (Nat.log_one_add_le_sum_Icc_inv z₀) w
      have h2 := harmonic_pow_le_sum_multiDivisorCount g z₀ z hz₀_ge1 hz₀_pow_le
      exact h1.trans h2
    refine hharm.trans ?_
    let γ : ℕ → ℕ := fun p ↦ if p ∣ w.factorial then 1 else Int.linearFormSolutionCount w a' b' p
    let δ : ℕ → ℕ := fun p ↦ w - γ p
    have hγ_bounds : ∀ p : ℕ, p.Prime → 1 ≤ γ p ∧ γ p ≤ w := by
      intro p hp
      dsimp [γ]
      split_ifs with hpf
      · exact ⟨le_rfl, hw_pos⟩
      · exact linearFormSolutionCount_cons_prime_bounds hcop hp
    have hconv_sum :
        (∑ m ∈ Finset.Icc 1 z, (multiDivisorCount w m : ℝ) / (m : ℝ)) ≤
          (∑ d ∈ Finset.Icc 1 z, (multWeight δ d : ℝ) / (d : ℝ)) *
            (∑ k ∈ Finset.Icc 1 z, (multWeight γ k : ℝ) / (k : ℝ)) := by
      let S_dk := (Finset.Icc 1 z ×ˢ Finset.Icc 1 z).filter fun dk : ℕ × ℕ ↦ dk.1 * dk.2 ≤ z
      calc ∑ m ∈ Finset.Icc 1 z, (multiDivisorCount w m : ℝ) / (m : ℝ)
          = ∑ m ∈ Finset.Icc 1 z,
              ∑ d ∈ m.divisors,
                ((multWeight δ d : ℝ) / (d : ℝ)) *
                  ((multWeight γ (m / d) : ℝ) / ((m / d : ℕ) : ℝ)) := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            rw [multiDivisorCount_eq_sum_divisors_multWeight hw_pos hγ_bounds hm1,
              Nat.cast_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun d hd ↦ ?_
            have hdvd := (Nat.mem_divisors.mp hd).1
            have hm_eq : (m : ℝ) = (d : ℝ) * ((m / d : ℕ) : ℝ) := by
              exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
            rw [hm_eq, Nat.cast_mul, mul_comm (multWeight γ (m / d) : ℝ), div_mul_div_comm]
        _ = ∑ dk ∈ S_dk,
              ((multWeight δ dk.1 : ℝ) / (dk.1 : ℝ)) *
                ((multWeight γ dk.2 : ℝ) / (dk.2 : ℝ)) := by
            let S_md := (Finset.Icc 1 z).sigma fun m ↦ m.divisors
            have hsig : (∑ m ∈ Finset.Icc 1 z, ∑ d ∈ m.divisors,
                ((multWeight δ d : ℝ) / (d : ℝ)) *
                  ((multWeight γ (m / d) : ℝ) / ((m / d : ℕ) : ℝ))) =
                ∑ p ∈ S_md, ((multWeight δ p.2 : ℝ) / (p.2 : ℝ)) *
                  ((multWeight γ (p.1 / p.2) : ℝ) / ((p.1 / p.2 : ℕ) : ℝ)) :=
              (Finset.sum_sigma (Finset.Icc 1 z) (fun m ↦ m.divisors)
                (fun p ↦ ((multWeight δ p.2 : ℝ) / (p.2 : ℝ)) *
                  ((multWeight γ (p.1 / p.2) : ℝ) / ((p.1 / p.2 : ℕ) : ℝ)))).symm
            rw [hsig]
            refine Finset.sum_bij (fun p _ ↦ (p.2, p.1 / p.2)) (fun p hp ↦ ?_)
              (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun dk hdk ↦ ?_) (fun _ _ ↦ rfl)
            · rcases Finset.mem_sigma.mp hp with ⟨hm, hd⟩
              rcases Finset.mem_Icc.mp hm with ⟨hm1, hmz⟩
              have hdvd := (Nat.mem_divisors.mp hd).1
              have hd1 : 1 ≤ p.2 := Nat.pos_of_mem_divisors hd
              have hk1 : 1 ≤ p.1 / p.2 := Nat.div_pos (Nat.le_of_dvd hm1 hdvd) hd1
              have hmul : p.2 * (p.1 / p.2) = p.1 := Nat.mul_div_cancel' hdvd
              refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨Finset.mem_Icc.mpr ⟨hd1, (Nat.le_of_dvd hm1 hdvd).trans hmz⟩,
                 Finset.mem_Icc.mpr ⟨hk1, (Nat.div_le_self p.1 p.2).trans hmz⟩⟩, ?_⟩
              rwa [hmul]
            · rcases Finset.mem_sigma.mp hp₁ with ⟨_, hd₁⟩
              rcases Finset.mem_sigma.mp hp₂ with ⟨_, hd₂⟩
              rw [Prod.mk.injEq] at heq
              have hm_eq : p₁.1 = p₂.1 := by
                calc p₁.1 = p₁.2 * (p₁.1 / p₁.2) :=
                      (Nat.mul_div_cancel' (Nat.mem_divisors.mp hd₁).1).symm
                  _ = p₂.2 * (p₂.1 / p₂.2) := by rw [← heq.1, heq.2, heq.1]
                  _ = p₂.1 := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd₂).1
              exact Sigma.ext hm_eq (heq_of_eq heq.1)
            · rcases Finset.mem_filter.mp hdk with ⟨hprod, hle_z⟩
              rcases Finset.mem_product.mp hprod with ⟨hd1, hk1⟩
              rcases Finset.mem_Icc.mp hd1 with ⟨hd_pos, _⟩
              rcases Finset.mem_Icc.mp hk1 with ⟨hk_pos, _⟩
              have hm1 : 1 ≤ dk.1 * dk.2 := Nat.mul_pos hd_pos hk_pos
              refine ⟨⟨dk.1 * dk.2, dk.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hle_z⟩,
                Nat.mem_divisors.mpr ⟨dvd_mul_right dk.1 dk.2, Nat.ne_of_gt hm1⟩⟩, ?_⟩
              simp [Nat.mul_div_cancel_left _ hd_pos]
        _ ≤ ∑ dk ∈ Finset.Icc 1 z ×ˢ Finset.Icc 1 z,
              ((multWeight δ dk.1 : ℝ) / (dk.1 : ℝ)) *
                ((multWeight γ dk.2 : ℝ) / (dk.2 : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
        _ = (∑ d ∈ Finset.Icc 1 z, (multWeight δ d : ℝ) / (d : ℝ)) *
              (∑ k ∈ Finset.Icc 1 z, (multWeight γ k : ℝ) / (k : ℝ)) := by
            rw [Finset.sum_product]; simp only [← Finset.mul_sum, ← Finset.sum_mul]
    have hdelta_bound : (∑ d ∈ Finset.Icc 1 z, (multWeight δ d : ℝ) / (d : ℝ)) ≤
        (((w.factorial : ℝ) / (w.factorial.totient : ℝ)) ^ (w - 1)) * E_prod := by
      let S_Δ := w.factorial.primeFactors ∪ E_star_abs.primeFactors
      have hsub_supp : Finset.Icc 1 z ⊆
          (Finset.Icc 1 z).filter (fun d : ℕ ↦ d.primeFactors ⊆ S_Δ) ∪
          (Finset.Icc 1 z).filter (fun d : ℕ ↦ multWeight δ d = 0) := by
        intro d hd
        by_cases hpf : d.primeFactors ⊆ S_Δ
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hd, hpf⟩)
        · apply Finset.mem_union_right
          refine Finset.mem_filter.mpr ⟨hd, ?_⟩
          obtain ⟨p, hpd, hp_not⟩ := Finset.not_subset.mp hpf
          have hp_pr := Nat.prime_of_mem_primeFactors hpd
          have hnot_fact : ¬ p ∣ w.factorial := fun h ↦
            hp_not (Finset.mem_union_left _
              (Nat.mem_primeFactors.mpr ⟨hp_pr, h, Nat.factorial_ne_zero w⟩))
          have hnot_E : ¬ p ∣ E_star_abs := fun h ↦
            hp_not (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp_pr, h, by omega⟩))
          have hγp : γ p = w := by
            dsimp [γ]; rw [ite_eq_right_iff.mpr (hnot_fact · |>.elim)]
            exact linearFormSolutionCount_cons_prime_eq hp_pr hnot_E
          have hδp : δ p = 0 := by dsimp [δ]; omega
          exact multWeight_eq_zero_of_mem_primeFactors δ hpd hδp
      have hsum_le1 : (∑ d ∈ Finset.Icc 1 z, (multWeight δ d : ℝ) / (d : ℝ)) ≤
          ∑ d ∈ (Finset.Icc 1 z).filter (fun d : ℕ ↦ d.primeFactors ⊆ S_Δ),
            (multWeight δ d : ℝ) / (d : ℝ) := by
        have hle_u : (∑ d ∈ Finset.Icc 1 z, (multWeight δ d : ℝ) / (d : ℝ)) ≤
            ∑ d ∈ (Finset.Icc 1 z).filter (fun d : ℕ ↦ d.primeFactors ⊆ S_Δ) ∪
              (Finset.Icc 1 z).filter (fun d : ℕ ↦ multWeight δ d = 0),
              (multWeight δ d : ℝ) / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_supp fun _ _ _ ↦ by positivity
        have hui := Finset.sum_union_inter
          (s₁ := (Finset.Icc 1 z).filter (fun d : ℕ ↦ d.primeFactors ⊆ S_Δ))
          (s₂ := (Finset.Icc 1 z).filter (fun d : ℕ ↦ multWeight δ d = 0))
          (f := fun d : ℕ ↦ (multWeight δ d : ℝ) / (d : ℝ))
        have hinter_nn : (0 : ℝ) ≤
            ∑ d ∈ (Finset.Icc 1 z).filter (fun d : ℕ ↦ d.primeFactors ⊆ S_Δ) ∩
              (Finset.Icc 1 z).filter (fun d : ℕ ↦ multWeight δ d = 0),
              (multWeight δ d : ℝ) / (d : ℝ) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        have hzero : (∑ d ∈ (Finset.Icc 1 z).filter (fun d : ℕ ↦ multWeight δ d = 0),
            (multWeight δ d : ℝ) / (d : ℝ)) = 0 :=
          Finset.sum_eq_zero fun d hd ↦ by simp [(Finset.mem_filter.mp hd).2]
        linarith
      have hprod_bound : (∑ d ∈ (Finset.Icc 1 z).filter (fun d : ℕ ↦ d.primeFactors ⊆ S_Δ),
          (multWeight δ d : ℝ) / (d : ℝ)) ≤
          ∏ p ∈ S_Δ, ((1 : ℝ) - 1 / (p : ℝ)) ^ (-(δ p : ℤ)) := by
        have hS_Δ_pr : ∀ p ∈ S_Δ, p.Prime := fun p hp ↦ by
          rcases Finset.mem_union.mp hp with hp1 | hp2
          · exact Nat.prime_of_mem_primeFactors hp1
          · exact Nat.prime_of_mem_primeFactors hp2
        refine (sum_multWeight_div_primeFactors_subset_le δ hS_Δ_pr z (S := S_Δ)).trans ?_
        refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
          fun p hp ↦ sum_range_multWeight_prime_pow_le δ (hS_Δ_pr p hp) z
      have hS_Δ_eq : S_Δ =
          w.factorial.primeFactors ∪ (E_star_abs.primeFactors \ w.factorial.primeFactors) :=
        Finset.union_sdiff_self_eq_union.symm
      rw [hS_Δ_eq, Finset.prod_union Finset.disjoint_sdiff] at hprod_bound
      have hfact_part : (∏ p ∈ w.factorial.primeFactors, ((1 : ℝ) - 1 / (p : ℝ)) ^ (-(δ p : ℤ))) =
          ((w.factorial : ℝ) / (w.factorial.totient : ℝ)) ^ (w - 1) := by
        rw [div_totient_eq_prod_primeFactors (Nat.factorial_ne_zero w), ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hpf : p ∣ w.factorial := Nat.dvd_of_mem_primeFactors hp
        have hδp : δ p = w - 1 := by dsimp [δ, γ]; simp [hpf]
        rw [hδp, zpow_neg, zpow_natCast, inv_pow]
      have hE_part : (∏ p ∈ E_star_abs.primeFactors \ w.factorial.primeFactors,
          ((1 : ℝ) - 1 / (p : ℝ)) ^ (-(δ p : ℤ))) ≤ E_prod := by
        dsimp [E_prod, E_star_abs]
        rw [prod_primeFactors_zpow_solutionCount_sub_eq hE hb]
        have hcongr : (∏ p ∈ E_star_abs.primeFactors \ w.factorial.primeFactors,
            ((1 : ℝ) - 1 / (p : ℝ)) ^ (-(δ p : ℤ))) =
            ∏ p ∈ E_star_abs.primeFactors \ w.factorial.primeFactors,
              ((1 : ℝ) - 1 / (p : ℝ)) ^
                ((Int.linearFormSolutionCount w a' b' p : ℤ) - (w : ℤ)) := by
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          have hnot_fact : ¬ p ∣ w.factorial := fun hd ↦
            (Finset.mem_sdiff.mp hp).2 (Nat.mem_primeFactors.mpr
              ⟨Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1,
                hd, Nat.factorial_ne_zero w⟩)
          have hγp : γ p = Int.linearFormSolutionCount w a' b' p := by
            dsimp [γ]; exact ite_eq_right_iff.mpr (hnot_fact · |>.elim)
          have hγ_le := (hγ_bounds p (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1)).2
          congr 1; dsimp [δ, w, a', b'] at hγp hγ_le ⊢; rw [hγp]; omega
        rw [hcongr]
        conv_rhs =>
          rw [← Finset.prod_sdiff
            (s₁ := E_star_abs.primeFactors \ w.factorial.primeFactors) Finset.sdiff_subset]
        refine le_mul_of_one_le_left (Finset.prod_nonneg fun p hp ↦ ?_)
          (Finset.prod_induction _ (fun x : ℝ ↦ 1 ≤ x)
            (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun p hp ↦ ?_)
        · have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
          have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
          have hpos : 0 < 1 - 1 / (p : ℝ) := by
            rw [sub_pos, one_div, inv_lt_one_iff₀]; exact Or.inr (by linarith)
          exact zpow_nonneg hpos.le _
        · have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
          have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
          have hpos : 0 < 1 - 1 / (p : ℝ) := by
            rw [sub_pos, one_div, inv_lt_one_iff₀]; exact Or.inr (by linarith)
          have hle1 : 1 - 1 / (p : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
          have hle_w := (linearFormSolutionCount_cons_prime_bounds hcop hp_pr).2
          exact one_le_zpow_of_nonpos₀ hpos hle1 (by omega)
      calc (∑ d ∈ Finset.Icc 1 z, (multWeight δ d : ℝ) / (d : ℝ))
          ≤ (∏ p ∈ w.factorial.primeFactors, ((1 : ℝ) - 1 / (p : ℝ)) ^ (-(δ p : ℤ))) *
              (∏ p ∈ E_star_abs.primeFactors \ w.factorial.primeFactors,
                ((1 : ℝ) - 1 / (p : ℝ)) ^ (-(δ p : ℤ))) := hsum_le1.trans (hS_Δ_eq ▸ hprod_bound)
        _ ≤ (((w.factorial : ℝ) / (w.factorial.totient : ℝ)) ^ (w - 1)) * E_prod := by
            rw [hfact_part]
            exact mul_le_mul_of_nonneg_left hE_part (by positivity)
    have hgamma_bound : (∑ k ∈ Finset.Icc 1 z, (multWeight γ k : ℝ) / (k : ℝ)) ≤
        ((w.factorial : ℝ) / (w.factorial.totient : ℝ)) * s.selbergSum z := by
      let L : ℕ → ℕ := fun k ↦ ∏ p ∈ k.primeFactors \ w.factorial.primeFactors, p
      have hL_info : ∀ k ∈ Finset.Icc 1 z, L k ∈ P.divisors.filter (fun l : ℕ ↦ l ≤ z) ∧
          ∃ u ∈ (Finset.Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors ⊆ w.factorial.primeFactors),
          ∃ w' ∈ (Finset.Icc 1 z).filter (fun w' : ℕ ↦ w'.primeFactors ⊆ (L k).primeFactors),
            k = u * (L k * w') := by
        intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hkz⟩
        have hk_ne0 : k ≠ 0 := by omega
        have hsubP : k.primeFactors \ w.factorial.primeFactors ⊆ P.primeFactors := fun p hp ↦ by
          rcases Finset.mem_sdiff.mp hp with ⟨hpk, hpf⟩
          have hp' := Nat.prime_of_mem_primeFactors hpk
          have hp_dvd : p ∣ P := by
            dsimp [P, S_P]
            exact Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp'.one_le,
              (Nat.le_of_dvd hk1 (Nat.dvd_of_mem_primeFactors hpk)).trans hkz⟩,
              hp', fun hd ↦ hpf (Nat.mem_primeFactors.mpr ⟨hp', hd, Nat.factorial_ne_zero w⟩)⟩)
          exact Nat.mem_primeFactors.mpr ⟨hp', hp_dvd, hP_sq.ne_zero⟩
        have hLk_dvd_k : L k ∣ k :=
          (Finset.prod_dvd_prod_of_subset _ _ id Finset.sdiff_subset).trans
            (Nat.prod_primeFactors_dvd k)
        have hLk_mem : L k ∈ P.divisors.filter (fun l : ℕ ↦ l ≤ z) := Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨(Finset.prod_dvd_prod_of_subset _ _ id hsubP).trans
            (Nat.prod_primeFactors_dvd P), hP_sq.ne_zero⟩, (Nat.le_of_dvd hk1 hLk_dvd_k).trans hkz⟩
        have hk_fac : (∏ p ∈ k.primeFactors, p ^ k.factorization p) = k :=
          Nat.prod_factorization_pow_eq_self hk_ne0
        let u : ℕ := ∏ p ∈ k.primeFactors ∩ w.factorial.primeFactors, p ^ k.factorization p
        let v : ℕ := ∏ p ∈ k.primeFactors \ w.factorial.primeFactors, p ^ k.factorization p
        have huv : u * v = k := by
          dsimp [u, v]
          rw [mul_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter _ _),
            Finset.sdiff_union_inter, hk_fac]
        have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at huv; omega
        have hv_pos : 1 ≤ v := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at huv; omega
        have hLk_dvd_v : L k ∣ v :=
          Finset.prod_dvd_prod_of_dvd id (fun p ↦ p ^ k.factorization p) fun p hp ↦ by
            have hpk := (Finset.mem_sdiff.mp hp).1
            exact dvd_pow_self p (Nat.Prime.factorization_pos_of_dvd
              (Nat.prime_of_mem_primeFactors hpk) hk_ne0 (Nat.dvd_of_mem_primeFactors hpk)).ne'
        let w' : ℕ := v / L k
        have hvw : L k * w' = v := Nat.mul_div_cancel' hLk_dvd_v
        have hw'_pos : 1 ≤ w' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hvw; omega
        have hLk_pos : 1 ≤ L k := Nat.pos_of_dvd_of_pos hLk_dvd_v hv_pos
        have hv_le : v ≤ z := (Nat.le_mul_of_pos_left v hu_pos).trans (huv ▸ hkz)
        have hw'_le : w' ≤ z := (Nat.le_mul_of_pos_left w' hLk_pos).trans (hvw ▸ hv_le)
        have hprod_pf : ∀ S : Finset ℕ, S ⊆ k.primeFactors →
            (∏ p ∈ S, p ^ k.factorization p).primeFactors ⊆ S := fun S hS p hp ↦ by
          have hp_pr := Nat.prime_of_mem_primeFactors hp
          rcases (hp_pr.prime.dvd_finsetProd_iff (fun q ↦ q ^ k.factorization q)).mp
            (Nat.dvd_of_mem_primeFactors hp) with ⟨q, hq, hpq⟩
          have hpeq : p = q := ((Nat.prime_of_mem_primeFactors (hS hq)).dvd_iff_eq
            hp_pr.ne_one |>.mp (hp_pr.dvd_of_dvd_pow hpq)).symm
          exact hpeq ▸ hq
        have hu_pf : u.primeFactors ⊆ w.factorial.primeFactors :=
          (hprod_pf _ Finset.inter_subset_left).trans Finset.inter_subset_right
        have hw'_pf : w'.primeFactors ⊆ (L k).primeFactors := fun p hp ↦ by
          have hp_pr := Nat.prime_of_mem_primeFactors hp
          have hp_sdiff := hprod_pf _ Finset.sdiff_subset
            (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hLk_dvd_v) (by omega) hp)
          exact Nat.mem_primeFactors.mpr
            ⟨hp_pr, Finset.dvd_prod_of_mem id hp_sdiff, by omega⟩
        exact ⟨hLk_mem,
          u, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu_pos,
            (Nat.le_mul_of_pos_right u hv_pos).trans (huv ▸ hkz)⟩, hu_pf⟩,
          w', Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hw'_pos, hw'_le⟩, hw'_pf⟩,
          by rw [hvw, huv]⟩
      rw [← Finset.sum_fiberwise_of_maps_to (fun k hk ↦ (hL_info k hk).1),
        BoundingSieve.selbergSum_def, Int.linearFormsBoundingSieve_prodPrimes, Finset.mul_sum]
      refine Finset.sum_le_sum fun l hl ↦ ?_
      have hl_dvd_P : l ∣ P := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1
      have hl_sq : Squarefree l := hP_sq.squarefree_of_dvd hl_dvd_P
      let U_w := (Finset.Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors ⊆ w.factorial.primeFactors)
      let W_l := (Finset.Icc 1 z).filter (fun w' : ℕ ↦ w'.primeFactors ⊆ l.primeFactors)
      have hsub_img : (Finset.Icc 1 z).filter (fun k ↦ L k = l) ⊆
          (U_w ×ˢ W_l).image (fun uw : ℕ × ℕ ↦ uw.1 * (l * uw.2)) := fun k hk ↦ by
        rcases Finset.mem_filter.mp hk with ⟨hkI, hLk_eq⟩
        rcases (hL_info k hkI).2 with ⟨u, hu, w', hw', hk_eq⟩
        rw [hLk_eq] at hw' hk_eq
        exact Finset.mem_image.mpr ⟨(u, w'), Finset.mem_product.mpr ⟨hu, hw'⟩, hk_eq.symm⟩
      calc ∑ k ∈ (Finset.Icc 1 z).filter (fun k ↦ L k = l), (multWeight γ k : ℝ) / (k : ℝ)
          ≤ ∑ uw ∈ U_w ×ˢ W_l,
              ((multWeight γ (uw.1 * (l * uw.2)) : ℝ) / ((uw.1 * (l * uw.2) : ℕ) : ℝ)) :=
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ ↦ by positivity).trans
              (Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity)
        _ = ∑ uw ∈ U_w ×ˢ W_l,
              (((multWeight γ uw.1 : ℝ) / (uw.1 : ℝ)) *
                ((multWeight γ (l * uw.2) : ℝ) / ((l * uw.2 : ℕ) : ℝ))) := by
            refine Finset.sum_congr rfl fun ⟨u, w'⟩ huw ↦ ?_
            rcases Finset.mem_product.mp huw with ⟨hu, hw'⟩
            have hu_pf := (Finset.mem_filter.mp hu).2
            have hw'_pf := (Finset.mem_filter.mp hw').2
            have hcop_ulw : u.Coprime (l * w') := by
              refine Nat.coprime_of_dvd fun p hp_pr hpu hplw ↦ ?_
              have hpf : p ∣ w.factorial := Nat.dvd_of_mem_primeFactors (hu_pf
                (Nat.mem_primeFactors.mpr ⟨hp_pr, hpu, by
                  have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1; omega⟩))
              have hpl : p ∣ l := by
                rcases hp_pr.dvd_mul.mp hplw with h1 | h2
                · exact h1
                · exact Nat.dvd_of_mem_primeFactors
                    (hw'_pf (Nat.mem_primeFactors.mpr ⟨hp_pr, h2, by
                      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hw').1).1; omega⟩))
              have hpP : p ∣ P := hpl.trans hl_dvd_P
              have hw_lt := (hP_prime_props p hp_pr hpP).1
              exact Nat.not_lt.mpr (prime_le_of_dvd_factorial hp_pr hpf) hw_lt
            rw [multWeight_mul_of_coprime γ hcop_ulw, Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]
        _ = (∑ u ∈ U_w, (multWeight γ u : ℝ) / (u : ℝ)) *
              (∑ w' ∈ W_l, (multWeight γ (l * w') : ℝ) / ((l * w' : ℕ) : ℝ)) := by
            rw [Finset.sum_product]; simp only [← Finset.mul_sum, ← Finset.sum_mul]
        _ ≤ ((w.factorial : ℝ) / (w.factorial.totient : ℝ)) * s.selbergTerms l := by
            have h1 : (∑ u ∈ U_w, (multWeight γ u : ℝ) / (u : ℝ)) ≤
                (w.factorial : ℝ) / (w.factorial.totient : ℝ) := by
              have hu_eq : ∀ u ∈ U_w, (multWeight γ u : ℝ) / (u : ℝ) = (u : ℝ)⁻¹ := fun u hu ↦ by
                have hu1 : 1 ≤ u := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
                have hu_pf := (Finset.mem_filter.mp hu).2
                have hmw_u : multWeight γ u = 1 :=
                  multWeight_eq_one_of_forall_mem_primeFactors γ hu1 fun p hp ↦ by
                    have hpf : p ∣ w.factorial := Nat.dvd_of_mem_primeFactors (hu_pf hp)
                    dsimp [γ]; simp [hpf]
                rw [hmw_u, Nat.cast_one, one_div]
              rw [Finset.sum_congr rfl hu_eq,
                div_totient_eq_prod_primeFactors (Nat.factorial_ne_zero w)]
              refine (Finset.sum_inv_primeFactors_subset_le
                (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) z).trans_eq ?_
              exact Finset.prod_congr rfl fun _ _ ↦ by rw [one_div]
            have h2 : (∑ w' ∈ W_l, (multWeight γ (l * w') : ℝ) / ((l * w' : ℕ) : ℝ)) ≤
                s.selbergTerms l := by
              let G_l : (∀ p ∈ l.primeFactors, ℕ) → ℕ :=
                fun f ↦ ∏ p ∈ l.primeFactors.attach, p.1 ^ f p.1 p.2
              have hsub_G : W_l ⊆
                  (l.primeFactors.pi fun _ ↦ Finset.range (z + 1)).image G_l := fun w' hw' ↦ by
                rcases Finset.mem_filter.mp hw' with ⟨hw'I, hw'l⟩
                rcases Finset.mem_Icc.mp hw'I with ⟨hw'1, hw'z⟩
                refine Finset.mem_image.mpr ⟨fun p _ ↦ w'.factorization p,
                  Finset.mem_pi.mpr fun p hp ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
                    (((Nat.lt_pow_self (Nat.prime_of_mem_primeFactors hp).one_lt).le.trans
                      (Nat.le_of_dvd hw'1 (Nat.ordProj_dvd w' p))).trans hw'z)), ?_⟩
                dsimp [G_l]
                rw [Finset.prod_attach l.primeFactors (fun p ↦ p ^ w'.factorization p),
                  ← Finset.prod_subset hw'l fun p _ hnot ↦ by
                    rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]]
                exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
              have hG_eval : ∀ f ∈ l.primeFactors.pi (fun _ ↦ Finset.range (z + 1)),
                  (multWeight γ (l * G_l f) : ℝ) / ((l * G_l f : ℕ) : ℝ) =
                    ∏ p ∈ l.primeFactors.attach,
                      (multWeight γ (p.1 ^ (f p.1 p.2 + 1)) : ℝ) /
                        ((p.1 : ℝ) ^ (f p.1 p.2 + 1)) := by
                intro f _
                have hcop_pair : Pairwise
                    (Function.onFun Nat.Coprime fun p : {p // p ∈ l.primeFactors} ↦
                      p.1 ^ (f p.1 p.2 + 1)) := by
                  intro p₁ p₂ hne
                  have hp1 := Nat.prime_of_mem_primeFactors p₁.2
                  have hp2 := Nat.prime_of_mem_primeFactors p₂.2
                  have hne' : p₁.1 ≠ p₂.1 := fun h ↦ hne (Subtype.ext h)
                  exact ((Nat.coprime_primes hp1 hp2).mpr hne').pow _ _
                have hlG_eq : l * G_l f =
                    ∏ p ∈ l.primeFactors.attach, p.1 ^ (f p.1 p.2 + 1) := by
                  dsimp [G_l]
                  conv_lhs =>
                    arg 1
                    rw [← Nat.prod_primeFactors_of_squarefree hl_sq]
                  rw [← Finset.prod_attach l.primeFactors (fun p ↦ p), ← Finset.prod_mul_distrib]
                  exact Finset.prod_congr rfl fun p _ ↦ by rw [← pow_succ']
                rw [hlG_eq]
                have hmw : multWeight γ (∏ p ∈ l.primeFactors.attach, p.1 ^ (f p.1 p.2 + 1)) =
                    ∏ p ∈ l.primeFactors.attach, multWeight γ (p.1 ^ (f p.1 p.2 + 1)) := by
                  induction l.primeFactors.attach using Finset.cons_induction with
                  | empty => simp [multWeight_one]
                  | cons a T haT ih =>
                    rw [Finset.prod_cons, Finset.prod_cons, multWeight_mul_of_coprime, ih]
                    exact Nat.Coprime.prod_right fun b hb ↦ hcop_pair (fun h ↦ haT (h ▸ hb))
                rw [hmw, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
                exact Finset.prod_congr rfl fun p _ ↦ by rw [Nat.cast_pow]
              calc ∑ w' ∈ W_l, (multWeight γ (l * w') : ℝ) / ((l * w' : ℕ) : ℝ)
                  ≤ ∑ w' ∈ (l.primeFactors.pi fun _ ↦ Finset.range (z + 1)).image G_l,
                      (multWeight γ (l * w') : ℝ) / ((l * w' : ℕ) : ℝ) :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub_G fun _ _ _ ↦ by positivity
                _ ≤ ∑ f ∈ l.primeFactors.pi fun _ ↦ Finset.range (z + 1),
                      (multWeight γ (l * G_l f) : ℝ) / ((l * G_l f : ℕ) : ℝ) :=
                    Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity
                _ = ∑ f ∈ l.primeFactors.pi fun _ ↦ Finset.range (z + 1),
                      ∏ p ∈ l.primeFactors.attach,
                        (multWeight γ (p.1 ^ (f p.1 p.2 + 1)) : ℝ) /
                          ((p.1 : ℝ) ^ (f p.1 p.2 + 1)) :=
                    Finset.sum_congr rfl hG_eval
                _ = ∏ p ∈ l.primeFactors,
                      ∑ e ∈ Finset.range (z + 1),
                        (multWeight γ (p ^ (e + 1)) : ℝ) / ((p : ℝ) ^ (e + 1)) := by
                    rw [Finset.prod_sum]
                _ ≤ s.selbergTerms l := by
                    rw [hselbergTerms_eq l hl_dvd_P]
                    refine Finset.prod_le_prod₀
                      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) fun p hp ↦ ?_
                    have hp_pr := Nat.prime_of_mem_primeFactors hp
                    have hpP := (Nat.dvd_of_mem_primeFactors hp).trans hl_dvd_P
                    rcases hP_prime_props p hp_pr hpP with ⟨hw_lt_p, _, hω_le_w⟩
                    have hnot_fact : ¬ p ∣ w.factorial := fun hd ↦
                      Nat.not_lt.mpr (prime_le_of_dvd_factorial hp_pr hd) hw_lt_p
                    have hγp : γ p = Int.linearFormSolutionCount w a' b' p := by
                      dsimp [γ]; exact ite_eq_right_iff.mpr (hnot_fact · |>.elim)
                    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
                    have hω_lt_p : (Int.linearFormSolutionCount w a' b' p : ℝ) < (p : ℝ) := by
                      exact_mod_cast Nat.lt_of_le_of_lt hω_le_w hw_lt_p
                    have hp_inv_le1 : (p : ℝ)⁻¹ ≤ 1 :=
                      inv_le_one_of_one_le₀ (by exact_mod_cast hp_pr.one_le)
                    have hbern : 1 - (Int.linearFormSolutionCount w a' b' p : ℝ) / (p : ℝ) ≤
                        (1 - (p : ℝ)⁻¹) ^ (Int.linearFormSolutionCount w a' b' p) := by
                      simpa [div_eq_mul_inv] using
                        one_sub_mul_le_one_sub_pow (by positivity) hp_inv_le1 _
                    have hbern_pos :
                        0 < 1 - (Int.linearFormSolutionCount w a' b' p : ℝ) / (p : ℝ) := by
                      rw [sub_pos, div_lt_iff₀ hp_pos]; linarith
                    have hsum_shift : 1 + ∑ e ∈ Finset.range (z + 1),
                        (multWeight γ (p ^ (e + 1)) : ℝ) / ((p : ℝ) ^ (e + 1)) =
                        ∑ e ∈ Finset.range (z + 2),
                          (multWeight γ (p ^ e) : ℝ) / ((p : ℝ) ^ e) := by
                      rw [show z + 2 = (z + 1) + 1 from rfl,
                        Finset.sum_range_succ'
                          (fun e ↦ (multWeight γ (p ^ e) : ℝ) / ((p : ℝ) ^ e)) (z + 1),
                        pow_zero, multWeight_one]
                      simp [add_comm]
                    have hgeom := sum_range_multWeight_prime_pow_le γ hp_pr (z + 1)
                    rw [hγp, zpow_neg, zpow_natCast, one_div] at hgeom
                    have hinv_le : ((1 - (p : ℝ)⁻¹) ^ (Int.linearFormSolutionCount w a' b' p))⁻¹ ≤
                        (1 - (Int.linearFormSolutionCount w a' b' p : ℝ) / (p : ℝ))⁻¹ :=
                      inv_anti₀ hbern_pos hbern
                    have h_one_add : 1 + ((Int.linearFormSolutionCount w a' b' p : ℝ) / (p : ℝ)) *
                        (1 - (Int.linearFormSolutionCount w a' b' p : ℝ) / (p : ℝ))⁻¹ =
                        (1 - (Int.linearFormSolutionCount w a' b' p : ℝ) / (p : ℝ))⁻¹ := by
                      field_simp [hbern_pos.ne']; ring
                    linarith
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
    calc ∑ m ∈ Finset.Icc 1 z, (multiDivisorCount w m : ℝ) / (m : ℝ)
        ≤ (∑ d ∈ Finset.Icc 1 z, (multWeight δ d : ℝ) / (d : ℝ)) *
            (∑ k ∈ Finset.Icc 1 z, (multWeight γ k : ℝ) / (k : ℝ)) := hconv_sum
      _ ≤ ((((w.factorial : ℝ) / (w.factorial.totient : ℝ)) ^ (w - 1)) * E_prod) *
            (((w.factorial : ℝ) / (w.factorial.totient : ℝ)) * s.selbergSum z) :=
          mul_le_mul hdelta_bound hgamma_bound
            (Finset.sum_nonneg fun _ _ ↦ by positivity)
            ((Finset.sum_nonneg fun _ _ ↦ by positivity).trans hdelta_bound)
      _ = ((((w.factorial : ℝ) / (w.factorial.totient : ℝ)) ^ (w - 1)) *
            ((w.factorial : ℝ) / (w.factorial.totient : ℝ))) * E_prod * s.selbergSum z := by ring
      _ = (C_fact * E_prod) * s.selbergSum z := by
          have hw_sub : w - 1 + 1 = w := Nat.sub_add_cancel hw_pos
          have hpow : ((w.factorial : ℝ) / (w.factorial.totient : ℝ)) ^ (w - 1) *
              ((w.factorial : ℝ) / (w.factorial.totient : ℝ)) = C_fact := by
            calc ((w.factorial : ℝ) / (w.factorial.totient : ℝ)) ^ (w - 1) *
                  ((w.factorial : ℝ) / (w.factorial.totient : ℝ))
                = ((w.factorial : ℝ) / (w.factorial.totient : ℝ)) ^ (w - 1 + 1) :=
                  (pow_succ _ _).symm
              _ = C_fact := by dsimp [C_fact]; rw [hw_sub]
          rw [hpow]
  have hS_pos : 0 < s.selbergSum z := zero_lt_one.trans_le (s.one_le_selbergSum hz_ge1)
  have hmain_term : y / s.selbergSum z ≤
      C_fact * ((4 * (w : ℝ) ^ 2) ^ w) * E_prod * (y / (Real.log y) ^ w) := by
    have hlog_pow_le : (Real.log y / (4 * (w : ℝ) ^ 2)) ^ w ≤ (C_fact * E_prod) * s.selbergSum z :=
      (pow_le_pow_left₀ (by positivity) hlog_z₀_ge w).trans hselberg_lower
    rw [div_pow] at hlog_pow_le
    rw [div_le_iff₀ hS_pos]
    calc y = ((4 * (w : ℝ) ^ 2) ^ w / (Real.log y) ^ w) *
            (y * ((Real.log y) ^ w / (4 * (w : ℝ) ^ 2) ^ w)) := by field_simp [hlogy_pos.ne']
      _ ≤ ((4 * (w : ℝ) ^ 2) ^ w / (Real.log y) ^ w) *
            (y * ((C_fact * E_prod) * s.selbergSum z)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlog_pow_le (by positivity)) (by positivity)
      _ = C_fact * ((4 * (w : ℝ) ^ 2) ^ w) * E_prod * (y / (Real.log y) ^ w) * s.selbergSum z := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  have hlog_pow_half : ∀ k : ℕ, 1 ≤ k →
      y ^ (1 / 2 : ℝ) * (Real.log y) ^ k ≤ ((2 * (k : ℝ)) ^ k * (k.factorial : ℝ)) * y := by
    intro k hk1
    let t : ℝ := Real.log (y ^ (1 / (2 * (k : ℝ))))
    have ht_nn : 0 ≤ t := Real.log_nonneg (Real.one_le_rpow (by linarith) (by positivity))
    have hlog_t : Real.log y = (2 * (k : ℝ)) * t := by
      dsimp [t]; rw [Real.log_rpow hy_pos]; field_simp
    have hexp_t : Real.exp t ≤ y ^ (1 / 2 : ℝ) := by
      dsimp [t]; rw [Real.exp_log (Real.rpow_pos_of_pos hy_pos _)]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ 2 * k))
    have hpow_fac := Real.pow_div_factorial_le_exp t ht_nn k
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    rw [div_le_iff₀ hfac_pos] at hpow_fac
    have hlog_k : (Real.log y) ^ k ≤ ((2 * (k : ℝ)) ^ k * (k.factorial : ℝ)) * y ^ (1 / 2 : ℝ) := by
      calc (Real.log y) ^ k
          = ((2 * (k : ℝ)) * t) ^ k := by rw [hlog_t]
        _ = (2 * (k : ℝ)) ^ k * t ^ k := mul_pow _ _ _
        _ ≤ (2 * (k : ℝ)) ^ k * (Real.exp t * (k.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_fac (by positivity)
        _ ≤ (2 * (k : ℝ)) ^ k * (y ^ (1 / 2 : ℝ) * (k.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_t hfac_pos.le)
              (by positivity)
        _ = ((2 * (k : ℝ)) ^ k * (k.factorial : ℝ)) * y ^ (1 / 2 : ℝ) := by ring
    have hy_half_mul : y ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) = y := by
      rw [← Real.rpow_add hy_pos]; norm_num
    calc y ^ (1 / 2 : ℝ) * (Real.log y) ^ k
        ≤ y ^ (1 / 2 : ℝ) * (((2 * (k : ℝ)) ^ k * (k.factorial : ℝ)) * y ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_k (by positivity)
      _ = ((2 * (k : ℝ)) ^ k * (k.factorial : ℝ)) * (y ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ)) := by ring
      _ = ((2 * (k : ℝ)) ^ k * (k.factorial : ℝ)) * y := by rw [hy_half_mul]
  have hrem_bound :
      (∑ d₁ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
        ∑ d₂ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
          (Int.linearFormSolutionCount w a' b' (d₁.lcm d₂) : ℝ)) ≤
        C_rem * (y / (Real.log y) ^ w) := by
    have hsum_d : (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
        (multiDivisorCount w d : ℝ)) ≤ (z : ℝ) * (1 + Real.log (z : ℝ)) ^ w := by
      have hsub_Icc : P.divisors.filter (fun d : ℕ ↦ d ≤ z) ⊆ Finset.Icc 1 z := fun d hd ↦
        Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1,
          (Finset.mem_filter.mp hd).2⟩
      have h1 : (∑ d ∈ Finset.Icc 1 z, (multiDivisorCount w d : ℝ)) ≤
          (z : ℝ) * ∑ d ∈ Finset.Icc 1 z, (multiDivisorCount w d : ℝ) / (d : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun d hd ↦ ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hdz : (d : ℝ) ≤ (z : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).2
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        calc (multiDivisorCount w d : ℝ)
            = (d : ℝ) * ((multiDivisorCount w d : ℝ) / (d : ℝ)) := by field_simp [hd_pos.ne']
          _ ≤ (z : ℝ) * ((multiDivisorCount w d : ℝ) / (d : ℝ)) :=
              mul_le_mul_of_nonneg_right hdz (by positivity)
      have h2 : (∑ d ∈ Finset.Icc 1 z, (multiDivisorCount w d : ℝ) / (d : ℝ)) ≤
          (1 + Real.log (z : ℝ)) ^ w :=
        (sum_multiDivisorCount_div_le_harmonic_pow g z).trans
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
            (sum_Icc_inv_le_one_add_log hz_ge1) w)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ ↦ by positivity).trans
        (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
    have hdouble_le :
        (∑ d₁ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
          ∑ d₂ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
            (Int.linearFormSolutionCount w a' b' (d₁.lcm d₂) : ℝ)) ≤
          ((z : ℝ) * (1 + Real.log (z : ℝ)) ^ w) ^ 2 := by
      have hterm_le : ∀ d₁ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
          ∀ d₂ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
            (Int.linearFormSolutionCount w a' b' (d₁.lcm d₂) : ℝ) ≤
              (multiDivisorCount w d₁ : ℝ) * (multiDivisorCount w d₂ : ℝ) := by
        intro d₁ hd₁ d₂ hd₂
        have hd₁P : d₁ ∣ P := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₁).1
        have hd₂P : d₂ ∣ P := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₂).1
        have hlcmP : d₁.lcm d₂ ∣ P := Nat.lcm_dvd hd₁P hd₂P
        have hprod_pos : 1 ≤ d₁ * d₂ :=
          Nat.mul_pos (Nat.pos_of_dvd_of_pos hd₁P hP_pos) (Nat.pos_of_dvd_of_pos hd₂P hP_pos)
        exact_mod_cast (hsol_le_tau (d₁.lcm d₂) hlcmP).trans
          ((multiDivisorCount_le_of_dvd w hprod_pos (Nat.lcm_dvd_mul d₁ d₂)).trans
            (multiDivisorCount_mul_le w d₁ d₂))
      calc (∑ d₁ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
              ∑ d₂ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
                (Int.linearFormSolutionCount w a' b' (d₁.lcm d₂) : ℝ))
          ≤ ∑ d₁ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
              ∑ d₂ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
                (multiDivisorCount w d₁ : ℝ) * (multiDivisorCount w d₂ : ℝ) :=
            Finset.sum_le_sum fun d₁ hd₁ ↦ Finset.sum_le_sum fun d₂ hd₂ ↦ hterm_le d₁ hd₁ d₂ hd₂
        _ = (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z), (multiDivisorCount w d : ℝ)) ^ 2 := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
        _ ≤ ((z : ℝ) * (1 + Real.log (z : ℝ)) ^ w) ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_d 2
    have hlogR : Real.log R = Real.log y / (2 * (w : ℝ)) := by
      dsimp [R]; rw [Real.log_rpow hy_pos]; ring
    have h1_log_le : 1 + Real.log (z : ℝ) ≤ (2 * (w : ℝ) + 1) * Real.log y := by
      have hlogz_le : Real.log (z : ℝ) ≤ Real.log R := Real.log_le_log hz_pos hz_le_R
      have h1_le : 1 ≤ 2 * Real.log y := by linarith [Real.log_two_gt_d9]
      have hlogR_le : Real.log R ≤ Real.log y := by
        rw [hlogR]; exact div_le_self hlogy_pos.le (by exact_mod_cast (by omega : 1 ≤ 2 * w))
      have hw_ge2R : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw_ge2
      nlinarith
    have hR_sq_le : R ^ 2 ≤ y ^ (1 / 2 : ℝ) := by
      have hR_sq : R ^ 2 = y ^ (1 / (w : ℝ)) := by
        dsimp [R]; rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hy_pos.le]
        congr 1; push_cast; field_simp
      rw [hR_sq]; refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hw_ge2)
    calc (∑ d₁ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
            ∑ d₂ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
              (Int.linearFormSolutionCount w a' b' (d₁.lcm d₂) : ℝ))
        ≤ ((z : ℝ) * (1 + Real.log (z : ℝ)) ^ w) ^ 2 := hdouble_le
      _ = (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ (2 * w) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ R ^ 2 * ((2 * (w : ℝ) + 1) * Real.log y) ^ (2 * w) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hz_le_R 2)
            (pow_le_pow_left₀ (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (z : ℝ) by
              exact_mod_cast hz_ge1)]) h1_log_le (2 * w))
            (by positivity) (by positivity)
      _ ≤ y ^ (1 / 2 : ℝ) * ((2 * (w : ℝ) + 1) ^ (2 * w) * (Real.log y) ^ (2 * w)) := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right hR_sq_le (by positivity)
      _ = (2 * (w : ℝ) + 1) ^ (2 * w) * (y ^ (1 / 2 : ℝ) * (Real.log y) ^ (3 * w)) /
            (Real.log y) ^ w := by
          have hpow3 : (Real.log y) ^ (3 * w) = (Real.log y) ^ (2 * w) * (Real.log y) ^ w := by
            rw [← pow_add]; congr 1; omega
          rw [hpow3]; field_simp [hlogy_pos.ne']
      _ ≤ (2 * (w : ℝ) + 1) ^ (2 * w) *
            (((6 * (w : ℝ)) ^ (3 * w) * ((3 * w).factorial : ℝ)) * y) / (Real.log y) ^ w := by
          have h3w := hlog_pow_half (3 * w) (by omega)
          have hcast3 : (2 * ((3 * w : ℕ) : ℝ)) ^ (3 * w) = (6 * (w : ℝ)) ^ (3 * w) := by
            push_cast; ring
          rw [hcast3] at h3w; gcongr
      _ = C_rem * (y / (Real.log y) ^ w) := by dsimp [C_rem]; ring
  have hlin_bound : ((w * z : ℕ) : ℝ) ≤ C_lin * (y / (Real.log y) ^ w) := by
    have hR_le_half : R ≤ y ^ (1 / 2 : ℝ) := by
      dsimp [R]; refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ 2 * w))
    push_cast
    calc (w : ℝ) * (z : ℝ)
        ≤ (w : ℝ) * R := mul_le_mul_of_nonneg_left hz_le_R (by positivity)
      _ ≤ (w : ℝ) * y ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hR_le_half (by positivity)
      _ = (w : ℝ) * (y ^ (1 / 2 : ℝ) * (Real.log y) ^ w) / (Real.log y) ^ w := by
          field_simp [hlogy_pos.ne']
      _ ≤ (w : ℝ) * (((2 * (w : ℝ)) ^ w * (w.factorial : ℝ)) * y) / (Real.log y) ^ w := by
          have hw_bound := hlog_pow_half w hw_pos; gcongr
      _ = C_lin * (y / (Real.log y) ^ w) := by dsimp [C_lin]; ring
  have hP_le_z : ∀ p : ℕ, p.Prime → p ∣ P → p ≤ z := by
    intro p hp hpP
    rcases (hp.prime.dvd_finsetProd_iff id).mp hpP with ⟨r, hrS, hpr⟩
    have hpeq : p = r := ((Finset.mem_filter.mp hrS).2.1.dvd_iff_eq hp.ne_one).mp hpr |>.symm
    exact hpeq ▸ (Finset.mem_Icc.mp (Finset.mem_filter.mp hrS).1).2
  have ha'_ne0 : ∀ i : Fin w, a' i ≠ 0 :=
    Fin.forall_fin_succ.mpr ⟨one_ne_zero, fun i ↦ by simpa [a'] using hq_ne0 i⟩
  have hsift1 : (Int.primeLinearFormsCount g q b y : ℝ) ≤
      ((w * z : ℕ) : ℝ) + (Int.linearFormsSiftedCount w a' b' y P : ℝ) := by
    rw [Int.primeLinearFormsCount_eq_linearFormsPrimeCount_cons]
    exact_mod_cast Int.linearFormsPrimeCount_le_mul_add_siftedCount_of_dvd_le w ha'_ne0 y hP_le_z
  have hsift2 := Int.linearFormsSiftedCount_le_div_selbergSum_add w a' b' y P hP_sq
    hpos_sieve hlt_sieve hz_ge1
  rw [max_eq_left hy_pos.le] at hsift2
  have hprod_ge1 : 1 ≤ C_fact * E_prod := by
    have hC_ge1 : 1 ≤ C_fact := one_le_pow₀ ((one_le_div
      (by exact_mod_cast Nat.totient_pos.mpr (Nat.factorial_pos w))).mpr
      (by exact_mod_cast Nat.totient_le w.factorial))
    have hE_prod_ge1 : 1 ≤ E_prod := by
      dsimp [E_prod]; rw [prod_primeFactors_zpow_solutionCount_sub_eq hE hb]
      refine Finset.prod_induction _ (fun x : ℝ ↦ 1 ≤ x)
        (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun p hp ↦ ?_
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      have hpos : 0 < 1 - 1 / (p : ℝ) := by
        rw [sub_pos, one_div, inv_lt_one_iff₀]; exact Or.inr (by linarith)
      have hle_w := (linearFormSolutionCount_cons_prime_bounds hcop hp_pr).2
      exact one_le_zpow_of_nonpos₀ hpos (sub_le_self 1 (by positivity)) (by omega)
    exact one_le_mul_of_one_le_of_one_le hC_ge1 hE_prod_ge1
  calc (Int.primeLinearFormsCount g q b y : ℝ)
      ≤ ((w * z : ℕ) : ℝ) + (Int.linearFormsSiftedCount w a' b' y P : ℝ) := hsift1
    _ ≤ C_lin * (y / (Real.log y) ^ w) + (C_fact * ((4 * (w : ℝ) ^ 2) ^ w) * E_prod *
          (y / (Real.log y) ^ w) + C_rem * (y / (Real.log y) ^ w)) := by linarith
    _ ≤ (C_fact * E_prod) * C_lin * (y / (Real.log y) ^ w) +
        (C_fact * E_prod) * ((4 * (w : ℝ) ^ 2) ^ w) * (y / (Real.log y) ^ w) +
        (C_fact * E_prod) * C_rem * (y / (Real.log y) ^ w) := by
        have h1 : (C_lin + C_rem) * (y / (Real.log y) ^ w) ≤ _ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hprod_ge1)
            (by positivity)
        linarith
    _ = C_tot * E_prod * (y / (Real.log y) ^ w) := by dsimp [C_tot]; ring

/-- Counterexample showing `∀ i, b i ≠ 0` is required in Lemma 3.2 (`Ding-Li.tex:331-345`):
at $g = 1, q_0 = 1, b_0 = 0$, $E = 1 \neq 0$ and the count is $\pi(y) \gg y / \log y$, whereas
Mathlib's totalized `Nat.primeFactors 0 = ∅` gives right-hand side $C y / (\log y)^2$. -/
theorem not_primeLinearFormsCount_le_eulerProd_of_b_eq_zero :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y →
      (Int.primeLinearFormsCount 1 (fun _ ↦ 1) (fun _ ↦ 0) y : ℝ) ≤
        C *
          (∏ p ∈ (Int.linearFormDiscriminant 1 (fun _ ↦ 1) (fun _ ↦ 0)).natAbs.primeFactors,
            ((1 : ℝ) - 1 / (p : ℝ)) ^
              ((Int.linearFormSolutionCount 1 (fun _ ↦ 1) (fun _ ↦ 0) p : ℤ) - (1 : ℤ))) *
          (∏ p ∈ (∏ _i : Fin 1, (0 : ℤ)).natAbs.primeFactors,
            ((1 : ℝ) - 1 / (p : ℝ)) ^ (-1 : ℤ)) *
          (y / (Real.log y) ^ (1 + 1)) := by
  rintro ⟨C, _, hbound⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let n : ℕ := ⌈Real.exp (C / Real.log 2)⌉₊ + 4
  have hn4 : 4 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h1 := hbound (n : ℝ) (by exact_mod_cast (by omega : 2 ≤ n))
  have hdisc : Int.linearFormDiscriminant 1 (fun _ ↦ 1) (fun _ ↦ 0) = 1 := by
    have : IsEmpty {p : Fin 1 × Fin 1 // p.1 < p.2} := ⟨fun ⟨⟨i, j⟩, hij⟩ ↦ by omega⟩
    simp [Int.linearFormDiscriminant_def]
  have hcnt : Int.primeLinearFormsCount 1 (fun _ ↦ 1) (fun _ ↦ 0) (n : ℝ) =
      Nat.primeCounting n := by
    rw [Int.primeLinearFormsCount_def]
    have hset : Int.primeLinearFormsFinset 1 (fun _ ↦ 1) (fun _ ↦ 0) (n : ℝ) =
        Nat.primesLE n := by
      ext p
      simp only [Int.mem_primeLinearFormsFinset_iff, Nat.mem_primesLE, Nat.floor_natCast,
        one_mul, add_zero]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.2, h2.1⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h2.one_le, h1⟩, h2, fun _ ↦ ?_⟩⟩
      exact ⟨p, h2, rfl⟩
    rw [hset, Nat.primesLE_card_eq_primeCounting]
  rw [hcnt, hdisc] at h1
  simp only [Int.natAbs_one, Nat.primeFactors_one, Finset.prod_empty, Finset.univ_unique,
    Fin.default_eq_zero, Finset.prod_singleton, Int.natAbs_zero, Nat.primeFactors_zero,
    mul_one] at h1
  have hpi := Chebyshev.pi_ge_of_four_le hn4
  have hle : (n : ℝ) * Real.log 2 / Real.log (n : ℝ) ≤
      C * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := hpi.trans h1
  have hmul : (n : ℝ) * (Real.log (n : ℝ) * Real.log 2) ≤ (n : ℝ) * C := by
    have := mul_le_mul_of_nonneg_right hle (pow_pos hlogn_pos 2).le
    have h1_eq : (n : ℝ) * Real.log 2 / Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ 2 =
        (n : ℝ) * (Real.log (n : ℝ) * Real.log 2) := by field_simp [hlogn_pos.ne']
    have h2_eq : C * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * (Real.log (n : ℝ)) ^ 2 = (n : ℝ) * C := by
      field_simp [hlogn_pos.ne']
    linarith
  have hlog_le_C : Real.log (n : ℝ) * Real.log 2 ≤ C := le_of_mul_le_mul_left hmul hn_pos
  have hexp_lt : Real.exp (C / Real.log 2) < (n : ℝ) := by
    have hceil : Real.exp (C / Real.log 2) ≤ (⌈Real.exp (C / Real.log 2)⌉₊ : ℝ) := Nat.le_ceil _
    have h4 : (n : ℝ) = (⌈Real.exp (C / Real.log 2)⌉₊ : ℝ) + 4 := by push_cast [n]; rfl
    linarith
  have hlogn_gt : C / Real.log 2 < Real.log (n : ℝ) := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp_lt
  linarith [(div_lt_iff₀ hlog2).mp hlogn_gt]

end LinearFormSieveBound
end Papers.arxiv_2606_06118
