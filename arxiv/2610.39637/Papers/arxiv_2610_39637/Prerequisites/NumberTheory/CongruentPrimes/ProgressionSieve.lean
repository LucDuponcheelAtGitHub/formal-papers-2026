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

public import PaperLib.NumberTheory.CongruentPrimes.SelbergTupleInversion
public import PaperLib.NumberTheory.Sieve.BombieriVinogradov
public import Mathlib.NumberTheory.Chebyshev

import PaperLib.NumberTheory.CongruentPrimes.AdmissibleModulusLift
import PaperLib.NumberTheory.CongruentPrimes.WeightedThetaBombieri
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Generic-Weight Progression Selberg Sieve Sums $S_1$ and $S_2$

This module isolates and generalizes the arithmetic-progression Selberg sieve $S_1$ upper bound
and fixed-coordinate prime-logarithm $S_2$ lower bound of
`PaperLib.NumberTheory.CongruentPrimes.ProgressionClusters` to arbitrary bounded weights
$y : (\mathrm{Fin}\,(d + 1) \to \mathbb{N}) \to \mathbb{R}$ (`∀ r, |y r| ≤ 1`) under standard
Lean axioms.

Generalizing from symmetric Maynard simplex tuple weights to arbitrary bounded weights is required
for both heterogeneous block-structured Selberg weights and two-point Paley–Zygmund upper-sieve
completions.

## Main declarations

- `Nat.progressionAPWindow`, `Nat.progressionAPWindow_def`, `Nat.mem_progressionAPWindow_iff`:
  dyadic residue-class window $\{n \in [N, 4N) : n \equiv \nu_0 \pmod W\}$.
- `Nat.progressionSieveSum`, `Nat.progressionSieveWeight`: Selberg sieve divisor sum and squared
  sieve weight on shifted tuples $n + h$.
- `Nat.sum_progressionSieveWeight_le`: $S_1$ upper bound over `Nat.progressionAPWindow` for any
  bounded weight $y$.
- `Nat.sum_prime_log_progressionSieveWeight_coord_ge`: $S_2$ coordinate prime-logarithm lower
  bound over `Nat.progressionAPWindow` for any bounded weight $y$.
-/

public section

namespace Nat

/-- Dyadic arithmetic-progression window $\{n \in [N, 4N) : n \equiv \nu_0 \pmod W\}$. -/
def progressionAPWindow (N W ν₀ : ℕ) : Finset ℕ :=
  (Finset.Ico N (4 * N)).filter (fun n ↦ n ≡ ν₀ [MOD W])

/-- Definitional unfolding of `Nat.progressionAPWindow`. -/
theorem progressionAPWindow_def (N W ν₀ : ℕ) :
    progressionAPWindow N W ν₀ =
      (Finset.Ico N (4 * N)).filter (fun n ↦ n ≡ ν₀ [MOD W]) := by
  rfl

/-- Membership characterization for `Nat.progressionAPWindow`. -/
@[simp, grind =]
theorem mem_progressionAPWindow_iff {N W ν₀ n : ℕ} :
    n ∈ progressionAPWindow N W ν₀ ↔ N ≤ n ∧ n < 4 * N ∧ n ≡ ν₀ [MOD W] := by
  simp only [progressionAPWindow, Finset.mem_filter, Finset.mem_Ico, and_assoc]

/-- Multidimensional Selberg sieve linear sum $\sum_{v \in \mathcal{D}_{d+1}(W, R),\ v \mid n + h}
\lambda_v$ for an arbitrary weight $y : (\mathrm{Fin}\,(d + 1) \to \mathbb{N}) \to \mathbb{R}$. -/
noncomputable def progressionSieveSum (d W R : ℕ) (y : (Fin (d + 1) → ℕ) → ℝ)
    (h : Fin (d + 1) → ℕ) (n : ℕ) : ℝ :=
  ∑ v ∈ selbergSupportFinset (d + 1) W R,
    if ∀ i, v i ∣ (n + h i) then selbergTupleLambda W R y v else 0

/-- Definitional unfolding of `Nat.progressionSieveSum`. -/
theorem progressionSieveSum_def (d W R : ℕ) (y : (Fin (d + 1) → ℕ) → ℝ)
    (h : Fin (d + 1) → ℕ) (n : ℕ) :
    progressionSieveSum d W R y h n =
      ∑ v ∈ selbergSupportFinset (d + 1) W R,
        if ∀ i, v i ∣ (n + h i) then selbergTupleLambda W R y v else 0 := by
  rfl

/-- Squared Selberg sieve weight $(\sum_{v \mid n + h} \lambda_v)^2$. -/
noncomputable def progressionSieveWeight (d W R : ℕ) (y : (Fin (d + 1) → ℕ) → ℝ)
    (h : Fin (d + 1) → ℕ) (n : ℕ) : ℝ :=
  (progressionSieveSum d W R y h n) ^ 2

/-- Definitional unfolding of `Nat.progressionSieveWeight`. -/
theorem progressionSieveWeight_def (d W R : ℕ) (y : (Fin (d + 1) → ℕ) → ℝ)
    (h : Fin (d + 1) → ℕ) (n : ℕ) :
    progressionSieveWeight d W R y h n = (progressionSieveSum d W R y h n) ^ 2 := by
  rfl

/-- Nonnegativity of `Nat.progressionSieveWeight`. -/
theorem progressionSieveWeight_nonneg (d W R : ℕ) (y : (Fin (d + 1) → ℕ) → ℝ)
    (h : Fin (d + 1) → ℕ) (n : ℕ) : 0 ≤ progressionSieveWeight d W R y h n :=
  sq_nonneg _

private lemma pos_of_mem_selbergSupportFinset {r W R : ℕ} {v : Fin r → ℕ}
    (hv : v ∈ selbergSupportFinset r W R) (i : Fin r) : 1 ≤ v i := by
  obtain ⟨_, hsq, _⟩ := mem_selbergSupportFinset_iff.mp hv
  exact Nat.pos_of_ne_zero
    (hsq.squarefree_of_dvd (Finset.dvd_prod_of_mem v (Finset.mem_univ i))).ne_zero

private lemma coprime_of_mem_selbergSupportFinset {r W R : ℕ} {v : Fin r → ℕ}
    (hv : v ∈ selbergSupportFinset r W R) (i : Fin r) : (v i).Coprime W :=
  (mem_selbergSupportFinset_iff.mp hv).2.2.coprime_dvd_left
    (Finset.dvd_prod_of_mem v (Finset.mem_univ i))

private lemma pairwise_coprime_of_mem_selbergSupportFinset {r W R : ℕ} {v : Fin r → ℕ}
    (hv : v ∈ selbergSupportFinset r W R) : Pairwise fun i₁ i₂ ↦ (v i₁).Coprime (v i₂) := by
  obtain ⟨_, hsq, _⟩ := mem_selbergSupportFinset_iff.mp hv
  intro i₁ i₂ hne
  refine Nat.coprime_of_dvd fun p hp hp₁ hp₂ ↦ ?_
  have hdvd : v i₁ * v i₂ ∣ ∏ j, v j := by
    simpa only [Finset.prod_pair hne] using
      Finset.prod_dvd_prod_of_subset ({i₁, i₂} : Finset (Fin r)) Finset.univ v
        (Finset.subset_univ _)
  exact hp.not_isUnit (hsq p ((mul_dvd_mul hp₁ hp₂).trans hdvd))

private lemma sum_progressionSieveWeight_eq {d W R N ν₀ : ℕ} (y : (Fin (d + 1) → ℕ) → ℝ)
    (h : Fin (d + 1) → ℕ) :
    (∑ n ∈ progressionAPWindow N W ν₀, progressionSieveWeight d W R y h n) =
      ∑ v₁ ∈ selbergSupportFinset (d + 1) W R,
        ∑ v₂ ∈ selbergSupportFinset (d + 1) W R,
          selbergTupleLambda W R y v₁ * selbergTupleLambda W R y v₂ *
            ((((progressionAPWindow N W ν₀).filter
              (fun n ↦ ∀ i, v₁ i ∣ (n + h i) ∧ v₂ i ∣ (n + h i))).card : ℕ) : ℝ) := by
  have hpt : ∀ n : ℕ, progressionSieveWeight d W R y h n =
      ∑ v₁ ∈ selbergSupportFinset (d + 1) W R,
        ∑ v₂ ∈ selbergSupportFinset (d + 1) W R,
          if ∀ i, v₁ i ∣ (n + h i) ∧ v₂ i ∣ (n + h i) then
            selbergTupleLambda W R y v₁ * selbergTupleLambda W R y v₂
          else 0 := fun n ↦ by
    unfold progressionSieveWeight progressionSieveSum
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
    by_cases h1 : ∀ i, v₁ i ∣ (n + h i) <;>
      by_cases h2 : ∀ i, v₂ i ∣ (n + h i) <;> simp [forall_and, h1, h2]
  simp_rw [hpt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v₂ _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma s1_pair_count_term_le {d B₀ W R N ν₀ : ℕ} (hW : 1 ≤ W)
    {h : Fin (d + 1) → ℕ} (h_inj : Function.Injective h) (h_lt : ∀ i, h i < B₀)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W) (y : (Fin (d + 1) → ℕ) → ℝ)
    {v₁ v₂ : Fin (d + 1) → ℕ} (hv₁ : v₁ ∈ selbergSupportFinset (d + 1) W R)
    (hv₂ : v₂ ∈ selbergSupportFinset (d + 1) W R) :
    let lam₁ := selbergTupleLambda W R y v₁
    let lam₂ := selbergTupleLambda W R y v₂
    lam₁ * lam₂ *
      ((((progressionAPWindow N W ν₀).filter
        (fun n ↦ ∀ i, v₁ i ∣ (n + h i) ∧ v₂ i ∣ (n + h i))).card : ℕ) : ℝ) ≤
      (3 * (N : ℝ) / (W : ℝ)) *
        (if ∀ i₁ i₂ : Fin (d + 1), i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
          lam₁ * lam₂ / ∏ i : Fin (d + 1), (Nat.lcm (v₁ i) (v₂ i) : ℝ)
        else 0) + 2 * (|lam₁| * |lam₂|) := by
  intro lam₁ lam₂
  by_cases hcross : ∀ i₁ i₂ : Fin (d + 1), i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂)
  · obtain ⟨c, _, hc_iff, _⟩ :=
      exists_crossCoprime_crt_residue (ν₀ := ν₀) hW h_inj h_lt hW_primes hv₁ hv₂ hcross
    set M := ∏ i : Fin (d + 1), Nat.lcm (v₁ i) (v₂ i)
    have hM_pos : 1 ≤ M := Finset.prod_pos fun i _ ↦
      Nat.lcm_pos (pos_of_mem_selbergSupportFinset hv₁ i)
        (pos_of_mem_selbergSupportFinset hv₂ i)
    have hfilt_eq : (progressionAPWindow N W ν₀).filter
        (fun n ↦ ∀ i, v₁ i ∣ (n + h i) ∧ v₂ i ∣ (n + h i)) =
        (Finset.Ico N (4 * N)).filter (fun n ↦ n ≡ c [MOD W * M]) := by
      ext n
      simp only [progressionAPWindow, Finset.mem_filter, and_assoc]
      exact and_congr_right fun _ ↦ hc_iff n
    rw [hfilt_eq, ite_eq_left hcross]
    set cnt : ℝ :=
      ((((Finset.Ico N (4 * N)).filter (fun n ↦ n ≡ c [MOD W * M])).card : ℕ) : ℝ)
    have habs :=
      abs_card_Ico_modEq_sub_le N (4 * N) c (Nat.mul_pos hW hM_pos) (by omega : N ≤ 4 * N)
    have hlen : ((4 * N - N : ℕ) : ℝ) / ((W * M : ℕ) : ℝ) =
        (3 * (N : ℝ) / (W : ℝ)) / (M : ℝ) := by
      rw [show 4 * N - N = 3 * N by omega]; push_cast; ring
    rw [hlen] at habs
    set δ : ℝ := cnt - (3 * (N : ℝ) / (W : ℝ)) / (M : ℝ)
    have hcnt_eq : cnt = (3 * (N : ℝ) / (W : ℝ)) / (M : ℝ) + δ := by dsimp [δ]; ring
    have hM_cast : (M : ℝ) = ∏ i : Fin (d + 1), (Nat.lcm (v₁ i) (v₂ i) : ℝ) := by
      dsimp [M]; push_cast; rfl
    have hprod_err : lam₁ * lam₂ * δ ≤ 2 * (|lam₁| * |lam₂|) := by
      calc lam₁ * lam₂ * δ ≤ |lam₁ * lam₂ * δ| := le_abs_self _
        _ = (|lam₁| * |lam₂|) * |δ| := by rw [abs_mul, abs_mul]
        _ ≤ (|lam₁| * |lam₂|) * 2 := mul_le_mul_of_nonneg_left habs (by positivity)
        _ = 2 * (|lam₁| * |lam₂|) := mul_comm _ _
    have hmain_eq : lam₁ * lam₂ * ((3 * (N : ℝ) / (W : ℝ)) / (M : ℝ)) =
        (3 * (N : ℝ) / (W : ℝ)) *
          (lam₁ * lam₂ / ∏ i : Fin (d + 1), (Nat.lcm (v₁ i) (v₂ i) : ℝ)) := by
      rw [hM_cast]; ring
    change lam₁ * lam₂ * cnt ≤ _
    rw [hcnt_eq, mul_add, hmain_eq]
    linarith
  · have hemp : (progressionAPWindow N W ν₀).filter
        (fun n ↦ ∀ i, v₁ i ∣ (n + h i) ∧ v₂ i ∣ (n + h i)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn_I, hn_dvd⟩
      exact not_exists_modEq_dvd_of_not_crossCoprime h_inj h_lt hW_primes hv₁ hv₂ hcross
        ⟨n, (Finset.mem_filter.mp hn_I).2, hn_dvd⟩
    rw [hemp, ite_eq_right hcross]
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_add]
    positivity

/-- Generic-weight progression Selberg sieve $S_1$ upper bound on `Nat.progressionAPWindow`: for
any weight $y : (\mathrm{Fin}\,(d + 1) \to \mathbb{N}) \to \mathbb{R}$ with $|y(r)| \le 1$,
if the cross-coprime $S_1$ quadratic form is at most $D_{\mathrm{bd}}$ and the boundary
remainder satisfies $2 (R (1 + \log R)^{d+1} (4 (1 + \log R))^{2(d+1)})^2 \le (N / W)
D_{\mathrm{bd}}$, then the progression sieve weight sum is at most $4 (N / W) D_{\mathrm{bd}}$. -/
theorem sum_progressionSieveWeight_le {d B₀ W R N ν₀ : ℕ} {D_bd : ℝ}
    (hW : 1 ≤ W) (hR : 1 ≤ R)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    {h : Fin (d + 1) → ℕ} (h_inj : Function.Injective h) (h_lt : ∀ i, h i < B₀)
    (y : (Fin (d + 1) → ℕ) → ℝ) (hy_abs : ∀ r, |y r| ≤ 1)
    (hQ1_le : (∑ v₁ ∈ selbergSupportFinset (d + 1) W R,
      ∑ v₂ ∈ selbergSupportFinset (d + 1) W R,
        if ∀ i₁ i₂ : Fin (d + 1), i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
          selbergTupleLambda W R y v₁ * selbergTupleLambda W R y v₂ /
            ∏ i : Fin (d + 1), (Nat.lcm (v₁ i) (v₂ i) : ℝ)
        else 0) ≤ D_bd)
    (hrem : 2 * ((R : ℝ) * (1 + Real.log (R : ℝ)) ^ (d + 1) *
      (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1))) ^ 2 ≤ ((N : ℝ) / (W : ℝ)) * D_bd) :
    (∑ n ∈ progressionAPWindow N W ν₀, progressionSieveWeight d W R y h n) ≤
      4 * ((N : ℝ) / (W : ℝ)) * D_bd := by
  set S_sup := selbergSupportFinset (d + 1) W R
  have hsum_lam_abs : (∑ v ∈ S_sup, |selbergTupleLambda W R y v|) ≤
      (R : ℝ) * (1 + Real.log (R : ℝ)) ^ (d + 1) *
        (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1)) := by
    calc ∑ v ∈ S_sup, |selbergTupleLambda W R y v|
        ≤ ∑ _v ∈ S_sup, (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1)) :=
          Finset.sum_le_sum fun v _ ↦ abs_selbergTupleLambda_le (by omega) hR hy_abs v
      _ = (S_sup.card : ℝ) * (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (R : ℝ) * (1 + Real.log (R : ℝ)) ^ (d + 1) *
            (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1)) :=
          mul_le_mul_of_nonneg_right (card_selbergSupportFinset_le (d + 1) W hR)
            (pow_nonneg (by have := Real.log_natCast_nonneg R; positivity) _)
  have herr_sum : 2 * ((∑ v ∈ S_sup, |selbergTupleLambda W R y v|) *
      (∑ v ∈ S_sup, |selbergTupleLambda W R y v|)) ≤ ((N : ℝ) / (W : ℝ)) * D_bd := by
    rw [← sq]
    calc 2 * (∑ v ∈ S_sup, |selbergTupleLambda W R y v|) ^ 2
        ≤ 2 * ((R : ℝ) * (1 + Real.log (R : ℝ)) ^ (d + 1) *
            (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1))) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsum_lam_abs 2)
            (by norm_num)
      _ ≤ ((N : ℝ) / (W : ℝ)) * D_bd := hrem
  rw [sum_progressionSieveWeight_eq]
  have hpair_sum := Finset.sum_le_sum fun v₁ hv₁ ↦ Finset.sum_le_sum fun v₂ hv₂ ↦
    s1_pair_count_term_le (R := R) (N := N) (ν₀ := ν₀) hW h_inj h_lt hW_primes y hv₁ hv₂
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hpair_sum
  refine hpair_sum.trans ?_
  have hmain_mul : (3 * (N : ℝ) / (W : ℝ)) *
      (∑ v₁ ∈ S_sup, ∑ v₂ ∈ S_sup,
        if ∀ i₁ i₂ : Fin (d + 1), i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
          selbergTupleLambda W R y v₁ * selbergTupleLambda W R y v₂ /
            ∏ i : Fin (d + 1), (Nat.lcm (v₁ i) (v₂ i) : ℝ)
        else 0) ≤ 3 * ((N : ℝ) / (W : ℝ)) * D_bd := by
    calc _ ≤ (3 * (N : ℝ) / (W : ℝ)) * D_bd := mul_le_mul_of_nonneg_left hQ1_le (by positivity)
      _ = 3 * ((N : ℝ) / (W : ℝ)) * D_bd := by ring
  linarith

private lemma totient_finset_prod_of_pairwise_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hcop : (s : Set ι).Pairwise fun i₁ i₂ ↦ (f i₁).Coprime (f i₂)) :
    (∏ i ∈ s, f i).totient = ∏ i ∈ s, (f i).totient := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hcop_a : (f a).Coprime (∏ b ∈ t, f b) :=
      Nat.Coprime.prod_right fun b hb ↦
        hcop (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hb) (fun h ↦ ha (h ▸ hb))
    rw [Finset.prod_insert ha, Nat.totient_mul hcop_a, Finset.prod_insert ha,
      ih (hcop.mono (Finset.subset_insert a t))]

private lemma totient_mul_prod_lcm_of_crossCoprime {d W R : ℕ}
    {v₁' v₂' : Fin d → ℕ} (hv₁' : v₁' ∈ selbergSupportFinset d W R)
    (hv₂' : v₂' ∈ selbergSupportFinset d W R)
    (hcross : ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂)) :
    (W * ∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i)).totient =
      W.totient * ∏ i : Fin d, (Nat.lcm (v₁' i) (v₂' i)).totient := by
  let m : Fin d → ℕ := fun i ↦ Nat.lcm (v₁' i) (v₂' i)
  have hm_cop_W : ∀ i : Fin d, W.Coprime (m i) := fun i ↦
    (((coprime_of_mem_selbergSupportFinset hv₁' i).mul_left
      (coprime_of_mem_selbergSupportFinset hv₂' i)).coprime_dvd_left
      (Nat.lcm_dvd_mul (v₁' i) (v₂' i))).symm
  have hW_prod : W.Coprime (∏ i : Fin d, m i) := Nat.Coprime.prod_right fun i _ ↦ hm_cop_W i
  have hm_pair : ((Finset.univ : Finset (Fin d)) : Set (Fin d)).Pairwise
      fun i₁ i₂ ↦ (m i₁).Coprime (m i₂) := by
    intro i₁ _ i₂ _ hne
    have hc1 := pairwise_coprime_of_mem_selbergSupportFinset hv₁' hne
    have hc2 := pairwise_coprime_of_mem_selbergSupportFinset hv₂' hne
    have hmul : (v₁' i₁ * v₂' i₁).Coprime (v₁' i₂ * v₂' i₂) :=
      (hc1.mul_right (hcross i₁ i₂ hne)).mul_left (((hcross i₂ i₁ hne.symm).symm).mul_right hc2)
    exact (hmul.coprime_dvd_left (Nat.lcm_dvd_mul _ _)).coprime_dvd_right (Nat.lcm_dvd_mul _ _)
  rw [Nat.totient_mul hW_prod, totient_finset_prod_of_pairwise_coprime Finset.univ m hm_pair]

private lemma sum_prime_log_progressionSieveWeight_coord_eq {d W R N ν₀ : ℕ}
    (hN1 : 1 ≤ N) (hRN : R ≤ N) (y : (Fin (d + 1) → ℕ) → ℝ)
    (h : Fin (d + 1) → ℕ) (j : Fin (d + 1)) :
    (∑ n ∈ (progressionAPWindow N W ν₀).filter (fun n ↦ (n + h j).Prime),
      Real.log ((n + h j : ℕ) : ℝ) * progressionSieveWeight d W R y h n) =
      ∑ v₁' ∈ selbergSupportFinset d W R,
        ∑ v₂' ∈ selbergSupportFinset d W R,
          selbergTupleLambda W R y (j.insertNth 1 v₁') *
            selbergTupleLambda W R y (j.insertNth 1 v₂') *
            (∑ n ∈ (progressionAPWindow N W ν₀).filter (fun n ↦ (n + h j).Prime ∧
              ∀ i : Fin d, v₁' i ∣ (n + h (j.succAbove i)) ∧
                v₂' i ∣ (n + h (j.succAbove i))),
              Real.log ((n + h j : ℕ) : ℝ)) := by
  set P_j := (progressionAPWindow N W ν₀).filter (fun n ↦ (n + h j).Prime)
  have hpt : ∀ n ∈ P_j,
      Real.log ((n + h j : ℕ) : ℝ) * progressionSieveWeight d W R y h n =
        ∑ v₁' ∈ selbergSupportFinset d W R,
          ∑ v₂' ∈ selbergSupportFinset d W R,
            if ∀ i : Fin d, v₁' i ∣ (n + h (j.succAbove i)) ∧
                v₂' i ∣ (n + h (j.succAbove i)) then
              selbergTupleLambda W R y (j.insertNth 1 v₁') *
                selbergTupleLambda W R y (j.insertNth 1 v₂') *
                Real.log ((n + h j : ℕ) : ℝ)
            else 0 := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_I, hn_pr⟩
    have hNn : N ≤ n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn_I).1).1
    have hred := sum_selbergTupleLambda_of_prime (W := W) (R := R) y j
      (n := fun l ↦ n + h l) (fun l ↦ by omega) hn_pr (by omega)
    unfold progressionSieveWeight progressionSieveSum
    rw [hred, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v₁' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v₂' _ ↦ ?_
    by_cases h1 : ∀ i : Fin d, v₁' i ∣ (n + h (j.succAbove i)) <;>
      by_cases h2 : ∀ i : Fin d, v₂' i ∣ (n + h (j.succAbove i)) <;>
        simp [forall_and, h1, h2]; ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v₁' _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v₂' _ ↦ ?_
  have hflt : P_j.filter (fun n ↦ ∀ i : Fin d,
      v₁' i ∣ (n + h (j.succAbove i)) ∧ v₂' i ∣ (n + h (j.succAbove i))) =
      (progressionAPWindow N W ν₀).filter (fun n ↦ (n + h j).Prime ∧ ∀ i : Fin d,
        v₁' i ∣ (n + h (j.succAbove i)) ∧ v₂' i ∣ (n + h (j.succAbove i))) := by
    dsimp [P_j]; rw [Finset.filter_filter]
  rw [← Finset.sum_filter, hflt, ← Finset.mul_sum]

private lemma s2_pair_theta_term_ge {d B₀ W R N ν₀ : ℕ} (hW : 1 ≤ W) (hN1 : 1 ≤ N)
    (hR1 : 1 ≤ R) {h : Fin (d + 1) → ℕ} (h_inj : Function.Injective h)
    (h_lt : ∀ i, h i < B₀) (hν_cop : ∀ i, (ν₀ + h i).Coprime W)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    {y : (Fin (d + 1) → ℕ) → ℝ} (hy_abs : ∀ r, |y r| ≤ 1) (j : Fin (d + 1))
    {v₁' v₂' : Fin d → ℕ} (hv₁' : v₁' ∈ selbergSupportFinset d W R)
    (hv₂' : v₂' ∈ selbergSupportFinset d W R) :
    let x₁ : ℝ := ((N + h j - 1 : ℕ) : ℝ)
    let x₂ : ℝ := ((4 * N + h j - 1 : ℕ) : ℝ)
    let Δθ : ℝ := Chebyshev.theta x₂ - Chebyshev.theta x₁
    let Λ_sq : ℝ := (4 * (1 + Real.log (R : ℝ))) ^ (4 * (d + 1))
    let lam₁' := selbergTupleLambda W R y (j.insertNth 1 v₁')
    let lam₂' := selbergTupleLambda W R y (j.insertNth 1 v₂')
    let q' := W * ∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i)
    (Δθ / (W.totient : ℝ)) *
        (if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
          lam₁' * lam₂' / ∏ i : Fin d, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ)
        else 0) -
      Λ_sq *
        ((if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            Chebyshev.maxThetaModError x₂ q' else 0) +
          (if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            Chebyshev.maxThetaModError x₁ q' else 0)) ≤
      lam₁' * lam₂' *
        (∑ n ∈ (progressionAPWindow N W ν₀).filter (fun n ↦ (n + h j).Prime ∧
          ∀ i : Fin d, v₁' i ∣ (n + h (j.succAbove i)) ∧
            v₂' i ∣ (n + h (j.succAbove i))),
          Real.log ((n + h j : ℕ) : ℝ)) := by
  intro x₁ x₂ Δθ Λ_sq lam₁' lam₂' q'
  let h' : Fin d → ℕ := fun i ↦ h (j.succAbove i)
  have hh'_inj : Function.Injective h' := h_inj.comp j.succAbove_right_injective
  have hh'_lt : ∀ i : Fin d, h' i < B₀ := fun i ↦ h_lt (j.succAbove i)
  by_cases hcross : ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂)
  · obtain ⟨c, _, hc_iff, hc_ext⟩ :=
      exists_crossCoprime_crt_residue (ν₀ := ν₀) hW hh'_inj hh'_lt hW_primes hv₁' hv₂' hcross
    have hq'_pos : 1 ≤ q' := Nat.mul_pos hW (Finset.prod_pos fun i _ ↦
      Nat.lcm_pos (pos_of_mem_selbergSupportFinset hv₁' i)
        (pos_of_mem_selbergSupportFinset hv₂' i))
    have hiscop : IsCoprime ((c + h j : ℕ) : ℤ) (q' : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr
        (hc_ext (h_lt j) (fun i heq ↦ (Fin.succAbove_ne j i).symm (h_inj heq)) (hν_cop j))
    have hdom_eq : (progressionAPWindow N W ν₀).filter (fun n ↦ (n + h j).Prime ∧
        ∀ i : Fin d, v₁' i ∣ (n + h (j.succAbove i)) ∧ v₂' i ∣ (n + h (j.succAbove i))) =
        (Finset.Ico N (4 * N)).filter (fun n ↦ n ≡ c [MOD q'] ∧ (n + h j).Prime) := by
      ext n
      simp only [progressionAPWindow, Finset.mem_filter]
      exact ⟨fun ⟨⟨hn_Ico, hn_W⟩, hn_pr, hn_dvd⟩ ↦ ⟨hn_Ico, (hc_iff n).mp ⟨hn_W, hn_dvd⟩, hn_pr⟩,
        fun ⟨hn_Ico, hn_c, hn_pr⟩ ↦
          let ⟨hn_W, hn_dvd⟩ := (hc_iff n).mpr hn_c
          ⟨⟨hn_Ico, hn_W⟩, hn_pr, hn_dvd⟩⟩
    rw [hdom_eq, sum_Ico_modEq_prime_log_eq_thetaIntMod_sub hN1 c q' (h j),
      ite_eq_left hcross, ite_eq_left hcross, ite_eq_left hcross]
    set T_diff := Chebyshev.thetaIntMod x₂ q' ((c + h j : ℕ) : ℤ) -
      Chebyshev.thetaIntMod x₁ q' ((c + h j : ℕ) : ℤ)
    have herr₂ := Chebyshev.abs_thetaIntMod_sub_le_maxThetaModError x₂ hq'_pos hiscop
    have herr₁ := Chebyshev.abs_thetaIntMod_sub_le_maxThetaModError x₁ hq'_pos hiscop
    set δ_θ : ℝ := T_diff - Δθ / (q'.totient : ℝ)
    have hδ_abs : |δ_θ| ≤
        Chebyshev.maxThetaModError x₂ q' + Chebyshev.maxThetaModError x₁ q' := by
      have hsplit : δ_θ =
          (Chebyshev.thetaIntMod x₂ q' ((c + h j : ℕ) : ℤ) -
            Chebyshev.theta x₂ / (q'.totient : ℝ)) -
          (Chebyshev.thetaIntMod x₁ q' ((c + h j : ℕ) : ℤ) -
            Chebyshev.theta x₁ / (q'.totient : ℝ)) := by dsimp [δ_θ, T_diff, Δθ]; ring
      rw [hsplit]
      exact (abs_sub _ _).trans (_root_.add_le_add herr₂ herr₁)
    have hlam₁_abs : |lam₁'| ≤ (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1)) :=
      abs_selbergTupleLambda_le (by omega) hR1 hy_abs _
    have hlam₂_abs : |lam₂'| ≤ (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1)) :=
      abs_selbergTupleLambda_le (by omega) hR1 hy_abs _
    have hlam_prod_le : |lam₁' * lam₂'| ≤ Λ_sq := by
      rw [abs_mul]
      calc |lam₁'| * |lam₂'|
          ≤ (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1)) *
              (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1)) :=
            mul_le_mul hlam₁_abs hlam₂_abs (abs_nonneg _)
              (pow_nonneg (by have := Real.log_natCast_nonneg R; positivity) _)
        _ = Λ_sq := by dsimp [Λ_sq]; rw [← _root_.pow_add]; ring_nf
    have hprod_err : -(Λ_sq *
        (Chebyshev.maxThetaModError x₂ q' + Chebyshev.maxThetaModError x₁ q')) ≤
        lam₁' * lam₂' * δ_θ := by
      have habs_mul : |lam₁' * lam₂' * δ_θ| ≤
          Λ_sq * (Chebyshev.maxThetaModError x₂ q' + Chebyshev.maxThetaModError x₁ q') := by
        rw [abs_mul]
        exact mul_le_mul hlam_prod_le hδ_abs (abs_nonneg _)
          (pow_nonneg (by have := Real.log_natCast_nonneg R; positivity) _)
      linarith [neg_abs_le (lam₁' * lam₂' * δ_θ)]
    have htot_eq : (q'.totient : ℝ) =
        (W.totient : ℝ) * ∏ i : Fin d, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ) := by
      have hnat := totient_mul_prod_lcm_of_crossCoprime hv₁' hv₂' hcross
      dsimp [q']; rw [hnat, Nat.cast_mul, Nat.cast_prod]
    have hmain_eq : lam₁' * lam₂' * (Δθ / (q'.totient : ℝ)) =
        (Δθ / (W.totient : ℝ)) *
          (lam₁' * lam₂' / ∏ i : Fin d, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ)) := by
      rw [htot_eq]; ring
    have hT_eq : T_diff = Δθ / (q'.totient : ℝ) + δ_θ := by dsimp [δ_θ]; ring
    have hRHS : lam₁' * lam₂' * T_diff =
        (Δθ / (W.totient : ℝ)) *
          (lam₁' * lam₂' / ∏ i : Fin d, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ)) +
          lam₁' * lam₂' * δ_θ := by
      rw [hT_eq, mul_add, hmain_eq]
    change _ ≤ lam₁' * lam₂' * T_diff
    rw [hRHS]
    linarith
  · have hemp : (progressionAPWindow N W ν₀).filter (fun n ↦ (n + h j).Prime ∧
        ∀ i : Fin d, v₁' i ∣ (n + h (j.succAbove i)) ∧ v₂' i ∣ (n + h (j.succAbove i))) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn_I, _, hn_dvd⟩
      exact not_exists_modEq_dvd_of_not_crossCoprime hh'_inj hh'_lt hW_primes hv₁' hv₂' hcross
        ⟨n, (Finset.mem_filter.mp hn_I).2, hn_dvd⟩
    rw [hemp, ite_eq_right hcross, ite_eq_right hcross, ite_eq_right hcross]
    simp

/-- Generic-weight progression Selberg sieve $S_2$ prime-logarithm lower bound at coordinate $j$
on `Nat.progressionAPWindow`, valid for any bounded weight
$y : (\mathrm{Fin}\,(d + 1) \to \mathbb{N}) \to \mathbb{R}$ (`∀ r, |y r| ≤ 1`). -/
theorem sum_prime_log_progressionSieveWeight_coord_ge {d B₀ W R N ν₀ : ℕ}
    {B_BV C_BV N_bd : ℝ} (hW : 1 ≤ W) (hR : 3 ≤ R) (hRN : R ≤ N) (hB₀_N : B₀ + 4 ≤ N)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    {h : Fin (d + 1) → ℕ} (h_inj : Function.Injective h) (h_lt : ∀ i, h i < B₀)
    (hν_cop : ∀ i, (ν₀ + h i).Coprime W)
    (y : (Fin (d + 1) → ℕ) → ℝ) (hy_abs : ∀ r, |y r| ≤ 1)
    (j : Fin (d + 1)) (hN_nn : 0 ≤ N_bd)
    (hQ2_ge : N_bd ≤
      ∑ v₁' ∈ selbergSupportFinset d W R,
        ∑ v₂' ∈ selbergSupportFinset d W R,
          if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            selbergTupleLambda W R y (j.insertNth 1 v₁') *
              selbergTupleLambda W R y (j.insertNth 1 v₂') /
              ∏ i : Fin d, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ)
          else 0)
    (hC_BV_nn : 0 ≤ C_BV)
    (hBV : ∀ {x : ℝ}, 3 ≤ x →
      ((W * R ^ 2 : ℕ) : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B_BV →
      (∑ v₁' ∈ selbergSupportFinset d W R,
        ∑ v₂' ∈ selbergSupportFinset d W R,
          if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            Chebyshev.maxThetaModError x (W * ∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i))
          else 0) ≤ C_BV * x / (Real.log x) ^ (((4 * (d + 1) : ℕ) : ℝ)))
    (hR4_le_N : R ^ 4 ≤ N - 1)
    (hWR_x : ((W * R ^ 2 : ℕ) : ℝ) ≤
        Real.sqrt (((N + h j - 1 : ℕ) : ℝ)) /
          (Real.log (((N + h j - 1 : ℕ) : ℝ))) ^ B_BV ∧
      ((W * R ^ 2 : ℕ) : ℝ) ≤
        Real.sqrt (((4 * N + h j - 1 : ℕ) : ℝ)) /
          (Real.log (((4 * N + h j - 1 : ℕ) : ℝ))) ^ B_BV)
    (htheta_ge : Real.log 2 * (N : ℝ) ≤
      Chebyshev.theta (((4 * N + h j - 1 : ℕ) : ℝ)) -
        Chebyshev.theta (((N + h j - 1 : ℕ) : ℝ))) :
    ((Real.log 2 * (N : ℝ)) / (W.totient : ℝ)) * N_bd -
        10 * (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (N : ℝ) ≤
      ∑ n ∈ (progressionAPWindow N W ν₀).filter (fun n ↦ (n + h j).Prime),
        Real.log ((n + h j : ℕ) : ℝ) * progressionSieveWeight d W R y h n := by
  set x₁ : ℝ := ((N + h j - 1 : ℕ) : ℝ)
  set x₂ : ℝ := ((4 * N + h j - 1 : ℕ) : ℝ)
  set Δθ : ℝ := Chebyshev.theta x₂ - Chebyshev.theta x₁
  set Λ_sq : ℝ := (4 * (1 + Real.log (R : ℝ))) ^ (4 * (d + 1))
  set S_d := selbergSupportFinset d W R
  rw [sum_prime_log_progressionSieveWeight_coord_eq (by omega) hRN y h j]
  have hpt_sum := Finset.sum_le_sum fun v₁' hv₁' ↦ Finset.sum_le_sum fun v₂' hv₂' ↦
    s2_pair_theta_term_ge (B₀ := B₀) (W := W) (R := R) (N := N) (ν₀ := ν₀)
      hW (by omega) (by omega) h_inj h_lt hν_cop hW_primes hy_abs j hv₁' hv₂'
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at hpt_sum
  have hΔθ_div_ge : (Real.log 2 * (N : ℝ)) / (W.totient : ℝ) ≤ Δθ / (W.totient : ℝ) :=
    div_le_div_of_nonneg_right htheta_ge (Nat.cast_nonneg _)
  have hmain_ge := mul_le_mul hΔθ_div_ge hQ2_ge hN_nn
    (div_nonneg (le_trans (mul_nonneg (Real.log_nonneg one_le_two) (Nat.cast_nonneg N)) htheta_ge)
      (Nat.cast_nonneg _))
  have hx_err : ∀ x : ℝ, ((R ^ 4 : ℕ) : ℝ) ≤ x → x ≤ 5 * (N : ℝ) →
      ((W * R ^ 2 : ℕ) : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B_BV →
      Λ_sq *
        (∑ v₁' ∈ S_d, ∑ v₂' ∈ S_d,
          if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            Chebyshev.maxThetaModError x (W * ∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i))
          else 0) ≤
        5 * (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (N : ℝ) := by
    intro x hx_lo hx_hi hx_WR
    have hR4_ge81 : (81 : ℝ) ≤ ((R ^ 4 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.pow_le_pow_left hR 4 : 3 ^ 4 ≤ R ^ 4)
    have hx3 : 3 ≤ x := by linarith
    have hlogR_ge1 : 1 ≤ Real.log (R : ℝ) :=
      (Real.le_log_iff_exp_le (by positivity)).mpr
        (Real.exp_one_lt_three.le.trans (by exact_mod_cast hR))
    have h4logR_le : 4 * Real.log (R : ℝ) ≤ Real.log x := by
      have hpow : Real.log (((R ^ 4 : ℕ) : ℝ)) = 4 * Real.log (R : ℝ) := by
        push_cast; rw [Real.log_pow]; norm_num
      rw [← hpow]; exact Real.log_le_log (by linarith) hx_lo
    have hlogx_pos : 0 < Real.log x := by linarith
    have hΛ_le : Λ_sq ≤ (2 : ℝ) ^ (4 * (d + 1)) * (Real.log x) ^ (4 * (d + 1)) := by
      dsimp [Λ_sq]
      calc (4 * (1 + Real.log (R : ℝ))) ^ (4 * (d + 1))
          ≤ (2 * Real.log x) ^ (4 * (d + 1)) :=
            pow_le_pow_left₀ (by positivity) (by linarith) (4 * (d + 1))
        _ = (2 : ℝ) ^ (4 * (d + 1)) * (Real.log x) ^ (4 * (d + 1)) :=
            mul_pow 2 (Real.log x) (4 * (d + 1))
    have hBV_x := hBV hx3 hx_WR
    rw [Real.rpow_natCast] at hBV_x
    have hpow_ne : (Real.log x) ^ (4 * (d + 1)) ≠ 0 := pow_ne_zero _ hlogx_pos.ne'
    calc Λ_sq * (∑ v₁' ∈ S_d, ∑ v₂' ∈ S_d, _)
        ≤ ((2 : ℝ) ^ (4 * (d + 1)) * (Real.log x) ^ (4 * (d + 1))) *
            (C_BV * x / (Real.log x) ^ (4 * (d + 1))) :=
          mul_le_mul hΛ_le hBV_x
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
              split_ifs; exacts [Chebyshev.maxThetaModError_nonneg _ _, le_rfl])
            (by positivity)
      _ = (2 : ℝ) ^ (4 * (d + 1)) * C_BV * x := by field_simp [hpow_ne]
      _ ≤ (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (5 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hx_hi (mul_nonneg (by positivity) hC_BV_nn)
      _ = 5 * (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (N : ℝ) := by ring
  have hhj_lt : h j < B₀ := h_lt j
  have hx₁_lo : ((R ^ 4 : ℕ) : ℝ) ≤ x₁ :=
    Nat.cast_le.mpr (hR4_le_N.trans (by omega : N - 1 ≤ N + h j - 1))
  have hx₂_lo : ((R ^ 4 : ℕ) : ℝ) ≤ x₂ :=
    hx₁_lo.trans (Nat.cast_le.mpr (by omega : N + h j - 1 ≤ 4 * N + h j - 1))
  have hx₂_hi : x₂ ≤ 5 * (N : ℝ) := by
    dsimp [x₂]; exact_mod_cast (by omega : 4 * N + h j - 1 ≤ 5 * N)
  have hx₁_hi : x₁ ≤ 5 * (N : ℝ) :=
    (Nat.cast_le.mpr (by omega : N + h j - 1 ≤ 4 * N + h j - 1)).trans hx₂_hi
  have herr₁ := hx_err x₁ hx₁_lo hx₁_hi hWR_x.1
  have herr₂ := hx_err x₂ hx₂_lo hx₂_hi hWR_x.2
  have herr12 : Λ_sq *
      ((∑ v₁' ∈ S_d, ∑ v₂' ∈ S_d,
          if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            Chebyshev.maxThetaModError x₂ (W * ∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i))
          else 0) +
        (∑ v₁' ∈ S_d, ∑ v₂' ∈ S_d,
          if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            Chebyshev.maxThetaModError x₁ (W * ∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i))
          else 0)) ≤
      10 * (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (N : ℝ) := by
    rw [mul_add]
    have h10 : 5 * (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (N : ℝ) +
        5 * (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (N : ℝ) =
        10 * (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (N : ℝ) := by ring
    linarith
  linarith

end Nat
