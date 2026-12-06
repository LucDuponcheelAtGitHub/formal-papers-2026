module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijun Gu, Minh Quang Nguyên, "An explicit
   power-saving bound for Sárközy's Theorem on shifted primes, assuming GRH",
   arXiv:2609.14471, https://arxiv.org/abs/2609.14471. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14471.CoeffDefs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Squarefree
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2609_14471.CoeffEuler
import Papers.arxiv_2609_14471.CoprimeHarmonic
import Papers.arxiv_2609_14471.ShortIntervalExpSum
import TauCeti.NumberTheory.SumPrimeReciprocals

/-!
# Erratum 4 Counterexamples to Proposition 6.11 (`arXiv:2609.14471`)

Explicit counterexamples disproving the $q_3^\varepsilon$ upper bound claimed in Proposition 6.11
of Qijun Gu and Minh Quang Nguyễn's conditional power-saving bound for Sárközy's theorem on shifted
primes (`arXiv:2609.14471v4`, `conditional_paper_v4.tex`, lines
1243–1251), under all hypotheses ($1 \le Q \le R$, $q_1 \le R$, $q_2 \le Q$, $q_3 = 1 \le R$,
$q_1, q_2$ squarefree, $q_1 q_2 q_3$ odd, pairwise coprime, $q_{\mathrm{full}} \mid q_3$).

## Main declarations

- `Papers.arxiv_2609_14471.coeffSErrTwo_bound_counterexample`: counterexample for $E_2^{(1)}$.
- `Papers.arxiv_2609_14471.coeffSErrTwoTwo_bound_counterexample`: counterexample for $E_2^{(2)}$.

## Source correspondence & errata

- `conditional_paper_v4.tex`, Section 6C (lines 1243–1251).
- Taking $q_2 = q_3 = 1$, $Q = K$ (or $2K$), $R = K q_1$ (or $2 K q_1$), and squarefree odd $q_1$
  with prime factors $> K$ and $\frac{1}{4} < \varphi(q_1)/q_1 \le \frac{1}{2}$ yields
  $q_1 |E_2^{(i)}(q_1, 1, 1)| \gg 1$ while $(q_1/R)^\theta + (q_2/Q)^\theta \ll K^{-\theta} \to 0$.
-/

public section

namespace Papers.arxiv_2609_14471

open scoped BigOperators

/-! ### Prime-subset totient construction and Euler tail estimate -/

private lemma prod_one_sub_inv_totient {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)) = (n.totient : ℝ) / (n : ℝ) := by
  have hmul := congrArg (Nat.cast : ℕ → ℝ) (Nat.totient_mul_prod_primeFactors n)
  push_cast at hmul
  have hprod_pos : (0 : ℝ) < ∏ p ∈ n.primeFactors, (p : ℝ) :=
    Finset.prod_pos fun p hp ↦ Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
  have hsub : ∏ p ∈ n.primeFactors, ((p - 1 : ℕ) : ℝ) =
      (∏ p ∈ n.primeFactors, (p : ℝ)) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pr.ne_zero
    rw [Nat.cast_sub hp_pr.one_le, Nat.cast_one]; field_simp [hp_ne]
  have htot_eq : (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) :=
    mul_right_cancel₀ hprod_pos.ne' (by rw [hmul, hsub]; ring)
  rw [htot_eq, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn)]

private lemma exists_primes_gt_prod_totient_between {K : ℕ} (hK : 2 ≤ K) :
    ∃ q₁ : ℕ, 3 ≤ q₁ ∧ Squarefree q₁ ∧ Odd q₁ ∧
      (∀ p : ℕ, p.Prime → p ∣ q₁ → K < p) ∧
      (1 / 4 : ℝ) < (q₁.totient : ℝ) / (q₁ : ℝ) ∧ (q₁.totient : ℝ) / (q₁ : ℝ) ≤ 1 / 2 := by
  have htend := Nat.tendsto_prod_primesLE_filter_notMem_one_sub_inv_inv_atTop (Finset.Icc 0 K)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp htend 2)
  let P : Finset ℕ := (Nat.primesLE N).filter (· ∉ Finset.Icc 0 K)
  have hP_prop : ∀ p ∈ P, p.Prime ∧ K < p ∧ 3 ≤ p := fun p hp ↦ by
    rw [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Icc] at hp
    exact ⟨hp.1.2, by omega, by omega⟩
  have hfac : ∀ p ∈ P, (2 / 3 : ℝ) ≤ 1 - (p : ℝ)⁻¹ ∧ 0 < 1 - (p : ℝ)⁻¹ := fun p hp ↦ by
    have hinv : (p : ℝ)⁻¹ ≤ 1 / 3 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (hP_prop p hp).2.2)
    exact ⟨by linarith, by linarith⟩
  have hP_le : ∏ p ∈ P, (1 - (p : ℝ)⁻¹) ≤ 1 / 2 := by
    have hinv : 2 ≤ (∏ p ∈ P, (1 - (p : ℝ)⁻¹))⁻¹ := by
      rw [← Finset.prod_inv_distrib]; exact hN N le_rfl
    rw [one_div]; exact (le_inv_comm₀ (by norm_num)
      (Finset.prod_pos fun p hp ↦ (hfac p hp).2)).mp hinv
  let F : Finset (Finset ℕ) := P.powerset.filter (fun S ↦ ∏ p ∈ S, (1 - (p : ℝ)⁻¹) ≤ 1 / 2)
  obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image F Finset.card
    ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hP_le⟩⟩
  rcases Finset.mem_filter.mp hS_mem with ⟨hS_sub_mem, hS_le⟩
  have hS_sub : S ⊆ P := Finset.mem_powerset.mp hS_sub_mem
  obtain ⟨p₀, hp₀⟩ : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ by
    rw [h0, Finset.prod_empty] at hS_le; norm_num at hS_le
  have hS'_gt : 1 / 2 < ∏ p ∈ S.erase p₀, (1 - (p : ℝ)⁻¹) := by
    by_contra hle; push Not at hle
    have hm : S.erase p₀ ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset p₀ S).trans hS_sub), hle⟩
    linarith [Finset.card_erase_lt_of_mem hp₀, hS_min (S.erase p₀) hm]
  have hp₀_ge : (2 / 3 : ℝ) ≤ 1 - (p₀ : ℝ)⁻¹ := (hfac p₀ (hS_sub hp₀)).1
  have hS_gt : (1 / 4 : ℝ) < ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
    rw [← Finset.mul_prod_erase S (fun p ↦ 1 - (p : ℝ)⁻¹) hp₀]; nlinarith
  let q₁ : ℕ := ∏ p ∈ S, p
  have hS_pr : ∀ p ∈ S, p.Prime := fun p hp ↦ (hP_prop p (hS_sub hp)).1
  have hq₁_pos : 1 ≤ q₁ := Finset.prod_pos fun p hp ↦ (hS_pr p hp).pos
  have hpf : q₁.primeFactors = S := Nat.primeFactors_prod hS_pr
  have htot_eq : (q₁.totient : ℝ) / (q₁ : ℝ) = ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
    rw [← prod_one_sub_inv_totient (by omega), hpf]
  refine ⟨q₁, (hP_prop p₀ (hS_sub hp₀)).2.2.trans (Nat.le_of_dvd hq₁_pos
    (Finset.dvd_prod_of_mem _ hp₀)), by simpa only [hpf] using Nat.squarefree_prod_primeFactors q₁,
    Nat.not_even_iff_odd.mp fun h ↦ ?_, fun p hp hdvd ↦ ?_, htot_eq ▸ hS_gt, htot_eq ▸ hS_le⟩
  · have h2m : 2 ∈ S := hpf ▸ Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h.two_dvd, by omega⟩
    exact absurd (hP_prop 2 (hS_sub h2m)).2.2 (by decide)
  · have hm : p ∈ S := hpf ▸ Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩
    exact (hP_prop p (hS_sub hm)).2.1

private lemma tsum_compl_lt_of_summable {α : Type*} [DecidableEq α] {f : α → ℝ}
    (hf : Summable f) (hf_nn : ∀ x, 0 ≤ f x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F₀ : Finset α, (∑' x, if x ∉ F₀ then f x else 0) < δ := by
  obtain ⟨F₀, hF₀⟩ := Metric.tendsto_atTop.mp hf.hasSum δ hδ
  have hsum : ∀ p : α → Prop, [DecidablePred p] → Summable (fun x ↦ if p x then f x else 0) :=
    fun p _ ↦ hf.of_nonneg_of_le (fun x ↦ by split_ifs <;> [exact hf_nn x; exact le_rfl])
      (fun x ↦ by split_ifs <;> [exact le_rfl; exact hf_nn x])
  have hsplit : (∑' x, if x ∈ F₀ then f x else 0) + (∑' x, if x ∉ F₀ then f x else 0) =
      ∑' x, f x := by
    rw [← (hsum (· ∈ F₀)).tsum_add (hsum (· ∉ F₀))]
    exact tsum_congr fun x ↦ by by_cases hx : x ∈ F₀ <;> simp [hx]
  have hfin : (∑' x, if x ∈ F₀ then f x else 0) = ∑ x ∈ F₀, f x :=
    (tsum_eq_sum (s := F₀) fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx).trans
      (Finset.sum_congr rfl fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h)
  have hdist : dist (∑ x ∈ F₀, f x) (∑' x, f x) = (∑' x, f x) - ∑ x ∈ F₀, f x := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hf.sum_le_tsum F₀ fun x _ ↦
      hf_nn x))]
  rw [hfin] at hsplit; exact ⟨F₀, by linarith [hF₀ F₀ Finset.Subset.rfl]⟩

private noncomputable def eulerFactorC (p : ℕ) : ℝ :=
  1 + (5 * (p : ℝ) ^ 2 - 6 * (p : ℝ) + 2) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2)

private lemma eulerTermC_bounds {p : ℕ} (hp : 2 ≤ p) :
    0 ≤ eulerFactorC p - 1 ∧ eulerFactorC p - 1 ≤ 20 / ((p : ℝ) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp1_sq : (p : ℝ) ^ 2 / 4 ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
  have hnum_nn : 0 ≤ 5 * (p : ℝ) ^ 2 - 6 * (p : ℝ) + 2 := by nlinarith
  rw [show eulerFactorC p - 1 =
      (5 * (p : ℝ) ^ 2 - 6 * (p : ℝ) + 2) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2) by
    rw [eulerFactorC]; ring]
  refine ⟨by positivity, ?_⟩
  calc (5 * (p : ℝ) ^ 2 - 6 * (p : ℝ) + 2) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2)
      ≤ (5 * (p : ℝ) ^ 2) / ((p : ℝ) ^ 2 * ((p : ℝ) ^ 2 / 4)) :=
        div_le_div₀ (by positivity) (by linarith) (by positivity)
          (mul_le_mul_of_nonneg_left hp1_sq (sq_nonneg _))
    _ = 20 / (p : ℝ) ^ 2 := by field_simp [hp_pos.ne']; ring

private lemma summable_inv_sq_primes :
    Summable (fun p : Nat.Primes ↦ (20 : ℝ) / ((p : ℕ) : ℝ) ^ 2) :=
  ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 20).subtype _ |>.congr fun p ↦ by
    simp [div_eq_mul_inv]

private lemma summable_log_eulerC (q : ℕ) :
    Summable (fun p : Nat.Primes ↦
      Real.log (if ¬((p : ℕ) ∣ q) then eulerFactorC p else 1)) := by
  have hterm : Summable (fun p : Nat.Primes ↦
      if ¬((p : ℕ) ∣ q) then eulerFactorC p - 1 else 0) :=
    summable_inv_sq_primes.of_nonneg_of_le
      (fun p ↦ by by_cases hp : (p : ℕ) ∣ q <;> [simp [hp];
        (simp only [hp, not_false_eq_true, ↓reduceIte]; exact (eulerTermC_bounds p.2.two_le).1)])
      (fun p ↦ by by_cases hp : (p : ℕ) ∣ q <;> [
        (simp only [hp, not_true_eq_false, ↓reduceIte]; positivity);
        (simp only [hp, not_false_eq_true, ↓reduceIte]; exact (eulerTermC_bounds p.2.two_le).2)])
  exact (Real.summable_log_one_add_of_summable hterm).congr fun p ↦ by
    by_cases hp : (p : ℕ) ∣ q <;> simp [hp]

private lemma eulerConstC_eq_mul_exp (q : ℕ) :
    eulerConstC q = (Real.log 2) ^ 3 *
      Real.exp (∑' p : Nat.Primes, Real.log (if ¬((p : ℕ) ∣ q) then eulerFactorC p else 1)) := by
  have hpos : ∀ p : Nat.Primes, 0 < if ¬((p : ℕ) ∣ q) then eulerFactorC p else 1 := fun p ↦ by
    by_cases hp : (p : ℕ) ∣ q
    · simp [hp]
    · simp only [hp, not_false_eq_true, ↓reduceIte]; linarith [(eulerTermC_bounds p.2.two_le).1]
  rw [eulerConstC_def, Real.rexp_tsum_eq_tprod hpos (summable_log_eulerC q)]; congr 1

private lemma eulerConstC_near_one_of_primes_gt :
    ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K q₁ : ℕ, K₀ ≤ K → 1 ≤ q₁ →
      (∀ p : ℕ, p.Prime → p ∣ q₁ → K < p) →
      (99 / 100 : ℝ) * eulerConstC 1 ≤ eulerConstC q₁ := by
  have hδ : 0 < -Real.log (99 / 100 : ℝ) := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  obtain ⟨s₀, hs₀⟩ := tsum_compl_lt_of_summable summable_inv_sq_primes (fun _ ↦ by positivity) hδ
  refine ⟨max 2 (s₀.sup fun p : Nat.Primes ↦ (p : ℕ)), le_max_left _ _, fun K q₁ hK _ hgt ↦ ?_⟩
  have hdiff_sum : Summable (fun p : Nat.Primes ↦
      if (p : ℕ) ∣ q₁ then Real.log (eulerFactorC p) else 0) :=
    (summable_log_eulerC 1).of_nonneg_of_le
      (fun p ↦ by split_ifs <;>
        [exact Real.log_nonneg (by linarith [(eulerTermC_bounds p.2.two_le).1]); exact le_rfl])
      (fun p ↦ by simp only [p.2.not_dvd_one, not_false_eq_true, ↓reduceIte]; split_ifs <;>
        [exact le_rfl; exact Real.log_nonneg (by linarith [(eulerTermC_bounds p.2.two_le).1])])
  have htail_sum : Summable (fun p : Nat.Primes ↦
      if p ∉ s₀ then (20 : ℝ) / ((p : ℕ) : ℝ) ^ 2 else 0) :=
    summable_inv_sq_primes.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> first | exact le_rfl | positivity)
  have hpt : ∀ p : Nat.Primes,
      (if (p : ℕ) ∣ q₁ then Real.log (eulerFactorC p) else 0) ≤
        if p ∉ s₀ then (20 : ℝ) / ((p : ℕ) : ℝ) ^ 2 else 0 := fun p ↦ by
    by_cases hp : (p : ℕ) ∣ q₁
    · have hnot : p ∉ s₀ := fun hm ↦ by
        have : (p : ℕ) ≤ s₀.sup (fun x : Nat.Primes ↦ (x : ℕ)) := Finset.le_sup hm
        have := hgt p p.2 hp; omega
      simp only [hp, hnot, not_false_eq_true, ↓reduceIte]
      exact (Real.log_le_sub_one_of_pos (by linarith [(eulerTermC_bounds p.2.two_le).1])).trans
        (eulerTermC_bounds p.2.two_le).2
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]; split_ifs <;> positivity
  have hsub_eq : (∑' p : Nat.Primes, Real.log (if ¬((p : ℕ) ∣ 1) then eulerFactorC p else 1)) -
      (∑' p : Nat.Primes, Real.log (if ¬((p : ℕ) ∣ q₁) then eulerFactorC p else 1)) =
      ∑' p : Nat.Primes, if (p : ℕ) ∣ q₁ then Real.log (eulerFactorC p) else 0 := by
    rw [← (summable_log_eulerC 1).tsum_sub (summable_log_eulerC q₁)]
    exact tsum_congr fun p ↦ by
      simp only [p.2.not_dvd_one, not_false_eq_true, ↓reduceIte]
      by_cases hp : (p : ℕ) ∣ q₁ <;> simp [hp]
  have hexp_le : (99 / 100 : ℝ) *
      Real.exp (∑' p : Nat.Primes, Real.log (if ¬((p : ℕ) ∣ 1) then eulerFactorC p else 1)) ≤
      Real.exp (∑' p : Nat.Primes, Real.log (if ¬((p : ℕ) ∣ q₁) then eulerFactorC p else 1)) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 99 / 100), ← Real.exp_add, Real.exp_le_exp]
    linarith [(hdiff_sum.tsum_le_tsum hpt htail_sum).trans hs₀.le]
  rw [eulerConstC_eq_mul_exp 1, eulerConstC_eq_mul_exp q₁]
  linarith [mul_le_mul_of_nonneg_left hexp_le
    (pow_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) 3)]

/-! ### Exact truncated-sum factorization for `q₂ = 1`, `q₃ = 1` -/

private lemma mainTermOne_ne_zero_props {q₁ q₂ q₃ : ℕ} {p : ℕ × ℕ × ℕ}
    (hne : mainTermOne q₁ q₂ q₃ p ≠ 0) :
    1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2 ∧ Squarefree p.1 ∧ Squarefree p.2.1 ∧ Squarefree p.2.2 := by
  have hsq : ∀ {n : ℕ}, (ArithmeticFunction.moebius n : ℝ) ≠ 0 → Squarefree n := fun hn ↦ by
    by_contra hc; exact hn (by simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hc])
  refine ⟨Nat.pos_of_ne_zero fun h ↦ hne (by simp [mainTermOne_def, h]),
    Nat.pos_of_ne_zero fun h ↦ hne (by simp [mainTermOne_def, h]),
    Nat.pos_of_ne_zero fun h ↦ hne (by simp [mainTermOne_def, h]),
    hsq fun hn ↦ hne (by simp [mainTermOne_def, hn]),
    hsq fun hn ↦ hne (by simp [mainTermOne_def, hn]),
    hsq fun hn ↦ hne (by simp [mainTermOne_def, hn])⟩

private lemma mainTermTwo_ne_zero_props {q₁ q₂ q₃ : ℕ} (hq₃ : Odd q₃) {p : ℕ × ℕ × ℕ}
    (hne : mainTermTwo q₁ q₂ q₃ p ≠ 0) :
    1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2 ∧ Squarefree p.1 ∧ Squarefree p.2.1 ∧ Squarefree p.2.2 := by
  rw [mainTermTwo_def] at hne
  split_ifs at hne with hodd
  · have hodd_κ : Odd (natLcm3 q₃ p.2.2 p.2.1) := Odd.of_dvd_nat (hq₃.mul (hodd.2.2.mul hodd.2.1))
      (natLcm3_def q₃ p.2.2 p.2.1 ▸ (Nat.lcm_dvd_mul _ _).trans
        (mul_dvd_mul_left q₃ (Nat.lcm_dvd_mul _ _)))
    refine @mainTermOne_ne_zero_props q₁ q₂ q₃ p fun h0 ↦ hne ?_
    rw [mainTermOne_def] at h0; rw [gammaApprox_two_mul_of_odd hodd_κ]; linarith
  · exact absurd rfl hne

private lemma natLcm3_factor_left {q₁ d u v' : ℕ} (hd : d ∣ q₁)
    (hu : u.Coprime q₁) (hv' : v'.Coprime q₁) :
    natLcm3 q₁ u (d * v') = q₁ * natLcm3 1 u v' := by
  have hcop : q₁.Coprime (natLcm3 1 u v') := by
    rw [natLcm3_def, Nat.lcm_one_left]
    exact (hu.symm.mul_right hv'.symm).coprime_dvd_right (Nat.lcm_dvd_mul u v')
  refine Nat.dvd_antisymm ?_ (hcop.mul_dvd_of_dvd_of_dvd (natLcm3_dvd_iff.mp dvd_rfl).1 ?_)
  · rw [natLcm3_dvd_iff]
    exact ⟨dvd_mul_right _ _, ((natLcm3_dvd_iff.mp dvd_rfl).2.1).trans (dvd_mul_left _ _),
      mul_dvd_mul hd ((natLcm3_dvd_iff.mp dvd_rfl).2.2)⟩
  · rw [natLcm3_dvd_iff]
    exact ⟨one_dvd _, (natLcm3_dvd_iff.mp dvd_rfl).2.1,
      (dvd_mul_left v' d).trans (natLcm3_dvd_iff.mp dvd_rfl).2.2⟩

private lemma natLcm3_one_right_mul {d r v' : ℕ} (hdr : d.Coprime r) (hdv : d.Coprime v') :
    natLcm3 1 r (d * v') = d * natLcm3 1 r v' := by
  have hcop : d.Coprime (natLcm3 1 r v') := by
    rw [natLcm3_def, Nat.lcm_one_left]
    exact (hdr.mul_right hdv).coprime_dvd_right (Nat.lcm_dvd_mul r v')
  refine Nat.dvd_antisymm ?_ (hcop.mul_dvd_of_dvd_of_dvd
    ((dvd_mul_right d v').trans (natLcm3_dvd_iff.mp dvd_rfl).2.2) ?_)
  · rw [natLcm3_dvd_iff]
    exact ⟨one_dvd _, ((natLcm3_dvd_iff.mp dvd_rfl).2.1).trans (dvd_mul_left _ _),
      mul_dvd_mul_left d ((natLcm3_dvd_iff.mp dvd_rfl).2.2)⟩
  · rw [natLcm3_dvd_iff]
    exact ⟨one_dvd _, (natLcm3_dvd_iff.mp dvd_rfl).2.1,
      (dvd_mul_left v' d).trans (natLcm3_dvd_iff.mp dvd_rfl).2.2⟩

private lemma coprime_of_le_of_primes_gt {n q₁ K : ℕ} (hn1 : 1 ≤ n) (hnK : n ≤ K)
    (hgt : ∀ p : ℕ, p.Prime → p ∣ q₁ → K < p) : n.Coprime q₁ := by
  by_contra hnc
  have hpn : (Nat.gcd n q₁).minFac ≤ n :=
    Nat.le_of_dvd hn1 ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_left n q₁))
  exact absurd (hgt _ (Nat.minFac_prime hnc)
    ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_right n q₁))) (by omega)

private lemma coprime_div_gcd_of_squarefree {q₁ v : ℕ} (hv : Squarefree v) :
    (v / Nat.gcd q₁ v).Coprime q₁ := by
  by_contra hnc
  set p := (Nat.gcd (v / Nat.gcd q₁ v) q₁).minFac
  have hdv : Nat.gcd q₁ v * (v / Nat.gcd q₁ v) = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right q₁ v)
  have hp_v' : p ∣ v / Nat.gcd q₁ v := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ q₁)
  have hp_d : p ∣ Nat.gcd q₁ v := Nat.dvd_gcd
    ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ q₁)) (hdv ▸ hp_v'.trans (dvd_mul_left _ _))
  exact (Nat.minFac_prime hnc).ne_one (Nat.isUnit_iff.mp (hv p (hdv ▸ mul_dvd_mul hp_d hp_v')))

private lemma gammaApprox_coprime_mul {d κ : ℕ} (hd : 1 ≤ d) (hκ : 1 ≤ κ)
    (hsq : Squarefree d) (hcop : d.Coprime κ) :
    gammaApprox (d * κ) = (∏ p ∈ d.primeFactors, localFactorXi 1 p) * gammaApprox κ := by
  have hd0 : d ≠ 0 := by omega
  have hκ0 : κ ≠ 0 := by omega
  rw [gammaApprox_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (mul_ne_zero hd0 hκ0 h)),
    gammaApprox_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hκ0 h)),
    Nat.primeFactors_mul hd0 hκ0, Finset.prod_union hcop.disjoint_primeFactors]
  have hd_prod : ∏ p ∈ d.primeFactors, localFactorXi ((d * κ).factorization p) p =
      ∏ p ∈ d.primeFactors, localFactorXi 1 p := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnpκ : ¬(p ∣ κ) := fun h ↦ hp_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd hpd h)
    rw [Nat.factorization_mul hd0 hκ0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnpκ, add_zero,
      Nat.factorization_eq_one_of_squarefree hsq hp_pr hpd]
  have hκ_prod : ∏ p ∈ κ.primeFactors, localFactorXi ((d * κ).factorization p) p =
      ∏ p ∈ κ.primeFactors, localFactorXi (κ.factorization p) p := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hnpd : ¬(p ∣ d) := fun h ↦ (Nat.prime_of_mem_primeFactors hp).not_dvd_one
      (hcop ▸ Nat.dvd_gcd h (Nat.dvd_of_mem_primeFactors hp))
    rw [Nat.factorization_mul hd0 hκ0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnpd, zero_add]
  rw [hd_prod, hκ_prod]; ring

private lemma mainTermOne_factor_eq {q₁ d u v' r : ℕ} (hq₁ : 1 ≤ q₁) (hd : d ∣ q₁)
    (hv' : 1 ≤ v') (hr : 1 ≤ r) (hsq_d : Squarefree d)
    (hc_uq : u.Coprime q₁) (hc_vq : v'.Coprime q₁) (hc_rq : r.Coprime q₁) :
    mainTermOne q₁ 1 1 (u, d * v', r) =
      ((ArithmeticFunction.moebius q₁ : ℝ) / (q₁.totient : ℝ)) *
        ((ArithmeticFunction.moebius d : ℝ) * ∏ p ∈ d.primeFactors, localFactorXi 1 p) *
        mainTermOne 1 1 1 (u, v', r) := by
  have hdv : d.Coprime v' := hc_vq.symm.coprime_dvd_left hd
  have hdr : d.Coprime r := hc_rq.symm.coprime_dvd_left hd
  have hcop_L1 : q₁.Coprime (natLcm3 1 u v') := by
    rw [natLcm3_def, Nat.lcm_one_left]
    exact (hc_uq.symm.mul_right hc_vq.symm).coprime_dvd_right (Nat.lcm_dvd_mul u v')
  have hcop_L3 : d.Coprime (natLcm3 1 r v') := by
    rw [natLcm3_def, Nat.lcm_one_left]
    exact (hdr.mul_right hdv).coprime_dvd_right (Nat.lcm_dvd_mul r v')
  rw [mainTermOne_def, mainTermOne_def, natLcm3_factor_left hd hc_uq hc_vq,
    natLcm3_one_right_mul hdr hdv,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hdv,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_L1,
    Nat.totient_mul hcop_L1, gammaApprox_coprime_mul (Nat.pos_of_dvd_of_pos hd hq₁)
      (one_le_natLcm3 le_rfl hr hv') hsq_d hcop_L3]
  push_cast; ring

private lemma mainTermTwo_factor_eq {q₁ d u v' r : ℕ} (hq₁ : 1 ≤ q₁) (hq₁_odd : Odd q₁)
    (hd : d ∣ q₁) (hv' : 1 ≤ v') (hr : 1 ≤ r) (hsq_d : Squarefree d)
    (hc_uq : u.Coprime q₁) (hc_vq : v'.Coprime q₁) (hc_rq : r.Coprime q₁) :
    mainTermTwo q₁ 1 1 (u, d * v', r) =
      ((ArithmeticFunction.moebius q₁ : ℝ) / (q₁.totient : ℝ)) *
        ((ArithmeticFunction.moebius d : ℝ) * ∏ p ∈ d.primeFactors, localFactorXi 1 p) *
        mainTermTwo 1 1 1 (u, v', r) := by
  have hd_odd : Odd d := Odd.of_dvd_nat hq₁_odd hd
  rw [mainTermTwo_def, mainTermTwo_def]; simp only [Nat.odd_mul, hd_odd, true_and]
  split_ifs with hodd
  · have hodd_lcm : ∀ a b : ℕ, Odd a → Odd b → Odd (natLcm3 1 a b) := fun a b ha hb ↦
      Odd.of_dvd_nat (ha.mul hb) (natLcm3_def 1 a b ▸ (Nat.lcm_dvd_mul _ _).trans
        (by simpa only [one_mul] using Nat.lcm_dvd_mul a b))
    rw [gammaApprox_two_mul_of_odd (hodd_lcm r (d * v') hodd.2.2 (hd_odd.mul hodd.2.1)),
      gammaApprox_two_mul_of_odd (hodd_lcm r v' hodd.2.2 hodd.2.1)]
    have hm1 := mainTermOne_factor_eq hq₁ hd hv' hr hsq_d hc_uq hc_vq hc_rq
    rw [mainTermOne_def, mainTermOne_def] at hm1; linarith
  · ring

private lemma sum_divisors_moebius_prod_localFactorXi_eq {q₁ : ℕ} (hq₁ : 1 ≤ q₁) :
    ∑ d ∈ q₁.divisors,
        (ArithmeticFunction.moebius d : ℝ) * ∏ p ∈ d.primeFactors, localFactorXi 1 p =
      ((q₁.totient : ℝ) / (q₁ : ℝ)) ^ 3 := by
  let xiProd : ArithmeticFunction ℝ :=
    ⟨fun n ↦ if n = 0 then 0 else ∏ p ∈ n.primeFactors, localFactorXi 1 p, rfl⟩
  have hmult : xiProd.IsMultiplicative := ⟨by simp [xiProd], fun {a b} hab ↦ by
    by_cases ha : a = 0; · subst ha; simp [xiProd]
    by_cases hb : b = 0; · subst hb; simp [xiProd]
    simp only [xiProd, ArithmeticFunction.coe_mk, ha, hb, mul_ne_zero ha hb, ↓reduceIte,
      Nat.primeFactors_mul ha hb, Finset.prod_union hab.disjoint_primeFactors]⟩
  have hprod := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub (R := ℝ)
    xiProd hmult (Nat.ne_of_gt hq₁)
  have hrhs : ∑ d ∈ q₁.divisors, (ArithmeticFunction.moebius d : ℝ) * xiProd d =
      ∑ d ∈ q₁.divisors,
        (ArithmeticFunction.moebius d : ℝ) * ∏ p ∈ d.primeFactors, localFactorXi 1 p :=
    Finset.sum_congr rfl fun d hd ↦ by simp [xiProd, (Nat.pos_of_mem_divisors hd).ne']
  have hlhs : ∏ p ∈ q₁.primeFactors, (1 - xiProd p) = ((q₁.totient : ℝ) / (q₁ : ℝ)) ^ 3 := by
    rw [← prod_one_sub_inv_totient (Nat.ne_of_gt hq₁), ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    simp only [xiProd, ArithmeticFunction.coe_mk, hp_pr.ne_zero, ↓reduceIte,
      hp_pr.primeFactors, Finset.prod_singleton, localFactorXi_one p hp_pr.ne_zero, one_div]
    ring
  rw [← hrhs, ← hprod, hlhs]

private lemma multFuncH_eq_moebius_div_sq {q₁ : ℕ} (hq₁ : 1 ≤ q₁) (hsq : Squarefree q₁) :
    multFuncH q₁ =
      ((ArithmeticFunction.moebius q₁ : ℝ) / (q₁ : ℝ)) * ((q₁.totient : ℝ) / (q₁ : ℝ)) := by
  have hq₁_ne : q₁ ≠ 0 := by omega
  rw [multFuncH_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hq₁_ne h)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hsq))]
  have hfac : ∏ p ∈ q₁.primeFactors, -(((p : ℝ) - 1) / (p : ℝ) ^ 2) =
      (∏ _p ∈ q₁.primeFactors, (-1 : ℝ)) *
        (∏ p ∈ q₁.primeFactors, (1 - (p : ℝ)⁻¹)) * (∏ p ∈ q₁.primeFactors, (p : ℝ))⁻¹ := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    field_simp [Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero]
  have hmu : ∏ _p ∈ q₁.primeFactors, (-1 : ℝ) = (ArithmeticFunction.moebius q₁ : ℝ) := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsq,
      ← (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hq₁_ne).mpr hsq,
      ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
    push_cast; simp [Finset.prod_const]
  rw [hfac, hmu, prod_one_sub_inv_totient hq₁_ne, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree hsq]; ring

private noncomputable def truncOne (R Q : ℝ) (q₁ q₂ q₃ : ℕ) : ℝ :=
  ∑' p : ℕ × ℕ × ℕ,
    if (natLcm3 q₁ p.1 p.2.1 : ℝ) ≤ R ∧ (natLcm3 q₂ p.1 p.2.2 : ℝ) ≤ Q then
      mainTermOne q₁ q₂ q₃ p else 0

private noncomputable def truncTwo (R Q : ℝ) (q₁ q₂ q₃ : ℕ) : ℝ :=
  2 * ∑' p : ℕ × ℕ × ℕ,
    if (natLcm3 q₁ p.1 p.2.1 : ℝ) ≤ R / 2 ∧ (natLcm3 q₂ p.1 p.2.2 : ℝ) ≤ Q / 2 then
      mainTermTwo q₁ q₂ q₃ p else 0

private lemma coeffSErrTwo_eq_truncOne_sub (R Q : ℝ) (q₁ q₂ q₃ : ℕ) :
    coeffSErrTwo R Q q₁ q₂ q₃ = truncOne R Q q₁ q₂ q₃ - coeffSMainOne q₁ q₂ q₃ := by
  have hsub := (summable_mainTermOne q₁ q₂ q₃).tsum_sub (summable_coeffSErrTwo_term R Q q₁ q₂ q₃)
  have hcongr : (∑' p : ℕ × ℕ × ℕ,
      (mainTermOne q₁ q₂ q₃ p -
        if ¬((natLcm3 q₁ p.1 p.2.1 : ℝ) ≤ R ∧ (natLcm3 q₂ p.1 p.2.2 : ℝ) ≤ Q) then
          mainTermOne q₁ q₂ q₃ p else 0)) = truncOne R Q q₁ q₂ q₃ :=
    tsum_congr fun p ↦ by split_ifs <;> ring
  rw [coeffSErrTwo_def, coeffSMainOne_def]; linarith

private lemma coeffSErrTwoTwo_eq_truncTwo_sub (R Q : ℝ) (q₁ q₂ q₃ : ℕ) :
    coeffSErrTwoTwo R Q q₁ q₂ q₃ = truncTwo R Q q₁ q₂ q₃ - coeffSMainTwo q₁ q₂ q₃ := by
  have hsub := (summable_mainTermTwo q₁ q₂ q₃).tsum_sub (summable_coeffSErrTwoTwo_term R Q q₁ q₂ q₃)
  have hcongr : 2 * (∑' p : ℕ × ℕ × ℕ,
      (mainTermTwo q₁ q₂ q₃ p -
        if ¬((natLcm3 q₁ p.1 p.2.1 : ℝ) ≤ R / 2 ∧ (natLcm3 q₂ p.1 p.2.2 : ℝ) ≤ Q / 2) then
          mainTermTwo q₁ q₂ q₃ p else 0)) = truncTwo R Q q₁ q₂ q₃ := by
    rw [truncTwo]; congr 1; exact tsum_congr fun p ↦ by split_ifs <;> ring
  rw [coeffSErrTwoTwo_def, coeffSMainTwo_def]; linarith

private def truncBox (K q₁ : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 K ×ˢ (Finset.Icc 1 (K * q₁) ×ˢ Finset.Icc 1 K)).filter
    (fun p ↦ Squarefree p.2.1 ∧ natLcm3 q₁ p.1 p.2.1 ≤ K * q₁ ∧ natLcm3 1 p.1 p.2.2 ≤ K)

private lemma trunc_tsum_eq_sum {K q₁ : ℕ} (hq₁ : 1 ≤ q₁) (F : ℕ × ℕ × ℕ → ℝ)
    (hsupp : ∀ p, F p ≠ 0 →
      1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2 ∧ Squarefree p.1 ∧ Squarefree p.2.1 ∧ Squarefree p.2.2) :
    (∑' p : ℕ × ℕ × ℕ, if (natLcm3 q₁ p.1 p.2.1 : ℝ) ≤ (K : ℝ) * (q₁ : ℝ) ∧
        (natLcm3 1 p.1 p.2.2 : ℝ) ≤ (K : ℝ) then F p else 0) =
      ∑ p ∈ truncBox K q₁, F p := by
  have hbox : ∀ p : ℕ × ℕ × ℕ, p ∉ truncBox K q₁ →
      (if (natLcm3 q₁ p.1 p.2.1 : ℝ) ≤ (K : ℝ) * (q₁ : ℝ) ∧
          (natLcm3 1 p.1 p.2.2 : ℝ) ≤ (K : ℝ) then F p else 0) = 0 := fun ⟨u, v, r⟩ hp ↦ by
    by_contra hne; split_ifs at hne with hc
    · obtain ⟨hu1, hv1, hr1, _, hsv, _⟩ := hsupp (u, v, r) hne
      have hc1 : natLcm3 q₁ u v ≤ K * q₁ := by exact_mod_cast hc.1
      have hc2 : natLcm3 1 u r ≤ K := by exact_mod_cast hc.2
      exact hp <| Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu1,
        (Nat.le_of_dvd (one_le_natLcm3 le_rfl hu1 hr1) (natLcm3_dvd_iff.mp dvd_rfl).2.1).trans
          hc2⟩, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hv1,
        (Nat.le_of_dvd (one_le_natLcm3 hq₁ hu1 hv1) (natLcm3_dvd_iff.mp dvd_rfl).2.2).trans
          hc1⟩, Finset.mem_Icc.mpr ⟨hr1,
        (Nat.le_of_dvd (one_le_natLcm3 le_rfl hu1 hr1) (natLcm3_dvd_iff.mp dvd_rfl).2.2).trans
          hc2⟩⟩⟩, hsv, hc1, hc2⟩
    · exact absurd rfl hne
  rw [tsum_eq_sum hbox]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hc := (Finset.mem_filter.mp hp).2.2
  simp [(by exact_mod_cast hc.1 : (natLcm3 q₁ p.1 p.2.1 : ℝ) ≤ (K : ℝ) * (q₁ : ℝ)),
    (by exact_mod_cast hc.2 : (natLcm3 1 p.1 p.2.2 : ℝ) ≤ (K : ℝ))]

private lemma tsum_trunc_factor {K q₁ : ℕ} (hq₁ : 1 ≤ q₁) (hsq : Squarefree q₁)
    (hgt : ∀ p : ℕ, p.Prime → p ∣ q₁ → K < p) (Fq F₁ : ℕ × ℕ × ℕ → ℝ)
    (hsupp_q : ∀ p, Fq p ≠ 0 →
      1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2 ∧ Squarefree p.1 ∧ Squarefree p.2.1 ∧ Squarefree p.2.2)
    (hsupp_1 : ∀ p, F₁ p ≠ 0 →
      1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2 ∧ Squarefree p.1 ∧ Squarefree p.2.1 ∧ Squarefree p.2.2)
    (hfac : ∀ d u v' r : ℕ, d ∣ q₁ → 1 ≤ v' → 1 ≤ r →
      u.Coprime q₁ → v'.Coprime q₁ → r.Coprime q₁ → Squarefree d →
      Fq (u, d * v', r) =
        ((ArithmeticFunction.moebius q₁ : ℝ) / (q₁.totient : ℝ)) *
          ((ArithmeticFunction.moebius d : ℝ) * ∏ p ∈ d.primeFactors, localFactorXi 1 p) *
          F₁ (u, v', r)) :
    (∑' p : ℕ × ℕ × ℕ, if (natLcm3 q₁ p.1 p.2.1 : ℝ) ≤ (K : ℝ) * (q₁ : ℝ) ∧
        (natLcm3 1 p.1 p.2.2 : ℝ) ≤ (K : ℝ) then Fq p else 0) =
      ((ArithmeticFunction.moebius q₁ : ℝ) / (q₁ : ℝ)) * ((q₁.totient : ℝ) / (q₁ : ℝ)) ^ 2 *
        (∑' p : ℕ × ℕ × ℕ, if (natLcm3 1 p.1 p.2.1 : ℝ) ≤ (K : ℝ) ∧
            (natLcm3 1 p.1 p.2.2 : ℝ) ≤ (K : ℝ) then F₁ p else 0) := by
  have h1_tsum : (∑' p : ℕ × ℕ × ℕ, if (natLcm3 1 p.1 p.2.1 : ℝ) ≤ (K : ℝ) ∧
        (natLcm3 1 p.1 p.2.2 : ℝ) ≤ (K : ℝ) then F₁ p else 0) = ∑ p ∈ truncBox K 1, F₁ p := by
    simpa only [Nat.cast_one, mul_one] using trunc_tsum_eq_sum (K := K) (q₁ := 1) le_rfl F₁ hsupp_1
  rw [trunc_tsum_eq_sum hq₁ Fq hsupp_q, h1_tsum]
  have hbij : ∑ x ∈ q₁.divisors ×ˢ truncBox K 1,
      ((ArithmeticFunction.moebius q₁ : ℝ) / (q₁.totient : ℝ)) *
        ((ArithmeticFunction.moebius x.1 : ℝ) * ∏ p ∈ x.1.primeFactors, localFactorXi 1 p) *
        F₁ x.2 = ∑ p ∈ truncBox K q₁, Fq p := by
    refine Finset.sum_nbij' (fun x ↦ (x.2.1, x.1 * x.2.2.1, x.2.2.2))
      (fun p ↦ (Nat.gcd q₁ p.2.1, (p.1, p.2.1 / Nat.gcd q₁ p.2.1, p.2.2))) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨d, u, v', r⟩ hx
      simp only [Finset.mem_product, Nat.mem_divisors, truncBox, Finset.mem_filter,
        Finset.mem_Icc] at hx ⊢
      rcases hx with ⟨⟨hdq, _⟩, ⟨⟨⟨hu1, huK⟩, ⟨hv1, hvK⟩, ⟨hr1, hrK⟩⟩, hsv, hc1, hc2⟩⟩
      have hdv : d.Coprime v' :=
        (coprime_of_le_of_primes_gt hv1 (by omega) hgt).symm.coprime_dvd_left hdq
      have hlcm : natLcm3 q₁ u (d * v') = q₁ * natLcm3 1 u v' := natLcm3_factor_left hdq
        (coprime_of_le_of_primes_gt hu1 huK hgt) (coprime_of_le_of_primes_gt hv1 (by omega) hgt)
      refine ⟨⟨⟨hu1, huK⟩, ⟨Nat.mul_pos (Nat.pos_of_dvd_of_pos hdq hq₁) hv1,
        (Nat.mul_le_mul_left d (by omega : v' ≤ K)).trans
          ((Nat.mul_le_mul_right K (Nat.le_of_dvd hq₁ hdq)).trans_eq (mul_comm q₁ K))⟩,
        ⟨hr1, hrK⟩⟩, (Nat.squarefree_mul hdv).mpr ⟨hsq.squarefree_of_dvd hdq, hsv⟩, ?_, hc2⟩
      rw [hlcm, mul_comm K q₁]; exact Nat.mul_le_mul_left q₁ (by simpa using hc1)
    · rintro ⟨u, v, r⟩ hp
      simp only [truncBox, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Nat.mem_divisors] at hp ⊢
      rcases hp with ⟨⟨⟨hu1, huK⟩, ⟨hv1, _⟩, ⟨hr1, hrK⟩⟩, hsv, hc1, hc2⟩
      set d := Nat.gcd q₁ v; set v' := v / d
      have hdq : d ∣ q₁ := Nat.gcd_dvd_left q₁ v
      have hdv_eq : d * v' = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right q₁ v)
      have hv'1 : 1 ≤ v' := Nat.pos_of_mul_pos_left (hdv_eq ▸ hv1)
      have hlcm : natLcm3 q₁ u v = q₁ * natLcm3 1 u v' := by
        rw [← hdv_eq]; exact natLcm3_factor_left hdq (coprime_of_le_of_primes_gt hu1 huK hgt)
          (coprime_div_gcd_of_squarefree (q₁ := q₁) hsv)
      have hc1' : natLcm3 1 u v' ≤ K :=
        Nat.le_of_mul_le_mul_left (by rw [← hlcm, mul_comm]; exact hc1) hq₁
      have hv'K : v' ≤ K :=
        (Nat.le_of_dvd (one_le_natLcm3 le_rfl hu1 hv'1) (natLcm3_dvd_iff.mp dvd_rfl).2.2).trans hc1'
      exact ⟨⟨hdq, by omega⟩, ⟨⟨⟨hu1, huK⟩, ⟨hv'1, by omega⟩, ⟨hr1, hrK⟩⟩,
        hsv.squarefree_of_dvd (hdv_eq ▸ dvd_mul_left v' d), by omega, hc2⟩⟩
    · rintro ⟨d, u, v', r⟩ hx
      simp only [Finset.mem_product, Nat.mem_divisors, truncBox, Finset.mem_filter,
        Finset.mem_Icc] at hx
      rcases hx with ⟨⟨hdq, _⟩, ⟨⟨_, ⟨hv1, hvK⟩, _⟩, _⟩⟩
      have hgcd : Nat.gcd q₁ (d * v') = d := Nat.dvd_antisymm
        (((coprime_of_le_of_primes_gt hv1 (by omega) hgt).symm.coprime_dvd_left
          (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_right (Nat.gcd_dvd_right q₁ (d * v')))
        (Nat.dvd_gcd hdq (dvd_mul_right d v'))
      dsimp only; rw [hgcd, Nat.mul_div_cancel_left v' (Nat.pos_of_dvd_of_pos hdq hq₁)]
    · rintro ⟨u, v, r⟩ _; dsimp only; rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right q₁ v)]
    · rintro ⟨d, u, v', r⟩ hx
      simp only [Finset.mem_product, Nat.mem_divisors, truncBox, Finset.mem_filter,
        Finset.mem_Icc] at hx
      rcases hx with ⟨⟨hdq, _⟩, ⟨⟨⟨hu1, huK⟩, ⟨hv1, hvK⟩, ⟨hr1, hrK⟩⟩, _⟩⟩
      exact (hfac d u v' r hdq hv1 hr1 (coprime_of_le_of_primes_gt hu1 huK hgt)
        (coprime_of_le_of_primes_gt hv1 (by omega) hgt)
        (coprime_of_le_of_primes_gt hr1 hrK hgt) (hsq.squarefree_of_dvd hdq)).symm
  rw [← hbij, Finset.sum_product]
  have hpull : (∑ d ∈ q₁.divisors, ∑ x ∈ truncBox K 1,
      ((ArithmeticFunction.moebius q₁ : ℝ) / (q₁.totient : ℝ)) *
        ((ArithmeticFunction.moebius d : ℝ) * ∏ p ∈ d.primeFactors, localFactorXi 1 p) *
        F₁ x) = ((ArithmeticFunction.moebius q₁ : ℝ) / (q₁.totient : ℝ)) *
      (∑ d ∈ q₁.divisors, (ArithmeticFunction.moebius d : ℝ) *
        ∏ p ∈ d.primeFactors, localFactorXi 1 p) * ∑ x ∈ truncBox K 1, F₁ x := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hpull, sum_divisors_moebius_prod_localFactorXi_eq hq₁]
  field_simp [Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq₁).ne']

/-! ### Asymptotics at `(1, 1, 1)` and explicit counterexamples -/

private lemma trunc_tail_le_of_summable (F : ℕ × ℕ × ℕ → ℝ) (hF : Summable (fun p ↦ |F p|))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K₁ : ℕ, 2 ≤ K₁ ∧ ∀ K : ℕ, K₁ ≤ K →
      |∑' p : ℕ × ℕ × ℕ,
        if ¬((natLcm3 1 p.1 p.2.1 : ℝ) ≤ (K : ℝ) ∧ (natLcm3 1 p.1 p.2.2 : ℝ) ≤ (K : ℝ)) then
          F p else 0| ≤ δ := by
  obtain ⟨F₀, hF₀⟩ := tsum_compl_lt_of_summable hF (fun _ ↦ abs_nonneg _) hδ
  refine ⟨max 2 (F₀.sup fun p ↦ max (natLcm3 1 p.1 p.2.1) (natLcm3 1 p.1 p.2.2)),
    le_max_left _ _, fun K hK ↦ ?_⟩
  let g : ℕ × ℕ × ℕ → ℝ := fun p ↦
    if ¬((natLcm3 1 p.1 p.2.1 : ℝ) ≤ (K : ℝ) ∧ (natLcm3 1 p.1 p.2.2 : ℝ) ≤ (K : ℝ)) then
      F p else 0
  have hg_sum : Summable (fun p ↦ |g p|) :=
    hF.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun p ↦ by dsimp only [g]; split_ifs <;> simp
  have htail_sum : Summable (fun p : ℕ × ℕ × ℕ ↦ if p ∉ F₀ then |F p| else 0) :=
    hF.of_nonneg_of_le (fun p ↦ by by_cases h : p ∉ F₀ <;> simp [h])
      (fun p ↦ by by_cases h : p ∉ F₀ <;> simp [h])
  have hpt : ∀ p, |g p| ≤ if p ∉ F₀ then |F p| else 0 := fun p ↦ by
    dsimp only [g]
    by_cases hcond : (natLcm3 1 p.1 p.2.1 : ℝ) ≤ (K : ℝ) ∧ (natLcm3 1 p.1 p.2.2 : ℝ) ≤ (K : ℝ)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd hcond h, abs_zero]; split_ifs <;> positivity
    · have hp_not : p ∉ F₀ := fun hmem ↦ by
        have hsup := (Finset.le_sup hmem (f := fun x : ℕ × ℕ × ℕ ↦
          max (natLcm3 1 x.1 x.2.1) (natLcm3 1 x.1 x.2.2))).trans ((le_max_right 2 _).trans hK)
        exact hcond ⟨by exact_mod_cast (le_max_left _ _).trans hsup,
          by exact_mod_cast (le_max_right _ _).trans hsup⟩
      rw [ite_eq_left_iff.mpr (absurd hcond), ite_eq_left_iff.mpr (absurd hp_not)]
  have hgn : Summable (fun p ↦ ‖g p‖) := by simpa only [Real.norm_eq_abs] using hg_sum
  have hnorm : |∑' p, g p| ≤ ∑' p, |g p| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hgn
  exact (hnorm.trans (hg_sum.tsum_le_tsum hpt htail_sum)).trans hF₀.le

private lemma powerfulPart_eq_one_of_squarefree {q : ℕ} (hsq : Squarefree q) :
    PaperLib.Nat.powerfulPart q = 1 := by
  have hsf : PaperLib.Nat.squarefreePart q = q :=
    PaperLib.Nat.squarefreePart_eq_self_of_squarefree hsq
  rcases eq_or_ne q 0 with rfl | hq0
  · exact absurd hsq not_squarefree_zero
  · have hmul : q * PaperLib.Nat.powerfulPart q = q * 1 := by
      calc q * PaperLib.Nat.powerfulPart q
          = PaperLib.Nat.squarefreePart q * PaperLib.Nat.powerfulPart q := by rw [hsf]
        _ = q := PaperLib.Nat.squarefreePart_mul_powerfulPart q
        _ = q * 1 := (mul_one q).symm
    exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hq0) hmul

private lemma counterexample_from_factor {θ ε C : ℝ} (c a : ℝ) (hθ0 : 0 < θ) (hC : 0 < C)
    (hc : 0 < c) (ha : 1 ≤ a) (errFn : ℝ → ℝ → ℕ → ℕ → ℕ → ℝ) (T₁ : ℕ → ℝ)
    (hT : ∃ K₁ : ℕ, 2 ≤ K₁ ∧ ∀ K : ℕ, K₁ ≤ K → T₁ K ≤ (101 / 100 : ℝ) * (c * eulerConstC 1))
    (herr_eq : ∀ K q₁ : ℕ, 2 ≤ K → 1 ≤ q₁ → Squarefree q₁ → Odd q₁ →
      (∀ p : ℕ, p.Prime → p ∣ q₁ → K < p) →
      errFn (a * (K : ℝ) * (q₁ : ℝ)) (a * (K : ℝ)) q₁ 1 1 =
        ((ArithmeticFunction.moebius q₁ : ℝ) / (q₁ : ℝ)) *
          (((q₁.totient : ℝ) / (q₁ : ℝ)) ^ 2 * T₁ K -
            ((q₁.totient : ℝ) / (q₁ : ℝ)) * (c * eulerConstC q₁))) :
    ∃ R Q : ℝ, 1 ≤ Q ∧ Q ≤ R ∧
      ∃ q₁ q₂ q₃ : ℕ, 1 ≤ q₁ ∧ 1 ≤ q₂ ∧ 1 ≤ q₃ ∧
        Squarefree q₁ ∧ Squarefree q₂ ∧ Odd (q₁ * q₂ * q₃) ∧
        q₁.Coprime q₂ ∧ q₂.Coprime q₃ ∧ q₁.Coprime q₃ ∧
        PaperLib.Nat.powerfulPart (q₁ * q₂ * q₃) ∣ q₃ ∧ (q₁ : ℝ) ≤ R ∧ (q₂ : ℝ) ≤ Q ∧ (q₃ : ℝ) ≤ R ∧
        C * (((q₃ : ℝ) ^ ε / ((q₁ * q₂ * q₃ : ℕ) : ℝ)) *
          (((q₁ : ℝ) / R) ^ θ + ((q₂ : ℝ) / Q) ^ θ)) < |errFn R Q q₁ q₂ q₃| := by
  set E₀ := c * eulerConstC 1
  have hE₀ : 0 < E₀ := mul_pos hc (eulerConstC_pos 1)
  obtain ⟨K₀, hK₀, hC_near⟩ := eulerConstC_near_one_of_primes_gt
  obtain ⟨K₁, _, hT_near⟩ := hT
  set K := max (max K₀ K₁) (⌈(max 1 (2 * C / ((1 / 10 : ℝ) * E₀))) ^ (1 / θ)⌉₊ + 1)
  have hK2 : 2 ≤ K := hK₀.trans ((le_max_left K₀ K₁).trans (le_max_left _ _))
  obtain ⟨q₁, hq₁_3, hq₁_sq, hq₁_odd, hgtK, hα0, hα1⟩ :=
    exists_primes_gt_prod_totient_between hK2
  have hq₁_1 : 1 ≤ q₁ := by omega
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by positivity
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK1_R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  refine ⟨a * (K : ℝ) * (q₁ : ℝ), a * (K : ℝ), one_le_mul_of_one_le_of_one_le ha hK1_R,
    le_mul_of_one_le_right (by positivity) (by exact_mod_cast hq₁_1), q₁, 1, 1, hq₁_1, le_rfl,
    le_rfl, hq₁_sq, squarefree_one, by simpa using hq₁_odd, Nat.coprime_one_right q₁, rfl,
    Nat.coprime_one_right q₁, by simp [powerfulPart_eq_one_of_squarefree hq₁_sq], ?_,
    (Nat.cast_one (R := ℝ)).symm ▸ one_le_mul_of_one_le_of_one_le ha hK1_R,
    (Nat.cast_one (R := ℝ)).symm ▸ one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le ha hK1_R) (by exact_mod_cast hq₁_1), ?_⟩
  · calc (q₁ : ℝ) = 1 * (q₁ : ℝ) := (one_mul _).symm
      _ ≤ a * (K : ℝ) * (q₁ : ℝ) :=
        mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le ha hK1_R) hq₁_pos.le
  · set α := (q₁.totient : ℝ) / (q₁ : ℝ)
    have hA : (99 / 100 : ℝ) * E₀ ≤ c * eulerConstC q₁ := by
      linarith [mul_le_mul_of_nonneg_left
        (hC_near K q₁ ((le_max_left K₀ K₁).trans (le_max_left _ _)) hq₁_1 hgtK) hc.le]
    have hT_le : T₁ K ≤ (101 / 100 : ℝ) * E₀ :=
      hT_near K ((le_max_right K₀ K₁).trans (le_max_left _ _))
    have h1 : E₀ * ((99 / 100 : ℝ) * α - (101 / 100 : ℝ) * α ^ 2) ≤
        α * (c * eulerConstC q₁) - α ^ 2 * T₁ K := by
      nlinarith [mul_le_mul_of_nonneg_left hA (by linarith : 0 ≤ α),
        mul_le_mul_of_nonneg_left hT_le (sq_nonneg α)]
    have h2 : (1 / 10 : ℝ) ≤ (99 / 100 : ℝ) * α - (101 / 100 : ℝ) * α ^ 2 := by nlinarith
    have hlow : (1 / 10 : ℝ) * E₀ ≤ |α ^ 2 * T₁ K - α * (c * eulerConstC q₁)| := by
      rw [abs_sub_comm]; exact (by nlinarith : (1 / 10 : ℝ) * E₀ ≤ _).trans (le_abs_self _)
    have hmu : |(ArithmeticFunction.moebius q₁ : ℝ) / (q₁ : ℝ)| = 1 / (q₁ : ℝ) := by
      rw [abs_div, abs_of_pos hq₁_pos, ArithmeticFunction.moebius_apply_of_squarefree hq₁_sq]
      push_cast; simp
    have herr_ge : ((1 / 10 : ℝ) * E₀) / (q₁ : ℝ) ≤
        |errFn (a * (K : ℝ) * (q₁ : ℝ)) (a * (K : ℝ)) q₁ 1 1| := by
      rw [herr_eq K q₁ hK2 hq₁_1 hq₁_sq hq₁_odd hgtK, abs_mul, hmu]
      calc ((1 / 10 : ℝ) * E₀) / (q₁ : ℝ) = (1 / (q₁ : ℝ)) * ((1 / 10 : ℝ) * E₀) := by ring
        _ ≤ (1 / (q₁ : ℝ)) * |α ^ 2 * T₁ K - α * (c * eulerConstC q₁)| :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
    have hB : (max 1 (2 * C / ((1 / 10 : ℝ) * E₀))) ^ (1 / θ) < (K : ℝ) := by
      have hceil := Nat.le_ceil ((max 1 (2 * C / ((1 / 10 : ℝ) * E₀))) ^ (1 / θ))
      have hle : (⌈(max 1 (2 * C / ((1 / 10 : ℝ) * E₀))) ^ (1 / θ)⌉₊ : ℝ) + 1 ≤ (K : ℝ) := by
        exact_mod_cast (le_max_right _ _ : _ ≤ K)
      linarith
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hB hθ0
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hθ0.ne', Real.rpow_one] at hpow
    have hK_pow : 2 * C / ((1 / 10 : ℝ) * E₀) < (K : ℝ) ^ θ := (le_max_right 1 _).trans_lt hpow
    have hlt_main : 2 * C / (K : ℝ) ^ θ < (1 / 10 : ℝ) * E₀ := by
      rw [div_lt_iff₀ (Real.rpow_pos_of_pos hK_pos θ)]
      rw [div_lt_iff₀ (by positivity)] at hK_pow; linarith
    have haK_le : (1 / (a * (K : ℝ))) ^ θ ≤ 1 / (K : ℝ) ^ θ := by
      rw [← show (1 / (K : ℝ)) ^ θ = 1 / (K : ℝ) ^ θ by
        rw [Real.div_rpow zero_le_one hK_pos.le, Real.one_rpow]]
      exact Real.rpow_le_rpow (by positivity)
        (one_div_le_one_div_of_le hK_pos (le_mul_of_one_le_left hK_pos.le ha)) hθ0.le
    have hdiv_q : (q₁ : ℝ) / (a * (K : ℝ) * (q₁ : ℝ)) = 1 / (a * (K : ℝ)) := by
      field_simp [hq₁_pos.ne', hK_pos.ne', (by linarith : a ≠ 0)]
    have hlhs_le : C * (((((1 : ℕ) : ℝ)) ^ ε / ((q₁ * 1 * 1 : ℕ) : ℝ)) *
        (((q₁ : ℝ) / (a * (K : ℝ) * (q₁ : ℝ))) ^ θ +
          (((1 : ℕ) : ℝ) / (a * (K : ℝ))) ^ θ)) ≤ (2 * C / (K : ℝ) ^ θ) / (q₁ : ℝ) := by
      rw [Nat.cast_one, Real.one_rpow, show ((q₁ * 1 * 1 : ℕ) : ℝ) = (q₁ : ℝ) by simp, hdiv_q]
      calc C * ((1 / (q₁ : ℝ)) * ((1 / (a * (K : ℝ))) ^ θ + (1 / (a * (K : ℝ))) ^ θ))
          ≤ C * ((1 / (q₁ : ℝ)) * (2 / (K : ℝ) ^ θ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              ((add_le_add haK_le haK_le).trans_eq (by ring)) (by positivity)) hC.le
        _ = (2 * C / (K : ℝ) ^ θ) / (q₁ : ℝ) := by ring
    exact hlhs_le.trans_lt ((div_lt_div_of_pos_right hlt_main hq₁_pos).trans_le herr_ge)

/-- Erratum 4 counterexample to the $q_3^\varepsilon$ upper bound claimed for
$E_2^{(1)}(q_1, q_2, q_3)$ in Proposition 6.11: no constant
$C(\theta, \varepsilon) > 0$ can bound $|E_2^{(1)}|$ by
$C \frac{q_3^\varepsilon}{q_1 q_2 q_3} ((q_1/R)^\theta + (q_2/Q)^\theta)$ uniformly over all
admissible tuples. -/
theorem coeffSErrTwo_bound_counterexample {θ ε : ℝ} (hθ0 : 0 < θ) :
    ∀ C : ℝ, 0 < C →
      ∃ R Q : ℝ, 1 ≤ Q ∧ Q ≤ R ∧
        ∃ q₁ q₂ q₃ : ℕ, 1 ≤ q₁ ∧ 1 ≤ q₂ ∧ 1 ≤ q₃ ∧
          Squarefree q₁ ∧ Squarefree q₂ ∧ Odd (q₁ * q₂ * q₃) ∧
          q₁.Coprime q₂ ∧ q₂.Coprime q₃ ∧ q₁.Coprime q₃ ∧
          PaperLib.Nat.powerfulPart (q₁ * q₂ * q₃) ∣ q₃ ∧
          (q₁ : ℝ) ≤ R ∧ (q₂ : ℝ) ≤ Q ∧ (q₃ : ℝ) ≤ R ∧
          C * (((q₃ : ℝ) ^ ε / ((q₁ * q₂ * q₃ : ℕ) : ℝ)) *
            (((q₁ : ℝ) / R) ^ θ + ((q₂ : ℝ) / Q) ^ θ)) <
            |coeffSErrTwo R Q q₁ q₂ q₃| := by
  intro C hC
  refine counterexample_from_factor (ε := ε) 1 1 hθ0 hC one_pos le_rfl coeffSErrTwo
    (fun K ↦ truncOne (K : ℝ) (K : ℝ) 1 1 1) ?_ ?_
  · obtain ⟨K₁, hK₁, hbd⟩ := trunc_tail_le_of_summable (mainTermOne 1 1 1)
      (summable_abs_mainTermOne 1 1 1)
      (mul_pos (by norm_num : (0 : ℝ) < 1 / 100) (eulerConstC_pos 1))
    refine ⟨K₁, hK₁, fun K hK ↦ ?_⟩
    have hmain1 : coeffSMainOne 1 1 1 = eulerConstC 1 := by
      simpa using coeffSMainOne_eq le_rfl le_rfl le_rfl squarefree_one squarefree_one rfl rfl rfl
    have hb := hbd K hK
    rw [← abs_neg, ← coeffSErrTwo_def, coeffSErrTwo_eq_truncOne_sub, hmain1] at hb
    linarith [(abs_le.mp hb).2]
  · intro K q₁ _ hq₁ hsq _ hgtK
    have htrunc : truncOne (1 * (K : ℝ) * (q₁ : ℝ)) (1 * (K : ℝ)) q₁ 1 1 =
        ((ArithmeticFunction.moebius q₁ : ℝ) / (q₁ : ℝ)) * ((q₁.totient : ℝ) / (q₁ : ℝ)) ^ 2 *
          truncOne (K : ℝ) (K : ℝ) 1 1 1 := by
      simp only [truncOne, one_mul]
      exact tsum_trunc_factor hq₁ hsq hgtK (mainTermOne q₁ 1 1) (mainTermOne 1 1 1)
        (fun _ ↦ mainTermOne_ne_zero_props) (fun _ ↦ mainTermOne_ne_zero_props)
        fun d _ v' r hd hv' hr hc_u hc_v hc_r hsq_d ↦
          mainTermOne_factor_eq hq₁ hd hv' hr hsq_d hc_u hc_v hc_r
    have hmain : coeffSMainOne q₁ 1 1 =
        ((ArithmeticFunction.moebius q₁ : ℝ) / (q₁ : ℝ)) *
          ((q₁.totient : ℝ) / (q₁ : ℝ)) * (1 * eulerConstC q₁) := by
      rw [coeffSMainOne_eq hq₁ le_rfl le_rfl hsq squarefree_one (Nat.coprime_one_right q₁) rfl
          (Nat.coprime_one_right q₁), mul_one, mul_one, multFuncK_one, mul_one,
        multFuncH_eq_moebius_div_sq hq₁ hsq]; ring
    rw [coeffSErrTwo_eq_truncOne_sub, htrunc, hmain]; ring

/-- Erratum 4 counterexample to the $q_3^\varepsilon$ upper bound claimed for
$E_2^{(2)}(q_1, q_2, q_3)$ in Proposition 6.11: no constant
$C(\theta, \varepsilon) > 0$ can bound $|E_2^{(2)}|$ by
$C \frac{q_3^\varepsilon}{q_1 q_2 q_3} ((q_1/R)^\theta + (q_2/Q)^\theta)$ uniformly over all
admissible odd tuples. -/
theorem coeffSErrTwoTwo_bound_counterexample {θ ε : ℝ} (hθ0 : 0 < θ) :
    ∀ C : ℝ, 0 < C →
      ∃ R Q : ℝ, 1 ≤ Q ∧ Q ≤ R ∧
        ∃ q₁ q₂ q₃ : ℕ, 1 ≤ q₁ ∧ 1 ≤ q₂ ∧ 1 ≤ q₃ ∧
          Squarefree q₁ ∧ Squarefree q₂ ∧ Odd (q₁ * q₂ * q₃) ∧
          q₁.Coprime q₂ ∧ q₂.Coprime q₃ ∧ q₁.Coprime q₃ ∧
          PaperLib.Nat.powerfulPart (q₁ * q₂ * q₃) ∣ q₃ ∧
          (q₁ : ℝ) ≤ R ∧ (q₂ : ℝ) ≤ Q ∧ (q₃ : ℝ) ≤ R ∧
          C * (((q₃ : ℝ) ^ ε / ((q₁ * q₂ * q₃ : ℕ) : ℝ)) *
            (((q₁ : ℝ) / R) ^ θ + ((q₂ : ℝ) / Q) ^ θ)) <
            |coeffSErrTwoTwo R Q q₁ q₂ q₃| := by
  intro C hC
  refine counterexample_from_factor (ε := ε) (1 / 14) 2 hθ0 hC (by norm_num) (by norm_num)
    coeffSErrTwoTwo (fun K ↦ truncTwo (2 * (K : ℝ)) (2 * (K : ℝ)) 1 1 1) ?_ ?_
  · obtain ⟨K₁, hK₁, hbd⟩ := trunc_tail_le_of_summable (mainTermTwo 1 1 1)
      (summable_abs_mainTermTwo 1 1 1)
      (mul_pos (by norm_num : (0 : ℝ) < 1 / 200)
        (mul_pos (by norm_num : (0 : ℝ) < 1 / 14) (eulerConstC_pos 1)))
    refine ⟨K₁, hK₁, fun K hK ↦ ?_⟩
    have hmain1 : coeffSMainOne 1 1 1 = eulerConstC 1 := by
      simpa using coeffSMainOne_eq le_rfl le_rfl le_rfl squarefree_one squarefree_one rfl rfl rfl
    have hmain2 : coeffSMainTwo 1 1 1 = (1 / 14 : ℝ) * eulerConstC 1 := by
      rw [coeffSMainTwo_eq le_rfl le_rfl le_rfl squarefree_one squarefree_one odd_one odd_one
        odd_one rfl rfl rfl, hmain1]
    have hb := hbd K hK
    have hbd2 : |truncTwo (2 * (K : ℝ)) (2 * (K : ℝ)) 1 1 1 -
        (1 / 14 : ℝ) * eulerConstC 1| ≤ (1 / 100 : ℝ) * ((1 / 14 : ℝ) * eulerConstC 1) := by
      rw [← hmain2, ← coeffSErrTwoTwo_eq_truncTwo_sub, coeffSErrTwoTwo_def, abs_neg, abs_mul,
        abs_of_nonneg zero_le_two, show (2 * (K : ℝ)) / 2 = (K : ℝ) by ring]
      linarith
    linarith [(abs_le.mp hbd2).2]
  · intro K q₁ _ hq₁ hsq hodd hgtK
    have htrunc : truncTwo (2 * (K : ℝ) * (q₁ : ℝ)) (2 * (K : ℝ)) q₁ 1 1 =
        ((ArithmeticFunction.moebius q₁ : ℝ) / (q₁ : ℝ)) * ((q₁.totient : ℝ) / (q₁ : ℝ)) ^ 2 *
          truncTwo (2 * (K : ℝ)) (2 * (K : ℝ)) 1 1 1 := by
      rw [truncTwo, truncTwo, show (2 * (K : ℝ) * (q₁ : ℝ)) / 2 = (K : ℝ) * (q₁ : ℝ) by ring,
        show (2 * (K : ℝ)) / 2 = (K : ℝ) by ring,
        tsum_trunc_factor hq₁ hsq hgtK (mainTermTwo q₁ 1 1) (mainTermTwo 1 1 1)
          (fun _ ↦ mainTermTwo_ne_zero_props odd_one) (fun _ ↦ mainTermTwo_ne_zero_props odd_one)
          fun d _ v' r hd hv' hr hc_u hc_v hc_r hsq_d ↦
            mainTermTwo_factor_eq hq₁ hodd hd hv' hr hsq_d hc_u hc_v hc_r]
      ring
    have hmain : coeffSMainTwo q₁ 1 1 =
        ((ArithmeticFunction.moebius q₁ : ℝ) / (q₁ : ℝ)) *
          ((q₁.totient : ℝ) / (q₁ : ℝ)) * ((1 / 14 : ℝ) * eulerConstC q₁) := by
      rw [coeffSMainTwo_eq hq₁ le_rfl le_rfl hsq squarefree_one hodd odd_one odd_one
          (Nat.coprime_one_right q₁) rfl (Nat.coprime_one_right q₁),
        coeffSMainOne_eq hq₁ le_rfl le_rfl hsq squarefree_one (Nat.coprime_one_right q₁) rfl
          (Nat.coprime_one_right q₁), mul_one, mul_one, multFuncK_one, mul_one,
        multFuncH_eq_moebius_div_sq hq₁ hsq]; ring
    rw [coeffSErrTwoTwo_eq_truncTwo_sub, htrunc, hmain]; ring

end Papers.arxiv_2609_14471

end
