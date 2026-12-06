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
public import Papers.arxiv_2609_14471.CoprimeHarmonic
public import Papers.arxiv_2609_14471.ShortIntervalExpSum

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Data.Nat.Squarefree
import Papers.arxiv_2609_14471.FejerKernel
import Papers.arxiv_2609_14471.GammaApprox
import Papers.arxiv_2609_14471.MinorArcs
import Papers.arxiv_2609_14471.ShortIntervalReduction

/-!
# Bound on the $\gamma$-Approximation Error Terms $E_1^{(1)}$ and $E_1^{(2)}$

This module formalizes Lemma 6.10 of Qijun Gu and Minh Quang Nguyễn's
conditional power-saving bound for Sárközy's theorem on shifted primes (`arXiv:2609.14471v4`,
`conditional_paper_v4.tex`, lines 1203–1240), establishing power-saving upper bounds for
`coeffSErrOne` and `coeffSErrOneTwo` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_14471.abs_coeffSErrOne_le`:
  Power-saving bound $|E_1^{(1)}(q_1, q_2, q_3)| \le C T^{-\theta} q_3^\varepsilon
  (1 + \log R)^K (1 + \log Q)^K$.
- `Papers.arxiv_2609_14471.abs_coeffSErrOneTwo_le`:
  Power-saving bound $|E_1^{(2)}(q_1, q_2, q_3)| \le C T^{-\theta} q_3^\varepsilon
  (1 + \log R)^K (1 + \log Q)^K$.

## Source correspondence

- `conditional_paper_v4.tex`, Section 6 (lines 1203–1240):
  Lemma 6.10.

## Formalization Notes

None in the declarations of this module.
-/

public section

namespace Papers.arxiv_2609_14471

open scoped BigOperators

/-! ### Prime-factor, divisor-power, and summation preliminaries -/

private noncomputable def gammaErrBase (θ : ℝ) : ℝ :=
  ((2 : ℝ) ^ θ / (1 - (2 : ℝ) ^ (θ - 1))) ^ 3

private noncomputable def gammaErrExp (θ : ℝ) : ℝ :=
  max 0 (Real.log (gammaErrBase θ) / Real.log 2)

private lemma one_lt_gammaErrBase {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    1 < gammaErrBase θ := by
  have h2th : 1 < (2 : ℝ) ^ θ := Real.one_lt_rpow one_lt_two hθ0
  have h2m_pos : 0 < (2 : ℝ) ^ (θ - 1) := Real.rpow_pos_of_pos two_pos _
  have h2m_lt1 : (2 : ℝ) ^ (θ - 1) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : θ - 1 < 0)
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (θ - 1) := by linarith
  exact one_lt_pow₀ ((one_lt_div hden_pos).mpr (by linarith)) (by decide)

private lemma gammaErrExp_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) : 0 < gammaErrExp θ :=
  lt_of_lt_of_le (div_pos (Real.log_pos (one_lt_gammaErrBase hθ0 hθ1))
    (Real.log_pos one_lt_two)) (le_max_right 0 _)

private lemma gammaErrBase_le_two_rpow {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    gammaErrBase θ ≤ (2 : ℝ) ^ (gammaErrExp θ) := by
  have hpos : 0 < gammaErrBase θ := zero_lt_one.trans (one_lt_gammaErrBase hθ0 hθ1)
  have heq : (2 : ℝ) ^ (Real.log (gammaErrBase θ) / Real.log 2) = gammaErrBase θ := by
    rw [Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
      Real.exp_log hpos]
  exact heq.symm.le.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_right 0 _))

private lemma abs_moebius_eq_sq (n : ℕ) :
    |(ArithmeticFunction.moebius n : ℝ)| = (ArithmeticFunction.moebius n : ℝ) ^ 2 := by
  rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> simp [h]

private lemma abs_sum_three_le {α β γ : Type*} (A : Finset α) (B : Finset β) (C : Finset γ)
    (f : α → β → γ → ℝ) :
    |∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, f a b c| ≤ ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, |f a b c| :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun _ _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)

private lemma card_primeFactors_natLcm3_le {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (natLcm3 a b c).primeFactors.card ≤
      a.primeFactors.card + b.primeFactors.card + c.primeFactors.card := by
  have hdvd : natLcm3 a b c ∣ a * (b * c) :=
    (Nat.lcm_dvd_mul a _).trans (mul_dvd_mul_left a (Nat.lcm_dvd_mul b c))
  have hsub : (natLcm3 a b c).primeFactors ⊆ a.primeFactors ∪ b.primeFactors ∪ c.primeFactors :=
    (Nat.primeFactors_mono hdvd (mul_ne_zero ha (mul_ne_zero hb hc))).trans_eq <| by
      rw [Nat.primeFactors_mul ha (mul_ne_zero hb hc), Nat.primeFactors_mul hb hc,
        Finset.union_assoc]
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))

private lemma card_primeFactors_two_mul_le {n : ℕ} (hn : n ≠ 0) :
    (2 * n).primeFactors.card ≤ n.primeFactors.card + 1 := by
  rw [Nat.primeFactors_mul (by decide) hn, Nat.Prime.primeFactors Nat.prime_two,
    Finset.singleton_union]
  exact Finset.card_insert_le 2 n.primeFactors

private lemma pow_card_primeFactors_le_card_divisors_rpow {L B : ℝ}
    (hL : 0 < L) (hB : 0 ≤ B) (hLB : L ≤ (2 : ℝ) ^ B) {x : ℕ} (hx : x ≠ 0) :
    L ^ x.primeFactors.card ≤ (x.divisors.card : ℝ) ^ B := by
  have h2 : ((2 : ℝ) ^ x.primeFactors.card) ≤ (x.divisors.card : ℝ) := by
    exact_mod_cast Nat.two_pow_card_primeFactors_le_card_divisors hx
  calc L ^ x.primeFactors.card
      ≤ ((2 : ℝ) ^ B) ^ x.primeFactors.card := pow_le_pow_left₀ hL.le hLB _
    _ = ((2 : ℝ) ^ x.primeFactors.card) ^ B := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ B), ← Real.rpow_mul (by norm_num),
          mul_comm B, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    _ ≤ (x.divisors.card : ℝ) ^ B := Real.rpow_le_rpow (by positivity) h2 hB

private lemma card_divisors_rpow_le_mul_rpow {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B) (n : ℕ) :
    (n.divisors.card : ℝ) ^ B ≤ (Nat.divisorRpowBoundConst (ε / B)) ^ B * (n : ℝ) ^ ε := by
  have hδ : 0 < ε / B := div_pos hε hB
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _)
    (Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hδ n) hB.le
  rw [Real.mul_rpow (Nat.divisorRpowBoundConst_pos hδ).le
    (Real.rpow_nonneg (Nat.cast_nonneg n) _), ← Real.rpow_mul (Nat.cast_nonneg n),
    div_mul_cancel₀ _ hB.ne'] at hpow
  exact hpow

/-! ### Factorization of squarefree sums over `[u, v] ≤ X` -/

private lemma coprime_div_gcd_of_squarefree {u v : ℕ} (hv : Squarefree v) :
    (v / Nat.gcd u v).Coprime u := by
  set v₁ := Nat.gcd u v
  set v₂ := v / v₁
  have hv_eq : v₁ * v₂ = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)
  by_contra hncop
  set p := (Nat.gcd v₂ u).minFac
  have hp : p.Prime := Nat.minFac_prime hncop
  have hp_v₂ : p ∣ v₂ := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
  have hp_u : p ∣ u := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
  have hp_v₁ : p ∣ v₁ := Nat.dvd_gcd hp_u (hp_v₂.trans ⟨v₁, by rw [← hv_eq, mul_comm]⟩)
  exact hp.ne_one (Nat.isUnit_iff.mp (hv p (hv_eq ▸ mul_dvd_mul hp_v₁ hp_v₂)))

private lemma lcm_v_pointwise_bound {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hsq : Squarefree v)
    {B X : ℝ} (hB : 0 ≤ B) (hvX : (v : ℝ) ≤ X) :
    let v₂ := v / Nat.gcd u v
    (ArithmeticFunction.moebius v : ℝ) ^ 2 * (v.divisors.card : ℝ) ^ B /
        ((Nat.lcm u v).totient : ℝ) ≤
      ((u.divisors.card : ℝ) ^ B / (u.totient : ℝ) * (Real.exp 12 * (1 + Real.log X) ^ 2)) *
        ((ArithmeticFunction.moebius v₂ : ℝ) ^ 2 * (v₂.divisors.card : ℝ) ^ B / (v₂ : ℝ)) := by
  intro v₂
  set v₁ := Nat.gcd u v
  have hv₁_pos : 1 ≤ v₁ := Nat.gcd_pos_of_pos_left v hu
  have hv_eq : v₁ * v₂ = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)
  have hv₂_pos : 1 ≤ v₂ := Nat.div_pos (Nat.le_of_dvd hv (Nat.gcd_dvd_right u v)) hv₁_pos
  have hv₂_pos_r : (0 : ℝ) < v₂ := Nat.cast_pos.mpr hv₂_pos
  have hv₂_le_X : (v₂ : ℝ) ≤ X :=
    (Nat.cast_le.mpr (Nat.div_le_self v v₁)).trans hvX
  have hsq₂ : Squarefree v₂ := hsq.squarefree_of_dvd ⟨v₁, by rw [← hv_eq, mul_comm]⟩
  have hmu_v : (ArithmeticFunction.moebius v : ℝ) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
  have hmu_v₂ : (ArithmeticFunction.moebius v₂ : ℝ) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq₂
  have hv₁_div_le : v₁.divisors.card ≤ u.divisors.card :=
    Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) (Nat.gcd_dvd_left u v))
  have hdiv_rpow : (v.divisors.card : ℝ) ^ B ≤
      (u.divisors.card : ℝ) ^ B * (v₂.divisors.card : ℝ) ^ B := by
    have hmul := (hv_eq ▸ Nat.card_divisors_mul_le v₁ v₂).trans
      (Nat.mul_le_mul_right _ hv₁_div_le)
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hmul) hB).trans_eq
      (Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hlcm_eq : Nat.lcm u v = u * v₂ := Nat.mul_left_cancel hv₁_pos <| by
    calc v₁ * Nat.lcm u v = u * v := Nat.gcd_mul_lcm u v
      _ = v₁ * (u * v₂) := by rw [← hv_eq]; ring
  have htot_eq : (Nat.lcm u v).totient = u.totient * v₂.totient := by
    rw [hlcm_eq, Nat.totient_mul (coprime_div_gcd_of_squarefree hsq).symm]
  have hu_tot_pos : (0 : ℝ) < u.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hu)
  have hv₂_tot_pos : (0 : ℝ) < v₂.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hv₂_pos)
  have hlog_le : 1 + Real.log (v₂ : ℝ) ≤ 1 + Real.log X := by
    linarith [Real.log_le_log hv₂_pos_r hv₂_le_X]
  have hv₂_inv_le : (v₂.totient : ℝ)⁻¹ ≤ Real.exp 12 * (1 + Real.log X) ^ 2 * (v₂ : ℝ)⁻¹ := by
    have hlog_nn : 0 ≤ 1 + Real.log (v₂ : ℝ) := add_nonneg zero_le_one (Real.log_natCast_nonneg v₂)
    have hdt := (div_totient_le_exp_log hv₂_pos).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_le 2) (Real.exp_pos 12).le)
    calc (v₂.totient : ℝ)⁻¹ = ((v₂ : ℝ) / (v₂.totient : ℝ)) * (v₂ : ℝ)⁻¹ := by
          field_simp [hv₂_pos_r.ne', hv₂_tot_pos.ne']
      _ ≤ Real.exp 12 * (1 + Real.log X) ^ 2 * (v₂ : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hdt (inv_nonneg.mpr hv₂_pos_r.le)
  rw [hmu_v, hmu_v₂, one_mul, one_mul, htot_eq, Nat.cast_mul, div_eq_mul_inv, mul_inv]
  have hmul := mul_le_mul hdiv_rpow
    (mul_le_mul_of_nonneg_left hv₂_inv_le (inv_nonneg.mpr hu_tot_pos.le))
    (mul_nonneg (inv_nonneg.mpr hu_tot_pos.le) (inv_nonneg.mpr hv₂_tot_pos.le))
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  refine hmul.trans_eq ?_
  rw [div_eq_mul_inv, div_eq_mul_inv]; ring

private lemma sum_lcm_v_bound {u : ℕ} (hu : 1 ≤ u) {B X : ℝ} (hB : 0 ≤ B) (hX : 1 ≤ X) :
    ∑ v ∈ Finset.Icc 1 ⌊X⌋₊,
      (if (Nat.lcm u v : ℝ) ≤ X then
        (ArithmeticFunction.moebius v : ℝ) ^ 2 * (v.divisors.card : ℝ) ^ B /
          ((Nat.lcm u v).totient : ℝ) else 0) ≤
    Real.exp 12 * ((u.divisors.card : ℝ) ^ (B + 1) / (u.totient : ℝ)) *
      (1 + Real.log X) ^ (2 + 2 ^ ⌈B⌉₊) := by
  let S : Finset ℕ := (Finset.Icc 1 ⌊X⌋₊).filter (fun v ↦ Squarefree v ∧ (Nat.lcm u v : ℝ) ≤ X)
  let T₂ : Finset ℕ := (Finset.Icc 1 ⌊X⌋₊).filter (·.Coprime u)
  let f : ℕ → ℕ × ℕ := fun v ↦ (Nat.gcd u v, v / Nat.gcd u v)
  let coef : ℝ :=
    (u.divisors.card : ℝ) ^ B / (u.totient : ℝ) * (Real.exp 12 * (1 + Real.log X) ^ 2)
  let g : ℕ × ℕ → ℝ := fun p ↦
    coef * ((ArithmeticFunction.moebius p.2 : ℝ) ^ 2 * (p.2.divisors.card : ℝ) ^ B / (p.2 : ℝ))
  have hsum_eq :
      (∑ v ∈ Finset.Icc 1 ⌊X⌋₊, if (Nat.lcm u v : ℝ) ≤ X then
          (ArithmeticFunction.moebius v : ℝ) ^ 2 * (v.divisors.card : ℝ) ^ B /
            ((Nat.lcm u v).totient : ℝ) else 0) =
      ∑ v ∈ S, (ArithmeticFunction.moebius v : ℝ) ^ 2 * (v.divisors.card : ℝ) ^ B /
        ((Nat.lcm u v).totient : ℝ) := by
    dsimp only [S]; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hlcm : (Nat.lcm u v : ℝ) ≤ X <;> by_cases hsq : Squarefree v
    · simp [hlcm, hsq]
    · simp [hlcm, hsq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    · simp [hlcm]
    · simp [hlcm]
  have hmaps : ∀ v ∈ S, f v ∈ u.divisors ×ˢ T₂ := fun v hv ↦ by
    rcases Finset.mem_filter.mp hv with ⟨hv_icc, hsq, _⟩
    rcases Finset.mem_Icc.mp hv_icc with ⟨hv1, hvX⟩
    have hv₂_pos : 1 ≤ v / Nat.gcd u v :=
      Nat.div_pos (Nat.le_of_dvd hv1 (Nat.gcd_dvd_right u v)) (Nat.gcd_pos_of_pos_left v hu)
    exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left u v, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hv₂_pos, (Nat.div_le_self v _).trans hvX⟩,
        coprime_div_gcd_of_squarefree hsq⟩⟩
  have hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b := fun a _ b _ heq ↦ by
    have h1 : Nat.gcd u a = Nat.gcd u b := (Prod.ext_iff.mp heq).1
    have h2 : a / Nat.gcd u a = b / Nat.gcd u b := (Prod.ext_iff.mp heq).2
    calc a = Nat.gcd u a * (a / Nat.gcd u a) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right u a)).symm
      _ = Nat.gcd u b * (b / Nat.gcd u b) := by rw [h2, h1]
      _ = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right u b)
  have hpt : ∀ v ∈ S,
      (ArithmeticFunction.moebius v : ℝ) ^ 2 * (v.divisors.card : ℝ) ^ B /
        ((Nat.lcm u v).totient : ℝ) ≤ g (f v) := fun v hv ↦ by
    rcases Finset.mem_filter.mp hv with ⟨hv_icc, hsq, _⟩
    rcases Finset.mem_Icc.mp hv_icc with ⟨hv1, hvX⟩
    exact lcm_v_pointwise_bound hu hv1 hsq hB
      ((Nat.cast_le.mpr hvX).trans (Nat.floor_le (zero_le_one.trans hX)))
  have hlog_nn : 0 ≤ 1 + Real.log X := add_nonneg zero_le_one (Real.log_nonneg hX)
  have hcoef_nn : 0 ≤ coef := by dsimp [coef]; positivity
  have hgnn : ∀ p ∈ u.divisors ×ˢ T₂, 0 ≤ g p := fun p _ ↦
    mul_nonneg hcoef_nn (div_nonneg (mul_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Nat.cast_nonneg _))
  have hu_card_pos : (0 : ℝ) < u.divisors.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩)
  have hu_pow : (u.divisors.card : ℝ) * (u.divisors.card : ℝ) ^ B =
      (u.divisors.card : ℝ) ^ (B + 1) := by
    rw [add_comm B 1, Real.rpow_add hu_card_pos, Real.rpow_one]
  have hinner_le : ∑ v₂ ∈ T₂, (ArithmeticFunction.moebius v₂ : ℝ) ^ 2 *
        (v₂.divisors.card : ℝ) ^ B / (v₂ : ℝ) ≤ (1 + Real.log X) ^ (2 ^ ⌈B⌉₊) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ ↦ by positivity)).trans (sum_mu_sq_tau_rpow_div_le hX)
  have hprod_sum :
      ∑ v₁ ∈ u.divisors, ∑ v₂ ∈ T₂, g (v₁, v₂) =
        (u.divisors.card : ℝ) * (coef * ∑ v₂ ∈ T₂,
          (ArithmeticFunction.moebius v₂ : ℝ) ^ 2 * (v₂.divisors.card : ℝ) ^ B / (v₂ : ℝ)) := by
    have hrow : ∀ v₁ ∈ u.divisors, ∑ v₂ ∈ T₂, g (v₁, v₂) = coef *
        ∑ v₂ ∈ T₂, (ArithmeticFunction.moebius v₂ : ℝ) ^ 2 * (v₂.divisors.card : ℝ) ^ B /
          (v₂ : ℝ) := fun _ _ ↦ by dsimp only [g]; rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]
  calc
    (∑ v ∈ Finset.Icc 1 ⌊X⌋₊, if (Nat.lcm u v : ℝ) ≤ X then
        (ArithmeticFunction.moebius v : ℝ) ^ 2 * (v.divisors.card : ℝ) ^ B /
          ((Nat.lcm u v).totient : ℝ) else 0)
      = ∑ v ∈ S, (ArithmeticFunction.moebius v : ℝ) ^ 2 * (v.divisors.card : ℝ) ^ B /
          ((Nat.lcm u v).totient : ℝ) := hsum_eq
    _ ≤ ∑ v ∈ S, g (f v) := Finset.sum_le_sum hpt
    _ = ∑ p ∈ S.image f, g p := (Finset.sum_image hinj).symm
    _ ≤ ∑ p ∈ u.divisors ×ˢ T₂, g p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          (fun p hp _ ↦ hgnn p hp)
    _ = ∑ v₁ ∈ u.divisors, ∑ v₂ ∈ T₂, g (v₁, v₂) := Finset.sum_product u.divisors T₂ g
    _ = (u.divisors.card : ℝ) * (coef * ∑ v₂ ∈ T₂,
          (ArithmeticFunction.moebius v₂ : ℝ) ^ 2 * (v₂.divisors.card : ℝ) ^ B / (v₂ : ℝ)) :=
        hprod_sum
    _ ≤ (u.divisors.card : ℝ) * (coef * (1 + Real.log X) ^ (2 ^ ⌈B⌉₊)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner_le hcoef_nn)
          (Nat.cast_nonneg _)
    _ = Real.exp 12 * ((u.divisors.card : ℝ) ^ (B + 1) / (u.totient : ℝ)) *
          (1 + Real.log X) ^ (2 + 2 ^ ⌈B⌉₊) := by
        dsimp only [coef]; rw [pow_add, ← hu_pow]; ring

/-! ### Outer $u$-sum bound and core triple-sum estimate -/

private lemma sum_u_divisor_totient_bound {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ,
      ∑ u ∈ Finset.Icc 1 M, ((u.divisors.card : ℝ) ^ (B + 1) / (u.totient : ℝ)) ^ 2 ≤ C := by
  have hB1_pos : 0 < 2 * (B + 1) := by linarith
  have hδ : 0 < (1 / 4 : ℝ) / (2 * (B + 1)) := div_pos (by norm_num) hB1_pos
  let C_d : ℝ := Nat.divisorRpowBoundConst ((1 / 4 : ℝ) / (2 * (B + 1)))
  let C_l : ℝ := (1 + ((4 : ℕ) + 1 : ℝ) / (1 / 4 : ℝ)) ^ 4
  have hCd_pos : 0 < C_d := Nat.divisorRpowBoundConst_pos hδ
  have hCl_pos : 0 < C_l := by dsimp [C_l]; positivity
  refine ⟨3 * C_d ^ (2 * (B + 1)) * Real.exp 24 * C_l, by positivity, fun M ↦ ?_⟩
  have hterm : ∀ u ∈ Finset.Icc 1 M,
      ((u.divisors.card : ℝ) ^ (B + 1) / (u.totient : ℝ)) ^ 2 ≤
        (C_d ^ (2 * (B + 1)) * Real.exp 24 * C_l) * (1 / ((u : ℝ) * Real.sqrt (u : ℝ))) := by
    intro u hu
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
    have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu1
    have hu_tot_pos : (0 : ℝ) < u.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hu1)
    have hdiv_le : (u.divisors.card : ℝ) ^ (2 * (B + 1)) ≤
        C_d ^ (2 * (B + 1)) * (u : ℝ) ^ (1 / 4 : ℝ) :=
      card_divisors_rpow_le_mul_rpow (by norm_num : (0 : ℝ) < 1 / 4) hB1_pos u
    have hdiv_sq : ((u.divisors.card : ℝ) ^ (B + 1)) ^ 2 =
        (u.divisors.card : ℝ) ^ (2 * (B + 1)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm (B + 1)]
      push_cast; rfl
    have hdt_sq : ((u : ℝ) / (u.totient : ℝ)) ^ 2 ≤
        Real.exp 24 * (C_l * (u : ℝ) ^ (1 / 4 : ℝ)) := by
      have hsq := pow_le_pow_left₀ (by positivity) (div_totient_le_exp_log hu1) 2
      have hexp : (Real.exp 12) ^ 2 = Real.exp 24 := by rw [sq, ← Real.exp_add]; norm_num
      rw [mul_pow, hexp, ← pow_mul] at hsq
      exact hsq.trans (mul_le_mul_of_nonneg_left
        (one_add_log_pow_le_rpow 4 (by norm_num : (0 : ℝ) < 1 / 4) (by exact_mod_cast hu1))
        (Real.exp_pos 24).le)
    have hsqrt_eq : (u : ℝ) ^ (1 / 4 : ℝ) * (u : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (u : ℝ) := by
      rw [← Real.rpow_add hu_pos, Real.sqrt_eq_rpow]; congr 1; norm_num
    have hsqrt_div : Real.sqrt (u : ℝ) / (u : ℝ) ^ 2 = 1 / ((u : ℝ) * Real.sqrt (u : ℝ)) := by
      have hsp : 0 < Real.sqrt (u : ℝ) := Real.sqrt_pos.mpr hu_pos
      field_simp [hu_pos.ne', hsp.ne']; nlinarith [Real.mul_self_sqrt hu_pos.le]
    calc ((u.divisors.card : ℝ) ^ (B + 1) / (u.totient : ℝ)) ^ 2
        = ((u.divisors.card : ℝ) ^ (B + 1)) ^ 2 * ((u : ℝ) / (u.totient : ℝ)) ^ 2 /
            (u : ℝ) ^ 2 := by field_simp [hu_pos.ne', hu_tot_pos.ne']
      _ ≤ (C_d ^ (2 * (B + 1)) * (u : ℝ) ^ (1 / 4 : ℝ)) *
            (Real.exp 24 * (C_l * (u : ℝ) ^ (1 / 4 : ℝ))) / (u : ℝ) ^ 2 := by
          rw [hdiv_sq]; gcongr
      _ = (C_d ^ (2 * (B + 1)) * Real.exp 24 * C_l) * (1 / ((u : ℝ) * Real.sqrt (u : ℝ))) := by
          rw [← hsqrt_div, ← hsqrt_eq]; ring
  calc ∑ u ∈ Finset.Icc 1 M, ((u.divisors.card : ℝ) ^ (B + 1) / (u.totient : ℝ)) ^ 2
      ≤ ∑ u ∈ Finset.Icc 1 M,
          (C_d ^ (2 * (B + 1)) * Real.exp 24 * C_l) * (1 / ((u : ℝ) * Real.sqrt (u : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = (C_d ^ (2 * (B + 1)) * Real.exp 24 * C_l) *
          ∑ u ∈ Finset.Icc 1 M, 1 / ((u : ℝ) * Real.sqrt (u : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ (C_d ^ (2 * (B + 1)) * Real.exp 24 * C_l) * 3 :=
        mul_le_mul_of_nonneg_left (Real.sum_Icc_one_inv_mul_sqrt_le M) (by positivity)
    _ = 3 * C_d ^ (2 * (B + 1)) * Real.exp 24 * C_l := by ring

private noncomputable def errMajTerm (R Q θ : ℝ) (q₁ q₂ q₃ u v r : ℕ) : ℝ :=
  if (natLcm3 q₁ u v : ℝ) ≤ R ∧ (natLcm3 q₂ u r : ℝ) ≤ Q then
    (ArithmeticFunction.moebius u : ℝ) ^ 2 *
      (ArithmeticFunction.moebius v : ℝ) ^ 2 * (ArithmeticFunction.moebius r : ℝ) ^ 2 /
      (((natLcm3 q₁ u v).totient : ℝ) * ((natLcm3 q₂ u r).totient : ℝ)) *
      (gammaErrBase θ) ^ (natLcm3 q₃ r v).primeFactors.card
  else 0

private lemma errMajTerm_nonneg {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (R Q : ℝ) (q₁ q₂ q₃ u v r : ℕ) : 0 ≤ errMajTerm R Q θ q₁ q₂ q₃ u v r := by
  have hL : 0 ≤ gammaErrBase θ := (zero_lt_one.trans (one_lt_gammaErrBase hθ0 hθ1)).le
  dsimp only [errMajTerm]
  split_ifs <;> positivity

private lemma sum_errMajTerm_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ (K : ℕ) (C : ℝ), 0 < C ∧
      ∀ {R Q : ℝ}, 1 ≤ R → 1 ≤ Q →
      ∀ {q₁ q₂ q₃ : ℕ}, 1 ≤ q₁ → 1 ≤ q₂ → 1 ≤ q₃ →
        (∑ u ∈ Finset.Icc 1 ⌊R⌋₊, ∑ v ∈ Finset.Icc 1 ⌊R⌋₊, ∑ r ∈ Finset.Icc 1 ⌊Q⌋₊,
          errMajTerm R Q θ q₁ q₂ q₃ u v r) ≤
        C * (q₃.divisors.card : ℝ) ^ (gammaErrExp θ) *
          (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K := by
  let L : ℝ := gammaErrBase θ
  let B : ℝ := gammaErrExp θ
  have hL1 : 1 < L := one_lt_gammaErrBase hθ0 hθ1
  have hL_pos : 0 < L := zero_lt_one.trans hL1
  have hB_pos : 0 < B := gammaErrExp_pos hθ0 hθ1
  have hLB : L ≤ (2 : ℝ) ^ B := gammaErrBase_le_two_rpow hθ0 hθ1
  obtain ⟨C_u, hCu_pos, hCu⟩ := sum_u_divisor_totient_bound hB_pos.le
  refine ⟨2 + 2 ^ ⌈B⌉₊, Real.exp 24 * C_u, by positivity, ?_⟩
  intro R Q hR hQ q₁ q₂ q₃ hq₁ hq₂ hq₃
  have hlogR_nn : 0 ≤ 1 + Real.log R := add_nonneg zero_le_one (Real.log_nonneg hR)
  have hlogQ_nn : 0 ≤ 1 + Real.log Q := add_nonneg zero_le_one (Real.log_nonneg hQ)
  have hq3_bd : L ^ q₃.primeFactors.card ≤ (q₃.divisors.card : ℝ) ^ B :=
    pow_card_primeFactors_le_card_divisors_rpow hL_pos hB_pos.le hLB (by omega)
  let W : ℝ → ℕ → ℕ → ℝ := fun X u x ↦ if (Nat.lcm u x : ℝ) ≤ X then
    (ArithmeticFunction.moebius x : ℝ) ^ 2 * (x.divisors.card : ℝ) ^ B /
      ((Nat.lcm u x).totient : ℝ) else 0
  have hu_le : ∀ u ∈ Finset.Icc 1 ⌊R⌋₊,
      (∑ v ∈ Finset.Icc 1 ⌊R⌋₊, ∑ r ∈ Finset.Icc 1 ⌊Q⌋₊, errMajTerm R Q θ q₁ q₂ q₃ u v r) ≤
        (q₃.divisors.card : ℝ) ^ B * Real.exp 24 *
          (1 + Real.log R) ^ (2 + 2 ^ ⌈B⌉₊) * (1 + Real.log Q) ^ (2 + 2 ^ ⌈B⌉₊) *
          ((u.divisors.card : ℝ) ^ (B + 1) / (u.totient : ℝ)) ^ 2 := by
    intro u hu
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
    have hpt : ∀ v ∈ Finset.Icc 1 ⌊R⌋₊, ∀ r ∈ Finset.Icc 1 ⌊Q⌋₊,
        errMajTerm R Q θ q₁ q₂ q₃ u v r ≤ (q₃.divisors.card : ℝ) ^ B * (W R u v * W Q u r) := by
      intro v hv r hr
      have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      dsimp only [errMajTerm]
      by_cases hcond : (natLcm3 q₁ u v : ℝ) ≤ R ∧ (natLcm3 q₂ u r : ℝ) ≤ Q
      · have hlcm1 : Nat.lcm u v ∣ natLcm3 q₁ u v := Nat.dvd_lcm_right q₁ _
        have hlcm2 : Nat.lcm u r ∣ natLcm3 q₂ u r := Nat.dvd_lcm_right q₂ _
        have hpos1 : 1 ≤ natLcm3 q₁ u v := one_le_natLcm3 hq₁ hu1 hv1
        have hpos2 : 1 ≤ natLcm3 q₂ u r := one_le_natLcm3 hq₂ hu1 hr1
        have hlcm1_le : (Nat.lcm u v : ℝ) ≤ R :=
          (Nat.cast_le.mpr (Nat.le_of_dvd hpos1 hlcm1)).trans hcond.1
        have hlcm2_le : (Nat.lcm u r : ℝ) ≤ Q :=
          (Nat.cast_le.mpr (Nat.le_of_dvd hpos2 hlcm2)).trans hcond.2
        have htot1 : ((natLcm3 q₁ u v).totient : ℝ)⁻¹ ≤ ((Nat.lcm u v).totient : ℝ)⁻¹ :=
          inv_anti₀ (by exact_mod_cast Nat.totient_pos.mpr (Nat.lcm_pos hu1 hv1))
            (by exact_mod_cast (Nat.le_of_dvd (Nat.totient_pos.mpr hpos1)
              (Nat.totient_dvd_of_dvd hlcm1)))
        have htot2 : ((natLcm3 q₂ u r).totient : ℝ)⁻¹ ≤ ((Nat.lcm u r).totient : ℝ)⁻¹ :=
          inv_anti₀ (by exact_mod_cast Nat.totient_pos.mpr (Nat.lcm_pos hu1 hr1))
            (by exact_mod_cast (Nat.le_of_dvd (Nat.totient_pos.mpr hpos2)
              (Nat.totient_dvd_of_dvd hlcm2)))
        have hL_lcm : L ^ (natLcm3 q₃ r v).primeFactors.card ≤
            (q₃.divisors.card : ℝ) ^ B * (r.divisors.card : ℝ) ^ B *
              (v.divisors.card : ℝ) ^ B := by
          have hpow := pow_le_pow_right₀ hL1.le
            (card_primeFactors_natLcm3_le (Nat.ne_of_gt hq₃)
              (Nat.ne_of_gt hr1) (Nat.ne_of_gt hv1))
          rw [pow_add, pow_add] at hpow
          have hr_bd := pow_card_primeFactors_le_card_divisors_rpow hL_pos hB_pos.le hLB
            (by omega : r ≠ 0)
          have hv_bd := pow_card_primeFactors_le_card_divisors_rpow hL_pos hB_pos.le hLB
            (by omega : v ≠ 0)
          exact hpow.trans (mul_le_mul (mul_le_mul hq3_bd hr_bd (by positivity) (by positivity))
            hv_bd (by positivity) (by positivity))
        have hmu_u : (ArithmeticFunction.moebius u : ℝ) ^ 2 ≤ 1 := by
          rcases ArithmeticFunction.moebius_eq_or u with h | h | h <;> simp [h]
        dsimp only [W]
        rw [ite_eq_left hcond, ite_eq_left hlcm1_le, ite_eq_left hlcm2_le]
        calc (ArithmeticFunction.moebius u : ℝ) ^ 2 *
              (ArithmeticFunction.moebius v : ℝ) ^ 2 * (ArithmeticFunction.moebius r : ℝ) ^ 2 /
              (((natLcm3 q₁ u v).totient : ℝ) * ((natLcm3 q₂ u r).totient : ℝ)) *
              L ^ (natLcm3 q₃ r v).primeFactors.card
            = (ArithmeticFunction.moebius u : ℝ) ^ 2 *
                ((ArithmeticFunction.moebius v : ℝ) ^ 2 * ((natLcm3 q₁ u v).totient : ℝ)⁻¹) *
                ((ArithmeticFunction.moebius r : ℝ) ^ 2 * ((natLcm3 q₂ u r).totient : ℝ)⁻¹) *
                L ^ (natLcm3 q₃ r v).primeFactors.card := by
              rw [div_eq_mul_inv, mul_inv]; ring
          _ ≤ 1 * ((ArithmeticFunction.moebius v : ℝ) ^ 2 * ((Nat.lcm u v).totient : ℝ)⁻¹) *
                ((ArithmeticFunction.moebius r : ℝ) ^ 2 * ((Nat.lcm u r).totient : ℝ)⁻¹) *
                ((q₃.divisors.card : ℝ) ^ B * (r.divisors.card : ℝ) ^ B *
                  (v.divisors.card : ℝ) ^ B) := by gcongr
          _ = (q₃.divisors.card : ℝ) ^ B *
                (((ArithmeticFunction.moebius v : ℝ) ^ 2 * (v.divisors.card : ℝ) ^ B /
                    ((Nat.lcm u v).totient : ℝ)) *
                 ((ArithmeticFunction.moebius r : ℝ) ^ 2 * (r.divisors.card : ℝ) ^ B /
                    ((Nat.lcm u r).totient : ℝ))) := by
              rw [div_eq_mul_inv, div_eq_mul_inv]; ring
      · rw [ite_eq_right hcond]
        refine mul_nonneg (by positivity) (mul_nonneg ?_ ?_) <;>
          [dsimp only [W]; dsimp only [W]] <;> split_ifs <;> positivity
    have hsum_vr :
        (∑ v ∈ Finset.Icc 1 ⌊R⌋₊, ∑ r ∈ Finset.Icc 1 ⌊Q⌋₊, errMajTerm R Q θ q₁ q₂ q₃ u v r) ≤
          (q₃.divisors.card : ℝ) ^ B *
            ((∑ v ∈ Finset.Icc 1 ⌊R⌋₊, W R u v) * (∑ r ∈ Finset.Icc 1 ⌊Q⌋₊, W Q u r)) := by
      refine (Finset.sum_le_sum fun v hv ↦ Finset.sum_le_sum fun r hr ↦ hpt v hv r hr).trans_eq ?_
      simp_rw [← Finset.mul_sum]; rw [Finset.sum_mul]
    have hr_nn : 0 ≤ ∑ r ∈ Finset.Icc 1 ⌊Q⌋₊, W Q u r :=
      Finset.sum_nonneg fun _ _ ↦ by dsimp only [W]; split_ifs <;> positivity
    have hbd_v_nn : 0 ≤ Real.exp 12 * ((u.divisors.card : ℝ) ^ (B + 1) / (u.totient : ℝ)) *
        (1 + Real.log R) ^ (2 + 2 ^ ⌈B⌉₊) := mul_nonneg (by positivity) (pow_nonneg hlogR_nn _)
    have hexp24 : Real.exp 12 * Real.exp 12 = Real.exp 24 := by rw [← Real.exp_add]; norm_num
    refine hsum_vr.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul (sum_lcm_v_bound hu1 hB_pos.le hR) (sum_lcm_v_bound hu1 hB_pos.le hQ)
        hr_nn hbd_v_nn) (by positivity)).trans_eq ?_)
    rw [show (q₃.divisors.card : ℝ) ^ B *
        ((Real.exp 12 * ((u.divisors.card : ℝ) ^ (B + 1) / (u.totient : ℝ)) *
            (1 + Real.log R) ^ (2 + 2 ^ ⌈B⌉₊)) *
         (Real.exp 12 * ((u.divisors.card : ℝ) ^ (B + 1) / (u.totient : ℝ)) *
            (1 + Real.log Q) ^ (2 + 2 ^ ⌈B⌉₊))) =
        (q₃.divisors.card : ℝ) ^ B * (Real.exp 12 * Real.exp 12) *
          (1 + Real.log R) ^ (2 + 2 ^ ⌈B⌉₊) * (1 + Real.log Q) ^ (2 + 2 ^ ⌈B⌉₊) *
          ((u.divisors.card : ℝ) ^ (B + 1) / (u.totient : ℝ)) ^ 2 by ring, hexp24]
  have hpref_nn : 0 ≤ (q₃.divisors.card : ℝ) ^ B * Real.exp 24 *
      (1 + Real.log R) ^ (2 + 2 ^ ⌈B⌉₊) * (1 + Real.log Q) ^ (2 + 2 ^ ⌈B⌉₊) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos 24).le)
      (pow_nonneg hlogR_nn _)) (pow_nonneg hlogQ_nn _)
  calc
    (∑ u ∈ Finset.Icc 1 ⌊R⌋₊, ∑ v ∈ Finset.Icc 1 ⌊R⌋₊, ∑ r ∈ Finset.Icc 1 ⌊Q⌋₊,
      errMajTerm R Q θ q₁ q₂ q₃ u v r)
      ≤ ∑ u ∈ Finset.Icc 1 ⌊R⌋₊, ((q₃.divisors.card : ℝ) ^ B * Real.exp 24 *
          (1 + Real.log R) ^ (2 + 2 ^ ⌈B⌉₊) * (1 + Real.log Q) ^ (2 + 2 ^ ⌈B⌉₊) *
          ((u.divisors.card : ℝ) ^ (B + 1) / (u.totient : ℝ)) ^ 2) :=
        Finset.sum_le_sum hu_le
    _ = (q₃.divisors.card : ℝ) ^ B * Real.exp 24 *
          (1 + Real.log R) ^ (2 + 2 ^ ⌈B⌉₊) * (1 + Real.log Q) ^ (2 + 2 ^ ⌈B⌉₊) *
          ∑ u ∈ Finset.Icc 1 ⌊R⌋₊, ((u.divisors.card : ℝ) ^ (B + 1) / (u.totient : ℝ)) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (q₃.divisors.card : ℝ) ^ B * Real.exp 24 *
          (1 + Real.log R) ^ (2 + 2 ^ ⌈B⌉₊) * (1 + Real.log Q) ^ (2 + 2 ^ ⌈B⌉₊) * C_u :=
        mul_le_mul_of_nonneg_left (hCu ⌊R⌋₊) hpref_nn
    _ = Real.exp 24 * C_u * (q₃.divisors.card : ℝ) ^ B *
          (1 + Real.log R) ^ (2 + 2 ^ ⌈B⌉₊) * (1 + Real.log Q) ^ (2 + 2 ^ ⌈B⌉₊) := by ring

/-! ### Main bounds on $E_1^{(1)}$ and $E_1^{(2)}$ -/

private lemma abs_coeffSErr_term_le {q₁ q₂ u v r : ℕ} {G B : ℝ} (hG : |G| ≤ B) :
    |(ArithmeticFunction.moebius u : ℝ) * (ArithmeticFunction.moebius v : ℝ) *
        (ArithmeticFunction.moebius r : ℝ) *
        ((ArithmeticFunction.moebius (natLcm3 q₁ u v) : ℝ) / ((natLcm3 q₁ u v).totient : ℝ)) *
        ((ArithmeticFunction.moebius (natLcm3 q₂ u r) : ℝ) / ((natLcm3 q₂ u r).totient : ℝ)) *
        G| ≤
      (ArithmeticFunction.moebius u : ℝ) ^ 2 * (ArithmeticFunction.moebius v : ℝ) ^ 2 *
        (ArithmeticFunction.moebius r : ℝ) ^ 2 /
        (((natLcm3 q₁ u v).totient : ℝ) * ((natLcm3 q₂ u r).totient : ℝ)) * B := by
  have htot : ∀ m : ℕ, |((m.totient : ℕ) : ℝ)| = (m.totient : ℝ) :=
    fun m ↦ abs_of_nonneg (Nat.cast_nonneg _)
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_div,
    abs_moebius_eq_sq u, abs_moebius_eq_sq v, abs_moebius_eq_sq r, htot, htot]
  have hm1 := abs_moebius_le_one (natLcm3 q₁ u v)
  have hm2 := abs_moebius_le_one (natLcm3 q₂ u r)
  calc (ArithmeticFunction.moebius u : ℝ) ^ 2 * (ArithmeticFunction.moebius v : ℝ) ^ 2 *
        (ArithmeticFunction.moebius r : ℝ) ^ 2 *
        (|(ArithmeticFunction.moebius (natLcm3 q₁ u v) : ℝ)| / ((natLcm3 q₁ u v).totient : ℝ)) *
        (|(ArithmeticFunction.moebius (natLcm3 q₂ u r) : ℝ)| / ((natLcm3 q₂ u r).totient : ℝ)) *
        |G|
      ≤ (ArithmeticFunction.moebius u : ℝ) ^ 2 * (ArithmeticFunction.moebius v : ℝ) ^ 2 *
          (ArithmeticFunction.moebius r : ℝ) ^ 2 *
          (1 / ((natLcm3 q₁ u v).totient : ℝ)) * (1 / ((natLcm3 q₂ u r).totient : ℝ)) * B := by
        gcongr
    _ = (ArithmeticFunction.moebius u : ℝ) ^ 2 * (ArithmeticFunction.moebius v : ℝ) ^ 2 *
          (ArithmeticFunction.moebius r : ℝ) ^ 2 /
          (((natLcm3 q₁ u v).totient : ℝ) * ((natLcm3 q₂ u r).totient : ℝ)) * B := by ring

/-- Power-saving bound on the first $\gamma$-approximation error term $E_1^{(1)}(q_1, q_2, q_3)$
(Lemma 6.10). -/
theorem abs_coeffSErrOne_le {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε) :
    ∃ (K : ℕ) (C : ℝ), 0 < C ∧
      ∀ {R Q T : ℝ}, 1 ≤ R → 1 ≤ Q → 1 ≤ T →
      ∀ {q₁ q₂ q₃ : ℕ}, 1 ≤ q₁ → 1 ≤ q₂ → 1 ≤ q₃ →
        |coeffSErrOne R Q T q₁ q₂ q₃| ≤
          C * T ^ (-θ) * (q₃ : ℝ) ^ ε *
            (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K := by
  obtain ⟨K, C₀, hC₀_pos, hsum⟩ := sum_errMajTerm_le hθ0 hθ1
  have hB_pos : 0 < gammaErrExp θ := gammaErrExp_pos hθ0 hθ1
  let C_q := (Nat.divisorRpowBoundConst (ε / gammaErrExp θ)) ^ (gammaErrExp θ)
  have hCq_pos : 0 < C_q :=
    Real.rpow_pos_of_pos (Nat.divisorRpowBoundConst_pos (div_pos hε hB_pos)) _
  refine ⟨K, 72 * C₀ * C_q, by positivity, fun {R Q T} hR hQ hT {q₁ q₂ q₃} hq₁ hq₂ hq₃ ↦ ?_⟩
  have hT_nn : 0 ≤ T ^ (-θ) := Real.rpow_nonneg (zero_le_one.trans hT) _
  have hpt : ∀ u ∈ Finset.Icc 1 ⌊R⌋₊, ∀ v ∈ Finset.Icc 1 ⌊R⌋₊, ∀ r ∈ Finset.Icc 1 ⌊Q⌋₊,
      |if (natLcm3 q₁ u v : ℝ) ≤ R ∧ (natLcm3 q₂ u r : ℝ) ≤ Q then
          (ArithmeticFunction.moebius u : ℝ) * (ArithmeticFunction.moebius v : ℝ) *
            (ArithmeticFunction.moebius r : ℝ) *
            ((ArithmeticFunction.moebius (natLcm3 q₁ u v) : ℝ) /
              ((natLcm3 q₁ u v).totient : ℝ)) *
            ((ArithmeticFunction.moebius (natLcm3 q₂ u r) : ℝ) /
              ((natLcm3 q₂ u r).totient : ℝ)) *
            (gammaSum T (natLcm3 q₃ r v) - gammaApprox (natLcm3 q₃ r v))
        else 0| ≤ 72 * T ^ (-θ) * errMajTerm R Q θ q₁ q₂ q₃ u v r := by
    intro u _ v hv r hr
    by_cases hcond : (natLcm3 q₁ u v : ℝ) ≤ R ∧ (natLcm3 q₂ u r : ℝ) ≤ Q
    · dsimp only [errMajTerm]; rw [ite_eq_left hcond, ite_eq_left hcond]
      have hgam := gammaSum_sub_gammaApprox_abs_le_explicit hθ0 hθ1
        (one_le_natLcm3 hq₃ (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hv).1) hT
      rw [show ((2 : ℝ) ^ θ / (1 - (2 : ℝ) ^ (θ - 1))) ^
            (3 * (natLcm3 q₃ r v).primeFactors.card) =
          (gammaErrBase θ) ^ (natLcm3 q₃ r v).primeFactors.card by
        dsimp [gammaErrBase]; rw [← pow_mul]] at hgam
      exact (abs_coeffSErr_term_le hgam).trans_eq (by ring)
    · dsimp only [errMajTerm]; rw [ite_eq_right hcond, ite_eq_right hcond, abs_zero, mul_zero]
  have htri : |coeffSErrOne R Q T q₁ q₂ q₃| ≤
      72 * T ^ (-θ) * ∑ u ∈ Finset.Icc 1 ⌊R⌋₊, ∑ v ∈ Finset.Icc 1 ⌊R⌋₊,
        ∑ r ∈ Finset.Icc 1 ⌊Q⌋₊, errMajTerm R Q θ q₁ q₂ q₃ u v r := by
    rw [coeffSErrOne_def]
    refine (abs_sum_three_le _ _ _ _).trans ?_
    refine (Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦
      Finset.sum_le_sum fun r hr ↦ hpt u hu v hv r hr).trans_eq ?_
    simp_rw [← Finset.mul_sum]
  have hq3_le := card_divisors_rpow_le_mul_rpow hε hB_pos q₃
  have hlogR_nn : 0 ≤ 1 + Real.log R := add_nonneg zero_le_one (Real.log_nonneg hR)
  have hlogQ_nn : 0 ≤ 1 + Real.log Q := add_nonneg zero_le_one (Real.log_nonneg hQ)
  calc |coeffSErrOne R Q T q₁ q₂ q₃|
      ≤ 72 * T ^ (-θ) * ∑ u ∈ Finset.Icc 1 ⌊R⌋₊, ∑ v ∈ Finset.Icc 1 ⌊R⌋₊,
          ∑ r ∈ Finset.Icc 1 ⌊Q⌋₊, errMajTerm R Q θ q₁ q₂ q₃ u v r := htri
    _ ≤ 72 * T ^ (-θ) * (C₀ * (q₃.divisors.card : ℝ) ^ (gammaErrExp θ) *
          (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K) :=
        mul_le_mul_of_nonneg_left (hsum hR hQ hq₁ hq₂ hq₃) (by positivity)
    _ ≤ 72 * T ^ (-θ) * (C₀ * (C_q * (q₃ : ℝ) ^ ε) *
          (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K) := by gcongr
    _ = 72 * C₀ * C_q * T ^ (-θ) * (q₃ : ℝ) ^ ε *
          (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K := by ring

/-- Power-saving bound on the second $\gamma$-approximation error term $E_1^{(2)}(q_1, q_2, q_3)$
(Lemma 6.10). -/
theorem abs_coeffSErrOneTwo_le {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε) :
    ∃ (K : ℕ) (C : ℝ), 0 < C ∧
      ∀ {R Q T : ℝ}, 1 ≤ R → 1 ≤ Q → 1 ≤ T →
      ∀ {q₁ q₂ q₃ : ℕ}, 1 ≤ q₁ → 1 ≤ q₂ → 1 ≤ q₃ →
        |coeffSErrOneTwo R Q T q₁ q₂ q₃| ≤
          C * T ^ (-θ) * (q₃ : ℝ) ^ ε *
            (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K := by
  obtain ⟨K, C₀, hC₀_pos, hsum⟩ := sum_errMajTerm_le hθ0 hθ1
  have hL1 : 1 < gammaErrBase θ := one_lt_gammaErrBase hθ0 hθ1
  have hB_pos : 0 < gammaErrExp θ := gammaErrExp_pos hθ0 hθ1
  let C_q := (Nat.divisorRpowBoundConst (ε / gammaErrExp θ)) ^ (gammaErrExp θ)
  have hCq_pos : 0 < C_q :=
    Real.rpow_pos_of_pos (Nat.divisorRpowBoundConst_pos (div_pos hε hB_pos)) _
  let L : ℝ := gammaErrBase θ
  refine ⟨K, 144 * (1 + L) * C₀ * C_q, by positivity,
    fun {R Q T} hR hQ hT {q₁ q₂ q₃} hq₁ hq₂ hq₃ ↦ ?_⟩
  have hT_nn : 0 ≤ T ^ (-θ) := Real.rpow_nonneg (zero_le_one.trans hT) _
  have hsubR : (Finset.Icc 1 ⌊R / 2⌋₊).filter Odd ⊆ Finset.Icc 1 ⌊R⌋₊ :=
    (Finset.filter_subset _ _).trans (Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith)))
  have hsubQ : (Finset.Icc 1 ⌊Q / 2⌋₊).filter Odd ⊆ Finset.Icc 1 ⌊Q⌋₊ :=
    (Finset.filter_subset _ _).trans (Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith)))
  have hpt : ∀ u ∈ (Finset.Icc 1 ⌊R / 2⌋₊).filter Odd,
      ∀ v ∈ (Finset.Icc 1 ⌊R / 2⌋₊).filter Odd,
      ∀ r ∈ (Finset.Icc 1 ⌊Q / 2⌋₊).filter Odd,
        |if (natLcm3 q₁ u v : ℝ) ≤ R / 2 ∧ (natLcm3 q₂ u r : ℝ) ≤ Q / 2 then
            (ArithmeticFunction.moebius u : ℝ) * (ArithmeticFunction.moebius v : ℝ) *
              (ArithmeticFunction.moebius r : ℝ) *
              ((ArithmeticFunction.moebius (natLcm3 q₁ u v) : ℝ) /
                ((natLcm3 q₁ u v).totient : ℝ)) *
              ((ArithmeticFunction.moebius (natLcm3 q₂ u r) : ℝ) /
                ((natLcm3 q₂ u r).totient : ℝ)) *
              ((gammaSum T (natLcm3 q₃ r v) - gammaSum T (2 * natLcm3 q₃ r v)) -
                (gammaApprox (natLcm3 q₃ r v) - gammaApprox (2 * natLcm3 q₃ r v)))
          else 0| ≤ 72 * (1 + L) * T ^ (-θ) * errMajTerm R Q θ q₁ q₂ q₃ u v r := by
    intro u _ v hv r hr
    by_cases hcond : (natLcm3 q₁ u v : ℝ) ≤ R / 2 ∧ (natLcm3 q₂ u r : ℝ) ≤ Q / 2
    · have hcond' : (natLcm3 q₁ u v : ℝ) ≤ R ∧ (natLcm3 q₂ u r : ℝ) ≤ Q :=
        ⟨hcond.1.trans (by linarith), hcond.2.trans (by linarith)⟩
      rw [ite_eq_left hcond]; dsimp only [errMajTerm]; rw [ite_eq_left hcond']
      have hκ1 : 1 ≤ natLcm3 q₃ r v := one_le_natLcm3 hq₃
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).1
      have hgam1 := gammaSum_sub_gammaApprox_abs_le_explicit hθ0 hθ1 hκ1 hT
      have hgam2 := gammaSum_sub_gammaApprox_abs_le_explicit hθ0 hθ1
        (by omega : 1 ≤ 2 * natLcm3 q₃ r v) hT
      have hpow1 : ((2 : ℝ) ^ θ / (1 - (2 : ℝ) ^ (θ - 1))) ^
            (3 * (natLcm3 q₃ r v).primeFactors.card) =
          L ^ (natLcm3 q₃ r v).primeFactors.card := by dsimp [L, gammaErrBase]; rw [← pow_mul]
      have hpow2 : ((2 : ℝ) ^ θ / (1 - (2 : ℝ) ^ (θ - 1))) ^
            (3 * (2 * natLcm3 q₃ r v).primeFactors.card) =
          L ^ (2 * natLcm3 q₃ r v).primeFactors.card := by dsimp [L, gammaErrBase]; rw [← pow_mul]
      rw [hpow1] at hgam1; rw [hpow2] at hgam2
      have h2pf : L ^ (2 * natLcm3 q₃ r v).primeFactors.card ≤
          L * L ^ (natLcm3 q₃ r v).primeFactors.card :=
        (pow_le_pow_right₀ hL1.le (card_primeFactors_two_mul_le (by omega))).trans_eq
          (pow_succ' L _)
      have hgam_diff :
          |(gammaSum T (natLcm3 q₃ r v) - gammaSum T (2 * natLcm3 q₃ r v)) -
            (gammaApprox (natLcm3 q₃ r v) - gammaApprox (2 * natLcm3 q₃ r v))| ≤
          72 * (1 + L) * T ^ (-θ) * L ^ (natLcm3 q₃ r v).primeFactors.card := by
        rw [show (gammaSum T (natLcm3 q₃ r v) - gammaSum T (2 * natLcm3 q₃ r v)) -
            (gammaApprox (natLcm3 q₃ r v) - gammaApprox (2 * natLcm3 q₃ r v)) =
            (gammaSum T (natLcm3 q₃ r v) - gammaApprox (natLcm3 q₃ r v)) -
            (gammaSum T (2 * natLcm3 q₃ r v) - gammaApprox (2 * natLcm3 q₃ r v)) by ring]
        refine (abs_sub_le _ 0 _).trans ?_
        rw [sub_zero, zero_sub, abs_neg]
        calc |gammaSum T (natLcm3 q₃ r v) - gammaApprox (natLcm3 q₃ r v)| +
              |gammaSum T (2 * natLcm3 q₃ r v) - gammaApprox (2 * natLcm3 q₃ r v)|
            ≤ 72 * T ^ (-θ) * L ^ (natLcm3 q₃ r v).primeFactors.card +
                72 * T ^ (-θ) * L ^ (2 * natLcm3 q₃ r v).primeFactors.card :=
              add_le_add hgam1 hgam2
          _ ≤ 72 * T ^ (-θ) * L ^ (natLcm3 q₃ r v).primeFactors.card +
                72 * T ^ (-θ) * (L * L ^ (natLcm3 q₃ r v).primeFactors.card) := by gcongr
          _ = 72 * (1 + L) * T ^ (-θ) * L ^ (natLcm3 q₃ r v).primeFactors.card := by ring
      exact (abs_coeffSErr_term_le hgam_diff).trans_eq (by ring)
    · rw [ite_eq_right hcond, abs_zero]
      exact mul_nonneg (by positivity) (errMajTerm_nonneg hθ0 hθ1 R Q q₁ q₂ q₃ u v r)
  have hsub_sum : |coeffSErrOneTwo R Q T q₁ q₂ q₃| ≤
      2 * (72 * (1 + L) * T ^ (-θ) * ∑ u ∈ Finset.Icc 1 ⌊R⌋₊, ∑ v ∈ Finset.Icc 1 ⌊R⌋₊,
        ∑ r ∈ Finset.Icc 1 ⌊Q⌋₊, errMajTerm R Q θ q₁ q₂ q₃ u v r) := by
    rw [coeffSErrOneTwo_def, abs_mul, abs_of_pos two_pos]
    refine mul_le_mul_of_nonneg_left ((abs_sum_three_le _ _ _ _).trans ?_) zero_le_two
    refine (Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦
      Finset.sum_le_sum fun r hr ↦ hpt u hu v hv r hr).trans ?_
    simp_rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg hsubQ
        (fun r _ _ ↦ errMajTerm_nonneg hθ0 hθ1 R Q q₁ q₂ q₃ u v r)).trans ?_
    refine (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum_of_subset_of_nonneg hsubR
      (fun v _ _ ↦ Finset.sum_nonneg
        fun r _ ↦ errMajTerm_nonneg hθ0 hθ1 R Q q₁ q₂ q₃ u v r)).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubR
      (fun u _ _ ↦ Finset.sum_nonneg fun v _ ↦
        Finset.sum_nonneg fun r _ ↦ errMajTerm_nonneg hθ0 hθ1 R Q q₁ q₂ q₃ u v r)
  have hq3_le := card_divisors_rpow_le_mul_rpow hε hB_pos q₃
  have hlogR_nn : 0 ≤ 1 + Real.log R := add_nonneg zero_le_one (Real.log_nonneg hR)
  have hlogQ_nn : 0 ≤ 1 + Real.log Q := add_nonneg zero_le_one (Real.log_nonneg hQ)
  calc |coeffSErrOneTwo R Q T q₁ q₂ q₃|
      ≤ 2 * (72 * (1 + L) * T ^ (-θ) * ∑ u ∈ Finset.Icc 1 ⌊R⌋₊, ∑ v ∈ Finset.Icc 1 ⌊R⌋₊,
          ∑ r ∈ Finset.Icc 1 ⌊Q⌋₊, errMajTerm R Q θ q₁ q₂ q₃ u v r) := hsub_sum
    _ ≤ 2 * (72 * (1 + L) * T ^ (-θ) * (C₀ * (q₃.divisors.card : ℝ) ^ (gammaErrExp θ) *
          (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsum hR hQ hq₁ hq₂ hq₃)
          (by positivity)) zero_le_two
    _ ≤ 2 * (72 * (1 + L) * T ^ (-θ) * (C₀ * (C_q * (q₃ : ℝ) ^ ε) *
          (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K)) := by gcongr
    _ = 144 * (1 + L) * C₀ * C_q * T ^ (-θ) * (q₃ : ℝ) ^ ε *
          (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K := by ring

end Papers.arxiv_2609_14471

end
