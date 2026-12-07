module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyu Hu, "Lonely Runners over Function
   Fields: Quantized Phase--Riesz product", arXiv:2608.18818, https://arxiv.org/abs/2608.18818.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2608_18818.Covering

import Mathlib.FieldTheory.Finite.GaloisField
import Papers.arxiv_2608_18818.Compression
import Papers.arxiv_2608_18818.PhaseRiesz

/-!
# Fixed-Dimension Covering Bound Over Function Fields

Over a finite field $F$ of cardinality $q$, this module combines $T$-compatible degree compression,
the small-degree linear-rank lower bound, and the quantized $q$-ary phase--Riesz excess inequality
to establish the unconditional fixed-$k$ lower bound on the minimum covering size $C_k(q)$ under
standard Lean axioms:

For every fixed integer $k \ge 2$, there exist constants $c_k > 0$ and $q_0(k) \in \mathbb{N}$ such
that every finite field $F$ of size $q = |F| \ge q_0(k)$ (equivalently, every prime power
$q \ge q_0(k)$) satisfies
$$C_k(q) \ge q^k + c_k \, q^{2/3}.$$

## Main declarations

- `Papers.arxiv_2608_18818.exists_const_coveringMinCard_ge_pow_add_rpow`: field-polymorphic
  fixed-$k$ lower bound $C_k(F) \ge |F|^k + c_k |F|^{2/3}$ for $|F| \ge q_0(k)$ and $k \ge 2$.
- `Papers.arxiv_2608_18818.exists_const_minCoveringSize_ge_pow_add_rpow`: prime-power fixed-$k$
  lower bound $C_k(q) \ge q^k + c_k q^{2/3}$ for prime powers $q \ge q_0(k)$ and $k \ge 2$.
- `Papers.arxiv_2608_18818.nonvacuity_fixed_k_two`: concrete prime-power non-vacuity witness at
  $k = 2$.

## Source correspondence

In `Lonely_Runners_Function_Fields_Xiyu_Hu_v6.tex`
(`arXiv:2608.18818v2`):

- Section 1.3, Theorem 1.4 and its proof
  in Section 5.3 (lines 1283–1304): `exists_const_coveringMinCard_ge_pow_add_rpow`,
  `exists_const_minCoveringSize_ge_pow_add_rpow`, `nonvacuity_fixed_k_two`.

## Formalization Notes

None.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2608_18818

/-! ### Fixed-$k$ covering size lower bound $C_k(q) \ge q^k + c_k q^{2/3}$ -/

section FixedDimBound

private noncomputable def fixedDimConst (k : ℕ) : ℝ :=
  min 1 (rankExcessConst * (1 / (4 * ((k : ℝ) - 1))) ^ ((2 : ℝ) / 3) *
    (1 / (2 * (k : ℝ) + 2)) ^ ((2 : ℝ) / 3))

private lemma fixedDimConst_pos {k : ℕ} (hk : 2 ≤ k) : 0 < fixedDimConst k := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := mod_cast hk
  have h1 : (0 : ℝ) < 1 / (4 * ((k : ℝ) - 1)) := by
    refine div_pos one_pos ?_
    linarith
  have h2 : (0 : ℝ) < 1 / (2 * (k : ℝ) + 2) := by positivity
  have hr1 : 0 < (1 / (4 * ((k : ℝ) - 1))) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos h1 _
  have hr2 : 0 < (1 / (2 * (k : ℝ) + 2)) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos h2 _
  have hprod : 0 < rankExcessConst * (1 / (4 * ((k : ℝ) - 1))) ^ ((2 : ℝ) / 3) *
      (1 / (2 * (k : ℝ) + 2)) ^ ((2 : ℝ) / 3) :=
    mul_pos (mul_pos rankExcessConst_pos hr1) hr2
  exact lt_min one_pos hprod

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hsq : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    have hmul : (1 / 2 : ℝ) * (1 / 2) ≤ Real.exp (-1 / 2) * Real.exp (-1 / 2) :=
      mul_le_mul hhalf hhalf (by norm_num) (Real.exp_pos _).le
    rw [← Real.exp_add] at hmul
    norm_num at hmul ⊢
    exact hmul
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hprod : (1 / 4 : ℝ) * Real.exp 1 ≤ Real.exp (-1) * Real.exp 1 :=
    mul_le_mul_of_nonneg_right hsq hexp_pos.le
  have hcancel : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linarith

private lemma pow_add_self_le_projectiveThreshold {k q : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q) :
    q ^ k + q ≤ projectiveThreshold k q := by
  have hk1 : k = (k - 1) + 1 := by omega
  have hk2 : k - 1 = (k - 2) + 1 := by omega
  have hstep1 : projectiveThreshold k q = projectiveThreshold (k - 1) q + q ^ k := by
    conv_lhs => rw [hk1]
    rw [projectiveThreshold_succ, ← hk1]
  have hstep2 : q ^ (k - 1) ≤ projectiveThreshold (k - 1) q := by
    conv_rhs => rw [hk2]
    rw [projectiveThreshold_succ, ← hk2]
    omega
  have hpow : q ≤ q ^ (k - 1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right hq (by omega : 1 ≤ k - 1)
  omega

private lemma lt_two_mul_pow_of_lt_projectiveThreshold {k q N : ℕ} (hq : 2 ≤ q)
    (hN : N < projectiveThreshold k q) :
    N < 2 * q ^ k := by
  have hq1 : 1 ≤ q := by omega
  have hmul_lt : (q - 1) * N < (q - 1) * projectiveThreshold k q :=
    Nat.mul_lt_mul_of_pos_left hN (by omega)
  have hEq : (q - 1) * projectiveThreshold k q = q ^ (k + 1) - 1 :=
    mul_projectiveThreshold_eq k hq1
  have hle1 : q ^ (k + 1) - 1 ≤ q * q ^ k := by
    rw [pow_succ']
    exact Nat.sub_le _ 1
  have hq_le : q ≤ 2 * (q - 1) := by omega
  have hle2 : q * q ^ k ≤ (q - 1) * (2 * q ^ k) := by
    calc q * q ^ k ≤ (2 * (q - 1)) * q ^ k := Nat.mul_le_mul_right _ hq_le
      _ = (q - 1) * (2 * q ^ k) := by ring
  exact Nat.lt_of_mul_lt_mul_left (hmul_lt.trans_le ((hEq.le.trans hle1).trans hle2))

/-- For every fixed integer $k \ge 2$, there exist $c_k > 0$ and $q_0(k) \in \mathbb{N}$ such that
every finite field $F$ with $|F| \ge q_0(k)$ satisfies
$C_k(F) \ge |F|^k + c_k |F|^{2/3}$. -/
theorem exists_const_coveringMinCard_ge_pow_add_rpow {k : ℕ} (hk : 2 ≤ k) :
    ∃ c_k > (0 : ℝ), ∃ q₀ : ℕ, ∀ {F : Type*} [Field F] [Fintype F],
      q₀ ≤ Fintype.card F →
        (Fintype.card F : ℝ) ^ k + c_k * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3) ≤
          (coveringMinCard F k : ℝ) := by
  obtain ⟨q₁, hq₁⟩ := exists_card_threshold_rank_ge_of_covering hk
  refine ⟨fixedDimConst k, fixedDimConst_pos hk, max q₁ 2, fun {F} _ _ hq₀ ↦ ?_⟩
  set q : ℕ := Fintype.card F
  have hq₁_le : q₁ ≤ q := (le_max_left q₁ 2).trans hq₀
  have hq2 : 2 ≤ q := (le_max_right q₁ 2).trans hq₀
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := mod_cast hq2
  obtain ⟨cF, hmon, hcov, hcard_eq⟩ :=
    exists_monic_finset_loneliness_lt_and_card_eq_coveringMinCard F k
  have hf0 : ∀ f ∈ cF, f ≠ 0 := fun f hf ↦ (hmon f hf).ne_zero
  set N : ℕ := cF.card
  rw [← hcard_eq]
  by_cases hN_lt : N < projectiveThreshold k q
  · have hrank : (1 / (4 * ((k : ℝ) - 1))) * (q : ℝ) ≤ (familyRank F cF : ℝ) := by
      have hr := hq₁ hq₁_le hf0 hN_lt hcov
      linarith [show (1 / (4 * ((k : ℝ) - 1))) * (q : ℝ) = (q : ℝ) / (4 * ((k : ℝ) - 1)) by ring]
    obtain ⟨hN_gt_nat, _⟩ := coveringMinCard_bounds F (by omega : 1 ≤ k)
    have hqk_lt_N : q ^ k < N := by
      change Fintype.card F ^ k < cF.card
      omega
    set S : ℝ := (N : ℝ) - (q : ℝ) ^ k
    have hS_ge1 : (1 : ℝ) ≤ S := by
      have hcast : ((q ^ k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := mod_cast hqk_lt_N
      push_cast at hcast
      dsimp only [S]
      linarith
    have hS_pos : 0 < S := zero_lt_one.trans_le hS_ge1
    have hN_le_2qk : (N : ℝ) ≤ 2 * (q : ℝ) ^ k := by
      have hlt_nat := lt_two_mul_pow_of_lt_projectiveThreshold hq2 hN_lt
      exact_mod_cast hlt_nat.le
    set L : ℝ := Real.log (Real.exp 1 * (N : ℝ) * (q : ℝ) ^ k / S)
    have hL_eq : L = logRatioL q k N := (logRatioL_def q k N).symm
    have hL_pos : 0 < L := by
      rw [hL_eq]
      exact logRatioL_pos hq2 (by omega : 1 ≤ k) hqk_lt_N
    have hL_le : L ≤ (2 * (k : ℝ) + 2) * Real.log (2 * (q : ℝ)) := by
      have harg_pos : 0 < Real.exp 1 * (N : ℝ) * (q : ℝ) ^ k / S := by
        have hN_pos : (0 : ℝ) < (N : ℝ) := mod_cast (Nat.zero_lt_of_lt hqk_lt_N)
        positivity
      have hdiv_le : Real.exp 1 * (N : ℝ) * (q : ℝ) ^ k / S ≤
          Real.exp 1 * (N : ℝ) * (q : ℝ) ^ k :=
        div_le_self (by positivity) hS_ge1
      have hprod_N : Real.exp 1 * (N : ℝ) * (q : ℝ) ^ k ≤
          Real.exp 1 * (2 * (q : ℝ) ^ (2 * k)) := by
        have h1 : Real.exp 1 * (N : ℝ) * (q : ℝ) ^ k ≤
            Real.exp 1 * (2 * (q : ℝ) ^ k) * (q : ℝ) ^ k := by
          gcongr
        have h2 : Real.exp 1 * (2 * (q : ℝ) ^ k) * (q : ℝ) ^ k =
            Real.exp 1 * (2 * (q : ℝ) ^ (2 * k)) := by
          have hpow : (q : ℝ) ^ k * (q : ℝ) ^ k = (q : ℝ) ^ (2 * k) := by
            rw [← pow_add, two_mul]
          calc Real.exp 1 * (2 * (q : ℝ) ^ k) * (q : ℝ) ^ k
              = Real.exp 1 * (2 * ((q : ℝ) ^ k * (q : ℝ) ^ k)) := by ring
            _ = Real.exp 1 * (2 * (q : ℝ) ^ (2 * k)) := by rw [hpow]
        linarith
      have hexp_2q : Real.exp 1 ≤ 2 * (q : ℝ) := by linarith [exp_one_le_four]
      have hpow_2q : 2 * (q : ℝ) ^ (2 * k) ≤ (2 * (q : ℝ)) ^ (2 * k + 1) := by
        have hbase : (q : ℝ) ^ (2 * k) ≤ (2 * (q : ℝ)) ^ (2 * k) :=
          pow_le_pow_left₀ (by positivity) (by linarith) (2 * k)
        calc 2 * (q : ℝ) ^ (2 * k)
            ≤ (2 * (q : ℝ)) * (2 * (q : ℝ)) ^ (2 * k) :=
              mul_le_mul (by linarith) hbase (by positivity) (by positivity)
          _ = (2 * (q : ℝ)) ^ (2 * k + 1) := (pow_succ' (2 * (q : ℝ)) (2 * k)).symm
      have hall : Real.exp 1 * (N : ℝ) * (q : ℝ) ^ k / S ≤ (2 * (q : ℝ)) ^ (2 * k + 2) := by
        have h3 : Real.exp 1 * (2 * (q : ℝ) ^ (2 * k)) ≤ (2 * (q : ℝ)) ^ (2 * k + 2) := by
          calc Real.exp 1 * (2 * (q : ℝ) ^ (2 * k))
              ≤ (2 * (q : ℝ)) * (2 * (q : ℝ)) ^ (2 * k + 1) :=
                mul_le_mul hexp_2q hpow_2q (by positivity) (by positivity)
            _ = (2 * (q : ℝ)) ^ (2 * k + 2) := (pow_succ' (2 * (q : ℝ)) (2 * k + 1)).symm
        exact (hdiv_le.trans hprod_N).trans h3
      have hlog := Real.log_le_log harg_pos hall
      rw [Real.log_pow] at hlog
      have hcast : ((2 * k + 2 : ℕ) : ℝ) = 2 * (k : ℝ) + 2 := by push_cast; ring
      rwa [hcast] at hlog
    have hlog_ratio : 1 / (2 * (k : ℝ) + 2) ≤ Real.log (2 * (q : ℝ)) / L := by
      rw [div_le_div_iff₀ (by positivity) hL_pos]
      linarith
    have hk_real : (2 : ℝ) ≤ (k : ℝ) := mod_cast hk
    have hc1_nonneg : (0 : ℝ) ≤ 1 / (4 * ((k : ℝ) - 1)) := by
      refine div_nonneg zero_le_one ?_
      linarith
    have hrpow_d :
        (1 / (4 * ((k : ℝ) - 1))) ^ ((2 : ℝ) / 3) * (q : ℝ) ^ ((2 : ℝ) / 3) ≤
          (familyRank F cF : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [← Real.mul_rpow hc1_nonneg (by positivity)]
      exact Real.rpow_le_rpow (mul_nonneg hc1_nonneg (by positivity)) hrank (by positivity)
    have hrpow_L :
        (1 / (2 * (k : ℝ) + 2)) ^ ((2 : ℝ) / 3) ≤
          (Real.log (2 * (q : ℝ)) / L) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) hlog_ratio (by positivity)
    have hexcess := (rank_excess_lower_bound_of_two_le hk hf0 hcov).2
    have hcomb :
        (rankExcessConst * (1 / (4 * ((k : ℝ) - 1))) ^ ((2 : ℝ) / 3) *
            (1 / (2 * (k : ℝ) + 2)) ^ ((2 : ℝ) / 3)) * (q : ℝ) ^ ((2 : ℝ) / 3) ≤ S := by
      have hprod :
          rankExcessConst *
              ((1 / (4 * ((k : ℝ) - 1))) ^ ((2 : ℝ) / 3) * (q : ℝ) ^ ((2 : ℝ) / 3)) *
              (1 / (2 * (k : ℝ) + 2)) ^ ((2 : ℝ) / 3) ≤
            rankExcessConst * (familyRank F cF : ℝ) ^ ((2 : ℝ) / 3) *
              (Real.log (2 * (q : ℝ)) / L) ^ ((2 : ℝ) / 3) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hrpow_d rankExcessConst_pos.le) hrpow_L
          (by positivity) ?_
        exact mul_nonneg rankExcessConst_pos.le (Real.rpow_nonneg (by positivity) _)
      have hring :
          (rankExcessConst * (1 / (4 * ((k : ℝ) - 1))) ^ ((2 : ℝ) / 3) *
              (1 / (2 * (k : ℝ) + 2)) ^ ((2 : ℝ) / 3)) * (q : ℝ) ^ ((2 : ℝ) / 3) =
            rankExcessConst *
              ((1 / (4 * ((k : ℝ) - 1))) ^ ((2 : ℝ) / 3) * (q : ℝ) ^ ((2 : ℝ) / 3)) *
              (1 / (2 * (k : ℝ) + 2)) ^ ((2 : ℝ) / 3) := by ring
      rw [hring]
      exact hprod.trans hexcess
    have hmin_le : fixedDimConst k ≤
        rankExcessConst * (1 / (4 * ((k : ℝ) - 1))) ^ ((2 : ℝ) / 3) *
          (1 / (2 * (k : ℝ) + 2)) ^ ((2 : ℝ) / 3) :=
      min_le_right _ _
    have hfinal : fixedDimConst k * (q : ℝ) ^ ((2 : ℝ) / 3) ≤ S :=
      (mul_le_mul_of_nonneg_right hmin_le (Real.rpow_nonneg (by positivity) _)).trans hcomb
    dsimp only [S] at hfinal
    linarith
  · have hN_ge : projectiveThreshold k q ≤ N := not_lt.mp hN_lt
    have hN_qk_q : q ^ k + q ≤ N :=
      (pow_add_self_le_projectiveThreshold hk (by omega : 1 ≤ q)).trans hN_ge
    have hN_real : (q : ℝ) ^ k + (q : ℝ) ≤ (N : ℝ) := mod_cast hN_qk_q
    have hrpow_le_q : (q : ℝ) ^ ((2 : ℝ) / 3) ≤ (q : ℝ) := by
      calc (q : ℝ) ^ ((2 : ℝ) / 3) ≤ (q : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = (q : ℝ) := Real.rpow_one (q : ℝ)
    have hconst_le1 : fixedDimConst k ≤ 1 := min_le_left _ _
    have hterm : fixedDimConst k * (q : ℝ) ^ ((2 : ℝ) / 3) ≤ (q : ℝ) := by
      calc fixedDimConst k * (q : ℝ) ^ ((2 : ℝ) / 3)
          ≤ 1 * (q : ℝ) ^ ((2 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right hconst_le1 (Real.rpow_nonneg (by positivity) _)
        _ = (q : ℝ) ^ ((2 : ℝ) / 3) := one_mul _
        _ ≤ (q : ℝ) := hrpow_le_q
    linarith

/-- For every fixed integer $k \ge 2$, there exist $c_k > 0$ and $q_0(k) \in \mathbb{N}$ such that
every prime power $q \ge q_0(k)$ satisfies
$C_k(q) \ge q^k + c_k q^{2/3}$. -/
theorem exists_const_minCoveringSize_ge_pow_add_rpow {k : ℕ} (hk : 2 ≤ k) :
    ∃ c_k > (0 : ℝ), ∃ q₀ : ℕ, ∀ {q : ℕ}, IsPrimePow q → q₀ ≤ q →
      (q : ℝ) ^ k + c_k * (q : ℝ) ^ ((2 : ℝ) / 3) ≤ (minCoveringSize k q : ℝ) := by
  obtain ⟨c_k, hc_pos, q₀, hbound⟩ := exists_const_coveringMinCard_ge_pow_add_rpow hk
  refine ⟨c_k, hc_pos, q₀, fun {q} hq hq₀ ↦ ?_⟩
  let p := hq.choose
  let r := hq.choose_spec.choose
  obtain ⟨hp, hr, hpow⟩ := hq.choose_spec.choose_spec
  have _ : Fact p.Prime := ⟨hp.nat_prime⟩
  let _ : Fintype (GaloisField p r) := Fintype.ofFinite (GaloisField p r)
  have hcard : Fintype.card (GaloisField p r) = q := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p r hr.ne', hpow]
  have hF := hbound (F := GaloisField p r) (hcard.symm ▸ hq₀)
  rwa [coveringMinCard_eq_minCoveringSize, hcard] at hF

/-- Concrete non-vacuity witness at $k = 2$: there exist $c_2 > 0$, $q_0 \in \mathbb{N}$, and an
explicit prime power $q \ge q_0$ satisfying $C_2(q) \ge q^2 + c_2 q^{2/3}$. -/
theorem nonvacuity_fixed_k_two :
    ∃ c₂ > (0 : ℝ), ∃ q₀ : ℕ, ∃ q : ℕ,
      IsPrimePow q ∧ q₀ ≤ q ∧
      (q : ℝ) ^ 2 + c₂ * (q : ℝ) ^ ((2 : ℝ) / 3) ≤ (minCoveringSize 2 q : ℝ) := by
  obtain ⟨c₂, hc₂_pos, q₀, hbound⟩ :=
    exists_const_minCoveringSize_ge_pow_add_rpow (le_rfl : 2 ≤ 2)
  let q : ℕ := 2 ^ (q₀ + 1)
  have hq_pp : IsPrimePow q := ⟨2, q₀ + 1, Nat.prime_two.prime, Nat.succ_pos q₀, rfl⟩
  have hq_ge : q₀ ≤ q := (Nat.le_succ q₀).trans (Nat.lt_two_pow_self).le
  exact ⟨c₂, hc₂_pos, q₀, q, hq_pp, hq_ge, hbound hq_pp hq_ge⟩

end FixedDimBound

end Papers.arxiv_2608_18818
