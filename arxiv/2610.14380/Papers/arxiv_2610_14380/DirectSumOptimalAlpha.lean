module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huck Bennett, Minki Hhan, Zihan Li, and
   Noah Stephens-Davidowitz, "Lattices with Large Kissing Number from Local Density",
   arXiv:2610.14380 (2026-10-09), https://arxiv.org/abs/2610.14380. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14380.DirectSumHadamard
public import Papers.arxiv_2610_14380.DirectSumZn

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Analytic Bound on $\alpha_{p, 2^k}$, $\alpha_p > 1$, and Theorem 1.1(2) (Section 5.2.2)

This module formalizes Section 5.2.2 (`lem: directsumshortbound`, `lem:chosen tau bound`,
`thm:last-one`) and Theorem 1.1(2) (`thm:kn-lower-bounds-main` item 2) of Bennett, Hhan, Li, and
Stephens-Davidowitz, "Lattices with Large Kissing Number from Local Density", arXiv:2610.14380
(2026-10-09): $\ell_p$--$\ell_2$ Theta domination on $\mathcal{M}_{2^k}$, the explicit
$\tau = \mu \ln(2^k) / 2^k$ analytic lower bound $\alpha_{p, 2^k}^{2^k} \ge 2 (2^k)^{1 - \mu} / 9$,
definition of $\alpha_p = \sup_{k \ge 0} \alpha_{p, 2^k}$, proof that $\alpha_p > 1$ for every
$p > 2$ and $\lim_{p \to \infty} \alpha_p = 2$, and the full Theorem 1.1(2) bound
$\kappa_p(n) \ge \Omega(\alpha_p^n)$.

## Main declarations

- `latticeTheta_two_hadamardCheckerboard_eq`, `latticeTheta_hadamardCheckerboard_le`:
  scaled-rotation Euclidean Theta identity
  $\Theta_2(\mathcal{M}_{2^k}, \sigma) = \Theta_2(D_{2^k}, \sigma \cdot 2^k)$ and the full
  $\ell_p$--$\ell_2$ Theta chain
  $\Theta_p(\mathcal{M}_{2^k}, \tau) \le \Theta_2(\mathcal{M}_{2^k}, \tau / \mu) =
  \Theta_2(D_{2^k}, \tau \cdot 2^k / \mu)$ with $\mu = 2^{1 - p/2} < 1$.
- `alphaDirectSum_pow_ge`: explicit analytic bound
  $\alpha_{p, 2^k}^{2^k} \ge 2 (2^k)^{1 - \mu} / 9$ for $p > 2$ and $k \ge 1$.
- `alphaOptimal`, `alphaDirectSum_le_alphaOptimal`, `alphaOptimal_le_two`,
  `alphaDirectSum_zero`, `exists_alphaDirectSum_eq_alphaOptimal`: definition and attainment of
  $\alpha_p = \sup_{k \ge 0} \alpha_{p, 2^k}$.
- `one_lt_alphaOptimal`, `tendsto_alphaOptimal_atTop_two`,
  `maxKissingNumber_eventually_ge_alphaOptimal_pow`: $\alpha_p > 1$,
  $\lim_{p \to \infty} \alpha_p = 2$, and $\kappa_p(n) \ge \Omega(\alpha_p^n)$ for all $p > 2$
  (Corollary 5.8, Theorem 1.1(2)).

## Source correspondence

- Lemma 5.6: `latticeTheta_two_hadamardCheckerboard_eq`,
  `latticeTheta_hadamardCheckerboard_le`
- Lemma 5.7: `alphaDirectSum_pow_ge`
- Corollary 5.8, Theorem 1.1(2): `one_lt_alphaOptimal`,
  `tendsto_alphaOptimal_atTop_two`, `maxKissingNumber_eventually_ge_alphaOptimal_pow`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_14380

open Filter Topology
open scoped BigOperators Matrix

/-! ### Section 5.2.2: Analytic Lower Bound on $\alpha_{p, 2^k}$, $\alpha_p > 1$,
and Theorem 1.1(2) -/

section AnalyticAlpha

/-- Scaled-rotation Euclidean Theta identity: for every $k \in \mathbb{N}$ and $\sigma \in
\mathbb{R}$, $\Theta_2(\mathcal{M}_{2^k}, \sigma) = \Theta_2(D_{2^k}, \sigma \cdot 2^k)$. -/
theorem latticeTheta_two_hadamardCheckerboard_eq (k : ℕ) (σ : ℝ) :
    latticeTheta 2 (hadamardCheckerboardLattice k) σ =
      latticeTheta 2 (checkerboardLattice (2 ^ k)) (σ * (2 ^ k : ℝ)) := by
  let e : checkerboardLattice (2 ^ k) ≃ hadamardCheckerboardLattice k :=
    { toFun := fun v ↦ ⟨sylvesterHadamard k *ᵥ v.1,
        mem_hadamardCheckerboardLattice_iff.mpr ⟨v.1, v.2, rfl⟩⟩
      invFun := fun w ↦ ⟨(mem_hadamardCheckerboardLattice_iff.mp w.2).choose,
        (mem_hadamardCheckerboardLattice_iff.mp w.2).choose_spec.1⟩
      left_inv := fun v ↦ Subtype.ext (sylvesterHadamard_mulVec_injective k
        ((mem_hadamardCheckerboardLattice_iff.mp
          (mem_hadamardCheckerboardLattice_iff.mpr ⟨v.1, v.2, rfl⟩)).choose_spec.2))
      right_inv := fun w ↦ Subtype.ext
        ((mem_hadamardCheckerboardLattice_iff.mp w.2).choose_spec.2) }
  rw [latticeTheta_def, latticeTheta_def, ← e.tsum_eq]
  refine tsum_congr fun v ↦ ?_
  have hw_sq : (lpNorm 2 ((e v : Fin (2 ^ k) → ℝ))) ^ (2 : ℝ) =
      (2 ^ k : ℝ) * (lpNorm 2 (v : Fin (2 ^ k) → ℝ)) ^ (2 : ℝ) := by
    have h1 : (lpNorm 2 ((e v : Fin (2 ^ k) → ℝ))) ^ (2 : ℝ) =
        ∑ i : Fin (2 ^ k), (sylvesterHadamard k *ᵥ v.1) i ^ 2 := by
      simpa [e, Real.rpow_two] using lpNorm_two_sq (sylvesterHadamard k *ᵥ v.1)
    have h2 : ∑ i : Fin (2 ^ k), (sylvesterHadamard k *ᵥ v.1) i ^ 2 =
        ((2 ^ k : ℕ) : ℝ) * ∑ i : Fin (2 ^ k), v.1 i ^ 2 := by
      simpa using sum_sq_sylvesterHadamard_mulVec k v.1
    have h3 : ∑ i : Fin (2 ^ k), v.1 i ^ 2 =
        (lpNorm 2 (v : Fin (2 ^ k) → ℝ)) ^ (2 : ℝ) := by
      simpa [Real.rpow_two] using (lpNorm_two_sq v.1).symm
    rw [h1, h2, h3]
    push_cast; rfl
  rw [hw_sq]
  congr 1; ring

/-- For any $p > 2$, $k \in \mathbb{N}$, and $\tau > 0$, setting $\mu = 2^{1 - p/2}$, we have
$\mu < 1$, $\Theta_p(\mathcal{M}_{2^k}, \tau) \le \Theta_2(\mathcal{M}_{2^k}, \tau / \mu)$, and
$\Theta_2(\mathcal{M}_{2^k}, \tau / \mu) = \Theta_2(D_{2^k}, \tau \cdot 2^k / \mu)$. -/
theorem latticeTheta_hadamardCheckerboard_le {p τ : ℝ} (hp : 2 < p) (hτ : 0 < τ) (k : ℕ) :
    let μ : ℝ := (2 : ℝ) ^ (1 - p / 2)
    μ < 1 ∧
      latticeTheta p (hadamardCheckerboardLattice k) τ ≤
        latticeTheta 2 (hadamardCheckerboardLattice k) (τ / μ) ∧
      latticeTheta 2 (hadamardCheckerboardLattice k) (τ / μ) =
        latticeTheta 2 (checkerboardLattice (2 ^ k)) (τ * (2 ^ k : ℝ) / μ) := by
  intro μ
  have hp1 : 1 ≤ p := by linarith
  have hμ_pos : 0 < μ := Real.rpow_pos_of_pos two_pos _
  have hμ_lt1 : μ < 1 := by
    have hexp : 1 - p / 2 < 0 := by linarith
    simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp
  have heq_theta : latticeTheta 2 (hadamardCheckerboardLattice k) (τ / μ) =
      latticeTheta 2 (checkerboardLattice (2 ^ k)) (τ * (2 ^ k : ℝ) / μ) := by
    rw [latticeTheta_two_hadamardCheckerboard_eq k (τ / μ), div_mul_eq_mul_div]
  refine ⟨hμ_lt1, ?_, heq_theta⟩
  rw [heq_theta]
  let hD := (isRankLattice_checkerboardLattice (m := 2 ^ k)).isLattice
  let hM := (isRankLattice_hadamardCheckerboardLattice k).isLattice
  let e : checkerboardLattice (2 ^ k) ≃ hadamardCheckerboardLattice k :=
    { toFun := fun v ↦ ⟨sylvesterHadamard k *ᵥ v.1,
        mem_hadamardCheckerboardLattice_iff.mpr ⟨v.1, v.2, rfl⟩⟩
      invFun := fun w ↦ ⟨(mem_hadamardCheckerboardLattice_iff.mp w.2).choose,
        (mem_hadamardCheckerboardLattice_iff.mp w.2).choose_spec.1⟩
      left_inv := fun v ↦ Subtype.ext (sylvesterHadamard_mulVec_injective k
        ((mem_hadamardCheckerboardLattice_iff.mp
          (mem_hadamardCheckerboardLattice_iff.mpr ⟨v.1, v.2, rfl⟩)).choose_spec.2))
      right_inv := fun w ↦ Subtype.ext
        ((mem_hadamardCheckerboardLattice_iff.mp w.2).choose_spec.2) }
  rw [latticeTheta_def, latticeTheta_def, ← e.tsum_eq]
  have hs1 : Summable fun v : checkerboardLattice (2 ^ k) ↦
      Real.exp (-τ * (lpNorm p ((e v : Fin (2 ^ k) → ℝ))) ^ p) :=
    (summable_exp_neg_mul_lpNorm_rpow hp1 hτ hM).comp_injective e.injective
  have hs2 : Summable fun v : checkerboardLattice (2 ^ k) ↦
      Real.exp (-(τ * (2 ^ k : ℝ) / μ) * (lpNorm 2 (v : Fin (2 ^ k) → ℝ)) ^ (2 : ℝ)) :=
    summable_exp_neg_mul_lpNorm_rpow (p := 2) (by norm_num) (div_pos (mul_pos hτ (by positivity))
      hμ_pos) hD
  refine Summable.tsum_le_tsum (fun v ↦ ?_) hs1 hs2
  apply Real.exp_le_exp.mpr
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℕ) := by positivity
  have hp0 : 0 < p := by linarith
  have hconv := hadamard_lp_norm_rpow_ge hp.le k v.1
  have hnorm_p : (lpNorm p (e v : Fin (2 ^ k) → ℝ)) ^ p =
      ∑ i : Fin (2 ^ k), |(sylvesterHadamard k *ᵥ v.1) i| ^ p := lpNorm_rpow hp0 _
  have hsq_sum : ∑ i : Fin (2 ^ k), (sylvesterHadamard k *ᵥ v.1) i ^ 2 =
      ((2 ^ k : ℕ) : ℝ) * ∑ i : Fin (2 ^ k), v.1 i ^ 2 := by
    simpa using sum_sq_sylvesterHadamard_mulVec k v.1
  have hv_sq : ∑ i : Fin (2 ^ k), v.1 i ^ 2 = (lpNorm 2 v.1) ^ (2 : ℝ) := by
    simpa [Real.rpow_two] using (lpNorm_two_sq v.1).symm
  rw [hnorm_p]
  have hpow_ge : (lpNorm 2 v.1) ^ (2 : ℝ) * (2 ^ k : ℝ) / μ ≤
      ∑ i : Fin (2 ^ k), |(sylvesterHadamard k *ᵥ v.1) i| ^ p := by
    by_cases hv0 : v.1 = 0
    · simp [hv0, lpNorm_zero two_pos, hp0.ne']
    · have h2_le := two_le_sum_sq_of_mem_checkerboard v.2 hv0
      have hS_nn : 0 ≤ ∑ i : Fin (2 ^ k), (sylvesterHadamard k *ᵥ v.1) i ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hbase : 2 * ((2 ^ k : ℕ) : ℝ) ≤
          ∑ i : Fin (2 ^ k), (sylvesterHadamard k *ᵥ v.1) i ^ 2 := by
        rw [hsq_sum]; nlinarith
      have hprod_le : (2 * ((2 ^ k : ℕ) : ℝ)) ^ (p / 2 - 1) *
          (∑ i : Fin (2 ^ k), (sylvesterHadamard k *ᵥ v.1) i ^ 2) ≤
          (∑ i : Fin (2 ^ k), (sylvesterHadamard k *ᵥ v.1) i ^ 2) ^ (p / 2) := by
        have hmul := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by positivity) hbase (by linarith : 0 ≤ p / 2 - 1)) hS_nn
        refine hmul.trans_eq ?_
        conv_lhs =>
          arg 2
          rw [← Real.rpow_one (∑ i : Fin (2 ^ k), (sylvesterHadamard k *ᵥ v.1) i ^ 2)]
        rw [← Real.rpow_add (by linarith :
            0 < ∑ i : Fin (2 ^ k), (sylvesterHadamard k *ᵥ v.1) i ^ 2), sub_add_cancel]
      have hmul_conv : ((2 ^ k : ℕ) : ℝ) ^ (1 - p / 2) * (2 * ((2 ^ k : ℕ) : ℝ)) ^ (p / 2 - 1) *
          ∑ i : Fin (2 ^ k), (sylvesterHadamard k *ᵥ v.1) i ^ 2 ≤
          ∑ i : Fin (2 ^ k), |(sylvesterHadamard k *ᵥ v.1) i| ^ p := by
        have h1 := mul_le_mul_of_nonneg_left hprod_le (Real.rpow_nonneg h2k_pos.le (1 - p / 2))
        nlinarith
      have hconst : ((2 ^ k : ℕ) : ℝ) ^ (1 - p / 2) * (2 * ((2 ^ k : ℕ) : ℝ)) ^ (p / 2 - 1) =
          μ⁻¹ := by
        rw [Real.mul_rpow (by positivity) h2k_pos.le]
        have hneg : ((2 ^ k : ℕ) : ℝ) ^ (1 - p / 2) * ((2 ^ k : ℕ) : ℝ) ^ (p / 2 - 1) = 1 := by
          rw [← Real.rpow_add h2k_pos]; simp
        have hmu : (2 : ℝ) ^ (p / 2 - 1) = μ⁻¹ := by
          dsimp only [μ]; rw [← Real.rpow_neg two_pos.le]; congr 1; ring
        calc ((2 ^ k : ℕ) : ℝ) ^ (1 - p / 2) *
              ((2 : ℝ) ^ (p / 2 - 1) * ((2 ^ k : ℕ) : ℝ) ^ (p / 2 - 1))
            = (2 : ℝ) ^ (p / 2 - 1) *
                (((2 ^ k : ℕ) : ℝ) ^ (1 - p / 2) * ((2 ^ k : ℕ) : ℝ) ^ (p / 2 - 1)) := by ring
          _ = μ⁻¹ * 1 := by rw [hneg, hmu]
          _ = μ⁻¹ := mul_one _
      rw [hconst, hsq_sum, hv_sq] at hmul_conv
      have hrhs : (lpNorm 2 v.1) ^ (2 : ℝ) * (2 ^ k : ℝ) / μ =
          μ⁻¹ * (((2 ^ k : ℕ) : ℝ) * (lpNorm 2 v.1) ^ (2 : ℝ)) := by
        push_cast; ring
      rwa [hrhs]
  have hrhs_eq : -(τ * (2 ^ k : ℝ) / μ) * (lpNorm 2 v.1) ^ (2 : ℝ) =
      -τ * ((lpNorm 2 v.1) ^ (2 : ℝ) * (2 ^ k : ℝ) / μ) := by ring
  rw [hrhs_eq]
  nlinarith

/-- Helper bound $(1 + 2 / (m - 1))^m \le 9$ for all $m \ge 2$. -/
private lemma one_add_two_div_sub_one_pow_le_nine {m : ℕ} (hm : 2 ≤ m) :
    (1 + 2 / ((m : ℝ) - 1)) ^ m ≤ 9 := by
  by_cases hm10 : m ≤ 10
  · interval_cases m <;> norm_num
  · have hm11 : 11 ≤ m := by omega
    have hm11_r : (11 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm11
    have hsplit : (1 + 2 / ((m : ℝ) - 1)) ^ m =
        (1 + 2 / ((m : ℝ) - 1)) ^ (m - 1) * (1 + 2 / ((m : ℝ) - 1)) := by
      have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ m)).symm
      conv_lhs => rhs; rw [hm1]
      exact pow_succ _ (m - 1)
    have hpow_exp : (1 + 2 / ((m : ℝ) - 1)) ^ (m - 1) ≤ Real.exp 2 := by
      have hcast : ((m : ℝ) - 1) = ((m - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      have h1 : 1 + 2 / ((m : ℝ) - 1) ≤ Real.exp (2 / ((m : ℝ) - 1)) := by
        linarith [Real.add_one_le_exp (2 / ((m : ℝ) - 1))]
      have hnn : 0 ≤ 1 + 2 / ((m : ℝ) - 1) := by
        have : (0 : ℝ) < (m : ℝ) - 1 := by linarith
        positivity
      have hpow := pow_le_pow_left₀ hnn h1 (m - 1)
      rw [← Real.exp_nat_mul] at hpow
      have hmul : ((m - 1 : ℕ) : ℝ) * (2 / ((m : ℝ) - 1)) = 2 := by
        rw [← hcast]; field_simp [show (m : ℝ) - 1 ≠ 0 by linarith]
      rwa [hmul] at hpow
    have he2_lt : Real.exp 2 < 2.72 ^ 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, ← sq]
      have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos 1]
    have hfac : 1 + 2 / ((m : ℝ) - 1) ≤ 1.2 := by
      have hm10_r : (10 : ℝ) ≤ (m : ℝ) - 1 := by linarith
      have hdiv : 2 / ((m : ℝ) - 1) ≤ (2 / 10 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm10_r
      linarith
    have hnn_base : 0 ≤ 1 + 2 / ((m : ℝ) - 1) := by
      have : (0 : ℝ) < (m : ℝ) - 1 := by linarith
      positivity
    rw [hsplit]
    calc (1 + 2 / ((m : ℝ) - 1)) ^ (m - 1) * (1 + 2 / ((m : ℝ) - 1))
        ≤ Real.exp 2 * 1.2 := mul_le_mul hpow_exp hfac hnn_base (Real.exp_pos _).le
      _ ≤ 2.72 ^ 2 * 1.2 := by nlinarith
      _ ≤ 9 := by norm_num

/-- **Lemma 5.7 (`lem:chosen tau bound`)**:
for any $p > 2$ and $k \ge 1$ ($m = 2^k \ge 2$), with $\mu = 2^{1 - p/2} < 1$,
$\alpha_{p, 2^k}^{2^k} \ge \frac{2 (2^k)^{1 - \mu}}{9}$. -/
theorem alphaDirectSum_pow_ge {p : ℝ} (hp : 2 < p) {k : ℕ} (hk : 1 ≤ k) :
    let m : ℕ := 2 ^ k
    let μ : ℝ := (2 : ℝ) ^ (1 - p / 2)
    2 * (m : ℝ) ^ (1 - μ) / 9 ≤ alphaDirectSum p k ^ m := by
  intro m μ
  have hp1 : 1 ≤ p := by linarith
  have hm2 : 2 ≤ m := Nat.le_self_pow (by omega : k ≠ 0) 2
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hμ_pos : 0 < μ := Real.rpow_pos_of_pos two_pos _
  let τ : ℝ := μ * Real.log (m : ℝ) / (m : ℝ)
  have hτ_pos : 0 < τ := div_pos (mul_pos hμ_pos (Real.log_pos hm_gt1)) hm_pos
  have hD_le_Z : latticeTheta 2 (checkerboardLattice m) (τ * (m : ℝ) / μ) ≤
      latticeTheta 2 (stdIntLattice m) (τ * (m : ℝ) / μ) := by
    let σ : ℝ := τ * (m : ℝ) / μ
    have hσ : 0 < σ := div_pos (mul_pos hτ_pos hm_pos) hμ_pos
    have hD_lat := (isRankLattice_checkerboardLattice m).isLattice
    have hZ_lat := (isRankLattice_stdIntLattice m).isLattice
    have hle : checkerboardLattice m ≤ stdIntLattice m := fun v hv ↦ by
      obtain ⟨z, hz, _⟩ := mem_checkerboardLattice_iff.mp hv
      exact mem_stdIntLattice_iff.mpr fun i ↦ ⟨z i, (hz i).symm⟩
    let emb : checkerboardLattice m → stdIntLattice m := fun v ↦ ⟨v.1, hle v.2⟩
    have hemb_inj : Function.Injective emb := fun _ _ h ↦
      Subtype.ext (congr_arg (fun z : stdIntLattice m ↦ (z : Fin m → ℝ)) h)
    have hsD := summable_exp_neg_mul_lpNorm_rpow (p := 2) (by norm_num) hσ hD_lat
    have hsZ := summable_exp_neg_mul_lpNorm_rpow (p := 2) (by norm_num) hσ hZ_lat
    rw [latticeTheta_def, latticeTheta_def]
    have hcomp :
        (fun v : checkerboardLattice m ↦
          Real.exp (-σ * (lpNorm 2 (v : Fin m → ℝ)) ^ (2 : ℝ))) =
        (fun w : stdIntLattice m ↦
          Real.exp (-σ * (lpNorm 2 (w : Fin m → ℝ)) ^ (2 : ℝ))) ∘ emb := rfl
    rw [hcomp]
    exact hsD.tsum_le_tsum_of_inj emb hemb_inj (fun _ _ ↦ (Real.exp_pos _).le)
      (fun _ ↦ le_rfl) hsZ
  have hσ_eq : τ * (m : ℝ) / μ = Real.log (m : ℝ) := by
    dsimp only [τ]
    field_simp [hm_pos.ne', hμ_pos.ne']
  have hθ_int_le : intTheta 2 (Real.log (m : ℝ)) ≤ 1 + 2 / ((m : ℝ) - 1) := by
    have h1 := intTheta_le_geom (p := 2) (by norm_num) (Real.log_pos hm_gt1)
    have hexp_log : Real.exp (-Real.log (m : ℝ)) = 1 / (m : ℝ) := by
      rw [Real.exp_neg, Real.exp_log hm_pos, one_div]
    rw [hexp_log] at h1
    refine h1.trans_eq ?_
    field_simp [hm_pos.ne', show (m : ℝ) - 1 ≠ 0 by linarith]
  have hshort := latticeTheta_hadamardCheckerboard_le hp hτ_pos k
  have hθ_M_le9 : latticeTheta p (hadamardCheckerboardLattice k) τ ≤ 9 := by
    calc latticeTheta p (hadamardCheckerboardLattice k) τ
        ≤ latticeTheta 2 (checkerboardLattice m) (τ * (m : ℝ) / μ) := by
          simpa [m, μ] using hshort.2.1.trans_eq hshort.2.2
      _ ≤ latticeTheta 2 (stdIntLattice m) (τ * (m : ℝ) / μ) := hD_le_Z
      _ = (intTheta 2 (Real.log (m : ℝ))) ^ m := by
          rw [hσ_eq, latticeTheta_stdIntLattice (by norm_num) (Real.log_pos hm_gt1) m]
      _ ≤ (1 + 2 / ((m : ℝ) - 1)) ^ m :=
          pow_le_pow_left₀
            (by rw [intTheta_def]; exact tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
            hθ_int_le m
      _ ≤ 9 := one_add_two_div_sub_one_pow_le_nine hm2
  have hexp_τm : Real.exp (τ * (m : ℝ)) = (m : ℝ) ^ μ := by
    have hmul : τ * (m : ℝ) = μ * Real.log (m : ℝ) := by
      dsimp only [τ]; field_simp [hm_pos.ne']
    rw [hmul, Real.rpow_def_of_pos hm_pos, mul_comm]
  obtain ⟨τ₀, hτ₀, hsInf, hmin⟩ := exists_pos_eq_sInf_hadamardTheta hp1 k
  have hden_pos : 0 < Real.exp (τ₀ * (2 ^ k : ℝ)) *
      latticeTheta p (hadamardCheckerboardLattice k) τ₀ :=
    mul_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one
      (one_le_latticeTheta hp1 hτ₀ (isRankLattice_hadamardCheckerboardLattice k).isLattice))
  have hsInf_le : Real.exp (τ₀ * (2 ^ k : ℝ)) *
      latticeTheta p (hadamardCheckerboardLattice k) τ₀ ≤ 9 * (m : ℝ) ^ μ := by
    rw [hsInf]
    refine (hmin τ hτ_pos).trans ?_
    have hmul : Real.exp (τ * (2 ^ k : ℝ)) * latticeTheta p (hadamardCheckerboardLattice k) τ =
        Real.exp (τ * (m : ℝ)) * latticeTheta p (hadamardCheckerboardLattice k) τ := by
      simp [m]
    rw [hmul, hexp_τm]
    nlinarith [Real.rpow_pos_of_pos hm_pos μ]
  have hpow_eq : alphaDirectSum p k ^ m =
      (2 * (m : ℝ)) /
        (Real.exp (τ₀ * (2 ^ k : ℝ)) * latticeTheta p (hadamardCheckerboardLattice k) τ₀) := by
    rw [alphaDirectSum_def, ← hsInf, ← Real.rpow_natCast _ m,
      ← Real.rpow_mul (div_pos (by positivity) hden_pos).le]
    have hm1 : (1 / (2 ^ k : ℝ)) * (m : ℝ) = 1 := by
      dsimp only [m]; push_cast; field_simp
    rw [hm1, Real.rpow_one]
    simp [m]
  rw [hpow_eq, div_le_div_iff₀ (by norm_num) hden_pos]
  have h1m : (m : ℝ) ^ (1 - μ) * (m : ℝ) ^ μ = (m : ℝ) := by
    rw [← Real.rpow_add hm_pos, sub_add_cancel, Real.rpow_one]
  calc 2 * (m : ℝ) ^ (1 - μ) *
        (Real.exp (τ₀ * (2 ^ k : ℝ)) * latticeTheta p (hadamardCheckerboardLattice k) τ₀)
      ≤ 2 * (m : ℝ) ^ (1 - μ) * (9 * (m : ℝ) ^ μ) :=
        mul_le_mul_of_nonneg_left hsInf_le (by positivity)
    _ = 18 * ((m : ℝ) ^ (1 - μ) * (m : ℝ) ^ μ) := by ring
    _ = 2 * (m : ℝ) * 9 := by rw [h1m]; ring

/-- The optimized exponential growth rate
$\alpha_p = \sup_{k \in \mathbb{N}} \alpha_{p, 2^k}$ from Section 5.2.2. -/
noncomputable def alphaOptimal (p : ℝ) : ℝ :=
  sSup (Set.range (alphaDirectSum p))

/-- Definitional equation for `alphaOptimal`. -/
theorem alphaOptimal_def (p : ℝ) :
    alphaOptimal p = sSup (Set.range (alphaDirectSum p)) := by
  unfold alphaOptimal; rfl

/-- Universal packing upper bound `alphaDirectSum p k ≤ 2` for every `1 ≤ p` and `k`. -/
theorem alphaDirectSum_le_two {p : ℝ} (hp : 1 ≤ p) (k : ℕ) :
    alphaDirectSum p k ≤ 2 := by
  obtain ⟨τ₀, hτ₀, hsInf, _⟩ := exists_pos_eq_sInf_hadamardTheta hp k
  have hθ : 1 ≤ latticeTheta p (hadamardCheckerboardLattice k) τ₀ :=
    one_le_latticeTheta hp hτ₀ (isRankLattice_hadamardCheckerboardLattice k).isLattice
  have hexp : 1 ≤ Real.exp (τ₀ * (2 ^ k : ℝ)) := Real.one_le_exp (by positivity)
  have hden_ge1 : 1 ≤ Real.exp (τ₀ * (2 ^ k : ℝ)) *
      latticeTheta p (hadamardCheckerboardLattice k) τ₀ := by nlinarith
  have h2k_le : (2 * (2 ^ k : ℕ) : ℕ) ≤ 2 ^ (2 ^ k) := by
    clear hp τ₀ hτ₀ hsInf hθ hexp hden_ge1
    induction k with
    | zero => norm_num
    | succ k _ =>
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hpow_ge : 2 * 2 ^ k ≤ 2 ^ (2 ^ k) := by
        have hlt : k + 1 ≤ 2 ^ k := Nat.lt_pow_self one_lt_two
        calc 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
          _ ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right two_pos hlt
      have heq : 2 ^ (2 ^ (k + 1)) = 2 ^ (2 ^ k) * 2 ^ (2 ^ k) := by
        rw [pow_succ, mul_two, pow_add]
      have hge2 : 2 ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right two_pos hpos
      rw [heq]
      calc 2 * 2 ^ (k + 1)
          = 2 * (2 * 2 ^ k) := by rw [pow_succ, mul_comm (2 ^ k) 2]
        _ ≤ 2 * 2 ^ (2 ^ k) := by omega
        _ ≤ 2 ^ (2 ^ k) * 2 ^ (2 ^ k) := Nat.mul_le_mul_right _ hge2
  have hdiv_le : ((2 * (2 ^ k : ℕ) : ℕ) : ℝ) /
      (Real.exp (τ₀ * (2 ^ k : ℝ)) * latticeTheta p (hadamardCheckerboardLattice k) τ₀) ≤
      (2 : ℝ) ^ (2 ^ k : ℕ) := by
    have h1 : ((2 * (2 ^ k : ℕ) : ℕ) : ℝ) /
        (Real.exp (τ₀ * (2 ^ k : ℝ)) * latticeTheta p (hadamardCheckerboardLattice k) τ₀) ≤
        ((2 * (2 ^ k : ℕ) : ℕ) : ℝ) := div_le_self (by positivity) hden_ge1
    exact h1.trans (by exact_mod_cast h2k_le)
  rw [alphaDirectSum_def, ← hsInf]
  have hpow := Real.rpow_le_rpow (div_nonneg (by positivity) (by positivity)) hdiv_le
    (one_div_pos.mpr (by positivity : (0 : ℝ) < (2 ^ k : ℝ))).le
  refine hpow.trans_eq ?_
  rw [← Real.rpow_natCast (2 : ℝ) (2 ^ k), ← Real.rpow_mul (by norm_num)]
  have hm1 : ((2 ^ k : ℕ) : ℝ) * (1 / (2 ^ k : ℝ)) = 1 := by push_cast; field_simp
  rw [hm1, Real.rpow_one]

theorem bddAbove_alphaDirectSum {p : ℝ} (hp : 1 ≤ p) :
    BddAbove (Set.range (alphaDirectSum p)) :=
  ⟨2, by rintro _ ⟨k, rfl⟩; exact alphaDirectSum_le_two hp k⟩

theorem alphaDirectSum_le_alphaOptimal {p : ℝ} (hp : 1 ≤ p) (k : ℕ) :
    alphaDirectSum p k ≤ alphaOptimal p :=
  le_csSup (bddAbove_alphaDirectSum hp) ⟨k, rfl⟩

theorem alphaOptimal_le_two {p : ℝ} (hp : 1 ≤ p) : alphaOptimal p ≤ 2 :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; exact alphaDirectSum_le_two hp k)

/-- For $k = 0$ ($m = 1$), $\mathcal{M}_1 = 2 \mathbb{Z}$, so $\alpha_{p, 1} = 2 / c_p$. -/
theorem alphaDirectSum_zero {p : ℝ} (hp : 1 ≤ p) : alphaDirectSum p 0 = alphaZn p := by
  have hp0 : 0 < p := by linarith
  have hfin0 : ∀ i : Fin (2 ^ 0), i = 0 := fun i ↦ Fin.ext (by have := i.2; omega)
  have hsum1 : ∀ f : Fin (2 ^ 0) → ℤ, ∑ i : Fin (2 ^ 0), f i = f 0 := fun f ↦ by
    rw [Finset.sum_eq_single 0]
    · intro j _ hj; exact (hj (hfin0 j)).elim
    · intro h; exact (h (Finset.mem_univ 0)).elim
  have hsum1R : ∀ f : Fin (2 ^ 0) → ℝ, ∑ i : Fin (2 ^ 0), f i = f 0 := fun f ↦ by
    rw [Finset.sum_eq_single 0]
    · intro j _ hj; exact (hj (hfin0 j)).elim
    · intro h; exact (h (Finset.mem_univ 0)).elim
  have hmem0 : ∀ z : ℤ, (fun _ : Fin (2 ^ 0) ↦ 2 * (z : ℝ)) ∈ hadamardCheckerboardLattice 0 :=
    fun z ↦ by
      refine mem_hadamardCheckerboardLattice_iff.mpr
        ⟨fun _ ↦ 2 * (z : ℝ), mem_checkerboardLattice_iff.mpr
          ⟨fun _ ↦ 2 * z, fun _ ↦ by push_cast; rfl, ?_⟩, ?_⟩
      · rw [hsum1]; exact even_two_mul z
      · funext i
        simp [Matrix.mulVec, dotProduct, sylvesterHadamard_zero_apply]
  let φ : ℤ → hadamardCheckerboardLattice 0 := fun z ↦ ⟨fun _ ↦ 2 * (z : ℝ), hmem0 z⟩
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun z₁ z₂ h ↦ ?_, fun w ↦ ?_⟩
    · have h0 : (φ z₁ : Fin (2 ^ 0) → ℝ) 0 = (φ z₂ : Fin (2 ^ 0) → ℝ) 0 :=
        congr_fun (congr_arg Subtype.val h) 0
      dsimp only [φ] at h0
      exact Int.cast_injective (mul_left_cancel₀ two_ne_zero h0)
    · obtain ⟨v, hv, hvw⟩ := mem_hadamardCheckerboardLattice_iff.mp w.2
      obtain ⟨z, hz, hev⟩ := mem_checkerboardLattice_iff.mp hv
      rw [hsum1] at hev
      obtain ⟨q, hq⟩ := hev
      refine ⟨q, Subtype.ext (funext fun i ↦ ?_)⟩
      rw [← hvw]
      dsimp only [φ]
      simp only [Matrix.mulVec, dotProduct, hsum1R, sylvesterHadamard_zero_apply, one_mul, hz 0, hq]
      push_cast; ring
  let eqv : ℤ ≃ hadamardCheckerboardLattice 0 := Equiv.ofBijective φ hφ_bij
  have hθ_eq : ∀ τ : ℝ, 0 < τ →
      latticeTheta p (hadamardCheckerboardLattice 0) τ =
        intTheta p (τ * (2 : ℝ) ^ p) := fun τ _ ↦ by
    rw [latticeTheta_def, intTheta_def, ← eqv.tsum_eq]
    refine tsum_congr fun z ↦ ?_
    have hval : (eqv z : Fin (2 ^ 0) → ℝ) = fun _ ↦ 2 * (z : ℝ) := rfl
    have hnorm : lpNorm p (eqv z : Fin (2 ^ 0) → ℝ) = 2 * |(z : ℝ)| := by
      rw [lpNorm_def, hval, hsum1R]
      have h2abs : |2 * (z : ℝ)| ^ p = (2 * |(z : ℝ)|) ^ p := by
        rw [abs_mul, abs_of_pos two_pos]
      rw [h2abs, ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]
    rw [hnorm, Real.mul_rpow (by norm_num) (abs_nonneg _)]
    congr 1; ring
  have hrange :
      (Set.range fun τ : {t : ℝ // 0 < t} ↦
        Real.exp (τ.1 * (2 ^ 0 : ℝ)) * latticeTheta p (hadamardCheckerboardLattice 0) τ.1) =
      (Set.range fun s : {t : ℝ // 0 < t} ↦ intShiftedTheta p s.1) := by
    have h2p_pos : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos two_pos p
    ext y
    constructor
    · rintro ⟨⟨τ, hτ⟩, rfl⟩
      refine ⟨⟨τ * (2 : ℝ) ^ p, mul_pos hτ h2p_pos⟩, ?_⟩
      dsimp only
      rw [intShiftedTheta_def, hθ_eq τ hτ]
      simp [mul_div_cancel_right₀ _ h2p_pos.ne']
    · rintro ⟨⟨s, hs⟩, rfl⟩
      refine ⟨⟨s / (2 : ℝ) ^ p, div_pos hs h2p_pos⟩, ?_⟩
      dsimp only
      rw [hθ_eq _ (div_pos hs h2p_pos), intShiftedTheta_def, pow_zero, mul_one,
        div_mul_cancel₀ _ h2p_pos.ne']
  rw [alphaDirectSum_def, hrange, ← intPointBoundConst_def, alphaZn_def]
  simp

/-- **Corollary 5.8 (`thm:last-one`, part 1 — strict lower bound $\alpha_p > 1$ for all $p > 2$)**:
using an explicit $m = 2^k > e \cdot (9/2)^{1/(1-\mu)}$, we prove $\alpha_p > 1$. -/
theorem one_lt_alphaOptimal {p : ℝ} (hp : 2 < p) : 1 < alphaOptimal p := by
  have hp1 : 1 ≤ p := by linarith
  let μ : ℝ := (2 : ℝ) ^ (1 - p / 2)
  have hμ_pos : 0 < μ := Real.rpow_pos_of_pos two_pos _
  have hμ_lt1 : μ < 1 := by
    have hexp : 1 - p / 2 < 0 := by linarith
    simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ_lt1
  let B : ℝ := Real.exp 1 * (9 / 2 : ℝ) ^ (1 / (1 - μ)) + 1
  obtain ⟨k, hk1, hkB⟩ : ∃ k : ℕ, 1 ≤ k ∧ B < (2 ^ k : ℝ) := by
    obtain ⟨k, hk_pow, hk1⟩ := ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_gt_atTop B
      |>.and (eventually_ge_atTop 1)).exists
    exact ⟨k, hk1, hk_pow⟩
  let m : ℕ := 2 ^ k
  have hlower := alphaDirectSum_pow_ge hp hk1
  have hgt1 : 1 < 2 * (m : ℝ) ^ (1 - μ) / 9 := by
    have hm_gt : Real.exp 1 * (9 / 2 : ℝ) ^ (1 / (1 - μ)) < (m : ℝ) := by
      have hm_cast : (m : ℝ) = (2 : ℝ) ^ k := Nat.cast_pow 2 k
      rw [hm_cast]; linarith [hkB]
    have hm1 : (9 / 2 : ℝ) ^ (1 / (1 - μ)) < (m : ℝ) := by
      have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 9 / 2) (1 / (1 - μ))]
    have hrp := Real.rpow_lt_rpow (by positivity) hm1 h1μ
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel h1μ.ne', Real.rpow_one] at hrp
    linarith
  have hα_pos : 0 < alphaDirectSum p k := alphaDirectSum_pos hp1 k
  have hα_gt1 : 1 < alphaDirectSum p k := by
    by_contra hle
    push Not at hle
    have hpow := pow_le_pow_left₀ hα_pos.le hle m
    rw [one_pow] at hpow
    linarith [hlower]
  exact hα_gt1.trans_le (alphaDirectSum_le_alphaOptimal hp1 k)

/-- **Corollary 5.8 (`thm:last-one`, part 2 — $\lim_{p \to \infty} \alpha_p = 2$)**:
combining $\alpha_{p, 1} \le \alpha_p \le 2$ with $\lim_{p \to \infty} \alpha_{p, 1} = 2$. -/
theorem tendsto_alphaOptimal_atTop_two : Tendsto alphaOptimal atTop (𝓝 2) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_alphaZn_atTop_two tendsto_const_nhds
    ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
    rw [← alphaDirectSum_zero hp]
    exact alphaDirectSum_le_alphaOptimal hp 0
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
    exact alphaOptimal_le_two hp

/-- Every `alphaDirectSum p k` is bounded above by `(2 * (2 ^ k : ℕ)) ^ (1 / (2 ^ k : ℝ))`, which
converges to `1` as `k → ∞`; hence for any `p > 2`, the supremum `alphaOptimal p = ⨆ k, α_{p,2^k}`
is attained at some `k₀ : ℕ`. -/
theorem alphaDirectSum_le_two_mul_pow_inv {p : ℝ} (hp : 1 ≤ p) (k : ℕ) :
    alphaDirectSum p k ≤ ((2 * (2 ^ k : ℕ) : ℕ) : ℝ) ^ (1 / (2 ^ k : ℝ)) := by
  obtain ⟨τ₀, hτ₀, hsInf, _⟩ := exists_pos_eq_sInf_hadamardTheta hp k
  have hθ : 1 ≤ latticeTheta p (hadamardCheckerboardLattice k) τ₀ :=
    one_le_latticeTheta hp hτ₀ (isRankLattice_hadamardCheckerboardLattice k).isLattice
  have hexp : 1 ≤ Real.exp (τ₀ * (2 ^ k : ℝ)) := Real.one_le_exp (by positivity)
  have hden_ge1 : 1 ≤ Real.exp (τ₀ * (2 ^ k : ℝ)) *
      latticeTheta p (hadamardCheckerboardLattice k) τ₀ := by nlinarith
  have hdiv_le : ((2 * (2 ^ k : ℕ) : ℕ) : ℝ) /
      (Real.exp (τ₀ * (2 ^ k : ℝ)) * latticeTheta p (hadamardCheckerboardLattice k) τ₀) ≤
      ((2 * (2 ^ k : ℕ) : ℕ) : ℝ) := div_le_self (by positivity) hden_ge1
  rw [alphaDirectSum_def, ← hsInf]
  exact Real.rpow_le_rpow (div_nonneg (by positivity) (by positivity)) hdiv_le
    (one_div_pos.mpr (by positivity : (0 : ℝ) < (2 ^ k : ℝ))).le

/-- Since `((2 * 2^k) : ℝ) ^ (1 / 2^k) → 1` as `k → ∞` while `1 < alphaOptimal p`,
`alphaOptimal p` is achieved by `alphaDirectSum p k₀` for some `k₀ : ℕ`. -/
theorem exists_alphaDirectSum_eq_alphaOptimal {p : ℝ} (hp : 2 < p) :
    ∃ k₀ : ℕ, alphaDirectSum p k₀ = alphaOptimal p := by
  have hp1 : 1 ≤ p := by linarith
  have hα := one_lt_alphaOptimal hp
  have hbound : Tendsto (fun k : ℕ ↦ ((2 * (2 ^ k : ℕ) : ℕ) : ℝ) ^ (1 / (2 ^ k : ℝ)))
      atTop (𝓝 1) := by
    have hlog_div : Tendsto (fun k : ℕ ↦ Real.log ((2 * (2 ^ k : ℕ) : ℕ) : ℝ) / (2 ^ k : ℝ))
        atTop (𝓝 0) := by
      have h_log_x : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h1 : Tendsto (fun x : ℝ ↦ Real.log (2 * x) / x) atTop (𝓝 0) := by
        have h_eq : ∀ᶠ x : ℝ in atTop,
            Real.log (2 * x) / x = Real.log 2 / x + Real.log x / x := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          rw [Real.log_mul two_ne_zero hx.ne', add_div]
        have hsum : Tendsto (fun x : ℝ ↦ Real.log 2 / x + Real.log x / x) atTop (𝓝 (0 + 0)) :=
          (tendsto_const_nhds.div_atTop tendsto_id).add h_log_x
        simpa using hsum.congr' (EventuallyEq.symm h_eq)
      have hcomp := h1.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      refine hcomp.congr fun k ↦ ?_
      simp [Nat.cast_mul, Nat.cast_pow]
    have hexp := (Real.continuous_exp.tendsto 0).comp hlog_div
    rw [Real.exp_zero] at hexp
    refine hexp.congr fun k ↦ ?_
    have hpos : (0 : ℝ) < ((2 * (2 ^ k : ℕ) : ℕ) : ℝ) := by positivity
    dsimp only [Function.comp_def]
    rw [Real.rpow_def_of_pos hpos, mul_one_div]
  let thresh : ℝ := (1 + alphaOptimal p) / 2
  have hthresh_gt1 : 1 < thresh := by dsimp only [thresh]; linarith
  have hthresh_lt : thresh < alphaOptimal p := by dsimp only [thresh]; linarith
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hbound.eventually (gt_mem_nhds hthresh_gt1))
  let S : Finset ℕ := Finset.range (K + 1)
  have hSne : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
  obtain ⟨k₀, _, hk₀_max⟩ := S.exists_max_image (alphaDirectSum p) hSne
  have hle_k₀ : ∀ k : ℕ, alphaDirectSum p k ≤ alphaDirectSum p k₀ := by
    intro k
    by_cases hk : k ≤ K
    · exact hk₀_max k (Finset.mem_range.mpr (by omega))
    · push Not at hk
      obtain ⟨y₁, ⟨k₁, rfl⟩, hk₁_gt⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hthresh_lt
      have hk₁_le : k₁ ≤ K := by
        by_contra hgt
        push Not at hgt
        have hlt := (alphaDirectSum_le_two_mul_pow_inv hp1 k₁).trans_lt (hK k₁ hgt.le)
        linarith
      have h1 : alphaDirectSum p k < thresh :=
        (alphaDirectSum_le_two_mul_pow_inv hp1 k).trans_lt (hK k hk.le)
      exact h1.le.trans (hk₁_gt.le.trans (hk₀_max k₁ (Finset.mem_range.mpr (by omega))))
  exact ⟨k₀, le_antisymm (alphaDirectSum_le_alphaOptimal hp1 k₀)
    (csSup_le (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; exact hle_k₀ k))⟩

/-- **Theorem 1.1(2) & Corollary 5.8 (`thm:kn-lower-bounds-main` item 2, `thm:last-one` — explicit
rank-$n$ lattice)**:
for every $p > 2$, $\alpha_p > 1$, $\lim_{p \to \infty} \alpha_p = 2$, and there exists a constant
$c > 0$ depending only on $p$ such that for all sufficiently large $n \in \mathbb{N}$ there exists
a rank-$n$ lattice $\mathcal{L} \subseteq \mathbb{R}^n$ with
$\kappa_p(\mathcal{L}) \ge c \cdot \alpha_p^n = 2^{\Omega(n)}$. -/
theorem exists_lattice_eventually_ge_alphaOptimal_pow {p : ℝ} (hp : 2 < p) :
    1 < alphaOptimal p ∧
    Tendsto alphaOptimal atTop (𝓝 2) ∧
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∃ L : Submodule ℤ (Fin n → ℝ),
        IsRankLattice n L ∧ c * alphaOptimal p ^ n ≤ (kissingNumber p L : ℝ) := by
  obtain ⟨k₀, hk₀⟩ := exists_alphaDirectSum_eq_alphaOptimal hp
  have h1 : 1 < alphaOptimal p := one_lt_alphaOptimal hp
  have hα_pos : 0 < alphaDirectSum p k₀ := by linarith [hk₀]
  refine ⟨h1, tendsto_alphaOptimal_atTop_two,
    1 / (8 * alphaDirectSum p k₀ ^ (2 ^ k₀)), by positivity, ?_⟩
  filter_upwards [exists_lattice_eventually_ge_alphaDirectSum_pow hp k₀] with n ⟨L, hL, hkn⟩
  refine ⟨L, hL, ?_⟩
  rw [← hk₀]
  simpa [one_div, div_eq_mul_inv, mul_comm] using hkn

/-- **Theorem 1.1(2) & Corollary 5.8 (`thm:kn-lower-bounds-main` item 2, `thm:last-one`)**:
for every $p > 2$, $\alpha_p > 1$, $\lim_{p \to \infty} \alpha_p = 2$, and there exists a constant
$c > 0$ depending only on $p$ such that $\kappa_p(n) \ge c \cdot \alpha_p^n = 2^{\Omega(n)}$ for
all sufficiently large $n \in \mathbb{N}$. -/
theorem maxKissingNumber_eventually_ge_alphaOptimal_pow {p : ℝ} (hp : 2 < p) :
    1 < alphaOptimal p ∧
    Tendsto alphaOptimal atTop (𝓝 2) ∧
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c * alphaOptimal p ^ n ≤ (maxKissingNumber p n : ℝ) := by
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨h1, htend, c, hc, hev⟩ := exists_lattice_eventually_ge_alphaOptimal_pow hp
  refine ⟨h1, htend, c, hc, ?_⟩
  filter_upwards [hev] with n ⟨L, hL, hkn⟩
  exact hkn.trans (by exact_mod_cast kissingNumber_le_maxKissingNumber hp1 hL)

end AnalyticAlpha

end Papers.arxiv_2610_14380
