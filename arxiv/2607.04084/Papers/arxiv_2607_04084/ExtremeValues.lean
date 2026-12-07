module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinghua Cui, Zhifeng Peng, Yutong Song, and Shengbo Zhao, "Extreme values of derivatives of
Dirichlet L-functions", arXiv:2607.04084v1 (2026-07-07), https://arxiv.org/abs/2607.04084. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2607_04084.Preliminaries

import PaperLib.NumberTheory.LSeries.DirichletOrdered
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.AbelSummation
import Papers.arxiv_2607_04084.ResonatorAsymptotics
import Papers.arxiv_2607_04084.ResonatorMoments

/-!
# Extreme Values of Derivatives of Dirichlet $L$-Functions

This module completes the formalization of Xinghua Cui, Zhifeng Peng, Yutong Song, and Shengbo
Zhao, *Extreme values of derivatives of Dirichlet $L$-functions* (`arXiv:2607.04084v1`, 2026-07-07),
assembling the main theorem and establishing sharp repairs together with compiling counterexamples
for two statement discrepancies in the preprint:

- **Main extreme-value theorem (`\label{thm1}`, `\eqref{ammp}`)**: for every $\ell \in \mathbb{N}$
  and $\sigma \in (1/2, 1)$, there exists $c > 0$ such that for every sufficiently large prime $q$,
  some non-principal character $\chi \ne \chi_0 \pmod q$ satisfies
  $\|L^{(\ell)}(\sigma, \chi)\| \ge \exp(c (\log q)^{1-\sigma} / (\log\log q)^\sigma)$
  (`Papers.arxiv_2607_04084.exists_nonprincipal_norm_iteratedDeriv_LFunction_ge`, threshold form
  `exists_nonprincipal_norm_iteratedDeriv_LFunction_ge_threshold`, $\ell = 0$
  specialization `exists_nonprincipal_norm_LFunction_ge`, and concrete witness
  `Papers.arxiv_2607_04084.exists_nonprincipal_norm_iteratedDeriv_LFunction_witness`).
- **Tail partial-summation identity and sign disproof (`\eqref{lem1-tail}`)**: defines the
  character partial sum $A_\chi(t) = \sum_{1 \le n \le t} \chi(n)$
  (`Papers.arxiv_2607_04084.partialSumChar`) and weight $f(t) = (\log t)^\ell t^{-\sigma}$
  (`Papers.arxiv_2607_04084.derivWeight`), proves tail integrability on $(q, \infty)$
  (`Papers.arxiv_2607_04084.integrableOn_partialSumChar_mul_deriv_derivWeight`), the finite partial
  summation formula (`sum_Icc_logPow_mul_div_cpow_eq_sub_integral`), the sharp
  repaired limit identity (`Papers.arxiv_2607_04084.tail_LFunction_eq_neg_sub_integral_Ioi`), and an
  infinite family of counterexamples refuting the preprint's $+$ sign in `\eqref{lem1-tail}`
  (`Papers.arxiv_2607_04084.exists_lem1_tail_sign_counterexample`).
- **Congruence-cancellation repair and modulus-$q$ disproof (`main.tex:363`)**: proves exact
  cancellation for $1 \le k < q$ (`totient_mul_tsum_congr_mul_eq`), shows that
  multiplying by $r(k)$ restores the equality for all $1 \le k \le q$ when $q > Y$ is prime
  (`Papers.arxiv_2607_04084.totient_mul_resonatorCoeff_mul_tsum_congr_mul_eq`), and constructs a
  cofinal family of primes where the unmultiplied identity fails at $k = q$
  (`exists_congruence_cancellation_counterexample_at_modulus`, with admissible
  parameter specialization
  `Papers.arxiv_2607_04084.exists_congruence_cancellation_counterexample_admissible`).

## Main declarations

- `Papers.arxiv_2607_04084.exists_nonprincipal_norm_iteratedDeriv_LFunction_ge`
- `Papers.arxiv_2607_04084.exists_nonprincipal_norm_iteratedDeriv_LFunction_ge_threshold`
- `Papers.arxiv_2607_04084.exists_nonprincipal_norm_LFunction_ge`
- `Papers.arxiv_2607_04084.exists_nonprincipal_norm_iteratedDeriv_LFunction_witness`
- `Papers.arxiv_2607_04084.partialSumChar`, `Papers.arxiv_2607_04084.partialSumChar_def`,
  `partialSumChar_of_lt_one`, `partialSumChar_natCast`
- `Papers.arxiv_2607_04084.derivWeight`, `Papers.arxiv_2607_04084.derivWeight_def`
- `Papers.arxiv_2607_04084.integrableOn_partialSumChar_mul_deriv_derivWeight`
- `Papers.arxiv_2607_04084.sum_Icc_logPow_mul_div_cpow_eq_sub_integral`
- `Papers.arxiv_2607_04084.tail_LFunction_eq_neg_sub_integral_Ioi`
- `Papers.arxiv_2607_04084.exists_lem1_tail_sign_counterexample`
- `Papers.arxiv_2607_04084.totient_mul_tsum_congr_mul_eq`
- `Papers.arxiv_2607_04084.totient_mul_resonatorCoeff_mul_tsum_congr_mul_eq`
- `Papers.arxiv_2607_04084.exists_congruence_cancellation_counterexample_at_modulus`
- `Papers.arxiv_2607_04084.exists_congruence_cancellation_counterexample_admissible`

## Source correspondence

Corresponds to `main.tex`:
- Theorem 1.1 (`\label{thm1}`, lines 215--221) and `\eqref{ammp}` (lines 200--202):
  `Papers.arxiv_2607_04084.exists_nonprincipal_norm_iteratedDeriv_LFunction_ge`,
  `Papers.arxiv_2607_04084.exists_nonprincipal_norm_iteratedDeriv_LFunction_ge_threshold`,
  `Papers.arxiv_2607_04084.exists_nonprincipal_norm_LFunction_ge`.
- Lemma 2.1 partial summation `\eqref{lem1-tail}` (lines 246--258):
  `Papers.arxiv_2607_04084.partialSumChar`, `Papers.arxiv_2607_04084.derivWeight`,
  `Papers.arxiv_2607_04084.integrableOn_partialSumChar_mul_deriv_derivWeight`,
  `Papers.arxiv_2607_04084.sum_Icc_logPow_mul_div_cpow_eq_sub_integral`,
  `Papers.arxiv_2607_04084.tail_LFunction_eq_neg_sub_integral_Ioi`,
  `Papers.arxiv_2607_04084.exists_lem1_tail_sign_counterexample`.
- Congruence cancellation in Section 3 (line 363):
  `Papers.arxiv_2607_04084.totient_mul_tsum_congr_mul_eq`,
  `Papers.arxiv_2607_04084.totient_mul_resonatorCoeff_mul_tsum_congr_mul_eq`,
  `Papers.arxiv_2607_04084.exists_congruence_cancellation_counterexample_at_modulus`,
  `Papers.arxiv_2607_04084.exists_congruence_cancellation_counterexample_admissible`.
-/

@[expose] public section

open Complex Filter Finset MeasureTheory DirichletCharacter
open scoped Topology

namespace Papers.arxiv_2607_04084

/-! ### Extreme Values of Derivatives of Dirichlet $L$-Functions -/

private lemma eventually_resonatorCutoff_lt_self (η : ℝ) :
    ∀ᶠ q : ℕ in Filter.atTop, resonatorCutoff η q < q := by
  have hball := (Metric.tendsto_nhds.mp (tendsto_resonatorCutoff_div_id_zero η)) 1 one_pos
  filter_upwards [Filter.eventually_ge_atTop 1, hball] with q hq1 hq
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq1
  rw [Real.dist_eq, sub_zero] at hq
  exact (div_lt_one hq_pos).mp (lt_of_abs_lt hq)

/-- **Extreme values of derivatives of Dirichlet $L$-functions**: for every $\ell \in \mathbb{N}$
and $\sigma \in (1/2, 1)$, there exists $c > 0$ such that for all sufficiently large primes $q$,
there exists a non-principal Dirichlet character $\chi \ne 1 \pmod q$ satisfying
$\exp\bigl(c (\log q)^{1-\sigma} / (\log\log q)^\sigma\bigr) \le \|L^{(\ell)}(\sigma, \chi)\|$. -/
theorem exists_nonprincipal_norm_iteratedDeriv_LFunction_ge (ℓ : ℕ) {σ : ℝ} (hσ₀ : 1 / 2 < σ)
    (hσ₁ : σ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ q : ℕ in Filter.atTop, q.Prime → ∀ [NeZero q],
      ∃ χ : DirichletCharacter ℂ q, χ ≠ 1 ∧
        Real.exp (c * (Real.log q) ^ (1 - σ) / (Real.log (Real.log q)) ^ σ) ≤
          ‖iteratedDeriv ℓ χ.LFunction (σ : ℂ)‖ := by
  let η : ℝ := σ / (4 * Real.log 4)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hσ_pos : 0 < σ := by linarith
  have hη₀ : 0 < η := div_pos hσ_pos (by positivity)
  have hη₁ : η < (2 * Real.log 4)⁻¹ * σ := by
    have hlt : (4 * Real.log 4)⁻¹ < (2 * Real.log 4)⁻¹ :=
      inv_strictAnti₀ (by positivity) (by linarith)
    simpa only [η, div_eq_mul_inv, mul_comm σ] using mul_lt_mul_of_pos_right hlt hσ_pos
  obtain ⟨C, hC, Q₀, _, htrunc_err⟩ :=
    norm_iteratedDeriv_LFunction_sub_truncDerivPoly_le ℓ hσ₀ hσ₁
  have herr_tendsto :
      Filter.Tendsto (fun q : ℕ ↦ C * (q : ℝ) ^ (1 / 2 - σ) * (Real.log q) ^ (ℓ + 1))
        Filter.atTop (𝓝 0) := by
    have hlo :
        Filter.Tendsto
          (fun q : ℕ ↦ C * ((Real.log q) ^ ((ℓ + 1 : ℕ) : ℝ) / (q : ℝ) ^ (σ - 1 / 2)))
          Filter.atTop (𝓝 (C * 0)) :=
      ((isLittleO_log_rpow_rpow_atTop ((ℓ + 1 : ℕ) : ℝ)
        (by linarith : 0 < σ - 1 / 2)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul C
    rw [mul_zero] at hlo
    refine hlo.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with q hq1
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq1
    rw [Real.rpow_natCast, div_eq_mul_inv, ← Real.rpow_neg hq_pos.le]
    ring_nf
  have hev_err1 :
      ∀ᶠ q : ℕ in Filter.atTop, C * (q : ℝ) ^ (1 / 2 - σ) * (Real.log q) ^ (ℓ + 1) ≤ 1 := by
    have hball := (Metric.tendsto_nhds.mp herr_tendsto) 1 one_pos
    refine hball.mono fun q hq ↦ ?_
    rw [Real.dist_eq, sub_zero] at hq
    linarith [(abs_lt.mp hq).2]
  obtain ⟨c₁, hc₁, hev_zeta⟩ := eventually_resonatorZeta_ge_exp hη₀ hσ₀ hσ₁
  let c : ℝ := c₁ / 2
  have hc : 0 < c := half_pos hc₁
  let α : ℝ := (Real.log 2) ^ ℓ / (2 : ℝ) ^ (σ + 1)
  have hα_pos : 0 < α := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  let scale : ℕ → ℝ := fun q ↦ (Real.log q) ^ (1 - σ) / (Real.log (Real.log q)) ^ σ
  have hexp_top : Filter.Tendsto (fun q : ℕ ↦ Real.exp (c * scale q)) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_log_pow_div_log_log_pow_atTop hσ₀ hσ₁).const_mul_atTop hc)
  have hev_exp3 : ∀ᶠ q : ℕ in Filter.atTop, (3 : ℝ) ≤ Real.exp (c * scale q) :=
    hexp_top.eventually_ge_atTop 3
  have hev_exp2 : ∀ᶠ q : ℕ in Filter.atTop, 2 / α ≤ Real.exp (c * scale q) :=
    hexp_top.eventually_ge_atTop (2 / α)
  refine ⟨c, hc, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop Q₀,
    eventually_resonatorCutoff_lt_self η, (tendsto_resonatorCutoff_atTop hη₀).eventually_ge_atTop 2,
    hev_err1, exists_nonprincipal_norm_truncDerivPoly_ge ℓ hσ₀ hσ₁ hη₀ hη₁,
    eventually_resonatorFullSum_sub_one_le_trunc hη₀ hσ₀ hσ₁ ℓ, hev_zeta, hev_exp3, hev_exp2] with
    q hqQ hYq hY2 herr1 hP_ex hQ_tail hzeta hexp3 hexp2 hq_prime _
  obtain ⟨χ, hχ_ne, hP_ge⟩ := hP_ex hq_prime
  have hratio_ge :
      resonatorQ q ℓ σ (resonatorCutoff η q) ≤
        (resonatorS2 q ℓ σ (resonatorCutoff η q)).re / resonatorS1 q (resonatorCutoff η q) :=
    resonatorQ_le_resonatorS2_re_div_resonatorS1 hq_prime ℓ σ hYq
  have heven :
      α * resonatorZeta (resonatorCutoff η q) σ ≤
        ∑' k : ℕ, (Real.log k) ^ ℓ * resonatorCoeff (resonatorCutoff η q) k / (k : ℝ) ^ σ :=
    mul_resonatorZeta_le_resonatorFullSum hY2 hσ_pos ℓ
  have htrunc := htrunc_err q hqQ χ hχ_ne
  have hnorm_L :
      ‖truncDerivPoly ℓ σ χ‖ - 1 ≤ ‖iteratedDeriv ℓ χ.LFunction (σ : ℂ)‖ := by
    have hsub :
        ‖truncDerivPoly ℓ σ χ‖ - ‖(-1 : ℂ) ^ ℓ * iteratedDeriv ℓ χ.LFunction (σ : ℂ)‖ ≤
          ‖(-1 : ℂ) ^ ℓ * iteratedDeriv ℓ χ.LFunction (σ : ℂ) - truncDerivPoly ℓ σ χ‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le (truncDerivPoly ℓ σ χ)
        ((-1 : ℂ) ^ ℓ * iteratedDeriv ℓ χ.LFunction (σ : ℂ))
    have hneg1 : ‖(-1 : ℂ) ^ ℓ * iteratedDeriv ℓ χ.LFunction (σ : ℂ)‖ =
        ‖iteratedDeriv ℓ χ.LFunction (σ : ℂ)‖ := by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    linarith [hsub, hneg1, htrunc, herr1]
  have hα_exp : 2 ≤ α * Real.exp (c * scale q) := (div_le_iff₀' hα_pos).mp hexp2
  have hexp_sq :
      Real.exp (c₁ * scale q) = Real.exp (c * scale q) * Real.exp (c * scale q) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [c, scale]
    ring
  have hQ_ge : α * Real.exp (c₁ * scale q) - 1 ≤ resonatorQ q ℓ σ (resonatorCutoff η q) := by
    rw [resonatorQ_def]
    dsimp only [scale]
    have h1 :
        α * Real.exp (c₁ * (Real.log q) ^ (1 - σ) / (Real.log (Real.log q)) ^ σ) ≤
          α * resonatorZeta (resonatorCutoff η q) σ :=
      mul_le_mul_of_nonneg_left (by simpa only [mul_div_assoc] using hzeta) hα_pos.le
    have h1' : α * Real.exp (c₁ * ((Real.log q) ^ (1 - σ) / (Real.log (Real.log q)) ^ σ)) ≤
        α * resonatorZeta (resonatorCutoff η q) σ := by
      simpa only [mul_div_assoc] using h1
    linarith [h1', heven, hQ_tail]
  have hE_ge : Real.exp (c * scale q) ≤ α * Real.exp (c₁ * scale q) - 3 := by
    rw [hexp_sq]
    have hmul : 2 * Real.exp (c * scale q) ≤
        (α * Real.exp (c * scale q)) * Real.exp (c * scale q) :=
      mul_le_mul_of_nonneg_right hα_exp (Real.exp_pos _).le
    nlinarith
  have hfinal : Real.exp (c * scale q) ≤ ‖iteratedDeriv ℓ χ.LFunction (σ : ℂ)‖ := by
    linarith [hnorm_L, hP_ge, hratio_ge, hQ_ge, hE_ge]
  refine ⟨χ, hχ_ne, ?_⟩
  simpa only [scale, mul_div_assoc] using hfinal

/-- Threshold formulation of
`DirichletCharacter.exists_nonprincipal_norm_iteratedDeriv_LFunction_ge` with an explicit modulus
cutoff `Q`. -/
theorem exists_nonprincipal_norm_iteratedDeriv_LFunction_ge_threshold (ℓ : ℕ) {σ : ℝ}
    (hσ₀ : 1 / 2 < σ) (hσ₁ : σ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → q.Prime → ∀ [NeZero q],
      ∃ χ : DirichletCharacter ℂ q, χ ≠ 1 ∧
        Real.exp (c * (Real.log q) ^ (1 - σ) / (Real.log (Real.log q)) ^ σ) ≤
          ‖iteratedDeriv ℓ χ.LFunction (σ : ℂ)‖ := by
  obtain ⟨c, hc, hev⟩ := exists_nonprincipal_norm_iteratedDeriv_LFunction_ge ℓ hσ₀ hσ₁
  rw [Filter.eventually_atTop] at hev
  exact ⟨c, hc, hev⟩

/-- Specialization $\ell = 0$ of
`DirichletCharacter.exists_nonprincipal_norm_iteratedDeriv_LFunction_ge`, recovering the
Aistleitner--Mahatab--Munsch--Peyrot extreme-value lower bound for $L(\sigma, \chi)$ on
$1/2 < \sigma < 1$. -/
theorem exists_nonprincipal_norm_LFunction_ge {σ : ℝ} (hσ₀ : 1 / 2 < σ) (hσ₁ : σ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ q : ℕ in Filter.atTop, q.Prime → ∀ [NeZero q],
      ∃ χ : DirichletCharacter ℂ q, χ ≠ 1 ∧
        Real.exp (c * (Real.log q) ^ (1 - σ) / (Real.log (Real.log q)) ^ σ) ≤
          ‖χ.LFunction (σ : ℂ)‖ := by
  simpa only [iteratedDeriv_zero] using
    exists_nonprincipal_norm_iteratedDeriv_LFunction_ge 0 hσ₀ hσ₁

/-- Concrete non-vacuity witness instantiating
`DirichletCharacter.exists_nonprincipal_norm_iteratedDeriv_LFunction_ge` at $\ell = 1$ and
$\sigma = 3/4$, producing a prime $q \ge 16$ and a non-principal character $\chi \ne 1 \pmod q$
with $1 < \|L'(3/4, \chi)\|$ above the exponential lower bound. -/
theorem exists_nonprincipal_norm_iteratedDeriv_LFunction_witness :
    ∃ c : ℝ, 0 < c ∧ ∃ q : ℕ, 16 ≤ q ∧ q.Prime ∧ ∃ _ : NeZero q,
      ∃ χ : DirichletCharacter ℂ q, χ ≠ 1 ∧
        Real.exp (c * (Real.log q) ^ (1 - (3 / 4 : ℝ)) / (Real.log (Real.log q)) ^ (3 / 4 : ℝ)) ≤
          ‖iteratedDeriv 1 χ.LFunction ((3 / 4 : ℝ) : ℂ)‖ ∧
        1 < ‖iteratedDeriv 1 χ.LFunction ((3 / 4 : ℝ) : ℂ)‖ := by
  obtain ⟨c, hc, Q, hQ⟩ :=
    exists_nonprincipal_norm_iteratedDeriv_LFunction_ge_threshold 1 (σ := 3 / 4)
      (by norm_num) (by norm_num)
  have hscale :
      Filter.Tendsto
        (fun q : ℕ ↦ c * (Real.log q) ^ (1 - (3 / 4 : ℝ)) / (Real.log (Real.log q)) ^ (3 / 4 : ℝ))
        Filter.atTop Filter.atTop := by
    have hmul :=
      (tendsto_log_pow_div_log_log_pow_atTop (σ := 3 / 4) (by norm_num)
        (by norm_num)).const_mul_atTop hc
    simpa only [mul_div_assoc] using hmul
  obtain ⟨Q₁, hQ₁⟩ := Filter.eventually_atTop.mp (hscale.eventually_ge_atTop 1)
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max 16 (max Q Q₁))
  have hq16 : 16 ≤ q := (le_max_left 16 (max Q Q₁)).trans hq_ge
  have hqQ : Q ≤ q := ((le_max_left Q Q₁).trans (le_max_right 16 (max Q Q₁))).trans hq_ge
  have hqQ₁ : Q₁ ≤ q := ((le_max_right Q Q₁).trans (le_max_right 16 (max Q Q₁))).trans hq_ge
  have hq_ne : NeZero q := ⟨hq_prime.ne_zero⟩
  obtain ⟨χ, hχ_ne, hbound⟩ := hQ q hqQ hq_prime
  have hexp_gt1 :
      1 < Real.exp (c * (Real.log q) ^ (1 - (3 / 4 : ℝ)) /
        (Real.log (Real.log q)) ^ (3 / 4 : ℝ)) :=
    Real.one_lt_exp_iff.mpr (lt_of_lt_of_le zero_lt_one (hQ₁ q hqQ₁))
  exact ⟨c, hc, q, hq16, hq_prime, hq_ne, χ, hχ_ne, hbound, hexp_gt1.trans_le hbound⟩

/-! ### Partial Summation Tail Identity and Disproof of the Sign Typo -/

/-- The partial character sum $A_\chi(t) = \sum_{1 \le n \le t} \chi(n)$. -/
noncomputable def partialSumChar {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, χ n

/-- Definitional unfolding of `DirichletCharacter.partialSumChar`. -/
theorem partialSumChar_def {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) :
    partialSumChar χ t = ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, χ n :=
  rfl

/-- For $t < 1$, `partialSumChar χ t = 0`. -/
@[simp, grind =]
theorem partialSumChar_of_lt_one {q : ℕ} (χ : DirichletCharacter ℂ q) {t : ℝ} (ht : t < 1) :
    partialSumChar χ t = 0 := by
  rw [partialSumChar_def, Nat.floor_eq_zero.mpr ht]
  simp

/-- Evaluation of `partialSumChar χ` at a natural number. -/
@[simp, grind =]
theorem partialSumChar_natCast {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    partialSumChar χ (n : ℝ) = ∑ k ∈ Finset.Icc 1 n, χ k := by
  rw [partialSumChar_def, Nat.floor_natCast]

/-- The logarithmic weight function $f(t) = (\log t)^\ell t^{-\sigma}$ appearing in partial
summation for $L^{(\ell)}(\sigma, \chi)$. -/
noncomputable def derivWeight (ℓ : ℕ) (σ t : ℝ) : ℝ :=
  (Real.log t) ^ ℓ / t ^ σ

/-- Definitional unfolding of `DirichletCharacter.derivWeight`. -/
theorem derivWeight_def (ℓ : ℕ) (σ t : ℝ) :
    derivWeight ℓ σ t = (Real.log t) ^ ℓ / t ^ σ :=
  rfl

private lemma hasDerivAt_derivWeight (ℓ : ℕ) (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (derivWeight ℓ σ)
      (((ℓ : ℝ) * (Real.log t) ^ (ℓ - 1) - σ * (Real.log t) ^ ℓ) / t ^ (σ + 1)) t := by
  have heq : derivWeight ℓ σ =ᶠ[𝓝 t] fun x : ℝ ↦ (Real.log x) ^ ℓ * x ^ (-σ) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
    rw [derivWeight_def, Real.rpow_neg hx.le, div_eq_mul_inv]
  have h1 : HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ ℓ)
      ((ℓ : ℝ) * (Real.log t) ^ (ℓ - 1) * t⁻¹) t :=
    (Real.hasDerivAt_log ht.ne').fun_pow ℓ
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ (-σ)) ((-σ) * t ^ (-σ - 1)) t :=
    Real.hasDerivAt_rpow_const (p := -σ) (Or.inl ht.ne')
  have hmul := (h1.mul h2).congr_of_eventuallyEq heq
  refine hmul.congr_deriv ?_
  have hpow_neg1 : t⁻¹ * t ^ (-σ) = t ^ (-σ - 1) := by
    rw [← Real.rpow_neg_one t, ← Real.rpow_add ht]
    ring_nf
  have hpow_inv : t ^ (-σ - 1) = (t ^ (σ + 1))⁻¹ := by
    rw [show (-σ - 1 : ℝ) = -(σ + 1) by ring, Real.rpow_neg ht.le]
  calc
    (ℓ : ℝ) * (Real.log t) ^ (ℓ - 1) * t⁻¹ * t ^ (-σ) +
        (Real.log t) ^ ℓ * ((-σ) * t ^ (-σ - 1))
      = ((ℓ : ℝ) * (Real.log t) ^ (ℓ - 1) - σ * (Real.log t) ^ ℓ) * t ^ (-σ - 1) := by
          rw [mul_assoc _ t⁻¹ _, hpow_neg1]; ring
    _ = ((ℓ : ℝ) * (Real.log t) ^ (ℓ - 1) - σ * (Real.log t) ^ ℓ) / t ^ (σ + 1) := by
          rw [hpow_inv, div_eq_mul_inv]

private lemma deriv_derivWeight_eq (ℓ : ℕ) (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (derivWeight ℓ σ) t =
      ((ℓ : ℝ) * (Real.log t) ^ (ℓ - 1) - σ * (Real.log t) ^ ℓ) / t ^ (σ + 1) :=
  (hasDerivAt_derivWeight ℓ σ ht).deriv

private lemma continuousOn_deriv_derivWeight (ℓ : ℕ) (σ : ℝ) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (deriv (derivWeight ℓ σ)) (Set.Ici a) := by
  refine ContinuousOn.congr (f := fun t : ℝ ↦
      ((ℓ : ℝ) * (Real.log t) ^ (ℓ - 1) - σ * (Real.log t) ^ ℓ) / t ^ (σ + 1)) ?_
    (fun t ht ↦ deriv_derivWeight_eq ℓ σ (ha.trans_le ht))
  have hlog : ContinuousOn Real.log (Set.Ici a) :=
    Real.continuousOn_log.mono fun t ht ↦ (ha.trans_le ht).ne'
  have hnum : ContinuousOn
      (fun t : ℝ ↦ (ℓ : ℝ) * (Real.log t) ^ (ℓ - 1) - σ * (Real.log t) ^ ℓ) (Set.Ici a) :=
    (continuousOn_const.mul (hlog.pow (ℓ - 1))).sub (continuousOn_const.mul (hlog.pow ℓ))
  have hden : ContinuousOn (fun t : ℝ ↦ t ^ (σ + 1)) (Set.Ici a) := fun t ht ↦
    (Real.continuousAt_rpow_const t (σ + 1) (Or.inl (ha.trans_le ht).ne')).continuousWithinAt
  exact hnum.div hden fun t ht ↦ (Real.rpow_pos_of_pos (ha.trans_le ht) (σ + 1)).ne'

/-- Integrability of the partial-summation tail integrand $A_\chi(t) f'(t)$ on $(q, \infty)$ for
every modulus $q \ge 1$, non-principal character $\chi \ne 1 \pmod q$, $\sigma > 0$, and
$\ell \in \mathbb{N}$. -/
theorem integrableOn_partialSumChar_mul_deriv_derivWeight {q : ℕ} (hq : 1 ≤ q) [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {σ : ℝ} (hσ : 0 < σ) (ℓ : ℕ) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ partialSumChar χ t * ((deriv (derivWeight ℓ σ) t : ℝ) : ℂ))
      (Set.Ioi (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hcont_c :
      ContinuousOn (fun t : ℝ ↦ ((deriv (derivWeight ℓ σ) t : ℝ) : ℂ)) (Set.Ici (q : ℝ)) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_deriv_derivWeight ℓ σ hq_pos)
  have hloc :
      LocallyIntegrableOn
        (fun t : ℝ ↦ ((deriv (derivWeight ℓ σ) t : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, χ n)
        (Set.Ici (q : ℝ)) :=
    locallyIntegrableOn_mul_sum_Icc (fun k ↦ (χ k : ℂ)) (Nat.cast_nonneg q)
      (hcont_c.locallyIntegrableOn measurableSet_Ici)
  have hloc' :
      LocallyIntegrableOn
        (fun t : ℝ ↦ partialSumChar χ t * ((deriv (derivWeight ℓ σ) t : ℝ) : ℂ))
        (Set.Ici (q : ℝ)) := by
    intro x hx
    refine (hloc x hx).congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [partialSumChar_def, mul_comm]
  have hA_bound : ∀ t : ℝ, ‖partialSumChar χ t‖ ≤ 2 * Real.sqrt q * (1 + Real.log q) := fun t ↦ by
    rw [partialSumChar_def, ← Finset.Ico_add_one_right_eq_Icc]
    exact DirichletCharacter.norm_sum_Ico_le_polyaVinogradov hχ 1 (⌊t⌋₊ + 1)
  have hlo1 : Filter.Tendsto (fun t : ℝ ↦ (Real.log t) ^ ((ℓ - 1 : ℕ) : ℝ) / t ^ (σ / 2))
      Filter.atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop ((ℓ - 1 : ℕ) : ℝ) (half_pos hσ)).tendsto_div_nhds_zero
  have hlo2 : Filter.Tendsto (fun t : ℝ ↦ (Real.log t) ^ (ℓ : ℝ) / t ^ (σ / 2))
      Filter.atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop (ℓ : ℝ) (half_pos hσ)).tendsto_div_nhds_zero
  let B : ℝ := 2 * Real.sqrt q * (1 + Real.log q)
  have hB_nn : 0 ≤ B := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq1
    positivity
  have hdom :
      (fun t : ℝ ↦ partialSumChar χ t * ((deriv (derivWeight ℓ σ) t : ℝ) : ℂ)) =O[Filter.atTop]
        fun t : ℝ ↦ t ^ (-1 - σ / 2) := by
    refine Asymptotics.IsBigO.of_bound (B * ((ℓ : ℝ) + σ)) ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
      hlo1.eventually_le_const zero_lt_one, hlo2.eventually_le_const zero_lt_one] with
      t ht1 h1 h2
    have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1
    have hpow1_le : (Real.log t) ^ (ℓ - 1) ≤ t ^ (σ / 2) := by
      rw [← Real.rpow_natCast (Real.log t) (ℓ - 1)]
      exact (div_le_one (Real.rpow_pos_of_pos ht_pos (σ / 2))).mp h1
    have hpow2_le : (Real.log t) ^ ℓ ≤ t ^ (σ / 2) := by
      rw [← Real.rpow_natCast (Real.log t) ℓ]
      exact (div_le_one (Real.rpow_pos_of_pos ht_pos (σ / 2))).mp h2
    have hderiv_le :
        ‖((deriv (derivWeight ℓ σ) t : ℝ) : ℂ)‖ ≤ ((ℓ : ℝ) + σ) * t ^ (-1 - σ / 2) := by
      rw [Complex.norm_real, deriv_derivWeight_eq ℓ σ ht_pos, Real.norm_eq_abs, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos ht_pos (σ + 1))]
      have hnum_le :
          |(ℓ : ℝ) * (Real.log t) ^ (ℓ - 1) - σ * (Real.log t) ^ ℓ| ≤
            ((ℓ : ℝ) + σ) * t ^ (σ / 2) := by
        calc
          |(ℓ : ℝ) * (Real.log t) ^ (ℓ - 1) - σ * (Real.log t) ^ ℓ|
            ≤ |(ℓ : ℝ) * (Real.log t) ^ (ℓ - 1)| + |σ * (Real.log t) ^ ℓ| := abs_sub _ _
          _ = (ℓ : ℝ) * (Real.log t) ^ (ℓ - 1) + σ * (Real.log t) ^ ℓ := by
              rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg ℓ) (pow_nonneg hlog_nn _)),
                abs_of_nonneg (mul_nonneg hσ.le (pow_nonneg hlog_nn _))]
          _ ≤ (ℓ : ℝ) * t ^ (σ / 2) + σ * t ^ (σ / 2) := by gcongr
          _ = ((ℓ : ℝ) + σ) * t ^ (σ / 2) := by ring
      have hdiv_eq : t ^ (σ / 2) / t ^ (σ + 1) = t ^ (-1 - σ / 2) := by
        rw [← Real.rpow_sub ht_pos]
        congr 1
        ring
      calc
        |(ℓ : ℝ) * (Real.log t) ^ (ℓ - 1) - σ * (Real.log t) ^ ℓ| / t ^ (σ + 1)
          ≤ (((ℓ : ℝ) + σ) * t ^ (σ / 2)) / t ^ (σ + 1) :=
            div_le_div_of_nonneg_right hnum_le (Real.rpow_nonneg ht_pos.le _)
        _ = ((ℓ : ℝ) + σ) * (t ^ (σ / 2) / t ^ (σ + 1)) := by ring
        _ = ((ℓ : ℝ) + σ) * t ^ (-1 - σ / 2) := by rw [hdiv_eq]
    have hnorm_rhs : ‖t ^ (-1 - σ / 2)‖ = t ^ (-1 - σ / 2) :=
      Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)
    rw [norm_mul, hnorm_rhs]
    calc
      ‖partialSumChar χ t‖ * ‖((deriv (derivWeight ℓ σ) t : ℝ) : ℂ)‖
        ≤ B * (((ℓ : ℝ) + σ) * t ^ (-1 - σ / 2)) :=
          mul_le_mul (hA_bound t) hderiv_le (norm_nonneg _) hB_nn
      _ = B * ((ℓ : ℝ) + σ) * t ^ (-1 - σ / 2) := by ring
  have hint_atTop : IntegrableAtFilter (fun t : ℝ ↦ t ^ (-1 - σ / 2)) Filter.atTop := by
    rw [integrableAtFilter_atTop_iff]
    refine ⟨1, (integrableOn_Ici_iff_integrableOn_Ioi).mpr ?_⟩
    exact integrableOn_Ioi_rpow_of_lt (by linarith : -1 - σ / 2 < -1) zero_lt_one
  exact (integrableOn_Ici_iff_integrableOn_Ioi).mp
    (hloc'.integrableOn_of_isBigO_atTop hdom hint_atTop)

/-- Finite partial-summation identity on $[q + 1, N]$ ($1 \le q \le N$) for logarithmic Dirichlet
polynomials:
$\sum_{n=q+1}^N (\log n)^\ell \chi(n) n^{-\sigma} = A_\chi(N) f(N) - A_\chi(q) f(q) -
\int_{(q, N]} A_\chi(t) f'(t)\,\mathrm{d}t$. -/
theorem sum_Icc_logPow_mul_div_cpow_eq_sub_integral {q N : ℕ} (hq : 1 ≤ q) (hqN : q ≤ N)
    (χ : DirichletCharacter ℂ q) (σ : ℝ) (ℓ : ℕ) :
    (∑ n ∈ Finset.Icc (q + 1) N, (Real.log n : ℂ) ^ ℓ * χ n / (n : ℂ) ^ (σ : ℂ)) =
      partialSumChar χ N * (derivWeight ℓ σ N : ℂ) -
        partialSumChar χ q * (derivWeight ℓ σ q : ℂ) -
        ∫ t in Set.Ioc (q : ℝ) N,
          partialSumChar χ t * ((deriv (derivWeight ℓ σ) t : ℝ) : ℂ) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let c : ℕ → ℂ := fun k ↦ if k = 0 then 0 else χ k
  let f : ℝ → ℂ := fun t ↦ (derivWeight ℓ σ t : ℂ)
  have hf_diff : ∀ t ∈ Set.Icc (q : ℝ) N, DifferentiableAt ℝ f t := fun t ht ↦
    (hasDerivAt_derivWeight ℓ σ (hq_pos.trans_le ht.1)).ofReal_comp.differentiableAt
  have hderiv_f :
      ∀ t ∈ Set.Icc (q : ℝ) N, deriv f t = ((deriv (derivWeight ℓ σ) t : ℝ) : ℂ) := by
    intro t ht
    have ht_pos : 0 < t := hq_pos.trans_le ht.1
    rw [((hasDerivAt_derivWeight ℓ σ ht_pos).ofReal_comp).deriv, deriv_derivWeight_eq ℓ σ ht_pos]
  have hf_int : IntegrableOn (deriv f) (Set.Icc (q : ℝ) N) := by
    have hcont :
        ContinuousOn (fun t : ℝ ↦ ((deriv (derivWeight ℓ σ) t : ℝ) : ℂ)) (Set.Icc (q : ℝ) N) :=
      (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_deriv_derivWeight ℓ σ hq_pos)).mono Set.Icc_subset_Ici_self
    exact (hcont.congr fun t ht ↦ hderiv_f t ht).integrableOn_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul' c hqN hf_diff hf_int
  have hsum_Icc : ∀ m : ℕ, ∑ k ∈ Finset.Icc 0 m, c k = partialSumChar χ m := by
    intro m
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le m), Finset.sum_cons,
      ← Finset.Icc_add_one_left_eq_Ioc, zero_add, partialSumChar_natCast]
    simp only [c, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    simp [hk0]
  have hlhs_eq :
      (∑ n ∈ Finset.Icc (q + 1) N, (Real.log n : ℂ) ^ ℓ * χ n / (n : ℂ) ^ (σ : ℂ)) =
        ∑ k ∈ Finset.Ioc q N, f k * c k := by
    rw [Finset.Icc_add_one_left_eq_Ioc]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_mem := Finset.mem_Ioc.mp hn
    have hn1 : 1 ≤ n := by omega
    have hn0 : n ≠ 0 := by omega
    have hcpow : (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    simp only [f, c, hn0, ↓reduceIte, derivWeight_def, Complex.ofReal_div, Complex.ofReal_pow,
      hcpow]
    ring
  have hint_eq :
      (∫ t in Set.Ioc (q : ℝ) N, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) =
        ∫ t in Set.Ioc (q : ℝ) N, partialSumChar χ t * ((deriv (derivWeight ℓ σ) t : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [hderiv_f t (Set.Ioc_subset_Icc_self ht), hsum_Icc ⌊t⌋₊, partialSumChar_natCast,
      mul_comm, partialSumChar_def]
  rw [hlhs_eq, habel, hsum_Icc N, hsum_Icc q, hint_eq]
  dsimp only [f]
  ring_nf

/-- **Sharp partial-summation tail identity for $L^{(\ell)}(\sigma, \chi)$**: for $q \ge 1$,
$\chi \ne 1 \pmod q$, $\sigma > 0$, and $\ell \in \mathbb{N}$,
$(-1)^\ell L^{(\ell)}(\sigma, \chi) - P_\ell(\chi) = -A_\chi(q) f(q) -
\int_q^\infty A_\chi(t) f'(t)\,\mathrm{d}t$. -/
theorem tail_LFunction_eq_neg_sub_integral_Ioi {q : ℕ} (hq : 1 ≤ q) [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {σ : ℝ} (hσ : 0 < σ) (ℓ : ℕ) :
    (-1 : ℂ) ^ ℓ * iteratedDeriv ℓ χ.LFunction (σ : ℂ) - truncDerivPoly ℓ σ χ =
      -partialSumChar χ q * (derivWeight ℓ σ q : ℂ) -
        ∫ t in Set.Ioi (q : ℝ),
          partialSumChar χ t * ((deriv (derivWeight ℓ σ) t : ℝ) : ℂ) := by
  have hlim_lhs :
      Filter.Tendsto
        (fun N : ℕ ↦
          (∑ n ∈ Finset.Icc 1 N, (Real.log n : ℂ) ^ ℓ * χ n / (n : ℂ) ^ (σ : ℂ)) -
            truncDerivPoly ℓ σ χ)
        Filter.atTop
        (𝓝 ((-1 : ℂ) ^ ℓ * iteratedDeriv ℓ χ.LFunction (σ : ℂ) - truncDerivPoly ℓ σ χ)) :=
    (DirichletCharacter.tendsto_sum_Icc_logPow_mul_div_cpow_eq_iteratedDeriv_LFunction
      hχ ℓ (s := (σ : ℂ)) (by simpa using hσ)).sub_const (truncDerivPoly ℓ σ χ)
  have hlim_bd :
      Filter.Tendsto (fun N : ℕ ↦ partialSumChar χ N * (derivWeight ℓ σ N : ℂ))
        Filter.atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let B : ℝ := 2 * Real.sqrt q * (1 + Real.log q)
    have hB_nn : 0 ≤ B := by
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
      have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq1
      positivity
    have hlo :
        Filter.Tendsto (fun N : ℕ ↦ B * ((Real.log N) ^ (ℓ : ℝ) / (N : ℝ) ^ σ))
          Filter.atTop (𝓝 (B * 0)) :=
      ((isLittleO_log_rpow_rpow_atTop (ℓ : ℝ) hσ).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul B
    rw [mul_zero] at hlo
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlo
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hlog_nn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
    have hA_le : ‖partialSumChar χ N‖ ≤ B := by
      rw [partialSumChar_def, ← Finset.Ico_add_one_right_eq_Icc]
      exact DirichletCharacter.norm_sum_Ico_le_polyaVinogradov hχ 1 (⌊(N : ℝ)⌋₊ + 1)
    have hw_norm : ‖(derivWeight ℓ σ N : ℂ)‖ = (Real.log N) ^ (ℓ : ℝ) / (N : ℝ) ^ σ := by
      rw [Complex.norm_real, derivWeight_def, Real.norm_of_nonneg
        (div_nonneg (pow_nonneg hlog_nn ℓ) (Real.rpow_nonneg hN_pos.le σ)), Real.rpow_natCast]
    rw [norm_mul, hw_norm]
    exact mul_le_mul_of_nonneg_right hA_le
      (div_nonneg (Real.rpow_nonneg hlog_nn _) (Real.rpow_nonneg hN_pos.le σ))
  have hlim_int :
      Filter.Tendsto
        (fun N : ℕ ↦
          ∫ t in Set.Ioc (q : ℝ) N,
            partialSumChar χ t * ((deriv (derivWeight ℓ σ) t : ℝ) : ℂ))
        Filter.atTop
        (𝓝 (∫ t in Set.Ioi (q : ℝ),
          partialSumChar χ t * ((deriv (derivWeight ℓ σ) t : ℝ) : ℂ))) := by
    have hIoi := intervalIntegral_tendsto_integral_Ioi (q : ℝ)
      (integrableOn_partialSumChar_mul_deriv_derivWeight hq hχ hσ ℓ) tendsto_natCast_atTop_atTop
    refine hIoi.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop q] with N hqN
    exact intervalIntegral.integral_of_le (Nat.cast_le.mpr hqN)
  have hlim_rhs :
      Filter.Tendsto
        (fun N : ℕ ↦
          partialSumChar χ N * (derivWeight ℓ σ N : ℂ) -
            partialSumChar χ q * (derivWeight ℓ σ q : ℂ) -
            ∫ t in Set.Ioc (q : ℝ) N,
              partialSumChar χ t * ((deriv (derivWeight ℓ σ) t : ℝ) : ℂ))
        Filter.atTop
        (𝓝 (0 - partialSumChar χ q * (derivWeight ℓ σ q : ℂ) -
          ∫ t in Set.Ioi (q : ℝ),
            partialSumChar χ t * ((deriv (derivWeight ℓ σ) t : ℝ) : ℂ))) :=
    (hlim_bd.sub_const _).sub hlim_int
  have hev_eq :
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N, (Real.log n : ℂ) ^ ℓ * χ n / (n : ℂ) ^ (σ : ℂ)) -
          truncDerivPoly ℓ σ χ) =ᶠ[Filter.atTop]
        fun N : ℕ ↦
          partialSumChar χ N * (derivWeight ℓ σ N : ℂ) -
            partialSumChar χ q * (derivWeight ℓ σ q : ℂ) -
            ∫ t in Set.Ioc (q : ℝ) N,
              partialSumChar χ t * ((deriv (derivWeight ℓ σ) t : ℝ) : ℂ) := by
    filter_upwards [Filter.eventually_ge_atTop q] with N hqN
    have hsplit :
        (∑ n ∈ Finset.Icc 1 N, (Real.log n : ℂ) ^ ℓ * χ n / (n : ℂ) ^ (σ : ℂ)) -
          truncDerivPoly ℓ σ χ =
          ∑ n ∈ Finset.Icc (q + 1) N, (Real.log n : ℂ) ^ ℓ * χ n / (n : ℂ) ^ (σ : ℂ) := by
      rw [truncDerivPoly_def]
      have hIcc : Finset.Icc 1 N = Finset.Icc 1 q ∪ Finset.Icc (q + 1) N := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisj : Disjoint (Finset.Icc 1 q) (Finset.Icc (q + 1) N) := by
        rw [Finset.disjoint_left]
        intro n hn1 hn2
        simp only [Finset.mem_Icc] at hn1 hn2
        omega
      rw [hIcc, Finset.sum_union hdisj, add_sub_cancel_left]
    rw [hsplit]
    exact sum_Icc_logPow_mul_div_cpow_eq_sub_integral hq hqN χ σ ℓ
  have heq := tendsto_nhds_unique (hlim_lhs.congr' hev_eq) hlim_rhs
  simpa only [zero_sub, neg_mul] using heq

private lemma changeLevel_pow_three_apply {k : ℕ} (hk : 1 ≤ k) (χ₃ : DirichletCharacter ℂ 3)
    (n : ℕ) : changeLevel (dvd_pow_self 3 (by omega : k ≠ 0)) χ₃ n = χ₃ n := by
  let q : ℕ := 3 ^ k
  have hdvd : 3 ∣ q := dvd_pow_self 3 (by omega : k ≠ 0)
  by_cases hcop : Nat.Coprime n 3
  · have hcopq : IsCoprime (n : ℤ) (q : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (hcop.pow_right k)
    simpa only [Int.cast_natCast] using changeLevel_eq_cast_of_dvd' χ₃ hdvd hcopq
  · have hncop3 : ¬ IsCoprime (n : ℤ) (3 : ℤ) := by
      rwa [← Nat.isCoprime_iff_coprime] at hcop
    have hncopq : ¬ IsCoprime (n : ℤ) (q : ℤ) := fun h ↦
      hncop3 (h.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.mpr hdvd))
    have hL : (changeLevel hdvd χ₃) n = 0 := by
      simpa only [Int.cast_natCast] using
        (DirichletCharacter.apply_eq_zero_iff (changeLevel hdvd χ₃) n).mpr hncopq
    have hR : χ₃ n = 0 := by
      simpa only [Int.cast_natCast] using (DirichletCharacter.apply_eq_zero_iff χ₃ n).mpr hncop3
    rw [hL, hR]

private lemma sum_Icc_modThree_char {q : ℕ} (χ : DirichletCharacter ℂ q)
    (χ₃ : DirichletCharacter ℂ 3) (h2 : χ₃ (2 : ZMod 3) = -1)
    (hχ : ∀ n : ℕ, χ n = χ₃ n) (m : ℕ) :
    ∑ n ∈ Finset.Icc 1 m, χ n = if m % 3 = 1 then (1 : ℂ) else 0 := by
  have hval : ∀ n : ℕ, χ n = if n % 3 = 1 then (1 : ℂ) else if n % 3 = 2 then -1 else 0 := by
    intro n
    rw [hχ n, ← ZMod.natCast_mod n 3]
    have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with hm | hm | hm
    · simp only [hm]
      have h0 : ¬ IsCoprime (0 : ℤ) (3 : ℤ) := by
        intro ⟨u, v, huv⟩
        have h3 : (3 : ℤ) ∣ 1 := ⟨v, by linarith⟩
        omega
      have hz : χ₃ 0 = 0 := by
        simpa only [Int.cast_zero] using (DirichletCharacter.apply_eq_zero_iff χ₃ 0).mpr h0
      simp [hz]
    · simp [hm]
    · simp [hm, h2]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih, hval (m + 1)]
    have hlt : m % 3 < 3 := Nat.mod_lt m (by decide)
    rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with hm | hm | hm
    · have hm1 : (m + 1) % 3 = 1 := by omega
      simp [hm, hm1]
    · have hm1 : (m + 1) % 3 = 2 := by omega
      simp [hm, hm1]
    · have hm1 : (m + 1) % 3 = 0 := by omega
      simp [hm, hm1]

private lemma deriv_derivWeight_one_three_quarters_neg {t : ℝ} (ht : 9 ≤ t) :
    deriv (derivWeight 1 (3 / 4)) t < 0 := by
  have ht_pos : 0 < t := by linarith
  have hexp_lt : Real.exp (4 / 3) < 9 := by
    have hexp1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    have hpow3 : (Real.exp (4 / 3)) ^ 3 < (9 : ℝ) ^ 3 := by
      rw [← Real.exp_nat_mul]
      have harg : (3 : ℕ) * (4 / 3 : ℝ) = 4 := by norm_num
      rw [harg]
      have hexp4 : Real.exp 4 = (Real.exp 1) ^ 4 := by simp [← Real.exp_nat_mul]
      rw [hexp4]
      calc
        (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 :=
          pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
        _ < (9 : ℝ) ^ 3 := by norm_num
    exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) hpow3
  have hlog_gt : 4 / 3 < Real.log t := by
    calc
      (4 / 3 : ℝ) = Real.log (Real.exp (4 / 3)) := (Real.log_exp (4 / 3)).symm
      _ < Real.log t := Real.log_lt_log (Real.exp_pos _) (hexp_lt.trans_le ht)
  rw [deriv_derivWeight_eq 1 (3 / 4) ht_pos]
  have hnum : (1 : ℕ) * (Real.log t) ^ (1 - 1) - (3 / 4 : ℝ) * (Real.log t) ^ 1 < 0 := by
    simp only [Nat.cast_one, one_mul, Nat.sub_self, pow_zero, pow_one]
    linarith
  exact div_neg_of_neg_of_pos hnum (Real.rpow_pos_of_pos ht_pos _)

private lemma integral_Ioi_modThree_deriv_derivWeight_neg {q : ℕ} (hq9 : 9 ≤ q) (hq_mod : q % 3 = 0)
    (hint_g : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ (if ⌊t⌋₊ % 3 = 1 then (1 : ℝ) else 0) * deriv (derivWeight 1 (3 / 4)) t)
      (Set.Ioi (q : ℝ))) :
    (∫ t in Set.Ioi (q : ℝ),
        (if ⌊t⌋₊ % 3 = 1 then (1 : ℝ) else 0) * deriv (derivWeight 1 (3 / 4)) t) < 0 := by
  let g : ℝ → ℝ := fun t ↦
    (if ⌊t⌋₊ % 3 = 1 then (1 : ℝ) else 0) * deriv (derivWeight 1 (3 / 4)) t
  have hg_nonpos : ∀ t ∈ Set.Ioi (q : ℝ), g t ≤ 0 := by
    intro t ht
    have h9 : (9 : ℝ) ≤ t := by
      have hq9_r : (9 : ℝ) ≤ q := by exact_mod_cast hq9
      exact hq9_r.trans (Set.mem_Ioi.mp ht).le
    have hd_neg : deriv (derivWeight 1 (3 / 4)) t < 0 :=
      deriv_derivWeight_one_three_quarters_neg h9
    dsimp only [g]
    split_ifs
    · linarith
    · simp
  have hIoo_sub :
      Set.Ioo ((q + 1 : ℕ) : ℝ) ((q + 2 : ℕ) : ℝ) ⊆ Set.Ioi (q : ℝ) := by
    intro t ht
    rw [Set.mem_Ioo] at ht
    rw [Set.mem_Ioi]
    have hq_le : (q : ℝ) < ((q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self q
    exact hq_le.trans ht.1
  have hmono_neg :
      (∫ t in Set.Ioo ((q + 1 : ℕ) : ℝ) ((q + 2 : ℕ) : ℝ), (-g t)) ≤
        ∫ t in Set.Ioi (q : ℝ), (-g t) := by
    refine setIntegral_mono_set hint_g.neg ?_ hIoo_sub.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact neg_nonneg.mpr (hg_nonpos t ht)
  have hI_le :
      (∫ t in Set.Ioi (q : ℝ), g t) ≤
        ∫ t in Set.Ioo ((q + 1 : ℕ) : ℝ) ((q + 2 : ℕ) : ℝ), g t := by
    rw [integral_neg, integral_neg] at hmono_neg
    linarith
  have ha_pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos q)
  have hle : ((q + 1 : ℕ) : ℝ) ≤ ((q + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (q + 1)
  have hlt : ((q + 1 : ℕ) : ℝ) < ((q + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self (q + 1)
  have hderiv_all :
      ∀ t ∈ Set.Icc ((q + 1 : ℕ) : ℝ) ((q + 2 : ℕ) : ℝ),
        HasDerivAt (derivWeight 1 (3 / 4)) (deriv (derivWeight 1 (3 / 4)) t) t := by
    intro t ht
    have ht_pos : 0 < t := ha_pos.trans_le ht.1
    rw [deriv_derivWeight_eq 1 (3 / 4) ht_pos]
    exact hasDerivAt_derivWeight 1 (3 / 4) ht_pos
  have hIoo_val :
      (∫ t in Set.Ioo ((q + 1 : ℕ) : ℝ) ((q + 2 : ℕ) : ℝ), g t) =
        derivWeight 1 (3 / 4) ((q + 2 : ℕ) : ℝ) - derivWeight 1 (3 / 4) ((q + 1 : ℕ) : ℝ) := by
    have hcongr_ae :
        ∫ t in Set.Ioo ((q + 1 : ℕ) : ℝ) ((q + 2 : ℕ) : ℝ), g t =
          ∫ t in Set.Ioo ((q + 1 : ℕ) : ℝ) ((q + 2 : ℕ) : ℝ), deriv (derivWeight 1 (3 / 4)) t := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [Set.mem_Ioo] at ht
      have ht_nn : 0 ≤ t := (Nat.cast_nonneg (q + 1)).trans ht.1.le
      have hfl : ⌊t⌋₊ = q + 1 := (Nat.floor_eq_iff ht_nn).mpr ⟨ht.1.le, by
        push_cast at *
        linarith [ht.2]⟩
      have hmod1 : ⌊t⌋₊ % 3 = 1 := by omega
      dsimp only [g]
      simp [hmod1]
    have hcont_deriv :
        ContinuousOn (deriv (derivWeight 1 (3 / 4)))
          (Set.uIcc ((q + 1 : ℕ) : ℝ) ((q + 2 : ℕ) : ℝ)) := by
      rw [Set.uIcc_of_le hle]
      exact (continuousOn_deriv_derivWeight 1 (3 / 4) ha_pos).mono fun t ht ↦ ht.1
    rw [hcongr_ae, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hle]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hderiv_all t (Set.uIcc_of_le hle ▸ ht)) hcont_deriv.intervalIntegrable
  have hsub_neg :
      derivWeight 1 (3 / 4) ((q + 2 : ℕ) : ℝ) - derivWeight 1 (3 / 4) ((q + 1 : ℕ) : ℝ) < 0 := by
    have hcont_w :
        ContinuousOn (derivWeight 1 (3 / 4)) (Set.Icc ((q + 1 : ℕ) : ℝ) ((q + 2 : ℕ) : ℝ)) :=
      fun t ht ↦
        (hasDerivAt_derivWeight 1 (3 / 4) (ha_pos.trans_le ht.1)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (derivWeight 1 (3 / 4))
      (deriv (derivWeight 1 (3 / 4))) hlt hcont_w
      (fun t ht ↦ hderiv_all t (Set.Ioo_subset_Icc_self ht))
    have hdiff1 : ((q + 2 : ℕ) : ℝ) - ((q + 1 : ℕ) : ℝ) = 1 := by
      push_cast
      ring
    rw [hdiff1, div_one] at hslope
    rw [← hslope]
    have hc9 : (9 : ℝ) ≤ c := by
      have hq9_r : (9 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 9 ≤ q + 1)
      exact hq9_r.trans hc.1.le
    exact deriv_derivWeight_one_three_quarters_neg hc9
  exact hI_le.trans_lt (hIoo_val ▸ hsub_neg)

/-- **Disproof of the positive-integral tail sign**: for every $Q \in \mathbb{N}$, there exist a
modulus $q \ge Q$ and a non-principal character $\chi \ne 1 \pmod q$ such that the partial-summation
formula with $+ \int_q^\infty A_\chi(t) f'(t)\,\mathrm{d}t$ fails at $\ell = 1$, $\sigma = 3/4$. -/
theorem exists_lem1_tail_sign_counterexample :
    ∀ Q : ℕ, ∃ q : ℕ, Q ≤ q ∧ ∃ _ : NeZero q, ∃ χ : DirichletCharacter ℂ q, χ ≠ 1 ∧
      (-1 : ℂ) ^ 1 * iteratedDeriv 1 χ.LFunction ((3 / 4 : ℝ) : ℂ) -
          truncDerivPoly 1 (3 / 4) χ ≠
        -partialSumChar χ q * (derivWeight 1 (3 / 4) q : ℂ) +
          ∫ t in Set.Ioi (q : ℝ),
            partialSumChar χ t * ((deriv (derivWeight 1 (3 / 4)) t : ℝ) : ℂ) := by
  intro Q
  let k : ℕ := max 2 Q
  let q : ℕ := 3 ^ k
  have hk2 : 2 ≤ k := le_max_left 2 Q
  have hq9 : 9 ≤ q := by
    calc
      9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
  have hqQ : Q ≤ q := (le_max_right 2 Q).trans (Nat.lt_pow_self (by norm_num : 1 < 3)).le
  have hq_ne : NeZero q := ⟨by omega⟩
  let _ := hq_ne
  have hdvd : 3 ∣ q := dvd_pow_self 3 (by omega : k ≠ 0)
  obtain ⟨χ₃, hχ₃_ne2⟩ :=
    exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ (n := 3) (a := (2 : ZMod 3)) (by decide)
  have hχ₃_ne1 : χ₃ ≠ 1 := by
    intro h1
    rw [h1, MulChar.one_apply (by decide : IsUnit (2 : ZMod 3))] at hχ₃_ne2
    exact hχ₃_ne2 rfl
  have hχ₃_sq : χ₃ (2 : ZMod 3) * χ₃ (2 : ZMod 3) = 1 := by
    rw [← map_mul, show (2 : ZMod 3) * 2 = 1 by decide, map_one]
  have hχ₃_2 : χ₃ (2 : ZMod 3) = -1 := by
    have hfac : (χ₃ (2 : ZMod 3) - 1) * (χ₃ (2 : ZMod 3) + 1) = 0 := by
      linear_combination hχ₃_sq
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd (sub_eq_zero.mp h) hχ₃_ne2
    · exact eq_neg_of_add_eq_zero_left h
  let χ : DirichletCharacter ℂ q := changeLevel hdvd χ₃
  have hχ_ne : χ ≠ 1 :=
    (changeLevel_eq_one_iff (m := q) hdvd).not.mpr hχ₃_ne1
  have hχ_eq : ∀ n : ℕ, χ n = χ₃ n :=
    changeLevel_pow_three_apply (by omega : 1 ≤ k) χ₃
  have hA_eq : ∀ t : ℝ, partialSumChar χ t = if ⌊t⌋₊ % 3 = 1 then (1 : ℂ) else 0 := fun t ↦ by
    rw [partialSumChar_def]
    exact sum_Icc_modThree_char χ χ₃ hχ₃_2 hχ_eq ⌊t⌋₊
  have hq_mod : q % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hAq : partialSumChar χ q = 0 := by
    rw [hA_eq, Nat.floor_natCast, hq_mod]
    simp
  let g : ℝ → ℝ := fun t ↦
    (if ⌊t⌋₊ % 3 = 1 then (1 : ℝ) else 0) * deriv (derivWeight 1 (3 / 4)) t
  have hint_c :
      MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ partialSumChar χ t * ((deriv (derivWeight 1 (3 / 4)) t : ℝ) : ℂ))
        (Set.Ioi (q : ℝ)) :=
    integrableOn_partialSumChar_mul_deriv_derivWeight (by omega : 1 ≤ q) hχ_ne (by norm_num) 1
  have hg_eq :
      ∀ t : ℝ,
        partialSumChar χ t * ((deriv (derivWeight 1 (3 / 4)) t : ℝ) : ℂ) = (g t : ℂ) := by
    intro t
    rw [hA_eq t]
    dsimp only [g]
    split_ifs <;> simp
  have hint_g : MeasureTheory.IntegrableOn g (Set.Ioi (q : ℝ)) := by
    have hre :
        (fun t : ℝ ↦
            (partialSumChar χ t * ((deriv (derivWeight 1 (3 / 4)) t : ℝ) : ℂ)).re) = g := by
      ext t
      rw [hg_eq t, Complex.ofReal_re]
    rw [← hre]
    exact Complex.reCLM.integrable_comp hint_c
  have hI_neg : (∫ t in Set.Ioi (q : ℝ), g t) < 0 :=
    integral_Ioi_modThree_deriv_derivWeight_neg hq9 hq_mod hint_g
  have htail := tail_LFunction_eq_neg_sub_integral_Ioi (by omega : 1 ≤ q) hχ_ne
    (by norm_num : (0 : ℝ) < 3 / 4) 1
  have hI_c :
      (∫ t in Set.Ioi (q : ℝ),
          partialSumChar χ t * ((deriv (derivWeight 1 (3 / 4)) t : ℝ) : ℂ)) =
        ((∫ t in Set.Ioi (q : ℝ), g t : ℝ) : ℂ) := by
    simp_rw [hg_eq]
    exact integral_ofReal
  refine ⟨q, hqQ, hq_ne, χ, hχ_ne, ?_⟩
  intro heq
  rw [htail, hAq, neg_zero, zero_mul, zero_sub, zero_add, hI_c] at heq
  have hre := congrArg Complex.re heq
  simp only [Complex.neg_re, Complex.ofReal_re] at hre
  linarith

/-! ### Congruence Cancellation Repair and Disproof at $k = q$ -/

/-- **Repaired congruence cancellation (`1 \le k < q`)**: for a prime $q$ and $1 \le k < q$,
multiplying by $k$ is invertible modulo $q$, so
$\varphi(q) \sum_{mk \equiv nk \pmod q} r(m) r(n) =
\varphi(q) \sum_{m \equiv n \pmod q} r(m) r(n)$. -/
theorem totient_mul_tsum_congr_mul_eq {q : ℕ} (hq : q.Prime) {Y : ℝ} {k : ℕ}
    (hk1 : 1 ≤ k) (hkq : k < q) :
    (q.totient : ℝ) *
        ∑' p : ℕ × ℕ,
          (if ((p.1 * k : ℕ) : ZMod q) = ((p.2 * k : ℕ) : ZMod q) then
            resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0) =
      (q.totient : ℝ) *
        ∑' p : ℕ × ℕ,
          (if (p.1 : ZMod q) = (p.2 : ZMod q) then
            resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0) := by
  classical
  have hk_unit : IsUnit (k : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm, hq.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt hk1 hkq
  congr 1
  refine tsum_congr fun p ↦ ?_
  have hiff :
      ((p.1 * k : ℕ) : ZMod q) = ((p.2 * k : ℕ) : ZMod q) ↔
        (p.1 : ZMod q) = (p.2 : ZMod q) := by
    simp only [Nat.cast_mul]
    exact hk_unit.mul_left_inj
  simp only [hiff]

/-- **Weighted congruence cancellation (`1 \le k \le q`)**: for a prime $q > Y$, multiplying by
$r(k)$ restores the congruence-cancellation identity for every $1 \le k \le q$, because
$r(q) = 0$. -/
theorem totient_mul_resonatorCoeff_mul_tsum_congr_mul_eq {q : ℕ} (hq : q.Prime) {Y : ℝ}
    (hYq : Y < q) {k : ℕ} (hk1 : 1 ≤ k) (hkq : k ≤ q) :
    (q.totient : ℝ) * resonatorCoeff Y k *
        ∑' p : ℕ × ℕ,
          (if ((p.1 * k : ℕ) : ZMod q) = ((p.2 * k : ℕ) : ZMod q) then
            resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0) =
      (q.totient : ℝ) * resonatorCoeff Y k *
        ∑' p : ℕ × ℕ,
          (if (p.1 : ZMod q) = (p.2 : ZMod q) then
            resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0) := by
  rcases eq_or_lt_of_le hkq with rfl | hlt
  · rw [resonatorCoeff_prime_of_gt hq hYq, mul_zero, zero_mul, zero_mul]
  · have h := totient_mul_tsum_congr_mul_eq (Y := Y) hq hk1 hlt
    calc
      (q.totient : ℝ) * resonatorCoeff Y k *
          ∑' p : ℕ × ℕ,
            (if ((p.1 * k : ℕ) : ZMod q) = ((p.2 * k : ℕ) : ZMod q) then
              resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0)
        = resonatorCoeff Y k *
            ((q.totient : ℝ) *
              ∑' p : ℕ × ℕ,
                (if ((p.1 * k : ℕ) : ZMod q) = ((p.2 * k : ℕ) : ZMod q) then
                  resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0)) := by ring
      _ = resonatorCoeff Y k *
            ((q.totient : ℝ) *
              ∑' p : ℕ × ℕ,
                (if (p.1 : ZMod q) = (p.2 : ZMod q) then
                  resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0)) := by rw [h]
      _ = (q.totient : ℝ) * resonatorCoeff Y k *
            ∑' p : ℕ × ℕ,
              (if (p.1 : ZMod q) = (p.2 : ZMod q) then
                resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0) := by ring

/-- **Disproof of unmultiplied congruence cancellation at $k = q$**: for every $\eta > 0$ and
threshold $Q$, there exists a prime $q \ge Q$ with $2 \le Y < q$ ($Y = \eta \log q \log\log q$) at
which the unmultiplied congruence-cancellation identity fails at $k = q$ because $(m, n) = (1, 2)$
contributes $1/2 > 0$ to the left-hand sum and $0$ to the right-hand sum. -/
theorem exists_congruence_cancellation_counterexample_at_modulus {η : ℝ} (hη₀ : 0 < η) :
    ∀ Q : ℕ, ∃ q : ℕ, Q ≤ q ∧ q.Prime ∧
      let Y := resonatorCutoff η q
      2 ≤ Y ∧ Y < q ∧
        (q.totient : ℝ) *
            ∑' p : ℕ × ℕ,
              (if ((p.1 * q : ℕ) : ZMod q) = ((p.2 * q : ℕ) : ZMod q) then
                resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0) ≠
          (q.totient : ℝ) *
            ∑' p : ℕ × ℕ,
              (if (p.1 : ZMod q) = (p.2 : ZMod q) then
                resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0) := by
  classical
  have hlt_cut := eventually_resonatorCutoff_lt_self η
  have hge2 := (tendsto_resonatorCutoff_atTop hη₀).eventually_ge_atTop 2
  obtain ⟨Q₀, hQ₀⟩ := Filter.eventually_atTop.mp (hlt_cut.and hge2)
  intro Q
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max Q Q₀)
  have hqQ : Q ≤ q := (le_max_left Q Q₀).trans hq_ge
  have hqQ₀ : Q₀ ≤ q := (le_max_right Q Q₀).trans hq_ge
  obtain ⟨hYq, hY2⟩ := hQ₀ q hqQ₀
  let Y : ℝ := resonatorCutoff η q
  refine ⟨q, hqQ, hq_prime, hY2, hYq, ?_⟩
  have h_all :
      Summable (fun p : ℕ × ℕ ↦ resonatorCoeff Y p.1 * resonatorCoeff Y p.2) := by
    have hs0 : Summable (resonatorCoeff Y) := by
      simpa only [Real.rpow_zero, div_one] using summable_resonatorCoeff_div_rpow Y le_rfl
    exact hs0.mul_of_nonneg hs0 (resonatorCoeff_nonneg Y) (resonatorCoeff_nonneg Y)
  let f : ℕ × ℕ → ℝ := fun p ↦
    if (p.1 : ZMod q) = (p.2 : ZMod q) then resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0
  let g : ℕ × ℕ → ℝ := fun p ↦
    if ((p.1 * q : ℕ) : ZMod q) = ((p.2 * q : ℕ) : ZMod q) then
      resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0
  have hg_eq : g = fun p : ℕ × ℕ ↦ resonatorCoeff Y p.1 * resonatorCoeff Y p.2 := by
    ext p
    simp only [g, Nat.cast_mul, ZMod.natCast_self, mul_zero, ↓reduceIte]
  have hf_sum : Summable f := by
    refine h_all.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_)
    · dsimp only [f]
      split_ifs
      · exact mul_nonneg (resonatorCoeff_nonneg Y p.1) (resonatorCoeff_nonneg Y p.2)
      · exact le_rfl
    · dsimp only [f]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (resonatorCoeff_nonneg Y p.1) (resonatorCoeff_nonneg Y p.2)
  have hg_sum : Summable g := hg_eq ▸ h_all
  have hle_pt : ∀ p : ℕ × ℕ, f p ≤ g p := fun p ↦ by
    rw [hg_eq]
    dsimp only [f]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (resonatorCoeff_nonneg Y p.1) (resonatorCoeff_nonneg Y p.2)
  have h12_ne : ((1 : ℕ) : ZMod q) ≠ ((2 : ℕ) : ZMod q) := by
    intro h
    have hq3 : 2 < q := by
      have : (2 : ℝ) < q := hY2.trans_lt hYq
      exact_mod_cast this
    have h0 : ((1 : ℕ) : ZMod q) = 0 := by
      have h21 : ((2 : ℕ) : ZMod q) - ((1 : ℕ) : ZMod q) = 0 := by rw [← h, sub_self]
      have hsub1 : ((2 : ℕ) : ZMod q) - ((1 : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
        push_cast
        ring
      rwa [hsub1] at h21
    have hdvd1 : q ∣ 1 := (ZMod.natCast_eq_zero_iff 1 q).mp h0
    have hq_le1 : q ≤ 1 := Nat.le_of_dvd zero_lt_one hdvd1
    omega
  have hlt_12 : f (1, 2) < g (1, 2) := by
    rw [hg_eq]
    dsimp only [f]
    rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h12_ne), resonatorCoeff_one, one_mul,
      resonatorCoeff_prime_of_le Nat.prime_two hY2]
    norm_num
  have htsum_lt : ∑' p : ℕ × ℕ, f p < ∑' p : ℕ × ℕ, g p :=
    hf_sum.tsum_lt_tsum hle_pt hlt_12 hg_sum
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr hq_prime.pos)
  exact (mul_lt_mul_of_pos_left htsum_lt htot_pos).ne'

/-- Admissible-parameter witness for the failure of unmultiplied congruence cancellation at
$k = q$: there exist $\sigma \in (1/2, 1)$ and $0 < \eta < (2 \log 4)^{-1} \sigma$ such that for
every $Q \in \mathbb{N}$, there is a prime $q \ge Q$ with $2 \le Y < q$ at which the $k = q$
congruence sums differ. -/
theorem exists_congruence_cancellation_counterexample_admissible :
    ∃ σ η : ℝ, 1 / 2 < σ ∧ σ < 1 ∧ 0 < η ∧ η < (2 * Real.log 4)⁻¹ * σ ∧
      ∀ Q : ℕ, ∃ q : ℕ, Q ≤ q ∧ q.Prime ∧
        let Y := resonatorCutoff η q
        2 ≤ Y ∧ Y < q ∧
          (q.totient : ℝ) *
              ∑' p : ℕ × ℕ,
                (if ((p.1 * q : ℕ) : ZMod q) = ((p.2 * q : ℕ) : ZMod q) then
                  resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0) ≠
            (q.totient : ℝ) *
              ∑' p : ℕ × ℕ,
                (if (p.1 : ZMod q) = (p.2 : ZMod q) then
                  resonatorCoeff Y p.1 * resonatorCoeff Y p.2 else 0) := by
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let σ : ℝ := 3 / 4
  let η : ℝ := (3 / 4 : ℝ) / (4 * Real.log 4)
  have hη₀ : 0 < η := by positivity
  have hη₁ : η < (2 * Real.log 4)⁻¹ * σ := by
    have hlt : (4 * Real.log 4)⁻¹ < (2 * Real.log 4)⁻¹ :=
      inv_strictAnti₀ (by positivity) (by linarith)
    calc
      η = (4 * Real.log 4)⁻¹ * σ := by
        dsimp only [η, σ]
        ring
      _ < (2 * Real.log 4)⁻¹ * σ := mul_lt_mul_of_pos_right hlt (by norm_num)
  exact ⟨σ, η, by norm_num, by norm_num, hη₀, hη₁,
    exists_congruence_cancellation_counterexample_at_modulus hη₀⟩

end Papers.arxiv_2607_04084
