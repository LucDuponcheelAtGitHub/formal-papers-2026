module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijun Gu, Minh Quang Nguyên, "An explicit
   power-saving bound for Sárközy's Theorem on shifted primes, assuming GRH",
   arXiv:2609.14471v4, https://arxiv.org/abs/2609.14471. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.RiemannHypothesis.Generalized
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2609_14471.Defs

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.Analytic.PrimeExpSum
import PaperLib.NumberTheory.Analytic.VaughanIdentity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Chebyshev
import Papers.arxiv_2609_14471.Appendix
import Papers.arxiv_2609_14471.FejerKernel
import Papers.arxiv_2609_14471.MajorArcKernel

/-!
# Fourier Closeness of the Shifted-Prime and Sieve Weights for `arXiv:2609.14471v4`

This module completes Section 3 and proves Proposition 2.1
of `conditional_paper_v4.tex`, passing from the prime-supported weight
$f(n) = \Lambda'(n - 1)\,\tau_{4,T}(n)\,\Lambda_Q(n + 1)\,w(n)$ to the Heath-Brown sieve weight
$g(n)\,w(n) = \Lambda_R(n - 1)\,\tau_{4,T}(n)\,\Lambda_Q(n + 1)\,w(n)$ in $L^\infty$ on the
Fourier side under `GeneralizedRiemannHypothesis`, together with Dirichlet-GRH headline companions.

## Main declarations

- `Papers.arxiv_2609_14471.norm_trigPoly_vonMangoldt_minorArc_le`:
  Vinogradov minor-arc estimate for $\widehat{\Lambda}$.
- `Papers.arxiv_2609_14471.norm_trigPoly_vonMangoldt_sub_addConvFn_le`,
  `Papers.arxiv_2609_14471.norm_trigPoly_vonMangoldtPrime_sub_heathBrownLambda_le_of_grh`,
  `Papers.arxiv_2609_14471.norm_trigPoly_vonMangoldtPrime_sub_heathBrownLambda_le`:
  Comparison $\|\widehat{\Lambda'} - \widehat{\Lambda_R}\|_\infty \ll
  N\,(R^{-1/2} + R^4 N^{-1/2})\,(1 + \log N)^5$ under `GeneralizedRiemannHypothesis` and via
  Dirichlet GRH.
- `Papers.arxiv_2609_14471.trigPoly_mul_fejerWeight_eq_integral`,
  `Papers.arxiv_2609_14471.norm_trigPoly_mul_fejerWeight_le`,
  `Papers.arxiv_2609_14471.norm_trigPoly_divisors_mul_le`:
  Fejér weight $L^\infty$ bound and
  divisor-convolution twist bound.
- `Papers.arxiv_2609_14471.norm_trigPoly_proofF_sub_proofG_fejerWeight_le_of_grh`,
  `Papers.arxiv_2609_14471.norm_trigPoly_proofF_sub_proofG_fejerWeight_le`,
  `Papers.arxiv_2609_14471.norm_trigPoly_proofF_sub_proofG_fejerWeight_le_of_le_of_grh`,
  `Papers.arxiv_2609_14471.norm_trigPoly_proofF_sub_proofG_fejerWeight_le_of_le`:
  Proposition 2.1 Fourier-closeness bound $\|\widehat{f} - \widehat{gw}\|_\infty$ under
  standard Lean axioms (`_of_grh`) and via Dirichlet GRH.

## Source correspondence

- `conditional_paper_v4.tex`, Section 2
  `\label{fourier closeness lemma}` (lines 225–230) and Section 3 (lines 445–598).

## Formalization Notes

None in the results formalized in this module.
-/

public section

namespace Papers.arxiv_2609_14471

open scoped BigOperators Pointwise

/-! ### Minor-arc bound and comparison of $\Lambda'$ with $\Lambda_R$ -/

private lemma trigPoly_sub (N : ℕ) (F G : ℤ → ℂ) (α : ℝ) :
    CircleMethod.trigPoly F 0 N α - CircleMethod.trigPoly G 0 N α =
      CircleMethod.trigPoly (fun n ↦ F n - G n) 0 N α := by
  simp only [CircleMethod.trigPoly_def, ← Finset.sum_sub_distrib, sub_mul]

private lemma norm_trigPoly_le (N : ℕ) (F : ℤ → ℂ) (α : ℝ) :
    ‖CircleMethod.trigPoly F 0 N α‖ ≤ ∑ n ∈ Finset.Icc (1 : ℤ) N, ‖F n‖ := by
  rw [← CircleMethod.fourierSum_Ioc_eq_trigPoly, Ioc_zero_eq_Icc_one]
  exact CircleMethod.norm_fourierSum_le F _ α

private lemma trigPoly_vonMangoldtInt_eq_primeExpSum (N : ℕ) (α : ℝ) :
    CircleMethod.trigPoly (fun n ↦ (vonMangoldtInt n : ℂ)) 0 N α =
      CircleMethod.primeExpSum (N : ℝ) α := by
  rw [CircleMethod.trigPoly_def, Ioc_zero_eq_Icc_one, CircleMethod.primeExpSum_def,
    Nat.floor_natCast]
  symm
  refine Finset.sum_nbij (Nat.cast : ℕ → ℤ) (fun n hn ↦ by rw [Finset.mem_Icc] at hn ⊢; omega)
    (fun _ _ _ _ h ↦ Int.natCast_inj.mp h) (fun n hn ↦ ?_) (fun n hn ↦ ?_)
  · rw [Set.mem_image]; rw [Finset.mem_coe, Finset.mem_Icc] at hn
    exact ⟨n.toNat, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      Int.toNat_of_nonneg (by omega)⟩
  · rw [Finset.mem_Icc] at hn
    rw [vonMangoldtInt_of_nonneg (by omega), Int.natAbs_natCast, Int.cast_natCast]

/-- Vinogradov minor-arc estimate for $\widehat{\Lambda}$:
for $N \ge 2$, $1 \le R \le N$, and $\alpha \in \mathfrak{m}(R)$,
$|\widehat{\Lambda}(\alpha)| \ll N\,(R^{-1/2} + N^{-1/5})\,(1 + \log N)^4$. -/
theorem norm_trigPoly_vonMangoldt_minorArc_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (_ : 2 ≤ N) (R : ℝ) (_ : 1 ≤ R) (_ : R ≤ N)
      {α : ℝ} (_ : α ∈ minorArcs (N : ℝ) R),
      ‖CircleMethod.trigPoly (fun n ↦ (vonMangoldtInt n : ℂ)) 0 N α‖ ≤
        C * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + (N : ℝ) ^ (-(1 / 5 : ℝ))) * (1 + Real.log N) ^ 4 := by
  refine ⟨150, by norm_num, fun N hN R hR hRN α hα ↦ ?_⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hR_pos : 0 < R := by linarith
  obtain ⟨q, a, hcop, hqR, hqNR, happrox⟩ :=
    exists_rat_approx_of_mem_minorArcs_real hR_pos hRN hα
  have hq_pos : (0 : ℝ) < q := lt_trans hR_pos hqR
  have hq1 : 1 ≤ q := by
    have : 0 < q := Nat.cast_pos.mp hq_pos
    omega
  have hvin := CircleMethod.norm_primeExpSum_le_of_rat_approx hN2 hq1 hcop happrox
  rw [← trigPoly_vonMangoldtInt_eq_primeExpSum] at hvin
  have ht1 : (N : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (N : ℝ) * R ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hR_pos hqR.le (by norm_num)) hN_pos.le
  have ht2 : (N : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) * R ^ (-(1 / 2 : ℝ)) := by
    have hq_pow : (q : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) * R ^ (-(1 / 2 : ℝ)) := by
      calc (q : ℝ) ^ (1 / 2 : ℝ) ≤ ((N : ℝ) / R) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hq_pos.le hqNR (by positivity)
        _ = (N : ℝ) ^ (1 / 2 : ℝ) * R ^ (-(1 / 2 : ℝ)) := by
            rw [Real.div_rpow hN_pos.le hR_pos.le, div_eq_mul_inv, ← Real.rpow_neg hR_pos.le]
    calc (N : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)
        ≤ (N : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) * R ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hq_pow (by positivity)
      _ = ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) * R ^ (-(1 / 2 : ℝ)) := by ring
      _ = (N : ℝ) * R ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hN_pos]; norm_num
  have ht3 : (N : ℝ) ^ (4 / 5 : ℝ) = (N : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
    calc (N : ℝ) ^ (4 / 5 : ℝ) = (N : ℝ) ^ (1 + (-(1 / 5 : ℝ))) := by norm_num
      _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ)) := Real.rpow_add hN_pos 1 _
      _ = (N : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by rw [Real.rpow_one]
  calc ‖CircleMethod.trigPoly (fun n ↦ (vonMangoldtInt n : ℂ)) 0 N α‖
      ≤ 75 * (1 + Real.log N) ^ 4 * (2 * (N : ℝ) * R ^ (-(1 / 2 : ℝ)) +
          (N : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ))) := by
        refine hvin.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        linarith
    _ ≤ 150 * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + (N : ℝ) ^ (-(1 / 5 : ℝ))) *
          (1 + Real.log N) ^ 4 := by
        have h1 : 2 * (N : ℝ) * R ^ (-(1 / 2 : ℝ)) + (N : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ)) ≤
            2 * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + (N : ℝ) ^ (-(1 / 5 : ℝ))) := by
          have : 0 ≤ (N : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by positivity
          linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 75 * (1 + Real.log N) ^ 4)
        exact h2.trans_eq (by ring)

/-- Fourier difference bound between $\Lambda$ and $\Lambda \ast b_R$:
for $N \ge 2$ and $R \ge 2$ with $R^5 \le N$,
$\|\widehat{\Lambda} - \widehat{\Lambda \ast b_R}\|_\infty \ll
N\,(R^{-1/2} + R^5/N)\,(1 + \log N)^4$. -/
theorem norm_trigPoly_vonMangoldt_sub_addConvFn_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (_ : 2 ≤ N) (R : ℝ) (_ : 2 ≤ R) (_ : R ^ 5 ≤ N) (α : ℝ),
      let L_R := ⌊(N : ℝ) / R ^ 2⌋₊
      let S₁ : Finset ℤ := Finset.Icc (1 : ℤ) N
      let S₂ : Finset ℤ := Finset.Icc (-(L_R : ℤ)) (L_R : ℤ)
      let Λ_c : ℤ → ℂ := fun n ↦ (vonMangoldtInt n : ℂ)
      let bR_c : ℤ → ℂ := fun n ↦ (majorArcKernel N R n : ℂ)
      ‖CircleMethod.trigPoly Λ_c 0 N α -
          CircleMethod.fourierSum (Finset.addConvFn Λ_c bR_c S₁ S₂) (S₁ + S₂) α‖ ≤
        C * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 5 / N) * (1 + Real.log N) ^ 4 := by
  obtain ⟨C₁, hC₁, hExt⟩ := norm_trigPoly_sub_addConvFn_majorArcKernel_le_of_minorArc_bound
  obtain ⟨C₂, hC₂, hMin⟩ := norm_trigPoly_vonMangoldt_minorArc_le
  refine ⟨C₁ * (2 * C₂ + 1), by positivity, fun N hN R hR hR5N α ↦ ?_⟩
  intro L_R S₁ S₂ Λ_c bR_c
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hR_pos : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hRN : R ≤ N := le_trans (le_self_pow₀ hR1 (by norm_num : 5 ≠ 0)) hR5N
  have hN5_le : (N : ℝ) ^ (-(1 / 5 : ℝ)) ≤ R ^ (-(1 / 2 : ℝ)) := by
    have hR_le_N5 : R ≤ (N : ℝ) ^ (1 / 5 : ℝ) := by
      have hpow : R = (R ^ (5 : ℕ)) ^ (1 / 5 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]; norm_num
      exact hpow ▸ Real.rpow_le_rpow (by positivity) hR5N (by positivity)
    have hinv_N5 : (N : ℝ) ^ (-(1 / 5 : ℝ)) ≤ R⁻¹ := by
      rw [Real.rpow_neg hN_pos.le]
      exact inv_anti₀ hR_pos hR_le_N5
    have hinv_R : R⁻¹ ≤ R ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one R]
      exact Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
    exact hinv_N5.trans hinv_R
  have hR_inv_le : 1 / R ≤ R ^ (-(1 / 2 : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one R]
    exact Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
  let M_m : ℝ := 2 * C₂ * (N : ℝ) * R ^ (-(1 / 2 : ℝ)) * (1 + Real.log N) ^ 4
  have hMm_bound : ∀ β ∈ minorArcs (N : ℝ) R, ‖CircleMethod.trigPoly Λ_c 0 N β‖ ≤ M_m := by
    intro β hβ
    refine (hMin N hN R hR1 hRN hβ).trans ?_
    have : R ^ (-(1 / 2 : ℝ)) + (N : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 2 * R ^ (-(1 / 2 : ℝ)) := by linarith
    calc C₂ * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + (N : ℝ) ^ (-(1 / 5 : ℝ))) * (1 + Real.log N) ^ 4
        ≤ C₂ * (N : ℝ) * (2 * R ^ (-(1 / 2 : ℝ))) * (1 + Real.log N) ^ 4 := by gcongr
      _ = M_m := by ring
  have hL1_sum : ∑ n ∈ S₁, ‖Λ_c n‖ ≤ (N : ℝ) * (1 + Real.log N) ^ 4 := by
    have hbij : ∑ n ∈ S₁, ‖Λ_c n‖ =
        ∑ n ∈ Finset.Icc 1 ⌊(N : ℝ)⌋₊, ArithmeticFunction.vonMangoldt n := by
      rw [Nat.floor_natCast]
      symm
      refine Finset.sum_nbij (Nat.cast : ℕ → ℤ)
        (fun n hn ↦ by rw [Finset.mem_Icc] at hn ⊢; omega)
        (fun _ _ _ _ h ↦ Int.natCast_inj.mp h) (fun n hn ↦ ?_) (fun n hn ↦ ?_)
      · rw [Set.mem_image]; rw [Finset.mem_coe, Finset.mem_Icc] at hn
        exact ⟨n.toNat, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          Int.toNat_of_nonneg (by omega)⟩
      · rw [Finset.mem_Icc] at hn
        dsimp only [Λ_c]
        rw [vonMangoldtInt_of_nonneg (by omega), Int.natAbs_natCast, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rw [hbij]
    refine (ArithmeticFunction.sum_Icc_vonMangoldt_le (by exact_mod_cast hN1)).trans ?_
    have hL1 : 1 ≤ 1 + Real.log N := by
      linarith [Real.log_nonneg (by exact_mod_cast hN1 : (1 : ℝ) ≤ N)]
    have hlog_le : Real.log N ≤ (1 + Real.log N) ^ 4 := by
      linarith [le_self_pow₀ hL1 (by norm_num : 4 ≠ 0)]
    exact mul_le_mul_of_nonneg_left hlog_le hN_pos.le
  refine (hExt N hN1 R hR hR5N Λ_c (by positivity) hMm_bound α).trans ?_
  have hp1 : M_m ≤ 2 * C₂ * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 5 / N) * (1 + Real.log N) ^ 4 := by
    dsimp only [M_m]
    gcongr
    linarith [show 0 ≤ R ^ 5 / (N : ℝ) by positivity]
  have hp2 : (∑ n ∈ S₁, ‖Λ_c n‖) * (1 / R + R ^ 5 / N) ≤
      ((N : ℝ) * (1 + Real.log N) ^ 4) * (R ^ (-(1 / 2 : ℝ)) + R ^ 5 / N) :=
    mul_le_mul hL1_sum (by linarith) (by positivity) (by positivity)
  calc C₁ * (M_m + (∑ n ∈ S₁, ‖Λ_c n‖) * (1 / R + R ^ 5 / N))
      ≤ C₁ * (2 * C₂ * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 5 / N) * (1 + Real.log N) ^ 4 +
          ((N : ℝ) * (1 + Real.log N) ^ 4) * (R ^ (-(1 / 2 : ℝ)) + R ^ 5 / N)) :=
        mul_le_mul_of_nonneg_left (add_le_add hp1 hp2) hC₁.le
    _ = C₁ * (2 * C₂ + 1) * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 5 / N) * (1 + Real.log N) ^ 4 := by
        ring

/-- Conditional GRH Fourier comparison between $\Lambda'$ and $\Lambda_R$: assuming
`GeneralizedRiemannHypothesis`, for $N \ge 2$ and $R \ge 2$ with $R^5 \le N$,
$\|\widehat{\Lambda'} - \widehat{\Lambda_R}\|_\infty \ll
N\,(R^{-1/2} + R^4 N^{-1/2})\,(1 + \log N)^5$. -/
theorem norm_trigPoly_vonMangoldtPrime_sub_heathBrownLambda_le_of_grh :
    ∃ C : ℝ, 0 < C ∧ ∀ (_ : GeneralizedRiemannHypothesis) (N : ℕ) (_ : 2 ≤ N)
      (R : ℝ) (_ : 2 ≤ R) (_ : R ^ 5 ≤ N) (α : ℝ),
      ‖CircleMethod.trigPoly (fun n ↦ (vonMangoldtPrimeInt n : ℂ)) 0 N α -
          CircleMethod.trigPoly (fun n ↦ (heathBrownLambda R n : ℂ)) 0 N α‖ ≤
        C * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) * (1 + Real.log N) ^ 5 := by
  obtain ⟨C₁, hC₁, hLem1⟩ := norm_trigPoly_vonMangoldt_sub_addConvFn_le
  obtain ⟨C₂, hC₂, hLem2⟩ := norm_fourier_addConvFn_vonMangoldt_majorArcKernel_sub_le_of_grh
  obtain ⟨C₃_raw, hPsiTh_raw⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let C₃ : ℝ := max C₃_raw 1
  have hC₃ : 0 < C₃ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hPsiTh : ∀ x : ℝ, 0 ≤ x → |Chebyshev.psi x - Chebyshev.theta x| ≤ C₃ * Real.sqrt x := by
    intro x hx
    rw [abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))]
    exact (hPsiTh_raw x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg x))
  refine ⟨C₁ + 9 * C₂ + C₃, by positivity, fun hGRH N hN R hR hR5N α ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hR1 : 1 ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  have hRN : R ≤ N := le_trans (le_self_pow₀ hR1 (by norm_num : 5 ≠ 0)) hR5N
  have hL1 : 1 ≤ 1 + Real.log N := by linarith [Real.log_nonneg hN1R]
  have hR_sqrtN : R ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by linarith) hN_pos.le]
    exact (pow_le_pow_right₀ hR1 (by norm_num : 2 ≤ 5)).trans hR5N
  have hR5_le : R ^ 5 / N ≤ R ^ 4 / Real.sqrt N := by
    rw [div_le_div_iff₀ hN_pos (Real.sqrt_pos.mpr hN_pos)]
    have : R ^ 5 * Real.sqrt N ≤ R ^ 4 * (Real.sqrt N * Real.sqrt N) := by
      calc R ^ 5 * Real.sqrt N = R ^ 4 * (R * Real.sqrt N) := by ring
        _ ≤ R ^ 4 * (Real.sqrt N * Real.sqrt N) := by gcongr
    simpa [Real.mul_self_sqrt hN_pos.le] using this
  have hR_inv_le : 1 / R ≤ R ^ (-(1 / 2 : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one R]
    exact Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
  have hsqrtN_le : Real.sqrt N ≤ (N : ℝ) * R ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hR_pos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
      le_div_iff₀ (Real.sqrt_pos.mpr hR_pos)]
    calc Real.sqrt N * Real.sqrt R ≤ Real.sqrt N * Real.sqrt N := by gcongr
      _ = N := Real.mul_self_sqrt hN_pos.le
  have hlog_2RN : 1 + Real.log (2 * R * N) ≤ 3 * (1 + Real.log N) := by
    have h2R_le : 2 * R ≤ (N : ℝ) * N := mul_le_mul hN2 hRN hR_pos.le hN_pos.le
    have h2RN_le : 2 * R * N ≤ (N : ℝ) ^ 3 :=
      (mul_le_mul_of_nonneg_right h2R_le hN_pos.le).trans_eq (by ring)
    have hlog_le : Real.log (2 * R * N) ≤ 3 * Real.log N := by
      calc Real.log (2 * R * N) ≤ Real.log ((N : ℝ) ^ 3) :=
            Real.log_le_log (by positivity) h2RN_le
        _ = 3 * Real.log N := by rw [Real.log_pow]; norm_num
    linarith
  let L_R := ⌊(N : ℝ) / R ^ 2⌋₊
  let S₁ : Finset ℤ := Finset.Icc (1 : ℤ) N
  let S₂ : Finset ℤ := Finset.Icc (-(L_R : ℤ)) (L_R : ℤ)
  let Λ'_c : ℤ → ℂ := fun n ↦ (vonMangoldtPrimeInt n : ℂ)
  let Λ_c : ℤ → ℂ := fun n ↦ (vonMangoldtInt n : ℂ)
  let bR_c : ℤ → ℂ := fun n ↦ (majorArcKernel N R n : ℂ)
  let ΛR_c : ℤ → ℂ := fun n ↦ (heathBrownLambda R n : ℂ)
  have hb_pt : ‖CircleMethod.trigPoly Λ'_c 0 N α - CircleMethod.trigPoly Λ_c 0 N α‖ ≤
      C₃ * Real.sqrt N := by
    rw [trigPoly_sub]
    refine (norm_trigPoly_le N _ α).trans ?_
    have hbij : ∑ n ∈ S₁, ‖Λ'_c n - Λ_c n‖ =
        ∑ n ∈ (Finset.Ioc 0 ⌊(N : ℝ)⌋₊).filter (fun n : ℕ ↦ ¬n.Prime),
          ArithmeticFunction.vonMangoldt n := by
      rw [Nat.floor_natCast]
      have hIcc : Finset.Ioc 0 N = Finset.Icc 1 N := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
      rw [hIcc]
      have hsum_N : ∑ n ∈ S₁, ‖Λ'_c n - Λ_c n‖ =
          ∑ n ∈ Finset.Icc 1 N, |Nat.primeVonMangoldt n - ArithmeticFunction.vonMangoldt n| := by
        symm
        refine Finset.sum_nbij (Nat.cast : ℕ → ℤ)
          (fun n hn ↦ by rw [Finset.mem_Icc] at hn ⊢; omega)
          (fun _ _ _ _ h ↦ Int.natCast_inj.mp h) (fun n hn ↦ ?_) (fun n hn ↦ ?_)
        · rw [Set.mem_image]; rw [Finset.mem_coe, Finset.mem_Icc] at hn
          exact ⟨n.toNat, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
            Int.toNat_of_nonneg (by omega)⟩
        · rw [Finset.mem_Icc] at hn
          dsimp only [Λ'_c, Λ_c]
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            vonMangoldtPrimeInt_of_nonneg (by omega), vonMangoldtInt_of_nonneg (by omega),
            Int.natAbs_natCast]
      rw [hsum_N, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Nat.Prime]
      have hprimes : ∑ n ∈ (Finset.Icc 1 N).filter Nat.Prime,
          |Nat.primeVonMangoldt n - ArithmeticFunction.vonMangoldt n| = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by
          have hp_pr := (Finset.mem_filter.mp hp).2
          rw [Nat.primeVonMangoldt_of_prime hp_pr, ArithmeticFunction.vonMangoldt_apply_prime hp_pr,
            sub_self, abs_zero]
      rw [hprimes, zero_add]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Nat.primeVonMangoldt_of_not_prime (Finset.mem_filter.mp hn).2, zero_sub, abs_neg,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rw [hbij, ← Chebyshev.psi_sub_theta_eq_sum_not_prime]
    exact (le_abs_self _).trans (hPsiTh (N : ℝ) hN_pos.le)
  have hb1 : ‖CircleMethod.trigPoly Λ_c 0 N α -
        CircleMethod.fourierSum (Finset.addConvFn Λ_c bR_c S₁ S₂) (S₁ + S₂) α‖ ≤
      C₁ * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) * (1 + Real.log N) ^ 5 := by
    refine (hLem1 N hN R hR hR5N α).trans ?_
    have hpow : (1 + Real.log N) ^ 4 ≤ (1 + Real.log N) ^ 5 :=
      pow_le_pow_right₀ hL1 (by norm_num)
    have h2 : C₁ * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 5 / N) * (1 + Real.log N) ^ 4 ≤
        C₁ * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) * (1 + Real.log N) ^ 4 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
    exact h2.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hb2 : ‖CircleMethod.fourierSum (Finset.addConvFn Λ_c bR_c S₁ S₂) (S₁ + S₂) α -
        CircleMethod.trigPoly ΛR_c 0 N α‖ ≤
      9 * C₂ * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) * (1 + Real.log N) ^ 5 := by
    refine (hLem2 hGRH N hN1 R hR1 α).trans ?_
    have hsq : (1 + Real.log (2 * R * N)) ^ 2 ≤ 9 * (1 + Real.log N) ^ 5 := by
      have h1 : (1 + Real.log (2 * R * N)) ^ 2 ≤ (3 * (1 + Real.log N)) ^ 2 :=
        pow_le_pow_left₀ (by linarith [Real.log_nonneg (by nlinarith : 1 ≤ 2 * R * N)]) hlog_2RN 2
      have h2 : (1 + Real.log N) ^ 2 ≤ (1 + Real.log N) ^ 5 := pow_le_pow_right₀ hL1 (by norm_num)
      linarith
    have hinv : 1 / R + R ^ 4 / Real.sqrt N ≤ R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N := by
      linarith
    calc C₂ * (N : ℝ) * (1 / R + R ^ 4 / Real.sqrt N) * (1 + Real.log (2 * R * N)) ^ 2
        ≤ C₂ * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) *
            (9 * (1 + Real.log N) ^ 5) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinv (by positivity)) hsq (by positivity)
            (by positivity)
      _ = 9 * C₂ * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) *
            (1 + Real.log N) ^ 5 := by ring
  have hb3 : ‖CircleMethod.trigPoly Λ'_c 0 N α - CircleMethod.trigPoly Λ_c 0 N α‖ ≤
      C₃ * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) * (1 + Real.log N) ^ 5 := by
    refine hb_pt.trans ?_
    have h1 : C₃ * Real.sqrt N ≤ C₃ * ((N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N)) :=
      mul_le_mul_of_nonneg_left
        (hsqrtN_le.trans (by linarith [show 0 ≤ (N : ℝ) * (R ^ 4 / Real.sqrt N) by positivity]))
        hC₃.le
    rw [← mul_assoc] at h1
    exact h1.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL1))
  have htri1 := norm_sub_le_norm_sub_add_norm_sub (CircleMethod.trigPoly Λ'_c 0 N α)
    (CircleMethod.trigPoly Λ_c 0 N α) (CircleMethod.trigPoly ΛR_c 0 N α)
  have htri2 := norm_sub_le_norm_sub_add_norm_sub (CircleMethod.trigPoly Λ_c 0 N α)
    (CircleMethod.fourierSum (Finset.addConvFn Λ_c bR_c S₁ S₂) (S₁ + S₂) α)
    (CircleMethod.trigPoly ΛR_c 0 N α)
  have hcomb :
      (C₁ + 9 * C₂ + C₃) * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) *
        (1 + Real.log N) ^ 5 =
      C₁ * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) * (1 + Real.log N) ^ 5 +
        9 * C₂ * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) * (1 + Real.log N) ^ 5 +
        C₃ * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) * (1 + Real.log N) ^ 5 := by
    ring
  linarith

/-! ### Fejér weight $L^\infty$ bound and divisor-convolution twist bound -/

/-- Fourier inversion identity for the Fejér cutoff weight `fejerWeight`:
$\widehat{Fw}(\alpha) = \int_0^1 \widehat{w}(x)\,\widehat{F}(\alpha - x)\,dx$. -/
theorem trigPoly_mul_fejerWeight_eq_integral (N : ℕ) (F : ℤ → ℂ) (α : ℝ) :
    CircleMethod.trigPoly (fun n ↦ F n * (fejerWeight N n : ℂ)) 0 N α =
      ∫ x in (0 : ℝ)..1,
        CircleMethod.trigPoly (fun m ↦ (fejerWeight N m : ℂ)) 0 N x *
          CircleMethod.trigPoly F 0 N (α - x) := by
  have hexpand : ∀ x : ℝ,
      CircleMethod.trigPoly (fun m ↦ (fejerWeight N m : ℂ)) 0 N x *
          CircleMethod.trigPoly F 0 N (α - x) =
        ∑ n ∈ Finset.Icc 1 (N : ℤ), ∑ m ∈ Finset.Icc 1 (N : ℤ),
          ((fejerWeight N m : ℂ) * F n * CircleMethod.stdExp (n * α)) *
            CircleMethod.stdExp (((m - n : ℤ) : ℝ) * x) := by
    intro x
    rw [CircleMethod.trigPoly_def, CircleMethod.trigPoly_def, Ioc_zero_eq_Icc_one, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    have hmul : CircleMethod.stdExp ((m : ℝ) * x) * CircleMethod.stdExp ((n : ℝ) * (α - x)) =
        CircleMethod.stdExp ((n : ℝ) * α) * CircleMethod.stdExp (((m - n : ℤ) : ℝ) * x) := by
      rw [← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add]
      congr 1; push_cast; ring
    calc ((fejerWeight N m : ℂ) * CircleMethod.stdExp ((m : ℝ) * x)) *
          (F n * CircleMethod.stdExp ((n : ℝ) * (α - x)))
        = ((fejerWeight N m : ℂ) * F n) *
            (CircleMethod.stdExp ((m : ℝ) * x) *
              CircleMethod.stdExp ((n : ℝ) * (α - x))) := by ring
      _ = ((fejerWeight N m : ℂ) * F n * CircleMethod.stdExp ((n : ℝ) * α)) *
            CircleMethod.stdExp (((m - n : ℤ) : ℝ) * x) := by rw [hmul]; ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum
    (fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 1)]
  rw [CircleMethod.trigPoly_def, Ioc_zero_eq_Icc_one]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [intervalIntegral.integral_finsetSum
    (fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 1)]
  simp_rw [intervalIntegral.integral_const_mul, CircleMethod.integral_stdExp_int_mul]
  rw [Finset.sum_eq_single n (fun m _ hne ↦ by simp [sub_ne_zero.mpr hne])
    (fun h ↦ absurd hn h)]
  simp only [sub_self, ↓reduceIte, mul_one]; ring

private lemma integral_norm_trigPoly_fejerWeight_le {N : ℕ} (hN : 1 ≤ N) :
    ∫ x in (0 : ℝ)..1, ‖CircleMethod.trigPoly (fun m ↦ (fejerWeight N m : ℂ)) 0 N x‖ ≤
      2 * (1 + Real.log N) := by
  let w_c : ℤ → ℂ := fun m ↦ (fejerWeight N m : ℂ)
  let W : ℝ → ℝ := fun x ↦ ‖CircleMethod.trigPoly w_c 0 N x‖
  have hW_cont : Continuous W := (CircleMethod.continuous_trigPoly w_c 0 N).norm
  by_cases hN1 : N = 1
  · subst hN1
    have hW0 : ∀ x, W x = 0 := fun x ↦ by
      have hIcc : Finset.Icc (1 : ℤ) (1 : ℕ) = {1} := by decide
      dsimp [W, w_c]
      rw [CircleMethod.trigPoly_def, Ioc_zero_eq_Icc_one, hIcc, Finset.sum_singleton,
        fejerWeight_of_mem le_rfl le_rfl]
      simp
    change ∫ x in (0 : ℝ)..1, W x ≤ _
    simp_rw [hW0]
    rw [intervalIntegral.integral_zero]
    positivity
  · have hN2 : 2 ≤ N := by omega
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsymm : ∀ x : ℝ, W (1 - x) = W x := fun x ↦ by
      have hw_eq : ∀ y : ℝ, CircleMethod.trigPoly w_c 0 N y =
          CircleMethod.fourierSum (fun m ↦ (fejerWeight N m : ℂ)) (Finset.Icc 1 (N : ℤ)) y :=
        fun y ↦ by rw [← Ioc_zero_eq_Icc_one, CircleMethod.fourierSum_Ioc_eq_trigPoly]
      dsimp only [W]
      rw [hw_eq, hw_eq, fourierSum_one_sub_of_real (fejerWeight N) (Finset.Icc 1 (N : ℤ)),
        norm_star]
    have hhalf_eq : ∫ x in (1 / 2 : ℝ)..1, W x = ∫ x in (0 : ℝ)..(1 / 2 : ℝ), W x := by
      calc ∫ x in (1 / 2 : ℝ)..1, W x
          = ∫ x in (1 / 2 : ℝ)..1, W (1 - x) :=
            intervalIntegral.integral_congr fun x _ ↦ (hsymm x).symm
        _ = ∫ x in (1 : ℝ) - 1..(1 : ℝ) - 1 / 2, W x :=
            intervalIntegral.integral_comp_sub_left W 1
        _ = ∫ x in (0 : ℝ)..(1 / 2 : ℝ), W x := by norm_num
    have hsplit1 : ∫ x in (0 : ℝ)..1, W x =
        (∫ x in (0 : ℝ)..(1 / 2 : ℝ), W x) + ∫ x in (1 / 2 : ℝ)..1, W x :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hW_cont.intervalIntegrable 0 (1 / 2)) (hW_cont.intervalIntegrable (1 / 2) 1)).symm
    have h0_le : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    have h1N_le : 1 / (N : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN2)
    have hsplit2 : ∫ x in (0 : ℝ)..(1 / 2 : ℝ), W x =
        (∫ x in (0 : ℝ)..(1 / (N : ℝ)), W x) + ∫ x in (1 / (N : ℝ))..(1 / 2 : ℝ), W x :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hW_cont.intervalIntegrable 0 (1 / N)) (hW_cont.intervalIntegrable (1 / N) (1 / 2))).symm
    have hint1 : ∫ x in (0 : ℝ)..(1 / (N : ℝ)), W x ≤ 1 := by
      have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) h0_le
        (hW_cont.intervalIntegrable 0 (1 / N)) intervalIntegrable_const fun x _ ↦
          (norm_sum_fejerWeight_stdExp_le_expSumCap hN x).trans (Real.expSumCap_le_left N x)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        one_div_mul_cancel hN_pos.ne'] at hmono
      exact hmono
    have hint2 : ∫ x in (1 / (N : ℝ))..(1 / 2 : ℝ), W x ≤ Real.log N := by
      have hcont_inv : ContinuousOn (fun x : ℝ ↦ x⁻¹) (Set.Icc (1 / (N : ℝ)) (1 / 2)) :=
        continuousOn_inv₀.mono fun x hx ↦ ne_of_gt (lt_of_lt_of_le (by positivity) hx.1)
      have hpt : ∀ x ∈ Set.Icc (1 / (N : ℝ)) (1 / 2 : ℝ), W x ≤ x⁻¹ := by
        intro x hx
        have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx.1
        have hfl0 : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hx_pos.le, by linarith [hx.2]⟩
        have hfract : Int.fract x = x := by rw [Int.fract, hfl0, Int.cast_zero, sub_zero]
        have hdist : Real.distInt x = x := by
          rw [Real.distInt_def, abs_sub_round_eq_min, hfract, min_eq_left (by linarith [hx.2])]
        have hdist_pos : 0 < Real.distInt x := by rwa [hdist]
        exact (norm_sum_fejerWeight_stdExp_le_expSumCap hN x).trans
          ((Real.expSumCap_le_inv_distInt hdist_pos).trans_eq (congrArg Inv.inv hdist))
      have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) h1N_le
        (hW_cont.intervalIntegrable (1 / N) (1 / 2))
        (hcont_inv.intervalIntegrable_of_Icc h1N_le) hpt
      rw [integral_inv_of_pos (by positivity) (by norm_num)] at hmono
      have hlog : Real.log ((1 / 2 : ℝ) / (1 / (N : ℝ))) ≤ Real.log N := by
        rw [show (1 / 2 : ℝ) / (1 / (N : ℝ)) = (N : ℝ) / 2 by field_simp]
        exact Real.log_le_log (by positivity) (by linarith)
      exact hmono.trans hlog
    linarith

/-- Fejér weight Fourier $L^\infty$ bound: if $\|\widehat{F}\|_\infty \le M_F$, then
$\|\widehat{Fw}\|_\infty \le 2\,M_F\,(1 + \log N)$. -/
theorem norm_trigPoly_mul_fejerWeight_le {N : ℕ} (hN : 1 ≤ N) (F : ℤ → ℂ)
    {M_F : ℝ} (hMF : ∀ β : ℝ, ‖CircleMethod.trigPoly F 0 N β‖ ≤ M_F) (α : ℝ) :
    ‖CircleMethod.trigPoly (fun n ↦ F n * (fejerWeight N n : ℂ)) 0 N α‖ ≤
      2 * M_F * (1 + Real.log N) := by
  have hMF_nn : 0 ≤ M_F := (norm_nonneg _).trans (hMF 0)
  let W : ℝ → ℝ := fun x ↦ ‖CircleMethod.trigPoly (fun m ↦ (fejerWeight N m : ℂ)) 0 N x‖
  have hW_cont : Continuous W :=
    (CircleMethod.continuous_trigPoly (fun m ↦ (fejerWeight N m : ℂ)) 0 N).norm
  have hprod_cont : Continuous fun x ↦
      ‖CircleMethod.trigPoly (fun m ↦ (fejerWeight N m : ℂ)) 0 N x *
        CircleMethod.trigPoly F 0 N (α - x)‖ :=
    ((CircleMethod.continuous_trigPoly _ 0 N).mul
      ((CircleMethod.continuous_trigPoly F 0 N).comp (continuous_const.sub continuous_id))).norm
  rw [trigPoly_mul_fejerWeight_eq_integral]
  calc ‖∫ x in (0 : ℝ)..1,
          CircleMethod.trigPoly (fun m ↦ (fejerWeight N m : ℂ)) 0 N x *
            CircleMethod.trigPoly F 0 N (α - x)‖
      ≤ ∫ x in (0 : ℝ)..1,
          ‖CircleMethod.trigPoly (fun m ↦ (fejerWeight N m : ℂ)) 0 N x *
            CircleMethod.trigPoly F 0 N (α - x)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ x in (0 : ℝ)..1, W x * M_F := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (hprod_cont.intervalIntegrable 0 1)
          ((hW_cont.mul continuous_const).intervalIntegrable 0 1) fun x _ ↦ ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hMF (α - x)) (norm_nonneg _)
    _ = (∫ x in (0 : ℝ)..1, W x) * M_F := intervalIntegral.integral_mul_const M_F W
    _ ≤ (2 * (1 + Real.log N)) * M_F :=
        mul_le_mul_of_nonneg_right (integral_norm_trigPoly_fejerWeight_le hN) hMF_nn
    _ = 2 * M_F * (1 + Real.log N) := by ring

private lemma sum_range_stdExp_div_eq (d : ℕ) (hd : 1 ≤ d) (k : ℤ) :
    ∑ b ∈ Finset.range d, CircleMethod.stdExp ((b : ℝ) * (k : ℝ) / d) =
      if (d : ℤ) ∣ k then (d : ℂ) else 0 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  by_cases hdvd : (d : ℤ) ∣ k
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hdvd))]
    rcases hdvd with ⟨q, rfl⟩
    have h1 : ∀ b : ℕ, CircleMethod.stdExp ((b : ℝ) * ((d : ℤ) * q : ℤ) / d) = 1 := fun b ↦ by
      rw [show (b : ℝ) * (((d : ℤ) * q : ℤ) : ℝ) / d = ((b * q : ℤ) : ℝ) by
        push_cast; field_simp [hd_pos.ne']]
      exact CircleMethod.stdExp_intCast _
    simp_rw [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hdvd h))]
    set z : ℂ := CircleMethod.stdExp ((k : ℝ) / d)
    have hpow : ∑ b ∈ Finset.range d, CircleMethod.stdExp ((b : ℝ) * (k : ℝ) / d) =
        ∑ b ∈ Finset.range d, z ^ b := Finset.sum_congr rfl fun b _ ↦ by
      rw [show (b : ℝ) * (k : ℝ) / d = (b : ℝ) * ((k : ℝ) / d) by ring,
        CircleMethod.stdExp_nat_mul]
    have hz_ne : z ≠ 1 := by
      intro hz1
      dsimp only [z] at hz1
      rw [CircleMethod.stdExp_def, Complex.exp_eq_one_iff] at hz1
      rcases hz1 with ⟨m, hm⟩
      have hre : (2 * Real.pi * ((k : ℝ) / d)) = 2 * Real.pi * (m : ℝ) := by
        have him : 2 * Real.pi * ((k : ℝ) / d) = (m : ℝ) * (2 * Real.pi) := by
          simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using congrArg Complex.im hm
        linarith
      have hdiv : (k : ℝ) / d = (m : ℝ) := mul_left_cancel₀ (by positivity) hre
      have hint : k = (d : ℤ) * m := by
        exact_mod_cast (show (k : ℝ) = (d : ℝ) * m by
          rw [← hdiv]; field_simp [hd_pos.ne'])
      exact hdvd ⟨m, hint⟩
    rw [hpow, geom_sum_eq hz_ne, show z ^ d = CircleMethod.stdExp ((d : ℝ) * ((k : ℝ) / d)) by
      rw [CircleMethod.stdExp_nat_mul], show (d : ℝ) * ((k : ℝ) / d) = (k : ℝ) by
      field_simp [hd_pos.ne'], CircleMethod.stdExp_intCast, sub_self, zero_div]

/-- Sieve twist bound: if
$F(n) = \sum_{1 \le d \le D,\, d \mid n + s} \lambda(d)$ on $[1, N]$ and
$\|\widehat{G}\|_\infty \le M_G$, then
$\|\widehat{FG}\|_\infty \le \|\lambda\|_1\,M_G$. -/
theorem norm_trigPoly_divisors_mul_le (N D : ℕ) (s : ℤ) (lam : ℕ → ℂ) (F G : ℤ → ℂ)
    (hF : ∀ n ∈ Finset.Icc (1 : ℤ) N,
      F n = ∑ d ∈ Finset.Icc 1 D, if (d : ℤ) ∣ n + s then lam d else 0)
    {M_G : ℝ} (hMG : ∀ β : ℝ, ‖CircleMethod.trigPoly G 0 N β‖ ≤ M_G) (α : ℝ) :
    ‖CircleMethod.trigPoly (fun n ↦ F n * G n) 0 N α‖ ≤
      (∑ d ∈ Finset.Icc 1 D, ‖lam d‖) * M_G := by
  have hsum_eq : CircleMethod.trigPoly (fun n ↦ F n * G n) 0 N α =
      ∑ d ∈ Finset.Icc 1 D, (lam d / (d : ℂ)) * ∑ b ∈ Finset.range d,
        CircleMethod.stdExp ((b : ℝ) * s / d) * CircleMethod.trigPoly G 0 N (α + (b : ℝ) / d) := by
    rw [CircleMethod.trigPoly_def, Ioc_zero_eq_Icc_one]
    have hterm : ∀ n ∈ Finset.Icc (1 : ℤ) N,
        (F n * G n) * CircleMethod.stdExp (n * α) =
          ∑ d ∈ Finset.Icc 1 D, (lam d / (d : ℂ)) * ∑ b ∈ Finset.range d,
            CircleMethod.stdExp ((b : ℝ) * s / d) *
              (G n * CircleMethod.stdExp ((n : ℝ) * (α + (b : ℝ) / d))) := by
      intro n hn
      rw [hF n hn, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have horth : (if (d : ℤ) ∣ n + s then lam d else 0) =
          (lam d / (d : ℂ)) * ∑ b ∈ Finset.range d,
            CircleMethod.stdExp ((b : ℝ) * ((n + s : ℤ) : ℝ) / d) := by
        rw [sum_range_stdExp_div_eq d hd1 (n + s)]
        split_ifs
        · exact (div_mul_cancel₀ (lam d) hd_ne).symm
        · simp
      rw [horth, show ((lam d / (d : ℂ)) * ∑ b ∈ Finset.range d,
          CircleMethod.stdExp ((b : ℝ) * ((n + s : ℤ) : ℝ) / d)) * G n *
          CircleMethod.stdExp ((n : ℝ) * α) =
        (lam d / (d : ℂ)) * ((∑ b ∈ Finset.range d,
          CircleMethod.stdExp ((b : ℝ) * ((n + s : ℤ) : ℝ) / d)) *
          (G n * CircleMethod.stdExp ((n : ℝ) * α))) by ring]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hexp : CircleMethod.stdExp ((b : ℝ) * ((n + s : ℤ) : ℝ) / d) *
            CircleMethod.stdExp ((n : ℝ) * α) =
          CircleMethod.stdExp ((b : ℝ) * s / d) *
            CircleMethod.stdExp ((n : ℝ) * (α + (b : ℝ) / d)) := by
        rw [← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add]
        congr 1; push_cast; ring
      calc CircleMethod.stdExp ((b : ℝ) * ((n + s : ℤ) : ℝ) / d) *
            (G n * CircleMethod.stdExp ((n : ℝ) * α))
          = G n * (CircleMethod.stdExp ((b : ℝ) * ((n + s : ℤ) : ℝ) / d) *
              CircleMethod.stdExp ((n : ℝ) * α)) := by ring
        _ = CircleMethod.stdExp ((b : ℝ) * s / d) *
              (G n * CircleMethod.stdExp ((n : ℝ) * (α + (b : ℝ) / d))) := by
            rw [hexp]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.mul_sum, CircleMethod.trigPoly_def, Ioc_zero_eq_Icc_one]
  rw [hsum_eq]
  calc ‖∑ d ∈ Finset.Icc 1 D, (lam d / (d : ℂ)) * ∑ b ∈ Finset.range d,
          CircleMethod.stdExp ((b : ℝ) * s / d) *
            CircleMethod.trigPoly G 0 N (α + (b : ℝ) / d)‖
      ≤ ∑ d ∈ Finset.Icc 1 D, ‖lam d‖ * M_G := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
        rw [norm_mul, norm_div, Complex.norm_natCast]
        have hinner : ‖∑ b ∈ Finset.range d,
            CircleMethod.stdExp ((b : ℝ) * s / d) *
              CircleMethod.trigPoly G 0 N (α + (b : ℝ) / d)‖ ≤
            (d : ℝ) * M_G := by
          refine (norm_sum_le _ _).trans ?_
          calc ∑ b ∈ Finset.range d,
                ‖CircleMethod.stdExp ((b : ℝ) * s / d) *
                  CircleMethod.trigPoly G 0 N (α + (b : ℝ) / d)‖
              ≤ ∑ _b ∈ Finset.range d, M_G := Finset.sum_le_sum fun b _ ↦ by
                rw [norm_mul, CircleMethod.norm_stdExp, one_mul]
                exact hMG _
            _ = (d : ℝ) * M_G := by simp
        calc ‖lam d‖ / (d : ℝ) * ‖∑ b ∈ Finset.range d, _‖
            ≤ ‖lam d‖ / (d : ℝ) * ((d : ℝ) * M_G) :=
              mul_le_mul_of_nonneg_left hinner (by positivity)
          _ = ‖lam d‖ * M_G := by field_simp [hd_pos.ne']
    _ = (∑ d ∈ Finset.Icc 1 D, ‖lam d‖) * M_G := (Finset.sum_mul _ _ _).symm

/-! ### Main Fourier-closeness bound -/

private lemma tauFourT_eq_sum_Icc_ite_real {T : ℝ} (hT : 0 ≤ T) {n : ℕ} (hn : 1 ≤ n) :
    (tauFourT T n : ℝ) = ∑ d ∈ Finset.Icc 1 ⌊8 * T ^ 3⌋₊,
      if d ∣ n then (tripleDivisorRho T d : ℝ) else 0 := by
  have hn0 : n ≠ 0 := by omega
  rw [tauFourT_eq_sum_divisors_tripleDivisorRho, Nat.cast_sum, ← Finset.sum_filter]
  have hs : n.divisors ∩ Finset.Icc 1 ⌊8 * T ^ 3⌋₊ =
      (Finset.Icc 1 ⌊8 * T ^ 3⌋₊).filter (· ∣ n) := by
    ext d; simp only [Finset.mem_inter, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1.1⟩, fun ⟨h2, h1⟩ ↦ ⟨⟨h1, hn0⟩, h2⟩⟩
  rw [← hs]
  symm
  refine Finset.sum_subset Finset.inter_subset_left fun d hd hnot ↦ ?_
  by_contra h0
  have hrho : tripleDivisorRho T d ≠ 0 := by
    intro hr; apply h0; simp [hr]
  have hsup := tripleDivisorRho_support hT hrho
  apply hnot
  exact Finset.mem_inter.mpr ⟨hd, Finset.mem_Icc.mpr ⟨hsup.1, hsup.2.1⟩⟩

private lemma tauFourT_eq_sum_Icc_ite {T : ℝ} (hT : 0 ≤ T) {m : ℤ} (hm : 1 ≤ m) :
    (tauFourT T m.natAbs : ℂ) = ∑ d ∈ Finset.Icc 1 ⌊8 * T ^ 3⌋₊,
      if (d : ℤ) ∣ m then (tripleDivisorRho T d : ℂ) else 0 := by
  have hnat : 1 ≤ m.natAbs := by omega
  have hreal := congrArg (Complex.ofReal : ℝ → ℂ) (tauFourT_eq_sum_Icc_ite_real hT hnat)
  simp only [Complex.ofReal_natCast, Complex.ofReal_sum] at hreal
  refine hreal.trans (Finset.sum_congr rfl fun d _ ↦ ?_)
  by_cases hd : d ∣ m.natAbs
  · have hdZ : (d : ℤ) ∣ m := Int.natCast_dvd.mpr hd
    simp [hd, hdZ]
  · have hdZ : ¬((d : ℤ) ∣ m) := fun h ↦ hd (Int.natCast_dvd.mp h)
    simp [hd, hdZ]

private lemma heathBrownLambda_eq_sum_Icc_ite (Q : ℝ) {m : ℤ} (hm : m ≠ 0) :
    (heathBrownLambda Q m : ℂ) = ∑ d ∈ Finset.Icc 1 ⌊Q⌋₊,
      if (d : ℤ) ∣ m then (sieveLambda Q d : ℂ) else 0 := by
  rw [heathBrownLambda_eq_sum_divisors_sieveLambda Q hm, Complex.ofReal_sum, ← Finset.sum_filter]
  have hs : m.natAbs.divisors ∩ Finset.Icc 1 ⌊Q⌋₊ =
      (Finset.Icc 1 ⌊Q⌋₊).filter (fun d : ℕ ↦ (d : ℤ) ∣ m) := by
    ext d; simp only [Finset.mem_inter, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    have hdvd : d ∣ m.natAbs ↔ (d : ℤ) ∣ m := Int.natCast_dvd.symm
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, hdvd.mp h1.1⟩,
      fun ⟨h2, h1⟩ ↦ ⟨⟨hdvd.mpr h1, Int.natAbs_ne_zero.mpr hm⟩, h2⟩⟩
  rw [← hs]
  symm
  refine (Finset.sum_subset Finset.inter_subset_left fun d hd hnot ↦ ?_).trans
    (Finset.sum_congr rfl fun d _ ↦ rfl)
  by_contra h0
  have hlam : sieveLambda Q d ≠ 0 := fun hl ↦ h0 (by simp [hl])
  have hsup := sieveLambda_support hlam
  exact hnot (Finset.mem_inter.mpr ⟨hd, Finset.mem_Icc.mpr ⟨hsup.1, hsup.2.1⟩⟩)

private lemma sum_Icc_tauFourT_le (N : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    ∑ n ∈ Finset.Icc 1 N, (tauFourT T n : ℝ) ≤ 8 * (N : ℝ) * T ^ 3 := by
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  calc ∑ n ∈ Finset.Icc 1 N, (tauFourT T n : ℝ)
      = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 ⌊8 * T ^ 3⌋₊,
          if d ∣ n then (tripleDivisorRho T d : ℝ) else 0 :=
        Finset.sum_congr rfl fun n hn ↦
          tauFourT_eq_sum_Icc_ite_real hT0 (Finset.mem_Icc.mp hn).1
    _ = ∑ d ∈ Finset.Icc 1 ⌊8 * T ^ 3⌋₊, (tripleDivisorRho T d : ℝ) *
          (((Finset.Icc 1 N).filter (d ∣ ·)).card : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ d ∈ Finset.Icc 1 ⌊8 * T ^ 3⌋₊, (tripleDivisorRho T d : ℝ) * (N : ℝ) := by
        refine Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hcard : ((Finset.Icc 1 N).filter (d ∣ ·)).card ≤ N :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
        exact_mod_cast hcard
    _ = (∑ d ∈ Finset.Icc 1 ⌊8 * T ^ 3⌋₊, (tripleDivisorRho T d : ℝ)) * (N : ℝ) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (8 * T ^ 3) * (N : ℝ) := mul_le_mul_of_nonneg_right (sum_tripleDivisorRho_le hT)
        (Nat.cast_nonneg N)
    _ = 8 * (N : ℝ) * T ^ 3 := by ring

private lemma trigPoly_proofF_sub_proofG_fejerWeight_eq {N : ℕ} (hN : 1 ≤ N)
    (R Q T α : ℝ) :
    let H : ℤ → ℂ := fun m ↦ (tauFourT T (m + 1).natAbs : ℂ) *
      ((heathBrownLambda Q (m + 2) : ℂ) * (vonMangoldtPrimeInt m - heathBrownLambda R m : ℂ))
    CircleMethod.trigPoly (fun n ↦ (proofF N Q T n : ℂ)) 0 N α -
        CircleMethod.trigPoly (fun n ↦ (proofG N R Q T n * fejerWeight N n : ℂ)) 0 N α =
      ((-(heathBrownLambda R 0 * (tauFourT T 1 : ℝ) * heathBrownLambda Q 2 *
          fejerWeight N 1) : ℝ) : ℂ) * CircleMethod.stdExp ((1 : ℝ) * α) +
      CircleMethod.stdExp α *
        (CircleMethod.trigPoly (fun m ↦ H m * (fejerWeight N m : ℂ)) 0 N α -
          ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (1 : ℤ) (N - 1),
            H m * CircleMethod.stdExp ((m : ℝ) * α)) := by
  intro H
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [trigPoly_sub, CircleMethod.trigPoly_def, Ioc_zero_eq_Icc_one]
  have hIcc_ins : Finset.Icc (1 : ℤ) N = insert 1 (Finset.Icc (2 : ℤ) N) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc_ins, Finset.sum_insert (by simp)]
  congr 1
  · rw [proofF_def, proofG_of_mem R Q T le_rfl (by exact_mod_cast hN),
      vonMangoldtPrimeInt_of_nonneg (by decide : (0 : ℤ) ≤ 1 - 1)]
    simp [Int.natAbs, Nat.primeVonMangoldt_of_not_prime (by decide : ¬Nat.Prime 0)]
  · have hbij :
        ∑ n ∈ Finset.Icc (2 : ℤ) N,
            ((proofF N Q T n : ℂ) - (proofG N R Q T n * fejerWeight N n : ℂ)) *
              CircleMethod.stdExp ((n : ℝ) * α) =
          ∑ m ∈ Finset.Icc (1 : ℤ) (N - 1),
            CircleMethod.stdExp α * (H m * (fejerWeight N m : ℂ) *
                CircleMethod.stdExp ((m : ℝ) * α) -
              ((1 / (N : ℝ) : ℝ) : ℂ) * (H m * CircleMethod.stdExp ((m : ℝ) * α))) := by
      refine Finset.sum_nbij (· - 1) (fun n hn ↦ by rw [Finset.mem_Icc] at hn ⊢; omega)
        (fun _ _ _ _ h ↦ by dsimp only at h; omega) (fun m hm ↦ ?_) (fun n hn ↦ ?_)
      · rw [Set.mem_image]; rw [Finset.mem_coe, Finset.mem_Icc] at hm
        exact ⟨m + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by ring⟩
      · rw [Finset.mem_Icc] at hn
        have hm1 : 1 ≤ n - 1 := by omega
        have hmN : n - 1 ≤ (N : ℤ) := by omega
        have hw_eq : fejerWeight N n = fejerWeight N (n - 1) - 1 / (N : ℝ) := by
          rw [fejerWeight_of_mem (by omega) hn.2, fejerWeight_of_mem hm1 hmN]
          push_cast; field_simp [hN_pos.ne']; ring
        have hexp : CircleMethod.stdExp ((n : ℝ) * α) =
            CircleMethod.stdExp α * CircleMethod.stdExp (((n - 1 : ℤ) : ℝ) * α) := by
          rw [← CircleMethod.stdExp_add]; congr 1; push_cast; ring
        rw [proofF_def, proofG_of_mem R Q T (by omega) hn.2, hw_eq, hexp]
        have hn1 : (n - 1 + 1 : ℤ) = n := by ring
        have hn2 : (n - 1 + 2 : ℤ) = n + 1 := by ring
        dsimp only [H]
        rw [hn1, hn2]; push_cast; ring
    rw [hbij, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 2
    have hIccN : Finset.Icc (1 : ℤ) N = insert (N : ℤ) (Finset.Icc (1 : ℤ) (N - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [CircleMethod.trigPoly_def, Ioc_zero_eq_Icc_one, hIccN, Finset.sum_insert (by simp)]
    have hwN : fejerWeight N (N : ℤ) = 0 := by
      rw [fejerWeight_of_mem (by exact_mod_cast hN) le_rfl, Int.cast_natCast,
        div_self hN_pos.ne', sub_self]
    simp [hwN]

private lemma fourierCloseness_tail_le {N : ℕ} (hN : 1 ≤ N) {R Q T : ℝ}
    (hR : 1 ≤ R) (hQ : 1 ≤ Q) (hT : 1 ≤ T) :
    8 * R * Q * T ^ 3 + 8 * (Real.log N + R) * Q * T ^ 3 ≤
      24 * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) * Q * T ^ 3 *
        (1 + Real.log (2 * Q)) ^ 4 * (1 + Real.log (2 * N)) ^ 6 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hLQ1 : 1 ≤ 1 + Real.log (2 * Q) := by
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Q)]
  have hLN1 : 1 ≤ 1 + Real.log (2 * N) := by
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * N)]
  have hsqrt1 : 1 ≤ Real.sqrt N := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN1R
  have hNR4 : (N : ℝ) * (R ^ 4 / Real.sqrt N) = R ^ 4 * Real.sqrt N := by
    have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
    calc (N : ℝ) * (R ^ 4 / Real.sqrt N)
        = (Real.sqrt N * Real.sqrt N) * (R ^ 4 / Real.sqrt N) := by rw [hsq]
      _ = R ^ 4 * Real.sqrt N := by field_simp [(Real.sqrt_pos.mpr hN_pos).ne']
  have hR_le : R ≤ (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) := by
    have hR14 : R ≤ R ^ 4 := le_self_pow₀ hR (by norm_num : 4 ≠ 0)
    have hR4s : R ^ 4 ≤ R ^ 4 * Real.sqrt N := le_mul_of_one_le_right (by positivity) hsqrt1
    have hnn : 0 ≤ (N : ℝ) * R ^ (-(1 / 2 : ℝ)) := by positivity
    linarith
  have hR_bd : R ≤ (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) *
      (1 + Real.log (2 * N)) ^ 6 :=
    hR_le.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hLN1))
  have hlogN_bd : Real.log N ≤ (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) *
      (1 + Real.log (2 * N)) ^ 6 := by
    have h1 : (1 : ℝ) ≤ R ^ 4 * Real.sqrt N :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR) hsqrt1
    have hlog_step : Real.log N ≤ 1 + Real.log (2 * N) := by
      linarith [Real.log_le_log hN_pos (by linarith : (N : ℝ) ≤ 2 * N)]
    have h2 : Real.log N ≤ (1 + Real.log (2 * N)) ^ 6 :=
      hlog_step.trans (le_self_pow₀ hLN1 (by norm_num : 6 ≠ 0))
    have h3 : Real.log N ≤ (N : ℝ) * (R ^ 4 / Real.sqrt N) * (1 + Real.log (2 * N)) ^ 6 := by
      rw [hNR4]
      exact h2.trans (le_mul_of_one_le_left (by positivity) h1)
    have hnn : 0 ≤ (N : ℝ) * R ^ (-(1 / 2 : ℝ)) * (1 + Real.log (2 * N)) ^ 6 := by positivity
    linarith
  have hcomb : 16 * R + 8 * Real.log N ≤
      24 * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) *
        (1 + Real.log (2 * Q)) ^ 4 * (1 + Real.log (2 * N)) ^ 6 := by
    have h1 : 16 * R + 8 * Real.log N ≤
        24 * ((N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) *
          (1 + Real.log (2 * N)) ^ 6) := by linarith
    have h2 : 24 * ((N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) *
          (1 + Real.log (2 * N)) ^ 6) ≤
        (24 * ((N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) *
          (1 + Real.log (2 * N)) ^ 6)) * (1 + Real.log (2 * Q)) ^ 4 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hLQ1)
    exact h1.trans (h2.trans_eq (by ring))
  calc 8 * R * Q * T ^ 3 + 8 * (Real.log N + R) * Q * T ^ 3
      = (16 * R + 8 * Real.log N) * (Q * T ^ 3) := by ring
    _ ≤ (24 * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) *
          (1 + Real.log (2 * Q)) ^ 4 * (1 + Real.log (2 * N)) ^ 6) * (Q * T ^ 3) :=
        mul_le_mul_of_nonneg_right hcomb (by positivity)
    _ = 24 * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) * Q * T ^ 3 *
          (1 + Real.log (2 * Q)) ^ 4 * (1 + Real.log (2 * N)) ^ 6 := by ring

/-- Conditional Fourier-closeness bound (standard Lean axioms assuming
`GeneralizedRiemannHypothesis`): for $N \ge 2$, $R \ge 2$ with $R^5 \le N$, and $Q, T \ge 1$,
$\|\widehat{f} - \widehat{gw}\|_\infty \ll N\,(R^{-1/2} + R^4 N^{-1/2})\,Q T^3\,
(1 + \log(2Q))^4\,(1 + \log(2N))^6$. -/
theorem norm_trigPoly_proofF_sub_proofG_fejerWeight_le_of_grh :
    ∃ C : ℝ, 0 < C ∧ ∀ (_ : GeneralizedRiemannHypothesis) (N : ℕ) (_ : 2 ≤ N)
      (R Q T : ℝ) (_ : 2 ≤ R) (_ : R ^ 5 ≤ N) (_ : 1 ≤ Q) (_ : 1 ≤ T) (α : ℝ),
      ‖CircleMethod.trigPoly (fun n ↦ (proofF N Q T n : ℂ)) 0 N α -
          CircleMethod.trigPoly (fun n ↦ (proofG N R Q T n * fejerWeight N n : ℂ)) 0 N α‖ ≤
        C * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) * Q * T ^ 3 *
          (1 + Real.log (2 * Q)) ^ 4 * (1 + Real.log (2 * N)) ^ 6 := by
  obtain ⟨C₁, hC₁, hDiff⟩ := norm_trigPoly_vonMangoldtPrime_sub_heathBrownLambda_le_of_grh
  refine ⟨16 * Real.exp 24 * C₁ + 24, by positivity, fun hGRH N hN R Q T hR hR5N hQ hT α ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hR_pos : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hlogQ_le : 1 + Real.log Q ≤ 1 + Real.log (2 * Q) := by gcongr; linarith
  have hlogN_le : 1 + Real.log N ≤ 1 + Real.log (2 * N) := by gcongr; linarith
  let Δ : ℤ → ℂ := fun m ↦ (vonMangoldtPrimeInt m - heathBrownLambda R m : ℂ)
  let G₁ : ℤ → ℂ := fun m ↦ (heathBrownLambda Q (m + 2) : ℂ) * Δ m
  let H : ℤ → ℂ := fun m ↦ (tauFourT T (m + 1).natAbs : ℂ) * G₁ m
  have hΔ_bd : ∀ β : ℝ, ‖CircleMethod.trigPoly Δ 0 N β‖ ≤
      C₁ * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) * (1 + Real.log N) ^ 5 :=
    fun β ↦ by simpa [Δ, trigPoly_sub] using hDiff hGRH N hN R hR hR5N β
  have hG₁_bd : ∀ β : ℝ, ‖CircleMethod.trigPoly G₁ 0 N β‖ ≤
      (Real.exp 24 * Q * (1 + Real.log Q) ^ 4) *
        (C₁ * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) * (1 + Real.log N) ^ 5) := by
    intro β
    have hF : ∀ m ∈ Finset.Icc (1 : ℤ) N, (heathBrownLambda Q (m + 2) : ℂ) =
        ∑ d ∈ Finset.Icc 1 ⌊Q⌋₊, if (d : ℤ) ∣ m + 2 then (sieveLambda Q d : ℂ) else 0 :=
      fun m hm ↦ heathBrownLambda_eq_sum_Icc_ite Q (by have := (Finset.mem_Icc.mp hm).1; omega)
    have hnorm := norm_trigPoly_divisors_mul_le N ⌊Q⌋₊ 2 (fun d ↦ (sieveLambda Q d : ℂ))
      (fun m ↦ (heathBrownLambda Q (m + 2) : ℂ)) Δ hF hΔ_bd β
    have hlam_le : ∑ d ∈ Finset.Icc 1 ⌊Q⌋₊, ‖(sieveLambda Q d : ℂ)‖ ≤
        Real.exp 24 * Q * (1 + Real.log Q) ^ 4 := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using sum_abs_sieveLambda_le hQ
    exact hnorm.trans (mul_le_mul_of_nonneg_right hlam_le (by positivity))
  have hH_bd : ∀ β : ℝ, ‖CircleMethod.trigPoly H 0 N β‖ ≤
      (8 * T ^ 3) * ((Real.exp 24 * Q * (1 + Real.log Q) ^ 4) *
        (C₁ * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) * (1 + Real.log N) ^ 5)) := by
    intro β
    have hF : ∀ m ∈ Finset.Icc (1 : ℤ) N, (tauFourT T (m + 1).natAbs : ℂ) =
        ∑ d ∈ Finset.Icc 1 ⌊8 * T ^ 3⌋₊,
          if (d : ℤ) ∣ m + 1 then (tripleDivisorRho T d : ℂ) else 0 :=
      fun m hm ↦ tauFourT_eq_sum_Icc_ite hT0 (by have := (Finset.mem_Icc.mp hm).1; omega)
    have hnorm := norm_trigPoly_divisors_mul_le N ⌊8 * T ^ 3⌋₊ 1
      (fun d ↦ (tripleDivisorRho T d : ℂ)) (fun m ↦ (tauFourT T (m + 1).natAbs : ℂ)) G₁ hF
      hG₁_bd β
    have hrho_le : ∑ d ∈ Finset.Icc 1 ⌊8 * T ^ 3⌋₊, ‖(tripleDivisorRho T d : ℂ)‖ ≤ 8 * T ^ 3 := by
      simpa [Complex.norm_natCast] using sum_tripleDivisorRho_le hT
    exact hnorm.trans (mul_le_mul_of_nonneg_right hrho_le (by positivity))
  have hmain_bd : ‖CircleMethod.trigPoly (fun m ↦ H m * (fejerWeight N m : ℂ)) 0 N α‖ ≤
      16 * Real.exp 24 * C₁ * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) * Q * T ^ 3 *
        (1 + Real.log (2 * Q)) ^ 4 * (1 + Real.log (2 * N)) ^ 6 := by
    refine (norm_trigPoly_mul_fejerWeight_le hN1 H hH_bd α).trans ?_
    have hq4 : (1 + Real.log Q) ^ 4 ≤ (1 + Real.log (2 * Q)) ^ 4 :=
      pow_le_pow_left₀ (by linarith [Real.log_nonneg hQ]) hlogQ_le 4
    have hn5 : (1 + Real.log N) ^ 5 ≤ (1 + Real.log (2 * N)) ^ 5 :=
      pow_le_pow_left₀ (by linarith [Real.log_nonneg hN1R]) hlogN_le 5
    have heq :
        2 * ((8 * T ^ 3) * ((Real.exp 24 * Q * (1 + Real.log Q) ^ 4) *
          (C₁ * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) *
            (1 + Real.log N) ^ 5))) * (1 + Real.log N) =
        16 * Real.exp 24 * C₁ * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) * Q * T ^ 3 *
          (1 + Real.log Q) ^ 4 * ((1 + Real.log N) ^ 5 * (1 + Real.log N)) := by ring
    rw [heq]
    have hp6 : (1 + Real.log N) ^ 5 * (1 + Real.log N) ≤ (1 + Real.log (2 * N)) ^ 6 := by
      have hLN2_nn : 0 ≤ 1 + Real.log (2 * N) := by
        linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * N)]
      rw [show (1 + Real.log (2 * N)) ^ 6 = (1 + Real.log (2 * N)) ^ 5 * (1 + Real.log (2 * N)) by
        ring]
      exact mul_le_mul hn5 hlogN_le (by linarith [Real.log_nonneg hN1R]) (pow_nonneg hLN2_nn 5)
    gcongr
  have htail1 : ‖((-(heathBrownLambda R 0 * (tauFourT T 1 : ℝ) * heathBrownLambda Q 2 *
        fejerWeight N 1) : ℝ) : ℂ) * CircleMethod.stdExp ((1 : ℝ) * α)‖ ≤ 8 * R * Q * T ^ 3 := by
    rw [norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_mul, abs_mul, abs_mul]
    have htau1 : |(tauFourT T 1 : ℝ)| ≤ 8 * T ^ 3 := by
      rw [abs_of_nonneg (Nat.cast_nonneg _), tauFourT_eq_sum_Icc_ite_real hT0 le_rfl]
      refine (Finset.sum_le_sum fun d _ ↦ by
        split_ifs
        · exact le_rfl
        · positivity).trans (sum_tripleDivisorRho_le hT)
    have hw1 : |fejerWeight N 1| ≤ 1 := abs_le.mpr
      ⟨by linarith [fejerWeight_nonneg N 1], fejerWeight_le_one N 1⟩
    calc |heathBrownLambda R 0| * |(tauFourT T 1 : ℝ)| * |heathBrownLambda Q 2| * |fejerWeight N 1|
        ≤ R * (8 * T ^ 3) * Q * 1 := by
          gcongr
          · exact abs_heathBrownLambda_le hR_pos.le 0
          · exact abs_heathBrownLambda_le hQ0 2
      _ = 8 * R * Q * T ^ 3 := by ring
  have htail2 :
      ‖((1 / (N : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (1 : ℤ) (N - 1),
          H m * CircleMethod.stdExp ((m : ℝ) * α)‖ ≤ 8 * (Real.log N + R) * Q * T ^ 3 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hterm : ∀ m ∈ Finset.Icc (1 : ℤ) (N - 1),
        ‖H m * CircleMethod.stdExp ((m : ℝ) * α)‖ ≤
          (Real.log N + R) * Q * (tauFourT T (m + 1).natAbs : ℝ) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      rw [norm_mul, CircleMethod.norm_stdExp, mul_one]
      dsimp only [H, G₁, Δ]
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hΔm : |vonMangoldtPrimeInt m - heathBrownLambda R m| ≤ Real.log N + R := by
        have hv : |vonMangoldtPrimeInt m| ≤ Real.log N := by
          rw [vonMangoldtPrimeInt_of_nonneg (by omega),
            abs_of_nonneg (Nat.primeVonMangoldt_nonneg _), Nat.primeVonMangoldt_def]
          split_ifs with hp
          · exact Real.log_le_log (Nat.cast_pos.mpr hp.pos)
              (by exact_mod_cast (by omega : m.natAbs ≤ N))
          · exact Real.log_nonneg hN1R
        exact (abs_sub _ _).trans (add_le_add hv (abs_heathBrownLambda_le hR_pos.le m))
      have hQ2 := abs_heathBrownLambda_le hQ0 (m + 2)
      calc (tauFourT T (m + 1).natAbs : ℝ) * (|heathBrownLambda Q (m + 2)| *
              |vonMangoldtPrimeInt m - heathBrownLambda R m|)
          ≤ (tauFourT T (m + 1).natAbs : ℝ) * (Q * (Real.log N + R)) := by gcongr
        _ = (Real.log N + R) * Q * (tauFourT T (m + 1).natAbs : ℝ) := by ring
    have hsum_tau : ∑ m ∈ Finset.Icc (1 : ℤ) (N - 1), (tauFourT T (m + 1).natAbs : ℝ) ≤
        8 * (N : ℝ) * T ^ 3 := by
      refine le_trans ?_ (sum_Icc_tauFourT_le N hT)
      refine Finset.sum_le_sum_of_subset_of_nonneg (f := fun n ↦ (tauFourT T n : ℝ))
        (s := (Finset.Icc (1 : ℤ) (N - 1)).image (fun m ↦ (m + 1).natAbs))
        (t := Finset.Icc 1 N) ?_ (fun _ _ _ ↦ Nat.cast_nonneg _) |>.trans_eq' ?_
      · intro n hn; rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
        rw [Finset.mem_Icc] at hm ⊢; omega
      · rw [Finset.sum_image (fun m₁ hm₁ m₂ hm₂ h ↦ by
          rw [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂; omega)]
    calc (1 / (N : ℝ)) * ‖∑ m ∈ Finset.Icc (1 : ℤ) (N - 1),
            H m * CircleMethod.stdExp ((m : ℝ) * α)‖
        ≤ (1 / (N : ℝ)) * ∑ m ∈ Finset.Icc (1 : ℤ) (N - 1),
            (Real.log N + R) * Q * (tauFourT T (m + 1).natAbs : ℝ) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm))
            (by positivity)
      _ = (1 / (N : ℝ)) * ((Real.log N + R) * Q *
            ∑ m ∈ Finset.Icc (1 : ℤ) (N - 1), (tauFourT T (m + 1).natAbs : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / (N : ℝ)) * ((Real.log N + R) * Q * (8 * (N : ℝ) * T ^ 3)) := by gcongr
      _ = 8 * (Real.log N + R) * Q * T ^ 3 := by field_simp [hN_pos.ne']
  have htail_bd := fourierCloseness_tail_le hN1 hR1 hQ hT
  rw [trigPoly_proofF_sub_proofG_fejerWeight_eq hN1 R Q T α]
  change ‖((-(heathBrownLambda R 0 * (tauFourT T 1 : ℝ) * heathBrownLambda Q 2 *
        fejerWeight N 1) : ℝ) : ℂ) * CircleMethod.stdExp ((1 : ℝ) * α) +
      CircleMethod.stdExp α *
        (CircleMethod.trigPoly (fun m ↦ H m * (fejerWeight N m : ℂ)) 0 N α -
          ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (1 : ℤ) (N - 1),
            H m * CircleMethod.stdExp ((m : ℝ) * α))‖ ≤ _
  have htri1 := norm_add_le
    (((-(heathBrownLambda R 0 * (tauFourT T 1 : ℝ) * heathBrownLambda Q 2 *
        fejerWeight N 1) : ℝ) : ℂ) * CircleMethod.stdExp ((1 : ℝ) * α))
    (CircleMethod.stdExp α *
      (CircleMethod.trigPoly (fun m ↦ H m * (fejerWeight N m : ℂ)) 0 N α -
        ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (1 : ℤ) (N - 1),
          H m * CircleMethod.stdExp ((m : ℝ) * α)))
  have hnorm_sec :
      ‖CircleMethod.stdExp α *
          (CircleMethod.trigPoly (fun m ↦ H m * (fejerWeight N m : ℂ)) 0 N α -
            ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (1 : ℤ) (N - 1),
              H m * CircleMethod.stdExp ((m : ℝ) * α))‖ =
      ‖CircleMethod.trigPoly (fun m ↦ H m * (fejerWeight N m : ℂ)) 0 N α -
        ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (1 : ℤ) (N - 1),
          H m * CircleMethod.stdExp ((m : ℝ) * α)‖ := by
    rw [norm_mul, CircleMethod.norm_stdExp, one_mul]
  have htri2 := norm_sub_le
    (CircleMethod.trigPoly (fun m ↦ H m * (fejerWeight N m : ℂ)) 0 N α)
    (((1 / (N : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (1 : ℤ) (N - 1),
      H m * CircleMethod.stdExp ((m : ℝ) * α))
  have hcomb :
      16 * Real.exp 24 * C₁ * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) * Q * T ^ 3 *
          (1 + Real.log (2 * Q)) ^ 4 * (1 + Real.log (2 * N)) ^ 6 +
        24 * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) * Q * T ^ 3 *
          (1 + Real.log (2 * Q)) ^ 4 * (1 + Real.log (2 * N)) ^ 6 =
      (16 * Real.exp 24 * C₁ + 24) * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) *
        Q * T ^ 3 * (1 + Real.log (2 * Q)) ^ 4 * (1 + Real.log (2 * N)) ^ 6 := by ring
  linarith

/-- Single-log specialization of `norm_trigPoly_proofF_sub_proofG_fejerWeight_le_of_grh` when
$Q \le N$, combining $(1 + \log(2Q))^4\,(1 + \log(2N))^6$ into $(1 + \log(2N))^{10}$. -/
theorem norm_trigPoly_proofF_sub_proofG_fejerWeight_le_of_le_of_grh :
    ∃ C : ℝ, 0 < C ∧ ∀ (_ : GeneralizedRiemannHypothesis) (N : ℕ) (_ : 2 ≤ N)
      (R Q T : ℝ) (_ : 2 ≤ R) (_ : R ^ 5 ≤ N) (_ : 1 ≤ Q) (_ : Q ≤ N) (_ : 1 ≤ T) (α : ℝ),
      ‖CircleMethod.trigPoly (fun n ↦ (proofF N Q T n : ℂ)) 0 N α -
          CircleMethod.trigPoly (fun n ↦ (proofG N R Q T n * fejerWeight N n : ℂ)) 0 N α‖ ≤
        C * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) * Q * T ^ 3 *
          (1 + Real.log (2 * N)) ^ 10 := by
  obtain ⟨C, hC, hbound⟩ := norm_trigPoly_proofF_sub_proofG_fejerWeight_le_of_grh
  refine ⟨C, hC, fun hGRH N hN R Q T hR hR5N hQ hQN hT α ↦ ?_⟩
  have hlog : (1 + Real.log (2 * Q)) ^ 4 ≤ (1 + Real.log (2 * N)) ^ 4 := by
    have hnn : 0 ≤ 1 + Real.log (2 * Q) := by
      linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Q)]
    exact pow_le_pow_left₀ hnn (by gcongr) 4
  refine (hbound hGRH N hN R Q T hR hR5N hQ hT α).trans ?_
  calc C * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) * Q * T ^ 3 *
        (1 + Real.log (2 * Q)) ^ 4 * (1 + Real.log (2 * N)) ^ 6
      ≤ C * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) * Q * T ^ 3 *
          (1 + Real.log (2 * N)) ^ 4 * (1 + Real.log (2 * N)) ^ 6 := by gcongr
    _ = C * (N : ℝ) * (R ^ (-(1 / 2 : ℝ)) + R ^ 4 / Real.sqrt N) * Q * T ^ 3 *
          (1 + Real.log (2 * N)) ^ 10 := by ring

end Papers.arxiv_2609_14471

end
