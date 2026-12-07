module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahbod Abtahi, Hamed Rahimian, Amin
   Khademi, "A Two-Stage Stochastic Facility Location Problem with Endogenous Demand Learning",
   arXiv:2609.37489v1, https://arxiv.org/abs/2609.37489. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
public import Papers.arxiv_2609_37489.DefinableObjectives

import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Kurdyka–Łojasiewicz Regularity, O-Minimal Definability, and Counterexamples

Formalization of Lemma 6 (`lem:KL`) and the variational-analytic structural properties of `F`,
`F_M`, and `S_M` from Section 5 / Appendix EC.2 of Abtahi, Rahimian, and Khademi,
*A Two-Stage Stochastic Facility Location Problem with Endogenous Demand Learning*
(`arXiv:2609.37489v1`):

1. **Assumption 1 vs. o-minimal definability (`lem:KL` counterexample)**: constructs
   `oscillatingStdDev n σ = σ * (1 + (n + 10)⁻¹ + (1 / 100) * Real.sin n / (n + 10)^3)`, proves
   `IsLearningStdDev oscillatingStdDev`, and proves that for `g = 0`, none of `F(0, ·)`,
   `F_M(0, ·)`, or `S_M(0, ·)` is definable in any o-minimal structure
   `D : Real.OMinimalStructure`.
2. **General `D`-definable KL property for `F_M`, `S_M`, and `F` (`lem:KL`, repaired)**:
   - For arbitrary `D : Real.OMinimalStructure`, `F_M` and `S_M` are `IsDefinableEReal D` and
     `VariationalAnalysis.IsSubdiffKLFun` (both fixed-`x` and jointly in `(x, n)`) whenever each
     `n_j ↦ h_j(n_j; σ_j)` is `D`-definable and nonzero on `[0, b]` (specializing to
     semialgebraicity under `benchmarkStdDev`).
   - For any `D : Real.OMinimalStructure` expanding `Real.restrictedAnalyticFamily` (in particular
     `Real.anDivOMinimalStructure`), `F` is `IsDefinableEReal D` and `IsSubdiffKLFun` (fixed-`x`
     and jointly in `(x, n)`) whenever each `n_j ↦ h_j(n_j; σ_j)` is `D`-definable and
     positively bounded below on `[0, b]` (e.g., via `IsLearningStdDev`).
3. **Quadratic growth implies KL for convex objectives, and benchmark `F(x, ·) + i_N` KL**:
   proves that every proper convex-epigraph functional with `HasQuadraticGrowthAt` at a minimizer
   satisfies `HasSubdiffLojasiewiczAt · · (1 / 2)`, deduces `IsSubdiffKLFun` for strictly convex
   `C¹` functions with quadratic growth, and verifies this unconditionally for `abstractObj`
   under `benchmarkStdDev`.

## Main declarations

- `Papers.arxiv_2609_37489.oscillatingStdDev`
- `Papers.arxiv_2609_37489.isLearningStdDev_oscillatingStdDev`
- `Papers.arxiv_2609_37489.lem_KL_not_definable_counterexample`
- `Papers.arxiv_2609_37489.saaObj_not_convexOn_n_counterexample`
- `Papers.arxiv_2609_37489.isSubdiffKLFun_saaObj`, `isSubdiffKLFun_saaObj_joint_of_finite`
- `Papers.arxiv_2609_37489.isSemialgebraicEReal_saaObj_benchmark`,
  `isSubdiffKLFun_saaObj_benchmark`
- `Papers.arxiv_2609_37489.isSubdiffKLFun_pwlObj`, `isSubdiffKLFun_pwlObj_joint_of_finite`
- `Papers.arxiv_2609_37489.isSemialgebraicEReal_pwlObj_benchmark`,
  `isSubdiffKLFun_pwlObj_benchmark`
- `Papers.arxiv_2609_37489.hasSubdiffLojasiewiczAt_half_of_convex_hasQuadraticGrowthAt`
- `Papers.arxiv_2609_37489.isSubdiffKLFun_of_strictConvexOn_hasQuadraticGrowthAt`
- `Papers.arxiv_2609_37489.hasQuadraticGrowthAt_abstractObj_benchmark`
- `Papers.arxiv_2609_37489.isSubdiffKLFun_abstractObj_benchmark`
- `Papers.arxiv_2609_37489.isSubdiffKLFun_abstractObj`,
  `isSubdiffKLFun_abstractObj_of_isLearningStdDev`, `isSubdiffKLFun_abstractObj_anDiv`
- `Papers.arxiv_2609_37489.isSubdiffKLFun_abstractObj_joint`,
  `isSubdiffKLFun_abstractObj_joint_of_isLearningStdDev`,
  `isSubdiffKLFun_abstractObj_joint_anDiv`, `isSubdiffKLFun_abstractObj_joint_benchmark`

## Formalization Notes

- `lem:KL` claims that `F`, `F_M`, and `S_M` are tame (definable in some o-minimal structure)
  and KL functions under Assumption 1 (`IsLearningStdDev`). Assumption 1 does not enforce
  definability (`lem_KL_not_definable_counterexample`). With the added definability hypothesis
  that each `n_j ↦ h_j(n_j; σ_j)` is `D`-definable on `[0, b]` (in any `D` for `F_M, S_M`, and
  any `D` expanding `Real.restrictedAnalyticFamily` such as `Real.anDivOMinimalStructure` for
  `F`), all three objectives are genuinely `D`-definable and `IsSubdiffKLFun` (both fixed-`x`
  and jointly in `(x, n)`), and `benchmarkStdDev` instantiates every case unconditionally.
- Section 5 (`eq: n_step`) asserts that `Q(x, ·; M) = F_M(x, ·)` is convex in `n` for every `x`
  and `M`; when some `ζ^t < 0`, `F_M(x, ·)` need not be convex
  (`saaObj_not_convexOn_n_counterexample`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Real.OMinimalStructure
open scoped Topology NNReal

namespace Papers.arxiv_2609_37489

/-! ### Assumption 1 Counterexample to O-Minimal Definability (`lem:KL`) -/

/-- Smooth learning standard deviation function
`h(n; σ) = σ * (1 + (n + 10)⁻¹ + (1 / 100) * sin n / (n + 10)^3)`, satisfying all conditions
of `IsLearningStdDev` while oscillating via `Real.sin`. -/
@[expose] noncomputable def oscillatingStdDev (n σ : ℝ) : ℝ :=
  σ * (1 + (n + 10)⁻¹ + (1 / 100 : ℝ) * Real.sin n / (n + 10) ^ 3)

/-- Definitional unfolding of `oscillatingStdDev`. -/
theorem oscillatingStdDev_def (n σ : ℝ) :
    oscillatingStdDev n σ =
      σ * (1 + (n + 10)⁻¹ + (1 / 100 : ℝ) * Real.sin n / (n + 10) ^ 3) := rfl

private noncomputable def oscBase (n : ℝ) : ℝ :=
  1 + (n + 10)⁻¹ + (1 / 100 : ℝ) * Real.sin n / (n + 10) ^ 3

private noncomputable def oscBase' (n : ℝ) : ℝ :=
  -(1 / (n + 10) ^ 2) +
    (1 / 100 : ℝ) * (Real.cos n / (n + 10) ^ 3 - 3 * Real.sin n / (n + 10) ^ 4)

private noncomputable def oscBase'' (n : ℝ) : ℝ :=
  2 / (n + 10) ^ 3 +
    (1 / 100 : ℝ) * (-Real.sin n / (n + 10) ^ 3 - 6 * Real.cos n / (n + 10) ^ 4 +
      12 * Real.sin n / (n + 10) ^ 5)

private lemma hasDerivAt_oscBase {n : ℝ} (hn : -10 < n) :
    HasDerivAt oscBase (oscBase' n) n := by
  have hpos : n + 10 ≠ 0 := by linarith
  have h10 : HasDerivAt (fun t : ℝ ↦ t + 10) 1 n := (hasDerivAt_id' n).add_const 10
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + (t + 10)⁻¹) (-(1 / (n + 10) ^ 2)) n :=
    ((h10.fun_inv hpos).const_add 1).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 100 : ℝ) * Real.sin t / (t + 10) ^ 3)
      ((1 / 100 : ℝ) * (Real.cos n / (n + 10) ^ 3 - 3 * Real.sin n / (n + 10) ^ 4)) n := by
    have hnum : HasDerivAt (fun t : ℝ ↦ (1 / 100 : ℝ) * Real.sin t)
        ((1 / 100 : ℝ) * Real.cos n) n :=
      (Real.hasDerivAt_sin n).const_mul (1 / 100 : ℝ)
    have hden : HasDerivAt (fun t : ℝ ↦ (t + 10) ^ 3) (3 * (n + 10) ^ 2) n :=
      (h10.fun_pow 3).congr_deriv (by norm_num)
    exact (hnum.fun_div hden (pow_ne_zero 3 hpos)).congr_deriv (by field_simp)
  exact h1.fun_add h2

private lemma hasDerivAt_oscBase' {n : ℝ} (hn : -10 < n) :
    HasDerivAt oscBase' (oscBase'' n) n := by
  have hpos : n + 10 ≠ 0 := by linarith
  have h10 : HasDerivAt (fun t : ℝ ↦ t + 10) 1 n := (hasDerivAt_id' n).add_const 10
  have h1 : HasDerivAt (fun t : ℝ ↦ -(1 / (t + 10) ^ 2)) (2 / (n + 10) ^ 3) n := by
    have hp : HasDerivAt (fun t : ℝ ↦ (t + 10) ^ 2) (2 * (n + 10)) n :=
      (h10.fun_pow 2).congr_deriv (by norm_num)
    exact ((hasDerivAt_const n (1 : ℝ)).fun_div hp (pow_ne_zero 2 hpos)).fun_neg.congr_deriv
      (by field_simp; ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.cos t / (t + 10) ^ 3)
      (-Real.sin n / (n + 10) ^ 3 - 3 * Real.cos n / (n + 10) ^ 4) n := by
    have hp : HasDerivAt (fun t : ℝ ↦ (t + 10) ^ 3) (3 * (n + 10) ^ 2) n :=
      (h10.fun_pow 3).congr_deriv (by norm_num)
    exact ((Real.hasDerivAt_cos n).fun_div hp (pow_ne_zero 3 hpos)).congr_deriv (by field_simp)
  have h3 : HasDerivAt (fun t : ℝ ↦ 3 * Real.sin t / (t + 10) ^ 4)
      (3 * Real.cos n / (n + 10) ^ 4 - 12 * Real.sin n / (n + 10) ^ 5) n := by
    have hp : HasDerivAt (fun t : ℝ ↦ (t + 10) ^ 4) (4 * (n + 10) ^ 3) n :=
      (h10.fun_pow 4).congr_deriv (by norm_num)
    exact (((Real.hasDerivAt_sin n).const_mul 3).fun_div hp (pow_ne_zero 4 hpos)).congr_deriv
      (by field_simp; ring)
  exact (h1.fun_add ((h2.fun_sub h3).const_mul (1 / 100 : ℝ))).congr_deriv
    (by dsimp [oscBase'']; ring)

private lemma oscBase_gt_one {n : ℝ} (hn : 0 ≤ n) : 1 < oscBase n := by
  have h10 : (10 : ℝ) ≤ n + 10 := by linarith
  have hpos : 0 < n + 10 := by linarith
  have hsin : -1 ≤ Real.sin n := Real.neg_one_le_sin n
  have hbd : -(1 / (n + 10) ^ 3) ≤ Real.sin n / (n + 10) ^ 3 := by
    simpa [neg_div] using div_le_div_of_nonneg_right hsin (by positivity : 0 ≤ (n + 10) ^ 3)
  have hsq : (100 : ℝ) ≤ (n + 10) ^ 2 := by nlinarith
  have hcomp : (1 / 100 : ℝ) * (1 / (n + 10) ^ 3) < (n + 10)⁻¹ := by
    have hpow : n + 10 < 100 * (n + 10) ^ 3 := by
      calc n + 10 = 1 * (n + 10) := (one_mul _).symm
        _ < (100 * (n + 10) ^ 2) * (n + 10) := mul_lt_mul_of_pos_right (by linarith) hpos
        _ = 100 * (n + 10) ^ 3 := by ring
    have hinv2 : (1 / 100 : ℝ) * (1 / (n + 10) ^ 3) = (100 * (n + 10) ^ 3)⁻¹ := by
      rw [one_div, one_div, ← mul_inv, mul_comm (100 : ℝ)]
    rw [hinv2, inv_lt_inv₀ (by positivity) hpos]
    exact hpow
  dsimp [oscBase]
  have hle : -(1 / 100 : ℝ) * (1 / (n + 10) ^ 3) ≤ (1 / 100 : ℝ) * Real.sin n / (n + 10) ^ 3 := by
    rw [mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_left hbd (by norm_num : (0 : ℝ) ≤ 1 / 100)]
  linarith

private lemma oscBase'_neg {n : ℝ} (hn : 0 ≤ n) : oscBase' n < 0 := by
  have h10 : (10 : ℝ) ≤ n + 10 := by linarith
  have hcos : Real.cos n ≤ 1 := Real.cos_le_one n
  have hsin : -1 ≤ Real.sin n := Real.neg_one_le_sin n
  have hc1 : Real.cos n / (n + 10) ^ 3 ≤ 1 / (10 * (n + 10) ^ 2) := by
    have hpow : 10 * (n + 10) ^ 2 ≤ (n + 10) ^ 3 := by
      calc 10 * (n + 10) ^ 2 ≤ (n + 10) * (n + 10) ^ 2 :=
            mul_le_mul_of_nonneg_right h10 (by positivity)
        _ = (n + 10) ^ 3 := by ring
    calc Real.cos n / (n + 10) ^ 3
        ≤ 1 / (n + 10) ^ 3 := div_le_div_of_nonneg_right hcos (by positivity)
      _ ≤ 1 / (10 * (n + 10) ^ 2) := by gcongr
  have hs1 : -(3 * Real.sin n / (n + 10) ^ 4) ≤ 3 / (100 * (n + 10) ^ 2) := by
    have h1 : -Real.sin n ≤ 1 := by linarith
    have hpow : 100 * (n + 10) ^ 2 ≤ (n + 10) ^ 4 := by
      have hsq : (100 : ℝ) ≤ (n + 10) ^ 2 := by nlinarith
      calc 100 * (n + 10) ^ 2 ≤ (n + 10) ^ 2 * (n + 10) ^ 2 :=
            mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = (n + 10) ^ 4 := by ring
    calc -(3 * Real.sin n / (n + 10) ^ 4)
        = 3 * (-Real.sin n) / (n + 10) ^ 4 := by ring
      _ ≤ 3 * 1 / (n + 10) ^ 4 := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 3 / (100 * (n + 10) ^ 2) := by rw [mul_one]; gcongr
  have hsum : (1 / 100 : ℝ) * (Real.cos n / (n + 10) ^ 3 - 3 * Real.sin n / (n + 10) ^ 4) ≤
      (13 / 10000 : ℝ) / (n + 10) ^ 2 := by
    have hsub : Real.cos n / (n + 10) ^ 3 - 3 * Real.sin n / (n + 10) ^ 4 ≤
        1 / (10 * (n + 10) ^ 2) + 3 / (100 * (n + 10) ^ 2) := by linarith
    have heq : (1 / 100 : ℝ) * (1 / (10 * (n + 10) ^ 2) + 3 / (100 * (n + 10) ^ 2)) =
        (13 / 10000 : ℝ) / (n + 10) ^ 2 := by
      field_simp [(by positivity : 0 < (n + 10) ^ 2).ne']
      ring
    linarith [mul_le_mul_of_nonneg_left hsub (by norm_num : (0 : ℝ) ≤ 1 / 100)]
  have hpos : (0 : ℝ) < (9987 / 10000 : ℝ) / (n + 10) ^ 2 := by positivity
  dsimp [oscBase']
  have heq : -(1 / (n + 10) ^ 2) + (13 / 10000 : ℝ) / (n + 10) ^ 2 =
      -((9987 / 10000 : ℝ) / (n + 10) ^ 2) := by
    field_simp [(by positivity : 0 < (n + 10) ^ 2).ne']
    ring
  linarith

private lemma oscBase''_pos {n : ℝ} (hn : 0 ≤ n) : 0 < oscBase'' n := by
  have h10 : (10 : ℝ) ≤ n + 10 := by linarith
  have hsin_le : Real.sin n ≤ 1 := Real.sin_le_one n
  have hsin_ge : -1 ≤ Real.sin n := Real.neg_one_le_sin n
  have hcos_le : Real.cos n ≤ 1 := Real.cos_le_one n
  have ht1 : -(1 / (n + 10) ^ 3) ≤ -Real.sin n / (n + 10) ^ 3 := by
    simpa [neg_div] using
      div_le_div_of_nonneg_right (show (-1 : ℝ) ≤ -Real.sin n by linarith)
        (by positivity : 0 ≤ (n + 10) ^ 3)
  have ht2 : -(6 / (10 * (n + 10) ^ 3)) ≤ -(6 * Real.cos n / (n + 10) ^ 4) := by
    have h1 : 6 * Real.cos n / (n + 10) ^ 4 ≤ 6 / (n + 10) ^ 4 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hpow : 10 * (n + 10) ^ 3 ≤ (n + 10) ^ 4 := by
      calc 10 * (n + 10) ^ 3 ≤ (n + 10) * (n + 10) ^ 3 :=
            mul_le_mul_of_nonneg_right h10 (by positivity)
        _ = (n + 10) ^ 4 := by ring
    have h2 : 6 / (n + 10) ^ 4 ≤ 6 / (10 * (n + 10) ^ 3) := by gcongr
    linarith
  have ht3 : -(12 / (100 * (n + 10) ^ 3)) ≤ 12 * Real.sin n / (n + 10) ^ 5 := by
    have h1 : -(12 / (n + 10) ^ 5) ≤ 12 * Real.sin n / (n + 10) ^ 5 := by
      simpa [neg_div] using
        div_le_div_of_nonneg_right (show (-12 : ℝ) ≤ 12 * Real.sin n by linarith)
          (by positivity : 0 ≤ (n + 10) ^ 5)
    have hpow : 100 * (n + 10) ^ 3 ≤ (n + 10) ^ 5 := by
      have hsq : (100 : ℝ) ≤ (n + 10) ^ 2 := by nlinarith
      calc 100 * (n + 10) ^ 3 ≤ (n + 10) ^ 2 * (n + 10) ^ 3 :=
            mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = (n + 10) ^ 5 := by ring
    have h2 : 12 / (n + 10) ^ 5 ≤ 12 / (100 * (n + 10) ^ 3) := by gcongr
    linarith
  have hsum : -(172 / 100 : ℝ) / (n + 10) ^ 3 ≤
      -Real.sin n / (n + 10) ^ 3 - 6 * Real.cos n / (n + 10) ^ 4 +
        12 * Real.sin n / (n + 10) ^ 5 := by
    have heq : -(172 / 100 : ℝ) / (n + 10) ^ 3 =
        -(1 / (n + 10) ^ 3) - 6 / (10 * (n + 10) ^ 3) - 12 / (100 * (n + 10) ^ 3) := by
      field_simp [(by positivity : 0 < (n + 10) ^ 3).ne']
      ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 1 / 100)
  have hpos : (0 : ℝ) < (19828 / 10000 : ℝ) / (n + 10) ^ 3 := by positivity
  dsimp [oscBase'']
  have heq2 : 2 / (n + 10) ^ 3 + (1 / 100 : ℝ) * (-(172 / 100 : ℝ) / (n + 10) ^ 3) =
      (19828 / 10000 : ℝ) / (n + 10) ^ 3 := by
    field_simp [(by positivity : 0 < (n + 10) ^ 3).ne']
    ring
  linarith

/-- The oscillating learning standard deviation function satisfies all requirements of
Assumption 1 (`IsLearningStdDev`). -/
theorem isLearningStdDev_oscillatingStdDev : IsLearningStdDev oscillatingStdDev := by
  have heq : ∀ σ, (fun n ↦ oscillatingStdDev n σ) = fun n ↦ σ * oscBase n := fun _ ↦ rfl
  have hpos : ∀ σ > 0, ∀ n ≥ 0, 0 < oscillatingStdDev n σ := fun σ hσ n hn ↦
    mul_pos hσ (zero_lt_one.trans (oscBase_gt_one hn))
  have hcont_base : ContinuousOn oscBase (Set.Ici 0) := by
    refine ((continuousOn_const.add ((continuousOn_id.add_const (10 : ℝ)).inv₀
      fun t ht ↦ by change t + 10 ≠ 0; have : (0 : ℝ) ≤ t := ht; linarith)).add ?_)
    exact (continuousOn_const.mul Real.continuous_sin.continuousOn).div
      ((continuousOn_id.add_const (10 : ℝ)).pow 3)
      fun t ht ↦ pow_ne_zero 3 (by change t + 10 ≠ 0; have : (0 : ℝ) ≤ t := ht; linarith)
  have hanti : ∀ σ > 0, AntitoneOn (fun n ↦ oscillatingStdDev n σ) (Set.Ici 0) := by
    intro σ hσ
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (continuousOn_const.mul hcont_base) ?_ ?_
    · intro x hx
      have hx0 : 0 < x := by simpa using hx
      exact ((hasDerivAt_oscBase (by linarith)).const_mul σ).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 < x := by simpa using hx
      have hd := (hasDerivAt_oscBase (by linarith)).const_mul σ
      rw [heq σ, hd.deriv]
      exact mul_nonpos_of_nonneg_of_nonpos hσ.le (oscBase'_neg hx0.le).le
  have hstrict_deriv : ∀ σ > 0, StrictMonoOn (fun n ↦ σ * oscBase' n) (Set.Ici 0) := by
    intro σ hσ
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · intro x hx
      have hx0 : 0 ≤ x := hx
      exact ((hasDerivAt_oscBase' (by linarith)).const_mul σ).continuousAt.continuousWithinAt
    · intro x hx
      have hx0 : 0 < x := by simpa using hx
      have hd := (hasDerivAt_oscBase' (by linarith)).const_mul σ
      rw [hd.deriv]
      exact mul_pos hσ (oscBase''_pos hx0.le)
  have hconvex : ∀ σ > 0, StrictConvexOn ℝ (Set.Ici 0) (fun n ↦ oscillatingStdDev n σ) := by
    intro σ hσ
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0)
      (continuousOn_const.mul hcont_base) ?_
    intro x hx y hy hxy
    have hx0 : 0 < x := by simpa using hx
    have hy0 : 0 < y := by simpa using hy
    rw [heq σ, ((hasDerivAt_oscBase (by linarith)).const_mul σ).deriv,
      ((hasDerivAt_oscBase (by linarith)).const_mul σ).deriv]
    exact hstrict_deriv σ hσ hx0.le hy0.le hxy
  have hcd1 : ∀ σ > 0, ContDiffOn ℝ 1 (fun n ↦ oscillatingStdDev n σ) (Set.Ici 0) := by
    intro σ _
    refine contDiffOn_const.mul ?_
    refine (contDiffOn_const.add ((contDiffOn_id.add contDiffOn_const).inv
      fun t ht ↦ by change t + 10 ≠ 0; have : (0 : ℝ) ≤ t := ht; linarith)).add ?_
    refine (contDiffOn_const.mul Real.contDiff_sin.contDiffOn).div
      ((contDiffOn_id.add contDiffOn_const).pow 3)
      fun t ht ↦ pow_ne_zero 3 (by change t + 10 ≠ 0; have : (0 : ℝ) ≤ t := ht; linarith)
  refine ⟨hpos, hconvex, hanti, hcd1, ?_, ?_⟩
  · intro n hn σ _
    have hd : HasDerivAt (fun s ↦ oscillatingStdDev n s) (oscBase n) σ := by
      simpa [oscillatingStdDev, oscBase] using (hasDerivAt_id σ).mul_const (oscBase n)
    exact ⟨hd.differentiableAt, hd.deriv.symm ▸ zero_lt_one.trans (oscBase_gt_one hn)⟩
  · intro n hn σ _
    have hderiv_eq : (fun t ↦ deriv (fun s ↦ oscillatingStdDev t s) σ) = oscBase := by
      ext t
      have hd : HasDerivAt (fun s ↦ oscillatingStdDev t s) (oscBase t) σ := by
        simpa [oscillatingStdDev, oscBase] using (hasDerivAt_id σ).mul_const (oscBase t)
      exact hd.deriv
    rw [hderiv_eq]
    have hd := hasDerivAt_oscBase (n := n) (by linarith)
    exact ⟨hd.differentiableAt, hd.deriv.symm ▸ oscBase'_neg hn⟩

private lemma not_isFiniteUnionOfPointsAndIntervals_sin_pos :
    ¬ ({t : ℝ | 0 < t ∧ Real.sin t = 0}).IsFiniteUnionOfPointsAndIntervals := by
  intro hfin
  have hinf : ({t : ℝ | 0 < t ∧ Real.sin t = 0}).Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * Real.pi) ?_ fun k ↦ ?_
    · intro a b hab
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hcast : ((a + 1 : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) := mul_right_cancel₀ hpi hab
      exact_mod_cast Nat.succ.inj (Nat.cast_injective hcast)
    · refine ⟨mul_pos (by positivity) Real.pi_pos, ?_⟩
      exact_mod_cast Real.sin_nat_mul_pi (k + 1)
  obtain ⟨a, b, hab, hsub⟩ := hfin.infinite_iff_exists_Ioo_subset.1 hinf
  let t₁ : ℝ := (a + b) / 2
  let t₂ : ℝ := min ((t₁ + b) / 2) (t₁ + 1)
  have ht₁ : t₁ ∈ Set.Ioo a b := by dsimp [t₁]; exact ⟨by linarith, by linarith⟩
  have ht₂ : t₂ ∈ Set.Ioo a b := ⟨by
    dsimp [t₂]; exact lt_min (by linarith [ht₁.1, ht₁.2]) (by linarith [ht₁.1]),
    lt_of_le_of_lt (min_le_left _ _) (by linarith [ht₁.2])⟩
  have hlt12 : t₁ < t₂ := by
    dsimp [t₂]; exact lt_min (by linarith [ht₁.2]) (by linarith)
  have hdiff_le1 : t₂ - t₁ ≤ 1 := by
    dsimp [t₂]; linarith [min_le_right ((t₁ + b) / 2) (t₁ + 1)]
  obtain ⟨k₁, hk₁⟩ := Real.sin_eq_zero_iff.1 (hsub ht₁).2
  obtain ⟨k₂, hk₂⟩ := Real.sin_eq_zero_iff.1 (hsub ht₂).2
  have hk_lt : (k₁ : ℝ) < (k₂ : ℝ) := by
    nlinarith [Real.pi_pos, hk₁, hk₂, hlt12]
  have hk_int : k₁ < k₂ := Int.cast_lt.1 hk_lt
  have hk_diff : (1 : ℝ) ≤ (k₂ : ℝ) - (k₁ : ℝ) := by
    exact_mod_cast (by omega : (1 : ℤ) ≤ k₂ - k₁)
  have hpi_gt : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  nlinarith

private lemma not_isDefinableFun_mul_oscBase (D : Real.OMinimalStructure) {c : ℝ} (hc : c ≠ 0) :
    ¬ D.IsDefinableFun Set.univ (fun v : Fin 1 → ℝ ↦ c * oscBase (v 0)) := by
  intro hdef
  let U : Set (Fin 1 → ℝ) := {v | 0 < v 0}
  have hU : D.IsDefinable U := IsDefinable.const_lt_coord D 0 0
  have hU_sub : U ⊆ Set.univ := subset_univ U
  have hf : D.IsDefinableFun U (fun v : Fin 1 → ℝ ↦ c * oscBase (v 0)) := hdef.mono hU hU_sub
  have hc_def : D.IsDefinableFun U (fun _ : Fin 1 → ℝ ↦ c) := IsDefinableFun.const hU c
  have h100_def : D.IsDefinableFun U (fun _ : Fin 1 → ℝ ↦ (100 : ℝ)) := IsDefinableFun.const hU 100
  have h1_def : D.IsDefinableFun U (fun _ : Fin 1 → ℝ ↦ (1 : ℝ)) := IsDefinableFun.const hU 1
  have hv0 : D.IsDefinableFun U (fun v : Fin 1 → ℝ ↦ v 0) := IsDefinableFun.proj hU 0
  have hv10 : D.IsDefinableFun U (fun v : Fin 1 → ℝ ↦ v 0 + 10) :=
    hv0.add (IsDefinableFun.const hU 10)
  have hv10_ne : ∀ v ∈ U, v 0 + 10 ≠ 0 := fun v hv ↦ by
    have : 0 < v 0 := hv
    linarith
  have hbase : D.IsDefinableFun U (fun v : Fin 1 → ℝ ↦ oscBase (v 0)) :=
    (hf.div hc_def fun _ _ ↦ hc).congr fun v _ ↦ by simp [hc]
  have hrem : D.IsDefinableFun U
      (fun v : Fin 1 → ℝ ↦ (1 / 100 : ℝ) * Real.sin (v 0) / (v 0 + 10) ^ 3) :=
    ((hbase.sub h1_def).sub (hv10.inv hv10_ne)).congr fun v _ ↦ by
      simp [oscBase]; ring
  have hcub : D.IsDefinableFun U (fun v : Fin 1 → ℝ ↦ (v 0 + 10) ^ 3) :=
    ((hv10.mul hv10).mul hv10).congr fun v _ ↦ by ring
  have hsin : D.IsDefinableFun U (fun v : Fin 1 → ℝ ↦ Real.sin (v 0)) :=
    ((hrem.mul hcub).mul h100_def).congr fun v hv ↦ by
      have hne : (v 0 + 10) ^ 3 ≠ 0 := pow_ne_zero 3 (hv10_ne v hv)
      field_simp [hv10_ne v hv]
  have hzero : D.IsDefinable {v : Fin 1 → ℝ | 0 < v 0 ∧ Real.sin (v 0) = 0} :=
    (hsin.inter (IsDefinable.poly_zero D (MvPolynomial.X (Fin.last 1)))).exists_snoc.of_eq <|
      Set.ext fun v ↦ by
        simp only [mem_ofPred_eq, mem_inter_iff, Fin.init_snoc, Fin.snoc_last, MvPolynomial.eval_X]
        exact ⟨fun ⟨_, ⟨hv1, hv2⟩, hs⟩ ↦ ⟨hv1, hv2.symm.trans hs⟩,
          fun ⟨hv, hs⟩ ↦ ⟨0, ⟨hv, hs.symm⟩, rfl⟩⟩
  have heq : {t : ℝ | 0 < t ∧ Real.sin t = 0} =
      {t : ℝ | ![t] ∈ {v : Fin 1 → ℝ | 0 < v 0 ∧ Real.sin (v 0) = 0}} := by
    ext t
    simp only [mem_ofPred_eq, Matrix.cons_val_zero]
  exact not_isFiniteUnionOfPointsAndIntervals_sin_pos
    (heq ▸ hzero.isFiniteUnionOfPointsAndIntervals_fin_one)

/-- **Note #4 (`lem:KL`) counterexample**: under only Assumption 1 (`IsLearningStdDev`), none
of `F(0, ·)`, `F_M(0, ·)`, or `S_M(0, ·)` need be definable in any o-minimal structure
`D : Real.OMinimalStructure`. -/
theorem lem_KL_not_definable_counterexample :
    IsLearningStdDev oscillatingStdDev ∧
      ∀ D : Real.OMinimalStructure,
        ¬ D.IsDefinableFun Set.univ
          (fun v : Fin 1 → ℝ ↦
            abstractObj (m := 1) (k := 1) 0 0 0 (fun _ ↦ oscillatingStdDev) (fun _ _ ↦ 1)
              (fun _ _ _ ↦ 0) (fun _ ↦ 1) 0 (WithLp.toLp 2 v)) ∧
        ¬ D.IsDefinableFun Set.univ
          (fun v : Fin 1 → ℝ ↦
            saaObj (m := 1) (k := 1) 0 0 0 (fun _ ↦ oscillatingStdDev) (fun _ _ ↦ 1)
              (fun _ _ _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) 1 0 (WithLp.toLp 2 v)) ∧
        ¬ D.IsDefinableFun Set.univ
          (fun v : Fin 1 → ℝ ↦
            pwlObj (m := 1) (k := 1) 0 0 0 (fun _ ↦ oscillatingStdDev) (fun _ _ ↦ 1)
              (fun _ _ _ ↦ 0) (fun _ ↦ 1) (fun t ↦ (t : ℝ) - 1) 1 0 (WithLp.toLp 2 v)) := by
  refine ⟨isLearningStdDev_oscillatingStdDev, fun D ↦ ⟨?_, ?_, ?_⟩⟩
  · have heq : (fun v : Fin 1 → ℝ ↦
        abstractObj (m := 1) (k := 1) 0 0 0 (fun _ ↦ oscillatingStdDev) (fun _ _ ↦ 1)
          (fun _ _ _ ↦ 0) (fun _ ↦ 1) 0 (WithLp.toLp 2 v)) =
        fun v : Fin 1 → ℝ ↦ normalLoss 0 * oscBase (v 0) := by
      ext v
      rw [abstractObj_def, abstractNonlinearObj_def]
      simp_rw [abstractNonlinearTerm_def]
      simp [oscillatingStdDev, oscBase, mul_comm]
    rw [heq]
    exact not_isDefinableFun_mul_oscBase D (normalLoss_pos 0).ne'
  · have heq : (fun v : Fin 1 → ℝ ↦
        saaObj (m := 1) (k := 1) 0 0 0 (fun _ ↦ oscillatingStdDev) (fun _ _ ↦ 1)
          (fun _ _ _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) 1 0 (WithLp.toLp 2 v)) =
        fun v : Fin 1 → ℝ ↦ (1 : ℝ) * oscBase (v 0) := by
      ext v
      rw [saaObj_def, saaNonlinearObj_def]
      simp [oscillatingStdDev, oscBase]
    rw [heq]
    exact not_isDefinableFun_mul_oscBase D one_ne_zero
  · have hc : pwlInterp (fun t : ℕ ↦ (t : ℝ) - 1) 1 normalLoss 0 ≠ 0 := by
      rw [pwlInterp_succ, pwlInterp_zero]
      have h0le : ¬ ((0 : ℝ) ≤ ((0 : ℕ) : ℝ) - 1) := by norm_num
      rw [ite_eq_right h0le]
      have h1 : 0 < normalLoss (-1) := normalLoss_pos (-1)
      have h2 : 0 < normalLoss 0 := normalLoss_pos 0
      have hden : ((1 : ℕ) : ℝ) - 1 - (((0 : ℕ) : ℝ) - 1) = 1 := by norm_num
      norm_num at h1 ⊢
      linarith
    have heq : (fun v : Fin 1 → ℝ ↦
        pwlObj (m := 1) (k := 1) 0 0 0 (fun _ ↦ oscillatingStdDev) (fun _ _ ↦ 1)
          (fun _ _ _ ↦ 0) (fun _ ↦ 1) (fun t ↦ (t : ℝ) - 1) 1 0 (WithLp.toLp 2 v)) =
        fun v : Fin 1 → ℝ ↦
          pwlInterp (fun t : ℕ ↦ (t : ℝ) - 1) 1 normalLoss 0 * oscBase (v 0) := by
      ext v
      rw [pwlObj_def]
      simp [oscillatingStdDev, oscBase, mul_comm]
    rw [heq]
    exact not_isDefinableFun_mul_oscBase D hc

/-! ### Nonconvexity of `F_M(x, ·)` and Semialgebraic KL Property under `benchmarkStdDev` -/

/-- Genuine-carrier counterexample showing `saaObj(x, ·)` (`F_M(x, ·)`) need not be convex in `n`
when some realization `ζ^t < 0` (here `ζ^0 = -1`, `h = benchmarkStdDev 1`), contrary to the
convexity assumption in Section 5 (`eq: n_step`). -/
theorem saaObj_not_convexOn_n_counterexample :
    let h : Fin 1 → ℝ → ℝ → ℝ := fun _ ↦ benchmarkStdDev 1
    let q : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let g : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ _ ↦ 1
    let d : Fin 1 → ℝ := fun _ ↦ 1
    let σ : Fin 1 → ℝ := fun _ ↦ 1
    let ζ : ℕ → ℝ := fun _ ↦ -1
    let x : EuclideanSpace ℝ (Fin 1) := 0
    ¬ ConvexOn ℝ (learningBox 1 3) (saaObj 0 d 0 h q g σ ζ 1 x) := by
  intro h q g d σ ζ x hconv
  let n₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (0 : ℝ))
  let n₃ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (3 : ℝ))
  have hn₀ : n₀ ∈ learningBox 1 3 := fun j ↦ by simp [n₀]
  have hn₃ : n₃ ∈ learningBox 1 3 := fun j ↦ by simp [n₃]
  have hmid := hconv.2 hn₀ hn₃ (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have h0_val : saaObj 0 d 0 h q g σ ζ 1 x n₀ = 0 := by
    rw [saaObj_def, saaNonlinearObj_def]
    simp [h, benchmarkStdDev_def, n₀, q, g, d, σ, ζ, x]
  have h3_val : saaObj 0 d 0 h q g σ ζ 1 x n₃ = 3.5 := by
    rw [saaObj_def, saaNonlinearObj_def]
    simp only [h, benchmarkStdDev_def, n₃, q, g, d, σ, ζ, x,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.range_one,
      inner_zero_left, zero_add, Nat.cast_one, inv_one, one_mul]
    have hs : Real.sqrt ((1 : ℝ) + 3) = 2 := by
      rw [show (1 : ℝ) + 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs]
    norm_num
  have hmid_eq : (1 / 2 : ℝ) • n₀ + (1 / 2 : ℝ) • n₃ = WithLp.toLp 2 (fun _ ↦ (3 / 2 : ℝ)) := by
    ext j
    simp [n₀, n₃]
    ring
  have hmid_val : saaObj 0 d 0 h q g σ ζ 1 x ((1 / 2 : ℝ) • n₀ + (1 / 2 : ℝ) • n₃) =
      5 / 2 - Real.sqrt (2 / 5) := by
    rw [hmid_eq, saaObj_def, saaNonlinearObj_def]
    simp only [h, benchmarkStdDev_def, q, g, d, σ, ζ, x,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.range_one,
      inner_zero_left, zero_add, Nat.cast_one, inv_one, one_mul]
    have hs_pos : 0 < Real.sqrt ((1 : ℝ) + 3 / 2) := by positivity
    have hinv : -1 + 1 / (1 / Real.sqrt ((1 : ℝ) + 3 / 2)) =
        Real.sqrt ((1 : ℝ) + 3 / 2) - 1 := by
      field_simp [hs_pos.ne']
      ring
    rw [hinv]
    have hnn : 0 ≤ Real.sqrt ((1 : ℝ) + 3 / 2) - 1 := by
      have h1 : (1 : ℝ) ≤ Real.sqrt ((1 : ℝ) + 3 / 2) :=
        Real.one_le_sqrt.2 (by norm_num)
      linarith
    rw [max_eq_right hnn]
    have hdiv : 1 / Real.sqrt ((1 : ℝ) + 3 / 2) * (Real.sqrt ((1 : ℝ) + 3 / 2) - 1) =
        1 - Real.sqrt (2 / 5) := by
      have hsq : Real.sqrt ((1 : ℝ) + 3 / 2) * Real.sqrt (2 / 5) = 1 := by
        rw [← Real.sqrt_mul (by norm_num)]
        norm_num
      field_simp [hs_pos.ne']
      linarith
    linarith
  rw [h0_val, h3_val, hmid_val] at hmid
  simp only [smul_eq_mul] at hmid
  have hsqrt_lt : Real.sqrt (2 / 5) < 3 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

private lemma isSemialgebraicEReal_of_isDefinableFun_box {k : ℕ} {b : ℝ} {f : (Fin k → ℝ) → ℝ}
    (hf : Real.semialgebraicOMinimalStructure.IsDefinableFun
      {v : Fin k → ℝ | ∀ j, v j ∈ Set.Icc 0 b} f) :
    VariationalAnalysis.IsSemialgebraicEReal
      (fun v : Fin k → ℝ ↦
        (f v : EReal) + VariationalAnalysis.charIndicator {v | ∀ j, v j ∈ Set.Icc 0 b} v) := by
  classical
  let D := Real.semialgebraicOMinimalStructure
  let S : Set (Fin k → ℝ) := {v | ∀ j, v j ∈ Set.Icc 0 b}
  have hS : D.IsDefinable S := isDefinable_box_fin D k b
  let g : (Fin k → ℝ) → ℝ := fun v ↦ if v ∈ S then f v else 0
  have hg_def : D.IsDefinableFun Set.univ g := by
    rw [← Set.union_compl_self S]
    exact IsDefinableFun.glue hf (IsDefinableFun.const hS.compl 0)
      (fun v hv ↦ by simp [g, hv]) (fun v hv ↦ by simp [g, hv.2])
  have hg_sa : TauCeti.IsSemialgebraicMap (fun v (_ : Unit) ↦ g v) := by
    rw [TauCeti.isSemialgebraicMap_def]
    let σ : Fin (k + 1) → Fin k ⊕ Unit :=
      Fin.lastCases (Sum.inr ()) Sum.inl
    have hD_graph : TauCeti.IsSemialgebraic
        {w : Fin (k + 1) → ℝ | w (Fin.last k) = g (Fin.init w)} :=
      Real.mem_semialgebraicOMinimalStructure_definableSets_iff.1 <|
        hg_def.of_eq (Set.ext fun w ↦ by simp)
    have hpre : TauCeti.IsSemialgebraic
        ((fun z : Fin k ⊕ Unit → ℝ ↦ fun i : Fin (k + 1) ↦ z (σ i)) ⁻¹'
          {w : Fin (k + 1) → ℝ | w (Fin.last k) = g (Fin.init w)}) :=
      hD_graph.preimage_comp σ
    have hset : ((fun z : Fin k ⊕ Unit → ℝ ↦ fun i : Fin (k + 1) ↦ z (σ i)) ⁻¹'
          {w : Fin (k + 1) → ℝ | w (Fin.last k) = g (Fin.init w)}) =
        Equiv.sumArrowEquivProdArrow (Fin k) Unit ℝ ⁻¹' Set.univ.graphOn (fun x _ ↦ g x) := by
      ext z
      rw [Set.mem_preimage, Set.mem_ofPred_eq,
        TauCeti.mem_preimage_sumArrowEquivProdArrow_scalar_graphOn]
      simp only [Set.mem_univ, true_and, σ, Fin.lastCases_last]
      have hinit : Fin.init (fun i : Fin (k + 1) ↦ z (σ i)) = z ∘ Sum.inl := by
        ext j; simp [Fin.init, σ]
      rw [hinit, eq_comm]
    rwa [← hset]
  have hS_sa : TauCeti.IsSemialgebraic S :=
    Real.mem_semialgebraicOMinimalStructure_definableSets_iff.1 hS
  have heq : (fun v : Fin k → ℝ ↦ (f v : EReal) + VariationalAnalysis.charIndicator S v) =
      fun v : Fin k → ℝ ↦ (g v : EReal) + VariationalAnalysis.charIndicator S v := by
    ext v
    by_cases hv : v ∈ S
    · simp [g, hv]
    · simp [VariationalAnalysis.charIndicator_of_notMem hv]
  rw [heq]
  exact VariationalAnalysis.isSemialgebraicEReal_add
    (VariationalAnalysis.isSemialgebraicEReal_coe hg_sa)
    (VariationalAnalysis.isSemialgebraicEReal_charIndicator hS_sa)

private lemma benchmarkStdDev_ne_zero_on_Icc {k : ℕ} {b : ℝ} {ω σ : Fin k → ℝ}
    (hω : ∀ j, 0 < ω j) (hσ : ∀ j, 0 < σ j) :
    ∀ j, ∀ t ∈ Set.Icc 0 b, benchmarkStdDev (ω j) t (σ j) ≠ 0 := by
  intro j t ht
  have hσj := hσ j
  have hωj := hω j
  have ht0 : 0 ≤ t := ht.1
  exact (div_pos hσj (Real.sqrt_pos.2 (by positivity))).ne'

/-- When `h j = benchmarkStdDev (ω j)` (`0 < ω j`) and `0 < σ j`, the pullback of
`F_M(x, ·) + i_N` to `Fin k → ℝ` is `VariationalAnalysis.IsSemialgebraicEReal`. -/
theorem isSemialgebraicEReal_saaObj_benchmark {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {ω σ : Fin k → ℝ} (hω : ∀ j, 0 < ω j) (hσ : ∀ j, 0 < σ j)
    (q : Fin k → Fin m → ℝ) (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ)
    (ζ : ℕ → ℝ) (M : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    VariationalAnalysis.IsSemialgebraicEReal
      (fun v : Fin k → ℝ ↦
        (saaObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ ζ M x (WithLp.toLp 2 v) : EReal) +
          VariationalAnalysis.charIndicator {v : Fin k → ℝ | ∀ j, v j ∈ Set.Icc 0 b} v) :=
  isSemialgebraicEReal_of_isDefinableFun_box <|
    isDefinableFun_saaObj_n e b d r q g σ ζ M x
      (fun j ↦ isDefinableFun_benchmarkStdDev_on_Icc _ (hω j))
      (benchmarkStdDev_ne_zero_on_Icc hω hσ)

/-- Under `benchmarkStdDev`, the SAA objective `F_M(x, ·) + i_N` is unconditionally a
subdifferential KL function (`VariationalAnalysis.IsSubdiffKLFun`). -/
theorem isSubdiffKLFun_saaObj_benchmark {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {ω σ : Fin k → ℝ} (hω : ∀ j, 0 < ω j) (hσ : ∀ j, 0 < σ j)
    (q : Fin k → Fin m → ℝ) (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ)
    (ζ : ℕ → ℝ) (M : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun n : EuclideanSpace ℝ (Fin k) ↦
        (saaObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ ζ M x n : EReal) +
          VariationalAnalysis.charIndicator (learningBox k b) n) :=
  isSubdiffKLFun_saaObj (D := Real.semialgebraicOMinimalStructure) e b d r q g σ ζ M x
    (fun j ↦ isDefinableFun_benchmarkStdDev_on_Icc _ (hω j))
    (benchmarkStdDev_ne_zero_on_Icc hω hσ)

/-- When `h j = benchmarkStdDev (ω j)` (`0 < ω j`) and `0 < σ j`, the pullback of
`S_M(x, ·) + i_N` to `Fin k → ℝ` is `VariationalAnalysis.IsSemialgebraicEReal`. -/
theorem isSemialgebraicEReal_pwlObj_benchmark {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {ω σ : Fin k → ℝ} (hω : ∀ j, 0 < ω j) (hσ : ∀ j, 0 < σ j)
    (q : Fin k → Fin m → ℝ) (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ)
    (bp : ℕ → ℝ) (M : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    VariationalAnalysis.IsSemialgebraicEReal
      (fun v : Fin k → ℝ ↦
        (pwlObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ bp M x (WithLp.toLp 2 v) : EReal) +
          VariationalAnalysis.charIndicator {v : Fin k → ℝ | ∀ j, v j ∈ Set.Icc 0 b} v) :=
  isSemialgebraicEReal_of_isDefinableFun_box <|
    isDefinableFun_pwlObj_n e b d r q g σ bp M x
      (fun j ↦ isDefinableFun_benchmarkStdDev_on_Icc _ (hω j))
      (benchmarkStdDev_ne_zero_on_Icc hω hσ)

/-- Under `benchmarkStdDev`, the PWLA objective `S_M(x, ·) + i_N` is unconditionally a
subdifferential KL function (`VariationalAnalysis.IsSubdiffKLFun`). -/
theorem isSubdiffKLFun_pwlObj_benchmark {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {ω σ : Fin k → ℝ} (hω : ∀ j, 0 < ω j) (hσ : ∀ j, 0 < σ j)
    (q : Fin k → Fin m → ℝ) (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ)
    (bp : ℕ → ℝ) (M : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun n : EuclideanSpace ℝ (Fin k) ↦
        (pwlObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ bp M x n : EReal) +
          VariationalAnalysis.charIndicator (learningBox k b) n) :=
  isSubdiffKLFun_pwlObj (D := Real.semialgebraicOMinimalStructure) e b d r q g σ bp M x
    (fun j ↦ isDefinableFun_benchmarkStdDev_on_Icc _ (hω j))
    (benchmarkStdDev_ne_zero_on_Icc hω hσ)

/-! ### Quadratic Growth, Convexity, and the KL Property of `F(x, ·) + i_N` -/

/-- Any proper functional `φ : E → EReal` with convex epigraph that satisfies `HasQuadraticGrowthAt`
at `x₀ ∈ S` (with `φ = ⊤` outside `S`) satisfies `VariationalAnalysis.HasSubdiffLojasiewiczAt` at
`x₀` with Łojasiewicz exponent `1 / 2` (and hence `VariationalAnalysis.HasLocalSubdiffKLAt`). -/
theorem hasSubdiffLojasiewiczAt_half_of_convex_hasQuadraticGrowthAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → EReal} {S : Set E} {x₀ : E}
    (hbot : ∀ x, φ x ≠ ⊥)
    (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hout : ∀ x ∉ S, φ x = ⊤)
    (hqg : HasQuadraticGrowthAt φ S x₀) :
    VariationalAnalysis.HasSubdiffLojasiewiczAt φ x₀ (1 / 2) := by
  rcases hqg with ⟨_, _, hx₀_top, ε, hε, c, hc, hquad⟩
  rw [VariationalAnalysis.hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm]
  refine ⟨⟨by norm_num, by norm_num⟩, hbot x₀, hx₀_top, Metric.ball x₀ ε,
    Metric.ball_mem_nhds x₀ hε, 1, zero_lt_one, Real.sqrt (c / 2),
    Real.sqrt_pos.2 (half_pos hc), fun y hy hybot hytop hyval ξ hξ ↦ ?_⟩
  have hyS : y ∈ S := by
    by_contra hnot
    exact hytop (hout y hnot)
  have hsub : ξ ∈ TauCeti.subdifferential (VariationalAnalysis.evalPairing E) φ y := by
    rwa [← VariationalAnalysis.limitingSubdiff_eq_subdifferential_of_convex_epigraph hconv]
  have hconv_le : φ y + ((ξ (x₀ - y) : ℝ) : EReal) ≤ φ x₀ := by
    simpa [VariationalAnalysis.evalPairing_apply] using
      TauCeti.add_le_of_mem_subdifferential (VariationalAnalysis.evalPairing E) hsub x₀
  rw [← EReal.coe_toReal hytop hybot, ← EReal.coe_toReal hx₀_top (hbot x₀),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hconv_le
  set t : ℝ := (φ y).toReal - (φ x₀).toReal
  have ht_pos : 0 < t := sub_pos.2 hyval.1
  have ht_le : t ≤ ‖ξ‖ * ‖y - x₀‖ := by
    have h1 : t ≤ -(ξ (x₀ - y)) := by linarith
    have h2 : -(ξ (x₀ - y)) = ξ (y - x₀) := by
      rw [← map_neg, neg_sub]
    rw [h2] at h1
    exact h1.trans ((Real.le_norm_self _).trans (ξ.le_opNorm _))
  have hq := hquad y ⟨hyS, hy⟩
  rw [← EReal.coe_toReal hx₀_top (hbot x₀), ← EReal.coe_toReal hytop hybot,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hq
  have hqt : (c / 2) * ‖y - x₀‖ ^ 2 ≤ t := by linarith
  have hsq : (c / 2) * t ^ 2 ≤ ‖ξ‖ ^ 2 * t := by
    calc (c / 2) * t ^ 2 ≤ (c / 2) * (‖ξ‖ * ‖y - x₀‖) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (sq_le_sq' (by linarith [ht_pos]) ht_le) (half_pos hc).le
      _ = ‖ξ‖ ^ 2 * ((c / 2) * ‖y - x₀‖ ^ 2) := by ring
      _ ≤ ‖ξ‖ ^ 2 * t := mul_le_mul_of_nonneg_left hqt (sq_nonneg _)
  have hc_t : (c / 2) * t ≤ ‖ξ‖ ^ 2 := by nlinarith
  have hsqrt : Real.sqrt ((c / 2) * t) ≤ ‖ξ‖ := by
    simpa [Real.sqrt_sq (norm_nonneg ξ)] using Real.sqrt_le_sqrt hc_t
  rwa [Real.sqrt_mul (half_pos hc).le, Real.sqrt_eq_rpow t] at hsqrt

/-- Any continuous strictly convex real function `f` on a convex set `S` admitting a minimizer
`x₀ ∈ S` with `HasQuadraticGrowthAt` satisfies `VariationalAnalysis.IsSubdiffKLFun` for
`fun x ↦ (f x : EReal) + charIndicator S x`. -/
theorem isSubdiffKLFun_of_strictConvexOn_hasQuadraticGrowthAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {S : Set E} {x₀ : E}
    (hS : Convex ℝ S) (hf_strict : StrictConvexOn ℝ S f)
    (hx₀_min : ∀ y ∈ S, f x₀ ≤ f y)
    (hqg : HasQuadraticGrowthAt
      (fun x ↦ (f x : EReal) + VariationalAnalysis.charIndicator S x) S x₀) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun x ↦ (f x : EReal) + VariationalAnalysis.charIndicator S x) := by
  let φ : E → EReal := fun x ↦ (f x : EReal) + VariationalAnalysis.charIndicator S x
  have hbot : ∀ x, φ x ≠ ⊥ := fun x ↦
    EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, VariationalAnalysis.charIndicator_ne_bot S x⟩
  have hconv_epi : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)} := by
    intro p hp q hq a b ha hb hab
    have hpS : p.1 ∈ S := by
      by_contra hnot
      simp only [φ, VariationalAnalysis.charIndicator_of_notMem hnot, EReal.coe_add_top,
        mem_ofPred_eq, top_le_iff] at hp
      exact EReal.coe_ne_top p.2 hp
    have hqS : q.1 ∈ S := by
      by_contra hnot
      simp only [φ, VariationalAnalysis.charIndicator_of_notMem hnot, EReal.coe_add_top,
        mem_ofPred_eq, top_le_iff] at hq
      exact EReal.coe_ne_top q.2 hq
    have hp_le : f p.1 ≤ p.2 := by
      simpa [φ, VariationalAnalysis.charIndicator_of_mem hpS] using hp
    have hq_le : f q.1 ≤ q.2 := by
      simpa [φ, VariationalAnalysis.charIndicator_of_mem hqS] using hq
    have hmem : a • p.1 + b • q.1 ∈ S := hS hpS hqS ha hb hab
    dsimp only [mem_ofPred_eq, φ]
    rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, VariationalAnalysis.charIndicator_of_mem hmem,
      add_zero, Prod.snd_add, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, smul_eq_mul,
      EReal.coe_le_coe_iff]
    have hconv_f := hf_strict.convexOn.2 hpS hqS ha hb hab
    simp only [smul_eq_mul] at hconv_f
    nlinarith
  have hout : ∀ x ∉ S, φ x = ⊤ := fun x hx ↦ by
    simp [φ, VariationalAnalysis.charIndicator_of_notMem hx]
  have hx₀S : x₀ ∈ S := hqg.1
  have hx₀_uniq : ∀ y ∈ S, y ≠ x₀ → f x₀ < f y := by
    intro y hy hne
    by_contra! hle
    have hmid_mem : (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • y ∈ S :=
      hS hx₀S hy (by norm_num) (by norm_num) (by norm_num)
    have hstrict := hf_strict.2 hx₀S hy hne.symm (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hmin_mid := hx₀_min _ hmid_mem
    simp only [smul_eq_mul] at hstrict
    linarith
  intro y ⟨ξ, hξ⟩
  have hyS : y ∈ S := by
    by_contra hnot
    exact hξ.2.1 (hout y hnot)
  by_cases hyx : y = x₀
  · subst hyx
    exact (hasSubdiffLojasiewiczAt_half_of_convex_hasQuadraticGrowthAt hbot hconv_epi hout
      hqg).hasLocalSubdiffKLAt
  · refine VariationalAnalysis.hasLocalSubdiffKLAt_of_zero_notMem_limitingSubdiff
      (hbot y) (by simp [VariationalAnalysis.charIndicator_of_mem hyS]) fun h0 ↦ ?_
    have hsub :
        (0 : E →L[ℝ] ℝ) ∈ TauCeti.subdifferential (VariationalAnalysis.evalPairing E) φ y := by
      rwa [← VariationalAnalysis.limitingSubdiff_eq_subdifferential_of_convex_epigraph hconv_epi]
    have hle := TauCeti.add_le_of_mem_subdifferential (VariationalAnalysis.evalPairing E) hsub x₀
    simp only [φ, VariationalAnalysis.charIndicator_of_mem hyS,
      VariationalAnalysis.charIndicator_of_mem hx₀S, add_zero,
      VariationalAnalysis.evalPairing_apply, zero_apply] at hle
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    linarith [hx₀_uniq y hyS hyx]

/-- Second derivative of `benchmarkStdDev ω · σ` at `n ≥ 0` (`ω > 0`). -/
private lemma hasDerivAt_deriv_benchmarkStdDev {ω σ n : ℝ} (hω : 0 < ω) (hn : -1 / ω < n) :
    HasDerivAt (fun t : ℝ ↦ -(σ * ω / 2) * (1 + ω * t)⁻¹ * (Real.sqrt (1 + ω * t))⁻¹)
      ((3 / 4 : ℝ) * σ * ω ^ 2 * ((1 + ω * n) ^ 2)⁻¹ * (Real.sqrt (1 + ω * n))⁻¹) n := by
  have hpos : 0 < 1 + ω * n := by
    have : -1 < ω * n := by nlinarith [div_mul_cancel₀ (-1 : ℝ) hω.ne']
    linarith
  have harg : HasDerivAt (fun t : ℝ ↦ 1 + ω * t) ω n := by
    simpa using ((hasDerivAt_id n).const_mul ω).const_add 1
  have hinv : HasDerivAt (fun t : ℝ ↦ (1 + ω * t)⁻¹) (-ω / (1 + ω * n) ^ 2) n := by
    convert harg.inv hpos.ne' using 1
  have hsqrt : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (1 + ω * t))⁻¹)
      (-(ω / 2) * (1 + ω * n)⁻¹ * (Real.sqrt (1 + ω * n))⁻¹) n := by
    have hs := (harg.sqrt hpos.ne').inv (Real.sqrt_pos.2 hpos).ne'
    convert hs using 1
    field_simp
    rw [Real.sq_sqrt hpos.le]
  have hmul := (hinv.const_mul (-(σ * ω / 2))).mul hsqrt
  convert hmul using 1
  have hsq : Real.sqrt (1 + ω * n) ^ 2 = 1 + ω * n := Real.sq_sqrt hpos.le
  field_simp [(Real.sqrt_pos.2 hpos).ne', hpos.ne']
  ring

private lemma continuousOn_sum_fin {ι E : Type*} [TopologicalSpace E] (s : Finset ι)
    {f : ι → E → ℝ} {S : Set E} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr fun x _ ↦ by simp [Finset.sum_insert ha]

/-- Continuity of `customerSubproblemObj` on `[0, ∞)` under `IsLearningStdDev`. -/
theorem continuousOn_customerSubproblemObj {m : ℕ} (d : ℝ) {h : ℝ → ℝ → ℝ} (q : Fin m → ℝ)
    (g : Fin m → ℝ) {σ : ℝ} (hh : IsLearningStdDev h) (hσ : 0 < σ) :
    ContinuousOn (customerSubproblemObj d h q g σ) (Set.Ici 0) := by
  have hh_cont : ContinuousOn (fun t ↦ h t σ) (Set.Ici 0) :=
    (hh.2.2.2.1 σ hσ).continuousOn
  refine (continuous_const.mul continuous_id).continuousOn.add ?_
  refine hh_cont.mul ?_
  refine continuousOn_sum_fin Finset.univ fun i _ ↦ continuousOn_const.mul ?_
  refine continuous_normalLoss.comp_continuousOn ?_
  exact continuousOn_const.div hh_cont fun t ht ↦ (hh.1 σ hσ t ht).ne'

/-- Continuity of `abstractObj(x, ·)` on `learningBox k b` under `IsLearningStdDev`. -/
theorem continuousOn_abstractObj_n {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ}
    (hh : ∀ j, IsLearningStdDev (h j)) (hσ : ∀ j, 0 < σ j)
    (x : EuclideanSpace ℝ (Fin m)) :
    ContinuousOn (fun n ↦ abstractObj e d r h q g σ x n) (learningBox k b) := by
  have heq : (fun n ↦ abstractObj e d r h q g σ x n) = fun n ↦
      e + inner ℝ r x +
        ∑ j : Fin k, customerSubproblemObj (d j) (h j) (q j) (fun i ↦ g j i x) (σ j) (n j) :=
    funext (abstractObj_eq_sum_customerSubproblemObj e d r h q g σ x)
  rw [heq]
  refine continuousOn_const.add (continuousOn_sum_fin Finset.univ fun j _ ↦ ?_)
  exact (continuousOn_customerSubproblemObj (d j) (q j) (fun i ↦ g j i x) (hh j)
    (hσ j)).comp (EuclideanSpace.proj j).continuous.continuousOn fun n hn ↦ (hn j).1

private lemma hasDerivAt_benchmarkStdDev_all {ω σ n : ℝ} (hω : 0 < ω) (hn : -1 / ω < n) :
    HasDerivAt (fun t : ℝ ↦ benchmarkStdDev ω t σ)
      (-(σ * ω / 2) * (1 + ω * n)⁻¹ * (Real.sqrt (1 + ω * n))⁻¹) n := by
  have hpos : 0 < 1 + ω * n := by
    have : -1 < ω * n := by nlinarith [div_mul_cancel₀ (-1 : ℝ) hω.ne']
    linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + ω * t) ω n := by
    simpa using ((hasDerivAt_id' n).const_mul ω).const_add 1
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + ω * t))
      (ω / (2 * Real.sqrt (1 + ω * n))) n := h1.sqrt hpos.ne'
  have hi := (h2.fun_inv (Real.sqrt_pos.2 hpos).ne').const_mul σ
  refine hi.congr_deriv ?_
  field_simp [(Real.sqrt_pos.2 hpos).ne', hpos.ne']
  rw [Real.sq_sqrt hpos.le]

private lemma hasDerivAt_customerSubproblem_benchmark {m : ℕ} (d ω σ : ℝ) (q g : Fin m → ℝ)
    {n : ℝ} (hω : 0 < ω) (hσ : 0 < σ) (hn : -1 / ω < n) :
    HasDerivAt (customerSubproblemObj d (benchmarkStdDev ω) q g σ)
      (d + (-(σ * ω / 2) * (1 + ω * n)⁻¹ * (Real.sqrt (1 + ω * n))⁻¹) *
        customerSumA (benchmarkStdDev ω) q g σ n) n := by
  have hpos : 0 < 1 + ω * n := by
    have : -1 < ω * n := by nlinarith [div_mul_cancel₀ (-1 : ℝ) hω.ne']
    linarith
  have hh_pos : 0 < benchmarkStdDev ω n σ := div_pos hσ (Real.sqrt_pos.2 hpos)
  let h0 : ℝ → ℝ := fun t ↦ benchmarkStdDev ω t σ
  let dh : ℝ := -(σ * ω / 2) * (1 + ω * n)⁻¹ * (Real.sqrt (1 + ω * n))⁻¹
  have hdh : HasDerivAt h0 dh n := hasDerivAt_benchmarkStdDev_all hω hn
  have hsum : HasDerivAt (fun t ↦ ∑ i : Fin m, q i * normalLoss (g i / h0 t))
      (∑ i : Fin m, q i * (cdf (gaussianReal 0 1) (g i / h0 n) *
        (-(g i * dh / h0 n ^ 2)))) n := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hdiv : HasDerivAt (fun t ↦ g i / h0 t) (-(g i * dh / h0 n ^ 2)) n :=
      ((hasDerivAt_const n (g i)).fun_div hdh hh_pos.ne').congr_deriv (by ring)
    exact ((hasDerivAt_normalLoss (g i / h0 n)).comp n hdiv).const_mul (q i)
  have hprod := hdh.fun_mul hsum
  have hd_lin : HasDerivAt (fun t ↦ d * t) d n := by
    simpa using (hasDerivAt_id' n).const_mul d
  have htot : HasDerivAt (customerSubproblemObj d (benchmarkStdDev ω) q g σ)
      (d + (dh * ∑ i : Fin m, q i * normalLoss (g i / h0 n) +
        h0 n * ∑ i : Fin m, q i * (cdf (gaussianReal 0 1) (g i / h0 n) *
          (-(g i * dh / h0 n ^ 2))))) n :=
    hd_lin.fun_add hprod
  refine htot.congr_deriv ?_
  rw [customerSumA_def]
  have hcancel : ∀ i : Fin m,
      dh * (q i * normalLoss (g i / h0 n)) +
        h0 n * (q i * (cdf (gaussianReal 0 1) (g i / h0 n) * (-(g i * dh / h0 n ^ 2)))) =
      dh * (q i * gaussianPDFReal 0 1 (g i / h0 n)) := fun i ↦ by
    have hnl : normalLoss (g i / h0 n) -
        (g i / h0 n) * cdf (gaussianReal 0 1) (g i / h0 n) =
        gaussianPDFReal 0 1 (g i / h0 n) :=
      normalLoss_sub_mul_cdf (g i / h0 n)
    calc dh * (q i * normalLoss (g i / h0 n)) +
          h0 n * (q i * (cdf (gaussianReal 0 1) (g i / h0 n) * (-(g i * dh / h0 n ^ 2))))
        = dh * q i * (normalLoss (g i / h0 n) -
            (g i / h0 n) * cdf (gaussianReal 0 1) (g i / h0 n)) := by
          field_simp [hh_pos.ne']
          ring
      _ = dh * (q i * gaussianPDFReal 0 1 (g i / h0 n)) := by rw [hnl]; ring
  congr 1
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hcancel i

private lemma hasDerivAt_deriv_customerSubproblem_benchmark {m : ℕ} (ω σ : ℝ) (q g : Fin m → ℝ)
    {n : ℝ} (hω : 0 < ω) (hσ : 0 < σ) (hn : -1 / ω < n) :
    HasDerivAt
      (fun t : ℝ ↦ (-(σ * ω / 2) * (1 + ω * t)⁻¹ * (Real.sqrt (1 + ω * t))⁻¹) *
        customerSumA (benchmarkStdDev ω) q g σ t)
      (((3 / 4 : ℝ) * σ * ω ^ 2 * ((1 + ω * n) ^ 2)⁻¹ * (Real.sqrt (1 + ω * n))⁻¹) *
          customerSumA (benchmarkStdDev ω) q g σ n +
        ((-(σ * ω / 2) * (1 + ω * n)⁻¹ * (Real.sqrt (1 + ω * n))⁻¹) ^ 2 /
          benchmarkStdDev ω n σ) *
          customerSumB (benchmarkStdDev ω) q g σ n) n := by
  have hpos : 0 < 1 + ω * n := by
    have : -1 < ω * n := by nlinarith [div_mul_cancel₀ (-1 : ℝ) hω.ne']
    linarith
  have hh_pos : 0 < benchmarkStdDev ω n σ := div_pos hσ (Real.sqrt_pos.2 hpos)
  let h0 : ℝ → ℝ := fun t ↦ benchmarkStdDev ω t σ
  let h1 : ℝ → ℝ := fun t ↦ -(σ * ω / 2) * (1 + ω * t)⁻¹ * (Real.sqrt (1 + ω * t))⁻¹
  let h2 : ℝ := (3 / 4 : ℝ) * σ * ω ^ 2 * ((1 + ω * n) ^ 2)⁻¹ * (Real.sqrt (1 + ω * n))⁻¹
  have hd1 : HasDerivAt h0 (h1 n) n := hasDerivAt_benchmarkStdDev_all hω hn
  have hd2 : HasDerivAt h1 h2 n := hasDerivAt_deriv_benchmarkStdDev hω hn
  have hA : HasDerivAt (fun t ↦ customerSumA (benchmarkStdDev ω) q g σ t)
      (∑ i : Fin m, q i * ((-(g i / h0 n) * gaussianPDFReal 0 1 (g i / h0 n)) *
        (-(g i * h1 n / h0 n ^ 2)))) n := by
    simp only [customerSumA_def]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hdiv : HasDerivAt (fun t ↦ g i / h0 t) (-(g i * h1 n / h0 n ^ 2)) n :=
      ((hasDerivAt_const n (g i)).fun_div hd1 hh_pos.ne').congr_deriv (by ring)
    have hpdf : HasDerivAt (gaussianPDFReal 0 1)
        ((-(g i / h0 n)) * gaussianPDFReal 0 1 (g i / h0 n)) (g i / h0 n) := by
      simpa [sub_zero, NNReal.coe_one, div_one] using
        TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 (g i / h0 n)
    exact (hpdf.comp n hdiv).const_mul (q i)
  have hprod := hd2.fun_mul hA
  refine hprod.congr_deriv ?_
  rw [customerSumB_def, Finset.mul_sum, Finset.mul_sum]
  dsimp [h0, h1, h2]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    field_simp [hh_pos.ne']

private lemma quadraticGrowth_1d_of_second_deriv_ge {φ φ' : ℝ → ℝ} {a b c x₀ : ℝ}
    (_hc : 0 < c) (hx₀ : x₀ ∈ Set.Icc a b)
    (hdiff₁ : ∀ t ∈ Set.Icc a b, HasDerivAt φ (φ' t) t)
    (hdiff₂ : ∀ t ∈ Set.Icc a b, ∃ d₂ : ℝ, HasDerivAt φ' d₂ t ∧ c ≤ d₂)
    (hx₀_min : ∀ y ∈ Set.Icc a b, φ x₀ ≤ φ y) :
    ∀ y ∈ Set.Icc a b, φ x₀ + (c / 2) * (y - x₀) ^ 2 ≤ φ y := by
  have hopt : ∀ y ∈ Set.Icc a b, 0 ≤ φ' x₀ * (y - x₀) := by
    intro y hy
    rcases lt_trichotomy y x₀ with hlt | rfl | hgt
    · have htend : Tendsto (fun t ↦ slope φ x₀ t) (𝓝[<] x₀) (𝓝 (φ' x₀)) :=
        (hasDerivAt_iff_tendsto_slope.1 (hdiff₁ x₀ hx₀)).mono_left
          (nhdsWithin_mono x₀ fun _ ht ↦ ne_of_lt ht)
      have hev : ∀ᶠ t in 𝓝[<] x₀, slope φ x₀ t ≤ 0 := by
        filter_upwards [Ioo_mem_nhdsLT hlt] with t ht
        have ht_mem : t ∈ Set.Icc a b := ⟨hy.1.trans ht.1.le, ht.2.le.trans hx₀.2⟩
        rw [slope_def_field]
        exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hx₀_min t ht_mem))
          (sub_neg.2 ht.2).le
      have hderiv_le : φ' x₀ ≤ 0 := le_of_tendsto htend hev
      exact mul_nonneg_of_nonpos_of_nonpos hderiv_le (sub_nonpos.2 hlt.le)
    · simp
    · have htend : Tendsto (fun t ↦ slope φ x₀ t) (𝓝[>] x₀) (𝓝 (φ' x₀)) :=
        (hasDerivAt_iff_tendsto_slope.1 (hdiff₁ x₀ hx₀)).mono_left
          (nhdsWithin_mono x₀ fun _ ht ↦ ne_of_gt ht)
      have hev : ∀ᶠ t in 𝓝[>] x₀, 0 ≤ slope φ x₀ t := by
        filter_upwards [Ioo_mem_nhdsGT hgt] with t ht
        have ht_mem : t ∈ Set.Icc a b := ⟨hx₀.1.trans ht.1.le, ht.2.le.trans hy.2⟩
        rw [slope_def_field]
        exact div_nonneg (sub_nonneg.2 (hx₀_min t ht_mem)) (sub_pos.2 ht.1).le
      have hderiv_ge : 0 ≤ φ' x₀ := ge_of_tendsto htend hev
      exact mul_nonneg hderiv_ge (sub_nonneg.2 hgt.le)
  intro y hy
  have hlow : φ x₀ + φ' x₀ * (y - x₀) + (c / 2) * (y - x₀) ^ 2 ≤ φ y := by
    let ψ : ℝ → ℝ := fun t ↦ φ t - φ x₀ - φ' x₀ * (t - x₀) - (c / 2) * (t - x₀) ^ 2
    let ψ' : ℝ → ℝ := fun t ↦ φ' t - φ' x₀ - c * (t - x₀)
    have hψ_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt ψ (ψ' t) t := fun t ht ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ φ' x₀ * (s - x₀)) (φ' x₀) t := by
        simpa using ((hasDerivAt_id' t).sub_const x₀).const_mul (φ' x₀)
      have hsq : HasDerivAt (fun s : ℝ ↦ (c / 2) * (s - x₀) ^ 2) (c * (t - x₀)) t := by
        have h := (((hasDerivAt_id' t).sub_const x₀).fun_pow 2).const_mul (c / 2)
        exact h.congr_deriv (by simp; ring)
      exact (((hdiff₁ t ht).sub_const (φ x₀)).fun_sub hlin).fun_sub hsq
    rcases lt_trichotomy y x₀ with hlt | rfl | hgt
    · have hseg1 : Set.Icc y x₀ ⊆ Set.Icc a b := fun t ht ↦ ⟨hy.1.trans ht.1, ht.2.trans hx₀.2⟩
      obtain ⟨ξ, hξ, hslope1⟩ := exists_hasDerivAt_eq_slope ψ ψ' hlt
        (fun t ht ↦ (hψ_deriv t (hseg1 ht)).continuousAt.continuousWithinAt)
        fun t ht ↦ hψ_deriv t (hseg1 (Ioo_subset_Icc_self ht))
      have hseg2 : Set.Icc ξ x₀ ⊆ Set.Icc a b := fun t ht ↦ hseg1 ⟨hξ.1.le.trans ht.1, ht.2⟩
      have hψ'_deriv : ∀ t ∈ Set.Icc ξ x₀, ∃ d₂, HasDerivAt ψ' d₂ t ∧ 0 ≤ d₂ := fun t ht ↦ by
        obtain ⟨d₂, hd₂, hcd⟩ := hdiff₂ t (hseg2 ht)
        refine ⟨d₂ - c, ?_, sub_nonneg.2 hcd⟩
        have hc_lin : HasDerivAt (fun s : ℝ ↦ c * (s - x₀)) c t := by
          simpa using ((hasDerivAt_id' t).sub_const x₀).const_mul c
        exact (hd₂.sub_const (φ' x₀)).fun_sub hc_lin
      choose d₂ hd₂ hd₂_nn using hψ'_deriv
      obtain ⟨η, hη, hslope2⟩ := exists_hasDerivAt_eq_slope ψ' (fun t ↦ if h : t ∈ Set.Icc ξ x₀
          then d₂ t h else 0) hξ.2
        (fun t ht ↦ (hd₂ t ht).continuousAt.continuousWithinAt)
        fun t ht ↦ by
          have ht_mem : t ∈ Set.Icc ξ x₀ := Ioo_subset_Icc_self ht
          exact (hd₂ t ht_mem).congr_deriv (by simp only [ht_mem, ↓reduceDIte])
      have hη_mem : η ∈ Set.Icc ξ x₀ := Ioo_subset_Icc_self hη
      have hψ'x₀ : ψ' x₀ = 0 := by simp [ψ']
      have hd₂_nonneg : 0 ≤ (ψ' x₀ - ψ' ξ) / (x₀ - ξ) := by
        rw [← hslope2]
        simp only [hη_mem, ↓reduceDIte]
        exact hd₂_nn η hη_mem
      have hψ'ξ_le : ψ' ξ ≤ 0 := by
        rw [hψ'x₀, zero_sub] at hd₂_nonneg
        have hden : 0 < x₀ - ξ := sub_pos.2 hξ.2
        have hneg : 0 ≤ -ψ' ξ := by
          simpa [div_mul_cancel₀ _ hden.ne'] using mul_le_mul_of_nonneg_right hd₂_nonneg hden.le
        linarith
      have hψx₀ : ψ x₀ = 0 := by simp [ψ]
      have hslope_eq : (ψ x₀ - ψ y) / (x₀ - y) = ψ' ξ := hslope1.symm
      rw [hψx₀, zero_sub] at hslope_eq
      have hψy_nn : 0 ≤ ψ y := by
        have h1 : (-ψ y) / (x₀ - y) ≤ 0 := hslope_eq.symm ▸ hψ'ξ_le
        have hden : 0 < x₀ - y := sub_pos.2 hlt
        have hneg : -ψ y ≤ 0 := by
          simpa [div_mul_cancel₀ _ hden.ne'] using mul_le_mul_of_nonneg_right h1 hden.le
        linarith
      dsimp [ψ] at hψy_nn
      linarith
    · simp
    · have hseg1 : Set.Icc x₀ y ⊆ Set.Icc a b := fun t ht ↦ ⟨hx₀.1.trans ht.1, ht.2.trans hy.2⟩
      obtain ⟨ξ, hξ, hslope1⟩ := exists_hasDerivAt_eq_slope ψ ψ' hgt
        (fun t ht ↦ (hψ_deriv t (hseg1 ht)).continuousAt.continuousWithinAt)
        fun t ht ↦ hψ_deriv t (hseg1 (Ioo_subset_Icc_self ht))
      have hseg2 : Set.Icc x₀ ξ ⊆ Set.Icc a b := fun t ht ↦ hseg1 ⟨ht.1, ht.2.trans hξ.2.le⟩
      have hψ'_deriv : ∀ t ∈ Set.Icc x₀ ξ, ∃ d₂, HasDerivAt ψ' d₂ t ∧ 0 ≤ d₂ := fun t ht ↦ by
        obtain ⟨d₂, hd₂, hcd⟩ := hdiff₂ t (hseg2 ht)
        refine ⟨d₂ - c, ?_, sub_nonneg.2 hcd⟩
        have hc_lin : HasDerivAt (fun s : ℝ ↦ c * (s - x₀)) c t := by
          simpa using ((hasDerivAt_id' t).sub_const x₀).const_mul c
        exact (hd₂.sub_const (φ' x₀)).fun_sub hc_lin
      choose d₂ hd₂ hd₂_nn using hψ'_deriv
      obtain ⟨η, hη, hslope2⟩ := exists_hasDerivAt_eq_slope ψ' (fun t ↦ if h : t ∈ Set.Icc x₀ ξ
          then d₂ t h else 0) hξ.1
        (fun t ht ↦ (hd₂ t ht).continuousAt.continuousWithinAt)
        fun t ht ↦ by
          have ht_mem : t ∈ Set.Icc x₀ ξ := Ioo_subset_Icc_self ht
          exact (hd₂ t ht_mem).congr_deriv (by simp only [ht_mem, ↓reduceDIte])
      have hη_mem : η ∈ Set.Icc x₀ ξ := Ioo_subset_Icc_self hη
      have hψ'x₀ : ψ' x₀ = 0 := by simp [ψ']
      have hd₂_nonneg : 0 ≤ (ψ' ξ - ψ' x₀) / (ξ - x₀) := by
        rw [← hslope2]
        simp only [hη_mem, ↓reduceDIte]
        exact hd₂_nn η hη_mem
      have hψ'ξ_ge : 0 ≤ ψ' ξ := by
        rw [hψ'x₀, sub_zero] at hd₂_nonneg
        have hden : 0 < ξ - x₀ := sub_pos.2 hξ.1
        simpa [div_mul_cancel₀ _ hden.ne'] using mul_le_mul_of_nonneg_right hd₂_nonneg hden.le
      have hψx₀ : ψ x₀ = 0 := by simp [ψ]
      have hslope_eq : (ψ y - ψ x₀) / (y - x₀) = ψ' ξ := hslope1.symm
      rw [hψx₀, sub_zero] at hslope_eq
      have hψy_nn : 0 ≤ ψ y := by
        have h1 : 0 ≤ ψ y / (y - x₀) := hslope_eq.symm ▸ hψ'ξ_ge
        have hden : 0 < y - x₀ := sub_pos.2 hgt
        simpa [div_mul_cancel₀ _ hden.ne'] using mul_le_mul_of_nonneg_right h1 hden.le
      dsimp [ψ] at hψy_nn
      linarith
  linarith [hopt y hy]

/-- Global quadratic growth of `abstractObj(x, ·)` on `learningBox k b` under
`benchmarkStdDev`. -/
theorem hasQuadraticGrowthAt_abstractObj_benchmark {m k : ℕ} [Nonempty (Fin m)] (e b : ℝ)
    (hb : 0 ≤ b) (d : Fin k → ℝ) (r : EuclideanSpace ℝ (Fin m)) {ω σ : Fin k → ℝ}
    (hω : ∀ j, 0 < ω j) (hσ : ∀ j, 0 < σ j) {q : Fin k → Fin m → ℝ}
    (hq : ∀ j i, 0 < q j i) (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ∃ nStar ∈ learningBox k b,
      (∀ n ∈ learningBox k b, abstractObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ x nStar ≤
        abstractObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ x n) ∧
      HasQuadraticGrowthAt
        (fun n ↦ (abstractObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ x n : EReal) +
          VariationalAnalysis.charIndicator (learningBox k b) n)
        (learningBox k b) nStar := by
  let h : Fin k → ℝ → ℝ → ℝ := fun j ↦ benchmarkStdDev (ω j)
  have hh : ∀ j, IsLearningStdDev (h j) := fun j ↦ isLearningStdDev_benchmarkStdDev (hω j)
  let F : EuclideanSpace ℝ (Fin k) → ℝ := fun n ↦ abstractObj e d r h q g σ x n
  have hF_cont : ContinuousOn F (learningBox k b) :=
    continuousOn_abstractObj_n e b d r q g hh hσ x
  obtain ⟨nStar, hnStar_mem, hnStar_min⟩ :=
    (isCompact_learningBox k b).exists_isMinOn (nonempty_learningBox hb) hF_cont
  refine ⟨nStar, hnStar_mem, fun n hn ↦ hnStar_min hn, hnStar_mem,
    EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, VariationalAnalysis.charIndicator_ne_bot _ _⟩, ?_,
    ?_⟩
  · simp [VariationalAnalysis.charIndicator_of_mem hnStar_mem]
  · by_cases hk : k = 0
    · subst hk
      refine ⟨1, zero_lt_one, 1, zero_lt_one, fun n ⟨hn, _⟩ ↦ ?_⟩
      have heq : n = nStar := Subsingleton.elim n nStar
      subst heq
      simp
    · have hk_ne : (Finset.univ : Finset (Fin k)).Nonempty := by
        rw [Finset.univ_nonempty_iff]
        exact ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
      let h2b : Fin k → ℝ := fun j ↦
        (3 / 4 : ℝ) * σ j * ω j ^ 2 * ((1 + ω j * b) ^ 2)⁻¹ *
          (Real.sqrt (1 + ω j * b))⁻¹
      let Amin : Fin k → ℝ := fun j ↦
        ∑ i : Fin m, q j i * gaussianPDFReal 0 1 (|g j i x| / h j b (σ j))
      let cj : Fin k → ℝ := fun j ↦ h2b j * Amin j
      have hcj_pos : ∀ j, 0 < cj j := fun j ↦ by
        have hωj := hω j
        have hσj := hσ j
        have h1 : 0 < 1 + ω j * b := by positivity
        have hh2b : 0 < h2b j := by dsimp [h2b]; positivity
        have hAmin : 0 < Amin j := Finset.sum_pos
          (fun i _ ↦ mul_pos (hq j i) (gaussianPDFReal_pos 0 1 _ one_ne_zero))
          Finset.univ_nonempty
        exact mul_pos hh2b hAmin
      let cMin : ℝ := Finset.univ.inf' hk_ne cj
      have hcMin_pos : 0 < cMin := (Finset.lt_inf'_iff hk_ne).2 fun j _ ↦ hcj_pos j
      have hcoord : ∀ j : Fin k, ∀ y ∈ Set.Icc 0 b,
          customerSubproblemObj (d j) (h j) (q j) (fun i ↦ g j i x) (σ j) (nStar j) +
            (cj j / 2) * (y - nStar j) ^ 2 ≤
          customerSubproblemObj (d j) (h j) (q j) (fun i ↦ g j i x) (σ j) y := by
        intro j y hy
        let φj := customerSubproblemObj (d j) (h j) (q j) (fun i ↦ g j i x) (σ j)
        let φj' : ℝ → ℝ := fun t ↦ d j +
          (-(σ j * ω j / 2) * (1 + ω j * t)⁻¹ * (Real.sqrt (1 + ω j * t))⁻¹) *
            customerSumA (h j) (q j) (fun i ↦ g j i x) (σ j) t
        have hIcc_pos : ∀ t ∈ Set.Icc 0 b, -1 / ω j < t := fun t ht ↦ by
          have hωj := hω j
          have hneg : -1 / ω j < 0 := div_neg_of_neg_of_pos (by norm_num) hωj
          exact hneg.trans_le ht.1
        refine quadraticGrowth_1d_of_second_deriv_ge (hcj_pos j) (hnStar_mem j)
          (fun t ht ↦ hasDerivAt_customerSubproblem_benchmark (d j) (ω j) (σ j) (q j)
            (fun i ↦ g j i x) (hω j) (hσ j) (hIcc_pos t ht))
          (fun t ht ↦ ?_) (fun t ht ↦ ?_) y hy
        · refine ⟨_, (hasDerivAt_deriv_customerSubproblem_benchmark (ω j) (σ j) (q j)
            (fun i ↦ g j i x) (hω j) (hσ j) (hIcc_pos t ht)).const_add (d j), ?_⟩
          have hωj := hω j
          have hσj := hσ j
          have ht1 : 0 < 1 + ω j * t := by have := ht.1; positivity
          have hb1 : 0 < 1 + ω j * b := by positivity
          have htb : 1 + ω j * t ≤ 1 + ω j * b := by nlinarith [ht.2]
          have hh2_ge : h2b j ≤ (3 / 4 : ℝ) * σ j * ω j ^ 2 * ((1 + ω j * t) ^ 2)⁻¹ *
              (Real.sqrt (1 + ω j * t))⁻¹ := by
            have hinv_sq : ((1 + ω j * b) ^ 2)⁻¹ ≤ ((1 + ω j * t) ^ 2)⁻¹ :=
              inv_anti₀ (by positivity) (pow_le_pow_left₀ ht1.le htb 2)
            have hinv_rt : (Real.sqrt (1 + ω j * b))⁻¹ ≤ (Real.sqrt (1 + ω j * t))⁻¹ :=
              inv_anti₀ (Real.sqrt_pos.2 ht1) (Real.sqrt_le_sqrt htb)
            have hprod : ((1 + ω j * b) ^ 2)⁻¹ * (Real.sqrt (1 + ω j * b))⁻¹ ≤
                ((1 + ω j * t) ^ 2)⁻¹ * (Real.sqrt (1 + ω j * t))⁻¹ :=
              mul_le_mul hinv_sq hinv_rt (by positivity) (by positivity)
            dsimp [h2b]
            nlinarith [show 0 ≤ (3 / 4 : ℝ) * σ j * ω j ^ 2 by positivity]
          have hA_ge : Amin j ≤ customerSumA (h j) (q j) (fun i ↦ g j i x) (σ j) t := by
            simp only [Amin, customerSumA_def]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            refine mul_le_mul_of_nonneg_left ?_ (hq j i).le
            have hht_pos : 0 < h j t (σ j) := (hh j).1 (σ j) hσj t ht.1
            have hhb_pos : 0 < h j b (σ j) := (hh j).1 (σ j) hσj b hb
            have hhb_le : h j b (σ j) ≤ h j t (σ j) := (hh j).2.2.1 (σ j) hσj ht.1 hb ht.2
            have habs_le : |g j i x / h j t (σ j)| ≤ |g j i x| / h j b (σ j) := by
              rw [abs_div, abs_of_pos hht_pos]
              exact div_le_div_of_nonneg_left (abs_nonneg _) hhb_pos hhb_le
            have heven : gaussianPDFReal 0 1 (g j i x / h j t (σ j)) =
                gaussianPDFReal 0 1 |g j i x / h j t (σ j)| := by
              rcases le_total 0 (g j i x / h j t (σ j)) with hnn | hnp
              · rw [abs_of_nonneg hnn]
              · rw [abs_of_nonpos hnp, TauCeti.Probability.gaussianPDFReal_zero_neg]
            rw [heven]
            exact TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1
              (abs_nonneg _) (div_nonneg (abs_nonneg _) hhb_pos.le) habs_le
          have hB_nn : 0 ≤ customerSumB (h j) (q j) (fun i ↦ g j i x) (σ j) t :=
            customerSumB_nonneg (h j) (fun i ↦ (hq j i).le) (fun i ↦ g j i x) (σ j) t
          have h2_nn : 0 ≤ (-(σ j * ω j / 2) * (1 + ω j * t)⁻¹ * (Real.sqrt (1 + ω j * t))⁻¹) ^ 2 /
              h j t (σ j) * customerSumB (h j) (q j) (fun i ↦ g j i x) (σ j) t :=
            mul_nonneg (div_nonneg (sq_nonneg _) ((hh j).1 (σ j) hσj t ht.1).le) hB_nn
          have hAmin_nn : 0 ≤ Amin j := Finset.sum_nonneg fun i _ ↦
            mul_nonneg (hq j i).le (gaussianPDFReal_nonneg 0 1 _)
          have hmul : cj j ≤
              (3 / 4 : ℝ) * σ j * ω j ^ 2 * ((1 + ω j * t) ^ 2)⁻¹ *
                (Real.sqrt (1 + ω j * t))⁻¹ *
                customerSumA (h j) (q j) (fun i ↦ g j i x) (σ j) t :=
            mul_le_mul hh2_ge hA_ge hAmin_nn (by positivity)
          linarith
        · let n' : EuclideanSpace ℝ (Fin k) :=
            WithLp.toLp 2 (Function.update (fun l ↦ nStar l) j t)
          have hn'_mem : n' ∈ learningBox k b := fun l ↦ by
            by_cases hlj : l = j
            · subst hlj; simpa [n'] using ht
            · simpa [n', hlj] using hnStar_mem l
          have hmin := hnStar_min hn'_mem
          simp only [F, abstractObj_eq_sum_customerSubproblemObj] at hmin
          have hsum_le := add_le_add_iff_left (e + inner ℝ r x) |>.1 hmin
          have hother : ∀ l : Fin k, l ≠ j →
              customerSubproblemObj (d l) (h l) (q l) (fun i ↦ g l i x) (σ l) (n' l) =
              customerSubproblemObj (d l) (h l) (q l) (fun i ↦ g l i x) (σ l) (nStar l) :=
            fun l hlj ↦ by simp [n', hlj]
          have hj_eq : n' j = t := by simp [n']
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase (Finset.univ : Finset (Fin k)) _ (Finset.mem_univ j)] at hsum_le
          have htail : ∑ l ∈ Finset.univ.erase j,
              customerSubproblemObj (d l) (h l) (q l) (fun i ↦ g l i x) (σ l) (n' l) =
              ∑ l ∈ Finset.univ.erase j,
              customerSubproblemObj (d l) (h l) (q l) (fun i ↦ g l i x) (σ l) (nStar l) :=
            Finset.sum_congr rfl fun l hl ↦ hother l (Finset.ne_of_mem_erase hl)
          rw [htail, hj_eq] at hsum_le
          linarith
      refine ⟨1, zero_lt_one, cMin, hcMin_pos, fun n ⟨hn_mem, _⟩ ↦ ?_⟩
      simp only [VariationalAnalysis.charIndicator_of_mem hnStar_mem,
        VariationalAnalysis.charIndicator_of_mem hn_mem, add_zero,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hcoord_cMin : ∀ j : Fin k,
          customerSubproblemObj (d j) (h j) (q j) (fun i ↦ g j i x) (σ j) (nStar j) +
            (cMin / 2) * (n j - nStar j) ^ 2 ≤
          customerSubproblemObj (d j) (h j) (q j) (fun i ↦ g j i x) (σ j) (n j) := fun j ↦ by
        have hcj_ge : cMin ≤ cj j := Finset.inf'_le _ (Finset.mem_univ j)
        have h1 := hcoord j (n j) (hn_mem j)
        have h2 : (cMin / 2) * (n j - nStar j) ^ 2 ≤ (cj j / 2) * (n j - nStar j) ^ 2 := by
          gcongr
        linarith
      have hsum_all := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hcoord_cMin j
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_all
      have hnorm_sq : ‖n - nStar‖ ^ 2 = ∑ j : Fin k, (n j - nStar j) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Real.norm_eq_abs]
      change abstractObj e d r h q g σ x nStar + cMin / 2 * ‖n - nStar‖ ^ 2 ≤
        abstractObj e d r h q g σ x n
      rw [abstractObj_eq_sum_customerSubproblemObj, abstractObj_eq_sum_customerSubproblemObj,
        hnorm_sq]
      linarith

/-- Under `benchmarkStdDev`, the exact objective `F(x, ·) + i_N` is unconditionally a
subdifferential KL function (`VariationalAnalysis.IsSubdiffKLFun`). -/
theorem isSubdiffKLFun_abstractObj_benchmark {m k : ℕ} [Nonempty (Fin m)] (e b : ℝ)
    (hb : 0 ≤ b) (d : Fin k → ℝ) (r : EuclideanSpace ℝ (Fin m)) {ω σ : Fin k → ℝ}
    (hω : ∀ j, 0 < ω j) (hσ : ∀ j, 0 < σ j) {q : Fin k → Fin m → ℝ}
    (hq : ∀ j i, 0 < q j i) (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun n : EuclideanSpace ℝ (Fin k) ↦
        (abstractObj e d r (fun j ↦ benchmarkStdDev (ω j)) q g σ x n : EReal) +
          VariationalAnalysis.charIndicator (learningBox k b) n) := by
  let h : Fin k → ℝ → ℝ → ℝ := fun j ↦ benchmarkStdDev (ω j)
  have hh : ∀ j, IsLearningStdDev (h j) := fun j ↦ isLearningStdDev_benchmarkStdDev (hω j)
  obtain ⟨nStar, _, hnStar_min, hqg⟩ :=
    hasQuadraticGrowthAt_abstractObj_benchmark e b hb d r hω hσ hq g x
  have hstrict : StrictConvexOn ℝ (learningBox k b) (fun n ↦ abstractObj e d r h q g σ x n) :=
    let horig := strictConvexOn_abstractObj_n e d r h q g σ x hh hσ hq
    ⟨convex_learningBox k b, fun n₁ hn₁ n₂ hn₂ hne a b ha hb hab ↦
      horig.2 (fun j ↦ (hn₁ j).1) (fun j ↦ (hn₂ j).1) hne ha hb hab⟩
  exact isSubdiffKLFun_of_strictConvexOn_hasQuadraticGrowthAt (convex_learningBox k b) hstrict
    hnStar_min hqg

end Papers.arxiv_2609_37489
