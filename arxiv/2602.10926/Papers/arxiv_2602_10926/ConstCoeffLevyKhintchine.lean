module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Linear Operators on
   Polynomials and $K$-Positivity Preserver -- A journey from analysis to algebra and back",
   arXiv:2602.10926 (v1), https://arxiv.org/abs/2602.10926. Original paper copyright (c) 2026
   Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2602_10926.ConstCoeffSemigroups

import PaperLib.Probability.LevyProcess.LevyKhintchineDecomp
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Papers.arxiv_2602_10926.ConstCoeffLevyMoments
import Papers.arxiv_2602_10926.ConstCoeffLevyTaylor
import Papers.arxiv_2602_10926.MomentsBasic
import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Distributions.CompoundPoisson.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Lévy–Khintchine Formula and Constant-Coefficient Semigroup Generators

Formalization of Chapter 8 (Theorem 108 in Section 8.2 and
Theorem 115 in Section 8.3) of Philipp J. di Dio, *Linear Operators on
Polynomials and $K$-Positivity Preserver -- A journey from analysis to algebra and back*
(`arXiv:2602.10926v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2602.10926».euclideanNorm`, `Papers.«arxiv-2602.10926».rnCharFun`,
  `Papers.«arxiv-2602.10926».ballLevyKernel`, `Papers.«arxiv-2602.10926».ballLevyExponent`:
  Euclidean $\ell^2$ norm, characteristic function, and unit-ball-truncated Lévy–Khintchine jump
  kernel and exponent on $\mathbb{R}^n$ (`Fin n → ℝ`).
- `Papers.«arxiv-2602.10926».isInfinitelyDivisibleMeasure_zero`,
  `Papers.«arxiv-2602.10926».zero_not_exists_levyKhintchine_exp`,
  `Papers.«arxiv-2602.10926».isInfinitelyDivisibleMeasure_two_smul_dirac_zero`,
  `Papers.«arxiv-2602.10926».two_smul_dirac_zero_not_exists_levyKhintchine_exp`,
  `Papers.«arxiv-2602.10926».stdGaussianRn_not_exists_self_jump_levyKhintchine`,
  `Papers.«arxiv-2602.10926».volume_not_integrable_ballLevyKernel`: counterexamples documenting the
  statement conditions for Theorem 108.
- `Papers.«arxiv-2602.10926».levyKhintchineFormula_prob_iff`,
  `Papers.«arxiv-2602.10926».levyKhintchineFormula_iff`,
  `Papers.«arxiv-2602.10926».levyKhintchineFormula_log_iff`: the multivariate Lévy–Khintchine
  characterization with unit-ball truncation (Theorem 108).
- `Papers.«arxiv-2602.10926».HasConstCoeffLevyKhintchineRepr`,
  `Papers.«arxiv-2602.10926».constCoeffGenOfSeq`,
  `Papers.«arxiv-2602.10926».mainPosGenerators`,
  `Papers.«arxiv-2602.10926».mem_constCoeffPosGenCone_iff_hasConstCoeffLevyKhintchineRepr`,
  `Papers.«arxiv-2602.10926».constCoeffGenOfSeq_mem_posGenCone_iff`: complete Lévy–Khintchine
  characterization of $\mathfrak{d}_{c,+}$ (Theorem 115).

## Source correspondence

Chapter 8, lines 4174–4191 (Theorem 108)
and lines 4389–4480 (Theorem 115) of `arXiv:2602.10926v1`.

See `README.md#formalization-notes` for notes on Theorem 108.
-/

public section
noncomputable section
namespace Papers.arxiv_2602_10926

open Filter MeasureTheory MvPolynomial ProbabilityTheory Set Topology
open scoped ENNReal Matrix MeasureTheory MvPowerSeries.WithPiTopology NNReal ProbabilityTheory
  RealInnerProductSpace

/-! ### 1. Euclidean Norm, Characteristic Function, and Unit-Ball Lévy Kernel on $\mathbb{R}^n$ -/

section EuclideanAndKernel
variable {n : ℕ}

private abbrev eucEquiv (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) :=
  EuclideanSpace.equiv (Fin n) ℝ

private abbrev toEucMeasEquiv (n : ℕ) : (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
  (eucEquiv n).symm.toHomeomorph.toMeasurableEquiv

private abbrev fromEucMeasEquiv (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃ᵐ (Fin n → ℝ) :=
  (eucEquiv n).toHomeomorph.toMeasurableEquiv

private lemma toEucMeasEquiv_apply (x : Fin n → ℝ) :
    toEucMeasEquiv n x = WithLp.toLp 2 x := by rfl

private lemma fromEucMeasEquiv_apply (z : EuclideanSpace ℝ (Fin n)) :
    fromEucMeasEquiv n z = z.ofLp := by rfl

/-- The Euclidean $\ell^2$ norm $\|x\|_2 = \sqrt{\sum_{i=1}^n x_i^2}$ on `Fin n → ℝ`. -/
@[nolint defsWithUnderscore]
def euclideanNorm (x : Fin n → ℝ) : ℝ :=
  ‖WithLp.toLp 2 x‖

/-- Definitional formula for `euclideanNorm`. -/
theorem euclideanNorm_def (x : Fin n → ℝ) :
    euclideanNorm x = ‖WithLp.toLp 2 x‖ := by rfl

@[simp, grind =]
theorem euclideanNorm_zero : euclideanNorm (0 : Fin n → ℝ) = 0 := by
  simp [euclideanNorm_def]

/-- Nonnegativity of `euclideanNorm`. -/
theorem euclideanNorm_nonneg (x : Fin n → ℝ) : 0 ≤ euclideanNorm x :=
  norm_nonneg _

@[simp, grind =]
theorem euclideanNorm_eq_zero_iff {x : Fin n → ℝ} :
    euclideanNorm x = 0 ↔ x = 0 := by
  rw [euclideanNorm_def, norm_eq_zero]
  exact ⟨congrArg WithLp.ofLp, fun h ↦ by subst h; rfl⟩

/-- Squared Euclidean norm as sum of coordinate squares: $\|x\|_2^2 = \sum_i x_i^2$. -/
theorem euclideanNorm_sq_eq (x : Fin n → ℝ) :
    euclideanNorm x ^ 2 = ∑ i : Fin n, x i ^ 2 := by
  rw [euclideanNorm_def, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- Continuity of `euclideanNorm` on `Fin n → ℝ`. -/
@[fun_prop]
theorem continuous_euclideanNorm : Continuous (euclideanNorm (n := n)) :=
  continuous_norm.comp (eucEquiv n).symm.continuous

/-- Each coordinate is bounded in absolute value by `euclideanNorm`. -/
theorem abs_apply_le_euclideanNorm (x : Fin n → ℝ) (i : Fin n) :
    |x i| ≤ euclideanNorm x := by
  have hsq : |x i| ^ 2 ≤ euclideanNorm x ^ 2 := by
    rw [sq_abs, euclideanNorm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
  nlinarith [abs_nonneg (x i), euclideanNorm_nonneg x]

private lemma inner_toLp_eq_dotProduct (x t : Fin n → ℝ) :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 t⟫ = t ⬝ᵥ x := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- The Fourier characteristic function $\widehat{\mu}(t) = \int_{\mathbb{R}^n} e^{i t \cdot x}
\,\mathrm{d}\mu(x)$ of a Borel measure $\mu$ on `Fin n → ℝ`. -/
@[nolint defsWithUnderscore]
def rnCharFun (μ : Measure (Fin n → ℝ)) (t : Fin n → ℝ) : ℂ :=
  ∫ x : Fin n → ℝ, Complex.exp (((t ⬝ᵥ x : ℝ) : ℂ) * Complex.I) ∂μ

/-- Definitional formula for `rnCharFun`. -/
theorem rnCharFun_def (μ : Measure (Fin n → ℝ)) (t : Fin n → ℝ) :
    rnCharFun μ t = ∫ x : Fin n → ℝ, Complex.exp (((t ⬝ᵥ x : ℝ) : ℂ) * Complex.I) ∂μ := by rfl

@[simp, grind =]
theorem rnCharFun_zero_right (μ : Measure (Fin n → ℝ)) :
    rnCharFun μ 0 = (μ.real Set.univ : ℂ) := by
  simp [rnCharFun_def, Complex.real_smul]

@[simp, grind =]
theorem rnCharFun_zero_measure (t : Fin n → ℝ) :
    rnCharFun (0 : Measure (Fin n → ℝ)) t = 0 := by
  simp [rnCharFun_def]

/-- Bridge between `rnCharFun` on `Fin n → ℝ` and `MeasureTheory.charFun` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem rnCharFun_eq_charFun_map (μ : Measure (Fin n → ℝ)) (t : Fin n → ℝ) :
    rnCharFun μ t = charFun (μ.map (WithLp.toLp 2)) (WithLp.toLp 2 t) := by
  rw [show (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) = toEucMeasEquiv n from rfl,
    charFun_apply, (toEucMeasEquiv n).measurableEmbedding.integral_map]
  simp_rw [toEucMeasEquiv_apply, inner_toLp_eq_dotProduct, rnCharFun_def]

/-- The unit-ball-compensated Lévy–Khintchine integrand
$e^{i t \cdot x} - 1 - i (t \cdot x) \chi_{\|x\|_2 < 1}(x)$ on `Fin n → ℝ`. -/
@[nolint defsWithUnderscore]
def ballLevyKernel (t x : Fin n → ℝ) : ℂ :=
  Complex.exp (((t ⬝ᵥ x : ℝ) : ℂ) * Complex.I) - 1 -
    ((((t ⬝ᵥ x) * {y : Fin n → ℝ | euclideanNorm y < 1}.indicator 1 x : ℝ) : ℂ) * Complex.I)

/-- Definitional formula for `ballLevyKernel`. -/
theorem ballLevyKernel_def (t x : Fin n → ℝ) :
    ballLevyKernel t x =
      Complex.exp (((t ⬝ᵥ x : ℝ) : ℂ) * Complex.I) - 1 -
        ((((t ⬝ᵥ x) * {y : Fin n → ℝ | euclideanNorm y < 1}.indicator 1 x : ℝ) : ℂ) *
          Complex.I) := by rfl

@[simp, grind =]
theorem ballLevyKernel_zero_left (x : Fin n → ℝ) :
    ballLevyKernel 0 x = 0 := by
  simp [ballLevyKernel_def]

@[simp, grind =]
theorem ballLevyKernel_zero_right (t : Fin n → ℝ) :
    ballLevyKernel t 0 = 0 := by
  simp [ballLevyKernel_def]

/-- The unit-ball-compensated Lévy–Khintchine characteristic exponent
$i (t \cdot b) - \frac{1}{2} t^T \Sigma t + \int \mathrm{ballLevyKernel}(t, x)\,\mathrm{d}\nu(x)$
on `Fin n → ℝ`. -/
@[nolint defsWithUnderscore]
def ballLevyExponent (b : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (ν : Measure (Fin n → ℝ)) (t : Fin n → ℝ) : ℂ :=
  ((t ⬝ᵥ b : ℝ) : ℂ) * Complex.I -
    (((1 / 2 : ℝ) * (t ⬝ᵥ S.mulVec t) : ℝ) : ℂ) +
    ∫ x : Fin n → ℝ, ballLevyKernel t x ∂ν

/-- Definitional formula for `ballLevyExponent`. -/
theorem ballLevyExponent_def (b : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (ν : Measure (Fin n → ℝ)) (t : Fin n → ℝ) :
    ballLevyExponent b S ν t =
      ((t ⬝ᵥ b : ℝ) : ℂ) * Complex.I -
        (((1 / 2 : ℝ) * (t ⬝ᵥ S.mulVec t) : ℝ) : ℂ) +
        ∫ x : Fin n → ℝ, ballLevyKernel t x ∂ν := by rfl

@[simp, grind =]
theorem ballLevyExponent_zero (b : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (ν : Measure (Fin n → ℝ)) :
    ballLevyExponent b S ν 0 = 0 := by
  simp [ballLevyExponent_def]

private def compensatorShiftEuc (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ({w : EuclideanSpace ℝ (Fin n) | ‖w‖ < 1}.indicator (fun _ ↦ (1 : ℝ)) z -
    1 / (1 + ‖z‖ ^ 2)) • z

private lemma measurable_compensatorShiftEuc :
    Measurable (compensatorShiftEuc (n := n)) := by
  have hs : MeasurableSet {w : EuclideanSpace ℝ (Fin n) | ‖w‖ < 1} :=
    (isOpen_lt continuous_norm continuous_const).measurableSet
  have h1 : Measurable fun z : EuclideanSpace ℝ (Fin n) ↦
      {w : EuclideanSpace ℝ (Fin n) | ‖w‖ < 1}.indicator (fun _ ↦ (1 : ℝ)) z :=
    measurable_const.indicator hs
  have h2 : Measurable fun z : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ) / (1 + ‖z‖ ^ 2) :=
    (continuous_const.div (continuous_const.add (continuous_norm.pow 2)) fun z ↦
      (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne').measurable
  exact (h1.sub h2).smul measurable_id

private lemma norm_compensatorShiftEuc_le (z : EuclideanSpace ℝ (Fin n)) :
    ‖compensatorShiftEuc z‖ ≤ min (1 : ℝ) (‖z‖ ^ 2) := by
  have hden : 0 < 1 + ‖z‖ ^ 2 := by positivity
  rw [compensatorShiftEuc, norm_smul, Real.norm_eq_abs]
  by_cases hz : ‖z‖ < 1
  · have hm : z ∈ {w : EuclideanSpace ℝ (Fin n) | ‖w‖ < 1} := hz
    rw [Set.indicator_of_mem hm, min_eq_right (by nlinarith [norm_nonneg z]),
      show (1 : ℝ) - 1 / (1 + ‖z‖ ^ 2) = ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) by field_simp [hden.ne']; ring,
      abs_of_nonneg (div_nonneg (sq_nonneg _) hden.le)]
    calc (‖z‖ ^ 2 / (1 + ‖z‖ ^ 2)) * ‖z‖
        ≤ ‖z‖ ^ 2 * ‖z‖ := mul_le_mul_of_nonneg_right
          (div_le_self (sq_nonneg _) (by linarith [sq_nonneg ‖z‖])) (norm_nonneg z)
      _ ≤ ‖z‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hz.le (sq_nonneg _)
      _ = ‖z‖ ^ 2 := mul_one _
  · have hnm : z ∉ {w : EuclideanSpace ℝ (Fin n) | ‖w‖ < 1} := hz
    have hge : 1 ≤ ‖z‖ := not_lt.mp hz
    rw [Set.indicator_of_notMem hnm, zero_sub, abs_neg,
      abs_of_nonneg (div_nonneg zero_le_one hden.le),
      min_eq_left (by nlinarith), one_div, inv_mul_eq_div, div_le_one hden]
    nlinarith [sq_nonneg (‖z‖ - 1)]

private lemma integrable_compensatorShiftEuc {νE : Measure (EuclideanSpace ℝ (Fin n))}
    (hνE : ProbabilityTheory.IsLevyMeasure νE) :
    Integrable compensatorShiftEuc νE :=
  hνE.integrable_min_one_norm_sq.mono' measurable_compensatorShiftEuc.aestronglyMeasurable
    (ae_of_all _ norm_compensatorShiftEuc_le)

private lemma isLevyMeasure_map_toEuc_iff {ν : Measure (Fin n → ℝ)} :
    ProbabilityTheory.IsLevyMeasure (ν.map (toEucMeasEquiv n)) ↔
      ν {0} = 0 ∧ Integrable (fun x : Fin n → ℝ ↦ min (1 : ℝ) (euclideanNorm x ^ 2)) ν := by
  rw [ProbabilityTheory.isLevyMeasure_iff]
  have h0 : (ν.map (toEucMeasEquiv n)) {0} = ν {0} := by
    rw [(toEucMeasEquiv n).map_apply,
      show (toEucMeasEquiv n) ⁻¹' {(0 : EuclideanSpace ℝ (Fin n))} = {(0 : Fin n → ℝ)} by
        ext x; simp [WithLp.toLp_eq_zero]]
  have hcont : Continuous fun x : Fin n → ℝ ↦ min (1 : ℝ) (euclideanNorm x ^ 2) :=
    continuous_const.min (continuous_euclideanNorm.pow 2)
  have hlint : (∫⁻ z, ENNReal.ofReal (min (‖z‖ ^ 2) 1) ∂(ν.map (toEucMeasEquiv n))) =
      ∫⁻ x, ENNReal.ofReal (min (1 : ℝ) (euclideanNorm x ^ 2)) ∂ν := by
    rw [lintegral_map (by fun_prop) (toEucMeasEquiv n).measurable]
    exact lintegral_congr fun x ↦ by rw [min_comm, toEucMeasEquiv_apply, ← euclideanNorm_def]
  rw [h0, hlint]
  refine and_congr_right fun _ ↦ ⟨fun hlt ↦ ⟨hcont.aestronglyMeasurable, ?_⟩, fun hint ↦ ?_⟩
  · rwa [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ le_min zero_le_one (sq_nonneg _))]
  · exact (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun _ ↦ le_min zero_le_one (sq_nonneg _))).mp hint.2

private lemma ballLevyKernel_comp_fromEuc_eq (t : Fin n → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    ballLevyKernel t (fromEucMeasEquiv n z) =
      levyKhintchineKernel (WithLp.toLp 2 t) z -
        (((⟪compensatorShiftEuc z, WithLp.toLp 2 t⟫ : ℝ) : ℂ) * Complex.I) := by
  have hind : {y : Fin n → ℝ | euclideanNorm y < 1}.indicator (1 : (Fin n → ℝ) → ℝ) z.ofLp =
      {w : EuclideanSpace ℝ (Fin n) | ‖w‖ < 1}.indicator (fun _ ↦ (1 : ℝ)) z := by
    by_cases hz : ‖z‖ < 1
    · have hy : z.ofLp ∈ {y : Fin n → ℝ | euclideanNorm y < 1} := by
        simpa [euclideanNorm_def] using hz
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hz]; rfl
    · have hy : z.ofLp ∉ {y : Fin n → ℝ | euclideanNorm y < 1} := by
        simpa [euclideanNorm_def] using hz
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hz]
  rw [fromEucMeasEquiv_apply, ballLevyKernel_def, levyKhintchineKernel_def, compensatorShiftEuc,
    real_inner_smul_left, ← inner_toLp_eq_dotProduct z.ofLp t, WithLp.toLp_ofLp, hind]
  push_cast
  ring

/-- For any Lévy measure $\nu$ on `Fin n → ℝ` and frequency $t \in \mathbb{R}^n$, `ballLevyKernel t`
is $\nu$-integrable. -/
theorem integrable_ballLevyKernel {ν : Measure (Fin n → ℝ)} (hν0 : ν {0} = 0)
    (hν_int : Integrable (fun x : Fin n → ℝ ↦ min (1 : ℝ) (euclideanNorm x ^ 2)) ν)
    (t : Fin n → ℝ) :
    Integrable (ballLevyKernel t) ν := by
  have hνE : ProbabilityTheory.IsLevyMeasure (ν.map (toEucMeasEquiv n)) :=
    isLevyMeasure_map_toEuc_iff.mpr ⟨hν0, hν_int⟩
  have h1 := integrable_levyKhintchineKernel hνE (WithLp.toLp 2 t)
  have h2 : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
      (((⟪compensatorShiftEuc z, WithLp.toLp 2 t⟫ : ℝ) : ℂ) * Complex.I))
      (ν.map (toEucMeasEquiv n)) := by
    have hr : Integrable (fun z ↦ ⟪compensatorShiftEuc z, WithLp.toLp 2 t⟫)
        (ν.map (toEucMeasEquiv n)) := by
      simpa [innerSL_apply_apply, real_inner_comm] using
        (innerSL ℝ (E := EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 t)).integrable_comp
          (integrable_compensatorShiftEuc hνE)
    exact hr.ofReal.mul_const Complex.I
  have hsub : Integrable (ballLevyKernel t ∘ fromEucMeasEquiv n) (ν.map (toEucMeasEquiv n)) := by
    convert h1.sub h2 using 1
    ext z
    exact ballLevyKernel_comp_fromEuc_eq t z
  have hcomp : (ballLevyKernel t ∘ fromEucMeasEquiv n) ∘ toEucMeasEquiv n = ballLevyKernel t :=
    funext fun _ ↦ rfl
  rwa [(toEucMeasEquiv n).measurableEmbedding.integrable_map_iff, hcomp] at hsub

private lemma ballLevyExponent_eq_levyKhintchineExponent
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {ν : Measure (Fin n → ℝ)} (hν0 : ν {0} = 0)
    (hν_int : Integrable (fun x : Fin n → ℝ ↦ min (1 : ℝ) (euclideanNorm x ^ 2)) ν)
    (b : Fin n → ℝ) (t : Fin n → ℝ) :
    let νE := ν.map (toEucMeasEquiv n)
    let hνE := isLevyMeasure_map_toEuc_iff.mpr ⟨hν0, hν_int⟩
    let τ : LevyTriplet n :=
      ⟨WithLp.toLp 2 b - ∫ z, compensatorShiftEuc z ∂νE, S, hS, νE, hνE⟩
    ballLevyExponent b S ν t = levyKhintchineExponent τ (WithLp.toLp 2 t) := by
  intro νE hνE τ
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 t
  have hmap_from : νE.map (fromEucMeasEquiv n) = ν := by
    dsimp only [νE]
    rw [Measure.map_map (fromEucMeasEquiv n).measurable (toEucMeasEquiv n).measurable,
      show (fromEucMeasEquiv n : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) ∘ toEucMeasEquiv n = id
        from funext fun _ ↦ rfl, Measure.map_id]
  have hint_jump : ∫ x : Fin n → ℝ, ballLevyKernel t x ∂ν =
      (∫ z, levyKhintchineKernel u z ∂νE) -
        (((⟪∫ z, compensatorShiftEuc z ∂νE, u⟫ : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← hmap_from]
    rw [(fromEucMeasEquiv n).measurableEmbedding.integral_map]
    simp_rw [ballLevyKernel_comp_fromEuc_eq]
    have hr : Integrable (fun z ↦ ⟪compensatorShiftEuc z, u⟫) νE := by
      simpa [νE, innerSL_apply_apply, real_inner_comm] using
        (innerSL ℝ (E := EuclideanSpace ℝ (Fin n)) u).integrable_comp
          (integrable_compensatorShiftEuc hνE)
    have h2 : Integrable (fun z ↦ (((⟪compensatorShiftEuc z, u⟫ : ℝ) : ℂ) * Complex.I)) νE :=
      hr.ofReal.mul_const Complex.I
    rw [integral_sub (integrable_levyKhintchineKernel hνE u) h2, integral_mul_const,
      integral_complex_ofReal]
    have hic : ⟪∫ z, compensatorShiftEuc z ∂νE, u⟫ = ∫ z, ⟪compensatorShiftEuc z, u⟫ ∂νE := by
      simpa [νE, innerSL_apply_apply, real_inner_comm] using
        ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n)) u).integral_comp_comm
          (integrable_compensatorShiftEuc hνE)).symm
    rw [hic]
  rw [ballLevyExponent_def, levyKhintchineExponent_def, hint_jump]
  dsimp only [τ, u]
  rw [inner_sub_left, inner_toLp_eq_dotProduct b t]
  push_cast
  ring

end EuclideanAndKernel

/-! ### 2. Counterexamples for Unnormalized and Unrepaired Theorem 108 -/

section LevyKhintchineCounterexamples
variable {n : ℕ}

/-- The zero measure on `Fin n → ℝ` satisfies `IsInfinitelyDivisibleMeasure`. -/
theorem isInfinitelyDivisibleMeasure_zero (n : ℕ) :
    IsInfinitelyDivisibleMeasure (0 : Measure (Fin n → ℝ)) :=
  isInfinitelyDivisibleMeasure_iff.mpr fun k hk ↦ isDivisibleByMeasure_iff.mpr ⟨0, by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Measure.convolutionPower_succ]
    simp⟩

/-- Counterexample (missing probability normalization, $\mu = 0$): the zero measure is infinitely
divisible in the unnormalized sense, yet no $(b, \Sigma, \nu)$ satisfies
$\widehat{\mu}(t) = \exp(\mathrm{ballLevyExponent}\,b\,\Sigma\,\nu\,t)$ for all $t$. -/
theorem zero_not_exists_levyKhintchine_exp (n : ℕ) :
    ¬ ∃ (b : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (ν : Measure (Fin n → ℝ)),
      ∀ t : Fin n → ℝ,
        rnCharFun (0 : Measure (Fin n → ℝ)) t = Complex.exp (ballLevyExponent b S ν t) := by
  rintro ⟨b, S, ν, h⟩
  have h0 := h 0
  simp at h0

private lemma smul_dirac_zero_convolutionPower (c : ℝ≥0) (k : ℕ) :
    ((c : ℝ≥0∞) • Measure.dirac (0 : Fin n → ℝ)).convolutionPower k =
      ((c ^ k : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0 : Fin n → ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Measure.convolutionPower_succ, ih, Measure.conv_smul_left, Measure.conv_smul_right,
      Measure.dirac_zero_conv, smul_smul, pow_succ, ENNReal.coe_mul, mul_comm]

/-- The scaled Dirac measure $2 \delta_0$ on `Fin n → ℝ` satisfies
`IsInfinitelyDivisibleMeasure`. -/
theorem isInfinitelyDivisibleMeasure_two_smul_dirac_zero (n : ℕ) :
    IsInfinitelyDivisibleMeasure ((2 : ℝ≥0∞) • Measure.dirac (0 : Fin n → ℝ)) :=
  isInfinitelyDivisibleMeasure_iff.mpr fun k hk ↦ by
    let c : ℝ≥0 := ⟨(2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)), by positivity⟩
    refine isDivisibleByMeasure_iff.mpr ⟨(c : ℝ≥0∞) • Measure.dirac (0 : Fin n → ℝ), ?_⟩
    rw [smul_dirac_zero_convolutionPower]
    have hck : c ^ k = (2 : ℝ≥0) := by
      ext
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      change ((2 : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ k = 2
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hk0,
        Real.rpow_one]
    rw [hck, ENNReal.coe_ofNat]

/-- Counterexample (missing probability normalization, $\mu = 2 \delta_0$): $2 \delta_0$ is
infinitely divisible in the unnormalized sense, yet no $(b, \Sigma, \nu)$ satisfies
$\widehat{\mu}(t) = \exp(\mathrm{ballLevyExponent}\,b\,\Sigma\,\nu\,t)$ for all $t$. -/
theorem two_smul_dirac_zero_not_exists_levyKhintchine_exp (n : ℕ) :
    ¬ ∃ (b : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (ν : Measure (Fin n → ℝ)),
      ∀ t : Fin n → ℝ,
        rnCharFun ((2 : ℝ≥0∞) • Measure.dirac (0 : Fin n → ℝ)) t =
          Complex.exp (ballLevyExponent b S ν t) := by
  rintro ⟨b, S, ν, h⟩
  have h0 := h 0
  have h2 : rnCharFun ((2 : ℝ≥0∞) • Measure.dirac (0 : Fin n → ℝ)) 0 = (2 : ℂ) := by
    rw [rnCharFun_zero_right, measureReal_def, _root_.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    norm_num
  rw [h2, ballLevyExponent_zero, Complex.exp_zero] at h0
  norm_num at h0

private lemma continuous_ballLevyKernel_indicator_measurable (t : Fin n → ℝ) :
    Measurable (ballLevyKernel t) := by
  have hs : MeasurableSet {y : Fin n → ℝ | euclideanNorm y < 1} :=
    (isOpen_lt continuous_euclideanNorm continuous_const).measurableSet
  have h1 : Measurable fun x : Fin n → ℝ ↦
      Complex.exp (((t ⬝ᵥ x : ℝ) : ℂ) * Complex.I) - 1 := by
    refine (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.dotProduct continuous_id)).mul
        continuous_const)).measurable.sub measurable_const
  have h2 : Measurable fun x : Fin n → ℝ ↦
      ((((t ⬝ᵥ x) * {y : Fin n → ℝ | euclideanNorm y < 1}.indicator 1 x : ℝ) : ℂ) *
        Complex.I) := by
    have hdot : Measurable fun x : Fin n → ℝ ↦ t ⬝ᵥ x :=
      (continuous_const.dotProduct continuous_id).measurable
    have hind : Measurable fun x : Fin n → ℝ ↦
        ({y : Fin n → ℝ | euclideanNorm y < 1}.indicator (1 : (Fin n → ℝ) → ℝ) x) :=
      measurable_const.indicator hs
    exact (Complex.continuous_ofReal.measurable.comp (hdot.mul hind)).mul measurable_const
  exact h1.sub h2

private lemma norm_ballLevyKernel_le (t x : Fin n → ℝ) :
    ‖ballLevyKernel t x‖ ≤ 2 + euclideanNorm t := by
  rw [ballLevyKernel_def]
  have h1 : ‖Complex.exp (((t ⬝ᵥ x : ℝ) : ℂ) * Complex.I) - 1‖ ≤ 2 := by
    calc ‖Complex.exp (((t ⬝ᵥ x : ℝ) : ℂ) * Complex.I) - 1‖
        ≤ ‖Complex.exp (((t ⬝ᵥ x : ℝ) : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
  have h2 : ‖((((t ⬝ᵥ x) * {y : Fin n → ℝ | euclideanNorm y < 1}.indicator 1 x : ℝ) : ℂ) *
      Complex.I)‖ ≤ euclideanNorm t := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    by_cases hx : euclideanNorm x < 1
    · have hm : x ∈ {y : Fin n → ℝ | euclideanNorm y < 1} := hx
      rw [Set.indicator_of_mem hm, Pi.one_apply, mul_one, ← inner_toLp_eq_dotProduct]
      exact (abs_real_inner_le_norm _ _).trans <|
        (mul_le_mul_of_nonneg_right hx.le (euclideanNorm_nonneg t)).trans_eq (one_mul _)
    · have hnm : x ∉ {y : Fin n → ℝ | euclideanNorm y < 1} := hx
      rw [Set.indicator_of_notMem hnm, mul_zero, abs_zero]
      exact euclideanNorm_nonneg t
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

private lemma integrable_ballLevyKernel_of_isFiniteMeasure
    {ν : Measure (Fin n → ℝ)} [IsFiniteMeasure ν] (t : Fin n → ℝ) :
    Integrable (ballLevyKernel t) ν :=
  Integrable.of_bound (continuous_ballLevyKernel_indicator_measurable t).aestronglyMeasurable
    (2 + euclideanNorm t) (ae_of_all _ (norm_ballLevyKernel_le t))

private lemma re_integral_ballLevyKernel_of_prob
    {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ] (t : Fin n → ℝ) :
    (∫ x : Fin n → ℝ, ballLevyKernel t x ∂μ).re = (rnCharFun μ t).re - 1 := by
  have hint := integrable_ballLevyKernel_of_isFiniteMeasure (ν := μ) t
  have hre_int : (∫ x : Fin n → ℝ, ballLevyKernel t x ∂μ).re =
      ∫ x : Fin n → ℝ, (ballLevyKernel t x).re ∂μ := by
    change Complex.reCLM (∫ x, ballLevyKernel t x ∂μ) =
      ∫ x, Complex.reCLM (ballLevyKernel t x) ∂μ
    exact (Complex.reCLM.integral_comp_comm hint).symm
  rw [hre_int]
  have hre : (fun x : Fin n → ℝ ↦ (ballLevyKernel t x).re) =
      fun x ↦ (Complex.exp (((t ⬝ᵥ x : ℝ) : ℂ) * Complex.I)).re - 1 := by
    funext x
    rw [ballLevyKernel_def, Complex.sub_re, Complex.sub_re, Complex.one_re]
    simp
  have hint_c : Integrable (fun x : Fin n → ℝ ↦
      Complex.exp (((t ⬝ᵥ x : ℝ) : ℂ) * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ by
      rw [Complex.norm_exp_ofReal_mul_I])
  rw [hre]
  change (∫ x, Complex.reCLM (Complex.exp (((t ⬝ᵥ x : ℝ) : ℂ) * Complex.I)) - 1 ∂μ) =
      (rnCharFun μ t).re - 1
  rw [integral_sub (Complex.reCLM.integrable_comp hint_c) (integrable_const 1),
    Complex.reCLM.integral_comp_comm hint_c]
  simp [rnCharFun_def]

/-- Counterexample (Erratum #4, literal $\mathrm{d}\mu(x)$ in line 4186): for $n \ge 1$, the
standard Gaussian probability measure $\mu$ on $\mathbb{R}^n$ is infinitely divisible, yet admits no
$(b, \Sigma)$ satisfying line 4186 with jump measure $\mathrm{d}\mu(x)$. -/
theorem stdGaussianRn_not_exists_self_jump_levyKhintchine (n : ℕ) [NeZero n] :
    let μ : Measure (Fin n → ℝ) := (stdGaussian (EuclideanSpace ℝ (Fin n))).map WithLp.ofLp
    IsProbabilityMeasure μ ∧ IsInfinitelyDivisibleMeasure μ ∧
      ¬ ∃ (b : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ),
        S.IsSymm ∧ S.PosSemidef ∧
          ∀ t : Fin n → ℝ, rnCharFun μ t = Complex.exp (ballLevyExponent b S μ t) := by
  intro μ
  have hmeas : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) :=
    (eucEquiv n).continuous.measurable
  have hprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  have hmap : μ.map (WithLp.equiv 2 (Fin n → ℝ)).symm = stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    dsimp only [μ]
    have hsymm : Measurable (⇑(WithLp.equiv 2 (Fin n → ℝ)).symm) :=
      (eucEquiv n).symm.continuous.measurable
    rw [Measure.map_map hsymm hmeas,
      show (⇑(WithLp.equiv 2 (Fin n → ℝ)).symm) ∘
        (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) = id from funext fun _ ↦ rfl,
      Measure.map_id]
  have hid : IsInfinitelyDivisibleMeasure μ :=
    isInfinitelyDivisibleMeasure_iff_map_euclideanSpace.mpr
      (hmap ▸ isInfinitelyDivisible_stdGaussian n)
  refine ⟨hprob, hid, ?_⟩
  rintro ⟨b, S, _, _, hchar⟩
  have hgauss : ∀ t : Fin n → ℝ,
      rnCharFun μ t = Complex.exp (-((euclideanNorm t ^ 2 / 2 : ℝ) : ℂ)) := fun t ↦ by
    rw [rnCharFun_eq_charFun_map, show μ.map (WithLp.toLp 2) =
        stdGaussian (EuclideanSpace ℝ (Fin n)) from hmap, charFun_stdGaussian, euclideanNorm_def]
    push_cast
    ring_nf
  have hre_eq : ∀ t : Fin n → ℝ,
      -(euclideanNorm t ^ 2 / 2) =
        -(1 / 2 : ℝ) * (t ⬝ᵥ S.mulVec t) + (Real.exp (-(euclideanNorm t ^ 2 / 2)) - 1) := by
    intro t
    have ht := congrArg norm (hchar t)
    rw [hgauss t, Complex.norm_exp, Complex.norm_exp] at ht
    have hre := Real.exp_injective ht
    rw [show (-((euclideanNorm t ^ 2 / 2 : ℝ) : ℂ)).re = -(euclideanNorm t ^ 2 / 2) by
        rw [Complex.neg_re, Complex.ofReal_re]] at hre
    rw [ballLevyExponent_def, Complex.add_re, Complex.sub_re, Complex.mul_I_re,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_sub,
      re_integral_ballLevyKernel_of_prob t] at hre
    have hrn_re : (rnCharFun μ t).re = Real.exp (-(euclideanNorm t ^ 2 / 2)) := by
      rw [hgauss t, ← Complex.ofReal_neg, Complex.exp_ofReal_re]
    linarith [hre, hrn_re]
  let t₁ : Fin n → ℝ := Pi.single (0 : Fin n) (1 : ℝ)
  let t₂ : Fin n → ℝ := (2 : ℝ) • t₁
  have hn1 : euclideanNorm t₁ = 1 := by
    have : euclideanNorm t₁ ^ 2 = 1 := by
      rw [euclideanNorm_sq_eq, Finset.sum_eq_single (0 : Fin n)]
      · simp [t₁]
      · intro i _ hi; simp [t₁, hi]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    nlinarith [euclideanNorm_nonneg t₁]
  have hn2 : euclideanNorm t₂ = 2 := by
    have : euclideanNorm t₂ ^ 2 = 4 := by
      simp only [euclideanNorm_sq_eq, t₂, Pi.smul_apply, smul_eq_mul, mul_pow]
      rw [← Finset.mul_sum, Finset.sum_eq_single (0 : Fin n)]
      · simp [t₁]; norm_num
      · intro i _ hi; simp [t₁, hi]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    nlinarith [euclideanNorm_nonneg t₂]
  have hq2 : t₂ ⬝ᵥ S.mulVec t₂ = 4 * (t₁ ⬝ᵥ S.mulVec t₁) := by
    dsimp only [t₂]
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  have he1 := hre_eq t₁
  have he2 := hre_eq t₂
  rw [hn1] at he1
  rw [hn2, hq2] at he2
  let u : ℝ := Real.exp (-1 / 2)
  have hu_pos : 0 < u := Real.exp_pos _
  have hu_lt : u < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hu4 : u ^ 4 = Real.exp (-2) := by
    dsimp only [u]
    rw [← Real.exp_nat_mul]
    norm_num
  have halg : (u - 1) ^ 2 * (u ^ 2 + 2 * u + 3) = 0 := by
    have h4 : u ^ 4 - 1 = 4 * (u - 1) := by
      rw [hu4]
      have he1' : -(1 / 2 : ℝ) = -(1 / 2) * (t₁ ⬝ᵥ S.mulVec t₁) + (u - 1) := by
        simpa [u, neg_div] using he1
      have he2' : -(2 : ℝ) = -(1 / 2) * (4 * (t₁ ⬝ᵥ S.mulVec t₁)) + (Real.exp (-2) - 1) := by
        norm_num at he2
        linarith
      linarith
    nlinarith [h4]
  have hpos : 0 < (u - 1) ^ 2 * (u ^ 2 + 2 * u + 3) :=
    mul_pos (sq_pos_of_ne_zero (by linarith)) (by positivity)
  linarith

private lemma volume_ballLevyKernel_compl_nonIntegrable (n : ℕ) [NeZero n] :
    ¬ Integrable (ballLevyKernel (Pi.single (0 : Fin n) (1 : ℝ)))
        (volume : Measure (Fin n → ℝ)) ∧
      ¬ Integrable (fun x : Fin n → ℝ ↦ min (1 : ℝ) (euclideanNorm x ^ 2))
        (volume : Measure (Fin n → ℝ)) := by
  let t : Fin n → ℝ := Pi.single (0 : Fin n) (1 : ℝ)
  let a : ℕ → Fin n → ℝ := fun k i ↦
    if i = 0 then ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) + Real.pi / 2 else 0
  let b : ℕ → Fin n → ℝ := fun k i ↦
    if i = 0 then ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) + Real.pi + Real.pi / 2 else 1
  let U : ℕ → Set (Fin n → ℝ) := fun k ↦ Set.Icc (a k) (b k)
  have hvolU : ∀ k : ℕ, (volume : Measure (Fin n → ℝ)) (U k) = ENNReal.ofReal Real.pi := fun k ↦ by
    rw [show U k = Set.Icc (a k) (b k) from rfl, Real.volume_Icc_pi,
      Finset.prod_eq_single (0 : Fin n)]
    · simp [a, b]
    · intro i _ hi; simp [a, b, hi]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  have hdisj : Pairwise fun j k ↦ Disjoint (U j) (U k) := by
    have hlt : ∀ j k : ℕ, j < k → Disjoint (U j) (U k) := fun j k hjk ↦ by
      rw [Set.disjoint_left]
      intro x hxj hxk
      have h1 : x 0 ≤ ((j + 1 : ℕ) : ℝ) * (2 * Real.pi) + Real.pi + Real.pi / 2 := by
        simpa [b] using hxj.2 0
      have h2 : ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) + Real.pi / 2 ≤ x 0 := by
        simpa [a] using hxk.1 0
      have hjk' : ((j + 1 : ℕ) : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.succ_lt_succ hjk)
      have hpi := Real.pi_pos
      nlinarith
    intro j k hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt j k h
    · exact (hlt k j h).symm
  have hge_norm : ∀ k : ℕ, ∀ x ∈ U k,
      1 ≤ ‖ballLevyKernel t x‖ ∧ min (1 : ℝ) (euclideanNorm x ^ 2) = 1 := fun k x hx ↦ by
    have hx0 : ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) + Real.pi / 2 ≤ x 0 ∧
        x 0 ≤ ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) + Real.pi + Real.pi / 2 := by
      simpa [a, b] using And.intro (hx.1 0) (hx.2 0)
    have hx1 : 1 ≤ x 0 := by
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hpi : 3 < Real.pi := Real.pi_gt_three
      nlinarith
    have heuc : 1 ≤ euclideanNorm x :=
      hx1.trans ((le_abs_self (x 0)).trans (abs_apply_le_euclideanNorm x 0))
    have hnm : x ∉ {y : Fin n → ℝ | euclideanNorm y < 1} := not_lt.mpr heuc
    have hcos : Real.cos (x 0) ≤ 0 := by
      have hper : Real.cos (x 0 - ((k + 1 : ℕ) : ℝ) * (2 * Real.pi)) = Real.cos (x 0) := by
        simpa [nsmul_eq_mul] using Real.cos_periodic.sub_nsmul_eq (k + 1) (x := x 0)
      rw [← hper]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    have hdot : t ⬝ᵥ x = x 0 := by simp [t]
    have hre_le : (ballLevyKernel t x).re ≤ -1 := by
      rw [ballLevyKernel_def, Set.indicator_of_notMem hnm]
      simp only [mul_zero, Complex.ofReal_zero, zero_mul, sub_zero, Complex.sub_re,
        Complex.one_re, hdot, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
        Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re,
        Complex.sin_ofReal_im, Complex.I_im, sub_self, add_zero]
      linarith
    have hnorm1 : 1 ≤ ‖ballLevyKernel t x‖ :=
      (by linarith [neg_le_abs ((ballLevyKernel t x).re)] :
        (1 : ℝ) ≤ |((ballLevyKernel t x).re)|).trans (Complex.abs_re_le_norm _)
    have hmin1 : min (1 : ℝ) (euclideanNorm x ^ 2) = 1 :=
      min_eq_left (by nlinarith [euclideanNorm_nonneg x])
    exact ⟨hnorm1, hmin1⟩
  have hmeas_union_lt_top : ∀ S : Set (Fin n → ℝ), (∀ k, U k ⊆ S) →
      (volume : Measure (Fin n → ℝ)) S < ⊤ → False := fun S hsub hfin ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt ((volume : Measure (Fin n → ℝ)).real S / Real.pi)
    have hle : (N : ℝ≥0∞) * ENNReal.ofReal Real.pi ≤ (volume : Measure (Fin n → ℝ)) S := by
      calc (N : ℝ≥0∞) * ENNReal.ofReal Real.pi
          = ∑ _k ∈ Finset.range N, (volume : Measure (Fin n → ℝ)) (U _k) := by
            simp_rw [hvolU, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = (volume : Measure (Fin n → ℝ)) (⋃ k ∈ Finset.range N, U k) :=
            (measure_biUnion_finset (fun j _ k _ hjk ↦ hdisj hjk)
              fun _ _ ↦ measurableSet_Icc).symm
        _ ≤ (volume : Measure (Fin n → ℝ)) S := measure_mono (Set.iUnion₂_subset fun k _ ↦ hsub k)
    have hler := ENNReal.toReal_mono hfin.ne hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal Real.pi_pos.le,
      ← measureReal_def] at hler
    have hlt := (div_lt_iff₀ Real.pi_pos).mp hN
    linarith
  refine ⟨fun hint ↦ ?_, fun hint ↦ ?_⟩
  · exact hmeas_union_lt_top {x | 1 ≤ ‖ballLevyKernel t x‖}
      (fun k x hx ↦ (hge_norm k x hx).1) (hint.norm.measure_ge_lt_top zero_lt_one)
  · exact hmeas_union_lt_top {x | 1 ≤ min (1 : ℝ) (euclideanNorm x ^ 2)}
      (fun k x hx ↦ (hge_norm k x hx).2.ge) (hint.measure_ge_lt_top zero_lt_one)

/-- Counterexample (Lévy integrability condition in Theorem 108): for $n \ge
1$, Lebesgue measure `volume` on `Fin n → ℝ` has `volume {0} = 0` yet fails the Lévy
integrability condition, and `ballLevyKernel (Pi.single 0 1)` is not `volume`-integrable. -/
theorem volume_not_integrable_ballLevyKernel (n : ℕ) [NeZero n] :
    (volume : Measure (Fin n → ℝ)) {0} = 0 ∧
      ¬ Integrable (ballLevyKernel (Pi.single (0 : Fin n) (1 : ℝ)))
          (volume : Measure (Fin n → ℝ)) ∧
        ¬ Integrable (fun x : Fin n → ℝ ↦ min (1 : ℝ) (euclideanNorm x ^ 2))
          (volume : Measure (Fin n → ℝ)) :=
  ⟨measure_singleton (0 : Fin n → ℝ), volume_ballLevyKernel_compl_nonIntegrable n⟩

end LevyKhintchineCounterexamples

/-! ### 3. Multivariate Lévy–Khintchine Formula (Theorem 108) -/

section LevyKhintchineTheorem
variable {n : ℕ}

/-- **Multivariate Lévy–Khintchine Theorem (Theorem 108, probability
measures)**: a probability measure $\mu$ on $\mathbb{R}^n$ is infinitely divisible iff there exist
$b \in \mathbb{R}^n$, a symmetric positive semidefinite matrix $\Sigma \in \mathbb{R}^{n\times n}$,
and a Lévy measure $\nu$ ($\nu(\{0\}) = 0$, $\int \min(1, \|x\|_2^2)\,\mathrm{d}\nu < \infty$)
such that $\widehat{\mu}(t) = \exp(i t \cdot b - \frac{1}{2} t^T \Sigma t +
\int (e^{i t \cdot x} - 1 - i (t \cdot x)\chi_{\|x\|_2 < 1})\,\mathrm{d}\nu(x))$ for all $t$. -/
theorem levyKhintchineFormula_prob_iff {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ] :
    IsInfinitelyDivisibleMeasure μ ↔
      ∃ (b : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (ν : Measure (Fin n → ℝ)),
        S.IsSymm ∧ S.PosSemidef ∧ ν {0} = 0 ∧
          Integrable (fun x : Fin n → ℝ ↦ min (1 : ℝ) (euclideanNorm x ^ 2)) ν ∧
          ∀ t : Fin n → ℝ, rnCharFun μ t = Complex.exp (ballLevyExponent b S ν t) := by
  constructor
  · intro hid
    have hμE : ProbabilityTheory.IsInfinitelyDivisible (μ.map (toEucMeasEquiv n)) :=
      isInfinitelyDivisibleMeasure_iff_map_euclideanSpace.mp hid
    let τ := LevyTriplet.ofInfinitelyDivisible hμE
    let ν : Measure (Fin n → ℝ) := τ.levyMeasure.map (fromEucMeasEquiv n)
    have hν_map : ν.map (toEucMeasEquiv n) = τ.levyMeasure := by
      dsimp only [ν]
      rw [Measure.map_map (toEucMeasEquiv n).measurable (fromEucMeasEquiv n).measurable,
        show (toEucMeasEquiv n : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ∘ fromEucMeasEquiv n = id
          from funext fun _ ↦ rfl, Measure.map_id]
    have hν_levy : ν {0} = 0 ∧
        Integrable (fun x : Fin n → ℝ ↦ min (1 : ℝ) (euclideanNorm x ^ 2)) ν :=
      isLevyMeasure_map_toEuc_iff.mp (hν_map ▸ τ.isLevyMeasure)
    let b : Fin n → ℝ := (τ.drift + ∫ z, compensatorShiftEuc z ∂τ.levyMeasure).ofLp
    refine ⟨b, τ.cov, ν, τ.cov_posSemidef.isHermitian.isSymm, τ.cov_posSemidef,
      hν_levy.1, hν_levy.2, fun t ↦ ?_⟩
    rw [rnCharFun_eq_charFun_map,
      show (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) = toEucMeasEquiv n from rfl,
      charFun_eq_exp_ofInfinitelyDivisible hμE,
      ballLevyExponent_eq_levyKhintchineExponent τ.cov_posSemidef hν_levy.1 hν_levy.2 b t]
    have hτ_eq : (⟨WithLp.toLp 2 b - ∫ z, compensatorShiftEuc z ∂(ν.map (toEucMeasEquiv n)),
        τ.cov, τ.cov_posSemidef, ν.map (toEucMeasEquiv n),
        isLevyMeasure_map_toEuc_iff.mpr ⟨hν_levy.1, hν_levy.2⟩⟩ : LevyTriplet n) = τ := by
      ext1
      · dsimp only [b]; rw [WithLp.toLp_ofLp, hν_map, add_sub_cancel_right]
      · rfl
      · exact hν_map
    rw [hτ_eq, toEucMeasEquiv_apply]
  · rintro ⟨b, S, ν, _, hS, hν0, hν_int, hchar⟩
    let νE := ν.map (toEucMeasEquiv n)
    have hνE := isLevyMeasure_map_toEuc_iff.mpr ⟨hν0, hν_int⟩
    let τ : LevyTriplet n := ⟨WithLp.toLp 2 b - ∫ z, compensatorShiftEuc z ∂νE, S, hS, νE, hνE⟩
    have : IsProbabilityMeasure (μ.map (toEucMeasEquiv n)) :=
      (Measure.isProbabilityMeasure_map_iff (toEucMeasEquiv n).measurable.aemeasurable).mpr
        inferInstance
    have hμE_eq : μ.map (toEucMeasEquiv n) = levyKhintchineSemigroup τ 1 := by
      refine Measure.ext_of_charFun (funext fun u ↦ ?_)
      rw [charFun_levyKhintchineSemigroup, NNReal.coe_one, Complex.ofReal_one, one_mul,
        ← WithLp.toLp_ofLp (2 : ℝ≥0∞) u,
        ← ballLevyExponent_eq_levyKhintchineExponent hS hν0 hν_int b u.ofLp,
        ← hchar u.ofLp, rnCharFun_eq_charFun_map]
      rfl
    have hμE_id : ProbabilityTheory.IsInfinitelyDivisible (μ.map (toEucMeasEquiv n)) :=
      hμE_eq ▸ isInfinitelyDivisible_levyKhintchineSemigroup τ 1
    exact isInfinitelyDivisibleMeasure_iff_map_euclideanSpace.mpr hμE_id

/-- **Multivariate Lévy–Khintchine Theorem (Theorem 108)**: a Borel measure
$\mu$ on `Fin n → ℝ` is a probability infinitely divisible measure
(`ProbabilityTheory.IsInfinitelyDivisible μ`) iff it admits a $(b, \Sigma, \nu)$
unit-ball-truncated Lévy–Khintchine representation. -/
theorem levyKhintchineFormula_iff {μ : Measure (Fin n → ℝ)} :
    ProbabilityTheory.IsInfinitelyDivisible μ ↔
      ∃ (b : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (ν : Measure (Fin n → ℝ)),
        S.IsSymm ∧ S.PosSemidef ∧ ν {0} = 0 ∧
          Integrable (fun x : Fin n → ℝ ↦ min (1 : ℝ) (euclideanNorm x ^ 2)) ν ∧
          ∀ t : Fin n → ℝ, rnCharFun μ t = Complex.exp (ballLevyExponent b S ν t) := by
  constructor
  · intro h
    obtain ⟨hprob, hid⟩ := isInfinitelyDivisible_iff_prob_and_measure.mp h
    exact levyKhintchineFormula_prob_iff.mp hid
  · rintro ⟨b, S, ν, hsymm, hS, hν0, hν_int, hchar⟩
    have h0 := hchar 0
    rw [rnCharFun_zero_right, ballLevyExponent_zero, Complex.exp_zero] at h0
    have hreal : μ.real Set.univ = 1 := Complex.ofReal_injective h0
    have hprob : IsProbabilityMeasure μ :=
      ⟨(ENNReal.toReal_eq_one_iff (μ Set.univ)).mp (measureReal_def μ Set.univ ▸ hreal)⟩
    exact isInfinitelyDivisible_iff_prob_and_measure.mpr
      ⟨hprob, levyKhintchineFormula_prob_iff.mpr ⟨b, S, ν, hsymm, hS, hν0, hν_int, hchar⟩⟩

/-- **Logarithmic Lévy–Khintchine Formula (Theorem 108)**:
`IsInfinitelyDivisible μ` iff there exists a continuous normalized logarithm $\psi$ of
$\widehat{\mu}$ equal to `ballLevyExponent b S ν`. -/
theorem levyKhintchineFormula_log_iff {μ : Measure (Fin n → ℝ)} :
    ProbabilityTheory.IsInfinitelyDivisible μ ↔
      ∃ (ψ : (Fin n → ℝ) → ℂ) (b : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
        (ν : Measure (Fin n → ℝ)),
        Continuous ψ ∧ ψ 0 = 0 ∧ (∀ t : Fin n → ℝ, rnCharFun μ t = Complex.exp (ψ t)) ∧
          S.IsSymm ∧ S.PosSemidef ∧ ν {0} = 0 ∧
          Integrable (fun x : Fin n → ℝ ↦ min (1 : ℝ) (euclideanNorm x ^ 2)) ν ∧
          ψ = ballLevyExponent b S ν := by
  constructor
  · intro h
    obtain ⟨b, S, ν, hsymm, hS, hν0, hν_int, hchar⟩ := levyKhintchineFormula_iff.mp h
    let νE := ν.map (toEucMeasEquiv n)
    have hνE := isLevyMeasure_map_toEuc_iff.mpr ⟨hν0, hν_int⟩
    let τ : LevyTriplet n := ⟨WithLp.toLp 2 b - ∫ z, compensatorShiftEuc z ∂νE, S, hS, νE, hνE⟩
    have hcont : Continuous (ballLevyExponent b S ν) := by
      rw [show ballLevyExponent b S ν =
          fun t ↦ levyKhintchineExponent τ (WithLp.toLp 2 t) from
        funext fun t ↦ ballLevyExponent_eq_levyKhintchineExponent hS hν0 hν_int b t]
      exact (continuous_levyKhintchineExponent τ).comp (eucEquiv n).symm.continuous
    exact ⟨ballLevyExponent b S ν, b, S, ν, hcont, ballLevyExponent_zero b S ν, hchar,
      hsymm, hS, hν0, hν_int, rfl⟩
  · rintro ⟨ψ, b, S, ν, _, _, hchar, hsymm, hS, hν0, hν_int, rfl⟩
    exact levyKhintchineFormula_iff.mpr ⟨b, S, ν, hsymm, hS, hν0, hν_int, hchar⟩

end LevyKhintchineTheorem

/-! ### 4. Characterization of Constant-Coefficient Generators (Theorem 115) -/

section MainPosGenerators
variable {n : ℕ}

/-- A coefficient sequence $a : (\mathrm{Fin}\,n \to_0 \mathbb{N}) \to \mathbb{R}$ admits a
Lévy–Khintchine generator representation if $a_0 = 0$ and there exist $b \in \mathbb{R}^n$,
a symmetric positive semidefinite matrix $\Sigma$, and a measure $\nu$ with $\nu(\{0\}) = 0$ and
finite $\nu$-moments $\int |x^\alpha|\,\mathrm{d}\nu < \infty$ for all $|\alpha| \ge 2$
matching $(a_\alpha)_{\alpha \ne 0}$ as in Theorem 115. -/
@[nolint defsWithUnderscore]
def HasConstCoeffLevyKhintchineRepr {n : ℕ} (a : (Fin n →₀ ℕ) → ℝ) : Prop :=
  a 0 = 0 ∧
    ∃ (b : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (ν : Measure (Fin n → ℝ)),
      S.IsSymm ∧ S.PosSemidef ∧ ν {0} = 0 ∧
        (∀ α : Fin n →₀ ℕ, 2 ≤ multiDeg α →
          Integrable (fun x : Fin n → ℝ ↦ |∏ i : Fin n, x i ^ α i|) ν) ∧
        (∀ i : Fin n,
          a (Finsupp.single i 1) =
            b i + ∫ x in {x : Fin n → ℝ | 1 ≤ euclideanNorm x}, x i ∂ν) ∧
        (∀ i j : Fin n,
          a (Finsupp.single i 1 + Finsupp.single j 1) =
            S i j + ∫ x : Fin n → ℝ, x i * x j ∂ν) ∧
        ∀ α : Fin n →₀ ℕ, 3 ≤ multiDeg α →
          a α = ∫ x : Fin n → ℝ, (∏ i : Fin n, x i ^ α i) ∂ν

/-- Definitional unfolding of `HasConstCoeffLevyKhintchineRepr`. -/
theorem hasConstCoeffLevyKhintchineRepr_def {n : ℕ} (a : (Fin n →₀ ℕ) → ℝ) :
    HasConstCoeffLevyKhintchineRepr a =
      (a 0 = 0 ∧
        ∃ (b : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (ν : Measure (Fin n → ℝ)),
          S.IsSymm ∧ S.PosSemidef ∧ ν {0} = 0 ∧
            (∀ α : Fin n →₀ ℕ, 2 ≤ multiDeg α →
              Integrable (fun x : Fin n → ℝ ↦ |∏ i : Fin n, x i ^ α i|) ν) ∧
            (∀ i : Fin n,
              a (Finsupp.single i 1) =
                b i + ∫ x in {x : Fin n → ℝ | 1 ≤ euclideanNorm x}, x i ∂ν) ∧
            (∀ i j : Fin n,
              a (Finsupp.single i 1 + Finsupp.single j 1) =
                S i j + ∫ x : Fin n → ℝ, x i * x j ∂ν) ∧
            ∀ α : Fin n →₀ ℕ, 3 ≤ multiDeg α →
              a α = ∫ x : Fin n → ℝ, (∏ i : Fin n, x i ^ α i) ∂ν) := by rfl

/-- Characterization of `HasConstCoeffLevyKhintchineRepr`. -/
@[simp, grind =]
theorem hasConstCoeffLevyKhintchineRepr_iff {n : ℕ} (a : (Fin n →₀ ℕ) → ℝ) :
    HasConstCoeffLevyKhintchineRepr a ↔
      a 0 = 0 ∧
        ∃ (b : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (ν : Measure (Fin n → ℝ)),
          S.IsSymm ∧ S.PosSemidef ∧ ν {0} = 0 ∧
            (∀ α : Fin n →₀ ℕ, 2 ≤ multiDeg α →
              Integrable (fun x : Fin n → ℝ ↦ |∏ i : Fin n, x i ^ α i|) ν) ∧
            (∀ i : Fin n,
              a (Finsupp.single i 1) =
                b i + ∫ x in {x : Fin n → ℝ | 1 ≤ euclideanNorm x}, x i ∂ν) ∧
            (∀ i j : Fin n,
              a (Finsupp.single i 1 + Finsupp.single j 1) =
                S i j + ∫ x : Fin n → ℝ, x i * x j ∂ν) ∧
            ∀ α : Fin n →₀ ℕ, 3 ≤ multiDeg α →
              a α = ∫ x : Fin n → ℝ, (∏ i : Fin n, x i ^ α i) ∂ν := by exact Iff.rfl

/-- Constant-coefficient differential operator
$A = \sum_{\alpha \ne 0} \frac{a_\alpha}{\alpha!}\,\partial^\alpha \in \mathfrak{d}_c$
associated with a coefficient sequence $a$ satisfying $a_0 = 0$. -/
@[nolint defsWithUnderscore]
def constCoeffGenOfSeq {n : ℕ} (a : (Fin n →₀ ℕ) → ℝ) (ha0 : a 0 = 0) : constCoeffLieAlg n :=
  ⟨seqEquivMvPowerSeries n ℝ (fun α ↦ a α / (multiFactorial α : ℝ)), by
    rw [mem_constCoeffLieAlg_iff, ← coeff_zero_eq_constantCoeff, seqEquivMvPowerSeries_apply,
      ha0, zero_div]⟩

/-- Definitional formula for the underlying power series of `constCoeffGenOfSeq`. -/
theorem constCoeffGenOfSeq_def {n : ℕ} (a : (Fin n →₀ ℕ) → ℝ) (ha0 : a 0 = 0) :
    (constCoeffGenOfSeq a ha0).1 =
      seqEquivMvPowerSeries n ℝ (fun α ↦ a α / (multiFactorial α : ℝ)) := by rfl

/-- Coefficient formula for `constCoeffGenOfSeq`: $(A)_\alpha = a_\alpha / \alpha!$. -/
@[simp, grind =]
theorem constCoeffGenOfSeq_apply {n : ℕ} (a : (Fin n →₀ ℕ) → ℝ) (ha0 : a 0 = 0)
    (α : Fin n →₀ ℕ) :
    MvPowerSeries.coeff α (constCoeffGenOfSeq a ha0).1 = a α / (multiFactorial α : ℝ) :=
  seqEquivMvPowerSeries_apply n ℝ (fun β ↦ a β / (multiFactorial β : ℝ)) α

/-- The moment-rescaled sequence $\alpha!\,(A)_\alpha$ of `constCoeffGenOfSeq a ha0` recovers
$a$. -/
@[simp, grind =]
theorem constCoeffMomentSeq_constCoeffGenOfSeq {n : ℕ} (a : (Fin n →₀ ℕ) → ℝ) (ha0 : a 0 = 0) :
    constCoeffMomentSeq (constCoeffGenOfSeq a ha0).1 = a := funext fun α ↦ by
  rw [constCoeffMomentSeq_apply, constCoeffGenOfSeq_apply,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α))]

/-- Unscaled coefficient identity $\alpha!\,(A)_\alpha = a_\alpha$ for `constCoeffGenOfSeq`. -/
theorem multiFactorial_mul_coeff_constCoeffGenOfSeq {n : ℕ} (a : (Fin n →₀ ℕ) → ℝ)
    (ha0 : a 0 = 0) (α : Fin n →₀ ℕ) :
    (multiFactorial α : ℝ) * MvPowerSeries.coeff α (constCoeffGenOfSeq a ha0).1 = a α := by
  rw [constCoeffGenOfSeq_apply,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α))]

private lemma exists_single_one_of_multiDeg_eq_one {α : Fin n →₀ ℕ} (h : multiDeg α = 1) :
    ∃ i : Fin n, α = Finsupp.single i 1 := by
  have hne : α ≠ 0 := fun h0 ↦ by subst h0; rw [multiDeg_zero] at h; omega
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hi_pos : 0 < α i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hle : Finsupp.single i 1 ≤ α := Finsupp.single_le_iff.mpr hi_pos
  have hsub : α - Finsupp.single i 1 = 0 := by
    rw [← multiDeg_eq_zero_iff]
    have hadd := multiDeg_add (Finsupp.single i 1) (α - Finsupp.single i 1)
    rw [add_tsub_cancel_of_le hle, multiDeg_single] at hadd
    omega
  exact ⟨i, by rw [← add_tsub_cancel_of_le hle, hsub, add_zero]⟩

private lemma exists_single_add_single_of_multiDeg_eq_two {α : Fin n →₀ ℕ} (h : multiDeg α = 2) :
    ∃ i j : Fin n, α = Finsupp.single i 1 + Finsupp.single j 1 := by
  have hne : α ≠ 0 := fun h0 ↦ by subst h0; rw [multiDeg_zero] at h; omega
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hi_pos : 0 < α i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hle : Finsupp.single i 1 ≤ α := Finsupp.single_le_iff.mpr hi_pos
  have hdeg_sub : multiDeg (α - Finsupp.single i 1) = 1 := by
    have hadd := multiDeg_add (Finsupp.single i 1) (α - Finsupp.single i 1)
    rw [add_tsub_cancel_of_le hle, multiDeg_single] at hadd
    omega
  obtain ⟨j, hj⟩ := exists_single_one_of_multiDeg_eq_one hdeg_sub
  exact ⟨i, j, by rw [← add_tsub_cancel_of_le hle, hj]⟩

/-- **Lévy–Khintchine Characterization of $\mathfrak{d}_{c,+}$
(Theorem 115)**: an element $A \in \mathfrak{d}_c$ belongs to the cone
$\mathfrak{d}_{c,+}$ iff its rescaled sequence $a_\alpha = \alpha!\, A_\alpha$ satisfies
`HasConstCoeffLevyKhintchineRepr`. -/
theorem mem_constCoeffPosGenCone_iff_hasConstCoeffLevyKhintchineRepr {n : ℕ}
    (A : constCoeffLieAlg n) :
    A ∈ constCoeffPosGenCone n ↔
      HasConstCoeffLevyKhintchineRepr
        (fun α ↦ (multiFactorial α : ℝ) * MvPowerSeries.coeff α A.1) := by
  constructor
  · intro hA
    have ha0 : (multiFactorial (0 : Fin n →₀ ℕ) : ℝ) * MvPowerSeries.coeff 0 A.1 = 0 := by
      rw [coeff_zero_eq_constantCoeff, mem_constCoeffLieAlg_iff.mp A.2, mul_zero]
    refine ⟨ha0, ?_⟩
    obtain ⟨μ, hμ_mom, hμ_div⟩ :=
      mem_constCoeffPosGenCone_iff_exists_infinitelyDivisibleMeasure.mp hA
    have _ : IsProbabilityMeasure μ :=
      isProbabilityMeasure_of_isMvMomentMeasure_constCoeffGroup (constCoeffExp A) hμ_mom
    obtain ⟨_, _, _, _, hrep⟩ :=
      (ProbabilityTheory.isMvMomentMeasure_iff _ Set.univ μ).mp hμ_mom
    have hmon : ∀ α : Fin n →₀ ℕ,
        Integrable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ α i) μ := fun α ↦ by
      let pα : MvPolynomial (Fin n) ℝ := ∏ i : Fin n, (MvPolynomial.X i) ^ (α i)
      have hpα : (fun x : Fin n → ℝ ↦ MvPolynomial.eval x pα) =
          fun x ↦ ∏ i : Fin n, x i ^ α i := funext fun x ↦ by simp [pα]
      simpa only [hpα] using (hrep pα).1
    have hexp : ∀ α : Fin n →₀ ℕ,
        MvPowerSeries.coeff α (constCoeffExp A).val =
          (multiFactorial α : ℝ)⁻¹ * ∫ x : Fin n → ℝ, (∏ i : Fin n, x i ^ α i) ∂μ :=
      fun α ↦ by
        let pα : MvPolynomial (Fin n) ℝ := ∏ i : Fin n, (MvPolynomial.X i) ^ (α i)
        have hpα : (fun x : Fin n → ℝ ↦ MvPolynomial.eval x pα) =
            fun x ↦ ∏ i : Fin n, x i ^ α i := funext fun x ↦ by simp [pα]
        have heq := (hrep pα).2
        rw [hpα, mvRieszFunctional_X_pow_prod] at heq
        rw [← heq, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)),
          one_mul]
    obtain ⟨b, S, ν, hS_symm, hS_psd, hν0, hν_int, hchar⟩ :=
      levyKhintchineFormula_prob_iff.mp hμ_div
    let νE : Measure (EuclideanSpace ℝ (Fin n)) := ν.map (toEucMeasEquiv n)
    have hνE : ProbabilityTheory.IsLevyMeasure νE :=
      isLevyMeasure_map_toEuc_iff.mpr ⟨hν0, hν_int⟩
    let τ : LevyTriplet n :=
      ⟨WithLp.toLp 2 b - ∫ z, compensatorShiftEuc z ∂νE, S, hS_psd, νE, hνE⟩
    have hμE_eq : μ.map (toEucMeasEquiv n) = levyKhintchineSemigroup τ 1 := by
      refine Measure.ext_of_charFun (funext fun u ↦ ?_)
      rw [charFun_levyKhintchineSemigroup, NNReal.coe_one, Complex.ofReal_one, one_mul,
        ← WithLp.toLp_ofLp (2 : ℝ≥0∞) u,
        ← ballLevyExponent_eq_levyKhintchineExponent hS_psd hν0 hν_int b u.ofLp,
        ← hchar u.ofLp, rnCharFun_eq_charFun_map]
      rfl
    have hmem_τ : ∀ k : ℕ,
        MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) k
          (levyKhintchineSemigroup τ 1) := fun k ↦
      hμE_eq ▸ memLp_map_toLp_of_integrable_monomials hmon k
    have hν_map_of : τ.levyMeasure.map WithLp.ofLp = ν := by
      change (ν.map (toEucMeasEquiv n)).map (fromEucMeasEquiv n) = ν
      rw [Measure.map_map (fromEucMeasEquiv n).measurable (toEucMeasEquiv n).measurable,
        show (fromEucMeasEquiv n : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) ∘ toEucMeasEquiv n =
            id from funext fun _ ↦ rfl, Measure.map_id]
    have hν_mon : ∀ α : Fin n →₀ ℕ, 2 ≤ multiDeg α →
        Integrable (fun x : Fin n → ℝ ↦ |∏ i : Fin n, x i ^ α i|) ν := fun α hα ↦
      hν_map_of ▸ integrable_abs_monomials_of_levyKhintchineSemigroup_memLp τ hmem_τ hα
    have hcoeff := coeff_eq_levyCumulantSeq_of_charFun_eq hmon hexp hν0 hν_mon
      (fun t ↦ by
        simpa only [rnCharFun_def, ballLevyExponent_def, ballLevyKernel_def, euclideanNorm_def]
          using hchar t)
    refine ⟨b, S, ν, hS_symm, hS_psd, hν0, hν_mon, ?_, ?_, ?_⟩
    · intro i
      dsimp only
      rw [hcoeff (Finsupp.single i 1), levyCumulantSeq_single]
      rfl
    · intro i j
      dsimp only
      rw [hcoeff (Finsupp.single i 1 + Finsupp.single j 1),
        levyCumulantSeq_single_add_single hS_symm ν i j]
    · intro α hα
      dsimp only
      rw [hcoeff α, levyCumulantSeq_of_three_le b S ν hα]
  · rintro ⟨ha0, b, S, ν, hS_symm, hS_psd, hν0, hν_mon, h1, h2, h3⟩
    dsimp only at ha0 h1 h2 h3
    have hlevy := isLevyMeasure_map_toLp_of_integrable_abs_monomials hν0 hν_mon
    let νE : Measure (EuclideanSpace ℝ (Fin n)) := ν.map (toEucMeasEquiv n)
    have hνE : ProbabilityTheory.IsLevyMeasure νE := hlevy.1
    have hν_int : Integrable (fun x : Fin n → ℝ ↦ min (1 : ℝ) (euclideanNorm x ^ 2)) ν :=
      hlevy.2.1
    let τ : LevyTriplet n :=
      ⟨WithLp.toLp 2 b - ∫ z, compensatorShiftEuc z ∂νE, S, hS_psd, νE, hνE⟩
    let μ : Measure (Fin n → ℝ) := (levyKhintchineSemigroup τ 1).map WithLp.ofLp
    have hν_map_of : τ.levyMeasure.map WithLp.ofLp = ν := by
      change (ν.map (toEucMeasEquiv n)).map (fromEucMeasEquiv n) = ν
      rw [Measure.map_map (fromEucMeasEquiv n).measurable (toEucMeasEquiv n).measurable,
        show (fromEucMeasEquiv n : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) ∘ toEucMeasEquiv n =
            id from funext fun _ ↦ rfl, Measure.map_id]
    have hτ_mon : ∀ α : Fin n →₀ ℕ, 2 ≤ multiDeg α →
        Integrable (fun x : Fin n → ℝ ↦ |∏ i : Fin n, x i ^ α i|)
          (τ.levyMeasure.map WithLp.ofLp) := fun α hα ↦
      hν_map_of ▸ hν_mon α hα
    obtain ⟨hprob, hmon⟩ := integrable_monomials_fromLp_levyKhintchineSemigroup τ hτ_mon
    have _ : IsProbabilityMeasure μ := hprob
    have hμ_map_to : μ.map (WithLp.toLp 2) = levyKhintchineSemigroup τ 1 := by
      change ((levyKhintchineSemigroup τ 1).map (fromEucMeasEquiv n)).map (toEucMeasEquiv n) =
        levyKhintchineSemigroup τ 1
      rw [Measure.map_map (toEucMeasEquiv n).measurable (fromEucMeasEquiv n).measurable,
        show (toEucMeasEquiv n : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ∘ fromEucMeasEquiv n =
            id from funext fun _ ↦ rfl, Measure.map_id]
    have hchar : ∀ t : Fin n → ℝ, rnCharFun μ t = Complex.exp (ballLevyExponent b S ν t) :=
      fun t ↦ by
        rw [rnCharFun_eq_charFun_map, hμ_map_to, charFun_levyKhintchineSemigroup, NNReal.coe_one,
          Complex.ofReal_one, one_mul,
          ballLevyExponent_eq_levyKhintchineExponent hS_psd hν0 hν_int b t]
    have hμ_div : IsInfinitelyDivisibleMeasure μ :=
      levyKhintchineFormula_prob_iff.mpr ⟨b, S, ν, hS_symm, hS_psd, hν0, hν_int, hchar⟩
    have hA_eq : ∀ α : Fin n →₀ ℕ,
        (multiFactorial α : ℝ) * MvPowerSeries.coeff α A.1 = levyCumulantSeq b S ν α := fun α ↦ by
      by_cases h0 : multiDeg α = 0
      · have hα0 : α = 0 := (multiDeg_eq_zero_iff α).mp h0
        subst hα0
        rw [ha0, levyCumulantSeq_zero]
      · by_cases hdeg1 : multiDeg α = 1
        · obtain ⟨i, rfl⟩ := exists_single_one_of_multiDeg_eq_one hdeg1
          rw [h1 i, levyCumulantSeq_single]
          rfl
        · by_cases hdeg2 : multiDeg α = 2
          · obtain ⟨i, j, rfl⟩ := exists_single_add_single_of_multiDeg_eq_two hdeg2
            rw [h2 i j, levyCumulantSeq_single_add_single hS_symm ν i j]
          · have hdeg3 : 3 ≤ multiDeg α := by omega
            rw [h3 α hdeg3, levyCumulantSeq_of_three_le b S ν hdeg3]
    have hmom_eq := integral_monomial_eq_coeff_constCoeffExp_of_charFun_eq hmon hν0 hν_mon hA_eq
      (fun t ↦ by
        simpa only [rnCharFun_def, ballLevyExponent_def, ballLevyKernel_def, euclideanNorm_def]
          using hchar t)
    have hμ_mom : ProbabilityTheory.IsMvMomentMeasure
        (mvRieszFunctional fun α ↦ (multiFactorial α : ℝ) *
          MvPowerSeries.coeff α (constCoeffExp A).val) Set.univ μ := by
      rw [ProbabilityTheory.isMvMomentMeasure_iff]
      refine ⟨inferInstance, inferInstance, inferInstance, by simp, fun p ↦ ?_⟩
      have hsum : (fun x : Fin n → ℝ ↦ MvPolynomial.eval x p) =
          fun x ↦ ∑ α ∈ p.support, p.coeff α * ∏ i : Fin n, x i ^ α i :=
        funext fun x ↦ by rw [MvPolynomial.eval_eq']
      refine ⟨hsum ▸ integrable_finsetSum p.support fun α _ ↦ (hmon α).const_mul (p.coeff α), ?_⟩
      rw [hsum, integral_finsetSum p.support fun α _ ↦ (hmon α).const_mul (p.coeff α),
        mvRieszFunctional_def]
      exact Finset.sum_congr rfl fun α _ ↦ by rw [integral_const_mul, hmom_eq α]
    exact mem_constCoeffPosGenCone_iff_exists_infinitelyDivisibleMeasure.mpr ⟨μ, hμ_mom, hμ_div⟩

/-- Membership of `constCoeffGenOfSeq a ha0` in `constCoeffPosGenCone n` is equivalent to
`HasConstCoeffLevyKhintchineRepr a`. -/
theorem constCoeffGenOfSeq_mem_posGenCone_iff {n : ℕ} (a : (Fin n →₀ ℕ) → ℝ) (ha0 : a 0 = 0) :
    constCoeffGenOfSeq a ha0 ∈ constCoeffPosGenCone n ↔ HasConstCoeffLevyKhintchineRepr a := by
  have hseq : (fun α ↦ (multiFactorial α : ℝ) * MvPowerSeries.coeff α
      (constCoeffGenOfSeq a ha0).1) = a :=
    funext (multiFactorial_mul_coeff_constCoeffGenOfSeq a ha0)
  simpa only [hseq] using
    mem_constCoeffPosGenCone_iff_hasConstCoeffLevyKhintchineRepr (constCoeffGenOfSeq a ha0)

/-- **Characterization of Positivity-Preserving Constant-Coefficient Semigroup Generators
(`Main Thm. 4.11`, Theorem 115)**: for $n \in \mathbb{N}$ and a sequence
$a = (a_\alpha)_{\alpha \in \mathbb{N}_0^n}$ with $a_0 = 0$, the formal differential operator
$A = \sum_{\alpha \ne 0} \frac{a_\alpha}{\alpha!} \partial^\alpha$ belongs to $\mathfrak{d}_{c,+}$
iff there exist $b \in \mathbb{R}^n$, a symmetric positive semidefinite matrix
$\Sigma \in \mathbb{R}^{n\times n}$, and a measure $\nu$ on $\mathbb{R}^n$ with $\nu(\{0\}) = 0$
and $\int_{\mathbb{R}^n} |x^\alpha|\,\mathrm{d}\nu(x) < \infty$ for all $|\alpha| \ge 2$ matching
$a_{e_i}$, $a_{e_i + e_j}$, and $a_\alpha$ ($|\alpha| \ge 3$). -/
theorem mainPosGenerators (n : ℕ) (a : (Fin n →₀ ℕ) → ℝ) (ha0 : a 0 = 0) :
    constCoeffGenOfSeq a ha0 ∈ constCoeffPosGenCone n ↔
      ∃ (b : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (ν : Measure (Fin n → ℝ)),
        S.IsSymm ∧ S.PosSemidef ∧ ν {0} = 0 ∧
          (∀ α : Fin n →₀ ℕ, 2 ≤ multiDeg α →
            Integrable (fun x : Fin n → ℝ ↦ |∏ i : Fin n, x i ^ α i|) ν) ∧
          (∀ i : Fin n,
            a (Finsupp.single i 1) =
              b i + ∫ x in {x : Fin n → ℝ | 1 ≤ euclideanNorm x}, x i ∂ν) ∧
          (∀ i j : Fin n,
            a (Finsupp.single i 1 + Finsupp.single j 1) =
              S i j + ∫ x : Fin n → ℝ, x i * x j ∂ν) ∧
          ∀ α : Fin n →₀ ℕ, 3 ≤ multiDeg α →
            a α = ∫ x : Fin n → ℝ, (∏ i : Fin n, x i ^ α i) ∂ν := by
  rw [constCoeffGenOfSeq_mem_posGenCone_iff, hasConstCoeffLevyKhintchineRepr_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨ha0, h⟩⟩

end MainPosGenerators

end Papers.arxiv_2602_10926
end
