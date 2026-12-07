module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Konrad Aguilar, Karina Behera, Katrine von Bornemann Hjelmborg, Tron Omland, Gregory Wickham,
Nicole Wu, Adam M. Yassine, "The Bures metric and the quantum metric on the density space of a
C*-algebra: the non-unital case", arXiv:2604.02117 (v2), https://arxiv.org/abs/2604.02117.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
public import Papers.arxiv_2604_02117.BuresExamples
public import Papers.arxiv_2604_02117.BuresMetric
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Concrete Examples for the Bures Metric and Non-Compactness of Density Spaces

This module formalizes all concrete commutative and noncommutative examples in Section 3 and
Subsection 3.1 of `arXiv:2604.02117v2`:

1. **Bures convergence without C⋆-norm convergence** on $C_0((0, 1], \mathbb{C})$ with Lebesgue
   measure (`buresLimit`, `buresSeq`, exact pointwise formula for $|\sqrt{f_n}\sqrt{f}|$, exact
   closed-form fidelity formula, convergence $F_\lambda(f_n, f) \to 1$ and
   $d_B^\lambda(f_n, f) \to 0$, and divergence in the C⋆-norm), together with its noncommutative
   matrix specialization on $C_0((0, 1], M_N(\mathbb{C}))$ (`main2.tex` L627–678, L728).
2. **Disjoint-support tent sequence** on $C_0((0, 1], \mathbb{C})$ and its unital extension to
   $C([0, 1], \mathbb{C})$, having pairwise Bures distance $1$, no Bures-Cauchy or Bures-convergent
   subsequence, and witnessing failure of total boundedness and compactness (`main2.tex` L828–852).
3. **Quantized AF example** on $C_0(\mathbb{N}, \mathbb{C})$ with the dyadic probability measure
   $\omega(\{k\}) = 2^{-k}$ ($k \ge 1$) and its unital extension to
   $C(\overline{\mathbb{N}}, \mathbb{C})$ (`OnePoint ℕ`) with $\omega(\{\infty\}) = 0$, proving
   pairwise Bures distance $1$, no Bures-convergent subsequence, and failure of total boundedness
   and compactness (Example `\label{e:quantized}`, `main2.tex` L856–881).
4. **Noncommutative matrix lifts** of both non-compactness examples to
   $C_0((0, 1], M_N(\mathbb{C}))$, $C([0, 1], M_N(\mathbb{C}))$, $C_0(\mathbb{N}, M_N(\mathbb{C}))$,
   and $C(\overline{\mathbb{N}}, M_N(\mathbb{C}))$ (Example `\label{e:quantized-N}`,
   `main2.tex` L883–885).

Note: the source paper uses $\mathbb{N} = \{1, 2, \dots\}$; in Lean we index by `n : ℕ` with
shifted index `n + 1 ≥ 1` so every interval endpoint, denominator, and dyadic weight matches the
paper verbatim.

## Source correspondence

Cites `main2.tex` (`arXiv:2604.02117v2`):
* Example at `main2.tex` L627–678: `lebesgueIoc`, `lebesgueIocTrace`, `buresLimit`, `buresSeq`,
  `buresLimit_mem_densitySpace`, `buresSeq_mem_densitySpace`,
  `abs_sqrt_buresSeq_mul_sqrt_buresLimit_apply`, `fidelity_buresSeq_buresLimit`,
  `tendsto_fidelity_buresSeq_buresLimit`, `tendsto_buresDist_buresSeq_buresLimit`,
  `not_tendsto_norm_buresSeq_buresLimit`.
* Example `\label{e:noncomm-nonunital}` (`main2.tex` L728): `matrixTrace`,
  `isFaithfulTrace_matrixTrace`, `buresSeq_matrixLift_example`.
* Example at `main2.tex` L828–852: `tentSeq`, `tentSeq_mem_densitySpace`,
  `fidelity_tentSeq_eq_zero`, `buresDist_tentSeq_eq_one`,
  `tentSeq_not_totallyBounded_not_compact`, `tentSeqIcc`, `tentSeqIcc_mem_densitySpace`,
  `buresDist_tentSeqIcc_eq_one`, `tentSeqIcc_not_totallyBounded_not_compact`.
* Example `\label{e:quantized}` (`main2.tex` L856–881): `dyadicMeasure`, `dyadicTrace`,
  `dyadicBasisSeq`, `dyadicBasisSeq_mem_densitySpace`, `buresDist_dyadicBasisSeq_eq_one`,
  `dyadicBasisSeq_not_totallyBounded_not_compact`, `dyadicOnePointMeasure`,
  `dyadicOnePointMeasure_infty`, `dyadicOnePointTrace`, `dyadicOnePointSeq`,
  `dyadicOnePointSeq_mem_densitySpace`, `buresDist_dyadicOnePointSeq_eq_one`,
  `dyadicOnePointSeq_not_totallyBounded_not_compact`.
* Example `\label{e:quantized-N}` (`main2.tex` L883–885): `tentSeq_matrixLift_example`,
  `dyadicBasisSeq_matrixLift_example`, `tentSeqIcc_matrixLift_example`,
  `dyadicOnePointSeq_matrixLift_example`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology CStarAlgebra
open scoped BoundedContinuousFunction CStarAlgebra ComplexOrder ENNReal NNReal ZeroAtInfty

namespace Papers.arxiv_2604_02117

open scoped ZeroAtInftyOrder ContinuousMapOrder

/-! ### Standard Matrix Trace on `CStarMatrix (Fin N) (Fin N) ℂ` -/

section MatrixTrace

private lemma sum_diag_star_mul_self (N : ℕ) (B : CStarMatrix (Fin N) (Fin N) ℂ) :
    (∑ i : Fin N, (star B * B) i i) =
      ((∑ i : Fin N, ∑ j : Fin N, ‖B j i‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.ofReal_sum]
  change ∑ j : Fin N, (star B) i j * B j i = _
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change star (B j i) * B j i = ((‖B j i‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

/-- The standard matrix trace `M ↦ ∑ i, M i i` on `CStarMatrix (Fin N) (Fin N) ℂ`, packaged as a
positive continuous linear functional. -/
def matrixTrace (N : ℕ) : CStarMatrix (Fin N) (Fin N) ℂ →P[ℂ] ℂ :=
  PositiveContinuousLinearMap.mk₀
    (LinearMap.mkContinuous
      { toFun := fun M ↦ ∑ i : Fin N, M i i
        map_add' := fun _ _ ↦ Finset.sum_add_distrib
        map_smul' := fun c M ↦ by
          change ∑ i : Fin N, c * M i i = c * ∑ i : Fin N, M i i
          exact (Finset.mul_sum Finset.univ (fun i ↦ M i i) c).symm }
      (N : ℝ) fun M ↦ by
        calc ‖∑ i : Fin N, M i i‖
            ≤ ∑ i : Fin N, ‖M i i‖ := norm_sum_le _ _
          _ ≤ ∑ _i : Fin N, ‖M‖ := Finset.sum_le_sum fun _ _ ↦ CStarMatrix.norm_entry_le_norm
          _ = (N : ℝ) * ‖M‖ := by simp)
    fun M hM ↦ by
      let B : CStarMatrix (Fin N) (Fin N) ℂ := CFC.sqrt M
      have hM_eq : M = star B * B := by
        rw [(CFC.sqrt_nonneg M).star_eq, CFC.sqrt_mul_sqrt_self M hM]
      change 0 ≤ ∑ i : Fin N, M i i
      rw [hM_eq, sum_diag_star_mul_self]
      exact Complex.zero_le_real.mpr
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)

@[simp, grind =]
theorem matrixTrace_apply (N : ℕ) (M : CStarMatrix (Fin N) (Fin N) ℂ) :
    matrixTrace N M = ∑ i : Fin N, M i i := by rfl

/-- Evaluating the standard matrix trace on the identity matrix gives `N`. -/
@[grind =]
theorem matrixTrace_one (N : ℕ) : matrixTrace N 1 = (N : ℂ) := by
  rw [matrixTrace_apply]
  have hdiag : ∀ i : Fin N, (1 : CStarMatrix (Fin N) (Fin N) ℂ) i i = 1 := fun i ↦ by
    change Matrix.diagonal (fun _ : Fin N ↦ (1 : ℂ)) i i = 1
    simp
  simp [hdiag]

/-- The standard matrix trace on `CStarMatrix (Fin N) (Fin N) ℂ` is a trace. -/
theorem isTrace_matrixTrace (N : ℕ) : IsTrace (matrixTrace N) := by
  intro A B
  rw [matrixTrace_apply, matrixTrace_apply]
  change ∑ i : Fin N, ∑ j : Fin N, A i j * B j i = ∑ j : Fin N, ∑ i : Fin N, B j i * A i j
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The standard matrix trace on `CStarMatrix (Fin N) (Fin N) ℂ` is faithful. -/
theorem isFaithful_matrixTrace (N : ℕ) : IsFaithful (matrixTrace N) := by
  intro M hM h0
  let B : CStarMatrix (Fin N) (Fin N) ℂ := CFC.sqrt M
  have hM_eq : M = star B * B := by
    rw [(CFC.sqrt_nonneg M).star_eq, CFC.sqrt_mul_sqrt_self M hM]
  rw [matrixTrace_apply, hM_eq, sum_diag_star_mul_self] at h0
  have hreal0 : ∑ i : Fin N, ∑ j : Fin N, ‖B j i‖ ^ 2 = 0 := Complex.ofReal_eq_zero.mp h0
  have hB0 : B = 0 := by
    ext j i
    have hi : ∑ j' : Fin N, ‖B j' i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        Finset.sum_nonneg fun l _ ↦ sq_nonneg _).mp hreal0 i (Finset.mem_univ i)
    have hji : ‖B j i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hji)
  rw [hM_eq, hB0, mul_zero]

/-- The standard matrix trace on `CStarMatrix (Fin N) (Fin N) ℂ` is a faithful trace. -/
theorem isFaithfulTrace_matrixTrace (N : ℕ) : IsFaithfulTrace (matrixTrace N) :=
  ⟨isTrace_matrixTrace N, isFaithful_matrixTrace N⟩

end MatrixTrace

/-! ### Example (`main2.tex` L627–678 & L728): Bures Convergence Without C⋆-Norm Convergence -/

section BuresVsNormExample

/-- Real-valued limit density `f` on `[0, 1]` from Section 3 (`main2.tex` L629–634):
`f(x) = (18 / 5) * x` on `(0, 1/3]` and `f(x) = 6 / 5` on `(1/3, 1]`. -/
def buresLimitReal (x : ℝ) : ℝ :=
  min ((18 / 5 : ℝ) * x) (6 / 5)

theorem buresLimitReal_eq_if (x : ℝ) :
    buresLimitReal x = if x ≤ 1 / 3 then (18 / 5 : ℝ) * x else (6 / 5 : ℝ) := by
  unfold buresLimitReal
  split_ifs with h
  · exact min_eq_left (by linarith)
  · exact min_eq_right (by linarith)

private lemma continuous_buresLimitReal : Continuous buresLimitReal := by
  unfold buresLimitReal
  fun_prop

private lemma buresLimitReal_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ buresLimitReal x :=
  le_min (by positivity) (by norm_num)

/-- Limit density element `f ∈ C₀((0, 1], ℂ)` from Section 3 (`main2.tex` L629–634). -/
def buresLimit : C₀(Set.Ioc (0 : ℝ) 1, ℂ) :=
  zeroAtInftyOfIccZero (fun x ↦ (buresLimitReal x : ℂ))
    (Complex.continuous_ofReal.comp continuous_buresLimitReal).continuousOn
    (by simp [buresLimitReal_eq_if])

@[simp, grind =]
theorem buresLimit_apply (x : Set.Ioc (0 : ℝ) 1) :
    buresLimit x = (buresLimitReal x.1 : ℂ) := by
  rw [buresLimit, zeroAtInftyOfIccZero_apply]

/-- Real-valued sequence `f_{n+1}` on `[0, 1]` from Section 3 (`main2.tex` L636–642), indexed by
`n : ℕ` corresponding to `k = n + 1 ≥ 1` in the paper. -/
def buresSeqReal (n : ℕ) (x : ℝ) : ℝ :=
  min ((18 * (2 : ℝ) ^ (n + 1)) / (5 * (2 : ℝ) ^ (n + 1) - 3) * x)
    (min ((6 * (2 : ℝ) ^ (n + 1)) / (5 * (2 : ℝ) ^ (n + 1) - 3))
      (-(6 * (4 : ℝ) ^ (n + 1)) / (5 * (2 : ℝ) ^ (n + 1) - 3) * (x - 1)))

private lemma denom_pos (n : ℕ) : (0 : ℝ) < 5 * (2 : ℝ) ^ (n + 1) - 3 := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le n))
  linarith

private lemma one_third_lt_cutoff (n : ℕ) : (1 / 3 : ℝ) < 1 - (2 : ℝ)⁻¹ ^ (n + 1) := by
  have hle : (2 : ℝ)⁻¹ ^ (n + 1) ≤ (1 / 2 : ℝ) := by
    calc (2 : ℝ)⁻¹ ^ (n + 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_succ (Nat.zero_le n))
      _ = 1 / 2 := by norm_num
  linarith

private lemma cutoff_lt_one (n : ℕ) : (1 - (2 : ℝ)⁻¹ ^ (n + 1) : ℝ) < 1 := by
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 1) := by positivity
  linarith

private lemma four_pow_mul_inv_two_pow (n : ℕ) :
    (4 : ℝ) ^ (n + 1) * (2 : ℝ)⁻¹ ^ (n + 1) = (2 : ℝ) ^ (n + 1) := by
  rw [← mul_pow]
  norm_num

/-- Exact piecewise formula for `buresSeqReal n` matching `main2.tex` L636–642. -/
theorem buresSeqReal_eq_if (n : ℕ) (x : ℝ) :
    buresSeqReal n x =
      if x ≤ 1 / 3 then
        (18 * (2 : ℝ) ^ (n + 1)) / (5 * (2 : ℝ) ^ (n + 1) - 3) * x
      else if x < 1 - (2 : ℝ)⁻¹ ^ (n + 1) then
        (6 * (2 : ℝ) ^ (n + 1)) / (5 * (2 : ℝ) ^ (n + 1) - 3)
      else
        -(6 * (4 : ℝ) ^ (n + 1)) / (5 * (2 : ℝ) ^ (n + 1) - 3) * (x - 1) := by
  have hD : 0 < 5 * (2 : ℝ) ^ (n + 1) - 3 := denom_pos n
  have hc1 : (1 / 3 : ℝ) < 1 - (2 : ℝ)⁻¹ ^ (n + 1) := one_third_lt_cutoff n
  have h42 : (4 : ℝ) ^ (n + 1) * (2 : ℝ)⁻¹ ^ (n + 1) = (2 : ℝ) ^ (n + 1) :=
    four_pow_mul_inv_two_pow n
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
  have h4_pos : (0 : ℝ) < (4 : ℝ) ^ (n + 1) := by positivity
  have hBC : ∀ y : ℝ, (6 * (2 : ℝ) ^ (n + 1)) / (5 * (2 : ℝ) ^ (n + 1) - 3) ≤
      -(6 * (4 : ℝ) ^ (n + 1)) / (5 * (2 : ℝ) ^ (n + 1) - 3) * (y - 1) ↔
      y ≤ 1 - (2 : ℝ)⁻¹ ^ (n + 1) := by
    intro y
    have hrew : -(6 * (4 : ℝ) ^ (n + 1)) / (5 * (2 : ℝ) ^ (n + 1) - 3) * (y - 1) =
        (6 * (4 : ℝ) ^ (n + 1) * (1 - y)) / (5 * (2 : ℝ) ^ (n + 1) - 3) := by ring
    rw [hrew, div_le_div_iff_of_pos_right hD]
    constructor <;> intro h <;> nlinarith [h42, h4_pos]
  unfold buresSeqReal
  split_ifs with h1 h2
  · have hAB : (18 * (2 : ℝ) ^ (n + 1)) / (5 * (2 : ℝ) ^ (n + 1) - 3) * x ≤
        (6 * (2 : ℝ) ^ (n + 1)) / (5 * (2 : ℝ) ^ (n + 1) - 3) := by
      have : (18 * (2 : ℝ) ^ (n + 1)) * x ≤ 6 * (2 : ℝ) ^ (n + 1) := by nlinarith
      calc (18 * (2 : ℝ) ^ (n + 1)) / (5 * (2 : ℝ) ^ (n + 1) - 3) * x
          = ((18 * (2 : ℝ) ^ (n + 1)) * x) / (5 * (2 : ℝ) ^ (n + 1) - 3) := by ring
        _ ≤ (6 * (2 : ℝ) ^ (n + 1)) / (5 * (2 : ℝ) ^ (n + 1) - 3) :=
            div_le_div_of_nonneg_right this hD.le
    rw [min_eq_left ((hBC x).mpr (h1.trans hc1.le)), min_eq_left hAB]
  · have hBA : (6 * (2 : ℝ) ^ (n + 1)) / (5 * (2 : ℝ) ^ (n + 1) - 3) ≤
        (18 * (2 : ℝ) ^ (n + 1)) / (5 * (2 : ℝ) ^ (n + 1) - 3) * x := by
      have : 6 * (2 : ℝ) ^ (n + 1) ≤ (18 * (2 : ℝ) ^ (n + 1)) * x := by
        nlinarith [not_le.mp h1]
      calc (6 * (2 : ℝ) ^ (n + 1)) / (5 * (2 : ℝ) ^ (n + 1) - 3)
          ≤ ((18 * (2 : ℝ) ^ (n + 1)) * x) / (5 * (2 : ℝ) ^ (n + 1) - 3) :=
            div_le_div_of_nonneg_right this hD.le
        _ = (18 * (2 : ℝ) ^ (n + 1)) / (5 * (2 : ℝ) ^ (n + 1) - 3) * x := by ring
    rw [min_eq_left ((hBC x).mpr h2.le), min_eq_right hBA]
  · have hCB : -(6 * (4 : ℝ) ^ (n + 1)) / (5 * (2 : ℝ) ^ (n + 1) - 3) * (x - 1) ≤
        (6 * (2 : ℝ) ^ (n + 1)) / (5 * (2 : ℝ) ^ (n + 1) - 3) := by
      have hrew : -(6 * (4 : ℝ) ^ (n + 1)) / (5 * (2 : ℝ) ^ (n + 1) - 3) * (x - 1) =
          (6 * (4 : ℝ) ^ (n + 1) * (1 - x)) / (5 * (2 : ℝ) ^ (n + 1) - 3) := by ring
      rw [hrew, div_le_div_iff_of_pos_right hD]
      nlinarith [not_lt.mp h2, h42, h4_pos]
    have hBA : (6 * (2 : ℝ) ^ (n + 1)) / (5 * (2 : ℝ) ^ (n + 1) - 3) ≤
        (18 * (2 : ℝ) ^ (n + 1)) / (5 * (2 : ℝ) ^ (n + 1) - 3) * x := by
      have : 6 * (2 : ℝ) ^ (n + 1) ≤ (18 * (2 : ℝ) ^ (n + 1)) * x := by
        nlinarith [not_le.mp h1]
      calc (6 * (2 : ℝ) ^ (n + 1)) / (5 * (2 : ℝ) ^ (n + 1) - 3)
          ≤ ((18 * (2 : ℝ) ^ (n + 1)) * x) / (5 * (2 : ℝ) ^ (n + 1) - 3) :=
            div_le_div_of_nonneg_right this hD.le
        _ = (18 * (2 : ℝ) ^ (n + 1)) / (5 * (2 : ℝ) ^ (n + 1) - 3) * x := by ring
    rw [min_eq_right hCB, min_eq_right (hCB.trans hBA)]

private lemma continuous_buresSeqReal (n : ℕ) : Continuous (buresSeqReal n) := by
  unfold buresSeqReal
  fun_prop

private lemma buresSeqReal_nonneg (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ buresSeqReal n x := by
  have hD : 0 < 5 * (2 : ℝ) ^ (n + 1) - 3 := denom_pos n
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  refine le_min (by positivity) (le_min (by positivity) ?_)
  have hrew : -(6 * (4 : ℝ) ^ (n + 1)) / (5 * (2 : ℝ) ^ (n + 1) - 3) * (x - 1) =
      (6 * (4 : ℝ) ^ (n + 1)) / (5 * (2 : ℝ) ^ (n + 1) - 3) * (1 - x) := by ring
  rw [hrew]
  positivity

/-- Sequence `(f_{n+1})` in `C₀((0, 1], ℂ)` from Section 3 (`main2.tex` L636–642). -/
def buresSeq (n : ℕ) : C₀(Set.Ioc (0 : ℝ) 1, ℂ) :=
  zeroAtInftyOfIccZero (fun x ↦ (buresSeqReal n x : ℂ))
    (Complex.continuous_ofReal.comp (continuous_buresSeqReal n)).continuousOn
    (by simp [buresSeqReal_eq_if])

@[simp, grind =]
theorem buresSeq_apply (n : ℕ) (x : Set.Ioc (0 : ℝ) 1) :
    buresSeq n x = (buresSeqReal n x.1 : ℂ) := by
  rw [buresSeq, zeroAtInftyOfIccZero_apply]

/-- `buresLimit` lies in `densitySpace lebesgueIocTrace`. -/
theorem buresLimit_mem_densitySpace : buresLimit ∈ densitySpace lebesgueIocTrace := by
  rw [mem_densitySpace_iff]
  refine ⟨zeroAtInfty_nonneg_iff.mpr fun x ↦ ?_, ?_⟩
  · rw [buresLimit_apply]
    exact Complex.zero_le_real.mpr (buresLimitReal_nonneg x.2.1.le)
  rw [lebesgueIocTrace_apply]
  have hfun : (fun x : Set.Ioc (0 : ℝ) 1 ↦ buresLimit x) =
      fun x : Set.Ioc (0 : ℝ) 1 ↦ (buresLimitReal x.1 : ℂ) :=
    funext buresLimit_apply
  rw [hfun, integral_complex_ofReal, integral_lebesgueIoc_eq_intervalIntegral buresLimitReal]
  have hint : ∫ x in (0 : ℝ)..1, buresLimitReal x = 1 := by
    have h1 : IntervalIntegrable buresLimitReal volume 0 (1 / 3) :=
      continuous_buresLimitReal.intervalIntegrable _ _
    have h2 : IntervalIntegrable buresLimitReal volume (1 / 3) 1 :=
      continuous_buresLimitReal.intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hl : ∫ x in (0 : ℝ)..(1 / 3), buresLimitReal x =
        ∫ x in (0 : ℝ)..(1 / 3), (18 / 5 : ℝ) * x := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rw [buresLimitReal_eq_if]
      simp only [hx.2, ↓reduceIte]
    have hr : ∫ x in (1 / 3 : ℝ)..1, buresLimitReal x =
        ∫ _ in (1 / 3 : ℝ)..1, (6 / 5 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with x hx
      rw [Set.uIoc_of_le (by norm_num)] at hx
      rw [buresLimitReal_eq_if]
      simp only [not_le.mpr hx.1, ↓reduceIte]
    rw [hl, hr, intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
      smul_eq_mul]
    norm_num
  rw [hint, Complex.ofReal_one]

/-- Every `buresSeq n` lies in `densitySpace lebesgueIocTrace`. -/
theorem buresSeq_mem_densitySpace (n : ℕ) : buresSeq n ∈ densitySpace lebesgueIocTrace := by
  rw [mem_densitySpace_iff]
  refine ⟨zeroAtInfty_nonneg_iff.mpr fun x ↦ ?_, ?_⟩
  · rw [buresSeq_apply]
    exact Complex.zero_le_real.mpr (buresSeqReal_nonneg n x.2.1.le x.2.2)
  rw [lebesgueIocTrace_apply]
  have hfun : (fun x : Set.Ioc (0 : ℝ) 1 ↦ buresSeq n x) =
      fun x : Set.Ioc (0 : ℝ) 1 ↦ (buresSeqReal n x.1 : ℂ) :=
    funext (buresSeq_apply n)
  rw [hfun, integral_complex_ofReal, integral_lebesgueIoc_eq_intervalIntegral (buresSeqReal n)]
  have hD : (5 * (2 : ℝ) ^ (n + 1) - 3 : ℝ) ≠ 0 := (denom_pos n).ne'
  have hc1 : (1 / 3 : ℝ) < 1 - (2 : ℝ)⁻¹ ^ (n + 1) := one_third_lt_cutoff n
  have hc2 : (1 - (2 : ℝ)⁻¹ ^ (n + 1) : ℝ) < 1 := cutoff_lt_one n
  let c : ℝ := 1 - (2 : ℝ)⁻¹ ^ (n + 1)
  have hint : ∫ x in (0 : ℝ)..1, buresSeqReal n x = 1 := by
    have h12 : IntervalIntegrable (buresSeqReal n) volume 0 (1 / 3) :=
      (continuous_buresSeqReal n).intervalIntegrable _ _
    have h23 : IntervalIntegrable (buresSeqReal n) volume (1 / 3) c :=
      (continuous_buresSeqReal n).intervalIntegrable _ _
    have h34 : IntervalIntegrable (buresSeqReal n) volume c 1 :=
      (continuous_buresSeqReal n).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals (h12.trans h23) h34,
      ← intervalIntegral.integral_add_adjacent_intervals h12 h23]
    have i1 : ∫ x in (0 : ℝ)..(1 / 3), buresSeqReal n x =
        ∫ x in (0 : ℝ)..(1 / 3),
          (18 * (2 : ℝ) ^ (n + 1)) / (5 * (2 : ℝ) ^ (n + 1) - 3) * x := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rw [buresSeqReal_eq_if]
      simp only [hx.2, ↓reduceIte]
    have hnec : ∀ᵐ x : ℝ ∂volume, x ≠ c := by rw [ae_iff]; simp
    have i2 : ∫ x in (1 / 3 : ℝ)..c, buresSeqReal n x =
        ∫ _ in (1 / 3 : ℝ)..c,
          (6 * (2 : ℝ) ^ (n + 1)) / (5 * (2 : ℝ) ^ (n + 1) - 3) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hnec] with x hxne hx
      rw [Set.uIoc_of_le hc1.le] at hx
      rw [buresSeqReal_eq_if]
      simp only [not_le.mpr hx.1, lt_of_le_of_ne hx.2 hxne, ↓reduceIte]
    have i3 : ∫ x in c..1, buresSeqReal n x =
        ∫ x in c..1,
          -(6 * (4 : ℝ) ^ (n + 1)) / (5 * (2 : ℝ) ^ (n + 1) - 3) * (x - 1) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hc2.le] at hx
      rw [buresSeqReal_eq_if]
      simp only [not_le.mpr (lt_of_lt_of_le hc1 hx.1), not_lt.mpr hx.1, ↓reduceIte]
    rw [i1, i2, i3, intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u) (1 : ℝ), integral_id]
    have hpow : (4 : ℝ) ^ (n + 1) * ((2 : ℝ)⁻¹ ^ (n + 1)) ^ 2 = 1 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 (n + 1), pow_mul,
        ← mul_pow, ← mul_pow]
      norm_num
    have hpow1 : (2 : ℝ) ^ (n + 1) * (2 : ℝ)⁻¹ ^ (n + 1) = 1 := by
      rw [← mul_pow]; norm_num
    have ht1 : 18 * (2 : ℝ) ^ (n + 1) / (5 * (2 : ℝ) ^ (n + 1) - 3) *
        (((1 / 3 : ℝ) ^ 2 - 0 ^ 2) / 2) =
        (2 : ℝ) ^ (n + 1) / (5 * (2 : ℝ) ^ (n + 1) - 3) := by ring
    have ht2 : (c - 1 / 3) * (6 * (2 : ℝ) ^ (n + 1) / (5 * (2 : ℝ) ^ (n + 1) - 3)) =
        (4 * (2 : ℝ) ^ (n + 1) - 6) / (5 * (2 : ℝ) ^ (n + 1) - 3) := by
      dsimp only [c]
      rw [mul_div_assoc']
      congr 1
      linear_combination -6 * hpow1
    have ht3 : -(6 * (4 : ℝ) ^ (n + 1)) / (5 * (2 : ℝ) ^ (n + 1) - 3) *
        (((1 - 1) ^ 2 - (c - 1) ^ 2) / 2) = 3 / (5 * (2 : ℝ) ^ (n + 1) - 3) := by
      dsimp only [c]
      rw [div_mul_eq_mul_div]
      congr 1
      linear_combination 3 * hpow
    rw [ht1, ht2, ht3, ← add_div, ← add_div,
      show (2 : ℝ) ^ (n + 1) + (4 * (2 : ℝ) ^ (n + 1) - 6) + 3 =
        5 * (2 : ℝ) ^ (n + 1) - 3 by ring, div_self hD]
  rw [hint, Complex.ofReal_one]

private lemma two_rpow_half_eq_sqrt (k : ℕ) :
    (2 : ℝ) ^ ((k : ℝ) / 2) = Real.sqrt ((2 : ℝ) ^ k) := by
  symm
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),
    ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_two, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

private lemma four_rpow_half_eq_two_pow (k : ℕ) :
    (4 : ℝ) ^ ((k : ℝ) / 2) = (2 : ℝ) ^ k := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [h4, ← Real.rpow_mul (by norm_num),
    show (2 : ℝ) * ((k : ℝ) / 2) = (k : ℝ) by ring, Real.rpow_natCast]

private lemma two_rpow_one_sub_half (k : ℕ) :
    (2 : ℝ) ^ (1 - (k : ℝ) / 2) = 2 / Real.sqrt ((2 : ℝ) ^ k) := by
  rw [Real.rpow_sub (by norm_num), Real.rpow_one, two_rpow_half_eq_sqrt]

private lemma sqrt_eight_rpow_neg (k : ℕ) :
    Real.sqrt ((8 : ℝ) ^ (-(k : ℝ))) = ((2 : ℝ)⁻¹ ^ k) ^ ((3 : ℝ) / 2) := by
  have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
  have hinv : ((2 : ℝ)⁻¹ ^ k) = (2 : ℝ) ^ (-(k : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
  rw [Real.sqrt_eq_rpow, h8, hinv, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

/-- Pointwise formula for `|√f_{n+1} √f|` on `(0, 1]` (`main2.tex` L654–658). -/
theorem abs_sqrt_buresSeq_mul_sqrt_buresLimit_apply (n : ℕ) (x : Set.Ioc (0 : ℝ) 1) :
    (CFC.abs (CFC.sqrt (buresSeq n) * CFC.sqrt buresLimit)) x =
      if x.1 ≤ 1 / 3 then
        ((18 * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) /
          Real.sqrt (25 * (2 : ℝ) ^ (n + 1) - 15) * x.1 : ℝ) : ℂ)
      else if x.1 < 1 - (2 : ℝ)⁻¹ ^ (n + 1) then
        ((6 * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) /
          Real.sqrt (25 * (2 : ℝ) ^ (n + 1) - 15) : ℝ) : ℂ)
      else
        ((6 * (4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) /
          Real.sqrt (25 * (2 : ℝ) ^ (n + 1) - 15) * Real.sqrt (1 - x.1) : ℝ) : ℂ) := by
  rw [abs_sqrt_mul_sqrt_apply (buresSeq_mem_densitySpace n).1 buresLimit_mem_densitySpace.1 x]
  simp only [buresSeq_apply, buresLimit_apply, Complex.ofReal_re]
  have hD : 0 < 5 * (2 : ℝ) ^ (n + 1) - 3 := denom_pos n
  have h5D : 25 * (2 : ℝ) ^ (n + 1) - 15 = (5 * (2 : ℝ) ^ (n + 1) - 3) * 5 := by ring
  have h25_pos : 0 < 25 * (2 : ℝ) ^ (n + 1) - 15 := by linarith
  split_ifs with h1 h2
  · congr 1
    rw [buresSeqReal_eq_if, buresLimitReal_eq_if, two_rpow_half_eq_sqrt]
    simp only [h1, ↓reduceIte]
    have hx : 0 ≤ x.1 := x.2.1.le
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, div_pow, mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt h25_pos.le, h5D]
    field_simp [hD.ne']
  · congr 1
    rw [buresSeqReal_eq_if, buresLimitReal_eq_if, two_rpow_half_eq_sqrt]
    simp only [h1, h2, ↓reduceIte]
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt h25_pos.le, h5D]
    field_simp [hD.ne']
  · congr 1
    rw [buresSeqReal_eq_if, buresLimitReal_eq_if, four_rpow_half_eq_two_pow]
    simp only [h1, h2, ↓reduceIte]
    have h1x : 0 ≤ 1 - x.1 := sub_nonneg.mpr x.2.2
    have hrew : -(6 * (4 : ℝ) ^ (n + 1)) / (5 * (2 : ℝ) ^ (n + 1) - 3) * (x.1 - 1) * (6 / 5) =
        (36 * (4 : ℝ) ^ (n + 1) * (1 - x.1)) / (25 * (2 : ℝ) ^ (n + 1) - 15) := by
      rw [h5D]
      field_simp [hD.ne']
      ring
    rw [hrew, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, div_pow, mul_pow,
      Real.sq_sqrt h25_pos.le, Real.sq_sqrt h1x]
    have h4eq : ((2 : ℝ) ^ (n + 1)) ^ 2 = (4 : ℝ) ^ (n + 1) := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [h4eq]
    ring

/-- Exact closed-form fidelity formula for `buresSeq n` and `buresLimit` (`main2.tex` L667). -/
theorem fidelity_buresSeq_buresLimit (n : ℕ) :
    fidelity lebesgueIocTrace (buresSeq n) buresLimit =
      (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / Real.sqrt (25 * (2 : ℝ) ^ (n + 1) - 15) +
      (2 : ℝ) ^ (1 - ((n + 1 : ℕ) : ℝ) / 2) * ((2 : ℝ) ^ (n + 2) - 3) /
        Real.sqrt (25 * (2 : ℝ) ^ (n + 1) - 15) +
      (2 : ℝ) ^ (n + 3) * Real.sqrt ((8 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) /
        Real.sqrt (25 * (2 : ℝ) ^ (n + 1) - 15) := by
  rw [lebesgueIocTrace_def,
    fidelity_measureTrace_eq_integral lebesgueIoc (buresSeq_mem_densitySpace n).1
      buresLimit_mem_densitySpace.1]
  let g : ℝ → ℝ := fun x ↦ Real.sqrt (buresSeqReal n x * buresLimitReal x)
  have hfun : (fun x : Set.Ioc (0 : ℝ) 1 ↦
      Real.sqrt ((buresSeq n x).re * (buresLimit x).re)) = fun x : Set.Ioc (0 : ℝ) 1 ↦ g x.1 :=
    funext fun x ↦ by simp [buresSeq_apply, buresLimit_apply, g]
  rw [hfun, integral_lebesgueIoc_eq_intervalIntegral g]
  have hg_cont : Continuous g :=
    Real.continuous_sqrt.comp ((continuous_buresSeqReal n).mul continuous_buresLimitReal)
  let c : ℝ := 1 - (2 : ℝ)⁻¹ ^ (n + 1)
  have hc1 : (1 / 3 : ℝ) < c := one_third_lt_cutoff n
  have hc2 : c < 1 := cutoff_lt_one n
  have hD : 0 < 5 * (2 : ℝ) ^ (n + 1) - 3 := denom_pos n
  have h25_pos : 0 < 25 * (2 : ℝ) ^ (n + 1) - 15 := by linarith
  have h12 : IntervalIntegrable g volume 0 (1 / 3) := hg_cont.intervalIntegrable _ _
  have h23 : IntervalIntegrable g volume (1 / 3) c := hg_cont.intervalIntegrable _ _
  have h34 : IntervalIntegrable g volume c 1 := hg_cont.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (h12.trans h23) h34,
    ← intervalIntegral.integral_add_adjacent_intervals h12 h23]
  have hpt : ∀ x : ℝ, 0 < x → x ≤ 1 →
      g x = if x ≤ 1 / 3 then
          18 * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) /
            Real.sqrt (25 * (2 : ℝ) ^ (n + 1) - 15) * x
        else if x < c then
          6 * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / Real.sqrt (25 * (2 : ℝ) ^ (n + 1) - 15)
        else
          6 * (4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) /
            Real.sqrt (25 * (2 : ℝ) ^ (n + 1) - 15) * Real.sqrt (1 - x) := by
    intro x hx0 hx1
    have h := congrArg Complex.re (abs_sqrt_buresSeq_mul_sqrt_buresLimit_apply n ⟨x, hx0, hx1⟩)
    rw [abs_sqrt_mul_sqrt_apply (buresSeq_mem_densitySpace n).1 buresLimit_mem_densitySpace.1
      ⟨x, hx0, hx1⟩] at h
    simp only [buresSeq_apply, buresLimit_apply, Complex.ofReal_re] at h
    dsimp only [g, c]
    split_ifs at h ⊢ <;> simpa using h
  have int1 : ∫ x in (0 : ℝ)..(1 / 3), g x =
      (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / Real.sqrt (25 * (2 : ℝ) ^ (n + 1) - 15) := by
    have hcongr : ∫ x in (0 : ℝ)..(1 / 3), g x =
        ∫ x in (0 : ℝ)..(1 / 3),
          18 * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) /
            Real.sqrt (25 * (2 : ℝ) ^ (n + 1) - 15) * x := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with x hx
      rw [Set.uIoc_of_le (by norm_num)] at hx
      rw [hpt x hx.1 (hx.2.trans (by norm_num))]
      simp only [hx.2, ↓reduceIte]
    rw [hcongr, intervalIntegral.integral_const_mul, integral_id]
    ring
  have hnec : ∀ᵐ x : ℝ ∂volume, x ≠ c := by rw [ae_iff]; simp
  have int2 : ∫ x in (1 / 3 : ℝ)..c, g x =
      (2 : ℝ) ^ (1 - ((n + 1 : ℕ) : ℝ) / 2) * ((2 : ℝ) ^ (n + 2) - 3) /
        Real.sqrt (25 * (2 : ℝ) ^ (n + 1) - 15) := by
    have hcongr : ∫ x in (1 / 3 : ℝ)..c, g x =
        ∫ _ in (1 / 3 : ℝ)..c,
          6 * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / Real.sqrt (25 * (2 : ℝ) ^ (n + 1) - 15) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hnec] with x hxne hx
      rw [Set.uIoc_of_le hc1.le] at hx
      rw [hpt x (lt_trans (by norm_num) hx.1) (hx.2.trans hc2.le)]
      simp only [not_le.mpr hx.1, lt_of_le_of_ne hx.2 hxne, ↓reduceIte]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, ← mul_div_assoc,
      two_rpow_half_eq_sqrt, two_rpow_one_sub_half]
    refine congrArg (· / Real.sqrt (25 * (2 : ℝ) ^ (n + 1) - 15)) ?_
    have hsq : Real.sqrt ((2 : ℝ) ^ (n + 1)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hinv : (2 : ℝ) ^ (n + 1) * (2 : ℝ)⁻¹ ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
    have hpow2 : (2 : ℝ) ^ (n + 2) = 2 * (2 : ℝ) ^ (n + 1) := pow_succ' 2 (n + 1)
    dsimp only [c]
    field_simp [hsq]
    rw [Real.sq_sqrt (by positivity), hpow2]
    linear_combination -18 * hinv
  have int3 : ∫ x in c..1, g x =
      (2 : ℝ) ^ (n + 3) * Real.sqrt ((8 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) /
        Real.sqrt (25 * (2 : ℝ) ^ (n + 1) - 15) := by
    have hcongr : ∫ x in c..1, g x =
        ∫ x in c..1,
          6 * (4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) /
            Real.sqrt (25 * (2 : ℝ) ^ (n + 1) - 15) * Real.sqrt (1 - x) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hc2.le] at hx
      rw [hpt x (lt_trans (by norm_num) (lt_of_lt_of_le hc1 hx.1)) hx.2]
      simp only [not_le.mpr (lt_of_lt_of_le hc1 hx.1), not_lt.mpr hx.1, ↓reduceIte]
    rw [hcongr, intervalIntegral.integral_const_mul]
    have hsqrt_int : ∫ x in c..1, Real.sqrt (1 - x) =
        (2 / 3 : ℝ) * ((2 : ℝ)⁻¹ ^ (n + 1)) ^ ((3 : ℝ) / 2) := by
      rw [intervalIntegral.integral_comp_sub_left (fun u ↦ Real.sqrt u) (1 : ℝ),
        sub_self, show (1 : ℝ) - c = (2 : ℝ)⁻¹ ^ (n + 1) by dsimp only [c]; ring]
      have hpow_eq : (fun u : ℝ ↦ Real.sqrt u) = fun u : ℝ ↦ u ^ ((1 : ℝ) / 2) :=
        funext Real.sqrt_eq_rpow
      rw [hpow_eq, integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num), sub_zero,
        show ((1 : ℝ) / 2 + 1) = (3 : ℝ) / 2 by norm_num]
      ring
    rw [hsqrt_int, four_rpow_half_eq_two_pow, sqrt_eight_rpow_neg,
      show (2 : ℝ) ^ (n + 3) = 4 * (2 : ℝ) ^ (n + 1) by rw [pow_add]; ring]
    ring
  rw [int1, int2, int3]

/-- The fidelities `fidelity lebesgueIocTrace (buresSeq n) buresLimit` converge to `1`
(`main2.tex` L670–672). -/
theorem tendsto_fidelity_buresSeq_buresLimit :
    Tendsto (fun n : ℕ ↦ fidelity lebesgueIocTrace (buresSeq n) buresLimit) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have hden : Tendsto (fun n : ℕ ↦ Real.sqrt (25 - 15 * (2 : ℝ)⁻¹ ^ (n + 1))) atTop (𝓝 5) := by
    have hinner : Tendsto (fun n : ℕ ↦ (25 : ℝ) - 15 * (2 : ℝ)⁻¹ ^ (n + 1)) atTop (𝓝 25) := by
      simpa using (tendsto_const_nhds (x := (25 : ℝ))).sub (hinv.const_mul 15)
    have hsq : Real.sqrt 25 = 5 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simpa [hsq, Function.comp_def] using (Real.continuous_sqrt.tendsto 25).comp hinner
  have hterm1 : Tendsto
      (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt (25 - 15 * (2 : ℝ)⁻¹ ^ (n + 1))) atTop (𝓝 (1 / 5)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div hden (by norm_num)
  have hterm2 : Tendsto
      (fun n : ℕ ↦ (4 - 6 * (2 : ℝ)⁻¹ ^ (n + 1)) /
        Real.sqrt (25 - 15 * (2 : ℝ)⁻¹ ^ (n + 1))) atTop (𝓝 (4 / 5)) := by
    have hnum : Tendsto (fun n : ℕ ↦ (4 : ℝ) - 6 * (2 : ℝ)⁻¹ ^ (n + 1)) atTop (𝓝 4) := by
      simpa using (tendsto_const_nhds (x := (4 : ℝ))).sub (hinv.const_mul 6)
    exact hnum.div hden (by norm_num)
  have hterm3 : Tendsto
      (fun n : ℕ ↦ (4 * (2 : ℝ)⁻¹ ^ (n + 1)) /
        Real.sqrt (25 - 15 * (2 : ℝ)⁻¹ ^ (n + 1))) atTop (𝓝 0) := by
    have hnum : Tendsto (fun n : ℕ ↦ (4 : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1)) atTop (𝓝 0) := by
      simpa using hinv.const_mul 4
    have hdiv : Tendsto (fun n : ℕ ↦ 4 * (2 : ℝ)⁻¹ ^ (n + 1) /
        Real.sqrt (25 - 15 * (2 : ℝ)⁻¹ ^ (n + 1))) atTop (𝓝 ((0 : ℝ) / 5)) :=
      hnum.div hden (by norm_num)
    rwa [zero_div] at hdiv
  have hsum : Tendsto (fun n : ℕ ↦
      (1 : ℝ) / Real.sqrt (25 - 15 * (2 : ℝ)⁻¹ ^ (n + 1)) +
      (4 - 6 * (2 : ℝ)⁻¹ ^ (n + 1)) / Real.sqrt (25 - 15 * (2 : ℝ)⁻¹ ^ (n + 1)) +
      (4 * (2 : ℝ)⁻¹ ^ (n + 1)) / Real.sqrt (25 - 15 * (2 : ℝ)⁻¹ ^ (n + 1))) atTop (𝓝 1) := by
    simpa only [show (1 / 5 : ℝ) + 4 / 5 + 0 = 1 by norm_num] using (hterm1.add hterm2).add hterm3
  refine hsum.congr fun n ↦ ?_
  rw [fidelity_buresSeq_buresLimit n, two_rpow_half_eq_sqrt, two_rpow_one_sub_half,
    sqrt_eight_rpow_neg]
  have hinv_mul : (2 : ℝ) ^ (n + 1) * (2 : ℝ)⁻¹ ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
  have hfactor : Real.sqrt (25 * (2 : ℝ) ^ (n + 1) - 15) =
      Real.sqrt ((2 : ℝ) ^ (n + 1)) * Real.sqrt (25 - 15 * (2 : ℝ)⁻¹ ^ (n + 1)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    linear_combination 15 * hinv_mul
  have hsq2_pos : 0 < Real.sqrt ((2 : ℝ) ^ (n + 1)) := Real.sqrt_pos.mpr (by positivity)
  have hterm3_num :
      (2 : ℝ) ^ (n + 3) * ((2 : ℝ)⁻¹ ^ (n + 1)) ^ ((3 : ℝ) / 2) =
        4 * (2 : ℝ)⁻¹ ^ (n + 1) * Real.sqrt ((2 : ℝ) ^ (n + 1)) := by
    have h32 : ((2 : ℝ)⁻¹ ^ (n + 1)) ^ ((3 : ℝ) / 2) =
        (2 : ℝ)⁻¹ ^ (n + 1) * Real.sqrt ((2 : ℝ)⁻¹ ^ (n + 1)) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hsqrt_inv : Real.sqrt ((2 : ℝ) ^ (n + 1)) * Real.sqrt ((2 : ℝ)⁻¹ ^ (n + 1)) = 1 := by
      rw [← Real.sqrt_mul (by positivity), hinv_mul, Real.sqrt_one]
    rw [h32, show (2 : ℝ) ^ (n + 3) = 4 * (2 : ℝ) ^ (n + 1) by rw [pow_add]; ring]
    calc 4 * (2 : ℝ) ^ (n + 1) * ((2 : ℝ)⁻¹ ^ (n + 1) * Real.sqrt ((2 : ℝ)⁻¹ ^ (n + 1)))
        = 4 * ((2 : ℝ) ^ (n + 1) * (2 : ℝ)⁻¹ ^ (n + 1)) * Real.sqrt ((2 : ℝ)⁻¹ ^ (n + 1)) := by
            ring
      _ = 4 * Real.sqrt ((2 : ℝ)⁻¹ ^ (n + 1)) := by rw [hinv_mul, mul_one]
      _ = 4 * ((2 : ℝ)⁻¹ ^ (n + 1) * (2 : ℝ) ^ (n + 1)) * Real.sqrt ((2 : ℝ)⁻¹ ^ (n + 1)) := by
            rw [mul_comm ((2 : ℝ)⁻¹ ^ (n + 1)), hinv_mul, mul_one]
      _ = 4 * (2 : ℝ)⁻¹ ^ (n + 1) * Real.sqrt ((2 : ℝ) ^ (n + 1)) *
            (Real.sqrt ((2 : ℝ) ^ (n + 1)) * Real.sqrt ((2 : ℝ)⁻¹ ^ (n + 1))) := by
            rw [← mul_assoc]
            ring_nf
            rw [Real.sq_sqrt (by positivity)]
            ring
      _ = 4 * (2 : ℝ)⁻¹ ^ (n + 1) * Real.sqrt ((2 : ℝ) ^ (n + 1)) := by
            rw [hsqrt_inv, mul_one]
  rw [hfactor, hterm3_num, pow_succ' (2 : ℝ) (n + 1),
    ← add_div, ← add_div, ← div_div, ← div_div, ← div_div, ← add_div, ← add_div]
  refine congrArg (· / Real.sqrt (25 - 15 * (2 : ℝ)⁻¹ ^ (n + 1))) ?_
  field_simp [hsq2_pos.ne']
  rw [Real.sq_sqrt (by positivity)]
  linear_combination -6 * hinv_mul

/-- The Bures distances `buresDist lebesgueIocTrace (buresSeq n) buresLimit` converge to `0`
(`main2.tex` L674–676). -/
theorem tendsto_buresDist_buresSeq_buresLimit :
    Tendsto (fun n : ℕ ↦ buresDist lebesgueIocTrace (buresSeq n) buresLimit) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 - fidelity lebesgueIocTrace (buresSeq n) buresLimit)
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_fidelity_buresSeq_buresLimit
  simpa [buresDist_def, Function.comp_def, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp h1

/-- For every `n`, the C⋆-norm distance between `buresSeq n` and `buresLimit` is at least `6 / 5`
(attained at `x = 1`). -/
theorem norm_buresSeq_sub_buresLimit_ge (n : ℕ) :
    (6 / 5 : ℝ) ≤ ‖buresSeq n - buresLimit‖ := by
  let x1 : Set.Ioc (0 : ℝ) 1 := ⟨1, zero_lt_one, le_rfl⟩
  have hge := ZeroAtInftyContinuousMap.norm_coe_le_norm (buresSeq n - buresLimit) x1
  have h1 : ¬ ((1 : ℝ) ≤ 1 / 3) := by norm_num
  have h2 : ¬ ((1 : ℝ) < 1 - (2 : ℝ)⁻¹ ^ (n + 1)) := by
    have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 1) := by positivity
    linarith
  have hval : (buresSeq n - buresLimit) x1 = -((6 / 5 : ℝ) : ℂ) := by
    change buresSeq n x1 - buresLimit x1 = _
    rw [buresSeq_apply, buresLimit_apply]
    change (buresSeqReal n 1 : ℂ) - (buresLimitReal 1 : ℂ) = _
    rw [buresSeqReal_eq_if, buresLimitReal_eq_if]
    simp only [h1, h2, ↓reduceIte]
    norm_num
  rw [hval, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at hge
  exact hge

/-- `buresSeq` does not converge to `buresLimit` in the C⋆-norm of `C₀((0, 1], ℂ)`
(`main2.tex` L677). -/
theorem not_tendsto_norm_buresSeq_buresLimit :
    ¬ Tendsto buresSeq atTop (𝓝 buresLimit) := by
  intro hlim
  rw [tendsto_iff_norm_sub_tendsto_zero] at hlim
  have hlt : ∀ᶠ n in atTop, ‖buresSeq n - buresLimit‖ < 6 / 5 :=
    (tendsto_order.mp hlim).2 (6 / 5) (by norm_num)
  obtain ⟨n, hn⟩ := hlt.exists
  linarith [norm_buresSeq_sub_buresLimit_ge n]

/-- Noncommutative concrete matrix specialization of Example `\label{e:noncomm-nonunital}`
(`main2.tex` L728): on `C₀((0, 1], M_N(ℂ))` (`N ≥ 1`) with `integralTrace lebesgueIoc
(matrixTrace N)`, the scalar lift of `buresSeq` converges in Bures distance to the scalar lift of
`buresLimit` while failing to converge in the C⋆-norm. -/
theorem buresSeq_matrixLift_example (N : ℕ) [NeZero N] :
    (∀ n : ℕ, scalarLift (matrixTrace N) (buresSeq n) ∈
        densitySpace (integralTrace lebesgueIoc (matrixTrace N))) ∧
      scalarLift (matrixTrace N) buresLimit ∈
        densitySpace (integralTrace lebesgueIoc (matrixTrace N)) ∧
      Tendsto (fun n ↦ buresDist (integralTrace lebesgueIoc (matrixTrace N))
        (scalarLift (matrixTrace N) (buresSeq n))
        (scalarLift (matrixTrace N) buresLimit)) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n ↦ scalarLift (matrixTrace N) (buresSeq n)) atTop
        (𝓝 (scalarLift (matrixTrace N) buresLimit)) :=
  tendsto_buresDist_and_not_tendsto_norm_scalarLift lebesgueIoc (isFaithful_matrixTrace N)
    (fun n ↦ lebesgueIocTrace_def ▸ buresSeq_mem_densitySpace n)
    (lebesgueIocTrace_def ▸ buresLimit_mem_densitySpace)
    (lebesgueIocTrace_def ▸ tendsto_buresDist_buresSeq_buresLimit)
    not_tendsto_norm_buresSeq_buresLimit

end BuresVsNormExample

/-! ### Example (`main2.tex` L828–852): Tent Sequence on `C₀((0, 1], ℂ)` and `C([0, 1], ℂ)` -/

section TentSequenceExample

/-- Real-valued tent function `f_{n+1}` from `main2.tex` L830–834 (indexed by `n : ℕ` for
paper index `k = n + 1 ≥ 1`), supported on `(2^{-(n+1)}, 2^{-n}) ⊆ (0, 1]`. -/
def tentReal (n : ℕ) (x : ℝ) : ℝ :=
  max 0 (min ((2 : ℝ) ^ (2 * (n + 2)) * (x - (2 : ℝ)⁻¹ ^ (n + 1)))
    (-(2 : ℝ) ^ (2 * (n + 2)) * (x - (2 : ℝ)⁻¹ ^ (n + 1)) + (2 : ℝ) ^ (n + 3)))

private lemma tent_two_mul_inv_mid (n : ℕ) :
    (2 : ℝ) ^ (2 * (n + 2)) * (2 : ℝ)⁻¹ ^ (n + 2) = (2 : ℝ) ^ (n + 2) := by
  have hsplit : 2 * (n + 2) = (n + 2) + (n + 2) := by omega
  rw [hsplit, pow_add, mul_assoc, ← mul_pow]
  norm_num

private lemma tent_two_mul_inv_right (n : ℕ) :
    (2 : ℝ) ^ (2 * (n + 2)) * (2 : ℝ)⁻¹ ^ (n + 1) = (2 : ℝ) ^ (n + 3) := by
  have hsplit : 2 * (n + 2) = (n + 3) + (n + 1) := by omega
  rw [hsplit, pow_add, mul_assoc, ← mul_pow]
  norm_num

/-- Exact piecewise formula for `tentReal n` matching `main2.tex` L830–834. -/
theorem tentReal_eq_if (n : ℕ) (x : ℝ) :
    tentReal n x =
      if (2 : ℝ)⁻¹ ^ (n + 1) < x ∧ x < (2 : ℝ)⁻¹ ^ (n + 1) + (2 : ℝ)⁻¹ ^ (n + 2) then
        (2 : ℝ) ^ (2 * (n + 2)) * (x - (2 : ℝ)⁻¹ ^ (n + 1))
      else if (2 : ℝ)⁻¹ ^ (n + 1) + (2 : ℝ)⁻¹ ^ (n + 2) ≤ x ∧ x < (2 : ℝ)⁻¹ ^ n then
        -(2 : ℝ) ^ (2 * (n + 2)) * (x - (2 : ℝ)⁻¹ ^ (n + 1)) + (2 : ℝ) ^ (n + 3)
      else
        0 := by
  have hmid := tent_two_mul_inv_mid n
  have hright := tent_two_mul_inv_right n
  have h2n : (2 : ℝ)⁻¹ ^ n = 2 * (2 : ℝ)⁻¹ ^ (n + 1) := by rw [pow_succ]; ring
  have h2m : (2 : ℝ) ^ (n + 3) = 2 * (2 : ℝ) ^ (n + 2) := pow_succ' 2 (n + 2)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * (n + 2)) := by positivity
  unfold tentReal
  split_ifs with h1 h2
  · have hL : 0 ≤ (2 : ℝ) ^ (2 * (n + 2)) * (x - (2 : ℝ)⁻¹ ^ (n + 1)) :=
      mul_nonneg hpos.le (sub_nonneg.mpr h1.1.le)
    have hLR : (2 : ℝ) ^ (2 * (n + 2)) * (x - (2 : ℝ)⁻¹ ^ (n + 1)) ≤
        -(2 : ℝ) ^ (2 * (n + 2)) * (x - (2 : ℝ)⁻¹ ^ (n + 1)) + (2 : ℝ) ^ (n + 3) := by
      have hdx : x - (2 : ℝ)⁻¹ ^ (n + 1) ≤ (2 : ℝ)⁻¹ ^ (n + 2) := by linarith [h1.2]
      have := mul_le_mul_of_nonneg_left hdx hpos.le
      linarith
    rw [min_eq_left hLR, max_eq_right hL]
  · have hR : 0 ≤ -(2 : ℝ) ^ (2 * (n + 2)) * (x - (2 : ℝ)⁻¹ ^ (n + 1)) + (2 : ℝ) ^ (n + 3) := by
      have hdx : x - (2 : ℝ)⁻¹ ^ (n + 1) ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by linarith [h2.2]
      have := mul_le_mul_of_nonneg_left hdx hpos.le
      linarith
    have hRL : -(2 : ℝ) ^ (2 * (n + 2)) * (x - (2 : ℝ)⁻¹ ^ (n + 1)) + (2 : ℝ) ^ (n + 3) ≤
        (2 : ℝ) ^ (2 * (n + 2)) * (x - (2 : ℝ)⁻¹ ^ (n + 1)) := by
      have hdx : (2 : ℝ)⁻¹ ^ (n + 2) ≤ x - (2 : ℝ)⁻¹ ^ (n + 1) := by linarith [h2.1]
      have := mul_le_mul_of_nonneg_left hdx hpos.le
      linarith
    rw [min_eq_right hRL, max_eq_right hR]
  · refine max_eq_left ?_
    by_cases hx : x ≤ (2 : ℝ)⁻¹ ^ (n + 1)
    · refine min_le_of_left_le ?_
      have hdx : x - (2 : ℝ)⁻¹ ^ (n + 1) ≤ 0 := sub_nonpos.mpr hx
      nlinarith
    · push Not at hx
      have hge : (2 : ℝ)⁻¹ ^ n ≤ x := by
        by_contra hlt
        push Not at hlt
        by_cases hm : x < (2 : ℝ)⁻¹ ^ (n + 1) + (2 : ℝ)⁻¹ ^ (n + 2)
        · exact h1 ⟨hx, hm⟩
        · exact h2 ⟨not_lt.mp hm, hlt⟩
      refine min_le_of_right_le ?_
      have hdx : (2 : ℝ)⁻¹ ^ (n + 1) ≤ x - (2 : ℝ)⁻¹ ^ (n + 1) := by linarith
      have := mul_le_mul_of_nonneg_left hdx hpos.le
      linarith

private lemma continuous_tentReal (n : ℕ) : Continuous (tentReal n) := by
  unfold tentReal
  fun_prop

private lemma tentReal_nonneg (n : ℕ) (x : ℝ) : 0 ≤ tentReal n x :=
  le_max_left 0 _

private lemma tentReal_zero_of_le (n : ℕ) {x : ℝ} (hx : x ≤ (2 : ℝ)⁻¹ ^ (n + 1)) :
    tentReal n x = 0 := by
  refine max_eq_left (min_le_of_left_le ?_)
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx)

private lemma tentReal_zero_of_ge (n : ℕ) {x : ℝ} (hx : (2 : ℝ)⁻¹ ^ n ≤ x) :
    tentReal n x = 0 := by
  refine max_eq_left (min_le_of_right_le ?_)
  have h2n : (2 : ℝ)⁻¹ ^ n = 2 * (2 : ℝ)⁻¹ ^ (n + 1) := by rw [pow_succ]; ring
  have hdx : (2 : ℝ)⁻¹ ^ (n + 1) ≤ x - (2 : ℝ)⁻¹ ^ (n + 1) := by linarith
  have hle := mul_le_mul_of_nonneg_left hdx (show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * (n + 2)) by positivity)
  linarith [tent_two_mul_inv_right n]

private lemma tentReal_disjoint {m n : ℕ} (hmn : m ≠ n) (x : ℝ) :
    tentReal m x * tentReal n x = 0 := by
  rcases hmn.lt_or_gt with hlt | hgt
  · have hle : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ (m + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hlt
    by_cases hx : x ≤ (2 : ℝ)⁻¹ ^ n
    · rw [tentReal_zero_of_le m (hx.trans hle), zero_mul]
    · rw [tentReal_zero_of_ge n (not_le.mp hx).le, mul_zero]
  · have hle : (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ (n + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hgt
    by_cases hx : x ≤ (2 : ℝ)⁻¹ ^ m
    · rw [tentReal_zero_of_le n (hx.trans hle), mul_zero]
    · rw [tentReal_zero_of_ge m (not_le.mp hx).le, zero_mul]

private lemma integral_tentReal (n : ℕ) : ∫ x in (0 : ℝ)..1, tentReal n x = 1 := by
  let a : ℝ := (2 : ℝ)⁻¹ ^ (n + 1)
  let m : ℝ := (2 : ℝ)⁻¹ ^ (n + 1) + (2 : ℝ)⁻¹ ^ (n + 2)
  let b : ℝ := (2 : ℝ)⁻¹ ^ n
  have ha0 : 0 ≤ a := by positivity
  have ham : a ≤ m := by
    dsimp only [a, m]
    linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 2) by positivity]
  have hmb : m ≤ b := by
    have h1 : b = 2 * a := by dsimp only [a, b]; rw [pow_succ]; ring
    have h2 : (2 : ℝ)⁻¹ ^ (n + 2) ≤ a :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ _)
    have h3 : m = a + (2 : ℝ)⁻¹ ^ (n + 2) := rfl
    linarith
  have hb1 : b ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have h0a : IntervalIntegrable (tentReal n) volume 0 a :=
    (continuous_tentReal n).intervalIntegrable _ _
  have ham_i : IntervalIntegrable (tentReal n) volume a m :=
    (continuous_tentReal n).intervalIntegrable _ _
  have hmb_i : IntervalIntegrable (tentReal n) volume m b :=
    (continuous_tentReal n).intervalIntegrable _ _
  have hb1_i : IntervalIntegrable (tentReal n) volume b 1 :=
    (continuous_tentReal n).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals ((h0a.trans ham_i).trans hmb_i) hb1_i,
    ← intervalIntegral.integral_add_adjacent_intervals (h0a.trans ham_i) hmb_i,
    ← intervalIntegral.integral_add_adjacent_intervals h0a ham_i]
  have i0a : ∫ x in (0 : ℝ)..a, tentReal n x = 0 := by
    have h0 : ∫ x in (0 : ℝ)..a, tentReal n x = ∫ _ in (0 : ℝ)..a, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le ha0] at hx
      exact tentReal_zero_of_le n hx.2
    rw [h0, intervalIntegral.integral_zero]
  have ib1 : ∫ x in b..1, tentReal n x = 0 := by
    have h0 : ∫ x in b..1, tentReal n x = ∫ _ in b..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hb1] at hx
      exact tentReal_zero_of_ge n hx.1
    rw [h0, intervalIntegral.integral_zero]
  have hpow : (2 : ℝ) ^ (2 * (n + 2)) * ((2 : ℝ)⁻¹ ^ (n + 2)) ^ 2 = 1 := by
    rw [mul_comm 2 (n + 2), pow_mul, ← mul_pow, ← mul_pow]; norm_num
  have hnem : ∀ᵐ x : ℝ ∂volume, x ≠ m := by rw [ae_iff]; simp
  have iam : ∫ x in a..m, tentReal n x = (1 / 2 : ℝ) := by
    have hcongr : ∫ x in a..m, tentReal n x =
        ∫ x in a..m, (2 : ℝ) ^ (2 * (n + 2)) * (x - a) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hnem] with x hxne hx
      rw [Set.uIoc_of_le ham] at hx
      rw [tentReal_eq_if]
      have hcond : (2 : ℝ)⁻¹ ^ (n + 1) < x ∧ x < (2 : ℝ)⁻¹ ^ (n + 1) + (2 : ℝ)⁻¹ ^ (n + 2) :=
        ⟨hx.1, lt_of_le_of_ne hx.2 hxne⟩
      simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
      rfl
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u) a, integral_id]
    dsimp only [a, m]
    linear_combination (1 / 2 : ℝ) * hpow
  have hneb : ∀ᵐ x : ℝ ∂volume, x ≠ b := by rw [ae_iff]; simp
  have imb : ∫ x in m..b, tentReal n x = (1 / 2 : ℝ) := by
    have hcongr : ∫ x in m..b, tentReal n x =
        ∫ x in m..b, -(2 : ℝ) ^ (2 * (n + 2)) * (x - a) + (2 : ℝ) ^ (n + 3) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hneb] with x hxne hx
      rw [Set.uIoc_of_le hmb] at hx
      have hge : m ≤ x := hx.1.le
      have hlt : x < b := lt_of_le_of_ne hx.2 hxne
      have hc1 : ¬ ((2 : ℝ)⁻¹ ^ (n + 1) < x ∧ x < (2 : ℝ)⁻¹ ^ (n + 1) + (2 : ℝ)⁻¹ ^ (n + 2)) :=
        fun h ↦ (not_lt.mpr hge) h.2
      have hc2 : (2 : ℝ)⁻¹ ^ (n + 1) + (2 : ℝ)⁻¹ ^ (n + 2) ≤ x ∧ x < (2 : ℝ)⁻¹ ^ n := ⟨hge, hlt⟩
      rw [tentReal_eq_if]
      simp only [hc1, hc2.1, hc2.2, and_self, ↓reduceIte]
      rfl
    rw [hcongr, intervalIntegral.integral_add
        ((by fun_prop :
          Continuous fun x : ℝ ↦ -(2 : ℝ) ^ (2 * (n + 2)) * (x - a)).intervalIntegrable m b)
        intervalIntegrable_const,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u) a,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    have hb_eq : b = (2 : ℝ)⁻¹ ^ (n + 1) + 2 * (2 : ℝ)⁻¹ ^ (n + 2) := by
      dsimp only [b]; rw [pow_succ, pow_succ]; ring
    have hpow2 : (2 : ℝ) ^ (n + 3) * (2 : ℝ)⁻¹ ^ (n + 2) = 2 := by
      rw [pow_succ', mul_assoc, ← mul_pow]; norm_num
    rw [hb_eq]
    dsimp only [a, m]
    linear_combination -(3 / 2 : ℝ) * hpow + hpow2
  rw [i0a, iam, imb, ib1]
  norm_num

/-- Disjoint-support tent sequence `(f_{n+1})` in `C₀((0, 1], ℂ)` (`main2.tex` L828–851). -/
def tentSeq (n : ℕ) : C₀(Set.Ioc (0 : ℝ) 1, ℂ) :=
  zeroAtInftyOfIccZero (fun x ↦ (tentReal n x : ℂ))
    (Complex.continuous_ofReal.comp (continuous_tentReal n)).continuousOn
    (by simp [tentReal_zero_of_le n (by positivity)])

@[simp, grind =]
theorem tentSeq_apply (n : ℕ) (x : Set.Ioc (0 : ℝ) 1) :
    tentSeq n x = (tentReal n x.1 : ℂ) := by
  rw [tentSeq, zeroAtInftyOfIccZero_apply]

/-- Every `tentSeq n` lies in `densitySpace lebesgueIocTrace`. -/
theorem tentSeq_mem_densitySpace (n : ℕ) : tentSeq n ∈ densitySpace lebesgueIocTrace := by
  rw [mem_densitySpace_iff]
  refine ⟨zeroAtInfty_nonneg_iff.mpr fun x ↦ ?_, ?_⟩
  · rw [tentSeq_apply]
    exact Complex.zero_le_real.mpr (tentReal_nonneg n x.1)
  rw [lebesgueIocTrace_apply]
  have hfun : (fun x : Set.Ioc (0 : ℝ) 1 ↦ tentSeq n x) =
      fun x : Set.Ioc (0 : ℝ) 1 ↦ (tentReal n x.1 : ℂ) :=
    funext (tentSeq_apply n)
  rw [hfun, integral_complex_ofReal, integral_lebesgueIoc_eq_intervalIntegral (tentReal n),
    integral_tentReal n, Complex.ofReal_one]

/-- Distinct elements of `tentSeq` have fidelity `0` (`main2.tex` L845). -/
theorem fidelity_tentSeq_eq_zero {m n : ℕ} (hmn : m ≠ n) :
    fidelity lebesgueIocTrace (tentSeq m) (tentSeq n) = 0 := by
  rw [lebesgueIocTrace_def, fidelity_measureTrace_eq_integral lebesgueIoc
    (tentSeq_mem_densitySpace m).1 (tentSeq_mem_densitySpace n).1]
  have h0 : (fun x : Set.Ioc (0 : ℝ) 1 ↦
      Real.sqrt ((tentSeq m x).re * (tentSeq n x).re)) = fun _ ↦ 0 := by
    ext x
    simp [tentSeq_apply, tentReal_disjoint hmn x.1]
  rw [h0, integral_zero]

/-- Distinct elements of `tentSeq` have Bures distance `1` (`main2.tex` L849). -/
theorem buresDist_tentSeq_eq_one {m n : ℕ} (hmn : m ≠ n) :
    buresDist lebesgueIocTrace (tentSeq m) (tentSeq n) = 1 := by
  rw [buresDist_def, fidelity_tentSeq_eq_zero hmn, sub_zero, Real.sqrt_one]

/-- `tentSeq` witnesses that `(densitySpace lebesgueIocTrace, buresMetricSpace)` has no Bures-Cauchy
or Bures-convergent subsequence, is not totally bounded, and is not compact (`main2.tex` L851). -/
theorem tentSeq_not_totallyBounded_not_compact :
    (¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧
        @CauchySeq (densitySpace lebesgueIocTrace) ℕ
          (buresMetricSpace isFaithfulTrace_lebesgueIocTrace).toUniformSpace _
          (fun k ↦ ⟨tentSeq (φ k), tentSeq_mem_densitySpace (φ k)⟩)) ∧
      (¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a ∈ densitySpace lebesgueIocTrace,
        Tendsto (fun k ↦ buresDist lebesgueIocTrace (tentSeq (φ k)) a) atTop (𝓝 0)) ∧
      ¬ @TotallyBounded (densitySpace lebesgueIocTrace)
          (buresMetricSpace isFaithfulTrace_lebesgueIocTrace).toUniformSpace Set.univ ∧
      ¬ @CompactSpace (densitySpace lebesgueIocTrace)
          (buresMetricSpace isFaithfulTrace_lebesgueIocTrace).toUniformSpace.toTopologicalSpace :=
  not_totallyBounded_and_not_compact_of_pairwise_buresDist_one isFaithfulTrace_lebesgueIocTrace
    tentSeq_mem_densitySpace (fun _ _ h ↦ buresDist_tentSeq_eq_one h)

/-- Extension of `tentSeq` by `0` at `0` into the unital C⋆-algebra `C([0, 1], ℂ)`
(`main2.tex` L851–852). -/
def tentSeqIcc (n : ℕ) : C(Set.Icc (0 : ℝ) 1, ℂ) :=
  ⟨fun x ↦ (tentReal n x.1 : ℂ),
    (Complex.continuous_ofReal.comp (continuous_tentReal n)).comp continuous_subtype_val⟩

@[simp, grind =]
theorem tentSeqIcc_apply (n : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    tentSeqIcc n x = (tentReal n x.1 : ℂ) := by rfl

/-- Every `tentSeqIcc n` lies in `densitySpace lebesgueIccTrace`. -/
theorem tentSeqIcc_mem_densitySpace (n : ℕ) : tentSeqIcc n ∈ densitySpace lebesgueIccTrace := by
  rw [mem_densitySpace_iff]
  refine ⟨compact_nonneg_iff.mpr fun x ↦ Complex.zero_le_real.mpr (tentReal_nonneg n x.1), ?_⟩
  rw [lebesgueIccTrace_apply]
  have hfun : (fun x : Set.Icc (0 : ℝ) 1 ↦ tentSeqIcc n x) =
      fun x : Set.Icc (0 : ℝ) 1 ↦ (tentReal n x.1 : ℂ) := rfl
  rw [hfun, integral_complex_ofReal, integral_lebesgueIcc_eq_intervalIntegral (tentReal n),
    integral_tentReal n, Complex.ofReal_one]

/-- Distinct elements of `tentSeqIcc` have fidelity `0` on `C([0, 1], ℂ)`. -/
theorem fidelity_tentSeqIcc_eq_zero {m n : ℕ} (hmn : m ≠ n) :
    fidelity lebesgueIccTrace (tentSeqIcc m) (tentSeqIcc n) = 0 := by
  rw [lebesgueIccTrace_def, compactMeasureTrace_def,
    fidelity_compactIntegralTrace_eq lebesgueIcc (PositiveContinuousLinearMap.id ℂ ℂ)
      (tentSeqIcc_mem_densitySpace m).1 (tentSeqIcc_mem_densitySpace n).1,
    show integralTrace lebesgueIcc (PositiveContinuousLinearMap.id ℂ ℂ) =
      measureTrace lebesgueIcc from rfl,
    fidelity_measureTrace_eq_integral lebesgueIcc
      (compact_nonneg_iff_zeroAtInfty.mp (tentSeqIcc_mem_densitySpace m).1)
      (compact_nonneg_iff_zeroAtInfty.mp (tentSeqIcc_mem_densitySpace n).1)]
  have h0 : (fun x : Set.Icc (0 : ℝ) 1 ↦
      Real.sqrt ((compactToZeroAtInftyEquiv (tentSeqIcc m) x).re *
        (compactToZeroAtInftyEquiv (tentSeqIcc n) x).re)) = fun _ ↦ 0 := by
    ext x
    simp [tentSeqIcc_apply, tentReal_disjoint hmn x.1]
  rw [h0, integral_zero]

/-- Distinct elements of `tentSeqIcc` have Bures distance `1` on `C([0, 1], ℂ)`. -/
theorem buresDist_tentSeqIcc_eq_one {m n : ℕ} (hmn : m ≠ n) :
    buresDist lebesgueIccTrace (tentSeqIcc m) (tentSeqIcc n) = 1 := by
  rw [buresDist_def, fidelity_tentSeqIcc_eq_zero hmn, sub_zero, Real.sqrt_one]

/-- `tentSeqIcc` witnesses non-total-boundedness and non-compactness of the Bures density space of
the unital C⋆-algebra `C([0, 1], ℂ)` (`main2.tex` L851–852). -/
theorem tentSeqIcc_not_totallyBounded_not_compact :
    (¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧
        @CauchySeq (densitySpace lebesgueIccTrace) ℕ
          (buresMetricSpace isFaithfulTrace_lebesgueIccTrace).toUniformSpace _
          (fun k ↦ ⟨tentSeqIcc (φ k), tentSeqIcc_mem_densitySpace (φ k)⟩)) ∧
      (¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a ∈ densitySpace lebesgueIccTrace,
        Tendsto (fun k ↦ buresDist lebesgueIccTrace (tentSeqIcc (φ k)) a) atTop (𝓝 0)) ∧
      ¬ @TotallyBounded (densitySpace lebesgueIccTrace)
          (buresMetricSpace isFaithfulTrace_lebesgueIccTrace).toUniformSpace Set.univ ∧
      ¬ @CompactSpace (densitySpace lebesgueIccTrace)
          (buresMetricSpace isFaithfulTrace_lebesgueIccTrace).toUniformSpace.toTopologicalSpace :=
  not_totallyBounded_and_not_compact_of_pairwise_buresDist_one isFaithfulTrace_lebesgueIccTrace
    tentSeqIcc_mem_densitySpace (fun _ _ h ↦ buresDist_tentSeqIcc_eq_one h)

end TentSequenceExample

/-! ### Example `\label{e:quantized}` (`main2.tex` L856–881): Dyadic Measure on `ℕ` and
`OnePoint ℕ` -/

namespace OnePointBorel

/-- Scoped Borel measurable space on the Alexandroff one-point compactification `OnePoint X`. -/
scoped instance instMeasurableSpaceOnePoint {X : Type*} [TopologicalSpace X] :
    MeasurableSpace (OnePoint X) :=
  borel (OnePoint X)

/-- Scoped `BorelSpace` witness for `instMeasurableSpaceOnePoint`. -/
scoped instance instBorelSpaceOnePoint {X : Type*} [TopologicalSpace X] :
    BorelSpace (OnePoint X) :=
  ⟨rfl⟩

end OnePointBorel

open scoped OnePointBorel

section DyadicExample

/-- Dyadic probability measure on `ℕ` assigning mass `2^{-(m + 1)}` to `{m}` (`main2.tex` L859–862,
with paper's `k = m + 1 ≥ 1`). -/
def dyadicMeasure : Measure ℕ :=
  Measure.sum fun m : ℕ ↦ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (m + 1)) • Measure.dirac m

theorem dyadicMeasure_singleton (m : ℕ) :
    dyadicMeasure {m} = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (m + 1)) := by
  rw [dyadicMeasure, Measure.sum_apply _ (MeasurableSet.singleton m), tsum_eq_single m]
  · simp
  · intro k hk
    simp [hk.symm]

theorem dyadicMeasure_univ : dyadicMeasure Set.univ = 1 := by
  rw [dyadicMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  have hsum : HasSum (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ (m + 1)) 1 := by
    have hgeom : HasSum (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m) 2 := by
      simpa [show (1 - (2 : ℝ)⁻¹)⁻¹ = 2 by norm_num] using
        hasSum_geometric_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)
    simpa [pow_succ'] using hgeom.mul_left (2 : ℝ)⁻¹
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum.summable,
    hsum.tsum_eq, ENNReal.ofReal_one]

instance instIsProbabilityMeasureDyadic : IsProbabilityMeasure dyadicMeasure :=
  ⟨dyadicMeasure_univ⟩

instance instIsFiniteMeasureDyadic : IsFiniteMeasure dyadicMeasure :=
  inferInstance

instance instIsOpenPosMeasureDyadic : dyadicMeasure.IsOpenPosMeasure where
  open_pos U _ hne := by
    obtain ⟨m, hm⟩ := hne
    have hpos : 0 < dyadicMeasure {m} := by
      rw [dyadicMeasure_singleton]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    exact (lt_of_lt_of_le hpos (measure_mono (Set.singleton_subset_iff.mpr hm))).ne'

/-- Faithful integration trace on `C₀(ℕ, ℂ)` induced by `dyadicMeasure` (`main2.tex` L864). -/
def dyadicTrace : C₀(ℕ, ℂ) →P[ℂ] ℂ :=
  measureTrace dyadicMeasure

@[simp, grind =]
theorem dyadicTrace_apply (f : C₀(ℕ, ℂ)) : dyadicTrace f = ∫ x, f x ∂dyadicMeasure := by rfl

theorem isFaithfulTrace_dyadicTrace : IsFaithfulTrace dyadicTrace :=
  isFaithfulTrace_measureTrace dyadicMeasure

/-- Rescaled indicator sequence `a_{m+1} = 2^{m+1} χ_{m}` in `C₀(ℕ, ℂ)` (`main2.tex` L866). -/
def dyadicBasisSeq (m : ℕ) : C₀(ℕ, ℂ) :=
  ZeroAtInftyContinuousMap.single m (((2 : ℝ) ^ (m + 1) : ℝ) : ℂ)

@[simp, grind =]
theorem dyadicBasisSeq_apply (m k : ℕ) :
    dyadicBasisSeq m k = if k = m then (((2 : ℝ) ^ (m + 1) : ℝ) : ℂ) else 0 :=
  ZeroAtInftyContinuousMap.single_apply m k _

/-- Every `dyadicBasisSeq m` lies in `densitySpace dyadicTrace` (`main2.tex` L868–872). -/
theorem dyadicBasisSeq_mem_densitySpace (m : ℕ) :
    dyadicBasisSeq m ∈ densitySpace dyadicTrace := by
  rw [mem_densitySpace_iff]
  refine ⟨zeroAtInfty_nonneg_iff.mpr fun k ↦ ?_, ?_⟩
  · rw [dyadicBasisSeq_apply]
    split_ifs
    · exact Complex.zero_le_real.mpr (by positivity)
    · exact le_rfl
  · rw [dyadicTrace_apply]
    have hind : (fun k : ℕ ↦ dyadicBasisSeq m k) =
        Set.indicator {m} (fun _ ↦ (((2 : ℝ) ^ (m + 1) : ℝ) : ℂ)) := by
      ext k
      simp [dyadicBasisSeq_apply, Set.indicator_apply]
    rw [hind, integral_indicator_const _ (MeasurableSet.singleton m), Measure.real_def,
      dyadicMeasure_singleton, ENNReal.toReal_ofReal (by positivity), Complex.real_smul,
      ← Complex.ofReal_mul, ← mul_pow]
    norm_num

/-- Distinct elements of `dyadicBasisSeq` have fidelity `0`. -/
theorem fidelity_dyadicBasisSeq_eq_zero {m n : ℕ} (hmn : m ≠ n) :
    fidelity dyadicTrace (dyadicBasisSeq m) (dyadicBasisSeq n) = 0 := by
  rw [dyadicTrace, fidelity_measureTrace_eq_integral dyadicMeasure
    (dyadicBasisSeq_mem_densitySpace m).1 (dyadicBasisSeq_mem_densitySpace n).1]
  have h0 : (fun k : ℕ ↦ Real.sqrt ((dyadicBasisSeq m k).re * (dyadicBasisSeq n k).re)) =
      fun _ ↦ 0 := by
    ext k
    simp only [dyadicBasisSeq_apply]
    by_cases hkm : k = m
    · subst hkm
      simp [hmn]
    · simp [hkm]
  rw [h0, integral_zero]

/-- Distinct elements of `dyadicBasisSeq` have Bures distance `1` (`main2.tex` L875). -/
theorem buresDist_dyadicBasisSeq_eq_one {m n : ℕ} (hmn : m ≠ n) :
    buresDist dyadicTrace (dyadicBasisSeq m) (dyadicBasisSeq n) = 1 := by
  rw [buresDist_def, fidelity_dyadicBasisSeq_eq_zero hmn, sub_zero, Real.sqrt_one]

/-- `dyadicBasisSeq` witnesses that `(densitySpace dyadicTrace, buresMetricSpace)` has no
Bures-Cauchy or Bures-convergent subsequence, is not totally bounded, and is not compact
(`main2.tex` L877). -/
theorem dyadicBasisSeq_not_totallyBounded_not_compact :
    (¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧
        @CauchySeq (densitySpace dyadicTrace) ℕ
          (buresMetricSpace isFaithfulTrace_dyadicTrace).toUniformSpace _
          (fun k ↦ ⟨dyadicBasisSeq (φ k), dyadicBasisSeq_mem_densitySpace (φ k)⟩)) ∧
      (¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a ∈ densitySpace dyadicTrace,
        Tendsto (fun k ↦ buresDist dyadicTrace (dyadicBasisSeq (φ k)) a) atTop (𝓝 0)) ∧
      ¬ @TotallyBounded (densitySpace dyadicTrace)
          (buresMetricSpace isFaithfulTrace_dyadicTrace).toUniformSpace Set.univ ∧
      ¬ @CompactSpace (densitySpace dyadicTrace)
          (buresMetricSpace isFaithfulTrace_dyadicTrace).toUniformSpace.toTopologicalSpace :=
  not_totallyBounded_and_not_compact_of_pairwise_buresDist_one isFaithfulTrace_dyadicTrace
    dyadicBasisSeq_mem_densitySpace (fun _ _ h ↦ buresDist_dyadicBasisSeq_eq_one h)

/-- Pushforward of `dyadicMeasure` to the Alexandroff compactification `OnePoint ℕ`, assigning
measure `0` to `{∞}` (`main2.tex` L880). -/
def dyadicOnePointMeasure : Measure (OnePoint ℕ) :=
  Measure.map (OnePoint.some : ℕ → OnePoint ℕ) dyadicMeasure

private lemma measurable_onePoint_some : Measurable (OnePoint.some : ℕ → OnePoint ℕ) :=
  OnePoint.continuous_coe.measurable

/-- `{∞}` has measure `0` under `dyadicOnePointMeasure` (`main2.tex` L880). -/
@[simp]
theorem dyadicOnePointMeasure_infty : dyadicOnePointMeasure {OnePoint.infty} = 0 := by
  rw [dyadicOnePointMeasure,
    Measure.map_apply measurable_onePoint_some OnePoint.isClosed_infty.measurableSet,
    OnePoint.coe_preimage_infty, measure_empty]

theorem dyadicOnePointMeasure_singleton (m : ℕ) :
    dyadicOnePointMeasure {(m : OnePoint ℕ)} = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (m + 1)) := by
  have hm_meas : MeasurableSet ({(m : OnePoint ℕ)} : Set (OnePoint ℕ)) :=
    (isClosed_singleton (x := (m : OnePoint ℕ))).measurableSet
  rw [dyadicOnePointMeasure, Measure.map_apply measurable_onePoint_some hm_meas]
  have hpre : (OnePoint.some : ℕ → OnePoint ℕ) ⁻¹' {(m : OnePoint ℕ)} = {m} := by
    ext k
    simp [OnePoint.some_eq_iff]
  rw [hpre, dyadicMeasure_singleton]

theorem dyadicOnePointMeasure_univ : dyadicOnePointMeasure Set.univ = 1 := by
  rw [dyadicOnePointMeasure, Measure.map_apply measurable_onePoint_some MeasurableSet.univ,
    Set.preimage_univ, dyadicMeasure_univ]

instance instIsProbabilityMeasureDyadicOnePoint : IsProbabilityMeasure dyadicOnePointMeasure :=
  ⟨dyadicOnePointMeasure_univ⟩

instance instIsFiniteMeasureDyadicOnePoint : IsFiniteMeasure dyadicOnePointMeasure :=
  inferInstance

instance instIsOpenPosMeasureDyadicOnePoint : dyadicOnePointMeasure.IsOpenPosMeasure where
  open_pos U hU hne := by
    obtain ⟨z, hzU⟩ := hne
    have hex : ∃ m : ℕ, (m : OnePoint ℕ) ∈ U := by
      cases z with
      | infty =>
        have hcomp : IsCompact (((↑) : ℕ → OnePoint ℕ) ⁻¹' U)ᶜ :=
          ((OnePoint.isOpen_iff_of_mem hzU).mp hU).2
        have hfin : (((↑) : ℕ → OnePoint ℕ) ⁻¹' U)ᶜ.Finite := hcomp.finite_of_discrete
        obtain ⟨m, hm⟩ := (Set.infinite_univ.sdiff hfin).nonempty
        exact ⟨m, by simpa using hm.2⟩
      | coe m => exact ⟨m, hzU⟩
    obtain ⟨m, hmU⟩ := hex
    have hpos : 0 < dyadicOnePointMeasure {(m : OnePoint ℕ)} := by
      rw [dyadicOnePointMeasure_singleton]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    exact (lt_of_lt_of_le hpos (measure_mono (Set.singleton_subset_iff.mpr hmU))).ne'

/-- Faithful integration trace on the unital C⋆-algebra `C(OnePoint ℕ, ℂ)` induced by
`dyadicOnePointMeasure` (`main2.tex` L880). -/
def dyadicOnePointTrace : C(OnePoint ℕ, ℂ) →P[ℂ] ℂ :=
  compactMeasureTrace dyadicOnePointMeasure

@[simp, grind =]
theorem dyadicOnePointTrace_apply (f : C(OnePoint ℕ, ℂ)) :
    dyadicOnePointTrace f = ∫ x, f x ∂dyadicOnePointMeasure := by rfl

theorem isFaithfulTrace_dyadicOnePointTrace : IsFaithfulTrace dyadicOnePointTrace :=
  isFaithfulTrace_compactMeasureTrace dyadicOnePointMeasure

/-- Extension of `dyadicBasisSeq` by `0` at `∞` into the unital C⋆-algebra `C(OnePoint ℕ, ℂ)`
(`main2.tex` L880). -/
def dyadicOnePointSeq (m : ℕ) : C(OnePoint ℕ, ℂ) :=
  (dyadicBasisSeq m).toOnePoint

@[simp, grind =]
theorem dyadicOnePointSeq_infty (m : ℕ) : dyadicOnePointSeq m OnePoint.infty = 0 :=
  (dyadicBasisSeq m).toOnePoint_infty

@[simp, grind =]
theorem dyadicOnePointSeq_coe (m k : ℕ) :
    dyadicOnePointSeq m (k : OnePoint ℕ) = dyadicBasisSeq m k :=
  (dyadicBasisSeq m).toOnePoint_coe k

/-- Every `dyadicOnePointSeq m` lies in `densitySpace dyadicOnePointTrace`. -/
theorem dyadicOnePointSeq_mem_densitySpace (m : ℕ) :
    dyadicOnePointSeq m ∈ densitySpace dyadicOnePointTrace := by
  rw [mem_densitySpace_iff]
  refine ⟨compact_nonneg_iff.mpr fun z ↦ ?_, ?_⟩
  · cases z with
    | infty => simp
    | coe k =>
      rw [dyadicOnePointSeq_coe, dyadicBasisSeq_apply]
      split_ifs
      · exact Complex.zero_le_real.mpr (by positivity)
      · exact le_rfl
  · rw [dyadicOnePointTrace_apply]
    have hind : (fun z : OnePoint ℕ ↦ dyadicOnePointSeq m z) =
        Set.indicator {(m : OnePoint ℕ)} (fun _ ↦ (((2 : ℝ) ^ (m + 1) : ℝ) : ℂ)) := by
      ext z
      cases z with
      | infty => simp [OnePoint.infty_ne_coe]
      | coe k =>
        by_cases hkm : k = m
        · subst hkm
          simp [dyadicOnePointSeq_coe, dyadicBasisSeq_apply]
        · have hne : (k : OnePoint ℕ) ≠ (m : OnePoint ℕ) :=
            fun h ↦ hkm (OnePoint.coe_eq_coe.mp h)
          simp [dyadicOnePointSeq_coe, dyadicBasisSeq_apply, hkm, hne]
    have hm_meas : MeasurableSet ({(m : OnePoint ℕ)} : Set (OnePoint ℕ)) :=
      (isClosed_singleton (x := (m : OnePoint ℕ))).measurableSet
    rw [hind, integral_indicator_const _ hm_meas, Measure.real_def,
      dyadicOnePointMeasure_singleton, ENNReal.toReal_ofReal (by positivity), Complex.real_smul,
      ← Complex.ofReal_mul, ← mul_pow]
    norm_num

/-- Distinct elements of `dyadicOnePointSeq` have fidelity `0`. -/
theorem fidelity_dyadicOnePointSeq_eq_zero {m n : ℕ} (hmn : m ≠ n) :
    fidelity dyadicOnePointTrace (dyadicOnePointSeq m) (dyadicOnePointSeq n) = 0 := by
  rw [dyadicOnePointTrace, compactMeasureTrace_def,
    fidelity_compactIntegralTrace_eq dyadicOnePointMeasure (PositiveContinuousLinearMap.id ℂ ℂ)
      (dyadicOnePointSeq_mem_densitySpace m).1 (dyadicOnePointSeq_mem_densitySpace n).1,
    show integralTrace dyadicOnePointMeasure (PositiveContinuousLinearMap.id ℂ ℂ) =
      measureTrace dyadicOnePointMeasure from rfl,
    fidelity_measureTrace_eq_integral dyadicOnePointMeasure
      (compact_nonneg_iff_zeroAtInfty.mp (dyadicOnePointSeq_mem_densitySpace m).1)
      (compact_nonneg_iff_zeroAtInfty.mp (dyadicOnePointSeq_mem_densitySpace n).1)]
  have h0 : (fun z : OnePoint ℕ ↦
      Real.sqrt ((compactToZeroAtInftyEquiv (dyadicOnePointSeq m) z).re *
        (compactToZeroAtInftyEquiv (dyadicOnePointSeq n) z).re)) = fun _ ↦ 0 := by
    ext z
    cases z with
    | infty => simp
    | coe k =>
      simp only [compactToZeroAtInftyEquiv_apply, dyadicOnePointSeq_coe, dyadicBasisSeq_apply]
      by_cases hkm : k = m
      · subst hkm
        simp [hmn]
      · simp [hkm]
  rw [h0, integral_zero]

/-- Distinct elements of `dyadicOnePointSeq` have Bures distance `1`. -/
theorem buresDist_dyadicOnePointSeq_eq_one {m n : ℕ} (hmn : m ≠ n) :
    buresDist dyadicOnePointTrace (dyadicOnePointSeq m) (dyadicOnePointSeq n) = 1 := by
  rw [buresDist_def, fidelity_dyadicOnePointSeq_eq_zero hmn, sub_zero, Real.sqrt_one]

/-- `dyadicOnePointSeq` witnesses non-total-boundedness and non-compactness of the Bures density
space of the unital C⋆-algebra `C(OnePoint ℕ, ℂ)` (`main2.tex` L880). -/
theorem dyadicOnePointSeq_not_totallyBounded_not_compact :
    (¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧
        @CauchySeq (densitySpace dyadicOnePointTrace) ℕ
          (buresMetricSpace isFaithfulTrace_dyadicOnePointTrace).toUniformSpace _
          (fun k ↦ ⟨dyadicOnePointSeq (φ k), dyadicOnePointSeq_mem_densitySpace (φ k)⟩)) ∧
      (¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a ∈ densitySpace dyadicOnePointTrace,
        Tendsto (fun k ↦ buresDist dyadicOnePointTrace (dyadicOnePointSeq (φ k)) a) atTop (𝓝 0)) ∧
      ¬ @TotallyBounded (densitySpace dyadicOnePointTrace)
          (buresMetricSpace isFaithfulTrace_dyadicOnePointTrace).toUniformSpace Set.univ ∧
      ¬ @CompactSpace (densitySpace dyadicOnePointTrace)
          (buresMetricSpace
            isFaithfulTrace_dyadicOnePointTrace).toUniformSpace.toTopologicalSpace :=
  not_totallyBounded_and_not_compact_of_pairwise_buresDist_one isFaithfulTrace_dyadicOnePointTrace
    dyadicOnePointSeq_mem_densitySpace (fun _ _ h ↦ buresDist_dyadicOnePointSeq_eq_one h)

end DyadicExample

/-! ### Example `\label{e:quantized-N}` (`main2.tex` L883–885): Noncommutative Matrix Lifts -/

section NoncommutativeNoncompactExamples

/-- Example `\label{e:quantized-N}` (`main2.tex` L883–885) on the non-unital noncommutative
C⋆-algebra `C₀((0, 1], M_N(ℂ))` (`N ≥ 1`): the lifted tent sequence has pairwise Bures distance
`1`, no Bures-convergent subsequence, and witnesses failure of total boundedness and compactness. -/
theorem tentSeq_matrixLift_example (N : ℕ) [NeZero N] :
    let τ := integralTrace lebesgueIoc (matrixTrace N)
    let hτ : IsFaithfulTrace τ :=
      isFaithfulTrace_integralTrace lebesgueIoc (isFaithfulTrace_matrixTrace N)
    (∀ n : ℕ, scalarLift (matrixTrace N) (tentSeq n) ∈ densitySpace τ) ∧
      (∀ m n : ℕ, m ≠ n →
        buresDist τ (scalarLift (matrixTrace N) (tentSeq m))
          (scalarLift (matrixTrace N) (tentSeq n)) = 1) ∧
      (¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a ∈ densitySpace τ,
        Tendsto (fun k ↦ buresDist τ (scalarLift (matrixTrace N) (tentSeq (φ k))) a)
          atTop (𝓝 0)) ∧
      ¬ @TotallyBounded (densitySpace τ) (buresMetricSpace hτ).toUniformSpace Set.univ ∧
      ¬ @CompactSpace (densitySpace τ) (buresMetricSpace hτ).toUniformSpace.toTopologicalSpace := by
  intro τ hτ
  obtain ⟨hmem, hpair, hnosub⟩ :=
    pairwise_buresDist_eq_one_and_no_subseq_scalarLift lebesgueIoc
      (isFaithfulTrace_matrixTrace N)
      (fun n ↦ lebesgueIocTrace_def ▸ tentSeq_mem_densitySpace n)
      (fun _ _ h ↦ lebesgueIocTrace_def ▸ buresDist_tentSeq_eq_one h)
  obtain ⟨_, _, hntb, hncomp⟩ :=
    not_totallyBounded_and_not_compact_of_pairwise_buresDist_one hτ hmem hpair
  exact ⟨hmem, hpair, hnosub, hntb, hncomp⟩

/-- Example `\label{e:quantized-N}` (`main2.tex` L883–885) on the non-unital noncommutative AF
C⋆-algebra `C₀(ℕ, M_N(ℂ))` (`N ≥ 1`): the lifted dyadic basis sequence has pairwise Bures distance
`1`, no Bures-convergent subsequence, and witnesses failure of total boundedness and compactness. -/
theorem dyadicBasisSeq_matrixLift_example (N : ℕ) [NeZero N] :
    let τ := integralTrace dyadicMeasure (matrixTrace N)
    let hτ : IsFaithfulTrace τ :=
      isFaithfulTrace_integralTrace dyadicMeasure (isFaithfulTrace_matrixTrace N)
    (∀ n : ℕ, scalarLift (matrixTrace N) (dyadicBasisSeq n) ∈ densitySpace τ) ∧
      (∀ m n : ℕ, m ≠ n →
        buresDist τ (scalarLift (matrixTrace N) (dyadicBasisSeq m))
          (scalarLift (matrixTrace N) (dyadicBasisSeq n)) = 1) ∧
      (¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a ∈ densitySpace τ,
        Tendsto (fun k ↦ buresDist τ (scalarLift (matrixTrace N) (dyadicBasisSeq (φ k))) a)
          atTop (𝓝 0)) ∧
      ¬ @TotallyBounded (densitySpace τ) (buresMetricSpace hτ).toUniformSpace Set.univ ∧
      ¬ @CompactSpace (densitySpace τ) (buresMetricSpace hτ).toUniformSpace.toTopologicalSpace := by
  intro τ hτ
  obtain ⟨hmem, hpair, hnosub⟩ :=
    pairwise_buresDist_eq_one_and_no_subseq_scalarLift dyadicMeasure
      (isFaithfulTrace_matrixTrace N) dyadicBasisSeq_mem_densitySpace
      (fun _ _ h ↦ buresDist_dyadicBasisSeq_eq_one h)
  obtain ⟨_, _, hntb, hncomp⟩ :=
    not_totallyBounded_and_not_compact_of_pairwise_buresDist_one hτ hmem hpair
  exact ⟨hmem, hpair, hnosub, hntb, hncomp⟩

/-- Example `\label{e:quantized-N}` (`main2.tex` L883–885) on the unital noncommutative C⋆-algebra
`C([0, 1], M_N(ℂ))` (`N ≥ 1`): the lifted tent sequence has pairwise Bures distance `1`, no
Bures-convergent subsequence, and witnesses failure of total boundedness and compactness. -/
theorem tentSeqIcc_matrixLift_example (N : ℕ) [NeZero N] :
    let τ := compactIntegralTrace lebesgueIcc (matrixTrace N)
    let hτ : IsFaithfulTrace τ :=
      isFaithfulTrace_compactIntegralTrace lebesgueIcc (isFaithfulTrace_matrixTrace N)
    (∀ n : ℕ, compactScalarLift (matrixTrace N) (tentSeqIcc n) ∈ densitySpace τ) ∧
      (∀ m n : ℕ, m ≠ n →
        buresDist τ (compactScalarLift (matrixTrace N) (tentSeqIcc m))
          (compactScalarLift (matrixTrace N) (tentSeqIcc n)) = 1) ∧
      (¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a ∈ densitySpace τ,
        Tendsto (fun k ↦ buresDist τ (compactScalarLift (matrixTrace N) (tentSeqIcc (φ k))) a)
          atTop (𝓝 0)) ∧
      ¬ @TotallyBounded (densitySpace τ) (buresMetricSpace hτ).toUniformSpace Set.univ ∧
      ¬ @CompactSpace (densitySpace τ) (buresMetricSpace hτ).toUniformSpace.toTopologicalSpace := by
  intro τ hτ
  have hρ1 : matrixTrace N 1 ≠ 0 := (isFaithful_matrixTrace N).map_one_ne_zero
  have hmem : ∀ n : ℕ, compactScalarLift (matrixTrace N) (tentSeqIcc n) ∈ densitySpace τ :=
    fun n ↦ compactScalarLift_mem_densitySpace lebesgueIcc hρ1
      (lebesgueIccTrace_def ▸ tentSeqIcc_mem_densitySpace n)
  have hpair : ∀ m n : ℕ, m ≠ n →
      buresDist τ (compactScalarLift (matrixTrace N) (tentSeqIcc m))
        (compactScalarLift (matrixTrace N) (tentSeqIcc n)) = 1 :=
    fun m n hmn ↦
      (buresDist_compactScalarLift lebesgueIcc hρ1 (tentSeqIcc_mem_densitySpace m).1
        (tentSeqIcc_mem_densitySpace n).1).trans
        (lebesgueIccTrace_def ▸ buresDist_tentSeqIcc_eq_one hmn)
  obtain ⟨_, hnosub, hntb, hncomp⟩ :=
    not_totallyBounded_and_not_compact_of_pairwise_buresDist_one hτ hmem hpair
  exact ⟨hmem, hpair, hnosub, hntb, hncomp⟩

/-- Example `\label{e:quantized-N}` (`main2.tex` L883–885) on the unital noncommutative AF
C⋆-algebra `C(OnePoint ℕ, M_N(ℂ))` (`N ≥ 1`): the lifted dyadic basis sequence has pairwise Bures
distance `1`, no Bures-convergent subsequence, and witnesses failure of total boundedness and
compactness. -/
theorem dyadicOnePointSeq_matrixLift_example (N : ℕ) [NeZero N] :
    let τ := compactIntegralTrace dyadicOnePointMeasure (matrixTrace N)
    let hτ : IsFaithfulTrace τ :=
      isFaithfulTrace_compactIntegralTrace dyadicOnePointMeasure (isFaithfulTrace_matrixTrace N)
    (∀ n : ℕ, compactScalarLift (matrixTrace N) (dyadicOnePointSeq n) ∈ densitySpace τ) ∧
      (∀ m n : ℕ, m ≠ n →
        buresDist τ (compactScalarLift (matrixTrace N) (dyadicOnePointSeq m))
          (compactScalarLift (matrixTrace N) (dyadicOnePointSeq n)) = 1) ∧
      (¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a ∈ densitySpace τ,
        Tendsto (fun k ↦ buresDist τ (compactScalarLift (matrixTrace N)
          (dyadicOnePointSeq (φ k))) a) atTop (𝓝 0)) ∧
      ¬ @TotallyBounded (densitySpace τ) (buresMetricSpace hτ).toUniformSpace Set.univ ∧
      ¬ @CompactSpace (densitySpace τ) (buresMetricSpace hτ).toUniformSpace.toTopologicalSpace := by
  intro τ hτ
  have hρ1 : matrixTrace N 1 ≠ 0 := (isFaithful_matrixTrace N).map_one_ne_zero
  have hmem : ∀ n : ℕ, compactScalarLift (matrixTrace N) (dyadicOnePointSeq n) ∈ densitySpace τ :=
    fun n ↦ compactScalarLift_mem_densitySpace dyadicOnePointMeasure hρ1
      (dyadicOnePointSeq_mem_densitySpace n)
  have hpair : ∀ m n : ℕ, m ≠ n →
      buresDist τ (compactScalarLift (matrixTrace N) (dyadicOnePointSeq m))
        (compactScalarLift (matrixTrace N) (dyadicOnePointSeq n)) = 1 :=
    fun m n hmn ↦
      (buresDist_compactScalarLift dyadicOnePointMeasure hρ1
        (dyadicOnePointSeq_mem_densitySpace m).1
        (dyadicOnePointSeq_mem_densitySpace n).1).trans (buresDist_dyadicOnePointSeq_eq_one hmn)
  obtain ⟨_, hnosub, hntb, hncomp⟩ :=
    not_totallyBounded_and_not_compact_of_pairwise_buresDist_one hτ hmem hpair
  exact ⟨hmem, hpair, hnosub, hntb, hncomp⟩

end NoncommutativeNoncompactExamples

end Papers.arxiv_2604_02117
