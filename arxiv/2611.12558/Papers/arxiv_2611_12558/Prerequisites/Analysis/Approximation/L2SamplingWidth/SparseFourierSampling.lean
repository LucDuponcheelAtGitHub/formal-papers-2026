/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Moeller, "Gelfand and sampling
   numbers of weighted Wiener spaces", arXiv:2611.12558 (v1), https://arxiv.org/abs/2611.12558.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.QuasiBanach
public import Papers.arxiv_2611_12558.Prerequisites.Analysis.OperatorIdeal.GelfandBernstein.FiniteSequenceWidths
public import PaperLib.Analysis.Approximation.UniversalDiscretization.Defs
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import PaperLib.Analysis.Approximation.L2SamplingWidth.ValleePoussin
import PaperLib.Analysis.Approximation.UniversalDiscretization.Megatheorems
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Nonlinear $L_q$-Sampling Widths and Sparse Fourier Sampling

This module defines the extended and real-valued nonlinear $L_q(\mathbb{T}^d)$ sampling widths
`PaperLib.UnitAddTorus.eSamplingWidthLp` and `PaperLib.UnitAddTorus.samplingWidthLp`
(`1 ≤ q ≤ ∞`) for arbitrary quasi-normed complex function spaces continuously mapped into
`C(UnitAddTorus (Fin d), ℂ)`, the unweighted Wiener extended norm
`PaperLib.UnitAddTorus.wienerENorm`, best $m$-term trigonometric Wiener approximation width
`PaperLib.UnitAddTorus.eBestMTermWiener`, and cubic trigonometric approximation error
`PaperLib.UnitAddTorus.eBestTrigCubeApproxLinfty`.

It proves unconditionally under standard Lean axioms
(`eSamplingWidthLp_le_of_isSparseLpUniversalDiscretization`) that any `4m`-sparse $L_2$-universal
discretization tuple on `[-2M, 2M]^d` yields a nonlinear $L_q$ sampling bound (`2 ≤ q ≤ ∞`) via
tensor de la Vallée Poussin approximation, Stechkin shelling, and $L_2$/$L_\infty$ interpolation.
Combining this reduction with the registered Bourgain / Haviv–Regev $L_2$-universal discretization
pillar (`MeasureTheory.orthonormal_l2_discretization`), it proves the Moeller–Stasyuk–Ullrich
(2026, Theorem 3.7) sampling recovery bound (`msu_eSamplingWidthLp_le` and `msu_samplingWidthLp_le`)
as `@[megatheorem_corollary]` theorems, together with unmarked base-case and sharpness witnesses
under standard Lean axioms.

## Main definitions

* `PaperLib.UnitAddTorus.eSamplingWidthLp`, `PaperLib.UnitAddTorus.samplingWidthLp`: nonlinear
  sampling widths in `Lp ℂ q volume` for `1 ≤ q ≤ ∞` on quasi-normed function spaces.
* `PaperLib.UnitAddTorus.wienerENorm`, `PaperLib.UnitAddTorus.cubeFinset`,
  `PaperLib.UnitAddTorus.eBestMTermWiener`, `PaperLib.UnitAddTorus.eBestTrigCubeApproxLinfty`:
  unweighted Wiener norm, hypercube frequency set `[-M, M]^d`, best `m`-term Wiener approximation
  width, and cubic `L_∞`-approximation error.

## Main results

* `PaperLib.UnitAddTorus.eSamplingWidthLp_le_of_isSparseLpUniversalDiscretization`: unconditional
  standard-Lean-axioms nonlinear $L_q$ sampling recovery from sparse $L_2$-universal discretization.
* `PaperLib.UnitAddTorus.msu_eSamplingWidthLp_le`, `PaperLib.UnitAddTorus.msu_samplingWidthLp_le`:
  proved `@[megatheorem_corollary]` forms of the Moeller–Stasyuk–Ullrich (2026, Thm. 3.7) bound via
  `MeasureTheory.haviv_regev_orthonormal_l2_discretization`.
* `PaperLib.UnitAddTorus.eSamplingWidthLp_dimZero_const`,
  `PaperLib.UnitAddTorus.not_msu_samplingWidth_without_oversampling`: unmarked base-case and
  sharpness witnesses under standard Lean axioms.

## Implementation notes

The dimension-dependent oversampling constant $C_0 \ge 1$ and the threshold guards $d \ge 1$,
$m \ge 3$, $M \ge 3$ are required in `msu_eSamplingWidthLp_le` and `msu_samplingWidthLp_le`: when
$m = 1$ or $M = 1$, $\log 1 = 0$ yields $0$ samples, falsifying the bound on any nontrivial space;
even at $m = M = 2$, $d = 1$, $\lceil 2 (\log 2)^3 \rceil = 1 < 2$ is falsified by a
$2$-dimensional trigonometric space.

## References

* J. Bourgain, *An improved estimate in the restricted isometry problem* (2014), Lecture Notes in
  Math. 2116, 65–70.
* I. Haviv and O. Regev, *The restricted isometry property of subsampled Fourier matrices* (2017),
  Lecture Notes in Math. 2169, 163–179, Theorem 4.5 and Remark 4.6.
* M. Moeller, S. Stasyuk, and T. Ullrich, *Best $m$-term trigonometric approximation in weighted
  Wiener spaces and applications* (2026), Theorem 3.7.
-/

public section

noncomputable section

open MeasureTheory Filter UnitAddTorus
open scoped ENNReal NNReal BigOperators

namespace PaperLib.UnitAddTorus

/-! ### 1. Nonlinear $L_q$ Sampling Widths and Trigonometric Approximation Widths -/

/-- Extended-valued `m`-th nonlinear sampling width `ϱ_m(X)_{L_q(𝕋^d)}` of a quasi-normed space
`X` linearly mapped via `toCont : X →ₗ[ℂ] C(UnitAddTorus (Fin d), ℂ)`, measured in
`Lp ℂ q volume` for `1 ≤ q ≤ ∞`. -/
def eSamplingWidthLp {d : ℕ} {X : Type*} [AddCommGroup X] [Module ℂ X] [Norm X]
    (toCont : X →ₗ[ℂ] C(UnitAddTorus (Fin d), ℂ)) (q : ℝ≥0∞) [Fact (1 ≤ q)] (m : ℕ) : ℝ≥0∞ :=
  ⨅ (pts : Fin m → UnitAddTorus (Fin d))
    (R : (Fin m → ℂ) → Lp ℂ q (volume : Measure (UnitAddTorus (Fin d)))),
    ⨆ f : {f : X // ‖f‖ ≤ 1},
      ‖ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin d))) ℂ (toCont f.1) -
        R (fun j ↦ toCont f.1 (pts j))‖ₑ

/-- Definitional unfolding of `UnitAddTorus.eSamplingWidthLp`. -/
theorem eSamplingWidthLp_def {d : ℕ} {X : Type*} [AddCommGroup X] [Module ℂ X] [Norm X]
    (toCont : X →ₗ[ℂ] C(UnitAddTorus (Fin d), ℂ)) (q : ℝ≥0∞) [Fact (1 ≤ q)] (m : ℕ) :
    eSamplingWidthLp toCont q m =
      ⨅ (pts : Fin m → UnitAddTorus (Fin d))
        (R : (Fin m → ℂ) → Lp ℂ q (volume : Measure (UnitAddTorus (Fin d)))),
        ⨆ f : {f : X // ‖f‖ ≤ 1},
          ‖ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin d))) ℂ (toCont f.1) -
            R (fun j ↦ toCont f.1 (pts j))‖ₑ := (rfl)

/-- Real-valued `m`-th nonlinear sampling width `ϱ_m(X)_{L_q(𝕋^d)}`. -/
def samplingWidthLp {d : ℕ} {X : Type*} [AddCommGroup X] [Module ℂ X] [Norm X]
    (toCont : X →ₗ[ℂ] C(UnitAddTorus (Fin d), ℂ)) (q : ℝ≥0∞) [Fact (1 ≤ q)] (m : ℕ) : ℝ :=
  (eSamplingWidthLp toCont q m).toReal

/-- Definitional unfolding of `UnitAddTorus.samplingWidthLp`. -/
theorem samplingWidthLp_def {d : ℕ} {X : Type*} [AddCommGroup X] [Module ℂ X] [Norm X]
    (toCont : X →ₗ[ℂ] C(UnitAddTorus (Fin d), ℂ)) (q : ℝ≥0∞) [Fact (1 ≤ q)] (m : ℕ) :
    samplingWidthLp toCont q m = (eSamplingWidthLp toCont q m).toReal := (rfl)

theorem samplingWidthLp_nonneg {d : ℕ} {X : Type*} [AddCommGroup X] [Module ℂ X] [Norm X]
    (toCont : X →ₗ[ℂ] C(UnitAddTorus (Fin d), ℂ)) (q : ℝ≥0∞) [Fact (1 ≤ q)] (m : ℕ) :
    0 ≤ samplingWidthLp toCont q m := ENNReal.toReal_nonneg

theorem eSamplingWidthLp_le_of_forall {d : ℕ} {X : Type*} [AddCommGroup X] [Module ℂ X] [Norm X]
    (toCont : X →ₗ[ℂ] C(UnitAddTorus (Fin d), ℂ)) {q : ℝ≥0∞} [Fact (1 ≤ q)] {m : ℕ}
    (pts : Fin m → UnitAddTorus (Fin d))
    (R : (Fin m → ℂ) → Lp ℂ q (volume : Measure (UnitAddTorus (Fin d)))) {c : ℝ≥0∞}
    (h : ∀ f : X, ‖f‖ ≤ 1 →
      ‖ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin d))) ℂ (toCont f) -
        R (fun j ↦ toCont f (pts j))‖ₑ ≤ c) :
    eSamplingWidthLp toCont q m ≤ c := by
  rw [eSamplingWidthLp_def]
  exact iInf₂_le_of_le pts R (iSup_le fun f ↦ h f.1 f.2)

/-- Unweighted Wiener extended norm `‖f‖_{\mathcal{A}} = ∑' k, ‖f̂(k)‖ ∈ [0, ∞]`. -/
def wienerENorm {d : ℕ} (f : UnitAddTorus (Fin d) → ℂ) : ℝ≥0∞ :=
  ∑' k : Fin d → ℤ, ‖mFourierCoeff f k‖ₑ

/-- Definitional unfolding of `UnitAddTorus.wienerENorm`. -/
theorem wienerENorm_def {d : ℕ} (f : UnitAddTorus (Fin d) → ℂ) :
    wienerENorm f = ∑' k : Fin d → ℤ, ‖mFourierCoeff f k‖ₑ := (rfl)

@[simp] theorem wienerENorm_zero (d : ℕ) :
    wienerENorm (0 : UnitAddTorus (Fin d) → ℂ) = 0 := by
  rw [wienerENorm_def]
  have h0 (k : Fin d → ℤ) : ‖mFourierCoeff (0 : UnitAddTorus (Fin d) → ℂ) k‖ₑ = 0 := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]; simp
  simp_rw [h0, tsum_zero]

/-- Symmetric frequency hypercube `[-M, M]^d ⊂ ℤ^d`. -/
def cubeFinset (d M : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(M : ℤ)) M

/-- Definitional unfolding of `UnitAddTorus.cubeFinset`. -/
theorem cubeFinset_def (d M : ℕ) :
    cubeFinset d M = Fintype.piFinset fun _ ↦ Finset.Icc (-(M : ℤ)) M := (rfl)

@[simp] theorem mem_cubeFinset {d M : ℕ} {k : Fin d → ℤ} :
    k ∈ cubeFinset d M ↔ ∀ i : Fin d, -(M : ℤ) ≤ k i ∧ k i ≤ M := by
  simp [cubeFinset_def]

/-- Extended-valued best `m`-term trigonometric approximation width `σ_m(X)_{\mathcal{A}}` in the
unweighted Wiener space `A(𝕋^d)`. -/
def eBestMTermWiener {d : ℕ} {X : Type*} [AddCommGroup X] [Module ℂ X] [Norm X]
    (toCont : X →ₗ[ℂ] C(UnitAddTorus (Fin d), ℂ)) (m : ℕ) : ℝ≥0∞ :=
  ⨆ f : {f : X // ‖f‖ ≤ 1},
    ⨅ c : {c : (Fin d → ℤ) →₀ ℂ // c.support.card ≤ m},
      wienerENorm (fun x ↦ toCont f.1 x - ∑ k ∈ c.1.support, c.1 k * mFourier k x)

/-- Definitional unfolding of `UnitAddTorus.eBestMTermWiener`. -/
theorem eBestMTermWiener_def {d : ℕ} {X : Type*} [AddCommGroup X] [Module ℂ X] [Norm X]
    (toCont : X →ₗ[ℂ] C(UnitAddTorus (Fin d), ℂ)) (m : ℕ) :
    eBestMTermWiener toCont m =
      ⨆ f : {f : X // ‖f‖ ≤ 1},
        ⨅ c : {c : (Fin d → ℤ) →₀ ℂ // c.support.card ≤ m},
          wienerENorm (fun x ↦ toCont f.1 x - ∑ k ∈ c.1.support, c.1 k * mFourier k x) := (rfl)

/-- Extended-valued error of best trigonometric approximation `E_{[-M, M]^d}(X)_{L_∞}` on the
symmetric frequency cube `[-M, M]^d`. -/
def eBestTrigCubeApproxLinfty {d : ℕ} {X : Type*} [AddCommGroup X] [Module ℂ X] [Norm X]
    (toCont : X →ₗ[ℂ] C(UnitAddTorus (Fin d), ℂ)) (M : ℕ) : ℝ≥0∞ :=
  ⨆ f : {f : X // ‖f‖ ≤ 1},
    ⨅ c : (Fin d → ℤ) → ℂ,
      ‖toCont f.1 - ∑ k ∈ cubeFinset d M, c k • mFourier k‖ₑ

/-- Definitional unfolding of `UnitAddTorus.eBestTrigCubeApproxLinfty`. -/
theorem eBestTrigCubeApproxLinfty_def {d : ℕ} {X : Type*} [AddCommGroup X] [Module ℂ X] [Norm X]
    (toCont : X →ₗ[ℂ] C(UnitAddTorus (Fin d), ℂ)) (M : ℕ) :
    eBestTrigCubeApproxLinfty toCont M =
      ⨆ f : {f : X // ‖f‖ ≤ 1},
        ⨅ c : (Fin d → ℤ) → ℂ,
          ‖toCont f.1 - ∑ k ∈ cubeFinset d M, c k • mFourier k‖ₑ := (rfl)

/-! ### 2. Sampling Recovery from Sparse $L_2$-Universal Discretization (Standard Lean Axioms) -/

private lemma mFourierCoeff_mFourier_ite {d : ℕ} (j k : Fin d → ℤ) :
    mFourierCoeff (mFourier j : UnitAddTorus (Fin d) → ℂ) k = if j = k then 1 else 0 := by
  have h1 : mFourierCoeff (mFourier j : UnitAddTorus (Fin d) → ℂ) k =
      inner ℂ (mFourierLp 2 k) (mFourierLp 2 j) := by
    rw [← mFourierCoeff_toLp (f := mFourier j) k, ← mFourierBasis_repr]
    rw [HilbertBasis.repr_apply_apply, coe_mFourierBasis]
  rw [h1, orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin d)) k j]
  by_cases h : j = k <;> simp [h, eq_comm]

private lemma mFourierCoeff_sub_trigFinsupp {d : ℕ} (f : C(UnitAddTorus (Fin d), ℂ))
    (c : (Fin d → ℤ) →₀ ℂ) (k : Fin d → ℤ) :
    mFourierCoeff (fun x ↦ f x - ∑ j ∈ c.support, c j * mFourier j x) k =
      mFourierCoeff f k - c k := by
  have hf_int : Integrable (fun x ↦ mFourier (-k) x • f x) volume :=
    ((mFourier (-k)).continuous.smul f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum_cont : Continuous (fun x ↦ ∑ j ∈ c.support, c j * mFourier j x) := by
    have heq : (fun x ↦ ∑ j ∈ c.support, c j * mFourier j x) =
        (∑ j ∈ c.support, c j • mFourier j : C(UnitAddTorus (Fin d), ℂ)) := by
      ext x; simp
    rw [heq]
    exact (∑ j ∈ c.support, c j • mFourier j).continuous
  have hsum_int : Integrable (fun x ↦ mFourier (-k) x • ∑ j ∈ c.support, c j * mFourier j x)
      volume :=
    ((mFourier (-k)).continuous.smul hsum_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hpt : (fun x ↦ mFourier (-k) x • (f x - ∑ j ∈ c.support, c j * mFourier j x)) =
      fun x ↦ mFourier (-k) x • f x - mFourier (-k) x • ∑ j ∈ c.support, c j * mFourier j x := by
    ext x; simp [smul_eq_mul, mul_sub]
  rw [hpt, integral_sub hf_int hsum_int]
  congr 1
  have hpt2 : (fun x ↦ mFourier (-k) x • ∑ j ∈ c.support, c j * mFourier j x) =
      fun x ↦ ∑ j ∈ c.support, c j • (mFourier (-k) x • mFourier j x) := by
    ext x; simp only [smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt2]
  have hint_sum : ∀ s : Finset (Fin d → ℤ),
      ∫ x, ∑ j ∈ s, c j • (mFourier (-k) x • mFourier j x) =
        ∑ j ∈ s, ∫ x, c j • (mFourier (-k) x • mFourier j x) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simp_rw [Finset.sum_cons]
      have ha_cont : Continuous (fun x ↦ c a • (mFourier (-k) x • mFourier a x)) :=
        ((mFourier (-k)).continuous.smul (mFourier a).continuous).const_smul (c a)
      have ha_int : Integrable (fun x ↦ c a • (mFourier (-k) x • mFourier a x)) volume :=
        ha_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hs_cont : Continuous (fun x ↦ ∑ j ∈ s, c j • (mFourier (-k) x • mFourier j x)) := by
        have heq : (fun x ↦ ∑ j ∈ s, c j • (mFourier (-k) x • mFourier j x)) =
            (∑ j ∈ s, c j • (mFourier (-k) * mFourier j) : C(UnitAddTorus (Fin d), ℂ)) := by
          ext x; simp
        rw [heq]
        exact (∑ j ∈ s, c j • (mFourier (-k) * mFourier j)).continuous
      have hs_int : Integrable (fun x ↦ ∑ j ∈ s, c j • (mFourier (-k) x • mFourier j x)) volume :=
        hs_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [integral_add ha_int hs_int, ih]
  rw [hint_sum]
  have hterm : ∀ j ∈ c.support,
      ∫ x, c j • (mFourier (-k) x • mFourier j x) = if j = k then c j else 0 := fun j _ ↦ by
    rw [integral_smul, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      mFourierCoeff_mFourier_ite]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hk : k ∈ c.support
  · simp [hk]
  · simp [hk, Finsupp.notMem_support_iff.mp hk]

private lemma invExponent_eq_if (q : ℝ≥0∞) :
    PaperLib.NormedSpace.invExponent q = if q = ⊤ then 0 else 1 / q.toReal :=
  PaperLib.NormedSpace.invExponent_def q

private lemma invExponent_le_half {q : ℝ≥0∞} (hq : 2 ≤ q) :
    PaperLib.NormedSpace.invExponent q ≤ 1 / 2 := by
  rw [PaperLib.NormedSpace.invExponent_def]
  split_ifs with hqtop
  · norm_num
  · have hq2 : (2 : ℝ) ≤ q.toReal := by
      simpa using ENNReal.toReal_mono hqtop hq
    rw [one_div, one_div]
    exact inv_anti₀ (by norm_num) hq2

private lemma enorm_toLp_le_of_pointwise {d : ℕ} (g : C(UnitAddTorus (Fin d), ℂ))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {C : ℝ} (hg : ∀ x, ‖g x‖ ≤ C) :
    ‖ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin d))) ℂ g‖ₑ ≤ ENNReal.ofReal C := by
  rw [Lp.eNorm_def, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp volume g)]
  refine (eLpNorm_le_of_ae_bound g.continuous.aestronglyMeasurable (ae_of_all volume hg)).trans ?_
  rw [measure_univ, ENNReal.one_rpow, one_mul]

/-- **Unconditional nonlinear $L_q$ sampling recovery from sparse $L_2$-universal discretization**
(under standard Lean axioms): whenever `pts : Fin n → UnitAddTorus (Fin d)` is a `4m`-sparse
$L_2$-universal discretization tuple for the Fourier system on `[-2M, 2M]^d` (`1 ≤ m`, `1 ≤ M`),
the $n$-th nonlinear $L_q$-sampling width (`2 ≤ q ≤ ∞`) of any space linearly mapped into
`C(UnitAddTorus (Fin d), ℂ)` satisfies
`ϱ_n(X)_{L_q} ≤ 16 (1 + 3^d) m^{1/2 - 1/q} (m^{-1/2} σ_m(X)_A + E_{[-M, M]^d}(X)_{L_∞})`. -/
theorem eSamplingWidthLp_le_of_isSparseLpUniversalDiscretization
    {d : ℕ} {X : Type*} [AddCommGroup X] [Module ℂ X] [Norm X]
    (toCont : X →ₗ[ℂ] C(UnitAddTorus (Fin d), ℂ))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 ≤ q)
    {m M n : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M)
    {pts : Fin n → UnitAddTorus (Fin d)}
    (hdisc : MeasureTheory.IsSparseLpUniversalDiscretization
      (volume : Measure (UnitAddTorus (Fin d))) 2
      (fun (k : cubeFinset d (2 * M)) (x : UnitAddTorus (Fin d)) ↦ mFourier k.1 x)
      (4 * m) pts) :
    let p : ℝ := PaperLib.NormedSpace.invExponent q
    eSamplingWidthLp toCont q n ≤
      ENNReal.ofReal (16 * (1 + (3 : ℝ) ^ d) * (m : ℝ) ^ (1 / 2 - p)) *
        (ENNReal.ofReal ((m : ℝ) ^ (-1 / 2 : ℝ)) * eBestMTermWiener toCont m +
          eBestTrigCubeApproxLinfty toCont M) := by
  classical
  intro p
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hC_pos : 0 < 16 * (1 + (3 : ℝ) ^ d) * (m : ℝ) ^ (1 / 2 - p) := by positivity
  have hm_rpow_pos : 0 < (m : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos hm_pos _
  by_cases hσ_top : eBestMTermWiener toCont m = ⊤
  · rw [hσ_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hm_rpow_pos).ne', top_add,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
    exact le_top
  by_cases hE_top : eBestTrigCubeApproxLinfty toCont M = ⊤
  · rw [hE_top, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
    exact le_top
  set σ : ℝ := (eBestMTermWiener toCont m).toReal
  set E : ℝ := (eBestTrigCubeApproxLinfty toCont M).toReal
  have hσ_nn : 0 ≤ σ := ENNReal.toReal_nonneg
  have hE_nn : 0 ≤ E := ENNReal.toReal_nonneg
  have hσ_eq : ENNReal.ofReal σ = eBestMTermWiener toCont m := ENNReal.ofReal_toReal hσ_top
  have hE_eq : ENNReal.ofReal E = eBestTrigCubeApproxLinfty toCont M := ENNReal.ofReal_toReal hE_top
  let R : (Fin n → ℂ) → Lp ℂ q (volume : Measure (UnitAddTorus (Fin d))) := fun y ↦
    if h : ∃ g : {g : X // ‖g‖ ≤ 1}, (fun j ↦ toCont g.1 (pts j)) = y then
      ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin d))) ℂ
        (toCont (Classical.choose h).1)
    else 0
  refine eSamplingWidthLp_le_of_forall toCont pts R fun f hf ↦ ?_
  have hex : ∃ g : {g : X // ‖g‖ ≤ 1},
      (fun j ↦ toCont g.1 (pts j)) = (fun j ↦ toCont f (pts j)) := ⟨⟨f, hf⟩, rfl⟩
  set g : {g : X // ‖g‖ ≤ 1} := Classical.choose hex
  have hg_eq : (fun j ↦ toCont g.1 (pts j)) = (fun j ↦ toCont f (pts j)) :=
    Classical.choose_spec hex
  have hR_eq : R (fun j ↦ toCont f (pts j)) =
      ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin d))) ℂ (toCont g.1) := by
    simp only [R, hex, ↓reduceDIte, g]
  set φ : C(UnitAddTorus (Fin d), ℂ) := toCont f - toCont g.1
  have hsub_eq : ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin d))) ℂ (toCont f) -
      R (fun j ↦ toCont f (pts j)) =
      ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin d))) ℂ φ := by
    rw [hR_eq, ← map_sub]
  rw [hsub_eq]
  have hφ_zero : ∀ j : Fin n, φ (pts j) = 0 := fun j ↦ by
    have hpt := congrFun hg_eq j
    simp [φ, hpt]
  have hrhs_eq :
      ENNReal.ofReal (16 * (1 + (3 : ℝ) ^ d) * (m : ℝ) ^ (1 / 2 - p)) *
        (ENNReal.ofReal ((m : ℝ) ^ (-1 / 2 : ℝ)) * eBestMTermWiener toCont m +
          eBestTrigCubeApproxLinfty toCont M) =
      ENNReal.ofReal (16 * (1 + (3 : ℝ) ^ d) * (m : ℝ) ^ (1 / 2 - p) *
        ((m : ℝ) ^ (-1 / 2 : ℝ) * σ + E)) := by
    rw [← hσ_eq, ← hE_eq, ← ENNReal.ofReal_mul hm_rpow_pos.le,
      ← ENNReal.ofReal_add (mul_nonneg hm_rpow_pos.le hσ_nn) hE_nn,
      ← ENNReal.ofReal_mul hC_pos.le]
  rw [hrhs_eq]
  have hbound_eps : ∀ ε : ℝ, 0 < ε →
      ‖ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin d))) ℂ φ‖ₑ ≤
        ENNReal.ofReal (16 * (1 + (3 : ℝ) ^ d) * (m : ℝ) ^ (1 / 2 - p) *
          ((m : ℝ) ^ (-1 / 2 : ℝ) * (σ + ε) + (E + ε))) := by
    intro ε hε
    have hex_wiener : ∀ x : {x : X // ‖x‖ ≤ 1},
        ∃ c : {c : (Fin d → ℤ) →₀ ℂ // c.support.card ≤ m},
          wienerENorm (fun t ↦ toCont x.1 t - ∑ k ∈ c.1.support, c.1 k * mFourier k t) <
            ENNReal.ofReal (σ + ε) := fun x ↦ by
      have hlt : (⨅ c : {c : (Fin d → ℤ) →₀ ℂ // c.support.card ≤ m},
          wienerENorm (fun t ↦ toCont x.1 t - ∑ k ∈ c.1.support, c.1 k * mFourier k t)) <
          ENNReal.ofReal (σ + ε) := by
        calc (⨅ c : {c : (Fin d → ℤ) →₀ ℂ // c.support.card ≤ m},
              wienerENorm (fun t ↦ toCont x.1 t - ∑ k ∈ c.1.support, c.1 k * mFourier k t))
            ≤ eBestMTermWiener toCont m := le_iSup (fun y : {y : X // ‖y‖ ≤ 1} ↦
              ⨅ c : {c : (Fin d → ℤ) →₀ ℂ // c.support.card ≤ m},
                wienerENorm (fun t ↦ toCont y.1 t - ∑ k ∈ c.1.support, c.1 k * mFourier k t)) x
          _ = ENNReal.ofReal σ := hσ_eq.symm
          _ < ENNReal.ofReal (σ + ε) :=
              (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      exact iInf_lt_iff.mp hlt
    obtain ⟨c₁, hc₁⟩ := hex_wiener ⟨f, hf⟩
    obtain ⟨c₂, hc₂⟩ := hex_wiener g
    have hex_cube : ∀ x : {x : X // ‖x‖ ≤ 1},
        ∃ a : (Fin d → ℤ) → ℂ,
          ‖toCont x.1 - ∑ k ∈ cubeFinset d M, a k • mFourier k‖ₑ <
            ENNReal.ofReal (E + ε) := fun x ↦ by
      have hlt : (⨅ a : (Fin d → ℤ) → ℂ,
          ‖toCont x.1 - ∑ k ∈ cubeFinset d M, a k • mFourier k‖ₑ) <
          ENNReal.ofReal (E + ε) := by
        calc (⨅ a : (Fin d → ℤ) → ℂ,
              ‖toCont x.1 - ∑ k ∈ cubeFinset d M, a k • mFourier k‖ₑ)
            ≤ eBestTrigCubeApproxLinfty toCont M := le_iSup (fun y : {y : X // ‖y‖ ≤ 1} ↦
              ⨅ a : (Fin d → ℤ) → ℂ,
                ‖toCont y.1 - ∑ k ∈ cubeFinset d M, a k • mFourier k‖ₑ) x
          _ = ENNReal.ofReal E := hE_eq.symm
          _ < ENNReal.ofReal (E + ε) :=
              (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      exact iInf_lt_iff.mp hlt
    obtain ⟨a₁, ha₁⟩ := hex_cube ⟨f, hf⟩
    obtain ⟨a₂, ha₂⟩ := hex_cube g
    set S : Finset (Fin d → ℤ) := cubeFinset d (2 * M)
    set c_u : S → ℂ := fun k ↦ (deLaValleePoussinWeight M k.1 : ℂ) * mFourierCoeff φ k.1
    set u : C(UnitAddTorus (Fin d), ℂ) := ∑ k : S, c_u k • mFourier k.1
    have hu_eq : ∀ x : UnitAddTorus (Fin d), u x = deLaValleePoussinConv M φ x := fun x ↦ by
      have hφ_int : Integrable (φ : UnitAddTorus (Fin d) → ℂ) volume :=
        φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [deLaValleePoussinConv_eq_sum hφ_int M x]
      have hS_eq : Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(2 * M : ℤ)) (2 * M)) = S := by
        simp [S, cubeFinset_def]
      rw [hS_eq, ContinuousMap.coe_sum, Finset.sum_apply, ← Finset.sum_attach S]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [c_u]
    set a : (Fin d → ℤ) → ℂ := fun k ↦ a₁ k - a₂ k
    have ha_norm : ‖φ - ∑ k ∈ cubeFinset d M, a k • mFourier k‖ ≤ 2 * (E + ε) := by
      have hsplit : φ - ∑ k ∈ cubeFinset d M, a k • mFourier k =
          (toCont f - ∑ k ∈ cubeFinset d M, a₁ k • mFourier k) -
            (toCont g.1 - ∑ k ∈ cubeFinset d M, a₂ k • mFourier k) := by
        ext x
        simp only [φ, a, ContinuousMap.sub_apply, ContinuousMap.coe_sum, Finset.sum_apply,
          ContinuousMap.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
        ring
      have h1 : ‖toCont f - ∑ k ∈ cubeFinset d M, a₁ k • mFourier k‖ ≤ E + ε := by
        have := ha₁.le
        rw [← ofReal_norm] at this
        exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp this
      have h2 : ‖toCont g.1 - ∑ k ∈ cubeFinset d M, a₂ k • mFourier k‖ ≤ E + ε := by
        have := ha₂.le
        rw [← ofReal_norm] at this
        exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp this
      rw [hsplit]
      exact (norm_sub_le _ _).trans (by linarith)
    set η : ℝ := 2 * (1 + (3 : ℝ) ^ d) * (E + ε)
    have hη_nn : 0 ≤ η := by positivity
    have hφ_sub_u : ∀ x : UnitAddTorus (Fin d), ‖φ x - u x‖ ≤ η := fun x ↦ by
      rw [hu_eq x]
      have hdlvp := norm_sub_deLaValleePoussinConv_le hM φ a x
      have hcard : Fintype.card (Fin d) = d := Fintype.card_fin d
      have hcube_eq : Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) M) =
          cubeFinset d M := (cubeFinset_def d M).symm
      rw [hcard, hcube_eq] at hdlvp
      calc ‖φ x - deLaValleePoussinConv M φ x‖
          ≤ (1 + (3 : ℝ) ^ d) * ‖φ - ∑ k ∈ cubeFinset d M, a k • mFourier k‖ := hdlvp
        _ ≤ (1 + (3 : ℝ) ^ d) * (2 * (E + ε)) :=
            mul_le_mul_of_nonneg_left ha_norm (by positivity)
        _ = η := by ring
    have hsamp : (1 / (n : ℝ)) * ∑ j : Fin n,
        ‖∑ k : S, c_u k * mFourier k.1 (pts j)‖ ^ 2 ≤ η ^ 2 := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdisc.1)
      have hpt : ∀ j : Fin n, ‖∑ k : S, c_u k * mFourier k.1 (pts j)‖ ^ 2 ≤ η ^ 2 := fun j ↦ by
        have hu_pt : ∑ k : S, c_u k * mFourier k.1 (pts j) = u (pts j) := by
          simp [u]
        rw [hu_pt]
        have hle : ‖u (pts j)‖ ≤ η := by
          have := hφ_sub_u (pts j)
          rw [hφ_zero j, zero_sub, norm_neg] at this
          exact this
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      calc (1 / (n : ℝ)) * ∑ j : Fin n, ‖∑ k : S, c_u k * mFourier k.1 (pts j)‖ ^ 2
          ≤ (1 / (n : ℝ)) * ∑ _j : Fin n, η ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hpt j) (by positivity)
        _ = (1 / (n : ℝ)) * ((n : ℝ) * η ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = η ^ 2 := by field_simp [hn_pos.ne']
    set c_diff : (Fin d → ℤ) →₀ ℂ := c₁.1 - c₂.1
    set T₀ : Finset S := Finset.univ.filter (fun k : S ↦ k.1 ∈ c_diff.support)
    have hT₀_card : T₀.card ≤ 2 * m := by
      have hsub : T₀.image Subtype.val ⊆ c_diff.support := fun k hk ↦ by
        rcases Finset.mem_image.mp hk with ⟨k', hk', rfl⟩
        exact (Finset.mem_filter.mp hk').2
      have hcard_eq : (T₀.image Subtype.val).card = T₀.card :=
        Finset.card_image_of_injective T₀ Subtype.val_injective
      have hdiff_card : c_diff.support.card ≤ c₁.1.support.card + c₂.1.support.card :=
        (Finset.card_le_card Finsupp.support_sub).trans (Finset.card_union_le _ _)
      calc T₀.card = (T₀.image Subtype.val).card := hcard_eq.symm
        _ ≤ c_diff.support.card := Finset.card_le_card hsub
        _ ≤ c₁.1.support.card + c₂.1.support.card := hdiff_card
        _ ≤ m + m := Nat.add_le_add c₁.2 c₂.2
        _ = 2 * m := by ring
    have htail_sum : ∑ k ∈ T₀ᶜ, ‖c_u k‖ ≤ 2 * (σ + ε) := by
      have hφ_coeff : ∀ k : Fin d → ℤ,
          mFourierCoeff φ k = mFourierCoeff (toCont f) k - mFourierCoeff (toCont g.1) k :=
        fun k ↦ by
          have hf_i : Integrable (fun x ↦ mFourier (-k) x • toCont f x) volume :=
            ((mFourier (-k)).continuous.smul (toCont f).continuous).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hg_i : Integrable (fun x ↦ mFourier (-k) x • toCont g.1 x) volume :=
            Continuous.integrable_of_hasCompactSupport
              ((mFourier (-k)).continuous.smul (toCont g.1).continuous)
              (HasCompactSupport.of_compactSpace _)
          rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
            TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
            TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
          have hpt : (fun x ↦ mFourier (-k) x • φ x) =
              fun x ↦ mFourier (-k) x • toCont f x - mFourier (-k) x • toCont g.1 x := by
            ext x; simp [φ, smul_eq_mul, mul_sub]
          rw [hpt, integral_sub hf_i hg_i]
      have hterm_le : ∀ k ∈ T₀ᶜ,
          ‖c_u k‖ₑ ≤ ‖mFourierCoeff (toCont f) k.1 - c₁.1 k.1‖ₑ +
            ‖mFourierCoeff (toCont g.1) k.1 - c₂.1 k.1‖ₑ := fun k hk ↦ by
        have hnotmem : k.1 ∉ c_diff.support := by
          intro hmem
          exact (Finset.mem_compl.mp hk) (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hmem⟩)
        have hcd0 : c₁.1 k.1 = c₂.1 k.1 := sub_eq_zero.mp (Finsupp.notMem_support_iff.mp hnotmem)
        have hw_nn : 0 ≤ deLaValleePoussinWeight M k.1 := deLaValleePoussinWeight_nonneg hM k.1
        have hw_le1 : deLaValleePoussinWeight M k.1 ≤ 1 := deLaValleePoussinWeight_le_one hM k.1
        have hcu_le : ‖c_u k‖ ≤ ‖mFourierCoeff φ k.1‖ := by
          dsimp only [c_u]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_nn]
          exact mul_le_of_le_one_left (norm_nonneg _) hw_le1
        have hdiff_id : mFourierCoeff φ k.1 =
            (mFourierCoeff (toCont f) k.1 - c₁.1 k.1) -
              (mFourierCoeff (toCont g.1) k.1 - c₂.1 k.1) := by
          rw [hφ_coeff k.1, hcd0]; ring
        have htri : ‖c_u k‖ ≤ ‖mFourierCoeff (toCont f) k.1 - c₁.1 k.1‖ +
            ‖mFourierCoeff (toCont g.1) k.1 - c₂.1 k.1‖ := by
          calc ‖c_u k‖ ≤ ‖mFourierCoeff φ k.1‖ := hcu_le
            _ ≤ ‖mFourierCoeff (toCont f) k.1 - c₁.1 k.1‖ +
                ‖mFourierCoeff (toCont g.1) k.1 - c₂.1 k.1‖ := by
              rw [hdiff_id]; exact norm_sub_le _ _
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal htri
      have hesum : ∑ k ∈ T₀ᶜ, ‖c_u k‖ₑ ≤ ENNReal.ofReal (2 * (σ + ε)) := by
        have hinj : ∀ (F : Finset S) (h : (Fin d → ℤ) → ℝ≥0∞),
            ∑ k ∈ F, h k.1 ≤ ∑' j : Fin d → ℤ, h j := fun F h ↦ by
          rw [← Finset.sum_image (f := h) (g := Subtype.val)
            (fun a _ b _ hab ↦ Subtype.ext hab)]
          exact sum_le_tsum _
        have h1 : ∑' j : Fin d → ℤ, ‖mFourierCoeff (toCont f) j - c₁.1 j‖ₑ ≤
            ENNReal.ofReal (σ + ε) := by
          have hc₁' := hc₁.le
          rw [wienerENorm_def] at hc₁'
          simpa only [mFourierCoeff_sub_trigFinsupp] using hc₁'
        have h2 : ∑' j : Fin d → ℤ, ‖mFourierCoeff (toCont g.1) j - c₂.1 j‖ₑ ≤
            ENNReal.ofReal (σ + ε) := by
          have hc₂' := hc₂.le
          rw [wienerENorm_def] at hc₂'
          simpa only [mFourierCoeff_sub_trigFinsupp] using hc₂'
        calc ∑ k ∈ T₀ᶜ, ‖c_u k‖ₑ
            ≤ ∑ k ∈ T₀ᶜ, (‖mFourierCoeff (toCont f) k.1 - c₁.1 k.1‖ₑ +
                ‖mFourierCoeff (toCont g.1) k.1 - c₂.1 k.1‖ₑ) := Finset.sum_le_sum hterm_le
          _ = (∑ k ∈ T₀ᶜ, ‖mFourierCoeff (toCont f) k.1 - c₁.1 k.1‖ₑ) +
              (∑ k ∈ T₀ᶜ, ‖mFourierCoeff (toCont g.1) k.1 - c₂.1 k.1‖ₑ) :=
              Finset.sum_add_distrib
          _ ≤ ENNReal.ofReal (σ + ε) + ENNReal.ofReal (σ + ε) :=
              add_le_add ((hinj T₀ᶜ _).trans h1) ((hinj T₀ᶜ _).trans h2)
          _ = ENNReal.ofReal (2 * (σ + ε)) := by
              rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
      have hlhs_eq : ∑ k ∈ T₀ᶜ, ‖c_u k‖ₑ = ENNReal.ofReal (∑ k ∈ T₀ᶜ, ‖c_u k‖) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
        exact Finset.sum_congr rfl fun _ _ ↦ (ofReal_norm _).symm
      rw [hlhs_eq] at hesum
      exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hesum
    have hrec := trigPoly_l2_and_l1_le_of_isSparseLpUniversalDiscretization S hm hdisc c_u
      hη_nn (by linarith : 0 ≤ 2 * (σ + ε)) hsamp ⟨T₀, hT₀_card, htail_sum⟩
    set A : ℝ := 4 * (η + 2 * (σ + ε) / Real.sqrt m)
    have hA_nn : 0 ≤ A := by positivity
    have hu_l2 : eLpNorm (u : UnitAddTorus (Fin d) → ℂ) 2 volume ≤ ENNReal.ofReal A := by
      have horth := mFourier_isOrthonormalSystem S Finset.univ c_u
      have hu_fun : (u : UnitAddTorus (Fin d) → ℂ) =
          ∑ k ∈ (Finset.univ : Finset S),
            c_u k • (fun x : UnitAddTorus (Fin d) ↦ mFourier k.1 x) := by
        ext x; simp [u]
      have hlp2 : MeasureTheory.lpNorm (u : UnitAddTorus (Fin d) → ℂ) 2 volume =
          Real.sqrt (∑ k : S, ‖c_u k‖ ^ 2) := by
        rw [← Real.sqrt_sq lpNorm_nonneg, hu_fun, horth]
      have hmem : MemLp (u : UnitAddTorus (Fin d) → ℂ) 2 volume :=
        u.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← MeasureTheory.ofReal_lpNorm hmem, hlp2]
      refine ENNReal.ofReal_le_ofReal (hrec.1.trans ?_)
      dsimp only [A]; linarith [show 0 ≤ η + 2 * (σ + ε) / Real.sqrt m by positivity]
    have hu_linf : ∀ x : UnitAddTorus (Fin d), ‖u x‖ ≤ Real.sqrt m * A := fun x ↦ by
      have h1 : ‖u x‖ ≤ ∑ k : S, ‖c_u k‖ := by
        have hux : u x = ∑ k : S, c_u k * mFourier k.1 x := by simp [u]
        rw [hux]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [norm_mul]
        have hmf1 : ‖mFourier k.1 x‖ ≤ 1 := by
          calc ‖mFourier k.1 x‖ ≤ ‖mFourier k.1‖ := ContinuousMap.norm_coe_le_norm _ _
            _ = 1 := mFourier_norm
        exact mul_le_of_le_one_right (norm_nonneg _) hmf1
      exact h1.trans (hrec.2.trans_eq (by dsimp only [A]; ring))
    have hu_lq := enorm_toLp_le_of_l2_linfty u hq hA_nn hm_ge1 hu_l2 hu_linf
    dsimp only at hu_lq
    rw [← invExponent_eq_if q] at hu_lq
    have hφ_sub_u_lq :
        ‖ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin d))) ℂ (φ - u)‖ₑ ≤
          ENNReal.ofReal η :=
      enorm_toLp_le_of_pointwise (φ - u) fun x ↦ by simpa using hφ_sub_u x
    have htri : ‖ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin d))) ℂ φ‖ₑ ≤
        ENNReal.ofReal η + ENNReal.ofReal ((m : ℝ) ^ (1 / 2 - p) * A) := by
      have hdecomp : ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin d))) ℂ φ =
          ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin d))) ℂ (φ - u) +
            ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin d))) ℂ u := by
        rw [← map_add, sub_add_cancel]
      rw [hdecomp]
      exact (eNorm_add_le _ _).trans (add_le_add hφ_sub_u_lq hu_lq)
    refine htri.trans ?_
    rw [← ENNReal.ofReal_add hη_nn (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp_nn : 0 ≤ 1 / 2 - p := by linarith [invExponent_le_half hq]
    have hm_rpow_ge1 : 1 ≤ (m : ℝ) ^ (1 / 2 - p) := Real.one_le_rpow hm_ge1 hexp_nn
    have hsqrt_inv : (Real.sqrt m)⁻¹ = (m : ℝ) ^ (-1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hm_pos.le]; norm_num
    have hη_le : η ≤ (m : ℝ) ^ (1 / 2 - p) * η := le_mul_of_one_le_left hη_nn hm_rpow_ge1
    have h1_le_3d : (1 : ℝ) ≤ 1 + (3 : ℝ) ^ d := le_add_of_nonneg_right (by positivity)
    have hsum_le : η + A ≤
        16 * (1 + (3 : ℝ) ^ d) * ((m : ℝ) ^ (-1 / 2 : ℝ) * (σ + ε) + (E + ε)) := by
      have hdiv : 2 * (σ + ε) / Real.sqrt m = 2 * ((m : ℝ) ^ (-1 / 2 : ℝ) * (σ + ε)) := by
        rw [div_eq_mul_inv, hsqrt_inv]; ring
      dsimp only [A]
      rw [hdiv]
      dsimp only [η]
      have hσ_term : 0 ≤ (m : ℝ) ^ (-1 / 2 : ℝ) * (σ + ε) := by positivity
      have : 0 ≤ (1 + (3 : ℝ) ^ d) * (E + ε) := by positivity
      nlinarith
    calc η + (m : ℝ) ^ (1 / 2 - p) * A
        ≤ (m : ℝ) ^ (1 / 2 - p) * η + (m : ℝ) ^ (1 / 2 - p) * A := by linarith
      _ = (m : ℝ) ^ (1 / 2 - p) * (η + A) := by ring
      _ ≤ (m : ℝ) ^ (1 / 2 - p) *
            (16 * (1 + (3 : ℝ) ^ d) * ((m : ℝ) ^ (-1 / 2 : ℝ) * (σ + ε) + (E + ε))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 16 * (1 + (3 : ℝ) ^ d) * (m : ℝ) ^ (1 / 2 - p) *
            ((m : ℝ) ^ (-1 / 2 : ℝ) * (σ + ε) + (E + ε)) := by ring
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  set K_fac : ℝ := 16 * (1 + (3 : ℝ) ^ d) * (m : ℝ) ^ (1 / 2 - p) * ((m : ℝ) ^ (-1 / 2 : ℝ) + 1)
  have hK_pos : 0 < K_fac := by positivity
  set ε : ℝ := (δ : ℝ) / K_fac
  have hε_pos : 0 < ε := div_pos (NNReal.coe_pos.mpr hδ) hK_pos
  refine (hbound_eps ε hε_pos).trans ?_
  have hsplit :
      16 * (1 + (3 : ℝ) ^ d) * (m : ℝ) ^ (1 / 2 - p) *
        ((m : ℝ) ^ (-1 / 2 : ℝ) * (σ + ε) + (E + ε)) =
      16 * (1 + (3 : ℝ) ^ d) * (m : ℝ) ^ (1 / 2 - p) *
        ((m : ℝ) ^ (-1 / 2 : ℝ) * σ + E) + (δ : ℝ) := by
    have hεK : K_fac * ε = (δ : ℝ) := mul_div_cancel₀ (δ : ℝ) hK_pos.ne'
    dsimp only [K_fac] at hεK
    linarith
  rw [hsplit, ENNReal.ofReal_add (by positivity) (NNReal.coe_nonneg δ), ENNReal.ofReal_coe_nnreal]

/-! ### 3. Moeller–Stasyuk–Ullrich (2026, Theorem 3.7) Corollaries via Haviv–Regev Discretization -/

private lemma card_cubeFinset (d M : ℕ) : (cubeFinset d M).card = (2 * M + 1) ^ d := by
  rw [cubeFinset_def, Fintype.card_piFinset_const, Int.card_Icc]
  congr 1; omega

/-- **Moeller–Stasyuk–Ullrich sparse Fourier sampling bound** (M. Moeller, S. Stasyuk, and
T. Ullrich, *Adv. Oper. Theory* **11** (2026), Theorem 3.7), proved as a
`@[megatheorem_corollary]` of the Bourgain / Haviv–Regev $L_2$-universal discretization pillar
(`MeasureTheory.orthonormal_l2_discretization`) via
`eSamplingWidthLp_le_of_isSparseLpUniversalDiscretization`:
for every dimension `d ≥ 1` and quasi-norm modulus `K : ℝ`, there exist constants `C₀ : ℕ`
(`1 ≤ C₀`) and `C : ℝ` (`0 < C`), depending only on `(d, K)`, such that for every `K`-quasi-normed
complex vector space `X` linearly mapped into `C(𝕋^d, ℂ)` with bounded unit ball, every
`2 ≤ q ≤ ∞`, and all `m, M ≥ 3`, with `n = C₀ * ⌈ m * d * (log m)^2 * (log M) ⌉`,
`ϱ_n(X)_{L_q} ≤ C * m^(1/2 - 1/q) * (m^(-1/2) * σ_m(X)_A + E_{[-M, M]^d}(X)_{L_∞})`. -/
@[megatheorem_corollary]
theorem msu_eSamplingWidthLp_le.{u} :
    ∀ {d : ℕ} {K : ℝ}, 1 ≤ d →
      ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∃ C : ℝ, 0 < C ∧
        ∀ {X : Type u} [AddCommGroup X] [Module ℂ X] [Norm X],
          NormedSpace.IsQuasiNorm ℂ X K →
          ∀ (toCont : X →ₗ[ℂ] C(UnitAddTorus (Fin d), ℂ)),
          (∃ B : ℝ, ∀ f : X, ‖f‖ ≤ 1 → ‖toCont f‖ ≤ B) →
          ∀ {q : ℝ≥0∞} [Fact (1 ≤ q)], 2 ≤ q →
            ∀ {m M : ℕ}, 3 ≤ m → 3 ≤ M →
              let n : ℕ := C₀ * Nat.ceil ((m : ℝ) * d * (Real.log m) ^ 2 * Real.log M)
              let p : ℝ := PaperLib.NormedSpace.invExponent q
              eSamplingWidthLp toCont q n ≤
                ENNReal.ofReal (C * (m : ℝ) ^ (1 / 2 - p)) *
                  (ENNReal.ofReal ((m : ℝ) ^ (-1 / 2 : ℝ)) * eBestMTermWiener toCont m +
                    eBestTrigCubeApproxLinfty toCont M) := by
  intro d K hd
  obtain ⟨C_hr, hC_hr, hO_usd⟩ := MeasureTheory.orthonormal_l2_discretization.{0, 0}
  refine ⟨max 1 (Nat.ceil (108 * C_hr)), le_max_left _ _, 16 * (1 + (3 : ℝ) ^ d), by positivity, ?_⟩
  intro X _ _ _ _ toCont _ q _ hq m M hm hM
  dsimp only
  set C₀ : ℕ := max 1 (Nat.ceil (108 * C_hr))
  set n : ℕ := C₀ * Nat.ceil ((m : ℝ) * d * (Real.log m) ^ 2 * Real.log M)
  set S : Finset (Fin d → ℤ) := cubeFinset d (2 * M)
  set D : S → UnitAddTorus (Fin d) → ℂ := fun k x ↦ mFourier k.1 x
  have hcardS : Fintype.card S = (4 * M + 1) ^ d := by
    rw [Fintype.card_coe, card_cubeFinset]; congr 1; omega
  have hcardS_ge2 : 2 ≤ Fintype.card S := by
    rw [hcardS]
    calc 2 ≤ 4 * M + 1 := by omega
      _ = (4 * M + 1) ^ 1 := (pow_one _).symm
      _ ≤ (4 * M + 1) ^ d := Nat.pow_le_pow_right (by omega) hd
  set u₀ : ℕ := min (4 * m) (Fintype.card S)
  have hu₀_ge1 : 1 ≤ u₀ := le_min (by omega) (by omega)
  have hu₀_le : u₀ ≤ Fintype.card S := min_le_right _ _
  have hu₀_le_4m : (u₀ : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast min_le_left (4 * m) _
  have hm3 : (3 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  have hM3 : (3 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM
  have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hlogm_pos : 0 < Real.log m := Real.log_pos (by linarith)
  have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
  have hlog2u₀ : Real.log (2 * (u₀ : ℝ)) ≤ 3 * Real.log m := by
    have h1 : 2 * (u₀ : ℝ) ≤ (m : ℝ) ^ 3 := by
      have : (m : ℝ) ^ 3 = (m : ℝ) * m * m := by ring
      have hm2 : (9 : ℝ) ≤ (m : ℝ) * m := by nlinarith
      nlinarith
    calc Real.log (2 * (u₀ : ℝ)) ≤ Real.log ((m : ℝ) ^ 3) :=
          Real.log_le_log (by positivity) h1
      _ = 3 * Real.log m := by rw [Real.log_pow]; norm_num
  have hlog2u₀_sq : (Real.log (2 * (u₀ : ℝ))) ^ 2 ≤ 9 * (Real.log m) ^ 2 := by
    have hnn : 0 ≤ Real.log (2 * (u₀ : ℝ)) :=
      Real.log_nonneg (by have : (1 : ℝ) ≤ u₀ := Nat.one_le_cast.mpr hu₀_ge1; linarith)
    exact (pow_le_pow_left₀ hnn hlog2u₀ 2).trans_eq (by ring)
  have hlogS : Real.log (max 2 (Fintype.card S : ℝ)) ≤ 3 * (d : ℝ) * Real.log M := by
    have hmax : max (2 : ℝ) (Fintype.card S : ℝ) = ((4 * M + 1 : ℝ) ^ d) := by
      rw [max_eq_right (by exact_mod_cast hcardS_ge2), hcardS]
      push_cast; rfl
    rw [hmax, Real.log_pow]
    have h1 : 4 * (M : ℝ) + 1 ≤ (M : ℝ) ^ 3 := by
      have : (M : ℝ) ^ 3 = (M : ℝ) * M * M := by ring
      have hM2 : (9 : ℝ) ≤ (M : ℝ) * M := by nlinarith
      nlinarith
    have hlog4M : Real.log (4 * (M : ℝ) + 1) ≤ 3 * Real.log M := by
      calc Real.log (4 * (M : ℝ) + 1) ≤ Real.log ((M : ℝ) ^ 3) :=
            Real.log_le_log (by positivity) h1
        _ = 3 * Real.log M := by rw [Real.log_pow]; norm_num
    nlinarith
  have hC₀_ge : 108 * C_hr ≤ (C₀ : ℝ) :=
    (Nat.le_ceil (108 * C_hr)).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hthresh : C_hr * (u₀ : ℝ) * (Real.log (2 * (u₀ : ℝ))) ^ 2 *
      Real.log (max 2 (Fintype.card S : ℝ)) ≤ (n : ℝ) := by
    have hceil : (m : ℝ) * d * (Real.log m) ^ 2 * Real.log M ≤
        (Nat.ceil ((m : ℝ) * d * (Real.log m) ^ 2 * Real.log M) : ℝ) := Nat.le_ceil _
    have hlogS_nn : 0 ≤ Real.log (max 2 (Fintype.card S : ℝ)) :=
      Real.log_nonneg (le_trans (by norm_num) (le_max_left 2 _))
    calc C_hr * (u₀ : ℝ) * (Real.log (2 * (u₀ : ℝ))) ^ 2 *
          Real.log (max 2 (Fintype.card S : ℝ))
        ≤ C_hr * (4 * (m : ℝ)) * (9 * (Real.log m) ^ 2) * (3 * (d : ℝ) * Real.log M) := by
          gcongr
      _ = (108 * C_hr) * ((m : ℝ) * d * (Real.log m) ^ 2 * Real.log M) := by ring
      _ ≤ (C₀ : ℝ) * (Nat.ceil ((m : ℝ) * d * (Real.log m) ^ 2 * Real.log M) : ℝ) := by
          gcongr
      _ = (n : ℝ) := by simp [n]
  obtain ⟨pts, hpts_u₀⟩ := hO_usd volume D (mFourier_isUniformlyBoundedSystem S)
    (mFourier_isOrthonormalSystem S) hu₀_ge1 hu₀_le hthresh
  have hpts : MeasureTheory.IsSparseLpUniversalDiscretization
      (volume : Measure (UnitAddTorus (Fin d))) 2 D (4 * m) pts :=
    (MeasureTheory.isSparseLpUniversalDiscretization_min_card_iff volume 2 D (4 * m) pts).mp hpts_u₀
  exact eSamplingWidthLp_le_of_isSparseLpUniversalDiscretization toCont hq
    (by omega : 1 ≤ m) (by omega : 1 ≤ M) hpts

/-- `@[megatheorem_corollary]` real-valued Moeller–Stasyuk–Ullrich sampling bound when both the
best `m`-term Wiener width and cubic `L_∞`-approximation error are finite. -/
@[megatheorem_corollary]
theorem msu_samplingWidthLp_le.{u} :
    ∀ {d : ℕ} {K : ℝ}, 1 ≤ d →
      ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∃ C : ℝ, 0 < C ∧
        ∀ {X : Type u} [AddCommGroup X] [Module ℂ X] [Norm X],
          NormedSpace.IsQuasiNorm ℂ X K →
          ∀ (toCont : X →ₗ[ℂ] C(UnitAddTorus (Fin d), ℂ)),
          (∃ B : ℝ, ∀ f : X, ‖f‖ ≤ 1 → ‖toCont f‖ ≤ B) →
          ∀ {q : ℝ≥0∞} [Fact (1 ≤ q)], 2 ≤ q →
            ∀ {m M : ℕ}, 3 ≤ m → 3 ≤ M →
              let n : ℕ := C₀ * Nat.ceil ((m : ℝ) * d * (Real.log m) ^ 2 * Real.log M)
              let p : ℝ := PaperLib.NormedSpace.invExponent q
              eBestMTermWiener toCont m ≠ ⊤ →
              eBestTrigCubeApproxLinfty toCont M ≠ ⊤ →
              samplingWidthLp toCont q n ≤
                C * (m : ℝ) ^ (1 / 2 - p) *
                  ((m : ℝ) ^ (-1 / 2 : ℝ) * (eBestMTermWiener toCont m).toReal +
                    (eBestTrigCubeApproxLinfty toCont M).toReal) := by
  intro d K hd
  obtain ⟨C₀, hC₀, C, hC, hMSU⟩ := msu_eSamplingWidthLp_le.{u} (K := K) hd
  refine ⟨C₀, hC₀, C, hC,
    fun {X} _ _ _ hK toCont hB {q} _ hq {m M} hm hM hfin1 hfin2 ↦ ?_⟩
  have hbound := hMSU hK toCont hB hq hm hM
  dsimp only at hbound
  set n : ℕ := C₀ * Nat.ceil ((m : ℝ) * d * (Real.log m) ^ 2 * Real.log M)
  set p : ℝ := PaperLib.NormedSpace.invExponent q
  have h1 : 0 ≤ C * (m : ℝ) ^ (1 / 2 - p) :=
    mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg m) _)
  have h2 : 0 ≤ (m : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg m) _
  have h3 : 0 ≤ (eBestMTermWiener toCont m).toReal := ENNReal.toReal_nonneg
  have h4 : 0 ≤ (eBestTrigCubeApproxLinfty toCont M).toReal := ENNReal.toReal_nonneg
  have hrhs_eq :
      ENNReal.ofReal (C * (m : ℝ) ^ (1 / 2 - p)) *
          (ENNReal.ofReal ((m : ℝ) ^ (-1 / 2 : ℝ)) * eBestMTermWiener toCont m +
            eBestTrigCubeApproxLinfty toCont M) =
        ENNReal.ofReal (C * (m : ℝ) ^ (1 / 2 - p) *
          ((m : ℝ) ^ (-1 / 2 : ℝ) * (eBestMTermWiener toCont m).toReal +
            (eBestTrigCubeApproxLinfty toCont M).toReal)) := by
    conv_lhs =>
      rw [← ENNReal.ofReal_toReal hfin1, ← ENNReal.ofReal_toReal hfin2, ← ENNReal.ofReal_mul h2,
        ← ENNReal.ofReal_add (mul_nonneg h2 h3) h4, ← ENNReal.ofReal_mul h1]
  rw [hrhs_eq] at hbound
  rw [samplingWidthLp_def]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg h1 (add_nonneg (mul_nonneg h2 h3) h4)) hbound

/-! ### 4. Unmarked Base Cases and Sharpness Witnesses Under Standard Lean Axioms -/

/-- **Unmarked base case (`d = 0`, `m ≥ 1`)**: on `UnitAddTorus (Fin 0)` (a singleton), every
function is recovered exactly from a single sample at `0`, so `eSamplingWidthLp toCont q m = 0`
for all `m ≥ 1`. -/
theorem eSamplingWidthLp_dimZero_const {X : Type*} [AddCommGroup X] [Module ℂ X] [Norm X]
    (toCont : X →ₗ[ℂ] C(UnitAddTorus (Fin 0), ℂ)) (q : ℝ≥0∞) [Fact (1 ≤ q)] {m : ℕ}
    (hm : 1 ≤ m) : eSamplingWidthLp toCont q m = 0 := by
  let pts : Fin m → UnitAddTorus (Fin 0) := fun _ ↦ 0
  let R : (Fin m → ℂ) → Lp ℂ q (volume : Measure (UnitAddTorus (Fin 0))) :=
    fun v ↦ ContinuousMap.toLp q volume ℂ (ContinuousMap.const _ (v ⟨0, hm⟩))
  refine le_antisymm ?_ bot_le
  refine eSamplingWidthLp_le_of_forall toCont pts R fun f _ ↦ ?_
  have heq : toCont f = ContinuousMap.const _ (toCont f (pts ⟨0, hm⟩)) := by
    ext x; exact congrArg (toCont f) (Subsingleton.elim x _)
  have hsub : ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin 0))) ℂ (toCont f) -
      R (fun j ↦ toCont f (pts j)) = 0 := by
    simp [R, ← heq]
  simp [hsub]

/-- **Unmarked sharpness witness (`m = 1` / missing oversampling failure)**: at `m = 1` (so
`⌈m * d * (log m)^2 * log M⌉ = 0` samples), the sampling width of the canonical constant space
`ℂ ↪ C(𝕋^1, ℂ)` is `1`, whereas both `σ_1(ℂ)_A = 0` and `E_{[-M, M]^1}(ℂ)_{L_∞} = 0`, proving
the `3 ≤ m, 3 ≤ M` and oversampling `C₀ ≥ 1` guards cannot be dropped. -/
theorem not_msu_samplingWidth_without_oversampling (M : ℕ) (C : ℝ) :
    let toCont : ℂ →ₗ[ℂ] C(UnitAddTorus (Fin 1), ℂ) :=
      { toFun := fun c ↦ ContinuousMap.const _ c
        map_add' := fun a b ↦ by ext; simp
        map_smul' := fun r a ↦ by ext; simp }
    ¬ eSamplingWidthLp toCont 2 (Nat.ceil ((1 : ℝ) * 1 * (Real.log 1) ^ 2 * Real.log M)) ≤
        ENNReal.ofReal (C * (1 : ℝ) ^ (1 / 2 - PaperLib.NormedSpace.invExponent 2)) *
          (ENNReal.ofReal ((1 : ℝ) ^ (-1 / 2 : ℝ)) * eBestMTermWiener toCont 1 +
            eBestTrigCubeApproxLinfty toCont M) := by
  intro toCont hle
  have hceil : Nat.ceil ((1 : ℝ) * 1 * (Real.log 1) ^ 2 * Real.log M) = 0 := by
    simp [Real.log_one]
  have hbest : eBestMTermWiener toCont 1 = 0 := by
    rw [eBestMTermWiener_def]
    refine le_antisymm (iSup_le fun f ↦ ?_) bot_le
    let c : {c : (Fin 1 → ℤ) →₀ ℂ // c.support.card ≤ 1} :=
      ⟨Finsupp.single (0 : Fin 1 → ℤ) f.1,
        (Finset.card_le_card Finsupp.support_single_subset).trans (by simp)⟩
    refine iInf_le_of_le c ?_
    have hfun : (fun x : UnitAddTorus (Fin 1) ↦
        toCont f.1 x - ∑ k ∈ c.1.support, c.1 k * mFourier k x) = 0 := by
      ext x
      have hc_eq : ∑ k ∈ c.1.support, c.1 k * mFourier k x = f.1 := by
        change c.1.sum (fun k a ↦ a * mFourier k x) = f.1
        rw [show c.1 = Finsupp.single (0 : Fin 1 → ℤ) f.1 from rfl,
          Finsupp.sum_single_index (zero_mul _), mFourier_zero, ContinuousMap.one_apply, mul_one]
      simp [toCont, hc_eq]
    rw [hfun, wienerENorm_zero]
  have hcube : eBestTrigCubeApproxLinfty toCont M = 0 := by
    rw [eBestTrigCubeApproxLinfty_def]
    refine le_antisymm (iSup_le fun f ↦ ?_) bot_le
    let c : (Fin 1 → ℤ) → ℂ := fun k ↦ if k = 0 then f.1 else 0
    refine iInf_le_of_le c ?_
    have h0 : (0 : Fin 1 → ℤ) ∈ cubeFinset 1 M := by
      rw [mem_cubeFinset]; intro _; simp
    have hsum : ∑ k ∈ cubeFinset 1 M, c k • mFourier k = ContinuousMap.const _ f.1 := by
      rw [Finset.sum_eq_single 0]
      · ext x; simp [c, mFourier_zero]
      · intro k _ hk; ext x; simp [c, hk]
      · intro hnot; exact absurd h0 hnot
    have hzero : toCont f.1 - ∑ k ∈ cubeFinset 1 M, c k • mFourier k = 0 := by
      rw [hsum]; ext x; simp [toCont]
    simp [hzero]
  rw [hceil, hbest, hcube] at hle
  simp only [mul_zero, add_zero, le_zero_iff] at hle
  rw [eSamplingWidthLp_def] at hle
  have hge : (1 : ℝ≥0∞) ≤
      ⨅ (pts : Fin 0 → UnitAddTorus (Fin 1))
        (R : (Fin 0 → ℂ) → Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 1)))),
        ⨆ f : {f : ℂ // ‖f‖ ≤ 1},
          ‖ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin 1))) ℂ (toCont f.1) -
            R (fun j ↦ toCont f.1 (pts j))‖ₑ := by
    refine le_iInf fun pts ↦ le_iInf fun R ↦ ?_
    let g0 : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 1))) := R (fun j ↦ Fin.elim0 j)
    let oneLp : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 1))) :=
      ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin 1))) ℂ (toCont 1)
    have h_enorm_one : ‖oneLp‖ₑ = 1 := by
      rw [Lp.eNorm_def]
      have hae : (oneLp : UnitAddTorus (Fin 1) → ℂ) =ᵐ[volume] fun _ ↦ (1 : ℂ) := by
        have heq : (toCont (1 : ℂ) : UnitAddTorus (Fin 1) → ℂ) = fun _ ↦ 1 := rfl
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ) (toCont 1)]
          with x hx
        exact hx.trans (congrFun heq x)
      rw [eLpNorm_congr_ae hae, eLpNorm_const' (c := (1 : ℂ)) (by norm_num) (by norm_num),
        measure_univ, eNorm_one, one_mul, ENNReal.one_rpow]
    have hsup1 : ‖oneLp - g0‖ₑ ≤
        ⨆ f : {f : ℂ // ‖f‖ ≤ 1},
          ‖ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin 1))) ℂ (toCont f.1) -
            R (fun j ↦ toCont f.1 (pts j))‖ₑ :=
      le_iSup_of_le ⟨1, by simp⟩ <| le_of_eq <|
        congrArg (fun v ↦ ‖oneLp - R v‖ₑ) (Subsingleton.elim _ _)
    have hsup2 : ‖-oneLp - g0‖ₑ ≤
        ⨆ f : {f : ℂ // ‖f‖ ≤ 1},
          ‖ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin 1))) ℂ (toCont f.1) -
            R (fun j ↦ toCont f.1 (pts j))‖ₑ :=
      le_iSup_of_le ⟨-1, by simp⟩ <| le_of_eq <| by
        have hneg_to : ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin 1))) ℂ
            (toCont (-1)) = -oneLp := by
          rw [map_neg, map_neg]
        rw [hneg_to]
        exact congrArg (fun v ↦ ‖-oneLp - R v‖ₑ) (Subsingleton.elim _ _)
    have h2 : (2 : ℝ≥0∞) ≤ ‖oneLp - g0‖ₑ + ‖-oneLp - g0‖ₑ := by
      have hsum : (2 : ℂ) • oneLp = (oneLp - g0) - (-oneLp - g0) := by
        rw [sub_sub_sub_cancel_right, sub_neg_eq_add, ← two_smul ℂ oneLp]
      have hnorm : (2 : ℝ≥0∞) = ‖(2 : ℂ) • oneLp‖ₑ := by
        rw [eNorm_smul, h_enorm_one, mul_one, ← ofReal_norm]
        norm_num
      calc (2 : ℝ≥0∞) = ‖(2 : ℂ) • oneLp‖ₑ := hnorm
        _ = ‖(oneLp - g0) - (-oneLp - g0)‖ₑ := by rw [hsum]
        _ ≤ ‖oneLp - g0‖ₑ + ‖-oneLp - g0‖ₑ := eNorm_sub_le
    by_contra! hlt
    have hlt2 : ‖oneLp - g0‖ₑ + ‖-oneLp - g0‖ₑ < 1 + 1 :=
      ENNReal.add_lt_add (hsup1.trans_lt hlt) (hsup2.trans_lt hlt)
    norm_num at hlt2
    exact (h2.trans_lt hlt2).false
  rw [hle] at hge
  exact one_ne_zero (le_antisymm hge bot_le)

end PaperLib.UnitAddTorus
