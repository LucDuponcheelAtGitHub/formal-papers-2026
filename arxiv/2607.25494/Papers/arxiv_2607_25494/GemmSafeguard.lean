module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinye Chen, "Automated Numerical Stability Analysis of Deep Learning Operators",
arXiv:2607.25494 (v1, 2026-11-03), https://arxiv.org/abs/2607.25494.
Original paper copyright (c) 2026 Xinye Chen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_25494.Defs
public import PaperLib.NumericalAnalysis.FloatingPoint.Cancellation

import PaperLib.NumericalAnalysis.FloatingPoint.DirectedBracket
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# GEMM Sample Separation, Data-Perturbation Safeguard, and Forward Perturbation Conditioning

This module formalizes the GEMM sample-separation ratio, data-perturbation safeguard, and forward
input-perturbation conditioning bounds of Xinye Chen, *Automated Numerical Stability Analysis of
Deep Learning Operators* (`arXiv:2607.25494v4`, Section 3.4):

1. **Sample separation and GEMM data-perturbation safeguard**: `gemmScaleDenom`,
   `gemmSampleSeparation`, `gemmPerturbEntry`, `gemmPerturbTensor`,
   `StochasticTensor.sampleMatrix`, and `gemmLiftedPerturbed`, proving strict positivity of the
   denominator under `0 < ε`, nonnegativity and scale invariance of `ρ_j(A)`, vanishing on
   constant tensors, exact unchangedness when `η ≤ ρ_j(A)`, entrywise perturbation bounds in
   terms of `FloatingPoint.machineEps p`, Frobenius-norm error propagation for the lifted
   perturbed GEMM operator, and a branching non-vacuity witness.
2. **Forward effect of GEMM input perturbation**: `gemmCond`, absolute and relative product
   perturbation bounds in any `NormedRing`, rectangular `Matrix` `ℓ₂` operator norm, and Frobenius
   norm, plus `1 ≤ gemmCond A B` for nonzero products and an ill-conditioned matrix witness.

## Main declarations

- `Papers.arxiv_2607_25494.gemmScaleDenom`, `Papers.arxiv_2607_25494.gemmScaleDenom_pos`,
  `Papers.arxiv_2607_25494.gemmSampleSeparation`,
  `Papers.arxiv_2607_25494.gemmSampleSeparation_nonneg`,
  `Papers.arxiv_2607_25494.gemmSampleSeparation_ofFun`,
  `Papers.arxiv_2607_25494.gemmSampleSeparation_const_mul`,
  `Papers.arxiv_2607_25494.gemmPerturbEntry`, `Papers.arxiv_2607_25494.gemmPerturbTensor`,
  `Papers.arxiv_2607_25494.gemmPerturbEntry_of_le`,
  `Papers.arxiv_2607_25494.abs_gemmPerturbEntry_sub_le`,
  `Papers.arxiv_2607_25494.StochasticTensor.sampleMatrix`,
  `Papers.arxiv_2607_25494.gemmLiftedPerturbed`,
  `Papers.arxiv_2607_25494.frobenius_gemmLiftedPerturbed_sub_exact_le`,
  `Papers.arxiv_2607_25494.gemmSafeguard_witness`.
- `Papers.arxiv_2607_25494.gemmCond`, `Papers.arxiv_2607_25494.one_le_gemmCond`,
  `Papers.arxiv_2607_25494.gemm_forward_perturbation_le`,
  `Papers.arxiv_2607_25494.gemm_rel_perturbation_le`,
  `Papers.arxiv_2607_25494.gemm_l2_opNorm_perturbation_le`,
  `Papers.arxiv_2607_25494.gemm_l2_opNorm_rel_perturbation_le`,
  `Papers.arxiv_2607_25494.one_le_gemmCond_l2_opNorm`,
  `Papers.arxiv_2607_25494.gemm_frobenius_perturbation_le`,
  `Papers.arxiv_2607_25494.gemm_frobenius_rel_perturbation_le`,
  `Papers.arxiv_2607_25494.one_le_gemmCond_frobenius`,
  `Papers.arxiv_2607_25494.gemm_ill_conditioned_witness`.

## Source correspondence

- `main.tex` (`arXiv:2607.25494v4`, Section 3.4):
  - `\label{eq:gemm_sample_separation}`–`\label{eq:gemm_lifted_perturbed}`:
    `gemmScaleDenom`, `gemmSampleSeparation`, `gemmPerturbEntry`, `gemmPerturbTensor`,
    `StochasticTensor.sampleMatrix`, `gemmLiftedPerturbed`,
    `frobenius_gemmLiftedPerturbed_sub_exact_le`, and `gemmSafeguard_witness`.
  - Lemma 1:
    `gemmCond`, `gemm_forward_perturbation_le`, `gemm_rel_perturbation_le`, `one_le_gemmCond`,
    `gemm_l2_opNorm_perturbation_le`, `gemm_l2_opNorm_rel_perturbation_le`,
    `one_le_gemmCond_l2_opNorm`, `gemm_frobenius_perturbation_le`,
    `gemm_frobenius_rel_perturbation_le`, `one_le_gemmCond_frobenius`, and
    `gemm_ill_conditioned_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_25494

open NumericalAnalysis FloatingPoint

/-! ### 1. Sample Separation and GEMM Data-Perturbation Safeguard -/

section GemmSafeguard

/-- Safeguard denominator `max |Ā_j| (max ((1 / s) ∑_i |A_j^{(i)}|) ε)` at coordinate `j` of a
stochastic tensor `A`. -/
noncomputable def gemmScaleDenom {s : ℕ} {ι : Type*} (A : StochasticTensor s ι) (j : ι)
    (ε : ℝ) : ℝ :=
  max |A.repValue j|
    (max (ProbabilityTheory.finsetSampleMean Finset.univ fun i ↦ |A.samples i j|) ε)

/-- Definitional expansion of `gemmScaleDenom`. -/
theorem gemmScaleDenom_def {s : ℕ} {ι : Type*} (A : StochasticTensor s ι) (j : ι) (ε : ℝ) :
    gemmScaleDenom A j ε =
      max |A.repValue j|
        (max (ProbabilityTheory.finsetSampleMean Finset.univ fun i ↦ |A.samples i j|) ε) := by
  rfl

/-- `gemmScaleDenom A j ε` is unconditionally nonnegative. -/
theorem gemmScaleDenom_nonneg {s : ℕ} {ι : Type*} (A : StochasticTensor s ι) (j : ι) (ε : ℝ) :
    0 ≤ gemmScaleDenom A j ε := by
  rw [gemmScaleDenom_def]
  exact le_trans (abs_nonneg _) (le_max_left _ _)

/-- Whenever `0 < ε`, the safeguard denominator `gemmScaleDenom A j ε` is strictly positive. -/
theorem gemmScaleDenom_pos {s : ℕ} {ι : Type*} (A : StochasticTensor s ι) (j : ι) {ε : ℝ}
    (hε : 0 < ε) : 0 < gemmScaleDenom A j ε := by
  rw [gemmScaleDenom_def]
  exact lt_of_lt_of_le hε (le_trans (le_max_right _ _) (le_max_right _ _))

/-- By the triangle inequality on sample means, `|Ā_j|` is dominated by the mean magnitude
`(1 / s) ∑_i |A_j^{(i)}|`, so `gemmScaleDenom A j ε` reduces to `max ((1 / s) ∑ |A_j^{(i)}|) ε`. -/
theorem gemmScaleDenom_eq_max_mean_abs {s : ℕ} {ι : Type*} (A : StochasticTensor s ι) (j : ι)
    (ε : ℝ) :
    gemmScaleDenom A j ε =
      max (ProbabilityTheory.finsetSampleMean Finset.univ fun i ↦ |A.samples i j|) ε := by
  rw [gemmScaleDenom_def, max_eq_right]
  have hmean : |A.repValue j| ≤
      ProbabilityTheory.finsetSampleMean Finset.univ fun i ↦ |A.samples i j| := by
    rw [StochasticTensor.repValue_def, NFloat.repValue_def, StochasticTensor.coord_def]
    exact abs_finsetSampleMean_le_of_abs_le fun _ _ ↦ le_rfl
  exact le_trans hmean (le_max_left _ _)

/-- Scaling equivariance of `gemmScaleDenom` when `ε` scales by `|c|`. -/
theorem gemmScaleDenom_const_mul {s : ℕ} {ι : Type*} (A : StochasticTensor s ι) (j : ι)
    (c ε : ℝ) :
    gemmScaleDenom ⟨fun i k ↦ c * A.samples i k⟩ j (|c| * ε) = |c| * gemmScaleDenom A j ε := by
  rw [gemmScaleDenom_eq_max_mean_abs, gemmScaleDenom_eq_max_mean_abs]
  have hmean :
      ProbabilityTheory.finsetSampleMean Finset.univ (fun i ↦ |c * A.samples i j|) =
        |c| * ProbabilityTheory.finsetSampleMean Finset.univ (fun i ↦ |A.samples i j|) := by
    simp_rw [abs_mul]
    exact ProbabilityTheory.finsetSampleMean_const_mul Finset.univ |c| (fun i ↦ |A.samples i j|)
  rw [hmean, mul_max_of_nonneg _ _ (abs_nonneg c)]

/-- Sample separation ratio `ρ_j(A) = std_i(A_j^{(i)}) / gemmScaleDenom A j ε`. -/
noncomputable def gemmSampleSeparation {s : ℕ} {ι : Type*} (A : StochasticTensor s ι) (j : ι)
    (ε : ℝ) : ℝ :=
  A.stdDev j / gemmScaleDenom A j ε

/-- Definitional expansion of `gemmSampleSeparation`. -/
theorem gemmSampleSeparation_def {s : ℕ} {ι : Type*} (A : StochasticTensor s ι) (j : ι)
    (ε : ℝ) :
    gemmSampleSeparation A j ε = A.stdDev j / gemmScaleDenom A j ε := by
  rfl

/-- `gemmSampleSeparation` is unconditionally nonnegative. -/
theorem gemmSampleSeparation_nonneg {s : ℕ} {ι : Type*} (A : StochasticTensor s ι) (j : ι)
    (ε : ℝ) : 0 ≤ gemmSampleSeparation A j ε := by
  rw [gemmSampleSeparation_def, StochasticTensor.stdDev_def, NFloat.stdDev_def]
  exact div_nonneg (sampleStdDev_nonneg _ _) (gemmScaleDenom_nonneg A j ε)

/-- Constant stochastic tensors have zero sample separation at every coordinate. -/
@[simp, grind =]
theorem gemmSampleSeparation_ofFun (s : ℕ) {ι : Type*} (x : ι → ℝ) (j : ι) (ε : ℝ) :
    gemmSampleSeparation (StochasticTensor.ofFun s x) j ε = 0 := by
  rw [gemmSampleSeparation_def, StochasticTensor.stdDev_def, NFloat.stdDev_def,
    StochasticTensor.coord_def, StochasticTensor.ofFun_def]
  simp [sampleStdDev_const]

/-- Negation invariance of `gemmSampleSeparation`. -/
theorem gemmSampleSeparation_neg {s : ℕ} {ι : Type*} (A : StochasticTensor s ι) (j : ι)
    (ε : ℝ) :
    gemmSampleSeparation ⟨fun i k ↦ -A.samples i k⟩ j ε = gemmSampleSeparation A j ε := by
  rw [gemmSampleSeparation_def, gemmSampleSeparation_def,
    StochasticTensor.stdDev_def, StochasticTensor.stdDev_def,
    NFloat.stdDev_def, NFloat.stdDev_def,
    StochasticTensor.coord_def, StochasticTensor.coord_def]
  have hstd :
      sampleStdDev Finset.univ (fun i ↦ -A.samples i j) =
        sampleStdDev Finset.univ (fun i ↦ A.samples i j) :=
    sampleStdDev_neg Finset.univ (fun i ↦ A.samples i j)
  have hden : gemmScaleDenom ⟨fun i k ↦ -A.samples i k⟩ j ε = gemmScaleDenom A j ε := by
    have hmul := gemmScaleDenom_const_mul A j (-1) ε
    simpa [abs_neg, abs_one, neg_one_mul, one_mul] using hmul
  rw [hstd, hden]

/-- When `s ≤ 1`, sample separation vanishes identically. -/
theorem gemmSampleSeparation_eq_zero_of_le_one {s : ℕ} (hs : s ≤ 1) {ι : Type*}
    (A : StochasticTensor s ι) (j : ι) (ε : ℝ) :
    gemmSampleSeparation A j ε = 0 := by
  rw [gemmSampleSeparation_def, StochasticTensor.stdDev_def, NFloat.stdDev_def,
    sampleStdDev_eq_zero_of_card_le_one (by simpa using hs), zero_div]

/-- For `2 ≤ s` and `0 < ε`, `gemmSampleSeparation A j ε = 0` iff all samples at `j` coincide
with `A.repValue j`. -/
theorem gemmSampleSeparation_eq_zero_iff {s : ℕ} (hs : 2 ≤ s) {ι : Type*}
    (A : StochasticTensor s ι) (j : ι) {ε : ℝ} (hε : 0 < ε) :
    gemmSampleSeparation A j ε = 0 ↔ ∀ i : Fin s, A.samples i j = A.repValue j := by
  have hden : gemmScaleDenom A j ε ≠ 0 := (gemmScaleDenom_pos A j hε).ne'
  rw [gemmSampleSeparation_def, div_eq_zero_iff, or_iff_left hden,
    StochasticTensor.stdDev_def, NFloat.stdDev_def,
    sampleStdDev_eq_zero_iff (by simpa using hs),
    StochasticTensor.repValue_def, NFloat.repValue_def, StochasticTensor.coord_def]
  simp

/-- Scale invariance of `gemmSampleSeparation` under any nonzero scalar `c ≠ 0` when `ε` scales
proportionally by `|c|`. -/
theorem gemmSampleSeparation_const_mul {s : ℕ} {ι : Type*} (A : StochasticTensor s ι) (j : ι)
    {c : ℝ} (hc : c ≠ 0) (ε : ℝ) :
    gemmSampleSeparation ⟨fun i k ↦ c * A.samples i k⟩ j (|c| * ε) =
      gemmSampleSeparation A j ε := by
  have hc_abs : |c| ≠ 0 := abs_ne_zero.mpr hc
  rw [gemmSampleSeparation_def, gemmSampleSeparation_def,
    StochasticTensor.stdDev_def, StochasticTensor.stdDev_def,
    NFloat.stdDev_def, NFloat.stdDev_def,
    StochasticTensor.coord_def, StochasticTensor.coord_def,
    sampleStdDev_const_mul, gemmScaleDenom_const_mul, mul_div_mul_left _ _ hc_abs]

/-- Entrywise GEMM data-perturbation safeguard: when `ρ_j(A) < η`, applies precision-`p`
directed rounding to `A_j^{(i)} + ξ_j^{(i)} * η * gemmScaleDenom A j ε`; otherwise leaves
`A_j^{(i)}` unchanged. -/
noncomputable def gemmPerturbEntry {s : ℕ} {ι : Type*} (p : ℕ) (dir : Fin s → ι → Bool)
    (η ε : ℝ) (ξ : Fin s → ι → ℝ) (A : StochasticTensor s ι) (i : Fin s) (j : ι) : ℝ :=
  if gemmSampleSeparation A j ε < η then
    FloatingPoint.directedRound p (dir i j)
      (A.samples i j + ξ i j * η * gemmScaleDenom A j ε)
  else
    A.samples i j

/-- Definitional expansion of `gemmPerturbEntry`. -/
theorem gemmPerturbEntry_def {s : ℕ} {ι : Type*} (p : ℕ) (dir : Fin s → ι → Bool) (η ε : ℝ)
    (ξ : Fin s → ι → ℝ) (A : StochasticTensor s ι) (i : Fin s) (j : ι) :
    gemmPerturbEntry p dir η ε ξ A i j =
      if gemmSampleSeparation A j ε < η then
        FloatingPoint.directedRound p (dir i j)
          (A.samples i j + ξ i j * η * gemmScaleDenom A j ε)
      else
        A.samples i j := by
  rfl

/-- Tensor-level GEMM data-perturbation safeguard applying `gemmPerturbEntry` elementwise. -/
noncomputable def gemmPerturbTensor {s : ℕ} {ι : Type*} (p : ℕ) (dir : Fin s → ι → Bool)
    (η ε : ℝ) (ξ : Fin s → ι → ℝ) (A : StochasticTensor s ι) : StochasticTensor s ι where
  samples := fun i j ↦ gemmPerturbEntry p dir η ε ξ A i j

/-- Definitional expansion of `gemmPerturbTensor`. -/
theorem gemmPerturbTensor_def {s : ℕ} {ι : Type*} (p : ℕ) (dir : Fin s → ι → Bool) (η ε : ℝ)
    (ξ : Fin s → ι → ℝ) (A : StochasticTensor s ι) :
    (gemmPerturbTensor p dir η ε ξ A).samples =
      fun i j ↦ gemmPerturbEntry p dir η ε ξ A i j := by
  rfl

@[simp, grind =]
theorem gemmPerturbTensor_samples {s : ℕ} {ι : Type*} (p : ℕ) (dir : Fin s → ι → Bool)
    (η ε : ℝ) (ξ : Fin s → ι → ℝ) (A : StochasticTensor s ι) (i : Fin s) (j : ι) :
    (gemmPerturbTensor p dir η ε ξ A).samples i j = gemmPerturbEntry p dir η ε ξ A i j := by
  rfl

/-- Already separated coordinates (`η ≤ ρ_j(A)`) are left strictly unchanged by
`gemmPerturbEntry`. -/
theorem gemmPerturbEntry_of_le {s : ℕ} {ι : Type*} (p : ℕ) (dir : Fin s → ι → Bool)
    {η ε : ℝ} (ξ : Fin s → ι → ℝ) (A : StochasticTensor s ι) (i : Fin s) {j : ι}
    (hsep : η ≤ gemmSampleSeparation A j ε) :
    gemmPerturbEntry p dir η ε ξ A i j = A.samples i j := by
  rw [gemmPerturbEntry_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt_of_ge hsep)]

/-- If every coordinate satisfies `η ≤ ρ_j(A)`, then `gemmPerturbTensor` returns `A` unchanged. -/
theorem gemmPerturbTensor_eq_self_of_le {s : ℕ} {ι : Type*} (p : ℕ) (dir : Fin s → ι → Bool)
    {η ε : ℝ} (ξ : Fin s → ι → ℝ) (A : StochasticTensor s ι)
    (hsep : ∀ j, η ≤ gemmSampleSeparation A j ε) :
    gemmPerturbTensor p dir η ε ξ A = A := by
  ext i j
  rw [gemmPerturbTensor_samples]
  exact gemmPerturbEntry_of_le p dir ξ A i (hsep j)

/-- On triggered entries (`ρ_j(A) < η`), `gemmPerturbEntry` produces an exact precision-`p`
binary float whenever `1 ≤ p`. -/
theorem isBinaryFloat_gemmPerturbEntry_of_lt {s : ℕ} {ι : Type*} {p : ℕ} (hp : 1 ≤ p)
    (dir : Fin s → ι → Bool) {η ε : ℝ} (ξ : Fin s → ι → ℝ) (A : StochasticTensor s ι)
    (i : Fin s) {j : ι} (hsep : gemmSampleSeparation A j ε < η) :
    FloatingPoint.IsBinaryFloat p (gemmPerturbEntry p dir η ε ξ A i j) := by
  rw [gemmPerturbEntry_def, ite_eq_left_iff.mpr fun hge ↦ absurd hsep hge]
  exact FloatingPoint.isBinaryFloat_directedRound hp (dir i j) _

/-- Entrywise perturbation bound for the GEMM safeguard: when `0 ≤ η` and `|ξ i j| ≤ 1`,
`|Ã_j^{(i)} - A_j^{(i)}| ≤ machineEps p * (|A_j^{(i)}| + η * gemmScaleDenom A j ε) + η * D`
where `D = gemmScaleDenom A j ε`. -/
theorem abs_gemmPerturbEntry_sub_le {s : ℕ} {ι : Type*} (p : ℕ) (dir : Fin s → ι → Bool)
    {η ε : ℝ} (hη : 0 ≤ η) (ξ : Fin s → ι → ℝ) (A : StochasticTensor s ι) (i : Fin s) (j : ι)
    (hξ : |ξ i j| ≤ 1) :
    |gemmPerturbEntry p dir η ε ξ A i j - A.samples i j| ≤
      FloatingPoint.machineEps p * (|A.samples i j| + η * gemmScaleDenom A j ε) +
        η * gemmScaleDenom A j ε := by
  have hden_nn : 0 ≤ gemmScaleDenom A j ε := gemmScaleDenom_nonneg A j ε
  have heps_nn : 0 ≤ FloatingPoint.machineEps p := (FloatingPoint.machineEps_pos p).le
  rw [gemmPerturbEntry_def]
  split_ifs with hsep
  · set x : ℝ := A.samples i j + ξ i j * η * gemmScaleDenom A j ε
    have hround :
        |FloatingPoint.directedRound p (dir i j) x - x| ≤ FloatingPoint.machineEps p * |x| :=
      (FloatingPoint.abs_directedRound_sub_le_ulp p (dir i j) x).trans
        (FloatingPoint.binadeUlp_le_machineEps_mul_abs p x)
    have hshift : |x - A.samples i j| ≤ η * gemmScaleDenom A j ε := by
      rw [show x - A.samples i j = ξ i j * (η * gemmScaleDenom A j ε) by simp [x]; ring,
        abs_mul, abs_of_nonneg (mul_nonneg hη hden_nn)]
      calc |ξ i j| * (η * gemmScaleDenom A j ε)
          ≤ 1 * (η * gemmScaleDenom A j ε) :=
            mul_le_mul_of_nonneg_right hξ (mul_nonneg hη hden_nn)
        _ = η * gemmScaleDenom A j ε := one_mul _
    have hx_abs : |x| ≤ |A.samples i j| + η * gemmScaleDenom A j ε := by
      linarith [abs_sub_abs_le_abs_sub x (A.samples i j)]
    linarith [abs_sub_le (FloatingPoint.directedRound p (dir i j) x) x (A.samples i j),
      mul_le_mul_of_nonneg_left hx_abs heps_nn]
  · simp only [sub_self, abs_zero]
    positivity

/-- Sample matrix extraction at sample `i` from a matrix-indexed stochastic tensor
`StochasticTensor s (l × m)`. -/
def StochasticTensor.sampleMatrix {s : ℕ} {l m : Type*}
    (A : StochasticTensor s (l × m)) (i : Fin s) : Matrix l m ℝ :=
  Matrix.of fun r c ↦ A.samples i (r, c)

/-- Definitional expansion of `StochasticTensor.sampleMatrix`. -/
theorem StochasticTensor.sampleMatrix_def {s : ℕ} {l m : Type*}
    (A : StochasticTensor s (l × m)) (i : Fin s) :
    A.sampleMatrix i = Matrix.of fun r c ↦ A.samples i (r, c) := by
  rfl

@[simp, grind =]
theorem StochasticTensor.sampleMatrix_apply {s : ℕ} {l m : Type*}
    (A : StochasticTensor s (l × m)) (i : Fin s) (r : l) (c : m) :
    A.sampleMatrix i r c = A.samples i (r, c) := by
  rfl

/-- Sample-wise GEMM operator with data-perturbation safeguard and precision-`p` directed output
rounding: `Q_r(Ã^{(i)} * B̃^{(i)})` at each stochastic sample `i`. -/
noncomputable def gemmLiftedPerturbed {s : ℕ} {l m n : Type*} [Fintype m]
    (p : ℕ) (dirA : Fin s → l × m → Bool) (dirB : Fin s → m × n → Bool)
    (dirOut : Fin s → l × n → Bool) (η ε : ℝ)
    (ξA : Fin s → l × m → ℝ) (ξB : Fin s → m × n → ℝ)
    (A : StochasticTensor s (l × m)) (B : StochasticTensor s (m × n)) :
    StochasticTensor s (l × n) where
  samples := fun i rc ↦
    let Atilde := gemmPerturbTensor p dirA η ε ξA A
    let Btilde := gemmPerturbTensor p dirB η ε ξB B
    FloatingPoint.directedRound p (dirOut i rc)
      ((Atilde.sampleMatrix i * Btilde.sampleMatrix i) rc.1 rc.2)

/-- Definitional expansion of `gemmLiftedPerturbed`. -/
theorem gemmLiftedPerturbed_def {s : ℕ} {l m n : Type*} [Fintype m]
    (p : ℕ) (dirA : Fin s → l × m → Bool) (dirB : Fin s → m × n → Bool)
    (dirOut : Fin s → l × n → Bool) (η ε : ℝ)
    (ξA : Fin s → l × m → ℝ) (ξB : Fin s → m × n → ℝ)
    (A : StochasticTensor s (l × m)) (B : StochasticTensor s (m × n)) :
    (gemmLiftedPerturbed p dirA dirB dirOut η ε ξA ξB A B).samples =
      fun i rc ↦
        FloatingPoint.directedRound p (dirOut i rc)
          (((gemmPerturbTensor p dirA η ε ξA A).sampleMatrix i *
            (gemmPerturbTensor p dirB η ε ξB B).sampleMatrix i) rc.1 rc.2) := by
  rfl

@[simp, grind =]
theorem gemmLiftedPerturbed_samples {s : ℕ} {l m n : Type*} [Fintype m]
    (p : ℕ) (dirA : Fin s → l × m → Bool) (dirB : Fin s → m × n → Bool)
    (dirOut : Fin s → l × n → Bool) (η ε : ℝ)
    (ξA : Fin s → l × m → ℝ) (ξB : Fin s → m × n → ℝ)
    (A : StochasticTensor s (l × m)) (B : StochasticTensor s (m × n))
    (i : Fin s) (rc : l × n) :
    (gemmLiftedPerturbed p dirA dirB dirOut η ε ξA ξB A B).samples i rc =
      FloatingPoint.directedRound p (dirOut i rc)
        (((gemmPerturbTensor p dirA η ε ξA A).sampleMatrix i *
          (gemmPerturbTensor p dirB η ε ξB B).sampleMatrix i) rc.1 rc.2) := by
  rfl

/-- Each entry of `gemmLiftedPerturbed` satisfies `FloatingPoint.IsFloatRound (machineEps p)`
around the perturbed product `Ã^{(i)} * B̃^{(i)}`. -/
theorem isFloatRound_gemmLiftedPerturbed {s : ℕ} {l m n : Type*} [Fintype m]
    (p : ℕ) (dirA : Fin s → l × m → Bool) (dirB : Fin s → m × n → Bool)
    (dirOut : Fin s → l × n → Bool) (η ε : ℝ)
    (ξA : Fin s → l × m → ℝ) (ξB : Fin s → m × n → ℝ)
    (A : StochasticTensor s (l × m)) (B : StochasticTensor s (m × n))
    (i : Fin s) (r : l) (c : n) :
    FloatingPoint.IsFloatRound (FloatingPoint.machineEps p)
      (((gemmPerturbTensor p dirA η ε ξA A).sampleMatrix i *
        (gemmPerturbTensor p dirB η ε ξB B).sampleMatrix i) r c)
      ((gemmLiftedPerturbed p dirA dirB dirOut η ε ξA ξB A B).samples i (r, c)) := by
  rw [gemmLiftedPerturbed_samples]
  exact FloatingPoint.isFloatRound_directedRound p (dirOut i (r, c)) _

/-- For `1 ≤ p`, every output entry of `gemmLiftedPerturbed` is an exact precision-`p` binary
float. -/
theorem isBinaryFloat_gemmLiftedPerturbed {s : ℕ} {l m n : Type*} [Fintype m]
    {p : ℕ} (hp : 1 ≤ p) (dirA : Fin s → l × m → Bool) (dirB : Fin s → m × n → Bool)
    (dirOut : Fin s → l × n → Bool) (η ε : ℝ)
    (ξA : Fin s → l × m → ℝ) (ξB : Fin s → m × n → ℝ)
    (A : StochasticTensor s (l × m)) (B : StochasticTensor s (m × n))
    (i : Fin s) (rc : l × n) :
    FloatingPoint.IsBinaryFloat p
      ((gemmLiftedPerturbed p dirA dirB dirOut η ε ξA ξB A B).samples i rc) := by
  rw [gemmLiftedPerturbed_samples]
  exact FloatingPoint.isBinaryFloat_directedRound hp (dirOut i rc) _

section LiftedFrobenius

open scoped Matrix.Norms.Frobenius

/-- Frobenius-norm error bound for `gemmLiftedPerturbed` against the exact sample matrix product
`A^{(i)} * B^{(i)}`, combining output directed rounding with the bilinear forward perturbation
bound on `(Ã^{(i)}, B̃^{(i)})`. -/
theorem frobenius_gemmLiftedPerturbed_sub_exact_le {s : ℕ} {l m n : Type*}
    [Fintype l] [Fintype m] [Fintype n]
    (p : ℕ) (dirA : Fin s → l × m → Bool) (dirB : Fin s → m × n → Bool)
    (dirOut : Fin s → l × n → Bool) (η ε : ℝ)
    (ξA : Fin s → l × m → ℝ) (ξB : Fin s → m × n → ℝ)
    (A : StochasticTensor s (l × m)) (B : StochasticTensor s (m × n)) (i : Fin s) :
    let Atilde := (gemmPerturbTensor p dirA η ε ξA A).sampleMatrix i
    let Btilde := (gemmPerturbTensor p dirB η ε ξB B).sampleMatrix i
    let Gout := (gemmLiftedPerturbed p dirA dirB dirOut η ε ξA ξB A B).sampleMatrix i
    let Aexact := A.sampleMatrix i
    let Bexact := B.sampleMatrix i
    ‖Gout - Aexact * Bexact‖ ≤
      FloatingPoint.machineEps p * ‖Atilde * Btilde‖ +
        (‖Aexact‖ * ‖Btilde - Bexact‖ + ‖Atilde - Aexact‖ * ‖Bexact‖ +
          ‖Atilde - Aexact‖ * ‖Btilde - Bexact‖) := by
  intro Atilde Btilde Gout Aexact Bexact
  have heps_nn : 0 ≤ FloatingPoint.machineEps p := (FloatingPoint.machineEps_pos p).le
  have hround_norm : ‖Gout - Atilde * Btilde‖ ≤ FloatingPoint.machineEps p * ‖Atilde * Btilde‖ := by
    have hsq_sum :
        ∑ r : l, ∑ c : n, ‖(Gout - Atilde * Btilde) r c‖ ^ (2 : ℝ) ≤
          (FloatingPoint.machineEps p ^ 2) *
            ∑ r : l, ∑ c : n, ‖(Atilde * Btilde) r c‖ ^ (2 : ℝ) := by
      have hmul_sum :
          FloatingPoint.machineEps p ^ 2 *
              ∑ r : l, ∑ c : n, ‖(Atilde * Btilde) r c‖ ^ (2 : ℝ) =
            ∑ r : l, ∑ c : n,
              FloatingPoint.machineEps p ^ 2 * ‖(Atilde * Btilde) r c‖ ^ (2 : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _
      rw [hmul_sum]
      refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦ ?_
      have hentry :
          |(Gout - Atilde * Btilde) r c| ≤
            FloatingPoint.machineEps p * |(Atilde * Btilde) r c| := by
        simpa [Gout] using
          (isFloatRound_gemmLiftedPerturbed p dirA dirB dirOut η ε ξA ξB A B i r c).abs_sub_le
      simp only [Real.norm_eq_abs, Real.rpow_two]
      rw [show FloatingPoint.machineEps p ^ 2 * |(Atilde * Btilde) r c| ^ 2 =
          (FloatingPoint.machineEps p * |(Atilde * Btilde) r c|) ^ 2 by ring]
      exact pow_le_pow_left₀ (abs_nonneg _) hentry 2
    rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hsqrt := Real.sqrt_le_sqrt hsq_sum
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq heps_nn] at hsqrt
    exact hsqrt
  have hprod :
      ‖Atilde * Btilde - Aexact * Bexact‖ ≤
        ‖Aexact‖ * ‖Btilde - Bexact‖ + ‖Atilde - Aexact‖ * ‖Bexact‖ +
          ‖Atilde - Aexact‖ * ‖Btilde - Bexact‖ := by
    simpa [add_sub_cancel Aexact Atilde, add_sub_cancel Bexact Btilde] using
      Matrix.frobenius_mul_perturbation_le Aexact (Atilde - Aexact) Bexact (Btilde - Bexact)
  have htri :
      ‖Gout - Aexact * Bexact‖ ≤
        ‖Gout - Atilde * Btilde‖ + ‖Atilde * Btilde - Aexact * Bexact‖ := by
    rw [show Gout - Aexact * Bexact = (Gout - Atilde * Btilde) + (Atilde * Btilde - Aexact * Bexact)
        by abel]
    exact norm_add_le _ _
  linarith

end LiftedFrobenius

/-- Concrete non-vacuity and branching witness for the GEMM data-perturbation safeguard:
on a constant `2 × 2` stochastic matrix `A = ofFun 3 1`, `ρ_{(0,0)}(A) = 0 < 2 ^ (-52)` triggers
perturbation with nonzero error bounded by `machineEps 53 * (1 + 2 ^ (-52)) + 2 ^ (-52)`, whereas
on a separated tensor `C` with entries `1, 2, 3` at `(0, 0)`, `ρ_{(0,0)}(C) = 1 / 2 ≥ 2 ^ (-52)`
leaves `(0, 0)` unchanged. -/
theorem gemmSafeguard_witness :
    let A : StochasticTensor 3 (Fin 2 × Fin 2) :=
      StochasticTensor.ofFun 3 fun rc ↦ if rc.1 = rc.2 then (1 : ℝ) else 0
    let C : StochasticTensor 3 (Fin 2 × Fin 2) :=
      ⟨fun i rc ↦ if rc = (0, 0) then ((i : ℕ) : ℝ) + 1 else 0⟩
    let η : ℝ := (2 : ℝ) ^ (-52 : ℤ)
    let ε : ℝ := 1 / 100
    let ξ : Fin 3 → Fin 2 × Fin 2 → ℝ := fun _ _ ↦ 1
    let dir : Fin 3 → Fin 2 × Fin 2 → Bool := fun _ _ ↦ true
    gemmSampleSeparation A (0, 0) ε = 0 ∧
      gemmSampleSeparation A (0, 0) ε < η ∧
      0 < |gemmPerturbEntry 53 dir η ε ξ A 0 (0, 0) - A.samples 0 (0, 0)| ∧
      |gemmPerturbEntry 53 dir η ε ξ A 0 (0, 0) - A.samples 0 (0, 0)| ≤
        FloatingPoint.machineEps 53 * (|A.samples 0 (0, 0)| + η * gemmScaleDenom A (0, 0) ε) +
          η * gemmScaleDenom A (0, 0) ε ∧
      gemmSampleSeparation C (0, 0) ε = 1 / 2 ∧
      η ≤ gemmSampleSeparation C (0, 0) ε ∧
      gemmPerturbEntry 53 dir η ε ξ C 0 (0, 0) = C.samples 0 (0, 0) := by
  intro A C η ε ξ dir
  have hsepA : gemmSampleSeparation A (0, 0) ε = 0 := gemmSampleSeparation_ofFun 3 _ (0, 0) ε
  have hltA : gemmSampleSeparation A (0, 0) ε < η := by rw [hsepA]; norm_num [η]
  have hdenA : gemmScaleDenom A (0, 0) ε = 1 := by
    rw [gemmScaleDenom_eq_max_mean_abs]
    have hmean :
        ProbabilityTheory.finsetSampleMean Finset.univ (fun i : Fin 3 ↦ |A.samples i (0, 0)|) =
          1 := by
      simp [A, ProbabilityTheory.finsetSampleMean_apply]
    rw [hmean]; norm_num [ε]
  have hpertA : gemmPerturbEntry 53 dir η ε ξ A 0 (0, 0) = 1 + (2 : ℝ) ^ (-52 : ℤ) := by
    rw [gemmPerturbEntry_def, ite_eq_left_iff.mpr fun hge ↦ absurd hltA hge, hdenA]
    have hval : A.samples 0 (0, 0) + ξ 0 (0, 0) * η * 1 = 1 + (2 : ℝ) ^ (-52 : ℤ) := by
      simp [A, ξ, η]
    rw [hval]
    exact FloatingPoint.directedRound_binary64_one_add_machineEps true
  have hdiffA : 0 < |gemmPerturbEntry 53 dir η ε ξ A 0 (0, 0) - A.samples 0 (0, 0)| := by
    rw [hpertA]
    have ha0 : A.samples 0 (0, 0) = 1 := by simp [A]
    rw [ha0, add_sub_cancel_left, abs_of_pos (by positivity)]; positivity
  have hboundA := abs_gemmPerturbEntry_sub_le 53 dir (ε := ε) (by positivity : 0 ≤ η) ξ A 0
    (0, 0) (by simp [ξ])
  have hmeanC : C.repValue (0, 0) = 2 := by
    rw [StochasticTensor.repValue_def, NFloat.repValue_def, StochasticTensor.coord_def,
      ProbabilityTheory.finsetSampleMean_apply, Fin.sum_univ_three]
    simp only [C, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]; norm_num
  have hstdC : C.stdDev (0, 0) = 1 := by
    rw [StochasticTensor.stdDev_def, NFloat.stdDev_def, StochasticTensor.coord_def,
      sampleStdDev_def, ProbabilityTheory.besselSampleVariance_def,
      show ProbabilityTheory.finsetSampleMean Finset.univ (fun i : Fin 3 ↦ C.samples i (0, 0)) =
        C.repValue (0, 0) by
        rw [StochasticTensor.repValue_def, NFloat.repValue_def, StochasticTensor.coord_def],
      hmeanC, Fin.sum_univ_three]
    simp only [C, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]; norm_num
  have hdenC : gemmScaleDenom C (0, 0) ε = 2 := by
    rw [gemmScaleDenom_eq_max_mean_abs]
    have hmean_abs :
        ProbabilityTheory.finsetSampleMean Finset.univ (fun i : Fin 3 ↦ |C.samples i (0, 0)|) =
          2 := by
      rw [ProbabilityTheory.finsetSampleMean_apply, Fin.sum_univ_three]
      simp only [C, ↓reduceIte, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, zero_add,
        Nat.one_mod, Nat.cast_one, Nat.mod_succ, Nat.cast_ofNat, Finset.card_univ,
        Fintype.card_fin]
      norm_num
    rw [hmean_abs]; norm_num [ε]
  have hsepC : gemmSampleSeparation C (0, 0) ε = 1 / 2 := by
    rw [gemmSampleSeparation_def, hstdC, hdenC]
  have hleC : η ≤ gemmSampleSeparation C (0, 0) ε := by rw [hsepC]; norm_num [η]
  exact ⟨hsepA, hltA, hdiffA, hboundA, hsepC, hleC,
    gemmPerturbEntry_of_le 53 dir ξ C 0 hleC⟩

end GemmSafeguard

/-! ### 2. Forward Effect of GEMM Input Perturbation -/

section ForwardEffect

/-- Product condition factor `μ(A, B) = ‖A‖ * ‖B‖ / ‖A * B‖` for any normed multiplication
`A * B` (conventionally `0` when `‖A * B‖ = 0`). -/
noncomputable def gemmCond {α β γ : Type*} [Norm α] [Norm β] [Norm γ] [HMul α β γ]
    (A : α) (B : β) : ℝ :=
  ‖A‖ * ‖B‖ / ‖A * B‖

/-- Definitional expansion of `gemmCond`. -/
theorem gemmCond_def {α β γ : Type*} [Norm α] [Norm β] [Norm γ] [HMul α β γ]
    (A : α) (B : β) : gemmCond A B = ‖A‖ * ‖B‖ / ‖A * B‖ := by
  rfl

section NormedRingForward

/-- General submultiplicative absolute GEMM forward perturbation bound in any `NormedRing R`:
`‖(A + ΔA) * (B + ΔB) - A * B‖ ≤ ‖A‖ * ‖ΔB‖ + ‖ΔA‖ * ‖B‖ + ‖ΔA‖ * ‖ΔB‖`. -/
theorem gemm_forward_perturbation_le {R : Type*} [NormedRing R] (A ΔA B ΔB : R) :
    ‖(A + ΔA) * (B + ΔB) - A * B‖ ≤ ‖A‖ * ‖ΔB‖ + ‖ΔA‖ * ‖B‖ + ‖ΔA‖ * ‖ΔB‖ :=
  submultiplicative_mul_perturbation_le A ΔA B ΔB

/-- General submultiplicative relative GEMM forward perturbation bound in any `NormedRing R`:
if `A * B ≠ 0`, `‖ΔA‖ ≤ η * χA * ‖A‖`, and `‖ΔB‖ ≤ η * χB * ‖B‖`, then
`‖(A + ΔA) * (B + ΔB) - A * B‖ / ‖A * B‖ ≤ gemmCond A B * (η * (χA + χB + η * χA * χB))`. -/
theorem gemm_rel_perturbation_le {R : Type*} [NormedRing R] {A ΔA B ΔB : R} {η χA χB : ℝ}
    (hAB : A * B ≠ 0) (hA : ‖ΔA‖ ≤ η * χA * ‖A‖) (hB : ‖ΔB‖ ≤ η * χB * ‖B‖) :
    ‖(A + ΔA) * (B + ΔB) - A * B‖ / ‖A * B‖ ≤
      gemmCond A B * (η * (χA + χB + η * χA * χB)) := by
  rw [gemmCond_def]
  exact rel_mul_perturbation_le hAB hA hB

/-- In any `NormedRing R`, `1 ≤ gemmCond A B` whenever `A * B ≠ 0`. -/
theorem one_le_gemmCond {R : Type*} [NormedRing R] {A B : R} (hAB : A * B ≠ 0) :
    1 ≤ gemmCond A B := by
  rw [gemmCond_def, one_le_div (norm_pos_iff.mpr hAB)]
  exact norm_mul_le A B

end NormedRingForward

section L2OpNormForward

open scoped Matrix.Norms.L2Operator

variable {l m n 𝕜 : Type*} [RCLike 𝕜] [Fintype l] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n]

/-- Rectangular `ℓ₂` operator-norm forward perturbation bound for matrix multiplication `A * B`:
`‖(A + ΔA) * (B + ΔB) - A * B‖ ≤ ‖A‖ * ‖ΔB‖ + ‖ΔA‖ * ‖B‖ + ‖ΔA‖ * ‖ΔB‖`. -/
theorem gemm_l2_opNorm_perturbation_le (A ΔA : Matrix l m 𝕜) (B ΔB : Matrix m n 𝕜) :
    ‖(A + ΔA) * (B + ΔB) - A * B‖ ≤ ‖A‖ * ‖ΔB‖ + ‖ΔA‖ * ‖B‖ + ‖ΔA‖ * ‖ΔB‖ :=
  Matrix.l2_opNorm_mul_perturbation_le A ΔA B ΔB

/-- Rectangular `ℓ₂` operator-norm relative forward perturbation bound for matrix multiplication:
when `A * B ≠ 0`, `‖ΔA‖ ≤ η * χA * ‖A‖`, and `‖ΔB‖ ≤ η * χB * ‖B‖`,
`‖(A + ΔA) * (B + ΔB) - A * B‖ / ‖A * B‖ ≤ gemmCond A B * (η * (χA + χB + η * χA * χB))`. -/
theorem gemm_l2_opNorm_rel_perturbation_le {A ΔA : Matrix l m 𝕜} {B ΔB : Matrix m n 𝕜}
    {η χA χB : ℝ} (hAB : A * B ≠ 0) (hA : ‖ΔA‖ ≤ η * χA * ‖A‖) (hB : ‖ΔB‖ ≤ η * χB * ‖B‖) :
    ‖(A + ΔA) * (B + ΔB) - A * B‖ / ‖A * B‖ ≤
      gemmCond A B * (η * (χA + χB + η * χA * χB)) := by
  rw [gemmCond_def]
  exact Matrix.l2_opNorm_rel_mul_perturbation_le hAB hA hB

/-- Under `Matrix.Norms.L2Operator`, `1 ≤ gemmCond A B` for every nonzero matrix product. -/
theorem one_le_gemmCond_l2_opNorm {A : Matrix l m 𝕜} {B : Matrix m n 𝕜} (hAB : A * B ≠ 0) :
    1 ≤ gemmCond A B := by
  rw [gemmCond_def, one_le_div (norm_pos_iff.mpr hAB)]
  exact Matrix.l2_opNorm_mul A B

end L2OpNormForward

section FrobeniusForward

open scoped Matrix.Norms.Frobenius

variable {l m n 𝕜 : Type*} [RCLike 𝕜] [Fintype l] [Fintype m] [Fintype n]

/-- Rectangular Frobenius-norm forward perturbation bound for matrix multiplication `A * B`:
`‖(A + ΔA) * (B + ΔB) - A * B‖ ≤ ‖A‖ * ‖ΔB‖ + ‖ΔA‖ * ‖B‖ + ‖ΔA‖ * ‖ΔB‖`. -/
theorem gemm_frobenius_perturbation_le (A ΔA : Matrix l m 𝕜) (B ΔB : Matrix m n 𝕜) :
    ‖(A + ΔA) * (B + ΔB) - A * B‖ ≤ ‖A‖ * ‖ΔB‖ + ‖ΔA‖ * ‖B‖ + ‖ΔA‖ * ‖ΔB‖ :=
  Matrix.frobenius_mul_perturbation_le A ΔA B ΔB

/-- Rectangular Frobenius-norm relative forward perturbation bound for matrix multiplication:
when `A * B ≠ 0`, `‖ΔA‖ ≤ η * χA * ‖A‖`, and `‖ΔB‖ ≤ η * χB * ‖B‖`,
`‖(A + ΔA) * (B + ΔB) - A * B‖ / ‖A * B‖ ≤ gemmCond A B * (η * (χA + χB + η * χA * χB))`. -/
theorem gemm_frobenius_rel_perturbation_le {A ΔA : Matrix l m 𝕜} {B ΔB : Matrix m n 𝕜}
    {η χA χB : ℝ} (hAB : A * B ≠ 0) (hA : ‖ΔA‖ ≤ η * χA * ‖A‖) (hB : ‖ΔB‖ ≤ η * χB * ‖B‖) :
    ‖(A + ΔA) * (B + ΔB) - A * B‖ / ‖A * B‖ ≤
      gemmCond A B * (η * (χA + χB + η * χA * χB)) := by
  rw [gemmCond_def]
  exact Matrix.frobenius_rel_mul_perturbation_le hAB hA hB

/-- Under `Matrix.Norms.Frobenius`, `1 ≤ gemmCond A B` for every nonzero matrix product. -/
theorem one_le_gemmCond_frobenius {A : Matrix l m 𝕜} {B : Matrix m n 𝕜} (hAB : A * B ≠ 0) :
    1 ≤ gemmCond A B := by
  rw [gemmCond_def, one_le_div (norm_pos_iff.mpr hAB)]
  exact Matrix.frobenius_norm_mul A B

/-- Non-vacuity witness for ill-conditioned / cancellation-dominated rectangular GEMM under the
Frobenius norm: `A = ![![1, 1], ![1, 1 + 1 / 10]]` and `B = ![![1], ![-1]]` satisfy `A * B ≠ 0`,
`10 < gemmCond A B`, and a nontrivial relative perturbation bound with `η = 1 / 100`. -/
theorem gemm_ill_conditioned_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1 + 1 / 10]]
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-1]]
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![1, -1]]
    let ΔA : Matrix (Fin 2) (Fin 2) ℝ := (1 / 100 : ℝ) • M
    let ΔB : Matrix (Fin 2) (Fin 1) ℝ := (1 / 100 : ℝ) • B
    A * B ≠ 0 ∧ 10 < gemmCond A B ∧
      ‖ΔA‖ ≤ (1 / 100 : ℝ) * 1 * ‖A‖ ∧
      ‖ΔB‖ ≤ (1 / 100 : ℝ) * 1 * ‖B‖ ∧
      0 < ‖(A + ΔA) * (B + ΔB) - A * B‖ / ‖A * B‖ ∧
      ‖(A + ΔA) * (B + ΔB) - A * B‖ / ‖A * B‖ ≤
        gemmCond A B * ((1 / 100 : ℝ) * (1 + 1 + (1 / 100 : ℝ) * 1 * 1)) := by
  intro A B M ΔA ΔB
  have hAB_eq : A * B = Matrix.of ![![0], ![-1 / 10]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hAB_ne : A * B ≠ 0 := by
    rw [hAB_eq]; intro h0; have h10 := congr_fun (congr_fun h0 1) 0; simp at h10
  have hnormAB : ‖A * B‖ = 1 / 10 := by
    rw [hAB_eq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp only [Real.rpow_two, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
    norm_num
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hnormB : ‖B‖ = Real.sqrt 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp only [B, Real.rpow_two, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
    norm_num
  have hnormA_sq : ‖A‖ ^ 2 = 421 / 100 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    simp only [A, Real.rpow_two, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs]
    norm_num
  have hnormA_gt : 2 < ‖A‖ := by
    refine (sq_lt_sq₀ (by norm_num) (norm_nonneg A)).mp ?_
    rw [hnormA_sq]; norm_num
  have hsqrt2_gt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hcond_gt : 10 < gemmCond A B := by
    rw [gemmCond_def, hnormAB, hnormB, lt_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 10)]
    linarith [mul_lt_mul' hnormA_gt.le hsqrt2_gt (by positivity) (by positivity)]
  have hΔA : ‖ΔA‖ ≤ (1 / 100 : ℝ) * 1 * ‖A‖ := by
    have hnormM : ‖M‖ ^ 2 = 4 := by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
      simp only [M, Real.rpow_two, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs]
      norm_num
    have hnormM_eq : ‖M‖ = 2 :=
      (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by linarith)
    have hΔA_eq : ‖ΔA‖ = (1 / 100 : ℝ) * 2 := by
      rw [show ΔA = (1 / 100 : ℝ) • M from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num), hnormM_eq]
    rw [hΔA_eq, mul_one]
    exact mul_le_mul_of_nonneg_left hnormA_gt.le (by norm_num)
  have hΔB : ‖ΔB‖ ≤ (1 / 100 : ℝ) * 1 * ‖B‖ := by simp [ΔB, norm_smul]
  have hdiff_ne : (A + ΔA) * (B + ΔB) - A * B ≠ 0 := by
    have h00 : ((A + ΔA) * (B + ΔB) - A * B) 0 0 = 202 / 10000 := by
      simp [A, B, M, ΔA, ΔB]; norm_num
    intro h0; rw [h0, Matrix.zero_apply] at h00; norm_num at h00
  exact ⟨hAB_ne, hcond_gt, hΔA, hΔB,
    div_pos (norm_pos_iff.mpr hdiff_ne) (norm_pos_iff.mpr hAB_ne),
    gemm_frobenius_rel_perturbation_le hAB_ne hΔA hΔB⟩

end FrobeniusForward

end ForwardEffect

end Papers.arxiv_2607_25494
