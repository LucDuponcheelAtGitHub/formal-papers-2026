module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirza Karamehmedović, Faouzi Triki,
   "Accelerated Born series for high-frequency strong scattering by weakly non-radial media",
   arXiv:2610.23428, https://arxiv.org/abs/2610.23428. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Fredholm.CompactPerturbation

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Modified Born Series, Stopping Residual, and SOCP Preconditioner Minimax

This module formalizes the operator-theoretic modified Born series (MBS) framework, the
Riesz--Schauder spectral properties for compact scattering operators, the pre-computable relative
residual and stopping index, and the convex minimax / five-variable real second-order cone program
(SOCP) for selecting an optimal complex overrelaxation parameter under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_23428.mbsOperator`: the overrelaxed iteration operator
  `M_γ(T) = (1 - γ) I + γ T` on a complex normed space `E`.
* `Papers.arxiv_2610_23428.spectrum_mbsOperator`: affine spectral mapping theorem
  `spectrum ℂ (mbsOperator γ T) = (fun lam ↦ 1 - γ + γ * lam) '' spectrum ℂ T`.
* `Papers.arxiv_2610_23428.born_series_convergence`: classical Neumann/Born series invertibility,
  summability, and unique solution formula when `spectralRadius ℂ T < 1`.
* `Papers.arxiv_2610_23428.mbsPartialSum`, `Papers.arxiv_2610_23428.mbsSeries`,
  `Papers.arxiv_2610_23428.mbs_convergence`: truncated and infinite modified Born series and
  their convergence to the unique solution of `(I - T) u = ψ` when
  `spectralRadius ℂ (mbsOperator γ T) < 1`.
* `Papers.arxiv_2610_23428.exists_eigenvector_of_mem_spectrum_of_isCompactOperator`,
  `Papers.arxiv_2610_23428.zero_mem_spectrum_of_isCompactOperator`,
  `Papers.arxiv_2610_23428.isInvertible_id_sub_of_isCompactOperator`: Riesz--Schauder compact
  spectrum helpers and Fredholm alternative invertibility.
* `Papers.arxiv_2610_23428.exists_overrelaxation_of_spectrum_im_pos`: unconditional existence of
  a first-quadrant parameter `γ` (`0 < γ.re`, `0 < γ.im`) with
  `spectralRadius ℂ (mbsOperator γ T) < 1` whenever `spectrum ℂ T ⊆ {0} ∪ {z : ℂ | 0 < z.im}`,
  covering strong scattering (`spectralRadius ℂ T > 1`).
* `Papers.arxiv_2610_23428.relativeResidual`, `Papers.arxiv_2610_23428.stoppingIndex`:
  exact residual identity `M_γ^{N+1} ψ = -((I - T) u_N - ψ)`, relative residual convergence,
  minimal stopping index specification, `γ → 0` asymptotics, and bounded-`|γ|` constraints.
* `Papers.arxiv_2610_23428.contractionMetric`, `Papers.arxiv_2610_23428.admissibleBox`:
  convex minimax objective on estimated eigenvalues with omitted-tail radius `δ`, spectral-radius
  certification (exact and approximate-eigenvalue margin forms), existence of optimal parameters
  on the compact first-quadrant box, and strict contractivity under a cone separation condition.
* `Papers.arxiv_2610_23428.SOCPVars`, `Papers.arxiv_2610_23428.socpModeVec`,
  `Papers.arxiv_2610_23428.socpShiftVec`, `Papers.arxiv_2610_23428.socpParamVec`,
  `Papers.arxiv_2610_23428.IsSOCPFeasible`: five-variable real second-order cone program,
  Euclidean norm identities, convexity of the feasible set, slack elimination equivalence, and
  equivalence between SOCP epigraph minimization and minimax contraction-metric minimization.

## Source correspondence

* Section 1 (Section 1, lines 82--110, 146): overrelaxed Lippmann--Schwinger equation
  Eq. (4), modified Born series Eq. (3), classical Born series (`lines 103--106`),
  compact Fredholm solvability (`line 103`), and strong-scattering convergence (`line 107`).
* Section 3 (Section 3, lines 376--431): omitted-tail bound (`line 380`), minimax
  preconditioner problem Eq. (16), eigenvalue approximation error bound
  (`line 390`), first-quadrant box (`line 394`), five-variable real SOCP (`lines 396--415`), and
  relative residual / stopping index analysis Eq. (17) (`lines 418--431`).
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_23428

/-! ### Part 1: Born Series, Overrelaxed MBS Operator, and Riesz--Schauder Theory -/

section MBSOperator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The modified Born series (MBS) overrelaxed iteration operator `M_γ(T) = (1 - γ) I + γ T`
on a complex normed space `E`, parameterized by a complex relaxation scalar `γ : ℂ`. -/
def mbsOperator (γ : ℂ) (T : E →L[ℂ] E) : E →L[ℂ] E :=
  (1 - γ) • ContinuousLinearMap.id ℂ E + γ • T

theorem mbsOperator_def (γ : ℂ) (T : E →L[ℂ] E) :
    mbsOperator γ T = (1 - γ) • ContinuousLinearMap.id ℂ E + γ • T := by
  rfl

@[simp, grind =]
theorem mbsOperator_apply (γ : ℂ) (T : E →L[ℂ] E) (u : E) :
    mbsOperator γ T u = (1 - γ) • u + γ • T u := by
  rfl

@[simp, grind =]
theorem mbsOperator_zero (T : E →L[ℂ] E) : mbsOperator 0 T = ContinuousLinearMap.id ℂ E := by
  ext u; simp [mbsOperator]

@[simp, grind =]
theorem mbsOperator_one (T : E →L[ℂ] E) : mbsOperator 1 T = T := by
  ext u; simp [mbsOperator]

@[simp, grind =]
theorem mbsOperator_id (γ : ℂ) :
    mbsOperator γ (ContinuousLinearMap.id ℂ E) = ContinuousLinearMap.id ℂ E := by
  ext u; simp [mbsOperator, sub_smul]

/-- Fundamental overrelaxation identity `I - M_γ(T) = γ (I - T)`. -/
theorem id_sub_mbsOperator (γ : ℂ) (T : E →L[ℂ] E) :
    ContinuousLinearMap.id ℂ E - mbsOperator γ T = γ • (ContinuousLinearMap.id ℂ E - T) := by
  ext u
  simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply, mbsOperator_apply,
    FunLike.coe_smul, Pi.smul_apply, sub_smul, one_smul, smul_sub]
  abel

/-- Unital ring form `1 - M_γ(T) = γ • (1 - T)` in the Banach algebra `E →L[ℂ] E`. -/
theorem one_sub_mbsOperator (γ : ℂ) (T : E →L[ℂ] E) :
    (1 : E →L[ℂ] E) - mbsOperator γ T = γ • ((1 : E →L[ℂ] E) - T) :=
  id_sub_mbsOperator γ T

/-- For any nonzero relaxation parameter `γ ≠ 0`, the original equation `(I - T) u = ψ` is
equivalent to the preconditioned fixed-point equation `(I - M_γ(T)) u = γ • ψ`. -/
theorem sub_eq_iff_sub_mbsOperator_eq {γ : ℂ} (hγ : γ ≠ 0) (T : E →L[ℂ] E) (u ψ : E) :
    (ContinuousLinearMap.id ℂ E - T) u = ψ ↔
      (ContinuousLinearMap.id ℂ E - mbsOperator γ T) u = γ • ψ := by
  rw [id_sub_mbsOperator, FunLike.coe_smul, Pi.smul_apply, smul_right_inj hγ]

/-- Continuity of the overrelaxed operator `γ ↦ M_γ(T)` in the operator norm topology. -/
theorem continuous_mbsOperator (T : E →L[ℂ] E) : Continuous (fun γ : ℂ ↦ mbsOperator γ T) := by
  unfold mbsOperator; fun_prop

private theorem aeval_mbs_poly (γ : ℂ) (T : E →L[ℂ] E) :
    Polynomial.aeval T (Polynomial.C (1 - γ) + Polynomial.C γ * Polynomial.X) =
      mbsOperator γ T := by
  ext u; simp [mbsOperator, Algebra.algebraMap_eq_smul_one, sub_smul]

/-- Forward spectral inclusion: every `lam ∈ spectrum ℂ T` maps to `1 - γ + γ * lam` in
`spectrum ℂ (mbsOperator γ T)`. -/
theorem affine_mem_spectrum_mbsOperator (γ : ℂ) (T : E →L[ℂ] E) {lam : ℂ}
    (hlam : lam ∈ spectrum ℂ T) :
    1 - γ + γ * lam ∈ spectrum ℂ (mbsOperator γ T) := by
  let p : Polynomial ℂ := Polynomial.C (1 - γ) + Polynomial.C γ * Polynomial.X
  have heval : Polynomial.eval lam p = 1 - γ + γ * lam := by simp [p]
  rw [← aeval_mbs_poly γ T, ← heval]
  exact spectrum.subset_polynomial_aeval T p ⟨lam, hlam, rfl⟩

/-- On a nontrivial complex normed space, contractivity `spectralRadius ℂ (mbsOperator γ T) < 1`
forces the relaxation parameter `γ` to be nonzero. -/
theorem ne_zero_of_spectralRadius_mbsOperator_lt_one [Nontrivial E] {γ : ℂ} {T : E →L[ℂ] E}
    (hρ : spectralRadius ℂ (mbsOperator γ T) < 1) : γ ≠ 0 := by
  rintro rfl
  rw [mbsOperator_zero, ← ContinuousLinearMap.one_def, spectrum.spectralRadius_one] at hρ
  exact lt_irrefl _ hρ

/-- Truncated modified Born series `u_N = ∑_{n=0}^N M_γ(T)^n (γ • ψ)` up to order `N`. -/
def mbsPartialSum (γ : ℂ) (T : E →L[ℂ] E) (ψ : E) (N : ℕ) : E :=
  ∑ n ∈ Finset.range (N + 1), (mbsOperator γ T ^ n) (γ • ψ)

theorem mbsPartialSum_def (γ : ℂ) (T : E →L[ℂ] E) (ψ : E) (N : ℕ) :
    mbsPartialSum γ T ψ N = ∑ n ∈ Finset.range (N + 1), (mbsOperator γ T ^ n) (γ • ψ) := by rfl

@[simp, grind =]
theorem mbsPartialSum_zero (γ : ℂ) (T : E →L[ℂ] E) (ψ : E) : mbsPartialSum γ T ψ 0 = γ • ψ := by
  simp [mbsPartialSum]

theorem mbsPartialSum_succ (γ : ℂ) (T : E →L[ℂ] E) (ψ : E) (N : ℕ) :
    mbsPartialSum γ T ψ (N + 1) =
      mbsPartialSum γ T ψ N + (mbsOperator γ T ^ (N + 1)) (γ • ψ) :=
  Finset.sum_range_succ _ (N + 1)

@[simp, grind =]
theorem mbsPartialSum_zero_left (T : E →L[ℂ] E) (ψ : E) (N : ℕ) : mbsPartialSum 0 T ψ N = 0 := by
  simp [mbsPartialSum]

@[simp, grind =]
theorem mbsPartialSum_zero_right (γ : ℂ) (T : E →L[ℂ] E) (N : ℕ) : mbsPartialSum γ T 0 N = 0 := by
  simp [mbsPartialSum]

/-- Infinite modified Born series `u = ∑'_{n=0}^∞ M_γ(T)^n (γ • ψ)`. -/
def mbsSeries (γ : ℂ) (T : E →L[ℂ] E) (ψ : E) : E :=
  ∑' n : ℕ, (mbsOperator γ T ^ n) (γ • ψ)

theorem mbsSeries_def (γ : ℂ) (T : E →L[ℂ] E) (ψ : E) :
    mbsSeries γ T ψ = ∑' n : ℕ, (mbsOperator γ T ^ n) (γ • ψ) := by rfl

@[simp, grind =]
theorem mbsSeries_zero_left (T : E →L[ℂ] E) (ψ : E) : mbsSeries 0 T ψ = 0 := by simp [mbsSeries]

@[simp, grind =]
theorem mbsSeries_zero_right (γ : ℂ) (T : E →L[ℂ] E) : mbsSeries γ T 0 = 0 := by simp [mbsSeries]

end MBSOperator

section CompleteBanach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Spectral mapping theorem for the overrelaxed operator `M_γ(T)`: on a complex Banach
space `E`, the spectrum of `mbsOperator γ T` is the affine image `(λ ↦ 1 - γ + γ λ)` of
`spectrum ℂ T`. -/
theorem spectrum_mbsOperator (γ : ℂ) (T : E →L[ℂ] E) :
    spectrum ℂ (mbsOperator γ T) = (fun lam : ℂ ↦ 1 - γ + γ * lam) '' spectrum ℂ T := by
  let p : Polynomial ℂ := Polynomial.C (1 - γ) + Polynomial.C γ * Polynomial.X
  rw [← aeval_mbs_poly γ T, spectrum.map_polynomial_aeval T p]
  ext μ; simp [p]

/-- Gelfand-radius characterization of `spectralRadius ℂ T < 1`: the operator geometric series
`∑' n, T ^ n` is norm-summable in `E →L[ℂ] E`. -/
private theorem summable_pow_of_spectralRadius_lt_one {T : E →L[ℂ] E}
    (hT : spectralRadius ℂ T < 1) :
    Summable (fun n : ℕ ↦ T ^ n) := by
  have hg : gelfandRadius T < 1 := by
    rw [spectrum.spectralRadius_eq_gelfandRadius] at hT
    exact ENNReal.ofReal_lt_one.mp hT
  have h0 : 0 ≤ gelfandRadius T := gelfandRadius_nonneg T
  have hr_gt : gelfandRadius T < (gelfandRadius T + 1) / 2 := by linarith
  have hr_pos : 0 ≤ (gelfandRadius T + 1) / 2 := by linarith
  have hr_lt : (gelfandRadius T + 1) / 2 < 1 := by linarith
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt T hr_gt
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one hr_pos hr_lt).mul_left C) hC

/-- When `spectralRadius ℂ T < 1`, the Neumann series `S = ∑' n, T ^ n` is the two-sided inverse
of `I - T` in `E →L[ℂ] E`. -/
private theorem mul_tsum_pow_eq_one_of_spectralRadius_lt_one {T : E →L[ℂ] E}
    (hT : spectralRadius ℂ T < 1) :
    ((1 : E →L[ℂ] E) - T) * (∑' n : ℕ, T ^ n) = 1 ∧
      (∑' n : ℕ, T ^ n) * ((1 : E →L[ℂ] E) - T) = 1 := by
  have hS := summable_pow_of_spectralRadius_lt_one hT
  have hleft : (∑' n : ℕ, T ^ (n + 1)) = T * ∑' n : ℕ, T ^ n := by
    simpa only [pow_succ'] using hS.tsum_mul_left T
  have hright : (∑' n : ℕ, T ^ (n + 1)) = (∑' n : ℕ, T ^ n) * T := by
    simpa only [pow_succ] using hS.tsum_mul_right T
  have hsplit : (∑' n : ℕ, T ^ n) = 1 + ∑' n : ℕ, T ^ (n + 1) := by
    simpa only [pow_zero] using hS.tsum_eq_zero_add
  exact ⟨by rw [sub_mul, one_mul, ← hleft, hsplit, add_sub_cancel_right],
    by rw [mul_sub, mul_one, ← hright, hsplit, add_sub_cancel_right]⟩

/-- If `spectralRadius ℂ T < 1`, then `I - T` is a unit in `E →L[ℂ] E`. -/
theorem isUnit_id_sub_of_spectralRadius_lt_one {T : E →L[ℂ] E}
    (hT : spectralRadius ℂ T < 1) :
    IsUnit (ContinuousLinearMap.id ℂ E - T) := by
  obtain ⟨hl, hr⟩ := mul_tsum_pow_eq_one_of_spectralRadius_lt_one hT
  exact isUnit_iff_exists.mpr ⟨∑' n : ℕ, T ^ n, hl, hr⟩

/-- If `spectralRadius ℂ T < 1`, the vector Born series `∑' n, (T ^ n) ψ` is summable for every
right-hand side `ψ : E`. -/
theorem summable_pow_apply_of_spectralRadius_lt_one {T : E →L[ℂ] E}
    (hT : spectralRadius ℂ T < 1) (ψ : E) :
    Summable (fun n : ℕ ↦ (T ^ n) ψ) := by
  have hS := summable_pow_of_spectralRadius_lt_one hT
  exact ((ContinuousLinearMap.apply ℂ E ψ).hasSum hS.hasSum).summable

/-- Classical Born series theorem under standard Lean axioms: when `spectralRadius ℂ T < 1`,
`I - T` is invertible, `n ↦ (T ^ n) ψ` is summable, `∑' n, (T ^ n) ψ` solves `(I - T) u = ψ`, and
it is the unique solution in `E`. -/
theorem born_series_convergence {T : E →L[ℂ] E} (hT : spectralRadius ℂ T < 1) (ψ : E) :
    IsUnit (ContinuousLinearMap.id ℂ E - T) ∧
      Summable (fun n : ℕ ↦ (T ^ n) ψ) ∧
      (ContinuousLinearMap.id ℂ E - T) (∑' n : ℕ, (T ^ n) ψ) = ψ ∧
      ∀ u : E, (ContinuousLinearMap.id ℂ E - T) u = ψ ↔ u = ∑' n : ℕ, (T ^ n) ψ := by
  have hS := summable_pow_of_spectralRadius_lt_one hT
  obtain ⟨hl, hr⟩ := mul_tsum_pow_eq_one_of_spectralRadius_lt_one hT
  have heval : HasSum (fun n : ℕ ↦ (T ^ n) ψ) ((∑' n : ℕ, T ^ n) ψ) :=
    (ContinuousLinearMap.apply ℂ E ψ).hasSum hS.hasSum
  have htsum : (∑' n : ℕ, (T ^ n) ψ) = (∑' n : ℕ, T ^ n) ψ := heval.tsum_eq
  have hsol : (ContinuousLinearMap.id ℂ E - T) (∑' n : ℕ, (T ^ n) ψ) = ψ := by
    rw [htsum]
    change (((1 : E →L[ℂ] E) - T) * ∑' n : ℕ, T ^ n) ψ = ψ
    rw [hl, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  refine ⟨isUnit_id_sub_of_spectralRadius_lt_one hT, heval.summable, hsol,
    fun u ↦ ⟨fun hu ↦ ?_, fun hu ↦ hu ▸ hsol⟩⟩
  rw [htsum, ← hu]
  change u = ((∑' n : ℕ, T ^ n) * ((1 : E →L[ℂ] E) - T)) u
  rw [hr, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]

/-- Modified Born series convergence theorem under standard Lean axioms: on a nontrivial complex
Banach space `E`, if `spectralRadius ℂ (mbsOperator γ T) < 1`, then `γ ≠ 0`, `I - T` is a unit,
the modified Born terms are summable, the partial sums `mbsPartialSum γ T ψ` converge to
`mbsSeries γ T ψ`, and `mbsSeries γ T ψ` is the unique solution of `(I - T) u = ψ`. -/
theorem mbs_convergence [Nontrivial E] {γ : ℂ} {T : E →L[ℂ] E}
    (hρ : spectralRadius ℂ (mbsOperator γ T) < 1) (ψ : E) :
    γ ≠ 0 ∧
      IsUnit (ContinuousLinearMap.id ℂ E - T) ∧
      Summable (fun n : ℕ ↦ (mbsOperator γ T ^ n) (γ • ψ)) ∧
      Tendsto (mbsPartialSum γ T ψ) atTop (𝓝 (mbsSeries γ T ψ)) ∧
      ∀ u : E, (ContinuousLinearMap.id ℂ E - T) u = ψ ↔ u = mbsSeries γ T ψ := by
  have hγ : γ ≠ 0 := ne_zero_of_spectralRadius_mbsOperator_lt_one hρ
  obtain ⟨hUnitM, hSum, _, hUniqM⟩ := born_series_convergence hρ (γ • ψ)
  have hUnitT : IsUnit (ContinuousLinearMap.id ℂ E - T) := by
    obtain ⟨v, hv⟩ := hUnitM
    refine isUnit_iff_exists.mpr ⟨γ • (↑v⁻¹ : E →L[ℂ] E), ?_, ?_⟩
    · rw [Algebra.mul_smul_comm, ← Algebra.smul_mul_assoc, ← id_sub_mbsOperator, ← hv,
        Units.mul_inv]
    · rw [Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm, ← id_sub_mbsOperator, ← hv,
        Units.inv_mul]
  have hTendsto : Tendsto (mbsPartialSum γ T ψ) atTop (𝓝 (mbsSeries γ T ψ)) :=
    hSum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine ⟨hγ, hUnitT, hSum, hTendsto, fun u ↦ ?_⟩
  rw [sub_eq_iff_sub_mbsOperator_eq hγ, hUniqM u, mbsSeries_def]

/-! #### Riesz--Schauder Compact Spectrum Helpers and Fredholm Alternative -/

/-- Riesz--Schauder nonzero spectral value characterization: every nonzero spectral point
`lam ∈ spectrum ℂ T` of a compact operator `T` on a complex Banach space is an eigenvalue with a
nonzero eigenvector `φ`. -/
theorem exists_eigenvector_of_mem_spectrum_of_isCompactOperator {T : E →L[ℂ] E}
    (hT : IsCompactOperator T) {lam : ℂ} (hlam : lam ∈ spectrum ℂ T) (hlam0 : lam ≠ 0) :
    ∃ φ : E, φ ≠ 0 ∧ T φ = lam • φ := by
  have heig : Module.End.HasEigenvalue (T : Module.End ℂ E) lam :=
    (hT.hasEigenvalue_iff_mem_spectrum hlam0).mpr hlam
  obtain ⟨φ, hφ⟩ := heig.exists_hasEigenvector
  exact ⟨φ, hφ.right, hφ.apply_eq_smul⟩

omit [CompleteSpace E] in
/-- On an infinite-dimensional complex normed space, `0` always belongs to the spectrum of any
compact operator `T : E →L[ℂ] E`. -/
theorem zero_mem_spectrum_of_isCompactOperator {T : E →L[ℂ] E}
    (hinf : ¬ FiniteDimensional ℂ E) (hT : IsCompactOperator T) :
    (0 : ℂ) ∈ spectrum ℂ T := by
  by_contra h0
  rw [spectrum.mem_iff, not_not, map_zero, zero_sub, IsUnit.neg_iff] at h0
  obtain ⟨u, hu⟩ := h0
  have hid_eq : ((↑u⁻¹ : E →L[ℂ] E) ∘ T : E → E) = id := by
    have hclm : (↑u⁻¹ : E →L[ℂ] E).comp T = ContinuousLinearMap.id ℂ E := by
      rw [← ContinuousLinearMap.mul_def, ← hu, Units.inv_mul, ContinuousLinearMap.one_def]
    exact congrArg DFunLike.coe hclm
  have hcomp : IsCompactOperator (id : E → E) := hid_eq ▸ hT.clm_comp (↑u⁻¹ : E →L[ℂ] E)
  exact hinf (FiniteDimensional.of_isCompactOperator_id (𝕜 := ℂ) hcomp)

/-- Fredholm alternative invertibility for compact perturbations of the identity: if `T` is compact
and `1` is not an eigenvalue of `T`, then `I - T` is a Fredholm operator of index `0` and has a
bounded two-sided inverse (`IsInvertible`). -/
theorem isInvertible_id_sub_of_isCompactOperator {T : E →L[ℂ] E}
    (hT : IsCompactOperator T) (hinj : ∀ φ : E, φ ≠ 0 → T φ ≠ φ) :
    (ContinuousLinearMap.id ℂ E - T).IsInvertible := by
  have hFred : ContinuousLinearMap.IsFredholm (1 - T : E →L[ℂ] E) :=
    TauCeti.isFredholm_one_sub hT
  have hIdx : ContinuousLinearMap.index (1 - T : E →L[ℂ] E) = 0 :=
    ContinuousLinearMap.index_one_sub_eq_zero hT
  have hInjMap : Function.Injective (1 - T : E →L[ℂ] E) := by
    intro x y hxy
    by_contra hne
    have hdiff : x - y ≠ 0 := sub_ne_zero.mpr hne
    have hzero : (1 - T : E →L[ℂ] E) (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hsub : x - y - T (x - y) = 0 := by simpa using hzero
    exact hinj (x - y) hdiff (sub_eq_zero.mp hsub).symm
  exact hFred.isInvertible_of_injective_of_index_eq_zero hInjMap hIdx

/-! #### Strong-Scattering Upper-Half-Plane Overrelaxation Existence -/

/-- Algebraic norm-square identity `‖1 - t • w‖ ^ 2 = 1 - 2 * t * w.re + t ^ 2 * ‖w‖ ^ 2` for real
scalars `t` and complex numbers `w`. -/
private theorem norm_sq_one_sub_real_smul (t : ℝ) (w : ℂ) :
    ‖(1 : ℂ) - (t : ℂ) * w‖ ^ 2 = 1 - 2 * t * w.re + t ^ 2 * ‖w‖ ^ 2 := by
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hsq, hsq]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im, add_zero, zero_sub]
  ring

/-- Strong-scattering overrelaxation existence theorem under standard Lean axioms: for any
bounded linear operator `T : E →L[ℂ] E` on a complex Banach space whose spectrum satisfies
`∀ lam ∈ spectrum ℂ T, lam = 0 ∨ 0 < lam.im`, there exists a first-quadrant relaxation parameter
`γ : ℂ` (`0 < γ.re` and `0 < γ.im`) such that `spectralRadius ℂ (mbsOperator γ T) < 1`, regardless
of the magnitude of `spectralRadius ℂ T`. -/
theorem exists_overrelaxation_of_spectrum_im_pos {T : E →L[ℂ] E}
    (hspec : ∀ lam ∈ spectrum ℂ T, lam = 0 ∨ 0 < lam.im) :
    ∃ γ : ℂ, 0 < γ.re ∧ 0 < γ.im ∧ spectralRadius ℂ (mbsOperator γ T) < 1 := by
  by_cases hE : Nontrivial E
  · let R : ℝ := ‖T‖ + 1
    have hR_pos : 0 < R := by positivity
    have hnorm_le : ∀ lam ∈ spectrum ℂ T, ‖lam‖ ≤ ‖T‖ := fun _ hlam ↦
      spectrum.norm_le_norm_of_mem hlam
    let K : Set ℂ := spectrum ℂ T ∩ {z : ℂ | (1 / 2 : ℝ) ≤ ‖z‖}
    have hK_compact : IsCompact K :=
      (spectrum.isCompact T).inter_right (isClosed_le continuous_const continuous_norm)
    obtain ⟨M, hM_pos, hcone⟩ : ∃ M : ℝ, 0 < M ∧
        ∀ lam ∈ spectrum ℂ T, (1 / 2 : ℝ) ≤ (1 - lam.re) + M * lam.im := by
      by_cases hKne : K.Nonempty
      · obtain ⟨z₀, hz₀K, hz₀min⟩ :=
          hK_compact.exists_isMinOn hKne Complex.continuous_im.continuousOn
        have hz₀_ne : z₀ ≠ 0 := by
          intro h0
          have hle : (1 / 2 : ℝ) ≤ ‖z₀‖ := hz₀K.2
          rw [h0, norm_zero] at hle; linarith
        have hymin : 0 < z₀.im := (hspec z₀ hz₀K.1).resolve_left hz₀_ne
        refine ⟨R / z₀.im, div_pos hR_pos hymin, fun lam hlam ↦ ?_⟩
        by_cases hhalf : (1 / 2 : ℝ) ≤ ‖lam‖
        · have h_im_ge : z₀.im ≤ lam.im := hz₀min ⟨hlam, hhalf⟩
          have h_re_le : lam.re ≤ ‖T‖ := (Complex.re_le_norm lam).trans (hnorm_le lam hlam)
          have hmul : R ≤ R / z₀.im * lam.im := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hymin]
            exact mul_le_mul_of_nonneg_left h_im_ge hR_pos.le
          linarith
        · have h_im_nonneg : 0 ≤ lam.im := by
            rcases hspec lam hlam with rfl | hpos
            · simp
            · exact hpos.le
          have h_re_le : lam.re ≤ 1 / 2 := (Complex.re_le_norm lam).trans (le_of_not_ge hhalf)
          have hM_nonneg : 0 ≤ R / z₀.im := (div_pos hR_pos hymin).le
          nlinarith
      · rw [Set.not_nonempty_iff_eq_empty] at hKne
        refine ⟨1, one_pos, fun lam hlam ↦ ?_⟩
        have hhalf : ‖lam‖ < 1 / 2 := by
          by_contra hge
          have hmem : lam ∈ K := ⟨hlam, not_lt.mp hge⟩
          rw [hKne] at hmem; exact hmem
        have h_im_nonneg : 0 ≤ lam.im := by
          rcases hspec lam hlam with rfl | hpos
          · simp
          · exact hpos.le
        have h_re_le : lam.re ≤ 1 / 2 := (Complex.re_le_norm lam).trans hhalf.le
        linarith
    let B : ℝ := (1 + M) * (1 + R)
    have hB_ge : 1 ≤ B := by
      have : 1 ≤ 1 + M := by linarith
      have : 1 ≤ 1 + R := by linarith
      nlinarith
    have hB_pos : 0 < B := by positivity
    let t : ℝ := 1 / (2 * B ^ 2)
    have ht_pos : 0 < t := by positivity
    let γ : ℂ := (t : ℂ) * (1 + Complex.I * (M : ℂ))
    have hγ_re : 0 < γ.re := by simp [γ, ht_pos]
    have hγ_im : 0 < γ.im := by simp [γ, mul_pos ht_pos hM_pos]
    have hrad_lt : Real.sqrt (1 - 1 / (4 * B ^ 2)) < 1 := by
      rw [Real.sqrt_lt' one_pos]
      have : 0 < 1 / (4 * B ^ 2) := by positivity
      linarith
    let r : ℝ≥0 := ⟨(Real.sqrt (1 - 1 / (4 * B ^ 2)) + 1) / 2, by positivity⟩
    have hr_lt_one : (r : ℝ≥0∞) < 1 := by
      exact_mod_cast (show (r : ℝ) < 1 by change (Real.sqrt _ + 1) / 2 < 1; linarith)
    refine ⟨γ, hγ_re, hγ_im, (spectrum.spectralRadius_lt_of_forall_lt _ fun μ hμ ↦ ?_).trans
      hr_lt_one⟩
    rw [spectrum_mbsOperator] at hμ
    obtain ⟨lam, hlam, rfl⟩ := hμ
    let w : ℂ := (1 + Complex.I * (M : ℂ)) * (1 - lam)
    have hrew : (1 / 2 : ℝ) ≤ w.re := by
      have hre_eq : w.re = (1 - lam.re) + M * lam.im := by simp [w]
      rw [hre_eq]; exact hcone lam hlam
    have hnormw : ‖w‖ ≤ B := by
      have h1 : ‖(1 : ℂ) + Complex.I * (M : ℂ)‖ ≤ 1 + M :=
        (norm_add_le _ _).trans (by simp [abs_of_pos hM_pos])
      have h2 : ‖(1 : ℂ) - lam‖ ≤ 1 + R := by
        have hl : ‖lam‖ ≤ R := (hnorm_le lam hlam).trans (by simp [R])
        exact (norm_sub_le _ _).trans (by simpa using add_le_add_right hl 1)
      calc ‖w‖ = ‖(1 : ℂ) + Complex.I * (M : ℂ)‖ * ‖(1 : ℂ) - lam‖ := norm_mul _ _
        _ ≤ (1 + M) * (1 + R) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    have heq_μ : 1 - γ + γ * lam = (1 : ℂ) - (t : ℂ) * w := by simp only [γ, w]; ring
    have hsq_le : ‖1 - γ + γ * lam‖ ^ 2 ≤ 1 - 1 / (4 * B ^ 2) := by
      rw [heq_μ, norm_sq_one_sub_real_smul]
      have hw2 : ‖w‖ ^ 2 ≤ B ^ 2 := sq_le_sq.mpr (by rw [abs_norm, abs_of_pos hB_pos]; exact hnormw)
      have ht1 : -2 * t * w.re ≤ -t := by nlinarith
      have ht2 : t ^ 2 * ‖w‖ ^ 2 ≤ t ^ 2 * B ^ 2 := by nlinarith
      have htB : -t + t ^ 2 * B ^ 2 = -(1 / (4 * B ^ 2)) := by simp only [t]; field_simp; ring
      linarith
    have hnorm_le_sqrt : ‖1 - γ + γ * lam‖ ≤ Real.sqrt (1 - 1 / (4 * B ^ 2)) :=
      Real.le_sqrt_of_sq_le hsq_le
    exact_mod_cast (show ‖1 - γ + γ * lam‖ < (r : ℝ) by
      change ‖1 - γ + γ * lam‖ < (Real.sqrt _ + 1) / 2; linarith)
  · have hSub : Subsingleton E := not_nontrivial_iff_subsingleton.mp hE
    refine ⟨(1 + Complex.I) / 2, by norm_num, by norm_num, ?_⟩
    simp [spectrum.SpectralRadius.of_subsingleton]

/-- Non-vacuity and strong-scattering benchmark: for any scalar `μ : ℂ` with `0 < μ.im` and
`1 < ‖μ‖` on a nontrivial complex Banach space `E`, the operator `T = μ • id` is strongly
scattering (`1 < spectralRadius ℂ T`), yet there exists `γ` in the open first quadrant for which
`spectralRadius ℂ (mbsOperator γ T) < 1` and the modified Born series converges for all `ψ : E`. -/
theorem strong_scattering_scalar_benchmark [Nontrivial E] {μ : ℂ} (hμ_im : 0 < μ.im)
    (hμ_norm : 1 < ‖μ‖) :
    1 < spectralRadius ℂ (μ • ContinuousLinearMap.id ℂ E) ∧
      ∃ γ : ℂ, 0 < γ.re ∧ 0 < γ.im ∧
        spectralRadius ℂ (mbsOperator γ (μ • ContinuousLinearMap.id ℂ E)) < 1 := by
  let T : E →L[ℂ] E := μ • ContinuousLinearMap.id ℂ E
  have hspecT : spectrum ℂ T = {μ} := by
    let p : Polynomial ℂ := Polynomial.C μ
    have haeval : Polynomial.aeval (ContinuousLinearMap.id ℂ E) p = T := by
      simp [p, T, Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def]
    rw [← haeval, spectrum.map_polynomial_aeval _ p]
    have hne : (spectrum ℂ (ContinuousLinearMap.id ℂ E)).Nonempty := spectrum.nonempty _
    ext z; simp [p, hne]
  refine ⟨?_, exists_overrelaxation_of_spectrum_im_pos fun lam hlam ↦ ?_⟩
  · rw [spectralRadius_eq_of_unital, hspecT]
    simp only [iSup_singleton]; exact_mod_cast hμ_norm
  · rw [hspecT, Set.mem_singleton_iff] at hlam
    exact Or.inr (hlam ▸ hμ_im)

end CompleteBanach

/-! ### Part 2: Residual Identity, Relative Residual, and Stopping Index -/

section ResidualAndStopping

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Telescoping residual formula `(I - T) u_N = ψ - M_γ(T)^{N+1} ψ` for the `N`-th modified Born
partial sum `u_N = mbsPartialSum γ T ψ N`. -/
theorem id_sub_mbsPartialSum (γ : ℂ) (T : E →L[ℂ] E) (ψ : E) (N : ℕ) :
    (ContinuousLinearMap.id ℂ E - T) (mbsPartialSum γ T ψ N) =
      ψ - (mbsOperator γ T ^ (N + 1)) ψ := by
  induction N with
  | zero =>
    have h := DFunLike.congr_fun (id_sub_mbsOperator γ T) ψ
    rw [mbsPartialSum_zero, zero_add, pow_one, map_smul]
    simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply, FunLike.coe_smul,
      Pi.smul_apply] at h ⊢
    exact h.symm
  | succ N ih =>
    rw [mbsPartialSum_succ, map_add, ih]
    have h := DFunLike.congr_fun (id_sub_mbsOperator γ T) ((mbsOperator γ T ^ (N + 1)) ψ)
    have hstep : (ContinuousLinearMap.id ℂ E - T) ((mbsOperator γ T ^ (N + 1)) (γ • ψ)) =
        (mbsOperator γ T ^ (N + 1)) ψ - (mbsOperator γ T ^ (N + 2)) ψ := by
      rw [map_smul, map_smul]
      simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply, FunLike.coe_smul,
        Pi.smul_apply] at h ⊢
      have hpow : (mbsOperator γ T ^ (N + 2)) ψ =
          mbsOperator γ T ((mbsOperator γ T ^ (N + 1)) ψ) := by
        rw [show N + 2 = (N + 1) + 1 from rfl, pow_succ', ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply]
      rw [← h, hpow]
    rw [hstep]; abel

/-- Scaled residual identity `γ • (I - T) u_N = γ • (ψ - M_γ(T)^{N+1} ψ)`. -/
theorem smul_id_sub_mbsPartialSum (γ : ℂ) (T : E →L[ℂ] E) (ψ : E) (N : ℕ) :
    γ • (ContinuousLinearMap.id ℂ E - T) (mbsPartialSum γ T ψ N) =
      γ • (ψ - (mbsOperator γ T ^ (N + 1)) ψ) := by
  rw [id_sub_mbsPartialSum]

/-- Exact residual identity `M_γ(T)^{N+1} ψ = -((I - T) u_N - ψ)` identifying `(N + 1)`-fold
application of `mbsOperator γ T` with the negated Lippmann--Schwinger residual of `u_N`. -/
theorem mbsOperator_pow_succ_eq_neg_residual (γ : ℂ) (T : E →L[ℂ] E) (ψ : E) (N : ℕ) :
    (mbsOperator γ T ^ (N + 1)) ψ =
      -((ContinuousLinearMap.id ℂ E - T) (mbsPartialSum γ T ψ N) - ψ) := by
  rw [id_sub_mbsPartialSum]; abel

/-- Pre-computable relative residual `r(γ, N) = ‖M_γ(T)^{N+1} ψ‖ / ‖ψ‖` associated with the
truncated modified Born solution `mbsPartialSum γ T ψ N`. -/
def relativeResidual (γ : ℂ) (T : E →L[ℂ] E) (ψ : E) (N : ℕ) : ℝ :=
  ‖(mbsOperator γ T ^ (N + 1)) ψ‖ / ‖ψ‖

theorem relativeResidual_def (γ : ℂ) (T : E →L[ℂ] E) (ψ : E) (N : ℕ) :
    relativeResidual γ T ψ N = ‖(mbsOperator γ T ^ (N + 1)) ψ‖ / ‖ψ‖ := by rfl

@[simp, grind =]
theorem relativeResidual_zero_right (γ : ℂ) (T : E →L[ℂ] E) (N : ℕ) :
    relativeResidual γ T 0 N = 0 := by simp [relativeResidual]

@[simp, grind =]
theorem relativeResidual_zero_left (T : E →L[ℂ] E) {ψ : E} (hψ : ψ ≠ 0) (N : ℕ) :
    relativeResidual 0 T ψ N = 1 := by
  rw [relativeResidual, mbsOperator_zero, ← ContinuousLinearMap.one_def, one_pow,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, div_self (norm_ne_zero_iff.mpr hψ)]

theorem relativeResidual_nonneg (γ : ℂ) (T : E →L[ℂ] E) (ψ : E) (N : ℕ) :
    0 ≤ relativeResidual γ T ψ N :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Representation of `relativeResidual γ T ψ N` directly as the normalized residual norm
`‖(I - T) u_N - ψ‖ / ‖ψ‖` of the truncated MBS iterate `u_N`. -/
theorem relativeResidual_eq_norm_residual_div (γ : ℂ) (T : E →L[ℂ] E) (ψ : E) (N : ℕ) :
    relativeResidual γ T ψ N =
      ‖(ContinuousLinearMap.id ℂ E - T) (mbsPartialSum γ T ψ N) - ψ‖ / ‖ψ‖ := by
  rw [relativeResidual, mbsOperator_pow_succ_eq_neg_residual, norm_neg]

/-- The stopping index for the modified Born series at tolerance `ε`, defined as the smallest
iteration count `N : ℕ` satisfying `relativeResidual γ T ψ N < ε`. -/
def stoppingIndex (γ : ℂ) (T : E →L[ℂ] E) (ψ : E) (ε : ℝ) : ℕ :=
  sInf {N : ℕ | relativeResidual γ T ψ N < ε}

theorem stoppingIndex_def (γ : ℂ) (T : E →L[ℂ] E) (ψ : E) (ε : ℝ) :
    stoppingIndex γ T ψ ε = sInf {N : ℕ | relativeResidual γ T ψ N < ε} := by rfl

/-- Minimality upper bound: any `N` achieving `relativeResidual γ T ψ N < ε` bounds
`stoppingIndex γ T ψ ε` from above. -/
theorem stoppingIndex_le_of_lt {γ : ℂ} {T : E →L[ℂ] E} {ψ : E} {ε : ℝ} {N : ℕ}
    (hN : relativeResidual γ T ψ N < ε) :
    stoppingIndex γ T ψ ε ≤ N :=
  Nat.sInf_le hN

/-- Minimality lower bound: every iterate strictly prior to `stoppingIndex γ T ψ ε` has relative
residual at least `ε`. -/
theorem le_relativeResidual_of_lt_stoppingIndex {γ : ℂ} {T : E →L[ℂ] E} {ψ : E} {ε : ℝ} {n : ℕ}
    (hn : n < stoppingIndex γ T ψ ε) :
    ε ≤ relativeResidual γ T ψ n :=
  not_lt.mp (Nat.notMem_of_lt_sInf hn)

/-- Continuity of `γ ↦ relativeResidual γ T ψ N` for fixed `T`, `ψ`, and `N`. -/
theorem continuous_relativeResidual (T : E →L[ℂ] E) (ψ : E) (N : ℕ) :
    Continuous (fun γ : ℂ ↦ relativeResidual γ T ψ N) := by
  unfold relativeResidual
  have hpow : Continuous (fun γ : ℂ ↦ mbsOperator γ T ^ (N + 1)) :=
    (continuous_mbsOperator T).pow (N + 1)
  have heval : Continuous (fun γ : ℂ ↦ (mbsOperator γ T ^ (N + 1)) ψ) :=
    (ContinuousLinearMap.apply ℂ E ψ).continuous.comp hpow
  exact heval.norm.div_const ‖ψ‖

/-- Small-`|γ|` divergence of the stopping criterion: for any nonzero right-hand side `ψ ≠ 0`, any
tolerance `ε < 1`, and any iteration cap `N₀ : ℕ`, there is a neighborhood of `γ = 0` on which
`ε ≤ relativeResidual γ T ψ n` for all `n ≤ N₀` (no stopping index `≤ N₀` exists near `0`). -/
theorem eventually_le_relativeResidual_nhds_zero (T : E →L[ℂ] E) {ψ : E} (hψ : ψ ≠ 0)
    {ε : ℝ} (hε : ε < 1) (N₀ : ℕ) :
    ∀ᶠ γ : ℂ in 𝓝 0, ∀ n ≤ N₀, ε ≤ relativeResidual γ T ψ n := by
  induction N₀ with
  | zero =>
    have h0 : ε < relativeResidual 0 T ψ 0 := by rwa [relativeResidual_zero_left T hψ 0]
    have hopen : IsOpen {γ : ℂ | ε < relativeResidual γ T ψ 0} :=
      isOpen_lt continuous_const (continuous_relativeResidual T ψ 0)
    filter_upwards [hopen.mem_nhds h0] with γ hγ n hn
    obtain rfl : n = 0 := Nat.le_zero.mp hn
    exact hγ.le
  | succ N₀ ih =>
    have h0 : ε < relativeResidual 0 T ψ (N₀ + 1) := by
      rwa [relativeResidual_zero_left T hψ (N₀ + 1)]
    have hopen : IsOpen {γ : ℂ | ε < relativeResidual γ T ψ (N₀ + 1)} :=
      isOpen_lt continuous_const (continuous_relativeResidual T ψ (N₀ + 1))
    filter_upwards [ih, hopen.mem_nhds h0] with γ hγ1 hγ2 n hn
    rcases Nat.of_le_succ hn with hle | rfl
    · exact hγ1 n hle
    · exact hγ2.le

/-- Bounded-`|γ|` necessary condition for MBS convergence: for any `lam ∈ spectrum ℂ T` with
`lam ≠ 1`, contractivity `spectralRadius ℂ (mbsOperator γ T) < 1` forces
`0 < (γ * (1 - lam)).re` and `‖γ‖ < 2 / ‖1 - lam‖`. -/
theorem norm_lt_two_div_of_spectralRadius_mbsOperator_lt_one {γ : ℂ} {T : E →L[ℂ] E}
    {lam : ℂ} (hlam : lam ∈ spectrum ℂ T) (hne : lam ≠ 1)
    (hρ : spectralRadius ℂ (mbsOperator γ T) < 1) :
    0 < (γ * (1 - lam)).re ∧ ‖γ‖ < 2 / ‖1 - lam‖ := by
  have hmem : 1 - γ + γ * lam ∈ spectrum ℂ (mbsOperator γ T) :=
    affine_mem_spectrum_mbsOperator γ T hlam
  have hle : (‖1 - γ + γ * lam‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (mbsOperator γ T) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ (mbsOperator γ T)) ↦ (‖k‖₊ : ℝ≥0∞)) _ hmem
  have hnorm_lt : ‖1 - γ + γ * lam‖ < 1 := by exact_mod_cast hle.trans_lt hρ
  have heq : 1 - γ + γ * lam = 1 - γ * (1 - lam) := by ring
  rw [heq] at hnorm_lt
  have hpos_one_sub : 0 < ‖1 - lam‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  constructor
  · have hsq : ‖(1 : ℂ) - γ * (1 - lam)‖ ^ 2 < 1 := by
      nlinarith [norm_nonneg ((1 : ℂ) - γ * (1 - lam))]
    have hexp : ‖(1 : ℂ) - γ * (1 - lam)‖ ^ 2 =
        1 - 2 * (γ * (1 - lam)).re + ‖γ * (1 - lam)‖ ^ 2 := by
      simpa using norm_sq_one_sub_real_smul 1 (γ * (1 - lam))
    have hnonneg : 0 ≤ ‖γ * (1 - lam)‖ ^ 2 := sq_nonneg _
    linarith
  · have htri : ‖γ * (1 - lam)‖ - 1 ≤ ‖(1 : ℂ) - γ * (1 - lam)‖ := by
      have := norm_sub_norm_le (γ * (1 - lam)) 1
      rwa [norm_sub_rev, norm_one] at this
    rw [norm_mul] at htri
    rw [lt_div_iff₀ hpos_one_sub]; linarith

/-- Whenever `0 ∈ spectrum ℂ T` (in particular for any compact operator on an infinite-dimensional
complex Banach space), contractivity `spectralRadius ℂ (mbsOperator γ T) < 1` forces `0 < γ.re`
and `‖γ‖ < 2`. -/
theorem re_pos_and_norm_lt_two_of_zero_mem_spectrum {γ : ℂ} {T : E →L[ℂ] E}
    (h0 : (0 : ℂ) ∈ spectrum ℂ T) (hρ : spectralRadius ℂ (mbsOperator γ T) < 1) :
    0 < γ.re ∧ ‖γ‖ < 2 := by
  obtain ⟨hre, hnorm⟩ :=
    norm_lt_two_div_of_spectralRadius_mbsOperator_lt_one h0 zero_ne_one hρ
  exact ⟨by simpa using hre, by simpa using hnorm⟩

section CompleteStopping

variable [CompleteSpace E]

/-- When `spectralRadius ℂ (mbsOperator γ T) < 1`, the relative residual converges to `0` as
`N → ∞`. -/
theorem tendsto_relativeResidual_zero {γ : ℂ} {T : E →L[ℂ] E}
    (hρ : spectralRadius ℂ (mbsOperator γ T) < 1) (ψ : E) :
    Tendsto (relativeResidual γ T ψ) atTop (𝓝 0) := by
  have hS := summable_pow_apply_of_spectralRadius_lt_one hρ ψ
  have hzero : Tendsto (fun N : ℕ ↦ ‖(mbsOperator γ T ^ (N + 1)) ψ‖) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (hS.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)).norm
  have hdiv := hzero.div_const ‖ψ‖
  rw [zero_div] at hdiv
  exact hdiv

/-- When `spectralRadius ℂ (mbsOperator γ T) < 1`, for every tolerance `0 < ε` there exists an
iteration count `N : ℕ` with `relativeResidual γ T ψ N < ε`. -/
theorem exists_relativeResidual_lt {γ : ℂ} {T : E →L[ℂ] E}
    (hρ : spectralRadius ℂ (mbsOperator γ T) < 1) (ψ : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, relativeResidual γ T ψ N < ε :=
  ((tendsto_relativeResidual_zero hρ ψ).eventually (gt_mem_nhds hε)).exists

/-- Specification of `stoppingIndex`: when `spectralRadius ℂ (mbsOperator γ T) < 1` and `0 < ε`,
`stoppingIndex γ T ψ ε` satisfies the stopping criterion `< ε` and is minimal among all indices
doing so. -/
theorem stoppingIndex_spec {γ : ℂ} {T : E →L[ℂ] E}
    (hρ : spectralRadius ℂ (mbsOperator γ T) < 1) (ψ : E) {ε : ℝ} (hε : 0 < ε) :
    relativeResidual γ T ψ (stoppingIndex γ T ψ ε) < ε ∧
      ∀ n : ℕ, n < stoppingIndex γ T ψ ε → ε ≤ relativeResidual γ T ψ n := by
  have hne : {N : ℕ | relativeResidual γ T ψ N < ε}.Nonempty :=
    exists_relativeResidual_lt hρ ψ hε
  exact ⟨Nat.sInf_mem hne, fun _ hn ↦ le_relativeResidual_of_lt_stoppingIndex hn⟩

/-- Absolute residual bound at the stopping index: for `ψ ≠ 0`, `0 < ε`, and
`spectralRadius ℂ (mbsOperator γ T) < 1`, the iterate at `stoppingIndex γ T ψ ε` satisfies
`‖(I - T) u_{N(ε)} - ψ‖ < ε * ‖ψ‖`. -/
theorem norm_residual_stoppingIndex_lt {γ : ℂ} {T : E →L[ℂ] E}
    (hρ : spectralRadius ℂ (mbsOperator γ T) < 1) {ψ : E} (hψ : ψ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ‖(ContinuousLinearMap.id ℂ E - T)
        (mbsPartialSum γ T ψ (stoppingIndex γ T ψ ε)) - ψ‖ < ε * ‖ψ‖ := by
  have hlt := (stoppingIndex_spec hρ ψ hε).1
  rwa [relativeResidual_eq_norm_residual_div, div_lt_iff₀ (norm_pos_iff.mpr hψ)] at hlt

/-- Helper converting a real norm upper bound into an `ℝ≥0∞` bound on `↑‖z‖₊`. -/
private theorem coe_nnnorm_le_ofReal {z : ℂ} {b : ℝ} (hb : ‖z‖ ≤ b) :
    (‖z‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal b := by
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  exact ENNReal.ofReal_le_ofReal hb

/-- Small-`|γ|` asymptotic of the overrelaxed spectral radius: on a nontrivial complex Banach space,
`spectralRadius ℂ (mbsOperator γ T) → 1` as `γ → 0`. -/
theorem tendsto_spectralRadius_mbsOperator_nhds_zero [Nontrivial E] (T : E →L[ℂ] E) :
    Tendsto (fun γ : ℂ ↦ spectralRadius ℂ (mbsOperator γ T)) (𝓝 0) (𝓝 1) := by
  obtain ⟨lam₀, hlam₀⟩ := spectrum.nonempty T
  let R : ℝ := ‖T‖ + 1
  have hsub_le : ∀ lam ∈ spectrum ℂ T, ‖lam - 1‖ ≤ R := fun lam hlam ↦ by
    calc ‖lam - 1‖ ≤ ‖lam‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖lam‖ + 1 := by simp
      _ ≤ ‖T‖ + 1 := add_le_add_left (spectrum.norm_le_norm_of_mem hlam) 1
  have hlower : ∀ γ : ℂ,
      ENNReal.ofReal (1 - ‖γ‖ * R) ≤ spectralRadius ℂ (mbsOperator γ T) := by
    intro γ
    have hmem : 1 - γ + γ * lam₀ ∈ spectrum ℂ (mbsOperator γ T) :=
      affine_mem_spectrum_mbsOperator γ T hlam₀
    have hle_norm : 1 - ‖γ‖ * R ≤ ‖1 - γ + γ * lam₀‖ := by
      have h1 : ‖1 + γ * (lam₀ - 1)‖ ≥ 1 - ‖γ * (lam₀ - 1)‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-γ * (lam₀ - 1))
        simpa [sub_eq_add_neg] using this
      have h2 : ‖γ * (lam₀ - 1)‖ ≤ ‖γ‖ * R := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hsub_le lam₀ hlam₀) (norm_nonneg γ)
      have heq : 1 - γ + γ * lam₀ = 1 + γ * (lam₀ - 1) := by ring
      rw [heq]; linarith
    rw [spectralRadius_eq_of_unital]
    refine (ENNReal.ofReal_le_ofReal hle_norm).trans ?_
    rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ (mbsOperator γ T)) ↦ (‖k‖₊ : ℝ≥0∞)) _ hmem
  have hupper : ∀ γ : ℂ,
      spectralRadius ℂ (mbsOperator γ T) ≤ ENNReal.ofReal (1 + ‖γ‖ * R) := by
    intro γ
    rw [spectralRadius_eq_of_unital, spectrum_mbsOperator]
    refine iSup₂_le fun μ hμ ↦ ?_
    obtain ⟨lam, hlam, rfl⟩ := hμ
    have hle_norm : ‖1 - γ + γ * lam‖ ≤ 1 + ‖γ‖ * R := by
      have heq : 1 - γ + γ * lam = 1 + γ * (lam - 1) := by ring
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul]
      exact add_le_add_right
        (mul_le_mul_of_nonneg_left (hsub_le lam hlam) (norm_nonneg γ)) 1
    exact coe_nnnorm_le_ofReal hle_norm
  have hlim_low : Tendsto (fun γ : ℂ ↦ ENNReal.ofReal (1 - ‖γ‖ * R)) (𝓝 0) (𝓝 1) := by
    have hc : Continuous (fun γ : ℂ ↦ 1 - ‖γ‖ * R) := by fun_prop
    simpa [Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hc.tendsto 0)
  have hlim_high : Tendsto (fun γ : ℂ ↦ ENNReal.ofReal (1 + ‖γ‖ * R)) (𝓝 0) (𝓝 1) := by
    have hc : Continuous (fun γ : ℂ ↦ 1 + ‖γ‖ * R) := by fun_prop
    simpa [Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hc.tendsto 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_low hlim_high hlower hupper

end CompleteStopping

end ResidualAndStopping

/-! ### Part 3: Minimax Preconditioner Selection and Five-Variable Real SOCP -/

section MinimaxAndSOCP

/-- Omitted-tail bound: for any omitted spectral element `lam` satisfying `‖lam‖ ≤ δ`, the affine
mode multiplier satisfies `‖1 - γ + γ * lam‖ ≤ ‖1 - γ‖ + δ * ‖γ‖`. -/
theorem norm_one_sub_add_mul_le_of_norm_le {γ lam : ℂ} {δ : ℝ} (hlam : ‖lam‖ ≤ δ) :
    ‖1 - γ + γ * lam‖ ≤ ‖1 - γ‖ + δ * ‖γ‖ := by
  calc ‖1 - γ + γ * lam‖ ≤ ‖1 - γ‖ + ‖γ * lam‖ := norm_add_le _ _
    _ = ‖1 - γ‖ + ‖lam‖ * ‖γ‖ := by rw [norm_mul, mul_comm]
    _ ≤ ‖1 - γ‖ + δ * ‖γ‖ := add_le_add_right (mul_le_mul_of_nonneg_right hlam (norm_nonneg γ)) _

/-- Eigenvalue approximation error bound: if a true eigenvalue `lam` is approximated by `lamHat`,
then `‖1 - γ + γ * lam‖ ≤ ‖1 - γ + γ * lamHat‖ + ‖γ‖ * ‖lam - lamHat‖`. -/
theorem norm_one_sub_add_mul_le_approx (γ lam lamHat : ℂ) :
    ‖1 - γ + γ * lam‖ ≤ ‖1 - γ + γ * lamHat‖ + ‖γ‖ * ‖lam - lamHat‖ := by
  have heq : 1 - γ + γ * lam = (1 - γ + γ * lamHat) + γ * (lam - lamHat) := by ring
  rw [heq]; exact (norm_add_le _ _).trans (by rw [norm_mul])

/-- Worst-case contraction metric `ϱ(γ) = max_{lam ∈ Λhat} {‖1 + γ * lam - γ‖, ‖1 - γ‖ + δ * ‖γ‖}`
evaluating a candidate relaxation parameter `γ : ℂ` on a finite estimated spectrum `Λhat` with
omitted-tail radius `δ`. -/
def contractionMetric (Λhat : Finset ℂ) (δ : ℝ) (γ : ℂ) : ℝ :=
  Λhat.fold max (‖1 - γ‖ + δ * ‖γ‖) (fun lam ↦ ‖1 + γ * lam - γ‖)

theorem contractionMetric_def (Λhat : Finset ℂ) (δ : ℝ) (γ : ℂ) :
    contractionMetric Λhat δ γ =
      Λhat.fold max (‖1 - γ‖ + δ * ‖γ‖) (fun lam ↦ ‖1 + γ * lam - γ‖) := by
  rfl

@[simp, grind =]
theorem contractionMetric_empty (δ : ℝ) (γ : ℂ) :
    contractionMetric ∅ δ γ = ‖1 - γ‖ + δ * ‖γ‖ :=
  Finset.fold_empty

/-- Epigraph characterization of `contractionMetric`: `contractionMetric Λhat δ γ ≤ r` holds if
and only if both the omitted-tail bound and all discrete mode bounds are at most `r`. -/
@[simp, grind =]
theorem contractionMetric_le_iff {Λhat : Finset ℂ} {δ : ℝ} {γ : ℂ} {r : ℝ} :
    contractionMetric Λhat δ γ ≤ r ↔
      ‖1 - γ‖ + δ * ‖γ‖ ≤ r ∧ ∀ lam ∈ Λhat, ‖1 + γ * lam - γ‖ ≤ r :=
  Finset.fold_max_le r

/-- Strict epigraph characterization of `contractionMetric`. -/
theorem contractionMetric_lt_iff {Λhat : Finset ℂ} {δ : ℝ} {γ : ℂ} {r : ℝ} :
    contractionMetric Λhat δ γ < r ↔
      ‖1 - γ‖ + δ * ‖γ‖ < r ∧ ∀ lam ∈ Λhat, ‖1 + γ * lam - γ‖ < r :=
  Finset.fold_max_lt r

@[simp, grind =]
theorem contractionMetric_zero_param (Λhat : Finset ℂ) (δ : ℝ) :
    contractionMetric Λhat δ 0 = 1 := by
  apply le_antisymm
  · rw [contractionMetric_le_iff]
    exact ⟨by simp, fun _ _ ↦ by simp⟩
  · exact (by simp : (1 : ℝ) ≤ ‖(1 : ℂ) - 0‖ + δ * ‖(0 : ℂ)‖).trans
      ((contractionMetric_le_iff.mp le_rfl).1)

theorem tail_le_contractionMetric (Λhat : Finset ℂ) (δ : ℝ) (γ : ℂ) :
    ‖1 - γ‖ + δ * ‖γ‖ ≤ contractionMetric Λhat δ γ :=
  (contractionMetric_le_iff.mp le_rfl).1

theorem mode_le_contractionMetric {Λhat : Finset ℂ} {lam : ℂ} (hlam : lam ∈ Λhat)
    (δ : ℝ) (γ : ℂ) :
    ‖1 + γ * lam - γ‖ ≤ contractionMetric Λhat δ γ :=
  (contractionMetric_le_iff.mp le_rfl).2 lam hlam

theorem contractionMetric_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (Λhat : Finset ℂ) (γ : ℂ) :
    0 ≤ contractionMetric Λhat δ γ :=
  (by positivity : 0 ≤ ‖1 - γ‖ + δ * ‖γ‖).trans (tail_le_contractionMetric Λhat δ γ)

/-- Continuity of `γ ↦ contractionMetric Λhat δ γ`. -/
theorem continuous_contractionMetric (Λhat : Finset ℂ) (δ : ℝ) :
    Continuous (contractionMetric Λhat δ) := by
  classical
  induction Λhat using Finset.induction_on with
  | empty =>
    have heq : contractionMetric ∅ δ = fun γ : ℂ ↦ ‖1 - γ‖ + δ * ‖γ‖ := by
      ext γ; exact contractionMetric_empty δ γ
    rw [heq]; fun_prop
  | insert a s ha ih =>
    have heq : contractionMetric (insert a s) δ =
        fun γ : ℂ ↦ max ‖1 + γ * a - γ‖ (contractionMetric s δ γ) := by
      ext γ; exact Finset.fold_insert ha
    rw [heq]
    exact Continuous.max (by fun_prop) ih

/-- Convexity of the contraction metric `γ ↦ contractionMetric Λhat δ γ` on `ℂ` as a real vector
space when `0 ≤ δ`. -/
theorem convexOn_contractionMetric {δ : ℝ} (hδ : 0 ≤ δ) (Λhat : Finset ℂ) :
    ConvexOn ℝ Set.univ (contractionMetric Λhat δ) := by
  refine ⟨convex_univ, fun γ₁ _ γ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, contractionMetric_le_iff]
  have ha_c : (a : ℝ) • γ₁ = (a : ℂ) * γ₁ := Complex.real_smul
  have hb_c : (b : ℝ) • γ₂ = (b : ℂ) * γ₂ := Complex.real_smul
  have hab_c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  constructor
  · have hshift : 1 - (a • γ₁ + b • γ₂) = a • (1 - γ₁) + b • (1 - γ₂) := by
      rw [ha_c, hb_c, Complex.real_smul, Complex.real_smul]
      linear_combination (1 : ℂ) * hab_c.symm
    have hnorm1 : ‖1 - (a • γ₁ + b • γ₂)‖ ≤ a * ‖1 - γ₁‖ + b * ‖1 - γ₂‖ := by
      rw [hshift]
      exact (norm_add_le _ _).trans (by simp [abs_of_nonneg ha, abs_of_nonneg hb])
    have hnorm2 : δ * ‖a • γ₁ + b • γ₂‖ ≤ δ * (a * ‖γ₁‖ + b * ‖γ₂‖) :=
      mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (by simp [abs_of_nonneg ha, abs_of_nonneg hb])) hδ
    have ht1 := tail_le_contractionMetric Λhat δ γ₁
    have ht2 := tail_le_contractionMetric Λhat δ γ₂
    nlinarith
  · intro lam hlam
    have hmode : 1 + (a • γ₁ + b • γ₂) * lam - (a • γ₁ + b • γ₂) =
        a • (1 + γ₁ * lam - γ₁) + b • (1 + γ₂ * lam - γ₂) := by
      rw [ha_c, hb_c, Complex.real_smul, Complex.real_smul]
      linear_combination (1 : ℂ) * hab_c.symm
    have hnorm : ‖1 + (a • γ₁ + b • γ₂) * lam - (a • γ₁ + b • γ₂)‖ ≤
        a * ‖1 + γ₁ * lam - γ₁‖ + b * ‖1 + γ₂ * lam - γ₂‖ := by
      rw [hmode]
      exact (norm_add_le _ _).trans (by simp [abs_of_nonneg ha, abs_of_nonneg hb])
    have hm1 := mode_le_contractionMetric hlam δ γ₁
    have hm2 := mode_le_contractionMetric hlam δ γ₂
    nlinarith

/-- Exact spectral-radius certification: if `spectrum ℂ T` is covered by the discrete set `Λhat`
together with the closed omitted-tail disk `Metric.closedBall 0 δ`, then
`spectralRadius ℂ (mbsOperator γ T) ≤ ENNReal.ofReal (contractionMetric Λhat δ γ)`. -/
theorem spectralRadius_mbsOperator_le_contractionMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {T : E →L[ℂ] E} {Λhat : Finset ℂ} {δ : ℝ} (γ : ℂ)
    (hcov : spectrum ℂ T ⊆ (↑Λhat : Set ℂ) ∪ Metric.closedBall 0 δ) :
    spectralRadius ℂ (mbsOperator γ T) ≤ ENNReal.ofReal (contractionMetric Λhat δ γ) := by
  by_cases hE : Nontrivial E
  · rw [spectralRadius_eq_of_unital, spectrum_mbsOperator]
    refine iSup₂_le fun μ hμ ↦ ?_
    obtain ⟨lam, hlam, rfl⟩ := hμ
    have hbound : ‖1 - γ + γ * lam‖ ≤ contractionMetric Λhat δ γ := by
      rcases hcov hlam with hmem | hball
      · have heq : 1 - γ + γ * lam = 1 + γ * lam - γ := by ring
        rw [heq]; exact mode_le_contractionMetric hmem δ γ
      · rw [Metric.mem_closedBall, dist_zero_right] at hball
        exact (norm_one_sub_add_mul_le_of_norm_le hball).trans
          (tail_le_contractionMetric Λhat δ γ)
    exact coe_nnnorm_le_ofReal hbound
  · have hSub : Subsingleton E := not_nontrivial_iff_subsingleton.mp hE
    simp [spectrum.SpectralRadius.of_subsingleton]

/-- Approximate-spectrum margin certification: if every spectral value `lam ∈ spectrum ℂ T` outside
`Metric.closedBall 0 δ` lies within `εSpec` (`0 ≤ εSpec`) of some estimated eigenvalue
`lamHat ∈ Λhat`, then `spectralRadius ℂ (mbsOperator γ T)` is bounded by
`ENNReal.ofReal (contractionMetric Λhat δ γ + ‖γ‖ * εSpec)`. -/
theorem spectralRadius_mbsOperator_le_contractionMetric_add_margin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {T : E →L[ℂ] E} {Λhat : Finset ℂ} {δ εSpec : ℝ} (hε : 0 ≤ εSpec) (γ : ℂ)
    (happrox : ∀ lam ∈ spectrum ℂ T,
      lam ∈ Metric.closedBall 0 δ ∨ ∃ lamHat ∈ Λhat, ‖lam - lamHat‖ ≤ εSpec) :
    spectralRadius ℂ (mbsOperator γ T) ≤
      ENNReal.ofReal (contractionMetric Λhat δ γ + ‖γ‖ * εSpec) := by
  by_cases hE : Nontrivial E
  · rw [spectralRadius_eq_of_unital, spectrum_mbsOperator]
    refine iSup₂_le fun μ hμ ↦ ?_
    obtain ⟨lam, hlam, rfl⟩ := hμ
    have hbound : ‖1 - γ + γ * lam‖ ≤ contractionMetric Λhat δ γ + ‖γ‖ * εSpec := by
      rcases happrox lam hlam with hball | ⟨lamHat, hmem, herr⟩
      · rw [Metric.mem_closedBall, dist_zero_right] at hball
        have h1 := (norm_one_sub_add_mul_le_of_norm_le hball).trans
          (tail_le_contractionMetric Λhat δ γ)
        have h2 : 0 ≤ ‖γ‖ * εSpec := by positivity
        linarith
      · have h1 := norm_one_sub_add_mul_le_approx γ lam lamHat
        have heq : 1 - γ + γ * lamHat = 1 + γ * lamHat - γ := by ring
        rw [heq] at h1
        have h2 := mode_le_contractionMetric hmem δ γ
        have h3 : ‖γ‖ * ‖lam - lamHat‖ ≤ ‖γ‖ * εSpec :=
          mul_le_mul_of_nonneg_left herr (norm_nonneg γ)
        linarith
    exact coe_nnnorm_le_ofReal hbound
  · have hSub : Subsingleton E := not_nontrivial_iff_subsingleton.mp hE
    simp [spectrum.SpectralRadius.of_subsingleton]

/-! #### Admissible First-Quadrant Box and Optimal Preconditioner Existence -/

/-- First-quadrant rectangular search domain
`Γ = {γ = u + i v ∈ ℂ : 0 ≤ u ≤ γReMax ∧ 0 ≤ v ≤ γImMax}` for preconditioner selection. -/
def admissibleBox (γReMax γImMax : ℝ) : Set ℂ :=
  {γ : ℂ | 0 ≤ γ.re ∧ γ.re ≤ γReMax ∧ 0 ≤ γ.im ∧ γ.im ≤ γImMax}

theorem admissibleBox_def (γReMax γImMax : ℝ) :
    admissibleBox γReMax γImMax =
      {γ : ℂ | 0 ≤ γ.re ∧ γ.re ≤ γReMax ∧ 0 ≤ γ.im ∧ γ.im ≤ γImMax} := by
  rfl

@[simp, grind =]
theorem mem_admissibleBox {γReMax γImMax : ℝ} {γ : ℂ} :
    γ ∈ admissibleBox γReMax γImMax ↔
      0 ≤ γ.re ∧ γ.re ≤ γReMax ∧ 0 ≤ γ.im ∧ γ.im ≤ γImMax :=
  Iff.rfl

theorem zero_mem_admissibleBox {γReMax γImMax : ℝ} (hRe : 0 ≤ γReMax) (hIm : 0 ≤ γImMax) :
    (0 : ℂ) ∈ admissibleBox γReMax γImMax := by
  simp [hRe, hIm]

theorem nonempty_admissibleBox {γReMax γImMax : ℝ} (hRe : 0 ≤ γReMax) (hIm : 0 ≤ γImMax) :
    (admissibleBox γReMax γImMax).Nonempty :=
  ⟨0, zero_mem_admissibleBox hRe hIm⟩

theorem convex_admissibleBox (γReMax γImMax : ℝ) :
    Convex ℝ (admissibleBox γReMax γImMax) := by
  intro γ₁ h₁ γ₂ h₂ a b ha hb hab
  obtain ⟨h₁re0, h₁re, h₁im0, h₁im⟩ := h₁
  obtain ⟨h₂re0, h₂re, h₂im0, h₂im⟩ := h₂
  simp only [mem_admissibleBox, Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.add_im,
    Complex.smul_im]
  refine ⟨by positivity, ?_, by positivity, ?_⟩
  · nlinarith
  · nlinarith

theorem isClosed_admissibleBox (γReMax γImMax : ℝ) :
    IsClosed (admissibleBox γReMax γImMax) := by
  have heq : admissibleBox γReMax γImMax =
      {γ : ℂ | 0 ≤ γ.re} ∩ ({γ : ℂ | γ.re ≤ γReMax} ∩
        ({γ : ℂ | 0 ≤ γ.im} ∩ {γ : ℂ | γ.im ≤ γImMax})) := by
    ext γ; rfl
  rw [heq]
  refine (isClosed_le continuous_const Complex.continuous_re).inter ?_
  refine (isClosed_le Complex.continuous_re continuous_const).inter ?_
  exact (isClosed_le continuous_const Complex.continuous_im).inter
    (isClosed_le Complex.continuous_im continuous_const)

theorem isCompact_admissibleBox (γReMax γImMax : ℝ) :
    IsCompact (admissibleBox γReMax γImMax) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_admissibleBox γReMax γImMax) ?_
  refine Metric.isBounded_iff_subset_closedBall (c := 0) |>.mpr ⟨max γReMax 0 + max γImMax 0, ?_⟩
  intro γ hγ
  rw [mem_admissibleBox] at hγ
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖γ‖ ≤ |γ.re| + |γ.im| := Complex.norm_le_abs_re_add_abs_im γ
    _ = γ.re + γ.im := by rw [abs_of_nonneg hγ.1, abs_of_nonneg hγ.2.2.1]
    _ ≤ max γReMax 0 + max γImMax 0 :=
      add_le_add (hγ.2.1.trans (le_max_left _ _)) (hγ.2.2.2.trans (le_max_left _ _))

/-- Existence of an optimal preconditioner minimizing `contractionMetric Λhat δ` over any nonempty
compact admissible set `Γ ⊆ ℂ`. -/
theorem exists_min_contractionMetric_of_isCompact {Γ : Set ℂ} (hK : IsCompact Γ)
    (hne : Γ.Nonempty) (Λhat : Finset ℂ) (δ : ℝ) :
    ∃ γOpt ∈ Γ, ∀ γ ∈ Γ, contractionMetric Λhat δ γOpt ≤ contractionMetric Λhat δ γ :=
  hK.exists_isMinOn hne (continuous_contractionMetric Λhat δ).continuousOn

/-- Existence of an optimal preconditioner `γOpt ∈ admissibleBox γReMax γImMax` minimizing
`contractionMetric Λhat δ` whenever `0 ≤ γReMax` and `0 ≤ γImMax`. -/
theorem exists_min_contractionMetric_on_admissibleBox {γReMax γImMax : ℝ}
    (hRe : 0 ≤ γReMax) (hIm : 0 ≤ γImMax) (Λhat : Finset ℂ) (δ : ℝ) :
    ∃ γOpt ∈ admissibleBox γReMax γImMax,
      ∀ γ ∈ admissibleBox γReMax γImMax,
        contractionMetric Λhat δ γOpt ≤ contractionMetric Λhat δ γ :=
  exists_min_contractionMetric_of_isCompact (isCompact_admissibleBox γReMax γImMax)
    (nonempty_admissibleBox hRe hIm) Λhat δ

/-- Sharp strict-contractivity criterion on `admissibleBox`: if `0 < γReMax`, `0 < γImMax`, and
there exists a slope `M > 0` satisfying `δ * Real.sqrt (1 + M ^ 2) < 1` and
`∀ lam ∈ Λhat, 0 < (1 - lam.re) + M * lam.im`, then there exists
`γ ∈ admissibleBox γReMax γImMax` with `contractionMetric Λhat δ γ < 1`. -/
theorem exists_mem_admissibleBox_contractionMetric_lt_one {γReMax γImMax δ : ℝ}
    (hRe : 0 < γReMax) (hIm : 0 < γImMax) {Λhat : Finset ℂ}
    (hcone : ∃ M > 0, δ * Real.sqrt (1 + M ^ 2) < 1 ∧
      ∀ lam ∈ Λhat, 0 < (1 - lam.re) + M * lam.im) :
    ∃ γ ∈ admissibleBox γReMax γImMax, contractionMetric Λhat δ γ < 1 := by
  obtain ⟨M, hM_pos, hδS, hmodes⟩ := hcone
  set S : ℝ := Real.sqrt (1 + M ^ 2)
  have hS_sq : S ^ 2 = 1 + M ^ 2 := Real.sq_sqrt (by positivity)
  have hS_ge_one : 1 ≤ S := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg M])
  set mδ : ℝ := max (δ * S) 0
  have hmδ_nonneg : 0 ≤ mδ := le_max_right _ _
  have hmδ_lt_one : mδ < 1 := max_lt hδS zero_lt_one
  have hδS_le_mδ : δ * S ≤ mδ := le_max_left _ _
  set c : ℝ := (mδ + 1) / 2 with hc_def
  have hc_pos : 0 < c := by rw [hc_def]; linarith
  have hc_lt_one : c < 1 := by rw [hc_def]; linarith
  have hδS_lt_c : δ * S < c := by rw [hc_def]; linarith
  let dir : ℂ := 1 + Complex.I * (M : ℂ)
  have hnorm_dir : ‖dir‖ = S := by
    have hsq : ‖dir‖ ^ 2 = 1 + M ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [dir]; ring
    rw [← Real.sqrt_sq (norm_nonneg dir), hsq]
  have hneBot : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hev_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hev_box : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ γReMax ∧ t * M ≤ γImMax := by
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, t < γReMax := (isOpen_gt' γReMax).mem_nhds hRe
    have h2 : ∀ᶠ t : ℝ in 𝓝 0, t * M < γImMax :=
      (isOpen_lt (continuous_id.mul continuous_const) continuous_const).mem_nhds (by simpa)
    filter_upwards [nhdsWithin_le_nhds (h1.and h2)] with t ht
    exact ⟨ht.1.le, ht.2.le⟩
  have hev_tail : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ‖(1 : ℂ) - (t : ℂ) * dir‖ + δ * ‖(t : ℂ) * dir‖ < 1 := by
    have hbound_t : 0 < (1 - c) / S ^ 2 := by positivity
    have hsmall : ∀ᶠ t : ℝ in 𝓝 0, t < (1 - c) / S ^ 2 := (isOpen_gt' _).mem_nhds hbound_t
    filter_upwards [hev_pos, nhdsWithin_le_nhds hsmall] with t ht_pos ht_ub
    have ht_S2 : t * S ^ 2 < 1 - c := (lt_div_iff₀ (by positivity)).mp ht_ub
    have h1_sub_ct : 0 < 1 - c * t := by nlinarith [hS_ge_one]
    have hnorm_shift_lt : ‖(1 : ℂ) - (t : ℂ) * dir‖ < 1 - c * t := by
      rw [← sq_lt_sq₀ (norm_nonneg _) h1_sub_ct.le, norm_sq_one_sub_real_smul]
      have hdir_re : dir.re = 1 := by simp [dir]
      rw [hdir_re, hnorm_dir]
      have hinner : 0 < 2 * (1 - c) - (S ^ 2 - c ^ 2) * t := by nlinarith
      nlinarith
    have hnorm_param : ‖(t : ℂ) * dir‖ = t * S := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, hnorm_dir]
    rw [hnorm_param]; nlinarith
  have hev_modes : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ lam ∈ Λhat, ‖1 + ((t : ℂ) * dir) * lam - (t : ℂ) * dir‖ < 1 := by
    classical
    have haux : ∀ s : Finset ℂ, (∀ lam ∈ s, 0 < (1 - lam.re) + M * lam.im) →
        ∀ᶠ t : ℝ in 𝓝[>] 0,
          ∀ lam ∈ s, ‖1 + ((t : ℂ) * dir) * lam - (t : ℂ) * dir‖ < 1 := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => exact Eventually.of_forall (by simp)
      | insert a s ha ih =>
        have ha_re : 0 < (dir * (1 - a)).re := by
          have heq : (dir * (1 - a)).re = (1 - a.re) + M * a.im := by simp [dir]
          rw [heq]; exact hs a (Finset.mem_insert_self a s)
        have h0_lt : (0 : ℝ) * (‖dir * (1 - a)‖ ^ 2 + 1) < 2 * (dir * (1 - a)).re := by
          rw [zero_mul]; linarith
        have hsmall : ∀ᶠ t : ℝ in 𝓝 0,
            t * (‖dir * (1 - a)‖ ^ 2 + 1) < 2 * (dir * (1 - a)).re :=
          (isOpen_lt (continuous_id.mul continuous_const) continuous_const).mem_nhds h0_lt
        have ih_s := ih (fun lam hlam ↦ hs lam (Finset.mem_insert_of_mem hlam))
        filter_upwards [hev_pos, nhdsWithin_le_nhds hsmall, ih_s] with t ht_pos ht_a ht_s lam hlam
        rcases Finset.mem_insert.mp hlam with rfl | hmem
        · have heq : 1 + ((t : ℂ) * dir) * lam - (t : ℂ) * dir =
              (1 : ℂ) - (t : ℂ) * (dir * (1 - lam)) := by ring
          rw [heq, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_one_sub_real_smul]
          nlinarith [sq_nonneg ‖dir * (1 - lam)‖]
        · exact ht_s lam hmem
    exact haux Λhat hmodes
  obtain ⟨t, ht_pos, ⟨ht_re, ht_im⟩, ht_tail, ht_modes⟩ :=
    (hev_pos.and (hev_box.and (hev_tail.and hev_modes))).exists
  refine ⟨(t : ℂ) * dir, ?_, contractionMetric_lt_iff.mpr ⟨ht_tail, ht_modes⟩⟩
  simp [dir, ht_pos.le, ht_re, mul_nonneg ht_pos.le hM_pos.le, ht_im]

/-- Automatic strict contractivity on `admissibleBox` when `δ = 0` and every estimated eigenvalue
in `Λhat` is either `0` or lies in the open upper half-plane `{z : ℂ | 0 < z.im}`. -/
theorem exists_mem_admissibleBox_contractionMetric_zero_lt_one {γReMax γImMax : ℝ}
    (hRe : 0 < γReMax) (hIm : 0 < γImMax) {Λhat : Finset ℂ}
    (hΛ : ∀ lam ∈ Λhat, lam = 0 ∨ 0 < lam.im) :
    ∃ γ ∈ admissibleBox γReMax γImMax, contractionMetric Λhat 0 γ < 1 := by
  classical
  let Λpos := Λhat.filter (fun z : ℂ ↦ z ≠ 0)
  obtain ⟨M, hM_pos, hcone⟩ :
      ∃ M > 0, ∀ lam ∈ Λhat, 0 < (1 - lam.re) + M * lam.im := by
    by_cases hne : Λpos.Nonempty
    · obtain ⟨zmin, hzmin, hmin⟩ := Λpos.exists_min_image (fun z : ℂ ↦ z.im) hne
      obtain ⟨zmax, hzmax, hmax⟩ := Λpos.exists_max_image (fun z : ℂ ↦ |z.re| + 1) hne
      have hzmin_mem : zmin ∈ Λhat ∧ zmin ≠ 0 := Finset.mem_filter.mp hzmin
      have hymin : 0 < zmin.im := (hΛ zmin hzmin_mem.1).resolve_left hzmin_mem.2
      have hR_pos : 0 < |zmax.re| + 1 := by positivity
      refine ⟨(|zmax.re| + 1) / zmin.im, div_pos hR_pos hymin, fun lam hlam ↦ ?_⟩
      by_cases h0 : lam = 0
      · subst h0; simp
      · have hmem : lam ∈ Λpos := Finset.mem_filter.mpr ⟨hlam, h0⟩
        have him : zmin.im ≤ lam.im := hmin lam hmem
        have hre : lam.re ≤ |zmax.re| := (le_abs_self lam.re).trans (by linarith [hmax lam hmem])
        have hmul : |zmax.re| + 1 ≤ (|zmax.re| + 1) / zmin.im * lam.im := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hymin]
          exact mul_le_mul_of_nonneg_left him hR_pos.le
        linarith
    · refine ⟨1, one_pos, fun lam hlam ↦ ?_⟩
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h0 : lam = 0 := by
        by_contra h0
        have hm : lam ∈ Λpos := Finset.mem_filter.mpr ⟨hlam, h0⟩
        rw [hne] at hm; exact Finset.notMem_empty lam hm
      subst h0; simp
  exact exists_mem_admissibleBox_contractionMetric_lt_one hRe hIm ⟨M, hM_pos, by simp, hcone⟩

/-! #### Five-Variable Real Second-Order Cone Program (SOCP) -/

/-- Real decision variables `(u, v, r, s₀, s₁)` of the five-variable second-order cone program
for minimax preconditioner selection, representing `γ = u + i v`, epigraph bound `r`, and
auxiliary Euclidean-cone slacks `s₀` and `s₁`. -/
@[ext]
structure SOCPVars where
  /-- Real part `u = Re(γ)` of the candidate relaxation parameter. -/
  u : ℝ
  /-- Imaginary part `v = Im(γ)` of the candidate relaxation parameter. -/
  v : ℝ
  /-- Epigraph upper bound `r` on the worst-case contraction metric. -/
  r : ℝ
  /-- Second-order cone slack `s₀` bounding `‖1 - γ‖`. -/
  s₀ : ℝ
  /-- Second-order cone slack `s₁` bounding `‖γ‖`. -/
  s₁ : ℝ

/-- Coordinate representation of `SOCPVars` as a vector in `Fin 5 → ℝ`. -/
def SOCPVars.toVec (w : SOCPVars) : Fin 5 → ℝ := ![w.u, w.v, w.r, w.s₀, w.s₁]

/-- Reconstruction of `SOCPVars` from `Fin 5 → ℝ`. -/
def SOCPVars.ofVec (x : Fin 5 → ℝ) : SOCPVars := ⟨x 0, x 1, x 2, x 3, x 4⟩

@[simp, grind =]
theorem SOCPVars.ofVec_toVec (w : SOCPVars) : SOCPVars.ofVec w.toVec = w := by ext <;> rfl

@[simp, grind =]
theorem SOCPVars.toVec_ofVec (x : Fin 5 → ℝ) : (SOCPVars.ofVec x).toVec = x := by
  ext i; fin_cases i <;> rfl

/-- Canonical SOCP variable tuple associated with a candidate relaxation parameter `γ : ℂ` on
`(Λhat, δ)`, with tight slacks `r = contractionMetric Λhat δ γ`, `s₀ = ‖1 - γ‖`, `s₁ = ‖γ‖`. -/
def SOCPVars.canonical (Λhat : Finset ℂ) (δ : ℝ) (γ : ℂ) : SOCPVars :=
  ⟨γ.re, γ.im, contractionMetric Λhat δ γ, ‖1 - γ‖, ‖γ‖⟩

@[simp, grind =]
theorem SOCPVars.canonical_r (Λhat : Finset ℂ) (δ : ℝ) (γ : ℂ) :
    (SOCPVars.canonical Λhat δ γ).r = contractionMetric Λhat δ γ := by rfl

@[simp, grind =]
theorem SOCPVars.canonical_u (Λhat : Finset ℂ) (δ : ℝ) (γ : ℂ) :
    (SOCPVars.canonical Λhat δ γ).u = γ.re := by rfl

@[simp, grind =]
theorem SOCPVars.canonical_v (Λhat : Finset ℂ) (δ : ℝ) (γ : ℂ) :
    (SOCPVars.canonical Λhat δ γ).v = γ.im := by rfl

/-- Two-component real Euclidean vector encoding `1 + (u + i v) (lamHat - 1)` for a discrete
estimated eigenvalue `lamHat ∈ ℂ`. -/
def socpModeVec (lamHat : ℂ) (u v : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[1 + (lamHat.re - 1) * u - lamHat.im * v, lamHat.im * u + (lamHat.re - 1) * v]

theorem socpModeVec_def (lamHat : ℂ) (u v : ℝ) :
    socpModeVec lamHat u v =
      !₂[1 + (lamHat.re - 1) * u - lamHat.im * v, lamHat.im * u + (lamHat.re - 1) * v] := by rfl

@[simp, grind =]
theorem socpModeVec_apply_zero (lamHat : ℂ) (u v : ℝ) :
    socpModeVec lamHat u v 0 = 1 + (lamHat.re - 1) * u - lamHat.im * v := by rfl

@[simp, grind =]
theorem socpModeVec_apply_one (lamHat : ℂ) (u v : ℝ) :
    socpModeVec lamHat u v 1 = lamHat.im * u + (lamHat.re - 1) * v := by rfl

/-- Two-component real Euclidean vector `(1 - u, v)` encoding the norm of `1 - (u + i v)`. -/
def socpShiftVec (u v : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[1 - u, v]

theorem socpShiftVec_def (u v : ℝ) : socpShiftVec u v = !₂[1 - u, v] := by rfl

@[simp, grind =]
theorem socpShiftVec_apply_zero (u v : ℝ) : socpShiftVec u v 0 = 1 - u := by rfl

@[simp, grind =]
theorem socpShiftVec_apply_one (u v : ℝ) : socpShiftVec u v 1 = v := by rfl

/-- Two-component real Euclidean vector `(u, v)` encoding the norm of `γ = u + i v`. -/
def socpParamVec (u v : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[u, v]

theorem socpParamVec_def (u v : ℝ) : socpParamVec u v = !₂[u, v] := by rfl

@[simp, grind =]
theorem socpParamVec_apply_zero (u v : ℝ) : socpParamVec u v 0 = u := by rfl

@[simp, grind =]
theorem socpParamVec_apply_one (u v : ℝ) : socpParamVec u v 1 = v := by rfl

private theorem euclidean2_norm_eq_complex_norm (a b : ℝ) (z : ℂ)
    (hsq : a ^ 2 + b ^ 2 = z.re ^ 2 + z.im ^ 2) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ = ‖z‖ := by
  have heuc : ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
  have hcmp : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg z), heuc, hsq, hcmp]

/-- Euclidean norm identity `‖socpModeVec lamHat u v‖ = ‖1 + (u + I * v) * (lamHat - 1)‖`. -/
@[simp, grind =]
theorem norm_socpModeVec (lamHat : ℂ) (u v : ℝ) :
    ‖socpModeVec lamHat u v‖ = ‖1 + ((u : ℂ) + Complex.I * (v : ℂ)) * (lamHat - 1)‖ := by
  apply euclidean2_norm_eq_complex_norm
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
    zero_mul, Complex.ofReal_im, mul_zero, add_zero, Complex.I_im, one_mul, sub_zero,
    Complex.sub_re, Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im]
  ring

/-- Euclidean norm identity `‖socpShiftVec u v‖ = ‖1 - (u + I * v)‖`. -/
@[simp, grind =]
theorem norm_socpShiftVec (u v : ℝ) :
    ‖socpShiftVec u v‖ = ‖1 - ((u : ℂ) + Complex.I * (v : ℂ))‖ := by
  apply euclidean2_norm_eq_complex_norm
  simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, zero_mul, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.sub_im,
    Complex.one_im, Complex.add_im, Complex.mul_im, Complex.I_im, one_mul, zero_add, zero_sub]
  ring

/-- Euclidean norm identity `‖socpParamVec u v‖ = ‖u + I * v‖`. -/
@[simp, grind =]
theorem norm_socpParamVec (u v : ℝ) :
    ‖socpParamVec u v‖ = ‖(u : ℂ) + Complex.I * (v : ℂ)‖ := by
  apply euclidean2_norm_eq_complex_norm
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    Complex.I_im, one_mul, zero_add]

/-- Feasibility predicate for `x = ![u, v, r, s₀, s₁] : Fin 5 → ℝ` in the five-variable
second-order cone program reformulating the minimax preconditioner problem over `Γ ⊆ ℂ`. -/
def IsSOCPFeasible (Γ : Set ℂ) (Λhat : Finset ℂ) (δ : ℝ) (x : Fin 5 → ℝ) : Prop :=
  (x 0 : ℂ) + Complex.I * (x 1 : ℂ) ∈ Γ ∧
    0 ≤ x 2 ∧
    (∀ lam ∈ Λhat, ‖socpModeVec lam (x 0) (x 1)‖ ≤ x 2) ∧
    ‖socpShiftVec (x 0) (x 1)‖ ≤ x 3 ∧
    ‖socpParamVec (x 0) (x 1)‖ ≤ x 4 ∧
    x 3 + δ * x 4 ≤ x 2

theorem isSOCPFeasible_def (Γ : Set ℂ) (Λhat : Finset ℂ) (δ : ℝ) (x : Fin 5 → ℝ) :
    IsSOCPFeasible Γ Λhat δ x ↔
      (x 0 : ℂ) + Complex.I * (x 1 : ℂ) ∈ Γ ∧
        0 ≤ x 2 ∧
        (∀ lam ∈ Λhat, ‖socpModeVec lam (x 0) (x 1)‖ ≤ x 2) ∧
        ‖socpShiftVec (x 0) (x 1)‖ ≤ x 3 ∧
        ‖socpParamVec (x 0) (x 1)‖ ≤ x 4 ∧
        x 3 + δ * x 4 ≤ x 2 :=
  Iff.rfl

/-- Convexity of the SOCP feasible region `{x : Fin 5 → ℝ | IsSOCPFeasible Γ Λhat δ x}` whenever
`Γ ⊆ ℂ` is convex over `ℝ` (the tail constraint `x 3 + δ * x 4 ≤ x 2` is linear in `x` for every
`δ : ℝ`). -/
theorem convex_isSOCPFeasible {Γ : Set ℂ} (hΓ : Convex ℝ Γ) (Λhat : Finset ℂ) (δ : ℝ) :
    Convex ℝ {x : Fin 5 → ℝ | IsSOCPFeasible Γ Λhat δ x} := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hxΓ, hx2, hxmode, hxshift, hxparam, hxtail⟩ := hx
  obtain ⟨hyΓ, hy2, hymode, hyshift, hyparam, hytail⟩ := hy
  simp only [Set.mem_ofPred_eq, IsSOCPFeasible, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, by positivity, ?_, ?_, ?_, ?_⟩
  · have hlin : ((a * x 0 + b * y 0 : ℝ) : ℂ) + Complex.I * ((a * x 1 + b * y 1 : ℝ) : ℂ) =
        a • ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) +
          b • ((y 0 : ℂ) + Complex.I * (y 1 : ℂ)) := by
      simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]; ring
    rw [hlin]; exact hΓ hxΓ hyΓ ha hb hab
  · intro lam hlam
    have haff : socpModeVec lam (a * x 0 + b * y 0) (a * x 1 + b * y 1) =
        a • socpModeVec lam (x 0) (x 1) + b • socpModeVec lam (y 0) (y 1) := by
      ext i; fin_cases i
      · change 1 + (lam.re - 1) * (a * x 0 + b * y 0) - lam.im * (a * x 1 + b * y 1) =
          a * (1 + (lam.re - 1) * x 0 - lam.im * x 1) +
            b * (1 + (lam.re - 1) * y 0 - lam.im * y 1)
        linear_combination 1 * hab.symm
      · change lam.im * (a * x 0 + b * y 0) + (lam.re - 1) * (a * x 1 + b * y 1) =
          a * (lam.im * x 0 + (lam.re - 1) * x 1) + b * (lam.im * y 0 + (lam.re - 1) * y 1)
        ring
    rw [haff]
    calc ‖a • socpModeVec lam (x 0) (x 1) + b • socpModeVec lam (y 0) (y 1)‖
        ≤ ‖a • socpModeVec lam (x 0) (x 1)‖ + ‖b • socpModeVec lam (y 0) (y 1)‖ := norm_add_le _ _
      _ = a * ‖socpModeVec lam (x 0) (x 1)‖ + b * ‖socpModeVec lam (y 0) (y 1)‖ := by
          simp [norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * x 2 + b * y 2 := by gcongr; exacts [hxmode lam hlam, hymode lam hlam]
  · have haff : socpShiftVec (a * x 0 + b * y 0) (a * x 1 + b * y 1) =
        a • socpShiftVec (x 0) (x 1) + b • socpShiftVec (y 0) (y 1) := by
      ext i; fin_cases i
      · change 1 - (a * x 0 + b * y 0) = a * (1 - x 0) + b * (1 - y 0)
        linear_combination 1 * hab.symm
      · change a * x 1 + b * y 1 = a * x 1 + b * y 1
        rfl
    rw [haff]
    calc ‖a • socpShiftVec (x 0) (x 1) + b • socpShiftVec (y 0) (y 1)‖
        ≤ ‖a • socpShiftVec (x 0) (x 1)‖ + ‖b • socpShiftVec (y 0) (y 1)‖ := norm_add_le _ _
      _ = a * ‖socpShiftVec (x 0) (x 1)‖ + b * ‖socpShiftVec (y 0) (y 1)‖ := by
          simp [norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * x 3 + b * y 3 := by gcongr
  · have hlin : socpParamVec (a * x 0 + b * y 0) (a * x 1 + b * y 1) =
        a • socpParamVec (x 0) (x 1) + b • socpParamVec (y 0) (y 1) := by
      ext i; fin_cases i <;> rfl
    rw [hlin]
    calc ‖a • socpParamVec (x 0) (x 1) + b • socpParamVec (y 0) (y 1)‖
        ≤ ‖a • socpParamVec (x 0) (x 1)‖ + ‖b • socpParamVec (y 0) (y 1)‖ := norm_add_le _ _
      _ = a * ‖socpParamVec (x 0) (x 1)‖ + b * ‖socpParamVec (y 0) (y 1)‖ := by
          simp [norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * x 4 + b * y 4 := by gcongr
  · linear_combination a * hxtail + b * hytail

/-- Slack elimination equivalence: for `0 ≤ δ`, there exist slacks `s₀, s₁ : ℝ` making
`![u, v, r, s₀, s₁]` SOCP-feasible if and only if `u + I * v ∈ Γ` and
`contractionMetric Λhat δ (u + I * v) ≤ r`. -/
theorem exists_isSOCPFeasible_iff {Γ : Set ℂ} {Λhat : Finset ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (u v r : ℝ) :
    (∃ s₀ s₁ : ℝ, IsSOCPFeasible Γ Λhat δ ![u, v, r, s₀, s₁]) ↔
      ((u : ℂ) + Complex.I * (v : ℂ) ∈ Γ ∧
        contractionMetric Λhat δ ((u : ℂ) + Complex.I * (v : ℂ)) ≤ r) := by
  set γ : ℂ := (u : ℂ) + Complex.I * (v : ℂ)
  constructor
  · rintro ⟨s₀, s₁, hfeas⟩
    change γ ∈ Γ ∧ 0 ≤ r ∧ (∀ lam ∈ Λhat, ‖socpModeVec lam u v‖ ≤ r) ∧
      ‖socpShiftVec u v‖ ≤ s₀ ∧ ‖socpParamVec u v‖ ≤ s₁ ∧ s₀ + δ * s₁ ≤ r at hfeas
    obtain ⟨hΓ, _, hmodes, hshift, hparam, htail⟩ := hfeas
    refine ⟨hΓ, contractionMetric_le_iff.mpr ⟨?_, fun lam hlam ↦ ?_⟩⟩
    · rw [norm_socpShiftVec] at hshift
      rw [norm_socpParamVec] at hparam
      have hmul : δ * ‖γ‖ ≤ δ * s₁ := mul_le_mul_of_nonneg_left hparam hδ
      linarith
    · have hm := hmodes lam hlam
      rw [norm_socpModeVec] at hm
      have heq : 1 + γ * lam - γ = 1 + γ * (lam - 1) := by ring
      rwa [heq]
  · rintro ⟨hΓ, hle⟩
    obtain ⟨htail, hmodes⟩ := contractionMetric_le_iff.mp hle
    have hr_nonneg : 0 ≤ r := (contractionMetric_nonneg hδ Λhat γ).trans hle
    refine ⟨‖1 - γ‖, ‖γ‖, ?_⟩
    change γ ∈ Γ ∧ 0 ≤ r ∧ (∀ lam ∈ Λhat, ‖socpModeVec lam u v‖ ≤ r) ∧
      ‖socpShiftVec u v‖ ≤ ‖1 - γ‖ ∧ ‖socpParamVec u v‖ ≤ ‖γ‖ ∧ ‖1 - γ‖ + δ * ‖γ‖ ≤ r
    refine ⟨hΓ, hr_nonneg, fun lam hlam ↦ ?_, by simp [γ], by simp [γ], htail⟩
    rw [norm_socpModeVec]
    have heq : 1 + γ * (lam - 1) = 1 + γ * lam - γ := by ring
    rw [heq]; exact hmodes lam hlam

/-- Feasibility of the canonical SOCP tuple `SOCPVars.canonical Λhat δ γ` for any `γ ∈ Γ` when
`0 ≤ δ`. -/
theorem isSOCPFeasible_canonical {Γ : Set ℂ} {Λhat : Finset ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    {γ : ℂ} (hγ : γ ∈ Γ) :
    IsSOCPFeasible Γ Λhat δ (SOCPVars.canonical Λhat δ γ).toVec := by
  have hre_im : (γ.re : ℂ) + Complex.I * (γ.im : ℂ) = γ := by
    rw [mul_comm Complex.I, Complex.re_add_im]
  change (γ.re : ℂ) + Complex.I * (γ.im : ℂ) ∈ Γ ∧
    0 ≤ contractionMetric Λhat δ γ ∧
    (∀ lam ∈ Λhat, ‖socpModeVec lam γ.re γ.im‖ ≤ contractionMetric Λhat δ γ) ∧
    ‖socpShiftVec γ.re γ.im‖ ≤ ‖1 - γ‖ ∧
    ‖socpParamVec γ.re γ.im‖ ≤ ‖γ‖ ∧
    ‖1 - γ‖ + δ * ‖γ‖ ≤ contractionMetric Λhat δ γ
  refine ⟨by rwa [hre_im], contractionMetric_nonneg hδ Λhat γ, fun lam hlam ↦ ?_,
    by simp [hre_im], by simp [hre_im], tail_le_contractionMetric Λhat δ γ⟩
  rw [norm_socpModeVec, hre_im]
  have heq : 1 + γ * (lam - 1) = 1 + γ * lam - γ := by ring
  rw [heq]; exact mode_le_contractionMetric hlam δ γ

/-- Equivalence between SOCP epigraph minimization and minimax contraction-metric minimization:
for `0 ≤ δ`, any SOCP minimizer `xOpt` induces a minimax optimal parameter
`γOpt = xOpt 0 + I * xOpt 1 ∈ Γ` with optimal objective value
`xOpt 2 = contractionMetric Λhat δ γOpt`, and conversely any minimax optimal parameter `γOpt ∈ Γ`
lifts via `SOCPVars.canonical` to a global minimizer of `x ↦ x 2` over `IsSOCPFeasible Γ Λhat δ`. -/
theorem socp_min_equiv_contractionMetric_min {Γ : Set ℂ} {Λhat : Finset ℂ} {δ : ℝ}
    (hδ : 0 ≤ δ) :
    (∀ xOpt : Fin 5 → ℝ,
      IsSOCPFeasible Γ Λhat δ xOpt →
      (∀ x : Fin 5 → ℝ, IsSOCPFeasible Γ Λhat δ x → xOpt 2 ≤ x 2) →
      let γOpt : ℂ := (xOpt 0 : ℂ) + Complex.I * (xOpt 1 : ℂ)
      γOpt ∈ Γ ∧ xOpt 2 = contractionMetric Λhat δ γOpt ∧
        ∀ γ ∈ Γ, contractionMetric Λhat δ γOpt ≤ contractionMetric Λhat δ γ) ∧
    (∀ γOpt ∈ Γ,
      (∀ γ ∈ Γ, contractionMetric Λhat δ γOpt ≤ contractionMetric Λhat δ γ) →
      let xOpt : Fin 5 → ℝ := (SOCPVars.canonical Λhat δ γOpt).toVec
      IsSOCPFeasible Γ Λhat δ xOpt ∧
        (xOpt 0 : ℂ) + Complex.I * (xOpt 1 : ℂ) = γOpt ∧
        xOpt 2 = contractionMetric Λhat δ γOpt ∧
        ∀ x : Fin 5 → ℝ, IsSOCPFeasible Γ Λhat δ x → xOpt 2 ≤ x 2) := by
  constructor
  · intro xOpt hfeas hmin
    let γOpt : ℂ := (xOpt 0 : ℂ) + Complex.I * (xOpt 1 : ℂ)
    have hpack : xOpt = ![xOpt 0, xOpt 1, xOpt 2, xOpt 3, xOpt 4] := by
      ext i; fin_cases i <;> rfl
    have hex : ∃ s₀ s₁ : ℝ, IsSOCPFeasible Γ Λhat δ ![xOpt 0, xOpt 1, xOpt 2, s₀, s₁] :=
      ⟨xOpt 3, xOpt 4, hpack ▸ hfeas⟩
    obtain ⟨hγOpt, hle⟩ := (exists_isSOCPFeasible_iff hδ (xOpt 0) (xOpt 1) (xOpt 2)).mp hex
    have hge : contractionMetric Λhat δ γOpt ≥ xOpt 2 :=
      hmin _ (isSOCPFeasible_canonical hδ hγOpt)
    have heq_val : xOpt 2 = contractionMetric Λhat δ γOpt := le_antisymm hge hle
    refine ⟨hγOpt, heq_val, fun γ hγ ↦ ?_⟩
    rw [← heq_val]; exact hmin _ (isSOCPFeasible_canonical hδ hγ)
  · intro γOpt hγOpt hmin
    refine ⟨isSOCPFeasible_canonical hδ hγOpt, ?_, rfl, fun x hx ↦ ?_⟩
    · change (γOpt.re : ℂ) + Complex.I * (γOpt.im : ℂ) = γOpt
      rw [mul_comm Complex.I, Complex.re_add_im]
    · have hpack : x = ![x 0, x 1, x 2, x 3, x 4] := by ext i; fin_cases i <;> rfl
      have hex : ∃ s₀ s₁ : ℝ, IsSOCPFeasible Γ Λhat δ ![x 0, x 1, x 2, s₀, s₁] :=
        ⟨x 3, x 4, hpack ▸ hx⟩
      obtain ⟨hγx, hlex⟩ := (exists_isSOCPFeasible_iff hδ (x 0) (x 1) (x 2)).mp hex
      exact (hmin _ hγx).trans hlex

/-- Existence of an optimal five-variable SOCP solution on `admissibleBox γReMax γImMax` whenever
`0 ≤ γReMax`, `0 ≤ γImMax`, and `0 ≤ δ`. -/
theorem exists_socp_optimal_on_admissibleBox {γReMax γImMax δ : ℝ}
    (hRe : 0 ≤ γReMax) (hIm : 0 ≤ γImMax) (hδ : 0 ≤ δ) (Λhat : Finset ℂ) :
    ∃ xOpt : Fin 5 → ℝ,
      IsSOCPFeasible (admissibleBox γReMax γImMax) Λhat δ xOpt ∧
      ∀ x : Fin 5 → ℝ,
        IsSOCPFeasible (admissibleBox γReMax γImMax) Λhat δ x → xOpt 2 ≤ x 2 := by
  obtain ⟨γOpt, hγOpt, hmin⟩ := exists_min_contractionMetric_on_admissibleBox hRe hIm Λhat δ
  have hlift := (socp_min_equiv_contractionMetric_min hδ).2 γOpt hγOpt hmin
  exact ⟨(SOCPVars.canonical Λhat δ γOpt).toVec, hlift.1, hlift.2.2.2⟩

/-- Existence of an optimal `SOCPVars` structure instance on `admissibleBox γReMax γImMax` whenever
`0 ≤ γReMax`, `0 ≤ γImMax`, and `0 ≤ δ`, achieving `wOpt.r < 1` under the cone condition. -/
theorem exists_socpVars_optimal_on_admissibleBox {γReMax γImMax δ : ℝ}
    (hRe : 0 < γReMax) (hIm : 0 < γImMax) (hδ : 0 ≤ δ) {Λhat : Finset ℂ}
    (hcone : ∃ M > 0, δ * Real.sqrt (1 + M ^ 2) < 1 ∧
      ∀ lam ∈ Λhat, 0 < (1 - lam.re) + M * lam.im) :
    ∃ wOpt : SOCPVars,
      IsSOCPFeasible (admissibleBox γReMax γImMax) Λhat δ wOpt.toVec ∧
      wOpt.r < 1 ∧
      ∀ x : Fin 5 → ℝ,
        IsSOCPFeasible (admissibleBox γReMax γImMax) Λhat δ x → wOpt.r ≤ x 2 := by
  obtain ⟨γOpt, hγOpt, hmin⟩ := exists_min_contractionMetric_on_admissibleBox hRe.le hIm.le Λhat δ
  obtain ⟨γ₁, hγ₁, hlt₁⟩ := exists_mem_admissibleBox_contractionMetric_lt_one hRe hIm hcone
  have hlift := (socp_min_equiv_contractionMetric_min hδ).2 γOpt hγOpt hmin
  exact ⟨SOCPVars.canonical Λhat δ γOpt, hlift.1, (hmin γ₁ hγ₁).trans_lt hlt₁, hlift.2.2.2⟩

end MinimaxAndSOCP

end Papers.arxiv_2610_23428

end
