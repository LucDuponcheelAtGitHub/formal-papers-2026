module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Harbir Antil, Alonso J. Bustos, Sean P. Carney,
Benjamín Venegas, "Risk-averse optimization under distributional
uncertainty with Rockafellian relaxation", arXiv:2604.00226 (v2),
https://arxiv.org/abs/2604.00226. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2604_00226.CorruptedFormulation
public import Papers.arxiv_2604_00226.DistributionCorruption
public import Papers.arxiv_2604_00226.PerturbationSpaces
public import Papers.arxiv_2604_00226.Preliminaries
public import Papers.arxiv_2604_00226.SmoothingStability

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Instances.EReal.Lemmas
import Papers.arxiv_2604_00226.CorruptedPullback
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Lp.Reflexive

/-!
# Section 5.2 Counterexample: Bounded `Z_ad` Without Lower Bound on `g ∘ s`

This module constructs a genuine `L²` / `ℓ²` counterexample showing that in Section 5.2 Theorem 5.1
of Antil, Bustos, Carney, and Venegas (`arXiv:2604.00226v2`, `Preprint.tex`, lines 1766,
1783–1788), boundedness of `Z_ad` and the linear growth condition `GrowthAssump g s` together with
integrability `id ∈ L²(μ)` do not guarantee existence of a minimizer for
`smoothedDistCorruptedRockafellian` when `g ∘ s` is unbounded below and `H_T` has sublinear
`√(directSumNorm)` growth permitted by the stated penalty assumptions.

## Main declarations

* `Papers.«arxiv-2604.00226».not_exists_minimizer_dist_bounded_Z_unbounded_g`.
-/

public section

open Bornology Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_00226

/-! ### Counterexample for bounded `Z_ad` without lower bound on `g ∘ s` -/

section BoundedZUnboundedGCounterexample

private lemma four_pow_ge_linear_mul_three_pow {n : ℕ} (hn : 40 ≤ n) :
    (2 * n + 1 : ℝ) * 3 ^ n ≤ 4 ^ n := by
  have hbin : ((n * (n - 1) : ℕ) : ℝ) / 18 ≤ (1 + (1 / 3 : ℝ)) ^ n := by
    have h2 : 2 ≤ n := by omega
    have hmem : (2 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hsum2 := add_pow (1 / 3 : ℝ) (1 : ℝ) n
    have hle2 := Finset.single_le_sum
      (f := fun j ↦ (1 / 3 : ℝ) ^ j * (1 : ℝ) ^ (n - j) * ((n.choose j : ℕ) : ℝ))
      (fun j _ ↦ by positivity) hmem
    rw [← hsum2, add_comm (1 / 3 : ℝ) 1] at hle2
    have hchoose : (n.choose 2 : ℝ) = (n * (n - 1) : ℕ) / 2 := by
      rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self n |>.two_dvd) (by norm_num),
        Nat.cast_two]
    have hterm : (1 / 3 : ℝ) ^ 2 * (1 : ℝ) ^ (n - 2) * ((n.choose 2 : ℕ) : ℝ) =
        ((n * (n - 1) : ℕ) : ℝ) / 18 := by
      rw [hchoose, one_pow, mul_one]
      ring
    linarith
  have hcast : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have h1 : 1 ≤ n := by omega
    rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one]
  have hn_r : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hquad : (2 * (n : ℝ) + 1) * 18 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have hfrac : (2 * (n : ℝ) + 1) ≤ ((4 : ℝ) / 3) ^ n := by
    have h13 : (1 : ℝ) + 1 / 3 = 4 / 3 := by norm_num
    rw [h13] at hbin
    rw [hcast] at hbin
    linarith
  have h3pos : (0 : ℝ) < 3 ^ n := by positivity
  calc (2 * (n : ℝ) + 1) * 3 ^ n
      ≤ ((4 : ℝ) / 3) ^ n * 3 ^ n := mul_le_mul_of_nonneg_right hfrac h3pos.le
    _ = 4 ^ n := by rw [div_pow, div_mul_cancel₀ _ h3pos.ne']

/-- Hypothesis-sharpness counterexample for Section 5.2 Theorem 5.1 (`Preprint.tex`, lines 1766,
1783–1788): even when `Z_ad = {0}` is bounded, `μ` is a probability measure on `ℝ` with
`S_set = univ` and `id ∈ L²(μ)`, `SolutionMapAssump`, `WeakSolutionMapAssump`, `ObjectiveAssump`,
`GrowthAssump`, compact injective `ιW : lp ℝ 2 →L[ℝ] Lp ℝ 2 (μ.restrict univ)` disjoint from `S_ρ`,
and a coercive direct-sum penalty `H_T` satisfying `PenaltyAssump` (with sublinear
`√(directSumNorm)` growth permitted by `Preprint.tex`, line 1766),
`smoothedDistCorruptedRockafellian` still fails to admit a minimizer when `g ∘ s` is unbounded
below. -/
theorem not_exists_minimizer_dist_bounded_Z_unbounded_g : (
    ∃ (μ : Measure ℝ) (S_set : Set ℝ) (hS : MeasurableSet S_set),
      μ S_set < ⊤ ∧ MemLp (id : ℝ → ℝ) 2 μ ∧
      ∃ (ρ_ε : Lp ℝ 2 μ)
        (ιW : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Lp ℝ 2 (μ.restrict S_set))
        (H_T : Lp ℝ 2 μ → ℝ),
        let S_ρ := densitySpanSubmodule μ 2 S_set ρ_ε
        let T_ε := enrichedRange hS ιW S_ρ
        let D_t := (T_ε : Set (Lp ℝ 2 μ)) ∩ {t | ρ_ε + t ∈ probDensityLpSubSet μ 2 S_set}
        let Z_ad : Set ℝ := {0}
        let f₀ : ℝ → EReal := fun _ ↦ 0
        let g : ℝ → ℝ := fun u ↦ -2 * u
        let s : ℝ → ℝ → ℝ := fun ξ _ ↦ ξ
        ρ_ε ∈ probDensitySubSet μ 2 S_set ∧
        Surjective (NormedSpace.inclusionInDoubleDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
        IsCompactOperator ιW ∧ Injective ιW ∧ Disjoint (LinearMap.range ιW.toLinearMap) S_ρ ∧
        IsClosed Z_ad ∧ Convex ℝ Z_ad ∧ IsBounded Z_ad ∧ Z_ad.Nonempty ∧
        SolutionMapAssump s ∧ WeakSolutionMapAssump μ s ∧
        ObjectiveAssump f₀ (fun u ↦ (g u : EReal)) ∧ GrowthAssump g s ∧
        SmoothingKernelAssump chenMangasarianKernel ∧
        (0 ≤ H_T 0 ∧ H_T 0 = 0) ∧
        PenaltyAssump (fun w :
          lp (fun _ : ℕ ↦ ℝ) 2 × S_ρ × Lp ℝ 2 (μ.restrict S_setᶜ) ↦
            H_T (enrichedEmbedCLM hS ιW S_ρ w)) ∧
        ¬ ∃ zStar ∈ Z_ad, ∃ γStar : ℝ, ∃ tStar ∈ D_t,
          ∀ z ∈ Z_ad, ∀ (γ : ℝ) (t : Lp ℝ 2 μ),
            smoothedDistCorruptedRockafellian μ 2 S_set chenMangasarianKernel 1 2 1
              f₀ g s ρ_ε H_T D_t ((zStar, γStar), tStar) ≤
            smoothedDistCorruptedRockafellian μ 2 S_set chenMangasarianKernel 1 2 1
              f₀ g s ρ_ε H_T D_t ((z, γ), t)) := by
  let w_enn : ℕ → ℝ≥0∞ := fun k ↦ 8 * (9⁻¹ : ℝ≥0∞) ^ (k + 1)
  let μ : Measure ℝ := Measure.sum fun k : ℕ ↦ w_enn k • Measure.dirac ((2 : ℝ) ^ k)
  let S_set : Set ℝ := univ
  have hS : MeasurableSet S_set := MeasurableSet.univ
  have hpow_strict : StrictMono (fun k : ℕ ↦ (2 : ℝ) ^ k) :=
    strictMono_nat_of_lt_succ fun n ↦ by
      rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
  have hpow_inj : Injective (fun k : ℕ ↦ (2 : ℝ) ^ k) := hpow_strict.injective
  have hμ_univ : μ univ = 1 := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hterm : ∀ k : ℕ, (w_enn k • Measure.dirac ((2 : ℝ) ^ k)) univ = w_enn k := fun k ↦ by
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
    simp_rw [hterm, w_enn, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one]
    have hsub9 : (1 : ℝ≥0∞) - 9⁻¹ = 8 * 9⁻¹ := by
      refine ENNReal.sub_eq_of_eq_add (by norm_num) ?_
      rw [← add_one_mul, show (8 : ℝ≥0∞) + 1 = 9 by norm_num,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    rw [hsub9, ← mul_assoc]
    exact ENNReal.mul_inv_cancel (mul_ne_zero (by norm_num) (by simp))
      (ENNReal.mul_ne_top (by norm_num) (by simp))
  have : IsFiniteMeasure μ := ⟨hμ_univ ▸ ENNReal.one_lt_top⟩
  have hμ_pt : ∀ k : ℕ, μ {(2 : ℝ) ^ k} = w_enn k := fun k ↦ by
    rw [Measure.sum_apply _ (measurableSet_singleton _)]
    have hterm : ∀ j : ℕ, (w_enn j • Measure.dirac ((2 : ℝ) ^ j)) {(2 : ℝ) ^ k} =
        if j = k then w_enn k else 0 := fun j ↦ by
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton _), indicator_apply]
      by_cases h : j = k
      · subst h; simp
      · have hnot : (2 : ℝ) ^ j ∉ ({(2 : ℝ) ^ k} : Set ℝ) := fun hm ↦ h (hpow_inj hm)
        simp [hnot, h]
    simp_rw [hterm]
    exact tsum_ite_eq k (fun _ ↦ w_enn k)
  have hw_real : ∀ k : ℕ, (w_enn k).toReal = 8 / (9 : ℝ) ^ (k + 1) := fun k ↦ by
    simp [w_enn, div_eq_mul_inv]
  have hid_mem2 : MemLp (id : ℝ → ℝ) 2 μ := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      aestronglyMeasurable_id, ENNReal.toReal_ofNat, lintegral_sum_measure]
    have hterm : ∀ k : ℕ, ∫⁻ ξ, ‖id ξ‖ₑ ^ (2 : ℝ) ∂(w_enn k • Measure.dirac ((2 : ℝ) ^ k)) =
        (8 * 9⁻¹ : ℝ≥0∞) * (4 * 9⁻¹ : ℝ≥0∞) ^ k := fun k ↦ by
      rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_id.eNorm.pow_const _), smul_eq_mul]
      simp only [id_eq, eNorm_pow, ENNReal.rpow_two, w_enn]
      rw [show ‖(2 : ℝ)‖ₑ = 2 from by simpa using Real.eNorm_natCast 2, pow_succ', ← pow_mul,
        mul_comm k 2, pow_mul, show ((2 : ℝ≥0∞) ^ 2) = 4 by norm_num, mul_pow]
      ring
    simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have h49 : (4 : ℝ≥0∞) * 9⁻¹ < 1 := by
      have h9 : (9⁻¹ : ℝ≥0∞) ≠ 0 := by simp
      have h9t : (9⁻¹ : ℝ≥0∞) ≠ ⊤ := by simp
      calc (4 : ℝ≥0∞) * 9⁻¹ = 9⁻¹ * 4 := mul_comm _ _
        _ < 9⁻¹ * 9 := ENNReal.mul_lt_mul_right h9 h9t (by norm_num : (4 : ℝ≥0∞) < 9)
        _ = 1 := by rw [mul_comm, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) (by simp))
      (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt h49))
  let c : ℕ → ℝ := fun k ↦ Real.sqrt ((9 : ℝ) ^ (k + 1) / 8)
  let b : ℕ → Lp ℝ 2 (μ.restrict S_set) := fun k ↦
    indicatorConstLp 2 (measurableSet_singleton ((2 : ℝ) ^ k)) (measure_ne_top _ _) (c k)
  have hb_norm : ∀ k : ℕ, ‖b k‖ = 1 := fun k ↦ by
    dsimp only [b]
    rw [norm_indicatorConstLp (by norm_num) (by norm_num),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), measureReal_def,
      show S_set = univ from rfl, Measure.restrict_univ, hμ_pt, hw_real,
      show (1 : ℝ) / (2 : ℝ≥0∞).toReal = 1 / 2 by norm_num, Real.sqrt_eq_rpow,
      ← Real.mul_rpow (by positivity) (by positivity),
      div_mul_div_cancel₀ (by positivity),
      div_self (by positivity), Real.one_rpow]
  have hb_inner_zero : ∀ i j : ℕ, i ≠ j → inner ℝ (b i) (b j) = 0 := fun i j hij ↦ by
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun ξ ↦ inner ℝ (b i ξ) (b j ξ)) =ᵐ[μ.restrict S_set] 0 := by
      filter_upwards [indicatorConstLp_coeFn (p := (2 : ℝ≥0∞))
          (hs := measurableSet_singleton ((2 : ℝ) ^ i)) (hμs := measure_ne_top _ _) (c := c i),
        indicatorConstLp_coeFn (p := (2 : ℝ≥0∞))
          (hs := measurableSet_singleton ((2 : ℝ) ^ j)) (hμs := measure_ne_top _ _) (c := c j)]
        with ξ hbi hbj
      simp only [Pi.zero_apply, RCLike.inner_apply, conj_trivial]
      rw [hbi, hbj]
      by_cases hi : ξ = (2 : ℝ) ^ i
      · have hj : ξ ≠ (2 : ℝ) ^ j := fun h ↦ hij (hpow_inj (hi.symm.trans h))
        simp only [indicator_of_mem (mem_singleton_iff.mpr hi),
          indicator_of_notMem (mem_singleton_iff.not.mpr hj), zero_mul]
      · simp only [indicator_of_notMem (mem_singleton_iff.not.mpr hi), mul_zero]
    simp only [integral_congr_ae hae, Pi.zero_apply, integral_zero]
  let V : ℕ → ℝ →ₗᵢ[ℝ] Lp ℝ 2 (μ.restrict S_set) := fun k ↦
    { toFun := fun t ↦ t • b (k + 1)
      map_add' := fun x y ↦ add_smul x y _
      map_smul' := fun r x ↦ mul_smul r x _
      norm_map' := fun t ↦ by
        change ‖t • b (k + 1)‖ = ‖t‖
        rw [norm_smul, hb_norm (k + 1), mul_one] }
  have hV : OrthogonalFamily ℝ (fun _ : ℕ ↦ ℝ) V := fun i j hij r₁ r₂ ↦ by
    change inner ℝ (r₁ • b (i + 1)) (r₂ • b (j + 1)) = 0
    rw [inner_smul_left, inner_smul_right, hb_inner_zero (i + 1) (j + 1) (by omega),
      mul_zero, mul_zero]
  let J : lp (fun _ : ℕ ↦ ℝ) 2 →ₗᵢ[ℝ] Lp ℝ 2 (μ.restrict S_set) := hV.linearIsometry
  let c_d : ℕ → ℝ≥0 := fun n ↦ ((n : ℝ≥0) + 1)⁻¹
  have hc_d_anti : Antitone c_d := fun m n hmn ↦
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  let d : lp (fun _ : ℕ ↦ ℝ) ⊤ := lp.ofAntitone ℝ hc_d_anti
  let D : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := lp.diagonalCLM (p := 2) d
  have hD_comp : IsCompactOperator D := by
    refine lp.isCompactOperator_diagonalCLM d ?_
    rw [Nat.cofinite_eq_atTop]
    have hnorm_eq : (fun n : ℕ ↦ ‖(d : ℕ → ℝ) n‖) = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) :=
      funext fun n ↦ by
        simp only [d, lp.ofAntitone_apply, c_d]
        push_cast
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), one_div]
    rw [hnorm_eq]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hD_inj : Injective D := fun x y hxy ↦ lp.ext <| funext fun k ↦ by
    have hk := congrFun (lp.ext_iff.mp hxy) k
    simp only [D, lp.diagonalCLM_apply, d, lp.ofAntitone_apply, c_d] at hk
    push_cast at hk
    exact mul_left_cancel₀ (inv_ne_zero (by positivity)) hk
  let ιW : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Lp ℝ 2 (μ.restrict S_set) :=
    J.toContinuousLinearMap.comp D
  have hιW_comp : IsCompactOperator ιW := hD_comp.clm_comp J.toContinuousLinearMap
  have hιW_inj : Injective ιW := J.injective.comp hD_inj
  let ρ_ε : Lp ℝ 2 μ :=
    indicatorConstLp 2 (measurableSet_singleton ((2 : ℝ) ^ 0)) (measure_ne_top _ _) (9 / 8 : ℝ)
  have hρ_ae : (ρ_ε : ℝ → ℝ) =ᵐ[μ] ({(2 : ℝ) ^ 0} : Set ℝ).indicator fun _ ↦ (9 / 8 : ℝ) :=
    indicatorConstLp_coeFn
  have hρ_sub : ρ_ε ∈ probDensitySubSet μ 2 S_set := by
    refine mem_probDensitySubSet_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · filter_upwards [hρ_ae] with ξ hξ
      rw [hξ]; exact indicator_nonneg (fun _ _ ↦ by norm_num) ξ
    · exact (memLp_top_of_bound aestronglyMeasurable_const (9 / 8)
        (Eventually.of_forall fun _ ↦ by norm_num)).indicator
        (measurableSet_singleton _).nullMeasurableSet |>.ae_eq hρ_ae.symm
    · rw [show S_set = univ from rfl, compl_univ, Measure.restrict_empty, Filter.EventuallyEq,
        ae_zero]
      exact eventually_bot
    · exact ((Lp.memLp ρ_ε).restrict S_set).integrable (by norm_num)
    · rw [show S_set = univ from rfl, Measure.restrict_univ, integral_congr_ae hρ_ae,
        integral_indicator (measurableSet_singleton _), setIntegral_const, smul_eq_mul,
        Measure.real, hμ_pt 0, hw_real 0]
      norm_num
  let S_ρ := densitySpanSubmodule μ 2 S_set ρ_ε
  let v_ρ : Lp ℝ 2 (μ.restrict S_set) := LpToLpRestrictCLM ℝ ℝ ℝ μ 2 S_set ρ_ε
  have hv_inner : ∀ w : lp (fun _ : ℕ ↦ ℝ) 2, inner ℝ v_ρ (ιW w) = 0 := fun w ↦ by
    have hsum : HasSum (fun k ↦ V k (D w k)) (ιW w) := hV.hasSum_linearIsometry (D w)
    have hsum_in := (innerSL ℝ v_ρ).hasSum hsum
    have hterm_zero : ∀ k : ℕ, (innerSL ℝ v_ρ) (V k (D w k)) = 0 := fun k ↦ by
      change inner ℝ v_ρ (D w k • b (k + 1)) = 0
      rw [inner_smul_right, MeasureTheory.L2.inner_def]
      have hae : (fun ξ ↦ inner ℝ (v_ρ ξ) (b (k + 1) ξ)) =ᵐ[μ.restrict S_set] 0 := by
        filter_upwards [LpToLpRestrictCLM_coeFn ℝ S_set ρ_ε,
          ae_mono Measure.restrict_le_self hρ_ae,
          indicatorConstLp_coeFn (p := (2 : ℝ≥0∞))
            (hs := measurableSet_singleton ((2 : ℝ) ^ (k + 1)))
            (hμs := measure_ne_top _ _) (c := c (k + 1))] with ξ hv' hρ' hbk
        simp only [Pi.zero_apply, RCLike.inner_apply, conj_trivial]
        rw [hv', hρ', hbk]
        by_cases h0 : ξ = (2 : ℝ) ^ 0
        · have hk1 : ξ ≠ (2 : ℝ) ^ (k + 1) :=
            fun h ↦ (Nat.zero_ne_add_one k) (hpow_inj (h0.symm.trans h))
          simp only [indicator_of_mem (mem_singleton_iff.mpr h0),
            indicator_of_notMem (mem_singleton_iff.not.mpr hk1), zero_mul]
        · simp only [indicator_of_notMem (mem_singleton_iff.not.mpr h0), mul_zero]
      simp only [integral_congr_ae hae, Pi.zero_apply, integral_zero, mul_zero]
    simp_rw [hterm_zero] at hsum_in
    exact (hasSum_zero.unique hsum_in).symm
  have hdisj : Disjoint (LinearMap.range ιW.toLinearMap) S_ρ := by
    rw [disjoint_iff, eq_bot_iff]
    rintro _ ⟨⟨w, rfl⟩, hyS⟩
    dsimp only [S_ρ] at hyS
    rw [SetLike.mem_coe, densitySpanSubmodule_def, Submodule.mem_span_singleton] at hyS
    obtain ⟨α, hα⟩ := hyS
    have h0 : inner ℝ (ιW w) (ιW w) = 0 := by
      change inner ℝ (ιW.toLinearMap w) (ιW w) = 0
      rw [← hα, inner_smul_left, hv_inner w, mul_zero]
    rw [Submodule.mem_bot]
    exact inner_self_eq_zero.mp h0
  let ι0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] Lp ℝ 2 (μ.restrict S_set) := 0
  have h0_inj : Injective ι0 := fun x y _ ↦ Subsingleton.elim x y
  have h0_disj : Disjoint (LinearMap.range ι0.toLinearMap) (⊥ : Submodule ℝ _) :=
    disjoint_bot_right
  let H_T : Lp ℝ 2 μ → ℝ := fun t ↦ Real.sqrt
    (enrichedDirectSumPenalty hS ιW S_ρ ι0 ⊥ (t, 0))
  have hH_eval : ∀ w : lp (fun _ : ℕ ↦ ℝ) 2 × S_ρ × Lp ℝ 2 (μ.restrict S_setᶜ),
      H_T (enrichedEmbedCLM hS ιW S_ρ w) = Real.sqrt (directSumNorm w) := fun w ↦ by
    dsimp only [H_T]
    rw [← map_zero (enrichedEmbedCLM hS ι0 ⊥),
      enrichedDirectSumPenalty_embed_apply hS hιW_inj hdisj h0_inj h0_disj w 0]
    simp [directSumNorm_def]
  have hH_penalty : PenaltyAssump (fun w :
      lp (fun _ : ℕ ↦ ℝ) 2 × S_ρ × Lp ℝ 2 (μ.restrict S_setᶜ) ↦
        H_T (enrichedEmbedCLM hS ιW S_ρ w)) := by
    simp_rw [hH_eval]
    refine
      { nonneg := fun _ ↦ Real.sqrt_nonneg _
        map_zero := by simp [directSumNorm_def]
        weakLsc := by
          rw [TauCeti.isWeakSeqLowerSemicontinuous_iff]
          intro x u hu
          by_contra! hlt
          set L : EReal := liminf (fun n ↦ (Real.sqrt (directSumNorm (u n)) : EReal)) atTop
          have hL_nn : 0 ≤ L := le_liminf_of_le (by isBoundedDefault)
            (Eventually.of_forall fun _ ↦ EReal.coe_nonneg.mpr (Real.sqrt_nonneg _))
          have hL_ne_top : L ≠ ⊤ := (hlt.trans_le (EReal.coe_lt_top _).le).ne
          lift L to ℝ using ⟨hL_ne_top, ne_of_gt ((EReal.bot_lt_coe 0).trans_le hL_nn)⟩ with r₀ hr₀
          have hr₀_lt : r₀ < Real.sqrt (directSumNorm x) :=
            EReal.coe_lt_coe_iff.mp (hr₀.symm ▸ hlt)
          let r : ℝ := (r₀ + Real.sqrt (directSumNorm x)) / 2
          have hL_lt_r : L < (r : EReal) := by
            rw [← hr₀, EReal.coe_lt_coe_iff]
            dsimp only [r]
            linarith
          have hfreq : ∃ᶠ n in atTop,
              (Real.sqrt (directSumNorm (u n)) : EReal) < (r : EReal) :=
            frequently_lt_of_liminf_lt (by isBoundedDefault) hL_lt_r
          obtain ⟨φ, hφ, hφ_lt⟩ := extraction_of_frequently_atTop hfreq
          have hr_pos : 0 < r :=
            lt_of_le_of_lt (Real.sqrt_nonneg _) (EReal.coe_lt_coe_iff.mp (hφ_lt 0))
          have hsub_le : ∀ k, (directSumNorm (u (φ k)) : EReal) ≤ ((r ^ 2 : ℝ) : EReal) :=
            fun k ↦ EReal.coe_le_coe_iff.mpr
              ((Real.sqrt_le_iff.mp (EReal.coe_lt_coe_iff.mp (hφ_lt k)).le).2)
          have hbase := TauCeti.isWeakSeqLowerSemicontinuous_iff.mp
            (penaltyAssump_directSumNorm S_ρ).weakLsc (hu.comp hφ.tendsto_atTop)
          have hlim_le : liminf (fun k ↦ (directSumNorm (u (φ k)) : EReal)) atTop ≤
              ((r ^ 2 : ℝ) : EReal) :=
            Filter.liminf_le_of_frequently_le (Eventually.of_forall hsub_le).frequently
          have hfx_sq : Real.sqrt (directSumNorm x) ≤ r :=
            Real.sqrt_le_iff.mpr ⟨hr_pos.le, EReal.coe_le_coe_iff.mp (hbase.trans hlim_le)⟩
          dsimp only [r] at hfx_sq
          linarith
        coercive := by
          rw [TauCeti.isNormCoercive_iff]
          intro t
          by_cases ht : t < 0
          · refine (Metric.isBounded_closedBall (x := (0 : _)) (r := 0)).subset fun x hx ↦ ?_
            exact False.elim (ht.not_ge (Real.sqrt_nonneg _ |>.trans (EReal.coe_le_coe_iff.mp hx)))
          · have ht_nn : 0 ≤ t := not_lt.mp ht
            refine (TauCeti.isNormCoercive_iff.mp
              (penaltyAssump_directSumNorm S_ρ).coercive (t ^ 2)).subset fun x hx ↦ ?_
            exact EReal.coe_le_coe_iff.mpr
              ((Real.sqrt_le_iff.mp (EReal.coe_le_coe_iff.mp hx)).2)
        tendsto_zero_of_tendsto_zero := fun u hu ↦ by
          have hsq : Tendsto (fun n ↦ directSumNorm (u n)) atTop (𝓝 0) := by
            have h := (hu.pow 2).congr fun n ↦
              Real.sq_sqrt ((penaltyAssump_directSumNorm S_ρ).nonneg (u n))
            simpa only [zero_pow two_ne_zero] using h
          exact (penaltyAssump_directSumNorm S_ρ).tendsto_zero_of_tendsto_zero u hsq }
  let s : ℝ → ℝ → ℝ := fun ξ _ ↦ ξ
  let f₀ : ℝ → EReal := fun _ ↦ 0
  let g : ℝ → ℝ := fun u ↦ -2 * u
  have hs : SolutionMapAssump s :=
    { measurable_fst := fun _ ↦ measurable_id
      weak_tendsto := fun hξ _ ↦ tendsto_toWeakSpace_real_iff.mpr hξ }
  have hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)) :=
    { proper_f₀ := TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot 0, 0, EReal.coe_ne_top 0⟩
      weakLsc_f₀ := TauCeti.isWeakSeqLowerSemicontinuous_const 0
      weakLsc_g := by
        let gCLM : StrongDual ℝ ℝ := (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
        rw [show (fun u : ℝ ↦ (g u : EReal)) = fun u ↦ (gCLM u : EReal) by ext u; simp [g, gCLM]]
        exact TauCeti.isWeakSeqLowerSemicontinuous_coe_strongDual gCLM }
  have hgrowth : GrowthAssump g s :=
    ⟨⟨fun _ ↦ 2, fun _ _ ↦ by norm_num, fun ξ _ ↦ by
      simp only [g, s, abs_mul, abs_neg, abs_two, Real.norm_eq_abs, le_rfl]⟩⟩
  refine ⟨μ, S_set, hS, hμ_univ ▸ ENNReal.one_lt_top, hid_mem2, ρ_ε, ιW, H_T, hρ_sub,
    lp.surjective_inclusionInDoubleDual (by norm_num) (by norm_num),
    hιW_comp, hιW_inj, hdisj, isClosed_singleton, convex_singleton 0, isBounded_singleton,
    singleton_nonempty 0, hs, hs.toWeakSolutionMapAssump μ, hfg, hgrowth,
    smoothingKernelAssump_chenMangasarian, ⟨Real.sqrt_nonneg _, by
      dsimp only [H_T]
      rw [enrichedDirectSumPenalty_zero hS hιW_inj hdisj h0_inj h0_disj, Real.sqrt_zero]⟩,
    hH_penalty, ?_⟩
  rintro ⟨zStar, -, γStar, tStar, -, hmin⟩
  set D_t := (enrichedRange hS ιW S_ρ : Set (Lp ℝ 2 μ)) ∩
    {t | ρ_ε + t ∈ probDensityLpSubSet μ 2 S_set}
  let C_sm : ℝ := 2 * smoothPosPart chenMangasarianKernel 1 0
  let vStar := smoothedDistCorruptedRockafellian μ 2 S_set chenMangasarianKernel 1 2 1
    f₀ g s ρ_ε H_T D_t ((zStar, γStar), tStar)
  have hvStar_ne_bot : vStar ≠ ⊥ := by
    rw [show vStar = smoothedDistCorruptedRockafellian μ 2 S_set chenMangasarianKernel 1 2 1
      f₀ g s ρ_ε H_T D_t ((zStar, γStar), tStar) from rfl, smoothedDistCorruptedRockafellian_def]
    dsimp only [f₀]
    have add_ne_bot : ∀ {a b : EReal}, a ≠ ⊥ → b ≠ ⊥ → a + b ≠ ⊥ :=
      fun ha hb ↦ EReal.add_ne_bot_iff.mpr ⟨ha, hb⟩
    have hI_ne_bot : ∀ x : ℝ≥0∞, (2 : EReal) * (x : EReal) ≠ ⊥ := fun x ↦ ne_of_gt
      ((EReal.bot_lt_coe 0).trans_le
        (mul_nonneg (EReal.coe_nonneg.mpr (by norm_num)) (EReal.coe_ennreal_nonneg x)))
    exact add_ne_bot
      (add_ne_bot
        (add_ne_bot (add_ne_bot (EReal.coe_ne_bot 0) (EReal.coe_ne_bot γStar)) (hI_ne_bot _))
        (EReal.coe_ne_bot (1 * H_T tStar)))
      (TauCeti.erealIndicator_ne_bot D_t tStar)
  have h0_Dt : (0 : Lp ℝ 2 μ) ∈ D_t := by
    refine ⟨(enrichedRange hS ιW S_ρ).zero_mem, ?_⟩
    change ρ_ε + 0 ∈ probDensityLpSubSet μ 2 S_set
    rw [add_zero]
    exact probDensitySubSet_subset_probDensityLpSubSet hρ_sub
  have hle0 : vStar ≤ smoothedDistCorruptedRockafellian μ 2 S_set chenMangasarianKernel 1 2 1
      f₀ g s ρ_ε H_T D_t ((0, 0), 0) :=
    hmin 0 (mem_singleton 0) 0 0
  have hval0_lt_top : smoothedDistCorruptedRockafellian μ 2 S_set chenMangasarianKernel 1 2 1
      f₀ g s ρ_ε H_T D_t ((0, 0), 0) < ⊤ := by
    rw [smoothedDistCorruptedRockafellian_def, TauCeti.erealIndicator_of_mem h0_Dt, add_zero]
    have hint0 : IntegrableOn
        (fun ξ ↦ smoothPosPart chenMangasarianKernel 1 (g (s ξ 0) - 0) * ((ρ_ε + 0) ξ))
        S_set μ := by
      have hmeas : Measurable (fun ξ : ℝ ↦ g (s ξ 0)) := measurable_const.mul measurable_id
      have hint' := integrableOn_smoothPosPart_mul_dist (μ := μ) (q := 2) (q' := 2)
        (hμ_univ ▸ ENNReal.one_lt_top) smoothingKernelAssump_chenMangasarian zero_lt_one hgrowth
        0 0 hmeas (hid_mem2.toLp id) (ae_restrict_of_ae (MemLp.coeFn_toLp hid_mem2)) (ρ_ε + 0)
      simpa only [add_zero] using hint'
    have hnn0 : 0 ≤ᵐ[μ.restrict S_set] fun ξ ↦
        smoothPosPart chenMangasarianKernel 1 (g (s ξ 0) - 0) * ((ρ_ε + 0) ξ) := by
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_add ρ_ε 0),
        ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 μ),
        ae_restrict_of_ae (mem_probDensitySubSet_iff.mp hρ_sub).1] with ξ hadd hz hρnn
      rw [hadd, Pi.add_apply, hz, Pi.zero_apply, add_zero]
      exact mul_nonneg (smoothPosPart_nonneg smoothingKernelAssump_chenMangasarian zero_lt_one _)
        hρnn
    rw [← ofReal_integral_eq_lintegral_ofReal hint0 hnn0, EReal.coe_ennreal_ofReal,
      max_eq_left (integral_nonneg_of_ae hnn0)]
    simp only [f₀, ← EReal.coe_mul]
    exact EReal.coe_lt_top _
  lift vStar to ℝ using ⟨(hle0.trans_lt hval0_lt_top).ne, hvStar_ne_bot⟩ with r hr
  obtain ⟨m, hm⟩ := exists_nat_ge (max 0 (C_sm + Real.sqrt ‖v_ρ‖ - r + 1))
  let k : ℕ := 2 * (m + 39)
  let n : ℕ := m + 40
  have hn40 : 40 ≤ n := by omega
  have hk_eq : k + 2 = 2 * n := by omega
  have hk_le : (k + 1 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ 2 * n)
  let w_k : lp (fun _ : ℕ ↦ ℝ) 2 := ((k + 1 : ℝ) * c (k + 1)) • lp.single 2 k 1
  let v_neg : S_ρ := ⟨-v_ρ, Submodule.neg_mem _ (by
    dsimp only [S_ρ]; rw [densitySpanSubmodule_def]; exact Submodule.subset_span (mem_singleton _))⟩
  let p_k : lp (fun _ : ℕ ↦ ℝ) 2 × S_ρ × Lp ℝ 2 (μ.restrict S_setᶜ) := (w_k, v_neg, 0)
  let t_k : Lp ℝ 2 μ := enrichedEmbedCLM hS ιW S_ρ p_k
  have hDw : D w_k = c (k + 1) • lp.single 2 k 1 := by
    ext j
    simp only [D, lp.diagonalCLM_apply, w_k, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.coeFn_single, d, lp.ofAntitone_apply, c_d]
    by_cases hjk : j = k
    · subst hjk
      simp only [Pi.single_eq_same, mul_one]
      push_cast
      rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    · simp [hjk]
  have hιW_w : ιW w_k = c (k + 1) • b (k + 1) := by
    change J (D w_k) = c (k + 1) • b (k + 1)
    rw [hDw, map_smul, hV.linearIsometry_apply_single]
    change c (k + 1) • ((1 : ℝ) • b (k + 1)) = c (k + 1) • b (k + 1)
    rw [one_smul]
  have htarget_ae : ((ρ_ε + t_k : Lp ℝ 2 μ) : ℝ → ℝ) =ᵐ[μ]
      ({(2 : ℝ) ^ (k + 1)} : Set ℝ).indicator fun _ ↦ (9 : ℝ) ^ (k + 2) / 8 := by
    have h1 := enrichedEmbedCLM_restrict_ae hS ιW S_ρ w_k v_neg 0
    have h2 : (v_ρ : ℝ → ℝ) =ᵐ[μ.restrict S_set] (ρ_ε : ℝ → ℝ) :=
      LpToLpRestrictCLM_coeFn ℝ S_set ρ_ε
    have h3 : (ιW w_k : ℝ → ℝ) =ᵐ[μ.restrict S_set]
        ({(2 : ℝ) ^ (k + 1)} : Set ℝ).indicator fun _ ↦ (9 : ℝ) ^ (k + 2) / 8 := by
      rw [hιW_w]
      filter_upwards [Lp.coeFn_smul (c (k + 1)) (b (k + 1)),
        indicatorConstLp_coeFn (p := (2 : ℝ≥0∞))
          (hs := measurableSet_singleton ((2 : ℝ) ^ (k + 1)))
          (hμs := measure_ne_top _ _) (c := c (k + 1))] with ξ hsm hb'
      rw [hsm, Pi.smul_apply, smul_eq_mul, hb']
      by_cases hmem : ξ ∈ ({(2 : ℝ) ^ (k + 1)} : Set ℝ)
      · rw [indicator_of_mem hmem, indicator_of_mem hmem, Real.mul_self_sqrt (by positivity)]
      · simp [indicator_of_notMem hmem]
    have h4 : ((ρ_ε + t_k : Lp ℝ 2 μ) : ℝ → ℝ) =ᵐ[μ.restrict S_set]
        ({(2 : ℝ) ^ (k + 1)} : Set ℝ).indicator fun _ ↦ (9 : ℝ) ^ (k + 2) / 8 := by
      filter_upwards [ae_mono Measure.restrict_le_self (Lp.coeFn_add ρ_ε t_k),
        h1, Lp.coeFn_add (ιW w_k) (v_neg : Lp ℝ 2 (μ.restrict S_set)),
        Lp.coeFn_neg v_ρ, h2, h3] with ξ hadd ht1 hsum hvneg hvρ hιw
      rw [hadd, Pi.add_apply, ht1, hsum, Pi.add_apply]
      change ρ_ε ξ + (ιW w_k ξ + (-v_ρ) ξ) = _
      rw [hvneg, Pi.neg_apply, hvρ, ← hιw]
      ring
    simpa only [S_set, Measure.restrict_univ] using h4
  have htk_mem : t_k ∈ D_t := by
    refine ⟨mem_enrichedRange_iff.mpr ⟨p_k, rfl⟩, ?_⟩
    refine mem_probDensityLpSubSet_iff.mpr ⟨?_, ?_, ?_⟩
    · filter_upwards [htarget_ae] with ξ hξ
      rw [hξ]; exact indicator_nonneg (fun _ _ ↦ by positivity) ξ
    · rw [show S_set = univ from rfl, compl_univ, Measure.restrict_empty, Filter.EventuallyEq,
        ae_zero]
      exact eventually_bot
    · rw [show S_set = univ from rfl, Measure.restrict_univ, integral_congr_ae htarget_ae,
        integral_indicator (measurableSet_singleton _), setIntegral_const, smul_eq_mul,
        Measure.real, hμ_pt (k + 1), hw_real (k + 1)]
      exact div_mul_div_cancel₀ (by positivity) |>.trans (div_self (by positivity))
  let γ_k : ℝ := -(2 : ℝ) ^ (k + 2)
  have hI_k : ∫⁻ ξ in S_set, ENNReal.ofReal
      (smoothPosPart chenMangasarianKernel 1 (g (s ξ 0) - γ_k) * ((ρ_ε + t_k) ξ)) ∂μ =
      ENNReal.ofReal (smoothPosPart chenMangasarianKernel 1 0) := by
    have hae : (fun ξ ↦ ENNReal.ofReal
        (smoothPosPart chenMangasarianKernel 1 (g (s ξ 0) - γ_k) * ((ρ_ε + t_k) ξ))) =ᵐ[
        μ.restrict S_set]
        fun ξ ↦ ENNReal.ofReal (smoothPosPart chenMangasarianKernel 1 0 *
          (({(2 : ℝ) ^ (k + 1)} : Set ℝ).indicator (fun _ ↦ (9 : ℝ) ^ (k + 2) / 8) ξ)) := by
      filter_upwards [ae_mono Measure.restrict_le_self htarget_ae] with ξ hξ
      rw [hξ]
      by_cases hmem : ξ ∈ ({(2 : ℝ) ^ (k + 1)} : Set ℝ)
      · rw [mem_singleton_iff] at hmem
        have harg : g (s ξ 0) - γ_k = 0 := by
          dsimp only [g, s, γ_k]
          rw [hmem, pow_succ']
          ring
        rw [harg]
      · simp [indicator_of_notMem hmem]
    rw [lintegral_congr_ae hae, show S_set = univ from rfl, Measure.restrict_univ]
    have hnn_ind : 0 ≤ᵐ[μ] fun ξ ↦ smoothPosPart chenMangasarianKernel 1 0 *
        (({(2 : ℝ) ^ (k + 1)} : Set ℝ).indicator (fun _ ↦ (9 : ℝ) ^ (k + 2) / 8) ξ) :=
      Eventually.of_forall fun ξ ↦ mul_nonneg
        (smoothPosPart_nonneg smoothingKernelAssump_chenMangasarian zero_lt_one 0)
        (indicator_nonneg (fun _ _ ↦ by positivity) ξ)
    have hint_ind : Integrable (fun ξ ↦ smoothPosPart chenMangasarianKernel 1 0 *
        (({(2 : ℝ) ^ (k + 1)} : Set ℝ).indicator (fun _ ↦ (9 : ℝ) ^ (k + 2) / 8) ξ)) μ :=
      ((integrable_const ((9 : ℝ) ^ (k + 2) / 8)).indicator (measurableSet_singleton _)).const_mul
        _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_ind hnn_ind, integral_const_mul,
      integral_indicator (measurableSet_singleton _), setIntegral_const, smul_eq_mul,
      Measure.real, hμ_pt (k + 1), hw_real (k + 1),
      div_mul_div_cancel₀ (by positivity), div_self (by positivity), mul_one]
  have hnorm_wk : ‖w_k‖ = (k + 1 : ℝ) * c (k + 1) := by
    dsimp only [w_k]
    rw [norm_smul, lp.norm_single (E := fun _ : ℕ ↦ ℝ) (p := 2) (by norm_num) k 1, norm_one,
      mul_one, Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))]
  have hc_le : c (k + 1) ≤ (3 : ℝ) ^ (k + 2) := by
    dsimp only [c]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hpow9 : ((9 : ℝ) ^ (k + 2)) = ((3 : ℝ) ^ (k + 2)) ^ 2 := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 (k + 2), pow_mul]
    rw [hpow9]
    exact div_le_self (by positivity) (by norm_num)
  have hH_le : H_T t_k ≤ (2 * (n : ℝ)) * 3 ^ n + Real.sqrt ‖v_ρ‖ := by
    rw [show t_k = enrichedEmbedCLM hS ιW S_ρ p_k from rfl, hH_eval p_k, directSumNorm_def]
    dsimp only [p_k]
    rw [norm_zero, add_zero, hnorm_wk, show ‖v_neg‖ = ‖-v_ρ‖ from rfl, norm_neg]
    have hsqrt_add : Real.sqrt ((k + 1 : ℝ) * c (k + 1) + ‖v_ρ‖) ≤
        Real.sqrt ((k + 1 : ℝ) * c (k + 1)) + Real.sqrt ‖v_ρ‖ :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by
        have h1 := Real.sqrt_nonneg ((k + 1 : ℝ) * c (k + 1))
        have h2 := Real.sqrt_nonneg ‖v_ρ‖
        rw [add_sq, Real.sq_sqrt (mul_nonneg (by positivity) (Real.sqrt_nonneg _)),
          Real.sq_sqrt (norm_nonneg _)]
        nlinarith⟩
    have hsqrt_prod : Real.sqrt ((k + 1 : ℝ) * c (k + 1)) ≤ (2 * (n : ℝ)) * 3 ^ n := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      calc (k + 1 : ℝ) * c (k + 1)
          ≤ (2 * (n : ℝ)) * (3 : ℝ) ^ (k + 2) := mul_le_mul hk_le hc_le (Real.sqrt_nonneg _)
            (by positivity)
        _ = (2 * (n : ℝ)) * ((3 : ℝ) ^ n) ^ 2 := by rw [hk_eq, mul_comm 2 n, pow_mul]
        _ ≤ (2 * (n : ℝ)) ^ 2 * ((3 : ℝ) ^ n) ^ 2 := by
            have h2n : (1 : ℝ) ≤ 2 * (n : ℝ) := by
              have : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn40
              linarith
            have h2n_sq : (2 * (n : ℝ)) ≤ (2 * (n : ℝ)) ^ 2 := by
              rw [sq]; exact le_mul_of_one_le_left (by positivity) h2n
            exact mul_le_mul_of_nonneg_right h2n_sq (sq_nonneg _)
        _ = ((2 * (n : ℝ)) * 3 ^ n) ^ 2 := (mul_pow _ _ 2).symm
    linarith
  have h3pow_ge : (n : ℝ) ≤ (3 : ℝ) ^ n := by
    clear hI_k htarget_ae htk_mem hH_le hmin hm hle0 hvStar_ne_bot hval0_lt_top
    induction n with
    | zero => simp
    | succ d ih =>
      rw [Nat.cast_add, Nat.cast_one, pow_succ]
      have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      linarith
  have hγ_eq : γ_k = -(4 : ℝ) ^ n := by
    dsimp only [γ_k]
    rw [hk_eq, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
  have hcomp := four_pow_ge_linear_mul_three_pow hn40
  have hval_k : smoothedDistCorruptedRockafellian μ 2 S_set chenMangasarianKernel 1 2 1
      f₀ g s ρ_ε H_T D_t ((0, γ_k), t_k) =
      ((γ_k + C_sm + H_T t_k : ℝ) : EReal) := by
    rw [smoothedDistCorruptedRockafellian_def, TauCeti.erealIndicator_of_mem htk_mem, add_zero,
      hI_k, EReal.coe_ennreal_ofReal,
      max_eq_left (smoothPosPart_nonneg smoothingKernelAssump_chenMangasarian zero_lt_one 0)]
    simp only [f₀, zero_add, one_mul, C_sm, ← EReal.coe_mul, ← EReal.coe_add]
  have hmin_k : (r : EReal) ≤ smoothedDistCorruptedRockafellian μ 2 S_set
      chenMangasarianKernel 1 2 1 f₀ g s ρ_ε H_T D_t ((0, γ_k), t_k) := by
    rw [hr]
    exact hmin 0 (mem_singleton 0) γ_k t_k
  rw [hval_k, EReal.coe_le_coe_iff] at hmin_k
  have hm_le : C_sm + Real.sqrt ‖v_ρ‖ - r + 1 ≤ (m : ℝ) := (le_max_right _ _).trans hm
  have hnr : (n : ℝ) ≤ 4 ^ n - (2 * (n : ℝ)) * 3 ^ n := by linarith
  linarith [show (n : ℝ) = (m : ℝ) + 40 by dsimp only [n]; push_cast; ring]

end BoundedZUnboundedGCounterexample

end Papers.arxiv_2604_00226
