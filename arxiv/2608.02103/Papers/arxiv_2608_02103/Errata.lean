module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, Paulina Halwas, Ell
   Ari Nitsche, Ángel Morán Ledezma, "$p$-Adic Diffusion and Random Walks on $[0, 1]$",
   arXiv:2608.02103, https://arxiv.org/abs/2608.02103. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2608_02103.BreadthwiseAlgorithm
public import Papers.arxiv_2608_02103.BreadthwiseDecomposition
public import Papers.arxiv_2608_02103.FiniteApprox
public import Papers.arxiv_2608_02103.KernelSemigroup
public import Papers.arxiv_2608_02103.KozyrevWavelets
public import Papers.arxiv_2608_02103.MonnaMap
public import Papers.arxiv_2608_02103.MonnaMeasure
public import Papers.arxiv_2608_02103.PadicDiffusion
public import Papers.arxiv_2608_02103.PadicPullbackProcess
public import Papers.arxiv_2608_02103.Wavelets

import PaperLib.NumberTheory.Padics.DigitPeriodicity
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2608.02103v2`

Formalizes concrete counterexamples on canonical paper carriers for the statement discrepancies
recorded in `README.md#formalization-notes` against
`Graphons_clean_arXiv_v2.tex` (`arXiv:2608.02103v2`), under
standard Lean axioms:

1. **Lemma 2.2 (`PropertiesMonna`, L332–333)**: complement image of a disc under the Monna map.
2. **Lemma 2.5 (`boundedOp`, L551–557) & Theorem 2.1 (`teo:2.1`, L586–599)**: discontinuity under
   $L^\infty$ + symmetry alone, and failure of PMP and transition measures for signed kernels.
3. **Theorem 3.1 (`teo 4.1`, L653–667) & Theorem 3.2 (L704–715)**: sign and scale index of
   eigenvalues, $L^1([0, 1])$ null-set dependence on $\{p^{-k}\}$, failure of $C([0, 1])$ Feller
   continuity for $D_f$, and 2-to-1 collision locus in the pull-back transition law.
4. **Definition 3.1 (L1224) & Proposition 3.1 (`eqn:2`, L1256, L1270)**: missing $n^4$ normalization
   factor in the cell-average transition rate.
5. **Section 4.1 (L1820–1826, L1841–1845) & Section 4.2 (`decompose`, L1945–1966)**: omitted
   coset shift sum, product aggregation, and off-by-one loop indexing.
-/

public section

namespace Papers.arxiv_2608_02103

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace unitInterval

noncomputable section

section Erratum1_MonnaComplement

/-- Counterexample to the literal complement image equality in Lemma 2.2 (`PropertiesMonna`, L332–
333): taking `p = 2` and the unit disc `ℤ_[2] ⊂ ℚ_[2]`, `x = (2 : ℚ_[2])⁻¹` lies outside `ℤ_[2]`
yet `monnaMap 2 x = 1 ∈ monnaMap 2 '' Set.range ((↑) : ℤ_[2] → ℚ_[2]) = [0, 1]`. -/
theorem erratum_monnaMap_compl_disc :
    (∀ z : ℤ_[2], (z : ℚ_[2]) ≠ (2 : ℚ_[2])⁻¹) ∧
      monnaMap 2 ((2 : ℚ_[2])⁻¹) = 1 ∧
      monnaMap 2 '' (Set.univ \ Set.range ((↑) : ℤ_[2] → ℚ_[2])) ≠
        Set.Ici (0 : ℝ) \ (monnaMap 2 '' Set.range ((↑) : ℤ_[2] → ℚ_[2])) := by
  have hx_not : ∀ z : ℤ_[2], (z : ℚ_[2]) ≠ (2 : ℚ_[2])⁻¹ := fun z hz ↦ by
    have hnorm := congrArg norm hz
    have hp : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 2))
    have hz1 : ‖(z : ℚ_[2])‖ ≤ 1 := z.2
    rw [norm_inv, hp, inv_inv] at hnorm
    linarith
  have hx_eval : monnaMap 2 ((2 : ℚ_[2])⁻¹) = 1 := by
    have hdig : ((1 : ℕ) : ℤ_[2]).digit 0 = 1 := by
      rw [PadicInt.digit_eq_appr_div, PadicInt.appr_natCast,
        Nat.mod_eq_of_lt (by norm_num : 1 < 2 ^ 1), pow_zero, Nat.div_one]
    have hrev : padicRevDigits 2 1 1 = 1 := by
      rw [padicRevDigits_def, Finset.sum_range_one, tsub_self, pow_zero, mul_one, hdig]
    have hm1 : monnaMap 2 (1 : ℚ_[2]) = 1 / 2 := by
      have hcoe := monnaMap_coe_padicInt 2 ((1 : ℕ) : ℤ_[2])
      rw [PadicInt.coe_natCast, Nat.cast_one] at hcoe
      rw [hcoe, monnaInt_natCast_eq_div 2 (by norm_num : 1 < 2 ^ 1), hrev]
      norm_num
    rw [show (2 : ℚ_[2])⁻¹ = ((2 : ℕ) : ℚ_[2]) ^ (-1 : ℤ) * (1 : ℚ_[2]) by norm_num,
      monnaMap_zpow_mul, hm1]
    norm_num
  have hneg1 : (monnaInt 2 (-1 : ℤ_[2]) : ℝ) = 1 := by
    have hinv := monnaInt_monnaIntInv 2 (1 : I)
    have himg : monnaIntInv 2 (1 : I) = (-1 : ℤ_[2]) := by
      rw [monnaIntInv_def]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (by simp) h
    rw [himg] at hinv
    exact congrArg Subtype.val hinv
  have hmemR : (1 : ℝ) ∈ monnaMap 2 '' Set.range ((↑) : ℤ_[2] → ℚ_[2]) :=
    ⟨((-1 : ℤ_[2]) : ℚ_[2]), ⟨-1, rfl⟩, by rw [monnaMap_coe_padicInt, hneg1]⟩
  refine ⟨hx_not, hx_eval, fun heq ↦ ?_⟩
  have hmemL : (1 : ℝ) ∈ monnaMap 2 '' (Set.univ \ Set.range ((↑) : ℤ_[2] → ℚ_[2])) :=
    ⟨(2 : ℚ_[2])⁻¹, ⟨trivial, by rintro ⟨z, hz⟩; exact hx_not z hz⟩, hx_eval⟩
  rw [heq] at hmemL
  exact hmemL.2 hmemR

end Erratum1_MonnaComplement

section Erratum2_KernelOperatorAndSemigroup

/-- Symmetric, non-negative, bounded Borel kernel equal to `1` across `{x < 1/2}` and `{1/2 ≤ x}`
and `0` elsewhere. -/
def erratumJumpKernel (q : I × I) : ℝ :=
  if ((q.1 : ℝ) < 1 / 2 ∧ 1 / 2 ≤ (q.2 : ℝ)) ∨ (1 / 2 ≤ (q.1 : ℝ) ∧ (q.2 : ℝ) < 1 / 2)
  then 1 else 0

/-- `erratumJumpKernel` is Borel measurable on `[0, 1]^2`. -/
lemma measurable_erratumJumpKernel : Measurable erratumJumpKernel := by
  have hc1 : Measurable fun q : I × I ↦ (q.1 : ℝ) :=
    (continuous_subtype_val.comp continuous_fst).measurable
  have hc2 : Measurable fun q : I × I ↦ (q.2 : ℝ) :=
    (continuous_subtype_val.comp continuous_snd).measurable
  have hs : MeasurableSet
      {q : I × I | ((q.1 : ℝ) < 1 / 2 ∧ 1 / 2 ≤ (q.2 : ℝ)) ∨
        (1 / 2 ≤ (q.1 : ℝ) ∧ (q.2 : ℝ) < 1 / 2)} :=
    ((measurableSet_lt hc1 measurable_const).inter (measurableSet_le measurable_const hc2)).union
      ((measurableSet_le measurable_const hc1).inter (measurableSet_lt hc2 measurable_const))
  exact Measurable.ite hs measurable_const measurable_const

/-- `erratumJumpKernel` is symmetric. -/
lemma erratumJumpKernel_symm (x y : I) :
    erratumJumpKernel (x, y) = erratumJumpKernel (y, x) := by
  simp only [erratumJumpKernel]
  refine if_congr ?_ rfl rfl
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h2, h1⟩

/-- `erratumJumpKernel` is everywhere bounded by `1`. -/
lemma erratumJumpKernel_bound (q : I × I) : |erratumJumpKernel q| ≤ 1 := by
  dsimp only [erratumJumpKernel]
  split_ifs <;> norm_num

/-- Counterexample to Lemma 2.5 (`boundedOp`, L551–557): a measurable, symmetric, non-negative,
bounded kernel need not map `C([0, 1], ℝ)` into `C([0, 1], ℝ)`. -/
theorem erratum_lemma2_5_discontinuous :
    ¬ Continuous (kernelOp erratumJumpKernel (fun y : I ↦ (y : ℝ))) := by
  intro hcont
  let S : Set I := {y : I | (3 / 4 : ℝ) ≤ (y : ℝ)}
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_subtype_val.measurable
  have hS_img : Subtype.val '' S = Set.Icc (3 / 4 : ℝ) 1 := by
    ext y
    simp only [S, Set.mem_image, Set.mem_ofPred_eq, Set.mem_Icc, Subtype.exists]
    exact ⟨fun ⟨z, ⟨_, hz1⟩, hz_ge, hzy⟩ ↦ ⟨hzy ▸ hz_ge, hzy ▸ hz1⟩,
      fun ⟨hy0, hy1⟩ ↦ ⟨y, ⟨by linarith, hy1⟩, hy0, rfl⟩⟩
  have hvol : volume.real S = 1 / 4 := by
    rw [Measure.real, unitInterval.volume_apply, hS_img, Real.volume_Icc]
    norm_num
  have hlo : ∀ x : I, (x : ℝ) < 1 / 2 →
      (1 / 16 : ℝ) ≤ kernelOp erratumJumpKernel (fun y : I ↦ (y : ℝ)) x := by
    intro x hx
    have hint1 : Integrable (S.indicator fun _ : I ↦ (1 / 4 : ℝ)) (volume : Measure I) :=
      (integrable_const _).indicator hS
    have hint2 : Integrable (fun y : I ↦ erratumJumpKernel (x, y) * ((y : ℝ) - (x : ℝ)))
        (volume : Measure I) := by
      have hmeas : Measurable fun y : I ↦ erratumJumpKernel (x, y) * ((y : ℝ) - (x : ℝ)) :=
        (measurable_erratumJumpKernel.comp (measurable_const.prodMk measurable_id)).mul
          (continuous_subtype_val.measurable.sub measurable_const)
      refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hxy : |(y : ℝ) - (x : ℝ)| ≤ 1 := abs_le.mpr
        ⟨by linarith [x.2.2, y.2.1], by linarith [x.2.1, y.2.2]⟩
      calc |erratumJumpKernel (x, y)| * |(y : ℝ) - (x : ℝ)|
          ≤ 1 * 1 := by gcongr; exact erratumJumpKernel_bound _
        _ = 1 := one_mul 1
    have hle : ∀ y : I,
        S.indicator (fun _ : I ↦ (1 / 4 : ℝ)) y ≤
          erratumJumpKernel (x, y) * ((y : ℝ) - (x : ℝ)) := by
      intro y
      by_cases hyS : y ∈ S
      · have hy34 : (3 / 4 : ℝ) ≤ (y : ℝ) := hyS
        have hw : erratumJumpKernel (x, y) = 1 := by
          dsimp only [erratumJumpKernel]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ⟨hx, by linarith⟩) h]
        rw [Set.indicator_of_mem hyS, hw, one_mul]
        linarith
      · rw [Set.indicator_of_notMem hyS]
        by_cases hy12 : (y : ℝ) < 1 / 2
        · have hw0 : erratumJumpKernel (x, y) = 0 := by
            dsimp only [erratumJumpKernel]
            rw [ite_eq_right_iff.mpr (by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith)]
          rw [hw0, zero_mul]
        · have hy_ge : 1 / 2 ≤ (y : ℝ) := not_lt.mp hy12
          have hw : erratumJumpKernel (x, y) = 1 := by
            dsimp only [erratumJumpKernel]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ⟨hx, hy_ge⟩) h]
          rw [hw, one_mul]
          linarith
    have hint_le := integral_mono hint1 hint2 hle
    rw [integral_indicator hS, setIntegral_const, smul_eq_mul, hvol] at hint_le
    rw [kernelOp_apply]
    linarith [hint_le]
  let x₀ : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hhi : kernelOp erratumJumpKernel (fun y : I ↦ (y : ℝ)) x₀ ≤ 0 := by
    rw [kernelOp_apply]
    refine integral_nonpos fun y ↦ ?_
    change erratumJumpKernel (x₀, y) * ((y : ℝ) - (x₀ : ℝ)) ≤ 0
    by_cases hy : (y : ℝ) < 1 / 2
    · have hw1 : erratumJumpKernel (x₀, y) = 1 := by
        dsimp only [erratumJumpKernel, x₀]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr ⟨le_rfl, hy⟩) h
      rw [hw1, one_mul]
      change (y : ℝ) - (1 / 2 : ℝ) ≤ 0
      linarith
    · have hw0 : erratumJumpKernel (x₀, y) = 0 := by
        dsimp only [erratumJumpKernel, x₀]
        exact ite_eq_right_iff.mpr fun h ↦ by
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · change (1 / 2 : ℝ) < 1 / 2 at h1; linarith
          · exact absurd h2 hy
      rw [hw0, zero_mul]
  let seq : ℕ → I := fun n ↦
    ⟨1 / 2 - 1 / ((n : ℝ) + 4), by
      have : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have : 1 / ((n : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) this
      linarith, by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
      linarith⟩
  have htend_seq : Tendsto seq atTop (𝓝 x₀) := by
    rw [tendsto_subtype_rng]
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 4)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq, x₀] using tendsto_const_nhds.sub h0
  have htend_val := (hcont.tendsto x₀).comp htend_seq
  have hge : ∀ n : ℕ, (1 / 16 : ℝ) ≤ kernelOp erratumJumpKernel (fun y : I ↦ (y : ℝ)) (seq n) :=
    fun n ↦ hlo (seq n) (by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
      change 1 / 2 - 1 / ((n : ℝ) + 4) < 1 / 2
      linarith)
  have hlim : (1 / 16 : ℝ) ≤ kernelOp erratumJumpKernel (fun y : I ↦ (y : ℝ)) x₀ :=
    ge_of_tendsto htend_val (Eventually.of_forall hge)
  linarith

/-- Constant signed kernel `-1` on `[0, 1] × [0, 1]`. -/
abbrev erratumNegConstKernel (_ : I × I) : ℝ := -1

private lemma integral_unitInterval_coe : ∫ y : I, (y : ℝ) = 1 / 2 := by
  have hcoe : ∫ y : I, (y : ℝ) = ∫ y in Set.Icc (0 : ℝ) 1, y ∂volume := by
    have hmp := unitInterval.measurePreserving_coe.map_eq
    have him := unitInterval.measurableEmbedding_coe.integral_map
      (μ := (volume : Measure I)) (fun y : ℝ ↦ y)
    rw [hmp] at him
    exact him.symm
  rw [hcoe, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_id]
  norm_num

/-- Counterexample to the proof and conclusion of Theorem 2.1 (`teo:2.1`, L586–599) when kernel
non-negativity is omitted: `w ≡ -1` is smooth, bounded, and symmetric, yet violates the positive
maximum principle on `u(x) = 1 - x` and admits no positive representing measure for `e^{t 𝒲}` on
`u₀(x) = x` at `t = 1`. -/
theorem erratum_theorem2_1_signed_kernel :
    (∀ x y, erratumNegConstKernel (x, y) = erratumNegConstKernel (y, x)) ∧
      (∀ q, |erratumNegConstKernel q| ≤ 1) ∧
      (let u : C(I, ℝ) := ⟨fun x ↦ 1 - (x : ℝ), continuous_const.sub continuous_subtype_val⟩
       (∀ y : I, u y ≤ u 0) ∧ 0 ≤ u 0 ∧ 0 < kernelOp erratumNegConstKernel u 0) ∧
      (let u₀ : C(I, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
       let W := kernelOpCLMOfContinuous (w := erratumNegConstKernel) continuous_const
       (∀ y : I, 0 ≤ u₀ y) ∧
         (NormedSpace.exp (1 • W) u₀) 0 < 0 ∧
         ∀ μ : Measure I, (NormedSpace.exp (1 • W) u₀) 0 ≠ ∫ y : I, u₀ y ∂μ) := by
  have hsymm : ∀ x y : I, erratumNegConstKernel (x, y) = erratumNegConstKernel (y, x) :=
    fun _ _ ↦ rfl
  have hbdd : ∀ q : I × I, |erratumNegConstKernel q| ≤ 1 := fun _ ↦ by
    norm_num [erratumNegConstKernel]
  have hpmp :
      let u : C(I, ℝ) := ⟨fun x ↦ 1 - (x : ℝ), continuous_const.sub continuous_subtype_val⟩
      (∀ y : I, u y ≤ u 0) ∧ 0 ≤ u 0 ∧ 0 < kernelOp erratumNegConstKernel u 0 := by
    intro u
    refine ⟨fun y ↦ by dsimp [u]; linarith [y.2.1], by simp [u], ?_⟩
    have heq : kernelOp erratumNegConstKernel u 0 = ∫ y : I, (y : ℝ) := by
      rw [kernelOp_apply]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp [erratumNegConstKernel, u]
    rw [heq, integral_unitInterval_coe]
    norm_num
  refine ⟨hsymm, hbdd, hpmp, ?_⟩
  intro u₀ W
  have hu0_nonneg : ∀ y : I, 0 ≤ u₀ y := fun y ↦ y.2.1
  let v₀ : C(I, ℝ) := ⟨fun x ↦ (x : ℝ) - 1 / 2, continuous_subtype_val.sub continuous_const⟩
  have hi_val : Integrable (fun y : I ↦ (y : ℝ)) :=
    continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_neg : Integrable (fun y : I ↦ -((y : ℝ) - 1 / 2)) :=
    (continuous_subtype_val.sub continuous_const).neg.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hv₀_eig : W v₀ = v₀ := by
    ext x
    dsimp only [W]
    rw [kernelOpCLMOfContinuous_apply (w := erratumNegConstKernel) continuous_const,
      kernelOp_apply]
    have hint_y : ∫ y : I, ((y : ℝ) - 1 / 2) = 0 := by
      rw [integral_sub hi_val (integrable_const _), integral_unitInterval_coe]
      simp
    have hfun : (fun y : I ↦ erratumNegConstKernel (x, y) * (v₀ y - v₀ x)) =
        fun y : I ↦ -((y : ℝ) - 1 / 2) + ((x : ℝ) - 1 / 2) := funext fun y ↦ by
      simp [erratumNegConstKernel, v₀]
    rw [hfun, integral_add hi_neg (integrable_const _),
      integral_neg, hint_y, neg_zero, zero_add, integral_const]
    simp [v₀]
  have hW_one : W 1 = 0 := by
    ext x
    dsimp only [W]
    rw [kernelOpCLMOfContinuous_apply (w := erratumNegConstKernel) continuous_const]
    simp [kernelOp_apply]
  have hdecomp : u₀ = v₀ + (1 / 2 : ℝ) • (1 : C(I, ℝ)) := by
    ext x; simp [u₀, v₀]
  have hexp_v₀ : NormedSpace.exp (1 • W) v₀ = Real.exp 1 • v₀ := by
    have heq : (1 • W) v₀ = (1 : ℝ) • v₀ := by simp [hv₀_eig]
    simpa [Real.exp_eq_exp_ℝ] using ContinuousLinearMap.exp_apply_of_apply_eq_smul (1 • W) heq
  have hexp_one : NormedSpace.exp (1 • W) (1 : C(I, ℝ)) = 1 :=
    ContinuousLinearMap.exp_apply_of_apply_eq_zero (by simp [hW_one])
  have hneg : (NormedSpace.exp (1 • W) u₀) 0 < 0 := by
    rw [hdecomp, map_add, map_smul, hexp_v₀, hexp_one]
    have heval : (Real.exp 1 • v₀ + (1 / 2 : ℝ) • (1 : C(I, ℝ))) 0 = (1 - Real.exp 1) / 2 := by
      simp [v₀]; ring
    rw [heval]
    have hexp1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    linarith
  refine ⟨hu0_nonneg, hneg, fun μ heq ↦ ?_⟩
  have hnonneg : 0 ≤ ∫ y : I, u₀ y ∂μ := integral_nonneg hu0_nonneg
  linarith [heq]

end Erratum2_KernelOperatorAndSemigroup

section Erratum3_WaveletsAndPullback

/-- Counterexample to the eigenvalue sign in Theorem 3.1 (`teo 4.1`, L659–665): for `p = 2` and
constant kernel `f ≡ 1`, `monnaKernelOpLp` acts on `ψ := haarWaveletBasisI 2 (some ⟨0, 0, 0⟩)`
by `-1 = -padicEigenvalue 2 (fun _ ↦ 1) 0`, not `+padicEigenvalue 2 (fun _ ↦ 1) 0`. -/
theorem erratum_theorem3_1_sign :
    let f : ℝ → ℝ := fun _ ↦ 1
    have hf : Summable fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ)) * |f ((2 : ℝ) ^ (-(k : ℤ)))| := by
      simpa [f, zpow_neg, zpow_natCast, inv_pow] using
        summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
    let ψ := haarWaveletBasisI 2 (some ⟨0, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩)
    monnaKernelOpLp 2 f hf ψ = ((-1 : ℝ) : ℂ) • ψ ∧
      padicEigenvalue 2 f 0 = 1 ∧
      monnaKernelOpLp 2 f hf ψ ≠ ((padicEigenvalue 2 f 0 : ℝ) : ℂ) • ψ := by
  intro f hf ψ
  have heig : padicEigenvalue 2 f 0 = 1 := by simp [padicEigenvalue_def, f]
  have hact := monnaKernelOpLp_haarWaveletBasisI 2 f hf 0 ⟨0, by norm_num⟩ ⟨0, by norm_num⟩
  change monnaKernelOpLp 2 f hf ψ = ((-padicEigenvalue 2 f 0 : ℝ) : ℂ) • ψ at hact
  rw [heig] at hact
  refine ⟨hact, heig, fun hbad ↦ ?_⟩
  rw [heig, hact] at hbad
  have hzero : (-2 : ℂ) • ψ = 0 := by
    have hdiff := sub_eq_zero.mpr hbad
    rw [← sub_smul] at hdiff
    convert hdiff using 2
    norm_num
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have h1 := (haarWaveletBasisI 2).orthonormal.norm_eq_one
      (some ⟨0, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩)
    change ‖ψ‖ = 1 at h1
    rw [h0, norm_zero] at h1
    norm_num at h1
  rcases smul_eq_zero.mp hzero with h2 | hψ0
  · norm_num at h2
  · exact hψ_ne hψ0

/-- Counterexample to the scale index in Theorem 3.1 (`teo 4.1`, L656–666): for `r = 1 > 0`,
`haarWavelet 2 1 0 1` takes a non-zero value strictly above `1`. -/
theorem erratum_theorem3_1_scale_index :
    ∃ x > (1 : ℝ), haarWavelet 2 1 0 1 x ≠ 0 :=
  haarWavelet_exists_gt_one_of_pos 2 zero_lt_one 0 ⟨0, by norm_num⟩

/-- Function supported on the Lebesgue-null set `{2 ^ (-k) | k ∈ ℕ}` with `f(2^(-k)) = 2^k`. -/
def erratumNullSpike (u : ℝ) : ℝ :=
  by classical exact if ∃ k : ℕ, u = (2 : ℝ) ^ (-(k : ℤ)) then u⁻¹ else 0

/-- Counterexample to the `L^1([0, 1], λ)` hypothesis of Theorem 3.1 (`teo 4.1`, L655): `f_null`
is a.e. `0` on `[0, 1]` (hence represents `0 ∈ L^1([0, 1], λ)`), yet its admissibility series
diverges and `padicEigenvalue 2 f_null 0 = 1 ≠ 0 = padicEigenvalue 2 0 0`. -/
theorem erratum_theorem3_1_null_set_dependence :
    erratumNullSpike =ᵐ[volume] (0 : ℝ → ℝ) ∧
      IntegrableOn erratumNullSpike I volume ∧
      (¬ Summable fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ)) * |erratumNullSpike ((2 : ℝ) ^ (-(k : ℤ)))|) ∧
      padicEigenvalue 2 erratumNullSpike 0 = 1 ∧
      padicEigenvalue 2 erratumNullSpike 0 ≠ padicEigenvalue 2 0 0 := by
  classical
  have hae : erratumNullSpike =ᵐ[volume] (0 : ℝ → ℝ) := by
    let S : Set ℝ := Set.range fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ))
    have hnull : volume S = 0 := (Set.countable_range _).measure_zero volume
    have hmem : ∀ᵐ u ∂volume, u ∉ S := ae_iff.mpr (by simpa using hnull)
    filter_upwards [hmem] with u hu
    dsimp only [erratumNullSpike]
    rw [ite_eq_right_iff.mpr fun ⟨k, hk⟩ ↦ absurd ⟨k, hk.symm⟩ hu]
    rfl
  have hint : IntegrableOn erratumNullSpike I volume :=
    (integrableOn_zero (μ := volume) (s := I) :
      Integrable (fun _ ↦ (0 : ℝ)) (volume.restrict I)).congr hae.restrict.symm
  have hterm (k : ℕ) :
      (2 : ℝ) ^ (-(k : ℤ)) * |erratumNullSpike ((2 : ℝ) ^ (-(k : ℤ)))| = 1 := by
    dsimp only [erratumNullSpike]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, rfl⟩ h]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
    rw [abs_of_pos (inv_pos.mpr hpos), mul_inv_cancel₀ hpos.ne']
  have hnot_sum :
      ¬ Summable fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ)) * |erratumNullSpike ((2 : ℝ) ^ (-(k : ℤ)))| := by
    simp_rw [hterm]
    intro hs
    have h0 := hs.tendsto_atTop_zero
    exact absurd (tendsto_nhds_unique h0 tendsto_const_nhds) zero_ne_one
  have heig : padicEigenvalue 2 erratumNullSpike 0 = 1 := by
    rw [padicEigenvalue_def]
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add]
    dsimp only [erratumNullSpike]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨0, by simp⟩ h]
    norm_num
  have heig0 : padicEigenvalue 2 0 0 = 0 := by simp [padicEigenvalue_def]
  exact ⟨hae, hint, hnot_sum, heig, by rw [heig, heig0]; norm_num⟩

/-- Counterexample to the unrestricted Borel-set identity in Theorem 3.2 Part 2 (L714–715): at
`p = 2`, `w ≡ 0`, `t = 0`, `x = -2 : ℤ_[2]`, and Borel singleton `B = {-2}` (lying in the 2-to-1
collision locus where `monnaInt 2 (-2) = monnaInt 2 1 = 1/2`), `p_0^*(-2, {-2}) = 0 ≠ 1 =
p_0(ρ(-2), ρ({-2}))`. -/
theorem erratum_theorem3_2_collision :
    let w : I × I → ℝ := fun _ ↦ 0
    have hw_nonneg : ∀ x y, 0 ≤ w (x, y) := fun _ _ ↦ le_rfl
    have hw_bdd : ∀ x y, |w (x, y)| ≤ (1 : ℝ) := fun _ _ ↦ by norm_num [w]
    have hw_meas : Measurable w := measurable_const
    let x : ℤ_[2] := -2
    let B : Set ℤ_[2] := {x}
    MeasurableSet B ∧
      pullbackTransitionProb 2 hw_nonneg zero_lt_one hw_bdd hw_meas 0 x B ≠
        transitionProbMeas hw_nonneg zero_lt_one hw_bdd hw_meas
          0 (monnaInt 2 x) (monnaInt 2 '' B) := by
  intro w hw_nonneg hw_bdd hw_meas x B
  refine ⟨measurableSet_singleton x, ?_⟩
  have hneg1 : (monnaInt 2 (-1 : ℤ_[2]) : ℝ) = 1 := by
    have hinv := monnaInt_monnaIntInv 2 (1 : I)
    have himg : monnaIntInv 2 (1 : I) = (-1 : ℤ_[2]) := by
      rw [monnaIntInv_def]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (by simp) h
    rw [himg] at hinv
    exact congrArg Subtype.val hinv
  have hx_monna : (monnaInt 2 x : ℝ) = 1 / 2 := by
    have hx_eq : x = ((0 : ℕ) : ℤ_[2]) + ((2 : ℕ) : ℤ_[2]) ^ 1 * (-1 : ℤ_[2]) := by
      dsimp only [x]; push_cast; ring
    rw [hx_eq, monnaInt_add_p_pow_mul 2 (by norm_num : 0 < 2 ^ 1),
      Nat.cast_zero, monnaInt_zero, Set.Icc.coe_zero, zero_add, hneg1, mul_one]
    norm_num
  have hinv_x : monnaIntInv 2 (monnaInt 2 x) = (1 : ℤ_[2]) := by
    have hne1 : (monnaInt 2 x : ℝ) ≠ 1 := by rw [hx_monna]; norm_num
    rw [monnaIntInv_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne1]
    have hd0 : monnaDigit 2 (monnaInt 2 x : ℝ) 0 = 1 := by
      rw [monnaDigit_def, hx_monna]
      norm_num
    have hd_succ (k : ℕ) : monnaDigit 2 (monnaInt 2 x : ℝ) (k + 1) = 0 := by
      rw [monnaDigit_def, hx_monna]
      have hmul : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) ^ (k + 1 + 1) = ((2 ^ (k + 1) : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ', ← mul_assoc]
        norm_num
      rw [hmul, Nat.floor_natCast, pow_succ, Nat.mul_mod_left]
    rw [tsum_eq_single 0 fun i hi ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      simp [hd_succ k]]
    simp [hd0]
  have h1_ne_x : (1 : ℤ_[2]) ≠ x := fun h ↦ by
    have hval := congrArg (fun z : ℤ_[2] ↦ (z : ℚ_[2])) h
    have h3 : ((3 : ℕ) : ℚ_[2]) = 0 := by
      calc ((3 : ℕ) : ℚ_[2]) = ((1 : ℤ_[2]) : ℚ_[2]) - (x : ℚ_[2]) := by
              dsimp only [x]; push_cast; norm_cast
        _ = 0 := sub_eq_zero.mpr hval
    exact absurd h3 (Nat.cast_ne_zero.mpr (by decide))
  have htp0 : ∀ y : I,
      transitionProbMeas hw_nonneg zero_lt_one hw_bdd hw_meas 0 y = Measure.dirac y := by
    intro y
    have hz := congrArg (fun K : ProbabilityTheory.Kernel I I ↦ K y)
      (transitionKernelMeas_zero hw_nonneg zero_lt_one hw_bdd hw_meas)
    simpa [transitionKernelMeas_def, ProbabilityTheory.Kernel.id_apply] using hz
  rw [pullbackTransitionProb_def, htp0, Measure.map_apply (measurable_monnaIntInv 2)
      (measurableSet_singleton x),
    Measure.dirac_apply' _ ((measurableSet_singleton x).preimage (measurable_monnaIntInv 2)),
    Set.image_singleton, Measure.dirac_apply' _ (measurableSet_singleton (monnaInt 2 x))]
  have hnot_pre : monnaInt 2 x ∉ monnaIntInv 2 ⁻¹' {x} := fun h ↦
    h1_ne_x (hinv_x.symm.trans h)
  rw [Set.indicator_of_notMem hnot_pre, Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply]
  exact zero_ne_one

private lemma monnaIntInv_two_digit_zero (y : I) :
    (monnaIntInv 2 y).digit 0 = if (y : ℝ) < 1 / 2 then 0 else 1 := by
  by_cases hy1 : (y : ℝ) = 1
  · have hnot : ¬ (y : ℝ) < 1 / 2 := by rw [hy1]; norm_num
    rw [monnaIntInv_def, ite_eq_left_iff.mpr fun h ↦ absurd hy1 h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot, PadicInt.neg_one_digit]
  · have hy_lt : (y : ℝ) < 1 := lt_of_le_of_ne y.2.2 hy1
    have hdig : (monnaIntInv 2 y).digit 0 = monnaDigit 2 (y : ℝ) 0 := by
      rw [monnaIntInv_def, ite_eq_right_iff.mpr fun h ↦ absurd h hy1,
        PadicInt.digit_tsum_natCast_mul_pow (monnaDigit_lt 2 (y : ℝ))]
    rw [hdig, monnaDigit_def, zero_add, pow_one, Nat.cast_ofNat]
    by_cases hy12 : (y : ℝ) < 1 / 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy12 h]
      have hfl : ⌊(y : ℝ) * 2⌋₊ = 0 :=
        Nat.floor_eq_zero.mpr (by linarith)
      rw [hfl, Nat.zero_mod]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy12]
      have hfl : ⌊(y : ℝ) * 2⌋₊ = 1 :=
        (Nat.floor_eq_iff (by linarith [y.2.1])).mpr
          ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [hfl, Nat.mod_eq_of_lt (by norm_num)]

private lemma padicInt_two_norm_le_half_of_digit_zero_eq {z₁ z₂ : ℤ_[2]}
    (h : z₁.digit 0 = z₂.digit 0) : ‖z₁ - z₂‖ ≤ 1 / 2 := by
  have hap : z₁.appr 1 = z₂.appr 1 := by
    simpa [PadicInt.digit_eq_appr_div] using h
  rw [show z₁ - z₂ = (z₁ - (z₁.appr 1 : ℤ_[2])) + ((z₂.appr 1 : ℤ_[2]) - z₂) by
    rw [hap]; ring]
  have h1 : ‖z₁ - (z₁.appr 1 : ℤ_[2])‖ ≤ (1 / 2 : ℝ) := by
    simpa using PadicInt.norm_sub_appr_le z₁ 1
  have h2 : ‖(z₂.appr 1 : ℤ_[2]) - z₂‖ ≤ (1 / 2 : ℝ) := by
    rw [norm_sub_rev]
    simpa using PadicInt.norm_sub_appr_le z₂ 1
  exact (PadicInt.nonarchimedean _ _).trans (max_le h1 h2)

private lemma padicInt_two_norm_eq_one_of_digit_zero_ne {z₁ z₂ : ℤ_[2]}
    (h : z₁.digit 0 ≠ z₂.digit 0) : ‖z₁ - z₂‖ = 1 := by
  have hne : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr fun heq ↦ h (by rw [heq])
  have hnot : ¬ ‖z₁ - z₂‖ ≤ (1 / 2 : ℝ) := by
    intro hle
    have h12 : ‖z₁ - (z₂.appr 1 : ℤ_[2])‖ ≤ ((2 : ℕ) : ℝ) ^ (-(1 : ℤ)) := by
      rw [show z₁ - (z₂.appr 1 : ℤ_[2]) = (z₁ - z₂) + (z₂ - (z₂.appr 1 : ℤ_[2])) by ring]
      refine (PadicInt.nonarchimedean _ _).trans (max_le ?_ (PadicInt.norm_sub_appr_le z₂ 1))
      simpa using hle
    have hap := (PadicInt.appr_eq_iff_norm_sub_le z₁ (z₂.appr_lt 1)).mpr h12
    have hd : z₁.digit 0 = z₂.digit 0 := by
      rw [PadicInt.digit_eq_appr_div, PadicInt.digit_eq_appr_div, hap]
    exact h hd
  have hq : ((z₁ - z₂ : ℤ_[2]) : ℚ_[2]) ≠ 0 := fun h0 ↦ hne (Subtype.ext h0)
  have hval : ‖z₁ - z₂‖ = (2 : ℝ) ^ (-((z₁ - z₂ : ℤ_[2]) : ℚ_[2]).valuation) := by
    rw [PadicInt.norm_def, Padic.norm_eq_zpow_neg_valuation hq]; norm_num
  have hv_nonneg : 0 ≤ ((z₁ - z₂ : ℤ_[2]) : ℚ_[2]).valuation := by
    have hle1 : (2 : ℝ) ^ (-((z₁ - z₂ : ℤ_[2]) : ℚ_[2]).valuation) ≤ 1 := hval ▸ (z₁ - z₂).2
    have := (zpow_le_one_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hle1
    omega
  have hv_le0 : ((z₁ - z₂ : ℤ_[2]) : ℚ_[2]).valuation ≤ 0 := by
    by_contra! hv1
    have hle_half : ‖z₁ - z₂‖ ≤ (1 / 2 : ℝ) := by
      rw [hval]
      calc (2 : ℝ) ^ (-((z₁ - z₂ : ℤ_[2]) : ℚ_[2]).valuation)
          ≤ (2 : ℝ) ^ (-(1 : ℤ)) :=
            (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (by omega)
        _ = 1 / 2 := by norm_num
    exact hnot hle_half
  have hv0 : ((z₁ - z₂ : ℤ_[2]) : ℚ_[2]).valuation = 0 := le_antisymm hv_le0 hv_nonneg
  rw [hval, hv0, neg_zero, zpow_zero]

/-- Counterexample to Theorem 3.2 (`Graphons_clean_arXiv_v2.tex`, L704–707): even for the smooth,
strictly positive, bounded Gaussian radial kernel `f = gaussianKernel 1`, the pulled-back kernel
`w = padicMonnaKernel 2 f` does not map `C([0, 1], ℝ)` into `C([0, 1], ℝ)`: for
`φ(y) = max (2 * y - 1) 0`, both `x ↦ ∫ y, w (x, y) * φ y` and `kernelOp w φ` jump strictly
upward at `x₀ = 1/2`. -/
theorem erratum_theorem3_2_not_feller :
    let w : I × I → ℝ := padicMonnaKernel 2 (gaussianKernel 1)
    let φ : C(I, ℝ) := ⟨fun y ↦ max (2 * (y : ℝ) - 1) 0,
      ((continuous_const.mul continuous_subtype_val).sub continuous_const).max continuous_const⟩
    Measurable w ∧
      (∀ x y, w (x, y) = w (y, x)) ∧
      (∀ x y, 0 ≤ w (x, y)) ∧
      (∀ q, |w q| ≤ (Real.sqrt (2 * Real.pi))⁻¹) ∧
      ¬ Continuous (fun x : I ↦ ∫ y : I, w (x, y) * φ y) ∧
      ¬ Continuous (kernelOp w φ) := by
  intro w φ
  have hmeas : Measurable w := measurable_padicMonnaKernel 2 (gaussianKernel 1)
  have hsymm : ∀ x y, w (x, y) = w (y, x) := fun x y ↦ by
    simp only [w, padicMonnaKernel_apply, norm_sub_rev]
  have hc_pos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (by positivity [Real.pi_pos]))
  have hnonneg : ∀ x y, 0 ≤ w (x, y) := fun x y ↦ by
    dsimp only [w]
    rw [padicMonnaKernel_apply, gaussianKernel_def]
    simp only [one_pow, mul_one]
    exact mul_nonneg hc_pos.le (Real.exp_pos _).le
  have hbdd : ∀ q, |w q| ≤ (Real.sqrt (2 * Real.pi))⁻¹ := fun q ↦ by
    dsimp only [w]
    rw [padicMonnaKernel_def, gaussianKernel_def]
    have hexp : Real.exp (-(‖monnaIntInv 2 q.1 - monnaIntInv 2 q.2‖ ^ 2) / (2 * (1 : ℝ) ^ 2)) ≤
        1 := by
      rw [Real.exp_le_one_iff, div_nonpos_iff]
      exact Or.inr ⟨neg_nonpos.mpr (sq_nonneg _), by norm_num⟩
    rw [abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity [Real.pi_pos]))),
      abs_of_pos (Real.exp_pos _)]
    calc (Real.sqrt (2 * Real.pi * 1 ^ 2))⁻¹ *
          Real.exp (-(‖monnaIntInv 2 q.1 - monnaIntInv 2 q.2‖ ^ 2) / (2 * 1 ^ 2))
        ≤ (Real.sqrt (2 * Real.pi * 1 ^ 2))⁻¹ * 1 := by gcongr
      _ = (Real.sqrt (2 * Real.pi))⁻¹ := by simp
  refine ⟨hmeas, hsymm, hnonneg, hbdd, ?_⟩
  let S : Set I := {y : I | (3 / 4 : ℝ) ≤ (y : ℝ)}
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_subtype_val.measurable
  have hS_img : Subtype.val '' S = Set.Icc (3 / 4 : ℝ) 1 := by
    ext y
    simp only [S, Set.mem_image, Set.mem_ofPred_eq, Set.mem_Icc, Subtype.exists]
    exact ⟨fun ⟨z, ⟨_, hz1⟩, hz_ge, hzy⟩ ↦ ⟨hzy ▸ hz_ge, hzy ▸ hz1⟩,
      fun ⟨hy0, hy1⟩ ↦ ⟨y, ⟨by linarith, hy1⟩, hy0, rfl⟩⟩
  have hvol : volume.real S = 1 / 4 := by
    rw [Measure.real, unitInterval.volume_apply, hS_img, Real.volume_Icc]
    norm_num
  have hφ_nonneg : ∀ y : I, 0 ≤ φ y := fun _ ↦ le_max_right _ _
  have hφ_lt : ∀ {y : I}, (y : ℝ) < 1 / 2 → φ y = 0 := fun hy ↦
    max_eq_right (by linarith)
  have hφ_int : Integrable (fun y : I ↦ φ y) (volume : Measure I) :=
    φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hφ_pos : (1 / 8 : ℝ) ≤ ∫ y : I, φ y := by
    have hint1 : Integrable (S.indicator fun _ : I ↦ (1 / 2 : ℝ)) (volume : Measure I) :=
      (integrable_const _).indicator hS
    have hle : ∀ y : I, S.indicator (fun _ : I ↦ (1 / 2 : ℝ)) y ≤ φ y := fun y ↦ by
      by_cases hyS : y ∈ S
      · have hy34 : (3 / 4 : ℝ) ≤ (y : ℝ) := hyS
        rw [Set.indicator_of_mem hyS]
        exact le_trans (by linarith) (le_max_left _ _)
      · rw [Set.indicator_of_notMem hyS]
        exact hφ_nonneg y
    have hmono := integral_mono hint1 hφ_int hle
    rw [integral_indicator hS, setIntegral_const, smul_eq_mul, hvol] at hmono
    linarith
  have hf_lt : gaussianKernel 1 1 < gaussianKernel 1 (1 / 2) := by
    rw [gaussianKernel_def, gaussianKernel_def]
    simp only [one_pow, mul_one]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by norm_num)) hc_pos
  have hgap : gaussianKernel 1 1 * (∫ y : I, φ y) < gaussianKernel 1 (1 / 2) * (∫ y : I, φ y) :=
    mul_lt_mul_of_pos_right hf_lt (by linarith)
  have hleft : ∀ x : I, (x : ℝ) < 1 / 2 →
      (∫ y : I, w (x, y) * φ y) = gaussianKernel 1 1 * (∫ y : I, φ y) ∧
        kernelOp w φ x = gaussianKernel 1 1 * (∫ y : I, φ y) := by
    intro x hx
    have hxd : (monnaIntInv 2 x).digit 0 = 0 := by
      rw [monnaIntInv_two_digit_zero, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    have heq : ∀ y : I, w (x, y) * φ y = gaussianKernel 1 1 * φ y := fun y ↦ by
      by_cases hy : (y : ℝ) < 1 / 2
      · rw [hφ_lt hy, mul_zero, mul_zero]
      · have hyd : (monnaIntInv 2 y).digit 0 = 1 := by
          rw [monnaIntInv_two_digit_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hy]
        have hnorm : ‖monnaIntInv 2 x - monnaIntInv 2 y‖ = 1 :=
          padicInt_two_norm_eq_one_of_digit_zero_ne (by rw [hxd, hyd]; decide)
        rw [show w (x, y) = gaussianKernel 1 1 by
          dsimp only [w]; rw [padicMonnaKernel_apply, hnorm]]
    have hint_eq : ∫ y : I, w (x, y) * φ y = gaussianKernel 1 1 * ∫ y : I, φ y := by
      simp_rw [heq, integral_const_mul]
    have hkop : kernelOp w φ x = gaussianKernel 1 1 * ∫ y : I, φ y := by
      rw [kernelOp_apply]
      have hφx : φ x = 0 := hφ_lt hx
      simp_rw [hφx, sub_zero]
      exact hint_eq
    exact ⟨hint_eq, hkop⟩
  let x₀ : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hφx₀ : φ x₀ = 0 := by
    change max (2 * (1 / 2 : ℝ) - 1) 0 = 0
    norm_num
  have hright_w : gaussianKernel 1 (1 / 2) * (∫ y : I, φ y) ≤ ∫ y : I, w (x₀, y) * φ y := by
    have hx₀d : (monnaIntInv 2 x₀).digit 0 = 1 := by
      rw [monnaIntInv_two_digit_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by change ¬ (1 / 2 : ℝ) < 1 / 2; norm_num)]
    have hint_w : Integrable (fun y : I ↦ w (x₀, y) * φ y) (volume : Measure I) := by
      have hm : Measurable (fun y : I ↦ w (x₀, y) * φ y) :=
        (hmeas.comp (measurable_const.prodMk measurable_id)).mul φ.continuous.measurable
      refine Integrable.of_bound hm.aestronglyMeasurable ((Real.sqrt (2 * Real.pi))⁻¹ * ‖φ‖)
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hbdd _) (φ.norm_coe_le_norm y) (abs_nonneg _)
        (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hle : ∀ y : I, gaussianKernel 1 (1 / 2) * φ y ≤ w (x₀, y) * φ y := fun y ↦ by
      by_cases hy : (y : ℝ) < 1 / 2
      · rw [hφ_lt hy, mul_zero, mul_zero]
      · have hyd : (monnaIntInv 2 y).digit 0 = 1 := by
          rw [monnaIntInv_two_digit_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hy]
        have hnorm : ‖monnaIntInv 2 x₀ - monnaIntInv 2 y‖ ≤ 1 / 2 :=
          padicInt_two_norm_le_half_of_digit_zero_eq (hx₀d.trans hyd.symm)
        have hf_le : gaussianKernel 1 (1 / 2) ≤ w (x₀, y) := by
          dsimp only [w]
          rw [padicMonnaKernel_apply, gaussianKernel_def, gaussianKernel_def]
          simp only [one_pow, mul_one]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc_pos.le
          have hsq : ‖monnaIntInv 2 x₀ - monnaIntInv 2 y‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (monnaIntInv 2 x₀ - monnaIntInv 2 y)]) hnorm
          linarith
        exact mul_le_mul_of_nonneg_right hf_le (hφ_nonneg y)
    have hmono := integral_mono (hφ_int.const_mul _) hint_w hle
    simpa [integral_const_mul] using hmono
  have hkop_x₀ : kernelOp w φ x₀ = ∫ y : I, w (x₀, y) * φ y := by
    rw [kernelOp_apply]
    simp_rw [hφx₀, sub_zero]
  let seq : ℕ → I := fun n ↦
    ⟨1 / 2 - 1 / ((n : ℝ) + 4), by
      have : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have : 1 / ((n : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) this
      linarith, by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
      linarith⟩
  have htend_seq : Tendsto seq atTop (𝓝 x₀) := by
    rw [tendsto_subtype_rng]
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 4)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq, x₀] using tendsto_const_nhds.sub h0
  have hseq_lt : ∀ n : ℕ, (seq n : ℝ) < 1 / 2 := fun n ↦ by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
    change 1 / 2 - 1 / ((n : ℝ) + 4) < 1 / 2
    linarith
  refine ⟨fun hcont ↦ ?_, fun hcont ↦ ?_⟩
  · have htend_val := (hcont.tendsto x₀).comp htend_seq
    have hev : ∀ n : ℕ, (∫ y : I, w (seq n, y) * φ y) = gaussianKernel 1 1 * (∫ y : I, φ y) :=
      fun n ↦ (hleft (seq n) (hseq_lt n)).1
    have hlim := tendsto_nhds_unique htend_val (tendsto_const_nhds.congr fun n ↦ (hev n).symm)
    linarith
  · have htend_val := (hcont.tendsto x₀).comp htend_seq
    have hev : ∀ n : ℕ, kernelOp w φ (seq n) = gaussianKernel 1 1 * (∫ y : I, φ y) :=
      fun n ↦ (hleft (seq n) (hseq_lt n)).2
    have hlim := tendsto_nhds_unique htend_val (tendsto_const_nhds.congr fun n ↦ (hev n).symm)
    linarith

end Erratum3_WaveletsAndPullback

section Erratum4_FiniteApproxNormalization

/-- Unnormalized cell-average entry `n⁻² ∫_{I × J} w` literally written in Definition 3.1
(`Graphons_clean_arXiv_v2.tex`, L1224) and Proposition 3.1 (`eqn:2`, L1256, L1270). -/
def paperAvgCellKernelVal (w : I × I → ℝ) (n : ℕ) (i j : Fin n) : ℝ :=
  ((n : ℝ) ^ 2)⁻¹ * ∫ p in regularCell n i ×ˢ regularCell n j, w p

/-- Counterexample to Definition 3.1 (L1224) and Proposition 3.1 (`eqn:2`, L1256, L1270): on the
constant kernel `w ≡ 1`, `n⁻² ∫_{I_n(x) × J_n(y)} 1 = n⁻⁴ → 0 ≠ 1`. -/
theorem erratum_prop3_1_normalization (x y : I) :
    (∀ n : ℕ, paperAvgCellKernelVal (fun _ ↦ 1) (n + 1)
        (cellIndex (n + 1) x) (cellIndex (n + 1) y) = ((n + 1 : ℝ) ^ 4)⁻¹) ∧
      Tendsto (fun n : ℕ ↦ paperAvgCellKernelVal (fun _ ↦ 1) (n + 1)
        (cellIndex (n + 1) x) (cellIndex (n + 1) y)) atTop (𝓝 0) := by
  have heq (n : ℕ) : paperAvgCellKernelVal (fun _ ↦ 1) (n + 1)
      (cellIndex (n + 1) x) (cellIndex (n + 1) y) = ((n + 1 : ℝ) ^ 4)⁻¹ := by
    rw [paperAvgCellKernelVal, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      Measure.volume_eq_prod I I, Measure.prod_prod, volume_regularCell, volume_regularCell,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
    push_cast
    field_simp
  refine ⟨heq, ?_⟩
  simp_rw [heq]
  exact tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

end Erratum4_FiniteApproxNormalization

section Erratum5_BreadthwiseAndAlgorithm

private lemma inner_cosetIndicatorLp (p : ℕ) [Fact p.Prime] (d : ℕ) (m₁ m₂ : Fin (p ^ d)) :
    ⟪cosetIndicatorLp p d m₁, cosetIndicatorLp p d m₂⟫_ℂ =
      if m₁ = m₂ then ((p : ℂ) ^ d)⁻¹ else 0 := by
  rw [cosetIndicatorLp_def, cosetIndicatorLp_def,
    L2.inner_indicatorConstLp_one_indicatorConstLp_one]
  by_cases h : m₁ = m₂
  · subst h
    rw [ite_eq_left_iff.mpr fun h0 ↦ absurd rfl h0, Set.inter_self,
      padicIntHaar_real_padicCoset, zpow_neg, zpow_natCast]
    push_cast; rfl
  · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h,
      Set.disjoint_iff_inter_eq_empty.mp (padicCoset_pairwiseDisjoint p d trivial trivial h)]
    simp

/-- Counterexample to Section 4.1 (L1820–1826, L1841–1845): omitting
$\sum_{a \in \mathbb{Z}_p / p^j}$ leaves a non-zero element `f ∈ cosetSubspace 2 2` orthogonal to
`kozyrevWaveletBasisI 2 none`, `(0, 0, 0)`, and `(1, 0, 0)`. -/
theorem erratum_sec4_1_zero_shift_omission :
    let f : Lp ℂ 2 (padicIntHaar 2) :=
      cosetIndicatorLp 2 2 ⟨1, by norm_num⟩ - cosetIndicatorLp 2 2 ⟨3, by norm_num⟩
    f ∈ cosetSubspace 2 2 ∧ f ≠ 0 ∧
      ⟪kozyrevWaveletBasisI 2 none, f⟫_ℂ = 0 ∧
      ⟪kozyrevWaveletBasisI 2 (some ⟨0, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩), f⟫_ℂ = 0 ∧
      ⟪kozyrevWaveletBasisI 2 (some ⟨1, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩), f⟫_ℂ = 0 := by
  intro f
  have hmem : f ∈ cosetSubspace 2 2 := Submodule.sub_mem _
    (cosetIndicatorLp_mem_cosetSubspace 2 2 ⟨1, by norm_num⟩)
    (cosetIndicatorLp_mem_cosetSubspace 2 2 ⟨3, by norm_num⟩)
  have hne0 : f ≠ 0 := by
    intro h0
    have hin : ⟪cosetIndicatorLp 2 2 ⟨1, by norm_num⟩, f⟫_ℂ = 0 := by rw [h0, inner_zero_right]
    rw [inner_sub_right, inner_cosetIndicatorLp, inner_cosetIndicatorLp] at hin
    simp only [Fin.mk.injEq, show (1 : ℕ) ≠ 3 by decide, ↓reduceIte, sub_zero] at hin
    norm_num at hin
  have hnone : ⟪kozyrevWaveletBasisI 2 none, f⟫_ℂ = 0 := by
    have hnone_coset (m : Fin (2 ^ 2)) :
        ⟪kozyrevWaveletBasisI 2 none, cosetIndicatorLp 2 2 m⟫_ℂ = ((2 : ℂ) ^ 2)⁻¹ := by
      rw [L2.inner_def]
      have hae : (fun z : ℤ_[2] ↦ ⟪(kozyrevWaveletBasisI 2 none : ℤ_[2] → ℂ) z,
            (cosetIndicatorLp 2 2 m : ℤ_[2] → ℂ) z⟫_ℂ) =ᵐ[padicIntHaar 2]
          (padicCoset 2 2 m).indicator (fun _ ↦ (1 : ℂ)) := by
        filter_upwards [kozyrevWaveletBasisI_none 2, cosetIndicatorLp_coeFn 2 2 m] with z hz1 hz2
        rw [hz1, hz2, Pi.one_apply, RCLike.inner_apply, map_one, mul_one]
        congr 1
      rw [integral_congr_ae hae, integral_indicator (measurableSet_padicCoset 2 2 m),
        setIntegral_const, Complex.real_smul, padicIntHaar_real_padicCoset, mul_one, zpow_neg,
        zpow_natCast]
      push_cast; rfl
    rw [inner_sub_right, hnone_coset ⟨1, by norm_num⟩, hnone_coset ⟨3, by norm_num⟩, sub_self]
  have hscale0 :
      ⟪kozyrevWaveletBasisI 2 (some ⟨0, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩), f⟫_ℂ = 0 := by
    have hrev0 : padicRevDigits 2 0 0 = 0 := by simp [padicRevDigits_def]
    have hcos0 (m : Fin (2 ^ 2)) (hm : m.1 % 2 = 1) :
        ⟪kozyrevWaveletBasisI 2 (some ⟨0, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩),
          cosetIndicatorLp 2 2 m⟫_ℂ =
          star (padicWaveletChar 2 1 1) * ((2 : ℂ) ^ 2)⁻¹ := by
      rw [kozyrevWaveletBasisI_some_eq, L2.inner_def]
      have hae : (fun z : ℤ_[2] ↦
            ⟪(kozyrevWaveletIntLp 2 0 ((padicRevDigits 2 0 0 : ℕ) : ℤ_[2])
                ⟨0, by norm_num⟩ : ℤ_[2] → ℂ) z,
              (cosetIndicatorLp 2 2 m : ℤ_[2] → ℂ) z⟫_ℂ) =ᵐ[padicIntHaar 2]
          (padicCoset 2 2 m).indicator (fun _ ↦ star (padicWaveletChar 2 1 1)) := by
        filter_upwards [kozyrevWaveletIntLp_coeFn 2 0 ((padicRevDigits 2 0 0 : ℕ) : ℤ_[2])
            ⟨0, by norm_num⟩, cosetIndicatorLp_coeFn 2 2 m] with z hz1 hz2
        rw [hz1, hz2, kozyrevWaveletInt_def]
        by_cases hzm : z ∈ padicCoset 2 2 m
        · have hz_norm :
              ‖z - ((padicRevDigits 2 0 0 : ℕ) : ℤ_[2])‖ ≤ ((2 : ℕ) : ℝ) ^ (-(0 : ℤ)) := by
            rw [hrev0, Nat.cast_zero, sub_zero, neg_zero, zpow_zero]
            exact z.2
          have hdig : z.digit 0 = 1 := by
            rw [PadicInt.digit_eq_appr_div, pow_zero, Nat.div_one,
              ← PadicInt.appr_mod_pow z (by decide : 1 ≤ 2), (mem_padicCoset_iff 2).mp hzm,
              pow_one, hm]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (by simpa using hz_norm) h,
            Set.indicator_of_mem hzm, Set.indicator_of_mem hzm, Pi.one_apply,
            RCLike.inner_apply, RCLike.star_def, one_mul, hdig]
          simp
        · rw [Set.indicator_of_notMem hzm, Set.indicator_of_notMem hzm, RCLike.inner_apply,
            zero_mul]
      rw [integral_congr_ae hae, integral_indicator (measurableSet_padicCoset 2 2 m),
        setIntegral_const, Complex.real_smul, padicIntHaar_real_padicCoset, zpow_neg, zpow_natCast,
        mul_comm]
      push_cast; rfl
    rw [inner_sub_right, hcos0 ⟨1, by norm_num⟩ (by decide), hcos0 ⟨3, by norm_num⟩ (by decide),
      sub_self]
  have hscale1 :
      ⟪kozyrevWaveletBasisI 2 (some ⟨1, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩), f⟫_ℂ = 0 := by
    have hrev1 : padicRevDigits 2 1 0 = 0 := by simp [padicRevDigits_def]
    have hcos1 (m : Fin (2 ^ 2)) (hm : m.1 % 2 = 1) :
        ⟪kozyrevWaveletBasisI 2 (some ⟨1, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩),
          cosetIndicatorLp 2 2 m⟫_ℂ = 0 := by
      rw [kozyrevWaveletBasisI_some_eq, L2.inner_def]
      have hae : (fun z : ℤ_[2] ↦
            ⟪(kozyrevWaveletIntLp 2 1 ((padicRevDigits 2 1 0 : ℕ) : ℤ_[2])
                ⟨0, by norm_num⟩ : ℤ_[2] → ℂ) z,
              (cosetIndicatorLp 2 2 m : ℤ_[2] → ℂ) z⟫_ℂ) =ᵐ[padicIntHaar 2]
          fun _ ↦ (0 : ℂ) := by
        filter_upwards [kozyrevWaveletIntLp_coeFn 2 1 ((padicRevDigits 2 1 0 : ℕ) : ℤ_[2])
            ⟨0, by norm_num⟩, cosetIndicatorLp_coeFn 2 2 m] with z hz1 hz2
        rw [hz1, hz2]
        by_cases hzm : z ∈ padicCoset 2 2 m
        · have hz_not : ¬ ‖z - ((padicRevDigits 2 1 0 : ℕ) : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-(1 : ℤ)) := by
            intro hle
            have hap := (PadicInt.appr_eq_iff_norm_sub_le z (by simp [hrev1] :
              padicRevDigits 2 1 0 < 2 ^ 1)).mpr hle
            rw [hrev1, ← PadicInt.appr_mod_pow z (by decide : 1 ≤ 2),
              (mem_padicCoset_iff 2).mp hzm, pow_one, hm] at hap
            omega
          have hk0 : kozyrevWaveletInt 2 1 ((padicRevDigits 2 1 0 : ℕ) : ℤ_[2])
              ⟨0, by norm_num⟩ z = 0 := by
            rw [kozyrevWaveletInt_def, ite_eq_right_iff]
            exact fun h ↦ absurd h hz_not
          rw [hk0, inner_zero_left]
        · rw [Set.indicator_of_notMem hzm, inner_zero_right]
      rw [integral_congr_ae hae, integral_zero]
    rw [inner_sub_right, hcos1 ⟨1, by norm_num⟩ (by decide), hcos1 ⟨3, by norm_num⟩ (by decide),
      sub_self]
  exact ⟨hmem, hne0, hnone, hscale0, hscale1⟩

/-- Block product step appearing in the Section 4.2 Python listing (`L1955`). -/
def chunkProd (q : ℕ) (xs : List ℂ) : List ℂ :=
  if xs.length = 0 ∨ q = 0 then []
  else (xs.take q).prod :: chunkProd q (xs.drop q)
termination_by xs.length
decreasing_by
  simp_wf
  rename_i h
  have h1 : 0 < xs.length := Nat.pos_of_ne_zero (fun h0 ↦ h (Or.inl h0))
  have h2 : 0 < q := Nat.pos_of_ne_zero (fun h0 ↦ h (Or.inr h0))
  simpa using Nat.sub_lt h1 h2

/-- Upward product pyramid from the literal Section 4.2 Python listing (`L1951–1957`). -/
def upwardProdPyramid (Q : List ℕ) (f : List ℂ) : List (List ℂ) :=
  match Q with
  | [] => [f]
  | q :: qs =>
    let sub := upwardProdPyramid qs f
    match sub with
    | [] => [f]
    | top :: _ => chunkProd q top :: sub

/-- Direct translation of the Section 4.2 Python listing `decompose` (`L1945–1966`). -/
def paperDecompose (Q : List ℕ) (f : List ℂ) : List (List ℂ) :=
  let Af := upwardProdPyramid Q f
  Af.take 1 ++ (Q.drop 1).mapIdx fun i q ↦
    (Af.getD i []).mapIdx fun j val ↦
      val - (if i = 0 then Af.getLastD [] else Af.getD (i - 1) []).getD (j / q) 0

/-- Counterexample to the Section 4.2 `decompose` listing (`L1945–1966`): on `Q = [2, 2]` and the
constant vector `f = [2, 2, 2, 2]`, `paperDecompose` returns `[[16], [14]]` of length `2`, whereas
the repaired algorithm `decomposeQ` returns `[[2], [0, 0], [0, 0, 0, 0]]` of length `3`. -/
theorem erratum_sec4_2_python_decompose :
    paperDecompose [2, 2] [2, 2, 2, 2] = [[16], [14]] ∧
      (paperDecompose [2, 2] [2, 2, 2, 2]).length = 2 ∧
      decomposeQ [2, 2] [2, 2, 2, 2] = [[2], [0, 0], [0, 0, 0, 0]] ∧
      (decomposeQ [2, 2] [2, 2, 2, 2]).length = 3 := by
  have h1 : paperDecompose [2, 2] [2, 2, 2, 2] = [[16], [14]] := by
    simp [paperDecompose, upwardProdPyramid, chunkProd]
    norm_num
  have h2 : decomposeQ [2, 2] [2, 2, 2, 2] = [[2], [0, 0], [0, 0, 0, 0]] := by
    simp [decomposeQ_def, upwardPyramid_cons, upwardPyramid_nil,
      chunkAvg_cons_of_pos (by norm_num : 0 < 2), subtractParents_def, List.range_succ]
  exact ⟨h1, by rw [h1]; rfl, h2, by rw [h2]; rfl⟩

end Erratum5_BreadthwiseAndAlgorithm

end

end Papers.arxiv_2608_02103
