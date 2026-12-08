module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Germain, Joonhyun La, Angeliki
   Menegaki, "A review on the kinetic theory of oscillator chains", arXiv:2606.01358 (v1),
   https://arxiv.org/abs/2606.01358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01358.Prerequisites.Analysis.PDE.PhononBoltzmann
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2606_01358.LinearizedOperatorL2
public import Papers.arxiv_2606_01358.LinearizedSemigroup
public import Papers.arxiv_2606_01358.WeightedK1Compactness
public import Papers.arxiv_2606_01358.WeightedKernelOperators

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2606_01358.CollisionalClassification
import Papers.arxiv_2606_01358.CollisionalInvariants
import Papers.arxiv_2606_01358.CollisionFreqAsymptotics
import Papers.arxiv_2606_01358.DenominatorMinusBounds
import Papers.arxiv_2606_01358.HydrodynamicIdentities
import Papers.arxiv_2606_01358.KineticWaveProperties
import Papers.arxiv_2606_01358.LinearizedOperator
import Papers.arxiv_2606_01358.ResonantSets
import Papers.arxiv_2606_01358.WeightedCollisionBounds

/-!
# Spectral Gap for the Weighted Linearized Operator and Proposition 8.6

Formalizes the weighted linearized collision operator $\widetilde{K} = a^{-1/2} K a^{-1/2}$, its
compactness and self-adjointness, positivity of $\mathrm{Id} - \widetilde{K}$, the spectral-gap
characterization $\mathrm{Ker}(\mathrm{Id} - \widetilde{K}) = a^{1/2} \mathrm{Ker}\,L$,
**Proposition 8.6** (`\label{propositiondissipation}`, coercivity on $a$-orthogonal functions), the
$a$-orthogonal decomposition (`fputWeightedPerp`, `exists_weighted_kernel_decomp`), the sharp
repaired time-integrated dissipation inequality, and the counterexample showing that printed
**Corollary 8.7** and **Overview Theorem 6** fail because $e^{tL}$ does not
preserve $(\mathrm{Ker}\,L)^{\perp_a}$ (Section 8.1 and Section 8.3 of `arXiv:2606.01358v1`), under
standard Lean axioms.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory PhononBoltzmann
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2606_01358

private abbrev T := AddCircle (2 * Real.pi)
local notation "μB" => brillouinMeasure
local instance instFactTwoPiPosLsg : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance instFactOneLeTwoLsg : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma hpos_lsg {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    ∀ ξ : T, 0 < β * fputDispersion ξ + γ :=
  fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ

private lemma measurable_fputResonantMap_lsg : Measurable (Function.uncurry fputResonantMap) :=
  measurable_uncurry_fputResonantMap

private lemma measurable_fputFourthFreq_lsg : Measurable (Function.uncurry fputFourthFreq) :=
  (show Function.uncurry fputFourthFreq = Function.uncurry fputResonantMap ∘ Prod.swap from
    funext fun p ↦ fputFourthFreq_eq_swap p.1 p.2) ▸
    measurable_fputResonantMap_lsg.comp measurable_swap

private lemma qmp_fputFourthFreq_lsg :
    QuasiMeasurePreserving (Function.uncurry fputFourthFreq) (Measure.prod μB μB) μB :=
  (show Function.uncurry fputFourthFreq = Function.uncurry fputResonantMap ∘ Prod.swap from
    funext fun p ↦ fputFourthFreq_eq_swap p.1 p.2) ▸
    quasiMeasurePreserving_fputResonantMap.comp
      Measure.measurePreserving_swap.quasiMeasurePreserving

/-! ### 1. Weighted Compact Operator $\widetilde{K} = a^{-1/2} K a^{-1/2}$ -/

section WeightedOperator

/-- Weighted linearized collision operator $\widetilde{K} = -\widetilde{K}_1 + 2\widetilde{K}_2$
on $L^2(\mathbb{T})$. -/
def fputWeightedKLp (β γ : ℝ) (hβ : 0 ≤ β) (hγ : 0 < γ) :
    Lp ℝ 2 brillouinMeasure →L[ℝ] Lp ℝ 2 brillouinMeasure :=
  -fputWeightedK1Lp β γ hβ hγ + (2 : ℝ) • fputWeightedK2Lp β γ (hpos_lsg hβ hγ)

theorem fputWeightedKLp_def (β γ : ℝ) (hβ : 0 ≤ β) (hγ : 0 < γ) :
    fputWeightedKLp β γ hβ hγ =
      -fputWeightedK1Lp β γ hβ hγ + (2 : ℝ) • fputWeightedK2Lp β γ
        (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ) := by rfl

theorem isSelfAdjoint_fputWeightedKLp {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    IsSelfAdjoint (fputWeightedKLp β γ hβ hγ) := by
  rw [fputWeightedKLp_def]
  exact (isSelfAdjoint_fputWeightedK1Lp hβ hγ).neg.add
    ((IsSelfAdjoint.all (2 : ℝ)).smul (isSelfAdjoint_fputWeightedK2Lp β γ (hpos_lsg hβ hγ)))

theorem isCompactOperator_fputWeightedKLp {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    IsCompactOperator (fputWeightedKLp β γ hβ hγ) := by
  rw [fputWeightedKLp_def]
  exact (isCompactOperator_fputWeightedK1Lp hβ hγ).neg.add
    ((isCompactOperator_fputWeightedK2Lp β γ (hpos_lsg hβ hγ)).smul (2 : ℝ))

/-- Conjugation identity $a^{1/2} \widetilde{K} a^{1/2} = K$ on $L^2(\mathbb{T})$. -/
theorem fputWeightedKLp_conj_eq {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    (fputSqrtMultOpLp β γ
        (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ)).comp
        ((fputWeightedKLp β γ hβ hγ).comp (fputSqrtMultOpLp β γ
          (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ))) =
      fputLinearizedKLp β γ
        (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ) := by
  set S := fputSqrtMultOpLp β γ (hpos_lsg hβ hγ)
  ext1 u
  simp only [ContinuousLinearMap.comp_apply, fputWeightedKLp_def, fputLinearizedKLp_def,
    add_apply, neg_apply, smul_apply, map_add, map_neg, map_smul]
  have h1 := ContinuousLinearMap.ext_iff.mp (fputWeightedK1Lp_conj_eq hβ hγ) u
  have h2 := ContinuousLinearMap.ext_iff.mp (fputWeightedK2Lp_conj_eq β γ (hpos_lsg hβ hγ)) u
  simp only [ContinuousLinearMap.comp_apply] at h1 h2
  change -(S (fputWeightedK1Lp β γ hβ hγ (S u))) + (2 : ℝ) • (S (fputWeightedK2Lp β γ _ (S u))) =
    -fputLinearizedK1Lp β γ _ u + (2 : ℝ) • fputLinearizedK2Lp β γ _ u
  rw [h1, h2]

/-- Conjugation identity $a^{1/2} (\mathrm{Id} - \widetilde{K}) a^{1/2} = -L$ on
$L^2(\mathbb{T})$. -/
theorem id_sub_fputWeightedKLp_conj_eq {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    (fputSqrtMultOpLp β γ
        (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ)).comp
        ((1 - fputWeightedKLp β γ hβ hγ).comp (fputSqrtMultOpLp β γ
          (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ))) =
      -fputLinearizedOpLp β γ
        (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ) := by
  set S := fputSqrtMultOpLp β γ (hpos_lsg hβ hγ)
  ext1 u
  simp only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self,
    map_sub, fputLinearizedOpLp_def, neg_add, neg_neg, add_apply, neg_apply]
  have hS2 := ContinuousLinearMap.ext_iff.mp (fputSqrtMultOpLp_comp_self β γ (hpos_lsg hβ hγ)) u
  have hK := ContinuousLinearMap.ext_iff.mp (fputWeightedKLp_conj_eq hβ hγ) u
  simp only [ContinuousLinearMap.comp_apply] at hS2 hK
  dsimp only [S]
  rw [hS2, hK, sub_eq_add_neg]

end WeightedOperator

/-! ### 2. Positivity of $\mathrm{Id} - \widetilde{K}$ and Eigenspace $\mathrm{Ker}(\mathrm{Id} -
\widetilde{K}) = a^{1/2}\mathrm{Ker}\,L$ -/

section PositivityAndKernel

private lemma cutoff_approx_via_sqrtMult {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) (v : Lp ℝ 2 μB) :
    let hpos := hpos_lsg hβ hγ
    let uFun : ℕ → T → ℝ := fun n ξ ↦
      if (1 : ℝ) / ((n : ℝ) + 1) ≤ fputSqrtFreq β γ ξ then
        fputInvSqrtFreq β γ ξ * (v : T → ℝ) ξ
      else 0
    ∃ hmem : ∀ n : ℕ, MemLp (uFun n) 2 μB,
      let uₙ : ℕ → Lp ℝ 2 μB := fun n ↦ (hmem n).toLp (uFun n)
      (∀ n : ℕ, (fputSqrtMultOpLp β γ hpos (uₙ n) : T → ℝ) =ᵐ[μB] fun ξ ↦
        if (1 : ℝ) / ((n : ℝ) + 1) ≤ fputSqrtFreq β γ ξ then (v : T → ℝ) ξ else 0) ∧
      Tendsto (fun n ↦ fputSqrtMultOpLp β γ hpos (uₙ n)) atTop (𝓝 v) := by
  set hpos := hpos_lsg hβ hγ
  let uFun : ℕ → T → ℝ := fun n ξ ↦
    if (1 : ℝ) / ((n : ℝ) + 1) ≤ fputSqrtFreq β γ ξ then
      fputInvSqrtFreq β γ ξ * (v : T → ℝ) ξ
    else 0
  have hm_u : ∀ n, AEStronglyMeasurable (uFun n) μB := fun n ↦
    (Measurable.ite (measurableSet_le measurable_const (continuous_fputSqrtFreq hpos).measurable)
      ((measurable_fputInvSqrtFreq hpos).mul (Lp.stronglyMeasurable v).measurable)
      measurable_const).aestronglyMeasurable
  have hmem : ∀ n : ℕ, MemLp (uFun n) 2 μB := fun n ↦ by
    refine ((Lp.memLp v).norm.const_mul ((n : ℝ) + 1)).mono' (hm_u n)
      (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [uFun, Pi.mul_apply]; rw [Real.norm_eq_abs]
    split_ifs with h
    · rw [abs_mul, abs_of_nonneg (fputInvSqrtFreq_nonneg β γ ξ), fputInvSqrtFreq_def]
      have hinv : (fputSqrtFreq β γ ξ)⁻¹ ≤ (n : ℝ) + 1 := by
        have := inv_anti₀ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) h
        simpa [one_div] using this
      exact mul_le_mul_of_nonneg_right hinv (abs_nonneg _)
    · rw [abs_zero]; exact mul_nonneg (by positivity) (norm_nonneg _)
  let uₙ : ℕ → Lp ℝ 2 μB := fun n ↦ (hmem n).toLp (uFun n)
  have hae_S : ∀ n : ℕ, (fputSqrtMultOpLp β γ hpos (uₙ n) : T → ℝ) =ᵐ[μB] fun ξ ↦
      if (1 : ℝ) / ((n : ℝ) + 1) ≤ fputSqrtFreq β γ ξ then (v : T → ℝ) ξ else 0 := fun n ↦ by
    filter_upwards [fputSqrtMultOpLp_coeFn β γ hpos (uₙ n), (hmem n).coeFn_toLp] with ξ hS hu
    rw [hS, hu]
    dsimp only [uFun]; split_ifs with h
    · have hsq_pos : 0 < fputSqrtFreq β γ ξ := lt_of_lt_of_le (by positivity) h
      rw [← mul_assoc, fputInvSqrtFreq_def, mul_inv_cancel₀ hsq_pos.ne', one_mul]
    · rw [mul_zero]
  have htend : Tendsto (fun n ↦ fputSqrtMultOpLp β γ hpos (uₙ n)) atTop (𝓝 v) := by
    let F : ℕ → T → ℝ := fun n ξ ↦
      ((if (1 : ℝ) / ((n : ℝ) + 1) ≤ fputSqrtFreq β γ ξ then (v : T → ℝ) ξ else 0) -
        (v : T → ℝ) ξ) ^ 2
    have hm_F : ∀ n, AEStronglyMeasurable (F n) μB := fun n ↦ by
      have hm_ite : Measurable (fun ξ : T ↦
          if (1 : ℝ) / ((n : ℝ) + 1) ≤ fputSqrtFreq β γ ξ then (v : T → ℝ) ξ else 0) :=
        Measurable.ite (measurableSet_le measurable_const (continuous_fputSqrtFreq hpos).measurable)
          (Lp.stronglyMeasurable v).measurable measurable_const
      exact ((hm_ite.sub (Lp.stronglyMeasurable v).measurable).pow_const 2).aestronglyMeasurable
    have h_dom : ∀ n, ∀ᵐ ξ ∂μB, ‖F n ξ‖ ≤ ‖(v : T → ℝ) ξ‖ ^ 2 := fun n ↦
      Eventually.of_forall fun ξ ↦ by
        dsimp only [F]; rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
        split_ifs <;> simp [sub_self, zero_pow, sq_nonneg]
    have h_ae : ∀ᵐ ξ ∂μB, Tendsto (fun n ↦ F n ξ) atTop (𝓝 0) := by
      filter_upwards [ae_ne_zero_brillouinMeasure] with ξ hξ₀
      have hsq_pos : 0 < fputSqrtFreq β γ ξ := (fputSqrtFreq_pos_iff hpos ξ).2 hξ₀
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hsq_pos
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ fputSqrtFreq β γ ξ :=
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans
          hN.le
      dsimp only [F]; simp only [hle, ↓reduceIte, sub_self, zero_pow two_ne_zero]
    have htend_sq : Tendsto (fun n ↦ ‖fputSqrtMultOpLp β γ hpos (uₙ n) - v‖ ^ 2) atTop (𝓝 0) := by
      rw [show (fun n ↦ ‖fputSqrtMultOpLp β γ hpos (uₙ n) - v‖ ^ 2) = fun n ↦ ∫ ξ, F n ξ ∂μB from
        funext fun n ↦ by
          rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (fputSqrtMultOpLp β γ hpos (uₙ n)) v, hae_S n]
            with ξ hsub hS
          rw [hsub, Pi.sub_apply, hS, RCLike.inner_apply, conj_trivial, ← sq]]
      simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (μ := μB)
        (F := F) (fun ξ ↦ ‖(v : T → ℝ) ξ‖ ^ 2) hm_F
        (by simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp v).integrable_sq) h_dom h_ae
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp htend_sq)
  exact ⟨hmem, hae_S, htend⟩

/-- Nonnegativity $0 \le \langle (\mathrm{Id} - \widetilde{K}) v, v \rangle_{L^2}$ on all of
$L^2(\mathbb{T})$. -/
theorem inner_id_sub_fputWeightedKLp_nonneg {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    (v : Lp ℝ 2 brillouinMeasure) :
    0 ≤ ⟪(1 - fputWeightedKLp β γ hβ hγ) v, v⟫_ℝ := by
  set hpos := hpos_lsg hβ hγ
  set S := fputSqrtMultOpLp β γ hpos
  obtain ⟨hmem, _, htend⟩ := cutoff_approx_via_sqrtMult hβ hγ v
  let uₙ : ℕ → Lp ℝ 2 μB := fun n ↦ (hmem n).toLp _
  have hnonneg_n : ∀ n : ℕ, 0 ≤ ⟪(1 - fputWeightedKLp β γ hβ hγ) (S (uₙ n)), S (uₙ n)⟫_ℝ :=
    fun n ↦ by
      have hadj := ContinuousLinearMap.adjoint_inner_right S
        ((1 - fputWeightedKLp β γ hβ hγ) (S (uₙ n))) (uₙ n)
      rw [← ContinuousLinearMap.star_eq_adjoint, isSelfAdjoint_fputSqrtMultOpLp β γ hpos] at hadj
      have hconj := ContinuousLinearMap.ext_iff.mp (id_sub_fputWeightedKLp_conj_eq hβ hγ) (uₙ n)
      simp only [ContinuousLinearMap.comp_apply, neg_apply] at hconj
      dsimp only [S] at hadj ⊢
      rw [hadj, hconj, inner_neg_left, neg_nonneg]
      exact inner_fputLinearizedOpLp_nonpos β γ hpos (uₙ n)
  have htend_ip : Tendsto
      (fun n ↦ ⟪(1 - fputWeightedKLp β γ hβ hγ) (S (uₙ n)), S (uₙ n)⟫_ℝ) atTop
      (𝓝 ⟪(1 - fputWeightedKLp β γ hβ hγ) v, v⟫_ℝ) :=
    ((1 - fputWeightedKLp β γ hβ hγ).continuous.tendsto v |>.comp htend).inner htend
  exact ge_of_tendsto htend_ip (Eventually.of_forall hnonneg_n)

/-- Exact eigenspace characterization $\mathrm{Ker}(\mathrm{Id} - \widetilde{K}) =
a^{1/2}\,\mathrm{Ker}\,L$. -/
theorem ker_id_sub_fputWeightedKLp_eq_map {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    LinearMap.ker (1 - fputWeightedKLp β γ hβ hγ).toLinearMap =
      Submodule.map
        (fputSqrtMultOpLp β γ
          (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ)
        ).toLinearMap
        (rayleighJeansSpanL2 β γ
          (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ)) := by
  set hpos := hpos_lsg hβ hγ
  set S := fputSqrtMultOpLp β γ hpos
  ext v; rw [LinearMap.mem_ker, Submodule.mem_map]
  constructor
  · intro hv
    have hv_eq : v = fputWeightedKLp β γ hβ hγ v := by
      have hv' : v - fputWeightedKLp β γ hβ hγ v = 0 := by simpa using hv
      exact sub_eq_zero.mp hv'
    have hv_mem4 : MemLp (v : T → ℝ) 4 μB := by
      have h4 := (memLp_four_fputWeightedK1Lp hβ hγ v).neg.add
        ((memLp_four_fputWeightedK2Lp hpos v).const_mul 2)
      refine h4.ae_eq ?_
      have hve : (v : T → ℝ) =ᵐ[μB] (fputWeightedKLp β γ hβ hγ v : T → ℝ) := Lp.ext_iff.mp hv_eq
      refine (hve.trans ?_).symm
      simp only [fputWeightedKLp_def, add_apply, neg_apply, smul_apply]
      filter_upwards [Lp.coeFn_add (-fputWeightedK1Lp β γ hβ hγ v)
          ((2 : ℝ) • fputWeightedK2Lp β γ hpos v),
        Lp.coeFn_neg (fputWeightedK1Lp β γ hβ hγ v),
        Lp.coeFn_smul (2 : ℝ) (fputWeightedK2Lp β γ hpos v)] with ξ h1 h2 h3
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 ⊢
      rw [h1, h2, h3]
    obtain ⟨C₁, hC₁, hbd₁⟩ := exists_fputWeightedK1Lp_l4_to_linfty hβ hγ
    obtain ⟨C₂, hC₂, hbd₂⟩ := exists_fputWeightedK2Lp_l4_to_linfty hpos
    set N4 : ℝ := (eLpNorm (v : T → ℝ) 4 μB).toReal
    set M : ℝ := (C₁ + 2 * C₂) * N4
    have hM_nn : 0 ≤ M := by positivity
    have hv_bd : ∀ᵐ ξ ∂μB, |(v : T → ℝ) ξ| ≤ M := by
      have hve := Lp.ext_iff.mp hv_eq
      filter_upwards [hve, hbd₁ v hv_mem4, hbd₂ v hv_mem4,
        Lp.coeFn_add (-fputWeightedK1Lp β γ hβ hγ v) ((2 : ℝ) • fputWeightedK2Lp β γ hpos v),
        Lp.coeFn_neg (fputWeightedK1Lp β γ hβ hγ v),
        Lp.coeFn_smul (2 : ℝ) (fputWeightedK2Lp β γ hpos v)]
        with ξ hξ h1 h2 hadd hneg hsm
      simp only [fputWeightedKLp_def, add_apply, neg_apply, smul_apply] at hξ
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hadd hneg hsm
      rw [hξ, hadd, hneg, hsm]
      calc |-(fputWeightedK1Lp β γ hβ hγ v : T → ℝ) ξ +
              2 * (fputWeightedK2Lp β γ hpos v : T → ℝ) ξ|
          ≤ |-(fputWeightedK1Lp β γ hβ hγ v : T → ℝ) ξ| +
              |2 * (fputWeightedK2Lp β γ hpos v : T → ℝ) ξ| := abs_add_le _ _
        _ = |(fputWeightedK1Lp β γ hβ hγ v : T → ℝ) ξ| +
              2 * |(fputWeightedK2Lp β γ hpos v : T → ℝ) ξ| := by
            rw [abs_neg, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
        _ ≤ C₁ * N4 + 2 * (C₂ * N4) := add_le_add h1 (mul_le_mul_of_nonneg_left h2 zero_le_two)
        _ = M := by dsimp [M]; ring
    set f := rayleighJeans fputDispersion β γ
    let u_pt : T → ℝ := fun ξ ↦ fputInvSqrtFreq β γ ξ * (v : T → ℝ) ξ
    let g_pt : T → ℝ := fun ξ ↦ u_pt ξ / f ξ
    obtain ⟨cf, Cf, hcf, hle_f, hfb⟩ := exists_bounds_rayleighJeans_fput hpos
    have hCf0 : 0 < Cf := hcf.trans_le hle_f
    have hu_int : Integrable u_pt μB := by
      have hm : AEStronglyMeasurable u_pt μB :=
        (measurable_fputInvSqrtFreq hpos).aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)
      exact ((integrable_fputInvSqrtFreq hpos).const_mul M).mono' hm
        (hv_bd.mono fun ξ hξ ↦ by
          dsimp only [u_pt, Pi.smul_apply, smul_eq_mul]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fputInvSqrtFreq_nonneg β γ ξ)]
          exact (mul_le_mul_of_nonneg_left hξ (fputInvSqrtFreq_nonneg β γ ξ)).trans_eq
            (mul_comm _ _))
    have hg_int : Integrable g_pt μB := by
      have hm : AEStronglyMeasurable g_pt μB :=
        ((measurable_fputInvSqrtFreq hpos).mul (Lp.stronglyMeasurable v).measurable |>.div
          (rayleighJeans_fput_continuous hpos).measurable).aestronglyMeasurable
      exact (hu_int.norm.const_mul cf⁻¹).mono' hm (Eventually.of_forall fun ξ ↦ by
        dsimp only [g_pt]
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (rayleighJeans_fput_pos hpos ξ),
          div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hcf (hfb ξ).1) (abs_nonneg _))
    obtain ⟨hmem, _, htend⟩ := cutoff_approx_via_sqrtMult hβ hγ v
    let uₙ : ℕ → Lp ℝ 2 μB := fun n ↦ (hmem n).toLp _
    set M_w : T × T → ℝ := fun p ↦
      (fputDispersion p.1 * fputDispersion (fputResonantMap p.1 p.2) * fputDispersion p.2 *
          fputDispersion (fputFourthFreq p.1 p.2) / Real.sqrt (fputDenominatorPlus p.1 p.2)) *
        (f p.1 * f (fputResonantMap p.1 p.2) * f p.2 * f (fputFourthFreq p.1 p.2))
    have hf_m := (rayleighJeans_fput_continuous hpos).measurable
    have hf_pos : ∀ ξ, 0 < f ξ := rayleighJeans_fput_pos hpos
    have hM_nn : ∀ p, 0 ≤ M_w p := fun p ↦
      mul_nonneg (fputWeight_le p.1 p.2).1
        (mul_nonneg (mul_nonneg (mul_nonneg (hf_pos _).le (hf_pos _).le) (hf_pos _).le)
          (hf_pos _).le)
    have hM_meas : Measurable M_w := by
      have hm1 := measurable_fputResonantMap_lsg; have hm3 := measurable_fputFourthFreq_lsg
      have hmω := measurable_fputDispersion
      have hden : Measurable (Function.uncurry fputDenominatorPlus) := by
        have hm0 : Measurable (fun p : T × T ↦ toIcoTwoPi p.1 / 2) :=
          (measurable_toIcoTwoPi.comp measurable_fst).div_const 2
        have hm2 : Measurable (fun p : T × T ↦ toIcoTwoPi p.2 / 2) :=
          (measurable_toIcoTwoPi.comp measurable_snd).div_const 2
        rw [show Function.uncurry fputDenominatorPlus = fun p : T × T ↦
            (Real.cos (toIcoTwoPi p.1 / 2) + Real.cos (toIcoTwoPi p.2 / 2)) ^ 2 +
              4 * Real.sin (toIcoTwoPi p.1 / 2) * Real.sin (toIcoTwoPi p.2 / 2) from
          funext fun ⟨_, _⟩ ↦ fputDenominatorPlus_def _ _]
        fun_prop
      dsimp only [M_w]; fun_prop
    let Fₙ : ℕ → T × T → ℝ≥0∞ := fun n p ↦ ENNReal.ofReal (M_w p *
      ((uₙ n : T → ℝ) (fputFourthFreq p.1 p.2) / f (fputFourthFreq p.1 p.2) +
        (uₙ n : T → ℝ) p.2 / f p.2 - (uₙ n : T → ℝ) p.1 / f p.1 -
        (uₙ n : T → ℝ) (fputResonantMap p.1 p.2) / f (fputResonantMap p.1 p.2)) ^ 2)
    let F : T × T → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (M_w p *
      (g_pt (fputFourthFreq p.1 p.2) + g_pt p.2 - g_pt p.1 -
        g_pt (fputResonantMap p.1 p.2)) ^ 2)
    have hae_uₙ : ∀ᵐ ξ ∂μB, ∀ n : ℕ, (uₙ n : T → ℝ) ξ =
        if (1 : ℝ) / ((n : ℝ) + 1) ≤ fputSqrtFreq β γ ξ then u_pt ξ else 0 :=
      ae_all_iff.2 fun n ↦ (hmem n).coeFn_toLp
    have hae_lim : ∀ᵐ p : T × T ∂(Measure.prod μB μB),
        p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ fputResonantMap p.1 p.2 ≠ 0 ∧ fputFourthFreq p.1 p.2 ≠ 0 ∧
        (∀ n : ℕ, (uₙ n : T → ℝ) p.1 =
            (if (1 : ℝ) / ((n : ℝ) + 1) ≤ fputSqrtFreq β γ p.1 then u_pt p.1 else 0) ∧
          (uₙ n : T → ℝ) p.2 =
            (if (1 : ℝ) / ((n : ℝ) + 1) ≤ fputSqrtFreq β γ p.2 then u_pt p.2 else 0) ∧
          (uₙ n : T → ℝ) (fputResonantMap p.1 p.2) =
            (if (1 : ℝ) / ((n : ℝ) + 1) ≤ fputSqrtFreq β γ (fputResonantMap p.1 p.2) then
              u_pt (fputResonantMap p.1 p.2) else 0) ∧
          (uₙ n : T → ℝ) (fputFourthFreq p.1 p.2) =
            (if (1 : ℝ) / ((n : ℝ) + 1) ≤ fputSqrtFreq β γ (fputFourthFreq p.1 p.2) then
              u_pt (fputFourthFreq p.1 p.2) else 0)) := by
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μB) (ν := μB)).ae
          ae_ne_zero_brillouinMeasure,
        (Measure.quasiMeasurePreserving_snd (μ := μB) (ν := μB)).ae ae_ne_zero_brillouinMeasure,
        quasiMeasurePreserving_fputResonantMap.ae ae_ne_zero_brillouinMeasure,
        qmp_fputFourthFreq_lsg.ae ae_ne_zero_brillouinMeasure,
        (Measure.quasiMeasurePreserving_fst (μ := μB) (ν := μB)).ae hae_uₙ,
        (Measure.quasiMeasurePreserving_snd (μ := μB) (ν := μB)).ae hae_uₙ,
        quasiMeasurePreserving_fputResonantMap.ae hae_uₙ,
        qmp_fputFourthFreq_lsg.ae hae_uₙ]
        with p h0 h2 h1 h3 ha0 ha2 ha1 ha3
      exact ⟨h0, h2, h1, h3, fun n ↦ ⟨ha0 n, ha2 n, ha1 n, ha3 n⟩⟩
    have hae_F_le : ∀ᵐ p : T × T ∂(Measure.prod μB μB), F p ≤ liminf (fun n ↦ Fₙ n p) atTop := by
      filter_upwards [hae_lim] with p ⟨h0, h2, h1, h3, hval⟩
      obtain ⟨N0, hN0⟩ := exists_nat_one_div_lt ((fputSqrtFreq_pos_iff hpos p.1).2 h0)
      obtain ⟨N2, hN2⟩ := exists_nat_one_div_lt ((fputSqrtFreq_pos_iff hpos p.2).2 h2)
      obtain ⟨N1, hN1⟩ :=
        exists_nat_one_div_lt ((fputSqrtFreq_pos_iff hpos (fputResonantMap p.1 p.2)).2 h1)
      obtain ⟨N3, hN3⟩ :=
        exists_nat_one_div_lt ((fputSqrtFreq_pos_iff hpos (fputFourthFreq p.1 p.2)).2 h3)
      set N := max (max N0 N2) (max N1 N3)
      have hev : ∀ n, N ≤ n → Fₙ n p = F p := fun n hn ↦ by
        have hcmp : ∀ (Ni : ℕ) (ξ : T), Ni ≤ N → (1 : ℝ) / ((Ni : ℝ) + 1) < fputSqrtFreq β γ ξ →
            (1 : ℝ) / ((n : ℝ) + 1) ≤ fputSqrtFreq β γ ξ := fun Ni ξ hNi hlt ↦
          (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.succ_le_succ (hNi.trans hn))).trans hlt.le
        have c0 := hcmp N0 p.1 ((le_max_left _ _).trans (le_max_left _ _)) hN0
        have c2 := hcmp N2 p.2 ((le_max_right _ _).trans (le_max_left _ _)) hN2
        have c1 := hcmp N1 (fputResonantMap p.1 p.2)
          ((le_max_left _ _).trans (le_max_right _ _)) hN1
        have c3 := hcmp N3 (fputFourthFreq p.1 p.2)
          ((le_max_right _ _).trans (le_max_right _ _)) hN3
        dsimp only [Fₙ, F, g_pt]
        rw [(hval n).1, (hval n).2.1, (hval n).2.2.1, (hval n).2.2.2]
        simp only [c0, c2, c1, c3, ↓reduceIte]
      rw [(tendsto_atTop_of_eventually_const hev).liminf_eq]
    have hFₙ_meas : ∀ n : ℕ, Measurable (Fₙ n) := fun n ↦ by
      have hm_u := (Lp.stronglyMeasurable (uₙ n)).measurable
      have hm1 := measurable_fputResonantMap_lsg; have hm3 := measurable_fputFourthFreq_lsg
      have hm_g : Measurable (fun ξ : T ↦ (uₙ n : T → ℝ) ξ / f ξ) := hm_u.div hf_m
      dsimp only [Fₙ]; exact ENNReal.measurable_ofReal.comp (hM_meas.mul
        ((((hm_g.comp hm3).add (hm_g.comp measurable_snd)).sub
          (hm_g.comp measurable_fst)).sub (hm_g.comp hm1) |>.pow_const 2))
    have hF_meas : AEMeasurable F (Measure.prod μB μB) := by
      have hg_m : AEStronglyMeasurable g_pt μB := hg_int.1
      refine ENNReal.measurable_ofReal.comp_aemeasurable (hM_meas.aemeasurable.mul ?_)
      have h0 := hg_m.aemeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst (μ := μB) (ν := μB))
      have h2 := hg_m.aemeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := μB) (ν := μB))
      have h1 := hg_m.aemeasurable.comp_quasiMeasurePreserving
        quasiMeasurePreserving_fputResonantMap
      have h3 := hg_m.aemeasurable.comp_quasiMeasurePreserving qmp_fputFourthFreq_lsg
      exact (((h3.add h2).sub h0).sub h1).pow_const 2
    have h_inner_n : ∀ n : ℕ, ∫⁻ p : T × T, Fₙ n p ∂(Measure.prod μB μB) =
        ENNReal.ofReal (4 * ⟪(1 - fputWeightedKLp β γ hβ hγ) (S (uₙ n)), S (uₙ n)⟫_ℝ) := fun n ↦ by
      have hconj := ContinuousLinearMap.ext_iff.mp (id_sub_fputWeightedKLp_conj_eq hβ hγ) (uₙ n)
      simp only [ContinuousLinearMap.comp_apply, neg_apply] at hconj
      have hadj := ContinuousLinearMap.adjoint_inner_right S
        ((1 - fputWeightedKLp β γ hβ hγ) (S (uₙ n))) (uₙ n)
      rw [← ContinuousLinearMap.star_eq_adjoint, isSelfAdjoint_fputSqrtMultOpLp β γ hpos] at hadj
      have hL := inner_fputLinearizedOpLp_eq β γ hpos (uₙ n)
      have heq_r : 4 * ⟪(1 - fputWeightedKLp β γ hβ hγ) (S (uₙ n)), S (uₙ n)⟫_ℝ =
          ∫ p : T × T, M_w p * ((uₙ n : T → ℝ) (fputFourthFreq p.1 p.2) /
              f (fputFourthFreq p.1 p.2) + (uₙ n : T → ℝ) p.2 / f p.2 -
            (uₙ n : T → ℝ) p.1 / f p.1 - (uₙ n : T → ℝ) (fputResonantMap p.1 p.2) /
              f (fputResonantMap p.1 p.2)) ^ 2 ∂(Measure.prod μB μB) := by
        dsimp only [S] at hadj ⊢
        rw [hadj, hconj, inner_neg_left]
        dsimp only [M_w, f]; linarith
      have hu_n_bd : ∀ᵐ ξ ∂μB, |(uₙ n : T → ℝ) ξ| ≤ ((n : ℝ) + 1) * M := by
        filter_upwards [(hmem n).coeFn_toLp, hv_bd] with ξ hξ hvξ
        rw [hξ]; split_ifs with h
        · have hinv : fputInvSqrtFreq β γ ξ ≤ (n : ℝ) + 1 := by
            rw [fputInvSqrtFreq_def]
            simpa [one_div] using inv_anti₀ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) h
          rw [abs_mul, abs_of_nonneg (fputInvSqrtFreq_nonneg β γ ξ)]
          exact mul_le_mul hinv hvξ (abs_nonneg _) (by positivity)
        · rw [abs_zero]; positivity
      have hint_sq : Integrable (fun p : T × T ↦ M_w p * ((uₙ n : T → ℝ) (fputFourthFreq p.1 p.2) /
            f (fputFourthFreq p.1 p.2) + (uₙ n : T → ℝ) p.2 / f p.2 -
          (uₙ n : T → ℝ) p.1 / f p.1 - (uₙ n : T → ℝ) (fputResonantMap p.1 p.2) /
            f (fputResonantMap p.1 p.2)) ^ 2) (Measure.prod μB μB) := by
        have hm_u := (Lp.stronglyMeasurable (uₙ n)).measurable
        have hm1 := measurable_fputResonantMap_lsg; have hm3 := measurable_fputFourthFreq_lsg
        have hm_g : Measurable (fun ξ : T ↦ (uₙ n : T → ℝ) ξ / f ξ) := hm_u.div hf_m
        have hm_int : Measurable (fun p : T × T ↦ M_w p * ((uₙ n : T → ℝ) (fputFourthFreq p.1 p.2) /
              f (fputFourthFreq p.1 p.2) + (uₙ n : T → ℝ) p.2 / f p.2 -
            (uₙ n : T → ℝ) p.1 / f p.1 - (uₙ n : T → ℝ) (fputResonantMap p.1 p.2) /
              f (fputResonantMap p.1 p.2)) ^ 2) :=
          hM_meas.mul ((((hm_g.comp hm3).add (hm_g.comp measurable_snd)).sub
            (hm_g.comp measurable_fst)).sub (hm_g.comp hm1) |>.pow_const 2)
        have hM_le : ∀ p, M_w p ≤ Cf ^ 4 := fun p ↦
          (mul_le_mul (fputWeight_le p.1 p.2).2 ((mul_le_mul (mul_le_mul (mul_le_mul (hfb _).2
            (hfb _).2 (hf_pos _).le hCf0.le) (hfb _).2 (hf_pos _).le (mul_nonneg hCf0.le hCf0.le))
            (hfb _).2 (hf_pos _).le (mul_nonneg (mul_nonneg hCf0.le hCf0.le) hCf0.le)).trans_eq
            (by ring)) (mul_nonneg (mul_nonneg (mul_nonneg (hf_pos _).le (hf_pos _).le)
            (hf_pos _).le) (hf_pos _).le) zero_le_one).trans_eq (one_mul _)
        set B := ((n : ℝ) + 1) * M / cf
        have hae_bd : ∀ᵐ p : T × T ∂(Measure.prod μB μB),
            ‖M_w p * ((uₙ n : T → ℝ) (fputFourthFreq p.1 p.2) / f (fputFourthFreq p.1 p.2) +
              (uₙ n : T → ℝ) p.2 / f p.2 - (uₙ n : T → ℝ) p.1 / f p.1 -
              (uₙ n : T → ℝ) (fputResonantMap p.1 p.2) / f (fputResonantMap p.1 p.2)) ^ 2‖ ≤
              Cf ^ 4 * (4 * B) ^ 2 := by
          filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μB) (ν := μB)).ae hu_n_bd,
            (Measure.quasiMeasurePreserving_snd (μ := μB) (ν := μB)).ae hu_n_bd,
            quasiMeasurePreserving_fputResonantMap.ae hu_n_bd,
            qmp_fputFourthFreq_lsg.ae hu_n_bd] with p h0 h2 h1 h3
          have hdiv : ∀ {ξ : T}, |(uₙ n : T → ℝ) ξ| ≤ ((n : ℝ) + 1) * M →
              |(uₙ n : T → ℝ) ξ / f ξ| ≤ B := fun {ξ} hξ ↦ by
            rw [abs_div, abs_of_pos (hf_pos ξ)]
            exact div_le_div₀ (by positivity) hξ hcf (hfb ξ).1
          have hsum_bd : |(uₙ n : T → ℝ) (fputFourthFreq p.1 p.2) / f (fputFourthFreq p.1 p.2) +
              (uₙ n : T → ℝ) p.2 / f p.2 - (uₙ n : T → ℝ) p.1 / f p.1 -
              (uₙ n : T → ℝ) (fputResonantMap p.1 p.2) / f (fputResonantMap p.1 p.2)| ≤ 4 * B := by
            have hd0 := hdiv h0; have hd2 := hdiv h2; have hd1 := hdiv h1; have hd3 := hdiv h3
            dsimp only [Function.uncurry] at hd1 hd3
            rw [abs_le]
            constructor <;> linarith [(abs_le.mp hd0).1, (abs_le.mp hd0).2,
              (abs_le.mp hd1).1, (abs_le.mp hd1).2, (abs_le.mp hd2).1, (abs_le.mp hd2).2,
              (abs_le.mp hd3).1, (abs_le.mp hd3).2]
          rw [Real.norm_of_nonneg (mul_nonneg (hM_nn p) (sq_nonneg _)), ← sq_abs]
          exact mul_le_mul (hM_le p) (pow_le_pow_left₀ (abs_nonneg _) hsum_bd 2)
            (sq_nonneg _) (by positivity)
        exact (integrable_const _).mono' hm_int.aestronglyMeasurable hae_bd
      rw [heq_r]
      exact (ofReal_integral_eq_lintegral_ofReal hint_sq
        (Eventually.of_forall fun p ↦ mul_nonneg (hM_nn p) (sq_nonneg _))).symm
    have htend_ip : Tendsto
        (fun n ↦ ENNReal.ofReal (4 * ⟪(1 - fputWeightedKLp β γ hβ hγ) (S (uₙ n)), S (uₙ n)⟫_ℝ))
        atTop (𝓝 0) := by
      have h0 : 4 * ⟪(1 - fputWeightedKLp β γ hβ hγ) v, v⟫_ℝ = 0 := by
        have hv' : (1 - fputWeightedKLp β γ hβ hγ) v = 0 := by
          simpa [sub_apply] using sub_eq_zero.mpr hv_eq
        simp [hv']
      have ht := (((1 - fputWeightedKLp β γ hβ hγ).continuous.tendsto v |>.comp htend).inner
        htend).const_mul (4 : ℝ)
      rw [h0] at ht
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    have hF_zero : ∫⁻ p : T × T, F p ∂(Measure.prod μB μB) = 0 := by
      refine le_antisymm ?_ zero_le
      calc ∫⁻ p, F p ∂(Measure.prod μB μB)
          ≤ ∫⁻ p, liminf (fun n ↦ Fₙ n p) atTop ∂(Measure.prod μB μB) := lintegral_mono_ae hae_F_le
        _ ≤ liminf (fun n ↦ ∫⁻ p, Fₙ n p ∂(Measure.prod μB μB)) atTop :=
            MeasureTheory.lintegral_liminf_le hFₙ_meas
        _ = 0 := by simp_rw [h_inner_n]; exact htend_ip.liminf_eq
    have hae_F_zero := (lintegral_eq_zero_iff' hF_meas).mp hF_zero
    have hM_pos : ∀ᵐ p : T × T ∂(Measure.prod μB μB), 0 < M_w p := by
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μB) (ν := μB)).ae
          ae_ne_zero_brillouinMeasure,
        (Measure.quasiMeasurePreserving_snd (μ := μB) (ν := μB)).ae ae_ne_zero_brillouinMeasure,
        quasiMeasurePreserving_fputResonantMap.ae ae_ne_zero_brillouinMeasure,
        qmp_fputFourthFreq_lsg.ae ae_ne_zero_brillouinMeasure] with p h0 h2 h1 h3
      exact mul_pos (div_pos (mul_pos (mul_pos (mul_pos ((fputDispersion_pos_iff _).2 h0)
        ((fputDispersion_pos_iff _).2 h1)) ((fputDispersion_pos_iff _).2 h2))
        ((fputDispersion_pos_iff _).2 h3)) (Real.sqrt_pos.2 (fputDenominatorPlus_pos _ _)))
        (mul_pos (mul_pos (mul_pos (hf_pos _) (hf_pos _)) (hf_pos _)) (hf_pos _))
    have hinv_ae : IsCollisionalInvariantAE fputResonantMap g_pt := by
      rw [isCollisionalInvariantAE_def]
      filter_upwards [hae_F_zero, hM_pos] with p hp hMp
      have h0 : M_w p * (g_pt (fputFourthFreq p.1 p.2) + g_pt p.2 - g_pt p.1 -
          g_pt (fputResonantMap p.1 p.2)) ^ 2 = 0 :=
        (ENNReal.ofReal_eq_zero.mp hp).antisymm (mul_nonneg (hM_nn p) (sq_nonneg _))
      rw [mul_eq_zero, or_iff_right hMp.ne', sq_eq_zero_iff, fputFourthFreq_def] at h0
      linarith
    obtain ⟨c₀, c₁, hc⟩ := (fput_collisional_invariants_L1 hg_int).mp hinv_ae
    let z : Lp ℝ 2 μB := c₀ • rayleighJeansL2 β γ hpos + c₁ • dispMulRayleighJeansL2 β γ hpos
    refine ⟨z, mem_rayleighJeansSpanL2_iff.mpr ⟨c₀, c₁, rfl⟩, Lp.ext_iff.mpr ?_⟩
    filter_upwards [fputSqrtMultOpLp_coeFn β γ hpos z,
      Lp.coeFn_add (c₀ • rayleighJeansL2 β γ hpos) (c₁ • dispMulRayleighJeansL2 β γ hpos),
      Lp.coeFn_smul c₀ (rayleighJeansL2 β γ hpos),
      Lp.coeFn_smul c₁ (dispMulRayleighJeansL2 β γ hpos),
      rayleighJeansL2_coeFn β γ hpos, dispMulRayleighJeansL2_coeFn β γ hpos,
      ae_ne_zero_brillouinMeasure, hc]
      with ξ hS hadd hs1 hs2 hf1 hf2 hξ0 hcg
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hs1 hs2
    have hcg' : u_pt ξ / f ξ = c₀ + c₁ * fputDispersion ξ := hcg
    rw [div_eq_iff (hf_pos ξ).ne'] at hcg'
    change (fputSqrtMultOpLp β γ hpos z : T → ℝ) ξ = (v : T → ℝ) ξ
    rw [hS, hadd, hs1, hs2, hf1, hf2]
    rw [show c₀ * rayleighJeans fputDispersion β γ ξ +
          c₁ * (fputDispersion ξ * rayleighJeans fputDispersion β γ ξ) =
        (c₀ + c₁ * fputDispersion ξ) * f ξ from by dsimp only [f]; ring, ← hcg']
    dsimp only [u_pt]
    rw [← mul_assoc, fputInvSqrtFreq_def,
      mul_inv_cancel₀ ((fputSqrtFreq_pos_iff hpos ξ).2 hξ0).ne', one_mul]
  · rintro ⟨z, hz, rfl⟩
    have hLz : fputLinearizedOpLp β γ hpos z = 0 := mem_ker_fputLinearizedOpLp_iff.mpr hz
    have hconj := ContinuousLinearMap.ext_iff.mp (id_sub_fputWeightedKLp_conj_eq hβ hγ) z
    simp only [ContinuousLinearMap.comp_apply, neg_apply, hLz, neg_zero] at hconj
    exact injective_fputSqrtMultOpLp β γ hpos (by simpa [map_zero] using hconj)

end PositivityAndKernel

/-! ### 3. Spectral Gap for $\mathrm{Id} - \widetilde{K}$ and Proposition 8.6 -/

section SpectralGapAndProp85

private lemma cauchy_schwarz_of_pos_semidef {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T : H →L[ℝ] H} (hsa : IsSelfAdjoint T)
    (hnonneg : ∀ x : H, 0 ≤ ⟪T x, x⟫_ℝ) (x y : H) :
    ⟪T x, y⟫_ℝ ^ 2 ≤ ⟪T x, x⟫_ℝ * ⟪T y, y⟫_ℝ := by
  have hsym : ⟪T y, x⟫_ℝ = ⟪T x, y⟫_ℝ := by
    rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, hsa]
  have hquad : ∀ t : ℝ, 0 ≤ ⟪T x, x⟫_ℝ + 2 * t * ⟪T x, y⟫_ℝ + t ^ 2 * ⟪T y, y⟫_ℝ := fun t ↦ by
    have h := hnonneg (x + t • y)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, starRingEnd_apply, star_trivial, hsym] at h
    linarith
  rcases eq_or_lt_of_le (hnonneg y) with hy0 | hy_pos
  · rw [← hy0]
    by_cases hxy : ⟪T x, y⟫_ℝ = 0
    · simp [hxy]
    · have hbad := hquad (-(⟪T x, x⟫_ℝ + 1) / (2 * ⟪T x, y⟫_ℝ))
      have hmul : 2 * (-(⟪T x, x⟫_ℝ + 1) / (2 * ⟪T x, y⟫_ℝ)) * ⟪T x, y⟫_ℝ =
          -(⟪T x, x⟫_ℝ + 1) := by field_simp [hxy]
      rw [← hy0, mul_zero, add_zero, hmul] at hbad
      linarith
  · have h := mul_le_mul_of_nonneg_left (hquad (-⟪T x, y⟫_ℝ / ⟪T y, y⟫_ℝ)) hy_pos.le
    rw [mul_zero] at h
    have h1 : ⟪T y, y⟫_ℝ * (⟪T x, x⟫_ℝ + 2 * (-⟪T x, y⟫_ℝ / ⟪T y, y⟫_ℝ) * ⟪T x, y⟫_ℝ +
        (-⟪T x, y⟫_ℝ / ⟪T y, y⟫_ℝ) ^ 2 * ⟪T y, y⟫_ℝ) =
        ⟪T x, x⟫_ℝ * ⟪T y, y⟫_ℝ - ⟪T x, y⟫_ℝ ^ 2 := by
      field_simp [hy_pos.ne']; ring
    linarith

/-- Spectral gap for $\mathrm{Id} - \widetilde{K}$ on
$\mathrm{Ker}(\mathrm{Id} - \widetilde{K})^\perp$ inside $L^2(\mathbb{T})$. -/
theorem spectral_gap_id_sub_fputWeightedKLp {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ v ∈ (LinearMap.ker (1 - fputWeightedKLp β γ hβ hγ).toLinearMap)ᗮ,
        δ * ‖v‖ ^ 2 ≤ ⟪(1 - fputWeightedKLp β γ hβ hγ) v, v⟫_ℝ := by
  set hpos := hpos_lsg hβ hγ
  set S := fputSqrtMultOpLp β γ hpos
  set Ktilde := fputWeightedKLp β γ hβ hγ
  set T_op := (1 : Lp ℝ 2 μB →L[ℝ] Lp ℝ 2 μB) - Ktilde
  set W := LinearMap.ker T_op.toLinearMap
  have hW_eq : W = Submodule.span ℝ
      {S (rayleighJeansL2 β γ hpos), S (dispMulRayleighJeansL2 β γ hpos)} := by
    rw [show W = LinearMap.ker (1 - fputWeightedKLp β γ hβ hγ).toLinearMap from rfl,
      ker_id_sub_fputWeightedKLp_eq_map hβ hγ, rayleighJeansSpanL2_def, Submodule.map_span,
      Set.image_insert_eq, Set.image_singleton]
    rfl
  have : FiniteDimensional ℝ W := by
    rw [hW_eq]; exact FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace (K := W)
  let K₀ : Lp ℝ 2 μB →L[ℝ] Lp ℝ 2 μB := Ktilde.comp Wᗮ.starProjection
  have hK₀_comp : IsCompactOperator K₀ := (isCompactOperator_fputWeightedKLp hβ hγ).comp_clm _
  have hnot1 : ¬Module.End.HasEigenvalue (K₀ : Module.End ℝ (Lp ℝ 2 μB)) 1 := by
    intro hev
    obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
    have hv_eq : K₀ v = v := by simpa using hv.apply_eq_smul
    have hv_ne : v ≠ 0 := hv.2
    have hv_orth : v ∈ Wᗮ := by
      rw [Submodule.mem_orthogonal]; intro w hw
      have hKw : Ktilde w = w := by
        have hw' : T_op w = 0 := by simpa [W] using hw
        exact (sub_eq_zero.mp hw').symm
      rw [← hv_eq]
      change ⟪w, Ktilde (Wᗮ.starProjection v)⟫_ℝ = 0
      rw [← ContinuousLinearMap.adjoint_inner_left Ktilde (Wᗮ.starProjection v) w,
        ← ContinuousLinearMap.star_eq_adjoint, isSelfAdjoint_fputWeightedKLp hβ hγ, hKw]
      exact (Submodule.mem_orthogonal _ _).mp (Submodule.starProjection_apply_mem Wᗮ v) w hw
    have hv_ker : v ∈ W := by
      rw [LinearMap.mem_ker]; change v - Ktilde v = 0
      rw [sub_eq_zero]
      conv_rhs => rw [← Submodule.starProjection_eq_self_iff.mpr hv_orth]
      exact hv_eq.symm
    exact hv_ne (by simpa [Submodule.inf_orthogonal_eq_bot] using
      (Submodule.mem_inf.mpr ⟨hv_ker, hv_orth⟩))
  obtain ⟨C, hC⟩ := hK₀_comp.antilipschitz_of_not_hasEigenvalue one_ne_zero hnot1
  set C₁ : ℝ := max (C : ℝ) 1
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hanti : ∀ v ∈ Wᗮ, ‖v‖ ≤ C₁ * ‖T_op v‖ := fun v hv ↦ by
    have hdist := hC.le_mul_dist v 0
    simp only [dist_zero_right, map_zero] at hdist
    have hmap : (K₀ - (1 : ℝ) • 1) v = -(T_op v) := by
      simp only [sub_apply, one_apply_eq_self, one_smul,
        K₀, ContinuousLinearMap.comp_apply, Submodule.starProjection_eq_self_iff.mpr hv, T_op]
      abel
    rw [hmap, norm_neg] at hdist
    exact hdist.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  set B : ℝ := max ‖T_op‖ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hT_sa : IsSelfAdjoint T_op :=
    (IsSelfAdjoint.one (Lp ℝ 2 μB →L[ℝ] Lp ℝ 2 μB)).sub (isSelfAdjoint_fputWeightedKLp hβ hγ)
  refine ⟨1 / (B * C₁ ^ 2), by positivity, fun v hv ↦ ?_⟩
  by_cases hTv : ‖T_op v‖ = 0
  · have h1 := hanti v hv; rw [hTv, mul_zero] at h1
    have hv0 : v = 0 := norm_eq_zero.mp (le_antisymm h1 (norm_nonneg v))
    simp [hv0]
  · have hTv_pos : 0 < ‖T_op v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hTv)
    have hcs := cauchy_schwarz_of_pos_semidef hT_sa (inner_id_sub_fputWeightedKLp_nonneg hβ hγ)
      v (T_op v)
    rw [real_inner_comm, real_inner_self_eq_norm_sq] at hcs
    have hbound : ⟪T_op (T_op v), T_op v⟫_ℝ ≤ B * ‖T_op v‖ ^ 2 := by
      calc ⟪T_op (T_op v), T_op v⟫_ℝ ≤ ‖T_op (T_op v)‖ * ‖T_op v‖ :=
            le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)
        _ ≤ (‖T_op‖ * ‖T_op v‖) * ‖T_op v‖ :=
            mul_le_mul_of_nonneg_right (T_op.le_opNorm _) (norm_nonneg _)
        _ = ‖T_op‖ * ‖T_op v‖ ^ 2 := by ring
        _ ≤ B * ‖T_op v‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have h4 : ‖T_op v‖ ^ 2 * ‖T_op v‖ ^ 2 ≤ (B * ⟪T_op v, v⟫_ℝ) * ‖T_op v‖ ^ 2 := by
      have hnon : 0 ≤ ⟪T_op v, v⟫_ℝ := inner_id_sub_fputWeightedKLp_nonneg hβ hγ v
      calc ‖T_op v‖ ^ 2 * ‖T_op v‖ ^ 2 = (‖T_op v‖ ^ 2) ^ 2 := by ring
        _ ≤ ⟪T_op v, v⟫_ℝ * ⟪T_op (T_op v), T_op v⟫_ℝ := hcs
        _ ≤ ⟪T_op v, v⟫_ℝ * (B * ‖T_op v‖ ^ 2) := mul_le_mul_of_nonneg_left hbound hnon
        _ = (B * ⟪T_op v, v⟫_ℝ) * ‖T_op v‖ ^ 2 := by ring
    have h2 : ‖T_op v‖ ^ 2 ≤ B * ⟪T_op v, v⟫_ℝ :=
      le_of_mul_le_mul_right h4 (sq_pos_of_pos hTv_pos)
    have hv2 : ‖v‖ ^ 2 ≤ C₁ ^ 2 * ‖T_op v‖ ^ 2 := by
      calc ‖v‖ ^ 2 ≤ (C₁ * ‖T_op v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hanti v hv) 2
        _ = C₁ ^ 2 * ‖T_op v‖ ^ 2 := by ring
    calc (1 / (B * C₁ ^ 2)) * ‖v‖ ^ 2 ≤ (1 / (B * C₁ ^ 2)) * (C₁ ^ 2 * (B * ⟪T_op v, v⟫_ℝ)) :=
          mul_le_mul_of_nonneg_left (hv2.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)))
            (by positivity)
      _ = ⟪T_op v, v⟫_ℝ := by field_simp [hB_pos.ne', hC₁_pos.ne']

/-- **Proposition 8.6** (`\label{propositiondissipation}`, Section 8.3, lines 2800–2802): for
$\beta \ge 0, \gamma > 0$ (in particular $\beta, \gamma > 0$), there exists $\delta > 0$ such that
for all $g \in L^2(\mathbb{T})$ with $g \perp_{L^2_a} \mathrm{Ker}\,L$,
$\delta \int_{\mathbb{T}} a(\xi) |g(\xi)|^2\,\mathrm{d}\xi \le \langle -L g, g \rangle_{L^2}$. -/
theorem fputLinearizedOpLp_coercive_of_weighted_orthogonal {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : Lp ℝ 2 brillouinMeasure,
      (∀ φ ∈ rayleighJeansSpanL2 β γ
          (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ),
        ∫ ξ, fputCollisionFreq β γ ξ * ((g : AddCircle (2 * Real.pi) → ℝ) ξ *
          (φ : AddCircle (2 * Real.pi) → ℝ) ξ) ∂brillouinMeasure = 0) →
      δ * ∫ ξ, fputCollisionFreq β γ ξ * ((g : AddCircle (2 * Real.pi) → ℝ) ξ) ^ 2
          ∂brillouinMeasure ≤
        -⟪fputLinearizedOpLp β γ
          (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ)
          g, g⟫_ℝ := by
  set hpos := hpos_lsg hβ hγ
  set S := fputSqrtMultOpLp β γ hpos
  obtain ⟨δ, hδ, hgap⟩ := spectral_gap_id_sub_fputWeightedKLp hβ hγ
  refine ⟨δ, hδ, fun g hg ↦ ?_⟩
  have hSg_orth : S g ∈ (LinearMap.ker (1 - fputWeightedKLp β γ hβ hγ).toLinearMap)ᗮ := by
    rw [ker_id_sub_fputWeightedKLp_eq_map hβ hγ, Submodule.mem_orthogonal]
    rintro w hw
    obtain ⟨φ, hφ, rfl⟩ := Submodule.mem_map.mp hw
    have hip : ⟪S g, S φ⟫_ℝ = 0 := by
      rw [MeasureTheory.L2.inner_def]
      refine (integral_congr_ae ?_).trans (hg φ hφ)
      filter_upwards [fputSqrtMultOpLp_coeFn β γ hpos g, fputSqrtMultOpLp_coeFn β γ hpos φ]
        with ξ h1 h2
      rw [RCLike.inner_apply, conj_trivial, h1, h2]
      have hsq : fputSqrtFreq β γ ξ * fputSqrtFreq β γ ξ = fputCollisionFreq β γ ξ := by
        rw [fputSqrtFreq_def, Real.mul_self_sqrt (fputCollisionFreq_nonneg hpos ξ)]
      calc fputSqrtFreq β γ ξ * (φ : T → ℝ) ξ * (fputSqrtFreq β γ ξ * (g : T → ℝ) ξ)
          = (fputSqrtFreq β γ ξ * fputSqrtFreq β γ ξ) * ((g : T → ℝ) ξ * (φ : T → ℝ) ξ) := by ring
        _ = fputCollisionFreq β γ ξ * ((g : T → ℝ) ξ * (φ : T → ℝ) ξ) := by rw [hsq]
    rwa [real_inner_comm]
  have h1 := hgap (S g) hSg_orth
  have hadj := ContinuousLinearMap.adjoint_inner_right S
    ((1 - fputWeightedKLp β γ hβ hγ) (S g)) g
  rw [← ContinuousLinearMap.star_eq_adjoint, isSelfAdjoint_fputSqrtMultOpLp β γ hpos] at hadj
  have hconj := ContinuousLinearMap.ext_iff.mp (id_sub_fputWeightedKLp_conj_eq hβ hγ) g
  simp only [ContinuousLinearMap.comp_apply, neg_apply] at hconj
  dsimp only [S] at h1 hadj
  rw [hadj, hconj, inner_neg_left, ← real_inner_self_eq_norm_sq,
    inner_fputSqrtMultOpLp_self β γ hpos g] at h1
  exact h1

end SpectralGapAndProp85

/-! ### 4. $a$-Weighted Decomposition, Repaired Corollary 8.7, and Dissipation Counterexample -/

section WeightedDecompAndDissipationDiscrepancy

/-- Weighted kernel subspace $W = a^{1/2}\,\mathrm{Ker}\,L \subseteq L^2(\mathbb{T})$. -/
def fputWeightedKernelSpan (β γ : ℝ) (hβ : 0 ≤ β) (hγ : 0 < γ) :
    Submodule ℝ (Lp ℝ 2 brillouinMeasure) :=
  Submodule.map (fputSqrtMultOpLp β γ (hpos_lsg hβ hγ)).toLinearMap
    (rayleighJeansSpanL2 β γ (hpos_lsg hβ hγ))

theorem fputWeightedKernelSpan_def (β γ : ℝ) (hβ : 0 ≤ β) (hγ : 0 < γ) :
    fputWeightedKernelSpan β γ hβ hγ =
      Submodule.map (fputSqrtMultOpLp β γ
          (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ)
        ).toLinearMap
        (rayleighJeansSpanL2 β γ
          (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ)) := by
  rfl

local instance instHasOrthogonalProjectionFputWeightedKernelSpan (β γ : ℝ)
    (hβ : 0 ≤ β) (hγ : 0 < γ) :
    (fputWeightedKernelSpan β γ hβ hγ).HasOrthogonalProjection := by
  set S := fputSqrtMultOpLp β γ (hpos_lsg hβ hγ)
  have hW_eq : fputWeightedKernelSpan β γ hβ hγ = Submodule.span ℝ
      {S (rayleighJeansL2 β γ (hpos_lsg hβ hγ)),
       S (dispMulRayleighJeansL2 β γ (hpos_lsg hβ hγ))} := by
    rw [fputWeightedKernelSpan_def, rayleighJeansSpanL2_def, Submodule.map_span,
      Set.image_insert_eq, Set.image_singleton]
    rfl
  have : FiniteDimensional ℝ (fputWeightedKernelSpan β γ hβ hγ) := by
    rw [hW_eq]; exact FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
  have : CompleteSpace (fputWeightedKernelSpan β γ hβ hγ) := FiniteDimensional.completeSpace ℝ _
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace (K := fputWeightedKernelSpan β γ hβ hγ)

/-- $a$-weighted orthogonal projection $g^{\perp_a}$ onto $(\mathrm{Ker}\,L)^{\perp_a}$ inside
$L^2(\mathbb{T})$. -/
def fputWeightedPerp (β γ : ℝ) (hβ : 0 ≤ β) (hγ : 0 < γ) (g : Lp ℝ 2 brillouinMeasure) :
    Lp ℝ 2 brillouinMeasure :=
  let S := fputSqrtMultOpLp β γ (hpos_lsg hβ hγ)
  let w := (fputWeightedKernelSpan β γ hβ hγ).starProjection (S g)
  have hw : w ∈ fputWeightedKernelSpan β γ hβ hγ := Submodule.starProjection_apply_mem _ _
  g - (Submodule.mem_map.mp hw).choose

/-- Characterization of `fputWeightedPerp`: $g = g^{\parallel} + g^{\perp_a}$ with
$g^{\parallel} = c_0 \mathfrak{f} + c_1 \omega\mathfrak{f} \in \mathrm{Ker}\,L$,
$g^{\perp_a} \perp_{L^2_a} \mathrm{Ker}\,L$, $a^{1/2} g^{\perp_a} = P_W^\perp (a^{1/2} g)$, and
$\langle -Lg, g\rangle = \langle -Lg^{\perp_a}, g^{\perp_a}\rangle$. -/
theorem exists_weighted_kernel_decomp {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    (g : Lp ℝ 2 brillouinMeasure) :
    let g_perp := fputWeightedPerp β γ hβ hγ g
    let g_par := g - g_perp
    ∃ c₀ c₁ : ℝ,
      g_par = c₀ • rayleighJeansL2 β γ
          (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ) +
        c₁ • dispMulRayleighJeansL2 β γ
          (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ) ∧
      g_par ∈ rayleighJeansSpanL2 β γ
        (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ) ∧
      (∀ φ ∈ rayleighJeansSpanL2 β γ
          (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ),
        ∫ ξ, fputCollisionFreq β γ ξ *
          ((g_perp : AddCircle (2 * Real.pi) → ℝ) ξ *
            (φ : AddCircle (2 * Real.pi) → ℝ) ξ) ∂brillouinMeasure = 0) ∧
      -⟪fputLinearizedOpLp β γ
          (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ) g, g⟫_ℝ =
        -⟪fputLinearizedOpLp β γ
          (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ)
          g_perp, g_perp⟫_ℝ ∧
      fputSqrtMultOpLp β γ
          (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ) g_perp =
        (fputWeightedKernelSpan β γ hβ hγ)ᗮ.starProjection
          (fputSqrtMultOpLp β γ
            (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ)
            g) := by
  let hpos := hpos_lsg hβ hγ
  set S := fputSqrtMultOpLp β γ hpos
  set W := fputWeightedKernelSpan β γ hβ hγ
  set w := W.starProjection (S g)
  have hw : w ∈ W := Submodule.starProjection_apply_mem W (S g)
  set g_par_raw := (Submodule.mem_map.mp hw).choose
  have hspec := (Submodule.mem_map.mp hw).choose_spec
  have hpar_eq : g - fputWeightedPerp β γ hβ hγ g = g_par_raw := by
    dsimp only [fputWeightedPerp]; change g - (g - g_par_raw) = g_par_raw; abel
  obtain ⟨c₀, c₁, hc⟩ := mem_rayleighJeansSpanL2_iff.mp hspec.1
  have hS_perp : S (fputWeightedPerp β γ hβ hγ g) = Wᗮ.starProjection (S g) := by
    rw [show fputWeightedPerp β γ hβ hγ g = g - g_par_raw by rfl, map_sub]
    dsimp only [S]
    change fputSqrtMultOpLp β γ hpos g - (fputSqrtMultOpLp β γ hpos).toLinearMap g_par_raw =
      Wᗮ.starProjection (fputSqrtMultOpLp β γ hpos g)
    rw [hspec.2, Submodule.starProjection_orthogonal_val]
  have horth : ∀ φ ∈ rayleighJeansSpanL2 β γ hpos,
      ∫ ξ, fputCollisionFreq β γ ξ *
        ((fputWeightedPerp β γ hβ hγ g : T → ℝ) ξ * (φ : T → ℝ) ξ) ∂μB = 0 := fun φ hφ ↦ by
    have hmem_orth : S (fputWeightedPerp β γ hβ hγ g) ∈ Wᗮ := by
      rw [hS_perp]; exact Submodule.starProjection_apply_mem Wᗮ (S g)
    have hip : ⟪S (fputWeightedPerp β γ hβ hγ g), S φ⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal W _).mp hmem_orth (S φ) (Submodule.mem_map.mpr ⟨φ, hφ, rfl⟩)
    rw [← hip, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [fputSqrtMultOpLp_coeFn β γ hpos (fputWeightedPerp β γ hβ hγ g),
      fputSqrtMultOpLp_coeFn β γ hpos φ] with ξ h1 h2
    change (S (fputWeightedPerp β γ hβ hγ g) : T → ℝ) ξ =
      fputSqrtFreq β γ ξ * (fputWeightedPerp β γ hβ hγ g : T → ℝ) ξ at h1
    change (S φ : T → ℝ) ξ = fputSqrtFreq β γ ξ * (φ : T → ℝ) ξ at h2
    rw [RCLike.inner_apply, conj_trivial, h1, h2]
    have hsq : fputSqrtFreq β γ ξ * fputSqrtFreq β γ ξ = fputCollisionFreq β γ ξ := by
      rw [fputSqrtFreq_def, Real.mul_self_sqrt (fputCollisionFreq_nonneg hpos ξ)]
    calc fputCollisionFreq β γ ξ * ((fputWeightedPerp β γ hβ hγ g : T → ℝ) ξ * (φ : T → ℝ) ξ)
        = (fputSqrtFreq β γ ξ * fputSqrtFreq β γ ξ) *
            ((fputWeightedPerp β γ hβ hγ g : T → ℝ) ξ * (φ : T → ℝ) ξ) := by rw [hsq]
      _ = (fputSqrtFreq β γ ξ * (φ : T → ℝ) ξ) *
            (fputSqrtFreq β γ ξ * (fputWeightedPerp β γ hβ hγ g : T → ℝ) ξ) := by ring
  have hinner_eq : -⟪fputLinearizedOpLp β γ hpos g, g⟫_ℝ =
      -⟪fputLinearizedOpLp β γ hpos (fputWeightedPerp β γ hβ hγ g),
        fputWeightedPerp β γ hβ hγ g⟫_ℝ := by
    have hLg_par : fputLinearizedOpLp β γ hpos g_par_raw = 0 :=
      mem_ker_fputLinearizedOpLp_iff.mpr hspec.1
    have hg_split : g = g_par_raw + fputWeightedPerp β γ hβ hγ g := by rw [← hpar_eq]; abel
    have hadj : ⟪fputLinearizedOpLp β γ hpos (fputWeightedPerp β γ hβ hγ g), g_par_raw⟫_ℝ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        isSelfAdjoint_fputLinearizedOpLp β γ hpos, hLg_par, inner_zero_right]
    conv_lhs => rw [hg_split]
    rw [map_add, hLg_par, zero_add, inner_add_right, hadj, zero_add]
  refine ⟨c₀, c₁, ?_, ?_, horth, hinner_eq, hS_perp⟩
  · rw [hpar_eq]; exact hc.symm
  · rw [hpar_eq]; exact hspec.1

/-- **Sharp Repaired Corollary 8.7** (time-integrated dissipation inequality for the $a$-orthogonal
component $(e^{tL} g_0)^{\perp_a}$): for all $\beta \ge 0$, $\gamma > 0$, $g_0 \in L^2(\mathbb{T})$,
and $T \ge 0$,
$\int_0^T \int_{\mathbb{T}} a(\xi) |(e^{tL} g_0)^{\perp_a}(\xi)|^2\,\mathrm{d}\xi\,\mathrm{d}t
\le C \|g_0\|_{L^2}^2$. -/
theorem fputLinearizedSemigroupLp_repaired_dissipation_le {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g₀ : Lp ℝ 2 brillouinMeasure) (T_len : ℝ), 0 ≤ T_len →
      IntervalIntegrable (fun t ↦ ∫ ξ, fputCollisionFreq β γ ξ *
          ((fputWeightedPerp β γ hβ hγ (fputLinearizedSemigroupLp β γ
            (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ)
              t g₀) :
            AddCircle (2 * Real.pi) → ℝ) ξ) ^ 2 ∂brillouinMeasure) volume 0 T_len ∧
      ∫ t in (0 : ℝ)..T_len, (∫ ξ, fputCollisionFreq β γ ξ *
          ((fputWeightedPerp β γ hβ hγ (fputLinearizedSemigroupLp β γ
            (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ)
              t g₀) :
            AddCircle (2 * Real.pi) → ℝ) ξ) ^ 2 ∂brillouinMeasure) ≤ C * ‖g₀‖ ^ 2 := by
  let hpos := hpos_lsg hβ hγ
  set S := fputSqrtMultOpLp β γ hpos
  obtain ⟨δ, hδ, hprop85⟩ := fputLinearizedOpLp_coercive_of_weighted_orthogonal hβ hγ
  refine ⟨1 / (2 * δ), by positivity, fun g₀ T_len hT ↦ ?_⟩
  let u : ℝ → Lp ℝ 2 μB := fun t ↦ fputLinearizedSemigroupLp β γ hpos t g₀
  let D : ℝ → ℝ := fun t ↦ ∫ ξ, fputCollisionFreq β γ ξ *
    ((fputWeightedPerp β γ hβ hγ (u t) : T → ℝ) ξ) ^ 2 ∂μB
  have hD_eq : D = fun t ↦ ‖(fputWeightedKernelSpan β γ hβ hγ)ᗮ.starProjection (S (u t))‖ ^ 2 := by
    ext t
    obtain ⟨_, _, _, _, _, _, h_proj⟩ := exists_weighted_kernel_decomp hβ hγ (u t)
    dsimp only [D, S]
    rw [← inner_fputSqrtMultOpLp_self β γ hpos (fputWeightedPerp β γ hβ hγ (u t)), h_proj,
      real_inner_self_eq_norm_sq]
  have hu_cont : Continuous u := by
    change Continuous (fun t ↦ fputLinearizedSemigroupLp β γ hpos t g₀)
    exact Continuous.clm_apply (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_fputLinearizedSemigroupLp β γ hpos t).continuousAt) continuous_const
  have hD_cont : Continuous D := by
    rw [hD_eq]
    exact (((fputWeightedKernelSpan β γ hβ hγ)ᗮ.starProjection.continuous.comp
      (S.continuous.comp hu_cont)).norm).pow 2
  have hD_int : IntervalIntegrable D volume 0 T_len := hD_cont.intervalIntegrable 0 T_len
  refine ⟨hD_int, ?_⟩
  let E : ℝ → ℝ := fun t ↦ ‖u t‖ ^ 2
  let E' : ℝ → ℝ := fun t ↦ 2 * ⟪fputLinearizedOpLp β γ hpos (u t), u t⟫_ℝ
  have hE_deriv : ∀ t : ℝ, HasDerivAt E (E' t) t := fun t ↦ by
    have hd := (hasDerivAt_fputLinearizedSemigroupLp_apply β γ hpos g₀ t).inner ℝ
      (hasDerivAt_fputLinearizedSemigroupLp_apply β γ hpos g₀ t)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun r ↦
      (real_inner_self_eq_norm_sq (u r)).symm)).congr_deriv ?_
    dsimp only [E']; rw [real_inner_comm]; ring
  have hE'_cont : Continuous E' :=
    continuous_const.mul
      (((fputLinearizedOpLp β γ hpos).continuous.comp hu_cont).inner hu_cont)
  have hftc : ∫ t in (0 : ℝ)..T_len, (-E' t) = ‖g₀‖ ^ 2 - ‖u T_len‖ ^ 2 := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hE_deriv t)
      (hE'_cont.intervalIntegrable 0 T_len)
    rw [intervalIntegral.integral_neg, h1]
    dsimp only [E, u]; rw [fputLinearizedSemigroupLp_zero, one_apply_eq_self]
    ring
  have hpt : ∀ t : ℝ, (2 * δ) * D t ≤ -E' t := fun t ↦ by
    obtain ⟨_, _, _, _, h_orth, h_inner, _⟩ := exists_weighted_kernel_decomp hβ hγ (u t)
    have hco := hprop85 (fputWeightedPerp β γ hβ hγ (u t)) h_orth
    have heq : -⟪fputLinearizedOpLp β γ hpos (u t), u t⟫_ℝ =
        -⟪fputLinearizedOpLp β γ hpos (fputWeightedPerp β γ hβ hγ (u t)),
          fputWeightedPerp β γ hβ hγ (u t)⟫_ℝ := h_inner
    dsimp only [D, E'] at *
    linarith
  have hint_le : (2 * δ) * ∫ t in (0 : ℝ)..T_len, D t ≤ ‖g₀‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    calc ∫ t in (0 : ℝ)..T_len, (2 * δ) * D t
        ≤ ∫ t in (0 : ℝ)..T_len, (-E' t) :=
          intervalIntegral.integral_mono_on hT (hD_int.const_mul _)
            (hE'_cont.neg.intervalIntegrable 0 T_len) fun t _ ↦ hpt t
      _ = ‖g₀‖ ^ 2 - ‖u T_len‖ ^ 2 := hftc
      _ ≤ ‖g₀‖ ^ 2 := by linarith [sq_nonneg ‖u T_len‖]
  calc ∫ t in (0 : ℝ)..T_len, D t = (1 / (2 * δ)) * ((2 * δ) * ∫ t in (0 : ℝ)..T_len, D t) := by
        field_simp [hδ.ne']
    _ ≤ (1 / (2 * δ)) * ‖g₀‖ ^ 2 := mul_le_mul_of_nonneg_left hint_le (by positivity)

/-- **Dissipation Inequality Counterexample** (`arXiv:2606.01358v1`, Section 8.1 Overview Theorem 6
at lines 2498–2506 and Section 8.3 Corollary 8.7 `\label{corodissi}` at lines 2827–2833): for all
$\beta \ge 0$, $\gamma > 0$ (in particular $\beta, \gamma > 0$), there exists $g_0 \in L^2$
with $g_0 \perp_{L^2_a} \mathrm{Ker}\,L$ such that $\int_0^T \int_{\mathbb{T}} a(\xi)
|(e^{tL} g_0)(\xi)|^2\,\mathrm{d}\xi\,\mathrm{d}t \to \infty$ as $T \to \infty$ (since $e^{tL}$
preserves $(\mathrm{Ker}\,L)^\perp$ rather than $(\mathrm{Ker}\,L)^{\perp_a}$). -/
theorem counterexample_corodissi_overview_thm6 {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    ∃ g₀ : Lp ℝ 2 brillouinMeasure, g₀ ≠ 0 ∧
      (∀ φ ∈ rayleighJeansSpanL2 β γ
          (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ),
        ∫ ξ, fputCollisionFreq β γ ξ *
          ((g₀ : AddCircle (2 * Real.pi) → ℝ) ξ *
            (φ : AddCircle (2 * Real.pi) → ℝ) ξ) ∂brillouinMeasure = 0) ∧
      ∀ M : ℝ, ∃ T_len : ℝ, 0 ≤ T_len ∧ M < ∫ t in (0 : ℝ)..T_len, (∫ ξ, fputCollisionFreq β γ ξ *
        ((fputLinearizedSemigroupLp β γ
          (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ)
          t g₀ : AddCircle (2 * Real.pi) → ℝ) ξ) ^ 2 ∂brillouinMeasure) := by
  set hpos := hpos_lsg hβ hγ
  set S := fputSqrtMultOpLp β γ hpos
  set A_op := fputLinearizedMultOpLp β γ hpos
  set φ₁ := rayleighJeansL2 β γ hpos
  set φ₂ := dispMulRayleighJeansL2 β γ hpos
  set U : Submodule ℝ (Lp ℝ 2 μB) := Submodule.map A_op.toLinearMap (rayleighJeansSpanL2 β γ hpos)
  have hU_eq : U = Submodule.span ℝ {A_op φ₁, A_op φ₂} := by
    rw [show U = Submodule.map A_op.toLinearMap (rayleighJeansSpanL2 β γ hpos) from rfl,
      rayleighJeansSpanL2_def, Submodule.map_span, Set.image_insert_eq, Set.image_singleton]
    rfl
  have : FiniteDimensional ℝ U := by
    rw [hU_eq]; exact FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
  have : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
  have : U.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace (K := U)
  have hφ₂_not_mem : φ₂ ∉ U := by
    intro hmem
    obtain ⟨z, hz, hz_eq⟩ := Submodule.mem_map.mp hmem
    obtain ⟨c₀, c₁, rfl⟩ := mem_rayleighJeansSpanL2_iff.mp hz
    obtain ⟨ca, Ca, hca, hle_a, ha_bd⟩ := exists_fputCollisionFreq_asymptotics hpos
    have hCa : 0 < Ca := hca.trans_le hle_a
    have hae_eq : ∀ᵐ ξ ∂μB,
        fputDispersion ξ * rayleighJeans fputDispersion β γ ξ =
          fputCollisionFreq β γ ξ *
            ((c₀ + c₁ * fputDispersion ξ) * rayleighJeans fputDispersion β γ ξ) := by
      filter_upwards [Lp.ext_iff.mp hz_eq,
        fputLinearizedMultOpLp_coeFn β γ hpos (c₀ • φ₁ + c₁ • φ₂),
        Lp.coeFn_add (c₀ • φ₁) (c₁ • φ₂), Lp.coeFn_smul c₀ φ₁, Lp.coeFn_smul c₁ φ₂,
        rayleighJeansL2_coeFn β γ hpos, dispMulRayleighJeansL2_coeFn β γ hpos]
        with ξ hAz hA hadd hs1 hs2 hf1 hf2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hs1 hs2
      change (fputLinearizedMultOpLp β γ hpos (c₀ • φ₁ + c₁ • φ₂) : T → ℝ) ξ =
        (dispMulRayleighJeansL2 β γ hpos : T → ℝ) ξ at hAz
      rw [← hf2, ← hAz, hA, fputLinearizedMultOp_apply, hadd, hs1, hs2]
      dsimp only [φ₁, φ₂] at hf1 hf2 ⊢; rw [hf1, hf2]; ring
    have hae_le : ∀ᵐ ξ ∂μB,
        fputDispersion ξ ≤ Ca * (|c₀| + |c₁|) * fputDispersion ξ ^ (5 / 3 : ℝ) := by
      filter_upwards [hae_eq] with ξ hξ
      have hf_pos := rayleighJeans_fput_pos hpos ξ
      have heq : fputDispersion ξ = fputCollisionFreq β γ ξ * (c₀ + c₁ * fputDispersion ξ) := by
        nlinarith [mul_right_cancel₀ hf_pos.ne' (by linarith : fputDispersion ξ *
          rayleighJeans fputDispersion β γ ξ = fputCollisionFreq β γ ξ *
          (c₀ + c₁ * fputDispersion ξ) * rayleighJeans fputDispersion β γ ξ)]
      have hcc : |c₀ + c₁ * fputDispersion ξ| ≤ |c₀| + |c₁| := by
        calc |c₀ + c₁ * fputDispersion ξ| ≤ |c₀| + |c₁ * fputDispersion ξ| := abs_add_le _ _
          _ = |c₀| + |c₁| * |fputDispersion ξ| := by rw [abs_mul]
          _ ≤ |c₀| + |c₁| * 1 := by
              gcongr; rw [abs_of_nonneg (fputDispersion_nonneg ξ)]; exact fputDispersion_le_one ξ
          _ = |c₀| + |c₁| := by ring
      calc fputDispersion ξ ≤ |fputDispersion ξ| := le_abs_self _
        _ = fputCollisionFreq β γ ξ * |c₀ + c₁ * fputDispersion ξ| := by
            conv_lhs => rw [heq]
            rw [abs_mul, abs_of_nonneg (fputCollisionFreq_nonneg hpos ξ)]
        _ ≤ (Ca * fputDispersion ξ ^ (5 / 3 : ℝ)) * (|c₀| + |c₁|) :=
            mul_le_mul (ha_bd ξ).2 hcc (abs_nonneg _)
              (mul_nonneg hCa.le (Real.rpow_nonneg (fputDispersion_nonneg ξ) _))
        _ = Ca * (|c₀| + |c₁|) * fputDispersion ξ ^ (5 / 3 : ℝ) := by ring
    set K := Ca * (|c₀| + |c₁|) + 1
    have hK_pos : 0 < K := by positivity
    set ε : ℝ := min Real.pi (2 * (2 * K) ^ (-(3 / 2 : ℝ)))
    have hε_pos : 0 < ε := lt_min Real.pi_pos (by positivity)
    have hε_lt : ε < 2 * Real.pi := (min_le_left _ _).trans_lt (by linarith [Real.pi_pos])
    have hae_Ioo : ∀ᵐ x : ℝ ∂(volume.restrict (Ioo 0 ε)),
        fputDispersion (x : T) ≤ Ca * (|c₀| + |c₁|) * fputDispersion (x : T) ^ (5 / 3 : ℝ) :=
      ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hε_lt.le) le_rfl)
        (measurePreserving_coe_Ioo.quasiMeasurePreserving.ae hae_le)
    have hnz : (volume.restrict (Ioo 0 ε)) ≠ 0 := by
      intro h0
      have hv := congrFun (congrArg (fun (m : Measure ℝ) s ↦ m s) h0) (Ioo 0 ε)
      simp only [Measure.restrict_apply measurableSet_Ioo, Set.inter_self, Real.volume_Ioo,
        sub_zero, FunLike.coe_zero, Pi.zero_apply, ENNReal.ofReal_eq_zero] at hv
      linarith
    have : NeZero (volume.restrict (Ioo 0 ε)) := ⟨hnz⟩
    obtain ⟨x, hx_le, hx_mem⟩ := (hae_Ioo.and (ae_restrict_mem measurableSet_Ioo)).exists
    have hx_2pi : x ∈ Ioo 0 (2 * Real.pi) := ⟨hx_mem.1, hx_mem.2.trans hε_lt⟩
    have hω_pos : 0 < fputDispersion (x : T) := by
      rw [fputDispersion_coe_Ioo hx_2pi]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hx_mem.1])
        (by linarith [hx_mem.2, min_le_left Real.pi (2 * (2 * K) ^ (-(3 / 2 : ℝ)))])
    have hω_le : fputDispersion (x : T) < (2 * K) ^ (-(3 / 2 : ℝ)) := by
      rw [fputDispersion_coe_Ioo hx_2pi]
      have h1 : Real.sin (x / 2) ≤ x / 2 := Real.sin_le (by linarith [hx_mem.1])
      have h2 : x < 2 * (2 * K) ^ (-(3 / 2 : ℝ)) := hx_mem.2.trans_le (min_le_right _ _)
      linarith
    have hpow23 : K * fputDispersion (x : T) ^ (2 / 3 : ℝ) < 1 := by
      have hlt := Real.rpow_lt_rpow hω_pos.le hω_le (by norm_num : (0 : ℝ) < 2 / 3)
      rw [← Real.rpow_mul (by positivity), show -(3 / 2 : ℝ) * (2 / 3 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one] at hlt
      have h1 := mul_lt_mul_of_pos_left hlt hK_pos
      have hmul_lt : K * (2 * K)⁻¹ < 1 := by
        rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul]; norm_num
      exact h1.trans hmul_lt
    have h53 : fputDispersion (x : T) ^ (5 / 3 : ℝ) =
        fputDispersion (x : T) * fputDispersion (x : T) ^ (2 / 3 : ℝ) := by
      nth_rw 2 [← Real.rpow_one (fputDispersion (x : T))]
      rw [← Real.rpow_add hω_pos]; norm_num
    rw [h53] at hx_le
    nlinarith [mul_nonneg hω_pos.le (Real.rpow_nonneg hω_pos.le (2 / 3 : ℝ)),
      show Ca * (|c₀| + |c₁|) < K by dsimp [K]; linarith]
  set g₀ := φ₂ - U.starProjection φ₂
  have hg₀_ne : g₀ ≠ 0 := fun h0 ↦ hφ₂_not_mem (by
    rw [← Submodule.starProjection_eq_self_iff]; exact (sub_eq_zero.mp h0).symm)
  have hg₀_orth : ∀ φ ∈ rayleighJeansSpanL2 β γ hpos,
      ∫ ξ, fputCollisionFreq β γ ξ * ((g₀ : T → ℝ) ξ * (φ : T → ℝ) ξ) ∂μB = 0 := fun φ hφ ↦ by
    have hmemU : g₀ ∈ Uᗮ := by
      change φ₂ - U.starProjection φ₂ ∈ Uᗮ
      rw [← Submodule.starProjection_orthogonal_val]; exact Submodule.starProjection_apply_mem Uᗮ φ₂
    have hip : ⟪A_op φ, g₀⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal U g₀).mp hmemU (A_op φ) (Submodule.mem_map.mpr ⟨φ, hφ, rfl⟩)
    rw [← hip, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [fputLinearizedMultOpLp_coeFn β γ hpos φ] with ξ hA
    rw [RCLike.inner_apply, conj_trivial, hA, fputLinearizedMultOp_apply]; ring
  have hinner_g₀ : ⟪φ₂, g₀⟫_ℝ = ‖g₀‖ ^ 2 := by
    have hmem : U.starProjection φ₂ ∈ U := Submodule.starProjection_apply_mem U φ₂
    have horth : g₀ ∈ Uᗮ := by
      change φ₂ - U.starProjection φ₂ ∈ Uᗮ
      rw [← Submodule.starProjection_orthogonal_val]; exact Submodule.starProjection_apply_mem Uᗮ φ₂
    have hip0 : ⟪U.starProjection φ₂, g₀⟫_ℝ = 0 := (Submodule.mem_orthogonal U g₀).mp horth _ hmem
    calc ⟪φ₂, g₀⟫_ℝ = ⟪U.starProjection φ₂ + g₀, g₀⟫_ℝ := by simp [g₀]
      _ = ⟪U.starProjection φ₂, g₀⟫_ℝ + ⟪g₀, g₀⟫_ℝ := inner_add_left _ _ _
      _ = ‖g₀‖ ^ 2 := by rw [hip0, zero_add, real_inner_self_eq_norm_sq]
  obtain ⟨Ci, hCi, hCi_bd⟩ := exists_fputInvSqrtFreq_bound hpos
  obtain ⟨cf, Cf, hcf, hle_f, hfb⟩ := exists_bounds_rayleighJeans_fput hpos
  have hCf0 : 0 < Cf := hcf.trans_le hle_f
  let v₂Fun : T → ℝ := fun ξ ↦
    fputInvSqrtFreq β γ ξ * (fputDispersion ξ * rayleighJeans fputDispersion β γ ξ)
  have hv₂_mem : MemLp v₂Fun 2 μB := by
    have hm : Measurable v₂Fun := (measurable_fputInvSqrtFreq hpos).mul
      (measurable_fputDispersion.mul (rayleighJeans_fput_continuous hpos).measurable)
    refine MemLp.of_bound hm.aestronglyMeasurable (Ci * Cf) (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [v₂Fun]; rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (fputInvSqrtFreq_nonneg β γ ξ), abs_of_nonneg (fputDispersion_nonneg ξ),
      abs_of_pos (rayleighJeans_fput_pos hpos ξ)]
    by_cases hξ : ξ = 0
    · subst hξ
      simp only [fputInvSqrtFreq_zero, fputDispersion_zero, zero_mul, mul_zero]
      positivity
    · have hω := (fputDispersion_pos_iff ξ).2 hξ
      have hp16 : fputDispersion ξ ^ (1 / 6 : ℝ) ≤ 1 :=
        Real.rpow_le_one hω.le (fputDispersion_le_one ξ) (by norm_num)
      have hpow : fputDispersion ξ ^ (-(5 / 6 : ℝ)) * fputDispersion ξ =
          fputDispersion ξ ^ (1 / 6 : ℝ) := by
        nth_rw 2 [← Real.rpow_one (fputDispersion ξ)]; rw [← Real.rpow_add hω]; norm_num
      calc fputInvSqrtFreq β γ ξ * (fputDispersion ξ * rayleighJeans fputDispersion β γ ξ)
          ≤ (Ci * fputDispersion ξ ^ (-(5 / 6 : ℝ))) * (fputDispersion ξ * Cf) :=
            mul_le_mul (hCi_bd ξ) (mul_le_mul_of_nonneg_left (hfb ξ).2 hω.le)
              (mul_nonneg hω.le (rayleighJeans_fput_pos hpos ξ).le)
              (mul_nonneg hCi.le (Real.rpow_nonneg hω.le _))
        _ = Ci * Cf * fputDispersion ξ ^ (1 / 6 : ℝ) := by rw [← hpow]; ring
        _ ≤ Ci * Cf * 1 := mul_le_mul_of_nonneg_left hp16 (by positivity)
        _ = Ci * Cf := mul_one _
  let v₂ : Lp ℝ 2 μB := hv₂_mem.toLp v₂Fun
  have hSv₂ : S v₂ = φ₂ := by
    rw [Lp.ext_iff]
    filter_upwards [fputSqrtMultOpLp_coeFn β γ hpos v₂, hv₂_mem.coeFn_toLp,
      dispMulRayleighJeansL2_coeFn β γ hpos, ae_ne_zero_brillouinMeasure] with ξ hS hv h2 hξ₀
    change (S v₂ : T → ℝ) ξ = fputSqrtFreq β γ ξ * (v₂ : T → ℝ) ξ at hS
    change (φ₂ : T → ℝ) ξ = fputDispersion ξ * rayleighJeans fputDispersion β γ ξ at h2
    rw [hS, hv, h2]; dsimp only [v₂Fun]
    rw [← mul_assoc, fputInvSqrtFreq_def,
      mul_inv_cancel₀ ((fputSqrtFreq_pos_iff hpos ξ).2 hξ₀).ne', one_mul]
  have hv₂_ne : v₂ ≠ 0 := fun h0 ↦ by
    have hφ₂0 : φ₂ = 0 := by rw [← hSv₂, h0, map_zero]
    have hli := (Fintype.linearIndependent_iff.mp (rayleighJeansL2_linearIndependent hpos))
      ![0, 1]
    rw [Fin.sum_univ_two] at hli
    have h1 : (![0, 1] : Fin 2 → ℝ) 1 = 0 := hli (by simpa [φ₂] using hφ₂0) 1
    simp at h1
  have hv₂_pos : 0 < ‖v₂‖ := norm_pos_iff.mpr hv₂_ne
  have hfix_φ₂ : ∀ t : ℝ, fputLinearizedSemigroupLp β γ hpos t φ₂ = φ₂ := fun t ↦ by
    have hLφ₂ : fputLinearizedOpLp β γ hpos φ₂ = 0 :=
      mem_ker_fputLinearizedOpLp_iff.mpr (mem_rayleighJeansSpanL2_iff.mpr ⟨0, 1, by simp [φ₂]⟩)
    let _ : NormedAlgebra ℚ (Lp ℝ 2 μB →L[ℝ] Lp ℝ 2 μB) := .restrictScalars ℚ ℝ _
    have hzero : ∀ r : ℝ, HasDerivAt (fun r ↦ fputLinearizedSemigroupLp β γ hpos r φ₂) 0 r :=
      fun r ↦ by
        have hd := hasDerivAt_fputLinearizedSemigroupLp_apply β γ hpos φ₂ r
        have hc := ((Commute.refl (fputLinearizedOpLp β γ hpos)).smul_right r).exp_right
        have hcomm : fputLinearizedOpLp β γ hpos (fputLinearizedSemigroupLp β γ hpos r φ₂) = 0 := by
          change (fputLinearizedOpLp β γ hpos * fputLinearizedSemigroupLp β γ hpos r) φ₂ = 0
          rw [fputLinearizedSemigroupLp_def, hc.eq]; simp [hLφ₂]
        exact hcomm ▸ hd
    simpa using is_const_of_deriv_eq_zero (fun r ↦ (hzero r).differentiableAt)
      (fun r ↦ (hzero r).deriv) t 0
  set c_low : ℝ := ‖g₀‖ ^ 4 / ‖v₂‖ ^ 2
  have hc_low : 0 < c_low := div_pos (pow_pos (norm_pos_iff.mpr hg₀_ne) 4) (sq_pos_of_pos hv₂_pos)
  have hD_ge : ∀ t : ℝ, c_low ≤ ∫ ξ, fputCollisionFreq β γ ξ *
      ((fputLinearizedSemigroupLp β γ hpos t g₀ : T → ℝ) ξ) ^ 2 ∂μB := fun t ↦ by
    have hip : ⟪v₂, S (fputLinearizedSemigroupLp β γ hpos t g₀)⟫_ℝ = ‖g₀‖ ^ 2 := by
      have hadj1 := ContinuousLinearMap.adjoint_inner_right S v₂
        (fputLinearizedSemigroupLp β γ hpos t g₀)
      rw [← ContinuousLinearMap.star_eq_adjoint, isSelfAdjoint_fputSqrtMultOpLp β γ hpos,
        hSv₂] at hadj1
      rw [hadj1]
      have hadj2 := ContinuousLinearMap.adjoint_inner_right
        (fputLinearizedSemigroupLp β γ hpos t) φ₂ g₀
      rw [← ContinuousLinearMap.star_eq_adjoint,
        isSelfAdjoint_fputLinearizedSemigroupLp β γ hpos t, hfix_φ₂ t] at hadj2
      rw [hadj2, hinner_g₀]
    have hcs : ‖g₀‖ ^ 2 ≤ ‖v₂‖ * ‖S (fputLinearizedSemigroupLp β γ hpos t g₀)‖ := by
      rw [← hip]; exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have hsq := pow_le_pow_left₀ (sq_nonneg ‖g₀‖) hcs 2
    dsimp only [S] at hsq
    rw [mul_pow, ← real_inner_self_eq_norm_sq
        (fputSqrtMultOpLp β γ hpos (fputLinearizedSemigroupLp β γ hpos t g₀)),
      inner_fputSqrtMultOpLp_self β γ hpos (fputLinearizedSemigroupLp β γ hpos t g₀)] at hsq
    calc c_low = (‖g₀‖ ^ 2) ^ 2 / ‖v₂‖ ^ 2 := by dsimp [c_low]; ring
      _ ≤ _ := (div_le_iff₀' (sq_pos_of_pos hv₂_pos)).mpr hsq
  refine ⟨g₀, hg₀_ne, hg₀_orth, fun M ↦ ?_⟩
  set T₀ : ℝ := max 0 ((M + 1) / c_low)
  have hT₀ : 0 ≤ T₀ := le_max_left _ _
  refine ⟨T₀, hT₀, ?_⟩
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ c_low) volume 0 T₀ :=
    intervalIntegrable_const
  have hu_cont : Continuous (fun t ↦ fputLinearizedSemigroupLp β γ hpos t g₀) :=
    Continuous.clm_apply (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_fputLinearizedSemigroupLp β γ hpos t).continuousAt) continuous_const
  have hD_cont : Continuous (fun t ↦ ∫ ξ, fputCollisionFreq β γ ξ *
      ((fputLinearizedSemigroupLp β γ hpos t g₀ : T → ℝ) ξ) ^ 2 ∂μB) := by
    have heq : (fun t ↦ ∫ ξ, fputCollisionFreq β γ ξ *
        ((fputLinearizedSemigroupLp β γ hpos t g₀ : T → ℝ) ξ) ^ 2 ∂μB) =
        fun t ↦ ‖S (fputLinearizedSemigroupLp β γ hpos t g₀)‖ ^ 2 := funext fun t ↦ by
      dsimp only [S]; rw [← inner_fputSqrtMultOpLp_self, real_inner_self_eq_norm_sq]
    rw [heq]; exact ((S.continuous.comp hu_cont).norm).pow 2
  have hmono : T₀ * c_low ≤ ∫ t in (0 : ℝ)..T₀, (∫ ξ, fputCollisionFreq β γ ξ *
      ((fputLinearizedSemigroupLp β γ hpos t g₀ : T → ℝ) ξ) ^ 2 ∂μB) := by
    calc T₀ * c_low = ∫ _ in (0 : ℝ)..T₀, c_low := by simp
      _ ≤ _ := intervalIntegral.integral_mono_on hT₀ hint_const (hD_cont.intervalIntegrable 0 T₀)
          fun t _ ↦ hD_ge t
  have hM_lt : M < T₀ * c_low := by
    calc M < M + 1 := by linarith
      _ = ((M + 1) / c_low) * c_low := (div_mul_cancel₀ _ hc_low.ne').symm
      _ ≤ T₀ * c_low := mul_le_mul_of_nonneg_right (le_max_right _ _) hc_low.le
  exact hM_lt.trans_le hmono

end WeightedDecompAndDissipationDiscrepancy

end Papers.arxiv_2606_01358

end
end
