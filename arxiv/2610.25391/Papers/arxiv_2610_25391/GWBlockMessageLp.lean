module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2610_25391.GWTreeMessageDefs
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Independence.InfinitePi

/-!
# Block-Tree Matrix Spectral Radius and Uniform $L^P$ Message Bounds

Formalizes the $2 \times 2$ transition matrix $B_P$ (`blockBoundMatrix`), its spectral-radius
bound `< 1` (`blockBoundMatrix_spectralRadius_lt_one`, `prop:block-message-bound` part 2),
depth-splitting conditioning helpers (`splitAtDepth_pref_sub`, `lintegral_pref_sum_sub`),
and the uniform $L^P$ moment bounds on finite-horizon block-tree messages `X_h` and `Y_h`
(`blockTreeMsgCut_lp_le`) for `arXiv:2610.25391v2` (`appendix/Poisson-estimation.tex`).

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

- `Papers.arxiv_2610_25391.blockBoundMatrix`,
  `Papers.arxiv_2610_25391.blockBoundMatrix_spectralRadius_lt_one`
  (`prop:block-message-bound`, part 2).
- `Papers.arxiv_2610_25391.splitAtDepth_pref_sub`,
  `Papers.arxiv_2610_25391.lintegral_pref_sum_sub`,
  `Papers.arxiv_2610_25391.integrable_exp_toReal_of_lintegral_iSup_lt_top`,
  `Papers.arxiv_2610_25391.blockTreeMsgCut_lp_le`.

## Source correspondence

`appendix/Poisson-estimation.tex` (`arXiv:2610.25391v2`, lines
278–425 and 554–573).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25391

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Nat Topology Matrix

/-! ### 1. Block-Tree Transition Matrix $B_P$, Moment Helpers, and Uniform $L^P$ Bounds -/

section BlockMessageBound

/-- Discrete measurable space on `List ℕ`. -/
local instance instMeasurableSpaceListNatLp : MeasurableSpace (List ℕ) := ⊤
local instance instDiscreteMeasurableSpaceListNatLp : DiscreteMeasurableSpace (List ℕ) :=
  ⟨fun _ ↦ trivial⟩

/-- The $2 \times 2$ transition matrix $B_P$ governing high-degree moments in
`prop:block-message-bound`:
$B_P = \begin{pmatrix} \beta^{P+1} m & b_3 \\ m^2 & b_3 \end{pmatrix}$. -/
noncomputable def blockBoundMatrix (μ_Z : Measure ℕ) (δ : unitInterval) (α : ℝ)
    (L_b P : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => blockDecay α L_b ^ (P + 1) * offspringMean μ_Z
    | 0, 1 => ∫ p, blockNearMarkEvent.indicator (fun q ↦ (ulamHarrisGenSize q.1 3 : ℝ)) p
        ∂markedBlockTreeMeasure μ_Z δ
    | 1, 0 => (offspringMean μ_Z) ^ 2
    | 1, 1 => ∫ p, blockNearMarkEvent.indicator (fun q ↦ (ulamHarrisGenSize q.1 3 : ℝ)) p
        ∂markedBlockTreeMeasure μ_Z δ

/-- Definitional equation for `blockBoundMatrix`. -/
lemma blockBoundMatrix_def (μ_Z : Measure ℕ) (δ : unitInterval) (α : ℝ) (L_b P : ℕ) :
    blockBoundMatrix μ_Z δ α L_b P =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => blockDecay α L_b ^ (P + 1) * offspringMean μ_Z
        | 0, 1 => ∫ p, blockNearMarkEvent.indicator (fun q ↦ (ulamHarrisGenSize q.1 3 : ℝ)) p
            ∂markedBlockTreeMeasure μ_Z δ
        | 1, 0 => (offspringMean μ_Z) ^ 2
        | 1, 1 => ∫ p, blockNearMarkEvent.indicator (fun q ↦ (ulamHarrisGenSize q.1 3 : ℝ)) p
            ∂markedBlockTreeMeasure μ_Z δ := by
  rfl

/-- Polynomial moments `z^p` are integrable under `μ` whenever an exponential moment `exp(t z)`
exists for some `t > 0`. -/
theorem integrable_pow_of_integrable_exp {μ : Measure ℕ} {t : ℝ} (ht : 0 < t)
    (hint : Integrable (fun z : ℕ ↦ Real.exp (t * (z : ℝ))) μ) (p : ℕ) :
    Integrable (fun z : ℕ ↦ (z : ℝ) ^ p) μ := by
  refine (hint.const_mul ((p ! : ℝ) / t ^ p)).mono' (by fun_prop) (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, le_div_iff₀ (pow_pos ht p)]
  have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos p))).mp
    (mul_pow t (z : ℝ) p ▸ Real.pow_div_factorial_le_exp (t * (z : ℝ)) (by positivity) p)
  linarith [show (t ^ p * (z : ℝ) ^ p) * (p ! : ℝ) = (z : ℝ) ^ p * (p ! : ℝ) * t ^ p by ring]

/-- An exponential moment `exp(t z)` (`t > 0`) implies `HasFiniteOffspringMean μ`. -/
theorem hasFiniteOffspringMean_of_integrable_exp (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) (hint : Integrable (fun z : ℕ ↦ Real.exp (t * (z : ℝ))) μ) :
    HasFiniteOffspringMean μ where
  toIsProbabilityMeasure := inferInstance
  integrable_natCast := by simpa using integrable_pow_of_integrable_exp ht hint 1

/-- Integrability of `(ulamHarrisGenSize ω k : ℝ) ^ p` under `gwTreeMeasure μ` from an exponential
moment of `μ`. -/
theorem integrable_genSize_pow (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) (hint : Integrable (fun z : ℕ ↦ Real.exp (t * (z : ℝ))) μ) (k p : ℕ) :
    Integrable (fun ω : List ℕ → ℕ ↦ (ulamHarrisGenSize ω k : ℝ) ^ p) (gwTreeMeasure μ) := by
  rcases eq_or_ne p 0 with rfl | hp0; · simp
  have hball :
      Integrable (fun ω : List ℕ → ℕ ↦ (ulamHarrisBallSize ω k : ℝ) ^ p) (gwTreeMeasure μ) := by
    simpa only [Real.rpow_natCast] using integrable_ulamHarrisBallSize_pow_gwTreeMeasure μ
      (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hp0))
      (by simpa only [Real.rpow_natCast] using integrable_pow_of_integrable_exp ht hint p) k
  refine hball.mono' (by fun_prop) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), ulamHarrisBallSize_eq_sum]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Finset.single_le_sum
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self k)))) p

private lemma lintegral_rpow_inv_mono {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {f : α → ℝ≥0∞} (hf : Measurable f) {q p : ℕ}
    (hq : 1 ≤ q) (hqp : q ≤ p) :
    (∫⁻ a, f a ^ (q : ℝ) ∂ν) ^ (1 / (q : ℝ)) ≤ (∫⁻ a, f a ^ (p : ℝ) ∂ν) ^ (1 / (p : ℝ)) := by
  rcases eq_or_lt_of_le hqp with rfl | hlt; · exact le_rfl
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hr : (1 : ℝ) < (p : ℝ) / (q : ℝ) := (one_lt_div hq_pos).mpr (Nat.cast_lt.mpr hlt)
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq ν (Real.HolderConjugate.conjExponent hr).symm
    (f := fun _ ↦ (1 : ℝ≥0∞)) (g := fun a ↦ f a ^ (q : ℝ))
    measurable_const.aemeasurable (hf.pow_const _).aemeasurable
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, measure_univ, mul_one,
    ← ENNReal.rpow_mul, mul_div_cancel₀ _ hq_pos.ne'] at hholder
  exact (ENNReal.rpow_le_rpow hholder (by positivity)).trans_eq
    (by rw [← ENNReal.rpow_mul]; congr 1; field_simp)

private lemma integral_rpow_inv_mono {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {f : α → ℝ} (hf0 : ∀ a, 0 ≤ f a) (hfm : Measurable f)
    {p : ℕ} (hp : 1 ≤ p) (hint1 : Integrable f ν) (hintP : Integrable (fun a ↦ f a ^ p) ν) :
    ∫ a, f a ∂ν ≤ (∫ a, f a ^ p ∂ν) ^ (1 / (p : ℝ)) := by
  have hfp0 (a : α) : 0 ≤ f a ^ p := pow_nonneg (hf0 a) p
  have h1 : (fun a ↦ (ENNReal.ofReal (f a)) ^ (1 : ℝ)) = fun a ↦ ENNReal.ofReal (f a) :=
    funext fun a ↦ ENNReal.rpow_one _
  have hP : (fun a ↦ (ENNReal.ofReal (f a)) ^ (p : ℝ)) = fun a ↦ ENNReal.ofReal (f a ^ p) :=
    funext fun a ↦ by
      rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (hf0 a)]
  rw [← ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (integral_nonneg hfp0) _),
    ofReal_integral_eq_lintegral_ofReal hint1 (.of_forall hf0),
    ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hfp0) (by positivity),
    ofReal_integral_eq_lintegral_ofReal hintP (.of_forall hfp0)]
  have hm := lintegral_rpow_inv_mono ν (ENNReal.measurable_ofReal.comp hfm) le_rfl hp
  dsimp only [Function.comp_def] at hm
  simpa only [Nat.cast_one, div_one, ENNReal.rpow_one, h1, hP] using hm

private lemma lintegral_holder_nearMark (μ_Z : Measure ℕ) (δ : unitInterval) (k p : ℕ) :
    (∫⁻ q, blockNearMarkEvent.indicator
      (fun r ↦ (ulamHarrisGenSize r.1 k : ℝ≥0∞) ^ (p : ℝ)) q
      ∂markedBlockTreeMeasure μ_Z δ) ^ (1 / (p : ℝ)) ≤
    (markedBlockTreeMeasure μ_Z δ blockNearMarkEvent) ^ (1 / (2 * (p : ℝ))) *
      (∫⁻ ω, (ulamHarrisGenSize ω k : ℝ≥0∞) ^ (2 * p : ℝ)
        ∂gwTreeMeasure μ_Z) ^ (1 / (2 * (p : ℝ))) := by
  let P_blk := markedBlockTreeMeasure μ_Z δ
  have hmN : Measurable (fun q : MarkedBlockTree ↦ (ulamHarrisGenSize q.1 k : ℝ≥0∞)) :=
    (measurable_of_countable _).comp ((measurable_ulamHarrisGenSize k).comp measurable_fst)
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq P_blk Real.HolderConjugate.two_two
    (f := blockNearMarkEvent.indicator (fun _ ↦ (1 : ℝ≥0∞)))
    (g := fun q : MarkedBlockTree ↦ (ulamHarrisGenSize q.1 k : ℝ≥0∞) ^ (p : ℝ))
    (measurable_const.indicator measurableSet_blockNearMarkEvent).aemeasurable
    (hmN.pow_const _).aemeasurable
  rw [show (blockNearMarkEvent.indicator (fun _ ↦ (1 : ℝ≥0∞)) *
        fun q : MarkedBlockTree ↦ (ulamHarrisGenSize q.1 k : ℝ≥0∞) ^ (p : ℝ)) =
      fun q ↦ blockNearMarkEvent.indicator
        (fun r ↦ (ulamHarrisGenSize r.1 k : ℝ≥0∞) ^ (p : ℝ)) q by
        ext q; by_cases hq : q ∈ blockNearMarkEvent <;> simp [hq],
    show (∫⁻ q, (blockNearMarkEvent.indicator (fun _ ↦ (1 : ℝ≥0∞)) q) ^ (2 : ℝ) ∂P_blk) =
      P_blk blockNearMarkEvent by
      rw [show (fun q : MarkedBlockTree ↦
          (blockNearMarkEvent.indicator (fun _ ↦ (1 : ℝ≥0∞)) q) ^ (2 : ℝ)) =
          blockNearMarkEvent.indicator (fun _ ↦ (1 : ℝ≥0∞)) from
          funext fun q ↦ by by_cases hq : q ∈ blockNearMarkEvent <;> simp [hq],
        lintegral_indicator_const measurableSet_blockNearMarkEvent 1, one_mul],
    show (∫⁻ q, ((ulamHarrisGenSize q.1 k : ℝ≥0∞) ^ (p : ℝ)) ^ (2 : ℝ) ∂P_blk) =
      ∫⁻ ω, (ulamHarrisGenSize ω k : ℝ≥0∞) ^ (2 * p : ℝ) ∂gwTreeMeasure μ_Z by
      rw [show (fun q : MarkedBlockTree ↦ ((ulamHarrisGenSize q.1 k : ℝ≥0∞) ^ (p : ℝ)) ^ (2 : ℝ)) =
          fun q ↦ (ulamHarrisGenSize q.1 k : ℝ≥0∞) ^ (2 * p : ℝ) from
          funext fun q ↦ by rw [← ENNReal.rpow_mul]; congr 1; ring,
        show P_blk = (gwTreeMeasure μ_Z).prod
          (Measure.infinitePi fun _ : List ℕ ↦ bernoulliMeasure true false δ) from
          markedBlockTreeMeasure_def μ_Z δ,
        lintegral_prod _ (hmN.pow_const _).aemeasurable]
      simp] at hholder
  refine (ENNReal.rpow_le_rpow hholder (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  congr 2 <;> ring

private lemma nearMark_enn_lp_le (μ_Z : Measure ℕ) [IsProbabilityMeasure μ_Z] (δ : unitInterval)
    {t_Z : ℝ} (ht_Z : 0 < t_Z) (hint_Z : Integrable (fun z : ℕ ↦ Real.exp (t_Z * (z : ℝ))) μ_Z)
    (P : ℕ) :
    (markedBlockTreeMeasure μ_Z δ blockNearMarkEvent) ^ (1 / (2 * (P : ℝ))) *
      (∫⁻ ω, (ulamHarrisGenSize ω 3 : ℝ≥0∞) ^ (2 * P : ℝ)
        ∂gwTreeMeasure μ_Z) ^ (1 / (2 * (P : ℝ))) =
    ENNReal.ofReal (((markedBlockTreeMeasure μ_Z δ).real blockNearMarkEvent) ^ (1 / (2 * (P : ℝ))) *
      (∫ ω, (ulamHarrisGenSize ω 3 : ℝ) ^ (2 * P) ∂gwTreeMeasure μ_Z) ^ (1 / (2 * (P : ℝ)))) := by
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg measureReal_nonneg _),
    ← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity),
    Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ofReal_integral_eq_lintegral_ofReal (integrable_genSize_pow μ_Z ht_Z hint_Z 3 (2 * P))
      (.of_forall fun _ ↦ by positivity)]
  congr 3; ext ω; simp [ENNReal.ofReal_natCast]; norm_cast

/-- Spectral radius of $B_P$ is strictly less than $1$ (`prop:block-message-bound`, part 2). -/
theorem blockBoundMatrix_spectralRadius_lt_one (μ_Z : Measure ℕ) [IsProbabilityMeasure μ_Z]
    (δ : unitInterval) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (L_b : ℕ) {P : ℕ} (hP : 2 ≤ P)
    (hexpZ : ∃ t_Z > 0, Integrable (fun z : ℕ ↦ Real.exp (t_Z * (z : ℝ))) μ_Z)
    (hmom1 : blockDecay α L_b * (offspringMean μ_Z) ^ (1 / (P : ℝ)) ≤ 1 / 4)
    (hmom2 : ((markedBlockTreeMeasure μ_Z δ).real blockNearMarkEvent) ^ (1 / (2 * (P : ℝ))) *
      (∫ ω, (ulamHarrisGenSize ω 3 : ℝ) ^ (2 * P) ∂gwTreeMeasure μ_Z) ^ (1 / (2 * (P : ℝ))) ≤
        1 / 4)
    (hmom3 : ((markedBlockTreeMeasure μ_Z δ).real blockNearMarkEvent) ^ (1 / (2 * (P : ℝ))) *
      (∫ ω, (ulamHarrisGenSize ω 2 : ℝ) ^ P ∂gwTreeMeasure μ_Z) ^ (1 / (P : ℝ)) *
      (∫ ω, (ulamHarrisGenSize ω 3 : ℝ) ^ (2 * P) ∂gwTreeMeasure μ_Z) ^ (1 / (2 * (P : ℝ))) ≤
        1 / 16) :
    spectralRadius ℂ ((blockBoundMatrix μ_Z δ α L_b P).map Complex.ofReal) < 1 := by
  obtain ⟨t_Z, ht_Z, hint_Z⟩ := hexpZ
  have := hasFiniteOffspringMean_of_integrable_exp μ_Z ht_Z hint_Z
  set m : ℝ := offspringMean μ_Z; have hm0 : 0 ≤ m := offspringMean_nonneg μ_Z
  set β : ℝ := blockDecay α L_b; have hβ0 : 0 ≤ β := pow_nonneg hα0.le L_b
  set B := blockBoundMatrix μ_Z δ α L_b P; set b₃ : ℝ := B 0 1
  have hb₃0 : 0 ≤ b₃ := integral_nonneg fun q ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) q
  have hP_pos : (0 : ℝ) < P := Nat.cast_pos.mpr (by omega)
  have hβm : β ^ (P + 1) * m ≤ 1 / 16 := by
    have hpow := Real.rpow_le_rpow (by positivity) hmom1 (Nat.cast_nonneg P)
    rw [Real.mul_rpow hβ0 (Real.rpow_nonneg hm0 _), ← Real.rpow_mul hm0,
      one_div_mul_cancel hP_pos.ne', Real.rpow_one, Real.rpow_natCast] at hpow
    have h14 : ((1 / 4 : ℝ) ^ (P : ℝ)) ≤ 1 / 16 := Real.rpow_natCast (1 / 4 : ℝ) P ▸
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hP).trans_eq (by norm_num)
    exact (by rw [pow_succ']; ring : β ^ (P + 1) * m = β * (β ^ P * m)).trans_le
      ((mul_le_mul (pow_le_one₀ hα0.le hα1.le) (hpow.trans h14) (by positivity)
        zero_le_one).trans_eq (one_mul _))
  have hb₃_lp : b₃ ≤
      ((markedBlockTreeMeasure μ_Z δ).real blockNearMarkEvent) ^ (1 / (2 * (P : ℝ))) *
      (∫ ω, (ulamHarrisGenSize ω 3 : ℝ) ^ (2 * P) ∂gwTreeMeasure μ_Z) ^ (1 / (2 * (P : ℝ))) := by
    let P_blk := markedBlockTreeMeasure μ_Z δ
    have hint3 : Integrable (fun q : MarkedBlockTree ↦
        blockNearMarkEvent.indicator (fun r ↦ (ulamHarrisGenSize r.1 3 : ℝ)) q) P_blk :=
      (((by simpa using integrable_genSize_pow μ_Z ht_Z hint_Z 3 1 :
        Integrable (fun ω : List ℕ → ℕ ↦ (ulamHarrisGenSize ω 3 : ℝ)) _).comp_fst
        (ν := Measure.infinitePi fun _ : List ℕ ↦ bernoulliMeasure true false δ)).indicator
        measurableSet_blockNearMarkEvent)
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg measureReal_nonneg _)
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)),
      ← nearMark_enn_lp_le μ_Z δ ht_Z hint_Z P]
    have hm_ind : Measurable (fun q : MarkedBlockTree ↦
        blockNearMarkEvent.indicator (fun r ↦ (ulamHarrisGenSize r.1 3 : ℝ≥0∞)) q) :=
      ((measurable_of_countable _).comp
        ((measurable_ulamHarrisGenSize 3).comp measurable_fst)).indicator
        measurableSet_blockNearMarkEvent
    have hb3_eq : b₃ = ∫ q, blockNearMarkEvent.indicator
        (fun r ↦ (ulamHarrisGenSize r.1 3 : ℝ)) q ∂P_blk := by simp [b₃, B, blockBoundMatrix, P_blk]
    calc ENNReal.ofReal b₃
        = ∫⁻ q, blockNearMarkEvent.indicator (fun r ↦ (ulamHarrisGenSize r.1 3 : ℝ≥0∞)) q
            ∂P_blk := by
          rw [hb3_eq, ofReal_integral_eq_lintegral_ofReal hint3 (.of_forall fun q ↦
            Set.indicator_nonneg (fun _ _ ↦ by positivity) q)]
          refine lintegral_congr fun q ↦ ?_
          by_cases hq : q ∈ blockNearMarkEvent <;> simp [hq, ENNReal.ofReal_natCast]
      _ ≤ (∫⁻ q, (blockNearMarkEvent.indicator
            (fun r ↦ (ulamHarrisGenSize r.1 3 : ℝ≥0∞)) q) ^ (P : ℝ) ∂P_blk) ^ (1 / (P : ℝ)) := by
          simpa using lintegral_rpow_inv_mono P_blk hm_ind le_rfl (by omega : 1 ≤ P)
      _ ≤ (markedBlockTreeMeasure μ_Z δ blockNearMarkEvent) ^ (1 / (2 * (P : ℝ))) *
            (∫⁻ ω, (ulamHarrisGenSize ω 3 : ℝ≥0∞) ^ (2 * P : ℝ)
              ∂gwTreeMeasure μ_Z) ^ (1 / (2 * (P : ℝ))) := by
          rw [show (fun q : MarkedBlockTree ↦ (blockNearMarkEvent.indicator
                (fun r ↦ (ulamHarrisGenSize r.1 3 : ℝ≥0∞)) q) ^ (P : ℝ)) =
              fun q ↦ blockNearMarkEvent.indicator
                (fun r ↦ (ulamHarrisGenSize r.1 3 : ℝ≥0∞) ^ (P : ℝ)) q from funext fun q ↦ by
                by_cases hq : q ∈ blockNearMarkEvent <;> simp [hq, show P ≠ 0 by omega]]
          exact lintegral_holder_nearMark μ_Z δ 3 P
  have hm2_le : m ^ 2 ≤
      (∫ ω, (ulamHarrisGenSize ω 2 : ℝ) ^ P ∂gwTreeMeasure μ_Z) ^ (1 / (P : ℝ)) := by
    rw [show m ^ 2 = ∫ ω, (ulamHarrisGenSize ω 2 : ℝ) ∂gwTreeMeasure μ_Z by
      rw [← integral_map (measurable_ulamHarrisGenSize 2).aemeasurable (by fun_prop),
        gwTreeMeasure_map_ulamHarrisGenSize μ_Z 2, ← offspringMean_def,
        offspringMean_gwDescendantMeasure μ_Z 2]]
    exact integral_rpow_inv_mono (gwTreeMeasure μ_Z) (f := fun ω ↦ (ulamHarrisGenSize ω 2 : ℝ))
      (fun _ ↦ by positivity) ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      (measurable_ulamHarrisGenSize 2)) (by omega : 1 ≤ P)
      (by simpa using integrable_genSize_pow μ_Z ht_Z hint_Z 2 1)
      (integrable_genSize_pow μ_Z ht_Z hint_Z 2 P)
  have hb₃m2_le : b₃ * m ^ 2 ≤ 1 / 16 :=
    (mul_le_mul hb₃_lp hm2_le (sq_nonneg m) (by positivity)).trans <|
      (le_of_eq (by ring)).trans hmom3
  set w₂ : ℝ := 1 + 4 * m ^ 2; have hw₂_pos : 0 < w₂ := by dsimp [w₂]; positivity
  have hrow0 : B 0 0 * 1 + B 0 1 * w₂ ≤ 9 / 16 := by
    change β ^ (P + 1) * m * 1 + b₃ * w₂ ≤ 9 / 16; dsimp [w₂]; linarith
  have hrow1 : B 1 0 * 1 + B 1 1 * w₂ ≤ (9 / 16) * w₂ := by
    change m ^ 2 * 1 + b₃ * w₂ ≤ (9 / 16) * w₂
    have hb₃w : b₃ * w₂ ≤ (1 / 4) * w₂ := mul_le_mul_of_nonneg_right (hb₃_lp.trans hmom2) hw₂_pos.le
    dsimp [w₂] at hb₃w ⊢; nlinarith [sq_nonneg m]
  set B_C := B.map Complex.ofReal; rw [spectralRadius]
  refine lt_of_le_of_lt (iSup₂_le fun k hk ↦ ?_)
    (ENNReal.ofReal_lt_one.mpr (by norm_num : (9 / 16 : ℝ) < 1))
  rw [quasispectrum_eq_spectrum_union_zero, Set.mem_union, Set.mem_singleton_iff] at hk
  rcases hk with hk | rfl; swap; · simp
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Classical.not_not,
    ← Matrix.exists_mulVec_eq_zero_iff] at hk
  rcases hk with ⟨v, hv0, hmul⟩
  have hv_eig : B_C *ᵥ v = k • v := by
    rw [Matrix.sub_mulVec, show (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) k) *ᵥ v = k • v by
      ext i; fin_cases i <;>
        simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, Matrix.mulVec, dotProduct]]
      at hmul
    exact (sub_eq_zero.mp hmul).symm
  set wNorm : ℝ := max ‖v 0‖ (‖v 1‖ / w₂)
  have hwNorm_pos : 0 < wNorm := by
    by_contra! hle; apply hv0; ext i; fin_cases i
    · exact norm_le_zero_iff.mp ((le_max_left _ _).trans hle)
    · exact norm_le_zero_iff.mp
        (((div_le_iff₀ hw₂_pos).mp ((le_max_right _ _).trans hle)).trans (by simp))
  have hrow_step (i : Fin 2) (hBi0 : 0 ≤ B i 0) (hBi1 : 0 ≤ B i 1) :
      ‖(B_C *ᵥ v) i‖ ≤ (B i 0 * 1 + B i 1 * w₂) * wNorm := by
    rw [show (B_C *ᵥ v) i = (B i 0 : ℂ) * v 0 + (B i 1 : ℂ) * v 1 by
      simp [B_C, Matrix.mulVec, dotProduct, Fin.sum_univ_two]]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hBi0, Real.norm_of_nonneg hBi1]
    exact (add_le_add (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans_eq (one_mul _).symm)
      hBi0) (mul_le_mul_of_nonneg_left (((div_le_iff₀ hw₂_pos).mp
        (le_max_right ‖v 0‖ (‖v 1‖ / w₂))).trans_eq (mul_comm _ _)) hBi1)).trans_eq (by ring)
  have hmul_norm : ‖k‖ * wNorm ≤ (9 / 16) * wNorm := by
    rw [show ‖k‖ * wNorm = max ‖(k • v) 0‖ (‖(k • v) 1‖ / w₂) by
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_div_assoc]
      exact mul_max_of_nonneg _ _ (norm_nonneg k), ← hv_eig]
    exact max_le ((hrow_step 0 (mul_nonneg (pow_nonneg hβ0 _) hm0) hb₃0).trans
        (mul_le_mul_of_nonneg_right hrow0 hwNorm_pos.le))
      ((div_le_iff₀ hw₂_pos).mpr ((hrow_step 1 (sq_nonneg m) hb₃0).trans
        ((mul_le_mul_of_nonneg_right hrow1 hwNorm_pos.le).trans_eq (by ring))))
  exact ENNReal.ofReal_coe_nnreal.symm.trans_le
    (ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_right hmul_norm hwNorm_pos))

/-- Reconstruct an Ulam–Harris tree extended by zero from its depth-`< j` prefix `x`. -/
def treeOfPref (j : ℕ) (x : PrefixDom j → ℕ × Bool) (u : List ℕ) : ℕ :=
  if h : u.length < j then (x ⟨u, h⟩).1 else 0

/-- Definitional equation for `treeOfPref`. -/
lemma treeOfPref_def (j : ℕ) (x : PrefixDom j → ℕ × Bool) (u : List ℕ) :
    treeOfPref j x u = if h : u.length < j then (x ⟨u, h⟩).1 else 0 := by rfl

/-- Measurability of `treeOfPref j`. -/
theorem measurable_treeOfPref (j : ℕ) : Measurable (treeOfPref j) :=
  measurable_pi_iff.mpr fun u ↦ by
    dsimp only [treeOfPref]; split_ifs with h
    exacts [(measurable_fst (α := ℕ) (β := Bool)).comp (measurable_pi_apply (⟨u, h⟩ : PrefixDom j)),
      measurable_const]

/-- Embed a finset of `List ℕ` into `Finset (FrontierDom j)` by selecting length-`j` words. -/
def toFrontierFinset (j : ℕ) (s : Finset (List ℕ)) : Finset (FrontierDom j) :=
  s.biUnion fun u ↦ if h : u.length = j then {⟨u, h⟩} else ∅

/-- Definitional equation for `toFrontierFinset`. -/
lemma toFrontierFinset_def (j : ℕ) (s : Finset (List ℕ)) :
    toFrontierFinset j s = s.biUnion fun u ↦ if h : u.length = j then {⟨u, h⟩} else ∅ := by rfl

/-- Generation-`j` frontier finset reconstructed from a depth-`< j` tree prefix. -/
def prefGenFinset (j : ℕ) (x : PrefixDom j → ℕ × Bool) : Finset (FrontierDom j) :=
  toFrontierFinset j (ulamHarrisGenFinset (treeOfPref j x) j)

/-- Definitional equation for `prefGenFinset`. -/
lemma prefGenFinset_def (j : ℕ) (x : PrefixDom j → ℕ × Bool) :
    prefGenFinset j x = toFrontierFinset j (ulamHarrisGenFinset (treeOfPref j x) j) := by rfl

/-- Measurability of `prefGenFinset j`. -/
theorem measurable_prefGenFinset (j : ℕ) : Measurable (prefGenFinset j) :=
  (measurable_of_countable (toFrontierFinset j)).comp
    ((measurable_ulamHarrisGenFinset j).comp (measurable_treeOfPref j))

/-- Pairwise disjointness of the singleton branches forming `toFrontierFinset j s`. -/
theorem toFrontierFinset_disj (j : ℕ) (s : Finset (List ℕ)) :
    Set.PairwiseDisjoint (s : Set (List ℕ)) fun u ↦
      if h : u.length = j then ({⟨u, h⟩} : Finset (FrontierDom j)) else ∅ := by
  intro u _ v _ huv; refine Finset.disjoint_left.mpr fun w hwu hwv ↦ huv ?_
  dsimp only at hwu hwv; split_ifs at hwu hwv with hu hv
  · simp only [Finset.mem_singleton] at hwu hwv; exact congrArg Subtype.val (hwu.symm.trans hwv)
  all_goals simp at hwu hwv

/-- Cardinality of `prefGenFinset j (blockPref j p)` equals `ulamHarrisGenSize p.1 j`. -/
theorem card_prefGenFinset (j : ℕ) (p : MarkedBlockTree) :
    (prefGenFinset j (blockPref j p)).card = ulamHarrisGenSize p.1 j := by
  have hcongr : ulamHarrisGenFinset (treeOfPref j (blockPref j p)) j = ulamHarrisGenFinset p.1 j :=
    ulamHarrisGenFinset_congr_of_length_lt fun u hu ↦ by simp [treeOfPref, hu, blockPref_def]
  rw [prefGenFinset, hcongr, toFrontierFinset, Finset.card_biUnion (toFrontierFinset_disj j _),
    ulamHarrisGenSize_apply]
  exact (Finset.sum_congr (g := fun _ ↦ 1) rfl fun u hu ↦ by
    simp [(mem_ulamHarrisGenFinset.mp hu).1]).trans (by simp)

/-- Depth-`j` conditional expectation identity separating `blockPref j p` from the independent
frontier subtrees `blockSub j p`. -/
theorem splitAtDepth_pref_sub (μ_Z : Measure ℕ) [IsProbabilityMeasure μ_Z]
    (δ : unitInterval) (j : ℕ) {F : (PrefixDom j → ℕ × Bool) → ℝ≥0∞} (hF : Measurable F)
    {Φ : Finset (FrontierDom j) → (FrontierDom j → MarkedBlockTree) → ℝ≥0∞}
    (hΦ : Measurable
      (fun q : Finset (FrontierDom j) × (FrontierDom j → MarkedBlockTree) ↦ Φ q.1 q.2)) :
    ∫⁻ p, F (blockPref j p) * Φ (prefGenFinset j (blockPref j p)) (blockSub j p)
      ∂markedBlockTreeMeasure μ_Z δ =
      ∫⁻ p, F (blockPref j p) * ∫⁻ y, Φ (prefGenFinset j (blockPref j p)) y
        ∂Measure.infinitePi (fun _ : FrontierDom j ↦ markedBlockTreeMeasure μ_Z δ)
        ∂markedBlockTreeMeasure μ_Z δ := by
  let P_blk := markedBlockTreeMeasure μ_Z δ
  let P_sub := Measure.infinitePi (fun _ : FrontierDom j ↦ P_blk)
  let H : (PrefixDom j → ℕ × Bool) × (FrontierDom j → MarkedBlockTree) → ℝ≥0∞ :=
    fun z ↦ F z.1 * Φ (prefGenFinset j z.1) z.2
  have hHm : Measurable H := (hF.comp measurable_fst).mul
    (hΦ.comp ((measurable_prefGenFinset j).comp measurable_fst |>.prodMk measurable_snd))
  rw [show (fun p ↦ F (blockPref j p) * Φ (prefGenFinset j (blockPref j p)) (blockSub j p)) =
      fun p ↦ H (blockPref j p, blockSub j p) from rfl,
    ← lintegral_map hHm ((measurable_blockPref j).prodMk (measurable_blockSub j)),
    splitAtDepth_map μ_Z δ j, lintegral_prod H hHm.aemeasurable,
    show (∫⁻ x, ∫⁻ y, H (x, y) ∂P_sub ∂P_blk.map (blockPref j)) =
      ∫⁻ x, F x * ∫⁻ y, Φ (prefGenFinset j x) y ∂P_sub ∂P_blk.map (blockPref j) from
      lintegral_congr fun x ↦ lintegral_const_mul (F x)
        (f := fun y : FrontierDom j → MarkedBlockTree ↦ Φ (prefGenFinset j x) y)
        (hΦ.comp (measurable_const.prodMk measurable_id)),
    lintegral_map (f := fun x ↦ F x * ∫⁻ y, Φ (prefGenFinset j x) y ∂P_sub)
      (hF.mul ((Measurable.lintegral_prod_right' hΦ).comp (measurable_prefGenFinset j)))
      (measurable_blockPref j)]

/-- Generation-`j` splitting formula for the Lebesgue integral of a prefix weight times a sum
over frontier subtrees. -/
theorem lintegral_pref_sum_sub (μ_Z : Measure ℕ) [IsProbabilityMeasure μ_Z]
    (δ : unitInterval) (j : ℕ) {F : (PrefixDom j → ℕ × Bool) → ℝ≥0∞} (hF : Measurable F)
    {G : MarkedBlockTree → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ p, F (blockPref j p) *
        ∑ u ∈ ulamHarrisGenFinset p.1 j, G (ulamHarrisShift u p.1, fun w ↦ p.2 (u ++ w))
      ∂markedBlockTreeMeasure μ_Z δ =
      (∫⁻ p, F (blockPref j p) * (ulamHarrisGenSize p.1 j : ℝ≥0∞) ∂markedBlockTreeMeasure μ_Z δ) *
        ∫⁻ q, G q ∂markedBlockTreeMeasure μ_Z δ := by
  let P_blk := markedBlockTreeMeasure μ_Z δ
  let P_sub := Measure.infinitePi (fun _ : FrontierDom j ↦ P_blk)
  let sumS : Finset (FrontierDom j) × (FrontierDom j → MarkedBlockTree) → ℝ≥0∞ :=
    fun q ↦ ∑ u ∈ q.1, G (q.2 u)
  have hsumS : Measurable sumS := measurable_from_prod_countable_right (f := sumS) fun s ↦
    Finset.measurable_sum s fun u _ ↦ hG.comp (measurable_pi_apply u)
  have hrew (p : MarkedBlockTree) :
      ∑ u ∈ ulamHarrisGenFinset p.1 j, G (ulamHarrisShift u p.1, fun w ↦ p.2 (u ++ w)) =
        sumS (prefGenFinset j (blockPref j p), blockSub j p) := by
    have hcongr : ulamHarrisGenFinset (treeOfPref j (blockPref j p)) j =
        ulamHarrisGenFinset p.1 j :=
      ulamHarrisGenFinset_congr_of_length_lt fun u hu ↦ by simp [treeOfPref, hu, blockPref_def]
    dsimp only [sumS]; rw [prefGenFinset, hcongr, toFrontierFinset,
      Finset.sum_biUnion (toFrontierFinset_disj j _)]
    exact Finset.sum_congr rfl fun u hu ↦ by simp [(mem_ulamHarrisGenFinset.mp hu).1, blockSub_def]
  simp_rw [hrew]; rw [splitAtDepth_pref_sub μ_Z δ j hF (Φ := fun s y ↦ sumS (s, y)) hsumS]
  have hinner (p : MarkedBlockTree) :
      ∫⁻ y, sumS (prefGenFinset j (blockPref j p), y) ∂P_sub =
        (ulamHarrisGenSize p.1 j : ℝ≥0∞) * ∫⁻ q, G q ∂P_blk := by
    dsimp only [sumS]
    rw [lintegral_finsetSum (f := fun u (y : FrontierDom j → MarkedBlockTree) ↦ G (y u))
      _ fun u _ ↦ hG.comp (measurable_pi_apply u)]
    have hterm (u : FrontierDom j) : ∫⁻ y, G (y u) ∂P_sub = ∫⁻ q, G q ∂P_blk := by
      rw [← lintegral_map hG (measurable_pi_apply u),
        (measurePreserving_eval_infinitePi _ u).map_eq]
    simp_rw [hterm, Finset.sum_const, nsmul_eq_mul, card_prefGenFinset]
  dsimp only [P_sub, P_blk] at hinner; simp_rw [hinner, ← mul_assoc]
  exact lintegral_mul_const _ ((hF.comp (measurable_blockPref j)).mul
    ((measurable_of_countable _).comp ((measurable_ulamHarrisGenSize j).comp measurable_fst)))

/-- Almost-sure finiteness and exponential integrability of a monotone limit `⨆ h, ofReal (f h)`
from uniform exponential Lebesgue-integral bounds. -/
theorem integrable_exp_toReal_of_lintegral_iSup_lt_top {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) {s : ℝ} (hs : 0 < s) {f : ℕ → Ω → ℝ}
    (hfm : ∀ h, Measurable (f h)) (hf0 : ∀ h ω, 0 ≤ f h ω)
    (hfmono : ∀ {h₁ h₂}, h₁ ≤ h₂ → ∀ ω, f h₁ ω ≤ f h₂ ω)
    (hbnd : (⨆ h, ∫⁻ ω, ENNReal.ofReal (Real.exp (s * f h ω)) ∂ν) < ⊤) :
    (∀ᵐ ω ∂ν, (⨆ h, ENNReal.ofReal (f h ω)) ≠ ⊤) ∧
    Integrable (fun ω ↦ Real.exp (s * (⨆ h, ENNReal.ofReal (f h ω)).toReal)) ν := by
  let X : Ω → ℝ≥0∞ := fun ω ↦ ⨆ h, ENNReal.ofReal (f h ω)
  let M : Ω → ℝ≥0∞ := fun ω ↦ ⨆ h, ENNReal.ofReal (Real.exp (s * f h ω))
  have hXm : Measurable X := Measurable.iSup fun h ↦ ENNReal.measurable_ofReal.comp (hfm h)
  have hMm : Measurable M := Measurable.iSup fun h ↦
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul (hfm h)))
  have hlint : ∫⁻ ω, M ω ∂ν < ⊤ := by
    rwa [lintegral_iSup (f := fun h ω ↦ ENNReal.ofReal (Real.exp (s * f h ω)))
      (fun h ↦ ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul (hfm h))))
      (fun _ _ h12 ω ↦ ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hfmono h12 ω) hs.le)))]
  have haeX : ∀ᵐ ω ∂ν, X ω ≠ ⊤ := by
    filter_upwards [ae_lt_top hMm hlint.ne] with ω hω
    have hM_pos : 0 < (M ω).toReal :=
      ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
        (le_iSup (fun h ↦ ENNReal.ofReal (Real.exp (s * f h ω))) 0))) hω.ne
    refine ne_of_lt (lt_of_le_of_lt (iSup_le (a := ENNReal.ofReal (Real.log (M ω).toReal / s))
      fun h ↦ ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_lt_top)
    rw [le_div_iff₀' hs, ← Real.exp_le_exp, Real.exp_log hM_pos,
      ← ENNReal.ofReal_le_ofReal_iff hM_pos.le, ENNReal.ofReal_toReal hω.ne]
    exact le_iSup (fun k ↦ ENNReal.ofReal (Real.exp (s * f k ω))) h
  refine ⟨haeX, (Real.continuous_exp.measurable.comp
    (measurable_const.mul hXm.ennreal_toReal)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ Real.exp_nonneg _)).mpr
      (lt_of_le_of_lt (lintegral_mono_ae ?_) hlint)⟩
  filter_upwards [haeX] with ω hω
  have hft : Tendsto (fun h ↦ f h ω) atTop (𝓝 (X ω).toReal) :=
    ((ENNReal.continuousAt_toReal hω).tendsto.comp
      (tendsto_atTop_iSup fun _ _ h12 ↦ ENNReal.ofReal_le_ofReal (hfmono h12 ω))).congr
      fun h ↦ ENNReal.toReal_ofReal (hf0 h ω)
  exact le_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (Real.continuous_exp.continuousAt.tendsto.comp (hft.const_mul s)))
    fun h ↦ le_iSup (fun k ↦ ENNReal.ofReal (Real.exp (s * f k ω))) h

private lemma lintegral_ofReal_pow_rpow_inv_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf0 : ∀ a, 0 ≤ f a) {p : ℕ} (hint : Integrable (fun a ↦ f a ^ p) μ)
    {C : ℝ} (hC : (∫ a, f a ^ p ∂μ) ^ (1 / (p : ℝ)) ≤ C) :
    (∫⁻ a, ENNReal.ofReal (f a ^ p) ∂μ) ^ (1 / (p : ℝ)) ≤ ENNReal.ofReal C := by
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun a ↦ pow_nonneg (hf0 a) p),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun a ↦ pow_nonneg (hf0 a) p) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hC

private lemma lintegral_ofReal_pow_add_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f g h : α → ℝ} (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a) (hh : ∀ a, 0 ≤ h a)
    (hgm : Measurable g) (hhm : Measurable h) (hle : ∀ a, f a ≤ g a + h a) {p : ℕ} (hp : 1 ≤ p) :
    (∫⁻ a, ENNReal.ofReal ((f a) ^ p) ∂μ) ^ (1 / (p : ℝ)) ≤
      (∫⁻ a, ENNReal.ofReal ((g a) ^ p) ∂μ) ^ (1 / (p : ℝ)) +
        (∫⁻ a, ENNReal.ofReal ((h a) ^ p) ∂μ) ^ (1 / (p : ℝ)) := by
  have hc {u : α → ℝ} (hu : ∀ a, 0 ≤ u a) :
      ∫⁻ a, ENNReal.ofReal ((u a) ^ p) ∂μ = ∫⁻ a, (ENNReal.ofReal (u a)) ^ (p : ℝ) ∂μ :=
    lintegral_congr fun a ↦ by
      rw [← Real.rpow_natCast, ENNReal.ofReal_rpow_of_nonneg (hu a) (by positivity)]
  rw [hc hf, hc hg, hc hh]
  refine (ENNReal.rpow_le_rpow (lintegral_mono fun a ↦ ENNReal.rpow_le_rpow ?_ (by positivity))
    (by positivity)).trans (ENNReal.lintegral_Lp_add_le (μ := μ)
    (ENNReal.measurable_ofReal.comp hgm).aemeasurable
    (ENNReal.measurable_ofReal.comp hhm).aemeasurable (Nat.one_le_cast.mpr hp))
  change ENNReal.ofReal (f a) ≤ ENNReal.ofReal (g a) + ENNReal.ofReal (h a)
  rw [← ENNReal.ofReal_add (hg a) (hh a)]; exact ENNReal.ofReal_le_ofReal (hle a)

private lemma finset_sum_pow_le {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i)
    {p : ℕ} (hp : 1 ≤ p) :
    (∑ i ∈ s, f i) ^ p ≤ (s.card : ℝ) ^ (p - 1) * ∑ i ∈ s, f i ^ p := by
  rcases s.eq_empty_or_nonempty with rfl | hne; · simp [show p ≠ 0 by omega]
  have hc_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hmean := Real.pow_arith_mean_le_arith_mean_pow s (fun _ ↦ (s.card : ℝ)⁻¹) f
    (fun _ _ ↦ by positivity) (by simp [hc_pos.ne']) hf p
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_pow] at hmean
  have hmul := mul_le_mul_of_nonneg_left hmean (pow_nonneg hc_pos.le p)
  have hpow : (s.card : ℝ) ^ p = (s.card : ℝ) ^ (p - 1) * (s.card : ℝ) := by
    simpa [Nat.sub_add_cancel hp] using pow_succ (s.card : ℝ) (p - 1)
  rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc_pos.ne', one_pow, one_mul, hpow, mul_assoc,
    ← mul_assoc (s.card : ℝ), mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul

private lemma range_fold_max_pow_le (n : ℕ) {f : ℕ → ℝ} (hf : ∀ i ∈ Finset.range n, 0 ≤ f i)
    {p : ℕ} (hp : 1 ≤ p) :
    ((Finset.range n).fold max (0 : ℝ) f) ^ p ≤ ∑ i ∈ Finset.range n, f i ^ p := by
  induction n with
  | zero => simp [show p ≠ 0 by omega]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.range_add_one, Finset.fold_insert Finset.notMem_range_self]
    have hfn := hf n (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have hfold_nn : 0 ≤ (Finset.range n).fold max (0 : ℝ) f :=
      (Finset.le_fold_max (0 : ℝ)).mpr (Or.inl le_rfl)
    refine (?_ : _ ≤ ((Finset.range n).fold max (0 : ℝ) f) ^ p + f n ^ p).trans (add_le_add
      (ih fun i hi ↦ hf i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))))
      le_rfl)
    rcases le_total (f n) ((Finset.range n).fold max (0 : ℝ) f) with hle | hle
    · rw [max_eq_right hle]; exact le_add_of_nonneg_right (pow_nonneg hfn p)
    · rw [max_eq_left hle]; exact le_add_of_nonneg_left (pow_nonneg hfold_nn p)

private lemma lintegral_pref_sum_pow_lp (μ_Z : Measure ℕ) [IsProbabilityMeasure μ_Z]
    (δ : unitInterval) (j : ℕ) {p : ℕ} (hp : 1 ≤ p)
    {F : (PrefixDom j → ℕ × Bool) → ℝ≥0∞} (hF : Measurable F)
    {V : MarkedBlockTree → ℝ} (hVm : Measurable V) {W : MarkedBlockTree → ℝ}
    (hpt : ∀ q : MarkedBlockTree, ENNReal.ofReal ((W q) ^ p) ≤
      F (blockPref j q) * ∑ u ∈ ulamHarrisGenFinset q.1 j,
        ENNReal.ofReal ((V (ulamHarrisShift u q.1, fun z ↦ q.2 (u ++ z))) ^ p)) :
    (∫⁻ q, ENNReal.ofReal ((W q) ^ p) ∂markedBlockTreeMeasure μ_Z δ) ^ (1 / (p : ℝ)) ≤
      (∫⁻ q, F (blockPref j q) * (ulamHarrisGenSize q.1 j : ℝ≥0∞)
        ∂markedBlockTreeMeasure μ_Z δ) ^ (1 / (p : ℝ)) *
      (∫⁻ q, ENNReal.ofReal ((V q) ^ p) ∂markedBlockTreeMeasure μ_Z δ) ^ (1 / (p : ℝ)) := by
  have hsplit := lintegral_pref_sum_sub μ_Z δ j hF
    (G := fun q ↦ ENNReal.ofReal ((V q) ^ p)) (ENNReal.measurable_ofReal.comp (hVm.pow_const p))
  exact (ENNReal.rpow_le_rpow ((lintegral_mono hpt).trans hsplit.le) (by positivity)).trans_eq
    (ENNReal.mul_rpow_of_nonneg _ _ (by positivity))

/-- Depth-3 prefix characterization of `blockNearMarkEvent`. -/
def nearMarkPref3 (x : PrefixDom 3 → ℕ × Bool) : Prop :=
  (treeOfPref 3 x, fun u ↦ if h : u.length < 3 then (x ⟨u, h⟩).2 else false) ∈
    blockNearMarkEvent

/-- Definitional equation for `nearMarkPref3`. -/
lemma nearMarkPref3_def (x : PrefixDom 3 → ℕ × Bool) :
    nearMarkPref3 x ↔
      (treeOfPref 3 x, fun u ↦ if h : u.length < 3 then (x ⟨u, h⟩).2 else false) ∈
        blockNearMarkEvent := by exact Iff.rfl

/-- Equivalence between `p ∈ blockNearMarkEvent` and `nearMarkPref3 (blockPref 3 p)`. -/
theorem mem_blockNearMarkEvent_iff_pref3 (p : MarkedBlockTree) :
    p ∈ blockNearMarkEvent ↔ nearMarkPref3 (blockPref 3 p) := by
  have halive (v : List ℕ) (hv : v.length ≤ 2) :
      ulamHarrisAlive (treeOfPref 3 (blockPref 3 p)) v = ulamHarrisAlive p.1 v :=
    ulamHarrisAlive_congr_of_length_lt fun w hw ↦ by
      simp [treeOfPref, show w.length < 3 by omega, blockPref_def]
  simp only [mem_blockNearMarkEvent_iff, nearMarkPref3]
  exact ⟨fun ⟨v, hv, ha, hm⟩ ↦ ⟨v, hv, (halive v hv).trans ha,
      by simp [show v.length < 3 by omega, blockPref_def, hm]⟩,
    fun ⟨v, hv, ha, hm⟩ ↦ ⟨v, hv, (halive v hv).symm.trans ha,
      by simpa [show v.length < 3 by omega, blockPref_def] using hm⟩⟩

/-- Measurability of `{x : PrefixDom 3 → ℕ × Bool | nearMarkPref3 x}`. -/
theorem measurable_nearMarkPref3 :
    MeasurableSet {x : PrefixDom 3 → ℕ × Bool | nearMarkPref3 x} := by
  rw [show {x : PrefixDom 3 → ℕ × Bool | nearMarkPref3 x} = ⋃ v : PrefixDom 3,
      ((fun x : PrefixDom 3 → ℕ × Bool ↦ ulamHarrisAlive (treeOfPref 3 x) v.1) ⁻¹' {true} ∩
        (fun x : PrefixDom 3 → ℕ × Bool ↦ (x v).2) ⁻¹' {true}) by
    ext x; simp only [Set.mem_ofPred_eq, nearMarkPref3, mem_blockNearMarkEvent_iff, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun ⟨v, hv, ha, hm⟩ ↦ ⟨⟨v, by omega⟩, ha,
        by simpa [show v.length < 3 by omega] using hm⟩,
      fun ⟨v, ha, hm⟩ ↦ ⟨v.1, by have := v.2; omega, ha, by simpa [v.2] using hm⟩⟩]
  exact MeasurableSet.iUnion fun v ↦
    (((measurable_ulamHarrisAlive' v.1).comp (measurable_treeOfPref 3))
      (measurableSet_singleton true)).inter
      ((measurable_snd.comp (measurable_pi_apply v)) (measurableSet_singleton true))

private lemma blockTreeMsgCutX_le_Y {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (D R L_b h : ℕ)
    (ω : List ℕ → ℕ) (mark : List ℕ → Bool) :
    blockTreeMsgCutX α D R L_b h ω mark ≤ blockTreeMsgCutY α D R L_b h ω mark :=
  blockTreeMsgCut_mono_local_bad hα0 hα1 D R L_b ω ω mark mark false true [] (fun _ ↦ rfl)
    (fun w hb ↦ by
      rw [blockIsBad_eq_true_iff] at hb ⊢
      exact hb.imp (fun hc ↦ absurd hc.1 Bool.false_ne_true) id)
    h []

/-- Uniform $L^P$ moment upper bounds for the finite-horizon block-tree messages `X_h` and `Y_h`
under the `prop:block-message-bound` moment assumptions. -/
theorem blockTreeMsgCut_lp_le (μ_Z : Measure ℕ) [IsProbabilityMeasure μ_Z]
    (δ : unitInterval) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (D R L_b : ℕ) {P : ℕ} (hP : 2 ≤ P)
    (hexpZ : ∃ t_Z > 0, Integrable (fun z : ℕ ↦ Real.exp (t_Z * (z : ℝ))) μ_Z)
    (hmom1 : blockDecay α L_b * (offspringMean μ_Z) ^ (1 / (P : ℝ)) ≤ 1 / 4)
    (hmom2 : ((markedBlockTreeMeasure μ_Z δ).real blockNearMarkEvent) ^ (1 / (2 * (P : ℝ))) *
      (∫ ω, (ulamHarrisGenSize ω 3 : ℝ) ^ (2 * P) ∂gwTreeMeasure μ_Z) ^ (1 / (2 * (P : ℝ))) ≤
        1 / 4)
    (hmom3 : ((markedBlockTreeMeasure μ_Z δ).real blockNearMarkEvent) ^ (1 / (2 * (P : ℝ))) *
      (∫ ω, (ulamHarrisGenSize ω 2 : ℝ) ^ P ∂gwTreeMeasure μ_Z) ^ (1 / (P : ℝ)) *
      (∫ ω, (ulamHarrisGenSize ω 3 : ℝ) ^ (2 * P) ∂gwTreeMeasure μ_Z) ^ (1 / (2 * (P : ℝ))) ≤
        1 / 16) :
    ∃ H_ub ≥ 0, ∃ K_ub ≥ 0, ∀ h : ℕ,
      (∫⁻ p : MarkedBlockTree, ENNReal.ofReal ((blockTreeMsgCutX α D R L_b h p.1 p.2) ^ P)
        ∂markedBlockTreeMeasure μ_Z δ) ^ (1 / (P : ℝ)) ≤ ENNReal.ofReal H_ub ∧
      (∫⁻ p : MarkedBlockTree, ENNReal.ofReal ((blockTreeMsgCutY α D R L_b h p.1 p.2) ^ P)
        ∂markedBlockTreeMeasure μ_Z δ) ^ (1 / (P : ℝ)) ≤ ENNReal.ofReal K_ub := by
  let P_blk := markedBlockTreeMeasure μ_Z δ
  let a := blockCostScale α D R
  obtain ⟨t_Z, ht_Z, hint_Z⟩ := hexpZ
  have := hasFiniteOffspringMean_of_integrable_exp μ_Z ht_Z hint_Z
  have ha : 0 < a := blockCostScale_pos hα1 D R
  have hβ0 : 0 ≤ blockDecay α L_b := pow_nonneg hα0.le L_b
  have hP1 : 1 ≤ P := by omega
  have hP0 : P ≠ 0 := by omega
  have hC_int (k : ℕ) :
      Integrable (fun q : MarkedBlockTree ↦ (blockCumCost a k q.1) ^ P) P_blk := by
    have hball_int :
        Integrable (fun ω : List ℕ → ℕ ↦ (ulamHarrisBallSize ω k : ℝ) ^ P) (gwTreeMeasure μ_Z) := by
      simpa only [Real.rpow_natCast] using integrable_ulamHarrisBallSize_pow_gwTreeMeasure μ_Z
        (Nat.one_le_cast.mpr hP1)
        (by simpa only [Real.rpow_natCast] using integrable_pow_of_integrable_exp ht_Z hint_Z P) k
    refine ((hball_int.const_mul ((2 * a) ^ P)).comp_fst
      (ν := Measure.infinitePi fun _ : List ℕ ↦ bernoulliMeasure true false δ)).mono'
      (((measurable_blockCumCost a k).comp measurable_fst).pow_const P).aestronglyMeasurable
      (.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (blockCumCost_nonneg ha.le k _) P), ← mul_pow]
    exact pow_le_pow_left₀ (blockCumCost_nonneg ha.le k _)
      (blockCumCost_le_two_mul_ballSize ha.le le_rfl _) P
  have hroot_int : Integrable (fun q : MarkedBlockTree ↦ (a * (1 + (q.1 [] : ℝ))) ^ P) P_blk :=
    (hC_int 1).mono' (by fun_prop) (.of_forall fun q ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (by positivity) (by simp [blockCumCost_def, ulamHarrisGenSize_zero]) P)
  set n₂ : ℝ := (∫ ω, (ulamHarrisGenSize ω 2 : ℝ) ^ P ∂gwTreeMeasure μ_Z) ^ (1 / (P : ℝ))
  set b₃P : ℝ := (P_blk.real blockNearMarkEvent) ^ (1 / (2 * (P : ℝ))) *
    (∫ ω, (ulamHarrisGenSize ω 3 : ℝ) ^ (2 * P) ∂gwTreeMeasure μ_Z) ^ (1 / (2 * (P : ℝ)))
  have hn₂0 : 0 ≤ n₂ := Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _
  have hb₃P0 : 0 ≤ b₃P := mul_nonneg (Real.rpow_nonneg measureReal_nonneg _)
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)
  set c₀ : ℝ := (∫ p : MarkedBlockTree, (a * (1 + (p.1 [] : ℝ))) ^ P ∂P_blk) ^ (1 / (P : ℝ)) +
    (∫ p : MarkedBlockTree, (blockCumCost a 3 p.1) ^ P ∂P_blk) ^ (1 / (P : ℝ))
  set c₁ : ℝ := (∫ p : MarkedBlockTree, (blockCumCost a 2 p.1) ^ P ∂P_blk) ^ (1 / (P : ℝ)) +
    (∫ p : MarkedBlockTree, (blockCumCost a 3 p.1) ^ P ∂P_blk) ^ (1 / (P : ℝ))
  set H_ub : ℝ := (3 / 2 : ℝ) * (c₀ + (1 / 3 : ℝ) * c₁)
  set K_ub : ℝ := (4 / 3 : ℝ) * (c₁ + n₂ * H_ub)
  have hC_nn (k : ℕ) :
      0 ≤ (∫ p : MarkedBlockTree, blockCumCost a k p.1 ^ P ∂P_blk) ^ (1 / (P : ℝ)) :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ pow_nonneg (blockCumCost_nonneg ha.le k _) P) _
  have hr_nn : 0 ≤ (∫ p : MarkedBlockTree, (a * (1 + (p.1 [] : ℝ))) ^ P ∂P_blk) ^ (1 / (P : ℝ)) :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _
  have hc₁_nn : 0 ≤ c₁ := add_nonneg (hC_nn 2) (hC_nn 3)
  have hH_nn : 0 ≤ H_ub := mul_nonneg (by norm_num)
    (add_nonneg (add_nonneg hr_nn (hC_nn 3)) (mul_nonneg (by norm_num) hc₁_nn))
  have hK_nn : 0 ≤ K_ub := mul_nonneg (by norm_num) (add_nonneg hc₁_nn (mul_nonneg hn₂0 hH_nn))
  refine ⟨H_ub, hH_nn, K_ub, hK_nn, fun h ↦ ?_⟩
  let ind3 : (PrefixDom 3 → ℕ × Bool) → ℝ≥0∞ := Set.indicator {x | nearMarkPref3 x} (fun _ ↦ 1)
  have hind3_m : Measurable ind3 := measurable_const.indicator measurable_nearMarkPref3
  have hF3_eq (p : MarkedBlockTree) :
      ind3 (blockPref 3 p) * ((prefGenFinset 3 (blockPref 3 p)).card : ℝ≥0∞) ^ (P - 1) =
        blockNearMarkEvent.indicator (fun _ ↦ (1 : ℝ≥0∞)) p *
          (ulamHarrisGenSize p.1 3 : ℝ≥0∞) ^ (P - 1) := by
    rw [card_prefGenFinset]; congr 1; dsimp only [ind3]
    by_cases hp : p ∈ blockNearMarkEvent
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem
        (show blockPref 3 p ∈ {x | nearMarkPref3 x} from
          (mem_blockNearMarkEvent_iff_pref3 p).mp hp)]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem
        (show blockPref 3 p ∉ {x | nearMarkPref3 x} from
          mt (mem_blockNearMarkEvent_iff_pref3 p).mpr hp)]
  have hFrhs3 : (∫⁻ p, (ind3 (blockPref 3 p) *
        ((prefGenFinset 3 (blockPref 3 p)).card : ℝ≥0∞) ^ (P - 1)) *
        (ulamHarrisGenSize p.1 3 : ℝ≥0∞) ∂P_blk) ^ (1 / (P : ℝ)) ≤ ENNReal.ofReal b₃P := by
    rw [show (fun p : MarkedBlockTree ↦ (ind3 (blockPref 3 p) *
          ((prefGenFinset 3 (blockPref 3 p)).card : ℝ≥0∞) ^ (P - 1)) *
          (ulamHarrisGenSize p.1 3 : ℝ≥0∞)) =
        fun p ↦ blockNearMarkEvent.indicator
          (fun r ↦ (ulamHarrisGenSize r.1 3 : ℝ≥0∞) ^ (P : ℝ)) p by
      ext p; rw [hF3_eq p, mul_assoc, ← pow_succ, Nat.sub_add_cancel hP1]
      by_cases hp : p ∈ blockNearMarkEvent <;> simp [hp]]
    exact (lintegral_holder_nearMark μ_Z δ 3 P).trans_eq (nearMark_enn_lp_le μ_Z δ ht_Z hint_Z P)
  have hN2_enn : (∫⁻ p, ((prefGenFinset 2 (blockPref 2 p)).card : ℝ≥0∞) ^ (P - 1) *
        (ulamHarrisGenSize p.1 2 : ℝ≥0∞) ∂P_blk) ^ (1 / (P : ℝ)) ≤ ENNReal.ofReal n₂ := by
    have hm2 :
        Measurable (fun p : MarkedBlockTree ↦ ENNReal.ofReal ((ulamHarrisGenSize p.1 2 : ℝ) ^ P)) :=
      ENNReal.measurable_ofReal.comp
        ((((measurable_of_countable _).comp (measurable_ulamHarrisGenSize 2)).pow_const P).comp
          measurable_fst)
    rw [show (fun p : MarkedBlockTree ↦ ((prefGenFinset 2 (blockPref 2 p)).card : ℝ≥0∞) ^ (P - 1) *
            (ulamHarrisGenSize p.1 2 : ℝ≥0∞)) =
        fun p ↦ ENNReal.ofReal ((ulamHarrisGenSize p.1 2 : ℝ) ^ P) from funext fun p ↦ by
          rw [card_prefGenFinset, ← pow_succ, Nat.sub_add_cancel hP1,
            ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast],
      show P_blk = (gwTreeMeasure μ_Z).prod
        (Measure.infinitePi fun _ : List ℕ ↦ bernoulliMeasure true false δ) from
        markedBlockTreeMeasure_def μ_Z δ,
      lintegral_prod _ hm2.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    exact lintegral_ofReal_pow_rpow_inv_le (fun _ ↦ by positivity)
      (integrable_genSize_pow μ_Z ht_Z hint_Z 2 P) le_rfl
  have hN1_enn : (∫⁻ p : MarkedBlockTree, (1 : ℝ≥0∞) * (ulamHarrisGenSize p.1 1 : ℝ≥0∞) ∂P_blk) =
      ENNReal.ofReal (offspringMean μ_Z) := by
    simp_rw [one_mul]
    rw [show P_blk = (gwTreeMeasure μ_Z).prod
      (Measure.infinitePi fun _ : List ℕ ↦ bernoulliMeasure true false δ) from
        markedBlockTreeMeasure_def μ_Z δ,
      lintegral_prod (fun p : MarkedBlockTree ↦ (ulamHarrisGenSize p.1 1 : ℝ≥0∞))
        (((measurable_of_countable _).comp (measurable_ulamHarrisGenSize 1)).comp
          measurable_fst).aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    rw [show (fun ω : List ℕ → ℕ ↦ (ulamHarrisGenSize ω 1 : ℝ≥0∞)) =
        fun ω ↦ ENNReal.ofReal (ulamHarrisGenSize ω 1 : ℝ) from
        funext fun _ ↦ (ENNReal.ofReal_natCast _).symm,
      ← ofReal_integral_eq_lintegral_ofReal
        (by simpa using integrable_genSize_pow μ_Z ht_Z hint_Z 1 1)
        (.of_forall fun _ ↦ by positivity),
      ← integral_map (measurable_ulamHarrisGenSize 1).aemeasurable (by fun_prop),
      gwTreeMeasure_map_ulamHarrisGenSize μ_Z 1, ← offspringMean_def,
      offspringMean_gwDescendantMeasure μ_Z 1, pow_one]
  have hmeas_sum (j : ℕ) {V : MarkedBlockTree → ℝ} (hV : Measurable V) :
      Measurable (fun q : MarkedBlockTree ↦
        ∑ u ∈ ulamHarrisGenFinset q.1 j, V (ulamHarrisShift u q.1, fun z ↦ q.2 (u ++ z))) := by
    let G : Finset (FrontierDom j) × (FrontierDom j → MarkedBlockTree) → ℝ :=
      fun z ↦ ∑ u ∈ z.1, V (z.2 u)
    rw [show (fun q : MarkedBlockTree ↦
          ∑ u ∈ ulamHarrisGenFinset q.1 j, V (ulamHarrisShift u q.1, fun z ↦ q.2 (u ++ z))) =
        fun q ↦ G (prefGenFinset j (blockPref j q), blockSub j q) from funext fun q ↦ by
      have hcongr : ulamHarrisGenFinset (treeOfPref j (blockPref j q)) j =
          ulamHarrisGenFinset q.1 j :=
        ulamHarrisGenFinset_congr_of_length_lt fun u hu ↦ by simp [treeOfPref, hu, blockPref_def]
      dsimp only [G]; rw [prefGenFinset, hcongr, toFrontierFinset,
        Finset.sum_biUnion (toFrontierFinset_disj j _)]
      exact Finset.sum_congr rfl fun u hu ↦
        by simp [(mem_ulamHarrisGenFinset.mp hu).1, blockSub_def]]
    exact (measurable_from_prod_countable_right (f := G) fun s ↦
      Finset.measurable_sum s fun u _ ↦ hV.comp (measurable_pi_apply u)).comp
      (((measurable_prefGenFinset j).comp (measurable_blockPref j)).prodMk (measurable_blockSub j))
  have hadd4 {f g₁ g₂ g₃ g₄ : MarkedBlockTree → ℝ} (hf : ∀ q, 0 ≤ f q) (hg₁ : ∀ q, 0 ≤ g₁ q)
      (hg₂ : ∀ q, 0 ≤ g₂ q) (hg₃ : ∀ q, 0 ≤ g₃ q) (hg₄ : ∀ q, 0 ≤ g₄ q)
      (hm₁ : Measurable g₁) (hm₂ : Measurable g₂) (hm₃ : Measurable g₃) (hm₄ : Measurable g₄)
      (hle : ∀ q, f q ≤ (g₁ q + g₂ q) + (g₃ q + g₄ q)) :
      (∫⁻ q, ENNReal.ofReal ((f q) ^ P) ∂P_blk) ^ (1 / (P : ℝ)) ≤
        ((∫⁻ q, ENNReal.ofReal ((g₁ q) ^ P) ∂P_blk) ^ (1 / (P : ℝ)) +
          (∫⁻ q, ENNReal.ofReal ((g₂ q) ^ P) ∂P_blk) ^ (1 / (P : ℝ))) +
        ((∫⁻ q, ENNReal.ofReal ((g₃ q) ^ P) ∂P_blk) ^ (1 / (P : ℝ)) +
          (∫⁻ q, ENNReal.ofReal ((g₄ q) ^ P) ∂P_blk) ^ (1 / (P : ℝ))) :=
    (lintegral_ofReal_pow_add_le P_blk hf (fun q ↦ add_nonneg (hg₁ q) (hg₂ q))
      (fun q ↦ add_nonneg (hg₃ q) (hg₄ q)) (hm₁.add hm₂) (hm₃.add hm₄) hle hP1).trans
      (add_le_add (lintegral_ofReal_pow_add_le P_blk (fun q ↦ add_nonneg (hg₁ q) (hg₂ q)) hg₁ hg₂
        hm₁ hm₂ (fun _ ↦ le_rfl) hP1) (lintegral_ofReal_pow_add_le P_blk
        (fun q ↦ add_nonneg (hg₃ q) (hg₄ q)) hg₃ hg₄ hm₃ hm₄ (fun _ ↦ le_rfl) hP1))
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    cases h with
    | zero =>
      simp [blockTreeMsgCutX_def, blockTreeMsgCutY_def, blockTreeMsgCut_zero, zero_pow hP0,
        ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < (P : ℝ)⁻¹)]
    | succ h =>
      have hX_ih := (ih h (Nat.lt_succ_self h)).1
      have hX2_ih := (ih (h + 1 - 2) (by omega)).1
      have hY3_ih := (ih (h + 1 - 3) (by omega)).2
      let wE3 : MarkedBlockTree → ℝ := blockNearMarkEvent.indicator fun r ↦
        ∑ u ∈ ulamHarrisGenFinset r.1 3, blockTreeMsgCutY α D R L_b (h + 1 - 3)
          (ulamHarrisShift u r.1) (fun z ↦ r.2 (u ++ z))
      have hwE3_nn (q : MarkedBlockTree) : 0 ≤ wE3 q := Set.indicator_nonneg (fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ blockTreeMsgCut_nonneg hα0.le hα1 D R L_b _ _ _ _ _) q
      have hwE3_m : Measurable wE3 :=
        (hmeas_sum 3 (measurable_blockTreeMsgCutY α D R L_b (h + 1 - 3))).indicator
          measurableSet_blockNearMarkEvent
      have hwE3_lp : (∫⁻ q, ENNReal.ofReal ((wE3 q) ^ P) ∂P_blk) ^ (1 / (P : ℝ)) ≤
          ENNReal.ofReal (b₃P * K_ub) := by
        refine (lintegral_pref_sum_pow_lp μ_Z δ 3 hP1
          (F := fun x ↦ ind3 x * ((prefGenFinset 3 x).card : ℝ≥0∞) ^ (P - 1))
          (hind3_m.mul (((measurable_of_countable (Nat.cast ∘ Finset.card)).comp
            (measurable_prefGenFinset 3)).pow_const _))
          (measurable_blockTreeMsgCutY α D R L_b (h + 1 - 3)) fun p ↦ ?_).trans
          ((mul_le_mul' hFrhs3 hY3_ih).trans_eq (ENNReal.ofReal_mul hb₃P0).symm)
        rw [hF3_eq p]; dsimp only [wE3]; by_cases hp : p ∈ blockNearMarkEvent
        · simp only [hp, Set.indicator_of_mem, one_mul]
          refine (ENNReal.ofReal_le_ofReal (finset_sum_pow_le _
            (fun _ _ ↦ blockTreeMsgCut_nonneg hα0.le hα1 D R L_b _ _ _ _ _) hP1)).trans_eq ?_
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg
            (fun _ _ ↦ pow_nonneg (blockTreeMsgCut_nonneg hα0.le hα1 D R L_b _ _ _ _ _) P),
            ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ulamHarrisGenSize_apply]
          rfl
        · simp [hp, hP0]
      let wS2 : MarkedBlockTree → ℝ := fun q ↦ ∑ u ∈ ulamHarrisGenFinset q.1 2,
        blockTreeMsgCutX α D R L_b (h + 1 - 2) (ulamHarrisShift u q.1) (fun z ↦ q.2 (u ++ z))
      have hwS2_nn (q : MarkedBlockTree) : 0 ≤ wS2 q :=
        Finset.sum_nonneg fun _ _ ↦ blockTreeMsgCut_nonneg hα0.le hα1 D R L_b _ _ _ _ _
      have hwS2_lp : (∫⁻ q, ENNReal.ofReal ((wS2 q) ^ P) ∂P_blk) ^ (1 / (P : ℝ)) ≤
          ENNReal.ofReal (n₂ * H_ub) := by
        refine (lintegral_pref_sum_pow_lp μ_Z δ 2 hP1
          (F := fun x ↦ ((prefGenFinset 2 x).card : ℝ≥0∞) ^ (P - 1))
          (((measurable_of_countable (Nat.cast ∘ Finset.card)).comp
            (measurable_prefGenFinset 2)).pow_const _)
          (measurable_blockTreeMsgCutX α D R L_b (h + 1 - 2)) fun p ↦ ?_).trans
          ((mul_le_mul' hN2_enn hX2_ih).trans_eq (ENNReal.ofReal_mul hn₂0).symm)
        refine (ENNReal.ofReal_le_ofReal (finset_sum_pow_le _
          (fun _ _ ↦ blockTreeMsgCut_nonneg hα0.le hα1 D R L_b _ _ _ _ _) hP1)).trans_eq ?_
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg
          (fun _ _ ↦ pow_nonneg (blockTreeMsgCut_nonneg hα0.le hα1 D R L_b _ _ _ _ _) P),
          ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast, card_prefGenFinset,
          ulamHarrisGenSize_apply]; rfl
      let wM1 : MarkedBlockTree → ℝ := fun q ↦ blockDecay α L_b * (Finset.range (q.1 [])).fold max 0
        fun i ↦ blockTreeMsgCutX α D R L_b h (ulamHarrisShift [i] q.1) (fun z ↦ q.2 ([i] ++ z))
      have hwM1_m : Measurable wM1 := measurable_const.mul (measurable_fold_max
        ((measurable_pi_apply []).comp measurable_fst)
        (fun i (q : MarkedBlockTree) ↦ blockTreeMsgCutX α D R L_b h (ulamHarrisShift [i] q.1)
          (fun z ↦ q.2 ([i] ++ z)))
        fun i ↦ (measurable_blockTreeMsgCutX α D R L_b h).comp
          (((measurable_ulamHarrisShift [i]).comp measurable_fst).prodMk
            (measurable_pi_iff.mpr fun z ↦ (measurable_pi_apply ([i] ++ z)).comp measurable_snd)))
      have hwM1_lp : (∫⁻ q, ENNReal.ofReal ((wM1 q) ^ P) ∂P_blk) ^ (1 / (P : ℝ)) ≤
          ENNReal.ofReal ((1 / 4) * H_ub) := by
        have hstep := lintegral_pref_sum_pow_lp μ_Z δ 1 hP1 (F := fun _ ↦ (1 : ℝ≥0∞))
          measurable_const (measurable_blockTreeMsgCutX α D R L_b h)
          (W := fun q ↦ (Finset.range (q.1 [])).fold max 0 fun i ↦
            blockTreeMsgCutX α D R L_b h (ulamHarrisShift [i] q.1) (fun z ↦ q.2 ([i] ++ z)))
          fun p ↦ (ENNReal.ofReal_le_ofReal (range_fold_max_pow_le _
            (fun _ _ ↦ blockTreeMsgCut_nonneg hα0.le hα1 D R L_b _ _ _ _ _) hP1)).trans_eq <| by
            rw [one_mul, ulamHarrisGenFinset_succ, ulamHarrisGenFinset_zero,
              Finset.singleton_biUnion]
            simp_rw [List.nil_append]
            rw [Finset.sum_image (fun _ _ _ _ heq ↦ List.singleton_inj.mp heq),
              ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
                pow_nonneg (blockTreeMsgCut_nonneg hα0.le hα1 D R L_b _ _ _ _ _) P)]
            exact Finset.sum_congr rfl fun _ _ ↦ rfl
        have hβpow : (ENNReal.ofReal (blockDecay α L_b ^ P)) ^ (1 / (P : ℝ)) =
            ENNReal.ofReal (blockDecay α L_b) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hβ0 P) (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul hβ0, mul_one_div_cancel (Nat.cast_ne_zero.mpr hP0), Real.rpow_one]
        rw [show (fun q : MarkedBlockTree ↦ ENNReal.ofReal ((wM1 q) ^ P)) =
            fun q ↦ ENNReal.ofReal (blockDecay α L_b ^ P) * ENNReal.ofReal
              (((Finset.range (q.1 [])).fold max 0 fun i ↦ blockTreeMsgCutX α D R L_b h
                (ulamHarrisShift [i] q.1) (fun z ↦ q.2 ([i] ++ z))) ^ P) from
            funext fun q ↦ by dsimp only [wM1]; rw [mul_pow, ENNReal.ofReal_mul (by positivity)],
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hβpow]
        refine (mul_le_mul_right hstep _).trans ?_
        rw [hN1_enn, ← mul_assoc,
          ENNReal.ofReal_rpow_of_nonneg (offspringMean_nonneg μ_Z) (by positivity),
          ← ENNReal.ofReal_mul hβ0]
        exact (mul_le_mul' (ENNReal.ofReal_le_ofReal hmom1) hX_ih).trans_eq
          (ENNReal.ofReal_mul (by norm_num)).symm
      have hC3_lp := lintegral_ofReal_pow_rpow_inv_le
        (fun _ ↦ blockCumCost_nonneg ha.le 3 _) (hC_int 3) le_rfl
      have hY_step : (∫⁻ p : MarkedBlockTree,
            ENNReal.ofReal (blockTreeMsgCutY α D R L_b (h + 1) p.1 p.2 ^ P) ∂P_blk) ^
            (1 / (P : ℝ)) ≤ ENNReal.ofReal K_ub := by
        refine (hadd4 (g₁ := fun q ↦ blockCumCost a 2 q.1) (g₂ := wS2)
          (g₃ := fun q ↦ blockCumCost a 3 q.1) (g₄ := wE3)
          (fun _ ↦ blockTreeMsgCut_nonneg hα0.le hα1 D R L_b _ _ _ _ _)
          (fun _ ↦ blockCumCost_nonneg ha.le 2 _) hwS2_nn
          (fun _ ↦ blockCumCost_nonneg ha.le 3 _) hwE3_nn
          ((measurable_blockCumCost a 2).comp measurable_fst)
          (hmeas_sum 2 (measurable_blockTreeMsgCutX α D R L_b (h + 1 - 2)))
          ((measurable_blockCumCost a 3).comp measurable_fst) hwE3_m fun q ↦ by
            by_cases hq : q ∈ blockNearMarkEvent
            · refine (blockTreeMsgCutY_le_depthThree hα0.le hα1 D R L_b (h + 1) q.1 q.2).trans ?_
              have hS2 := hwS2_nn q; dsimp only [wE3, a]; rw [Set.indicator_of_mem hq]
              linarith [blockCumCost_nonneg ha.le 2 q.1]
            · refine (blockTreeMsgCutY_compl_le hα0.le hα1 D R L_b (h + 1) hq).trans ?_
              dsimp only [wE3, wS2, a]; rw [Set.indicator_of_notMem hq]
              linarith [blockCumCost_nonneg ha.le 3 q.1]).trans <|
          (add_le_add (add_le_add (lintegral_ofReal_pow_rpow_inv_le
            (fun _ ↦ blockCumCost_nonneg ha.le 2 _) (hC_int 2) le_rfl) hwS2_lp)
            (add_le_add hC3_lp hwE3_lp)).trans ?_
        rw [← ENNReal.ofReal_add (hC_nn 2) (mul_nonneg hn₂0 hH_nn),
          ← ENNReal.ofReal_add (hC_nn 3) (mul_nonneg hb₃P0 hK_nn),
          ← ENNReal.ofReal_add (add_nonneg (hC_nn 2) (mul_nonneg hn₂0 hH_nn))
            (add_nonneg (hC_nn 3) (mul_nonneg hb₃P0 hK_nn))]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : b₃P * K_ub ≤ (1 / 4 : ℝ) * K_ub := mul_le_mul_of_nonneg_right hmom2 hK_nn
        have h2 : K_ub = (4 / 3 : ℝ) * (c₁ + n₂ * H_ub) := rfl
        dsimp only [c₁] at h2; linarith
      refine ⟨?_, hY_step⟩
      have hr_lp := lintegral_ofReal_pow_rpow_inv_le
        (fun _ ↦ mul_nonneg ha.le (by positivity)) hroot_int le_rfl
      refine (hadd4 (g₁ := fun q ↦ a * (1 + (q.1 [] : ℝ))) (g₂ := wM1)
        (g₃ := fun q ↦ blockCumCost a 3 q.1) (g₄ := wE3)
        (fun _ ↦ blockTreeMsgCut_nonneg hα0.le hα1 D R L_b _ _ _ _ _)
        (fun _ ↦ mul_nonneg ha.le (by positivity))
        (fun _ ↦ mul_nonneg hβ0 ((Finset.le_fold_max (0 : ℝ)).mpr (Or.inl le_rfl)))
        (fun _ ↦ blockCumCost_nonneg ha.le 3 _) hwE3_nn
        (measurable_const.mul (measurable_const.add
          ((measurable_of_countable _).comp ((measurable_pi_apply []).comp measurable_fst))))
        hwM1_m ((measurable_blockCumCost a 3).comp measurable_fst) hwE3_m fun q ↦ by
          by_cases hq : q ∈ blockNearMarkEvent
          · refine ((blockTreeMsgCutX_le_Y hα0.le hα1 D R L_b (h + 1) q.1 q.2).trans
              (blockTreeMsgCutY_le_depthThree hα0.le hα1 D R L_b (h + 1) q.1 q.2)).trans ?_
            dsimp only [wE3, wM1, a]; rw [Set.indicator_of_mem hq]
            linarith [mul_nonneg ha.le (by positivity : (0 : ℝ) ≤ 1 + (q.1 [] : ℝ)),
              mul_nonneg hβ0 ((Finset.le_fold_max (0 : ℝ)).mpr (Or.inl le_rfl) :
                0 ≤ (Finset.range (q.1 [])).fold max 0 fun i ↦ blockTreeMsgCutX α D R L_b h
                  (ulamHarrisShift [i] q.1) (fun z ↦ q.2 ([i] ++ z)))]
          · refine (blockTreeMsgCutX_compl_le hα0.le hα1 D R L_b (h + 1) hq).trans ?_
            dsimp only [wE3, wM1, a]; rw [Set.indicator_of_notMem hq, Nat.add_sub_cancel]
            linarith [blockCumCost_nonneg ha.le 3 q.1]).trans <|
        (add_le_add (add_le_add hr_lp hwM1_lp) (add_le_add hC3_lp hwE3_lp)).trans <| by
        rw [← ENNReal.ofReal_add hr_nn (by positivity),
          ← ENNReal.ofReal_add (hC_nn 3) (mul_nonneg hb₃P0 hK_nn),
          ← ENNReal.ofReal_add (add_nonneg hr_nn (by positivity))
            (add_nonneg (hC_nn 3) (mul_nonneg hb₃P0 hK_nn))]
        refine ENNReal.ofReal_le_ofReal ?_
        have hK_eq : b₃P * K_ub = (4 / 3 : ℝ) * b₃P * c₁ + (4 / 3 : ℝ) * (b₃P * n₂) * H_ub := by
          dsimp only [K_ub]; ring
        have hb₃n₂_le : b₃P * n₂ ≤ 1 / 16 := (le_of_eq (by dsimp only [b₃P, n₂]; ring)).trans hmom3
        have hb₃c₁ : (4 / 3 : ℝ) * b₃P * c₁ ≤ (1 / 3 : ℝ) * c₁ :=
          mul_le_mul_of_nonneg_right (by linarith [show b₃P ≤ 1 / 4 from hmom2]) hc₁_nn
        have hb₃n₂H : (4 / 3 : ℝ) * (b₃P * n₂) * H_ub ≤ (1 / 12 : ℝ) * H_ub :=
          mul_le_mul_of_nonneg_right (by linarith) hH_nn
        dsimp only [H_ub, c₀, b₃P, n₂] at hK_eq hb₃c₁ hb₃n₂H ⊢
        linarith

end BlockMessageBound

end Papers.arxiv_2610_25391
