module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesc Molina, Albert Guillen i Fabregas,
   "Mismatch Capacity under Stochastic Decoding", arXiv:2604.17964 (v1),
   https://arxiv.org/abs/2604.17964. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_17964.ProbabilityLimits
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Probability.ProductMeasure

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Uniform Integrability of Mismatched Information Densities

Formalizes the second-moment criterion for `IsPMFSeqUniformIntegrable`, its bridge to Mathlib's
`MeasureTheory.UniformIntegrable` on the infinite product measure `Measure.infinitePi`, scaling
invariance of mismatched information densities, and Lemma 2 (Appendix B) of
Molina and Guillén i Fàbregas, *Mismatch Capacity under Stochastic Decoding* (`arXiv:2604.17964v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_17964.tsum_tail_abs_le_inv_mul_secondMoment`,
  `Papers.arxiv_2604_17964.isPMFSeqUniformIntegrable_of_secondMoment_bdd`,
  `Papers.arxiv_2604_17964.isPMFSeqUniformIntegrable_implies_uniformIntegrable`,
  `Papers.arxiv_2604_17964.uniformIntegrable_infinitePi_of_secondMoment_bdd`.
- `Papers.arxiv_2604_17964.real_sqrt_mul_log_sq_le`.
- `Papers.arxiv_2604_17964.prodMetric_const_mul`,
  `Papers.arxiv_2604_17964.mismatchedDenom_const_mul`,
  `Papers.arxiv_2604_17964.mismatchedInfoDensity_const_mul`,
  `Papers.arxiv_2604_17964.mismatchedInfoDensity_prodMetric_const_mul`,
  `Papers.arxiv_2604_17964.normMismatchDensityReal_prodMetric_const_mul`.
- `Papers.arxiv_2604_17964.secondMoment_normMismatchDensity_le`,
  `Papers.arxiv_2604_17964.lemma_UI_uniform`,
  `Papers.arxiv_2604_17964.lemma_UI`,
  `Papers.arxiv_2604_17964.lemma_UI_of_finite`,
  `Papers.arxiv_2604_17964.lemma_UI_uniformIntegrable`.

## Source correspondence

In `TIT_vsub.tex`:
- Appendix B: `isPMFSeqUniformIntegrable_of_secondMoment_bdd`,
  `real_sqrt_mul_log_sq_le`, `secondMoment_normMismatchDensity_le`.
- Section 4.C: `lemma_UI`, `lemma_UI_uniform`,
  `lemma_UI_uniformIntegrable`.

## Formalization Notes

- Appendix B (`TIT_vsub.tex`, line 788) asserts
  `E[q^n(\bar{X}^n, y^n)] ≥ q_★^n Pr[W^n(y^n | \bar{X}^n) > 0] ≥ q_★^n / |X|^n` for arbitrary
  input distributions `P_{X^n}`. That lower bound fails when `P_{X^n}` places arbitrarily small
  mass on the support of `W^n(y^n | ·)`. Instead, normalizing `q' = q / q_max` yields
  `E[q'^n(\bar{X}^n, y^n)] ≥ q_★^n P_{Y^n}(y^n)` on `W^n`-supported outputs and reduces the
  denominator contribution to `∑_{y^n} P_{Y^n}(y^n) (log P_{Y^n}(y^n))^2`, which is bounded
  uniformly in `n` and `P_{X^n}` by splitting at `P_{Y^n}(y^n) < |Y|^{-2n}` and applying
  `t^{1/2} (log t)^2 ≤ 16 e^{-2}`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2604_17964

/-! ### Second-moment criterion and Mathlib `UniformIntegrable` bridge -/

section SecondMomentCriteria

/-- Markov-type tail bound `∑' ω, μ(ω) 1_{|Z| ≥ K} |Z| ≤ K⁻¹ ∑' ω, μ(ω) Z²` for `K > 0`. -/
theorem tsum_tail_abs_le_inv_mul_secondMoment {α : Type*} (μ : PMF α) (Z : α → ℝ) {K : ℝ}
    (hK : 0 < K) (hL2 : Summable (fun ω ↦ (μ ω).toReal * (Z ω) ^ 2)) :
    (∑' ω : α, (μ ω).toReal * (if K ≤ |Z ω| then |Z ω| else 0)) ≤
      K⁻¹ * ∑' ω : α, (μ ω).toReal * (Z ω) ^ 2 := by
  have hpt : ∀ ω : α,
      (μ ω).toReal * (if K ≤ |Z ω| then |Z ω| else 0) ≤
        K⁻¹ * ((μ ω).toReal * (Z ω) ^ 2) := fun ω ↦ by
    by_cases h : K ≤ |Z ω|
    · simp only [h, ↓reduceIte]
      have hsq : |Z ω| ≤ K⁻¹ * (Z ω) ^ 2 := by
        have hmul : K * |Z ω| ≤ (Z ω) ^ 2 := by
          calc K * |Z ω| ≤ |Z ω| * |Z ω| :=
                mul_le_mul_of_nonneg_right h (abs_nonneg _)
            _ = (Z ω) ^ 2 := by rw [← sq, sq_abs]
        calc |Z ω| = K⁻¹ * (K * |Z ω|) := by rw [← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul]
          _ ≤ K⁻¹ * (Z ω) ^ 2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hK.le)
      calc (μ ω).toReal * |Z ω|
          ≤ (μ ω).toReal * (K⁻¹ * (Z ω) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
        _ = K⁻¹ * ((μ ω).toReal * (Z ω) ^ 2) := by ring
    · simp only [h, ↓reduceIte, mul_zero]
      exact mul_nonneg (inv_nonneg.mpr hK.le)
        (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
  have hsum_rhs : Summable (fun ω ↦ K⁻¹ * ((μ ω).toReal * (Z ω) ^ 2)) :=
    hL2.mul_left K⁻¹
  have hsum_lhs : Summable (fun ω ↦ (μ ω).toReal * (if K ≤ |Z ω| then |Z ω| else 0)) :=
    Summable.of_nonneg_of_le (fun ω ↦ by
      split_ifs <;> [exact mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _); simp])
      hpt hsum_rhs
  calc (∑' ω : α, (μ ω).toReal * (if K ≤ |Z ω| then |Z ω| else 0))
      ≤ ∑' ω : α, K⁻¹ * ((μ ω).toReal * (Z ω) ^ 2) := hsum_lhs.tsum_le_tsum hpt hsum_rhs
    _ = K⁻¹ * ∑' ω : α, (μ ω).toReal * (Z ω) ^ 2 := tsum_mul_left

/-- Uniformly bounded second moments imply `IsPMFSeqUniformIntegrable`. -/
theorem isPMFSeqUniformIntegrable_of_secondMoment_bdd {Ω : ℕ → Type*} (μ : ∀ n, PMF (Ω n))
    (Z : ∀ n, Ω n → ℝ) {C : ℝ}
    (hL2 : ∀ n : ℕ, Summable (fun ω ↦ (μ n ω).toReal * (Z n ω) ^ 2) ∧
      (∑' ω : Ω n, (μ n ω).toReal * (Z n ω) ^ 2) ≤ C) :
    IsPMFSeqUniformIntegrable μ Z := by
  rw [isPMFSeqUniformIntegrable_def]
  have hC0 : 0 ≤ C :=
    (tsum_nonneg fun ω ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg (Z 0 ω))).trans (hL2 0).2
  intro ε hε
  refine ⟨(C + 1) / ε, div_pos (by linarith) hε, fun n ↦ ?_⟩
  have hK : 0 < (C + 1) / ε := div_pos (by linarith) hε
  calc (∑' ω : Ω n, (μ n ω).toReal * (if (C + 1) / ε ≤ |Z n ω| then |Z n ω| else 0))
      ≤ ((C + 1) / ε)⁻¹ * ∑' ω : Ω n, (μ n ω).toReal * (Z n ω) ^ 2 :=
        tsum_tail_abs_le_inv_mul_secondMoment (μ n) (Z n) hK (hL2 n).1
    _ ≤ ((C + 1) / ε)⁻¹ * C :=
        mul_le_mul_of_nonneg_left (hL2 n).2 (inv_nonneg.mpr hK.le)
    _ = ε * (C / (C + 1)) := by rw [inv_div]; ring
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) hε.le
    _ = ε := mul_one ε

private lemma lintegral_comp_eval_pmf {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, DiscreteMeasurableSpace (Ω n)] (μ : ∀ n, PMF (Ω n)) (n : ℕ) (h : Ω n → ℝ≥0∞) :
    (∫⁻ ω : ∀ k, Ω k, h (ω n) ∂(Measure.infinitePi fun k ↦ (μ k).toMeasure)) =
      ∑' x : Ω n, μ n x * h x := by
  let ν : Measure (∀ k, Ω k) := Measure.infinitePi fun k ↦ (μ k).toMeasure
  have hmp : MeasurePreserving (Function.eval n) ν (μ n).toMeasure :=
    measurePreserving_eval_infinitePi (fun k ↦ (μ k).toMeasure) n
  have hev : (∫⁻ ω : ∀ k, Ω k, h (ω n) ∂ν) = ∫⁻ x : Ω n, h x ∂((μ n).toMeasure) := by
    rw [← hmp.map_eq, lintegral_map Measurable.of_discrete (measurable_pi_apply n)]
  rw [hev]
  calc (∫⁻ x : Ω n, h x ∂((μ n).toMeasure))
      = ∫⁻ x in (μ n).support, h x ∂((μ n).toMeasure) := by
          rw [PMF.restrict_toMeasure_support (μ n)]
    _ = ∑' x : (μ n).support, h x.1 * (μ n).toMeasure {x.1} :=
          lintegral_countable h (μ n).support_countable
    _ = ∑' x : (μ n).support, h x.1 * μ n x.1 := by
          refine tsum_congr fun x ↦ ?_
          rw [PMF.toMeasure_apply_singleton (μ n) x.1 (measurableSet_singleton x.1)]
    _ = ∑' x : Ω n, h x * μ n x := by
          refine tsum_subtype_eq_of_support_subset (f := fun x ↦ h x * μ n x) (fun x hx ↦ ?_)
          by_contra hx_supp
          have hx0 : μ n x = 0 := (μ n).apply_eq_zero_iff x |>.mpr hx_supp
          simp [hx0] at hx
    _ = ∑' x : Ω n, μ n x * h x := tsum_congr fun x ↦ mul_comm _ _

/-- Bridge from `IsPMFSeqUniformIntegrable` (with `L¹` summability) to Mathlib's
`MeasureTheory.UniformIntegrable` on the infinite product measure `Measure.infinitePi`. -/
theorem isPMFSeqUniformIntegrable_implies_uniformIntegrable
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, DiscreteMeasurableSpace (Ω n)]
    (μ : ∀ n, PMF (Ω n)) (Z : ∀ n, Ω n → ℝ)
    (hL1 : ∀ n : ℕ, Summable (fun ω ↦ (μ n ω).toReal * |Z n ω|))
    (hUI : IsPMFSeqUniformIntegrable μ Z) :
    MeasureTheory.UniformIntegrable (fun n (ω : ∀ k, Ω k) ↦ Z n (ω n)) 1
      (Measure.infinitePi fun n ↦ (μ n).toMeasure) := by
  let ν : Measure (∀ k, Ω k) := Measure.infinitePi fun k ↦ (μ k).toMeasure
  let f : ℕ → (∀ k, Ω k) → ℝ := fun n ω ↦ Z n (ω n)
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (f n) ν := fun n ↦
    (Measurable.of_discrete.comp (measurable_pi_apply n)).aestronglyMeasurable
  refine MeasureTheory.uniformIntegrable_of (p := 1) le_rfl ENNReal.one_ne_top hmeas ?_
  intro ε hε
  obtain ⟨ε', hε'0, hε'le⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ENNReal.ofReal ε' ≤ ε := by
    by_cases htop : ε = ⊤
    · subst htop; exact ⟨1, one_pos, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
  rw [isPMFSeqUniformIntegrable_def] at hUI
  obtain ⟨K, hK0, hK⟩ := hUI ε' hε'0
  let K₀ : ℝ≥0 := K.toNNReal
  have hK₀ : (K₀ : ℝ) = K := Real.coe_toNNReal K hK0.le
  refine ⟨K₀, fun n ↦ ?_⟩
  let g : Ω n → ℝ := { x : Ω n | K₀ ≤ ‖Z n x‖₊ }.indicator (Z n)
  have hind_eq : ({ ω : ∀ k, Ω k | K₀ ≤ ‖f n ω‖₊ }.indicator (f n)) = fun ω ↦ g (ω n) := by
    ext ω
    simp [f, g, Set.indicator_apply]
  have hmeas_g : AEStronglyMeasurable (fun ω ↦ g (ω n)) ν :=
    (Measurable.of_discrete (f := g).comp (measurable_pi_apply n)).aestronglyMeasurable
  rw [hind_eq, eLpNorm_one_eq_lintegral_eNorm hmeas_g,
    lintegral_comp_eval_pmf μ n (fun x ↦ ‖g x‖ₑ)]
  have hpt_eq : ∀ x : Ω n,
      μ n x * ‖g x‖ₑ =
        ENNReal.ofReal ((μ n x).toReal * (if K ≤ |Z n x| then |Z n x| else 0)) := fun x ↦ by
    have hcond : (x ∈ { x : Ω n | K₀ ≤ ‖Z n x‖₊ }) ↔ K ≤ |Z n x| := by
      simp [← NNReal.coe_le_coe, hK₀, Real.norm_eq_abs]
    have hnorm : ‖g x‖ₑ = ENNReal.ofReal (if K ≤ |Z n x| then |Z n x| else 0) := by
      by_cases hx : K ≤ |Z n x|
      · have hx' : x ∈ { x : Ω n | K₀ ≤ ‖Z n x‖₊ } := hcond.mpr hx
        simp only [hx, ↓reduceIte, show g x = Z n x from Set.indicator_of_mem hx' (Z n),
          Real.eNorm_eq_ofReal_abs]
      · have hx' : x ∉ { x : Ω n | K₀ ≤ ‖Z n x‖₊ } := fun h ↦ hx (hcond.mp h)
        simp only [hx, ↓reduceIte, show g x = 0 from Set.indicator_of_notMem hx' (Z n), eNorm_zero,
          ENNReal.ofReal_zero]
    conv_lhs =>
      rw [hnorm, ← ENNReal.ofReal_toReal ((μ n).apply_ne_top x),
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  simp_rw [hpt_eq]
  have hsum_tail : Summable (fun x : Ω n ↦
      (μ n x).toReal * (if K ≤ |Z n x| then |Z n x| else 0)) :=
    Summable.of_nonneg_of_le
      (fun x ↦ by split_ifs <;> [exact mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _); simp])
      (fun x ↦ mul_le_mul_of_nonneg_left
        (by split_ifs <;> [exact le_rfl; exact abs_nonneg _]) ENNReal.toReal_nonneg)
      (hL1 n)
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun x ↦ by split_ifs <;> [exact mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _); simp])
    hsum_tail]
  exact (ENNReal.ofReal_le_ofReal (hK n)).trans hε'le

/-- Uniformly bounded second moments yield Mathlib's `MeasureTheory.UniformIntegrable` on the
infinite product measure `Measure.infinitePi`. -/
theorem uniformIntegrable_infinitePi_of_secondMoment_bdd
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, DiscreteMeasurableSpace (Ω n)]
    (μ : ∀ n, PMF (Ω n)) (Z : ∀ n, Ω n → ℝ) {C : ℝ}
    (hL2 : ∀ n : ℕ, Summable (fun ω ↦ (μ n ω).toReal * (Z n ω) ^ 2) ∧
      (∑' ω : Ω n, (μ n ω).toReal * (Z n ω) ^ 2) ≤ C) :
    MeasureTheory.UniformIntegrable (fun n (ω : ∀ k, Ω k) ↦ Z n (ω n)) 1
      (Measure.infinitePi fun n ↦ (μ n).toMeasure) := by
  have hL1 : ∀ n : ℕ, Summable (fun ω ↦ (μ n ω).toReal * |Z n ω|) := fun n ↦ by
    have hpt : ∀ ω : Ω n, (μ n ω).toReal * |Z n ω| ≤
        (μ n ω).toReal + (μ n ω).toReal * (Z n ω) ^ 2 := fun ω ↦ by
      have habs : |Z n ω| ≤ 1 + (Z n ω) ^ 2 := by
        by_cases h1 : |Z n ω| ≤ 1
        · linarith [sq_nonneg (Z n ω)]
        · have h1' : 1 ≤ |Z n ω| := le_of_not_ge h1
          have hsq : |Z n ω| ≤ (Z n ω) ^ 2 := by
            calc |Z n ω| = 1 * |Z n ω| := (one_mul _).symm
              _ ≤ |Z n ω| * |Z n ω| := mul_le_mul_of_nonneg_right h1' (abs_nonneg _)
              _ = (Z n ω) ^ 2 := by rw [← sq, sq_abs]
          linarith
      calc (μ n ω).toReal * |Z n ω|
          ≤ (μ n ω).toReal * (1 + (Z n ω) ^ 2) :=
            mul_le_mul_of_nonneg_left habs ENNReal.toReal_nonneg
        _ = (μ n ω).toReal + (μ n ω).toReal * (Z n ω) ^ 2 := by ring
    have hsum_pmf : Summable (fun ω : Ω n ↦ (μ n ω).toReal) :=
      ENNReal.summable_toReal (μ n).tsum_coe_ne_top
    exact Summable.of_nonneg_of_le
      (fun ω ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
      hpt (hsum_pmf.add (hL2 n).1)
  exact isPMFSeqUniformIntegrable_implies_uniformIntegrable μ Z hL1
    (isPMFSeqUniformIntegrable_of_secondMoment_bdd μ Z hL2)

end SecondMomentCriteria

/-! ### Scalar logarithm bound and scaling invariance -/

section ScalarAndScaling

/-- Elementary bound `t^{1/2} (log t)^2 ≤ 16 e^{-2}` for `t ∈ (0, 1]`. -/
theorem real_sqrt_mul_log_sq_le (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t ^ (1 / 2 : ℝ) * (Real.log t) ^ 2 ≤ 16 * Real.exp (-2) := by
  let u : ℝ := -(1 / 4 : ℝ) * Real.log t
  have hlog_le : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht1
  have hu_nonneg : 0 ≤ u := by dsimp [u]; linarith
  have hlog_eq : Real.log t = -4 * u := by dsimp [u]; ring
  have hrpow_eq : t ^ (1 / 2 : ℝ) = (Real.exp (-u)) ^ 2 := by
    rw [Real.rpow_def_of_pos ht0, hlog_eq, ← Real.exp_nat_mul]
    congr 1; ring
  have h_add : u ≤ Real.exp (u - 1) := by
    have h := Real.add_one_le_exp (u - 1)
    linarith
  have hu_exp : u * Real.exp (-u) ≤ Real.exp (-1) := by
    have hexp_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
    calc u * Real.exp (-u)
        ≤ Real.exp (u - 1) * Real.exp (-u) := mul_le_mul_of_nonneg_right h_add hexp_pos.le
      _ = Real.exp ((u - 1) + (-u)) := (Real.exp_add (u - 1) (-u)).symm
      _ = Real.exp (-1) := by ring_nf
  have hsq : (u * Real.exp (-u)) ^ 2 ≤ Real.exp (-2) := by
    have h0 : 0 ≤ u * Real.exp (-u) := mul_nonneg hu_nonneg (Real.exp_pos _).le
    calc (u * Real.exp (-u)) ^ 2
        ≤ (Real.exp (-1)) ^ 2 := pow_le_pow_left₀ h0 hu_exp 2
      _ = Real.exp ((2 : ℕ) * (-1 : ℝ)) := (Real.exp_nat_mul (-1) 2).symm
      _ = Real.exp (-2) := by norm_num
  calc t ^ (1 / 2 : ℝ) * (Real.log t) ^ 2
      = (Real.exp (-u)) ^ 2 * (-4 * u) ^ 2 := by rw [hrpow_eq, hlog_eq]
    _ = 16 * (u * Real.exp (-u)) ^ 2 := by ring
    _ ≤ 16 * Real.exp (-2) := mul_le_mul_of_nonneg_left hsq (by norm_num)

variable {X Y : Type*}

/-- Positive constant scaling of a single-letter metric multiplies `prodMetric n` by `c ^ n`. -/
theorem prodMetric_const_mul (n : ℕ) (c : ℝ≥0) (q : StochasticMetric X Y)
    (x : Fin n → X) (y : Fin n → Y) :
    prodMetric n (fun a b ↦ c * q a b) x y = c ^ n * prodMetric n q x y := by
  simp [prodMetric_apply, Finset.prod_mul_distrib]

/-- Positive constant scaling of a metric pulls out of `mismatchedDenom`. -/
theorem mismatchedDenom_const_mul {α β : Type*} (P : PMF α) (c : ℝ≥0)
    (q : StochasticMetric α β) (y : β) :
    mismatchedDenom P (fun a b ↦ c * q a b) y = (c : ℝ≥0∞) * mismatchedDenom P q y := by
  simp_rw [mismatchedDenom_def, ENNReal.coe_mul, mul_left_comm (P _), ENNReal.tsum_mul_left]

/-- Scaling the metric by `c > 0` leaves `mismatchedInfoDensity` invariant. -/
theorem mismatchedInfoDensity_const_mul {α β : Type*} (P : PMF α) {c : ℝ≥0} (hc : 0 < c)
    (q : StochasticMetric α β) (x : α) (y : β) :
    mismatchedInfoDensity P (fun a b ↦ c * q a b) x y = mismatchedInfoDensity P q x y := by
  rw [mismatchedInfoDensity_def, mismatchedInfoDensity_def, mismatchedDenom_const_mul,
    ENNReal.coe_mul,
    ENNReal.mul_div_mul_left _ _ (ENNReal.coe_ne_zero.mpr hc.ne') ENNReal.coe_ne_top]

/-- Scaling the single-letter metric by `c > 0` leaves `mismatchedInfoDensity` of `prodMetric n`
invariant. -/
theorem mismatchedInfoDensity_prodMetric_const_mul (n : ℕ) (P : PMF (Fin n → X))
    {c : ℝ≥0} (hc : 0 < c) (q : StochasticMetric X Y) (x : Fin n → X) (y : Fin n → Y) :
    mismatchedInfoDensity P (prodMetric n (fun a b ↦ c * q a b)) x y =
      mismatchedInfoDensity P (prodMetric n q) x y := by
  have hfun : prodMetric n (fun a b ↦ c * q a b) = fun x' y' ↦ c ^ n * prodMetric n q x' y' := by
    funext x' y'; exact prodMetric_const_mul n c q x' y'
  rw [hfun]
  exact mismatchedInfoDensity_const_mul P (pow_pos hc n) (prodMetric n q) x y

/-- Scaling the single-letter metric by `c > 0` leaves `normMismatchDensityReal` of `prodMetric`
invariant. -/
theorem normMismatchDensityReal_prodMetric_const_mul {c : ℝ≥0} (hc : 0 < c)
    (q : StochasticMetric X Y) (P : InputDistSeq X) (n : ℕ) (z : (Fin n → X) × (Fin n → Y)) :
    normMismatchDensityReal (fun k ↦ prodMetric k (fun a b ↦ c * q a b)) P n z =
      normMismatchDensityReal (fun k ↦ prodMetric k q) P n z := by
  rw [normMismatchDensityReal_def, normMismatchDensityReal_def,
    mismatchedInfoDensity_prodMetric_const_mul n (P n) hc q z.1 z.2]

end ScalarAndScaling

/-! ### Uniform second-moment bound and `lemma:UI` for DMCs and product metrics -/

section LemmaUI

variable {X Y : Type*}

private lemma sq_le_sq_of_nonpos {u v : ℝ} (huv : u ≤ v) (hv : v ≤ 0) : v ^ 2 ≤ u ^ 2 := by
  have h0 : 0 ≤ -v := neg_nonneg.mpr hv
  have hle : -v ≤ -u := neg_le_neg huv
  calc v ^ 2 = (-v) ^ 2 := by ring
    _ ≤ (-u) ^ 2 := pow_le_pow_left₀ h0 hle 2
    _ = u ^ 2 := by ring

private lemma prodMetric_le_one_of_le_one (q' : StochasticMetric X Y) (hq1 : ∀ x y, q' x y ≤ 1)
    (n : ℕ) (x : Fin n → X) (y : Fin n → Y) : prodMetric n q' x y ≤ 1 := by
  rw [prodMetric_apply]
  exact Finset.prod_le_one (fun i _ ↦ hq1 (x i) (y i))

private lemma pow_le_prodMetric_of_dmcExtend_ne_zero (W : DiscreteChannel X Y)
    (q' : StochasticMetric X Y) (q_star : ℝ≥0) (hq_star : ∀ x y, W x y ≠ 0 → q_star ≤ q' x y)
    {n : ℕ} {x : Fin n → X} {y : Fin n → Y} (hw : dmcExtend n W x y ≠ 0) :
    q_star ^ n ≤ prodMetric n q' x y := by
  rw [dmcExtend_apply, PMF.pi_apply, Finset.prod_ne_zero_iff] at hw
  rw [prodMetric_apply]
  calc q_star ^ n = ∏ _i : Fin n, q_star := by simp
    _ ≤ ∏ i : Fin n, q' (x i) (y i) :=
      Finset.prod_le_prod fun i hi ↦ hq_star (x i) (y i) (hw i hi)

private lemma pow_mul_dmcExtend_le_prodMetric (W : DiscreteChannel X Y) (q' : StochasticMetric X Y)
    (q_star : ℝ≥0) (hq_star : ∀ x y, W x y ≠ 0 → q_star ≤ q' x y)
    (n : ℕ) (x : Fin n → X) (y : Fin n → Y) :
    (q_star : ℝ≥0∞) ^ n * dmcExtend n W x y ≤ (prodMetric n q' x y : ℝ≥0∞) := by
  by_cases hw : dmcExtend n W x y = 0
  · rw [hw, mul_zero]; exact zero_le
  · have hpow : (q_star : ℝ≥0∞) ^ n ≤ (prodMetric n q' x y : ℝ≥0∞) := by
      rw [← ENNReal.coe_pow]
      exact ENNReal.coe_le_coe.mpr (pow_le_prodMetric_of_dmcExtend_ne_zero W q' q_star hq_star hw)
    calc (q_star : ℝ≥0∞) ^ n * dmcExtend n W x y
        ≤ (q_star : ℝ≥0∞) ^ n * 1 :=
          mul_le_mul_of_nonneg_left ((dmcExtend n W x).coe_le_one y) bot_le
      _ = (q_star : ℝ≥0∞) ^ n := mul_one _
      _ ≤ (prodMetric n q' x y : ℝ≥0∞) := hpow

private lemma mismatchedDenom_ge_pow_mul_channelOutputPMF (W : DiscreteChannel X Y)
    (q' : StochasticMetric X Y) (q_star : ℝ≥0) (hq_star : ∀ x y, W x y ≠ 0 → q_star ≤ q' x y)
    (n : ℕ) (P : PMF (Fin n → X)) (y : Fin n → Y) :
    (q_star : ℝ≥0∞) ^ n * channelOutputPMF P (dmcExtend n W) y ≤
      mismatchedDenom P (prodMetric n q') y := by
  rw [channelOutputPMF_def, PMF.bind_apply, ← ENNReal.tsum_mul_left, mismatchedDenom_def]
  refine tsum_le_tsum fun x ↦ ?_
  calc (q_star : ℝ≥0∞) ^ n * (P x * dmcExtend n W x y)
      = P x * ((q_star : ℝ≥0∞) ^ n * dmcExtend n W x y) := by ring
    _ ≤ P x * (prodMetric n q' x y : ℝ≥0∞) :=
      mul_le_mul_of_nonneg_left (pow_mul_dmcExtend_le_prodMetric W q' q_star hq_star n x y) bot_le

private lemma mismatchedDenom_le_one_of_le_one (q' : StochasticMetric X Y) (hq1 : ∀ x y, q' x y ≤ 1)
    (n : ℕ) (P : PMF (Fin n → X)) (y : Fin n → Y) :
    mismatchedDenom P (prodMetric n q') y ≤ 1 := by
  rw [mismatchedDenom_def]
  calc (∑' x : Fin n → X, P x * (prodMetric n q' x y : ℝ≥0∞))
      ≤ ∑' x : Fin n → X, P x * 1 := tsum_le_tsum fun x ↦ by
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        exact ENNReal.coe_le_one_iff.mpr (prodMetric_le_one_of_le_one q' hq1 n x y)
    _ = 1 := by simp [P.tsum_coe]

private lemma normMismatchDensityReal_sq_le_of_joint_ne_zero
    (W : DiscreteChannel X Y) (q' : StochasticMetric X Y) (q_star : ℝ≥0)
    (hq_star_pos : 0 < q_star)
    (hq1 : ∀ x y, q' x y ≤ 1) (hq_star : ∀ x y, W x y ≠ 0 → q_star ≤ q' x y)
    (P : InputDistSeq X) {n : ℕ} (hn : 1 ≤ n) {x : Fin n → X} {y : Fin n → Y}
    (hjoint : channelJointPMF (P n) (dmcExtend n W) (x, y) ≠ 0) :
    (normMismatchDensityReal (fun k ↦ prodMetric k q') P n (x, y)) ^ 2 ≤
      6 * (Real.log (q_star : ℝ)) ^ 2 +
        4 * ((n : ℝ)⁻¹ ^ 2 *
          (Real.log (channelOutputPMF (P n) (dmcExtend n W) y).toReal) ^ 2) := by
  rw [channelJointPMF_apply] at hjoint
  have hwx : dmcExtend n W x y ≠ 0 := right_ne_zero_of_mul hjoint
  let a : ℝ≥0∞ := (prodMetric n q' x y : ℝ≥0∞)
  let b : ℝ≥0∞ := mismatchedDenom (P n) (prodMetric n q') y
  let py : ℝ≥0∞ := channelOutputPMF (P n) (dmcExtend n W) y
  have ha_ge : (q_star : ℝ≥0∞) ^ n ≤ a := by
    rw [← ENNReal.coe_pow]
    exact ENNReal.coe_le_coe.mpr (pow_le_prodMetric_of_dmcExtend_ne_zero W q' q_star hq_star hwx)
  have ha_le : a ≤ 1 :=
    ENNReal.coe_le_one_iff.mpr (prodMetric_le_one_of_le_one q' hq1 n x y)
  have hq_pow_pos : (0 : ℝ≥0∞) < (q_star : ℝ≥0∞) ^ n := by
    rw [← ENNReal.coe_pow]
    exact ENNReal.coe_pos.mpr (pow_pos hq_star_pos n)
  have ha0 : a ≠ 0 := (lt_of_lt_of_le hq_pow_pos ha_ge).ne'
  have ha_top : a ≠ ⊤ := ENNReal.coe_ne_top
  have hpy_pos : 0 < py := by
    have hle : P n x * dmcExtend n W x y ≤ py := by
      rw [show py = channelOutputPMF (P n) (dmcExtend n W) y from rfl,
        channelOutputPMF_def, PMF.bind_apply]
      exact le_tsum (fun x' ↦ P n x' * dmcExtend n W x' y) x
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hjoint) hle
  have hb_ge : (q_star : ℝ≥0∞) ^ n * py ≤ b :=
    mismatchedDenom_ge_pow_mul_channelOutputPMF W q' q_star hq_star n (P n) y
  have hb_le : b ≤ 1 := mismatchedDenom_le_one_of_le_one q' hq1 n (P n) y
  have hb0 : b ≠ 0 := (lt_of_lt_of_le (ENNReal.mul_pos hq_pow_pos.ne' hpy_pos.ne') hb_ge).ne'
  have hb_top : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hb_le
  have hdiv0 : a / b ≠ 0 := ENNReal.div_ne_zero.mpr ⟨ha0, hb_top⟩
  have hdiv_top : a / b ≠ ⊤ := ENNReal.div_ne_top ha_top hb0
  have ha_real_pos : 0 < a.toReal := ENNReal.toReal_pos ha0 ha_top
  have hb_real_pos : 0 < b.toReal := ENNReal.toReal_pos hb0 hb_top
  have hpy_real_pos : 0 < py.toReal :=
    ENNReal.toReal_pos hpy_pos.ne' ((channelOutputPMF (P n) (dmcExtend n W)).apply_ne_top y)
  have hlog_eq : (mismatchedInfoDensity (P n) (prodMetric n q') x y).toReal =
      Real.log a.toReal - Real.log b.toReal := by
    rw [mismatchedInfoDensity_def, ENNReal.log_pos_real hdiv0 hdiv_top, EReal.toReal_coe,
      ENNReal.toReal_div, Real.log_div ha_real_pos.ne' hb_real_pos.ne']
  have hq_real_pos : 0 < (q_star : ℝ) := NNReal.coe_pos.mpr hq_star_pos
  have ha_real_ge : (q_star : ℝ) ^ n ≤ a.toReal := by
    simpa [a] using ENNReal.toReal_mono ha_top ha_ge
  have ha_real_le : a.toReal ≤ 1 := by
    simpa [a] using ENNReal.toReal_mono ENNReal.one_ne_top ha_le
  have hloga_sq : (Real.log a.toReal) ^ 2 ≤ (n : ℝ) ^ 2 * (Real.log (q_star : ℝ)) ^ 2 := by
    have hlog_a_le : Real.log ((q_star : ℝ) ^ n) ≤ Real.log a.toReal :=
      Real.log_le_log (pow_pos hq_real_pos n) ha_real_ge
    have hlog_a_nonpos : Real.log a.toReal ≤ 0 := Real.log_nonpos ha_real_pos.le ha_real_le
    calc (Real.log a.toReal) ^ 2
        ≤ (Real.log ((q_star : ℝ) ^ n)) ^ 2 := sq_le_sq_of_nonpos hlog_a_le hlog_a_nonpos
      _ = ((n : ℝ) * Real.log (q_star : ℝ)) ^ 2 := by rw [Real.log_pow]
      _ = (n : ℝ) ^ 2 * (Real.log (q_star : ℝ)) ^ 2 := by ring
  have hb_real_ge : (q_star : ℝ) ^ n * py.toReal ≤ b.toReal := by
    have h := ENNReal.toReal_mono hb_top hb_ge
    simpa [ENNReal.toReal_mul] using h
  have hb_real_le : b.toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hb_le
  have hlogb_sq : (Real.log b.toReal) ^ 2 ≤
      2 * (n : ℝ) ^ 2 * (Real.log (q_star : ℝ)) ^ 2 + 2 * (Real.log py.toReal) ^ 2 := by
    have hlog_b_le : Real.log ((q_star : ℝ) ^ n * py.toReal) ≤ Real.log b.toReal :=
      Real.log_le_log (mul_pos (pow_pos hq_real_pos n) hpy_real_pos) hb_real_ge
    have hlog_b_nonpos : Real.log b.toReal ≤ 0 := Real.log_nonpos hb_real_pos.le hb_real_le
    have hlog_prod : Real.log ((q_star : ℝ) ^ n * py.toReal) =
        (n : ℝ) * Real.log (q_star : ℝ) + Real.log py.toReal := by
      rw [Real.log_mul (pow_pos hq_real_pos n).ne' hpy_real_pos.ne', Real.log_pow]
    have hsq1 : (Real.log b.toReal) ^ 2 ≤
        ((n : ℝ) * Real.log (q_star : ℝ) + Real.log py.toReal) ^ 2 := by
      rw [← hlog_prod]
      exact sq_le_sq_of_nonpos hlog_b_le hlog_b_nonpos
    nlinarith [sq_nonneg ((n : ℝ) * Real.log (q_star : ℝ) - Real.log py.toReal)]
  have hsq_diff : (Real.log a.toReal - Real.log b.toReal) ^ 2 ≤
      6 * (n : ℝ) ^ 2 * (Real.log (q_star : ℝ)) ^ 2 + 4 * (Real.log py.toReal) ^ 2 := by
    have h1 : (Real.log a.toReal - Real.log b.toReal) ^ 2 ≤
        2 * (Real.log a.toReal) ^ 2 + 2 * (Real.log b.toReal) ^ 2 := by
      nlinarith [sq_nonneg (Real.log a.toReal + Real.log b.toReal)]
    linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnorm_eq : (normMismatchDensityReal (fun k ↦ prodMetric k q') P n (x, y)) ^ 2 =
      (n : ℝ)⁻¹ ^ 2 * (Real.log a.toReal - Real.log b.toReal) ^ 2 := by
    rw [normMismatchDensityReal_def, hlog_eq, mul_pow]
  rw [hnorm_eq]
  calc (n : ℝ)⁻¹ ^ 2 * (Real.log a.toReal - Real.log b.toReal) ^ 2
      ≤ (n : ℝ)⁻¹ ^ 2 *
          (6 * (n : ℝ) ^ 2 * (Real.log (q_star : ℝ)) ^ 2 + 4 * (Real.log py.toReal) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq_diff (sq_nonneg _)
    _ = 6 * (Real.log (q_star : ℝ)) ^ 2 +
          4 * ((n : ℝ)⁻¹ ^ 2 * (Real.log py.toReal) ^ 2) := by
        have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
        field_simp

private lemma sum_toReal_mul_log_sq_le [Fintype Y] [Nonempty Y] (n : ℕ)
    (ν : PMF (Fin n → Y)) :
    (∑ y : Fin n → Y, (ν y).toReal * (Real.log (ν y).toReal) ^ 2) ≤
      16 * Real.exp (-2) + 4 * (n : ℝ) ^ 2 * (Real.log (Fintype.card Y : ℝ)) ^ 2 := by
  let M : ℝ := (Fintype.card Y : ℝ)
  have hM_ge : 1 ≤ M := Nat.one_le_cast.mpr Fintype.card_pos
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  have hM_ne : M ≠ 0 := hM_pos.ne'
  have hpt : ∀ y : Fin n → Y,
      (ν y).toReal * (Real.log (ν y).toReal) ^ 2 ≤
        M⁻¹ ^ n * (16 * Real.exp (-2)) +
          (ν y).toReal * (4 * (n : ℝ) ^ 2 * (Real.log M) ^ 2) := fun y ↦ by
    have hpy_nonneg : 0 ≤ (ν y).toReal := ENNReal.toReal_nonneg
    have hpy_le_one : (ν y).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ν.coe_le_one y)
    by_cases hpy0 : (ν y).toReal = 0
    · rw [hpy0, zero_mul, zero_mul, add_zero]
      exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hM_pos.le) n)
        (mul_nonneg (by norm_num) (Real.exp_pos (-2)).le)
    · have hpy_pos : 0 < (ν y).toReal := lt_of_le_of_ne hpy_nonneg (Ne.symm hpy0)
      by_cases hlt : (ν y).toReal < M⁻¹ ^ (2 * n)
      · have hsqrt : (ν y).toReal ^ (1 / 2 : ℝ) ≤ M⁻¹ ^ n := by
          have h1 : (ν y).toReal ^ (1 / 2 : ℝ) ≤ (M⁻¹ ^ (2 * n)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hpy_nonneg hlt.le (by positivity)
          have h2 : (M⁻¹ ^ (2 * n)) ^ (1 / 2 : ℝ) = M⁻¹ ^ n := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hM_pos.le),
              ← Real.rpow_natCast]
            congr 1
            push_cast
            ring
          exact h1.trans_eq h2
        have hsplit : (ν y).toReal * (Real.log (ν y).toReal) ^ 2 =
            (ν y).toReal ^ (1 / 2 : ℝ) *
              ((ν y).toReal ^ (1 / 2 : ℝ) * (Real.log (ν y).toReal) ^ 2) := by
          rw [← mul_assoc, ← Real.rpow_add hpy_pos]
          norm_num
        have hbd1 : (ν y).toReal ^ (1 / 2 : ℝ) * (Real.log (ν y).toReal) ^ 2 ≤
            16 * Real.exp (-2) :=
          real_sqrt_mul_log_sq_le (ν y).toReal hpy_pos hpy_le_one
        have hbd : (ν y).toReal * (Real.log (ν y).toReal) ^ 2 ≤
            M⁻¹ ^ n * (16 * Real.exp (-2)) := by
          rw [hsplit]
          exact mul_le_mul hsqrt hbd1 (mul_nonneg (Real.rpow_nonneg hpy_nonneg _) (sq_nonneg _))
            (pow_nonneg (inv_nonneg.mpr hM_pos.le) n)
        have hrem : 0 ≤ (ν y).toReal * (4 * (n : ℝ) ^ 2 * (Real.log M) ^ 2) := by positivity
        linarith
      · have hge : M⁻¹ ^ (2 * n) ≤ (ν y).toReal := le_of_not_gt hlt
        have hlog_ge : Real.log (M⁻¹ ^ (2 * n)) ≤ Real.log (ν y).toReal :=
          Real.log_le_log (pow_pos (inv_pos.mpr hM_pos) (2 * n)) hge
        have hlog_nonpos : Real.log (ν y).toReal ≤ 0 := Real.log_nonpos hpy_nonneg hpy_le_one
        have hlog_pow : Real.log (M⁻¹ ^ (2 * n)) = -(2 * (n : ℝ) * Real.log M) := by
          rw [Real.log_pow, Real.log_inv]
          push_cast
          ring
        have hsq : (Real.log (ν y).toReal) ^ 2 ≤ 4 * (n : ℝ) ^ 2 * (Real.log M) ^ 2 := by
          calc (Real.log (ν y).toReal) ^ 2
              ≤ (Real.log (M⁻¹ ^ (2 * n))) ^ 2 := sq_le_sq_of_nonpos hlog_ge hlog_nonpos
            _ = (-(2 * (n : ℝ) * Real.log M)) ^ 2 := by rw [hlog_pow]
            _ = 4 * (n : ℝ) ^ 2 * (Real.log M) ^ 2 := by ring
        have hbd : (ν y).toReal * (Real.log (ν y).toReal) ^ 2 ≤
            (ν y).toReal * (4 * (n : ℝ) ^ 2 * (Real.log M) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hpy_nonneg
        have hrem : 0 ≤ M⁻¹ ^ n * (16 * Real.exp (-2)) :=
          mul_nonneg (pow_nonneg (inv_nonneg.mpr hM_pos.le) n)
            (mul_nonneg (by norm_num) (Real.exp_pos (-2)).le)
        linarith
  calc (∑ y : Fin n → Y, (ν y).toReal * (Real.log (ν y).toReal) ^ 2)
      ≤ ∑ y : Fin n → Y, (M⁻¹ ^ n * (16 * Real.exp (-2)) +
          (ν y).toReal * (4 * (n : ℝ) ^ 2 * (Real.log M) ^ 2)) :=
        Finset.sum_le_sum fun y _ ↦ hpt y
    _ = (∑ _y : Fin n → Y, M⁻¹ ^ n * (16 * Real.exp (-2))) +
          (∑ y : Fin n → Y, (ν y).toReal * (4 * (n : ℝ) ^ 2 * (Real.log M) ^ 2)) :=
        Finset.sum_add_distrib
    _ = (Fintype.card (Fin n → Y) : ℝ) * (M⁻¹ ^ n * (16 * Real.exp (-2))) +
          (∑ y : Fin n → Y, (ν y).toReal) * (4 * (n : ℝ) ^ 2 * (Real.log M) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul]
    _ = (M ^ n * M⁻¹ ^ n) * (16 * Real.exp (-2)) +
          1 * (4 * (n : ℝ) ^ 2 * (Real.log M) ^ 2) := by
        rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ν.sum_toReal_eq_one]
        ring
    _ = 16 * Real.exp (-2) + 4 * (n : ℝ) ^ 2 * (Real.log M) ^ 2 := by
        rw [← mul_pow, mul_inv_cancel₀ hM_ne, one_pow, one_mul, one_mul]

/-- Uniform second-moment bound on `normMismatchDensityReal` for a discrete memoryless channel `W`
and bounded product metric `q` positive on `W`-supported transitions, independent of `n` and `P`. -/
theorem secondMoment_normMismatchDensity_le [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y) (q_max : ℝ≥0)
    (hq_bdd : ∀ x y, q x y ≤ q_max) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : InputDistSeq X) (n : ℕ),
      (∑' z : (Fin n → X) × (Fin n → Y),
        (channelJointPMF (P n) (dmcExtend n W) z).toReal *
          (normMismatchDensityReal (fun k ↦ prodMetric k q) P n z) ^ 2) ≤ C := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  let x₀ : X := Classical.arbitrary X
  obtain ⟨y₀, hy₀⟩ := (W x₀).support_nonempty
  have hy₀_ne : W x₀ y₀ ≠ 0 := (W x₀).mem_support_iff y₀ |>.mp hy₀
  have hq_max_pos : 0 < q_max := lt_of_lt_of_le (hq_pos x₀ y₀ hy₀_ne) (hq_bdd x₀ y₀)
  let q' : StochasticMetric X Y := fun x y ↦ q_max⁻¹ * q x y
  have hq'1 : ∀ x y, q' x y ≤ 1 := fun x y ↦ by
    dsimp [q']
    calc q_max⁻¹ * q x y ≤ q_max⁻¹ * q_max := mul_le_mul_of_nonneg_left (hq_bdd x y) zero_le
      _ = 1 := inv_mul_cancel₀ hq_max_pos.ne'
  let S : Finset (X × Y) := Finset.univ.filter (fun p : X × Y ↦ W p.1 p.2 ≠ 0)
  have hS_ne : S.Nonempty := ⟨(x₀, y₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₀_ne⟩⟩
  let q_star : ℝ≥0 := S.inf' hS_ne (fun p ↦ q' p.1 p.2)
  have hq_star_pos : 0 < q_star := by
    rw [Finset.lt_inf'_iff]
    intro p hp
    have hwp : W p.1 p.2 ≠ 0 := (Finset.mem_filter.mp hp).2
    exact mul_pos (inv_pos.mpr hq_max_pos) (hq_pos p.1 p.2 hwp)
  have hq_star : ∀ x y, W x y ≠ 0 → q_star ≤ q' x y := fun x y hxy ↦
    Finset.inf'_le (fun p : X × Y ↦ q' p.1 p.2)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (x, y), hxy⟩)
  let C : ℝ := 6 * (Real.log (q_star : ℝ)) ^ 2 + 64 * Real.exp (-2) +
    16 * (Real.log (Fintype.card Y : ℝ)) ^ 2
  have hC0 : 0 ≤ C := by
    dsimp [C]
    have hexp : 0 ≤ Real.exp (-2) := (Real.exp_pos (-2)).le
    positivity
  refine ⟨C, hC0, fun P n ↦ ?_⟩
  rw [tsum_fintype]
  by_cases hn0 : n = 0
  · subst hn0
    have hzero : ∀ z : (Fin 0 → X) × (Fin 0 → Y),
        normMismatchDensityReal (fun k ↦ prodMetric k q) P 0 z = 0 := fun z ↦ by
      rw [normMismatchDensityReal_def, Nat.cast_zero, inv_zero, zero_mul]
    simp_rw [hzero]
    simpa using hC0
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    let Wn := dmcExtend n W
    let PYn := channelOutputPMF (P n) Wn
    have hnorm_eq : ∀ z : (Fin n → X) × (Fin n → Y),
        normMismatchDensityReal (fun k ↦ prodMetric k q) P n z =
          normMismatchDensityReal (fun k ↦ prodMetric k q') P n z := fun z ↦
      (normMismatchDensityReal_prodMetric_const_mul (inv_pos.mpr hq_max_pos) q P n z).symm
    simp_rw [hnorm_eq]
    have hpt : ∀ z : (Fin n → X) × (Fin n → Y),
        (channelJointPMF (P n) Wn z).toReal *
            (normMismatchDensityReal (fun k ↦ prodMetric k q') P n z) ^ 2 ≤
          (channelJointPMF (P n) Wn z).toReal * (6 * (Real.log (q_star : ℝ)) ^ 2 +
            4 * ((n : ℝ)⁻¹ ^ 2 * (Real.log (PYn z.2).toReal) ^ 2)) := fun z ↦ by
      by_cases hz : channelJointPMF (P n) Wn z = 0
      · simp [hz]
      · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        exact normMismatchDensityReal_sq_le_of_joint_ne_zero W q' q_star hq_star_pos
          hq'1 hq_star P hn hz
    calc (∑ z : (Fin n → X) × (Fin n → Y),
            (channelJointPMF (P n) Wn z).toReal *
              (normMismatchDensityReal (fun k ↦ prodMetric k q') P n z) ^ 2)
        ≤ ∑ z : (Fin n → X) × (Fin n → Y),
            (channelJointPMF (P n) Wn z).toReal * (6 * (Real.log (q_star : ℝ)) ^ 2 +
              4 * ((n : ℝ)⁻¹ ^ 2 * (Real.log (PYn z.2).toReal) ^ 2)) :=
          Finset.sum_le_sum fun z _ ↦ hpt z
      _ = (∑ z : (Fin n → X) × (Fin n → Y),
            (channelJointPMF (P n) Wn z).toReal * (6 * (Real.log (q_star : ℝ)) ^ 2)) +
          ∑ z : (Fin n → X) × (Fin n → Y),
            (channelJointPMF (P n) Wn z).toReal *
              (4 * ((n : ℝ)⁻¹ ^ 2 * (Real.log (PYn z.2).toReal) ^ 2)) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
      _ = 6 * (Real.log (q_star : ℝ)) ^ 2 +
          4 * (n : ℝ)⁻¹ ^ 2 * ∑ y : Fin n → Y, (PYn y).toReal * (Real.log (PYn y).toReal) ^ 2 := by
          congr 1
          · rw [← Finset.sum_mul, (channelJointPMF (P n) Wn).sum_toReal_eq_one, one_mul]
          · rw [Fintype.sum_prod_type, Finset.sum_comm]
            have hcol : ∀ y : Fin n → Y,
                (∑ x : Fin n → X, (channelJointPMF (P n) Wn (x, y)).toReal *
                  (4 * ((n : ℝ)⁻¹ ^ 2 * (Real.log (PYn y).toReal) ^ 2))) =
                  4 * (n : ℝ)⁻¹ ^ 2 * ((PYn y).toReal * (Real.log (PYn y).toReal) ^ 2) :=
              fun y ↦ by
                rw [← Finset.sum_mul]
                have hm : (∑ x : Fin n → X, (channelJointPMF (P n) Wn (x, y)).toReal) =
                    (PYn y).toReal := by
                  simp_rw [channelJointPMF_apply, ENNReal.toReal_mul,
                    ← toReal_channelOutputPMF_apply]
                  rfl
                rw [hm]; ring
            simp_rw [hcol, ← Finset.mul_sum]
      _ ≤ 6 * (Real.log (q_star : ℝ)) ^ 2 +
          4 * (n : ℝ)⁻¹ ^ 2 *
            (16 * Real.exp (-2) + 4 * (n : ℝ) ^ 2 * (Real.log (Fintype.card Y : ℝ)) ^ 2) := by
          gcongr
          exact sum_toReal_mul_log_sq_le n PYn
      _ = 6 * (Real.log (q_star : ℝ)) ^ 2 + (n : ℝ)⁻¹ ^ 2 * (64 * Real.exp (-2)) +
          16 * (Real.log (Fintype.card Y : ℝ)) ^ 2 := by
          have hn0_real : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
          field_simp
          ring
      _ ≤ C := by
          have hn_inv_le : (n : ℝ)⁻¹ ^ 2 ≤ 1 := by
            have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
            have hinv : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
            have hsq : (n : ℝ)⁻¹ ^ 2 ≤ 1 ^ 2 :=
              pow_le_pow_left₀ (inv_nonneg.mpr (Nat.cast_nonneg n)) hinv 2
            simpa using hsq
          have hexp : 0 ≤ 64 * Real.exp (-2) := mul_nonneg (by norm_num) (Real.exp_pos (-2)).le
          have hmul : (n : ℝ)⁻¹ ^ 2 * (64 * Real.exp (-2)) ≤ 1 * (64 * Real.exp (-2)) :=
            mul_le_mul_of_nonneg_right hn_inv_le hexp
          dsimp [C]
          linarith

/-- Uniform `IsPMFSeqUniformIntegrable` bound across all input distribution sequences `P`
simultaneously. -/
theorem lemma_UI_uniform [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y) (q_max : ℝ≥0)
    (hq_bdd : ∀ x y, q x y ≤ q_max) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) :
    ∀ ε > (0 : ℝ), ∃ K > (0 : ℝ), ∀ (P : InputDistSeq X) (n : ℕ),
      (∑' z : (Fin n → X) × (Fin n → Y),
        (channelJointPMF (P n) (dmcExtend n W) z).toReal *
          (if K ≤ |normMismatchDensityReal (fun k ↦ prodMetric k q) P n z|
           then |normMismatchDensityReal (fun k ↦ prodMetric k q) P n z| else 0)) ≤ ε := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  obtain ⟨C, hC0, hC⟩ := secondMoment_normMismatchDensity_le W q q_max hq_bdd hq_pos
  intro ε hε
  have hK : 0 < (C + 1) / ε := div_pos (by linarith) hε
  refine ⟨(C + 1) / ε, hK, fun P n ↦ ?_⟩
  calc (∑' z : (Fin n → X) × (Fin n → Y),
          (channelJointPMF (P n) (dmcExtend n W) z).toReal *
            (if (C + 1) / ε ≤ |normMismatchDensityReal (fun k ↦ prodMetric k q) P n z|
             then |normMismatchDensityReal (fun k ↦ prodMetric k q) P n z| else 0))
      ≤ ((C + 1) / ε)⁻¹ *
          ∑' z : (Fin n → X) × (Fin n → Y),
            (channelJointPMF (P n) (dmcExtend n W) z).toReal *
              (normMismatchDensityReal (fun k ↦ prodMetric k q) P n z) ^ 2 :=
        tsum_tail_abs_le_inv_mul_secondMoment (channelJointPMF (P n) (dmcExtend n W))
          (normMismatchDensityReal (fun k ↦ prodMetric k q) P n) hK
          (hasSum_fintype _).summable
    _ ≤ ((C + 1) / ε)⁻¹ * C :=
        mul_le_mul_of_nonneg_left (hC P n) (inv_nonneg.mpr hK.le)
    _ = ε * (C / (C + 1)) := by rw [inv_div]; ring
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) hε.le
    _ = ε := mul_one ε

/-- **Lemma 2**: for a discrete memoryless channel `W` and bounded metric `q`
positive whenever `W(y | x) > 0`, the normalized mismatched information densities are uniformly
integrable and finite on the joint support for every input distribution sequence `P`. -/
theorem lemma_UI [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y) (q_max : ℝ≥0)
    (hq_bdd : ∀ x y, q x y ≤ q_max) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y)
    (P : InputDistSeq X) :
    IsNormMismatchUI (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q) P := by
  rw [isNormMismatchUI_def]
  refine ⟨?_, ?_⟩
  · intro n _hn x y hjoint
    have hwx : dmcExtend n W x y ≠ 0 := right_ne_zero_of_mul hjoint
    rw [dmcExtend_apply, PMF.pi_apply, Finset.prod_ne_zero_iff] at hwx
    refine ⟨?_, ?_⟩
    · rw [prodMetric_apply, Finset.prod_ne_zero_iff]
      intro i hi
      exact (hq_pos (x i) (y i) (hwx i hi)).ne'
    · have hle : mismatchedDenom (P n) (prodMetric n q) y ≤ ((q_max ^ n : ℝ≥0) : ℝ≥0∞) := by
        rw [mismatchedDenom_def]
        calc (∑' x' : Fin n → X, P n x' * (prodMetric n q x' y : ℝ≥0∞))
            ≤ ∑' x' : Fin n → X, P n x' * ((q_max ^ n : ℝ≥0) : ℝ≥0∞) := tsum_le_tsum fun x' ↦ by
              refine mul_le_mul_of_nonneg_left ?_ bot_le
              refine ENNReal.coe_le_coe.mpr ?_
              rw [prodMetric_apply]
              calc (∏ i : Fin n, q (x' i) (y i))
                  ≤ ∏ _i : Fin n, q_max := Finset.prod_le_prod fun i _ ↦ hq_bdd _ _
                _ = q_max ^ n := by simp
          _ = ((q_max ^ n : ℝ≥0) : ℝ≥0∞) := by
              rw [ENNReal.tsum_mul_right, (P n).tsum_coe, one_mul]
      exact ne_top_of_le_ne_top ENNReal.coe_ne_top hle
  · rw [isPMFSeqUniformIntegrable_def]
    intro ε hε
    obtain ⟨K, hK0, hK⟩ := lemma_UI_uniform W q q_max hq_bdd hq_pos ε hε
    exact ⟨K, hK0, fun n ↦ hK P n⟩

/-- Finite-alphabet corollary of `lemma_UI` deriving the upper bound `q_max` automatically. -/
theorem lemma_UI_of_finite [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) (P : InputDistSeq X) :
    IsNormMismatchUI (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q) P := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  exact lemma_UI W q (Finset.univ.sup fun p : X × Y ↦ q p.1 p.2)
    (fun x y ↦ Finset.le_sup (f := fun p : X × Y ↦ q p.1 p.2) (Finset.mem_univ (x, y))) hq_pos P

/-- Mathlib `MeasureTheory.UniformIntegrable` form of Lemma 2 on the infinite
product measure `Measure.infinitePi` of the joint laws `(P_n \ltimes W^n)`. -/
theorem lemma_UI_uniformIntegrable [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y) (q_max : ℝ≥0)
    (hq_bdd : ∀ x y, q x y ≤ q_max) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y)
    (P : InputDistSeq X)
    [∀ n, MeasurableSpace ((Fin n → X) × (Fin n → Y))]
    [∀ n, DiscreteMeasurableSpace ((Fin n → X) × (Fin n → Y))] :
    MeasureTheory.UniformIntegrable
      (fun n (ω : ∀ k, (Fin k → X) × (Fin k → Y)) ↦
        normMismatchDensityReal (fun k ↦ prodMetric k q) P n (ω n))
      1
      (Measure.infinitePi fun n ↦ (channelJointPMF (P n) (dmcExtend n W)).toMeasure) := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  obtain ⟨C, _, hC⟩ := secondMoment_normMismatchDensity_le W q q_max hq_bdd hq_pos
  exact uniformIntegrable_infinitePi_of_secondMoment_bdd
    (fun n ↦ channelJointPMF (P n) (dmcExtend n W))
    (normMismatchDensityReal (fun k ↦ prodMetric k q) P)
    (fun n ↦ ⟨(hasSum_fintype _).summable, hC P n⟩)

end LemmaUI

end Papers.arxiv_2604_17964
