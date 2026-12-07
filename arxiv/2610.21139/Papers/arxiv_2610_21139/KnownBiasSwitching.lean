module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swati Gupta, Tianjiao Li, "When is a better
   LLM worth paying for? Stochastic Optimization with Switching Mixed-Fidelity Oracles",
   arXiv:2610.21139v1, https://arxiv.org/abs/2610.21139. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2610_21139.MixedFidelityOracle

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Cost-Aware Oracle Switching with Known Bias, Tight Separations, and Break-Even Prices

Formalization of Sections 3–4 and Appendix A.2 of Gupta & Li, `arXiv:2610.21139v1`
(`main_arXiv.tex`):
- **Section 3 (`def:contraction-routine`, `alg:known`, `prop:known-restart`)**:
  `IsDistanceContractionSubroutine`, `isDistanceContractionSubroutine_of_pointwise_affine`,
  `StageSpace`, `stageProdMeasure`, `admissibleOracles`, `selectKnownBiasOracle`, `knownBiasIter`,
  `knownBias_stagewise_convergence`, `knownBias_eps_convergence`, `adaptiveStageCost`,
  `bestFixedStageCost`, `adaptiveStageCost_le_bestFixedStageCost`,
  `selectKnownBiasOracle_cost_eq_inf'`, `sum_knownBias_selected_cost_eq_sum_inf'`,
  `sum_knownBias_selected_cost_eq_adaptiveStageCost`.
- **Section 4 (`sec:when-pay`, `rem:domination`, `eq:breakeven-price`, `eq:breakeven-sge`)**:
  `sgeBiasAdm`, `sgeBiasRadius`, `sgeCoarseCost`, `sgeFineCoeff`, `sgeComplexity`, `sgeStageCost`,
  `sge_domination`, `sge_strict_domination`, `sgeStageCost_lt_of_strict_domination`,
  `breakEvenPrice`, `price_competitive_iff_le_breakEvenPrice`, `sgeBreakEvenPrice`,
  `sgePairwiseBreakEvenPrice`, `sgeBreakEvenPrice_eq_inf'_pairwise`, `sgeBreakEvenPrice_fine`.
- **Section 3.2 & Appendix A.2 (`corollary_known`)**: `twoPieceCost`, `twoPieceAdapCost`,
  `twoPieceFixedCost`, `sgeStageCost_eq_twoPieceCost`, `sge_bestFixed_cost_le`,
  `sge_bestFixed_cost_le_log`, `twoPiece_separation_two_oracle`, `sge_separation_two_oracle`,
  `twoPiece_fixed_le_ratio_adap`, `sge_separation_two_oracle_eps`, `sge_fixed_le_ratio_adap`.

## Formalization notes
None.
-/

public section
namespace Papers.arxiv_2610_21139
open MeasureTheory Set
universe u

/-! ### 1. Distance-contraction subroutines (Definition 1) -/

/-- A valid distance-contraction subroutine (Definition 1):
`T R lam ≥ 0` for `R > 0`, `contract lam · R ·` is jointly measurable and preserves `X`, and for
every admissible oracle `lam` at `R > 0` and independent `X`-valued `L²`-integrable random input
`Y` with `E‖Y - xStar‖² ≤ R²`, the output is `L²`-integrable on `μin.prod νs` with
`E‖Y⁺ - xStar‖² ≤ R² / 2`. -/
structure IsDistanceContractionSubroutine {d : ℕ} {ι : Type*} {Ωs : Type u} [MeasurableSpace Ωs]
    (νs : Measure Ωs) (X : Set (EuclideanSpace ℝ (Fin d)))
    (xStar : EuclideanSpace ℝ (Fin d)) (bias : ι → ℝ) (admC : ℝ → ℝ → Prop) (T : ℝ → ι → ℝ)
    (contract : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωs → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Nonnegativity of the complexity bound at positive target radii. -/
  complexity_nonneg : ∀ lam R, 0 < R → 0 ≤ T R lam
  /-- Joint measurability of the transition map in `(y, ω)`. -/
  measurable_uncurry : ∀ lam R, Measurable (Function.uncurry fun y ω ↦ contract lam y R ω)
  /-- Feasibility preservation `y ∈ X → contract lam y R ω ∈ X`. -/
  mem_X : ∀ lam y R ω, y ∈ X → contract lam y R ω ∈ X
  /-- Random-input `L²` contraction on `μin.prod νs` whenever `admC R (bias lam)` holds. -/
  contract_bound : ∀ lam R, 0 < R → admC R (bias lam) →
    ∀ {Ωin : Type u} [MeasurableSpace Ωin] (μin : Measure Ωin) [IsProbabilityMeasure μin]
      (Y : Ωin → EuclideanSpace ℝ (Fin d)),
      Measurable Y → (∀ ω, Y ω ∈ X) →
      Integrable (fun ω ↦ ‖Y ω - xStar‖ ^ 2) μin → (∫ ω, ‖Y ω - xStar‖ ^ 2 ∂μin ≤ R ^ 2) →
      Integrable (fun p : Ωin × Ωs ↦ ‖contract lam (Y p.1) R p.2 - xStar‖ ^ 2) (μin.prod νs) ∧
        ∫ p : Ωin × Ωs, ‖contract lam (Y p.1) R p.2 - xStar‖ ^ 2 ∂(μin.prod νs) ≤ R ^ 2 / 2

/-- Fubini/Tonelli bridge: a jointly measurable `X`-invariant kernel satisfying a pointwise affine
`L²` bound `∫ ω, ‖contract lam y R ω - xStar‖² ∂νs ≤ a ‖y - xStar‖² + b` (`0 ≤ a`,
`a * R² + b ≤ R² / 2`) satisfies `IsDistanceContractionSubroutine`. -/
theorem isDistanceContractionSubroutine_of_pointwise_affine {d : ℕ} {ι : Type*} {Ωs : Type u}
    [MeasurableSpace Ωs] {νs : Measure Ωs} [IsProbabilityMeasure νs]
    {X : Set (EuclideanSpace ℝ (Fin d))} {xStar : EuclideanSpace ℝ (Fin d)}
    {bias : ι → ℝ} {admC : ℝ → ℝ → Prop} {T : ℝ → ι → ℝ}
    {contract : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωs → EuclideanSpace ℝ (Fin d)}
    (hT : ∀ lam R, 0 < R → 0 ≤ T R lam)
    (hmeas : ∀ lam R, Measurable (Function.uncurry fun y ω ↦ contract lam y R ω))
    (hmem : ∀ lam y R ω, y ∈ X → contract lam y R ω ∈ X)
    (hpt : ∀ lam R, 0 < R → admC R (bias lam) →
      ∃ a b : ℝ, 0 ≤ a ∧ a * R ^ 2 + b ≤ R ^ 2 / 2 ∧
        (∀ y ∈ X, Integrable (fun ω ↦ ‖contract lam y R ω - xStar‖ ^ 2) νs) ∧
        (∀ y ∈ X, ∫ ω, ‖contract lam y R ω - xStar‖ ^ 2 ∂νs ≤ a * ‖y - xStar‖ ^ 2 + b)) :
    IsDistanceContractionSubroutine νs X xStar bias admC T contract := by
  refine ⟨hT, hmeas, hmem, fun lam R hR hadm Ωin _ μin _ Y hYmeas hYmem hYint hYsq ↦ ?_⟩
  obtain ⟨a, b, ha, hab, hint_y, hbound_y⟩ := hpt lam R hR hadm
  let g : Ωin × Ωs → ℝ := fun p ↦ ‖contract lam (Y p.1) R p.2 - xStar‖ ^ 2
  have hg_meas : Measurable g := ((((hmeas lam R).comp
    ((hYmeas.comp measurable_fst).prodMk measurable_snd)).sub measurable_const).norm).pow_const 2
  have hdom : Integrable (fun ω₁ : Ωin ↦ a * ‖Y ω₁ - xStar‖ ^ 2 + b) μin :=
    (hYint.const_mul a).add (integrable_const b)
  have hg_int : Integrable g (μin.prod νs) := (integrable_prod_iff hg_meas.aestronglyMeasurable).mpr
    ⟨Filter.Eventually.of_forall fun ω₁ ↦ hint_y (Y ω₁) (hYmem ω₁),
      hdom.mono' hg_meas.aestronglyMeasurable.norm.integral_prod_right'
        (Filter.Eventually.of_forall fun ω₁ ↦ by
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
            show (fun ω₂ ↦ ‖g (ω₁, ω₂)‖) = fun ω₂ ↦ g (ω₁, ω₂) from
              funext fun _ ↦ Real.norm_of_nonneg (sq_nonneg _)]
          exact hbound_y (Y ω₁) (hYmem ω₁))⟩
  refine ⟨hg_int, ?_⟩
  rw [MeasureTheory.integral_prod g hg_int]
  have hle := integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hdom
    (Filter.Eventually.of_forall fun ω₁ ↦ hbound_y (Y ω₁) (hYmem ω₁))
  rw [integral_add (hYint.const_mul a) (integrable_const b), integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  linarith [mul_le_mul_of_nonneg_left hYsq ha]

/-- Concrete witness inhabiting `IsDistanceContractionSubroutine` on any convex `X` with
`xStar ∈ X`: `y ↦ xStar + (1 / √2) • (y - xStar)` halves squared distance. -/
theorem deterministicContraction_isDistanceContractionSubroutine {d : ℕ} {ι : Type*} {Ωs : Type u}
    [MeasurableSpace Ωs] (νs : Measure Ωs) [IsProbabilityMeasure νs]
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXconv : Convex ℝ X)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ X) (bias : ι → ℝ) :
    IsDistanceContractionSubroutine νs X xStar bias (fun _ _ ↦ True) (fun _ _ ↦ 1)
      (fun _ y _ _ ↦ xStar + (1 / Real.sqrt 2) • (y - xStar)) :=
  isDistanceContractionSubroutine_of_pointwise_affine (fun _ _ _ ↦ zero_le_one)
    (fun _ _ ↦ (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
      xStar + (1 / Real.sqrt 2) • (y - xStar)).measurable.comp measurable_fst)
    (fun _ y _ _ hy ↦ hXconv.add_smul_sub_mem hxStar hy ⟨by positivity, by
      rw [div_le_one (Real.sqrt_pos.mpr zero_lt_two), ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt one_le_two⟩)
    (fun _ _ _ _ ↦ ⟨1 / 2, 0, by positivity, by linarith, fun _ _ ↦ integrable_const _, fun _ _ ↦ by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul, add_zero, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, one_div_pow,
        Real.sq_sqrt zero_le_two]⟩)

/-! ### 2. Known-bias meta-algorithm (Algorithm 1) and stagewise convergence (Proposition 1) -/

section KnownBiasMetaAlgorithm

/-- Squared stage radius `R_s² = R₀² / 2^s`. -/
noncomputable def stageRadiusSq (R₀ : ℝ) (s : ℕ) : ℝ := R₀ ^ 2 / (2 : ℝ) ^ s

/-- Definitional unfolding of `stageRadiusSq`. -/
theorem stageRadiusSq_def (R₀ : ℝ) (s : ℕ) : stageRadiusSq R₀ s = R₀ ^ 2 / (2 : ℝ) ^ s := by rfl

/-- Stage radius `R_s = R₀ / √(2^s)`. -/
noncomputable def stageRadius (R₀ : ℝ) (s : ℕ) : ℝ := R₀ / Real.sqrt ((2 : ℝ) ^ s)

/-- Definitional unfolding of `stageRadius`. -/
theorem stageRadius_def (R₀ : ℝ) (s : ℕ) : stageRadius R₀ s = R₀ / Real.sqrt ((2 : ℝ) ^ s) := by rfl

/-- Positivity of `stageRadius R₀ s` for `0 < R₀`. -/
theorem stageRadius_pos {R₀ : ℝ} (hR₀ : 0 < R₀) (s : ℕ) : 0 < stageRadius R₀ s :=
  div_pos hR₀ (Real.sqrt_pos.mpr (by positivity))

/-- `(stageRadius R₀ s) ^ 2 = stageRadiusSq R₀ s`. -/
theorem stageRadius_sq (R₀ : ℝ) (s : ℕ) : (stageRadius R₀ s) ^ 2 = stageRadiusSq R₀ s := by
  rw [stageRadius, stageRadiusSq, div_pow, Real.sq_sqrt (by positivity)]

/-- After `K = ⌈log₂(R₀² / ε)⌉₊` stages, `stageRadiusSq R₀ K ≤ ε` for `0 < R₀, 0 < ε`. -/
theorem stageRadiusSq_ceil_logb_le {R₀ ε : ℝ} (hR₀ : 0 < R₀) (hε : 0 < ε) :
    stageRadiusSq R₀ (Nat.ceil (Real.logb 2 (R₀ ^ 2 / ε))) ≤ ε := by
  set K := Nat.ceil (Real.logb 2 (R₀ ^ 2 / ε))
  rw [stageRadiusSq, div_le_iff₀ (by positivity), mul_comm]
  refine (div_le_iff₀ hε).mp ?_
  calc R₀ ^ 2 / ε = (2 : ℝ) ^ (Real.logb 2 (R₀ ^ 2 / ε)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
    _ ≤ (2 : ℝ) ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    _ = (2 : ℝ) ^ K := Real.rpow_natCast 2 K

/-- Left-nested product sample space across `s` independent contraction stages. -/
@[expose]
def StageSpace (Ω₀ Ωs : Type u) : ℕ → Type u
  | 0 => Ω₀
  | s + 1 => StageSpace Ω₀ Ωs s × Ωs

/-- Canonical product measurable space on `StageSpace Ω₀ Ωs s`. -/
instance instMeasurableSpaceStageSpace {Ω₀ Ωs : Type u} [m₀ : MeasurableSpace Ω₀]
    [ms : MeasurableSpace Ωs] : (s : ℕ) → MeasurableSpace (StageSpace Ω₀ Ωs s)
  | 0 => m₀
  | s + 1 => @Prod.instMeasurableSpace _ _ (instMeasurableSpaceStageSpace s) ms

/-- Iterative product measure across `s` independent contraction stages starting from `μ₀`. -/
@[expose]
noncomputable def stageProdMeasure {Ω₀ Ωs : Type u} [MeasurableSpace Ω₀] [MeasurableSpace Ωs]
    (μ₀ : Measure Ω₀) (νs : Measure Ωs) : (s : ℕ) → Measure (StageSpace Ω₀ Ωs s)
  | 0 => μ₀
  | s + 1 => (stageProdMeasure μ₀ νs s).prod νs

/-- Product probability measure instance for `stageProdMeasure μ₀ νs s`. -/
instance instIsProbabilityMeasureStageProdMeasure {Ω₀ Ωs : Type u} [MeasurableSpace Ω₀]
    [MeasurableSpace Ωs] (μ₀ : Measure Ω₀) (νs : Measure Ωs) [hμ₀ : IsProbabilityMeasure μ₀]
    [hνs : IsProbabilityMeasure νs] : (s : ℕ) → IsProbabilityMeasure (stageProdMeasure μ₀ νs s)
  | 0 => hμ₀
  | s + 1 => @Measure.prod.instIsProbabilityMeasure _ _ _ _ (stageProdMeasure μ₀ νs s) νs
      (instIsProbabilityMeasureStageProdMeasure μ₀ νs s) hνs

/-- Bias-admissible oracle subset `P(R) = {λ ∈ pool : admC R (bias λ)}`. -/
noncomputable def admissibleOracles {ι : Type*} (pool : Finset ι) (bias : ι → ℝ)
    (admC : ℝ → ℝ → Prop) (R : ℝ) : Finset ι :=
  @Finset.filter ι (fun lam ↦ admC R (bias lam)) (Classical.decPred _) pool

/-- Membership characterization for `admissibleOracles`. -/
@[simp]
theorem mem_admissibleOracles {ι : Type*} {pool : Finset ι} {bias : ι → ℝ}
    {admC : ℝ → ℝ → Prop} {R : ℝ} {lam : ι} :
    lam ∈ admissibleOracles pool bias admC R ↔ lam ∈ pool ∧ admC R (bias lam) := by
  simp [admissibleOracles]

section OracleSelection

variable {ι : Type*} (pool : Finset ι) (bias : ι → ℝ) (admC : ℝ → ℝ → Prop)
  (cost : ι → ℝ) (T : ℝ → ι → ℝ) (R : ℝ)

/-- Cost-minimizing admissible oracle `λ_s ∈ argmin_{λ ∈ P(R)} c_λ T(R, λ)` (Algorithm 1). -/
noncomputable def selectKnownBiasOracle (hne : (admissibleOracles pool bias admC R).Nonempty) : ι :=
  (Finset.exists_min_image (admissibleOracles pool bias admC R)
    (fun lam ↦ cost lam * T R lam) hne).choose

/-- `selectKnownBiasOracle` belongs to `admissibleOracles pool bias admC R`. -/
theorem selectKnownBiasOracle_mem (hne : (admissibleOracles pool bias admC R).Nonempty) :
    selectKnownBiasOracle pool bias admC cost T R hne ∈ admissibleOracles pool bias admC R :=
  (Finset.exists_min_image (admissibleOracles pool bias admC R)
    (fun lam ↦ cost lam * T R lam) hne).choose_spec.1

/-- `selectKnownBiasOracle` satisfies `admC R (bias ·)`. -/
theorem selectKnownBiasOracle_adm (hne : (admissibleOracles pool bias admC R).Nonempty) :
    admC R (bias (selectKnownBiasOracle pool bias admC cost T R hne)) :=
  (mem_admissibleOracles.mp (selectKnownBiasOracle_mem pool bias admC cost T R hne)).2

/-- Stage-cost optimality of `selectKnownBiasOracle` over `admissibleOracles`. -/
theorem selectKnownBiasOracle_le (hne : (admissibleOracles pool bias admC R).Nonempty) {ν : ι}
    (hν : ν ∈ admissibleOracles pool bias admC R) :
    cost (selectKnownBiasOracle pool bias admC cost T R hne) *
        T R (selectKnownBiasOracle pool bias admC cost T R hne) ≤ cost ν * T R ν :=
  (Finset.exists_min_image (admissibleOracles pool bias admC R)
    (fun lam ↦ cost lam * T R lam) hne).choose_spec.2 ν hν

end OracleSelection

/-- Stage-`s` iterate `y^s` of Algorithm 1, recursively applying `contract`
with `selectKnownBiasOracle` across completed stages `0, ..., s - 1`. -/
@[expose]
noncomputable def knownBiasIter {d : ℕ} {ι : Type*} {Ω₀ Ωs : Type u}
    (pool : Finset ι) (bias : ι → ℝ) (admC : ℝ → ℝ → Prop) (cost : ι → ℝ) (T : ℝ → ι → ℝ)
    (contract : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωs → EuclideanSpace ℝ (Fin d))
    (R₀ : ℝ) (y₀ : Ω₀ → EuclideanSpace ℝ (Fin d)) :
    (s : ℕ) → (∀ j < s, (admissibleOracles pool bias admC (stageRadius R₀ j)).Nonempty) →
    StageSpace Ω₀ Ωs s → EuclideanSpace ℝ (Fin d)
  | 0, _, ω => y₀ ω
  | s + 1, hne, p =>
      contract (selectKnownBiasOracle pool bias admC cost T (stageRadius R₀ s)
          (hne s (Nat.lt_succ_self s)))
        (knownBiasIter pool bias admC cost T contract R₀ y₀ s
          (fun j hj ↦ hne j (Nat.lt_succ_of_lt hj)) p.1)
        (stageRadius R₀ s) p.2

section KnownBiasConvergence

variable {d : ℕ} {ι : Type*} {Ω₀ Ωs : Type u} [MeasurableSpace Ω₀] [MeasurableSpace Ωs]
  {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀] {νs : Measure Ωs} [IsProbabilityMeasure νs]
  {X : Set (EuclideanSpace ℝ (Fin d))} {xStar : EuclideanSpace ℝ (Fin d)}
  {pool : Finset ι} {bias : ι → ℝ} {admC : ℝ → ℝ → Prop} {cost : ι → ℝ} {T : ℝ → ι → ℝ}
  {contract : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωs → EuclideanSpace ℝ (Fin d)}
  {R₀ : ℝ} {y₀ : Ω₀ → EuclideanSpace ℝ (Fin d)}

/-- Proposition 1 (stagewise convergence): under
`E‖y₀ - xStar‖² ≤ R₀²` and nonempty admissible sets through stage `s`, Algorithm 1 produces a
measurable `X`-valued `L²`-integrable iterate `y^s` with `E‖y^s - xStar‖² ≤ R₀² / 2^s`. -/
theorem knownBias_stagewise_convergence
    (hsub : IsDistanceContractionSubroutine νs X xStar bias admC T contract)
    (hR₀ : 0 < R₀) (hy₀_meas : Measurable y₀) (hy₀_mem : ∀ ω, y₀ ω ∈ X)
    (hy₀_int : Integrable (fun ω ↦ ‖y₀ ω - xStar‖ ^ 2) μ₀)
    (hy₀_sq : ∫ ω, ‖y₀ ω - xStar‖ ^ 2 ∂μ₀ ≤ R₀ ^ 2) (s : ℕ)
    (hne : ∀ j < s, (admissibleOracles pool bias admC (stageRadius R₀ j)).Nonempty) :
    Measurable (knownBiasIter pool bias admC cost T contract R₀ y₀ s hne) ∧
      (∀ ω, knownBiasIter pool bias admC cost T contract R₀ y₀ s hne ω ∈ X) ∧
      Integrable (fun ω ↦ ‖knownBiasIter pool bias admC cost T contract R₀ y₀ s hne ω - xStar‖ ^ 2)
        (stageProdMeasure μ₀ νs s) ∧
      ∫ ω, ‖knownBiasIter pool bias admC cost T contract R₀ y₀ s hne ω - xStar‖ ^ 2
        ∂(stageProdMeasure μ₀ νs s) ≤ R₀ ^ 2 / (2 : ℝ) ^ s := by
  induction s with
  | zero =>
      refine ⟨hy₀_meas, hy₀_mem, hy₀_int, ?_⟩
      change ∫ ω, ‖y₀ ω - xStar‖ ^ 2 ∂μ₀ ≤ R₀ ^ 2 / (2 : ℝ) ^ 0; simpa using hy₀_sq
  | succ s ih =>
      obtain ⟨hmeas_s, hmem_s, hint_s, hsq_s⟩ := ih fun j hj ↦ hne j (Nat.lt_succ_of_lt hj)
      change ∫ ω, _ ∂_ ≤ stageRadiusSq R₀ s at hsq_s; rw [← stageRadius_sq R₀ s] at hsq_s
      have hstep := hsub.contract_bound _ (stageRadius R₀ s) (stageRadius_pos hR₀ s)
        (selectKnownBiasOracle_adm pool bias admC cost T (stageRadius R₀ s)
          (hne s (Nat.lt_succ_self s)))
        (stageProdMeasure μ₀ νs s) _ hmeas_s hmem_s hint_s hsq_s
      refine ⟨(hsub.measurable_uncurry _ _).comp ((hmeas_s.comp measurable_fst).prodMk
        measurable_snd), fun p ↦ hsub.mem_X _ _ _ _ (hmem_s p.1), hstep.1, ?_⟩
      have hhalf : (stageRadius R₀ s) ^ 2 / 2 = R₀ ^ 2 / (2 : ℝ) ^ (s + 1) := by
        rw [stageRadius_sq, stageRadiusSq, div_div, ← pow_succ]
      exact hstep.2.trans_eq hhalf

/-- Proposition 1 (`ε`-accuracy guarantee): after
`K = ⌈log₂(R₀² / ε)⌉₊` completed stages, `E‖y^K - xStar‖² ≤ ε`. -/
theorem knownBias_eps_convergence
    (hsub : IsDistanceContractionSubroutine νs X xStar bias admC T contract)
    {ε : ℝ} (hR₀ : 0 < R₀) (hε : 0 < ε) (hy₀_meas : Measurable y₀) (hy₀_mem : ∀ ω, y₀ ω ∈ X)
    (hy₀_int : Integrable (fun ω ↦ ‖y₀ ω - xStar‖ ^ 2) μ₀)
    (hy₀_sq : ∫ ω, ‖y₀ ω - xStar‖ ^ 2 ∂μ₀ ≤ R₀ ^ 2)
    (hne : ∀ j < Nat.ceil (Real.logb 2 (R₀ ^ 2 / ε)),
      (admissibleOracles pool bias admC (stageRadius R₀ j)).Nonempty) :
    ∫ ω, ‖knownBiasIter pool bias admC cost T contract R₀ y₀
        (Nat.ceil (Real.logb 2 (R₀ ^ 2 / ε))) hne ω - xStar‖ ^ 2
        ∂(stageProdMeasure μ₀ νs (Nat.ceil (Real.logb 2 (R₀ ^ 2 / ε)))) ≤ ε :=
  (knownBias_stagewise_convergence (cost := cost) hsub hR₀ hy₀_meas hy₀_mem hy₀_int hy₀_sq _
    hne).2.2.2.trans (stageRadiusSq_ceil_logb_le hR₀ hε)

end KnownBiasConvergence

/-- Cumulative cost of Algorithm 1 across `K` stages when all oracles in `pool` are admissible. -/
noncomputable def adaptiveStageCost {ι : Type*} (pool : Finset ι) (hne : pool.Nonempty)
    (cost : ι → ℝ) (T : ℝ → ι → ℝ) (R₀ : ℝ) (K : ℕ) : ℝ :=
  ∑ s ∈ Finset.range K, pool.inf' hne fun lam ↦ cost lam * T (stageRadius R₀ s) lam

/-- Cumulative cost of the best fixed oracle in `pool` across `K` stages. -/
noncomputable def bestFixedStageCost {ι : Type*} (pool : Finset ι) (hne : pool.Nonempty)
    (cost : ι → ℝ) (T : ℝ → ι → ℝ) (R₀ : ℝ) (K : ℕ) : ℝ :=
  pool.inf' hne fun lam ↦ ∑ s ∈ Finset.range K, cost lam * T (stageRadius R₀ s) lam

/-- Adaptive switching never costs more than the best fixed oracle across `K` stages. -/
theorem adaptiveStageCost_le_bestFixedStageCost {ι : Type*} (pool : Finset ι) (hne : pool.Nonempty)
    (cost : ι → ℝ) (T : ℝ → ι → ℝ) (R₀ : ℝ) (K : ℕ) :
    adaptiveStageCost pool hne cost T R₀ K ≤ bestFixedStageCost pool hne cost T R₀ K :=
  Finset.le_inf' _ _ fun _ hlam ↦ Finset.sum_le_sum fun _ _ ↦ Finset.inf'_le _ hlam

/-- Stage-`R` realized cost of `selectKnownBiasOracle` equals the stagewise minimum over
`admissibleOracles`. -/
theorem selectKnownBiasOracle_cost_eq_inf' {ι : Type*} (pool : Finset ι) (bias : ι → ℝ)
    (admC : ℝ → ℝ → Prop) (cost : ι → ℝ) (T : ℝ → ι → ℝ) (R : ℝ)
    (hne : (admissibleOracles pool bias admC R).Nonempty) :
    cost (selectKnownBiasOracle pool bias admC cost T R hne) *
        T R (selectKnownBiasOracle pool bias admC cost T R hne) =
      (admissibleOracles pool bias admC R).inf' hne fun lam ↦ cost lam * T R lam :=
  le_antisymm
    (Finset.le_inf' _ _ fun _ hν ↦ selectKnownBiasOracle_le pool bias admC cost T R hne hν)
    (Finset.inf'_le (fun lam ↦ cost lam * T R lam)
      (selectKnownBiasOracle_mem pool bias admC cost T R hne))

/-- Algorithm 1 realized cumulative cost across stages `0, ..., K - 1` equals the sum of stagewise
minimal admissible costs. -/
theorem sum_knownBias_selected_cost_eq_sum_inf' {ι : Type*} (pool : Finset ι) (bias : ι → ℝ)
    (admC : ℝ → ℝ → Prop) (cost : ι → ℝ) (T : ℝ → ι → ℝ) (R₀ : ℝ) (K : ℕ)
    (hne : ∀ s < K, (admissibleOracles pool bias admC (stageRadius R₀ s)).Nonempty) :
    ∑ s : Fin K,
        cost (selectKnownBiasOracle pool bias admC cost T (stageRadius R₀ s.1) (hne s.1 s.2)) *
          T (stageRadius R₀ s.1)
            (selectKnownBiasOracle pool bias admC cost T (stageRadius R₀ s.1) (hne s.1 s.2)) =
      ∑ s : Fin K, (admissibleOracles pool bias admC (stageRadius R₀ s.1)).inf' (hne s.1 s.2)
        fun lam ↦ cost lam * T (stageRadius R₀ s.1) lam :=
  Finset.sum_congr rfl fun s _ ↦
    selectKnownBiasOracle_cost_eq_inf' pool bias admC cost T (stageRadius R₀ s.1) (hne s.1 s.2)

/-- Algorithm 1 realized-cost identity: when every oracle in `pool` is admissible at every stage
`s < K`, the cumulative cost of the oracles selected by `selectKnownBiasOracle` equals
`adaptiveStageCost`. -/
theorem sum_knownBias_selected_cost_eq_adaptiveStageCost {ι : Type*} (pool : Finset ι)
    (hpool : pool.Nonempty) (bias : ι → ℝ) (admC : ℝ → ℝ → Prop) (cost : ι → ℝ)
    (T : ℝ → ι → ℝ) (R₀ : ℝ) (K : ℕ)
    (hadm : ∀ s < K, ∀ lam ∈ pool, admC (stageRadius R₀ s) (bias lam))
    (hne : ∀ s < K, (admissibleOracles pool bias admC (stageRadius R₀ s)).Nonempty) :
    ∑ s : Fin K,
        cost (selectKnownBiasOracle pool bias admC cost T (stageRadius R₀ s.1) (hne s.1 s.2)) *
          T (stageRadius R₀ s.1)
            (selectKnownBiasOracle pool bias admC cost T (stageRadius R₀ s.1) (hne s.1 s.2)) =
      adaptiveStageCost pool hpool cost T R₀ K := by
  rw [sum_knownBias_selected_cost_eq_sum_inf', adaptiveStageCost, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.inf'_congr (hne s.1 s.2) ?_ fun _ _ ↦ rfl
  ext lam
  simp only [mem_admissibleOracles, and_iff_left_iff_imp]
  exact hadm s.1 s.2 lam

end KnownBiasMetaAlgorithm

/-! ### 3. SGE stage costs, domination, and break-even prices (Section 4) -/

section SgeEconomics

/-- SGE bias-admissibility condition (`Eq. (3.4)`): `B ≤ √3 * μ * R / 72`. -/
def sgeBiasAdm (μ R B : ℝ) : Prop := B ≤ Real.sqrt 3 * μ * R / 72

/-- Unfolding equivalence for `sgeBiasAdm`. -/
@[simp, grind =]
theorem sgeBiasAdm_iff {μ R B : ℝ} : sgeBiasAdm μ R B ↔ B ≤ Real.sqrt 3 * μ * R / 72 := by rfl

/-- SGE bias-limited minimum radius `R_λ^{bias} = 72 * B / (√3 * μ)` (Section 4). -/
noncomputable def sgeBiasRadius (μ B : ℝ) : ℝ := 72 * B / (Real.sqrt 3 * μ)

/-- Equivalence `sgeBiasAdm μ R B ↔ sgeBiasRadius μ B ≤ R` for `0 < μ`. -/
theorem sgeBiasAdm_iff_radius_le {μ : ℝ} (hμ : 0 < μ) (R B : ℝ) :
    sgeBiasAdm μ R B ↔ sgeBiasRadius μ B ≤ R := by
  have hden : 0 < Real.sqrt 3 * μ := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hμ
  rw [sgeBiasAdm_iff, sgeBiasRadius, div_le_iff₀ hden, le_div_iff₀ (by norm_num : (0 : ℝ) < 72)]
  constructor <;> intro h <;> linarith

/-- Coarse-scale SGE complexity `D_λ = max {98 √(L / μ), 144 √(cL / μ), 102 cL / μ}`. -/
@[expose]
noncomputable def sgeCoarseCost (μ L cL : ℝ) : ℝ :=
  max (98 * Real.sqrt (L / μ)) (max (144 * Real.sqrt (cL / μ)) (102 * cL / μ))

/-- Fine-scale SGE complexity coefficient `E_λ = 3072 σ² / μ²`. -/
@[expose]
noncomputable def sgeFineCoeff (μ sigmaSq : ℝ) : ℝ := 3072 * sigmaSq / μ ^ 2

/-- Definitional unfolding of `sgeFineCoeff`. -/
theorem sgeFineCoeff_def (μ sigmaSq : ℝ) : sgeFineCoeff μ sigmaSq = 3072 * sigmaSq / μ ^ 2 := by rfl

/-- SGE stage-`R` complexity `T^{SGE}(R, λ) = max {D_λ, E_λ / R²}`
(`Eq. (3.5)`). -/
@[expose]
noncomputable def sgeComplexity (μ L cL sigmaSq R : ℝ) : ℝ :=
  max (sgeCoarseCost μ L cL) (sgeFineCoeff μ sigmaSq / R ^ 2)

/-- SGE stage-`R` cost `C_λ(R) = c * T^{SGE}(R, λ)` (`Eq. (4.2)`). -/
@[expose]
noncomputable def sgeStageCost (c μ L cL sigmaSq R : ℝ) : ℝ :=
  c * sgeComplexity μ L cL sigmaSq R

/-- Nonnegativity of `sgeCoarseCost`. -/
theorem sgeCoarseCost_nonneg (μ L cL : ℝ) : 0 ≤ sgeCoarseCost μ L cL :=
  le_max_of_le_left (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

/-- Stage-cost decomposition `C_λ(R) = max (c * D_λ) (c * E_λ / R²)` for `0 ≤ c`. -/
theorem sgeStageCost_eq_max {c : ℝ} (hc : 0 ≤ c) (μ L cL sigmaSq R : ℝ) :
    sgeStageCost c μ L cL sigmaSq R =
      max (c * sgeCoarseCost μ L cL) (c * sgeFineCoeff μ sigmaSq / R ^ 2) := by
  rw [sgeStageCost, sgeComplexity, mul_max_of_nonneg _ _ hc, mul_div_assoc]

/-- Remark 1: if `B_ν ≤ B_λ`, `c_ν D_ν ≤ c_λ D_λ`, and
`c_ν σ_ν² ≤ c_λ σ_λ²`, then `ν` is admissible whenever `λ` is and `C_ν(R) ≤ C_λ(R)` for all `R`. -/
theorem sge_domination {μ L c_nu c_lam B_nu B_lam cL_nu cL_lam sigmaSq_nu sigmaSq_lam : ℝ}
    (hc_nu : 0 ≤ c_nu) (hc_lam : 0 ≤ c_lam) (hB : B_nu ≤ B_lam)
    (hD : c_nu * sgeCoarseCost μ L cL_nu ≤ c_lam * sgeCoarseCost μ L cL_lam)
    (hσ : c_nu * sigmaSq_nu ≤ c_lam * sigmaSq_lam) :
    (∀ R, sgeBiasAdm μ R B_lam → sgeBiasAdm μ R B_nu) ∧
      (∀ R, sgeStageCost c_nu μ L cL_nu sigmaSq_nu R ≤
        sgeStageCost c_lam μ L cL_lam sigmaSq_lam R) :=
  ⟨fun _ hR ↦ hB.trans hR, fun R ↦ by
    rw [sgeStageCost_eq_max hc_nu, sgeStageCost_eq_max hc_lam, sgeFineCoeff, sgeFineCoeff,
      show c_nu * (3072 * sigmaSq_nu / μ ^ 2) / R ^ 2 =
        3072 / (μ ^ 2 * R ^ 2) * (c_nu * sigmaSq_nu) by ring,
      show c_lam * (3072 * sigmaSq_lam / μ ^ 2) / R ^ 2 =
        3072 / (μ ^ 2 * R ^ 2) * (c_lam * sigmaSq_lam) by ring]
    exact max_le_max hD (mul_le_mul_of_nonneg_left hσ (by positivity))⟩

/-- Remark 1 (strict non-selection): if `ν ∈ pool` satisfies `B_ν ≤ B_λ`
and `C_ν(R) < C_λ(R)`, then `λ` is never selected by Algorithm 1 at `R`. -/
theorem sge_strict_domination {ι : Type*} {pool : Finset ι}
    {bias cost cL sigmaSq : ι → ℝ} {μ L R : ℝ} {ν lam : ι}
    (hν : ν ∈ pool) (hB : bias ν ≤ bias lam)
    (hC : sgeStageCost (cost ν) μ L (cL ν) (sigmaSq ν) R <
      sgeStageCost (cost lam) μ L (cL lam) (sigmaSq lam) R)
    (hne : (admissibleOracles pool bias (sgeBiasAdm μ) R).Nonempty) :
    selectKnownBiasOracle pool bias (sgeBiasAdm μ) cost
      (fun R' i ↦ sgeComplexity μ L (cL i) (sigmaSq i) R') R hne ≠ lam := by
  let T : ℝ → ι → ℝ := fun R' i ↦ sgeComplexity μ L (cL i) (sigmaSq i) R'
  intro heq
  have hlam := selectKnownBiasOracle_mem pool bias (sgeBiasAdm μ) cost T R hne; rw [heq] at hlam
  have hopt := selectKnownBiasOracle_le pool bias (sgeBiasAdm μ) cost T R hne
    (mem_admissibleOracles.mpr ⟨hν, hB.trans (mem_admissibleOracles.mp hlam).2⟩)
  rw [heq] at hopt; exact not_lt_of_ge hopt hC

/-- Remark 1 (strict parameter domination): if `0 ≤ c_ν`, `0 ≤ c_λ`,
`μ ≠ 0`, `R ≠ 0`, `c_ν D_ν < c_λ D_λ`, and `c_ν σ_ν² < c_λ σ_λ²`, then `C_ν(R) < C_λ(R)`. -/
theorem sgeStageCost_lt_of_strict_domination
    {μ L c_nu c_lam cL_nu cL_lam sigmaSq_nu sigmaSq_lam R : ℝ}
    (hc_nu : 0 ≤ c_nu) (hc_lam : 0 ≤ c_lam) (hμ : μ ≠ 0) (hR : R ≠ 0)
    (hD : c_nu * sgeCoarseCost μ L cL_nu < c_lam * sgeCoarseCost μ L cL_lam)
    (hσ : c_nu * sigmaSq_nu < c_lam * sigmaSq_lam) :
    sgeStageCost c_nu μ L cL_nu sigmaSq_nu R <
      sgeStageCost c_lam μ L cL_lam sigmaSq_lam R := by
  rw [sgeStageCost_eq_max hc_nu, sgeStageCost_eq_max hc_lam, sgeFineCoeff, sgeFineCoeff,
    show c_nu * (3072 * sigmaSq_nu / μ ^ 2) / R ^ 2 =
      3072 / (μ ^ 2 * R ^ 2) * (c_nu * sigmaSq_nu) by ring,
    show c_lam * (3072 * sigmaSq_lam / μ ^ 2) / R ^ 2 =
      3072 / (μ ^ 2 * R ^ 2) * (c_lam * sigmaSq_lam) by ring]
  have hk : (0 : ℝ) < 3072 / (μ ^ 2 * R ^ 2) :=
    div_pos (by norm_num) (mul_pos (sq_pos_of_ne_zero hμ) (sq_pos_of_ne_zero hR))
  exact max_lt (lt_max_of_lt_left hD) (lt_max_of_lt_right (mul_lt_mul_of_pos_left hσ hk))

/-- Stage-`R` break-even price `c_λ^{BE}(R)` relative to `P(R) \ {λ}`
(`Eq. (4.3)`). -/
noncomputable def breakEvenPrice {ι : Type*} [DecidableEq ι] (pool : Finset ι) (bias : ι → ℝ)
    (admC : ℝ → ℝ → Prop) (cost : ι → ℝ) (T : ℝ → ι → ℝ) (R : ℝ) (lam : ι)
    (hcomp : ((admissibleOracles pool bias admC R).erase lam).Nonempty) : ℝ :=
  (((admissibleOracles pool bias admC R).erase lam).inf' hcomp fun ν ↦ cost ν * T R ν) / T R lam

/-- Price-competitiveness characterization: for `0 < T R lam`, `λ` minimizes stage-`R` cost over
`P(R)` if and only if `cost λ ≤ breakEvenPrice ...`. -/
theorem price_competitive_iff_le_breakEvenPrice {ι : Type*} [DecidableEq ι]
    (pool : Finset ι) (bias : ι → ℝ) (admC : ℝ → ℝ → Prop)
    (cost : ι → ℝ) (T : ℝ → ι → ℝ) (R : ℝ) (lam : ι)
    (hcomp : ((admissibleOracles pool bias admC R).erase lam).Nonempty) (hTpos : 0 < T R lam) :
    (∀ ν ∈ admissibleOracles pool bias admC R, cost lam * T R lam ≤ cost ν * T R ν) ↔
      cost lam ≤ breakEvenPrice pool bias admC cost T R lam hcomp := by
  rw [breakEvenPrice, le_div_iff₀ hTpos, Finset.le_inf'_iff]
  refine ⟨fun h ν hν ↦ h ν (Finset.mem_of_mem_erase hν), fun h ν hν ↦ ?_⟩
  by_cases hEq : ν = lam
  · rw [hEq]
  · exact h ν (Finset.mem_erase.mpr ⟨hEq, hν⟩)

/-- Exact SGE break-even price (`Eq. (4.4)`). -/
noncomputable def sgeBreakEvenPrice {ι : Type*} [DecidableEq ι] (pool : Finset ι)
    (bias cost cL sigmaSq : ι → ℝ) (μ L R : ℝ) (lam : ι)
    (hcomp : ((admissibleOracles pool bias (sgeBiasAdm μ) R).erase lam).Nonempty) : ℝ :=
  breakEvenPrice pool bias (sgeBiasAdm μ) cost
    (fun R' ν ↦ sgeComplexity μ L (cL ν) (sigmaSq ν) R') R lam hcomp

/-- Pairwise SGE break-even price `c_{λ ← ν}^{BE}(R) = c_ν * T^{SGE}(R, ν) / T^{SGE}(R, λ)`. -/
noncomputable def sgePairwiseBreakEvenPrice
    (c_nu μ L cL_lam sigmaSq_lam cL_nu sigmaSq_nu R : ℝ) : ℝ :=
  c_nu * sgeComplexity μ L cL_nu sigmaSq_nu R / sgeComplexity μ L cL_lam sigmaSq_lam R

/-- Coarse-regime pairwise break-even price reduction: `c_{λ ← ν}^{BE}(R) = c_ν D_ν / D_λ`. -/
theorem sgePairwiseBreakEvenPrice_coarse {c_nu μ L cL_lam sigmaSq_lam cL_nu sigmaSq_nu R : ℝ}
    (hlam : sgeFineCoeff μ sigmaSq_lam / R ^ 2 ≤ sgeCoarseCost μ L cL_lam)
    (hnu : sgeFineCoeff μ sigmaSq_nu / R ^ 2 ≤ sgeCoarseCost μ L cL_nu) :
    sgePairwiseBreakEvenPrice c_nu μ L cL_lam sigmaSq_lam cL_nu sigmaSq_nu R =
      c_nu * sgeCoarseCost μ L cL_nu / sgeCoarseCost μ L cL_lam := by
  rw [sgePairwiseBreakEvenPrice, sgeComplexity, sgeComplexity, max_eq_left hnu, max_eq_left hlam]

/-- Fine-regime pairwise break-even price reduction (`μ ≠ 0, R ≠ 0`):
`c_{λ ← ν}^{BE}(R) = c_ν σ_ν² / σ_λ²`. -/
theorem sgePairwiseBreakEvenPrice_fine {c_nu μ L cL_lam sigmaSq_lam cL_nu sigmaSq_nu R : ℝ}
    (hμ : μ ≠ 0) (hR : R ≠ 0)
    (hlam : sgeCoarseCost μ L cL_lam ≤ sgeFineCoeff μ sigmaSq_lam / R ^ 2)
    (hnu : sgeCoarseCost μ L cL_nu ≤ sgeFineCoeff μ sigmaSq_nu / R ^ 2) :
    sgePairwiseBreakEvenPrice c_nu μ L cL_lam sigmaSq_lam cL_nu sigmaSq_nu R =
      c_nu * sigmaSq_nu / sigmaSq_lam := by
  rw [sgePairwiseBreakEvenPrice, sgeComplexity, sgeComplexity, max_eq_right hnu, max_eq_right hlam,
    sgeFineCoeff, sgeFineCoeff]
  have hk : (3072 : ℝ) / (μ ^ 2 * R ^ 2) ≠ 0 :=
    div_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hμ) (pow_ne_zero 2 hR))
  rw [show c_nu * (3072 * sigmaSq_nu / μ ^ 2 / R ^ 2) =
      (c_nu * sigmaSq_nu) * (3072 / (μ ^ 2 * R ^ 2)) by ring,
    show 3072 * sigmaSq_lam / μ ^ 2 / R ^ 2 =
      sigmaSq_lam * (3072 / (μ ^ 2 * R ^ 2)) by ring, mul_div_mul_right _ _ hk]

private lemma inf'_div_of_pos {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ)
    {c : ℝ} (hc : 0 < c) : (s.inf' hs f) / c = s.inf' hs fun x ↦ f x / c :=
  le_antisymm
    (Finset.le_inf' hs _ fun _ hx ↦ div_le_div_of_nonneg_right (Finset.inf'_le f hx) hc.le)
    ((le_div_iff₀ hc).mpr (Finset.le_inf' hs _ fun _ hx ↦
      (le_div_iff₀ hc).mp (Finset.inf'_le (fun x ↦ f x / c) hx)))

/-- Exact SGE break-even price as the minimum of pairwise break-even prices over admissible
competitors (`Eq. (4.4)`). -/
theorem sgeBreakEvenPrice_eq_inf'_pairwise {ι : Type*} [DecidableEq ι] (pool : Finset ι)
    (bias cost cL sigmaSq : ι → ℝ) (μ L R : ℝ) (lam : ι)
    (hcomp : ((admissibleOracles pool bias (sgeBiasAdm μ) R).erase lam).Nonempty)
    (hTpos : 0 < sgeComplexity μ L (cL lam) (sigmaSq lam) R) :
    sgeBreakEvenPrice pool bias cost cL sigmaSq μ L R lam hcomp =
      ((admissibleOracles pool bias (sgeBiasAdm μ) R).erase lam).inf' hcomp
        (fun ν ↦ sgePairwiseBreakEvenPrice (cost ν) μ L (cL lam) (sigmaSq lam)
          (cL ν) (sigmaSq ν) R) :=
  inf'_div_of_pos hcomp _ hTpos

/-- Fine-regime SGE break-even price reduction (`E_Q(τ) / σ_{λ,*}²`): when `μ ≠ 0`, `R ≠ 0`,
`0 < σ_λ²`, and both `λ` and every admissible competitor `ν ∈ P(R) \ {λ}` are in their fine
regimes, `c_λ^{BE}(R) = (min_{ν ∈ P(R) \ {λ}} c_ν σ_ν²) / σ_λ²`. -/
theorem sgeBreakEvenPrice_fine {ι : Type*} [DecidableEq ι] (pool : Finset ι)
    (bias cost cL sigmaSq : ι → ℝ) {μ L R : ℝ} {lam : ι}
    (hcomp : ((admissibleOracles pool bias (sgeBiasAdm μ) R).erase lam).Nonempty)
    (hμ : μ ≠ 0) (hR : R ≠ 0) (hσ_pos : 0 < sigmaSq lam)
    (hlam : sgeCoarseCost μ L (cL lam) ≤ sgeFineCoeff μ (sigmaSq lam) / R ^ 2)
    (hcomp_fine : ∀ ν ∈ (admissibleOracles pool bias (sgeBiasAdm μ) R).erase lam,
      sgeCoarseCost μ L (cL ν) ≤ sgeFineCoeff μ (sigmaSq ν) / R ^ 2) :
    sgeBreakEvenPrice pool bias cost cL sigmaSq μ L R lam hcomp =
      (((admissibleOracles pool bias (sgeBiasAdm μ) R).erase lam).inf' hcomp
        fun ν ↦ cost ν * sigmaSq ν) / sigmaSq lam := by
  have hTpos : 0 < sgeComplexity μ L (cL lam) (sigmaSq lam) R := by
    rw [sgeComplexity, max_eq_right hlam, sgeFineCoeff]
    exact div_pos (div_pos (mul_pos (by norm_num) hσ_pos) (sq_pos_of_ne_zero hμ))
      (sq_pos_of_ne_zero hR)
  rw [sgeBreakEvenPrice_eq_inf'_pairwise pool bias cost cL sigmaSq μ L R lam hcomp hTpos,
    inf'_div_of_pos hcomp _ hσ_pos]
  exact Finset.inf'_congr hcomp rfl fun ν hν ↦
    sgePairwiseBreakEvenPrice_fine hμ hR hlam (hcomp_fine ν hν)

end SgeEconomics

/-! ### 4. Corollary 1: Best-fixed bounds and tight `Θ(K / log K)` separation (Appendix A.2) -/

section CorollaryKnown

/-- Two-piece stage cost `max A (B * 2^s)` at 0-indexed stage `s` (Appendix A.2). -/
@[expose]
noncomputable def twoPieceCost (A B : ℝ) (s : ℕ) : ℝ := max A (B * (2 : ℝ) ^ s)

/-- Adaptive cumulative cost for two-piece stage costs over `K` stages. -/
noncomputable def twoPieceAdapCost {ι : Type*} (pool : Finset ι) (hne : pool.Nonempty)
    (A B : ι → ℝ) (K : ℕ) : ℝ :=
  ∑ s ∈ Finset.range K, pool.inf' hne fun lam ↦ twoPieceCost (A lam) (B lam) s

/-- Best fixed-oracle cumulative cost for two-piece stage costs over `K` stages. -/
noncomputable def twoPieceFixedCost {ι : Type*} (pool : Finset ι) (hne : pool.Nonempty)
    (A B : ι → ℝ) (K : ℕ) : ℝ :=
  pool.inf' hne fun lam ↦ ∑ s ∈ Finset.range K, twoPieceCost (A lam) (B lam) s

/-- At `stageRadius R₀ s`, SGE stage cost equals `twoPieceCost (c * D) (c * 3072 σ² / (μ² R₀²))`. -/
theorem sgeStageCost_eq_twoPieceCost {c R₀ : ℝ} (hc : 0 ≤ c) (hR₀ : R₀ ≠ 0)
    (μ L cL sigmaSq : ℝ) (s : ℕ) :
    sgeStageCost c μ L cL sigmaSq (stageRadius R₀ s) =
      twoPieceCost (c * sgeCoarseCost μ L cL) (c * (3072 * sigmaSq / (μ ^ 2 * R₀ ^ 2))) s := by
  rw [sgeStageCost_eq_max hc, twoPieceCost, stageRadius_sq, stageRadiusSq, sgeFineCoeff]
  congr 1; have h2 : (2 : ℝ) ^ s ≠ 0 := by positivity
  have hR2 : R₀ ^ 2 ≠ 0 := pow_ne_zero 2 hR₀; field_simp [h2, hR2]

/-- Adaptive switching is no more expensive than the best fixed oracle for two-piece costs. -/
theorem twoPieceAdapCost_le_twoPieceFixedCost {ι : Type*} (pool : Finset ι) (hne : pool.Nonempty)
    (A B : ι → ℝ) (K : ℕ) :
    twoPieceAdapCost pool hne A B K ≤ twoPieceFixedCost pool hne A B K :=
  Finset.le_inf' _ _ fun _ hlam ↦ Finset.sum_le_sum fun _ _ ↦ Finset.inf'_le _ hlam

private lemma sum_twoPieceCost_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (n : ℕ) :
    ∑ s ∈ Finset.range n, twoPieceCost A B s ≤ (n : ℝ) * A + B * ((2 : ℝ) ^ n - 1) := by
  have hpow : ∑ s ∈ Finset.range n, (2 : ℝ) ^ s = (2 : ℝ) ^ n - 1 := by
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  calc ∑ s ∈ Finset.range n, twoPieceCost A B s
      ≤ ∑ s ∈ Finset.range n, (A + B * (2 : ℝ) ^ s) :=
        Finset.sum_le_sum fun _ _ ↦ max_le (le_add_of_nonneg_right (mul_nonneg hB (by positivity)))
          (le_add_of_nonneg_left hA)
    _ = (n : ℝ) * A + B * ((2 : ℝ) ^ n - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum, hpow]

private lemma two_pow_ceil_logb2_lt_real {x : ℝ} (hx : 1 ≤ x) :
    (2 : ℝ) ^ (Nat.ceil (Real.logb 2 x)) < 2 * x := by
  have hlt := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hx)
  calc (2 : ℝ) ^ (Nat.ceil (Real.logb 2 x))
      = (2 : ℝ) ^ (Nat.ceil (Real.logb 2 x) : ℝ) := (Real.rpow_natCast 2 _).symm
    _ < (2 : ℝ) ^ (Real.logb 2 x + 1) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
    _ = 2 * x := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one,
          Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]; ring

private lemma ceil_logb2_le_of_le_pow {K n : ℕ} (hK : 1 ≤ K) (h : K ≤ 2 ^ n) :
    Nat.ceil (Real.logb 2 (K : ℝ)) ≤ n :=
  Nat.ceil_le.mpr (by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast h)

private lemma fin2_inf' (f : Fin 2 → ℝ) :
    (Finset.univ : Finset (Fin 2)).inf' Finset.univ_nonempty f = min (f 0) (f 1) :=
  le_antisymm (le_min (Finset.inf'_le f (Finset.mem_univ 0)) (Finset.inf'_le f (Finset.mem_univ 1)))
    (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i; exacts [min_le_left _ _, min_le_right _ _])

/-- Explicit SGE best-fixed complexity bound (Corollary 1, `Eq. (3.6)`): for
`K = ⌈log₂(R₀² / ε)⌉₊`, best-fixed SGE cost is at most
`min_λ c_λ * ((170 √(L / μ) + 174 cL_λ / μ) * K + 6144 σ_λ² / (μ² ε))`. -/
theorem sge_bestFixed_cost_le {ι : Type*} (pool : Finset ι) (hne : pool.Nonempty)
    (cost cL sigmaSq : ι → ℝ) {μ L R₀ ε : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hR₀ : 0 < R₀) (hε : 0 < ε)
    (hcost : ∀ lam ∈ pool, 0 ≤ cost lam) (hcL : ∀ lam ∈ pool, 0 ≤ cL lam)
    (hσ : ∀ lam ∈ pool, 0 ≤ sigmaSq lam) :
    bestFixedStageCost pool hne cost (fun R lam ↦ sgeComplexity μ L (cL lam) (sigmaSq lam) R) R₀
        (Nat.ceil (Real.logb 2 (R₀ ^ 2 / ε))) ≤
      pool.inf' hne fun lam ↦ cost lam *
        ((170 * Real.sqrt (L / μ) + 174 * (cL lam / μ)) *
          (Nat.ceil (Real.logb 2 (R₀ ^ 2 / ε)) : ℝ) + 6144 * sigmaSq lam / (μ ^ 2 * ε)) := by
  set K := Nat.ceil (Real.logb 2 (R₀ ^ 2 / ε))
  refine Finset.le_inf' _ _ fun lam hlam ↦ (Finset.inf'_le _ hlam).trans ?_
  have hc := hcost lam hlam; have hcl := hcL lam hlam; have hs := hσ lam hlam
  change ∑ s ∈ Finset.range K,
    sgeStageCost (cost lam) μ L (cL lam) (sigmaSq lam) (stageRadius R₀ s) ≤ _
  rw [Finset.sum_congr rfl fun s _ ↦
    sgeStageCost_eq_twoPieceCost hc hR₀.ne' μ L (cL lam) (sigmaSq lam) s]
  have hB_nn : 0 ≤ cost lam * (3072 * sigmaSq lam / (μ ^ 2 * R₀ ^ 2)) := by positivity
  have hcoarse : sgeCoarseCost μ L (cL lam) ≤ 170 * Real.sqrt (L / μ) + 174 * (cL lam / μ) := by
    have hsqrtL : 1 ≤ Real.sqrt (L / μ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div hμ).mpr hμL)
    have hq : 0 ≤ cL lam / μ := div_nonneg hcl hμ.le
    have hsq : 2 * Real.sqrt (cL lam / μ) ≤ 1 + cL lam / μ := by
      have := sq_nonneg (1 - Real.sqrt (cL lam / μ)); have := Real.sq_sqrt hq; nlinarith
    have h102 : 102 * cL lam / μ = 102 * (cL lam / μ) := mul_div_assoc _ _ _
    rw [sgeCoarseCost]; exact max_le (by nlinarith) (max_le (by nlinarith) (by linarith))
  have hfine : cost lam * (3072 * sigmaSq lam / (μ ^ 2 * R₀ ^ 2)) * ((2 : ℝ) ^ K - 1) ≤
      cost lam * (6144 * sigmaSq lam / (μ ^ 2 * ε)) := by
    by_cases hcase : R₀ ^ 2 / ε < 1
    · have hK0 : K = 0 := Nat.ceil_eq_zero.mpr (by
        rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity), Real.rpow_zero]
        exact hcase.le)
      rw [hK0, pow_zero, sub_self, mul_zero]; positivity
    · have hmul := mul_le_mul_of_nonneg_left
        (show (2 : ℝ) ^ K - 1 ≤ 2 * (R₀ ^ 2 / ε) by
          linarith [two_pow_ceil_logb2_lt_real (not_lt.mp hcase)]) hB_nn
      have hR2 : R₀ ^ 2 ≠ 0 := pow_ne_zero 2 hR₀.ne'
      have hμ2 : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ.ne'
      exact hmul.trans_eq (by field_simp [hR2, hμ2, hε.ne']; ring)
  have h1 := sum_twoPieceCost_le (mul_nonneg hc (sgeCoarseCost_nonneg μ L (cL lam))) hB_nn K
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcoarse hc) (Nat.cast_nonneg K)
  linarith

/-- Logarithmic form of `sge_bestFixed_cost_le` for `0 < ε ≤ R₀² / 2`. -/
theorem sge_bestFixed_cost_le_log {ι : Type*} (pool : Finset ι) (hne : pool.Nonempty)
    (cost cL sigmaSq : ι → ℝ) {μ L R₀ ε : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hR₀ : 0 < R₀) (hε : 0 < ε) (hε_le : ε ≤ R₀ ^ 2 / 2)
    (hcost : ∀ lam ∈ pool, 0 ≤ cost lam) (hcL : ∀ lam ∈ pool, 0 ≤ cL lam)
    (hσ : ∀ lam ∈ pool, 0 ≤ sigmaSq lam) :
    bestFixedStageCost pool hne cost (fun R lam ↦ sgeComplexity μ L (cL lam) (sigmaSq lam) R) R₀
        (Nat.ceil (Real.logb 2 (R₀ ^ 2 / ε))) ≤
      pool.inf' hne fun lam ↦ cost lam *
        ((340 * Real.sqrt (L / μ) + 348 * (cL lam / μ)) * Real.logb 2 (R₀ ^ 2 / ε) +
          6144 * sigmaSq lam / (μ ^ 2 * ε)) := by
  have h1le : (1 : ℝ) ≤ Real.logb 2 (R₀ ^ 2 / ε) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) ((le_div_iff₀ hε).mpr (by linarith))
  have hK_le : (Nat.ceil (Real.logb 2 (R₀ ^ 2 / ε)) : ℝ) ≤ 2 * Real.logb 2 (R₀ ^ 2 / ε) := by
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans h1le)]
  refine (sge_bestFixed_cost_le pool hne cost cL sigmaSq hμ hμL hR₀ hε hcost hcL hσ).trans ?_
  refine Finset.le_inf' _ _ fun lam hlam ↦ (Finset.inf'_le _ hlam).trans ?_
  have hcoeff : 0 ≤ 170 * Real.sqrt (L / μ) + 174 * (cL lam / μ) := by
    have := div_nonneg (hcL lam hlam) hμ.le; positivity
  exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hK_le hcoeff])
    (hcost lam hlam)

/-- Tight two-oracle `Θ(K / log K)` separation (Corollary 1, Appendix A.2 part 2°): for `K ≥ 4`
and `M > 0`, with `m = ⌈log₂ K⌉₊`, `A = ![M / K², M]`, `B = ![M / 2^{K - m - 1}, M / 2^K]`,
we have `Fixed = M * K`, `m * M ≤ Adap ≤ (m + 3) * M`, and
`K / (m + 3) ≤ Fixed / Adap ≤ K / m`. -/
theorem twoPiece_separation_two_oracle {K : ℕ} (hK : 4 ≤ K) {M : ℝ} (hM : 0 < M) :
    let m := Nat.ceil (Real.logb 2 (K : ℝ))
    let A : Fin 2 → ℝ := ![M / (K : ℝ) ^ 2, M]
    let B : Fin 2 → ℝ := ![M / (2 : ℝ) ^ (K - m - 1), M / (2 : ℝ) ^ K]
    let fixed := twoPieceFixedCost (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty A B K
    let adap := twoPieceAdapCost (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty A B K
    fixed = M * (K : ℝ) ∧
      (m : ℝ) * M ≤ adap ∧ adap ≤ ((m : ℝ) + 3) * M ∧
      (K : ℝ) / ((m : ℝ) + 3) ≤ fixed / adap ∧ fixed / adap ≤ (K : ℝ) / (m : ℝ) := by
  intro m A B fixed adap
  have hm_le : m + 2 ≤ K := by
    have hpow : ∀ n : ℕ, n + 4 ≤ 2 ^ (n + 2) := fun n ↦ by
      induction n with | zero => norm_num | succ n ih => rw [pow_succ]; omega
    have h := hpow (K - 4)
    rw [show K - 4 + 4 = K by omega, show K - 4 + 2 = K - 2 by omega] at h
    have := ceil_logb2_le_of_le_pow (by omega) h; omega
  have hm_ge2 : 2 ≤ m := by
    have hlog4 : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
    have h2 : (2 : ℝ) ≤ (m : ℝ) := (hlog4 ▸ Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      (by exact_mod_cast hK : (4 : ℝ) ≤ (K : ℝ))).trans (Nat.le_ceil _)
    exact_mod_cast h2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  have hK2_ge1 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
  have hC1 : ∀ s < K, twoPieceCost (A 1) (B 1) s = M := fun s hs ↦ by
    change max M (M / (2 : ℝ) ^ K * (2 : ℝ) ^ s) = M
    rw [max_eq_left_iff, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hs.le) hM.le
  have hC0_le : ∀ s < K - m, twoPieceCost (A 0) (B 0) s ≤ M := fun s hs ↦ by
    change max (M / (K : ℝ) ^ 2) (M / (2 : ℝ) ^ (K - m - 1) * (2 : ℝ) ^ s) ≤ M
    refine max_le ((div_le_iff₀ (by positivity)).mpr (by nlinarith)) ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hM.le
  have hC0_ge : ∀ s, K - m ≤ s → M ≤ twoPieceCost (A 0) (B 0) s := fun s hs ↦ by
    change M ≤ max (M / (K : ℝ) ^ 2) (M / (2 : ℝ) ^ (K - m - 1) * (2 : ℝ) ^ s)
    refine le_max_of_le_right ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hM.le
  have hfixed : fixed = M * (K : ℝ) := by
    have hsum1 : ∑ s ∈ Finset.range K, twoPieceCost (A 1) (B 1) s = M * (K : ℝ) := by
      rw [Finset.sum_congr rfl fun s hs ↦ hC1 s (Finset.mem_range.mp hs), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]; ring
    have hsum0 : M * (K : ℝ) ≤ ∑ s ∈ Finset.range K, twoPieceCost (A 0) (B 0) s := by
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ le_max_of_le_left
        (show 0 ≤ M / (K : ℝ) ^ 2 by positivity)) (Finset.mem_range.mpr (show K - 1 < K by omega)))
      change M * (K : ℝ) ≤ max (M / (K : ℝ) ^ 2) (M / (2 : ℝ) ^ (K - m - 1) * (2 : ℝ) ^ (K - 1))
      refine le_max_of_le_right ?_
      have hne : (2 : ℝ) ^ (K - m - 1) ≠ 0 := by positivity
      have hK_le : (K : ℝ) ≤ (2 : ℝ) ^ m := by
        rw [← Real.rpow_natCast 2 m,
          ← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hK_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      rw [show K - 1 = K - m - 1 + m by omega, pow_add, div_mul_eq_mul_div,
        show M * ((2 : ℝ) ^ (K - m - 1) * (2 : ℝ) ^ m) / (2 : ℝ) ^ (K - m - 1) =
          M * (2 : ℝ) ^ m by field_simp [hne]]
      exact mul_le_mul_of_nonneg_left hK_le hM.le
    change (Finset.univ : Finset (Fin 2)).inf' Finset.univ_nonempty
      (fun lam ↦ ∑ s ∈ Finset.range K, twoPieceCost (A lam) (B lam) s) = M * (K : ℝ)
    rw [fin2_inf', hsum1, min_eq_right hsum0]
  have hadap_split : adap =
      (∑ s ∈ Finset.range (K - m), twoPieceCost (A 0) (B 0) s) + (m : ℝ) * M := by
    have h1 : adap = ∑ s ∈ Finset.range (K - m + m),
        min (twoPieceCost (A 0) (B 0) s) (twoPieceCost (A 1) (B 1) s) := by
      change ∑ s ∈ Finset.range K, (Finset.univ : Finset (Fin 2)).inf' Finset.univ_nonempty
        (fun lam ↦ twoPieceCost (A lam) (B lam) s) = _
      rw [show K - m + m = K by omega]; exact Finset.sum_congr rfl fun _ _ ↦ fin2_inf' _
    rw [h1, Finset.sum_range_add]
    congr 1
    · exact Finset.sum_congr rfl fun s hs ↦ by
        have := Finset.mem_range.mp hs; rw [hC1 s (by omega), min_eq_left (hC0_le s this)]
    · rw [Finset.sum_congr rfl fun i hi ↦ by
        have := Finset.mem_range.mp hi
        rw [hC1 (K - m + i) (by omega), min_eq_right (hC0_ge _ (Nat.le_add_right _ _))],
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hadap_lb : (m : ℝ) * M ≤ adap := by
    have : 0 ≤ ∑ s ∈ Finset.range (K - m), twoPieceCost (A 0) (B 0) s :=
      Finset.sum_nonneg fun _ _ ↦ le_max_of_le_left (show 0 ≤ M / (K : ℝ) ^ 2 by positivity)
    linarith
  have hadap_ub : adap ≤ ((m : ℝ) + 3) * M := by
    have hA0 : 0 ≤ A 0 := show 0 ≤ M / (K : ℝ) ^ 2 by positivity
    have hB0 : 0 ≤ B 0 := show 0 ≤ M / (2 : ℝ) ^ (K - m - 1) by positivity
    have h1 := sum_twoPieceCost_le hA0 hB0 (K - m)
    have hstep : ((K - m : ℕ) : ℝ) * A 0 ≤ (K : ℝ) * (M / (K : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le K m) hA0
    have hdiv : (K : ℝ) * (M / (K : ℝ) ^ 2) = M / (K : ℝ) := by field_simp [hK_pos.ne']
    have hleM : M / (K : ℝ) ≤ M := (div_le_iff₀ hK_pos).mpr (by nlinarith)
    have hmul : B 0 * (2 : ℝ) ^ (K - m) = 2 * M := by
      change M / (2 : ℝ) ^ (K - m - 1) * (2 : ℝ) ^ (K - m) = 2 * M
      have hne : (2 : ℝ) ^ (K - m - 1) ≠ 0 := by positivity
      rw [show (2 : ℝ) ^ (K - m) = (2 : ℝ) ^ (K - m - 1) * 2 by
        rw [← pow_succ, show K - m - 1 + 1 = K - m by omega]]; field_simp [hne]
    linarith [mul_nonneg hB0 zero_le_one]
  have hadap_pos : 0 < adap := lt_of_lt_of_le (mul_pos hm_pos hM) hadap_lb
  refine ⟨hfixed, hadap_lb, hadap_ub, ?_, ?_⟩
  · rw [hfixed, div_le_div_iff₀ (by positivity) hadap_pos]; nlinarith
  · rw [hfixed, div_le_div_iff₀ hadap_pos hm_pos]; nlinarith

/-- Concrete SGE realization of the tight `Θ(K / log K)` two-oracle separation for any
`0 < μ ≤ L`, `0 < R₀`, `0 < M`, and `4 ≤ K`. -/
theorem sge_separation_two_oracle {μ L R₀ M : ℝ} {K : ℕ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hR₀ : 0 < R₀) (hM : 0 < M) (hK : 4 ≤ K) :
    let m := Nat.ceil (Real.logb 2 (K : ℝ))
    ∃ (cost cL sigmaSq : Fin 2 → ℝ),
      (∀ i, 0 < cost i) ∧ (∀ i, 0 ≤ cL i) ∧ (∀ i, 0 < sigmaSq i) ∧
      let fixed := bestFixedStageCost (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty cost
        (fun R i ↦ sgeComplexity μ L (cL i) (sigmaSq i) R) R₀ K
      let adap := adaptiveStageCost (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty cost
        (fun R i ↦ sgeComplexity μ L (cL i) (sigmaSq i) R) R₀ K
      fixed = M * (K : ℝ) ∧
        (m : ℝ) * M ≤ adap ∧ adap ≤ ((m : ℝ) + 3) * M ∧
        (K : ℝ) / ((m : ℝ) + 3) ≤ fixed / adap ∧ fixed / adap ≤ (K : ℝ) / (m : ℝ) := by
  intro m
  set D₀ : ℝ := 98 * Real.sqrt (L / μ)
  have hD₀_pos : 0 < D₀ := mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos (hμ.trans_le hμL) hμ))
  have hD₀_eq : sgeCoarseCost μ L 0 = D₀ := by
    rw [sgeCoarseCost, zero_div, Real.sqrt_zero, mul_zero, mul_zero, zero_div, max_self,
      max_eq_left hD₀_pos.le]
  let A : Fin 2 → ℝ := ![M / (K : ℝ) ^ 2, M]
  let B : Fin 2 → ℝ := ![M / (2 : ℝ) ^ (K - m - 1), M / (2 : ℝ) ^ K]
  let cost : Fin 2 → ℝ := fun i ↦ A i / D₀
  let cL : Fin 2 → ℝ := fun _ ↦ 0
  let sigmaSq : Fin 2 → ℝ := fun i ↦ (B i / cost i) * (μ ^ 2 * R₀ ^ 2 / 3072)
  have hcost_pos : ∀ i, 0 < cost i := fun i ↦ div_pos (by
    fin_cases i; · exact show 0 < M / (K : ℝ) ^ 2 by positivity
    · exact hM) hD₀_pos
  have hstage : ∀ i s, cost i * sgeComplexity μ L (cL i) (sigmaSq i) (stageRadius R₀ s) =
      twoPieceCost (A i) (B i) s := fun i s ↦ by
    have h1 := sgeStageCost_eq_twoPieceCost (hcost_pos i).le hR₀.ne' μ L (cL i) (sigmaSq i) s
    rw [sgeStageCost] at h1; rw [h1]
    have hμR : μ ^ 2 * R₀ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hμ.ne') (pow_ne_zero 2 hR₀.ne')
    have hci : cost i ≠ 0 := (hcost_pos i).ne'
    rw [show cost i * sgeCoarseCost μ L (cL i) = A i by
        simp only [cL, hD₀_eq, cost]; exact div_mul_cancel₀ (A i) hD₀_pos.ne',
      show cost i * (3072 * sigmaSq i / (μ ^ 2 * R₀ ^ 2)) = B i by
        simp only [sigmaSq]; field_simp [hμR, hci]]
  refine ⟨cost, cL, sigmaSq, hcost_pos, fun _ ↦ le_rfl, fun i ↦ mul_pos (div_pos (by
    fin_cases i; · exact show 0 < M / (2 : ℝ) ^ (K - m - 1) by positivity
    · exact show 0 < M / (2 : ℝ) ^ K by positivity) (hcost_pos i)) (by positivity), ?_⟩
  have hfix : bestFixedStageCost (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty cost
      (fun R i ↦ sgeComplexity μ L (cL i) (sigmaSq i) R) R₀ K =
      twoPieceFixedCost (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty A B K :=
    Finset.inf'_congr Finset.univ_nonempty rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ hstage i s
  have hadp : adaptiveStageCost (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty cost
      (fun R i ↦ sgeComplexity μ L (cL i) (sigmaSq i) R) R₀ K =
      twoPieceAdapCost (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty A B K :=
    Finset.sum_congr rfl fun s _ ↦ Finset.inf'_congr Finset.univ_nonempty rfl fun i _ ↦ hstage i s
  rw [hfix, hadp]; exact twoPiece_separation_two_oracle hK hM

/-- Universal matching `O(K / log K)` upper bound (Corollary 1, Appendix A.2 part 3°): for any
`K ≥ 1` and finite nonempty pool with `0 ≤ A_λ, 0 ≤ B_λ`, with `m = ⌈log₂ K⌉₊`,
`twoPieceFixedCost ≤ (5 * K / (m + 1)) * twoPieceAdapCost`. -/
theorem twoPiece_fixed_le_ratio_adap {ι : Type*} (pool : Finset ι) (hne : pool.Nonempty)
    {A B : ι → ℝ} (hA : ∀ lam ∈ pool, 0 ≤ A lam) (hB : ∀ lam ∈ pool, 0 ≤ B lam)
    {K : ℕ} (hK : 1 ≤ K) :
    let m := Nat.ceil (Real.logb 2 (K : ℝ))
    twoPieceFixedCost pool hne A B K ≤
      (5 * (K : ℝ) / ((m : ℝ) + 1)) * twoPieceAdapCost pool hne A B K := by
  intro m
  have hm_le : m + 1 ≤ K := by
    have := Nat.lt_two_pow_self (n := K - 1)
    have := ceil_logb2_le_of_le_pow hK (show K ≤ 2 ^ (K - 1) by omega); omega
  let s₀ : ℕ := K - m - 1; have hs₀_add : s₀ + (m + 1) = K := by omega
  let d : ℕ → ℝ := fun s ↦ pool.inf' hne fun lam ↦ twoPieceCost (A lam) (B lam) s
  have hd_mono : Monotone d := fun _ _ hs ↦ Finset.le_inf' _ _ fun lam hlam ↦
    (Finset.inf'_le _ hlam).trans (max_le_max le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) hs) (hB lam hlam)))
  have hd_nn : ∀ s, 0 ≤ d s := fun s ↦
    Finset.le_inf' _ _ fun lam hlam ↦ le_max_of_le_left (hA lam hlam)
  obtain ⟨lamBar, hlamBar, hmin⟩ :=
    Finset.exists_mem_eq_inf' hne fun lam ↦ twoPieceCost (A lam) (B lam) s₀
  have hA_le : A lamBar ≤ d s₀ := (le_max_left _ _).trans_eq hmin.symm
  have hB_le : B lamBar * (2 : ℝ) ^ s₀ ≤ d s₀ := (le_max_right _ _).trans_eq hmin.symm
  have hpow_m : (2 : ℝ) ^ (m + 1) ≤ 4 * (K : ℝ) := by
    rw [pow_succ]; linarith [two_pow_ceil_logb2_lt_real (by exact_mod_cast hK : (1 : ℝ) ≤ (K : ℝ))]
  have hfixed_ub : twoPieceFixedCost pool hne A B K ≤ 5 * (K : ℝ) * d s₀ := by
    have h1 : twoPieceFixedCost pool hne A B K ≤
        (K : ℝ) * A lamBar + B lamBar * ((2 : ℝ) ^ K - 1) :=
      (Finset.inf'_le (fun lam ↦ ∑ s ∈ Finset.range K, twoPieceCost (A lam) (B lam) s)
        hlamBar).trans (sum_twoPieceCost_le (hA lamBar hlamBar) (hB lamBar hlamBar) K)
    have h3 : B lamBar * (2 : ℝ) ^ K ≤ 4 * (K : ℝ) * d s₀ := by
      have hmul := mul_le_mul hB_le hpow_m (by positivity) (hd_nn s₀)
      have hpow : (2 : ℝ) ^ K = (2 : ℝ) ^ s₀ * (2 : ℝ) ^ (m + 1) := by rw [← hs₀_add, pow_add]
      rw [hpow]; linarith
    linarith [mul_le_mul_of_nonneg_left hA_le (Nat.cast_nonneg K), hB lamBar hlamBar]
  have hadap_lb : ((m : ℝ) + 1) * d s₀ ≤ twoPieceAdapCost pool hne A B K := by
    have hsplit : twoPieceAdapCost pool hne A B K =
        (∑ s ∈ Finset.range s₀, d s) + ∑ i ∈ Finset.range (m + 1), d (s₀ + i) := by
      change ∑ s ∈ Finset.range K, d s = _; rw [← hs₀_add, Finset.sum_range_add]
    have htail : ((m : ℝ) + 1) * d s₀ ≤ ∑ i ∈ Finset.range (m + 1), d (s₀ + i) :=
      (show ((m : ℝ) + 1) * d s₀ = ∑ _i ∈ Finset.range (m + 1), d s₀ by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]).trans_le
        (Finset.sum_le_sum fun i _ ↦ hd_mono (Nat.le_add_right s₀ i))
    linarith [Finset.sum_nonneg (s := Finset.range s₀) fun s _ ↦ hd_nn s]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hfixed_ub (show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity),
    mul_le_mul_of_nonneg_left hadap_lb (show (0 : ℝ) ≤ 5 * (K : ℝ) by positivity)]

/-- Explicit `ε`-form of the tight two-oracle `Θ(K / log K)` SGE separation (Corollary 1):
for `0 < μ ≤ L`, `0 < R₀`, `0 < M`, `0 < ε`, and `16 * ε ≤ R₀²`,
with `K = ⌈log₂(R₀² / ε)⌉₊` and `m = ⌈log₂ K⌉₊`, there exists a two-oracle SGE instance achieving
`K / (m + 3) ≤ Fixed / Adap ≤ K / m`. -/
theorem sge_separation_two_oracle_eps {μ L R₀ M ε : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hR₀ : 0 < R₀) (hM : 0 < M) (hε : 0 < ε)
    (h16 : 16 * ε ≤ R₀ ^ 2) :
    let K := Nat.ceil (Real.logb 2 (R₀ ^ 2 / ε))
    let m := Nat.ceil (Real.logb 2 (K : ℝ))
    ∃ (cost cL sigmaSq : Fin 2 → ℝ),
      (∀ i, 0 < cost i) ∧ (∀ i, 0 ≤ cL i) ∧ (∀ i, 0 < sigmaSq i) ∧
      let fixed := bestFixedStageCost (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty cost
        (fun R i ↦ sgeComplexity μ L (cL i) (sigmaSq i) R) R₀ K
      let adap := adaptiveStageCost (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty cost
        (fun R i ↦ sgeComplexity μ L (cL i) (sigmaSq i) R) R₀ K
      fixed = M * (K : ℝ) ∧
        (m : ℝ) * M ≤ adap ∧ adap ≤ ((m : ℝ) + 3) * M ∧
        (K : ℝ) / ((m : ℝ) + 3) ≤ fixed / adap ∧ fixed / adap ≤ (K : ℝ) / (m : ℝ) := by
  have h4 : 4 ≤ Nat.ceil (Real.logb 2 (R₀ ^ 2 / ε)) := by
    have hlog16 : Real.logb 2 16 = 4 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
    have hle : (4 : ℝ) ≤ (Nat.ceil (Real.logb 2 (R₀ ^ 2 / ε)) : ℝ) :=
      (hlog16 ▸ Real.logb_le_logb_of_le (by norm_num) (by norm_num)
        ((le_div_iff₀ hε).mpr h16)).trans (Nat.le_ceil _)
    exact_mod_cast hle
  exact sge_separation_two_oracle hμ hμL hR₀ hM h4

/-- Universal matching `O(K / log K)` upper bound for SGE stage costs (Corollary 1):
for any `K ≥ 1`, `R₀ ≠ 0`, and finite nonempty pool with
`0 ≤ cost λ` and `0 ≤ sigmaSq λ`, with `m = ⌈log₂ K⌉₊`,
`bestFixedStageCost ≤ (5 * K / (m + 1)) * adaptiveStageCost`. -/
theorem sge_fixed_le_ratio_adap {ι : Type*} (pool : Finset ι) (hne : pool.Nonempty)
    (cost cL sigmaSq : ι → ℝ) {μ L R₀ : ℝ} {K : ℕ}
    (hR₀ : R₀ ≠ 0) (hcost : ∀ lam ∈ pool, 0 ≤ cost lam) (hσ : ∀ lam ∈ pool, 0 ≤ sigmaSq lam)
    (hK : 1 ≤ K) :
    let m := Nat.ceil (Real.logb 2 (K : ℝ))
    bestFixedStageCost pool hne cost (fun R lam ↦ sgeComplexity μ L (cL lam) (sigmaSq lam) R) R₀ K ≤
      (5 * (K : ℝ) / ((m : ℝ) + 1)) *
        adaptiveStageCost pool hne cost
          (fun R lam ↦ sgeComplexity μ L (cL lam) (sigmaSq lam) R) R₀ K := by
  let A : ι → ℝ := fun lam ↦ cost lam * sgeCoarseCost μ L (cL lam)
  let B : ι → ℝ := fun lam ↦ cost lam * (3072 * sigmaSq lam / (μ ^ 2 * R₀ ^ 2))
  have hstage : ∀ lam ∈ pool, ∀ s,
      cost lam * sgeComplexity μ L (cL lam) (sigmaSq lam) (stageRadius R₀ s) =
        twoPieceCost (A lam) (B lam) s := fun lam hlam s ↦
    sgeStageCost_eq_twoPieceCost (hcost lam hlam) hR₀ μ L (cL lam) (sigmaSq lam) s
  have hfix : bestFixedStageCost pool hne cost
      (fun R lam ↦ sgeComplexity μ L (cL lam) (sigmaSq lam) R) R₀ K =
      twoPieceFixedCost pool hne A B K :=
    Finset.inf'_congr hne rfl fun lam hlam ↦ Finset.sum_congr rfl fun s _ ↦ hstage lam hlam s
  have hadp : adaptiveStageCost pool hne cost
      (fun R lam ↦ sgeComplexity μ L (cL lam) (sigmaSq lam) R) R₀ K =
      twoPieceAdapCost pool hne A B K :=
    Finset.sum_congr rfl fun s _ ↦ Finset.inf'_congr hne rfl fun lam hlam ↦ hstage lam hlam s
  rw [hfix, hadp]
  exact twoPiece_fixed_le_ratio_adap pool hne
    (fun lam hlam ↦ mul_nonneg (hcost lam hlam) (sgeCoarseCost_nonneg μ L (cL lam)))
    (fun lam hlam ↦ mul_nonneg (hcost lam hlam) (div_nonneg (mul_nonneg (by norm_num) (hσ lam hlam))
      (mul_nonneg (sq_nonneg μ) (sq_nonneg R₀))))
    hK

end CorollaryKnown

end Papers.arxiv_2610_21139
