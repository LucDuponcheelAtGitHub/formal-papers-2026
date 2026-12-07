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

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2610_21139.KnownBiasSwitching
public import Papers.arxiv_2610_21139.ProjectedGradient

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Homogeneous Blocks, Projected-Gradient Reduction, and Sequential Certification

Formalization of Section 5 (Definition 2) and Section 5.1 (Homogeneous Block Planner, Block
Execution, Certified Level, Block Admissibility, Lemma 2, and Lemma 3) of Swati Gupta and Tianjiao
Li, *When is a better LLM worth paying for? Stochastic Optimization with Switching Mixed-Fidelity
Oracles*, `arXiv:2610.21139v1` (`main_arXiv.tex`), proved under
standard Lean axioms.

## Main declarations

- **Definition 2**: `IsPGReductionSubroutine`,
  `isPGReductionSubroutine_of_pointwise_affine`, `projGradMapCanonical_eq_zero_of_isMinOn`,
  `deterministicPGReduction_isPGReductionSubroutine`.
- **Homogeneous block planner, execution & certification (`Eq. (5.6)`–
  `Eq. (5.12)`)**: `BlockStopReason`, `planBlockAux`, `planBlockEndpoint`,
  `planBlockStopReason`, `BlockTrialSpace`, `blockTrialMeasure`, `blockContractIter`, `blockRun`,
  `certifiedLevel`, `IsBlockAdmissible`.
- **Lemmas 2–3**:
  `block_validity`, `SeqBlockOutcome`, `seqBlockScan`, `seqBlockOutcome`, `seqBlockBest`,
  `seqBlockTrials`, `seqBlockFail`, `seqBlockOutcome_spec`, `measurable_seqBlockOutcome`,
  `sequential_block_certification`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_21139

open MeasureTheory Set

universe u

/-! ### 1. Projected-gradient reduction subroutines (Definition 2) -/

/-- A valid projected-gradient reduction subroutine (Definition 2): `Ttilde R lam ≥ 0` for
`R > 0`, `pgReduce lam · R ·` is
jointly measurable and preserves `X`, and for every PG-admissible oracle `lam` at `R > 0` and
independent `X`-valued `L²`-integrable random warm start `Y` with `E‖Y - xStar‖² ≤ R²`, the
canonical projected-gradient norm at the output is integrable on `μin.prod νp` with expectation
at most `√2 * μ * R / 16`. -/
structure IsPGReductionSubroutine {d : ℕ} {ι : Type*} {Ωp : Type u} [MeasurableSpace Ωp]
    (νp : Measure Ωp) (X : Set (EuclideanSpace ℝ (Fin d)))
    (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
    (μ L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (bias : ι → ℝ) (admPG : ℝ → ℝ → Prop) (Ttilde : ℝ → ι → ℝ)
    (pgReduce : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωp → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Nonnegativity of the oracle complexity bound at positive target radii. -/
  complexity_nonneg : ∀ lam R, 0 < R → 0 ≤ Ttilde R lam
  /-- Joint measurability of the transition map in `(y, ω)`. -/
  measurable_uncurry : ∀ lam R, Measurable (Function.uncurry fun y ω ↦ pgReduce lam y R ω)
  /-- Feasibility preservation `y ∈ X → pgReduce lam y R ω ∈ X`. -/
  mem_X : ∀ lam y R ω, y ∈ X → pgReduce lam y R ω ∈ X
  /-- Random-input projected-gradient reduction bound on `μin.prod νp`. -/
  pg_bound : ∀ lam R, 0 < R → admPG R (bias lam) →
    ∀ {Ωin : Type u} [MeasurableSpace Ωin] (μin : Measure Ωin) [IsProbabilityMeasure μin]
      (Y : Ωin → EuclideanSpace ℝ (Fin d)),
      Measurable Y → (∀ ω, Y ω ∈ X) →
      Integrable (fun ω ↦ ‖Y ω - xStar‖ ^ 2) μin → (∫ ω, ‖Y ω - xStar‖ ^ 2 ∂μin ≤ R ^ 2) →
      Integrable (fun p : Ωin × Ωp ↦
        ‖projGradMapCanonical X hXne hXclosed hXconv L f (pgReduce lam (Y p.1) R p.2)‖)
        (μin.prod νp) ∧
      ∫ p : Ωin × Ωp,
        ‖projGradMapCanonical X hXne hXclosed hXconv L f (pgReduce lam (Y p.1) R p.2)‖
        ∂(μin.prod νp) ≤ Real.sqrt 2 * μ * R / 16

/-- Fubini/Tonelli bridge: a jointly measurable `X`-invariant kernel satisfying a pointwise affine
expected projected-gradient bound `∫ ω, ‖PG_X(pgReduce lam y R ω)‖ ∂νp ≤ a * ‖y - xStar‖ + b`
with `0 ≤ a` and `a * R + b ≤ √2 * μ * R / 16` satisfies `IsPGReductionSubroutine`. -/
theorem isPGReductionSubroutine_of_pointwise_affine {d : ℕ} {ι : Type*} {Ωp : Type u}
    [MeasurableSpace Ωp] {νp : Measure Ωp} [IsProbabilityMeasure νp]
    {X : Set (EuclideanSpace ℝ (Fin d))}
    (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
    {μ L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex μ L f)
    {xStar : EuclideanSpace ℝ (Fin d)}
    {bias : ι → ℝ} {admPG : ℝ → ℝ → Prop} {Ttilde : ℝ → ι → ℝ}
    {pgReduce : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωp → EuclideanSpace ℝ (Fin d)}
    (hT : ∀ lam R, 0 < R → 0 ≤ Ttilde R lam)
    (hmeas : ∀ lam R, Measurable (Function.uncurry fun y ω ↦ pgReduce lam y R ω))
    (hmem : ∀ lam y R ω, y ∈ X → pgReduce lam y R ω ∈ X)
    (hpt : ∀ lam R, 0 < R → admPG R (bias lam) →
      ∃ a b : ℝ, 0 ≤ a ∧ a * R + b ≤ Real.sqrt 2 * μ * R / 16 ∧
        (∀ y ∈ X, Integrable (fun ω ↦
          ‖projGradMapCanonical X hXne hXclosed hXconv L f (pgReduce lam y R ω)‖) νp) ∧
        (∀ y ∈ X, ∫ ω,
          ‖projGradMapCanonical X hXne hXclosed hXconv L f (pgReduce lam y R ω)‖ ∂νp ≤
            a * ‖y - xStar‖ + b)) :
    IsPGReductionSubroutine νp X hXne hXclosed hXconv μ L f xStar bias admPG Ttilde pgReduce := by
  refine ⟨hT, hmeas, hmem, fun lam R hR hadm Ωin _ μin _ Y hYmeas hYmem hYint hYsq ↦ ?_⟩
  obtain ⟨a, b, ha, hab, hint_y, hbound_y⟩ := hpt lam R hR hadm
  let g : Ωin × Ωp → ℝ := fun p ↦
    ‖projGradMapCanonical X hXne hXclosed hXconv L f (pgReduce lam (Y p.1) R p.2)‖
  have hpg_meas := measurable_projGradMap X hXne hXclosed hXconv hf (1 / (2 * L))
  have hg_meas : Measurable g :=
    (hpg_meas.comp ((hmeas lam R).comp ((hYmeas.comp measurable_fst).prodMk measurable_snd))).norm
  have hnorm_int : Integrable (fun ω₁ : Ωin ↦ ‖Y ω₁ - xStar‖) μin :=
    ((integrable_const (1 : ℝ)).add hYint).mono'
      (hYmeas.sub measurable_const).norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω₁ ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        change ‖Y ω₁ - xStar‖ ≤ 1 + ‖Y ω₁ - xStar‖ ^ 2
        nlinarith [sq_nonneg (‖Y ω₁ - xStar‖ - 1)])
  have hnorm_le_R : ∫ ω₁, ‖Y ω₁ - xStar‖ ∂μin ≤ R := by
    have h2R : ∫ ω₁, (2 * R) * ‖Y ω₁ - xStar‖ ∂μin ≤ ∫ ω₁, (R ^ 2 + ‖Y ω₁ - xStar‖ ^ 2) ∂μin :=
      integral_mono (hnorm_int.const_mul (2 * R)) ((integrable_const (R ^ 2)).add hYint)
        fun ω₁ ↦ by nlinarith [sq_nonneg (‖Y ω₁ - xStar‖ - R)]
    rw [integral_const_mul, integral_add (integrable_const _) hYint, integral_const,
      probReal_univ, smul_eq_mul, one_mul] at h2R; nlinarith
  have hdom : Integrable (fun ω₁ : Ωin ↦ a * ‖Y ω₁ - xStar‖ + b) μin :=
    (hnorm_int.const_mul a).add (integrable_const b)
  have hg_int : Integrable g (μin.prod νp) := (integrable_prod_iff hg_meas.aestronglyMeasurable).mpr
    ⟨Filter.Eventually.of_forall fun ω₁ ↦ hint_y (Y ω₁) (hYmem ω₁),
      hdom.mono' hg_meas.aestronglyMeasurable.norm.integral_prod_right'
        (Filter.Eventually.of_forall fun ω₁ ↦ by
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
            show (fun ω₂ ↦ ‖g (ω₁, ω₂)‖) = fun ω₂ ↦ g (ω₁, ω₂) from
              funext fun _ ↦ Real.norm_of_nonneg (norm_nonneg _)]
          exact hbound_y (Y ω₁) (hYmem ω₁))⟩
  refine ⟨hg_int, ?_⟩
  rw [MeasureTheory.integral_prod g hg_int]
  have hle := integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hdom
    (Filter.Eventually.of_forall fun ω₁ ↦ hbound_y (Y ω₁) (hYmem ω₁))
  rw [integral_add (hnorm_int.const_mul a) (integrable_const b), integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  linarith [mul_le_mul_of_nonneg_left hnorm_le_R ha]

/-- The canonical projected-gradient mapping vanishes at any constrained minimizer `xStar ∈ X`
of an `L`-smooth `μ`-strongly convex objective `f`. -/
theorem projGradMapCanonical_eq_zero_of_isMinOn {d : ℕ} {μ L : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex μ L f)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar) :
    projGradMapCanonical X hXne hXclosed hXconv L f xStar = 0 := by
  have hdesc := projGradMapCanonical_descent_le hXne hXclosed hXconv hf hxStar
  have hle : f xStar ≤ f (projGradStep X hXne hXclosed hXconv f (1 / (2 * L)) xStar) :=
    hmin (projGradStep_mem X hXne hXclosed hXconv f (1 / (2 * L)) xStar)
  have hpos : 0 < 1 / (4 * L) := by have := hf.L_pos; positivity
  have hsq : ‖projGradMapCanonical X hXne hXclosed hXconv L f xStar‖ ^ 2 ≤ 0 := by nlinarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

/-- Concrete witness inhabiting `IsPGReductionSubroutine` on any constrained minimizer `xStar ∈ X`
of an `L`-smooth `μ`-strongly convex objective `f`. -/
theorem deterministicPGReduction_isPGReductionSubroutine {d : ℕ} {ι : Type*} {Ωp : Type u}
    [MeasurableSpace Ωp] (νp : Measure Ωp) [IsProbabilityMeasure νp]
    {X : Set (EuclideanSpace ℝ (Fin d))}
    (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
    {μ L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex μ L f)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar)
    (bias : ι → ℝ) :
    IsPGReductionSubroutine νp X hXne hXclosed hXconv μ L f xStar bias (fun _ _ ↦ True)
      (fun _ _ ↦ 1) (fun _ _ _ _ ↦ xStar) :=
  isPGReductionSubroutine_of_pointwise_affine hXne hXclosed hXconv hf
    (fun _ _ _ ↦ zero_le_one) (fun _ _ ↦ measurable_const) (fun _ _ _ _ _ ↦ hxStar)
    (fun _ R hR _ ↦ ⟨0, 0, le_rfl,
      by simp only [zero_mul, add_zero]; have := hf.mu_pos; positivity,
      fun _ _ ↦ integrable_const _, fun _ _ ↦ by
        rw [projGradMapCanonical_eq_zero_of_isMinOn hXne hXclosed hXconv hf hxStar hmin,
          norm_zero, integral_zero, zero_mul, add_zero]⟩)

/-! ### 2. Homogeneous block planner, block execution, certified level, and admissibility -/

/-- Stopping reason for a planned homogeneous block
(`Eq. (5.6)`–`Eq. (5.8)`). -/
inductive BlockStopReason where
  | budget
  | economicSwitch
  | finalTarget
  deriving DecidableEq, Repr

section BlockPlanner

variable {ι : Type*} (pool : Finset ι) (stageCost : ι → ℕ → ℝ) (B : ℝ)

/-- Structural-recursion block planner computing `(t, stopReason)` starting from stage `k` with
accumulated uncertified training cost `W` and remaining stage fuel `fuel`. -/
noncomputable def planBlockAux (K : ℕ) (lam : ι) : ℕ → ℕ → ℝ → ℕ × BlockStopReason
  | 0, k, W =>
      @ite _ (B < W + stageCost lam k) (Classical.propDecidable _) (k + 1, .budget)
        (@ite _ (k < K - 1 ∧ ∃ ν ∈ pool, stageCost ν (k + 1) < stageCost lam (k + 1))
          (Classical.propDecidable _) (k + 1, .economicSwitch) (k + 1, .finalTarget))
  | fuel + 1, k, W =>
      @ite _ (B < W + stageCost lam k) (Classical.propDecidable _) (k + 1, .budget)
        (@ite _ (k < K - 1 ∧ ∃ ν ∈ pool, stageCost ν (k + 1) < stageCost lam (k + 1))
          (Classical.propDecidable _) (k + 1, .economicSwitch)
          (if K - 1 ≤ k then (k + 1, .finalTarget)
           else planBlockAux K lam fuel (k + 1) (W + stageCost lam k)))

/-- Planned target endpoint `t` of a homogeneous block starting at level `s` with oracle `lam`. -/
noncomputable def planBlockEndpoint (K s : ℕ) (lam : ι) : ℕ :=
  (planBlockAux pool stageCost B K lam (K - 1 - s) s 0).1

/-- Definitional unfolding of `planBlockEndpoint`. -/
theorem planBlockEndpoint_def (K s : ℕ) (lam : ι) :
    planBlockEndpoint pool stageCost B K s lam =
      (planBlockAux pool stageCost B K lam (K - 1 - s) s 0).1 := by rfl

/-- Planned stopping reason of a homogeneous block starting at level `s` with oracle `lam`. -/
noncomputable def planBlockStopReason (K s : ℕ) (lam : ι) : BlockStopReason :=
  (planBlockAux pool stageCost B K lam (K - 1 - s) s 0).2

/-- Definitional unfolding of `planBlockStopReason`. -/
theorem planBlockStopReason_def (K s : ℕ) (lam : ι) :
    planBlockStopReason pool stageCost B K s lam =
      (planBlockAux pool stageCost B K lam (K - 1 - s) s 0).2 := by rfl

private lemma planBlockAux_spec (K s : ℕ) (lam : ι) :
    ∀ fuel k W, s ≤ k → k + fuel = K - 1 → s < K →
      W = ∑ j ∈ Finset.Ico s k, stageCost lam j →
      (let res := planBlockAux pool stageCost B K lam fuel k W
       k < res.1 ∧ res.1 ≤ K ∧
       (W ≤ B → ∑ j ∈ Finset.Ico s (res.1 - 1), stageCost lam j ≤ B) ∧
       ((∀ j ∈ Finset.Ico s (k + 1), ∀ ν ∈ pool, stageCost lam j ≤ stageCost ν j) →
         ∀ j ∈ Finset.Ico s res.1, ∀ ν ∈ pool, stageCost lam j ≤ stageCost ν j) ∧
       (res.2 = .budget → B < ∑ j ∈ Finset.Ico s res.1, stageCost lam j) ∧
       (res.2 = .economicSwitch →
         res.1 < K ∧ ∃ ν ∈ pool, stageCost ν res.1 < stageCost lam res.1) ∧
       (res.2 = .finalTarget → res.1 = K))
  | 0, k, W, hsk, hfuel, hsK, hW => by
      dsimp only [planBlockAux]
      have hsum : W + stageCost lam k = ∑ j ∈ Finset.Ico s (k + 1), stageCost lam j := by
        rw [hW, Finset.sum_Ico_succ_top hsk]
      split_ifs with h1 h2
      · exact ⟨Nat.lt_succ_self k, by omega, fun hWB ↦ by simpa [hW] using hWB,
          fun h ↦ h, fun _ ↦ hsum ▸ h1, by simp, by simp⟩
      · omega
      · exact ⟨Nat.lt_succ_self k, by omega, fun hWB ↦ by simpa [hW] using hWB,
          fun h ↦ h, by simp, by simp, fun _ ↦ by omega⟩
  | fuel + 1, k, W, hsk, hfuel, hsK, hW => by
      dsimp only [planBlockAux]
      have hsum : W + stageCost lam k = ∑ j ∈ Finset.Ico s (k + 1), stageCost lam j := by
        rw [hW, Finset.sum_Ico_succ_top hsk]
      split_ifs with h1 h2 h3
      · exact ⟨Nat.lt_succ_self k, by omega, fun hWB ↦ by simpa [hW] using hWB,
          fun h ↦ h, fun _ ↦ hsum ▸ h1, by simp, by simp⟩
      · exact ⟨Nat.lt_succ_self k, by omega, fun hWB ↦ by simpa [hW] using hWB,
          fun h ↦ h, by simp, fun _ ↦ ⟨by omega, h2.2⟩, by simp⟩
      · omega
      · have ih := planBlockAux_spec K s lam fuel (k + 1) (W + stageCost lam k)
          (by omega) (by omega) hsK hsum
        refine ⟨Nat.lt_trans (Nat.lt_succ_self k) ih.1, ih.2.1, fun _ ↦ ih.2.2.1 (not_lt.mp h1),
          fun hopt ↦ ih.2.2.2.1 fun j hj ν hν ↦ ?_, ih.2.2.2.2.1, ih.2.2.2.2.2.1, ih.2.2.2.2.2.2⟩
        rcases Finset.mem_Ico.mp hj with ⟨hsj, hjk⟩
        by_cases hjeq : j = k + 1
        · exact hjeq ▸ not_lt.mp fun hlt ↦ h2 ⟨by omega, ν, hν, hlt⟩
        · exact hopt j (Finset.mem_Ico.mpr ⟨hsj, by omega⟩) ν hν

/-- Whenever `s < K`, the planned block endpoint strictly advances past `s`. -/
theorem planBlockEndpoint_gt {K s : ℕ} (hsK : s < K) (lam : ι) :
    s < planBlockEndpoint pool stageCost B K s lam :=
  (planBlockAux_spec pool stageCost B K s lam (K - 1 - s) s 0 le_rfl (by omega) hsK (by simp)).1

/-- Whenever `s < K`, the planned block endpoint does not exceed `K`. -/
theorem planBlockEndpoint_le {K s : ℕ} (hsK : s < K) (lam : ι) :
    planBlockEndpoint pool stageCost B K s lam ≤ K :=
  (planBlockAux_spec pool stageCost B K s lam (K - 1 - s) s 0 le_rfl (by omega) hsK (by simp)).2.1

/-- Uncertified-training budget invariant (`Eq. (5.9)`): for `s < K` and `0 ≤ B`,
`∑ k ∈ [s, t - 1), stageCost lam k ≤ B`. -/
theorem sum_stageCost_planBlock_le {B : ℝ} (hB : 0 ≤ B) {K s : ℕ} (hsK : s < K) (lam : ι) :
    ∑ k ∈ Finset.Ico s (planBlockEndpoint pool stageCost B K s lam - 1), stageCost lam k ≤ B :=
  (planBlockAux_spec pool stageCost B K s lam (K - 1 - s) s 0 le_rfl (by omega) hsK
    (by simp)).2.2.1 hB

/-- Stagewise economic optimality throughout a planned block (`Eq. (5.28)`):
if `lam` minimizes `stageCost · s` over `pool`, then `lam` remains minimal over `pool` at every
stage `k ∈ [s, t)`, including the terminal stage `t - 1`. -/
theorem planBlock_stagewise_le {K s : ℕ} (hsK : s < K) {lam : ι}
    (hmin : ∀ ν ∈ pool, stageCost lam s ≤ stageCost ν s) :
    ∀ k ∈ Finset.Ico s (planBlockEndpoint pool stageCost B K s lam),
      ∀ ν ∈ pool, stageCost lam k ≤ stageCost ν k :=
  (planBlockAux_spec pool stageCost B K s lam (K - 1 - s) s 0 le_rfl (by omega) hsK
    (by simp)).2.2.2.1 fun j hj ν hν ↦ by
      have : j = s := by have := Finset.mem_Ico.mp hj; omega
      exact this ▸ hmin ν hν

/-- Budget stopping characterization: stopping with `.budget` implies `B < ∑_{k=s}^{t-1} C_λ(k)`. -/
theorem planBlockStopReason_budget_lt {K s : ℕ} (hsK : s < K) (lam : ι)
    (hreason : planBlockStopReason pool stageCost B K s lam = .budget) :
    B < ∑ k ∈ Finset.Ico s (planBlockEndpoint pool stageCost B K s lam), stageCost lam k :=
  (planBlockAux_spec pool stageCost B K s lam (K - 1 - s) s 0 le_rfl (by omega) hsK
    (by simp)).2.2.2.2.1 hreason

/-- Economic-switch stopping characterization: stopping with `.economicSwitch` implies `t < K`
and strict superiority of some `ν ∈ pool` at stage `t`. -/
theorem planBlockStopReason_economicSwitch {K s : ℕ} (hsK : s < K) (lam : ι)
    (hreason : planBlockStopReason pool stageCost B K s lam = .economicSwitch) :
    planBlockEndpoint pool stageCost B K s lam < K ∧
      ∃ ν ∈ pool, stageCost ν (planBlockEndpoint pool stageCost B K s lam) <
        stageCost lam (planBlockEndpoint pool stageCost B K s lam) :=
  (planBlockAux_spec pool stageCost B K s lam (K - 1 - s) s 0 le_rfl (by omega) hsK
    (by simp)).2.2.2.2.2.1 hreason

/-- Final-target stopping characterization: stopping with `.finalTarget` implies `t = K`. -/
theorem planBlockStopReason_finalTarget {K s : ℕ} (hsK : s < K) (lam : ι)
    (hreason : planBlockStopReason pool stageCost B K s lam = .finalTarget) :
    planBlockEndpoint pool stageCost B K s lam = K :=
  (planBlockAux_spec pool stageCost B K s lam (K - 1 - s) s 0 le_rfl (by omega) hsK
    (by simp)).2.2.2.2.2.2 hreason

/-- Single-stage specialization (`B = 0` when `0 < C_λ(s)`, or any `B < C_λ(s)`): the planned
block terminates immediately at `t = s + 1` with reason `.budget`. -/
theorem planBlock_eq_succ_of_lt_stageCost {B : ℝ} (K s : ℕ) {lam : ι}
    (hB : B < stageCost lam s) :
    planBlockEndpoint pool stageCost B K s lam = s + 1 ∧
      planBlockStopReason pool stageCost B K s lam = .budget := by
  unfold planBlockEndpoint planBlockStopReason; cases K - 1 - s <;> simp [planBlockAux, hB]

end BlockPlanner

/-- Sample space for one independent homogeneous-block trial: an infinite sequence of contraction
seeds paired with one terminal PG-reduction seed. -/
abbrev BlockTrialSpace (Ωs Ωp : Type u) : Type u := (ℕ → Ωs) × Ωp

/-- Product probability measure on `BlockTrialSpace Ωs Ωp`. -/
noncomputable def blockTrialMeasure {Ωs Ωp : Type u} [MeasurableSpace Ωs] [MeasurableSpace Ωp]
    (νs : Measure Ωs) (νp : Measure Ωp) : Measure (BlockTrialSpace Ωs Ωp) :=
  (Measure.infinitePi fun _ : ℕ ↦ νs).prod νp

/-- Definitional unfolding of `blockTrialMeasure`. -/
theorem blockTrialMeasure_def {Ωs Ωp : Type u} [MeasurableSpace Ωs] [MeasurableSpace Ωp]
    (νs : Measure Ωs) (νp : Measure Ωp) :
    blockTrialMeasure νs νp = (Measure.infinitePi fun _ : ℕ ↦ νs).prod νp := by rfl

/-- Probability measure instance for `blockTrialMeasure νs νp`. -/
instance instIsProbabilityMeasureBlockTrialMeasure {Ωs Ωp : Type u}
    [MeasurableSpace Ωs] [MeasurableSpace Ωp] (νs : Measure Ωs) (νp : Measure Ωp)
    [IsProbabilityMeasure νs] [IsProbabilityMeasure νp] :
    IsProbabilityMeasure (blockTrialMeasure νs νp) := by
  dsimp only [blockTrialMeasure]; infer_instance

section BlockExecution

variable {d : ℕ} {ι : Type*} {Ωs Ωp : Type u}

/-- Executes `m` consecutive distance-contraction stages starting at level `s` with fixed oracle
`lam`, consuming independent seeds `ω 0, ..., ω (m - 1)`. -/
noncomputable def blockContractIter
    (contract : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωs → EuclideanSpace ℝ (Fin d))
    (R₀ : ℝ) (s : ℕ) (lam : ι) (y : EuclideanSpace ℝ (Fin d)) :
    ℕ → (ℕ → Ωs) → EuclideanSpace ℝ (Fin d)
  | 0, _ => y
  | m + 1, ω =>
      contract lam (blockContractIter contract R₀ s lam y m ω) (stageRadius R₀ (s + m)) (ω m)

/-- Joint measurability of `blockContractIter` in `(y, ω)`. -/
theorem measurable_blockContractIter_uncurry [MeasurableSpace Ωs]
    {contract : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωs → EuclideanSpace ℝ (Fin d)}
    (hmeas : ∀ lam R, Measurable (Function.uncurry fun y ω ↦ contract lam y R ω))
    (R₀ : ℝ) (s : ℕ) (lam : ι) (m : ℕ) :
    Measurable (Function.uncurry fun y (ω : ℕ → Ωs) ↦
      blockContractIter contract R₀ s lam y m ω) := by
  induction m with
  | zero => exact measurable_fst
  | succ m ih =>
      exact (hmeas lam (stageRadius R₀ (s + m))).comp
        (ih.prodMk ((measurable_pi_apply m).comp measurable_snd))

/-- Feasibility preservation of `blockContractIter`. -/
theorem blockContractIter_mem {X : Set (EuclideanSpace ℝ (Fin d))}
    {contract : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωs → EuclideanSpace ℝ (Fin d)}
    (hmem : ∀ lam y R ω, y ∈ X → contract lam y R ω ∈ X) (R₀ : ℝ) (s : ℕ) (lam : ι)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ X) (m : ℕ) (ω : ℕ → Ωs) :
    blockContractIter contract R₀ s lam y m ω ∈ X := by
  induction m with
  | zero => exact hy
  | succ m ih => exact hmem lam _ _ _ ih

/-- `blockContractIter ... m` depends only on coordinates `0, ..., m - 1`. -/
theorem blockContractIter_update_of_le
    (contract : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωs → EuclideanSpace ℝ (Fin d))
    (R₀ : ℝ) (s : ℕ) (lam : ι) (y : EuclideanSpace ℝ (Fin d))
    {m n : ℕ} (hmn : m ≤ n) (ω : ℕ → Ωs) (a : Ωs) :
    blockContractIter contract R₀ s lam y m (Function.update ω n a) =
      blockContractIter contract R₀ s lam y m ω := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [blockContractIter, ih (Nat.le_of_succ_le hmn),
        Function.update_of_ne (show m ≠ n by omega)]

/-- One independent trial of a homogeneous block `\mathsf{Block}(y; s, t, λ)`
(`Eq. (5.10)`): `t - 1 - s` contraction stages followed by one terminal
projected-gradient reduction at radius `R_{t - 1}`. -/
noncomputable def blockRun
    (contract : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωs → EuclideanSpace ℝ (Fin d))
    (pgReduce : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωp → EuclideanSpace ℝ (Fin d))
    (R₀ : ℝ) (s t : ℕ) (lam : ι) (y : EuclideanSpace ℝ (Fin d))
    (ω : BlockTrialSpace Ωs Ωp) : EuclideanSpace ℝ (Fin d) :=
  pgReduce lam (blockContractIter contract R₀ s lam y (t - 1 - s) ω.1)
    (stageRadius R₀ (t - 1)) ω.2

/-- Definitional unfolding of `blockRun`. -/
theorem blockRun_def
    (contract : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωs → EuclideanSpace ℝ (Fin d))
    (pgReduce : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωp → EuclideanSpace ℝ (Fin d))
    (R₀ : ℝ) (s t : ℕ) (lam : ι) (y : EuclideanSpace ℝ (Fin d))
    (ω : BlockTrialSpace Ωs Ωp) :
    blockRun contract pgReduce R₀ s t lam y ω =
      pgReduce lam (blockContractIter contract R₀ s lam y (t - 1 - s) ω.1)
        (stageRadius R₀ (t - 1)) ω.2 := by rfl

/-- Joint measurability of `blockRun` in `(y, ω)`. -/
theorem measurable_blockRun_uncurry [MeasurableSpace Ωs] [MeasurableSpace Ωp]
    {contract : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωs → EuclideanSpace ℝ (Fin d)}
    {pgReduce : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωp → EuclideanSpace ℝ (Fin d)}
    (hmeasC : ∀ lam R, Measurable (Function.uncurry fun y ω ↦ contract lam y R ω))
    (hmeasPG : ∀ lam R, Measurable (Function.uncurry fun y ω ↦ pgReduce lam y R ω))
    (R₀ : ℝ) (s t : ℕ) (lam : ι) :
    Measurable (Function.uncurry fun y (ω : BlockTrialSpace Ωs Ωp) ↦
      blockRun contract pgReduce R₀ s t lam y ω) :=
  (hmeasPG lam (stageRadius R₀ (t - 1))).comp
    (((measurable_blockContractIter_uncurry hmeasC R₀ s lam (t - 1 - s)).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd))

/-- Feasibility preservation of `blockRun`. -/
theorem blockRun_mem {X : Set (EuclideanSpace ℝ (Fin d))}
    {contract : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωs → EuclideanSpace ℝ (Fin d)}
    {pgReduce : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωp → EuclideanSpace ℝ (Fin d)}
    (hmemC : ∀ lam y R ω, y ∈ X → contract lam y R ω ∈ X)
    (hmemPG : ∀ lam y R ω, y ∈ X → pgReduce lam y R ω ∈ X)
    (R₀ : ℝ) (s t : ℕ) (lam : ι) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ X)
    (ω : BlockTrialSpace Ωs Ωp) :
    blockRun contract pgReduce R₀ s t lam y ω ∈ X :=
  hmemPG lam _ _ _ (blockContractIter_mem hmemC R₀ s lam hy (t - 1 - s) ω.1)

end BlockExecution

section CertifiedLevel

variable {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
  (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
  (μ L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (R₀ : ℝ)

/-- Finite set of levels certified by `y` inside `[s, t]` (`Eq. (5.11)`). -/
@[expose]
noncomputable def certifiedLevelSet (s t : ℕ) (y : EuclideanSpace ℝ (Fin d)) : Finset ℕ :=
  insert s <| @Finset.filter ℕ
    (fun j ↦ ‖projGradMapCanonical X hXne hXclosed hXconv L f y‖ ≤
      Real.sqrt 2 * μ * stageRadius R₀ (j - 1) / 4)
    (Classical.decPred _) (Finset.Icc (s + 1) t)

/-- Certified progress level `\mathsf{Lev}_{s,t}(y)` (`Eq. (5.11)`). -/
noncomputable def certifiedLevel (s t : ℕ) (y : EuclideanSpace ℝ (Fin d)) : ℕ :=
  (certifiedLevelSet X hXne hXclosed hXconv μ L f R₀ s t y).max' (Finset.insert_nonempty s _)

/-- Definitional unfolding of `certifiedLevel`. -/
theorem certifiedLevel_def (s t : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    certifiedLevel X hXne hXclosed hXconv μ L f R₀ s t y =
      (certifiedLevelSet X hXne hXclosed hXconv μ L f R₀ s t y).max'
        (Finset.insert_nonempty s _) := by rfl

/-- Lower bound `s ≤ certifiedLevel ... s t y`. -/
theorem le_certifiedLevel (s t : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    s ≤ certifiedLevel X hXne hXclosed hXconv μ L f R₀ s t y :=
  Finset.le_max' _ s (Finset.mem_insert_self s _)

/-- Upper bound `certifiedLevel ... s t y ≤ t` whenever `s ≤ t`. -/
theorem certifiedLevel_le {s t : ℕ} (hst : s ≤ t) (y : EuclideanSpace ℝ (Fin d)) :
    certifiedLevel X hXne hXclosed hXconv μ L f R₀ s t y ≤ t :=
  Finset.max'_le _ _ _ fun j hj ↦ by
    rcases Finset.mem_insert.mp hj with rfl | hjf
    · exact hst
    · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hjf).1).2

/-- Full-block certification equivalence: for `s < t`, `certifiedLevel ... s t y = t` if and only
if `‖PG_X(y)‖ ≤ √2 * μ * R_{t - 1} / 4`. -/
theorem certifiedLevel_eq_right_iff {s t : ℕ} (hst : s < t) (y : EuclideanSpace ℝ (Fin d)) :
    certifiedLevel X hXne hXclosed hXconv μ L f R₀ s t y = t ↔
      ‖projGradMapCanonical X hXne hXclosed hXconv L f y‖ ≤
        Real.sqrt 2 * μ * stageRadius R₀ (t - 1) / 4 := by
  constructor
  · intro heq
    have hmem := Finset.max'_mem (certifiedLevelSet X hXne hXclosed hXconv μ L f R₀ s t y)
      (Finset.insert_nonempty s _)
    rw [show (certifiedLevelSet X hXne hXclosed hXconv μ L f R₀ s t y).max' _ = t from heq] at hmem
    rcases Finset.mem_insert.mp hmem with hts | htf
    · omega
    · exact (Finset.mem_filter.mp htf).2
  · intro hbound
    exact le_antisymm (certifiedLevel_le X hXne hXclosed hXconv μ L f R₀ hst.le y)
      (Finset.le_max' _ t (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hst, le_rfl⟩, hbound⟩)))

/-- Strict failure equivalence: for `s < t`, `certifiedLevel ... s t y < t` if and only if
`√2 * μ * R_{t - 1} / 4 < ‖PG_X(y)‖`. -/
theorem certifiedLevel_lt_right_iff {s t : ℕ} (hst : s < t) (y : EuclideanSpace ℝ (Fin d)) :
    certifiedLevel X hXne hXclosed hXconv μ L f R₀ s t y < t ↔
      Real.sqrt 2 * μ * stageRadius R₀ (t - 1) / 4 <
        ‖projGradMapCanonical X hXne hXclosed hXconv L f y‖ := by
  have hle := certifiedLevel_le X hXne hXclosed hXconv μ L f R₀ hst.le y
  rw [lt_iff_le_and_ne, and_iff_right hle, ne_eq,
    certifiedLevel_eq_right_iff X hXne hXclosed hXconv μ L f R₀ hst y, not_le]

/-- Certified squared-distance invariant (via Lemma 1): if `s < certifiedLevel ... s t y`, then
`‖y - xStar‖ ^ 2 ≤ stageRadiusSq R₀ (certifiedLevel ... s t y)`. -/
theorem norm_sub_opt_sq_le_stageRadiusSq_of_lt_certifiedLevel
    {X : Set (EuclideanSpace ℝ (Fin d))}
    (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
    {μ L R₀ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex μ L f)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar)
    (hR₀ : 0 < R₀) {s t : ℕ} {y : EuclideanSpace ℝ (Fin d)}
    (hlt : s < certifiedLevel X hXne hXclosed hXconv μ L f R₀ s t y) :
    ‖y - xStar‖ ^ 2 ≤
      stageRadiusSq R₀ (certifiedLevel X hXne hXclosed hXconv μ L f R₀ s t y) := by
  set j := certifiedLevel X hXne hXclosed hXconv μ L f R₀ s t y
  have hmem : j ∈ certifiedLevelSet X hXne hXclosed hXconv μ L f R₀ s t y :=
    Finset.max'_mem (certifiedLevelSet X hXne hXclosed hXconv μ L f R₀ s t y)
      (Finset.insert_nonempty s _)
  rcases Finset.mem_insert.mp hmem with hjs | hjf
  · omega
  · obtain ⟨hjIcc, hpg⟩ := Finset.mem_filter.mp hjf
    have hj1 : 1 ≤ j := by have := Finset.mem_Icc.mp hjIcc; omega
    have hcert := norm_sub_opt_sq_le_half_sq_of_projGradMapCanonical_le hXne hXclosed hXconv hf
      hxStar hmin (stageRadius_pos hR₀ (j - 1)).le hpg
    have hrad : (stageRadius R₀ (j - 1)) ^ 2 / 2 = stageRadiusSq R₀ j := by
      rw [stageRadius_sq, stageRadiusSq_def, stageRadiusSq_def, div_div, ← pow_succ,
        Nat.sub_add_cancel hj1]
    exact hcert.trans_eq hrad

/-- Borel measurability of `certifiedLevel` for any `L`-smooth `μ`-strongly convex objective `f`. -/
theorem measurable_certifiedLevel {μ L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothStronglyConvex μ L f) (R₀ : ℝ) (s t : ℕ) :
    Measurable (certifiedLevel X hXne hXclosed hXconv μ L f R₀ s t) := by
  have hgn : Measurable (fun y ↦ ‖projGradMapCanonical X hXne hXclosed hXconv L f y‖) :=
    (measurable_projGradMap X hXne hXclosed hXconv hf (1 / (2 * L))).norm
  refine measurable_to_countable' fun j ↦ ?_
  let c : ℕ → ℝ := fun i ↦ Real.sqrt 2 * μ * stageRadius R₀ (i - 1) / 4
  have hset_eq : (certifiedLevel X hXne hXclosed hXconv μ L f R₀ s t) ⁻¹' {j} =
      (if j = s then Set.univ else if j ∈ Finset.Icc (s + 1) t then
        {y | ‖projGradMapCanonical X hXne hXclosed hXconv L f y‖ ≤ c j} else ∅) ∩
      ⋂ i ∈ (Finset.Icc (s + 1) t).filter (j < ·),
        {y | c i < ‖projGradMapCanonical X hXne hXclosed hXconv L f y‖} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Finset.mem_filter, Set.mem_ofPred_eq]
    set S := certifiedLevelSet X hXne hXclosed hXconv μ L f R₀ s t y
    have hmax_iff : S.max' (Finset.insert_nonempty s _) = j ↔ j ∈ S ∧ ∀ i ∈ S, i ≤ j :=
      ⟨fun h ↦ ⟨h ▸ Finset.max'_mem S _, fun i hi ↦ h ▸ Finset.le_max' S i hi⟩,
       fun ⟨hj, hle⟩ ↦ le_antisymm (Finset.max'_le S _ _ hle) (Finset.le_max' S j hj)⟩
    change S.max' (Finset.insert_nonempty s _) = j ↔ _
    rw [hmax_iff]
    refine ⟨fun ⟨hjS, hle⟩ ↦ ⟨?_, fun i ⟨hiIcc, hji⟩ ↦ not_le.mp fun hci ↦
      not_lt_of_ge (hle i (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hiIcc, hci⟩))) hji⟩,
      fun ⟨h1, h2⟩ ↦ ?_⟩
    · rcases Finset.mem_insert.mp hjS with rfl | hjf
      · simp
      · obtain ⟨hjIcc, hcj⟩ := Finset.mem_filter.mp hjf
        have hne : j ≠ s := by have := Finset.mem_Icc.mp hjIcc; omega
        simp [c, hne, hjIcc, hcj]
    · have hjS : j ∈ S := by
        split_ifs at h1 with hjs hjIcc
        · exact hjs ▸ Finset.mem_insert_self s _
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hjIcc, h1⟩)
        · exact False.elim h1
      refine ⟨hjS, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hif
      · rcases Finset.mem_insert.mp hjS with rfl | hjf
        · exact le_rfl
        · have := Finset.mem_Icc.mp (Finset.mem_filter.mp hjf).1; omega
      · obtain ⟨hiIcc, hci⟩ := Finset.mem_filter.mp hif
        exact not_lt.mp fun hlt ↦ not_lt_of_ge hci (h2 i ⟨hiIcc, hlt⟩)
  rw [hset_eq]
  refine MeasurableSet.inter ?_
    (Finset.measurableSet_biInter _ fun i _ ↦ measurableSet_lt measurable_const hgn)
  split_ifs
  · exact MeasurableSet.univ
  · exact measurableSet_le hgn measurable_const
  · exact MeasurableSet.empty

end CertifiedLevel

/-- Block admissibility (`Eq. (5.12)`): contraction-admissible on stages
`s, ..., t - 2` and PG-admissible on the terminal stage `t - 1`. -/
def IsBlockAdmissible (admC admPG : ℝ → ℝ → Prop) (R₀ : ℝ) (s t : ℕ) (B_lam : ℝ) : Prop :=
  (∀ k, s ≤ k → k + 1 < t → admC (stageRadius R₀ k) B_lam) ∧
    admPG (stageRadius R₀ (t - 1)) B_lam

/-- Unfolding equivalence for `IsBlockAdmissible`. -/
theorem isBlockAdmissible_iff {admC admPG : ℝ → ℝ → Prop} {R₀ : ℝ} {s t : ℕ} {B_lam : ℝ} :
    IsBlockAdmissible admC admPG R₀ s t B_lam ↔
      (∀ k, s ≤ k → k + 1 < t → admC (stageRadius R₀ k) B_lam) ∧
        admPG (stageRadius R₀ (t - 1)) B_lam :=
  by rfl

/-- Antitonicity of `stageRadius R₀` in the stage index for `0 < R₀`. -/
theorem stageRadius_anti {R₀ : ℝ} (hR₀ : 0 < R₀) {j k : ℕ} (hjk : j ≤ k) :
    stageRadius R₀ k ≤ stageRadius R₀ j := by
  rw [stageRadius_def, stageRadius_def]
  exact div_le_div_of_nonneg_left hR₀.le (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) hjk))

/-- Compatibility (`Eq. (5.19)`): if PG-admissibility implies contraction
admissibility and `admC` is monotone in radius, then terminal PG-admissibility at `t - 1` implies
full block admissibility on `(s, t)`. -/
theorem isBlockAdmissible_of_terminal_admPG {admC admPG : ℝ → ℝ → Prop} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hcompat : ∀ R b, 0 < R → admPG R b → admC R b)
    (hmonoC : ∀ R₁ R₂ b, 0 < R₁ → R₁ ≤ R₂ → admC R₁ b → admC R₂ b)
    {s t : ℕ} {b : ℝ} (hterm : admPG (stageRadius R₀ (t - 1)) b) :
    IsBlockAdmissible admC admPG R₀ s t b :=
  ⟨fun k _ hk ↦ hmonoC (stageRadius R₀ (t - 1)) (stageRadius R₀ k) b
      (stageRadius_pos hR₀ (t - 1)) (stageRadius_anti hR₀ (by omega))
      (hcompat _ b (stageRadius_pos hR₀ (t - 1)) hterm),
    hterm⟩

/-! ### 3. Block validity (Lemma 2) and sequential certification (Lemma 3) -/

private lemma measurePreserving_update_infinitePi {Ωs : Type u} [MeasurableSpace Ωs]
    (νs : Measure Ωs) [IsProbabilityMeasure νs] (m : ℕ) :
    MeasurePreserving (fun p : (ℕ → Ωs) × Ωs ↦ Function.update p.1 m p.2)
      ((Measure.infinitePi fun _ : ℕ ↦ νs).prod νs) (Measure.infinitePi fun _ : ℕ ↦ νs) := by
  have hmeas : Measurable (fun p : (ℕ → Ωs) × Ωs ↦ Function.update p.1 m p.2) := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    by_cases hj : j = m
    · subst hj; simpa using measurable_snd
    · convert (measurable_pi_apply j).comp measurable_fst using 1
      ext ⟨ω, a⟩; exact Function.update_of_ne hj a ω
  refine ⟨hmeas, Measure.eq_infinitePi (μ := fun _ : ℕ ↦ νs) fun s t ht ↦ ?_⟩
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
  by_cases hm : m ∈ s
  · have hpre : (fun p : (ℕ → Ωs) × Ωs ↦ Function.update p.1 m p.2) ⁻¹' Set.pi s t =
        (Set.pi (s.erase m) t) ×ˢ t m := by
      ext ⟨ω, a⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
      refine ⟨fun h ↦ ⟨fun j ⟨hjm, hjs⟩ ↦ by simpa [Function.update_of_ne hjm] using h j hjs,
        by simpa using h m hm⟩, fun ⟨h1, h2⟩ j hj ↦ ?_⟩
      by_cases hjm : j = m
      · subst hjm; simpa using h2
      · simpa [Function.update_of_ne hjm] using h1 j ⟨hjm, hj⟩
    rw [hpre, Measure.prod_prod, Measure.infinitePi_pi (μ := fun _ : ℕ ↦ νs) (fun i _ ↦ ht i),
      ← Finset.prod_erase_mul s (fun i ↦ νs (t i)) hm]
  · have hpre : (fun p : (ℕ → Ωs) × Ωs ↦ Function.update p.1 m p.2) ⁻¹' Set.pi s t =
        (Set.pi s t) ×ˢ Set.univ := by
      ext ⟨ω, a⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ, and_true]
      refine forall₂_congr fun j hj ↦ ?_
      rw [Function.update_of_ne (show j ≠ m from fun hjm ↦ hm (hjm ▸ hj))]
    rw [hpre, Measure.prod_prod, Measure.infinitePi_pi (μ := fun _ : ℕ ↦ νs) (fun i _ ↦ ht i),
      measure_univ, mul_one]

private lemma blockContractIter_bound {d : ℕ} {ι : Type*} {Ωs : Type u} [MeasurableSpace Ωs]
    {νs : Measure Ωs} [IsProbabilityMeasure νs] {X : Set (EuclideanSpace ℝ (Fin d))}
    {xStar : EuclideanSpace ℝ (Fin d)} {bias : ι → ℝ} {admC : ℝ → ℝ → Prop} {T : ℝ → ι → ℝ}
    {contract : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωs → EuclideanSpace ℝ (Fin d)}
    (hsubC : IsDistanceContractionSubroutine νs X xStar bias admC T contract)
    {R₀ : ℝ} (hR₀ : 0 < R₀) {s : ℕ} {lam : ι} {y : EuclideanSpace ℝ (Fin d)}
    (hy_mem : y ∈ X) (hy_sq : ‖y - xStar‖ ^ 2 ≤ stageRadiusSq R₀ s) :
    ∀ m : ℕ, (∀ j < m, admC (stageRadius R₀ (s + j)) (bias lam)) →
      Measurable (blockContractIter contract R₀ s lam y m) ∧
        (∀ ω, blockContractIter contract R₀ s lam y m ω ∈ X) ∧
        Integrable (fun ω ↦ ‖blockContractIter contract R₀ s lam y m ω - xStar‖ ^ 2)
          (Measure.infinitePi fun _ : ℕ ↦ νs) ∧
        ∫ ω, ‖blockContractIter contract R₀ s lam y m ω - xStar‖ ^ 2
          ∂(Measure.infinitePi fun _ : ℕ ↦ νs) ≤ stageRadiusSq R₀ (s + m)
  | 0, _ => by
      dsimp only [blockContractIter]
      refine ⟨measurable_const, fun _ ↦ hy_mem, integrable_const _, ?_⟩
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul, Nat.add_zero]; exact hy_sq
  | m + 1, hadm => by
      obtain ⟨hmeas_m, hmem_m, hint_m, hsq_m⟩ :=
        blockContractIter_bound hsubC hR₀ hy_mem hy_sq m (fun j hj ↦ hadm j (Nat.lt_succ_of_lt hj))
      rw [← stageRadius_sq R₀ (s + m)] at hsq_m
      have hstep := hsubC.contract_bound lam (stageRadius R₀ (s + m))
        (stageRadius_pos hR₀ (s + m)) (hadm m (Nat.lt_succ_self m))
        (Measure.infinitePi fun _ : ℕ ↦ νs) (blockContractIter contract R₀ s lam y m)
        hmeas_m hmem_m hint_m hsq_m
      have hmeas_next : Measurable (blockContractIter contract R₀ s lam y (m + 1)) :=
        (hsubC.measurable_uncurry lam (stageRadius R₀ (s + m))).comp
          (hmeas_m.prodMk (measurable_pi_apply m))
      have hmp := measurePreserving_update_infinitePi νs m
      let g : (ℕ → Ωs) → ℝ := fun ω ↦ ‖blockContractIter contract R₀ s lam y (m + 1) ω - xStar‖ ^ 2
      have hg_meas : Measurable g := ((hmeas_next.sub measurable_const).norm).pow_const 2
      have hcomp : g ∘ (fun p : (ℕ → Ωs) × Ωs ↦ Function.update p.1 m p.2) =
          fun p : (ℕ → Ωs) × Ωs ↦ ‖contract lam (blockContractIter contract R₀ s lam y m p.1)
            (stageRadius R₀ (s + m)) p.2 - xStar‖ ^ 2 := by
        ext ⟨ω, a⟩
        simp only [Function.comp_apply, g, blockContractIter,
          blockContractIter_update_of_le contract R₀ s lam y le_rfl ω a, Function.update_self]
      have hg_int : Integrable g (Measure.infinitePi fun _ : ℕ ↦ νs) := by
        rw [← hmp.map_eq]
        exact (integrable_map_measure hg_meas.aestronglyMeasurable hmp.measurable.aemeasurable).mpr
          (hcomp.symm ▸ hstep.1)
      have hg_eq : ∫ ω, g ω ∂(Measure.infinitePi fun _ : ℕ ↦ νs) =
          ∫ p : (ℕ → Ωs) × Ωs, ‖contract lam (blockContractIter contract R₀ s lam y m p.1)
            (stageRadius R₀ (s + m)) p.2 - xStar‖ ^ 2
          ∂((Measure.infinitePi fun _ : ℕ ↦ νs).prod νs) := by
        calc ∫ ω, g ω ∂(Measure.infinitePi fun _ : ℕ ↦ νs)
            = ∫ ω, g ω ∂(((Measure.infinitePi fun _ : ℕ ↦ νs).prod νs).map
                fun p : (ℕ → Ωs) × Ωs ↦ Function.update p.1 m p.2) := by rw [hmp.map_eq]
          _ = ∫ p, (g ∘ fun p : (ℕ → Ωs) × Ωs ↦ Function.update p.1 m p.2) p
                ∂((Measure.infinitePi fun _ : ℕ ↦ νs).prod νs) :=
                integral_map hmp.measurable.aemeasurable
                  (hmp.map_eq.symm ▸ hg_meas.aestronglyMeasurable)
          _ = _ := by rw [hcomp]
      have hhalf : (stageRadius R₀ (s + m)) ^ 2 / 2 = stageRadiusSq R₀ (s + (m + 1)) := by
        rw [stageRadius_sq, stageRadiusSq_def, stageRadiusSq_def, div_div, ← pow_succ,
          Nat.add_assoc]
      exact ⟨hmeas_next, fun ω ↦ hsubC.mem_X lam _ _ _ (hmem_m ω), hg_int,
        hg_eq.le.trans (hstep.2.trans_eq hhalf)⟩

/-- Lemma 2 (`Eq. (5.13)`,
`Eq. (5.14)`): a block-admissible oracle started from a level-`s` certified point
produces an integrable expected projected-gradient norm at most `√2 * μ * R_{t - 1} / 16` and
certifies the full target level `t` with probability at least `3 / 4`. -/
theorem block_validity {d : ℕ} {ι : Type*} {Ωs Ωp : Type u}
    [MeasurableSpace Ωs] [MeasurableSpace Ωp]
    {νs : Measure Ωs} [IsProbabilityMeasure νs] {νp : Measure Ωp} [IsProbabilityMeasure νp]
    {X : Set (EuclideanSpace ℝ (Fin d))}
    (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
    {μ L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {bias : ι → ℝ} {admC admPG : ℝ → ℝ → Prop} {T Ttilde : ℝ → ι → ℝ}
    {contract : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωs → EuclideanSpace ℝ (Fin d)}
    {pgReduce : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωp → EuclideanSpace ℝ (Fin d)}
    (hsubC : IsDistanceContractionSubroutine νs X xStar bias admC T contract)
    (hsubPG : IsPGReductionSubroutine νp X hXne hXclosed hXconv μ L f xStar bias admPG Ttilde
      pgReduce)
    {R₀ : ℝ} {s t : ℕ} {lam : ι} {y : EuclideanSpace ℝ (Fin d)}
    (hadm : IsBlockAdmissible admC admPG R₀ s t (bias lam))
    (hst : s < t) (hR₀ : 0 < R₀) (hμ : 0 < μ)
    (hy_mem : y ∈ X) (hy_sq : ‖y - xStar‖ ^ 2 ≤ stageRadiusSq R₀ s) :
    Integrable (fun ω ↦ ‖projGradMapCanonical X hXne hXclosed hXconv L f
        (blockRun contract pgReduce R₀ s t lam y ω)‖) (blockTrialMeasure νs νp) ∧
      (∫ ω, ‖projGradMapCanonical X hXne hXclosed hXconv L f
          (blockRun contract pgReduce R₀ s t lam y ω)‖ ∂(blockTrialMeasure νs νp) ≤
        Real.sqrt 2 * μ * stageRadius R₀ (t - 1) / 16) ∧
      ((3 / 4 : ℝ) ≤ (blockTrialMeasure νs νp).real
        {ω | ‖projGradMapCanonical X hXne hXclosed hXconv L f
          (blockRun contract pgReduce R₀ s t lam y ω)‖ ≤
          Real.sqrt 2 * μ * stageRadius R₀ (t - 1) / 4}) ∧
      ((blockTrialMeasure νs νp).real {ω | certifiedLevel X hXne hXclosed hXconv μ L f R₀ s t
          (blockRun contract pgReduce R₀ s t lam y ω) < t} ≤ 1 / 4) := by
  obtain ⟨hmeas_u, hmem_u, hint_u, hsq_u⟩ := blockContractIter_bound hsubC hR₀ hy_mem hy_sq
    (t - 1 - s) (fun j hj ↦ hadm.1 (s + j) (Nat.le_add_right s j) (by omega))
  rw [show s + (t - 1 - s) = t - 1 by omega, ← stageRadius_sq R₀ (t - 1)] at hsq_u
  obtain ⟨hint, hE⟩ := hsubPG.pg_bound lam (stageRadius R₀ (t - 1))
    (stageRadius_pos hR₀ (t - 1)) hadm.2 (Measure.infinitePi fun _ : ℕ ↦ νs)
    (blockContractIter contract R₀ s lam y (t - 1 - s)) hmeas_u hmem_u hint_u hsq_u
  set μB := blockTrialMeasure νs νp
  set g : BlockTrialSpace Ωs Ωp → ℝ := fun ω ↦
    ‖projGradMapCanonical X hXne hXclosed hXconv L f (blockRun contract pgReduce R₀ s t lam y ω)‖
  set τ : ℝ := Real.sqrt 2 * μ * stageRadius R₀ (t - 1) / 4
  have hτ_pos : 0 < τ := by have := stageRadius_pos hR₀ (t - 1); positivity
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω ↦ norm_nonneg _) hint τ
  have hge_le : μB.real {ω | τ ≤ g ω} ≤ 1 / 4 := by
    have : τ * μB.real {ω | τ ≤ g ω} ≤ τ / 4 := hmarkov.trans (hE.trans_eq (by dsimp [τ]; ring))
    nlinarith
  have hsub_lt : {ω | τ < g ω} ⊆ {ω | τ ≤ g ω} := fun _ (h : τ < g _) ↦ le_of_lt h
  have hlt_le : μB.real {ω | τ < g ω} ≤ 1 / 4 := (measureReal_mono hsub_lt).trans hge_le
  have hnull : NullMeasurableSet {ω | τ < g ω} μB :=
    measurableSet_Ioi.preimage hint.aestronglyMeasurable.aemeasurable.nullMeasurable
  have hsucc : (3 / 4 : ℝ) ≤ μB.real {ω | g ω ≤ τ} := by
    rw [show {ω | g ω ≤ τ} = {ω | τ < g ω}ᶜ from by ext ω; simp [not_lt],
      measureReal_compl₀ hnull, probReal_univ]; linarith
  have hlev_eq : {ω | certifiedLevel X hXne hXclosed hXconv μ L f R₀ s t
      (blockRun contract pgReduce R₀ s t lam y ω) < t} = {ω | τ < g ω} := by
    ext ω; exact certifiedLevel_lt_right_iff X hXne hXclosed hXconv μ L f R₀ hst _
  exact ⟨hint, hE, hsucc, hlev_eq ▸ hlt_le⟩

/-- Outcome of running up to `Rrep` sequential block-certification trials. -/
structure SeqBlockOutcome (d : ℕ) where
  /-- Highest certified level achieved across executed trials (`∈ [s, t]`). -/
  bestLevel : ℕ
  /-- Certified point achieving `bestLevel`. -/
  bestPoint : EuclideanSpace ℝ (Fin d)
  /-- Number of block trials and trusted-gradient evaluations executed (`≤ Rrep`). -/
  trialsUsed : ℕ
  /-- `true` iff some executed trial certified the full target level `t`. -/
  succeeded : Bool

/-- Prefix scan implementing the sequential for-loop of Algorithm 3 (lines 1089–1105) across the
first `k ≤ Rrep` trials. -/
noncomputable def seqBlockScan {d : ℕ} {Rrep : ℕ} (s t : ℕ) (y : EuclideanSpace ℝ (Fin d))
    (z : Fin Rrep → EuclideanSpace ℝ (Fin d)) (lev : Fin Rrep → ℕ) :
    (k : ℕ) → k ≤ Rrep → SeqBlockOutcome d
  | 0, _ => ⟨s, y, 0, false⟩
  | k + 1, hk =>
      let prev := seqBlockScan s t y z lev k (Nat.le_of_succ_le hk)
      if prev.succeeded then prev
      else
        let r : Fin Rrep := ⟨k, hk⟩
        if lev r = t then ⟨t, z r, prev.trialsUsed + 1, true⟩
        else if prev.bestLevel < lev r then ⟨lev r, z r, prev.trialsUsed + 1, false⟩
        else ⟨prev.bestLevel, prev.bestPoint, prev.trialsUsed + 1, false⟩

private lemma seqBlockScan_spec {d : ℕ} {Rrep : ℕ} {s t : ℕ} (hst : s < t)
    (y : EuclideanSpace ℝ (Fin d)) (z : Fin Rrep → EuclideanSpace ℝ (Fin d))
    (lev : Fin Rrep → ℕ) (hlev_ge : ∀ r, s ≤ lev r) (hlev_le : ∀ r, lev r ≤ t) :
    ∀ k (hk : k ≤ Rrep),
      let out := seqBlockScan s t y z lev k hk
      s ≤ out.bestLevel ∧ out.bestLevel ≤ t ∧ out.trialsUsed ≤ k ∧
        (out.succeeded = true ↔ ∃ r : Fin Rrep, r.1 < k ∧ lev r = t) ∧
        (out.succeeded = true ↔ out.bestLevel = t) ∧
        ((out.bestLevel = s ∧ out.bestPoint = y) ∨
          ∃ r : Fin Rrep, r.1 < k ∧ s < lev r ∧ out.bestLevel = lev r ∧ out.bestPoint = z r) ∧
        (out.succeeded = false → ∀ r : Fin Rrep, r.1 < k → lev r ≤ out.bestLevel) ∧
        (out.trialsUsed : ℝ) = ∑ r ∈ Finset.univ.filter (fun r : Fin Rrep ↦ r.1 < k),
          if ∀ i : Fin Rrep, i < r → lev i < t then (1 : ℝ) else 0
  | 0, _ => ⟨le_rfl, hst.le, le_rfl, by simp [seqBlockScan],
      by simp [seqBlockScan, hst.ne], Or.inl ⟨rfl, rfl⟩,
      fun _ r hr ↦ by omega, by simp [seqBlockScan]⟩
  | k + 1, hk => by
      have ih := seqBlockScan_spec hst y z lev hlev_ge hlev_le k (Nat.le_of_succ_le hk)
      set prev := seqBlockScan s t y z lev k (Nat.le_of_succ_le hk)
      set r₀ : Fin Rrep := ⟨k, hk⟩
      have hfilt : Finset.univ.filter (fun r : Fin Rrep ↦ r.1 < k + 1) =
          insert r₀ (Finset.univ.filter (fun r : Fin Rrep ↦ r.1 < k)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, r₀]; omega
      have hsum_step :
          (∑ r ∈ Finset.univ.filter (fun r : Fin Rrep ↦ r.1 < k + 1),
            if ∀ i : Fin Rrep, i < r → lev i < t then (1 : ℝ) else 0) =
          (if ∀ i : Fin Rrep, i < r₀ → lev i < t then (1 : ℝ) else 0) + (prev.trialsUsed : ℝ) := by
        rw [hfilt, Finset.sum_insert (by simp [r₀]), ih.2.2.2.2.2.2.2]
      have hcond_r₀ : (∀ i : Fin Rrep, i < r₀ → lev i < t) ↔ prev.succeeded = false := by
        rw [Bool.eq_false_iff, ne_eq, ih.2.2.2.1]
        exact ⟨fun h ⟨i, hik, hit⟩ ↦ (h i hik).ne hit,
          fun h i hi ↦ lt_of_le_of_ne (hlev_le i) fun hit ↦ h ⟨i, hi, hit⟩⟩
      have hscan : seqBlockScan s t y z lev (k + 1) hk =
          if prev.succeeded then prev
          else if lev r₀ = t then ⟨t, z r₀, prev.trialsUsed + 1, true⟩
          else if prev.bestLevel < lev r₀ then ⟨lev r₀, z r₀, prev.trialsUsed + 1, false⟩
          else ⟨prev.bestLevel, prev.bestPoint, prev.trialsUsed + 1, false⟩ := by rfl
      dsimp only
      rw [hscan]
      split_ifs with hsucc hrt hlt
      · have hfalse : ¬ (∀ i : Fin Rrep, i < r₀ → lev i < t) := by rw [hcond_r₀, hsucc]; decide
        refine ⟨ih.1, ih.2.1, ih.2.2.1.trans (Nat.le_succ k),
          ⟨fun _ ↦ let ⟨r, hrk, hrt⟩ := ih.2.2.2.1.mp hsucc; ⟨r, Nat.lt_succ_of_lt hrk, hrt⟩,
            fun _ ↦ hsucc⟩, ih.2.2.2.2.1,
          ih.2.2.2.2.2.1.imp_right fun ⟨r, hrk, hsl, hbl, hbp⟩ ↦
            ⟨r, Nat.lt_succ_of_lt hrk, hsl, hbl, hbp⟩,
          fun hf ↦ by simp [hsucc] at hf,
          by rw [hsum_step]; simp only [hfalse, ↓reduceIte, zero_add]⟩
      · have htrue := hcond_r₀.mpr (Bool.eq_false_iff.mpr hsucc)
        refine ⟨hst.le, le_rfl, Nat.succ_le_succ ih.2.2.1,
          ⟨fun _ ↦ ⟨r₀, Nat.lt_succ_self k, hrt⟩, fun _ ↦ rfl⟩, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩,
          Or.inr ⟨r₀, Nat.lt_succ_self k, hrt.symm ▸ hst, hrt.symm, rfl⟩,
          by simp, by
            rw [hsum_step, ite_eq_left_iff.mpr fun hn ↦ absurd htrue hn, Nat.cast_add,
              Nat.cast_one, add_comm]⟩
      · have hprev_f := Bool.eq_false_iff.mpr hsucc
        have htrue := hcond_r₀.mpr hprev_f
        have hno_t : ¬ ∃ r : Fin Rrep, r.1 < k + 1 ∧ lev r = t := fun ⟨r, hr, hreq⟩ ↦ by
          by_cases hrk : r.1 < k
          · exact hsucc (ih.2.2.2.1.mpr ⟨r, hrk, hreq⟩)
          · have hre : r = r₀ := Fin.ext (show r.1 = k by omega)
            exact hrt (hre ▸ hreq)
        refine ⟨hlev_ge r₀, hlev_le r₀, Nat.succ_le_succ ih.2.2.1,
          ⟨by simp, fun h ↦ absurd h hno_t⟩, ⟨by simp, fun h ↦ absurd h hrt⟩,
          Or.inr ⟨r₀, Nat.lt_succ_self k, lt_of_le_of_lt ih.1 hlt, rfl, rfl⟩,
          fun _ r hr ↦ by
            by_cases hrk : r.1 < k
            · exact (ih.2.2.2.2.2.2.1 hprev_f r hrk).trans hlt.le
            · have hre : r = r₀ := Fin.ext (show r.1 = k by omega)
              exact hre ▸ le_rfl,
          by rw [hsum_step, ite_eq_left_iff.mpr fun hn ↦ absurd htrue hn, Nat.cast_add,
              Nat.cast_one, add_comm]⟩
      · have hprev_f := Bool.eq_false_iff.mpr hsucc
        have htrue := hcond_r₀.mpr hprev_f
        have hno_t : ¬ ∃ r : Fin Rrep, r.1 < k + 1 ∧ lev r = t := fun ⟨r, hr, hreq⟩ ↦ by
          by_cases hrk : r.1 < k
          · exact hsucc (ih.2.2.2.1.mpr ⟨r, hrk, hreq⟩)
          · have hre : r = r₀ := Fin.ext (show r.1 = k by omega)
            exact hrt (hre ▸ hreq)
        refine ⟨ih.1, ih.2.1, Nat.succ_le_succ ih.2.2.1,
          ⟨by simp, fun h ↦ absurd h hno_t⟩,
          ⟨by simp, fun h ↦ absurd (ih.2.2.2.2.1.mpr h) hsucc⟩,
          ih.2.2.2.2.2.1.imp_right fun ⟨r, hrk, hsl, hbl, hbp⟩ ↦
            ⟨r, Nat.lt_succ_of_lt hrk, hsl, hbl, hbp⟩,
          fun _ r hr ↦ by
            by_cases hrk : r.1 < k
            · exact ih.2.2.2.2.2.2.1 hprev_f r hrk
            · have hre : r = r₀ := Fin.ext (show r.1 = k by omega)
              exact hre ▸ not_lt.mp hlt,
          by rw [hsum_step, ite_eq_left_iff.mpr fun hn ↦ absurd htrue hn, Nat.cast_add,
              Nat.cast_one, add_comm]⟩

private lemma measurable_seqBlockScan {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Rrep : ℕ}
    (s t : ℕ) {y : Ω → EuclideanSpace ℝ (Fin d)} (hy : Measurable y)
    {z : Fin Rrep → Ω → EuclideanSpace ℝ (Fin d)} (hz : ∀ r, Measurable (z r))
    {lev : Fin Rrep → Ω → ℕ} (hlev : ∀ r, Measurable (lev r)) :
    ∀ k (hk : k ≤ Rrep),
      Measurable (fun ω ↦ (seqBlockScan s t (y ω) (fun r ↦ z r ω) (fun r ↦ lev r ω) k hk).bestLevel)
      ∧ Measurable (fun ω ↦
          (seqBlockScan s t (y ω) (fun r ↦ z r ω) (fun r ↦ lev r ω) k hk).bestPoint)
      ∧ Measurable (fun ω ↦
          (seqBlockScan s t (y ω) (fun r ↦ z r ω) (fun r ↦ lev r ω) k hk).succeeded)
  | 0, _ => ⟨measurable_const, hy, measurable_const⟩
  | k + 1, hk => by
      obtain ⟨hbl, hbp, hs⟩ := measurable_seqBlockScan s t hy hz hlev k (Nat.le_of_succ_le hk)
      set r₀ : Fin Rrep := ⟨k, hk⟩
      set prev := fun ω ↦ seqBlockScan s t (y ω) (fun r ↦ z r ω) (fun r ↦ lev r ω) k
        (Nat.le_of_succ_le hk)
      have hms : MeasurableSet {ω | (prev ω).succeeded = true} :=
        measurableSet_eq_fun hs measurable_const
      have hmt : MeasurableSet {ω | lev r₀ ω = t} :=
        measurableSet_eq_fun (hlev r₀) measurable_const
      have hmlt : MeasurableSet {ω | (prev ω).bestLevel < lev r₀ ω} :=
        measurableSet_lt hbl (hlev r₀)
      have h1 : (fun ω ↦ (seqBlockScan s t (y ω) (fun r ↦ z r ω) (fun r ↦ lev r ω) (k + 1)
          hk).bestLevel) = fun ω ↦ if (prev ω).succeeded = true then (prev ω).bestLevel
            else if lev r₀ ω = t then t else if (prev ω).bestLevel < lev r₀ ω then lev r₀ ω
            else (prev ω).bestLevel := funext fun ω ↦ by simp only [seqBlockScan]; split_ifs <;> rfl
      have h2 : (fun ω ↦ (seqBlockScan s t (y ω) (fun r ↦ z r ω) (fun r ↦ lev r ω) (k + 1)
          hk).bestPoint) = fun ω ↦ if (prev ω).succeeded = true then (prev ω).bestPoint
            else if lev r₀ ω = t then z r₀ ω else if (prev ω).bestLevel < lev r₀ ω then z r₀ ω
            else (prev ω).bestPoint := funext fun ω ↦ by simp only [seqBlockScan]; split_ifs <;> rfl
      have h3 : (fun ω ↦ (seqBlockScan s t (y ω) (fun r ↦ z r ω) (fun r ↦ lev r ω) (k + 1)
          hk).succeeded) = fun ω ↦ if (prev ω).succeeded = true then (prev ω).succeeded
            else if lev r₀ ω = t then true else if (prev ω).bestLevel < lev r₀ ω then false
            else false := funext fun ω ↦ by simp only [seqBlockScan]; split_ifs <;> rfl
      exact ⟨h1 ▸ Measurable.ite hms hbl (Measurable.ite hmt measurable_const
          (Measurable.ite hmlt (hlev r₀) hbl)),
        h2 ▸ Measurable.ite hms hbp (Measurable.ite hmt (hz r₀) (Measurable.ite hmlt (hz r₀) hbp)),
        h3 ▸ Measurable.ite hms hs (Measurable.ite hmt measurable_const
          (Measurable.ite hmlt measurable_const measurable_const))⟩

section SequentialCert

variable {d : ℕ} {ι : Type*} {Ωs Ωp : Type u}
  (X : Set (EuclideanSpace ℝ (Fin d)))
  (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
  (μ L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
  (contract : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωs → EuclideanSpace ℝ (Fin d))
  (pgReduce : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωp → EuclideanSpace ℝ (Fin d))

/-- Full sequential block-certification outcome across `Rrep` independent trials. -/
noncomputable def seqBlockOutcome (R₀ : ℝ) (s t : ℕ) (lam : ι)
    (y : EuclideanSpace ℝ (Fin d)) (Rrep : ℕ) (ω : Fin Rrep → BlockTrialSpace Ωs Ωp) :
    SeqBlockOutcome d :=
  seqBlockScan s t y
    (fun r ↦ blockRun contract pgReduce R₀ s t lam y (ω r))
    (fun r ↦ certifiedLevel X hXne hXclosed hXconv μ L f R₀ s t
      (blockRun contract pgReduce R₀ s t lam y (ω r))) Rrep le_rfl

/-- Definitional unfolding of `seqBlockOutcome`. -/
theorem seqBlockOutcome_def (R₀ : ℝ) (s t : ℕ) (lam : ι)
    (y : EuclideanSpace ℝ (Fin d)) (Rrep : ℕ) (ω : Fin Rrep → BlockTrialSpace Ωs Ωp) :
    seqBlockOutcome X hXne hXclosed hXconv μ L f contract pgReduce R₀ s t lam y Rrep ω =
      seqBlockScan s t y
        (fun r ↦ blockRun contract pgReduce R₀ s t lam y (ω r))
        (fun r ↦ certifiedLevel X hXne hXclosed hXconv μ L f R₀ s t
          (blockRun contract pgReduce R₀ s t lam y (ω r))) Rrep le_rfl := by rfl

/-- Two-trial unfolding equation for `seqBlockOutcome`. -/
theorem seqBlockOutcome_two (R₀ : ℝ) (s t : ℕ) (lam : ι)
    (y : EuclideanSpace ℝ (Fin d)) (ω : Fin 2 → BlockTrialSpace Ωs Ωp) :
    let z0 := blockRun contract pgReduce R₀ s t lam y (ω 0)
    let l0 := certifiedLevel X hXne hXclosed hXconv μ L f R₀ s t z0
    let z1 := blockRun contract pgReduce R₀ s t lam y (ω 1)
    let l1 := certifiedLevel X hXne hXclosed hXconv μ L f R₀ s t z1
    let out1 : SeqBlockOutcome d :=
      if l0 = t then ⟨t, z0, 1, true⟩
      else if s < l0 then ⟨l0, z0, 1, false⟩
      else ⟨s, y, 1, false⟩
    seqBlockOutcome X hXne hXclosed hXconv μ L f contract pgReduce R₀ s t lam y 2 ω =
      if out1.succeeded then out1
      else if l1 = t then ⟨t, z1, out1.trialsUsed + 1, true⟩
      else if out1.bestLevel < l1 then ⟨l1, z1, out1.trialsUsed + 1, false⟩
      else ⟨out1.bestLevel, out1.bestPoint, out1.trialsUsed + 1, false⟩ := by rfl

/-- Best certified `(level, point)` returned by sequential block certification (Algorithm 3). -/
noncomputable def seqBlockBest (R₀ : ℝ) (s t : ℕ) (lam : ι)
    (y : EuclideanSpace ℝ (Fin d)) (Rrep : ℕ) (ω : Fin Rrep → BlockTrialSpace Ωs Ωp) :
    ℕ × EuclideanSpace ℝ (Fin d) :=
  let out := seqBlockOutcome X hXne hXclosed hXconv μ L f contract pgReduce R₀ s t lam y Rrep ω
  (out.bestLevel, out.bestPoint)

/-- Definitional unfolding of `seqBlockBest`. -/
theorem seqBlockBest_def (R₀ : ℝ) (s t : ℕ) (lam : ι)
    (y : EuclideanSpace ℝ (Fin d)) (Rrep : ℕ) (ω : Fin Rrep → BlockTrialSpace Ωs Ωp) :
    seqBlockBest X hXne hXclosed hXconv μ L f contract pgReduce R₀ s t lam y Rrep ω =
      let out := seqBlockOutcome X hXne hXclosed hXconv μ L f contract pgReduce R₀ s t lam y Rrep ω
      (out.bestLevel, out.bestPoint) := by rfl

/-- Number of sequential block trials (and trusted-gradient queries) used before accepting target
level `t` or exhausting `Rrep` trials. -/
noncomputable def seqBlockTrials (R₀ : ℝ) (s t : ℕ) (lam : ι)
    (y : EuclideanSpace ℝ (Fin d)) (Rrep : ℕ) (ω : Fin Rrep → BlockTrialSpace Ωs Ωp) : ℕ :=
  (seqBlockOutcome X hXne hXclosed hXconv μ L f contract pgReduce R₀ s t lam y Rrep ω).trialsUsed

/-- Definitional unfolding of `seqBlockTrials`. -/
theorem seqBlockTrials_def (R₀ : ℝ) (s t : ℕ) (lam : ι)
    (y : EuclideanSpace ℝ (Fin d)) (Rrep : ℕ) (ω : Fin Rrep → BlockTrialSpace Ωs Ωp) :
    seqBlockTrials X hXne hXclosed hXconv μ L f contract pgReduce R₀ s t lam y Rrep ω =
      (seqBlockOutcome X hXne hXclosed hXconv μ L f contract pgReduce
        R₀ s t lam y Rrep ω).trialsUsed := by rfl

/-- Failure predicate for sequential certification: none of the `Rrep` trials certifies target
level `t`. -/
def seqBlockFail (R₀ : ℝ) (s t : ℕ) (lam : ι)
    (y : EuclideanSpace ℝ (Fin d)) (Rrep : ℕ) (ω : Fin Rrep → BlockTrialSpace Ωs Ωp) : Prop :=
  ∀ r : Fin Rrep, certifiedLevel X hXne hXclosed hXconv μ L f R₀ s t
    (blockRun contract pgReduce R₀ s t lam y (ω r)) < t

/-- Unfolding equivalence for `seqBlockFail`. -/
theorem seqBlockFail_iff (R₀ : ℝ) (s t : ℕ) (lam : ι)
    (y : EuclideanSpace ℝ (Fin d)) (Rrep : ℕ) (ω : Fin Rrep → BlockTrialSpace Ωs Ωp) :
    seqBlockFail X hXne hXclosed hXconv μ L f contract pgReduce R₀ s t lam y Rrep ω ↔
      ∀ r : Fin Rrep, certifiedLevel X hXne hXclosed hXconv μ L f R₀ s t
        (blockRun contract pgReduce R₀ s t lam y (ω r)) < t :=
  by rfl

/-- Public specification of `seqBlockOutcome`: bounds on `bestLevel` and `trialsUsed`,
characterizations of `succeeded`, and provenance of `(bestLevel, bestPoint)`. -/
theorem seqBlockOutcome_spec (R₀ : ℝ) {s t : ℕ} (hst : s < t) (lam : ι)
    (y : EuclideanSpace ℝ (Fin d)) (Rrep : ℕ) (ω : Fin Rrep → BlockTrialSpace Ωs Ωp) :
    let out := seqBlockOutcome X hXne hXclosed hXconv μ L f contract pgReduce R₀ s t lam y Rrep ω
    s ≤ out.bestLevel ∧ out.bestLevel ≤ t ∧ out.trialsUsed ≤ Rrep ∧
      (out.succeeded = true ↔ out.bestLevel = t) ∧
      ((out.bestLevel = s ∧ out.bestPoint = y) ∨
        ∃ r : Fin Rrep, s < certifiedLevel X hXne hXclosed hXconv μ L f R₀ s t
            (blockRun contract pgReduce R₀ s t lam y (ω r)) ∧
          out.bestLevel = certifiedLevel X hXne hXclosed hXconv μ L f R₀ s t
            (blockRun contract pgReduce R₀ s t lam y (ω r)) ∧
          out.bestPoint = blockRun contract pgReduce R₀ s t lam y (ω r)) := by
  have h := seqBlockScan_spec hst y
    (fun r ↦ blockRun contract pgReduce R₀ s t lam y (ω r))
    (fun r ↦ certifiedLevel X hXne hXclosed hXconv μ L f R₀ s t
      (blockRun contract pgReduce R₀ s t lam y (ω r)))
    (fun _ ↦ le_certifiedLevel X hXne hXclosed hXconv μ L f R₀ s t _)
    (fun _ ↦ certifiedLevel_le X hXne hXclosed hXconv μ L f R₀ hst.le _) Rrep le_rfl
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1.imp_right fun ⟨r, _, hsl, hbl, hbp⟩ ↦ ⟨r, hsl, hbl, hbp⟩⟩

/-- `seqBlockOutcome.succeeded = false` is equivalent to `seqBlockFail` whenever `s < t`. -/
theorem seqBlockOutcome_succeeded_eq_false_iff (R₀ : ℝ) {s t : ℕ} (hst : s < t) (lam : ι)
    (y : EuclideanSpace ℝ (Fin d)) (Rrep : ℕ) (ω : Fin Rrep → BlockTrialSpace Ωs Ωp) :
    (seqBlockOutcome X hXne hXclosed hXconv μ L f contract pgReduce R₀ s t lam y Rrep ω).succeeded
        = false ↔
      seqBlockFail X hXne hXclosed hXconv μ L f contract pgReduce R₀ s t lam y Rrep ω := by
  have hspec := seqBlockScan_spec hst y
    (fun r ↦ blockRun contract pgReduce R₀ s t lam y (ω r))
    (fun r ↦ certifiedLevel X hXne hXclosed hXconv μ L f R₀ s t
      (blockRun contract pgReduce R₀ s t lam y (ω r)))
    (fun _ ↦ le_certifiedLevel X hXne hXclosed hXconv μ L f R₀ s t _)
    (fun _ ↦ certifiedLevel_le X hXne hXclosed hXconv μ L f R₀ hst.le _) Rrep le_rfl
  rw [seqBlockOutcome, Bool.eq_false_iff, ne_eq, hspec.2.2.2.1]
  exact ⟨fun h r ↦ lt_of_le_of_ne (certifiedLevel_le X hXne hXclosed hXconv μ L f R₀ hst.le _)
      fun heq ↦ h ⟨r, r.2, heq⟩, fun h ⟨r, _, heq⟩ ↦ (h r).ne heq⟩

/-- Measurability of the `bestLevel`, `bestPoint`, and `succeeded` components of
`seqBlockOutcome` composed with measurable inputs. -/
theorem measurable_seqBlockOutcome {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ωs] [MeasurableSpace Ωp]
    (hf : IsSmoothStronglyConvex μ L f)
    (hmeasC : ∀ lam R, Measurable (Function.uncurry fun y ω ↦ contract lam y R ω))
    (hmeasPG : ∀ lam R, Measurable (Function.uncurry fun y ω ↦ pgReduce lam y R ω))
    (R₀ : ℝ) (s t : ℕ) (lam : ι) (Rrep : ℕ)
    {y : Ω → EuclideanSpace ℝ (Fin d)} (hy : Measurable y)
    {ωb : Ω → Fin Rrep → BlockTrialSpace Ωs Ωp} (hωb : Measurable ωb) :
    let out := fun ω ↦ seqBlockOutcome X hXne hXclosed hXconv μ L f contract pgReduce
      R₀ s t lam (y ω) Rrep (ωb ω)
    Measurable (fun ω ↦ (out ω).bestLevel) ∧ Measurable (fun ω ↦ (out ω).bestPoint) ∧
      Measurable (fun ω ↦ (out ω).succeeded) := by
  have hz : ∀ r : Fin Rrep, Measurable (fun ω ↦
      blockRun contract pgReduce R₀ s t lam (y ω) (ωb ω r)) := fun r ↦
    (measurable_blockRun_uncurry hmeasC hmeasPG R₀ s t lam).comp
      (hy.prodMk ((measurable_pi_apply r).comp hωb))
  exact measurable_seqBlockScan s t hy hz
    (fun r ↦ (measurable_certifiedLevel X hXne hXclosed hXconv hf R₀ s t).comp (hz r))
    Rrep le_rfl

end SequentialCert

/-- Lemma 3 (`Eq. (5.15)`):
for a block-admissible oracle started from a level-`s` certified point, all `Rrep` independent
trials fail with probability at most `(1 / 4) ^ Rrep` and the expected number of trials used is
at most `4 / 3`. -/
theorem sequential_block_certification {d : ℕ} {ι : Type*} {Ωs Ωp : Type u}
    [MeasurableSpace Ωs] [MeasurableSpace Ωp]
    {νs : Measure Ωs} [IsProbabilityMeasure νs] {νp : Measure Ωp} [IsProbabilityMeasure νp]
    {X : Set (EuclideanSpace ℝ (Fin d))}
    (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
    {μ L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {bias : ι → ℝ} {admC admPG : ℝ → ℝ → Prop} {T Ttilde : ℝ → ι → ℝ}
    {contract : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωs → EuclideanSpace ℝ (Fin d)}
    {pgReduce : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωp → EuclideanSpace ℝ (Fin d)}
    (hsubC : IsDistanceContractionSubroutine νs X xStar bias admC T contract)
    (hsubPG : IsPGReductionSubroutine νp X hXne hXclosed hXconv μ L f xStar bias admPG Ttilde
      pgReduce)
    {R₀ : ℝ} {s t : ℕ} {lam : ι} {y : EuclideanSpace ℝ (Fin d)}
    (hadm : IsBlockAdmissible admC admPG R₀ s t (bias lam))
    (hst : s < t) (hR₀ : 0 < R₀) (hμ : 0 < μ)
    (hy_mem : y ∈ X) (hy_sq : ‖y - xStar‖ ^ 2 ≤ stageRadiusSq R₀ s) (Rrep : ℕ) :
    let P : Measure (Fin Rrep → BlockTrialSpace Ωs Ωp) :=
      Measure.pi fun _ : Fin Rrep ↦ blockTrialMeasure νs νp
    P.real {ω | seqBlockFail X hXne hXclosed hXconv μ L f contract pgReduce R₀ s t lam y Rrep ω} ≤
        (1 / 4 : ℝ) ^ Rrep ∧
      Integrable (fun ω ↦ (seqBlockTrials X hXne hXclosed hXconv μ L f contract pgReduce
        R₀ s t lam y Rrep ω : ℝ)) P ∧
      ∫ ω, (seqBlockTrials X hXne hXclosed hXconv μ L f contract pgReduce
        R₀ s t lam y Rrep ω : ℝ) ∂P ≤ 4 / 3 := by
  intro P
  obtain ⟨hint_trial, _, _, hfail_one⟩ :=
    block_validity hXne hXclosed hXconv hsubC hsubPG hadm hst hR₀ hμ hy_mem hy_sq
  set μB := blockTrialMeasure νs νp
  set F : Set (BlockTrialSpace Ωs Ωp) :=
    {ω | certifiedLevel X hXne hXclosed hXconv μ L f R₀ s t
      (blockRun contract pgReduce R₀ s t lam y ω) < t}
  have hF_null : NullMeasurableSet F μB := by
    have hEq : F = {ω | Real.sqrt 2 * μ * stageRadius R₀ (t - 1) / 4 <
        ‖projGradMapCanonical X hXne hXclosed hXconv L f
          (blockRun contract pgReduce R₀ s t lam y ω)‖} := by
      ext ω; exact certifiedLevel_lt_right_iff X hXne hXclosed hXconv μ L f R₀ hst _
    exact hEq ▸ measurableSet_Ioi.preimage
      hint_trial.aestronglyMeasurable.aemeasurable.nullMeasurable
  have hfail_prob : P.real
      {ω | seqBlockFail X hXne hXclosed hXconv μ L f contract pgReduce R₀ s t lam y Rrep ω} ≤
        (1 / 4 : ℝ) ^ Rrep := by
    have hfail_set : {ω | seqBlockFail X hXne hXclosed hXconv μ L f contract pgReduce R₀ s t lam y
        Rrep ω} = Set.univ.pi (fun _ : Fin Rrep ↦ F) := by ext ω; simp [seqBlockFail, F]
    rw [hfail_set, measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ENNReal.toReal_pow]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hfail_one Rrep
  let S : Fin Rrep → Set (Fin Rrep → BlockTrialSpace Ωs Ωp) := fun r ↦
    ((Finset.Iio r : Finset (Fin Rrep)) : Set (Fin Rrep)).pi (fun _ ↦ F)
  have hS_null : ∀ r : Fin Rrep, NullMeasurableSet (S r) P := fun r ↦ by
    have hEq : S r = ⋂ i ∈ (Finset.Iio r : Set (Fin Rrep)),
        (fun ω : Fin Rrep → BlockTrialSpace Ωs Ωp ↦ ω i) ⁻¹' F := by ext ω; simp [S]
    exact hEq ▸ NullMeasurableSet.biInter (Set.to_countable _) fun i _ ↦
      hF_null.preimage (measurePreserving_eval (fun _ : Fin Rrep ↦ μB) i).quasiMeasurePreserving
  have hS_int : ∀ r : Fin Rrep, Integrable ((S r).indicator (fun _ ↦ (1 : ℝ))) P ∧
      ∫ ω, (S r).indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real (S r) := fun r ↦ by
    obtain ⟨U, _, hUm, hUeq⟩ := (hS_null r).exists_measurable_subset_ae_eq
    have hae : (S r).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] U.indicator (fun _ ↦ (1 : ℝ)) :=
      indicator_ae_eq_of_ae_eq_set hUeq.symm
    refine ⟨((integrable_const (1 : ℝ)).indicator hUm).congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, integral_indicator_const (1 : ℝ) hUm, smul_eq_mul, mul_one,
      measureReal_def, measureReal_def, measure_congr hUeq]
  have htrials_eq : (fun ω ↦ (seqBlockTrials X hXne hXclosed hXconv μ L f contract pgReduce
      R₀ s t lam y Rrep ω : ℝ)) = fun ω ↦ ∑ r : Fin Rrep, (S r).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    have hEq := (seqBlockScan_spec hst y
      (fun r ↦ blockRun contract pgReduce R₀ s t lam y (ω r))
      (fun r ↦ certifiedLevel X hXne hXclosed hXconv μ L f R₀ s t
        (blockRun contract pgReduce R₀ s t lam y (ω r)))
      (fun _ ↦ le_certifiedLevel X hXne hXclosed hXconv μ L f R₀ s t _)
      (fun _ ↦ certifiedLevel_le X hXne hXclosed hXconv μ L f R₀ hst.le _)
      Rrep le_rfl).2.2.2.2.2.2.2
    rw [Finset.filter_true_of_mem fun r _ ↦ r.2] at hEq
    change _ = ∑ r : Fin Rrep, (S r).indicator (fun _ ↦ (1 : ℝ)) ω
    rw [seqBlockTrials, seqBlockOutcome, hEq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases h : ω ∈ S r
    · have h' : ∀ i : Fin Rrep, i < r → certifiedLevel X hXne hXclosed hXconv μ L f R₀ s t
          (blockRun contract pgReduce R₀ s t lam y (ω i)) < t := by simpa [S, F] using h
      rw [Set.indicator_of_mem h, ite_eq_left_iff.mpr fun hn ↦ absurd h' hn]
    · have h' : ¬ ∀ i : Fin Rrep, i < r → certifiedLevel X hXne hXclosed hXconv μ L f R₀ s t
          (blockRun contract pgReduce R₀ s t lam y (ω i)) < t := by simpa [S, F] using h
      rw [Set.indicator_of_notMem h]; simp only [h', ↓reduceIte]
  have hInt : Integrable (fun ω ↦ (seqBlockTrials X hXne hXclosed hXconv μ L f contract pgReduce
      R₀ s t lam y Rrep ω : ℝ)) P :=
    htrials_eq ▸ integrable_finsetSum Finset.univ fun r _ ↦ (hS_int r).1
  have hS_prob : ∀ r : Fin Rrep, P.real (S r) ≤ (1 / 4 : ℝ) ^ r.1 := fun r ↦ by
    rw [measureReal_def, Measure.pi_pi_finset, Finset.prod_const, Fin.card_Iio, ENNReal.toReal_pow]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hfail_one r.1
  have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / 4 : ℝ) ^ k ≤ 4 / 3 := fun n ↦ by
    have hsum : ∑ k ∈ Finset.range n, (1 / 4 : ℝ) ^ k = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ n) := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    rw [hsum]
    have hnn : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
    linarith
  refine ⟨hfail_prob, hInt, ?_⟩
  rw [htrials_eq, integral_finsetSum Finset.univ fun r _ ↦ (hS_int r).1]
  calc ∑ r : Fin Rrep, ∫ ω, (S r).indicator (fun _ ↦ (1 : ℝ)) ω ∂P
      = ∑ r : Fin Rrep, P.real (S r) := Finset.sum_congr rfl fun r _ ↦ (hS_int r).2
    _ ≤ ∑ r : Fin Rrep, (1 / 4 : ℝ) ^ r.1 := Finset.sum_le_sum fun r _ ↦ hS_prob r
    _ = ∑ k ∈ Finset.range Rrep, (1 / 4 : ℝ) ^ k := Fin.sum_univ_eq_sum_range _ Rrep
    _ ≤ 4 / 3 := hgeom Rrep

end Papers.arxiv_2610_21139
