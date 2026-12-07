module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gaoxiang Tang, Huanran Chen, and Ziming Liu, "Beyond Quadratic Loss: The Stability Phase
Diagram of Adam", arXiv:2609.18314 (v2), https://arxiv.org/abs/2609.18314v2. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Core--Wall Landscape, Confident Cross-Entropy Slice, and Quadratic-Core Scale

Formalization under standard Lean axioms of the directional core--wall loss geometry, confident
cross-entropy exponential-sum surrogate and log--log weighted-slope law, and Gaussian
moment-generating-function derivation of the `O(1 / σ_a)` quadratic-core scale in *Beyond
Quadratic Loss: The Stability Phase Diagram of Adam* (`arXiv:2609.18314v2`):

1. **Core--wall landscape**: one-dimensional directional loss slices `directionalSlice`, positive
   and negative excess-loss branches `excessLossPos` and `excessLossNeg`, effective log--log
   exponent `effectiveExponent`, logarithmic-derivative identity `effectiveExponent_eq_deriv_log`,
   positivity- and differentiability-guarded basin predicates `IsCoreWallBranch` and
   `IsCoreWallSlice`, non-positive profile rejection `not_isCoreWallBranch_of_nonpos` (including
   negative rational profiles sharing the same algebraic ratio), rational rollover witness
   `witness_coreWallBranch_rational_rollover`, and pure-quadratic negative witness
   `witness_not_coreWallBranch_pure_quadratic`.
2. **Confident cross-entropy loss slice**: exact multiclass cross-entropy margin slice
   `exactCESlice` (and logit-difference bridge `exactCESlice_logitMargin_eq`), linearized
   exponential-sum surrogate `confidentCESlice`, tight tangent and quadratic error bounds
   `confidentCESlice_tangent_and_quadratic_bound`, binary (`Bool`) specialization, genuine exact
   cross-entropy core--wall--rollover witness `witness_coreWallSlice_exactCE`, baseline-weighted
   MGF identity `confidentCESlice_ratio_eq_weighted_mgf`, and log--log derivative identity
   `confidentCESlice_logDeriv_eq_weightedMeanSlope` via `confidentWeightedMeanSlope`.
3. **Quadratic-core scale under the Gaussian slope model**: normalized surrogate ratio
   `gaussianConfidentLossRatio` defined via `ProbabilityTheory.mgf` and
   `ProbabilityTheory.gaussianReal`, closed form `gaussianConfidentLossRatio_eq_exp`, local-minimum
   characterization `isLocalMin_gaussianConfidentSlice_iff`, stationary excess ratio
   `gaussianExcessLossRatio_stationary`, dimensionless exponent `gaussianEffectiveExponent`,
   rescaling identity `effectiveExponent_gaussian_eq`, punctured limit
   `gaussianEffectiveExponent_tendsto_two`, `O(u^4)` Taylor remainder
   `gaussianEffectiveExponent_taylor_isBigO`, unique core-boundary root
   `gaussianCoreThreshold_existsUnique` bracketed in `(963 / 1000, 965 / 1000)`, unique slice root
   `gaussianCoreScale_existsUnique`, explicit core scale `gaussianCoreScale`, and full
   `O(1 / σ_a)` theorem `quadratic_core_scale_gaussian`.

## Main declarations

- `Papers.arxiv_2609_18314.directionalSlice`,
  `Papers.arxiv_2609_18314.excessLossPos`,
  `Papers.arxiv_2609_18314.excessLossNeg`,
  `Papers.arxiv_2609_18314.effectiveExponent`,
  `Papers.arxiv_2609_18314.effectiveExponent_eq_deriv_log`,
  `Papers.arxiv_2609_18314.IsCoreWallBranch`,
  `Papers.arxiv_2609_18314.IsCoreWallSlice`,
  `Papers.arxiv_2609_18314.exists_first_coreWall_crossing`,
  `Papers.arxiv_2609_18314.not_isCoreWallBranch_of_nonpos`,
  `Papers.arxiv_2609_18314.witness_coreWallBranch_rational_rollover`,
  `Papers.arxiv_2609_18314.witness_not_coreWallBranch_pure_quadratic`.
- `Papers.arxiv_2609_18314.exactCESlice`,
  `Papers.arxiv_2609_18314.confidentCESlice`,
  `Papers.arxiv_2609_18314.confidentWeightedMeanSlope`,
  `Papers.arxiv_2609_18314.exactCESlice_logitMargin_eq`,
  `Papers.arxiv_2609_18314.confidentCESlice_tangent_and_quadratic_bound`,
  `Papers.arxiv_2609_18314.confidentCESlice_ratio_eq_weighted_mgf`,
  `Papers.arxiv_2609_18314.confidentCESlice_logDeriv_eq_weightedMeanSlope`,
  `Papers.arxiv_2609_18314.witness_coreWallSlice_exactCE`.
- `Papers.arxiv_2609_18314.gaussianConfidentLossRatio`,
  `Papers.arxiv_2609_18314.gaussianConfidentLossRatio_eq_exp`,
  `Papers.arxiv_2609_18314.gaussianConfidentStationary_iff`,
  `Papers.arxiv_2609_18314.isLocalMin_gaussianConfidentSlice_iff`,
  `Papers.arxiv_2609_18314.gaussianExcessLossRatio_stationary`,
  `Papers.arxiv_2609_18314.gaussianEffectiveExponent`,
  `Papers.arxiv_2609_18314.effectiveExponent_gaussian_eq`,
  `Papers.arxiv_2609_18314.gaussianEffectiveExponent_tendsto_two`,
  `Papers.arxiv_2609_18314.gaussianEffectiveExponent_taylor_isBigO`,
  `Papers.arxiv_2609_18314.gaussianCoreThreshold_existsUnique`,
  `Papers.arxiv_2609_18314.gaussianCoreScale_existsUnique`,
  `Papers.arxiv_2609_18314.gaussianCoreScale`,
  `Papers.arxiv_2609_18314.quadratic_core_scale_gaussian`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.18314v2`):
- `\label{def:core-wall-landscape}`: `directionalSlice`, `excessLossPos`, `excessLossNeg`,
  `effectiveExponent`, `effectiveExponent_eq_deriv_log`, `IsCoreWallBranch`, `IsCoreWallSlice`,
  `exists_first_coreWall_crossing`, `not_isCoreWallBranch_of_nonpos`,
  `witness_coreWallBranch_rational_rollover`, `witness_not_coreWallBranch_pure_quadratic`,
  `witness_coreWallSlice_exactCE`.
- `\label{def:confident-ce-slice}`: `exactCESlice`, `confidentCESlice`,
  `confidentWeightedMeanSlope`, `exactCESlice_logitMargin_eq`,
  `confidentCESlice_tangent_and_quadratic_bound`, `exactCESlice_bool_eq`,
  `confidentCESlice_bool_eq`, `confidentCESlice_logDeriv_eq_weightedMeanSlope`.
- `\label{thm:quadratic-core-scale}` & `\label{proof:quadratic-core-scale}`:
  `confidentCESlice_ratio_eq_weighted_mgf`, `gaussianConfidentLossRatio`,
  `gaussianConfidentLossRatio_eq_exp`, `deriv_gaussianConfidentLossRatio_zero`,
  `gaussianConfidentStationary_iff`, `isLocalMin_gaussianConfidentSlice_iff`,
  `gaussianExcessLossRatio_stationary`, `gaussianEffectiveExponent`,
  `effectiveExponent_gaussian_eq`, `gaussianEffectiveExponent_tendsto_two`,
  `gaussianEffectiveExponent_taylor_isBigO`, `gaussianCoreThreshold_existsUnique`,
  `gaussianCoreScale_existsUnique`, `gaussianCoreScale`, `quadratic_core_scale_gaussian`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18314

open Asymptotics Filter Topology

/-! ### Core--wall directional loss landscape -/

/-- One-dimensional directional loss slice `ϕ(s) = L(θ + s • d)` evaluated from parameter `θ`
along frozen direction `d` in `EuclideanSpace ℝ ι`. -/
def directionalSlice {ι : Type*} (L : EuclideanSpace ℝ ι → ℝ)
    (θ d : EuclideanSpace ℝ ι) (s : ℝ) : ℝ :=
  L (θ + s • d)

/-- Definitional unfolding of `Papers.arxiv_2609_18314.directionalSlice`. -/
theorem directionalSlice_def {ι : Type*} (L : EuclideanSpace ℝ ι → ℝ)
    (θ d : EuclideanSpace ℝ ι) (s : ℝ) :
    directionalSlice L θ d s = L (θ + s • d) := by rfl

/-- At displacement `s = 0`, `directionalSlice L θ d 0` recovers the base loss `L θ`. -/
@[simp]
theorem directionalSlice_zero {ι : Type*} (L : EuclideanSpace ℝ ι → ℝ)
    (θ d : EuclideanSpace ℝ ι) :
    directionalSlice L θ d 0 = L θ := by
  simp [directionalSlice_def]

/-- Positive-ray excess loss branch `ΔL₊(r) = ϕ(s_* + r) - ϕ(s_*)` around reference point `s_*`. -/
def excessLossPos (ϕ : ℝ → ℝ) (sStar r : ℝ) : ℝ :=
  ϕ (sStar + r) - ϕ sStar

/-- Definitional unfolding of `Papers.arxiv_2609_18314.excessLossPos`. -/
theorem excessLossPos_def (ϕ : ℝ → ℝ) (sStar r : ℝ) :
    excessLossPos ϕ sStar r = ϕ (sStar + r) - ϕ sStar := by rfl

/-- Negative-ray excess loss branch `ΔL₋(r) = ϕ(s_* - r) - ϕ(s_*)` around reference point `s_*`. -/
def excessLossNeg (ϕ : ℝ → ℝ) (sStar r : ℝ) : ℝ :=
  ϕ (sStar - r) - ϕ sStar

/-- Definitional unfolding of `Papers.arxiv_2609_18314.excessLossNeg`. -/
theorem excessLossNeg_def (ϕ : ℝ → ℝ) (sStar r : ℝ) :
    excessLossNeg ϕ sStar r = ϕ (sStar - r) - ϕ sStar := by rfl

/-- The positive-ray excess-loss branch vanishes at zero displacement `r = 0`. -/
@[simp]
theorem excessLossPos_zero (ϕ : ℝ → ℝ) (sStar : ℝ) :
    excessLossPos ϕ sStar 0 = 0 := by
  simp [excessLossPos_def]

/-- The negative-ray excess-loss branch vanishes at zero displacement `r = 0`. -/
@[simp]
theorem excessLossNeg_zero (ϕ : ℝ → ℝ) (sStar : ℝ) :
    excessLossNeg ϕ sStar 0 = 0 := by
  simp [excessLossNeg_def]

/-- Effective logarithmic growth exponent `n_eff(r) = r * ΔL'(r) / ΔL(r)` of an excess-loss
branch `ΔL` at radius `r`. -/
noncomputable def effectiveExponent (ΔL : ℝ → ℝ) (r : ℝ) : ℝ :=
  r * deriv ΔL r / ΔL r

/-- Definitional unfolding of `Papers.arxiv_2609_18314.effectiveExponent`. -/
theorem effectiveExponent_def (ΔL : ℝ → ℝ) (r : ℝ) :
    effectiveExponent ΔL r = r * deriv ΔL r / ΔL r := by rfl

/-- For `r > 0` with `ΔL r > 0` and `ΔL` differentiable at `r`, the algebraic ratio
`effectiveExponent ΔL r = r * deriv ΔL r / ΔL r` coincides with the log--log derivative
`d (log (ΔL (exp t))) / d t` evaluated at `t = log r`. -/
theorem effectiveExponent_eq_deriv_log {ΔL : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hΔ : 0 < ΔL r)
    (hDiff : DifferentiableAt ℝ ΔL r) :
    effectiveExponent ΔL r = deriv (fun t ↦ Real.log (ΔL (Real.exp t))) (Real.log r) := by
  have hexp : HasDerivAt Real.exp r (Real.log r) := by
    simpa [Real.exp_log hr] using Real.hasDerivAt_exp (Real.log r)
  have hcomp : HasDerivAt (fun t ↦ ΔL (Real.exp t)) (deriv ΔL r * r) (Real.log r) := by
    have h1 : HasDerivAt ΔL (deriv ΔL r) (Real.exp (Real.log r)) := by
      simpa [Real.exp_log hr] using hDiff.hasDerivAt
    exact h1.comp (Real.log r) hexp
  have hlog :
      HasDerivAt (fun t ↦ Real.log (ΔL (Real.exp t)))
        (deriv ΔL r * r / ΔL (Real.exp (Real.log r))) (Real.log r) :=
    hcomp.log (by simpa [Real.exp_log hr] using hΔ.ne')
  rw [hlog.deriv, Real.exp_log hr, effectiveExponent_def, mul_comm]

/-- Ordered three-regime core--wall--rollover geometry for an excess-loss branch `ΔL` on `r > 0`:
(1) `ΔL` is strictly positive and differentiable on `(0, ∞)` (so `log (ΔL r)` and its log--log
derivative are genuine),
(2) an inner quadratic core where `effectiveExponent ΔL r → 2` as `r → 0⁺`,
(3) a superquadratic wall reaching at least the operational threshold `5 / 2` at some `r_wall > 0`,
and (4) an outer rollover at some `r_roll > r_wall` with strictly smaller effective exponent than
at `r_wall`. -/
def IsCoreWallBranch (ΔL : ℝ → ℝ) : Prop :=
  (∀ r > 0, 0 < ΔL r ∧ DifferentiableAt ℝ ΔL r) ∧
    Tendsto (effectiveExponent ΔL) (𝓝[>] 0) (𝓝 2) ∧
    ∃ r_wall > 0, (5 / 2 : ℝ) ≤ effectiveExponent ΔL r_wall ∧
      ∃ r_roll > r_wall, effectiveExponent ΔL r_roll < effectiveExponent ΔL r_wall

/-- Definitional unfolding of `Papers.arxiv_2609_18314.IsCoreWallBranch`. -/
theorem IsCoreWallBranch_def (ΔL : ℝ → ℝ) :
    IsCoreWallBranch ΔL =
      ((∀ r > 0, 0 < ΔL r ∧ DifferentiableAt ℝ ΔL r) ∧
        Tendsto (effectiveExponent ΔL) (𝓝[>] 0) (𝓝 2) ∧
        ∃ r_wall > 0, (5 / 2 : ℝ) ≤ effectiveExponent ΔL r_wall ∧
          ∃ r_roll > r_wall, effectiveExponent ΔL r_roll < effectiveExponent ΔL r_wall) := by rfl

/-- Two-sided core--wall directional loss slice around a local minimum `s_*`: `s_*` is a local
minimum of `ϕ`, and both the positive and negative excess-loss branches `excessLossPos ϕ s_*` and
`excessLossNeg ϕ s_*` satisfy `IsCoreWallBranch`. -/
def IsCoreWallSlice (ϕ : ℝ → ℝ) (sStar : ℝ) : Prop :=
  IsLocalMin ϕ sStar ∧
    IsCoreWallBranch (excessLossPos ϕ sStar) ∧
    IsCoreWallBranch (excessLossNeg ϕ sStar)

/-- Definitional unfolding of `Papers.arxiv_2609_18314.IsCoreWallSlice`. -/
theorem IsCoreWallSlice_def (ϕ : ℝ → ℝ) (sStar : ℝ) :
    IsCoreWallSlice ϕ sStar =
      (IsLocalMin ϕ sStar ∧
        IsCoreWallBranch (excessLossPos ϕ sStar) ∧
        IsCoreWallBranch (excessLossNeg ϕ sStar)) := by rfl

/-- First-crossing existence for continuous effective-exponent profiles: if `IsCoreWallBranch ΔL`
holds and `effectiveExponent ΔL` is continuous on `(0, ∞)`, then the superquadratic wall set
`{r : ℝ | 0 < r ∧ 5 / 2 ≤ effectiveExponent ΔL r}` admits a strictly positive least element
`r_first > 0` (`IsLeast`) at which `effectiveExponent ΔL r_first = 5 / 2`, while
`effectiveExponent ΔL r < 5 / 2` throughout the inner core `(0, r_first)`. -/
theorem exists_first_coreWall_crossing {ΔL : ℝ → ℝ} (hB : IsCoreWallBranch ΔL)
    (hCont : ContinuousOn (effectiveExponent ΔL) (Set.Ioi 0)) :
    ∃ r_first : ℝ,
      IsLeast {r : ℝ | 0 < r ∧ (5 / 2 : ℝ) ≤ effectiveExponent ΔL r} r_first ∧
      0 < r_first ∧
      effectiveExponent ΔL r_first = 5 / 2 ∧
      ∀ r ∈ Set.Ioo 0 r_first, effectiveExponent ΔL r < 5 / 2 := by
  obtain ⟨_, htend, r_wall, hr_wall_pos, hwall_ge, _⟩ := hB
  have hev : {r : ℝ | effectiveExponent ΔL r < 5 / 2} ∈ 𝓝[>] (0 : ℝ) :=
    htend.eventually (gt_mem_nhds (by norm_num))
  rw [Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  let S : Set ℝ := {r : ℝ | 0 < r ∧ (5 / 2 : ℝ) ≤ effectiveExponent ΔL r}
  have hS_ne : S.Nonempty := ⟨r_wall, hr_wall_pos, hwall_ge⟩
  have hδ_lb : ∀ r ∈ S, δ ≤ r := by
    rintro r ⟨hr_pos, hr_ge⟩
    by_contra! hr_lt
    have hmem : r ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 := by
      refine ⟨?_, hr_pos⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr_pos]
      exact hr_lt
    have hlt : effectiveExponent ΔL r < 5 / 2 := hδ hmem
    linarith
  have hS_bdd : BddBelow S := ⟨δ, hδ_lb⟩
  set r_first : ℝ := sInf S
  have hδ_le : δ ≤ r_first := le_csInf hS_ne hδ_lb
  have hr_pos : 0 < r_first := hδ_pos.trans_le hδ_le
  have hcore : ∀ r ∈ Set.Ioo 0 r_first, effectiveExponent ΔL r < 5 / 2 := by
    rintro r ⟨hr0, hrr⟩
    by_contra! hge
    exact not_lt_of_ge (csInf_le hS_bdd ⟨hr0, hge⟩) hrr
  have hcont_at : ContinuousAt (effectiveExponent ΔL) r_first :=
    hCont.continuousAt (Ioi_mem_nhds hr_pos)
  have hge : (5 / 2 : ℝ) ≤ effectiveExponent ΔL r_first := by
    have hseq : ∀ n : ℕ, ∃ u ∈ S, u < r_first + 1 / ((n : ℝ) + 1) := fun n ↦
      exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right r_first (by positivity))
    choose u hu_mem hu_lt using hseq
    have hu_ge : ∀ n : ℕ, r_first ≤ u n := fun n ↦ csInf_le hS_bdd (hu_mem n)
    have hu_tend : Tendsto u atTop (𝓝 r_first) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hu_ge
        (fun n ↦ (hu_lt n).le)
      have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (tendsto_const_nhds (x := r_first)).add h0
    exact ge_of_tendsto (hcont_at.tendsto.comp hu_tend)
      (Eventually.of_forall fun n ↦ (hu_mem n).2)
  have hle : effectiveExponent ΔL r_first ≤ 5 / 2 := by
    let v : ℕ → ℝ := fun n ↦ r_first * (((n : ℝ) + 1) / ((n : ℝ) + 2))
    have hv_mem : ∀ n : ℕ, v n ∈ Set.Ioo 0 r_first := fun n ↦ by
      refine ⟨by dsimp [v]; positivity, ?_⟩
      dsimp [v]
      have hfrac : ((n : ℝ) + 1) / ((n : ℝ) + 2) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith)
      nlinarith
    have hv_tend : Tendsto v atTop (𝓝 r_first) := by
      have hsub : ∀ n : ℕ, v n = r_first - r_first * (1 / (((n + 1 : ℕ) : ℝ) + 1)) := fun n ↦ by
        dsimp [v]
        push_cast
        have hden : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
        have hden2 : (n : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hden, hden2]
        ring
      have h1 : Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      have h2 : Tendsto (fun n : ℕ ↦ r_first - r_first * (1 / (((n + 1 : ℕ) : ℝ) + 1))) atTop
          (𝓝 r_first) := by
        simpa using tendsto_const_nhds.sub (h1.const_mul r_first)
      exact h2.congr fun n ↦ (hsub n).symm
    exact le_of_tendsto (hcont_at.tendsto.comp hv_tend)
      (Eventually.of_forall fun n ↦ (hcore (v n) (hv_mem n)).le)
  have heq : effectiveExponent ΔL r_first = 5 / 2 := le_antisymm hle hge
  exact ⟨r_first, ⟨⟨hr_pos, hge⟩, fun r hr ↦ csInf_le hS_bdd hr⟩, hr_pos, heq, hcore⟩

/-- Junk-value guard: any profile `ΔL` that is non-positive at some `r > 0` (such as negated
excess-loss profiles `-r^2 * (1 + r^2) / (1 + r^2 / 10)` sharing the same algebraic ratio
`r * deriv ΔL r / ΔL r`) is rejected by `IsCoreWallBranch`. -/
theorem not_isCoreWallBranch_of_nonpos {ΔL : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hΔ : ΔL r ≤ 0) :
    ¬ IsCoreWallBranch ΔL ∧
      (effectiveExponent (fun x ↦ -ΔL x) r = effectiveExponent ΔL r) := by
  refine ⟨fun h ↦ by linarith [(h.1 r hr).1], ?_⟩
  have hneg : (fun x ↦ -ΔL x) = -ΔL := rfl
  rw [effectiveExponent_def, effectiveExponent_def, hneg, deriv.neg, mul_neg, neg_div_neg_eq]

private lemma hasDerivAt_rational_rollover (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x ^ 2 * (1 + x ^ 2) / (1 + x ^ 2 / 10))
      (((2 * r * (1 + r ^ 2) + r ^ 2 * (2 * r)) * (1 + r ^ 2 / 10) -
        r ^ 2 * (1 + r ^ 2) * (2 * r / 10)) / (1 + r ^ 2 / 10) ^ 2) r := by
  have hden : 1 + r ^ 2 / 10 ≠ 0 := by positivity
  have hf1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r)
  have hf2 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * r) r := hf1.const_add 1
  have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 2 * (1 + x ^ 2))
      (2 * r * (1 + r ^ 2) + r ^ 2 * (2 * r)) r := hf1.mul hf2
  have hg : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2 / 10) (2 * r / 10) r :=
    (hf1.div_const 10).const_add 1
  exact hnum.div hg hden

private lemma effectiveExponent_rational_rollover_eq {r : ℝ} (hr : r ≠ 0) :
    effectiveExponent (fun x : ℝ ↦ x ^ 2 * (1 + x ^ 2) / (1 + x ^ 2 / 10)) r =
      2 + 18 * r ^ 2 / ((1 + r ^ 2) * (10 + r ^ 2)) := by
  have hd : deriv (fun x : ℝ ↦ x ^ 2 * (1 + x ^ 2) / (1 + x ^ 2 / 10)) r =
      (((2 * r * (1 + r ^ 2) + r ^ 2 * (2 * r)) * (1 + r ^ 2 / 10) -
        r ^ 2 * (1 + r ^ 2) * (2 * r / 10)) / (1 + r ^ 2 / 10) ^ 2) :=
    (hasDerivAt_rational_rollover r).deriv
  rw [effectiveExponent_def, hd]
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have h1 : 1 + r ^ 2 ≠ 0 := by positivity
  have h10 : 10 + r ^ 2 ≠ 0 := by positivity
  have hden : 1 + r ^ 2 / 10 ≠ 0 := by positivity
  field_simp [hr2, h1, h10, hden]
  ring

/-- Non-vacuity witness: the strictly increasing positive rational profile
`ΔL(r) = r^2 * (1 + r^2) / (1 + r^2 / 10)` satisfies `IsCoreWallBranch ΔL`, transitioning from a
quadratic core (`n_eff → 2` as `r → 0⁺`) to a superquadratic wall (`n_eff(2) = 106 / 35 > 5 / 2`)
and an outer rollover (`n_eff(10) = 2402 / 1111 < n_eff(2)`), whereas its negated counterpart
`-ΔL` is rejected despite having identical `effectiveExponent`. -/
theorem witness_coreWallBranch_rational_rollover :
    let ΔL : ℝ → ℝ := fun r ↦ r ^ 2 * (1 + r ^ 2) / (1 + r ^ 2 / 10)
    (∀ r > 0, 0 < ΔL r) ∧ IsCoreWallBranch ΔL ∧ ¬ IsCoreWallBranch (fun r ↦ -ΔL r) := by
  intro ΔL
  have hpos : ∀ r > 0, 0 < ΔL r := fun r hr ↦ by positivity
  have hneg : ¬ IsCoreWallBranch (fun r ↦ -ΔL r) :=
    (not_isCoreWallBranch_of_nonpos (ΔL := fun r ↦ -ΔL r) one_pos
      (neg_nonpos.mpr (hpos 1 one_pos).le)).1
  refine ⟨hpos, ⟨fun r hr ↦ ⟨hpos r hr, (hasDerivAt_rational_rollover r).differentiableAt⟩,
      ?_, 2, by norm_num, ?_, 10, by norm_num, ?_⟩, hneg⟩
  · have hcont : ContinuousAt (fun r : ℝ ↦ 2 + 18 * r ^ 2 / ((1 + r ^ 2) * (10 + r ^ 2))) 0 := by
      refine ContinuousAt.add continuousAt_const (ContinuousAt.div ?_ ?_ (by norm_num))
      · exact continuousAt_const.mul (continuousAt_id.pow 2)
      · exact (continuousAt_const.add (continuousAt_id.pow 2)).mul
          (continuousAt_const.add (continuousAt_id.pow 2))
    have htend0 :
        Tendsto (fun r : ℝ ↦ 2 + 18 * r ^ 2 / ((1 + r ^ 2) * (10 + r ^ 2)))
          (𝓝[>] 0) (𝓝 2) := by
      have hval : (2 : ℝ) + 18 * 0 ^ 2 / ((1 + 0 ^ 2) * (10 + 0 ^ 2)) = 2 := by norm_num
      simpa [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine htend0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact (effectiveExponent_rational_rollover_eq hr.ne').symm
  · rw [effectiveExponent_rational_rollover_eq (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  · rw [effectiveExponent_rational_rollover_eq (by norm_num : (10 : ℝ) ≠ 0),
      effectiveExponent_rational_rollover_eq (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num

/-- Sharpness witness: any pure positive quadratic profile `ΔL(r) = c * r^2` (`c > 0`) has
constant effective exponent `2` for all `r > 0` and therefore fails `IsCoreWallBranch`. -/
theorem witness_not_coreWallBranch_pure_quadratic {c : ℝ} (hc : 0 < c) :
    (∀ r > 0, effectiveExponent (fun x ↦ c * x ^ 2) r = 2) ∧
      ¬ IsCoreWallBranch (fun x ↦ c * x ^ 2) := by
  have hexp : ∀ r > 0, effectiveExponent (fun x ↦ c * x ^ 2) r = 2 := by
    intro r hr
    have hd : HasDerivAt (fun x : ℝ ↦ c * x ^ 2) (c * (2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).const_mul c
    rw [effectiveExponent_def, hd.deriv]
    have hc' : c ≠ 0 := hc.ne'
    have hr' : r ≠ 0 := hr.ne'
    field_simp [hc', hr']
  refine ⟨hexp, ?_⟩
  rintro ⟨_, _, r_wall, hr_wall, hwall, _⟩
  rw [hexp r_wall hr_wall] at hwall
  linarith

/-! ### Confident cross-entropy loss slice -/

/-- Exact directional multiclass cross-entropy loss slice
`L_CE(s) = N⁻¹ ∑_i log(1 + ∑_{j ≠ y_i} exp(-m_{ij}(s)))` expressed in terms of correct-versus-
incorrect logit margins `m i j s`. -/
noncomputable def exactCESlice {ιData K : Type*} [Fintype ιData] [Fintype K]
    [DecidableEq K] (y : ιData → K) (m : ιData → K → ℝ → ℝ) (s : ℝ) : ℝ :=
  (Fintype.card ιData : ℝ)⁻¹ *
    ∑ i : ιData, Real.log (1 + ∑ j ∈ Finset.univ.erase (y i), Real.exp (-m i j s))

/-- Definitional unfolding of `Papers.arxiv_2609_18314.exactCESlice`. -/
theorem exactCESlice_def {ιData K : Type*} [Fintype ιData] [Fintype K] [DecidableEq K]
    (y : ιData → K) (m : ιData → K → ℝ → ℝ) (s : ℝ) :
    exactCESlice y m s =
      (Fintype.card ιData : ℝ)⁻¹ *
        ∑ i : ιData, Real.log (1 + ∑ j ∈ Finset.univ.erase (y i), Real.exp (-m i j s)) := by rfl

/-- Confident cross-entropy exponential-sum surrogate slice
`L_conf(s) = N⁻¹ ∑_i ∑_{j ≠ y_i} exp(-m_{0,ij} + a_{ij} s)` obtained by applying `log(1 + u) ≃ u`
to linearized margins `m_{ij}(s) = m_{0,ij} - a_{ij} s`. -/
noncomputable def confidentCESlice {ιData K : Type*} [Fintype ιData] [Fintype K]
    [DecidableEq K] (y : ιData → K) (m₀ a : ιData → K → ℝ) (s : ℝ) : ℝ :=
  (Fintype.card ιData : ℝ)⁻¹ *
    ∑ i : ιData, ∑ j ∈ Finset.univ.erase (y i), Real.exp (-m₀ i j + a i j * s)

/-- Definitional unfolding of `Papers.arxiv_2609_18314.confidentCESlice`. -/
theorem confidentCESlice_def {ιData K : Type*} [Fintype ιData] [Fintype K] [DecidableEq K]
    (y : ιData → K) (m₀ a : ιData → K → ℝ) (s : ℝ) :
    confidentCESlice y m₀ a s =
      (Fintype.card ιData : ℝ)⁻¹ *
        ∑ i : ιData, ∑ j ∈ Finset.univ.erase (y i), Real.exp (-m₀ i j + a i j * s) := by rfl

/-- Loss-weighted mean directional slope
`⟨a⟩_s = (∑_i ∑_{j ≠ y_i} exp(-m_{0,ij} + a_{ij} s) a_{ij}) /
  (∑_i ∑_{j ≠ y_i} exp(-m_{0,ij} + a_{ij} s))` along the confident cross-entropy slice at
displacement `s`. -/
noncomputable def confidentWeightedMeanSlope {ιData K : Type*} [Fintype ιData] [Fintype K]
    [DecidableEq K] (y : ιData → K) (m₀ a : ιData → K → ℝ) (s : ℝ) : ℝ :=
  (∑ i : ιData, ∑ j ∈ Finset.univ.erase (y i), Real.exp (-m₀ i j + a i j * s) * a i j) /
    (∑ i : ιData, ∑ j ∈ Finset.univ.erase (y i), Real.exp (-m₀ i j + a i j * s))

/-- Definitional unfolding of `Papers.arxiv_2609_18314.confidentWeightedMeanSlope`. -/
theorem confidentWeightedMeanSlope_def {ιData K : Type*} [Fintype ιData] [Fintype K]
    [DecidableEq K] (y : ιData → K) (m₀ a : ιData → K → ℝ) (s : ℝ) :
    confidentWeightedMeanSlope y m₀ a s =
      (∑ i : ιData, ∑ j ∈ Finset.univ.erase (y i), Real.exp (-m₀ i j + a i j * s) * a i j) /
        (∑ i : ιData, ∑ j ∈ Finset.univ.erase (y i), Real.exp (-m₀ i j + a i j * s)) := by rfl

/-- When `m i j s = z i (y i) s - z i j s` is the logit margin between the target class `y i` and
class `j`, `exactCESlice` equals the standard multiclass log-sum-exp cross-entropy
`N⁻¹ ∑_i (log (∑_k exp(z_{ik}(s))) - z_{i, y_i}(s))`. -/
theorem exactCESlice_logitMargin_eq {ιData K : Type*} [Fintype ιData] [Fintype K] [DecidableEq K]
    (y : ιData → K) (z : ιData → K → ℝ → ℝ) (s : ℝ) :
    exactCESlice y (fun i j t ↦ z i (y i) t - z i j t) s =
      (Fintype.card ιData : ℝ)⁻¹ *
        ∑ i : ιData, (Real.log (∑ k : K, Real.exp (z i k s)) - z i (y i) s) := by
  rw [exactCESlice_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsplit :
      (∑ k : K, Real.exp (z i k s)) =
        Real.exp (z i (y i) s) *
          (1 + ∑ j ∈ Finset.univ.erase (y i), Real.exp (-(z i (y i) s - z i j s))) := by
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ Real.exp (z i k s)) (Finset.mem_univ (y i)),
      mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Real.exp_add]
    ring_nf
  have hpos1 : 0 < Real.exp (z i (y i) s) := Real.exp_pos _
  have hpos2 :
      0 < 1 + ∑ j ∈ Finset.univ.erase (y i), Real.exp (-(z i (y i) s - z i j s)) :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  rw [hsplit, Real.log_mul hpos1.ne' hpos2.ne', Real.log_exp]
  ring

private lemma log_one_add_sandwich_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ x := by
  refine ⟨?_, ?_⟩
  · have h1 : x - x ^ 2 / 2 ≤ 2 * x / (x + 2) := by
      rw [le_div_iff₀ (by linarith)]
      have hx3 : 0 ≤ x ^ 3 := by positivity
      nlinarith
    exact h1.trans (Real.le_log_one_add_of_nonneg hx)
  · linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]

/-- Confident approximation bounds for linear margins `m i j s = m₀ i j - a i j * s`: letting
`U i = ∑_{j ≠ y_i} exp(-m₀ i j + a i j * s)` denote sample `i`'s exponential margin sum,
`confidentCESlice` upper-bounds `exactCESlice` with non-negative approximation error bounded
quadratically by `N⁻¹ ∑_i U_i^2 / 2`. -/
theorem confidentCESlice_tangent_and_quadratic_bound {ιData K : Type*} [Fintype ιData]
    [Fintype K] [DecidableEq K] (y : ιData → K) (m : ιData → K → ℝ → ℝ)
    (m₀ a : ιData → K → ℝ) (s : ℝ) (hm : ∀ i j, m i j s = m₀ i j - a i j * s) :
    let U : ιData → ℝ := fun i ↦
      ∑ j ∈ Finset.univ.erase (y i), Real.exp (-m₀ i j + a i j * s)
    0 ≤ confidentCESlice y m₀ a s - exactCESlice y m s ∧
      confidentCESlice y m₀ a s - exactCESlice y m s ≤
        (Fintype.card ιData : ℝ)⁻¹ * ∑ i : ιData, U i ^ 2 / 2 := by
  intro U
  have hsum_eq :
      ∀ i : ιData, (∑ j ∈ Finset.univ.erase (y i), Real.exp (-m i j s)) = U i := by
    intro i
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hm i j]
    ring_nf
  have hdiff :
      confidentCESlice y m₀ a s - exactCESlice y m s =
        (Fintype.card ιData : ℝ)⁻¹ * ∑ i : ιData, (U i - Real.log (1 + U i)) := by
    rw [confidentCESlice_def, exactCESlice_def, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsum_eq i]
  have hU_nonneg : ∀ i : ιData, 0 ≤ U i := fun i ↦
    Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  rw [hdiff]
  refine ⟨?_, ?_⟩
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
    linarith [(log_one_add_sandwich_of_nonneg (hU_nonneg i)).2]
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    linarith [(log_one_add_sandwich_of_nonneg (hU_nonneg i)).1]

/-- For binary targets (`K = Bool`), `exactCESlice` reduces to the single-margin binary
cross-entropy average `N⁻¹ ∑_i log(1 + exp(-m_{i, !y_i}(s)))`. -/
theorem exactCESlice_bool_eq {ιData : Type*} [Fintype ιData]
    (y : ιData → Bool) (m : ιData → Bool → ℝ → ℝ) (s : ℝ) :
    exactCESlice y m s =
      (Fintype.card ιData : ℝ)⁻¹ *
        ∑ i : ιData, Real.log (1 + Real.exp (-m i (!y i) s)) := by
  rw [exactCESlice_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have herase : (Finset.univ.erase (y i) : Finset Bool) = {!y i} := by
    cases y i <;> decide
  rw [herase, Finset.sum_singleton]

/-- For binary targets (`K = Bool`), `confidentCESlice` reduces to the single-margin exponential
sum `N⁻¹ ∑_i exp(-m_{0, i, !y_i} + a_{i, !y_i} * s)`. -/
theorem confidentCESlice_bool_eq {ιData : Type*} [Fintype ιData]
    (y : ιData → Bool) (m₀ a : ιData → Bool → ℝ) (s : ℝ) :
    confidentCESlice y m₀ a s =
      (Fintype.card ιData : ℝ)⁻¹ *
        ∑ i : ιData, Real.exp (-m₀ i (!y i) + a i (!y i) * s) := by
  rw [confidentCESlice_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have herase : (Finset.univ.erase (y i) : Finset Bool) = {!y i} := by
    cases y i <;> decide
  rw [herase, Finset.sum_singleton]

/-- When `confidentCESlice y m₀ a 0 > 0` (i.e. `ιData` is nonempty and at least one class is
distinct from `y i`), the normalized confident loss `confidentCESlice y m₀ a s /
confidentCESlice y m₀ a 0` is the moment-generating function `∑_{i, j ≠ y_i} w_{ij} exp(a_{ij} s)`
of the baseline cross-entropy-weighted slope distribution `w_{ij} ∝ exp(-m_{0,ij})`. -/
theorem confidentCESlice_ratio_eq_weighted_mgf {ιData K : Type*} [Fintype ιData] [Fintype K]
    [DecidableEq K] (y : ιData → K) (m₀ a : ιData → K → ℝ)
    (hpos : 0 < confidentCESlice y m₀ a 0) (s : ℝ) :
    let Z : ℝ := ∑ i : ιData, ∑ j ∈ Finset.univ.erase (y i), Real.exp (-m₀ i j)
    let w : ιData → K → ℝ := fun i j ↦ Real.exp (-m₀ i j) / Z
    (∑ i : ιData, ∑ j ∈ Finset.univ.erase (y i), w i j = 1) ∧
      confidentCESlice y m₀ a s / confidentCESlice y m₀ a 0 =
        ∑ i : ιData, ∑ j ∈ Finset.univ.erase (y i), w i j * Real.exp (a i j * s) := by
  intro Z w
  have h0 : confidentCESlice y m₀ a 0 = (Fintype.card ιData : ℝ)⁻¹ * Z := by
    simp [confidentCESlice_def, Z]
  rw [h0] at hpos
  have hcard_ne : (Fintype.card ιData : ℝ)⁻¹ ≠ 0 := left_ne_zero_of_mul hpos.ne'
  have hZ_ne : Z ≠ 0 := right_ne_zero_of_mul hpos.ne'
  refine ⟨?_, ?_⟩
  · simp only [w, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hZ_ne
  · rw [confidentCESlice_def, h0, mul_div_mul_left _ _ hcard_ne, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [w, Real.exp_add]
    ring

/-- **Logarithmic-Derivative Weighted-Slope Identity (`d log L_conf / d log |s| = s ⟨a⟩_s`)**:
whenever `0 < confidentCESlice y m₀ a s`, the logarithmic growth rate
`s * deriv (confidentCESlice y m₀ a) s / confidentCESlice y m₀ a s` equals
`s * confidentWeightedMeanSlope y m₀ a s` (and for `s > 0`, equals the log--log derivative
`d (log L_conf(exp t)) / d t` at `t = log s`). -/
theorem confidentCESlice_logDeriv_eq_weightedMeanSlope {ιData K : Type*} [Fintype ιData]
    [Fintype K] [DecidableEq K] (y : ιData → K) (m₀ a : ιData → K → ℝ) {s : ℝ}
    (hpos : 0 < confidentCESlice y m₀ a s) :
    s * deriv (confidentCESlice y m₀ a) s / confidentCESlice y m₀ a s =
        s * confidentWeightedMeanSlope y m₀ a s ∧
      (0 < s →
        deriv (fun t ↦ Real.log (confidentCESlice y m₀ a (Real.exp t))) (Real.log s) =
          s * confidentWeightedMeanSlope y m₀ a s) := by
  let num : ℝ := ∑ i : ιData, ∑ j ∈ Finset.univ.erase (y i), Real.exp (-m₀ i j + a i j * s) * a i j
  let den : ℝ := ∑ i : ιData, ∑ j ∈ Finset.univ.erase (y i), Real.exp (-m₀ i j + a i j * s)
  have hfn : confidentCESlice y m₀ a = fun t ↦
      (Fintype.card ιData : ℝ)⁻¹ *
        ∑ i : ιData, ∑ j ∈ Finset.univ.erase (y i), Real.exp (-m₀ i j + a i j * t) :=
    funext (confidentCESlice_def y m₀ a)
  have hderiv : HasDerivAt (confidentCESlice y m₀ a) ((Fintype.card ιData : ℝ)⁻¹ * num) s := by
    rw [hfn]
    refine (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_).const_mul _
    have hlin : HasDerivAt (fun t : ℝ ↦ -m₀ i j + a i j * t) (a i j) s := by
      simpa using ((hasDerivAt_id s).const_mul (a i j)).const_add (-m₀ i j)
    exact hlin.exp
  have hval : confidentCESlice y m₀ a s = (Fintype.card ιData : ℝ)⁻¹ * den :=
    confidentCESlice_def y m₀ a s
  have hpos' : 0 < (Fintype.card ιData : ℝ)⁻¹ * den := hval ▸ hpos
  have hcard_ne : (Fintype.card ιData : ℝ)⁻¹ ≠ 0 := left_ne_zero_of_mul hpos'.ne'
  have halg : s * deriv (confidentCESlice y m₀ a) s / confidentCESlice y m₀ a s =
      s * confidentWeightedMeanSlope y m₀ a s := by
    rw [hderiv.deriv, hval, confidentWeightedMeanSlope_def]
    change s * ((Fintype.card ιData : ℝ)⁻¹ * num) / ((Fintype.card ιData : ℝ)⁻¹ * den) =
      s * (num / den)
    rw [mul_div_assoc, mul_div_mul_left _ _ hcard_ne]
  refine ⟨halg, fun hs ↦ ?_⟩
  rw [← effectiveExponent_eq_deriv_log hs hpos hderiv.differentiableAt, effectiveExponent_def,
    halg]

private lemma effectiveExponent_tendsto_two_of_deriv2 {ΔL dΔ : ℝ → ℝ} {c₂ : ℝ}
    (h0 : ΔL 0 = 0) (hd1 : ∀ r : ℝ, HasDerivAt ΔL (dΔ r) r)
    (hd0 : dΔ 0 = 0) (hd2 : HasDerivAt dΔ c₂ 0) (hc₂ : c₂ ≠ 0) :
    Tendsto (effectiveExponent ΔL) (𝓝[>] 0) (𝓝 2) := by
  have hslope_ne : Tendsto (fun r : ℝ ↦ r⁻¹ * (dΔ r - dΔ 0)) (𝓝[≠] 0) (𝓝 c₂) := by
    simpa only [zero_add, smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hd2
  have hslope : Tendsto (fun r : ℝ ↦ dΔ r / r) (𝓝[>] 0) (𝓝 c₂) := by
    have hsub : Tendsto (fun r : ℝ ↦ r⁻¹ * (dΔ r - dΔ 0)) (𝓝[>] 0) (𝓝 c₂) :=
      hslope_ne.mono_left (nhdsWithin_mono 0 fun _ hr ↦ ne_of_gt hr)
    refine hsub.congr' (Eventually.of_forall fun r ↦ ?_)
    dsimp only
    rw [hd0, sub_zero, div_eq_inv_mul]
  have hlhop : Tendsto (fun r : ℝ ↦ ΔL r / r ^ 2) (𝓝[>] 0) (𝓝 (c₂ / 2)) := by
    refine HasDerivAt.lhopital_zero_nhdsGT
      (Eventually.of_forall hd1)
      (Eventually.of_forall fun r ↦ by simpa using hasDerivAt_pow 2 r)
      ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      positivity
    · simpa [h0] using (hd1 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    · have hhalf : Tendsto (fun r : ℝ ↦ (dΔ r / r) / 2) (𝓝[>] 0) (𝓝 (c₂ / 2)) :=
        hslope.div_const 2
      refine hhalf.congr' (Eventually.of_forall fun r ↦ ?_)
      ring
  have hquot : Tendsto (fun r : ℝ ↦ (dΔ r / r) / (ΔL r / r ^ 2)) (𝓝[>] 0) (𝓝 2) := by
    have hc₂_div : c₂ / 2 ≠ 0 := div_ne_zero hc₂ two_ne_zero
    have hlim_eq : c₂ / (c₂ / 2) = 2 := by field_simp [hc₂]
    exact hlim_eq ▸ (hslope.div hlhop hc₂_div)
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hr_ne : r ≠ 0 := hr.ne'
  rw [effectiveExponent_def, (hd1 r).deriv]
  field_simp [hr_ne]

/-- **Genuine Exact Cross-Entropy Core--Wall--Rollover Witness**:
for a `2`-sample (`ιData = Fin 2`), binary (`K = Bool`), confident cross-entropy slice
`ϕ = exactCESlice y m` with targets `y = ![true, false]` and symmetric linear margins
`m 0 _ s = 10 - s` and `m 1 _ s = 10 + s`, the origin `s_* = 0` is a global/local minimum and
`IsCoreWallSlice ϕ 0` holds: both positive and negative excess-loss branches start in a quadratic
core (`n_eff(r) → 2` as `r → 0⁺`), cross into a superquadratic wall (`n_eff(6) ≥ 5 / 2`), and
undergo logarithmic rollover at large displacement (`n_eff(100) < 5 / 2 ≤ n_eff(6)`). -/
theorem witness_coreWallSlice_exactCE :
    let y : Fin 2 → Bool := ![true, false]
    let m : Fin 2 → Bool → ℝ → ℝ := fun i _ s ↦ if i = 0 then 10 - s else 10 + s
    IsCoreWallSlice (exactCESlice y m) 0 := by
  intro y m
  let ϕ : ℝ → ℝ := exactCESlice y m
  have hϕ_eq : ∀ s : ℝ, ϕ s =
      2⁻¹ * (Real.log (1 + Real.exp (s - 10)) + Real.log (1 + Real.exp (-s - 10))) := by
    intro s
    rw [show ϕ s = exactCESlice y m s from rfl, exactCESlice_bool_eq, Fin.sum_univ_two]
    simp only [Fintype.card_fin, Nat.cast_ofNat, m, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    congr 1
    congr 1 <;> congr 2 <;> ring
  have hϕ_prod : ∀ s : ℝ, ϕ s =
      2⁻¹ * Real.log (1 + Real.exp (-20) + Real.exp (-10) * (Real.exp s + Real.exp (-s))) := by
    intro s
    rw [hϕ_eq s, ← Real.log_mul (by positivity) (by positivity)]
    congr 2
    have h1 : Real.exp (s - 10) = Real.exp (-10) * Real.exp s := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-s - 10) = Real.exp (-10) * Real.exp (-s) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (-10) * Real.exp (-10) = Real.exp (-20) := by
      rw [← Real.exp_add]; norm_num
    have h4 : Real.exp s * Real.exp (-s) = 1 := by
      rw [Real.exp_neg]; exact mul_inv_cancel₀ (Real.exp_ne_zero s)
    calc (1 + Real.exp (s - 10)) * (1 + Real.exp (-s - 10))
        = 1 + (Real.exp (s - 10) + Real.exp (-s - 10)) +
            Real.exp (s - 10) * Real.exp (-s - 10) := by ring
      _ = 1 + Real.exp (-10) * (Real.exp s + Real.exp (-s)) +
            (Real.exp (-10) * Real.exp (-10)) * (Real.exp s * Real.exp (-s)) := by
          rw [h1, h2]; ring
      _ = 1 + Real.exp (-20) + Real.exp (-10) * (Real.exp s + Real.exp (-s)) := by
          rw [h3, h4]; ring
  have hcosh_id : ∀ s : ℝ, Real.exp s + Real.exp (-s) - 2 =
      Real.exp (-s) * (Real.exp s - 1) ^ 2 := fun s ↦ by
    rw [Real.exp_neg]; field_simp [Real.exp_ne_zero s]; ring
  have hmin : IsLocalMin ϕ 0 := by
    refine Eventually.of_forall fun s ↦ ?_
    rw [hϕ_prod 0, hϕ_prod s]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by positivity)
    have hge2 : 2 ≤ Real.exp s + Real.exp (-s) := by
      have hnn : 0 ≤ Real.exp (-s) * (Real.exp s - 1) ^ 2 := by positivity
      linarith [hcosh_id s]
    have hexp0 : Real.exp 0 + Real.exp (-0) = 2 := by simp; norm_num
    rw [hexp0]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hge2 (Real.exp_pos _).le) _
  have hexcess_even : excessLossNeg ϕ 0 = excessLossPos ϕ 0 := by
    ext r
    simp only [excessLossNeg_def, excessLossPos_def, zero_sub, zero_add, hϕ_prod, neg_neg]
    rw [add_comm (Real.exp (-r)) (Real.exp r)]
  suffices hbranch : IsCoreWallBranch (excessLossPos ϕ 0) by
    exact ⟨hmin, hbranch, hexcess_even ▸ hbranch⟩
  let ΔL : ℝ → ℝ := excessLossPos ϕ 0
  let dΔ : ℝ → ℝ := fun r ↦
    2⁻¹ * (Real.exp (r - 10) / (1 + Real.exp (r - 10)) -
      Real.exp (-r - 10) / (1 + Real.exp (-r - 10)))
  have hd1 : ∀ r : ℝ, HasDerivAt ΔL (dΔ r) r := by
    intro r
    have hfn : ΔL = fun x ↦
        2⁻¹ * (Real.log (1 + Real.exp (x - 10)) + Real.log (1 + Real.exp (-x - 10))) - ϕ 0 := by
      ext x; simp [ΔL, excessLossPos_def, hϕ_eq x]
    rw [hfn]
    have hp1 : HasDerivAt (fun x : ℝ ↦ Real.exp (x - 10)) (Real.exp (r - 10)) r := by
      simpa using ((hasDerivAt_id r).sub_const 10).exp
    have hp2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x - 10)) (-Real.exp (-r - 10)) r := by
      have hlin : HasDerivAt (fun x : ℝ ↦ -x - 10) (-1) r := by
        simpa using (hasDerivAt_id r).neg.sub_const 10
      simpa using hlin.exp
    have hl1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + Real.exp (x - 10)))
        (Real.exp (r - 10) / (1 + Real.exp (r - 10))) r :=
      (hp1.const_add 1).log (by positivity)
    have hl2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + Real.exp (-x - 10)))
        (-Real.exp (-r - 10) / (1 + Real.exp (-r - 10))) r :=
      (hp2.const_add 1).log (by positivity)
    convert ((hl1.add hl2).const_mul (2⁻¹ : ℝ)).sub_const (ϕ 0) using 1
    simp only [dΔ]; ring
  have hΔ_pos : ∀ r > 0, 0 < ΔL r := by
    intro r hr
    simp only [ΔL, excessLossPos_def, zero_add, sub_pos, hϕ_prod]
    refine mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity) ?_) (by positivity)
    have hgt1 : 0 < Real.exp r - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hr)
    have hgt2 : 2 < Real.exp r + Real.exp (-r) := by
      have hpos_sq : 0 < Real.exp (-r) * (Real.exp r - 1) ^ 2 := by positivity
      linarith [hcosh_id r]
    have hexp0 : Real.exp 0 + Real.exp (-0) = 2 := by simp; norm_num
    rw [hexp0]
    exact add_lt_add_right (mul_lt_mul_of_pos_left hgt2 (Real.exp_pos _)) _
  have htend_core : Tendsto (effectiveExponent ΔL) (𝓝[>] 0) (𝓝 2) := by
    have hd0 : dΔ 0 = 0 := by simp [dΔ]
    have hd2 : HasDerivAt dΔ (Real.exp (-10) / (1 + Real.exp (-10)) ^ 2) 0 := by
      have h_sig1 : HasDerivAt (fun r : ℝ ↦ Real.exp (r - 10) / (1 + Real.exp (r - 10)))
          (Real.exp (-10) / (1 + Real.exp (-10)) ^ 2) 0 := by
        have he1 : HasDerivAt (fun r : ℝ ↦ Real.exp (r - 10)) (Real.exp (0 - 10)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).sub_const 10).exp
        convert he1.div (he1.const_add 1) (by positivity) using 1
        norm_num; ring
      have h_sig2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r - 10) / (1 + Real.exp (-r - 10)))
          (-(Real.exp (-10) / (1 + Real.exp (-10)) ^ 2)) 0 := by
        have he2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r - 10)) (-Real.exp (-0 - 10)) 0 := by
          have hl : HasDerivAt (fun r : ℝ ↦ -r - 10) (-1) 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).neg.sub_const 10
          simpa using hl.exp
        convert he2.div (he2.const_add 1) (by positivity) using 1
        norm_num; ring
      convert (h_sig1.sub h_sig2).const_mul (2⁻¹ : ℝ) using 1
      ring
    exact effectiveExponent_tendsto_two_of_deriv2 (excessLossPos_zero ϕ 0) hd1 hd0 hd2
      (by positivity)
  have hexp1_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hexp_neg_lt : ∀ n : ℕ, 0 < n → Real.exp (-(n : ℝ)) < (1 / 2 : ℝ) ^ n := by
    intro n hn
    have hpow : (2 : ℝ) ^ n < Real.exp n := by
      calc (2 : ℝ) ^ n < (Real.exp 1) ^ n := pow_lt_pow_left₀ hexp1_gt2 (by norm_num) hn.ne'
        _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]
    rw [Real.exp_neg, one_div, inv_pow]
    exact inv_strictAnti₀ (by positivity) hpow
  have hwall : (5 / 2 : ℝ) ≤ effectiveExponent ΔL 6 := by
    have he4 : Real.exp (-4) < 1 / 16 := by
      have h := hexp_neg_lt 4 (by norm_num)
      norm_num at h
      exact h
    have he12 : Real.exp (-12) < 1 / 4096 := by
      have h := hexp_neg_lt 12 (by norm_num)
      norm_num at h
      exact h
    have he16_eq : Real.exp (-16) = Real.exp (-4) * Real.exp (-12) := by
      rw [← Real.exp_add]; norm_num
    have hΔ6_pos : 0 < ΔL 6 := hΔ_pos 6 (by norm_num)
    have hΔ6_le : ΔL 6 ≤ 2⁻¹ * Real.exp (-4) * (1 + Real.exp (-12)) := by
      have h0_pos : 0 ≤ ϕ 0 := by
        rw [hϕ_eq 0]
        have hl : 0 ≤ Real.log (1 + Real.exp (-10)) :=
          Real.log_nonneg (by linarith [Real.exp_pos (-10)])
        have h0eq : (0 : ℝ) - 10 = -10 := by ring
        have h0eq' : -(0 : ℝ) - 10 = -10 := by ring
        rw [h0eq, h0eq']
        linarith
      have hl1 : Real.log (1 + Real.exp (6 - 10)) ≤ Real.exp (-4) := by
        simpa [show (6 : ℝ) - 10 = -4 by norm_num] using
          (log_one_add_sandwich_of_nonneg (Real.exp_pos (6 - 10)).le).2
      have hl2 : Real.log (1 + Real.exp (-6 - 10)) ≤ Real.exp (-4) * Real.exp (-12) :=
        (log_one_add_sandwich_of_nonneg (Real.exp_pos (-6 - 10)).le).2.trans_eq
          (by rw [show (-6 : ℝ) - 10 = -16 by norm_num, he16_eq])
      have hdef6 : ΔL 6 = ϕ 6 - ϕ 0 := by simp [ΔL, excessLossPos_def]
      calc ΔL 6 = ϕ 6 - ϕ 0 := hdef6
        _ ≤ ϕ 6 := sub_le_self _ h0_pos
        _ = 2⁻¹ * (Real.log (1 + Real.exp (6 - 10)) + Real.log (1 + Real.exp (-6 - 10))) :=
            hϕ_eq 6
        _ ≤ 2⁻¹ * (Real.exp (-4) + Real.exp (-4) * Real.exp (-12)) :=
            mul_le_mul_of_nonneg_left (add_le_add hl1 hl2) (by norm_num)
        _ = 2⁻¹ * Real.exp (-4) * (1 + Real.exp (-12)) := by ring
    have hd6_ge : 2⁻¹ * Real.exp (-4) * (16 / 17 - 1 / 4096) ≤ dΔ 6 := by
      have h1 : 16 / 17 ≤ (1 + Real.exp (-4))⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) (by positivity)]
        linarith
      have h2 : Real.exp (-16) / (1 + Real.exp (-16)) ≤ Real.exp (-16) :=
        div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (-16)])
      have hd6_eq : dΔ 6 = 2⁻¹ * (Real.exp (-4) * (1 + Real.exp (-4))⁻¹ -
          Real.exp (-16) / (1 + Real.exp (-16))) := by
        simp only [dΔ, div_eq_mul_inv]; norm_num
      rw [hd6_eq]
      have hm1 : Real.exp (-4) * (16 / 17) ≤ Real.exp (-4) * (1 + Real.exp (-4))⁻¹ :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      have hm2 : Real.exp (-16) ≤ Real.exp (-4) * (1 / 4096) := by
        rw [he16_eq]
        exact mul_le_mul_of_nonneg_left he12.le (Real.exp_pos _).le
      linarith
    rw [effectiveExponent_def, (hd1 6).deriv, le_div_iff₀ hΔ6_pos]
    have hstep : (5 / 2 : ℝ) * ΔL 6 ≤ (5 / 2) * (2⁻¹ * Real.exp (-4) * (1 + 1 / 4096)) := by
      have h12 : 1 + Real.exp (-12) ≤ 1 + 1 / 4096 := by linarith
      calc (5 / 2 : ℝ) * ΔL 6
          ≤ (5 / 2) * (2⁻¹ * Real.exp (-4) * (1 + Real.exp (-12))) :=
            mul_le_mul_of_nonneg_left hΔ6_le (by norm_num)
        _ ≤ (5 / 2) * (2⁻¹ * Real.exp (-4) * (1 + 1 / 4096)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h12 (by positivity)) (by norm_num)
    have hgap : (5 / 2 : ℝ) * (2⁻¹ * Real.exp (-4) * (1 + 1 / 4096)) ≤
        6 * (2⁻¹ * Real.exp (-4) * (16 / 17 - 1 / 4096)) := by
      have he4_pos : 0 ≤ Real.exp (-4) := (Real.exp_pos (-4)).le
      linarith
    linarith
  have hroll : effectiveExponent ΔL 100 < 5 / 2 := by
    have hΔ100_gt : 44 < ΔL 100 := by
      have hl90 : 90 < Real.log (1 + Real.exp 90) := by
        calc (90 : ℝ) = Real.log (Real.exp 90) := (Real.log_exp 90).symm
          _ < Real.log (1 + Real.exp 90) := Real.log_lt_log (Real.exp_pos 90) (by linarith)
      have hl110 : 0 < Real.log (1 + Real.exp (-110)) :=
        Real.log_pos (by linarith [Real.exp_pos (-110)])
      have hϕ0_lt : ϕ 0 < 1 := by
        rw [hϕ_eq 0]
        have he10 : Real.exp (-10) < 1 := by
          have h := hexp_neg_lt 10 (by norm_num)
          norm_num at h
          linarith
        have hl10 : Real.log (1 + Real.exp (-10)) ≤ Real.exp (-10) :=
          (log_one_add_sandwich_of_nonneg (Real.exp_pos (-10)).le).2
        have h0eq : (0 : ℝ) - 10 = -10 := by ring
        have h0eq' : -(0 : ℝ) - 10 = -10 := by ring
        rw [h0eq, h0eq']
        linarith
      have hdef100 : ΔL 100 = ϕ 100 - ϕ 0 := by simp [ΔL, excessLossPos_def]
      rw [hdef100, hϕ_eq 100, show (100 : ℝ) - 10 = 90 by norm_num,
        show -(100 : ℝ) - 10 = -110 by norm_num]
      linarith
    have hd100_lt : dΔ 100 < 1 / 2 := by
      have h1 : Real.exp 90 / (1 + Real.exp 90) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith)
      have h2 : 0 < Real.exp (-110) / (1 + Real.exp (-110)) := by positivity
      dsimp only [dΔ]
      rw [show (100 : ℝ) - 10 = 90 by norm_num, show -(100 : ℝ) - 10 = -110 by norm_num]
      linarith
    have hΔ100_pos : 0 < ΔL 100 := by linarith
    rw [effectiveExponent_def, (hd1 100).deriv, div_lt_iff₀ hΔ100_pos]
    linarith
  exact ⟨fun r hr ↦ ⟨hΔ_pos r hr, (hd1 r).differentiableAt⟩,
    htend_core, 6, by norm_num, hwall, 100, by norm_num, hroll.trans_le hwall⟩

/-! ### Quadratic-core scale under the Gaussian slope model -/

/-- Normalized confident loss ratio `L_conf(s) / L_conf(0) = E[exp(a s)]` under a Gaussian
directional-slope distribution `a ~ N(μ_a, σ_a^2)`, defined directly via `ProbabilityTheory.mgf`
and `ProbabilityTheory.gaussianReal`. -/
noncomputable def gaussianConfidentLossRatio (μ_a σ_a s : ℝ) : ℝ :=
  ProbabilityTheory.mgf id (ProbabilityTheory.gaussianReal μ_a ⟨σ_a ^ 2, sq_nonneg σ_a⟩) s

/-- Definitional unfolding of `Papers.arxiv_2609_18314.gaussianConfidentLossRatio`. -/
theorem gaussianConfidentLossRatio_def (μ_a σ_a s : ℝ) :
    gaussianConfidentLossRatio μ_a σ_a s =
      ProbabilityTheory.mgf id
        (ProbabilityTheory.gaussianReal μ_a ⟨σ_a ^ 2, sq_nonneg σ_a⟩) s := by rfl

/-- Explicit Gaussian moment-generating-function evaluation
`gaussianConfidentLossRatio μ_a σ_a s = exp(μ_a * s + (σ_a * s)^2 / 2)`. -/
theorem gaussianConfidentLossRatio_eq_exp (μ_a σ_a s : ℝ) :
    gaussianConfidentLossRatio μ_a σ_a s = Real.exp (μ_a * s + (σ_a * s) ^ 2 / 2) := by
  rw [gaussianConfidentLossRatio_def]
  refine (congr_fun (ProbabilityTheory.mgf_id_gaussianReal (μ := μ_a)
    (v := ⟨σ_a ^ 2, sq_nonneg σ_a⟩)) s).trans ?_
  exact congrArg Real.exp (by change μ_a * s + σ_a ^ 2 * s ^ 2 / 2 = _; ring)

/-- At `s = 0`, the normalized Gaussian confident loss ratio equals `1`. -/
@[simp]
theorem gaussianConfidentLossRatio_zero (μ_a σ_a : ℝ) :
    gaussianConfidentLossRatio μ_a σ_a 0 = 1 := by
  simp [gaussianConfidentLossRatio_eq_exp]

private lemma hasDerivAt_gaussianConfidentLossRatio (μ_a σ_a s : ℝ) :
    HasDerivAt (gaussianConfidentLossRatio μ_a σ_a)
      ((μ_a + σ_a ^ 2 * s) * Real.exp (μ_a * s + (σ_a * s) ^ 2 / 2)) s := by
  have hfun :
      gaussianConfidentLossRatio μ_a σ_a =
        fun t ↦ Real.exp (μ_a * t + (σ_a * t) ^ 2 / 2) := by
    ext t
    exact gaussianConfidentLossRatio_eq_exp μ_a σ_a t
  rw [hfun]
  have hlin : HasDerivAt (fun t : ℝ ↦ μ_a * t) μ_a s := by
    simpa using (hasDerivAt_id s).const_mul μ_a
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have hquad : HasDerivAt (fun t : ℝ ↦ (σ_a * t) ^ 2 / 2) (σ_a ^ 2 * s) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ σ_a ^ 2 * (t ^ 2 / 2)) (σ_a ^ 2 * (2 * s / 2)) s :=
      (hsq.div_const 2).const_mul (σ_a ^ 2)
    have hfn : (fun t : ℝ ↦ σ_a ^ 2 * (t ^ 2 / 2)) = fun t ↦ (σ_a * t) ^ 2 / 2 := by
      ext t; ring
    have hval : σ_a ^ 2 * (2 * s / 2) = σ_a ^ 2 * s := by ring
    rwa [hfn, hval] at h1
  have hsum : HasDerivAt (fun t : ℝ ↦ μ_a * t + (σ_a * t) ^ 2 / 2) (μ_a + σ_a ^ 2 * s) s :=
    hlin.add hquad
  have hexp :
      HasDerivAt (fun t : ℝ ↦ Real.exp (μ_a * t + (σ_a * t) ^ 2 / 2))
        (Real.exp (μ_a * s + (σ_a * s) ^ 2 / 2) * (μ_a + σ_a ^ 2 * s)) s := hsum.exp
  rwa [mul_comm] at hexp

/-- The derivative of `gaussianConfidentLossRatio μ_a σ_a` at `s = 0` equals the mean slope
`μ_a`. -/
@[simp]
theorem deriv_gaussianConfidentLossRatio_zero (μ_a σ_a : ℝ) :
    deriv (gaussianConfidentLossRatio μ_a σ_a) 0 = μ_a := by
  simpa using (hasDerivAt_gaussianConfidentLossRatio μ_a σ_a 0).deriv

/-- Stationarity of the Gaussian confident loss ratio at `s = 0` holds if and only if the weighted
mean slope vanishes (`μ_a = 0`). -/
theorem gaussianConfidentStationary_iff (μ_a σ_a : ℝ) :
    deriv (gaussianConfidentLossRatio μ_a σ_a) 0 = 0 ↔ μ_a = 0 := by
  rw [deriv_gaussianConfidentLossRatio_zero]

/-- For positive baseline loss `L₀ > 0`, the origin `s = 0` is a local minimum of the Gaussian
confident surrogate `s ↦ L₀ * gaussianConfidentLossRatio μ_a σ_a s` if and only if `μ_a = 0`. -/
theorem isLocalMin_gaussianConfidentSlice_iff {L₀ μ_a σ_a : ℝ} (hL₀ : 0 < L₀) :
    IsLocalMin (fun s ↦ L₀ * gaussianConfidentLossRatio μ_a σ_a s) 0 ↔ μ_a = 0 := by
  refine ⟨fun hmin ↦ ?_, fun hμ ↦ ?_⟩
  · have hd : HasDerivAt (fun s ↦ L₀ * gaussianConfidentLossRatio μ_a σ_a s) (L₀ * μ_a) 0 := by
      simpa using (hasDerivAt_gaussianConfidentLossRatio μ_a σ_a 0).const_mul L₀
    have h0 : L₀ * μ_a = 0 := by rw [← hd.deriv, hmin.deriv_eq_zero]
    exact (mul_eq_zero.mp h0).resolve_left hL₀.ne'
  · subst hμ
    refine Eventually.of_forall fun s ↦ ?_
    dsimp only
    rw [gaussianConfidentLossRatio_zero, mul_one, gaussianConfidentLossRatio_eq_exp, zero_mul,
      zero_add]
    exact le_mul_of_one_le_right hL₀.le (Real.one_le_exp (by positivity))

/-- At the stationary mean `μ_a = 0`, the normalized excess loss ratio simplifies to
`exp((σ_a * s)^2 / 2) - 1`. -/
theorem gaussianExcessLossRatio_stationary (σ_a s : ℝ) :
    gaussianConfidentLossRatio 0 σ_a s - 1 = Real.exp ((σ_a * s) ^ 2 / 2) - 1 := by
  rw [gaussianConfidentLossRatio_eq_exp]
  ring_nf

/-- Dimensionless effective log--log exponent
`n_eff(u) = u^2 * exp(u^2 / 2) / (exp(u^2 / 2) - 1)` of the stationary Gaussian confident
cross-entropy slice in the rescaled coordinate `u = σ_a * s`. -/
noncomputable def gaussianEffectiveExponent (u : ℝ) : ℝ :=
  u ^ 2 * Real.exp (u ^ 2 / 2) / (Real.exp (u ^ 2 / 2) - 1)

/-- Definitional unfolding of `Papers.arxiv_2609_18314.gaussianEffectiveExponent`. -/
theorem gaussianEffectiveExponent_def (u : ℝ) :
    gaussianEffectiveExponent u =
      u ^ 2 * Real.exp (u ^ 2 / 2) / (Real.exp (u ^ 2 / 2) - 1) := by rfl

/-- Evenness of `gaussianEffectiveExponent`: positive and negative slice displacements have
identical dimensionless effective exponents. -/
@[simp]
theorem gaussianEffectiveExponent_neg (u : ℝ) :
    gaussianEffectiveExponent (-u) = gaussianEffectiveExponent u := by
  simp [gaussianEffectiveExponent_def]

/-- For baseline loss `L₀ > 0`, slope standard deviation `σ_a ≠ 0`, and displacement `r ≠ 0`, the
effective exponent of the stationary Gaussian confident excess loss
`s ↦ L₀ * (gaussianConfidentLossRatio 0 σ_a s - 1)` equals `gaussianEffectiveExponent (σ_a * r)`. -/
theorem effectiveExponent_gaussian_eq {L₀ σ_a r : ℝ} (hL₀ : 0 < L₀) (hσ : σ_a ≠ 0)
    (hr : r ≠ 0) :
    effectiveExponent (fun s ↦ L₀ * (gaussianConfidentLossRatio 0 σ_a s - 1)) r =
      gaussianEffectiveExponent (σ_a * r) := by
  have hd :
      HasDerivAt (fun s ↦ L₀ * (gaussianConfidentLossRatio 0 σ_a s - 1))
        (L₀ * (σ_a ^ 2 * r * Real.exp ((σ_a * r) ^ 2 / 2))) r := by
    have h1 := ((hasDerivAt_gaussianConfidentLossRatio 0 σ_a r).sub_const 1).const_mul L₀
    have hval :
        L₀ * ((0 + σ_a ^ 2 * r) * Real.exp (0 * r + (σ_a * r) ^ 2 / 2)) =
          L₀ * (σ_a ^ 2 * r * Real.exp ((σ_a * r) ^ 2 / 2)) := by
      rw [zero_add, zero_mul, zero_add]
    rwa [hval] at h1
  rw [effectiveExponent_def, hd.deriv, gaussianExcessLossRatio_stationary,
    gaussianEffectiveExponent_def]
  have hu_pos : 0 < (σ_a * r) ^ 2 / 2 := by
    have hu : σ_a * r ≠ 0 := mul_ne_zero hσ hr
    positivity
  have hexp_ne : Real.exp ((σ_a * r) ^ 2 / 2) - 1 ≠ 0 :=
    sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hu_pos).ne'
  have hden1 : L₀ * (Real.exp ((σ_a * r) ^ 2 / 2) - 1) ≠ 0 := mul_ne_zero hL₀.ne' hexp_ne
  rw [div_eq_div_iff hden1 hexp_ne]
  ring

private lemma gaussianEffectiveExponent_sub_quadratic_bounds {u : ℝ} (hu₀ : u ≠ 0)
    (hu₁ : |u| ≤ 1) :
    0 ≤ gaussianEffectiveExponent u - (2 + u ^ 2 / 2) ∧
      gaussianEffectiveExponent u - (2 + u ^ 2 / 2) ≤ u ^ 4 / 8 := by
  set t : ℝ := u ^ 2 / 2
  have hu2_le : u ^ 2 ≤ 1 := by
    have h := sq_le_sq.mpr (by simpa using hu₁ : |u| ≤ |1|)
    simpa using h
  have ht_pos : 0 < t := by positivity
  have ht_le : t ≤ 1 := by
    change u ^ 2 / 2 ≤ 1
    linarith
  have hexp_sub_ge : t ≤ Real.exp t - 1 := by
    linarith [Real.add_one_le_exp t]
  have hexp_pos : 0 < Real.exp t - 1 := lt_of_lt_of_le ht_pos hexp_sub_ge
  have hexp_lo : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
    have hsum := Real.sum_le_exp_of_nonneg ht_pos.le 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  have hexp_hi : Real.exp t ≤ 1 + t + t ^ 2 / 2 + 2 * t ^ 3 / 9 := by
    have hbound := Real.exp_bound' ht_pos.le ht_le (n := 3) (by positivity)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hbound
    norm_num at hbound
    linarith
  have hident :
      gaussianEffectiveExponent u - (2 + u ^ 2 / 2) =
        ((t - 2) * Real.exp t + (t + 2)) / (Real.exp t - 1) := by
    rw [gaussianEffectiveExponent_def]
    have h2t : u ^ 2 = 2 * t := by simp only [t]; ring
    rw [h2t, show 2 * t / 2 = t by ring]
    field_simp [hexp_pos.ne']
    ring
  rw [hident]
  have h2mt_pos : 0 < 2 - t := by linarith
  have hnum_nonneg : 0 ≤ (t - 2) * Real.exp t + (t + 2) := by
    have hmul : (2 - t) * Real.exp t ≤ (2 - t) * (1 + t + t ^ 2 / 2 + 2 * t ^ 3 / 9) :=
      mul_le_mul_of_nonneg_left hexp_hi h2mt_pos.le
    have ht3 : 0 ≤ t ^ 3 := by positivity
    have ht4 : 0 ≤ t ^ 4 := by positivity
    nlinarith
  have hnum_le : (t - 2) * Real.exp t + (t + 2) ≤ t ^ 3 / 2 := by
    have hmul : (2 - t) * (1 + t + t ^ 2 / 2) ≤ (2 - t) * Real.exp t :=
      mul_le_mul_of_nonneg_left hexp_lo h2mt_pos.le
    nlinarith
  refine ⟨div_nonneg hnum_nonneg hexp_pos.le, ?_⟩
  calc
    ((t - 2) * Real.exp t + (t + 2)) / (Real.exp t - 1)
      ≤ (t ^ 3 / 2) / (Real.exp t - 1) :=
        div_le_div_of_nonneg_right hnum_le hexp_pos.le
    _ ≤ (t ^ 3 / 2) / t :=
        div_le_div_of_nonneg_left (by positivity) ht_pos hexp_sub_ge
    _ = u ^ 4 / 8 := by
        have ht_ne : t ≠ 0 := ht_pos.ne'
        field_simp [ht_ne]
        simp only [t]
        ring

/-- As `u → 0` through nonzero displacements (`𝓝[≠] 0`), `gaussianEffectiveExponent u` converges
to the quadratic core value `2`. -/
theorem gaussianEffectiveExponent_tendsto_two :
    Tendsto gaussianEffectiveExponent (𝓝[≠] 0) (𝓝 2) := by
  have hmem : {u : ℝ | |u| < 1} ∈ 𝓝 (0 : ℝ) := by
    simpa [Metric.ball, Real.dist_eq] using Metric.ball_mem_nhds (0 : ℝ) one_pos
  have hev : ∀ᶠ u in 𝓝[≠] (0 : ℝ),
      2 + u ^ 2 / 2 ≤ gaussianEffectiveExponent u ∧
        gaussianEffectiveExponent u ≤ 2 + u ^ 2 / 2 + u ^ 4 / 8 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hmem] with u hu₀ hu₁
    obtain ⟨hlo, hhi⟩ := gaussianEffectiveExponent_sub_quadratic_bounds hu₀ (le_of_lt hu₁)
    exact ⟨by linarith, by linarith⟩
  have hlo_tend : Tendsto (fun u : ℝ ↦ 2 + u ^ 2 / 2) (𝓝[≠] 0) (𝓝 2) := by
    have hc : Continuous (fun u : ℝ ↦ 2 + u ^ 2 / 2) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hhi_tend : Tendsto (fun u : ℝ ↦ 2 + u ^ 2 / 2 + u ^ 4 / 8) (𝓝[≠] 0) (𝓝 2) := by
    have hc : Continuous (fun u : ℝ ↦ 2 + u ^ 2 / 2 + u ^ 4 / 8) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hhi_tend
    (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)

/-- Small-displacement Taylor remainder of `gaussianEffectiveExponent`: on `𝓝[≠] 0`,
`gaussianEffectiveExponent u - (2 + u^2 / 2) = O(u^4)`. -/
theorem gaussianEffectiveExponent_taylor_isBigO :
    (fun u ↦ gaussianEffectiveExponent u - (2 + u ^ 2 / 2)) =O[𝓝[≠] 0] fun u ↦ u ^ 4 := by
  refine IsBigO.of_bound (1 / 8) ?_
  have hmem : {u : ℝ | |u| < 1} ∈ 𝓝 (0 : ℝ) := by
    simpa [Metric.ball, Real.dist_eq] using Metric.ball_mem_nhds (0 : ℝ) one_pos
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hmem] with u hu₀ hu₁
  obtain ⟨hlo, hhi⟩ := gaussianEffectiveExponent_sub_quadratic_bounds hu₀ (le_of_lt hu₁)
  have hu4 : 0 ≤ u ^ 4 := by positivity
  rw [Real.norm_of_nonneg hlo, Real.norm_of_nonneg hu4]
  linarith

private lemma strictMonoOn_gaussianEffectiveExponent :
    StrictMonoOn gaussianEffectiveExponent (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun t ↦ 2 * t * Real.exp t / (Real.exp t - 1)
  have hg_cont : ContinuousOn g (Set.Ioi 0) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · exact ((continuous_const.mul continuous_id).mul Real.continuous_exp).continuousOn
    · exact (Real.continuous_exp.sub continuous_const).continuousOn
    · intro t (ht : 0 < t)
      exact sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr ht).ne'
  have hg_mono : StrictMonoOn g (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hg_cont ?_
    intro t ht
    rw [interior_Ioi] at ht
    have ht_pos : 0 < t := ht
    have hexp_sub_pos : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht_pos)
    have hd_num : HasDerivAt (fun x : ℝ ↦ 2 * x * Real.exp x)
        ((2 + 2 * t) * Real.exp t) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul 2
      convert h1.mul (Real.hasDerivAt_exp t) using 1
      ring
    have hd_den : HasDerivAt (fun x : ℝ ↦ Real.exp x - 1) (Real.exp t) t :=
      (Real.hasDerivAt_exp t).sub_const 1
    have hd_g : HasDerivAt g
        (((2 + 2 * t) * Real.exp t * (Real.exp t - 1) - 2 * t * Real.exp t * Real.exp t) /
          (Real.exp t - 1) ^ 2) t := hd_num.div hd_den hexp_sub_pos.ne'
    rw [hd_g.deriv]
    have hnum_eq :
        (2 + 2 * t) * Real.exp t * (Real.exp t - 1) - 2 * t * Real.exp t * Real.exp t =
          2 * Real.exp t * (Real.exp t - 1 - t) := by ring
    rw [hnum_eq]
    have hexp_gt : 0 < Real.exp t - 1 - t := by
      linarith [Real.add_one_lt_exp ht_pos.ne']
    exact div_pos (mul_pos (mul_pos two_pos (Real.exp_pos t)) hexp_gt) (sq_pos_of_pos hexp_sub_pos)
  intro u₁ hu₁ u₂ hu₂ hlt
  have hu₁_pos : 0 < u₁ := hu₁
  have hu₂_pos : 0 < u₂ := hu₂
  have hsq : u₁ ^ 2 / 2 < u₂ ^ 2 / 2 := by nlinarith
  have heq : ∀ u : ℝ, gaussianEffectiveExponent u = g (u ^ 2 / 2) := by
    intro u
    simp only [gaussianEffectiveExponent_def, g]
    ring
  rw [heq u₁, heq u₂]
  exact hg_mono (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) hsq

private lemma gaussianEffectiveExponent_lt_at_963 :
    gaussianEffectiveExponent (963 / 1000) < 5 / 2 := by
  set t : ℝ := (963 / 1000 : ℝ) ^ 2 / 2
  have ht_val : t = 927369 / 2000000 := by norm_num [t]
  have ht_pos : 0 < t := by rw [ht_val]; norm_num
  have hexp_sub_pos : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht_pos)
  have hexp_lo :
      1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 ≤ Real.exp t := by
    have hsum := Real.sum_le_exp_of_nonneg ht_pos.le 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  have h5_sub_pos : 0 < 5 - 4 * t := by rw [ht_val]; norm_num
  have hstrict : 5 < (5 - 4 * t) * Real.exp t := by
    have hmul :
        (5 - 4 * t) * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120) ≤
          (5 - 4 * t) * Real.exp t :=
      mul_le_mul_of_nonneg_left hexp_lo h5_sub_pos.le
    have hrat :
        (5 : ℝ) < (5 - 4 * t) *
          (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120) := by
      rw [ht_val]; norm_num
    exact hrat.trans_le hmul
  rw [gaussianEffectiveExponent_def]
  have hu2 : (963 / 1000 : ℝ) ^ 2 = 2 * t := by simp only [t]; ring
  rw [hu2, show 2 * t / 2 = t by ring, div_lt_div_iff₀ hexp_sub_pos two_pos]
  linarith

private lemma gaussianEffectiveExponent_gt_at_965 :
    (5 / 2 : ℝ) < gaussianEffectiveExponent (965 / 1000) := by
  set t : ℝ := (965 / 1000 : ℝ) ^ 2 / 2
  have ht_val : t = 37249 / 80000 := by norm_num [t]
  have ht_pos : 0 < t := by rw [ht_val]; norm_num
  have ht_le : t ≤ 1 := by rw [ht_val]; norm_num
  have hexp_sub_pos : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht_pos)
  have hexp_hi :
      Real.exp t ≤
        1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + 7 * t ^ 6 / 4320 := by
    have hbound := Real.exp_bound' ht_pos.le ht_le (n := 6) (by positivity)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hbound
    norm_num at hbound
    linarith
  have h5_sub_pos : 0 < 5 - 4 * t := by rw [ht_val]; norm_num
  have hstrict : (5 - 4 * t) * Real.exp t < 5 := by
    have hmul :
        (5 - 4 * t) * Real.exp t ≤
          (5 - 4 * t) * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 +
            7 * t ^ 6 / 4320) :=
      mul_le_mul_of_nonneg_left hexp_hi h5_sub_pos.le
    have hrat :
        (5 - 4 * t) * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 +
          7 * t ^ 6 / 4320) < 5 := by
      rw [ht_val]; norm_num
    exact hmul.trans_lt hrat
  rw [gaussianEffectiveExponent_def]
  have hu2 : (965 / 1000 : ℝ) ^ 2 = 2 * t := by simp only [t]; ring
  rw [hu2, show 2 * t / 2 = t by ring, div_lt_div_iff₀ two_pos hexp_sub_pos]
  linarith

/-- Existence, uniqueness, and three-digit rational enclosure of the dimensionless quadratic-core
threshold `u_core > 0` solving `gaussianEffectiveExponent u_core = 5 / 2`, with
`963 / 1000 < u_core < 965 / 1000` (`u_core ≈ 0.964`). -/
theorem gaussianCoreThreshold_existsUnique :
    (∃! u : ℝ, 0 < u ∧ gaussianEffectiveExponent u = 5 / 2) ∧
      ∀ u : ℝ, 0 < u → gaussianEffectiveExponent u = 5 / 2 →
        963 / 1000 < u ∧ u < 965 / 1000 := by
  have hcont : ContinuousOn gaussianEffectiveExponent (Set.Icc (963 / 1000) (965 / 1000)) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · exact ((continuous_id.pow 2).mul
        (Real.continuous_exp.comp ((continuous_id.pow 2).div_const 2))).continuousOn
    · exact ((Real.continuous_exp.comp
        ((continuous_id.pow 2).div_const 2)).sub continuous_const).continuousOn
    · intro u hu
      have hu_pos : 0 < u ^ 2 / 2 := by
        have h963 : (963 / 1000 : ℝ) ≤ u := hu.1
        positivity
      exact sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hu_pos).ne'
  have hlt := gaussianEffectiveExponent_lt_at_963
  have hgt := gaussianEffectiveExponent_gt_at_965
  have hivt := intermediate_value_Icc (by norm_num : (963 / 1000 : ℝ) ≤ 965 / 1000) hcont
  obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := hivt ⟨hlt.le, hgt.le⟩
  have hu₀_pos : 0 < u₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 963 / 1000) hu₀_mem.1
  have huniq : ∀ u : ℝ, 0 < u ∧ gaussianEffectiveExponent u = 5 / 2 → u = u₀ := by
    rintro u ⟨hu_pos, hu_eq⟩
    rcases lt_trichotomy u u₀ with hlt' | rfl | hgt'
    · have := strictMonoOn_gaussianEffectiveExponent hu_pos hu₀_pos hlt'
      linarith
    · rfl
    · have := strictMonoOn_gaussianEffectiveExponent hu₀_pos hu_pos hgt'
      linarith
  have hbounds : 963 / 1000 < u₀ ∧ u₀ < 965 / 1000 := by
    refine ⟨lt_of_le_of_ne hu₀_mem.1 ?_, lt_of_le_of_ne hu₀_mem.2 ?_⟩
    · intro h; rw [← h] at hu₀_eq; linarith
    · intro h; rw [h] at hu₀_eq; linarith
  refine ⟨⟨u₀, ⟨hu₀_pos, hu₀_eq⟩, huniq⟩, ?_⟩
  intro u hu_pos hu_eq
  rw [huniq u ⟨hu_pos, hu_eq⟩]
  exact hbounds

/-- Inverse-standard-deviation quadratic-core scale: for baseline loss `L₀ > 0` and slope standard
deviation `σ_a > 0`, there is a unique positive displacement `s_core > 0` at which the stationary
Gaussian confident slice crosses `effectiveExponent = 5 / 2`, and it satisfies
`(963 / 1000) / σ_a < s_core < (965 / 1000) / σ_a`. -/
theorem gaussianCoreScale_existsUnique {L₀ σ_a : ℝ} (hL₀ : 0 < L₀) (hσ : 0 < σ_a) :
    let ΔL : ℝ → ℝ := fun s ↦ L₀ * (gaussianConfidentLossRatio 0 σ_a s - 1)
    (∃! s : ℝ, 0 < s ∧ effectiveExponent ΔL s = 5 / 2) ∧
      ∀ s : ℝ, 0 < s → effectiveExponent ΔL s = 5 / 2 →
        (963 / 1000) / σ_a < s ∧ s < (965 / 1000) / σ_a := by
  intro ΔL
  obtain ⟨⟨u₀, ⟨hu₀_pos, hu₀_eq⟩, hu₀_uniq⟩, hbounds⟩ := gaussianCoreThreshold_existsUnique
  refine ⟨⟨u₀ / σ_a, ⟨div_pos hu₀_pos hσ, ?_⟩, ?_⟩, ?_⟩
  · have hs_ne : u₀ / σ_a ≠ 0 := (div_pos hu₀_pos hσ).ne'
    rw [effectiveExponent_gaussian_eq hL₀ hσ.ne' hs_ne, mul_div_cancel₀ _ hσ.ne', hu₀_eq]
  · rintro s ⟨hs_pos, hs_eq⟩
    rw [effectiveExponent_gaussian_eq hL₀ hσ.ne' hs_pos.ne'] at hs_eq
    have hmul : σ_a * s = u₀ := hu₀_uniq (σ_a * s) ⟨mul_pos hσ hs_pos, hs_eq⟩
    exact (eq_div_iff hσ.ne').mpr (by linarith)
  · intro s hs_pos hs_eq
    rw [effectiveExponent_gaussian_eq hL₀ hσ.ne' hs_pos.ne'] at hs_eq
    obtain ⟨hb1, hb2⟩ := hbounds (σ_a * s) (mul_pos hσ hs_pos) hs_eq
    exact ⟨(div_lt_iff₀ hσ).mpr (by linarith), (lt_div_iff₀ hσ).mpr (by linarith)⟩

/-- Quadratic-core boundary scale `s_core(σ_a) = u_core / σ_a` (for `σ_a > 0`, and `0` otherwise)
determined by the unique positive threshold `u_core` solving `gaussianEffectiveExponent u_core =
5 / 2`. -/
noncomputable def gaussianCoreScale (σ_a : ℝ) : ℝ :=
  if 0 < σ_a then gaussianCoreThreshold_existsUnique.1.choose / σ_a else 0

/-- Definitional unfolding of `Papers.arxiv_2609_18314.gaussianCoreScale`. -/
theorem gaussianCoreScale_def (σ_a : ℝ) :
    gaussianCoreScale σ_a =
      if 0 < σ_a then gaussianCoreThreshold_existsUnique.1.choose / σ_a else 0 := by rfl

/-- **Quadratic-Core Scale of Confident Cross-Entropy under the Gaussian Slope Model**:
for baseline loss `L₀ > 0`, if the origin `s = 0` is a local minimum of the Gaussian confident
surrogate `s ↦ L₀ * gaussianConfidentLossRatio μ_a σ_a s` at `σ_a > 0`, then `μ_a = 0` and
`gaussianCoreScale σ_a` is the unique positive root solving `effectiveExponent = 5 / 2` with
`(963 / 1000) / σ_a < gaussianCoreScale σ_a < (965 / 1000) / σ_a`; moreover,
`gaussianCoreScale = O(1 / σ_a)` as `σ_a → ∞` and as `σ_a → 0⁺`. -/
theorem quadratic_core_scale_gaussian {L₀ μ_a : ℝ} (hL₀ : 0 < L₀) :
    (∀ {σ_a : ℝ}, 0 < σ_a →
      IsLocalMin (fun s ↦ L₀ * gaussianConfidentLossRatio μ_a σ_a s) 0 →
        μ_a = 0 ∧
          (∃! s_core : ℝ, 0 < s_core ∧
            effectiveExponent (fun s ↦ L₀ * (gaussianConfidentLossRatio μ_a σ_a s - 1)) s_core =
              5 / 2) ∧
          effectiveExponent (fun s ↦ L₀ * (gaussianConfidentLossRatio μ_a σ_a s - 1))
            (gaussianCoreScale σ_a) = 5 / 2 ∧
          (963 / 1000) / σ_a < gaussianCoreScale σ_a ∧
          gaussianCoreScale σ_a < (965 / 1000) / σ_a) ∧
      gaussianCoreScale =O[atTop] (fun σ_a ↦ 1 / σ_a) ∧
      gaussianCoreScale =O[𝓝[>] 0] (fun σ_a ↦ 1 / σ_a) := by
  let u₀ : ℝ := gaussianCoreThreshold_existsUnique.1.choose
  obtain ⟨⟨hu₀_pos, hu₀_eq⟩, hu₀_uniq⟩ := gaussianCoreThreshold_existsUnique.1.choose_spec
  obtain ⟨hb1, hb2⟩ := gaussianCoreThreshold_existsUnique.2 u₀ hu₀_pos hu₀_eq
  have hscale_pos : ∀ {σ_a : ℝ}, 0 < σ_a →
      ‖gaussianCoreScale σ_a‖ ≤ (965 / 1000) * ‖1 / σ_a‖ := by
    intro σ_a hσ
    simp only [gaussianCoreScale_def, hσ, ↓reduceIte]
    rw [Real.norm_of_nonneg (div_nonneg hu₀_pos.le hσ.le),
      Real.norm_of_nonneg (div_nonneg zero_le_one hσ.le)]
    calc u₀ / σ_a ≤ (965 / 1000) / σ_a := div_le_div_of_nonneg_right hb2.le hσ.le
      _ = (965 / 1000) * (1 / σ_a) := by ring
  refine ⟨fun {σ_a} hσ hmin ↦ ?_,
    IsBigO.of_bound (965 / 1000) ?_, IsBigO.of_bound (965 / 1000) ?_⟩
  · have hμ : μ_a = 0 := (isLocalMin_gaussianConfidentSlice_iff hL₀).mp hmin
    subst hμ
    obtain ⟨hexU, henc⟩ := gaussianCoreScale_existsUnique hL₀ hσ
    have hroot : effectiveExponent (fun s ↦ L₀ * (gaussianConfidentLossRatio 0 σ_a s - 1))
        (gaussianCoreScale σ_a) = 5 / 2 := by
      simp only [gaussianCoreScale_def, hσ, ↓reduceIte]
      have hs_ne : u₀ / σ_a ≠ 0 := (div_pos hu₀_pos hσ).ne'
      rw [effectiveExponent_gaussian_eq hL₀ hσ.ne' hs_ne, mul_div_cancel₀ _ hσ.ne', hu₀_eq]
    have hs_pos : 0 < gaussianCoreScale σ_a := by
      simp only [gaussianCoreScale_def, hσ, ↓reduceIte]; exact div_pos hu₀_pos hσ
    obtain ⟨hlo, hhi⟩ := henc (gaussianCoreScale σ_a) hs_pos hroot
    exact ⟨rfl, hexU, hroot, hlo, hhi⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ_a hσ
    exact hscale_pos hσ
  · filter_upwards [self_mem_nhdsWithin] with σ_a (hσ : 0 < σ_a)
    exact hscale_pos hσ

end Papers.arxiv_2609_18314
