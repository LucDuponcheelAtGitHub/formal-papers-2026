module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Khamzin, Mikhail Lifshits,
   "Estimates of $mm$-entropy of a stable Lévy process", arXiv:2605.28204v1,
   https://arxiv.org/abs/2605.28204. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.FiniteVariationStable

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Core Definitions for $mm$-Entropy of a Finite-Variation $\alpha$-Stable Lévy Process

Shared problem definitions, canonical Skorokhod-space laws, jump-band decompositions, and basic
measurability/scaling/tail-intensity APIs for Khamzin–Lifshits (`arXiv:2605.28204`), stated on
`ProbabilityTheory.SkorokhodD01`, `ProbabilityTheory.fvPrmD01`, and `ProbabilityTheory.fvStableLaw`.

## Main declarations

- `Papers.arxiv_2605_28204.tailIntensity`:
  expected jump-count tail intensity $G(r) = \frac{d_1 + d_2}{\alpha} r^{-\alpha}$.
- `Papers.arxiv_2605_28204.stableLevyD01`, `Papers.arxiv_2605_28204.stableLevyLaw`:
  the $\alpha$-stable Lévy process on $[0, 1]$ with drift $a$ and its Borel law on
  `SkorokhodD01`.
- `Papers.arxiv_2605_28204.largeJumpD01`, `Papers.arxiv_2605_28204.smallJumpD01`,
  `Papers.arxiv_2605_28204.stableLevyD01_eq_add_split`,
  `Papers.arxiv_2605_28204.indepFun_largeJumpD01_smallJumpD01`:
  decomposition $X = X^\varepsilon + X_\varepsilon$ into drift plus large jumps
  ($|u| > \varepsilon$) and driftless small jumps ($|u| \le \varepsilon$), with independence under
  `fvStableLaw`.
- `Papers.arxiv_2605_28204.unifDistD01`:
  uniform distance $\sup_{t \in [0, 1]} |f(t) - g(t)|$ on `SkorokhodD01` and its Borel
  measurability.

## Source correspondence

In `mm_stable_J0C_260626.tex`:
- Section 1.2 (Eq. (1)): `stableLevyD01`, `stableLevyLaw`.
- Section 2 (Eq. (4)): `tailIntensity`, `hasLaw_jumpCountGt_stableLevyLaw`.
- Section 3 (Eq. (12)): `largeJumpD01`, `smallJumpD01`, `stableLevyD01_eq_add_split`,
  `indepFun_largeJumpD01_smallJumpD01`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2605_28204

section TailIntensity

/-- Expected number of jumps of absolute value exceeding `r` on `[0, 1]` under the two-sided
$\alpha$-stable Lévy measure with weights `d₁, d₂`:
`G(r) = (d₁ + d₂) / α * r ^ (-α)`. -/
def tailIntensity (α d₁ d₂ r : ℝ) : ℝ :=
  (d₁ + d₂) / α * r ^ (-α)

/-- Definitional unfolding of `tailIntensity`. -/
theorem tailIntensity_def (α d₁ d₂ r : ℝ) :
    tailIntensity α d₁ d₂ r = (d₁ + d₂) / α * r ^ (-α) := by rfl

/-- Factorization `G(r) = G(1) * r ^ (-α)` for `r > 0`. -/
theorem tailIntensity_eq_one_mul (α d₁ d₂ r : ℝ) :
    tailIntensity α d₁ d₂ r = tailIntensity α d₁ d₂ 1 * r ^ (-α) := by
  simp [tailIntensity_def]

/-- Nonnegativity of `tailIntensity α d₁ d₂ r` for `0 < α`, `0 ≤ d₁`, `0 ≤ d₂`, and `0 ≤ r`. -/
theorem tailIntensity_nonneg {α d₁ d₂ r : ℝ} (hα : 0 < α) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hr : 0 ≤ r) : 0 ≤ tailIntensity α d₁ d₂ r := by
  rw [tailIntensity_def]
  exact mul_nonneg (div_nonneg (add_nonneg hd₁ hd₂) hα.le) (Real.rpow_nonneg hr _)

/-- Strict positivity of `tailIntensity α d₁ d₂ r` when `0 < α`, `0 < d₁ + d₂`, and `0 < r`. -/
theorem tailIntensity_pos {α d₁ d₂ r : ℝ} (hα : 0 < α) (hsum : 0 < d₁ + d₂) (hr : 0 < r) :
    0 < tailIntensity α d₁ d₂ r := by
  rw [tailIntensity_def]
  exact mul_pos (div_pos hsum hα) (Real.rpow_pos_of_pos hr _)

/-- Antitone monotonicity of `tailIntensity α d₁ d₂` on `(0, ∞)`. -/
theorem tailIntensity_antitone {α d₁ d₂ r₁ r₂ : ℝ} (hα : 0 < α) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) :
    tailIntensity α d₁ d₂ r₂ ≤ tailIntensity α d₁ d₂ r₁ := by
  rw [tailIntensity_def, tailIntensity_def]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (add_nonneg hd₁ hd₂) hα.le)
  exact Real.rpow_le_rpow_of_nonpos hr₁ hr (by linarith)

/-- Divergence `G(r) → +∞` as `r → 0+` when `0 < α` and `0 < d₁ + d₂`. -/
theorem tendsto_tailIntensity_nhdsGT_zero {α d₁ d₂ : ℝ} (hα : 0 < α) (hsum : 0 < d₁ + d₂) :
    Tendsto (tailIntensity α d₁ d₂) (𝓝[>] 0) atTop := by
  have hc : 0 < (d₁ + d₂) / α := div_pos hsum hα
  have hrpow : Tendsto (fun r : ℝ ↦ r ^ (-α)) (𝓝[>] 0) atTop := by
    have hcont : Continuous (fun r : ℝ ↦ r ^ α) := Real.continuous_rpow_const hα.le
    have h0 : Tendsto (fun r : ℝ ↦ r ^ α) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(hcont.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans_eq
            (congrArg 𝓝 (Real.zero_rpow hα.ne')),
          eventually_nhdsWithin_of_forall fun _ hx ↦ Real.rpow_pos_of_pos hx α⟩
    refine (tendsto_inv_nhdsGT_zero.comp h0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact (Real.rpow_neg hr.le α).symm
  rw [show tailIntensity α d₁ d₂ = fun r ↦ (d₁ + d₂) / α * r ^ (-α) from
    funext (tailIntensity_def α d₁ d₂)]
  exact Tendsto.const_mul_atTop hc hrpow

/-- Decay `G(r) → 0` as `r → +∞` when `0 < α`. -/
theorem tendsto_tailIntensity_atTop {α d₁ d₂ : ℝ} (hα : 0 < α) :
    Tendsto (tailIntensity α d₁ d₂) atTop (𝓝 0) := by
  have hrpow : Tendsto (fun r : ℝ ↦ r ^ (-α)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hα
  rw [show tailIntensity α d₁ d₂ = fun r ↦ (d₁ + d₂) / α * r ^ (-α) from
    funext (tailIntensity_def α d₁ d₂)]
  simpa only [mul_zero] using hrpow.const_mul ((d₁ + d₂) / α)

/-- Exact identity connecting `twoSidedStableLevyMeasure α d₁ d₂ {u | r < |u|}` with
`ENNReal.ofReal (tailIntensity α d₁ d₂ r)`. -/
theorem twoSidedStableLevyMeasure_abs_gt_eq_tailIntensity {α d₁ d₂ r : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hr : 0 < r) :
    twoSidedStableLevyMeasure α d₁ d₂ {u : ℝ | r < |u|} =
      ENNReal.ofReal (tailIntensity α d₁ d₂ r) := by
  rw [tailIntensity_def]
  exact twoSidedStableLevyMeasure_abs_gt hα0 hα2 hd₁ hd₂ hr

/-- Exact real value of `twoSidedStableLevyMeasure α d₁ d₂ {u | r < |u|}`. -/
theorem twoSidedStableLevyMeasure_abs_gt_toReal {α d₁ d₂ r : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hr : 0 < r) :
    (twoSidedStableLevyMeasure α d₁ d₂ {u : ℝ | r < |u|}).toReal = tailIntensity α d₁ d₂ r := by
  rw [twoSidedStableLevyMeasure_abs_gt_eq_tailIntensity hα0 hα2 hd₁ hd₂ hr]
  exact ENNReal.toReal_ofReal (tailIntensity_nonneg hα0 hd₁ hd₂ hr.le)

end TailIntensity

section StableProcess

/-- Sample path in `SkorokhodD01` of the $\alpha$-stable Lévy process with linear drift `a` on
`[0, 1]`, realized as `ProbabilityTheory.fvPrmD01 a Set.univ`. -/
def stableLevyD01 (a : ℝ) (ω : Measure (ℝ × ℝ)) : SkorokhodD01 :=
  fvPrmD01 a Set.univ ω

/-- Definitional unfolding of `stableLevyD01`. -/
theorem stableLevyD01_def (a : ℝ) (ω : Measure (ℝ × ℝ)) :
    stableLevyD01 a ω = fvPrmD01 a Set.univ ω := by rfl

/-- Pointwise evaluation of `stableLevyD01`. -/
@[simp]
theorem stableLevyD01_apply (a : ℝ) (ω : Measure (ℝ × ℝ)) (t : I) :
    stableLevyD01 a ω t = fvPrmProcess a Set.univ (t : ℝ) ω := by rfl

/-- Measurability of `stableLevyD01 a` into `SkorokhodD01`. -/
@[fun_prop]
theorem measurable_stableLevyD01 (a : ℝ) : Measurable (stableLevyD01 a) := by
  rw [show stableLevyD01 a = fvPrmD01 a Set.univ from funext (stableLevyD01_def a)]
  exact measurable_fvPrmD01 a Set.univ

/-- The distribution `ℙ` on `SkorokhodD01` of the $\alpha$-stable Lévy process with parameters
`(α, d₁, d₂)` and linear drift `a`. -/
def stableLevyLaw (α d₁ d₂ a : ℝ) : Measure SkorokhodD01 :=
  (fvStableLaw α d₁ d₂).map (stableLevyD01 a)

/-- Definitional unfolding of `stableLevyLaw`. -/
theorem stableLevyLaw_def (α d₁ d₂ a : ℝ) :
    stableLevyLaw α d₁ d₂ a = (fvStableLaw α d₁ d₂).map (stableLevyD01 a) := by rfl

/-- `stableLevyLaw α d₁ d₂ a` is a probability measure on `SkorokhodD01`. -/
instance instIsProbabilityMeasureStableLevyLaw (α d₁ d₂ a : ℝ) :
    IsProbabilityMeasure (stableLevyLaw α d₁ d₂ a) := by
  rw [stableLevyLaw_def,
    Measure.isProbabilityMeasure_map_iff (measurable_stableLevyD01 a).aemeasurable]
  infer_instance

/-- Evaluation of `stableLevyLaw α d₁ d₂ a` on a measurable subset of `SkorokhodD01`. -/
theorem stableLevyLaw_apply (α d₁ d₂ a : ℝ) {s : Set SkorokhodD01} (hs : MeasurableSet s) :
    stableLevyLaw α d₁ d₂ a s = fvStableLaw α d₁ d₂ (stableLevyD01 a ⁻¹' s) := by
  rw [stableLevyLaw_def, Measure.map_apply (measurable_stableLevyD01 a) hs]

/-- Real-valued probability under `stableLevyLaw α d₁ d₂ a` of a measurable subset of
`SkorokhodD01`. -/
theorem stableLevyLaw_real_apply (α d₁ d₂ a : ℝ) {s : Set SkorokhodD01} (hs : MeasurableSet s) :
    (stableLevyLaw α d₁ d₂ a).real s = (fvStableLaw α d₁ d₂).real (stableLevyD01 a ⁻¹' s) := by
  simp [Measure.real, stableLevyLaw_apply α d₁ d₂ a hs]

/-- Under `stableLevyLaw α d₁ d₂ a`, the count of jumps of magnitude strictly greater than `r > 0`
has a Poisson distribution with mean `tailIntensity α d₁ d₂ r`. -/
theorem hasLaw_jumpCountGt_stableLevyLaw {α d₁ d₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    HasLaw (fun x : SkorokhodD01 ↦ x.jumpCountGt r)
      (poissonMeasure (Real.toNNReal (tailIntensity α d₁ d₂ r)))
      (stableLevyLaw α d₁ d₂ a) := by
  have hbase : HasLaw (fun ω : Measure (ℝ × ℝ) ↦ (stableLevyD01 a ω).jumpCountGt r)
      (poissonMeasure (Real.toNNReal (tailIntensity α d₁ d₂ r))) (fvStableLaw α d₁ d₂) := by
    simp only [stableLevyD01_def, tailIntensity_def]
    exact hasLaw_jumpCountGt_fvStableLaw hα0 hα1 hd₁ hd₂ a MeasurableSet.univ hr (subset_univ _)
  have hmeas : Measurable (fun x : SkorokhodD01 ↦ x.jumpCountGt r) :=
    SkorokhodD01.measurable_jumpCountGt hr
  exact ⟨hmeas.aemeasurable, by
    rw [stableLevyLaw_def, Measure.map_map hmeas (measurable_stableLevyD01 a)]
    exact hbase.map_eq⟩

/-- Cast-to-`ℝ` Poisson law for `x ↦ (x.jumpCountGt r : ℝ)` under `stableLevyLaw α d₁ d₂ a`. -/
theorem hasLaw_natCast_jumpCountGt_stableLevyLaw {α d₁ d₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    HasLaw (fun x : SkorokhodD01 ↦ (x.jumpCountGt r : ℝ))
      ((poissonMeasure (Real.toNNReal (tailIntensity α d₁ d₂ r))).map (Nat.cast : ℕ → ℝ))
      (stableLevyLaw α d₁ d₂ a) :=
  HasLaw.comp ⟨measurable_from_top.aemeasurable, rfl⟩
    (hasLaw_jumpCountGt_stableLevyLaw hα0 hα1 hd₁ hd₂ a hr)

end StableProcess

section JumpSplitting

/-- Large-jump component $X^\varepsilon$ with drift `a` and jumps satisfying `|u| > ε`. -/
def largeJumpD01 (a ε : ℝ) (ω : Measure (ℝ × ℝ)) : SkorokhodD01 :=
  fvPrmD01 a {u : ℝ | ε < |u|} ω

/-- Definitional unfolding of `largeJumpD01`. -/
theorem largeJumpD01_def (a ε : ℝ) (ω : Measure (ℝ × ℝ)) :
    largeJumpD01 a ε ω = fvPrmD01 a {u : ℝ | ε < |u|} ω := by rfl

/-- Pointwise evaluation of `largeJumpD01`. -/
@[simp]
theorem largeJumpD01_apply (a ε : ℝ) (ω : Measure (ℝ × ℝ)) (t : I) :
    largeJumpD01 a ε ω t = fvPrmProcess a {u : ℝ | ε < |u|} (t : ℝ) ω := by rfl

/-- Measurability of `largeJumpD01 a ε` into `SkorokhodD01`. -/
@[fun_prop]
theorem measurable_largeJumpD01 (a ε : ℝ) : Measurable (largeJumpD01 a ε) := by
  rw [show largeJumpD01 a ε = fvPrmD01 a {u : ℝ | ε < |u|} from funext (largeJumpD01_def a ε)]
  exact measurable_fvPrmD01 a {u : ℝ | ε < |u|}

/-- Driftless small-jump component $X_\varepsilon$ retaining jumps satisfying `|u| ≤ ε`. -/
def smallJumpD01 (ε : ℝ) (ω : Measure (ℝ × ℝ)) : SkorokhodD01 :=
  fvPrmD01 0 {u : ℝ | |u| ≤ ε} ω

/-- Definitional unfolding of `smallJumpD01`. -/
theorem smallJumpD01_def (ε : ℝ) (ω : Measure (ℝ × ℝ)) :
    smallJumpD01 ε ω = fvPrmD01 0 {u : ℝ | |u| ≤ ε} ω := by rfl

/-- Pointwise evaluation of `smallJumpD01`. -/
@[simp]
theorem smallJumpD01_apply (ε : ℝ) (ω : Measure (ℝ × ℝ)) (t : I) :
    smallJumpD01 ε ω t = fvPrmProcess 0 {u : ℝ | |u| ≤ ε} (t : ℝ) ω := by rfl

/-- Measurability of `smallJumpD01 ε` into `SkorokhodD01`. -/
@[fun_prop]
theorem measurable_smallJumpD01 (ε : ℝ) : Measurable (smallJumpD01 ε) := by
  rw [show smallJumpD01 ε = fvPrmD01 0 {u : ℝ | |u| ≤ ε} from funext (smallJumpD01_def ε)]
  exact measurable_fvPrmD01 0 {u : ℝ | |u| ≤ ε}

/-- Pathwise decomposition $X = X^\varepsilon + X_\varepsilon$ in `SkorokhodD01`. -/
theorem stableLevyD01_eq_add_split (a ε : ℝ) (ω : Measure (ℝ × ℝ)) :
    stableLevyD01 a ω = largeJumpD01 a ε ω + smallJumpD01 ε ω := by
  have hS : MeasurableSet {u : ℝ | ε < |u|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hcompl : {u : ℝ | ε < |u|}ᶜ = {u : ℝ | |u| ≤ ε} := by
    ext u
    simp
  rw [stableLevyD01_def, largeJumpD01_def, smallJumpD01_def, ← hcompl]
  exact fvPrmD01_eq_add_split a hS ω

/-- Independence of the large-jump component `largeJumpD01 a ε` and small-jump component
`smallJumpD01 ε` under `fvStableLaw α d₁ d₂`. -/
theorem indepFun_largeJumpD01_smallJumpD01 {α d₁ d₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (a ε : ℝ) :
    IndepFun (largeJumpD01 a ε) (smallJumpD01 ε) (fvStableLaw α d₁ d₂) := by
  have hfv := isFiniteVariationLevyMeasure_twoSidedStableLevyMeasure hα0 hα1 hd₁ hd₂
  have hS₁ : MeasurableSet {u : ℝ | ε < |u|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hS₂ : MeasurableSet {u : ℝ | |u| ≤ ε} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hdisj : Disjoint {u : ℝ | ε < |u|} {u : ℝ | |u| ≤ ε} :=
    disjoint_left.mpr fun u hu1 hu2 ↦ not_le_of_gt (show ε < |u| from hu1) (show |u| ≤ ε from hu2)
  rw [show largeJumpD01 a ε = fvPrmD01 a {u : ℝ | ε < |u|} from funext (largeJumpD01_def a ε),
    show smallJumpD01 ε = fvPrmD01 0 {u : ℝ | |u| ≤ ε} from funext (smallJumpD01_def ε),
    fvStableLaw_def]
  exact indepFun_fvPrmD01_of_disjoint hfv a 0 hS₁ hS₂ hdisj

/-- Under `fvStableLaw α d₁ d₂`, the jump count `(largeJumpD01 a ε ω).jumpCountGt r` for `r ≥ ε`
has a Poisson distribution with mean `tailIntensity α d₁ d₂ r`. -/
theorem hasLaw_jumpCountGt_largeJumpD01 {α d₁ d₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (a : ℝ) {ε r : ℝ} (hr : 0 < r) (hεr : ε ≤ r) :
    HasLaw (fun ω : Measure (ℝ × ℝ) ↦ (largeJumpD01 a ε ω).jumpCountGt r)
      (poissonMeasure (Real.toNNReal (tailIntensity α d₁ d₂ r))) (fvStableLaw α d₁ d₂) := by
  have hS : MeasurableSet {u : ℝ | ε < |u|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hsub : {u : ℝ | r < |u|} ⊆ {u : ℝ | ε < |u|} := fun _ hu ↦ lt_of_le_of_lt hεr hu
  simp only [largeJumpD01_def, tailIntensity_def]
  exact hasLaw_jumpCountGt_fvStableLaw hα0 hα1 hd₁ hd₂ a hS hr hsub

/-- Cast-to-`ℝ` Poisson law for `(largeJumpD01 a ε ω).jumpCountGt r` when `r ≥ ε`. -/
theorem hasLaw_natCast_jumpCountGt_largeJumpD01 {α d₁ d₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (a : ℝ) {ε r : ℝ} (hr : 0 < r) (hεr : ε ≤ r) :
    HasLaw (fun ω : Measure (ℝ × ℝ) ↦ ((largeJumpD01 a ε ω).jumpCountGt r : ℝ))
      ((poissonMeasure (Real.toNNReal (tailIntensity α d₁ d₂ r))).map (Nat.cast : ℕ → ℝ))
      (fvStableLaw α d₁ d₂) :=
  HasLaw.comp ⟨measurable_from_top.aemeasurable, rfl⟩
    (hasLaw_jumpCountGt_largeJumpD01 hα0 hα1 hd₁ hd₂ a hr hεr)

/-- Exact $1/\alpha$-self-similarity of the small-jump process `smallJumpD01 ε` under
`fvStableLaw α d₁ d₂`. -/
theorem identDistrib_smallJumpD01_scaling {α d₁ d₂ ε : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hε : 0 < ε) :
    IdentDistrib (smallJumpD01 ε)
      (fun ω : Measure (ℝ × ℝ) ↦
        ε • fvPrmRescaledD01 (ε ^ (-α)) (Real.rpow_nonneg hε.le _) 0 {u : ℝ | |u| ≤ 1} ω)
      (fvStableLaw α d₁ d₂) (fvStableLaw α d₁ d₂) := by
  rw [show smallJumpD01 ε = fvPrmD01 0 {u : ℝ | |u| ≤ ε} from funext (smallJumpD01_def ε)]
  exact identDistrib_fvPrmD01_small_scaling hα0 hα2 hd₁ hd₂ hε

end JumpSplitting

section UniformDistance

/-- Uniform supremum distance `⨆ t : I, |f t - g t|` between two càdlàg paths in
`SkorokhodD01`. -/
def unifDistD01 (f g : SkorokhodD01) : ℝ :=
  ⨆ t : I, |f t - g t|

/-- Definitional unfolding of `unifDistD01`. -/
theorem unifDistD01_def (f g : SkorokhodD01) :
    unifDistD01 f g = ⨆ t : I, |f t - g t| := by rfl

/-- Nonnegativity of `unifDistD01`. -/
theorem unifDistD01_nonneg (f g : SkorokhodD01) : 0 ≤ unifDistD01 f g := by
  rw [unifDistD01_def]
  exact SkorokhodD01.iSup_abs_sub_nonneg f g

/-- Pointwise bound `|f t - g t| ≤ unifDistD01 f g`. -/
theorem abs_sub_le_unifDistD01 (f g : SkorokhodD01) (t : I) :
    |f t - g t| ≤ unifDistD01 f g := by
  rw [unifDistD01_def]
  exact SkorokhodD01.abs_sub_le_iSup_abs_sub f g t

/-- Upper bound `unifDistD01 f g ≤ C` from a uniform pointwise bound. -/
theorem unifDistD01_le {f g : SkorokhodD01} {C : ℝ}
    (h : ∀ t : I, |f t - g t| ≤ C) : unifDistD01 f g ≤ C := by
  rw [unifDistD01_def]
  exact ciSup_le h

/-- Characterization `unifDistD01 f g ≤ C ↔ ∀ t : I, |f t - g t| ≤ C`. -/
theorem unifDistD01_le_iff (f g : SkorokhodD01) (C : ℝ) :
    unifDistD01 f g ≤ C ↔ ∀ t : I, |f t - g t| ≤ C :=
  ⟨fun h t ↦ (abs_sub_le_unifDistD01 f g t).trans h, unifDistD01_le⟩

/-- Symmetry of `unifDistD01`. -/
theorem unifDistD01_comm (f g : SkorokhodD01) : unifDistD01 f g = unifDistD01 g f := by
  simp only [unifDistD01_def, abs_sub_comm]

private lemma forall_abs_sub_le_of_rat {f g : SkorokhodD01} {C : ℝ}
    (h1 : |f 1 - g 1| ≤ C)
    (hrat : ∀ q : {q : ℚ // (q : ℝ) ∈ I}, |f ⟨q.1, q.2⟩ - g ⟨q.1, q.2⟩| ≤ C) :
    ∀ t : I, |f t - g t| ≤ C := by
  intro t
  rcases eq_or_lt_of_le (unitInterval.le_one' (t := t)) with rfl | ht1
  · exact h1
  · have hfg_cad : IsCadlagOnIcc (fun s : I ↦ f s - g s) := f.isCadlag.sub g.isCadlag
    have hcont : Tendsto (fun s : I ↦ |f s - g s|) (𝓝[>] t) (𝓝 |f t - g t|) :=
      continuous_abs.continuousAt.tendsto.comp (hfg_cad.tendsto_nhdsGT ht1)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases Metric.tendsto_nhdsWithin_nhds.mp hcont ε hε with ⟨δ, hδ, hball⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (show (t : ℝ) < 1 from ht1)
      (lt_add_of_pos_right (t : ℝ) hδ))
    have hqI : (q : ℝ) ∈ I := ⟨t.2.1.trans hq1.le, (hq2.trans_le (min_le_left _ _)).le⟩
    let qI : I := ⟨(q : ℝ), hqI⟩
    have htq : t < qI := hq1
    have hd : dist qI t < δ := by
      change |(q : ℝ) - (t : ℝ)| < δ
      rw [abs_of_pos (sub_pos.mpr hq1)]
      exact sub_lt_iff_lt_add'.mpr (hq2.trans_le (min_le_right _ _))
    have hnear := hball htq hd
    rw [Real.dist_eq, abs_lt] at hnear
    have hq_le := hrat ⟨q, hqI⟩
    linarith

/-- Borel measurability of `f ↦ unifDistD01 f y` on `SkorokhodD01`. -/
@[fun_prop]
theorem measurable_unifDistD01_left (y : SkorokhodD01) :
    Measurable (fun f : SkorokhodD01 ↦ unifDistD01 f y) := by
  refine measurable_of_Iic fun C ↦ ?_
  change MeasurableSet {f : SkorokhodD01 | unifDistD01 f y ≤ C}
  by_cases hC : 0 ≤ C
  · have hset : {f : SkorokhodD01 | unifDistD01 f y ≤ C} =
        {f : SkorokhodD01 | |f 1 - y 1| ≤ C} ∩
          ⋂ q : {q : ℚ // (q : ℝ) ∈ I},
            {f : SkorokhodD01 | |f ⟨q.1, q.2⟩ - y ⟨q.1, q.2⟩| ≤ C} := by
      ext f
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
      constructor
      · intro h
        rw [unifDistD01_le_iff] at h
        exact ⟨h 1, fun q ↦ h ⟨q.1, q.2⟩⟩
      · rintro ⟨h1, hq⟩
        exact (unifDistD01_le_iff f y C).mpr (forall_abs_sub_le_of_rat h1 hq)
    rw [hset]
    refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun q ↦ ?_)
    · exact measurableSet_le
        (continuous_abs.measurable.comp ((SkorokhodD01.measurable_eval 1).sub measurable_const))
        measurable_const
    · exact measurableSet_le
        (continuous_abs.measurable.comp
          ((SkorokhodD01.measurable_eval ⟨q.1, q.2⟩).sub measurable_const))
        measurable_const
  · have hemp : {f : SkorokhodD01 | unifDistD01 f y ≤ C} = ∅ := by
      ext f
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h
      exact hC ((unifDistD01_nonneg f y).trans h)
    rw [hemp]
    exact MeasurableSet.empty

end UniformDistance

end Papers.arxiv_2605_28204
