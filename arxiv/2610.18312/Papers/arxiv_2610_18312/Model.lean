module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Leproult, Maria Eulália Vares,
   "Critical oriented percolation enhanced along random supercritical horizontal lines",
   arXiv:2610.18312, https://arxiv.org/abs/2610.18312. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.OrientedPercolation.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Order.Int.ConditionallyCompleteOrder

import PaperLib.Probability.Percolation.CorrelationInequality
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProductMeasure

/-!
# Layered Oriented Site Percolation Model, Simultaneous Coupling, and Quenched Zero–One Law

Foundational model definitions, simultaneous uniform coupling, horizontal lines, reachable sets,
and edge definitions, formalized in Lean with standard axioms, for the Kesten–Sidoravicius–Vares
oriented site percolation model in a random layered horizontal environment on
$\widetilde{\mathbb{Z}}^2_+ = \{(x, n) \in \mathbb{Z} \times \mathbb{N} \mid x + n \text{ even}\}$:

1. **Random environment, simultaneous uniform coupling, and quenched zero–one law**:
   - Environment configurations `EnvConfig` with i.i.d. $\mathrm{Ber}(\delta)$ law `envMeasure`,
     height-dependent opening profile `lineProb`, and quenched Bernoulli site law `quenchedMeasure`;
   - Simultaneous uniform probability space `CouplingSpace` with product measure `couplingMeasure`,
     thresholded occupation configurations `coupledConfig` and `critConfig`, pushforward marginal
     identifications, pointwise sandwich domination, and annealed percolation probability
     `percolationTheta`;
   - Quenched Kolmogorov zero–one law showing that positive annealed percolation probability implies
     strictly positive quenched survival probability for almost every environment.
2. **Horizontal lines, reachable sets, semigroup property, and right/left edges**:
   - Parity-matched horizontal line coordinates `lineCoords` and half-lines `halfLineNeg`,
     `halfLinePos`, `halfLineLe`;
   - Reachable coordinate sets `reachSet` and `reachSetFromZero`, satisfying the path-concatenation
     semigroup identity;
   - Extended-real edges `rightEdgeEReal`, `leftEdgeEReal`, `maxReachEReal` and guarded integer
     versions `maxReachInt`, `rightEdgeInt`, `leftEdgeInt`, together with deterministic parity,
     cone bounds, spatial reflection duality, and space-time shift equivariance.

## Main declarations

- `Papers.arxiv_2610_18312.EnvConfig`, `Papers.arxiv_2610_18312.envMeasure`,
  `Papers.arxiv_2610_18312.lineProb`, `Papers.arxiv_2610_18312.quenchedMeasure`,
  `Papers.arxiv_2610_18312.CouplingSpace`, `Papers.arxiv_2610_18312.couplingMeasure`,
  `Papers.arxiv_2610_18312.coupledConfig`, `Papers.arxiv_2610_18312.critConfig`,
  `Papers.arxiv_2610_18312.percolationTheta`,
  `Papers.arxiv_2610_18312.ae_quenched_infinite_pos_of_percolationTheta_pos`.
- `Papers.arxiv_2610_18312.lineCoords`, `Papers.arxiv_2610_18312.halfLineNeg`,
  `Papers.arxiv_2610_18312.halfLinePos`, `Papers.arxiv_2610_18312.halfLineLe`,
  `Papers.arxiv_2610_18312.reachSet`, `Papers.arxiv_2610_18312.reachSetFromZero`,
  `Papers.arxiv_2610_18312.reachSet_comp`, `Papers.arxiv_2610_18312.rightEdgeEReal`,
  `Papers.arxiv_2610_18312.leftEdgeEReal`, `Papers.arxiv_2610_18312.maxReachInt`,
  `Papers.arxiv_2610_18312.rightEdgeInt`, `Papers.arxiv_2610_18312.leftEdgeInt`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.18312`):
- Section 1, Equations (2)–(3), Remark 1.2:
  `EnvConfig`, `envMeasure`, `lineProb`, `quenchedMeasure`, `CouplingSpace`, `uniformSiteMeasure`,
  `uniformAuxMeasure`, `couplingMeasure`, `coupledConfig`, `critConfig`,
  `map_coupledConfig_uniformSiteMeasure`, `map_critConfig_uniformSiteMeasure`,
  `critConfig_le_coupledConfig`, `percolationTheta`, `percolationTheta_eq_integral_quenched`,
  `ae_quenched_infinite_pos_of_percolationTheta_pos`.
- Section 2, Equation (4) (lines 222–261):
  `lineCoords`, `halfLineNeg`, `halfLinePos`, `halfLineLe`, `reachSet`, `reachSetFromZero`,
  `reachSet_comp`, `rightEdgeEReal`, `leftEdgeEReal`, `maxReachInt`, `rightEdgeInt`, `leftEdgeInt`,
  `leftEdgeEReal_reflectEvenSite`, `maxReachInt_sub_eq_rightEdgeInt_shift`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_18312

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology unitInterval

/-! ### Section 1: Environment, Simultaneous Coupling, and Quenched Zero–One Law -/

section ModelAndCoupling

/-- Environment sequence $\xi : \mathbb{N} \to \mathrm{Bool}$, where `true` ($\xi_i = 1$) marks a
bad horizontal line $H_i$ and `false` ($\xi_i = 0$) marks a good horizontal line $H_i$. -/
abbrev EnvConfig : Type := ℕ → Bool

/-- Product Bernoulli law $\bigotimes_{i \in \mathbb{N}} \mathrm{Ber}(\delta)$ on `EnvConfig`
assigning probability $\delta$ to bad lines (`true`) and $1 - \delta$ to good lines (`false`). -/
noncomputable def envMeasure (δ : unitInterval) : Measure EnvConfig :=
  bernoulliHomMeasure ℕ δ

/-- Definitional expansion of `envMeasure`. -/
theorem envMeasure_def (δ : unitInterval) :
    envMeasure δ = bernoulliHomMeasure ℕ δ := by rfl

/-- `envMeasure δ` is a probability measure for every $\delta \in [0, 1]$. -/
scoped instance instIsProbabilityMeasureEnvMeasure (δ : unitInterval) :
    IsProbabilityMeasure (envMeasure δ) := by
  rw [envMeasure_def]; infer_instance

/-- Site opening probability $p_{\xi_{z_2}} \in [0, 1]$ at $z \in \widetilde{\mathbb{Z}}^2_+$,
equal to `pB` on bad lines ($\xi_{z_2} = \mathrm{true}$) and `pG` on good lines
($\xi_{z_2} = \mathrm{false}$). -/
@[expose]
def lineProb (pG pB : unitInterval) (ξ : EnvConfig) (z : EvenLatticeSite) : unitInterval :=
  if ξ z.1.2 then pB else pG

/-- Pointwise evaluation of `lineProb`. -/
@[simp, grind =]
theorem lineProb_apply (pG pB : unitInterval) (ξ : EnvConfig) (z : EvenLatticeSite) :
    lineProb pG pB ξ z = if ξ z.1.2 then pB else pG := by rfl

/-- When $p_B \le p_G$, every site has opening probability at least $p_B$. -/
theorem le_lineProb_of_le {pG pB : unitInterval} (h : pB ≤ pG) (ξ : EnvConfig)
    (z : EvenLatticeSite) : pB ≤ lineProb pG pB ξ z := by
  rw [lineProb_apply]; split_ifs <;> [exact le_rfl; exact h]

/-- Spatial reflection preserves `lineProb` because it preserves the time coordinate. -/
@[simp]
theorem lineProb_reflectEvenSite (pG pB : unitInterval) (ξ : EnvConfig) (z : EvenLatticeSite) :
    lineProb pG pB ξ (reflectEvenSite z) = lineProb pG pB ξ z := by rfl

/-- Space-time translation shifts the environment index in `lineProb` by $m$. -/
@[simp]
theorem lineProb_shiftEvenSite (pG pB : unitInterval) (ξ : EnvConfig) (b : ℤ) (m : ℕ)
    (hb : Even (b + (m : ℤ))) (z : EvenLatticeSite) :
    lineProb pG pB ξ (shiftEvenSite b m hb z) = lineProb pG pB (fun i ↦ ξ (i + m)) z := by rfl

/-- Quenched Bernoulli product law $\mathbb{P}^\xi$ on site configurations
$\widetilde{\mathbb{Z}}^2_+ \to \mathrm{Bool}$ in environment $\xi$. -/
@[expose]
noncomputable def quenchedMeasure (pG pB : unitInterval) (ξ : EnvConfig) :
    Measure (EvenLatticeSite → Bool) :=
  bernoulliProdMeasure (lineProb pG pB ξ)

/-- Definitional expansion of `quenchedMeasure`. -/
theorem quenchedMeasure_def (pG pB : unitInterval) (ξ : EnvConfig) :
    quenchedMeasure pG pB ξ = bernoulliProdMeasure (lineProb pG pB ξ) := by rfl

/-- `quenchedMeasure pG pB ξ` is a probability measure for every environment $\xi$. -/
scoped instance instIsProbabilityMeasureQuenchedMeasure (pG pB : unitInterval) (ξ : EnvConfig) :
    IsProbabilityMeasure (quenchedMeasure pG pB ξ) := by
  rw [quenchedMeasure_def]; infer_instance

/-- Canonical simultaneous probability space carrying the environment $\xi$, i.i.d. uniform site
variables $(U_z)_{z \in \widetilde{\mathbb{Z}}^2_+}$, and auxiliary uniform variables
$(V_k)_{k \in \mathbb{N}}$. -/
abbrev CouplingSpace : Type :=
  EnvConfig × (EvenLatticeSite → unitInterval) × (ℕ → unitInterval)

/-- Product of i.i.d. $\mathrm{Unif}[0, 1]$ laws indexed by `EvenLatticeSite`. -/
noncomputable def uniformSiteMeasure : Measure (EvenLatticeSite → unitInterval) :=
  Measure.infinitePi fun _ ↦ volume

/-- Definitional expansion of `uniformSiteMeasure`. -/
theorem uniformSiteMeasure_def :
    uniformSiteMeasure = Measure.infinitePi fun _ ↦ (volume : Measure unitInterval) := by rfl

/-- `uniformSiteMeasure` is a probability measure. -/
scoped instance instIsProbabilityMeasureUniformSiteMeasure :
    IsProbabilityMeasure uniformSiteMeasure := by
  rw [uniformSiteMeasure_def]; infer_instance

/-- Product of i.i.d. $\mathrm{Unif}[0, 1]$ laws indexed by $\mathbb{N}$. -/
noncomputable def uniformAuxMeasure : Measure (ℕ → unitInterval) :=
  Measure.infinitePi fun _ ↦ volume

/-- Definitional expansion of `uniformAuxMeasure`. -/
theorem uniformAuxMeasure_def :
    uniformAuxMeasure = Measure.infinitePi fun _ ↦ (volume : Measure unitInterval) := by rfl

/-- `uniformAuxMeasure` is a probability measure. -/
scoped instance instIsProbabilityMeasureUniformAuxMeasure :
    IsProbabilityMeasure uniformAuxMeasure := by
  rw [uniformAuxMeasure_def]; infer_instance

/-- Joint law $\mathbb{P}_\delta$ on `CouplingSpace` making $\xi$, $(U_z)$, and $(V_k)$ mutually
independent with laws `envMeasure δ`, `uniformSiteMeasure`, and `uniformAuxMeasure`. -/
noncomputable def couplingMeasure (δ : unitInterval) : Measure CouplingSpace :=
  (envMeasure δ).prod (uniformSiteMeasure.prod uniformAuxMeasure)

/-- Definitional expansion of `couplingMeasure`. -/
theorem couplingMeasure_def (δ : unitInterval) :
    couplingMeasure δ = (envMeasure δ).prod (uniformSiteMeasure.prod uniformAuxMeasure) := by rfl

/-- `couplingMeasure δ` is a probability measure for every $\delta \in [0, 1]$. -/
scoped instance instIsProbabilityMeasureCouplingMeasure (δ : unitInterval) :
    IsProbabilityMeasure (couplingMeasure δ) := by
  rw [couplingMeasure_def]; infer_instance

/-- First marginal of `couplingMeasure δ` is `envMeasure δ`. -/
@[simp]
theorem map_fst_couplingMeasure (δ : unitInterval) :
    (couplingMeasure δ).map Prod.fst = envMeasure δ := by
  rw [couplingMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]

/-- Site-uniform marginal of `couplingMeasure δ` is `uniformSiteMeasure`. -/
@[simp]
theorem map_site_couplingMeasure (δ : unitInterval) :
    (couplingMeasure δ).map (fun ω : CouplingSpace ↦ ω.2.1) = uniformSiteMeasure := by
  have hcomp : (fun ω : CouplingSpace ↦ ω.2.1) = Prod.fst ∘ Prod.snd := rfl
  rw [hcomp, ← Measure.map_map measurable_fst measurable_snd, couplingMeasure_def,
    Measure.map_snd_prod, measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]

/-- Coupled site configuration $\eta^\xi_z = \mathbf{1}\{U_z < p_{\xi_{z_2}}\}$. -/
@[expose]
noncomputable def coupledConfig (pG pB : unitInterval) (ξ : EnvConfig)
    (U : EvenLatticeSite → unitInterval) (z : EvenLatticeSite) : Bool :=
  decide ((U z : ℝ) < (lineProb pG pB ξ z : ℝ))

/-- Pointwise evaluation of `coupledConfig`. -/
@[simp, grind =]
theorem coupledConfig_apply (pG pB : unitInterval) (ξ : EnvConfig)
    (U : EvenLatticeSite → unitInterval) (z : EvenLatticeSite) :
    coupledConfig pG pB ξ U z = decide ((U z : ℝ) < (lineProb pG pB ξ z : ℝ)) := by rfl

/-- Characterization of open sites in `coupledConfig`. -/
theorem coupledConfig_eq_true_iff {pG pB : unitInterval} {ξ : EnvConfig}
    {U : EvenLatticeSite → unitInterval} {z : EvenLatticeSite} :
    coupledConfig pG pB ξ U z = true ↔ (U z : ℝ) < (lineProb pG pB ξ z : ℝ) :=
  decide_eq_true_iff

/-- Coupled homogeneous critical site configuration $\eta^{\mathrm{crit}}_z = \mathbf{1}\{U_z <
\widetilde{p}_c^{\mathrm{site}}\}$. -/
noncomputable def critConfig (U : EvenLatticeSite → unitInterval) (z : EvenLatticeSite) : Bool :=
  decide ((U z : ℝ) < (orientedSiteCritUnit : ℝ))

/-- Pointwise evaluation of `critConfig`. -/
@[simp, grind =]
theorem critConfig_apply (U : EvenLatticeSite → unitInterval) (z : EvenLatticeSite) :
    critConfig U z = decide ((U z : ℝ) < (orientedSiteCritUnit : ℝ)) := by rfl

/-- Characterization of open sites in `critConfig`. -/
theorem critConfig_eq_true_iff {U : EvenLatticeSite → unitInterval} {z : EvenLatticeSite} :
    critConfig U z = true ↔ (U z : ℝ) < (orientedSiteCritUnit : ℝ) :=
  decide_eq_true_iff

/-- `critConfig U` coincides with `coupledConfig` when both good and bad parameters equal
`orientedSiteCritUnit`. -/
theorem critConfig_eq_coupledConfig (ξ : EnvConfig) (U : EvenLatticeSite → unitInterval) :
    critConfig U = coupledConfig orientedSiteCritUnit orientedSiteCritUnit ξ U := by
  ext z
  simp only [critConfig_apply, coupledConfig_apply, lineProb_apply]
  split_ifs <;> rfl

private lemma measurable_threshold_unitInterval (p : unitInterval) :
    Measurable (fun u : unitInterval ↦ decide ((u : ℝ) < (p : ℝ))) := by
  intro s _
  have htrue : MeasurableSet {u : unitInterval | decide ((u : ℝ) < (p : ℝ)) = true} := by
    have heq : {u : unitInterval | decide ((u : ℝ) < (p : ℝ)) = true} = Set.Iio p := by
      ext u; simp only [Set.mem_ofPred_eq, decide_eq_true_iff, Set.mem_Iio, Subtype.coe_lt_coe]
    rw [heq]; exact measurableSet_Iio
  have heq : (fun u : unitInterval ↦ decide ((u : ℝ) < (p : ℝ))) ⁻¹' s =
      ⋃ b ∈ s, {u : unitInterval | decide ((u : ℝ) < (p : ℝ)) = b} := by
    ext u; simp
  rw [heq]
  refine MeasurableSet.biUnion (Set.to_countable s) fun b _ ↦ ?_
  cases b
  · convert htrue.compl using 1
    ext u; simp
  · exact htrue

private lemma map_threshold_unitInterval (p : unitInterval) :
    (volume : Measure unitInterval).map (fun u : unitInterval ↦ decide ((u : ℝ) < (p : ℝ))) =
      bernoulliMeasure true false p := by
  have hm := measurable_threshold_unitInterval p
  refine eq_bernoulliMeasure (fun s hs ht hf ↦ ?_) (fun s hs ht hf ↦ ?_)
    (fun s hs ht hf ↦ ?_) (fun s hs ht hf ↦ ?_)
  · have hsub : (Set.univ : Set unitInterval) ⊆
        (fun u : unitInterval ↦ decide ((u : ℝ) < (p : ℝ))) ⁻¹' s := fun u _ ↦ by
      change decide ((u : ℝ) < (p : ℝ)) ∈ s
      cases decide ((u : ℝ) < (p : ℝ)) <;> assumption
    rw [Measure.map_apply hm hs, Set.eq_univ_of_univ_subset hsub, measure_univ]
  · have hs_eq : s = {true} := by ext b; cases b <;> simp [ht, hf]
    have hpre : (fun u : unitInterval ↦ decide ((u : ℝ) < (p : ℝ))) ⁻¹' ({true} : Set Bool) =
        Set.Iio p := by
      ext u; simp [Subtype.coe_lt_coe]
    rw [hs_eq, Measure.map_apply hm (measurableSet_singleton true), hpre, unitInterval.volume_Iio,
      ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal]
  · have hs_eq : s = {false} := by ext b; cases b <;> simp [ht, hf]
    have hpre : (fun u : unitInterval ↦ decide ((u : ℝ) < (p : ℝ))) ⁻¹' ({false} : Set Bool) =
        Set.Ici p := by
      ext u; simp
    rw [hs_eq, Measure.map_apply hm (measurableSet_singleton false), hpre, unitInterval.volume_Ici,
      ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  · have hs_eq : s = ∅ := by ext b; cases b <;> simp [ht, hf]
    simp [hs_eq]

private lemma map_threshold_uniformSiteMeasure (p : EvenLatticeSite → unitInterval) :
    uniformSiteMeasure.map (fun U z ↦ decide ((U z : ℝ) < (p z : ℝ))) =
      bernoulliProdMeasure p := by
  rw [uniformSiteMeasure_def, bernoulliProdMeasure_def,
    Measure.infinitePi_map_pi _ (f := fun z (u : unitInterval) ↦ decide ((u : ℝ) < (p z : ℝ)))
      (fun z ↦ measurable_threshold_unitInterval (p z))]
  congr 1; funext z
  exact map_threshold_unitInterval (p z)

/-- Joint measurability of `(ξ, U) ↦ coupledConfig pG pB ξ U`. -/
theorem measurable_coupledConfig_uncurry (pG pB : unitInterval) :
    Measurable (fun q : EnvConfig × (EvenLatticeSite → unitInterval) ↦
      coupledConfig pG pB q.1 q.2) := by
  refine Measurable.of_eval fun z ↦ ?_
  intro s _
  have htrue : MeasurableSet
      {q : EnvConfig × (EvenLatticeSite → unitInterval) |
        coupledConfig pG pB q.1 q.2 z = true} := by
    have heq : {q : EnvConfig × (EvenLatticeSite → unitInterval) |
        coupledConfig pG pB q.1 q.2 z = true} =
        ({q | q.1 z.1.2 = true} ∩ {q | q.2 z ∈ Set.Iio pB}) ∪
          ({q | q.1 z.1.2 = false} ∩ {q | q.2 z ∈ Set.Iio pG}) := by
      ext ⟨ξ, U⟩
      simp only [coupledConfig_eq_true_iff, lineProb_apply, Set.mem_union, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_Iio, ← Subtype.coe_lt_coe]
      by_cases hξ : ξ z.1.2 = true
      · simp [hξ]
      · have hξf : ξ z.1.2 = false := Bool.eq_false_iff.mpr hξ
        simp [hξf]
    rw [heq]
    exact (((measurableSet_singleton true).preimage
        ((measurable_pi_apply z.1.2).comp measurable_fst)).inter
      (measurableSet_Iio.preimage ((measurable_pi_apply z).comp measurable_snd))).union
      (((measurableSet_singleton false).preimage
        ((measurable_pi_apply z.1.2).comp measurable_fst)).inter
      (measurableSet_Iio.preimage ((measurable_pi_apply z).comp measurable_snd)))
  have heq : (fun q : EnvConfig × (EvenLatticeSite → unitInterval) ↦
      coupledConfig pG pB q.1 q.2 z) ⁻¹' s =
      ⋃ b ∈ s, {q | coupledConfig pG pB q.1 q.2 z = b} := by ext q; simp
  rw [heq]
  refine MeasurableSet.biUnion (Set.to_countable s) fun b _ ↦ ?_
  cases b
  · convert htrue.compl using 1; ext q; simp
  · exact htrue

/-- Measurability of `U ↦ coupledConfig pG pB ξ U` for fixed environment `ξ`. -/
theorem measurable_coupledConfig (pG pB : unitInterval) (ξ : EnvConfig) :
    Measurable (coupledConfig pG pB ξ) :=
  (measurable_coupledConfig_uncurry pG pB).comp (measurable_const.prodMk measurable_id)

/-- Measurability of `ω ↦ coupledConfig pG pB ω.1 ω.2.1` on `CouplingSpace`. -/
theorem measurable_coupledConfig_coupling (pG pB : unitInterval) :
    Measurable (fun ω : CouplingSpace ↦ coupledConfig pG pB ω.1 ω.2.1) :=
  (measurable_coupledConfig_uncurry pG pB).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

/-- Measurability of `critConfig`. -/
theorem measurable_critConfig : Measurable critConfig := by
  have heq : critConfig = coupledConfig orientedSiteCritUnit orientedSiteCritUnit
      (fun _ ↦ false) := by
    ext U z; exact congrFun (critConfig_eq_coupledConfig (fun _ ↦ false) U) z
  rw [heq]; exact measurable_coupledConfig _ _ _

/-- Under `uniformSiteMeasure`, `coupledConfig pG pB ξ` has law `quenchedMeasure pG pB ξ`. -/
@[simp]
theorem map_coupledConfig_uniformSiteMeasure (pG pB : unitInterval) (ξ : EnvConfig) :
    Measure.map (coupledConfig pG pB ξ) uniformSiteMeasure = quenchedMeasure pG pB ξ :=
  map_threshold_uniformSiteMeasure (lineProb pG pB ξ)

/-- Under `uniformSiteMeasure`, `critConfig` has the homogeneous critical law
`bernoulliHomMeasure EvenLatticeSite orientedSiteCritUnit`. -/
@[simp]
theorem map_critConfig_uniformSiteMeasure :
    Measure.map critConfig uniformSiteMeasure =
      bernoulliHomMeasure EvenLatticeSite orientedSiteCritUnit :=
  map_threshold_uniformSiteMeasure (fun _ ↦ orientedSiteCritUnit)

/-- Sandwich coupling inequality: when both $p_B$ and $p_G$ are at least
$\widetilde{p}_c^{\mathrm{site}}$, `critConfig U ≤ coupledConfig pG pB ξ U` pointwise for every
environment $\xi$ and uniform realization $U$. -/
theorem critConfig_le_coupledConfig {pG pB : unitInterval}
    (hpB : orientedSiteCritUnit ≤ pB) (hpG : orientedSiteCritUnit ≤ pG)
    (ξ : EnvConfig) (U : EvenLatticeSite → unitInterval) :
    critConfig U ≤ coupledConfig pG pB ξ U := by
  intro z
  rw [Bool.le_iff_imp, critConfig_eq_true_iff, coupledConfig_eq_true_iff]
  intro hlt
  refine lt_of_lt_of_le hlt ?_
  rw [lineProb_apply]
  split_ifs
  · exact hpB
  · exact hpG

/-- Monotonicity of `coupledConfig` when improving a line from bad (`true`) to good (`false`) under
$p_B \le p_G$. -/
theorem coupledConfig_setCoord_le_of_le {pG pB : unitInterval} (h : pB ≤ pG) (ξ : EnvConfig)
    (m : ℕ) (U : EvenLatticeSite → unitInterval) :
    coupledConfig pG pB (setCoord ξ m true) U ≤ coupledConfig pG pB (setCoord ξ m false) U := by
  intro z
  rw [Bool.le_iff_imp, coupledConfig_eq_true_iff, coupledConfig_eq_true_iff]
  intro hlt
  refine lt_of_lt_of_le hlt ?_
  by_cases hzm : z.1.2 = m
  · rw [lineProb_apply, lineProb_apply, hzm, setCoord_same, setCoord_same]; exact h
  · rw [lineProb_apply, lineProb_apply, setCoord_of_ne ξ true hzm, setCoord_of_ne ξ false hzm]

/-- For every measurable site event $E$, $\xi \mapsto \mathbb{P}^\xi(E)$ is measurable on
`EnvConfig`. -/
theorem measurable_quenchedMeasure_apply (pG pB : unitInterval)
    {E : Set (EvenLatticeSite → Bool)} (hE : MeasurableSet E) :
    Measurable (fun ξ : EnvConfig ↦ quenchedMeasure pG pB ξ E) := by
  let S : Set (EnvConfig × (EvenLatticeSite → unitInterval)) :=
    (fun q ↦ coupledConfig pG pB q.1 q.2) ⁻¹' E
  have hS : MeasurableSet S := hE.preimage (measurable_coupledConfig_uncurry pG pB)
  have hsec : (fun ξ : EnvConfig ↦ uniformSiteMeasure (Prod.mk ξ ⁻¹' S)) =
      fun ξ ↦ quenchedMeasure pG pB ξ E := by
    ext ξ
    have hpre : Prod.mk ξ ⁻¹' S = coupledConfig pG pB ξ ⁻¹' E := rfl
    rw [hpre, ← Measure.map_apply (measurable_coupledConfig pG pB ξ) hE,
      map_coupledConfig_uniformSiteMeasure]
  rw [← hsec]
  exact measurable_measure_prodMk_left hS

/-- For every measurable site event $E$, $\xi \mapsto (\mathbb{P}^\xi).\mathrm{real}(E)$ is
measurable on `EnvConfig`. -/
theorem measurable_quenchedMeasure_real_apply (pG pB : unitInterval)
    {E : Set (EvenLatticeSite → Bool)} (hE : MeasurableSet E) :
    Measurable (fun ξ : EnvConfig ↦ (quenchedMeasure pG pB ξ).real E) :=
  ENNReal.measurable_toReal.comp (measurable_quenchedMeasure_apply pG pB hE)

/-- Fubini disintegration of `couplingMeasure δ` for any measurable site event $E$ (`ℝ≥0∞`-form). -/
theorem couplingMeasure_coupledConfig_mem_eq_lintegral (pG pB δ : unitInterval)
    {E : Set (EvenLatticeSite → Bool)} (hE : MeasurableSet E) :
    couplingMeasure δ {ω | coupledConfig pG pB ω.1 ω.2.1 ∈ E} =
      ∫⁻ ξ, quenchedMeasure pG pB ξ E ∂envMeasure δ := by
  let S : Set CouplingSpace := (fun ω : CouplingSpace ↦ coupledConfig pG pB ω.1 ω.2.1) ⁻¹' E
  have hS : MeasurableSet S := hE.preimage (measurable_coupledConfig_coupling pG pB)
  change couplingMeasure δ S = _
  rw [couplingMeasure_def, Measure.prod_apply hS]
  congr 1 with ξ
  have hpre : Prod.mk ξ ⁻¹' S = (coupledConfig pG pB ξ ∘ Prod.fst) ⁻¹' E := rfl
  rw [hpre, ← Measure.map_apply ((measurable_coupledConfig pG pB ξ).comp measurable_fst) hE,
    ← Measure.map_map (measurable_coupledConfig pG pB ξ) measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul, map_coupledConfig_uniformSiteMeasure]

/-- Fubini disintegration of `couplingMeasure δ` for any measurable site event $E$ (`ℝ`-form). -/
theorem couplingMeasure_real_coupledConfig_mem_eq_integral (pG pB δ : unitInterval)
    {E : Set (EvenLatticeSite → Bool)} (hE : MeasurableSet E) :
    (couplingMeasure δ).real {ω | coupledConfig pG pB ω.1 ω.2.1 ∈ E} =
      ∫ ξ, (quenchedMeasure pG pB ξ).real E ∂envMeasure δ := by
  rw [measureReal_def, couplingMeasure_coupledConfig_mem_eq_lintegral pG pB δ hE,
    ← integral_toReal (measurable_quenchedMeasure_apply pG pB hE).aemeasurable
      (Eventually.of_forall fun ξ ↦ measure_lt_top _ _)]
  rfl

/-- Annealed percolation probability
$\Theta(p_G, p_B, \delta) = \mathbb{P}_{p_G, p_B, \delta}(|C_0| = \infty)$. -/
noncomputable def percolationTheta (pG pB δ : unitInterval) : ℝ :=
  (couplingMeasure δ).real
    {ω | (orientedSiteCluster (coupledConfig pG pB ω.1 ω.2.1) originEvenSite).Infinite}

/-- Definitional expansion of `percolationTheta`. -/
theorem percolationTheta_def (pG pB δ : unitInterval) :
    percolationTheta pG pB δ =
      (couplingMeasure δ).real
        {ω | (orientedSiteCluster (coupledConfig pG pB ω.1 ω.2.1) originEvenSite).Infinite} := by
  rfl

/-- Annealed percolation probability equals the `envMeasure δ`-expectation of the quenched
percolation probability. -/
theorem percolationTheta_eq_integral_quenched (pG pB δ : unitInterval) :
    percolationTheta pG pB δ =
      ∫ ξ, (quenchedMeasure pG pB ξ).real
        {η | (orientedSiteCluster η originEvenSite).Infinite} ∂envMeasure δ :=
  couplingMeasure_real_coupledConfig_mem_eq_integral pG pB δ measurableSet_orientedSiteInfEvent

/-- Strict positivity $0 < \widetilde{p}_c^{\mathrm{site}}$ of the critical oriented site
percolation probability. -/
theorem orientedSiteCritProb_pos : 0 < orientedSiteCritProb :=
  lt_of_lt_of_le (by norm_num) half_le_orientedSiteCritProb

private lemma hasOrientedSitePath_congr_cone {η₁ η₂ : EvenLatticeSite → Bool}
    (hcone : ∀ u ∈ EvenForwardCone, η₁ u = η₂ u) {z w : EvenLatticeSite}
    (hz : z ∈ EvenForwardCone) :
    HasOrientedSitePath η₁ z w ↔ HasOrientedSitePath η₂ z w := by
  have hdir : ∀ {ξ₁ ξ₂ : EvenLatticeSite → Bool}, (∀ u ∈ EvenForwardCone, ξ₁ u = ξ₂ u) →
      ∀ {a b : EvenLatticeSite}, a ∈ EvenForwardCone →
        HasOrientedSitePath ξ₁ a b → HasOrientedSitePath ξ₂ a b := by
    intro ξ₁ ξ₂ h a b ha hp
    induction hp with
    | refl _ => exact .refl _
    | @step x u y hs hu _ ih =>
      have hu_cone : u ∈ EvenForwardCone := by
        rw [mem_evenForwardCone_iff, abs_le] at ha ⊢
        rcases hs with ⟨h2, h1 | h1⟩ <;> omega
      exact .step hs (h u hu_cone ▸ hu) (ih hu_cone)
  exact ⟨hdir hcone hz, hdir (fun u hu ↦ (hcone u hu).symm) hz⟩

/-- Quenched Kolmogorov zero–one law: whenever $0 < p_B \le p_G$ and the annealed percolation
probability $\Theta(p_G, p_B, \delta)$ is strictly positive, the quenched percolation probability
$\mathbb{P}^\xi(|C_0| = \infty)$ is strictly positive for `envMeasure δ`-almost every $\xi$. -/
theorem ae_quenched_infinite_pos_of_percolationTheta_pos {pG pB δ : unitInterval}
    (hpB : 0 < (pB : ℝ)) (hle : pB ≤ pG) (hΘ : 0 < percolationTheta pG pB δ) :
    ∀ᵐ ξ ∂envMeasure δ,
      0 < (quenchedMeasure pG pB ξ).real
        {η | (orientedSiteCluster η originEvenSite).Infinite} := by
  let S_inf : Set (EvenLatticeSite → Bool) :=
    {η | (orientedSiteCluster η originEvenSite).Infinite}
  let A : Set EnvConfig := {ξ | 0 < (quenchedMeasure pG pB ξ).real S_inf}
  have hA_meas : MeasurableSet A :=
    measurableSet_Ioi.preimage
      (measurable_quenchedMeasure_real_apply pG pB measurableSet_orientedSiteInfEvent)
  have hstep : ∀ (ξ ξ' : EnvConfig) (m : ℕ), (∀ i ≠ m, ξ' i = ξ i) → ξ ∈ A → ξ' ∈ A := by
    intro ξ ξ' m hdiff hξA
    classical
    let Hm : Set EvenLatticeSite := {z | z.1.2 = m}
    let Fm : Set EvenLatticeSite := {z | z.1.2 = m ∧ |z.1.1| ≤ (m : ℤ)}
    have hFm_fin : Fm.Finite := by
      have hprod : (Set.Icc (-(m : ℤ)) (m : ℤ) ×ˢ ({m} : Set ℕ)).Finite :=
        (Set.finite_Icc _ _).prod (Set.finite_singleton m)
      refine (hprod.preimage Subtype.val_injective.injOn).subset fun z ⟨hz2, hz1⟩ ↦ ?_
      exact ⟨abs_le.mp hz1, hz2⟩
    let _ : Fintype Fm := hFm_fin.fintype
    let extTrue : ((Hmᶜ : Set EvenLatticeSite) → Bool) → (EvenLatticeSite → Bool) :=
      fun τ ↦ (splitSetMeasurableEquiv Hm).symm (fun _ ↦ true, τ)
    have hext_meas : Measurable extTrue :=
      (splitSetMeasurableEquiv Hm).symm.measurable.comp (measurable_const.prodMk measurable_id)
    let Ecompl : Set ((Hmᶜ : Set EvenLatticeSite) → Bool) := extTrue ⁻¹' S_inf
    have hEcompl_meas : MeasurableSet Ecompl :=
      measurableSet_orientedSiteInfEvent.preimage hext_meas
    have hproj_compl : Measurable (Hmᶜ.domRestrict : (EvenLatticeSite → Bool) → _) :=
      Measurable.of_eval fun z : (Hmᶜ : Set EvenLatticeSite) ↦ measurable_pi_apply z.1
    have hsub_up : S_inf ⊆ Hmᶜ.domRestrict ⁻¹' Ecompl := by
      intro η hη
      refine isUpperSet_orientedSiteInfEvent (fun z ↦ ?_) hη
      by_cases hzm : z ∈ Hm
      · simp [extTrue, splitSetMeasurableEquiv_symm_apply_of_mem Hm _ hzm]
      · simp [extTrue, splitSetMeasurableEquiv_symm_apply_of_notMem Hm _ hzm]
    have hpos_ξ : 0 < (quenchedMeasure pG pB ξ).real (Hmᶜ.domRestrict ⁻¹' Ecompl) :=
      lt_of_lt_of_le hξA (measureReal_mono hsub_up (measure_ne_top _ _))
    have hmap_eq : (quenchedMeasure pG pB ξ').map Hmᶜ.domRestrict =
        (quenchedMeasure pG pB ξ).map Hmᶜ.domRestrict := by
      rw [quenchedMeasure_def, quenchedMeasure_def, map_domRestrict_bernoulliProdMeasure,
        map_domRestrict_bernoulliProdMeasure]
      congr 1; ext ⟨z, hz⟩
      have hne : z.1.2 ≠ m := hz
      simp [lineProb, hdiff z.1.2 hne]
    have hpos_ξ' : 0 < (quenchedMeasure pG pB ξ').real (Hmᶜ.domRestrict ⁻¹' Ecompl) := by
      rw [← map_measureReal_apply hproj_compl hEcompl_meas, hmap_eq,
        map_measureReal_apply hproj_compl hEcompl_meas]
      exact hpos_ξ
    let allTrueFm : Set (Fm → Bool) := {fun _ ↦ true}
    have hproj_Fm : Measurable (Fm.domRestrict : (EvenLatticeSite → Bool) → (Fm → Bool)) :=
      Measurable.of_eval fun z : Fm ↦ measurable_pi_apply z.1
    have hpos_Fm : 0 < (quenchedMeasure pG pB ξ').real (Fm.domRestrict ⁻¹' allTrueFm) := by
      rw [← map_measureReal_apply hproj_Fm (measurableSet_singleton _), quenchedMeasure_def,
        map_domRestrict_bernoulliProdMeasure, bernoulliProdMeasure_real_singleton]
      refine Finset.prod_pos fun z _ ↦ ?_
      simp only [↓reduceIte]
      exact lt_of_lt_of_le hpB (le_lineProb_of_le hle ξ' z.1)
    have hdisj : Disjoint (Hmᶜ : Set EvenLatticeSite) Fm :=
      Set.disjoint_left.mpr fun _ hnot hmem ↦ hnot hmem.1
    have hind : IndepFun Hmᶜ.domRestrict Fm.domRestrict (quenchedMeasure pG pB ξ') := by
      rw [quenchedMeasure_def]
      exact indepFun_domRestrict_bernoulliProdMeasure _ hdisj
    have hinter_sub : (Hmᶜ.domRestrict ⁻¹' Ecompl) ∩ (Fm.domRestrict ⁻¹' allTrueFm) ⊆ S_inf := by
      rintro η ⟨h1, h2⟩
      have hall : ∀ z : Fm, η z.1 = true := fun z ↦ congrFun h2 z
      have hcone_eq : ∀ u ∈ EvenForwardCone, extTrue (Hmᶜ.domRestrict η) u = η u := by
        intro u hu
        by_cases hum : u ∈ Hm
        · have huF : u ∈ Fm := ⟨hum, hum ▸ hu⟩
          change (splitSetMeasurableEquiv Hm).symm (fun _ ↦ true, Hmᶜ.domRestrict η) u = η u
          rw [splitSetMeasurableEquiv_symm_apply_of_mem Hm _ hum, hall ⟨u, huF⟩]
        · exact splitSetMeasurableEquiv_symm_apply_of_notMem Hm _ hum
      have horig : originEvenSite ∈ EvenForwardCone := by
        rw [mem_evenForwardCone_iff]; simp
      refine (h1 : (orientedSiteCluster _ _).Infinite).mono fun w hw ↦ ?_
      exact (hasOrientedSitePath_congr_cone hcone_eq horig).mp hw
    have hinter_pos : 0 < (quenchedMeasure pG pB ξ').real
        ((Hmᶜ.domRestrict ⁻¹' Ecompl) ∩ (Fm.domRestrict ⁻¹' allTrueFm)) := by
      rw [measureReal_def,
        hind.measure_inter_preimage_eq_mul _ _ hEcompl_meas (measurableSet_singleton _),
        ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
      exact mul_pos hpos_ξ' hpos_Fm
    exact lt_of_lt_of_le hinter_pos (measureReal_mono hinter_sub (measure_ne_top _ _))
  have hinv : ∀ ξ m b, setCoord ξ m b ∈ A ↔ ξ ∈ A := fun ξ m b ↦
    ⟨fun h ↦ hstep (setCoord ξ m b) ξ m (fun i hi ↦ (setCoord_of_ne ξ b hi).symm) h,
     fun h ↦ hstep ξ (setCoord ξ m b) m (fun i hi ↦ setCoord_of_ne ξ b hi) h⟩
  have h01 : (envMeasure δ).real A = 0 ∨ (envMeasure δ).real A = 1 := by
    rw [envMeasure_def, bernoulliHomMeasure_def]
    exact bernoulliProdMeasure_real_eq_zero_or_one_of_setCoord_invariant _ hA_meas hinv
  rcases h01 with hzero | hone
  · exfalso
    have hμ0 : envMeasure δ A = 0 := (measureReal_eq_zero_iff (h := measure_ne_top _ _)).mp hzero
    have hae_zero : (fun ξ ↦ (quenchedMeasure pG pB ξ).real S_inf) =ᵐ[envMeasure δ] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun ξ hne ↦ ?_) hμ0
      exact lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    have hint0 : percolationTheta pG pB δ = 0 := by
      rw [percolationTheta_eq_integral_quenched, integral_congr_ae hae_zero]
      exact integral_zero _ _
    linarith
  · rw [measureReal_def] at hone
    have hμ1 : envMeasure δ A = 1 := (ENNReal.toReal_eq_one_iff (envMeasure δ A)).mp hone
    rw [ae_iff]
    change envMeasure δ Aᶜ = 0
    rw [prob_compl_eq_one_sub hA_meas, hμ1, tsub_self]

/-- Critical-bad-line specialization of `ae_quenched_infinite_pos_of_percolationTheta_pos`
for $p_B = \widetilde{p}_c^{\mathrm{site}} \le p_G$. -/
theorem ae_quenched_crit_infinite_pos_of_percolationTheta_pos {pG δ : unitInterval}
    (hle : orientedSiteCritUnit ≤ pG)
    (hΘ : 0 < percolationTheta pG orientedSiteCritUnit δ) :
    ∀ᵐ ξ ∂envMeasure δ,
      0 < (quenchedMeasure pG orientedSiteCritUnit ξ).real
        {η | (orientedSiteCluster η originEvenSite).Infinite} :=
  ae_quenched_infinite_pos_of_percolationTheta_pos orientedSiteCritProb_pos hle hΘ

end ModelAndCoupling

/-! ### Section 2: Horizontal Lines, Reachable Sets, Semigroup, and Edges -/

section LinesReachAndEdges

/-- Set of spatial coordinates $H_n = \{x \in \mathbb{Z} \mid x + n \text{ even}\}$ at height $n$.
-/
@[expose]
def lineCoords (n : ℕ) : Set ℤ :=
  {x : ℤ | Even (x + (n : ℤ))}

/-- Definitional expansion of `lineCoords`. -/
theorem lineCoords_def (n : ℕ) : lineCoords n = {x : ℤ | Even (x + (n : ℤ))} := by rfl

/-- Membership characterization for `lineCoords`. -/
@[simp, grind =]
theorem mem_lineCoords_iff {n : ℕ} {x : ℤ} :
    x ∈ lineCoords n ↔ Even (x + (n : ℤ)) := by exact Iff.rfl

/-- $0 \in H_0$. -/
theorem zero_mem_lineCoords_zero : (0 : ℤ) ∈ lineCoords 0 := by simp

/-- Spatial negation preserves `lineCoords n`. -/
theorem neg_mem_lineCoords_iff {n : ℕ} {x : ℤ} :
    -x ∈ lineCoords n ↔ x ∈ lineCoords n := by
  simp only [mem_lineCoords_iff]
  constructor <;> rintro ⟨k, hk⟩
  · exact ⟨k + x, by omega⟩
  · exact ⟨k - x, by omega⟩

/-- Subtracting an even multiple $2k$ preserves `lineCoords n`. -/
theorem sub_two_mul_mem_lineCoords_iff {n : ℕ} {x : ℤ} (k : ℤ) :
    x - 2 * k ∈ lineCoords n ↔ x ∈ lineCoords n := by
  simp only [mem_lineCoords_iff]
  constructor <;> rintro ⟨r, hr⟩
  · exact ⟨r + k, by omega⟩
  · exact ⟨r - k, by omega⟩

/-- Left half-line $H_n^- = \{x \in H_n \mid x \le 0\}$. -/
@[expose]
def halfLineNeg (n : ℕ) : Set ℤ :=
  {x ∈ lineCoords n | x ≤ 0}

/-- Definitional expansion of `halfLineNeg`. -/
theorem halfLineNeg_def (n : ℕ) : halfLineNeg n = {x ∈ lineCoords n | x ≤ 0} := by rfl

/-- Membership characterization for `halfLineNeg`. -/
@[simp, grind =]
theorem mem_halfLineNeg_iff {n : ℕ} {x : ℤ} :
    x ∈ halfLineNeg n ↔ x ∈ lineCoords n ∧ x ≤ 0 := by exact Iff.rfl

/-- Right half-line $H_n^+ = \{x \in H_n \mid x \ge 0\}$. -/
@[expose]
def halfLinePos (n : ℕ) : Set ℤ :=
  {x ∈ lineCoords n | 0 ≤ x}

/-- Definitional expansion of `halfLinePos`. -/
theorem halfLinePos_def (n : ℕ) : halfLinePos n = {x ∈ lineCoords n | 0 ≤ x} := by rfl

/-- Membership characterization for `halfLinePos`. -/
@[simp, grind =]
theorem mem_halfLinePos_iff {n : ℕ} {x : ℤ} :
    x ∈ halfLinePos n ↔ x ∈ lineCoords n ∧ 0 ≤ x := by exact Iff.rfl

/-- Truncated half-line $H_n^b = \{x \in H_n \mid x \le b\}$. -/
@[expose]
def halfLineLe (n : ℕ) (b : ℤ) : Set ℤ :=
  {x ∈ lineCoords n | x ≤ b}

/-- Definitional expansion of `halfLineLe`. -/
theorem halfLineLe_def (n : ℕ) (b : ℤ) : halfLineLe n b = {x ∈ lineCoords n | x ≤ b} := by rfl

/-- Membership characterization for `halfLineLe`. -/
@[simp, grind =]
theorem mem_halfLineLe_iff {n : ℕ} {b x : ℤ} :
    x ∈ halfLineLe n b ↔ x ∈ lineCoords n ∧ x ≤ b := by exact Iff.rfl

/-- At $b = 0$, `halfLineLe n 0` is `halfLineNeg n`. -/
@[simp]
theorem halfLineLe_zero (n : ℕ) : halfLineLe n 0 = halfLineNeg n := by rfl

/-- `halfLineLe n b` is a subset of `lineCoords n`. -/
theorem halfLineLe_subset_lineCoords (n : ℕ) (b : ℤ) : halfLineLe n b ⊆ lineCoords n :=
  fun _ h ↦ h.1

/-- Monotonicity of `halfLineLe n b` in the upper bound $b$. -/
theorem halfLineLe_mono {n : ℕ} {b₁ b₂ : ℤ} (h : b₁ ≤ b₂) :
    halfLineLe n b₁ ⊆ halfLineLe n b₂ :=
  fun _ hx ↦ ⟨hx.1, hx.2.trans h⟩

/-- Every `halfLineLe n b` is infinite. -/
theorem infinite_halfLineLe (n : ℕ) (b : ℤ) : (halfLineLe n b).Infinite := by
  let b₀ : ℤ := if Even (b + (n : ℤ)) then b else b - 1
  have hb₀ : b₀ ∈ lineCoords n := by
    dsimp [b₀]; split_ifs with h
    · exact h
    · rw [Int.not_even_iff_odd] at h; obtain ⟨k, hk⟩ := h; exact ⟨k, by omega⟩
  have hb₀_le : b₀ ≤ b := by dsimp [b₀]; split_ifs <;> omega
  have hinj : Function.Injective (fun k : ℕ ↦ b₀ - 2 * (k : ℤ)) := fun i j hij ↦ by
    dsimp at hij
    have : (i : ℤ) = (j : ℤ) := by linarith
    exact Int.ofNat.inj this
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨(sub_two_mul_mem_lineCoords_iff (k : ℤ)).mpr hb₀, ?_⟩
  have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
  linarith

/-- Every `halfLineLe n b` is not bounded from below. -/
theorem not_bddBelow_halfLineLe (n : ℕ) (b : ℤ) : ¬ BddBelow (halfLineLe n b) := by
  rintro ⟨L, hL⟩
  let b₀ : ℤ := if Even (b + (n : ℤ)) then b else b - 1
  have hb₀ : b₀ ∈ lineCoords n := by
    dsimp [b₀]; split_ifs with h
    · exact h
    · rw [Int.not_even_iff_odd] at h; obtain ⟨k, hk⟩ := h; exact ⟨k, by omega⟩
  let k : ℕ := (b₀ - L).toNat + 1
  have hmem : b₀ - 2 * (k : ℤ) ∈ halfLineLe n b :=
    ⟨(sub_two_mul_mem_lineCoords_iff (k : ℤ)).mpr hb₀, by dsimp [b₀]; split_ifs <;> omega⟩
  have hle := hL hmem
  omega

/-- Every `halfLineLe n b` is bounded from above by $b$. -/
theorem bddAbove_halfLineLe (n : ℕ) (b : ℤ) : BddAbove (halfLineLe n b) :=
  ⟨b, fun _ hx ↦ hx.2⟩

/-- Negation maps `halfLineNeg n` onto `halfLinePos n`. -/
theorem image_neg_halfLineNeg (n : ℕ) : Neg.neg '' halfLineNeg n = halfLinePos n := by
  ext x
  simp only [Set.mem_image, mem_halfLineNeg_iff, mem_halfLinePos_iff]
  exact ⟨fun ⟨y, ⟨hy1, hy2⟩, hyx⟩ ↦ ⟨hyx ▸ neg_mem_lineCoords_iff.mpr hy1, by omega⟩,
    fun ⟨hx1, hx2⟩ ↦ ⟨-x, ⟨neg_mem_lineCoords_iff.mpr hx1, by omega⟩, neg_neg x⟩⟩

/-- Negation maps `halfLinePos n` onto `halfLineNeg n`. -/
theorem image_neg_halfLinePos (n : ℕ) : Neg.neg '' halfLinePos n = halfLineNeg n := by
  ext x
  simp only [Set.mem_image, mem_halfLinePos_iff, mem_halfLineNeg_iff]
  exact ⟨fun ⟨y, ⟨hy1, hy2⟩, hyx⟩ ↦ ⟨hyx ▸ neg_mem_lineCoords_iff.mpr hy1, by omega⟩,
    fun ⟨hx1, hx2⟩ ↦ ⟨-x, ⟨neg_mem_lineCoords_iff.mpr hx1, by omega⟩, neg_neg x⟩⟩

/-- When $b \in H_m$, translating $H_0^-$ by $b$ yields $H_m^b$. -/
theorem image_add_halfLineNeg_zero {m : ℕ} {b : ℤ} (hb : b ∈ lineCoords m) :
    (· + b) '' halfLineNeg 0 = halfLineLe m b := by
  ext x
  simp only [Set.mem_image, mem_halfLineNeg_iff, mem_halfLineLe_iff, mem_lineCoords_iff,
    Nat.cast_zero, add_zero]
  refine ⟨fun ⟨y, ⟨hy1, hy2⟩, hyx⟩ ↦ ?_, fun ⟨hx1, hx2⟩ ↦ ?_⟩
  · subst hyx
    obtain ⟨k₁, hk₁⟩ := hy1; obtain ⟨k₂, hk₂⟩ := hb
    exact ⟨⟨k₁ + k₂, by omega⟩, by omega⟩
  · refine ⟨x - b, ⟨?_, by omega⟩, by omega⟩
    obtain ⟨k₁, hk₁⟩ := hx1; obtain ⟨k₂, hk₂⟩ := hb
    exact ⟨k₁ - k₂, by omega⟩

/-- Reachable coordinate set $\zeta_{m, n}(A) = \{x \in H_n \mid (A, m) \to_\eta (x, n)\}$. -/
@[expose]
def reachSet (η : EvenLatticeSite → Bool) (m n : ℕ) (A : Set ℤ) : Set ℤ :=
  {x : ℤ | ∃ hx : Even (x + (n : ℤ)), ∃ a ∈ A, ∃ ha : Even (a + (m : ℤ)),
    HasOrientedSitePath η ⟨(a, m), ha⟩ ⟨(x, n), hx⟩}

/-- Definitional expansion of `reachSet`. -/
theorem reachSet_def (η : EvenLatticeSite → Bool) (m n : ℕ) (A : Set ℤ) :
    reachSet η m n A =
      {x : ℤ | ∃ hx : Even (x + (n : ℤ)), ∃ a ∈ A, ∃ ha : Even (a + (m : ℤ)),
        HasOrientedSitePath η ⟨(a, m), ha⟩ ⟨(x, n), hx⟩} := by rfl

/-- Membership characterization for `reachSet`. -/
@[simp, grind =]
theorem mem_reachSet_iff {η : EvenLatticeSite → Bool} {m n : ℕ} {A : Set ℤ} {x : ℤ} :
    x ∈ reachSet η m n A ↔
      ∃ hx : Even (x + (n : ℤ)), ∃ a ∈ A, ∃ ha : Even (a + (m : ℤ)),
        HasOrientedSitePath η ⟨(a, m), ha⟩ ⟨(x, n), hx⟩ := by exact Iff.rfl

/-- Reachable coordinate set from height $0$: $\zeta_n(A) = \zeta_{0, n}(A)$. -/
@[expose]
def reachSetFromZero (η : EvenLatticeSite → Bool) (n : ℕ) (A : Set ℤ) : Set ℤ :=
  reachSet η 0 n A

/-- Definitional expansion of `reachSetFromZero`. -/
theorem reachSetFromZero_def (η : EvenLatticeSite → Bool) (n : ℕ) (A : Set ℤ) :
    reachSetFromZero η n A = reachSet η 0 n A := by rfl

/-- Every element of `reachSet η m n A` lies in `lineCoords n`. -/
theorem reachSet_subset_lineCoords (η : EvenLatticeSite → Bool) (m n : ℕ) (A : Set ℤ) :
    reachSet η m n A ⊆ lineCoords n :=
  fun _ ⟨hx, _⟩ ↦ hx

/-- At equal heights $m = n$, `reachSet η m m A = A ∩ lineCoords m`. -/
@[simp]
theorem reachSet_self (η : EvenLatticeSite → Bool) (m : ℕ) (A : Set ℤ) :
    reachSet η m m A = A ∩ lineCoords m := by
  ext x
  simp only [mem_reachSet_iff, Set.mem_inter_iff, mem_lineCoords_iff]
  refine ⟨fun ⟨hx, a, haA, ha, hp⟩ ↦ ?_, fun ⟨hxA, hx⟩ ↦ ⟨hx, x, hxA, hx, .refl _⟩⟩
  have h1 := hp.abs_sub_fst_le
  dsimp at h1
  have hax : a = x := by rw [abs_le] at h1; omega
  exact ⟨hax ▸ haA, hx⟩

/-- For $n < m$, `reachSet η m n A = ∅`. -/
theorem reachSet_eq_empty_of_gt (η : EvenLatticeSite → Bool) {m n : ℕ} (h : n < m) (A : Set ℤ) :
    reachSet η m n A = ∅ := by
  ext x
  simp only [mem_reachSet_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, _, _, _, hp⟩
  have hle := hp.snd_le
  dsimp at hle; omega

/-- Monotonicity of `reachSet` in the initial set $A$. -/
theorem reachSet_mono_set (η : EvenLatticeSite → Bool) (m n : ℕ) {A B : Set ℤ} (hAB : A ⊆ B) :
    reachSet η m n A ⊆ reachSet η m n B :=
  fun _ ⟨hx, a, haA, ha, hp⟩ ↦ ⟨hx, a, hAB haA, ha, hp⟩

/-- Monotonicity of `reachSet` in the site configuration $\eta$. -/
theorem reachSet_mono_config {η η' : EvenLatticeSite → Bool} (h : η ≤ η') (m n : ℕ) (A : Set ℤ) :
    reachSet η m n A ⊆ reachSet η' m n A :=
  fun _ ⟨hx, a, haA, ha, hp⟩ ↦ ⟨hx, a, haA, ha, hp.mono h⟩

/-- `reachSet` commutes with binary unions. -/
theorem reachSet_union (η : EvenLatticeSite → Bool) (m n : ℕ) (A B : Set ℤ) :
    reachSet η m n (A ∪ B) = reachSet η m n A ∪ reachSet η m n B := by
  ext x
  simp only [mem_reachSet_iff, Set.mem_union]
  exact ⟨fun ⟨hx, a, haAB, ha, hp⟩ ↦ haAB.elim
      (fun haA ↦ .inl ⟨hx, a, haA, ha, hp⟩) (fun haB ↦ .inr ⟨hx, a, haB, ha, hp⟩),
    fun h ↦ h.elim (fun ⟨hx, a, haA, ha, hp⟩ ↦ ⟨hx, a, .inl haA, ha, hp⟩)
      (fun ⟨hx, a, haB, ha, hp⟩ ↦ ⟨hx, a, .inr haB, ha, hp⟩)⟩

private lemma exists_mid_of_hasOrientedSitePath {η : EvenLatticeSite → Bool}
    {z w : EvenLatticeSite} (h : HasOrientedSitePath η z w) {k : ℕ}
    (hzk : z.1.2 ≤ k) (hkw : k ≤ w.1.2) :
    ∃ u : EvenLatticeSite, u.1.2 = k ∧ HasOrientedSitePath η z u ∧ HasOrientedSitePath η u w := by
  induction h with
  | refl z =>
    exact ⟨z, le_antisymm hzk hkw, .refl z, .refl z⟩
  | @step z v w hs hv hr ih =>
    rcases eq_or_lt_of_le hzk with rfl | hlt
    · exact ⟨z, rfl, .refl z, .step hs hv hr⟩
    · have hvk : v.1.2 ≤ k := by have := hs.snd_eq; omega
      obtain ⟨u, huk, hvu, huw⟩ := ih hvk hkw
      exact ⟨u, huk, .step hs hv hvu, huw⟩

/-- Semigroup property of `reachSet`: for $m \le k \le n$,
$\zeta_{m, n}(A) = \zeta_{k, n}(\zeta_{m, k}(A))$. -/
theorem reachSet_comp (η : EvenLatticeSite → Bool) {m k n : ℕ} (hmk : m ≤ k) (hkn : k ≤ n)
    (A : Set ℤ) :
    reachSet η m n A = reachSet η k n (reachSet η m k A) := by
  ext x
  simp only [mem_reachSet_iff]
  refine ⟨fun ⟨hx, a, haA, ha, hp⟩ ↦ ?_, fun ⟨hx, y, ⟨hy, a, haA, ha, hp₁⟩, _, hp₂⟩ ↦ ?_⟩
  · obtain ⟨u, huk, h1, h2⟩ := exists_mid_of_hasOrientedSitePath hp hmk hkn
    have hu_ev : Even (u.1.1 + (k : ℤ)) := huk ▸ u.2
    have h1' : HasOrientedSitePath η ⟨(a, m), ha⟩ ⟨(u.1.1, k), hu_ev⟩ := by
      have hu_eq : (⟨(u.1.1, k), hu_ev⟩ : EvenLatticeSite) = u := EvenLatticeSite.ext rfl huk.symm
      rw [hu_eq]; exact h1
    have h2' : HasOrientedSitePath η ⟨(u.1.1, k), hu_ev⟩ ⟨(x, n), hx⟩ := by
      have hu_eq : (⟨(u.1.1, k), hu_ev⟩ : EvenLatticeSite) = u := EvenLatticeSite.ext rfl huk.symm
      rw [hu_eq]; exact h2
    exact ⟨hx, u.1.1, ⟨hu_ev, a, haA, ha, h1'⟩, hu_ev, h2'⟩
  · exact ⟨hx, a, haA, ha, hp₁.trans hp₂⟩

/-- `reachSet η m n A` depends on $\eta$ only at heights strictly above $m$ and at most $n$. -/
theorem reachSet_congr_of_Ioc {η₁ η₂ : EvenLatticeSite → Bool} {m n : ℕ}
    (heq : ∀ z : EvenLatticeSite, m < z.1.2 → z.1.2 ≤ n → η₁ z = η₂ z) (A : Set ℤ) :
    reachSet η₁ m n A = reachSet η₂ m n A := by
  have haux : ∀ {ξ₁ ξ₂ : EvenLatticeSite → Bool},
      (∀ z : EvenLatticeSite, m < z.1.2 → z.1.2 ≤ n → ξ₁ z = ξ₂ z) →
      ∀ {u w : EvenLatticeSite}, m ≤ u.1.2 → w.1.2 = n →
        HasOrientedSitePath ξ₁ u w → HasOrientedSitePath ξ₂ u w := by
    intro ξ₁ ξ₂ h u w hum hwn hp
    induction hp with
    | refl _ => exact .refl _
    | @step a v b hs hv hr ih =>
      have hvm : m < v.1.2 := by have := hs.snd_eq; omega
      have hvn : v.1.2 ≤ n := hwn ▸ hr.snd_le
      exact .step hs (h v hvm hvn ▸ hv) (ih hvm.le hwn)
  ext x
  simp only [mem_reachSet_iff]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun _ ↦ ⟨haux heq le_rfl rfl,
      haux (fun z h1 h2 ↦ (heq z h1 h2).symm) le_rfl rfl⟩

/-- Coordinate cone bound on `reachSet`: if $x \in \zeta_{m, n}(A)$, then $|x - a| \le n - m$ for
some $a \in A \cap H_m$. -/
theorem exists_abs_sub_le_of_mem_reachSet {η : EvenLatticeSite → Bool} {m n : ℕ} {A : Set ℤ}
    {x : ℤ} (hx : x ∈ reachSet η m n A) :
    ∃ a ∈ A, a ∈ lineCoords m ∧ |x - a| ≤ (n : ℤ) - (m : ℤ) := by
  obtain ⟨_, a, haA, ha, hp⟩ := hx
  exact ⟨a, haA, ha, hp.abs_sub_fst_le⟩

/-- Whenever $A$ is bounded above, `reachSet η m n A` is bounded above. -/
theorem bddAbove_reachSet_of_bddAbove (η : EvenLatticeSite → Bool) (m n : ℕ) {A : Set ℤ}
    (hA : BddAbove A) : BddAbove (reachSet η m n A) := by
  obtain ⟨M, hM⟩ := hA
  refine ⟨M + ((n : ℤ) - (m : ℤ)), fun x hx ↦ ?_⟩
  obtain ⟨a, haA, _, habs⟩ := exists_abs_sub_le_of_mem_reachSet hx
  have haM := hM haA
  rw [abs_le] at habs; omega

/-- Upper bound $x \le b + (n - m)$ for every $x \in \zeta_{m, n}(H_m^b)$. -/
theorem le_add_sub_of_mem_reachSet_halfLineLe {η : EvenLatticeSite → Bool} {m n : ℕ} {b x : ℤ}
    (hx : x ∈ reachSet η m n (halfLineLe m b)) :
    x ≤ b + ((n : ℤ) - (m : ℤ)) := by
  obtain ⟨a, ⟨_, hab⟩, _, habs⟩ := exists_abs_sub_le_of_mem_reachSet hx
  rw [abs_le] at habs; omega

/-- `reachSet η m n (halfLineLe m b)` is always bounded above. -/
theorem bddAbove_reachSet_halfLineLe (η : EvenLatticeSite → Bool) (m n : ℕ) (b : ℤ) :
    BddAbove (reachSet η m n (halfLineLe m b)) :=
  ⟨b + ((n : ℤ) - (m : ℤ)), fun _ hx ↦ le_add_sub_of_mem_reachSet_halfLineLe hx⟩

/-- Lower bound $-n \le x$ for every $x \in \zeta_n(H_0^+)$. -/
theorem neg_le_of_mem_reachSetFromZero_halfLinePos {η : EvenLatticeSite → Bool} {n : ℕ} {x : ℤ}
    (hx : x ∈ reachSetFromZero η n (halfLinePos 0)) :
    -(n : ℤ) ≤ x := by
  obtain ⟨a, ⟨_, ha0⟩, _, habs⟩ := exists_abs_sub_le_of_mem_reachSet hx
  rw [abs_le] at habs; omega

/-- `reachSetFromZero η n (halfLinePos 0)` is always bounded below. -/
theorem bddBelow_reachSetFromZero_halfLinePos (η : EvenLatticeSite → Bool) (n : ℕ) :
    BddBelow (reachSetFromZero η n (halfLinePos 0)) :=
  ⟨-(n : ℤ), fun _ hx ↦ neg_le_of_mem_reachSetFromZero_halfLinePos hx⟩

private lemma hasOrientedSitePath_comp_iff {f : EvenLatticeSite → EvenLatticeSite}
    (hf : Function.Injective f)
    (hstep : ∀ z w, EvenOrientedStep (f z) (f w) ↔ EvenOrientedStep z w)
    (him : ∀ z u, EvenOrientedStep (f z) u → ∃ v, f v = u)
    (η : EvenLatticeSite → Bool) {a c : EvenLatticeSite} :
    HasOrientedSitePath (η ∘ f) a c ↔ HasOrientedSitePath η (f a) (f c) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | refl _ => exact .refl _
    | step hs hu _ ih => exact .step ((hstep _ _).mpr hs) hu ih
  · generalize hfa : f a = fa, hfc : f c = fc at h
    induction h generalizing a c with
    | refl _ =>
      obtain rfl := hf (hfa.trans hfc.symm)
      exact .refl _
    | @step _ u _ hs hu _ ih =>
      subst hfa
      obtain ⟨v, rfl⟩ := him a u hs
      exact .step ((hstep a v).mp hs) hu (ih rfl hfc)

private lemma exists_shiftEvenSite_of_step (b : ℤ) (m : ℕ) (hb : Even (b + (m : ℤ)))
    (z u : EvenLatticeSite) (hs : EvenOrientedStep (shiftEvenSite b m hb z) u) :
    ∃ v : EvenLatticeSite, shiftEvenSite b m hb v = u := by
  have h2 := hs.snd_eq
  rw [shiftEvenSite_snd] at h2
  have hev : Even ((u.1.1 - b) + ((z.1.2 + 1 : ℕ) : ℤ)) := by
    obtain ⟨k₁, hk₁⟩ := u.2; obtain ⟨k₂, hk₂⟩ := hb
    exact ⟨k₁ - k₂, by push_cast at *; omega⟩
  refine ⟨⟨(u.1.1 - b, z.1.2 + 1), hev⟩, EvenLatticeSite.ext ?_ ?_⟩
  · change u.1.1 - b + b = u.1.1; omega
  · change z.1.2 + 1 + m = u.1.2; omega

/-- Spatial reflection equivariance of `reachSet`. -/
theorem reachSet_reflectEvenSite (η : EvenLatticeSite → Bool) (m n : ℕ) (A : Set ℤ) :
    reachSet (η ∘ reflectEvenSite) m n A = Neg.neg '' reachSet η m n (Neg.neg '' A) := by
  have hpath := fun a c ↦ hasOrientedSitePath_comp_iff reflectEvenSite_involutive.injective
    (fun _ _ ↦ evenOrientedStep_reflectEvenSite_iff)
    (fun _ u _ ↦ ⟨reflectEvenSite u, reflectEvenSite_reflectEvenSite u⟩) η (a := a) (c := c)
  ext x
  simp only [mem_reachSet_iff, Set.mem_image]
  refine ⟨fun ⟨hx, a, haA, ha, hp⟩ ↦ ?_, fun ⟨y, ⟨hy, b, ⟨a, haA, hab⟩, hb, hp⟩, hyx⟩ ↦ ?_⟩
  · have hnx : Even (-x + (n : ℤ)) := neg_mem_lineCoords_iff.mpr hx
    have hna : Even (-a + (m : ℤ)) := neg_mem_lineCoords_iff.mpr ha
    exact ⟨-x, ⟨hnx, -a, ⟨a, haA, rfl⟩, hna, (hpath ⟨(a, m), ha⟩ ⟨(x, n), hx⟩).mp hp⟩, neg_neg x⟩
  · subst hab; subst hyx
    have hny : Even (-y + (n : ℤ)) := neg_mem_lineCoords_iff.mpr hy
    have ha : Even (a + (m : ℤ)) := neg_mem_lineCoords_iff.mp hb
    refine ⟨hny, a, haA, ha, (hpath ⟨(a, m), ha⟩ ⟨(-y, n), hny⟩).mpr ?_⟩
    have h1 : reflectEvenSite ⟨(a, m), ha⟩ = ⟨(-a, m), hb⟩ := EvenLatticeSite.ext rfl rfl
    have h2 : reflectEvenSite ⟨(-y, n), hny⟩ = ⟨(y, n), hy⟩ :=
      EvenLatticeSite.ext (by change - -y = y; ring) rfl
    rwa [h1, h2]

/-- Space-time shift equivariance of `reachSet`: for $b \in H_m$,
$(\cdot + b)''\,\zeta_{i, j}^{\eta \circ \theta_{b, m}}(A) =
\zeta_{i + m, j + m}^\eta((\cdot + b)''\,A)$. -/
theorem image_add_reachSet_shiftEvenSite (η : EvenLatticeSite → Bool) (b : ℤ) (m : ℕ)
    (hb : Even (b + (m : ℤ))) (i j : ℕ) (A : Set ℤ) :
    (· + b) '' reachSet (η ∘ shiftEvenSite b m hb) i j A =
      reachSet η (i + m) (j + m) ((· + b) '' A) := by
  have hpath := fun a c ↦ hasOrientedSitePath_comp_iff (shiftEvenSite_injective b m hb)
    (fun _ _ ↦ evenOrientedStep_shiftEvenSite_iff b m hb)
    (exists_shiftEvenSite_of_step b m hb) η (a := a) (c := c)
  ext x
  simp only [Set.mem_image, mem_reachSet_iff]
  refine ⟨fun ⟨y, ⟨hy, a, haA, ha, hp⟩, hyx⟩ ↦ ?_,
    fun ⟨hx, c, ⟨a, haA, hac⟩, hc, hp⟩ ↦ ?_⟩
  · subst hyx
    have hxb : Even ((y + b) + ((j + m : ℕ) : ℤ)) := (shiftEvenSite b m hb ⟨(y, j), hy⟩).2
    have hab : Even ((a + b) + ((i + m : ℕ) : ℤ)) := (shiftEvenSite b m hb ⟨(a, i), ha⟩).2
    exact ⟨hxb, a + b, ⟨a, haA, rfl⟩, hab, (hpath ⟨(a, i), ha⟩ ⟨(y, j), hy⟩).mp hp⟩
  · subst hac
    have hy : Even ((x - b) + (j : ℤ)) := by
      obtain ⟨k₁, hk₁⟩ := hx; obtain ⟨k₂, hk₂⟩ := hb; exact ⟨k₁ - k₂, by push_cast at *; omega⟩
    have ha : Even (a + (i : ℤ)) := by
      obtain ⟨k₁, hk₁⟩ := hc; obtain ⟨k₂, hk₂⟩ := hb; exact ⟨k₁ - k₂, by push_cast at *; omega⟩
    refine ⟨x - b, ⟨hy, a, haA, ha, (hpath ⟨(a, i), ha⟩ ⟨(x - b, j), hy⟩).mpr ?_⟩, by omega⟩
    have h1 : shiftEvenSite b m hb ⟨(a, i), ha⟩ = ⟨(a + b, i + m), hc⟩ :=
      EvenLatticeSite.ext rfl rfl
    have h2 : shiftEvenSite b m hb ⟨(x - b, j), hy⟩ = ⟨(x, j + m), hx⟩ :=
      EvenLatticeSite.ext (by change x - b + b = x; omega) rfl
    rwa [h1, h2]

/-- Extended-real maximum $\max \zeta_{m, n}(A) \in [-\infty, +\infty]$ with
$\max \emptyset = \bot = -\infty$. -/
@[expose]
noncomputable def maxReachEReal (η : EvenLatticeSite → Bool) (m n : ℕ) (A : Set ℤ) : EReal :=
  sSup ((fun x : ℤ ↦ ((x : ℝ) : EReal)) '' reachSet η m n A)

/-- Definitional expansion of `maxReachEReal`. -/
theorem maxReachEReal_def (η : EvenLatticeSite → Bool) (m n : ℕ) (A : Set ℤ) :
    maxReachEReal η m n A = sSup ((fun x : ℤ ↦ ((x : ℝ) : EReal)) '' reachSet η m n A) := by rfl

/-- Extended-real right edge $r_n = \max \zeta_n(H_0^-) \in [-\infty, n]$. -/
@[expose]
noncomputable def rightEdgeEReal (η : EvenLatticeSite → Bool) (n : ℕ) : EReal :=
  sSup ((fun x : ℤ ↦ ((x : ℝ) : EReal)) '' reachSetFromZero η n (halfLineNeg 0))

/-- Definitional expansion of `rightEdgeEReal`. -/
theorem rightEdgeEReal_def (η : EvenLatticeSite → Bool) (n : ℕ) :
    rightEdgeEReal η n =
      sSup ((fun x : ℤ ↦ ((x : ℝ) : EReal)) '' reachSetFromZero η n (halfLineNeg 0)) := by rfl

/-- Extended-real left edge $\ell_n = \min \zeta_n(H_0^+) \in [-n, +\infty]$. -/
noncomputable def leftEdgeEReal (η : EvenLatticeSite → Bool) (n : ℕ) : EReal :=
  sInf ((fun x : ℤ ↦ ((x : ℝ) : EReal)) '' reachSetFromZero η n (halfLinePos 0))

/-- Definitional expansion of `leftEdgeEReal`. -/
theorem leftEdgeEReal_def (η : EvenLatticeSite → Bool) (n : ℕ) :
    leftEdgeEReal η n =
      sInf ((fun x : ℤ ↦ ((x : ℝ) : EReal)) '' reachSetFromZero η n (halfLinePos 0)) := by rfl

/-- Guarded integer maximum of $\zeta_{m, n}(H_m^b)$, equal to `sSup` when nonempty and falling
back to $b - (n - m)$ when empty so parity in $H_n$ and cone upper bounds hold unconditionally. -/
noncomputable def maxReachInt (η : EvenLatticeSite → Bool) (m n : ℕ) (b : ℤ) : ℤ :=
  @ite ℤ ((reachSet η m n (halfLineLe m b)).Nonempty ∧
    BddAbove (reachSet η m n (halfLineLe m b))) (Classical.propDecidable _)
    (sSup (reachSet η m n (halfLineLe m b))) (b - ((n : ℤ) - (m : ℤ)))

/-- Definitional expansion of `maxReachInt`. -/
theorem maxReachInt_def (η : EvenLatticeSite → Bool) (m n : ℕ) (b : ℤ) :
    maxReachInt η m n b =
      @ite ℤ ((reachSet η m n (halfLineLe m b)).Nonempty ∧
        BddAbove (reachSet η m n (halfLineLe m b))) (Classical.propDecidable _)
        (sSup (reachSet η m n (halfLineLe m b))) (b - ((n : ℤ) - (m : ℤ))) := by rfl

/-- When $\zeta_{m, n}(H_m^b)$ is nonempty, `maxReachInt η m n b` equals its `sSup`. -/
theorem maxReachInt_of_nonempty {η : EvenLatticeSite → Bool} {m n : ℕ} {b : ℤ}
    (hne : (reachSet η m n (halfLineLe m b)).Nonempty) :
    maxReachInt η m n b = sSup (reachSet η m n (halfLineLe m b)) := by
  rw [maxReachInt_def]
  split_ifs with h
  · rfl
  · exact (h ⟨hne, bddAbove_reachSet_halfLineLe η m n b⟩).elim

/-- When $\zeta_{m, n}(H_m^b) = \emptyset$, `maxReachInt η m n b` equals $b - (n - m)$. -/
theorem maxReachInt_of_eq_empty {η : EvenLatticeSite → Bool} {m n : ℕ} {b : ℤ}
    (he : reachSet η m n (halfLineLe m b) = ∅) :
    maxReachInt η m n b = b - ((n : ℤ) - (m : ℤ)) := by
  rw [maxReachInt_def]
  split_ifs with h
  · exfalso; obtain ⟨hne, _⟩ := h; rw [he] at hne; exact Set.not_nonempty_empty hne
  · rfl

/-- Guarded integer right edge $r_n$ starting from $H_0^-$. -/
@[expose]
noncomputable def rightEdgeInt (η : EvenLatticeSite → Bool) (n : ℕ) : ℤ :=
  maxReachInt η 0 n 0

/-- Definitional expansion of `rightEdgeInt`. -/
theorem rightEdgeInt_def (η : EvenLatticeSite → Bool) (n : ℕ) :
    rightEdgeInt η n = maxReachInt η 0 n 0 := by rfl

/-- Guarded integer left edge $\ell_n$ starting from $H_0^+$, equal to `sInf` when nonempty and
falling back to $n$ when empty. -/
noncomputable def leftEdgeInt (η : EvenLatticeSite → Bool) (n : ℕ) : ℤ :=
  @ite ℤ ((reachSetFromZero η n (halfLinePos 0)).Nonempty ∧
      BddBelow (reachSetFromZero η n (halfLinePos 0))) (Classical.propDecidable _)
    (sInf (reachSetFromZero η n (halfLinePos 0))) (n : ℤ)

/-- Definitional expansion of `leftEdgeInt`. -/
theorem leftEdgeInt_def (η : EvenLatticeSite → Bool) (n : ℕ) :
    leftEdgeInt η n =
      @ite ℤ ((reachSetFromZero η n (halfLinePos 0)).Nonempty ∧
        BddBelow (reachSetFromZero η n (halfLinePos 0))) (Classical.propDecidable _)
        (sInf (reachSetFromZero η n (halfLinePos 0))) (n : ℤ) := by rfl

/-- When $\zeta_n(H_0^+)$ is nonempty, `leftEdgeInt η n` equals its `sInf`. -/
theorem leftEdgeInt_of_nonempty {η : EvenLatticeSite → Bool} {n : ℕ}
    (hne : (reachSetFromZero η n (halfLinePos 0)).Nonempty) :
    leftEdgeInt η n = sInf (reachSetFromZero η n (halfLinePos 0)) := by
  rw [leftEdgeInt_def]
  split_ifs with h
  · rfl
  · exact (h ⟨hne, bddBelow_reachSetFromZero_halfLinePos η n⟩).elim

/-- When $\zeta_n(H_0^+) = \emptyset$, `leftEdgeInt η n = n`. -/
theorem leftEdgeInt_of_eq_empty {η : EvenLatticeSite → Bool} {n : ℕ}
    (he : reachSetFromZero η n (halfLinePos 0) = ∅) :
    leftEdgeInt η n = (n : ℤ) := by
  rw [leftEdgeInt_def]
  split_ifs with h
  · exfalso; obtain ⟨hne, _⟩ := h; rw [he] at hne; exact Set.not_nonempty_empty hne
  · rfl

/-- Whenever $b \in H_m$, `maxReachInt η m n b ∈ lineCoords n` holds unconditionally. -/
theorem maxReachInt_mem_lineCoords (η : EvenLatticeSite → Bool) (m n : ℕ) {b : ℤ}
    (hb : b ∈ lineCoords m) :
    maxReachInt η m n b ∈ lineCoords n := by
  by_cases hne : (reachSet η m n (halfLineLe m b)).Nonempty
  · rw [maxReachInt_of_nonempty hne]
    exact reachSet_subset_lineCoords η m n _
      (Int.csSup_mem hne (bddAbove_reachSet_halfLineLe η m n b))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [maxReachInt_of_eq_empty hne, mem_lineCoords_iff]
    obtain ⟨k, hk⟩ := hb
    exact ⟨k, by omega⟩

/-- `rightEdgeInt η n ∈ lineCoords n` holds unconditionally for all $\eta$ and $n$. -/
theorem rightEdgeInt_mem_lineCoords (η : EvenLatticeSite → Bool) (n : ℕ) :
    rightEdgeInt η n ∈ lineCoords n :=
  maxReachInt_mem_lineCoords η 0 n zero_mem_lineCoords_zero

/-- Deterministic upper bound `maxReachInt η m n b ≤ b + (n - m)` for $m \le n$. -/
theorem maxReachInt_le (η : EvenLatticeSite → Bool) {m n : ℕ} (hmn : m ≤ n) (b : ℤ) :
    maxReachInt η m n b ≤ b + ((n : ℤ) - (m : ℤ)) := by
  by_cases hne : (reachSet η m n (halfLineLe m b)).Nonempty
  · rw [maxReachInt_of_nonempty hne]
    exact csSup_le hne fun _ hx ↦ le_add_sub_of_mem_reachSet_halfLineLe hx
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [maxReachInt_of_eq_empty hne]; omega

/-- Deterministic upper bound `rightEdgeInt η n ≤ n` for all $\eta$ and $n$. -/
theorem rightEdgeInt_le (η : EvenLatticeSite → Bool) (n : ℕ) :
    rightEdgeInt η n ≤ (n : ℤ) := by
  simpa [rightEdgeInt_def] using maxReachInt_le η (Nat.zero_le n) 0

/-- Deterministic lower bound `-n ≤ leftEdgeInt η n` for all $\eta$ and $n$. -/
theorem neg_le_leftEdgeInt (η : EvenLatticeSite → Bool) (n : ℕ) :
    -(n : ℤ) ≤ leftEdgeInt η n := by
  by_cases hne : (reachSetFromZero η n (halfLinePos 0)).Nonempty
  · rw [leftEdgeInt_of_nonempty hne]
    exact le_csInf hne fun _ hx ↦ neg_le_of_mem_reachSetFromZero_halfLinePos hx
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [leftEdgeInt_of_eq_empty hne]; omega

/-- At $m = n$ and $b \in H_m$, `maxReachInt η m m b = b`. -/
@[simp]
theorem maxReachInt_self_of_mem (η : EvenLatticeSite → Bool) (m : ℕ) {b : ℤ}
    (hb : b ∈ lineCoords m) :
    maxReachInt η m m b = b := by
  have hmem : b ∈ reachSet η m m (halfLineLe m b) := by
    rw [reachSet_self]; exact ⟨⟨hb, le_rfl⟩, hb⟩
  rw [maxReachInt_of_nonempty ⟨b, hmem⟩]
  refine le_antisymm (csSup_le ⟨b, hmem⟩ fun _ hx ↦ by
      have := le_add_sub_of_mem_reachSet_halfLineLe hx; omega)
    (le_csSup (bddAbove_reachSet_halfLineLe η m m b) hmem)

/-- Initial value $r_0 = 0$ of `rightEdgeInt`. -/
@[simp]
theorem rightEdgeInt_zero (η : EvenLatticeSite → Bool) : rightEdgeInt η 0 = 0 :=
  maxReachInt_self_of_mem η 0 zero_mem_lineCoords_zero

/-- Initial value $\ell_0 = 0$ of `leftEdgeInt`. -/
@[simp]
theorem leftEdgeInt_zero (η : EvenLatticeSite → Bool) : leftEdgeInt η 0 = 0 := by
  have hmem : (0 : ℤ) ∈ reachSetFromZero η 0 (halfLinePos 0) := by
    rw [reachSetFromZero_def, reachSet_self]; exact ⟨⟨zero_mem_lineCoords_zero, le_rfl⟩, by simp⟩
  rw [leftEdgeInt_of_nonempty ⟨0, hmem⟩]
  refine le_antisymm (csInf_le (bddBelow_reachSetFromZero_halfLinePos η 0) hmem)
    (le_csInf ⟨0, hmem⟩ fun x hx ↦ ?_)
  rw [reachSetFromZero_def, reachSet_self] at hx
  exact hx.1.2

/-- When $\zeta_{m, n}(A)$ is nonempty and $A$ is bounded above, `maxReachEReal` coincides with
`(sSup (reachSet η m n A) : EReal)`. -/
theorem maxReachEReal_eq_coe_csSup {η : EvenLatticeSite → Bool} {m n : ℕ} {A : Set ℤ}
    (hA : BddAbove A) (hne : (reachSet η m n A).Nonempty) :
    maxReachEReal η m n A = (((sSup (reachSet η m n A) : ℤ) : ℝ) : EReal) := by
  have hbdd := bddAbove_reachSet_of_bddAbove η m n hA
  rw [maxReachEReal_def]
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (Int.cast_le.mpr (le_csSup hbdd hx))
  · exact le_sSup ⟨sSup (reachSet η m n A), Int.csSup_mem hne hbdd, rfl⟩

/-- When $\zeta_{m, n}(H_m^b)$ is nonempty, `maxReachEReal` coincides with
`(maxReachInt η m n b : EReal)`. -/
theorem maxReachEReal_halfLineLe_eq_coe_maxReachInt {η : EvenLatticeSite → Bool} {m n : ℕ} {b : ℤ}
    (hne : (reachSet η m n (halfLineLe m b)).Nonempty) :
    maxReachEReal η m n (halfLineLe m b) = ((maxReachInt η m n b : ℝ) : EReal) := by
  rw [maxReachInt_of_nonempty hne]
  exact maxReachEReal_eq_coe_csSup (bddAbove_halfLineLe m b) hne

/-- When $\zeta_n(H_0^-)$ is nonempty, `rightEdgeEReal η n = (rightEdgeInt η n : EReal)`. -/
theorem rightEdgeEReal_eq_coe_rightEdgeInt {η : EvenLatticeSite → Bool} {n : ℕ}
    (hne : (reachSetFromZero η n (halfLineNeg 0)).Nonempty) :
    rightEdgeEReal η n = ((rightEdgeInt η n : ℝ) : EReal) :=
  maxReachEReal_halfLineLe_eq_coe_maxReachInt hne

/-- When $\zeta_n(H_0^+)$ is nonempty, `leftEdgeEReal η n = (leftEdgeInt η n : EReal)`. -/
theorem leftEdgeEReal_eq_coe_leftEdgeInt {η : EvenLatticeSite → Bool} {n : ℕ}
    (hne : (reachSetFromZero η n (halfLinePos 0)).Nonempty) :
    leftEdgeEReal η n = ((leftEdgeInt η n : ℝ) : EReal) := by
  have hbdd := bddBelow_reachSetFromZero_halfLinePos η n
  rw [leftEdgeEReal_def, leftEdgeInt_of_nonempty hne]
  refine le_antisymm ?_ ?_
  · exact sInf_le ⟨sInf (reachSetFromZero η n (halfLinePos 0)), Int.csInf_mem hne hbdd, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (Int.cast_le.mpr (csInf_le hbdd hx))

/-- Initial value $r_0 = 0$ of `rightEdgeEReal`. -/
@[simp]
theorem rightEdgeEReal_zero (η : EvenLatticeSite → Bool) : rightEdgeEReal η 0 = 0 := by
  have hmem : (0 : ℤ) ∈ reachSetFromZero η 0 (halfLineNeg 0) := by
    rw [reachSetFromZero_def, reachSet_self]; exact ⟨⟨zero_mem_lineCoords_zero, le_rfl⟩, by simp⟩
  rw [rightEdgeEReal_eq_coe_rightEdgeInt ⟨0, hmem⟩, rightEdgeInt_zero, Int.cast_zero,
    EReal.coe_zero]

/-- Initial value $\ell_0 = 0$ of `leftEdgeEReal`. -/
@[simp]
theorem leftEdgeEReal_zero (η : EvenLatticeSite → Bool) : leftEdgeEReal η 0 = 0 := by
  have hmem : (0 : ℤ) ∈ reachSetFromZero η 0 (halfLinePos 0) := by
    rw [reachSetFromZero_def, reachSet_self]; exact ⟨⟨zero_mem_lineCoords_zero, le_rfl⟩, by simp⟩
  rw [leftEdgeEReal_eq_coe_leftEdgeInt ⟨0, hmem⟩, leftEdgeInt_zero, Int.cast_zero,
    EReal.coe_zero]

/-- Spatial reflection sends `rightEdgeEReal` to `-leftEdgeEReal` unconditionally. -/
theorem leftEdgeEReal_reflectEvenSite (η : EvenLatticeSite → Bool) (n : ℕ) :
    leftEdgeEReal (η ∘ reflectEvenSite) n = -rightEdgeEReal η n := by
  rw [leftEdgeEReal_def, rightEdgeEReal_def, reachSetFromZero_def, reachSetFromZero_def,
    reachSet_reflectEvenSite, image_neg_halfLinePos]
  let S : Set EReal := (fun x : ℤ ↦ ((x : ℝ) : EReal)) '' reachSet η 0 n (halfLineNeg 0)
  have himg : (fun x : ℤ ↦ ((x : ℝ) : EReal)) ''
      (Neg.neg '' reachSet η 0 n (halfLineNeg 0)) = Neg.neg '' S := by
    ext r; simp only [Set.mem_image, S]
    refine ⟨fun ⟨_, ⟨x, hx, rfl⟩, hrx⟩ ↦ ⟨((x : ℝ) : EReal), ⟨x, hx, rfl⟩, ?_⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hrx⟩ ↦ ⟨-x, ⟨x, hx, rfl⟩, ?_⟩⟩
    · simpa [Int.cast_neg, EReal.coe_neg] using hrx
    · simpa [Int.cast_neg, EReal.coe_neg] using hrx
  rw [himg]
  refine le_antisymm ?_ ?_
  · rw [EReal.le_neg]
    refine sSup_le fun r hr ↦ ?_
    rw [EReal.le_neg]
    exact sInf_le ⟨r, hr, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨r, hr, rfl⟩
    exact EReal.neg_le_neg_iff.mpr (le_sSup hr)

/-- Spatial reflection sends `leftEdgeInt` to `-rightEdgeInt` unconditionally. -/
theorem leftEdgeInt_reflectEvenSite (η : EvenLatticeSite → Bool) (n : ℕ) :
    leftEdgeInt (η ∘ reflectEvenSite) n = -rightEdgeInt η n := by
  have hset : reachSetFromZero (η ∘ reflectEvenSite) n (halfLinePos 0) =
      Neg.neg '' reachSetFromZero η n (halfLineNeg 0) := by
    rw [reachSetFromZero_def, reachSetFromZero_def, reachSet_reflectEvenSite, image_neg_halfLinePos]
  by_cases hne : (reachSetFromZero η n (halfLineNeg 0)).Nonempty
  · have hne' : (reachSetFromZero (η ∘ reflectEvenSite) n (halfLinePos 0)).Nonempty :=
      hset ▸ hne.image Neg.neg
    have h1 := leftEdgeEReal_eq_coe_leftEdgeInt hne'
    have h2 := rightEdgeEReal_eq_coe_rightEdgeInt hne
    have href := leftEdgeEReal_reflectEvenSite η n
    rw [h1, h2, ← EReal.coe_neg, EReal.coe_eq_coe_iff] at href
    exact Int.cast_inj.mp (by simpa using href)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hne' : reachSetFromZero (η ∘ reflectEvenSite) n (halfLinePos 0) = ∅ := by
      simp [hset, hne]
    rw [leftEdgeInt_of_eq_empty hne', rightEdgeInt_def, maxReachInt_of_eq_empty hne]
    omega

/-- Pointwise space-time shift identity for `maxReachInt`: for every $b \in H_m$ and $j \in
\mathbb{N}$, $\max \zeta_{m, m + j}^\eta(H_m^b) - b = r_j(\eta \circ \theta_{b, m})$. -/
theorem maxReachInt_sub_eq_rightEdgeInt_shift (η : EvenLatticeSite → Bool) (b : ℤ) (m : ℕ)
    (hb : Even (b + (m : ℤ))) (j : ℕ) :
    maxReachInt η m (m + j) b - b = rightEdgeInt (η ∘ shiftEvenSite b m hb) j := by
  have hset : reachSet η m (m + j) (halfLineLe m b) =
      (· + b) '' reachSetFromZero (η ∘ shiftEvenSite b m hb) j (halfLineNeg 0) := by
    have h := image_add_reachSet_shiftEvenSite η b m hb 0 j (halfLineNeg 0)
    rw [zero_add, Nat.add_comm j m, image_add_halfLineNeg_zero hb] at h
    exact h.symm
  by_cases hne : (reachSetFromZero (η ∘ shiftEvenSite b m hb) j (halfLineNeg 0)).Nonempty
  · have hne' : (reachSet η m (m + j) (halfLineLe m b)).Nonempty := hset ▸ hne.image (· + b)
    rw [maxReachInt_of_nonempty hne', rightEdgeInt_def, maxReachInt_of_nonempty hne]
    have hbdd := bddAbove_reachSet_halfLineLe (η ∘ shiftEvenSite b m hb) 0 j 0
    have hbdd' := bddAbove_reachSet_halfLineLe η m (m + j) b
    refine sub_eq_iff_eq_add.mpr (le_antisymm ?_ ?_)
    · refine csSup_le hne' ?_
      rw [hset]
      rintro _ ⟨y, hy, rfl⟩
      have hle_y : y ≤ sSup (reachSetFromZero (η ∘ shiftEvenSite b m hb) j (halfLineNeg 0)) :=
        le_csSup hbdd hy
      exact Int.add_le_add_right hle_y b
    · have hmem := Int.csSup_mem hne hbdd
      refine le_csSup hbdd' ?_
      rw [hset]
      exact ⟨_, hmem, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hne' : reachSet η m (m + j) (halfLineLe m b) = ∅ := by simp [hset, hne]
    rw [maxReachInt_of_eq_empty hne', rightEdgeInt_def, maxReachInt_of_eq_empty hne]
    omega

/-- Subadditive comparison $r_n \le \max \zeta_{m, n}(H_m^{r_m})$ for $m \le n$ whenever
$\zeta_n(H_0^-)$ is nonempty. -/
theorem rightEdgeInt_le_maxReachInt_of_nonempty {η : EvenLatticeSite → Bool} {m n : ℕ}
    (hmn : m ≤ n) (hne_n : (reachSetFromZero η n (halfLineNeg 0)).Nonempty) :
    rightEdgeInt η n ≤ maxReachInt η m n (rightEdgeInt η m) := by
  have hcomp : reachSetFromZero η n (halfLineNeg 0) =
      reachSet η m n (reachSetFromZero η m (halfLineNeg 0)) :=
    reachSet_comp η (Nat.zero_le m) hmn (halfLineNeg 0)
  have hne_m : (reachSetFromZero η m (halfLineNeg 0)).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hcomp, hempty] at hne_n
    obtain ⟨_, _, _, ha, _⟩ := hne_n
    exact ha
  have hsub_m : reachSetFromZero η m (halfLineNeg 0) ⊆ halfLineLe m (rightEdgeInt η m) := by
    intro y hy
    refine ⟨reachSet_subset_lineCoords η 0 m _ hy, ?_⟩
    rw [rightEdgeInt_def, maxReachInt_of_nonempty hne_m]
    exact le_csSup (bddAbove_reachSet_halfLineLe η 0 m 0) hy
  have hsub_n : reachSetFromZero η n (halfLineNeg 0) ⊆
      reachSet η m n (halfLineLe m (rightEdgeInt η m)) := by
    rw [hcomp]; exact reachSet_mono_set η m n hsub_m
  have hne_mid : (reachSet η m n (halfLineLe m (rightEdgeInt η m))).Nonempty :=
    hne_n.mono hsub_n
  rw [rightEdgeInt_def, maxReachInt_of_nonempty hne_n, maxReachInt_of_nonempty hne_mid]
  exact csSup_le_csSup (bddAbove_reachSet_halfLineLe η m n _) hne_n hsub_n

end LinesReachAndEdges

end Papers.arxiv_2610_18312
