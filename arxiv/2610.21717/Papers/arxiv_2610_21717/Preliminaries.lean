module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Dick, Friedrich Pillichshammer, "The
   $L\log L$-Luxemburg Discrepancy for Nonnegative Weights Suffers from the Curse of
   Dimensionality", arXiv:2610.21717v1, https://arxiv.org/abs/2610.21717v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.NFunction
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Luxemburg-Norm Preliminaries, Embedding Estimates, and Discrepancy Definitions

This module formalizes the foundational objects and preliminary Orlicz-space results for the study
of the $L\log L$-Luxemburg discrepancy on the $d$-dimensional unit cube $[0, 1]^d$ in Lean with
standard axioms.

We construct the restricted Lebesgue probability measure on $[0, 1]^d$, the $L\log L$
Krasnosel'skii–Rutickii $N$-function $\Phi(s) = |s| \log(1 + |s|)$ with Fukagai–Narukawa scaling
indices $(1, 2)$, the associated Orlicz modular $\rho_\Phi$ and Luxemburg norm $\|\cdot\|_\Phi$
(together with coordinate-reflection invariance under $\boldsymbol{t} \mapsto \boldsymbol{1} -
\boldsymbol{t}$), the modular continuity, strict antitonicity, boundary asymptotics, and unit
modular attainment for bounded measurable functions not almost everywhere zero, the constant
$\kappa > 0$ solving $\kappa \log(1 + \kappa) = 1$, the continuous embeddings
$L_p([0, 1]^d) \hookrightarrow L^\Phi([0, 1]^d) \hookrightarrow L_1([0, 1]^d)$ ($p > 1$), and the
local, weighted, minimal nonnegative-weight, quasi-Monte Carlo, and initial $L\log L$-Luxemburg
discrepancies.

## Main declarations

* `Papers.arxiv_2610_21717.unitCube`, `Papers.arxiv_2610_21717.cubeMeasure`,
  `Papers.arxiv_2610_21717.cubeMeasure_eq_pi`,
  `Papers.arxiv_2610_21717.instIsProbabilityMeasureCubeMeasure`,
  `Papers.arxiv_2610_21717.cubeReflect`,
  `Papers.arxiv_2610_21717.measurePreserving_cubeReflect`.
* `Papers.arxiv_2610_21717.llogL`, `Papers.arxiv_2610_21717.isNFunction_llogL`,
  `Papers.arxiv_2610_21717.hasScalingBounds_llogL`, `Papers.arxiv_2610_21717.llogLYoung`,
  `Papers.arxiv_2610_21717.isYoungFunction_llogLYoung`,
  `Papers.arxiv_2610_21717.satisfiesDelta2_llogLYoung`.
* `Papers.arxiv_2610_21717.llogLModular`, `Papers.arxiv_2610_21717.eLlogLNorm`,
  `Papers.arxiv_2610_21717.llogLNorm`,
  `Papers.arxiv_2610_21717.llogLNorm_eq_sInf_setIntegral`,
  `Papers.arxiv_2610_21717.llogLNorm_le_iff_llogLModular_div_le_one`.
* `Papers.arxiv_2610_21717.continuousOn_llogLModular_div`,
  `Papers.arxiv_2610_21717.strictAntiOn_llogLModular_div`,
  `Papers.arxiv_2610_21717.tendsto_llogLModular_div_nhdsWithin_zero`,
  `Papers.arxiv_2610_21717.tendsto_llogLModular_div_atTop`,
  `Papers.arxiv_2610_21717.llogLNorm_pos_of_not_ae_zero`,
  `Papers.arxiv_2610_21717.llogLModular_div_llogLNorm_eq_one`,
  `Papers.arxiv_2610_21717.llogLModular_div_le_one_of_llogLNorm_le`.
* `Papers.arxiv_2610_21717.kappa`, `Papers.arxiv_2610_21717.existsUnique_kappa`,
  `Papers.arxiv_2610_21717.llogLNorm_const_one`,
  `Papers.arxiv_2610_21717.eLpNorm_one_le_kappa_mul_eLlogLNorm`,
  `Papers.arxiv_2610_21717.integral_abs_le_kappa_mul_llogLNorm`.
* `Papers.arxiv_2610_21717.exists_eLlogLNorm_le_const_mul_eLpNorm`,
  `Papers.arxiv_2610_21717.exists_llogLNorm_le_const_mul_lpNorm`,
  `Papers.arxiv_2610_21717.llogLNorm_le_l2Norm`,
  `Papers.arxiv_2610_21717.llogLNorm_le_inv_kappa_mul_bound`.
* `Papers.arxiv_2610_21717.coordLt`, `Papers.arxiv_2610_21717.weightedCount`,
  `Papers.arxiv_2610_21717.boxVolume`, `Papers.arxiv_2610_21717.discrepancyFun`,
  `Papers.arxiv_2610_21717.luxemburgDiscrepancy`, `Papers.arxiv_2610_21717.qmcWeights`,
  `Papers.arxiv_2610_21717.minDiscrepancyNonneg`, `Papers.arxiv_2610_21717.minDiscrepancyQMC`,
  `Papers.arxiv_2610_21717.initialDiscrepancy`.

## Source correspondence

Corresponds to `LlogLintractabilityv8.tex`:
* Section 1 (`\label{eq:Gintro}`): `coordLt`, `weightedCount`, `boxVolume`, `discrepancyFun`.
* Section 2 (`\label{eq:Phi}`, `\label{eq:Luxemburg}`, lines 121–138): `llogL`, `llogLYoung`,
  `eLlogLNorm`, `llogLNorm`, `llogLNorm_eq_sInf_setIntegral`, `luxemburgDiscrepancy`,
  `qmcWeights`, `minDiscrepancyNonneg`, `minDiscrepancyQMC`, `initialDiscrepancy`.
* Section 3 (`\label{lem:modular}`, `\label{lem:L1-embedding}`, `\label{re:1}`): `llogLModular`,
  `continuousOn_llogLModular_div`, `strictAntiOn_llogLModular_div`,
  `tendsto_llogLModular_div_nhdsWithin_zero`, `tendsto_llogLModular_div_atTop`,
  `llogLNorm_pos_of_not_ae_zero`, `llogLModular_div_llogLNorm_eq_one`,
  `llogLModular_div_le_one_of_llogLNorm_le`, `kappa`, `existsUnique_kappa`,
  `eLpNorm_one_le_kappa_mul_eLlogLNorm`, `integral_abs_le_kappa_mul_llogLNorm`,
  `exists_eLlogLNorm_le_const_mul_eLpNorm`.
* Section 5 Appendix Embeddings (proof of `\label{re:1}`): `llogL_le_one_div_sub_mul_rpow`,
  `exists_eLlogLNorm_le_const_mul_eLpNorm`, `exists_llogLNorm_le_const_mul_lpNorm`,
  `llogLNorm_le_l2Norm`, `llogLNorm_le_inv_kappa_mul_bound`.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_21717

/-! ### Unit Cube, Probability Measure, and Coordinate Reflection -/

/-- The $d$-dimensional closed unit cube $[0, 1]^d \subseteq \mathbb{R}^d$. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) := Set.Icc 0 1
theorem unitCube_def (d : ℕ) : unitCube d = Set.Icc 0 1 := (rfl)

/-- Coordinatewise characterization of membership in `unitCube d`. -/
@[simp, grind =] theorem mem_unitCube {d : ℕ} {x : Fin d → ℝ} :
    x ∈ unitCube d ↔ ∀ j : Fin d, 0 ≤ x j ∧ x j ≤ 1 := by
  simp [unitCube_def, Set.mem_Icc, Pi.le_def, forall_and]

/-- `unitCube d` expressed as the universal product of $[0, 1]$. -/
theorem unitCube_eq_univ_pi (d : ℕ) :
    unitCube d = Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1 := by
  rw [unitCube_def, ← Set.pi_univ_Icc]; rfl

/-- The origin $\boldsymbol{0}$ belongs to `unitCube d`. -/
theorem zero_mem_unitCube (d : ℕ) : (0 : Fin d → ℝ) ∈ unitCube d :=
  mem_unitCube.2 fun _ ↦ ⟨le_rfl, zero_le_one⟩

/-- The all-ones vertex $\boldsymbol{1}$ belongs to `unitCube d`. -/
theorem one_mem_unitCube (d : ℕ) : (1 : Fin d → ℝ) ∈ unitCube d :=
  mem_unitCube.2 fun _ ↦ ⟨zero_le_one, le_rfl⟩

/-- `unitCube d` is nonempty in every dimension $d$. -/
theorem nonempty_unitCube (d : ℕ) : (unitCube d).Nonempty := ⟨0, zero_mem_unitCube d⟩

/-- `unitCube d` is Borel measurable in $\mathbb{R}^d$. -/
@[measurability] theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  measurableSet_Icc

/-- `unitCube d` is compact in $\mathbb{R}^d$. -/
theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := isCompact_Icc

/-- Lebesgue measure restricted to the $d$-dimensional unit cube $[0, 1]^d$. -/
def cubeMeasure (d : ℕ) : Measure (Fin d → ℝ) := volume.restrict (unitCube d)
theorem cubeMeasure_def (d : ℕ) : cubeMeasure d = volume.restrict (unitCube d) := (rfl)

/-- `cubeMeasure d` equals the $d$-fold product of Lebesgue measure restricted to $[0, 1]$. -/
theorem cubeMeasure_eq_pi (d : ℕ) :
    cubeMeasure d = Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [cubeMeasure_def, unitCube_eq_univ_pi, MeasureTheory.volume_pi, Measure.restrict_pi_pi]

@[simp] theorem volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  rw [unitCube_def, Real.volume_Icc_pi]; simp

/-- `cubeMeasure d` is a probability measure on $\mathbb{R}^d$ for every $d \in \mathbb{N}$. -/
instance instIsProbabilityMeasureCubeMeasure (d : ℕ) : IsProbabilityMeasure (cubeMeasure d) :=
  ⟨by rw [cubeMeasure_def, Measure.restrict_apply_univ, volume_unitCube]⟩

/-- Almost every point under `cubeMeasure d` lies in `unitCube d`. -/
theorem ae_mem_unitCube (d : ℕ) : ∀ᵐ t ∂cubeMeasure d, t ∈ unitCube d := by
  rw [cubeMeasure_def]; exact ae_restrict_mem (measurableSet_unitCube d)

/-- Integral under `cubeMeasure d` coincides with the set integral over `unitCube d`. -/
theorem integral_cubeMeasure_eq_setIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (f : (Fin d → ℝ) → E) :
    ∫ t, f t ∂cubeMeasure d = ∫ t in unitCube d, f t := (rfl)

/-- Coordinatewise reflection $\boldsymbol{t} \mapsto \boldsymbol{1} - \boldsymbol{t}$ on
$\mathbb{R}^d$. -/
def cubeReflect (d : ℕ) (t : Fin d → ℝ) : Fin d → ℝ := fun j ↦ 1 - t j
theorem cubeReflect_def (d : ℕ) (t : Fin d → ℝ) : cubeReflect d t = fun j ↦ 1 - t j := (rfl)
@[simp, grind =] theorem cubeReflect_apply (d : ℕ) (t : Fin d → ℝ) (j : Fin d) :
    cubeReflect d t j = 1 - t j := (rfl)

@[simp, grind =] theorem cubeReflect_cubeReflect (d : ℕ) (t : Fin d → ℝ) :
    cubeReflect d (cubeReflect d t) = t := by ext j; simp [cubeReflect_apply]

@[simp] theorem cubeReflect_comp_self (d : ℕ) : cubeReflect d ∘ cubeReflect d = id :=
  funext (cubeReflect_cubeReflect d)

/-- `cubeReflect d` is an involution on $\mathbb{R}^d$. -/
theorem involutive_cubeReflect (d : ℕ) : Function.Involutive (cubeReflect d) :=
  cubeReflect_cubeReflect d

/-- Continuity of `cubeReflect d`. -/
@[fun_prop] theorem continuous_cubeReflect (d : ℕ) : Continuous (cubeReflect d) :=
  continuous_pi fun j ↦ continuous_const.sub (continuous_apply j)

/-- Borel measurability of `cubeReflect d`. -/
@[fun_prop] theorem measurable_cubeReflect (d : ℕ) : Measurable (cubeReflect d) :=
  (continuous_cubeReflect d).measurable

/-- Coordinate reflection preserves membership in `unitCube d`. -/
@[grind =] theorem cubeReflect_mem_unitCube {d : ℕ} {t : Fin d → ℝ} :
    cubeReflect d t ∈ unitCube d ↔ t ∈ unitCube d := by
  rw [mem_unitCube, mem_unitCube]
  exact forall_congr' fun j ↦ by
    rw [cubeReflect_apply]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

@[simp] theorem preimage_cubeReflect_unitCube (d : ℕ) :
    cubeReflect d ⁻¹' unitCube d = unitCube d := by
  ext t; simp only [Set.mem_preimage, cubeReflect_mem_unitCube]

private lemma measurePreserving_one_sub_Icc :
    MeasurePreserving (fun x : ℝ ↦ 1 - x)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hpre : (fun x : ℝ ↦ 1 - x) ⁻¹' Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
    ext x; simp only [Set.mem_preimage, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmp := (volume.measurePreserving_sub_left (1 : ℝ)).restrict_preimage
    (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
  rwa [hpre] at hmp

/-- Coordinate reflection $\boldsymbol{t} \mapsto \boldsymbol{1} - \boldsymbol{t}$ preserves
`cubeMeasure d`. -/
theorem measurePreserving_cubeReflect (d : ℕ) :
    MeasurePreserving (cubeReflect d) (cubeMeasure d) (cubeMeasure d) := by
  rw [cubeMeasure_eq_pi]
  exact measurePreserving_pi _ _ fun _ ↦ measurePreserving_one_sub_Icc

/-- `cubeReflect d` bundled as a measurable equivalence of $\mathbb{R}^d$. -/
def cubeReflectMeasurableEquiv (d : ℕ) : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) where
  toEquiv := (involutive_cubeReflect d).toPerm (cubeReflect d)
  measurable_toFun := measurable_cubeReflect d
  measurable_invFun := measurable_cubeReflect d

/-- Measurable-embedding property of `cubeReflect d`. -/
theorem measurableEmbedding_cubeReflect (d : ℕ) : MeasurableEmbedding (cubeReflect d) := by
  change MeasurableEmbedding (cubeReflectMeasurableEquiv d)
  exact (cubeReflectMeasurableEquiv d).measurableEmbedding

/-! ### The $L\log L$ Young / $N$-Function and Scaling Bounds -/

/-- The $L\log L$ $N$-function $\Phi(s) = |s| \log(1 + |s|)$ on $\mathbb{R}$, extending
$s \mapsto s \log(1 + s)$ evenly from $[0, \infty)$ to $\mathbb{R}$. -/
def llogL (s : ℝ) : ℝ := |s| * Real.log (1 + |s|)
theorem llogL_def (s : ℝ) : llogL s = |s| * Real.log (1 + |s|) := (rfl)

/-- On $[0, \infty)$, `llogL s` equals $s \log(1 + s)$. -/
theorem llogL_of_nonneg {s : ℝ} (hs : 0 ≤ s) : llogL s = s * Real.log (1 + s) := by
  rw [llogL_def, abs_of_nonneg hs]

@[simp, grind =] theorem llogL_zero : llogL 0 = 0 := by simp [llogL_def]
@[simp, grind =] theorem llogL_neg (s : ℝ) : llogL (-s) = llogL s := by simp [llogL_def]
/-- `llogL` is an even function on $\mathbb{R}$. -/
theorem even_llogL : Function.Even llogL := llogL_neg
@[simp, grind =] theorem llogL_abs (s : ℝ) : llogL |s| = llogL s := by simp [llogL_def]
/-- Norm invariance `llogL ‖s‖ = llogL s` on $\mathbb{R}$. -/
theorem llogL_norm (s : ℝ) : llogL ‖s‖ = llogL s := by simp [Real.norm_eq_abs]

/-- Nonnegativity of `llogL` on $\mathbb{R}$. -/
theorem llogL_nonneg (s : ℝ) : 0 ≤ llogL s :=
  mul_nonneg (abs_nonneg s) (Real.log_nonneg (by linarith [abs_nonneg s]))

@[simp, grind =] theorem llogL_eq_zero_iff {s : ℝ} : llogL s = 0 ↔ s = 0 := by
  rw [llogL_def, mul_eq_zero, abs_eq_zero]
  refine ⟨fun h ↦ h.elim id fun hlog ↦ ?_, fun h ↦ Or.inl h⟩
  have h1 : 1 + |s| = 1 :=
    (Real.log_eq_zero.1 hlog).elim (fun _ ↦ by linarith [abs_nonneg s]) fun h2 ↦
      h2.elim id fun _ ↦ by linarith [abs_nonneg s]
  exact abs_eq_zero.1 (by linarith)

/-- Strict positivity of `llogL s` for `s ≠ 0`. -/
theorem llogL_pos_of_ne_zero {s : ℝ} (hs : s ≠ 0) : 0 < llogL s :=
  lt_of_le_of_ne (llogL_nonneg s) (Ne.symm (mt llogL_eq_zero_iff.1 hs))

/-- Strict positivity of `llogL s` for `0 < s`. -/
theorem llogL_pos {s : ℝ} (hs : 0 < s) : 0 < llogL s := llogL_pos_of_ne_zero hs.ne'

private lemma llogL_eq_nFunctionOfDensity (s : ℝ) :
    llogL s = nFunctionOfDensity (fun u ↦ Real.log (1 + u) / u + 1 / (1 + u)) s := by
  let ϕ : ℝ → ℝ := fun u ↦ Real.log (1 + u) / u + 1 / (1 + u)
  let g : ℝ → ℝ := fun u ↦ Real.log (1 + u) + u / (1 + u)
  have hg_cont : ContinuousOn g (Ici 0) := fun u (hu : 0 ≤ u) ↦
    (((Real.continuousAt_log (by linarith : (1 : ℝ) + u ≠ 0)).comp
      (continuousAt_const.add continuousAt_id)).add
      (continuousAt_id.div (continuousAt_const.add continuousAt_id)
        (by linarith : (1 : ℝ) + u ≠ 0))).continuousWithinAt
  have hcongr : ∀ u ∈ uIcc (0 : ℝ) |s|, u * ϕ u = g u := fun u hu ↦ by
    rw [Set.uIcc_of_le (abs_nonneg s)] at hu
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · simp [ϕ, g]
    · dsimp [ϕ, g]; field_simp [hu_pos.ne', (by linarith : 1 + u ≠ 0)]
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) |s|, HasDerivAt (fun x ↦ x * Real.log (1 + x)) (g u) u := by
    intro u hu; rw [Set.uIcc_of_le (abs_nonneg s)] at hu
    have hu1 : (1 : ℝ) + u ≠ 0 := by linarith [hu.1]
    have hd_log : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + u)) u := by
      simpa using ((hasDerivAt_id u).const_add 1).log hu1
    exact ((hasDerivAt_id u).mul hd_log).congr_deriv (by dsimp [g]; ring)
  rw [nFunctionOfDensity_def, intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hg_cont.mono fun _ hx ↦ by
        rw [Set.uIcc_of_le (abs_nonneg s)] at hx; exact hx.1).intervalIntegrable]
  simp [llogL_def]

private lemma isNFunctionDensity_llogL :
    IsNFunctionDensity (fun u : ℝ ↦ Real.log (1 + u) / u + 1 / (1 + u)) := by
  let ϕ : ℝ → ℝ := fun u ↦ Real.log (1 + u) / u + 1 / (1 + u)
  have hmul : ∀ {u : ℝ}, 0 < u → u * ϕ u = Real.log (1 + u) + u / (1 + u) := fun {u} hu ↦ by
    dsimp [ϕ]; field_simp [hu.ne', (by linarith : 1 + u ≠ 0)]
  refine isNFunctionDensity_iff.2 ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u (hu : 0 < u)
    exact ((((Real.continuousAt_log (by linarith : (1 : ℝ) + u ≠ 0)).comp
      (continuousAt_const.add continuousAt_id)).div continuousAt_id hu.ne').add
      (continuousAt_const.div (continuousAt_const.add continuousAt_id)
        (by linarith : (1 : ℝ) + u ≠ 0))).continuousWithinAt
  · intro t ht
    exact add_pos (div_pos (Real.log_pos (by linarith)) ht) (div_pos zero_lt_one (by linarith))
  · intro a (ha : 0 < a) b (hb : 0 < b) hab; dsimp only; rw [hmul ha, hmul hb]
    have hfrac : a / (1 + a) ≤ b / (1 + b) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    exact add_le_add (Real.log_le_log (by positivity) (by linarith)) hfrac
  · refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun _ ht ↦ (hmul ht).symm) ?_
    have hc : ContinuousAt (fun u : ℝ ↦ Real.log (1 + u) + u / (1 + u)) 0 :=
      ((Real.continuousAt_log (by norm_num)).comp (continuousAt_const.add continuousAt_id)).add
        (continuousAt_id.div (continuousAt_const.add continuousAt_id) (by norm_num))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  · refine Tendsto.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦ (hmul ht).symm) ?_
    refine tendsto_atTop_mono' atTop ((eventually_gt_atTop (0 : ℝ)).mono fun u (hu : 0 < u) ↦
      le_add_of_nonneg_right (div_nonneg hu.le (by positivity))) ?_
    exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)

private lemma log_one_add_ge_div {t : ℝ} (ht : 0 ≤ t) : t / (1 + t) ≤ Real.log (1 + t) := by
  have h1 : 0 < 1 + t := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.2 h1); rw [Real.log_inv] at h
  have hsub : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp [h1.ne']; ring
  linarith

/-- `llogL` is a Krasnosel'skii–Rutickii $N$-function (`MeasureTheory.IsNFunction`). -/
theorem isNFunction_llogL : IsNFunction llogL := by
  rw [show llogL = nFunctionOfDensity (fun u ↦ Real.log (1 + u) / u + 1 / (1 + u)) from
    funext llogL_eq_nFunctionOfDensity]
  exact isNFunctionDensity_llogL.isNFunction

/-- Global convexity of `llogL` on $\mathbb{R}$. -/
theorem convexOn_llogL : ConvexOn ℝ Set.univ llogL := isNFunction_llogL.convexOn

/-- Strict monotonicity of `llogL` on $[0, \infty)$. -/
theorem strictMonoOn_llogL : StrictMonoOn llogL (Set.Ici 0) := isNFunction_llogL.strictMonoOn_Ici

/-- Monotonicity of `llogL` on $[0, \infty)$. -/
theorem monotoneOn_llogL : MonotoneOn llogL (Set.Ici 0) := strictMonoOn_llogL.monotoneOn

/-- Continuity of `llogL` on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_llogL : Continuous llogL := isNFunction_llogL.continuous

/-- Borel measurability of `llogL` on $\mathbb{R}$. -/
@[fun_prop] theorem measurable_llogL : Measurable llogL := continuous_llogL.measurable

/-- Coercivity: `llogL t → +∞` as `t → +∞`. -/
theorem tendsto_llogL_atTop : Tendsto llogL atTop atTop := isNFunction_llogL.tendsto_atTop

/-- `llogL` satisfies Fukagai–Narukawa two-sided scaling bounds with indices $\ell = 1$, $m = 2$. -/
theorem hasScalingBounds_llogL : HasScalingBounds llogL 1 2 := by
  let ϕ : ℝ → ℝ := fun u ↦ Real.log (1 + u) / u + 1 / (1 + u)
  have hsim : HasSimonenkoBounds ϕ (nFunctionOfDensity ϕ) 1 2 := by
    rw [hasSimonenkoBounds_iff]; intro t ht
    rw [← llogL_eq_nFunctionOfDensity, llogL_of_nonneg ht.le]
    have hprod : ϕ t * t ^ 2 = t * Real.log (1 + t) + t ^ 2 / (1 + t) := by
      dsimp [ϕ]; field_simp [ht.ne', (by linarith : 1 + t ≠ 0)]
    rw [hprod]
    have hge := mul_le_mul_of_nonneg_left (log_one_add_ge_div ht.le) ht.le
    have hsq : t * (t / (1 + t)) = t ^ 2 / (1 + t) := by ring
    have hnn : 0 ≤ t ^ 2 / (1 + t) := by positivity
    exact ⟨by linarith, by linarith⟩
  rw [show llogL = nFunctionOfDensity ϕ from funext llogL_eq_nFunctionOfDensity]
  exact isNFunctionDensity_llogL.hasScalingBounds zero_lt_one one_le_two hsim

/-- Doubling inequality $\Phi(2t) \le 4\Phi(t)$ for `llogL`. -/
theorem llogL_two_mul_le (t : ℝ) : llogL (2 * t) ≤ 4 * llogL t := by
  rw [← llogL_abs (2 * t), ← llogL_abs t, abs_mul, abs_of_pos two_pos, mul_comm 2 |t|]
  have h := (hasScalingBounds_iff.1 hasScalingBounds_llogL |t| (abs_nonneg t) 2 zero_le_two).2
  rwa [simonenkoUpper_of_one_le one_le_two one_le_two, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] at h

/-- The extended Young function `ℝ≥0 → ℝ≥0∞` associated with `llogL`. -/
def llogLYoung : ℝ≥0 → ℝ≥0∞ := toYoungFunction llogL
theorem llogLYoung_def : llogLYoung = toYoungFunction llogL := (rfl)
@[simp, grind =] theorem llogLYoung_apply (t : ℝ≥0) : llogLYoung t = ENNReal.ofReal (llogL t) := by
  rw [llogLYoung_def, toYoungFunction_apply]

/-- `llogLYoung` is an extended Young function (`MeasureTheory.IsYoungFunction`). -/
theorem isYoungFunction_llogLYoung : IsYoungFunction llogLYoung :=
  isNFunction_llogL.isYoungFunction

/-- `llogLYoung` satisfies the global $\Delta_2$ condition (`MeasureTheory.SatisfiesDelta2`). -/
theorem satisfiesDelta2_llogLYoung : SatisfiesDelta2 llogLYoung :=
  hasScalingBounds_llogL.satisfiesDelta2 isNFunction_llogL one_le_two

/-! ### Orlicz Modular, Luxemburg Norm, and Bridge to the Infimum Formula -/

/-- The real-valued $L\log L$ Orlicz modular
$\rho_\Phi(f) = \int_{[0, 1]^d} \Phi(|f(\boldsymbol{t})|)\,\mathrm{d}\boldsymbol{t}$. -/
def llogLModular (d : ℕ) (f : (Fin d → ℝ) → ℝ) : ℝ := ∫ t, llogL (f t) ∂cubeMeasure d
theorem llogLModular_def (d : ℕ) (f : (Fin d → ℝ) → ℝ) :
    llogLModular d f = ∫ t, llogL (f t) ∂cubeMeasure d := (rfl)

/-- Set-integral representation $\rho_\Phi(f) = \int_{[0, 1]^d} \Phi(|f(\boldsymbol{t})|)$ of
`llogLModular`. -/
theorem llogLModular_eq_setIntegral (d : ℕ) (f : (Fin d → ℝ) → ℝ) :
    llogLModular d f = ∫ t in unitCube d, llogL (|f t|) := by
  simp only [llogLModular_def, llogL_abs, cubeMeasure_def]

@[simp, grind =] theorem llogLModular_zero (d : ℕ) : llogLModular d 0 = 0 := by
  simp [llogLModular_def]

@[simp, grind =] theorem llogLModular_neg (d : ℕ) (f : (Fin d → ℝ) → ℝ) :
    llogLModular d (-f) = llogLModular d f := by simp [llogLModular_def]

@[simp] theorem llogLModular_abs (d : ℕ) (f : (Fin d → ℝ) → ℝ) :
    llogLModular d (fun t ↦ |f t|) = llogLModular d f := by simp [llogLModular_def]

/-- Nonnegativity of `llogLModular d f`. -/
theorem llogLModular_nonneg (d : ℕ) (f : (Fin d → ℝ) → ℝ) : 0 ≤ llogLModular d f :=
  integral_nonneg fun t ↦ llogL_nonneg (f t)

/-- Almost-everywhere congruence of `llogLModular`. -/
theorem llogLModular_congr_ae {d : ℕ} {f g : (Fin d → ℝ) → ℝ} (hfg : f =ᵐ[cubeMeasure d] g) :
    llogLModular d f = llogLModular d g :=
  integral_congr_ae (hfg.mono fun _ h ↦ by simp [h])

@[simp] theorem llogLModular_comp_cubeReflect (d : ℕ) (f : (Fin d → ℝ) → ℝ) :
    llogLModular d (f ∘ cubeReflect d) = llogLModular d f := by
  rw [llogLModular_def, llogLModular_def]
  exact (measurePreserving_cubeReflect d).integral_comp (measurableEmbedding_cubeReflect d)
    (fun t ↦ llogL (f t))

/-- The extended $L\log L$-Luxemburg norm on $[0, 1]^d$, valued in $[0, \infty]$. -/
def eLlogLNorm (d : ℕ) (f : (Fin d → ℝ) → ℝ) : ℝ≥0∞ :=
  eLuxemburgNorm llogLYoung f (cubeMeasure d)
theorem eLlogLNorm_def (d : ℕ) (f : (Fin d → ℝ) → ℝ) :
    eLlogLNorm d f = eLuxemburgNorm llogLYoung f (cubeMeasure d) := (rfl)

/-- The real-valued $L\log L$-Luxemburg norm $\|f\|_\Phi$ on $[0, 1]^d$. -/
def llogLNorm (d : ℕ) (f : (Fin d → ℝ) → ℝ) : ℝ := luxemburgNorm llogL f (cubeMeasure d)
theorem llogLNorm_def (d : ℕ) (f : (Fin d → ℝ) → ℝ) :
    llogLNorm d f = luxemburgNorm llogL f (cubeMeasure d) := (rfl)

/-- `llogLNorm` is the `toReal` projection of `eLlogLNorm`. -/
theorem llogLNorm_eq_toReal_eLlogLNorm (d : ℕ) (f : (Fin d → ℝ) → ℝ) :
    llogLNorm d f = (eLlogLNorm d f).toReal := by
  rw [llogLNorm_def, luxemburgNorm_def, eLlogLNorm_def, llogLYoung_def]

/-- Under `MemOrlicz`, `ENNReal.ofReal (llogLNorm d f) = eLlogLNorm d f`. -/
theorem ofReal_llogLNorm_eq_eLlogLNorm {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : MemOrlicz llogLYoung f (cubeMeasure d)) :
    ENNReal.ofReal (llogLNorm d f) = eLlogLNorm d f := by
  rw [llogLNorm_eq_toReal_eLlogLNorm, eLlogLNorm_def,
    ENNReal.ofReal_toReal hf.eLuxemburgNorm_lt_top.ne]

/-- Nonnegativity of `llogLNorm`. -/
theorem llogLNorm_nonneg (d : ℕ) (f : (Fin d → ℝ) → ℝ) : 0 ≤ llogLNorm d f :=
  luxemburgNorm_nonneg llogL f (cubeMeasure d)

@[simp, grind =] theorem eLlogLNorm_zero (d : ℕ) : eLlogLNorm d 0 = 0 := by
  rw [eLlogLNorm_def]
  exact eLuxemburgNorm_zero_of_map_zero isYoungFunction_llogLYoung.map_zero (cubeMeasure d)

@[simp, grind =] theorem llogLNorm_zero (d : ℕ) : llogLNorm d 0 = 0 := by
  rw [llogLNorm_eq_toReal_eLlogLNorm, eLlogLNorm_zero, ENNReal.toReal_zero]

@[simp, grind =] theorem eLlogLNorm_neg (d : ℕ) (f : (Fin d → ℝ) → ℝ) :
    eLlogLNorm d (-f) = eLlogLNorm d f := by
  rw [eLlogLNorm_def, eLlogLNorm_def, eLuxemburgNorm_neg]

@[simp, grind =] theorem llogLNorm_neg (d : ℕ) (f : (Fin d → ℝ) → ℝ) :
    llogLNorm d (-f) = llogLNorm d f := by
  rw [llogLNorm_eq_toReal_eLlogLNorm, eLlogLNorm_neg, ← llogLNorm_eq_toReal_eLlogLNorm]

@[simp] theorem llogLNorm_fun_neg (d : ℕ) (f : (Fin d → ℝ) → ℝ) :
    llogLNorm d (fun t ↦ -f t) = llogLNorm d f := llogLNorm_neg d f

@[simp] theorem eLlogLNorm_abs (d : ℕ) (f : (Fin d → ℝ) → ℝ) :
    eLlogLNorm d (fun t ↦ |f t|) = eLlogLNorm d f :=
  eLuxemburgNorm_congr_nnnorm_ae (Eventually.of_forall fun _ ↦ by simp)

@[simp] theorem llogLNorm_abs (d : ℕ) (f : (Fin d → ℝ) → ℝ) :
    llogLNorm d (fun t ↦ |f t|) = llogLNorm d f := by
  rw [llogLNorm_eq_toReal_eLlogLNorm, eLlogLNorm_abs, ← llogLNorm_eq_toReal_eLlogLNorm]

/-- Almost-everywhere congruence of `eLlogLNorm`. -/
theorem eLlogLNorm_congr_ae {d : ℕ} {f g : (Fin d → ℝ) → ℝ} (hfg : f =ᵐ[cubeMeasure d] g) :
    eLlogLNorm d f = eLlogLNorm d g := eLuxemburgNorm_congr_ae hfg

/-- Almost-everywhere congruence of `llogLNorm`. -/
theorem llogLNorm_congr_ae {d : ℕ} {f g : (Fin d → ℝ) → ℝ} (hfg : f =ᵐ[cubeMeasure d] g) :
    llogLNorm d f = llogLNorm d g := by
  rw [llogLNorm_eq_toReal_eLlogLNorm, eLlogLNorm_congr_ae hfg, ← llogLNorm_eq_toReal_eLlogLNorm]

/-- Scalar homogeneity of `eLlogLNorm`. -/
theorem eLlogLNorm_const_smul (d : ℕ) (c : ℝ) (f : (Fin d → ℝ) → ℝ) :
    eLlogLNorm d (c • f) = ‖c‖ₑ * eLlogLNorm d f :=
  eLuxemburgNorm_const_smul isYoungFunction_llogLYoung c f (cubeMeasure d)

/-- Scalar homogeneity of `llogLNorm`. -/
theorem llogLNorm_const_smul (d : ℕ) (c : ℝ) (f : (Fin d → ℝ) → ℝ) :
    llogLNorm d (c • f) = |c| * llogLNorm d f := by
  rw [llogLNorm_def, llogLNorm_def, luxemburgNorm_const_smul isNFunction_llogL, Real.norm_eq_abs]

/-- Pointwise scalar homogeneity of `llogLNorm`. -/
theorem llogLNorm_const_mul (d : ℕ) (c : ℝ) (f : (Fin d → ℝ) → ℝ) :
    llogLNorm d (fun t ↦ c * f t) = |c| * llogLNorm d f := llogLNorm_const_smul d c f

/-- Nullity characterization for `eLlogLNorm` on `AEStronglyMeasurable` functions. -/
theorem eLlogLNorm_eq_zero_iff {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : AEStronglyMeasurable f (cubeMeasure d)) :
    eLlogLNorm d f = 0 ↔ f =ᵐ[cubeMeasure d] 0 :=
  eLuxemburgNorm_eq_zero_iff_ae_eq_zero isYoungFunction_llogLYoung hf

/-- Nullity characterization for `llogLNorm` on `MemOrlicz` functions. -/
theorem llogLNorm_eq_zero_iff {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : MemOrlicz llogLYoung f (cubeMeasure d)) :
    llogLNorm d f = 0 ↔ f =ᵐ[cubeMeasure d] 0 :=
  luxemburgNorm_eq_zero_iff_ae_eq_zero isNFunction_llogL hf

/-- Triangle inequality for `eLlogLNorm`. -/
theorem eLlogLNorm_add_le {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : AEStronglyMeasurable f (cubeMeasure d))
    (hg : AEStronglyMeasurable g (cubeMeasure d)) :
    eLlogLNorm d (f + g) ≤ eLlogLNorm d f + eLlogLNorm d g :=
  eLuxemburgNorm_add_le isYoungFunction_llogLYoung hf hg

/-- Triangle inequality for `llogLNorm` on `MemOrlicz`. -/
theorem llogLNorm_add_le {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : MemOrlicz llogLYoung f (cubeMeasure d))
    (hg : MemOrlicz llogLYoung g (cubeMeasure d)) :
    llogLNorm d (f + g) ≤ llogLNorm d f + llogLNorm d g :=
  luxemburgNorm_add_le isNFunction_llogL hf hg

/-- Almost-everywhere monotonicity of `eLlogLNorm`. -/
theorem eLlogLNorm_mono_ae {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hfg : ∀ᵐ t ∂cubeMeasure d, |f t| ≤ |g t|) :
    eLlogLNorm d f ≤ eLlogLNorm d g :=
  eLuxemburgNorm_mono_ae isYoungFunction_llogLYoung.monotone (hfg.mono fun _ ht ↦ by
    rwa [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, Real.norm_eq_abs, Real.norm_eq_abs])

/-- Almost-everywhere monotonicity of `llogLNorm` when the majorant lies in `MemOrlicz`. -/
theorem llogLNorm_mono_ae {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hg : MemOrlicz llogLYoung g (cubeMeasure d))
    (hfg : ∀ᵐ t ∂cubeMeasure d, |f t| ≤ |g t|) :
    llogLNorm d f ≤ llogLNorm d g := by
  rw [llogLNorm_eq_toReal_eLlogLNorm, llogLNorm_eq_toReal_eLlogLNorm]
  exact ENNReal.toReal_mono hg.eLuxemburgNorm_lt_top.ne (eLlogLNorm_mono_ae hfg)

/-- Coordinate-reflection invariance of `eLlogLNorm`. -/
@[simp] theorem eLlogLNorm_comp_cubeReflect (d : ℕ) (f : (Fin d → ℝ) → ℝ) :
    eLlogLNorm d (f ∘ cubeReflect d) = eLlogLNorm d f := by
  rw [eLlogLNorm_def, eLlogLNorm_def, eLuxemburgNorm_def, eLuxemburgNorm_def]
  have hint : ∀ c : ℝ≥0,
      (∫⁻ t, llogLYoung (‖(f ∘ cubeReflect d) t‖₊ / c) ∂cubeMeasure d) =
        ∫⁻ t, llogLYoung (‖f t‖₊ / c) ∂cubeMeasure d := fun c ↦
    (measurePreserving_cubeReflect d).lintegral_comp_emb (measurableEmbedding_cubeReflect d)
      (fun t ↦ llogLYoung (‖f t‖₊ / c))
  simp_rw [hint]

/-- Coordinate-reflection invariance of `llogLNorm`. -/
@[simp] theorem llogLNorm_comp_cubeReflect (d : ℕ) (f : (Fin d → ℝ) → ℝ) :
    llogLNorm d (f ∘ cubeReflect d) = llogLNorm d f := by
  rw [llogLNorm_eq_toReal_eLlogLNorm, eLlogLNorm_comp_cubeReflect,
    ← llogLNorm_eq_toReal_eLlogLNorm]

/-- Coordinate-reflection invariance of `MemOrlicz llogLYoung`. -/
theorem memOrlicz_comp_cubeReflect {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : MemOrlicz llogLYoung f (cubeMeasure d)) :
    MemOrlicz llogLYoung (f ∘ cubeReflect d) (cubeMeasure d) := by
  refine memOrlicz_iff.2 ⟨hf.aestronglyMeasurable.comp_quasiMeasurePreserving
    (measurePreserving_cubeReflect d).quasiMeasurePreserving, ?_⟩
  rw [← eLlogLNorm_def, eLlogLNorm_comp_cubeReflect, eLlogLNorm_def]
  exact hf.eLuxemburgNorm_lt_top

private lemma llogL_abs_div_eq (x : ℝ) {K : ℝ} (hK : 0 < K) :
    llogL (|x| / K) = llogL (x / K) := by rw [← llogL_abs (x / K), abs_div, abs_of_pos hK]

private lemma lintegral_llogLYoung_div_eq {d : ℕ} (f : (Fin d → ℝ) → ℝ) {K : ℝ} (hK : 0 < K) :
    (∫⁻ t, llogLYoung (‖f t‖₊ / Real.toNNReal K) ∂cubeMeasure d) =
      ∫⁻ t, ENNReal.ofReal (llogL (f t / K)) ∂cubeMeasure d := by
  refine lintegral_congr fun t ↦ ?_
  rw [llogLYoung_apply, NNReal.coe_div, coe_nnNorm, Real.coe_toNNReal K hK.le, Real.norm_eq_abs,
    llogL_abs_div_eq (f t) hK]

/-- Integrability of `t ↦ llogL (f t / K)` for `f ∈ L^\Phi([0, 1]^d)` and `K > 0`. -/
theorem integrable_llogL_div_of_memOrlicz {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : MemOrlicz llogLYoung f (cubeMeasure d)) {K : ℝ} (hK : 0 < K) :
    Integrable (fun t ↦ llogL (f t / K)) (cubeMeasure d) := by
  have hKnn : 0 < Real.toNNReal K := Real.toNNReal_pos.2 hK
  have hlt := (eLuxemburgNorm_lt_top_iff_forall_lintegral_div_lt_top isYoungFunction_llogLYoung
    satisfiesDelta2_llogLYoung hf.aestronglyMeasurable).1 hf.eLuxemburgNorm_lt_top _ hKnn
  rw [lintegral_llogLYoung_div_eq f hK] at hlt
  have haesm : AEStronglyMeasurable (fun t ↦ llogL (f t / K)) (cubeMeasure d) :=
    (continuous_llogL.comp (continuous_id.div_const K)).comp_aestronglyMeasurable
      hf.aestronglyMeasurable
  exact (lintegral_ofReal_ne_top_iff_integrable haesm
    (Eventually.of_forall fun _ ↦ llogL_nonneg _)).1 hlt.ne

/-- Integrability of `t ↦ llogL (f t)` for `f ∈ L^\Phi([0, 1]^d)`. -/
theorem integrable_llogL_of_memOrlicz {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : MemOrlicz llogLYoung f (cubeMeasure d)) :
    Integrable (fun t ↦ llogL (f t)) (cubeMeasure d) := by
  simpa using integrable_llogL_div_of_memOrlicz hf zero_lt_one

/-- Every `cubeMeasure d`-almost everywhere bounded, almost everywhere strongly measurable function
belongs to `MemOrlicz llogLYoung`. -/
theorem memOrlicz_of_ae_bound {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : AEStronglyMeasurable f (cubeMeasure d))
    (hbdd : ∃ M : ℝ, ∀ᵐ t ∂cubeMeasure d, |f t| ≤ M) :
    MemOrlicz llogLYoung f (cubeMeasure d) := by
  obtain ⟨M, hM⟩ := hbdd
  rw [memOrlicz_iff_orliczModular_lt_top isYoungFunction_llogLYoung satisfiesDelta2_llogLYoung]
  refine ⟨hf, ?_⟩; rw [orliczModular_def]
  have hle : ∀ᵐ t ∂cubeMeasure d, llogLYoung ‖f t‖₊ ≤ ENNReal.ofReal (llogL (max M 0)) :=
    hM.mono fun t ht ↦ by
      rw [llogLYoung_apply, coe_nnNorm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (monotoneOn_llogL (abs_nonneg _) (le_max_right M 0)
        (ht.trans (le_max_left M 0)))
  exact (lintegral_mono_ae hle).trans_lt (by simp [ENNReal.ofReal_lt_top])

/-- Every measurable function bounded on `unitCube d` belongs to `MemOrlicz llogLYoung`. -/
theorem memOrlicz_of_bound_on_unitCube {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : Measurable f) (hbdd : ∃ M : ℝ, ∀ t ∈ unitCube d, |f t| ≤ M) :
    MemOrlicz llogLYoung f (cubeMeasure d) :=
  let ⟨M, hM⟩ := hbdd
  memOrlicz_of_ae_bound hf.aestronglyMeasurable ⟨M, (ae_mem_unitCube d).mono fun t ht ↦ hM t ht⟩

/-- Integrability of `t ↦ llogL (f t / K)` for almost-everywhere bounded `f` and `K > 0`. -/
theorem integrable_llogL_div_of_ae_bound {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : AEStronglyMeasurable f (cubeMeasure d))
    (hbdd : ∃ M : ℝ, ∀ᵐ t ∂cubeMeasure d, |f t| ≤ M) {K : ℝ} (hK : 0 < K) :
    Integrable (fun t ↦ llogL (f t / K)) (cubeMeasure d) :=
  integrable_llogL_div_of_memOrlicz (memOrlicz_of_ae_bound hf hbdd) hK

/-- Threshold characterization: for `f ∈ L^\Phi([0, 1]^d)` and `0 < K`,
`llogLNorm d f ≤ K ↔ llogLModular d (fun t ↦ f t / K) ≤ 1`. -/
theorem llogLNorm_le_iff_llogLModular_div_le_one {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : MemOrlicz llogLYoung f (cubeMeasure d)) {K : ℝ} (hK : 0 < K) :
    llogLNorm d f ≤ K ↔ llogLModular d (fun t ↦ f t / K) ≤ 1 := by
  have hKnn : 0 < Real.toNNReal K := Real.toNNReal_pos.2 hK
  have hint := integrable_llogL_div_of_memOrlicz hf hK
  have heq_lint : (∫⁻ t, llogLYoung (‖f t‖₊ / Real.toNNReal K) ∂cubeMeasure d) =
      ENNReal.ofReal (llogLModular d (fun t ↦ f t / K)) := by
    rw [lintegral_llogLYoung_div_eq f hK, llogLModular_def,
      ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ llogL_nonneg _)]
  have hle_iff : llogLNorm d f ≤ K ↔ eLlogLNorm d f ≤ (Real.toNNReal K : ℝ≥0∞) := by
    rw [← ofReal_llogLNorm_eq_eLlogLNorm hf, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal K hK.le, ENNReal.ofReal_le_ofReal_iff hK.le]
  rw [hle_iff, eLlogLNorm_def,
    eLuxemburgNorm_le_coe_iff isYoungFunction_llogLYoung hf.aestronglyMeasurable hKnn, heq_lint,
    ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one]

/-- Exact bridge between `llogLNorm d f` and the infimum definition
$\inf\{K > 0 : \int_{[0, 1]^d} \Phi(|f(\boldsymbol{t})|/K)\,\mathrm{d}\boldsymbol{t} \le 1\}$
for every `f ∈ L^\Phi([0, 1]^d)`. -/
theorem llogLNorm_eq_sInf_setIntegral {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : MemOrlicz llogLYoung f (cubeMeasure d)) :
    llogLNorm d f = sInf {K : ℝ | 0 < K ∧ ∫ t in unitCube d, llogL (|f t| / K) ≤ 1} := by
  have hrew : ∀ {K : ℝ}, 0 < K →
      (∫ t in unitCube d, llogL (|f t| / K)) = llogLModular d (fun t ↦ f t / K) := fun {K} hK ↦ by
    rw [llogLModular_def, cubeMeasure_def]
    exact setIntegral_congr_fun (measurableSet_unitCube d) fun t _ ↦ llogL_abs_div_eq (f t) hK
  have hne : {K : ℝ | 0 < K ∧ ∫ t in unitCube d, llogL (|f t| / K) ≤ 1}.Nonempty := by
    refine ⟨llogLNorm d f + 1, by linarith [llogLNorm_nonneg d f], ?_⟩
    have hpos : 0 < llogLNorm d f + 1 := by linarith [llogLNorm_nonneg d f]
    rw [hrew hpos, ← llogLNorm_le_iff_llogLModular_div_le_one hf hpos]; linarith
  have hbdd : BddBelow {K : ℝ | 0 < K ∧ ∫ t in unitCube d, llogL (|f t| / K) ≤ 1} :=
    ⟨0, fun _ hK ↦ hK.1.le⟩
  refine le_antisymm (le_csInf hne fun K ⟨hK0, hKint⟩ ↦
    (llogLNorm_le_iff_llogLModular_div_le_one hf hK0).2 (hrew hK0 ▸ hKint)) ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hpos : 0 < llogLNorm d f + ε := add_pos_of_nonneg_of_pos (llogLNorm_nonneg d f) hε
  refine csInf_le hbdd ⟨hpos, ?_⟩
  rw [hrew hpos, ← llogLNorm_le_iff_llogLModular_div_le_one hf hpos]; linarith

/-! ### Modular Continuity, Monotonicity, Asymptotics, and Unit Attainment -/

/-- Continuity of $K \mapsto \rho_\Phi(f / K)$ on $(0, \infty)$ for any function $f \in L^\Phi$. -/
theorem continuousOn_llogLModular_div_of_memOrlicz {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : MemOrlicz llogLYoung f (cubeMeasure d)) :
    ContinuousOn (fun K : ℝ ↦ llogLModular d (fun t ↦ f t / K)) (Set.Ioi 0) := by
  intro K₀ (hK₀ : 0 < K₀); refine ContinuousAt.continuousWithinAt ?_; rw [ContinuousAt]
  have hhalf : 0 < K₀ / 2 := half_pos hK₀
  have hmem : Set.Ioi (K₀ / 2) ∈ 𝓝 K₀ := Ioi_mem_nhds (half_lt_self hK₀)
  simp_rw [llogLModular_def]
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ llogL (f t / (K₀ / 2))) ?_ ?_
    (integrable_llogL_div_of_memOrlicz hf hhalf) ?_
  · filter_upwards [hmem] with K _
    exact (continuous_llogL.comp (continuous_id.div_const K)).comp_aestronglyMeasurable
      hf.aestronglyMeasurable
  · filter_upwards [hmem] with K (hK : K₀ / 2 < K); refine Eventually.of_forall fun t ↦ ?_
    rw [Real.norm_of_nonneg (llogL_nonneg _), ← llogL_abs_div_eq (f t) (hhalf.trans hK),
      ← llogL_abs_div_eq (f t) hhalf]
    exact monotoneOn_llogL (div_nonneg (abs_nonneg _) (hhalf.trans hK).le)
      (div_nonneg (abs_nonneg _) hhalf.le) (div_le_div_of_nonneg_left (abs_nonneg _) hhalf hK.le)
  · exact Eventually.of_forall fun t ↦
      (continuous_llogL.tendsto _).comp (tendsto_const_nhds.div tendsto_id hK₀.ne')

/-- Continuity of $K \mapsto \rho_\Phi(f / K)$ on $(0, \infty)$ for almost-everywhere bounded,
almost-everywhere strongly measurable $f$. -/
theorem continuousOn_llogLModular_div {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : AEStronglyMeasurable f (cubeMeasure d))
    (hbdd : ∃ M : ℝ, ∀ᵐ t ∂cubeMeasure d, |f t| ≤ M) :
    ContinuousOn (fun K : ℝ ↦ llogLModular d (fun t ↦ f t / K)) (Set.Ioi 0) :=
  continuousOn_llogLModular_div_of_memOrlicz (memOrlicz_of_ae_bound hf hbdd)

/-- Strict antitonicity of $K \mapsto \rho_\Phi(f / K)$ on $(0, \infty)$ for any $f \in L^\Phi$
not almost everywhere zero. -/
theorem strictAntiOn_llogLModular_div_of_memOrlicz {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : MemOrlicz llogLYoung f (cubeMeasure d)) (hne : ¬(f =ᵐ[cubeMeasure d] 0)) :
    StrictAntiOn (fun K : ℝ ↦ llogLModular d (fun t ↦ f t / K)) (Set.Ioi 0) := by
  intro K₁ (hK₁ : 0 < K₁) K₂ (hK₂ : 0 < K₂) hlt; dsimp only
  rw [llogLModular_def, llogLModular_def, ← sub_pos, ← integral_sub
    (integrable_llogL_div_of_memOrlicz hf hK₁) (integrable_llogL_div_of_memOrlicz hf hK₂)]
  have hnn : ∀ t, 0 ≤ llogL (f t / K₁) - llogL (f t / K₂) := fun t ↦ by
    rw [sub_nonneg, ← llogL_abs_div_eq (f t) hK₂, ← llogL_abs_div_eq (f t) hK₁]
    exact monotoneOn_llogL (div_nonneg (abs_nonneg _) hK₂.le)
      (div_nonneg (abs_nonneg _) hK₁.le) (div_le_div_of_nonneg_left (abs_nonneg _) hK₁ hlt.le)
  rw [integral_pos_iff_support_of_nonneg hnn
    ((integrable_llogL_div_of_memOrlicz hf hK₁).sub (integrable_llogL_div_of_memOrlicz hf hK₂)),
    pos_iff_ne_zero]
  intro hnull; apply hne; rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun t (ht : f t ≠ 0) ↦ ?_) hnull
  rw [Function.mem_support, sub_ne_zero]; refine ne_of_gt ?_
  rw [← llogL_abs_div_eq (f t) hK₂, ← llogL_abs_div_eq (f t) hK₁]
  exact strictMonoOn_llogL (div_nonneg (abs_nonneg _) hK₂.le)
    (div_nonneg (abs_nonneg _) hK₁.le) (div_lt_div_of_pos_left (abs_pos.2 ht) hK₁ hlt)

/-- Strict antitonicity of $K \mapsto \rho_\Phi(f / K)$ on $(0, \infty)$ for almost-everywhere
bounded $f$ not almost everywhere zero. -/
theorem strictAntiOn_llogLModular_div {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : AEStronglyMeasurable f (cubeMeasure d))
    (hbdd : ∃ M : ℝ, ∀ᵐ t ∂cubeMeasure d, |f t| ≤ M) (hne : ¬(f =ᵐ[cubeMeasure d] 0)) :
    StrictAntiOn (fun K : ℝ ↦ llogLModular d (fun t ↦ f t / K)) (Set.Ioi 0) :=
  strictAntiOn_llogLModular_div_of_memOrlicz (memOrlicz_of_ae_bound hf hbdd) hne

private lemma exists_pos_measure_ge_of_not_ae_zero {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hne : ¬(f =ᵐ[cubeMeasure d] 0)) :
    ∃ c > 0, 0 < (cubeMeasure d {t | c ≤ |f t|}).toReal := by
  have hex : ∃ n : ℕ, cubeMeasure d {t | (1 / ((n : ℝ) + 1)) ≤ |f t|} ≠ 0 := by
    by_contra! hall; apply hne
    have hae : ∀ᵐ t ∂cubeMeasure d, ∀ n : ℕ, |f t| < 1 / ((n : ℝ) + 1) :=
      ae_all_iff.2 fun n ↦ ae_iff.2 (by simpa only [not_lt] using hall n)
    filter_upwards [hae] with t ht
    exact abs_eq_zero.1 (le_antisymm
      (le_of_tendsto_of_tendsto' (b := atTop) tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat fun n ↦ (ht n).le) (abs_nonneg _))
  obtain ⟨n, hn⟩ := hex
  exact ⟨1 / ((n : ℝ) + 1), by positivity, ENNReal.toReal_pos hn (measure_ne_top _ _)⟩

/-- Divergence $\rho_\Phi(f / K) \to +\infty$ as $K \downarrow 0$ for any $f \in L^\Phi$ not almost
everywhere zero. -/
theorem tendsto_llogLModular_div_nhdsWithin_zero_of_memOrlicz {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : MemOrlicz llogLYoung f (cubeMeasure d)) (hne : ¬(f =ᵐ[cubeMeasure d] 0)) :
    Tendsto (fun K : ℝ ↦ llogLModular d (fun t ↦ f t / K)) (𝓝[>] 0) atTop := by
  obtain ⟨c, hc, hm⟩ := exists_pos_measure_ge_of_not_ae_zero hne
  set S : Set (Fin d → ℝ) := {t | c ≤ |f t|}
  have htend_prod :
      Tendsto (fun K : ℝ ↦ (cubeMeasure d S).toReal * llogL (c / K)) (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop hm
      (tendsto_llogL_atTop.comp (Filter.Tendsto.const_mul_atTop hc tendsto_inv_nhdsGT_zero))
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ htend_prod
  filter_upwards [self_mem_nhdsWithin] with K (hK : 0 < K); rw [llogLModular_def]
  have hpt : ∀ t, Set.indicator S (fun _ ↦ llogL (c / K)) t ≤ llogL (f t / K) := fun t ↦ by
    by_cases ht : t ∈ S
    · rw [Set.indicator_of_mem ht, ← llogL_abs_div_eq (f t) hK]
      exact monotoneOn_llogL (div_nonneg hc.le hK.le) (div_nonneg (abs_nonneg _) hK.le)
        (div_le_div_of_nonneg_right ht hK.le)
    · rw [Set.indicator_of_notMem ht]; exact llogL_nonneg _
  have hmeasS : NullMeasurableSet S (cubeMeasure d) :=
    nullMeasurableSet_le aemeasurable_const hf.aestronglyMeasurable.norm.aemeasurable
  calc (cubeMeasure d S).toReal * llogL (c / K)
      = ∫ t, Set.indicator S (fun _ ↦ llogL (c / K)) t ∂cubeMeasure d := by
        rw [integral_indicator₀ hmeasS, setIntegral_const, Measure.real, smul_eq_mul]
    _ ≤ ∫ t, llogL (f t / K) ∂cubeMeasure d :=
        integral_mono ((integrable_const _).indicator₀ hmeasS)
          (integrable_llogL_div_of_memOrlicz hf hK) hpt

/-- Divergence $\rho_\Phi(f / K) \to +\infty$ as $K \downarrow 0$ for almost-everywhere bounded $f$
not almost everywhere zero. -/
theorem tendsto_llogLModular_div_nhdsWithin_zero {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : AEStronglyMeasurable f (cubeMeasure d))
    (hbdd : ∃ M : ℝ, ∀ᵐ t ∂cubeMeasure d, |f t| ≤ M) (hne : ¬(f =ᵐ[cubeMeasure d] 0)) :
    Tendsto (fun K : ℝ ↦ llogLModular d (fun t ↦ f t / K)) (𝓝[>] 0) atTop :=
  tendsto_llogLModular_div_nhdsWithin_zero_of_memOrlicz (memOrlicz_of_ae_bound hf hbdd) hne

/-- Vanishing limit $\rho_\Phi(f / K) \to 0$ as $K \to +\infty$ for any $f \in L^\Phi$. -/
theorem tendsto_llogLModular_div_atTop_of_memOrlicz {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : MemOrlicz llogLYoung f (cubeMeasure d)) :
    Tendsto (fun K : ℝ ↦ llogLModular d (fun t ↦ f t / K)) atTop (𝓝 0) := by
  simp_rw [llogLModular_def]
  rw [show (0 : ℝ) = ∫ _ : Fin d → ℝ, (0 : ℝ) ∂cubeMeasure d by simp]
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ llogL (f t)) ?_ ?_
    (integrable_llogL_of_memOrlicz hf) ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with K _
    exact (continuous_llogL.comp (continuous_id.div_const K)).comp_aestronglyMeasurable
      hf.aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with K (hK : 1 ≤ K)
    refine Eventually.of_forall fun t ↦ ?_
    have hK0 : 0 < K := zero_lt_one.trans_le hK
    rw [Real.norm_of_nonneg (llogL_nonneg _), ← llogL_abs_div_eq (f t) hK0, ← llogL_abs (f t)]
    exact monotoneOn_llogL (div_nonneg (abs_nonneg _) hK0.le) (abs_nonneg _)
      (div_le_self (abs_nonneg _) hK)
  · refine Eventually.of_forall fun t ↦ ?_
    have hc := (continuous_llogL.tendsto 0).comp
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun K : ℝ ↦ f t / K) atTop (𝓝 0))
    rwa [llogL_zero] at hc

/-- Vanishing limit $\rho_\Phi(f / K) \to 0$ as $K \to +\infty$ for almost-everywhere bounded,
almost-everywhere strongly measurable $f$. -/
theorem tendsto_llogLModular_div_atTop {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : AEStronglyMeasurable f (cubeMeasure d))
    (hbdd : ∃ M : ℝ, ∀ᵐ t ∂cubeMeasure d, |f t| ≤ M) :
    Tendsto (fun K : ℝ ↦ llogLModular d (fun t ↦ f t / K)) atTop (𝓝 0) :=
  tendsto_llogLModular_div_atTop_of_memOrlicz (memOrlicz_of_ae_bound hf hbdd)

/-- Strict positivity $0 < \|f\|_\Phi$ for any $f \in L^\Phi$ not almost everywhere zero. -/
theorem llogLNorm_pos_of_not_ae_zero_of_memOrlicz {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : MemOrlicz llogLYoung f (cubeMeasure d)) (hne : ¬(f =ᵐ[cubeMeasure d] 0)) :
    0 < llogLNorm d f :=
  lt_of_le_of_ne (llogLNorm_nonneg d f) (Ne.symm (mt (llogLNorm_eq_zero_iff hf).1 hne))

/-- Strict positivity $0 < \|f\|_\Phi$ for almost-everywhere bounded $f$ not almost everywhere
zero. -/
theorem llogLNorm_pos_of_not_ae_zero {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : AEStronglyMeasurable f (cubeMeasure d))
    (hbdd : ∃ M : ℝ, ∀ᵐ t ∂cubeMeasure d, |f t| ≤ M) (hne : ¬(f =ᵐ[cubeMeasure d] 0)) :
    0 < llogLNorm d f :=
  llogLNorm_pos_of_not_ae_zero_of_memOrlicz (memOrlicz_of_ae_bound hf hbdd) hne

/-- Unit modular attainment $\rho_\Phi(f / \|f\|_\Phi) = 1$ for any $f \in L^\Phi$ not almost
everywhere zero. -/
theorem llogLModular_div_llogLNorm_eq_one_of_memOrlicz {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : MemOrlicz llogLYoung f (cubeMeasure d)) (hne : ¬(f =ᵐ[cubeMeasure d] 0)) :
    llogLModular d (fun t ↦ f t / llogLNorm d f) = 1 := by
  have hr := llogLNorm_pos_of_not_ae_zero_of_memOrlicz hf hne
  have hr' : 0 < luxemburgNorm llogL f (cubeMeasure d) := by rwa [← llogLNorm_def]
  have h1 := integral_div_luxemburgNorm_eq_one isNFunction_llogL one_le_two
    hasScalingBounds_llogL hf hr'
  rw [llogLModular_def, llogLNorm_def]
  exact (integral_congr_ae (Eventually.of_forall fun t ↦ by
    rw [← llogL_abs_div_eq (f t) hr', Real.norm_eq_abs])).trans h1

/-- Unit modular attainment $\rho_\Phi(f / \|f\|_\Phi) = 1$ for almost-everywhere bounded $f$ not
almost everywhere zero. -/
theorem llogLModular_div_llogLNorm_eq_one {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : AEStronglyMeasurable f (cubeMeasure d))
    (hbdd : ∃ M : ℝ, ∀ᵐ t ∂cubeMeasure d, |f t| ≤ M) (hne : ¬(f =ᵐ[cubeMeasure d] 0)) :
    llogLModular d (fun t ↦ f t / llogLNorm d f) = 1 :=
  llogLModular_div_llogLNorm_eq_one_of_memOrlicz (memOrlicz_of_ae_bound hf hbdd) hne

/-- Modular bound $\rho_\Phi(f / K) \le 1$ whenever $K \ge \|f\|_\Phi$ and $f \in L^\Phi$ is not
almost everywhere zero. -/
theorem llogLModular_div_le_one_of_llogLNorm_le_of_memOrlicz {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : MemOrlicz llogLYoung f (cubeMeasure d)) (hne : ¬(f =ᵐ[cubeMeasure d] 0))
    {K : ℝ} (hK : llogLNorm d f ≤ K) :
    llogLModular d (fun t ↦ f t / K) ≤ 1 :=
  (llogLNorm_le_iff_llogLModular_div_le_one hf
    ((llogLNorm_pos_of_not_ae_zero_of_memOrlicz hf hne).trans_le hK)).1 hK

/-- Modular bound $\rho_\Phi(f / K) \le 1$ whenever $K \ge \|f\|_\Phi$ for almost-everywhere
bounded $f$ not almost everywhere zero. -/
theorem llogLModular_div_le_one_of_llogLNorm_le {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : AEStronglyMeasurable f (cubeMeasure d))
    (hbdd : ∃ M : ℝ, ∀ᵐ t ∂cubeMeasure d, |f t| ≤ M) (hne : ¬(f =ᵐ[cubeMeasure d] 0))
    {K : ℝ} (hK : llogLNorm d f ≤ K) :
    llogLModular d (fun t ↦ f t / K) ≤ 1 :=
  llogLModular_div_le_one_of_llogLNorm_le_of_memOrlicz (memOrlicz_of_ae_bound hf hbdd) hne hK

/-! ### The Constant $\kappa$ and Continuous Embedding into $L_1$ -/

/-- The unique positive root $\kappa > 0$ of $\Phi(\kappa) = \kappa \log(1 + \kappa) = 1$, defined
via `MeasureTheory.nFunctionInv llogL 1`. -/
def kappa : ℝ := nFunctionInv llogL 1
theorem kappa_def : kappa = nFunctionInv llogL 1 := (rfl)

/-- `kappa` is strictly positive. -/
theorem kappa_pos : 0 < kappa := by
  have h := isNFunction_llogL.strictMonoOn_nFunctionInv (Set.mem_Ici.2 le_rfl)
    (Set.mem_Ici.2 zero_le_one) zero_lt_one
  rwa [nFunctionInv_zero, ← kappa_def] at h

/-- Nonnegativity of `kappa`. -/
theorem kappa_nonneg : 0 ≤ kappa := kappa_pos.le

@[simp, grind =] theorem llogL_kappa : llogL kappa = 1 := by
  rw [kappa_def]; exact isNFunction_llogL.apply_nFunctionInv zero_le_one

/-- Explicit logarithmic equation $\kappa \log(1 + \kappa) = 1$. -/
theorem kappa_mul_log : kappa * Real.log (1 + kappa) = 1 := by
  have h := llogL_kappa; rwa [llogL_of_nonneg kappa_nonneg] at h

/-- Existence and uniqueness of $\kappa > 0$ solving $k \log(1 + k) = 1$. -/
theorem existsUnique_kappa : ∃! k : ℝ, 0 < k ∧ k * Real.log (1 + k) = 1 := by
  refine ⟨kappa, ⟨kappa_pos, kappa_mul_log⟩, fun k ⟨hk, heq⟩ ↦ ?_⟩
  exact strictMonoOn_llogL.injOn hk.le kappa_nonneg
    (by rw [llogL_of_nonneg hk.le, heq, llogL_kappa])

/-- Explicit numerical bracket $1 < \kappa < 2$. -/
theorem one_lt_kappa_and_kappa_lt_two : 1 < kappa ∧ kappa < 2 := by
  constructor
  · by_contra hle; push Not at hle
    have hm := monotoneOn_llogL kappa_nonneg zero_le_one hle
    rw [llogL_kappa, llogL_of_nonneg zero_le_one, one_mul, one_add_one_eq_two] at hm
    have hlog4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
    have hlog9 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    have hsum : Real.log 2 = Real.log (4 / 3) + Real.log (3 / 2) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    linarith
  · by_contra hge; push Not at hge
    have hm : (2 : ℝ) * Real.log (1 + 2) ≤ 1 := by
      simpa [llogL_kappa, llogL_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)] using
        monotoneOn_llogL (zero_le_two : (0 : ℝ) ≤ 2) kappa_nonneg hge
    have h := mul_le_mul_of_nonneg_left (log_one_add_ge_div (t := (2 : ℝ)) zero_le_two) zero_le_two
    have hbad : (2 : ℝ) * (2 / (1 + 2)) ≤ 1 := h.trans hm
    norm_num at hbad

/-- Real Luxemburg norm of the constant function $1$ on $[0, 1]^d$ equals $\kappa^{-1}$. -/
@[simp] theorem llogLNorm_const_one (d : ℕ) : llogLNorm d (fun _ ↦ 1) = kappa⁻¹ := by
  have hmem : MemOrlicz llogLYoung (fun _ : Fin d → ℝ ↦ (1 : ℝ)) (cubeMeasure d) :=
    memOrlicz_of_bound_on_unitCube measurable_const ⟨1, fun _ _ ↦ by norm_num⟩
  have hne : ¬((fun _ : Fin d → ℝ ↦ (1 : ℝ)) =ᵐ[cubeMeasure d] 0) := fun hae ↦ by
    have h0 : cubeMeasure d Set.univ = 0 :=
      measure_mono_null (fun _ _ ↦ by norm_num) (ae_iff.1 hae)
    simp at h0
  have hmod1 := llogLModular_div_llogLNorm_eq_one_of_memOrlicz hmem hne
  have hr := llogLNorm_pos_of_not_ae_zero_of_memOrlicz hmem hne
  rw [llogLModular_def, integral_const, probReal_univ, one_smul] at hmod1
  have hinv_eq : 1 / llogLNorm d (fun _ ↦ 1) = kappa :=
    strictMonoOn_llogL.injOn (one_div_nonneg.2 hr.le) kappa_nonneg (hmod1.trans llogL_kappa.symm)
  rw [one_div] at hinv_eq; exact inv_eq_iff_eq_inv.1 hinv_eq

@[simp]
theorem eLlogLNorm_const_one (d : ℕ) : eLlogLNorm d (fun _ ↦ 1) = ENNReal.ofReal kappa⁻¹ := by
  have hmem : MemOrlicz llogLYoung (fun _ : Fin d → ℝ ↦ (1 : ℝ)) (cubeMeasure d) :=
    memOrlicz_of_bound_on_unitCube measurable_const ⟨1, fun _ _ ↦ by norm_num⟩
  rw [← ofReal_llogLNorm_eq_eLlogLNorm hmem, llogLNorm_const_one]

/-- Every function in $L^\Phi([0, 1]^d)$ is integrable on $[0, 1]^d$. -/
theorem integrable_of_memOrlicz_llogL {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : MemOrlicz llogLYoung f (cubeMeasure d)) :
    Integrable f (cubeMeasure d) := by
  have hint_phi := integrable_llogL_of_memOrlicz hf
  have hsec : ∀ t : ℝ, ‖t‖ ≤ (1 / Real.log 2) * (llogL 1 + llogL t) := fun t ↦ by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hs := isNFunction_llogL.secant_mul_le_add (a := 1) (t := |t|) zero_lt_one
    have hl1 : llogL 1 = Real.log 2 := by
      rw [llogL_of_nonneg zero_le_one, one_mul, one_add_one_eq_two]
    rw [hl1, div_one, llogL_abs] at hs
    rw [Real.norm_eq_abs, hl1, one_div_mul_eq_div, le_div_iff₀ hlog2, mul_comm]; exact hs
  have hint_dom : Integrable (fun x : Fin d → ℝ ↦ (1 / Real.log 2) * (llogL 1 + llogL (f x)))
      (cubeMeasure d) := ((integrable_const (llogL 1)).add hint_phi).const_mul (1 / Real.log 2)
  exact hint_dom.mono' hf.aestronglyMeasurable (Eventually.of_forall fun x ↦ hsec (f x))

/-- Extended $L_1$ embedding: $\|f\|_{L_1} \le \kappa \|f\|_\Phi$ in $[0, \infty]$ for every
almost-everywhere strongly measurable $f$ on $[0, 1]^d$. -/
theorem eLpNorm_one_le_kappa_mul_eLlogLNorm_of_aestronglyMeasurable {d : ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf : AEStronglyMeasurable f (cubeMeasure d)) :
    eLpNorm f 1 (cubeMeasure d) ≤ ENNReal.ofReal kappa * eLlogLNorm d f := by
  rcases eq_or_ne (eLlogLNorm d f) ∞ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 kappa_pos).ne']; exact le_top
  have hmem : MemOrlicz llogLYoung f (cubeMeasure d) :=
    memOrlicz_iff.2 ⟨hf, by rw [← eLlogLNorm_def]; exact hfin.lt_top⟩
  have hint : Integrable f (cubeMeasure d) := integrable_of_memOrlicz_llogL hmem
  rcases eq_or_ne (eLlogLNorm d f) 0 with h0 | hne0
  · have hae0 := (eLlogLNorm_eq_zero_iff hf).1 h0
    rw [h0, mul_zero, eLpNorm_congr_ae hae0, eLpNorm_zero]
  set r := llogLNorm d f with hr_def
  have hr : 0 < r := by
    rw [hr_def, llogLNorm_eq_toReal_eLlogLNorm]; exact ENNReal.toReal_pos hne0 hfin
  have hne_ae : ¬(f =ᵐ[cubeMeasure d] 0) := fun hae ↦ hne0 ((eLlogLNorm_eq_zero_iff hf).2 hae)
  have hmod := llogLModular_div_llogLNorm_eq_one_of_memOrlicz hmem hne_ae
  have hint_norm_phi : Integrable (llogL ∘ fun t ↦ ‖f t‖ / r) (cubeMeasure d) :=
    (integrable_llogL_div_of_memOrlicz hmem hr).congr (Eventually.of_forall fun t ↦ by
      dsimp only [Function.comp_apply]; rw [Real.norm_eq_abs, llogL_abs_div_eq (f t) hr])
  have hjensen := convexOn_llogL.map_integral_le continuous_llogL.continuousOn isClosed_univ
    (Eventually.of_forall fun _ ↦ Set.mem_univ _) (hint.norm.div_const r) hint_norm_phi
  have hmod' : ∫ t, llogL (‖f t‖ / r) ∂cubeMeasure d = 1 := by
    rw [← hmod, llogLModular_def, ← hr_def]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by
      dsimp only; rw [Real.norm_eq_abs, llogL_abs_div_eq (f t) hr])
  have hle_phi : llogL ((∫ t, ‖f t‖ ∂cubeMeasure d) / r) ≤ llogL kappa := by
    rw [integral_div] at hjensen; exact hjensen.trans (hmod'.trans_le (by rw [llogL_kappa]))
  have hdiv_le : (∫ t, ‖f t‖ ∂cubeMeasure d) / r ≤ kappa := by
    by_contra hgt; push Not at hgt
    exact (strictMonoOn_llogL kappa_nonneg
      (div_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) hr.le) hgt).not_ge hle_phi
  rw [eLpNorm_one_eq_lintegral_eNorm hf, ← ofReal_integral_norm_eq_lintegral_eNorm hint,
    ← ofReal_llogLNorm_eq_eLlogLNorm hmem, ← ENNReal.ofReal_mul kappa_nonneg]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hr).1 hdiv_le)

/-- Extended $L_1$ embedding: $\|f\|_{L_1} \le \kappa \|f\|_\Phi$ in $[0, \infty]$ for every
measurable $f$ on $[0, 1]^d$. -/
theorem eLpNorm_one_le_kappa_mul_eLlogLNorm {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) :
    eLpNorm f 1 (cubeMeasure d) ≤ ENNReal.ofReal kappa * eLlogLNorm d f :=
  eLpNorm_one_le_kappa_mul_eLlogLNorm_of_aestronglyMeasurable hf.aestronglyMeasurable

/-- Real $L_1$ embedding: $\int_{[0, 1]^d} |f(\boldsymbol{t})|\,\mathrm{d}\boldsymbol{t} \le
\kappa \|f\|_\Phi$ for every $f \in L^\Phi([0, 1]^d)$. -/
theorem integral_abs_le_kappa_mul_llogLNorm {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : MemOrlicz llogLYoung f (cubeMeasure d)) :
    ∫ t, |f t| ∂cubeMeasure d ≤ kappa * llogLNorm d f := by
  have hint := integrable_of_memOrlicz_llogL hf
  have he := eLpNorm_one_le_kappa_mul_eLlogLNorm_of_aestronglyMeasurable hf.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hint,
    ← ofReal_llogLNorm_eq_eLlogLNorm hf, ← ENNReal.ofReal_mul kappa_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg kappa_nonneg (llogLNorm_nonneg d f))] at he
  simpa only [Real.norm_eq_abs] using he

/-! ### Continuous Embeddings from $L_p$ ($p > 1$), $L_2$, and $L_\infty$ -/

/-- Pointwise power domination $\Phi(t) \le \frac{1}{r - 1} t^r$ for $r \in (1, 2]$ and
$t \ge 0$. -/
theorem llogL_le_one_div_sub_mul_rpow {r t : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (ht : 0 ≤ t) :
    llogL t ≤ (1 / (r - 1)) * t ^ r := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [Real.zero_rpow (by linarith : r ≠ 0)]
  have hr_sub_pos : 0 < r - 1 := sub_pos.2 hr1
  have hlog : (r - 1) * Real.log (1 + t) ≤ t ^ (r - 1) := by
    calc (r - 1) * Real.log (1 + t)
        = Real.log ((1 + t) ^ (r - 1)) := (Real.log_rpow (by linarith) (r - 1)).symm
      _ ≤ (1 + t) ^ (r - 1) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) _)
      _ ≤ (1 ^ (r - 1) + t ^ (r - 1)) - 1 :=
        sub_le_sub_right
          (Real.rpow_add_le_add_rpow zero_le_one ht hr_sub_pos.le (by linarith)) 1
      _ = t ^ (r - 1) := by simp
  have hlog' : Real.log (1 + t) ≤ (1 / (r - 1)) * t ^ (r - 1) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hr_sub_pos]; linarith
  calc llogL t = t * Real.log (1 + t) := llogL_of_nonneg ht
    _ ≤ t * ((1 / (r - 1)) * t ^ (r - 1)) := mul_le_mul_of_nonneg_left hlog' ht
    _ = (1 / (r - 1)) * (t * t ^ (r - 1)) := by ring
    _ = (1 / (r - 1)) * t ^ r := by rw [← Real.rpow_one_add' ht (by linarith), add_sub_cancel]

/-- Quadratic bound $\Phi(t) \le t^2$ for all $t \in \mathbb{R}$. -/
theorem llogL_le_sq (t : ℝ) : llogL t ≤ t ^ 2 := by
  have h := llogL_le_one_div_sub_mul_rpow (r := 2) (t := |t|) one_lt_two le_rfl (abs_nonneg t)
  rw [llogL_abs, Real.rpow_two, sq_abs] at h; linarith

private lemma eLlogLNorm_le_const_mul_eLpNorm_of_le_two {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2)
    {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : AEStronglyMeasurable f (cubeMeasure d)) :
    eLlogLNorm d f ≤
      ENNReal.ofReal ((1 / (r - 1)) ^ (1 / r)) * eLpNorm f (ENNReal.ofReal r) (cubeMeasure d) := by
  have hr0 : 0 < r := zero_lt_one.trans hr1; have hr_sub : 0 < r - 1 := sub_pos.2 hr1
  set C : ℝ := (1 / (r - 1)) ^ (1 / r)
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (one_div_pos.2 hr_sub) (1 / r)
  have hCr : C ^ r = 1 / (r - 1) := by
    dsimp [C]; rw [← Real.rpow_mul (one_div_pos.2 hr_sub).le, one_div_mul_cancel hr0.ne',
      Real.rpow_one]
  rcases eq_or_ne (eLpNorm f (ENNReal.ofReal r) (cubeMeasure d)) ∞ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hC_pos).ne']; exact le_top
  rcases eq_or_ne (eLpNorm f (ENNReal.ofReal r) (cubeMeasure d)) 0 with h0 | hne0
  · have hae0 : f =ᵐ[cubeMeasure d] 0 :=
      (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.2 hr0).ne').1 h0
    rw [h0, mul_zero, (eLlogLNorm_eq_zero_iff hf).2 hae0]
  set L : ℝ := (eLpNorm f (ENNReal.ofReal r) (cubeMeasure d)).toReal
  have hL_pos : 0 < L := ENNReal.toReal_pos hne0 hfin
  set K : ℝ := C * L; have hK_pos : 0 < K := mul_pos hC_pos hL_pos
  have hrhs : ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal r) (cubeMeasure d) =
      (Real.toNNReal K : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul hC_pos.le, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal K hK_pos.le]
  rw [hrhs, eLlogLNorm_def,
    eLuxemburgNorm_le_coe_iff isYoungFunction_llogLYoung hf (Real.toNNReal_pos.2 hK_pos),
    lintegral_llogLYoung_div_eq f hK_pos]
  have hpt : ∀ t, ENNReal.ofReal (llogL (f t / K)) ≤
      ENNReal.ofReal (1 / (r - 1) / K ^ r) * ‖f t‖ₑ ^ r := fun t ↦ by
    have h1 := llogL_le_one_div_sub_mul_rpow hr1 hr2 (div_nonneg (abs_nonneg (f t)) hK_pos.le)
    rw [llogL_abs_div_eq (f t) hK_pos, Real.div_rpow (abs_nonneg (f t)) hK_pos.le,
      ← mul_div_assoc, mul_div_right_comm] at h1
    refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le,
      ← Real.norm_eq_abs, ofReal_norm]
  have hconst_eq : ENNReal.ofReal (1 / (r - 1) / K ^ r) = (ENNReal.ofReal L ^ r)⁻¹ := by
    have hKr : K ^ r = 1 / (r - 1) * L ^ r := by
      dsimp [K]; rw [Real.mul_rpow hC_pos.le hL_pos.le, hCr]
    rw [hKr, div_mul_eq_div_div, div_self (one_div_pos.2 hr_sub).ne', one_div,
      ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hL_pos r),
      ← ENNReal.ofReal_rpow_of_pos hL_pos]
  have hlint_r : ∫⁻ t, ‖f t‖ₑ ^ r ∂cubeMeasure d = ENNReal.ofReal L ^ r := by
    have heq := eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (ENNReal.ofReal_pos.2 hr0).ne' ENNReal.ofReal_ne_top hf
    rw [ENNReal.toReal_ofReal hr0.le] at heq
    have hpow : eLpNorm f (ENNReal.ofReal r) (cubeMeasure d) ^ r =
        ∫⁻ t, ‖f t‖ₑ ^ r ∂cubeMeasure d := by
      rw [heq, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
    rw [← hpow, ENNReal.ofReal_toReal hfin]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hconst_eq, hlint_r,
    ENNReal.inv_mul_cancel
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hL_pos) ENNReal.ofReal_ne_top).ne'
      (ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.ofReal_ne_top)]

/-- Continuous embedding $L_p([0, 1]^d) \hookrightarrow L^\Phi([0, 1]^d)$ in extended norms: for
every $p > 1$, there exists a dimension-independent constant $C_p > 0$ such that
$\|f\|_\Phi \le C_p \|f\|_{L_p}$ for every $d \in \mathbb{N}$ and every measurable $f$ on
$[0, 1]^d$. -/
theorem exists_eLlogLNorm_le_const_mul_eLpNorm {p : ℝ} (hp : 1 < p) :
    ∃ C > 0, ∀ (d : ℕ) (f : (Fin d → ℝ) → ℝ), Measurable f →
      eLlogLNorm d f ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (cubeMeasure d) := by
  set r : ℝ := min p 2; have hr1 : 1 < r := lt_min hp one_lt_two
  refine ⟨(1 / (r - 1)) ^ (1 / r),
    Real.rpow_pos_of_pos (one_div_pos.2 (sub_pos.2 hr1)) (1 / r), fun d f hf ↦ ?_⟩
  exact (eLlogLNorm_le_const_mul_eLpNorm_of_le_two hr1 (min_le_right p 2)
    hf.aestronglyMeasurable).trans (mul_le_mul_of_nonneg_left
      (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (min_le_left p 2))) zero_le)

/-- Every function in $L_p([0, 1]^d)$ ($p > 1$) belongs to $L^\Phi([0, 1]^d)$. -/
theorem memOrlicz_of_memLp {d : ℕ} {p : ℝ} (hp : 1 < p) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (cubeMeasure d)) :
    MemOrlicz llogLYoung f (cubeMeasure d) := by
  set r : ℝ := min p 2; have hr1 : 1 < r := lt_min hp one_lt_two
  have hle := (eLlogLNorm_le_const_mul_eLpNorm_of_le_two hr1 (min_le_right p 2)
    hf.aestronglyMeasurable).trans (mul_le_mul_of_nonneg_left
      (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (min_le_left p 2))) zero_le)
  refine memOrlicz_iff.2 ⟨hf.aestronglyMeasurable, ?_⟩; rw [← eLlogLNorm_def]
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

/-- Real-valued $L_p \hookrightarrow L^\Phi$ embedding ($p > 1$) on `MemLp` functions, with a
dimension-independent constant $C_p > 0$. -/
theorem exists_llogLNorm_le_const_mul_lpNorm {p : ℝ} (hp : 1 < p) :
    ∃ C > 0, ∀ (d : ℕ) (f : (Fin d → ℝ) → ℝ),
      MemLp f (ENNReal.ofReal p) (cubeMeasure d) →
        llogLNorm d f ≤ C * (eLpNorm f (ENNReal.ofReal p) (cubeMeasure d)).toReal := by
  set r : ℝ := min p 2; have hr1 : 1 < r := lt_min hp one_lt_two
  set C : ℝ := (1 / (r - 1)) ^ (1 / r)
  have hC : 0 < C := Real.rpow_pos_of_pos (one_div_pos.2 (sub_pos.2 hr1)) (1 / r)
  refine ⟨C, hC, fun d f hf ↦ ?_⟩
  have hle := (eLlogLNorm_le_const_mul_eLpNorm_of_le_two hr1 (min_le_right p 2)
    hf.aestronglyMeasurable).trans (mul_le_mul_of_nonneg_left
      (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (min_le_left p 2))) zero_le)
  rw [llogLNorm_eq_toReal_eLlogLNorm]
  have hm := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_lt_top.ne) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le] at hm

/-- Explicit constant-$1$ $L_2 \hookrightarrow L^\Phi$ norm bound:
$\|f\|_\Phi \le \left(\int_{[0, 1]^d} f(\boldsymbol{t})^2\,\mathrm{d}\boldsymbol{t}\right)^{1/2}$
for every $f \in L_2([0, 1]^d)$. -/
theorem llogLNorm_le_l2Norm {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f (ENNReal.ofReal 2) (cubeMeasure d)) :
    llogLNorm d f ≤ Real.sqrt (∫ t, (f t) ^ 2 ∂cubeMeasure d) := by
  have hle := eLlogLNorm_le_const_mul_eLpNorm_of_le_two (r := 2) one_lt_two le_rfl
    hf.aestronglyMeasurable
  rw [show ((1 : ℝ) / ((2 : ℝ) - 1)) ^ ((1 : ℝ) / 2) = 1 by norm_num,
    ENNReal.ofReal_one, one_mul] at hle
  have hm := ENNReal.toReal_mono hf.eLpNorm_lt_top.ne hle
  rw [← llogLNorm_eq_toReal_eLlogLNorm] at hm
  have heq := eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (ENNReal.ofReal_pos.2 two_pos).ne' ENNReal.ofReal_ne_top hf.aestronglyMeasurable
  rw [ENNReal.toReal_ofReal zero_le_two] at heq
  have hpow_lt : ∫⁻ t, ‖f t‖ₑ ^ (2 : ℝ) ∂cubeMeasure d < ∞ := by
    have hpow : eLpNorm f (ENNReal.ofReal 2) (cubeMeasure d) ^ (2 : ℝ) =
        ∫⁻ t, ‖f t‖ₑ ^ (2 : ℝ) ∂cubeMeasure d := by
      rw [heq, ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
    rw [← hpow]; exact ENNReal.rpow_lt_top_of_nonneg zero_le_two hf.eLpNorm_lt_top.ne
  have hlint_eq : (∫⁻ t, ‖f t‖ₑ ^ (2 : ℝ) ∂cubeMeasure d) =
      ∫⁻ t, ENNReal.ofReal ((f t) ^ 2) ∂cubeMeasure d := lintegral_congr fun t ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
      Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hint_sq : Integrable (fun t ↦ (f t) ^ 2) (cubeMeasure d) :=
    (lintegral_ofReal_ne_top_iff_integrable (hf.aestronglyMeasurable.pow 2)
      (Eventually.of_forall fun t ↦ sq_nonneg (f t))).1 (hlint_eq ▸ hpow_lt.ne)
  refine hm.trans_eq ?_
  rw [heq, hlint_eq,
    ← ofReal_integral_eq_lintegral_ofReal hint_sq (Eventually.of_forall fun t ↦ sq_nonneg (f t)),
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (integral_nonneg fun t ↦ sq_nonneg (f t)),
    Real.sqrt_eq_rpow]

/-- Explicit $L_\infty \hookrightarrow L^\Phi$ bound: if $|f(\boldsymbol{t})| \le M$ on $[0, 1]^d$
with $0 \le M$, then $\|f\|_\Phi \le \kappa^{-1} M$. -/
theorem llogLNorm_le_inv_kappa_mul_bound {d : ℕ} {f : (Fin d → ℝ) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ t ∈ unitCube d, |f t| ≤ M) :
    llogLNorm d f ≤ kappa⁻¹ * M := by
  have hg_mem : MemOrlicz llogLYoung (fun _ : Fin d → ℝ ↦ M) (cubeMeasure d) :=
    memOrlicz_of_bound_on_unitCube measurable_const ⟨M, fun _ _ ↦ le_of_eq (abs_of_nonneg hM)⟩
  have hle := llogLNorm_mono_ae (f := f) hg_mem
    ((ae_mem_unitCube d).mono fun t ht ↦ (hbound t ht).trans_eq (abs_of_nonneg hM).symm)
  have hg_eq : (fun _ : Fin d → ℝ ↦ M) = fun _ ↦ M * (1 : ℝ) := by ext; simp
  rwa [hg_eq, llogLNorm_const_mul, abs_of_nonneg hM, llogLNorm_const_one, mul_comm] at hle

/-! ### Local, Weighted, Minimal, QMC, and Initial Discrepancies -/

/-- Strict coordinatewise order $\boldsymbol{x} < \boldsymbol{t}$, meaning $x_j < t_j$ for every
$j \in \{1, \ldots, d\}$. -/
def coordLt {d : ℕ} (x t : Fin d → ℝ) : Prop := ∀ j : Fin d, x j < t j
@[simp, grind =] theorem coordLt_iff {d : ℕ} {x t : Fin d → ℝ} :
    coordLt x t ↔ ∀ j : Fin d, x j < t j := Iff.rfl

/-- Decidability of `coordLt x t`. -/
instance instDecidableCoordLt {d : ℕ} (x t : Fin d → ℝ) : Decidable (coordLt x t) :=
  decidable_of_iff (∀ j : Fin d, x j < t j) coordLt_iff.symm

/-- `{t | coordLt x t}` expressed as a universal product of open rays. -/
theorem setOf_coordLt_eq_univ_pi {d : ℕ} (x : Fin d → ℝ) :
    {t : Fin d → ℝ | coordLt x t} = Set.univ.pi fun j : Fin d ↦ Set.Ioi (x j) := by
  ext t; simp [coordLt_iff]

/-- `{t | coordLt x t}` is an open set in $\mathbb{R}^d$. -/
theorem isOpen_coordLt {d : ℕ} (x : Fin d → ℝ) : IsOpen {t : Fin d → ℝ | coordLt x t} := by
  rw [setOf_coordLt_eq_univ_pi]; exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi

/-- `{t | coordLt x t}` is Borel measurable in $\mathbb{R}^d$. -/
@[measurability] theorem measurableSet_coordLt {d : ℕ} (x : Fin d → ℝ) :
    MeasurableSet {t : Fin d → ℝ | coordLt x t} := (isOpen_coordLt x).measurableSet

/-- Weighted empirical counting function
$G_{\mathcal{P}, \mathcal{A}}(\boldsymbol{t}) = \sum_{k=1}^N a_k \mathbf{1}_{\{\boldsymbol{x}_k <
\boldsymbol{t}\}}$. -/
def weightedCount {N d : ℕ} (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ) (t : Fin d → ℝ) : ℝ :=
  ∑ k : Fin N, Set.indicator {s | coordLt (P k) s} (fun _ ↦ a k) t
theorem weightedCount_def {N d : ℕ} (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ) (t : Fin d → ℝ) :
    weightedCount P a t =
      ∑ k : Fin N, Set.indicator {s | coordLt (P k) s} (fun _ ↦ a k) t := (rfl)

@[simp, grind =] theorem weightedCount_zero {d : ℕ} (P : Fin 0 → Fin d → ℝ) (a : Fin 0 → ℝ)
    (t : Fin d → ℝ) : weightedCount P a t = 0 := by simp [weightedCount_def]

/-- `weightedCount P a` is Borel measurable on $\mathbb{R}^d$. -/
@[fun_prop] theorem measurable_weightedCount {N d : ℕ} (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ) :
    Measurable (weightedCount P a) := by
  rw [show weightedCount P a = fun t ↦ ∑ k : Fin N,
    Set.indicator {s | coordLt (P k) s} (fun _ ↦ a k) t from funext (weightedCount_def P a)]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    measurable_const.indicator (measurableSet_coordLt (P k))

/-- Nonnegativity of `weightedCount P a t` when all weights $a_k \ge 0$. -/
theorem weightedCount_nonneg {N d : ℕ} {P : Fin N → Fin d → ℝ} {a : Fin N → ℝ}
    (ha : ∀ k, 0 ≤ a k) (t : Fin d → ℝ) : 0 ≤ weightedCount P a t := by
  rw [weightedCount_def]
  exact Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ ha k) t

/-- Pointwise bound $|G_{\mathcal{P}, \mathcal{A}}(\boldsymbol{t})| \le \sum_{k=1}^N |a_k|$. -/
theorem abs_weightedCount_le {N d : ℕ} (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ) (t : Fin d → ℝ) :
    |weightedCount P a t| ≤ ∑ k : Fin N, |a k| := by
  rw [weightedCount_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  by_cases h : t ∈ {s | coordLt (P k) s}
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h, abs_zero]; exact abs_nonneg _

/-- Anchored box volume $v_d(\boldsymbol{t}) = \prod_{j=1}^d t_j$. -/
def boxVolume (d : ℕ) (t : Fin d → ℝ) : ℝ := ∏ j : Fin d, t j
theorem boxVolume_def (d : ℕ) (t : Fin d → ℝ) : boxVolume d t = ∏ j : Fin d, t j := (rfl)

@[simp] theorem boxVolume_zero_dim (t : Fin 0 → ℝ) : boxVolume 0 t = 1 := by simp [boxVolume_def]
@[simp] theorem boxVolume_one (d : ℕ) : boxVolume d 1 = 1 := by simp [boxVolume_def]

/-- Continuity of `boxVolume d` on $\mathbb{R}^d$. -/
@[fun_prop] theorem continuous_boxVolume (d : ℕ) : Continuous (boxVolume d) := by
  rw [show boxVolume d = fun t : Fin d → ℝ ↦ ∏ j : Fin d, t j from funext (boxVolume_def d)]
  fun_prop

/-- Borel measurability of `boxVolume d` on $\mathbb{R}^d$. -/
@[fun_prop] theorem measurable_boxVolume (d : ℕ) : Measurable (boxVolume d) :=
  (continuous_boxVolume d).measurable

/-- Nonnegativity $0 \le v_d(\boldsymbol{t})$ on $[0, 1]^d$. -/
theorem boxVolume_nonneg {d : ℕ} {t : Fin d → ℝ} (ht : t ∈ unitCube d) : 0 ≤ boxVolume d t := by
  rw [boxVolume_def]; exact Finset.prod_nonneg fun j _ ↦ (mem_unitCube.1 ht j).1

/-- Upper bound $v_d(\boldsymbol{t}) \le 1$ on $[0, 1]^d$. -/
theorem boxVolume_le_one {d : ℕ} {t : Fin d → ℝ} (ht : t ∈ unitCube d) : boxVolume d t ≤ 1 := by
  rw [boxVolume_def]
  exact Finset.prod_le_one₀ (fun j _ ↦ (mem_unitCube.1 ht j).1) (fun j _ ↦ (mem_unitCube.1 ht j).2)

/-- Absolute-value bound $|v_d(\boldsymbol{t})| \le 1$ on $[0, 1]^d$. -/
theorem abs_boxVolume_le_one {d : ℕ} {t : Fin d → ℝ} (ht : t ∈ unitCube d) :
    |boxVolume d t| ≤ 1 := by
  rw [abs_of_nonneg (boxVolume_nonneg ht)]; exact boxVolume_le_one ht

/-- `boxVolume d` belongs to $L^\Phi([0, 1]^d)$. -/
theorem memOrlicz_boxVolume (d : ℕ) : MemOrlicz llogLYoung (boxVolume d) (cubeMeasure d) :=
  memOrlicz_of_bound_on_unitCube (measurable_boxVolume d) ⟨1, fun _ ht ↦ abs_boxVolume_le_one ht⟩

/-- Exact $L_1$ expectation $\int_{[0, 1]^d} v_d(\boldsymbol{t})\,\mathrm{d}\boldsymbol{t} =
1 / 2^d$. -/
theorem integral_boxVolume (d : ℕ) :
    ∫ t, boxVolume d t ∂cubeMeasure d = 1 / (2 : ℝ) ^ d := by
  simp_rw [cubeMeasure_eq_pi, boxVolume_def]
  rw [integral_fintype_prod_eq_pow (f := fun x : ℝ ↦ x)
    (μ := volume.restrict (Set.Icc (0 : ℝ) 1))]
  have h1d : ∫ x : ℝ, x ∂volume.restrict (Set.Icc (0 : ℝ) 1) = 1 / 2 := by
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), integral_id]
    norm_num
  rw [h1d, Fintype.card_fin, one_div_pow]

/-- Exact signed-exponent form $\int_{[0, 1]^d} v_d(\boldsymbol{t})\,\mathrm{d}\boldsymbol{t} =
2^{-d}$. -/
theorem integral_boxVolume_eq_zpow (d : ℕ) :
    ∫ t, boxVolume d t ∂cubeMeasure d = (2 : ℝ) ^ (-(d : ℤ)) := by
  rw [integral_boxVolume, zpow_neg, zpow_natCast, one_div]

/-- `boxVolume d` is not almost everywhere zero on $[0, 1]^d$. -/
theorem not_ae_zero_boxVolume (d : ℕ) : ¬(boxVolume d =ᵐ[cubeMeasure d] 0) := by
  intro hae
  have h0 : ∫ t, boxVolume d t ∂cubeMeasure d = 0 := by rw [integral_congr_ae hae]; simp
  rw [integral_boxVolume] at h0; exact (one_div_pos.2 (pow_pos two_pos d)).ne' h0

/-- Generalized local discrepancy function
$\Delta_{\mathcal{P}, \mathcal{A}}(\boldsymbol{t}) = G_{\mathcal{P}, \mathcal{A}}(\boldsymbol{t}) -
v_d(\boldsymbol{t})$. -/
def discrepancyFun {N d : ℕ} (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ) (t : Fin d → ℝ) : ℝ :=
  weightedCount P a t - boxVolume d t
theorem discrepancyFun_def {N d : ℕ} (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ) (t : Fin d → ℝ) :
    discrepancyFun P a t = weightedCount P a t - boxVolume d t := (rfl)

@[simp, grind =] theorem discrepancyFun_zero {d : ℕ} (P : Fin 0 → Fin d → ℝ) (a : Fin 0 → ℝ)
    (t : Fin d → ℝ) : discrepancyFun P a t = -boxVolume d t := by simp [discrepancyFun_def]

/-- `discrepancyFun P a` is Borel measurable on $\mathbb{R}^d$. -/
@[fun_prop] theorem measurable_discrepancyFun {N d : ℕ} (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ) :
    Measurable (discrepancyFun P a) := by
  rw [show discrepancyFun P a = fun t ↦ weightedCount P a t - boxVolume d t from
    funext (discrepancyFun_def P a)]
  exact (measurable_weightedCount P a).sub (measurable_boxVolume d)

/-- Pointwise bound $|\Delta_{\mathcal{P}, \mathcal{A}}(\boldsymbol{t})| \le
\left(\sum_{k=1}^N |a_k|\right) + 1$ on $[0, 1]^d$. -/
theorem abs_discrepancyFun_le {N d : ℕ} (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ)
    {t : Fin d → ℝ} (ht : t ∈ unitCube d) :
    |discrepancyFun P a t| ≤ (∑ k : Fin N, |a k|) + 1 := by
  rw [discrepancyFun_def]
  exact (abs_sub _ _).trans (add_le_add (abs_weightedCount_le P a t) (abs_boxVolume_le_one ht))

/-- `discrepancyFun P a` is bounded on `unitCube d`. -/
theorem exists_bound_discrepancyFun {N d : ℕ} (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ) :
    ∃ M : ℝ, ∀ t ∈ unitCube d, |discrepancyFun P a t| ≤ M :=
  ⟨(∑ k : Fin N, |a k|) + 1, fun _ ht ↦ abs_discrepancyFun_le P a ht⟩

/-- `discrepancyFun P a` belongs to the Orlicz space $L^\Phi([0, 1]^d)$. -/
theorem memOrlicz_discrepancyFun {N d : ℕ} (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ) :
    MemOrlicz llogLYoung (discrepancyFun P a) (cubeMeasure d) :=
  memOrlicz_of_bound_on_unitCube (measurable_discrepancyFun P a) (exists_bound_discrepancyFun P a)

/-- The $L\log L$-Luxemburg discrepancy
$D_N^\Phi(\mathcal{P}, \mathcal{A}) = \|\Delta_{\mathcal{P}, \mathcal{A}}\|_\Phi$. -/
def luxemburgDiscrepancy {N d : ℕ} (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ) : ℝ :=
  llogLNorm d (discrepancyFun P a)
theorem luxemburgDiscrepancy_def {N d : ℕ} (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ) :
    luxemburgDiscrepancy P a = llogLNorm d (discrepancyFun P a) := (rfl)

/-- Nonnegativity of `luxemburgDiscrepancy`. -/
theorem luxemburgDiscrepancy_nonneg {N d : ℕ} (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ) :
    0 ≤ luxemburgDiscrepancy P a := by
  rw [luxemburgDiscrepancy_def]; exact llogLNorm_nonneg d (discrepancyFun P a)

/-- Equal quasi-Monte Carlo (QMC) quadrature weights $a_k = 1 / N$. -/
def qmcWeights (N : ℕ) : Fin N → ℝ := fun _ ↦ (1 : ℝ) / N
theorem qmcWeights_def (N : ℕ) : qmcWeights N = fun _ ↦ (1 : ℝ) / N := (rfl)
@[simp, grind =] theorem qmcWeights_apply (N : ℕ) (k : Fin N) : qmcWeights N k = (1 : ℝ) / N :=
  (rfl)

/-- QMC weights are nonnegative for all $N$ and $k$. -/
theorem qmcWeights_nonneg (N : ℕ) (k : Fin N) : 0 ≤ qmcWeights N k := by
  rw [qmcWeights_apply]; positivity

/-- Equal QMC weights sum to $1$ whenever $1 \le N$. -/
theorem sum_qmcWeights {N : ℕ} (hN : 1 ≤ N) : ∑ k : Fin N, qmcWeights N k = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp [qmcWeights_apply, hN0]

/-- Minimal $N$-point $L\log L$-Luxemburg discrepancy for arbitrary nonnegative weights
$\mathrm{disc}_{\Phi, +}(N, d)$. -/
def minDiscrepancyNonneg (N d : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ),
    (∀ k, P k ∈ unitCube d) ∧ (∀ k, 0 ≤ a k) ∧ v = luxemburgDiscrepancy P a}
theorem minDiscrepancyNonneg_def (N d : ℕ) :
    minDiscrepancyNonneg N d = sInf {v : ℝ | ∃ (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ),
      (∀ k, P k ∈ unitCube d) ∧ (∀ k, 0 ≤ a k) ∧ v = luxemburgDiscrepancy P a} := (rfl)

/-- Nonemptiness of the admissible value set defining `minDiscrepancyNonneg N d`. -/
theorem nonempty_minDiscrepancyNonnegSet (N d : ℕ) :
    {v : ℝ | ∃ (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ),
      (∀ k, P k ∈ unitCube d) ∧ (∀ k, 0 ≤ a k) ∧ v = luxemburgDiscrepancy P a}.Nonempty :=
  ⟨_, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ zero_mem_unitCube d, fun _ ↦ le_rfl, rfl⟩

/-- Lower boundedness of the admissible value set defining `minDiscrepancyNonneg N d`. -/
theorem bddBelow_minDiscrepancyNonnegSet (N d : ℕ) :
    BddBelow {v : ℝ | ∃ (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ),
      (∀ k, P k ∈ unitCube d) ∧ (∀ k, 0 ≤ a k) ∧ v = luxemburgDiscrepancy P a} :=
  ⟨0, fun _ ⟨P, a, _, _, hv⟩ ↦ hv ▸ luxemburgDiscrepancy_nonneg P a⟩

/-- Nonnegativity of `minDiscrepancyNonneg N d`. -/
theorem minDiscrepancyNonneg_nonneg (N d : ℕ) : 0 ≤ minDiscrepancyNonneg N d := by
  rw [minDiscrepancyNonneg_def]
  exact le_csInf (nonempty_minDiscrepancyNonnegSet N d)
    fun _ ⟨P, a, _, _, hv⟩ ↦ hv ▸ luxemburgDiscrepancy_nonneg P a

/-- Infimum upper bound: any $N$-point rule in $[0, 1]^d$ with nonnegative weights dominates
`minDiscrepancyNonneg N d`. -/
theorem minDiscrepancyNonneg_le {N d : ℕ} {P : Fin N → Fin d → ℝ} {a : Fin N → ℝ}
    (hP : ∀ k, P k ∈ unitCube d) (ha : ∀ k, 0 ≤ a k) :
    minDiscrepancyNonneg N d ≤ luxemburgDiscrepancy P a := by
  rw [minDiscrepancyNonneg_def]
  exact csInf_le (bddBelow_minDiscrepancyNonnegSet N d) ⟨P, a, hP, ha, rfl⟩

/-- Minimal $N$-point $L\log L$-Luxemburg discrepancy for equal QMC weights
$\mathrm{disc}_{\Phi, \mathrm{qmc}}(N, d)$. -/
def minDiscrepancyQMC (N d : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ P : Fin N → Fin d → ℝ,
    (∀ k, P k ∈ unitCube d) ∧ v = luxemburgDiscrepancy P (qmcWeights N)}
theorem minDiscrepancyQMC_def (N d : ℕ) :
    minDiscrepancyQMC N d = sInf {v : ℝ | ∃ P : Fin N → Fin d → ℝ,
      (∀ k, P k ∈ unitCube d) ∧ v = luxemburgDiscrepancy P (qmcWeights N)} := (rfl)

/-- Nonemptiness of the admissible value set defining `minDiscrepancyQMC N d`. -/
theorem nonempty_minDiscrepancyQMCSet (N d : ℕ) :
    {v : ℝ | ∃ P : Fin N → Fin d → ℝ,
      (∀ k, P k ∈ unitCube d) ∧ v = luxemburgDiscrepancy P (qmcWeights N)}.Nonempty :=
  ⟨_, fun _ ↦ 0, fun _ ↦ zero_mem_unitCube d, rfl⟩

/-- Lower boundedness of the admissible value set defining `minDiscrepancyQMC N d`. -/
theorem bddBelow_minDiscrepancyQMCSet (N d : ℕ) :
    BddBelow {v : ℝ | ∃ P : Fin N → Fin d → ℝ,
      (∀ k, P k ∈ unitCube d) ∧ v = luxemburgDiscrepancy P (qmcWeights N)} :=
  ⟨0, fun _ ⟨P, _, hv⟩ ↦ hv ▸ luxemburgDiscrepancy_nonneg P (qmcWeights N)⟩

/-- Nonnegativity of `minDiscrepancyQMC N d`. -/
theorem minDiscrepancyQMC_nonneg (N d : ℕ) : 0 ≤ minDiscrepancyQMC N d := by
  rw [minDiscrepancyQMC_def]
  exact le_csInf (nonempty_minDiscrepancyQMCSet N d)
    fun _ ⟨P, _, hv⟩ ↦ hv ▸ luxemburgDiscrepancy_nonneg P (qmcWeights N)

/-- Infimum upper bound: any $N$-point QMC rule in $[0, 1]^d$ dominates `minDiscrepancyQMC N d`. -/
theorem minDiscrepancyQMC_le {N d : ℕ} {P : Fin N → Fin d → ℝ} (hP : ∀ k, P k ∈ unitCube d) :
    minDiscrepancyQMC N d ≤ luxemburgDiscrepancy P (qmcWeights N) := by
  rw [minDiscrepancyQMC_def]; exact csInf_le (bddBelow_minDiscrepancyQMCSet N d) ⟨P, hP, rfl⟩

/-- Since equal QMC weights are nonnegative, $\mathrm{disc}_{\Phi, +}(N, d) \le
\mathrm{disc}_{\Phi, \mathrm{qmc}}(N, d)$. -/
theorem minDiscrepancyNonneg_le_minDiscrepancyQMC (N d : ℕ) :
    minDiscrepancyNonneg N d ≤ minDiscrepancyQMC N d := by
  rw [minDiscrepancyQMC_def]
  exact le_csInf (nonempty_minDiscrepancyQMCSet N d) fun _ ⟨_, hP, hv⟩ ↦
    hv ▸ minDiscrepancyNonneg_le hP (qmcWeights_nonneg N)

/-- Initial $L\log L$-Luxemburg discrepancy $\mathrm{disc}_\Phi(0, d) = \|v_d\|_\Phi$. -/
def initialDiscrepancy (d : ℕ) : ℝ := llogLNorm d (boxVolume d)
theorem initialDiscrepancy_def (d : ℕ) : initialDiscrepancy d = llogLNorm d (boxVolume d) := (rfl)

/-- Strict positivity $0 < \mathrm{disc}_\Phi(0, d)$ in every dimension $d$. -/
theorem initialDiscrepancy_pos (d : ℕ) : 0 < initialDiscrepancy d := by
  rw [initialDiscrepancy_def]
  exact llogLNorm_pos_of_not_ae_zero_of_memOrlicz (memOrlicz_boxVolume d) (not_ae_zero_boxVolume d)

/-- Nonnegativity of `initialDiscrepancy d`. -/
theorem initialDiscrepancy_nonneg (d : ℕ) : 0 ≤ initialDiscrepancy d :=
  (initialDiscrepancy_pos d).le

/-- $L_1$ lower bound $2^{-d} \le \kappa \cdot \mathrm{disc}_\Phi(0, d)$ on the initial
discrepancy. -/
theorem two_pow_inv_le_kappa_mul_initialDiscrepancy (d : ℕ) :
    1 / (2 : ℝ) ^ d ≤ kappa * initialDiscrepancy d := by
  have h := integral_abs_le_kappa_mul_llogLNorm (memOrlicz_boxVolume d)
  have heq : ∫ t, |boxVolume d t| ∂cubeMeasure d = ∫ t, boxVolume d t ∂cubeMeasure d :=
    integral_congr_ae ((ae_mem_unitCube d).mono fun _ ht ↦ abs_of_nonneg (boxVolume_nonneg ht))
  rwa [heq, integral_boxVolume, ← initialDiscrepancy_def] at h

/-- Consistency at $N = 0$: the minimal nonnegative-weight discrepancy of $0$ points equals the
initial discrepancy $\mathrm{disc}_\Phi(0, d)$. -/
@[simp] theorem minDiscrepancyNonneg_zero (d : ℕ) :
    minDiscrepancyNonneg 0 d = initialDiscrepancy d := by
  refine le_antisymm ?_ ?_
  · refine (minDiscrepancyNonneg_le (P := fun _ ↦ 0) (a := fun _ ↦ 0)
      (fun k ↦ Fin.elim0 k) (fun k ↦ Fin.elim0 k)).trans_eq ?_
    rw [luxemburgDiscrepancy_def, show discrepancyFun (fun _ : Fin 0 ↦ (0 : Fin d → ℝ))
      (fun _ ↦ 0) = -boxVolume d from funext fun t ↦ discrepancyFun_zero _ _ t,
      llogLNorm_neg, initialDiscrepancy_def]
  · rw [minDiscrepancyNonneg_def]
    refine le_csInf (nonempty_minDiscrepancyNonnegSet 0 d) fun _ ⟨P, a, _, _, hv⟩ ↦ ?_
    rw [hv, luxemburgDiscrepancy_def,
      show discrepancyFun P a = -boxVolume d from funext fun t ↦ discrepancyFun_zero P a t,
      llogLNorm_neg, initialDiscrepancy_def]

@[simp] theorem minDiscrepancyQMC_zero (d : ℕ) :
    minDiscrepancyQMC 0 d = initialDiscrepancy d := by
  refine le_antisymm ?_
    (minDiscrepancyNonneg_zero d ▸ minDiscrepancyNonneg_le_minDiscrepancyQMC 0 d)
  refine (minDiscrepancyQMC_le (P := fun _ ↦ 0) (fun k ↦ Fin.elim0 k)).trans_eq ?_
  rw [luxemburgDiscrepancy_def,
    show discrepancyFun (fun _ : Fin 0 ↦ (0 : Fin d → ℝ)) (qmcWeights 0) = -boxVolume d from
      funext fun t ↦ discrepancyFun_zero _ _ t,
    llogLNorm_neg, initialDiscrepancy_def]

end Papers.arxiv_2610_21717
