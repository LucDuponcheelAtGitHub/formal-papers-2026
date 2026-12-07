module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhibo Cheng, Yuchao He, Sunan Wang, Yonghui Xia, "Finite inverse nodal problems for singular
weighted Sturm--Liouville equations: variational selection and spectral matching",
arXiv:2609.16481 (v2), https://arxiv.org/abs/2609.16481. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.Topology.Sets.Opens

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Weighted Radial Lebesgue Spaces and Polar Isometries (`arXiv:2609.16481`)

Foundational weighted radial Lebesgue spaces $L^p_w(0, R) = L^p((0, R), r^{n-1}\,dr)$ on the
Euclidean ball $B_R \subset \mathbb{R}^n$, polar-coordinate norm and integral identities, the
continuous embedding $L^p_w(0, R) \hookrightarrow L^p(B_R)$ onto the closed radial subspace
$\mathcal{R} L^p(B_R)$, the unitary identification $\mathcal{U} : L^2_w(0, R) \to L^2(B_R)$, and
infinite-dimensionality of $L^p_w(0, R)$, from Zhibo Cheng, Yuchao He, Sunan Wang, and Yonghui Xia,
*Finite inverse nodal problems for singular weighted Sturm--Liouville equations: variational
selection and spectral matching* (`arXiv:2609.16481v2`).

## Main declarations

- **Domains, weights, and measures**: `radialBall`, `radialWeight`, `radialMeasureOn`,
  `radialMeasure`, `sphereArea`, `isFiniteMeasure_radialMeasureOn`, `neZero_radialMeasure`.
- **Polar-coordinate correspondence**: `map_norm_volume_restrict_radialBall`,
  `ae_comp_norm_ball_iff`, `aestronglyMeasurable_comp_norm_ball_iff`,
  `eLpNorm_comp_norm_ball_eq`, `memLp_comp_norm_ball_iff`, `integrableOn_ball_comp_norm_iff`,
  `setIntegral_ball_comp_norm_eq`.
- **Radial `Lᵖ` embeddings and subspace**: `radialLpEmbed`, `norm_radialLpEmbed`,
  `radialLpEmbed_injective`, `radialUnitaryL2`, `inner_radialUnitaryL2`, `radialLpSubspace`,
  `mem_radialLpSubspace_iff`, `mem_radialLpSubspace_iff_exists_radial_ae`, `radialLpEquiv`,
  `exists_radial_rep_of_mem_radialLpSubspace`, `radialLp_not_finiteDimensional`.

## Source correspondence

Corresponds to `radial_inverse_nodal260916.tex` (arXiv:2609.16481v2):
- Section 1 (lines 176--386): `radialBall`, `radialWeight`, `radialMeasure`, `sphereArea`,
  `eLpNorm_comp_norm_ball_eq`, `radialLpEmbed`, `radialUnitaryL2`, `radialLpSubspace`,
  `radialLpEquiv`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16481

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Ball Domains, Radial Weight, Radial Measure, and Sphere Surface Area -/

/-- The open Euclidean ball `B_R = {x ∈ ℝⁿ : ‖x‖ < R}` centered at the origin. -/
@[expose] def radialBall (n : ℕ) (R : ℝ) : Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨Metric.ball 0 R, Metric.isOpen_ball⟩

/-- Definitional formula for `radialBall`. -/
theorem radialBall_def (n : ℕ) (R : ℝ) :
    radialBall n R = ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ := rfl

@[grind =]
theorem coe_radialBall (n : ℕ) (R : ℝ) :
    (radialBall n R : Set (EuclideanSpace ℝ (Fin n))) = Metric.ball 0 R := rfl

@[simp, grind =]
theorem mem_radialBall_iff {n : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ radialBall n R ↔ ‖x‖ < R := by
  simp [radialBall_def, Metric.mem_ball, dist_zero_right]

/-- The open ball `radialBall n R` is bounded in `ℝⁿ`. -/
theorem isBounded_radialBall (n : ℕ) (R : ℝ) :
    IsBounded (radialBall n R : Set (EuclideanSpace ℝ (Fin n))) :=
  Metric.isBounded_ball

/-- The open ball `radialBall n R` is nonempty whenever `0 < R`. -/
theorem nonempty_radialBall {n : ℕ} {R : ℝ} (hR : 0 < R) :
    (radialBall n R : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
  ⟨0, Metric.mem_ball_self hR⟩

/-- The radial polar-coordinate weight `w(r) = r^(n - 1)`. -/
@[expose] def radialWeight (n : ℕ) (r : ℝ) : ℝ := r ^ (n - 1)

/-- Definitional formula for `radialWeight`. -/
theorem radialWeight_def (n : ℕ) (r : ℝ) : radialWeight n r = r ^ (n - 1) := rfl

/-- The radial weight `r^(n - 1)` is nonnegative for `0 ≤ r`. -/
theorem radialWeight_nonneg {n : ℕ} {r : ℝ} (hr : 0 ≤ r) : 0 ≤ radialWeight n r :=
  pow_nonneg hr _

/-- The radial weight `r^(n - 1)` is strictly positive for `0 < r`. -/
theorem radialWeight_pos {n : ℕ} {r : ℝ} (hr : 0 < r) : 0 < radialWeight n r :=
  pow_pos hr _

/-- The weighted radial measure `w(r) dr = r^(n - 1) dr` restricted to an open interval `(a, b)`. -/
@[expose] def radialMeasureOn (n : ℕ) (a b : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo a b)).withDensity (fun r ↦ ENNReal.ofReal (r ^ (n - 1)))

/-- Definitional formula for `radialMeasureOn`. -/
theorem radialMeasureOn_def (n : ℕ) (a b : ℝ) :
    radialMeasureOn n a b =
      (volume.restrict (Ioo a b)).withDensity (fun r ↦ ENNReal.ofReal (r ^ (n - 1))) := rfl

/-- The weighted radial measure `w(r) dr = r^(n - 1) dr` on `(0, R)`. -/
@[expose] def radialMeasure (n : ℕ) (R : ℝ) : Measure ℝ :=
  radialMeasureOn n 0 R

/-- Definitional formula for `radialMeasure`. -/
theorem radialMeasure_def (n : ℕ) (R : ℝ) :
    radialMeasure n R = radialMeasureOn n 0 R := rfl

/-- Lebesgue integral against `radialMeasureOn n a b`. -/
theorem lintegral_radialMeasureOn (n : ℕ) (a b : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ r, g r ∂(radialMeasureOn n a b) =
      ∫⁻ r in Ioo a b, ENNReal.ofReal (r ^ (n - 1)) * g r := by
  rw [radialMeasureOn_def, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  rfl

/-- Lebesgue integral against `radialMeasure n R`. -/
theorem lintegral_radialMeasure (n : ℕ) (R : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ r, g r ∂(radialMeasure n R) =
      ∫⁻ r in Ioo 0 R, ENNReal.ofReal (r ^ (n - 1)) * g r :=
  lintegral_radialMeasureOn n 0 R g

/-- `radialMeasureOn n a b` is a finite measure for every `a b : ℝ`. -/
theorem isFiniteMeasure_radialMeasureOn (n : ℕ) (a b : ℝ) :
    IsFiniteMeasure (radialMeasureOn n a b) := by
  refine ⟨?_⟩
  rw [← lintegral_one, lintegral_radialMeasureOn]
  let M : ℝ := (max |a| |b|) ^ (n - 1)
  have hM : 0 ≤ M := pow_nonneg (le_trans (abs_nonneg a) (le_max_left _ _)) _
  have hle : ∫⁻ r in Ioo a b, ENNReal.ofReal (r ^ (n - 1)) * 1 ≤
      ∫⁻ _ in Ioo a b, ENNReal.ofReal M ∂volume := by
    refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun r hr ↦ ?_)
    rw [mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrM : |r| ≤ max |a| |b| := by
      rw [abs_le]
      have ha1 : -max |a| |b| ≤ a := by
        linarith [neg_le_abs a, le_max_left |a| |b|]
      have hb1 : b ≤ max |a| |b| := (le_abs_self b).trans (le_max_right |a| |b|)
      exact ⟨ha1.trans hr.1.le, hr.2.le.trans hb1⟩
    calc r ^ (n - 1) ≤ |r ^ (n - 1)| := le_abs_self _
      _ = |r| ^ (n - 1) := abs_pow r (n - 1)
      _ ≤ M := pow_le_pow_left₀ (abs_nonneg r) hrM _
  refine hle.trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top

instance instIsFiniteMeasureRadialMeasure (n : ℕ) (R : ℝ) :
    IsFiniteMeasure (radialMeasure n R) :=
  isFiniteMeasure_radialMeasureOn n 0 R

/-- `radialMeasureOn n a b` is sigma-finite for every `a b : ℝ`. -/
theorem sigmaFinite_radialMeasureOn (n : ℕ) (a b : ℝ) :
    SigmaFinite (radialMeasureOn n a b) :=
  (isFiniteMeasure_radialMeasureOn n a b).toSigmaFinite

/-- For `0 < R`, `radialMeasure n R` is a nonzero measure. -/
theorem neZero_radialMeasure {n : ℕ} {R : ℝ} (hR : 0 < R) :
    NeZero (radialMeasure n R) := by
  refine ⟨fun h0 ↦ ?_⟩
  have hmeas : radialMeasure n R univ = 0 := by simp [h0]
  rw [← lintegral_one, lintegral_radialMeasure] at hmeas
  have hpos : 0 < ∫⁻ r in Ioo 0 R, ENNReal.ofReal (r ^ (n - 1)) * 1 ∂volume := by
    rw [lintegral_pos_iff_support]
    · have hsub : Ioo 0 R ⊆ Function.support (fun r ↦ ENNReal.ofReal (r ^ (n - 1)) * 1) := by
        intro r hr
        simp only [Function.mem_support, mul_one, ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact pow_pos hr.1 _
      rw [Measure.restrict_apply' measurableSet_Ioo]
      have hvol0 : 0 < volume (Ioo 0 R) := by
        rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_pos]
        exact hR
      exact lt_of_lt_of_le hvol0 (measure_mono (Set.subset_inter hsub Subset.rfl))
    · fun_prop
  exact hpos.ne' hmeas

/-- Almost everywhere wrt `radialMeasure n R` is equivalent to almost everywhere on `Ioo 0 R` wrt
Lebesgue measure. -/
theorem ae_radialMeasure_iff {n : ℕ} {R : ℝ} {P : ℝ → Prop} :
    (∀ᵐ r ∂(radialMeasure n R), P r) ↔ ∀ᵐ r, r ∈ Ioo 0 R → P r := by
  rw [radialMeasure_def, radialMeasureOn_def, ae_withDensity_iff (by fun_prop),
    ae_restrict_iff' measurableSet_Ioo]
  refine ⟨fun h ↦ h.mono fun r hr hrI ↦ hr hrI ?_, fun h ↦ h.mono fun r hr hrI hpos ↦ hr hrI⟩
  exact (ENNReal.ofReal_pos.mpr (pow_pos hrI.1 _)).ne'

/-- Integrability wrt `radialMeasureOn n a b` (`0 ≤ a`) equals weighted integrability on
`(a, b)`. -/
theorem integrable_radialMeasureOn_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) {f : ℝ → F} :
    Integrable f (radialMeasureOn n a b) ↔
      IntegrableOn (fun r ↦ r ^ (n - 1) • f r) (Ioo a b) := by
  rw [radialMeasureOn_def, integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [ENNReal.toReal_ofReal (pow_nonneg (ha.trans hr.1.le) _)]

/-- Bochner integral against `radialMeasureOn n a b` (`0 ≤ a`). -/
theorem integral_radialMeasureOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (f : ℝ → F) :
    ∫ r, f r ∂(radialMeasureOn n a b) = ∫ r in Ioo a b, r ^ (n - 1) • f r := by
  rw [radialMeasureOn_def, integral_withDensity_eq_integral_toReal_smul₀ (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  rw [ENNReal.toReal_ofReal (pow_nonneg (ha.trans hr.1.le) _)]

/-- Bochner integral against `radialMeasure n R`. -/
theorem integral_radialMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) (R : ℝ) (f : ℝ → F) :
    ∫ r, f r ∂(radialMeasure n R) = ∫ r in Ioo 0 R, r ^ (n - 1) • f r :=
  integral_radialMeasureOn le_rfl f

/-- The surface area `|S^{n-1}|` of the unit sphere in `ℝⁿ` under the canonical Lebesgue measure. -/
@[expose] def sphereArea (n : ℕ) : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ

/-- Definitional formula for `sphereArea`. -/
theorem sphereArea_def (n : ℕ) :
    sphereArea n = (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ := rfl

/-- `sphereArea n` equals `n` times the volume of the unit ball in `ℝⁿ`. -/
theorem sphereArea_eq (n : ℕ) :
    sphereArea n =
      (n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) := by
  rw [sphereArea_def, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]

/-- `sphereArea n` is nonnegative for all `n`. -/
theorem sphereArea_nonneg (n : ℕ) : 0 ≤ sphereArea n :=
  measureReal_nonneg

/-- `sphereArea n` is strictly positive for `1 ≤ n`. -/
theorem sphereArea_pos {n : ℕ} (hn : 1 ≤ n) : 0 < sphereArea n := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  rw [sphereArea_eq]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hball : 0 < (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) :=
    Metric.measureReal_ball_pos volume 0 one_pos
  exact mul_pos hn0 hball

private lemma toSphere_univ_eq_ofReal_sphereArea (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ =
      ENNReal.ofReal (sphereArea n) := by
  rw [sphereArea_def, ofReal_measureReal (measure_ne_top _ _)]

/-! ### 2. Polar Coordinate Correspondence and Radial `Lᵖ` Spaces -/

/-- The pushforward of Lebesgue measure on `B_R ⊆ ℝⁿ` under the Euclidean norm `x ↦ ‖x‖` is
`|S^{n-1}| • radialMeasure n R`. -/
theorem map_norm_volume_restrict_radialBall {n : ℕ} (hn : 1 ≤ n) (R : ℝ) :
    Measure.map (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖)
        (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))) =
      ENNReal.ofReal (sphereArea n) • radialMeasure n R := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  ext s hs
  rw [Measure.map_apply continuous_norm.measurable hs,
    Measure.restrict_apply (continuous_norm.measurable hs), coe_radialBall, smul_apply,
    smul_eq_mul,
    ← lintegral_indicator_one ((continuous_norm.measurable hs).inter measurableSet_ball),
    TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
      (measurable_one.indicator ((continuous_norm.measurable hs).inter measurableSet_ball))]
  have hinner (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1)) *
        (norm ⁻¹' s ∩ Metric.ball 0 R).indicator 1 (r • (u : EuclideanSpace ℝ (Fin n))) ∂volume =
      radialMeasure n R s := by
    rw [finrank_euclideanSpace_fin, ← lintegral_indicator_one hs, lintegral_radialMeasure]
    have hcongr : ∀ r ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (n - 1)) *
          (norm ⁻¹' s ∩ Metric.ball 0 R).indicator 1 (r • (u : EuclideanSpace ℝ (Fin n))) =
        (Iio R).indicator (fun t ↦ ENNReal.ofReal (t ^ (n - 1)) * s.indicator 1 t) r := by
      intro r hr
      have hnr : ‖r • (u : EuclideanSpace ℝ (Fin n))‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg (le_of_lt hr)]
      by_cases hrR : r < R
      · rw [indicator_of_mem (mem_Iio.mpr hrR)]
        by_cases hrs : r ∈ s
        · have hmem : r • (u : EuclideanSpace ℝ (Fin n)) ∈ norm ⁻¹' s ∩ Metric.ball 0 R :=
            ⟨by simpa [hnr] using hrs, by simpa [Metric.mem_ball, dist_zero_right, hnr] using hrR⟩
          simp [indicator_of_mem hmem, indicator_of_mem hrs]
        · have hnot : r • (u : EuclideanSpace ℝ (Fin n)) ∉ norm ⁻¹' s ∩ Metric.ball 0 R := by
            intro h
            exact hrs (by simpa [hnr] using h.1)
          simp [indicator_of_notMem hnot, indicator_of_notMem hrs]
      · have hnot : r • (u : EuclideanSpace ℝ (Fin n)) ∉ norm ⁻¹' s ∩ Metric.ball 0 R := by
          intro h
          have : r < R := by simpa [Metric.mem_ball, dist_zero_right, hnr] using h.2
          exact hrR this
        rw [indicator_of_notMem (show r ∉ Iio R from hrR), indicator_of_notMem hnot, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi]
  simp_rw [hinner]
  rw [lintegral_const, toSphere_univ_eq_ofReal_sphereArea, mul_comm]

/-- Almost-everywhere equivalence between radial functions on `B_R` and functions on `(0, R)` wrt
`radialMeasure n R` (with no measurability assumption on `P`). -/
theorem ae_comp_norm_ball_iff {n : ℕ} (hn : 1 ≤ n) (R : ℝ) (P : ℝ → Prop) :
    (∀ᵐ x ∂(volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))), P ‖x‖) ↔
      ∀ᵐ r ∂(radialMeasure n R), P r := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hmap := map_norm_volume_restrict_radialBall hn R
  constructor
  · intro h
    have hball : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ∈ Metric.ball 0 R → P ‖x‖ :=
      (ae_restrict_iff' measurableSet_ball).mp h
    have hray := (volume : Measure (EuclideanSpace ℝ (Fin n))).ae_toSphere_ae_Ioi_of_ae hball
    have : NeZero (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
      ⟨Measure.toSphere_ne_zero volume⟩
    obtain ⟨θ, hθ⟩ := hray.exists
    rw [ae_radialMeasure_iff]
    filter_upwards [hθ] with r hr hrI
    have hnr : ‖r • (θ : EuclideanSpace ℝ (Fin n))‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hrI.1.le]
    have hmem : r • (θ : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball 0 R := by
      simpa [Metric.mem_ball, dist_zero_right, hnr] using hrI.2
    simpa [hnr] using hr hrI.1 hmem
  · intro h
    have hqmp : QuasiMeasurePreserving (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖)
        (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n))))
        (radialMeasure n R) :=
      ⟨continuous_norm.aemeasurable, by
        rw [hmap]
        exact Measure.AbsolutelyContinuous.smul_left .rfl _⟩
    exact hqmp.ae h

/-- Almost-everywhere strong measurability equivalence between `x ↦ f ‖x‖` on `B_R` and `f` on
`(0, R)` wrt `radialMeasure n R`. -/
theorem aestronglyMeasurable_comp_norm_ball_iff {F : Type*} [TopologicalSpace F]
    {n : ℕ} (hn : 1 ≤ n) (R : ℝ) (f : ℝ → F) :
    AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ f ‖x‖)
        (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))) ↔
      AEStronglyMeasurable f (radialMeasure n R) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  · rintro ⟨g, hg_sm, hg_ae⟩
    have hball : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ∈ Metric.ball 0 R → f ‖x‖ = g x :=
      (ae_restrict_iff' measurableSet_ball).mp hg_ae
    have hray := (volume : Measure (EuclideanSpace ℝ (Fin n))).ae_toSphere_ae_Ioi_of_ae hball
    have : NeZero (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
      ⟨Measure.toSphere_ne_zero volume⟩
    obtain ⟨θ, hθ⟩ := hray.exists
    refine ⟨fun r ↦ g (r • (θ : EuclideanSpace ℝ (Fin n))),
      hg_sm.comp_measurable (continuous_id.smul continuous_const).measurable, ?_⟩
    rw [Filter.EventuallyEq, ae_radialMeasure_iff]
    filter_upwards [hθ] with r hr hrI
    have hnr : ‖r • (θ : EuclideanSpace ℝ (Fin n))‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hrI.1.le]
    have hmem : r • (θ : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball 0 R := by
      simpa [Metric.mem_ball, dist_zero_right, hnr] using hrI.2
    simpa [hnr] using hr hrI.1 hmem
  · rintro ⟨g, hg_sm, hg_ae⟩
    refine ⟨fun x ↦ g ‖x‖, hg_sm.comp_measurable continuous_norm.measurable, ?_⟩
    exact (ae_comp_norm_ball_iff hn R (fun r ↦ f r = g r)).mpr hg_ae

/-- Polar-coordinate `eLpNorm` identity (`eq:pde-weighted-norm`): for any `f : ℝ → F` and
`p : ℝ≥0∞`, `‖f ‖·‖‖_{Lᵖ(B_R)} = |S^{n-1}|^{1/p} ‖f‖_{Lᵖ_w(0, R)}`. -/
theorem eLpNorm_comp_norm_ball_eq {F : Type*} [NormedAddCommGroup F]
    {n : ℕ} (hn : 1 ≤ n) (R : ℝ) (p : ℝ≥0∞) (f : ℝ → F) :
    eLpNorm (fun x : EuclideanSpace ℝ (Fin n) ↦ f ‖x‖) p
        (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))) =
      ENNReal.ofReal (sphereArea n) ^ (1 / p.toReal) * eLpNorm f p (radialMeasure n R) := by
  have hspos : 0 < sphereArea n := sphereArea_pos hn
  have hc0 : ENNReal.ofReal (sphereArea n) ≠ 0 := (ENNReal.ofReal_pos.mpr hspos).ne'
  have hctop : ENNReal.ofReal (sphereArea n) ≠ ∞ := ENNReal.ofReal_ne_top
  have hexp : (1 / p).toReal = 1 / p.toReal := by rw [one_div, one_div, ENNReal.toReal_inv]
  by_cases hf : AEStronglyMeasurable f (radialMeasure n R)
  · have hmap := map_norm_volume_restrict_radialBall hn R
    have hfν : AEStronglyMeasurable f
        (Measure.map (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖)
          (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n))))) := by
      rw [hmap]
      exact hf.smul_measure _
    change eLpNorm (f ∘ fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) p
        (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))) = _
    rw [← eLpNorm_map_measure hfν continuous_norm.aemeasurable, hmap,
      eLpNorm_smul_measure_of_ne_zero hc0, smul_eq_mul, hexp]
  · have hfb : ¬ AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ f ‖x‖)
        (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))) := by
      rwa [aestronglyMeasurable_comp_norm_ball_iff hn R f]
    rw [eLpNorm_of_not_aestronglyMeasurable hfb, eLpNorm_of_not_aestronglyMeasurable hf]
    have hpow0 : ENNReal.ofReal (sphereArea n) ^ (1 / p.toReal) ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hspos) hctop).ne'
    exact (ENNReal.mul_top hpow0).symm

/-- `MemLp` equivalence between `x ↦ f ‖x‖` on `B_R` and `f` on `(0, R)` wrt `radialMeasure n R`. -/
theorem memLp_comp_norm_ball_iff {F : Type*} [NormedAddCommGroup F]
    {n : ℕ} (hn : 1 ≤ n) (R : ℝ) (p : ℝ≥0∞) (f : ℝ → F) :
    MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ f ‖x‖) p
        (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))) ↔
      MemLp f p (radialMeasure n R) := by
  have hspos : 0 < sphereArea n := sphereArea_pos hn
  have hpow0 : ENNReal.ofReal (sphereArea n) ^ (1 / p.toReal) ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hspos) ENNReal.ofReal_ne_top).ne'
  have hpowtop : ENNReal.ofReal (sphereArea n) ^ (1 / p.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  rw [MemLp, MemLp, eLpNorm_comp_norm_ball_eq hn R p f]
  simp only [lt_top_iff_ne_top, ne_eq, ENNReal.mul_eq_top, hpow0, hpowtop, false_and,
    or_false, not_false_eq_true, true_and]

/-- Integrability equivalence between `x ↦ f ‖x‖` on `B_R` and `f` wrt `radialMeasure n R`. -/
theorem integrableOn_ball_comp_norm_iff {F : Type*} [NormedAddCommGroup F]
    {n : ℕ} (hn : 1 ≤ n) (R : ℝ) (f : ℝ → F) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ f ‖x‖) (radialBall n R) volume ↔
      Integrable f (radialMeasure n R) := by
  simp only [IntegrableOn, ← memLp_one_iff_integrable]
  exact memLp_comp_norm_ball_iff hn R 1 f

/-- Polar-coordinate integral identity over `B_R` for radial functions. -/
theorem setIntegral_ball_comp_norm_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {n : ℕ} (hn : 1 ≤ n) (R : ℝ) (f : ℝ → F) :
    ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))), f ‖x‖ =
      sphereArea n • ∫ r, f r ∂(radialMeasure n R) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_cases hf : Integrable f (radialMeasure n R)
  · have hfb : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ f ‖x‖) (Metric.ball 0 R) :=
      (integrableOn_ball_comp_norm_iff hn R f).mpr hf
    rw [coe_radialBall, TauCeti.setIntegral_ball_zero_eq_integral_Ioo hfb,
      finrank_euclideanSpace_fin, integral_radialMeasure, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hconst : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f ‖s • (θ : EuclideanSpace ℝ (Fin n))‖ = f s := fun θ ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.1.le]
    rw [integral_congr_ae (ae_of_all _ hconst), integral_const, ← sphereArea_def, smul_comm]
  · have hfb : ¬ IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ f ‖x‖) (Metric.ball 0 R) := by
      rwa [← coe_radialBall, integrableOn_ball_comp_norm_iff hn R f]
    rw [coe_radialBall, integral_undef hfb, integral_undef hf, smul_zero]

/-- Continuous linear embedding `Lᵖ_w(0, R) →L[ℝ] Lᵖ(B_R)` sending `q` to `x ↦ q(‖x‖)`,
satisfying `‖radialLpEmbed q‖ = |S^{n-1}|^{1/p} ‖q‖` (`eq:pde-weighted-norm`). -/
def radialLpEmbed (n : ℕ) (R : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hn : 1 ≤ n) :
    Lp ℝ p (radialMeasure n R) →L[ℝ]
      Lp ℝ p (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))) :=
  LinearMap.mkContinuous
    { toFun := fun q ↦
        ((memLp_comp_norm_ball_iff hn R p q).mpr (Lp.memLp q)).toLp fun x ↦ q ‖x‖
      map_add' := fun q₁ q₂ ↦ by
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        exact (ae_comp_norm_ball_iff hn R (fun r ↦ (q₁ + q₂ : Lp ℝ p (radialMeasure n R)) r =
          q₁ r + q₂ r)).mpr ((Lp.coeFn_add q₁ q₂).mono fun r hr ↦ hr)
      map_smul' := fun c q ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        exact (ae_comp_norm_ball_iff hn R (fun r ↦ (c • q : Lp ℝ p (radialMeasure n R)) r =
          c * q r)).mpr ((Lp.coeFn_smul c q).mono fun r hr ↦ by
            simpa only [Pi.smul_apply, smul_eq_mul] using hr) }
    (sphereArea n ^ (1 / p.toReal))
    (fun q ↦ by
      change ‖((memLp_comp_norm_ball_iff hn R p q).mpr (Lp.memLp q)).toLp fun x ↦ q ‖x‖‖ ≤ _
      rw [Lp.norm_toLp, eLpNorm_comp_norm_ball_eq hn R p q, ENNReal.toReal_mul,
        ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sphereArea_nonneg n), ← Lp.norm_def])

/-- Almost-everywhere representative of `radialLpEmbed`. -/
theorem radialLpEmbed_ae {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 1 ≤ n)
    (q : Lp ℝ p (radialMeasure n R)) :
    (radialLpEmbed n R p hn q : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))] fun x ↦ q ‖x‖ :=
  MemLp.coeFn_toLp ((memLp_comp_norm_ball_iff hn R p q).mpr (Lp.memLp q))

/-- Exact weighted norm identity (`eq:pde-weighted-norm`):
`‖radialLpEmbed n R p hn q‖ = (sphereArea n) ^ (1 / p.toReal) * ‖q‖`. -/
@[grind =]
theorem norm_radialLpEmbed {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 1 ≤ n)
    (q : Lp ℝ p (radialMeasure n R)) :
    ‖radialLpEmbed n R p hn q‖ = sphereArea n ^ (1 / p.toReal) * ‖q‖ := by
  change ‖((memLp_comp_norm_ball_iff hn R p q).mpr (Lp.memLp q)).toLp fun x ↦ q ‖x‖‖ = _
  rw [Lp.norm_toLp, eLpNorm_comp_norm_ball_eq hn R p q, ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sphereArea_nonneg n), ← Lp.norm_def]

/-- `radialLpEmbed` is injective when `1 ≤ n`. -/
theorem radialLpEmbed_injective {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 1 ≤ n) :
    Function.Injective (radialLpEmbed n R p hn) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  have hn0 := congrArg norm hq
  rw [norm_radialLpEmbed hn, norm_zero] at hn0
  have hpos : 0 < sphereArea n ^ (1 / p.toReal) := Real.rpow_pos_of_pos (sphereArea_pos hn) _
  exact norm_eq_zero.mp ((mul_eq_zero.mp hn0).resolve_left hpos.ne')

/-- The unitary identification `𝒰 : L²_w(0, R) →ₗᵢ[ℝ] L²(B_R)` given by
`(𝒰 y)(x) = |S^{n-1}|^{-1/2} y(|x|)`. -/
def radialUnitaryL2 (n : ℕ) (R : ℝ) (hn : 1 ≤ n) :
    Lp ℝ 2 (radialMeasure n R) →ₗᵢ[ℝ]
      Lp ℝ 2 (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))) where
  toLinearMap := ((Real.sqrt (sphereArea n))⁻¹ • radialLpEmbed n R 2 hn).toLinearMap
  norm_map' y := by
    change ‖(Real.sqrt (sphereArea n))⁻¹ • radialLpEmbed n R 2 hn y‖ = ‖y‖
    have hspos : 0 < sphereArea n := sphereArea_pos hn
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      norm_radialLpEmbed hn, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow,
      ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hspos).ne', one_mul]

/-- Definitional formula for `radialUnitaryL2`. -/
theorem radialUnitaryL2_def (n : ℕ) (R : ℝ) (hn : 1 ≤ n) (y : Lp ℝ 2 (radialMeasure n R)) :
    radialUnitaryL2 n R hn y = (Real.sqrt (sphereArea n))⁻¹ • radialLpEmbed n R 2 hn y := by
  rw [radialUnitaryL2]
  rfl

/-- Almost-everywhere representative of `radialUnitaryL2`. -/
theorem radialUnitaryL2_ae {n : ℕ} {R : ℝ} (hn : 1 ≤ n) (y : Lp ℝ 2 (radialMeasure n R)) :
    (radialUnitaryL2 n R hn y : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ (Real.sqrt (sphereArea n))⁻¹ * y ‖x‖ := by
  rw [radialUnitaryL2_def]
  filter_upwards [Lp.coeFn_smul (Real.sqrt (sphereArea n))⁻¹ (radialLpEmbed n R 2 hn y),
    radialLpEmbed_ae hn y] with x hx1 hx2
  rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]

/-- `radialUnitaryL2` preserves `L²` norms. -/
@[grind =]
theorem norm_radialUnitaryL2 {n : ℕ} {R : ℝ} (hn : 1 ≤ n)
    (y : Lp ℝ 2 (radialMeasure n R)) :
    ‖radialUnitaryL2 n R hn y‖ = ‖y‖ :=
  (radialUnitaryL2 n R hn).norm_map y

/-- `radialUnitaryL2` preserves `L²` inner products. -/
@[grind =]
theorem inner_radialUnitaryL2 {n : ℕ} {R : ℝ} (hn : 1 ≤ n)
    (y₁ y₂ : Lp ℝ 2 (radialMeasure n R)) :
    ⟪radialUnitaryL2 n R hn y₁, radialUnitaryL2 n R hn y₂⟫_ℝ = ⟪y₁, y₂⟫_ℝ :=
  (radialUnitaryL2 n R hn).inner_map_map y₁ y₂

/-- Weighted `L²` polar inner product identity for `radialLpEmbed`. -/
theorem inner_radialLpEmbed {n : ℕ} {R : ℝ} (hn : 1 ≤ n)
    (y₁ y₂ : Lp ℝ 2 (radialMeasure n R)) :
    ⟪radialLpEmbed n R 2 hn y₁, radialLpEmbed n R 2 hn y₂⟫_ℝ = sphereArea n * ⟪y₁, y₂⟫_ℝ := by
  have hspos : 0 < Real.sqrt (sphereArea n) := Real.sqrt_pos.mpr (sphereArea_pos hn)
  have h1 : radialLpEmbed n R 2 hn y₁ = Real.sqrt (sphereArea n) • radialUnitaryL2 n R hn y₁ := by
    rw [radialUnitaryL2_def, smul_smul, mul_inv_cancel₀ hspos.ne', one_smul]
  have h2 : radialLpEmbed n R 2 hn y₂ = Real.sqrt (sphereArea n) • radialUnitaryL2 n R hn y₂ := by
    rw [radialUnitaryL2_def, smul_smul, mul_inv_cancel₀ hspos.ne', one_smul]
  rw [h1, h2, inner_smul_left, inner_smul_right, inner_radialUnitaryL2,
    RCLike.conj_to_real, ← mul_assoc, Real.mul_self_sqrt (sphereArea_nonneg n)]

private lemma isClosed_range_radialLpEmbed {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 1 ≤ n) :
    IsClosed (LinearMap.range (radialLpEmbed n R p hn :
      Lp ℝ p (radialMeasure n R) →ₗ[ℝ]
        Lp ℝ p (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n))))) :
      Set (Lp ℝ p (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))))) := by
  let c : ℝ := sphereArea n ^ (1 / p.toReal)
  have hc : 0 < c := Real.rpow_pos_of_pos (sphereArea_pos hn) _
  let T : Lp ℝ p (radialMeasure n R) →ₗᵢ[ℝ]
      Lp ℝ p (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))) :=
    { toLinearMap := (c⁻¹ • radialLpEmbed n R p hn).toLinearMap
      norm_map' := fun q ↦ by
        change ‖c⁻¹ • radialLpEmbed n R p hn q‖ = ‖q‖
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), norm_radialLpEmbed hn,
          ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] }
  have hrange : (LinearMap.range (radialLpEmbed n R p hn :
      Lp ℝ p (radialMeasure n R) →ₗ[ℝ]
        Lp ℝ p (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n))))) :
      Set (Lp ℝ p (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))))) =
      Set.range T := by
    ext Q
    simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      Set.mem_range]
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨c • q, ?_⟩
      change c⁻¹ • radialLpEmbed n R p hn (c • q) = radialLpEmbed n R p hn q
      rw [map_smul, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    · rintro ⟨q, rfl⟩
      refine ⟨c⁻¹ • q, ?_⟩
      change radialLpEmbed n R p hn (c⁻¹ • q) = c⁻¹ • radialLpEmbed n R p hn q
      rw [map_smul]
  rw [hrange]
  exact T.isometry.isClosedEmbedding.isClosed_range

/-- The closed radial subspace `\mathcal R L^p(B_R)` of `Lᵖ(B_R)`. For `n = 0` it defaults
to `⊥`. -/
def radialLpSubspace (n : ℕ) (R : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ClosedSubmodule ℝ
      (Lp ℝ p (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n))))) :=
  if hn : 1 ≤ n then
    ⟨LinearMap.range (radialLpEmbed n R p hn :
      Lp ℝ p (radialMeasure n R) →ₗ[ℝ]
        Lp ℝ p (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n))))),
      isClosed_range_radialLpEmbed hn⟩
  else ⊥

/-- Membership in `radialLpSubspace` (`1 ≤ n`) is the range of `radialLpEmbed`. -/
theorem mem_radialLpSubspace_iff {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 1 ≤ n)
    {Q : Lp ℝ p (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n))))} :
    Q ∈ radialLpSubspace n R p ↔
      ∃ q : Lp ℝ p (radialMeasure n R), radialLpEmbed n R p hn q = Q := by
  rw [radialLpSubspace, dite_eq_left hn]
  rfl

/-- Every embedded radial `Lᵖ` function lies in `radialLpSubspace`. -/
theorem radialLpEmbed_mem_radialLpSubspace {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 1 ≤ n) (q : Lp ℝ p (radialMeasure n R)) :
    radialLpEmbed n R p hn q ∈ radialLpSubspace n R p :=
  (mem_radialLpSubspace_iff hn).mpr ⟨q, rfl⟩

/-- Membership in `radialLpSubspace` at `p = 2` (`1 ≤ n`) is the range of `radialUnitaryL2`. -/
theorem mem_radialLpSubspace_two_iff_range_unitary {n : ℕ} {R : ℝ} (hn : 1 ≤ n)
    {Q : Lp ℝ 2 (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n))))} :
    Q ∈ radialLpSubspace n R 2 ↔
      ∃ y : Lp ℝ 2 (radialMeasure n R), radialUnitaryL2 n R hn y = Q := by
  rw [mem_radialLpSubspace_iff hn]
  have hspos : 0 < Real.sqrt (sphereArea n) := Real.sqrt_pos.mpr (sphereArea_pos hn)
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨Real.sqrt (sphereArea n) • q, ?_⟩
    rw [radialUnitaryL2_def, map_smul, smul_smul, inv_mul_cancel₀ hspos.ne', one_smul]
  · rintro ⟨y, rfl⟩
    exact ⟨(Real.sqrt (sphereArea n))⁻¹ • y, by rw [radialUnitaryL2_def, map_smul]⟩

/-- At `p = 2` and `1 ≤ n`, `radialLpSubspace n R 2` equals the range of `radialUnitaryL2`. -/
theorem radialLpSubspace_two_eq_range_unitary {n : ℕ} {R : ℝ} (hn : 1 ≤ n) :
    (radialLpSubspace n R 2).toSubmodule =
      LinearMap.range (radialUnitaryL2 n R hn).toLinearMap := by
  ext Q
  exact mem_radialLpSubspace_two_iff_range_unitary hn

/-- Characterization `\mathcal R L^p(B_R) = {Q ∈ L^p(B_R) : Q(x) = q(|x|) a.e.}` (line 307). -/
theorem mem_radialLpSubspace_iff_exists_radial_ae {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 1 ≤ n)
    {Q : Lp ℝ p (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n))))} :
    Q ∈ radialLpSubspace n R p ↔
      ∃ f : ℝ → ℝ, (Q : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))] fun x ↦ f ‖x‖ := by
  rw [mem_radialLpSubspace_iff hn]
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q, radialLpEmbed_ae hn q⟩
  · rintro ⟨f, hf⟩
    have hfmem : MemLp f p (radialMeasure n R) :=
      (memLp_comp_norm_ball_iff hn R p f).mp ((Lp.memLp Q).ae_eq hf)
    refine ⟨hfmem.toLp f, Lp.ext ?_⟩
    have h1 : (radialLpEmbed n R p hn (hfmem.toLp f) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))] fun x ↦ f ‖x‖ :=
      (radialLpEmbed_ae hn (hfmem.toLp f)).trans
        ((ae_comp_norm_ball_iff hn R (fun r ↦ hfmem.toLp f r = f r)).mpr hfmem.coeFn_toLp)
    exact h1.trans hf.symm

/-- Continuous linear equivalence between `Lᵖ_w(0, R)` and the closed radial subspace
`radialLpSubspace n R p` (`1 ≤ n`). -/
def radialLpEquiv (n : ℕ) (R : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hn : 1 ≤ n) :
    Lp ℝ p (radialMeasure n R) ≃L[ℝ] radialLpSubspace n R p :=
  let e := (radialLpEmbed n R p hn).equivRange (radialLpEmbed_injective hn)
    (isClosed_range_radialLpEmbed hn)
  e.trans (ContinuousLinearEquiv.ofEq _ _ (by
    change LinearMap.range (radialLpEmbed n R p hn).toLinearMap =
      (radialLpSubspace n R p).toSubmodule
    rw [radialLpSubspace, dite_eq_left hn]))

/-- Application formula for `radialLpEquiv`. -/
@[grind =]
theorem coe_radialLpEquiv_apply {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 1 ≤ n)
    (q : Lp ℝ p (radialMeasure n R)) :
    ((radialLpEquiv n R p hn q : radialLpSubspace n R p) :
      Lp ℝ p (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n))))) =
      radialLpEmbed n R p hn q := by
  rw [radialLpEquiv]
  rfl

/-- Inverse formula for `radialLpEquiv`. -/
@[grind =]
theorem radialLpEmbed_radialLpEquiv_symm {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 1 ≤ n)
    (Q : radialLpSubspace n R p) :
    radialLpEmbed n R p hn ((radialLpEquiv n R p hn).symm Q) =
      (Q : Lp ℝ p (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n))))) := by
  rw [← coe_radialLpEquiv_apply hn, ContinuousLinearEquiv.apply_symm_apply]

/-- Recover the radial representative `q ∈ Lᵖ_w(0, R)` of any `Q ∈ radialLpSubspace n R p`
with `‖Q‖ = |S^{n-1}|^{1/p} ‖q‖`. -/
theorem exists_radial_rep_of_mem_radialLpSubspace {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 1 ≤ n)
    {Q : Lp ℝ p (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n))))}
    (hQ : Q ∈ radialLpSubspace n R p) :
    ∃ q : Lp ℝ p (radialMeasure n R),
      radialLpEmbed n R p hn q = Q ∧ ‖Q‖ = sphereArea n ^ (1 / p.toReal) * ‖q‖ := by
  obtain ⟨q, hq⟩ := (mem_radialLpSubspace_iff hn).mp hQ
  exact ⟨q, hq, hq ▸ norm_radialLpEmbed hn q⟩

/-- `Lᵖ_w(0, R)` is infinite-dimensional whenever `0 < R` and `1 ≤ p ≤ ∞`. -/
theorem radialLp_not_finiteDimensional {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hR : 0 < R) :
    ¬ FiniteDimensional ℝ (Lp ℝ p (radialMeasure n R)) := by
  intro hfin
  let A : ℕ → Set ℝ := fun k ↦ Ioo (R / ((k : ℝ) + 2)) (R / ((k : ℝ) + 1))
  have hAm (k : ℕ) : MeasurableSet (A k) := measurableSet_Ioo
  have hAsub (k : ℕ) : A k ⊆ Ioo 0 R := by
    intro r hr
    refine ⟨lt_trans (by positivity) hr.1, hr.2.trans_le ?_⟩
    exact div_le_self hR.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hApos (k : ℕ) : radialMeasure n R (A k) ≠ 0 := by
    intro h0
    have hlt : R / ((k : ℝ) + 2) < R / ((k : ℝ) + 1) :=
      div_lt_div_of_pos_left hR (by positivity) (by linarith)
    have h1 := (ae_radialMeasure_iff (n := n) (R := R) (P := fun r ↦ r ∉ A k)).mp
      (measure_eq_zero_iff_ae_notMem.mp h0)
    have hsub : {r : ℝ | r ∈ A k} ⊆ {r : ℝ | ¬ (r ∈ Ioo 0 R → r ∉ A k)} := by
      intro r hr h
      exact h (hAsub k hr) hr
    have hvol0 : volume (A k) = 0 := measure_mono_null hsub (ae_iff.mp h1)
    have hvol_pos : volume (A k) ≠ 0 := by
      simp [A, hlt]
    exact hvol_pos hvol0
  have hAfin (k : ℕ) : radialMeasure n R (A k) ≠ ∞ := measure_ne_top _ _
  have hdisj : Pairwise (fun j k ↦ Disjoint (A j) (A k)) := by
    intro j k hjk
    wlog hlt : j < k generalizing j k
    · exact (this hjk.symm ((Nat.lt_or_gt_of_ne hjk).resolve_left hlt)).symm
    refine Set.disjoint_left.2 fun r hrj hrk ↦ ?_
    have hjk' : (j : ℝ) + 2 ≤ (k : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (Nat.succ_le_of_lt hlt) 1
    have hle : R / ((k : ℝ) + 1) ≤ R / ((j : ℝ) + 2) :=
      div_le_div_of_nonneg_left hR.le (by positivity) hjk'
    linarith [hrj.1, hrk.2]
  let f : ℕ → Lp ℝ p (radialMeasure n R) :=
    fun k ↦ indicatorConstLp p (hAm k) (hAfin k) (1 : ℝ)
  have hli : LinearIndependent ℝ f := by
    rw [linearIndependent_iff']
    intro s c hsum j hj
    have h0 : ((∑ k ∈ s, c k • f k : Lp ℝ p (radialMeasure n R)) : ℝ → ℝ) =ᵐ[radialMeasure n R]
        0 := by
      rw [hsum]
      exact Lp.coeFn_zero ℝ p (radialMeasure n R)
    have hsum_ae : ∀ᵐ r ∂(radialMeasure n R),
        ∑ k ∈ s, c k * (f k : ℝ → ℝ) r = 0 := by
      filter_upwards [h0, Lp.coeFn_fun_finsetSum s (fun k ↦ c k • f k),
        ae_all_iff.2 fun k : s ↦ Lp.coeFn_smul (c k) (f k)] with r hr0 hrsum hrsmul
      have : ∑ k ∈ s, c k * (f k : ℝ → ℝ) r =
          ∑ k ∈ s, (c k • f k : Lp ℝ p (radialMeasure n R)) r := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hsm := hrsmul ⟨k, hk⟩
        dsimp only at hsm
        rw [hsm, Pi.smul_apply, smul_eq_mul]
      rw [this, ← hrsum]
      exact hr0
    have hInd : ∀ k : s, (f k : ℝ → ℝ) =ᵐ[radialMeasure n R] (A k).indicator (fun _ ↦ (1 : ℝ)) :=
      fun k ↦ indicatorConstLp_coeFn
    have hzero : ∃ r ∈ A j, c j = 0 := by
      have hae : ∀ᵐ r ∂(radialMeasure n R), r ∈ A j → c j = 0 := by
        filter_upwards [hsum_ae, ae_all_iff.2 hInd] with r hrsum hrInd hrAj
        have hterm : ∀ k ∈ s, c k * (f k : ℝ → ℝ) r = if k = j then c j else 0 := fun k hk ↦ by
          rw [hrInd ⟨k, hk⟩]
          by_cases hkj : k = j
          · subst hkj; simp [indicator_of_mem hrAj]
          · have hnot : r ∉ A k := Set.disjoint_right.mp (hdisj hkj) hrAj
            simp [indicator_of_notMem hnot, hkj]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hj] at hrsum
        exact hrsum
      by_contra hnone
      push Not at hnone
      have hsub : A j ⊆ {r | ¬ (r ∈ A j → c j = 0)} := fun r hr h ↦ hnone r hr (h hr)
      exact hApos j (measure_mono_null hsub (ae_iff.mp hae))
    exact hzero.choose_spec.2
  exact Module.Finite.not_linearIndependent_of_infinite f hli

end Papers.arxiv_2609_16481

end
