module

public import PaperLib.Geometry.Convex.StarBody
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Papers.arxiv_2604_09092.GaussianSubsequence
public import Papers.arxiv_2604_09092.SupportConvergence
public import TauCeti.Analysis.Normed.Lp.Basic

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Gaussian Convex Hulls Approximating Arbitrary Symmetric Compact Convex Sets

This module completes the formalization of Youri Davydov, *A counter-example linked to Gaussian
convex hulls* (`arXiv:2604.09092v1`, https://arxiv.org/abs/2604.09092), showing that in any
separable real Banach space `B`, relaxing weak convergence of an independent centered Gaussian
sequence `(X_n)` allows the normalized closed convex hulls `b(n)⁻¹ • W_n` (`b(n) = √(2 ln n)`) to
converge almost surely in the Hausdorff metric to any centrally symmetric nonempty compact convex
set `V ⊆ B`:

1. **Radial boundary reach and unit-sphere support-function formulas**:
   `Convex.sSup_pos_smul_mem_eq_radialFun`, central-symmetry identities, unconditional recovery when
   `0 ∈ interior (V : Set B)` (`ConvexBody.supportFun_eq_sSup_radialFun_mul_of_zero_mem_interior`),
   an explicit counterexample for `ConvexBody.unitSegmentEuclideanFinTwo` in `ℝ²` when an unadapted
   dense sphere sequence misses `V \ {0}`
   (`ConvexBody.exists_denseRange_sphere_radialFun_unitSegment_eq_zero`), and existence of an
   adapted dense sphere sequence for *every* centrally symmetric `ConvexBody B`
   (`ConvexBody.exists_denseRange_sphere_supportFun_eq_sSup_radialFun_mul`).
2. **Dyadically multiplexed Gaussian sequence (`ProbabilityTheory.davydovSeq`)**:
   independence, centered Gaussian laws, `L²` membership, exact second moments, distance tail
   summability (Eq. (6)), envelope distance convergence (Eq. (5)), thickening
   containment (Eq. (4)), support convergence (Eqs. (8)–(9)), and
   almost-sure Hausdorff convergence via `exists_convexBody_tendsto_ae_of_supportFun_tendsto_ae`.
3. **Unconditional Banach-space main theorem (Theorem 1) & Hilbert-cube witness**:
   realized over arbitrary i.i.d. Gaussian spaces and on `(ℕ → ℝ, stdGaussianSeqMeasure)` for both
   `ConvexBody B` and `Set B`, and instantiated on `ConvexBody.hilbertCube` in `ℓ²(ℕ, ℝ)`.

## Main declarations

- `Convex.zero_mem_of_neg_mem`, `Convex.sSup_pos_smul_mem_eq_radialFun`,
  `Convex.radialFun_neg_of_neg_mem`, `ConvexBody.supportFun_neg_of_neg_mem`,
  `ConvexBody.abs_apply_le_supportFun_of_neg_mem`,
  `ConvexBody.supportFun_eq_sSup_radialFun_mul_of_zero_mem_interior`.
- `ConvexBody.unitSegmentEuclideanFinTwo`, `ConvexBody.neg_mem_unitSegmentEuclideanFinTwo`,
  `ConvexBody.interior_unitSegmentEuclideanFinTwo_eq_empty`,
  `ConvexBody.supportFun_unitSegmentEuclideanFinTwo_toDual_single`,
  `ConvexBody.exists_denseRange_sphere_radialFun_unitSegment_eq_zero`,
  `ConvexBody.exists_denseRange_sphere_supportFun_eq_sSup_radialFun_mul`,
  `ConvexBody.exists_seq_mem_and_supportFun_eq_sSup`.
- `Nat.HasAsymptoticDensity.preimage_succ`, `ProbabilityTheory.davydovSeq`,
  `ProbabilityTheory.davydovSeq_radialFun_smul_eq`, `ProbabilityTheory.iIndepFun_davydovSeq`,
  `ProbabilityTheory.hasGaussianLaw_davydovSeq`, `ProbabilityTheory.memLp_two_davydovSeq`,
  `ProbabilityTheory.integral_davydovSeq_eq_zero`, `ProbabilityTheory.integral_norm_sq_davydovSeq`,
  `ProbabilityTheory.bddAbove_range_integral_norm_sq_davydovSeq`,
  `ProbabilityTheory.exists_forall_integral_norm_sq_davydovSeq_le`.
- `ProbabilityTheory.summable_measureReal_infDist_davydovSeq_gt`,
  `ProbabilityTheory.tsum_measure_infDist_davydovSeq_gt_ne_top`,
  `ProbabilityTheory.ae_forall_tendsto_infDist_davydovSeq`,
  `ProbabilityTheory.ae_eventually_smul_sampleConvexHull_davydovSeq_subset_cthickening`,
  `ProbabilityTheory.ae_eventually_smul_sampleConvexHullIcc_davydovSeq_subset_cthickening`,
  `ProbabilityTheory.ae_totallyBounded_davydovSeq`,
  `ProbabilityTheory.tendsto_supportFun_davydovSeq_ae`,
  `ProbabilityTheory.tendsto_sampleConvexHullBody_davydovSeq_ae`,
  `ProbabilityTheory.tendsto_hausdorffDist_sampleConvexHull_davydovSeq_ae`,
  `ProbabilityTheory.tendsto_hausdorffEDist_sampleConvexHull_davydovSeq_ae`,
  `ProbabilityTheory.tendsto_hausdorffDist_sampleConvexHullIcc_davydovSeq_ae`,
  `ProbabilityTheory.tendsto_hausdorffEDist_sampleConvexHullIcc_davydovSeq_ae`.
- `ProbabilityTheory.exists_indep_gaussian_tendsto_sampleConvexHull_of_iid`,
  `ProbabilityTheory.exists_indep_gaussian_tendsto_sampleConvexHullIcc`,
  `ProbabilityTheory.exists_indep_gaussian_tendsto_sampleConvexHullIcc_of_symm`,
  `ConvexBody.hilbertCube`, `ConvexBody.neg_mem_hilbertCube`,
  `ConvexBody.scaled_single_mem_hilbertCube`, `ConvexBody.interior_hilbertCube_eq_empty`,
  `ProbabilityTheory.exists_indep_gaussian_tendsto_hilbertCube`.

## Source correspondence

Source file: `Contrexample-engl.tex` (`arXiv:2604.09092v1`).

- Lines 226–238 (Theorem 1):
  `ProbabilityTheory.exists_indep_gaussian_tendsto_sampleConvexHull_of_iid`,
  `ProbabilityTheory.exists_indep_gaussian_tendsto_sampleConvexHullIcc`,
  `ProbabilityTheory.exists_indep_gaussian_tendsto_sampleConvexHullIcc_of_symm`,
  `ProbabilityTheory.exists_indep_gaussian_tendsto_hilbertCube`.
- Lines 246–283 (Eqs. (4)–(6), moments):
  `Convex.sSup_pos_smul_mem_eq_radialFun`, `ProbabilityTheory.davydovSeq`,
  `ProbabilityTheory.iIndepFun_davydovSeq`, `ProbabilityTheory.hasGaussianLaw_davydovSeq`,
  `ProbabilityTheory.integral_norm_sq_davydovSeq`,
  `ProbabilityTheory.summable_measureReal_infDist_davydovSeq_gt`,
  `ProbabilityTheory.ae_forall_tendsto_infDist_davydovSeq`,
  `ProbabilityTheory.ae_totallyBounded_davydovSeq`.
- Lines 303–368 (Eqs. (8)–(9), Lemma 2 application):
  `ConvexBody.supportFun_eq_sSup_radialFun_mul_of_zero_mem_interior`,
  `ConvexBody.exists_denseRange_sphere_radialFun_unitSegment_eq_zero`,
  `ConvexBody.exists_denseRange_sphere_supportFun_eq_sSup_radialFun_mul`,
  `ProbabilityTheory.tendsto_supportFun_davydovSeq_ae`,
  `ProbabilityTheory.tendsto_sampleConvexHullBody_davydovSeq_ae`,
  `ProbabilityTheory.tendsto_hausdorffDist_sampleConvexHullIcc_davydovSeq_ae`.

## Formalization notes

In the proof of the main theorem (`Contrexample-engl.tex`, lines 246–247 and 303–305), taking an
*arbitrary* countable dense subset $\{s_k\}$ of the unit sphere does not guarantee
$M_V(x^*) = \sup_j \{a_j \langle s_j, x^* \rangle\}$ when $0 \notin \mathrm{int}(V)$ (for instance
when $V = [-e_0, e_0] \subset \mathbb{R}^2$ or whenever $\mathbb{B}$ is infinite-dimensional; see
`ConvexBody.exists_denseRange_sphere_radialFun_unitSegment_eq_zero`). Choosing $\{s_k\}$ to include
the unit normalizations of a countable dense subset of $V \setminus \{0\}$ restores the identity
(`ConvexBody.exists_denseRange_sphere_supportFun_eq_sSup_radialFun_mul`), leaving the main theorem
statement unconditionally true as written.
-/

public section

open Filter Metric MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology lp

namespace Papers.«arxiv_2604_09092»

open _root_.ProbabilityTheory

/-! ### 1. Central Symmetry, Radial Reach, and Unit-Sphere Support-Function Formulas -/

namespace Convex

open _root_.Convex

/-- Every nonempty convex subset closed under negation contains the origin `0`. -/
theorem zero_mem_of_neg_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {V : Set E}
    (hV_ne : V.Nonempty) (hV_conv : Convex ℝ V) (hV_symm : ∀ x ∈ V, -x ∈ V) : (0 : E) ∈ V := by
  obtain ⟨x, hx⟩ := hV_ne
  simpa [smul_neg] using hV_conv hx (hV_symm x hx) (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by positivity) (by positivity) (by norm_num)

section RadialBridge

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

private lemma sSup_eq_sSup_insert_zero_of_not_bddAbove {S : Set ℝ} (hnbdd : ¬ BddAbove S) :
    sSup S = sSup (insert (0 : ℝ) S) := by
  have hnbdd0 : ¬ BddAbove (insert (0 : ℝ) S) := fun h ↦ hnbdd (h.mono (subset_insert 0 S))
  rw [Real.sSup_of_not_bddAbove hnbdd, Real.sSup_of_not_bddAbove hnbdd0]

/-- Positive-ray supremum `sSup {t : ℝ | 0 < t ∧ t • u ∈ L}` equals `Convex.radialFun L u`. -/
theorem sSup_pos_smul_mem_eq_radialFun (L : Set B) (u : B) :
    sSup {t : ℝ | 0 < t ∧ t • u ∈ L} = radialFun L u := by
  rw [radialFun_def]
  set Spos : Set ℝ := {t : ℝ | 0 < t ∧ t • u ∈ L}
  set Snonneg : Set ℝ := {c : ℝ | 0 ≤ c ∧ c • u ∈ L}
  by_cases h0 : (0 : B) ∈ L
  · have hEq : Snonneg = insert 0 Spos := by
      ext c; simp only [Snonneg, Spos, mem_ofPred_eq, mem_insert_iff]
      refine ⟨fun ⟨hc0, hcu⟩ ↦ hc0.eq_or_lt.imp Eq.symm (fun hpos ↦ ⟨hpos, hcu⟩), ?_⟩
      rintro (rfl | ⟨hc_pos, hcu⟩)
      · exact ⟨le_rfl, by simpa using h0⟩
      · exact ⟨hc_pos.le, hcu⟩
    rw [hEq]
    rcases Spos.eq_empty_or_nonempty with hSe | ⟨t₀, ht₀⟩
    · rw [hSe, insert_empty_eq, Real.sSup_empty, csSup_singleton]
    · rcases Classical.em (BddAbove Spos) with hbdd | hnbdd
      · rw [csSup_insert hbdd ⟨t₀, ht₀⟩, max_eq_right (ht₀.1.le.trans (le_csSup hbdd ht₀))]
      · exact sSup_eq_sSup_insert_zero_of_not_bddAbove hnbdd
  · congr 1; ext c; simp only [Spos, Snonneg, mem_ofPred_eq]
    refine ⟨fun ⟨hc, hcu⟩ ↦ ⟨hc.le, hcu⟩, fun ⟨hc, hcu⟩ ↦ ⟨hc.lt_of_ne' ?_, hcu⟩⟩
    rintro rfl; exact h0 (by simpa using hcu)

/-- If `L ⊆ B` is centrally symmetric, `Convex.radialFun L (-u) = Convex.radialFun L u`. -/
theorem radialFun_neg_of_neg_mem {L : Set B} (hL_symm : ∀ x ∈ L, -x ∈ L) (u : B) :
    radialFun L (-u) = radialFun L u := by
  rw [radialFun_def, radialFun_def]; congr 1; ext c; simp only [mem_ofPred_eq, smul_neg]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by simpa using hL_symm _ h, fun h ↦ hL_symm _ h⟩

end RadialBridge

end Convex

namespace ConvexBody

open _root_.ConvexBody

section SymmetricSupport

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- The support function of a centrally symmetric convex body is even. -/
theorem supportFun_neg_of_neg_mem {K : ConvexBody V} (hK_symm : ∀ x ∈ K, -x ∈ K)
    (f : StrongDual ℝ V) : K.supportFun (-f) = K.supportFun f := by
  refine le_antisymm (K.supportFun_le_iff.mpr fun x hx ↦ ?_)
    (K.supportFun_le_iff.mpr fun x hx ↦ ?_)
  · simpa using K.apply_le_supportFun f (hK_symm x hx)
  · simpa using K.apply_le_supportFun (-f) (hK_symm x hx)

/-- For a centrally symmetric convex body `K` and `x ∈ K`, `|f x| ≤ K.supportFun f`. -/
theorem abs_apply_le_supportFun_of_neg_mem {K : ConvexBody V} (hK_symm : ∀ x ∈ K, -x ∈ K)
    (f : StrongDual ℝ V) {x : V} (hx : x ∈ K) : |f x| ≤ K.supportFun f :=
  abs_le.mpr ⟨by linarith [K.apply_le_supportFun f (hK_symm x hx), map_neg f x],
    K.apply_le_supportFun f hx⟩

end SymmetricSupport

section InteriorAndAdaptedSphere

private lemma ne_zero_of_mem_unit_sphere {B : Type*} [NormedAddCommGroup B]
    {u : B} (hu : u ∈ Metric.sphere (0 : B) 1) : u ≠ 0 := by
  intro h0; have h := mem_sphere_zero_iff_norm.mp hu; simp [h0] at h

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

private noncomputable def unitSphereOfNeZero {w : B} (hw : w ≠ 0) : Metric.sphere (0 : B) 1 :=
  ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr (by
    have hp : 0 < ‖w‖ := norm_pos_iff.mpr hw
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne'])⟩

/-- When `0 ∈ interior (V : Set B)`, *every* countable dense sequence `s` on `Metric.sphere 0 1`
recovers `V.supportFun` via `sSup_j (radialFun V (s j) * xstar (s j))`. -/
theorem supportFun_eq_sSup_radialFun_mul_of_zero_mem_interior {V : ConvexBody B}
    (h0_int : (0 : B) ∈ interior (V : Set B)) {s : ℕ → Metric.sphere (0 : B) 1}
    (hs : DenseRange s) (xstar : StrongDual ℝ B) :
    V.supportFun xstar =
      sSup (Set.range fun j : ℕ ↦ Convex.radialFun (V : Set B) (s j).1 * xstar (s j).1) := by
  have h0 : (0 : B) ∈ (V : Set B) := interior_subset h0_int
  set R : ℕ → ℝ := fun j ↦ Convex.radialFun (V : Set B) (s j).1 * xstar (s j).1
  have hR_le : ∀ j : ℕ, R j ≤ V.supportFun xstar := fun j ↦ by
    have hmem := Convex.radialFun_smul_mem V.isCompact h0 (ne_zero_of_mem_unit_sphere (s j).2)
    simpa [R, map_smul, smul_eq_mul] using V.apply_le_supportFun xstar hmem
  have hbdd : BddAbove (Set.range R) := ⟨V.supportFun xstar, by rintro _ ⟨j, rfl⟩; exact hR_le j⟩
  refine le_antisymm ?_ (csSup_le (range_nonempty R) (by rintro _ ⟨j, rfl⟩; exact hR_le j))
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.nhds_basis_ball.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
  have hsupp_nonneg : 0 ≤ V.supportFun xstar := by simpa using V.apply_le_supportFun xstar h0
  rcases hsupp_nonneg.eq_or_lt with hsupp_zero | hsupp_pos
  · rw [← hsupp_zero]
    have hnorm0 : ‖(s 0).1‖ = 1 := mem_sphere_zero_iff_norm.mp (s 0).2
    have hpm (c : ℝ) (hc : |c| < r) : c * xstar (s 0).1 ≤ 0 := by
      have hm : c • (s 0).1 ∈ (V : Set B) := hr_sub (by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, hnorm0, mul_one]; exact hc)
      simpa [map_smul, smul_eq_mul] using (V.apply_le_supportFun xstar hm).trans hsupp_zero.symm.le
    have hx0 : xstar (s 0).1 = 0 := by
      nlinarith [hpm (r / 2) (by rw [abs_of_pos (half_pos hr_pos)]; linarith),
        hpm (-(r / 2)) (by rw [abs_neg, abs_of_pos (half_pos hr_pos)]; linarith)]
    exact (show R 0 = 0 by simp [R, hx0]) ▸ le_csSup hbdd (mem_range_self 0)
  · obtain ⟨x₀, hx₀_face⟩ := V.exists_mem_supportFace xstar
    obtain ⟨hx₀V, hfx₀⟩ := V.mem_supportFace.mp hx₀_face
    have hx₀_ne : x₀ ≠ 0 := by rintro rfl; rw [map_zero] at hfx₀; exact hsupp_pos.ne hfx₀
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    set ε : ℝ := min (1 / 2) (δ / (2 * (V.supportFun xstar + 1)))
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ (by positivity))
    have h1e_pos : 0 < 1 - ε := sub_pos.mpr ((min_le_left _ _).trans_lt (by norm_num))
    set w : B := (1 - ε) • x₀
    have hw_ne : w ≠ 0 := smul_ne_zero h1e_pos.ne' hx₀_ne
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hw_int : w ∈ interior (V : Set B) := by
      refine mem_interior.mpr ⟨Metric.ball w (ε * r), fun y hy ↦ ?_, isOpen_ball,
        mem_ball_self (mul_pos hε_pos hr_pos)⟩
      rw [mem_ball, dist_eq_norm] at hy
      have hz : ε⁻¹ • (y - w) ∈ Metric.ball (0 : B) r := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le)]
        exact (inv_mul_lt_iff₀ hε_pos).mpr hy
      have hy_eq : (1 - ε) • x₀ + ε • (ε⁻¹ • (y - w)) = y := by
        dsimp only [w]; rw [smul_inv_smul₀ hε_pos.ne']; abel
      exact hy_eq ▸ V.convex hx₀V (hr_sub hz) h1e_pos.le hε_pos.le (sub_add_cancel 1 ε)
    let u := unitSphereOfNeZero hw_ne
    have hwu : ‖w‖ • u.1 = w := by
      change ‖w‖ • (‖w‖⁻¹ • w) = w; rw [smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
    have hfw : xstar w = (1 - ε) * V.supportFun xstar := by simp [w, map_smul, smul_eq_mul, hfx₀]
    have hε_lt : ε * V.supportFun xstar < δ := by
      refine (mul_le_mul_of_nonneg_right (min_le_right (1 / 2)
        (δ / (2 * (V.supportFun xstar + 1)))) hsupp_pos.le).trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    have hcont_x : Continuous (fun z : Metric.sphere (0 : B) 1 ↦ xstar z.1) :=
      xstar.continuous.comp continuous_subtype_val
    let U : Set (Metric.sphere (0 : B) 1) :=
      {z | ‖w‖ • z.1 ∈ interior (V : Set B) ∧ 0 < xstar z.1 ∧
        V.supportFun xstar - δ < ‖w‖ * xstar z.1}
    have hU_open : IsOpen U :=
      (isOpen_interior.preimage (continuous_const.smul continuous_subtype_val)).inter
        ((isOpen_Ioi.preimage hcont_x).inter (isOpen_Ioi.preimage (continuous_const.mul hcont_x)))
    have huU : u ∈ U := ⟨hwu.symm ▸ hw_int,
      by change 0 < xstar (‖w‖⁻¹ • w); rw [map_smul, smul_eq_mul, hfw]; positivity,
      by rw [← smul_eq_mul, ← map_smul, hwu, hfw]; linarith⟩
    obtain ⟨j, hjV, hj_pos, hj_gt⟩ := hs.exists_mem_open hU_open ⟨u, huU⟩
    have hw_le_rad : ‖w‖ ≤ Convex.radialFun (V : Set B) (s j).1 :=
      le_csSup (Convex.bddAbove_radialSet V.isCompact (ne_zero_of_mem_unit_sphere (s j).2))
        ⟨hw_pos.le, interior_subset hjV⟩
    exact sub_le_iff_le_add.mp (hj_gt.trans_le ((mul_le_mul_of_nonneg_right hw_le_rad
      hj_pos.le).trans (le_csSup hbdd (mem_range_self j)))).le

section Adapted

variable [SeparableSpace B]

/-- In any nontrivial separable real normed space `B`, every centrally symmetric convex body
`V : ConvexBody B` admits a countable dense sequence `s` on `Metric.sphere (0 : B) 1` satisfying
`V.supportFun xstar = sSup_j (Convex.radialFun (V : Set B) (s j).1 * xstar (s j).1)` for all
`xstar : StrongDual ℝ B`. -/
theorem exists_denseRange_sphere_supportFun_eq_sSup_radialFun_mul [Nontrivial B]
    {V : ConvexBody B} (hV_symm : ∀ x ∈ V, -x ∈ V) :
    ∃ s : ℕ → Metric.sphere (0 : B) 1, DenseRange s ∧ ∀ xstar : StrongDual ℝ B,
      V.supportFun xstar =
        sSup (Set.range fun j : ℕ ↦ Convex.radialFun (V : Set B) (s j).1 * xstar (s j).1) := by
  classical
  have : SecondCountableTopology B := UniformSpace.secondCountable_of_separable B
  obtain ⟨v₀, hv₀_ne⟩ := exists_ne (0 : B)
  have : Nonempty (Metric.sphere (0 : B) 1) := ⟨unitSphereOfNeZero hv₀_ne⟩
  have : Nonempty (V : Set B) := V.nonempty.to_subtype
  obtain ⟨s₀, hs₀_dense⟩ := TopologicalSpace.exists_dense_seq (Metric.sphere (0 : B) 1)
  obtain ⟨y, hy_dense⟩ := TopologicalSpace.exists_dense_seq (V : Set B)
  let u : ℕ → Metric.sphere (0 : B) 1 := fun m ↦
    if hy0 : (y m).1 = 0 then s₀ 0 else unitSphereOfNeZero hy0
  let s : ℕ → Metric.sphere (0 : B) 1 := fun n ↦ if n % 2 = 0 then s₀ (n / 2) else u (n / 2)
  have hs_even : ∀ k : ℕ, s (2 * k) = s₀ k := fun k ↦ by
    simp [s, show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega]
  have hs_odd : ∀ m : ℕ, s (2 * m + 1) = u m := fun m ↦ by
    simp [s, show (2 * m + 1) / 2 = m by omega]
  refine ⟨s, hs₀_dense.mono (by rintro _ ⟨k, rfl⟩; exact ⟨2 * k, hs_even k⟩), fun xstar ↦ ?_⟩
  have h0 : (0 : B) ∈ (V : Set B) := V.zero_mem_of_symmetric hV_symm
  set R : ℕ → ℝ := fun j ↦ Convex.radialFun (V : Set B) (s j).1 * xstar (s j).1
  have hmem_V : ∀ j : ℕ, Convex.radialFun (V : Set B) (s j).1 • (s j).1 ∈ (V : Set B) :=
    fun j ↦ Convex.radialFun_smul_mem V.isCompact h0 (ne_zero_of_mem_unit_sphere (s j).2)
  have hR_le : ∀ j : ℕ, R j ≤ V.supportFun xstar := fun j ↦ by
    simpa [R, map_smul, smul_eq_mul] using V.apply_le_supportFun xstar (hmem_V j)
  have hbdd : BddAbove (Set.range R) := ⟨V.supportFun xstar, by rintro _ ⟨j, rfl⟩; exact hR_le j⟩
  refine le_antisymm ?_ (csSup_le (range_nonempty R) (by rintro _ ⟨j, rfl⟩; exact hR_le j))
  rcases (show 0 ≤ V.supportFun xstar by simpa using V.apply_le_supportFun xstar h0).eq_or_lt
    with hsupp_zero | hsupp_pos
  · rw [← hsupp_zero]
    have hR0_abs : |R 0| ≤ V.supportFun xstar := by
      simpa [R, map_smul, smul_eq_mul] using
        abs_apply_le_supportFun_of_neg_mem hV_symm xstar (hmem_V 0)
    exact (abs_nonpos_iff.mp (hR0_abs.trans hsupp_zero.symm.le)) ▸ le_csSup hbdd (mem_range_self 0)
  · obtain ⟨x₀, hx₀_face⟩ := V.exists_mem_supportFace xstar
    obtain ⟨hx₀V, hfx₀⟩ := V.mem_supportFace.mp hx₀_face
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hcont_V : Continuous (fun z : (V : Set B) ↦ xstar z.1) :=
      xstar.continuous.comp continuous_subtype_val
    let UV : Set (V : Set B) := {z | 0 < xstar z.1 ∧ V.supportFun xstar - ε < xstar z.1}
    have hx₀_UV : (⟨x₀, hx₀V⟩ : (V : Set B)) ∈ UV := ⟨hfx₀.symm ▸ hsupp_pos, by dsimp; linarith⟩
    obtain ⟨m, hfym_pos, hfym_gt⟩ := hy_dense.exists_mem_open
      ((isOpen_Ioi.preimage hcont_V).inter (isOpen_Ioi.preimage hcont_V)) ⟨⟨x₀, hx₀V⟩, hx₀_UV⟩
    have hym_ne : (y m).1 ≠ 0 := fun h0 ↦ by simp [h0] at hfym_pos
    have hym_pos : 0 < ‖(y m).1‖ := norm_pos_iff.mpr hym_ne
    have hs_val : (s (2 * m + 1)).1 = ‖(y m).1‖⁻¹ • (y m).1 := by
      rw [hs_odd m]; simp [u, hym_ne, unitSphereOfNeZero]
    have hym_smul : ‖(y m).1‖ • (s (2 * m + 1)).1 = (y m).1 := by
      rw [hs_val, smul_smul, mul_inv_cancel₀ hym_pos.ne', one_smul]
    have hnorm_le_rad : ‖(y m).1‖ ≤ Convex.radialFun (V : Set B) (s (2 * m + 1)).1 :=
      le_csSup (Convex.bddAbove_radialSet V.isCompact
        (ne_zero_of_mem_unit_sphere (s (2 * m + 1)).2))
        ⟨hym_pos.le, hym_smul.symm ▸ (y m).2⟩
    have hf_unit_pos : 0 < xstar (s (2 * m + 1)).1 := by
      rw [hs_val, map_smul, smul_eq_mul]; exact mul_pos (inv_pos.mpr hym_pos) hfym_pos
    have hfym_le_R : xstar (y m).1 ≤ R (2 * m + 1) := by
      calc xstar (y m).1 = ‖(y m).1‖ * xstar (s (2 * m + 1)).1 := by
            conv_lhs => rw [← hym_smul]
            rw [map_smul, smul_eq_mul]
        _ ≤ R (2 * m + 1) := mul_le_mul_of_nonneg_right hnorm_le_rad hf_unit_pos.le
    exact sub_le_iff_le_add.mp
      (hfym_gt.trans_le (hfym_le_R.trans (le_csSup hbdd (mem_range_self (2 * m + 1))))).le

/-- In *any* separable real normed space `B` (including the subsingleton case), every centrally
symmetric `V : ConvexBody B` admits `v : ℕ → B` in `V` recovering `V.supportFun` via `sSup`. -/
theorem exists_seq_mem_and_supportFun_eq_sSup {V : ConvexBody B} (hV_symm : ∀ x ∈ V, -x ∈ V) :
    ∃ v : ℕ → B, (∀ j : ℕ, v j ∈ V) ∧
      ∀ xstar : StrongDual ℝ B, V.supportFun xstar = sSup (Set.range fun j : ℕ ↦ xstar (v j)) := by
  have h0 : (0 : B) ∈ V := V.zero_mem_of_symmetric hV_symm
  rcases subsingleton_or_nontrivial B with hB_sub | hB_nontriv
  · refine ⟨fun _ ↦ 0, fun _ ↦ h0, fun xstar ↦ ?_⟩
    have hsupp : V.supportFun xstar = 0 :=
      le_antisymm (V.supportFun_le_iff.mpr fun x _ ↦ by rw [Subsingleton.elim x 0, map_zero])
        (by simpa using V.apply_le_supportFun xstar h0)
    have hrange : (Set.range fun _ : ℕ ↦ xstar (0 : B)) = {0} := by ext r; simp
    rw [hsupp, hrange, csSup_singleton]
  · obtain ⟨s, -, hs_supp⟩ := exists_denseRange_sphere_supportFun_eq_sSup_radialFun_mul hV_symm
    refine ⟨fun j ↦ Convex.radialFun (V : Set B) (s j).1 • (s j).1, fun j ↦
      Convex.radialFun_smul_mem V.isCompact h0 (ne_zero_of_mem_unit_sphere (s j).2),
      fun xstar ↦ ?_⟩
    rw [hs_supp xstar]; congr 1; ext r; simp [map_smul, smul_eq_mul]

end Adapted

end InteriorAndAdaptedSphere

section SegmentCounterexample

private abbrev e0Fin2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single (0 : Fin 2) (1 : ℝ))
private abbrev e1Fin2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single (1 : Fin 2) (1 : ℝ))

/-- The horizontal unit segment `[-e₀, e₀]` in `EuclideanSpace ℝ (Fin 2)` packaged as a convex
body, providing a centrally symmetric compact convex witness with empty interior. -/
noncomputable def unitSegmentEuclideanFinTwo : ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := segment ℝ (-e0Fin2) e0Fin2
  convex' := convex_segment _ _
  isCompact' := by rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  nonempty' := ⟨e0Fin2, right_mem_segment ℝ _ _⟩

@[simp, grind =]
theorem coe_unitSegmentEuclideanFinTwo :
    (unitSegmentEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) =
      segment ℝ (-WithLp.toLp 2 (Pi.single (0 : Fin 2) (1 : ℝ)))
        (WithLp.toLp 2 (Pi.single (0 : Fin 2) (1 : ℝ))) := (rfl)

@[simp, grind =]
theorem mem_unitSegmentEuclideanFinTwo {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSegmentEuclideanFinTwo ↔
      x ∈ segment ℝ (-WithLp.toLp 2 (Pi.single (0 : Fin 2) (1 : ℝ)))
        (WithLp.toLp 2 (Pi.single (0 : Fin 2) (1 : ℝ))) := Iff.rfl

/-- `ConvexBody.unitSegmentEuclideanFinTwo` is centrally symmetric. -/
theorem neg_mem_unitSegmentEuclideanFinTwo :
    ∀ x ∈ unitSegmentEuclideanFinTwo, -x ∈ unitSegmentEuclideanFinTwo := by
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  exact ⟨b, a, hb, ha, by linarith, by simp only [neg_add_rev, smul_neg, neg_neg]⟩

private lemma ofLp_one_eq_zero_of_mem_unitSegment {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitSegmentEuclideanFinTwo) : x.ofLp 1 = 0 := by
  rcases hx with ⟨a, b, -, -, -, rfl⟩; simp [e0Fin2]

/-- `ConvexBody.unitSegmentEuclideanFinTwo` has empty interior in `EuclideanSpace ℝ (Fin 2)`. -/
theorem interior_unitSegmentEuclideanFinTwo_eq_empty :
    interior (unitSegmentEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro x hx
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.nhds_basis_ball.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have he1_norm : ‖e1Fin2‖ = 1 := by simp [e1Fin2, PiLp.norm_single]
  have hy_mem : x + (r / 2) • e1Fin2 ∈ unitSegmentEuclideanFinTwo := hr_sub (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), he1_norm, mul_one]; linarith)
  have hx1 := ofLp_one_eq_zero_of_mem_unitSegment (interior_subset hx)
  have hy1 := ofLp_one_eq_zero_of_mem_unitSegment hy_mem
  simp [e1Fin2, hx1] at hy1; linarith

/-- Support function of `unitSegmentEuclideanFinTwo` along the first coordinate equals `1`. -/
theorem supportFun_unitSegmentEuclideanFinTwo_toDual_single :
    unitSegmentEuclideanFinTwo.supportFun
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2 (Pi.single (0 : Fin 2) (1 : ℝ)))) = 1 := by
  let f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e0Fin2
  have hf_eval : ∀ z : EuclideanSpace ℝ (Fin 2), f z = z.ofLp 0 := fun z ↦ by
    simp [f, e0Fin2, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
  change unitSegmentEuclideanFinTwo.supportFun f = 1
  refine le_antisymm (unitSegmentEuclideanFinTwo.supportFun_le_iff.mpr ?_) ?_
  · rintro _ ⟨a, b, ha, hb, hab, rfl⟩; rw [hf_eval]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, e0Fin2, Pi.single_eq_same,
      smul_eq_mul, mul_neg, mul_one]; linarith
  · have hfe0 : f e0Fin2 = 1 := by simp [hf_eval, e0Fin2]
    exact hfe0 ▸ unitSegmentEuclideanFinTwo.apply_le_supportFun f (right_mem_segment ℝ (-e0Fin2) _)

/-- In `EuclideanSpace ℝ (Fin 2)`, there exists a countable dense sequence `s` on the unit sphere
whose rays miss `unitSegmentEuclideanFinTwo \ {0}` (`radialFun = 0` at every `s j`), so that
`sSup_j (radialFun V (s j) * θ (s j)) = 0 < 1 = V.supportFun θ` on the dual unit sphere. -/
theorem exists_denseRange_sphere_radialFun_unitSegment_eq_zero :
    ∃ s : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, DenseRange s ∧
      (∀ j : ℕ, sSup {t : ℝ | 0 < t ∧ t • (s j).1 ∈ (unitSegmentEuclideanFinTwo : Set _)} = 0) ∧
      (∀ j : ℕ, Convex.radialFun (unitSegmentEuclideanFinTwo : Set _) (s j).1 = 0) ∧
      ∃ θ : Metric.sphere (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) 1,
        unitSegmentEuclideanFinTwo.supportFun θ.1 = 1 ∧
          sSup (Set.range fun j : ℕ ↦
            Convex.radialFun (unitSegmentEuclideanFinTwo : Set _) (s j).1 * θ.1 (s j).1) = 0 := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  have he1_norm : ‖e1Fin2‖ = 1 := by simp [e1Fin2, PiLp.norm_single]
  let U : Set (Metric.sphere (0 : E₂) 1) := {u | u.1.ofLp 1 ≠ 0}
  have hU_ne : Nonempty U :=
    ⟨⟨⟨e1Fin2, mem_sphere_zero_iff_norm.mpr he1_norm⟩, by simp [U, e1Fin2]⟩⟩
  have hU_dense : Dense U := fun u ↦ by
    by_cases hu1 : u.1.ofLp 1 ≠ 0
    · exact subset_closure hu1
    · push Not at hu1
      have hw_coord : ∀ n : ℕ, (u.1 + (1 / ((n : ℝ) + 1)) • e1Fin2).ofLp 1 = 1 / ((n : ℝ) + 1) :=
        fun n ↦ by rw [PiLp.add_apply, PiLp.smul_apply, hu1, zero_add]; simp
      have hw_ne : ∀ n : ℕ, u.1 + (1 / ((n : ℝ) + 1)) • e1Fin2 ≠ 0 := fun n h0 ↦ by
        have h1 := hw_coord n; rw [h0] at h1
        linarith [show (0 : E₂).ofLp 1 = 0 from rfl, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      let v : ℕ → Metric.sphere (0 : E₂) 1 := fun n ↦ unitSphereOfNeZero (hw_ne n)
      have hv_mem : ∀ n : ℕ, v n ∈ U := fun n ↦ by
        change (‖u.1 + (1 / ((n : ℝ) + 1)) • e1Fin2‖⁻¹ •
          (u.1 + (1 / ((n : ℝ) + 1)) • e1Fin2)).ofLp 1 ≠ 0
        rw [PiLp.smul_apply, smul_eq_mul, hw_coord n]
        exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (hw_ne n))) (by positivity)
      have htend_w : Tendsto (fun n : ℕ ↦ u.1 + (1 / ((n : ℝ) + 1)) • e1Fin2)
          atTop (𝓝 (u.1 + (0 : ℝ) • e1Fin2)) :=
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.smul_const e1Fin2)
      rw [zero_smul, add_zero] at htend_w
      have hu_norm : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have htend_v : Tendsto v atTop (𝓝 u) := by
        rw [tendsto_subtype_rng]
        have hsmul := (htend_w.norm.inv₀ (by rw [hu_norm]; exact one_ne_zero)).smul htend_w
        rwa [hu_norm, inv_one, one_smul] at hsmul
      exact mem_closure_of_tendsto htend_v (Eventually.of_forall hv_mem)
  obtain ⟨g, hg⟩ := TopologicalSpace.exists_dense_seq U
  let s : ℕ → Metric.sphere (0 : E₂) 1 := fun j ↦ (g j).1
  have hpos_empty : ∀ j : ℕ,
      {t : ℝ | 0 < t ∧ t • (s j).1 ∈ (unitSegmentEuclideanFinTwo : Set E₂)} = ∅ := fun j ↦ by
    ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨ht_pos, ht_mem⟩
    have h1 : t * (s j).1.ofLp 1 = 0 := ofLp_one_eq_zero_of_mem_unitSegment ht_mem
    exact (g j).2 ((mul_eq_zero.mp h1).resolve_left ht_pos.ne')
  have hsSup_zero : ∀ j : ℕ,
      sSup {t : ℝ | 0 < t ∧ t • (s j).1 ∈ (unitSegmentEuclideanFinTwo : Set E₂)} = 0 :=
    fun j ↦ by rw [hpos_empty j, Real.sSup_empty]
  have hrad_zero : ∀ j : ℕ,
      Convex.radialFun (unitSegmentEuclideanFinTwo : Set E₂) (s j).1 = 0 :=
    fun j ↦ by rw [← Convex.sSup_pos_smul_mem_eq_radialFun, hsSup_zero j]
  have he0_norm : ‖e0Fin2‖ = 1 := by simp [e0Fin2, PiLp.norm_single]
  let f₀ : StrongDual ℝ E₂ := InnerProductSpace.toDual ℝ E₂ e0Fin2
  let θ : Metric.sphere (0 : StrongDual ℝ E₂) 1 :=
    ⟨f₀, mem_sphere_zero_iff_norm.mpr ((LinearIsometryEquiv.norm_map _ _).trans he0_norm)⟩
  refine ⟨s, hU_dense.denseRange_val.comp hg continuous_subtype_val, hsSup_zero, hrad_zero, θ,
    supportFun_unitSegmentEuclideanFinTwo_toDual_single, ?_⟩
  have hrange : (Set.range fun j : ℕ ↦
      Convex.radialFun (unitSegmentEuclideanFinTwo : Set E₂) (s j).1 * θ.1 (s j).1) = {0} := by
    ext r; simp [hrad_zero]
  rw [hrange, csSup_singleton]

end SegmentCounterexample

end ConvexBody

/-! ### 2. Asymptotic Density Shift and Dyadically Multiplexed Gaussian Sequences -/

namespace Nat

private lemma card_filter_range_succ_eq_preimage_succ (T : Set ℕ) [DecidablePred (· ∈ T)]
    [DecidablePred (· ∈ (· + 1) ⁻¹' T)] (n : ℕ) :
    ((Finset.range (n + 1)).filter (· ∈ T)).card =
      ((Finset.range n).filter (· ∈ (· + 1) ⁻¹' T)).card + (if 0 ∈ T then 1 else 0) := by
  induction n with
  | zero =>
    have hr1 : Finset.range 1 = {0} := rfl
    rw [hr1, Finset.range_zero, Finset.filter_empty, Finset.card_empty, zero_add,
      Finset.filter_singleton]
    by_cases h0 : 0 ∈ T <;> simp [h0]
  | succ m ih =>
    have hl : ((Finset.range (m + 1 + 1)).filter (· ∈ T)).card =
        ((Finset.range (m + 1)).filter (· ∈ T)).card + (if m + 1 ∈ T then 1 else 0) := by
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs <;> simp [Finset.card_insert_of_notMem]
    have hr : ((Finset.range (m + 1)).filter (· ∈ (· + 1) ⁻¹' T)).card =
        ((Finset.range m).filter (· ∈ (· + 1) ⁻¹' T)).card + (if m + 1 ∈ T then 1 else 0) := by
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hm : m ∈ (· + 1) ⁻¹' T
      · have hm' : m + 1 ∈ T := hm; simp [hm, hm', Finset.card_insert_of_notMem]
      · have hm' : m + 1 ∉ T := hm; simp [hm, hm']
    omega

/-- Shifting `T ⊆ ℕ` by `1` preserves asymptotic natural density. -/
theorem HasAsymptoticDensity.preimage_succ {T : Set ℕ} {p : ℝ} (hT : Nat.HasAsymptoticDensity T p) :
    Nat.HasAsymptoticDensity ((· + 1) ⁻¹' T) p := by
  classical
  rw [Nat.hasAsymptoticDensity_iff] at hT ⊢
  set c0 : ℝ := if 0 ∈ T then 1 else 0
  have hshift : Tendsto
      (fun n : ℕ ↦ (((Finset.range (n + 1)).filter (· ∈ T)).card : ℝ) / ((n : ℝ) + 1))
      atTop (𝓝 p) := (hT.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by simp [Function.comp_apply]
  have h1n := tendsto_const_nhds (x := (1 : ℝ)).add tendsto_one_div_atTop_nhds_zero_nat
  rw [add_zero] at h1n
  have hc0n := tendsto_one_div_atTop_nhds_zero_nat.const_mul c0
  rw [mul_zero] at hc0n
  have hcomb := (hshift.mul h1n).sub hc0n
  rw [mul_one, sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hcard : (((Finset.range (n + 1)).filter (· ∈ T)).card : ℝ) =
      (((Finset.range n).filter (· ∈ (· + 1) ⁻¹' T)).card : ℝ) + c0 := by
    rw [card_filter_range_succ_eq_preimage_succ]; push_cast; rfl
  rw [hcard]; field_simp; ring

end Nat

namespace ProbabilityTheory

section DavydovSeqBasic

/-- Dyadically multiplexed sequence `X_n(ω) = ξ_n(ω) • v_{m(n)}` (`m(n) = Nat.dyadicBlockIdx n`). -/
def davydovSeq {B Ω : Type*} [SMul ℝ B] (v : ℕ → B) (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : B :=
  ξ n ω • v (Nat.dyadicBlockIdx n)

/-- Definitional unfolding of `ProbabilityTheory.davydovSeq`. -/
theorem davydovSeq_def {B Ω : Type*} [SMul ℝ B] (v : ℕ → B) (ξ : ℕ → Ω → ℝ) :
    davydovSeq v ξ = fun n ω ↦ ξ n ω • v (Nat.dyadicBlockIdx n) := (rfl)

@[simp, grind =]
theorem davydovSeq_apply {B Ω : Type*} [SMul ℝ B] (v : ℕ → B) (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    davydovSeq v ξ n ω = ξ n ω • v (Nat.dyadicBlockIdx n) := (rfl)

/-- On `n ∈ Nat.dyadicBlock m`, `davydovSeq v ξ n ω = ξ n ω • v m`. -/
theorem davydovSeq_of_mem_dyadicBlock {B Ω : Type*} [SMul ℝ B] (v : ℕ → B) (ξ : ℕ → Ω → ℝ)
    {m n : ℕ} (hn : n ∈ Nat.dyadicBlock m) (ω : Ω) : davydovSeq v ξ n ω = ξ n ω • v m := by
  rw [davydovSeq_apply, Nat.mem_dyadicBlock_iff.mp hn]

/-- Sphere-radial-reach identity `davydovSeq (fun m ↦ radialFun L (s m) • s m) ξ n ω =
(radialFun L (s m) * ξ n ω) • s m` for `m = Nat.dyadicBlockIdx n`. -/
theorem davydovSeq_radialFun_smul_eq {B Ω : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : Set B) (s : ℕ → Metric.sphere (0 : B) 1) (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    davydovSeq (fun m ↦ Convex.radialFun L (s m).1 • (s m).1) ξ n ω =
      (Convex.radialFun L (s (Nat.dyadicBlockIdx n)).1 * ξ n ω) • (s (Nat.dyadicBlockIdx n)).1 := by
  rw [davydovSeq_apply, smul_smul, mul_comm]

end DavydovSeqBasic

section DavydovSeqLaws

variable {B Ω : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace Ω] {P : Measure Ω}

/-- Mutual independence of `davydovSeq v ξ` from mutual independence of `ξ`. -/
theorem iIndepFun_davydovSeq (v : ℕ → B) {ξ : ℕ → Ω → ℝ} (hξ_indep : iIndepFun ξ P) :
    iIndepFun (davydovSeq v ξ) P :=
  hξ_indep.comp (fun n ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (v (Nat.dyadicBlockIdx n)))
    (fun n ↦ ((ContinuousLinearMap.id ℝ ℝ).smulRight
      (v (Nat.dyadicBlockIdx n))).continuous.measurable)

/-- Banach-space Gaussian law of `davydovSeq v ξ k` when `ξ k` has law `gaussianReal 0 1`. -/
theorem hasGaussianLaw_davydovSeq (v : ℕ → B) {ξ : ℕ → Ω → ℝ} {k : ℕ}
    (hξ_meas : AEMeasurable (ξ k) P) (hξ_law : P.map (ξ k) = gaussianReal 0 1) :
    HasGaussianLaw (davydovSeq v ξ k) P :=
  (⟨hξ_meas, hξ_law⟩ : HasLaw (ξ k) (gaussianReal 0 1) P).hasGaussianLaw.map_fun
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (v (Nat.dyadicBlockIdx k)))

end DavydovSeqLaws

section DavydovSeqMomentsAndTails

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

private lemma integral_sq_gaussianReal_zero_one : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have hvar : Var[fun x : ℝ ↦ x; gaussianReal 0 1] = (1 : ℝ≥0) := variance_fun_id_gaussianReal
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  simpa using hvar

private lemma smul_mem_dilated_of_abs_le {V : ConvexBody B} (hV_symm : ∀ x ∈ V, -x ∈ V)
    {w : B} (hw : w ∈ V) {r c : ℝ} (hc : 0 ≤ c) (hr : |r| ≤ c) : r • w ∈ c • (V : Set B) := by
  have h0 : (0 : B) ∈ V := V.zero_mem_of_symmetric hV_symm
  rcases hc.eq_or_lt with rfl | hc_pos
  · exact ⟨0, h0, by simp [abs_nonpos_iff.mp hr]⟩
  · set t : ℝ := r / c
    have ht_abs : |t| ≤ 1 := by dsimp only [t]; rwa [abs_div, abs_of_pos hc_pos, div_le_one hc_pos]
    have htw_mem : t • w ∈ (V : Set B) := by
      rcases le_or_gt 0 t with ht0 | ht_neg
      · simpa using V.convex h0 hw (sub_nonneg.mpr ((le_abs_self t).trans ht_abs)) ht0
          (sub_add_cancel 1 t)
      · simpa [smul_neg, neg_smul] using
          V.convex h0 (hV_symm w hw) (sub_nonneg.mpr ((neg_le_abs t).trans ht_abs))
            (neg_nonneg.mpr ht_neg.le) (sub_add_cancel 1 (-t))
    exact ⟨t • w, htw_mem, by dsimp only [t]; rw [smul_smul, mul_div_cancel₀ _ hc_pos.ne']⟩

private lemma infDist_gt_subset_abs_gt {Ω : Type*} {V : ConvexBody B} (hV_symm : ∀ x ∈ V, -x ∈ V)
    {w : B} (hw : w ∈ V) (ξn : Ω → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    {ω : Ω | ε < Metric.infDist (ξn ω • w) (((1 + ε) * gaussianHullScale n) • (V : Set B))} ⊆
      {ω : Ω | (1 + ε) * gaussianHullScale n < |ξn ω|} := by
  intro ω hω; simp only [mem_ofPred_eq] at hω ⊢; by_contra hle; push Not at hle
  have hmem := smul_mem_dilated_of_abs_le hV_symm hw
    (mul_nonneg (by linarith) (gaussianHullScale_nonneg n)) hle
  have hd : Metric.infDist (ξn ω • w) (((1 + ε) * gaussianHullScale n) • (V : Set B)) ≤
      dist (ξn ω • w) (ξn ω • w) := Metric.infDist_le_dist_of_mem hmem
  rw [dist_self] at hd; linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `L²` membership of `davydovSeq v ξ k` when `ξ k` has distribution `gaussianReal 0 1`. -/
theorem memLp_two_davydovSeq (v : ℕ → B) {ξ : ℕ → Ω → ℝ} {k : ℕ}
    (hξ_meas : AEMeasurable (ξ k) P) (hξ_law : P.map (ξ k) = gaussianReal 0 1) :
    MemLp (davydovSeq v ξ k) 2 P := by
  have hid : MemLp (id : ℝ → ℝ) 2 (P.map (ξ k)) := by rw [hξ_law]; exact memLp_id_gaussianReal 2
  exact ((ContinuousLinearMap.id ℝ ℝ).smulRight (v (Nat.dyadicBlockIdx k))).comp_memLp'
    ((memLp_map_measure_iff hid.aestronglyMeasurable hξ_meas).mp hid)

/-- Centered Bochner expectation `∫ ω, davydovSeq v ξ k ω ∂P = 0` in complete normed spaces. -/
theorem integral_davydovSeq_eq_zero [CompleteSpace B] (v : ℕ → B) {ξ : ℕ → Ω → ℝ} {k : ℕ}
    (hξ_meas : AEMeasurable (ξ k) P) (hξ_law : P.map (ξ k) = gaussianReal 0 1) :
    ∫ ω, davydovSeq v ξ k ω ∂P = 0 := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ x) (P.map (ξ k)) := aestronglyMeasurable_id
  have hmean : ∫ ω, ξ k ω ∂P = 0 := by
    rw [← integral_map hξ_meas hm, hξ_law, integral_id_gaussianReal]
  simp only [davydovSeq_apply]; rw [integral_smul_const, hmean, zero_smul]

/-- Exact second norm moment `∫ ω, ‖davydovSeq v ξ k ω‖ ^ 2 ∂P = ‖v (Nat.dyadicBlockIdx k)‖ ^ 2`. -/
theorem integral_norm_sq_davydovSeq (v : ℕ → B) {ξ : ℕ → Ω → ℝ} {k : ℕ}
    (hξ_meas : AEMeasurable (ξ k) P) (hξ_law : P.map (ξ k) = gaussianReal 0 1) :
    ∫ ω, ‖davydovSeq v ξ k ω‖ ^ 2 ∂P = ‖v (Nat.dyadicBlockIdx k)‖ ^ 2 := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) (P.map (ξ k)) := by fun_prop
  have hsq : ∫ ω, ξ k ω ^ 2 ∂P = 1 := by
    rw [← integral_map hξ_meas hm, hξ_law]; exact integral_sq_gaussianReal_zero_one
  have hpt : (fun ω ↦ ‖davydovSeq v ξ k ω‖ ^ 2) =
      fun ω ↦ ξ k ω ^ 2 * ‖v (Nat.dyadicBlockIdx k)‖ ^ 2 := by
    ext ω; rw [davydovSeq_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hpt, integral_mul_const, hsq, one_mul]

/-- Upper-boundedness of `Set.range (fun n ↦ ∫ ω, ‖davydovSeq v ξ n ω‖ ^ 2 ∂P)` for `v` in `V`. -/
theorem bddAbove_range_integral_norm_sq_davydovSeq {V : ConvexBody B} {v : ℕ → B}
    (hv : ∀ m : ℕ, v m ∈ V) {ξ : ℕ → Ω → ℝ}
    (hξ_meas : ∀ n : ℕ, AEMeasurable (ξ n) P) (hξ_law : ∀ n : ℕ, P.map (ξ n) = gaussianReal 0 1) :
    BddAbove (Set.range fun n : ℕ ↦ ∫ ω, ‖davydovSeq v ξ n ω‖ ^ 2 ∂P) := by
  obtain ⟨R, -, hR⟩ := V.isBounded.exists_pos_norm_le
  refine ⟨R ^ 2, ?_⟩; rintro _ ⟨n, rfl⟩; dsimp only
  rw [integral_norm_sq_davydovSeq v (hξ_meas n) (hξ_law n)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hR _ (hv (Nat.dyadicBlockIdx n))) 2

/-- Existential uniform upper bound `∃ M : ℝ, ∀ n, ∫ ω, ‖davydovSeq v ξ n ω‖ ^ 2 ∂P ≤ M`. -/
theorem exists_forall_integral_norm_sq_davydovSeq_le {V : ConvexBody B} {v : ℕ → B}
    (hv : ∀ m : ℕ, v m ∈ V) {ξ : ℕ → Ω → ℝ}
    (hξ_meas : ∀ n : ℕ, AEMeasurable (ξ n) P) (hξ_law : ∀ n : ℕ, P.map (ξ n) = gaussianReal 0 1) :
    ∃ M : ℝ, ∀ n : ℕ, ∫ ω, ‖davydovSeq v ξ n ω‖ ^ 2 ∂P ≤ M := by
  obtain ⟨M, hM⟩ := bddAbove_range_integral_norm_sq_davydovSeq hv hξ_meas hξ_law
  exact ⟨M, fun n ↦ hM (mem_range_self n)⟩

private lemma ae_forall_tendsto_infDist_of_seq {V : ConvexBody B} (hV_symm : ∀ x ∈ V, -x ∈ V)
    {w : ℕ → B} (hw : ∀ n : ℕ, w n ∈ V) {ξ : ℕ → Ω → ℝ}
    (hξ_meas : ∀ n : ℕ, AEMeasurable (ξ n) P) (hξ_law : ∀ n : ℕ, P.map (ξ n) = gaussianReal 0 1) :
    ∀ᵐ ω ∂P, ∀ ε > 0, Tendsto (fun n : ℕ ↦
      Metric.infDist (ξ n ω • w n) (((1 + ε) * gaussianHullScale n) • (V : Set B)))
      atTop (𝓝 0) := by
  have hbound : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      |ξ n ω| ≤ (1 + 1 / ((m : ℝ) + 1)) * gaussianHullScale n :=
    fun m ↦ ae_eventually_abs_le_one_add_mul_gaussianHullScale hξ_meas hξ_law (by positivity)
  rw [← ae_all_iff] at hbound
  filter_upwards [hbound] with ω hω ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hω m] with n hn
  have hle : |ξ n ω| ≤ (1 + ε) * gaussianHullScale n :=
    hn.trans (mul_le_mul_of_nonneg_right (by linarith) (gaussianHullScale_nonneg n))
  have hmem := smul_mem_dilated_of_abs_le hV_symm (hw n)
    (mul_nonneg (by linarith) (gaussianHullScale_nonneg n)) hle
  have hd : Metric.infDist (ξ n ω • w n) (((1 + ε) * gaussianHullScale n) • (V : Set B)) ≤
      dist (ξ n ω • w n) (ξ n ω • w n) := Metric.infDist_le_dist_of_mem hmem
  rw [dist_self] at hd; exact (le_antisymm hd infDist_nonneg).symm

private lemma ae_totallyBounded_of_seq {V : ConvexBody B} (hV_symm : ∀ x ∈ V, -x ∈ V)
    {w : ℕ → B} (hw : ∀ n : ℕ, w n ∈ V) {ξ : ℕ → Ω → ℝ}
    (hξ_meas : ∀ n : ℕ, AEMeasurable (ξ n) P) (hξ_law : ∀ n : ℕ, P.map (ξ n) = gaussianReal 0 1) :
    ∀ᵐ ω ∂P, TotallyBounded (Set.range fun n : ℕ ↦
      (gaussianHullScale (n + 2 : ℕ))⁻¹ •
        sampleConvexHullBody (fun k ↦ ξ k ω • w k) (by omega : 1 ≤ n + 2)) := by
  have h0 : (0 : B) ∈ V := V.zero_mem_of_symmetric hV_symm
  filter_upwards [ae_forall_tendsto_infDist_of_seq hV_symm hw hξ_meas hξ_law] with ω hω
  exact (totallyBounded_range_inv_smul_sampleConvexHullBody h0
    tendsto_gaussianHullScale_nat_atTop ⟨1, monotoneOn_gaussianHullScale_nat⟩ hω).subset
    (by rintro _ ⟨n, rfl⟩; exact ⟨n + 1, rfl⟩)

variable {V : ConvexBody B} (hV_symm : ∀ x ∈ V, -x ∈ V) {v : ℕ → B} (hv : ∀ m : ℕ, v m ∈ V)
  {ξ : ℕ → Ω → ℝ} (hξ_meas : ∀ n : ℕ, AEMeasurable (ξ n) P)
  (hξ_law : ∀ n : ℕ, P.map (ξ n) = gaussianReal 0 1)

include hV_symm hv hξ_meas hξ_law

/-- Distance tail series summability (Eq. (6)) for `davydovSeq v ξ`. -/
theorem summable_measureReal_infDist_davydovSeq_gt {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℕ ↦ P.real {ω | ε < Metric.infDist (davydovSeq v ξ n ω)
      (((1 + ε) * gaussianHullScale n) • (V : Set B))}) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (summable_measureReal_abs_gt_gaussianHullScale hξ_meas hξ_law hε)
  have hs_meas : MeasurableSet {x : ℝ | (1 + ε) * gaussianHullScale n < |x|} :=
    measurableSet_Ioi.preimage continuous_abs.measurable
  have hmap := Measure.map_apply_of_aemeasurable (hξ_meas n) hs_meas
  rw [hξ_law n] at hmap
  exact measureReal_mono (infDist_gt_subset_abs_gt hV_symm (hv _) (ξ n) hε.le n)
    (hmap ▸ measure_ne_top _ _)

/-- Extended-nonnegative-real form of distance tail summability (Eq. (6)). -/
theorem tsum_measure_infDist_davydovSeq_gt_ne_top {ε : ℝ} (hε : 0 < ε) :
    (∑' n : ℕ, P {ω | ε < Metric.infDist (davydovSeq v ξ n ω)
      (((1 + ε) * gaussianHullScale n) • (V : Set B))}) ≠ ⊤ :=
  ne_top_of_le_ne_top (tsum_measure_abs_gt_gaussianHullScale_ne_top hξ_meas hξ_law hε)
    (tsum_le_tsum fun n ↦
      measure_mono (infDist_gt_subset_abs_gt hV_symm (hv (Nat.dyadicBlockIdx n)) (ξ n) hε.le n))

/-- Almost-sure convergence of distances to dilated envelopes (Eq. (5)). -/
theorem ae_forall_tendsto_infDist_davydovSeq :
    ∀ᵐ ω ∂P, ∀ ε > 0, Tendsto (fun n : ℕ ↦
      Metric.infDist (davydovSeq v ξ n ω) (((1 + ε) * gaussianHullScale n) • (V : Set B)))
      atTop (𝓝 0) :=
  ae_forall_tendsto_infDist_of_seq hV_symm (fun n ↦ hv (Nat.dyadicBlockIdx n)) hξ_meas hξ_law

/-- Thickened-envelope containment (Eq. (4), 0-indexed). -/
theorem ae_eventually_smul_sampleConvexHull_davydovSeq_subset_cthickening :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (gaussianHullScale n)⁻¹ • sampleConvexHull (davydovSeq v ξ · ω) n ⊆
        Metric.cthickening ε (V : Set B) := by
  filter_upwards [ae_forall_tendsto_infDist_davydovSeq hV_symm hv hξ_meas hξ_law] with ω hω ε hε
  exact eventually_smul_sampleConvexHull_subset_cthickening (V.zero_mem_of_symmetric hV_symm)
    tendsto_gaussianHullScale_nat_atTop ⟨1, monotoneOn_gaussianHullScale_nat⟩ hω hε

/-- Thickened-envelope containment (Eq. (4), 1-indexed). -/
theorem ae_eventually_smul_sampleConvexHullIcc_davydovSeq_subset_cthickening :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (gaussianHullScale n)⁻¹ • sampleConvexHullIcc (davydovSeq v ξ · ω) n ⊆
        Metric.cthickening ε (V : Set B) := by
  filter_upwards [ae_forall_tendsto_infDist_davydovSeq hV_symm hv hξ_meas hξ_law] with ω hω ε hε
  exact eventually_smul_sampleConvexHullIcc_subset_cthickening (V.zero_mem_of_symmetric hV_symm)
    tendsto_gaussianHullScale_nat_atTop ⟨1, monotoneOn_gaussianHullScale_nat⟩ hω hε

/-- Almost-sure total boundedness of the normalized sample convex hulls of `davydovSeq v ξ`. -/
theorem ae_totallyBounded_davydovSeq :
    ∀ᵐ ω ∂P, TotallyBounded (Set.range fun n : ℕ ↦
      (gaussianHullScale (n + 2 : ℕ))⁻¹ •
        sampleConvexHullBody (davydovSeq v ξ · ω) (by omega : 1 ≤ n + 2)) :=
  ae_totallyBounded_of_seq hV_symm (fun n ↦ hv (Nat.dyadicBlockIdx n)) hξ_meas hξ_law

end DavydovSeqMomentsAndTails

section SupportAndHausdorffConvergence

private lemma eq_of_forall_sphere_supportFun_eq {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (K₁ K₂ : ConvexBody B)
    (h : ∀ θ : Metric.sphere (0 : StrongDual ℝ B) 1, K₁.supportFun θ.1 = K₂.supportFun θ.1) :
    K₁ = K₂ := by
  rcases subsingleton_or_nontrivial B with hB_sub | hB_nontriv
  · exact ConvexBody.ext ((Subsingleton.eq_univ_of_nonempty K₁.nonempty).trans
      (Subsingleton.eq_univ_of_nonempty K₂.nonempty).symm)
  · rw [ConvexBody.eq_iff_supportFun_eq]; ext f
    by_cases hf0 : f = 0
    · simp [hf0]
    · have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
      let θ := ConvexBody.unitSphereOfNeZero hf0
      have hf_eq : f = ‖f‖ • θ.1 := by
        change f = ‖f‖ • (‖f‖⁻¹ • f); rw [smul_smul, mul_inv_cancel₀ hf_pos.ne', one_smul]
      rw [hf_eq, K₁.supportFun_smul_of_nonneg θ.1 hf_pos.le,
        K₂.supportFun_smul_of_nonneg θ.1 hf_pos.le, h θ]

private lemma tendsto_hausdorff_of_sampleConvexHullBody {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] {V : ConvexBody B} {Y : ℕ → B}
    (hlim : Tendsto (fun m : ℕ ↦
      (gaussianHullScale (m + 2 : ℕ))⁻¹ • sampleConvexHullBody Y (by omega : 1 ≤ m + 2))
      atTop (𝓝 V)) :
    Tendsto (fun n : ℕ ↦
      Metric.hausdorffDist ((gaussianHullScale n)⁻¹ • sampleConvexHull Y n) (V : Set B))
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦
      Metric.hausdorffEDist ((gaussianHullScale n)⁻¹ • sampleConvexHull Y n) (V : Set B))
      atTop (𝓝 0) := by
  have hdist_body := tendsto_iff_dist_tendsto_zero.mp hlim
  have hed_body : Tendsto (fun m : ℕ ↦
      edist ((gaussianHullScale (m + 2 : ℕ))⁻¹ • sampleConvexHullBody Y (by omega : 1 ≤ m + 2)) V)
      atTop (𝓝 0) := by
    have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hdist_body
    rw [ENNReal.ofReal_zero] at hcomp; exact hcomp.congr fun m ↦ (edist_dist _ _).symm
  refine ⟨(hdist_body.comp (tendsto_sub_atTop_nat 2)).congr' ?_,
    (hed_body.comp (tendsto_sub_atTop_nat 2)).congr' ?_⟩ <;>
  · filter_upwards [eventually_ge_atTop 2] with n hn2
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
    dsimp only [Function.comp_apply]
    first
    | rw [Nat.add_sub_cancel, ← ConvexBody.hausdorffDist_coe, ConvexBody.coe_smul,
        coe_sampleConvexHullBody]
    | rw [Nat.add_sub_cancel, ← ConvexBody.hausdorffEDist_coe, ConvexBody.coe_smul,
        coe_sampleConvexHullBody]

variable {B Ω : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma tendsto_supportFun_ae_of_pos_density {V : ConvexBody B}
    (hV_symm : ∀ x ∈ V, -x ∈ V) {v : ℕ → B} (hv : ∀ m : ℕ, v m ∈ V)
    (hv_supp : ∀ xstar : StrongDual ℝ B,
      V.supportFun xstar = sSup (Set.range fun j : ℕ ↦ xstar (v j)))
    {idx : ℕ → ℕ} (hidx : ∀ j : ℕ, ∃ p > 0, Nat.HasAsymptoticDensity {k : ℕ | idx k = j} p)
    {ξ : ℕ → Ω → ℝ} (hξ_meas : ∀ k : ℕ, AEMeasurable (ξ k) P) (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ k : ℕ, P.map (ξ k) = gaussianReal 0 1) (xstar : StrongDual ℝ B) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      ((gaussianHullScale (n + 2 : ℕ))⁻¹ •
        sampleConvexHullBody (fun k ↦ ξ k ω • v (idx k)) (by omega : 1 ≤ n + 2)).supportFun xstar)
      atTop (𝓝 (V.supportFun xstar)) := by
  classical
  have hsupp_nonneg : 0 ≤ V.supportFun xstar := by
    simpa using V.apply_le_supportFun xstar (V.zero_mem_of_symmetric hV_symm)
  have habs_vj : ∀ j : ℕ, |xstar (v j)| ≤ V.supportFun xstar :=
    fun j ↦ ConvexBody.abs_apply_le_supportFun_of_neg_mem hV_symm xstar (hv j)
  let M : Ω → ℕ → ℝ := fun ω n ↦
    ((gaussianHullScale (n + 2 : ℕ))⁻¹ •
      sampleConvexHullBody (fun k ↦ ξ k ω • v (idx k)) (by omega : 1 ≤ n + 2)).supportFun xstar
  have hM_le : ∀ (ω : Ω) (n : ℕ), M ω n ≤ V.supportFun xstar *
      (subseqMax (fun k ↦ |ξ k ω|) Set.univ (n + 2) / gaussianHullScale (n + 2 : ℕ)) := by
    intro ω n
    have hb_pos : 0 < gaussianHullScale (n + 2 : ℕ) := gaussianHullScale_nat_pos (by omega)
    dsimp only [M]
    rw [supportFun_smul_sampleConvexHullBody _ (by omega : 1 ≤ n + 2) (inv_nonneg.mpr hb_pos.le),
      inv_mul_eq_div, mul_div_assoc', div_le_div_iff_of_pos_right hb_pos, Finset.max'_le_iff]
    intro y hy; rcases Finset.mem_image.mp hy with ⟨k, hk_range, rfl⟩; rw [map_smul, smul_eq_mul]
    calc ξ k ω * xstar (v (idx k))
        ≤ |xstar (v (idx k))| * |ξ k ω| := by rw [← abs_mul, mul_comm]; exact le_abs_self _
      _ ≤ V.supportFun xstar * subseqMax (fun j ↦ |ξ j ω|) Set.univ (n + 2) :=
          mul_le_mul (habs_vj (idx k))
            (le_subseqMax (fun j ↦ |ξ j ω|) (Finset.mem_range.mp hk_range) (mem_univ k))
            (abs_nonneg _) hsupp_nonneg
  rcases hsupp_nonneg.eq_or_lt with hsupp_zero | hsupp_pos
  · refine Eventually.of_forall fun ω ↦ tendsto_const_nhds.congr fun n ↦ ?_
    have hb_pos : 0 < gaussianHullScale (n + 2 : ℕ) := gaussianHullScale_nat_pos (by omega)
    have hzero_k : ∀ k : ℕ, xstar (ξ k ω • v (idx k)) = 0 := fun k ↦ by
      simp [map_smul, smul_eq_mul, abs_nonpos_iff.mp ((habs_vj (idx k)).trans hsupp_zero.symm.le)]
    rw [← hsupp_zero]
    change 0 = ((gaussianHullScale (n + 2 : ℕ))⁻¹ •
      sampleConvexHullBody (fun k ↦ ξ k ω • v (idx k)) (by omega : 1 ≤ n + 2)).supportFun xstar
    rw [supportFun_smul_sampleConvexHullBody _ (by omega : 1 ≤ n + 2) (inv_nonneg.mpr hb_pos.le)]
    simp_rw [hzero_k]; symm; rw [mul_eq_zero]; right
    exact le_antisymm
      (Finset.max'_le _ _ _ fun y hy ↦ by rcases Finset.mem_image.mp hy with ⟨_, _, rfl⟩; rfl)
      (Finset.le_max' _ _ (Finset.mem_image_of_mem (fun _ : ℕ ↦ (0 : ℝ))
        (Finset.mem_range.mpr (by omega : 0 < n + 2))))
  · have hblk_ae : ∀ j : ℕ, ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦
        subseqMax (fun k ↦ ξ k ω) {k : ℕ | idx k = j} N / gaussianHullScale N) atTop (𝓝 1) :=
      fun j ↦ let ⟨_, hp, hTj⟩ := hidx j;
        tendsto_subseqMax_div_gaussianHullScale_ae hξ_meas hξ_indep hξ_law hTj hp
    rw [← ae_all_iff] at hblk_ae
    filter_upwards [tendsto_max_abs_div_gaussianHullScale_ae hξ_meas hξ_indep hξ_law,
      hblk_ae] with ω hmax_abs hblk
    rw [Metric.tendsto_atTop]; intro ε hε
    have hhi_lim : Tendsto (fun n : ℕ ↦ V.supportFun xstar *
        (subseqMax (fun k ↦ |ξ k ω|) Set.univ (n + 2) / gaussianHullScale (n + 2 : ℕ)))
        atTop (𝓝 (V.supportFun xstar * 1)) :=
      ((hmax_abs.comp (tendsto_add_atTop_nat 2)).const_mul (V.supportFun xstar)).congr fun _ ↦ rfl
    rw [mul_one] at hhi_lim
    have hev_hi : ∀ᶠ n : ℕ in atTop, M ω n < V.supportFun xstar + ε := by
      filter_upwards [hhi_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε))] with n hn
      exact (hM_le ω n).trans_lt hn
    set δ : ℝ := min (ε / 2) (V.supportFun xstar / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hsupp_pos)
    obtain ⟨_, ⟨j, rfl⟩, hj_gt⟩ := (lt_csSup_iff
      ⟨V.supportFun xstar, by rintro _ ⟨m, rfl⟩; exact V.apply_le_supportFun xstar (hv m)⟩
      (range_nonempty _)).mp (show V.supportFun xstar - δ < sSup (Set.range fun j ↦ xstar (v j)) by
        rw [← hv_supp xstar]; linarith)
    obtain ⟨pj, hpj, hTj⟩ := hidx j
    have hev_ne := (tendsto_add_atTop_nat 2).eventually (hTj.eventually_filter_range_nonempty hpj)
    have hlo_lim : Tendsto (fun n : ℕ ↦ xstar (v j) *
        (subseqMax (fun k ↦ ξ k ω) {k : ℕ | idx k = j} (n + 2) / gaussianHullScale (n + 2 : ℕ)))
        atTop (𝓝 (xstar (v j) * 1)) :=
      (((hblk j).comp (tendsto_add_atTop_nat 2)).const_mul (xstar (v j))).congr fun _ ↦ rfl
    rw [mul_one] at hlo_lim
    have hj_gt_eps : V.supportFun xstar - ε < xstar (v j) := by
      linarith [min_le_left (ε / 2) (V.supportFun xstar / 2)]
    have hev_lo : ∀ᶠ n : ℕ in atTop, V.supportFun xstar - ε < M ω n := by
      filter_upwards [hev_ne, hlo_lim.eventually (Ioi_mem_nhds hj_gt_eps)] with n hne hgt
      refine hgt.trans_le ?_
      have hb_pos : 0 < gaussianHullScale (n + 2 : ℕ) := gaussianHullScale_nat_pos (by omega)
      rw [subseqMax_eq_max' _ hne]
      have hmem_max := Finset.max'_mem
        (((Finset.range (n + 2)).filter (· ∈ {k : ℕ | idx k = j})).image (fun k ↦ ξ k ω))
        (hne.image _)
      rcases Finset.mem_image.mp hmem_max with ⟨k₀, hk₀_filt, hk₀_eq⟩
      rcases Finset.mem_filter.mp hk₀_filt with ⟨hk₀_range, hk₀_idx⟩
      have hk₀_idx' : idx k₀ = j := hk₀_idx
      dsimp only [M]
      rw [supportFun_smul_sampleConvexHullBody _ (by omega : 1 ≤ n + 2) (inv_nonneg.mpr hb_pos.le),
        ← hk₀_eq, mul_div_assoc', inv_mul_eq_div, div_le_div_iff_of_pos_right hb_pos,
        show xstar (v j) * ξ k₀ ω = xstar (ξ k₀ ω • v (idx k₀)) by
          rw [hk₀_idx', map_smul, smul_eq_mul, mul_comm]]
      exact Finset.le_max' _ _
        (Finset.mem_image_of_mem (fun k ↦ xstar (ξ k ω • v (idx k))) hk₀_range)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_lo.and hev_hi)
    refine ⟨N, fun n hn ↦ ?_⟩
    rcases hN n hn with ⟨hlo, hhi⟩; rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Almost-sure pointwise support-function convergence (Eqs. (8)–(9)). -/
theorem tendsto_supportFun_davydovSeq_ae {V : ConvexBody B} (hV_symm : ∀ x ∈ V, -x ∈ V)
    {v : ℕ → B} (hv : ∀ m : ℕ, v m ∈ V)
    (hv_supp : ∀ xstar : StrongDual ℝ B,
      V.supportFun xstar = sSup (Set.range fun j : ℕ ↦ xstar (v j)))
    {ξ : ℕ → Ω → ℝ} (hξ_meas : ∀ k : ℕ, AEMeasurable (ξ k) P) (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ k : ℕ, P.map (ξ k) = gaussianReal 0 1) (xstar : StrongDual ℝ B) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      ((gaussianHullScale (n + 2 : ℕ))⁻¹ •
        sampleConvexHullBody (davydovSeq v ξ · ω) (by omega : 1 ≤ n + 2)).supportFun xstar)
      atTop (𝓝 (V.supportFun xstar)) :=
  tendsto_supportFun_ae_of_pos_density hV_symm hv hv_supp
    (fun j ↦ ⟨Nat.dyadicDensity j, Nat.dyadicDensity_pos j,
      by rw [← Nat.dyadicBlock_def]; exact Nat.hasAsymptoticDensity_dyadicBlock j⟩)
    hξ_meas hξ_indep hξ_law xstar

variable [CompleteSpace B] [SeparableSpace B]

private lemma tendsto_sampleConvexHullBody_ae_of_pos_density {V : ConvexBody B}
    (hV_symm : ∀ x ∈ V, -x ∈ V) {v : ℕ → B} (hv : ∀ m : ℕ, v m ∈ V)
    (hv_supp : ∀ xstar : StrongDual ℝ B,
      V.supportFun xstar = sSup (Set.range fun j : ℕ ↦ xstar (v j)))
    {idx : ℕ → ℕ} (hidx : ∀ j : ℕ, ∃ p > 0, Nat.HasAsymptoticDensity {k : ℕ | idx k = j} p)
    {ξ : ℕ → Ω → ℝ} (hξ_meas : ∀ k : ℕ, AEMeasurable (ξ k) P) (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ k : ℕ, P.map (ξ k) = gaussianReal 0 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (gaussianHullScale (n + 2 : ℕ))⁻¹ •
        sampleConvexHullBody (fun k ↦ ξ k ω • v (idx k)) (by omega : 1 ≤ n + 2)) atTop (𝓝 V) := by
  have hTB := ae_totallyBounded_of_seq hV_symm (fun k ↦ hv (idx k)) hξ_meas hξ_law
  obtain ⟨A, hA_supp, hA_ae⟩ := exists_convexBody_tendsto_ae_of_supportFun_tendsto_ae hTB
    (fun θ ↦ tendsto_supportFun_ae_of_pos_density hV_symm hv hv_supp hidx hξ_meas hξ_indep
      hξ_law θ.1)
  rwa [← eq_of_forall_sphere_supportFun_eq V A hA_supp] at hA_ae

variable {V : ConvexBody B} (hV_symm : ∀ x ∈ V, -x ∈ V) {v : ℕ → B} (hv : ∀ m : ℕ, v m ∈ V)
  (hv_supp : ∀ xstar : StrongDual ℝ B,
    V.supportFun xstar = sSup (Set.range fun j : ℕ ↦ xstar (v j)))
  {ξ : ℕ → Ω → ℝ} (hξ_meas : ∀ k : ℕ, AEMeasurable (ξ k) P) (hξ_indep : iIndepFun ξ P)
  (hξ_law : ∀ k : ℕ, P.map (ξ k) = gaussianReal 0 1)

include hV_symm hv hv_supp hξ_meas hξ_indep hξ_law

private lemma tendsto_sampleConvexHullIcc_both_davydovSeq_ae :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ Metric.hausdorffDist
        ((gaussianHullScale n)⁻¹ • sampleConvexHullIcc (davydovSeq v ξ · ω) n) (V : Set B))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ Metric.hausdorffEDist
        ((gaussianHullScale n)⁻¹ • sampleConvexHullIcc (davydovSeq v ξ · ω) n) (V : Set B))
        atTop (𝓝 0) := by
  have hidx_shift : ∀ j : ℕ,
      ∃ p > 0, Nat.HasAsymptoticDensity {k : ℕ | Nat.dyadicBlockIdx (k + 1) = j} p := fun j ↦ by
    have hset : {k : ℕ | Nat.dyadicBlockIdx (k + 1) = j} = (· + 1) ⁻¹' Nat.dyadicBlock j := by
      ext k; simp [Nat.mem_dyadicBlock_iff]
    exact ⟨Nat.dyadicDensity j, Nat.dyadicDensity_pos j,
      hset ▸ (Nat.hasAsymptoticDensity_dyadicBlock j).preimage_succ⟩
  filter_upwards [tendsto_sampleConvexHullBody_ae_of_pos_density hV_symm hv hv_supp hidx_shift
    (fun k ↦ hξ_meas (k + 1)) (hξ_indep.precomp (add_left_injective 1))
    (fun k ↦ hξ_law (k + 1))] with ω hω
  obtain ⟨hd, hed⟩ := tendsto_hausdorff_of_sampleConvexHullBody hω
  exact ⟨hd.congr fun n ↦ by rw [sampleConvexHullIcc_eq_sampleConvexHull_succ]; rfl,
    hed.congr fun n ↦ by rw [sampleConvexHullIcc_eq_sampleConvexHull_succ]; rfl⟩

/-- Almost-sure convergence in `ConvexBody B` of normalized sample convex hulls of `davydovSeq`. -/
theorem tendsto_sampleConvexHullBody_davydovSeq_ae :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (gaussianHullScale (n + 2 : ℕ))⁻¹ •
        sampleConvexHullBody (davydovSeq v ξ · ω) (by omega : 1 ≤ n + 2)) atTop (𝓝 V) :=
  tendsto_sampleConvexHullBody_ae_of_pos_density hV_symm hv hv_supp
    (fun j ↦ ⟨Nat.dyadicDensity j, Nat.dyadicDensity_pos j,
      by rw [← Nat.dyadicBlock_def]; exact Nat.hasAsymptoticDensity_dyadicBlock j⟩)
    hξ_meas hξ_indep hξ_law

/-- Almost-sure Hausdorff-distance convergence (0-indexed) for `davydovSeq v ξ`. -/
theorem tendsto_hausdorffDist_sampleConvexHull_davydovSeq_ae :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Metric.hausdorffDist
      ((gaussianHullScale n)⁻¹ • sampleConvexHull (davydovSeq v ξ · ω) n) (V : Set B))
      atTop (𝓝 0) := by
  filter_upwards [tendsto_sampleConvexHullBody_davydovSeq_ae hV_symm hv hv_supp
    hξ_meas hξ_indep hξ_law] with ω hω using (tendsto_hausdorff_of_sampleConvexHullBody hω).1

/-- Almost-sure extended Hausdorff-distance convergence (0-indexed) for `davydovSeq v ξ`. -/
theorem tendsto_hausdorffEDist_sampleConvexHull_davydovSeq_ae :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Metric.hausdorffEDist
      ((gaussianHullScale n)⁻¹ • sampleConvexHull (davydovSeq v ξ · ω) n) (V : Set B))
      atTop (𝓝 0) := by
  filter_upwards [tendsto_sampleConvexHullBody_davydovSeq_ae hV_symm hv hv_supp
    hξ_meas hξ_indep hξ_law] with ω hω using (tendsto_hausdorff_of_sampleConvexHullBody hω).2

/-- Almost-sure 1-indexed Hausdorff-distance convergence for `sampleConvexHullIcc`. -/
theorem tendsto_hausdorffDist_sampleConvexHullIcc_davydovSeq_ae :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Metric.hausdorffDist
      ((gaussianHullScale n)⁻¹ • sampleConvexHullIcc (davydovSeq v ξ · ω) n) (V : Set B))
      atTop (𝓝 0) := by
  filter_upwards [tendsto_sampleConvexHullIcc_both_davydovSeq_ae hV_symm hv hv_supp
    hξ_meas hξ_indep hξ_law] with ω hω using hω.1

/-- Almost-sure extended Hausdorff-distance convergence (1-indexed) for `davydovSeq v ξ`. -/
theorem tendsto_hausdorffEDist_sampleConvexHullIcc_davydovSeq_ae :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Metric.hausdorffEDist
      ((gaussianHullScale n)⁻¹ • sampleConvexHullIcc (davydovSeq v ξ · ω) n) (V : Set B))
      atTop (𝓝 0) := by
  filter_upwards [tendsto_sampleConvexHullIcc_both_davydovSeq_ae hV_symm hv hv_supp
    hξ_meas hξ_indep hξ_law] with ω hω using hω.2

end SupportAndHausdorffConvergence

/-! ### 3. Unconditional Banach-Space Realization of Centrally Symmetric Convex Bodies -/

section MainTheorem

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [SeparableSpace B] [MeasurableSpace B] [BorelSpace B]

/-- **Gaussian convex-hull realization over an arbitrary i.i.d. standard Gaussian space**: for any
centrally symmetric `V : ConvexBody B` and i.i.d. standard Gaussians `ξ` on `(Ω, P)`, there exists
an independent centered Gaussian sequence `X : ℕ → Ω → B` in `L²` with uniformly bounded second
moments whose normalized sample convex hulls converge almost surely to `V`. -/
theorem exists_indep_gaussian_tendsto_sampleConvexHull_of_iid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (hξ_meas : ∀ k : ℕ, AEMeasurable (ξ k) P) (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ k : ℕ, P.map (ξ k) = gaussianReal 0 1)
    {V : ConvexBody B} (hV_symm : ∀ x ∈ V, -x ∈ V) :
    ∃ X : ℕ → Ω → B, iIndepFun X P ∧ (∀ k : ℕ, HasGaussianLaw (X k) P) ∧
      (∀ k : ℕ, MemLp (X k) 2 P) ∧ (∀ k : ℕ, ∫ ω, X k ω ∂P = 0) ∧
      BddAbove (Set.range fun n : ℕ ↦ ∫ ω, ‖X n ω‖ ^ 2 ∂P) ∧
      (∃ M : ℝ, ∀ n : ℕ, ∫ ω, ‖X n ω‖ ^ 2 ∂P ≤ M) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (gaussianHullScale (n + 2 : ℕ))⁻¹ •
        sampleConvexHullBody (X · ω) (by omega : 1 ≤ n + 2)) atTop (𝓝 V)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Metric.hausdorffDist
        ((gaussianHullScale n)⁻¹ • sampleConvexHull (X · ω) n) (V : Set B)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Metric.hausdorffDist
        ((gaussianHullScale n)⁻¹ • sampleConvexHullIcc (X · ω) n) (V : Set B)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Metric.hausdorffEDist
        ((gaussianHullScale n)⁻¹ • sampleConvexHullIcc (X · ω) n) (V : Set B)) atTop (𝓝 0)) := by
  obtain ⟨v, hv_mem, hv_supp⟩ := ConvexBody.exists_seq_mem_and_supportFun_eq_sSup hV_symm
  exact ⟨davydovSeq v ξ, iIndepFun_davydovSeq v hξ_indep,
    fun k ↦ hasGaussianLaw_davydovSeq v (hξ_meas k) (hξ_law k),
    fun k ↦ memLp_two_davydovSeq v (hξ_meas k) (hξ_law k),
    fun k ↦ integral_davydovSeq_eq_zero v (hξ_meas k) (hξ_law k),
    bddAbove_range_integral_norm_sq_davydovSeq hv_mem hξ_meas hξ_law,
    exists_forall_integral_norm_sq_davydovSeq_le hv_mem hξ_meas hξ_law,
    tendsto_sampleConvexHullBody_davydovSeq_ae hV_symm hv_mem hv_supp hξ_meas hξ_indep hξ_law,
    tendsto_hausdorffDist_sampleConvexHull_davydovSeq_ae hV_symm hv_mem hv_supp
      hξ_meas hξ_indep hξ_law,
    tendsto_hausdorffDist_sampleConvexHullIcc_davydovSeq_ae hV_symm hv_mem hv_supp
      hξ_meas hξ_indep hξ_law,
    tendsto_hausdorffEDist_sampleConvexHullIcc_davydovSeq_ae hV_symm hv_mem hv_supp
      hξ_meas hξ_indep hξ_law⟩

/-- **Davydov's Gaussian convex-hull theorem (`ConvexBody` form)**: for *every* centrally
symmetric `V : ConvexBody B` in a separable real Banach space `B`, there exists on
`(ℕ → ℝ, stdGaussianSeqMeasure)` a sequence `X` of mutually independent centered Gaussian random
vectors with uniformly bounded second moments whose normalized closed convex hulls converge almost
surely in Hausdorff distance to `V`. -/
theorem exists_indep_gaussian_tendsto_sampleConvexHullIcc
    {V : ConvexBody B} (hV_symm : ∀ x ∈ V, -x ∈ V) :
    ∃ X : ℕ → (ℕ → ℝ) → B, iIndepFun X stdGaussianSeqMeasure ∧
      (∀ k : ℕ, HasGaussianLaw (X k) stdGaussianSeqMeasure) ∧
      (∀ k : ℕ, MemLp (X k) 2 stdGaussianSeqMeasure) ∧
      (∀ k : ℕ, ∫ ω, X k ω ∂stdGaussianSeqMeasure = 0) ∧
      BddAbove (Set.range fun n : ℕ ↦ ∫ ω, ‖X n ω‖ ^ 2 ∂stdGaussianSeqMeasure) ∧
      (∃ M : ℝ, ∀ n : ℕ, ∫ ω, ‖X n ω‖ ^ 2 ∂stdGaussianSeqMeasure ≤ M) ∧
      (∀ᵐ ω ∂stdGaussianSeqMeasure, Tendsto (fun n : ℕ ↦ (gaussianHullScale (n + 2 : ℕ))⁻¹ •
        sampleConvexHullBody (X · ω) (by omega : 1 ≤ n + 2)) atTop (𝓝 V)) ∧
      (∀ᵐ ω ∂stdGaussianSeqMeasure, Tendsto (fun n : ℕ ↦ Metric.hausdorffDist
        ((gaussianHullScale n)⁻¹ • sampleConvexHullIcc (X · ω) n) (V : Set B)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂stdGaussianSeqMeasure, Tendsto (fun n : ℕ ↦ Metric.hausdorffEDist
        ((gaussianHullScale n)⁻¹ • sampleConvexHullIcc (X · ω) n) (V : Set B)) atTop (𝓝 0)) := by
  obtain ⟨X, hind, hgauss, hlp, hmean, hbdd, hM, hbody, -, hd, hed⟩ :=
    exists_indep_gaussian_tendsto_sampleConvexHull_of_iid
      (P := stdGaussianSeqMeasure) (ξ := fun k (ω : ℕ → ℝ) ↦ ω k)
      (fun k ↦ (measurable_pi_apply k).aemeasurable)
      iIndepFun_eval_stdGaussianSeqMeasure map_eval_stdGaussianSeqMeasure hV_symm
  exact ⟨X, hind, hgauss, hlp, hmean, hbdd, hM, hbody, hd, hed⟩

/-- **Davydov's Gaussian convex-hull theorem (`Set B` form)**: for any nonempty convex compact
centrally symmetric `V ⊆ B` in a separable real Banach space `B`, there exists on
`(ℕ → ℝ, stdGaussianSeqMeasure)` a sequence `X` of mutually independent centered Gaussian random
vectors with `sup_n 𝔼[‖X_n‖²] < ∞` whose normalized closed convex hulls converge almost surely in
Hausdorff distance to `V`. -/
theorem exists_indep_gaussian_tendsto_sampleConvexHullIcc_of_symm
    {V : Set B} (hV_ne : V.Nonempty) (hV_conv : Convex ℝ V) (hV_cpt : IsCompact V)
    (hV_symm : ∀ x ∈ V, -x ∈ V) :
    ∃ X : ℕ → (ℕ → ℝ) → B, iIndepFun X stdGaussianSeqMeasure ∧
      (∀ k : ℕ, HasGaussianLaw (X k) stdGaussianSeqMeasure) ∧
      (∀ k : ℕ, MemLp (X k) 2 stdGaussianSeqMeasure) ∧
      (∀ k : ℕ, ∫ ω, X k ω ∂stdGaussianSeqMeasure = 0) ∧
      BddAbove (Set.range fun n : ℕ ↦ ∫ ω, ‖X n ω‖ ^ 2 ∂stdGaussianSeqMeasure) ∧
      (∃ M : ℝ, ∀ n : ℕ, ∫ ω, ‖X n ω‖ ^ 2 ∂stdGaussianSeqMeasure ≤ M) ∧
      (∀ᵐ ω ∂stdGaussianSeqMeasure, Tendsto (fun n : ℕ ↦ Metric.hausdorffDist
        ((gaussianHullScale n)⁻¹ • sampleConvexHullIcc (X · ω) n) V) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂stdGaussianSeqMeasure, Tendsto (fun n : ℕ ↦ Metric.hausdorffEDist
        ((gaussianHullScale n)⁻¹ • sampleConvexHullIcc (X · ω) n) V) atTop (𝓝 0)) := by
  obtain ⟨X, hind, hgauss, hlp, hmean, hbdd, hM, -, hd, hed⟩ :=
    exists_indep_gaussian_tendsto_sampleConvexHullIcc (V := ⟨V, hV_conv, hV_cpt, hV_ne⟩) hV_symm
  exact ⟨X, hind, hgauss, hlp, hmean, hbdd, hM, hd, hed⟩

end MainTheorem

end ProbabilityTheory

/-! ### 4. Infinite-Dimensional Non-Vacuity Witness: The Hilbert Cube in `ℓ²(ℕ, ℝ)` -/

namespace ConvexBody

section HilbertCube

private lemma memℓp_two_dyadic_coord (u : ℕ → Icc (-1 : ℝ) 1) :
    Memℓp (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * (u k).1) 2 := by
  refine Memℓp.of_norm_le_geometric (C := 1 / 2) (r := 1 / 2)
    (by norm_num) (by norm_num) (fun k ↦ ?_) (by norm_num)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity), pow_succ']
  nlinarith [abs_le.mpr (u k).2, pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]

private noncomputable def hilbertCubeParam (u : ℕ → Icc (-1 : ℝ) 1) : ℓ^2(ℕ, ℝ) :=
  ⟨fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * (u k).1, memℓp_two_dyadic_coord u⟩

private lemma continuous_hilbertCubeParam : Continuous hilbertCubeParam := by
  let Φ : ℕ → (ℕ → Icc (-1 : ℝ) 1) → ℓ^2(ℕ, ℝ) := fun N u ↦
    ∑ k ∈ Finset.range N,
      ((1 / 2 : ℝ) ^ (k + 1) * (u k).1) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)
  have hΦ_cont : ∀ N : ℕ, Continuous (Φ N) := fun N ↦ by dsimp only [Φ]; fun_prop
  have htail : ∀ (N : ℕ) (u : ℕ → Icc (-1 : ℝ) 1),
      dist (Φ N u) (hilbertCubeParam u) ≤ (2 / 3 : ℝ) ^ N * (1 - 3 / 4 : ℝ)⁻¹ := by
    intro N u; rw [dist_eq_norm]
    refine lp.norm_le_of_norm_le_geometric (by norm_num) (by norm_num) fun k ↦ ?_
    have hΦ_apply : (Φ N u) k = if k < N then (1 / 2 : ℝ) ^ (k + 1) * (u k).1 else 0 := by
      dsimp only [Φ]; rw [lp.coeFn_sum, Finset.sum_apply]
      simp_rw [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single, Pi.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      simp only [Finset.sum_ite_eq, Finset.mem_range]
    change ‖(Φ N u) k - (hilbertCubeParam u) k‖ ≤ (2 / 3 : ℝ) ^ N * (3 / 4 : ℝ) ^ k
    rw [hΦ_apply]
    change ‖(if k < N then (1 / 2 : ℝ) ^ (k + 1) * (u k).1 else 0) -
      (1 / 2 : ℝ) ^ (k + 1) * (u k).1‖ ≤ (2 / 3 : ℝ) ^ N * (3 / 4 : ℝ) ^ k
    split_ifs with hk
    · rw [sub_self, norm_zero]; positivity
    · rw [zero_sub, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      have h1 : (1 / 2 : ℝ) ^ (k + 1) * |(u k).1| ≤ (1 / 2 : ℝ) ^ k := by
        rw [pow_succ']; nlinarith [abs_le.mpr (u k).2, pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]
      have h2 : (1 / 2 : ℝ) ^ k = (2 / 3 : ℝ) ^ k * (3 / 4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      have h3 : (2 / 3 : ℝ) ^ k ≤ (2 / 3 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (not_lt.mp hk)
      exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_right h3 (by positivity)))
  have hunif : TendstoUniformly Φ hilbertCubeParam atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    have hpow : Tendsto (fun N : ℕ ↦ (2 / 3 : ℝ) ^ N * (1 - 3 / 4 : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const
        (1 - 3 / 4 : ℝ)⁻¹
    filter_upwards [hpow.eventually (Iio_mem_nhds hε)] with N hN u
    rw [dist_comm]; exact (htail N u).trans_lt hN
  exact hunif.continuous (Eventually.of_forall hΦ_cont).frequently

private lemma hilbertCube_props :
    Convex ℝ {x : ℓ^2(ℕ, ℝ) | ∀ k : ℕ, |x k| ≤ (1 / 2 : ℝ) ^ (k + 1)} ∧
      IsCompact {x : ℓ^2(ℕ, ℝ) | ∀ k : ℕ, |x k| ≤ (1 / 2 : ℝ) ^ (k + 1)} ∧
      {x : ℓ^2(ℕ, ℝ) | ∀ k : ℕ, |x k| ≤ (1 / 2 : ℝ) ^ (k + 1)}.Nonempty := by
  refine ⟨?_, ?_, ⟨0, fun k ↦ by simp⟩⟩
  · intro x hx y hy a b ha hb hab k
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |a * x k + b * y k|
        ≤ a * |x k| + b * |y k| := by
          simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x k) (b * y k)
      _ ≤ a * (1 / 2 : ℝ) ^ (k + 1) + b * (1 / 2 : ℝ) ^ (k + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left (hx k) ha) (mul_le_mul_of_nonneg_left (hy k) hb)
      _ = (1 / 2 : ℝ) ^ (k + 1) := by linear_combination (1 / 2 : ℝ) ^ (k + 1) * hab
  · have : CompactSpace (Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
    have hrange : Set.range hilbertCubeParam =
        {x : ℓ^2(ℕ, ℝ) | ∀ k : ℕ, |x k| ≤ (1 / 2 : ℝ) ^ (k + 1)} := by
      ext x; simp only [mem_range, mem_ofPred_eq]
      refine ⟨fun ⟨u, hu⟩ k ↦ ?_, fun hx ↦ ?_⟩
      · subst hu; change |(1 / 2 : ℝ) ^ (k + 1) * (u k).1| ≤ (1 / 2 : ℝ) ^ (k + 1)
        rw [abs_mul, abs_of_pos (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (abs_le.mpr (u k).2)
      · refine ⟨fun k ↦ ⟨(2 : ℝ) ^ (k + 1) * x k, ?_⟩, ?_⟩
        · have hk := abs_le.mp (hx k)
          have hpow : (2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
          exact ⟨by nlinarith, by nlinarith⟩
        · ext k; change (1 / 2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (k + 1) * x k) = x k
          rw [← mul_assoc, ← mul_pow]; norm_num
    rw [← hrange]; exact isCompact_range continuous_hilbertCubeParam

/-- The infinite-dimensional Hilbert cube `{x ∈ ℓ²(ℕ, ℝ) | ∀ k, |x_k| ≤ 2^{-(k + 1)}}` packaged
as a `ConvexBody ℓ^2(ℕ, ℝ)`. -/
noncomputable def hilbertCube : ConvexBody ℓ^2(ℕ, ℝ) where
  carrier := {x : ℓ^2(ℕ, ℝ) | ∀ k : ℕ, |x k| ≤ (1 / 2 : ℝ) ^ (k + 1)}
  convex' := hilbertCube_props.1
  isCompact' := hilbertCube_props.2.1
  nonempty' := hilbertCube_props.2.2

@[simp, grind =]
theorem coe_hilbertCube :
    (hilbertCube : Set ℓ^2(ℕ, ℝ)) = {x : ℓ^2(ℕ, ℝ) | ∀ k : ℕ, |x k| ≤ (1 / 2 : ℝ) ^ (k + 1)} :=
  (rfl)

@[simp, grind =]
theorem mem_hilbertCube {x : ℓ^2(ℕ, ℝ)} :
    x ∈ hilbertCube ↔ ∀ k : ℕ, |x k| ≤ (1 / 2 : ℝ) ^ (k + 1) := Iff.rfl

/-- `ConvexBody.hilbertCube` is centrally symmetric. -/
theorem neg_mem_hilbertCube : ∀ x ∈ hilbertCube, -x ∈ hilbertCube := by
  intro x hx k; simpa using hx k

/-- Every scaled basis vector `2^{-(k + 1)} e_k` belongs to `ConvexBody.hilbertCube`, witnessing
that `hilbertCube` is not contained in any finite-dimensional subspace of `ℓ²(ℕ, ℝ)`. -/
theorem scaled_single_mem_hilbertCube (k : ℕ) :
    (1 / 2 : ℝ) ^ (k + 1) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ) ∈ hilbertCube := by
  intro j; rw [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single, Pi.single_apply, smul_eq_mul]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk]

/-- `ConvexBody.hilbertCube` has empty interior in `ℓ²(ℕ, ℝ)`. -/
theorem interior_hilbertCube_eq_empty :
    interior (hilbertCube : Set ℓ^2(ℕ, ℝ)) = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro x hx
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.nhds_basis_ball.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hpow : Tendsto (fun k : ℕ ↦ 2 * (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 (2 * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)).const_mul 2
  rw [mul_zero] at hpow
  obtain ⟨k, hk_lt⟩ := (hpow.eventually (Iio_mem_nhds (half_pos hr_pos))).exists
  have hk_bound : 2 * (1 / 2 : ℝ) ^ (k + 1) < r / 2 := hk_lt
  set y : ℓ^2(ℕ, ℝ) := x + (r / 2) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)
  have hy_ball : y ∈ Metric.ball x r := by
    rw [mem_ball, dist_eq_norm, show y - x = (r / 2) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 k 1 from
      add_sub_cancel_left _ _, norm_smul, Real.norm_of_nonneg (by positivity),
      lp.norm_single (by simp), norm_one, mul_one]; linarith
  have hx_mem : |x k| ≤ (1 / 2 : ℝ) ^ (k + 1) := (interior_subset hx) k
  have hy_mem : |y k| ≤ (1 / 2 : ℝ) ^ (k + 1) := (hr_sub hy_ball) k
  have hyk : y k = x k + r / 2 := by
    change (x + (r / 2) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)) k = x k + r / 2
    rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single,
      Pi.single_eq_same, smul_eq_mul, mul_one]
  rw [hyk] at hy_mem
  have hsub_eq : (x k + r / 2) - x k = r / 2 := by ring
  have htri : r / 2 ≤ |x k + r / 2| + |x k| := by
    calc r / 2 = |r / 2| := (abs_of_pos (half_pos hr_pos)).symm
      _ = |(x k + r / 2) - x k| := by rw [hsub_eq]
      _ ≤ |x k + r / 2| + |x k| := abs_sub _ _
  linarith

end HilbertCube

end ConvexBody

namespace ProbabilityTheory

/-- **Infinite-dimensional non-vacuity realization on `ℓ²(ℕ, ℝ)`**: equipping `ℓ²(ℕ, ℝ)` with its
Borel σ-algebra, there exists on `(ℕ → ℝ, stdGaussianSeqMeasure)` a sequence `X` of mutually
independent centered Gaussian random vectors in `ℓ²(ℕ, ℝ)` with uniformly bounded second moments
whose normalized closed convex hulls `(gaussianHullScale n)⁻¹ • sampleConvexHullIcc (X · ω) n`
converge almost surely in Hausdorff distance to `ConvexBody.hilbertCube`. -/
theorem exists_indep_gaussian_tendsto_hilbertCube :
    let _ : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
    have : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
    ∃ X : ℕ → (ℕ → ℝ) → ℓ^2(ℕ, ℝ), iIndepFun X stdGaussianSeqMeasure ∧
      (∀ k : ℕ, HasGaussianLaw (X k) stdGaussianSeqMeasure) ∧
      (∀ k : ℕ, MemLp (X k) 2 stdGaussianSeqMeasure) ∧
      (∀ k : ℕ, ∫ ω, X k ω ∂stdGaussianSeqMeasure = 0) ∧
      (∃ M : ℝ, ∀ n : ℕ, ∫ ω, ‖X n ω‖ ^ 2 ∂stdGaussianSeqMeasure ≤ M) ∧
      (∀ᵐ ω ∂stdGaussianSeqMeasure, Tendsto (fun n : ℕ ↦ Metric.hausdorffDist
        ((gaussianHullScale n)⁻¹ • sampleConvexHullIcc (X · ω) n)
        (ConvexBody.hilbertCube : Set ℓ^2(ℕ, ℝ))) atTop (𝓝 0)) := by
  let _ : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
  have : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
  have : SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
  obtain ⟨X, hind, hgauss, hlp, hmean, -, hM, -, hd, -⟩ :=
    exists_indep_gaussian_tendsto_sampleConvexHullIcc ConvexBody.neg_mem_hilbertCube
  exact ⟨X, hind, hgauss, hlp, hmean, hM, hd⟩

end ProbabilityTheory

end Papers.«arxiv_2604_09092»

end
