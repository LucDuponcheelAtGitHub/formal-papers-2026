module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao He, Xiaojuan Zhang, Francois Chin
   Po Shin, "A Unified Dual Framework for Sparse-Array Near-Field Beam Focusing With Spatial
   Interference Suppression", arXiv:2607.10764 (v1), https://arxiv.org/abs/2607.10764v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2607_10764.MeanSIRBound

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Nominal 1D Near-Collinear Geometry and Proposition 5 Sharpness Counterexamples

Formalizes the nominal 1D near-collinear geometry, interval-integral ground covariance
representation, and genuine 3D spherical-wave counterexamples to unqualified fixed-wavenumber or
target-altitude asymptotics in Section III-E of
`arXiv:2607.10764v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_10764.collinearElemPos`, `Papers.arxiv_2607_10764.groundLinePt`,
  `Papers.arxiv_2607_10764.nadirTargetPt`, `Papers.arxiv_2607_10764.nearCollinearEps`,
  `Papers.arxiv_2607_10764.groundLineRegion`, `Papers.arxiv_2607_10764.groundLineMeasure`,
  `Papers.arxiv_2607_10764.spatialCovarianceMatrix_groundLine_apply`.
- `Papers.arxiv_2607_10764.counterexampleElemX`,
  `Papers.arxiv_2607_10764.prop5_nearCollinear_counterexample`,
  `Papers.arxiv_2607_10764.prop5_targetAltitude_linear_drift`.

## Source correspondence

Anchored to `_used_paper_TWC_FULL.tex`:
- Section III-E, Proposition 5 (lines 1870–1953): `collinearElemPos`, `groundLinePt`,
  `nadirTargetPt`, `nearCollinearEps`, `groundLineRegion`, `groundLineMeasure`,
  `spatialCovarianceMatrix_groundLine_apply`, `prop5_nearCollinear_counterexample`,
  `prop5_targetAltitude_linear_drift`.

## Formalization Notes

In Proposition 5 (lines 1892–1953 of `arXiv:2607.10764v1`):
1. At fixed finite $k, h_s > 0$, scaling $(D, L, h_t) = (s h_s, s h_s, s h_s / 2)$ as $s \to 0^+$
   satisfies $\varepsilon = s \to 0^+$ while $h_s^2 \mathrm{Re}([R_g(s)]_{0,1}) \to 1$ and
   $\rho^\star(s) \to 1 \neq 2$ for $M = 2$ (`prop5_nearCollinear_counterexample`).
2. Because $r_m(q^\star)^2 = x_m^2 + (h_s - h_t)^2$, the target norm carries the vertical standoff
   factor $(1 - h_t / h_s)^{-2} = 1 + 2 h_t / h_s + \mathcal{O}((h_t / h_s)^2)$, yielding
   $\rho^\star(s) \ge 1 + 2 s$ and $\rho^\star(s) - 1 \notin \mathcal{O}(s^2)$ for $M = 1$ when
   $(D, L, h_t) = (0, s h_s, s h_s)$ (`prop5_targetAltitude_linear_drift`).
-/

public section

namespace Papers.arxiv_2607_10764

open Asymptotics Filter MeasureTheory Matrix Set
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.L2Operator Topology
open scoped intervalIntegral
/-! ### 1. Nominal 1D Near-Collinear Geometry and Interval-Integral Representation -/

/-- Collinear array element positions $p_m = (x_m, 0, h_s) \in \mathbb{R}^3$ at altitude $h_s$. -/
noncomputable def collinearElemPos {M : ℕ} (x_elem : Fin M → ℝ) (h_s : ℝ) :
    Fin M → EuclideanSpace ℝ (Fin 3) :=
  fun m ↦ WithLp.toLp 2 ![x_elem m, 0, h_s]
theorem collinearElemPos_def {M : ℕ} (x_elem : Fin M → ℝ) (h_s : ℝ) :
    collinearElemPos x_elem h_s = fun m ↦ WithLp.toLp 2 ![x_elem m, 0, h_s] := by rfl
@[simp, grind =]
theorem collinearElemPos_apply {M : ℕ} (x_elem : Fin M → ℝ) (h_s : ℝ) (m : Fin M) :
    collinearElemPos x_elem h_s m = WithLp.toLp 2 ![x_elem m, 0, h_s] := by rfl

/-- Ground-line point $q(x) = (x, 0, 0) \in \mathbb{R}^3$ along the terrestrial $x$-axis. -/
noncomputable def groundLinePt (x : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x, 0, 0]
theorem groundLinePt_def (x : ℝ) : groundLinePt x = WithLp.toLp 2 ![x, 0, 0] := by rfl

/-- Sub-nadir target point $q^\star = (0, 0, h_t) \in \mathbb{R}^3$ at altitude $h_t$. -/
noncomputable def nadirTargetPt (h_t : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, h_t]
theorem nadirTargetPt_def (h_t : ℝ) : nadirTargetPt h_t = WithLp.toLp 2 ![0, 0, h_t] := by rfl

/-- Dimensionless near-collinear small parameter $\varepsilon = \max\{D / h_s, L / h_s, h_t /
h_s\}$. -/
noncomputable def nearCollinearEps (D L h_t h_s : ℝ) : ℝ :=
  max (max (D / h_s) (L / h_s)) (h_t / h_s)
theorem nearCollinearEps_def (D L h_t h_s : ℝ) :
    nearCollinearEps D L h_t h_s = max (max (D / h_s) (L / h_s)) (h_t / h_s) := by rfl

/-- Componentwise upper bounds $D / h_s, L / h_s, h_t / h_s \le \mathrm{nearCollinearEps}$. -/
theorem div_le_nearCollinearEps (D L h_t h_s : ℝ) :
    D / h_s ≤ nearCollinearEps D L h_t h_s ∧ L / h_s ≤ nearCollinearEps D L h_t h_s ∧
      h_t / h_s ≤ nearCollinearEps D L h_t h_s :=
  ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
    le_max_right _ _⟩

/-- Ground protection segment $\mathcal{G} = \{(x, 0, 0) \mid x \in [-L, L]\}$. -/
noncomputable def groundLineRegion (L : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  groundLinePt '' Icc (-L) L
theorem groundLineRegion_def (L : ℝ) : groundLineRegion L = groundLinePt '' Icc (-L) L := by rfl

/-- Pushforward 1D Lebesgue reference measure on `groundLineRegion L`. -/
noncomputable def groundLineMeasure (L : ℝ) : Measure (EuclideanSpace ℝ (Fin 3)) :=
  Measure.map groundLinePt (volume.restrict (Icc (-L) L))
theorem groundLineMeasure_def (L : ℝ) :
    groundLineMeasure L = Measure.map groundLinePt (volume.restrict (Icc (-L) L)) := by rfl

private theorem norm_toLp_fin3 (x y z : ℝ) :
    ‖(WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))‖ =
      Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

/-- Exact range $r_m(q(x)) = \sqrt{(x - x_m)^2 + h_s^2}$ from element $m$ to `groundLinePt x`. -/
theorem elemRange_collinear_ground {M : ℕ} (x_elem : Fin M → ℝ) (h_s x : ℝ) (m : Fin M) :
    elemRange (collinearElemPos x_elem h_s) (groundLinePt x) m =
      Real.sqrt ((x - x_elem m) ^ 2 + h_s ^ 2) := by
  have hsub : groundLinePt x - collinearElemPos x_elem h_s m =
      WithLp.toLp 2 ![x - x_elem m, 0, -h_s] := by
    ext i; fin_cases i <;> simp [groundLinePt_def, collinearElemPos_apply]
  rw [elemRange_apply, hsub, norm_toLp_fin3]; congr 1; ring

/-- Exact range $r_m(q^\star) = \sqrt{x_m^2 + (h_t - h_s)^2}$ to `nadirTargetPt h_t`. -/
theorem elemRange_collinear_target {M : ℕ} (x_elem : Fin M → ℝ) (h_s h_t : ℝ) (m : Fin M) :
    elemRange (collinearElemPos x_elem h_s) (nadirTargetPt h_t) m =
      Real.sqrt (x_elem m ^ 2 + (h_t - h_s) ^ 2) := by
  have hsub : nadirTargetPt h_t - collinearElemPos x_elem h_s m =
      WithLp.toLp 2 ![-x_elem m, 0, h_t - h_s] := by
    ext i; fin_cases i <;> simp [nadirTargetPt_def, collinearElemPos_apply]
  rw [elemRange_apply, hsub, norm_toLp_fin3]; congr 1; ring

/-- `groundLinePt` is an isometric embedding $\mathbb{R} \hookrightarrow \mathbb{R}^3$. -/
theorem isometry_groundLinePt : Isometry groundLinePt := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  have hsub : groundLinePt x - groundLinePt y = WithLp.toLp 2 ![x - y, 0, 0] := by
    ext i; fin_cases i <;> simp [groundLinePt_def]
  rw [dist_eq_norm, Real.dist_eq, hsub, norm_toLp_fin3]
  simpa [add_zero] using Real.sqrt_sq_eq_abs (x - y)

/-- `groundLineRegion L` is compact for every $L \in \mathbb{R}$. -/
theorem isCompact_groundLineRegion (L : ℝ) : IsCompact (groundLineRegion L) :=
  isCompact_Icc.image isometry_groundLinePt.continuous

/-- `groundLineRegion L` is Borel measurable for every $L \in \mathbb{R}$. -/
theorem measurableSet_groundLineRegion (L : ℝ) : MeasurableSet (groundLineRegion L) :=
  (isCompact_groundLineRegion L).measurableSet

/-- For $L \ge 0$, `(groundLineMeasure L).real (groundLineRegion L) = 2 * L`. -/
theorem groundLineMeasure_real_groundLineRegion {L : ℝ} (hL : 0 ≤ L) :
    (groundLineMeasure L).real (groundLineRegion L) = 2 * L := by
  rw [Measure.real, groundLineMeasure_def, Measure.map_apply
    isometry_groundLinePt.continuous.measurable (measurableSet_groundLineRegion L),
    groundLineRegion_def, isometry_groundLinePt.injective.preimage_image,
    Measure.restrict_apply_self, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  ring

/-- Every open set $U \subset \mathbb{R}^3$ meeting `groundLineRegion L` ($L > 0$) has positive
`groundLineMeasure L`. -/
theorem groundLineMeasure_open_inter_ne_zero {L : ℝ} (hL : 0 < L)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hne : (U ∩ groundLineRegion L).Nonempty) :
    groundLineMeasure L (U ∩ groundLineRegion L) ≠ 0 := by
  obtain ⟨_, hqU, x₀, hx₀, rfl⟩ := hne
  have hV_open : IsOpen (groundLinePt ⁻¹' U) := hU.preimage isometry_groundLinePt.continuous
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV_open x₀ hqU
  rw [groundLineMeasure_def, Measure.map_apply isometry_groundLinePt.continuous.measurable
    (hU.measurableSet.inter (measurableSet_groundLineRegion L)), preimage_inter,
    groundLineRegion_def, isometry_groundLinePt.injective.preimage_image,
    Measure.restrict_apply' measurableSet_Icc]
  set a := max (-L) (x₀ - δ / 2); set b := min L (x₀ + δ / 2)
  have hab : a < b := lt_min (max_lt (by linarith) (by linarith [hx₀.2]))
    (max_lt (by linarith [hx₀.1]) (by linarith))
  have hsub : Ioo a b ⊆ (groundLinePt ⁻¹' U ∩ Icc (-L) L) ∩ Icc (-L) L := fun x hx ↦ by
    have hxIcc : x ∈ Icc (-L) L :=
      ⟨(le_max_left _ _).trans hx.1.le, hx.2.le.trans (min_le_left _ _)⟩
    refine ⟨⟨hball ?_, hxIcc⟩, hxIcc⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_right (-L) (x₀ - δ / 2)).trans_lt hx.1],
      by linarith [hx.2.trans_le (min_le_right L (x₀ + δ / 2))]⟩
  have hpos : 0 < volume (Ioo a b) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
  exact (hpos.trans_le (measure_mono hsub)).ne'

/-- Exact interval-integral representation of `spatialCovarianceMatrix` on `groundLineRegion L`. -/
theorem spatialCovarianceMatrix_groundLine_apply {M : ℕ}
    (a : EuclideanSpace ℝ (Fin 3) → Fin M → ℂ) {L : ℝ} (hL : 0 < L) (m n : Fin M) :
    spatialCovarianceMatrix a (groundLineMeasure L) (groundLineRegion L) m n =
      ((2 * L)⁻¹ : ℂ) * ∫ x in (-L)..L, a (groundLinePt x) m * star (a (groundLinePt x) n) := by
  have hemb := isometry_groundLinePt.isClosedEmbedding.measurableEmbedding
  rw [spatialCovarianceMatrix_def, Matrix.smul_apply, steeringMomentMatrix_apply,
    groundLineMeasure_real_groundLineRegion hL.le, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat, groundLineMeasure_def, hemb.setIntegral_map,
    groundLineRegion_def, isometry_groundLinePt.injective.preimage_image,
    Measure.restrict_restrict measurableSet_Icc, inter_self, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]

/-! ### 2. Fixed-Wavenumber and Target-Altitude Sharpness Counterexamples -/

private theorem elemRange_collinear_ground_ge {M : ℕ} (x_elem : Fin M → ℝ) {h_s : ℝ}
    (hh_s : 0 ≤ h_s) (x : ℝ) (m : Fin M) :
    h_s ≤ elemRange (collinearElemPos x_elem h_s) (groundLinePt x) m :=
  elemRange_collinear_ground x_elem h_s x m ▸
    (Real.sqrt_sq hh_s).symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))

private theorem groundLinePt_ne_collinearElemPos {M : ℕ} (x_elem : Fin M → ℝ) {h_s : ℝ}
    (hh_s : 0 < h_s) (x : ℝ) (m : Fin M) : groundLinePt x ≠ collinearElemPos x_elem h_s m :=
  elemRange_pos_iff.mp (hh_s.trans_le (elemRange_collinear_ground_ge x_elem hh_s.le x m))

private theorem steering_prod_collinear_ground {M : ℕ} (x_elem : Fin M → ℝ) (h_s k x : ℝ)
    (m n : Fin M) :
    let p := collinearElemPos x_elem h_s; let r := elemRange p (groundLinePt x)
    nearFieldSteeringVec p k (groundLinePt x) m * star (nearFieldSteeringVec p k (groundLinePt x) n)
      = Complex.exp (((k * (r m - r n) : ℝ) : ℂ) * Complex.I) / ((r m * r n : ℝ) : ℂ) := by
  intro p r; rw [nearFieldSteeringVec_apply, nearFieldSteeringVec_apply, star_div₀, RCLike.star_def,
    ← Complex.exp_conj]; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, div_mul_div_comm,
      ← Complex.exp_add, ← Complex.ofReal_mul]; congr 2; push_cast; ring

private theorem steering_diag_collinear_ground {M : ℕ} (x_elem : Fin M → ℝ) (h_s k x : ℝ)
    (m : Fin M) : nearFieldSteeringVec (collinearElemPos x_elem h_s) k (groundLinePt x) m *
      star (nearFieldSteeringVec (collinearElemPos x_elem h_s) k (groundLinePt x) m) =
        ((((x - x_elem m) ^ 2 + h_s ^ 2)⁻¹ : ℝ) : ℂ) := by
  rw [steering_prod_collinear_ground, sub_self, mul_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, elemRange_collinear_ground, Real.mul_self_sqrt (by positivity)]
  push_cast; rw [one_div]

private theorem continuous_steering_prod_collinear_ground {M : ℕ} (x_elem : Fin M → ℝ) {h_s : ℝ}
    (hh_s : 0 < h_s) (k : ℝ) (m n : Fin M) : Continuous fun x : ℝ ↦
      nearFieldSteeringVec (collinearElemPos x_elem h_s) k (groundLinePt x) m *
        star (nearFieldSteeringVec (collinearElemPos x_elem h_s) k (groundLinePt x) n) := by
  have hc (j : Fin M) : Continuous fun x ↦
      nearFieldSteeringVec (collinearElemPos x_elem h_s) k (groundLinePt x) j := by
    simp_rw [nearFieldSteeringVec_apply, elemRange_collinear_ground]
    exact Continuous.div (by fun_prop) (by fun_prop) fun _ ↦
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  exact (hc m).mul (hc n).star

private theorem re_of_eq_star {z : ℂ} (hz : star z = z) : (z.re : ℂ) = z :=
  Complex.ext (Complex.ofReal_re _) (by have h := congrArg Complex.im hz; simp at h ⊢; linarith)

/-- Symmetric two-element array $x$-coordinates $(-s h_s / 2, s h_s / 2)$ for scale $s$. -/
noncomputable def counterexampleElemX (h_s s : ℝ) : Fin 2 → ℝ := ![-(s * h_s / 2), s * h_s / 2]
theorem counterexampleElemX_def (h_s s : ℝ) :
    counterexampleElemX h_s s = ![-(s * h_s / 2), s * h_s / 2] := by rfl

private theorem counterexample_posDef {k h_s s : ℝ} (hh_s : 0 < h_s) (hs : s ∈ Ioo (0 : ℝ) 1) :
    nearCollinearEps (s * h_s) (s * h_s) (s * h_s / 2) h_s = s ∧
      (∀ m, |counterexampleElemX h_s s m| ≤ (s * h_s) / 2) ∧
      (spatialCovarianceMatrix (nearFieldSteeringVec (collinearElemPos (counterexampleElemX h_s s)
        h_s) k) (groundLineMeasure (s * h_s)) (groundLineRegion (s * h_s))).PosDef := by
  set p := collinearElemPos (counterexampleElemX h_s s) h_s; set a := nearFieldSteeringVec p k
  have hLs := mul_pos hs.1 hh_s
  have hne_gnd (x : ℝ) (m : Fin 2) :=
    groundLinePt_ne_collinearElemPos (counterexampleElemX h_s s) hh_s x m
  refine ⟨by rw [nearCollinearEps_def, mul_div_cancel_right₀ _ hh_s.ne',
      show s * h_s / 2 / h_s = s / 2 by field_simp, max_self, max_eq_left (by linarith [hs.1])],
    fun m ↦ by fin_cases m <;> simp [counterexampleElemX, abs_of_pos (div_pos hLs zero_lt_two)],
    posDef_spatialCovarianceMatrix_of_isCompact_of_span (isCompact_groundLineRegion _)
      (continuousOn_nearFieldSteeringVec p k fun q hq m ↦ by
        obtain ⟨x, _, rfl⟩ := hq; exact hne_gnd x m)
      (by rw [groundLineMeasure_real_groundLineRegion hLs.le]; positivity)
      (fun U hU hne ↦ groundLineMeasure_open_inter_ne_zero hLs hU hne) ?_⟩
  rw [eq_top_iff]; intro y _; set S_sp := Submodule.span ℂ (a '' groundLineRegion (s * h_s))
  set q₀ := groundLinePt 0; set q₁ := groundLinePt (s * h_s)
  have hq₀ : q₀ ∈ groundLineRegion (s * h_s) := ⟨0, ⟨by linarith, by linarith⟩, rfl⟩
  have hq₁ : q₁ ∈ groundLineRegion (s * h_s) := ⟨s * h_s, ⟨by linarith, le_rfl⟩, rfl⟩
  have hv₀_eq : a q₀ 0 = a q₀ 1 := by
    have hr₀ : elemRange p q₀ 0 = elemRange p q₀ 1 := by
      simp only [q₀, p, elemRange_collinear_ground, counterexampleElemX, Matrix.cons_val_zero,
        Matrix.cons_val_one]; congr 1; ring
    simp only [a, nearFieldSteeringVec_apply, hr₀]
  have hc₀_ne : a q₀ 0 ≠ 0 := nearFieldSteeringVec_apply_ne_zero k (hne_gnd 0 0)
  have hr₁_lt : elemRange p q₁ 1 < elemRange p q₁ 0 := by
    simp only [q₁, p, elemRange_collinear_ground, counterexampleElemX, Matrix.cons_val_zero,
      Matrix.cons_val_one]; exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hne : a q₁ 1 - a q₁ 0 ≠ 0 := sub_ne_zero.mpr fun heq ↦ hr₁_lt.ne (inv_injective
    (by simpa only [a, norm_nearFieldSteeringVec_apply] using congrArg norm heq))
  have hu₁ : (![1, 1] : Fin 2 → ℂ) ∈ S_sp := (show (![1, 1] : Fin 2 → ℂ) = (a q₀ 0)⁻¹ • a q₀ by
    ext i; fin_cases i <;> simp [← hv₀_eq, inv_mul_cancel₀ hc₀_ne]) ▸
      S_sp.smul_mem _ (Submodule.subset_span ⟨q₀, hq₀, rfl⟩)
  have hu₂ : (![0, 1] : Fin 2 → ℂ) ∈ S_sp :=
    (show (![0, 1] : Fin 2 → ℂ) = (a q₁ 1 - a q₁ 0)⁻¹ • (a q₁ - a q₁ 0 • ![1, 1]) by
      ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · simp only [Matrix.cons_val_zero, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_one,
          sub_self, mul_zero]
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, Pi.sub_apply,
          smul_eq_mul, mul_one, inv_mul_cancel₀ hne]) ▸
      S_sp.smul_mem _ (S_sp.sub_mem (Submodule.subset_span ⟨q₁, hq₁, rfl⟩) (S_sp.smul_mem _ hu₁))
  exact (show y = y 0 • (![1, 1] : Fin 2 → ℂ) + (y 1 - y 0) • (![0, 1] : Fin 2 → ℂ) by
    ext i; fin_cases i <;> simp) ▸ S_sp.add_mem (S_sp.smul_mem _ hu₁) (S_sp.smul_mem _ hu₂)

private theorem counterexample_entry_tendsto {k h_s : ℝ} (hk : 0 < k) (hh_s : 0 < h_s)
    (m n : Fin 2) : Tendsto (fun s ↦ h_s ^ 2 * (spatialCovarianceMatrix
      (nearFieldSteeringVec (collinearElemPos (counterexampleElemX h_s s) h_s) k)
      (groundLineMeasure (s * h_s)) (groundLineRegion (s * h_s)) m n).re) (𝓝[>] 0) (𝓝 1) := by
  let p := fun s ↦ collinearElemPos (counterexampleElemX h_s s) h_s
  let a := fun s ↦ nearFieldSteeringVec (p s) k
  let Rg := fun s ↦
    spatialCovarianceMatrix (a s) (groundLineMeasure (s * h_s)) (groundLineRegion (s * h_s))
  have hmaj : Tendsto (fun s : ℝ ↦ (9 * k * h_s / 8 + 9 / 2) * s ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous fun s : ℝ ↦ (9 * k * h_s / 8 + 9 / 2) * s ^ 2).tendsto
      0).mono_left nhdsWithin_le_nhds
  refine Metric.tendsto_nhds.mpr fun ε₀ hε₀ ↦ ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
    Metric.tendsto_nhds.mp hmaj ε₀ hε₀] with s hs_pos hs_lt1 hbound
  rw [Set.mem_Ioi] at hs_pos; rw [Set.mem_Iio] at hs_lt1; rw [Real.dist_eq] at hbound ⊢
  set L_s := s * h_s; have hLs : 0 < L_s := mul_pos hs_pos hh_s
  let f : ℝ → ℂ := fun x ↦ a s (groundLinePt x) m * star (a s (groundLinePt x) n)
  have hconst : ((2 * L_s)⁻¹ : ℂ) * (∫ _x in (-L_s)..L_s, (((h_s ^ 2)⁻¹ : ℝ) : ℂ)) =
      (((h_s ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, Complex.real_smul]
    push_cast; field_simp [hLs.ne']
  have hdiff_Rg : Rg s m n - (((h_s ^ 2)⁻¹ : ℝ) : ℂ) =
      ((2 * L_s)⁻¹ : ℂ) * ∫ x in (-L_s)..L_s, (f x - (((h_s ^ 2)⁻¹ : ℝ) : ℂ)) := by
    change spatialCovarianceMatrix (a s) (groundLineMeasure L_s) (groundLineRegion L_s) m n - _ = _
    conv_lhs => rw [spatialCovarianceMatrix_groundLine_apply (a s) hLs m n, ← hconst]
    rw [← mul_sub, ← intervalIntegral.integral_sub ((continuous_steering_prod_collinear_ground
      (counterexampleElemX h_s s) hh_s k m n).intervalIntegrable _ _) intervalIntegrable_const]
  set C_s := ((9 * k * h_s / 8 + 9 / 2) * s ^ 2) / h_s ^ 2
  have hpt : ∀ x ∈ uIoc (-L_s) L_s, ‖f x - (((h_s ^ 2)⁻¹ : ℝ) : ℂ)‖ ≤ C_s := fun x hx ↦ by
    rw [uIoc_of_le (by linarith)] at hx; set r := elemRange (p s) (groundLinePt x)
    have hr_b (j : Fin 2) : h_s ≤ r j ∧ r j - h_s ≤ (9 / 8) * s ^ 2 * h_s := by
      set cj := counterexampleElemX h_s s j
      have hdx : |x - cj| ≤ 3 * s * h_s / 2 := by
        linarith [abs_sub x cj, abs_le.mpr ⟨hx.1.le, hx.2⟩,
          (counterexample_posDef (k := k) hh_s ⟨hs_pos, hs_lt1⟩).2.1 j]
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hdx 2; rw [sq_abs] at h1
      have hr_ge := elemRange_collinear_ground_ge (counterexampleElemX h_s s) hh_s.le x j
      have hrsq : r j ^ 2 - h_s ^ 2 = (x - cj) ^ 2 := by
        rw [show r j = _ from elemRange_collinear_ground _ h_s x j,
          Real.sq_sqrt (by positivity)]; ring
      have hsum_pos : 0 < r j + h_s := by linarith
      refine ⟨hr_ge, (show r j - h_s = (x - cj) ^ 2 / (r j + h_s) by
        rw [eq_div_iff hsum_pos.ne']; linear_combination hrsq) ▸
        (div_le_div₀ (by positivity) (by linarith : (x - cj) ^ 2 ≤ (9 / 4) * s ^ 2 * h_s ^ 2)
          (by positivity) (by linarith : 2 * h_s ≤ r j + h_s)).trans_eq
          (by field_simp [hh_s.ne']; ring)⟩
    have hrm_ge := (hr_b m).1; have hrn_ge := (hr_b n).1
    have hrm_le : r m ≤ 3 * h_s := by nlinarith [(hr_b m).2, sq_nonneg s]
    have hrdiff : |r m - r n| ≤ (9 / 8) * s ^ 2 * h_s :=
      abs_le.mpr ⟨by linarith [(hr_b m).1, (hr_b n).2], by linarith [(hr_b m).2, (hr_b n).1]⟩
    have hrp_pos := mul_pos (hh_s.trans_le hrm_ge) (hh_s.trans_le hrn_ge)
    have hrp_ge : h_s ^ 2 ≤ r m * r n := by nlinarith [hh_s, hrm_ge, hrn_ge]
    have hrp_diff : 0 ≤ r m * r n - h_s ^ 2 ∧ r m * r n - h_s ^ 2 ≤ (9 / 2) * s ^ 2 * h_s ^ 2 :=
      ⟨by linarith, by nlinarith [(hr_b m).2, (hr_b n).2]⟩
    have halg (z b c : ℂ) (hb : b ≠ 0) : z / b - c = (z - 1) / b + (b⁻¹ - c) := by
      field_simp; ring
    have hsplit : f x - (((h_s ^ 2)⁻¹ : ℝ) : ℂ) =
        (Complex.exp (((k * (r m - r n) : ℝ) : ℂ) * Complex.I) - 1) / ((r m * r n : ℝ) : ℂ) +
          ((((r m * r n)⁻¹ - (h_s ^ 2)⁻¹ : ℝ)) : ℂ) := by
      dsimp only [f, a, p]; rw [steering_prod_collinear_ground]
      change Complex.exp (((k * (r m - r n) : ℝ) : ℂ) * Complex.I) / ((r m * r n : ℝ) : ℂ) - _ = _
      rw [halg _ _ _ (Complex.ofReal_ne_zero.mpr hrp_pos.ne')]; push_cast; rfl
    have h1 : ‖(Complex.exp (((k * (r m - r n) : ℝ) : ℂ) * Complex.I) - 1) /
        ((r m * r n : ℝ) : ℂ)‖ ≤ (9 * k * h_s / 8 * s ^ 2) / h_s ^ 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrp_pos.le]
      exact div_le_div₀ (by positivity) ((Complex.norm_exp_ofReal_mul_I_sub_one_le _).trans
        (by rw [abs_mul, abs_of_pos hk]; nlinarith [hrdiff])) (sq_pos_of_pos hh_s) hrp_ge
    have h2 : ‖((((r m * r n)⁻¹ - (h_s ^ 2)⁻¹ : ℝ)) : ℂ)‖ ≤ (9 / 2 * s ^ 2) / h_s ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, show (r m * r n)⁻¹ - (h_s ^ 2)⁻¹ =
        -(r m * r n - h_s ^ 2) / (r m * r n * h_s ^ 2) by
          field_simp [(hh_s.trans_le hrm_ge).ne', (hh_s.trans_le hrn_ge).ne', hh_s.ne']; ring,
        abs_div, abs_neg, abs_of_nonneg hrp_diff.1,
        abs_of_pos (mul_pos hrp_pos (sq_pos_of_pos hh_s))]
      exact (div_le_div₀ (by positivity) hrp_diff.2 (by positivity)
        (mul_le_mul_of_nonneg_right hrp_ge (sq_nonneg h_s))).trans_eq (by field_simp [hh_s.ne'])
    rw [hsplit]
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [C_s]; ring))
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)] at hb
  have hint_le : ‖Rg s m n - (((h_s ^ 2)⁻¹ : ℝ) : ℂ)‖ ≤ C_s := by
    rw [hdiff_Rg, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hLs.le]
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by field_simp [hLs.ne'])
  have hre_le : |h_s ^ 2 * (Rg s m n).re - 1| ≤ (9 * k * h_s / 8 + 9 / 2) * s ^ 2 := by
    rw [show h_s ^ 2 * (Rg s m n).re - 1 = h_s ^ 2 * (Rg s m n - (((h_s ^ 2)⁻¹ : ℝ) : ℂ)).re by
      simp only [Complex.sub_re, Complex.ofReal_re]; field_simp [hh_s.ne'],
      abs_mul, abs_of_pos (sq_pos_of_pos hh_s)]
    exact (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hint_le)
      (by positivity)).trans_eq (by dsimp [C_s]; field_simp [hh_s.ne'])
  exact hre_le.trans_lt (by linarith [(abs_lt.mp hbound).2])

/-- Fixed-wavenumber counterexample on genuine 3D spherical-wave carriers: for $M = 2$ and fixed
$k, h_s > 0$, scaling $(D, L, h_t) = (s h_s, s h_s, s h_s / 2)$ as $s \to 0^+$ satisfies
$R_g(s) \succ 0$ on $(0, 1)$, $h_s^2 \mathrm{Re}([R_g(s)]_{0,1}) \to 1$, and
$\rho^\star(s) \to 1 \neq 2$. -/
theorem prop5_nearCollinear_counterexample {k h_s : ℝ} (hk : 0 < k) (hh_s : 0 < h_s) :
    let p := fun s ↦ collinearElemPos (counterexampleElemX h_s s) h_s
    let a := fun s ↦ nearFieldSteeringVec (p s) k
    let Rg := fun s ↦
      spatialCovarianceMatrix (a s) (groundLineMeasure (s * h_s)) (groundLineRegion (s * h_s))
    let a_t := fun s ↦ a s (nadirTargetPt (s * h_s / 2))
    (∀ s ∈ Ioo (0 : ℝ) 1,
      nearCollinearEps (s * h_s) (s * h_s) (s * h_s / 2) h_s = s ∧
        (∀ m, |counterexampleElemX h_s s m| ≤ (s * h_s) / 2) ∧ (Rg s).PosDef) ∧
      Tendsto (fun s ↦ h_s ^ 2 * (Rg s 0 1).re) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun s ↦ optimalMeanSIR (a_t s) (Rg s)) (𝓝[>] 0) (𝓝 1) := by
  intro p a Rg a_t
  have hposDef : ∀ s ∈ Ioo (0 : ℝ) 1, nearCollinearEps (s * h_s) (s * h_s) (s * h_s / 2) h_s = s ∧
      (∀ m, |counterexampleElemX h_s s m| ≤ (s * h_s) / 2) ∧ (Rg s).PosDef :=
    fun s hs ↦ counterexample_posDef hh_s hs
  refine ⟨hposDef, counterexample_entry_tendsto hk hh_s 0 1, ?_⟩
  have hclosed : (fun s ↦ optimalMeanSIR (a_t s) (Rg s)) =ᶠ[𝓝[>] (0 : ℝ)] fun s ↦
      (2 * ((s / 2) ^ 2 + (s / 2 - 1) ^ 2)⁻¹) /
        (h_s ^ 2 * (Rg s 0 0).re + h_s ^ 2 * (Rg s 0 1).re) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with
      s hs_pos hs_lt1
    have hLs := mul_pos hs_pos hh_s; have hPD := (hposDef s ⟨hs_pos, hs_lt1⟩).2.2
    have hHerm : (Rg s).IsHermitian := isHermitian_spatialCovarianceMatrix _ _ _
    have ha0 (x : ℝ) : a s (groundLinePt (-x)) 0 = a s (groundLinePt x) 1 := by
      have hr0 : elemRange (p s) (groundLinePt (-x)) 0 = elemRange (p s) (groundLinePt x) 1 := by
        simp only [p, elemRange_collinear_ground, counterexampleElemX, Matrix.cons_val_zero,
          Matrix.cons_val_one]; congr 1; ring
      simp only [a, nearFieldSteeringVec_apply, hr0]
    have ha1 (x : ℝ) : a s (groundLinePt (-x)) 1 = a s (groundLinePt x) 0 := by
      simpa using (ha0 (-x)).symm
    have hRg_sym : Rg s 1 1 = Rg s 0 0 ∧ Rg s 1 0 = Rg s 0 1 := by
      have hentry (i j i' j' : Fin 2) (hij : ∀ x, a s (groundLinePt (-x)) i *
          star (a s (groundLinePt (-x)) j) = a s (groundLinePt x) i' *
          star (a s (groundLinePt x) j')) : Rg s i j = Rg s i' j' := by
        dsimp only [Rg]; rw [spatialCovarianceMatrix_groundLine_apply (a s) hLs,
          spatialCovarianceMatrix_groundLine_apply (a s) hLs]; congr 1
        rw [← neg_neg (s * h_s), ← intervalIntegral.integral_comp_neg, neg_neg]
        exact intervalIntegral.integral_congr fun x _ ↦ hij x
      exact ⟨hentry 1 1 0 0 fun x ↦ by simp [ha1 x],
        hentry 1 0 0 1 fun x ↦ by simp [ha0 x, ha1 x]⟩
    have h00_real := re_of_eq_star (by simpa using congrArg (· 0 0) hHerm.eq)
    have h01_real := re_of_eq_star
      (by have h := congrArg (· 1 0) hHerm.eq; dsimp at h; rwa [hRg_sym.2] at h)
    set ones : Fin 2 → ℂ := ![1, 1]; set lam : ℝ := (Rg s 0 0).re + (Rg s 0 1).re
    have hmul_ones : Rg s *ᵥ ones = (lam : ℂ) • ones := by
      ext i; fin_cases i <;> simp [ones, lam, mulVec, dotProduct, Fin.sum_univ_two, hRg_sym.1,
        hRg_sym.2, h00_real, h01_real, add_comm]
    have hd : star ones ⬝ᵥ ones = (2 : ℂ) := by simp [ones, dotProduct, Fin.sum_univ_two]; norm_num
    have hlam_pos : 0 < lam := by
      have hpos := (Complex.lt_def.mp (hPD.dotProduct_mulVec_pos
        (x := ones) (fun h ↦ one_ne_zero (congrFun h 0)))).1
      rw [hmul_ones, dotProduct_smul, smul_eq_mul, hd] at hpos
      norm_num [Complex.mul_re] at hpos; linarith
    have hinv_ones : (Rg s)⁻¹ *ᵥ ones = ((lam : ℂ)⁻¹) • ones := by
      have h1 := congrArg ((Rg s)⁻¹ *ᵥ ·) hmul_ones
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul (Rg s)
        ((Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit), one_mulVec, mulVec_smul] at h1
      have h2 := congrArg ((lam : ℂ)⁻¹ • ·) h1.symm
      rwa [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hlam_pos.ne'), one_smul] at h2
    have hat_eq : a_t s = a_t s 0 • ones := by
      have hr_eq : elemRange (p s) (nadirTargetPt (s * h_s / 2)) 0 =
          elemRange (p s) (nadirTargetPt (s * h_s / 2)) 1 := by
        simp only [p, elemRange_collinear_target, counterexampleElemX, Matrix.cons_val_zero,
          Matrix.cons_val_one]; congr 1; ring
      ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · simp [ones]
      · simp only [ones, a_t, a, nearFieldSteeringVec_apply, hr_eq, Matrix.cons_val_one,
          Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, mul_one]
    have hnorm_at : h_s ^ 2 * ‖a_t s 0‖ ^ 2 = ((s / 2) ^ 2 + (s / 2 - 1) ^ 2)⁻¹ := by
      dsimp only [a_t, a]; rw [norm_nearFieldSteeringVec_apply, elemRange_collinear_target,
        counterexampleElemX_def, Matrix.cons_val_zero, inv_pow, Real.sq_sqrt (by positivity),
        show (-(s * h_s / 2)) ^ 2 + (s * h_s / 2 - h_s) ^ 2 =
          h_s ^ 2 * ((s / 2) ^ 2 + (s / 2 - 1) ^ 2) by ring,
        mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hh_s.ne'), one_mul]
    change optimalMeanSIR (a_t s) (Rg s) = _
    rw [optimalMeanSIR_def, hat_eq, mulVec_smul, hinv_ones, star_smul, smul_smul, smul_dotProduct,
      dotProduct_smul, hd, show star (a_t s 0) • ((a_t s 0 * (lam : ℂ)⁻¹) • (2 : ℂ)) =
        ((2 * ‖a_t s 0‖ ^ 2 / lam : ℝ) : ℂ) by
        simp only [RCLike.star_def, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_mul,
          Complex.ofReal_ofNat, Complex.ofReal_pow]
        linear_combination 2 * (lam : ℂ)⁻¹ * Complex.conj_mul' (a_t s 0),
      Complex.ofReal_re, ← hnorm_at]
    dsimp [lam]; field_simp [hh_s.ne', hlam_pos.ne']
  refine Tendsto.congr' hclosed.symm ?_
  have hc : ContinuousAt (fun s : ℝ ↦ 2 * ((s / 2) ^ 2 + (s / 2 - 1) ^ 2)⁻¹) 0 :=
    continuousAt_const.mul (ContinuousAt.inv₀ (by fun_prop) (by norm_num))
  have hnum : Tendsto (fun s : ℝ ↦ 2 * ((s / 2) ^ 2 + (s / 2 - 1) ^ 2)⁻¹) (𝓝[>] 0) (𝓝 2) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := hnum.div
    ((counterexample_entry_tendsto hk hh_s 0 0).add (counterexample_entry_tendsto hk hh_s 0 1))
    (by norm_num)
  norm_num at hlim; exact hlim

/-- Target-altitude linear-drift counterexample on 3D spherical-wave carriers: for $M = 1$,
$p_0 = (0, 0, h_s)$, and any $k \in \mathbb{R}$, scaling $(D, L, h_t) = (0, s h_s, s h_s)$ on
$s \in (0, 1)$ satisfies $\varepsilon = s$, $R_g(s) \succ 0$, and
$\rho^\star(s) \ge (1 - s)^{-2} \ge 1 + 2 s$, so $\rho^\star(s) - 1 \notin \mathcal{O}(s^2)$. -/
theorem prop5_targetAltitude_linear_drift {k h_s : ℝ} (hh_s : 0 < h_s) :
    let p := collinearElemPos (![(0 : ℝ)] : Fin 1 → ℝ) h_s
    let a := nearFieldSteeringVec p k
    let Rg := fun s ↦
      spatialCovarianceMatrix a (groundLineMeasure (s * h_s)) (groundLineRegion (s * h_s))
    let a_t := fun s ↦ a (nadirTargetPt (s * h_s))
    (∀ s ∈ Ioo (0 : ℝ) 1,
      nearCollinearEps 0 (s * h_s) (s * h_s) h_s = s ∧ (Rg s).PosDef ∧
        ((1 - s)⁻¹) ^ 2 ≤ optimalMeanSIR (a_t s) (Rg s) ∧
        1 + 2 * s ≤ optimalMeanSIR (a_t s) (Rg s)) ∧
      ¬((fun s ↦ optimalMeanSIR (a_t s) (Rg s) - 1) =O[𝓝[>] 0] (fun s ↦ s ^ 2)) := by
  intro p a Rg a_t
  have hmain : ∀ s ∈ Ioo (0 : ℝ) 1, nearCollinearEps 0 (s * h_s) (s * h_s) h_s = s ∧
      (Rg s).PosDef ∧ ((1 - s)⁻¹) ^ 2 ≤ optimalMeanSIR (a_t s) (Rg s) ∧
      1 + 2 * s ≤ optimalMeanSIR (a_t s) (Rg s) := fun s hs ↦ by
    set L_s := s * h_s; have hLs : 0 < L_s := mul_pos hs.1 hh_s
    have heps : nearCollinearEps 0 L_s L_s h_s = s := by
      rw [nearCollinearEps_def, zero_div, mul_div_cancel_right₀ _ hh_s.ne',
        max_eq_right hs.1.le, max_self]
    have hPD : (Rg s).PosDef := posDef_spatialCovarianceMatrix_of_isCompact_of_span
      (isCompact_groundLineRegion _) (continuousOn_nearFieldSteeringVec p k fun q hq m ↦ by
        obtain ⟨x, _, rfl⟩ := hq; exact groundLinePt_ne_collinearElemPos _ hh_s x m)
      (by rw [groundLineMeasure_real_groundLineRegion hLs.le]; positivity)
      (fun U hU hne ↦ groundLineMeasure_open_inter_ne_zero hLs hU hne) (by
        rw [eq_top_iff]; intro y _; set S_sp := Submodule.span ℂ (a '' groundLineRegion L_s)
        have hc_ne : a (groundLinePt 0) 0 ≠ 0 := nearFieldSteeringVec_apply_ne_zero k
          (groundLinePt_ne_collinearElemPos (![(0 : ℝ)]) hh_s 0 0)
        exact (show y = (y 0 * (a (groundLinePt 0) 0)⁻¹) • a (groundLinePt 0) by
          ext i; fin_cases i
          simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, mul_assoc,
            inv_mul_cancel₀ hc_ne, mul_one]) ▸
          S_sp.smul_mem _ (Submodule.subset_span ⟨groundLinePt 0,
            ⟨0, ⟨by linarith, by linarith⟩, rfl⟩, rfl⟩))
    have hRg00_pos : 0 < (Rg s 0 0).re := by
      simpa [mulVec, dotProduct] using (Complex.lt_def.mp (hPD.dotProduct_mulVec_pos (x := ![1])
        (fun h ↦ one_ne_zero (congrFun h 0)))).1
    have hRg00_le : (Rg s 0 0).re ≤ (h_s ^ 2)⁻¹ := by
      have h1 : Rg s 0 0 = ((2 * L_s)⁻¹ : ℂ) *
          ∫ x in (-L_s)..L_s, ((((x ^ 2 + h_s ^ 2)⁻¹ : ℝ)) : ℂ) := by
        change spatialCovarianceMatrix a (groundLineMeasure L_s) (groundLineRegion L_s) 0 0 = _
        rw [spatialCovarianceMatrix_groundLine_apply a hLs 0 0]; dsimp only [a, p]
        simp_rw [steering_diag_collinear_ground (![(0 : ℝ)]) h_s k _ 0, Matrix.cons_val_zero,
          sub_zero]
      refine (Complex.re_le_norm _).trans ?_
      rw [h1, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hLs.le]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun x : ℝ ↦ ((((x ^ 2 + h_s ^ 2)⁻¹ : ℝ)) : ℂ)) (a := -L_s) (b := L_s)
        (C := (h_s ^ 2)⁻¹) fun x _ ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact inv_anti₀ (sq_pos_of_pos hh_s) (le_add_of_nonneg_left (sq_nonneg x))
      rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)] at hb
      exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by field_simp [hLs.ne'])
    have hat_norm : ‖a_t s 0‖ ^ 2 = ((1 - s) * h_s)⁻¹ ^ 2 := by
      dsimp only [a_t, a]; rw [norm_nearFieldSteeringVec_apply, elemRange_collinear_target]
      congr 2; simp only [Matrix.cons_val_zero, sq, zero_mul, zero_add]
      rw [show s * h_s - h_s = -((1 - s) * h_s) by ring, neg_mul_neg,
        Real.sqrt_mul_self (by nlinarith [hs.2])]
    have hsir_ge : ‖a_t s 0‖ ^ 2 / (Rg s 0 0).re ≤ optimalMeanSIR (a_t s) (Rg s) := by
      simpa [meanSIR_def, mulVec, dotProduct] using meanSIR_le_optimalMeanSIR (a_t s) hPD ![1]
    have hge1 : ((1 - s)⁻¹) ^ 2 ≤ optimalMeanSIR (a_t s) (Rg s) :=
      ((le_of_eq (by rw [hat_norm]; field_simp [hh_s.ne', (sub_pos.mpr hs.2).ne'])).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) hRg00_pos hRg00_le)).trans hsir_ge
    have hge2 : 1 + 2 * s ≤ ((1 - s)⁻¹) ^ 2 := by
      rw [inv_pow, ← one_div, le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hs.2))]
      nlinarith [sq_nonneg s, mul_nonneg (sq_nonneg s) (by linarith [hs.2] : 0 ≤ 3 - 2 * s)]
    exact ⟨heps, hPD, hge1, hge2.trans hge1⟩
  refine ⟨hmain, fun hO ↦ ?_⟩
  obtain ⟨C, hC⟩ := hO.bound; set M_c := max C 1
  have hMc_pos : 0 < M_c := lt_max_of_lt_right zero_lt_one
  have hs₀_pos : 0 < min (1 / 2 : ℝ) (1 / M_c) := lt_min (by norm_num) (by positivity)
  obtain ⟨s, ⟨hs_gt, hs_lt⟩, hle⟩ := (show ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (0 < s ∧ s < min (1 / 2 : ℝ) (1 / M_c)) ∧ ‖optimalMeanSIR (a_t s) (Rg s) - 1‖ ≤ C * ‖s ^ 2‖ by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hs₀_pos), hC] with
      s hs1 hs2 hs3; exact ⟨⟨hs1, hs2⟩, hs3⟩).exists
  have h1 := (hmain s ⟨hs_gt, hs_lt.trans_le ((min_le_left _ _).trans (by norm_num))⟩).2.2.2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s),
    abs_of_nonneg (by linarith)] at hle
  nlinarith [mul_le_mul_of_nonneg_right (le_max_left C 1) (sq_nonneg s),
    (mul_lt_mul_of_pos_left (hs_lt.trans_le (min_le_right _ _)) hMc_pos).trans_eq
      (mul_one_div_cancel hMc_pos.ne')]


end Papers.arxiv_2607_10764
