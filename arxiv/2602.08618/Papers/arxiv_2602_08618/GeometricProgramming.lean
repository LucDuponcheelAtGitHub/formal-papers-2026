module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keiya Sakabe, "Nesterov's accelerated
   gradient for unbounded convex functions finds the minimum-norm point in the dual space",
   arXiv:2602.08618, https://arxiv.org/abs/2602.08618v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.LogLaplace
public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2602_08618.Preliminaries

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Convex.Polyhedron.Boundary
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Unconstrained Geometric Programming: Duality and Newton-Polytope Diameter Bound

Formalizes Section 5.3 (`\label{sec:geometric}`, lines 1302-1348) of Keiya Sakabe, *"Nesterov's
Accelerated Gradient for Unbounded Convex Functions Finds the Minimum-Norm Point in the Dual
Space"* (`arXiv:2602.08618`).

## Main declarations
* Definitions & bridges: `geomProgExpSum`, `geomProgObj`, `geomProgObj_subtype_eq_logLaplace`,
  `geomProgLipschitz`, `geomProgMinWeight`, `geomProgBeta`, `geomProgFacetGap`.
* Smooth convexity, Newton polytope conjugate domain, and minimum-norm dual point:
  `hasGradientAt_geomProgObj`, `gradient_geomProgObj`,
  `convexOn_geomProgObj`, `hasLipschitzGrad_geomProgObj`, `isSmoothConvex_geomProgObj`,
  `dualDomain_geomProgObj`, `hasDualUpperBound_geomProgObj`, `minNormPoint_geomProgObj_mem`,
  `hasMinNormPoint_geomProgObj`, `bddBelow_geomProgObj_iff`, `bddBelow_geomProgObj_sub_inner`.
* Facet gap positivity and diameter-suboptimality trade-off:
  `geomProgFacetGap_le_infDist`, `exists_eq_geomProgFacetGap`, `geomProgFacetGap_pos`,
  `exists_geomProg_diameter_bound`, `exists_geomProg_shiftedObj_diameter_bound`.

## Source correspondence & errata
* `main.tex`: Section 5.3 (`\label{sec:geometric}`, L1302-L1348).
* Source discrepancies: None.
-/

public section
noncomputable section
open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2602_08618
/-! ### Geometric Programming Definitions and Basic API -/
section ObjectiveDefs
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]
/-- Exponential sum `∑ i, c i * exp ⟪ω i, x⟫_ℝ` underlying unconstrained geometric programming. -/
def geomProgExpSum (c : ι → ℝ) (ω : ι → E) (x : E) : ℝ := ∑ i : ι, c i * Real.exp ⟪ω i, x⟫_ℝ
/-- Unapplied defining identity for `geomProgExpSum`. -/
theorem geomProgExpSum_def (c : ι → ℝ) (ω : ι → E) :
    geomProgExpSum c ω = fun x ↦ ∑ i : ι, c i * Real.exp ⟪ω i, x⟫_ℝ := by rfl
/-- Pointwise evaluation of `geomProgExpSum`. -/
@[simp] theorem geomProgExpSum_apply (c : ι → ℝ) (ω : ι → E) (x : E) :
    geomProgExpSum c ω x = ∑ i : ι, c i * Real.exp ⟪ω i, x⟫_ℝ := by rfl
/-- Strict positivity of `geomProgExpSum c ω x` for positive weights `c i > 0`. -/
theorem geomProgExpSum_pos [Nonempty ι] {c : ι → ℝ} (hc : ∀ i, 0 < c i) (ω : ι → E) (x : E) :
    0 < geomProgExpSum c ω x := geomProgExpSum_apply c ω x ▸
  Finset.sum_pos (fun i _ ↦ mul_pos (hc i) (Real.exp_pos _)) Finset.univ_nonempty
/-- Unconstrained geometric programming objective `f(x) = log (∑ i, c i * exp ⟪ω i, x⟫_ℝ)`. -/
def geomProgObj (c : ι → ℝ) (ω : ι → E) (x : E) : ℝ := Real.log (geomProgExpSum c ω x)
/-- Unapplied defining identity for `geomProgObj`. -/
theorem geomProgObj_def (c : ι → ℝ) (ω : ι → E) :
    geomProgObj c ω = fun x ↦ Real.log (geomProgExpSum c ω x) := by rfl
/-- Pointwise evaluation of `geomProgObj`. -/
@[simp] theorem geomProgObj_apply (c : ι → ℝ) (ω : ι → E) (x : E) :
    geomProgObj c ω x = Real.log (geomProgExpSum c ω x) := by rfl
/-- Exponential of `geomProgObj c ω x` recovers `geomProgExpSum c ω x` when `c > 0`. -/
theorem exp_geomProgObj [Nonempty ι] {c : ι → ℝ} (hc : ∀ i, 0 < c i) (ω : ι → E) (x : E) :
    Real.exp (geomProgObj c ω x) = geomProgExpSum c ω x :=
  geomProgObj_apply c ω x ▸ Real.exp_log (geomProgExpSum_pos hc ω x)
/-- Value of `geomProgObj c ω` at `0`: `f(0) = log (∑ i, c i)`. -/
theorem geomProgObj_zero (c : ι → ℝ) (ω : ι → E) : geomProgObj c ω 0 = Real.log (∑ i, c i) := by
  simp
/-- Bridge identifying `geomProgObj` indexed over `Ω : Finset E` with `TauCeti.logLaplace Ω c`. -/
theorem geomProgObj_subtype_eq_logLaplace (Ω : Finset E) (c : E → ℝ) :
    geomProgObj (fun v : Ω ↦ c v.1) Subtype.val = TauCeti.logLaplace Ω c := by
  ext x; simp only [geomProgObj_apply, geomProgExpSum_apply, TauCeti.logLaplace_apply,
    TauCeti.expPoly_apply, ← Finset.sum_coe_sort Ω]
  exact congrArg Real.log (Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_comm])
end ObjectiveDefs
section LipschitzAndWeights
variable {E : Type*} [NormedAddCommGroup E] {ι : Type*} [Fintype ι] [Nonempty ι]
/-- Smoothness constant `L_Ω = max_i ‖ω i‖^2` of a geometric programming objective. -/
def geomProgLipschitz (ω : ι → E) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖ω i‖ ^ 2
/-- Defining expression for `geomProgLipschitz`. -/
theorem geomProgLipschitz_def (ω : ι → E) :
    geomProgLipschitz ω = Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖ω i‖ ^ 2 := by rfl
/-- Each squared exponent norm `‖ω i‖^2` is bounded above by `geomProgLipschitz ω`. -/
theorem le_geomProgLipschitz (ω : ι → E) (i : ι) : ‖ω i‖ ^ 2 ≤ geomProgLipschitz ω :=
  geomProgLipschitz_def ω ▸ Finset.le_sup' (fun j ↦ ‖ω j‖ ^ 2) (Finset.mem_univ i)
/-- Nonnegativity of `geomProgLipschitz ω`. -/
theorem geomProgLipschitz_nonneg (ω : ι → E) : 0 ≤ geomProgLipschitz ω :=
  let ⟨i₀⟩ := ‹Nonempty ι›; (sq_nonneg ‖ω i₀‖).trans (le_geomProgLipschitz ω i₀)
/-- `geomProgLipschitz ω > 0` if and only if at least one exponent vector `ω i` is nonzero. -/
theorem geomProgLipschitz_pos_iff {ω : ι → E} : 0 < geomProgLipschitz ω ↔ ∃ i, ω i ≠ 0 := by
  rw [geomProgLipschitz_def, Finset.lt_sup'_iff]
  exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, fun h0 ↦ by simp [h0] at hi⟩,
    fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩⟩
/-- Positive affine dimension of `Set.range ω` implies `0 < geomProgLipschitz ω`. -/
theorem geomProgLipschitz_pos_of_affineDim_pos [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ω : ι → E} (hm : 1 ≤ Convex.affineDim (Set.range ω)) : 0 < geomProgLipschitz ω := by
  rw [geomProgLipschitz_pos_iff]; by_contra hall; push Not at hall
  have hs : (Set.range ω).Subsingleton := by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; rw [hall i, hall j]
  linarith [Convex.affineDim_eq_zero_iff_subsingleton.mpr hs]
/-- Minimum weight `c_min = min_i c i` of a geometric programming objective. -/
def geomProgMinWeight (c : ι → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty c
/-- Defining expression for `geomProgMinWeight`. -/
theorem geomProgMinWeight_def (c : ι → ℝ) :
    geomProgMinWeight c = Finset.univ.inf' Finset.univ_nonempty c := by rfl
/-- `geomProgMinWeight c` is a lower bound on every weight `c i`. -/
theorem geomProgMinWeight_le (c : ι → ℝ) (i : ι) : geomProgMinWeight c ≤ c i :=
  geomProgMinWeight_def c ▸ Finset.inf'_le c (Finset.mem_univ i)
/-- Strict positivity of `geomProgMinWeight c` for positive weights `c i > 0`. -/
theorem geomProgMinWeight_pos {c : ι → ℝ} (hc : ∀ i, 0 < c i) : 0 < geomProgMinWeight c :=
  geomProgMinWeight_def c ▸ (Finset.lt_inf'_iff _).mpr fun i _ ↦ hc i
/-- Weight ratio `β = (∑ i, c i) / c_min` in the geometric programming diameter bound. -/
def geomProgBeta (c : ι → ℝ) : ℝ := (∑ i : ι, c i) / geomProgMinWeight c
/-- Defining expression for `geomProgBeta`. -/
theorem geomProgBeta_def (c : ι → ℝ) :
    geomProgBeta c = (∑ i : ι, c i) / geomProgMinWeight c := by rfl
/-- For positive weights `c i > 0`, `1 ≤ geomProgBeta c`. -/
theorem one_le_geomProgBeta {c : ι → ℝ} (hc : ∀ i, 0 < c i) : 1 ≤ geomProgBeta c := by
  rw [geomProgBeta_def, one_le_div (geomProgMinWeight_pos hc)]; obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (geomProgMinWeight_le c i₀).trans
    (Finset.single_le_sum (fun i _ ↦ (hc i).le) (Finset.mem_univ i₀))
/-- Strict positivity of `geomProgBeta c` for positive weights `c i > 0`. -/
theorem geomProgBeta_pos {c : ι → ℝ} (hc : ∀ i, 0 < c i) : 0 < geomProgBeta c :=
  zero_lt_one.trans_le (one_le_geomProgBeta hc)
end LipschitzAndWeights
section FacetGapDef
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
/-- Infimum distance from `ω i` to `affineSpan ℝ F` over facets `F` of `Conv(Ω)` with `ω i ∉ F`. -/
def geomProgFacetGap (ω : ι → E) : ℝ :=
  sInf {d : ℝ | ∃ F : Set E, Convex.IsFacet (convexHull ℝ (Set.range ω)) F ∧
    ∃ i : ι, ω i ∉ F ∧ d = Metric.infDist (ω i) (affineSpan ℝ F : Set E)}
/-- Defining expression for `geomProgFacetGap`. -/
theorem geomProgFacetGap_def (ω : ι → E) : geomProgFacetGap ω =
    sInf {d : ℝ | ∃ F : Set E, Convex.IsFacet (convexHull ℝ (Set.range ω)) F ∧
      ∃ i : ι, ω i ∉ F ∧ d = Metric.infDist (ω i) (affineSpan ℝ F : Set E)} := by rfl
/-- Facet `F` of `convexHull ℝ (Set.range ω)` with `ω i ∉ F` bounds `geomProgFacetGap ω`. -/
theorem geomProgFacetGap_le_infDist {ω : ι → E} {F : Set E}
    (hF : Convex.IsFacet (convexHull ℝ (Set.range ω)) F) {i : ι} (hi : ω i ∉ F) :
    geomProgFacetGap ω ≤ Metric.infDist (ω i) (affineSpan ℝ F : Set E) :=
  geomProgFacetGap_def ω ▸ csInf_le
    ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact Metric.infDist_nonneg⟩ ⟨F, hF, i, hi, rfl⟩
end FacetGapDef
/-! ### Smooth Convexity, Conjugate Domain, and Minimum-Norm Dual Point -/
section PropGeometric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private lemma inner_le_of_mem_convexHull_range {ι : Type*} {ω : ι → E} {x : E} {B : ℝ}
    (hB : ∀ i : ι, ⟪ω i, x⟫_ℝ ≤ B) {p : E} (hp : p ∈ convexHull ℝ (Set.range ω)) :
    ⟪p, x⟫_ℝ ≤ B := by
  refine convexHull_min (s := Set.range ω) (t := {q : E | ⟪q, x⟫_ℝ ≤ B})
    (by rintro _ ⟨i, rfl⟩; exact hB i) (fun a ha b hb u v hu hv huv ↦ ?_) hp
  simp only [mem_ofPred_eq] at ha hb ⊢; rw [inner_add_left, real_inner_smul_left,
    real_inner_smul_left]
  linarith [mul_le_mul_of_nonneg_left ha hu, mul_le_mul_of_nonneg_left hb hv,
    show u * B + v * B = B by rw [← add_mul, huv, one_mul]]
private lemma quad_upper_of_deriv2_le {φ φ' φ'' : ℝ → ℝ} {C : ℝ}
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : ∀ t, HasDerivAt φ' (φ'' t) t)
    (hC : ∀ t, φ'' t ≤ C) : φ 1 ≤ φ 0 + φ' 0 + C / 2 := by
  let ψ (t : ℝ) : ℝ := φ t - t * φ' 0 - C / 2 * t ^ 2
  let ψ' (t : ℝ) : ℝ := φ' t - φ' 0 - C * t
  have hψ : ∀ t, HasDerivAt ψ (ψ' t) t := fun t ↦
    ((hφ t).sub (by simpa using (hasDerivAt_id t).mul_const (φ' 0))).sub
      (((hasDerivAt_pow 2 t).const_mul (C / 2)).congr_deriv (by ring))
  have hψ' : ∀ t, HasDerivAt ψ' (φ'' t - C) t := fun t ↦
    ((hφ' t).sub_const (φ' 0)).sub (by simpa using (hasDerivAt_id t).const_mul C)
  have ha : Antitone ψ' := antitone_of_deriv_nonpos (fun t ↦ (hψ' t).differentiableAt)
    fun t ↦ by rw [(hψ' t).deriv]; linarith [hC t]
  have h10 : ψ 1 ≤ ψ 0 := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t _ ↦ (hψ t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hψ t).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [interior_Ici] at ht; rw [(hψ t).deriv]; linarith [ha ht.le, show ψ' 0 = 0 by simp [ψ']])
    (le_rfl : (0 : ℝ) ∈ Ici 0) (zero_le_one : (1 : ℝ) ∈ Ici 0) zero_le_one
  dsimp only [ψ] at h10; linarith
variable {ι : Type*} [Fintype ι] [Nonempty ι]
private lemma hasFDerivAt_geomProgObj_innerSL {c : ι → ℝ} (hc : ∀ i, 0 < c i) (ω : ι → E)
    (x : E) : HasFDerivAt (geomProgObj c ω)
      (innerSL ℝ (∑ i : ι, (c i * Real.exp ⟪ω i, x⟫_ℝ / geomProgExpSum c ω x) • ω i)) x := by
  have hsum : HasFDerivAt (geomProgExpSum c ω)
      (∑ i : ι, (c i * Real.exp ⟪ω i, x⟫_ℝ) • innerSL ℝ (ω i)) x := by
    rw [geomProgExpSum_def]; exact HasFDerivAt.fun_sum fun i _ ↦
      (((innerSL ℝ (ω i)).hasFDerivAt (x := x)).exp.const_mul (c i)).congr_fderiv
        (by ext v; simp [mul_assoc])
  rw [geomProgObj_def]; refine (hsum.log (geomProgExpSum_pos hc ω x).ne').congr_fderiv ?_
  ext v; simp only [smul_apply, sum_apply, innerSL_apply_apply, smul_eq_mul, sum_inner,
    real_inner_smul_left, Finset.mul_sum, geomProgExpSum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma geomProgObj_tangent_and_quad_bounds {c : ι → ℝ} (hc : ∀ i, 0 < c i) (ω : ι → E)
    (x y : E) :
    let g := ∑ i : ι, (c i * Real.exp ⟪ω i, x⟫_ℝ / geomProgExpSum c ω x) • ω i
    geomProgObj c ω x + ⟪g, y - x⟫_ℝ ≤ geomProgObj c ω y ∧ geomProgObj c ω y ≤
      geomProgObj c ω x + ⟪g, y - x⟫_ℝ + geomProgLipschitz ω / 2 * ‖y - x‖ ^ 2 := by
  intro g; set d := y - x; set M := geomProgLipschitz ω * ‖d‖ ^ 2
  let w (t : ℝ) (i : ι) : ℝ := c i * Real.exp ⟪ω i, x + t • d⟫_ℝ / geomProgExpSum c ω (x + t • d)
  let φ (t : ℝ) : ℝ := geomProgObj c ω (x + t • d)
  let φ' (t : ℝ) : ℝ := ∑ i : ι, w t i * ⟪ω i, d⟫_ℝ
  let φ'' (t : ℝ) : ℝ := (∑ i : ι, w t i * ⟪ω i, d⟫_ℝ ^ 2) - φ' t ^ 2
  have hφ : ∀ t, HasDerivAt φ (φ' t) t := fun t ↦ by
    have hl : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add x
    refine ((hasFDerivAt_geomProgObj_innerSL hc ω (x + t • d)).comp_hasDerivAt t hl).congr_deriv ?_
    simp only [innerSL_apply_apply, sum_inner, real_inner_smul_left, φ', w]
  have hφ' : ∀ t, HasDerivAt φ' (φ'' t) t := fun t ↦ by
    have hlin : ∀ i : ι, HasDerivAt (fun s : ℝ ↦ ⟪ω i, x + s • d⟫_ℝ) ⟪ω i, d⟫_ℝ t := fun i ↦ by
      rw [show (fun s : ℝ ↦ ⟪ω i, x + s • d⟫_ℝ) = fun s ↦ ⟪ω i, x⟫_ℝ + s * ⟪ω i, d⟫_ℝ by
        ext s; rw [inner_add_right, real_inner_smul_right]]
      simpa using ((hasDerivAt_id t).mul_const ⟪ω i, d⟫_ℝ).const_add ⟪ω i, x⟫_ℝ
    have hnum : HasDerivAt (fun s : ℝ ↦ ∑ i : ι, c i * Real.exp ⟪ω i, x + s • d⟫_ℝ * ⟪ω i, d⟫_ℝ)
        (∑ i : ι, c i * Real.exp ⟪ω i, x + t • d⟫_ℝ * ⟪ω i, d⟫_ℝ ^ 2) t :=
      HasDerivAt.fun_sum fun i _ ↦
        (((hlin i).exp.const_mul (c i)).mul_const ⟪ω i, d⟫_ℝ).congr_deriv (by ring)
    have hden : HasDerivAt (fun s : ℝ ↦ geomProgExpSum c ω (x + s • d))
        (∑ i : ι, c i * Real.exp ⟪ω i, x + t • d⟫_ℝ * ⟪ω i, d⟫_ℝ) t := by
      simp only [geomProgExpSum_apply]
      exact HasDerivAt.fun_sum fun i _ ↦ ((hlin i).exp.const_mul (c i)).congr_deriv (by ring)
    have hpos := (geomProgExpSum_pos hc ω (x + t • d)).ne'
    rw [show φ' = fun s : ℝ ↦ (∑ i : ι, c i * Real.exp ⟪ω i, x + s • d⟫_ℝ * ⟪ω i, d⟫_ℝ) /
        geomProgExpSum c ω (x + s • d) by
      ext s; dsimp only [φ', w]; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine (hnum.div hden hpos).congr_deriv ?_
    have hwm : ∀ f : ι → ℝ, ∑ i : ι, w t i * f i =
        (∑ i : ι, c i * Real.exp ⟪ω i, x + t • d⟫_ℝ * f i) / geomProgExpSum c ω (x + t • d) :=
      fun f ↦ by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [w]; ring
    dsimp only [φ'', φ']; rw [hwm (fun i ↦ ⟪ω i, d⟫_ℝ ^ 2), hwm (fun i ↦ ⟪ω i, d⟫_ℝ)]
    field_simp [hpos]
  have h2 : ∀ t, 0 ≤ φ'' t ∧ φ'' t ≤ M := fun t ↦ by
    have hZ := geomProgExpSum_pos hc ω (x + t • d)
    have hwnn (i : ι) : 0 ≤ w t i := div_nonneg (mul_nonneg (hc i).le (Real.exp_nonneg _)) hZ.le
    have hw1 : ∑ i : ι, w t i = 1 := by
      dsimp only [w]; rw [← Finset.sum_div, ← geomProgExpSum_apply, div_self hZ.ne']
    have hvar : ∑ i : ι, w t i * (⟪ω i, d⟫_ℝ - φ' t) ^ 2 = φ'' t := by
      calc ∑ i : ι, w t i * (⟪ω i, d⟫_ℝ - φ' t) ^ 2
          = ∑ i : ι, (w t i * ⟪ω i, d⟫_ℝ ^ 2 - 2 * φ' t * (w t i * ⟪ω i, d⟫_ℝ) +
              φ' t ^ 2 * w t i) := Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ i : ι, w t i * ⟪ω i, d⟫_ℝ ^ 2) - 2 * φ' t * φ' t + φ' t ^ 2 * ∑ i : ι, w t i := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = φ'' t := by rw [hw1]; dsimp only [φ'']; ring
    refine ⟨hvar ▸ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hwnn i) (sq_nonneg _), ?_⟩
    have hsle : ∑ i : ι, w t i * ⟪ω i, d⟫_ℝ ^ 2 ≤ M := by
      calc ∑ i : ι, w t i * ⟪ω i, d⟫_ℝ ^ 2
          ≤ ∑ i : ι, w t i * M := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (by
              have hcs : ⟪ω i, d⟫_ℝ ^ 2 ≤ ‖ω i‖ ^ 2 * ‖d‖ ^ 2 := by
                rw [← mul_pow]; exact sq_le_sq.mpr (by simpa only [abs_of_nonneg (mul_nonneg
                  (norm_nonneg _) (norm_nonneg _))] using abs_real_inner_le_norm (ω i) d)
              exact hcs.trans (mul_le_mul_of_nonneg_right (le_geomProgLipschitz ω i)
                (sq_nonneg ‖d‖))) (hwnn i)
        _ = M := by rw [← Finset.sum_mul, hw1, one_mul]
    dsimp only [φ'']; linarith [sq_nonneg (φ' t)]
  have hlo := quad_upper_of_deriv2_le (fun t ↦ (hφ t).neg) (fun t ↦ (hφ' t).neg)
    fun t ↦ neg_nonpos.mpr (h2 t).1
  have hhi := quad_upper_of_deriv2_le hφ hφ' fun t ↦ (h2 t).2
  have hM : M / 2 = geomProgLipschitz ω / 2 * ‖y - x‖ ^ 2 := by dsimp [M, d]; ring
  have hφ'0 : φ' 0 = ⟪g, y - x⟫_ℝ := by simp [φ', w, g, sum_inner, real_inner_smul_left, d]
  simp only [Pi.neg_apply, show φ 0 = geomProgObj c ω x by simp [φ],
    show φ 1 = geomProgObj c ω y by simp [φ, d], hφ'0] at hlo hhi
  exact ⟨by linarith, by linarith⟩
/-- Global Fréchet differentiability of `geomProgObj c ω` when `c > 0`. -/
theorem differentiable_geomProgObj {c : ι → ℝ} (hc : ∀ i, 0 < c i) (ω : ι → E) :
    Differentiable ℝ (geomProgObj c ω) := fun x ↦
  (hasFDerivAt_geomProgObj_innerSL hc ω x).differentiableAt
/-- Global convexity of the geometric programming objective `geomProgObj c ω` on `E`. -/
theorem convexOn_geomProgObj {c : ι → ℝ} (hc : ∀ i, 0 < c i) (ω : ι → E) :
    ConvexOn ℝ univ (geomProgObj c ω) :=
  (convexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
    fun x _ ↦ (hasFDerivAt_geomProgObj_innerSL hc ω x).hasFDerivWithinAt).mpr
    fun x _ y _ ↦ (geomProgObj_tangent_and_quad_bounds hc ω y x).1
/-- Upper bound `f⋆(p) ≤ -log c_min` on the Newton polytope `convexHull ℝ (Set.range ω)`. -/
theorem fenchelConjugate_geomProgObj_le {c : ι → ℝ} (hc : ∀ i, 0 < c i) {ω : ι → E} {p : E}
    (hp : p ∈ convexHull ℝ (Set.range ω)) :
    TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (geomProgObj c ω z : EReal)) p ≤
      ((-Real.log (geomProgMinWeight c) : ℝ) : EReal) := by
  refine TauCeti.fenchelConjugate_le (innerₗ E) fun x ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : ι ↦ ⟪ω i, x⟫_ℝ)
    Finset.univ_nonempty
  have hp_le := inner_le_of_mem_convexHull_range (fun i ↦ hi₀ i (Finset.mem_univ i)) hp
  have hexp_le : geomProgMinWeight c * Real.exp ⟪p, x⟫_ℝ ≤ geomProgExpSum c ω x :=
    geomProgExpSum_apply c ω x ▸ (mul_le_mul (geomProgMinWeight_le c i₀)
      (Real.exp_le_exp.mpr hp_le) (Real.exp_nonneg _) (hc i₀).le).trans
      (Finset.single_le_sum (f := fun i ↦ c i * Real.exp ⟪ω i, x⟫_ℝ)
        (fun i _ ↦ mul_nonneg (hc i).le (Real.exp_nonneg _)) (Finset.mem_univ i₀))
  have hlog := Real.log_le_log (mul_pos (geomProgMinWeight_pos hc) (Real.exp_pos _)) hexp_le
  rw [Real.log_mul (geomProgMinWeight_pos hc).ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  rw [geomProgObj_apply]; linarith
private lemma geomProgObj_sub_inner_eq_log_sum {c : ι → ℝ} (hc : ∀ i, 0 < c i) (ω : ι → E)
    (p x : E) :
    geomProgObj c ω x - ⟪p, x⟫_ℝ = Real.log (∑ i : ι, c i * Real.exp ⟪ω i - p, x⟫_ℝ) := by
  have hsum : ∑ i : ι, c i * Real.exp ⟪ω i - p, x⟫_ℝ =
      geomProgExpSum c ω x * Real.exp (-⟪p, x⟫_ℝ) := by
    rw [geomProgExpSum_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sub_left, sub_eq_add_neg, Real.exp_add]; ring
  rw [hsum, Real.log_mul (geomProgExpSum_pos hc ω x).ne' (Real.exp_pos _).ne', Real.log_exp,
    geomProgObj_apply, sub_eq_add_neg]

section CompletePropGeometric
variable [CompleteSpace E]
/-- Explicit gradient witness for `geomProgObj c ω` at `x`. -/
theorem hasGradientAt_geomProgObj {c : ι → ℝ} (hc : ∀ i, 0 < c i) (ω : ι → E) (x : E) :
    HasGradientAt (geomProgObj c ω)
      (∑ i : ι, (c i * Real.exp ⟪ω i, x⟫_ℝ / geomProgExpSum c ω x) • ω i) x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hasFDerivAt_geomProgObj_innerSL hc ω x)
/-- Softmax-weighted exponent formula for `gradient (geomProgObj c ω) x`. -/
theorem gradient_geomProgObj {c : ι → ℝ} (hc : ∀ i, 0 < c i) (ω : ι → E) (x : E) :
    gradient (geomProgObj c ω) x =
      ∑ i : ι, (c i * Real.exp ⟪ω i, x⟫_ℝ / geomProgExpSum c ω x) • ω i :=
  (hasGradientAt_geomProgObj hc ω x).gradient
/-- Quadratic smoothness upper bound on `geomProgObj c ω` with constant `geomProgLipschitz ω`. -/
theorem geomProgObj_quad_upper {c : ι → ℝ} (hc : ∀ i, 0 < c i) (ω : ι → E) (x y : E) :
    geomProgObj c ω y ≤ geomProgObj c ω x + ⟪gradient (geomProgObj c ω) x, y - x⟫_ℝ +
      geomProgLipschitz ω / 2 * ‖y - x‖ ^ 2 :=
  gradient_geomProgObj hc ω x ▸ (geomProgObj_tangent_and_quad_bounds hc ω x y).2
/-- Global `L_Ω`-Lipschitz gradient property of `geomProgObj c ω` for all exponent families `ω`. -/
theorem hasLipschitzGrad_geomProgObj {c : ι → ℝ} (hc : ∀ i, 0 < c i) (ω : ι → E) :
    TauCeti.HasLipschitzGrad (geomProgLipschitz ω) (geomProgObj c ω)
      (gradient (geomProgObj c ω)) := by
  by_cases hL : 0 < geomProgLipschitz ω
  · exact (isSmoothConvex_of_quad_upper hL (differentiable_geomProgObj hc ω)
      (convexOn_geomProgObj hc ω) (geomProgObj_quad_upper hc ω)).hasLipschitzGrad
  · have hL0 := le_antisymm (not_lt.mp hL) (geomProgLipschitz_nonneg ω)
    have hω0 : ∀ i : ι, ω i = 0 := fun i ↦ norm_eq_zero.mp
      (sq_eq_zero_iff.mp (le_antisymm (hL0 ▸ le_geomProgLipschitz ω i) (sq_nonneg _)))
    rw [TauCeti.hasLipschitzGrad_def, hL0]
    exact ⟨le_rfl, fun x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (differentiable_geomProgObj hc ω x).hasGradientAt,
      fun x y ↦ by simp [gradient_geomProgObj hc ω, hω0]⟩
/-- `L_Ω`-smooth convexity of `geomProgObj c ω` whenever `0 < geomProgLipschitz ω`. -/
theorem isSmoothConvex_geomProgObj {c : ι → ℝ} (hc : ∀ i, 0 < c i) {ω : ι → E}
    (hL : 0 < geomProgLipschitz ω) : IsSmoothConvex (geomProgLipschitz ω) (geomProgObj c ω) :=
  isSmoothConvex_iff.mpr ⟨hL, convexOn_geomProgObj hc ω, hasLipschitzGrad_geomProgObj hc ω⟩
private lemma isSmoothConvex_max_one_geomProgObj {c : ι → ℝ} (hc : ∀ i, 0 < c i) (ω : ι → E) :
    IsSmoothConvex (max (geomProgLipschitz ω) 1) (geomProgObj c ω) :=
  isSmoothConvex_iff.mpr ⟨lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    convexOn_geomProgObj hc ω, (hasLipschitzGrad_geomProgObj hc ω).mono (le_max_left _ _)⟩
/-- Effective domain `dualDomain (geomProgObj c ω)` equals `convexHull ℝ (Set.range ω)`. -/
theorem dualDomain_geomProgObj {c : ι → ℝ} (hc : ∀ i, 0 < c i) (ω : ι → E) :
    dualDomain (geomProgObj c ω) = convexHull ℝ (Set.range ω) := by
  refine Subset.antisymm (fun p hp ↦ ?_) fun p hp ↦ mem_dualDomain_iff.mpr
    (ne_top_of_le_ne_top (EReal.coe_ne_top _) (fenchelConjugate_geomProgObj_le hc hp))
  by_contra hp_not; have hcomp := Set.Finite.isCompact_convexHull ℝ (Set.finite_range ω)
  obtain ⟨f, u, hfu, hub⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hcomp.isClosed hp_not
  let d : E := -(InnerProductSpace.toDual ℝ E).symm f
  have hd : ∀ q : E, ⟪d, q⟫_ℝ = -f q := fun q ↦ by simp [d, InnerProductSpace.toDual_symm_apply]
  have hgap : 0 < ⟪d, p⟫_ℝ - (-u) := by rw [hd p]; linarith
  have hq_le : ∀ i : ι, ⟪ω i, d⟫_ℝ ≤ -u := fun i ↦ by
    rw [real_inner_comm, hd]; linarith [hub (ω i) (subset_convexHull ℝ _ ⟨i, rfl⟩)]
  refine (mem_dualDomain_iff.mp hp) ((EReal.eq_top_iff_forall_lt _).mpr fun M ↦ ?_)
  have hsum_pos : 0 < ∑ i : ι, c i := Finset.sum_pos (fun i _ ↦ hc i) Finset.univ_nonempty
  let t : ℝ := max 1 ((M + 1 + Real.log (∑ i : ι, c i)) / (⟪d, p⟫_ℝ - (-u)))
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ht_ge : M + 1 + Real.log (∑ i : ι, c i) ≤ t * (⟪d, p⟫_ℝ - (-u)) :=
    (div_le_iff₀ hgap).mp (le_max_right _ _)
  have hexp_sum : geomProgExpSum c ω (t • d) ≤ (∑ i : ι, c i) * Real.exp (t * (-u)) := by
    rw [geomProgExpSum_apply, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hc i).le
    rw [real_inner_smul_right]; exact mul_le_mul_of_nonneg_left (hq_le i) ht_pos.le
  have hlog := Real.log_le_log (geomProgExpSum_pos hc ω (t • d)) hexp_sum
  rw [Real.log_mul hsum_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hval_lt : M < ⟪p, t • d⟫_ℝ - geomProgObj c ω (t • d) := by
    rw [real_inner_smul_right, real_inner_comm d p, geomProgObj_apply]; linarith
  refine (EReal.coe_lt_coe_iff.mpr hval_lt).trans_le ?_
  rw [TauCeti.fenchelConjugate_apply, EReal.coe_sub, real_inner_comm _ p, ← innerₗ_apply_apply]
  exact le_iSup (fun z : E ↦ ((innerₗ E z p : ℝ) : EReal) - (geomProgObj c ω z : EReal)) (t • d)
/-- Global dual upper bound `f⋆ ≤ -log c_min` for geometric programming. -/
theorem hasDualUpperBound_geomProgObj {c : ι → ℝ} (hc : ∀ i, 0 < c i) (ω : ι → E) :
    HasDualUpperBound (geomProgObj c ω) (-Real.log (geomProgMinWeight c)) := by
  rw [hasDualUpperBound_iff, dualDomain_geomProgObj hc ω]; intro p hp
  have hle := fenchelConjugate_geomProgObj_le hc hp
  rwa [← EReal.coe_le_coe_iff,
    TauCeti.coe_toReal_fenchelConjugate_coe (ne_top_of_le_ne_top (EReal.coe_ne_top _) hle)]
/-- `minNormPoint (geomProgObj c ω)` lies in the Newton polytope `convexHull ℝ (Set.range ω)`. -/
theorem minNormPoint_geomProgObj_mem {c : ι → ℝ} (hc : ∀ i, 0 < c i) (ω : ι → E) :
    minNormPoint (geomProgObj c ω) ∈ convexHull ℝ (Set.range ω) := by
  have hmem := (isSmoothConvex_max_one_geomProgObj hc ω).minNormPoint_mem_closure
  rwa [dualDomain_geomProgObj hc ω,
    (Set.Finite.isCompact_convexHull ℝ (Set.finite_range ω)).isClosed.closure_eq] at hmem
/-- `minNormPoint (geomProgObj c ω)` minimizes norm over `convexHull ℝ (Set.range ω)`. -/
theorem norm_minNormPoint_geomProgObj_le {c : ι → ℝ} (hc : ∀ i, 0 < c i) (ω : ι → E) {q : E}
    (hq : q ∈ convexHull ℝ (Set.range ω)) : ‖minNormPoint (geomProgObj c ω)‖ ≤ ‖q‖ :=
  (isSmoothConvex_max_one_geomProgObj hc ω).norm_minNormPoint_le_of_mem
    ((dualDomain_geomProgObj hc ω).symm ▸ hq)
/-- `geomProgObj c ω` always attains its minimum-norm dual point inside `dualDomain`. -/
theorem hasMinNormPoint_geomProgObj {c : ι → ℝ} (hc : ∀ i, 0 < c i) (ω : ι → E) :
    HasMinNormPoint (geomProgObj c ω) := by
  rw [hasMinNormPoint_iff, dualDomain_geomProgObj hc ω]; exact minNormPoint_geomProgObj_mem hc ω
/-- `geomProgObj c ω` is bounded below if and only if its minimum-norm dual point is `0`. -/
theorem bddBelow_geomProgObj_iff {c : ι → ℝ} (hc : ∀ i, 0 < c i) (ω : ι → E) :
    BddBelow (Set.range (geomProgObj c ω)) ↔ minNormPoint (geomProgObj c ω) = 0 := by
  refine ⟨fun h ↦
    ((isSmoothConvex_max_one_geomProgObj hc ω).minNormPoint_eq_zero_of_bddBelow h).1, fun h0 ↦ ?_⟩
  have hb := (hasMinNormPoint_iff_bddBelow_shiftedObj (geomProgObj c ω)).mp
    (hasMinNormPoint_geomProgObj hc ω)
  rwa [show shiftedObj (geomProgObj c ω) = geomProgObj c ω by ext x; simp [shiftedObj_apply, h0]]
    at hb
/-- For `p ∈ convexHull ℝ (Set.range ω)`, `x ↦ geomProgObj c ω x - ⟪p, x⟫_ℝ` is bounded below. -/
theorem bddBelow_geomProgObj_sub_inner {c : ι → ℝ} (hc : ∀ i, 0 < c i) {ω : ι → E} {p : E}
    (hp : p ∈ convexHull ℝ (Set.range ω)) :
    BddBelow (Set.range fun x ↦ geomProgObj c ω x - ⟪p, x⟫_ℝ) := by
  have hp_dom : p ∈ dualDomain (geomProgObj c ω) := (dualDomain_geomProgObj hc ω).symm ▸ hp
  refine ⟨-((TauCeti.fenchelConjugate (innerₗ E)
    (fun z ↦ (geomProgObj c ω z : EReal)) p).toReal), fun _ ⟨x, hx⟩ ↦ ?_⟩
  have hnn := dualDivReal_nonneg hp_dom x; rw [dualDivReal_def] at hnn; linarith
end CompletePropGeometric
end PropGeometric

/-! ### Facet Gap Positivity and Newton-Polytope Diameter-Suboptimality Trade-Off -/

section PolytopePrelims
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma sub_mem_vectorSpan_of_mem_affineSpan {s : Set E} {a b : E}
    (ha : a ∈ affineSpan ℝ s) (hb : b ∈ affineSpan ℝ s) : a - b ∈ vectorSpan ℝ s := by
  simpa only [direction_affineSpan, vsub_eq_sub] using AffineSubspace.vsub_mem_direction ha hb
private lemma add_mem_affineSpan_of_mem_vectorSpan {s : Set E} {a v : E}
    (ha : a ∈ affineSpan ℝ s) (hv : v ∈ vectorSpan ℝ s) : a + v ∈ affineSpan ℝ s :=
  add_comm a v ▸ vadd_eq_add v a ▸
    AffineSubspace.vadd_mem_of_mem_direction (by rwa [direction_affineSpan]) ha
private lemma exists_pos_forall_lt_of_affine {α : Type*} (K : Finset α) (g : α → (E →ᴬ[ℝ] ℝ))
    (y v : E) (hy : ∀ j ∈ K, g j y < 0) : ∃ ε : ℝ, 0 < ε ∧ ∀ j ∈ K, g j (y + ε • v) < 0 := by
  have hev : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), ∀ j ∈ K, g j (y + ε • v) < 0 :=
    (Filter.eventually_all_finset K).mpr fun j hj ↦ (((g j).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).continuousAt
        (x := (0 : ℝ))).eventually_lt continuousAt_const (by simpa using hy j hj)
  obtain ⟨ε, hε, hlt⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
    (hev.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨ε, mem_Ioi.mp hε, hlt⟩
private lemma affineDim_convexHull_eq (s : Set E) :
    Convex.affineDim (convexHull ℝ s) = Convex.affineDim s := by
  rw [Convex.affineDim_eq_finrank_direction_affineSpan,
    Convex.affineDim_eq_finrank_direction_affineSpan, affineSpan_convexHull]
private lemma span_sub_eq_vectorSpan {ι : Type*} (ω : ι → E) {p : E}
    (hp : p ∈ convexHull ℝ (Set.range ω)) :
    Submodule.span ℝ (Set.range fun i : ι ↦ ω i - p) = vectorSpan ℝ (convexHull ℝ (Set.range ω)) ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : ι ↦ ω i - p)) =
        Convex.affineDim (Set.range ω) := by
  set P := convexHull ℝ (Set.range ω); set W := Submodule.span ℝ (Set.range fun i : ι ↦ ω i - p)
  have hvec_eq : vectorSpan ℝ P = vectorSpan ℝ (Set.range ω) := by
    rw [← direction_affineSpan, ← direction_affineSpan, affineSpan_convexHull]
  have hW_le : W ≤ vectorSpan ℝ P := Submodule.span_le.mpr
    (by rintro _ ⟨i, rfl⟩; exact vsub_mem_vectorSpan ℝ (subset_convexHull ℝ _ ⟨i, rfl⟩) hp)
  have hvec_le : vectorSpan ℝ (Set.range ω) ≤ W := by
    rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    simpa only [SetLike.mem_coe, vsub_eq_sub, sub_sub_sub_cancel_right] using W.sub_mem
      (Submodule.subset_span (s := Set.range fun k : ι ↦ ω k - p) ⟨i, rfl⟩)
      (Submodule.subset_span (s := Set.range fun k : ι ↦ ω k - p) ⟨j, rfl⟩)
  have hW_eq : W = vectorSpan ℝ P := le_antisymm hW_le (hvec_eq ▸ hvec_le)
  exact ⟨hW_eq, by rw [hW_eq, hvec_eq, Convex.affineDim_def]⟩
private lemma isPolytope_convexHull_range {ι : Type*} [Finite ι] (ω : ι → E) :
    Convex.IsPolytope (convexHull ℝ (Set.range ω)) := by
  classical
  let _ := Fintype.ofFinite ι; exact Convex.isPolytope_iff.mpr
    ⟨Finset.univ.image ω, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩
private theorem isFace_active_row_local {M : Set E} (g : E →ᴬ[ℝ] ℝ) (hM : ∀ y ∈ M, g y ≤ 0) :
    Convex.IsFace M {y ∈ M | g y = 0} := by
  rintro ⟨x₀, hx₀M, hx₀eq⟩; refine ⟨g.contLinear, ?_⟩
  have hv : ∀ z : E, g z = g.contLinear z + g 0 := fun z ↦ by
    have h := g.contLinear_apply_vsub z 0; simp only [vsub_eq_sub, sub_zero] at h; linarith
  ext y; exact and_congr_right fun hyM ↦ ⟨fun hgy z hzM ↦ by linarith [hM z hzM, hv z, hv y],
    fun hmax ↦ by linarith [hM y hyM, hmax x₀ hx₀M, hv x₀, hv y]⟩
private lemma finite_facetGapSet {ι : Type*} [Finite ι] (ω : ι → E) :
    {d : ℝ | ∃ F : Set E, Convex.IsFacet (convexHull ℝ (Set.range ω)) F ∧
      ∃ i : ι, ω i ∉ F ∧ d = Metric.infDist (ω i) (affineSpan ℝ F : Set E)}.Finite := by
  have hf : {F : Set E | Convex.IsFacet (convexHull ℝ (Set.range ω)) F}.Finite :=
    (isPolytope_convexHull_range ω).finite_faces.subset fun _ hF ↦ (Convex.isFacet_iff.mp hF).1
  refine (hf.biUnion fun F _ ↦ (Set.finite_univ (α := ι)).image
    fun i ↦ Metric.infDist (ω i) (affineSpan ℝ F : Set E)).subset ?_
  rintro _ ⟨F, hF, i, _, rfl⟩; exact mem_biUnion hF ⟨i, mem_univ i, rfl⟩
end PolytopePrelims

section PolytopeFacetGap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
section FiniteIndexFacetGap
variable {ι : Type*} [Finite ι] [Nonempty ι]
private lemma isCompactPolyhedron_convexHull_range (ω : ι → E) :
    Convex.IsCompactPolyhedron (convexHull ℝ (Set.range ω)) :=
  let ⟨i₀⟩ := ‹Nonempty ι›; Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
    ⟨⟨ω i₀, subset_convexHull ℝ _ ⟨i₀, rfl⟩⟩, isPolytope_convexHull_range ω⟩
private lemma infDist_facet_pos {ω : ι → E} {F : Set E}
    (hF : Convex.IsFacet (convexHull ℝ (Set.range ω)) F) {i : ι} (hi : ω i ∉ F) :
    0 < Metric.infDist (ω i) (affineSpan ℝ F : Set E) := by
  obtain ⟨hFface, hFne, hFP, -⟩ := Convex.isFacet_iff.mp hF
  rcases ((isCompactPolyhedron_convexHull_range ω).isFace_tfae hFne).out 1 3 |>.mp hFface with
    rfl | ⟨l, c₀, hl_ne, _, hFeq⟩
  · exact False.elim (hFP rfl)
  · rw [ContinuousLinearMap.frontier_supportingHalfspace hl_ne] at hFeq
    let H := (AffineSubspace.mk' c₀ (⊥ : Submodule ℝ ℝ)).comap l.toLinearMap.toAffineMap
    have hFs : F ⊆ (H : Set E) := fun x hx ↦ by
      rw [hFeq] at hx; simpa [H, AffineSubspace.coe_comap, sub_eq_zero] using hx.2
    refine ((AffineSubspace.isClosed_of_finiteDimensional (affineSpan ℝ F)).notMem_iff_infDist_pos
      (hFne.mono (subset_affineSpan ℝ F))).mp fun hmem ↦ hi (hFeq ▸
        ⟨subset_convexHull ℝ _ ⟨i, rfl⟩, ?_⟩)
    simpa [H, AffineSubspace.coe_comap, sub_eq_zero] using (affineSpan_le.mpr hFs hmem : ω i ∈ H)
/-- When `1 ≤ Convex.affineDim (Set.range ω)`, `geomProgFacetGap ω` is attained at a facet. -/
theorem exists_eq_geomProgFacetGap {ω : ι → E} (hm : 1 ≤ Convex.affineDim (Set.range ω)) :
    ∃ F : Set E, Convex.IsFacet (convexHull ℝ (Set.range ω)) F ∧
      ∃ i : ι, ω i ∉ F ∧ geomProgFacetGap ω = Metric.infDist (ω i) (affineSpan ℝ F : Set E) := by
  set P := convexHull ℝ (Set.range ω); have hP := isPolytope_convexHull_range ω
  obtain ⟨i₀⟩ := ‹Nonempty ι›; have hPne : P.Nonempty := ⟨ω i₀, subset_convexHull ℝ _ ⟨i₀, rfl⟩⟩
  obtain ⟨v, hv_ext⟩ : (P.extremePoints ℝ).Nonempty := by
    by_contra hemp; have hPeq := hP.convexHull_extremePoints
    rw [not_nonempty_iff_eq_empty.mp hemp, convexHull_empty] at hPeq; exact hPne.ne_empty hPeq
  have hv_face : Convex.IsFace P {v} := (Convex.minimalFace_eq_singleton_iff hP hv_ext.1).mpr
    hv_ext ▸ Convex.isFace_minimalFace hP hv_ext.1
  have hv_ne : ({v} : Set E) ≠ P := fun heq ↦ by
    have hd := congrArg Convex.affineDim heq
    rw [Convex.affineDim_singleton, affineDim_convexHull_eq] at hd; omega
  obtain ⟨F, hFfacet, -⟩ := Convex.exists_isFacet_superset hP hv_face (singleton_nonempty v) hv_ne
  obtain ⟨hFface, _, hFP, -⟩ := Convex.isFacet_iff.mp hFfacet
  obtain ⟨i₁, hi₁⟩ : ∃ i : ι, ω i ∉ F := by
    by_contra hall; push Not at hall; exact hFP (Subset.antisymm hFface.subset
      (convexHull_min (by rintro _ ⟨i, rfl⟩; exact hall i) (hFface.convex hP.convex)))
  exact geomProgFacetGap_def ω ▸
    (finite_facetGapSet ω).isCompact.sInf_mem ⟨_, F, hFfacet, i₁, hi₁, rfl⟩
/-- Strict positivity of `geomProgFacetGap ω` when `1 ≤ Convex.affineDim (Set.range ω)`. -/
theorem geomProgFacetGap_pos {ω : ι → E} (hm : 1 ≤ Convex.affineDim (Set.range ω)) :
    0 < geomProgFacetGap ω := by
  obtain ⟨F, hF, i, hi, heq⟩ := exists_eq_geomProgFacetGap hm; exact heq ▸ infDist_facet_pos hF hi
end FiniteIndexFacetGap
private lemma irredundant_row_facet_and_span {n : ℕ} {P : Set E} {J : Finset (Fin n)}
    {g : Fin n → (E →ᴬ[ℝ] ℝ)} (hPJ : P = {x | x ∈ affineSpan ℝ P ∧ ∀ j ∈ J, g j x ≤ 0})
    {p₀ : E} (hp₀P : p₀ ∈ P) (hp₀_lt : ∀ j ∈ J, g j p₀ < 0) {j₀ : Fin n} (hj₀ : j₀ ∈ J)
    (hz_ex : ∃ z ∈ affineSpan ℝ P, (∀ j ∈ J.erase j₀, g j z ≤ 0) ∧ 0 < g j₀ z) :
    Convex.IsFacet P {x ∈ P | g j₀ x = 0} ∧
      (g j₀).contLinear.toLinearMap.domRestrict (vectorSpan ℝ P) ≠ 0 ∧
      {z ∈ affineSpan ℝ P | g j₀ z = 0} ⊆ (affineSpan ℝ {x ∈ P | g j₀ x = 0} : Set E) := by
  classical
  let W := vectorSpan ℝ P; obtain ⟨z, hzA, hzerase, hgj₀z_pos⟩ := hz_ex
  have hdenom : 0 < g j₀ z - g j₀ p₀ := by linarith [hp₀_lt j₀ hj₀]
  let t : ℝ := (-g j₀ p₀) / (g j₀ z - g j₀ p₀); let y : E := AffineMap.lineMap p₀ z t
  have ht_pos : 0 < t := div_pos (by linarith [hp₀_lt j₀ hj₀]) hdenom
  have ht_lt1 : t < 1 := by dsimp [t]; rw [div_lt_one hdenom]; linarith
  have hyA : y ∈ affineSpan ℝ P := AffineMap.lineMap_mem t (subset_affineSpan ℝ P hp₀P) hzA
  have hgy : ∀ j : Fin n, g j y = (1 - t) * g j p₀ + t * g j z := fun j ↦ by
    change (g j).toAffineMap (AffineMap.lineMap p₀ z t) = _
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]; rfl
  have hgy₀ : g j₀ y = 0 := by rw [hgy j₀]; dsimp [t]; field_simp; ring
  have hgy_er : ∀ j ∈ J.erase j₀, g j y < 0 := fun j hj ↦ by
    rw [hgy j]; linarith [mul_neg_of_pos_of_neg (sub_pos.mpr ht_lt1)
      (hp₀_lt j (Finset.mem_of_mem_erase hj)),
      mul_nonpos_of_nonneg_of_nonpos ht_pos.le (hzerase j hj)]
  have hyP : y ∈ P := (Set.ext_iff.mp hPJ y).mpr ⟨hyA, fun j hj ↦
    if h : j = j₀ then h ▸ hgy₀.le else (hgy_er j (Finset.mem_erase.mpr ⟨h, hj⟩)).le⟩
  let L : W →ₗ[ℝ] ℝ := (g j₀).contLinear.toLinearMap.domRestrict W
  have hL_ne : L ≠ 0 := fun h0 ↦ by
    have hev := LinearMap.congr_fun h0
      ⟨z - p₀, sub_mem_vectorSpan_of_mem_affineSpan hzA (subset_affineSpan ℝ P hp₀P)⟩
    have hd : (g j₀).contLinear (z - p₀) = g j₀ z - g j₀ p₀ := (g j₀).contLinear_apply_vsub z p₀
    simp only [L, LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe,
      LinearMap.zero_apply] at hev; linarith
  have hspanH : vectorSpan ℝ {x ∈ P | g j₀ x = 0} = (LinearMap.ker L).map W.subtype := by
    refine le_antisymm (by
      rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, haH, b, hbH, rfl⟩
      refine ⟨⟨a - b, vsub_mem_vectorSpan ℝ haH.1 hbH.1⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
      change (g j₀).contLinear (a - b) = 0
      rw [← vsub_eq_sub, (g j₀).contLinear_apply_vsub a b, vsub_eq_sub, haH.2, hbH.2, sub_self]) ?_
    rintro v ⟨⟨v', hv'P⟩, hv'ker, rfl⟩; change (g j₀).contLinear v' = 0 at hv'ker
    obtain ⟨ε, hε_pos, hε_lt⟩ := exists_pos_forall_lt_of_affine (J.erase j₀) g y v' hgy_er
    have hye_eq : g j₀ (y + ε • v') = 0 := by
      have hd := (g j₀).contLinear_apply_vsub (y + ε • v') y
      simp only [vsub_eq_sub, add_sub_cancel_left, map_smul, hv'ker, smul_zero, hgy₀,
        sub_zero] at hd; exact hd.symm
    have hye_H : y + ε • v' ∈ {x ∈ P | g j₀ x = 0} :=
      ⟨(Set.ext_iff.mp hPJ _).mpr ⟨add_mem_affineSpan_of_mem_vectorSpan hyA (W.smul_mem ε hv'P),
        fun j hj ↦ if h : j = j₀ then h ▸ hye_eq.le
          else (hε_lt j (Finset.mem_erase.mpr ⟨h, hj⟩)).le⟩, hye_eq⟩
    simpa [add_sub_cancel_left, inv_smul_smul₀ hε_pos.ne'] using
      (vectorSpan ℝ {x ∈ P | g j₀ x = 0}).smul_mem ε⁻¹ (vsub_mem_vectorSpan ℝ hye_H ⟨hyP, hgy₀⟩)
  refine ⟨Convex.isFacet_iff.mpr
    ⟨isFace_active_row_local (g j₀) (fun q hq ↦ ((Set.ext_iff.mp hPJ q).mp hq).2 j₀ hj₀),
     ⟨y, hyP, hgy₀⟩, fun hHP ↦ (hp₀_lt j₀ hj₀).ne (hHP ▸ hp₀P).2, ?_⟩, hL_ne, ?_⟩
  · rw [Convex.affineDim_def, Convex.affineDim_def, hspanH,
      Submodule.finrank_map_subtype_eq W (LinearMap.ker L)]
    exact Module.Dual.finrank_ker_add_one_of_ne_zero hL_ne
  · rintro q ⟨hqA, hq0⟩
    have hdir : q - y ∈ (affineSpan ℝ {x ∈ P | g j₀ x = 0}).direction := by
      rw [direction_affineSpan, hspanH]
      refine ⟨⟨q - y, sub_mem_vectorSpan_of_mem_affineSpan hqA hyA⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
      change (g j₀).contLinear (q - y) = 0
      rw [← vsub_eq_sub, (g j₀).contLinear_apply_vsub q y, vsub_eq_sub, hq0, hgy₀, sub_self]
    simpa only [SetLike.mem_coe, vadd_eq_add, sub_add_cancel] using
      AffineSubspace.vadd_mem_of_mem_direction hdir (subset_affineSpan ℝ _ ⟨hyP, hgy₀⟩)
private lemma exists_nonneg_comb_card_le_finrank {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {α : Type*} (J₀ : Finset α) (u : α → V) {v : V} {c₀ : α → ℝ}
    (hc₀ : ∀ j ∈ J₀, 0 ≤ c₀ j) (hv : v = ∑ j ∈ J₀, c₀ j • u j) : ∃ S ⊆ J₀, ∃ lam : α → ℝ,
      S.card ≤ Module.finrank ℝ V ∧ (∀ j ∈ S, 0 ≤ lam j) ∧ v = ∑ j ∈ S, lam j • u j := by
  classical
  suffices h : ∀ (k : ℕ) (S : Finset α) (lam : α → ℝ), S.card = k → S ⊆ J₀ →
      (∀ j ∈ S, 0 ≤ lam j) → v = ∑ j ∈ S, lam j • u j → ∃ S' ⊆ J₀, ∃ lam' : α → ℝ,
        S'.card ≤ Module.finrank ℝ V ∧ (∀ j ∈ S', 0 ≤ lam' j) ∧ v = ∑ j ∈ S', lam' j • u j from
    h J₀.card J₀ c₀ rfl Subset.rfl hc₀ hv
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro S lam hcard hSJ₀ hlam hvS
    by_cases hzero : ∃ j ∈ S, lam j = 0
    · obtain ⟨j₀, hj₀S, hj₀0⟩ := hzero
      refine ih (S.erase j₀).card (hcard ▸ Finset.card_erase_lt_of_mem hj₀S) (S.erase j₀) lam rfl
        ((Finset.erase_subset j₀ S).trans hSJ₀) (fun j hj ↦ hlam j (Finset.mem_of_mem_erase hj)) ?_
      rw [hvS, ← Finset.add_sum_erase S (fun j ↦ lam j • u j) hj₀S, hj₀0, zero_smul, zero_add]
    · push Not at hzero
      have hpos : ∀ j ∈ S, 0 < lam j := fun j hj ↦ lt_of_le_of_ne (hlam j hj) (hzero j hj).symm
      by_cases hle : S.card ≤ Module.finrank ℝ V
      · exact ⟨S, hSJ₀, lam, hle, hlam, hvS⟩
      · have hgt : Module.finrank ℝ V < Fintype.card S := by rw [Fintype.card_coe]; omega
        obtain ⟨g₀, hg₀_sum, j₁, hj₁_ne⟩ := Fintype.not_linearIndependent_iff.mp fun hli :
          LinearIndependent ℝ (fun j : S ↦ u j.1) ↦ not_le_of_gt hgt hli.fintype_card_le_finrank
        let g : S → ℝ := if 0 < g₀ j₁ then g₀ else -g₀
        have hg_pos : 0 < g j₁ := by
          dsimp [g]; split_ifs with h1
          exacts [h1, neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h1) hj₁_ne)]
        have hg_sum : ∑ j : S, g j • u j.1 = 0 := by
          dsimp only [g]; split_ifs
          exacts [hg₀_sum, by simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib,
            hg₀_sum, neg_zero]]
        let μ (a : α) : ℝ := if ha : a ∈ S then g ⟨a, ha⟩ else 0
        have hμ_sum : ∑ a ∈ S, μ a • u a = 0 := by
          rw [← Finset.sum_coe_sort S]; simpa only [μ, Finset.coe_mem, ↓reduceDIte] using hg_sum
        obtain ⟨jStar, hjStar_mem, hjStar_min⟩ := Finset.exists_min_image
          (S.filter fun a ↦ 0 < μ a) (fun a ↦ lam a / μ a)
          ⟨j₁.1, Finset.mem_filter.mpr ⟨j₁.2, by simpa [μ, j₁.2] using hg_pos⟩⟩
        obtain ⟨hjStarS, hμ_star⟩ := Finset.mem_filter.mp hjStar_mem
        set θ := lam jStar / μ jStar; have hθ_pos : 0 < θ := div_pos (hpos jStar hjStarS) hμ_star
        let lam' (a : α) : ℝ := lam a - θ * μ a
        have hlam'_nn : ∀ a ∈ S, 0 ≤ lam' a := fun a ha ↦ by
          dsimp only [lam']; by_cases hμa : 0 < μ a
          · linarith [(le_div_iff₀ hμa).mp (hjStar_min a (Finset.mem_filter.mpr ⟨ha, hμa⟩))]
          · linarith [hpos a ha, mul_nonpos_of_nonneg_of_nonpos hθ_pos.le (not_lt.mp hμa)]
        have hv_lam' : v = ∑ a ∈ S, lam' a • u a := by
          rw [show ∑ a ∈ S, lam' a • u a = (∑ a ∈ S, lam a • u a) - θ • ∑ a ∈ S, μ a • u a by
            rw [Finset.smul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by
              dsimp only [lam']; rw [sub_smul, mul_smul], hμ_sum, smul_zero, sub_zero, ← hvS]
        refine ih (S.erase jStar).card (hcard ▸ Finset.card_erase_lt_of_mem hjStarS)
          (S.erase jStar) lam' rfl ((Finset.erase_subset jStar S).trans hSJ₀)
          (fun a ha ↦ hlam'_nn a (Finset.mem_of_mem_erase ha)) ?_
        rw [hv_lam', ← Finset.add_sum_erase S (fun a ↦ lam' a • u a) hjStarS,
          show lam' jStar = 0 by dsimp only [lam', θ]; field_simp [hμ_star.ne']; ring,
          zero_smul, zero_add]
private lemma exists_active_facet_cone_comb {ι : Type*} [Finite ι] (ω : ι → E) (i₀ : ι)
    (z : vectorSpan ℝ (convexHull ℝ (Set.range ω)))
    (hz : ∀ q ∈ convexHull ℝ (Set.range ω), 0 ≤ ⟪(z : E), q - ω i₀⟫_ℝ) :
    let P := convexHull ℝ (Set.range ω)
    ∃ (n : ℕ) (S : Finset (Fin n)) (F : Fin n → Set E) (u : Fin n → vectorSpan ℝ P)
      (lam : Fin n → ℝ), S.card ≤ Module.finrank ℝ (vectorSpan ℝ P) ∧ (∀ j ∈ S, 0 ≤ lam j) ∧
      (∀ j ∈ S, ‖(u j : E)‖ = 1) ∧ z = ∑ j ∈ S, lam j • u j ∧
      (∀ j ∈ S, ∀ q ∈ P, 0 ≤ ⟪(u j : E), q - ω i₀⟫_ℝ) ∧
      (∀ j ∈ S, ∀ q ∈ F j, ⟪(u j : E), q - ω i₀⟫_ℝ = 0) ∧
      (∀ j ∈ S, ∀ i : ι, ω i ∉ F j → geomProgFacetGap ω ≤ ⟪(u j : E), ω i - ω i₀⟫_ℝ) := by
  classical
  have : Nonempty ι := ⟨i₀⟩; intro P; let W := vectorSpan ℝ P; set ω₀ := ω i₀
  have hω₀P : ω₀ ∈ P := subset_convexHull ℝ _ ⟨i₀, rfl⟩
  have hP := isPolytope_convexHull_range ω; have hPcp := isCompactPolyhedron_convexHull_range ω
  obtain ⟨n, g, hPeq⟩ := TauCeti.isConvexPolyhedron_iff.mp hPcp.isConvexPolyhedron
  let I : Finset (Fin n) := Finset.univ.filter fun j ↦ ∃ q ∈ P, g j q < 0
  have hP_I : P = {x | x ∈ affineSpan ℝ P ∧ ∀ j ∈ I, g j x ≤ 0} := by
    ext x; refine ⟨fun hxP ↦ ⟨subset_affineSpan ℝ P hxP,
      fun j _ ↦ (Set.ext_iff.mp hPeq x).mp hxP j⟩, fun ⟨hxA, hI⟩ ↦
        (Set.ext_iff.mp hPeq x).mpr fun j ↦ if hj : j ∈ I then hI j hj else le_of_eq
          (AffineMap.eqOn_affineSpan (f := (g j).toAffineMap) (g := (0 : E →ᵃ[ℝ] ℝ)) (fun q hq ↦
            le_antisymm ((Set.ext_iff.mp hPeq q).mp hq j) (not_lt.mp fun hlt ↦
              hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, q, hq, hlt⟩))) hxA)⟩
  let valid := I.powerset.filter fun J ↦ P = {x | x ∈ affineSpan ℝ P ∧ ∀ j ∈ J, g j x ≤ 0}
  obtain ⟨J, hJvalid, hJmin⟩ := Finset.exists_min_image valid Finset.card
    ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self I, hP_I⟩⟩
  have hJI : J ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hJvalid).1
  have hPJ : P = {x | x ∈ affineSpan ℝ P ∧ ∀ j ∈ J, g j x ≤ 0} := (Finset.mem_filter.mp hJvalid).2
  obtain ⟨p₀, hp₀int⟩ := hPcp.nonempty.intrinsicInterior hP.convex
  have hrow : ∀ j₀ ∈ J, Convex.IsFacet P {x ∈ P | g j₀ x = 0} ∧
      (g j₀).contLinear.toLinearMap.domRestrict W ≠ 0 ∧
      {z ∈ affineSpan ℝ P | g j₀ z = 0} ⊆ (affineSpan ℝ {x ∈ P | g j₀ x = 0} : Set E) :=
    fun j₀ hj₀ ↦ irredundant_row_facet_and_span hPJ (intrinsicInterior_subset hp₀int)
      (fun j hj ↦ ((TauCeti.mem_intrinsicInterior_iff_forall_lt g hPeq).mp hp₀int).2 j
        (Finset.mem_filter.mp (hJI hj)).2) hj₀ (by
      by_contra hall; push Not at hall
      have hv : J.erase j₀ ∈ valid := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset j₀ J).trans hJI),
         Subset.antisymm (fun x hx ↦ ⟨((Set.ext_iff.mp hPJ x).mp hx).1, fun j hj ↦
           ((Set.ext_iff.mp hPJ x).mp hx).2 j (Finset.mem_of_mem_erase hj)⟩) fun x ⟨hxA, hxJ⟩ ↦
           (Set.ext_iff.mp hPJ x).mpr ⟨hxA, fun j hj ↦ if h : j = j₀ then h ▸ hall x hxA hxJ
             else hxJ j (Finset.mem_erase.mpr ⟨h, hj⟩)⟩⟩
      linarith [hJmin (J.erase j₀) hv, Finset.card_erase_lt_of_mem hj₀])
  let v (j : Fin n) : W := (InnerProductSpace.toDual ℝ W).symm (-((g j).contLinear.comp W.subtypeL))
  let r (j : Fin n) : ℝ := if j ∈ J then ‖v j‖ else 1; let u (j : Fin n) : W := (r j)⁻¹ • v j
  have hv_in (j : Fin n) (d : W) : ⟪v j, d⟫_ℝ = -(g j).contLinear (d : E) := by simp [v]
  have hr_pos : ∀ j ∈ J, 0 < r j := fun j hj ↦ by
    simp only [r, hj, ↓reduceIte, norm_pos_iff]; intro hv0; apply (hrow j hj).2.1; ext d
    have h0 : ⟪v j, d⟫_ℝ = 0 := by rw [hv0, inner_zero_left]
    rw [hv_in] at h0; simpa using neg_eq_zero.mp h0
  have hu_norm : ∀ j ∈ J, ‖(u j : E)‖ = 1 := fun j hj ↦ by
    have hr := hr_pos j hj; change ‖u j‖ = 1
    rw [show u j = (r j)⁻¹ • v j from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      show ‖v j‖ = r j by simp [r, hj], inv_mul_cancel₀ hr.ne']
  have hu_lin : ∀ j ∈ J, ∀ d : W, (g j).contLinear (d : E) = -r j * ⟪u j, d⟫_ℝ := fun j hj d ↦ by
    dsimp only [u]; rw [real_inner_smul_left, hv_in]; field_simp [(hr_pos j hj).ne']
  have hu_diff : ∀ j ∈ J, ∀ a ∈ affineSpan ℝ P, ∀ b ∈ affineSpan ℝ P,
      ⟪(u j : E), a - b⟫_ℝ = (g j b - g j a) / r j := fun j hj a ha b hb ↦ by
    let d : W := ⟨a - b, sub_mem_vectorSpan_of_mem_affineSpan ha hb⟩; have hlin := hu_lin j hj d
    have hd : (g j).contLinear (d : E) = g j a - g j b := (g j).contLinear_apply_vsub a b
    rw [hd] at hlin; change ⟪u j, d⟫_ℝ = _; rw [eq_div_iff (hr_pos j hj).ne']; linarith
  let J₀ := J.filter fun j ↦ g j ω₀ = 0; let u₀ : J₀ → W := fun j ↦ u j.1
  have hz_mem : z ∈ Submodule.span (Nonneg ℝ) (Set.range u₀) := by
    rw [← (Submodule.fg_span (Set.finite_range u₀) :
      (PointedCone.hull ℝ (Set.range u₀)).FG).cone_dual_dual_flip_id]
    intro φ hφ; let d : W := (InnerProductSpace.toDual ℝ W).symm φ.toContinuousLinearMap
    have hφ_eq : ∀ y : W, φ y = ⟪d, y⟫_ℝ := fun y ↦ by simp [d]
    obtain ⟨ε, hε, hε_lt⟩ := exists_pos_forall_lt_of_affine (J \ J₀) g ω₀ (d : E) fun j hj ↦
      lt_of_le_of_ne (((Set.ext_iff.mp hPJ ω₀).mp hω₀P).2 j (Finset.mem_sdiff.mp hj).1) fun h0 ↦
        (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1, h0⟩)
    have hqP : ω₀ + ε • (d : E) ∈ P := (Set.ext_iff.mp hPJ _).mpr
      ⟨add_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ P hω₀P) (W.smul_mem ε d.2),
        fun j hjJ ↦ by
          by_cases hj0 : g j ω₀ = 0
          · have hud : 0 ≤ ⟪u j, d⟫_ℝ := by
              rw [real_inner_comm]; simpa [u₀] using
                (hφ_eq (u₀ ⟨j, Finset.mem_filter.mpr ⟨hjJ, hj0⟩⟩)).symm ▸
                  hφ (Submodule.subset_span ⟨⟨j, Finset.mem_filter.mpr ⟨hjJ, hj0⟩⟩, rfl⟩)
            have hd := (g j).contLinear_apply_vsub (ω₀ + ε • (d : E)) ω₀
            simp only [vsub_eq_sub, add_sub_cancel_left, map_smul, hj0, sub_zero,
              smul_eq_mul, hu_lin j hjJ d] at hd
            linarith [mul_nonpos_of_nonneg_of_nonpos hε.le
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hr_pos j hjJ).le) hud)]
          · exact (hε_lt j (Finset.mem_sdiff.mpr
              ⟨hjJ, fun hm ↦ hj0 (Finset.mem_filter.mp hm).2⟩)).le⟩
    have hstat := hz (ω₀ + ε • (d : E)) hqP
    rw [add_sub_cancel_left, real_inner_smul_right, ← Submodule.coe_inner] at hstat
    rw [LinearMap.id_apply, hφ_eq, real_inner_comm]; exact nonneg_of_mul_nonneg_right hstat hε
  obtain ⟨coeff, hcoeff⟩ := (Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)).mp hz_mem
  let c₀ (j : Fin n) : ℝ := if hj : j ∈ J₀ then (coeff ⟨j, hj⟩ : ℝ) else 0
  obtain ⟨S, hSJ₀, lam, hS_card, hlam_nn, hcomb_S⟩ := exists_nonneg_comb_card_le_finrank J₀ u
    (v := z) (c₀ := c₀) (fun j hj ↦ by simp [c₀, hj, (coeff ⟨j, hj⟩).2]) (by
      rw [← Finset.sum_coe_sort J₀]
      simpa only [c₀, u₀, Finset.coe_mem, ↓reduceDIte, Nonneg.coe_smul] using hcoeff.symm)
  have hSJ : ∀ j ∈ S, j ∈ J ∧ g j ω₀ = 0 := fun j hj ↦ Finset.mem_filter.mp (hSJ₀ hj)
  refine ⟨n, S, fun j ↦ {x ∈ P | g j x = 0}, u, lam, hS_card, hlam_nn,
    fun j hj ↦ hu_norm j (hSJ j hj).1, hcomb_S,
    fun j hj q hq ↦ by
      rw [hu_diff j (hSJ j hj).1 q (subset_affineSpan ℝ P hq) ω₀ (subset_affineSpan ℝ P hω₀P),
        (hSJ j hj).2]
      exact div_nonneg (by linarith [((Set.ext_iff.mp hPJ q).mp hq).2 j (hSJ j hj).1])
        (hr_pos j (hSJ j hj).1).le,
    fun j hj q hq ↦ by
      rw [hu_diff j (hSJ j hj).1 q (subset_affineSpan ℝ P hq.1) ω₀ (subset_affineSpan ℝ P hω₀P),
        hq.2, (hSJ j hj).2, sub_self, zero_div], fun j hj i hi ↦ ?_⟩
  obtain ⟨hjJ, hω₀0⟩ := hSJ j hj; have hωP : ω i ∈ P := subset_convexHull ℝ _ ⟨i, rfl⟩
  have hω_lt : g j (ω i) < 0 := lt_of_le_of_ne (((Set.ext_iff.mp hPJ (ω i)).mp hωP).2 j hjJ)
    fun h0 ↦ hi ⟨hωP, h0⟩
  set t := ⟪(u j : E), ω i - ω₀⟫_ℝ
  have ht_eq : t = (-g j (ω i)) / r j := by
    simpa [t, hω₀0] using hu_diff j hjJ (ω i) (subset_affineSpan ℝ P hωP) ω₀
      (subset_affineSpan ℝ P hω₀P)
  have ht_pos : 0 < t := ht_eq ▸ div_pos (neg_pos.mpr hω_lt) (hr_pos j hjJ)
  let z' : E := ω i - t • (u j : E)
  have hzA : z' ∈ affineSpan ℝ P := by
    simpa only [z', sub_eq_add_neg] using add_mem_affineSpan_of_mem_vectorSpan
      (subset_affineSpan ℝ P hωP) (W.neg_mem (W.smul_mem t (u j).2))
  have hz0 : g j z' = 0 := by
    have hd := hu_diff j hjJ z' hzA (ω i) (subset_affineSpan ℝ P hωP)
    have hun : ⟪(u j : E), (u j : E)⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hu_norm j hjJ, one_pow]
    rw [show z' - ω i = -(t • (u j : E)) by dsimp [z']; abel, inner_neg_right,
      real_inner_smul_right, hun, mul_one, ht_eq, neg_div, neg_neg,
      div_left_inj₀ (hr_pos j hjJ).ne'] at hd; linarith
  have hdist : dist (ω i) z' = t := by
    rw [dist_eq_norm]; simp [z', sub_sub_cancel, norm_smul, abs_of_nonneg ht_pos.le, hu_norm j hjJ]
  exact (geomProgFacetGap_le_infDist (hrow j hjJ).1 hi).trans
    ((Metric.infDist_le_dist_of_mem ((hrow j hjJ).2.2 ⟨hzA, hz0⟩)).trans_eq hdist)
end PolytopeFacetGap
section DiameterTradeoff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [Nonempty ι]
private lemma geomProgObj_sub_inner_starProjection {c : ι → ℝ} (hc : ∀ i, 0 < c i) (ω : ι → E)
    (p x : E) :
    let W := Submodule.span ℝ (Set.range fun i : ι ↦ ω i - p)
    geomProgObj c ω (W.starProjection x) - ⟪p, W.starProjection x⟫_ℝ =
      geomProgObj c ω x - ⟪p, x⟫_ℝ := by
  intro W; rw [geomProgObj_sub_inner_eq_log_sum hc ω p (W.starProjection x),
    geomProgObj_sub_inner_eq_log_sum hc ω p x]
  refine congrArg Real.log (Finset.sum_congr rfl fun i _ ↦ ?_); congr 2
  have h0 := (Submodule.mem_orthogonal' W _).mp (Submodule.sub_starProjection_mem_orthogonal x)
    (ω i - p) (Submodule.subset_span ⟨i, rfl⟩)
  rw [real_inner_comm, inner_sub_right] at h0; linarith
/-- **Newton-polytope diameter-suboptimality trade-off**: for `0 < δ < 2 * geomProgBeta c` and
`p ∈ convexHull ℝ (Set.range ω)`, some `w ∈ W` satisfies the norm and `f_p`-suboptimality bounds. -/
theorem exists_geomProg_diameter_bound {c : ι → ℝ} (hc : ∀ i, 0 < c i) (ω : ι → E) {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ : δ < 2 * geomProgBeta c) {p : E} (hp : p ∈ convexHull ℝ (Set.range ω)) :
    ∃ w ∈ Submodule.span ℝ (Set.range fun i : ι ↦ ω i - p),
      ‖w‖ ≤ (Convex.affineDim (Set.range ω) : ℝ) / geomProgFacetGap ω *
        Real.log (2 * geomProgBeta c / δ) ∧
      geomProgObj c ω w - ⟪p, w⟫_ℝ ≤ (⨅ x : E, (geomProgObj c ω x - ⟪p, x⟫_ℝ)) + δ := by
  classical
  let P := convexHull ℝ (Set.range ω); let W₀ := Submodule.span ℝ (Set.range fun i : ι ↦ ω i - p)
  let W := vectorSpan ℝ P; set m := Convex.affineDim (Set.range ω)
  let fp (z : E) : ℝ := geomProgObj c ω z - ⟪p, z⟫_ℝ
  obtain ⟨hW_eq_P, hfinrank_W₀⟩ := span_sub_eq_vectorSpan ω hp
  change W₀ = W at hW_eq_P; change Module.finrank ℝ W₀ = m at hfinrank_W₀
  by_cases hm0 : m = 0
  · refine ⟨0, W₀.zero_mem, by simp [hm0], ?_⟩
    have hW_bot : W₀ = ⊥ := Submodule.finrank_eq_zero.mp (hfinrank_W₀.trans hm0)
    have hconst : ∀ z : E, fp z = fp 0 := fun z ↦ by
      dsimp only [fp]; rw [geomProgObj_sub_inner_eq_log_sum hc ω p z,
        geomProgObj_sub_inner_eq_log_sum hc ω p 0]
      refine congrArg Real.log (Finset.sum_congr rfl fun i _ ↦ ?_)
      have hi0 : ω i - p = 0 := (Submodule.mem_bot ℝ).mp
        (hW_bot ▸ Submodule.subset_span (R := ℝ) (s := Set.range fun k : ι ↦ ω k - p) ⟨i, rfl⟩)
      simp [hi0]
    have hinf : (⨅ z : E, fp z) = fp 0 := by simp_rw [hconst]; exact ciInf_const
    change fp 0 ≤ (⨅ z : E, fp z) + δ; linarith
  · have hφ_pos : 0 < geomProgFacetGap ω := geomProgFacetGap_pos (Nat.one_le_iff_ne_zero.mpr hm0)
    have hW_finrank : Module.finrank ℝ W = m := hW_eq_P ▸ hfinrank_W₀
    obtain ⟨x₀, hx₀_lt⟩ := exists_lt_of_ciInf_lt
      (show (⨅ z : E, fp z) < (⨅ z : E, fp z) + δ / 2 by linarith)
    set x : E := W₀.starProjection x₀
    let xW : W := ⟨x, hW_eq_P ▸ Submodule.starProjection_apply_mem W₀ x₀⟩
    have hfp_x : fp x = fp x₀ := geomProgObj_sub_inner_starProjection hc ω p x₀
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i : ι ↦ ⟪ω i, x⟫_ℝ)
      Finset.univ_nonempty
    set ω₀ := ω i₀
    obtain ⟨n, S, F, u, lam, hS_card, hlam_nn, hu_norm, hcomb_S, hu_nonneg, hu_zero, hu_gap⟩ :=
      exists_active_facet_cone_comb ω i₀ (-xW) fun q hq ↦ by
        have hle := inner_le_of_mem_convexHull_range (fun i ↦ hi₀_max i (Finset.mem_univ i)) hq
        change 0 ≤ ⟪-x, q - ω₀⟫_ℝ
        rw [inner_neg_left, inner_sub_right, real_inner_comm q x, real_inner_comm ω₀ x]; linarith
    have hx_eq : x = -∑ j ∈ S, lam j • (u j : E) := by
      have hcoe := congrArg Subtype.val hcomb_S
      simp only [Submodule.coe_neg, Submodule.coe_sum, SetLike.val_smul] at hcoe
      exact neg_eq_iff_eq_neg.mp hcoe
    set T := (1 / geomProgFacetGap ω) * Real.log (2 * geomProgBeta c / δ)
    have hT_pos : 0 < T := mul_pos (one_div_pos.mpr hφ_pos) (Real.log_pos ((one_lt_div hδ₀).mpr hδ))
    let μ (j : Fin n) : ℝ := min (lam j) T
    have hμ_nn : ∀ j ∈ S, 0 ≤ μ j := fun j hj ↦ le_min (hlam_nn j hj) hT_pos.le
    set w : E := -∑ j ∈ S, μ j • (u j : E)
    have hw_mem : w ∈ W₀ := hW_eq_P.symm ▸ W.neg_mem (W.sum_mem fun j _ ↦ W.smul_mem (μ j) (u j).2)
    have hw_norm : ‖w‖ ≤ (m : ℝ) / geomProgFacetGap ω * Real.log (2 * geomProgBeta c / δ) := by
      calc ‖w‖ ≤ ∑ j ∈ S, ‖μ j • (u j : E)‖ := (norm_neg _).trans_le (norm_sum_le S _)
        _ = ∑ j ∈ S, μ j := Finset.sum_congr rfl fun j hj ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hμ_nn j hj), hu_norm j hj, mul_one]
        _ ≤ (S.card : ℝ) * T := by
            simpa [Finset.sum_const, nsmul_eq_mul] using
              Finset.sum_le_sum fun j (_ : j ∈ S) ↦ min_le_right (lam j) T
        _ ≤ (m : ℝ) * T := mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (hS_card.trans_eq hW_finrank)) hT_pos.le
        _ = (m : ℝ) / geomProgFacetGap ω * Real.log (2 * geomProgBeta c / δ) := by dsimp [T]; ring
    have hw_sub_x : w - x = ∑ j ∈ S, (lam j - μ j) • (u j : E) := by
      rw [show w = -∑ j ∈ S, μ j • (u j : E) from rfl, hx_eq, sub_neg_eq_add, add_comm,
        ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (sub_smul (lam j) (μ j) (u j : E)).symm
    have hsplit : ∀ q z : E, ⟪q - p, z⟫_ℝ = ⟪q - ω₀, z⟫_ℝ + ⟪ω₀ - p, z⟫_ℝ := fun q z ↦ by
      rw [← inner_add_left, sub_add_sub_cancel]
    have hω₀_w_le : ⟪ω₀ - p, w⟫_ℝ ≤ ⟪ω₀ - p, x⟫_ℝ := by
      suffices h : ⟪ω₀ - p, w - x⟫_ℝ ≤ 0 by rw [inner_sub_right] at h; linarith
      rw [hw_sub_x, inner_sum]; refine Finset.sum_nonpos fun j hj ↦ ?_
      rw [real_inner_smul_right, real_inner_comm, ← neg_sub p ω₀, inner_neg_right]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (min_le_left _ _))
        (neg_nonpos.mpr (hu_nonneg j hj p hp))
    let pred (i : ι) : Prop := ∀ j ∈ S, T < lam j → ω i ∈ F j
    have hA_le : ∀ i ∈ Finset.univ.filter pred, ⟪ω i - p, w⟫_ℝ ≤ ⟪ω i - p, x⟫_ℝ := fun i hi ↦ by
      have hiA := (Finset.mem_filter.mp hi).2
      have heq : ⟪ω i - ω₀, w - x⟫_ℝ = 0 := by
        rw [hw_sub_x, inner_sum]; refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [real_inner_smul_right, real_inner_comm]; by_cases hlt : T < lam j
        · rw [hu_zero j hj (ω i) (hiA j hj hlt), mul_zero]
        · rw [show μ j = lam j from min_eq_left (not_lt.mp hlt), sub_self, zero_mul]
      rw [inner_sub_right] at heq; rw [hsplit (ω i) w, hsplit (ω i) x]; linarith
    have hB_le : ∀ i ∈ Finset.univ.filter (fun i ↦ ¬ pred i), Real.exp ⟪ω i - p, w⟫_ℝ ≤
        (δ / (2 * geomProgBeta c)) * Real.exp ⟪ω₀ - p, x⟫_ℝ := fun i hi ↦ by
      have hiB := (Finset.mem_filter.mp hi).2; dsimp only [pred] at hiB; push Not at hiB
      obtain ⟨jStar, hjStarS, hT_lt, hi_not⟩ := hiB
      have hsum_ge : Real.log (2 * geomProgBeta c / δ) ≤
          ∑ j ∈ S, μ j * ⟪(u j : E), ω i - ω₀⟫_ℝ := by
        refine (?_ : _ ≤ μ jStar * ⟪(u jStar : E), ω i - ω₀⟫_ℝ).trans
          (Finset.single_le_sum (fun j hj ↦ mul_nonneg (hμ_nn j hj)
            (hu_nonneg j hj (ω i) (subset_convexHull ℝ _ ⟨i, rfl⟩))) hjStarS)
        rw [show μ jStar = T from min_eq_right hT_lt.le,
          show Real.log (2 * geomProgBeta c / δ) = T * geomProgFacetGap ω by
            dsimp only [T]; field_simp [hφ_pos.ne']]
        exact mul_le_mul_of_nonneg_left (hu_gap jStar hjStarS i hi_not) hT_pos.le
      have hw_tot : ⟪ω i - p, w⟫_ℝ ≤ -Real.log (2 * geomProgBeta c / δ) + ⟪ω₀ - p, x⟫_ℝ := by
        have hw_ev : ⟪ω i - ω₀, w⟫_ℝ = -∑ j ∈ S, μ j * ⟪(u j : E), ω i - ω₀⟫_ℝ := by
          simp only [w, inner_neg_right, inner_sum, real_inner_smul_right, real_inner_comm]
        linarith [hsplit (ω i) w]
      have hexp := Real.exp_le_exp.mpr hw_tot; have hβ_pos := geomProgBeta_pos hc
      rwa [Real.exp_add, Real.exp_neg, Real.exp_log (by positivity), inv_div] at hexp
    set Sx := ∑ k : ι, c k * Real.exp ⟪ω k - p, x⟫_ℝ
    have hSx_pos : 0 < Sx := Finset.sum_pos
      (fun k _ ↦ mul_pos (hc k) (Real.exp_pos _)) Finset.univ_nonempty
    have hA_sum : ∑ i ∈ Finset.univ.filter pred, c i * Real.exp ⟪ω i - p, w⟫_ℝ ≤ Sx :=
      (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (hA_le i hi)) (hc i).le).trans
        (Finset.sum_le_univ_sum_of_nonneg fun k ↦ mul_nonneg (hc k).le (Real.exp_nonneg _))
    have hB_sum : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ pred i), c i * Real.exp ⟪ω i - p, w⟫_ℝ ≤
        (δ / 2) * Sx := by
      have hcmin_le : geomProgMinWeight c * Real.exp ⟪ω₀ - p, x⟫_ℝ ≤ Sx :=
        (mul_le_mul_of_nonneg_right (geomProgMinWeight_le c i₀) (Real.exp_nonneg _)).trans
          (Finset.single_le_sum (f := fun k ↦ c k * Real.exp ⟪ω k - p, x⟫_ℝ)
            (fun k _ ↦ mul_nonneg (hc k).le (Real.exp_nonneg _)) (Finset.mem_univ i₀))
      have hsumc_pos : 0 < ∑ i : ι, c i := Finset.sum_pos (fun i _ ↦ hc i) Finset.univ_nonempty
      have hβ_pos := geomProgBeta_pos hc
      calc ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ pred i), c i * Real.exp ⟪ω i - p, w⟫_ℝ
          ≤ (∑ i ∈ Finset.univ.filter (fun i ↦ ¬ pred i), c i) *
              ((δ / (2 * geomProgBeta c)) * Real.exp ⟪ω₀ - p, x⟫_ℝ) := by
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hB_le i hi) (hc i).le
        _ ≤ (∑ i : ι, c i) * ((δ / (2 * geomProgBeta c)) * Real.exp ⟪ω₀ - p, x⟫_ℝ) :=
            mul_le_mul_of_nonneg_right
              (Finset.sum_le_univ_sum_of_nonneg fun i ↦ (hc i).le) (by positivity)
        _ = (δ / 2) * (geomProgMinWeight c * Real.exp ⟪ω₀ - p, x⟫_ℝ) := by
            rw [geomProgBeta_def]; field_simp [hsumc_pos.ne', (geomProgMinWeight_pos hc).ne']
        _ ≤ (δ / 2) * Sx := mul_le_mul_of_nonneg_left hcmin_le (by positivity)
    have hSw_le : ∑ i : ι, c i * Real.exp ⟪ω i - p, w⟫_ℝ ≤ Real.exp (δ / 2) * Sx := by
      calc ∑ i : ι, c i * Real.exp ⟪ω i - p, w⟫_ℝ
          ≤ (1 + δ / 2) * Sx := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ pred]; linarith
        _ ≤ Real.exp (δ / 2) * Sx := mul_le_mul_of_nonneg_right
            (by simpa [add_comm] using Real.add_one_le_exp (δ / 2)) hSx_pos.le
    have hlog := Real.log_le_log
      (Finset.sum_pos (fun i _ ↦ mul_pos (hc i) (Real.exp_pos _)) Finset.univ_nonempty) hSw_le
    rw [Real.log_mul (Real.exp_pos _).ne' hSx_pos.ne', Real.log_exp,
      ← geomProgObj_sub_inner_eq_log_sum hc ω p w,
      ← geomProgObj_sub_inner_eq_log_sum hc ω p x] at hlog
    refine ⟨w, hw_mem, hw_norm, ?_⟩
    change fp w ≤ (⨅ z : E, fp z) + δ; dsimp only [fp] at hfp_x hx₀_lt ⊢; linarith
/-- Specialization of `exists_geomProg_diameter_bound` to `shiftedObj (geomProgObj c ω)`. -/
theorem exists_geomProg_shiftedObj_diameter_bound {c : ι → ℝ} (hc : ∀ i, 0 < c i) (ω : ι → E)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ : δ < 2 * geomProgBeta c) :
    ∃ w ∈ Submodule.span ℝ (Set.range fun i : ι ↦ ω i - minNormPoint (geomProgObj c ω)),
      ‖w‖ ≤ (Convex.affineDim (Set.range ω) : ℝ) / geomProgFacetGap ω *
        Real.log (2 * geomProgBeta c / δ) ∧
      shiftedObj (geomProgObj c ω) w ≤ (⨅ x : E, shiftedObj (geomProgObj c ω) x) + δ := by
  simpa only [shiftedObj_def] using
    exists_geomProg_diameter_bound hc ω hδ₀ hδ (minNormPoint_geomProgObj_mem hc ω)
end DiameterTradeoff
end Papers.arxiv_2602_08618
end
