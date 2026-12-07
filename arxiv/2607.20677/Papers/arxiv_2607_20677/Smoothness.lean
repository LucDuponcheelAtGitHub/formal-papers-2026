module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Russell Luke, Titus Pinta, Qinyu Yan,
   "First-Order Analysis of Optimization in Uniformly Convex Metric Spaces: Directional
   Subderivatives and Basic Descent", arXiv:2607.20677 (v1), https://arxiv.org/abs/2607.20677.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20677.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Geodesic $C^1$ Calculus and Local $L$-Smoothness

Local smoothness calculus from Section 3.2 of `arXiv:2607.20677v1` (*First-Order Analysis of
Optimization in Uniformly Convex Metric Spaces: Directional Subderivatives and Basic Descent* by
D. Russell Luke, Titus Pinta, and Qinyu Yan), formalized under standard Lean axioms inside
`namespace Papers.arxiv_2607_20677`.

## Main declarations

- **Proposition 3.3 & counterexample**: `IsGeodesicallyC1Along.hasRadialDirDerivAt`,
  `IsGeodesicallyC1Along.deriv_uniqueGeodesic_eq`, `prop33_c1_implies_radialDirDeriv`,
  `prop33_not_isDirDiffAt_counterexample`.
- **Lemma 3.4, geodesic reversal & interior bridge**:
  `IsGeodesicallyC1On.normDirDeriv_geodesic_reversal`,
  `IsGeodesicallyC1On.exists_normDirDeriv_neg_of_mem_geodesicInterior`,
  `HasLocalUniformLipschitzGradOn.abs_sub_dirDeriv_le`,
  `HasLocalUniformLipschitzGradOn.basic_growth_bound`,
  `HasLocalUniformLipschitzGradOn.isLocallyLSmoothOn`,
  `HasLocalUniformLipschitzGradOn.isDirDiffAt_of_mem_nhds`,
  `HasLocalUniformLipschitzGradOn.continuous_dirDeriv_of_mem_nhds`,
  `HasLocalUniformLipschitzGradOn.continuousOn_normDirDeriv_of_mem_nhds`,
  `HasLocalUniformLipschitzGradOn.descentSetOn_eq_smoothDescentSetOn`.
- **Example 3.5**: `example35Fn`, `example35_properties`.

## Source correspondence

In `LukPinYan_arxiv.tex` (`arXiv:2607.20677v1`):
- Proposition 3.3, Eq. (21) (lines 523–544):
  `IsGeodesicallyC1Along.hasRadialDirDerivAt`, `IsGeodesicallyC1Along.deriv_uniqueGeodesic_eq`,
  `prop33_c1_implies_radialDirDeriv`.
- Lemma 3.4, Eq. (25) (lines 563–595):
  `IsGeodesicallyC1On.normDirDeriv_geodesic_reversal`,
  `HasLocalUniformLipschitzGradOn.abs_sub_dirDeriv_le`,
  `HasLocalUniformLipschitzGradOn.basic_growth_bound`,
  `HasLocalUniformLipschitzGradOn.isLocallyLSmoothOn`.
- Example 3.5 (lines 596–606): `example35Fn`, `example35_properties`.

## Formalization notes

One statement-level refinement relative to `arXiv:2607.20677v1` is accompanied by a compiling
Euclidean counterexample and documented under `## Formalization Notes` in
`Papers/arxiv_2607_20677/README.md`:
- In Proposition 3.3, `C(G) ∩ C^1(γ_{[x,y]})` gives radial
  directional differentiability (`HasRadialDirDerivAt`), whereas full `IsDirDiffAt` fails without
  uniform control across nearby directions (`prop33_not_isDirDiffAt_counterexample`; interior
  `IsDirDiffAt` holds under `HasLocalUniformLipschitzGradOn` in
  `HasLocalUniformLipschitzGradOn.isDirDiffAt_of_mem_nhds`).
-/

public section

namespace Papers.arxiv_2607_20677

open Filter Metric Set
open scoped Topology ENNReal

section Euc2Helpers

private lemma euc2_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by ext i; fin_cases i <;> assumption

private lemma euc2_dist_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v = Real.sqrt ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma euc2_abs_fst_sub_le_dist (u v : EuclideanSpace ℝ (Fin 2)) :
    |u 0 - v 0| ≤ dist u v := by
  rw [euc2_dist_eq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

private lemma euc2_dist_toLp_fst_eq (a b₁ b₂ : ℝ) :
    dist (WithLp.toLp 2 ![a, b₁]) (WithLp.toLp 2 ![a, b₂]) = |b₁ - b₂| := by
  rw [euc2_dist_eq]; simp [Real.sqrt_sq_eq_abs]

end Euc2Helpers

/-! ### 1. Geodesic $C^1$ Calculus and Proposition 3.3 -/

section Prop33

variable {G : Type*} [MetricSpace G] [IsUniquelyGeodesicSpace G]

private lemma ofEndpoint_self_eq_trivial (x : G) :
    CenteredGeodesic.ofEndpoint x x = CenteredGeodesic.trivial x := by ext; simp

private lemma hasDerivWithinAt_Ioi_of_Icc {g : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivWithinAt g d (Icc 0 1) 0) : HasDerivWithinAt g d (Ioi 0) 0 :=
  hd.mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self)

/-- Right-hand differentiability of `t ↦ f (γ t)` at `t = 0` implies radial directional
differentiability of `ofRealFn f` along `γ` with `dirDeriv (ofRealFn f) x γ = d`. -/
theorem hasRadialDirDerivAt_of_hasDerivWithinAt_Ioi {f : G → ℝ} {x : G}
    {γ : CenteredGeodesic G x} {d : ℝ}
    (hd : HasDerivWithinAt (fun t ↦ f (γ t)) d (Ioi 0) 0) :
    HasRadialDirDerivAt (ofRealFn f) x γ ∧ dirDeriv (ofRealFn f) x γ = d := by
  have htend : Tendsto (diffQuotient (ofRealFn f) x γ) (𝓝[>] (0 : ℝ)) (𝓝 (d : EReal)) := by
    refine ((continuous_coe_real_ereal.tendsto d).comp
      ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).1 hd)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
    dsimp only [Function.comp_apply]
    rw [diffQuotient_ofRealFn, slope_def_field, γ.apply_zero, sub_zero]
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hsub : geodesicSubslope (ofRealFn f) x γ = (d : EReal) := by
    rw [geodesicSubslope_def]; exact htend.liminf_eq
  have hsup : geodesicSuperslope (ofRealFn f) x γ = (d : EReal) := by
    rw [geodesicSuperslope_def]; exact htend.limsup_eq
  refine ⟨?_, ?_⟩
  · rw [hasRadialDirDerivAt_iff, effDom_ofRealFn, hsup, hsub]
    exact ⟨mem_univ x, rfl, EReal.coe_ne_bot d, EReal.coe_ne_top d⟩
  · rw [dirDeriv_def, hsub, EReal.toReal_coe]

/-- Any real-valued function is $C^1$ along the trivial constant geodesic at `x`. -/
theorem isGeodesicallyC1Along_trivial (f : G → ℝ) (x : G) :
    IsGeodesicallyC1Along f (CenteredGeodesic.trivial x) := by
  rw [isGeodesicallyC1Along_iff]
  exact (contDiffOn_const (c := f x)).congr fun t ht ↦ by rw [CenteredGeodesic.trivial_apply x ht]

private lemma hasDerivWithinAt_trivial_zero (f : G → ℝ) (x : G) :
    HasDerivWithinAt (fun t ↦ f (CenteredGeodesic.trivial x t)) 0 (Ioi 0) 0 := by
  refine (hasDerivWithinAt_const 0 (Ioi 0) (f x)).congr_of_eventuallyEq ?_
    (by rw [(CenteredGeodesic.trivial x).apply_zero])
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [CenteredGeodesic.trivial_apply x ⟨ht.1.le, ht.2.le⟩]

/-- Radial directional differentiability along the trivial geodesic at `x`. -/
theorem hasRadialDirDerivAt_ofRealFn_trivial (f : G → ℝ) (x : G) :
    HasRadialDirDerivAt (ofRealFn f) x (CenteredGeodesic.trivial x) :=
  (hasRadialDirDerivAt_of_hasDerivWithinAt_Ioi (hasDerivWithinAt_trivial_zero f x)).1

/-- Directional derivative along the trivial geodesic at `x` vanishes. -/
@[simp] theorem dirDeriv_ofRealFn_trivial (f : G → ℝ) (x : G) :
    dirDeriv (ofRealFn f) x (CenteredGeodesic.trivial x) = 0 :=
  (hasRadialDirDerivAt_of_hasDerivWithinAt_Ioi (hasDerivWithinAt_trivial_zero f x)).2

/-- Directional derivative from `x` to `x` vanishes. -/
@[simp] theorem dirDeriv_ofEndpoint_self (f : G → ℝ) (x : G) :
    dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x x) = 0 := by
  rw [ofEndpoint_self_eq_trivial, dirDeriv_ofRealFn_trivial]

/-- Normalized directional derivative along the trivial geodesic at `x` vanishes. -/
@[simp] theorem normDirDeriv_trivial (f : G → ℝ) (x : G) :
    normDirDeriv (ofRealFn f) x (CenteredGeodesic.trivial x) = 0 := by
  rw [normDirDeriv_def, dirDeriv_ofRealFn_trivial, zero_div]

/-- Normalized directional derivative from `x` to `x` vanishes. -/
@[simp] theorem normDirDeriv_ofEndpoint_self (f : G → ℝ) (x : G) :
    normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x x) = 0 := by
  rw [ofEndpoint_self_eq_trivial, normDirDeriv_trivial]

/-- If `f` is geodesically $C^1$ along `γ`, then `ofRealFn f` is radially directionally
differentiable at `x` along `γ`. -/
theorem IsGeodesicallyC1Along.hasRadialDirDerivAt {f : G → ℝ} {x : G}
    {γ : CenteredGeodesic G x} (hf : IsGeodesicallyC1Along f γ) :
    HasRadialDirDerivAt (ofRealFn f) x γ :=
  (hasRadialDirDerivAt_of_hasDerivWithinAt_Ioi (hasDerivWithinAt_Ioi_of_Icc
    ((isGeodesicallyC1Along_iff.1 hf).differentiableOn one_ne_zero 0
      (left_mem_Icc.2 zero_le_one)).hasDerivWithinAt)).1

/-- Under `IsGeodesicallyC1Along f γ`, `dirDeriv (ofRealFn f) x γ` equals
`derivWithin (fun t ↦ f (γ t)) (Icc 0 1) 0`. -/
theorem IsGeodesicallyC1Along.dirDeriv_eq_derivWithin {f : G → ℝ} {x : G}
    {γ : CenteredGeodesic G x} (hf : IsGeodesicallyC1Along f γ) :
    dirDeriv (ofRealFn f) x γ = derivWithin (fun t ↦ f (γ t)) (Icc 0 1) 0 :=
  (hasRadialDirDerivAt_of_hasDerivWithinAt_Ioi (hasDerivWithinAt_Ioi_of_Icc
    ((isGeodesicallyC1Along_iff.1 hf).differentiableOn one_ne_zero 0
      (left_mem_Icc.2 zero_le_one)).hasDerivWithinAt)).2

/-- Under `IsGeodesicallyC1Along f γ`, `t ↦ f (γ t)` has derivative `dirDeriv (ofRealFn f) x γ`
within `[0, 1]` at `0`. -/
theorem IsGeodesicallyC1Along.hasDerivWithinAt_Icc_zero {f : G → ℝ} {x : G}
    {γ : CenteredGeodesic G x} (hf : IsGeodesicallyC1Along f γ) :
    HasDerivWithinAt (fun t ↦ f (γ t)) (dirDeriv (ofRealFn f) x γ) (Icc 0 1) 0 := by
  rw [hf.dirDeriv_eq_derivWithin]
  exact ((isGeodesicallyC1Along_iff.1 hf).differentiableOn one_ne_zero 0
    (left_mem_Icc.2 zero_le_one)).hasDerivWithinAt

/-- Under `IsGeodesicallyC1Along f γ`, `t ↦ f (γ t)` has right-hand derivative
`dirDeriv (ofRealFn f) x γ` within `(0, ∞)` at `0`. -/
theorem IsGeodesicallyC1Along.hasDerivWithinAt_Ioi_zero {f : G → ℝ} {x : G}
    {γ : CenteredGeodesic G x} (hf : IsGeodesicallyC1Along f γ) :
    HasDerivWithinAt (fun t ↦ f (γ t)) (dirDeriv (ofRealFn f) x γ) (Ioi 0) 0 :=
  hasDerivWithinAt_Ioi_of_Icc hf.hasDerivWithinAt_Icc_zero

/-- Suffix stability of `IsGeodesicallyC1Along`: if `f` is $C^1$ along `γ_{[x,y]}` and
`t₀ ∈ [0, 1]`, then `f` is $C^1$ along `γ_{[uniqueGeodesic x y t₀, y]}`. -/
theorem IsGeodesicallyC1Along.suffix {f : G → ℝ} {x y : G}
    (hf : IsGeodesicallyC1Along f (CenteredGeodesic.ofEndpoint x y)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    IsGeodesicallyC1Along f (CenteredGeodesic.ofEndpoint (uniqueGeodesic x y t₀) y) := by
  rw [isGeodesicallyC1Along_iff] at hf ⊢
  let φ : ℝ → ℝ := fun t ↦ t₀ + (1 - t₀) * t
  have hφ_c1 : ContDiffOn ℝ 1 φ (Icc 0 1) :=
    ((contDiff_const (c := t₀)).add ((contDiff_const (c := 1 - t₀)).mul contDiff_id)).contDiffOn
  have hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1) := fun t ht ↦
    ⟨by nlinarith [ht₀.1, ht₀.2, ht.1], by nlinarith [ht₀.1, ht₀.2, ht.2]⟩
  refine (hf.comp hφ_c1 hφ_maps).congr fun t ht ↦ ?_
  simp only [Function.comp_apply, φ, CenteredGeodesic.ofEndpoint_apply,
    uniqueGeodesic_suffix x y ht₀ ht]

/-- First identity of Eq. (21): for `t₀ ∈ (0, 1)` and `z = uniqueGeodesic x y t₀`,
`deriv (fun t ↦ f (uniqueGeodesic x y t)) t₀ = dirDeriv (ofRealFn f) z γ_{[z,y]} / (1 - t₀)`. -/
theorem IsGeodesicallyC1Along.deriv_uniqueGeodesic_eq {f : G → ℝ} {x y : G}
    (hf : IsGeodesicallyC1Along f (CenteredGeodesic.ofEndpoint x y)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    deriv (fun t ↦ f (uniqueGeodesic x y t)) t₀ =
      dirDeriv (ofRealFn f) (uniqueGeodesic x y t₀)
        (CenteredGeodesic.ofEndpoint (uniqueGeodesic x y t₀) y) / (1 - t₀) := by
  set z : G := uniqueGeodesic x y t₀
  set g : ℝ → ℝ := fun t ↦ f (uniqueGeodesic x y t)
  have ht₀_cc : t₀ ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.le, ht₀.2.le⟩
  have hg_c1 : ContDiffOn ℝ 1 g (Icc 0 1) := by
    simpa only [isGeodesicallyC1Along_iff, CenteredGeodesic.ofEndpoint_apply] using hf
  have hg_diff : DifferentiableAt ℝ g t₀ :=
    (hg_c1.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds ht₀.1 ht₀.2)
  have hφ : HasDerivAt (fun t : ℝ ↦ t₀ + (1 - t₀) * t) (1 - t₀) 0 := by
    simpa only [zero_add, mul_one] using
      (hasDerivAt_const (0 : ℝ) t₀).fun_add ((hasDerivAt_id' (0 : ℝ)).const_mul (1 - t₀))
  have hg_at : HasDerivAt g (deriv g t₀) (t₀ + (1 - t₀) * (0 : ℝ)) := by
    simpa only [mul_zero, add_zero] using hg_diff.hasDerivAt
  have hcomp_within : HasDerivWithinAt (fun t ↦ f (CenteredGeodesic.ofEndpoint z y t))
      (deriv g t₀ * (1 - t₀)) (Icc 0 1) 0 := by
    refine (hg_at.comp 0 hφ).hasDerivWithinAt.congr (fun t ht ↦ ?_) ?_
    · rw [CenteredGeodesic.ofEndpoint_apply, uniqueGeodesic_suffix x y ht₀_cc ht]; rfl
    · simp [g, z]
  have heq : dirDeriv (ofRealFn f) z (CenteredGeodesic.ofEndpoint z y) = deriv g t₀ * (1 - t₀) :=
    (hasRadialDirDerivAt_of_hasDerivWithinAt_Ioi (hasDerivWithinAt_Ioi_of_Icc hcomp_within)).2
  exact eq_div_of_mul_eq (sub_pos.2 ht₀.2).ne' heq.symm

/-- Second identity of Eq. (21): for `t₀ ∈ (0, 1)` and `z = uniqueGeodesic x y t₀`,
`dirDeriv (ofRealFn f) z γ_{[z,y]} / (1 - t₀) = normDirDeriv (ofRealFn f) z γ_{[z,y]} * dist x y`.
-/
theorem dirDeriv_div_one_sub_eq_normDirDeriv_mul_dist (f : G → ℝ) (x y : G) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    dirDeriv (ofRealFn f) (uniqueGeodesic x y t₀)
        (CenteredGeodesic.ofEndpoint (uniqueGeodesic x y t₀) y) / (1 - t₀) =
      normDirDeriv (ofRealFn f) (uniqueGeodesic x y t₀)
        (CenteredGeodesic.ofEndpoint (uniqueGeodesic x y t₀) y) * dist x y := by
  have ht₀_cc : t₀ ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.le, ht₀.2.le⟩
  rcases eq_or_ne x y with rfl | hxy
  · rw [uniqueGeodesic_self x ht₀_cc, dirDeriv_ofEndpoint_self, zero_div, dist_self, mul_zero]
  · have hd : dist x y ≠ 0 := dist_ne_zero.2 hxy
    have h1t₀ : 1 - t₀ ≠ 0 := (sub_pos.2 ht₀.2).ne'
    rw [normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
      CenteredGeodesic.endpoint_ofEndpoint, dist_uniqueGeodesic_right x y ht₀_cc]
    field_simp

/-- **Proposition 3.3** (Eq. (21)): if
`γ = CenteredGeodesic.ofEndpoint x y` is nontrivial (`x ≠ y`) and `f` is geodesically $C^1$ along
`γ`, then `ofRealFn f` is radially directionally differentiable at `x` along `γ` with `dirDeriv`
equal to the right-hand derivative of `f ∘ γ` at `0`, and at every `t₀ ∈ (0, 1)` the suffix
geodesic from `z := uniqueGeodesic x y t₀` to `y` is nontrivial, $C^1$ for `f`, radially
directionally differentiable, and satisfies Eq. (21). -/
theorem prop33_c1_implies_radialDirDeriv {f : G → ℝ} {x y : G} (hxy : x ≠ y)
    (hf : IsGeodesicallyC1Along f (CenteredGeodesic.ofEndpoint x y)) :
    HasRadialDirDerivAt (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) ∧
      HasDerivWithinAt (fun t ↦ f (uniqueGeodesic x y t))
        (dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y)) (Ioi 0) 0 ∧
      ∀ t₀ ∈ Ioo (0 : ℝ) 1,
        let z := uniqueGeodesic x y t₀
        CenteredGeodesic.ofEndpoint z y ∈ CenteredGeodesic.nontrivialSet z ∧
          IsGeodesicallyC1Along f (CenteredGeodesic.ofEndpoint z y) ∧
          HasRadialDirDerivAt (ofRealFn f) z (CenteredGeodesic.ofEndpoint z y) ∧
          deriv (fun t ↦ f (uniqueGeodesic x y t)) t₀ =
            dirDeriv (ofRealFn f) z (CenteredGeodesic.ofEndpoint z y) / (1 - t₀) ∧
          dirDeriv (ofRealFn f) z (CenteredGeodesic.ofEndpoint z y) / (1 - t₀) =
            normDirDeriv (ofRealFn f) z (CenteredGeodesic.ofEndpoint z y) * dist x y := by
  have hzero : HasDerivWithinAt (fun t ↦ f (uniqueGeodesic x y t))
      (dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y)) (Ioi 0) 0 := by
    simpa only [CenteredGeodesic.ofEndpoint_apply] using hf.hasDerivWithinAt_Ioi_zero
  refine ⟨hf.hasRadialDirDerivAt, hzero, fun t₀ ht₀ ↦ ?_⟩
  dsimp only
  have ht₀_cc : t₀ ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.le, ht₀.2.le⟩
  have hzy_ne : CenteredGeodesic.ofEndpoint (uniqueGeodesic x y t₀) y ∈
      CenteredGeodesic.nontrivialSet (uniqueGeodesic x y t₀) := by
    rw [CenteredGeodesic.mem_nontrivialSet_iff]
    intro heq
    have hd := dist_uniqueGeodesic_right x y ht₀_cc
    have hyz : y = uniqueGeodesic x y t₀ := by
      simpa only [CenteredGeodesic.endpoint_ofEndpoint, CenteredGeodesic.endpoint_trivial] using
        congrArg CenteredGeodesic.endpoint heq
    rw [← hyz, dist_self] at hd
    exact hxy (dist_eq_zero.1 ((mul_eq_zero.1 hd.symm).resolve_left (sub_pos.2 ht₀.2).ne'))
  have h_suf := hf.suffix ht₀_cc
  exact ⟨hzy_ne, h_suf, h_suf.hasRadialDirDerivAt, hf.deriv_uniqueGeodesic_eq ht₀,
    dirDeriv_div_one_sub_eq_normDirDeriv_mul_dist f x y ht₀⟩

/-- Under `IsGeodesicallyC1On U f`, `f` is $C^1$ along every geodesic segment between points of
`U` (including the trivial case `x = y`). -/
theorem IsGeodesicallyC1On.isGeodesicallyC1Along {U : Set G} {f : G → ℝ}
    (hf : IsGeodesicallyC1On U f) {x y : G} (hx : x ∈ U) (hy : y ∈ U) :
    IsGeodesicallyC1Along f (CenteredGeodesic.ofEndpoint x y) := by
  rcases eq_or_ne x y with rfl | hxy
  · rw [ofEndpoint_self_eq_trivial]; exact isGeodesicallyC1Along_trivial f x
  · exact (isGeodesicallyC1On_iff.1 hf).2 x hx y hy hxy

/-- Under `IsGeodesicallyC1On U f`, `ofRealFn f` is radially directionally differentiable along
every geodesic segment with endpoints in `U`. -/
theorem IsGeodesicallyC1On.hasRadialDirDerivAt {U : Set G} {f : G → ℝ}
    (hf : IsGeodesicallyC1On U f) {x y : G} (hx : x ∈ U) (hy : y ∈ U) :
    HasRadialDirDerivAt (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) :=
  (hf.isGeodesicallyC1Along hx hy).hasRadialDirDerivAt

end Prop33

section Prop33Counterexample

private lemma eq_top_of_forall_coe_le {a : EReal} (h : ∀ M : ℝ, (M : EReal) ≤ a) : a = ⊤ := by
  induction a using EReal.rec with
  | bot => exact absurd (h 0) (not_le_of_gt (EReal.bot_lt_coe 0))
  | coe r => have hle := EReal.coe_le_coe_iff.1 (h (r + 1)); linarith
  | top => rfl

/-- **Proposition 3.3 Radial-Only Counterexample**: on `G = EuclideanSpace ℝ (Fin 2)` (`2`-uniformly
convex with `c = 2`), `f v = √|v 1|` is globally continuous and $C^1$ along `γ_{[0, (1, 0)]}`,
yet `ofRealFn f` is *not* directionally differentiable (`IsDirDiffAt`) at `0` in `(1, 0)`. -/
theorem prop33_not_isDirDiffAt_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ Real.sqrt |v 1|
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    CenteredGeodesic.ofEndpoint x y ∈ CenteredGeodesic.nontrivialSet x ∧
      Continuous f ∧
      IsGeodesicallyC1Along f (CenteredGeodesic.ofEndpoint x y) ∧
      ¬ IsDirDiffAt (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) := by
  intro f x y
  have hy1 : y 1 = 0 := rfl
  have hxy : CenteredGeodesic.ofEndpoint x y ∈ CenteredGeodesic.nontrivialSet x := by
    rw [CenteredGeodesic.mem_nontrivialSet_iff]
    intro h
    have h0 := congrArg (fun γ ↦ γ.endpoint 0) h
    simp [x, y] at h0
  have hf_cont : Continuous f :=
    Real.continuous_sqrt.comp (continuous_abs.comp (PiLp.continuous_apply 2 _ 1))
  have hf_c1 : IsGeodesicallyC1Along f (CenteredGeodesic.ofEndpoint x y) := by
    rw [isGeodesicallyC1Along_iff]
    refine (contDiffOn_const (c := (0 : ℝ))).congr fun t ht ↦ ?_
    rw [CenteredGeodesic.ofEndpoint_apply, uniqueGeodesic_eq_lineMap x y ht]
    simp [f, x, hy1]
  refine ⟨hxy, hf_cont, hf_c1, fun hdiff ↦ ?_⟩
  rw [isDirDiffAt_iff] at hdiff
  have hsup_eps (ε : ℝ) (hε : 0 < ε) :
      geodesicSuperslope (ofRealFn f) x (CenteredGeodesic.ofEndpoint x (WithLp.toLp 2 ![1, ε])) =
        ⊤ := by
    set η := CenteredGeodesic.ofEndpoint x (WithLp.toLp 2 ![1, ε])
    refine eq_top_of_forall_coe_le fun M ↦ le_trans ?_
      (geodesicSubslope_le_geodesicSuperslope (ofRealFn f) x η)
    set B : ℝ := max M 1
    have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    rw [geodesicSubslope_def, liminf_eq]
    refine le_sSup ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (div_pos hε (sq_pos_of_pos hB)))] with t ht
    rw [diffQuotient_ofRealFn, CenteredGeodesic.ofEndpoint_apply,
      uniqueGeodesic_eq_lineMap x _ ⟨ht.1.le, ht.2.le.trans (min_le_left _ _)⟩]
    have hfx : f x = 0 := by simp [f, x]
    have hft : f ((1 - t) • x + t • WithLp.toLp 2 ![1, ε]) = Real.sqrt (t * ε) := by
      simp [f, x, abs_of_pos (mul_pos ht.1 hε)]
    rw [hfx, hft, sub_zero, EReal.coe_le_coe_iff]
    have hsq : (B * t) ^ 2 ≤ t * ε := by
      have hmul : B ^ 2 * t ≤ ε :=
        (le_div_iff₀' (sq_pos_of_pos hB)).1 (ht.2.le.trans (min_le_right _ _))
      nlinarith [ht.1]
    exact (le_max_left M 1).trans ((le_div_iff₀ ht.1).2 (Real.le_sqrt_of_sq_le hsq))
  have hsup_top : dirSuperderiv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) = ⊤ := by
    rw [dirSuperderiv_def, limsup_eq, sInf_eq_top]
    intro a ha
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (mem_ofPred.1 ha)
    have hdist : dist (CenteredGeodesic.ofEndpoint x (WithLp.toLp 2 ![1, r / 2]))
        (CenteredGeodesic.ofEndpoint x y) < r := by
      rw [CenteredGeodesic.dist_def, CenteredGeodesic.endpoint_ofEndpoint,
        CenteredGeodesic.endpoint_ofEndpoint]
      change dist (WithLp.toLp 2 ![1, r / 2]) (WithLp.toLp 2 ![1, 0]) < r
      rw [euc2_dist_toLp_fst_eq, sub_zero, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    have hle := hball hdist
    rwa [hsup_eps (r / 2) (half_pos hr), top_le_iff] at hle
  exact (hdiff.2.1 ▸ hdiff.2.2.2) hsup_top

end Prop33Counterexample

/-! ### 2. Geodesic Reversal, Basic Growth Bound (Lemma 3.4), and Interior `IsDirDiffAt` -/

section Lemma34AndBridge

variable {G : Type*} [MetricSpace G]

section UniquelyGeodesic

variable [IsUniquelyGeodesicSpace G]

/-- Geodesic reversal of normalized directional derivatives (Eq. (25)):
along any nontrivial geodesic between `x, y ∈ U` under `IsGeodesicallyC1On U f`, at
`z = γ_{[x,y]}(t₀)` (`t₀ ∈ (0, 1)`), `Df(z)[γ_{[z,x]}] = -Df(z)[γ_{[z,y]}]`. -/
theorem IsGeodesicallyC1On.normDirDeriv_geodesic_reversal {U : Set G} {f : G → ℝ}
    (hf : IsGeodesicallyC1On U f) {x y : G} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    normDirDeriv (ofRealFn f) (uniqueGeodesic x y t₀)
        (CenteredGeodesic.ofEndpoint (uniqueGeodesic x y t₀) x) =
      -normDirDeriv (ofRealFn f) (uniqueGeodesic x y t₀)
        (CenteredGeodesic.ofEndpoint (uniqueGeodesic x y t₀) y) := by
  set z : G := uniqueGeodesic x y t₀
  have hs₀ : 1 - t₀ ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.2 ht₀.2, sub_lt_self 1 ht₀.1⟩
  have hzx : uniqueGeodesic y x (1 - t₀) = z := by
    rw [uniqueGeodesic_symm x y ⟨hs₀.1.le, hs₀.2.le⟩, sub_sub_cancel]
  have hc1_xy := (isGeodesicallyC1On_iff.1 hf).2 x hx y hy hxy
  have hc1_yx := (isGeodesicallyC1On_iff.1 hf).2 y hy x hx hxy.symm
  set g₁ : ℝ → ℝ := fun t ↦ f (uniqueGeodesic x y t)
  set g₂ : ℝ → ℝ := fun s ↦ f (uniqueGeodesic y x s)
  have hg₁_c1 : ContDiffOn ℝ 1 g₁ (Icc 0 1) := by
    simpa only [isGeodesicallyC1Along_iff, CenteredGeodesic.ofEndpoint_apply] using hc1_xy
  have hg₁_diff : DifferentiableAt ℝ g₁ t₀ :=
    (hg₁_c1.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds ht₀.1 ht₀.2)
  have hrev_deriv : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) (1 - t₀) :=
    ((hasDerivAt_const (1 - t₀) (1 : ℝ)).fun_sub (hasDerivAt_id' (1 - t₀))).congr_deriv
      (zero_sub 1)
  have hg₁_at : HasDerivAt g₁ (deriv g₁ t₀) (1 - (1 - t₀)) := by
    rw [sub_sub_cancel]; exact hg₁_diff.hasDerivAt
  have hg₂_at : HasDerivAt g₂ (-deriv g₁ t₀) (1 - t₀) := by
    refine ((hg₁_at.comp (1 - t₀) hrev_deriv).congr_deriv
      (mul_neg_one _)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs₀.1 hs₀.2] with s hs
    simp only [g₁, g₂, Function.comp_apply, uniqueGeodesic_symm x y ⟨hs.1.le, hs.2.le⟩]
  have hd₁ := (hc1_xy.deriv_uniqueGeodesic_eq ht₀).trans
    (dirDeriv_div_one_sub_eq_normDirDeriv_mul_dist f x y ht₀)
  have hd₂ : deriv g₂ (1 - t₀) =
      normDirDeriv (ofRealFn f) z (CenteredGeodesic.ofEndpoint z x) * dist x y := by
    have h := (hc1_yx.deriv_uniqueGeodesic_eq hs₀).trans
      (dirDeriv_div_one_sub_eq_normDirDeriv_mul_dist f y x hs₀)
    dsimp only [g₂]; rwa [hzx, dist_comm y x] at h
  have hrel : deriv g₂ (1 - t₀) = -deriv g₁ t₀ := hg₂_at.deriv
  rw [hd₁, hd₂] at hrel
  exact mul_right_cancel₀ (dist_ne_zero.2 hxy) (by linarith)

/-- If `uniqueGeodesic y z t₀ = x` with `y, z ∈ U`, `y ≠ z`, and `t₀ ∈ (0, 1)`, then
`Df(x)[γ_{[x,z]}] = -Df(x)[γ_{[x,y]}]`. -/
theorem IsGeodesicallyC1On.normDirDeriv_neg_of_uniqueGeodesic_eq {U : Set G} {f : G → ℝ}
    (hf : IsGeodesicallyC1On U f) {x y z : G} (hy : y ∈ U) (hz : z ∈ U) (hyz : y ≠ z)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hxt : uniqueGeodesic y z t₀ = x) :
    normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x z) =
      -normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) := by
  have h := hf.normDirDeriv_geodesic_reversal hy hz hyz ht₀
  rw [hxt] at h; linarith

/-- Extension reversal at a point `x ∈ geodesicInterior U`: for every `y ∈ U` with `y ≠ x`, there
exists `z ∈ U` with `z ≠ x` such that `Df(x)[γ_{[x,z]}] = -Df(x)[γ_{[x,y]}]`. -/
theorem IsGeodesicallyC1On.exists_normDirDeriv_neg_of_mem_geodesicInterior {U : Set G}
    {f : G → ℝ} (hf : IsGeodesicallyC1On U f) {x y : G} (hx : x ∈ geodesicInterior U)
    (hy : y ∈ U) (hyx : y ≠ x) :
    ∃ z ∈ U, z ≠ x ∧
      normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x z) =
        -normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) := by
  obtain ⟨z, hzU, t₀, ht₀, hzx, hzy, hxt⟩ := exists_extension_of_mem_geodesicInterior hx hy hyx
  exact ⟨z, hzU, hzx, hxt ▸ hf.normDirDeriv_geodesic_reversal hzU hy hzy ht₀⟩

/-- Two-sided basic growth bound along geodesics (Lemma 3.4, Eq. (26)):
under `HasLocalUniformLipschitzGradOn U L f`, for all `x, y ∈ U` and `t ∈ [0, 1]`,
`|f(γ_{[x,y]}(t)) - f(x) - t df(x)[γ_{[x,y]}]| ≤ (L / 2) t² d(x, y)²`. -/
theorem HasLocalUniformLipschitzGradOn.abs_sub_dirDeriv_le {U : Set G} {L : ℝ} {f : G → ℝ}
    (hf : HasLocalUniformLipschitzGradOn U L f) {x y : G} (hx : x ∈ U) (hy : y ∈ U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |f (uniqueGeodesic x y t) - f x -
        t * dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y)| ≤
      L / 2 * t ^ 2 * dist x y ^ 2 := by
  rcases eq_or_ne x y with rfl | hxy
  · rw [uniqueGeodesic_self x ht, sub_self, dirDeriv_ofEndpoint_self, mul_zero, sub_zero,
      abs_zero, dist_self]; norm_num
  obtain ⟨_, hf_c1, hlip⟩ := hasLocalUniformLipschitzGradOn_iff.1 hf
  have hseg := (isGeodesicallyC1On_iff.1 hf_c1).2 x hx y hy hxy
  set g : ℝ → ℝ := fun τ ↦ f (uniqueGeodesic x y τ)
  set d₀ : ℝ := dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y)
  have hg_c1 : ContDiffOn ℝ 1 g (Icc 0 1) := by
    simpa only [isGeodesicallyC1Along_iff, CenteredGeodesic.ofEndpoint_apply] using hseg
  have hderiv_bound (τ : ℝ) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
      |deriv g τ - d₀| ≤ L * τ * dist x y ^ 2 := by
    have hdτ := (hseg.deriv_uniqueGeodesic_eq hτ).trans
      (dirDeriv_div_one_sub_eq_normDirDeriv_mul_dist f x y hτ)
    have hd0 : d₀ =
        normDirDeriv (ofRealFn f) (uniqueGeodesic x y 0)
          (CenteredGeodesic.ofEndpoint (uniqueGeodesic x y 0) y) * dist x y := by
      rw [uniqueGeodesic_zero, normDirDeriv_def, CenteredGeodesic.apply_zero,
        CenteredGeodesic.apply_one, CenteredGeodesic.endpoint_ofEndpoint,
        div_mul_cancel₀ _ (dist_ne_zero.2 hxy)]
    have hlipτ := hlip x hx y hy τ ⟨hτ.1.le, hτ.2⟩ 0 ⟨le_rfl, zero_lt_one⟩
    rw [uniqueGeodesic_zero, dist_comm, dist_left_uniqueGeodesic x y ⟨hτ.1.le, hτ.2.le⟩] at hlipτ
    rw [hdτ, hd0, ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]
    calc |normDirDeriv (ofRealFn f) (uniqueGeodesic x y τ)
            (CenteredGeodesic.ofEndpoint (uniqueGeodesic x y τ) y) -
          normDirDeriv (ofRealFn f) (uniqueGeodesic x y 0)
            (CenteredGeodesic.ofEndpoint (uniqueGeodesic x y 0) y)| * dist x y
        ≤ (L * (τ * dist x y)) * dist x y := by
          rw [uniqueGeodesic_zero]; exact mul_le_mul_of_nonneg_right hlipτ dist_nonneg
      _ = L * τ * dist x y ^ 2 := by ring
  let q (τ : ℝ) : ℝ := g τ - g 0 - τ * d₀
  let r (τ : ℝ) : ℝ := L / 2 * τ ^ 2 * dist x y ^ 2
  have hr_cont : ContinuousOn r (Icc 0 1) :=
    ((continuous_const.mul (continuous_pow 2)).mul continuous_const).continuousOn
  have hq_cont : ContinuousOn q (Icc 0 1) :=
    ((hg_c1.continuousOn.sub continuousOn_const).sub
      (continuous_id.mul continuous_const).continuousOn)
  have hq_at (τ : ℝ) (hτ : τ ∈ Ioo (0 : ℝ) 1) : HasDerivAt q (deriv g τ - d₀) τ := by
    have hg_at :=
      ((hg_c1.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hτ.1 hτ.2)).hasDerivAt
    exact ((hg_at.fun_sub (hasDerivAt_const τ (g 0))).fun_sub
      (((hasDerivAt_id' τ).mul_const d₀).congr_deriv (one_mul d₀))).congr_deriv (by ring)
  have hr_at (τ : ℝ) : HasDerivAt r (L * τ * dist x y ^ 2) τ :=
    (((hasDerivAt_pow 2 τ).const_mul (L / 2)).mul_const (dist x y ^ 2)).congr_deriv (by
      push_cast; ring)
  have hanti : AntitoneOn (fun τ ↦ q τ - r τ) (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (hq_cont.sub hr_cont) ?_ ?_
    · rw [interior_Icc]
      exact fun τ hτ ↦ ((hq_at τ hτ).fun_sub (hr_at τ)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro τ hτ
      rw [((hq_at τ hτ).fun_sub (hr_at τ)).deriv]
      linarith [(abs_le.1 (hderiv_bound τ hτ)).2]
  have hmono : MonotoneOn (fun τ ↦ q τ + r τ) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (hq_cont.add hr_cont) ?_ ?_
    · rw [interior_Icc]
      exact fun τ hτ ↦ ((hq_at τ hτ).fun_add (hr_at τ)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro τ hτ
      rw [((hq_at τ hτ).fun_add (hr_at τ)).deriv]
      linarith [(abs_le.1 (hderiv_bound τ hτ)).1]
  have hle_pos := hanti (left_mem_Icc.2 zero_le_one) ht ht.1
  have hge_neg := hmono (left_mem_Icc.2 zero_le_one) ht ht.1
  simp only [q, r, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, show g 0 = f x by simp [g]] at hle_pos hge_neg
  exact abs_le.2 ⟨by dsimp [g, d₀] at hge_neg; linarith, by dsimp [g, d₀] at hle_pos; linarith⟩

/-- **Lemma 3.4** (Eq. (23)): upper basic growth bound along
geodesics under `HasLocalUniformLipschitzGradOn U L f`. -/
theorem HasLocalUniformLipschitzGradOn.basic_growth_bound {U : Set G} {L : ℝ} {f : G → ℝ}
    (hf : HasLocalUniformLipschitzGradOn U L f) {x y : G} (hx : x ∈ U) (hy : y ∈ U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    f (uniqueGeodesic x y t) ≤
      f x + t * dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) +
        L / 2 * t ^ 2 * dist x y ^ 2 := by
  linarith [(abs_le.1 (hf.abs_sub_dirDeriv_le hx hy ht)).2]

/-- Local $L$-smoothness (Eq. (24)) from `HasLocalUniformLipschitzGradOn U L f` at
`t = 1` in Lemma 3.4. -/
theorem HasLocalUniformLipschitzGradOn.isLocallyLSmoothOn {U : Set G} {L : ℝ} {f : G → ℝ}
    (hf : HasLocalUniformLipschitzGradOn U L f) : IsLocallyLSmoothOn U L f := by
  rw [isLocallyLSmoothOn_iff]
  refine ⟨(hasLocalUniformLipschitzGradOn_iff.1 hf).1, fun x hx y hy ↦ ?_⟩
  have hb := hf.basic_growth_bound hx hy (right_mem_Icc.2 zero_le_one)
  rw [uniqueGeodesic_one, one_mul, one_pow, mul_one] at hb
  linarith

end UniquelyGeodesic

section PUniformlyConvexBridge

variable {p c : ℝ} [IsPUniformlyConvexMetricSpace G p c]

private lemma local_trunc_radial_and_uniform_approx {U : Set G} {L ρ : ℝ} {f : G → ℝ} {x : G}
    (hf : HasLocalUniformLipschitzGradOn U L f) (hρ : 0 < ρ) (hball : closedBall x ρ ⊆ U)
    (γ₀ : CenteredGeodesic G x) :
    ∃ lam ∈ Ioo (0 : ℝ) 1, ∃ K > (0 : ℝ),
      (∀ t ∈ Ioo (0 : ℝ) lam, γ₀ t ∈ ball x ρ) ∧
      (∀ γ ∈ ball γ₀ 1, HasRadialDirDerivAt (ofRealFn f) x γ) ∧
      ∀ γ ∈ ball γ₀ 1, ∀ t ∈ Ioo (0 : ℝ) lam,
        |(f (γ t) - f x) / t - dirDeriv (ofRealFn f) x γ| ≤ K * t := by
  obtain ⟨hL, hf_c1, _⟩ := hasLocalUniformLipschitzGradOn_iff.1 hf
  set y₀ : G := γ₀.endpoint
  set M : ℝ := dist x y₀ + 2
  have hM : 0 < M := by positivity
  set lam : ℝ := min (1 / 2) (ρ / (2 * M))
  have hlam0 : 0 < lam := lt_min (by norm_num) (div_pos hρ (by positivity))
  have hlam1 : lam < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hlam_cc : lam ∈ Icc (0 : ℝ) 1 := ⟨hlam0.le, hlam1.le⟩
  have hxU : x ∈ U := hball (mem_closedBall_self hρ.le)
  have h_core (γ : CenteredGeodesic G x) (hγ : γ ∈ ball γ₀ 1) :
      dist x γ.endpoint ≤ M ∧ uniqueGeodesic x γ.endpoint lam ∈ U ∧
        HasRadialDirDerivAt (ofRealFn f) x γ ∧
        dirDeriv (ofRealFn f) x γ =
          dirDeriv (ofRealFn f) x
            (CenteredGeodesic.ofEndpoint x (uniqueGeodesic x γ.endpoint lam)) * (1 / lam) := by
    set y : G := γ.endpoint
    have hyM : dist x y ≤ M := by
      have hd : dist y y₀ < 1 := by simpa only [mem_ball, CenteredGeodesic.dist_def] using hγ
      have htri := dist_triangle x y₀ y; rw [dist_comm y₀ y] at htri; dsimp only [M]; linarith
    set w : G := uniqueGeodesic x y lam
    have hwU : w ∈ U := hball <| by
      rw [mem_closedBall, dist_comm, dist_left_uniqueGeodesic x y hlam_cc]
      have hle := mul_le_mul (min_le_right (1 / 2) (ρ / (2 * M))) hyM dist_nonneg
        (div_pos hρ (by positivity)).le
      have hsimp : (ρ / (2 * M)) * M = ρ / 2 := by field_simp [hM.ne']
      linarith
    have hscale : HasDerivWithinAt (fun s : ℝ ↦ s / lam) (1 / lam) (Ioi 0) 0 := by
      simpa [div_eq_mul_inv] using
        ((hasDerivAt_id' (0 : ℝ)).mul_const lam⁻¹).hasDerivWithinAt (s := Ioi 0)
    have hw_deriv0 :
        HasDerivWithinAt (fun t ↦ f (CenteredGeodesic.ofEndpoint x w t))
          (dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x w)) (Ioi 0)
          ((0 : ℝ) / lam) := by
      simpa only [zero_div] using
        (hf_c1.isGeodesicallyC1Along hxU hwU).hasDerivWithinAt_Ioi_zero
    have hcongr : HasDerivWithinAt (fun s ↦ f (γ s))
        (dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x w) * (1 / lam)) (Ioi 0) 0 := by
      refine (hw_deriv0.comp (0 : ℝ) hscale fun _ hs ↦ div_pos hs hlam0).congr_of_eventuallyEq
        ?_ (by simp [γ.apply_zero, w])
      filter_upwards [Ioo_mem_nhdsGT hlam0] with s hs
      have hτ : s / lam ∈ Icc (0 : ℝ) 1 :=
        ⟨(div_pos hs.1 hlam0).le, (div_le_one hlam0).2 hs.2.le⟩
      change f (γ s) = f ((CenteredGeodesic.ofEndpoint x w) (s / lam))
      rw [show γ s = uniqueGeodesic x y s from rfl, CenteredGeodesic.ofEndpoint_apply,
        uniqueGeodesic_trunc x y hlam_cc hτ, mul_div_cancel₀ _ hlam0.ne']
    exact ⟨hyM, hwU, hasRadialDirDerivAt_of_hasDerivWithinAt_Ioi hcongr⟩
  refine ⟨lam, ⟨hlam0, hlam1⟩, L / 2 * M ^ 2, by positivity, ?_,
    fun γ hγ ↦ (h_core γ hγ).2.2.1, ?_⟩
  · intro t ht
    rw [mem_ball, dist_comm, show γ₀ t = uniqueGeodesic x y₀ t from rfl,
      dist_left_uniqueGeodesic x y₀ ⟨ht.1.le, ht.2.le.trans hlam1.le⟩]
    have hle := mul_le_mul (ht.2.le.trans (min_le_right (1 / 2) (ρ / (2 * M))))
      (show dist x y₀ ≤ M by dsimp only [M]; linarith) dist_nonneg (div_pos hρ (by positivity)).le
    have hsimp : (ρ / (2 * M)) * M = ρ / 2 := by field_simp [hM.ne']
    linarith [half_lt_self hρ]
  · intro γ hγ t ht
    obtain ⟨hyM, hwU, _, hd_rel⟩ := h_core γ hγ
    set y : G := γ.endpoint; set w : G := uniqueGeodesic x y lam; set τ : ℝ := t / lam
    have hτ_cc : τ ∈ Icc (0 : ℝ) 1 := ⟨(div_pos ht.1 hlam0).le, (div_le_one hlam0).2 ht.2.le⟩
    have hbg := hf.abs_sub_dirDeriv_le hxU hwU hτ_cc
    have hw_eq : uniqueGeodesic x w τ = γ t :=
      (uniqueGeodesic_trunc x y hlam_cc hτ_cc).trans (by rw [mul_div_cancel₀ _ hlam0.ne'])
    have htd_eq : τ * dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x w) =
        t * dirDeriv (ofRealFn f) x γ := by rw [hd_rel]; dsimp only [τ]; field_simp [hlam0.ne']
    have hdist_w : τ ^ 2 * dist x w ^ 2 ≤ t ^ 2 * M ^ 2 := by
      rw [dist_left_uniqueGeodesic x y hlam_cc,
        show τ ^ 2 * (lam * dist x y) ^ 2 = t ^ 2 * dist x y ^ 2 by
          dsimp only [τ]; field_simp [hlam0.ne']]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hyM 2) (sq_nonneg t)
    rw [hw_eq, htd_eq] at hbg
    have hbg2 : |f (γ t) - f x - t * dirDeriv (ofRealFn f) x γ| ≤ L / 2 * (t ^ 2 * M ^ 2) :=
      (hbg.trans_eq (mul_assoc _ _ _)).trans
        (mul_le_mul_of_nonneg_left hdist_w (div_nonneg hL.le zero_le_two))
    have hdiv := div_le_div_of_nonneg_right hbg2 ht.1.le
    rw [show |f (γ t) - f x - t * dirDeriv (ofRealFn f) x γ| / t =
        |(f (γ t) - f x) / t - dirDeriv (ofRealFn f) x γ| by
      rw [← abs_of_pos ht.1, ← abs_div, abs_of_pos ht.1, sub_div,
        mul_div_cancel_left₀ _ ht.1.ne']] at hdiv
    exact hdiv.trans_eq (by field_simp [ht.1.ne'])

/-- Continuity of `γ ↦ dirDeriv (ofRealFn f) x γ` on `CenteredGeodesic G x` when
`closedBall x ρ ⊆ U` (`ρ > 0`) under `HasLocalUniformLipschitzGradOn U L f`. -/
theorem HasLocalUniformLipschitzGradOn.continuous_dirDeriv_of_closedBall_subset
    {U : Set G} {L ρ : ℝ} {f : G → ℝ} {x : G}
    (hf : HasLocalUniformLipschitzGradOn U L f) (hρ : 0 < ρ) (hball : closedBall x ρ ⊆ U) :
    Continuous (fun γ : CenteredGeodesic G x ↦ dirDeriv (ofRealFn f) x γ) := by
  rw [continuous_iff_continuousAt]
  intro γ₀
  obtain ⟨lam, hlam, K, hK, hγ₀_ball, _, hunif⟩ :=
    local_trunc_radial_and_uniform_approx (p := p) (c := c) hf hρ hball γ₀
  have hf_cont := (isGeodesicallyC1On_iff.1 (hasLocalUniformLipschitzGradOn_iff.1 hf).2.1).1
  rw [Metric.continuousAt_iff]
  intro ε hε
  set t : ℝ := min (lam / 2) (ε / (4 * K))
  have ht0 : 0 < t := lt_min (half_pos hlam.1) (div_pos hε (by positivity))
  have ht_lam : t < lam := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hlam.1)
  have ht_cc : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht_lam.le.trans hlam.2.le⟩
  have hKt : K * t ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le).trans_eq (by field_simp [hK.ne'])
  have h_eval_cont : Continuous (fun γ : CenteredGeodesic G x ↦ γ t) := by
    have h1 := (IsPUniformlyConvexMetricSpace.continuous_uniqueGeodesic_right (p := p) (c := c) x
      ht_cc).comp (CenteredGeodesic.endpointIsometryEquiv x).continuous
    exact h1.congr fun γ ↦ by
      rw [Function.comp_apply, CenteredGeodesic.endpointIsometryEquiv_apply]
  have hf_at : ContinuousAt f (γ₀ t) := hf_cont.continuousAt <|
    mem_of_superset (ball_mem_nhds (γ₀ t) (sub_pos.2 (mem_ball.1 (hγ₀_ball t ⟨ht0, ht_lam⟩))))
      fun z hz ↦ hball <| by
        rw [mem_closedBall]
        have h1 : dist z (γ₀ t) < ρ - dist (γ₀ t) x := mem_ball.1 hz
        linarith [dist_triangle z (γ₀ t) x]
  have hcomp_at : ContinuousAt (fun γ : CenteredGeodesic G x ↦ f (γ t)) γ₀ :=
    ContinuousAt.comp' (f := fun γ : CenteredGeodesic G x ↦ γ t) hf_at h_eval_cont.continuousAt
  have hQ_at : ContinuousAt (fun γ : CenteredGeodesic G x ↦ (f (γ t) - f x) / t) γ₀ :=
    (hcomp_at.sub continuousAt_const).div_const t
  obtain ⟨δ₁, hδ₁, hQ_close⟩ := Metric.continuousAt_iff.1 hQ_at (ε / 4) (by positivity)
  refine ⟨min 1 δ₁, lt_min zero_lt_one hδ₁, fun {γ} hγ ↦ ?_⟩
  have hb1 := hunif γ (mem_ball.2 (hγ.trans_le (min_le_left _ _))) t ⟨ht0, ht_lam⟩
  have hb0 := hunif γ₀ (mem_ball_self zero_lt_one) t ⟨ht0, ht_lam⟩
  have hq : |(f (γ t) - f x) / t - (f (γ₀ t) - f x) / t| < ε / 4 := by
    simpa only [Real.dist_eq] using hQ_close (hγ.trans_le (min_le_right _ _))
  rw [Real.dist_eq]
  have htri : |dirDeriv (ofRealFn f) x γ - dirDeriv (ofRealFn f) x γ₀| ≤
      |(f (γ t) - f x) / t - dirDeriv (ofRealFn f) x γ| +
        |(f (γ t) - f x) / t - (f (γ₀ t) - f x) / t| +
        |(f (γ₀ t) - f x) / t - dirDeriv (ofRealFn f) x γ₀| := by
    have h1 := abs_add_le (-((f (γ t) - f x) / t - dirDeriv (ofRealFn f) x γ) +
      ((f (γ t) - f x) / t - (f (γ₀ t) - f x) / t))
      ((f (γ₀ t) - f x) / t - dirDeriv (ofRealFn f) x γ₀)
    have h2 := abs_add_le (-((f (γ t) - f x) / t - dirDeriv (ofRealFn f) x γ))
      ((f (γ t) - f x) / t - (f (γ₀ t) - f x) / t)
    rw [abs_neg] at h2
    calc |dirDeriv (ofRealFn f) x γ - dirDeriv (ofRealFn f) x γ₀|
        = |(-((f (γ t) - f x) / t - dirDeriv (ofRealFn f) x γ) +
            ((f (γ t) - f x) / t - (f (γ₀ t) - f x) / t)) +
            ((f (γ₀ t) - f x) / t - dirDeriv (ofRealFn f) x γ₀)| := by ring_nf
      _ ≤ _ := by linarith
  linarith

/-- Full directional differentiability `IsDirDiffAt (ofRealFn f) x γ` in every direction
`γ : CenteredGeodesic G x` when `closedBall x ρ ⊆ U` (`ρ > 0`) under
`HasLocalUniformLipschitzGradOn U L f`. -/
theorem HasLocalUniformLipschitzGradOn.isDirDiffAt_of_closedBall_subset
    {U : Set G} {L ρ : ℝ} {f : G → ℝ} {x : G}
    (hf : HasLocalUniformLipschitzGradOn U L f) (hρ : 0 < ρ) (hball : closedBall x ρ ⊆ U)
    (γ : CenteredGeodesic G x) : IsDirDiffAt (ofRealFn f) x γ := by
  obtain ⟨_, _, _, _, _, hrad, _⟩ :=
    local_trunc_radial_and_uniform_approx (p := p) (c := c) hf hρ hball γ
  have hcont := hf.continuous_dirDeriv_of_closedBall_subset (p := p) (c := c) hρ hball
  have htend : Tendsto (fun η : CenteredGeodesic G x ↦ (dirDeriv (ofRealFn f) x η : EReal))
      (𝓝 γ) (𝓝 (dirDeriv (ofRealFn f) x γ : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp hcont.continuousAt.tendsto
  have hsub : dirSubderiv (ofRealFn f) x γ = (dirDeriv (ofRealFn f) x γ : EReal) := by
    rw [dirSubderiv_def]
    exact (htend.congr' <| by
      filter_upwards [ball_mem_nhds γ zero_lt_one] with η hη
      exact (hrad η hη).geodesicSubslope_eq.symm).liminf_eq
  have hsup : dirSuperderiv (ofRealFn f) x γ = (dirDeriv (ofRealFn f) x γ : EReal) := by
    rw [dirSuperderiv_def]
    exact (htend.congr' <| by
      filter_upwards [ball_mem_nhds γ zero_lt_one] with η hη
      exact (hrad η hη).geodesicSuperslope_eq.symm).limsup_eq
  rw [isDirDiffAt_iff, effDom_ofRealFn, hsup, hsub]
  exact ⟨mem_univ x, rfl, EReal.coe_ne_bot _, EReal.coe_ne_top _⟩

/-- Continuity of `γ ↦ normDirDeriv (ofRealFn f) x γ` on `CenteredGeodesic.nontrivialSet x` when
`closedBall x ρ ⊆ U` (`ρ > 0`) under `HasLocalUniformLipschitzGradOn U L f`. -/
theorem HasLocalUniformLipschitzGradOn.continuousOn_normDirDeriv_of_closedBall_subset
    {U : Set G} {L ρ : ℝ} {f : G → ℝ} {x : G}
    (hf : HasLocalUniformLipschitzGradOn U L f) (hρ : 0 < ρ) (hball : closedBall x ρ ⊆ U) :
    ContinuousOn (fun γ : CenteredGeodesic G x ↦ normDirDeriv (ofRealFn f) x γ)
      (CenteredGeodesic.nontrivialSet x) := by
  have hcont := hf.continuous_dirDeriv_of_closedBall_subset (p := p) (c := c) hρ hball
  have hnum : ContinuousOn (fun γ : CenteredGeodesic G x ↦ dirDeriv (ofRealFn f) x γ)
      (CenteredGeodesic.nontrivialSet x) := hcont.continuousOn
  have hden : ContinuousOn (fun γ : CenteredGeodesic G x ↦ dist (γ 0) (γ 1))
      (CenteredGeodesic.nontrivialSet x) := by
    have h_end : Continuous (fun γ : CenteredGeodesic G x ↦ γ.endpoint) :=
      (CenteredGeodesic.endpointIsometryEquiv x).continuous.congr fun γ ↦
        CenteredGeodesic.endpointIsometryEquiv_apply γ
    exact ((continuous_const.dist h_end).congr fun γ ↦ by
      rw [γ.apply_zero, γ.apply_one]).continuousOn
  refine (hnum.div hden fun γ hγ ↦ ?_).congr fun γ _ ↦ normDirDeriv_def _ _ _
  rw [CenteredGeodesic.mem_nontrivialSet_iff] at hγ
  rw [γ.apply_zero, γ.apply_one, dist_ne_zero]
  exact fun heq ↦ hγ (CenteredGeodesic.ext (by rw [heq.symm, CenteredGeodesic.endpoint_trivial]))

/-- Full directional differentiability `IsDirDiffAt (ofRealFn f) x γ` at any interior point
`U ∈ 𝓝 x` under `HasLocalUniformLipschitzGradOn U L f`. -/
theorem HasLocalUniformLipschitzGradOn.isDirDiffAt_of_mem_nhds
    {U : Set G} {L : ℝ} {f : G → ℝ} {x : G}
    (hf : HasLocalUniformLipschitzGradOn U L f) (hU : U ∈ 𝓝 x) (γ : CenteredGeodesic G x) :
    IsDirDiffAt (ofRealFn f) x γ := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hU
  exact hf.isDirDiffAt_of_closedBall_subset (p := p) (c := c) (half_pos hr)
    ((closedBall_subset_ball (half_lt_self hr)).trans hsub) γ

/-- Continuity of `γ ↦ dirDeriv (ofRealFn f) x γ` at any interior point `U ∈ 𝓝 x`. -/
theorem HasLocalUniformLipschitzGradOn.continuous_dirDeriv_of_mem_nhds
    {U : Set G} {L : ℝ} {f : G → ℝ} {x : G}
    (hf : HasLocalUniformLipschitzGradOn U L f) (hU : U ∈ 𝓝 x) :
    Continuous (fun γ : CenteredGeodesic G x ↦ dirDeriv (ofRealFn f) x γ) := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hU
  exact hf.continuous_dirDeriv_of_closedBall_subset (p := p) (c := c) (half_pos hr)
    ((closedBall_subset_ball (half_lt_self hr)).trans hsub)

/-- Continuity of `γ ↦ normDirDeriv (ofRealFn f) x γ` on `CenteredGeodesic.nontrivialSet x` at
any interior point `U ∈ 𝓝 x`. -/
theorem HasLocalUniformLipschitzGradOn.continuousOn_normDirDeriv_of_mem_nhds
    {U : Set G} {L : ℝ} {f : G → ℝ} {x : G}
    (hf : HasLocalUniformLipschitzGradOn U L f) (hU : U ∈ 𝓝 x) :
    ContinuousOn (fun γ : CenteredGeodesic G x ↦ normDirDeriv (ofRealFn f) x γ)
      (CenteredGeodesic.nontrivialSet x) := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hU
  exact hf.continuousOn_normDirDeriv_of_closedBall_subset (p := p) (c := c) (half_pos hr)
    ((closedBall_subset_ball (half_lt_self hr)).trans hsub)

/-- `IsDirDiffAt` corollary on an open set `U` at `x ∈ U`. -/
theorem HasLocalUniformLipschitzGradOn.isDirDiffAt_of_isOpen
    {U : Set G} {L : ℝ} {f : G → ℝ} {x : G}
    (hf : HasLocalUniformLipschitzGradOn U L f) (hU : IsOpen U) (hx : x ∈ U)
    (γ : CenteredGeodesic G x) : IsDirDiffAt (ofRealFn f) x γ :=
  hf.isDirDiffAt_of_mem_nhds (p := p) (c := c) (hU.mem_nhds hx) γ

/-- At any interior point `U ∈ 𝓝 x`, `descentSetOn U (ofRealFn f) x` coincides with
`smoothDescentSetOn U f x`. -/
theorem HasLocalUniformLipschitzGradOn.descentSetOn_eq_smoothDescentSetOn
    {U : Set G} {L : ℝ} {f : G → ℝ} {x : G}
    (hf : HasLocalUniformLipschitzGradOn U L f) (hU : U ∈ 𝓝 x) :
    descentSetOn U (ofRealFn f) x = smoothDescentSetOn U f x := by
  ext y
  rw [mem_descentSetOn_iff, mem_smoothDescentSetOn_iff,
    (hf.isDirDiffAt_of_mem_nhds (p := p) (c := c) hU
      (CenteredGeodesic.ofEndpoint x y)).normDirSubderiv_eq,
    ← EReal.coe_zero, EReal.coe_lt_coe_iff]

end PUniformlyConvexBridge

end Lemma34AndBridge

/-! ### 3. Example 3.5: Increasing Along a Descent Direction Without Geodesic $C^1$ Regularity -/

section Example35

/-- Objective function of **Example 3.5** (`LukPinYan_arxiv.tex` lines 596–606):
`example35Fn (x₁, x₂) = x₁` if `x₂ = 0` and `-x₁` otherwise. -/
noncomputable def example35Fn (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if v 1 = 0 then v 0 else -v 0

theorem example35Fn_def (v : EuclideanSpace ℝ (Fin 2)) :
    example35Fn v = if v 1 = 0 then v 0 else -v 0 := by rfl

@[simp] theorem example35Fn_apply (v : EuclideanSpace ℝ (Fin 2)) :
    example35Fn v = if v 1 = 0 then v 0 else -v 0 := by rfl

private lemma example35_geodesicSubslope_at_zero
    (η : CenteredGeodesic (EuclideanSpace ℝ (Fin 2)) 0) :
    geodesicSubslope (ofRealFn example35Fn) 0 η =
      if η.endpoint 1 = 0 then (η.endpoint 0 : EReal) else ((-η.endpoint 0 : ℝ) : EReal) := by
  set v := η.endpoint
  set val : ℝ := if v 1 = 0 then v 0 else -v 0
  have hcongr : diffQuotient (ofRealFn example35Fn) 0 η =ᶠ[𝓝[>] (0 : ℝ)]
      fun _ ↦ (val : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [diffQuotient_ofRealFn, show η t = uniqueGeodesic 0 v t from rfl,
      uniqueGeodesic_eq_lineMap 0 v ⟨ht.1.le, ht.2.le⟩, show example35Fn 0 = 0 by simp,
      sub_zero, smul_zero, zero_add]
    by_cases hv1 : v 1 = 0
    · simp [val, hv1, mul_div_cancel_left₀ _ ht.1.ne']
    · simp [val, hv1, ht.1.ne', neg_div, mul_div_cancel_left₀ _ ht.1.ne']
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  rw [geodesicSubslope_def,
    ((tendsto_const_nhds (x := (val : EReal))).congr' hcongr.symm).liminf_eq]
  dsimp only [val]
  split_ifs <;> rfl

/-- **Example 3.5** (`LukPinYan_arxiv.tex` lines 596–606): at `x = 0`, `y = (1, 0)`, and
`w k = (1, (k + 1)⁻¹)`, `geodesicSubslope` equals `1` along `γ_{[0,y]}` and `-1` along each
`γ_{[0, w k]}`, `dirSubderiv` equals `-1` along `γ_{[0,y]}` (so `y ∈ descentSet`), yet
`example35Fn` strictly increases at every positive step along `γ_{[0,y]}`. -/
theorem example35_properties :
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let w : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 ![1, ((k : ℝ) + 1)⁻¹]
    geodesicSubslope (ofRealFn example35Fn) x (CenteredGeodesic.ofEndpoint x y) = 1 ∧
      (∀ k : ℕ,
        geodesicSubslope (ofRealFn example35Fn) x (CenteredGeodesic.ofEndpoint x (w k)) = -1) ∧
      dirSubderiv (ofRealFn example35Fn) x (CenteredGeodesic.ofEndpoint x y) = -1 ∧
      y ∈ descentSet (ofRealFn example35Fn) x ∧
      ∀ lam ∈ Ioc (0 : ℝ) 1, example35Fn x < example35Fn (uniqueGeodesic x y lam) := by
  intro x y w
  have hy0 : y 0 = 1 := rfl
  have hy1 : y 1 = 0 := rfl
  have hsub_y :
      geodesicSubslope (ofRealFn example35Fn) x (CenteredGeodesic.ofEndpoint x y) = 1 := by
    rw [example35_geodesicSubslope_at_zero]; simp [hy0, hy1]
  have hsub_w (k : ℕ) :
      geodesicSubslope (ofRealFn example35Fn) x (CenteredGeodesic.ofEndpoint x (w k)) = -1 := by
    have hwk0 : (w k) 0 = 1 := rfl
    have hwk1 : (w k) 1 = ((k : ℝ) + 1)⁻¹ := rfl
    have hne : ((k : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    rw [example35_geodesicSubslope_at_zero]; simp [hwk0, hwk1, hne]
  have hdir : dirSubderiv (ofRealFn example35Fn) x (CenteredGeodesic.ofEndpoint x y) = -1 := by
    apply le_antisymm
    · rw [dirSubderiv_def, liminf_eq]
      refine sSup_le fun a ha ↦ ?_
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (mem_ofPred.1 ha)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
      have hdist :
          dist (CenteredGeodesic.ofEndpoint x (w k)) (CenteredGeodesic.ofEndpoint x y) < r := by
        rw [CenteredGeodesic.dist_def, CenteredGeodesic.endpoint_ofEndpoint,
          CenteredGeodesic.endpoint_ofEndpoint]
        change dist (WithLp.toLp 2 ![1, ((k : ℝ) + 1)⁻¹]) (WithLp.toLp 2 ![1, 0]) < r
        rw [euc2_dist_toLp_fst_eq, sub_zero, abs_of_pos (inv_pos.2 (by positivity)), ← one_div]
        exact hk
      have hle := hball hdist; rwa [hsub_w k] at hle
    · have h_eps (ε : ℝ) (hε : 0 < ε) :
          ((-(1 + ε) : ℝ) : EReal) ≤
            dirSubderiv (ofRealFn example35Fn) x (CenteredGeodesic.ofEndpoint x y) := by
        rw [dirSubderiv_def, liminf_eq]
        refine le_sSup ?_; rw [mem_ofPred]
        filter_upwards [ball_mem_nhds (CenteredGeodesic.ofEndpoint x y) hε] with η hη
        rw [example35_geodesicSubslope_at_zero]
        have hlt : |η.endpoint 0 - 1| < ε := by
          have h := euc2_abs_fst_sub_le_dist η.endpoint y
          rw [hy0, ← CenteredGeodesic.endpoint_ofEndpoint x y,
            ← CenteredGeodesic.dist_def] at h
          exact h.trans_lt (mem_ball.1 hη)
        split_ifs
        · rw [EReal.coe_le_coe_iff]; linarith [(abs_lt.1 hlt).1]
        · rw [EReal.coe_le_coe_iff]; linarith [(abs_lt.1 hlt).2]
      generalize dirSubderiv (ofRealFn example35Fn) x (CenteredGeodesic.ofEndpoint x y) = d
        at h_eps ⊢
      induction d using EReal.rec with
      | bot => exact absurd (h_eps 1 zero_lt_one) (not_le_of_gt (EReal.bot_lt_coe _))
      | coe r =>
        refine EReal.coe_le_coe_iff.2 (by_contra fun hlt ↦ ?_)
        push Not at hlt
        have hle := EReal.coe_le_coe_iff.1 (h_eps ((-1 - r) / 2) (by linarith))
        linarith
      | top => exact le_top
  have hdesc : y ∈ descentSet (ofRealFn example35Fn) x := by
    rw [mem_descentSet_iff]
    refine ⟨fun heq ↦ by have h0 := congrArg (· 0) heq; simp [x, hy0] at h0, ?_⟩
    have hdist : dist ((CenteredGeodesic.ofEndpoint x y) 0)
        ((CenteredGeodesic.ofEndpoint x y) 1) = 1 := by
      rw [CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
        CenteredGeodesic.endpoint_ofEndpoint, euc2_dist_eq]
      simp [x, hy0, hy1]
    rw [normDirSubderiv_def, hdir, hdist, EReal.coe_one, div_one]
    exact EReal.coe_lt_coe_iff.2 (by norm_num)
  refine ⟨hsub_y, hsub_w, hdir, hdesc, fun lam hlam ↦ ?_⟩
  rw [uniqueGeodesic_eq_lineMap x y ⟨hlam.1.le, hlam.2⟩]
  have hlam1 : ((1 - lam) • x + lam • y) 1 = 0 := by simp [x, hy1]
  have hlam0 : ((1 - lam) • x + lam • y) 0 = lam := by simp [x, hy0]
  rw [show example35Fn x = 0 by simp [x], example35Fn_apply]
  split_ifs with h
  · rw [hlam0]; exact hlam.1
  · exact absurd hlam1 h

end Example35

end Papers.arxiv_2607_20677
