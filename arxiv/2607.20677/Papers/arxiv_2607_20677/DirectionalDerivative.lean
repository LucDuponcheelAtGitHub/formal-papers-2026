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

import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.Irrational

/-!
# Directional Derivative Calculus and First-Order Optimality Conditions

Section 2 and the Section 5 finite sum rule of `arXiv:2607.20677v1` (*First-Order Analysis of
Optimization in Uniformly Convex Metric Spaces: Directional Subderivatives and Basic Descent*
by D. Russell Luke, Titus Pinta, and Qinyu Yan), formalized under standard Lean axioms inside
`namespace Papers.arxiv_2607_20677`:

- Radial limit characterizations of `HasRadialDirDerivAt` and `dirDeriv`, plus vanishing of
  difference quotients and slopes along `CenteredGeodesic.trivial x`.
- Geodesic subslope and directional subderivative inequalities for convex and strongly convex
  functions (Proposition 2.2, both localized on `U : Set G` and global).
- Sum rules, scalar multiplication rules (`0 ≤ λ`, `0 < λ`, and dual `λ ≤ 0` rules), the
  negative-scalar counterexample on `ℝ`, linear combination rules for all `λ ∈ ℝ`, and finite sum
  rules over `Finset` (Proposition 2.3 and Section 5 intro).
- Geodesic prefix truncation identities for slopes and radial derivatives, plus directional sub-
  and superderivative bounds in `p`-uniformly convex spaces (Remark 2.4).
- First-order necessary and sufficient optimality conditions, relaxed subslope conditions, `p`-th
  order growth, and uniqueness of minimizers under strong convexity (Theorem 2.5).

## Main declarations

- **Radial limits & trivial geodesic**: `hasRadialDirDerivAt_ofRealFn_iff`,
  `hasRadialDirDerivAt_and_dirDeriv_eq_iff`, `diffQuotient_trivial`, `geodesicSubslope_trivial`,
  `geodesicSuperslope_trivial`.
- **Proposition 2.2**: `geodesicSubslope_le_of_convexOn`, `dirSubderiv_le_of_convexOn`,
  `dirSubderiv_le_of_convex`, `geodesicSubslope_add_le_of_stronglyConvexOn`,
  `dirSubderiv_add_le_of_stronglyConvexOn`, `dirSubderiv_add_le_of_stronglyConvex`,
  `dirDeriv_add_le_sub_of_stronglyConvexOn`.
- **Proposition 2.3 & Section 5 sum rule**: `le_geodesicSubslope_add`,
  `geodesicSuperslope_add_le`, `le_dirSubderiv_add`, `dirSuperderiv_add_le`,
  `dirSubderiv_ofRealFn_const_mul_of_nonneg`, `dirSuperderiv_ofRealFn_const_mul_of_nonneg`,
  `dirSubderiv_ofRealFn_const_mul_of_nonpos`, `dirSuperderiv_ofRealFn_const_mul_of_nonpos`,
  `neg_scalar_dirSubderiv_counterexample`, `IsDirDiffAt.linear_comb`,
  `dirDeriv_ofRealFn_linear_comb`, `normDirDeriv_ofRealFn_linear_comb`,
  `isDirDiffAt_ofRealFn_sum`, `dirDeriv_ofRealFn_sum`, `normDirDeriv_ofRealFn_sum`.
- **Remark 2.4**: `geodesicSubslope_ofEndpoint_trunc`, `geodesicSuperslope_ofEndpoint_trunc`,
  `HasRadialDirDerivAt.ofEndpoint_trunc`, `dirDeriv_ofEndpoint_trunc`,
  `normDirDeriv_ofEndpoint_trunc`, `dirSubderiv_ofEndpoint_trunc_le`,
  `dirSuperderiv_ofEndpoint_trunc_ge`.
- **Theorem 2.5**: `IsLocalMinimizer.geodesicSubslope_nonneg`,
  `IsLocalMinimizer.dirSubderiv_nonneg`, `geodesicSubslope_nonneg_of_mem_argminOn`,
  `mem_argminOn_of_geodesicSubslope_nonneg`, `mem_argminOn_of_dirSubderiv_nonneg`,
  `mem_argmin_of_geodesicSubslope_nonneg`, `mem_argmin_of_dirSubderiv_nonneg`,
  `pth_order_growth_on_of_geodesicSubslope_nonneg`, `pth_order_growth_of_dirSubderiv_nonneg`,
  `argminOn_eq_singleton_of_geodesicSubslope_nonneg`, `argminOn_eq_singleton_of_mem_argminOn`,
  `argmin_eq_singleton_of_dirSubderiv_nonneg`.

## Source correspondence

In `LukPinYan_arxiv.tex` (`arXiv:2607.20677v1`):
- Definition 2.1 (lines 270–297): Section 1 declarations.
- Proposition 2.2 (lines 303–329): Section 2 declarations.
- Proposition 2.3, Eq. (12), Eq. (13), Eq. (14) (lines 331–382) &
  Section 5 finite sum rule Eq. (50) (lines 1129–1132): Section 3 declarations.
- Remark 2.4 (lines 383–397): Section 4 declarations.
- Theorem 2.5, Eq. (16), Eq. (18), Eq. (19) (lines 400–443): Section 5 declarations.

## Formalization notes

In Proposition 2.3 (`arXiv:2607.20677v1` lines 332–342), display
Eq. (13) omits `λ ≥ 0` in the statement while line 361 of the proof uses
`λ ≥ 0`; for `λ < 0` on `G = ℝ` (`IsPUniformlyConvexMetricSpace ℝ 2 2`),
`neg_scalar_dirSubderiv_counterexample` disproves `d⁻(λ f) = λ d⁻ f`, and
`dirSubderiv_ofRealFn_const_mul_of_nonpos` / `dirSuperderiv_ofRealFn_const_mul_of_nonpos` give the
dual identities for `λ ≤ 0` (`0 < λ` for scaling on `WithTop ℝ`). Also Eq. (12)
for `d⁺` requires excluding `⊥ + ⊤` in `EReal`, while Eq. (14) holds for all
`λ ∈ ℝ`. See `## Formalization Notes` in `Papers/arxiv_2607_20677/README.md`.
-/

public section

namespace Papers.arxiv_2607_20677

open Filter Metric Set
open scoped Topology ENNReal

/-! ### 1. Radial Limit Characterizations and Trivial Geodesic Behavior -/

section RadialAndTrivial

private lemma nhdsGT_zero_neBot : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl

private lemma tendsto_ereal_of_liminf_eq_limsup {α : Type*} {l : Filter α} {u : α → EReal}
    {a : EReal} (hinf : liminf u l = a) (hsup : limsup u l = a) : Tendsto u l (𝓝 a) :=
  tendsto_order.2 ⟨fun _ hb ↦ eventually_lt_of_lt_liminf (hinf.symm ▸ hb),
    fun _ hb ↦ eventually_lt_of_limsup_lt (hsup.symm ▸ hb)⟩

private lemma exists_eq_coe_of_mem_effDom {X : Type*} {f : X → WithTop ℝ} {x : X}
    (hx : x ∈ effDom f) : ∃ r : ℝ, f x = (r : WithTop ℝ) :=
  (WithTop.ne_top_iff_exists.1 (lt_top_iff_ne_top.1 (mem_effDom_iff.1 hx))).imp fun _ h ↦ h.symm

variable {G : Type*} [MetricSpace G] [IsUniquelyGeodesicSpace G]

/-- Right-hand convergence of `diffQuotient f x γ` to `(v : EReal)` yields `HasRadialDirDerivAt`
and `dirDeriv f x γ = v`. -/
theorem hasRadialDirDerivAt_and_dirDeriv_eq_of_tendsto {f : G → WithTop ℝ} {x : G}
    {γ : CenteredGeodesic G x} {v : ℝ} (hx : x ∈ effDom f)
    (htend : Tendsto (diffQuotient f x γ) (𝓝[>] (0 : ℝ)) (𝓝 (v : EReal))) :
    HasRadialDirDerivAt f x γ ∧ dirDeriv f x γ = v := by
  have := nhdsGT_zero_neBot
  have hsub : geodesicSubslope f x γ = (v : EReal) := geodesicSubslope_def f x γ ▸ htend.liminf_eq
  have hsup : geodesicSuperslope f x γ = (v : EReal) :=
    geodesicSuperslope_def f x γ ▸ htend.limsup_eq
  refine ⟨hasRadialDirDerivAt_iff.2 ⟨hx, hsup.trans hsub.symm, ?_, ?_⟩, ?_⟩
  · exact hsub ▸ EReal.coe_ne_bot v
  · exact hsub ▸ EReal.coe_ne_top v
  · rw [dirDeriv_def, hsub, EReal.toReal_coe]

/-- Under `HasRadialDirDerivAt f x γ`, `diffQuotient f x γ` tends to `(dirDeriv f x γ : EReal)`
along `𝓝[>] 0`. -/
theorem HasRadialDirDerivAt.tendsto_diffQuotient {f : G → WithTop ℝ} {x : G}
    {γ : CenteredGeodesic G x} (h : HasRadialDirDerivAt f x γ) :
    Tendsto (diffQuotient f x γ) (𝓝[>] (0 : ℝ)) (𝓝 (dirDeriv f x γ : EReal)) :=
  tendsto_ereal_of_liminf_eq_limsup (geodesicSubslope_def f x γ ▸ h.geodesicSubslope_eq)
    (geodesicSuperslope_def f x γ ▸ h.geodesicSuperslope_eq)

/-- Under `HasRadialDirDerivAt (ofRealFn f) x γ`, `t ↦ (f (γ t) - f x) / t` tends to
`dirDeriv (ofRealFn f) x γ`. -/
theorem HasRadialDirDerivAt.tendsto_diffQuotient_ofRealFn {f : G → ℝ} {x : G}
    {γ : CenteredGeodesic G x} (h : HasRadialDirDerivAt (ofRealFn f) x γ) :
    Tendsto (fun t : ℝ ↦ (f (γ t) - f x) / t) (𝓝[>] (0 : ℝ))
      (𝓝 (dirDeriv (ofRealFn f) x γ)) := by
  have ht := h.tendsto_diffQuotient
  rw [funext (diffQuotient_ofRealFn f x γ)] at ht
  exact EReal.tendsto_coe.1 ht

/-- Equivalence between `HasRadialDirDerivAt (ofRealFn f) x γ ∧ dirDeriv (ofRealFn f) x γ = v`
and right-hand convergence of `t ↦ (f (γ t) - f x) / t` to `v`. -/
theorem hasRadialDirDerivAt_and_dirDeriv_eq_iff {f : G → ℝ} {x : G}
    {γ : CenteredGeodesic G x} {v : ℝ} :
    HasRadialDirDerivAt (ofRealFn f) x γ ∧ dirDeriv (ofRealFn f) x γ = v ↔
      Tendsto (fun t : ℝ ↦ (f (γ t) - f x) / t) (𝓝[>] (0 : ℝ)) (𝓝 v) := by
  refine ⟨fun ⟨h, hv⟩ ↦ hv ▸ h.tendsto_diffQuotient_ofRealFn, fun htend ↦ ?_⟩
  have hcoe : Tendsto (diffQuotient (ofRealFn f) x γ) (𝓝[>] (0 : ℝ)) (𝓝 (v : EReal)) := by
    rw [funext (diffQuotient_ofRealFn f x γ)]; exact EReal.tendsto_coe.2 htend
  exact hasRadialDirDerivAt_and_dirDeriv_eq_of_tendsto (by simp) hcoe

/-- Characterization of `HasRadialDirDerivAt (ofRealFn f) x γ` via finite radial limit. -/
theorem hasRadialDirDerivAt_ofRealFn_iff {f : G → ℝ} {x : G} {γ : CenteredGeodesic G x} :
    HasRadialDirDerivAt (ofRealFn f) x γ ↔
      ∃ v : ℝ, Tendsto (fun t : ℝ ↦ (f (γ t) - f x) / t) (𝓝[>] (0 : ℝ)) (𝓝 v) :=
  ⟨fun h ↦ ⟨dirDeriv (ofRealFn f) x γ, h.tendsto_diffQuotient_ofRealFn⟩,
    fun ⟨_, hv⟩ ↦ (hasRadialDirDerivAt_and_dirDeriv_eq_iff.2 hv).1⟩

/-- Right-hand convergence of `t ↦ (f (γ t) - f x) / t` implies `HasRadialDirDerivAt`. -/
theorem hasRadialDirDerivAt_ofRealFn_of_tendsto {f : G → ℝ} {x : G} {γ : CenteredGeodesic G x}
    {v : ℝ} (h : Tendsto (fun t : ℝ ↦ (f (γ t) - f x) / t) (𝓝[>] (0 : ℝ)) (𝓝 v)) :
    HasRadialDirDerivAt (ofRealFn f) x γ :=
  (hasRadialDirDerivAt_and_dirDeriv_eq_iff.2 h).1

/-- Right-hand convergence of `t ↦ (f (γ t) - f x) / t` to `v` gives `dirDeriv = v`. -/
theorem dirDeriv_ofRealFn_eq_of_tendsto {f : G → ℝ} {x : G} {γ : CenteredGeodesic G x}
    {v : ℝ} (h : Tendsto (fun t : ℝ ↦ (f (γ t) - f x) / t) (𝓝[>] (0 : ℝ)) (𝓝 v)) :
    dirDeriv (ofRealFn f) x γ = v :=
  (hasRadialDirDerivAt_and_dirDeriv_eq_iff.2 h).2

/-- Along `CenteredGeodesic.trivial x`, `diffQuotient` vanishes on `Ioc 0 1` when
`x ∈ effDom f`. -/
theorem diffQuotient_trivial {f : G → WithTop ℝ} {x : G} (hx : x ∈ effDom f) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) : diffQuotient f x (CenteredGeodesic.trivial x) t = 0 := by
  obtain ⟨r, hr⟩ := exists_eq_coe_of_mem_effDom hx
  rw [diffQuotient_apply, CenteredGeodesic.trivial_apply x ⟨ht.1.le, ht.2⟩, hr,
    WithTop.toEReal_coe, ← EReal.coe_sub, sub_self, EReal.coe_zero, EReal.zero_div]

/-- `geodesicSubslope` along `CenteredGeodesic.trivial x` vanishes for `x ∈ effDom f`. -/
theorem geodesicSubslope_trivial {f : G → WithTop ℝ} {x : G} (hx : x ∈ effDom f) :
    geodesicSubslope f x (CenteredGeodesic.trivial x) = 0 := by
  have := nhdsGT_zero_neBot
  rw [geodesicSubslope_def, liminf_congr (Filter.eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one)
    fun _ ht ↦ diffQuotient_trivial hx ht), liminf_const]

/-- `geodesicSuperslope` along `CenteredGeodesic.trivial x` vanishes for `x ∈ effDom f`. -/
theorem geodesicSuperslope_trivial {f : G → WithTop ℝ} {x : G} (hx : x ∈ effDom f) :
    geodesicSuperslope f x (CenteredGeodesic.trivial x) = 0 := by
  have := nhdsGT_zero_neBot
  rw [geodesicSuperslope_def, limsup_congr (Filter.eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one)
    fun _ ht ↦ diffQuotient_trivial hx ht), limsup_const]

/-- Every `f` has a radial directional derivative at `x ∈ effDom f` along the trivial geodesic. -/
theorem hasRadialDirDerivAt_trivial {f : G → WithTop ℝ} {x : G} (hx : x ∈ effDom f) :
    HasRadialDirDerivAt f x (CenteredGeodesic.trivial x) := by
  rw [hasRadialDirDerivAt_iff, geodesicSubslope_trivial hx, geodesicSuperslope_trivial hx]
  exact ⟨hx, rfl, EReal.coe_ne_bot 0, EReal.coe_ne_top 0⟩

/-- `dirDeriv` along `CenteredGeodesic.trivial x` vanishes for `x ∈ effDom f`. -/
theorem dirDeriv_trivial {f : G → WithTop ℝ} {x : G} (hx : x ∈ effDom f) :
    dirDeriv f x (CenteredGeodesic.trivial x) = 0 := by
  rw [dirDeriv_def, geodesicSubslope_trivial hx, EReal.toReal_zero]

end RadialAndTrivial

/-! ### 2. Directional Subderivatives of (Strongly) Geodesically Convex Functions -/

section ConvexSubderivative

variable {G : Type*} [MetricSpace G] [IsUniquelyGeodesicSpace G]

/-- Localized Proposition 2.2 (geodesic subslope, strongly convex): on `U`,
`S⁻ f(x)[γ_{[x,y]}] + (μ / 2) d(x, y)^p ≤ f(y) - f(x)`. -/
theorem geodesicSubslope_add_le_of_stronglyConvexOn {U : Set G} {p μ : ℝ} {f : G → WithTop ℝ}
    {x y : G} (hf : IsStronglyGeodesicallyConvexOn U p μ f) (hxU : x ∈ U) (hyU : y ∈ U)
    (hxDom : x ∈ effDom f) :
    geodesicSubslope f x (CenteredGeodesic.ofEndpoint x y) +
        ((μ / 2 * dist x y ^ p : ℝ) : EReal) ≤ (f y).toEReal - (f x).toEReal := by
  obtain ⟨fx, hfx⟩ := exists_eq_coe_of_mem_effDom hxDom
  rw [hfx, WithTop.toEReal_coe]
  induction hfy : f y using WithTop.recTopCoe with
  | top => rw [WithTop.toEReal_top, EReal.top_sub_coe]; exact le_top
  | coe fy =>
    rw [WithTop.toEReal_coe, ← EReal.coe_sub]
    have := nhdsGT_zero_neBot
    have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        diffQuotient f x (CenteredGeodesic.ofEndpoint x y) t ≤
          ((fy - fx - μ / 2 * (1 - t) * dist x y ^ p : ℝ) : EReal) := by
      refine Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
      have hconv := isStronglyGeodesicallyConvexOn_iff.1 hf x hxU y hyU t ⟨ht.1.le, ht.2.le⟩
      rw [hfx, hfy, WithTop.toEReal_coe, WithTop.toEReal_coe, ← EReal.coe_mul, ← EReal.coe_mul,
        ← EReal.coe_add, ← EReal.coe_sub] at hconv
      have hsub : (f (uniqueGeodesic x y t)).toEReal - (fx : EReal) ≤
          ((t * (fy - fx - μ / 2 * (1 - t) * dist x y ^ p) : ℝ) : EReal) := by
        have h1 := EReal.sub_le_sub hconv (le_refl (fx : EReal))
        rw [← EReal.coe_sub] at h1
        exact h1.trans_eq (by congr 1; ring)
      rw [diffQuotient_apply, CenteredGeodesic.ofEndpoint_apply, hfx, WithTop.toEReal_coe]
      exact (EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.2 ht.1.le) hsub).trans_eq
        (by rw [← EReal.coe_div, mul_div_cancel_left₀ _ ht.1.ne'])
    have hcont : Continuous (fun t : ℝ ↦ fy - fx - μ / 2 * (1 - t) * dist x y ^ p) :=
      continuous_const.sub
        ((continuous_const.mul (continuous_const.sub continuous_id)).mul continuous_const)
    have htend : Tendsto (fun t : ℝ ↦ ((fy - fx - μ / 2 * (1 - t) * dist x y ^ p : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) (𝓝 ((fy - fx - μ / 2 * dist x y ^ p : ℝ) : EReal)) :=
      EReal.tendsto_coe.2 ((by ring : fy - fx - μ / 2 * (1 - (0 : ℝ)) * dist x y ^ p =
        fy - fx - μ / 2 * dist x y ^ p) ▸ hcont.continuousWithinAt.tendsto)
    refine EReal.add_le_of_le_sub ?_
    rw [geodesicSubslope_def, ← EReal.coe_sub]
    exact (liminf_le_liminf hbound).trans_eq htend.liminf_eq

/-- Localized Proposition 2.2 (directional subderivative, strongly convex): on `U`,
`d⁻ f(x)[γ_{[x,y]}] + (μ / 2) d(x, y)^p ≤ f(y) - f(x)`. -/
theorem dirSubderiv_add_le_of_stronglyConvexOn {U : Set G} {p μ : ℝ} {f : G → WithTop ℝ}
    {x y : G} (hf : IsStronglyGeodesicallyConvexOn U p μ f) (hxU : x ∈ U) (hyU : y ∈ U)
    (hxDom : x ∈ effDom f) :
    dirSubderiv f x (CenteredGeodesic.ofEndpoint x y) +
        ((μ / 2 * dist x y ^ p : ℝ) : EReal) ≤ (f y).toEReal - (f x).toEReal :=
  (add_le_add (dirSubderiv_le_geodesicSubslope f x (CenteredGeodesic.ofEndpoint x y))
    le_rfl).trans (geodesicSubslope_add_le_of_stronglyConvexOn hf hxU hyU hxDom)

/-- Localized Proposition 2.2 (geodesic subslope, convex): `S⁻ f(x)[γ_{[x,y]}] ≤ f(y) - f(x)`. -/
theorem geodesicSubslope_le_of_convexOn {U : Set G} {f : G → WithTop ℝ} {x y : G}
    (hf : IsGeodesicallyConvexOn U f) (hxU : x ∈ U) (hyU : y ∈ U) (hxDom : x ∈ effDom f) :
    geodesicSubslope f x (CenteredGeodesic.ofEndpoint x y) ≤ (f y).toEReal - (f x).toEReal := by
  have hstrong : IsStronglyGeodesicallyConvexOn U 0 0 f := isStronglyGeodesicallyConvexOn_iff.2
    fun x₀ hx₀ x₁ hx₁ t ht ↦ by
      simpa only [zero_div, zero_mul, EReal.coe_zero, sub_zero] using
        isGeodesicallyConvexOn_iff.1 hf x₀ hx₀ x₁ hx₁ t ht
  simpa only [zero_div, zero_mul, EReal.coe_zero, add_zero] using
    geodesicSubslope_add_le_of_stronglyConvexOn hstrong hxU hyU hxDom

/-- Localized Proposition 2.2 (directional subderivative, convex):
`d⁻ f(x)[γ_{[x,y]}] ≤ f(y) - f(x)`. -/
theorem dirSubderiv_le_of_convexOn {U : Set G} {f : G → WithTop ℝ} {x y : G}
    (hf : IsGeodesicallyConvexOn U f) (hxU : x ∈ U) (hyU : y ∈ U) (hxDom : x ∈ effDom f) :
    dirSubderiv f x (CenteredGeodesic.ofEndpoint x y) ≤ (f y).toEReal - (f x).toEReal :=
  (dirSubderiv_le_geodesicSubslope f x (CenteredGeodesic.ofEndpoint x y)).trans
    (geodesicSubslope_le_of_convexOn hf hxU hyU hxDom)

/-- Global geodesic subslope inequality for geodesically convex functions (`U = univ`). -/
theorem geodesicSubslope_le_of_convex {f : G → WithTop ℝ} {x : G}
    (hf : IsGeodesicallyConvexOn univ f) (hxDom : x ∈ effDom f) (y : G) :
    geodesicSubslope f x (CenteredGeodesic.ofEndpoint x y) ≤ (f y).toEReal - (f x).toEReal :=
  geodesicSubslope_le_of_convexOn hf (mem_univ x) (mem_univ y) hxDom

/-- Proposition 2.2, first claim: for convex `f` and
`x ∈ effDom f`, `d⁻ f(x)[γ_{[x,y]}] ≤ f(y) - f(x)` for all `y : G`. -/
theorem dirSubderiv_le_of_convex {f : G → WithTop ℝ} {x : G}
    (hf : IsGeodesicallyConvexOn univ f) (hxDom : x ∈ effDom f) (y : G) :
    dirSubderiv f x (CenteredGeodesic.ofEndpoint x y) ≤ (f y).toEReal - (f x).toEReal :=
  dirSubderiv_le_of_convexOn hf (mem_univ x) (mem_univ y) hxDom

/-- Global geodesic subslope inequality for strongly convex functions (`U = univ`). -/
theorem geodesicSubslope_add_le_of_stronglyConvex {p μ : ℝ} {f : G → WithTop ℝ} {x : G}
    (hf : IsStronglyGeodesicallyConvexOn univ p μ f) (hxDom : x ∈ effDom f) (y : G) :
    geodesicSubslope f x (CenteredGeodesic.ofEndpoint x y) +
        ((μ / 2 * dist x y ^ p : ℝ) : EReal) ≤ (f y).toEReal - (f x).toEReal :=
  geodesicSubslope_add_le_of_stronglyConvexOn hf (mem_univ x) (mem_univ y) hxDom

/-- Proposition 2.2, second claim: for strongly convex `f`
and `x ∈ effDom f`, `d⁻ f(x)[γ_{[x,y]}] + (μ / 2) d(x, y)^p ≤ f(y) - f(x)` for all `y : G`. -/
theorem dirSubderiv_add_le_of_stronglyConvex {p μ : ℝ} {f : G → WithTop ℝ} {x : G}
    (hf : IsStronglyGeodesicallyConvexOn univ p μ f) (hxDom : x ∈ effDom f) (y : G) :
    dirSubderiv f x (CenteredGeodesic.ofEndpoint x y) +
        ((μ / 2 * dist x y ^ p : ℝ) : EReal) ≤ (f y).toEReal - (f x).toEReal :=
  dirSubderiv_add_le_of_stronglyConvexOn hf (mem_univ x) (mem_univ y) hxDom

/-- Real-valued Proposition 2.2 on `U` under radial directional differentiability. -/
theorem dirDeriv_le_sub_of_convexOn {U : Set G} {f : G → ℝ} {x y : G}
    (hf : IsGeodesicallyConvexOn U (ofRealFn f)) (hxU : x ∈ U) (hyU : y ∈ U)
    (hrad : HasRadialDirDerivAt (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y)) :
    dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) ≤ f y - f x := by
  have h := geodesicSubslope_le_of_convexOn hf hxU hyU (hasRadialDirDerivAt_iff.1 hrad).1
  rwa [hrad.geodesicSubslope_eq, ofRealFn_apply, ofRealFn_apply, WithTop.toEReal_coe,
    WithTop.toEReal_coe, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h

/-- Real-valued strongly convex Proposition 2.2 on `U` under radial directional differentiability:
`df(x)[γ_{[x,y]}] + (μ / 2) d(x, y)^p ≤ f(y) - f(x)`. -/
theorem dirDeriv_add_le_sub_of_stronglyConvexOn {U : Set G} {p μ : ℝ} {f : G → ℝ} {x y : G}
    (hf : IsStronglyGeodesicallyConvexOn U p μ (ofRealFn f)) (hxU : x ∈ U) (hyU : y ∈ U)
    (hrad : HasRadialDirDerivAt (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y)) :
    dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) + μ / 2 * dist x y ^ p ≤
      f y - f x := by
  have h := geodesicSubslope_add_le_of_stronglyConvexOn hf hxU hyU
    (hasRadialDirDerivAt_iff.1 hrad).1
  rwa [hrad.geodesicSubslope_eq, ofRealFn_apply, ofRealFn_apply, WithTop.toEReal_coe,
    WithTop.toEReal_coe, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h

end ConvexSubderivative

/-! ### 3. Sum, Scalar Multiplication, Linear Combination, and Finite Sum Rules -/

section CalculusRules

/-- The effective domain is closed under pointwise addition on `WithTop ℝ`. -/
theorem mem_effDom_add {G : Type*} {f g : G → WithTop ℝ} {x : G} (hxf : x ∈ effDom f)
    (hxg : x ∈ effDom g) : x ∈ effDom (f + g) := by
  obtain ⟨fx, hfx⟩ := exists_eq_coe_of_mem_effDom hxf
  obtain ⟨gx, hgx⟩ := exists_eq_coe_of_mem_effDom hxg
  rw [mem_effDom_iff, Pi.add_apply, hfx, hgx, ← WithTop.coe_add]
  exact WithTop.coe_lt_top (fx + gx)

variable {G : Type*} [MetricSpace G] [IsUniquelyGeodesicSpace G]

/-- Additivity of `diffQuotient` for `x ∈ effDom f ∩ effDom g` and `t > 0`. -/
theorem diffQuotient_add {f g : G → WithTop ℝ} {x : G} (hxf : x ∈ effDom f)
    (hxg : x ∈ effDom g) (γ : CenteredGeodesic G x) {t : ℝ} (ht : 0 < t) :
    diffQuotient (f + g) x γ t = diffQuotient f x γ t + diffQuotient g x γ t := by
  obtain ⟨fx, hfx⟩ := exists_eq_coe_of_mem_effDom hxf
  obtain ⟨gx, hgx⟩ := exists_eq_coe_of_mem_effDom hxg
  have hdiv_eq (a : EReal) : a / (t : EReal) = ((t⁻¹ : ℝ) : EReal) * a := by
    rw [div_eq_mul_inv, ← EReal.coe_inv, mul_comm]
  rw [diffQuotient_apply, diffQuotient_apply, diffQuotient_apply, Pi.add_apply, Pi.add_apply, hfx,
    hgx, ← WithTop.coe_add, WithTop.toEReal_coe, WithTop.toEReal_coe, WithTop.toEReal_coe,
    WithTop.toEReal_add_sub_coe_add, hdiv_eq, hdiv_eq, hdiv_eq,
    EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 (inv_nonneg.2 ht.le))
      (EReal.coe_ne_top t⁻¹)]

/-- Superadditivity of `geodesicSubslope` (Eq. (12), slope level). -/
theorem le_geodesicSubslope_add {f g : G → WithTop ℝ} {x : G} (hxf : x ∈ effDom f)
    (hxg : x ∈ effDom g) (γ : CenteredGeodesic G x) :
    geodesicSubslope f x γ + geodesicSubslope g x γ ≤ geodesicSubslope (f + g) x γ := by
  rw [geodesicSubslope_def, geodesicSubslope_def, geodesicSubslope_def,
    liminf_congr (eventually_nhdsWithin_of_forall fun _ ht ↦ diffQuotient_add hxf hxg γ ht)]
  exact EReal.le_liminf_add

/-- Subadditivity of `geodesicSuperslope` (Eq. (12), slope level), guarded
against `⊥ + ⊤`. -/
theorem geodesicSuperslope_add_le {f g : G → WithTop ℝ} {x : G} (hxf : x ∈ effDom f)
    (hxg : x ∈ effDom g) (γ : CenteredGeodesic G x)
    (h₁ : geodesicSuperslope f x γ ≠ ⊥ ∨ geodesicSuperslope g x γ ≠ ⊤)
    (h₂ : geodesicSuperslope f x γ ≠ ⊤ ∨ geodesicSuperslope g x γ ≠ ⊥) :
    geodesicSuperslope (f + g) x γ ≤ geodesicSuperslope f x γ + geodesicSuperslope g x γ := by
  simp only [geodesicSuperslope_def] at h₁ h₂ ⊢
  rw [limsup_congr (eventually_nhdsWithin_of_forall fun _ ht ↦ diffQuotient_add hxf hxg γ ht)]
  exact EReal.limsup_add_le h₁ h₂

/-- Proposition 2.3, first inequality of Eq. (12): superadditivity of
`dirSubderiv` for `x ∈ effDom f ∩ effDom g`. -/
theorem le_dirSubderiv_add {f g : G → WithTop ℝ} {x : G} (hxf : x ∈ effDom f)
    (hxg : x ∈ effDom g) (γ : CenteredGeodesic G x) :
    dirSubderiv f x γ + dirSubderiv g x γ ≤ dirSubderiv (f + g) x γ := by
  rw [dirSubderiv_def, dirSubderiv_def, dirSubderiv_def]
  exact EReal.le_liminf_add.trans
    (liminf_le_liminf (Eventually.of_forall (le_geodesicSubslope_add hxf hxg)))

/-- Proposition 2.3, second inequality of Eq. (12): subadditivity of
`dirSuperderiv` for `x ∈ effDom f ∩ effDom g`, guarded against `⊥ + ⊤`. -/
theorem dirSuperderiv_add_le {f g : G → WithTop ℝ} {x : G} (hxf : x ∈ effDom f)
    (hxg : x ∈ effDom g) (γ : CenteredGeodesic G x)
    (h₁ : dirSuperderiv f x γ ≠ ⊥ ∨ dirSuperderiv g x γ ≠ ⊤)
    (h₂ : dirSuperderiv f x γ ≠ ⊤ ∨ dirSuperderiv g x γ ≠ ⊥) :
    dirSuperderiv (f + g) x γ ≤ dirSuperderiv f x γ + dirSuperderiv g x γ := by
  refine EReal.le_add_of_forall_gt h₁ h₂ fun a ha b hb ↦ ?_
  simp only [dirSuperderiv_def] at ha hb ⊢
  rw [limsup_le_iff]
  intro c hc
  have ha_ne_bot : a ≠ ⊥ := (bot_le.trans_lt ha).ne'
  have hb_ne_bot : b ≠ ⊥ := (bot_le.trans_lt hb).ne'
  have ha_ne_top : a ≠ ⊤ := fun h ↦ not_top_lt ((EReal.top_add_of_ne_bot hb_ne_bot) ▸ h ▸ hc)
  have hb_ne_top : b ≠ ⊤ := fun h ↦ not_top_lt ((EReal.add_top_of_ne_bot ha_ne_bot) ▸ h ▸ hc)
  filter_upwards [eventually_lt_of_limsup_lt ha, eventually_lt_of_limsup_lt hb] with η hηa hηb
  have hfg := geodesicSuperslope_add_le hxf hxg η
    (.inr fun htop ↦ hb_ne_top (eq_top_iff.2 (htop ▸ hηb.le)))
    (.inl fun htop ↦ ha_ne_top (eq_top_iff.2 (htop ▸ hηa.le)))
  exact (hfg.trans (add_le_add hηa.le hηb.le)).trans_lt hc

private lemma diffQuotient_ofRealFn_const_mul (f : G → ℝ) (lam : ℝ) (x : G)
    (γ : CenteredGeodesic G x) :
    diffQuotient (ofRealFn (fun z ↦ lam * f z)) x γ =
      fun t ↦ (lam : EReal) * diffQuotient (ofRealFn f) x γ t := by
  ext t; rw [diffQuotient_ofRealFn, diffQuotient_ofRealFn, ← EReal.coe_mul]; congr 1; ring

/-- Nonnegative scalar multiplication rule for `geodesicSubslope` (Eq. (13)). -/
theorem geodesicSubslope_ofRealFn_const_mul_of_nonneg (f : G → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (x : G) (γ : CenteredGeodesic G x) :
    geodesicSubslope (ofRealFn (fun z ↦ lam * f z)) x γ =
      (lam : EReal) * geodesicSubslope (ofRealFn f) x γ := by
  have := nhdsGT_zero_neBot
  rw [geodesicSubslope_def, geodesicSubslope_def, diffQuotient_ofRealFn_const_mul]
  exact EReal.liminf_const_mul_of_nonneg_of_ne_top
    (EReal.coe_nonneg.2 hlam) (EReal.coe_ne_top lam)

/-- Nonnegative scalar multiplication rule for `geodesicSuperslope` (Eq. (13)). -/
theorem geodesicSuperslope_ofRealFn_const_mul_of_nonneg (f : G → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (x : G) (γ : CenteredGeodesic G x) :
    geodesicSuperslope (ofRealFn (fun z ↦ lam * f z)) x γ =
      (lam : EReal) * geodesicSuperslope (ofRealFn f) x γ := by
  have := nhdsGT_zero_neBot
  rw [geodesicSuperslope_def, geodesicSuperslope_def, diffQuotient_ofRealFn_const_mul]
  exact EReal.limsup_const_mul_of_nonneg_of_ne_top
    (EReal.coe_nonneg.2 hlam) (EReal.coe_ne_top lam)

/-- Proposition 2.3 (Eq. (13)) for `dirSubderiv`, `f : G → ℝ`, `0 ≤ lam`. -/
theorem dirSubderiv_ofRealFn_const_mul_of_nonneg (f : G → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (x : G) (γ : CenteredGeodesic G x) :
    dirSubderiv (ofRealFn (fun z ↦ lam * f z)) x γ =
      (lam : EReal) * dirSubderiv (ofRealFn f) x γ := by
  rw [dirSubderiv_def, dirSubderiv_def,
    funext (geodesicSubslope_ofRealFn_const_mul_of_nonneg f hlam x)]
  exact EReal.liminf_const_mul_of_nonneg_of_ne_top
    (EReal.coe_nonneg.2 hlam) (EReal.coe_ne_top lam)

/-- Proposition 2.3 (Eq. (13)) for `dirSuperderiv`, `f : G → ℝ`, and `0 ≤ lam`. -/
theorem dirSuperderiv_ofRealFn_const_mul_of_nonneg (f : G → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (x : G) (γ : CenteredGeodesic G x) :
    dirSuperderiv (ofRealFn (fun z ↦ lam * f z)) x γ =
      (lam : EReal) * dirSuperderiv (ofRealFn f) x γ := by
  rw [dirSuperderiv_def, dirSuperderiv_def,
    funext (geodesicSuperslope_ofRealFn_const_mul_of_nonneg f hlam x)]
  exact EReal.limsup_const_mul_of_nonneg_of_ne_top
    (EReal.coe_nonneg.2 hlam) (EReal.coe_ne_top lam)

/-- Nonpositive scalar rule for `geodesicSubslope` (`lam ≤ 0` swaps sub- and superslope). -/
theorem geodesicSubslope_ofRealFn_const_mul_of_nonpos (f : G → ℝ) {lam : ℝ} (hlam : lam ≤ 0)
    (x : G) (γ : CenteredGeodesic G x) :
    geodesicSubslope (ofRealFn (fun z ↦ lam * f z)) x γ =
      (lam : EReal) * geodesicSuperslope (ofRealFn f) x γ := by
  have := nhdsGT_zero_neBot
  rw [geodesicSubslope_def, geodesicSuperslope_def, diffQuotient_ofRealFn_const_mul]
  exact EReal.liminf_const_mul_of_nonpos_of_ne_bot
    (EReal.coe_nonpos.2 hlam) (EReal.coe_ne_bot lam)

/-- Nonpositive scalar rule for `geodesicSuperslope` (`lam ≤ 0` swaps super- and subslope). -/
theorem geodesicSuperslope_ofRealFn_const_mul_of_nonpos (f : G → ℝ) {lam : ℝ} (hlam : lam ≤ 0)
    (x : G) (γ : CenteredGeodesic G x) :
    geodesicSuperslope (ofRealFn (fun z ↦ lam * f z)) x γ =
      (lam : EReal) * geodesicSubslope (ofRealFn f) x γ := by
  have := nhdsGT_zero_neBot
  rw [geodesicSuperslope_def, geodesicSubslope_def, diffQuotient_ofRealFn_const_mul]
  exact EReal.limsup_const_mul_of_nonpos_of_ne_bot
    (EReal.coe_nonpos.2 hlam) (EReal.coe_ne_bot lam)

/-- Dual nonpositive scalar rule for `dirSubderiv`: `d⁻(λ f)(x)[γ] = λ d⁺ f(x)[γ]` (`lam ≤ 0`). -/
theorem dirSubderiv_ofRealFn_const_mul_of_nonpos (f : G → ℝ) {lam : ℝ} (hlam : lam ≤ 0)
    (x : G) (γ : CenteredGeodesic G x) :
    dirSubderiv (ofRealFn (fun z ↦ lam * f z)) x γ =
      (lam : EReal) * dirSuperderiv (ofRealFn f) x γ := by
  rw [dirSubderiv_def, dirSuperderiv_def,
    funext (geodesicSubslope_ofRealFn_const_mul_of_nonpos f hlam x)]
  exact EReal.liminf_const_mul_of_nonpos_of_ne_bot
    (EReal.coe_nonpos.2 hlam) (EReal.coe_ne_bot lam)

/-- Dual nonpositive scalar rule for `dirSuperderiv`: `d⁺(λ f)(x)[γ] = λ d⁻ f(x)[γ]` for
`lam ≤ 0`. -/
theorem dirSuperderiv_ofRealFn_const_mul_of_nonpos (f : G → ℝ) {lam : ℝ} (hlam : lam ≤ 0)
    (x : G) (γ : CenteredGeodesic G x) :
    dirSuperderiv (ofRealFn (fun z ↦ lam * f z)) x γ =
      (lam : EReal) * dirSubderiv (ofRealFn f) x γ := by
  rw [dirSuperderiv_def, dirSubderiv_def,
    funext (geodesicSuperslope_ofRealFn_const_mul_of_nonpos f hlam x)]
  exact EReal.limsup_const_mul_of_nonpos_of_ne_bot
    (EReal.coe_nonpos.2 hlam) (EReal.coe_ne_bot lam)

private lemma diffQuotient_map_const_mul_of_pos {f : G → WithTop ℝ} {lam : ℝ} (hlam : 0 < lam)
    {x : G} (hx : x ∈ effDom f) (γ : CenteredGeodesic G x) {t : ℝ} (ht : 0 < t) :
    diffQuotient (fun z ↦ (f z).map (lam * ·)) x γ t =
      (lam : EReal) * diffQuotient f x γ t := by
  obtain ⟨fx, hfx⟩ := exists_eq_coe_of_mem_effDom hx
  rw [diffQuotient_apply, diffQuotient_apply, hfx, WithTop.map_coe, WithTop.toEReal_coe,
    WithTop.toEReal_coe]
  induction f (γ t) using WithTop.recTopCoe with
  | top =>
    rw [WithTop.map_top, WithTop.toEReal_top, EReal.top_sub_coe, EReal.top_sub_coe,
      EReal.top_div_of_pos_ne_top (EReal.coe_pos.2 ht) (EReal.coe_ne_top t),
      EReal.coe_mul_top_of_pos hlam]
  | coe r =>
    rw [WithTop.map_coe, WithTop.toEReal_coe, WithTop.toEReal_coe, ← EReal.coe_sub,
      ← EReal.coe_sub, ← EReal.coe_div, ← EReal.coe_div, ← EReal.coe_mul]
    congr 1; ring

/-- Positive scalar multiplication rule (`0 < lam`) for `geodesicSubslope` on `G → WithTop ℝ`. -/
theorem geodesicSubslope_map_const_mul_of_pos {f : G → WithTop ℝ} {lam : ℝ} (hlam : 0 < lam)
    {x : G} (hx : x ∈ effDom f) (γ : CenteredGeodesic G x) :
    geodesicSubslope (fun z ↦ (f z).map (lam * ·)) x γ =
      (lam : EReal) * geodesicSubslope f x γ := by
  have := nhdsGT_zero_neBot
  rw [geodesicSubslope_def, geodesicSubslope_def, liminf_congr
    (eventually_nhdsWithin_of_forall fun _ ht ↦ diffQuotient_map_const_mul_of_pos hlam hx γ ht)]
  exact EReal.liminf_const_mul_of_nonneg_of_ne_top
    (EReal.coe_nonneg.2 hlam.le) (EReal.coe_ne_top lam)

/-- Positive scalar rule (`0 < lam`) for `geodesicSuperslope` on `G → WithTop ℝ`. -/
theorem geodesicSuperslope_map_const_mul_of_pos {f : G → WithTop ℝ} {lam : ℝ} (hlam : 0 < lam)
    {x : G} (hx : x ∈ effDom f) (γ : CenteredGeodesic G x) :
    geodesicSuperslope (fun z ↦ (f z).map (lam * ·)) x γ =
      (lam : EReal) * geodesicSuperslope f x γ := by
  have := nhdsGT_zero_neBot
  rw [geodesicSuperslope_def, geodesicSuperslope_def, limsup_congr
    (eventually_nhdsWithin_of_forall fun _ ht ↦ diffQuotient_map_const_mul_of_pos hlam hx γ ht)]
  exact EReal.limsup_const_mul_of_nonneg_of_ne_top
    (EReal.coe_nonneg.2 hlam.le) (EReal.coe_ne_top lam)

/-- Positive scalar multiplication rule (`0 < lam`) for `dirSubderiv` on `G → WithTop ℝ`. -/
theorem dirSubderiv_map_const_mul_of_pos {f : G → WithTop ℝ} {lam : ℝ} (hlam : 0 < lam)
    {x : G} (hx : x ∈ effDom f) (γ : CenteredGeodesic G x) :
    dirSubderiv (fun z ↦ (f z).map (lam * ·)) x γ = (lam : EReal) * dirSubderiv f x γ := by
  rw [dirSubderiv_def, dirSubderiv_def, funext (geodesicSubslope_map_const_mul_of_pos hlam hx)]
  exact EReal.liminf_const_mul_of_nonneg_of_ne_top
    (EReal.coe_nonneg.2 hlam.le) (EReal.coe_ne_top lam)

/-- Positive scalar multiplication rule (`0 < lam`) for `dirSuperderiv` on `G → WithTop ℝ`. -/
theorem dirSuperderiv_map_const_mul_of_pos {f : G → WithTop ℝ} {lam : ℝ} (hlam : 0 < lam)
    {x : G} (hx : x ∈ effDom f) (γ : CenteredGeodesic G x) :
    dirSuperderiv (fun z ↦ (f z).map (lam * ·)) x γ = (lam : EReal) * dirSuperderiv f x γ := by
  rw [dirSuperderiv_def, dirSuperderiv_def,
    funext (geodesicSuperslope_map_const_mul_of_pos hlam hx)]
  exact EReal.limsup_const_mul_of_nonneg_of_ne_top
    (EReal.coe_nonneg.2 hlam.le) (EReal.coe_ne_top lam)

/-- Genuine-carrier counterexample to Eq. (13) without `0 ≤ lam` on `G = ℝ`
(`IsPUniformlyConvexMetricSpace ℝ 2 2`): at `x = 0`, `γ = γ_{[0, 1]}`, and `lam = -1 < 0`, both
`d⁻(λ f)(x)[γ] ≠ λ d⁻ f(x)[γ]` and `S⁻(λ f)(x)[γ] ≠ λ S⁻ f(x)[γ]`. -/
theorem neg_scalar_dirSubderiv_counterexample :
    ∃ (f : ℝ → ℝ) (x : ℝ) (γ : CenteredGeodesic ℝ x) (lam : ℝ),
      IsPUniformlyConvexMetricSpace ℝ 2 2 ∧ lam < 0 ∧
        dirSubderiv (ofRealFn (fun z ↦ lam * f z)) x γ ≠
          (lam : EReal) * dirSubderiv (ofRealFn f) x γ ∧
        geodesicSubslope (ofRealFn (fun z ↦ lam * f z)) x γ ≠
          (lam : EReal) * geodesicSubslope (ofRealFn f) x γ := by
  classical
  have := nhdsGT_zero_neBot
  let f : ℝ → ℝ := fun t ↦ if Irrational t then 0 else t
  let γ : CenteredGeodesic ℝ 0 := CenteredGeodesic.ofEndpoint 0 1
  refine ⟨f, 0, γ, -1, isPUniformlyConvexMetricSpace_real, by norm_num, ?_⟩
  have hf0 : f 0 = 0 := by simp [f]
  have hη_eval {η : CenteredGeodesic ℝ 0} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      η t = t * η.endpoint := by
    have hηeq : η = CenteredGeodesic.ofEndpoint 0 η.endpoint :=
      CenteredGeodesic.ext (CenteredGeodesic.endpoint_ofEndpoint 0 η.endpoint).symm
    conv_lhs => rw [hηeq, CenteredGeodesic.ofEndpoint_apply]
    rw [uniqueGeodesic_eq_lineMap 0 η.endpoint ht, smul_zero, zero_add, smul_eq_mul]
  have hfreq {w : ℝ} (hw : 0 < w) {P : ℝ → Prop}
      (hex : ∀ δ ∈ Ioc (0 : ℝ) 1, ∃ s ∈ Ioo 0 (δ * w), P (s / w)) :
      ∃ᶠ t in 𝓝[>] (0 : ℝ), P t := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hV
    obtain ⟨s, hs, hP⟩ := hex (min δ 1) ⟨lt_min hδ zero_lt_one, min_le_right δ 1⟩
    refine ⟨s / w, hVU ⟨hball ?_, div_pos hs.1 hw⟩, hP⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (div_pos hs.1 hw)]
    exact ((div_lt_iff₀ hw).2 hs.2).trans_le (min_le_left δ 1)
  have hsub_pos {η : CenteredGeodesic ℝ 0} (hη : 0 < η.endpoint) :
      geodesicSubslope (ofRealFn f) 0 η = 0 := by
    rw [geodesicSubslope_def]
    apply le_antisymm
    · refine liminf_le_of_frequently_le (hfreq hη fun δ hδ ↦ ?_)
      obtain ⟨s, hs, hsIrr⟩ := dense_irrational.inter_open_nonempty (Ioo 0 (δ * η.endpoint))
        isOpen_Ioo
        ⟨δ * η.endpoint / 2, half_pos (mul_pos hδ.1 hη), half_lt_self (mul_pos hδ.1 hη)⟩
      refine ⟨s, hs, ?_⟩
      have ht : s / η.endpoint ∈ Icc (0 : ℝ) 1 :=
        ⟨(div_pos hs.1 hη).le, ((div_lt_iff₀ hη).2 hs.2).le.trans hδ.2⟩
      rw [diffQuotient_ofRealFn, hη_eval ht, div_mul_cancel₀ s hη.ne', hf0]
      have hsIrr' : Irrational s := hsIrr
      simp [f, hsIrr']
    · refine (liminf_const (0 : EReal)).symm.trans_le (liminf_le_liminf ?_)
      refine Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
      rw [diffQuotient_ofRealFn, hη_eval ⟨ht.1.le, ht.2.le⟩, hf0, sub_zero, EReal.coe_nonneg]
      by_cases hirr : Irrational (t * η.endpoint) <;>
        simp [f, hirr, mul_div_cancel_left₀ _ ht.1.ne', hη.le]
  have hsup_pos {η : CenteredGeodesic ℝ 0} (hη : 0 < η.endpoint) :
      geodesicSuperslope (ofRealFn f) 0 η = (η.endpoint : EReal) := by
    rw [geodesicSuperslope_def]
    apply le_antisymm
    · refine (limsup_le_limsup ?_).trans_eq (limsup_const (η.endpoint : EReal))
      refine Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
      rw [diffQuotient_ofRealFn, hη_eval ⟨ht.1.le, ht.2.le⟩, hf0, sub_zero, EReal.coe_le_coe_iff]
      by_cases hirr : Irrational (t * η.endpoint) <;>
        simp [f, hirr, mul_div_cancel_left₀ _ ht.1.ne', hη.le]
    · refine le_limsup_of_frequently_le (hfreq hη fun δ hδ ↦ ?_)
      obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn (mul_pos hδ.1 hη)
      have hq_pos : 0 < (q : ℝ) := by exact_mod_cast hq0
      refine ⟨q, ⟨hq_pos, hq1⟩, ?_⟩
      have ht : (q : ℝ) / η.endpoint ∈ Icc (0 : ℝ) 1 :=
        ⟨(div_pos hq_pos hη).le, ((div_lt_iff₀ hη).2 hq1).le.trans hδ.2⟩
      rw [diffQuotient_ofRealFn, hη_eval ht, div_mul_cancel₀ (q : ℝ) hη.ne', hf0, sub_zero]
      simp [f, Rat.not_irrational q, div_div_cancel₀ hq_pos.ne']
  have heq_end : ⇑(CenteredGeodesic.endpointIsometryEquiv (0 : ℝ)) = CenteredGeodesic.endpoint :=
    funext CenteredGeodesic.endpointIsometryEquiv_apply
  have hcont_end : Continuous (CenteredGeodesic.endpoint (X := ℝ) (x := 0)) :=
    heq_end ▸ (CenteredGeodesic.endpointIsometryEquiv (0 : ℝ)).continuous
  have hmem_pos : {η : CenteredGeodesic ℝ 0 | 0 < η.endpoint} ∈ 𝓝 γ :=
    (isOpen_lt continuous_const hcont_end).mem_nhds (by simp [γ])
  have hdirSub_f : dirSubderiv (ofRealFn f) 0 γ = 0 := by
    rw [dirSubderiv_def, liminf_congr (Filter.eventually_of_mem hmem_pos fun _ hη ↦ hsub_pos hη),
      liminf_const]
  have hdirSup_f : dirSuperderiv (ofRealFn f) 0 γ = 1 := by
    rw [dirSuperderiv_def,
      limsup_congr (Filter.eventually_of_mem hmem_pos fun _ hη ↦ hsup_pos hη)]
    have htend_end : Tendsto CenteredGeodesic.endpoint (𝓝 γ) (𝓝 (1 : ℝ)) := by
      simpa only [γ, CenteredGeodesic.endpoint_ofEndpoint] using
        (hcont_end.continuousAt (x := γ)).tendsto
    exact (EReal.tendsto_coe.2 htend_end).limsup_eq
  refine ⟨?_, ?_⟩
  · rw [dirSubderiv_ofRealFn_const_mul_of_nonpos f (by norm_num : (-1 : ℝ) ≤ 0) 0 γ, hdirSup_f,
      hdirSub_f, mul_one, mul_zero]
    exact EReal.coe_ne_zero.2 (by norm_num)
  · rw [geodesicSubslope_ofRealFn_const_mul_of_nonpos f (by norm_num : (-1 : ℝ) ≤ 0) 0 γ,
      hsup_pos (by simp [γ]), hsub_pos (by simp [γ])]
    simp [γ]

private lemma diffQuotient_ofRealFn_const (c : ℝ) (x : G) (γ : CenteredGeodesic G x) :
    diffQuotient (ofRealFn (fun _ : G ↦ c)) x γ = fun _ ↦ 0 := by
  ext t; rw [diffQuotient_ofRealFn]; simp

/-- Every constant real function is directionally differentiable with zero derivative. -/
theorem isDirDiffAt_ofRealFn_const (c : ℝ) (x : G) (γ : CenteredGeodesic G x) :
    IsDirDiffAt (ofRealFn (fun _ : G ↦ c)) x γ := by
  have := nhdsGT_zero_neBot
  have hsub : geodesicSubslope (ofRealFn (fun _ : G ↦ c)) x = fun _ ↦ 0 :=
    funext fun η ↦ by rw [geodesicSubslope_def, diffQuotient_ofRealFn_const, liminf_const]
  have hsup : geodesicSuperslope (ofRealFn (fun _ : G ↦ c)) x = fun _ ↦ 0 :=
    funext fun η ↦ by rw [geodesicSuperslope_def, diffQuotient_ofRealFn_const, limsup_const]
  rw [isDirDiffAt_iff, dirSubderiv_def, dirSuperderiv_def, hsub, hsup, liminf_const, limsup_const]
  exact ⟨by simp, rfl, EReal.coe_ne_bot 0, EReal.coe_ne_top 0⟩

/-- The directional derivative of a constant real function vanishes. -/
theorem dirDeriv_ofRealFn_const (c : ℝ) (x : G) (γ : CenteredGeodesic G x) :
    dirDeriv (ofRealFn (fun _ : G ↦ c)) x γ = 0 := by
  have := nhdsGT_zero_neBot
  rw [dirDeriv_def, geodesicSubslope_def, diffQuotient_ofRealFn_const, liminf_const,
    EReal.toReal_zero]

/-- Radial directional differentiability is closed under `lam * f + g` for every `lam : ℝ`. -/
theorem HasRadialDirDerivAt.linear_comb {f g : G → ℝ} {x : G} {γ : CenteredGeodesic G x}
    (lam : ℝ) (hf : HasRadialDirDerivAt (ofRealFn f) x γ)
    (hg : HasRadialDirDerivAt (ofRealFn g) x γ) :
    HasRadialDirDerivAt (ofRealFn (fun z ↦ lam * f z + g z)) x γ :=
  hasRadialDirDerivAt_ofRealFn_of_tendsto <|
    ((hf.tendsto_diffQuotient_ofRealFn.const_mul lam).add
      hg.tendsto_diffQuotient_ofRealFn).congr fun _ ↦ by ring

/-- Radial linear combination formula for `dirDeriv` for every `lam : ℝ`. -/
theorem dirDeriv_ofRealFn_linear_comb_of_radial {f g : G → ℝ} {x : G} {γ : CenteredGeodesic G x}
    (lam : ℝ) (hf : HasRadialDirDerivAt (ofRealFn f) x γ)
    (hg : HasRadialDirDerivAt (ofRealFn g) x γ) :
    dirDeriv (ofRealFn (fun z ↦ lam * f z + g z)) x γ =
      lam * dirDeriv (ofRealFn f) x γ + dirDeriv (ofRealFn g) x γ :=
  dirDeriv_ofRealFn_eq_of_tendsto <|
    ((hf.tendsto_diffQuotient_ofRealFn.const_mul lam).add
      hg.tendsto_diffQuotient_ofRealFn).congr fun _ ↦ by ring

/-- Radial linear combination formula for `normDirDeriv` for every `lam : ℝ`. -/
theorem normDirDeriv_ofRealFn_linear_comb_of_radial {f g : G → ℝ} {x : G}
    {γ : CenteredGeodesic G x} (lam : ℝ) (hf : HasRadialDirDerivAt (ofRealFn f) x γ)
    (hg : HasRadialDirDerivAt (ofRealFn g) x γ) :
    normDirDeriv (ofRealFn (fun z ↦ lam * f z + g z)) x γ =
      lam * normDirDeriv (ofRealFn f) x γ + normDirDeriv (ofRealFn g) x γ := by
  rw [normDirDeriv_def, normDirDeriv_def, normDirDeriv_def,
    dirDeriv_ofRealFn_linear_comb_of_radial lam hf hg]
  ring

/-- Proposition 2.3 (Eq. (14)): if `ofRealFn f` and `ofRealFn g` are
directionally differentiable at `x` in direction `γ`, then for **every** `lam : ℝ`,
`ofRealFn (fun z ↦ lam * f z + g z)` is directionally differentiable at `x` in direction `γ`. -/
theorem IsDirDiffAt.linear_comb {f g : G → ℝ} {x : G} {γ : CenteredGeodesic G x} (lam : ℝ)
    (hf : IsDirDiffAt (ofRealFn f) x γ) (hg : IsDirDiffAt (ofRealFn g) x γ) :
    IsDirDiffAt (ofRealFn (fun z ↦ lam * f z + g z)) x γ := by
  set v : ℝ := lam * dirDeriv (ofRealFn f) x γ + dirDeriv (ofRealFn g) x γ
  have hsub_mul : dirSubderiv (ofRealFn (fun z ↦ lam * f z)) x γ =
      ((lam * dirDeriv (ofRealFn f) x γ : ℝ) : EReal) := by
    rcases le_or_gt 0 lam with hlam | hlam
    · rw [dirSubderiv_ofRealFn_const_mul_of_nonneg f hlam x γ, hf.dirSubderiv_eq, EReal.coe_mul]
    · rw [dirSubderiv_ofRealFn_const_mul_of_nonpos f hlam.le x γ, hf.dirSuperderiv_eq,
        EReal.coe_mul]
  have hsup_mul : dirSuperderiv (ofRealFn (fun z ↦ lam * f z)) x γ =
      ((lam * dirDeriv (ofRealFn f) x γ : ℝ) : EReal) := by
    rcases le_or_gt 0 lam with hlam | hlam
    · rw [dirSuperderiv_ofRealFn_const_mul_of_nonneg f hlam x γ, hf.dirSuperderiv_eq,
        EReal.coe_mul]
    · rw [dirSuperderiv_ofRealFn_const_mul_of_nonpos f hlam.le x γ, hf.dirSubderiv_eq,
        EReal.coe_mul]
  have hadd_fn : ofRealFn (fun z ↦ lam * f z + g z) =
      ofRealFn (fun z ↦ lam * f z) + ofRealFn g := by
    ext z; simp [ofRealFn_apply, WithTop.coe_add]
  have hlow : (v : EReal) ≤ dirSubderiv (ofRealFn (fun z ↦ lam * f z + g z)) x γ := by
    rw [hadd_fn]
    exact (by rw [hsub_mul, hg.dirSubderiv_eq, ← EReal.coe_add] : (v : EReal) = _).trans_le
      (le_dirSubderiv_add (by simp) (by simp) γ)
  have hhigh : dirSuperderiv (ofRealFn (fun z ↦ lam * f z + g z)) x γ ≤ (v : EReal) := by
    rw [hadd_fn]
    refine (dirSuperderiv_add_le (by simp) (by simp) γ (.inl (hsup_mul ▸ EReal.coe_ne_bot _))
      (.inl (hsup_mul ▸ EReal.coe_ne_top _))).trans_eq ?_
    rw [hsup_mul, hg.dirSuperderiv_eq, ← EReal.coe_add]
  have hle := dirSubderiv_le_dirSuperderiv (ofRealFn (fun z ↦ lam * f z + g z)) x γ
  have hdsub : dirSubderiv (ofRealFn (fun z ↦ lam * f z + g z)) x γ = (v : EReal) :=
    le_antisymm (hle.trans hhigh) hlow
  have hdsup : dirSuperderiv (ofRealFn (fun z ↦ lam * f z + g z)) x γ = (v : EReal) :=
    le_antisymm hhigh (hlow.trans hle)
  rw [isDirDiffAt_iff, hdsub, hdsup]
  exact ⟨by simp, rfl, EReal.coe_ne_bot v, EReal.coe_ne_top v⟩

/-- Scalar multiple closure for `IsDirDiffAt (ofRealFn f)` for every `lam : ℝ`. -/
theorem IsDirDiffAt.const_mul {f : G → ℝ} {x : G} {γ : CenteredGeodesic G x} (lam : ℝ)
    (hf : IsDirDiffAt (ofRealFn f) x γ) :
    IsDirDiffAt (ofRealFn (fun z ↦ lam * f z)) x γ := by
  simpa only [add_zero] using hf.linear_comb lam (isDirDiffAt_ofRealFn_const 0 x γ)

/-- Binary sum closure for `IsDirDiffAt (ofRealFn f)`. -/
theorem IsDirDiffAt.add {f g : G → ℝ} {x : G} {γ : CenteredGeodesic G x}
    (hf : IsDirDiffAt (ofRealFn f) x γ) (hg : IsDirDiffAt (ofRealFn g) x γ) :
    IsDirDiffAt (ofRealFn (fun z ↦ f z + g z)) x γ := by
  simpa only [one_mul] using hf.linear_comb 1 hg

/-- Proposition 2.3 (Eq. (14)): `dirDeriv` of `lam * f + g` for all `lam : ℝ`. -/
theorem dirDeriv_ofRealFn_linear_comb {f g : G → ℝ} {x : G} {γ : CenteredGeodesic G x} (lam : ℝ)
    (hf : IsDirDiffAt (ofRealFn f) x γ) (hg : IsDirDiffAt (ofRealFn g) x γ) :
    dirDeriv (ofRealFn (fun z ↦ lam * f z + g z)) x γ =
      lam * dirDeriv (ofRealFn f) x γ + dirDeriv (ofRealFn g) x γ :=
  dirDeriv_ofRealFn_linear_comb_of_radial lam hf.hasRadialDirDerivAt hg.hasRadialDirDerivAt

/-- `normDirDeriv` of `lam * f + g` for directionally differentiable `f, g` and `lam : ℝ`. -/
theorem normDirDeriv_ofRealFn_linear_comb {f g : G → ℝ} {x : G} {γ : CenteredGeodesic G x}
    (lam : ℝ) (hf : IsDirDiffAt (ofRealFn f) x γ) (hg : IsDirDiffAt (ofRealFn g) x γ) :
    normDirDeriv (ofRealFn (fun z ↦ lam * f z + g z)) x γ =
      lam * normDirDeriv (ofRealFn f) x γ + normDirDeriv (ofRealFn g) x γ :=
  normDirDeriv_ofRealFn_linear_comb_of_radial lam hf.hasRadialDirDerivAt hg.hasRadialDirDerivAt

/-- Finite sum closure for `HasRadialDirDerivAt` over `s : Finset ι`. -/
theorem hasRadialDirDerivAt_ofRealFn_sum {ι : Type*} (s : Finset ι) (f : ι → G → ℝ) {x : G}
    {γ : CenteredGeodesic G x} (hf : ∀ j ∈ s, HasRadialDirDerivAt (ofRealFn (f j)) x γ) :
    HasRadialDirDerivAt (ofRealFn (fun z ↦ ∑ j ∈ s, f j z)) x γ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (isDirDiffAt_ofRealFn_const 0 x γ).hasRadialDirDerivAt
  | insert a s ha ih =>
    have hsum : (fun z ↦ ∑ j ∈ insert a s, f j z) = fun z ↦ 1 * f a z + ∑ j ∈ s, f j z :=
      funext fun z ↦ by rw [Finset.sum_insert ha, one_mul]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).linear_comb 1
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Finite sum formula for `dirDeriv` under radial directional differentiability. -/
theorem dirDeriv_ofRealFn_sum_of_radial {ι : Type*} (s : Finset ι) (f : ι → G → ℝ) {x : G}
    {γ : CenteredGeodesic G x} (hf : ∀ j ∈ s, HasRadialDirDerivAt (ofRealFn (f j)) x γ) :
    dirDeriv (ofRealFn (fun z ↦ ∑ j ∈ s, f j z)) x γ =
      ∑ j ∈ s, dirDeriv (ofRealFn (f j)) x γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using dirDeriv_ofRealFn_const 0 x γ
  | insert a s ha ih =>
    have hsum : (fun z ↦ ∑ j ∈ insert a s, f j z) = fun z ↦ 1 * f a z + ∑ j ∈ s, f j z :=
      funext fun z ↦ by rw [Finset.sum_insert ha, one_mul]
    have hrad_s := hasRadialDirDerivAt_ofRealFn_sum s f fun j hj ↦
      hf j (Finset.mem_insert_of_mem hj)
    rw [hsum,
      dirDeriv_ofRealFn_linear_comb_of_radial 1 (hf a (Finset.mem_insert_self a s)) hrad_s,
      one_mul, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj), Finset.sum_insert ha]

/-- Finite sum formula for `normDirDeriv` under radial directional differentiability. -/
theorem normDirDeriv_ofRealFn_sum_of_radial {ι : Type*} (s : Finset ι) (f : ι → G → ℝ) {x : G}
    {γ : CenteredGeodesic G x} (hf : ∀ j ∈ s, HasRadialDirDerivAt (ofRealFn (f j)) x γ) :
    normDirDeriv (ofRealFn (fun z ↦ ∑ j ∈ s, f j z)) x γ =
      ∑ j ∈ s, normDirDeriv (ofRealFn (f j)) x γ := by
  rw [normDirDeriv_def, dirDeriv_ofRealFn_sum_of_radial s f hf, Finset.sum_div]
  simp_rw [normDirDeriv_def]

/-- Section 5 finite sum rule (Eq. (50), lines 1129–1132): `IsDirDiffAt` of
`∑ j ∈ s, f j z`. -/
theorem isDirDiffAt_ofRealFn_sum {ι : Type*} (s : Finset ι) (f : ι → G → ℝ) {x : G}
    {γ : CenteredGeodesic G x} (hf : ∀ j ∈ s, IsDirDiffAt (ofRealFn (f j)) x γ) :
    IsDirDiffAt (ofRealFn (fun z ↦ ∑ j ∈ s, f j z)) x γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isDirDiffAt_ofRealFn_const 0 x γ
  | insert a s ha ih =>
    have hsum : (fun z ↦ ∑ j ∈ insert a s, f j z) = fun z ↦ f a z + ∑ j ∈ s, f j z :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Section 5 finite sum rule for `dirDeriv` under directional differentiability. -/
theorem dirDeriv_ofRealFn_sum {ι : Type*} (s : Finset ι) (f : ι → G → ℝ) {x : G}
    {γ : CenteredGeodesic G x} (hf : ∀ j ∈ s, IsDirDiffAt (ofRealFn (f j)) x γ) :
    dirDeriv (ofRealFn (fun z ↦ ∑ j ∈ s, f j z)) x γ =
      ∑ j ∈ s, dirDeriv (ofRealFn (f j)) x γ :=
  dirDeriv_ofRealFn_sum_of_radial s f fun j hj ↦ (hf j hj).hasRadialDirDerivAt

/-- Section 5 finite sum rule (Eq. (50), lines 1129–1132) for `normDirDeriv`. -/
theorem normDirDeriv_ofRealFn_sum {ι : Type*} (s : Finset ι) (f : ι → G → ℝ) {x : G}
    {γ : CenteredGeodesic G x} (hf : ∀ j ∈ s, IsDirDiffAt (ofRealFn (f j)) x γ) :
    normDirDeriv (ofRealFn (fun z ↦ ∑ j ∈ s, f j z)) x γ =
      ∑ j ∈ s, normDirDeriv (ofRealFn (f j)) x γ :=
  normDirDeriv_ofRealFn_sum_of_radial s f fun j hj ↦ (hf j hj).hasRadialDirDerivAt

end CalculusRules

/-! ### 4. Geodesic Truncation Identities and Subderivative Inequalities (Remark 2.4) -/

section GeodesicTruncation

private lemma map_const_mul_nhdsGT_zero {lam : ℝ} (hlam : 0 < lam) :
    Filter.map (fun t : ℝ ↦ lam * t) (𝓝[>] (0 : ℝ)) = 𝓝[>] (0 : ℝ) := by
  have hle {c : ℝ} (hc : 0 < c) :
      Filter.map (fun t : ℝ ↦ c * t) (𝓝[>] (0 : ℝ)) ≤ 𝓝[>] (0 : ℝ) := by
    have hcont : Continuous (fun t : ℝ ↦ c * t) := continuous_const.mul continuous_id
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun _ ht ↦ mul_pos hc ht⟩
    simpa only [mul_zero] using (hcont.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  refine le_antisymm (hle hlam) ?_
  have hcomp : (fun t : ℝ ↦ lam * (lam⁻¹ * t)) = id := funext (mul_inv_cancel_left₀ hlam.ne')
  calc 𝓝[>] (0 : ℝ) = Filter.map (fun t : ℝ ↦ lam * (lam⁻¹ * t)) (𝓝[>] (0 : ℝ)) := by
          rw [hcomp, Filter.map_id]
    _ = Filter.map (fun t : ℝ ↦ lam * t) (Filter.map (fun t : ℝ ↦ lam⁻¹ * t) (𝓝[>] (0 : ℝ))) :=
          Filter.map_map.symm
    _ ≤ Filter.map (fun t : ℝ ↦ lam * t) (𝓝[>] (0 : ℝ)) := Filter.map_mono (hle (inv_pos.2 hlam))

private lemma ereal_coe_mul_div_coe_mul (a : EReal) {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    (lam : EReal) * (a / ((lam * t : ℝ) : EReal)) = a / (t : EReal) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← EReal.coe_inv, ← EReal.coe_inv, mul_left_comm,
    ← EReal.coe_mul]
  congr 2; rw [_root_.mul_inv, ← mul_assoc, mul_inv_cancel₀ hlam, one_mul]

private lemma toReal_coe_mul_of_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (s : EReal) :
    ((lam : EReal) * s).toReal = lam * s.toReal := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · simp
  · induction s with
    | bot => simp [EReal.coe_mul_bot_of_pos hpos]
    | coe r => rw [← EReal.coe_mul, EReal.toReal_coe, EReal.toReal_coe]
    | top => simp [EReal.coe_mul_top_of_pos hpos]

section UniquelyGeodesicTruncation

variable {G : Type*} [MetricSpace G] [IsUniquelyGeodesicSpace G]

/-- Nontriviality of a truncated geodesic endpoint for `x ≠ y` and `lam ∈ Ioc 0 1`. -/
theorem uniqueGeodesic_ne_left_of_mem_Ioc {x y : G} (hxy : x ≠ y) {lam : ℝ}
    (hlam : lam ∈ Ioc (0 : ℝ) 1) : uniqueGeodesic x y lam ≠ x := fun heq ↦ by
  have hd := dist_left_uniqueGeodesic x y ⟨hlam.1.le, hlam.2⟩
  rw [heq, dist_self] at hd
  exact hxy (dist_eq_zero.1 ((mul_eq_zero.1 hd.symm).resolve_left hlam.1.ne'))

private lemma diffQuotient_ofEndpoint_trunc_eventuallyEq (f : G → WithTop ℝ) (x y : G) {lam : ℝ}
    (hlam : lam ∈ Ioc (0 : ℝ) 1) :
    diffQuotient f x (CenteredGeodesic.ofEndpoint x (uniqueGeodesic x y lam)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t ↦ (lam : EReal) * diffQuotient f x (CenteredGeodesic.ofEndpoint x y) (lam * t) := by
  refine Filter.eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
  change diffQuotient f x (CenteredGeodesic.ofEndpoint x (uniqueGeodesic x y lam)) t =
    (lam : EReal) * diffQuotient f x (CenteredGeodesic.ofEndpoint x y) (lam * t)
  rw [diffQuotient_apply, diffQuotient_apply, CenteredGeodesic.ofEndpoint_apply,
    CenteredGeodesic.ofEndpoint_apply,
    uniqueGeodesic_trunc x y ⟨hlam.1.le, hlam.2⟩ ⟨ht.1.le, ht.2⟩,
    ereal_coe_mul_div_coe_mul _ hlam.1.ne' t]

/-- Remark 2.4 (line 390): for `lam ∈ Ioc 0 1` and
`z = uniqueGeodesic x y lam`, `S⁻ f(x)[γ_{[x,z]}] = λ S⁻ f(x)[γ_{[x,y]}]`. -/
theorem geodesicSubslope_ofEndpoint_trunc (f : G → WithTop ℝ) (x y : G) {lam : ℝ}
    (hlam : lam ∈ Ioc (0 : ℝ) 1) :
    geodesicSubslope f x (CenteredGeodesic.ofEndpoint x (uniqueGeodesic x y lam)) =
      (lam : EReal) * geodesicSubslope f x (CenteredGeodesic.ofEndpoint x y) := by
  have := nhdsGT_zero_neBot
  rw [geodesicSubslope_def, geodesicSubslope_def,
    liminf_congr (diffQuotient_ofEndpoint_trunc_eventuallyEq f x y hlam),
    EReal.liminf_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hlam.1.le)
      (EReal.coe_ne_top lam)]
  congr 1
  exact (Filter.liminf_comp (diffQuotient f x (CenteredGeodesic.ofEndpoint x y))
    (fun t : ℝ ↦ lam * t) (𝓝[>] (0 : ℝ))).trans (by rw [map_const_mul_nhdsGT_zero hlam.1])

/-- Dual superslope truncation identity: for `lam ∈ Ioc 0 1`
and `z = uniqueGeodesic x y lam`, `S⁺ f(x)[γ_{[x,z]}] = λ S⁺ f(x)[γ_{[x,y]}]`. -/
theorem geodesicSuperslope_ofEndpoint_trunc (f : G → WithTop ℝ) (x y : G) {lam : ℝ}
    (hlam : lam ∈ Ioc (0 : ℝ) 1) :
    geodesicSuperslope f x (CenteredGeodesic.ofEndpoint x (uniqueGeodesic x y lam)) =
      (lam : EReal) * geodesicSuperslope f x (CenteredGeodesic.ofEndpoint x y) := by
  have := nhdsGT_zero_neBot
  rw [geodesicSuperslope_def, geodesicSuperslope_def,
    limsup_congr (diffQuotient_ofEndpoint_trunc_eventuallyEq f x y hlam),
    EReal.limsup_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hlam.1.le)
      (EReal.coe_ne_top lam)]
  congr 1
  exact (Filter.limsup_comp (diffQuotient f x (CenteredGeodesic.ofEndpoint x y))
    (fun t : ℝ ↦ lam * t) (𝓝[>] (0 : ℝ))).trans (by rw [map_const_mul_nhdsGT_zero hlam.1])

/-- Remark 2.4: radial directional differentiability is
preserved under geodesic prefix truncation `z = uniqueGeodesic x y lam` for `lam ∈ Ioc 0 1`. -/
theorem HasRadialDirDerivAt.ofEndpoint_trunc {f : G → WithTop ℝ} {x y : G} {lam : ℝ}
    (h : HasRadialDirDerivAt f x (CenteredGeodesic.ofEndpoint x y))
    (hlam : lam ∈ Ioc (0 : ℝ) 1) :
    HasRadialDirDerivAt f x (CenteredGeodesic.ofEndpoint x (uniqueGeodesic x y lam)) := by
  rw [hasRadialDirDerivAt_iff, geodesicSubslope_ofEndpoint_trunc f x y hlam,
    geodesicSuperslope_ofEndpoint_trunc f x y hlam, h.geodesicSubslope_eq,
    h.geodesicSuperslope_eq, ← EReal.coe_mul]
  exact ⟨(hasRadialDirDerivAt_iff.1 h).1, rfl, EReal.coe_ne_bot _, EReal.coe_ne_top _⟩

/-- Remark 2.4 (line 396):
`df(x)[γ_{[x,z]}] = λ df(x)[γ_{[x,y]}]` for `z = uniqueGeodesic x y lam` and `lam ∈ Ioc 0 1`. -/
theorem dirDeriv_ofEndpoint_trunc (f : G → WithTop ℝ) (x y : G) {lam : ℝ}
    (hlam : lam ∈ Ioc (0 : ℝ) 1) :
    dirDeriv f x (CenteredGeodesic.ofEndpoint x (uniqueGeodesic x y lam)) =
      lam * dirDeriv f x (CenteredGeodesic.ofEndpoint x y) := by
  rw [dirDeriv_def, dirDeriv_def, geodesicSubslope_ofEndpoint_trunc f x y hlam,
    toReal_coe_mul_of_nonneg hlam.1.le]

/-- Remark 2.4 (line 396): scale invariance of `normDirDeriv`
under geodesic prefix truncation `z = uniqueGeodesic x y lam` for `lam ∈ Ioc 0 1`. -/
theorem normDirDeriv_ofEndpoint_trunc (f : G → WithTop ℝ) (x y : G) {lam : ℝ}
    (hlam : lam ∈ Ioc (0 : ℝ) 1) :
    normDirDeriv f x (CenteredGeodesic.ofEndpoint x (uniqueGeodesic x y lam)) =
      normDirDeriv f x (CenteredGeodesic.ofEndpoint x y) := by
  rw [normDirDeriv_def, normDirDeriv_def, dirDeriv_ofEndpoint_trunc f x y hlam,
    CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one, CenteredGeodesic.endpoint_ofEndpoint,
    CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one, CenteredGeodesic.endpoint_ofEndpoint,
    dist_left_uniqueGeodesic x y ⟨hlam.1.le, hlam.2⟩, mul_div_mul_left _ _ hlam.1.ne']

end UniquelyGeodesicTruncation

section PUniformTruncation

variable {G : Type*} [MetricSpace G] {p c : ℝ} [IsPUniformlyConvexMetricSpace G p c]

private lemma tendsto_truncMap {x y : G} {lam : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) 1) :
    Tendsto ((CenteredGeodesic.endpointIsometryEquiv x).symm ∘ (fun w ↦ uniqueGeodesic x w lam) ∘
        CenteredGeodesic.endpointIsometryEquiv x)
      (𝓝 (CenteredGeodesic.ofEndpoint x y))
      (𝓝 (CenteredGeodesic.ofEndpoint x (uniqueGeodesic x y lam))) := by
  have hΦ_cont : Continuous ((CenteredGeodesic.endpointIsometryEquiv x).symm ∘
      (fun w ↦ uniqueGeodesic x w lam) ∘ CenteredGeodesic.endpointIsometryEquiv x) :=
    (CenteredGeodesic.endpointIsometryEquiv x).symm.continuous.comp
      ((IsPUniformlyConvexMetricSpace.continuous_uniqueGeodesic_right (X := G) (p := p) (c := c) x
        ⟨hlam.1.le, hlam.2⟩).comp (CenteredGeodesic.endpointIsometryEquiv x).continuous)
  simpa only [Function.comp_apply, CenteredGeodesic.endpointIsometryEquiv_apply,
    CenteredGeodesic.endpoint_ofEndpoint, CenteredGeodesic.endpointIsometryEquiv_symm_apply] using
    (hΦ_cont.continuousAt (x := CenteredGeodesic.ofEndpoint x y)).tendsto

/-- Remark 2.4 (line 394): in a `p`-uniformly convex metric
space, `d⁻ f(x)[γ_{[x,z]}] ≤ λ d⁻ f(x)[γ_{[x,y]}]` for `lam ∈ Ioc 0 1` and
`z = uniqueGeodesic x y lam`. -/
theorem dirSubderiv_ofEndpoint_trunc_le (f : G → WithTop ℝ) (x y : G) {lam : ℝ}
    (hlam : lam ∈ Ioc (0 : ℝ) 1) :
    dirSubderiv f x (CenteredGeodesic.ofEndpoint x (uniqueGeodesic x y lam)) ≤
      (lam : EReal) * dirSubderiv f x (CenteredGeodesic.ofEndpoint x y) := by
  rw [dirSubderiv_def, dirSubderiv_def]
  refine (tendsto_truncMap (p := p) (c := c) hlam).liminf_le_liminf_comp.trans_eq ?_
  have hcomp : (geodesicSubslope f x ∘ ((CenteredGeodesic.endpointIsometryEquiv x).symm ∘
      (fun w ↦ uniqueGeodesic x w lam) ∘ CenteredGeodesic.endpointIsometryEquiv x)) =
      fun η ↦ (lam : EReal) * geodesicSubslope f x η := by
    ext η
    have hη : CenteredGeodesic.ofEndpoint x η.endpoint = η :=
      CenteredGeodesic.ext (CenteredGeodesic.endpoint_ofEndpoint x η.endpoint)
    simpa only [Function.comp_apply, CenteredGeodesic.endpointIsometryEquiv_apply,
      CenteredGeodesic.endpointIsometryEquiv_symm_apply, hη] using
      geodesicSubslope_ofEndpoint_trunc f x η.endpoint hlam
  rw [hcomp]
  exact EReal.liminf_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hlam.1.le)
    (EReal.coe_ne_top lam)

/-- Dual superderivative truncation inequality in a `p`-uniformly convex metric space:
`λ d⁺ f(x)[γ_{[x,y]}] ≤ d⁺ f(x)[γ_{[x,z]}]` for `lam ∈ Ioc 0 1` and
`z = uniqueGeodesic x y lam`. -/
theorem dirSuperderiv_ofEndpoint_trunc_ge (f : G → WithTop ℝ) (x y : G) {lam : ℝ}
    (hlam : lam ∈ Ioc (0 : ℝ) 1) :
    (lam : EReal) * dirSuperderiv f x (CenteredGeodesic.ofEndpoint x y) ≤
      dirSuperderiv f x (CenteredGeodesic.ofEndpoint x (uniqueGeodesic x y lam)) := by
  rw [dirSuperderiv_def, dirSuperderiv_def]
  refine (le_of_eq ?_).trans (tendsto_truncMap (p := p) (c := c) hlam).limsup_comp_le_limsup
  have hcomp : (geodesicSuperslope f x ∘ ((CenteredGeodesic.endpointIsometryEquiv x).symm ∘
      (fun w ↦ uniqueGeodesic x w lam) ∘ CenteredGeodesic.endpointIsometryEquiv x)) =
      fun η ↦ (lam : EReal) * geodesicSuperslope f x η := by
    ext η
    have hη : CenteredGeodesic.ofEndpoint x η.endpoint = η :=
      CenteredGeodesic.ext (CenteredGeodesic.endpoint_ofEndpoint x η.endpoint)
    simpa only [Function.comp_apply, CenteredGeodesic.endpointIsometryEquiv_apply,
      CenteredGeodesic.endpointIsometryEquiv_symm_apply, hη] using
      geodesicSuperslope_ofEndpoint_trunc f x η.endpoint hlam
  rw [hcomp]
  exact (EReal.limsup_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hlam.1.le)
    (EReal.coe_ne_top lam)).symm

end PUniformTruncation

end GeodesicTruncation

/-! ### 5. First-Order Necessary and Sufficient Optimality Conditions (Theorem 2.5) -/

section OptimalityConditions

variable {G : Type*} [MetricSpace G] [IsUniquelyGeodesicSpace G]

/-- First-order necessary slope condition (Theorem 2.5 proof, line 428): at any local minimizer
`xBar` of `f`, `0 ≤ S⁻ f(xBar)[γ]` for every `γ ∈ G_{xBar}`. -/
theorem IsLocalMinimizer.geodesicSubslope_nonneg_all {f : G → WithTop ℝ} {xBar : G}
    (hmin : IsLocalMinimizer f xBar) (γ : CenteredGeodesic G xBar) :
    0 ≤ geodesicSubslope f xBar γ := by
  have := nhdsGT_zero_neBot
  obtain ⟨hxDom, r, hr, hball⟩ := isLocalMinimizer_iff.1 hmin
  obtain ⟨fx, hfx⟩ := exists_eq_coe_of_mem_effDom hxDom
  have hdenom : 0 < dist xBar γ.endpoint + 1 := add_pos_of_nonneg_of_pos dist_nonneg zero_lt_one
  set δ : ℝ := min 1 (r / (dist xBar γ.endpoint + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hr hdenom)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : EReal) ≤ diffQuotient f xBar γ t := by
    refine Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) fun t ht ↦ ?_
    have ht1 : t ≤ 1 := ht.2.le.trans (min_le_left _ _)
    have hγeq : γ = CenteredGeodesic.ofEndpoint xBar γ.endpoint :=
      CenteredGeodesic.ext (CenteredGeodesic.endpoint_ofEndpoint xBar γ.endpoint).symm
    have hmem_ball : γ t ∈ closedBall xBar r := by
      rw [mem_closedBall, dist_comm]; conv_lhs => rw [hγeq, CenteredGeodesic.ofEndpoint_apply]
      rw [dist_left_uniqueGeodesic xBar γ.endpoint ⟨ht.1.le, ht1⟩]
      calc t * dist xBar γ.endpoint ≤ δ * (dist xBar γ.endpoint + 1) :=
            mul_le_mul ht.2.le (lt_add_one _).le dist_nonneg hδ.le
        _ ≤ r / (dist xBar γ.endpoint + 1) * (dist xBar γ.endpoint + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hdenom.le
        _ = r := div_mul_cancel₀ r hdenom.ne'
    have hfle : (fx : EReal) ≤ (f (γ t)).toEReal := by
      rw [← WithTop.toEReal_coe fx, ← hfx, WithTop.toEReal_le_toEReal_iff]
      exact hball (γ t) hmem_ball
    rw [diffQuotient_apply, hfx, WithTop.toEReal_coe]
    exact EReal.div_nonneg
      ((EReal.sub_nonneg (.inr (EReal.coe_ne_top fx)) (.inr (EReal.coe_ne_bot fx))).2 hfle)
      (EReal.coe_nonneg.2 ht.1.le)
  rw [geodesicSubslope_def]
  exact (liminf_const (0 : EReal)).symm.trans_le (liminf_le_liminf hev)

/-- First-order necessary slope condition (Eq. (19)): at a local minimizer
`xBar`, `0 ≤ S⁻ f(xBar)[γ_{[xBar, y]}]` for all `y : G`. -/
theorem IsLocalMinimizer.geodesicSubslope_nonneg {f : G → WithTop ℝ} {xBar : G}
    (hmin : IsLocalMinimizer f xBar) (y : G) :
    0 ≤ geodesicSubslope f xBar (CenteredGeodesic.ofEndpoint xBar y) :=
  hmin.geodesicSubslope_nonneg_all (CenteredGeodesic.ofEndpoint xBar y)

/-- Theorem 2.5, necessary condition (Eq. (16)):
if `xBar` is a local minimizer of `f`, then `0 ≤ d⁻ f(xBar)[γ_{[xBar, y]}]` for all `y : G`. -/
theorem IsLocalMinimizer.dirSubderiv_nonneg {f : G → WithTop ℝ} {xBar : G}
    (hmin : IsLocalMinimizer f xBar) (y : G) :
    0 ≤ dirSubderiv f xBar (CenteredGeodesic.ofEndpoint xBar y) := by
  rw [dirSubderiv_def]
  exact (liminf_const (0 : EReal)).symm.trans_le
    (liminf_le_liminf (Eventually.of_forall hmin.geodesicSubslope_nonneg_all))

/-- Constrained first-order necessary slope condition on a geodesically convex subset `U`. -/
theorem geodesicSubslope_nonneg_of_mem_argminOn {U : Set G} {f : G → WithTop ℝ} {xBar y : G}
    (hU : IsGeodesicallyConvex U) (hx : xBar ∈ argminOn U f) (hy : y ∈ U) :
    0 ≤ geodesicSubslope f xBar (CenteredGeodesic.ofEndpoint xBar y) := by
  have := nhdsGT_zero_neBot
  obtain ⟨⟨hxU, hxDom⟩, hmin⟩ := mem_argminOn_iff.1 hx
  obtain ⟨fx, hfx⟩ := exists_eq_coe_of_mem_effDom hxDom
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (0 : EReal) ≤ diffQuotient f xBar (CenteredGeodesic.ofEndpoint xBar y) t := by
    refine Filter.eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
    have hmemU := isGeodesicallyConvex_iff_uniqueGeodesic.1 hU xBar hxU y hy t ⟨ht.1.le, ht.2⟩
    have hfle : (fx : EReal) ≤ (f (uniqueGeodesic xBar y t)).toEReal := by
      rw [← WithTop.toEReal_coe fx, ← hfx, WithTop.toEReal_le_toEReal_iff]; exact hmin _ hmemU
    rw [diffQuotient_apply, CenteredGeodesic.ofEndpoint_apply, hfx, WithTop.toEReal_coe]
    exact EReal.div_nonneg
      ((EReal.sub_nonneg (.inr (EReal.coe_ne_top fx)) (.inr (EReal.coe_ne_bot fx))).2 hfle)
      (EReal.coe_nonneg.2 ht.1.le)
  rw [geodesicSubslope_def]
  exact (liminf_const (0 : EReal)).symm.trans_le (liminf_le_liminf hev)

/-- Relaxed constrained sufficient condition (Eq. (19) on `U`). -/
theorem mem_argminOn_of_geodesicSubslope_nonneg {U : Set G} {f : G → WithTop ℝ} {xBar : G}
    (hf : IsGeodesicallyConvexOn U f) (hxU : xBar ∈ U) (hxDom : xBar ∈ effDom f)
    (hslope : ∀ y ∈ U, 0 ≤ geodesicSubslope f xBar (CenteredGeodesic.ofEndpoint xBar y)) :
    xBar ∈ argminOn U f := by
  obtain ⟨fx, hfx⟩ := exists_eq_coe_of_mem_effDom hxDom
  refine mem_argminOn_iff.2 ⟨⟨hxU, hxDom⟩, fun y hyU ↦ ?_⟩
  have hle := (hslope y hyU).trans (geodesicSubslope_le_of_convexOn hf hxU hyU hxDom)
  rw [hfx, WithTop.toEReal_coe] at hle
  rw [← WithTop.toEReal_le_toEReal_iff, hfx, WithTop.toEReal_coe]
  exact (EReal.sub_nonneg (.inr (EReal.coe_ne_top fx)) (.inr (EReal.coe_ne_bot fx))).1 hle

/-- Constrained sufficient condition (Eq. (16) on `U`). -/
theorem mem_argminOn_of_dirSubderiv_nonneg {U : Set G} {f : G → WithTop ℝ} {xBar : G}
    (hf : IsGeodesicallyConvexOn U f) (hxU : xBar ∈ U) (hxDom : xBar ∈ effDom f)
    (hsub : ∀ y ∈ U, 0 ≤ dirSubderiv f xBar (CenteredGeodesic.ofEndpoint xBar y)) :
    xBar ∈ argminOn U f :=
  mem_argminOn_of_geodesicSubslope_nonneg hf hxU hxDom fun y hyU ↦
    (hsub y hyU).trans
      (dirSubderiv_le_geodesicSubslope f xBar (CenteredGeodesic.ofEndpoint xBar y))

/-- Relaxed global sufficient condition (Eq. (19)). -/
theorem mem_argmin_of_geodesicSubslope_nonneg {f : G → WithTop ℝ} {xBar : G}
    (hf : IsGeodesicallyConvexOn univ f) (hxDom : xBar ∈ effDom f)
    (hslope : ∀ y : G, 0 ≤ geodesicSubslope f xBar (CenteredGeodesic.ofEndpoint xBar y)) :
    xBar ∈ argmin f :=
  argmin_def f ▸ mem_argminOn_of_geodesicSubslope_nonneg hf (mem_univ xBar) hxDom
    fun y _ ↦ hslope y

/-- Theorem 2.5, convex sufficient condition (Eq. (16)). -/
theorem mem_argmin_of_dirSubderiv_nonneg {f : G → WithTop ℝ} {xBar : G}
    (hf : IsGeodesicallyConvexOn univ f) (hxDom : xBar ∈ effDom f)
    (hsub : ∀ y : G, 0 ≤ dirSubderiv f xBar (CenteredGeodesic.ofEndpoint xBar y)) :
    xBar ∈ argmin f :=
  argmin_def f ▸ mem_argminOn_of_dirSubderiv_nonneg hf (mem_univ xBar) hxDom fun y _ ↦ hsub y

/-- Complete first-order optimality equivalence (Theorem 2.5) for convex `f` at
`xBar ∈ effDom f`. -/
theorem mem_argmin_iff_dirSubderiv_nonneg {f : G → WithTop ℝ} {xBar : G}
    (hf : IsGeodesicallyConvexOn univ f) (hxDom : xBar ∈ effDom f) :
    xBar ∈ argmin f ↔ ∀ y : G, 0 ≤ dirSubderiv f xBar (CenteredGeodesic.ofEndpoint xBar y) :=
  ⟨fun hx ↦ (mem_argmin_imp_isLocalMinimizer hx).dirSubderiv_nonneg,
    mem_argmin_of_dirSubderiv_nonneg hf hxDom⟩

/-- Constrained pointwise `p`-th order growth (Eq. (18) on `U`) from nonnegative
geodesic subslopes. -/
theorem pth_order_growth_on_of_geodesicSubslope_nonneg {U : Set G} {p μ : ℝ}
    {f : G → WithTop ℝ} {xBar : G} (hf : IsStronglyGeodesicallyConvexOn U p μ f) (hxU : xBar ∈ U)
    (hxDom : xBar ∈ effDom f)
    (hslope : ∀ y ∈ U, 0 ≤ geodesicSubslope f xBar (CenteredGeodesic.ofEndpoint xBar y))
    {y : G} (hyU : y ∈ U) :
    ((μ / 2 * dist xBar y ^ p : ℝ) : EReal) ≤ (f y).toEReal - (f xBar).toEReal := by
  simpa only [zero_add] using (add_le_add (hslope y hyU) le_rfl).trans
    (geodesicSubslope_add_le_of_stronglyConvexOn hf hxU hyU hxDom)

/-- Constrained pointwise `p`-th order growth (Eq. (18) on `U`) from nonnegative
directional subderivatives. -/
theorem pth_order_growth_on_of_dirSubderiv_nonneg {U : Set G} {p μ : ℝ} {f : G → WithTop ℝ}
    {xBar : G} (hf : IsStronglyGeodesicallyConvexOn U p μ f) (hxU : xBar ∈ U)
    (hxDom : xBar ∈ effDom f)
    (hsub : ∀ y ∈ U, 0 ≤ dirSubderiv f xBar (CenteredGeodesic.ofEndpoint xBar y))
    {y : G} (hyU : y ∈ U) :
    ((μ / 2 * dist xBar y ^ p : ℝ) : EReal) ≤ (f y).toEReal - (f xBar).toEReal :=
  pth_order_growth_on_of_geodesicSubslope_nonneg hf hxU hxDom
    (fun z hzU ↦ (hsub z hzU).trans (dirSubderiv_le_geodesicSubslope f xBar
      (CenteredGeodesic.ofEndpoint xBar z))) hyU

/-- Global pointwise `p`-th order growth (Eq. (18), line 436). -/
theorem pth_order_growth_of_dirSubderiv_nonneg {p μ : ℝ} {f : G → WithTop ℝ} {xBar : G}
    (hf : IsStronglyGeodesicallyConvexOn univ p μ f) (hxDom : xBar ∈ effDom f)
    (hsub : ∀ y : G, 0 ≤ dirSubderiv f xBar (CenteredGeodesic.ofEndpoint xBar y)) (y : G) :
    ((μ / 2 * dist xBar y ^ p : ℝ) : EReal) ≤ (f y).toEReal - (f xBar).toEReal :=
  pth_order_growth_on_of_dirSubderiv_nonneg hf (mem_univ xBar) hxDom (fun z _ ↦ hsub z)
    (mem_univ y)

/-- Constrained uniqueness of the minimizer (`argminOn U f = {xBar}`) under strong convexity
(`0 < μ`) and nonnegative geodesic subslopes on `U`. -/
theorem argminOn_eq_singleton_of_geodesicSubslope_nonneg {U : Set G} {p μ : ℝ}
    {f : G → WithTop ℝ} {xBar : G} (hf : IsStronglyGeodesicallyConvexOn U p μ f) (hμ : 0 < μ)
    (hxU : xBar ∈ U) (hxDom : xBar ∈ effDom f)
    (hslope : ∀ y ∈ U, 0 ≤ geodesicSubslope f xBar (CenteredGeodesic.ofEndpoint xBar y)) :
    argminOn U f = {xBar} := by
  have hx_min := mem_argminOn_of_geodesicSubslope_nonneg (hf.isGeodesicallyConvexOn hμ.le)
    hxU hxDom hslope
  refine Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_iff.2 hx_min)
  rw [mem_singleton_iff]
  by_contra hyx
  rw [mem_argminOn_iff] at hy
  obtain ⟨fx, hfx⟩ := exists_eq_coe_of_mem_effDom hxDom
  obtain ⟨fy, hfy⟩ := exists_eq_coe_of_mem_effDom hy.1.2
  have hgrowth := pth_order_growth_on_of_geodesicSubslope_nonneg hf hxU hxDom hslope hy.1.1
  have hfle : fy ≤ fx := by have h := hy.2 xBar hxU; rwa [hfy, hfx, WithTop.coe_le_coe] at h
  rw [hfy, hfx, WithTop.toEReal_coe, WithTop.toEReal_coe, ← EReal.coe_sub,
    EReal.coe_le_coe_iff] at hgrowth
  linarith [mul_pos (half_pos hμ) (Real.rpow_pos_of_pos (dist_pos.2 (Ne.symm hyx)) p)]

/-- Constrained uniqueness of the minimizer (`argminOn U f = {xBar}`) under strong convexity
(`0 < μ`) and nonnegative directional subderivatives on `U`. -/
theorem argminOn_eq_singleton_of_dirSubderiv_nonneg {U : Set G} {p μ : ℝ} {f : G → WithTop ℝ}
    {xBar : G} (hf : IsStronglyGeodesicallyConvexOn U p μ f) (hμ : 0 < μ) (hxU : xBar ∈ U)
    (hxDom : xBar ∈ effDom f)
    (hsub : ∀ y ∈ U, 0 ≤ dirSubderiv f xBar (CenteredGeodesic.ofEndpoint xBar y)) :
    argminOn U f = {xBar} :=
  argminOn_eq_singleton_of_geodesicSubslope_nonneg hf hμ hxU hxDom fun y hyU ↦
    (hsub y hyU).trans
      (dirSubderiv_le_geodesicSubslope f xBar (CenteredGeodesic.ofEndpoint xBar y))

/-- On a geodesically convex subset `U`, any `xBar ∈ argminOn U f` of a strongly convex function
(`0 < μ`) satisfies `argminOn U f = {xBar}`. -/
theorem argminOn_eq_singleton_of_mem_argminOn {U : Set G} {p μ : ℝ} {f : G → WithTop ℝ}
    {xBar : G} (hU : IsGeodesicallyConvex U) (hf : IsStronglyGeodesicallyConvexOn U p μ f)
    (hμ : 0 < μ) (hx : xBar ∈ argminOn U f) : argminOn U f = {xBar} :=
  argminOn_eq_singleton_of_geodesicSubslope_nonneg hf hμ (mem_argminOn_iff.1 hx).1.1
    (mem_argminOn_iff.1 hx).1.2 fun _ hyU ↦ geodesicSubslope_nonneg_of_mem_argminOn hU hx hyU

/-- Relaxed global uniqueness (`argmin f = {xBar}`) under strong convexity (`0 < μ`) and
nonnegative geodesic subslopes. -/
theorem argmin_eq_singleton_of_geodesicSubslope_nonneg {p μ : ℝ} {f : G → WithTop ℝ} {xBar : G}
    (hf : IsStronglyGeodesicallyConvexOn univ p μ f) (hμ : 0 < μ) (hxDom : xBar ∈ effDom f)
    (hslope : ∀ y : G, 0 ≤ geodesicSubslope f xBar (CenteredGeodesic.ofEndpoint xBar y)) :
    argmin f = {xBar} :=
  argmin_def f ▸ argminOn_eq_singleton_of_geodesicSubslope_nonneg hf hμ (mem_univ xBar) hxDom
    fun y _ ↦ hslope y

/-- Theorem 2.5, strongly convex uniqueness (line 405):
`argmin f = {xBar}` under `0 < μ`, `xBar ∈ effDom f`, and `0 ≤ d⁻ f(xBar)[γ_{[xBar, y]}]`. -/
theorem argmin_eq_singleton_of_dirSubderiv_nonneg {p μ : ℝ} {f : G → WithTop ℝ} {xBar : G}
    (hf : IsStronglyGeodesicallyConvexOn univ p μ f) (hμ : 0 < μ) (hxDom : xBar ∈ effDom f)
    (hsub : ∀ y : G, 0 ≤ dirSubderiv f xBar (CenteredGeodesic.ofEndpoint xBar y)) :
    argmin f = {xBar} :=
  argmin_def f ▸ argminOn_eq_singleton_of_dirSubderiv_nonneg hf hμ (mem_univ xBar) hxDom
    fun y _ ↦ hsub y

/-- Real-valued `p`-th order growth on `U` from `0 ≤ dirSubderiv (ofRealFn f)`. -/
theorem rpow_dist_le_sub_of_stronglyConvexOn_of_dirSubderiv_nonneg {U : Set G} {p μ : ℝ}
    {f : G → ℝ} {xBar y : G} (hf : IsStronglyGeodesicallyConvexOn U p μ (ofRealFn f))
    (hxU : xBar ∈ U) (hyU : y ∈ U)
    (hsub : 0 ≤ dirSubderiv (ofRealFn f) xBar (CenteredGeodesic.ofEndpoint xBar y)) :
    μ / 2 * dist xBar y ^ p ≤ f y - f xBar := by
  have h := (add_le_add hsub le_rfl).trans
    (dirSubderiv_add_le_of_stronglyConvexOn hf hxU hyU (by simp))
  rwa [zero_add, ofRealFn_apply, ofRealFn_apply, WithTop.toEReal_coe, WithTop.toEReal_coe,
    ← EReal.coe_sub, EReal.coe_le_coe_iff] at h

/-- Real-valued `p`-th order growth on a geodesically convex subset `U` at any constrained
minimizer `xBar ∈ argminOn U (ofRealFn f)`. -/
theorem rpow_dist_le_sub_of_stronglyConvexOn_of_mem_argminOn {U : Set G} {p μ : ℝ} {f : G → ℝ}
    {xBar y : G} (hU : IsGeodesicallyConvex U)
    (hf : IsStronglyGeodesicallyConvexOn U p μ (ofRealFn f))
    (hx : xBar ∈ argminOn U (ofRealFn f)) (hyU : y ∈ U) :
    μ / 2 * dist xBar y ^ p ≤ f y - f xBar := by
  have h := pth_order_growth_on_of_geodesicSubslope_nonneg hf (mem_argminOn_iff.1 hx).1.1
    (mem_argminOn_iff.1 hx).1.2
    (fun _ hzU ↦ geodesicSubslope_nonneg_of_mem_argminOn hU hx hzU) hyU
  rwa [ofRealFn_apply, ofRealFn_apply, WithTop.toEReal_coe, WithTop.toEReal_coe, ← EReal.coe_sub,
    EReal.coe_le_coe_iff] at h

end OptimalityConditions

end Papers.arxiv_2607_20677
