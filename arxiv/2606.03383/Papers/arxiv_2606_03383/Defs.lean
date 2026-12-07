module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Kaiser, Tobias Sutter, "A Recursive
   Domain- and Objective-Adaptive Frank-Wolfe Algorithm", arXiv:2606.03383 (v2),
   https://arxiv.org/abs/2606.03383. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Polish
public import PaperLib.Geometry.Convex.Blaschke

/-!
# Domain Space, Hausdorff Metric, and Polish Function Space (Section 2.1)

Formalizes the domain space $\mathscr{D}$ (`ConvexBody H`) with the Hausdorff metric and its
Minkowski-sum characterization (`DEF:hausdorffDistance`, `EQ:hausdorffFormulation`), the general
$C^1$ convex objective predicate `IsC1ConvexOn`, and the Polish function space
$\mathscr{F} = C^1_{\mathrm{conv}}(E, \mathbb{R})$ equipped with the $C^1$ supremum norm
(`EQ:supremumNorm`) from Section 2.1 of Kaiser–Sutter (`arXiv:2606.03383`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_03383

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology Pointwise RealInnerProductSpace

section HausdorffFormulation

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- `DEF:hausdorffDistance`: Hausdorff distance on `ConvexBody H` agrees with `dist`. -/
@[simp]
theorem hausdorffDist_convexBody_eq_dist (K L : ConvexBody H) :
    Metric.hausdorffDist (K : Set H) (L : Set H) = dist K L :=
  ConvexBody.hausdorffDist_coe K L

omit [NormedSpace ℝ H] in
/-- Pointwise Minkowski closed-ball thickening characterization: for nonempty compact sets $X, Y$,
$X \subseteq Y + \overline{B}(0, \rho)$ iff $\forall x \in X,
\mathrm{infDist}(x, Y) \le \rho$. -/
theorem subset_add_closedBall_iff_forall_infDist_le {X Y : Set H}
    (hYne : Y.Nonempty) (hYcomp : IsCompact Y) {ρ : ℝ} :
    X ⊆ Y + Metric.closedBall (0 : H) ρ ↔ ∀ x ∈ X, Metric.infDist x Y ≤ ρ := by
  constructor
  · intro hsub x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_add.mp (hsub hx)
    have hle : Metric.infDist (y + z) Y ≤ dist (y + z) y := Metric.infDist_le_dist_of_mem hy
    have hd : dist (y + z) y = ‖z‖ := by simp [dist_eq_norm]
    have hz' : ‖z‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    linarith
  · intro hinf x hx
    obtain ⟨y, hy, hxy⟩ := hYcomp.exists_infDist_eq_dist hYne x
    refine Set.mem_add.mpr ⟨y, hy, x - y, ?_, add_sub_cancel y x⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have : ‖x - y‖ = dist x y := (dist_eq_norm x y).symm
    linarith [hinf x hx]

omit [NormedSpace ℝ H] in
/-- `EQ:hausdorffFormulation`: alternative Minkowski-sum formulation of the Hausdorff distance
$d_H(X, Y) = \inf \{\rho \ge 0 \mid X \subseteq Y + \mathbb{B}(0, \rho),
Y \subseteq X + \mathbb{B}(0, \rho)\}$ for nonempty compact sets $X, Y \subseteq H$. -/
theorem hausdorffDist_eq_sInf_add_closedBall {X Y : Set H}
    (hXne : X.Nonempty) (hXcomp : IsCompact X) (hYne : Y.Nonempty) (hYcomp : IsCompact Y) :
    Metric.hausdorffDist X Y =
      sInf {ρ : ℝ | 0 ≤ ρ ∧ X ⊆ Y + Metric.closedBall (0 : H) ρ ∧
        Y ⊆ X + Metric.closedBall (0 : H) ρ} := by
  let S : Set ℝ := {ρ : ℝ | 0 ≤ ρ ∧ X ⊆ Y + Metric.closedBall (0 : H) ρ ∧
    Y ⊆ X + Metric.closedBall (0 : H) ρ}
  have hXbdd : Bornology.IsBounded X := hXcomp.isBounded
  have hYbdd : Bornology.IsBounded Y := hYcomp.isBounded
  have hed : Metric.hausdorffEDist X Y ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hXne hYne hXbdd hYbdd
  have hmem_d : Metric.hausdorffDist X Y ∈ S := by
    refine ⟨Metric.hausdorffDist_nonneg, ?_, ?_⟩
    · rw [subset_add_closedBall_iff_forall_infDist_le hYne hYcomp]
      exact fun x hx ↦ Metric.infDist_le_hausdorffDist_of_mem hx hed
    · rw [subset_add_closedBall_iff_forall_infDist_le hXne hXcomp]
      intro y hy
      rw [Metric.hausdorffDist_comm]
      exact Metric.infDist_le_hausdorffDist_of_mem hy (by rwa [Metric.hausdorffEDist_comm])
  have hS_bdd : BddBelow S := ⟨0, fun _ hρ ↦ hρ.1⟩
  apply le_antisymm
  · refine le_csInf ⟨Metric.hausdorffDist X Y, hmem_d⟩ fun ρ hρ ↦ ?_
    have h1 := (subset_add_closedBall_iff_forall_infDist_le hYne hYcomp).mp hρ.2.1
    have h2 := (subset_add_closedBall_iff_forall_infDist_le hXne hXcomp).mp hρ.2.2
    exact Metric.hausdorffDist_le_of_infDist hρ.1 h1 h2
  · exact csInf_le hS_bdd hmem_d

end HausdorffFormulation

section BodyPoints

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Point of a `ConvexBody H`, packaged with canonical `CompactSpace` and metric-space structure
for defining the Polish function space $C^1_{\mathrm{conv}}(E, \mathbb{R})$ without orphan
instances on Mathlib's `Subtype`. -/
@[ext]
structure BodyPt (E : ConvexBody H) where
  /-- Ambient vector in $H$. -/
  val : H
  /-- Membership in the convex body $E$. -/
  mem : val ∈ E

/-- Metric space structure on `BodyPt E` induced by `BodyPt.val`. -/
instance instMetricSpaceBodyPt (E : ConvexBody H) : MetricSpace (BodyPt E) :=
  MetricSpace.induced BodyPt.val (fun _ _ h ↦ BodyPt.ext h) inferInstance

/-- `BodyPt.val` is continuous. -/
theorem continuous_bodyPt_val (E : ConvexBody H) : Continuous (BodyPt.val (E := E)) :=
  continuous_induced_dom

/-- `BodyPt.val` is an inducing embedding into $H$. -/
theorem isInducing_bodyPt_val (E : ConvexBody H) : Topology.IsInducing (BodyPt.val (E := E)) :=
  ⟨rfl⟩

/-- `BodyPt E` is compact (since $E$ is a `ConvexBody H`). -/
instance instCompactSpaceBodyPt (E : ConvexBody H) : CompactSpace (BodyPt E) := by
  have hequiv : BodyPt E ≃ₜ (E : Set H) :=
    { toFun := fun x ↦ ⟨x.val, x.mem⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_bodyPt_val E).subtype_mk _
      continuous_invFun := (isInducing_bodyPt_val E).continuous_iff.mpr continuous_subtype_val }
  have : CompactSpace (E : Set H) := isCompact_iff_compactSpace.mp E.isCompact
  exact hequiv.symm.compactSpace

/-- `BodyPt E` is locally compact (since it is compact Hausdorff). -/
instance instLocallyCompactSpaceBodyPt (E : ConvexBody H) : LocallyCompactSpace (BodyPt E) :=
  inferInstance

/-- `BodyPt E` is nonempty (since $E$ is a `ConvexBody H`). -/
instance instNonemptyBodyPt (E : ConvexBody H) : Nonempty (BodyPt E) :=
  let ⟨x, hx⟩ := E.nonempty
  ⟨⟨x, hx⟩⟩

/-- `BodyPt E` is second-countable whenever $H$ is second-countable. -/
instance instSecondCountableBodyPt (E : ConvexBody H) [SecondCountableTopology H] :
    SecondCountableTopology (BodyPt E) :=
  (isInducing_bodyPt_val E).secondCountableTopology

end BodyPoints

section SegmentAndC1Convex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Clamped convex combination along the segment $[x, y]$ in a convex body $E$, equal to
$(1 - t)x + t y$ for $t \in [0, 1]$ and continuous for all $t \in \mathbb{R}$. -/
def segPoint (E : ConvexBody H) (x y : BodyPt E) (t : ℝ) : BodyPt E :=
  let s := Set.projIcc (0 : ℝ) 1 zero_le_one t
  ⟨(1 - (s : ℝ)) • x.val + (s : ℝ) • y.val,
    E.convex x.mem y.mem (sub_nonneg.mpr s.2.2) s.2.1 (sub_add_cancel 1 (s : ℝ))⟩

/-- For $t \in [0, 1]$, `(segPoint E x y t).val` equals $(1 - t) x + t y$. -/
@[simp]
theorem segPoint_val_of_mem_Icc {E : ConvexBody H} {x y : BodyPt E} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (segPoint E x y t).val = (1 - t) • x.val + t • y.val := by
  simp [segPoint, Set.projIcc_of_mem zero_le_one ⟨ht0, ht1⟩]

/-- Alternative increment form of `segPoint` on $[0, 1]$: $x + t(y - x)$. -/
theorem segPoint_val_eq_add_smul {E : ConvexBody H} {x y : BodyPt E} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (segPoint E x y t).val = x.val + t • (y.val - x.val) := by
  rw [segPoint_val_of_mem_Icc ht0 ht1, sub_smul, one_smul, smul_sub]
  abel

/-- Continuity of `t ↦ segPoint E x y t`. -/
theorem continuous_segPoint (E : ConvexBody H) (x y : BodyPt E) :
    Continuous (segPoint E x y) := by
  rw [(isInducing_bodyPt_val E).continuous_iff]
  have hproj : Continuous (fun t : ℝ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ)) :=
    continuous_subtype_val.comp continuous_projIcc
  change Continuous (fun t : ℝ ↦
    (1 - (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ)) • x.val +
      (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) • y.val)
  fun_prop

/-- General $C^1$ convex objective function $f : \mathrm{dom}(f) \to \mathbb{R}$ with
closed domain $\mathrm{dom}(f) \subseteq H$ and continuous gradient $\nabla f$ satisfying the
convexity inequality and segment Fundamental Theorem of Calculus along every segment in
$\mathrm{dom}(f)$. -/
def IsC1ConvexOn (domF : Set H) (f : H → ℝ) (gradF : H → H) : Prop :=
  IsClosed domF ∧
  ContinuousOn f domF ∧
  ContinuousOn gradF domF ∧
  (∀ x ∈ domF, ∀ y ∈ domF, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    (1 - t) • x + t • y ∈ domF →
    f ((1 - t) • x + t • y) ≤ (1 - t) * f x + t * f y) ∧
  (∀ x ∈ domF, ∀ y ∈ domF, (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ domF) →
    f y - f x = ∫ t in (0 : ℝ)..1,
      ⟪y - x, gradF ((1 - (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ)) • x +
        (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) • y)⟫)

/-- Unfolding characterization of `IsC1ConvexOn`. -/
theorem isC1ConvexOn_iff {domF : Set H} {f : H → ℝ} {gradF : H → H} :
    IsC1ConvexOn domF f gradF ↔
      IsClosed domF ∧
      ContinuousOn f domF ∧
      ContinuousOn gradF domF ∧
      (∀ x ∈ domF, ∀ y ∈ domF, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        (1 - t) • x + t • y ∈ domF →
        f ((1 - t) • x + t • y) ≤ (1 - t) * f x + t * f y) ∧
      (∀ x ∈ domF, ∀ y ∈ domF, (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ domF) →
        f y - f x = ∫ t in (0 : ℝ)..1,
          ⟪y - x, gradF ((1 - (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ)) • x +
            (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) • y)⟫) := by
  rfl

/-- Domain closedness extracted from `IsC1ConvexOn`. -/
theorem IsC1ConvexOn.isClosed_dom {domF : Set H} {f : H → ℝ} {gradF : H → H}
    (hf : IsC1ConvexOn domF f gradF) : IsClosed domF :=
  hf.1

/-- Value continuity on `domF` extracted from `IsC1ConvexOn`. -/
theorem IsC1ConvexOn.continuousOn_val {domF : Set H} {f : H → ℝ} {gradF : H → H}
    (hf : IsC1ConvexOn domF f gradF) : ContinuousOn f domF :=
  hf.2.1

/-- Gradient continuity on `domF` extracted from `IsC1ConvexOn`. -/
theorem IsC1ConvexOn.continuousOn_grad {domF : Set H} {f : H → ℝ} {gradF : H → H}
    (hf : IsC1ConvexOn domF f gradF) : ContinuousOn gradF domF :=
  hf.2.2.1

/-- Constructor for `IsC1ConvexOn` from an everywhere Fréchet-differentiable convex function with
continuous gradient on a closed domain `domF`. -/
theorem isC1ConvexOn_of_hasFDerivAt {domF : Set H} {f : H → ℝ} {gradF : H → H}
    (hcl : IsClosed domF)
    (hderiv : ∀ x ∈ domF, HasFDerivAt f (innerSL ℝ (gradF x)) x)
    (hgrad_cont : ContinuousOn gradF domF)
    (hconv : ∀ x ∈ domF, ∀ y ∈ domF, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (1 - t) • x + t • y ∈ domF →
      f ((1 - t) • x + t • y) ≤ (1 - t) * f x + t * f y) :
    IsC1ConvexOn domF f gradF := by
  refine ⟨hcl, fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt, hgrad_cont, hconv, ?_⟩
  intro x _ y _ hseg
  let γ : ℝ → H := fun t ↦ (1 - t) • x + t • y
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
    have hsub : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s) (0 - 1) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • x) ((0 - 1 : ℝ) • x) t :=
      HasDerivAt.smul_const hsub x
    have h2 : HasDerivAt (fun s : ℝ ↦ s • y) ((1 : ℝ) • y) t :=
      HasDerivAt.smul_const (hasDerivAt_id t) y
    have hadd := h1.add h2
    exact hadd.congr_deriv (by simp [sub_eq_add_neg, add_comm])
  have hcomp_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ f (γ s)) ⟪y - x, gradF (γ t)⟫ t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hmem : γ t ∈ domF := hseg t ht
    have hd := (hderiv (γ t) hmem).comp_hasDerivAt t (hγ_deriv t)
    exact hd.congr_deriv (by simp [innerSL_apply_apply, real_inner_comm])
  have hcont_int : ContinuousOn (fun t ↦ ⟪y - x, gradF (γ t)⟫) (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    have hγ_cont : Continuous γ := by fun_prop
    exact continuousOn_const.inner (hgrad_cont.comp hγ_cont.continuousOn fun t ht ↦ hseg t ht)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv
    (hcont_int.intervalIntegrable)
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = y := by simp [γ]
  rw [hγ0, hγ1] at hftc
  rw [← hftc]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  simp [γ, Set.projIcc_of_mem zero_le_one ht]

/-- The function space $\mathscr{F} = \{g \in C^1(E, \mathbb{R}) \mid g \text{ convex}\}$ on a
compact convex domain $E \in \mathscr{D}$ (Section 2.1). -/
@[ext]
structure C1Convex (E : ConvexBody H) where
  /-- Function values $g \in C(E, \mathbb{R})$. -/
  val : C(BodyPt E, ℝ)
  /-- Continuous gradient $\nabla g \in C(E, H)$. -/
  grad : C(BodyPt E, H)
  /-- Convexity on $E$. -/
  convex_val : ∀ x y : BodyPt E, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    val (segPoint E x y t) ≤ (1 - t) * val x + t * val y
  /-- Fundamental theorem of calculus along every line segment in $E$. -/
  ftc_segment : ∀ x y : BodyPt E,
    val y - val x = ∫ t in (0 : ℝ)..1, ⟪y.val - x.val, grad (segPoint E x y t)⟫

/-- The $C^1$ supremum norm $\|g\|_\infty = \sup_{x \in E} |g(x)| + \sup_{x \in E} \|\nabla g(x)\|$
from `\eqref{EQ:supremumNorm}`. -/
def c1Norm {E : ConvexBody H} (g : C1Convex E) : ℝ :=
  ‖g.val‖ + ‖g.grad‖

/-- Unfolding lemma for `c1Norm`. -/
theorem c1Norm_def {E : ConvexBody H} (g : C1Convex E) :
    c1Norm g = ‖g.val‖ + ‖g.grad‖ := by rfl

/-- Gradient supremum distance $\|\nabla g_1 - \nabla g_2\|_\infty$ on $E$. -/
def gradDist {E : ConvexBody H} (g₁ g₂ : C1Convex E) : ℝ :=
  ‖g₁.grad - g₂.grad‖

/-- Unfolding lemma for `gradDist`. -/
theorem gradDist_def {E : ConvexBody H} (g₁ g₂ : C1Convex E) :
    gradDist g₁ g₂ = ‖g₁.grad - g₂.grad‖ := by rfl

/-- Pointwise gradient error bound from `gradDist`. -/
theorem norm_grad_sub_le_gradDist {E : ConvexBody H} (g₁ g₂ : C1Convex E) (x : BodyPt E) :
    ‖g₁.grad x - g₂.grad x‖ ≤ gradDist g₁ g₂ := by
  rw [gradDist_def]
  exact ContinuousMap.norm_coe_le_norm (g₁.grad - g₂.grad) x

/-- Product embedding of `C1Convex E` into $C(E, \mathbb{R}) \times C(E, H)$. -/
def C1Convex.toProd {E : ConvexBody H} (g : C1Convex E) : C(BodyPt E, ℝ) × C(BodyPt E, H) :=
  (g.val, g.grad)

/-- Unfolding lemma for `C1Convex.toProd`. -/
@[simp]
theorem C1Convex.toProd_def {E : ConvexBody H} (g : C1Convex E) :
    g.toProd = (g.val, g.grad) := by rfl

/-- `MetricSpace` on `C1Convex E` given by the exact $C^1$ supremum norm distance
$d(g_1, g_2) = \|g_1 - g_2\|_\infty + \|\nabla g_1 - \nabla g_2\|_\infty$ (`EQ:supremumNorm`). -/
instance instMetricSpaceC1Convex (E : ConvexBody H) : MetricSpace (C1Convex E) where
  dist g₁ g₂ := ‖g₁.val - g₂.val‖ + ‖g₁.grad - g₂.grad‖
  dist_self g := by simp
  dist_comm g₁ g₂ := by rw [norm_sub_rev g₁.val g₂.val, norm_sub_rev g₁.grad g₂.grad]
  dist_triangle g₁ g₂ g₃ := by
    have h1 : ‖g₁.val - g₃.val‖ ≤ ‖g₁.val - g₂.val‖ + ‖g₂.val - g₃.val‖ := by
      simpa [dist_eq_norm] using dist_triangle g₁.val g₂.val g₃.val
    have h2 : ‖g₁.grad - g₃.grad‖ ≤ ‖g₁.grad - g₂.grad‖ + ‖g₂.grad - g₃.grad‖ := by
      simpa [dist_eq_norm] using dist_triangle g₁.grad g₂.grad g₃.grad
    linarith
  eq_of_dist_eq_zero {g₁ g₂} h := by
    have h1 : 0 ≤ ‖g₁.val - g₂.val‖ := norm_nonneg _
    have h2 : 0 ≤ ‖g₁.grad - g₂.grad‖ := norm_nonneg _
    have hv : g₁.val = g₂.val := sub_eq_zero.mp (norm_eq_zero.mp (by linarith))
    have hg : g₁.grad = g₂.grad := sub_eq_zero.mp (norm_eq_zero.mp (by linarith))
    exact C1Convex.ext hv hg

/-- Explicit formula for `dist` on `C1Convex E` (`EQ:supremumNorm`). -/
@[simp]
theorem C1Convex.dist_eq {E : ConvexBody H} (g₁ g₂ : C1Convex E) :
    dist g₁ g₂ = ‖g₁.val - g₂.val‖ + ‖g₁.grad - g₂.grad‖ := by rfl

/-- `gradDist` is bounded above by the $C^1$ distance on `C1Convex E`. -/
theorem gradDist_le_dist {E : ConvexBody H} (g₁ g₂ : C1Convex E) :
    gradDist g₁ g₂ ≤ dist g₁ g₂ := by
  rw [gradDist_def, C1Convex.dist_eq]
  linarith [norm_nonneg (g₁.val - g₂.val)]

/-- Continuity of `g ↦ gradDist g f₀` on `C1Convex E`. -/
theorem continuous_gradDist {E : ConvexBody H} (f₀ : C1Convex E) :
    Continuous (fun g : C1Convex E ↦ gradDist g f₀) := by
  refine Metric.continuous_iff.mpr fun g ε hε ↦ ⟨ε, hε, fun g' hg' ↦ ?_⟩
  rw [Real.dist_eq, gradDist_def, gradDist_def]
  have htri : |‖g'.grad - f₀.grad‖ - ‖g.grad - f₀.grad‖| ≤ ‖g'.grad - g.grad‖ := by
    have := abs_norm_sub_norm_le (g'.grad - f₀.grad) (g.grad - f₀.grad)
    simpa [sub_sub_sub_cancel_right] using this
  have hle : ‖g'.grad - g.grad‖ ≤ dist g' g := by
    rw [C1Convex.dist_eq]; linarith [norm_nonneg (g'.val - g.val)]
  linarith

/-- Bi-Lipschitz closed embedding of `C1Convex E` into $C(E, \mathbb{R}) \times C(E, H)$. -/
theorem C1Convex.isClosedEmbedding_toProd (E : ConvexBody H) :
    Topology.IsClosedEmbedding (C1Convex.toProd (E := E)) := by
  have hlip : ∀ g₁ g₂ : C1Convex E,
      dist g₁.toProd g₂.toProd ≤ dist g₁ g₂ ∧ dist g₁ g₂ ≤ 2 * dist g₁.toProd g₂.toProd := by
    intro g₁ g₂
    rw [C1Convex.toProd_def, C1Convex.toProd_def, Prod.dist_eq, C1Convex.dist_eq,
      dist_eq_norm, dist_eq_norm]
    constructor
    · exact max_le (by linarith [norm_nonneg (g₁.grad - g₂.grad)])
        (by linarith [norm_nonneg (g₁.val - g₂.val)])
    · linarith [le_max_left ‖g₁.val - g₂.val‖ ‖g₁.grad - g₂.grad‖,
        le_max_right ‖g₁.val - g₂.val‖ ‖g₁.grad - g₂.grad‖]
  have hunif : IsUniformInducing (C1Convex.toProd (E := E)) := by
    rw [Metric.isUniformInducing_iff]
    refine ⟨Metric.uniformContinuous_iff.mpr fun ε hε ↦
        ⟨ε, hε, fun {a b} hab ↦ (hlip a b).1.trans_lt hab⟩,
      fun ε hε ↦ ⟨ε / 2, half_pos hε, fun {a b} hab ↦ by linarith [(hlip a b).2]⟩⟩
  have hinj : Function.Injective (C1Convex.toProd (E := E)) := fun g₁ g₂ h ↦
    C1Convex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  refine ⟨⟨hunif.isInducing, hinj⟩, ?_⟩
  rw [← isSeqClosed_iff_isClosed]
  intro u p hu hlim
  choose g hg using hu
  have hval_lim : Tendsto (fun n ↦ (g n).val) atTop (𝓝 p.1) := by
    have heq : (fun n ↦ (g n).val) = Prod.fst ∘ u := funext fun n ↦ by
      simp [← hg n]
    rw [heq]
    exact (continuous_fst.tendsto p).comp hlim
  have hgrad_lim : Tendsto (fun n ↦ (g n).grad) atTop (𝓝 p.2) := by
    have heq : (fun n ↦ (g n).grad) = Prod.snd ∘ u := funext fun n ↦ by
      simp [← hg n]
    rw [heq]
    exact (continuous_snd.tendsto p).comp hlim
  have heval_R : ∀ z : BodyPt E, Continuous (fun f : C(BodyPt E, ℝ) ↦ f z) := fun z ↦
    continuous_eval.comp (continuous_id.prodMk continuous_const)
  have hconv_p : ∀ x y : BodyPt E, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      p.1 (segPoint E x y t) ≤ (1 - t) * p.1 x + t * p.1 y := fun x y t ht0 ht1 ↦ by
    have hlhs : Tendsto (fun n ↦ (g n).val (segPoint E x y t)) atTop
        (𝓝 (p.1 (segPoint E x y t))) :=
      ((heval_R (segPoint E x y t)).tendsto p.1).comp hval_lim
    have hrhs : Tendsto (fun n ↦ (1 - t) * (g n).val x + t * (g n).val y) atTop
        (𝓝 ((1 - t) * p.1 x + t * p.1 y)) :=
      (tendsto_const_nhds.mul (((heval_R x).tendsto p.1).comp hval_lim)).add
        (tendsto_const_nhds.mul (((heval_R y).tendsto p.1).comp hval_lim))
    exact le_of_tendsto_of_tendsto hlhs hrhs
      (Eventually.of_forall fun n ↦ (g n).convex_val x y t ht0 ht1)
  have hftc_p : ∀ x y : BodyPt E,
      p.1 y - p.1 x = ∫ t in (0 : ℝ)..1, ⟪y.val - x.val, p.2 (segPoint E x y t)⟫ := fun x y ↦ by
    have hlhs : Tendsto (fun n ↦ (g n).val y - (g n).val x) atTop (𝓝 (p.1 y - p.1 x)) :=
      (((heval_R y).tendsto p.1).comp hval_lim).sub (((heval_R x).tendsto p.1).comp hval_lim)
    have hrhs : Tendsto
        (fun n ↦ ∫ t in (0 : ℝ)..1, ⟪y.val - x.val, (g n).grad (segPoint E x y t)⟫) atTop
        (𝓝 (∫ t in (0 : ℝ)..1, ⟪y.val - x.val, p.2 (segPoint E x y t)⟫)) := by
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      have hpos : 0 < ε / (‖y.val - x.val‖ + 1) := div_pos hε (by positivity)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hgrad_lim _ hpos
      refine ⟨N, fun n hn ↦ ?_⟩
      have hc1 : Continuous (fun t ↦ ⟪y.val - x.val, (g n).grad (segPoint E x y t)⟫) :=
        continuous_const.inner ((g n).grad.continuous.comp (continuous_segPoint E x y))
      have hc2 : Continuous (fun t ↦ ⟪y.val - x.val, p.2 (segPoint E x y t)⟫) :=
        continuous_const.inner (p.2.continuous.comp (continuous_segPoint E x y))
      rw [Real.dist_eq,
        ← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)]
      have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
          ‖⟪y.val - x.val, (g n).grad (segPoint E x y t)⟫ -
            ⟪y.val - x.val, p.2 (segPoint E x y t)⟫‖ ≤
            ‖y.val - x.val‖ * dist (g n).grad p.2 := fun t _ ↦ by
        rw [← inner_sub_right]
        refine (abs_real_inner_le_norm _ _).trans ?_
        gcongr
        rw [dist_eq_norm]
        exact ContinuousMap.norm_coe_le_norm ((g n).grad - p.2) (segPoint E x y t)
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      simp only [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at hint_le
      have hdn : dist (g n).grad p.2 < ε / (‖y.val - x.val‖ + 1) := hN n hn
      have hmul : ‖y.val - x.val‖ * dist (g n).grad p.2 < ε := by
        calc ‖y.val - x.val‖ * dist (g n).grad p.2
            ≤ ‖y.val - x.val‖ * (ε / (‖y.val - x.val‖ + 1)) := by gcongr
          _ < (‖y.val - x.val‖ + 1) * (ε / (‖y.val - x.val‖ + 1)) := by gcongr; linarith
          _ = ε := mul_div_cancel₀ ε (by positivity)
      exact hint_le.trans_lt hmul
    exact tendsto_nhds_unique hlhs (by simpa only [← (g _).ftc_segment x y] using hrhs)
  exact ⟨⟨p.1, p.2, hconv_p, hftc_p⟩, rfl⟩

/-- `C1Convex E` is complete whenever $H$ is complete. -/
instance instCompleteSpaceC1Convex (E : ConvexBody H) [CompleteSpace H] :
    CompleteSpace (C1Convex E) := by
  have hemb := C1Convex.isClosedEmbedding_toProd E
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_prod : CauchySeq (fun n ↦ (u n).toProd) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hle : dist (u m).toProd (u n).toProd ≤ dist (u m) (u n) := by
      rw [C1Convex.toProd_def, C1Convex.toProd_def, Prod.dist_eq, C1Convex.dist_eq,
        dist_eq_norm, dist_eq_norm]
      exact max_le (by linarith [norm_nonneg ((u m).grad - (u n).grad)])
        (by linarith [norm_nonneg ((u m).val - (u n).val)])
    exact hle.trans_lt (hN m hm n hn)
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hu_prod
  have hp_mem : p ∈ Set.range (C1Convex.toProd (E := E)) :=
    hemb.isClosed_range.mem_of_tendsto hp (Eventually.of_forall fun n ↦ ⟨u n, rfl⟩)
  obtain ⟨g, rfl⟩ := hp_mem
  exact ⟨g, (hemb.isInducing.tendsto_nhds_iff (f := u)).mpr hp⟩

/-- `C1Convex E` is second-countable whenever $H$ is second-countable. -/
instance instSecondCountableC1Convex (E : ConvexBody H)
    [SecondCountableTopology H] : SecondCountableTopology (C1Convex E) :=
  (C1Convex.isClosedEmbedding_toProd E).isInducing.secondCountableTopology

/-- `C1Convex E` is Polish whenever $H$ is complete and second-countable (Section 2.1). -/
instance instPolishSpaceC1Convex (E : ConvexBody H) [CompleteSpace H]
    [SecondCountableTopology H] : PolishSpace (C1Convex E) :=
  inferInstance

/-- Canonical Borel measurable space on `C1Convex E`. -/
instance instMeasurableSpaceC1Convex (E : ConvexBody H) : MeasurableSpace (C1Convex E) :=
  borel (C1Convex E)

/-- `C1Convex E` is a `BorelSpace` for its canonical Borel measurable space. -/
instance instBorelSpaceC1Convex (E : ConvexBody H) : BorelSpace (C1Convex E) :=
  ⟨rfl⟩

/-- Joint continuity of gradient evaluation $(g, x) \mapsto \nabla g(x)$ on
`C1Convex E × BodyPt E`. -/
theorem continuous_c1Convex_grad_eval (E : ConvexBody H) :
    Continuous (fun p : C1Convex E × BodyPt E ↦ p.1.grad p.2) := by
  have h1 : Continuous (fun g : C1Convex E ↦ g.grad) :=
    continuous_snd.comp (C1Convex.isClosedEmbedding_toProd E).continuous
  exact continuous_eval.comp (h1.prodMap continuous_id)

/-- Restrict an `IsC1ConvexOn` function on `domF` to `C1Convex E` when
$E \subseteq \mathrm{dom}(f)$. -/
def IsC1ConvexOn.restrictToConvexBody {domF : Set H} {f : H → ℝ} {gradF : H → H}
    (hf : IsC1ConvexOn domF f gradF) {E : ConvexBody H} (hE : (E : Set H) ⊆ domF) :
    C1Convex E where
  val := ⟨fun x ↦ f x.val, hf.2.1.comp_continuous (continuous_bodyPt_val E) fun x ↦ hE x.mem⟩
  grad := ⟨fun x ↦ gradF x.val,
    hf.2.2.1.comp_continuous (continuous_bodyPt_val E) fun x ↦ hE x.mem⟩
  convex_val x y t ht0 ht1 := by
    have hval := segPoint_val_of_mem_Icc (E := E) (x := x) (y := y) ht0 ht1
    change f (segPoint E x y t).val ≤ (1 - t) * f x.val + t * f y.val
    rw [hval]
    exact hf.2.2.2.1 x.val (hE x.mem) y.val (hE y.mem) t ht0 ht1
      (hE (E.convex x.mem y.mem (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)))
  ftc_segment x y := by
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • x.val + t • y.val ∈ domF := fun t ht ↦
      hE (E.convex x.mem y.mem (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))
    exact hf.2.2.2.2 x.val (hE x.mem) y.val (hE y.mem) hseg

/-- Evaluation of `IsC1ConvexOn.restrictToConvexBody` values. -/
@[simp]
theorem IsC1ConvexOn.restrictToConvexBody_val {domF : Set H} {f : H → ℝ} {gradF : H → H}
    (hf : IsC1ConvexOn domF f gradF) {E : ConvexBody H} (hE : (E : Set H) ⊆ domF) (x : BodyPt E) :
    (hf.restrictToConvexBody hE).val x = f x.val := by rfl

/-- Evaluation of `IsC1ConvexOn.restrictToConvexBody` gradients. -/
@[simp]
theorem IsC1ConvexOn.restrictToConvexBody_grad {domF : Set H} {f : H → ℝ} {gradF : H → H}
    (hf : IsC1ConvexOn domF f gradF) {E : ConvexBody H} (hE : (E : Set H) ⊆ domF) (x : BodyPt E) :
    (hf.restrictToConvexBody hE).grad x = gradF x.val := by rfl

/-- Segment FTC on $[0, s]$ for any $s \in [0, 1]$ and
$g \in C^1_{\mathrm{conv}}(E, \mathbb{R})$. -/
theorem C1Convex.sub_eq_integral_segment {E : ConvexBody H} (g : C1Convex E)
    (x y : BodyPt E) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    g.val (segPoint E x y s) - g.val x =
      ∫ u in (0 : ℝ)..s, ⟪y.val - x.val, g.grad (segPoint E x y u)⟫ := by
  rcases eq_or_lt_of_le hs0 with rfl | hspos
  · have hx0 : segPoint E x y 0 = x := BodyPt.ext (by simp)
    simp [hx0]
  · have hftc := g.ftc_segment x (segPoint E x y s)
    have hdiff : (segPoint E x y s).val - x.val = s • (y.val - x.val) := by
      rw [segPoint_val_eq_add_smul hs0 hs1, add_sub_cancel_left]
    have hseg_comp : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        segPoint E x (segPoint E x y s) t = segPoint E x y (s * t) := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hst1 : s * t ≤ 1 := (mul_le_of_le_one_right hs0 ht.2).trans hs1
      ext
      rw [segPoint_val_eq_add_smul ht.1 ht.2, segPoint_val_eq_add_smul hs0 hs1,
        segPoint_val_eq_add_smul (mul_nonneg hs0 ht.1) hst1]
      simp only [add_sub_cancel_left, smul_smul]
      ring_nf
    rw [hftc]
    have hcongr : ∫ t in (0 : ℝ)..1,
          ⟪(segPoint E x y s).val - x.val, g.grad (segPoint E x (segPoint E x y s) t)⟫ =
        ∫ t in (0 : ℝ)..1, s * ⟪y.val - x.val, g.grad (segPoint E x y (s * t))⟫ := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [hdiff, real_inner_smul_left, hseg_comp t ht]
    rw [hcongr, intervalIntegral.integral_const_mul]
    have hsub := intervalIntegral.smul_integral_comp_mul_left
      (f := fun u ↦ ⟪y.val - x.val, g.grad (segPoint E x y u)⟫) (a := 0) (b := 1) s
    simpa [smul_eq_mul, mul_zero, mul_one] using hsub

/-- First-order convexity inequality on $E$:
$g(y) \ge g(x) + \langle y - x \mid \nabla g(x) \rangle$. -/
theorem C1Convex.firstOrder_convex {E : ConvexBody H} (g : C1Convex E) (x y : BodyPt E) :
    g.val x + ⟪y.val - x.val, g.grad x⟫ ≤ g.val y := by
  let φ : ℝ → ℝ := fun u ↦ ⟪y.val - x.val, g.grad (segPoint E x y u)⟫
  have hφ_cont : Continuous φ :=
    continuous_const.inner (g.grad.continuous.comp (continuous_segPoint E x y))
  have hφ0 : φ 0 = ⟪y.val - x.val, g.grad x⟫ := by
    have : segPoint E x y 0 = x := BodyPt.ext (by simp)
    simp [φ, this]
  suffices hle : φ 0 ≤ g.val y - g.val x by linarith [hφ0]
  by_contra hlt
  push Not at hlt
  let δ := (φ 0 - (g.val y - g.val x)) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨r, hrpos, hr⟩ := Metric.continuousAt_iff.mp hφ_cont.continuousAt δ hδ
  let s := min (1 : ℝ) (r / 2)
  have hspos : 0 < s := lt_min zero_lt_one (half_pos hrpos)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hconv : g.val (segPoint E x y s) - g.val x ≤ s * (g.val y - g.val x) := by
    have := g.convex_val x y s hspos.le hs1
    linarith
  have hlow : ∀ u ∈ Set.Icc (0 : ℝ) s, φ 0 - δ ≤ φ u := fun u hu ↦ by
    have hud : dist u 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      have : s ≤ r / 2 := min_le_right _ _
      linarith [hu.2]
    have hdiff := hr hud
    rw [Real.dist_eq] at hdiff
    linarith [(abs_lt.mp hdiff).1]
  have hint_ge : s * (φ 0 - δ) ≤ ∫ u in (0 : ℝ)..s, φ u := by
    have h1 := intervalIntegral.integral_mono_on hspos.le intervalIntegrable_const
      (hφ_cont.intervalIntegrable (μ := volume) 0 s) hlow
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    exact h1
  have hint_eq : g.val (segPoint E x y s) - g.val x = ∫ u in (0 : ℝ)..s, φ u :=
    g.sub_eq_integral_segment x y hspos.le hs1
  have hstrict : s * (g.val y - g.val x) < s * (φ 0 - δ) :=
    mul_lt_mul_of_pos_left (by dsimp only [δ]; linarith) hspos
  linarith

/-- First-order convexity inequality for `IsC1ConvexOn` on any compact convex subset
$E \subseteq \mathrm{dom}(f)$. -/
theorem IsC1ConvexOn.firstOrder_convex {domF : Set H} {f : H → ℝ} {gradF : H → H}
    (hf : IsC1ConvexOn domF f gradF) {E : ConvexBody H} (hE : (E : Set H) ⊆ domF)
    {x y : H} (hx : x ∈ E) (hy : y ∈ E) :
    f x + ⟪y - x, gradF x⟫ ≤ f y :=
  (hf.restrictToConvexBody hE).firstOrder_convex ⟨x, hx⟩ ⟨y, hy⟩

end SegmentAndC1Convex

end Papers.arxiv_2606_03383
