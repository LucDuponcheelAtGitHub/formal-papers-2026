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

public import Papers.arxiv_2606_03383.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import PaperLib.Optimization.FirstOrder.ConditionalGradient
public import Mathlib.Analysis.Convex.Strong

/-!
# Optimization Constants, Strong Convexity, and Standing Assumptions (Sections 2–4)

Formalizes the optimal value $\mathrm{P}^\star$, open-loop Frank-Wolfe step size
$\lambda_n = 2/(n+2)$, uniform curvature constant (`DEF:uniformCurvatureConstant`,
`EQ:smoothnessConnection`), Lipschitz constant (`LEM:lipschitzConstant`), strong convexity
definitions (`DEF:stronglyConvexFunctions`, `DEF:stronglyConvexSet`), and Assumptions 1–6
(`ASS:hausdorffConvergence` through `ASS:domainContainmentExterior`) of Kaiser–Sutter
(`arXiv:2606.03383`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_03383

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology Pointwise RealInnerProductSpace ENNReal

section OptValCurvatureLipschitz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Optimal value $\mathrm{P}^\star = \inf_{x \in D} f(x)$ of problem
`\eqref{EQ:generalProblem}`. -/
def optVal (f : H → ℝ) (D : ConvexBody H) : ℝ :=
  sInf (f '' (D : Set H))

/-- Unfolding lemma for `optVal`. -/
theorem optVal_def (f : H → ℝ) (D : ConvexBody H) :
    optVal f D = sInf (f '' (D : Set H)) := by rfl

/-- Any continuous objective attains `optVal f D` at some $x^\star \in D$. -/
theorem exists_minimizer_optVal {f : H → ℝ} {D : ConvexBody H}
    (hcont : ContinuousOn f (D : Set H)) :
    ∃ xstar ∈ D, f xstar = optVal f D ∧ ∀ x ∈ D, f xstar ≤ f x := by
  obtain ⟨xstar, hxstar, hmin⟩ := D.isCompact.exists_isMinOn D.nonempty hcont
  refine ⟨xstar, hxstar, ?_, fun x hx ↦ hmin hx⟩
  rw [optVal_def]
  apply le_antisymm
  · refine le_csInf (D.nonempty.image f) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hmin hx
  · exact csInf_le ((D.isCompact.image_of_continuousOn hcont).bddBelow) ⟨xstar, hxstar, rfl⟩

/-- `optVal f D ≤ f x` for any $x \in D$ when $f$ is continuous on $D$. -/
theorem optVal_le_of_mem {f : H → ℝ} {D : ConvexBody H}
    (hcont : ContinuousOn f (D : Set H)) {x : H} (hx : x ∈ D) :
    optVal f D ≤ f x := by
  obtain ⟨xstar, _, hopt, hmin⟩ := exists_minimizer_optVal hcont
  rw [← hopt]
  exact hmin x hx

/-- Standard Frank-Wolfe open-loop step size $\lambda_n = \frac{2}{n + 2}$
(`TauCeti.frankWolfeStepSize`). -/
def fwStepSize (n : ℕ) : ℝ :=
  TauCeti.frankWolfeStepSize n

/-- Unfolding lemma for `fwStepSize`. -/
@[simp]
theorem fwStepSize_eq (n : ℕ) : fwStepSize n = 2 / ((n : ℝ) + 2) :=
  TauCeti.frankWolfeStepSize_def n

/-- `fwStepSize 0 = 1`. -/
theorem fwStepSize_zero : fwStepSize 0 = 1 :=
  TauCeti.frankWolfeStepSize_zero

/-- Positivity of `fwStepSize n`. -/
theorem fwStepSize_pos (n : ℕ) : 0 < fwStepSize n :=
  TauCeti.frankWolfeStepSize_pos n

/-- Upper bound `fwStepSize n ≤ 1`. -/
theorem fwStepSize_le_one (n : ℕ) : fwStepSize n ≤ 1 :=
  TauCeti.frankWolfeStepSize_le_one n

/-- `DEF:uniformCurvatureConstant`: the uniform curvature constant $C \in [0, \infty]$ of $f$ on
a compact convex domain $E \in \mathscr{D}$, valued in `EReal` to faithfully allow $C = \infty$. -/
def unifCurvConst (f : H → ℝ) (gradF : H → H) (E : ConvexBody H) : EReal :=
  ⨆ p : {p : E × E × ℝ // p.2.2 ∈ Set.Ioc (0 : ℝ) 1},
    (((2 / p.1.2.2 ^ 2) * (f (p.1.1.1 + p.1.2.2 • (p.1.2.1.1 - p.1.1.1)) -
      f p.1.1.1 - p.1.2.2 * ⟪p.1.2.1.1 - p.1.1.1, gradF p.1.1.1⟫) : ℝ) : EReal)

/-- Unfolding lemma for `unifCurvConst`. -/
theorem unifCurvConst_def (f : H → ℝ) (gradF : H → H) (E : ConvexBody H) :
    unifCurvConst f gradF E =
      ⨆ p : {p : E × E × ℝ // p.2.2 ∈ Set.Ioc (0 : ℝ) 1},
        (((2 / p.1.2.2 ^ 2) * (f (p.1.1.1 + p.1.2.2 • (p.1.2.1.1 - p.1.1.1)) -
          f p.1.1.1 - p.1.2.2 * ⟪p.1.2.1.1 - p.1.1.1, gradF p.1.1.1⟫) : ℝ) : EReal) := by
  rfl

/-- Every curvature quotient on $E$ with $\lambda \in (0, 1]$ is bounded by `unifCurvConst`. -/
theorem curvQuotient_le_unifCurvConst (f : H → ℝ) (gradF : H → H) (E : ConvexBody H)
    {x s : H} (hx : x ∈ E) (hs : s ∈ E) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) :
    (((2 / l ^ 2) * (f (x + l • (s - x)) - f x - l * ⟪s - x, gradF x⟫) : ℝ) : EReal) ≤
      unifCurvConst f gradF E :=
  le_iSup (f := fun p : {p : E × E × ℝ // p.2.2 ∈ Set.Ioc (0 : ℝ) 1} ↦
    (((2 / p.1.2.2 ^ 2) * (f (p.1.1.1 + p.1.2.2 • (p.1.2.1.1 - p.1.1.1)) -
      f p.1.1.1 - p.1.2.2 * ⟪p.1.2.1.1 - p.1.1.1, gradF p.1.1.1⟫) : ℝ) : EReal))
    ⟨(⟨x, hx⟩, ⟨s, hs⟩, l), hl0, hl1⟩

/-- `0 ≤ unifCurvConst f gradF E` unconditionally. -/
theorem unifCurvConst_nonneg (f : H → ℝ) (gradF : H → H) (E : ConvexBody H) :
    (0 : EReal) ≤ unifCurvConst f gradF E := by
  obtain ⟨x, hx⟩ := E.nonempty
  have h := curvQuotient_le_unifCurvConst f gradF E hx hx zero_lt_one le_rfl
  simpa using h

/-- Real quadratic upper bound from a finite uniform curvature bound `unifCurvConst ≤ C`. -/
theorem curv_quad_bound_of_le {f : H → ℝ} {gradF : H → H} {E : ConvexBody H} {C : ℝ}
    (hC : unifCurvConst f gradF E ≤ (C : EReal))
    {x s : H} (hx : x ∈ E) (hs : s ∈ E) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    f (x + l • (s - x)) ≤ f x + l * ⟪s - x, gradF x⟫ + (C / 2) * l ^ 2 := by
  rcases eq_or_lt_of_le hl0 with rfl | hlpos
  · simp
  · have hq := (curvQuotient_le_unifCurvConst f gradF E hx hs hlpos hl1).trans hC
    rw [EReal.coe_le_coe_iff] at hq
    have hl2 : 0 < l ^ 2 := sq_pos_of_pos hlpos
    have hmul : (2 / l ^ 2) * (f (x + l • (s - x)) - f x - l * ⟪s - x, gradF x⟫) * (l ^ 2 / 2) ≤
        C * (l ^ 2 / 2) := mul_le_mul_of_nonneg_right hq (by positivity)
    have hsimp : (2 / l ^ 2) * (f (x + l • (s - x)) - f x - l * ⟪s - x, gradF x⟫) *
        (l ^ 2 / 2) = f (x + l • (s - x)) - f x - l * ⟪s - x, gradF x⟫ := by
      field_simp
    linarith

/-- Bridge to canonical `TauCeti.HasJaggiCurvatureOn`. -/
theorem hasJaggiCurvatureOn_of_unifCurvConst_le {f : H → ℝ} {gradF : H → H} {E : ConvexBody H}
    {C : ℝ} (hC : unifCurvConst f gradF E ≤ (C : EReal)) :
    TauCeti.HasJaggiCurvatureOn (E : Set H) C f (fun x ↦ (innerSL ℝ (gradF x)).toLinearMap) := by
  rw [TauCeti.hasJaggiCurvatureOn_iff]
  refine ⟨EReal.coe_le_coe_iff.mp ((unifCurvConst_nonneg f gradF E).trans hC), ?_⟩
  intro x hx s hs η hη
  have h := curv_quad_bound_of_le hC hx hs hη.1 hη.2
  simpa [ContinuousLinearMap.coe_coe, innerSL_apply_apply, real_inner_comm] using h

/-- `EQ:smoothnessConnection`: if $\nabla f$ is $L_\nabla$-Lipschitz on $E$, then
$C \le \mathrm{diam}(E)^2 L_\nabla$. -/
theorem unifCurvConst_le_diam_sq_mul_lipschitz {domF : Set H} {f : H → ℝ} {gradF : H → H}
    (hf : IsC1ConvexOn domF f gradF) {E : ConvexBody H} (hE : (E : Set H) ⊆ domF)
    {Lgrad : ℝ} (hLgrad : 0 ≤ Lgrad)
    (hsmooth : ∀ x ∈ E, ∀ y ∈ E, ‖gradF x - gradF y‖ ≤ Lgrad * ‖x - y‖) :
    unifCurvConst f gradF E ≤ (((Metric.diam (E : Set H)) ^ 2 * Lgrad : ℝ) : EReal) := by
  let g := hf.restrictToConvexBody hE
  refine iSup_le fun ⟨⟨x, s, l⟩, hl0, hl1⟩ ↦ ?_
  rw [EReal.coe_le_coe_iff]
  let xp : BodyPt E := ⟨x.1, x.2⟩
  let sp : BodyPt E := ⟨s.1, s.2⟩
  have hseg_val : (segPoint E xp sp l).val = x.1 + l • (s.1 - x.1) :=
    segPoint_val_eq_add_smul hl0.le hl1
  have hgrad_pt : ∀ u, gradF (segPoint E xp sp u).val = g.grad (segPoint E xp sp u) :=
    fun u ↦ by simp [g]
  have hsub_int : f (x.1 + l • (s.1 - x.1)) - f x.1 - l * ⟪s.1 - x.1, gradF x.1⟫ =
      ∫ u in (0 : ℝ)..l, ⟪s.1 - x.1, gradF (segPoint E xp sp u).val - gradF x.1⟫ := by
    have h1 := g.sub_eq_integral_segment xp sp hl0.le hl1
    simp only [g, IsC1ConvexOn.restrictToConvexBody_val,
      IsC1ConvexOn.restrictToConvexBody_grad] at h1
    change f (segPoint E xp sp l).val - f x.1 =
      ∫ u in (0 : ℝ)..l, ⟪s.1 - x.1, gradF (segPoint E xp sp u).val⟫ at h1
    rw [hseg_val] at h1
    have hc1 : Continuous (fun u ↦ ⟪s.1 - x.1, gradF (segPoint E xp sp u).val⟫) := by
      simp_rw [hgrad_pt]
      exact continuous_const.inner (g.grad.continuous.comp (continuous_segPoint E xp sp))
    have hc2 : IntervalIntegrable (fun _ : ℝ ↦ ⟪s.1 - x.1, gradF x.1⟫) volume 0 l :=
      intervalIntegrable_const
    rw [h1, show l * ⟪s.1 - x.1, gradF x.1⟫ = ∫ _ in (0 : ℝ)..l, ⟪s.1 - x.1, gradF x.1⟫ by
      simp [intervalIntegral.integral_const, smul_eq_mul],
      ← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 l) hc2]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [inner_sub_right]
  have hle_int : ∫ u in (0 : ℝ)..l, ⟪s.1 - x.1, gradF (segPoint E xp sp u).val - gradF x.1⟫ ≤
      ∫ u in (0 : ℝ)..l, (Lgrad * ‖s.1 - x.1‖ ^ 2) * u := by
    refine intervalIntegral.integral_mono_on hl0.le ?_ ?_ fun u hu ↦ ?_
    · have hcont : Continuous
          (fun u ↦ ⟪s.1 - x.1, gradF (segPoint E xp sp u).val - gradF x.1⟫) := by
        simp_rw [hgrad_pt]
        exact continuous_const.inner
          ((g.grad.continuous.comp (continuous_segPoint E xp sp)).sub continuous_const)
      exact hcont.intervalIntegrable (μ := volume) 0 l
    · exact ((continuous_const.mul continuous_id).intervalIntegrable (μ := volume) 0 l)
    · have hu1 : u ≤ 1 := hu.2.trans hl1
      have hpt : (segPoint E xp sp u).val - x.1 = u • (s.1 - x.1) := by
        rw [segPoint_val_eq_add_smul hu.1 hu1, add_sub_cancel_left]
      calc ⟪s.1 - x.1, gradF (segPoint E xp sp u).val - gradF x.1⟫
          ≤ ‖s.1 - x.1‖ * ‖gradF (segPoint E xp sp u).val - gradF x.1‖ := real_inner_le_norm _ _
        _ ≤ ‖s.1 - x.1‖ * (Lgrad * ‖(segPoint E xp sp u).val - x.1‖) := by
            gcongr; exact hsmooth _ (segPoint E xp sp u).mem _ x.2
        _ = ‖s.1 - x.1‖ * (Lgrad * (u * ‖s.1 - x.1‖)) := by
            rw [hpt, norm_smul, Real.norm_of_nonneg hu.1]
        _ = (Lgrad * ‖s.1 - x.1‖ ^ 2) * u := by ring
  have hint_id : ∫ u in (0 : ℝ)..l, u = l ^ 2 / 2 := by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) l, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) u u := fun u _ ↦ by
      have hd := (hasDerivAt_pow 2 u).div_const (2 : ℝ)
      exact hd.congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (continuous_id.intervalIntegrable (μ := volume) 0 l)
    simpa using hftc
  have hint_eval : ∫ u in (0 : ℝ)..l, (Lgrad * ‖s.1 - x.1‖ ^ 2) * u =
      (Lgrad * ‖s.1 - x.1‖ ^ 2) * (l ^ 2 / 2) := by
    rw [intervalIntegral.integral_const_mul, hint_id]
  have hdiam : ‖s.1 - x.1‖ ≤ Metric.diam (E : Set H) := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem E.isCompact.isBounded s.2 x.2
  have hsq : ‖s.1 - x.1‖ ^ 2 ≤ (Metric.diam (E : Set H)) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (s.1 - x.1), Metric.diam_nonneg (s := (E : Set H))]) hdiam
  rw [hsub_int]
  have h1 : (2 / l ^ 2) *
      (∫ u in (0 : ℝ)..l, ⟪s.1 - x.1, gradF (segPoint E xp sp u).val - gradF x.1⟫) ≤
      (2 / l ^ 2) * ((Lgrad * ‖s.1 - x.1‖ ^ 2) * (l ^ 2 / 2)) := by
    gcongr
    linarith [hle_int, hint_eval]
  have h2 : (2 / l ^ 2) * ((Lgrad * ‖s.1 - x.1‖ ^ 2) * (l ^ 2 / 2)) =
      Lgrad * ‖s.1 - x.1‖ ^ 2 := by
    have hl2 : l ^ 2 ≠ 0 := (sq_pos_of_pos hl0).ne'
    field_simp
  calc (2 / l ^ 2) *
        (∫ u in (0 : ℝ)..l, ⟪s.1 - x.1, gradF (segPoint E xp sp u).val - gradF x.1⟫)
      ≤ Lgrad * ‖s.1 - x.1‖ ^ 2 := by linarith
    _ ≤ Lgrad * (Metric.diam (E : Set H)) ^ 2 := by gcongr
    _ = (Metric.diam (E : Set H)) ^ 2 * Lgrad := mul_comm _ _

/-- `LEM:lipschitzConstant`: Lipschitz constant $L = \max_{x \in E} \|\nabla f(x)\|$ on a compact
convex domain $E$. -/
def lipschitzBound (gradF : H → H) (E : ConvexBody H) : ℝ :=
  ⨆ x : E, ‖gradF x.1‖

/-- Unfolding lemma for `lipschitzBound`. -/
theorem lipschitzBound_def (gradF : H → H) (E : ConvexBody H) :
    lipschitzBound gradF E = ⨆ x : E, ‖gradF x.1‖ := by rfl

/-- `0 ≤ lipschitzBound gradF E`. -/
theorem lipschitzBound_nonneg (gradF : H → H) (E : ConvexBody H) :
    0 ≤ lipschitzBound gradF E := by
  have : Nonempty E := E.nonempty.to_subtype
  exact Real.iSup_nonneg fun x ↦ norm_nonneg _

/-- Pointwise gradient norm bound `‖gradF x‖ ≤ lipschitzBound gradF E` for $x \in E$. -/
theorem norm_grad_le_lipschitzBound {gradF : H → H} {E : ConvexBody H}
    (hcont : ContinuousOn gradF (E : Set H)) {x : H} (hx : x ∈ E) :
    ‖gradF x‖ ≤ lipschitzBound gradF E := by
  have hbdd : BddAbove (Set.range fun y : E ↦ ‖gradF y.1‖) := by
    have hcomp : IsCompact ((fun y : H ↦ ‖gradF y‖) '' (E : Set H)) :=
      E.isCompact.image_of_continuousOn hcont.norm
    exact hcomp.bddAbove.mono (by rintro _ ⟨y, rfl⟩; exact ⟨y.1, y.2, rfl⟩)
  exact le_ciSup hbdd ⟨x, hx⟩

/-- `LEM:lipschitzConstant`: $f$ is Lipschitz continuous on $E$ with constant
$L = \max_{x \in E} \|\nabla f(x)\|$. -/
theorem abs_sub_le_lipschitzBound {domF : Set H} {f : H → ℝ} {gradF : H → H}
    (hf : IsC1ConvexOn domF f gradF) {E : ConvexBody H} (hE : (E : Set H) ⊆ domF)
    {x y : H} (hx : x ∈ E) (hy : y ∈ E) :
    |f y - f x| ≤ lipschitzBound gradF E * ‖y - x‖ := by
  let g := hf.restrictToConvexBody hE
  let xp : BodyPt E := ⟨x, hx⟩
  let yp : BodyPt E := ⟨y, hy⟩
  have hftc : f y - f x =
      ∫ t in (0 : ℝ)..1, ⟪y - x, gradF (segPoint E xp yp t).val⟫ := by
    have h := g.ftc_segment xp yp
    simpa [g, xp, yp] using h
  rw [hftc]
  have hcont_grad : ContinuousOn gradF (E : Set H) := (isC1ConvexOn_iff.mp hf).2.2.1.mono hE
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖⟪y - x, gradF (segPoint E xp yp t).val⟫‖ ≤
        lipschitzBound gradF E * ‖y - x‖ := fun t _ ↦ by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hgn := norm_grad_le_lipschitzBound hcont_grad (segPoint E xp yp t).mem
    nlinarith [norm_nonneg (y - x)]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa [sub_zero, abs_one, mul_one, Real.norm_eq_abs] using hint

/-- `DEF:stronglyConvexFunctions`: a $C^1$ function $g$ is $\mu$-strongly convex on a convex set
$K \subseteq \mathrm{dom}(g)$. -/
def IsStronglyConvexFunOn (μ : ℝ) (K : Set H) (f : H → ℝ) (gradF : H → H) : Prop :=
  0 < μ ∧ ∀ x ∈ K, ∀ y ∈ K,
    f y + ⟪x - y, gradF y⟫ + (μ / 2) * ‖x - y‖ ^ 2 ≤ f x

/-- Equivalence characterization of `IsStronglyConvexFunOn`. -/
@[simp]
theorem isStronglyConvexFunOn_iff {μ : ℝ} {K : Set H} {f : H → ℝ} {gradF : H → H} :
    IsStronglyConvexFunOn μ K f gradF ↔
      0 < μ ∧ ∀ x ∈ K, ∀ y ∈ K,
        f y + ⟪x - y, gradF y⟫ + (μ / 2) * ‖x - y‖ ^ 2 ≤ f x := by
  rfl

/-- Bridge from Mathlib's `StrongConvexOn` (with Fréchet derivative) to `IsStronglyConvexFunOn`. -/
theorem isStronglyConvexFunOn_of_strongConvexOn {μ : ℝ} {K : Set H} {f : H → ℝ} {gradF : H → H}
    (hμ : 0 < μ) (hsc : StrongConvexOn K μ f)
    (hderiv : ∀ y ∈ K, HasFDerivAt f (innerSL ℝ (gradF y)) y) :
    IsStronglyConvexFunOn μ K f gradF := by
  refine ⟨hμ, fun x hx y hy ↦ ?_⟩
  let γ : ℝ → H := fun t ↦ (1 - t) • y + t • x
  have hγ_deriv : HasDerivAt γ (x - y) (0 : ℝ) := by
    have hsub : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s) (0 - 1) (0 : ℝ) :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • y) ((0 - 1 : ℝ) • y) (0 : ℝ) :=
      HasDerivAt.smul_const hsub y
    have h2 : HasDerivAt (fun s : ℝ ↦ s • x) ((1 : ℝ) • x) (0 : ℝ) :=
      HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) x
    exact (h1.add h2).congr_deriv (by simp [sub_eq_add_neg, add_comm])
  have hcomp : HasDerivAt (fun t ↦ f (γ t)) ⟪x - y, gradF y⟫ (0 : ℝ) := by
    have h0 : γ 0 = y := by simp [γ]
    have hdy : HasFDerivAt f (innerSL ℝ (gradF y)) (γ 0) := by
      rw [h0]; exact hderiv y hy
    exact (hdy.comp_hasDerivAt (0 : ℝ) hγ_deriv).congr_deriv
      (by simp [innerSL_apply_apply, real_inner_comm])
  have hlim : Tendsto (fun t : ℝ ↦ (f (γ t) - f y) / t) (𝓝[>] 0) (𝓝 ⟪x - y, gradF y⟫) := by
    have hslope := hcomp.tendsto_slope_zero_right
    simpa [γ, div_eq_inv_mul] using hslope
  have hlim_rhs : Tendsto (fun t : ℝ ↦ f x - f y - (μ / 2) * (1 - t) * ‖x - y‖ ^ 2) (𝓝[>] 0)
      (𝓝 (f x - f y - (μ / 2) * ‖x - y‖ ^ 2)) := by
    have hcont : Continuous (fun t : ℝ ↦ f x - f y - (μ / 2) * (1 - t) * ‖x - y‖ ^ 2) := by
      fun_prop
    have ht0 : Tendsto (fun t : ℝ ↦ f x - f y - (μ / 2) * (1 - t) * ‖x - y‖ ^ 2) (𝓝 0)
        (𝓝 (f x - f y - (μ / 2) * (1 - 0) * ‖x - y‖ ^ 2)) := hcont.continuousAt.tendsto
    simpa using ht0.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (f (γ t) - f y) / t ≤ f x - f y - (μ / 2) * (1 - t) * ‖x - y‖ ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hsc_t := hsc.2 hy hx (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [norm_sub_rev] at hsc_t
    simp only [smul_eq_mul] at hsc_t
    have hle : f (γ t) - f y ≤ t * (f x - f y - (μ / 2) * (1 - t) * ‖x - y‖ ^ 2) := by
      dsimp only [γ]
      linarith
    exact (div_le_iff₀ ht.1).mpr (by linarith)
  have hfin := le_of_tendsto_of_tendsto hlim hlim_rhs hev
  linarith

/-- `DEF:stronglyConvexSet`: a set $K \subseteq H$ is $\alpha$-strongly convex ($\alpha > 0$) iff
$\lambda x + (1 - \lambda) y + \lambda (1 - \lambda) \frac{\alpha}{2} \|x - y\|^2 z \in K$ for all
$x, y \in K$, $\lambda \in [0, 1]$, and unit vectors $z \in H$. -/
def IsStronglyConvexSet (α : ℝ) (K : Set H) : Prop :=
  0 < α ∧ ∀ x ∈ K, ∀ y ∈ K, ∀ l ∈ Set.Icc (0 : ℝ) 1, ∀ z : H, ‖z‖ = 1 →
    l • x + (1 - l) • y + (l * (1 - l) * (α / 2) * ‖x - y‖ ^ 2) • z ∈ K

/-- Equivalence characterization of `IsStronglyConvexSet`. -/
@[simp]
theorem isStronglyConvexSet_iff {α : ℝ} {K : Set H} :
    IsStronglyConvexSet α K ↔
      0 < α ∧ ∀ x ∈ K, ∀ y ∈ K, ∀ l ∈ Set.Icc (0 : ℝ) 1, ∀ z : H, ‖z‖ = 1 →
        l • x + (1 - l) • y + (l * (1 - l) * (α / 2) * ‖x - y‖ ^ 2) • z ∈ K := by
  rfl

end OptValCurvatureLipschitz

section EventsAndAssumptions

variable {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Event $N^+ = \{\bigcup_{n \in \mathbb{N}} \mathbf{D}_n \subseteq E\}$ from
`\eqref{EQ:eventN}`. -/
def eventNPlus (Dproc : ℕ → Ω → ConvexBody H) (E : ConvexBody H) : Set Ω :=
  ⋂ n : ℕ, {ω : Ω | (Dproc (n + 1) ω : Set H) ⊆ (E : Set H)}

/-- Membership characterization for `eventNPlus`. -/
@[simp]
theorem mem_eventNPlus_iff {Dproc : ℕ → Ω → ConvexBody H} {E : ConvexBody H} {ω : Ω} :
    ω ∈ eventNPlus Dproc E ↔ ∀ n : ℕ, (Dproc (n + 1) ω : Set H) ⊆ (E : Set H) := by
  simp [eventNPlus]

/-- Event $N = N^+ \cap \{\mathbf{X}_0 \in E\}$ from `\eqref{EQ:eventNUpdated}`. -/
def eventN (Dproc : ℕ → Ω → ConvexBody H) (E : ConvexBody H) (X0 : Ω → H) : Set Ω :=
  eventNPlus Dproc E ∩ {ω : Ω | X0 ω ∈ (E : Set H)}

/-- Membership characterization for `eventN`. -/
@[simp]
theorem mem_eventN_iff {Dproc : ℕ → Ω → ConvexBody H} {E : ConvexBody H} {X0 : Ω → H} {ω : Ω} :
    ω ∈ eventN Dproc E X0 ↔
      (∀ n : ℕ, (Dproc (n + 1) ω : Set H) ⊆ (E : Set H)) ∧ X0 ω ∈ (E : Set H) := by
  simp [eventN]

/-- Event $N_0^+ = \{\bigcup_{n \ge 1} \mathbf{D}_n \cup D \subseteq \mathbf{E} \subseteq
\mathrm{dom}(f)\}$ from `\eqref{EQ:eventN0}`. -/
def eventN0Plus (Dproc : ℕ → Ω → ConvexBody H) (D : ConvexBody H)
    (Eproc : Ω → ConvexBody H) (domF : Set H) : Set Ω :=
  (⋂ n : ℕ, {ω : Ω | (Dproc (n + 1) ω : Set H) ⊆ (Eproc ω : Set H)}) ∩
    {ω : Ω | (D : Set H) ⊆ (Eproc ω : Set H)} ∩
    {ω : Ω | (Eproc ω : Set H) ⊆ domF}

/-- Membership characterization for `eventN0Plus`. -/
@[simp]
theorem mem_eventN0Plus_iff {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H}
    {Eproc : Ω → ConvexBody H} {domF : Set H} {ω : Ω} :
    ω ∈ eventN0Plus Dproc D Eproc domF ↔
      (∀ n : ℕ, (Dproc (n + 1) ω : Set H) ⊆ (Eproc ω : Set H)) ∧
      (D : Set H) ⊆ (Eproc ω : Set H) ∧
      (Eproc ω : Set H) ⊆ domF := by
  simp [eventN0Plus, and_assoc]

/-- Event $N_0 = N_0^+ \cap \{\mathbf{X}_0 \in \mathbf{E}\}$ from `REM:setAdaptation`. -/
def eventN0 (Dproc : ℕ → Ω → ConvexBody H) (D : ConvexBody H)
    (Eproc : Ω → ConvexBody H) (domF : Set H) (X0 : Ω → H) : Set Ω :=
  eventN0Plus Dproc D Eproc domF ∩ {ω : Ω | X0 ω ∈ (Eproc ω : Set H)}

/-- Membership characterization for `eventN0`. -/
@[simp]
theorem mem_eventN0_iff {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H}
    {Eproc : Ω → ConvexBody H} {domF : Set H} {X0 : Ω → H} {ω : Ω} :
    ω ∈ eventN0 Dproc D Eproc domF X0 ↔
      (∀ n : ℕ, (Dproc (n + 1) ω : Set H) ⊆ (Eproc ω : Set H)) ∧
      (D : Set H) ⊆ (Eproc ω : Set H) ∧
      (Eproc ω : Set H) ⊆ domF ∧
      X0 ω ∈ (Eproc ω : Set H) := by
  simp [eventN0, and_assoc]

/-- Definitional unfolding of `eventNPlus`. -/
theorem eventNPlus_def (Dproc : ℕ → Ω → ConvexBody H) (E : ConvexBody H) :
    eventNPlus Dproc E = ⋂ n : ℕ, {ω : Ω | (Dproc (n + 1) ω : Set H) ⊆ (E : Set H)} := by
  rfl

/-- Definitional unfolding of `eventN`. -/
theorem eventN_def (Dproc : ℕ → Ω → ConvexBody H) (E : ConvexBody H) (X0 : Ω → H) :
    eventN Dproc E X0 = eventNPlus Dproc E ∩ {ω : Ω | X0 ω ∈ (E : Set H)} := by
  rfl

/-- Definitional unfolding of `eventN0Plus`. -/
theorem eventN0Plus_def (Dproc : ℕ → Ω → ConvexBody H) (D : ConvexBody H)
    (Eproc : Ω → ConvexBody H) (domF : Set H) :
    eventN0Plus Dproc D Eproc domF =
      (⋂ n : ℕ, {ω : Ω | (Dproc (n + 1) ω : Set H) ⊆ (Eproc ω : Set H)}) ∩
        {ω : Ω | (D : Set H) ⊆ (Eproc ω : Set H)} ∩
        {ω : Ω | (Eproc ω : Set H) ⊆ domF} := by
  rfl

/-- Definitional unfolding of `eventN0`. -/
theorem eventN0_def (Dproc : ℕ → Ω → ConvexBody H) (D : ConvexBody H)
    (Eproc : Ω → ConvexBody H) (domF : Set H) (X0 : Ω → H) :
    eventN0 Dproc D Eproc domF X0 =
      eventN0Plus Dproc D Eproc domF ∩ {ω : Ω | X0 ω ∈ (Eproc ω : Set H)} := by
  rfl

/-- Event for the domain convergence rate in Assumption 4 ($n \ge 1$). -/
def eventDomainRate (Dproc : ℕ → Ω → ConvexBody H) (D : ConvexBody H) (c₁ r₁ η₁ : ℝ) : Set Ω :=
  {ω : Ω | ∀ n : ℕ, 1 ≤ n → dist (Dproc (n + 1) ω) D ≤ c₁ * (fwStepSize n) ^ r₁ + η₁}

/-- Definitional unfolding of `eventDomainRate`. -/
theorem eventDomainRate_def (Dproc : ℕ → Ω → ConvexBody H) (D : ConvexBody H) (c₁ r₁ η₁ : ℝ) :
    eventDomainRate Dproc D c₁ r₁ η₁ =
      {ω : Ω | ∀ n : ℕ, 1 ≤ n → dist (Dproc (n + 1) ω) D ≤ c₁ * (fwStepSize n) ^ r₁ + η₁} := by
  rfl

/-- Membership characterization for `eventDomainRate`. -/
@[simp]
theorem mem_eventDomainRate_iff {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H}
    {c₁ r₁ η₁ : ℝ} {ω : Ω} :
    ω ∈ eventDomainRate Dproc D c₁ r₁ η₁ ↔
      ∀ n : ℕ, 1 ≤ n → dist (Dproc (n + 1) ω) D ≤ c₁ * (fwStepSize n) ^ r₁ + η₁ := by
  rfl

/-- Event for the gradient convergence rate in Assumption 4 ($n \ge 1$). -/
def eventGradRate {E : ConvexBody H} (Fproc : ℕ → Ω → C1Convex E) (fE : C1Convex E)
    (c₂ r₂ η₂ : ℝ) : Set Ω :=
  {ω : Ω | ∀ n : ℕ, 1 ≤ n → gradDist (Fproc (n + 1) ω) fE ≤ c₂ * (fwStepSize n) ^ r₂ + η₂}

/-- Definitional unfolding of `eventGradRate`. -/
theorem eventGradRate_def {E : ConvexBody H} (Fproc : ℕ → Ω → C1Convex E) (fE : C1Convex E)
    (c₂ r₂ η₂ : ℝ) :
    eventGradRate Fproc fE c₂ r₂ η₂ =
      {ω : Ω | ∀ n : ℕ, 1 ≤ n →
        gradDist (Fproc (n + 1) ω) fE ≤ c₂ * (fwStepSize n) ^ r₂ + η₂} := by
  rfl

/-- Membership characterization for `eventGradRate`. -/
@[simp]
theorem mem_eventGradRate_iff {E : ConvexBody H} {Fproc : ℕ → Ω → C1Convex E} {fE : C1Convex E}
    {c₂ r₂ η₂ : ℝ} {ω : Ω} :
    ω ∈ eventGradRate Fproc fE c₂ r₂ η₂ ↔
      ∀ n : ℕ, 1 ≤ n → gradDist (Fproc (n + 1) ω) fE ≤ c₂ * (fwStepSize n) ^ r₂ + η₂ := by
  rfl

/-- Outer domain containment event $\{D \subseteq \bigcap_{n \ge 1} \mathbf{D}_n\}$
(`\eqref{EQ:exteriorMeasurable}`). -/
def eventOuterContainment (Dproc : ℕ → Ω → ConvexBody H) (D : ConvexBody H) : Set Ω :=
  ⋂ n : ℕ, {ω : Ω | (D : Set H) ⊆ (Dproc (n + 1) ω : Set H)}

/-- Definitional unfolding of `eventOuterContainment`. -/
theorem eventOuterContainment_def (Dproc : ℕ → Ω → ConvexBody H) (D : ConvexBody H) :
    eventOuterContainment Dproc D =
      ⋂ n : ℕ, {ω : Ω | (D : Set H) ⊆ (Dproc (n + 1) ω : Set H)} := by
  rfl

/-- Membership characterization for `eventOuterContainment`. -/
@[simp]
theorem mem_eventOuterContainment_iff {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H} {ω : Ω} :
    ω ∈ eventOuterContainment Dproc D ↔
      ∀ n : ℕ, (D : Set H) ⊆ (Dproc (n + 1) ω : Set H) := by
  simp [eventOuterContainment]

/-- Inner domain containment event $I = \{\bigcup_{n \ge 1} \mathbf{D}_n \subseteq D\}$
(Assumption 6). -/
def eventInnerContainment (Dproc : ℕ → Ω → ConvexBody H) (D : ConvexBody H) : Set Ω :=
  ⋂ n : ℕ, {ω : Ω | (Dproc (n + 1) ω : Set H) ⊆ (D : Set H)}

/-- `eventInnerContainment` equals `eventNPlus`. -/
theorem eventInnerContainment_eq_eventNPlus (Dproc : ℕ → Ω → ConvexBody H) (D : ConvexBody H) :
    eventInnerContainment Dproc D = eventNPlus Dproc D := by
  rfl

/-- Membership characterization for `eventInnerContainment`. -/
@[simp]
theorem mem_eventInnerContainment_iff {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H} {ω : Ω} :
    ω ∈ eventInnerContainment Dproc D ↔
      ∀ n : ℕ, (Dproc (n + 1) ω : Set H) ⊆ (D : Set H) := by
  simp [eventInnerContainment]

/-- Assumption 1 (`ASS:hausdorffConvergence`): asymptotic Hausdorff concentration of $\mathbf{D}_n$
around $D$, stated using `ENNReal.ofReal` so unbounded sequences do not collapse to $0$. -/
def AssumpHausdorffConv [MeasurableSpace Ω] (P : Measure Ω)
    (Dproc : ℕ → Ω → ConvexBody H) (D : ConvexBody H) (β₁ η₁ : ℝ) : Prop :=
  β₁ ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ η₁ ∧
  ENNReal.ofReal (1 - β₁) ≤
    P {ω : Ω | Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (dist (Dproc (n + 1) ω) D)) atTop ≤
      ENNReal.ofReal η₁}

/-- Equivalence characterization of `AssumpHausdorffConv`. -/
theorem assumpHausdorffConv_iff [MeasurableSpace Ω] {P : Measure Ω}
    {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H} {β₁ η₁ : ℝ} :
    AssumpHausdorffConv P Dproc D β₁ η₁ ↔
      β₁ ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ η₁ ∧
      ENNReal.ofReal (1 - β₁) ≤
        P {ω : Ω | Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (dist (Dproc (n + 1) ω) D)) atTop ≤
          ENNReal.ofReal η₁} := by
  rfl

/-- Assumption 2 (`ASS:uniformDomainExtension`): deterministic uniform extension domain
$D \subseteq E \subseteq \mathrm{dom}(f)$ containing $\bigcup_{n \ge 1} \mathbf{D}_n$ with
probability at least $1 - \varepsilon$. -/
def AssumpUnifDomainExt [MeasurableSpace Ω] (P : Measure Ω)
    (Dproc : ℕ → Ω → ConvexBody H) (D E : ConvexBody H) (domF : Set H) (ε : ℝ) : Prop :=
  ε ∈ Set.Icc (0 : ℝ) 1 ∧
  (D : Set H) ⊆ (E : Set H) ∧
  (E : Set H) ⊆ domF ∧
  ENNReal.ofReal (1 - ε) ≤ P (eventNPlus Dproc E)

/-- Equivalence characterization of `AssumpUnifDomainExt`. -/
theorem assumpUnifDomainExt_iff [MeasurableSpace Ω] {P : Measure Ω}
    {Dproc : ℕ → Ω → ConvexBody H} {D E : ConvexBody H} {domF : Set H} {ε : ℝ} :
    AssumpUnifDomainExt P Dproc D E domF ε ↔
      ε ∈ Set.Icc (0 : ℝ) 1 ∧
      (D : Set H) ⊆ (E : Set H) ∧
      (E : Set H) ⊆ domF ∧
      ENNReal.ofReal (1 - ε) ≤ P (eventNPlus Dproc E) := by
  rfl

/-- Assumption 3 (`ASS:functionConvergence`): asymptotic $C^1$-norm concentration of
$\mathbf{F}_n$ around $f|_E$, using `ENNReal.ofReal` for `limsup`. -/
def AssumpFuncConv [MeasurableSpace Ω] (P : Measure Ω) {E : ConvexBody H}
    (Fproc : ℕ → Ω → C1Convex E) (fE : C1Convex E) (β₂ η₂ : ℝ) : Prop :=
  β₂ ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ η₂ ∧
  ENNReal.ofReal (1 - β₂) ≤
    P {ω : Ω | Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (dist (Fproc (n + 1) ω) fE)) atTop ≤
      ENNReal.ofReal η₂}

/-- Equivalence characterization of `AssumpFuncConv`. -/
theorem assumpFuncConv_iff [MeasurableSpace Ω] {P : Measure Ω} {E : ConvexBody H}
    {Fproc : ℕ → Ω → C1Convex E} {fE : C1Convex E} {β₂ η₂ : ℝ} :
    AssumpFuncConv P Fproc fE β₂ η₂ ↔
      β₂ ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ η₂ ∧
      ENNReal.ofReal (1 - β₂) ≤
        P {ω : Ω | Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (dist (Fproc (n + 1) ω) fE)) atTop ≤
          ENNReal.ofReal η₂} := by
  rfl

/-- Assumption 4 (`ASS:hausdorffConvergenceRateAndFunctionConvergenceRate`, domain part):
$\mathbb{P}[d_H(\mathbf{D}_{n+1}, D) \le c_1 \lambda_n^{r_1} + \eta_1\ \forall n \in \mathbb{N}]
\ge 1 - \beta_1$. -/
def AssumpDomainRate [MeasurableSpace Ω] (P : Measure Ω)
    (Dproc : ℕ → Ω → ConvexBody H) (D : ConvexBody H) (β₁ r₁ η₁ c₁ : ℝ) : Prop :=
  β₁ ∈ Set.Icc (0 : ℝ) 1 ∧ r₁ ∈ Set.Ioc (0 : ℝ) 1 ∧ 0 ≤ η₁ ∧ 0 < c₁ ∧
  ENNReal.ofReal (1 - β₁) ≤ P (eventDomainRate Dproc D c₁ r₁ η₁)

/-- Equivalence characterization of `AssumpDomainRate`. -/
theorem assumpDomainRate_iff [MeasurableSpace Ω] {P : Measure Ω}
    {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H} {β₁ r₁ η₁ c₁ : ℝ} :
    AssumpDomainRate P Dproc D β₁ r₁ η₁ c₁ ↔
      β₁ ∈ Set.Icc (0 : ℝ) 1 ∧ r₁ ∈ Set.Ioc (0 : ℝ) 1 ∧ 0 ≤ η₁ ∧ 0 < c₁ ∧
      ENNReal.ofReal (1 - β₁) ≤ P (eventDomainRate Dproc D c₁ r₁ η₁) := by
  rfl

/-- Assumption 4 (`ASS:hausdorffConvergenceRateAndFunctionConvergenceRate`, gradient part):
$\mathbb{P}[\|\nabla \mathbf{F}_{n+1} - \nabla f\|_\infty \le c_2 \lambda_n^{r_2} + \eta_2\
\forall n \in \mathbb{N}] \ge 1 - \beta_2$. -/
def AssumpGradRate [MeasurableSpace Ω] (P : Measure Ω) {E : ConvexBody H}
    (Fproc : ℕ → Ω → C1Convex E) (fE : C1Convex E) (β₂ r₂ η₂ c₂ : ℝ) : Prop :=
  β₂ ∈ Set.Icc (0 : ℝ) 1 ∧ r₂ ∈ Set.Ioc (0 : ℝ) 1 ∧ 0 ≤ η₂ ∧ 0 < c₂ ∧
  ENNReal.ofReal (1 - β₂) ≤ P (eventGradRate Fproc fE c₂ r₂ η₂)

/-- Equivalence characterization of `AssumpGradRate`. -/
theorem assumpGradRate_iff [MeasurableSpace Ω] {P : Measure Ω} {E : ConvexBody H}
    {Fproc : ℕ → Ω → C1Convex E} {fE : C1Convex E} {β₂ r₂ η₂ c₂ : ℝ} :
    AssumpGradRate P Fproc fE β₂ r₂ η₂ c₂ ↔
      β₂ ∈ Set.Icc (0 : ℝ) 1 ∧ r₂ ∈ Set.Ioc (0 : ℝ) 1 ∧ 0 ≤ η₂ ∧ 0 < c₂ ∧
      ENNReal.ofReal (1 - β₂) ≤ P (eventGradRate Fproc fE c₂ r₂ η₂) := by
  rfl

/-- Assumption 5 (`ASS:domainContainment`): outer domain containment with probability
$\ge 1 - \delta$. -/
def AssumpOuterDomain [MeasurableSpace Ω] (P : Measure Ω)
    (Dproc : ℕ → Ω → ConvexBody H) (D : ConvexBody H) (δ : ℝ) : Prop :=
  δ ∈ Set.Icc (0 : ℝ) 1 ∧ ENNReal.ofReal (1 - δ) ≤ P (eventOuterContainment Dproc D)

/-- Equivalence characterization of `AssumpOuterDomain`. -/
theorem assumpOuterDomain_iff [MeasurableSpace Ω] {P : Measure Ω}
    {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H} {δ : ℝ} :
    AssumpOuterDomain P Dproc D δ ↔
      δ ∈ Set.Icc (0 : ℝ) 1 ∧ ENNReal.ofReal (1 - δ) ≤ P (eventOuterContainment Dproc D) := by
  rfl

/-- Assumption 6 (`ASS:domainContainmentExterior`): inner domain containment with probability
$\ge 1 - \delta$. -/
def AssumpInnerDomain [MeasurableSpace Ω] (P : Measure Ω)
    (Dproc : ℕ → Ω → ConvexBody H) (D : ConvexBody H) (δ : ℝ) : Prop :=
  δ ∈ Set.Icc (0 : ℝ) 1 ∧ ENNReal.ofReal (1 - δ) ≤ P (eventInnerContainment Dproc D)

/-- Equivalence characterization of `AssumpInnerDomain`. -/
theorem assumpInnerDomain_iff [MeasurableSpace Ω] {P : Measure Ω}
    {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H} {δ : ℝ} :
    AssumpInnerDomain P Dproc D δ ↔
      δ ∈ Set.Icc (0 : ℝ) 1 ∧ ENNReal.ofReal (1 - δ) ≤ P (eventInnerContainment Dproc D) := by
  rfl

end EventsAndAssumptions

end Papers.arxiv_2606_03383
