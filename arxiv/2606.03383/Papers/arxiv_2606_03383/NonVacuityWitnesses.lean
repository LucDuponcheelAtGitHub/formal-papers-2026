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


public import Papers.arxiv_2606_03383.Acceleration
public import Papers.arxiv_2606_03383.GelbrichLQG
public import PaperLib.Geometry.Convex.SupportFunction
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Joint Non-Degenerate Multidimensional Stochastic Non-Vacuity Witnesses

Non-degenerate multidimensional stochastic joint non-vacuity witnesses for the headline convergence
theorems and the Gelbrich-ball convergence theorem of Kaiser–Sutter (`arXiv:2606.03383v2`) under
standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2606_03383

open MeasureTheory ProbabilityTheory Set TopologicalSpace Filter
open scoped Topology ENNReal NNReal RealInnerProductSpace

/-! ### Joint Non-Degenerate Multidimensional Stochastic Non-Vacuity Witnesses -/
section NonVacuityHelpers

/-- Fair-coin probability measure $\frac{1}{2}(\delta_{\mathrm{false}} + \delta_{\mathrm{true}})$
on `Bool`. -/
def fairCoin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

/-- `fairCoin` is a probability measure. -/
theorem isProbabilityMeasure_fairCoin : IsProbabilityMeasure fairCoin := ⟨by
  simp only [fairCoin, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, one_div]
  rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩

private lemma fairCoin_ge_one {S : Set Bool} (h : ∀ ω, ω ∈ S) :
    ENNReal.ofReal (1 - 0) ≤ fairCoin S := by
  have := isProbabilityMeasure_fairCoin
  rw [sub_zero, ENNReal.ofReal_one,
    show S = Set.univ by ext ω; exact ⟨fun _ ↦ trivial, fun _ ↦ h ω⟩, measure_univ]

/-- Squared Euclidean norm objective $f(x) = \|x\|^2$ on $\mathbb{R}^2$. -/
def sqNorm2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖x‖ ^ 2

/-- Gradient $\nabla f(x) = 2x$ of `sqNorm2`. -/
def sqNorm2Grad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • x

/-- `sqNorm2` is $C^1$ convex on all of $\mathbb{R}^2$ with gradient `sqNorm2Grad`. -/
theorem isC1ConvexOn_sqNorm2 : IsC1ConvexOn Set.univ sqNorm2 sqNorm2Grad := by
  refine isC1ConvexOn_of_hasFDerivAt isClosed_univ (fun x _ ↦ ?_)
    ((by unfold sqNorm2Grad; fun_prop : Continuous sqNorm2Grad).continuousOn)
    (fun x _ y _ t ht0 ht1 _ ↦ ?_)
  · have hd := (hasFDerivAt_id x).inner (𝕜 := ℝ) (hasFDerivAt_id x)
    have heq : (fun t : EuclideanSpace ℝ (Fin 2) ↦ ⟪id t, id t⟫) = sqNorm2 := by
      ext z; simp [sqNorm2]
    rw [heq] at hd
    refine hd.congr_fderiv ?_
    ext h; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, sqNorm2Grad,
      real_inner_smul_left, id_eq, real_inner_comm x h]; ring
  · have hexp : ‖(1 - t) • x + t • y‖ ^ 2 + t * (1 - t) * ‖x - y‖ ^ 2 =
        (1 - t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm y x]; ring
    dsimp only [sqNorm2]; nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1), sq_nonneg ‖x - y‖]

private lemma isStronglyConvexFunOn_sqNorm2 :
    IsStronglyConvexFunOn 2 Set.univ sqNorm2 sqNorm2Grad := by
  rw [isStronglyConvexFunOn_iff]
  refine ⟨two_pos, fun x _ y _ ↦ ?_⟩
  have h := norm_sub_sq_real x y
  dsimp only [sqNorm2, sqNorm2Grad]
  rw [inner_sub_left, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm y x]
  linarith [real_inner_comm x y]

private lemma unifCurvConst_sqNorm2_lt_top (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    unifCurvConst sqNorm2 sqNorm2Grad K < ⊤ :=
  (unifCurvConst_le_diam_sq_mul_lipschitz isC1ConvexOn_sqNorm2 (Set.subset_univ _)
    zero_le_two fun x _ y _ ↦ by
      change ‖(2 : ℝ) • x - (2 : ℝ) • y‖ ≤ 2 * ‖x - y‖
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg zero_le_two]).trans_lt (EReal.coe_lt_top _)

private lemma isStronglyConvexSet_closedBall_one :
    IsStronglyConvexSet 1 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rw [isStronglyConvexSet_iff]
  refine ⟨zero_lt_one, fun x hx y hy l hl z hz ↦ ?_⟩
  simp only [Metric.mem_closedBall, dist_zero_right] at hx hy ⊢
  set u := l * (1 - l) * ‖x - y‖ ^ 2
  have hu_nn : 0 ≤ u := by
    have := hl.1; have : 0 ≤ 1 - l := sub_nonneg.mpr hl.2; positivity
  have hpar : ‖l • x + (1 - l) • y‖ ^ 2 + u = l * ‖x‖ ^ 2 + (1 - l) * ‖y‖ ^ 2 := by
    dsimp only [u]
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm y x]; ring
  have h1 : ‖l • x + (1 - l) • y‖ ^ 2 ≤ 1 - u := by
    have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    have hy2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
    nlinarith [hl.1, sub_nonneg.mpr hl.2]
  have hu_le : u ≤ 1 := by nlinarith [sq_nonneg ‖l • x + (1 - l) • y‖]
  have hnorm_le : ‖l • x + (1 - l) • y‖ ≤ 1 - u / 2 := by
    have hsq : ‖l • x + (1 - l) • y‖ ^ 2 ≤ (1 - u / 2) ^ 2 := by nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp hsq
  calc ‖l • x + (1 - l) • y + (l * (1 - l) * (1 / 2) * ‖x - y‖ ^ 2) • z‖
      ≤ ‖l • x + (1 - l) • y‖ + ‖(u / 2) • z‖ := by
        simpa only [show l * (1 - l) * (1 / 2) * ‖x - y‖ ^ 2 = u / 2 by dsimp only [u]; ring]
          using norm_add_le _ _
    _ = ‖l • x + (1 - l) • y‖ + u / 2 := by
        rw [norm_smul, hz, mul_one, Real.norm_of_nonneg (by linarith)]
    _ ≤ 1 := by linarith

private lemma dist_closedBall_zero_le {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    dist (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) _ hr₁)
      (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) _ hr₂) ≤ |r₁ - r₂| := by
  rw [← hausdorffDist_convexBody_eq_dist, ConvexBody.coe_closedBall, ConvexBody.coe_closedBall]
  have hinf : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) a,
        Metric.infDist x (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) b) ≤ |a - b| :=
    fun {a b} ha hb x hx ↦ by
      simp only [Metric.mem_closedBall, dist_zero_right] at hx
      rcases le_or_gt ‖x‖ b with hle | hgt
      · rw [Metric.infDist_zero_of_mem
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hle)]
        exact abs_nonneg _
      · have hpos : 0 < ‖x‖ := hb.trans_lt hgt
        let y : EuclideanSpace ℝ (Fin 2) := (b / ‖x‖) • x
        have hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) b := by
          simp only [Metric.mem_closedBall, dist_zero_right, y, norm_smul,
            Real.norm_of_nonneg (div_nonneg hb hpos.le), div_mul_cancel₀ _ hpos.ne', le_rfl]
        refine (Metric.infDist_le_dist_of_mem hy).trans ?_
        rw [dist_eq_norm,
          show x - y = (1 - b / ‖x‖) • x by dsimp only [y]; rw [sub_smul, one_smul],
          norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hpos).mpr hgt.le)),
          sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
        exact (show ‖x‖ - b ≤ a - b by linarith).trans (le_abs_self _)
  exact Metric.hausdorffDist_le_of_infDist (abs_nonneg _)
    (fun x hx ↦ hinf hr₁ hr₂ x hx)
    (fun y hy ↦ by rw [abs_sub_comm]; exact hinf hr₂ hr₁ y hy)

/-- Nonnegative scalar rescaling of a `C1Convex` objective on a convex body in $\mathbb{R}^2$. -/
def scaleC1Convex {E : ConvexBody (EuclideanSpace ℝ (Fin 2))} (c : ℝ) (hc : 0 ≤ c)
    (g : C1Convex E) : C1Convex E where
  val := c • g.val
  grad := c • g.grad
  convex_val x y t ht0 ht1 := by
    change c * g.val (segPoint E x y t) ≤ (1 - t) * (c * g.val x) + t * (c * g.val y)
    have := mul_le_mul_of_nonneg_left (g.convex_val x y t ht0 ht1) hc; linarith
  ftc_segment x y := by
    change c * g.val y - c * g.val x =
      ∫ t in (0 : ℝ)..1, ⟪y.val - x.val, c • g.grad (segPoint E x y t)⟫
    rw [← mul_sub, g.ftc_segment x y, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ (real_inner_smul_right _ _ _).symm

private lemma gradDist_scaleC1Convex {E : ConvexBody (EuclideanSpace ℝ (Fin 2))} (c : ℝ)
    (hc : 0 ≤ c) (g : C1Convex E) :
    gradDist (scaleC1Convex c hc g) g = |c - 1| * ‖g.grad‖ := by
  rw [gradDist_def]
  have hsub : (scaleC1Convex c hc g).grad - g.grad = (c - 1) • g.grad := by
    ext x; simp [scaleC1Convex, sub_smul]
  rw [hsub, norm_smul, Real.norm_eq_abs]

private lemma dist_scaleC1Convex {E : ConvexBody (EuclideanSpace ℝ (Fin 2))} (c : ℝ)
    (hc : 0 ≤ c) (g : C1Convex E) :
    dist (scaleC1Convex c hc g) g = |c - 1| * (‖g.val‖ + ‖g.grad‖) := by
  change ‖(scaleC1Convex c hc g).val - g.val‖ + ‖(scaleC1Convex c hc g).grad - g.grad‖ = _
  have hv : (scaleC1Convex c hc g).val - g.val = (c - 1) • g.val := by
    ext x; simp [scaleC1Convex]; ring
  have hg : (scaleC1Convex c hc g).grad - g.grad = (c - 1) • g.grad := by
    ext x; simp [scaleC1Convex, sub_smul]
  rw [hv, hg, norm_smul, norm_smul, Real.norm_eq_abs]; ring

end NonVacuityHelpers

/-- Joint non-vacuity witness for `asymptoticConvergence`, `convergenceRate`,
`outerAcceleratedConvergence`, and `advancedConvergence` on a non-Dirac fair-coin probability
space `(Bool, fairCoin)`, multidimensional Hilbert space $H = \mathbb{R}^2$, true domain
$D = \overline{B}(0, 1)$, quadratic objective $f(x) = \|x\|^2$, and genuinely random,
time-varying domain and objective approximation processes. -/
theorem nonvacuous_main_convergence_theorems :
    let P : Measure Bool := fairCoin
    let D : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
      ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one
    let Eout : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
      ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) _ (by norm_num : (0 : ℝ) ≤ 2)
    let rIn (n : ℕ) (ω : Bool) : ℝ := 1 - (if ω then (1 : ℝ) else 2) / (4 * ((n : ℝ) + 2))
    let hrIn : ∀ n ω, 0 ≤ rIn n ω := fun n ω ↦ by
      dsimp only [rIn]; split_ifs <;>
        have : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      · rw [sub_nonneg, div_le_one (by positivity)]; linarith
      · rw [sub_nonneg, div_le_one (by positivity)]; linarith
    let DprocIn : ℕ → Bool → ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
      fun n ω ↦ ConvexBody.closedBall 0 _ (hrIn n ω)
    let rOut (n : ℕ) (ω : Bool) : ℝ := 1 + (if ω then (1 : ℝ) else 2) / (4 * ((n : ℝ) + 2))
    let hrOut : ∀ n ω, 0 ≤ rOut n ω := fun n ω ↦ by dsimp only [rOut]; split_ifs <;> positivity
    let DprocOut : ℕ → Bool → ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
      fun n ω ↦ ConvexBody.closedBall 0 _ (hrOut n ω)
    let fD : C1Convex D := isC1ConvexOn_sqNorm2.restrictToConvexBody (Set.subset_univ _)
    let Fproc : ℕ → Bool → C1Convex D := fun n ω ↦ scaleC1Convex (rOut n ω) (hrOut n ω) fD
    let X0 : Bool → EuclideanSpace ℝ (Fin 2) :=
      fun ω ↦ WithLp.toLp 2 ![if ω then (1 / 2 : ℝ) else -(1 / 2 : ℝ), 0]
    let N0out := eventN0 DprocOut D (fun _ ↦ Eout) Set.univ X0
    let L := lipschitzBound sqNorm2Grad D
    let d := Metric.diam (D : Set (EuclideanSpace ℝ (Fin 2)))
    let err (X : ℕ → Bool → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (ω : Bool) : ℝ :=
      sqNorm2 (X n ω) - optVal sqNorm2 D
    ∃ (runS : StochasticFWRun DprocIn D Fproc X0)
      (runKIn : KnownObjFWRun DprocIn D (fun _ ↦ D) Set.univ sqNorm2Grad X0)
      (runKOut : KnownObjFWRun DprocOut D (fun _ ↦ Eout) Set.univ sqNorm2Grad X0),
      DprocIn 1 false ≠ DprocIn 1 true ∧ DprocIn 1 true ≠ DprocIn 2 true ∧
      DprocOut 1 false ≠ DprocOut 1 true ∧
      Fproc 1 false ≠ Fproc 1 true ∧ Fproc 1 true ≠ Fproc 2 true ∧
      (ENNReal.ofReal (1 - (0 + 0 + 0)) ≤ P {ω |
        ((-0 * L : ℝ) : EReal) ≤
          Filter.liminf (fun n ↦ ((err runS.Xproc n ω : ℝ) : EReal)) atTop ∧
        Filter.liminf (fun n ↦ ((err runS.Xproc n ω : ℝ) : EReal)) atTop ≤
          Filter.limsup (fun n ↦ ((err runS.Xproc n ω : ℝ) : EReal)) atTop ∧
        Filter.limsup (fun n ↦ ((err runS.Xproc n ω : ℝ) : EReal)) atTop ≤
          ((0 * L + 2 * 0 * d : ℝ) : EReal)}) ∧
      (∃ A ≥ 0, ∃ B ≥ 0, ENNReal.ofReal (1 - (0 + 0 + 0)) ≤ P {ω | ∀ n : ℕ, 1 ≤ n →
        -A * (fwStepSize n) ^ (1 : ℝ) - 0 * L ≤ err runS.Xproc n ω ∧
        err runS.Xproc n ω ≤ B * (fwStepSize n) ^ min (1 : ℝ) 1 + 0 * L + 2 * 0 * d}) ∧
      (∃ A : Bool → ℝ, (∀ ω, 0 ≤ A ω) ∧ ENNReal.ofReal (1 - (0 + 0 + 0)) ≤ P {ω | ∀ n, 1 ≤ n →
        -A ω * (fwStepSize n) ^ (1 : ℝ) -
            0 * randLipschitzBound sqNorm2Grad (fun _ ↦ Eout) N0out ω ≤ err runKOut.Xproc n ω ∧
        err runKOut.Xproc n ω ≤
          (randCurvConst sqNorm2 sqNorm2Grad (fun _ ↦ Eout) N0out ω).toReal * fwStepSize n}) ∧
      (∃ N : ℕ, 1 ≤ N ∧ ∃ B ≥ 0,
        ENNReal.ofReal (1 - (0 + 0 + (P (eventGradZero sqNorm2Grad runKIn.Xproc)).toReal)) ≤
          P {ω | ∀ n, N ≤ n → 0 ≤ err runKIn.Xproc n ω ∧
            err runKIn.Xproc n ω ≤
              B * (fwStepSize (n - 1)) ^ (2 * (1 : ℝ)) + (3 / 2) * 0 * L}) := by
  intro P D Eout rIn hrIn DprocIn rOut hrOut DprocOut fD Fproc X0 N0out L d err
  let _ : MeasurableSpace (ConvexBody (EuclideanSpace ℝ (Fin 2))) := borel _
  have : BorelSpace (ConvexBody (EuclideanSpace ℝ (Fin 2))) := ⟨rfl⟩
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_fairCoin
  have hPcomp : P.IsComplete := ⟨fun _ _ ↦ MeasurableSet.of_discrete⟩
  let runS : StochasticFWRun DprocIn D Fproc X0 :=
    mkStochasticFWRun (fun _ ↦ measurable_of_countable _) (fun _ ↦ measurable_of_countable _)
      (measurable_of_countable _)
  let runKIn : KnownObjFWRun DprocIn D (fun _ ↦ D) Set.univ sqNorm2Grad X0 :=
    mkKnownObjFWRun P (fun _ ↦ measurable_of_countable _) (measurable_of_countable _) isClosed_univ
      isC1ConvexOn_sqNorm2.continuousOn_grad (measurable_of_countable _)
  let runKOut : KnownObjFWRun DprocOut D (fun _ ↦ Eout) Set.univ sqNorm2Grad X0 :=
    mkKnownObjFWRun P (fun _ ↦ measurable_of_countable _) (measurable_of_countable _) isClosed_univ
      isC1ConvexOn_sqNorm2.continuousOn_grad (measurable_of_countable _)
  have hrIn_le : ∀ n ω, rIn n ω ≤ 1 := fun n ω ↦ by
    dsimp only [rIn]; split_ifs <;> linarith [show (0 : ℝ) ≤ 1 / (4 * ((n : ℝ) + 2)) by positivity,
      show (0 : ℝ) ≤ 2 / (4 * ((n : ℝ) + 2)) by positivity]
  have hrOut_ge : ∀ n ω, 1 ≤ rOut n ω := fun n ω ↦ by
    dsimp only [rOut]; split_ifs <;> linarith [show (0 : ℝ) ≤ 1 / (4 * ((n : ℝ) + 2)) by positivity,
      show (0 : ℝ) ≤ 2 / (4 * ((n : ℝ) + 2)) by positivity]
  have hrOut_le : ∀ n ω, rOut n ω ≤ 2 := fun n ω ↦ by
    dsimp only [rOut]
    have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    split_ifs
    · have : (1 : ℝ) / (4 * ((n : ℝ) + 2)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith
    · have : (2 : ℝ) / (4 * ((n : ℝ) + 2)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith
  have hX0_mem_D : ∀ ω, X0 ω ∈ (D : Set (EuclideanSpace ℝ (Fin 2))) := fun ω ↦ by
    simp only [D, ConvexBody.coe_closedBall, Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖X0 ω‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_two, X0,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      cases ω <;> norm_num
    nlinarith [norm_nonneg (X0 ω)]
  have hX0_ae_D : ∀ᵐ ω ∂P, X0 ω ∈ (D : Set (EuclideanSpace ℝ (Fin 2))) :=
    Filter.Eventually.of_forall hX0_mem_D
  have hD_sub_Eout :
      (D : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (Eout : Set (EuclideanSpace ℝ (Fin 2))) := by
    simp only [D, Eout, ConvexBody.coe_closedBall]
    exact Metric.closedBall_subset_closedBall (by norm_num)
  have hX0_ae_Eout : ∀ᵐ ω ∂P, X0 ω ∈ (Eout : Set (EuclideanSpace ℝ (Fin 2))) :=
    Filter.Eventually.of_forall fun ω ↦ hD_sub_Eout (hX0_mem_D ω)
  have hDRateIn : AssumpDomainRate P DprocIn D 0 1 0 1 := by
    refine assumpDomainRate_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_lt_one, le_rfl⟩, le_rfl,
      zero_lt_one, fairCoin_ge_one fun ω ↦ mem_eventDomainRate_iff.mpr fun n _ ↦ ?_⟩
    rw [Real.rpow_one, one_mul, add_zero]
    refine (dist_closedBall_zero_le (hrIn (n + 1) ω) zero_le_one).trans ?_
    rw [show rIn (n + 1) ω - 1 = -((if ω then (1 : ℝ) else 2) / (4 * (((n + 1 : ℕ) : ℝ) + 2))) by
      dsimp only [rIn]; ring, abs_neg, abs_of_nonneg (by split_ifs <;> positivity), fwStepSize_eq]
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hpos1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 2 := by positivity
    split_ifs <;> rw [div_le_div_iff₀ (by positivity) hpos] <;> push_cast <;> linarith
  have hDRateOut : AssumpDomainRate P DprocOut D 0 1 0 1 := by
    refine assumpDomainRate_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_lt_one, le_rfl⟩, le_rfl,
      zero_lt_one, fairCoin_ge_one fun ω ↦ mem_eventDomainRate_iff.mpr fun n _ ↦ ?_⟩
    rw [Real.rpow_one, one_mul, add_zero]
    refine (dist_closedBall_zero_le (hrOut (n + 1) ω) zero_le_one).trans ?_
    rw [show rOut (n + 1) ω - 1 = (if ω then (1 : ℝ) else 2) / (4 * (((n + 1 : ℕ) : ℝ) + 2)) by
      dsimp only [rOut]; ring, abs_of_nonneg (by split_ifs <;> positivity), fwStepSize_eq]
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hpos1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 2 := by positivity
    split_ifs <;> rw [div_le_div_iff₀ (by positivity) hpos] <;> push_cast <;> linarith
  have hExtIn : AssumpUnifDomainExt P DprocIn D D Set.univ 0 :=
    assumpUnifDomainExt_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, subset_rfl, Set.subset_univ _,
      fairCoin_ge_one fun ω ↦ mem_eventNPlus_iff.mpr fun n ↦ by
        simp only [DprocIn, D, ConvexBody.coe_closedBall]
        exact Metric.closedBall_subset_closedBall (hrIn_le (n + 1) ω)⟩
  have hInnerIn : AssumpInnerDomain P DprocIn D 0 :=
    assumpInnerDomain_iff.mpr ⟨⟨le_rfl, zero_le_one⟩,
      fairCoin_ge_one fun ω ↦ mem_eventInnerContainment_iff.mpr fun n ↦ by
        simp only [DprocIn, D, ConvexBody.coe_closedBall]
        exact Metric.closedBall_subset_closedBall (hrIn_le (n + 1) ω)⟩
  have hOuterOut : AssumpOuterDomain P DprocOut D 0 :=
    assumpOuterDomain_iff.mpr ⟨⟨le_rfl, zero_le_one⟩,
      fairCoin_ge_one fun ω ↦ mem_eventOuterContainment_iff.mpr fun n ↦ by
        simp only [DprocOut, D, ConvexBody.coe_closedBall]
        exact Metric.closedBall_subset_closedBall (hrOut_ge (n + 1) ω)⟩
  have hN0PlusOut : ENNReal.ofReal (1 - 0) ≤ P (eventN0Plus DprocOut D (fun _ ↦ Eout) Set.univ) :=
    fairCoin_ge_one fun ω ↦ mem_eventN0Plus_iff.mpr ⟨fun n ↦ by
      simp only [DprocOut, Eout, ConvexBody.coe_closedBall]
      exact Metric.closedBall_subset_closedBall (hrOut_le (n + 1) ω),
      hD_sub_Eout, Set.subset_univ _⟩
  have hgrad_le_2 : ‖fD.grad‖ ≤ 2 := by
    refine (ContinuousMap.norm_le fD.grad (by norm_num)).mpr fun x ↦ ?_
    have hx : ‖x.val‖ ≤ 1 := by
      simpa [D, ConvexBody.coe_closedBall, Metric.mem_closedBall, dist_zero_right] using x.mem
    dsimp only [fD]
    rw [IsC1ConvexOn.restrictToConvexBody_grad]
    change ‖(2 : ℝ) • x.val‖ ≤ 2
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]; linarith
  have hFRate : AssumpGradRate P Fproc fD 0 1 0 1 := by
    refine assumpGradRate_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_lt_one, le_rfl⟩, le_rfl,
      zero_lt_one, fairCoin_ge_one fun ω ↦ mem_eventGradRate_iff.mpr fun n _ ↦ ?_⟩
    rw [Real.rpow_one, one_mul, add_zero, gradDist_scaleC1Convex]
    rw [show rOut (n + 1) ω - 1 = (if ω then (1 : ℝ) else 2) / (4 * (((n + 1 : ℕ) : ℝ) + 2)) by
      dsimp only [rOut]; ring, abs_of_nonneg (by split_ifs <;> positivity), fwStepSize_eq]
    calc _ ≤ ((if ω then (1 : ℝ) else 2) / (4 * (((n + 1 : ℕ) : ℝ) + 2))) * 2 :=
          mul_le_mul_of_nonneg_left hgrad_le_2 (by split_ifs <;> positivity)
      _ ≤ 2 / ((n : ℝ) + 2) := by
          have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hpos1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 2 := by positivity
          split_ifs <;> rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hpos] <;>
            push_cast <;> linarith
  have hFuncConv : AssumpFuncConv P Fproc fD 0 0 := by
    refine assumpFuncConv_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, le_rfl, fairCoin_ge_one fun ω ↦ ?_⟩
    refine (Tendsto.limsup_eq (ENNReal.tendsto_ofReal ?_)).le
    have hdist : ∀ n : ℕ, dist (Fproc (n + 1) ω) fD =
        ((if ω then (1 : ℝ) else 2) / (4 * (((n + 1 : ℕ) : ℝ) + 2))) * (‖fD.val‖ + ‖fD.grad‖) :=
      fun n ↦ by
        rw [dist_scaleC1Convex, show rOut (n + 1) ω - 1 =
          (if ω then (1 : ℝ) else 2) / (4 * (((n + 1 : ℕ) : ℝ) + 2)) by dsimp only [rOut]; ring,
          abs_of_nonneg (by split_ifs <;> positivity)]
    simp_rw [hdist]
    have hden : Tendsto (fun n : ℕ ↦ 4 * (((n + 1 : ℕ) : ℝ) + 2)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num)
        ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_add tendsto_const_nhds)
    simpa only [zero_mul] using
      (tendsto_const_nhds.div_atTop hden).mul (tendsto_const_nhds (x := ‖fD.val‖ + ‖fD.grad‖))
  have hopt : sqNorm2 (0 : EuclideanSpace ℝ (Fin 2)) = optVal sqNorm2 D := by
    have hc := isC1ConvexOn_sqNorm2.continuousOn_val.mono
      (Set.subset_univ (D : Set (EuclideanSpace ℝ (Fin 2))))
    refine le_antisymm ?_ (optVal_le_of_mem hc (by simp [D]))
    obtain ⟨x, _, hox, _⟩ := exists_minimizer_optVal hc
    rw [← hox]; simp only [sqNorm2, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
  have hball_sub_D : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
      (D : Set (EuclideanSpace ℝ (Fin 2))) := by
    simp only [D, ConvexBody.coe_closedBall]; exact Metric.ball_subset_closedBall
  have h0_rint : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      intrinsicInterior ℝ (D : Set (EuclideanSpace ℝ (Fin 2))) :=
    interior_subset_intrinsicInterior
      (interior_maximal hball_sub_D Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one))
  have h0_dist : 0 < Metric.infDist (0 : EuclideanSpace ℝ (Fin 2))
      (intrinsicFrontier ℝ (D : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have he0_norm : ‖(WithLp.toLp 2 ![1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
    have he0_mem : (WithLp.toLp 2 ![1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) ∈
        (D : Set (EuclideanSpace ℝ (Fin 2))) := by
      simp [D, ConvexBody.coe_closedBall, Metric.mem_closedBall, dist_zero_right, he0_norm]
    have he0_fr : (WithLp.toLp 2 ![1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) ∈
        intrinsicFrontier ℝ (D : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [← closure_sdiff_intrinsicInterior, D.isCompact.isClosed.closure_eq]
      refine ⟨he0_mem, fun hint ↦ ?_⟩
      obtain ⟨y, hy, hy_eq⟩ := mem_intrinsicInterior.mp hint
      obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
      have h0_span : (0 : EuclideanSpace ℝ (Fin 2)) ∈ affineSpan ℝ (D : Set _) :=
        subset_affineSpan ℝ _ (by simp [D])
      have he0_span : (WithLp.toLp 2 ![1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) ∈
          affineSpan ℝ (D : Set _) := subset_affineSpan ℝ _ he0_mem
      let pt : EuclideanSpace ℝ (Fin 2) := (1 + r / 2) • WithLp.toLp 2 ![1, (0 : ℝ)]
      have hpt_span : pt ∈ affineSpan ℝ (D : Set _) := by
        simpa [pt, AffineMap.lineMap_apply_module] using
          AffineMap.lineMap_mem (1 + r / 2 : ℝ) h0_span he0_span
      have hpt_ball : (⟨pt, hpt_span⟩ : affineSpan ℝ (D : Set _)) ∈ Metric.ball y r := by
        rw [Metric.mem_ball, Subtype.dist_eq, hy_eq, dist_eq_norm,
          show pt - WithLp.toLp 2 ![1, (0 : ℝ)] =
            (r / 2) • (WithLp.toLp 2 ![1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) by
            dsimp only [pt]; rw [add_smul, one_smul, add_sub_cancel_left],
          norm_smul, he0_norm, mul_one, Real.norm_of_nonneg (by positivity)]; linarith
      have hmemD : pt ∈ (D : Set (EuclideanSpace ℝ (Fin 2))) :=
        (interior_subset (hbr hpt_ball) :
          (⟨pt, hpt_span⟩ : affineSpan ℝ (D : Set _)) ∈ Subtype.val ⁻¹' (D : Set _))
      simp only [D, ConvexBody.coe_closedBall, Metric.mem_closedBall, dist_zero_right, pt,
        norm_smul, he0_norm, mul_one, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + r / 2)] at hmemD
      linarith
    refine lt_of_lt_of_le zero_lt_one ((Metric.le_infDist ⟨_, he0_fr⟩).mpr fun y hy ↦ ?_)
    have hy_not_ball : y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun hb ↦
      (intrinsicFrontier_subset_frontier hy).2
        (interior_maximal hball_sub_D Metric.isOpen_ball hb)
    simpa [Metric.mem_ball, dist_zero_left] using hy_not_ball
  have hCurvIn := unifCurvConst_sqNorm2_lt_top D
  have hCurvOut := unifCurvConst_sqNorm2_lt_top Eout
  have hne_ball : ∀ {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁) (h2 : 0 ≤ r₂), r₁ ≠ r₂ →
      ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) _ h1 ≠
        ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) _ h2 :=
    fun {r₁ r₂} h1 h2 hne heq ↦ hne <| by
      have hset : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁ =
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₂ := by
        simpa [ConvexBody.coe_closedBall] using
          congr_arg (SetLike.coe : ConvexBody (EuclideanSpace ℝ (Fin 2)) → Set _) heq
      have h12 : r₁ ≤ r₂ := by
        have hm : (WithLp.toLp 2 ![r₁, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) ∈
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁ := by
          rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
          simp [Fin.sum_univ_two, Real.sqrt_sq h1]
        rw [hset, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq] at hm
        simpa [Fin.sum_univ_two, Real.sqrt_sq h1] using hm
      have h21 : r₂ ≤ r₁ := by
        have hm : (WithLp.toLp 2 ![r₂, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) ∈
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₂ := by
          rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
          simp [Fin.sum_univ_two, Real.sqrt_sq h2]
        rw [← hset, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq] at hm
        simpa [Fin.sum_univ_two, Real.sqrt_sq h2] using hm
      exact le_antisymm h12 h21
  have hne_F : ∀ {c₁ c₂ : ℝ} (h1 : 0 ≤ c₁) (h2 : 0 ≤ c₂), c₁ ≠ c₂ →
      scaleC1Convex c₁ h1 fD ≠ scaleC1Convex c₂ h2 fD := fun {c₁ c₂} h1 h2 hne heq ↦ hne <| by
    have hpt : (WithLp.toLp 2 ![1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) ∈ D := by
      have hnorm1 : ‖(WithLp.toLp 2 ![1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
      exact SetLike.mem_coe.mp (by
        simp [D, ConvexBody.coe_closedBall, Metric.mem_closedBall, dist_zero_right, hnorm1])
    have hval := congr_arg
      (fun g : C1Convex D ↦ g.val ⟨WithLp.toLp 2 ![1, (0 : ℝ)], hpt⟩) heq
    have hsq1 : sqNorm2 (WithLp.toLp 2 ![1, (0 : ℝ)]) = 1 := by
      simp [sqNorm2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simpa [scaleC1Convex, fD, hsq1] using hval
  obtain ⟨A3, hA3_nn, _, h3⟩ := outerAcceleratedConvergence runKOut isC1ConvexOn_sqNorm2
    (fun _ ↦ measurable_of_countable _) hN0PlusOut hX0_ae_Eout hOuterOut hDRateOut
    (fun ω ↦ by
      rwa [randCurvConst_of_mem (show ω ∈ N0out from
        mem_eventN0_iff.mpr ⟨fun n ↦ by
          simp only [DprocOut, Eout, ConvexBody.coe_closedBall]
          exact Metric.closedBall_subset_closedBall (hrOut_le (n + 1) ω),
          hD_sub_Eout, Set.subset_univ _, hD_sub_Eout (hX0_mem_D ω)⟩)])
  have hD_sc : IsStronglyConvexSet 1 (D : Set (EuclideanSpace ℝ (Fin 2))) := by
    simpa [D, ConvexBody.coe_closedBall] using isStronglyConvexSet_closedBall_one
  have hsc_D : IsStronglyConvexFunOn 2 (D : Set (EuclideanSpace ℝ (Fin 2))) sqNorm2 sqNorm2Grad :=
    isStronglyConvexFunOn_iff.mpr ⟨two_pos, fun x _ y _ ↦
      (isStronglyConvexFunOn_iff.mp isStronglyConvexFunOn_sqNorm2).2 x (Set.mem_univ _)
        y (Set.mem_univ _)⟩
  refine ⟨runS, runKIn, runKOut,
    hne_ball _ _ (by dsimp only [rIn]; norm_num),
    hne_ball _ _ (by dsimp only [rIn]; norm_num),
    hne_ball _ _ (by dsimp only [rOut]; norm_num),
    hne_F _ _ (by dsimp only [rOut]; norm_num),
    hne_F _ _ (by dsimp only [rOut]; norm_num),
    asymptoticConvergence isC1ConvexOn_sqNorm2 (fun _ ↦ measurable_of_countable _)
      (fun _ ↦ measurable_of_countable _) (assumpHausdorffConv_of_assumpDomainRate hDRateIn)
      hExtIn hFuncConv hX0_ae_D runS,
    convergenceRate isC1ConvexOn_sqNorm2 (fun _ ↦ measurable_of_countable _)
      (fun _ ↦ measurable_of_countable _) hDRateIn hExtIn hFRate hCurvIn hX0_ae_D runS,
    ⟨A3, hA3_nn, h3⟩,
    advancedConvergence isC1ConvexOn_sqNorm2 (Set.subset_univ _) hsc_D
      hD_sc (by simp [D]) hopt h0_rint (by simpa using h0_dist)
      (fun _ ↦ measurable_of_countable _) hDRateIn hInnerIn hCurvIn hX0_ae_D runKIn⟩

/-- Joint non-vacuity witness for `convergenceOfGelbrichBalls` and
`assumpHausdorffConv_gelbrichDomainProc` on the non-Dirac fair-coin probability space
`(Bool, fairCoin)`, multi-block `lqgDims 2 1 1` with $Z = (I_2, I_2, I_1) \ne 0$, $\rho \equiv 1$,
and genuinely random, time-varying $\hat{Z}^{(t)}(\omega) = (1 + c(\omega)/(t + 1)) Z \to Z$. -/
theorem nonvacuous_convergenceOfGelbrichBalls :
    let P : Measure Bool := fairCoin
    let dims := lqgDims 2 1 1
    let hdims : ∀ k, 0 < dims k := fun k ↦ by
      dsimp [dims]; rw [lqgDims_apply]; split_ifs <;> norm_num
    let Z : CovSpace dims := WithLp.toLp 2 fun k ↦ symmOne (dims k)
    let hZ : ∀ k, Z k ∈ ProperCone.psdCone (Fin (dims k)) := fun k ↦ one_mem_psdCone (dims k)
    let ρ : Fin (2 * 1 + 1) → ℝ := fun _ ↦ 1
    let Zhat : ℕ → Bool → CovSpace dims :=
      fun t ω ↦ WithLp.toLp 2 fun k ↦
        (1 + (if ω then (1 : ℝ) else 2) / ((t : ℝ) + 1)) • symmOne (dims k)
    let hZhat_psd : ∀ t ω k, Zhat t ω k ∈ ProperCone.psdCone (Fin (dims k)) := fun t ω k ↦ by
      rw [ProperCone.mem_psdCone_iff]
      change ((1 + (if ω then (1 : ℝ) else 2) / ((t : ℝ) + 1)) •
        symmOne (dims k)).toMatrix.PosSemidef
      rw [map_smul, toMatrix_symmOne]
      exact (Matrix.PosSemidef.one (n := Fin (dims k)) (R := ℝ)).smul (by split_ifs <;> positivity)
    Z ≠ (0 : CovSpace dims) ∧ Zhat 1 false ≠ Zhat 1 true ∧ (∀ k, 0 < ρ k) ∧
      (∃ M ≥ 0, ENNReal.ofReal (1 - (0 : ℝ)) ≤ P {ω | Filter.limsup
        (fun t ↦ ENNReal.ofReal (dist (gelbrichDomainProc hdims hZhat_psd ρ (t + 1) ω)
          (prodGelbrichBallBody hdims hZ ρ))) atTop ≤ ENNReal.ofReal (M * Real.sqrt 0)}) ∧
      (∃ M ≥ 0, AssumpHausdorffConv P
        (gelbrichDomainProc hdims hZhat_psd ρ) (prodGelbrichBallBody hdims hZ ρ)
        0 (M * Real.sqrt 0)) := by
  intro P dims hdims Z hZ ρ Zhat hZhat_psd
  have hZ_ne : Z ≠ (0 : CovSpace dims) := fun h0 ↦ by
    simpa [Z] using congr_arg (fun W : CovSpace dims ↦
      (W 0).toMatrix ⟨0, by simp [dims]⟩ ⟨0, by simp [dims]⟩) h0
  have hZhat_ne : Zhat 1 false ≠ Zhat 1 true := fun h0 ↦ by
    have := congr_arg (fun W : CovSpace dims ↦
      (W 0).toMatrix ⟨0, by simp [dims]⟩ ⟨0, by simp [dims]⟩) h0
    simp only [Zhat, map_smul, toMatrix_symmOne, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Bool.false_eq_true, ↓reduceIte] at this
    norm_num at this
  have hconv : ENNReal.ofReal (1 - (0 : ℝ)) ≤ P {ω | Filter.limsup
      (fun t ↦ ENNReal.ofReal ‖Zhat (t + 1) ω - Z‖) atTop ≤ ENNReal.ofReal 0} :=
    fairCoin_ge_one fun ω ↦ by
      refine (Tendsto.limsup_eq (ENNReal.tendsto_ofReal ?_)).le
      have hnorm : ∀ t : ℕ, ‖Zhat (t + 1) ω - Z‖ =
          ((if ω then (1 : ℝ) else 2) / (((t + 1 : ℕ) : ℝ) + 1)) * ‖Z‖ := fun t ↦ by
        rw [show Zhat (t + 1) ω - Z =
              ((if ω then (1 : ℝ) else 2) / (((t + 1 : ℕ) : ℝ) + 1)) • Z by
            ext k; simp only [Zhat, Z, PiLp.sub_apply, PiLp.smul_apply]
            rw [add_smul, one_smul, add_sub_cancel_left],
          norm_smul, Real.norm_of_nonneg (by split_ifs <;> positivity)]
      simp_rw [hnorm]
      simpa only [zero_mul, Function.comp_def] using (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_add
          tendsto_const_nhds)).mul (tendsto_const_nhds (x := ‖Z‖))
  exact ⟨hZ_ne, hZhat_ne, fun _ ↦ zero_lt_one,
    convergenceOfGelbrichBalls hdims hZ (fun _ ↦ zero_le_one) hZhat_psd le_rfl hconv,
    assumpHausdorffConv_gelbrichDomainProc hdims hZ (fun _ ↦ zero_le_one) hZhat_psd
      ⟨le_rfl, zero_lt_one⟩ le_rfl hconv⟩

end Papers.arxiv_2606_03383
