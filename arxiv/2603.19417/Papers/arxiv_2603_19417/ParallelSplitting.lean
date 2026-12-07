module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaizhao Sun, Baihao Wu, Kun Yuan, Wotao
   Yin, "Automating Reformulation for Parallel ADMM", arXiv:2603.19417 (v1),
   https://arxiv.org/abs/2603.19417. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Papers.arxiv_2603_19417.AdmmBridge
import Papers.arxiv_2603_19417.MilpNormBounds
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Doubly Linearized FLiP-ADMM Gradients, Lipschitz Bounds, and Separable Updates

This module formalizes the doubly linearized FLiP-ADMM updates (`main.tex` lines 272, 329, 741,
925), exact nodal augmented-Lagrangian gradients, partition-level gradient Lipschitz constants
$L_{\max} + \rho \|A\|^2$ and $L_{\max} + \rho \|B\|^2$, coordinatewise separability of the
`PiLp 2` Moreau--Yosida resolvent and `TauCeti.proxGradStep`, and Beck--Teboulle sufficient
descent for both blocks of Kaizhao Sun, Baihao Wu, Kun Yuan, and Wotao Yin,
*Automating Reformulation for Parallel ADMM* (`arXiv:2603.19417v1`).

## Main declarations

- `Papers.«arxiv-2603.19417».hasGradientAt_augLagPenalty`,
  `Papers.«arxiv-2603.19417».differentiable_augLagPenalty`: gradient of linear-plus-quadratic
  augmented-Lagrangian penalty terms.
- `Papers.«arxiv-2603.19417».leftSmoothAugLag`, `Papers.«arxiv-2603.19417».rightSmoothAugLag`,
  `Papers.«arxiv-2603.19417».localLeftAugLagGrad`,
  `Papers.«arxiv-2603.19417».localRightAugLagGrad`,
  `Papers.«arxiv-2603.19417».hasGradientAt_leftSmoothAugLag`,
  `Papers.«arxiv-2603.19417».hasGradientAt_rightSmoothAugLag`,
  `Papers.«arxiv-2603.19417».lipschitzWith_gradient_leftSmoothAugLag`,
  `Papers.«arxiv-2603.19417».lipschitzWith_gradient_rightSmoothAugLag`: exact nodal gradients and
  smoothness constants $\max_{i \in L} L_i + \rho \|A\|^2$ and
  $\max_{j \in R} L_j + \rho \|B\|^2$.
- `Papers.«arxiv-2603.19417».isProper_piLp_sum`,
  `Papers.«arxiv-2603.19417».lowerSemicontinuous_piLp_sum`,
  `Papers.«arxiv-2603.19417».convex_epigraph_piLp_sum`,
  `Papers.«arxiv-2603.19417».mem_moreauYosidaResolvent_piLp_sum_iff`,
  `Papers.«arxiv-2603.19417».proxGradStep_piLp_separable`: separability of `TauCeti.proxGradStep`
  over finite `PiLp 2` products.
- `Papers.«arxiv-2603.19417».flipAdmmStep`, `Papers.«arxiv-2603.19417».flipAdmmStep_left_ofLp`,
  `Papers.«arxiv-2603.19417».flipAdmmStep_right_ofLp`,
  `Papers.«arxiv-2603.19417».flipAdmmStep_dual_ofLp`,
  `Papers.«arxiv-2603.19417».flipAdmm_left_descent`,
  `Papers.«arxiv-2603.19417».flipAdmm_right_descent`: doubly linearized FLiP-ADMM iteration,
  node/edge parallelism, and descent guarantees.

## Source correspondence

- `main.tex` FLiP-ADMM and doubly linearized ADMM (lines 272, 329, 741--743, 925):
  `leftSmoothAugLag`, `rightSmoothAugLag`, `hasGradientAt_leftSmoothAugLag`,
  `hasGradientAt_rightSmoothAugLag`, `lipschitzWith_gradient_leftSmoothAugLag`,
  `lipschitzWith_gradient_rightSmoothAugLag`, `proxGradStep_piLp_separable`,
  `flipAdmmStep`, `flipAdmmStep_left_ofLp`, `flipAdmmStep_right_ofLp`,
  `flipAdmmStep_dual_ofLp`, `flipAdmm_left_descent`, `flipAdmm_right_descent`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_19417

open scoped InnerProductSpace NNReal

/-! ### Smooth Augmented-Lagrangian Gradients -/

section SmoothAugLagGrad

variable {H₁ H₃ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [CompleteSpace H₃]

/-- Gradient of the linear-plus-quadratic penalty $x \mapsto \langle \lambda, T x + y_0 \rangle +
\frac{\rho}{2} \|T x + y_0\|^2$. -/
theorem hasGradientAt_augLagPenalty (T : H₁ →L[ℝ] H₃) (y₀ lam : H₃) (ρ : ℝ) (x : H₁) :
    HasGradientAt (fun u : H₁ ↦ ⟪lam, T u + y₀⟫_ℝ + (ρ / 2) * ‖T u + y₀‖ ^ 2)
      (T.adjoint (lam + ρ • (T x + y₀))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let φ : H₁ → H₃ := fun u ↦ T u + y₀
  have hφ : HasFDerivAt φ T x := by
    convert T.hasFDerivAt.add (hasFDerivAt_const y₀ x) using 1
    exact (add_zero T).symm
  have h1 : HasFDerivAt (fun u ↦ ⟪lam, T u + y₀⟫_ℝ) ((innerSL ℝ lam).comp T) x :=
    (InnerProductSpace.toDual ℝ H₃ lam).hasFDerivAt.comp x hφ
  have h2 : HasFDerivAt (fun u ↦ (ρ / 2) * ‖T u + y₀‖ ^ 2)
      ((ρ / 2) • (2 • (innerSL ℝ (T x + y₀)).comp T)) x :=
    hφ.norm_sq.const_mul (ρ / 2)
  have hsum := h1.add h2
  have hlin : (innerSL ℝ lam).comp T + (ρ / 2) • (2 • (innerSL ℝ (T x + y₀)).comp T) =
      innerSL ℝ (T.adjoint (lam + ρ • (T x + y₀))) := by
    ext dx
    simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      smul_apply, innerSL_apply_apply, smul_eq_mul, ContinuousLinearMap.adjoint_inner_left,
      inner_add_left, real_inner_smul_left]
    ring
  rwa [hlin] at hsum

theorem differentiable_augLagPenalty (T : H₁ →L[ℝ] H₃) (y₀ lam : H₃) (ρ : ℝ) :
    Differentiable ℝ (fun u : H₁ ↦ ⟪lam, T u + y₀⟫_ℝ + (ρ / 2) * ‖T u + y₀‖ ^ 2) :=
  fun x ↦ (hasGradientAt_augLagPenalty T y₀ lam ρ x).differentiableAt

private lemma hasFDerivAt_innerSL_of_hasGradientAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} {v x : H} (hf : HasGradientAt f v x) :
    HasFDerivAt f (innerSL ℝ v) x := by
  refine hf.hasFDerivAt.congr_fderiv ?_
  ext y
  simp

end SmoothAugLagGrad

/-! ### Left/Right Augmented-Lagrangian Gradients and Smoothness Constants -/

section FlipAdmmBlock

variable {W : Type*} {H : SimpleGraph W} [Fintype H.edgeSet] {L R : Set W}
  [Fintype L] [Fintype R]
  {X : W → Type*} {Ye : H.edgeSet → Type*}
  [∀ w, NormedAddCommGroup (X w)] [∀ w, InnerProductSpace ℝ (X w)] [∀ w, CompleteSpace (X w)]
  [∀ e, NormedAddCommGroup (Ye e)] [∀ e, InnerProductSpace ℝ (Ye e)] [∀ e, CompleteSpace (Ye e)]

/-- Smooth part of the left-partition augmented Lagrangian
$x \mapsto \sum_{i \in L} f_i(x_i) + \langle \lambda, A x + B z - b \rangle +
\frac{\rho}{2} \|A x + B z - b\|^2$. -/
noncomputable def leftSmoothAugLag (hLR : H.IsFullBipartition L R)
    (f : ∀ w, X w → ℝ) (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (b : ∀ e : H.edgeSet, Ye e) (ρ : ℝ) (z : PiLp 2 (fun j : R ↦ X j.1))
    (lam : PiLp 2 Ye) (x : PiLp 2 (fun i : L ↦ X i.1)) : ℝ :=
  piLpSeparableSum (fun i : L ↦ f i.1) x +
    ⟪lam, bipartiteLeftCLM hLR Q x + bipartiteRightCLM hLR Q z - WithLp.toLp 2 b⟫_ℝ +
    (ρ / 2) * ‖bipartiteLeftCLM hLR Q x + bipartiteRightCLM hLR Q z - WithLp.toLp 2 b‖ ^ 2

omit [∀ w, CompleteSpace (X w)] [∀ e, CompleteSpace (Ye e)] in
@[simp]
theorem leftSmoothAugLag_apply (hLR : H.IsFullBipartition L R)
    (f : ∀ w, X w → ℝ) (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (b : ∀ e : H.edgeSet, Ye e) (ρ : ℝ) (z : PiLp 2 (fun j : R ↦ X j.1))
    (lam : PiLp 2 Ye) (x : PiLp 2 (fun i : L ↦ X i.1)) :
    leftSmoothAugLag hLR f Q b ρ z lam x =
      (∑ i : L, f i.1 (x.ofLp i)) +
        ⟪lam, bipartiteLeftCLM hLR Q x + bipartiteRightCLM hLR Q z - WithLp.toLp 2 b⟫_ℝ +
        (ρ / 2) * ‖bipartiteLeftCLM hLR Q x + bipartiteRightCLM hLR Q z - WithLp.toLp 2 b‖ ^ 2 := by
  rw [leftSmoothAugLag, piLpSeparableSum_apply]

/-- Smooth part of the right-partition augmented Lagrangian
$z \mapsto \sum_{j \in R} f_j(z_j) + \langle \lambda, A x + B z - b \rangle +
\frac{\rho}{2} \|A x + B z - b\|^2$. -/
noncomputable def rightSmoothAugLag (hLR : H.IsFullBipartition L R)
    (f : ∀ w, X w → ℝ) (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (b : ∀ e : H.edgeSet, Ye e) (ρ : ℝ) (x : PiLp 2 (fun i : L ↦ X i.1))
    (lam : PiLp 2 Ye) (z : PiLp 2 (fun j : R ↦ X j.1)) : ℝ :=
  piLpSeparableSum (fun j : R ↦ f j.1) z +
    ⟪lam, bipartiteLeftCLM hLR Q x + bipartiteRightCLM hLR Q z - WithLp.toLp 2 b⟫_ℝ +
    (ρ / 2) * ‖bipartiteLeftCLM hLR Q x + bipartiteRightCLM hLR Q z - WithLp.toLp 2 b‖ ^ 2

omit [∀ w, CompleteSpace (X w)] [∀ e, CompleteSpace (Ye e)] in
@[simp]
theorem rightSmoothAugLag_apply (hLR : H.IsFullBipartition L R)
    (f : ∀ w, X w → ℝ) (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (b : ∀ e : H.edgeSet, Ye e) (ρ : ℝ) (x : PiLp 2 (fun i : L ↦ X i.1))
    (lam : PiLp 2 Ye) (z : PiLp 2 (fun j : R ↦ X j.1)) :
    rightSmoothAugLag hLR f Q b ρ x lam z =
      (∑ j : R, f j.1 (z.ofLp j)) +
        ⟪lam, bipartiteLeftCLM hLR Q x + bipartiteRightCLM hLR Q z - WithLp.toLp 2 b⟫_ℝ +
        (ρ / 2) * ‖bipartiteLeftCLM hLR Q x + bipartiteRightCLM hLR Q z - WithLp.toLp 2 b‖ ^ 2 := by
  rw [rightSmoothAugLag, piLpSeparableSum_apply]

/-- Local nodal gradient oracle for `leftSmoothAugLag` at left vertex `i : L`. -/
noncomputable def localLeftAugLagGrad (hLR : H.IsFullBipartition L R)
    (f : ∀ w, X w → ℝ) (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (b : ∀ e : H.edgeSet, Ye e) (ρ : ℝ) (z : PiLp 2 (fun j : R ↦ X j.1))
    (lam : PiLp 2 Ye) (i : L) (x_i : X i.1) : X i.1 :=
  gradient (f i.1) x_i + ∑ e ∈ incidentLeftEdges hLR i, (Q e i.1).adjoint
    (lam.ofLp e + ρ • (Q e i.1 x_i +
      Q e (rightEndpoint hLR e).1 (z.ofLp (rightEndpoint hLR e)) - b e))

omit [Fintype L] [Fintype R] in
theorem localLeftAugLagGrad_def (hLR : H.IsFullBipartition L R)
    (f : ∀ w, X w → ℝ) (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (b : ∀ e : H.edgeSet, Ye e) (ρ : ℝ) (z : PiLp 2 (fun j : R ↦ X j.1))
    (lam : PiLp 2 Ye) (i : L) (x_i : X i.1) :
    localLeftAugLagGrad hLR f Q b ρ z lam i x_i =
      gradient (f i.1) x_i + ∑ e ∈ incidentLeftEdges hLR i, (Q e i.1).adjoint
        (lam.ofLp e + ρ • (Q e i.1 x_i +
          Q e (rightEndpoint hLR e).1 (z.ofLp (rightEndpoint hLR e)) - b e)) := by
  rfl

/-- Local nodal gradient oracle for `rightSmoothAugLag` at right vertex `j : R`. -/
noncomputable def localRightAugLagGrad (hLR : H.IsFullBipartition L R)
    (f : ∀ w, X w → ℝ) (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (b : ∀ e : H.edgeSet, Ye e) (ρ : ℝ) (x : PiLp 2 (fun i : L ↦ X i.1))
    (lam : PiLp 2 Ye) (j : R) (z_j : X j.1) : X j.1 :=
  gradient (f j.1) z_j + ∑ e ∈ incidentRightEdges hLR j, (Q e j.1).adjoint
    (lam.ofLp e + ρ • (Q e (leftEndpoint hLR e).1 (x.ofLp (leftEndpoint hLR e)) +
      Q e j.1 z_j - b e))

omit [Fintype L] [Fintype R] in
theorem localRightAugLagGrad_def (hLR : H.IsFullBipartition L R)
    (f : ∀ w, X w → ℝ) (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (b : ∀ e : H.edgeSet, Ye e) (ρ : ℝ) (x : PiLp 2 (fun i : L ↦ X i.1))
    (lam : PiLp 2 Ye) (j : R) (z_j : X j.1) :
    localRightAugLagGrad hLR f Q b ρ x lam j z_j =
      gradient (f j.1) z_j + ∑ e ∈ incidentRightEdges hLR j, (Q e j.1).adjoint
        (lam.ofLp e + ρ • (Q e (leftEndpoint hLR e).1 (x.ofLp (leftEndpoint hLR e)) +
          Q e j.1 z_j - b e)) := by
  rfl

private lemma localLeftAugLagGrad_vec (hLR : H.IsFullBipartition L R)
    (f : ∀ w, X w → ℝ) (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (b : ∀ e : H.edgeSet, Ye e) (ρ : ℝ) (z : PiLp 2 (fun j : R ↦ X j.1))
    (lam : PiLp 2 Ye) (x : PiLp 2 (fun i : L ↦ X i.1)) :
    WithLp.toLp 2 (fun i : L ↦ gradient (f i.1) (x.ofLp i)) +
        (bipartiteLeftCLM hLR Q).adjoint (lam + ρ • (bipartiteLeftCLM hLR Q x +
          (bipartiteRightCLM hLR Q z - WithLp.toLp 2 b))) =
      WithLp.toLp 2 (fun i : L ↦ localLeftAugLagGrad hLR f Q b ρ z lam i (x.ofLp i)) := by
  ext i
  rw [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    bipartiteLeftCLM_adjoint_ofLp]
  dsimp only [localLeftAugLagGrad]
  congr 1
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hle : leftEndpoint hLR e = i := (mem_incidentLeftEdges_iff hLR i e).mp he
  rw [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply,
    WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_sub, Pi.sub_apply,
    bipartiteLeftCLM_ofLp_apply, bipartiteRightCLM_ofLp_apply, WithLp.ofLp_toLp, hle,
    ← add_sub_assoc]

private lemma localRightAugLagGrad_vec (hLR : H.IsFullBipartition L R)
    (f : ∀ w, X w → ℝ) (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (b : ∀ e : H.edgeSet, Ye e) (ρ : ℝ) (x : PiLp 2 (fun i : L ↦ X i.1))
    (lam : PiLp 2 Ye) (z : PiLp 2 (fun j : R ↦ X j.1)) :
    WithLp.toLp 2 (fun j : R ↦ gradient (f j.1) (z.ofLp j)) +
        (bipartiteRightCLM hLR Q).adjoint (lam + ρ • (bipartiteRightCLM hLR Q z +
          (bipartiteLeftCLM hLR Q x - WithLp.toLp 2 b))) =
      WithLp.toLp 2 (fun j : R ↦ localRightAugLagGrad hLR f Q b ρ x lam j (z.ofLp j)) := by
  ext j
  rw [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    bipartiteRightCLM_adjoint_ofLp]
  dsimp only [localRightAugLagGrad]
  congr 1
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hre : rightEndpoint hLR e = j := (mem_incidentRightEdges_iff hLR j e).mp he
  rw [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply,
    WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_sub, Pi.sub_apply,
    bipartiteRightCLM_ofLp_apply, bipartiteLeftCLM_ofLp_apply, WithLp.ofLp_toLp, hre,
    ← add_sub_assoc, add_comm (Q e j.1 (z.ofLp j))]

/-- Exact nodal gradient formula for `leftSmoothAugLag`. -/
theorem hasGradientAt_leftSmoothAugLag (hLR : H.IsFullBipartition L R)
    {f : ∀ w, X w → ℝ} (hf : ∀ w, Differentiable ℝ (f w))
    (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (b : ∀ e : H.edgeSet, Ye e) (ρ : ℝ) (z : PiLp 2 (fun j : R ↦ X j.1))
    (lam : PiLp 2 Ye) (x : PiLp 2 (fun i : L ↦ X i.1)) :
    HasGradientAt (leftSmoothAugLag hLR f Q b ρ z lam)
      (WithLp.toLp 2 (fun i : L ↦ localLeftAugLagGrad hLR f Q b ρ z lam i (x.ofLp i))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let A := bipartiteLeftCLM hLR Q
  let y₀ := bipartiteRightCLM hLR Q z - WithLp.toLp 2 b
  have h1 := hasGradientAt_iff_hasFDerivAt.mp
    (hasGradientAt_piLpSeparableSum (fun i : L ↦ hf i.1) x)
  have h2 := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_augLagPenalty A y₀ lam ρ x)
  have hsum := h1.add h2
  have hfun : (piLpSeparableSum (fun i : L ↦ f i.1) +
        fun u ↦ ⟪lam, A u + y₀⟫_ℝ + (ρ / 2) * ‖A u + y₀‖ ^ 2) =
      leftSmoothAugLag hLR f Q b ρ z lam := by
    funext u
    simp only [Pi.add_apply, leftSmoothAugLag, A, y₀]
    rw [show A u + (bipartiteRightCLM hLR Q z - WithLp.toLp 2 b) =
      A u + bipartiteRightCLM hLR Q z - WithLp.toLp 2 b by abel]
    ring
  have hlin : (InnerProductSpace.toDual ℝ (PiLp 2 (fun i : L ↦ X i.1))
          (WithLp.toLp 2 (fun i : L ↦ gradient (f i.1) (x.ofLp i))) +
        InnerProductSpace.toDual ℝ (PiLp 2 (fun i : L ↦ X i.1))
          (A.adjoint (lam + ρ • (A x + y₀)))) =
      InnerProductSpace.toDual ℝ (PiLp 2 (fun i : L ↦ X i.1))
        (WithLp.toLp 2 (fun i : L ↦ localLeftAugLagGrad hLR f Q b ρ z lam i (x.ofLp i))) := by
    rw [← map_add, localLeftAugLagGrad_vec]
  rwa [hfun, hlin] at hsum

/-- Exact nodal gradient formula for `rightSmoothAugLag`. -/
theorem hasGradientAt_rightSmoothAugLag (hLR : H.IsFullBipartition L R)
    {f : ∀ w, X w → ℝ} (hf : ∀ w, Differentiable ℝ (f w))
    (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (b : ∀ e : H.edgeSet, Ye e) (ρ : ℝ) (x : PiLp 2 (fun i : L ↦ X i.1))
    (lam : PiLp 2 Ye) (z : PiLp 2 (fun j : R ↦ X j.1)) :
    HasGradientAt (rightSmoothAugLag hLR f Q b ρ x lam)
      (WithLp.toLp 2 (fun j : R ↦ localRightAugLagGrad hLR f Q b ρ x lam j (z.ofLp j))) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let B := bipartiteRightCLM hLR Q
  let x₀ := bipartiteLeftCLM hLR Q x - WithLp.toLp 2 b
  have h1 := hasGradientAt_iff_hasFDerivAt.mp
    (hasGradientAt_piLpSeparableSum (fun j : R ↦ hf j.1) z)
  have h2 := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_augLagPenalty B x₀ lam ρ z)
  have hsum := h1.add h2
  have hfun : (piLpSeparableSum (fun j : R ↦ f j.1) +
        fun u ↦ ⟪lam, B u + x₀⟫_ℝ + (ρ / 2) * ‖B u + x₀‖ ^ 2) =
      rightSmoothAugLag hLR f Q b ρ x lam := by
    funext u
    simp only [Pi.add_apply, rightSmoothAugLag, B, x₀]
    rw [show B u + (bipartiteLeftCLM hLR Q x - WithLp.toLp 2 b) =
      bipartiteLeftCLM hLR Q x + B u - WithLp.toLp 2 b by abel]
    ring
  have hlin : (InnerProductSpace.toDual ℝ (PiLp 2 (fun j : R ↦ X j.1))
          (WithLp.toLp 2 (fun j : R ↦ gradient (f j.1) (z.ofLp j))) +
        InnerProductSpace.toDual ℝ (PiLp 2 (fun j : R ↦ X j.1))
          (B.adjoint (lam + ρ • (B z + x₀)))) =
      InnerProductSpace.toDual ℝ (PiLp 2 (fun j : R ↦ X j.1))
        (WithLp.toLp 2 (fun j : R ↦ localRightAugLagGrad hLR f Q b ρ x lam j (z.ofLp j))) := by
    rw [← map_add, localRightAugLagGrad_vec]
  rwa [hfun, hlin] at hsum

private lemma augLagPenalty_gradient_lipschitz {H₁ H₃ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [CompleteSpace H₃]
    (T : H₁ →L[ℝ] H₃) (y₀ lam : H₃) {ρ : ℝ} (hρ : 0 ≤ ρ) (u v : H₁) :
    ‖T.adjoint (lam + ρ • (T u + y₀)) - T.adjoint (lam + ρ • (T v + y₀))‖ ≤
      ρ * ‖T‖ ^ 2 * ‖u - v‖ := by
  have hdiff : T.adjoint (lam + ρ • (T u + y₀)) - T.adjoint (lam + ρ • (T v + y₀)) =
      ρ • (T.adjoint ∘L T) (u - v) := by
    rw [← map_sub, show lam + ρ • (T u + y₀) - (lam + ρ • (T v + y₀)) =
      ρ • T (u - v) by rw [map_sub]; module, map_smul]
    rfl
  rw [hdiff, norm_smul, Real.norm_of_nonneg hρ]
  calc
    ρ * ‖(T.adjoint ∘L T) (u - v)‖
      ≤ ρ * (‖T.adjoint ∘L T‖ * ‖u - v‖) :=
        mul_le_mul_of_nonneg_left ((T.adjoint ∘L T).le_opNorm _) hρ
    _ = ρ * ‖T‖ ^ 2 * ‖u - v‖ := by
        rw [ContinuousLinearMap.norm_adjoint_comp_self, sq]; ring

/-- Gradient Lipschitz constant $\max_{i \in L} L_i + \rho \|A\|^2$ for `leftSmoothAugLag`
(`main.tex` lines 741--743, 814). -/
theorem lipschitzWith_gradient_leftSmoothAugLag (hLR : H.IsFullBipartition L R)
    {f : ∀ w, X w → ℝ} (hf : ∀ w, Differentiable ℝ (f w))
    {Lf : W → ℝ≥0} (hLf : ∀ w, LipschitzWith (Lf w) (gradient (f w)))
    (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (b : ∀ e : H.edgeSet, Ye e) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (z : PiLp 2 (fun j : R ↦ X j.1)) (lam : PiLp 2 Ye) :
    LipschitzWith
      (Finset.univ.fold max 0 (fun i : L ↦ Lf i.1) + ⟨ρ, hρ⟩ * ‖bipartiteLeftCLM hLR Q‖₊ ^ 2)
      (gradient (leftSmoothAugLag hLR f Q b ρ z lam)) := by
  let A := bipartiteLeftCLM hLR Q
  let Lmax : ℝ≥0 := Finset.univ.fold max 0 (fun i : L ↦ Lf i.1)
  have hLipF := lipschitzWith_gradient_piLpSeparableSum
    (fun i : L ↦ hf i.1) (fun i : L ↦ hLf i.1)
  refine LipschitzWith.of_dist_le_mul (fun x₁ x₂ ↦ ?_)
  have hg₁ := (hasGradientAt_leftSmoothAugLag hLR hf Q b ρ z lam x₁).gradient
  have hg₂ := (hasGradientAt_leftSmoothAugLag hLR hf Q b ρ z lam x₂).gradient
  have hsum : ∀ x,
      WithLp.toLp 2 (fun i : L ↦ localLeftAugLagGrad hLR f Q b ρ z lam i (x.ofLp i)) =
        gradient (piLpSeparableSum (fun i : L ↦ f i.1)) x +
          A.adjoint (lam + ρ • (A x + (bipartiteRightCLM hLR Q z - WithLp.toLp 2 b))) := fun x ↦ by
    rw [gradient_piLpSeparableSum (fun i : L ↦ hf i.1) x, ← localLeftAugLagGrad_vec]
  rw [dist_eq_norm, dist_eq_norm, hg₁, hg₂, hsum x₁, hsum x₂]
  have htr := norm_add_le
    (gradient (piLpSeparableSum (fun i : L ↦ f i.1)) x₁ -
      gradient (piLpSeparableSum (fun i : L ↦ f i.1)) x₂)
    (A.adjoint (lam + ρ • (A x₁ + (bipartiteRightCLM hLR Q z - WithLp.toLp 2 b))) -
      A.adjoint (lam + ρ • (A x₂ + (bipartiteRightCLM hLR Q z - WithLp.toLp 2 b))))
  have h1 : ‖gradient (piLpSeparableSum (fun i : L ↦ f i.1)) x₁ -
        gradient (piLpSeparableSum (fun i : L ↦ f i.1)) x₂‖ ≤
      (Lmax : ℝ) * ‖x₁ - x₂‖ := by
    simpa [dist_eq_norm] using hLipF.dist_le_mul x₁ x₂
  have h2 := augLagPenalty_gradient_lipschitz A
    (bipartiteRightCLM hLR Q z - WithLp.toLp 2 b) lam hρ x₁ x₂
  have heq : (gradient (piLpSeparableSum (fun i : L ↦ f i.1)) x₁ +
        A.adjoint (lam + ρ • (A x₁ + (bipartiteRightCLM hLR Q z - WithLp.toLp 2 b)))) -
      (gradient (piLpSeparableSum (fun i : L ↦ f i.1)) x₂ +
        A.adjoint (lam + ρ • (A x₂ + (bipartiteRightCLM hLR Q z - WithLp.toLp 2 b)))) =
      (gradient (piLpSeparableSum (fun i : L ↦ f i.1)) x₁ -
        gradient (piLpSeparableSum (fun i : L ↦ f i.1)) x₂) +
      (A.adjoint (lam + ρ • (A x₁ + (bipartiteRightCLM hLR Q z - WithLp.toLp 2 b))) -
        A.adjoint (lam + ρ • (A x₂ + (bipartiteRightCLM hLR Q z - WithLp.toLp 2 b)))) := by
    abel
  rw [heq]
  calc
    ‖_‖ ≤ (Lmax : ℝ) * ‖x₁ - x₂‖ + ρ * ‖A‖ ^ 2 * ‖x₁ - x₂‖ := htr.trans (add_le_add h1 h2)
    _ = ((Lmax + ⟨ρ, hρ⟩ * ‖A‖₊ ^ 2 : ℝ≥0) : ℝ) * ‖x₁ - x₂‖ := by
        have hc : ((Lmax + ⟨ρ, hρ⟩ * ‖A‖₊ ^ 2 : ℝ≥0) : ℝ) = (Lmax : ℝ) + ρ * ‖A‖ ^ 2 := by
          change (Lmax : ℝ) + ρ * (‖A‖₊ : ℝ) ^ 2 = (Lmax : ℝ) + ρ * ‖A‖ ^ 2
          rw [coe_nnNorm]
        rw [hc]
        ring

/-- Gradient Lipschitz constant $\max_{j \in R} L_j + \rho \|B\|^2$ for `rightSmoothAugLag`. -/
theorem lipschitzWith_gradient_rightSmoothAugLag (hLR : H.IsFullBipartition L R)
    {f : ∀ w, X w → ℝ} (hf : ∀ w, Differentiable ℝ (f w))
    {Lf : W → ℝ≥0} (hLf : ∀ w, LipschitzWith (Lf w) (gradient (f w)))
    (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (b : ∀ e : H.edgeSet, Ye e) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (x : PiLp 2 (fun i : L ↦ X i.1)) (lam : PiLp 2 Ye) :
    LipschitzWith
      (Finset.univ.fold max 0 (fun j : R ↦ Lf j.1) + ⟨ρ, hρ⟩ * ‖bipartiteRightCLM hLR Q‖₊ ^ 2)
      (gradient (rightSmoothAugLag hLR f Q b ρ x lam)) := by
  let B := bipartiteRightCLM hLR Q
  let Lmax : ℝ≥0 := Finset.univ.fold max 0 (fun j : R ↦ Lf j.1)
  have hLipF := lipschitzWith_gradient_piLpSeparableSum
    (fun j : R ↦ hf j.1) (fun j : R ↦ hLf j.1)
  refine LipschitzWith.of_dist_le_mul (fun z₁ z₂ ↦ ?_)
  have hg₁ := (hasGradientAt_rightSmoothAugLag hLR hf Q b ρ x lam z₁).gradient
  have hg₂ := (hasGradientAt_rightSmoothAugLag hLR hf Q b ρ x lam z₂).gradient
  have hsum : ∀ z,
      WithLp.toLp 2 (fun j : R ↦ localRightAugLagGrad hLR f Q b ρ x lam j (z.ofLp j)) =
        gradient (piLpSeparableSum (fun j : R ↦ f j.1)) z +
          B.adjoint (lam + ρ • (B z + (bipartiteLeftCLM hLR Q x - WithLp.toLp 2 b))) := fun z ↦ by
    rw [gradient_piLpSeparableSum (fun j : R ↦ hf j.1) z, ← localRightAugLagGrad_vec]
  rw [dist_eq_norm, dist_eq_norm, hg₁, hg₂, hsum z₁, hsum z₂]
  have htr := norm_add_le
    (gradient (piLpSeparableSum (fun j : R ↦ f j.1)) z₁ -
      gradient (piLpSeparableSum (fun j : R ↦ f j.1)) z₂)
    (B.adjoint (lam + ρ • (B z₁ + (bipartiteLeftCLM hLR Q x - WithLp.toLp 2 b))) -
      B.adjoint (lam + ρ • (B z₂ + (bipartiteLeftCLM hLR Q x - WithLp.toLp 2 b))))
  have h1 : ‖gradient (piLpSeparableSum (fun j : R ↦ f j.1)) z₁ -
        gradient (piLpSeparableSum (fun j : R ↦ f j.1)) z₂‖ ≤
      (Lmax : ℝ) * ‖z₁ - z₂‖ := by
    simpa [dist_eq_norm] using hLipF.dist_le_mul z₁ z₂
  have h2 := augLagPenalty_gradient_lipschitz B
    (bipartiteLeftCLM hLR Q x - WithLp.toLp 2 b) lam hρ z₁ z₂
  have heq : (gradient (piLpSeparableSum (fun j : R ↦ f j.1)) z₁ +
        B.adjoint (lam + ρ • (B z₁ + (bipartiteLeftCLM hLR Q x - WithLp.toLp 2 b)))) -
      (gradient (piLpSeparableSum (fun j : R ↦ f j.1)) z₂ +
        B.adjoint (lam + ρ • (B z₂ + (bipartiteLeftCLM hLR Q x - WithLp.toLp 2 b)))) =
      (gradient (piLpSeparableSum (fun j : R ↦ f j.1)) z₁ -
        gradient (piLpSeparableSum (fun j : R ↦ f j.1)) z₂) +
      (B.adjoint (lam + ρ • (B z₁ + (bipartiteLeftCLM hLR Q x - WithLp.toLp 2 b))) -
        B.adjoint (lam + ρ • (B z₂ + (bipartiteLeftCLM hLR Q x - WithLp.toLp 2 b)))) := by
    abel
  rw [heq]
  calc
    ‖_‖ ≤ (Lmax : ℝ) * ‖z₁ - z₂‖ + ρ * ‖B‖ ^ 2 * ‖z₁ - z₂‖ := htr.trans (add_le_add h1 h2)
    _ = ((Lmax + ⟨ρ, hρ⟩ * ‖B‖₊ ^ 2 : ℝ≥0) : ℝ) * ‖z₁ - z₂‖ := by
        have hc : ((Lmax + ⟨ρ, hρ⟩ * ‖B‖₊ ^ 2 : ℝ≥0) : ℝ) = (Lmax : ℝ) + ρ * ‖B‖ ^ 2 := by
          change (Lmax : ℝ) + ρ * (‖B‖₊ : ℝ) ^ 2 = (Lmax : ℝ) + ρ * ‖B‖ ^ 2
          rw [coe_nnNorm]
        rw [hc]
        ring

end FlipAdmmBlock

/-! ### Separable Moreau--Yosida Resolvent, `proxGradStep`, and FLiP-ADMM Descent -/

section SeparableProxGrad

private lemma edist_sq_piLp_sum {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ u, NormedAddCommGroup (E u)]
    (a b : PiLp 2 E) :
    edist a b ^ 2 = ∑ u : ι, edist (a.ofLp u) (b.ofLp u) ^ 2 := by
  simp_rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [PiLp.norm_sq_eq_of_L2, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp

private lemma ereal_coe_ennreal_sum {ι : Type*} (s : Finset ι) (φ : ι → ENNReal) :
    ((∑ u ∈ s, φ u : ENNReal) : EReal) = ∑ u ∈ s, ((φ u : ENNReal) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_ennreal_add, ih]

private lemma sum_add_sum_comm_ereal {ι : Type*} (s : Finset ι) (a b : ι → EReal)
    (ha : ∀ u ∈ s, a u ≠ ⊥) (hb : ∀ u ∈ s, b u ≠ ⊥) :
    ∑ u ∈ s, (a u + b u) = (∑ u ∈ s, a u) + (∑ u ∈ s, b u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert u t hu ih =>
    rw [Finset.sum_insert hu, Finset.sum_insert hu, Finset.sum_insert hu,
      ih (fun v hv ↦ ha v (Finset.mem_insert_of_mem hv))
        (fun v hv ↦ hb v (Finset.mem_insert_of_mem hv))]
    rw [add_assoc (a u) (b u), ← add_assoc (b u),
      add_comm (b u) (∑ v ∈ t, a v), add_assoc, ← add_assoc]

private lemma sum_ereal_ne_bot {ι : Type*} (s : Finset ι) (φ : ι → EReal)
    (hφ : ∀ u ∈ s, φ u ≠ ⊥) : ∑ u ∈ s, φ u ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, EReal.add_ne_bot_iff]
    exact ⟨hφ a (Finset.mem_insert_self a t),
      ih fun u hu ↦ hφ u (Finset.mem_insert_of_mem hu)⟩

private lemma sum_ereal_ne_top {ι : Type*} (s : Finset ι) (φ : ι → EReal)
    (hφ : ∀ u ∈ s, φ u ≠ ⊤) : ∑ u ∈ s, φ u ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_top (hφ a (Finset.mem_insert_self a t))
      (ih fun u hu ↦ hφ u (Finset.mem_insert_of_mem hu))

/-- Properness of a separable sum $\sum_u \psi_u(x_u)$ on `PiLp 2`. -/
theorem isProper_piLp_sum {ι : Type*} [Fintype ι] {E : ι → Type*}
    {ψ : ∀ u, E u → EReal} (hψ : ∀ u, TauCeti.IsProper (ψ u)) :
    TauCeti.IsProper (fun x : PiLp 2 E ↦ ∑ u, ψ u (x.ofLp u)) := by
  rw [TauCeti.isProper_iff]
  refine ⟨fun x ↦ sum_ereal_ne_bot Finset.univ _ fun u _ ↦ (hψ u).ne_bot (x.ofLp u), ?_⟩
  choose z₀ hz₀ using fun u ↦ (hψ u).exists_ne_top
  exact ⟨WithLp.toLp 2 z₀, sum_ereal_ne_top Finset.univ _ fun u _ ↦ by
    simpa only [WithLp.ofLp_toLp] using hz₀ u⟩

/-- Lower semicontinuity of a separable sum $\sum_u \psi_u(x_u)$ on `PiLp 2`. -/
theorem lowerSemicontinuous_piLp_sum {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ u, TopologicalSpace (E u)] {ψ : ∀ u, E u → EReal}
    (hbot : ∀ u z, ψ u z ≠ ⊥) (hlsc : ∀ u, LowerSemicontinuous (ψ u)) :
    LowerSemicontinuous (fun x : PiLp 2 E ↦ ∑ u, ψ u (x.ofLp u)) := by
  classical
  have hcomp : ∀ u : ι, LowerSemicontinuous (fun x : PiLp 2 E ↦ ψ u (x.ofLp u)) := fun u ↦
    (hlsc u).comp (PiLp.continuous_apply 2 E u)
  have hfin : ∀ s : Finset ι,
      LowerSemicontinuous (fun x : PiLp 2 E ↦ ∑ u ∈ s, ψ u (x.ofLp u)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using lowerSemicontinuous_const
    | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hcomp a).add' ih fun x ↦ EReal.continuousAt_add
        (Or.inr (sum_ereal_ne_bot t _ fun u _ ↦ hbot u (x.ofLp u)))
        (Or.inl (hbot a (x.ofLp a)))
  exact hfin Finset.univ

/-- Epigraph convexity of a separable sum $\sum_u \psi_u(x_u)$ on `PiLp 2`. -/
theorem convex_epigraph_piLp_sum {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ u, AddCommGroup (E u)] [∀ u, Module ℝ (E u)] {ψ : ∀ u, E u → EReal}
    (hbot : ∀ u z, ψ u z ≠ ⊥)
    (hconv : ∀ u, Convex ℝ {p : E u × ℝ | ψ u p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : PiLp 2 E × ℝ | (∑ u : ι, ψ u (p.1.ofLp u)) ≤ (p.2 : EReal)} := by
  classical
  rintro ⟨x, rx⟩ hx ⟨y, ry⟩ hy a b ha hb hab
  change (∑ u : ι, ψ u ((a • x + b • y).ofLp u)) ≤ (((a * rx + b * ry : ℝ)) : EReal)
  have htop_x : ∀ u : ι, ψ u (x.ofLp u) ≠ ⊤ := fun u htop ↦ by
    have hsum_top : (∑ v : ι, ψ v (x.ofLp v)) = ⊤ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), htop, EReal.top_add_of_ne_bot]
      exact sum_ereal_ne_bot _ _ fun v _ ↦ hbot v (x.ofLp v)
    change (∑ v : ι, ψ v (x.ofLp v)) ≤ (rx : EReal) at hx
    rw [hsum_top, top_le_iff] at hx
    exact EReal.coe_ne_top rx hx
  have htop_y : ∀ u : ι, ψ u (y.ofLp u) ≠ ⊤ := fun u htop ↦ by
    have hsum_top : (∑ v : ι, ψ v (y.ofLp v)) = ⊤ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), htop, EReal.top_add_of_ne_bot]
      exact sum_ereal_ne_bot _ _ fun v _ ↦ hbot v (y.ofLp v)
    change (∑ v : ι, ψ v (y.ofLp v)) ≤ (ry : EReal) at hy
    rw [hsum_top, top_le_iff] at hy
    exact EReal.coe_ne_top ry hy
  have hle_u : ∀ u : ι, ψ u ((a • x + b • y).ofLp u) ≤
      (((a * (ψ u (x.ofLp u)).toReal + b * (ψ u (y.ofLp u)).toReal : ℝ)) : EReal) := by
    intro u
    have hpx :
        (x.ofLp u, (ψ u (x.ofLp u)).toReal) ∈ {p : E u × ℝ | ψ u p.1 ≤ (p.2 : EReal)} :=
      (EReal.coe_toReal (htop_x u) (hbot u _)).symm.le
    have hpy :
        (y.ofLp u, (ψ u (y.ofLp u)).toReal) ∈ {p : E u × ℝ | ψ u p.1 ≤ (p.2 : EReal)} :=
      (EReal.coe_toReal (htop_y u) (hbot u _)).symm.le
    have hcomb := (hconv u) hpx hpy ha hb hab
    rw [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul] at hcomb
    rw [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, WithLp.ofLp_smul,
      Pi.smul_apply, Pi.smul_apply]
    exact hcomb
  have hsum_x : (∑ u : ι, (ψ u (x.ofLp u)).toReal) ≤ rx := by
    change (∑ u : ι, ψ u (x.ofLp u)) ≤ (rx : EReal) at hx
    have heq :
        (∑ u : ι, ψ u (x.ofLp u)) = (((∑ u : ι, (ψ u (x.ofLp u)).toReal : ℝ)) : EReal) := by
      rw [Finset.sum_congr rfl fun u _ ↦ (EReal.coe_toReal (htop_x u) (hbot u _)).symm]
      clear hx hle_u
      induction (Finset.univ : Finset ι) using Finset.induction_on with
      | empty => simp
      | insert u s hu ih => rw [Finset.sum_insert hu, Finset.sum_insert hu, ih, ← EReal.coe_add]
    rwa [heq, EReal.coe_le_coe_iff] at hx
  have hsum_y : (∑ u : ι, (ψ u (y.ofLp u)).toReal) ≤ ry := by
    change (∑ u : ι, ψ u (y.ofLp u)) ≤ (ry : EReal) at hy
    have heq :
        (∑ u : ι, ψ u (y.ofLp u)) = (((∑ u : ι, (ψ u (y.ofLp u)).toReal : ℝ)) : EReal) := by
      rw [Finset.sum_congr rfl fun u _ ↦ (EReal.coe_toReal (htop_y u) (hbot u _)).symm]
      clear hy hle_u
      induction (Finset.univ : Finset ι) using Finset.induction_on with
      | empty => simp
      | insert u s hu ih => rw [Finset.sum_insert hu, Finset.sum_insert hu, ih, ← EReal.coe_add]
    rwa [heq, EReal.coe_le_coe_iff] at hy
  have hcoe_sum :
      (∑ u : ι,
          (((a * (ψ u (x.ofLp u)).toReal + b * (ψ u (y.ofLp u)).toReal : ℝ)) : EReal)) =
        (((∑ u : ι, (a * (ψ u (x.ofLp u)).toReal +
          b * (ψ u (y.ofLp u)).toReal) : ℝ)) : EReal) := by
    clear hsum_x hsum_y hle_u
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert u s hu ih => rw [Finset.sum_insert hu, Finset.sum_insert hu, ih, ← EReal.coe_add]
  refine (Finset.sum_le_sum fun u _ ↦ hle_u u).trans ?_
  rw [hcoe_sum, EReal.coe_le_coe_iff]
  calc
    ∑ u : ι, (a * (ψ u (x.ofLp u)).toReal + b * (ψ u (y.ofLp u)).toReal)
      = a * (∑ u : ι, (ψ u (x.ofLp u)).toReal) + b * (∑ u : ι, (ψ u (y.ofLp u)).toReal) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ a * rx + b * ry :=
        add_le_add (mul_le_mul_of_nonneg_left hsum_x ha) (mul_le_mul_of_nonneg_left hsum_y hb)

/-- For `0 < γ` and proper coordinate functions `ψ u`, the Moreau--Yosida resolvent of
$\sum_u \psi_u(x_u)$ on `PiLp 2` is the Cartesian product of the coordinatewise resolvents. -/
theorem mem_moreauYosidaResolvent_piLp_sum_iff {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ u, NormedAddCommGroup (E u)]
    {ψ : ∀ u, E u → EReal} (hψ : ∀ u, TauCeti.IsProper (ψ u))
    {γ : ℝ≥0} (hγ : 0 < γ)
    (hne : ∀ u y_u, (TauCeti.moreauYosidaResolvent (ψ u) γ y_u).Nonempty)
    (y p : PiLp 2 E) :
    p ∈ TauCeti.moreauYosidaResolvent (fun x : PiLp 2 E ↦ ∑ u, ψ u (x.ofLp u)) γ y ↔
      ∀ u, p.ofLp u ∈ TauCeti.moreauYosidaResolvent (ψ u) γ (y.ofLp u) := by
  classical
  have hpen : ∀ a b : PiLp 2 E,
      ((edist a b ^ 2 / (2 * (γ : ENNReal)) : ENNReal) : EReal) =
        ∑ u : ι, ((edist (a.ofLp u) (b.ofLp u) ^ 2 / (2 * (γ : ENNReal)) : ENNReal) : EReal) :=
    fun a b ↦ by rw [edist_sq_piLp_sum, ENNReal.sum_div, ereal_coe_ennreal_sum]
  let term : PiLp 2 E → ι → EReal := fun a u ↦
    ψ u (a.ofLp u) + ((edist (y.ofLp u) (a.ofLp u) ^ 2 / (2 * (γ : ENNReal)) : ENNReal) : EReal)
  have hterm_ne_bot : ∀ a u, term a u ≠ ⊥ := fun a u ↦
    EReal.add_ne_bot_iff.mpr ⟨(hψ u).ne_bot _, EReal.coe_ennreal_ne_bot _⟩
  have htot : ∀ a : PiLp 2 E,
      (∑ u : ι, ψ u (a.ofLp u)) + ((edist y a ^ 2 / (2 * (γ : ENNReal)) : ENNReal) : EReal) =
        ∑ u : ι, term a u := by
    intro a
    rw [hpen y a]
    exact (sum_add_sum_comm_ereal Finset.univ _ _ (fun u _ ↦ (hψ u).ne_bot (a.ofLp u))
      (fun u _ ↦ EReal.coe_ennreal_ne_bot _)).symm
  have hγ_ne : (2 * (γ : ENNReal)) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (mul_pos two_pos hγ).ne'
  have hpen_nt : ∀ u (z : E u),
      ((edist (y.ofLp u) z ^ 2 / (2 * (γ : ENNReal)) : ENNReal) : EReal) ≠ ⊤ := fun u z ↦ by
    rw [ne_eq, EReal.coe_ennreal_eq_top_iff]
    exact ENNReal.div_ne_top (ENNReal.pow_ne_top (edist_ne_top _ _)) hγ_ne
  rw [TauCeti.mem_moreauYosidaResolvent_iff]
  constructor
  · rintro ⟨_, hmin⟩ u₀
    rw [TauCeti.mem_moreauYosidaResolvent_iff]
    refine ⟨edist_ne_top _ _, fun v _ ↦ ?_⟩
    choose z₀ hz₀ using fun u ↦ (hψ u).exists_ne_top
    let q : PiLp 2 E := WithLp.toLp 2 (fun u ↦ (hne u (y.ofLp u)).some)
    have hq_nt : ∀ u, term q u ≠ ⊤ := fun u ↦ by
      have hq_mem : q.ofLp u ∈ TauCeti.moreauYosidaResolvent (ψ u) γ (y.ofLp u) :=
        (hne u (y.ofLp u)).some_mem
      have hle := (TauCeti.mem_moreauYosidaResolvent_iff.mp hq_mem).2 (z₀ u) (edist_ne_top _ _)
      have hz₀_nt : ψ u (z₀ u) +
          ((edist (y.ofLp u) (z₀ u) ^ 2 /
            (2 * (γ : ENNReal)) : ENNReal) : EReal) ≠ ⊤ :=
        EReal.add_ne_top (hz₀ u) (hpen_nt u (z₀ u))
      exact ne_top_of_le_ne_top hz₀_nt hle
    have hsum_q_nt : ∑ u : ι, term q u ≠ ⊤ := sum_ereal_ne_top Finset.univ _ fun u _ ↦ hq_nt u
    have hmin_q := hmin q (edist_ne_top _ _)
    rw [htot p, htot q] at hmin_q
    have hp_nt : ∀ u, term p u ≠ ⊤ := fun u htop ↦ by
      have hsum_top : ∑ v : ι, term p v = ⊤ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), htop, EReal.top_add_of_ne_bot]
        exact sum_ereal_ne_bot _ _ fun v _ ↦ hterm_ne_bot p v
      rw [hsum_top, top_le_iff] at hmin_q
      exact hsum_q_nt hmin_q
    by_cases hv_top : ψ u₀ v = ⊤
    · rw [hv_top, EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
      exact le_top
    · let p' : PiLp 2 E := WithLp.toLp 2 (Function.update p.ofLp u₀ v)
      have hmin_p' := hmin p' (edist_ne_top _ _)
      rw [htot p, htot p', ← Finset.add_sum_erase _ _ (Finset.mem_univ u₀),
        ← Finset.add_sum_erase _ (term p') (Finset.mem_univ u₀)] at hmin_p'
      have herase : ∑ u ∈ Finset.univ.erase u₀, term p' u =
          ∑ u ∈ Finset.univ.erase u₀, term p u :=
        Finset.sum_congr rfl fun u hu ↦ by
          simp [term, p', Finset.ne_of_mem_erase hu]
      rw [herase] at hmin_p'
      have hs_nt : ∑ u ∈ Finset.univ.erase u₀, term p u ≠ ⊤ :=
        sum_ereal_ne_top _ _ fun u _ ↦ hp_nt u
      have hs_nb : ∑ u ∈ Finset.univ.erase u₀, term p u ≠ ⊥ :=
        sum_ereal_ne_bot _ _ fun u _ ↦ hterm_ne_bot p u
      have hp'u_nt : term p' u₀ ≠ ⊤ :=
        EReal.add_ne_top (by simp [p', hv_top]) (by simpa [p'] using hpen_nt u₀ v)
      have hp'u_nb : term p' u₀ ≠ ⊥ := hterm_ne_bot p' u₀
      rw [← EReal.coe_toReal (hp_nt u₀) (hterm_ne_bot p u₀),
        ← EReal.coe_toReal hp'u_nt hp'u_nb, ← EReal.coe_toReal hs_nt hs_nb,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin_p'
      have hterm_le : term p u₀ ≤ term p' u₀ := by
        rw [← EReal.coe_toReal (hp_nt u₀) (hterm_ne_bot p u₀),
          ← EReal.coe_toReal hp'u_nt hp'u_nb, EReal.coe_le_coe_iff]
        linarith
      simpa [term, p'] using hterm_le
  · intro hcoord
    refine ⟨edist_ne_top _ _, fun z _ ↦ ?_⟩
    rw [htot p, htot z]
    exact Finset.sum_le_sum fun u _ ↦
      (TauCeti.mem_moreauYosidaResolvent_iff.mp (hcoord u)).2 (z.ofLp u) (edist_ne_top _ _)

/-- Coordinatewise separability of `TauCeti.proxGradStep` for a separable convex lsc regularizer
$\sum_u \psi_u(x_u)$ on a finite `PiLp 2` product of Hilbert spaces. -/
theorem proxGradStep_piLp_separable {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ u, NormedAddCommGroup (E u)] [∀ u, InnerProductSpace ℝ (E u)] [∀ u, CompleteSpace (E u)]
    (g : PiLp 2 E → PiLp 2 E) {ψ : ∀ u, E u → EReal}
    (hψ : ∀ u, TauCeti.IsProper (ψ u)) (hlsc : ∀ u, LowerSemicontinuous (ψ u))
    (hconv : ∀ u, Convex ℝ {p : E u × ℝ | ψ u p.1 ≤ (p.2 : EReal)})
    {γ : ℝ≥0} (hγ : 0 < γ) (x : PiLp 2 E) (u : ι) :
    (TauCeti.proxGradStep g (fun z : PiLp 2 E ↦ ∑ v, ψ v (z.ofLp v)) γ x).ofLp u =
      TauCeti.proxGradStep (fun _ ↦ (g x).ofLp u) (ψ u) γ (x.ofLp u) := by
  let ψsum : PiLp 2 E → EReal := fun z ↦ ∑ v, ψ v (z.ofLp v)
  let y : PiLp 2 E := x - (γ : ℝ) • g x
  have huniq_tot := TauCeti.existsUnique_mem_moreauYosidaResolvent (isProper_piLp_sum hψ)
    (convex_epigraph_piLp_sum (fun v z ↦ (hψ v).ne_bot z) hconv)
    (lowerSemicontinuous_piLp_sum (fun v z ↦ (hψ v).ne_bot z) hlsc) hγ y
  have hne_tot : (TauCeti.moreauYosidaResolvent ψsum γ y).Nonempty :=
    ⟨huniq_tot.exists.choose, huniq_tot.exists.choose_spec⟩
  have hp_mem : TauCeti.proxGradStep g ψsum γ x ∈ TauCeti.moreauYosidaResolvent ψsum γ y :=
    TauCeti.proximalMap_mem_of_nonempty hne_tot
  have hne_u : ∀ v y_v, (TauCeti.moreauYosidaResolvent (ψ v) γ y_v).Nonempty := fun v y_v ↦ by
    obtain ⟨p_v, hp_v, _⟩ := TauCeti.existsUnique_mem_moreauYosidaResolvent (hψ v) (hconv v)
      (hlsc v) hγ y_v
    exact ⟨p_v, hp_v⟩
  have hp_coord := (mem_moreauYosidaResolvent_piLp_sum_iff hψ hγ hne_u y _).mp hp_mem u
  have huniq_u := TauCeti.existsUnique_mem_moreauYosidaResolvent (hψ u) (hconv u) (hlsc u) hγ
    (y.ofLp u)
  have hloc_mem :
      TauCeti.proxGradStep (fun _ ↦ (g x).ofLp u) (ψ u) γ (x.ofLp u) ∈
        TauCeti.moreauYosidaResolvent (ψ u) γ (y.ofLp u) := by
    have hyu : y.ofLp u = x.ofLp u - (γ : ℝ) • (g x).ofLp u := by simp [y]
    rw [hyu, TauCeti.proxGradStep_def]
    exact TauCeti.proximalMap_mem_of_nonempty (hne_u u (x.ofLp u - (γ : ℝ) • (g x).ofLp u))
  exact huniq_u.unique hp_coord hloc_mem

section FlipUpdates

variable {W : Type*} {H : SimpleGraph W} [Fintype H.edgeSet] {L R : Set W}
  [Fintype L] [Fintype R]
  {X : W → Type*} {Ye : H.edgeSet → Type*}
  [∀ w, NormedAddCommGroup (X w)] [∀ w, InnerProductSpace ℝ (X w)] [∀ w, CompleteSpace (X w)]
  [∀ e, NormedAddCommGroup (Ye e)] [∀ e, InnerProductSpace ℝ (Ye e)] [∀ e, CompleteSpace (Ye e)]

/-- One doubly linearized FLiP-ADMM iteration (`main.tex` lines 272, 329, 925):
proximal-gradient step on `leftSmoothAugLag` + `∑_{i ∈ L} g_i`, proximal-gradient step on
`rightSmoothAugLag` + `∑_{j ∈ R} g_j`, followed by `ADMM.admmDualUpdate`. -/
noncomputable def flipAdmmStep (hLR : H.IsFullBipartition L R)
    (f : ∀ w, X w → ℝ) (g : ∀ w, X w → EReal)
    (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (b : ∀ e : H.edgeSet, Ye e) (ρ : ℝ) (γL γR : ℝ≥0)
    (cur : PiLp 2 (fun i : L ↦ X i.1) × PiLp 2 (fun j : R ↦ X j.1) × PiLp 2 Ye) :
    PiLp 2 (fun i : L ↦ X i.1) × PiLp 2 (fun j : R ↦ X j.1) × PiLp 2 Ye :=
  let xNext := TauCeti.proxGradStep (gradient (leftSmoothAugLag hLR f Q b ρ cur.2.1 cur.2.2))
    (fun x ↦ ∑ i : L, g i.1 (x.ofLp i)) γL cur.1
  let zNext := TauCeti.proxGradStep (gradient (rightSmoothAugLag hLR f Q b ρ xNext cur.2.2))
    (fun z ↦ ∑ j : R, g j.1 (z.ofLp j)) γR cur.2.1
  let lamNext :=
    ADMM.admmDualUpdate (bipartiteLeftCLM hLR Q) (bipartiteRightCLM hLR Q) (WithLp.toLp 2 b)
      ρ xNext zNext cur.2.2
  (xNext, zNext, lamNext)

omit [∀ e, CompleteSpace (Ye e)] in
theorem flipAdmmStep_fst (hLR : H.IsFullBipartition L R)
    (f : ∀ w, X w → ℝ) (g : ∀ w, X w → EReal)
    (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (b : ∀ e : H.edgeSet, Ye e) (ρ : ℝ) (γL γR : ℝ≥0)
    (cur : PiLp 2 (fun i : L ↦ X i.1) × PiLp 2 (fun j : R ↦ X j.1) × PiLp 2 Ye) :
    (flipAdmmStep hLR f g Q b ρ γL γR cur).1 =
      TauCeti.proxGradStep (gradient (leftSmoothAugLag hLR f Q b ρ cur.2.1 cur.2.2))
        (fun x ↦ ∑ i : L, g i.1 (x.ofLp i)) γL cur.1 := by
  rfl

/-- Nodal parallel decomposition of the left FLiP-ADMM update at every `i : L`. -/
theorem flipAdmmStep_left_ofLp (hLR : H.IsFullBipartition L R)
    {f : ∀ w, X w → ℝ} (hf : ∀ w, Differentiable ℝ (f w))
    {g : ∀ w, X w → EReal} (hg : ∀ w, TauCeti.IsProper (g w))
    (hlsc : ∀ w, LowerSemicontinuous (g w))
    (hconv : ∀ w, Convex ℝ {p : X w × ℝ | g w p.1 ≤ (p.2 : EReal)})
    (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (b : ∀ e : H.edgeSet, Ye e) (ρ : ℝ) {γL : ℝ≥0} (hγL : 0 < γL) (γR : ℝ≥0)
    (cur : PiLp 2 (fun i : L ↦ X i.1) × PiLp 2 (fun j : R ↦ X j.1) × PiLp 2 Ye)
    (i : L) :
    (flipAdmmStep hLR f g Q b ρ γL γR cur).1.ofLp i =
      TauCeti.proxGradStep
        (fun _ ↦ localLeftAugLagGrad hLR f Q b ρ cur.2.1 cur.2.2 i (cur.1.ofLp i))
        (g i.1) γL (cur.1.ofLp i) := by
  dsimp only [flipAdmmStep]
  rw [proxGradStep_piLp_separable _ (fun i' ↦ hg i'.1) (fun i' ↦ hlsc i'.1)
    (fun i' ↦ hconv i'.1) hγL,
    (hasGradientAt_leftSmoothAugLag hLR hf Q b ρ cur.2.1 cur.2.2 cur.1).gradient]

/-- Nodal parallel decomposition of the right FLiP-ADMM update at every `j : R`. -/
theorem flipAdmmStep_right_ofLp (hLR : H.IsFullBipartition L R)
    {f : ∀ w, X w → ℝ} (hf : ∀ w, Differentiable ℝ (f w))
    {g : ∀ w, X w → EReal} (hg : ∀ w, TauCeti.IsProper (g w))
    (hlsc : ∀ w, LowerSemicontinuous (g w))
    (hconv : ∀ w, Convex ℝ {p : X w × ℝ | g w p.1 ≤ (p.2 : EReal)})
    (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (b : ∀ e : H.edgeSet, Ye e) (ρ : ℝ) (γL : ℝ≥0) {γR : ℝ≥0} (hγR : 0 < γR)
    (cur : PiLp 2 (fun i : L ↦ X i.1) × PiLp 2 (fun j : R ↦ X j.1) × PiLp 2 Ye)
    (j : R) :
    let xNext := (flipAdmmStep hLR f g Q b ρ γL γR cur).1
    (flipAdmmStep hLR f g Q b ρ γL γR cur).2.1.ofLp j =
      TauCeti.proxGradStep
        (fun _ ↦ localRightAugLagGrad hLR f Q b ρ xNext cur.2.2 j (cur.2.1.ofLp j))
        (g j.1) γR (cur.2.1.ofLp j) := by
  dsimp only [flipAdmmStep]
  rw [proxGradStep_piLp_separable _ (fun j' ↦ hg j'.1) (fun j' ↦ hlsc j'.1)
    (fun j' ↦ hconv j'.1) hγR,
    (hasGradientAt_rightSmoothAugLag hLR hf Q b ρ _ cur.2.2 cur.2.1).gradient]

omit [∀ e, CompleteSpace (Ye e)] in
/-- Edgewise parallel update of the dual multiplier in `flipAdmmStep`. -/
theorem flipAdmmStep_dual_ofLp (hLR : H.IsFullBipartition L R)
    (f : ∀ w, X w → ℝ) (g : ∀ w, X w → EReal)
    (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (b : ∀ e : H.edgeSet, Ye e) (ρ : ℝ) (γL γR : ℝ≥0)
    (cur : PiLp 2 (fun i : L ↦ X i.1) × PiLp 2 (fun j : R ↦ X j.1) × PiLp 2 Ye)
    (e : H.edgeSet) :
    let next := flipAdmmStep hLR f g Q b ρ γL γR cur
    next.2.2.ofLp e = cur.2.2.ofLp e +
      ρ • (Q e (leftEndpoint hLR e).1 (next.1.ofLp (leftEndpoint hLR e)) +
        Q e (rightEndpoint hLR e).1 (next.2.1.ofLp (rightEndpoint hLR e)) - b e) := by
  simp [flipAdmmStep, ADMM.admmDualUpdate_def]

/-- Sufficient descent of the left FLiP-ADMM proximal-gradient step using
`TauCeti.compositeObj_proxGradStep_le` with smoothness constant
$L_{\mathrm{tot}} = \max_{i \in L} L_i + \rho \|A\|^2$. -/
theorem flipAdmm_left_descent (hLR : H.IsFullBipartition L R)
    {f : ∀ w, X w → ℝ} (hf : ∀ w, Differentiable ℝ (f w))
    {Lf : W → ℝ≥0} (hLf : ∀ w, LipschitzWith (Lf w) (gradient (f w)))
    {g : ∀ w, X w → EReal} (hg : ∀ w, TauCeti.IsProper (g w))
    (hlsc : ∀ w, LowerSemicontinuous (g w))
    (hconv : ∀ w, Convex ℝ {p : X w × ℝ | g w p.1 ≤ (p.2 : EReal)})
    (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (b : ∀ e : H.edgeSet, Ye e) {ρ : ℝ} (hρ : 0 ≤ ρ) {γL : ℝ≥0} (hγL : 0 < γL) (γR : ℝ≥0)
    (cur : PiLp 2 (fun i : L ↦ X i.1) × PiLp 2 (fun j : R ↦ X j.1) × PiLp 2 Ye)
    (hx_dom : ∀ i : L, g i.1 (cur.1.ofLp i) ≠ ⊤) :
    let F := leftSmoothAugLag hLR f Q b ρ cur.2.1 cur.2.2
    let ψ : PiLp 2 (fun i : L ↦ X i.1) → EReal := fun x ↦ ∑ i : L, g i.1 (x.ofLp i)
    let Ltot : ℝ := ((Finset.univ.fold max 0 (fun i : L ↦ Lf i.1) +
      ⟨ρ, hρ⟩ * ‖bipartiteLeftCLM hLR Q‖₊ ^ 2 : ℝ≥0) : ℝ)
    let xNext := (flipAdmmStep hLR f g Q b ρ γL γR cur).1
    TauCeti.compositeObj F ψ xNext ≤
      TauCeti.compositeObj F ψ cur.1 -
        (γL : ℝ) * (1 - (γL : ℝ) * Ltot / 2) *
          ‖TauCeti.gradMapping (gradient F) ψ γL cur.1‖ ^ 2 := by
  intro F ψ Ltot xNext
  have hLip := lipschitzWith_gradient_leftSmoothAugLag hLR hf hLf Q b hρ cur.2.1 cur.2.2
  have hsmooth : ∀ u v, F v ≤ F u + ⟪gradient F u, v - u⟫_ℝ + Ltot / 2 * ‖v - u‖ ^ 2 :=
    TauCeti.apply_le_add_inner_add_div_norm_sq
      (fun w ↦ by
        have hg := hasGradientAt_leftSmoothAugLag hLR hf Q b ρ cur.2.1 cur.2.2 w
        rw [← hg.gradient] at hg
        exact hasFDerivAt_innerSL_of_hasGradientAt hg)
      (fun x y ↦ by simpa [dist_eq_norm, Ltot] using hLip.dist_le_mul x y)
  have h1 : TauCeti.IsProper ψ := isProper_piLp_sum (fun i ↦ hg i.1)
  have h2 : LowerSemicontinuous ψ :=
    lowerSemicontinuous_piLp_sum (fun i z ↦ (hg i.1).ne_bot z) (fun i ↦ hlsc i.1)
  have h3 : Convex ℝ {p : _ × ℝ | ψ p.1 ≤ (p.2 : EReal)} :=
    convex_epigraph_piLp_sum (fun i z ↦ (hg i.1).ne_bot z) (fun i ↦ hconv i.1)
  have h4 : ψ cur.1 ≠ ⊤ := sum_ereal_ne_top Finset.univ _ fun i _ ↦ hx_dom i
  have hdec := TauCeti.compositeObj_proxGradStep_le h1 h2 h3 hγL hsmooth h4
  exact hdec

/-- Sufficient descent of the right FLiP-ADMM proximal-gradient step using
`TauCeti.compositeObj_proxGradStep_le` with smoothness constant
$L_{\mathrm{tot}} = \max_{j \in R} L_j + \rho \|B\|^2$. -/
theorem flipAdmm_right_descent (hLR : H.IsFullBipartition L R)
    {f : ∀ w, X w → ℝ} (hf : ∀ w, Differentiable ℝ (f w))
    {Lf : W → ℝ≥0} (hLf : ∀ w, LipschitzWith (Lf w) (gradient (f w)))
    {g : ∀ w, X w → EReal} (hg : ∀ w, TauCeti.IsProper (g w))
    (hlsc : ∀ w, LowerSemicontinuous (g w))
    (hconv : ∀ w, Convex ℝ {p : X w × ℝ | g w p.1 ≤ (p.2 : EReal)})
    (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (b : ∀ e : H.edgeSet, Ye e) {ρ : ℝ} (hρ : 0 ≤ ρ) (γL : ℝ≥0) {γR : ℝ≥0} (hγR : 0 < γR)
    (cur : PiLp 2 (fun i : L ↦ X i.1) × PiLp 2 (fun j : R ↦ X j.1) × PiLp 2 Ye)
    (hz_dom : ∀ j : R, g j.1 (cur.2.1.ofLp j) ≠ ⊤) :
    let xNext := (flipAdmmStep hLR f g Q b ρ γL γR cur).1
    let F := rightSmoothAugLag hLR f Q b ρ xNext cur.2.2
    let ψ : PiLp 2 (fun j : R ↦ X j.1) → EReal := fun z ↦ ∑ j : R, g j.1 (z.ofLp j)
    let Ltot : ℝ := ((Finset.univ.fold max 0 (fun j : R ↦ Lf j.1) +
      ⟨ρ, hρ⟩ * ‖bipartiteRightCLM hLR Q‖₊ ^ 2 : ℝ≥0) : ℝ)
    let zNext := (flipAdmmStep hLR f g Q b ρ γL γR cur).2.1
    TauCeti.compositeObj F ψ zNext ≤
      TauCeti.compositeObj F ψ cur.2.1 -
        (γR : ℝ) * (1 - (γR : ℝ) * Ltot / 2) *
          ‖TauCeti.gradMapping (gradient F) ψ γR cur.2.1‖ ^ 2 := by
  intro xNext F ψ Ltot zNext
  have hLip := lipschitzWith_gradient_rightSmoothAugLag hLR hf hLf Q b hρ xNext cur.2.2
  have hsmooth : ∀ u v, F v ≤ F u + ⟪gradient F u, v - u⟫_ℝ + Ltot / 2 * ‖v - u‖ ^ 2 :=
    TauCeti.apply_le_add_inner_add_div_norm_sq
      (fun w ↦ by
        have hg := hasGradientAt_rightSmoothAugLag hLR hf Q b ρ xNext cur.2.2 w
        rw [← hg.gradient] at hg
        exact hasFDerivAt_innerSL_of_hasGradientAt hg)
      (fun a c ↦ by simpa [dist_eq_norm, Ltot] using hLip.dist_le_mul a c)
  have h1 : TauCeti.IsProper ψ := isProper_piLp_sum (fun j ↦ hg j.1)
  have h2 : LowerSemicontinuous ψ :=
    lowerSemicontinuous_piLp_sum (fun j z ↦ (hg j.1).ne_bot z) (fun j ↦ hlsc j.1)
  have h3 : Convex ℝ {p : _ × ℝ | ψ p.1 ≤ (p.2 : EReal)} :=
    convex_epigraph_piLp_sum (fun j z ↦ (hg j.1).ne_bot z) (fun j ↦ hconv j.1)
  have h4 : ψ cur.2.1 ≠ ⊤ := sum_ereal_ne_top Finset.univ _ fun j _ ↦ hz_dom j
  have hdec := TauCeti.compositeObj_proxGradStep_le h1 h2 h3 hγR hsmooth h4
  exact hdec

end FlipUpdates

end SeparableProxGrad

end Papers.arxiv_2603_19417
