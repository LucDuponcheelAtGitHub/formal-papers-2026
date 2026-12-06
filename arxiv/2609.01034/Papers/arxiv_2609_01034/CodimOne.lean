module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Berthier, "The Multiple Timescales
   of Gradient Descent on the Edge of Stability: A Perturbative Derivation of the Central Flow",
   arXiv:2609.01034 (v1), https://arxiv.org/abs/2609.01034. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SymmetricFrobenius
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2609_01034.Defs
public import Papers.arxiv_2609_01034.MinimalExample
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Module
import Papers.arxiv_2609_01034.MultiscaleTaylor
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Codimension-One Valleys, Periodicity Repair, Fig. 1, and Homoclinic Counterexample

This module formalizes Section 5 and Appendix B of Raphaël Berthier, *"The Multiple Timescales of
Gradient Descent on the Edge of Stability: A Perturbative Derivation of the Central Flow"*
(`arXiv:2609.01034v1`), together with the Figure 1 landscape on $\mathbb{R} \times \mathbb{R}^2$,
a globally $C^\infty$ codimension-one joint non-vacuity witness, and a homoclinic counterexample
demonstrating that periodicity in Result 5.1(ii) requires the boundary-pushing hypothesis, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_01034.toCLM_sharpHessianDerivY_apply`,
  `Papers.arxiv_2609_01034.adjoint_sharpHessianDerivY_rankOneSelf`: codimension-one sharpness
  gradient bridge relating $D_y S(0, y_0)$ and $(D_y S(0, y_0))^*[x_1 x_1^\top]$ to
  $\nabla_y S(0, y_0)$.
* `Papers.arxiv_2609_01034.result_codimOne`: unconditional Result 5.1
  giving timescale decoupling, interior central flow, edge-of-stability self-stabilization ODEs
  Eq. (5.1), and existence of a complementary multiplier
  $\sigma^2(t_3) \ge 0$.
* `Papers.arxiv_2609_01034.result_codimOne_periodic_of_pushing`: repaired Result 5.1(ii) under
  $\langle \nabla_y h(0, y_0), \nabla_y S(0, y_0) \rangle < 0$, proving $a_1(0, t_3) \ne 0$,
  $T$-periodicity of $(a_1, u_1)$, $\sigma^2 = \langle a_1^2 \rangle_{t_2} > 0$, and the closed-form
  period average formula.
* `Papers.arxiv_2609_01034.homoclinicCounterexample_not_periodic`: counterexample to
  unconditional periodicity in Result 5.1(ii) using
  $a_1(t_2) = \sqrt{2}\, \mathrm{sech}(t_2)$, $u_1(t_2) = -\tanh(t_2)$ for
  $g(x, y) = \tfrac{1}{2}(1 + e^y) x^2$, $h = 0$, $\eta = 1$.
* `Papers.arxiv_2609_01034.fig1G`, `fig1H`, `mem_stableValley_fig1G_iff`,
  `codim1Witness_joint_nonvacuity`: Figure 1 geometry on $\mathbb{R} \times \mathbb{R}^2$ and a
  globally $C^\infty$ joint non-vacuity witness for `result_codimOne_periodic_of_pushing`.

## Source correspondence (`arXiv:2609.01034v1`)

* `notes.tex`, Section 3 (Figure 1, lines 120--125).
* `notes.tex`, Section 5 (Result 5.1, Eq. (5.1), lines 453--484).
* `notes.tex`, Appendix B (lines 750--832).

## Formalization Notes

* `Result 5.1(ii)` (`notes.tex:477, 824`) asserts unconditionally that $(a_1, u_1)$ is periodic in
  $t_2$ at the edge of stability, omitting the boundary-pushing inequality
  $\langle \nabla_y h(0, y_0), \nabla_y S(0, y_0) \rangle < 0$ from `notes.tex:481`. Formalized in
  `homoclinicCounterexample_not_periodic` and repaired in `result_codimOne_periodic_of_pushing`.
-/

public section

namespace Papers.arxiv_2609_01034

open Filter Topology Asymptotics InnerProductSpace
open scoped RealInnerProductSpace ContDiff

/-! ### 1. Codimension-One Geometry and Sharpness Gradient Bridge -/

section CodimOneBridge

private theorem contDiff_valleyX' {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {n : WithTop ℕ∞} :
    ContDiff ℝ n (valleyX : ValleySpace X Y → X) := by
  rw [show (valleyX : ValleySpace X Y → X) = valleyFst X Y from
    funext fun z ↦ (valleyFst_apply X Y z).symm]
  exact (valleyFst X Y).contDiff

private theorem contDiff_valleyY' {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {n : WithTop ℕ∞} :
    ContDiff ℝ n (valleyY : ValleySpace X Y → Y) := by
  rw [show (valleyY : ValleySpace X Y → Y) = valleySnd X Y from
    funext fun z ↦ (valleySnd_apply X Y z).symm]
  exact (valleySnd X Y).contDiff

private theorem hasFDerivAt_valleyPoint_left' {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (y : Y) (x : X) :
    HasFDerivAt (fun x' : X ↦ valleyPoint x' y) (valleyInl X Y) x := by
  convert ((valleyInl X Y).hasFDerivAt (x := x)).add
    (hasFDerivAt_const (valleyPoint (0 : X) y) x) using 1 <;> [ext x'; skip] <;> simp

private theorem hasFDerivAt_valleyPoint_right' {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (x : X) (y : Y) :
    HasFDerivAt (fun y' : Y ↦ valleyPoint x y') (valleyInr X Y) y := by
  convert (hasFDerivAt_const (valleyPoint x (0 : Y)) y).add
    ((valleyInr X Y).hasFDerivAt (x := y)) using 1 <;> [ext y'; skip] <;> simp

private theorem sharpHessianOp_eq_comp_fderiv {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {g : ValleySpace X Y → ℝ} (hg : ContDiff ℝ 2 g) (z : ValleySpace X Y) :
    sharpHessianOp g z =
      (valleyFst X Y).comp ((fderiv ℝ (gradient g) z).comp (valleyInl X Y)) := by
  have hdg := hg.differentiable (by norm_num)
  have hd_grad := (hg.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero
  rw [sharpHessianOp_def, show (fun x' : X ↦ gradX g x' (valleyY z)) =
      ((valleyFst X Y) ∘ gradient g) ∘ (fun x' : X ↦ valleyPoint x' (valleyY z)) from
    funext fun x' ↦ by
      rw [Function.comp_apply, Function.comp_apply, gradient_valleyPoint (hdg _),
        valleyFst_apply, valleyX_valleyPoint]]
  have h1 : HasFDerivAt ((valleyFst X Y) ∘ gradient g)
      ((valleyFst X Y).comp (fderiv ℝ (gradient g) z)) (valleyPoint (valleyX z) (valleyY z)) := by
    rw [valleyPoint_valleyX_valleyY]
    exact HasFDerivAt.comp z (valleyFst X Y).hasFDerivAt (hd_grad z).hasFDerivAt
  exact (h1.comp (valleyX z) (hasFDerivAt_valleyPoint_left' (valleyY z) (valleyX z))).fderiv

private theorem contDiff_sharpHessian_one {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] {g : ValleySpace X Y → ℝ} (hg : ContDiff ℝ 3 g) :
    ContDiff ℝ 1 (sharpHessian g) := by
  let L : (ValleySpace X Y →L[ℝ] ValleySpace X Y) →L[ℝ] (X →L[ℝ] X) :=
    (ContinuousLinearMap.compL ℝ X (ValleySpace X Y) X (valleyFst X Y)).comp
      ((ContinuousLinearMap.compL ℝ X (ValleySpace X Y) (ValleySpace X Y)).flip (valleyInl X Y))
  rw [show sharpHessian g = (SymmetricFrobenius.symmPartCLM.comp L) ∘ fderiv ℝ (gradient g) from
    funext fun z ↦ by
      simp [L, sharpHessian_def, sharpHessianOp_eq_comp_fderiv (hg.of_le (by norm_num))]]
  exact (SymmetricFrobenius.symmPartCLM.comp L).contDiff.comp
    ((hg.gradient_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num))

private theorem contDiff_sharpScalar_valleyPoint_zero {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] {g : ValleySpace X Y → ℝ} (hg : ContDiff ℝ 3 g) :
    ContDiff ℝ 1 (fun y' : Y ↦ sharpScalar g (valleyPoint 0 y')) := by
  have hS : (fun y' : Y ↦ sharpScalar g (valleyPoint 0 y')) =
      SymmetricFrobenius.traceCLM ∘ (sharpHessian g ∘ valleyInr X Y) :=
    funext fun y' ↦ by simp [sharpScalar_def, valleyInr_apply]
  rw [hS]
  exact SymmetricFrobenius.traceCLM.contDiff.comp
    ((contDiff_sharpHessian_one hg).comp (valleyInr X Y).contDiff)

/-- Existence of a unit vector in any 1-dimensional real inner product space. -/
theorem exists_norm_eq_one_of_finrank_eq_one {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] (hdim : Module.finrank ℝ X = 1) :
    ∃ e : X, ‖e‖ = 1 := by
  let b : OrthonormalBasis (Fin 1) ℝ X := LinearMap.IsSymmetric.id.eigenvectorBasis hdim
  exact ⟨b 0, b.orthonormal.1 0⟩

/-- In a 1-dimensional real inner product space, every vector decomposes along any unit vector `e`
as `x = ⟪x, e⟫_ℝ • e`. -/
theorem eq_inner_smul_of_finrank_eq_one {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (hdim : Module.finrank ℝ X = 1) {e : X} (he : ‖e‖ = 1) (x : X) :
    x = ⟪x, e⟫_ℝ • e := by
  have : FiniteDimensional ℝ X := Module.finite_of_finrank_pos (hdim ▸ one_pos)
  have he_ne : e ≠ 0 := by intro h0; rw [h0, norm_zero] at he; norm_num at he
  have hspan : Submodule.span ℝ ({e} : Set X) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton he_ne, hdim])
  have hx : x ∈ Submodule.span ℝ ({e} : Set X) := hspan ▸ Submodule.mem_top
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  congr 1
  rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, he, one_pow, mul_one]

/-- Identification of the partial gradient $\nabla_y S(0, y_0)$ with `gradY (sharpScalar g) 0 y₀`.
-/
theorem gradY_sharpScalar_eq {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (g : ValleySpace X Y → ℝ) (y₀ : Y) :
    gradY (sharpScalar g) 0 y₀ = gradient (fun y' ↦ sharpScalar g (valleyPoint 0 y')) y₀ :=
  gradY_def (sharpScalar g) 0 y₀

/-- In codimension one (`finrank ℝ X = 1`), the $y$-differential `sharpHessianDerivY g 0 y₀ δy`
equals `⟪∇_y S(0, y₀), δy⟫_ℝ • SymmetricFrobenius.id X`. -/
theorem sharpHessianDerivY_apply_eq_inner_gradY_sharpScalar {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] (hdim : Module.finrank ℝ X = 1)
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {g : ValleySpace X Y → ℝ} (hg : ContDiff ℝ 3 g) (y₀ δy : Y) :
    sharpHessianDerivY g 0 y₀ δy =
      ⟪gradient (fun y' ↦ sharpScalar g (valleyPoint 0 y')) y₀, δy⟫_ℝ •
        SymmetricFrobenius.id X := by
  have hS_diff : HasFDerivAt (fun y' : Y ↦ sharpHessian g (valleyPoint 0 y'))
      (sharpHessianDerivY g 0 y₀) y₀ := by
    have hc := ((contDiff_sharpHessian_one hg).differentiable one_ne_zero
      (valleyPoint 0 y₀)).hasFDerivAt.comp y₀ (hasFDerivAt_valleyPoint_right' 0 y₀)
    rw [sharpHessianDerivY_def]; exact hc.fderiv ▸ hc
  have hscal_diff : HasFDerivAt (fun y' : Y ↦ sharpScalar g (valleyPoint 0 y'))
      (SymmetricFrobenius.traceCLM.comp (sharpHessianDerivY g 0 y₀)) y₀ := by
    simpa only [Function.comp_def, sharpScalar_def] using
      (SymmetricFrobenius.traceCLM.hasFDerivAt
        (x := sharpHessian g (valleyPoint 0 y₀))).comp y₀ hS_diff
  have hgrad : SymmetricFrobenius.traceCLM (sharpHessianDerivY g 0 y₀ δy) =
      ⟪gradient (fun y' ↦ sharpScalar g (valleyPoint 0 y')) y₀, δy⟫_ℝ := by
    have hfd := ((contDiff_sharpScalar_valleyPoint_zero hg).differentiable one_ne_zero
      y₀).hasGradientAt.hasFDerivAt
    have heq := congrArg (fun L : Y →L[ℝ] ℝ ↦ L δy) (hscal_diff.unique hfd)
    simpa only [ContinuousLinearMap.comp_apply, toDual_apply_apply] using heq
  rw [eq_traceCLM_smul_id_of_finrank_eq_one hdim (sharpHessianDerivY g 0 y₀ δy), hgrad]

/-- Codimension-one operator form (`notes.tex:763`):
`(sharpHessianDerivY g 0 y₀ δy).toCLM = ⟪∇_y S(0, y₀), δy⟫_ℝ • ContinuousLinearMap.id ℝ X`. -/
theorem toCLM_sharpHessianDerivY_apply {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] (hdim : Module.finrank ℝ X = 1)
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {g : ValleySpace X Y → ℝ} (hg : ContDiff ℝ 3 g) (y₀ δy : Y) :
    (sharpHessianDerivY g 0 y₀ δy).toCLM =
      ⟪gradient (fun y' ↦ sharpScalar g (valleyPoint 0 y')) y₀, δy⟫_ℝ •
        ContinuousLinearMap.id ℝ X := by
  rw [sharpHessianDerivY_apply_eq_inner_gradY_sharpScalar hdim hg y₀ δy,
    SymmetricFrobenius.toCLM_smul, SymmetricFrobenius.toCLM_id]

/-- Codimension-one adjoint identity (`notes.tex:765`):
`(sharpHessianDerivY g 0 y₀).adjoint (SymmetricFrobenius.rankOneSelf x₁) = ‖x₁‖ ^ 2 • ∇_y S(0, y₀)`.
-/
theorem adjoint_sharpHessianDerivY_rankOneSelf {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] (hdim : Module.finrank ℝ X = 1)
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {g : ValleySpace X Y → ℝ} (hg : ContDiff ℝ 3 g) (y₀ : Y) (x₁ : X) :
    (sharpHessianDerivY g 0 y₀).adjoint (SymmetricFrobenius.rankOneSelf x₁) =
      ‖x₁‖ ^ 2 • gradient (fun y' ↦ sharpScalar g (valleyPoint 0 y')) y₀ := by
  rw [rankOneSelf_eq_norm_sq_smul_id_of_finrank_eq_one hdim x₁, map_smul]
  congr 1
  refine ext_inner_right ℝ fun δy ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ← innerSL_apply_apply,
    ← SymmetricFrobenius.traceCLM_def, sharpHessianDerivY_apply_eq_inner_gradY_sharpScalar
      hdim hg y₀ δy]
  have htr : SymmetricFrobenius.traceCLM (SymmetricFrobenius.id X) = 1 := by
    obtain ⟨e, he⟩ := exists_norm_eq_one_of_finrank_eq_one hdim
    have hid := SymmetricFrobenius.traceCLM_rankOneSelf e
    rwa [rankOneSelf_eq_norm_sq_smul_id_of_finrank_eq_one hdim e, he, one_pow, one_smul] at hid
  rw [map_smul, htr, smul_eq_mul, mul_one]

end CodimOneBridge

/-! ### 2. Result 5.1 and Repaired Periodicity (`notes.tex:481`) -/

section ResultCodimOne

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private theorem differentiable_valleyY_z₀' {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂) :
    Differentiable ℝ (fun s ↦ valleyY (z₀ 0 0 s)) :=
  (contDiff_valleyY'.comp ((he.contDiff_z₀ 0).comp
    (contDiff_const.prodMk contDiff_id))).differentiable (by norm_num)

private theorem differentiable_valleyY_z₁' {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (t₁ : ℕ) (t₃ : ℝ) : Differentiable ℝ (fun s ↦ valleyY (z₁ t₁ s t₃)) :=
  (contDiff_valleyY'.comp ((he.contDiff_z₁ t₁).comp
    (contDiff_id.prodMk (contDiff_const (c := t₃))))).differentiable one_ne_zero

private theorem differentiable_valleyX_z₁' {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (t₁ : ℕ) (t₃ : ℝ) : Differentiable ℝ (fun s ↦ valleyX (z₁ t₁ s t₃)) :=
  (contDiff_valleyX'.comp ((he.contDiff_z₁ t₁).comp
    (contDiff_id.prodMk (contDiff_const (c := t₃))))).differentiable one_ne_zero

private theorem clm_partialT2_diff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {φ : ℝ → ℝ → E} {t₂ t₃ : ℝ}
    (hφ : DifferentiableAt ℝ (fun s ↦ φ s t₃) t₂) :
    L (partialT2 φ t₂ t₃) = partialT2 (fun u v ↦ L (φ u v)) t₂ t₃ := by
  rw [partialT2_def, partialT2_def]
  exact ((L.hasFDerivAt (x := φ t₂ t₃)).comp_hasDerivAt t₂ hφ.hasDerivAt).deriv.symm

private theorem isBounded_range_clm {ι Z E : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (L : Z →L[ℝ] E) {φ : ι → Z}
    (hbdd : Bornology.IsBounded (Set.range φ)) :
    Bornology.IsBounded (Set.range fun k : ι ↦ L (φ k)) :=
  (L.lipschitzWith.isBounded_image hbdd).subset fun _ ⟨k, hk⟩ ↦
    ⟨φ k, Set.mem_range_self k, hk⟩

private theorem codimOne_order_half_closedForm (hdim : Module.finrank ℝ X = 1)
    {g h : ValleySpace X Y → ℝ} {η : ℝ} {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y}
    (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y)
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    valleyX (z₁ t₁ t₂ t₃) =
      (1 - η * sharpScalar g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))) ^ t₁ •
        valleyX (z₁ 0 t₂ t₃) := by
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  induction t₁ with
  | zero => rw [pow_zero, one_smul]
  | succ k ih =>
    have hstep := order_half_sharp_eq hg hh hV he hx₀ k t₂ t₃
    rw [discreteDiff_apply, sub_eq_iff_eq_add,
      sharpHessianOp_eq_sharpScalar_smul_id hdim hg2] at hstep
    rw [hstep, ih, smul_apply, ContinuousLinearMap.id_apply, smul_smul, smul_smul, ← add_smul,
      pow_succ']
    congr 1; ring

/-- Result 5.1(i) in the relative interior: when
$\eta S(0, y_0(t_3)) < 2$, $x_1(t_1, t_2, t_3) \to 0$ as $t_1 \to +\infty$ and
$\partial_{t_3} y_0(t_3) = -\eta \nabla_y h(0, y_0(t_3))$. -/
theorem codimOne_interior (hdim : Module.finrank ℝ X = 1)
    {g h : ValleySpace X Y → ℝ} {η : ℝ} {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y}
    (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    {t₃ : ℝ} (hlt : η * sharpScalar g (valleyPoint 0 (valleyY (z₀ 0 0 t₃))) < 2) :
    (∀ t₂ : ℝ, Tendsto (fun t₁ : ℕ ↦ valleyX (z₁ t₁ t₂ t₃)) atTop (𝓝 0)) ∧
      deriv (fun s ↦ valleyY (z₀ 0 0 s)) t₃ = -η • gradY h 0 (valleyY (z₀ 0 0 t₃)) := by
  set y₀ := fun s ↦ valleyY (z₀ 0 0 s)
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have hS_pos : 0 < sharpScalar g (valleyPoint 0 (y₀ t₃)) :=
    (isStrictlyPositive_sharpHessianOp_iff_sharpScalar_pos hdim hg2 _).mp (hsp t₃)
  have hnorm : ‖1 - η * sharpScalar g (valleyPoint 0 (y₀ t₃))‖ < 1 := by
    have hprod : 0 < η * sharpScalar g (valleyPoint 0 (y₀ t₃)) := mul_pos hη hS_pos
    rw [Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  have hx_tendsto : ∀ t₂ : ℝ, Tendsto (fun t₁ : ℕ ↦ valleyX (z₁ t₁ t₂ t₃)) atTop (𝓝 0) :=
    fun t₂ ↦ by
    rw [show (fun t₁ : ℕ ↦ valleyX (z₁ t₁ t₂ t₃)) = fun t₁ ↦
        (1 - η * sharpScalar g (valleyPoint 0 (y₀ t₃))) ^ t₁ • valleyX (z₁ 0 t₂ t₃) from
      funext fun t₁ ↦ codimOne_order_half_closedForm hdim hg hh hV he hx₀ t₁ t₂ t₃]
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm).smul_const (valleyX (z₁ 0 t₂ t₃))
  let c : Y := -(deriv y₀ t₃ + η • gradY h 0 (y₀ t₃))
  have hc_t₂ : ∀ t₂ : ℝ, deriv (fun s ↦ valleyY (z₁ 0 s t₃)) t₂ = c := fun t₂ ↦ by
    have hrank_zero : Tendsto
        (fun t₁ : ℕ ↦ SymmetricFrobenius.rankOneSelf (valleyX (z₁ t₁ t₂ t₃))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]; simp_rw [SymmetricFrobenius.norm_rankOneSelf]
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mp (hx_tendsto t₂)).pow 2
    have hlim : Tendsto (discreteDiff fun k ↦ valleyY (z₂ k t₂ t₃)) atTop
        (𝓝 (c - partialT2 (fun u v ↦ valleyY (z₁ 0 u v)) t₂ t₃)) := by
      rw [show discreteDiff (fun k ↦ valleyY (z₂ k t₂ t₃)) = fun k ↦
          (c - partialT2 (fun u v ↦ valleyY (z₁ 0 u v)) t₂ t₃) - (η * 2⁻¹) •
            (sharpHessianDerivY g 0 (y₀ t₃)).adjoint
              (SymmetricFrobenius.rankOneSelf (valleyX (z₁ k t₂ t₃))) from funext fun k ↦ by
        have ho := order_one_valley_eq hg hh hV he hx₀ k t₂ t₃
        have ho' : discreteDiff (fun m ↦ valleyY (z₂ m t₂ t₃)) k +
            (partialT2 (fun u v ↦ valleyY (z₁ 0 u v)) t₂ t₃ + deriv y₀ t₃) = -η • ((2⁻¹ : ℝ) •
              (sharpHessianDerivY g 0 (y₀ t₃)).adjoint
                (SymmetricFrobenius.rankOneSelf (valleyX (z₁ k t₂ t₃))) + gradY h 0 (y₀ t₃)) := by
          dsimp only [y₀]; rw [← add_assoc]; exact ho
        rw [eq_sub_of_add_eq ho']; simp only [c, y₀]; module]
      have herr : Tendsto (fun k ↦ (η * 2⁻¹) • (sharpHessianDerivY g 0 (y₀ t₃)).adjoint
          (SymmetricFrobenius.rankOneSelf (valleyX (z₁ k t₂ t₃)))) atTop (𝓝 0) := by
        simpa using (((sharpHessianDerivY g 0 (y₀ t₃)).adjoint.continuous.tendsto 0).comp
          hrank_zero).const_smul (η * 2⁻¹)
      simpa using tendsto_const_nhds.sub herr
    have h0 := eq_zero_of_tendsto_discreteDiff_of_isBounded hlim (by
      simpa [valleySnd_apply] using isBounded_range_clm (valleySnd X Y) (he.isBounded_t₁_z₂ t₂ t₃))
    rw [sub_eq_zero, partialT2_def] at h0; exact h0.symm
  have hc0 : c = 0 := tendsto_nhds_unique
    ((hasErgodicAverage_iff _ _).mp (hasErgodicAverage_const c))
    ((hasErgodicAverage_iff _ _).mp (hasErgodicAverage_deriv_zero_of_isBounded
      (fun s ↦ hc_t₂ s ▸ (differentiable_valleyY_z₁' he 0 t₃ s).hasDerivAt) continuous_const (by
        simpa [valleySnd_apply] using
          isBounded_range_clm (valleySnd X Y) (he.isBounded_t₂_z₁ 0 t₃))))
  dsimp only [c] at hc0; rw [neg_eq_zero] at hc0
  exact ⟨hx_tendsto, by dsimp only [y₀] at hc0; rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hc0⟩

/-- At the edge of stability ($\eta S(0, y_0(t_3)) = 2$), the central-flow velocity is orthogonal
to $\nabla_y S(0, y_0(t_3))$ (`notes.tex:818`). -/
theorem codimOne_inner_deriv_y₀_gradY_sharpScalar_eq_zero {g h : ValleySpace X Y → ℝ}
    {η : ℝ} {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (hdim : Module.finrank ℝ X = 1)
    (hg : ContDiff ℝ 3 g) (hη : 0 < η) (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η)
    {t₃ : ℝ} (heos : η * sharpScalar g (valleyPoint 0 (valleyY (z₀ 0 0 t₃))) = 2) :
    ⟪deriv (fun s ↦ valleyY (z₀ 0 0 s)) t₃,
        gradient (fun y' ↦ sharpScalar g (valleyPoint 0 y')) (valleyY (z₀ 0 0 t₃))⟫_ℝ = 0 := by
  let y₀ := fun s ↦ valleyY (z₀ 0 0 s)
  have hcomp : HasDerivAt (fun s : ℝ ↦ η * sharpScalar g (valleyPoint 0 (y₀ s)))
      (η * ⟪gradient (fun y' ↦ sharpScalar g (valleyPoint 0 y')) (y₀ t₃), deriv y₀ t₃⟫_ℝ) t₃ := by
    have hfd := (((contDiff_sharpScalar_valleyPoint_zero (X := X) (Y := Y) hg).differentiable
      one_ne_zero (y₀ t₃)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t₃
      (differentiable_valleyY_z₀' he t₃).hasDerivAt).const_mul η
    simpa only [Function.comp_def, toDual_apply_apply] using hfd
  have hmax : IsLocalMax (fun s : ℝ ↦ η * sharpScalar g (valleyPoint 0 (y₀ s))) t₃ :=
    Eventually.of_forall fun s ↦ ((smul_sharpHessianOp_le_two_iff hdim (hg.of_le (by norm_num)) η
      _).mp ((mem_stableValley_iff g η _).mp (hstable 0 0 s)).2).trans_eq heos.symm
  rw [real_inner_comm]; exact (mul_eq_zero.mp (hmax.hasDerivAt_eq_zero hcomp)).resolve_left hη.ne'

/-- Edge-of-stability dynamics in Result 5.1 (`notes.tex:469-476, 789-822`): alternating profile
$x_1 = (-1)^{t_1} a_1 e$, $\langle \partial_{t_3} y_0, \nabla_y S \rangle = 0$, the exact
valley balance equation Eq. (B.7), and the self-stabilization ODEs
Eq. (5.1) for $(a_1, u_1)$. -/
theorem codimOne_eos (hdim : Module.finrank ℝ X = 1) {e : X} (he_norm : ‖e‖ = 1)
    {g h : ValleySpace X Y → ℝ} {η : ℝ} {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y}
    (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η)
    {t₃ : ℝ} (heos : η * sharpScalar g (valleyPoint 0 (valleyY (z₀ 0 0 t₃))) = 2) :
    let y₀ := fun s ↦ valleyY (z₀ 0 0 s)
    let gradS := gradient (fun y' ↦ sharpScalar g (valleyPoint 0 y')) (y₀ t₃)
    let a₁ : ℝ → ℝ → ℝ := fun u v ↦ ⟪valleyX (z₁ 0 u v), e⟫_ℝ
    let u₁ : ℝ → ℝ → ℝ := fun u v ↦
      ⟪valleyY (z₁ 0 u v), gradient (fun y' ↦ sharpScalar g (valleyPoint 0 y')) (y₀ v)⟫_ℝ
    (∀ (t₁ : ℕ) (t₂ : ℝ), valleyX (z₁ t₁ t₂ t₃) = (-1 : ℝ) ^ t₁ • (a₁ t₂ t₃ • e)) ∧
      ⟪deriv y₀ t₃, gradS⟫_ℝ = 0 ∧
      (∀ t₂ : ℝ, deriv (fun s ↦ valleyY (z₁ 0 s t₃)) t₂ + deriv y₀ t₃ =
        -η • ((a₁ t₂ t₃ ^ 2 / 2) • gradS + gradY h 0 (y₀ t₃))) ∧
      (∀ t₂ : ℝ, HasDerivAt (fun s ↦ a₁ s t₃) (η * a₁ t₂ t₃ * u₁ t₂ t₃) t₂) ∧
      (∀ t₂ : ℝ, HasDerivAt (fun s ↦ u₁ s t₃)
        (-η * (⟪gradY h 0 (y₀ t₃), gradS⟫_ℝ + ‖gradS‖ ^ 2 * a₁ t₂ t₃ ^ 2 / 2)) t₂) := by
  intro y₀ gradS a₁ u₁
  have hx₁_alt : ∀ (t₁ : ℕ) (t₂ : ℝ),
      valleyX (z₁ t₁ t₂ t₃) = (-1 : ℝ) ^ t₁ • (a₁ t₂ t₃ • e) := fun t₁ t₂ ↦ by
    have hf := codimOne_order_half_closedForm hdim hg hh hV he hx₀ t₁ t₂ t₃
    have hx0 : valleyX (z₁ 0 t₂ t₃) = a₁ t₂ t₃ • e :=
      eq_inner_smul_of_finrank_eq_one hdim he_norm _
    rw [heos] at hf; rw [hf, hx0]; norm_num
  have hdy₀_orth : ⟪deriv y₀ t₃, gradS⟫_ℝ = 0 :=
    codimOne_inner_deriv_y₀_gradY_sharpScalar_eq_zero hdim hg hη he hstable heos
  have ha₁_diff : Differentiable ℝ (fun s ↦ a₁ s t₃) := fun s ↦ by
    rw [show (fun r ↦ a₁ r t₃) = fun r ↦ innerSL ℝ e (valleyX (z₁ 0 r t₃)) from
      funext fun _ ↦ real_inner_comm _ _]
    exact ((innerSL ℝ e).hasFDerivAt.comp_hasDerivAt s
      (differentiable_valleyX_z₁' he 0 t₃ s).hasDerivAt).differentiableAt
  have ha₁_ode : ∀ t₂ : ℝ, HasDerivAt (fun s ↦ a₁ s t₃) (η * a₁ t₂ t₃ * u₁ t₂ t₃) t₂ := fun t₂ ↦ by
    let L_e : X →L[ℝ] ℝ := innerSL ℝ e
    let φ : ℕ → ℝ := fun k ↦ L_e (valleyX (z₂ k t₂ t₃))
    let α : ℝ := -η * ((2⁻¹ : ℝ) * a₁ t₂ t₃ ^ 2 *
        ⟪(sharpHessianDerivX g 0 (y₀ t₃) e).toCLM e, e⟫_ℝ + ⟪gradX h 0 (y₀ t₃), e⟫_ℝ)
    let β : ℝ := deriv (fun s ↦ a₁ s t₃) t₂ - η * a₁ t₂ t₃ * u₁ t₂ t₃
    have hsec : ∀ k : ℕ, discreteDiff φ k + 2 * φ k = α + β * (-1 : ℝ) ^ k := fun k ↦ by
      have hone := congrArg L_e (order_one_sharp_eq hg hh hV he hx₀ k t₂ t₃)
      have hp2_x1 : L_e (partialT2 (fun u v ↦ valleyX (z₁ k u v)) t₂ t₃) =
          (-1 : ℝ) ^ k * deriv (fun s ↦ a₁ s t₃) t₂ := by
        rw [clm_partialT2_diff L_e (differentiable_valleyX_z₁' he k t₃ t₂), partialT2_def,
          show (fun s ↦ L_e (valleyX (z₁ k s t₃))) = fun s ↦ (-1 : ℝ) ^ k * a₁ s t₃ from
            funext fun s ↦ by simp only [L_e, innerSL_apply_apply, hx₁_alt k s,
              real_inner_smul_right, real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one]]
        exact ((ha₁_diff t₂).hasDerivAt.const_mul ((-1 : ℝ) ^ k)).deriv
      have hp2_dx1 : L_e (partialT2 (fun u v ↦ discreteDiff (fun m ↦ valleyX (z₁ m u v)) k) t₂ t₃) =
          (-2 * (-1 : ℝ) ^ k) * deriv (fun s ↦ a₁ s t₃) t₂ := by
        have hd : DifferentiableAt ℝ (fun s ↦ discreteDiff (fun m ↦ valleyX (z₁ m s t₃)) k) t₂ := by
          simp_rw [discreteDiff_apply]
          exact (differentiable_valleyX_z₁' he (k + 1) t₃ t₂).sub
            (differentiable_valleyX_z₁' he k t₃ t₂)
        rw [clm_partialT2_diff L_e hd, partialT2_def,
          show (fun s ↦ L_e (discreteDiff (fun m ↦ valleyX (z₁ m s t₃)) k)) =
            fun s ↦ (-2 * (-1 : ℝ) ^ k) * a₁ s t₃ from funext fun s ↦ by
              simp only [L_e, innerSL_apply_apply, discreteDiff_apply, map_sub, hx₁_alt (k + 1) s,
                hx₁_alt k s, real_inner_smul_right, real_inner_self_eq_norm_sq, he_norm, one_pow,
                mul_one, pow_succ]; ring]
        exact ((ha₁_diff t₂).hasDerivAt.const_mul (-2 * (-1 : ℝ) ^ k)).deriv
      have hdd : L_e (discreteDiff (fun m ↦ valleyX (z₂ m t₂ t₃)) k) = discreteDiff φ k := by
        simp [φ, discreteDiff_apply, map_sub]
      have hS_x₂ : L_e (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))
          (valleyX (z₂ k t₂ t₃))) = sharpScalar g (valleyPoint 0 (y₀ t₃)) * φ k := by
        rw [sharpHessianOp_eq_sharpScalar_smul_id hdim (hg.of_le (by norm_num)), smul_apply,
          ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
      have hDx : L_e ((sharpHessianDerivX g 0 (valleyY (z₀ 0 0 t₃))
          (valleyX (z₁ k t₂ t₃))).toCLM (valleyX (z₁ k t₂ t₃))) =
          a₁ t₂ t₃ ^ 2 * ⟪(sharpHessianDerivX g 0 (y₀ t₃) e).toCLM e, e⟫_ℝ := by
        change L_e ((sharpHessianDerivX g 0 (y₀ t₃) (valleyX (z₁ k t₂ t₃))).toCLM
          (valleyX (z₁ k t₂ t₃))) = _
        rw [hx₁_alt k t₂, smul_smul, map_smul (sharpHessianDerivX g 0 (y₀ t₃)),
          SymmetricFrobenius.toCLM_smul, smul_apply,
          map_smul ((sharpHessianDerivX g 0 (y₀ t₃) e).toCLM), L_e.map_smul, L_e.map_smul,
          smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, mul_pow,
          show ((-1 : ℝ) ^ k) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num, one_mul]
        simp only [L_e, innerSL_apply_apply, real_inner_comm]
      have hDy : L_e ((sharpHessianDerivY g 0 (valleyY (z₀ 0 0 t₃))
          (valleyY (z₁ 0 t₂ t₃))).toCLM (valleyX (z₁ k t₂ t₃))) =
          (-1 : ℝ) ^ k * (a₁ t₂ t₃ * u₁ t₂ t₃) := by
        change L_e ((sharpHessianDerivY g 0 (y₀ t₃) (valleyY (z₁ 0 t₂ t₃))).toCLM
          (valleyX (z₁ k t₂ t₃))) = _
        rw [toCLM_sharpHessianDerivY_apply hdim hg, smul_apply, ContinuousLinearMap.id_apply,
          hx₁_alt k t₂, smul_smul, map_smul, L_e.map_smul, smul_eq_mul]
        simp only [L_e, innerSL_apply_apply, real_inner_self_eq_norm_sq, he_norm, one_pow, u₁, y₀]
        rw [real_inner_comm (valleyY (z₁ 0 t₂ t₃))]; ring
      have hη_S : η * (sharpScalar g (valleyPoint 0 (y₀ t₃)) * φ k) = 2 * φ k := by
        rw [← mul_assoc, heos]
      have hle : L_e (gradX h 0 (valleyY (z₀ 0 0 t₃))) = ⟪gradX h 0 (y₀ t₃), e⟫_ℝ := by
        simp [L_e, y₀, real_inner_comm]
      simp only [map_add, map_smul, hdd, hp2_x1, hp2_dx1, hS_x₂, hDx, hDy, hle, smul_eq_mul] at hone
      dsimp only [α, β]; linear_combination hone - hη_S * (-1 : ℝ) ^ 0
    have hβ := beta_eq_zero_of_isBounded_secular hsec (by
      simpa [φ, valleyFst_apply] using
        isBounded_range_clm (L_e.comp (valleyFst X Y)) (he.isBounded_t₁_z₂ t₂ t₃))
    exact (ha₁_diff t₂).hasDerivAt.congr_deriv (sub_eq_zero.mp hβ)
  have hy_bal : ∀ t₂ : ℝ, deriv (fun s ↦ valleyY (z₁ 0 s t₃)) t₂ + deriv y₀ t₃ =
      -η • ((a₁ t₂ t₃ ^ 2 / 2) • gradS + gradY h 0 (y₀ t₃)) := fun t₂ ↦ by
    have hconst : ∀ k : ℕ, discreteDiff (fun m ↦ valleyY (z₂ m t₂ t₃)) k =
        -(partialT2 (fun u v ↦ valleyY (z₁ 0 u v)) t₂ t₃ + deriv y₀ t₃ +
          η • ((a₁ t₂ t₃ ^ 2 / 2) • gradS + gradY h 0 (y₀ t₃))) := fun k ↦ by
      have ho := order_one_valley_eq hg hh hV he hx₀ k t₂ t₃
      have hnorm_sq : ‖valleyX (z₁ k t₂ t₃)‖ ^ 2 = a₁ t₂ t₃ ^ 2 := by
        rw [hx₁_alt k t₂, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he_norm,
          mul_one, abs_pow, abs_neg, abs_one, one_pow, one_mul, sq_abs]
      have ho' : discreteDiff (fun m ↦ valleyY (z₂ m t₂ t₃)) k +
          (partialT2 (fun u v ↦ valleyY (z₁ 0 u v)) t₂ t₃ + deriv y₀ t₃) =
          -η • ((a₁ t₂ t₃ ^ 2 / 2) • gradS + gradY h 0 (y₀ t₃)) := by
        rw [adjoint_sharpHessianDerivY_rankOneSelf hdim hg, hnorm_sq, smul_smul,
          show (2⁻¹ : ℝ) * a₁ t₂ t₃ ^ 2 = a₁ t₂ t₃ ^ 2 / 2 by ring] at ho
        dsimp only [y₀, gradS]; rw [← add_assoc]; exact ho
      rw [eq_sub_of_add_eq ho']; module
    have h0 := eq_zero_of_discreteDiff_eq_const_of_isBounded hconst (by
      simpa [valleySnd_apply] using isBounded_range_clm (valleySnd X Y) (he.isBounded_t₁_z₂ t₂ t₃))
    rw [neg_eq_zero, partialT2_def] at h0
    have h0' := eq_neg_of_add_eq_zero_left h0; rwa [← neg_smul] at h0'
  have hu₁_ode : ∀ t₂ : ℝ, HasDerivAt (fun s ↦ u₁ s t₃)
      (-η * (⟪gradY h 0 (y₀ t₃), gradS⟫_ℝ + ‖gradS‖ ^ 2 * a₁ t₂ t₃ ^ 2 / 2)) t₂ := fun t₂ ↦ by
    have hd : HasDerivAt (fun s ↦ u₁ s t₃)
        ⟪deriv (fun s ↦ valleyY (z₁ 0 s t₃)) t₂, gradS⟫_ℝ t₂ := by
      simpa only [u₁, y₀, Function.comp_def, innerSL_apply_apply, real_inner_comm] using
        (innerSL ℝ gradS).hasFDerivAt.comp_hasDerivAt t₂
          (differentiable_valleyY_z₁' he 0 t₃ t₂).hasDerivAt
    have hbal := congrArg (fun v : Y ↦ ⟪v, gradS⟫_ℝ) (hy_bal t₂)
    rw [inner_add_left, hdy₀_orth, add_zero, neg_smul, inner_neg_left, inner_smul_left,
      RCLike.conj_to_real, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq] at hbal
    exact hd.congr_deriv (by linarith)
  exact ⟨hx₁_alt, hdy₀_orth, hy_bal, ha₁_ode, hu₁_ode⟩

private theorem codimOne_hasErgodicAverage_aux (hdim : Module.finrank ℝ X = 1) {e : X}
    (he_norm : ‖e‖ = 1) {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η)
    {t₃ : ℝ} (heos : η * sharpScalar g (valleyPoint 0 (valleyY (z₀ 0 0 t₃))) = 2) :
    let y₀ := fun s ↦ valleyY (z₀ 0 0 s)
    let gradS := gradient (fun y' ↦ sharpScalar g (valleyPoint 0 y')) (y₀ t₃)
    let L : ℝ →L[ℝ] Y :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) ((η / 2) • gradS)
    let φ : ℝ → ℝ := fun s ↦ ⟪valleyX (z₁ 0 s t₃), e⟫_ℝ ^ 2
    Continuous φ ∧ HasErgodicAverage (L ∘ φ) (-(deriv y₀ t₃ + η • gradY h 0 (y₀ t₃))) := by
  intro y₀ gradS L φ
  have heos_res := codimOne_eos hdim he_norm hg hh hV hη he hx₀ hstable heos
  let c₀ : Y := -(deriv y₀ t₃ + η • gradY h 0 (y₀ t₃))
  have hφ_cont : Continuous φ := by
    rw [show φ = fun s ↦ (innerSL ℝ e (valleyX (z₁ 0 s t₃))) ^ 2 from
      funext fun s ↦ by simp only [φ, innerSL_apply_apply, real_inner_comm]]
    exact ((innerSL ℝ e).continuous.comp ((contDiff_valleyX' (n := 1)).continuous.comp
      ((he.contDiff_z₁ 0).continuous.comp
        (continuous_id.prodMk (continuous_const (y := t₃)))))).pow 2
  have hF_deriv : ∀ s : ℝ, HasDerivAt (fun r ↦ valleyY (z₁ 0 r t₃)) (c₀ - L (φ s)) s := fun s ↦ by
    have hderiv_eq : deriv (fun r ↦ valleyY (z₁ 0 r t₃)) s = c₀ - L (φ s) := by
      dsimp only [c₀, L, φ]
      rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        eq_sub_of_add_eq (heos_res.2.2.1 s)]
      module
    exact hderiv_eq ▸ (differentiable_valleyY_z₁' he 0 t₃ s).hasDerivAt
  refine ⟨hφ_cont, ?_⟩
  have hsub := (hasErgodicAverage_const c₀).sub continuous_const
    (continuous_const.sub (L.continuous.comp hφ_cont)) (hasErgodicAverage_deriv_zero_of_isBounded
      hF_deriv (continuous_const.sub (L.continuous.comp hφ_cont)) (by
        simpa [valleySnd_apply] using
          isBounded_range_clm (valleySnd X Y) (he.isBounded_t₂_z₁ 0 t₃)))
  rw [hasErgodicAverage_iff, sub_zero] at hsub; rw [hasErgodicAverage_iff]
  refine hsub.congr fun T ↦ ?_; congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp only [c₀, Function.comp_def, Pi.sub_apply]; abel

/-- Central flow equation from an ergodic average $\langle a_1^2 \rangle_{t_2} = \sigma^2$
at the edge of stability (`notes.tex:477, 828`). -/
theorem codimOne_centralFlow_of_hasErgodicAverage (hdim : Module.finrank ℝ X = 1)
    {e : X} (he_norm : ‖e‖ = 1) {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η)
    {t₃ sigmaSq : ℝ} (heos : η * sharpScalar g (valleyPoint 0 (valleyY (z₀ 0 0 t₃))) = 2)
    (herg : HasErgodicAverage (fun s ↦ ⟪valleyX (z₁ 0 s t₃), e⟫_ℝ ^ 2) sigmaSq) :
    let y₀ := fun s ↦ valleyY (z₀ 0 0 s)
    let gradS := gradient (fun y' ↦ sharpScalar g (valleyPoint 0 y')) (y₀ t₃)
    deriv y₀ t₃ = -η • (gradY h 0 (y₀ t₃) + (sigmaSq / 2) • gradS) := by
  intro y₀ gradS
  obtain ⟨hφ_cont, havg1⟩ :=
    codimOne_hasErgodicAverage_aux hdim he_norm hg hh hV hη he hx₀ hstable heos
  let L : ℝ →L[ℝ] Y := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) ((η / 2) • gradS)
  have heq := tendsto_nhds_unique ((hasErgodicAverage_iff _ _).mp havg1)
    ((hasErgodicAverage_iff _ _).mp (ContinuousLinearMap.hasErgodicAverage_comp L hφ_cont herg))
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_smul] at heq
  calc deriv y₀ t₃ = -(-(deriv y₀ t₃ + η • gradY h 0 (y₀ t₃)) + η • gradY h 0 (y₀ t₃)) := by module
    _ = -((sigmaSq * (η / 2)) • gradS + η • gradY h 0 (y₀ t₃)) := by rw [heq]
    _ = -η • (gradY h 0 (y₀ t₃) + (sigmaSq / 2) • gradS) := by module

/-- Unconditional Result 5.1: existence of a nonnegative Lagrange
multiplier $\sigma^2 : \mathbb{R} \to \mathbb{R}$ satisfying complementarity slackness and the
constrained central flow ODE without assuming periodicity of $(a_1, u_1)$. -/
theorem codimOne_centralFlow_exists (hdim : Module.finrank ℝ X = 1)
    {g h : ValleySpace X Y → ℝ} {η : ℝ} {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y}
    (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η) :
    let y₀ := fun t₃ ↦ valleyY (z₀ 0 0 t₃)
    ∃ sigmaSq : ℝ → ℝ, ∀ t₃ : ℝ, 0 ≤ sigmaSq t₃ ∧
      (sigmaSq t₃ = 0 ∨ η * sharpScalar g (valleyPoint 0 (y₀ t₃)) = 2) ∧
      deriv y₀ t₃ = -η • (gradY h 0 (y₀ t₃) +
        (sigmaSq t₃ / 2) • gradient (fun y' ↦ sharpScalar g (valleyPoint 0 y')) (y₀ t₃)) := by
  intro y₀
  obtain ⟨e, he_norm⟩ := exists_norm_eq_one_of_finrank_eq_one hdim
  suffices hfor : ∀ t₃ : ℝ, ∃ m : ℝ, 0 ≤ m ∧
      (m = 0 ∨ η * sharpScalar g (valleyPoint 0 (y₀ t₃)) = 2) ∧ deriv y₀ t₃ = -η •
      (gradY h 0 (y₀ t₃) + (m / 2) • gradient (fun y' ↦ sharpScalar g (valleyPoint 0 y')) (y₀ t₃))
    from ⟨fun t₃ ↦ (hfor t₃).choose, fun t₃ ↦ (hfor t₃).choose_spec⟩
  intro t₃
  have hle : η * sharpScalar g (valleyPoint 0 (y₀ t₃)) ≤ 2 :=
    (smul_sharpHessianOp_le_two_iff hdim (hg.of_le (by norm_num)) η _).mp
      ((mem_stableValley_iff g η _).mp (hstable 0 0 t₃)).2
  rcases lt_or_eq_of_le hle with hlt | heos
  · exact ⟨0, le_rfl, Or.inl rfl, by
      simpa using (codimOne_interior hdim hg hh hV hη hsp he hx₀ hlt).2⟩
  · let gradS := gradient (fun y' ↦ sharpScalar g (valleyPoint 0 y')) (y₀ t₃)
    let a₁ : ℝ → ℝ := fun s ↦ ⟪valleyX (z₁ 0 s t₃), e⟫_ℝ
    obtain ⟨hφ_cont, havg⟩ :=
      codimOne_hasErgodicAverage_aux hdim he_norm hg hh hV hη he hx₀ hstable heos
    have ha₁_bdd : Bornology.IsBounded (Set.range a₁) := by
      rw [show a₁ = fun s ↦ innerSL ℝ e (valleyX (z₁ 0 s t₃)) from
        funext fun _ ↦ real_inner_comm _ _]
      simpa [valleyFst_apply] using
        isBounded_range_clm ((innerSL ℝ e).comp (valleyFst X Y)) (he.isBounded_t₂_z₁ 0 t₃)
    have hφ_bdd : Bornology.IsBounded ((fun s ↦ a₁ s ^ 2) '' Set.Ici 0) := by
      obtain ⟨M, hM⟩ := ha₁_bdd.exists_pos_norm_le
      refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨M ^ 2, ?_⟩
      rintro _ ⟨s, _, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (by simpa [Real.norm_eq_abs] using hM.2 (a₁ s) (Set.mem_range_self s)) 2
    obtain ⟨u, m, hm_mem, hu_top, _, hu_lim⟩ :=
      exists_seq_tendsto_cesaro_integral_mem_of_isBounded (convex_Ici (0 : ℝ)) isClosed_Ici
        hφ_cont hφ_bdd fun s _ ↦ sq_nonneg (a₁ s)
    have heq := havg.eq_map_of_tendsto_cesaro_subseq hφ_cont hu_top hu_lim
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_smul] at heq
    refine ⟨m, hm_mem, Or.inr heos, ?_⟩
    calc deriv y₀ t₃ = -(-(deriv y₀ t₃ + η • gradY h 0 (y₀ t₃)) + η • gradY h 0 (y₀ t₃)) := by
          module
      _ = -((m * (η / 2)) • gradS + η • gradY h 0 (y₀ t₃)) := by rw [heq]
      _ = -η • (gradY h 0 (y₀ t₃) + (m / 2) • gradS) := by module

/-- Complete unconditional **Result 5.1** (`notes.tex:460-479`):
timescale decoupling, interior central flow, edge-of-stability self-stabilization ODEs, and
unconditional Lagrange multiplier existence. -/
theorem result_codimOne (hdim : Module.finrank ℝ X = 1) {e : X} (he_norm : ‖e‖ = 1)
    {g h : ValleySpace X Y → ℝ} {η : ℝ} {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y}
    (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η) :
    let y₀ := fun t₃ ↦ valleyY (z₀ 0 0 t₃)
    let y₁ := fun t₂ t₃ ↦ valleyY (z₁ 0 t₂ t₃)
    let gradS := fun y ↦ gradient (fun y' ↦ sharpScalar g (valleyPoint 0 y')) y
    let a₁ := fun t₂ t₃ ↦ ⟪valleyX (z₁ 0 t₂ t₃), e⟫_ℝ
    let u₁ := fun t₂ t₃ ↦ ⟪y₁ t₂ t₃, gradS (y₀ t₃)⟫_ℝ
    (∀ t₁ t₂ t₃, valleyY (z₀ t₁ t₂ t₃) = y₀ t₃) ∧
      (∀ t₁ t₂ t₃, valleyY (z₁ t₁ t₂ t₃) = y₁ t₂ t₃) ∧
      (∃ sigmaSq : ℝ → ℝ, ∀ t₃ : ℝ, 0 ≤ sigmaSq t₃ ∧
        (sigmaSq t₃ = 0 ∨ η * sharpScalar g (valleyPoint 0 (y₀ t₃)) = 2) ∧
        deriv y₀ t₃ = -η • (gradY h 0 (y₀ t₃) + (sigmaSq t₃ / 2) • gradS (y₀ t₃))) ∧
      (∀ t₃, η * sharpScalar g (valleyPoint 0 (y₀ t₃)) < 2 →
        (∀ t₂ : ℝ, Tendsto (fun t₁ : ℕ ↦ valleyX (z₁ t₁ t₂ t₃)) atTop (𝓝 0)) ∧
          deriv y₀ t₃ = -η • gradY h 0 (y₀ t₃)) ∧
      (∀ t₃, η * sharpScalar g (valleyPoint 0 (y₀ t₃)) = 2 →
        (∀ (t₁ : ℕ) (t₂ : ℝ), valleyX (z₁ t₁ t₂ t₃) = (-1 : ℝ) ^ t₁ • (a₁ t₂ t₃ • e)) ∧
          ⟪deriv y₀ t₃, gradS (y₀ t₃)⟫_ℝ = 0 ∧
          (∀ t₂ : ℝ, HasDerivAt (fun s ↦ a₁ s t₃) (η * a₁ t₂ t₃ * u₁ t₂ t₃) t₂) ∧
          (∀ t₂ : ℝ, HasDerivAt (fun s ↦ u₁ s t₃)
            (-η * (⟪gradY h 0 (y₀ t₃), gradS (y₀ t₃)⟫_ℝ +
              ‖gradS (y₀ t₃)‖ ^ 2 * a₁ t₂ t₃ ^ 2 / 2)) t₂)) := by
  refine ⟨fun t₁ t₂ t₃ ↦ valleyY_z₀_eq_of_isMultiscaleExpansion2 hg hh hV he hx₀ t₁ t₂ t₃,
    fun t₁ t₂ t₃ ↦ valleyY_z₁_eq_of_isMultiscaleExpansion2 hg hh hV he hx₀ t₁ t₂ t₃,
    codimOne_centralFlow_exists hdim hg hh hV hη hsp he hx₀ hstable,
    fun _ hlt ↦ codimOne_interior hdim hg hh hV hη hsp he hx₀ hlt, fun _ heos ↦ ?_⟩
  have hc := codimOne_eos hdim he_norm hg hh hV hη he hx₀ hstable heos
  exact ⟨hc.1, hc.2.1, hc.2.2.2.1, hc.2.2.2.2⟩

/-- **Repaired Result 5.1(ii)** (`notes.tex:477, 481, 824`): at the edge of stability, under the
boundary-pushing condition $\langle \nabla_y h(0, y_0(t_3)), \nabla_y S(0, y_0(t_3)) \rangle < 0$,
automatically $\|\nabla_y S(0, y_0(t_3))\| > 0$ and $a_1(0, t_3) \ne 0$, $(a_1(\cdot, t_3),
u_1(\cdot, t_3))$ is $T$-periodic for some $T > 0$, and $\sigma^2 = \langle a_1^2 \rangle_{t_2}
= -2 \langle \nabla_y h, \nabla_y S \rangle / \|\nabla_y S\|^2 > 0$ satisfies the constrained
central flow ODE. -/
theorem result_codimOne_periodic_of_pushing (hdim : Module.finrank ℝ X = 1)
    {e : X} (he_norm : ‖e‖ = 1) {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η)
    {t₃ : ℝ} (heos : η * sharpScalar g (valleyPoint 0 (valleyY (z₀ 0 0 t₃))) = 2)
    (hpush : ⟪gradY h 0 (valleyY (z₀ 0 0 t₃)),
      gradient (fun y' ↦ sharpScalar g (valleyPoint 0 y')) (valleyY (z₀ 0 0 t₃))⟫_ℝ < 0) :
    let y₀ := fun s ↦ valleyY (z₀ 0 0 s)
    let gradS := gradient (fun y' ↦ sharpScalar g (valleyPoint 0 y')) (y₀ t₃)
    let a₁ : ℝ → ℝ := fun s ↦ ⟪valleyX (z₁ 0 s t₃), e⟫_ℝ
    let u₁ : ℝ → ℝ := fun s ↦ ⟪valleyY (z₁ 0 s t₃), gradS⟫_ℝ
    0 < ‖gradS‖ ∧ a₁ 0 ≠ 0 ∧
      ∃ T > 0, Function.Periodic a₁ T ∧ Function.Periodic u₁ T ∧
        0 < periodAverage T (fun s ↦ a₁ s ^ 2) ∧
        periodAverage T (fun s ↦ a₁ s ^ 2) =
          -2 * ⟪gradY h 0 (y₀ t₃), gradS⟫_ℝ / ‖gradS‖ ^ 2 ∧
        deriv y₀ t₃ = -η • (gradY h 0 (y₀ t₃) +
          (periodAverage T (fun s ↦ a₁ s ^ 2) / 2) • gradS) := by
  intro y₀ gradS a₁ u₁
  have hgradS_ne : gradS ≠ 0 := fun h0 ↦ by
    dsimp only [gradS, y₀] at h0; rw [h0, inner_zero_right] at hpush; exact lt_irrefl 0 hpush
  have hc := codimOne_eos hdim he_norm hg hh hV hη he hx₀ hstable heos
  have ha_ode : ∀ s : ℝ, HasDerivAt a₁ (η * a₁ s * u₁ s) s := hc.2.2.2.1
  have hu_ode : ∀ s : ℝ,
      HasDerivAt u₁ (-η * (⟪gradY h 0 (y₀ t₃), gradS⟫_ℝ + ‖gradS‖ ^ 2 * a₁ s ^ 2 / 2)) s :=
    hc.2.2.2.2
  let β : ℝ := -η * ⟪gradY h 0 (y₀ t₃), gradS⟫_ℝ
  let γ : ℝ := η * ‖gradS‖ ^ 2 / 2
  have hβ_pos : 0 < β := mul_pos_of_neg_of_neg (neg_neg_of_pos hη) hpush
  have hγ_pos : 0 < γ := by positivity [norm_pos_iff.mpr hgradS_ne]
  have ha0 : a₁ 0 ≠ 0 := by
    intro ha0_eq
    have hu_cont : Continuous u₁ := continuous_iff_continuousAt.mpr fun s ↦ (hu_ode s).continuousAt
    let G : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, u₁ r
    have hG : ∀ s : ℝ, HasDerivAt G (u₁ s) s := fun s ↦
      intervalIntegral.integral_hasDerivAt_right (hu_cont.intervalIntegrable 0 s)
        (hu_cont.stronglyMeasurableAtFilter _ (𝓝 s)) hu_cont.continuousAt
    let F : ℝ → ℝ := fun s ↦ a₁ s * Real.exp (-η * G s)
    have hF_deriv : ∀ s : ℝ, HasDerivAt F 0 s := fun s ↦
      ((ha_ode s).fun_mul (((hG s).const_mul (-η)).exp)).congr_deriv (by ring)
    have ha_zero : ∀ s : ℝ, a₁ s = 0 := fun s ↦ by
      have hs : F s = 0 := by
        simpa [F, G, ha0_eq] using is_const_of_deriv_eq_zero
          (fun r ↦ (hF_deriv r).differentiableAt) (fun r ↦ (hF_deriv r).deriv) s 0
      exact (mul_eq_zero.mp hs).resolve_right (Real.exp_pos _).ne'
    have hu_bdd : Bornology.IsBounded (Set.range u₁) := by
      rw [show u₁ = fun s ↦ innerSL ℝ gradS (valleyY (z₁ 0 s t₃)) from
        funext fun _ ↦ real_inner_comm _ _]
      simpa [valleySnd_apply] using
        isBounded_range_clm ((innerSL ℝ gradS).comp (valleySnd X Y)) (he.isBounded_t₂_z₁ 0 t₃)
    have havg : HasErgodicAverage (fun _ : ℝ ↦ β) 0 :=
      hasErgodicAverage_deriv_zero_of_isBounded
        (fun s ↦ (hu_ode s).congr_deriv (by rw [ha_zero s]; dsimp only [β]; ring))
        continuous_const hu_bdd
    linarith [tendsto_nhds_unique ((hasErgodicAverage_iff _ _).mp (hasErgodicAverage_const β))
      ((hasErgodicAverage_iff _ _).mp havg)]
  obtain ⟨T, hT, hper_a, hper_u⟩ := selfStabODE_periodic hη hβ_pos hγ_pos ha0 ha_ode
    (fun s ↦ (hu_ode s).congr_deriv (by dsimp only [β, γ]; ring))
  have ha_cont : Continuous a₁ := continuous_iff_continuousAt.mpr fun s ↦ (ha_ode s).continuousAt
  have hper_avg0 : periodAverage T (fun s ↦ β - γ * a₁ s ^ 2) = 0 :=
    periodAverage_deriv_eq_zero_of_periodic hper_u
      (fun s ↦ (hu_ode s).congr_deriv (by dsimp only [β, γ]; ring))
      (continuous_const.sub (continuous_const.mul (ha_cont.pow 2)))
  have havg_formula : periodAverage T (fun s ↦ a₁ s ^ 2) = β / γ := by
    have hψ_int : IntervalIntegrable (fun s ↦ γ * a₁ s ^ 2) MeasureTheory.volume 0 T :=
      (continuous_const.mul (ha_cont.pow 2)).intervalIntegrable 0 T
    have hsub := periodAverage_sub
      ((continuous_const : Continuous fun _ : ℝ ↦ β).intervalIntegrable 0 T) hψ_int
    rw [hper_avg0, periodAverage_const hT] at hsub
    change 0 = β - periodAverage T (fun s ↦ γ • a₁ s ^ 2) at hsub
    rw [periodAverage_smul, smul_eq_mul] at hsub
    exact (eq_div_iff hγ_pos.ne').mpr (by linarith)
  have havg_eq : periodAverage T (fun s ↦ a₁ s ^ 2) =
      -2 * ⟪gradY h 0 (y₀ t₃), gradS⟫_ℝ / ‖gradS‖ ^ 2 := by
    rw [havg_formula]; dsimp only [β, γ]; field_simp [hη.ne', hgradS_ne]
  exact ⟨norm_pos_iff.mpr hgradS_ne, ha0, T, hT, hper_a, hper_u,
    by rw [havg_formula]; exact div_pos hβ_pos hγ_pos, havg_eq,
    codimOne_centralFlow_of_hasErgodicAverage hdim he_norm hg hh hV hη he hx₀ hstable heos
      (hasErgodicAverage_of_periodic hT (fun s ↦ by
        change a₁ (s + T) ^ 2 = a₁ s ^ 2; rw [hper_a s]) (ha_cont.pow 2))⟩

end ResultCodimOne
private theorem norm_valleyPoint_le {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (x : X) (y : Y) :
    ‖valleyPoint x y‖ ≤ ‖x‖ + ‖y‖ :=
  calc ‖valleyPoint x y‖
      = ‖valleyInl X Y x + valleyInr X Y y‖ := by
          rw [valleyInl_apply, valleyInr_apply, ← valleyPoint_add, add_zero, zero_add]
    _ ≤ ‖valleyInl X Y x‖ + ‖valleyInr X Y y‖ := norm_add_le _ _
    _ = ‖x‖ + ‖y‖ := by rw [norm_valleyInl, norm_valleyInr]

private theorem minimizerValley_eq_zeroSharp_of_factor {Y : Type*} [NormedAddCommGroup Y]
    (g c : ValleySpace ℝ Y → ℝ)
    (hg_eq : ∀ z, g z = c z * valleyX z ^ 2) (hc_pos : ∀ z, 0 < c z) :
    minimizerValley g = zeroSharpSubspace ℝ Y := by
  ext z
  simp only [mem_minimizerValley_iff, mem_zeroSharpSubspace_iff]
  refine ⟨fun hmin ↦ ?_, fun hx w _ ↦ ?_⟩
  · have h0 : g z ≤ g 0 := hmin (Set.mem_univ 0)
    rw [hg_eq z, hg_eq 0, valleyX_zero, zero_pow two_ne_zero, mul_zero] at h0
    exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right h0 (hc_pos z)) (sq_nonneg _))
  · change g z ≤ g w
    rw [hg_eq z, hg_eq w, hx, zero_pow two_ne_zero, mul_zero]
    exact mul_nonneg (hc_pos w).le (sq_nonneg _)

private theorem sharpHessianOp_of_gradX_eq_mul {Y : Type*} {g : ValleySpace ℝ Y → ℝ} {s : Y → ℝ}
    (hgrad : ∀ x y, gradX g x y = s y * x) (z : ValleySpace ℝ Y) :
    sharpHessianOp g z = s (valleyY z) • ContinuousLinearMap.id ℝ ℝ := by
  rw [sharpHessianOp_def, show (fun x' : ℝ ↦ gradX g x' (valleyY z)) = fun x' ↦ s (valleyY z) * x'
    from funext fun x' ↦ hgrad x' (valleyY z)]
  exact (((hasDerivAt_id' (valleyX z)).const_mul (s (valleyY z))).hasFDerivAt.congr_fderiv
    (by ext; simp [mul_comm])).fderiv

private theorem sharpScalar_eq_of_sharpHessianOp_eq_smul {Y : Type*}
    {g : ValleySpace ℝ Y → ℝ} {z : ValleySpace ℝ Y} {c : ℝ}
    (hop : sharpHessianOp g z = c • ContinuousLinearMap.id ℝ ℝ) : sharpScalar g z = c := by
  rw [sharpScalar_def, sharpHessian_def, hop,
    show ContinuousLinearMap.id ℝ ℝ = (SymmetricFrobenius.id ℝ).toCLM from
      SymmetricFrobenius.toCLM_id.symm,
    ← SymmetricFrobenius.toCLM_smul, SymmetricFrobenius.symmPartCLM_toCLM, map_smul, smul_eq_mul]
  have heq : SymmetricFrobenius.id ℝ = SymmetricFrobenius.rankOneSelf (1 : ℝ) :=
    SymmetricFrobenius.toCLM_inj.mp (by
      ext; simp [SymmetricFrobenius.toCLM_rankOneSelf, SymmetricFrobenius.toCLM_id])
  rw [heq, SymmetricFrobenius.traceCLM_rankOneSelf, norm_one, one_pow, mul_one]

private theorem hasFDerivAt_norm_sq' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y : E) : HasFDerivAt (fun y' : E ↦ ‖y'‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y := by
  have hi := (hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)
  simp_rw [real_inner_self_eq_norm_sq] at hi
  exact hi.congr_fderiv (by ext dy; simp [fderivInnerCLM_apply, real_inner_comm]; ring)

private theorem gradY_linear_coord0 {g : ValleySpace ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ}
    (c : ℝ) (hfn : ∀ x y, g (valleyPoint x y) = g (valleyPoint x 0) + c * y 0)
    (x : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    gradY g x y = EuclideanSpace.single (0 : Fin 2) c := by
  rw [gradY_def]; refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt]
  rw [show (fun y' : EuclideanSpace ℝ (Fin 2) ↦ g (valleyPoint x y')) =
      fun y' ↦ g (valleyPoint x 0) + c * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) y' from
    funext fun y' ↦ hfn x y']
  refine (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_mul c).const_add
    (g (valleyPoint x 0))).congr_fderiv ?_
  ext; simp [toDual_apply_apply, EuclideanSpace.inner_single_left]

/-! ### 3. Homoclinic Orbit Counterexample at the Edge of Stability -/

section HomoclinicCounterexample

/-- Homoclinic counterexample loss $g(x, y) = \tfrac{1}{2}(1 + e^y) x^2$ on
$\mathbb{R} \oplus^\perp \mathbb{R}$ (`notes.tex:477, 824`). -/
noncomputable def homoclinicG (z : ValleySpace ℝ ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 + Real.exp (valleyY z)) * valleyX z ^ 2

theorem homoclinicG_def :
    homoclinicG = fun z ↦ (1 / 2 : ℝ) * (1 + Real.exp (valleyY z)) * valleyX z ^ 2 := by rfl

@[simp] theorem homoclinicG_apply (z : ValleySpace ℝ ℝ) :
    homoclinicG z = (1 / 2 : ℝ) * (1 + Real.exp (valleyY z)) * valleyX z ^ 2 := by rfl

/-- Zero perturbation $h(x, y) = 0$ for the homoclinic counterexample. -/
def homoclinicH (_z : ValleySpace ℝ ℝ) : ℝ := 0

theorem homoclinicH_def : homoclinicH = fun _ ↦ (0 : ℝ) := by rfl

@[simp] theorem homoclinicH_apply (z : ValleySpace ℝ ℝ) : homoclinicH z = 0 := by rfl

/-- Constant edge-of-stability base point $z_0 = (0, 0)$ for the homoclinic orbit ($\eta = 1$). -/
def homoclinicZ₀ (_t₁ : ℕ) (_t₂ _t₃ : ℝ) : ValleySpace ℝ ℝ := valleyPoint 0 0

theorem homoclinicZ₀_def : homoclinicZ₀ = fun _ _ _ ↦ valleyPoint (0 : ℝ) (0 : ℝ) := by rfl

@[simp] theorem homoclinicZ₀_apply (t₁ : ℕ) (t₂ t₃ : ℝ) :
    homoclinicZ₀ t₁ t₂ t₃ = valleyPoint 0 0 := by rfl

/-- Explicit homoclinic order-$\varepsilon^{1/2}$ profile
$z_1(t_1, t_2, t_3) = ((-1)^{t_1} \sqrt{2}\, \mathrm{sech}(t_2), -\tanh(t_2))$. -/
noncomputable def homoclinicZ₁ (t₁ : ℕ) (t₂ _t₃ : ℝ) : ValleySpace ℝ ℝ :=
  valleyPoint ((-1 : ℝ) ^ t₁ * (Real.sqrt 2 / Real.cosh t₂)) (-Real.tanh t₂)

theorem homoclinicZ₁_def :
    homoclinicZ₁ = fun (t₁ : ℕ) (t₂ _ : ℝ) ↦
      valleyPoint ((-1 : ℝ) ^ t₁ * (Real.sqrt 2 / Real.cosh t₂)) (-Real.tanh t₂) := by rfl

@[simp] theorem homoclinicZ₁_apply (t₁ : ℕ) (t₂ t₃ : ℝ) :
    homoclinicZ₁ t₁ t₂ t₃ =
      valleyPoint ((-1 : ℝ) ^ t₁ * (Real.sqrt 2 / Real.cosh t₂)) (-Real.tanh t₂) := by rfl

/-- Zero order-$\varepsilon$ correction $z_2 = 0$ for the homoclinic expansion. -/
def homoclinicZ₂ (_t₁ : ℕ) (_t₂ _t₃ : ℝ) : ValleySpace ℝ ℝ := 0

theorem homoclinicZ₂_def : homoclinicZ₂ = fun _ _ _ ↦ (0 : ValleySpace ℝ ℝ) := by rfl

@[simp] theorem homoclinicZ₂_apply (t₁ : ℕ) (t₂ t₃ : ℝ) : homoclinicZ₂ t₁ t₂ t₃ = 0 := by rfl

/-- Smoothness (`ContDiff ℝ n`) of `homoclinicG` for every regularity order `n : WithTop ℕ∞`. -/
theorem contDiff_homoclinicG (n : WithTop ℕ∞) : ContDiff ℝ n homoclinicG := by
  rw [homoclinicG_def]
  exact (contDiff_const.mul (contDiff_const.add (Real.contDiff_exp.comp contDiff_valleyY'))).mul
    (contDiff_valleyX'.pow 2)

/-- Smoothness (`ContDiff ℝ n`) of `homoclinicH` for every regularity order `n : WithTop ℕ∞`. -/
theorem contDiff_homoclinicH (n : WithTop ℕ∞) : ContDiff ℝ n homoclinicH := by
  rw [homoclinicH_def]; exact contDiff_const

/-- The global minimizer valley of `homoclinicG` is $\{0\} \times \mathbb{R}$. -/
theorem minimizerValley_homoclinicG : minimizerValley homoclinicG = zeroSharpSubspace ℝ ℝ :=
  minimizerValley_eq_zeroSharp_of_factor homoclinicG
    (fun z ↦ (1 / 2 : ℝ) * (1 + Real.exp (valleyY z))) (fun _ ↦ rfl) fun _ ↦ by positivity

/-- Sharp partial gradient $\partial_x g(x, y) = (1 + e^y) x$ for `homoclinicG`. -/
theorem gradX_homoclinicG (x y : ℝ) : gradX homoclinicG x y = (1 + Real.exp y) * x := by
  rw [gradX_def, gradient_eq_deriv', show (fun x' : ℝ ↦ homoclinicG (valleyPoint x' y)) =
      fun x' ↦ (1 / 2 : ℝ) * (1 + Real.exp y) * x' ^ 2 from funext fun x' ↦ by simp]
  exact ((((hasDerivAt_id' x).fun_pow 2).const_mul
    ((1 / 2 : ℝ) * (1 + Real.exp y))).congr_deriv (by ring)).deriv

/-- Valley partial gradient $\partial_y g(x, y) = \tfrac{1}{2} e^y x^2$ for `homoclinicG`. -/
theorem gradY_homoclinicG (x y : ℝ) : gradY homoclinicG x y = (1 / 2 : ℝ) * Real.exp y * x ^ 2 := by
  rw [gradY_def, gradient_eq_deriv', show (fun y' : ℝ ↦ homoclinicG (valleyPoint x y')) =
      fun y' ↦ (1 / 2 : ℝ) * (1 + Real.exp y') * x ^ 2 from funext fun y' ↦ by simp]
  exact (((((Real.hasDerivAt_exp y).const_add 1).const_mul (1 / 2 : ℝ)).mul_const
    (x ^ 2)).congr_deriv (by ring)).deriv

/-- Full Euclidean gradient of `homoclinicG`. -/
theorem gradient_homoclinicG (z : ValleySpace ℝ ℝ) :
    gradient homoclinicG z = valleyPoint ((1 + Real.exp (valleyY z)) * valleyX z)
        ((1 / 2 : ℝ) * Real.exp (valleyY z) * valleyX z ^ 2) := by
  nth_rw 1 [← valleyPoint_valleyX_valleyY z]
  rw [gradient_valleyPoint ((contDiff_homoclinicG 1).differentiable one_ne_zero _),
    gradX_homoclinicG, gradY_homoclinicG]

/-- Sharp-direction Hessian operator of `homoclinicG` is $(1 + e^y)\,\mathrm{Id}_{\mathbb{R}}$. -/
theorem sharpHessianOp_homoclinicG (z : ValleySpace ℝ ℝ) :
    sharpHessianOp homoclinicG z = (1 + Real.exp (valleyY z)) • ContinuousLinearMap.id ℝ ℝ :=
  sharpHessianOp_of_gradX_eq_mul gradX_homoclinicG z

/-- Scalar sharpness of `homoclinicG` is $S(x, y) = 1 + e^y$. -/
theorem sharpScalar_homoclinicG (z : ValleySpace ℝ ℝ) :
    sharpScalar homoclinicG z = 1 + Real.exp (valleyY z) :=
  sharpScalar_eq_of_sharpHessianOp_eq_smul (sharpHessianOp_homoclinicG z)

/-- At $y_0 = 0$, $\nabla_y S(0, 0) = 1$ and
$\langle \nabla_y h(0, 0), \nabla_y S(0, 0) \rangle = 0$ for `homoclinicG` and `homoclinicH`. -/
theorem homoclinic_gradY_H_inner_gradS :
    gradient (fun y' : ℝ ↦ sharpScalar homoclinicG (valleyPoint 0 y')) 0 = 1 ∧
      ⟪gradY homoclinicH 0 0,
        gradient (fun y' : ℝ ↦ sharpScalar homoclinicG (valleyPoint 0 y')) 0⟫_ℝ = 0 := by
  have hgradS : gradient (fun y' : ℝ ↦ sharpScalar homoclinicG (valleyPoint 0 y')) 0 = 1 := by
    simp_rw [sharpScalar_homoclinicG, valleyY_valleyPoint]; rw [gradient_eq_deriv']
    exact (((Real.hasDerivAt_exp 0).const_add 1).congr_deriv (by simp)).deriv
  have hgradH : gradY homoclinicH 0 0 = 0 := by
    rw [gradY_def, show (fun y' : ℝ ↦ homoclinicH (valleyPoint 0 y')) = fun _ ↦ 0 from rfl,
      gradient_fun_const]
  exact ⟨hgradS, by simp [hgradH]⟩

/-- **Counterexample to unconditional periodicity (`notes.tex:477, 824`)**:
`(homoclinicG, homoclinicH)` satisfies Section 2 and `Result 5.1` at $\eta = 1$, $y_0 = 0$
($\langle \nabla_y h, \nabla_y S \rangle = 0$), with non-secular expansion
`(homoclinicZ₀, homoclinicZ₁, homoclinicZ₂)` in `stableValley homoclinicG 1` whose envelope
$a_1(t_2) = \sqrt{2}\,\mathrm{sech}(t_2)$ solves Eq. (5.1), satisfies $a_1(0) = \sqrt{2} \ne 0$,
decays to $0$, and is not periodic. -/
theorem homoclinicCounterexample_not_periodic :
    let a₁ : ℝ → ℝ := fun t₂ ↦ Real.sqrt 2 / Real.cosh t₂
    let u₁ : ℝ → ℝ := fun t₂ ↦ -Real.tanh t₂
    (∀ n : WithTop ℕ∞, ContDiff ℝ n homoclinicG ∧ ContDiff ℝ n homoclinicH) ∧
      minimizerValley homoclinicG = zeroSharpSubspace ℝ ℝ ∧
      (∀ y : ℝ, IsStrictlyPositive (sharpHessianOp homoclinicG (valleyPoint 0 y))) ∧
      (1 : ℝ) * sharpScalar homoclinicG (valleyPoint 0 0) = 2 ∧
      ⟪gradY homoclinicH 0 0,
        gradient (fun y' : ℝ ↦ sharpScalar homoclinicG (valleyPoint 0 y')) 0⟫_ℝ = 0 ∧
      IsMultiscaleExpansion2 homoclinicG homoclinicH 1 homoclinicZ₀ homoclinicZ₁ homoclinicZ₂ ∧
      (∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (homoclinicZ₀ t₁ t₂ t₃)) ∈
        stableValley homoclinicG 1) ∧
      (∀ t₂ t₃, ⟪valleyX (homoclinicZ₁ 0 t₂ t₃), (1 : ℝ)⟫_ℝ = a₁ t₂ ∧
        ⟪valleyY (homoclinicZ₁ 0 t₂ t₃),
          gradient (fun y' : ℝ ↦ sharpScalar homoclinicG (valleyPoint 0 y')) 0⟫_ℝ = u₁ t₂) ∧
      (∀ t₂ : ℝ, HasDerivAt a₁ (1 * a₁ t₂ * u₁ t₂) t₂) ∧
      (∀ t₂ : ℝ, HasDerivAt u₁ (-1 * (0 + 1 ^ 2 * a₁ t₂ ^ 2 / 2)) t₂) ∧
      a₁ 0 = Real.sqrt 2 ∧ a₁ 0 ≠ 0 ∧
      Tendsto a₁ atTop (𝓝 0) ∧
      ¬ ∃ T > 0, Function.Periodic a₁ T := by
  intro a₁ u₁
  have ha_deriv : ∀ s : ℝ, HasDerivAt a₁ (1 * a₁ s * u₁ s) s := fun s ↦ by
    simpa [a₁, u₁, div_eq_mul_inv] using
      ((Real.hasDerivAt_inv_cosh s).const_mul (Real.sqrt 2)).congr_deriv (by ring)
  have hu_deriv : ∀ s : ℝ, HasDerivAt u₁ (-1 * (0 + 1 ^ 2 * a₁ s ^ 2 / 2)) s := fun s ↦ by
    refine (Real.hasDerivAt_tanh s).neg.congr_deriv ?_
    dsimp only [a₁]; rw [div_pow, Real.sq_sqrt zero_le_two]; ring
  have hnorm_z₁ : ∀ (k : ℕ) (s r : ℝ),
      ‖homoclinicZ₁ k s r‖ ≤ Real.sqrt 2 / Real.cosh s + |Real.tanh s| := fun k s r ↦ by
    rw [homoclinicZ₁_apply]; refine (norm_valleyPoint_le _ _).trans_eq ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_neg, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg 2) (Real.cosh_pos s).le)]
  have hmult : IsMultiscaleExpansion2 homoclinicG homoclinicH 1
      homoclinicZ₀ homoclinicZ₁ homoclinicZ₂ := by
    refine ⟨fun _ ↦ contDiff_const, ?_, fun _ ↦ continuous_const, ?_, ?_, ?_, ?_⟩
    · intro t₁
      rw [show (fun p : ℝ × ℝ ↦ homoclinicZ₁ t₁ p.1 p.2) = fun p ↦
          ((-1 : ℝ) ^ t₁ * (Real.sqrt 2 / Real.cosh p.1)) • valleyInl ℝ ℝ (1 : ℝ) +
            (-Real.tanh p.1) • valleyInr ℝ ℝ (1 : ℝ) from
          funext fun p ↦ by apply ValleySpace.ext <;> simp [smul_eq_mul]]
      exact ((contDiff_const.mul (contDiff_const.div (Real.contDiff_cosh.comp contDiff_fst)
        (fun p ↦ (Real.cosh_pos p.1).ne'))).smul contDiff_const).add
        ((Real.contDiff_tanh.comp contDiff_fst).neg.smul contDiff_const)
    · intro t₁ t₂ t₃
      set c : ℝ := (-1 : ℝ) ^ t₁; set u₀ : ℝ := u₁ t₂
      have hc_sq : c ^ 2 = 1 := by dsimp only [c]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hsqrt0 : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa [Real.sqrt_zero] using
          (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have ho_of_deriv : ∀ {f : ℝ → ℝ} {f' s₀ : ℝ}, HasDerivAt f f' s₀ →
          (fun ε : ℝ ↦ Real.sqrt ε * (f (s₀ + Real.sqrt ε) - f s₀ - Real.sqrt ε * f'))
            =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := fun {f f' s₀} hf ↦ by
        refine ((Asymptotics.isBigO_refl Real.sqrt (𝓝[>] (0 : ℝ))).smul_isLittleO
          ((hasDerivAt_iff_isLittleO_nhds_zero.mp hf).comp_tendsto hsqrt0)).congr'
            EventuallyEq.rfl ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε; exact Real.mul_self_sqrt hε.le
      have ho_exp_lin :
          (fun ε : ℝ ↦ Real.sqrt ε * (Real.exp (Real.sqrt ε * u₀) - 1 - Real.sqrt ε * u₀))
            =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
        have h := ho_of_deriv (by simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const u₀).exp)
        simp only [zero_add, zero_mul, Real.exp_zero] at h; exact h
      have ho_exp_0 : (fun ε : ℝ ↦ ε * (Real.exp (Real.sqrt ε * u₀) - 1))
          =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
        have h := (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ))).smul_isLittleO
          ((Asymptotics.isLittleO_one_iff ℝ).mpr (by simpa using
            (Real.continuous_exp.continuousAt.tendsto.comp (hsqrt0.mul_const u₀)).sub_const 1))
        simp only [smul_eq_mul, mul_one] at h; exact h
      let resFn : ℝ → ValleySpace ℝ ℝ := fun ε ↦
        (multiscaleApprox2 homoclinicZ₀ homoclinicZ₁ homoclinicZ₂ ε (t₁ + 1)
          (t₂ + Real.sqrt ε) (t₃ + ε) -
          multiscaleApprox2 homoclinicZ₀ homoclinicZ₁ homoclinicZ₂ ε t₁ t₂ t₃) -
        (-(1 : ℝ) • gradient (perturbedLoss homoclinicG homoclinicH ε)
          (multiscaleApprox2 homoclinicZ₀ homoclinicZ₁ homoclinicZ₂ ε t₁ t₂ t₃))
      have hloss : ∀ ε : ℝ, perturbedLoss homoclinicG homoclinicH ε = homoclinicG := fun _ ↦
        funext fun w ↦ by simp [perturbedLoss_apply]
      have hx_o : (fun ε ↦ valleyX (resFn ε)) =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
        refine (((ho_of_deriv (by simpa [u₀, one_mul] using ha_deriv t₂)).const_mul_left (-c)).add
          (ho_exp_lin.const_mul_left (c * a₁ t₂))).congr' ?_ EventuallyEq.rfl
        filter_upwards [self_mem_nhdsWithin] with ε _
        dsimp only [resFn]; rw [hloss ε, gradient_homoclinicG]
        simp only [multiscaleApprox2_apply, homoclinicZ₀_apply, homoclinicZ₁_apply,
          homoclinicZ₂_apply, valleyX_sub, valleyX_smul, valleyX_add, valleyX_valleyPoint,
          valleyY_add, valleyY_smul, valleyY_valleyPoint, zero_add, smul_zero, add_zero,
          smul_eq_mul, pow_succ]
        dsimp only [c, u₀, a₁, u₁]; ring
      have hy_o : (fun ε ↦ valleyY (resFn ε)) =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
        refine ((ho_of_deriv (by simpa using hu_deriv t₂)).add
          (ho_exp_0.const_mul_left ((1 / 2 : ℝ) * a₁ t₂ ^ 2))).congr' ?_ EventuallyEq.rfl
        filter_upwards [self_mem_nhdsWithin] with ε hε
        dsimp only [resFn]; rw [hloss ε, gradient_homoclinicG]
        simp only [multiscaleApprox2_apply, homoclinicZ₀_apply, homoclinicZ₁_apply,
          homoclinicZ₂_apply, valleyY_sub, valleyY_smul, valleyY_add, valleyY_valleyPoint,
          valleyX_add, valleyX_smul, valleyX_valleyPoint, zero_add, smul_zero, add_zero,
          smul_eq_mul]
        have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
        have hmul_sq : (Real.sqrt ε * (c * a₁ t₂)) ^ 2 = ε * a₁ t₂ ^ 2 := by
          rw [mul_pow, mul_pow, hsq, hc_sq, one_mul]
        rw [hmul_sq]; dsimp only [u₀, a₁, u₁]; ring_nf; rw [hsq]; ring
      rw [Asymptotics.isLittleO_iff]; intro δ hδ
      filter_upwards [hx_o.def (half_pos hδ), hy_o.def (half_pos hδ)] with ε hxε hyε
      calc ‖resFn ε‖ = ‖valleyPoint (valleyX (resFn ε)) (valleyY (resFn ε))‖ := by
            rw [valleyPoint_valleyX_valleyY]
        _ ≤ ‖valleyX (resFn ε)‖ + ‖valleyY (resFn ε)‖ := norm_valleyPoint_le _ _
        _ ≤ (δ / 2) * ‖ε‖ + (δ / 2) * ‖ε‖ := add_le_add hxε hyε
        _ = δ * ‖ε‖ := by ring
    · intro t₂ t₃
      refine (Metric.isBounded_iff_subset_closedBall 0).mpr
        ⟨Real.sqrt 2 / Real.cosh t₂ + |Real.tanh t₂|, ?_⟩
      rintro _ ⟨t₁, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_z₁ t₁ t₂ t₃
    · intro _ _; exact Bornology.isBounded_singleton.subset (by rintro _ ⟨_, rfl⟩; rfl)
    · intro t₁ t₃
      refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨Real.sqrt 2 + 1, ?_⟩
      rintro _ ⟨t₂, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using (hnorm_z₁ t₁ t₂ t₃).trans
        (add_le_add (div_le_self (Real.sqrt_nonneg 2) (Real.one_le_cosh t₂))
          (Real.abs_tanh_lt_one t₂).le)
  have heos : (1 : ℝ) * sharpScalar homoclinicG (valleyPoint 0 0) = 2 := by
    rw [sharpScalar_homoclinicG, valleyY_valleyPoint, Real.exp_zero]; norm_num
  have ha0 : a₁ 0 = Real.sqrt 2 := by simp [a₁]
  have ha0_ne : a₁ 0 ≠ 0 := ha0 ▸ (Real.sqrt_pos.mpr two_pos).ne'
  have ha_lim : Tendsto a₁ atTop (𝓝 0) := by
    simpa [a₁, div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_cosh_atTop).const_mul (Real.sqrt 2)
  refine ⟨fun n ↦ ⟨contDiff_homoclinicG n, contDiff_homoclinicH n⟩, minimizerValley_homoclinicG,
    fun y ↦ by rw [isStrictlyPositive_sharpHessianOp_iff_sharpScalar_pos (Module.finrank_self ℝ)
      (contDiff_homoclinicG 2), sharpScalar_homoclinicG, valleyY_valleyPoint]; positivity,
    heos, homoclinic_gradY_H_inner_gradS.2, hmult, fun _ _ _ ↦ by
      rw [mem_stableValley_iff, minimizerValley_homoclinicG, valleyPoint_mem_zeroSharpSubspace_iff,
        smul_sharpHessianOp_le_two_iff (Module.finrank_self ℝ) (contDiff_homoclinicG 2)]
      exact ⟨rfl, by simpa [homoclinicZ₀_apply, valleyY_valleyPoint] using heos.le⟩,
    fun _ _ ↦ by simp [a₁, u₁, homoclinic_gradY_H_inner_gradS.1],
    ha_deriv, hu_deriv, ha0, ha0_ne, ha_lim, fun ⟨T, hT, hper⟩ ↦ ?_⟩
  have hlim1 : Tendsto (fun n : ℕ ↦ a₁ ((n : ℝ) * T)) atTop (𝓝 (a₁ 0)) := by
    simp_rw [fun n : ℕ ↦ show a₁ ((n : ℝ) * T) = a₁ 0 from by
      simpa [nsmul_eq_mul] using hper.nat_mul_eq n]; exact tendsto_const_nhds
  exact ha0_ne (tendsto_nhds_unique hlim1
    (ha_lim.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hT)))

end HomoclinicCounterexample

/-! ### 4. Figure 1 Landscape and Global $C^\infty$ Codimension-One Witness (`ℝ × ℝ²`) -/

section CodimOneExamples

/-- Figure 1 sharp-valley loss $g(x, y) = \tfrac{1}{2}(\|y\| + 3 e^{x/2}) x^2$ on
$\mathbb{R} \oplus^\perp \mathbb{R}^2$ (`notes.tex:123`). -/
noncomputable def fig1G (z : ValleySpace ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (1 / 2 : ℝ) * (‖valleyY z‖ + 3 * Real.exp (valleyX z / 2)) * valleyX z ^ 2

theorem fig1G_def : fig1G = fun z ↦
    (1 / 2 : ℝ) * (‖valleyY z‖ + 3 * Real.exp (valleyX z / 2)) * valleyX z ^ 2 := by rfl

@[simp] theorem fig1G_apply (z : ValleySpace ℝ (EuclideanSpace ℝ (Fin 2))) :
    fig1G z = (1 / 2 : ℝ) * (‖valleyY z‖ + 3 * Real.exp (valleyX z / 2)) * valleyX z ^ 2 := by
  rfl

/-- Figure 1 linear perturbation $h(x, y) = -x - y[0]$ (`notes.tex:123`). -/
def fig1H (z : ValleySpace ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ := -valleyX z - (valleyY z) 0

theorem fig1H_def : fig1H = fun z ↦ -valleyX z - (valleyY z) 0 := by rfl

@[simp] theorem fig1H_apply (z : ValleySpace ℝ (EuclideanSpace ℝ (Fin 2))) :
    fig1H z = -valleyX z - (valleyY z) 0 := by rfl

/-- Smoothness (`ContDiffOn ℝ n`) of `fig1G` away from $\{y = 0\}$. -/
theorem contDiffOn_fig1G (n : WithTop ℕ∞) :
    ContDiffOn ℝ n fig1G {z : ValleySpace ℝ (EuclideanSpace ℝ (Fin 2)) | valleyY z ≠ 0} := by
  rw [fig1G_def]; intro z hz
  have hx : ContDiffAt ℝ n (valleyX : ValleySpace ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ) z :=
    (contDiff_valleyX' (n := n)).contDiffAt
  exact ((contDiffAt_const.mul (((contDiff_valleyY' (n := n)).contDiffAt.norm ℝ hz).add
    (contDiffAt_const.mul (Real.contDiff_exp.contDiffAt.comp z (hx.div_const 2))))).mul
    (hx.pow 2)).contDiffWithinAt

/-- Global smoothness (`ContDiff ℝ n`) of `fig1H`. -/
theorem contDiff_fig1H (n : WithTop ℕ∞) : ContDiff ℝ n fig1H := by
  rw [fig1H_def, show (fun z : ValleySpace ℝ (EuclideanSpace ℝ (Fin 2)) ↦
      -valleyX z - (valleyY z) 0) = fun z ↦
      -(valleyFst ℝ (EuclideanSpace ℝ (Fin 2)) z) -
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) (valleySnd ℝ (EuclideanSpace ℝ (Fin 2)) z) from
      funext fun z ↦ by simp]
  exact (valleyFst ℝ (EuclideanSpace ℝ (Fin 2))).contDiff.neg.sub
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp
      (valleySnd ℝ (EuclideanSpace ℝ (Fin 2))).contDiff)

/-- The global minimizer valley of `fig1G` is $\{0\} \times \mathbb{R}^2$. -/
theorem minimizerValley_fig1G :
    minimizerValley fig1G = zeroSharpSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  minimizerValley_eq_zeroSharp_of_factor fig1G
    (fun z ↦ (1 / 2 : ℝ) * (‖valleyY z‖ + 3 * Real.exp (valleyX z / 2)))
    (fun _ ↦ rfl) fun _ ↦ by positivity

private theorem gradX_fig1G (x : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    gradX fig1G x y = (‖y‖ + 3 * Real.exp (x / 2)) * x +
      (3 / 4 : ℝ) * Real.exp (x / 2) * x ^ 2 := by
  rw [gradX_def, gradient_eq_deriv', show (fun x' : ℝ ↦ fig1G (valleyPoint x' y)) =
      fun x' ↦ (1 / 2 : ℝ) * (‖y‖ + 3 * Real.exp (x' / 2)) * x' ^ 2 from funext fun x' ↦ by simp]
  have h1 : HasDerivAt (fun x' : ℝ ↦ (1 / 2 : ℝ) * (‖y‖ + 3 * Real.exp (x' / 2)))
      ((3 / 4 : ℝ) * Real.exp (x / 2)) x :=
    ((((Real.hasDerivAt_exp (x / 2)).comp x ((hasDerivAt_id' x).div_const 2)).const_mul 3
      |>.const_add ‖y‖).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  exact ((h1.fun_mul ((hasDerivAt_id' x).fun_pow 2)).congr_deriv (by ring)).deriv

/-- Sharp-direction Hessian operator of `fig1G` along $V$ is
$(\|y\| + 3)\,\mathrm{Id}_{\mathbb{R}}$, valid for all $y \in \mathbb{R}^2$ including $y = 0$. -/
theorem sharpHessianOp_fig1G_valleyPoint_zero (y : EuclideanSpace ℝ (Fin 2)) :
    sharpHessianOp fig1G (valleyPoint 0 y) = (‖y‖ + 3) • ContinuousLinearMap.id ℝ ℝ := by
  rw [sharpHessianOp_def, valleyX_valleyPoint, valleyY_valleyPoint,
    show (fun x' : ℝ ↦ gradX fig1G x' y) = fun x' ↦
      (‖y‖ + 3 * Real.exp (x' / 2)) * x' + (3 / 4 : ℝ) * Real.exp (x' / 2) * x' ^ 2 from
      funext fun x' ↦ gradX_fig1G x' y]
  have ha : HasDerivAt (fun x' : ℝ ↦ ‖y‖ + 3 * Real.exp (x' / 2))
      ((3 / 2 : ℝ) * Real.exp (0 / 2)) 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).div_const 2).exp.const_mul 3).const_add ‖y‖).congr_deriv (by ring)
  have hb : HasDerivAt (fun x' : ℝ ↦ (3 / 4 : ℝ) * Real.exp (x' / 2))
      ((3 / 8 : ℝ) * Real.exp (0 / 2)) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).div_const 2).exp.const_mul (3 / 4 : ℝ)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun x' : ℝ ↦ (‖y‖ + 3 * Real.exp (x' / 2)) * x') (‖y‖ + 3) 0 :=
    (ha.fun_mul (hasDerivAt_id' (0 : ℝ))).congr_deriv (by simp)
  have h2 : HasDerivAt (fun x' : ℝ ↦ (3 / 4 : ℝ) * Real.exp (x' / 2) * x' ^ 2) 0 0 :=
    (hb.fun_mul ((hasDerivAt_id' (0 : ℝ)).fun_pow 2)).congr_deriv (by simp)
  exact (((h1.fun_add h2).congr_deriv (add_zero _)).hasFDerivAt.congr_fderiv
    (by ext; simp [mul_comm])).fderiv

/-- Scalar sharpness of `fig1G` along $V$ is $S(0, y) = \|y\| + 3$. -/
@[simp] theorem sharpScalar_fig1G_valleyPoint_zero (y : EuclideanSpace ℝ (Fin 2)) :
    sharpScalar fig1G (valleyPoint 0 y) = ‖y‖ + 3 :=
  sharpScalar_eq_of_sharpHessianOp_eq_smul (sharpHessianOp_fig1G_valleyPoint_zero y)

/-- Closed-disk characterization of the stable valley `stableValley fig1G η` (`notes.tex:123`). -/
theorem mem_stableValley_fig1G_iff {η : ℝ} (hη : 0 < η) (y : EuclideanSpace ℝ (Fin 2)) :
    valleyPoint 0 y ∈ stableValley fig1G η ↔ ‖y‖ ≤ 2 / η - 3 := by
  have hclm : (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ -
      η • (‖y‖ + 3) • ContinuousLinearMap.id ℝ ℝ =
      ((2 - η * (‖y‖ + 3)) • SymmetricFrobenius.id ℝ).toCLM := by
    ext; simp [sub_apply, smul_apply, SymmetricFrobenius.toCLM_smul, SymmetricFrobenius.toCLM_id]
  rw [mem_stableValley_iff, minimizerValley_fig1G, valleyPoint_mem_zeroSharpSubspace_iff,
    sharpHessianOp_fig1G_valleyPoint_zero, ContinuousLinearMap.le_def, hclm,
    ← SymmetricFrobenius.isPositive_iff, SymmetricFrobenius.isPositive_iff_forall_inner_nonneg]
  simp only [true_and, SymmetricFrobenius.toCLM_smul, SymmetricFrobenius.toCLM_id, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, RCLike.inner_apply, RCLike.conj_to_real]
  refine ⟨fun h ↦ ?_, fun h x ↦ ?_⟩
  · have h1 := h 1; simp only [one_mul, mul_one, sub_nonneg] at h1
    linarith [(le_div_iff₀' hη).mpr h1]
  · rw [← mul_assoc, mul_comm x, mul_assoc, ← sq]
    exact mul_nonneg (sub_nonneg.mpr ((le_div_iff₀' hη).mp (by linarith))) (sq_nonneg _)

/-- In the right half-plane $y[0] > 0$, Figure 1 satisfies the boundary-pushing inequality
$\langle \nabla_y h(0, y), \nabla_y S(0, y) \rangle = -y[0] / \|y\| < 0$. -/
theorem fig1_pushing_of_pos {y : EuclideanSpace ℝ (Fin 2)} (hy : 0 < y 0) :
    ⟪gradY fig1H 0 y,
      gradient (fun y' : EuclideanSpace ℝ (Fin 2) ↦ sharpScalar fig1G (valleyPoint 0 y')) y⟫_ℝ =
      -y 0 / ‖y‖ ∧
    ⟪gradY fig1H 0 y,
      gradient (fun y' : EuclideanSpace ℝ (Fin 2) ↦ sharpScalar fig1G (valleyPoint 0 y')) y⟫_ℝ <
      0 := by
  have hy_ne : y ≠ 0 := fun h0 ↦ by rw [h0] at hy; simp at hy
  have hgradH : gradY fig1H 0 y = EuclideanSpace.single (0 : Fin 2) (-1 : ℝ) :=
    gradY_linear_coord0 (-1 : ℝ) (fun x y' ↦ by simp; ring) 0 y
  have hgradS :
      gradient (fun y' : EuclideanSpace ℝ (Fin 2) ↦ sharpScalar fig1G (valleyPoint 0 y')) y =
        ‖y‖⁻¹ • y := by
    simp_rw [sharpScalar_fig1G_valleyPoint_zero]
    refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt]
    refine ((TauCeti.hasFDerivAt_norm_of_ne hy_ne).add_const 3).congr_fderiv ?_
    ext dy; simp [toDual_apply_apply, innerSL_apply_apply]
  rw [hgradH, hgradS, real_inner_smul_right, EuclideanSpace.inner_single_left, RCLike.conj_to_real]
  rw [show ‖y‖⁻¹ * (-1 * y 0) = -y 0 / ‖y‖ by ring]
  exact ⟨rfl, div_neg_of_neg_of_pos (neg_lt_zero.mpr hy) (norm_pos_iff.mpr hy_ne)⟩

/-- Globally $C^\infty$ codimension-one loss
$g(x, y) = \tfrac{1}{2}(\sqrt{1 + \|y\|^2} + 2) x^2$ on $\mathbb{R} \oplus^\perp \mathbb{R}^2$. -/
noncomputable def codim1WitnessG (z : ValleySpace ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (1 / 2 : ℝ) * (Real.sqrt (1 + ‖valleyY z‖ ^ 2) + 2) * valleyX z ^ 2

theorem codim1WitnessG_def : codim1WitnessG = fun z ↦
    (1 / 2 : ℝ) * (Real.sqrt (1 + ‖valleyY z‖ ^ 2) + 2) * valleyX z ^ 2 := by rfl

@[simp] theorem codim1WitnessG_apply (z : ValleySpace ℝ (EuclideanSpace ℝ (Fin 2))) :
    codim1WitnessG z =
      (1 / 2 : ℝ) * (Real.sqrt (1 + ‖valleyY z‖ ^ 2) + 2) * valleyX z ^ 2 := by rfl

/-- Perturbation $h(x, y) = -\tfrac{6}{5} y[0]$ for the global $C^\infty$ witness. -/
noncomputable def codim1WitnessH (z : ValleySpace ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  -(6 / 5 : ℝ) * (valleyY z) 0

theorem codim1WitnessH_def : codim1WitnessH = fun z ↦ -(6 / 5 : ℝ) * (valleyY z) 0 := by rfl

@[simp] theorem codim1WitnessH_apply (z : ValleySpace ℝ (EuclideanSpace ℝ (Fin 2))) :
    codim1WitnessH z = -(6 / 5 : ℝ) * (valleyY z) 0 := by rfl

/-- Base point $z_0 = (0, (\tfrac{3}{4}, 0))$ at the edge of stability ($\eta = \tfrac{8}{13}$). -/
@[nolint defsWithUnderscore]
noncomputable def codim1WitnessZ₀ (_t₁ : ℕ) (_t₂ _t₃ : ℝ) :
    ValleySpace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  valleyPoint 0 (EuclideanSpace.single (0 : Fin 2) (3 / 4 : ℝ))

@[simp] theorem codim1WitnessZ₀_apply (t₁ : ℕ) (t₂ t₃ : ℝ) :
    codim1WitnessZ₀ t₁ t₂ t₃ =
      valleyPoint 0 (EuclideanSpace.single (0 : Fin 2) (3 / 4 : ℝ)) := by rfl

/-- Exact order-$\varepsilon^{1/2}$ oscillation $z_1 = ((-1)^{t_1} 2, 0)$ for the global witness. -/
@[nolint defsWithUnderscore]
noncomputable def codim1WitnessZ₁ (t₁ : ℕ) (_t₂ _t₃ : ℝ) :
    ValleySpace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  valleyPoint ((-1 : ℝ) ^ t₁ * 2) 0

@[simp] theorem codim1WitnessZ₁_apply (t₁ : ℕ) (t₂ t₃ : ℝ) :
    codim1WitnessZ₁ t₁ t₂ t₃ = valleyPoint ((-1 : ℝ) ^ t₁ * 2) 0 := by rfl

/-- Zero order-$\varepsilon$ correction $z_2 = 0$ for the global witness. -/
@[nolint defsWithUnderscore]
def codim1WitnessZ₂ (_t₁ : ℕ) (_t₂ _t₃ : ℝ) : ValleySpace ℝ (EuclideanSpace ℝ (Fin 2)) := 0

@[simp] theorem codim1WitnessZ₂_apply (t₁ : ℕ) (t₂ t₃ : ℝ) : codim1WitnessZ₂ t₁ t₂ t₃ = 0 := by rfl

/-- Global smoothness (`ContDiff ℝ n`) of `codim1WitnessG`. -/
theorem contDiff_codim1WitnessG (n : WithTop ℕ∞) : ContDiff ℝ n codim1WitnessG := by
  rw [codim1WitnessG_def, contDiff_iff_contDiffAt]; intro z
  have h1 : ContDiffAt ℝ n (fun w : ValleySpace ℝ (EuclideanSpace ℝ (Fin 2)) ↦
      Real.sqrt (1 + ‖valleyY w‖ ^ 2)) z :=
    ((contDiff_const.add ((contDiff_norm_sq ℝ (E := EuclideanSpace ℝ (Fin 2))).comp
      (contDiff_valleyY' (n := n)))).contDiffAt).sqrt
      (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne'
  exact (contDiffAt_const.mul (h1.add contDiffAt_const)).mul
    ((contDiff_valleyX' (n := n)).pow 2).contDiffAt

/-- Global smoothness (`ContDiff ℝ n`) of `codim1WitnessH`. -/
theorem contDiff_codim1WitnessH (n : WithTop ℕ∞) : ContDiff ℝ n codim1WitnessH := by
  rw [codim1WitnessH_def, show (fun z : ValleySpace ℝ (EuclideanSpace ℝ (Fin 2)) ↦
      -(6 / 5 : ℝ) * (valleyY z) 0) = fun z ↦ -(6 / 5 : ℝ) *
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) (valleySnd ℝ (EuclideanSpace ℝ (Fin 2)) z) from
      funext fun z ↦ by simp]
  exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp
    (valleySnd ℝ (EuclideanSpace ℝ (Fin 2))).contDiff)

/-- The global minimizer valley of `codim1WitnessG` is $\{0\} \times \mathbb{R}^2$. -/
theorem minimizerValley_codim1WitnessG :
    minimizerValley codim1WitnessG = zeroSharpSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  minimizerValley_eq_zeroSharp_of_factor codim1WitnessG
    (fun z ↦ (1 / 2 : ℝ) * (Real.sqrt (1 + ‖valleyY z‖ ^ 2) + 2))
    (fun _ ↦ rfl) fun _ ↦ by positivity

private theorem gradX_codim1WitnessG (x : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    gradX codim1WitnessG x y = (Real.sqrt (1 + ‖y‖ ^ 2) + 2) * x := by
  rw [gradX_def, gradient_eq_deriv',
    show (fun x' : ℝ ↦ codim1WitnessG (valleyPoint x' y)) =
      fun x' ↦ (1 / 2 : ℝ) * (Real.sqrt (1 + ‖y‖ ^ 2) + 2) * x' ^ 2 from
      funext fun x' ↦ by simp]
  exact ((((hasDerivAt_id' x).fun_pow 2).const_mul
    ((1 / 2 : ℝ) * (Real.sqrt (1 + ‖y‖ ^ 2) + 2))).congr_deriv (by ring)).deriv

private theorem gradY_codim1WitnessG (x : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    gradY codim1WitnessG x y = ((x ^ 2 / 2) / Real.sqrt (1 + ‖y‖ ^ 2)) • y := by
  rw [gradY_def]; refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt]
  rw [show (fun y' : EuclideanSpace ℝ (Fin 2) ↦ codim1WitnessG (valleyPoint x y')) =
      fun y' ↦ ((1 / 2 : ℝ) * x ^ 2) * (Real.sqrt (1 + ‖y'‖ ^ 2) + 2) from
      funext fun y' ↦ by simp; ring]
  refine (((((hasFDerivAt_norm_sq' y).const_add 1).sqrt (by positivity)).add_const 2).const_mul
    ((1 / 2 : ℝ) * x ^ 2)).congr_fderiv ?_
  ext dy; have hpos : 0 < Real.sqrt (1 + ‖y‖ ^ 2) := by positivity
  simp only [toDual_apply_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left,
    RCLike.conj_to_real]
  field_simp [hpos.ne']

/-- Scalar sharpness of `codim1WitnessG` is $S(x, y) = \sqrt{1 + \|y\|^2} + 2$. -/
@[simp] theorem sharpScalar_codim1WitnessG (z : ValleySpace ℝ (EuclideanSpace ℝ (Fin 2))) :
    sharpScalar codim1WitnessG z = Real.sqrt (1 + ‖valleyY z‖ ^ 2) + 2 :=
  sharpScalar_eq_of_sharpHessianOp_eq_smul
    (sharpHessianOp_of_gradX_eq_mul gradX_codim1WitnessG z)

/-- Joint non-vacuity witness on $\mathbb{R} \oplus^\perp \mathbb{R}^2$ ($\dim_{\mathbb{R}} Y = 2$)
satisfying all hypotheses of `result_codimOne_periodic_of_pushing` with exact zero residual and
$\langle \nabla_y h, \nabla_y S \rangle = -18 / 25 < 0$. -/
theorem codim1Witness_joint_nonvacuity :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 ∧
      (∀ n : WithTop ℕ∞, ContDiff ℝ n codim1WitnessG ∧ ContDiff ℝ n codim1WitnessH) ∧
      minimizerValley codim1WitnessG = zeroSharpSubspace ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      (0 : ℝ) < 8 / 13 ∧
      IsMultiscaleExpansion2 codim1WitnessG codim1WitnessH (8 / 13)
        codim1WitnessZ₀ codim1WitnessZ₁ codim1WitnessZ₂ ∧
      (∀ t₁ t₂ t₃, valleyX (codim1WitnessZ₀ t₁ t₂ t₃) = 0) ∧
      (∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (codim1WitnessZ₀ t₁ t₂ t₃)) ∈
        stableValley codim1WitnessG (8 / 13)) ∧
      (8 / 13 : ℝ) *
        sharpScalar codim1WitnessG (valleyPoint 0 (valleyY (codim1WitnessZ₀ 0 0 0))) = 2 ∧
      ⟪gradY codim1WitnessH 0 (valleyY (codim1WitnessZ₀ 0 0 0)),
        gradient (fun y' : EuclideanSpace ℝ (Fin 2) ↦
          sharpScalar codim1WitnessG (valleyPoint 0 y'))
          (valleyY (codim1WitnessZ₀ 0 0 0))⟫_ℝ = -(18 / 25 : ℝ) ∧
      (∀ t₃ : ℝ,
        let y₀ := fun s ↦ valleyY (codim1WitnessZ₀ 0 0 s)
        let gradS := gradient (fun y' ↦ sharpScalar codim1WitnessG (valleyPoint 0 y')) (y₀ t₃)
        let a₁ : ℝ → ℝ := fun s ↦ ⟪valleyX (codim1WitnessZ₁ 0 s t₃), (1 : ℝ)⟫_ℝ
        let u₁ : ℝ → ℝ := fun s ↦ ⟪valleyY (codim1WitnessZ₁ 0 s t₃), gradS⟫_ℝ
        0 < ‖gradS‖ ∧ a₁ 0 ≠ 0 ∧
          ∃ T > 0, Function.Periodic a₁ T ∧ Function.Periodic u₁ T ∧
            0 < periodAverage T (fun s ↦ a₁ s ^ 2) ∧
            periodAverage T (fun s ↦ a₁ s ^ 2) =
              -2 * ⟪gradY codim1WitnessH 0 (y₀ t₃), gradS⟫_ℝ / ‖gradS‖ ^ 2 ∧
            deriv y₀ t₃ = -(8 / 13 : ℝ) • (gradY codim1WitnessH 0 (y₀ t₃) +
              (periodAverage T (fun s ↦ a₁ s ^ 2) / 2) • gradS)) := by
  let y_ref : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (3 / 4 : ℝ)
  have hsq_ref : Real.sqrt (1 + ‖y_ref‖ ^ 2) = 5 / 4 := by
    rw [show ‖y_ref‖ = 3 / 4 by simp [y_ref],
      show (1 : ℝ) + (3 / 4 : ℝ) ^ 2 = (5 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hgradH : ∀ x y,
      gradY codim1WitnessH x y = EuclideanSpace.single (0 : Fin 2) (-(6 / 5 : ℝ)) :=
    gradY_linear_coord0 (-(6 / 5 : ℝ)) fun _ _ ↦ by simp
  have hgradS :
      gradient (fun y' : EuclideanSpace ℝ (Fin 2) ↦
          sharpScalar codim1WitnessG (valleyPoint 0 y')) y_ref =
        EuclideanSpace.single (0 : Fin 2) (3 / 5 : ℝ) := by
    simp_rw [sharpScalar_codim1WitnessG, valleyY_valleyPoint]
    refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt]
    refine ((((hasFDerivAt_norm_sq' y_ref).const_add 1).sqrt
      (by positivity)).add_const 2).congr_fderiv ?_
    ext dy
    simp only [toDual_apply_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, hsq_ref, y_ref,
      EuclideanSpace.inner_single_left, RCLike.conj_to_real]
    ring
  have hpush : ⟪gradY codim1WitnessH 0 y_ref,
      gradient (fun y' : EuclideanSpace ℝ (Fin 2) ↦
        sharpScalar codim1WitnessG (valleyPoint 0 y')) y_ref⟫_ℝ = -(18 / 25 : ℝ) := by
    rw [hgradH, hgradS, EuclideanSpace.inner_single_left, RCLike.conj_to_real]; simp; norm_num
  have hmult : IsMultiscaleExpansion2 codim1WitnessG codim1WitnessH (8 / 13)
      codim1WitnessZ₀ codim1WitnessZ₁ codim1WitnessZ₂ := by
    refine ⟨fun _ ↦ contDiff_const, fun _ ↦ contDiff_const, fun _ ↦ continuous_const,
      ?_, ?_, ?_, ?_⟩
    · intro t₁ t₂ t₃
      refine (Asymptotics.isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [self_mem_nhdsWithin] with ε hε
      set xε : ℝ := Real.sqrt ε * ((-1 : ℝ) ^ t₁ * 2)
      have hgrad_G : gradient codim1WitnessG (valleyPoint xε y_ref) =
          valleyPoint ((13 / 4 : ℝ) * xε) (EuclideanSpace.single (0 : Fin 2) (6 / 5 * ε)) := by
        rw [gradient_valleyPoint ((contDiff_codim1WitnessG 1).differentiable one_ne_zero _),
          gradX_codim1WitnessG, gradY_codim1WitnessG, hsq_ref]
        have hxsq : xε ^ 2 = 4 * ε := by
          dsimp only [xε]
          rw [mul_pow, mul_pow, Real.sq_sqrt hε.le, ← pow_mul, mul_comm t₁ 2, pow_mul]
          norm_num; ring
        apply ValleySpace.ext
        · rw [valleyX_valleyPoint, valleyX_valleyPoint]; ring
        · ext i; rw [valleyY_valleyPoint, valleyY_valleyPoint, hxsq]
          fin_cases i <;> simp [y_ref]; ring
      have hgrad_H : gradient codim1WitnessH (valleyPoint xε y_ref) =
          valleyPoint 0 (EuclideanSpace.single (0 : Fin 2) (-(6 / 5 : ℝ))) := by
        rw [gradient_valleyPoint ((contDiff_codim1WitnessH 1).differentiable one_ne_zero _),
          hgradH xε y_ref]
        apply ValleySpace.ext
        · rw [valleyX_valleyPoint, valleyX_valleyPoint, gradX_def,
            show (fun x' : ℝ ↦ codim1WitnessH (valleyPoint x' y_ref)) =
              fun _ ↦ -(6 / 5 : ℝ) * y_ref 0 from funext fun _ ↦ by simp, gradient_fun_const]
        · rw [valleyY_valleyPoint, valleyY_valleyPoint]
      have hgrad_f : gradient (perturbedLoss codim1WitnessG codim1WitnessH ε)
            (valleyPoint xε y_ref) =
          gradient codim1WitnessG (valleyPoint xε y_ref) +
            ε • gradient codim1WitnessH (valleyPoint xε y_ref) := by
        rw [show perturbedLoss codim1WitnessG codim1WitnessH ε =
            codim1WitnessG + ε • codim1WitnessH from funext fun w ↦ by simp [perturbedLoss_apply],
          TauCeti.gradient_add ((contDiff_codim1WitnessG 1).differentiable one_ne_zero _)
            (((contDiff_codim1WitnessH 1).differentiable one_ne_zero _).const_smul ε),
          TauCeti.gradient_const_smul]; simp
      rw [show multiscaleApprox2 codim1WitnessZ₀ codim1WitnessZ₁ codim1WitnessZ₂ ε (t₁ + 1)
          (t₂ + Real.sqrt ε) (t₃ + ε) = valleyPoint (-xε) y_ref from
          ValleySpace.ext (by simp [xε, pow_succ]) (by simp [y_ref]),
        show multiscaleApprox2 codim1WitnessZ₀ codim1WitnessZ₁ codim1WitnessZ₂ ε t₁ t₂ t₃ =
          valleyPoint xε y_ref from ValleySpace.ext (by simp [xε]) (by simp [y_ref]),
        hgrad_f, hgrad_G, hgrad_H]
      symm; apply ValleySpace.ext
      · simp [valleyX_sub, valleyX_add, valleyX_smul, smul_eq_mul]; ring
      · simp only [valleyY_sub, valleyY_add, valleyY_smul, valleyY_zero, valleyY_valleyPoint,
          sub_self, zero_sub]
        rw [neg_eq_zero, smul_eq_zero]; right; ext i
        simp only [EuclideanSpace.single, PiLp.add_apply, PiLp.single_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.zero_apply]
        split_ifs <;> ring
    · intro t₂ t₃; refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨2, ?_⟩
      rintro _ ⟨t₁, rfl⟩; simp [Metric.mem_closedBall, dist_zero_right, codim1WitnessZ₁_apply]
    · intro _ _; exact Bornology.isBounded_singleton.subset (by rintro _ ⟨_, rfl⟩; rfl)
    · intro _ _; exact Bornology.isBounded_singleton.subset (by rintro _ ⟨_, rfl⟩; rfl)
  have heos : (8 / 13 : ℝ) *
      sharpScalar codim1WitnessG (valleyPoint 0 (valleyY (codim1WitnessZ₀ 0 0 0))) = 2 := by
    simp only [codim1WitnessZ₀_apply, valleyY_valleyPoint, sharpScalar_codim1WitnessG]
    change (8 / 13 : ℝ) * (Real.sqrt (1 + ‖y_ref‖ ^ 2) + 2) = 2; rw [hsq_ref]; norm_num
  have hstab : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (codim1WitnessZ₀ t₁ t₂ t₃)) ∈
      stableValley codim1WitnessG (8 / 13) := fun _ _ _ ↦ by
    rw [mem_stableValley_iff, minimizerValley_codim1WitnessG, valleyPoint_mem_zeroSharpSubspace_iff,
      smul_sharpHessianOp_le_two_iff (Module.finrank_self ℝ) (contDiff_codim1WitnessG 2)]
    exact ⟨rfl, by simpa [codim1WitnessZ₀_apply, valleyY_valleyPoint] using heos.le⟩
  refine ⟨finrank_euclideanSpace_fin,
    fun n ↦ ⟨contDiff_codim1WitnessG n, contDiff_codim1WitnessH n⟩,
    minimizerValley_codim1WitnessG, by norm_num, hmult, fun _ _ _ ↦ by simp, hstab, heos,
    by simpa [codim1WitnessZ₀_apply, valleyY_valleyPoint] using hpush, fun t₃ ↦ ?_⟩
  exact result_codimOne_periodic_of_pushing (Module.finrank_self ℝ) (norm_one (α := ℝ))
    (contDiff_codim1WitnessG 3) (contDiff_codim1WitnessH 1) minimizerValley_codim1WitnessG
    (by norm_num) hmult (fun _ _ _ ↦ by simp) hstab
    (by simpa [codim1WitnessZ₀_apply, valleyY_valleyPoint] using heos)
    (by simpa [codim1WitnessZ₀_apply, valleyY_valleyPoint] using hpush.trans_lt (by norm_num))

end CodimOneExamples

end Papers.arxiv_2609_01034
