module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Tadej, Ricardo Martinez-Garcia,
   Michael Hecht, "Extinction and persistence criteria in non-local Klausmeier model of
   vegetation dynamics on flat landscapes", arXiv:2601.06681 (v2),
   https://arxiv.org/abs/2601.06681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralOperator.RegularKernel
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2601_06681.FunctionSpaces
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.PDE.Spectrum.Basic

import PaperLib.Analysis.IntegralOperator.HilleTamarkinCompact
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Standing Assumptions and Non-Local Dispersal Operator (`arXiv:2601.06681v2`)

This module formalizes the kernel and domain assumptions and the non-local dispersal operator
$\mathcal{L} v = K_J v - v$ on both $C_{0,\Omega}(\mathbb{R}^n)$ and $L^2(\Omega)$ for Tadej,
Martinez-Garcia, and Hecht (`arXiv:2601.06681v2`), proved under standard Lean axioms:

- `IsKlausmeierKernel`: continuity, nonnegativity, positivity at $0$, even symmetry, decay at
  infinity, finite second moment, integrability, and unit mass.
- `HasUniformDirichletEigenbasis`: bounded nonempty open domain $\Omega \subset \mathbb{R}^n$
  admitting a Dirichlet eigenbasis of $-\Delta$ in $L^2(\Omega)$ uniformly bounded in $L^\infty$.
- `dispersalKernelOp` and `dispersalOp` on `CZeroOmega Ω`.
- `dispersalKernelOpL2` and `dispersalOpL2` on $L^2(\Omega)$, compactness and self-adjointness of
  `dispersalKernelOpL2`, compatibility with `CZeroOmega.toLp`, double-integral quadratic-form
  identity `inner_neg_dispersalOpL2_self_eq`, and strict coercivity
  `exists_coercive_neg_dispersalOpL2` for $n \ge 1$.

## Main declarations

- `IsKlausmeierKernel`, `HasUniformDirichletEigenbasis`
- `dispersalKernelOp`, `dispersalOp`, `dispersalOp_eq_integral_diff`
- `dispersalKernelOpL2`, `dispersalOpL2`, `dispersalOpL2_comp_toLp`
- `inner_neg_dispersalOpL2_self_eq`, `inner_neg_dispersalOpL2_self_nonneg`,
  `exists_coercive_neg_dispersalOpL2`

## Source correspondence

- `main.tex` Section 1.1:
  - Kernel assumptions `\label{assumptions_general_kernel}` (`main.tex:150-167`):
    `IsKlausmeierKernel`.
  - Domain eigenfunction bound `\label{assumptions_domain}` (`main.tex:177-187`):
    `HasUniformDirichletEigenbasis`.
  - Non-local dispersal operator `\label{eq:DispersalOperatorDefinition_1}`,
    `\label{EQ:DispersalOperatorDefinition_2}` (`main.tex:168-174`), $L^2$ quadratic form, and
    coercivity (`main.tex:558-568`): `dispersalOp`, `dispersalOpL2`,
    `dispersalOp_eq_integral_diff`, `inner_neg_dispersalOpL2_self_eq`,
    `exists_coercive_neg_dispersalOpL2`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2601_06681

/-! ### Private measure helpers -/

private theorem isFiniteMeasure_restrict_of_isBounded {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).1 hΩb
  exact isFiniteMeasure_restrict.2
    ((measure_mono hR).trans_lt (isCompact_closedBall 0 R).measure_lt_top).ne

/-! ### Standing assumptions on the dispersal kernel and domain -/

section Assumptions

/-- Standing hypotheses on a non-local dispersal kernel $J : \mathbb{R}^n \to \mathbb{R}$. -/
structure IsKlausmeierKernel {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  /-- Continuity of $J$ on $\mathbb{R}^n$. -/
  continuous : Continuous J
  /-- Nonnegativity $J(z) \ge 0$. -/
  nonneg : ∀ z, 0 ≤ J z
  /-- Strict positivity at the origin: $J(0) > 0$. -/
  pos_zero : 0 < J 0
  /-- Even symmetry $J(-z) = J(z)$. -/
  symm : ∀ z, J (-z) = J z
  /-- Decay at infinity: $J(z) \to 0$ as $\|z\| \to \infty$. -/
  tendsto_zero : Tendsto J (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0)
  /-- Finite second moment: $\int_{\mathbb{R}^n} J(z) \|z\|^2\, dz < \infty$. -/
  integrable_mul_norm_sq : Integrable (fun z ↦ J z * ‖z‖ ^ 2)
  /-- Integrability of $J$ on $\mathbb{R}^n$. -/
  integrable : Integrable J
  /-- Unit total mass: $\int_{\mathbb{R}^n} J(z)\, dz = 1$. -/
  integral_eq_one : ∫ z, J z = 1

namespace IsKlausmeierKernel

/-- Any continuous dispersal kernel decaying at infinity is uniformly bounded above on `ℝⁿ`. -/
theorem exists_bound {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J) :
    ∃ M : ℝ, 0 < M ∧ ∀ z, J z ≤ M := by
  obtain ⟨K, hKc, hK⟩ := Filter.mem_cocompact.1
    (hJ.tendsto_zero.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall 0
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    |>.exists_bound_of_continuousOn hJ.continuous.continuousOn
  refine ⟨max 1 M₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z ↦ ?_⟩
  by_cases hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R
  · exact ((le_abs_self _).trans (hM₀ z hz)).trans (le_max_right _ _)
  · exact (hK fun hzK ↦ hz (hR hzK)).le.trans (le_max_left _ _)

/-- Strict positivity of `J(0)` and continuity imply a uniform positive lower bound on a ball
around the origin. -/
theorem exists_pos_ball {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J) :
    ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, δ ≤ J z := by
  have hmem : {z | J 0 / 2 < J z} ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) :=
    hJ.continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hJ.pos_zero))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hmem
  exact ⟨r, J 0 / 2, hr, half_pos hJ.pos_zero, fun z hz ↦ (hball hz).le⟩

end IsKlausmeierKernel

/-- Domain assumption: $\Omega \subset \mathbb{R}^n$ is bounded and nonempty, and admits an
orthonormal Dirichlet eigenbasis $(e_k)_{k \in \mathbb{N}}$ of $-\Delta$ in $L^2(\Omega)$ coming
from $u_k \in H^1_0(\Omega)$ that is uniformly bounded in $L^\infty(\Omega)$. -/
def HasUniformDirichletEigenbasis {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
  (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
  ∃ (e : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (κ : ℕ → ℝ) (u : ℕ → TauCeti.W1p0 volume Ω 2) (C : ℝ),
    0 < C ∧
    (∀ k, TauCeti.W1p.value (u k : TauCeti.W1p volume Ω 2) = e k) ∧
    (∀ (k : ℕ) (v : TauCeti.W1p0 volume Ω 2),
      TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
        (u k : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2) =
        κ k * ⟪e k, TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ) ∧
    (∀ k, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), |e k x| ≤ C)

/-- Definitional unfolding of `HasUniformDirichletEigenbasis`. -/
theorem hasUniformDirichletEigenbasis_def {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    HasUniformDirichletEigenbasis Ω ↔
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
      ∃ (e : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
        (κ : ℕ → ℝ) (u : ℕ → TauCeti.W1p0 volume Ω 2) (C : ℝ),
        0 < C ∧
        (∀ k, TauCeti.W1p.value (u k : TauCeti.W1p volume Ω 2) = e k) ∧
        (∀ (k : ℕ) (v : TauCeti.W1p0 volume Ω 2),
          TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
            (u k : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2) =
            κ k * ⟪e k, TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ) ∧
        (∀ k, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), |e k x| ≤ C) :=
  Iff.rfl

/-- Boundedness of a domain satisfying `HasUniformDirichletEigenbasis`. -/
theorem HasUniformDirichletEigenbasis.isBounded {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (h : HasUniformDirichletEigenbasis Ω) :
    IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) := h.1

/-- Nonemptiness of a domain satisfying `HasUniformDirichletEigenbasis`. -/
theorem HasUniformDirichletEigenbasis.nonempty {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (h : HasUniformDirichletEigenbasis Ω) :
    (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty := h.2.1

/-- Every weak Dirichlet eigenvalue of $-\Delta$ in an orthonormal $L^2(\Omega)$ eigenbasis on a
bounded domain ($n \ge 1$) is strictly positive. -/
theorem HasUniformDirichletEigenbasis.eigenvalue_pos {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {e : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))}
    {κ : ℕ → ℝ} {u : ℕ → TauCeti.W1p0 volume Ω 2}
    (hval : ∀ k, TauCeti.W1p.value (u k : TauCeti.W1p volume Ω 2) = e k)
    (heq : ∀ (k : ℕ) (v : TauCeti.W1p0 volume Ω 2),
      TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
        (u k : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2) =
        κ k * ⟪e k, TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ)
    (k : ℕ) : 0 < κ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨hcoeff, hcoercive⟩ := TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded hΩb
  refine TauCeti.PDE.pos_of_isDirichletEigenvalue hcoeff hcoercive
    ((TauCeti.PDE.isDirichletEigenvalue_iff _).2 ⟨u k, fun h0 ↦ ?_, fun v ↦ ?_⟩)
  · have he0 : e k = 0 := by rw [← hval k, ← TauCeti.W1p0.valueL_apply, h0, map_zero]
    have hnorm : ‖e k‖ = 1 := e.orthonormal.1 k
    rw [he0, norm_zero] at hnorm; exact zero_ne_one hnorm
  · simpa only [hval k] using heq k v

end Assumptions

/-! ### Non-local dispersal operator on `C_{0,Ω}(ℝⁿ)` and `L²(Ω)` -/

section DispersalOperator

variable {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}

private theorem integrable_kernel_sub_left (hJ : IsKlausmeierKernel J)
    (x : EuclideanSpace ℝ (Fin n)) : Integrable (fun y ↦ J (x - y)) := by
  have hsub : (fun y ↦ J (x - y)) = fun y ↦ J (y - x) := funext fun y ↦ by
    rw [← hJ.symm (y - x), neg_sub]
  rw [hsub]; exact hJ.integrable.comp_sub_right x

private theorem integral_kernel_sub_left (hJ : IsKlausmeierKernel J)
    (x : EuclideanSpace ℝ (Fin n)) : ∫ y, J (x - y) = 1 := by
  have hsub : (fun y ↦ J (x - y)) = fun y ↦ J (y - x) := funext fun y ↦ by
    rw [← hJ.symm (y - x), neg_sub]
  rw [hsub, integral_sub_right_eq_self J x, hJ.integral_eq_one]

private theorem integrableOn_kernel_mul_cZeroOmega (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (v : CZeroOmega Ω) (x : EuclideanSpace ℝ (Fin n)) :
    IntegrableOn (fun y ↦ J (x - y) * v y) (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  refine ((integrable_kernel_sub_left hJ x).restrict.const_mul ‖v‖).mono' ?_ ?_
  · exact (hJ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      (v.continuousOn.aestronglyMeasurable
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) Ω.isOpen.measurableSet)
  · exact Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right (v.norm_apply_le y) (hJ.nonneg _)

private theorem abs_integral_kernel_mul_cZeroOmega_le (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (v : CZeroOmega Ω) (x : EuclideanSpace ℝ (Fin n)) :
    |∫ y in (Ω : Set (EuclideanSpace ℝ (Fin n))), J (x - y) * v y| ≤ ‖v‖ :=
  calc |∫ y in (Ω : Set _), J (x - y) * v y|
      ≤ ∫ y in (Ω : Set _), ‖J (x - y) * v y‖ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun y ↦ J (x - y) * v y) (μ := volume.restrict (Ω : Set _))
    _ ≤ ∫ y in (Ω : Set _), J (x - y) * ‖v‖ := by
        refine setIntegral_mono_on (integrableOn_kernel_mul_cZeroOmega hJ v x).norm
          ((integrable_kernel_sub_left hJ x).integrableOn.mul_const _)
          Ω.isOpen.measurableSet fun y _ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg _)]
        exact mul_le_mul_of_nonneg_left (v.norm_apply_le y) (hJ.nonneg _)
    _ ≤ ∫ y, J (x - y) * ‖v‖ := setIntegral_le_integral
        ((integrable_kernel_sub_left hJ x).mul_const _)
        (Eventually.of_forall fun _ ↦ mul_nonneg (hJ.nonneg _) (norm_nonneg v))
    _ = ‖v‖ := by rw [integral_mul_const, integral_kernel_sub_left hJ x, one_mul]

private theorem continuous_integral_kernel_mul_cZeroOmega (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (v : CZeroOmega Ω) :
    Continuous fun x ↦ ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin n))), J (x - y) * v y := by
  obtain ⟨M, hMpos, hMJ⟩ := hJ.exists_bound
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict_of_isBounded hΩb
  refine continuous_of_dominated (bound := fun _ ↦ M * ‖v‖)
    (fun x ↦ (integrableOn_kernel_mul_cZeroOmega hJ v x).aestronglyMeasurable)
    (fun x ↦ Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg _)]
      exact mul_le_mul (hMJ _) (v.norm_apply_le y) (abs_nonneg _) hMpos.le)
    (integrable_const _) (Eventually.of_forall fun _ ↦
      (hJ.continuous.comp (continuous_id.sub continuous_const)).mul continuous_const)

/-- The non-local convolution kernel operator $(K_J v)(x) = \int_\Omega J(x - y) v(y)\, dy$ for
$x \in \Omega$ (and $0$ outside $\Omega$) on $C_{0,\Omega}(\mathbb{R}^n)$. -/
@[expose]
def dispersalKernelOp (hJ : IsKlausmeierKernel J) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    CZeroOmega Ω →L[ℝ] CZeroOmega Ω :=
  LinearMap.mkContinuous
    { toFun v :=
        { toFun := (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
            fun x ↦ ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin n))), J (x - y) * v y
          continuousOn' := by
            exact (continuous_integral_kernel_mul_cZeroOmega hJ hΩb v).continuousOn.congr
              fun x hx ↦ Set.indicator_of_mem hx _
          bddAbove' := by
            refine ⟨‖v‖, ?_⟩; rintro _ ⟨x, rfl⟩
            simpa only [Set.indicator_of_mem x.2] using
              abs_integral_kernel_mul_cZeroOmega_le hJ v x.1
          zero_outside' x hx := by simp [hx] }
      map_add' u v := by
        ext x; by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
        · simp only [CZeroOmega.coe_mk, Set.indicator_of_mem hx, CZeroOmega.add_apply]
          have hadd : (fun y ↦ J (x - y) * (u y + v y)) =
              fun y ↦ J (x - y) * u y + J (x - y) * v y := funext fun y ↦ mul_add _ _ _
          rw [hadd, integral_add (integrableOn_kernel_mul_cZeroOmega hJ u x)
            (integrableOn_kernel_mul_cZeroOmega hJ v x)]
        · simp [hx]
      map_smul' c v := by
        ext x; by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
        · simp only [CZeroOmega.coe_mk, Set.indicator_of_mem hx, RingHom.id_apply,
            CZeroOmega.smul_apply]
          have hsmul : (fun y ↦ J (x - y) * (c * v y)) = fun y ↦ c * (J (x - y) * v y) := by
            ext y; ring
          rw [hsmul, integral_const_mul]
        · simp [hx] }
    1 fun v ↦ by
      rw [one_mul, CZeroOmega.norm_le_iff_mem]
      refine ⟨norm_nonneg v, fun x hx ↦ ?_⟩
      simpa [hx] using abs_integral_kernel_mul_cZeroOmega_le hJ v x

/-- Evaluation of `dispersalKernelOp` at points inside `Ω`. -/
@[simp] theorem dispersalKernelOp_apply_mem (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (v : CZeroOmega Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (Ω : Set _)) :
    dispersalKernelOp hJ Ω hΩb v x =
      ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin n))), J (x - y) * v y := by
  simp [dispersalKernelOp, LinearMap.mkContinuous_apply, hx]

/-- Evaluation of `dispersalKernelOp` at points outside `Ω`. -/
@[simp] theorem dispersalKernelOp_apply_notMem (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (v : CZeroOmega Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ (Ω : Set _)) :
    dispersalKernelOp hJ Ω hΩb v x = 0 := by
  simp [dispersalKernelOp, LinearMap.mkContinuous_apply, hx]

/-- Operator-norm contraction bound `‖dispersalKernelOp‖ ≤ 1` on `CZeroOmega Ω`. -/
theorem norm_dispersalKernelOp_le (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ‖dispersalKernelOp hJ Ω hΩb‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Positivity preservation of `dispersalKernelOp` on nonnegative functions in `CZeroOmega Ω`. -/
theorem dispersalKernelOp_nonneg (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {v : CZeroOmega Ω}
    (hv : ∀ x, 0 ≤ v x) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ dispersalKernelOp hJ Ω hΩb v x := by
  by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
  · rw [dispersalKernelOp_apply_mem hJ Ω hΩb v hx]
    exact setIntegral_nonneg Ω.isOpen.measurableSet fun y _ ↦ mul_nonneg (hJ.nonneg _) (hv y)
  · rw [dispersalKernelOp_apply_notMem hJ Ω hΩb v hx]

/-- The non-local dispersal operator $\mathcal{L} v = K_J v - v$ on $C_{0,\Omega}(\mathbb{R}^n)$. -/
@[expose]
def dispersalOp (hJ : IsKlausmeierKernel J) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    CZeroOmega Ω →L[ℝ] CZeroOmega Ω :=
  dispersalKernelOp hJ Ω hΩb - ContinuousLinearMap.id ℝ (CZeroOmega Ω)

/-- Definitional formula `dispersalOp = dispersalKernelOp - id` on `CZeroOmega Ω`. -/
theorem dispersalOp_def (hJ : IsKlausmeierKernel J) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    dispersalOp hJ Ω hΩb = dispersalKernelOp hJ Ω hΩb - ContinuousLinearMap.id ℝ (CZeroOmega Ω) :=
  rfl

/-- Evaluation of `dispersalOp` at points inside `Ω`. -/
@[simp] theorem dispersalOp_apply_mem (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (v : CZeroOmega Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (Ω : Set _)) :
    dispersalOp hJ Ω hΩb v x =
      (∫ y in (Ω : Set (EuclideanSpace ℝ (Fin n))), J (x - y) * v y) - v x := by
  simp [dispersalOp, hx]

/-- Evaluation of `dispersalOp` at points outside `Ω`. -/
@[simp] theorem dispersalOp_apply_notMem (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (v : CZeroOmega Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ (Ω : Set _)) :
    dispersalOp hJ Ω hΩb v x = 0 := by
  simp [dispersalOp, v.zero_of_notMem hx, hx]

/-- Equivalence between the domain-restricted integral formula and the whole-space difference
integral `(1_Ω(x)) ∫_{ℝⁿ} J(x - y)(v(y) - v(x)) dy` for `dispersalOp`. -/
theorem dispersalOp_eq_integral_diff (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (v : CZeroOmega Ω)
    (x : EuclideanSpace ℝ (Fin n)) :
    dispersalOp hJ Ω hΩb v x =
      (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
        (fun x ↦ ∫ y, J (x - y) * (v y - v x)) x := by
  by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
  · rw [Set.indicator_of_mem hx, dispersalOp_apply_mem hJ Ω hΩb v hx]
    have hint1 : Integrable (fun y ↦ J (x - y) * v y) := by
      rw [← integrableOn_univ, show (univ : Set _) = (Ω : Set _) ∪ (Ω : Set _)ᶜ by simp,
        integrableOn_union]
      exact ⟨integrableOn_kernel_mul_cZeroOmega hJ v x,
        integrableOn_zero.congr_fun (fun y hy ↦ by simp [v.zero_of_notMem hy])
          Ω.isOpen.isClosed_compl.measurableSet⟩
    have heq1 : ∫ y in (Ω : Set _), J (x - y) * v y = ∫ y, J (x - y) * v y :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by simp [v.zero_of_notMem hy]
    have heq2 : ∫ y, J (x - y) * v x = v x := by
      rw [integral_mul_const, integral_kernel_sub_left hJ x, one_mul]
    conv_lhs =>
      rw [heq1, ← heq2, ← integral_sub hint1 ((integrable_kernel_sub_left hJ x).mul_const (v x))]
    congr 1; ext y; ring
  · simp [hx]

/-- Operator-norm bound `‖dispersalOp‖ ≤ 2` on `CZeroOmega Ω`. -/
theorem norm_dispersalOp_le (hJ : IsKlausmeierKernel J) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ‖dispersalOp hJ Ω hΩb‖ ≤ 2 := by
  rw [dispersalOp_def]
  calc ‖dispersalKernelOp hJ Ω hΩb - ContinuousLinearMap.id ℝ (CZeroOmega Ω)‖
      ≤ ‖dispersalKernelOp hJ Ω hΩb‖ + ‖ContinuousLinearMap.id ℝ (CZeroOmega Ω)‖ :=
        norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (norm_dispersalKernelOp_le hJ Ω hΩb) ContinuousLinearMap.norm_id_le
    _ = 2 := by norm_num

/-- Non-local maximum principle at a nonnegative interior maximum: `(ℒ v)(x) ≤ 0`. -/
theorem dispersalOp_apply_le_zero_of_isMax (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {v : CZeroOmega Ω}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (Ω : Set _))
    (hmax : ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), v y ≤ v x) (hx0 : 0 ≤ v x) :
    dispersalOp hJ Ω hΩb v x ≤ 0 := by
  rw [dispersalOp_apply_mem hJ Ω hΩb v hx, sub_nonpos]
  calc ∫ y in (Ω : Set _), J (x - y) * v y
      ≤ ∫ y in (Ω : Set _), J (x - y) * v x :=
        setIntegral_mono_on (integrableOn_kernel_mul_cZeroOmega hJ v x)
          ((integrable_kernel_sub_left hJ x).integrableOn.mul_const _)
          Ω.isOpen.measurableSet fun y hy ↦ mul_le_mul_of_nonneg_left (hmax y hy) (hJ.nonneg _)
    _ ≤ ∫ y, J (x - y) * v x := setIntegral_le_integral
        ((integrable_kernel_sub_left hJ x).mul_const _)
        (Eventually.of_forall fun _ ↦ mul_nonneg (hJ.nonneg _) hx0)
    _ = v x := by rw [integral_mul_const, integral_kernel_sub_left hJ x, one_mul]

/-- Non-local minimum principle at a nonpositive interior minimum: `0 ≤ (ℒ v)(x)`. -/
theorem zero_le_dispersalOp_apply_of_isMin_nonpos (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {v : CZeroOmega Ω}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (Ω : Set _))
    (hmin : ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), v x ≤ v y) (hx0 : v x ≤ 0) :
    0 ≤ dispersalOp hJ Ω hΩb v x := by
  rw [dispersalOp_eq_integral_diff hJ Ω hΩb v x, Set.indicator_of_mem hx]
  refine integral_nonneg fun y ↦ mul_nonneg (hJ.nonneg _) (sub_nonneg.2 ?_)
  by_cases hy : y ∈ (Ω : Set _)
  · exact hmin y hy
  · rwa [v.zero_of_notMem hy]

/-! #### `L^2` realization of the dispersal operator -/

private theorem memLp_kernel_prod (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    MemLp (Function.uncurry fun x y ↦ J (x - y)) 2
      ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict_of_isBounded hΩb
  have hmeas : AEStronglyMeasurable (Function.uncurry fun x y ↦ J (x - y)) (μ.prod μ) :=
    (hJ.continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  obtain ⟨M, _, hMJ⟩ := hJ.exists_bound
  have hbound : eLpNorm (Function.uncurry fun x y ↦ J (x - y)) 2 (μ.prod μ) ≤
      (μ.prod μ) univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal M :=
    eLpNorm_le_of_ae_bound hmeas (Eventually.of_forall fun z ↦ by
      rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg (hJ.nonneg _)]
      exact hMJ _)
  exact hbound.trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_lt_top (μ.prod μ) univ).ne)
    ENNReal.ofReal_lt_top)

private theorem regularKernel_dispersal (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IsRegularKernelLp (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) 2
      (fun x y ↦ J (x - y)) :=
  isRegularKernelLp_two_of_memLp (memLp_kernel_prod hJ Ω hΩb)

/-- The non-local convolution kernel operator on $L^2(\Omega)$. -/
def dispersalKernelOpL2 (hJ : IsKlausmeierKernel J) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  regularKernelCLM (fun x y ↦ J (x - y)) 2 (regularKernel_dispersal hJ Ω hΩb)

/-- Almost-everywhere integral formula for `dispersalKernelOpL2` on $L^2(\Omega)$. -/
theorem coeFn_dispersalKernelOpL2 (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    (dispersalKernelOpL2 hJ Ω hΩb u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin n))), J (x - y) * u y :=
  coeFn_regularKernelCLM (regularKernel_dispersal hJ Ω hΩb) u

/-- Hilbert–Schmidt compactness of `dispersalKernelOpL2` on $L^2(\Omega)$ for bounded $\Omega$. -/
theorem isCompactOperator_dispersalKernelOpL2 (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IsCompactOperator (dispersalKernelOpL2 hJ Ω hΩb) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict_of_isBounded hΩb
  exact isCompactOperator_regularKernelCLM_two (memLp_kernel_prod hJ Ω hΩb)
    (regularKernel_dispersal hJ Ω hΩb)

/-- Self-adjointness of `dispersalKernelOpL2` on $L^2(\Omega)$ from even kernel symmetry. -/
theorem isSelfAdjoint_dispersalKernelOpL2 (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IsSelfAdjoint (dispersalKernelOpL2 hJ Ω hΩb) :=
  isSelfAdjoint_regularKernelCLM_two (memLp_kernel_prod hJ Ω hΩb)
    (regularKernel_dispersal hJ Ω hΩb) fun x y ↦ by
      simp only [star_trivial]; simpa only [neg_sub] using (hJ.symm (y - x)).symm

/-- Symmetry of `dispersalKernelOpL2` with respect to the real $L^2(\Omega)$ inner product. -/
theorem isSymmetric_dispersalKernelOpL2 (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    (dispersalKernelOpL2 hJ Ω hΩb :
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).IsSymmetric :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
    (isSelfAdjoint_dispersalKernelOpL2 hJ Ω hΩb)

private theorem lintegral_enorm_kernel_sub_left_le (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ y in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖J (x - y)‖ₑ ≤ 1 := by
  calc ∫⁻ y in (Ω : Set _), ‖J (x - y)‖ₑ
      ≤ ∫⁻ y, ‖J (x - y)‖ₑ := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ y, J (x - y)) := by
        rw [ofReal_integral_eq_lintegral_ofReal (integrable_kernel_sub_left hJ x)
          (Eventually.of_forall fun _ ↦ hJ.nonneg _)]
        exact lintegral_congr fun _ ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (hJ.nonneg _)]
    _ = 1 := by rw [integral_kernel_sub_left hJ x, ENNReal.ofReal_one]

/-- Schur-test operator-norm bound `‖dispersalKernelOpL2‖ ≤ 1` on $L^2(\Omega)$. -/
theorem norm_dispersalKernelOpL2_le (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ‖dispersalKernelOpL2 hJ Ω hΩb‖ ≤ 1 := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  refine norm_regularKernelCLM_le (regularKernel_dispersal hJ Ω hΩb) (C := 1) fun g hg ↦ ?_
  have hA : ∀ᵐ x ∂μ, ∫⁻ y, ‖J (x - y)‖ₑ ∂μ ≤ (1 : ℝ≥0) :=
    Eventually.of_forall fun x ↦ by simpa using lintegral_enorm_kernel_sub_left_le hJ Ω x
  have hB : ∀ᵐ y ∂μ, ∫⁻ x, ‖J (x - y)‖ₑ ∂μ ≤ (1 : ℝ≥0) := Eventually.of_forall fun y ↦ by
    have heq : (fun x ↦ ‖J (x - y)‖ₑ) = fun x ↦ ‖J (y - x)‖ₑ := funext fun x ↦ by
      rw [← hJ.symm (x - y), neg_sub]
    rw [heq]; simpa using lintegral_enorm_kernel_sub_left_le hJ Ω y
  simpa using TauCeti.eLpNorm_lintegral_mul_le (p := 2)
    (regularKernel_dispersal hJ Ω hΩb).aestronglyMeasurable.eNorm hg one_le_two hA hB

/-- Compatibility of `dispersalKernelOpL2` and `dispersalKernelOp` under `CZeroOmega.toLp`. -/
theorem dispersalKernelOpL2_comp_toLp (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (v : CZeroOmega Ω) :
    dispersalKernelOpL2 hJ Ω hΩb (CZeroOmega.toLp Ω 2 hΩb v) =
      CZeroOmega.toLp Ω 2 hΩb (dispersalKernelOp hJ Ω hΩb v) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_dispersalKernelOpL2 hJ Ω hΩb (CZeroOmega.toLp Ω 2 hΩb v),
    CZeroOmega.coeFn_toLp Ω 2 hΩb (dispersalKernelOp hJ Ω hΩb v),
    ae_restrict_mem Ω.isOpen.measurableSet] with x hx1 hx2 hxΩ
  rw [hx1, hx2, dispersalKernelOp_apply_mem hJ Ω hΩb v hxΩ]
  refine integral_congr_ae ?_
  filter_upwards [CZeroOmega.coeFn_toLp Ω 2 hΩb v] with y hy; rw [hy]

/-- The non-local dispersal operator $\mathcal{L} v = K_J v - v$ on $L^2(\Omega)$. -/
@[expose]
def dispersalOpL2 (hJ : IsKlausmeierKernel J) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  dispersalKernelOpL2 hJ Ω hΩb - ContinuousLinearMap.id ℝ _

/-- Definitional formula `dispersalOpL2 = dispersalKernelOpL2 - id` on $L^2(\Omega)$. -/
theorem dispersalOpL2_def (hJ : IsKlausmeierKernel J) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    dispersalOpL2 hJ Ω hΩb = dispersalKernelOpL2 hJ Ω hΩb - ContinuousLinearMap.id ℝ _ := rfl

/-- Almost-everywhere integral formula for `dispersalOpL2` on $L^2(\Omega)$. -/
theorem coeFn_dispersalOpL2 (hJ : IsKlausmeierKernel J) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    (dispersalOpL2 hJ Ω hΩb u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ (∫ y in (Ω : Set (EuclideanSpace ℝ (Fin n))), J (x - y) * u y) - u x := by
  have h0 : dispersalOpL2 hJ Ω hΩb u = dispersalKernelOpL2 hJ Ω hΩb u - u := by
    rw [dispersalOpL2_def, sub_apply, ContinuousLinearMap.id_apply]
  rw [h0]
  filter_upwards [Lp.coeFn_sub (dispersalKernelOpL2 hJ Ω hΩb u) u,
    coeFn_dispersalKernelOpL2 hJ Ω hΩb u] with x hx1 hx2
  rw [hx1, Pi.sub_apply, hx2]

/-- Self-adjointness of `dispersalOpL2` on $L^2(\Omega)$. -/
theorem isSelfAdjoint_dispersalOpL2 (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IsSelfAdjoint (dispersalOpL2 hJ Ω hΩb) :=
  (isSelfAdjoint_dispersalKernelOpL2 hJ Ω hΩb).sub
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun _ _ ↦ rfl)

/-- Symmetry of `dispersalOpL2` with respect to the real $L^2(\Omega)$ inner product. -/
theorem isSymmetric_dispersalOpL2 (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    (dispersalOpL2 hJ Ω hΩb :
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).IsSymmetric :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (isSelfAdjoint_dispersalOpL2 hJ Ω hΩb)

/-- Operator-norm bound `‖dispersalOpL2‖ ≤ 2` on $L^2(\Omega)$. -/
theorem norm_dispersalOpL2_le (hJ : IsKlausmeierKernel J) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ‖dispersalOpL2 hJ Ω hΩb‖ ≤ 2 := by
  rw [dispersalOpL2_def]
  calc ‖dispersalKernelOpL2 hJ Ω hΩb - ContinuousLinearMap.id ℝ _‖
      ≤ ‖dispersalKernelOpL2 hJ Ω hΩb‖ + ‖ContinuousLinearMap.id ℝ
          (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (norm_dispersalKernelOpL2_le hJ Ω hΩb) ContinuousLinearMap.norm_id_le
    _ = 2 := by norm_num

/-- Compatibility of `dispersalOpL2` and `dispersalOp` under `CZeroOmega.toLp`. -/
theorem dispersalOpL2_comp_toLp (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (v : CZeroOmega Ω) :
    dispersalOpL2 hJ Ω hΩb (CZeroOmega.toLp Ω 2 hΩb v) =
      CZeroOmega.toLp Ω 2 hΩb (dispersalOp hJ Ω hΩb v) := by
  rw [dispersalOpL2_def, sub_apply, ContinuousLinearMap.id_apply,
    dispersalKernelOpL2_comp_toLp, dispersalOp_def, sub_apply,
    ContinuousLinearMap.id_apply, map_sub]

private theorem memLp_indicator_lp (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    MemLp ((Ω : Set (EuclideanSpace ℝ (Fin n))).indicator v) 2 volume := by
  rw [MemLp, eLpNorm_indicator_eq_eLpNorm_restrict Ω.isOpen.measurableSet.nullMeasurableSet]
  exact (Lp.memLp v).eLpNorm_lt_top

private theorem integral_sq_indicator_lp (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ∫ x, ((Ω : Set (EuclideanSpace ℝ (Fin n))).indicator v x) ^ 2 = ‖v‖ ^ 2 := by
  rw [show (fun x ↦ ((Ω : Set _).indicator v x) ^ 2) =
      (Ω : Set _).indicator (fun x ↦ v x ^ 2) from funext fun x ↦ by
        by_cases hx : x ∈ (Ω : Set _) <;> simp [hx],
    integral_indicator Ω.isOpen.measurableSet, ← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq])

private theorem integrable_kernel_mul_sq_left (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      J (p.1 - p.2) * ((Ω : Set (EuclideanSpace ℝ (Fin n))).indicator v p.1) ^ 2)
      (volume.prod volume) := by
  let vt := (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator v
  have hm : AEStronglyMeasurable (Function.uncurry fun x y ↦ J (x - y) * vt x ^ 2)
      (volume.prod volume) :=
    (hJ.continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
      ((memLp_indicator_lp Ω v).aestronglyMeasurable.comp_fst.pow 2)
  change Integrable (Function.uncurry fun x y ↦ J (x - y) * vt x ^ 2) (volume.prod volume)
  rw [integrable_prod_iff hm]
  refine ⟨Eventually.of_forall fun x ↦ ?_,
    (memLp_indicator_lp Ω v).integrable_sq.congr (Eventually.of_forall fun x ↦ ?_)⟩
  · simpa only [Function.uncurry_apply_pair] using (integrable_kernel_sub_left hJ x).mul_const _
  · have hn : (fun y ↦ ‖J (x - y) * vt x ^ 2‖) = fun y ↦ J (x - y) * vt x ^ 2 := funext fun _ ↦
      Real.norm_of_nonneg (mul_nonneg (hJ.nonneg _) (sq_nonneg _))
    simp_rw [Function.uncurry_apply_pair, hn, integral_mul_const, integral_kernel_sub_left hJ x,
      one_mul]; rfl

private theorem integrable_kernel_mul_sq_right (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      J (p.1 - p.2) * ((Ω : Set (EuclideanSpace ℝ (Fin n))).indicator v p.2) ^ 2)
      (volume.prod volume) :=
  ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).integrable_comp_of_integrable
    (integrable_kernel_mul_sq_left hJ Ω v)).congr
    (Eventually.of_forall fun p ↦ by
      simp only [Function.comp_apply, Prod.swap]
      rw [← neg_sub, hJ.symm])

private theorem integrable_kernel_mul_prod (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      J (p.1 - p.2) * ((Ω : Set (EuclideanSpace ℝ (Fin n))).indicator v p.1 *
        (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator v p.2)) (volume.prod volume) := by
  let vt := (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator v
  have hm : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      J (p.1 - p.2) * (vt p.1 * vt p.2)) (volume.prod volume) :=
    (hJ.continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
      ((memLp_indicator_lp Ω v).aestronglyMeasurable.comp_fst.mul
        (memLp_indicator_lp Ω v).aestronglyMeasurable.comp_snd)
  refine ((integrable_kernel_mul_sq_left hJ Ω v).add
    (integrable_kernel_mul_sq_right hJ Ω v)).const_mul (1 / 2 : ℝ) |>.mono' hm
    (Eventually.of_forall fun ⟨x, y⟩ ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg _), abs_mul]
  have hsq : |vt x| * |vt y| ≤ (vt x ^ 2 + vt y ^ 2) / 2 := by
    nlinarith [sq_nonneg (|vt x| - |vt y|), sq_abs (vt x), sq_abs (vt y)]
  calc J (x - y) * (|vt x| * |vt y|)
      ≤ J (x - y) * ((vt x ^ 2 + vt y ^ 2) / 2) := mul_le_mul_of_nonneg_left hsq (hJ.nonneg _)
    _ = 1 / 2 * (J (x - y) * vt x ^ 2 + J (x - y) * vt y ^ 2) := by ring

private theorem integrable_kernel_mul_diff_sq (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      J (p.1 - p.2) * ((Ω : Set (EuclideanSpace ℝ (Fin n))).indicator v p.1 -
        (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator v p.2) ^ 2) (volume.prod volume) := by
  let vt := (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator v
  have hexp : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      J (p.1 - p.2) * (vt p.1 - vt p.2) ^ 2) =
      (fun p ↦ J (p.1 - p.2) * vt p.1 ^ 2 + J (p.1 - p.2) * vt p.2 ^ 2 -
        2 * (J (p.1 - p.2) * (vt p.1 * vt p.2))) := funext fun p ↦ by ring
  rw [hexp]
  exact ((integrable_kernel_mul_sq_left hJ Ω v).add
    (integrable_kernel_mul_sq_right hJ Ω v)).sub ((integrable_kernel_mul_prod hJ Ω v).const_mul 2)

/-- Quadratic-form energy identity for $-\mathcal{L}$ on $L^2(\Omega)$:
$\langle -\mathcal{L} v, v \rangle_{L^2(\Omega)} =
\frac{1}{2} \int_{\mathbb{R}^n \times \mathbb{R}^n}
J(x - y)(\tilde{v}(x) - \tilde{v}(y))^2\, d(x, y)$, where $\tilde{v} = \mathbf{1}_\Omega v$. -/
theorem inner_neg_dispersalOpL2_self_eq (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ⟪-(dispersalOpL2 hJ Ω hΩb v), v⟫_ℝ =
      (1 / 2 : ℝ) * ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        J (p.1 - p.2) * ((Ω : Set (EuclideanSpace ℝ (Fin n))).indicator v p.1 -
          (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator v p.2) ^ 2 := by
  let vt := (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator v
  have h1 := integrable_kernel_mul_sq_left hJ Ω v
  have h2 := integrable_kernel_mul_sq_right hJ Ω v
  have h12 := integrable_kernel_mul_prod hJ Ω v
  have hsub : ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      J (p.1 - p.2) * (vt p.1 - vt p.2) ^ 2 =
      (∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        J (p.1 - p.2) * vt p.1 ^ 2 ∂(volume.prod volume)) +
      (∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        J (p.1 - p.2) * vt p.2 ^ 2 ∂(volume.prod volume)) -
      2 * ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        J (p.1 - p.2) * (vt p.1 * vt p.2) ∂(volume.prod volume) := by
    have hs := integral_sub (h1.add h2) (h12.const_mul 2)
    dsimp only [Pi.add_apply] at hs
    rw [integral_add h1 h2, integral_const_mul] at hs
    rw [Measure.volume_eq_prod]
    refine (integral_congr_ae (Eventually.of_forall fun p ↦ ?_)).trans hs
    dsimp only [vt, Pi.add_apply]; ring
  have hI1 : ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      J (p.1 - p.2) * vt p.1 ^ 2 ∂(volume.prod volume) = ‖v‖ ^ 2 := by
    dsimp only [vt]
    rw [integral_prod _ h1]
    simp_rw [integral_mul_const, integral_kernel_sub_left hJ, one_mul]
    exact integral_sq_indicator_lp Ω v
  have hI2 : ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      J (p.1 - p.2) * vt p.2 ^ 2 ∂(volume.prod volume) = ‖v‖ ^ 2 := by
    dsimp only [vt]
    rw [integral_prod_symm _ h2]
    have hsym : ∀ y, ∫ x, J (x - y) * ((Ω : Set _).indicator v y) ^ 2 =
        ((Ω : Set _).indicator v y) ^ 2 := fun y ↦ by
      have heq : (fun x ↦ J (x - y) * ((Ω : Set _).indicator v y) ^ 2) =
          fun x ↦ J (y - x) * ((Ω : Set _).indicator v y) ^ 2 :=
        funext fun x ↦ by rw [← hJ.symm (x - y), neg_sub]
      rw [heq, integral_mul_const, integral_kernel_sub_left hJ y, one_mul]
    simp_rw [hsym]; exact integral_sq_indicator_lp Ω v
  have hI12 : ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      J (p.1 - p.2) * (vt p.1 * vt p.2) ∂(volume.prod volume) =
      ⟪dispersalKernelOpL2 hJ Ω hΩb v, v⟫_ℝ := by
    dsimp only [vt]
    rw [integral_prod _ h12]
    have hinner : ⟪dispersalKernelOpL2 hJ Ω hΩb v, v⟫_ℝ = ∫ x, vt x * ∫ y, J (x - y) * vt y := by
      rw [L2.inner_def]
      have hlhs : ∫ x in (Ω : Set _), dispersalKernelOpL2 hJ Ω hΩb v x * v x =
          ∫ x in (Ω : Set _), v x * ∫ y in (Ω : Set _), J (x - y) * v y :=
        integral_congr_ae ((coeFn_dispersalKernelOpL2 hJ Ω hΩb v).mono fun x hx ↦ by
          dsimp only; rw [hx, mul_comm])
      rw [show (∫ x in (Ω : Set _), ⟪dispersalKernelOpL2 hJ Ω hΩb v x, v x⟫_ℝ) =
          ∫ x in (Ω : Set _), dispersalKernelOpL2 hJ Ω hΩb v x * v x from
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only; rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]),
        hlhs, ← integral_indicator Ω.isOpen.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ (Ω : Set _)
      · simp only [Set.indicator_of_mem hx, vt]; congr 1
        rw [← integral_indicator Ω.isOpen.measurableSet]; congr 1; ext y
        by_cases hy : y ∈ (Ω : Set _) <;> simp [hy]
      · simp [Set.indicator_of_notMem hx, vt]
    rw [hinner]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hfun : (fun y ↦ J (x - y) * ((Ω : Set _).indicator v x * (Ω : Set _).indicator v y)) =
        fun y ↦ (Ω : Set _).indicator v x * (J (x - y) * (Ω : Set _).indicator v y) :=
      funext fun y ↦ by ring
    rw [hfun, integral_const_mul, mul_comm]
  change _ = (1 / 2 : ℝ) * ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
    J (p.1 - p.2) * (vt p.1 - vt p.2) ^ 2
  rw [hsub, hI1, hI2, hI12, inner_neg_left, dispersalOpL2_def, sub_apply,
    ContinuousLinearMap.id_apply, inner_sub_left, real_inner_self_eq_norm_sq]
  ring

/-- Nonnegativity of the quadratic form $\langle -\mathcal{L} v, v \rangle_{L^2(\Omega)} \ge 0$. -/
theorem inner_neg_dispersalOpL2_self_nonneg (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    0 ≤ ⟪-(dispersalOpL2 hJ Ω hΩb v), v⟫_ℝ := by
  rw [inner_neg_dispersalOpL2_self_eq hJ Ω hΩb v]
  exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ mul_nonneg (hJ.nonneg _) (sq_nonneg _))

/-- Strict coercivity of $-\mathcal{L}$ on $L^2(\Omega)$ for $n \ge 1$ and bounded $\Omega$:
there exists $\beta > 0$ such that
$\beta \|v\|_{L^2(\Omega)}^2 \le \langle -\mathcal{L} v, v \rangle$
for every $v \in L^2(\Omega)$. -/
theorem exists_coercive_neg_dispersalOpL2 (hn : 0 < n) (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ β > 0, ∀ v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      β * ‖v‖ ^ 2 ≤ ⟪-(dispersalOpL2 hJ Ω hΩb v), v⟫_ℝ := by
  obtain ⟨r, δ, hr, hδ, hJball⟩ := hJ.exists_pos_ball
  obtain ⟨R₀, hR₀⟩ := hΩb.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  let R : ℝ := max R₀ 1
  have hΩR : (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ ball 0 R :=
    hR₀.trans (ball_subset_ball (le_max_left R₀ 1))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let B₀ : Set (EuclideanSpace ℝ (Fin n)) := ball ((r / 2) • e₀) (r / 4)
  have hB₀_lt : volume B₀ < ∞ :=
    (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top
  have hB₀_pos : 0 < (volume B₀).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume _ (by positivity)).ne' hB₀_lt.ne
  obtain ⟨N, hN⟩ := exists_nat_gt (8 * R / r)
  let N' : ℕ := max N 1
  have hN'_pos : 0 < N' := lt_of_lt_of_le zero_lt_one (le_max_right N 1)
  have hN'_ge : 2 * R ≤ (N' : ℝ) * (r / 4) := by
    have h1 := (div_lt_iff₀ hr).1 (lt_of_lt_of_le hN (Nat.cast_le.2 (le_max_left N 1)))
    linarith
  let β : ℝ := δ * (volume B₀).toReal / (2 * (N' : ℝ) ^ 2)
  refine ⟨β, by positivity, fun v ↦ ?_⟩
  let vt := (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator v
  have hvt_mem : MemLp vt 2 volume := memLp_indicator_lp Ω v
  have hshift_int : ∀ z : EuclideanSpace ℝ (Fin n),
      Integrable (fun u ↦ (vt u - vt (u + z)) ^ 2) volume := fun z ↦ by
    have h1 := hvt_mem.sub
      (hvt_mem.comp_measurePreserving (measurePreserving_add_right volume z))
    simpa only [Pi.sub_apply, Function.comp_apply] using h1.integrable_sq
  have hstep : ∀ z ∈ B₀, ‖v‖ ^ 2 ≤ (N' : ℝ) ^ 2 * ∫ u, (vt u - vt (u + z)) ^ 2 := fun z hzB ↦ by
    have hze₀ : r / 4 < ⟪z, e₀⟫_ℝ := by
      have hdist : ‖z - (r / 2) • e₀‖ < r / 4 := by
        simpa only [B₀, mem_ball, dist_eq_norm] using hzB
      have hcs := (abs_real_inner_le_norm (z - (r / 2) • e₀) e₀).trans_lt
        (by simpa [he₀] using hdist)
      rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he₀, one_pow, mul_one]
        at hcs
      simp only [starRingEnd_apply, star_trivial] at hcs
      linarith [(abs_lt.1 hcs).1]
    have hpt : ∀ x, vt x ^ 2 ≤ (N' : ℝ) * ∑ k ∈ Finset.range N',
        (vt (x + (k : ℝ) • z) - vt (x + ((k + 1 : ℕ) : ℝ) • z)) ^ 2 := fun x ↦ by
      by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
      · have hxN_out : x + (N' : ℝ) • z ∉ (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
          intro hxN
          have h1 := (abs_lt.1 ((abs_real_inner_le_norm x e₀).trans_lt
            (by simpa [he₀] using mem_ball_zero_iff.1 (hΩR hx)))).1
          have h2 := (abs_lt.1 ((abs_real_inner_le_norm (x + (N' : ℝ) • z) e₀).trans_lt
            (by simpa [he₀] using mem_ball_zero_iff.1 (hΩR hxN)))).2
          rw [inner_add_left, inner_smul_left] at h2
          simp only [starRingEnd_apply, star_trivial] at h2
          linarith [mul_le_mul_of_nonneg_left hze₀.le (Nat.cast_nonneg N')]
        have htel : vt x = ∑ k ∈ Finset.range N',
            (vt (x + (k : ℝ) • z) - vt (x + ((k + 1 : ℕ) : ℝ) • z)) := by
          have hsum := Finset.sum_range_sub' (fun k ↦ vt (x + (k : ℝ) • z)) N'
          change ∑ i ∈ Finset.range N',
            (vt (x + (i : ℝ) • z) - vt (x + ((i + 1 : ℕ) : ℝ) • z)) =
            vt (x + ((0 : ℕ) : ℝ) • z) - vt (x + (N' : ℝ) • z) at hsum
          rw [Nat.cast_zero, zero_smul, add_zero, show vt (x + (N' : ℝ) • z) = 0 from
            Set.indicator_of_notMem hxN_out _, sub_zero] at hsum
          exact hsum.symm
        rw [htel]
        simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N') (fun _ ↦ (1 : ℝ))
            (fun k ↦ vt (x + (k : ℝ) • z) - vt (x + ((k + 1 : ℕ) : ℝ) • z))
      · dsimp only [vt]; rw [Set.indicator_of_notMem hx, zero_pow two_ne_zero]
        exact mul_nonneg (Nat.cast_nonneg N') (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hshift_k : ∀ k : ℕ,
        (fun x ↦ (vt (x + (k : ℝ) • z) - vt (x + ((k + 1 : ℕ) : ℝ) • z)) ^ 2) =
        fun x ↦ (fun u ↦ (vt u - vt (u + z)) ^ 2) (x + (k : ℝ) • z) := fun k ↦ by
      ext x; congr 2; rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_assoc]
    have hint_le := integral_mono hvt_mem.integrable_sq
      ((integrable_finsetSum _ fun k _ ↦ by
        rw [hshift_k k]; exact (hshift_int z).comp_add_right ((k : ℝ) • z)).const_mul _) hpt
    have hsum_eq : ∑ k ∈ Finset.range N',
        ∫ x, (vt (x + (k : ℝ) • z) - vt (x + ((k + 1 : ℕ) : ℝ) • z)) ^ 2 =
        (N' : ℝ) * ∫ u, (vt u - vt (u + z)) ^ 2 := by
      calc ∑ k ∈ Finset.range N',
            ∫ x, (vt (x + (k : ℝ) • z) - vt (x + ((k + 1 : ℕ) : ℝ) • z)) ^ 2
          = ∑ _k ∈ Finset.range N', ∫ u, (vt u - vt (u + z)) ^ 2 :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [hshift_k k]
              exact integral_add_right_eq_self (fun u ↦ (vt u - vt (u + z)) ^ 2) ((k : ℝ) • z)
        _ = (N' : ℝ) * ∫ u, (vt u - vt (u + z)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [integral_sq_indicator_lp Ω v, integral_const_mul,
      integral_finsetSum _ fun k _ ↦ by
        rw [hshift_k k]; exact (hshift_int z).comp_add_right ((k : ℝ) • z),
      hsum_eq, ← mul_assoc, ← sq] at hint_le
    exact hint_le
  let v_m : EuclideanSpace ℝ (Fin n) → ℝ := hvt_mem.aestronglyMeasurable.mk vt
  have hv_ae : vt =ᵐ[volume] v_m := hvt_mem.aestronglyMeasurable.ae_eq_mk
  have hv_m_meas : Measurable v_m := hvt_mem.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hz_bound : ∀ z ∈ B₀, ENNReal.ofReal (‖v‖ ^ 2 / (N' : ℝ) ^ 2) ≤
      ∫⁻ u, ENNReal.ofReal ((v_m u - v_m (u + z)) ^ 2) := fun z hzB ↦ by
    have hdiv : ‖v‖ ^ 2 / (N' : ℝ) ^ 2 ≤ ∫ u, (vt u - vt (u + z)) ^ 2 :=
      (div_le_iff₀ (by positivity)).2 (by linarith [hstep z hzB])
    have h2 : (fun u ↦ vt (u + z)) =ᵐ[volume] fun u ↦ v_m (u + z) :=
      (measurePreserving_add_right volume z).quasiMeasurePreserving.ae_eq_comp hv_ae
    have hint_m : Integrable (fun u ↦ (v_m u - v_m (u + z)) ^ 2) :=
      (hshift_int z).congr (by filter_upwards [hv_ae, h2] with u ha hb; rw [ha, hb])
    have hdiv' := ENNReal.ofReal_le_ofReal (hdiv.trans_eq
      (integral_congr_ae (by filter_upwards [hv_ae, h2] with u ha hb; rw [ha, hb])))
    rwa [ofReal_integral_eq_lintegral_ofReal hint_m (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      at hdiv'
  have hF_meas : Measurable (Function.uncurry fun z u : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal ((v_m u - v_m (u + z)) ^ 2)) :=
    ((hv_m_meas.comp measurable_snd).sub
      (hv_m_meas.comp (measurable_snd.add measurable_fst))).pow_const 2 |>.ennreal_ofReal
  have hmJ : Measurable (Function.uncurry fun u y : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (J (u - y) * (v_m u - v_m y) ^ 2)) :=
    ((hJ.continuous.measurable.comp (measurable_fst.sub measurable_snd)).mul
      (((hv_m_meas.comp measurable_fst).sub
        (hv_m_meas.comp measurable_snd)).pow_const 2)).ennreal_ofReal
  have hB₀_le : ENNReal.ofReal (δ * (volume B₀).toReal * (‖v‖ ^ 2 / (N' : ℝ) ^ 2)) ≤
      ∫⁻ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (J (p.1 - p.2) * (vt p.1 - vt p.2) ^ 2) ∂(volume.prod volume) := by
    have : IsFiniteMeasure (volume.restrict B₀) := isFiniteMeasure_restrict.2 hB₀_lt.ne
    calc ENNReal.ofReal (δ * (volume B₀).toReal * (‖v‖ ^ 2 / (N' : ℝ) ^ 2))
        = ENNReal.ofReal δ * (volume B₀ * ENNReal.ofReal (‖v‖ ^ 2 / (N' : ℝ) ^ 2)) := by
          rw [ENNReal.ofReal_mul (mul_nonneg hδ.le ENNReal.toReal_nonneg),
            ENNReal.ofReal_mul hδ.le, ENNReal.ofReal_toReal hB₀_lt.ne, mul_assoc]
      _ ≤ ENNReal.ofReal δ * ∫⁻ z in B₀, ∫⁻ u, ENNReal.ofReal ((v_m u - v_m (u + z)) ^ 2) := by
          gcongr
          rw [mul_comm, ← setLIntegral_const (μ := volume) B₀]
          exact setLIntegral_mono' isOpen_ball.measurableSet hz_bound
      _ = ENNReal.ofReal δ * ∫⁻ u, ∫⁻ z in B₀, ENNReal.ofReal ((v_m u - v_m (u + z)) ^ 2) := by
          rw [lintegral_lintegral_swap hF_meas.aemeasurable]
      _ ≤ ∫⁻ u, ∫⁻ z, ENNReal.ofReal (J z * (v_m u - v_m (u + z)) ^ 2) := by
          rw [← lintegral_const_mul' (ENNReal.ofReal δ) _ ENNReal.ofReal_ne_top]
          refine lintegral_mono fun u ↦ ?_
          rw [← lintegral_const_mul' (ENNReal.ofReal δ) _ ENNReal.ofReal_ne_top]
          refine (setLIntegral_mono' isOpen_ball.measurableSet fun z hzB ↦ ?_).trans
            (setLIntegral_le_lintegral _ _)
          have hz_ball : z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r := by
            have hd : ‖z - (r / 2) • e₀‖ < r / 4 := by
              simpa only [B₀, mem_ball, dist_eq_norm] using hzB
            rw [mem_ball_zero_iff]
            calc ‖z‖ = ‖(z - (r / 2) • e₀) + (r / 2) • e₀‖ := by abel_nf
              _ ≤ ‖z - (r / 2) • e₀‖ + ‖(r / 2) • e₀‖ := norm_add_le _ _
              _ < r / 4 + r / 2 := by
                  rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]; linarith
              _ < r := by linarith
          rw [← ENNReal.ofReal_mul hδ.le]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (hJball z hz_ball) (sq_nonneg _))
      _ = ∫⁻ p, ENNReal.ofReal (J (p.1 - p.2) * (vt p.1 - vt p.2) ^ 2) ∂(volume.prod volume) := by
          have heq_u : ∀ u, ∫⁻ z, ENNReal.ofReal (J z * (v_m u - v_m (u + z)) ^ 2) =
              ∫⁻ y, ENNReal.ofReal (J (u - y) * (v_m u - v_m y) ^ 2) := fun u ↦ by
            rw [← lintegral_add_left_eq_self
              (fun y ↦ ENNReal.ofReal (J (u - y) * (v_m u - v_m y) ^ 2)) u]
            congr 1; ext z; rw [show u - (u + z) = -z by abel, hJ.symm]
          simp_rw [heq_u]
          change ∫⁻ u, ∫⁻ y, Function.uncurry
            (fun u y ↦ ENNReal.ofReal (J (u - y) * (v_m u - v_m y) ^ 2)) (u, y) = _
          rw [← lintegral_prod _ hmJ.aemeasurable]
          exact lintegral_congr_ae (by
            filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hv_ae,
              Measure.quasiMeasurePreserving_snd.ae_eq_comp hv_ae] with p hp1 hp2
            dsimp only [Function.comp_apply] at hp1 hp2
            rw [hp1, hp2]; rfl)
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_kernel_mul_diff_sq hJ Ω v)
    (Eventually.of_forall fun _ ↦ mul_nonneg (hJ.nonneg _) (sq_nonneg _))] at hB₀_le
  have hreal := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦
    mul_nonneg (hJ.nonneg _) (sq_nonneg _))).1 hB₀_le
  rw [inner_neg_dispersalOpL2_self_eq hJ Ω hΩb v]
  dsimp only [vt] at hreal
  rw [← Measure.volume_eq_prod] at hreal
  calc β * ‖v‖ ^ 2 = (1 / 2 : ℝ) * (δ * (volume B₀).toReal * (‖v‖ ^ 2 / (N' : ℝ) ^ 2)) := by
        dsimp only [β]; ring
    _ ≤ (1 / 2 : ℝ) * ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          J (p.1 - p.2) * ((Ω : Set (EuclideanSpace ℝ (Fin n))).indicator v p.1 -
            (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator v p.2) ^ 2 := by gcongr

end DispersalOperator

end Papers.arxiv_2601_06681
