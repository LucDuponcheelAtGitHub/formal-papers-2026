module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neda Mohammadi, Soham Sarkar, Piotr
   Kokoszka, "Deep learning estimation of the spectral density of functional time series on
   large domains", arXiv:2601.00284 (v1), https://arxiv.org/abs/2601.00284. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.InnerProductSpace.L2.Product
public import TauCeti.MeasureTheory.Function.Lp.Star

import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily

/-!
# Preliminaries: Function Spaces and Hilbert-Schmidt Integral Operators

This module formalizes the foundational $L^2$ function spaces, tensor kernels, and Hilbert-Schmidt
integral operators of Neda Mohammadi, Soham Sarkar, and Piotr Kokoszka, *"Deep learning estimation
of the spectral density of functional time series on large domains"* (`arXiv:2601.00284v1`,
Section 2).

## Main declarations

* `EuclideanDomain d`, `qMeasure Q`, `L2Q Q`, `L2QQ Q`: the spatial domain $\mathbb{R}^d$,
  restricted Lebesgue measure on $\mathcal{Q} \subseteq \mathbb{R}^d$, and the complex Hilbert
  spaces $L^2(\mathcal{Q})$ and $L^2(\mathcal{Q} \times \mathcal{Q})$.
* `l2Inner`, `hsInner`, `tensorKernel`: the linear-first, conjugate-linear-second inner products
  on $L^2(\mathcal{Q})$ and $L^2(\mathcal{Q} \times \mathcal{Q})$, and the rank-one tensor kernel
  $(f \otimes g)(u, v) = f(u)\overline{g(v)}$.
* `kernelCLM`, `kernelCLMMap`, `kernelCLM_injective`, `hilbertSchmidtEnergy_kernelCLM`,
  `hilbertSchmidtNorm_kernelCLM`, `isCompactOperator_kernelCLM`: the Hilbert-Schmidt integral
  operator $\mathcal{K}_K : L^2(\mathcal{Q}) \to L^2(\mathcal{Q})$ associated to a kernel
  $K \in L^2(\mathcal{Q} \times \mathcal{Q})$, injectivity of $K \mapsto \mathcal{K}_K$,
  the Hilbert-Schmidt norm isometry, and compactness.
* `IsSelfAdjointKernel`, `IsNonnegDefiniteKernel`, `norm_sq_sum_tensorKernel_self`: self-adjoint
  and non-negative definite kernels and orthogonality identities for rank-one tensor sums.
-/

public section

namespace Papers.arxiv_2601_00284

open MeasureTheory Complex Filter
open scoped InnerProductSpace ENNReal NNReal Topology

/-! ### Section 1: Spatial Domain, $L^2$, and Hilbert-Schmidt Operators -/

/-- The $d$-dimensional Euclidean space $\mathbb{R}^d$ hosting the spatial domain $\mathcal{Q}$. -/
abbrev EuclideanDomain (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Lebesgue measure restricted to a spatial domain $\mathcal{Q} \subseteq \mathbb{R}^d$. -/
@[expose]
noncomputable def qMeasure {d : ℕ} (Q : Set (EuclideanDomain d)) : Measure (EuclideanDomain d) :=
  volume.restrict Q

theorem qMeasure_def {d : ℕ} (Q : Set (EuclideanDomain d)) :
    qMeasure Q = volume.restrict Q := by rfl

scoped instance instSigmaFiniteQMeasure {d : ℕ} (Q : Set (EuclideanDomain d)) :
    SigmaFinite (qMeasure Q) :=
  inferInstanceAs (SigmaFinite (volume.restrict Q))

/-- The complex Hilbert space $L^2(\mathcal{Q})$ of square-integrable complex-valued functions on
$\mathcal{Q} \subseteq \mathbb{R}^d$. -/
abbrev L2Q {d : ℕ} (Q : Set (EuclideanDomain d)) : Type :=
  Lp ℂ 2 (qMeasure Q)

/-- The complex Hilbert space $L^2(\mathcal{Q} \times \mathcal{Q})$ of square-integrable
complex-valued kernels on $\mathcal{Q} \times \mathcal{Q}$. -/
abbrev L2QQ {d : ℕ} (Q : Set (EuclideanDomain d)) : Type :=
  Lp ℂ 2 ((qMeasure Q).prod (qMeasure Q))

/-- The paper's inner product $\langle f, g \rangle = \int_{\mathcal{Q}} f(u)\overline{g(u)}\,du$
on $L^2(\mathcal{Q})$, which is linear in the first argument and conjugate-linear in the second. -/
@[expose]
noncomputable def l2Inner {d : ℕ} {Q : Set (EuclideanDomain d)} (f g : L2Q Q) : ℂ :=
  ⟪g, f⟫_ℂ

theorem l2Inner_def {d : ℕ} {Q : Set (EuclideanDomain d)} (f g : L2Q Q) :
    l2Inner f g = ⟪g, f⟫_ℂ := by rfl

/-- The Hilbert-Schmidt inner product $\langle K_1, K_2 \rangle_{\mathcal{S}} =
\int_{\mathcal{Q} \times \mathcal{Q}} K_1(u,v)\overline{K_2(u,v)}\,du\,dv$ on
$L^2(\mathcal{Q} \times \mathcal{Q})$, linear in the first argument and conjugate-linear in the
second. -/
@[expose]
noncomputable def hsInner {d : ℕ} {Q : Set (EuclideanDomain d)} (K₁ K₂ : L2QQ Q) : ℂ :=
  ⟪K₂, K₁⟫_ℂ

theorem hsInner_def {d : ℕ} {Q : Set (EuclideanDomain d)} (K₁ K₂ : L2QQ Q) :
    hsInner K₁ K₂ = ⟪K₂, K₁⟫_ℂ := by rfl

variable {d : ℕ} {Q : Set (EuclideanDomain d)}

@[simp]
theorem l2Inner_add_left (f₁ f₂ g : L2Q Q) :
    l2Inner (f₁ + f₂) g = l2Inner f₁ g + l2Inner f₂ g :=
  inner_add_right g f₁ f₂

@[simp]
theorem l2Inner_add_right (f g₁ g₂ : L2Q Q) :
    l2Inner f (g₁ + g₂) = l2Inner f g₁ + l2Inner f g₂ :=
  inner_add_left g₁ g₂ f

@[simp]
theorem l2Inner_sub_left (f₁ f₂ g : L2Q Q) :
    l2Inner (f₁ - f₂) g = l2Inner f₁ g - l2Inner f₂ g :=
  inner_sub_right g f₁ f₂

@[simp]
theorem l2Inner_sub_right (f g₁ g₂ : L2Q Q) :
    l2Inner f (g₁ - g₂) = l2Inner f g₁ - l2Inner f g₂ :=
  inner_sub_left g₁ g₂ f

@[simp]
theorem l2Inner_neg_left (f g : L2Q Q) : l2Inner (-f) g = -l2Inner f g :=
  inner_neg_right g f

@[simp]
theorem l2Inner_neg_right (f g : L2Q Q) : l2Inner f (-g) = -l2Inner f g :=
  inner_neg_left g f

@[simp]
theorem l2Inner_zero_left (g : L2Q Q) : l2Inner (0 : L2Q Q) g = 0 :=
  inner_zero_right g

@[simp]
theorem l2Inner_zero_right (f : L2Q Q) : l2Inner f (0 : L2Q Q) = 0 :=
  inner_zero_left f

@[simp]
theorem l2Inner_smul_left (c : ℂ) (f g : L2Q Q) :
    l2Inner (c • f) g = c * l2Inner f g :=
  inner_smul_right g f c

@[simp]
theorem l2Inner_smul_right (c : ℂ) (f g : L2Q Q) :
    l2Inner f (c • g) = star c * l2Inner f g :=
  inner_smul_left g f c

@[simp]
theorem star_l2Inner (f g : L2Q Q) : star (l2Inner f g) = l2Inner g f :=
  inner_conj_symm f g

@[simp]
theorem conj_l2Inner (f g : L2Q Q) : (starRingEnd ℂ) (l2Inner f g) = l2Inner g f :=
  inner_conj_symm f g

@[simp]
theorem l2Inner_self (f : L2Q Q) : l2Inner f f = ((‖f‖ : ℝ) : ℂ) ^ 2 :=
  inner_self_eq_norm_sq_to_K f

theorem l2Inner_self_re (f : L2Q Q) : (l2Inner f f).re = ‖f‖ ^ 2 := by
  rw [l2Inner_self, ← Complex.ofReal_pow, Complex.ofReal_re]

theorem l2Inner_self_im (f : L2Q Q) : (l2Inner f f).im = 0 := by
  rw [l2Inner_self, ← Complex.ofReal_pow, Complex.ofReal_im]

theorem norm_l2Inner_le (f g : L2Q Q) : ‖l2Inner f g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [l2Inner_def, mul_comm]
  exact norm_inner_le_norm g f

@[simp]
theorem hsInner_add_left (K₁ K₂ L : L2QQ Q) :
    hsInner (K₁ + K₂) L = hsInner K₁ L + hsInner K₂ L :=
  inner_add_right L K₁ K₂

@[simp]
theorem hsInner_add_right (K L₁ L₂ : L2QQ Q) :
    hsInner K (L₁ + L₂) = hsInner K L₁ + hsInner K L₂ :=
  inner_add_left L₁ L₂ K

@[simp]
theorem hsInner_sub_left (K₁ K₂ L : L2QQ Q) :
    hsInner (K₁ - K₂) L = hsInner K₁ L - hsInner K₂ L :=
  inner_sub_right L K₁ K₂

@[simp]
theorem hsInner_sub_right (K L₁ L₂ : L2QQ Q) :
    hsInner K (L₁ - L₂) = hsInner K L₁ - hsInner K L₂ :=
  inner_sub_left L₁ L₂ K

@[simp]
theorem hsInner_zero_left (L : L2QQ Q) : hsInner (0 : L2QQ Q) L = 0 :=
  inner_zero_right L

@[simp]
theorem hsInner_zero_right (K : L2QQ Q) : hsInner K (0 : L2QQ Q) = 0 :=
  inner_zero_left K

@[simp]
theorem hsInner_smul_left (c : ℂ) (K L : L2QQ Q) :
    hsInner (c • K) L = c * hsInner K L :=
  inner_smul_right L K c

@[simp]
theorem hsInner_smul_right (c : ℂ) (K L : L2QQ Q) :
    hsInner K (c • L) = star c * hsInner K L :=
  inner_smul_left L K c

@[simp]
theorem star_hsInner (K L : L2QQ Q) : star (hsInner K L) = hsInner L K :=
  inner_conj_symm K L

@[simp]
theorem hsInner_self (K : L2QQ Q) : hsInner K K = ((‖K‖ : ℝ) : ℂ) ^ 2 :=
  inner_self_eq_norm_sq_to_K K

theorem norm_hsInner_le (K L : L2QQ Q) : ‖hsInner K L‖ ≤ ‖K‖ * ‖L‖ := by
  rw [hsInner_def, mul_comm]
  exact norm_inner_le_norm L K

/-- Pointwise complex conjugation on $L^2(\mu)$ reverses the order of arguments in the inner
product. -/
@[simp]
theorem inner_star_star {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℂ 2 μ) : ⟪star f, star g⟫_ℂ = ⟪g, f⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star f, Lp.coeFn_star g] with x hf hg
  rw [hf, hg, Pi.star_apply, Pi.star_apply]
  simp only [RCLike.inner_apply, Complex.star_def, RCLike.conj_conj, mul_comm]

@[simp]
theorem l2Inner_star_star (f g : L2Q Q) : l2Inner (star f) (star g) = l2Inner g f :=
  inner_star_star g f

/-- The rank-one tensor kernel $(f \otimes g)(u, v) = f(u)\overline{g(v)}$ in
$L^2(\mathcal{Q} \times \mathcal{Q})$. -/
@[expose]
noncomputable def tensorKernel (f g : L2Q Q) : L2QQ Q :=
  MeasureTheory.Lp.prodMul f (star g)

theorem tensorKernel_def (f g : L2Q Q) :
    tensorKernel f g = MeasureTheory.Lp.prodMul f (star g) := by rfl

@[simp]
theorem inner_tensorKernel (f₁ g₁ f₂ g₂ : L2Q Q) :
    ⟪tensorKernel f₁ g₁, tensorKernel f₂ g₂⟫_ℂ = ⟪f₁, f₂⟫_ℂ * ⟪g₂, g₁⟫_ℂ := by
  rw [tensorKernel_def, tensorKernel_def, MeasureTheory.Lp.inner_prodMul, inner_star_star]

/-- The Hilbert-Schmidt inner product of two rank-one tensor kernels factors as
$\langle f_1 \otimes g_1, f_2 \otimes g_2 \rangle_{\mathcal{S}} =
\langle f_1, f_2 \rangle \overline{\langle g_1, g_2 \rangle}$. -/
@[simp]
theorem hsInner_tensorKernel (f₁ g₁ f₂ g₂ : L2Q Q) :
    hsInner (tensorKernel f₁ g₁) (tensorKernel f₂ g₂) =
      l2Inner f₁ f₂ * star (l2Inner g₁ g₂) := by
  rw [hsInner_def, inner_tensorKernel, star_l2Inner, l2Inner_def, l2Inner_def]

/-- The $L^2(\mathcal{Q} \times \mathcal{Q})$ norm of $f \otimes g$ is $\|f\| \, \|g\|$. -/
@[simp]
theorem norm_tensorKernel (f g : L2Q Q) : ‖tensorKernel f g‖ = ‖f‖ * ‖g‖ := by
  rw [tensorKernel_def, MeasureTheory.Lp.norm_prodMul, norm_star]

@[simp]
theorem tensorKernel_add_left (f₁ f₂ g : L2Q Q) :
    tensorKernel (f₁ + f₂) g = tensorKernel f₁ g + tensorKernel f₂ g :=
  MeasureTheory.Lp.prodMul_add_left f₁ f₂ (star g)

@[simp]
theorem tensorKernel_add_right (f g₁ g₂ : L2Q Q) :
    tensorKernel f (g₁ + g₂) = tensorKernel f g₁ + tensorKernel f g₂ := by
  rw [tensorKernel_def, star_add, MeasureTheory.Lp.prodMul_add_right]
  rfl

@[simp]
theorem tensorKernel_zero_left (g : L2Q Q) : tensorKernel (0 : L2Q Q) g = 0 :=
  MeasureTheory.Lp.prodMul_zero_left (star g)

@[simp]
theorem tensorKernel_zero_right (f : L2Q Q) : tensorKernel f (0 : L2Q Q) = 0 := by
  rw [tensorKernel_def, star_zero, MeasureTheory.Lp.prodMul_zero_right]

@[simp]
theorem tensorKernel_smul_left (c : ℂ) (f g : L2Q Q) :
    tensorKernel (c • f) g = c • tensorKernel f g :=
  MeasureTheory.Lp.prodMul_smul_left c f (star g)

@[simp]
theorem tensorKernel_smul_right (c : ℂ) (f g : L2Q Q) :
    tensorKernel f (c • g) = star c • tensorKernel f g := by
  rw [tensorKernel_def, star_smul, MeasureTheory.Lp.prodMul_smul_right]
  rfl

@[simp]
theorem tensorKernel_neg_left (f g : L2Q Q) :
    tensorKernel (-f) g = -tensorKernel f g := by
  rw [← neg_one_smul ℂ f, tensorKernel_smul_left, neg_one_smul]

@[simp]
theorem tensorKernel_neg_right (f g : L2Q Q) :
    tensorKernel f (-g) = -tensorKernel f g := by
  rw [← neg_one_smul ℂ g, tensorKernel_smul_right, star_neg, star_one, neg_one_smul]

@[simp]
theorem tensorKernel_sub_left (f₁ f₂ g : L2Q Q) :
    tensorKernel (f₁ - f₂) g = tensorKernel f₁ g - tensorKernel f₂ g := by
  rw [sub_eq_add_neg, tensorKernel_add_left, tensorKernel_neg_left, sub_eq_add_neg]

@[simp]
theorem tensorKernel_sub_right (f g₁ g₂ : L2Q Q) :
    tensorKernel f (g₁ - g₂) = tensorKernel f g₁ - tensorKernel f g₂ := by
  rw [sub_eq_add_neg, tensorKernel_add_right, tensorKernel_neg_right, sub_eq_add_neg]

/-- Complex conjugation of a rank-one tensor kernel conjugates both factors:
$\overline{f \otimes g} = \bar{f} \otimes \bar{g}$. -/
@[simp]
theorem star_tensorKernel (f g : L2Q Q) :
    star (tensorKernel f g) = tensorKernel (star f) (star g) := by
  rw [tensorKernel_def, tensorKernel_def, Lp.ext_iff]
  filter_upwards [Lp.coeFn_star (MeasureTheory.Lp.prodMul f (star g)),
    MeasureTheory.Lp.coeFn_prodMul f (star g),
    MeasureTheory.Lp.coeFn_prodMul (star f) (star (star g)),
    (Measure.quasiMeasurePreserving_fst (ν := qMeasure Q)).tendsto_ae.eventually
      (Lp.coeFn_star f),
    (Measure.quasiMeasurePreserving_snd (μ := qMeasure Q)).tendsto_ae.eventually
      (Lp.coeFn_star (star g))] with p hstar h1 h2 hfst hsnd
  rw [hstar, Pi.star_apply, h1, star_mul', h2, hfst, hsnd, Pi.star_apply, Pi.star_apply]

/-- Perturbation bound for symmetric rank-one tensor kernels:
$\|f \otimes f - g \otimes g\| \le 2 \|f\| \|f - g\| + \|f - g\|^2$. -/
theorem norm_tensorKernel_self_sub_le (f g : L2Q Q) :
    ‖tensorKernel f f - tensorKernel g g‖ ≤ 2 * ‖f‖ * ‖f - g‖ + ‖f - g‖ ^ 2 := by
  have hid : tensorKernel f f - tensorKernel g g =
      tensorKernel f (f - g) + tensorKernel (f - g) f - tensorKernel (f - g) (f - g) := by
    simp only [tensorKernel_sub_right, tensorKernel_sub_left]
    abel
  rw [hid]
  calc ‖tensorKernel f (f - g) + tensorKernel (f - g) f - tensorKernel (f - g) (f - g)‖
      ≤ ‖tensorKernel f (f - g) + tensorKernel (f - g) f‖ +
          ‖tensorKernel (f - g) (f - g)‖ := norm_sub_le _ _
    _ ≤ ‖tensorKernel f (f - g)‖ + ‖tensorKernel (f - g) f‖ +
          ‖tensorKernel (f - g) (f - g)‖ := by
        gcongr
        exact norm_add_le _ _
    _ = 2 * ‖f‖ * ‖f - g‖ + ‖f - g‖ ^ 2 := by
        simp only [norm_tensorKernel]
        ring

/-- Continuous linear map sending `f` to the rank-one tensor kernel `f ⊗ g`. -/
@[expose]
noncomputable def tensorRightCLM (g : L2Q Q) : L2Q Q →L[ℂ] L2QQ Q :=
  (MeasureTheory.Lp.prodMulL (𝕜 := ℂ) (μ := qMeasure Q) (ν := qMeasure Q)).flip (star g)

@[simp]
theorem tensorRightCLM_apply (g f : L2Q Q) :
    tensorRightCLM g f = tensorKernel f g := by
  rw [tensorRightCLM, ContinuousLinearMap.flip_apply, MeasureTheory.Lp.prodMulL_apply,
    tensorKernel_def]

private theorem tensorRightCLM_add (g₁ g₂ : L2Q Q) :
    tensorRightCLM (g₁ + g₂) = tensorRightCLM g₁ + tensorRightCLM g₂ := by
  ext f : 1
  simp only [tensorRightCLM_apply, tensorKernel_add_right, add_apply]

private theorem tensorRightCLM_smul (c : ℂ) (g : L2Q Q) :
    tensorRightCLM (c • g) = star c • tensorRightCLM g := by
  ext f : 1
  simp only [tensorRightCLM_apply, tensorKernel_smul_right, smul_apply]

/-- The continuous linear map $g \mapsto \mathcal{K}_K(g)$ associated to a kernel
$K \in L^2(\mathcal{Q} \times \mathcal{Q})$ via the Riesz representation theorem, characterized by
$\langle f, \mathcal{K}_K(g) \rangle_{\mathbb{C}} = \langle f \otimes g, K \rangle_{\mathbb{C}}$. -/
@[expose]
noncomputable def kernelCLM (K : L2QQ Q) : L2Q Q →L[ℂ] L2Q Q :=
  LinearMap.mkContinuous
    { toFun g := (InnerProductSpace.toDual ℂ (L2Q Q)).symm
        ((innerSL ℂ K).comp (tensorRightCLM g))
      map_add' g₁ g₂ := by
        rw [tensorRightCLM_add, ContinuousLinearMap.comp_add, map_add]
      map_smul' c g := by
        rw [tensorRightCLM_smul, ContinuousLinearMap.comp_smul, map_smulₛₗ]
        simp only [RingHom.id_apply, Complex.star_def, starRingEnd_self_apply] }
    ‖K‖ fun g => by
      change ‖(InnerProductSpace.toDual ℂ (L2Q Q)).symm
        ((innerSL ℂ K).comp (tensorRightCLM g))‖ ≤ ‖K‖ * ‖g‖
      rw [LinearIsometryEquiv.norm_map]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, tensorRightCLM_apply]
      calc ‖⟪K, tensorKernel f g⟫_ℂ‖
          ≤ ‖K‖ * ‖tensorKernel f g‖ := norm_inner_le_norm _ _
        _ = ‖K‖ * ‖g‖ * ‖f‖ := by rw [norm_tensorKernel]; ring

@[simp]
theorem inner_kernelCLM_left (K : L2QQ Q) (f g : L2Q Q) :
    ⟪kernelCLM K g, f⟫_ℂ = ⟪K, tensorKernel f g⟫_ℂ := by
  change ⟪(InnerProductSpace.toDual ℂ (L2Q Q)).symm
    ((innerSL ℂ K).comp (tensorRightCLM g)), f⟫_ℂ = _
  rw [InnerProductSpace.toDual_symm_apply]
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, tensorRightCLM_apply]

@[simp]
theorem inner_kernelCLM (K : L2QQ Q) (f g : L2Q Q) :
    ⟪f, kernelCLM K g⟫_ℂ = ⟪tensorKernel f g, K⟫_ℂ := by
  rw [← inner_conj_symm, inner_kernelCLM_left, inner_conj_symm]

@[simp]
theorem l2Inner_kernelCLM (K : L2QQ Q) (f g : L2Q Q) :
    l2Inner (kernelCLM K g) f = hsInner K (tensorKernel f g) :=
  inner_kernelCLM K f g

theorem norm_kernelCLM_le (K : L2QQ Q) : ‖kernelCLM K‖ ≤ ‖K‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg K) _

@[simp]
theorem kernelCLM_zero : kernelCLM (0 : L2QQ Q) = 0 := by
  ext g : 1
  refine ext_inner_left ℂ fun f => ?_
  simp only [inner_kernelCLM, inner_zero_right, zero_apply]

@[simp]
theorem kernelCLM_add (K₁ K₂ : L2QQ Q) :
    kernelCLM (K₁ + K₂) = kernelCLM K₁ + kernelCLM K₂ := by
  ext g : 1
  refine ext_inner_left ℂ fun f => ?_
  simp only [inner_kernelCLM, inner_add_right, add_apply]

@[simp]
theorem kernelCLM_smul (c : ℂ) (K : L2QQ Q) :
    kernelCLM (c • K) = c • kernelCLM K := by
  ext g : 1
  refine ext_inner_left ℂ fun f => ?_
  simp only [inner_kernelCLM, inner_smul_right, smul_apply]

@[simp]
theorem kernelCLM_neg (K : L2QQ Q) : kernelCLM (-K) = -kernelCLM K := by
  rw [← neg_one_smul ℂ K, kernelCLM_smul, neg_one_smul]

@[simp]
theorem kernelCLM_sub (K₁ K₂ : L2QQ Q) :
    kernelCLM (K₁ - K₂) = kernelCLM K₁ - kernelCLM K₂ := by
  rw [sub_eq_add_neg, kernelCLM_add, kernelCLM_neg, sub_eq_add_neg]

theorem norm_kernelCLM_sub_le (K₁ K₂ : L2QQ Q) :
    ‖kernelCLM K₁ - kernelCLM K₂‖ ≤ ‖K₁ - K₂‖ := by
  rw [← kernelCLM_sub]
  exact norm_kernelCLM_le (K₁ - K₂)

/-- The continuous linear map $K \mapsto \mathcal{K}_K$ sending a kernel in
$L^2(\mathcal{Q} \times \mathcal{Q})$ to its integral operator on $L^2(\mathcal{Q})$. -/
@[expose]
noncomputable def kernelCLMMap : L2QQ Q →L[ℂ] (L2Q Q →L[ℂ] L2Q Q) :=
  LinearMap.mkContinuous
    { toFun := kernelCLM
      map_add' := kernelCLM_add
      map_smul' := kernelCLM_smul }
    1 fun K => by
      change ‖kernelCLM K‖ ≤ 1 * ‖K‖
      rw [one_mul]
      exact norm_kernelCLM_le K

@[simp]
theorem kernelCLMMap_apply (K : L2QQ Q) : kernelCLMMap K = kernelCLM K := by rfl

theorem norm_kernelCLMMap_le :
    ‖(kernelCLMMap : L2QQ Q →L[ℂ] (L2Q Q →L[ℂ] L2Q Q))‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The integral operator of a rank-one tensor kernel $\varphi \otimes \psi$ acts as the rank-one
operator $g \mapsto \langle g, \psi \rangle \varphi$. -/
@[simp]
theorem kernelCLM_tensorKernel (φ ψ g : L2Q Q) :
    kernelCLM (tensorKernel φ ψ) g = (l2Inner g ψ) • φ := by
  refine ext_inner_left ℂ fun f => ?_
  rw [inner_kernelCLM, inner_tensorKernel, inner_smul_right, l2Inner_def, mul_comm]

/-- Pointwise complex conjugation of a Hilbert basis of $L^2(\mathcal{Q})$ is again a Hilbert
basis of $L^2(\mathcal{Q})$. -/
@[expose]
noncomputable def hilbertBasisStar {ι : Type*} (b : HilbertBasis ι ℂ (L2Q Q)) :
    HilbertBasis ι ℂ (L2Q Q) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := fun i => star (b i))
    (by
      classical
      rw [orthonormal_iff_ite]
      intro i j
      rw [inner_star_star, orthonormal_iff_ite.mp b.orthonormal]
      by_cases h : i = j <;> simp [h, eq_comm])
    (by
      refine (Submodule.eq_bot_iff _).2 fun h hh => ?_
      rw [Submodule.mem_orthogonal] at hh
      have hstar : star h ∈ (Submodule.span ℂ (Set.range b))ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        refine Submodule.span_induction (p := fun u _ => ⟪u, star h⟫_ℂ = 0) ?_ ?_ ?_ ?_ hu
        · rintro _ ⟨i, rfl⟩
          have hi := hh (star (b i)) (Submodule.subset_span ⟨i, rfl⟩)
          rw [← inner_star_star, star_star] at hi
          exact inner_eq_zero_symm.mp hi
        · exact inner_zero_left _
        · intro x y _ _ hx hy
          rw [inner_add_left, hx, hy, add_zero]
        · intro c x _ hx
          rw [inner_smul_left, hx, mul_zero]
      have htop : (Submodule.span ℂ (Set.range b))ᗮ = ⊥ := by
        rw [← Submodule.orthogonal_closure, b.dense_span, Submodule.top_orthogonal_eq_bot]
      rw [htop, Submodule.mem_bot] at hstar
      simpa only [star_star, star_zero] using congrArg star hstar)

@[simp]
theorem hilbertBasisStar_apply {ι : Type*} (b : HilbertBasis ι ℂ (L2Q Q)) (i : ι) :
    hilbertBasisStar b i = star (b i) := by
  rw [hilbertBasisStar, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- The kernel-to-operator map $K \mapsto \mathcal{K}_K$ is injective on
$L^2(\mathcal{Q} \times \mathcal{Q})$. -/
theorem kernelCLM_injective : Function.Injective (kernelCLM (Q := Q)) := by
  intro K₁ K₂ hK
  rw [← sub_eq_zero]
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ (L2Q Q)
  let B : HilbertBasis _ ℂ (L2QQ Q) := HilbertBasis.prod b (hilbertBasisStar b)
  refine B.repr.injective ?_
  ext ij
  simp only [HilbertBasis.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
  have hB : B ij = tensorKernel (b ij.1) (b ij.2) := by
    rw [HilbertBasis.prod_apply, hilbertBasisStar_apply, tensorKernel_def]
  rw [hB, ← inner_kernelCLM, kernelCLM_sub, hK, sub_self, zero_apply, inner_zero_right]

@[simp]
theorem kernelCLM_inj {K₁ K₂ : L2QQ Q} : kernelCLM K₁ = kernelCLM K₂ ↔ K₁ = K₂ :=
  kernelCLM_injective.eq_iff

/-- The Hilbert-Schmidt energy of the integral operator $\mathcal{K}_K$ in any Hilbert basis of
$L^2(\mathcal{Q})$ equals the squared extended $L^2(\mathcal{Q} \times \mathcal{Q})$ norm of $K$. -/
theorem hilbertSchmidtEnergy_kernelCLM {ι : Type*} (K : L2QQ Q)
    (b : HilbertBasis ι ℂ (L2Q Q)) :
    (kernelCLM K).hilbertSchmidtEnergy b = ‖K‖ₑ ^ 2 := by
  let B : HilbertBasis (ι × ι) ℂ (L2QQ Q) := HilbertBasis.prod b (hilbertBasisStar b)
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_eq_tsum_tsum (kernelCLM K) b b,
    ← B.tsum_enorm_sq_inner K, tsum_prod']
  symm
  rw [_root_.tsum_comm]
  refine tsum_congr fun i => tsum_congr fun j => ?_
  have hB : B (j, i) = tensorKernel (b j) (b i) := by
    rw [HilbertBasis.prod_apply, hilbertBasisStar_apply, tensorKernel_def]
  rw [inner_kernelCLM, hB]

/-- Predicate asserting that a continuous linear operator on $L^2(\mathcal{Q})$ has finite
Hilbert-Schmidt energy. -/
@[expose]
def IsHilbertSchmidtOperator (T : L2Q Q →L[ℂ] L2Q Q) : Prop :=
  ∀ {ι : Type*} (b : HilbertBasis ι ℂ (L2Q Q)), T.hilbertSchmidtEnergy b ≠ ∞

theorem isHilbertSchmidtOperator_kernelCLM (K : L2QQ Q) :
    IsHilbertSchmidtOperator (kernelCLM K) := by
  intro ι b
  rw [hilbertSchmidtEnergy_kernelCLM]
  exact ENNReal.pow_ne_top (eNorm_ne_top)

/-- The Hilbert-Schmidt norm of the integral operator $\mathcal{K}_K$ equals the
$L^2(\mathcal{Q} \times \mathcal{Q})$ norm of its kernel $K$. -/
@[simp]
theorem hilbertSchmidtNorm_kernelCLM (K : L2QQ Q) :
    (kernelCLM K).hilbertSchmidtNorm = ‖K‖ := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ (L2Q Q)
  rw [(kernelCLM K).hilbertSchmidtNorm_eq_sqrt b, hilbertSchmidtEnergy_kernelCLM K b,
    ENNReal.toReal_pow, toReal_eNorm, Real.sqrt_sq (norm_nonneg K)]

/-- Every integral operator with kernel $K \in L^2(\mathcal{Q} \times \mathcal{Q})$ is compact. -/
theorem isCompactOperator_kernelCLM (K : L2QQ Q) :
    IsCompactOperator (kernelCLM K) := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ (L2Q Q)
  exact ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top
    (isHilbertSchmidtOperator_kernelCLM K b)

/-- A kernel $K \in L^2(\mathcal{Q} \times \mathcal{Q})$ is self-adjoint if its integral operator
$\mathcal{K}_K$ is self-adjoint on $L^2(\mathcal{Q})$. -/
@[expose]
def IsSelfAdjointKernel (K : L2QQ Q) : Prop :=
  IsSelfAdjoint (kernelCLM K)

theorem isSelfAdjointKernel_iff (K : L2QQ Q) :
    IsSelfAdjointKernel K ↔
      ∀ f g : L2Q Q, l2Inner (kernelCLM K f) g = l2Inner f (kernelCLM K g) := by
  rw [IsSelfAdjointKernel, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  simp only [l2Inner_def]
  exact ⟨fun h f g => (h g f).symm, fun h f g => (h g f).symm⟩

/-- A kernel $K \in L^2(\mathcal{Q} \times \mathcal{Q})$ is non-negative definite if its integral
operator $\mathcal{K}_K$ is self-adjoint and $\mathrm{Re}\langle \mathcal{K}_K f, f \rangle
\ge 0$ for all $f \in L^2(\mathcal{Q})$. -/
@[expose]
def IsNonnegDefiniteKernel (K : L2QQ Q) : Prop :=
  IsSelfAdjointKernel K ∧ ∀ f : L2Q Q, 0 ≤ (l2Inner (kernelCLM K f) f).re

theorem IsSelfAdjointKernel.l2Inner_self_im_eq_zero {K : L2QQ Q}
    (hK : IsSelfAdjointKernel K) (f : L2Q Q) :
    (l2Inner (kernelCLM K f) f).im = 0 := by
  have hsym := (isSelfAdjointKernel_iff K).1 hK f f
  have hconj : (starRingEnd ℂ) (l2Inner (kernelCLM K f) f) = l2Inner (kernelCLM K f) f := by
    rw [conj_l2Inner, ← hsym]
  exact Complex.conj_eq_iff_im.1 hconj

theorem l2Inner_kernelCLM_smul_tensorKernel_self (c : ℂ) (φ f : L2Q Q) :
    l2Inner (kernelCLM (c • tensorKernel φ φ) f) f = c * ((‖l2Inner f φ‖ ^ 2 : ℝ) : ℂ) := by
  rw [kernelCLM_smul, smul_apply, kernelCLM_tensorKernel,
    l2Inner_smul_left, l2Inner_smul_left, ← conj_l2Inner f φ, Complex.mul_conj',
    Complex.ofReal_pow]

theorem isSelfAdjointKernel_tensorKernel_self (φ : L2Q Q) :
    IsSelfAdjointKernel (tensorKernel φ φ) := by
  rw [isSelfAdjointKernel_iff]
  intro f g
  rw [kernelCLM_tensorKernel, kernelCLM_tensorKernel, l2Inner_smul_left, l2Inner_smul_right,
    star_l2Inner, mul_comm]

theorem isSelfAdjointKernel_real_smul_tensorKernel_self (c : ℝ) (φ : L2Q Q) :
    IsSelfAdjointKernel ((c : ℂ) • tensorKernel φ φ) := by
  rw [isSelfAdjointKernel_iff]
  intro f g
  rw [kernelCLM_smul, smul_apply, smul_apply,
    l2Inner_smul_left, l2Inner_smul_right, Complex.star_def, Complex.conj_ofReal,
    (isSelfAdjointKernel_iff _).1 (isSelfAdjointKernel_tensorKernel_self φ) f g]

theorem isNonnegDefiniteKernel_smul_tensorKernel_self {c : ℝ} (hc : 0 ≤ c) (φ : L2Q Q) :
    IsNonnegDefiniteKernel ((c : ℂ) • tensorKernel φ φ) := by
  refine ⟨isSelfAdjointKernel_real_smul_tensorKernel_self c φ, fun f => ?_⟩
  rw [l2Inner_kernelCLM_smul_tensorKernel_self, ← Complex.ofReal_mul, Complex.ofReal_re]
  positivity

/-- Squared $L^2(\mathcal{Q} \times \mathcal{Q})$ norm of a finite linear combination of pairwise
orthogonal rank-one tensor kernels $\sum_{i \in s} c_i (\varphi_i \otimes \varphi_i)$. -/
theorem norm_sq_sum_tensorKernel_self {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (φ : ι → L2Q Q) (hφ : Pairwise fun i j => l2Inner (φ i) (φ j) = 0) :
    ‖∑ i ∈ s, c i • tensorKernel (φ i) (φ i)‖ ^ 2 =
      ∑ i ∈ s, ‖c i‖ ^ 2 * ‖φ i‖ ^ 4 := by
  classical
  have hinner : Pairwise fun i j =>
      ⟪c i • tensorKernel (φ i) (φ i), c j • tensorKernel (φ j) (φ j)⟫_ℂ = 0 := by
    intro i j hij
    have hij' : l2Inner (φ i) (φ j) = 0 := hφ hij
    rw [inner_smul_left, inner_smul_right, inner_tensorKernel, ← l2Inner_def (φ j) (φ i),
      ← star_l2Inner (φ i) (φ j), hij', star_zero, zero_mul, mul_zero, mul_zero]
  rw [TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (hinner.set_pairwise _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_smul, norm_tensorKernel, mul_pow]
  ring

end Papers.arxiv_2601_00284
