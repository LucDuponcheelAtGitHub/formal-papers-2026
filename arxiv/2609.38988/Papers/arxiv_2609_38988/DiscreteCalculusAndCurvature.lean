module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratibha Bhandari, Soumyendu Raha,
   "Community Detection using the Edge Laplacian Dynamics vis-a-vis Ricci Flow",
   arXiv:2609.38988v1, https://arxiv.org/abs/2609.38988v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.Hodge
public import PaperLib.Combinatorics.GraphCurvature.FormanRicci
public import PaperLib.Combinatorics.GraphCurvature.OllivierRicci
public import PaperLib.Combinatorics.WeightedGraph.DifferentialCalculus
public import PaperLib.Combinatorics.WeightedGraph.FormalOperator
public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Weighted Discrete Calculus, Generalized Curvatures, and Hodge 1-Laplacian

Formalization under standard Lean axioms of the discrete graph calculus, generalized
$(\beta, q)$-lazy Ollivier–Ricci curvature and Ricci flow update, weighted Forman–Ricci
curvature, and Hodge $1$-Laplacian from Sections 2.1.4, 2.2, 2.3, and 4.1 of Bhandari–Raha
(`arXiv:2609.38988v1`).

## Main declarations

- **Weighted discrete calculus** (`vertexInner`, `edgeWeightInner`, `discreteGrad`, `discreteDiv`,
  `discreteLaplacian`): factorization `discreteLaplacian_eq_discreteDiv_discreteGrad`, adjointness
  `edgeWeightInner_discreteGrad_eq_vertexInner_discreteDiv`, Dirichlet energy identity
  `dirichletEnergy_eq_vertexInner_discreteLaplacian`, matrix representation
  `discreteLaplacian_matrix_mulVec`, and unit-weight bridges
  `discreteLaplacian_unit_eq_formalLaplacian` and `discreteLaplacian_unit_eq_neg_graphLaplacian`.
- **Unweighted $(\beta, q)$-lazy walk and Ollivier–Ricci curvature** (`lazyWalkNorm`,
  `lazyWalkWeight`, `lazyWalkMeasure`, `generalizedOllivierRicci`, `ricciFlowUpdate`):
  probability-measure proofs (`isWeightVec_lazyWalkWeight`, `isProbabilityMeasure_lazyWalkMeasure`),
  symmetry (`generalizedOllivierRicci_comm`), guarded bounds for reachable distinct vertices, and
  $\beta = 0$ reduction (`lazyWalkMeasure_zero_left`, `generalizedOllivierRicci_zero_left`).
- **Weighted Forman–Ricci curvature** (`weightedFormanRicci`): symmetry
  (`weightedFormanRicci_comm`), expansion (`weightedFormanRicci_eq_of_pos`), and unit-weight
  bridge to `SimpleGraph.formanRicciEdge` (`weightedFormanRicci_unit`).
- **Hodge $1$-Laplacian** (`hodge1Laplacian`, `matrixCLM`, `hodge1LaplacianCLM`): Hermitian
  symmetry (`isHermitian_hodge1Laplacian`, `isSelfAdjoint_hodge1LaplacianCLM`), positive
  semidefiniteness (`posSemidef_hodge1Laplacian`, `isPositive_hodge1LaplacianCLM`), quadratic form
  (`inner_hodge1LaplacianCLM_self`), kernel (`ker_hodge1LaplacianCLM`), $T$-empty reduction
  (`hodge1Laplacian_eq_down_of_isEmpty`), and bridge to
  `AbstractSimplicialComplex.hodgeLaplacian` (`hodge1LaplacianCLM_eq_simplicialHodgeLaplacian`).
- **Non-vacuity witnesses** on `Fin 3` and `Fin 5` across all four sections.

## Source correspondence

- Section 2.1.4 (`main.tex`, lines 154–182, 362): weighted vertex/edge inner products, discrete
  gradient, divergence, and Laplacian, Green's identity, matrix form, and unit-weight comparison.
- Section 2.2 (`main.tex`, lines 185–257): unweighted graph-distance specialization of
  $(\beta, q)$-lazy walk measures, Ollivier–Ricci curvature, $\beta = 0$ reduction, and Ricci flow
  update (see `MetricOllivierRicci` for general metric spaces and variable edge distances).
- Section 2.3 (`main.tex`, lines 258–274): weighted Forman–Ricci curvature and unweighted bridge.
- Section 4.1 (`main.tex`, lines 327–344): Hodge $1$-Laplacian $L_1 = B_1^\top B_1 + B_2 B_2^\top$,
  operator properties, hollow vs. filled triangle contrast, and simplicial Hodge bridge.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2609_38988

/-! ### 1. Weighted Discrete Calculus on Finite Graphs (Section 2.1.4) -/

section WeightedDiscreteCalculus

variable {V : Type*}

/-- Weighted vertex inner product $\langle f, g \rangle_{\ell_h^2(V)} = \sum_{m \in V} a_m f_m g_m$
on a finite vertex set `V`. -/
def vertexInner [Fintype V] (a f g : V → ℝ) : ℝ :=
  ∑ m : V, a m * f m * g m

/-- Definitional equation for `vertexInner`. -/
theorem vertexInner_def [Fintype V] (a f g : V → ℝ) :
    vertexInner a f g = ∑ m : V, a m * f m * g m := by rw [vertexInner]

/-- Weighted edge inner product
$\langle F, G \rangle_{\ell_h^2(E)} = \frac{1}{2} \sum_{m, n \in V} w_{m n} F_{m n} G_{m n}$
on a finite vertex set `V`. -/
noncomputable def edgeWeightInner [Fintype V] (w F G : V → V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ m : V, ∑ n : V, w m n * F m n * G m n

/-- Definitional equation for `edgeWeightInner`. -/
theorem edgeWeightInner_def [Fintype V] (w F G : V → V → ℝ) :
    edgeWeightInner w F G = (1 / 2 : ℝ) * ∑ m : V, ∑ n : V, w m n * F m n * G m n := by
  rw [edgeWeightInner]

/-- Discrete graph gradient $(\nabla f)_{m n} = f_m - f_n$. -/
def discreteGrad (f : V → ℝ) (m n : V) : ℝ := f m - f n

/-- Definitional equation for `discreteGrad`. -/
theorem discreteGrad_def (f : V → ℝ) (m n : V) : discreteGrad f m n = f m - f n := by
  rw [discreteGrad]

/-- Evaluation of `discreteGrad`. -/
@[simp, grind =] theorem discreteGrad_apply (f : V → ℝ) (m n : V) :
    discreteGrad f m n = f m - f n := by rw [discreteGrad]

/-- Constant functions have zero discrete gradient. -/
@[simp] theorem discreteGrad_const (c : ℝ) : discreteGrad (fun _ : V ↦ c) = 0 := by ext m n; simp

/-- The discrete gradient of any vertex function is a skew-symmetric edge field. -/
theorem isSkewEdgeField_discreteGrad (f : V → ℝ) :
    WeightedGraph.IsSkewEdgeField (discreteGrad f) :=
  fun m n ↦ by simp only [discreteGrad_apply]; ring

/-- Weighted discrete divergence
$(\mathrm{div}\,F)_m = a_m^{-1} \sum_{n \in V} w_{m n} F_{m n}$. -/
noncomputable def discreteDiv [Fintype V] (a : V → ℝ) (w F : V → V → ℝ) (m : V) : ℝ :=
  (a m)⁻¹ * ∑ n : V, w m n * F m n

/-- Definitional equation for `discreteDiv`. -/
theorem discreteDiv_def [Fintype V] (a : V → ℝ) (w F : V → V → ℝ) (m : V) :
    discreteDiv a w F m = (a m)⁻¹ * ∑ n : V, w m n * F m n := by rw [discreteDiv]

/-- Evaluation of `discreteDiv`. -/
@[simp, grind =] theorem discreteDiv_apply [Fintype V] (a : V → ℝ) (w F : V → V → ℝ) (m : V) :
    discreteDiv a w F m = (a m)⁻¹ * ∑ n : V, w m n * F m n := by rw [discreteDiv]

/-- Weighted discrete Laplacian
$(\Delta f)_m = a_m^{-1} \sum_{n \in V} w_{m n} (f_m - f_n)$. -/
noncomputable def discreteLaplacian [Fintype V] (a : V → ℝ) (w : V → V → ℝ) (f : V → ℝ) (m : V) :
    ℝ :=
  (a m)⁻¹ * ∑ n : V, w m n * (f m - f n)

/-- Definitional equation for `discreteLaplacian`. -/
theorem discreteLaplacian_def [Fintype V] (a : V → ℝ) (w : V → V → ℝ) (f : V → ℝ) (m : V) :
    discreteLaplacian a w f m = (a m)⁻¹ * ∑ n : V, w m n * (f m - f n) := by rw [discreteLaplacian]

/-- Evaluation of `discreteLaplacian`. -/
@[simp, grind =] theorem discreteLaplacian_apply [Fintype V] (a : V → ℝ) (w : V → V → ℝ)
    (f : V → ℝ) (m : V) :
    discreteLaplacian a w f m = (a m)⁻¹ * ∑ n : V, w m n * (f m - f n) := by rw [discreteLaplacian]

section FiniteProperties

variable [Fintype V]

/-- Symmetry of the weighted vertex inner product. -/
theorem vertexInner_comm (a f g : V → ℝ) : vertexInner a f g = vertexInner a g f := by
  rw [vertexInner_def, vertexInner_def]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nonnegativity of `vertexInner a f f` when vertex weights are nonnegative. -/
theorem vertexInner_self_nonneg {a : V → ℝ} (ha : ∀ m, 0 ≤ a m) (f : V → ℝ) :
    0 ≤ vertexInner a f f := by
  rw [vertexInner_def]
  exact Finset.sum_nonneg fun m _ ↦ by
    rw [mul_assoc]; exact mul_nonneg (ha m) (mul_self_nonneg _)

/-- Positive-definiteness of `vertexInner a f f` when vertex weights are strictly positive. -/
theorem vertexInner_self_eq_zero_iff {a : V → ℝ} (ha : ∀ m, 0 < a m) (f : V → ℝ) :
    vertexInner a f f = 0 ↔ f = 0 := by
  rw [vertexInner_def]
  refine ⟨fun h ↦ funext fun m ↦ ?_, fun h ↦ by subst h; simp⟩
  have hnonneg : ∀ x ∈ (Finset.univ : Finset V), 0 ≤ a x * f x * f x := fun x _ ↦ by
    rw [mul_assoc]; exact mul_nonneg (ha x).le (mul_self_nonneg _)
  have hm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h m (Finset.mem_univ m)
  rw [mul_assoc] at hm
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (ha m).ne')

/-- Symmetry of the weighted edge inner product. -/
theorem edgeWeightInner_comm (w F G : V → V → ℝ) :
    edgeWeightInner w F G = edgeWeightInner w G F := by
  rw [edgeWeightInner_def, edgeWeightInner_def]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nonnegativity of `edgeWeightInner w F F` when edge weights are nonnegative. -/
theorem edgeWeightInner_self_nonneg {w : V → V → ℝ} (hw : ∀ m n, 0 ≤ w m n) (F : V → V → ℝ) :
    0 ≤ edgeWeightInner w F F := by
  rw [edgeWeightInner_def]
  refine mul_nonneg (by positivity)
    (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun n _ ↦ ?_)
  rw [mul_assoc]; exact mul_nonneg (hw m n) (mul_self_nonneg _)

/-- Constant functions lie in the kernel of `discreteLaplacian`. -/
@[simp]
theorem discreteLaplacian_const (a : V → ℝ) (w : V → V → ℝ) (c : ℝ) :
    discreteLaplacian a w (fun _ ↦ c) = 0 := by ext m; simp

/-- Factorization of the weighted discrete Laplacian as $\Delta f = \mathrm{div}(\nabla f)$. -/
theorem discreteLaplacian_eq_discreteDiv_discreteGrad (a : V → ℝ) (w : V → V → ℝ) (f : V → ℝ) :
    discreteLaplacian a w f = discreteDiv a w (discreteGrad f) := by
  ext m; rw [discreteLaplacian_apply, discreteDiv_apply]; simp [discreteGrad_apply]

/-- Discrete adjointness between gradient and divergence: for symmetric weights `w`, nonvanishing
vertex weights `a`, and skew-symmetric edge fields `G`,
$\langle \nabla f, G \rangle_{\ell_h^2(E)} = \langle f, \mathrm{div}\,G \rangle_{\ell_h^2(V)}$. -/
theorem edgeWeightInner_discreteGrad_eq_vertexInner_discreteDiv
    {a : V → ℝ} (ha : ∀ m, a m ≠ 0) {w : V → V → ℝ} (hw : ∀ m n, w m n = w n m)
    {G : V → V → ℝ} (hG : ∀ m n, G m n = -G n m) (f : V → ℝ) :
    edgeWeightInner w (discreteGrad f) G = vertexInner a f (discreteDiv a w G) := by
  have hswap : ∑ m : V, ∑ n : V, w m n * f n * G m n = -∑ m : V, ∑ n : V, w m n * f m * G m n := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by rw [hw m n, hG m n]; ring
  have hlhs : edgeWeightInner w (discreteGrad f) G = ∑ m : V, ∑ n : V, w m n * f m * G m n := by
    rw [edgeWeightInner_def]
    have hsplit : (∑ m : V, ∑ n : V, w m n * discreteGrad f m n * G m n) =
        (∑ m : V, ∑ n : V, w m n * f m * G m n) - ∑ m : V, ∑ n : V, w m n * f n * G m n := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [discreteGrad_apply]; ring
    rw [hsplit, hswap]; ring
  have hrhs : vertexInner a f (discreteDiv a w G) = ∑ m : V, ∑ n : V, w m n * f m * G m n := by
    rw [vertexInner_def]; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [discreteDiv_apply]
    calc a m * f m * ((a m)⁻¹ * ∑ n : V, w m n * G m n)
        = (a m * (a m)⁻¹) * (f m * ∑ n : V, w m n * G m n) := by ring
      _ = ∑ n : V, w m n * f m * G m n := by
          rw [mul_inv_cancel₀ (ha m), one_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact hlhs.trans hrhs.symm

/-- Dirichlet energy identity for the weighted discrete Laplacian:
$\langle \nabla f, \nabla f \rangle_{\ell_h^2(E)} = \langle f, \Delta f \rangle_{\ell_h^2(V)}$. -/
theorem dirichletEnergy_eq_vertexInner_discreteLaplacian
    {a : V → ℝ} (ha : ∀ m, 0 < a m) {w : V → V → ℝ} (hw : WeightedGraph.IsGraphWeight w)
    (f : V → ℝ) :
    edgeWeightInner w (discreteGrad f) (discreteGrad f) =
      vertexInner a f (discreteLaplacian a w f) := by
  rw [discreteLaplacian_eq_discreteDiv_discreteGrad]
  exact edgeWeightInner_discreteGrad_eq_vertexInner_discreteDiv
    (fun m ↦ (ha m).ne') hw.symm (isSkewEdgeField_discreteGrad f) f

/-- Nonnegativity of the quadratic form $\langle f, \Delta f \rangle_{\ell_h^2(V)} \ge 0$. -/
theorem vertexInner_discreteLaplacian_self_nonneg
    {a : V → ℝ} (ha : ∀ m, 0 < a m) {w : V → V → ℝ} (hw : WeightedGraph.IsGraphWeight w)
    (f : V → ℝ) : 0 ≤ vertexInner a f (discreteLaplacian a w f) := by
  rw [← dirichletEnergy_eq_vertexInner_discreteLaplacian ha hw f]
  exact edgeWeightInner_self_nonneg hw.nonneg _

/-- Self-adjointness of `discreteLaplacian a w` with respect to `vertexInner a`. -/
theorem vertexInner_discreteLaplacian_symm
    {a : V → ℝ} (ha : ∀ m, 0 < a m) {w : V → V → ℝ} (hw : ∀ m n, w m n = w n m)
    (f g : V → ℝ) :
    vertexInner a f (discreteLaplacian a w g) = vertexInner a (discreteLaplacian a w f) g := by
  rw [discreteLaplacian_eq_discreteDiv_discreteGrad,
    ← edgeWeightInner_discreteGrad_eq_vertexInner_discreteDiv
      (fun m ↦ (ha m).ne') hw (isSkewEdgeField_discreteGrad g) f,
    edgeWeightInner_comm,
    edgeWeightInner_discreteGrad_eq_vertexInner_discreteDiv
      (fun m ↦ (ha m).ne') hw (isSkewEdgeField_discreteGrad f) g,
    ← discreteLaplacian_eq_discreteDiv_discreteGrad, vertexInner_comm]

/-- Matrix representation of the weighted discrete Laplacian:
$\Delta = A^{-1}(D - W)$ where $A = \mathrm{diag}(a)$, $D = \mathrm{diag}(\deg_w)$, and
$W = w$. -/
theorem discreteLaplacian_matrix_mulVec [DecidableEq V]
    (a : V → ℝ) (w : V → V → ℝ) (f : V → ℝ) :
    (Matrix.diagonal (fun m ↦ (a m)⁻¹) *
      (Matrix.diagonal (WeightedGraph.weightedDegree w) - Matrix.of w)) *ᵥ f =
      discreteLaplacian a w f := by
  ext m
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Matrix.sub_mulVec, Pi.sub_apply,
    Matrix.mulVec_diagonal, discreteLaplacian_apply, WeightedGraph.weightedDegree_def, tsum_fintype]
  congr 1; simp only [Matrix.of_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- At unit vertex weights $a \equiv 1$, `discreteLaplacian` coincides with
`WeightedGraph.formalLaplacian`. -/
theorem discreteLaplacian_unit_eq_formalLaplacian (w : V → V → ℝ) (f : V → ℝ) :
    discreteLaplacian (fun _ ↦ 1) w f = WeightedGraph.formalLaplacian w f := by
  ext m
  rw [discreteLaplacian_apply, WeightedGraph.formalLaplacian_def, tsum_fintype, inv_one, one_mul]

/-- At unit vertex weights $a \equiv 1$, `discreteLaplacian` equals the negation of the
negative-semidefinite `WeightedGraph.graphLaplacian`. -/
theorem discreteLaplacian_unit_eq_neg_graphLaplacian (w : V → V → ℝ) (f : V → ℝ) :
    discreteLaplacian (fun _ ↦ 1) w f = -WeightedGraph.graphLaplacian w f := by
  ext m
  rw [discreteLaplacian_apply, Pi.neg_apply, WeightedGraph.graphLaplacian_apply, inv_one, one_mul,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For nonnegative weights `w`, the weighted gradient inner product `edgeWeightInner` coincides
with `WeightedGraph.edgeInner` applied to `WeightedGraph.graphGrad`. -/
theorem edgeWeightInner_discreteGrad_eq_edgeInner {w : V → V → ℝ} (hw : ∀ m n, 0 ≤ w m n)
    (f g : V → ℝ) :
    edgeWeightInner w (discreteGrad f) (discreteGrad g) =
      WeightedGraph.edgeInner (WeightedGraph.graphGrad w f) (WeightedGraph.graphGrad w g) := by
  rw [edgeWeightInner_def, WeightedGraph.edgeInner_def]; congr 1
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [discreteGrad_apply, discreteGrad_apply, WeightedGraph.graphGrad_apply,
    WeightedGraph.graphGrad_apply]
  have hsq := Real.mul_self_sqrt (hw m n)
  calc w m n * (f m - f n) * (g m - g n)
      = (Real.sqrt (w m n) * Real.sqrt (w m n)) * (f m - f n) * (g m - g n) := by rw [hsq]
    _ = (Real.sqrt (w m n) * (f m - f n)) * (Real.sqrt (w m n) * (g m - g n)) := by ring

end FiniteProperties

end WeightedDiscreteCalculus

/-! ### 2. Generalized $(\beta, q)$-Lazy Walk, Ollivier–Ricci Curvature & Ricci Flow (Sec. 2.2) -/

section LazyWalkAndOllivierRicci

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- Normalization constant $b = \sum_{z \in N_G(x)} \exp(-d_G(x, z)^q)$ for the
$(\beta, q)$-lazy random walk at vertex `x`. -/
noncomputable def lazyWalkNorm (q : ℝ) (x : V) : ℝ :=
  ∑ z ∈ G.neighborFinset x, Real.exp (-((G.dist x z : ℝ) ^ q))

/-- Definitional equation for `lazyWalkNorm`. -/
theorem lazyWalkNorm_def (q : ℝ) (x : V) :
    lazyWalkNorm G q x = ∑ z ∈ G.neighborFinset x, Real.exp (-((G.dist x z : ℝ) ^ q)) := by
  rw [lazyWalkNorm]

/-- On an unweighted simple graph, every neighbor `z` of `x` satisfies `G.dist x z = 1`, so
`lazyWalkNorm G q x = (G.degree x : ℝ) * Real.exp (-1)`. -/
theorem lazyWalkNorm_eq_degree_mul_exp_neg_one (q : ℝ) (x : V) :
    lazyWalkNorm G q x = (G.degree x : ℝ) * Real.exp (-1) := by
  rw [lazyWalkNorm_def]
  have hterm : ∀ z ∈ G.neighborFinset x,
      Real.exp (-((G.dist x z : ℝ) ^ q)) = Real.exp (-1) := fun z hz ↦ by
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset x z).mp hz),
      Nat.cast_one, Real.one_rpow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]

/-- Positivity of `lazyWalkNorm G q x` whenever `0 < G.degree x`. -/
theorem lazyWalkNorm_pos {q : ℝ} {x : V} (hx : 0 < G.degree x) : 0 < lazyWalkNorm G q x := by
  rw [lazyWalkNorm_eq_degree_mul_exp_neg_one]
  exact mul_pos (Nat.cast_pos.mpr hx) (Real.exp_pos (-1))

/-- Support-point map on `Option (G.neighborFinset x)` sending `none` to `x` and `some y` to
the neighbor `y.1`, viewed in `SimpleGraph.WithGraphMetric G`. -/
def lazyWalkSupport (x : V) : Option (G.neighborFinset x) → SimpleGraph.WithGraphMetric G
  | none => SimpleGraph.toGraphMetric G x
  | some y => SimpleGraph.toGraphMetric G y.1

/-- Evaluation of `lazyWalkSupport` at `none`. -/
@[simp, grind =] theorem lazyWalkSupport_none (x : V) :
    lazyWalkSupport G x none = SimpleGraph.toGraphMetric G x := by rw [lazyWalkSupport]

/-- Evaluation of `lazyWalkSupport` at `some y`. -/
@[simp, grind =] theorem lazyWalkSupport_some (x : V) (y : G.neighborFinset x) :
    lazyWalkSupport G x (some y) = SimpleGraph.toGraphMetric G y.1 := by rw [lazyWalkSupport]

/-- Weight function of the $(\beta, q)$-lazy random walk indexed by
`Option (G.neighborFinset x)`. -/
noncomputable def lazyWalkWeight (β q : ℝ) (x : V) : Option (G.neighborFinset x) → ℝ
  | none => β
  | some y =>
    (1 - β) / (∑ z ∈ G.neighborFinset x, Real.exp (-((G.dist x z : ℝ) ^ q))) *
      Real.exp (-((G.dist x y.1 : ℝ) ^ q))

/-- Definitional equation for `lazyWalkWeight` at `none`. -/
@[simp, grind =] theorem lazyWalkWeight_none (β q : ℝ) (x : V) :
    lazyWalkWeight G β q x none = β := by rw [lazyWalkWeight]

/-- Definitional equation for `lazyWalkWeight` at `some y`. -/
@[simp, grind =] theorem lazyWalkWeight_some (β q : ℝ) (x : V) (y : G.neighborFinset x) :
    lazyWalkWeight G β q x (some y) =
      (1 - β) / lazyWalkNorm G q x * Real.exp (-((G.dist x y.1 : ℝ) ^ q)) := by
  rw [lazyWalkWeight, lazyWalkNorm_def]

/-- On an unweighted simple graph, the weight at any neighbor `y` simplifies to
`(1 - β) / G.degree x`. -/
theorem lazyWalkWeight_some_eq (β q : ℝ) {x : V} (hx : 0 < G.degree x) (y : G.neighborFinset x) :
    lazyWalkWeight G β q x (some y) = (1 - β) / (G.degree x : ℝ) := by
  have hadj : G.Adj x y.1 := (G.mem_neighborFinset x y.1).mp y.2
  rw [lazyWalkWeight_some, lazyWalkNorm_eq_degree_mul_exp_neg_one,
    SimpleGraph.dist_eq_one_iff_adj.mpr hadj, Nat.cast_one, Real.one_rpow]
  have hexp : Real.exp (-1) ≠ 0 := Real.exp_ne_zero (-1)
  have hdeg : (G.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  field_simp [hexp, hdeg]

/-- For $\beta \in [0, 1]$ and a vertex `x` of positive degree, `lazyWalkWeight G β q x` is a
valid probability weight vector (`MeasureTheory.IsWeightVec`). -/
theorem isWeightVec_lazyWalkWeight {β : ℝ} (hβ : β ∈ Set.Icc 0 1) (q : ℝ) {x : V}
    (hx : 0 < G.degree x) : MeasureTheory.IsWeightVec (lazyWalkWeight G β q x) := by
  rw [MeasureTheory.isWeightVec_iff]
  have hnorm_pos : 0 < lazyWalkNorm G q x := lazyWalkNorm_pos G hx
  refine ⟨fun o ↦ ?_, ?_⟩
  · cases o with
    | none => exact hβ.1
    | some y =>
      rw [lazyWalkWeight_some]
      exact mul_nonneg (div_nonneg (sub_nonneg.mpr hβ.2) hnorm_pos.le) (Real.exp_pos _).le
  · rw [Fintype.sum_option, lazyWalkWeight_none]
    have hsum : (∑ y : G.neighborFinset x, lazyWalkWeight G β q x (some y)) = 1 - β := by
      simp_rw [lazyWalkWeight_some, ← Finset.mul_sum]
      rw [Finset.sum_coe_sort (G.neighborFinset x)
        (fun z ↦ Real.exp (-((G.dist x z : ℝ) ^ q)))]
      exact div_mul_cancel₀ (1 - β) hnorm_pos.ne'
    rw [hsum]; ring

/-- The $(\beta, q)$-lazy random walk measure at vertex `x`, constructed via
`MeasureTheory.finiteProbMeasure` on `Option (G.neighborFinset x)`. -/
noncomputable def lazyWalkMeasure (β q : ℝ) (x : V) :
    Measure (SimpleGraph.WithGraphMetric G) :=
  MeasureTheory.finiteProbMeasure (lazyWalkSupport G x) (lazyWalkWeight G β q x)

/-- Definitional equation for `lazyWalkMeasure`. -/
theorem lazyWalkMeasure_def (β q : ℝ) (x : V) :
    lazyWalkMeasure G β q x =
      MeasureTheory.finiteProbMeasure (lazyWalkSupport G x) (lazyWalkWeight G β q x) := by
  rw [lazyWalkMeasure]

/-- For $\beta \in [0, 1]$ and `0 < G.degree x`, `lazyWalkMeasure G β q x` is a probability
measure on `SimpleGraph.WithGraphMetric G`. -/
theorem isProbabilityMeasure_lazyWalkMeasure {β : ℝ} (hβ : β ∈ Set.Icc 0 1) (q : ℝ) {x : V}
    (hx : 0 < G.degree x) : MeasureTheory.IsProbabilityMeasure (lazyWalkMeasure G β q x) :=
  MeasureTheory.isProbabilityMeasure_finiteProbMeasure _ (isWeightVec_lazyWalkWeight G hβ q hx)

/-- Evaluating `lazyWalkMeasure G β q x` at the basepoint singleton `{x}` yields `β`. -/
theorem lazyWalkMeasure_singleton_self (β q : ℝ) (x : V) :
    lazyWalkMeasure G β q x {SimpleGraph.toGraphMetric G x} = ENNReal.ofReal β := by
  classical
  rw [lazyWalkMeasure_def, MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass,
    Fintype.sum_option, lazyWalkWeight_none]
  have h1 : lazyWalkSupport G x none ∈ ({SimpleGraph.toGraphMetric G x} : Set _) := by
    rw [Set.mem_singleton_iff, lazyWalkSupport_none]
  have hrest : (∑ y : G.neighborFinset x, ENNReal.ofReal (lazyWalkWeight G β q x (some y)) *
      ({SimpleGraph.toGraphMetric G x} : Set _).indicator 1 (lazyWalkSupport G x (some y))) =
      0 := Finset.sum_eq_zero fun y _ ↦ by
    have hnot : lazyWalkSupport G x (some y) ∉ ({SimpleGraph.toGraphMetric G x} : Set _) :=
      fun h ↦ G.loopless.irrefl x (by
        rw [Set.mem_singleton_iff, lazyWalkSupport_some] at h
        simpa [(SimpleGraph.toGraphMetric G).injective h] using (G.mem_neighborFinset x y.1).mp y.2)
    rw [Set.indicator_of_notMem hnot, mul_zero]
  rw [Set.indicator_of_mem h1, Pi.one_apply, mul_one, hrest, add_zero]

/-- Evaluating `lazyWalkMeasure G β q x` at an adjacent vertex singleton `{z}` yields
`ENNReal.ofReal ((1 - β) / G.degree x)`. -/
theorem lazyWalkMeasure_singleton_of_adj (β q : ℝ) {x z : V} (hxz : G.Adj x z) :
    lazyWalkMeasure G β q x {SimpleGraph.toGraphMetric G z} =
      ENNReal.ofReal ((1 - β) / (G.degree x : ℝ)) := by
  classical
  have hxpos : 0 < G.degree x := G.degree_pos_of_adj hxz
  have hmem : z ∈ G.neighborFinset x := (G.mem_neighborFinset x z).mpr hxz
  rw [lazyWalkMeasure_def, MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass,
    Fintype.sum_option]
  have hnone : lazyWalkSupport G x none ∉ ({SimpleGraph.toGraphMetric G z} : Set _) := fun h ↦
    hxz.ne ((SimpleGraph.toGraphMetric G).injective (by simpa [lazyWalkSupport_none] using h))
  rw [Set.indicator_of_notMem hnone, mul_zero, zero_add,
    Finset.sum_eq_single (⟨z, hmem⟩ : G.neighborFinset x)]
  · have hz : lazyWalkSupport G x (some ⟨z, hmem⟩) ∈ ({SimpleGraph.toGraphMetric G z} : Set _) := by
      rw [Set.mem_singleton_iff, lazyWalkSupport_some]
    rw [Set.indicator_of_mem hz, Pi.one_apply, mul_one, lazyWalkWeight_some_eq G β q hxpos _]
  · intro y _ hyne
    have hne : lazyWalkSupport G x (some y) ∉ ({SimpleGraph.toGraphMetric G z} : Set _) :=
      fun h ↦ hyne (Subtype.ext ((SimpleGraph.toGraphMetric G).injective
        (by simpa [lazyWalkSupport_some] using h)))
    rw [Set.indicator_of_notMem hne, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Evaluating `lazyWalkMeasure G β q x` outside `{x}` and `N_G(x)` yields `0`. -/
theorem lazyWalkMeasure_singleton_of_ne_of_not_adj (β q : ℝ) {x z : V}
    (hne : z ≠ x) (hnadj : ¬ G.Adj x z) :
    lazyWalkMeasure G β q x {SimpleGraph.toGraphMetric G z} = 0 := by
  classical
  rw [lazyWalkMeasure_def, MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass,
    Fintype.sum_option]
  have hnone : lazyWalkSupport G x none ∉ ({SimpleGraph.toGraphMetric G z} : Set _) := fun h ↦
    hne ((SimpleGraph.toGraphMetric G).injective (by simpa [lazyWalkSupport_none] using h)).symm
  rw [Set.indicator_of_notMem hnone, mul_zero, zero_add]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  have hy : lazyWalkSupport G x (some y) ∉ ({SimpleGraph.toGraphMetric G z} : Set _) :=
    fun h ↦ hnadj (((SimpleGraph.toGraphMetric G).injective
      (by simpa [lazyWalkSupport_some] using h)) ▸ (G.mem_neighborFinset x y.1).mp y.2)
  rw [Set.indicator_of_notMem hy, mul_zero]

/-- At $\beta = 0$, the $(\beta, q)$-lazy walk measure reduces identically to
`SimpleGraph.neighborUniformMeasure G x`. -/
theorem lazyWalkMeasure_zero_left (q : ℝ) (x : V) :
    lazyWalkMeasure G 0 q x = G.neighborUniformMeasure x := by
  rw [lazyWalkMeasure_def, MeasureTheory.finiteProbMeasure_def, Fintype.sum_option,
    lazyWalkWeight_none, ENNReal.ofReal_zero, zero_smul, zero_add,
    SimpleGraph.neighborUniformMeasure_def]
  by_cases hx : 0 < G.degree x
  · rw [Finset.smul_sum, ← Finset.sum_coe_sort (G.neighborFinset x)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [lazyWalkWeight_some_eq G 0 q hx y, sub_zero, one_div,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hx), ENNReal.ofReal_natCast, lazyWalkSupport_some]
  · have hempty : G.neighborFinset x = ∅ := Finset.card_eq_zero.mp (by
      rw [G.card_neighborFinset_eq_degree]; exact Nat.eq_zero_of_not_pos hx)
    have his : IsEmpty (G.neighborFinset x) := ⟨fun y ↦ by have hy := y.2; simp [hempty] at hy⟩
    rw [Fintype.sum_empty, hempty, Finset.sum_empty, smul_zero]

/-- At $\beta = 1$, the $(\beta, q)$-lazy walk measure reduces to the Dirac measure at `x`. -/
theorem lazyWalkMeasure_one_left (q : ℝ) (x : V) :
    lazyWalkMeasure G 1 q x = Measure.dirac (SimpleGraph.toGraphMetric G x) := by
  rw [lazyWalkMeasure_def, MeasureTheory.finiteProbMeasure_def, Fintype.sum_option,
    lazyWalkWeight_none, ENNReal.ofReal_one, one_smul]
  have hzero : (∑ y : G.neighborFinset x, ENNReal.ofReal (lazyWalkWeight G 1 q x (some y)) •
      Measure.dirac (lazyWalkSupport G x (some y))) = 0 := Finset.sum_eq_zero fun y _ ↦ by
    have hxpos : 0 < G.degree x := G.degree_pos_of_adj ((G.mem_neighborFinset x y.1).mp y.2)
    rw [lazyWalkWeight_some_eq G 1 q hxpos y, sub_self, zero_div, ENNReal.ofReal_zero, zero_smul]
  rw [hzero, add_zero, lazyWalkSupport_none]

/-- Generalized $(\beta, q)$-lazy **Ollivier–Ricci curvature** between vertices `x` and `y`:
$\kappa^{\beta, q}(x, y) = 1 - W_1(m_x^{\beta, q}, m_y^{\beta, q}) / d_G(x, y)$. -/
noncomputable def generalizedOllivierRicci (β q : ℝ) (x y : V) : ℝ :=
  1 - (TauCeti.wassersteinEDist 1 (lazyWalkMeasure G β q x)
    (lazyWalkMeasure G β q y)).toReal / (G.dist x y : ℝ)

/-- Definitional equation for `generalizedOllivierRicci`. -/
theorem generalizedOllivierRicci_def (β q : ℝ) (x y : V) :
    generalizedOllivierRicci G β q x y =
      1 - (TauCeti.wassersteinEDist 1 (lazyWalkMeasure G β q x)
        (lazyWalkMeasure G β q y)).toReal / (G.dist x y : ℝ) := by
  rw [generalizedOllivierRicci]

private lemma isWeightVec_normalized {ι : Type*} [Fintype ι] {w : ι → ℝ} {M : ℝ}
    (hM : 0 < M) (hsum : ∑ i : ι, ENNReal.ofReal (w i) = ENNReal.ofReal M) :
    MeasureTheory.IsWeightVec (fun i ↦ max (w i) 0 / M) := by
  rw [MeasureTheory.isWeightVec_iff]
  refine ⟨fun i ↦ div_nonneg (le_max_right _ _) hM.le, ?_⟩
  rw [← Finset.sum_div, div_eq_one_iff_eq hM.ne']
  have hof : ENNReal.ofReal (∑ i : ι, max (w i) 0) = ENNReal.ofReal M := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ le_max_right _ _)]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsum
    by_cases hi : 0 ≤ w i
    · rw [max_eq_left hi]
    · rw [max_eq_right (le_of_not_ge hi), ENNReal.ofReal_of_nonpos (le_of_not_ge hi),
        ENNReal.ofReal_zero]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) hM.le).mp hof

private lemma finiteProbMeasure_eq_smul_normalized {ι X : Type*} [Fintype ι]
    [MeasurableSpace X] (x : ι → X) (w : ι → ℝ) {M : ℝ} (hM : 0 < M) :
    MeasureTheory.finiteProbMeasure x w =
      ENNReal.ofReal M • MeasureTheory.finiteProbMeasure x (fun i ↦ max (w i) 0 / M) := by
  rw [MeasureTheory.finiteProbMeasure_def, MeasureTheory.finiteProbMeasure_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, ← ENNReal.ofReal_mul hM.le, mul_div_cancel₀ _ hM.ne']
  by_cases hi : 0 ≤ w i
  · rw [max_eq_left hi]
  · simp [max_eq_right (le_of_not_ge hi), ENNReal.ofReal_of_nonpos (le_of_not_ge hi)]

private lemma wassersteinEDist_finiteProbMeasure_le_symm {α β X : Type*}
    [Fintype α] [Fintype β] [MeasurableSpace X] [MeasurableSingletonClass X]
    [PseudoEMetricSpace X] (sa : α → X) (sb : β → X) {wa : α → ℝ} {wb : β → ℝ}
    (hwa : MeasureTheory.IsWeightVec wa) (hwb : MeasureTheory.IsWeightVec wb) :
    TauCeti.wassersteinEDist 1
        (MeasureTheory.finiteProbMeasure sb wb) (MeasureTheory.finiteProbMeasure sa wa) ≤
      TauCeti.wassersteinEDist 1
        (MeasureTheory.finiteProbMeasure sa wa) (MeasureTheory.finiteProbMeasure sb wb) := by
  obtain ⟨W, hW, hWeq⟩ := MeasureTheory.exists_isDiscreteCoupling_wassersteinEDist_rpow_eq
    (p := 1) one_ne_zero ENNReal.one_ne_top sa sb hwa hwb
  have hle := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
    (p := 1) one_ne_zero ENNReal.one_ne_top sb sa (MeasureTheory.isDiscreteCoupling_symm hW)
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hWeq hle
  rw [hWeq]; refine hle.trans_eq ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [edist_comm]

private lemma wassersteinEDist_finiteProbMeasure_comm {ι κ X : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace X] [MeasurableSingletonClass X] [PseudoEMetricSpace X]
    (sx : ι → X) (wx : ι → ℝ) (sy : κ → X) (wy : κ → ℝ) :
    TauCeti.wassersteinEDist 1
        (MeasureTheory.finiteProbMeasure sx wx) (MeasureTheory.finiteProbMeasure sy wy) =
      TauCeti.wassersteinEDist 1
        (MeasureTheory.finiteProbMeasure sy wy) (MeasureTheory.finiteProbMeasure sx wx) := by
  let μ := MeasureTheory.finiteProbMeasure sx wx; let ν := MeasureTheory.finiteProbMeasure sy wy
  by_cases hmass : μ Set.univ = ν Set.univ
  · by_cases hc0 : μ Set.univ = 0
    · change TauCeti.wassersteinEDist 1 μ ν = TauCeti.wassersteinEDist 1 ν μ
      rw [Measure.measure_univ_eq_zero.mp hc0,
        Measure.measure_univ_eq_zero.mp (hmass.symm.trans hc0)]
    · have hctop : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
      set c : ℝ≥0∞ := μ Set.univ; set M : ℝ := c.toReal
      have hM : 0 < M := ENNReal.toReal_pos hc0 hctop
      have hcM : ENNReal.ofReal M = c := ENNReal.ofReal_toReal hctop
      have hsumx : ∑ i : ι, ENNReal.ofReal (wx i) = ENNReal.ofReal M := by
        rw [hcM]; change _ = μ Set.univ
        rw [MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]; simp
      have hsumy : ∑ j : κ, ENNReal.ofReal (wy j) = ENNReal.ofReal M := by
        rw [hcM, hmass, MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]; simp
      let wx' : ι → ℝ := fun i ↦ max (wx i) 0 / M; let wy' : κ → ℝ := fun j ↦ max (wy j) 0 / M
      have hwx' := isWeightVec_normalized hM hsumx; have hwy' := isWeightVec_normalized hM hsumy
      have hμeq : μ = c • MeasureTheory.finiteProbMeasure sx wx' := by
        rw [← hcM]; exact finiteProbMeasure_eq_smul_normalized sx wx hM
      have hνeq : ν = c • MeasureTheory.finiteProbMeasure sy wy' := by
        rw [← hcM]; exact finiteProbMeasure_eq_smul_normalized sy wy hM
      change TauCeti.wassersteinEDist 1 μ ν = TauCeti.wassersteinEDist 1 ν μ
      rw [hμeq, hνeq, TauCeti.wassersteinEDist_smul hc0 hctop,
        TauCeti.wassersteinEDist_smul hc0 hctop,
        le_antisymm (wassersteinEDist_finiteProbMeasure_le_symm sy sx hwy' hwx')
          (wassersteinEDist_finiteProbMeasure_le_symm sx sy hwx' hwy')]
  · have hno1 : ¬ ∃ π, TauCeti.IsCoupling π μ ν := fun ⟨π, hπ⟩ ↦ hmass <| by
      have h1 : π Set.univ = μ Set.univ := by
        simpa [Set.univ_prod_univ] using hπ.measure_prod_univ (s := Set.univ) MeasurableSet.univ
      have h2 : π Set.univ = ν Set.univ := by
        simpa [Set.univ_prod_univ] using hπ.measure_univ_prod (t := Set.univ) MeasurableSet.univ
      exact h1.symm.trans h2
    have hno2 : ¬ ∃ π, TauCeti.IsCoupling π ν μ := fun ⟨π, hπ⟩ ↦
      hno1 ⟨π.map Prod.swap, TauCeti.isCoupling_map_swap_iff.mpr hπ⟩
    change TauCeti.wassersteinEDist 1 μ ν = TauCeti.wassersteinEDist 1 ν μ
    rw [TauCeti.wassersteinEDist_eq_top_of_not_exists_isCoupling hno1,
      TauCeti.wassersteinEDist_eq_top_of_not_exists_isCoupling hno2]

/-- Symmetry of the $1$-Wasserstein distance between $(\beta, q)$-lazy walk measures. -/
theorem wassersteinEDist_lazyWalkMeasure_comm (β q : ℝ) (x y : V) :
    TauCeti.wassersteinEDist 1 (lazyWalkMeasure G β q x) (lazyWalkMeasure G β q y) =
      TauCeti.wassersteinEDist 1 (lazyWalkMeasure G β q y) (lazyWalkMeasure G β q x) :=
  wassersteinEDist_finiteProbMeasure_comm (lazyWalkSupport G x) (lazyWalkWeight G β q x)
    (lazyWalkSupport G y) (lazyWalkWeight G β q y)

/-- Symmetry of generalized $(\beta, q)$-lazy Ollivier–Ricci curvature in its two vertices. -/
theorem generalizedOllivierRicci_comm (β q : ℝ) (x y : V) :
    generalizedOllivierRicci G β q x y = generalizedOllivierRicci G β q y x := by
  simp only [generalizedOllivierRicci_def, wassersteinEDist_lazyWalkMeasure_comm,
    SimpleGraph.dist_comm]

private lemma pos_dist_and_pos_degree_of_reachable_of_ne {x y : V}
    (hreach : G.Reachable x y) (hne : x ≠ y) :
    0 < G.dist x y ∧ 0 < G.degree x ∧ 0 < G.degree y := by
  have hdeg : ∀ {a b : V}, G.Reachable a b → a ≠ b → 0 < G.degree a := fun hr hab ↦ by
    obtain ⟨p⟩ := hr
    cases p with | nil => exact absurd rfl hab | cons h _ => exact G.degree_pos_of_adj h
  exact ⟨hreach.pos_dist_of_ne hne, hdeg hreach hne, hdeg hreach.symm hne.symm⟩

private lemma dist_lazyWalkSupport_le_one (x : V) (o : Option (G.neighborFinset x)) :
    G.edist x (SimpleGraph.ofGraphMetric G (lazyWalkSupport G x o)) ≤ 1 := by
  cases o with
  | none => simp
  | some y => simp [SimpleGraph.edist_eq_one_iff_adj.mpr ((G.mem_neighborFinset x y.1).mp y.2)]

/-- For distinct reachable vertices `x ≠ y` and $\beta \in [0, 1]$, the $1$-Wasserstein distance
between `lazyWalkMeasure G β q x` and `lazyWalkMeasure G β q y` is finite and bounded by
`G.dist x y + 2`. -/
theorem wassersteinEDist_lazyWalkMeasure_le {β : ℝ} (hβ : β ∈ Set.Icc 0 1) (q : ℝ)
    {x y : V} (hreach : G.Reachable x y) (hne : x ≠ y) :
    TauCeti.wassersteinEDist 1 (lazyWalkMeasure G β q x) (lazyWalkMeasure G β q y) ≤
      (G.dist x y : ℝ≥0∞) + 2 := by
  obtain ⟨_, hxpos, hypos⟩ := pos_dist_and_pos_degree_of_reachable_of_ne G hreach hne
  have hwx := isWeightVec_lazyWalkWeight G hβ q hxpos
  have hwy := isWeightVec_lazyWalkWeight G hβ q hypos
  have hle := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
    (p := 1) one_ne_zero ENNReal.one_ne_top (lazyWalkSupport G x) (lazyWalkSupport G y)
    (MeasureTheory.isDiscreteCoupling_mul hwx hwy)
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hle
  refine hle.trans ?_
  have hbound : ∀ (o₁ : Option (G.neighborFinset x)) (o₂ : Option (G.neighborFinset y)),
      EDist.edist (lazyWalkSupport G x o₁) (lazyWalkSupport G y o₂) ≤ (G.dist x y : ℝ≥0∞) + 2 :=
    fun o₁ o₂ ↦ by
      rw [SimpleGraph.edist_withGraphMetric]
      have h1 : G.edist (SimpleGraph.ofGraphMetric G (lazyWalkSupport G x o₁)) x ≤ 1 := by
        rw [SimpleGraph.edist_comm]; exact dist_lazyWalkSupport_le_one G x o₁
      have h2 := dist_lazyWalkSupport_le_one G y o₂
      have htri : G.edist (SimpleGraph.ofGraphMetric G (lazyWalkSupport G x o₁))
            (SimpleGraph.ofGraphMetric G (lazyWalkSupport G y o₂)) ≤ G.edist x y + 2 := by
        calc G.edist _ _ ≤ G.edist _ y + G.edist y _ := SimpleGraph.edist_triangle
          _ ≤ (G.edist _ x + G.edist x y) + G.edist y _ :=
            add_le_add_left SimpleGraph.edist_triangle _
          _ ≤ (1 + G.edist x y) + 1 := by gcongr
          _ = G.edist x y + 2 := by rw [add_comm 1 (G.edist x y), add_assoc]; norm_num
      have hxy : (G.edist x y).toENNReal = (G.dist x y : ℝ≥0∞) := by
        rw [← hreach.coe_dist_eq_edist, ENat.toENNReal_coe]
      refine (ENat.toENNReal_mono htri).trans_eq ?_; rw [ENat.toENNReal_add, hxy]; simp
  calc _ ≤ ∑ o₁, ∑ o₂, ENNReal.ofReal (lazyWalkWeight G β q x o₁ * lazyWalkWeight G β q y o₂) *
          ((G.dist x y : ℝ≥0∞) + 2) :=
        Finset.sum_le_sum fun o₁ _ ↦ Finset.sum_le_sum fun o₂ _ ↦ by gcongr; exact hbound o₁ o₂
    _ = ENNReal.ofReal (∑ o₁, ∑ o₂, lazyWalkWeight G β q x o₁ * lazyWalkWeight G β q y o₂) *
          ((G.dist x y : ℝ≥0∞) + 2) := by
        have hnn : ∀ o₁ o₂, 0 ≤ lazyWalkWeight G β q x o₁ * lazyWalkWeight G β q y o₂ :=
          fun o₁ o₂ ↦ mul_nonneg (hwx.nonneg o₁) (hwy.nonneg o₂)
        simp only [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hnn _ _),
          ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hnn _ _)]
    _ = (G.dist x y : ℝ≥0∞) + 2 := by
        have hsum : (∑ o₁, ∑ o₂, lazyWalkWeight G β q x o₁ * lazyWalkWeight G β q y o₂) = 1 := by
          simp_rw [← Finset.mul_sum, hwy.sum_eq_one, mul_one, hwx.sum_eq_one]
        rw [hsum, ENNReal.ofReal_one, one_mul]

/-- Finiteness of `W₁(m_x^{β,q}, m_y^{β,q})` for distinct reachable vertices `x ≠ y` and
$\beta \in [0, 1]$. -/
theorem wassersteinEDist_lazyWalkMeasure_ne_top {β : ℝ} (hβ : β ∈ Set.Icc 0 1) (q : ℝ)
    {x y : V} (hreach : G.Reachable x y) (hne : x ≠ y) :
    TauCeti.wassersteinEDist 1 (lazyWalkMeasure G β q x) (lazyWalkMeasure G β q y) ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp) (wassersteinEDist_lazyWalkMeasure_le G hβ q hreach hne)

/-- Guarded curvature bounds for distinct reachable vertices `x ≠ y` and $\beta \in [0, 1]$:
`-2 / G.dist x y ≤ generalizedOllivierRicci G β q x y ≤ 1`. -/
theorem generalizedOllivierRicci_bounds {β : ℝ} (hβ : β ∈ Set.Icc 0 1) (q : ℝ)
    {x y : V} (hreach : G.Reachable x y) (hne : x ≠ y) :
    -(2 : ℝ) / (G.dist x y : ℝ) ≤ generalizedOllivierRicci G β q x y ∧
      generalizedOllivierRicci G β q x y ≤ 1 := by
  obtain ⟨hpos_dist, _, _⟩ := pos_dist_and_pos_degree_of_reachable_of_ne G hreach hne
  have hd_pos : (0 : ℝ) < (G.dist x y : ℝ) := Nat.cast_pos.mpr hpos_dist
  have hle_real : (TauCeti.wassersteinEDist 1 (lazyWalkMeasure G β q x)
      (lazyWalkMeasure G β q y)).toReal ≤ (G.dist x y : ℝ) + 2 := by
    simpa [ENNReal.toReal_add] using
      ENNReal.toReal_mono (by simp) (wassersteinEDist_lazyWalkMeasure_le G hβ q hreach hne)
  rw [generalizedOllivierRicci_def]; refine ⟨?_, ?_⟩
  · have hdiv : (TauCeti.wassersteinEDist 1 (lazyWalkMeasure G β q x)
        (lazyWalkMeasure G β q y)).toReal / (G.dist x y : ℝ) ≤
        ((G.dist x y : ℝ) + 2) / (G.dist x y : ℝ) :=
      div_le_div_of_nonneg_right hle_real hd_pos.le
    have hsplit : ((G.dist x y : ℝ) + 2) / (G.dist x y : ℝ) = 1 + 2 / (G.dist x y : ℝ) := by
      field_simp [hd_pos.ne']
    rw [neg_div]; linarith
  · have hnonneg : 0 ≤ (TauCeti.wassersteinEDist 1 (lazyWalkMeasure G β q x)
        (lazyWalkMeasure G β q y)).toReal / (G.dist x y : ℝ) :=
      div_nonneg ENNReal.toReal_nonneg hd_pos.le
    linarith

/-- On an edge `G.Adj x y` with $\beta \in [0, 1]$,
`-2 ≤ generalizedOllivierRicci G β q x y ≤ 1`. -/
theorem generalizedOllivierRicci_bounds_of_adj {β : ℝ} (hβ : β ∈ Set.Icc 0 1) (q : ℝ)
    {x y : V} (hxy : G.Adj x y) :
    -2 ≤ generalizedOllivierRicci G β q x y ∧ generalizedOllivierRicci G β q x y ≤ 1 := by
  have hb := generalizedOllivierRicci_bounds G hβ q hxy.reachable hxy.ne
  rwa [SimpleGraph.dist_eq_one_iff_adj.mpr hxy, Nat.cast_one, div_one] at hb

/-- On an unweighted simple graph at $\beta = 0$ (where `G.dist x z = 1` on adjacent vertices
and `q` drops out), `generalizedOllivierRicci G 0 q x y` equals `G.ollivierRicci x y`. -/
theorem generalizedOllivierRicci_zero_left (q : ℝ) (x y : V) :
    generalizedOllivierRicci G 0 q x y = G.ollivierRicci x y := by
  rw [generalizedOllivierRicci_def, SimpleGraph.ollivierRicci_def,
    lazyWalkMeasure_zero_left, lazyWalkMeasure_zero_left]

/-- At $\beta = 1$, for distinct reachable vertices `x ≠ y`, generalized Ollivier–Ricci curvature
vanishes identically. -/
theorem generalizedOllivierRicci_one_left (q : ℝ) {x y : V}
    (hreach : G.Reachable x y) (hne : x ≠ y) :
    generalizedOllivierRicci G 1 q x y = 0 := by
  have hpos : (0 : ℝ) < (G.dist x y : ℝ) := Nat.cast_pos.mpr (hreach.pos_dist_of_ne hne)
  rw [generalizedOllivierRicci_def, lazyWalkMeasure_one_left, lazyWalkMeasure_one_left,
    TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, SimpleGraph.edist_withGraphMetric,
    SimpleGraph.ofGraphMetric_toGraphMetric, SimpleGraph.ofGraphMetric_toGraphMetric,
    ← hreach.coe_dist_eq_edist, ENat.toENNReal_coe, ENNReal.toReal_natCast,
    div_self hpos.ne', sub_self]

/-- Discrete Ricci flow edge-weight update rule
$w_{x y}^{(j+1)} = d^{(j)}(x, y) - \kappa_{x y}^{(j)} d^{(j)}(x, y)$. -/
def ricciFlowUpdate (d κ : ℝ) : ℝ := d - κ * d

/-- Definitional equation for `ricciFlowUpdate`. -/
theorem ricciFlowUpdate_def (d κ : ℝ) : ricciFlowUpdate d κ = d - κ * d := by rw [ricciFlowUpdate]

/-- Factored form `ricciFlowUpdate d κ = (1 - κ) * d`. -/
@[simp, grind =] theorem ricciFlowUpdate_eq_one_sub_mul (d κ : ℝ) :
    ricciFlowUpdate d κ = (1 - κ) * d := by rw [ricciFlowUpdate_def]; ring

/-- Nonnegative curvature shrinks nonnegative edge weights under `ricciFlowUpdate`. -/
theorem ricciFlowUpdate_le_self {d κ : ℝ} (hd : 0 ≤ d) (hκ : 0 ≤ κ) :
    ricciFlowUpdate d κ ≤ d := by rw [ricciFlowUpdate_def]; nlinarith

/-- Nonpositive curvature expands nonnegative edge weights under `ricciFlowUpdate`. -/
theorem self_le_ricciFlowUpdate {d κ : ℝ} (hd : 0 ≤ d) (hκ : κ ≤ 0) :
    d ≤ ricciFlowUpdate d κ := by rw [ricciFlowUpdate_def]; nlinarith

/-- `ricciFlowUpdate d κ` remains nonnegative when `0 ≤ d` and `κ ≤ 1`. -/
theorem ricciFlowUpdate_nonneg {d κ : ℝ} (hd : 0 ≤ d) (hκ : κ ≤ 1) :
    0 ≤ ricciFlowUpdate d κ := by
  rw [ricciFlowUpdate_eq_one_sub_mul]; exact mul_nonneg (sub_nonneg.mpr hκ) hd

end LazyWalkAndOllivierRicci

/-! ### 3. Weighted Forman–Ricci Curvature (Section 2.3) -/

section WeightedFormanRicci

variable {V : Type*}

/-- Weighted **Forman–Ricci curvature** of an edge `(u, v)` in a finite simple graph `G` with
vertex weights `wV : V → ℝ` and edge weights `wE : Sym2 V → ℝ`:
$$\mathcal{F}(s(u, v)) = w_{s(u, v)} \left(\frac{w_u}{w_{s(u, v)}} + \frac{w_v}{w_{s(u, v)}}
- \sum_{e_u \sim s(u, v)} \frac{w_u}{\sqrt{w_{s(u, v)} w_{e_u}}}
- \sum_{e_v \sim s(u, v)} \frac{w_v}{\sqrt{w_{s(u, v)} w_{e_v}}}\right).$$ -/
noncomputable def weightedFormanRicci [Fintype V] (G : SimpleGraph V)
    (wV : V → ℝ) (wE : Sym2 V → ℝ) (u v : V) : ℝ := by
  classical
  exact wE s(u, v) * (wV u / wE s(u, v) + wV v / wE s(u, v) -
    ∑ e' ∈ (G.edgeFinset.erase s(u, v)).filter (u ∈ ·),
      wV u / Real.sqrt (wE s(u, v) * wE e') -
    ∑ e' ∈ (G.edgeFinset.erase s(u, v)).filter (v ∈ ·),
      wV v / Real.sqrt (wE s(u, v) * wE e'))

/-- Definitional equation for `weightedFormanRicci`. -/
theorem weightedFormanRicci_def [Fintype V] (G : SimpleGraph V)
    (wV : V → ℝ) (wE : Sym2 V → ℝ) (u v : V) :
    weightedFormanRicci G wV wE u v = by
      classical
      exact wE s(u, v) * (wV u / wE s(u, v) + wV v / wE s(u, v) -
        ∑ e' ∈ (G.edgeFinset.erase s(u, v)).filter (u ∈ ·),
          wV u / Real.sqrt (wE s(u, v) * wE e') -
        ∑ e' ∈ (G.edgeFinset.erase s(u, v)).filter (v ∈ ·),
          wV v / Real.sqrt (wE s(u, v) * wE e')) := by
  rw [weightedFormanRicci]

/-- Explicit decidable-instance form of `weightedFormanRicci`. -/
theorem weightedFormanRicci_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (wV : V → ℝ) (wE : Sym2 V → ℝ) (u v : V) :
    weightedFormanRicci G wV wE u v =
      wE s(u, v) * (wV u / wE s(u, v) + wV v / wE s(u, v) -
        ∑ e' ∈ (G.edgeFinset.erase s(u, v)).filter (u ∈ ·),
          wV u / Real.sqrt (wE s(u, v) * wE e') -
        ∑ e' ∈ (G.edgeFinset.erase s(u, v)).filter (v ∈ ·),
          wV v / Real.sqrt (wE s(u, v) * wE e')) := by
  rw [weightedFormanRicci_def]; congr!

/-- Symmetry of weighted Forman–Ricci curvature in its two endpoints `u` and `v`. -/
theorem weightedFormanRicci_comm [Fintype V] (G : SimpleGraph V)
    (wV : V → ℝ) (wE : Sym2 V → ℝ) (u v : V) :
    weightedFormanRicci G wV wE u v = weightedFormanRicci G wV wE v u := by
  classical
  rw [weightedFormanRicci_eq, weightedFormanRicci_eq, Sym2.eq_swap]; ring

/-- Simplified expansion of `weightedFormanRicci` when `wE s(u, v) > 0` and incident edges carry
nonnegative weights. -/
theorem weightedFormanRicci_eq_of_pos [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (wV : V → ℝ) {wE : Sym2 V → ℝ} {u v : V}
    (huv : 0 < wE s(u, v)) (hwE : ∀ e' ∈ G.edgeSet, 0 ≤ wE e') :
    weightedFormanRicci G wV wE u v =
      wV u + wV v -
        ∑ e' ∈ (G.edgeFinset.erase s(u, v)).filter (u ∈ ·),
          wV u * Real.sqrt (wE s(u, v) / wE e') -
        ∑ e' ∈ (G.edgeFinset.erase s(u, v)).filter (v ∈ ·),
          wV v * Real.sqrt (wE s(u, v) / wE e') := by
  rw [weightedFormanRicci_eq]
  have hterm : ∀ x : V, ∀ e' ∈ (G.edgeFinset.erase s(u, v)).filter (x ∈ ·),
      wE s(u, v) * (wV x / Real.sqrt (wE s(u, v) * wE e')) =
        wV x * Real.sqrt (wE s(u, v) / wE e') := fun x e' he' ↦ by
    have he_mem := G.mem_edgeFinset.mp (Finset.erase_subset _ _ (Finset.mem_filter.mp he').1)
    rcases (hwE e' he_mem).eq_or_lt with he0 | hepos
    · simp [← he0]
    · rw [Real.sqrt_mul huv.le, Real.sqrt_div huv.le]
      have h1 := (Real.sqrt_pos.mpr huv).ne'; have h2 := (Real.sqrt_pos.mpr hepos).ne'
      calc wE s(u, v) * (wV x / (Real.sqrt (wE s(u, v)) * Real.sqrt (wE e')))
          = (Real.sqrt (wE s(u, v)) * Real.sqrt (wE s(u, v))) *
              (wV x / (Real.sqrt (wE s(u, v)) * Real.sqrt (wE e'))) := by
            rw [Real.mul_self_sqrt huv.le]
        _ = wV x * (Real.sqrt (wE s(u, v)) / Real.sqrt (wE e')) := by field_simp [h1, h2]
  have hdisj1 : wE s(u, v) * (wV u / wE s(u, v) + wV v / wE s(u, v)) = wV u + wV v := by
    field_simp [huv.ne']
  rw [mul_sub, mul_sub, hdisj1, Finset.mul_sum, Finset.sum_congr rfl (hterm u),
    Finset.mul_sum, Finset.sum_congr rfl (hterm v)]

/-- At unit vertex and edge weights (`wV ≡ 1`, `wE ≡ 1`), `weightedFormanRicci` on an edge
`G.Adj u v` equals `(G.formanRicciEdge s(u, v) : ℝ)`. -/
theorem weightedFormanRicci_unit [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) :
    weightedFormanRicci G (fun _ ↦ 1) (fun _ ↦ 1) u v = (G.formanRicciEdge s(u, v) : ℝ) := by
  classical
  rw [weightedFormanRicci_eq_of_pos G _ zero_lt_one (fun _ _ ↦ zero_le_one)]
  have hcard : ∀ a b : V, G.Adj a b →
      (((G.edgeFinset.erase s(a, b)).filter (a ∈ ·)).card : ℝ) = (G.degree a : ℝ) - 1 :=
    fun a b hab ↦ by
      have heq : (G.edgeFinset.erase s(a, b)).filter (a ∈ ·) =
          (G.incidenceFinset a).erase s(a, b) := by
        ext e'; simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_incidenceFinset,
          SimpleGraph.mem_edgeFinset]
        exact ⟨fun ⟨⟨hne, he⟩, ha⟩ ↦ ⟨hne, he, ha⟩, fun ⟨hne, he, ha⟩ ↦ ⟨⟨hne, he⟩, ha⟩⟩
      have hmem : s(a, b) ∈ G.incidenceFinset a :=
        G.mem_incidenceFinset.mpr ⟨G.mem_edgeSet.mpr hab, Sym2.mem_mk_left a b⟩
      rw [heq, Finset.card_erase_of_mem hmem, G.card_incidenceFinset_eq_degree a,
        Nat.cast_sub (G.degree_pos_of_adj hab), Nat.cast_one]
  have hcard_u := hcard u v huv; have hcard_v := hcard v u huv.symm
  rw [Sym2.eq_swap (a := v) (b := u)] at hcard_v
  simp only [div_one, Real.sqrt_one, mul_one, Finset.sum_const, nsmul_eq_mul]
  rw [hcard_u, hcard_v, SimpleGraph.formanRicciEdge_mk]; push_cast; ring

/-- At unit vertex and edge weights (`wV ≡ 1`, `wE ≡ 1`), `weightedFormanRicci` on an edge
`G.Adj u v` equals `G.frcCurvature s(u, v)`. -/
theorem weightedFormanRicci_unit_eq_frcCurvature [Fintype V] (G : SimpleGraph V)
    {u v : V} (huv : G.Adj u v) :
    weightedFormanRicci G (fun _ ↦ 1) (fun _ ↦ 1) u v = G.frcCurvature s(u, v) := by
  classical
  rw [weightedFormanRicci_unit G huv, SimpleGraph.frcCurvature_eq_formanRicciEdge]

end WeightedFormanRicci

/-! ### 4. Hodge 1-Laplacian and Simplicial Hodge Bridge (Section 4.1) -/

section HodgeOneLaplacian

/-- Lower Hodge $1$-Laplacian matrix $L_1^{\mathrm{down}} = B_1^\top B_1$. -/
def hodge1LaplacianDown {V E : Type*} [Fintype V] (B₁ : Matrix V E ℝ) : Matrix E E ℝ := B₁ᵀ * B₁

/-- Definitional equation for `hodge1LaplacianDown`. -/
theorem hodge1LaplacianDown_def {V E : Type*} [Fintype V] (B₁ : Matrix V E ℝ) :
    hodge1LaplacianDown B₁ = B₁ᵀ * B₁ := by rw [hodge1LaplacianDown]

/-- Upper Hodge $1$-Laplacian matrix $L_1^{\mathrm{up}} = B_2 B_2^\top$. -/
def hodge1LaplacianUp {E T : Type*} [Fintype T] (B₂ : Matrix E T ℝ) : Matrix E E ℝ := B₂ * B₂ᵀ

/-- Definitional equation for `hodge1LaplacianUp`. -/
theorem hodge1LaplacianUp_def {E T : Type*} [Fintype T] (B₂ : Matrix E T ℝ) :
    hodge1LaplacianUp B₂ = B₂ * B₂ᵀ := by rw [hodge1LaplacianUp]

/-- The Hodge $1$-Laplacian matrix $L_1 = B_1^\top B_1 + B_2 B_2^\top$ acting on edge
$1$-cochains. -/
def hodge1Laplacian {V E T : Type*} [Fintype V] [Fintype T]
    (B₁ : Matrix V E ℝ) (B₂ : Matrix E T ℝ) : Matrix E E ℝ := B₁ᵀ * B₁ + B₂ * B₂ᵀ

/-- Definitional equation for `hodge1Laplacian`. -/
theorem hodge1Laplacian_def {V E T : Type*} [Fintype V] [Fintype T]
    (B₁ : Matrix V E ℝ) (B₂ : Matrix E T ℝ) :
    hodge1Laplacian B₁ B₂ = B₁ᵀ * B₁ + B₂ * B₂ᵀ := by rw [hodge1Laplacian]

/-- Splitting `hodge1Laplacian` into lower and upper components $L_1^{\mathrm{down}} +
L_1^{\mathrm{up}}$. -/
theorem hodge1Laplacian_eq_down_add_up {V E T : Type*} [Fintype V] [Fintype T]
    (B₁ : Matrix V E ℝ) (B₂ : Matrix E T ℝ) :
    hodge1Laplacian B₁ B₂ = hodge1LaplacianDown B₁ + hodge1LaplacianUp B₂ := by
  rw [hodge1Laplacian_def, hodge1LaplacianDown_def, hodge1LaplacianUp_def]

/-- When the triangle set `T` is empty, `hodge1Laplacian` reduces to the lower component
$B_1^\top B_1$. -/
theorem hodge1Laplacian_eq_down_of_isEmpty {V E T : Type*} [Fintype V] [Fintype T] [IsEmpty T]
    (B₁ : Matrix V E ℝ) (B₂ : Matrix E T ℝ) : hodge1Laplacian B₁ B₂ = B₁ᵀ * B₁ := by
  rw [hodge1Laplacian_def, show B₂ * B₂ᵀ = 0 from by ext i j; simp [Matrix.mul_apply], add_zero]

/-- The Hodge $1$-Laplacian matrix $L_1$ is symmetric (Hermitian over $\mathbb{R}$). -/
theorem isHermitian_hodge1Laplacian {V E T : Type*} [Fintype V] [Fintype T]
    (B₁ : Matrix V E ℝ) (B₂ : Matrix E T ℝ) : (hodge1Laplacian B₁ B₂).IsHermitian := by
  rw [hodge1Laplacian_def, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma sum_sq_eq_double_sum {E α : Type*} [Fintype α]
    (s : Finset E) (x : E → ℝ) (M : E → α → ℝ) :
    (∑ a : α, (∑ i ∈ s, x i * M i a) ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, x i * (∑ a : α, M i a * M j a) * x j := by
  have hstep : ∀ a : α, (∑ i ∈ s, x i * M i a) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, x i * (M i a * M j a) * x j := fun a ↦ by
    rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hstep]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]

/-- The Hodge $1$-Laplacian matrix $L_1$ is positive semidefinite. -/
theorem posSemidef_hodge1Laplacian {V E T : Type*} [Fintype V] [Fintype T]
    (B₁ : Matrix V E ℝ) (B₂ : Matrix E T ℝ) : (hodge1Laplacian B₁ B₂).PosSemidef := by
  refine ⟨isHermitian_hodge1Laplacian B₁ B₂, fun x ↦ ?_⟩
  simp only [hodge1Laplacian_def, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    star_trivial, Finsupp.sum]
  have heq : (∑ i ∈ x.support, ∑ j ∈ x.support,
        x i * ((∑ v : V, B₁ v i * B₁ v j) + ∑ t : T, B₂ i t * B₂ j t) * x j) =
      (∑ v : V, (∑ i ∈ x.support, x i * B₁ v i) ^ 2) +
        (∑ t : T, (∑ i ∈ x.support, x i * B₂ i t) ^ 2) := by
    rw [sum_sq_eq_double_sum x.support x (fun i v ↦ B₁ v i),
      sum_sq_eq_double_sum x.support x B₂, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq]; exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Continuous linear map on real Euclidean spaces induced by a rectangular matrix
`A : Matrix m n ℝ`. -/
noncomputable def matrixCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
  A.toEuclideanLin.toContinuousLinearMap

/-- Definitional equation for `matrixCLM`. -/
theorem matrixCLM_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    matrixCLM A = A.toEuclideanLin.toContinuousLinearMap := by rw [matrixCLM]

/-- Evaluation of `matrixCLM` on `WithLp.toLp 2 x`. -/
@[simp, grind =] theorem matrixCLM_toLp {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : n → ℝ) : matrixCLM A (WithLp.toLp 2 x) = WithLp.toLp 2 (A *ᵥ x) := by
  rw [matrixCLM_def]; rfl

/-- Coordinatewise evaluation of `matrixCLM A x`. -/
@[simp, grind =] theorem matrixCLM_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (i : m) : matrixCLM A x i = (A *ᵥ x.ofLp) i := by
  rw [matrixCLM_def]; rfl

/-- The adjoint of `matrixCLM A` equals `matrixCLM Aᵀ`. -/
theorem adjoint_matrixCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) : ContinuousLinearMap.adjoint (matrixCLM A) = matrixCLM Aᵀ := by
  rw [matrixCLM_def, matrixCLM_def, ← LinearMap.adjoint_toContinuousLinearMap,
    ← Matrix.conjTranspose_eq_transpose_of_trivial A,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

/-- Composition of `matrixCLM` corresponds to matrix multiplication. -/
theorem matrixCLM_mul {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
    [DecidableEq n] [DecidableEq l] (A : Matrix m n ℝ) (B : Matrix n l ℝ) :
    matrixCLM (A * B) = (matrixCLM A).comp (matrixCLM B) := by
  ext x i; change ((A * B) *ᵥ x.ofLp) i = (A *ᵥ (B *ᵥ x.ofLp)) i; rw [Matrix.mulVec_mulVec]

/-- The Hodge $1$-Laplacian as a continuous linear operator on `EuclideanSpace ℝ E`. -/
noncomputable def hodge1LaplacianCLM {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
    [DecidableEq E] (B₁ : Matrix V E ℝ) (B₂ : Matrix E T ℝ) :
    EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (hodge1Laplacian B₁ B₂)

/-- Definitional equation for `hodge1LaplacianCLM`. -/
theorem hodge1LaplacianCLM_def {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
    [DecidableEq E] (B₁ : Matrix V E ℝ) (B₂ : Matrix E T ℝ) :
    hodge1LaplacianCLM B₁ B₂ = Matrix.toEuclideanCLM (𝕜 := ℝ) (hodge1Laplacian B₁ B₂) := by
  rw [hodge1LaplacianCLM]

/-- Evaluation of `hodge1LaplacianCLM B₁ B₂` on `x : EuclideanSpace ℝ E`. -/
@[simp, grind =] theorem hodge1LaplacianCLM_apply {V E T : Type*} [Fintype V] [Fintype E]
    [Fintype T] [DecidableEq E] (B₁ : Matrix V E ℝ) (B₂ : Matrix E T ℝ) (x : EuclideanSpace ℝ E)
    (e : E) : hodge1LaplacianCLM B₁ B₂ x e = ((hodge1Laplacian B₁ B₂) *ᵥ x.ofLp) e := by
  rw [hodge1LaplacianCLM_def]; rfl

/-- `hodge1LaplacianCLM B₁ B₂` coincides with `ContinuousLinearMap.hodgeLaplacian` applied to
`matrixCLM B₂` and `matrixCLM B₁`. -/
theorem hodge1LaplacianCLM_eq_hodgeLaplacian {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
    [DecidableEq E] [DecidableEq T] (B₁ : Matrix V E ℝ) (B₂ : Matrix E T ℝ) :
    hodge1LaplacianCLM B₁ B₂ = (matrixCLM B₂).hodgeLaplacian (matrixCLM B₁) := by
  classical
  rw [ContinuousLinearMap.hodgeLaplacian_def, adjoint_matrixCLM, adjoint_matrixCLM,
    ← matrixCLM_mul, ← matrixCLM_mul]
  ext x e; simp [hodge1Laplacian_def, add_comm, Matrix.add_mulVec]

/-- `hodge1LaplacianCLM B₁ B₂` is self-adjoint on `EuclideanSpace ℝ E`. -/
theorem isSelfAdjoint_hodge1LaplacianCLM {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
    [DecidableEq E] (B₁ : Matrix V E ℝ) (B₂ : Matrix E T ℝ) :
    IsSelfAdjoint (hodge1LaplacianCLM B₁ B₂) := by
  classical
  rw [hodge1LaplacianCLM_eq_hodgeLaplacian]
  exact (matrixCLM B₂).isSelfAdjoint_hodgeLaplacian (matrixCLM B₁)

/-- `hodge1LaplacianCLM B₁ B₂` is a positive operator on `EuclideanSpace ℝ E`. -/
theorem isPositive_hodge1LaplacianCLM {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
    [DecidableEq E] (B₁ : Matrix V E ℝ) (B₂ : Matrix E T ℝ) :
    (hodge1LaplacianCLM B₁ B₂).IsPositive := by
  classical
  rw [hodge1LaplacianCLM_eq_hodgeLaplacian]
  exact (matrixCLM B₂).isPositive_hodgeLaplacian (matrixCLM B₁)

/-- Quadratic form of `hodge1LaplacianCLM`:
$\langle L_1 x, x \rangle = \|B_1 x\|^2 + \|B_2^\top x\|^2$. -/
theorem inner_hodge1LaplacianCLM_self {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
    [DecidableEq E] (B₁ : Matrix V E ℝ) (B₂ : Matrix E T ℝ) (x : EuclideanSpace ℝ E) :
    ⟪hodge1LaplacianCLM B₁ B₂ x, x⟫_ℝ = ‖matrixCLM B₁ x‖ ^ 2 + ‖matrixCLM B₂ᵀ x‖ ^ 2 := by
  classical
  rw [hodge1LaplacianCLM_eq_hodgeLaplacian,
    (matrixCLM B₂).inner_hodgeLaplacian_apply_self (matrixCLM B₁) x, adjoint_matrixCLM]
  simp only [RCLike.ofReal_real_eq_id, id_eq, add_comm]

/-- Kernel characterization of `hodge1LaplacianCLM`:
$\ker(L_1) = \ker(B_1) \cap \ker(B_2^\top)$. -/
theorem ker_hodge1LaplacianCLM {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
    [DecidableEq E] (B₁ : Matrix V E ℝ) (B₂ : Matrix E T ℝ) :
    LinearMap.ker (hodge1LaplacianCLM B₁ B₂).toLinearMap =
      LinearMap.ker (matrixCLM B₁).toLinearMap ⊓ LinearMap.ker (matrixCLM B₂ᵀ).toLinearMap := by
  classical
  have hker := (matrixCLM B₂).ker_hodgeLaplacian (matrixCLM B₁)
  rw [← hodge1LaplacianCLM_eq_hodgeLaplacian, adjoint_matrixCLM, inf_comm] at hker; exact hker

/-- When the triangle set `T` is empty, `hodge1LaplacianCLM` reduces to
`(matrixCLM B₁ᵀ).comp (matrixCLM B₁)`. -/
theorem hodge1LaplacianCLM_eq_down_of_isEmpty {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
    [DecidableEq V] [DecidableEq E] [IsEmpty T] (B₁ : Matrix V E ℝ) (B₂ : Matrix E T ℝ) :
    hodge1LaplacianCLM B₁ B₂ = (matrixCLM B₁ᵀ).comp (matrixCLM B₁) := by
  ext x e
  rw [hodge1LaplacianCLM_apply, hodge1Laplacian_eq_down_of_isEmpty, ContinuousLinearMap.comp_apply]
  change ((B₁ᵀ * B₁) *ᵥ x.ofLp) e = (B₁ᵀ *ᵥ (B₁ *ᵥ x.ofLp)) e; rw [← Matrix.mulVec_mulVec]

section SimplicialBridge

/-- Canonical unitary identification between the $\ell^2$ space `lp (fun _ : α ↦ ℝ) 2` and
`EuclideanSpace ℝ α` on a finite index type `α`. -/
def lpEquivEuclideanSpace (α : Type*) [Fintype α] :
    lp (fun _ : α ↦ ℝ) 2 ≃ₗᵢ[ℝ] EuclideanSpace ℝ α where
  toFun x := WithLp.toLp 2 (fun i ↦ x i)
  invFun y := ⟨fun i ↦ y i, Memℓp.all _⟩
  left_inv x := by ext i; rfl
  right_inv y := by ext i; rfl
  map_add' x y := by ext i; rfl
  map_smul' c x := by ext i; rfl
  norm_map' x := by
    change ‖WithLp.toLp 2 (fun i : α ↦ x i)‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2 (fun i : α ↦ x i)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
        lp.inner_eq_tsum, tsum_fintype]
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : α ↦ x i)), norm_nonneg x]

@[simp] private theorem lpEquivEuclideanSpace_symm_apply {α : Type*} [Fintype α]
    (y : EuclideanSpace ℝ α) (i : α) : (lpEquivEuclideanSpace α).symm y i = y i := by
  rw [lpEquivEuclideanSpace]; rfl

private lemma adjoint_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] (e : E ≃ₗᵢ[ℝ] F) :
    ContinuousLinearMap.adjoint e.toContinuousLinearEquiv.toContinuousLinearMap =
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext; intro y; apply ext_inner_left ℝ; intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪e x, y⟫_ℝ = ⟪x, e.symm y⟫_ℝ; exact e.inner_map_eq_flip x y

/-- The canonical vertex-edge incidence matrix $B_1$ of an ordered finite abstract simplicial
complex `K`, whose `(v, c)`-entry is the boundary coefficient of the `0`-cell `v` in the
`1`-cell `c`. -/
noncomputable def simplicialIncidenceB1 {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) : Matrix (K.RealizationCell 0) (K.RealizationCell 1) ℝ :=
  fun v c ↦ TauCeti.OrderedSimplicialChain.boundaryCell ℝ c v

/-- Definitional equation for `simplicialIncidenceB1`. -/
theorem simplicialIncidenceB1_def {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (v : K.RealizationCell 0) (c : K.RealizationCell 1) :
    simplicialIncidenceB1 K v c = TauCeti.OrderedSimplicialChain.boundaryCell ℝ c v := by
  rw [simplicialIncidenceB1]

/-- When `K` has no `2`-cells (`IsEmpty (K.RealizationCell 2)`), `hodge1LaplacianCLM` of
`simplicialIncidenceB1 K` (with arbitrary `B₂` over `K.RealizationCell 2`) is unitarily
conjugate to Eckmann's unit-weight simplicial Hodge $1$-Laplacian
`K.hodgeLaplacian K.isPositiveSimplicialWeight_unitSimplicialWeight 1`. -/
theorem hodge1LaplacianCLM_eq_simplicialHodgeLaplacian {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    [Fintype (K.RealizationCell 0)] [Fintype (K.RealizationCell 1)]
    [Fintype (K.RealizationCell 2)] [DecidableEq (K.RealizationCell 1)]
    [IsEmpty (K.RealizationCell 2)] (B₂ : Matrix (K.RealizationCell 1) (K.RealizationCell 2) ℝ) :
    hodge1LaplacianCLM (simplicialIncidenceB1 K) B₂ =
      (lpEquivEuclideanSpace _).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        K.hodgeLaplacian K.isPositiveSimplicialWeight_unitSimplicialWeight 1 ∘L
        (lpEquivEuclideanSpace _).symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  classical
  let hw1 := K.isPositiveSimplicialWeight_unitSimplicialWeight
  let e₀ := lpEquivEuclideanSpace (K.RealizationCell 0)
  let e₁ := lpEquivEuclideanSpace (K.RealizationCell 1)
  have hbd : e₀.toContinuousLinearEquiv.toContinuousLinearMap ∘L K.weightedBoundary hw1 0 ∘L
      e₁.symm.toContinuousLinearEquiv.toContinuousLinearMap =
        matrixCLM (simplicialIncidenceB1 K) := by
    ext y v
    change (K.weightedBoundary hw1 0 (e₁.symm y)) v = ((simplicialIncidenceB1 K) *ᵥ y.ofLp) v
    let z := K.weightScaleEquiv hw1 1 (e₁.symm y)
    have hws : K.weightScaleEquiv hw1 0 (K.weightedBoundary hw1 0 (e₁.symm y)) v =
        TauCeti.OrderedSimplicialChain.boundary ℝ 0 z v :=
      congrArg (fun f : K.RealizationCell 0 →₀ ℝ ↦ f v)
        (K.weightScaleEquiv_weightedBoundary hw1 0 (e₁.symm y))
    rw [K.weightScaleEquiv_apply, AbstractSimplicialComplex.unitSimplicialWeight_apply,
      Real.sqrt_one, inv_one, one_mul] at hws
    rw [hws]
    have hz : z = ∑ c : K.RealizationCell 1, z c • Finsupp.single c (1 : ℝ) := by
      simp [Finsupp.smul_single]
    have hsum : (TauCeti.OrderedSimplicialChain.boundary ℝ 0 z) v =
        ∑ c : K.RealizationCell 1, z c * TauCeti.OrderedSimplicialChain.boundaryCell ℝ c v := by
      conv_lhs => rw [hz]
      rw [map_sum, Finsupp.finsetSum_apply]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [map_smul, TauCeti.OrderedSimplicialChain.boundary_single_one, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul]
    rw [hsum, Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hzc : z c = y c := by
      dsimp only [z, e₁]; rw [K.weightScaleEquiv_apply,
        AbstractSimplicialComplex.unitSimplicialWeight_apply, Real.sqrt_one, inv_one, one_mul,
        lpEquivEuclideanSpace_symm_apply]
    rw [hzc, simplicialIncidenceB1_def, mul_comm]
  have hbd_adj : e₁.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      ContinuousLinearMap.adjoint (K.weightedBoundary hw1 0) ∘L
      e₀.symm.toContinuousLinearEquiv.toContinuousLinearMap =
        matrixCLM (simplicialIncidenceB1 K)ᵀ := by
    have hadj_lhs : ContinuousLinearMap.adjoint
        (e₀.toContinuousLinearEquiv.toContinuousLinearMap ∘L K.weightedBoundary hw1 0 ∘L
          e₁.symm.toContinuousLinearEquiv.toContinuousLinearMap) =
        e₁.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          ContinuousLinearMap.adjoint (K.weightedBoundary hw1 0) ∘L
          e₀.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        adjoint_linearIsometryEquiv e₀, adjoint_linearIsometryEquiv e₁.symm,
        LinearIsometryEquiv.symm_symm, ContinuousLinearMap.comp_assoc]
    rw [← hadj_lhs, hbd, adjoint_matrixCLM]
  have hup_zero : K.weightedBoundary hw1 1 = 0 := by
    ext x c; have hx : x = 0 := Subsingleton.elim x 0; rw [hx, map_zero, zero_apply]
  have hlap1 : K.hodgeLaplacian hw1 1 =
      ContinuousLinearMap.adjoint (K.weightedBoundary hw1 0) ∘L K.weightedBoundary hw1 0 := by
    rw [AbstractSimplicialComplex.hodgeLaplacian_succ, hup_zero,
      ContinuousLinearMap.zero_comp, zero_add]
  have hconj : (matrixCLM (simplicialIncidenceB1 K)ᵀ).comp (matrixCLM (simplicialIncidenceB1 K)) =
      e₁.toContinuousLinearEquiv.toContinuousLinearMap ∘L K.hodgeLaplacian hw1 1 ∘L
        e₁.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    rw [← hbd_adj, ← hbd, hlap1]; ext y c; simp only [ContinuousLinearMap.comp_apply]; rfl
  rw [hodge1LaplacianCLM_eq_down_of_isEmpty, hconj]

end SimplicialBridge

end HodgeOneLaplacian

/-! ### 5. Non-Vacuity Witnesses on `Fin 3` and `Fin 5` -/

section NonVacuityWitnesses

private def fin3NonUnifVertexWeight : Fin 3 → ℝ
  | 0 => 1 | 1 => 2 | 2 => 3

private def fin3NonUnifEdgeWeight (i j : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 3 else 0

/-- Non-vacuity witness on `Fin 3`: a connected non-uniform weighted graph with strictly
positive non-constant vertex weights satisfies the Dirichlet energy identity
$\langle \nabla f, \nabla f \rangle_{\ell_h^2(E)} = \langle f, \Delta f \rangle_{\ell_h^2(V)}
> 0$. -/
theorem witness_discreteCalculus_finThree :
    ∃ (a : Fin 3 → ℝ) (w : Fin 3 → Fin 3 → ℝ) (f : Fin 3 → ℝ),
      (∀ m, 0 < a m) ∧ WeightedGraph.IsGraphWeight w ∧
      edgeWeightInner w (discreteGrad f) (discreteGrad f) =
        vertexInner a f (discreteLaplacian a w f) ∧
      0 < vertexInner a f (discreteLaplacian a w f) := by
  let a := fin3NonUnifVertexWeight; let w := fin3NonUnifEdgeWeight
  let f : Fin 3 → ℝ := fun i ↦ (i : ℝ)
  have ha : ∀ m, 0 < a m := fun m ↦ by fin_cases m <;> simp [a, fin3NonUnifVertexWeight]
  have hw : WeightedGraph.IsGraphWeight w := (WeightedGraph.isGraphWeight_finite_iff w).mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [w, fin3NonUnifEdgeWeight],
     fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [w, fin3NonUnifEdgeWeight],
     fun i ↦ by fin_cases i <;> simp [w, fin3NonUnifEdgeWeight]⟩
  have hid := dirichletEnergy_eq_vertexInner_discreteLaplacian ha hw f
  have hval : edgeWeightInner w (discreteGrad f) (discreteGrad f) = 5 := by
    rw [edgeWeightInner_def, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, discreteGrad_apply, f, w, fin3NonUnifEdgeWeight]; norm_num
  exact ⟨a, w, f, ha, hw, hid, by linarith⟩

/-- Positive curvature witness on $K_3$ (`Fin 3`): the $(\beta, q)$-lazy walk measure at
$\beta = 1 / 2$ is a probability measure, and at $\beta = 0$,
`generalizedOllivierRicci (⊤ : SimpleGraph (Fin 3)) 0 q 0 1 = 1 / 2 > 0`. -/
theorem witness_generalizedOllivierRicci_pos_finThree (q : ℝ) :
    MeasureTheory.IsProbabilityMeasure (lazyWalkMeasure (⊤ : SimpleGraph (Fin 3)) (1 / 2) q 0) ∧
      generalizedOllivierRicci (⊤ : SimpleGraph (Fin 3)) 0 q 0 1 = 1 / 2 := by
  have hdeg : 0 < (⊤ : SimpleGraph (Fin 3)).degree 0 :=
    (⊤ : SimpleGraph (Fin 3)).degree_pos_of_adj (v := 1) (by decide)
  refine ⟨isProbabilityMeasure_lazyWalkMeasure _ ⟨by norm_num, by norm_num⟩ q hdeg, ?_⟩
  rw [generalizedOllivierRicci_zero_left,
    SimpleGraph.ollivierRicci_top (V := Fin 3) (by simp) (by decide)]; norm_num

/-- Genuine $\beta > 0$ lazy-walk witness on $K_3$ (`Fin 3`): for $\beta = 1 / 2$ and any
`q`, `generalizedOllivierRicci (⊤ : SimpleGraph (Fin 3)) (1 / 2) q 0 1 = 3 / 4 > 0`. -/
theorem witness_generalizedOllivierRicci_lazy_finThree (q : ℝ) :
    generalizedOllivierRicci (⊤ : SimpleGraph (Fin 3)) (1 / 2) q 0 1 = 3 / 4 := by
  classical
  let G : SimpleGraph (Fin 3) := ⊤
  have h01 : G.Adj 0 1 := by decide
  have hdeg0 : G.degree 0 = 2 := by
    rw [← G.card_neighborFinset_eq_degree, SimpleGraph.top_neighborFinset_eq_erase]; decide
  have hdeg1 : G.degree 1 = 2 := by
    rw [← G.card_neighborFinset_eq_degree, SimpleGraph.top_neighborFinset_eq_erase]; decide
  have hinj : Function.Injective (SimpleGraph.toGraphMetric G) :=
    (SimpleGraph.toGraphMetric G).injective
  have hW_ge : (1 / 4 : ℝ) ≤ (TauCeti.wassersteinEDist 1
      (lazyWalkMeasure G (1 / 2) q 0) (lazyWalkMeasure G (1 / 2) q 1)).toReal := by
    let f : SimpleGraph.WithGraphMetric G → ℝ := fun z ↦
      if SimpleGraph.ofGraphMetric G z = 0 then 1 else 0
    have hlip : LipschitzWith 1 f := by
      rw [G.lipschitzWith_one_withGraphMetric_iff]
      intro x y _; dsimp only [f]; simp only [SimpleGraph.ofGraphMetric_toGraphMetric]
      by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]
    have hint : ∀ v : Fin 3, Integrable f (lazyWalkMeasure G (1 / 2) q v) := fun _ ↦
      MeasureTheory.integrable_finiteProbMeasure _ _ _
    have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hlip (hint 0) (hint 1)
    have hint0 : ∫ z, f z ∂lazyWalkMeasure G (1 / 2) q 0 = 1 / 2 := by
      rw [lazyWalkMeasure_def, MeasureTheory.integral_finiteProbMeasure _
        (isWeightVec_lazyWalkWeight G ⟨by norm_num, by norm_num⟩ q
          (G.degree_pos_of_adj h01)).nonneg, Fintype.sum_option, lazyWalkWeight_none]
      have hfsum : (∑ y : G.neighborFinset 0,
          lazyWalkWeight G (1 / 2) q 0 (some y) • f (lazyWalkSupport G 0 (some y))) = 0 :=
        Finset.sum_eq_zero fun y _ ↦ by
          have hne0 : y.1 ≠ 0 := ((G.mem_neighborFinset 0 y.1).mp y.2).ne.symm
          simp [f, hne0]
      rw [hfsum]; simp [f]
    have hint1 : ∫ z, f z ∂lazyWalkMeasure G (1 / 2) q 1 = 1 / 4 := by
      rw [lazyWalkMeasure_def, MeasureTheory.integral_finiteProbMeasure _
        (isWeightVec_lazyWalkWeight G ⟨by norm_num, by norm_num⟩ q
          (G.degree_pos_of_adj h01.symm)).nonneg, Fintype.sum_option, lazyWalkWeight_none]
      have h0mem : (0 : Fin 3) ∈ G.neighborFinset 1 := (G.mem_neighborFinset 1 0).mpr h01.symm
      have hsum : (∑ y : G.neighborFinset 1,
          lazyWalkWeight G (1 / 2) q 1 (some y) • f (lazyWalkSupport G 1 (some y))) = 1 / 4 := by
        rw [Finset.sum_eq_single ⟨0, h0mem⟩]
        · rw [lazyWalkWeight_some_eq G (1 / 2) q (G.degree_pos_of_adj h01.symm) ⟨0, h0mem⟩, hdeg1]
          simp [f]; norm_num
        · intro y _ hyne; have hy0 : y.1 ≠ 0 := fun h ↦ hyne (Subtype.ext h)
          simp [f, hy0]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum]; simp [f]
    rw [hint0, hint1, show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num] at hkr
    exact (ENNReal.ofReal_le_iff_le_toReal
      (wassersteinEDist_lazyWalkMeasure_ne_top G ⟨by norm_num, by norm_num⟩ q
        h01.reachable h01.ne)).mp hkr
  have hW_le : (TauCeti.wassersteinEDist 1
      (lazyWalkMeasure G (1 / 2) q 0) (lazyWalkMeasure G (1 / 2) q 1)).toReal ≤ 1 / 4 := by
    let sx := lazyWalkSupport G 0; let sy := lazyWalkSupport G 1
    let W : Option (G.neighborFinset 0) → Option (G.neighborFinset 1) → ℝ := fun o₁ o₂ ↦
      if sx o₁ = sy o₂ then 1 / 4 else if o₁ = none ∧ o₂ = none then 1 / 4 else 0
    have hrow : ∀ o₁, ∑ o₂, W o₁ o₂ = lazyWalkWeight G (1 / 2) q 0 o₁ := fun o₁ ↦ by
      rcases o₁ with _ | ⟨a, ha⟩
      · have h0m : (0 : Fin 3) ∈ G.neighborFinset 1 := (G.mem_neighborFinset 1 0).mpr h01.symm
        rw [Fintype.sum_option, Finset.sum_eq_single ⟨0, h0m⟩]
        · simp [W, sx, sy, hinj.eq_iff]; norm_num
        · intro y _ hy
          simp [W, sx, sy, hinj.eq_iff,
            show (0 : Fin 3) ≠ y.1 from fun h ↦ hy (Subtype.ext h.symm)]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [lazyWalkWeight_some_eq G (1 / 2) q (G.degree_pos_of_adj h01) ⟨a, ha⟩, hdeg0,
          Fintype.sum_option]
        have hne0 : a ≠ 0 := ((G.mem_neighborFinset 0 a).mp ha).ne.symm
        fin_cases a
        · exact absurd rfl hne0
        · rw [show (∑ y : G.neighborFinset 1, W (some ⟨_, ha⟩) (some y)) = 0 from
            Finset.sum_eq_zero fun y _ ↦ by
              simp [W, sx, sy, hinj.eq_iff, ((G.mem_neighborFinset 1 y.1).mp y.2).ne]]
          simp [W, sx, sy]; norm_num
        · have h2m : (2 : Fin 3) ∈ G.neighborFinset 1 := (G.mem_neighborFinset 1 2).mpr (by decide)
          rw [Finset.sum_eq_single ⟨2, h2m⟩]
          · simp [W, sx, sy, hinj.eq_iff]; norm_num
          · intro y _ hy
            simp [W, sx, sy, hinj.eq_iff,
              show (2 : Fin 3) ≠ y.1 from fun h ↦ hy (Subtype.ext h.symm)]
          · intro h; exact (h (Finset.mem_univ _)).elim
    have hcol : ∀ o₂, ∑ o₁, W o₁ o₂ = lazyWalkWeight G (1 / 2) q 1 o₂ := fun o₂ ↦ by
      rcases o₂ with _ | ⟨b, hb⟩
      · have h1m : (1 : Fin 3) ∈ G.neighborFinset 0 := (G.mem_neighborFinset 0 1).mpr h01
        rw [Fintype.sum_option, Finset.sum_eq_single ⟨1, h1m⟩]
        · simp [W, sx, sy, hinj.eq_iff]; norm_num
        · intro x _ hx
          simp [W, sx, sy, hinj.eq_iff, show x.1 ≠ 1 from fun h ↦ hx (Subtype.ext h)]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [lazyWalkWeight_some_eq G (1 / 2) q (G.degree_pos_of_adj h01.symm) ⟨b, hb⟩, hdeg1,
          Fintype.sum_option]
        have hne1 : b ≠ 1 := ((G.mem_neighborFinset 1 b).mp hb).ne.symm
        fin_cases b
        · rw [show (∑ x : G.neighborFinset 0, W (some x) (some ⟨_, hb⟩)) = 0 from
            Finset.sum_eq_zero fun x _ ↦ by
              simp [W, sx, sy, hinj.eq_iff, ((G.mem_neighborFinset 0 x.1).mp x.2).ne.symm]]
          simp [W, sx, sy]; norm_num
        · exact absurd rfl hne1
        · have h2m : (2 : Fin 3) ∈ G.neighborFinset 0 := (G.mem_neighborFinset 0 2).mpr (by decide)
          rw [Finset.sum_eq_single ⟨2, h2m⟩]
          · simp [W, sx, sy, hinj.eq_iff]; norm_num
          · intro x _ hx
            simp [W, sx, sy, hinj.eq_iff, show x.1 ≠ 2 from fun h ↦ hx (Subtype.ext h)]
          · intro h; exact (h (Finset.mem_univ _)).elim
    have hle := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
      (p := 1) one_ne_zero ENNReal.one_ne_top sx sy
      ⟨fun o₁ o₂ ↦ by dsimp only [W]; split_ifs <;> norm_num, hrow, hcol⟩
    simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hle
    have hcost : (∑ o₁, ∑ o₂, ENNReal.ofReal (W o₁ o₂) * EDist.edist (sx o₁) (sy o₂)) =
        ENNReal.ofReal (1 / 4) := by
      have hterm : ∀ o₁ o₂, ENNReal.ofReal (W o₁ o₂) * EDist.edist (sx o₁) (sy o₂) =
          if o₁ = none ∧ o₂ = none then ENNReal.ofReal (1 / 4) else 0 := fun o₁ o₂ ↦ by
        by_cases heq : sx o₁ = sy o₂
        · have hnot : ¬ (o₁ = none ∧ o₂ = none) := by rintro ⟨rfl, rfl⟩; exact h01.ne (hinj heq)
          simp [heq, hnot]
        · by_cases hnn : o₁ = none ∧ o₂ = none
          · rcases hnn with ⟨rfl, rfl⟩
            have h01ed : EDist.edist (sx none) (sy none) = 1 := by
              rw [SimpleGraph.edist_withGraphMetric]
              simp [sx, sy, SimpleGraph.edist_eq_one_iff_adj.mpr h01]
            simp [W, heq, h01ed]
          · simp [W, heq, hnn]
      simp_rw [hterm]
      rw [Finset.sum_eq_single none (fun o₁ _ ho₁ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ho₁])
          fun h ↦ (h (Finset.mem_univ _)).elim,
        Finset.sum_eq_single none (fun o₂ _ ho₂ ↦ by simp [ho₂])
          fun h ↦ (h (Finset.mem_univ _)).elim]
      simp
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle.trans_eq hcost)
    simpa [lazyWalkMeasure_def, sx, sy, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      using hreal
  rw [generalizedOllivierRicci_def, SimpleGraph.dist_eq_one_iff_adj.mpr h01, Nat.cast_one,
    div_one, le_antisymm hW_le hW_ge]; norm_num

/-- Negative curvature witness on `Fin 5`: there exists a locally finite tree on
`Fin 5` with strictly negative generalized Ollivier–Ricci curvature at $\beta = 0$
(and Ricci flow expands its weight). -/
theorem witness_generalizedOllivierRicci_neg_finFive (q : ℝ) :
    ∃ (G : SimpleGraph (Fin 5)) (_ : G.LocallyFinite) (u v : Fin 5),
      G.Adj u v ∧ generalizedOllivierRicci G 0 q u v < 0 ∧
      1 < ricciFlowUpdate 1 (generalizedOllivierRicci G 0 q u v) := by
  obtain ⟨G, hloc, u, v, huv, hneg⟩ := SimpleGraph.exists_neg_ollivierRicci_finFive
  refine ⟨G, hloc, u, v, huv, ?_, ?_⟩
  · simpa [generalizedOllivierRicci_zero_left] using hneg
  · rw [ricciFlowUpdate_def, generalizedOllivierRicci_zero_left]; linarith

/-- Weighted Forman–Ricci witness on $K_3$ (`Fin 3`) and `Fin 5`: unit-weight Forman–Ricci
curvature vanishes on $K_3$, becomes strictly negative on $K_3$ under non-uniform edge weights,
and is strictly negative on an internal edge of a `Fin 5` tree. -/
theorem witness_weightedFormanRicci_finThree_and_finFive :
    weightedFormanRicci (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) (fun _ ↦ 1) 0 1 = 0 ∧
    weightedFormanRicci (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1)
      (fun e ↦ if e = s(0, 1) then 4 else 1) 0 1 = -2 ∧
    ∃ (G : SimpleGraph (Fin 5)) (u v : Fin 5), G.Adj u v ∧
      weightedFormanRicci G (fun _ ↦ 1) (fun _ ↦ 1) u v < 0 := by
  have hk3_unit :
      weightedFormanRicci (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) (fun _ ↦ 1) 0 1 = 0 := by
    classical
    rw [weightedFormanRicci_unit _ (by decide), SimpleGraph.formanRicciEdge_mk]
    have hdeg : ∀ v : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree v = 2 := fun v ↦ by
      rw [← (⊤ : SimpleGraph (Fin 3)).card_neighborFinset_eq_degree,
        SimpleGraph.top_neighborFinset_eq_erase]; fin_cases v <;> decide
    rw [hdeg 0, hdeg 1]; norm_num
  have hk3_nonunif : weightedFormanRicci (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1)
      (fun e ↦ if e = s(0, 1) then 4 else 1) 0 1 = -2 := by
    rw [weightedFormanRicci_eq_of_pos _ _ (by norm_num) (fun e _ ↦ by split_ifs <;> norm_num)]
    have hinc0 : ((⊤ : SimpleGraph (Fin 3)).edgeFinset.erase s(0, 1)).filter
        ((0 : Fin 3) ∈ ·) = {s(0, 2)} := by
      ext e; induction e using Sym2.ind with | _ a b =>
        simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_edgeFinset,
          Finset.mem_singleton, Sym2.mem_iff, Sym2.eq_iff]; fin_cases a <;> fin_cases b <;> decide
    have hinc1 : ((⊤ : SimpleGraph (Fin 3)).edgeFinset.erase s(0, 1)).filter
        ((1 : Fin 3) ∈ ·) = {s(1, 2)} := by
      ext e; induction e using Sym2.ind with | _ a b =>
        simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_edgeFinset,
          Finset.mem_singleton, Sym2.mem_iff, Sym2.eq_iff]; fin_cases a <;> fin_cases b <;> decide
    rw [hinc0, hinc1, Finset.sum_singleton, Finset.sum_singleton,
      show (if s((0 : Fin 3), 1) = s(0, 1) then (4 : ℝ) else 1) = 4 by simp,
      show (if s((0 : Fin 3), 2) = s(0, 1) then (4 : ℝ) else 1) = 1 by simp [Fin.ext_iff],
      show (if s((1 : Fin 3), 2) = s(0, 1) then (4 : ℝ) else 1) = 1 by simp [Fin.ext_iff],
      div_one, one_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  classical
  let T : SimpleGraph (Fin 5) := SimpleGraph.fromRel fun a b : Fin 5 ↦
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 1 ∧ b = 4)
  have h01 : T.Adj 0 1 := by simp [T, SimpleGraph.fromRel]
  have hd0 : T.degree 0 = 2 := by
    rw [← T.card_neighborFinset_eq_degree, show T.neighborFinset 0 = {1, 2} by
      ext x; rw [SimpleGraph.mem_neighborFinset]; fin_cases x <;> simp [T, SimpleGraph.fromRel]]
    decide
  have hd1 : T.degree 1 = 3 := by
    rw [← T.card_neighborFinset_eq_degree, show T.neighborFinset 1 = {0, 3, 4} by
      ext x; rw [SimpleGraph.mem_neighborFinset]; fin_cases x <;> simp [T, SimpleGraph.fromRel]]
    decide
  have hT_neg : weightedFormanRicci T (fun _ ↦ 1) (fun _ ↦ 1) 0 1 < 0 := by
    rw [weightedFormanRicci_unit T h01, SimpleGraph.formanRicciEdge_mk, hd0, hd1]; norm_num
  exact ⟨hk3_unit, hk3_nonunif, T, 0, 1, h01, hT_neg⟩

/-- Explicit oriented vertex-edge incidence matrix $B_1$ of the $3$-cycle on `Fin 3`. -/
def triangleIncidenceB1 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun v e ↦
  if e = 0 then (if v = 0 then -1 else if v = 1 then 1 else 0)
  else if e = 1 then (if v = 1 then -1 else if v = 2 then 1 else 0)
  else (if v = 0 then -1 else if v = 2 then 1 else 0)

/-- Definitional equation for `triangleIncidenceB1`. -/
theorem triangleIncidenceB1_def : triangleIncidenceB1 = Matrix.of fun v e ↦
    if e = 0 then (if v = 0 then -1 else if v = 1 then 1 else 0)
    else if e = 1 then (if v = 1 then -1 else if v = 2 then 1 else 0)
    else (if v = 0 then -1 else if v = 2 then 1 else 0) := by rw [triangleIncidenceB1]

/-- Explicit oriented edge-triangle incidence matrix $B_2$ of the filled $2$-simplex on `Fin 3`. -/
def triangleIncidenceB2 : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun e _ ↦ if e = 2 then -1 else 1

/-- Definitional equation for `triangleIncidenceB2`. -/
theorem triangleIncidenceB2_def :
    triangleIncidenceB2 = Matrix.of fun e _ ↦ if e = 2 then -1 else 1 := by rw [triangleIncidenceB2]

/-- Hodge $1$-Laplacian witness on `Fin 3` contrasting the hollow triangle ($T = \mathrm{Empty}$,
nontrivial harmonic cycle `![1, 1, -1]`) and filled triangle ($T = \mathrm{Fin}\,1$, $L_1 = 3 I_3$
and trivial harmonic kernel). -/
theorem witness_hodge1Laplacian_finThree :
    (∃ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 ∧
      x ∈ LinearMap.ker
        (hodge1LaplacianCLM triangleIncidenceB1 (0 : Matrix (Fin 3) Empty ℝ)).toLinearMap) ∧
    hodge1Laplacian triangleIncidenceB1 triangleIncidenceB2 =
      (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    LinearMap.ker
      (hodge1LaplacianCLM triangleIncidenceB1 triangleIncidenceB2).toLinearMap = ⊥ := by
  have hB1 : triangleIncidenceB1ᵀ * triangleIncidenceB1 = Matrix.of fun i j : Fin 3 ↦
      if i = j then 2 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -1 else 1 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.of_apply, triangleIncidenceB1_def]; fin_cases i <;> fin_cases j <;> norm_num
  have hB2 : triangleIncidenceB2 * triangleIncidenceB2ᵀ = Matrix.of fun i j : Fin 3 ↦
      if i = j then 1 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else -1 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one,
      Matrix.of_apply, triangleIncidenceB2_def]; fin_cases i <;> fin_cases j <;> norm_num
  have hL : hodge1Laplacian triangleIncidenceB1 triangleIncidenceB2 =
      (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [hodge1Laplacian_def, hB1, hB2]; ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  refine ⟨?_, hL, ?_⟩
  · let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun e : Fin 3 ↦ if e = 2 then -1 else 1
    refine ⟨x, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h; simp [x] at h0, ?_⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]; ext e
    rw [hodge1LaplacianCLM_apply, hodge1Laplacian_eq_down_of_isEmpty, hB1]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, PiLp.zero_apply]
    fin_cases e <;> simp [x] <;> norm_num
  · rw [Submodule.eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
    ext e; have he := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v e) hx
    rw [hodge1LaplacianCLM_apply, hL, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      smul_eq_mul, PiLp.zero_apply] at he
    have h3 : (3 : ℝ) * x e = 0 := he; change x e = 0; linarith

end NonVacuityWitnesses

end Papers.arxiv_2609_38988
