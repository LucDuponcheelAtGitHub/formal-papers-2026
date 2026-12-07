module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brooks Kinch, Xiaozhe Hu, Yilong Huang,
   Martine Dyring Hansen, Sunniva Meltzer, Nathaniel Donald Hamlin, David Sirajuddin, Eric C.
   Cyr, Nathaniel Trask, "A Hybridizable Neural Time Integrator for Stable Autoregressive
   Forecasting", arXiv:2604.21101 (v1), https://arxiv.org/abs/2604.21101v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.PiecewiseLinear
public import PaperLib.NumericalAnalysis.FiniteElement.WhitneyDeRham
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Mixed Finite Element Exterior Calculus and Discrete Hodge Laplacian

Variational and matrix formulation of the 1D $dg\mathbf{P}_0 \times \mathbf{P}_1$ mixed finite
element pair on $[a, b]$, bridging `FiniteElement.p1Step`, `FiniteElement.p1Node`, and
`FiniteElement.p1HatFun` with piecewise constant cell functions, $L^2$ orthogonal projection
$\pi : \mathcal{V}_h^i \to \mathcal{Q}_h^i$, exact derivative and mass matrix inner products,
the mixed Galerkin rollout system, and the discrete Hodge Laplacian
$\mathbf{L} = \delta \mathbf{M}_{\mathcal{V}}^{-1} \delta^\top$.

## Main declarations

* `Papers.arxiv_2604_21101.massVMatrix`, `massQMatrix`, `incidenceMatrix`, `derivMatrix`,
  `lowerCumSum`, `hodgeLaplacian`, `massQMatrix_mul_derivMatrix`,
  `incidenceMatrix_mul_lowerCumSum`, `massVMatrix_isSymm`, `massVMatrix_quad_eq`,
  `massVMatrix_posDef`, `massVMatrix_quad_le`, `massVMatrix_inv_quad_ge`,
  `incidenceMatrix_transpose_mulVec_eq_zero`, `hodgeLaplacian_posDef`,
  `hodgeLaplacian_schur_solve`, `discrete_poincare_1d`, `discrete_poincare_ineq`,
  `discrete_inf_sup_1d`, `abel_summation_p0_p1`:
  1D Whitney de Rham matrices, Hodge Laplacian, and Poincaré / inf-sup / summation-by-parts
  identities recalled from `FiniteElement.WhitneyDeRham`.
* `Papers.arxiv_2604_21101.UniformGrid`, `UniformGrid.evalP0`, `UniformGrid.evalP1`,
  `UniformGrid.evalP1Deriv`, `UniformGrid.l2ProjToP0`:
  uniform grid, $dg\mathbf{P}_0$ and $\mathbf{P}_1$ spaces, exact derivative, and $L^2$ projection.
* `Papers.arxiv_2604_21101.strong_deriv_inner`, `weak_deriv_inner`, `massQ_inner`,
  `massV_inner_cell`, `massV_inner`:
  variational $L^2$ inner-product representations of derivatives and mass matrices.
* `Papers.arxiv_2604_21101.eFirst`, `eLast`, `IsMixedGalerkinStep`,
  `IsMixedGalerkinStep.cell_jump_eq`, `mixedGalerkin_iff_matrix`:
  variational mixed Galerkin system (Eq. (2)) and its matrix equivalence (Eq. (7)).

## Source notes

* `main_ncs.tex` (`arXiv:2604.21101v1`):
  Section 4 (Eq. (2)), Appendix A, and Appendix B (Eq. (7)). Note: in Theorem 5, $\mathbf{L}$ is
  printed as $\delta^\top \mathbf{M}_{\mathcal{V}}^{-1} \delta$ instead of
  $\delta \mathbf{M}_{\mathcal{V}}^{-1} \delta^\top$.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_21101

open MeasureTheory Matrix Finset Set
open scoped BigOperators

private lemma sum_eq_add_of_pair {ι : Type*} [Fintype ι] (a b : ι) (hab : a ≠ b)
    (f : ι → ℝ) (h0 : ∀ x, x ≠ a → x ≠ b → f x = 0) :
    ∑ x : ι, f x = f a + f b := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset ι)) (fun x _ hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact h0 x hx.1 hx.2), Finset.sum_pair hab]

/-! ### Whitney De Rham Matrices and Discrete Hodge Theory (Theorem 5) -/

export FiniteElement.WhitneyDeRham (
  massVMatrix massQMatrix incidenceMatrix derivMatrix lowerCumSum abel_summation_p0_p1
)

/-- Discrete Hodge Laplacian `L = delta * M_V⁻¹ * delta^T ∈ ℝ^{M × M}` (Theorem 5). -/
abbrev hodgeLaplacian := FiniteElement.WhitneyDeRham.hodgeLaplacian

theorem massQMatrix_mul_derivMatrix (M : ℕ) {h : ℝ} (hh : h ≠ 0) :
    massQMatrix M h * derivMatrix M h = incidenceMatrix M :=
  FiniteElement.WhitneyDeRham.massQMatrix_mul_derivMatrix M hh

theorem incidenceMatrix_mul_lowerCumSum (M : ℕ) :
    incidenceMatrix M * lowerCumSum M = 1 :=
  FiniteElement.WhitneyDeRham.incidenceMatrix_mul_lowerCumSum M

theorem massVMatrix_isSymm (M : ℕ) (h : ℝ) : (massVMatrix M h).IsSymm :=
  FiniteElement.WhitneyDeRham.massVMatrix_isSymm M h

theorem massVMatrix_quad_eq (M : ℕ) (h : ℝ) (v : Fin (M + 1) → ℝ) :
    dotProduct v (massVMatrix M h *ᵥ v) =
      (h / 6) * ∑ k : Fin M, (v k.castSucc ^ 2 + v k.succ ^ 2 + (v k.castSucc + v k.succ) ^ 2) :=
  FiniteElement.WhitneyDeRham.massVMatrix_quad_eq M h v

theorem massVMatrix_posDef {M : ℕ} (hM : 0 < M) {h : ℝ} (hh : 0 < h) :
    (massVMatrix M h).PosDef :=
  FiniteElement.WhitneyDeRham.massVMatrix_posDef hM hh

theorem massVMatrix_quad_le (M : ℕ) {h : ℝ} (hh : 0 ≤ h) (v : Fin (M + 1) → ℝ) :
    dotProduct v (massVMatrix M h *ᵥ v) ≤ h * ∑ j : Fin (M + 1), v j ^ 2 :=
  FiniteElement.WhitneyDeRham.massVMatrix_quad_le M hh v

theorem massVMatrix_inv_quad_ge {M : ℕ} (hM : 0 < M) {h : ℝ} (hh : 0 < h)
    (w : Fin (M + 1) → ℝ) :
    h⁻¹ * ∑ j : Fin (M + 1), w j ^ 2 ≤ dotProduct w ((massVMatrix M h)⁻¹ *ᵥ w) :=
  FiniteElement.WhitneyDeRham.massVMatrix_inv_quad_ge hM hh w

theorem incidenceMatrix_transpose_mulVec_eq_zero {M : ℕ} {u : Fin M → ℝ}
    (hu : (incidenceMatrix M)ᵀ *ᵥ u = 0) : u = 0 :=
  FiniteElement.WhitneyDeRham.incidenceMatrix_transpose_mulVec_eq_zero hu

theorem hodgeLaplacian_posDef {M : ℕ} (hM : 0 < M) {h : ℝ} (hh : 0 < h) :
    (hodgeLaplacian M h).PosDef :=
  FiniteElement.WhitneyDeRham.hodgeLaplacian_posDef hM hh

theorem hodgeLaplacian_schur_solve {M : ℕ} (hM : 0 < M) {h : ℝ} (hh : 0 < h)
    (jHat : Fin (M + 1) → ℝ) (uHat fHat : Fin M → ℝ) (b : Fin (M + 1) → ℝ)
    (heq1 : massVMatrix M h *ᵥ jHat + (incidenceMatrix M)ᵀ *ᵥ uHat = b)
    (heq2 : incidenceMatrix M *ᵥ jHat = massQMatrix M h *ᵥ fHat) :
    hodgeLaplacian M h *ᵥ uHat =
      incidenceMatrix M *ᵥ ((massVMatrix M h)⁻¹ *ᵥ b) - massQMatrix M h *ᵥ fHat :=
  FiniteElement.WhitneyDeRham.hodgeLaplacian_schur_solve hM hh jHat uHat fHat b heq1 heq2

theorem discrete_poincare_1d (M : ℕ) (u : Fin M → ℝ) :
    ∑ k : Fin M, u k ^ 2 ≤
      ((M : ℝ) * ((M : ℝ) + 1) / 2) * ∑ r : Fin (M + 1), ((incidenceMatrix M)ᵀ *ᵥ u) r ^ 2 :=
  FiniteElement.WhitneyDeRham.discrete_poincare_1d M u

theorem discrete_poincare_ineq {M : ℕ} (hM : 0 < M) {h : ℝ} (hh : 0 < h) (u : Fin M → ℝ) :
    dotProduct u (massQMatrix M h *ᵥ u) ≤
      (((M : ℝ) + 1) / (2 * (M : ℝ)) * ((M : ℝ) * h) ^ 2) *
        dotProduct u (hodgeLaplacian M h *ᵥ u) :=
  FiniteElement.WhitneyDeRham.discrete_poincare_ineq hM hh u

theorem discrete_inf_sup_1d (M : ℕ) (h : ℝ) (q : Fin M → ℝ) :
    let v : Fin (M + 1) → ℝ := lowerCumSum M *ᵥ (h • q)
    v 0 = 0 ∧ incidenceMatrix M *ᵥ v = h • q ∧
    dotProduct q (incidenceMatrix M *ᵥ v) = dotProduct q (massQMatrix M h *ᵥ q) ∧
    ∑ r : Fin (M + 1), v r ^ 2 ≤
      ((M : ℝ) * ((M : ℝ) + 1) / 2) * h ^ 2 * ∑ k : Fin M, q k ^ 2 :=
  FiniteElement.WhitneyDeRham.discrete_inf_sup_1d M h q

/-! ### Uniform Rollout Grid and `dgP_0` / `P_1` Spaces -/

/-- Uniform subdivision of a time rollout interval `[a, b]` into `M ≥ 1` subintervals. -/
structure UniformGrid where
  /-- Left endpoint `t_i`. -/ a : ℝ
  /-- Right endpoint `t_{i+1}`. -/ b : ℝ
  /-- Strict positivity of `b - a`. -/ hab : a < b
  /-- Number of subintervals `M`. -/ M : ℕ
  /-- Positivity of `M`. -/ hM : 0 < M

namespace UniformGrid

/-- Mesh step size `h = (b - a) / M`. -/
@[expose] def step (g : UniformGrid) : ℝ := FiniteElement.p1Step g.a g.b g.M

/-- Strict positivity of `g.step`. -/
theorem step_pos (g : UniformGrid) : 0 < g.step := FiniteElement.p1Step_pos g.hab g.hM

/-- Exact total interval length identity `(g.M : ℝ) * g.step = g.b - g.a`. -/
@[simp]
theorem step_mul_M (g : UniformGrid) : (g.M : ℝ) * g.step = g.b - g.a := by
  simp only [step, FiniteElement.p1Step_def]
  have hM : (g.M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr g.hM.ne'
  field_simp [hM]

/-- Mesh-size `h`-independent discrete Poincaré inequality on `UniformGrid`:
`u^T M_Q u ≤ (g.b - g.a)^2 * u^T L u`. -/
theorem discrete_poincare_ineq (g : UniformGrid) (u : Fin g.M → ℝ) :
    dotProduct u (massQMatrix g.M g.step *ᵥ u) ≤
      (g.b - g.a) ^ 2 * dotProduct u (hodgeLaplacian g.M g.step *ᵥ u) := by
  have hpoinc := Papers.arxiv_2604_21101.discrete_poincare_ineq g.hM g.step_pos u
  have hM1 : (1 : ℝ) ≤ (g.M : ℝ) := Nat.one_le_cast.mpr g.hM
  have hfrac : ((g.M : ℝ) + 1) / (2 * (g.M : ℝ)) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hL_nn : 0 ≤ dotProduct u (hodgeLaplacian g.M g.step *ᵥ u) := by
    simpa using (hodgeLaplacian_posDef g.hM g.step_pos).posSemidef.dotProduct_mulVec_nonneg u
  have hcoef : ((g.M : ℝ) + 1) / (2 * (g.M : ℝ)) * ((g.M : ℝ) * g.step) ^ 2 ≤
      (g.b - g.a) ^ 2 := by
    rw [g.step_mul_M]
    exact mul_le_of_le_one_left (sq_nonneg _) hfrac
  exact hpoinc.trans (mul_le_mul_of_nonneg_right hcoef hL_nn)

/-- The `k`-th grid node `t_{i,k} = a + k * h` for `k : Fin (g.M + 1)`. -/
def node (g : UniformGrid) (k : Fin (g.M + 1)) : ℝ :=
  (FiniteElement.p1Node g.a g.b g.hab g.M g.hM k : ℝ)

theorem node_def (g : UniformGrid) (k : Fin (g.M + 1)) :
    g.node k = (FiniteElement.p1Node g.a g.b g.hab g.M g.hM k : ℝ) := by
  unfold node; rfl

@[simp]
theorem node_zero (g : UniformGrid) : g.node 0 = g.a :=
  FiniteElement.coe_p1Node_zero g.a g.b g.hab g.M g.hM

@[simp]
theorem node_last (g : UniformGrid) : g.node (Fin.last g.M) = g.b :=
  FiniteElement.coe_p1Node_last g.a g.b g.hab g.M g.hM

/-- Consecutive grid nodes differ by `g.step`. -/
theorem node_succ_sub_castSucc (g : UniformGrid) (k : Fin g.M) :
    g.node k.succ - g.node k.castSucc = g.step :=
  FiniteElement.coe_p1Node_succ_sub_castSucc g.a g.b g.hab g.M g.hM k

/-- Every grid node lies in `Set.Icc g.a g.b`. -/
theorem node_mem_Icc (g : UniformGrid) (k : Fin (g.M + 1)) : g.node k ∈ Icc g.a g.b :=
  FiniteElement.p1Node_mem_Icc g.hab g.hM k

/-- Strict monotonicity of grid nodes. -/
theorem strictMono_node (g : UniformGrid) : StrictMono g.node :=
  FiniteElement.strictMono_p1Node g.a g.b g.hab g.M g.hM

/-- Piecewise constant `dgP_0` function on `(g.a, g.b]` with modal coefficients `uHat`. -/
def evalP0 (g : UniformGrid) (uHat : Fin g.M → ℝ) (t : ℝ) : ℝ :=
  ∑ k : Fin g.M, uHat k * (Ioc (g.node k.castSucc) (g.node k.succ)).indicator 1 t

/-- On each half-open cell `(t_{i,k}, t_{i,k+1}]`, `evalP0 g uHat` equals `uHat k`. -/
theorem evalP0_eq_of_mem_Ioc (g : UniformGrid) (uHat : Fin g.M → ℝ) (k : Fin g.M) {t : ℝ}
    (ht : t ∈ Ioc (g.node k.castSucc) (g.node k.succ)) :
    g.evalP0 uHat t = uHat k := by
  unfold evalP0
  rw [Finset.sum_eq_single k]
  · simp [ht]
  · intro j _ hjk
    have hnot : t ∉ Ioc (g.node j.castSucc) (g.node j.succ) := by
      rcases lt_trichotomy (j : ℕ) (k : ℕ) with hlt | heq | hgt
      · have hdisj : Disjoint (Ioc (g.node j.castSucc) (g.node j.succ))
            (Ioc (g.node k.castSucc) (g.node k.succ)) :=
          Set.Ioc_disjoint_Ioc_of_le (g.strictMono_node.monotone (Fin.le_def.mpr (by simp; omega)))
        exact Set.disjoint_right.mp hdisj ht
      · exact absurd (Fin.ext heq) hjk
      · have hdisj : Disjoint (Ioc (g.node k.castSucc) (g.node k.succ))
            (Ioc (g.node j.castSucc) (g.node j.succ)) :=
          Set.Ioc_disjoint_Ioc_of_le (g.strictMono_node.monotone (Fin.le_def.mpr (by simp; omega)))
        exact Set.disjoint_left.mp hdisj ht
    simp [hnot]
  · intro hmem; exact absurd (Finset.mem_univ k) hmem

/-- Integral of `(evalP0 g uHat) * f` over cell `[t_{i,k}, t_{i,k+1}]`. -/
theorem intervalIntegral_evalP0_mul_cell (g : UniformGrid) (uHat : Fin g.M → ℝ) (f : ℝ → ℝ)
    (k : Fin g.M) :
    ∫ t in g.node k.castSucc..g.node k.succ, g.evalP0 uHat t * f t =
      uHat k * ∫ t in g.node k.castSucc..g.node k.succ, f t := by
  have hle : g.node k.castSucc ≤ g.node k.succ :=
    g.strictMono_node.monotone (Fin.castSucc_le_succ k)
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  rw [g.evalP0_eq_of_mem_Ioc uHat k ht]

/-- Splitting an interval integral over `[g.a, g.b]` into the sum over the `M` cells. -/
theorem intervalIntegral_eq_sum_cells (g : UniformGrid) (f : ℝ → ℝ)
    (hf : ∀ k : Fin g.M, IntervalIntegrable f volume (g.node k.castSucc) (g.node k.succ)) :
    ∫ t in g.a..g.b, f t =
      ∑ k : Fin g.M, ∫ t in g.node k.castSucc..g.node k.succ, f t := by
  have hnode : ∀ (k : ℕ) (hk : k < g.M + 1), g.node ⟨k, hk⟩ = g.a + (k : ℝ) * g.step := by
    intro k hk; simp only [node, FiniteElement.coe_p1Node, step, FiniteElement.p1Step_def]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (f := f) (a := fun k : ℕ ↦ g.a + (k : ℝ) * g.step) (n := g.M) fun k hk ↦ by
      have hk' := hf ⟨k, hk⟩
      rwa [← hnode k (by omega), ← hnode (k + 1) (by omega)]
  have h0 : g.a + (0 : ℕ) * g.step = g.a := by simp
  have hM : g.a + (g.M : ℕ) * g.step = g.b := by
    rw [← hnode g.M (Nat.lt_succ_self g.M)]; exact g.node_last
  rw [h0, hM] at hsum
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← hnode k (by omega), ← hnode (k + 1) (by omega)]; rfl

/-- Continuous nodal `P_1` hat basis function `ψ_j^1` extended to `ℝ`. -/
def hatFun (g : UniformGrid) (j : Fin (g.M + 1)) (t : ℝ) : ℝ :=
  max 0 (1 - |t - g.node j| / g.step)

/-- Agreement of `g.hatFun` on `Set.Icc g.a g.b` with `FiniteElement.p1HatFun`. -/
theorem hatFun_eq_p1HatFun (g : UniformGrid) (j : Fin (g.M + 1)) (t : Icc g.a g.b) :
    g.hatFun j t = FiniteElement.p1HatFun g.a g.b g.hab g.M g.hM j t := by
  unfold hatFun node step; rfl

/-- Continuous piecewise linear `P_1` function on `ℝ` with nodal coefficients `jHat`. -/
def evalP1 (g : UniformGrid) (jHat : Fin (g.M + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin (g.M + 1), jHat j * g.hatFun j t

/-- Continuity of `evalP1 g jHat` on `ℝ`. -/
theorem continuous_evalP1 (g : UniformGrid) (jHat : Fin (g.M + 1) → ℝ) :
    Continuous (g.evalP1 jHat) := by
  unfold evalP1 hatFun; fun_prop

/-- On cell `Icc (g.node k.castSucc) (g.node k.succ)`, `evalP1 g jHat` is the affine
interpolant `jHat k.castSucc +
  ((jHat k.succ - jHat k.castSucc) / g.step) * (t - g.node k.castSucc)`. -/
theorem evalP1_eq_affine_on_cell (g : UniformGrid) (jHat : Fin (g.M + 1) → ℝ) (k : Fin g.M)
    {t : ℝ} (ht : t ∈ Icc (g.node k.castSucc) (g.node k.succ)) :
    g.evalP1 jHat t =
      jHat k.castSucc +
        ((jHat k.succ - jHat k.castSucc) / g.step) * (t - g.node k.castSucc) := by
  have hstep := g.node_succ_sub_castSucc k
  have hpos := g.step_pos
  unfold evalP1
  rw [← Finset.sum_subset (Finset.subset_univ ({k.castSucc, k.succ} : Finset (Fin (g.M + 1))))]
  · rw [Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]
    have h0 : g.hatFun k.castSucc t = 1 - (t - g.node k.castSucc) / g.step := by
      unfold hatFun
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      exact max_eq_right (sub_nonneg.mpr ((div_le_one hpos).mpr (by linarith [ht.2])))
    have h1 : g.hatFun k.succ t = (t - g.node k.castSucc) / g.step := by
      unfold hatFun
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub,
        max_eq_right (sub_nonneg.mpr ((div_le_one hpos).mpr (by linarith [ht.1])))]
      field_simp [hpos.ne']; linarith
    rw [h0, h1]; field_simp [hpos.ne']; ring
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hj1 : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hj.1 (Fin.ext h)
    have hj2 : (j : ℕ) ≠ (k : ℕ) + 1 := fun h ↦ hj.2 (Fin.ext h)
    have hge : g.step ≤ |t - g.node j| := by
      rcases lt_or_gt_of_ne hj1 with hlt | hgt
      · let jM : Fin g.M := ⟨(j : ℕ), by omega⟩
        have hmono : g.node jM.succ ≤ g.node k.castSucc :=
          g.strictMono_node.monotone (Fin.le_def.mpr (by simp [jM]; omega))
        have hstepj : g.node jM.succ - g.node j = g.step := g.node_succ_sub_castSucc jM
        rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]
      · let jM : Fin g.M := ⟨(j : ℕ) - 1, by omega⟩
        have hmono : g.node k.succ ≤ g.node jM.castSucc :=
          g.strictMono_node.monotone (Fin.le_def.mpr (by simp [jM]; omega))
        have hstepj : g.node j - g.node jM.castSucc = g.step := by
          have hj_eq : jM.succ = j := Fin.ext (by simp [jM]; omega)
          rw [← hj_eq]; exact g.node_succ_sub_castSucc jM
        rw [abs_of_nonpos (by linarith [ht.2]), neg_sub]; linarith [ht.2]
    have hmax : max (0 : ℝ) (1 - |t - g.node j| / g.step) = 0 :=
      max_eq_left (sub_nonpos.mpr ((one_le_div hpos).mpr hge))
    simp [hatFun, hmax]

/-- Nodal exactness `(evalP1 g jHat) (g.node k) = jHat k`. -/
theorem evalP1_node (g : UniformGrid) (jHat : Fin (g.M + 1) → ℝ) (k : Fin (g.M + 1)) :
    g.evalP1 jHat (g.node k) = jHat k := by
  by_cases hk : (k : ℕ) < g.M
  · let m : Fin g.M := ⟨k, hk⟩
    have hm : g.node m.castSucc ∈ Icc (g.node m.castSucc) (g.node m.succ) :=
      ⟨le_rfl, g.strictMono_node.monotone (Fin.castSucc_le_succ m)⟩
    rw [show k = m.castSucc from Fin.ext rfl, g.evalP1_eq_affine_on_cell jHat m hm]; simp
  · let m : Fin g.M := ⟨g.M - 1, Nat.sub_lt g.hM zero_lt_one⟩
    have hm : g.node m.succ ∈ Icc (g.node m.castSucc) (g.node m.succ) :=
      ⟨g.strictMono_node.monotone (Fin.castSucc_le_succ m), le_rfl⟩
    have hk_eq : m.succ = k := Fin.ext (by
      have h1 : g.M - 1 + 1 = g.M := Nat.sub_add_cancel g.hM
      have h2 : (k : ℕ) = g.M := Nat.le_antisymm (Nat.le_of_lt_succ k.isLt) (Nat.not_lt.mp hk)
      simp [m, h1, h2])
    rw [← hk_eq, g.evalP1_eq_affine_on_cell jHat m hm, g.node_succ_sub_castSucc m]
    field_simp [g.step_pos.ne']; ring

/-- Piecewise constant derivative `J' ∈ dgP_0` of `evalP1 g jHat`. -/
def evalP1Deriv (g : UniformGrid) (jHat : Fin (g.M + 1) → ℝ) : ℝ → ℝ :=
  g.evalP0 (fun k ↦ (jHat k.succ - jHat k.castSucc) / g.step)

theorem evalP1Deriv_def (g : UniformGrid) (jHat : Fin (g.M + 1) → ℝ) :
    g.evalP1Deriv jHat = g.evalP0 (fun k ↦ (jHat k.succ - jHat k.castSucc) / g.step) := by
  unfold evalP1Deriv; rfl

/-- `L^2` orthogonal projection `π : V_h^i → Q_h^i` mapping nodal `P_1` coefficients to cell
averages `(J_k + J_{k+1}) / 2`. -/
def l2ProjToP0 (g : UniformGrid) (jHat : Fin (g.M + 1) → ℝ) : Fin g.M → ℝ :=
  fun k ↦ (jHat k.castSucc + jHat k.succ) / 2

@[simp]
theorem l2ProjToP0_apply (g : UniformGrid) (jHat : Fin (g.M + 1) → ℝ) (k : Fin g.M) :
    g.l2ProjToP0 jHat k = (jHat k.castSucc + jHat k.succ) / 2 := by
  unfold l2ProjToP0; rfl

private lemma hasDerivAt_quad_cubic (c₀ c₁ c₂ t₀ t : ℝ) :
    HasDerivAt
      (fun s ↦ c₀ * s + c₁ * ((s - t₀) ^ 2 / 2) + c₂ * ((s - t₀) ^ 3 / 3))
      (c₀ + c₁ * (t - t₀) + c₂ * (t - t₀) ^ 2) t := by
  rw [hasDerivAt_iff_tendsto]
  have hid : ∀ x' : ℝ,
      ‖x' - t‖⁻¹ *
        ‖(c₀ * x' + c₁ * ((x' - t₀) ^ 2 / 2) + c₂ * ((x' - t₀) ^ 3 / 3)) -
          (c₀ * t + c₁ * ((t - t₀) ^ 2 / 2) + c₂ * ((t - t₀) ^ 3 / 3)) -
          (x' - t) • (c₀ + c₁ * (t - t₀) + c₂ * (t - t₀) ^ 2)‖ =
      |x' - t| * |c₁ / 2 + c₂ * (t - t₀) + c₂ * (x' - t) / 3| := by
    intro x'
    have hpoly :
        (c₀ * x' + c₁ * ((x' - t₀) ^ 2 / 2) + c₂ * ((x' - t₀) ^ 3 / 3)) -
          (c₀ * t + c₁ * ((t - t₀) ^ 2 / 2) + c₂ * ((t - t₀) ^ 3 / 3)) -
          (x' - t) • (c₀ + c₁ * (t - t₀) + c₂ * (t - t₀) ^ 2) =
        (x' - t) ^ 2 * (c₁ / 2 + c₂ * (t - t₀) + c₂ * (x' - t) / 3) := by
      simp only [smul_eq_mul]; ring
    rw [hpoly, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow]
    by_cases hxt : x' - t = 0
    · simp [hxt]
    · have habs : |x' - t| ≠ 0 := abs_ne_zero.mpr hxt
      field_simp [habs]
  simp_rw [hid]
  have hcont : Continuous (fun x' : ℝ ↦
      |x' - t| * |c₁ / 2 + c₂ * (t - t₀) + c₂ * (x' - t) / 3|) := by fun_prop
  simpa using (hcont.continuousAt (x := t)).tendsto

private lemma intervalIntegrable_evalP0_mul_evalP0_cell (g : UniformGrid)
    (uHat qHat : Fin g.M → ℝ) (k : Fin g.M) :
    IntervalIntegrable (fun t ↦ g.evalP0 uHat t * g.evalP0 qHat t) volume
      (g.node k.castSucc) (g.node k.succ) := by
  have hle : g.node k.castSucc ≤ g.node k.succ :=
    g.strictMono_node.monotone (Fin.castSucc_le_succ k)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
  refine (integrableOn_const (C := uHat k * qHat k) (hs := measure_Ioc_lt_top.ne)).congr_fun
    (fun t ht ↦ ?_) measurableSet_Ioc
  rw [g.evalP0_eq_of_mem_Ioc uHat k ht, g.evalP0_eq_of_mem_Ioc qHat k ht]

/-- Cell `L^2` inner product of two piecewise constant `dgP_0` functions. -/
theorem intervalIntegral_evalP0_mul_evalP0_cell (g : UniformGrid)
    (uHat qHat : Fin g.M → ℝ) (k : Fin g.M) :
    ∫ t in g.node k.castSucc..g.node k.succ, g.evalP0 uHat t * g.evalP0 qHat t =
      g.step * (uHat k * qHat k) := by
  have hle : g.node k.castSucc ≤ g.node k.succ :=
    g.strictMono_node.monotone (Fin.castSucc_le_succ k)
  rw [g.intervalIntegral_evalP0_mul_cell uHat (g.evalP0 qHat) k,
    intervalIntegral.integral_of_le hle]
  have hcongr : ∫ t in Ioc (g.node k.castSucc) (g.node k.succ), g.evalP0 qHat t =
      ∫ _t in Ioc (g.node k.castSucc) (g.node k.succ), qHat k :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
      g.evalP0_eq_of_mem_Ioc qHat k ht
  rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hle), g.node_succ_sub_castSucc k]
  ring

end UniformGrid

/-! ### Variational Inner Products and Matrix Identities (Theorem 5) -/

/-- Cell `P_1` mass matrix inner product over `[t_{i,k}, t_{i,k+1}]`. -/
theorem massV_inner_cell (g : UniformGrid) (jHat vHat : Fin (g.M + 1) → ℝ) (k : Fin g.M) :
    ∫ t in g.node k.castSucc..g.node k.succ, g.evalP1 jHat t * g.evalP1 vHat t =
      (g.step / 3) * (jHat k.castSucc * vHat k.castSucc) +
        (g.step / 6) * (jHat k.castSucc * vHat k.succ) +
        (g.step / 6) * (jHat k.succ * vHat k.castSucc) +
        (g.step / 3) * (jHat k.succ * vHat k.succ) := by
  have hstep := g.node_succ_sub_castSucc k
  have hpos := g.step_pos
  have hle : g.node k.castSucc ≤ g.node k.succ := by linarith
  let t₀ := g.node k.castSucc
  have hk1 : g.node k.succ = t₀ + g.step := by linarith
  let a₀ := jHat k.castSucc
  let a₁ := (jHat k.succ - jHat k.castSucc) / g.step
  let b₀ := vHat k.castSucc
  let b₁ := (vHat k.succ - vHat k.castSucc) / g.step
  let c₀ := a₀ * b₀
  let c₁ := a₀ * b₁ + a₁ * b₀
  let c₂ := a₁ * b₁
  have hcongr : ∫ t in g.node k.castSucc..g.node k.succ, g.evalP1 jHat t * g.evalP1 vHat t =
      ∫ t in g.node k.castSucc..g.node k.succ,
        (c₀ + c₁ * (t - t₀) + c₂ * (t - t₀) ^ 2) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hle] at ht
    rw [g.evalP1_eq_affine_on_cell jHat k ht, g.evalP1_eq_affine_on_cell vHat k ht]
    change (a₀ + a₁ * (t - t₀)) * (b₀ + b₁ * (t - t₀)) =
      c₀ + c₁ * (t - t₀) + c₂ * (t - t₀) ^ 2
    simp only [c₀, c₁, c₂]; ring
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ UniformGrid.hasDerivAt_quad_cubic c₀ c₁ c₂ t₀ t)
    (Continuous.intervalIntegrable (by fun_prop) _ _), hk1]
  change (c₀ * (t₀ + g.step) + c₁ * ((t₀ + g.step - t₀) ^ 2 / 2) +
      c₂ * ((t₀ + g.step - t₀) ^ 3 / 3)) -
    (c₀ * t₀ + c₁ * ((t₀ - t₀) ^ 2 / 2) + c₂ * ((t₀ - t₀) ^ 3 / 3)) = _
  simp only [c₀, c₁, c₂, a₀, a₁, b₀, b₁]
  field_simp [hpos.ne']; ring

/-- Global `P_1` mass matrix inner product `(J, v)_{Ω_i} = v^T M_V J` (Theorem 5). -/
theorem massV_inner (g : UniformGrid) (jHat vHat : Fin (g.M + 1) → ℝ) :
    ∫ t in g.a..g.b, g.evalP1 jHat t * g.evalP1 vHat t =
      dotProduct vHat (massVMatrix g.M g.step *ᵥ jHat) := by
  have hint : ∀ k : Fin g.M,
      IntervalIntegrable (fun t ↦ g.evalP1 jHat t * g.evalP1 vHat t) volume
        (g.node k.castSucc) (g.node k.succ) := fun k ↦
    ((g.continuous_evalP1 jHat).mul (g.continuous_evalP1 vHat)).intervalIntegrable _ _
  rw [g.intervalIntegral_eq_sum_cells _ hint,
    FiniteElement.WhitneyDeRham.massVMatrix_bilinear_eq g.M g.step vHat jHat]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [massV_inner_cell g jHat vHat k]; ring

namespace UniformGrid

/-- Cell integral of `evalP1 g jHat` over `[t_{i,k}, t_{i,k+1}]`. -/
theorem intervalIntegral_evalP1_cell (g : UniformGrid) (jHat : Fin (g.M + 1) → ℝ) (k : Fin g.M) :
    ∫ t in g.node k.castSucc..g.node k.succ, g.evalP1 jHat t =
      g.step * ((jHat k.castSucc + jHat k.succ) / 2) := by
  have hle : g.node k.castSucc ≤ g.node k.succ :=
    g.strictMono_node.monotone (Fin.castSucc_le_succ k)
  have hcongr : ∫ t in g.node k.castSucc..g.node k.succ, g.evalP1 jHat t =
      ∫ t in g.node k.castSucc..g.node k.succ, g.evalP1 jHat t * g.evalP1 (fun _ ↦ 1) t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hle] at ht
    rw [g.evalP1_eq_affine_on_cell (fun _ ↦ 1) k ht]; ring
  rw [hcongr, massV_inner_cell g jHat (fun _ ↦ 1) k]; ring

/-- `L^2` orthogonality of `l2ProjToP0` onto `dgP_0`. -/
theorem l2ProjToP0_orthog (g : UniformGrid) (jHat : Fin (g.M + 1) → ℝ) (qHat : Fin g.M → ℝ) :
    ∫ t in g.a..g.b, g.evalP1 jHat t * g.evalP0 qHat t =
      ∫ t in g.a..g.b, g.evalP0 (g.l2ProjToP0 jHat) t * g.evalP0 qHat t := by
  have hint1 : ∀ k : Fin g.M,
      IntervalIntegrable (fun t ↦ g.evalP1 jHat t * g.evalP0 qHat t) volume
        (g.node k.castSucc) (g.node k.succ) := fun k ↦ by
    have hle : g.node k.castSucc ≤ g.node k.succ :=
      g.strictMono_node.monotone (Fin.castSucc_le_succ k)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    refine IntegrableOn.congr_fun
      (((Continuous.integrableOn_Icc (g.continuous_evalP1 jHat)).mono_set
        Ioc_subset_Icc_self).const_mul (qHat k)) (fun t ht ↦ ?_) measurableSet_Ioc
    rw [mul_comm, g.evalP0_eq_of_mem_Ioc qHat k ht]
  rw [g.intervalIntegral_eq_sum_cells _ hint1,
    g.intervalIntegral_eq_sum_cells _ (g.intervalIntegrable_evalP0_mul_evalP0_cell _ qHat)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcomm : ∫ t in g.node k.castSucc..g.node k.succ, g.evalP1 jHat t * g.evalP0 qHat t =
      ∫ t in g.node k.castSucc..g.node k.succ, g.evalP0 qHat t * g.evalP1 jHat t :=
    intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
  rw [hcomm, g.intervalIntegral_evalP0_mul_cell qHat (g.evalP1 jHat) k,
    g.intervalIntegral_evalP1_cell jHat k,
    g.intervalIntegral_evalP0_mul_evalP0_cell (g.l2ProjToP0 jHat) qHat k]
  simp only [l2ProjToP0]; ring

/-- Cell kinetic energy increment identity:
`∫_{t_{i,k}}^{t_{i,k+1}} J'(t) J(t) dt = (J_{k+1}^2 - J_k^2) / 2`. -/
theorem intervalIntegral_evalP1Deriv_mul_evalP1_cell (g : UniformGrid)
    (jHat : Fin (g.M + 1) → ℝ) (k : Fin g.M) :
    ∫ t in g.node k.castSucc..g.node k.succ, g.evalP1Deriv jHat t * g.evalP1 jHat t =
      (jHat k.succ ^ 2 - jHat k.castSucc ^ 2) / 2 := by
  unfold evalP1Deriv
  rw [g.intervalIntegral_evalP0_mul_cell _ (g.evalP1 jHat) k,
    g.intervalIntegral_evalP1_cell jHat k]
  field_simp [g.step_pos.ne']; ring

end UniformGrid

private lemma incidenceMatrix_mulVec_apply {M : ℕ} (v : Fin (M + 1) → ℝ) (k : Fin M) :
    (incidenceMatrix M *ᵥ v) k = v k.succ - v k.castSucc := by
  simp only [mulVec, dotProduct, FiniteElement.WhitneyDeRham.incidenceMatrix_apply]
  rw [sum_eq_add_of_pair k.succ k.castSucc (by simp [Fin.ext_iff])]
  · simp; ring
  · intro j hj1 hj2
    have h1 : (j : ℕ) ≠ (k : ℕ) + 1 := fun h ↦ hj1 (Fin.ext h)
    have h2 : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hj2 (Fin.ext h)
    simp [h1, h2]

/-- Strong time derivative identity `(J', q)_{Ω_i} = q^T delta J` (Theorem 5). -/
theorem strong_deriv_inner (g : UniformGrid) (jHat : Fin (g.M + 1) → ℝ) (qHat : Fin g.M → ℝ) :
    ∫ t in g.a..g.b, g.evalP1Deriv jHat t * g.evalP0 qHat t =
      dotProduct qHat (incidenceMatrix g.M *ᵥ jHat) := by
  unfold UniformGrid.evalP1Deriv
  rw [g.intervalIntegral_eq_sum_cells _ (g.intervalIntegrable_evalP0_mul_evalP0_cell _ qHat)]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [g.intervalIntegral_evalP0_mul_evalP0_cell _ qHat k, incidenceMatrix_mulVec_apply]
  field_simp [g.step_pos.ne']

/-- Weak time derivative identity `(u, v')_{Ω_i} = v^T delta^T u` (Theorem 5). -/
theorem weak_deriv_inner (g : UniformGrid) (uHat : Fin g.M → ℝ) (vHat : Fin (g.M + 1) → ℝ) :
    ∫ t in g.a..g.b, g.evalP0 uHat t * g.evalP1Deriv vHat t =
      dotProduct vHat ((incidenceMatrix g.M)ᵀ *ᵥ uHat) := by
  have hcomm : ∫ t in g.a..g.b, g.evalP0 uHat t * g.evalP1Deriv vHat t =
      ∫ t in g.a..g.b, g.evalP1Deriv vHat t * g.evalP0 uHat t :=
    intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
  rw [hcomm, strong_deriv_inner g vHat uHat, dotProduct_comm, dotProduct_mulVec,
    ← vecMul_transpose, dotProduct_comm]

/-- Piecewise constant `dgP_0` mass matrix inner product `(u, q)_{Ω_i} = q^T M_Q u`
(Theorem 5). -/
theorem massQ_inner (g : UniformGrid) (uHat qHat : Fin g.M → ℝ) :
    ∫ t in g.a..g.b, g.evalP0 uHat t * g.evalP0 qHat t =
      dotProduct qHat (massQMatrix g.M g.step *ᵥ uHat) := by
  rw [g.intervalIntegral_eq_sum_cells _ (g.intervalIntegrable_evalP0_mul_evalP0_cell uHat qHat)]
  simp only [dotProduct, mulVec, FiniteElement.WhitneyDeRham.massQMatrix_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [g.intervalIntegral_evalP0_mul_evalP0_cell uHat qHat k, Finset.sum_eq_single k]
  · simp; ring
  · intro j _ hjk; simp [Ne.symm hjk]
  · intro hmem; exact absurd (Finset.mem_univ k) hmem

/-! ### Variational Mixed Galerkin Rollout System (Eq. (2)) -/

/-- Left endpoint nodal basis vector `e_1 = (1, 0, ..., 0)^T` in `ℝ^{M + 1}`. -/
def eFirst (M : ℕ) (r : Fin (M + 1)) : ℝ := if (r : ℕ) = 0 then 1 else 0

@[simp]
theorem eFirst_apply (M : ℕ) (r : Fin (M + 1)) :
    eFirst M r = if (r : ℕ) = 0 then 1 else 0 := by
  unfold eFirst; rfl

/-- Right endpoint nodal basis vector `e_{M+1} = (0, ..., 0, 1)^T` in `ℝ^{M + 1}`. -/
def eLast (M : ℕ) (r : Fin (M + 1)) : ℝ := if (r : ℕ) = M then 1 else 0

@[simp]
theorem eLast_apply (M : ℕ) (r : Fin (M + 1)) :
    eLast M r = if (r : ℕ) = M then 1 else 0 := by
  unfold eLast; rfl

private lemma dotProduct_indicator_node {M : ℕ} (k : Fin (M + 1)) (v : Fin (M + 1) → ℝ) :
    dotProduct v (fun r ↦ if (r : ℕ) = (k : ℕ) then 1 else 0) = v k := by
  simp only [dotProduct]
  rw [Finset.sum_eq_single k]
  · simp
  · intro r _ hr; simp [Fin.val_ne_of_ne hr]
  · intro hmem; exact absurd (Finset.mem_univ k) hmem

theorem dotProduct_eFirst (M : ℕ) (v : Fin (M + 1) → ℝ) : dotProduct v (eFirst M) = v 0 :=
  dotProduct_indicator_node 0 v

theorem dotProduct_eLast (M : ℕ) (v : Fin (M + 1) → ℝ) :
    dotProduct v (eLast M) = v (Fin.last M) :=
  dotProduct_indicator_node (Fin.last M) v

/-- Variational mixed Galerkin system on a single rollout interval (Eq. (2) and Eq. (7) under
`nHat ↦ -nHat`). -/
structure IsMixedGalerkinStep (M : ℕ) (h : ℝ)
    (jHat : Fin (M + 1) → ℝ) (uHat : Fin M → ℝ)
    (lambdaLeft lambdaRight : ℝ) (nHat : Fin M → ℝ) : Prop where
  /-- First mixed Galerkin equation (discrete integration by parts with endpoint mortars). -/
  flux_eq :
    massVMatrix M h *ᵥ jHat + (incidenceMatrix M)ᵀ *ᵥ uHat -
      lambdaRight • eLast M + lambdaLeft • eFirst M = 0
  /-- Second mixed Galerkin equation `(J', q) = (N, q)`. -/
  momentum_eq :
    incidenceMatrix M *ᵥ jHat = massQMatrix M h *ᵥ nHat

/-- Entrywise characterization of `IsMixedGalerkinStep.momentum_eq`: `J_{k+1} - J_k = h * N_k`. -/
theorem IsMixedGalerkinStep.cell_jump_eq {M : ℕ} {h : ℝ}
    {jHat : Fin (M + 1) → ℝ} {uHat : Fin M → ℝ}
    {lambdaLeft lambdaRight : ℝ} {nHat : Fin M → ℝ}
    (hstep : IsMixedGalerkinStep M h jHat uHat lambdaLeft lambdaRight nHat) (k : Fin M) :
    jHat k.succ - jHat k.castSucc = h * nHat k := by
  have hk := congrFun hstep.momentum_eq k
  rw [incidenceMatrix_mulVec_apply] at hk
  simp only [mulVec, dotProduct, FiniteElement.WhitneyDeRham.massQMatrix_apply] at hk
  rw [hk, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [Ne.symm hjk]
  · intro hmem; exact absurd (Finset.mem_univ k) hmem

private lemma forall_dotProduct_eq_iff {n : ℕ} (a b : Fin n → ℝ) :
    (∀ v : Fin n → ℝ, dotProduct v a = dotProduct v b) ↔ a = b := by
  refine ⟨fun h ↦ funext fun k ↦ ?_, fun h v ↦ by rw [h]⟩
  simpa [dotProduct] using h (fun i ↦ if i = k then 1 else 0)

/-- Equivalence between the variational mixed Galerkin system (Eq. (2)) and
the matrix formulation `IsMixedGalerkinStep` (Eq. (7) under `nHat ↦ -nHat`). -/
theorem mixedGalerkin_iff_matrix (g : UniformGrid)
    (jHat : Fin (g.M + 1) → ℝ) (uHat : Fin g.M → ℝ)
    (lambdaLeft lambdaRight : ℝ) (nHat : Fin g.M → ℝ) :
    (∀ vHat : Fin (g.M + 1) → ℝ,
      (∫ t in g.a..g.b, g.evalP1 jHat t * g.evalP1 vHat t) +
        (∫ t in g.a..g.b, g.evalP0 uHat t * g.evalP1Deriv vHat t) -
        lambdaRight * vHat (Fin.last g.M) + lambdaLeft * vHat 0 = 0) ∧
    (∀ qHat : Fin g.M → ℝ,
      (∫ t in g.a..g.b, g.evalP1Deriv jHat t * g.evalP0 qHat t) =
        (∫ t in g.a..g.b, g.evalP0 nHat t * g.evalP0 qHat t)) ↔
    IsMixedGalerkinStep g.M g.step jHat uHat lambdaLeft lambdaRight nHat := by
  have hflux : (∀ vHat : Fin (g.M + 1) → ℝ,
      (∫ t in g.a..g.b, g.evalP1 jHat t * g.evalP1 vHat t) +
        (∫ t in g.a..g.b, g.evalP0 uHat t * g.evalP1Deriv vHat t) -
        lambdaRight * vHat (Fin.last g.M) + lambdaLeft * vHat 0 = 0) ↔
      massVMatrix g.M g.step *ᵥ jHat + (incidenceMatrix g.M)ᵀ *ᵥ uHat -
        lambdaRight • eLast g.M + lambdaLeft • eFirst g.M = 0 := by
    rw [← forall_dotProduct_eq_iff _ 0]
    refine forall_congr' fun vHat ↦ ?_
    rw [massV_inner g jHat vHat, weak_deriv_inner g uHat vHat,
      ← dotProduct_eLast g.M vHat, ← dotProduct_eFirst g.M vHat, dotProduct_zero]
    simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hmom : (∀ qHat : Fin g.M → ℝ,
      (∫ t in g.a..g.b, g.evalP1Deriv jHat t * g.evalP0 qHat t) =
        (∫ t in g.a..g.b, g.evalP0 nHat t * g.evalP0 qHat t)) ↔
      incidenceMatrix g.M *ᵥ jHat = massQMatrix g.M g.step *ᵥ nHat := by
    rw [← forall_dotProduct_eq_iff]
    exact forall_congr' fun qHat ↦ by rw [strong_deriv_inner g jHat qHat, massQ_inner g nHat qHat]
  rw [hflux, hmom]
  exact ⟨fun ⟨hf, hm⟩ ↦ ⟨hf, hm⟩, fun h ↦ ⟨h.flux_eq, h.momentum_eq⟩⟩

end Papers.arxiv_2604_21101
