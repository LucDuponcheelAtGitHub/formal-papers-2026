module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taebong Kim, Youngsik Hong, Minsik Kim,
   Sunyoung Choi, Jaewon Jang, Minseo Kim, "A Numerical Realization of Suzuki's
   Weil-Quadratic-Form Operator: The Archimedean Spectral Law, its Universality, and an Operator
   Form of Weil's Positivity Criterion", arXiv:2607.24830 (v3),
   https://arxiv.org/abs/2607.24830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24830.WeilForm
public import PaperLib.NumericalAnalysis.FiniteElement.UnitIntervalP1
public import PaperLib.NumericalAnalysis.RichardsonExtrapolation
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# `P₁` Finite-Element Discretization, Richardson Extrapolation, and Rayleigh–Ritz Analysis

Formalizes the uniform `P₁` finite-element discretization on `H₀¹(-a, a)`, dense stiffness matrix
`Q`, tridiagonal mass matrix `M`, generalized eigenproblem and Rayleigh quotient identities,
three-point Richardson extrapolation and Suzuki eigenvalue normalization, dyadic prolongation,
Rayleigh–Ritz monotonicity, negativity certificates, and the refinement-ratio dichotomy from
Kim, Hong, Kim, Choi, Jang, and Kim (`arXiv:2607.24830v3`, Sections 2.3 and 3.8).

## Main declarations

* **Uniform `P₁` mesh, hat basis & conforming subspace**: `femStep`, `femNode`, `femHatFun`,
  `femHatDeriv`, `continuous_femHatFun`, `femHatFun_neg_self`, `femHatFun_self`,
  `femHatFun_node`, `isInRealH1Zero_femHatFun`, `deriv_femHatFun_ae_eq`, `femLift`,
  `isInH1Zero_femLift`, `femLift_injective`.
* **Stiffness & mass matrices and Rayleigh quotient**: `femStiffnessMatrix`, `femMassMatrix`,
  `femMassMatrix_eq_smul_poissonP1Mass`, `femMassMatrix_eq_tridiag`, `isSymm_femMassMatrix`,
  `posDef_femMassMatrix`, `isSymm_femStiffnessMatrix`, `weilQuadraticForm_femLift`,
  `integral_norm_sq_femLift`, `integral_norm_sq_femLift_pos`, `rayleighQuotient_eq_of_mulVec_eq`.
* **Richardson extrapolation & Suzuki normalization**: `threePointRichardson`,
  `dyadicThreePointRichardson`, `threePointRichardson_eq`, `dyadicThreePointRichardson_eq`,
  `abs_threePointRichardson_sub_le`, `abs_dyadicThreePointRichardson_sub_le`,
  `suzukiNormalizedEig`, `suzukiNormalizedEig_sub_b`.
* **Rayleigh–Ritz monotonicity, negativity certificate & refinement ratio**:
  `femRayleighQuotient`, `femLowestEig`, `trueLowestEig`, `femProlong`, `femLift_femProlong`,
  `bddBelow_femRayleighQuotient`, `femLowestEig_two_mul_le`, `trueLowestEig_le_femLowestEig`,
  `exists_weilQuadraticForm_neg_of_femLowestEig_neg`, `trueLowestEig_neg_of_femLowestEig_neg`,
  `refinementRatio`, `tendsto_refinementRatio_one_of_pos`,
  `tendsto_refinementRatio_four_of_hSq`.

## Source correspondence (`arXiv:2607.24830v3`)

* Section 2.3 (`P₁` finite-element discretization and Richardson extrapolation): `femStep`,
  `femNode`, `femHatFun`, `femLift`, `femStiffnessMatrix`, `femMassMatrix`,
  `rayleighQuotient_eq_of_mulVec_eq`, `threePointRichardson`, `dyadicThreePointRichardson`,
  `suzukiNormalizedEig`.
* Section 3.8 (Result R7 — discrimination logic, Rayleigh–Ritz monotonicity, negativity
  certificate, and refinement ratio): `femRayleighQuotient`, `femLowestEig`, `trueLowestEig`,
  `femProlong`, `femLift_femProlong`, `femLowestEig_two_mul_le`,
  `trueLowestEig_le_femLowestEig`, `exists_weilQuadraticForm_neg_of_femLowestEig_neg`,
  `refinementRatio`, `tendsto_refinementRatio_one_of_pos`,
  `tendsto_refinementRatio_four_of_hSq`.
-/

public section

namespace Papers.arxiv_2607_24830

open Asymptotics Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped BigOperators Interval Matrix Topology

/-! ### Uniform `P₁` Mesh, Hat Basis, and Conforming Subspace on `(-a, a)` -/

section UniformMeshP1

/-- Uniform mesh step `h = 2a / N` on `[-a, a]`. -/
noncomputable def femStep (a : ℝ) (N : ℕ) : ℝ := 2 * a / (N : ℝ)

/-- Definitional unfolding of `femStep`. -/
theorem femStep_def (a : ℝ) (N : ℕ) : femStep a N = 2 * a / (N : ℝ) := by rfl

/-- Pointwise evaluation of `femStep`. -/
@[grind =]
theorem femStep_apply (a : ℝ) (N : ℕ) : femStep a N = 2 * a / (N : ℝ) := by rfl

/-- Identification of `femStep a N` with `Real.uniformMeshStep (-a) a N`. -/
theorem femStep_eq_uniformMeshStep (a : ℝ) (N : ℕ) :
    femStep a N = Real.uniformMeshStep (-a) a N := by
  rw [femStep_def, Real.uniformMeshStep_def]; ring

/-- Strict positivity `0 < femStep a N` when `0 < a` and `1 ≤ N`. -/
theorem femStep_pos {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 1 ≤ N) : 0 < femStep a N :=
  div_pos (mul_pos two_pos ha) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega)))

/-- Uniform mesh node `x_j = -a + j * h` on `[-a, a]`. -/
noncomputable def femNode (a : ℝ) (N j : ℕ) : ℝ := -a + (j : ℝ) * femStep a N

/-- Definitional unfolding of `femNode`. -/
theorem femNode_def (a : ℝ) (N j : ℕ) :
    femNode a N j = -a + (j : ℝ) * femStep a N := by rfl

/-- Pointwise evaluation of `femNode`. -/
@[grind =]
theorem femNode_apply (a : ℝ) (N j : ℕ) :
    femNode a N j = -a + (j : ℝ) * femStep a N := by rfl

/-- Identification of `femNode a N j` with `Real.uniformMeshNode (-a) a N j`. -/
theorem femNode_eq_uniformMeshNode (a : ℝ) (N j : ℕ) :
    femNode a N j = Real.uniformMeshNode (-a) a N j := by
  rw [femNode_def, Real.uniformMeshNode_def, femStep_eq_uniformMeshStep]

/-- At `j = 0`, `femNode a N 0 = -a`. -/
@[simp, grind =]
theorem femNode_zero (a : ℝ) (N : ℕ) : femNode a N 0 = -a := by simp [femNode_def]

/-- At `j = N` with `N ≠ 0`, `femNode a N N = a`. -/
@[simp, grind =]
theorem femNode_self (a : ℝ) {N : ℕ} (hN : N ≠ 0) : femNode a N N = a := by
  rw [femNode_eq_uniformMeshNode, Real.uniformMeshNode_self (-a) a hN]

/-- Adjacent uniform mesh nodes on `[-a, a]` differ by `femStep a N`. -/
@[simp, grind =]
theorem femNode_succ_sub (a : ℝ) (N j : ℕ) :
    femNode a N (j + 1) - femNode a N j = femStep a N := by
  simp only [femNode_def, Nat.cast_add, Nat.cast_one]; ring

/-- Strict monotonicity of `femNode a N` when `0 < a` and `1 ≤ N`. -/
theorem femNode_strictMono {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 1 ≤ N) :
    StrictMono (femNode a N) := fun j k hjk ↦ by
  simp_rw [femNode_eq_uniformMeshNode]
  exact Real.uniformMeshNode_strictMono (by linarith) hN hjk

/-- Monotonicity of `femNode a N` when `0 ≤ a`. -/
theorem femNode_mono {a : ℝ} (ha : 0 ≤ a) (N : ℕ) : Monotone (femNode a N) := fun j k hjk ↦ by
  simp_rw [femNode_eq_uniformMeshNode]
  exact Real.uniformMeshNode_mono (by linarith) N hjk

/-- The `i`-th interior `P₁` nodal hat basis function on `[-a, a]`, peaking at `1` at
`x_{i+1}` and supported on `[x_i, x_{i+2}]`. -/
noncomputable def femHatFun (a : ℝ) (N : ℕ) (i : Fin (N - 1)) (x : ℝ) : ℝ :=
  Real.hatBasisFun (-a) a N (i.1 + 1) x

/-- Definitional unfolding of `femHatFun`. -/
theorem femHatFun_def (a : ℝ) (N : ℕ) (i : Fin (N - 1)) (x : ℝ) :
    femHatFun a N i x = Real.hatBasisFun (-a) a N (i.1 + 1) x := by rfl

/-- Pointwise evaluation of `femHatFun`. -/
@[grind =]
theorem femHatFun_apply (a : ℝ) (N : ℕ) (i : Fin (N - 1)) (x : ℝ) :
    femHatFun a N i x = Real.hatBasisFun (-a) a N (i.1 + 1) x := by rfl

/-- Every `femHatFun a N i` is globally continuous on `ℝ`. -/
theorem continuous_femHatFun (a : ℝ) (N : ℕ) (i : Fin (N - 1)) :
    Continuous (femHatFun a N i) :=
  Real.continuous_hatBasisFun (-a) a N (i.1 + 1)

/-- Nonnegativity `0 ≤ femHatFun a N i x`. -/
theorem femHatFun_nonneg (a : ℝ) (N : ℕ) (i : Fin (N - 1)) (x : ℝ) :
    0 ≤ femHatFun a N i x :=
  Real.hatBasisFun_nonneg (-a) a N (i.1 + 1) x

/-- Upper bound `femHatFun a N i x ≤ 1` when `0 ≤ a`. -/
theorem femHatFun_le_one {a : ℝ} (ha : 0 ≤ a) (N : ℕ) (i : Fin (N - 1)) (x : ℝ) :
    femHatFun a N i x ≤ 1 :=
  Real.hatBasisFun_le_one (by linarith) N (i.1 + 1) x

/-- Homogeneous Dirichlet vanishing at the left endpoint `-a`. -/
@[simp, grind =]
theorem femHatFun_neg_self {a : ℝ} (ha : 0 < a) (N : ℕ) (i : Fin (N - 1)) :
    femHatFun a N i (-a) = 0 := by
  have hi := i.isLt
  have hN : 1 ≤ N := by omega
  have hzero := Real.hatBasisFun_node_of_ne (by linarith : -a < a) hN (Nat.succ_ne_zero i.1)
  rwa [Real.uniformMeshNode_zero] at hzero

/-- Homogeneous Dirichlet vanishing at the right endpoint `a`. -/
@[simp, grind =]
theorem femHatFun_self {a : ℝ} (ha : 0 < a) (N : ℕ) (i : Fin (N - 1)) :
    femHatFun a N i a = 0 := by
  have hi := i.isLt
  have hN : 1 ≤ N := by omega
  have hN0 : N ≠ 0 := by omega
  have hself := Real.hatBasisFun_node_of_ne (by linarith : -a < a) hN (by omega : i.1 + 1 ≠ N)
  rwa [Real.uniformMeshNode_self (-a) a hN0] at hself

/-- Kronecker-delta property at interior nodes: `femHatFun a N i (femNode a N (j.1 + 1))`
equals `1` if `i = j` and `0` otherwise. -/
@[simp, grind =]
theorem femHatFun_node {a : ℝ} (ha : 0 < a) (N : ℕ) (i j : Fin (N - 1)) :
    femHatFun a N i (femNode a N (j.1 + 1)) = if i = j then 1 else 0 := by
  have hi := i.isLt
  have hN : 1 ≤ N := by omega
  rw [femHatFun_apply, femNode_eq_uniformMeshNode,
    Real.hatBasisFun_node (by linarith : -a < a) hN (i.1 + 1) (j.1 + 1)]
  simp [Fin.ext_iff]

/-- Support vanishing to the left: `femHatFun a N i x = 0` for `x ≤ femNode a N i.1`. -/
theorem femHatFun_eq_zero_of_le {a : ℝ} (ha : 0 < a) (N : ℕ) (i : Fin (N - 1)) {x : ℝ}
    (hx : x ≤ femNode a N i.1) : femHatFun a N i x = 0 := by
  have hi := i.isLt
  have hN : 1 ≤ N := by omega
  rw [femHatFun_apply]
  refine Real.hatBasisFun_eq_zero_of_le_pred (by linarith : -a < a) hN (Nat.le_add_left 1 i.1) ?_
  simpa only [Nat.add_sub_cancel, ← femNode_eq_uniformMeshNode] using hx

/-- Support vanishing to the right: `femHatFun a N i x = 0` for `femNode a N (i.1 + 2) ≤ x`. -/
theorem femHatFun_eq_zero_of_ge {a : ℝ} (ha : 0 < a) (N : ℕ) (i : Fin (N - 1)) {x : ℝ}
    (hx : femNode a N (i.1 + 2) ≤ x) : femHatFun a N i x = 0 := by
  have hi := i.isLt
  have hN : 1 ≤ N := by omega
  rw [femHatFun_apply]
  refine Real.hatBasisFun_eq_zero_of_succ_le (by linarith : -a < a) hN (i.1 + 1) ?_
  simpa only [add_assoc, ← femNode_eq_uniformMeshNode] using hx

private lemma femHatFun_on_left_cell {a : ℝ} (ha : 0 < a) (N : ℕ) (i : Fin (N - 1)) {x : ℝ}
    (hx : x ∈ Set.Icc (femNode a N i.1) (femNode a N (i.1 + 1))) :
    femHatFun a N i x = (x - femNode a N i.1) / femStep a N := by
  have hi := i.isLt
  have hN : 1 ≤ N := by omega
  have hh_pos := femStep_pos ha hN
  have hdiff := femNode_succ_sub a N i.1
  rw [femHatFun_apply, Real.hatBasisFun_def, ← femNode_eq_uniformMeshNode,
    ← femStep_eq_uniformMeshStep, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.2),
    show 1 - (femNode a N (i.1 + 1) - x) / femStep a N =
      (x - femNode a N i.1) / femStep a N by
      rw [eq_div_iff hh_pos.ne']
      linarith [div_mul_cancel₀ (femNode a N (i.1 + 1) - x) hh_pos.ne'],
    max_eq_right (div_nonneg (sub_nonneg.mpr hx.1) hh_pos.le)]

private lemma femHatFun_on_right_cell {a : ℝ} (ha : 0 < a) (N : ℕ) (i : Fin (N - 1)) {x : ℝ}
    (hx : x ∈ Set.Icc (femNode a N (i.1 + 1)) (femNode a N (i.1 + 2))) :
    femHatFun a N i x = (femNode a N (i.1 + 2) - x) / femStep a N := by
  have hi := i.isLt
  have hN : 1 ≤ N := by omega
  have hh_pos := femStep_pos ha hN
  have hdiff := femNode_succ_sub a N (i.1 + 1)
  rw [femHatFun_apply, Real.hatBasisFun_def, ← femNode_eq_uniformMeshNode,
    ← femStep_eq_uniformMeshStep, abs_of_nonneg (sub_nonneg.mpr hx.1),
    show 1 - (x - femNode a N (i.1 + 1)) / femStep a N =
      (femNode a N (i.1 + 2) - x) / femStep a N by
      rw [eq_div_iff hh_pos.ne']
      linarith [div_mul_cancel₀ (x - femNode a N (i.1 + 1)) hh_pos.ne'],
    max_eq_right (div_nonneg (sub_nonneg.mpr hx.2) hh_pos.le)]

/-- Piecewise-constant derivative of the `i`-th `P₁` hat basis function on `(-a, a)`:
`1 / h` on `(x_i, x_{i+1})`, `-1 / h` on `(x_{i+1}, x_{i+2})`, and `0` elsewhere. -/
noncomputable def femHatDeriv (a : ℝ) (N : ℕ) (i : Fin (N - 1)) (x : ℝ) : ℝ :=
  if x ∈ Set.Ioo (femNode a N i.1) (femNode a N (i.1 + 1)) then 1 / femStep a N
  else if x ∈ Set.Ioo (femNode a N (i.1 + 1)) (femNode a N (i.1 + 2)) then -(1 / femStep a N)
  else 0

/-- Definitional unfolding of `femHatDeriv`. -/
theorem femHatDeriv_def (a : ℝ) (N : ℕ) (i : Fin (N - 1)) (x : ℝ) :
    femHatDeriv a N i x =
      if x ∈ Set.Ioo (femNode a N i.1) (femNode a N (i.1 + 1)) then 1 / femStep a N
      else if x ∈ Set.Ioo (femNode a N (i.1 + 1)) (femNode a N (i.1 + 2)) then -(1 / femStep a N)
      else 0 := by rfl

/-- Pointwise evaluation of `femHatDeriv`. -/
@[grind =]
theorem femHatDeriv_apply (a : ℝ) (N : ℕ) (i : Fin (N - 1)) (x : ℝ) :
    femHatDeriv a N i x =
      if x ∈ Set.Ioo (femNode a N i.1) (femNode a N (i.1 + 1)) then 1 / femStep a N
      else if x ∈ Set.Ioo (femNode a N (i.1 + 1)) (femNode a N (i.1 + 2)) then -(1 / femStep a N)
      else 0 := by rfl

/-- On the ascending support interval `(x_i, x_{i+1})`, `femHatFun a N i` has derivative
`1 / femStep a N`. -/
theorem hasDerivAt_femHatFun_left {a : ℝ} (ha : 0 < a) (N : ℕ) (i : Fin (N - 1)) {x : ℝ}
    (hx : x ∈ Set.Ioo (femNode a N i.1) (femNode a N (i.1 + 1))) :
    HasDerivAt (femHatFun a N i) (1 / femStep a N) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ (t - femNode a N i.1) / femStep a N)
      (1 / femStep a N) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id' x).sub_const (femNode a N i.1)).div_const
      (femStep a N)
  refine hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun t ht ↦ ?_)
  exact femHatFun_on_left_cell ha N i (Ioo_subset_Icc_self ht)

/-- On the descending support interval `(x_{i+1}, x_{i+2})`, `femHatFun a N i` has derivative
`-(1 / femStep a N)`. -/
theorem hasDerivAt_femHatFun_right {a : ℝ} (ha : 0 < a) (N : ℕ) (i : Fin (N - 1)) {x : ℝ}
    (hx : x ∈ Set.Ioo (femNode a N (i.1 + 1)) (femNode a N (i.1 + 2))) :
    HasDerivAt (femHatFun a N i) (-(1 / femStep a N)) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ (femNode a N (i.1 + 2) - t) / femStep a N)
      (-(1 / femStep a N)) x := by
    simpa [div_eq_mul_inv, neg_div] using
      ((hasDerivAt_id' x).const_sub (femNode a N (i.1 + 2))).div_const (femStep a N)
  refine hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun t ht ↦ ?_)
  exact femHatFun_on_right_cell ha N i (Ioo_subset_Icc_self ht)

/-- Strictly to the left of `x_i`, `femHatFun a N i` has derivative `0`. -/
theorem hasDerivAt_femHatFun_lt {a : ℝ} (ha : 0 < a) (N : ℕ) (i : Fin (N - 1)) {x : ℝ}
    (hx : x < femNode a N i.1) : HasDerivAt (femHatFun a N i) 0 x :=
  (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Iio_mem_nhds hx) fun _ ht ↦ femHatFun_eq_zero_of_le ha N i ht.le)

/-- Strictly to the right of `x_{i+2}`, `femHatFun a N i` has derivative `0`. -/
theorem hasDerivAt_femHatFun_gt {a : ℝ} (ha : 0 < a) (N : ℕ) (i : Fin (N - 1)) {x : ℝ}
    (hx : femNode a N (i.1 + 2) < x) : HasDerivAt (femHatFun a N i) 0 x :=
  (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun _ ht ↦ femHatFun_eq_zero_of_ge ha N i ht.le)

/-- Outside the three support nodes `{x_i, x_{i+1}, x_{i+2}}`, `femHatFun a N i` has classical
derivative `femHatDeriv a N i x`. -/
theorem hasDerivAt_femHatFun_of_notMem {a : ℝ} (ha : 0 < a) (N : ℕ) (i : Fin (N - 1)) {x : ℝ}
    (hx0 : x ≠ femNode a N i.1) (hx1 : x ≠ femNode a N (i.1 + 1))
    (hx2 : x ≠ femNode a N (i.1 + 2)) :
    HasDerivAt (femHatFun a N i) (femHatDeriv a N i x) x := by
  have hi := i.isLt
  have hN : 1 ≤ N := by omega
  have hlt01 : femNode a N i.1 < femNode a N (i.1 + 1) :=
    femNode_strictMono ha hN (Nat.lt_succ_self i.1)
  have hlt12 : femNode a N (i.1 + 1) < femNode a N (i.1 + 2) :=
    femNode_strictMono ha hN (Nat.lt_succ_self (i.1 + 1))
  rcases lt_or_gt_of_ne hx0 with h0 | h0
  · have hnot1 : x ∉ Set.Ioo (femNode a N i.1) (femNode a N (i.1 + 1)) := fun h ↦
      lt_irrefl x (h0.trans h.1)
    have hnot2 : x ∉ Set.Ioo (femNode a N (i.1 + 1)) (femNode a N (i.1 + 2)) := fun h ↦
      lt_irrefl x (h0.trans (hlt01.trans h.1))
    rw [femHatDeriv_apply, ite_eq_right_iff.mpr (fun h ↦ (hnot1 h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hnot2 h).elim)]
    exact hasDerivAt_femHatFun_lt ha N i h0
  · rcases lt_or_gt_of_ne hx1 with h1 | h1
    · have hmem : x ∈ Set.Ioo (femNode a N i.1) (femNode a N (i.1 + 1)) := ⟨h0, h1⟩
      rw [femHatDeriv_apply, ite_eq_left_iff.mpr (fun hn ↦ (hn hmem).elim)]
      exact hasDerivAt_femHatFun_left ha N i hmem
    · have hnot1 : x ∉ Set.Ioo (femNode a N i.1) (femNode a N (i.1 + 1)) := fun h ↦
        lt_irrefl x (h.2.trans h1)
      rcases lt_or_gt_of_ne hx2 with h2 | h2
      · have hmem : x ∈ Set.Ioo (femNode a N (i.1 + 1)) (femNode a N (i.1 + 2)) := ⟨h1, h2⟩
        rw [femHatDeriv_apply, ite_eq_right_iff.mpr (fun h ↦ (hnot1 h).elim),
          ite_eq_left_iff.mpr (fun hn ↦ (hn hmem).elim)]
        exact hasDerivAt_femHatFun_right ha N i hmem
      · have hnot2 : x ∉ Set.Ioo (femNode a N (i.1 + 1)) (femNode a N (i.1 + 2)) := fun h ↦
          lt_irrefl x (h.2.trans h2)
        rw [femHatDeriv_apply, ite_eq_right_iff.mpr (fun h ↦ (hnot1 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hnot2 h).elim)]
        exact hasDerivAt_femHatFun_gt ha N i h2

/-- Almost-everywhere equality `deriv (femHatFun a N i) =ᵐ[volume] femHatDeriv a N i`. -/
theorem deriv_femHatFun_ae_eq {a : ℝ} (ha : 0 < a) (N : ℕ) (i : Fin (N - 1)) :
    deriv (femHatFun a N i) =ᵐ[volume] femHatDeriv a N i := by
  let S : Set ℝ := {femNode a N i.1, femNode a N (i.1 + 1), femNode a N (i.1 + 2)}
  have hS : Sᶜ ∈ ae volume := mem_ae_iff.mpr (by
    rw [compl_compl]
    exact (Set.toFinite S).measure_zero volume)
  filter_upwards [hS] with x hx
  simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
  exact (hasDerivAt_femHatFun_of_notMem ha N i hx.1 hx.2.1 hx.2.2).deriv

/-- Each interior `P₁` hat basis function `femHatFun a N i` belongs to `IsInRealH1Zero a`. -/
theorem isInRealH1Zero_femHatFun {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 2 ≤ N) (i : Fin (N - 1)) :
    IsInRealH1Zero a (femHatFun a N i) := by
  have hi := i.isLt
  have hN1 : 1 ≤ N := by omega
  have hN0 : N ≠ 0 := by omega
  let y : Fin (N + 1) → ℝ := fun k ↦ femNode a N k.1
  have hy : Order.IsStrictIntervalSubdivision y (-a) a :=
    Order.isStrictIntervalSubdivision_iff.mpr
      ⟨fun j k hjk ↦ femNode_strictMono ha hN1 hjk, femNode_zero a N, femNode_self a hN0⟩
  let g : ℝ → ℂ := fun x ↦ (femHatDeriv a N i x : ℂ)
  have hw_cont : ContinuousOn (fun x : ℝ ↦ (femHatFun a N i x : ℂ)) (Set.Icc (-a) a) :=
    (Complex.continuous_ofReal.comp (continuous_femHatFun a N i)).continuousOn
  have hd : ∀ j : Fin N, ∀ t ∈ Set.Ioo (y j.castSucc) (y j.succ),
      HasDerivAt (fun x : ℝ ↦ (femHatFun a N i x : ℂ)) (g t) t := fun j t ht ↦ by
    have ht0 : t ≠ femNode a N i.1 := by
      intro heq
      rcases le_or_gt (j.1 + 1) i.1 with hle | hgt
      · have hle' := ht.2.trans_le (femNode_mono ha.le N hle)
        rw [heq] at hle'; exact lt_irrefl _ hle'
      · have hge := (femNode_mono ha.le N (by omega : i.1 ≤ j.1)).trans_lt ht.1
        rw [heq] at hge; exact lt_irrefl _ hge
    have ht1 : t ≠ femNode a N (i.1 + 1) := by
      intro heq
      rcases le_or_gt (j.1 + 1) (i.1 + 1) with hle | hgt
      · have hle' := ht.2.trans_le (femNode_mono ha.le N hle)
        rw [heq] at hle'; exact lt_irrefl _ hle'
      · have hge := (femNode_mono ha.le N (by omega : i.1 + 1 ≤ j.1)).trans_lt ht.1
        rw [heq] at hge; exact lt_irrefl _ hge
    have ht2 : t ≠ femNode a N (i.1 + 2) := by
      intro heq
      rcases le_or_gt (j.1 + 1) (i.1 + 2) with hle | hgt
      · have hle' := ht.2.trans_le (femNode_mono ha.le N hle)
        rw [heq] at hle'; exact lt_irrefl _ hle'
      · have hge := (femNode_mono ha.le N (by omega : i.1 + 2 ≤ j.1)).trans_lt ht.1
        rw [heq] at hge; exact lt_irrefl _ hge
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, g] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_femHatFun_of_notMem ha N i ht0 ht1 ht2)
  have hg_mem : ∀ j : Fin N,
      MemLp g 2 (volume.restrict (Set.Ioo (y j.castSucc) (y j.succ))) := fun j ↦ by
    have hj := j.isLt
    have : IsFiniteMeasure (volume.restrict (Set.Ioo (y j.castSucc) (y j.succ))) := ⟨by simp⟩
    let c : ℝ :=
      if j.1 = i.1 then 1 / femStep a N
      else if j.1 = i.1 + 1 then -(1 / femStep a N)
      else 0
    refine (memLp_const (c : ℂ)).ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    change (c : ℂ) = (femHatDeriv a N i t : ℂ)
    congr 1
    dsimp only [c]
    rw [femHatDeriv_apply]
    by_cases hji0 : j.1 = i.1
    · have hmem : t ∈ Set.Ioo (femNode a N i.1) (femNode a N (i.1 + 1)) := by
        simpa only [y, Fin.val_castSucc, Fin.val_succ, hji0] using ht
      rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hji0).elim),
        ite_eq_left_iff.mpr (fun hn ↦ (hn hmem).elim)]
    · by_cases hji1 : j.1 = i.1 + 1
      · have hmem2 : t ∈ Set.Ioo (femNode a N (i.1 + 1)) (femNode a N (i.1 + 2)) := by
          simpa only [y, Fin.val_castSucc, Fin.val_succ, hji1, add_assoc] using ht
        have hnot1 : t ∉ Set.Ioo (femNode a N i.1) (femNode a N (i.1 + 1)) := fun h ↦
          lt_irrefl t (h.2.trans hmem2.1)
        rw [ite_eq_right_iff.mpr (fun h ↦ (hji0 h).elim),
          ite_eq_left_iff.mpr (fun hn ↦ (hn hji1).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hnot1 h).elim),
          ite_eq_left_iff.mpr (fun hn ↦ (hn hmem2).elim)]
      · have ht' : t ∈ Set.Ioo (femNode a N j.1) (femNode a N (j.1 + 1)) := by
          simpa only [y, Fin.val_castSucc, Fin.val_succ] using ht
        have hnot1 : t ∉ Set.Ioo (femNode a N i.1) (femNode a N (i.1 + 1)) := by
          intro h
          rcases lt_or_gt_of_ne hji0 with hlt | hgt
          · have hlt' : t < femNode a N i.1 :=
              ht'.2.trans_le (femNode_mono ha.le N (by omega))
            exact lt_irrefl t (hlt'.trans h.1)
          · have hgt' : femNode a N (i.1 + 1) < t :=
              (femNode_mono ha.le N (by omega)).trans_lt ht'.1
            exact lt_irrefl t (h.2.trans hgt')
        have hnot2 : t ∉ Set.Ioo (femNode a N (i.1 + 1)) (femNode a N (i.1 + 2)) := by
          intro h
          rcases lt_or_gt_of_ne hji1 with hlt | hgt
          · have hlt' : t < femNode a N (i.1 + 1) :=
              ht'.2.trans_le (femNode_mono ha.le N (by omega))
            exact lt_irrefl t (hlt'.trans h.1)
          · have hgt' : femNode a N (i.1 + 2) < t :=
              (femNode_mono ha.le N (by omega)).trans_lt ht'.1
            exact lt_irrefl t (h.2.trans hgt')
        rw [ite_eq_right_iff.mpr (fun h ↦ (hji0 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hji1 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hnot1 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hnot2 h).elim)]
  rw [isInRealH1Zero_iff]
  exact TauCeti.isInH1ZeroInterval_iff.mpr
    ⟨TauCeti.isInH1Interval_of_subdivision hy hw_cont hd hg_mem,
      by simp [femHatFun_neg_self ha N i], by simp [femHatFun_self ha N i]⟩

/-- Conforming `P₁` finite-element lifting map `femLift a N : (Fin (N - 1) → ℝ) →ₗ[ℝ] (ℝ → ℂ)`
sending a nodal coefficient vector `c` to `x ↦ ∑ i, c i * femHatFun a N i x`. -/
noncomputable def femLift (a : ℝ) (N : ℕ) : (Fin (N - 1) → ℝ) →ₗ[ℝ] (ℝ → ℂ) where
  toFun c x := ∑ i : Fin (N - 1), (c i : ℂ) * (femHatFun a N i x : ℂ)
  map_add' c₁ c₂ := by
    ext x; simp only [Pi.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Complex.ofReal_mul, mul_assoc,
      ← Finset.mul_sum, Complex.real_smul]

/-- Definitional unfolding of `femLift`. -/
theorem femLift_def (a : ℝ) (N : ℕ) (c : Fin (N - 1) → ℝ) (x : ℝ) :
    femLift a N c x = ∑ i : Fin (N - 1), (c i : ℂ) * (femHatFun a N i x : ℂ) := by rfl

/-- Pointwise evaluation of `femLift`. -/
@[grind =]
theorem femLift_apply (a : ℝ) (N : ℕ) (c : Fin (N - 1) → ℝ) (x : ℝ) :
    femLift a N c x = ∑ i : Fin (N - 1), (c i : ℂ) * (femHatFun a N i x : ℂ) := by rfl

/-- Every lifted `P₁` finite-element function belongs to `H₀¹(-a, a; ℂ)`. -/
theorem isInH1Zero_femLift {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 2 ≤ N)
    (c : Fin (N - 1) → ℝ) :
    TauCeti.IsInH1ZeroInterval (-a) a (femLift a N c) := by
  have heq : femLift a N c =
      ∑ i : Fin (N - 1), (c i : ℂ) • fun x : ℝ ↦ (femHatFun a N i x : ℂ) := by
    ext x; simp [femLift_apply, Finset.sum_apply, Pi.smul_apply]
  rw [heq, ← TauCeti.mem_h1ZeroIntervalSubmodule_iff]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (c i : ℂ) ?_
  rw [TauCeti.mem_h1ZeroIntervalSubmodule_iff, ← isInRealH1Zero_iff]
  exact isInRealH1Zero_femHatFun ha hN i

/-- Injectivity of `femLift a N` for `0 < a` and `2 ≤ N`. -/
theorem femLift_injective {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 2 ≤ N) :
    Function.Injective (femLift a N) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  ext i
  have hN1 : 1 ≤ N := Nat.le_of_succ_le hN
  have hev := congrFun hc (femNode a N (i.1 + 1))
  rw [femLift_apply, Pi.zero_apply, Finset.sum_eq_single i] at hev
  · rw [femHatFun_apply, femNode_eq_uniformMeshNode,
      Real.hatBasisFun_node (by linarith : -a < a) hN1 (i.1 + 1) (i.1 + 1)] at hev
    simp only [↓reduceIte, Complex.ofReal_one, mul_one, Complex.ofReal_eq_zero] at hev
    exact hev
  · intro j _ hji
    rw [femHatFun_node ha N j i, ite_eq_right_iff.mpr (fun h ↦ (hji h).elim),
      Complex.ofReal_zero, mul_zero]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

end UniformMeshP1

/-! ### Stiffness Matrix `Q`, Mass Matrix `M`, and Rayleigh Quotient Identity -/

section MatricesAndRayleigh

/-- Dense `P₁` finite-element stiffness matrix `Q_{ij} = Q_W^a(φ_i, φ_j)` on `(-a, a)`. -/
noncomputable def femStiffnessMatrix (g : ℝ → ℝ) (a : ℝ) (N : ℕ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  Matrix.of fun i j ↦ realWeilBilinearForm g a (femHatFun a N i) (femHatFun a N j)

/-- Definitional unfolding of `femStiffnessMatrix`. -/
theorem femStiffnessMatrix_def (g : ℝ → ℝ) (a : ℝ) (N : ℕ) :
    femStiffnessMatrix g a N =
      Matrix.of fun i j ↦ realWeilBilinearForm g a (femHatFun a N i) (femHatFun a N j) := by rfl

/-- Entry formula for `femStiffnessMatrix`. -/
@[grind =]
theorem femStiffnessMatrix_apply (g : ℝ → ℝ) (a : ℝ) (N : ℕ) (i j : Fin (N - 1)) :
    femStiffnessMatrix g a N i j =
      realWeilBilinearForm g a (femHatFun a N i) (femHatFun a N j) := by rfl

/-- Standard `P₁` finite-element mass matrix `M_{ij} = ∫ x in (-a)..a, φ_i(x) φ_j(x)`. -/
noncomputable def femMassMatrix (a : ℝ) (N : ℕ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  Matrix.of fun i j ↦ ∫ x in (-a)..a, femHatFun a N i x * femHatFun a N j x

/-- Definitional unfolding of `femMassMatrix`. -/
theorem femMassMatrix_def (a : ℝ) (N : ℕ) :
    femMassMatrix a N =
      Matrix.of fun i j ↦ ∫ x in (-a)..a, femHatFun a N i x * femHatFun a N j x := by rfl

/-- Entry formula for `femMassMatrix`. -/
@[grind =]
theorem femMassMatrix_apply (a : ℝ) (N : ℕ) (i j : Fin (N - 1)) :
    femMassMatrix a N i j = ∫ x in (-a)..a, femHatFun a N i x * femHatFun a N j x := by rfl

private lemma femHatFun_affine_rescale {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 2 ≤ N)
    (i : Fin (N - 1)) (s : ℝ) :
    femHatFun a N i (-a + 2 * a * s) =
      Real.hatBasisFun 0 1 ((N - 1) + 1) (i.1 + 1) s := by
  have h2a : 0 < 2 * a := mul_pos two_pos ha
  have hcastN : ((N - 1 + 1 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
  rw [femHatFun_apply, Real.hatBasisFun_def, Real.hatBasisFun_def,
    Real.uniformMeshNode_def, Real.uniformMeshNode_def,
    Real.uniformMeshStep_def, Real.uniformMeshStep_def, hcastN]
  have hnum : |(-a + 2 * a * s) - (-a + ((i.1 + 1 : ℕ) : ℝ) * ((a - -a) / (N : ℝ)))| =
      (2 * a) * |s - (0 + ((i.1 + 1 : ℕ) : ℝ) * ((1 - 0) / (N : ℝ)))| := by
    rw [show (-a + 2 * a * s) - (-a + ((i.1 + 1 : ℕ) : ℝ) * ((a - -a) / (N : ℝ))) =
        (2 * a) * (s - (0 + ((i.1 + 1 : ℕ) : ℝ) * ((1 - 0) / (N : ℝ)))) by ring,
      abs_mul, abs_of_pos h2a]
  rw [hnum, show (a - -a) / (N : ℝ) = (2 * a) * ((1 - 0) / (N : ℝ)) by ring,
    mul_div_mul_left _ _ h2a.ne']

/-- Exact scaling bridge `femMassMatrix a N = (2 * a) • Matrix.poissonP1Mass (N - 1)`
connecting the mass matrix on `(-a, a)` to `Matrix.poissonP1Mass` via `x = -a + 2a s`. -/
theorem femMassMatrix_eq_smul_poissonP1Mass {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 2 ≤ N) :
    femMassMatrix a N = (2 * a) • Matrix.poissonP1Mass (N - 1) := by
  have h2a : 0 < 2 * a := mul_pos two_pos ha
  ext i j
  rw [femMassMatrix_apply, Matrix.smul_apply, smul_eq_mul,
    ← MeasureTheory.inner_unitP1HatL2 (N - 1) i j,
    MeasureTheory.unitP1HatL2_def, MeasureTheory.unitP1HatL2_def,
    MeasureTheory.inner_toLp_unitInterval]
  let f : ℝ → ℝ := fun x ↦ femHatFun a N i x * femHatFun a N j x
  have h1 := intervalIntegral.integral_comp_add_left f (-a) (a := (0 : ℝ)) (b := 2 * a)
  rw [show -a + (0 : ℝ) = -a by ring, show -a + 2 * a = a by ring] at h1
  have h2 : ∫ s in (0 : ℝ)..1, f (-a + 2 * a * s) =
      (2 * a)⁻¹ • ∫ u in (2 * a * 0)..(2 * a * 1), f (-a + u) :=
    intervalIntegral.integral_comp_mul_left (fun u ↦ f (-a + u)) h2a.ne'
  rw [mul_zero, mul_one, smul_eq_mul] at h2
  have h2' : ∫ u in (0 : ℝ)..(2 * a), f (-a + u) =
      (2 * a) * ∫ s in (0 : ℝ)..1, f (-a + 2 * a * s) := by
    rw [h2, mul_inv_cancel_left₀ h2a.ne']
  rw [← h1, h2']
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  dsimp only [f]
  rw [femHatFun_affine_rescale ha hN i s, femHatFun_affine_rescale ha hN j s]

/-- Explicit symmetric tridiagonal entries of `femMassMatrix a N`: `2h/3` on the diagonal,
`h/6` on the first sub- and super-diagonals, and `0` elsewhere. -/
theorem femMassMatrix_eq_tridiag {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 2 ≤ N)
    (i j : Fin (N - 1)) :
    femMassMatrix a N i j =
      if i.1 = j.1 then 2 * femStep a N / 3
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then femStep a N / 6
      else 0 := by
  have hcastN : (((N - 1 : ℕ) : ℝ) + 1) = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [femMassMatrix_eq_smul_poissonP1Mass ha hN, Matrix.smul_apply, smul_eq_mul,
    Matrix.poissonP1Mass_apply, Matrix.massTridiag_apply, hcastN, femStep_def]
  split_ifs
  · field_simp [hNne]; norm_num
  · field_simp [hNne]
  · simp

/-- Symmetry of the mass matrix `femMassMatrix a N`. -/
theorem isSymm_femMassMatrix (a : ℝ) (N : ℕ) : (femMassMatrix a N).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  simp only [femMassMatrix_apply, mul_comm]

/-- Positive definiteness of `femMassMatrix a N` for `0 < a` and `2 ≤ N`. -/
theorem posDef_femMassMatrix {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 2 ≤ N) :
    (femMassMatrix a N).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_femMassMatrix a N)) fun c hc ↦ ?_
  rw [star_trivial, femMassMatrix_eq_smul_poissonP1Mass ha hN, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  have hpos := (Matrix.posDef_poissonP1Mass (N - 1)).dotProduct_mulVec_pos hc
  rw [star_trivial] at hpos
  exact mul_pos (mul_pos two_pos ha) hpos

/-- Symmetry of the stiffness matrix `femStiffnessMatrix g a N` when `g` is continuous and even. -/
theorem isSymm_femStiffnessMatrix {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hg : Continuous g)
    (hgeven : ∀ t, g (-t) = g t) {N : ℕ} (hN : 2 ≤ N) :
    (femStiffnessMatrix g a N).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  rw [femStiffnessMatrix_apply, femStiffnessMatrix_apply]
  apply Complex.ofReal_injective
  rw [realWeilBilinearForm_eq_re, realWeilBilinearForm_eq_re]
  have hi : TauCeti.IsInH1ZeroInterval (-a) a (fun x ↦ (femHatFun a N i x : ℂ)) :=
    (isInRealH1Zero_iff a (femHatFun a N i)).mp (isInRealH1Zero_femHatFun ha hN i)
  have hj : TauCeti.IsInH1ZeroInterval (-a) a (fun x ↦ (femHatFun a N j x : ℂ)) :=
    (isInRealH1Zero_iff a (femHatFun a N j)).mp (isInRealH1Zero_femHatFun ha hN j)
  rw [← star_weilBilinearForm ha hg hgeven hj hi, ← realWeilBilinearForm_eq_re,
    Complex.star_def, Complex.conj_ofReal]

private lemma isInH1ZeroInterval_sum {a : ℝ} {ι : Type*} (s : Finset ι) (u : ι → ℝ → ℂ)
    (hu : ∀ i ∈ s, TauCeti.IsInH1ZeroInterval (-a) a (u i)) :
    TauCeti.IsInH1ZeroInterval (-a) a (fun x ↦ ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change TauCeti.IsInH1ZeroInterval (-a) a 0
    exact TauCeti.isInH1ZeroInterval_zero (-a) a
  | insert i s hi ih =>
    have hsum : (fun x ↦ ∑ k ∈ insert i s, u k x) = u i + fun x ↦ ∑ k ∈ s, u k x := by
      ext x; simp [Finset.sum_insert hi]
    rw [hsum]
    exact (hu i (Finset.mem_insert_self i s)).add
      (ih fun k hk ↦ hu k (Finset.mem_insert_of_mem hk))

private lemma weilBilinearForm_sum_left {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hg : Continuous g)
    {ι : Type*} (s : Finset ι) (u : ι → ℝ → ℂ) (v : ℝ → ℂ)
    (hu : ∀ i ∈ s, TauCeti.IsInH1ZeroInterval (-a) a (u i))
    (hv : TauCeti.IsInH1ZeroInterval (-a) a v) :
    weilBilinearForm g a (fun x ↦ ∑ i ∈ s, u i x) v =
      ∑ i ∈ s, weilBilinearForm g a (u i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, weilBilinearForm_apply]
    have h0 : (fun x : ℝ ↦ deriv (fun _ : ℝ ↦ (0 : ℂ)) x) = fun _ ↦ 0 := by ext x; simp
    simp [h0]
  | insert i s hi ih =>
    have hus := isInH1ZeroInterval_sum s u (fun k hk ↦ hu k (Finset.mem_insert_of_mem hk))
    have hsum_eq : (fun x ↦ ∑ k ∈ insert i s, u k x) = u i + fun x ↦ ∑ k ∈ s, u k x := by
      ext x; simp [Finset.sum_insert hi]
    rw [hsum_eq, weilBilinearForm_add_left ha hg (hu i (Finset.mem_insert_self i s)) hus hv,
      ih (fun k hk ↦ hu k (Finset.mem_insert_of_mem hk)), Finset.sum_insert hi]

private lemma weilBilinearForm_sum_right {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hg : Continuous g)
    {ι : Type*} (s : Finset ι) (u : ℝ → ℂ) (v : ι → ℝ → ℂ)
    (hu : TauCeti.IsInH1ZeroInterval (-a) a u)
    (hv : ∀ j ∈ s, TauCeti.IsInH1ZeroInterval (-a) a (v j)) :
    weilBilinearForm g a u (fun x ↦ ∑ j ∈ s, v j x) =
      ∑ j ∈ s, weilBilinearForm g a u (v j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, weilBilinearForm_apply]
    have h0 : (fun y : ℝ ↦ deriv (fun _ : ℝ ↦ (0 : ℂ)) y) = fun _ ↦ 0 := by ext y; simp
    simp [h0]
  | insert j s hj ih =>
    have hvs := isInH1ZeroInterval_sum s v (fun k hk ↦ hv k (Finset.mem_insert_of_mem hk))
    have hsum_eq : (fun x ↦ ∑ k ∈ insert j s, v k x) = v j + fun x ↦ ∑ k ∈ s, v k x := by
      ext x; simp [Finset.sum_insert hj]
    rw [hsum_eq, weilBilinearForm_add_right ha hg hu (hv j (Finset.mem_insert_self j s)) hvs,
      ih (fun k hk ↦ hv k (Finset.mem_insert_of_mem hk)), Finset.sum_insert hj]

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum s f a b fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)),
      ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

/-- Exact quadratic-form matrix identity `Q_W^a(femLift a N c) = c ⬝ᵥ (Q *ᵥ c)`. -/
theorem weilQuadraticForm_femLift {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hg : Continuous g)
    (N : ℕ) (c : Fin (N - 1) → ℝ) :
    weilQuadraticForm g a (femLift a N c) =
      dotProduct c (femStiffnessMatrix g a N *ᵥ c) := by
  let φ : Fin (N - 1) → ℝ → ℂ := fun i x ↦ (femHatFun a N i x : ℂ)
  have hφ : ∀ i : Fin (N - 1), TauCeti.IsInH1ZeroInterval (-a) a (φ i) := fun i ↦ by
    have hi := i.isLt
    exact (isInRealH1Zero_iff a (femHatFun a N i)).mp (isInRealH1Zero_femHatFun ha (by omega) i)
  have hlift_eq : femLift a N c = fun x ↦ ∑ i : Fin (N - 1), ((c i : ℂ) • φ i) x := by
    ext x; rfl
  have hcu : ∀ i : Fin (N - 1), TauCeti.IsInH1ZeroInterval (-a) a ((c i : ℂ) • φ i) := fun i ↦
    (hφ i).const_smul (c i : ℂ)
  have hbi : weilBilinearForm g a (femLift a N c) (femLift a N c) =
      ((dotProduct c (femStiffnessMatrix g a N *ᵥ c) : ℝ) : ℂ) := by
    rw [hlift_eq, weilBilinearForm_sum_left ha hg Finset.univ _ _ (fun i _ ↦ hcu i)
      (isInH1ZeroInterval_sum Finset.univ _ fun j _ ↦ hcu j)]
    simp_rw [weilBilinearForm_sum_right ha hg Finset.univ _ _ (hcu _) (fun j _ ↦ hcu j),
      weilBilinearForm_smul_left, weilBilinearForm_smul_right,
      Complex.star_def, Complex.conj_ofReal]
    dsimp only [φ]
    simp_rw [← realWeilBilinearForm_eq_re]
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum]
    congr 1
    simp only [dotProduct, Matrix.mulVec, femStiffnessMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [weilQuadraticForm_apply, hbi, Complex.ofReal_re]

/-- Exact mass-matrix norm identity `∫ x in (-a)..a, ‖femLift a N c x‖ ^ 2 = c ⬝ᵥ (M *ᵥ c)`. -/
theorem integral_norm_sq_femLift (a : ℝ) (N : ℕ) (c : Fin (N - 1) → ℝ) :
    ∫ x in (-a)..a, ‖femLift a N c x‖ ^ 2 = dotProduct c (femMassMatrix a N *ᵥ c) := by
  have hpt : ∀ x : ℝ, ‖femLift a N c x‖ ^ 2 =
      ∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
        c i * (c j * (femHatFun a N i x * femHatFun a N j x)) := fun x ↦ by
    have hre : femLift a N c x = (((∑ i : Fin (N - 1), c i * femHatFun a N i x : ℝ)) : ℂ) := by
      rw [femLift_apply, Complex.ofReal_sum]
      simp only [Complex.ofReal_mul]
    rw [hre, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hint : ∀ i j : Fin (N - 1),
      IntervalIntegrable (fun x ↦ femHatFun a N i x * femHatFun a N j x) volume (-a) a :=
    fun i j ↦ ((continuous_femHatFun a N i).mul (continuous_femHatFun a N j)).intervalIntegrable
      (-a) a
  simp_rw [hpt]
  rw [intervalIntegral_finset_sum Finset.univ _ (-a) a fun i _ ↦
    intervalIntegrable_finset_sum Finset.univ _ (-a) a fun j _ ↦
      ((hint i j).const_mul _).const_mul _]
  simp only [dotProduct, Matrix.mulVec, femMassMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral_finset_sum Finset.univ _ (-a) a fun j _ ↦
    ((hint i j).const_mul _).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_comm (c j)]

/-- Strict positivity of `∫ x in (-a)..a, ‖femLift a N c x‖ ^ 2` for `c ≠ 0`, `0 < a`, `2 ≤ N`. -/
theorem integral_norm_sq_femLift_pos {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 2 ≤ N)
    {c : Fin (N - 1) → ℝ} (hc : c ≠ 0) :
    0 < ∫ x in (-a)..a, ‖femLift a N c x‖ ^ 2 := by
  rw [integral_norm_sq_femLift]
  have hpos := (posDef_femMassMatrix ha hN).dotProduct_mulVec_pos hc
  simpa only [star_trivial] using hpos

/-- Generalized eigenproblem Rayleigh-quotient identity: if `Q *ᵥ c = lam • (M *ᵥ c)` with
`c ≠ 0`, `0 < a`, `2 ≤ N`, and continuous `g`, then `lam = Q_W^a(femLift a N c) / ‖femLift a N c‖²`.
-/
theorem rayleighQuotient_eq_of_mulVec_eq {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hg : Continuous g) {N : ℕ} (hN : 2 ≤ N) {c : Fin (N - 1) → ℝ} (hc : c ≠ 0)
    {lam : ℝ} (heig : femStiffnessMatrix g a N *ᵥ c = lam • (femMassMatrix a N *ᵥ c)) :
    lam = weilQuadraticForm g a (femLift a N c) /
      ∫ x in (-a)..a, ‖femLift a N c x‖ ^ 2 := by
  have hden_pos : 0 < ∫ x in (-a)..a, ‖femLift a N c x‖ ^ 2 :=
    integral_norm_sq_femLift_pos ha hN hc
  have hnum : weilQuadraticForm g a (femLift a N c) =
      lam * ∫ x in (-a)..a, ‖femLift a N c x‖ ^ 2 := by
    rw [weilQuadraticForm_femLift ha hg N c, heig, dotProduct_smul, smul_eq_mul,
      ← integral_norm_sq_femLift]
  exact (eq_div_iff hden_pos.ne').mpr hnum.symm

end MatricesAndRayleigh

/-! ### Three-Point Richardson Extrapolation and Suzuki Normalization -/

section RichardsonExtrapolation

/-- Three-point `O(h²)`-error Richardson extrapolation on `(h, h/2, h/4)` (ratio `r = 1/4`
in `t = h²`), eliminating the `O(h²)` and `O(h⁴)` error terms. -/
noncomputable def threePointRichardson (f : ℝ → ℝ) (h : ℝ) : ℝ :=
  NumericalAnalysis.richardsonCombine (1 / 4 : ℝ) 3
    (fun t ↦ f (if 0 ≤ h then Real.sqrt t else -Real.sqrt t)) (h ^ 2)

/-- Definitional unfolding of `threePointRichardson`. -/
theorem threePointRichardson_def (f : ℝ → ℝ) (h : ℝ) :
    threePointRichardson f h =
      NumericalAnalysis.richardsonCombine (1 / 4 : ℝ) 3
        (fun t ↦ f (if 0 ≤ h then Real.sqrt t else -Real.sqrt t)) (h ^ 2) := by rfl

/-- Pointwise evaluation of `threePointRichardson`. -/
@[grind =]
theorem threePointRichardson_apply (f : ℝ → ℝ) (h : ℝ) :
    threePointRichardson f h =
      NumericalAnalysis.richardsonCombine (1 / 4 : ℝ) 3
        (fun t ↦ f (if 0 ≤ h then Real.sqrt t else -Real.sqrt t)) (h ^ 2) := by rfl

private lemma signed_sqrt_quarter_pow_mul_sq (h : ℝ) (k : ℕ) :
    (if 0 ≤ h then Real.sqrt ((1 / 4 : ℝ) ^ k * h ^ 2)
      else -Real.sqrt ((1 / 4 : ℝ) ^ k * h ^ 2)) = h / 2 ^ k := by
  have hsq : (1 / 4 : ℝ) ^ k * h ^ 2 = (h / 2 ^ k) ^ 2 := by
    calc
      (1 / 4 : ℝ) ^ k * h ^ 2 = h ^ 2 / (2 ^ 2 : ℝ) ^ k := by
        rw [show (1 / 4 : ℝ) = ((2 ^ 2 : ℝ))⁻¹ by norm_num, inv_pow, div_eq_mul_inv, mul_comm]
      _ = h ^ 2 / (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm 2 k, pow_mul]
      _ = (h / 2 ^ k) ^ 2 := (div_pow h (2 ^ k) 2).symm
  rw [hsq]
  split_ifs with hh
  · exact Real.sqrt_sq (div_nonneg hh (by positivity))
  · push Not at hh
    rw [Real.sqrt_sq_eq_abs, abs_of_neg (div_neg_of_neg_of_pos hh (by positivity)), neg_neg]

private lemma richardsonWeight_quarter_three :
    (fun k : Fin 3 ↦ NumericalAnalysis.richardsonWeight (1 / 4 : ℝ) 3 k) =
      ![1 / 45, -(4 / 9), 64 / 45] := by
  have he0 : (Finset.univ : Finset (Fin 3)).erase ⟨0, by decide⟩ = {1, 2} := by decide
  have he1 : (Finset.univ : Finset (Fin 3)).erase ⟨1, by decide⟩ = {0, 2} := by decide
  have he2 : (Finset.univ : Finset (Fin 3)).erase ⟨2, by decide⟩ = {0, 1} := by decide
  ext k
  fin_cases k
  · rw [NumericalAnalysis.richardsonWeight_def, he0, Finset.prod_pair (by decide)]; norm_num
  · rw [NumericalAnalysis.richardsonWeight_def, he1, Finset.prod_pair (by decide)]; norm_num
  · rw [NumericalAnalysis.richardsonWeight_def, he2, Finset.prod_pair (by decide)]; norm_num

/-- Explicit weight formula `(1/45) f(h) - (4/9) f(h/2) + (64/45) f(h/4)` for
`threePointRichardson`. -/
theorem threePointRichardson_eq (f : ℝ → ℝ) (h : ℝ) :
    threePointRichardson f h =
      (1 / 45 : ℝ) * f h - (4 / 9 : ℝ) * f (h / 2) + (64 / 45 : ℝ) * f (h / 4) := by
  rw [threePointRichardson_def, NumericalAnalysis.richardsonCombine_def]
  simp_rw [signed_sqrt_quarter_pow_mul_sq]
  have hw := richardsonWeight_quarter_three
  have h0 : NumericalAnalysis.richardsonWeight (1 / 4 : ℝ) 3 0 = 1 / 45 := by
    simpa using congrFun hw 0
  have h1 : NumericalAnalysis.richardsonWeight (1 / 4 : ℝ) 3 1 = -(4 / 9) := by
    simpa using congrFun hw 1
  have h2 : NumericalAnalysis.richardsonWeight (1 / 4 : ℝ) 3 2 = 64 / 45 := by
    simpa using congrFun hw 2
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, div_one, h0, h1, h2]
  norm_num
  ring

/-- Sixth-order error cancellation bound for `threePointRichardson`: eliminating `O(h²)` and
`O(h⁴)` terms leaves `|threePointRichardson f h - L| ≤ (17 / 576) * C * |h| ^ 6`. -/
theorem abs_threePointRichardson_sub_le {f : ℝ → ℝ} {L K₁ K₂ C h : ℝ}
    (hbound : ∀ k : Fin 3,
      |f (h / 2 ^ (k : ℕ)) -
          (L + K₁ * (h / 2 ^ (k : ℕ)) ^ 2 + K₂ * (h / 2 ^ (k : ℕ)) ^ 4)| ≤
        C * |h / 2 ^ (k : ℕ)| ^ 6) :
    |threePointRichardson f h - L| ≤ (17 / 576 : ℝ) * C * |h| ^ 6 := by
  let N : ℝ → ℝ := fun t ↦ f (if 0 ≤ h then Real.sqrt t else -Real.sqrt t)
  let K : ℕ → ℝ := fun j ↦ if j = 1 then K₁ else if j = 2 then K₂ else 0
  have hNbound : ∀ k : Fin 3,
      |N ((1 / 4 : ℝ) ^ (k : ℕ) * h ^ 2) -
          (L + ∑ j ∈ Finset.Icc 1 (3 - 1), K j * ((1 / 4 : ℝ) ^ (k : ℕ) * h ^ 2) ^ j)| ≤
        C * |(1 / 4 : ℝ) ^ (k : ℕ) * h ^ 2| ^ 3 := by
    intro k
    have hNval : N ((1 / 4 : ℝ) ^ (k : ℕ) * h ^ 2) = f (h / 2 ^ (k : ℕ)) := by
      dsimp only [N]
      rw [signed_sqrt_quarter_pow_mul_sq]
    have hquarter : (1 / 4 : ℝ) ^ (k : ℕ) * h ^ 2 = (h / 2 ^ (k : ℕ)) ^ 2 := by
      calc
        (1 / 4 : ℝ) ^ (k : ℕ) * h ^ 2 = h ^ 2 / (2 ^ 2 : ℝ) ^ (k : ℕ) := by
          rw [show (1 / 4 : ℝ) = ((2 ^ 2 : ℝ))⁻¹ by norm_num, inv_pow, div_eq_mul_inv, mul_comm]
        _ = h ^ 2 / (2 ^ (k : ℕ)) ^ 2 := by rw [← pow_mul, mul_comm 2 (k : ℕ), pow_mul]
        _ = (h / 2 ^ (k : ℕ)) ^ 2 := (div_pow h (2 ^ (k : ℕ)) 2).symm
    rw [hNval, hquarter]
    have hIcc : ∑ j ∈ Finset.Icc 1 (3 - 1), K j * ((h / 2 ^ (k : ℕ)) ^ 2) ^ j =
        K₁ * (h / 2 ^ (k : ℕ)) ^ 2 + K₂ * (h / 2 ^ (k : ℕ)) ^ 4 := by
      have hset : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
      rw [hset, Finset.sum_pair (by decide)]
      simp only [K, ↓reduceIte, show (2 : ℕ) ≠ 1 by decide, pow_one]
      ring
    have hrhs : |(h / 2 ^ (k : ℕ)) ^ 2| ^ 3 = |h / 2 ^ (k : ℕ)| ^ 6 := by
      rw [abs_pow, ← pow_mul]
    rw [hIcc, hrhs, ← add_assoc]
    exact hbound k
  have hcomb := NumericalAnalysis.abs_richardsonCombine_sub_le (r := (1 / 4 : ℝ)) (m := 3)
    (by omega) (by norm_num) (by norm_num) hNbound
  have hsum_const : (∑ k : Fin 3,
      |NumericalAnalysis.richardsonWeight (1 / 4 : ℝ) 3 k| * ((1 / 4 : ℝ) ^ (k : ℕ)) ^ 3) =
      (17 / 576 : ℝ) := by
    have hw := richardsonWeight_quarter_three
    have h0 : NumericalAnalysis.richardsonWeight (1 / 4 : ℝ) 3 0 = 1 / 45 := by
      simpa using congrFun hw 0
    have h1 : NumericalAnalysis.richardsonWeight (1 / 4 : ℝ) 3 1 = -(4 / 9) := by
      simpa using congrFun hw 1
    have h2 : NumericalAnalysis.richardsonWeight (1 / 4 : ℝ) 3 2 = 64 / 45 := by
      simpa using congrFun hw 2
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h0, h1, h2]
    norm_num
  have hpow6 : |h ^ 2| ^ 3 = |h| ^ 6 := by rw [abs_pow, ← pow_mul]
  rwa [← threePointRichardson_def, hsum_const, hpow6] at hcomb

/-- Three-point dyadic Richardson extrapolation `(1/3) f(h) - 2 f(h/2) + (8/3) f(h/4)`
eliminating `O(h)` and `O(h²)` error terms. -/
noncomputable def dyadicThreePointRichardson (f : ℝ → ℝ) (h : ℝ) : ℝ :=
  NumericalAnalysis.dyadicRichardson 3 f h

/-- Definitional unfolding of `dyadicThreePointRichardson`. -/
theorem dyadicThreePointRichardson_def (f : ℝ → ℝ) (h : ℝ) :
    dyadicThreePointRichardson f h = NumericalAnalysis.dyadicRichardson 3 f h := by rfl

/-- Pointwise evaluation of `dyadicThreePointRichardson`. -/
@[grind =]
theorem dyadicThreePointRichardson_apply (f : ℝ → ℝ) (h : ℝ) :
    dyadicThreePointRichardson f h = NumericalAnalysis.dyadicRichardson 3 f h := by rfl

/-- Explicit weight formula `(1/3) f(h) - 2 f(h/2) + (8/3) f(h/4)` for
`dyadicThreePointRichardson`. -/
theorem dyadicThreePointRichardson_eq (f : ℝ → ℝ) (h : ℝ) :
    dyadicThreePointRichardson f h =
      (1 / 3 : ℝ) * f h - 2 * f (h / 2) + (8 / 3 : ℝ) * f (h / 4) :=
  NumericalAnalysis.dyadicRichardson_three f h

/-- Third-order error cancellation bound for `dyadicThreePointRichardson`: eliminating `O(h)` and
`O(h²)` terms leaves `|dyadicThreePointRichardson f h - L| ≤ (5 / 8) * C * |h| ^ 3`. -/
theorem abs_dyadicThreePointRichardson_sub_le {f : ℝ → ℝ} {L K₁ K₂ C h : ℝ}
    (hbound : ∀ k : Fin 3,
      |f (h / 2 ^ (k : ℕ)) -
          (L + K₁ * (h / 2 ^ (k : ℕ)) + K₂ * (h / 2 ^ (k : ℕ)) ^ 2)| ≤
        C * |h / 2 ^ (k : ℕ)| ^ 3) :
    |dyadicThreePointRichardson f h - L| ≤ (5 / 8 : ℝ) * C * |h| ^ 3 := by
  let K : ℕ → ℝ := fun j ↦ if j = 1 then K₁ else if j = 2 then K₂ else 0
  have hNbound : ∀ k : Fin 3,
      |f ((1 / 2 : ℝ) ^ (k : ℕ) * h) -
          (L + ∑ j ∈ Finset.Icc 1 (3 - 1), K j * ((1 / 2 : ℝ) ^ (k : ℕ) * h) ^ j)| ≤
        C * |(1 / 2 : ℝ) ^ (k : ℕ) * h| ^ 3 := by
    intro k
    have hhalf : (1 / 2 : ℝ) ^ (k : ℕ) * h = h / 2 ^ (k : ℕ) := by
      rw [one_div, inv_pow, div_eq_mul_inv, mul_comm]
    rw [hhalf]
    have hIcc : ∑ j ∈ Finset.Icc 1 (3 - 1), K j * (h / 2 ^ (k : ℕ)) ^ j =
        K₁ * (h / 2 ^ (k : ℕ)) + K₂ * (h / 2 ^ (k : ℕ)) ^ 2 := by
      have hset : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
      rw [hset, Finset.sum_pair (by decide)]
      simp only [K, ↓reduceIte, show (2 : ℕ) ≠ 1 by decide, pow_one]
    rw [hIcc, ← add_assoc]
    exact hbound k
  have hcomb := NumericalAnalysis.abs_richardsonCombine_sub_le (r := (1 / 2 : ℝ)) (m := 3)
    (by omega) (by norm_num) (by norm_num) hNbound
  have hsum_const : (∑ k : Fin 3,
      |NumericalAnalysis.richardsonWeight (1 / 2 : ℝ) 3 k| * ((1 / 2 : ℝ) ^ (k : ℕ)) ^ 3) =
      (5 / 8 : ℝ) := by
    have hw := NumericalAnalysis.dyadicRichardsonWeight_three
    have h0 : NumericalAnalysis.richardsonWeight (1 / 2 : ℝ) 3 0 = 1 / 3 := by
      simpa [NumericalAnalysis.dyadicRichardsonWeight_def] using congrFun hw 0
    have h1 : NumericalAnalysis.richardsonWeight (1 / 2 : ℝ) 3 1 = -2 := by
      simpa [NumericalAnalysis.dyadicRichardsonWeight_def] using congrFun hw 1
    have h2 : NumericalAnalysis.richardsonWeight (1 / 2 : ℝ) 3 2 = 8 / 3 := by
      simpa [NumericalAnalysis.dyadicRichardsonWeight_def] using congrFun hw 2
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h0, h1, h2]
    norm_num
  rw [← NumericalAnalysis.dyadicRichardson_def, ← dyadicThreePointRichardson_def, hsum_const]
    at hcomb
  exact hcomb

/-- Suzuki normalized eigenvalue `μ_k = b_k + log(2π) + γ`. -/
noncomputable def suzukiNormalizedEig (b_k : ℝ) : ℝ :=
  b_k + Real.log (2 * Real.pi) + Real.eulerMascheroniConstant

/-- Definitional unfolding of `suzukiNormalizedEig`. -/
theorem suzukiNormalizedEig_def (b_k : ℝ) :
    suzukiNormalizedEig b_k = b_k + Real.log (2 * Real.pi) + Real.eulerMascheroniConstant := by rfl

/-- Pointwise evaluation of `suzukiNormalizedEig`. -/
@[grind =]
theorem suzukiNormalizedEig_apply (b_k : ℝ) :
    suzukiNormalizedEig b_k = b_k + Real.log (2 * Real.pi) + Real.eulerMascheroniConstant := by rfl

/-- Constant offset `μ_k - b_k = log(2π) + γ` of the Suzuki normalization. -/
theorem suzukiNormalizedEig_sub_b (b_k : ℝ) :
    suzukiNormalizedEig b_k - b_k = Real.log (2 * Real.pi) + Real.eulerMascheroniConstant := by
  rw [suzukiNormalizedEig_def]; ring

end RichardsonExtrapolation

/-! ### Nested Subspaces, Rayleigh–Ritz Monotonicity, Negativity & Refinement Ratio -/

section RayleighRitzAndRefinementRatio

/-- Rayleigh quotient `R_a(v) = Q_W^a(v) / ∫_{-a}^a ‖v(x)‖² dx` on `H₀¹(-a, a; ℂ)`. -/
noncomputable def femRayleighQuotient (g : ℝ → ℝ) (a : ℝ) (v : ℝ → ℂ) : ℝ :=
  weilQuadraticForm g a v / ∫ x in (-a)..a, ‖v x‖ ^ 2

/-- Definitional unfolding of `femRayleighQuotient`. -/
theorem femRayleighQuotient_def (g : ℝ → ℝ) (a : ℝ) (v : ℝ → ℂ) :
    femRayleighQuotient g a v =
      weilQuadraticForm g a v / ∫ x in (-a)..a, ‖v x‖ ^ 2 := by rfl

/-- Pointwise evaluation of `femRayleighQuotient`. -/
@[grind =]
theorem femRayleighQuotient_apply (g : ℝ → ℝ) (a : ℝ) (v : ℝ → ℂ) :
    femRayleighQuotient g a v =
      weilQuadraticForm g a v / ∫ x in (-a)..a, ‖v x‖ ^ 2 := by rfl

/-- Matrix-quotient expression for `femRayleighQuotient g a (femLift a N c)`. -/
theorem femRayleighQuotient_femLift {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hg : Continuous g) (N : ℕ) (c : Fin (N - 1) → ℝ) :
    femRayleighQuotient g a (femLift a N c) =
      dotProduct c (femStiffnessMatrix g a N *ᵥ c) /
        dotProduct c (femMassMatrix a N *ᵥ c) := by
  rw [femRayleighQuotient_apply, weilQuadraticForm_femLift ha hg N c,
    integral_norm_sq_femLift]

/-- Lowest discrete `P₁` Rayleigh–Ritz eigenvalue `λ_{1,h}` on `(-a, a)` with `N` elements. -/
noncomputable def femLowestEig (g : ℝ → ℝ) (a : ℝ) (N : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ c : Fin (N - 1) → ℝ, c ≠ 0 ∧ r = femRayleighQuotient g a (femLift a N c)}

/-- Definitional unfolding of `femLowestEig`. -/
theorem femLowestEig_def (g : ℝ → ℝ) (a : ℝ) (N : ℕ) :
    femLowestEig g a N =
      sInf {r : ℝ | ∃ c : Fin (N - 1) → ℝ, c ≠ 0 ∧
        r = femRayleighQuotient g a (femLift a N c)} := by rfl

/-- Lowest continuous Rayleigh quotient infimum `λ₁` over nonzero functions in `H₀¹(-a, a; ℂ)`.
-/
noncomputable def trueLowestEig (g : ℝ → ℝ) (a : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ v : ℝ → ℂ, TauCeti.IsInH1ZeroInterval (-a) a v ∧
    (0 < ∫ x in (-a)..a, ‖v x‖ ^ 2) ∧ r = femRayleighQuotient g a v}

/-- Definitional unfolding of `trueLowestEig`. -/
theorem trueLowestEig_def (g : ℝ → ℝ) (a : ℝ) :
    trueLowestEig g a =
      sInf {r : ℝ | ∃ v : ℝ → ℂ, TauCeti.IsInH1ZeroInterval (-a) a v ∧
        (0 < ∫ x in (-a)..a, ‖v x‖ ^ 2) ∧ r = femRayleighQuotient g a v} := by rfl

/-- Explicit dyadic `P₁` prolongation operator `(Fin (N - 1) → ℝ) →ₗ[ℝ] (Fin (2 * N - 1) → ℝ)`
mapping coarse interior nodal values to fine interior nodal values. -/
noncomputable def femProlong (N : ℕ) : (Fin (N - 1) → ℝ) →ₗ[ℝ] (Fin (2 * N - 1) → ℝ) where
  toFun c p :=
    if (p.1 + 1) % 2 = 0 then
      (if hj : 1 ≤ (p.1 + 1) / 2 ∧ (p.1 + 1) / 2 ≤ N - 1 then
        c ⟨(p.1 + 1) / 2 - 1, by omega⟩ else 0)
    else
      ((if hj : 1 ≤ (p.1 + 1) / 2 ∧ (p.1 + 1) / 2 ≤ N - 1 then
          c ⟨(p.1 + 1) / 2 - 1, by omega⟩ else 0) +
        (if hj : 1 ≤ (p.1 + 1) / 2 + 1 ∧ (p.1 + 1) / 2 + 1 ≤ N - 1 then
          c ⟨(p.1 + 1) / 2, by omega⟩ else 0)) / 2
  map_add' c₁ c₂ := by
    ext p
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' r c := by
    ext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- Definitional unfolding of `femProlong`. -/
theorem femProlong_def (N : ℕ) (c : Fin (N - 1) → ℝ) (p : Fin (2 * N - 1)) :
    femProlong N c p =
      if (p.1 + 1) % 2 = 0 then
        (if hj : 1 ≤ (p.1 + 1) / 2 ∧ (p.1 + 1) / 2 ≤ N - 1 then
          c ⟨(p.1 + 1) / 2 - 1, by omega⟩ else 0)
      else
        ((if hj : 1 ≤ (p.1 + 1) / 2 ∧ (p.1 + 1) / 2 ≤ N - 1 then
            c ⟨(p.1 + 1) / 2 - 1, by omega⟩ else 0) +
          (if hj : 1 ≤ (p.1 + 1) / 2 + 1 ∧ (p.1 + 1) / 2 + 1 ≤ N - 1 then
            c ⟨(p.1 + 1) / 2, by omega⟩ else 0)) / 2 := by rfl

private lemma hat_prolong_identity (t : ℝ) :
    (1 / 2 : ℝ) * max 0 (1 - |t + 1|) + max 0 (1 - |t|) +
      (1 / 2 : ℝ) * max 0 (1 - |t - 1|) = max 0 (1 - |t| / 2) := by
  rcases le_or_gt t (-2) with h1 | h1
  · rw [abs_of_neg (by linarith), abs_of_neg (by linarith), abs_of_neg (by linarith),
      max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith)]; ring
  · rcases le_or_gt t (-1) with h2 | h2
    · rw [abs_of_nonpos (by linarith), abs_of_neg (by linarith), abs_of_neg (by linarith),
        max_eq_right (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
        max_eq_right (by linarith)]; ring
    · rcases le_or_gt t 0 with h3 | h3
      · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), abs_of_neg (by linarith),
          max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith),
          max_eq_right (by linarith)]; ring
      · rcases le_or_gt t 1 with h4 | h4
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
            abs_of_nonpos (by linarith), max_eq_left (by linarith), max_eq_right (by linarith),
            max_eq_right (by linarith), max_eq_right (by linarith)]; ring
        · rcases le_or_gt t 2 with h5 | h5
          · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
              abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
              max_eq_right (by linarith), max_eq_right (by linarith)]; ring
          · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
              abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
              max_eq_left (by linarith), max_eq_left (by linarith)]; ring

private lemma femHatFun_two_mul {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 2 ≤ N)
    (i : Fin (N - 1)) (x : ℝ) :
    femHatFun a N i x =
      (1 / 2 : ℝ) * femHatFun a (2 * N) ⟨2 * i.1, by have := i.isLt; omega⟩ x +
      femHatFun a (2 * N) ⟨2 * i.1 + 1, by have := i.isLt; omega⟩ x +
      (1 / 2 : ℝ) * femHatFun a (2 * N) ⟨2 * i.1 + 2, by have := i.isLt; omega⟩ x := by
  have hh2 : 0 < femStep a (2 * N) := femStep_pos ha (by omega)
  set h₂ := femStep a (2 * N)
  set t := (x - femNode a N (i.1 + 1)) / h₂
  have hstepN : femStep a N = 2 * h₂ := by
    rw [show h₂ = femStep a (2 * N) from rfl, femStep_def, femStep_def]
    push_cast; ring
  have hnode0 : femNode a (2 * N) (2 * i.1 + 1) = femNode a N (i.1 + 1) - h₂ := by
    rw [show h₂ = femStep a (2 * N) from rfl, femNode_def, femNode_def, hstepN]
    push_cast; ring
  have hnode1 : femNode a (2 * N) (2 * i.1 + 2) = femNode a N (i.1 + 1) := by
    rw [femNode_def, femNode_def, hstepN]
    push_cast; ring
  have hnode2 : femNode a (2 * N) (2 * i.1 + 3) = femNode a N (i.1 + 1) + h₂ := by
    rw [show h₂ = femStep a (2 * N) from rfl, femNode_def, femNode_def, hstepN]
    push_cast; ring
  have hq0 : |x - femNode a (2 * N) (2 * i.1 + 1)| / h₂ = |t + 1| := by
    rw [show t + 1 = (x - femNode a (2 * N) (2 * i.1 + 1)) / h₂ by
        dsimp [t]; rw [hnode0]; field_simp [hh2.ne']; ring,
      abs_div, abs_of_pos hh2]
  have hq1 : |x - femNode a (2 * N) (2 * i.1 + 2)| / h₂ = |t| := by
    rw [show t = (x - femNode a (2 * N) (2 * i.1 + 2)) / h₂ by
        dsimp [t]; rw [hnode1],
      abs_div, abs_of_pos hh2]
  have hq2 : |x - femNode a (2 * N) (2 * i.1 + 3)| / h₂ = |t - 1| := by
    rw [show t - 1 = (x - femNode a (2 * N) (2 * i.1 + 3)) / h₂ by
        dsimp [t]; rw [hnode2]; field_simp [hh2.ne']; ring,
      abs_div, abs_of_pos hh2]
  have hqN : |x - femNode a N (i.1 + 1)| / femStep a N = |t| / 2 := by
    rw [hstepN, ← abs_of_pos hh2, ← abs_of_pos (two_pos : (0 : ℝ) < 2), ← abs_mul,
      ← abs_div, ← abs_div]
    congr 1
    dsimp only [t]
    ring
  simp only [femHatFun_apply, Real.hatBasisFun_def, ← femNode_eq_uniformMeshNode,
    ← femStep_eq_uniformMeshStep]
  change max 0 (1 - |x - femNode a N (i.1 + 1)| / femStep a N) =
    (1 / 2 : ℝ) * max 0 (1 - |x - femNode a (2 * N) (2 * i.1 + 1)| / h₂) +
      max 0 (1 - |x - femNode a (2 * N) (2 * i.1 + 2)| / h₂) +
      (1 / 2 : ℝ) * max 0 (1 - |x - femNode a (2 * N) (2 * i.1 + 3)| / h₂)
  rw [hq0, hq1, hq2, hqN]
  exact (hat_prolong_identity t).symm

private lemma femProlong_term (N : ℕ) (i : Fin (N - 1)) (m : ℕ) :
    (if hm : 1 ≤ m ∧ m ≤ N - 1 then
      (Pi.single i (1 : ℝ) : Fin (N - 1) → ℝ) ⟨m - 1, by omega⟩ else 0) =
      if m = i.1 + 1 then (1 : ℝ) else 0 := by
  by_cases hm : 1 ≤ m ∧ m ≤ N - 1
  · rw [dite_eq_left hm]
    by_cases hmi : m = i.1 + 1
    · have heq : (⟨m - 1, by omega⟩ : Fin (N - 1)) = i := Fin.ext (by dsimp; omega)
      rw [heq, Pi.single_eq_same]
      simp only [hmi, ↓reduceIte]
    · have hne : (⟨m - 1, by omega⟩ : Fin (N - 1)) ≠ i := fun h ↦
        hmi (by have := congrArg Fin.val h; dsimp at this; omega)
      simp only [hmi, ↓reduceIte, Pi.single_eq_of_ne hne]
  · have hmi : m ≠ i.1 + 1 := by have := i.isLt; omega
    rw [dite_eq_right fun h ↦ (hm h).elim]
    simp only [hmi, ↓reduceIte]

private lemma femProlong_term_succ (N : ℕ) (i : Fin (N - 1)) (k : ℕ) :
    (if hm : 1 ≤ k + 1 ∧ k + 1 ≤ N - 1 then
      (Pi.single i (1 : ℝ) : Fin (N - 1) → ℝ) ⟨k, by omega⟩ else 0) =
      if k + 1 = i.1 + 1 then (1 : ℝ) else 0 :=
  femProlong_term N i (k + 1)

private lemma femProlong_single (N : ℕ) (i : Fin (N - 1)) (p : Fin (2 * N - 1)) :
    femProlong N (Pi.single i 1) p =
      (if p.1 = 2 * i.1 then (1 / 2 : ℝ) else 0) +
      (if p.1 = 2 * i.1 + 1 then (1 : ℝ) else 0) +
      (if p.1 = 2 * i.1 + 2 then (1 / 2 : ℝ) else 0) := by
  rw [femProlong_def, femProlong_term N i ((p.1 + 1) / 2),
    femProlong_term_succ N i ((p.1 + 1) / 2)]
  rcases Nat.mod_two_eq_zero_or_one (p.1 + 1) with hmod | hmod
  · have hn0 : p.1 ≠ 2 * i.1 := by omega
    have hn2 : p.1 ≠ 2 * i.1 + 2 := by omega
    have hiff : (p.1 + 1) / 2 = i.1 + 1 ↔ p.1 = 2 * i.1 + 1 := by omega
    simp only [hmod, ↓reduceIte, hn0, hn2, hiff]
    split_ifs <;> norm_num
  · have hn1 : p.1 ≠ 2 * i.1 + 1 := by omega
    have hiff1 : (p.1 + 1) / 2 = i.1 + 1 ↔ p.1 = 2 * i.1 + 2 := by omega
    have hiff2 : (p.1 + 1) / 2 + 1 = i.1 + 1 ↔ p.1 = 2 * i.1 := by omega
    simp only [hmod, one_ne_zero, ↓reduceIte, hn1, hiff1, hiff2]
    split_ifs <;> norm_num

/-- Exact pointwise nesting identity `femLift a (2 * N) (femProlong N c) x = femLift a N c x`
for `0 < a` and `2 ≤ N`. -/
theorem femLift_femProlong {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 2 ≤ N)
    (c : Fin (N - 1) → ℝ) (x : ℝ) :
    femLift a (2 * N) (femProlong N c) x = femLift a N c x := by
  have hc_sum : c = ∑ i : Fin (N - 1), c i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  have hL : femLift a (2 * N) (femProlong N c) x =
      ∑ i : Fin (N - 1), (c i : ℂ) * femLift a (2 * N) (femProlong N (Pi.single i 1)) x := by
    conv_lhs => rw [hc_sum, map_sum, map_sum]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, Pi.smul_apply, Complex.real_smul]
  have hR : femLift a N c x =
      ∑ i : Fin (N - 1), (c i : ℂ) * femLift a N (Pi.single i 1) x := by
    conv_lhs => rw [hc_sum, map_sum]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Pi.smul_apply, Complex.real_smul]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have hi := i.isLt
  let i0 : Fin (2 * N - 1) := ⟨2 * i.1, by omega⟩
  let i1 : Fin (2 * N - 1) := ⟨2 * i.1 + 1, by omega⟩
  let i2 : Fin (2 * N - 1) := ⟨2 * i.1 + 2, by omega⟩
  have hLHS : femLift a (2 * N) (femProlong N (Pi.single i 1)) x =
      (((1 / 2 : ℝ) * femHatFun a (2 * N) i0 x + femHatFun a (2 * N) i1 x +
        (1 / 2 : ℝ) * femHatFun a (2 * N) i2 x : ℝ) : ℂ) := by
    rw [femLift_apply]
    simp_rw [femProlong_single, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
    have hs0 : (∑ p : Fin (2 * N - 1),
        ((if p.1 = 2 * i.1 then (1 / 2 : ℝ) else 0 : ℝ) : ℂ) *
          (femHatFun a (2 * N) p x : ℂ)) =
        (((1 / 2 : ℝ) * femHatFun a (2 * N) i0 x : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single i0]
      · simp [i0]
      · intro p _ hp
        have hp' : p.1 ≠ 2 * i.1 := fun h ↦ hp (Fin.ext h)
        simp [hp']
      · intro h; exact (h (Finset.mem_univ i0)).elim
    have hs1 : (∑ p : Fin (2 * N - 1),
        ((if p.1 = 2 * i.1 + 1 then (1 : ℝ) else 0 : ℝ) : ℂ) *
          (femHatFun a (2 * N) p x : ℂ)) =
        (femHatFun a (2 * N) i1 x : ℂ) := by
      rw [Finset.sum_eq_single i1]
      · simp [i1]
      · intro p _ hp
        have hp' : p.1 ≠ 2 * i.1 + 1 := fun h ↦ hp (Fin.ext h)
        simp [hp']
      · intro h; exact (h (Finset.mem_univ i1)).elim
    have hs2 : (∑ p : Fin (2 * N - 1),
        ((if p.1 = 2 * i.1 + 2 then (1 / 2 : ℝ) else 0 : ℝ) : ℂ) *
          (femHatFun a (2 * N) p x : ℂ)) =
        (((1 / 2 : ℝ) * femHatFun a (2 * N) i2 x : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single i2]
      · simp [i2]
      · intro p _ hp
        have hp' : p.1 ≠ 2 * i.1 + 2 := fun h ↦ hp (Fin.ext h)
        simp [hp']
      · intro h; exact (h (Finset.mem_univ i2)).elim
    rw [hs0, hs1, hs2]
  have hRHS : femLift a N (Pi.single i 1) x = (femHatFun a N i x : ℂ) := by
    rw [femLift_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact (h (Finset.mem_univ i)).elim
  rw [hLHS, hRHS, femHatFun_two_mul ha hN i x]

private lemma femRayleighSet_nonempty {N : ℕ} (hN : 2 ≤ N) (g : ℝ → ℝ) (a : ℝ) :
    {r : ℝ | ∃ c : Fin (N - 1) → ℝ, c ≠ 0 ∧
      r = femRayleighQuotient g a (femLift a N c)}.Nonempty := by
  let i₀ : Fin (N - 1) := ⟨0, by omega⟩
  let c₀ : Fin (N - 1) → ℝ := Pi.single i₀ 1
  have hc₀ : c₀ ≠ 0 := fun h ↦ by
    have := congrFun h i₀
    simp [c₀] at this
  exact ⟨femRayleighQuotient g a (femLift a N c₀), c₀, hc₀, rfl⟩

/-- Lower boundedness of the discrete Rayleigh quotient set on `H₀¹(-a, a)` via compactness of the
`M`-unit sphere `{c | c ⬝ᵥ (M *ᵥ c) = 1}`. -/
theorem bddBelow_femRayleighQuotient {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hg : Continuous g) {N : ℕ} (hN : 2 ≤ N) :
    BddBelow {r : ℝ | ∃ c : Fin (N - 1) → ℝ, c ≠ 0 ∧
      r = femRayleighQuotient g a (femLift a N c)} := by
  let qM : (Fin (N - 1) → ℝ) → ℝ := fun u ↦ dotProduct u (femMassMatrix a N *ᵥ u)
  let qQ : (Fin (N - 1) → ℝ) → ℝ := fun u ↦ dotProduct u (femStiffnessMatrix g a N *ᵥ u)
  have hqM_cont : Continuous qM := by
    simp only [qM, dotProduct, Matrix.mulVec]
    fun_prop
  have hqQ_cont : Continuous qQ := by
    simp only [qQ, dotProduct, Matrix.mulVec]
    fun_prop
  let sphereM : Set (Fin (N - 1) → ℝ) := qM ⁻¹' {1}
  have hClosed : IsClosed sphereM := isClosed_singleton.preimage hqM_cont
  have hh_pos : 0 < femStep a N := femStep_pos ha (by omega)
  have hBounded : Bornology.IsBounded sphereM := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin (N - 1) → ℝ))
      (r := Real.sqrt (3 / femStep a N))).subset fun u hu ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hu1 : dotProduct u (femMassMatrix a N *ᵥ u) = 1 := hu
    have hcastN : (((N - 1 : ℕ) : ℝ) + 1) = (N : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega)
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlower : (femStep a N / 3) * dotProduct u u ≤ 1 := by
      have htrid := Matrix.two_mul_dotProduct_le_massTridiag (N - 1) u
      have hscale : dotProduct u (femMassMatrix a N *ᵥ u) =
          (femStep a N / 6) * dotProduct u (Matrix.massTridiag (N - 1) *ᵥ u) := by
        rw [femMassMatrix_eq_smul_poissonP1Mass ha hN, Matrix.smul_mulVec, dotProduct_smul,
          smul_eq_mul]
        have hP : Matrix.poissonP1Mass (N - 1) =
            (1 / (6 * (((N - 1 : ℕ) : ℝ) + 1))) • Matrix.massTridiag (N - 1) := by
          ext i j; simp [Matrix.poissonP1Mass_apply]
        rw [hP, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hcastN, femStep_def]
        field_simp [hNne]
      rw [← hu1, hscale]
      linarith [mul_le_mul_of_nonneg_left htrid (by positivity : 0 ≤ femStep a N / 6)]
    have hdot_le : dotProduct u u ≤ 3 / femStep a N := by
      rw [le_div_iff₀ hh_pos]
      linarith
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    have hi_sq : u i ^ 2 ≤ dotProduct u u := by
      rw [dotProduct]
      simpa only [sq] using Finset.single_le_sum (f := fun j ↦ u j * u j)
        (fun j _ ↦ mul_self_nonneg (u j)) (Finset.mem_univ i)
    exact Real.abs_le_sqrt (hi_sq.trans hdot_le)
  have hCompact : IsCompact sphereM :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨hClosed, hBounded⟩
  have hSub : {r : ℝ | ∃ c : Fin (N - 1) → ℝ, c ≠ 0 ∧
      r = femRayleighQuotient g a (femLift a N c)} ⊆ qQ '' sphereM := by
    rintro r ⟨c, hc, rfl⟩
    have hm_pos : 0 < qM c := by
      simpa only [qM, star_trivial] using (posDef_femMassMatrix ha hN).dotProduct_mulVec_pos hc
    let u : Fin (N - 1) → ℝ := (Real.sqrt (qM c))⁻¹ • c
    refine ⟨u, ?_, ?_⟩
    · change qM u = 1
      dsimp only [qM, u]
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hm_pos.le, inv_mul_cancel₀ hm_pos.ne']
    · rw [femRayleighQuotient_femLift ha hg N c]
      dsimp only [qQ, qM, u]
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hm_pos.le, inv_mul_eq_div]
  exact (hCompact.image hqQ_cont).bddBelow.mono hSub

/-- Dyadic Rayleigh–Ritz monotonicity `femLowestEig g a (2 * N) ≤ femLowestEig g a N` for
`0 < a`, `2 ≤ N`, and continuous `g`. -/
theorem femLowestEig_two_mul_le {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hg : Continuous g) {N : ℕ} (hN : 2 ≤ N) :
    femLowestEig g a (2 * N) ≤ femLowestEig g a N := by
  rw [femLowestEig_def, femLowestEig_def]
  refine csInf_le_csInf (bddBelow_femRayleighQuotient ha hg (by omega))
    (femRayleighSet_nonempty hN g a) ?_
  rintro r ⟨c, hc, rfl⟩
  refine ⟨femProlong N c, fun h0 ↦ hc (femLift_injective ha hN ?_), ?_⟩
  · ext x
    rw [← femLift_femProlong ha hN c x, h0, map_zero, map_zero]
  · congr 1
    ext x
    exact (femLift_femProlong ha hN c x).symm

/-- Variational upper bound `trueLowestEig g a ≤ femLowestEig g a N` whenever the Weil quadratic
form is semibounded below on `H₀¹(-a, a; ℂ)`. -/
theorem trueLowestEig_le_femLowestEig {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 2 ≤ N)
    (hsemibdd : ∃ γ : ℝ, ∀ v : ℝ → ℂ, TauCeti.IsInH1ZeroInterval (-a) a v →
      γ * (∫ x in (-a)..a, ‖v x‖ ^ 2) ≤ weilQuadraticForm g a v) :
    trueLowestEig g a ≤ femLowestEig g a N := by
  obtain ⟨γ, hγ⟩ := hsemibdd
  rw [trueLowestEig_def, femLowestEig_def]
  refine csInf_le_csInf ⟨γ, ?_⟩ (femRayleighSet_nonempty hN g a) ?_
  · rintro r ⟨v, hv, hnorm, rfl⟩
    rw [femRayleighQuotient_apply, le_div_iff₀ hnorm]
    exact hγ v hv
  · rintro r ⟨c, hc, rfl⟩
    exact ⟨femLift a N c, isInH1Zero_femLift ha hN c,
      integral_norm_sq_femLift_pos ha hN hc, rfl⟩

/-- Negativity certificate: if `femLowestEig g a N < 0` (`0 < a`, `2 ≤ N`, continuous `g`), then
there exists `v ∈ H₀¹(-a, a; ℂ)` with `0 < ∫_{-a}^a ‖v(x)‖² dx` and `Q_W^a(v) < 0`. -/
theorem exists_weilQuadraticForm_neg_of_femLowestEig_neg {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hg : Continuous g) {N : ℕ} (hN : 2 ≤ N) (hneg : femLowestEig g a N < 0) :
    ∃ v : ℝ → ℂ, TauCeti.IsInH1ZeroInterval (-a) a v ∧
      (0 < ∫ x in (-a)..a, ‖v x‖ ^ 2) ∧ weilQuadraticForm g a v < 0 := by
  rw [femLowestEig_def] at hneg
  obtain ⟨r, ⟨c, hc, rfl⟩, hr⟩ :=
    (csInf_lt_iff (bddBelow_femRayleighQuotient ha hg hN)
      (femRayleighSet_nonempty hN g a)).mp hneg
  have hnorm : 0 < ∫ x in (-a)..a, ‖femLift a N c x‖ ^ 2 :=
    integral_norm_sq_femLift_pos ha hN hc
  rw [femRayleighQuotient_apply, div_neg_iff] at hr
  refine ⟨femLift a N c, isInH1Zero_femLift ha hN c, hnorm, ?_⟩
  rcases hr with ⟨_, hden⟩ | ⟨hnum, _⟩
  · exact (lt_irrefl 0 (hnorm.trans hden)).elim
  · exact hnum

/-- Negativity of the continuous lowest eigenvalue `trueLowestEig g a < 0` implied by
`femLowestEig g a N < 0` under semiboundedness. -/
theorem trueLowestEig_neg_of_femLowestEig_neg {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    {N : ℕ} (hN : 2 ≤ N)
    (hsemibdd : ∃ γ : ℝ, ∀ v : ℝ → ℂ, TauCeti.IsInH1ZeroInterval (-a) a v →
      γ * (∫ x in (-a)..a, ‖v x‖ ^ 2) ≤ weilQuadraticForm g a v)
    (hneg : femLowestEig g a N < 0) :
    trueLowestEig g a < 0 :=
  (trueLowestEig_le_femLowestEig ha hN hsemibdd).trans_lt hneg

/-- Dyadic eigenvalue refinement ratio `λ_{1,h} / λ_{1,h/2}` comparing `N` and `2 * N` cells. -/
noncomputable def refinementRatio (g : ℝ → ℝ) (a : ℝ) (N : ℕ) : ℝ :=
  femLowestEig g a N / femLowestEig g a (2 * N)

/-- Definitional unfolding of `refinementRatio`. -/
theorem refinementRatio_def (g : ℝ → ℝ) (a : ℝ) (N : ℕ) :
    refinementRatio g a N = femLowestEig g a N / femLowestEig g a (2 * N) := by rfl

/-- Pointwise evaluation of `refinementRatio`. -/
@[grind =]
theorem refinementRatio_apply (g : ℝ → ℝ) (a : ℝ) (N : ℕ) :
    refinementRatio g a N = femLowestEig g a N / femLowestEig g a (2 * N) := by rfl

private lemma tendsto_ratio_one_aux {f : ℕ → ℝ} {a lam_star : ℝ} (hlam : 0 < lam_star)
    (hO : (fun N : ℕ ↦ f N - lam_star) =O[Filter.atTop] (fun N : ℕ ↦ femStep a N ^ 2)) :
    Filter.Tendsto (fun N ↦ f N / f (2 * N)) Filter.atTop (𝓝 1) := by
  have hinv : Filter.Tendsto (fun N : ℕ ↦ femStep a N ^ 2) Filter.atTop (𝓝 0) := by
    simp only [femStep_def]
    simpa [div_eq_mul_inv] using
      ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_mul (2 * a)).pow 2
  have hf : Filter.Tendsto f Filter.atTop (𝓝 lam_star) := by
    simpa only [sub_add_cancel, zero_add] using (hO.trans_tendsto hinv).add_const lam_star
  have htwo : Filter.Tendsto (fun N : ℕ ↦ 2 * N) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hf2 : Filter.Tendsto (fun N ↦ f (2 * N)) Filter.atTop (𝓝 lam_star) := hf.comp htwo
  have hdiv : Filter.Tendsto (f / fun N ↦ f (2 * N)) Filter.atTop (𝓝 1) := by
    simpa only [div_self hlam.ne'] using hf.div hf2 hlam.ne'
  exact hdiv

/-- Genuine positive-eigenvalue regime: if `femLowestEig g a N - lam_star = O(femStep a N ^ 2)`
with `0 < lam_star`, then `refinementRatio g a N → 1` as `N → ∞`. -/
theorem tendsto_refinementRatio_one_of_pos {g : ℝ → ℝ} {a lam_star : ℝ}
    (hlam : 0 < lam_star)
    (hO : (fun N : ℕ ↦ femLowestEig g a N - lam_star) =O[Filter.atTop]
      (fun N : ℕ ↦ femStep a N ^ 2)) :
    Filter.Tendsto (refinementRatio g a) Filter.atTop (𝓝 1) :=
  tendsto_ratio_one_aux hlam hO

private lemma tendsto_ratio_four_aux {f : ℕ → ℝ} {a c : ℝ} (ha : 0 < a) (hc : c ≠ 0)
    (ho : (fun N : ℕ ↦ f N - c * femStep a N ^ 2) =o[Filter.atTop]
      (fun N : ℕ ↦ femStep a N ^ 2)) :
    Filter.Tendsto (fun N ↦ f N / f (2 * N)) Filter.atTop (𝓝 4) := by
  set K : ℝ := c * (2 * a) ^ 2
  have hK : K ≠ 0 := mul_ne_zero hc (pow_ne_zero 2 (mul_ne_zero two_ne_zero ha.ne'))
  let q : ℕ → ℝ := fun N ↦ f N / (c * femStep a N ^ 2)
  have hq_sub : Filter.Tendsto (fun N : ℕ ↦ q N - 1) Filter.atTop (𝓝 0) := by
    have hdivK := ho.tendsto_div_nhds_zero.div_const c
    rw [zero_div] at hdivK
    refine hdivK.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hstep : femStep a N ≠ 0 := (femStep_pos ha hN).ne'
    dsimp [q]; field_simp [hc, hstep]
  have hq : Filter.Tendsto q Filter.atTop (𝓝 1) := by
    simpa only [sub_add_cancel, zero_add] using hq_sub.add_const 1
  have htwo : Filter.Tendsto (fun N : ℕ ↦ 2 * N) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hlim : Filter.Tendsto (fun N : ℕ ↦ 4 * (q N / q (2 * N))) Filter.atTop (𝓝 4) := by
    simpa using (hq.div (hq.comp htwo) one_ne_zero).const_mul 4
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  dsimp [q, femStep]; push_cast
  field_simp [hc, ha.ne', hNpos.ne']; ring

/-- Spurious `O(h²)` zero-eigenvalue regime: if `0 < a`, `c ≠ 0`, and
`femLowestEig g a N - c * femStep a N ^ 2 = o(femStep a N ^ 2)`, then
`refinementRatio g a N → 4` as `N → ∞`. -/
theorem tendsto_refinementRatio_four_of_hSq {g : ℝ → ℝ} {a c : ℝ}
    (ha : 0 < a) (hc : c ≠ 0)
    (ho : (fun N : ℕ ↦ femLowestEig g a N - c * femStep a N ^ 2) =o[Filter.atTop]
      (fun N : ℕ ↦ femStep a N ^ 2)) :
    Filter.Tendsto (refinementRatio g a) Filter.atTop (𝓝 4) :=
  tendsto_ratio_four_aux ha hc ho

end RayleighRitzAndRefinementRatio

end Papers.arxiv_2607_24830
