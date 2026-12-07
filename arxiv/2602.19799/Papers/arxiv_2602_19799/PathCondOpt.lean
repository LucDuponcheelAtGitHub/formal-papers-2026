module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Lebeurrier, Titouan Vayer, Rémi
   Gribonval, "Path-conditioned training: a principled way to rescale ReLU neural networks",
   arXiv:2602.19799 (v1), https://arxiv.org/abs/2602.19799. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2602_19799.BregmanDivergence
public import Papers.arxiv_2602_19799.PathLifting

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Path-Conditioning Optimization: Equivalence, Strict Convexity, Coercivity, and Existence

This module formalizes the DAG specialization of Proposition F.1 (`prop:equiv_convex_problem`),
the signed parameter-neuron incidence matrix `B` and exponential rewriting of the path-conditioning
problem (`lemma:rewriting`), the structural rank deficiency of the path-lifting Jacobian for DAGs
with hidden neurons, the non-containment `1 ∉ span(B)` (`lemma:notinB`), convexity and strict
convexity of the path-conditioning objective `pathCondObj`, coercivity (`lemma:coercive_property`,
with the required injectivity hypothesis `Function.Injective B.mulVec`), existence and uniqueness
of the global minimizer (`lemma:existence_solution`), and the constant-diagonal triviality theorem
(`prop:constant-diagonal`) from Arthur Lebeurrier, Titouan Vayer, and Rémi Gribonval,
*Path-conditioned training: a principled way to rescale ReLU neural networks*
(`arXiv:2602.19799v2`), all proved under standard Lean axioms.

## Main declarations

- **Signed incidence matrix & exponential parameterization (`lemma:rewriting`)**:
  `dagIncidenceMatrix`, `dagIncidenceMatrix_def`, `dagIncidenceMatrix_apply`,
  `dagIncidenceMatrix_of_mem_inParamSet`, `dagIncidenceMatrix_of_mem_outParamSet`,
  `dagIncidenceMatrix_of_mem_otherParamSet`, `dagIncidenceMatrix_inr`,
  `dagIncidenceMatrix_mulVec_apply_inr`, `dagIncidenceMatrix_mulVec_injective`,
  `exp_dagIncidenceMatrix_mulVec_eq_prod`, `mem_admissibleRescalingSet_iff_exists_exp_mulVec`,
  `rescalingMatrixSet_eq_exp_mulVec`.
- **DAG specialization of Proposition F.1 & rank deficiency**:
  `admissibleRescalingSet_pos`, `admissibleRescalingSet_inv_sq_iff`, `posSemidef_dagPathKernel`,
  `dag_logdetPlusDiv_pathKernel_eq_gram`, `dag_logdetPlusDiv_scaled_gram_eq`,
  `dag_min_logdetPlusDiv_iff_min_reduced`, `rank_pathLiftJacobian_lt_card`.
- **Path-conditioning objective & optimization equivalence (`eq:optim_with_bz_2`)**:
  `pathCondObj`, `pathCondObj_def`, `pathCondObj_zero`, `pathCondObj_eq_logSumExp`,
  `pathCondObj_continuous`, `min_pathCondObj_iff_min_reduced`,
  `minimizer_logDetDiv_of_pathCondObj_minimizer`.
- **Non-containment, strict convexity, coercivity, existence, & constant diagonal**:
  `notMem_range_mulVec_one`, `pathCondObj_convexOn`, `pathCondObj_strictConvexOn`,
  `pathCondObj_linear_lower_bound`, `pathCondObj_coercive`,
  `existsUnique_minimizer_pathCondObj`, `existsUnique_minimizer_dag_pathCondObj`,
  `constant_diagonal_unique_minimizer_general`, `constant_diagonal_unique_minimizer`.

## Source correspondence

- `new_file.tex`:
  - `prop:equiv_convex_problem` (lines 1379–1456, Appendix F): `admissibleRescalingSet_pos`,
    `admissibleRescalingSet_inv_sq_iff`, `posSemidef_dagPathKernel`,
    `dag_logdetPlusDiv_pathKernel_eq_gram`, `dag_logdetPlusDiv_scaled_gram_eq`,
    `dag_min_logdetPlusDiv_iff_min_reduced`, `minimizer_logDetDiv_of_pathCondObj_minimizer`.
  - `lemma:rewriting`, `eq:def_B`, `eq:optim_with_bz_2` (lines 1460–1527, Appendix F):
    `dagIncidenceMatrix`, `mem_admissibleRescalingSet_iff_exists_exp_mulVec`,
    `rescalingMatrixSet_eq_exp_mulVec`, `pathCondObj`, `min_pathCondObj_iff_min_reduced`.
  - `lemma:coercive_property` (lines 1529–1566, Appendix F): `pathCondObj_linear_lower_bound`,
    `pathCondObj_coercive`.
  - `lemma:notinB` (lines 1568–1576, Appendix F): `notMem_range_mulVec_one`.
  - `lemma:existence_solution` (lines 1579–1587, Appendix F): `pathCondObj_convexOn`,
    `pathCondObj_strictConvexOn`, `existsUnique_minimizer_pathCondObj`,
    `existsUnique_minimizer_dag_pathCondObj`.
  - `prop:constant-diagonal` (lines 815–817, 1848–1874, Appendix J):
    `constant_diagonal_unique_minimizer_general`, `constant_diagonal_unique_minimizer`.

## Formalization Notes

- In `lemma:coercive_property` (lines 1529–1566), for an abstract matrix $B \neq 0$ with
  $\mathbf{1} \notin \mathrm{span}(B)$, coercivity of $F(u)$ additionally requires
  $\ker(B) = \{0\}$ (`Function.Injective B.mulVec`, which holds automatically for every DAG
  incidence matrix via `dagIncidenceMatrix_mulVec_injective`); see `README.md#formalization-notes`
  and
  `InitializationRegimes.lean` for a genuine counterexample when $\ker(B) \neq \{0\}$.
- In the proof of `prop:constant-diagonal` (lines 1865–1872), the exact minimum value of $F(u)$
  when $g = \alpha \mathbf{1}$ is $p \log(p \alpha)$ rather than $p \log \alpha$, achieved
  uniquely at $u = 0$ (`constant_diagonal_unique_minimizer`).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_19799

open Finset Function Matrix PaperLib
open scoped BigOperators

/-! ### 1. Signed Incidence Matrix `B` and Exponential Parameterization (`lemma:rewriting`) -/

section IncidenceMatrix

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

/-- The signed parameter-neuron incidence matrix `B ∈ ℝ^{DagParam G × HiddenNeuron G}` with
entry `(i, h)` equal to `-1` if `i ∈ inParamSet G h`, `1` if `i ∈ outParamSet G h`, and `0`
otherwise (`eq:def_B`). -/
def dagIncidenceMatrix : Matrix (DagParam G) (HiddenNeuron G) ℝ :=
  fun i h ↦ if i ∈ inParamSet G h then -1 else if i ∈ outParamSet G h then 1 else 0

/-- Definitional unfolding of `dagIncidenceMatrix`. -/
theorem dagIncidenceMatrix_def :
    dagIncidenceMatrix G =
      fun i h ↦ if i ∈ inParamSet G h then -1 else if i ∈ outParamSet G h then 1 else 0 := by
  rfl

/-- Pointwise evaluation formula for `dagIncidenceMatrix`. -/
theorem dagIncidenceMatrix_apply (i : DagParam G) (h : HiddenNeuron G) :
    dagIncidenceMatrix G i h =
      if i ∈ inParamSet G h then -1 else if i ∈ outParamSet G h then 1 else 0 := by
  rfl

/-- Entry of `dagIncidenceMatrix` on an incoming parameter of hidden neuron `h`. -/
@[simp] theorem dagIncidenceMatrix_of_mem_inParamSet {h : HiddenNeuron G} {i : DagParam G}
    (hi : i ∈ inParamSet G h) : dagIncidenceMatrix G i h = -1 := by
  rw [dagIncidenceMatrix_apply]
  simp [hi]

/-- Entry of `dagIncidenceMatrix` on an outgoing parameter of hidden neuron `h` in an acyclic
DAG. -/
@[simp] theorem dagIncidenceMatrix_of_mem_outParamSet (hG : G.IsAcyclic) {h : HiddenNeuron G}
    {i : DagParam G} (hi : i ∈ outParamSet G h) : dagIncidenceMatrix G i h = 1 := by
  have hnot : i ∉ inParamSet G h :=
    Finset.disjoint_right.mp (inParamSet_disjoint_outParamSet G hG h) hi
  rw [dagIncidenceMatrix_apply]
  simp [hnot, hi]

/-- Entry of `dagIncidenceMatrix` on a parameter unrelated to hidden neuron `h`. -/
@[simp] theorem dagIncidenceMatrix_of_mem_otherParamSet {h : HiddenNeuron G} {i : DagParam G}
    (hi : i ∈ otherParamSet G h) : dagIncidenceMatrix G i h = 0 := by
  obtain ⟨h1, h2⟩ := (mem_otherParamSet_iff G).mp hi
  rw [dagIncidenceMatrix_apply]
  simp [h1, h2]

/-- Entry of `dagIncidenceMatrix` on a hidden bias parameter `Sum.inr h'`. -/
@[simp] theorem dagIncidenceMatrix_inr (h' h : HiddenNeuron G) :
    dagIncidenceMatrix G (Sum.inr h') h = if h' = h then -1 else 0 := by
  rw [dagIncidenceMatrix_apply]
  by_cases heq : h' = h
  · subst heq
    have hin : Sum.inr h' ∈ inParamSet G h' := (mem_inParamSet_inr G).mpr rfl
    simp [hin]
  · have hnot_in : Sum.inr h' ∉ inParamSet G h := by
      rw [mem_inParamSet_inr]; exact heq
    simp [heq, hnot_in, notMem_outParamSet_inr]

/-- Applying `dagIncidenceMatrix G` to `u` at the hidden bias `Sum.inr h` yields `-u h`. -/
@[simp] theorem dagIncidenceMatrix_mulVec_apply_inr (u : HiddenNeuron G → ℝ)
    (h : HiddenNeuron G) : (dagIncidenceMatrix G *ᵥ u) (Sum.inr h) = -u h := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ h' : HiddenNeuron G,
      dagIncidenceMatrix G (Sum.inr h) h' * u h' = if h = h' then -u h' else 0 := by
    intro h'
    rw [dagIncidenceMatrix_inr]
    split_ifs <;> ring
  simp_rw [hterm]
  rw [Finset.sum_eq_single h]
  · simp
  · intro h' _ hne
    simp [hne.symm]
  · intro hnot
    exact absurd (Finset.mem_univ h) hnot

/-- The linear map `u ↦ dagIncidenceMatrix G *ᵥ u` is injective (since bias rows recover `-u`). -/
theorem dagIncidenceMatrix_mulVec_injective :
    Function.Injective (dagIncidenceMatrix G).mulVec := by
  intro u₁ u₂ heq
  ext h
  have hval := congrFun heq (Sum.inr h)
  simp only [dagIncidenceMatrix_mulVec_apply_inr, neg_inj] at hval
  exact hval

/-- Exponential of `dagIncidenceMatrix G *ᵥ u` equals the coordinatewise product of neuron-wise
rescalings with factors `exp (-u h)`. -/
theorem exp_dagIncidenceMatrix_mulVec_eq_prod (hG : G.IsAcyclic) (u : HiddenNeuron G → ℝ)
    (i : DagParam G) :
    Real.exp ((dagIncidenceMatrix G *ᵥ u) i) =
      ((∏ h : HiddenNeuron G,
          neuronRescaleUnit G h (posUnit (Real.exp (-u h)) (Real.exp_pos (-u h)))) i : ℝ) := by
  rw [Matrix.mulVec, dotProduct, Real.exp_sum, Finset.prod_apply, Units.coe_prod]
  refine Finset.prod_congr rfl fun h _ ↦ ?_
  rcases mem_inParamSet_or_outParamSet_or_otherParamSet G h i with hi | hi | hi
  · rw [dagIncidenceMatrix_of_mem_inParamSet G hi,
      neuronRescaleUnit_of_mem_inParamSet G _ hi, coe_posUnit]
    ring_nf
  · rw [dagIncidenceMatrix_of_mem_outParamSet G hG hi,
      neuronRescaleUnit_of_mem_outParamSet G hG _ hi, coe_inv_posUnit, Real.exp_neg, inv_inv,
      one_mul]
  · rw [dagIncidenceMatrix_of_mem_otherParamSet G hi,
      neuronRescaleUnit_of_mem_otherParamSet G _ hi, zero_mul, Real.exp_zero, Units.val_one]

/-- **Exponential parameterization of admissible rescalings** (`lemma:rewriting`, part 1):
for a finite acyclic DAG `G`, `d ∈ admissibleRescalingSet G` if and only if
`d = fun i ↦ Real.exp ((dagIncidenceMatrix G *ᵥ u) i)` for some `u : HiddenNeuron G → ℝ`. -/
theorem mem_admissibleRescalingSet_iff_exists_exp_mulVec (hG : G.IsAcyclic)
    (d : DagParam G → ℝ) :
    d ∈ admissibleRescalingSet G ↔
      ∃ u : HiddenNeuron G → ℝ, d = fun i ↦ Real.exp ((dagIncidenceMatrix G *ᵥ u) i) := by
  rw [← rescalingGroup_eq_admissibleRescalingSet G hG d]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨lam, hlam, rfl⟩ := (rescalingGroup_eq_prod G).mp hg
    refine ⟨fun h ↦ -Real.log (lam h), ?_⟩
    ext i
    rw [exp_dagIncidenceMatrix_mulVec_eq_prod G hG]
    have hfun :
        (fun h : HiddenNeuron G ↦
          neuronRescaleUnit G h
            (posUnit (Real.exp (- -Real.log (lam h))) (Real.exp_pos _))) =
        fun h ↦ neuronRescaleUnit G h (posUnit (lam h) (hlam h)) := by
      ext h j
      congr 1
      ext
      simp only [neg_neg, Real.exp_log (hlam h)]
    rw [hfun]
  · rintro ⟨u, rfl⟩
    refine ⟨∏ h : HiddenNeuron G,
        neuronRescaleUnit G h (posUnit (Real.exp (-u h)) (Real.exp_pos (-u h))),
      (rescalingGroup_eq_prod G).mpr ⟨fun h ↦ Real.exp (-u h), fun h ↦ Real.exp_pos (-u h), rfl⟩,
      ?_⟩
    ext i
    exact (exp_dagIncidenceMatrix_mulVec_eq_prod G hG u i).symm

/-- **Matrix form of `lemma:rewriting` (part 1)**: `rescalingMatrixSet G` equals the set of
diagonal matrices `Matrix.diagonal (fun i ↦ Real.exp ((dagIncidenceMatrix G *ᵥ u) i))`. -/
theorem rescalingMatrixSet_eq_exp_mulVec (hG : G.IsAcyclic) :
    rescalingMatrixSet G =
      { M | ∃ u : HiddenNeuron G → ℝ,
        M = Matrix.diagonal (fun i ↦ Real.exp ((dagIncidenceMatrix G *ᵥ u) i)) } := by
  rw [rescalingMatrixSet_eq_admissibleMatrixSet G hG, admissibleMatrixSet_def]
  ext M
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨u, rfl⟩ := (mem_admissibleRescalingSet_iff_exists_exp_mulVec G hG d).mp hd
    exact ⟨u, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨fun i ↦ Real.exp ((dagIncidenceMatrix G *ᵥ u) i),
      (mem_admissibleRescalingSet_iff_exists_exp_mulVec G hG _).mpr ⟨u, rfl⟩, rfl⟩

end IncidenceMatrix

/-! ### 2. DAG Specialization of Proposition F.1 and Rank Deficiency -/

private theorem exists_arrow_from_start {V : Type*} (G : Digraph V) {s t : V}
    (w : TauCeti.ArrowWalk G.AdjHom s t) (hst : s ≠ t) :
    ∃ (u : V) (e : G.AdjHom s u), (⟨s, u, e⟩ : Σ x y, G.AdjHom x y) ∈ w.arrows := by
  induction w with
  | nil => exact absurd rfl hst
  | @cons u t w e ih =>
    by_cases hsu : s = u
    · subst hsu
      exact ⟨t, e, by simp⟩
    · obtain ⟨v, e', hmem⟩ := ih hsu
      exact ⟨v, e', by simp [hmem]⟩

section DagPropE1

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

/-- Every admissible rescaling vector has strictly positive coordinates. -/
theorem admissibleRescalingSet_pos {d : DagParam G → ℝ} (hd : d ∈ admissibleRescalingSet G)
    (i : DagParam G) : 0 < d i :=
  ((mem_admissibleRescalingSet_iff G).mp hd).1 i

/-- For a finite acyclic DAG `G` and strictly positive `d : DagParam G → ℝ`,
`d ∈ admissibleRescalingSet G` if and only if `(fun i ↦ (d i)⁻¹ ^ 2) ∈ admissibleRescalingSet G`. -/
theorem admissibleRescalingSet_inv_sq_iff (hG : G.IsAcyclic) {d : DagParam G → ℝ}
    (hd : ∀ i, 0 < d i) :
    d ∈ admissibleRescalingSet G ↔ (fun i ↦ (d i)⁻¹ ^ 2) ∈ admissibleRescalingSet G := by
  have hpos_inv : ∀ i, 0 < (d i)⁻¹ ^ 2 := fun i ↦ sq_pos_of_pos (inv_pos.mpr (hd i))
  have hprod : ∀ p : OutputPath G,
      pathLift G (fun i ↦ (d i)⁻¹ ^ 2) p = (pathLift G d p)⁻¹ ^ 2 := by
    intro p
    rw [pathLift_apply, pathLift_apply, pathLiftEntry_eq_prod G hG, pathLiftEntry_eq_prod G hG,
      Finset.prod_pow, Finset.prod_inv_distrib]
  simp only [mem_admissibleRescalingSet_iff, hd, hpos_inv, implies_true, true_and, funext_iff]
  constructor
  · intro h p
    rw [hprod p, h p, inv_one, one_pow]
  · intro h p
    have hp_pos : 0 < pathLift G d p := by
      rw [pathLift_apply, pathLiftEntry_eq_prod G hG]
      exact Finset.prod_pos fun i _ ↦ hd i
    have hsq : (pathLift G d p)⁻¹ ^ 2 = 1 := by simpa only [hprod p] using h p
    have hinv_pos : 0 < (pathLift G d p)⁻¹ := inv_pos.mpr hp_pos
    have hinv_eq : (pathLift G d p)⁻¹ = 1 := by
      rcases sq_eq_one_iff.mp hsq with h1 | hneg
      · exact h1
      · linarith
    exact inv_eq_one.mp hinv_eq

/-- The DAG path kernel `dagPathKernel G θ = ∂Φ(θ) * ∂Φ(θ)ᵀ` is positive semidefinite. -/
theorem posSemidef_dagPathKernel (hG : G.IsAcyclic) (θ : DagParam G → ℝ) :
    let _ := fintypeOutputPath G hG
    (dagPathKernel G θ).PosSemidef := by
  intro _
  rw [dagPathKernel_def]
  exact posSemidef_mul_transpose_self (pathLiftJacobian G θ)

/-- **First equality in `eq:FirstFormula` for a DAG**: for `0 < α` and
`d ∈ admissibleRescalingSet G`, `logdetPlusDiv` of `α • dagPathKernel G (d * θ)` against `1`
equals `logdetPlusDiv` of `α • (∂Φ(d * θ)ᵀ * ∂Φ(d * θ))` against `1`. -/
theorem dag_logdetPlusDiv_pathKernel_eq_gram (hG : G.IsAcyclic) (θ : DagParam G → ℝ)
    {α : ℝ} (hα : 0 < α) {d : DagParam G → ℝ} (hd : d ∈ admissibleRescalingSet G) :
    let _ := fintypeOutputPath G hG
    logdetPlusDiv
        ((posSemidef_dagPathKernel G hG (fun i ↦ d i * θ i)).smul hα.le).isHermitian
        Matrix.isHermitian_one =
      logdetPlusDiv
        ((posSemidef_transpose_mul_self
            (pathLiftJacobian G (fun i ↦ d i * θ i))).smul hα.le).isHermitian
        Matrix.isHermitian_one := by
  intro _
  have hL : α • dagPathKernel G (fun i ↦ d i * θ i) =
      α • ((pathLiftJacobian G θ * Matrix.diagonal d⁻¹) *
        (pathLiftJacobian G θ * Matrix.diagonal d⁻¹)ᵀ) := by
    rw [dagPathKernel_def, pathLiftJacobian_rescale G hG hd θ]; rfl
  have hR : α • ((pathLiftJacobian G (fun i ↦ d i * θ i))ᵀ *
      pathLiftJacobian G (fun i ↦ d i * θ i)) =
      α • ((pathLiftJacobian G θ * Matrix.diagonal d⁻¹)ᵀ *
        (pathLiftJacobian G θ * Matrix.diagonal d⁻¹)) := by
    rw [pathLiftJacobian_rescale G hG hd θ]; rfl
  rw [logdetPlusDiv_congr _
      ((posSemidef_mul_transpose_self
          (pathLiftJacobian G θ * Matrix.diagonal d⁻¹)).smul hα.le).isHermitian _ _ hL rfl,
    logdetPlusDiv_congr _
      ((posSemidef_transpose_mul_self
          (pathLiftJacobian G θ * Matrix.diagonal d⁻¹)).smul hα.le).isHermitian _ _ hR rfl]
  exact logdetPlusDiv_scaled_gram_comm (pathLiftJacobian G θ) hα d

/-- **DAG specialization of Proposition F.1 (`eq:FirstFormula`)**: given a compact SVD
`pathLiftJacobian G θ = U * diagonal sigma * Vᵀ`, for any `α > 0` and
`d ∈ admissibleRescalingSet G`, `logdetPlusDiv` of `α • dagPathKernel G (d * θ)` against `1`
evaluates to the exact spectral/SVD formula in `eq:FirstFormula`. -/
theorem dag_logdetPlusDiv_scaled_gram_eq (hG : G.IsAcyclic) (θ : DagParam G → ℝ) {r : ℕ}
    {U : Matrix (OutputPath G) (Fin r) ℝ} {sigma : Fin r → ℝ} {V' : Matrix (DagParam G) (Fin r) ℝ}
    (hσ : ∀ k, 0 < sigma k)
    (hU : let _ := fintypeOutputPath G hG; Uᵀ * U = 1)
    (hV : V'ᵀ * V' = 1)
    (hSVD : pathLiftJacobian G θ = U * Matrix.diagonal sigma * V'ᵀ)
    {α : ℝ} (hα : 0 < α) {d : DagParam G → ℝ} (hd : d ∈ admissibleRescalingSet G) :
    let _ := fintypeOutputPath G hG
    logdetPlusDiv
        ((posSemidef_dagPathKernel G hG (fun i ↦ d i * θ i)).smul hα.le).isHermitian
        Matrix.isHermitian_one =
      α * (∑ i, (d i)⁻¹ ^ 2 * ((pathLiftJacobian G θ)ᵀ * pathLiftJacobian G θ) i i) -
        (r : ℝ) * Real.log α - Real.log (∏ k, sigma k ^ 2) -
        Real.log (V'ᵀ * Matrix.diagonal (fun i ↦ (d i)⁻¹ ^ 2) * V').det - (r : ℝ) := by
  intro _
  have hL : α • dagPathKernel G (fun i ↦ d i * θ i) =
      α • ((pathLiftJacobian G θ * Matrix.diagonal d⁻¹) *
        (pathLiftJacobian G θ * Matrix.diagonal d⁻¹)ᵀ) := by
    rw [dagPathKernel_def, pathLiftJacobian_rescale G hG hd θ]; rfl
  rw [logdetPlusDiv_congr _
      ((posSemidef_mul_transpose_self
          (pathLiftJacobian G θ * Matrix.diagonal d⁻¹)).smul hα.le).isHermitian _ _ hL rfl]
  exact logdetPlusDiv_scaled_gram_eq hσ hU hV hSVD hα
    fun i ↦ (admissibleRescalingSet_pos G hd i).ne'

/-- **DAG specialization of Remark F.2 / Proposition F.1 optimization equivalence**:
for any compact SVD `pathLiftJacobian G θ = U * diagonal sigma * Vᵀ` with `0 < r`, `(α, d)`
minimizes `logdetPlusDiv` of `α • dagPathKernel G (d * θ)` against `1` over `α > 0` and
`d ∈ admissibleRescalingSet G` if and only if `d' := fun i ↦ (d i)⁻¹ ^ 2` minimizes the reduced
objective `r * log(∑ i, d' i * G_{ii}) - log det(Vᵀ diag(d') V)` over `admissibleRescalingSet G`
and `α = r / ∑ i, (d i)⁻¹ ^ 2 * G_{ii}`. -/
theorem dag_min_logdetPlusDiv_iff_min_reduced (hG : G.IsAcyclic) (θ : DagParam G → ℝ) {r : ℕ}
    {U : Matrix (OutputPath G) (Fin r) ℝ} {sigma : Fin r → ℝ} {V' : Matrix (DagParam G) (Fin r) ℝ}
    (hσ : ∀ k, 0 < sigma k)
    (hU : let _ := fintypeOutputPath G hG; Uᵀ * U = 1)
    (hV : V'ᵀ * V' = 1)
    (hSVD : pathLiftJacobian G θ = U * Matrix.diagonal sigma * V'ᵀ) (hr_pos : 0 < r)
    {α : ℝ} (hα : 0 < α) {d : DagParam G → ℝ} (hd : d ∈ admissibleRescalingSet G) :
    let _ := fintypeOutputPath G hG
    (∀ (α' : ℝ) (hα' : 0 < α') (d₁ : DagParam G → ℝ), d₁ ∈ admissibleRescalingSet G →
        logdetPlusDiv
            ((posSemidef_dagPathKernel G hG (fun i ↦ d i * θ i)).smul hα.le).isHermitian
            Matrix.isHermitian_one ≤
          logdetPlusDiv
            ((posSemidef_dagPathKernel G hG (fun i ↦ d₁ i * θ i)).smul hα'.le).isHermitian
            Matrix.isHermitian_one) ↔
      (∀ d' ∈ admissibleRescalingSet G,
        (r : ℝ) *
            Real.log (∑ i, (d i)⁻¹ ^ 2 * ((pathLiftJacobian G θ)ᵀ * pathLiftJacobian G θ) i i) -
          Real.log (V'ᵀ * Matrix.diagonal (fun i ↦ (d i)⁻¹ ^ 2) * V').det ≤
        (r : ℝ) *
            Real.log (∑ i, d' i * ((pathLiftJacobian G θ)ᵀ * pathLiftJacobian G θ) i i) -
          Real.log (V'ᵀ * Matrix.diagonal d' * V').det) ∧
      α = (r : ℝ) /
        (∑ i, (d i)⁻¹ ^ 2 * ((pathLiftJacobian G θ)ᵀ * pathLiftJacobian G θ) i i) := by
  intro _
  have hrew : ∀ (α' : ℝ) (hα' : 0 < α') (d₁ : DagParam G → ℝ), d₁ ∈ admissibleRescalingSet G →
      logdetPlusDiv
          ((posSemidef_dagPathKernel G hG (fun i ↦ d₁ i * θ i)).smul hα'.le).isHermitian
          Matrix.isHermitian_one =
        logdetPlusDiv
          ((posSemidef_mul_transpose_self
              (pathLiftJacobian G θ * Matrix.diagonal d₁⁻¹)).smul hα'.le).isHermitian
          Matrix.isHermitian_one := by
    intro α' _ d₁ hd₁
    refine logdetPlusDiv_congr _ _ _ _ ?_ rfl
    rw [dagPathKernel_def, pathLiftJacobian_rescale G hG hd₁ θ]; rfl
  have hiff := min_logdetPlusDiv_iff_min_reduced hσ hU hV hSVD hr_pos
    (fun d₁ hd₁ ↦ admissibleRescalingSet_pos G hd₁)
    (fun d₁ hd₁ ↦ admissibleRescalingSet_inv_sq_iff G hG hd₁) hα hd
  refine Iff.trans ?_ hiff
  exact forall₂_congr fun α' hα' ↦ forall₂_congr fun d₁ hd₁ ↦ by
    rw [hrew α hα d hd, hrew α' hα' d₁ hd₁]

private theorem sum_dagIncidenceMatrix_paramFinset (hG : G.IsAcyclic) (p : OutputPath G)
    (h : HiddenNeuron G) : ∑ i ∈ p.paramFinset G, dagIncidenceMatrix G i h = 0 := by
  let u : HiddenNeuron G → ℝ := Pi.single h 1
  have hu_mul : ∀ i : DagParam G, (dagIncidenceMatrix G *ᵥ u) i = dagIncidenceMatrix G i h := by
    intro i
    rw [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single h]
    · simp [u]
    · intro h' _ hne
      simp [u, Pi.single_eq_of_ne hne]
    · intro hnot
      exact absurd (Finset.mem_univ h) hnot
  have hd_mem : (fun i ↦ Real.exp (dagIncidenceMatrix G i h)) ∈ admissibleRescalingSet G := by
    refine (mem_admissibleRescalingSet_iff_exists_exp_mulVec G hG _).mpr ⟨u, ?_⟩
    ext i
    rw [hu_mul i]
  have hp : pathLift G (fun i ↦ Real.exp (dagIncidenceMatrix G i h)) p = 1 :=
    congrFun ((mem_admissibleRescalingSet_iff G).mp hd_mem).2 p
  rw [pathLift_apply, pathLiftEntry_eq_prod G hG, ← Real.exp_sum, Real.exp_eq_one_iff] at hp
  exact hp

/-- **Structural rank deficiency of the path-lifting Jacobian**: for any finite acyclic DAG `G`
with at least one hidden neuron and any parameter vector `θ`, the Jacobian `pathLiftJacobian G θ`
cannot have full column rank: `(pathLiftJacobian G θ).rank < Fintype.card (DagParam G)`. -/
theorem rank_pathLiftJacobian_lt_card (hG : G.IsAcyclic) [Nonempty (HiddenNeuron G)]
    (θ : DagParam G → ℝ) :
    (pathLiftJacobian G θ).rank < Fintype.card (DagParam G) := by
  obtain ⟨h⟩ := ‹Nonempty (HiddenNeuron G)›
  let v : DagParam G → ℝ := fun i ↦ dagIncidenceMatrix G i h * θ i
  have hker_nontriv : ∃ w : DagParam G → ℝ, w ≠ 0 ∧
      (pathLiftJacobian G θ).mulVecLin w = 0 := by
    by_cases hv : v ≠ 0
    · refine ⟨v, hv, ?_⟩
      ext p
      change ∑ i : DagParam G, pathLiftJacobian G θ p i * v i = 0
      have hterm : ∀ i : DagParam G,
          pathLiftJacobian G θ p i * v i =
            if i ∈ p.paramFinset G then
              dagIncidenceMatrix G i h * (∏ k ∈ p.paramFinset G, θ k)
            else 0 := by
        intro i
        rw [pathLiftJacobian_def]
        dsimp only
        split_ifs with hi
        · dsimp only [v]
          calc (∏ k ∈ (p.paramFinset G).erase i, θ k) * (dagIncidenceMatrix G i h * θ i)
              = dagIncidenceMatrix G i h *
                  (θ i * ∏ k ∈ (p.paramFinset G).erase i, θ k) := by ring
            _ = dagIncidenceMatrix G i h * (∏ k ∈ p.paramFinset G, θ k) := by
                rw [Finset.mul_prod_erase _ _ hi]
        · ring
      simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        ← Finset.sum_mul, sum_dagIncidenceMatrix_paramFinset G hG p h, zero_mul]
    · push Not at hv
      refine ⟨Pi.single (Sum.inr h) 1, ?_, ?_⟩
      · intro h0
        have h1 := congrFun h0 (Sum.inr h)
        simp at h1
      · ext p
        change ∑ i : DagParam G,
            pathLiftJacobian G θ p i * (Pi.single (Sum.inr h) 1 : DagParam G → ℝ) i = 0
        rw [Finset.sum_eq_single (Sum.inr h)]
        · simp only [Pi.single_eq_same, mul_one]
          rw [pathLiftJacobian_def]
          dsimp only
          split_ifs with hin
          · rw [OutputPath.paramFinset_def, Finset.mem_union] at hin
            have hnot_edge : Sum.inr h ∉
                (p.2.2.arrows.map (fun a ↦
                  (Sum.inl ⟨(a.1, a.2.1), a.2.2.down⟩ : DagParam G))).toFinset := by
              simp
            have hin_bias := hin.resolve_left hnot_edge
            by_cases hs_in : p.1.1 ∈ inNeurons G
            · simp [hs_in] at hin_bias
            · simp only [hs_in, ↓reduceDIte, Finset.mem_singleton, Sum.inr.injEq] at hin_bias
              have hs_eq : p.1.1 = h.1 := (congrArg Subtype.val hin_bias).symm
              have hst : p.1.1 ≠ p.2.1.1 := by
                intro heq
                exact notMem_outNeurons_of_mem_hiddenNeurons G h.2 (hs_eq ▸ heq ▸ p.2.1.2)
              obtain ⟨u, e, he_mem⟩ := exists_arrow_from_start G p.2.2 hst
              let e₀ : DagEdge G := ⟨(p.1.1, u), e.down⟩
              have he₀_mem : Sum.inl e₀ ∈ (p.paramFinset G).erase (Sum.inr h) := by
                rw [Finset.mem_erase, OutputPath.paramFinset_def, Finset.mem_union]
                refine ⟨Sum.inl_ne_inr, Or.inl ?_⟩
                rw [List.mem_toFinset, List.mem_map]
                exact ⟨⟨p.1.1, u, e⟩, he_mem, rfl⟩
              have he₀_out : Sum.inl e₀ ∈ outParamSet G h :=
                (mem_outParamSet_inl G).mpr hs_eq
              have hθ_zero : θ (Sum.inl e₀) = 0 := by
                have hvi := congrFun hv (Sum.inl e₀)
                simp only [v, Pi.zero_apply,
                  dagIncidenceMatrix_of_mem_outParamSet G hG he₀_out, one_mul] at hvi
                exact hvi
              exact Finset.prod_eq_zero he₀_mem hθ_zero
          · rfl
        · intro i _ hne
          simp [Pi.single_eq_of_ne hne]
        · intro hnot
          exact absurd (Finset.mem_univ (Sum.inr h)) hnot
  obtain ⟨w, hw_ne, hw_ker⟩ := hker_nontriv
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (pathLiftJacobian G θ).mulVecLin) := by
    have : Nontrivial (LinearMap.ker (pathLiftJacobian G θ).mulVecLin) :=
      ⟨⟨⟨w, hw_ker⟩, 0, fun heq ↦ hw_ne (congrArg Subtype.val heq)⟩⟩
    exact Module.finrank_pos
  have hrn := LinearMap.finrank_range_add_finrank_ker (pathLiftJacobian G θ).mulVecLin
  rw [Module.finrank_pi] at hrn
  change (pathLiftJacobian G θ).rank +
    Module.finrank ℝ (LinearMap.ker (pathLiftJacobian G θ).mulVecLin) =
    Fintype.card (DagParam G) at hrn
  omega

end DagPropE1

/-! ### 3. Path-Conditioning Objective and Optimization Equivalence (`eq:optim_with_bz_2`) -/

private theorem continuous_sum_finset {α β : Type*} [TopologicalSpace α]
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun a ↦ ∑ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert b t hbt ih =>
    simp_rw [Finset.sum_insert hbt]
    exact (hf b (Finset.mem_insert_self b t)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

section Objective

/-- The path-conditioning optimization objective
`F(u) = |ι| * log(∑ i, exp((B *ᵥ u) i) * g i) - ∑ i, (B *ᵥ u) i` (`eq:optim_with_bz_2`). -/
def pathCondObj {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix ι κ ℝ) (g : ι → ℝ) (u : κ → ℝ) : ℝ :=
  (Fintype.card ι : ℝ) * Real.log (∑ i : ι, Real.exp ((B *ᵥ u) i) * g i) -
    ∑ i : ι, (B *ᵥ u) i

/-- Definitional unfolding of `pathCondObj`. -/
theorem pathCondObj_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix ι κ ℝ) (g : ι → ℝ) (u : κ → ℝ) :
    pathCondObj B g u =
      (Fintype.card ι : ℝ) * Real.log (∑ i : ι, Real.exp ((B *ᵥ u) i) * g i) -
        ∑ i : ι, (B *ᵥ u) i := by
  rfl

/-- Evaluation of `pathCondObj` at `u = 0`. -/
@[simp] theorem pathCondObj_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix ι κ ℝ) (g : ι → ℝ) :
    pathCondObj B g 0 = (Fintype.card ι : ℝ) * Real.log (∑ i : ι, g i) := by
  simp [pathCondObj_def]

/-- Expression of `pathCondObj` via `Finset.logSumExp` when `g` has strictly positive entries. -/
theorem pathCondObj_eq_logSumExp {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix ι κ ℝ) {g : ι → ℝ} (hg : ∀ i, 0 < g i) (u : κ → ℝ) :
    pathCondObj B g u =
      (Fintype.card ι : ℝ) *
        Finset.univ.logSumExp (fun i ↦ (B *ᵥ u) i + Real.log (g i)) -
        ∑ i : ι, (B *ᵥ u) i := by
  have hsum : (∑ i : ι, Real.exp ((B *ᵥ u) i) * g i) =
      ∑ i : ι, Real.exp ((B *ᵥ u) i + Real.log (g i)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Real.exp_add, Real.exp_log (hg i)]
  rw [pathCondObj_def, Finset.logSumExp_def, hsum]

/-- Continuity of `pathCondObj B g` whenever `ι` is nonempty and `∀ i, 0 < g i`. -/
theorem pathCondObj_continuous {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    (B : Matrix ι κ ℝ) {g : ι → ℝ} (hg : ∀ i, 0 < g i) :
    Continuous (pathCondObj B g) := by
  have hcoord : ∀ i : ι, Continuous (fun u : κ → ℝ ↦ (B *ᵥ u) i) := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_sum_finset _ _ fun j _ ↦ continuous_const.mul (continuous_apply j)
  have hsum_pos : ∀ u : κ → ℝ, ∑ i : ι, Real.exp ((B *ᵥ u) i) * g i ≠ 0 := fun u ↦
    (Finset.sum_pos (fun i _ ↦ mul_pos (Real.exp_pos _) (hg i)) Finset.univ_nonempty).ne'
  have hsum_cont : Continuous (fun u : κ → ℝ ↦ ∑ i : ι, Real.exp ((B *ᵥ u) i) * g i) :=
    continuous_sum_finset _ _ fun i _ ↦ (Real.continuous_exp.comp (hcoord i)).mul continuous_const
  have hlog : Continuous (fun u : κ → ℝ ↦ Real.log (∑ i : ι, Real.exp ((B *ᵥ u) i) * g i)) :=
    Continuous.log hsum_cont hsum_pos
  have hfun : pathCondObj B g = fun u ↦
      (Fintype.card ι : ℝ) * Real.log (∑ i : ι, Real.exp ((B *ᵥ u) i) * g i) -
        ∑ i : ι, (B *ᵥ u) i := funext (pathCondObj_def B g)
  rw [hfun]
  exact (continuous_const.mul hlog).sub (continuous_sum_finset _ _ fun i _ ↦ hcoord i)

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

/-- **Equivalence of the reduced problem and unconstrained optimization (`lemma:rewriting`,
part 2)**: for a finite acyclic DAG `G`, `u` globally minimizes
`pathCondObj (dagIncidenceMatrix G) g` over `HiddenNeuron G → ℝ` if and only if
`d' := fun i ↦ Real.exp ((dagIncidenceMatrix G *ᵥ u) i)` minimizes
`|DagParam G| * log(∑ i, d' i * g i) - ∑ i, log(d' i)` over `admissibleRescalingSet G`. -/
theorem min_pathCondObj_iff_min_reduced (hG : G.IsAcyclic) (g : DagParam G → ℝ)
    (u : HiddenNeuron G → ℝ) :
    (∀ u' : HiddenNeuron G → ℝ,
        pathCondObj (dagIncidenceMatrix G) g u ≤ pathCondObj (dagIncidenceMatrix G) g u') ↔
      ∀ d' ∈ admissibleRescalingSet G,
        (Fintype.card (DagParam G) : ℝ) *
            Real.log (∑ i, Real.exp ((dagIncidenceMatrix G *ᵥ u) i) * g i) -
          ∑ i, Real.log (Real.exp ((dagIncidenceMatrix G *ᵥ u) i)) ≤
        (Fintype.card (DagParam G) : ℝ) * Real.log (∑ i, d' i * g i) -
          ∑ i, Real.log (d' i) := by
  have hval : ∀ u' : HiddenNeuron G → ℝ,
      (Fintype.card (DagParam G) : ℝ) *
          Real.log (∑ i, Real.exp ((dagIncidenceMatrix G *ᵥ u') i) * g i) -
        ∑ i, Real.log (Real.exp ((dagIncidenceMatrix G *ᵥ u') i)) =
      pathCondObj (dagIncidenceMatrix G) g u' := by
    intro u'
    simp only [Real.log_exp, pathCondObj_def]
  rw [hval u]
  constructor
  · intro hmin d' hd'
    obtain ⟨u', rfl⟩ := (mem_admissibleRescalingSet_iff_exists_exp_mulVec G hG d').mp hd'
    rw [hval u']
    exact hmin u'
  · intro hmin u'
    have hd' : (fun i ↦ Real.exp ((dagIncidenceMatrix G *ᵥ u') i)) ∈ admissibleRescalingSet G :=
      (mem_admissibleRescalingSet_iff_exists_exp_mulVec G hG _).mpr ⟨u', rfl⟩
    simpa only [hval u'] using hmin _ hd'

/-- **Explicit reconstruction of `(α, d)` from a minimizer of `pathCondObj`**
(`prop:equiv_convex_problem` + `lemma:rewriting`): when an abstract matrix
`A : Matrix q (DagParam G) ℝ` has full column rank `A.rank = Fintype.card (DagParam G)` and `u`
minimizes `pathCondObj (dagIncidenceMatrix G) (fun i ↦ (Aᵀ * A) i i)`, setting
`d i := Real.exp (-(1 / 2 : ℝ) * (dagIncidenceMatrix G *ᵥ u) i)` (`D = D'^{-1/2}`) and
`α := |DagParam G| / ∑ i, (d i)⁻¹ ^ 2 * (Aᵀ * A) i i` yields an admissible rescaling `d` and
step-size scale `α > 0` globally minimizing `Matrix.logDetDiv (α • (A_dᵀ * A_d)) 1`. Note that by
`rank_pathLiftJacobian_lt_card`, this full-column-rank hypothesis is never satisfied by
`A = pathLiftJacobian G θ` on any DAG with a hidden neuron. -/
theorem minimizer_logDetDiv_of_pathCondObj_minimizer {q : Type*} [Fintype q]
    (hG : G.IsAcyclic) [Nonempty (DagParam G)]
    {A : Matrix q (DagParam G) ℝ} (hA : A.rank = Fintype.card (DagParam G))
    {u : HiddenNeuron G → ℝ}
    (hu : ∀ u' : HiddenNeuron G → ℝ,
      pathCondObj (dagIncidenceMatrix G) (fun i ↦ (Aᵀ * A) i i) u ≤
        pathCondObj (dagIncidenceMatrix G) (fun i ↦ (Aᵀ * A) i i) u') :
    let d : DagParam G → ℝ := fun i ↦ Real.exp (-(1 / 2 : ℝ) * (dagIncidenceMatrix G *ᵥ u) i)
    let α : ℝ := (Fintype.card (DagParam G) : ℝ) / (∑ i, (d i)⁻¹ ^ 2 * (Aᵀ * A) i i)
    d ∈ admissibleRescalingSet G ∧ 0 < α ∧
      ∀ α' : ℝ, 0 < α' → ∀ d₁ ∈ admissibleRescalingSet G,
        Matrix.logDetDiv (α • ((A * Matrix.diagonal d⁻¹)ᵀ * (A * Matrix.diagonal d⁻¹))) 1 ≤
          Matrix.logDetDiv (α' • ((A * Matrix.diagonal d₁⁻¹)ᵀ * (A * Matrix.diagonal d₁⁻¹))) 1 := by
  obtain ⟨U, sigma, V', hσ, hU, hV, hSVD⟩ := exists_compactSVD A
  let d' : DagParam G → ℝ := fun i ↦ Real.exp ((dagIncidenceMatrix G *ᵥ u) i)
  have hd' : d' ∈ admissibleRescalingSet G :=
    (mem_admissibleRescalingSet_iff_exists_exp_mulVec G hG d').mpr ⟨u, rfl⟩
  have hmin : ∀ d'' ∈ admissibleRescalingSet G,
      (Fintype.card (DagParam G) : ℝ) * Real.log (∑ i, d' i * (Aᵀ * A) i i) -
        ∑ i, Real.log (d' i) ≤
      (Fintype.card (DagParam G) : ℝ) * Real.log (∑ i, d'' i * (Aᵀ * A) i i) -
        ∑ i, Real.log (d'' i) :=
    (min_pathCondObj_iff_min_reduced G hG (fun i ↦ (Aᵀ * A) i i) u).mp hu
  have hrec := minimizer_of_reduced_minimizer hσ hU hV hSVD hA
    (fun d₁ hd₁ ↦ admissibleRescalingSet_pos G hd₁)
    (fun d₁ hd₁ ↦ admissibleRescalingSet_inv_sq_iff G hG hd₁) hd' hmin
  have hd_eq : (fun i ↦ (Real.sqrt (d' i))⁻¹) =
      fun i ↦ Real.exp (-(1 / 2 : ℝ) * (dagIncidenceMatrix G *ᵥ u) i) := by
    ext i
    dsimp only [d']
    have hsqrt : Real.sqrt (Real.exp ((dagIncidenceMatrix G *ᵥ u) i)) =
        Real.exp ((1 / 2 : ℝ) * (dagIncidenceMatrix G *ᵥ u) i) := by
      rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
      congr 1
      ring
    rw [hsqrt, ← Real.exp_neg]
    congr 1
    ring
  have hd_pt : ∀ i, (Real.sqrt (d' i))⁻¹ =
      Real.exp (-(1 / 2 : ℝ) * (dagIncidenceMatrix G *ᵥ u) i) := congrFun hd_eq
  dsimp only at hrec ⊢
  simp_rw [hd_eq, hd_pt] at hrec
  exact hrec

end Objective

/-! ### 4. `1 ∉ span(B)`, Strict Convexity, Coercivity, Existence, and Constant Diagonal -/

section ConvexityCoercivityExistence

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

private theorem exists_outputPath_mem_paramFinset (hG : G.IsAcyclic) (i₀ : DagParam G) :
    ∃ p : OutputPath G, i₀ ∈ p.paramFinset G := by
  rcases i₀ with ⟨⟨u, v⟩, hadj⟩ | h
  · obtain ⟨t, ht_out, ⟨q⟩⟩ := exists_mem_outNeurons_arrowWalk G hG v
    have hu := mem_inNeurons_or_hiddenNeurons_of_adj G hadj
    let w : TauCeti.ArrowWalk G.AdjHom u t := ((TauCeti.ArrowWalk.nil u).cons ⟨hadj⟩).comp q
    refine ⟨⟨⟨u, hu⟩, ⟨t, ht_out⟩, w⟩, ?_⟩
    rw [OutputPath.paramFinset_def, Finset.mem_union]
    refine Or.inl ?_
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨⟨u, v, ⟨hadj⟩⟩, ?_, rfl⟩
    simp [w]
  · obtain ⟨t, ht_out, ⟨q⟩⟩ := exists_mem_outNeurons_arrowWalk G hG h.1
    refine ⟨⟨⟨h.1, Or.inr h.2⟩, ⟨t, ht_out⟩, q⟩, ?_⟩
    rw [OutputPath.paramFinset_def, Finset.mem_union]
    refine Or.inr ?_
    have hnot_in : h.1 ∉ inNeurons G := notMem_inNeurons_of_mem_hiddenNeurons G h.2
    simp [hnot_in]

/-- **Non-containment of the all-ones vector (`lemma:notinB`)**: for any finite acyclic DAG `G`
with at least one parameter, `(fun _ ↦ 1)` does not lie in the column space of
`dagIncidenceMatrix G`. -/
theorem notMem_range_mulVec_one (hG : G.IsAcyclic) [Nonempty (DagParam G)] :
    (fun _ : DagParam G ↦ (1 : ℝ)) ∉ LinearMap.range (dagIncidenceMatrix G).mulVecLin := by
  rintro ⟨u, hu⟩
  have hd_mem : (fun _ : DagParam G ↦ Real.exp 1) ∈ admissibleRescalingSet G := by
    refine (mem_admissibleRescalingSet_iff_exists_exp_mulVec G hG _).mpr ⟨u, ?_⟩
    ext i
    have hi : (dagIncidenceMatrix G *ᵥ u) i = 1 := congrFun hu i
    rw [hi]
  obtain ⟨i₀⟩ := ‹Nonempty (DagParam G)›
  obtain ⟨p, hp_mem⟩ := exists_outputPath_mem_paramFinset G hG i₀
  have hp_one : pathLift G (fun _ : DagParam G ↦ Real.exp 1) p = 1 :=
    congrFun ((mem_admissibleRescalingSet_iff G).mp hd_mem).2 p
  rw [pathLift_apply, pathLiftEntry_eq_prod G hG, Finset.prod_const, ← Real.exp_nat_mul,
    mul_one, Real.exp_eq_one_iff, Nat.cast_eq_zero] at hp_one
  exact (Finset.card_pos.mpr ⟨i₀, hp_mem⟩).ne' hp_one

/-- **Convexity of `pathCondObj`**: when `ι` is nonempty and `∀ i, 0 < g i`, `pathCondObj B g`
is convex on `Set.univ`. -/
theorem pathCondObj_convexOn {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    (B : Matrix ι κ ℝ) {g : ι → ℝ} (hg : ∀ i, 0 < g i) :
    ConvexOn ℝ Set.univ (pathCondObj B g) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, pathCondObj_eq_logSumExp B hg]
  let x : ι → ℝ := fun i ↦ (B *ᵥ u) i + Real.log (g i)
  let y : ι → ℝ := fun i ↦ (B *ᵥ v) i + Real.log (g i)
  have hcomb : (fun i ↦ (B *ᵥ (a • u + b • v)) i + Real.log (g i)) = a • x + b • y := by
    ext i
    simp only [x, y, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    linear_combination Real.log (g i) * hab.symm
  have hlin : (∑ i : ι, (B *ᵥ (a • u + b • v)) i) =
      a * (∑ i : ι, (B *ᵥ u) i) + b * (∑ i : ι, (B *ᵥ v) i) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have hlse := (Finset.convexOn_univ_logSumExp (s := (Finset.univ : Finset ι))
    Finset.univ_nonempty).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hlse
  have hcard_nonneg : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hlse hcard_nonneg
  rw [hcomb, hlin]
  linarith

private theorem logSumExp_strict_convex_of_not_const_sub {ι : Type*} [Fintype ι] [Nonempty ι]
    {x y : ι → ℝ} (hnc : ¬ ∃ c : ℝ, ∀ i, x i - y i = c)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    Finset.univ.logSumExp (a • x + b • y) <
      a * Finset.univ.logSumExp x + b * Finset.univ.logSumExp y := by
  set lx := Finset.univ.logSumExp x
  set ly := Finset.univ.logSumExp y
  have hne : ∃ i₀ : ι, x i₀ - lx ≠ y i₀ - ly := by
    by_contra hall
    push Not at hall
    exact hnc ⟨lx - ly, fun i ↦ by linarith [hall i]⟩
  obtain ⟨i₀, hi₀⟩ := hne
  have hle : ∀ i ∈ (Finset.univ : Finset ι),
      Real.exp (a * (x i - lx) + b * (y i - ly)) ≤
        a * Real.exp (x i - lx) + b * Real.exp (y i - ly) := fun i _ ↦ by
    simpa only [smul_eq_mul] using
      convexOn_exp.2 (Set.mem_univ (x i - lx)) (Set.mem_univ (y i - ly)) ha.le hb.le hab
  have hlt : Real.exp (a * (x i₀ - lx) + b * (y i₀ - ly)) <
      a * Real.exp (x i₀ - lx) + b * Real.exp (y i₀ - ly) := by
    simpa only [smul_eq_mul] using
      strictConvexOn_exp.2 (Set.mem_univ (x i₀ - lx)) (Set.mem_univ (y i₀ - ly)) hi₀ ha hb hab
  have hsum_lt := Finset.sum_lt_sum hle ⟨i₀, Finset.mem_univ i₀, hlt⟩
  have hnorm_x : ∑ i : ι, Real.exp (x i - lx) = 1 := by
    dsimp only [lx]
    simp_rw [Real.exp_sub, ← Finset.sum_div]
    rw [Finset.exp_logSumExp Finset.univ_nonempty]
    exact div_self (Finset.sum_exp_pos Finset.univ_nonempty x).ne'
  have hnorm_y : ∑ i : ι, Real.exp (y i - ly) = 1 := by
    dsimp only [ly]
    simp_rw [Real.exp_sub, ← Finset.sum_div]
    rw [Finset.exp_logSumExp Finset.univ_nonempty]
    exact div_self (Finset.sum_exp_pos Finset.univ_nonempty y).ne'
  have hrhs : (∑ i : ι, (a * Real.exp (x i - lx) + b * Real.exp (y i - ly))) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hnorm_x, hnorm_y,
      mul_one, mul_one, hab]
  have hlhs : (∑ i : ι, Real.exp (a * (x i - lx) + b * (y i - ly))) =
       (∑ i : ι, Real.exp ((a • x + b • y) i)) / Real.exp (a * lx + b * ly) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.exp_sub]
    congr 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hlhs, hrhs, div_lt_one (Real.exp_pos _)] at hsum_lt
  rw [Finset.logSumExp_def]
  exact (Real.log_lt_iff_lt_exp (Finset.sum_exp_pos Finset.univ_nonempty _)).mpr hsum_lt

/-- **Strict convexity of `pathCondObj`**: when `ι` is nonempty, `∀ i, 0 < g i`, `B.mulVec` is
injective, and `(fun _ ↦ 1) ∉ LinearMap.range B.mulVecLin`, `pathCondObj B g` is strictly convex
on `Set.univ`. -/
theorem pathCondObj_strictConvexOn {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    (B : Matrix ι κ ℝ) {g : ι → ℝ} (hg : ∀ i, 0 < g i)
    (hB_inj : Function.Injective B.mulVec)
    (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ LinearMap.range B.mulVecLin) :
    StrictConvexOn ℝ Set.univ (pathCondObj B g) := by
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, pathCondObj_eq_logSumExp B hg]
  let x : ι → ℝ := fun i ↦ (B *ᵥ u) i + Real.log (g i)
  let y : ι → ℝ := fun i ↦ (B *ᵥ v) i + Real.log (g i)
  have hnc : ¬ ∃ c : ℝ, ∀ i, x i - y i = c := by
    rintro ⟨c, hc⟩
    have hdiff : ∀ i, (B *ᵥ (u - v)) i = c := fun i ↦ by
      have hi := hc i
      simp only [x, y, Matrix.mulVec_sub, Pi.sub_apply] at hi ⊢
      linarith
    by_cases hc0 : c = 0
    · apply huv
      apply hB_inj
      ext i
      have hi := hdiff i
      rw [hc0, Matrix.mulVec_sub, Pi.sub_apply, sub_eq_zero] at hi
      exact hi
    · refine h1 ⟨c⁻¹ • (u - v), ?_⟩
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hdiff i]
      exact inv_mul_cancel₀ hc0
  have hcomb : (fun i ↦ (B *ᵥ (a • u + b • v)) i + Real.log (g i)) = a • x + b • y := by
    ext i
    simp only [x, y, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    linear_combination Real.log (g i) * hab.symm
  have hlin : (∑ i : ι, (B *ᵥ (a • u + b • v)) i) =
      a * (∑ i : ι, (B *ᵥ u) i) + b * (∑ i : ι, (B *ᵥ v) i) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have hlt := logSumExp_strict_convex_of_not_const_sub hnc ha hb hab
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmul := mul_lt_mul_of_pos_left hlt hcard_pos
  rw [hcomb, hlin]
  linarith

private theorem continuous_finset_sup' {α β : Type*} [TopologicalSpace α]
    {s : Finset β} (hs : s.Nonempty) (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun a ↦ s.sup' hs (fun b ↦ f b a)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton b =>
    simpa using hf b (Finset.mem_singleton_self b)
  | cons b t hbt ht ih =>
    have hcont_b : Continuous (f b) := hf b (Finset.mem_cons_self b t)
    have hcont_t : Continuous (fun a ↦ t.sup' ht (fun c ↦ f c a)) :=
      ih fun c hc ↦ hf c (Finset.mem_cons_of_mem hc)
    have heq : (fun a ↦ (Finset.cons b t hbt).sup' (Finset.cons_nonempty hbt) (fun c ↦ f c a)) =
        fun a ↦ max (f b a) (t.sup' ht (fun c ↦ f c a)) := by
      ext a
      exact Finset.sup'_cons ht _
    rw [heq]
    exact hcont_b.max hcont_t

private theorem sup'_mul_of_nonneg {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {t : ℝ} (ht : 0 ≤ t) (f : ι → ℝ) :
    s.sup' hs (fun i ↦ t * f i) = t * s.sup' hs f := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le hs _ fun i hi ↦ mul_le_mul_of_nonneg_left (Finset.le_sup' f hi) ht
  · obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' hs f
    rw [heq]
    exact Finset.le_sup' (fun i ↦ t * f i) hi₀

/-- **Linear lower bound for `pathCondObj`** (`lemma:coercive_property`, part 1, repaired with
`Function.Injective B.mulVec`): if `ι` is nonempty, `∀ i, 0 < g i`, `B.mulVec` is injective,
and `(fun _ ↦ 1) ∉ LinearMap.range B.mulVecLin`, then there exist `c : ℝ` and `β > 0` such that
`c + β * ‖u‖ ≤ pathCondObj B g u` for all `u : κ → ℝ`. -/
theorem pathCondObj_linear_lower_bound {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    (B : Matrix ι κ ℝ) {g : ι → ℝ} (hg : ∀ i, 0 < g i)
    (hB_inj : Function.Injective B.mulVec)
    (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ LinearMap.range B.mulVecLin) :
    ∃ c β : ℝ, 0 < β ∧ ∀ u : κ → ℝ, c + β * ‖u‖ ≤ pathCondObj B g u := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · refine ⟨pathCondObj B g 0, 1, zero_lt_one, fun u ↦ ?_⟩
    have hu : u = 0 := Subsingleton.elim u 0
    simp [hu]
  · let c₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ Real.log (g i))
    let α : (κ → ℝ) → ℝ :=
      fun u ↦ ∑ i : ι, (Finset.univ.sup' Finset.univ_nonempty (fun k ↦ (B *ᵥ u) k) - (B *ᵥ u) i)
    have hbound : ∀ u : κ → ℝ, (Fintype.card ι : ℝ) * c₀ + α u ≤ pathCondObj B g u := by
      intro u
      rw [pathCondObj_eq_logSumExp B hg]
      obtain ⟨k₀, -, hk₀⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k : ι ↦ (B *ᵥ u) k)
      have hc₀_le : c₀ ≤ Real.log (g k₀) :=
        Finset.inf'_le (fun i ↦ Real.log (g i)) (Finset.mem_univ k₀)
      have hlse_ge : (B *ᵥ u) k₀ + Real.log (g k₀) ≤
          Finset.univ.logSumExp (fun i ↦ (B *ᵥ u) i + Real.log (g i)) :=
        Finset.le_logSumExp (fun i ↦ (B *ᵥ u) i + Real.log (g i)) (Finset.mem_univ k₀)
      have hsup_le : Finset.univ.sup' Finset.univ_nonempty (fun k ↦ (B *ᵥ u) k) + c₀ ≤
          Finset.univ.logSumExp (fun i ↦ (B *ᵥ u) i + Real.log (g i)) := by
        rw [hk₀]; linarith
      have hmul := mul_le_mul_of_nonneg_left hsup_le (Nat.cast_nonneg (Fintype.card ι))
      have hα_eq : α u = (Fintype.card ι : ℝ) *
          Finset.univ.sup' Finset.univ_nonempty (fun k ↦ (B *ᵥ u) k) - ∑ i : ι, (B *ᵥ u) i := by
        dsimp only [α]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith
    have hα_hom : ∀ (t : ℝ), 0 ≤ t → ∀ u : κ → ℝ, α (t • u) = t * α u := by
      intro t ht u
      dsimp only [α]
      have hmulVec : ∀ k : ι, (B *ᵥ (t • u)) k = t * (B *ᵥ u) k := fun k ↦ by
        simp [Matrix.mulVec_smul]
      simp_rw [hmulVec, sup'_mul_of_nonneg Finset.univ_nonempty ht, ← mul_sub, ← Finset.mul_sum]
    have hα_cont : Continuous α := by
      have hcoord : ∀ k : ι, Continuous (fun u : κ → ℝ ↦ (B *ᵥ u) k) := fun k ↦ by
        simp only [Matrix.mulVec, dotProduct]
        exact continuous_sum_finset _ _ fun j _ ↦ continuous_const.mul (continuous_apply j)
      have hsup_cont :
          Continuous (fun u : κ → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ (B *ᵥ u) k)) :=
        continuous_finset_sup' Finset.univ_nonempty (fun k u ↦ (B *ᵥ u) k) fun k _ ↦ hcoord k
      exact continuous_sum_finset _ _ fun i _ ↦ hsup_cont.sub (hcoord i)
    have hα_pos : ∀ u ∈ Metric.sphere (0 : κ → ℝ) 1, 0 < α u := by
      intro u hu
      have hnorm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
      have hu_ne : u ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hnorm
        exact zero_ne_one hnorm
      have hterm_nonneg : ∀ i ∈ (Finset.univ : Finset ι),
          0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ (B *ᵥ u) k) - (B *ᵥ u) i :=
        fun i hi ↦ sub_nonneg.mpr (Finset.le_sup' (fun k ↦ (B *ᵥ u) k) hi)
      have hα_nonneg : 0 ≤ α u := Finset.sum_nonneg hterm_nonneg
      refine lt_of_le_of_ne hα_nonneg ?_
      intro hzero
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hzero.symm
      set M := Finset.univ.sup' Finset.univ_nonempty (fun k ↦ (B *ᵥ u) k)
      have hconst : ∀ i : ι, (B *ᵥ u) i = M := fun i ↦ by
        have hi := hall i (Finset.mem_univ i)
        linarith
      by_cases hM : M = 0
      · apply hu_ne
        apply hB_inj
        ext i
        rw [hconst i, hM, Matrix.mulVec_zero, Pi.zero_apply]
      · refine h1 ⟨M⁻¹ • u, ?_⟩
        ext i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
          hconst i]
        exact inv_mul_cancel₀ hM
    classical
    obtain ⟨k₀⟩ := hκ
    have hsphere_ne : (Metric.sphere (0 : κ → ℝ) 1).Nonempty := by
      refine ⟨Pi.single k₀ (1 : ℝ), ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, Pi.norm_single, norm_one]
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
      (isCompact_sphere (0 : κ → ℝ) 1).exists_isMinOn hsphere_ne hα_cont.continuousOn
    refine ⟨(Fintype.card ι : ℝ) * c₀, α u₀, hα_pos u₀ hu₀_mem, fun u ↦ ?_⟩
    by_cases hu0 : u = 0
    · subst hu0
      have hα0 : α 0 = 0 := by simpa using hα_hom 0 le_rfl 0
      simpa [hα0] using hbound 0
    · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let v : κ → ℝ := ‖u‖⁻¹ • u
      have hv_mem : v ∈ Metric.sphere (0 : κ → ℝ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
      have hu_eq : u = ‖u‖ • v := by
        dsimp only [v]
        rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
      have hα_ge : α u₀ * ‖u‖ ≤ α u := by
        conv_rhs => rw [hu_eq, hα_hom ‖u‖ hnorm_pos.le v]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hu₀_min hv_mem) hnorm_pos.le
      linarith [hbound u]

/-- **Coercivity of `pathCondObj`** (`lemma:coercive_property`, part 2): under the hypotheses of
`pathCondObj_linear_lower_bound`, `pathCondObj B g` tends to `+∞` along `Filter.cocompact`. -/
theorem pathCondObj_coercive {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    (B : Matrix ι κ ℝ) {g : ι → ℝ} (hg : ∀ i, 0 < g i)
    (hB_inj : Function.Injective B.mulVec)
    (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ LinearMap.range B.mulVecLin) :
    Filter.Tendsto (pathCondObj B g) (Filter.cocompact (κ → ℝ)) Filter.atTop := by
  obtain ⟨c, β, hβ, hlb⟩ := pathCondObj_linear_lower_bound B hg hB_inj h1
  have ht : Filter.Tendsto (fun u : κ → ℝ ↦ c + β * ‖u‖)
      (Filter.cocompact (κ → ℝ)) Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ c
      (Filter.Tendsto.const_mul_atTop hβ tendsto_norm_cocompact_atTop)
  exact Filter.tendsto_atTop_mono hlb ht

/-- **Existence and uniqueness of the global minimizer of `pathCondObj`**
(`lemma:existence_solution`, general matrix version). -/
theorem existsUnique_minimizer_pathCondObj {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    (B : Matrix ι κ ℝ) {g : ι → ℝ} (hg : ∀ i, 0 < g i)
    (hB_inj : Function.Injective B.mulVec)
    (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ LinearMap.range B.mulVecLin) :
    ∃! uStar : κ → ℝ, ∀ u : κ → ℝ, pathCondObj B g uStar ≤ pathCondObj B g u := by
  obtain ⟨c, β, hβ, hlb⟩ := pathCondObj_linear_lower_bound B hg hB_inj h1
  let R : ℝ := max 0 ((pathCondObj B g 0 - c) / β)
  have hR_nonneg : 0 ≤ R := le_max_left _ _
  have hball_ne : (Metric.closedBall (0 : κ → ℝ) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR_nonneg⟩
  obtain ⟨uStar, huStar_mem, huStar_min⟩ :=
    (isCompact_closedBall (0 : κ → ℝ) R).exists_isMinOn hball_ne
      (pathCondObj_continuous B hg).continuousOn
  have huStar_global : ∀ u : κ → ℝ, pathCondObj B g uStar ≤ pathCondObj B g u := by
    intro u
    by_cases hu : ‖u‖ ≤ R
    · exact huStar_min (by simpa [Metric.mem_closedBall, dist_zero_right] using hu)
    · push Not at hu
      have h0_le : pathCondObj B g uStar ≤ pathCondObj B g 0 :=
        huStar_min (Metric.mem_closedBall_self hR_nonneg)
      have hdiv_lt : (pathCondObj B g 0 - c) / β < ‖u‖ :=
        lt_of_le_of_lt (le_max_right _ _) hu
      have hmul_lt : pathCondObj B g 0 - c < β * ‖u‖ := by
        have h := (div_lt_iff₀ hβ).mp hdiv_lt
        linarith
      linarith [hlb u]
  refine ⟨uStar, huStar_global, fun u₁ hu₁ ↦ ?_⟩
  by_contra hne
  have heq : pathCondObj B g u₁ = pathCondObj B g uStar :=
    le_antisymm (hu₁ uStar) (huStar_global u₁)
  have hsc := (pathCondObj_strictConvexOn B hg hB_inj h1).2 (Set.mem_univ u₁) (Set.mem_univ uStar)
    hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hsc
  have hle_mid := huStar_global ((1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • uStar)
  linarith

/-- **Existence and uniqueness of the global minimizer for any finite acyclic DAG**
(`lemma:existence_solution`): for any finite acyclic DAG `G` and `g : DagParam G → ℝ` with
`∀ i, 0 < g i`, `pathCondObj (dagIncidenceMatrix G) g` admits a unique global minimizer. -/
theorem existsUnique_minimizer_dag_pathCondObj (hG : G.IsAcyclic)
    {g : DagParam G → ℝ} (hg : ∀ i, 0 < g i) :
    ∃! uStar : HiddenNeuron G → ℝ,
      ∀ u : HiddenNeuron G → ℝ,
        pathCondObj (dagIncidenceMatrix G) g uStar ≤ pathCondObj (dagIncidenceMatrix G) g u := by
  rcases isEmpty_or_nonempty (HiddenNeuron G) with hE | hNE
  · refine ⟨0, fun u ↦ ?_, fun u _ ↦ Subsingleton.elim u 0⟩
    rw [Subsingleton.elim u 0]
  · obtain ⟨h₀⟩ := hNE
    have : Nonempty (DagParam G) := ⟨Sum.inr h₀⟩
    exact existsUnique_minimizer_pathCondObj (dagIncidenceMatrix G) hg
      (dagIncidenceMatrix_mulVec_injective G) (notMem_range_mulVec_one G hG)

/-- **Constant-diagonal unique minimizer (general matrix version)** (`prop:constant-diagonal`):
for nonempty `ι`, `α > 0`, injective `B.mulVec`, and `(fun _ ↦ 1) ∉ LinearMap.range B.mulVecLin`,
the exact minimum value of `pathCondObj B (fun _ ↦ α)` is `|ι| * log(|ι| * α)`, achieved uniquely
at `u = 0`. -/
theorem constant_diagonal_unique_minimizer_general {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] (B : Matrix ι κ ℝ) {α : ℝ} (hα : 0 < α)
    (hB_inj : Function.Injective B.mulVec)
    (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ LinearMap.range B.mulVecLin) :
    pathCondObj B (fun _ ↦ α) 0 = (Fintype.card ι : ℝ) * Real.log ((Fintype.card ι : ℝ) * α) ∧
    (∀ u : κ → ℝ, pathCondObj B (fun _ ↦ α) 0 ≤ pathCondObj B (fun _ ↦ α) u) ∧
    (∀ u : κ → ℝ, pathCondObj B (fun _ ↦ α) u = pathCondObj B (fun _ ↦ α) 0 ↔ u = 0) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hzero : pathCondObj B (fun _ ↦ α) 0 =
      (Fintype.card ι : ℝ) * Real.log ((Fintype.card ι : ℝ) * α) := by
    rw [pathCondObj_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  let p : ι → ℝ := fun _ ↦ (Fintype.card ι : ℝ)⁻¹
  have hp : (Finset.univ : Finset ι).IsSimplexWeightOn p := by
    rw [Finset.isSimplexWeightOn_iff]
    refine ⟨fun _ _ ↦ inv_nonneg.mpr hcard_pos.le, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hvar : ∀ u : κ → ℝ,
      let f : ι → ℝ := fun i ↦ (B *ᵥ u) i + Real.log α
      (∑ i : ι, p i * f i - ∑ i : ι, p i * Real.log (p i)) =
        (Fintype.card ι : ℝ)⁻¹ * (∑ i : ι, (B *ᵥ u) i) +
          Real.log ((Fintype.card ι : ℝ) * α) := by
    intro u f
    have hsum1 : ∑ i : ι, p i * f i =
        (Fintype.card ι : ℝ)⁻¹ * (∑ i : ι, (B *ᵥ u) i) + Real.log α := by
      simp only [p, f, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]
    have hsum2 : ∑ i : ι, p i * Real.log (p i) = -Real.log (Fintype.card ι : ℝ) := by
      simp only [p, Real.log_inv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul]
    rw [hsum1, hsum2, Real.log_mul hcard_pos.ne' hα.ne']
    ring
  have hge : ∀ u : κ → ℝ, pathCondObj B (fun _ ↦ α) 0 ≤ pathCondObj B (fun _ ↦ α) u := by
    intro u
    let f : ι → ℝ := fun i ↦ (B *ᵥ u) i + Real.log α
    have hineq := Finset.sum_mul_sub_sum_mul_log_le_logSumExp hp f
    rw [hvar u] at hineq
    have hmul := mul_le_mul_of_nonneg_left hineq hcard_pos.le
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul] at hmul
    rw [hzero, pathCondObj_eq_logSumExp B (fun _ ↦ hα)]
    linarith
  refine ⟨hzero, hge, fun u ↦ ⟨fun heq ↦ ?_, fun hu ↦ by rw [hu]⟩⟩
  let f : ι → ℝ := fun i ↦ (B *ᵥ u) i + Real.log α
  have heq_var : ∑ i : ι, p i * f i - ∑ i : ι, p i * Real.log (p i) =
      Finset.univ.logSumExp f := by
    rw [hvar u]
    have hobj : (Fintype.card ι : ℝ) * Finset.univ.logSumExp f - ∑ i : ι, (B *ᵥ u) i =
        (Fintype.card ι : ℝ) * Real.log ((Fintype.card ι : ℝ) * α) := by
      rw [hzero] at heq
      simpa only [pathCondObj_eq_logSumExp B (fun _ ↦ hα)] using heq
    have hmul_eq : (Fintype.card ι : ℝ) *
        ((Fintype.card ι : ℝ)⁻¹ * (∑ i : ι, (B *ᵥ u) i) +
          Real.log ((Fintype.card ι : ℝ) * α)) =
        (Fintype.card ι : ℝ) * Finset.univ.logSumExp f := by
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul]
      linarith
    exact mul_left_cancel₀ hcard_pos.ne' hmul_eq
  have hsoft := (Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff hp f).mp heq_var
  set S := ∑ j : ι, Real.exp (f j)
  have hS_pos : 0 < S := Finset.sum_exp_pos Finset.univ_nonempty f
  have hf_const : ∀ i : ι, f i = Real.log (S / (Fintype.card ι : ℝ)) := fun i ↦ by
    have hi := hsoft i (Finset.mem_univ i)
    rw [Finset.softmax_apply] at hi
    have hexp : Real.exp (f i) = S / (Fintype.card ι : ℝ) := by
      dsimp only [p] at hi
      field_simp [hS_pos.ne', hcard_pos.ne'] at hi ⊢
      linarith
    rw [← hexp, Real.log_exp]
  set c := Real.log (S / (Fintype.card ι : ℝ)) - Real.log α
  have hBu_const : ∀ i : ι, (B *ᵥ u) i = c := fun i ↦ by
    have hi := hf_const i
    dsimp only [f, c] at hi ⊢
    linarith
  by_cases hc : c = 0
  · apply hB_inj
    ext i
    rw [hBu_const i, hc, Matrix.mulVec_zero, Pi.zero_apply]
  · exfalso
    refine h1 ⟨c⁻¹ • u, ?_⟩
    ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hBu_const i]
    exact inv_mul_cancel₀ hc

/-- **Constant-diagonal unique minimizer for a finite acyclic DAG** (`prop:constant-diagonal`):
for any finite acyclic DAG `G` and `α > 0`, `pathCondObj (dagIncidenceMatrix G) (fun _ ↦ α)` attains
its exact minimum value `|DagParam G| * log(|DagParam G| * α)` uniquely at `u = 0`. -/
theorem constant_diagonal_unique_minimizer (hG : G.IsAcyclic) {α : ℝ} (hα : 0 < α) :
    pathCondObj (dagIncidenceMatrix G) (fun _ ↦ α) 0 =
      (Fintype.card (DagParam G) : ℝ) * Real.log ((Fintype.card (DagParam G) : ℝ) * α) ∧
    (∀ u : HiddenNeuron G → ℝ,
      pathCondObj (dagIncidenceMatrix G) (fun _ ↦ α) 0 ≤
        pathCondObj (dagIncidenceMatrix G) (fun _ ↦ α) u) ∧
    (∀ u : HiddenNeuron G → ℝ,
      pathCondObj (dagIncidenceMatrix G) (fun _ ↦ α) u =
        pathCondObj (dagIncidenceMatrix G) (fun _ ↦ α) 0 ↔ u = 0) := by
  rcases isEmpty_or_nonempty (HiddenNeuron G) with hE | hNE
  · refine ⟨?_, fun u ↦ ?_, fun u ↦ ?_⟩
    · rw [pathCondObj_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · rw [Subsingleton.elim u 0]
    · simp [Subsingleton.elim u 0]
  · obtain ⟨h₀⟩ := hNE
    have : Nonempty (DagParam G) := ⟨Sum.inr h₀⟩
    exact constant_diagonal_unique_minimizer_general (dagIncidenceMatrix G) hα
      (dagIncidenceMatrix_mulVec_injective G) (notMem_range_mulVec_one G hG)

end ConvexityCoercivityExistence

end Papers.arxiv_2602_19799

end
end
