module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Koch, Akhilesh P. Nandan,
   "Generalized saddle-node ghosts and their composite structures in dynamical systems",
   arXiv:2604.05194 (v3), https://arxiv.org/abs/2604.05194v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.SaddleNodeGhost

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Multi-Dimensional Generalized Saddle-Node Normal Form (System 2)

Formalization of the canonical $(j, k)$ saddle-node normal-form family (System (2))
from Section 2.1 of D. Koch and A. P. Nandan (*Generalized saddle-node ghosts and their composite
structures in dynamical systems*, `arXiv:2604.05194v3`):
$$f(x, \mu)_i = \begin{cases}
  \mu_i + x_i^2 & \text{if } i < j, \\
  x_i & \text{if } j \le i < j + k, \\
  -x_i & \text{if } j + k \le i < n.
\end{cases}$$

## Main declarations

* `Papers.arxiv_2604_05194.multiDimNormalForm`, `multiDimNormalForm_def`,
  `multiDimNormalForm_apply`, `contDiff_omega_multiDimNormalForm`.
* `Papers.arxiv_2604_05194.diagEuclideanCLM`, `diagEuclideanCLM_def`, `diagEuclideanCLM_apply`,
  `charpoly_diagEuclideanCLM`, `hasFDerivAt_multiDimNormalForm`, `fderiv_multiDimNormalForm`,
  `fderiv_param_multiDimNormalForm_apply`, `iteratedFDeriv_two_multiDimNormalForm`,
  `charpoly_fderiv_multiDimNormalForm_zero`.
* `Papers.arxiv_2604_05194.multiDimNormalForm_saddleNode`,
  `multiDimNormalForm_param_nonpos_of_eq_zero`, `multiDimNormalForm_ghost`,
  `multiDimNormalForm_attractingGhost`, `multiDimNormalForm_nonAttractingGhost`,
  `multiDimNormalForm_attracting_iff`.
* `Papers.arxiv_2604_05194.multiDimNormalForm_eigenvalueCrossing`,
  `not_isGhostCandidateAt_multiDimNormalForm_zero`.

## Source correspondence

* D. Koch and A. P. Nandan, `arXiv:2604.05194v3` (2026), Section 2.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_05194

open Filter Metric Set Topology
open scoped ContDiff

/-! ### Normal form definition and real-analyticity -/

section NormalFormDef

private noncomputable def coordCLM (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap

private lemma coordCLM_apply (n : ℕ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordCLM n i x = x i := rfl

/-- Multi-dimensional normal-form vector field on $\mathbb{R}^n$ with $j$ saddle-node coordinates
$\mu_i + x_i^2$, $k$ unstable linear coordinates $x_i$, and $n - j - k$ stable linear coordinates
$-x_i$. -/
noncomputable def multiDimNormalForm (n j k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin j)) :
    EuclideanSpace ℝ (Fin n) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm fun i : Fin n ↦
    if h : i.1 < j then μ ⟨i.1, h⟩ + (x i) ^ 2
    else if i.1 < j + k then x i
    else -(x i)

/-- Definitional equality for `multiDimNormalForm`. -/
lemma multiDimNormalForm_def (n j k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin j)) :
    multiDimNormalForm n j k x μ =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm fun i : Fin n ↦
        if h : i.1 < j then μ ⟨i.1, h⟩ + (x i) ^ 2
        else if i.1 < j + k then x i
        else -(x i) := by rfl

/-- Coordinatewise evaluation of `multiDimNormalForm`. -/
@[simp, grind =]
lemma multiDimNormalForm_apply (n j k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin j)) (i : Fin n) :
    multiDimNormalForm n j k x μ i =
      if h : i.1 < j then μ ⟨i.1, h⟩ + (x i) ^ 2
      else if i.1 < j + k then x i
      else -(x i) := by rfl

/-- The normal-form family $(x, \mu) \mapsto f(x, \mu)$ is real-analytic ($C^\omega$) on
$\mathbb{R}^n \times \mathbb{R}^j$. -/
theorem contDiff_omega_multiDimNormalForm (n j k : ℕ) :
    ContDiff ℝ ω (Function.uncurry (multiDimNormalForm n j k)) := by
  let toE := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
  let fst := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin j))
  let snd := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin j))
  refine toE.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  have hx : ContDiff ℝ ω
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin j) ↦ p.1 i) :=
    ((coordCLM n i).comp fst).contDiff
  by_cases h1 : i.1 < j
  · have hμ : ContDiff ℝ ω
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin j) ↦ p.2 ⟨i.1, h1⟩) :=
      ((coordCLM j ⟨i.1, h1⟩).comp snd).contDiff
    simpa [h1] using hμ.add (hx.pow 2)
  · by_cases h2 : i.1 < j + k <;> [simpa [h1, h2] using hx; simpa [h1, h2] using hx.neg]

end NormalFormDef

/-! ### Derivatives and characteristic polynomial -/

section DerivativesAndCharpoly

/-- Diagonal continuous linear operator on `EuclideanSpace ℝ (Fin n)` with diagonal entries
`d : Fin n → ℝ`. -/
noncomputable def diagEuclideanCLM {n : ℕ} (d : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm fun i ↦ d i * x i
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun c x ↦ by ext i; simp [mul_left_comm] }

/-- Definitional equality for `diagEuclideanCLM`. -/
lemma diagEuclideanCLM_def {n : ℕ} (d : Fin n → ℝ) :
    diagEuclideanCLM d =
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm fun i ↦ d i * x i
          map_add' := fun x y ↦ by ext i; simp [mul_add]
          map_smul' := fun c x ↦ by ext i; simp [mul_left_comm] } := by rfl

/-- Coordinate evaluation of `diagEuclideanCLM`. -/
@[simp, grind =]
lemma diagEuclideanCLM_apply {n : ℕ} (d : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    diagEuclideanCLM d x i = d i * x i := by rfl

/-- The characteristic polynomial of `diagEuclideanCLM d` is
$\prod_{i \in \mathrm{Fin}\, n} (X - d_i)$. -/
theorem charpoly_diagEuclideanCLM {n : ℕ} (d : Fin n → ℝ) :
    (diagEuclideanCLM d).toLinearMap.charpoly =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (d i)) := by
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hmat : LinearMap.toMatrix e e (diagEuclideanCLM d).toLinearMap = Matrix.diagonal d := by
    ext r c; simp [e, LinearMap.toMatrix_apply, Matrix.diagonal_apply]
  rw [← LinearMap.charpoly_toMatrix (diagEuclideanCLM d).toLinearMap e, hmat,
    Matrix.charpoly, Matrix.charmatrix_diagonal, Matrix.det_diagonal]

/-- Exact spatial Fréchet derivative witness for `multiDimNormalForm`. -/
theorem hasFDerivAt_multiDimNormalForm (n j k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin j)) :
    HasFDerivAt (fun y ↦ multiDimNormalForm n j k y μ)
      (diagEuclideanCLM fun i : Fin n ↦
        if i.1 < j then 2 * x i else if i.1 < j + k then 1 else -1) x := by
  let toE := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
  have hpi : HasFDerivAt
      (fun y (i : Fin n) ↦
        if h : i.1 < j then μ ⟨i.1, h⟩ + (y i) ^ 2
        else if i.1 < j + k then y i else -(y i))
      (ContinuousLinearMap.pi fun i : Fin n ↦
        if i.1 < j then (2 * x i) • coordCLM n i
        else if i.1 < j + k then coordCLM n i else -(coordCLM n i)) x := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    have hc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) (coordCLM n i) x :=
      (coordCLM n i).hasFDerivAt
    by_cases h1 : i.1 < j
    · have hpow : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y i) ^ 2)
          ((2 * x i) • coordCLM n i) x := by simpa [coordCLM_apply] using hc.pow 2
      have hadd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ μ ⟨i.1, h1⟩ + (y i) ^ 2)
          ((2 * x i) • coordCLM n i) x := by
        convert (hasFDerivAt_const (μ ⟨i.1, h1⟩) x).add hpow using 1; exact (zero_add _).symm
      simpa [h1] using hadd
    · by_cases h2 : i.1 < j + k
      · simpa [h1, h2] using hc
      · have hneg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ -(y i))
            (-(coordCLM n i)) x := hc.neg
        simpa [h1, h2] using hneg
  have hcomp := toE.hasFDerivAt.comp x hpi
  have hclm : toE.comp (ContinuousLinearMap.pi fun i : Fin n ↦
      if i.1 < j then (2 * x i) • coordCLM n i
      else if i.1 < j + k then coordCLM n i else -(coordCLM n i)) =
      diagEuclideanCLM fun i : Fin n ↦
        if i.1 < j then 2 * x i else if i.1 < j + k then 1 else -1 := by
    ext y r; by_cases h1 : r.1 < j
    · simp [toE, h1, coordCLM_apply]
    · by_cases h2 : r.1 < j + k <;> simp [toE, h1, h2, coordCLM_apply]
  rwa [hclm] at hcomp

/-- Exact spatial Fréchet derivative of `multiDimNormalForm` at $(x, \mu)$. -/
theorem fderiv_multiDimNormalForm (n j k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin j)) :
    fderiv ℝ (fun y ↦ multiDimNormalForm n j k y μ) x =
      diagEuclideanCLM fun i : Fin n ↦
        if i.1 < j then 2 * x i else if i.1 < j + k then 1 else -1 :=
  (hasFDerivAt_multiDimNormalForm n j k x μ).fderiv

private noncomputable def paramDerivCLM (n j : ℕ) :
    EuclideanSpace ℝ (Fin j) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm fun i : Fin n ↦
          if h : i.1 < j then v ⟨i.1, h⟩ else 0
      map_add' := fun u v ↦ by ext i; by_cases h : i.1 < j <;> simp [h]
      map_smul' := fun c v ↦ by ext i; by_cases h : i.1 < j <;> simp [h] }

private lemma paramDerivCLM_apply (n j : ℕ) (v : EuclideanSpace ℝ (Fin j)) (i : Fin n) :
    paramDerivCLM n j v i = if h : i.1 < j then v ⟨i.1, h⟩ else 0 := rfl

/-- Exact parameter Fréchet derivative of `multiDimNormalForm` applied to $v$. -/
theorem fderiv_param_multiDimNormalForm_apply (n j k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (μ v : EuclideanSpace ℝ (Fin j)) (i : Fin n) :
    fderiv ℝ (fun μ' ↦ multiDimNormalForm n j k x μ') μ v i =
      if h : i.1 < j then v ⟨i.1, h⟩ else 0 := by
  let toE := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
  have hpi : HasFDerivAt
      (fun μ' (r : Fin n) ↦
        if h : r.1 < j then μ' ⟨r.1, h⟩ + (x r) ^ 2
        else if r.1 < j + k then x r else -(x r))
      (ContinuousLinearMap.pi fun r : Fin n ↦
        if h : r.1 < j then coordCLM j ⟨r.1, h⟩ else 0) μ := by
    refine hasFDerivAt_pi.mpr fun r ↦ ?_
    by_cases h : r.1 < j
    · have hc : HasFDerivAt (fun μ' : EuclideanSpace ℝ (Fin j) ↦ μ' ⟨r.1, h⟩)
          (coordCLM j ⟨r.1, h⟩) μ := (coordCLM j ⟨r.1, h⟩).hasFDerivAt
      have hadd : HasFDerivAt (fun μ' : EuclideanSpace ℝ (Fin j) ↦ μ' ⟨r.1, h⟩ + (x r) ^ 2)
          (coordCLM j ⟨r.1, h⟩) μ := by
        convert hc.add (hasFDerivAt_const ((x r) ^ 2) μ) using 1; exact (add_zero _).symm
      simpa [h] using hadd
    · simp only [h, ↓reduceDIte]; exact hasFDerivAt_const _ μ
  have hcomp := toE.hasFDerivAt.comp μ hpi
  have hclm : toE.comp (ContinuousLinearMap.pi fun r : Fin n ↦
      if h : r.1 < j then coordCLM j ⟨r.1, h⟩ else 0) = paramDerivCLM n j := by
    ext w s; by_cases hs : s.1 < j <;> simp [toE, hs, coordCLM_apply, paramDerivCLM_apply]
  rw [hclm] at hcomp
  have hf : HasFDerivAt (fun μ' ↦ multiDimNormalForm n j k x μ') (paramDerivCLM n j) μ := hcomp
  rw [hf.fderiv, paramDerivCLM_apply]

private noncomputable def secondFDerivBilinear (n j : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  LinearMap.toContinuousBilinearMap
    { toFun := fun u ↦
        { toFun := fun v ↦
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm fun i : Fin n ↦
              if i.1 < j then 2 * u i * v i else 0
          map_add' := fun v₁ v₂ ↦ by ext i; by_cases h : i.1 < j <;> simp [h, mul_add]
          map_smul' := fun c v ↦ by
            ext i; by_cases h : i.1 < j
            · simp [h]; ring
            · simp [h] }
      map_add' := fun u₁ u₂ ↦ by ext v i; by_cases h : i.1 < j <;> simp [h, add_mul, mul_add]
      map_smul' := fun c u ↦ by
        ext v i; by_cases h : i.1 < j
        · simp [h]; ring
        · simp [h] }

private lemma secondFDerivBilinear_apply (n j : ℕ)
    (u v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    secondFDerivBilinear n j u v i = if i.1 < j then 2 * u i * v i else 0 := rfl

/-- Exact second spatial Fréchet derivative of `multiDimNormalForm`. -/
theorem iteratedFDeriv_two_multiDimNormalForm (n j k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin j))
    (m : Fin 2 → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    iteratedFDeriv ℝ 2 (fun y ↦ multiDimNormalForm n j k y μ) x m i =
      if i.1 < j then 2 * m 0 i * m 1 i else 0 := by
  let c₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    diagEuclideanCLM fun r : Fin n ↦ if r.1 < j then 0 else if r.1 < j + k then 1 else -1
  have hfn : (fun y ↦ fderiv ℝ (fun z ↦ multiDimNormalForm n j k z μ) y) =
      fun y ↦ secondFDerivBilinear n j y + c₀ := by
    ext y v r; rw [fderiv_multiDimNormalForm]
    by_cases h1 : r.1 < j
    · simp [c₀, h1, secondFDerivBilinear_apply]
    · by_cases h2 : r.1 < j + k <;> simp [c₀, h1, h2, secondFDerivBilinear_apply]
  have hdf : HasFDerivAt (fun y ↦ fderiv ℝ (fun z ↦ multiDimNormalForm n j k z μ) y)
      (secondFDerivBilinear n j) x := by
    rw [hfn]
    convert (secondFDerivBilinear n j).hasFDerivAt.add (hasFDerivAt_const c₀ x) using 1
    exact (add_zero _).symm
  rw [iteratedFDeriv_two_apply, hdf.fderiv, secondFDerivBilinear_apply]

private lemma prod_filter_shift_eq_pow {n : ℕ} (a b : ℕ) (hab : a + b ≤ n)
    (g : Fin n → Polynomial ℝ) (p : Polynomial ℝ)
    (hg : ∀ i : Fin n, a ≤ i.1 → i.1 < a + b → g i = p) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < a + b), g i) = p ^ b := by
  have hcongr :
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < a + b), g i) =
        ∏ _ ∈ Finset.univ.filter (fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < a + b), p :=
    Finset.prod_congr rfl fun i hi ↦ hg i (Finset.mem_filter.mp hi).2.1
      (Finset.mem_filter.mp hi).2.2
  rw [hcongr, Finset.prod_const]; congr 1
  let f : Fin b → Fin n := fun t ↦ ⟨a + t.1, by omega⟩
  have hf_inj : Function.Injective f := fun x y h ↦ by
    have hv : (f x).1 = (f y).1 := congr_arg Fin.val h
    change a + x.1 = a + y.1 at hv; exact Fin.ext (by omega)
  have himg : Finset.univ.filter (fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < a + b) =
      Finset.univ.map ⟨f, hf_inj⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨i.1 - a, by omega⟩, Fin.ext (by change a + (i.1 - a) = i.1; omega)⟩,
      fun ⟨t, ht⟩ ↦ ⟨ht ▸ Nat.le_add_right a t.1, ht ▸ Nat.add_lt_add_left t.isLt a⟩⟩
  rw [himg, Finset.card_map, Finset.card_fin]

/-- Characteristic polynomial of the linearization of `multiDimNormalForm` at $(0, \mu)$ when
$j + k \le n$. -/
theorem charpoly_fderiv_multiDimNormalForm_zero {n j k : ℕ}
    (hjk : j + k ≤ n) (μ : EuclideanSpace ℝ (Fin j)) :
    (fderiv ℝ (fun x ↦ multiDimNormalForm n j k x μ) 0).toLinearMap.charpoly =
      Polynomial.X ^ j * (Polynomial.X - 1) ^ k * (Polynomial.X + 1) ^ (n - j - k) := by
  classical
  rw [fderiv_multiDimNormalForm, charpoly_diagEuclideanCLM]
  simp only [PiLp.zero_apply, mul_zero]
  let g : Fin n → Polynomial ℝ := fun i ↦
    Polynomial.X - Polynomial.C (if i.1 < j then 0 else if i.1 < j + k then 1 else -1)
  change (∏ i : Fin n, g i) = _
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ i.1 < j),
    ← Finset.prod_filter_mul_prod_filter_not
      (Finset.univ.filter fun i : Fin n ↦ ¬ i.1 < j) (fun i : Fin n ↦ i.1 < j + k)]
  have hj_prod : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < j), g i) =
      Polynomial.X ^ j := by
    rw [show Finset.univ.filter (fun i : Fin n ↦ i.1 < j) =
        Finset.univ.filter (fun i : Fin n ↦ 0 ≤ i.1 ∧ i.1 < 0 + j) from by ext i; simp]
    exact prod_filter_shift_eq_pow 0 j (by omega) g Polynomial.X fun i _ hi ↦ by
      simp [g, show i.1 < j by omega]
  have hk_prod :
      (∏ i ∈ (Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < j)).filter
          (fun i : Fin n ↦ i.1 < j + k), g i) = (Polynomial.X - 1) ^ k := by
    rw [show (Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < j)).filter
          (fun i : Fin n ↦ i.1 < j + k) =
        Finset.univ.filter (fun i : Fin n ↦ j ≤ i.1 ∧ i.1 < j + k) from by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega]
    exact prod_filter_shift_eq_pow j k hjk g (Polynomial.X - 1) fun i h1 h2 ↦ by
      simp [g, show ¬ i.1 < j by omega, h2]
  have hs_prod :
      (∏ i ∈ (Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < j)).filter
          (fun i : Fin n ↦ ¬ i.1 < j + k), g i) = (Polynomial.X + 1) ^ (n - j - k) := by
    rw [show (Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < j)).filter
          (fun i : Fin n ↦ ¬ i.1 < j + k) =
        Finset.univ.filter (fun i : Fin n ↦ j + k ≤ i.1 ∧ i.1 < j + k + (n - j - k)) from by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega]
    exact prod_filter_shift_eq_pow (j + k) (n - j - k) (by omega) g (Polynomial.X + 1)
      fun i h1 _ ↦ by
        simp [g, show ¬ i.1 < j by omega, show ¬ i.1 < j + k by omega, sub_eq_add_neg]
  rw [hj_prod, hk_prod, hs_prod, mul_assoc]

end DerivativesAndCharpoly

/-! ### Generalized $(j, k)$ saddle-node equilibrium at $(0, 0)$ -/

section SaddleNodeEquilibriumProof

private noncomputable def kerNormalFormZeroEquiv {n j k : ℕ} (hjk : j + k ≤ n)
    (μ : EuclideanSpace ℝ (Fin j)) :
    LinearMap.ker (fderiv ℝ (fun x ↦ multiDimNormalForm n j k x μ) 0).toLinearMap ≃ₗ[ℝ]
      (Fin j → ℝ) where
  toFun u i := u.1 ⟨i.1, by omega⟩
  invFun c :=
    ⟨(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm fun r : Fin n ↦
        if h : r.1 < j then c ⟨r.1, h⟩ else 0, by
      change (fderiv ℝ (fun x ↦ multiDimNormalForm n j k x μ) 0) _ = 0
      rw [fderiv_multiDimNormalForm]; ext r; by_cases hr : r.1 < j <;> simp [hr]⟩
  left_inv u := by
    ext r
    let v : EuclideanSpace ℝ (Fin n) := u.1
    let D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      diagEuclideanCLM fun i : Fin n ↦
        if i.1 < j then (2 : ℝ) * (0 : EuclideanSpace ℝ (Fin n)) i
        else if i.1 < j + k then 1 else -1
    have hu : D v = 0 := by
      have h : (fderiv ℝ (fun x ↦ multiDimNormalForm n j k x μ) 0) v = 0 := u.2
      rwa [fderiv_multiDimNormalForm] at h
    by_cases hr : r.1 < j
    · simp [hr]
    · have hur := congr_arg (fun w : EuclideanSpace ℝ (Fin n) ↦ w r) hu
      rw [diagEuclideanCLM_apply] at hur
      by_cases hr2 : r.1 < j + k
      · simp only [hr, ↓reduceIte, hr2, one_mul, PiLp.zero_apply] at hur; simp [v, hr, hur]
      · simp only [hr, ↓reduceIte, hr2, neg_mul, one_mul, PiLp.zero_apply, neg_eq_zero] at hur
        simp [v, hr, hur]
  right_inv c := by ext i; simp [i.isLt]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma complex_roots_multiDimNormalForm_zero {n j k : ℕ}
    (hjk : j + k ≤ n) (μ : EuclideanSpace ℝ (Fin j)) :
    (Dynamics.complexCharpoly
        (fderiv ℝ (fun x ↦ multiDimNormalForm n j k x μ) 0).toLinearMap).roots =
      Multiset.replicate j (0 : ℂ) + Multiset.replicate k (1 : ℂ) +
        Multiset.replicate (n - j - k) (-1 : ℂ) := by
  rw [Dynamics.complexCharpoly_def, charpoly_fderiv_multiDimNormalForm_zero hjk μ]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sub,
    Polynomial.map_add, Polynomial.map_one]
  have h1 : (Polynomial.X : Polynomial ℂ) ^ j ≠ 0 := pow_ne_zero j Polynomial.X_ne_zero
  have h2 : ((Polynomial.X : Polynomial ℂ) - 1) ^ k ≠ 0 :=
    pow_ne_zero k (Polynomial.X_sub_C_ne_zero 1)
  have h3 : ((Polynomial.X : Polynomial ℂ) + 1) ^ (n - j - k) ≠ 0 := by
    rw [show (Polynomial.X : Polynomial ℂ) + 1 = Polynomial.X - Polynomial.C (-1 : ℂ) by
      simp [sub_eq_add_neg]]
    exact pow_ne_zero _ (Polynomial.X_sub_C_ne_zero (-1))
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
    Polynomial.roots_mul (mul_ne_zero h1 h2),
    Polynomial.roots_pow, Polynomial.roots_X, Multiset.nsmul_singleton,
    Polynomial.roots_pow, ← Polynomial.C_1, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
    show (Polynomial.X : Polynomial ℂ) + Polynomial.C 1 = Polynomial.X - Polynomial.C (-1 : ℂ) by
      simp [sub_eq_add_neg],
    Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

private lemma countP_add_eq {α : Type*} (s t : Multiset α) (p : α → Prop) [DecidablePred p] :
    (s + t).countP p = s.countP p + t.countP p := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.cons_add, Multiset.countP_cons, Multiset.countP_cons, ih]; omega

private lemma countP_replicate_eq {α : Type*} (m : ℕ) (a : α) (p : α → Prop) [DecidablePred p] :
    (Multiset.replicate m a).countP p = if p a then m else 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Multiset.replicate_succ, Multiset.countP_cons, ih]; split_ifs <;> omega

/-- For every $1 \le j$ and $j + k \le n$, the origin $(0, 0)$ is a generalized $(j, k)$
saddle-node equilibrium of `multiDimNormalForm n j k`. -/
theorem multiDimNormalForm_saddleNode {n j k : ℕ} (hj : 1 ≤ j) (hjk : j + k ≤ n) :
    Dynamics.IsSaddleNodeEquilibrium (multiDimNormalForm n j k) j k 0 0 := by
  rw [Dynamics.isSaddleNodeEquilibrium_iff]
  refine ⟨⟨hj, hjk⟩, contDiff_omega_multiDimNormalForm n j k, ?_, ?_, ?_, ?_⟩
  · ext i; by_cases h1 : i.1 < j <;> [simp [h1]; (by_cases h2 : i.1 < j + k <;> simp [h1, h2])]
  · exact ⟨by rw [complex_roots_multiDimNormalForm_zero hjk 0]; simp [Multiset.count_replicate],
      by rw [(kerNormalFormZeroEquiv hjk 0).finrank_eq, Module.finrank_fin_fun]⟩
  · refine ⟨Set.univ, fun i _ ↦ EuclideanSpace.single ⟨i.1, by omega⟩ (1 : ℝ),
      fun i _ ↦ coordCLM n ⟨i.1, by omega⟩, fun _ _ ↦ 0, isOpen_univ, mem_univ _,
      fun _ ↦ continuousOn_const, fun _ ↦ continuousOn_const, fun _ ↦ continuousOn_const,
      fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ρ _; rw [Fintype.linearIndependent_iff]; intro c hc i₀
      have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨i₀.1, by omega⟩) hc
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i₀] at hi
      · simpa using hi
      · intro b _ hb
        exact by simp [show (⟨b.1, by omega⟩ : Fin n) ≠ ⟨i₀.1, by omega⟩ from
          fun h ↦ hb (Fin.ext (Fin.mk.inj h))]
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    · intro ρ _; rw [Fintype.linearIndependent_iff]; intro c hc i₀
      have hi := DFunLike.congr_fun hc (EuclideanSpace.single ⟨i₀.1, by omega⟩ (1 : ℝ))
      rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single i₀] at hi
      · simpa [coordCLM_apply] using hi
      · intro b _ hb
        exact by simp [coordCLM_apply, show (⟨i₀.1, by omega⟩ : Fin n) ≠ ⟨b.1, by omega⟩ from
          fun h ↦ hb (Fin.ext (Fin.mk.inj h)).symm]
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    · intro ρ _ i; dsimp only; rw [fderiv_multiDimNormalForm]; ext r
      by_cases hr : r.1 = i.1
      · simp [show r.1 < j from hr ▸ i.isLt]
      · simp [Fin.ext_iff, hr]
    · intro ρ _ i; dsimp only; rw [fderiv_multiDimNormalForm]; ext y
      simp [coordCLM_apply, i.isLt]
    · intro i; refine ⟨i, ?_⟩
      rw [coordCLM_apply, fderiv_param_multiDimNormalForm_apply]; simp [i.isLt]
    · intro u hu hker
      obtain ⟨r, hur⟩ : ∃ r : Fin n, u r ≠ 0 := by
        by_contra! hall; exact hu (by ext r; exact hall r)
      have hrj : r.1 < j := by
        by_contra hnj
        have hru := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v r) hker
        dsimp only at hru; rw [fderiv_multiDimNormalForm, diagEuclideanCLM_apply] at hru
        by_cases hr2 : r.1 < j + k
        · simp only [hnj, ↓reduceIte, hr2, one_mul, PiLp.zero_apply] at hru; exact hur hru
        · simp only [hnj, ↓reduceIte, hr2, neg_mul, one_mul, PiLp.zero_apply, neg_eq_zero] at hru
          exact hur hru
      refine ⟨⟨r.1, hrj⟩, ?_⟩
      rw [coordCLM_apply, iteratedFDeriv_two_multiDimNormalForm]; simp [hrj, hur]
  · classical
    refine ⟨?_, ?_⟩
    · rw [Dynamics.posRealPartEigenCount_def, complex_roots_multiDimNormalForm_zero hjk 0,
        countP_add_eq, countP_add_eq, countP_replicate_eq, countP_replicate_eq,
        countP_replicate_eq]; norm_num
    · rw [Dynamics.negRealPartEigenCount_def, complex_roots_multiDimNormalForm_zero hjk 0,
        countP_add_eq, countP_add_eq, countP_replicate_eq, countP_replicate_eq,
        countP_replicate_eq]; norm_num

end SaddleNodeEquilibriumProof

/-! ### Saddle-node ghosts and linear eigenvalue crossings -/

section SaddleNodeGhostProof

/-- Any equilibrium parameter vector $\hat{\mu}$ of `multiDimNormalForm n j k` satisfies
$\hat{\mu}_i \le 0$ for all $i \in \mathrm{Fin}\, j$ whenever $j \le n$. -/
theorem multiDimNormalForm_param_nonpos_of_eq_zero {n j k : ℕ} (hjn : j ≤ n)
    {xHat : EuclideanSpace ℝ (Fin n)} {μHat : EuclideanSpace ℝ (Fin j)}
    (h : multiDimNormalForm n j k xHat μHat = 0) :
    ∀ i : Fin j, μHat i ≤ 0 := by
  intro i
  have hr : (multiDimNormalForm n j k xHat μHat) ⟨i.1, Nat.lt_of_lt_of_le i.isLt hjn⟩ = 0 :=
    congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨i.1, Nat.lt_of_lt_of_le i.isLt hjn⟩) h
  rw [multiDimNormalForm_apply] at hr; simp only [i.isLt, ↓reduceDIte] at hr
  nlinarith [sq_nonneg (xHat ⟨i.1, Nat.lt_of_lt_of_le i.isLt hjn⟩)]

private lemma kineticSlowness_multiDimNormalForm_zero_lt {n j k : ℕ}
    {μ : EuclideanSpace ℝ (Fin j)} (hμ : ∀ i : Fin j, 0 ≤ μ i)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    Dynamics.kineticSlowness (multiDimNormalForm n j k) μ 0 <
      Dynamics.kineticSlowness (multiDimNormalForm n j k) μ x := by
  rw [Dynamics.kineticSlowness_apply, Dynamics.kineticSlowness_apply,
    mul_lt_mul_iff_right₀ (by norm_num), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have hle : ∀ i : Fin n,
      ‖multiDimNormalForm n j k 0 μ i‖ ^ 2 ≤ ‖multiDimNormalForm n j k x μ i‖ ^ 2 := by
    intro i
    simp only [Real.norm_eq_abs, sq_abs, multiDimNormalForm_apply, PiLp.zero_apply]
    by_cases h1 : i.1 < j
    · simp only [h1, ↓reduceDIte]; nlinarith [hμ ⟨i.1, h1⟩, sq_nonneg (x i)]
    · by_cases h2 : i.1 < j + k <;>
        (simp only [h1, ↓reduceDIte, h2, ↓reduceIte]; nlinarith [sq_nonneg (x i)])
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, x i₀ ≠ 0 := by by_contra! hall; exact hx (by ext i; exact hall i)
  refine Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs, multiDimNormalForm_apply, PiLp.zero_apply]
  by_cases h1 : i₀.1 < j
  · simp only [h1, ↓reduceDIte]
    nlinarith [hμ ⟨i₀.1, h1⟩, sq_pos_iff.mpr hi₀, sq_nonneg (x i₀ ^ 2)]
  · by_cases h2 : i₀.1 < j + k <;> simp [h1, h2, sq_pos_iff.mpr hi₀]

private lemma isGhostCandidateAt_multiDimNormalForm_zero {n j k : ℕ}
    (hj : 1 ≤ j) (hjk : j + k ≤ n) {r : ℝ} (hr : 0 < r)
    {μ : EuclideanSpace ℝ (Fin j)} (hμ : ∀ i : Fin j, 0 < μ i) :
    Dynamics.IsGhostCandidateAt (multiDimNormalForm n j k) μ (Metric.closedBall 0 r) 0 := by
  have hj0 : 0 < j := hj
  rw [Dynamics.isGhostCandidateAt_iff]
  refine ⟨Metric.mem_closedBall_self hr.le, ?_,
    fun x _ hx ↦ kineticSlowness_multiDimNormalForm_zero_lt (fun i ↦ (hμ i).le) hx, ?_⟩
  · rw [Dynamics.kineticSlowness_pos_iff]; intro hzero
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩) hzero
    rw [multiDimNormalForm_apply] at hc; simp only [hj0, ↓reduceDIte, PiLp.zero_apply] at hc
    linarith [hμ ⟨0, hj0⟩]
  · rintro ⟨γ, hγ, hball⟩
    let i₀ : Fin n := ⟨0, by omega⟩
    let j₀ : Fin j := ⟨0, hj0⟩
    let g : ℝ → ℝ := fun t ↦ γ t i₀
    have hg : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt g ((multiDimNormalForm n j k (γ t) μ) i₀) (Set.Ici 0) t :=
      fun t ht ↦ (coordCLM n i₀).hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)
    let T : ℝ := max 0 ((r - g 0 + 1) / μ j₀)
    have hT0 : 0 ≤ T := le_max_left 0 _
    have hmvt : 0 ≤ T → μ j₀ * (T - 0) ≤ g T - g 0 :=
      (convex_Ici (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv
        (fun t ht ↦ (hg t ht).continuousWithinAt)
        (by rw [interior_Ici]; exact fun t (ht : 0 < t) ↦
          ((hg t ht.le).hasDerivAt (Ici_mem_nhds ht)).differentiableAt.differentiableWithinAt)
        (by rw [interior_Ici]; intro t (ht : 0 < t)
            rw [((hg t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv, multiDimNormalForm_apply]
            dsimp only [i₀, j₀]; simp only [hj0, ↓reduceDIte]; linarith [sq_nonneg (γ t i₀)])
        0 (by simp) T hT0
    have habs : |g T| ≤ r := by
      simpa [g, Real.norm_eq_abs] using (PiLp.norm_apply_le (γ T) i₀).trans
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hball T hT0)
    linarith [hmvt hT0, (div_le_iff₀' (hμ j₀)).mp (le_max_right 0 _ : (r - g 0 + 1) / μ j₀ ≤ T),
      (abs_le.mp habs).2]

private lemma eq_zero_of_isGhostCandidateAt_multiDimNormalForm {n j k : ℕ}
    {r : ℝ} {μ : EuclideanSpace ℝ (Fin j)} {xg : EuclideanSpace ℝ (Fin n)}
    (h : Dynamics.IsGhostCandidateAt (multiDimNormalForm n j k) μ (Metric.closedBall 0 r) xg) :
    xg = 0 := by
  rcases Dynamics.isGhostCandidateAt_iff.mp h with ⟨hmem, -, hmin, -⟩
  have hks : Dynamics.kineticSlowness (multiDimNormalForm n j k) μ (-xg) =
      Dynamics.kineticSlowness (multiDimNormalForm n j k) μ xg := by
    rw [Dynamics.kineticSlowness_apply, Dynamics.kineticSlowness_apply, PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, multiDimNormalForm_apply, PiLp.neg_apply]
    by_cases h1 : i.1 < j <;> [simp [h1]; (by_cases h2 : i.1 < j + k <;> simp [h1, h2])]
  have hneg_eq : -xg = xg := by
    by_contra hne
    linarith [hmin (-xg) (by simpa [Metric.mem_closedBall, dist_zero_right] using hmem) hne]
  exact (smul_eq_zero.mp (show (2 : ℝ) • xg = 0 by
    rw [two_smul ℝ xg]; nth_rw 1 [← hneg_eq]; exact neg_add_cancel xg)).resolve_left (by norm_num)

/-- For every $1 \le j$, $j + k \le n$, radius $r > 0$, and strictly positive parameter vector
$\mu \in (0, \infty)^j$, the origin $x_g = 0$ is a generalized $(j, k)$ saddle-node ghost of
`multiDimNormalForm n j k` on `Metric.closedBall 0 r`. -/
theorem multiDimNormalForm_ghost {n j k : ℕ}
    (hj : 1 ≤ j) (hjk : j + k ≤ n) {r : ℝ} (hr : 0 < r)
    {μ : EuclideanSpace ℝ (Fin j)} (hμ : ∀ i : Fin j, 0 < μ i) :
    Dynamics.IsSaddleNodeGhost (multiDimNormalForm n j k) j k μ (Metric.closedBall 0 r) 0 := by
  rw [Dynamics.isSaddleNodeGhost_iff]
  refine ⟨contDiff_omega_multiDimNormalForm n j k, Metric.isClosed_closedBall,
    Metric.isBounded_closedBall, isGhostCandidateAt_multiDimNormalForm_zero hj hjk hr hμ,
    0, 0, multiDimNormalForm_saddleNode hj hjk, ?_, ?_, ?_⟩
  · rw [Metric.mem_closure_iff]; intro ε hε
    let c : ℝ := ε / (2 * (j : ℝ))
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    have hcpos : 0 < c := by positivity
    let μ' : EuclideanSpace ℝ (Fin j) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin j ↦ ℝ)).symm fun _ ↦ c
    refine ⟨μ', Dynamics.mem_ghostParamSet_iff.mpr
      ⟨0, isGhostCandidateAt_multiDimNormalForm_zero hj hjk hr (fun _ ↦ hcpos)⟩, ?_⟩
    rw [dist_zero_left]; refine (abs_lt_of_sq_lt_sq' ?_ hε.le).2
    rw [PiLp.norm_sq_eq_of_L2, show (∑ i : Fin j, ‖μ' i‖ ^ 2) = (j : ℝ) * c ^ 2 by
      simp [μ', Real.norm_eq_abs, sq_abs]]
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hjc : (j : ℝ) * c = ε / 2 := by dsimp [c]; field_simp
    calc (j : ℝ) * c ^ 2 ≤ (j : ℝ) ^ 2 * c ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg c)
      _ = (ε / 2) ^ 2 := by rw [show (j : ℝ) ^ 2 * c ^ 2 = ((j : ℝ) * c) ^ 2 by ring, hjc]
      _ < ε ^ 2 := by nlinarith
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with μ' hμ'
    obtain ⟨xg, hxg⟩ := Dynamics.mem_ghostParamSet_iff.mp hμ'
    exact (Dynamics.ghostPoint_eq_of_isGhostCandidateAt
      ((eq_zero_of_isGhostCandidateAt_multiDimNormalForm hxg) ▸ hxg)).symm
  · intro jHat kHat xHatSn ρHatCrit hsn hne
    have hnonpos := multiDimNormalForm_param_nonpos_of_eq_zero (by omega) hsn.eq_zero
    refine (abs_lt_of_sq_lt_sq' ?_ (norm_nonneg _)).2
    rw [sub_zero, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin j, ρHatCrit i₀ ≠ 0 := by
      by_contra! hall; exact hne (by ext i; exact hall i)
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; nlinarith [hμ i, hnonpos i]
    · simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      nlinarith [hμ i₀, lt_of_le_of_ne (hnonpos i₀) hi₀]

/-- When $k = 0$ and $1 \le j \le n$, `multiDimNormalForm n j 0` exhibits an attracting ghost at
$x_g = 0$ on `Metric.closedBall 0 r` ($r > 0$) for every $\mu \in (0, \infty)^j$. -/
theorem multiDimNormalForm_attractingGhost {n j : ℕ}
    (hj : 1 ≤ j) (hjn : j ≤ n) {r : ℝ} (hr : 0 < r)
    {μ : EuclideanSpace ℝ (Fin j)} (hμ : ∀ i : Fin j, 0 < μ i) :
    Dynamics.IsAttractingGhost (multiDimNormalForm n j 0) j μ (Metric.closedBall 0 r) 0 :=
  Dynamics.isAttractingGhost_iff.mpr (multiDimNormalForm_ghost hj (by simpa using hjn) hr hμ)

/-- When $0 < k$, $1 \le j$, and $j + k \le n$, `multiDimNormalForm n j k` exhibits a
non-attracting ghost at $x_g = 0$ on `Metric.closedBall 0 r` ($r > 0$) for every
$\mu \in (0, \infty)^j$. -/
theorem multiDimNormalForm_nonAttractingGhost {n j k : ℕ}
    (hj : 1 ≤ j) (hk : 0 < k) (hjk : j + k ≤ n) {r : ℝ} (hr : 0 < r)
    {μ : EuclideanSpace ℝ (Fin j)} (hμ : ∀ i : Fin j, 0 < μ i) :
    Dynamics.IsNonAttractingGhost (multiDimNormalForm n j k) j k μ (Metric.closedBall 0 r) 0 :=
  Dynamics.isNonAttractingGhost_iff.mpr ⟨hk, multiDimNormalForm_ghost hj hjk hr hμ⟩

/-- For `multiDimNormalForm n j k` ($1 \le j$, $j + k \le n$, $r > 0$, $\mu \in (0, \infty)^j$),
the ghost at $0$ is attracting if and only if $k = 0$. -/
theorem multiDimNormalForm_attracting_iff {n j k : ℕ} (hj : 1 ≤ j) (hjk : j + k ≤ n)
    {r : ℝ} (hr : 0 < r) {μ : EuclideanSpace ℝ (Fin j)} (hμ : ∀ i : Fin j, 0 < μ i) :
    k = 0 ↔
      Dynamics.IsAttractingGhost (multiDimNormalForm n j k) j μ (Metric.closedBall 0 r) 0 := by
  refine ⟨by rintro rfl; exact multiDimNormalForm_attractingGhost hj (by simpa using hjk) hr hμ,
    fun hattr ↦ ?_⟩
  rcases Dynamics.isSaddleNodeGhost_iff.mp (Dynamics.isAttractingGhost_iff.mp hattr) with
    ⟨_, _, _, _, xSn, ρCrit, hsn0, _, _, hmin⟩
  have hρ0 : ρCrit = 0 := by
    by_contra hne
    have hnonpos := multiDimNormalForm_param_nonpos_of_eq_zero (by omega) hsn0.eq_zero
    have hsq : ‖μ - 0‖ ^ 2 < ‖μ - ρCrit‖ ^ 2 := by
      rw [sub_zero, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin j, ρCrit i₀ ≠ 0 := by
        by_contra! hall; exact hne (by ext i; exact hall i)
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; nlinarith [hμ i, hnonpos i]
      · simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        nlinarith [hμ i₀, lt_of_le_of_ne (hnonpos i₀) hi₀]
    exact lt_asymm ((abs_lt_of_sq_lt_sq' hsq (norm_nonneg _)).2)
      (hmin j k 0 0 (multiDimNormalForm_saddleNode hj hjk) (Ne.symm hne))
  subst hρ0
  have hx0 : xSn = 0 := by
    ext i
    have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hsn0.eq_zero
    rw [multiDimNormalForm_apply] at hi; split_ifs at hi <;> simp_all
  subst hx0
  have h0 := (Dynamics.isSaddleNodeEquilibrium_iff.mp hsn0).2.2.2.2.2.1
  have hk := (Dynamics.isSaddleNodeEquilibrium_iff.mp
    (multiDimNormalForm_saddleNode (n := n) (j := j) (k := k) hj hjk)).2.2.2.2.2.1
  exact hk.symm.trans h0

/-- Unconditional verification of the eigenvalue-crossing conclusion of
`Dynamics.GhostEigenvalueCrossingConjecture` for `multiDimNormalForm n j k` on
`Metric.closedBall 0 r` ($r > 0$, $\mu \in (0, \infty)^j$): the $j$ standard unit basis vectors
$u_i = e_i$ are linearly independent and admit continuous linear eigenvalue branches
$\lambda_i(t) = 2 t$ crossing $0$ from negative to positive inside `Metric.closedBall 0 r`. -/
theorem multiDimNormalForm_eigenvalueCrossing {n j k : ℕ}
    (hj : 1 ≤ j) (hjk : j + k ≤ n) {r : ℝ} (hr : 0 < r)
    {μ : EuclideanSpace ℝ (Fin j)} (hμ : ∀ l : Fin j, 0 < μ l) :
    Dynamics.IsSaddleNodeGhost (multiDimNormalForm n j k) j k μ (Metric.closedBall 0 r) 0 ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (Metric.closedBall 0 r) ∧
      ∃ (u : Fin j → EuclideanSpace ℝ (Fin n)) (δ c : Fin j → ℝ) (ev : Fin j → ℝ → ℝ),
        LinearIndependent ℝ u ∧
        ∀ i : Fin j, ‖u i‖ = 1 ∧ 0 < δ i ∧ 0 < c i ∧
          ContinuousOn (ev i) (Metric.ball (0 : ℝ) (δ i)) ∧ ev i 0 = 0 ∧
          (∀ t ∈ Metric.ball (0 : ℝ) (δ i),
            (0 : EuclideanSpace ℝ (Fin n)) + t • u i ∈ Metric.closedBall 0 r) ∧
          (∀ t ∈ Metric.ball (0 : ℝ) (δ i),
            (ev i t : ℂ) ∈ Dynamics.complexifiedSpectrum
              (fderiv ℝ (fun x ↦ multiDimNormalForm n j k x μ) (0 + t • u i)).toLinearMap) ∧
          (∀ t ∈ Metric.ball (0 : ℝ) (δ i), t < 0 → ev i t < 0) ∧
          (∀ t ∈ Metric.ball (0 : ℝ) (δ i), 0 < t → 0 < ev i t) ∧
          Filter.Tendsto (fun t ↦ (ev i t - c i * t) / t) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  let u : Fin j → EuclideanSpace ℝ (Fin n) := fun i ↦
    EuclideanSpace.single ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_add_right_le hjk)⟩ (1 : ℝ)
  refine ⟨multiDimNormalForm_ghost hj hjk hr hμ,
    Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr),
    u, fun _ ↦ r, fun _ ↦ 2, fun _ t ↦ 2 * t, ?_, fun i ↦ ?_⟩
  · rw [Fintype.linearIndependent_iff]; intro c hc i₀
    have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦
      v ⟨i₀.1, Nat.lt_of_lt_of_le i₀.isLt (Nat.le_of_add_right_le hjk)⟩) hc
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i₀] at hi
    · simpa [u] using hi
    · intro b _ hb
      exact by simp [u, show (⟨b.1, by omega⟩ : Fin n) ≠ ⟨i₀.1, by omega⟩ from
        fun h ↦ hb (Fin.ext (Fin.mk.inj h))]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  · have hu_norm : ‖u i‖ = 1 := by simp [u, PiLp.norm_single]
    refine ⟨hu_norm, hr, zero_lt_two, (continuous_const.mul continuous_id).continuousOn,
      mul_zero 2, ?_, ?_, fun t _ ht ↦ by linarith, fun t _ ht ↦ by linarith, by simp⟩
    · intro (t : ℝ) ht
      rw [zero_add, Metric.mem_closedBall, dist_zero_right, norm_smul t (u i), hu_norm, mul_one]
      have ht' : ‖t‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using ht
      exact ht'.le
    · intro t _
      let i₀ : Fin n := ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_add_right_le hjk)⟩
      rw [Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly, fderiv_multiDimNormalForm,
        charpoly_diagEuclideanCLM, map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Complex.coe_algebraMap]
      have hi₀j : i₀.1 < j := i.isLt
      simp [u, i₀, hi₀j]

/-- Sharpness at the bifurcation parameter $\mu = 0$: whenever $0 \in \mathcal{A}$, no point
$x_g \in \mathcal{A}$ is a ghost candidate for `multiDimNormalForm n j k`. -/
theorem not_isGhostCandidateAt_multiDimNormalForm_zero {n j k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ A)
    (xg : EuclideanSpace ℝ (Fin n)) :
    ¬ Dynamics.IsGhostCandidateAt (multiDimNormalForm n j k) 0 A xg := by
  intro hc
  rcases Dynamics.isGhostCandidateAt_iff.mp hc with ⟨_, hpos, hmin, _⟩
  have hzero : Dynamics.kineticSlowness (multiDimNormalForm n j k)
      (0 : EuclideanSpace ℝ (Fin j)) (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
    rw [Dynamics.kineticSlowness_eq_zero_iff]
    ext i; by_cases h1 : i.1 < j <;> [simp [h1]; (by_cases h2 : i.1 < j + k <;> simp [h1, h2])]
  rcases eq_or_ne xg 0 with rfl | hne
  · linarith
  · linarith [hmin 0 h0 hne.symm,
      Dynamics.kineticSlowness_nonneg (multiDimNormalForm n j k) (0 : EuclideanSpace ℝ (Fin j)) xg]

end SaddleNodeGhostProof

end Papers.arxiv_2604_05194
