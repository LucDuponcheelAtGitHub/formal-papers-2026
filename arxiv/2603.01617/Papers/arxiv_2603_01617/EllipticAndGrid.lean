module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianmarco Del Sarto, Franco Flandoli, Marta
   Lenzi, "A Multiplicative-Noise Mechanism for Variability Amplification under Radiative
   Forcing in an Arctic Energy-Balance Model", arXiv:2603.01617 (v1),
   https://arxiv.org/abs/2603.01617. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Elliptic Maximum Principle, 2D Rectangular Grid Laplacian, and Spatial Variance

This module formalizes three foundational ingredients from Section 2 of Del Sarto, Flandoli, and
Lenzi (`arXiv:2603.01617v1`):

1. **Continuous elliptic maximum principle** (Step 1 of Proposition 2.7, `prop:monotone-covariance`,
   `main8.tex:1733-1751`): on a bounded open subset `D ⊂ ℝⁿ`, any `C²(D) ∩ C(closure D)` solution
   to `-Δ u + c u = f` with `c ≥ 0`, `f > 0` in `D`, and `u = 0` on `frontier D` satisfies `u > 0`
   everywhere in `D`. Specializing to `f = 1` and `c(x) = r₁ - Q(x) s ≥ 0` yields strict positivity
   of the radiative-forcing sensitivity `∂_λ T^{*,λ} > 0`.
2. **2D rectangular grid and five-point Dirichlet Laplacian** (Subsection 2.2, `subsec: fd anomaly`,
   `main8.tex:1278-1321`): interior grid points `z_{i,j} = ((i + 1) h_x, (j + 1) h_y)` in
   `(0, L_x) × (0, L_y)`, row-major enumeration `m(i, j) = j (N_x - 1) + i`, the Kronecker-sum
   matrix `A_Δ = h_x⁻² (I_{N_y-1} ⊗ A_x) + h_y⁻² (A_y ⊗ I_{N_x-1})`, its equivalence to the
   five-point homogeneous Dirichlet stencil, symmetry, Z-matrix and positive-definiteness
   properties of `-A_Δ`, and irreducibility of its off-diagonal nonnegative part.
3. **Spatial variance and Markov tail bound** (Definition 2.1, `def: spatial variance`, and
Remark 2.2,
   `main8.tex:1346-1384`): `Var_sp(Γ) = Tr(Γ)` and the second-moment tail estimate
   `P(max_i |Y_i| ≥ ϑ) ≤ (∑_i E[Y_i²]) / ϑ²` for `ϑ > 0`.

## Main declarations

* `Papers.arxiv_2603_01617.euclideanLaplacian`
* `Papers.arxiv_2603_01617.euclideanLaplacian_nonneg_of_isLocalMin`
* `Papers.arxiv_2603_01617.elliptic_pos_of_neg_laplacian_add_mul_eq_pos`
* `Papers.arxiv_2603_01617.elliptic_sens_pos_of_coercive`
* `Papers.arxiv_2603_01617.rectGridPoint`
* `Papers.arxiv_2603_01617.rectGridPoint_mem_Ioo`
* `Papers.arxiv_2603_01617.rectGridEquiv`
* `Papers.arxiv_2603_01617.tridiagDirichlet1D`
* `Papers.arxiv_2603_01617.discreteDirichletLaplacianKron`
* `Papers.arxiv_2603_01617.discreteDirichletLaplacian`
* `Papers.arxiv_2603_01617.discreteDirichletLaplacian_mulVec_eq_fivePoint`
* `Papers.arxiv_2603_01617.isSymm_discreteDirichletLaplacian`
* `Papers.arxiv_2603_01617.isZMatrix_neg_discreteDirichletLaplacian`
* `Papers.arxiv_2603_01617.posDef_neg_discreteDirichletLaplacian`
* `Papers.arxiv_2603_01617.offDiagNonnegPart`
* `Papers.arxiv_2603_01617.isIrreducible_neg_discreteDirichletLaplacian_offDiag`
* `Papers.arxiv_2603_01617.spatialVariance`
* `Papers.arxiv_2603_01617.prob_sup_abs_ge_le_spatialVariance_div`
* `Papers.arxiv_2603_01617.prob_sup_abs_ge_le_spatialVariance_div_of_diag_eq`

## Source correspondence

Specification file: `main8.tex` (`arXiv:2603.01617v1`)

* Subsection `\label{subsec: fd anomaly}` (`main8.tex:1278-1321`): `rectGridPoint`,
  `rectGridPoint_mem_Ioo`, `rectGridEquiv`, `tridiagDirichlet1D`,
  `discreteDirichletLaplacianKron`, `discreteDirichletLaplacian`,
  `discreteDirichletLaplacian_mulVec_eq_fivePoint` (`eq: discrete laplacian homogeneous`,
  `eq: Adelta kron sum`).
* Definition 2.1 (`\label{def: spatial variance}`) and Remark 2.2 (`main8.tex:1346-1384`):
  `spatialVariance`, `spatialVariance_sampleCov_eq`, `prob_sup_abs_ge_le_spatialVariance_div`,
  `prob_sup_abs_ge_le_spatialVariance_div_of_diag_eq`.
* Proposition 2.7 (`\label{prop:monotone-covariance}`), Step 1 (`main8.tex:1733-1751`):
  `euclideanLaplacian`, `euclideanLaplacian_nonneg_of_isLocalMin`,
  `elliptic_pos_of_neg_laplacian_add_mul_eq_pos`, `elliptic_sens_pos_of_coercive`
  (`eq:coercivity`).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_01617

open Filter MeasureTheory Set Topology
open scoped Kronecker Matrix

/-! ### 1. Elliptic Maximum Principle for `-Δ u + c u = f > 0` -/

/-- The Euclidean Laplacian `Δ u(x) = ∑ᵢ ∂ᵢ² u(x)` on `ℝⁿ`, defined as the sum of second
directional Fréchet derivatives along the standard basis vectors `EuclideanSpace.single i 1`. -/
@[expose]
def euclideanLaplacian {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n,
    fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single i 1)

/-- Definitional unfolding of `euclideanLaplacian`. -/
theorem euclideanLaplacian_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    euclideanLaplacian u x =
      ∑ i : Fin n,
        fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1) := by
  rfl

/-- At an interior local minimum of a `C²` function `u : EuclideanSpace ℝ (Fin n) → ℝ`, the
Euclidean Laplacian satisfies `0 ≤ Δ u(x)`. -/
theorem euclideanLaplacian_nonneg_of_isLocalMin {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) (hmin : IsLocalMin u x) :
    0 ≤ euclideanLaplacian u x := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  refine Finset.sum_nonneg fun i _ ↦ ?_
  set e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  have hclm :
      fderiv ℝ (fun y ↦ fderiv ℝ u y e) x e =
        fderiv ℝ (fderiv ℝ u) x e e := by
    rw [fderiv_clm_apply hf1 (differentiableAt_const e)]
    simp
  rw [hclm]
  have hu_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
    (hu.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  exact TauCeti.fderiv_fderiv_self_nonneg_of_isLocalMin hu_diff hmin e

private theorem isLocalMin_of_isMinOn_closure {E : Type*} [TopologicalSpace E]
    {D : Set E} (hD : IsOpen D) {u : E → ℝ} {x : E} (hx : x ∈ D)
    (hmin : IsMinOn u (closure D) x) : IsLocalMin u x :=
  Filter.mem_of_superset (hD.mem_nhds hx) fun _ hy ↦ hmin (subset_closure hy)

/-- Strong interior positivity (elliptic maximum principle) for `-Δ u + c u = f` on a bounded
open set `D ⊂ ℝⁿ` with homogeneous Dirichlet boundary condition `u = 0` on `frontier D`,
assuming `c ≥ 0` and `f > 0` in `D`. -/
theorem elliptic_pos_of_neg_laplacian_add_mul_eq_pos {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD_open : IsOpen D) (hD_compact : IsCompact (closure D))
    {u c f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (closure D))
    (hu_smooth : ∀ x ∈ D, ContDiffAt ℝ 2 u x)
    (hu_bdry : ∀ x ∈ frontier D, u x = 0)
    (hpde : ∀ x ∈ D, -euclideanLaplacian u x + c x * u x = f x)
    (hc_nonneg : ∀ x ∈ D, 0 ≤ c x)
    (hf_pos : ∀ x ∈ D, 0 < f x) :
    ∀ x ∈ D, 0 < u x := by
  intro x hx
  obtain ⟨x₀, hx₀_cl, hx₀_min⟩ :=
    hD_compact.exists_isMinOn ⟨x, subset_closure hx⟩ hu_cont
  have hcl_union : closure D = D ∪ frontier D := by
    rw [frontier, hD_open.interior_eq, Set.union_sdiff_cancel subset_closure]
  have hx₀_nonneg : 0 ≤ u x₀ := by
    by_contra! hneg
    have hx₀_not_bdry : x₀ ∉ frontier D := fun hb ↦ by linarith [hu_bdry x₀ hb]
    have hx₀_mem : x₀ ∈ D := by
      rcases hcl_union ▸ hx₀_cl with hD | hb
      · exact hD
      · exact absurd hb hx₀_not_bdry
    have hlap : 0 ≤ euclideanLaplacian u x₀ :=
      euclideanLaplacian_nonneg_of_isLocalMin (hu_smooth x₀ hx₀_mem)
        (isLocalMin_of_isMinOn_closure hD_open hx₀_mem hx₀_min)
    have hcu : c x₀ * u x₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hc_nonneg x₀ hx₀_mem) hneg.le
    linarith [hpde x₀ hx₀_mem, hf_pos x₀ hx₀_mem]
  have hux_nonneg : 0 ≤ u x := hx₀_nonneg.trans (hx₀_min (subset_closure hx))
  refine lt_of_le_of_ne hux_nonneg fun hux_zero ↦ ?_
  have hx_min : IsMinOn u (closure D) x := fun _ hy ↦
    hux_zero.symm.le.trans (hx₀_nonneg.trans (hx₀_min hy))
  have hlap_x : 0 ≤ euclideanLaplacian u x :=
    euclideanLaplacian_nonneg_of_isLocalMin (hu_smooth x hx)
      (isLocalMin_of_isMinOn_closure hD_open hx hx_min)
  have hpde_x := hpde x hx
  rw [← hux_zero, mul_zero, add_zero] at hpde_x
  linarith [hf_pos x hx]

/-- Specialization of `elliptic_pos_of_neg_laplacian_add_mul_eq_pos` to the radiative-forcing
sensitivity equation `-Δ u + (r₁ - Q(x) s) u = 1` with homogeneous Dirichlet boundary condition
(Step 1 of Proposition 2.7, `prop:monotone-covariance`, `main8.tex:1743-1750`). -/
theorem elliptic_sens_pos_of_coercive {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD_open : IsOpen D) (hD_compact : IsCompact (closure D))
    {u Q : EuclideanSpace ℝ (Fin n) → ℝ} {r₁ s : ℝ}
    (hu_cont : ContinuousOn u (closure D))
    (hu_smooth : ∀ x ∈ D, ContDiffAt ℝ 2 u x)
    (hu_bdry : ∀ x ∈ frontier D, u x = 0)
    (hpde : ∀ x ∈ D, -euclideanLaplacian u x + (r₁ - Q x * s) * u x = 1)
    (hcoerc : ∀ x ∈ D, 0 ≤ r₁ - Q x * s) :
    ∀ x ∈ D, 0 < u x :=
  elliptic_pos_of_neg_laplacian_add_mul_eq_pos hD_open hD_compact hu_cont hu_smooth
    hu_bdry hpde hcoerc (fun _ _ ↦ zero_lt_one)

/-! ### 2. 2D Rectangular Grid & Five-Point Dirichlet Laplacian -/

/-- Interior grid point `z_{i,j} = ((i + 1) * (Lx / Nx), (j + 1) * (Ly / Ny))` in
`(0, Lx) × (0, Ly)` indexed by `0`-based `(i, j) : Fin (Nx - 1) × Fin (Ny - 1)` corresponding to
`1`-based `(i + 1, j + 1) ∈ {1, ..., Nx - 1} × {1, ..., Ny - 1}` (`main8.tex:1278-1287`). -/
@[expose]
def rectGridPoint (Lx Ly : ℝ) (Nx Ny : ℕ) (ij : Fin (Nx - 1) × Fin (Ny - 1)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[((ij.1.1 + 1 : ℝ) * (Lx / Nx)), ((ij.2.1 + 1 : ℝ) * (Ly / Ny))]

/-- First coordinate of `rectGridPoint`. -/
@[simp]
theorem rectGridPoint_apply_zero (Lx Ly : ℝ) (Nx Ny : ℕ)
    (ij : Fin (Nx - 1) × Fin (Ny - 1)) :
    rectGridPoint Lx Ly Nx Ny ij 0 = (ij.1.1 + 1 : ℝ) * (Lx / Nx) := by
  rfl

/-- Second coordinate of `rectGridPoint`. -/
@[simp]
theorem rectGridPoint_apply_one (Lx Ly : ℝ) (Nx Ny : ℕ)
    (ij : Fin (Nx - 1) × Fin (Ny - 1)) :
    rectGridPoint Lx Ly Nx Ny ij 1 = (ij.2.1 + 1 : ℝ) * (Ly / Ny) := by
  rfl

/-- Every interior grid point `rectGridPoint Lx Ly Nx Ny ij` lies strictly inside the open
rectangle `(0, Lx) × (0, Ly)` whenever `0 < Lx`, `0 < Ly`, `2 ≤ Nx`, and `2 ≤ Ny`. -/
theorem rectGridPoint_mem_Ioo {Lx Ly : ℝ} {Nx Ny : ℕ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny)
    (ij : Fin (Nx - 1) × Fin (Ny - 1)) :
    rectGridPoint Lx Ly Nx Ny ij 0 ∈ Set.Ioo 0 Lx ∧
      rectGridPoint Lx Ly Nx Ny ij 1 ∈ Set.Ioo 0 Ly := by
  have hNx_pos : (0 : ℝ) < Nx := by positivity
  have hNy_pos : (0 : ℝ) < Ny := by positivity
  have hi_lt : (ij.1.1 : ℝ) + 1 < Nx := by
    exact_mod_cast (show ij.1.1 + 1 < Nx by omega)
  have hj_lt : (ij.2.1 : ℝ) + 1 < Ny := by
    exact_mod_cast (show ij.2.1 + 1 < Ny by omega)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [rectGridPoint_apply_zero]
    positivity
  · simp only [rectGridPoint_apply_zero]
    calc ((ij.1.1 : ℝ) + 1) * (Lx / Nx) < Nx * (Lx / Nx) := by gcongr
      _ = Lx := mul_div_cancel₀ Lx hNx_pos.ne'
  · simp only [rectGridPoint_apply_one]
    positivity
  · simp only [rectGridPoint_apply_one]
    calc ((ij.2.1 : ℝ) + 1) * (Ly / Ny) < Ny * (Ly / Ny) := by gcongr
      _ = Ly := mul_div_cancel₀ Ly hNy_pos.ne'

/-- Row-major bijection `m(i, j) = j * (Nx - 1) + i` enumerating interior grid index pairs
`(i, j) : Fin (Nx - 1) × Fin (Ny - 1)` into `Fin ((Nx - 1) * (Ny - 1))` (`main8.tex:1291`). -/
@[expose]
def rectGridEquiv (Nx Ny : ℕ) : Fin (Nx - 1) × Fin (Ny - 1) ≃ Fin ((Nx - 1) * (Ny - 1)) :=
  ((Equiv.prodComm (Fin (Nx - 1)) (Fin (Ny - 1))).trans finProdFinEquiv).trans
    (finCongr (Nat.mul_comm (Ny - 1) (Nx - 1)))

/-- Index value of `rectGridEquiv Nx Ny (i, j)`. -/
@[simp]
theorem rectGridEquiv_apply_val (Nx Ny : ℕ) (ij : Fin (Nx - 1) × Fin (Ny - 1)) :
    (rectGridEquiv Nx Ny ij).1 = ij.2.1 * (Nx - 1) + ij.1.1 := by
  simp [rectGridEquiv, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

/-- First component of `(rectGridEquiv Nx Ny).symm m`. -/
@[simp]
theorem rectGridEquiv_symm_apply_fst (Nx Ny : ℕ) (m : Fin ((Nx - 1) * (Ny - 1))) :
    ((rectGridEquiv Nx Ny).symm m).1.1 = m.1 % (Nx - 1) := by
  simp [rectGridEquiv, finProdFinEquiv]

/-- Second component of `(rectGridEquiv Nx Ny).symm m`. -/
@[simp]
theorem rectGridEquiv_symm_apply_snd (Nx Ny : ℕ) (m : Fin ((Nx - 1) * (Ny - 1))) :
    ((rectGridEquiv Nx Ny).symm m).2.1 = m.1 / (Nx - 1) := by
  simp [rectGridEquiv, finProdFinEquiv]

/-- One-dimensional discrete Dirichlet Laplacian `tridiag(1, -2, 1)` of size `m × m`. -/
@[expose]
def tridiagDirichlet1D (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if i = j then -2 else if (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) then 1 else 0

/-- Entry evaluation of `tridiagDirichlet1D`. -/
@[simp]
theorem tridiagDirichlet1D_apply (m : ℕ) (i j : Fin m) :
    tridiagDirichlet1D m i j =
      if i = j then -2 else if (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) then 1 else 0 := by
  rfl

/-- Symmetry of `tridiagDirichlet1D m`. -/
theorem isSymm_tridiagDirichlet1D (m : ℕ) : (tridiagDirichlet1D m).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, tridiagDirichlet1D_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, or_comm]

/-- `-tridiagDirichlet1D m` is a Z-matrix. -/
theorem isZMatrix_neg_tridiagDirichlet1D (m : ℕ) : (-tridiagDirichlet1D m).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  intro i j hij
  simp only [Matrix.neg_apply, tridiagDirichlet1D_apply, hij, ↓reduceIte]
  split_ifs <;> norm_num

private theorem neg_tridiagDirichlet1D_quadForm (m : ℕ) (x : Fin (m + 1) → ℝ) :
    ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), x i * (-tridiagDirichlet1D (m + 1) i j) * x j =
      (x 0) ^ 2 + (∑ i : Fin m, (x i.succ - x i.castSucc) ^ 2) + (x (Fin.last m)) ^ 2 := by
  induction m with
  | zero =>
    simp
    ring
  | succ m ih =>
    let y : Fin (m + 1) → ℝ := fun i ↦ x i.castSucc
    have houter :
        (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          x i * (-tridiagDirichlet1D (m + 2) i j) * x j) =
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 2),
          x i.castSucc * (-tridiagDirichlet1D (m + 2) i.castSucc j) * x j) +
        (∑ j : Fin (m + 2),
          x (Fin.last (m + 1)) * (-tridiagDirichlet1D (m + 2) (Fin.last (m + 1)) j) * x j) :=
      Fin.sum_univ_castSucc _
    have hinner1 :
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 2),
          x i.castSucc * (-tridiagDirichlet1D (m + 2) i.castSucc j) * x j) =
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          y i * (-tridiagDirichlet1D (m + 1) i j) * y j) +
        (∑ i : Fin (m + 1),
          y i * (-tridiagDirichlet1D (m + 2) i.castSucc (Fin.last (m + 1))) *
            x (Fin.last (m + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_castSucc]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hentry :
          tridiagDirichlet1D (m + 2) i.castSucc j.castSucc = tridiagDirichlet1D (m + 1) i j := by
        simp [tridiagDirichlet1D_apply, Fin.ext_iff]
      simp only [y, hentry]
    have hinner2 :
        (∑ j : Fin (m + 2),
          x (Fin.last (m + 1)) * (-tridiagDirichlet1D (m + 2) (Fin.last (m + 1)) j) * x j) =
        (∑ j : Fin (m + 1),
          x (Fin.last (m + 1)) * (-tridiagDirichlet1D (m + 2) (Fin.last (m + 1)) j.castSucc) *
            y j) +
        x (Fin.last (m + 1)) *
          (-tridiagDirichlet1D (m + 2) (Fin.last (m + 1)) (Fin.last (m + 1))) *
          x (Fin.last (m + 1)) :=
      Fin.sum_univ_castSucc _
    have hcol :
        ∑ i : Fin (m + 1),
          y i * (-tridiagDirichlet1D (m + 2) i.castSucc (Fin.last (m + 1))) *
            x (Fin.last (m + 1)) =
        -x (Fin.last m).castSucc * x (Fin.last (m + 1)) := by
      rw [Finset.sum_eq_single (Fin.last m)]
      · simp [y, tridiagDirichlet1D_apply, Fin.ext_iff]
      · intro i _ hi
        have hi_lt : i.1 < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (Fin.val_ne_of_ne hi)
        have h1 : (i.castSucc : Fin (m + 2)) ≠ Fin.last (m + 1) := by
          simp [Fin.ext_iff]; omega
        have h2 : ¬((i.castSucc).1 + 1 = (Fin.last (m + 1)).1 ∨
            (Fin.last (m + 1)).1 + 1 = (i.castSucc).1) := by
          simp; omega
        simp only [tridiagDirichlet1D_apply, h1, h2, ↓reduceIte, neg_zero, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hrow :
        ∑ j : Fin (m + 1),
          x (Fin.last (m + 1)) * (-tridiagDirichlet1D (m + 2) (Fin.last (m + 1)) j.castSucc) *
            y j =
        -x (Fin.last (m + 1)) * x (Fin.last m).castSucc := by
      rw [Finset.sum_eq_single (Fin.last m)]
      · simp [y, tridiagDirichlet1D_apply, Fin.ext_iff]
      · intro j _ hj
        have hj_lt : j.1 < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) (Fin.val_ne_of_ne hj)
        have h1 : Fin.last (m + 1) ≠ (j.castSucc : Fin (m + 2)) := by
          simp [Fin.ext_iff]; omega
        have h2 : ¬((Fin.last (m + 1)).1 + 1 = (j.castSucc).1 ∨
            (j.castSucc).1 + 1 = (Fin.last (m + 1)).1) := by
          simp; omega
        simp only [tridiagDirichlet1D_apply, h1, h2, ↓reduceIte, neg_zero, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hdiag :
        -tridiagDirichlet1D (m + 2) (Fin.last (m + 1)) (Fin.last (m + 1)) = 2 := by
      simp [tridiagDirichlet1D_apply]
    rw [houter, hinner1, hinner2, ih y, hcol, hrow, hdiag, Fin.sum_univ_castSucc]
    simp only [y, Fin.castSucc_zero, Fin.succ_last, Fin.succ_castSucc]
    ring

/-- Positive definiteness of `-tridiagDirichlet1D m` for every `1 ≤ m`. -/
theorem posDef_neg_tridiagDirichlet1D {m : ℕ} (hm : 1 ≤ m) : (-tridiagDirichlet1D m).PosDef := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_tridiagDirichlet1D (k + 1)).neg, fun x hx ↦ ?_⟩
  have hquad :
      star x ⬝ᵥ (-tridiagDirichlet1D (k + 1)) *ᵥ x =
        (x 0) ^ 2 + (∑ i : Fin k, (x i.succ - x i.castSucc) ^ 2) + (x (Fin.last k)) ^ 2 := by
    calc star x ⬝ᵥ (-tridiagDirichlet1D (k + 1)) *ᵥ x
        = ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
            x i * (-tridiagDirichlet1D (k + 1) i j) * x j := by
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      _ = (x 0) ^ 2 + (∑ i : Fin k, (x i.succ - x i.castSucc) ^ 2) + (x (Fin.last k)) ^ 2 :=
          neg_tridiagDirichlet1D_quadForm k x
  rw [hquad]
  have hnonneg :
      0 ≤ (x 0) ^ 2 + (∑ i : Fin k, (x i.succ - x i.castSucc) ^ 2) + (x (Fin.last k)) ^ 2 := by
    positivity
  refine lt_of_le_of_ne hnonneg fun hzero ↦ hx (funext fun i ↦ ?_)
  have hx0 : x 0 = 0 := by
    have h1 : (x 0) ^ 2 ≤ 0 := by
      have : 0 ≤ ∑ j : Fin k, (x j.succ - x j.castSucc) ^ 2 := by positivity
      have : 0 ≤ (x (Fin.last k)) ^ 2 := sq_nonneg _
      linarith
    exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
  have hstep : ∀ j : Fin k, x j.succ = x j.castSucc := by
    intro j
    have hsum_zero : ∑ l : Fin k, (x l.succ - x l.castSucc) ^ 2 = 0 := by
      have : 0 ≤ (x 0) ^ 2 := sq_nonneg _
      have : 0 ≤ (x (Fin.last k)) ^ 2 := sq_nonneg _
      have : 0 ≤ ∑ l : Fin k, (x l.succ - x l.castSucc) ^ 2 := by positivity
      linarith
    have hterm : (x j.succ - x j.castSucc) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg _).mp hsum_zero j (Finset.mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hterm)
  obtain ⟨val, hval⟩ := i
  induction val with
  | zero => exact hx0
  | succ val ihv =>
    have h1 := hstep ⟨val, by omega⟩
    simpa [Fin.succ, Fin.castSucc] using h1.trans (ihv (by omega))

/-- Two-dimensional five-point Dirichlet Laplacian on `Fin (Ny - 1) × Fin (Nx - 1)` in
Kronecker-sum form `(1 / hx^2) (I_{Ny-1} ⊗ A_x) + (1 / hy^2) (A_y ⊗ I_{Nx-1})`
(`eq: Adelta kron sum` in `main8.tex`). -/
@[expose]
def discreteDirichletLaplacianKron (Lx Ly : ℝ) (Nx Ny : ℕ) :
    Matrix (Fin (Ny - 1) × Fin (Nx - 1)) (Fin (Ny - 1) × Fin (Nx - 1)) ℝ :=
  ((1 / (Lx / Nx) ^ 2) •
      ((1 : Matrix (Fin (Ny - 1)) (Fin (Ny - 1)) ℝ) ⊗ₖ tridiagDirichlet1D (Nx - 1))) +
    ((1 / (Ly / Ny) ^ 2) •
      (tridiagDirichlet1D (Ny - 1) ⊗ₖ (1 : Matrix (Fin (Nx - 1)) (Fin (Nx - 1)) ℝ)))

/-- Entry evaluation of `discreteDirichletLaplacianKron`. -/
@[simp]
theorem discreteDirichletLaplacianKron_apply (Lx Ly : ℝ) (Nx Ny : ℕ)
    (p q : Fin (Ny - 1) × Fin (Nx - 1)) :
    discreteDirichletLaplacianKron Lx Ly Nx Ny p q =
      (if p.1 = q.1 then (1 / (Lx / Nx) ^ 2) * tridiagDirichlet1D (Nx - 1) p.2 q.2 else 0) +
      (if p.2 = q.2 then (1 / (Ly / Ny) ^ 2) * tridiagDirichlet1D (Ny - 1) p.1 q.1 else 0) := by
  simp only [discreteDirichletLaplacianKron, Matrix.add_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2]

/-- Two-dimensional five-point discrete Dirichlet Laplacian `A_Δ` indexed by row-major interior
grid nodes `Fin ((Nx - 1) * (Ny - 1))` (`eq: discrete laplacian homogeneous`,
`eq: Adelta kron sum` in `main8.tex`). -/
@[expose]
def discreteDirichletLaplacian (Lx Ly : ℝ) (Nx Ny : ℕ) :
    Matrix (Fin ((Nx - 1) * (Ny - 1))) (Fin ((Nx - 1) * (Ny - 1))) ℝ :=
  let e := (Equiv.prodComm (Fin (Ny - 1)) (Fin (Nx - 1))).trans (rectGridEquiv Nx Ny)
  Matrix.reindex e e (discreteDirichletLaplacianKron Lx Ly Nx Ny)

/-- Entry evaluation of `discreteDirichletLaplacian` at row-major grid pairs `(i, j)` and
`(i', j')`. -/
@[simp]
theorem discreteDirichletLaplacian_apply_grid (Lx Ly : ℝ) (Nx Ny : ℕ)
    (i i' : Fin (Nx - 1)) (j j' : Fin (Ny - 1)) :
    discreteDirichletLaplacian Lx Ly Nx Ny
        (rectGridEquiv Nx Ny (i, j)) (rectGridEquiv Nx Ny (i', j')) =
      (if j = j' then (1 / (Lx / Nx) ^ 2) * tridiagDirichlet1D (Nx - 1) i i' else 0) +
      (if i = i' then (1 / (Ly / Ny) ^ 2) * tridiagDirichlet1D (Ny - 1) j j' else 0) := by
  let e := (Equiv.prodComm (Fin (Ny - 1)) (Fin (Nx - 1))).trans (rectGridEquiv Nx Ny)
  have h1 : e (j, i) = rectGridEquiv Nx Ny (i, j) := rfl
  have h2 : e (j', i') = rectGridEquiv Nx Ny (i', j') := rfl
  rw [← h1, ← h2]
  simp [discreteDirichletLaplacian, e]

private theorem sum_tridiagDirichlet1D_mul (m : ℕ) (i : Fin m) (w : Fin m → ℝ) :
    ∑ i' : Fin m, tridiagDirichlet1D m i i' * w i' =
      (if h : i.1 + 1 < m then w ⟨i.1 + 1, h⟩ else 0) - 2 * w i +
        (if h : 0 < i.1 then w ⟨i.1 - 1, by omega⟩ else 0) := by
  have hsplit :
      ∑ i' : Fin m, tridiagDirichlet1D m i i' * w i' =
        (∑ i' : Fin m, if i' = i then -2 * w i' else 0) +
        (∑ i' : Fin m, if i.1 + 1 = i'.1 then w i' else 0) +
        (∑ i' : Fin m, if i'.1 + 1 = i.1 then w i' else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    simp only [tridiagDirichlet1D_apply]
    by_cases h0 : i' = i
    · subst h0; simp
    · have h0' : i ≠ i' := Ne.symm h0
      by_cases h1 : i.1 + 1 = i'.1
      · have h2 : ¬(i'.1 + 1 = i.1) := by omega
        simp [h0, h0', h1, h2]
      · by_cases h2 : i'.1 + 1 = i.1
        · simp [h0, h0', h1, h2]
        · simp [h0, h0', h1, h2]
  have hs0 : (∑ i' : Fin m, if i' = i then -2 * w i' else 0) = -2 * w i := by
    simp
  have hs1 :
      (∑ i' : Fin m, if i.1 + 1 = i'.1 then w i' else 0) =
        if h : i.1 + 1 < m then w ⟨i.1 + 1, h⟩ else 0 := by
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨i.1 + 1, h⟩]
      · simp
      · intro i' _ hi'
        have : i.1 + 1 ≠ i'.1 := fun heq ↦ hi' (Fin.ext heq.symm)
        simp [this]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · refine Finset.sum_eq_zero fun i' _ ↦ ?_
      have : i.1 + 1 ≠ i'.1 := by omega
      simp [this]
  have hs2 :
      (∑ i' : Fin m, if i'.1 + 1 = i.1 then w i' else 0) =
        if h : 0 < i.1 then w ⟨i.1 - 1, by omega⟩ else 0 := by
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
      · have : i.1 - 1 + 1 = i.1 := by omega
        simp [this]
      · intro i' _ hi'
        have hne : i'.1 ≠ i.1 - 1 := fun h1 ↦ hi' (Fin.ext h1)
        have : i'.1 + 1 ≠ i.1 := by omega
        simp [this]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · refine Finset.sum_eq_zero fun i' _ ↦ ?_
      have : i'.1 + 1 ≠ i.1 := by omega
      simp [this]
  rw [hsplit, hs0, hs1, hs2]
  ring

/-- Matrix-vector multiplication by `discreteDirichletLaplacian Lx Ly Nx Ny` reproduces the
five-point homogeneous Dirichlet finite-difference stencil at every interior grid pair `(i, j)`
(`eq: discrete laplacian homogeneous` in `main8.tex`). -/
theorem discreteDirichletLaplacian_mulVec_eq_fivePoint
    (Lx Ly : ℝ) (Nx Ny : ℕ) (v : Fin ((Nx - 1) * (Ny - 1)) → ℝ)
    (i : Fin (Nx - 1)) (j : Fin (Ny - 1)) :
    (discreteDirichletLaplacian Lx Ly Nx Ny *ᵥ v) (rectGridEquiv Nx Ny (i, j)) =
      (1 / (Lx / Nx) ^ 2) *
        ((if h : i.1 + 1 < Nx - 1 then v (rectGridEquiv Nx Ny (⟨i.1 + 1, h⟩, j)) else 0) -
          2 * v (rectGridEquiv Nx Ny (i, j)) +
          (if h : 0 < i.1 then
            v (rectGridEquiv Nx Ny (⟨i.1 - 1, by omega⟩, j)) else 0)) +
      (1 / (Ly / Ny) ^ 2) *
        ((if h : j.1 + 1 < Ny - 1 then v (rectGridEquiv Nx Ny (i, ⟨j.1 + 1, h⟩)) else 0) -
          2 * v (rectGridEquiv Nx Ny (i, j)) +
          (if h : 0 < j.1 then
            v (rectGridEquiv Nx Ny (i, ⟨j.1 - 1, by omega⟩)) else 0)) := by
  rw [Matrix.mulVec, dotProduct, ← (rectGridEquiv Nx Ny).sum_comp, Fintype.sum_prod_type]
  simp_rw [discreteDirichletLaplacian_apply_grid, add_mul, Finset.sum_add_distrib]
  have hx_term :
      (∑ i' : Fin (Nx - 1), ∑ j' : Fin (Ny - 1),
        (if j = j' then (1 / (Lx / Nx) ^ 2) * tridiagDirichlet1D (Nx - 1) i i' else 0) *
          v (rectGridEquiv Nx Ny (i', j'))) =
      (1 / (Lx / Nx) ^ 2) *
        ((if h : i.1 + 1 < Nx - 1 then v (rectGridEquiv Nx Ny (⟨i.1 + 1, h⟩, j)) else 0) -
          2 * v (rectGridEquiv Nx Ny (i, j)) +
          (if h : 0 < i.1 then
            v (rectGridEquiv Nx Ny (⟨i.1 - 1, by omega⟩, j)) else 0)) := by
    have hinner : ∀ i' : Fin (Nx - 1),
        (∑ j' : Fin (Ny - 1),
          (if j = j' then (1 / (Lx / Nx) ^ 2) * tridiagDirichlet1D (Nx - 1) i i' else 0) *
            v (rectGridEquiv Nx Ny (i', j'))) =
        (1 / (Lx / Nx) ^ 2) * (tridiagDirichlet1D (Nx - 1) i i' *
          v (rectGridEquiv Nx Ny (i', j))) := by
      intro i'
      rw [Finset.sum_eq_single j]
      · simp [mul_assoc]
      · intro j' _ hj'; simp [Ne.symm hj']
      · intro hj; exact absurd (Finset.mem_univ _) hj
    simp_rw [hinner, ← Finset.mul_sum]
    rw [sum_tridiagDirichlet1D_mul]
  have hy_term :
      (∑ i' : Fin (Nx - 1), ∑ j' : Fin (Ny - 1),
        (if i = i' then (1 / (Ly / Ny) ^ 2) * tridiagDirichlet1D (Ny - 1) j j' else 0) *
          v (rectGridEquiv Nx Ny (i', j'))) =
      (1 / (Ly / Ny) ^ 2) *
        ((if h : j.1 + 1 < Ny - 1 then v (rectGridEquiv Nx Ny (i, ⟨j.1 + 1, h⟩)) else 0) -
          2 * v (rectGridEquiv Nx Ny (i, j)) +
          (if h : 0 < j.1 then
            v (rectGridEquiv Nx Ny (i, ⟨j.1 - 1, by omega⟩)) else 0)) := by
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, mul_assoc, ← Finset.mul_sum]
      rw [sum_tridiagDirichlet1D_mul]
    · intro i' _ hi'; simp [Ne.symm hi']
    · intro hi; exact absurd (Finset.mem_univ _) hi
  rw [hx_term, hy_term]

/-- Symmetry of the discrete two-dimensional Dirichlet Laplacian `A_Δ`. -/
theorem isSymm_discreteDirichletLaplacian (Lx Ly : ℝ) (Nx Ny : ℕ) :
    (discreteDirichletLaplacian Lx Ly Nx Ny).IsSymm := by
  ext m₁ m₂
  obtain ⟨ij₁, rfl⟩ := (rectGridEquiv Nx Ny).surjective m₁
  obtain ⟨ij₂, rfl⟩ := (rectGridEquiv Nx Ny).surjective m₂
  simp only [Matrix.transpose_apply]
  rw [discreteDirichletLaplacian_apply_grid, discreteDirichletLaplacian_apply_grid]
  have hsx := congrFun (congrFun (isSymm_tridiagDirichlet1D (Nx - 1)) ij₂.1) ij₁.1
  have hsy := congrFun (congrFun (isSymm_tridiagDirichlet1D (Ny - 1)) ij₂.2) ij₁.2
  simp only [Matrix.transpose_apply] at hsx hsy
  rw [hsx, hsy]
  by_cases h1 : ij₁.1 = ij₂.1 <;> by_cases h2 : ij₁.2 = ij₂.2 <;> simp [h1, h2, eq_comm]

/-- `-A_Δ` is a Z-matrix (all off-diagonal entries are nonpositive). -/
theorem isZMatrix_neg_discreteDirichletLaplacian (Lx Ly : ℝ) (Nx Ny : ℕ) :
    (-discreteDirichletLaplacian Lx Ly Nx Ny).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  intro m₁ m₂ hm
  obtain ⟨ij₁, rfl⟩ := (rectGridEquiv Nx Ny).surjective m₁
  obtain ⟨ij₂, rfl⟩ := (rectGridEquiv Nx Ny).surjective m₂
  have hij : ij₁ ≠ ij₂ := fun h ↦ hm (congrArg _ h)
  simp only [Matrix.neg_apply]
  rw [discreteDirichletLaplacian_apply_grid]
  have hx_nonneg : 0 ≤ 1 / (Lx / Nx) ^ 2 := by positivity
  have hy_nonneg : 0 ≤ 1 / (Ly / Ny) ^ 2 := by positivity
  by_cases h2 : ij₁.2 = ij₂.2
  · have h1 : ij₁.1 ≠ ij₂.1 := fun h1 ↦ hij (Prod.ext h1 h2)
    have htr := (Matrix.isZMatrix_iff.mp (isZMatrix_neg_tridiagDirichlet1D (Nx - 1))) h1
    simp only [Matrix.neg_apply, neg_nonpos] at htr
    simp only [h2, h1, ↓reduceIte, add_zero, neg_nonpos]
    exact mul_nonneg hx_nonneg htr
  · by_cases h1 : ij₁.1 = ij₂.1
    · have htr := (Matrix.isZMatrix_iff.mp (isZMatrix_neg_tridiagDirichlet1D (Ny - 1))) h2
      simp only [Matrix.neg_apply, neg_nonpos] at htr
      simp only [h2, h1, ↓reduceIte, zero_add, neg_nonpos]
      exact mul_nonneg hy_nonneg htr
    · simp [h1, h2]

/-- Positive definiteness of `-A_Δ` on a nontrivial 2D rectangular grid (`0 < Lx`, `0 < Ly`,
`2 ≤ Nx`, `2 ≤ Ny`). -/
theorem posDef_neg_discreteDirichletLaplacian {Lx Ly : ℝ} {Nx Ny : ℕ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny) :
    (-discreteDirichletLaplacian Lx Ly Nx Ny).PosDef := by
  have : Nonempty (Fin (Nx - 1)) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin (Ny - 1)) := ⟨⟨0, by omega⟩⟩
  have hx_pos : 0 < 1 / (Lx / Nx) ^ 2 := by positivity
  have hy_pos : 0 < 1 / (Ly / Ny) ^ 2 := by positivity
  have h1x : ((1 : Matrix (Fin (Ny - 1)) (Fin (Ny - 1)) ℝ) ⊗ₖ
      (-tridiagDirichlet1D (Nx - 1))).PosDef :=
    Matrix.PosDef.one.kronecker (posDef_neg_tridiagDirichlet1D (by omega))
  have h1y : ((-tridiagDirichlet1D (Ny - 1)) ⊗ₖ
      (1 : Matrix (Fin (Nx - 1)) (Fin (Nx - 1)) ℝ)).PosDef :=
    (posDef_neg_tridiagDirichlet1D (by omega)).kronecker Matrix.PosDef.one
  have hkron : (-discreteDirichletLaplacianKron Lx Ly Nx Ny).PosDef := by
    have heq :
        -discreteDirichletLaplacianKron Lx Ly Nx Ny =
          (1 / (Lx / Nx) ^ 2) •
            ((1 : Matrix (Fin (Ny - 1)) (Fin (Ny - 1)) ℝ) ⊗ₖ (-tridiagDirichlet1D (Nx - 1))) +
          (1 / (Ly / Ny) ^ 2) •
            ((-tridiagDirichlet1D (Ny - 1)) ⊗ₖ (1 : Matrix (Fin (Nx - 1)) (Fin (Nx - 1)) ℝ)) := by
      ext p q
      simp only [discreteDirichletLaplacianKron, Matrix.neg_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, smul_eq_mul]
      by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2]; ring
    rw [heq]
    exact (h1x.smul hx_pos).add (h1y.smul hy_pos)
  let e := (Equiv.prodComm (Fin (Ny - 1)) (Fin (Nx - 1))).trans (rectGridEquiv Nx Ny)
  have hsub :
      ((-discreteDirichletLaplacianKron Lx Ly Nx Ny).submatrix e.symm e.symm).PosDef :=
    hkron.submatrix e.symm.injective
  have heq_grid :
      -discreteDirichletLaplacian Lx Ly Nx Ny =
        (-discreteDirichletLaplacianKron Lx Ly Nx Ny).submatrix e.symm e.symm := by
    ext m₁ m₂
    simp [discreteDirichletLaplacian, e]
  rwa [heq_grid]

/-- Off-diagonal nonnegative part `B` of a real matrix `A`, defined by `B i j = 0` for `i = j`
and `B i j = max (-A i j) 0` for `i ≠ j`, so `A = Matrix.diagonal (fun i ↦ A i i) - B`
whenever `A` is a Z-matrix. -/
@[expose]
def offDiagNonnegPart {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else max (-A i j) 0

/-- Diagonal entries of `offDiagNonnegPart A` vanish. -/
@[simp]
theorem offDiagNonnegPart_apply_self {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (i : ι) :
    offDiagNonnegPart A i i = 0 := by
  simp [offDiagNonnegPart]

/-- Off-diagonal entries of `offDiagNonnegPart A` equal `max (-A i j) 0`. -/
@[simp]
theorem offDiagNonnegPart_apply_of_ne {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ)
    {i j : ι} (hij : i ≠ j) :
    offDiagNonnegPart A i j = max (-A i j) 0 := by
  simp [offDiagNonnegPart, hij]

/-- Every entry of `offDiagNonnegPart A` is nonnegative. -/
theorem offDiagNonnegPart_nonneg {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (i j : ι) :
    0 ≤ offDiagNonnegPart A i j := by
  dsimp [offDiagNonnegPart]
  split_ifs <;> simp

/-- Splitting a Z-matrix `A` into its diagonal minus `offDiagNonnegPart A`. -/
theorem eq_diagonal_sub_offDiagNonnegPart {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsZMatrix) :
    A = Matrix.diagonal (fun i ↦ A i i) - offDiagNonnegPart A := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · have hle : A i j ≤ 0 := (Matrix.isZMatrix_iff.mp hA) hij
    simp [hij, max_eq_left (neg_nonneg.mpr hle)]

private theorem quiver_path_fin_chain {V : Type*} [Quiver V] {k : ℕ} (f : Fin k → V)
    (hadj : ∀ a b : Fin k, a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 → Nonempty (f a ⟶ f b))
    (a b : Fin k) :
    ∃ p : Quiver.Path (f a) (f b), a ≠ b → 0 < p.length := by
  have hup : ∀ (d : ℕ) (u v : Fin k), u.1 + d = v.1 →
      ∃ p : Quiver.Path (f u) (f v), p.length = d := by
    intro d
    induction d with
    | zero =>
      intro u v huv
      have huv' : u = v := Fin.ext (by omega)
      subst huv'
      exact ⟨Quiver.Path.nil, rfl⟩
    | succ d ih =>
      intro u v huv
      let w : Fin k := ⟨u.1 + 1, by omega⟩
      obtain ⟨e⟩ := hadj u w (Or.inl rfl)
      obtain ⟨p, hp⟩ := ih w v (by dsimp [w]; omega)
      refine ⟨(Quiver.Path.nil.cons e).comp p, ?_⟩
      simp [hp]; omega
  have hdown : ∀ (d : ℕ) (u v : Fin k), v.1 + d = u.1 →
      ∃ p : Quiver.Path (f u) (f v), p.length = d := by
    intro d
    induction d with
    | zero =>
      intro u v huv
      have huv' : u = v := Fin.ext (by omega)
      subst huv'
      exact ⟨Quiver.Path.nil, rfl⟩
    | succ d ih =>
      intro u v huv
      let w : Fin k := ⟨u.1 - 1, by omega⟩
      obtain ⟨e⟩ := hadj u w (Or.inr (by dsimp [w]; omega))
      obtain ⟨p, hp⟩ := ih w v (by dsimp [w]; omega)
      refine ⟨(Quiver.Path.nil.cons e).comp p, ?_⟩
      simp [hp]; omega
  rcases le_total a.1 b.1 with hab | hba
  · obtain ⟨p, hp⟩ := hup (b.1 - a.1) a b (by omega)
    exact ⟨p, fun hne ↦ by
      have : a.1 ≠ b.1 := fun h ↦ hne (Fin.ext h)
      omega⟩
  · obtain ⟨p, hp⟩ := hdown (a.1 - b.1) a b (by omega)
    exact ⟨p, fun hne ↦ by
      have : a.1 ≠ b.1 := fun h ↦ hne (Fin.ext h)
      omega⟩

/-- Irreducibility of the off-diagonal nonnegative part `offDiagNonnegPart (-A_Δ)` whenever the
grid has at least two interior nodes (`2 ≤ Nx`, `2 ≤ Ny`, and `3 ≤ Nx ∨ 3 ≤ Ny`). -/
theorem isIrreducible_neg_discreteDirichletLaplacian_offDiag {Lx Ly : ℝ} {Nx Ny : ℕ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny)
    (hdim : 3 ≤ Nx ∨ 3 ≤ Ny) :
    (offDiagNonnegPart (-discreteDirichletLaplacian Lx Ly Nx Ny)).IsIrreducible := by
  let B := offDiagNonnegPart (-discreteDirichletLaplacian Lx Ly Nx Ny)
  refine ⟨offDiagNonnegPart_nonneg _, fun m₁ m₂ ↦ ?_⟩
  let : Quiver (Fin ((Nx - 1) * (Ny - 1))) := Matrix.toQuiver B
  have hhoriz_edge : ∀ (i₁ i₂ : Fin (Nx - 1)) (j : Fin (Ny - 1)),
      i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1 →
      Nonempty (rectGridEquiv Nx Ny (i₁, j) ⟶ rectGridEquiv Nx Ny (i₂, j)) := by
    intro i₁ i₂ j hadj
    have hi : i₁ ≠ i₂ := fun h ↦ by subst h; omega
    have hm : rectGridEquiv Nx Ny (i₁, j) ≠ rectGridEquiv Nx Ny (i₂, j) :=
      fun h ↦ hi (congrArg Prod.fst ((rectGridEquiv Nx Ny).injective h))
    have hpos : 0 < B (rectGridEquiv Nx Ny (i₁, j)) (rectGridEquiv Nx Ny (i₂, j)) := by
      dsimp [B]
      rw [offDiagNonnegPart_apply_of_ne _ hm]
      simp only [Matrix.neg_apply, neg_neg, discreteDirichletLaplacian_apply_grid,
        ↓reduceIte, tridiagDirichlet1D_apply, hi, hadj, mul_one, add_zero]
      positivity
    exact ⟨PLift.up hpos⟩
  have hvert_edge : ∀ (i : Fin (Nx - 1)) (j₁ j₂ : Fin (Ny - 1)),
      j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1 →
      Nonempty (rectGridEquiv Nx Ny (i, j₁) ⟶ rectGridEquiv Nx Ny (i, j₂)) := by
    intro i j₁ j₂ hadj
    have hj : j₁ ≠ j₂ := fun h ↦ by subst h; omega
    have hm : rectGridEquiv Nx Ny (i, j₁) ≠ rectGridEquiv Nx Ny (i, j₂) :=
      fun h ↦ hj (congrArg Prod.snd ((rectGridEquiv Nx Ny).injective h))
    have hpos : 0 < B (rectGridEquiv Nx Ny (i, j₁)) (rectGridEquiv Nx Ny (i, j₂)) := by
      dsimp [B]
      rw [offDiagNonnegPart_apply_of_ne _ hm]
      simp only [Matrix.neg_apply, neg_neg, discreteDirichletLaplacian_apply_grid,
        ↓reduceIte, tridiagDirichlet1D_apply, hj, hadj, mul_one, zero_add]
      positivity
    exact ⟨PLift.up hpos⟩
  obtain ⟨⟨i₁, j₁⟩, rfl⟩ := (rectGridEquiv Nx Ny).surjective m₁
  obtain ⟨⟨i₂, j₂⟩, rfl⟩ := (rectGridEquiv Nx Ny).surjective m₂
  by_cases heq : (i₁, j₁) = (i₂, j₂)
  · cases heq
    rcases hdim with hNx3 | hNy3
    · have hi1 : i₁.1 < Nx - 1 := i₁.2
      by_cases hstep : i₁.1 + 1 < Nx - 1
      · let i' : Fin (Nx - 1) := ⟨i₁.1 + 1, hstep⟩
        obtain ⟨e₁⟩ := hhoriz_edge i₁ i' j₁ (Or.inl rfl)
        obtain ⟨e₂⟩ := hhoriz_edge i' i₁ j₁ (Or.inr rfl)
        exact ⟨(Quiver.Path.nil.cons e₁).cons e₂, by simp⟩
      · let i' : Fin (Nx - 1) := ⟨i₁.1 - 1, by omega⟩
        have hadj : i₁.1 + 1 = i'.1 ∨ i'.1 + 1 = i₁.1 := Or.inr (by dsimp [i']; omega)
        obtain ⟨e₁⟩ := hhoriz_edge i₁ i' j₁ hadj
        obtain ⟨e₂⟩ := hhoriz_edge i' i₁ j₁ hadj.symm
        exact ⟨(Quiver.Path.nil.cons e₁).cons e₂, by simp⟩
    · have hj1 : j₁.1 < Ny - 1 := j₁.2
      by_cases hstep : j₁.1 + 1 < Ny - 1
      · let j' : Fin (Ny - 1) := ⟨j₁.1 + 1, hstep⟩
        obtain ⟨e₁⟩ := hvert_edge i₁ j₁ j' (Or.inl rfl)
        obtain ⟨e₂⟩ := hvert_edge i₁ j' j₁ (Or.inr rfl)
        exact ⟨(Quiver.Path.nil.cons e₁).cons e₂, by simp⟩
      · let j' : Fin (Ny - 1) := ⟨j₁.1 - 1, by omega⟩
        have hadj : j₁.1 + 1 = j'.1 ∨ j'.1 + 1 = j₁.1 := Or.inr (by dsimp [j']; omega)
        obtain ⟨e₁⟩ := hvert_edge i₁ j₁ j' hadj
        obtain ⟨e₂⟩ := hvert_edge i₁ j' j₁ hadj.symm
        exact ⟨(Quiver.Path.nil.cons e₁).cons e₂, by simp⟩
  · obtain ⟨p₁, hp₁⟩ :=
      quiver_path_fin_chain (fun i ↦ rectGridEquiv Nx Ny (i, j₁))
        (fun a b hab ↦ hhoriz_edge a b j₁ hab) i₁ i₂
    obtain ⟨p₂, hp₂⟩ :=
      quiver_path_fin_chain (fun j ↦ rectGridEquiv Nx Ny (i₂, j))
        (fun a b hab ↦ hvert_edge i₂ a b hab) j₁ j₂
    refine ⟨p₁.comp p₂, ?_⟩
    rw [Quiver.Path.length_comp]
    by_cases hi : i₁ = i₂
    · have hj : j₁ ≠ j₂ := fun hj ↦ heq (Prod.ext hi hj)
      have := hp₂ hj
      omega
    · have := hp₁ hi
      omega

/-! ### 3. Spatial Variance and Markov Tail Bound -/

/-- The spatial variance `Var_sp(Γ) = Tr(Γ)` of a `d × d` real covariance matrix `Γ`
(`def: spatial variance` in `main8.tex:1346-1356`). -/
@[expose]
def spatialVariance {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Γ.trace

/-- Definitional unfolding of `spatialVariance`. -/
theorem spatialVariance_def {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) :
    spatialVariance Γ = Γ.trace := by
  rfl

/-- Expansion of `spatialVariance Γ` as the sum of diagonal entries `∑ i, Γ i i`. -/
@[simp]
theorem spatialVariance_eq_sum_diag {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) :
    spatialVariance Γ = ∑ i : Fin d, Γ i i := by
  rfl

/-- When `Γ` has diagonal variances `Γ_{ii} = E[Y_i²]` (for centered anomalies `E[Y_i] = 0`),
`spatialVariance Γ` equals `∑ i, E[Y_i²]` (`main8.tex:1360-1363`). -/
theorem spatialVariance_sampleCov_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {Y : Fin d → Ω → ℝ} {Γ : Matrix (Fin d) (Fin d) ℝ}
    (hΓ : ∀ i : Fin d, Γ i i = ∫ ω, (Y i ω) ^ 2 ∂P) :
    spatialVariance Γ = ∑ i : Fin d, ∫ ω, (Y i ω) ^ 2 ∂P := by
  simp [hΓ]

/-- Second-moment Markov tail bound on the supremum anomaly `max_{1 ≤ i ≤ d} |Y_i|` in terms
of the sum of second moments `∑ i, E[Y_i²]` (`main8.tex:1379-1382`). -/
theorem prob_sup_abs_ge_le_spatialVariance_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {d : ℕ} {Y : Fin d → Ω → ℝ}
    (hY : ∀ i : Fin d, MemLp (Y i) 2 P) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    P.real {ω | ∃ i : Fin d, ϑ ≤ |Y i ω|} ≤
      (∑ i : Fin d, ∫ ω, (Y i ω) ^ 2 ∂P) / ϑ ^ 2 := by
  let S : Ω → ℝ := fun ω ↦ ∑ i : Fin d, (Y i ω) ^ 2
  have hS_int : Integrable S P :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hY i).integrable_sq
  have hS_nonneg : 0 ≤ᵐ[P] S :=
    Filter.Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg (Y i ω)
  have hsub : {ω | ∃ i : Fin d, ϑ ≤ |Y i ω|} ⊆ {ω | ϑ ^ 2 ≤ S ω} := by
    rintro ω ⟨i, hi⟩
    calc ϑ ^ 2 ≤ |Y i ω| ^ 2 := by gcongr
      _ = (Y i ω) ^ 2 := sq_abs (Y i ω)
      _ ≤ S ω := Finset.single_le_sum (fun j _ ↦ sq_nonneg (Y j ω)) (Finset.mem_univ i)
  have hmono : P.real {ω | ∃ i : Fin d, ϑ ≤ |Y i ω|} ≤ P.real {ω | ϑ ^ 2 ≤ S ω} :=
    measureReal_mono hsub
  have hmarkov : ϑ ^ 2 * P.real {ω | ϑ ^ 2 ≤ S ω} ≤ ∫ ω, S ω ∂P :=
    mul_meas_ge_le_integral_of_nonneg hS_nonneg hS_int (ϑ ^ 2)
  have hint_sum : ∫ ω, S ω ∂P = ∑ i : Fin d, ∫ ω, (Y i ω) ^ 2 ∂P :=
    integral_finsetSum Finset.univ fun i _ ↦ (hY i).integrable_sq
  have hϑ_sq : 0 < ϑ ^ 2 := sq_pos_of_pos hϑ
  rw [le_div_iff₀' hϑ_sq]
  calc ϑ ^ 2 * P.real {ω | ∃ i : Fin d, ϑ ≤ |Y i ω|}
      ≤ ϑ ^ 2 * P.real {ω | ϑ ^ 2 ≤ S ω} := by gcongr
    _ ≤ ∫ ω, S ω ∂P := hmarkov
    _ = ∑ i : Fin d, ∫ ω, (Y i ω) ^ 2 ∂P := hint_sum

/-- Spatial-variance form of the second-moment tail bound `P(max_i |Y_i| ≥ ϑ) ≤ Var_sp(Γ) / ϑ²`
when `Γ` has diagonal variances `Γ_{ii} = E[Y_i²]` (`main8.tex:1381`). -/
theorem prob_sup_abs_ge_le_spatialVariance_div_of_diag_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {d : ℕ} {Y : Fin d → Ω → ℝ}
    {Γ : Matrix (Fin d) (Fin d) ℝ}
    (hY : ∀ i : Fin d, MemLp (Y i) 2 P)
    (hΓ : ∀ i : Fin d, Γ i i = ∫ ω, (Y i ω) ^ 2 ∂P)
    {ϑ : ℝ} (hϑ : 0 < ϑ) :
    P.real {ω | ∃ i : Fin d, ϑ ≤ |Y i ω|} ≤ spatialVariance Γ / ϑ ^ 2 := by
  rw [spatialVariance_sampleCov_eq hΓ]
  exact prob_sup_abs_ge_le_spatialVariance_div hY hϑ

end Papers.arxiv_2603_01617
