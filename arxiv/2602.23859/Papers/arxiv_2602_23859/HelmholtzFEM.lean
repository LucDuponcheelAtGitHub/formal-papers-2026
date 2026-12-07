module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Liverani and Enrique Zuazua,
   "HYCO: A Formalism for Hybrid-Cooperative PDE Modelling", arXiv:2602.23859 (2026-05-12),
   https://arxiv.org/abs/2602.23859. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   formalism, PDE models, and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.BilinearQ1.Galerkin
public import Papers.arxiv_2602_23859.Formulation
public import Papers.arxiv_2602_23859.Helmholtz

import PaperLib.NumericalAnalysis.NeuralNetwork.FiniteInterpolation
import PaperLib.NumericalAnalysis.NeuralNetwork.UniversalApprox

/-!
# Bilinear `Q₁` Finite Element Helmholtz Solver and Pure ReLU ResNet Expressivity

This module complements `Papers.arxiv_2602_23859.Helmholtz` with two core ingredients for the
Section 4.2 HYCO Helmholtz benchmark in Liverani and Zuazua (`arXiv:2602.23859`, `2026-05-12`):

1. **General `m × m` bilinear `Q₁` finite element discretization of Eq. (4.2)** on
   `helmholtzDomain = [-π, π]²`:
   - nodal `Q₁` basis `helmholtzQ1Basis m p` vanishing identically on `frontier helmholtzDomain`
     (`helmholtzQ1Basis_eq_zero_frontier`);
   - diffusion stiffness matrix `helmholtzQ1StiffnessMatrix m Λ` (`Matrix.q1VarStiffness2D`) and
     reaction mass matrix `helmholtzQ1MassMatrix m Λ` with positive definiteness
     `posDef_helmholtzQ1Matrix` whenever `0 ≤ Λ 0`;
   - unique variational solution `helmholtzQ1Coeffs m Λ` and continuous finite element field
     `helmholtzQ1FEMPhy m Λ : TauCeti.CoordinateSpace 2 → ℝ` (`continuous_helmholtzQ1FEMPhy`,
     `helmholtzQ1FEMPhy_eq_zero_frontier`, `helmholtzQ1Matrix_mulVec_coeffs`).
2. **Pure `ReluResNet` expressivity without external skip terms**:
   - exact embedding `ReluResNet.ofTwoLayerANN` of any two-layer ReLU ANN of hidden width `w ≤ dHid`
     into `ReluResNet dIn (dIn + dHid) dOut` (`ReluResNet.eval_ofTwoLayerANN`);
   - uniform `ε`-approximation on `helmholtzDomain` by a pure `ReluResNet 2 dHid 1`
     (`exists_reluResNet_uniform_approx_helmholtzDomain`);
   - exact finite-sensor interpolation on any `k ≤ 84` distinct sensors (in particular `k = 25`
     from Section 4.2) by the paper's `PaperHelmholtzResNet = ReluResNet 2 256 1`
     (`exists_paperHelmholtzResNet_sensor_interp`).
-/

public section

namespace Papers.arxiv_2602_23859

open MeasureTheory Set
open scoped Matrix

/-! ### 1. General `m × m` Bilinear `Q₁` Finite Element Discretization of Eq. (4.2) -/

section BilinearQ1FEM

/-- Uniform 1D mesh width `h_m = 2π / (m + 1)` partitioning `[-π, π]` into `m + 1` subintervals
with `m` interior nodes. -/
noncomputable def helmholtzQ1Step (m : ℕ) : ℝ := 2 * Real.pi / ((m : ℝ) + 1)

lemma helmholtzQ1Step_def (m : ℕ) :
    helmholtzQ1Step m = 2 * Real.pi / ((m : ℝ) + 1) := by rfl

/-- Strict positivity `0 < helmholtzQ1Step m` for every mesh parameter `m : ℕ`. -/
theorem helmholtzQ1Step_pos (m : ℕ) : 0 < helmholtzQ1Step m := by
  rw [helmholtzQ1Step_def]
  positivity [Real.pi_pos]

/-- The `k`-th 1D grid node `x_k = -π + k * h_m` on `[-π, π]`. -/
noncomputable def helmholtzQ1GridNode (m k : ℕ) : ℝ :=
  Matrix.gridNode1D (-Real.pi) (helmholtzQ1Step m) k

lemma helmholtzQ1GridNode_def (m k : ℕ) :
    helmholtzQ1GridNode m k = Matrix.gridNode1D (-Real.pi) (helmholtzQ1Step m) k := by rfl

@[simp] lemma helmholtzQ1GridNode_zero (m : ℕ) : helmholtzQ1GridNode m 0 = -Real.pi := by
  simp [helmholtzQ1GridNode]

@[simp] theorem helmholtzQ1GridNode_last (m : ℕ) :
    helmholtzQ1GridNode m (m + 1) = Real.pi := by
  simp only [helmholtzQ1GridNode, Matrix.gridNode1D_def, helmholtzQ1Step_def]
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [Nat.cast_add, Nat.cast_one]
  field_simp [hm]
  ring

/-- The closed `Q₁` mesh square `[-π, π]²` coincides with `helmholtzDomain`. -/
@[simp] theorem q1ClosedSquare_helmholtz (m : ℕ) :
    Matrix.q1ClosedSquare m (-Real.pi) (helmholtzQ1Step m) = helmholtzDomain := by
  ext x
  simp only [Matrix.mem_q1ClosedSquare_iff, mem_helmholtzDomain_iff]
  have hlast : Matrix.gridNode1D (-Real.pi) (helmholtzQ1Step m) (m + 1) = Real.pi :=
    helmholtzQ1GridNode_last m
  rw [hlast]

/-- Interior 2D `Q₁` nodal basis function
`φ_p(x₀, x₁) = φ_{p₁}(x₀) * φ_{p₂}(x₁)` on `helmholtzDomain` for `p : Fin m × Fin m`. -/
noncomputable def helmholtzQ1Basis (m : ℕ) (p : Fin m × Fin m)
    (x : TauCeti.CoordinateSpace 2) : ℝ :=
  Matrix.hatFun1D (-Real.pi) (helmholtzQ1Step m) p.1 (x 0) *
    Matrix.hatFun1D (-Real.pi) (helmholtzQ1Step m) p.2 (x 1)

lemma helmholtzQ1Basis_def (m : ℕ) (p : Fin m × Fin m) (x : TauCeti.CoordinateSpace 2) :
    helmholtzQ1Basis m p x =
      Matrix.hatFun1D (-Real.pi) (helmholtzQ1Step m) p.1 (x 0) *
        Matrix.hatFun1D (-Real.pi) (helmholtzQ1Step m) p.2 (x 1) := by rfl

/-- Global continuity of every `Q₁` nodal basis function `helmholtzQ1Basis m p`. -/
theorem continuous_helmholtzQ1Basis (m : ℕ) (p : Fin m × Fin m) :
    Continuous (helmholtzQ1Basis m p) :=
  ((Matrix.continuous_hatFun1D (-Real.pi) (helmholtzQ1Step m) p.1).comp
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).mul
    ((Matrix.continuous_hatFun1D (-Real.pi) (helmholtzQ1Step m) p.2).comp
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))

private lemma hatFun1D_eq_zero_at_left_boundary (m : ℕ) (i : Fin m) :
    Matrix.hatFun1D (-Real.pi) (helmholtzQ1Step m) i (-Real.pi) = 0 := by
  rw [Matrix.hatFun1D_def, Matrix.gridNode1D_def]
  have hh : 0 < helmholtzQ1Step m := helmholtzQ1Step_pos m
  have hi : (1 : ℝ) ≤ (i.1 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i.1]
  have habs : |-Real.pi - (-Real.pi + ((i.1 + 1 : ℕ) : ℝ) * helmholtzQ1Step m)| /
      helmholtzQ1Step m = (i.1 : ℝ) + 1 := by
    have hneg : -Real.pi - (-Real.pi + ((i.1 + 1 : ℕ) : ℝ) * helmholtzQ1Step m) =
        -(((i.1 : ℝ) + 1) * helmholtzQ1Step m) := by push_cast; ring
    rw [hneg, abs_neg, abs_of_pos (mul_pos (by linarith) hh), mul_div_cancel_right₀ _ hh.ne']
  rw [habs]
  exact max_eq_left (by linarith)

private lemma hatFun1D_eq_zero_at_right_boundary (m : ℕ) (i : Fin m) :
    Matrix.hatFun1D (-Real.pi) (helmholtzQ1Step m) i Real.pi = 0 := by
  rw [Matrix.hatFun1D_def, Matrix.gridNode1D_def]
  have hh : 0 < helmholtzQ1Step m := helmholtzQ1Step_pos m
  have h2pi : 2 * Real.pi = ((m : ℝ) + 1) * helmholtzQ1Step m := by
    rw [helmholtzQ1Step_def, mul_div_cancel₀ _ (by positivity)]
  have hdiff : Real.pi - (-Real.pi + ((i.1 + 1 : ℕ) : ℝ) * helmholtzQ1Step m) =
      (((m : ℝ) - (i.1 : ℝ)) * helmholtzQ1Step m) := by
    calc Real.pi - (-Real.pi + ((i.1 + 1 : ℕ) : ℝ) * helmholtzQ1Step m)
        = 2 * Real.pi - ((i.1 : ℝ) + 1) * helmholtzQ1Step m := by push_cast; ring
      _ = ((m : ℝ) + 1) * helmholtzQ1Step m - ((i.1 : ℝ) + 1) * helmholtzQ1Step m := by rw [h2pi]
      _ = ((m : ℝ) - (i.1 : ℝ)) * helmholtzQ1Step m := by ring
  have hmi : (1 : ℝ) ≤ (m : ℝ) - (i.1 : ℝ) := by
    have hi : i.1 + 1 ≤ m := i.isLt
    have : (i.1 : ℝ) + 1 ≤ m := by exact_mod_cast hi
    linarith
  have habs : |Real.pi - (-Real.pi + ((i.1 + 1 : ℕ) : ℝ) * helmholtzQ1Step m)| /
      helmholtzQ1Step m = (m : ℝ) - (i.1 : ℝ) := by
    rw [hdiff, abs_of_pos (mul_pos (by linarith) hh), mul_div_cancel_right₀ _ hh.ne']
  rw [habs]
  exact max_eq_left (by linarith)

/-- Every `Q₁` basis function `helmholtzQ1Basis m p` satisfies the homogeneous Dirichlet boundary
condition on `frontier helmholtzDomain`. -/
theorem helmholtzQ1Basis_eq_zero_frontier (m : ℕ) (p : Fin m × Fin m) :
    ∀ x ∈ frontier helmholtzDomain, helmholtzQ1Basis m p x = 0 := by
  intro x hx
  have hfr : x 0 = -Real.pi ∨ x 0 = Real.pi ∨ x 1 = -Real.pi ∨ x 1 = Real.pi := by
    have hcl : x ∈ helmholtzDomain := isClosed_helmholtzDomain'.frontier_subset hx
    by_contra hnot
    push Not at hnot
    have hint : x ∈ interior helmholtzDomain := by
      have hsub : {y : TauCeti.CoordinateSpace 2 |
          y 0 ∈ Set.Ioo (-Real.pi) Real.pi ∧ y 1 ∈ Set.Ioo (-Real.pi) Real.pi} ⊆
          helmholtzDomain := fun y hy ↦
        (mem_helmholtzDomain_iff y).mpr ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2⟩
      have hopen : IsOpen {y : TauCeti.CoordinateSpace 2 |
          y 0 ∈ Set.Ioo (-Real.pi) Real.pi ∧ y 1 ∈ Set.Ioo (-Real.pi) Real.pi} :=
        (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
          (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
      refine hopen.subset_interior_iff.mpr hsub ?_
      rw [mem_helmholtzDomain_iff] at hcl
      exact ⟨⟨lt_of_le_of_ne hcl.1.1 (Ne.symm hnot.1), lt_of_le_of_ne hcl.1.2 hnot.2.1⟩,
        ⟨lt_of_le_of_ne hcl.2.1 (Ne.symm hnot.2.2.1), lt_of_le_of_ne hcl.2.2 hnot.2.2.2⟩⟩
    exact hx.2 hint
  rw [helmholtzQ1Basis_def]
  rcases hfr with h0 | h0 | h1 | h1
  · rw [h0, hatFun1D_eq_zero_at_left_boundary, zero_mul]
  · rw [h0, hatFun1D_eq_zero_at_right_boundary, zero_mul]
  · rw [h1, hatFun1D_eq_zero_at_left_boundary, mul_zero]
  · rw [h1, hatFun1D_eq_zero_at_right_boundary, mul_zero]
where
  isClosed_helmholtzDomain' : IsClosed helmholtzDomain := by
    rw [helmholtzDomain_def]
    exact (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))

/-- Kronecker-delta nodal property of `helmholtzQ1Basis m p` at interior grid nodes
`(x_{q₁+1}, x_{q₂+1})`. -/
theorem helmholtzQ1Basis_gridNode (m : ℕ) (p q : Fin m × Fin m) :
    helmholtzQ1Basis m p
        (WithLp.toLp 2 ![helmholtzQ1GridNode m (q.1.1 + 1),
          helmholtzQ1GridNode m (q.2.1 + 1)]) =
      if p = q then 1 else 0 := by
  rw [helmholtzQ1Basis_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, helmholtzQ1GridNode]
  rw [Matrix.hatFun1D_gridNode (helmholtzQ1Step_pos m) p.1 q.1,
    Matrix.hatFun1D_gridNode (helmholtzQ1Step_pos m) p.2 q.2]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [Prod.ext_iff, h1, h2]

/-- Variable-coefficient `Q₁` diffusion stiffness matrix for `helmholtzKappa Λ` on `[-π, π]²`. -/
noncomputable def helmholtzQ1StiffnessMatrix (m : ℕ) (Λ : EuclideanSpace ℝ (Fin 6)) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  Matrix.q1VarStiffness2D m (-Real.pi) (helmholtzQ1Step m) (helmholtzKappa Λ)

lemma helmholtzQ1StiffnessMatrix_def (m : ℕ) (Λ : EuclideanSpace ℝ (Fin 6)) :
    helmholtzQ1StiffnessMatrix m Λ =
      Matrix.q1VarStiffness2D m (-Real.pi) (helmholtzQ1Step m) (helmholtzKappa Λ) := by rfl

/-- Symmetric positive definiteness of `helmholtzQ1StiffnessMatrix m Λ` whenever `0 ≤ Λ 0`. -/
theorem posDef_helmholtzQ1StiffnessMatrix (m : ℕ) {Λ : EuclideanSpace ℝ (Fin 6)} (hΛ : 0 ≤ Λ 0) :
    (helmholtzQ1StiffnessMatrix m Λ).PosDef := by
  rw [helmholtzQ1StiffnessMatrix_def]
  refine Matrix.posDef_q1VarStiffness2D (helmholtzQ1Step_pos m) ?_ ?_
  · rw [q1ClosedSquare_helmholtz]
    exact (contDiff_helmholtzKappa (n := 0) Λ).continuous.continuousOn
  · intro z _
    exact lt_of_lt_of_le zero_lt_one (one_le_helmholtzKappa hΛ z)

/-- Cell-assembled `Q₁` weighted reaction mass matrix
`M_{p, q}(Λ) = ∫_{[-π, π]²} η_Λ(x)² φ_p(x) φ_q(x) dx`. -/
noncomputable def helmholtzQ1MassMatrix (m : ℕ) (Λ : EuclideanSpace ℝ (Fin 6)) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  Matrix.of fun p q ↦ ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
    ∫ x in Matrix.gridNode1D (-Real.pi) (helmholtzQ1Step m) k.1..
        Matrix.gridNode1D (-Real.pi) (helmholtzQ1Step m) (k.1 + 1),
      ∫ y in Matrix.gridNode1D (-Real.pi) (helmholtzQ1Step m) l.1..
          Matrix.gridNode1D (-Real.pi) (helmholtzQ1Step m) (l.1 + 1),
        helmholtzEta Λ (WithLp.toLp 2 ![x, y]) ^ 2 *
          Matrix.q1CellVal k l p (-Real.pi) (helmholtzQ1Step m) x y *
          Matrix.q1CellVal k l q (-Real.pi) (helmholtzQ1Step m) x y

lemma helmholtzQ1MassMatrix_def (m : ℕ) (Λ : EuclideanSpace ℝ (Fin 6)) :
    helmholtzQ1MassMatrix m Λ =
      Matrix.of fun p q ↦ ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
        ∫ x in Matrix.gridNode1D (-Real.pi) (helmholtzQ1Step m) k.1..
            Matrix.gridNode1D (-Real.pi) (helmholtzQ1Step m) (k.1 + 1),
          ∫ y in Matrix.gridNode1D (-Real.pi) (helmholtzQ1Step m) l.1..
              Matrix.gridNode1D (-Real.pi) (helmholtzQ1Step m) (l.1 + 1),
            helmholtzEta Λ (WithLp.toLp 2 ![x, y]) ^ 2 *
              Matrix.q1CellVal k l p (-Real.pi) (helmholtzQ1Step m) x y *
              Matrix.q1CellVal k l q (-Real.pi) (helmholtzQ1Step m) x y := by rfl

/-- `helmholtzQ1MassMatrix m Λ` is unconditionally symmetric. -/
theorem isSymm_helmholtzQ1MassMatrix (m : ℕ) (Λ : EuclideanSpace ℝ (Fin 6)) :
    (helmholtzQ1MassMatrix m Λ).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, helmholtzQ1MassMatrix_def, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
    intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_congr fun y _ ↦ ?_
  ring

private lemma intervalIntegrable_q1Mass_cell (m : ℕ) (Λ : EuclideanSpace ℝ (Fin 6))
    (k l : Fin (m + 1)) (p q : Fin m × Fin m) :
    let x₀ := (-Real.pi : ℝ)
    let h := helmholtzQ1Step m
    IntervalIntegrable (fun x ↦
      ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
        helmholtzEta Λ (WithLp.toLp 2 ![x, y]) ^ 2 *
          Matrix.q1CellVal k l p x₀ h x y * Matrix.q1CellVal k l q x₀ h x y)
      volume (Matrix.gridNode1D x₀ h k.1) (Matrix.gridNode1D x₀ h (k.1 + 1)) := by
  intro x₀ h
  have hcont_prod : Continuous (fun z : ℝ × ℝ ↦
      helmholtzEta Λ (WithLp.toLp 2 ![z.1, z.2]) ^ 2 *
        Matrix.q1CellVal k l p x₀ h z.1 z.2 * Matrix.q1CellVal k l q x₀ h z.1 z.2) := by
    have hη : Continuous (fun z : ℝ × ℝ ↦ helmholtzEta Λ (WithLp.toLp 2 ![z.1, z.2])) :=
      (contDiff_helmholtzEta (n := 0) Λ).continuous.comp
        (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ) |>.comp
          (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]))
    exact ((hη.pow 2).mul (Matrix.continuous_q1CellVal k l p x₀ h)).mul
      (Matrix.continuous_q1CellVal k l q x₀ h)
  have hcont_int : Continuous (fun x ↦
      ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
        helmholtzEta Λ (WithLp.toLp 2 ![x, y]) ^ 2 *
          Matrix.q1CellVal k l p x₀ h x y * Matrix.q1CellVal k l q x₀ h x y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y ↦ helmholtzEta Λ (WithLp.toLp 2 ![x, y]) ^ 2 *
        Matrix.q1CellVal k l p x₀ h x y * Matrix.q1CellVal k l q x₀ h x y)
      hcont_prod _ _
  exact hcont_int.intervalIntegrable _ _

/-- Quadratic form identity for `helmholtzQ1MassMatrix m Λ`. -/
theorem dotProduct_mulVec_helmholtzQ1MassMatrix (m : ℕ) (Λ : EuclideanSpace ℝ (Fin 6))
    (v : Fin m × Fin m → ℝ) :
    v ⬝ᵥ (helmholtzQ1MassMatrix m Λ *ᵥ v) =
      ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
        ∫ x in Matrix.gridNode1D (-Real.pi) (helmholtzQ1Step m) k.1..
            Matrix.gridNode1D (-Real.pi) (helmholtzQ1Step m) (k.1 + 1),
          ∫ y in Matrix.gridNode1D (-Real.pi) (helmholtzQ1Step m) l.1..
              Matrix.gridNode1D (-Real.pi) (helmholtzQ1Step m) (l.1 + 1),
            helmholtzEta Λ (WithLp.toLp 2 ![x, y]) ^ 2 *
              (∑ p : Fin m × Fin m,
                v p * Matrix.q1CellVal k l p (-Real.pi) (helmholtzQ1Step m) x y) ^ 2 := by
  let x₀ := (-Real.pi : ℝ)
  let h := helmholtzQ1Step m
  have hint_y : ∀ (k l : Fin (m + 1)) (p q : Fin m × Fin m) (x : ℝ),
      IntervalIntegrable (fun y ↦
        helmholtzEta Λ (WithLp.toLp 2 ![x, y]) ^ 2 *
          Matrix.q1CellVal k l p x₀ h x y * Matrix.q1CellVal k l q x₀ h x y)
        volume (Matrix.gridNode1D x₀ h l.1) (Matrix.gridNode1D x₀ h (l.1 + 1)) := by
    intro k l p q x
    have hη : Continuous (fun y : ℝ ↦ helmholtzEta Λ (WithLp.toLp 2 ![x, y])) :=
      (contDiff_helmholtzEta (n := 0) Λ).continuous.comp
        (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ) |>.comp
          (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact continuous_id]))
    have hqp : Continuous (fun y : ℝ ↦ Matrix.q1CellVal k l p x₀ h x y) :=
      (Matrix.continuous_q1CellVal k l p x₀ h).comp (continuous_const.prodMk continuous_id)
    have hqq : Continuous (fun y : ℝ ↦ Matrix.q1CellVal k l q x₀ h x y) :=
      (Matrix.continuous_q1CellVal k l q x₀ h).comp (continuous_const.prodMk continuous_id)
    exact (((hη.pow 2).mul hqp).mul hqq).intervalIntegrable _ _
  calc
    v ⬝ᵥ (helmholtzQ1MassMatrix m Λ *ᵥ v)
        = ∑ p : Fin m × Fin m, ∑ q : Fin m × Fin m,
            v p * (helmholtzQ1MassMatrix m Λ p q * v q) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ = ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
          ∑ p : Fin m × Fin m, ∑ q : Fin m × Fin m,
            ∫ x in Matrix.gridNode1D x₀ h k.1..Matrix.gridNode1D x₀ h (k.1 + 1),
              ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
                v p * (v q * (helmholtzEta Λ (WithLp.toLp 2 ![x, y]) ^ 2 *
                  Matrix.q1CellVal k l p x₀ h x y * Matrix.q1CellVal k l q x₀ h x y)) := by
          simp only [helmholtzQ1MassMatrix_def, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
          conv_lhs => enter [2, p]; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          conv_lhs => enter [2, k, 2, p]; rw [Finset.sum_comm]
          conv_lhs => enter [2, k]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
            Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          have hxy := intervalIntegral.integral_const_mul (μ := volume) (v p * v q) (fun x ↦
            ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
              helmholtzEta Λ (WithLp.toLp 2 ![x, y]) ^ 2 *
                Matrix.q1CellVal k l p x₀ h x y * Matrix.q1CellVal k l q x₀ h x y)
            (a := Matrix.gridNode1D x₀ h k.1) (b := Matrix.gridNode1D x₀ h (k.1 + 1))
          calc
            v p * ((∫ x in Matrix.gridNode1D x₀ h k.1..Matrix.gridNode1D x₀ h (k.1 + 1),
                ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
                  helmholtzEta Λ (WithLp.toLp 2 ![x, y]) ^ 2 *
                    Matrix.q1CellVal k l p x₀ h x y * Matrix.q1CellVal k l q x₀ h x y) * v q)
                = (v p * v q) * (∫ x in Matrix.gridNode1D x₀ h k.1..
                    Matrix.gridNode1D x₀ h (k.1 + 1),
                    ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
                      helmholtzEta Λ (WithLp.toLp 2 ![x, y]) ^ 2 *
                        Matrix.q1CellVal k l p x₀ h x y * Matrix.q1CellVal k l q x₀ h x y) := by
                  ring
            _ = ∫ x in Matrix.gridNode1D x₀ h k.1..Matrix.gridNode1D x₀ h (k.1 + 1),
                  (v p * v q) * ∫ y in Matrix.gridNode1D x₀ h l.1..
                    Matrix.gridNode1D x₀ h (l.1 + 1),
                    helmholtzEta Λ (WithLp.toLp 2 ![x, y]) ^ 2 *
                      Matrix.q1CellVal k l p x₀ h x y * Matrix.q1CellVal k l q x₀ h x y :=
                  hxy.symm
            _ = ∫ x in Matrix.gridNode1D x₀ h k.1..Matrix.gridNode1D x₀ h (k.1 + 1),
                  ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
                    v p * (v q * (helmholtzEta Λ (WithLp.toLp 2 ![x, y]) ^ 2 *
                      Matrix.q1CellVal k l p x₀ h x y * Matrix.q1CellVal k l q x₀ h x y)) := by
                  refine intervalIntegral.integral_congr fun x _ ↦ ?_
                  rw [← intervalIntegral.integral_const_mul]
                  refine intervalIntegral.integral_congr fun y _ ↦ by ring
    _ = ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
          ∫ x in Matrix.gridNode1D x₀ h k.1..Matrix.gridNode1D x₀ h (k.1 + 1),
            ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
              helmholtzEta Λ (WithLp.toLp 2 ![x, y]) ^ 2 *
                (∑ p : Fin m × Fin m, v p * Matrix.q1CellVal k l p x₀ h x y) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          have hsum_x : (∑ p : Fin m × Fin m, ∑ q : Fin m × Fin m,
              ∫ x in Matrix.gridNode1D x₀ h k.1..Matrix.gridNode1D x₀ h (k.1 + 1),
                ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
                  v p * (v q * (helmholtzEta Λ (WithLp.toLp 2 ![x, y]) ^ 2 *
                    Matrix.q1CellVal k l p x₀ h x y * Matrix.q1CellVal k l q x₀ h x y))) =
              ∫ x in Matrix.gridNode1D x₀ h k.1..Matrix.gridNode1D x₀ h (k.1 + 1),
                ∑ p : Fin m × Fin m, ∑ q : Fin m × Fin m,
                  ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
                    v p * (v q * (helmholtzEta Λ (WithLp.toLp 2 ![x, y]) ^ 2 *
                      Matrix.q1CellVal k l p x₀ h x y * Matrix.q1CellVal k l q x₀ h x y)) := by
            have h1 : ∀ p : Fin m × Fin m,
                (∑ q : Fin m × Fin m,
                  ∫ x in Matrix.gridNode1D x₀ h k.1..Matrix.gridNode1D x₀ h (k.1 + 1),
                    ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
                      v p * (v q * (helmholtzEta Λ (WithLp.toLp 2 ![x, y]) ^ 2 *
                        Matrix.q1CellVal k l p x₀ h x y * Matrix.q1CellVal k l q x₀ h x y))) =
                ∫ x in Matrix.gridNode1D x₀ h k.1..Matrix.gridNode1D x₀ h (k.1 + 1),
                  ∑ q : Fin m × Fin m,
                    ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
                      v p * (v q * (helmholtzEta Λ (WithLp.toLp 2 ![x, y]) ^ 2 *
                        Matrix.q1CellVal k l p x₀ h x y * Matrix.q1CellVal k l q x₀ h x y)) := by
              intro p
              rw [← intervalIntegral.integral_finsetSum]
              intro q _
              have hi := intervalIntegrable_q1Mass_cell m Λ k l p q
              simpa [mul_assoc, intervalIntegral.integral_const_mul] using
                hi.const_mul (v p * v q)
            simp_rw [h1]
            rw [← intervalIntegral.integral_finsetSum]
            intro p _
            have hsum_int : IntervalIntegrable (∑ q : Fin m × Fin m, fun x ↦
                ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
                  v p * (v q * (helmholtzEta Λ (WithLp.toLp 2 ![x, y]) ^ 2 *
                    Matrix.q1CellVal k l p x₀ h x y * Matrix.q1CellVal k l q x₀ h x y)))
                volume (Matrix.gridNode1D x₀ h k.1) (Matrix.gridNode1D x₀ h (k.1 + 1)) := by
              refine IntervalIntegrable.sum Finset.univ fun q _ ↦ ?_
              have hi := intervalIntegrable_q1Mass_cell m Λ k l p q
              simpa [mul_assoc, intervalIntegral.integral_const_mul] using hi.const_mul (v p * v q)
            have hfn : (fun x ↦ ∑ q : Fin m × Fin m,
                ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
                  v p * (v q * (helmholtzEta Λ (WithLp.toLp 2 ![x, y]) ^ 2 *
                    Matrix.q1CellVal k l p x₀ h x y * Matrix.q1CellVal k l q x₀ h x y))) =
                ∑ q : Fin m × Fin m, fun x ↦
                  ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
                    v p * (v q * (helmholtzEta Λ (WithLp.toLp 2 ![x, y]) ^ 2 *
                      Matrix.q1CellVal k l p x₀ h x y * Matrix.q1CellVal k l q x₀ h x y)) := by
              ext x; simp only [Finset.sum_apply]
            rw [hfn]; exact hsum_int
          rw [hsum_x]
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          have hsum_y : (∑ p : Fin m × Fin m, ∑ q : Fin m × Fin m,
              ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
                v p * (v q * (helmholtzEta Λ (WithLp.toLp 2 ![x, y]) ^ 2 *
                  Matrix.q1CellVal k l p x₀ h x y * Matrix.q1CellVal k l q x₀ h x y))) =
              ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
                ∑ p : Fin m × Fin m, ∑ q : Fin m × Fin m,
                  v p * (v q * (helmholtzEta Λ (WithLp.toLp 2 ![x, y]) ^ 2 *
                    Matrix.q1CellVal k l p x₀ h x y * Matrix.q1CellVal k l q x₀ h x y)) := by
            have h1 : ∀ p : Fin m × Fin m,
                (∑ q : Fin m × Fin m,
                  ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
                    v p * (v q * (helmholtzEta Λ (WithLp.toLp 2 ![x, y]) ^ 2 *
                      Matrix.q1CellVal k l p x₀ h x y * Matrix.q1CellVal k l q x₀ h x y))) =
                ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
                  ∑ q : Fin m × Fin m,
                    v p * (v q * (helmholtzEta Λ (WithLp.toLp 2 ![x, y]) ^ 2 *
                      Matrix.q1CellVal k l p x₀ h x y * Matrix.q1CellVal k l q x₀ h x y)) := by
              intro p
              rw [← intervalIntegral.integral_finsetSum]
              intro q _
              simpa [mul_assoc] using (hint_y k l p q x).const_mul (v p * v q)
            simp_rw [h1]
            rw [← intervalIntegral.integral_finsetSum]
            intro p _
            have hsum_int : IntervalIntegrable (∑ q : Fin m × Fin m, fun y ↦
                v p * (v q * (helmholtzEta Λ (WithLp.toLp 2 ![x, y]) ^ 2 *
                  Matrix.q1CellVal k l p x₀ h x y * Matrix.q1CellVal k l q x₀ h x y)))
                volume (Matrix.gridNode1D x₀ h l.1) (Matrix.gridNode1D x₀ h (l.1 + 1)) := by
              refine IntervalIntegrable.sum Finset.univ fun q _ ↦ ?_
              simpa [mul_assoc] using (hint_y k l p q x).const_mul (v p * v q)
            have hfn : (fun y ↦ ∑ q : Fin m × Fin m,
                v p * (v q * (helmholtzEta Λ (WithLp.toLp 2 ![x, y]) ^ 2 *
                  Matrix.q1CellVal k l p x₀ h x y * Matrix.q1CellVal k l q x₀ h x y))) =
                ∑ q : Fin m × Fin m, fun y ↦
                  v p * (v q * (helmholtzEta Λ (WithLp.toLp 2 ![x, y]) ^ 2 *
                    Matrix.q1CellVal k l p x₀ h x y * Matrix.q1CellVal k l q x₀ h x y)) := by
              ext y; simp only [Finset.sum_apply]
            rw [hfn]; exact hsum_int
          rw [hsum_y]
          refine intervalIntegral.integral_congr fun y _ ↦ ?_
          simp only [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

/-- `helmholtzQ1MassMatrix m Λ` is unconditionally symmetric positive semidefinite. -/
theorem posSemidef_helmholtzQ1MassMatrix (m : ℕ) (Λ : EuclideanSpace ℝ (Fin 6)) :
    (helmholtzQ1MassMatrix m Λ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (isSymm_helmholtzQ1MassMatrix m Λ).eq
  · simp only [star_trivial]
    rw [dotProduct_mulVec_helmholtzQ1MassMatrix]
    refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ ?_
    have hk_le : Matrix.gridNode1D (-Real.pi) (helmholtzQ1Step m) k.1 ≤
        Matrix.gridNode1D (-Real.pi) (helmholtzQ1Step m) (k.1 + 1) :=
      Matrix.gridNode1D_mono (-Real.pi) (helmholtzQ1Step_pos m).le (Nat.le_succ k.1)
    have hl_le : Matrix.gridNode1D (-Real.pi) (helmholtzQ1Step m) l.1 ≤
        Matrix.gridNode1D (-Real.pi) (helmholtzQ1Step m) (l.1 + 1) :=
      Matrix.gridNode1D_mono (-Real.pi) (helmholtzQ1Step_pos m).le (Nat.le_succ l.1)
    refine intervalIntegral.integral_nonneg hk_le fun x _ ↦
      intervalIntegral.integral_nonneg hl_le fun y _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Full assembled `m × m` bilinear `Q₁` finite element system matrix
`A_m(Λ) = K_m(Λ) + M_m(Λ)` for the heterogeneous Helmholtz operator `-∇ · (κ_Λ ∇ u) + η_Λ² u`
on `helmholtzDomain = [-π, π]²`. -/
noncomputable def helmholtzQ1Matrix (m : ℕ) (Λ : EuclideanSpace ℝ (Fin 6)) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  helmholtzQ1StiffnessMatrix m Λ + helmholtzQ1MassMatrix m Λ

lemma helmholtzQ1Matrix_def (m : ℕ) (Λ : EuclideanSpace ℝ (Fin 6)) :
    helmholtzQ1Matrix m Λ = helmholtzQ1StiffnessMatrix m Λ + helmholtzQ1MassMatrix m Λ := by rfl

/-- Symmetric positive definiteness of the assembled `Q₁` FEM Helmholtz matrix
`helmholtzQ1Matrix m Λ` for every mesh size `m : ℕ` whenever `0 ≤ Λ 0`. -/
theorem posDef_helmholtzQ1Matrix (m : ℕ) {Λ : EuclideanSpace ℝ (Fin 6)} (hΛ : 0 ≤ Λ 0) :
    (helmholtzQ1Matrix m Λ).PosDef :=
  (posDef_helmholtzQ1StiffnessMatrix m hΛ).add_posSemidef (posSemidef_helmholtzQ1MassMatrix m Λ)

/-- Invertibility of `helmholtzQ1Matrix m Λ` whenever `0 ≤ Λ 0`. -/
theorem isUnit_helmholtzQ1Matrix (m : ℕ) {Λ : EuclideanSpace ℝ (Fin 6)} (hΛ : 0 ≤ Λ 0) :
    IsUnit (helmholtzQ1Matrix m Λ) :=
  (posDef_helmholtzQ1Matrix m hΛ).isUnit

/-- Finite element load vector `b_p = ∫_Ω f†(x) φ_p(x) dx` for the ground-truth Helmholtz forcing
`helmholtzRefF paperHelmholtzParams`. -/
noncomputable def helmholtzQ1Load (m : ℕ) : Fin m × Fin m → ℝ :=
  fun p ↦ ∫ x in helmholtzDomain, helmholtzRefF paperHelmholtzParams x * helmholtzQ1Basis m p x

lemma helmholtzQ1Load_def (m : ℕ) (p : Fin m × Fin m) :
    helmholtzQ1Load m p =
      ∫ x in helmholtzDomain,
        helmholtzRefF paperHelmholtzParams x * helmholtzQ1Basis m p x := by rfl

/-- Unique nodal coefficient vector `c(Λ) = (A_m(Λ))⁻¹ b` solving the `m × m` `Q₁` FEM system. -/
noncomputable def helmholtzQ1Coeffs (m : ℕ) (Λ : EuclideanSpace ℝ (Fin 6)) :
    Fin m × Fin m → ℝ :=
  (helmholtzQ1Matrix m Λ)⁻¹ *ᵥ helmholtzQ1Load m

lemma helmholtzQ1Coeffs_def (m : ℕ) (Λ : EuclideanSpace ℝ (Fin 6)) :
    helmholtzQ1Coeffs m Λ = (helmholtzQ1Matrix m Λ)⁻¹ *ᵥ helmholtzQ1Load m := by rfl

/-- Exact discrete linear system identity `helmholtzQ1Matrix m Λ *ᵥ helmholtzQ1Coeffs m Λ = b`
whenever `0 ≤ Λ 0`. -/
theorem helmholtzQ1Matrix_mulVec_coeffs (m : ℕ) {Λ : EuclideanSpace ℝ (Fin 6)} (hΛ : 0 ≤ Λ 0) :
    helmholtzQ1Matrix m Λ *ᵥ helmholtzQ1Coeffs m Λ = helmholtzQ1Load m := by
  have hu : IsUnit (helmholtzQ1Matrix m Λ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_helmholtzQ1Matrix m hΛ)
  rw [helmholtzQ1Coeffs_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]

/-- Uniqueness of the `Q₁` FEM nodal solution vector whenever `0 ≤ Λ 0`. -/
theorem helmholtzQ1Coeffs_unique (m : ℕ) {Λ : EuclideanSpace ℝ (Fin 6)} (hΛ : 0 ≤ Λ 0)
    {c : Fin m × Fin m → ℝ} (hc : helmholtzQ1Matrix m Λ *ᵥ c = helmholtzQ1Load m) :
    c = helmholtzQ1Coeffs m Λ :=
  (posDef_helmholtzQ1Matrix m hΛ).mulVec_injective
    (hc.trans (helmholtzQ1Matrix_mulVec_coeffs m hΛ).symm)

/-- Discrete Galerkin variational characterization of `helmholtzQ1Coeffs m Λ`: for every test
coefficient vector `v`, `v ⬝ᵥ (A_m(Λ) *ᵥ c(Λ)) = ∑_p v_p ∫_Ω f† φ_p`. -/
theorem helmholtzQ1FEM_variational_form (m : ℕ) {Λ : EuclideanSpace ℝ (Fin 6)} (hΛ : 0 ≤ Λ 0)
    (v : Fin m × Fin m → ℝ) :
    v ⬝ᵥ (helmholtzQ1Matrix m Λ *ᵥ helmholtzQ1Coeffs m Λ) =
      v ⬝ᵥ helmholtzQ1Load m := by
  rw [helmholtzQ1Matrix_mulVec_coeffs m hΛ]

/-- Genuine `m × m` bilinear `Q₁` finite element physical solver field for Eq. (4.2) on
`helmholtzDomain = [-π, π]²`:
`u_{h, Λ}(x) = ∑_{p : Fin m × Fin m} c_p(Λ) φ_p(x)`. -/
noncomputable def helmholtzQ1FEMPhy (m : ℕ) (Λ : EuclideanSpace ℝ (Fin 6))
    (x : TauCeti.CoordinateSpace 2) : ℝ :=
  ∑ p : Fin m × Fin m, helmholtzQ1Coeffs m Λ p * helmholtzQ1Basis m p x

lemma helmholtzQ1FEMPhy_def (m : ℕ) (Λ : EuclideanSpace ℝ (Fin 6))
    (x : TauCeti.CoordinateSpace 2) :
    helmholtzQ1FEMPhy m Λ x =
      ∑ p : Fin m × Fin m, helmholtzQ1Coeffs m Λ p * helmholtzQ1Basis m p x := by rfl

@[simp, grind =] lemma helmholtzQ1FEMPhy_apply (m : ℕ) (Λ : EuclideanSpace ℝ (Fin 6))
    (x : TauCeti.CoordinateSpace 2) :
    helmholtzQ1FEMPhy m Λ x =
      ∑ p : Fin m × Fin m, helmholtzQ1Coeffs m Λ p * helmholtzQ1Basis m p x := by rfl

/-- Global continuity of the `Q₁` finite element field `helmholtzQ1FEMPhy m Λ`. -/
theorem continuous_helmholtzQ1FEMPhy (m : ℕ) (Λ : EuclideanSpace ℝ (Fin 6)) :
    Continuous (helmholtzQ1FEMPhy m Λ) := by
  unfold helmholtzQ1FEMPhy
  exact continuous_finsetSum Finset.univ fun p _ ↦
    continuous_const.mul (continuous_helmholtzQ1Basis m p)

/-- Homogeneous Dirichlet boundary condition of `helmholtzQ1FEMPhy m Λ` on
`frontier helmholtzDomain`. -/
theorem helmholtzQ1FEMPhy_eq_zero_frontier (m : ℕ) (Λ : EuclideanSpace ℝ (Fin 6)) :
    ∀ x ∈ frontier helmholtzDomain, helmholtzQ1FEMPhy m Λ x = 0 := fun x hx ↦ by
  rw [helmholtzQ1FEMPhy_apply]
  exact Finset.sum_eq_zero fun p _ ↦ by
    rw [helmholtzQ1Basis_eq_zero_frontier m p x hx, mul_zero]

/-- Exact nodal recovery: at interior grid node `(x_{q₁+1}, x_{q₂+1})`,
`helmholtzQ1FEMPhy m Λ` equals `helmholtzQ1Coeffs m Λ q`. -/
theorem helmholtzQ1FEMPhy_gridNode (m : ℕ) (Λ : EuclideanSpace ℝ (Fin 6)) (q : Fin m × Fin m) :
    helmholtzQ1FEMPhy m Λ
        (WithLp.toLp 2 ![helmholtzQ1GridNode m (q.1.1 + 1),
          helmholtzQ1GridNode m (q.2.1 + 1)]) =
      helmholtzQ1Coeffs m Λ q := by
  rw [helmholtzQ1FEMPhy_apply]
  simp only [helmholtzQ1Basis_gridNode, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

end BilinearQ1FEM

/-! ### 2. Pure `ReluResNet` Embedding, Uniform Approximation, and Sensor Interpolation -/

section PureResNetExpressivity

/-- Exact embedding of any two-layer ReLU feedforward network
`x ↦ L₂.eval (multidimAct relu (L₁.eval x))` of hidden width `w ≤ dHid` into a pure
`ReluResNet dIn (dIn + dHid) dOut` without auxiliary skip terms:
the input layer places `x` in the first `dIn` channels, `resLayer₁` applies `L₁` into channels
`dIn .. dIn + w - 1`, `resLayer₂` is zero, and `outLayer` reads `L₂` from those hidden channels.
-/
@[expose] def ReluResNet.ofTwoLayerANN {dIn w dHid dOut : ℕ} (_hw : w ≤ dHid)
    (L₁ : NeuralNetwork.AffineLayer dIn w) (L₂ : NeuralNetwork.AffineLayer w dOut) :
    ReluResNet dIn (dIn + dHid) dOut where
  inLayer :=
    { weight := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
      bias := 0 }
  resLayer₁ :=
    { weight := Matrix.of fun i k ↦
        if hi : dIn ≤ i.1 ∧ i.1 - dIn < w then
          if hk : k.1 < dIn then L₁.weight ⟨i.1 - dIn, hi.2⟩ ⟨k.1, hk⟩ else 0
        else 0
      bias := fun i ↦
        if hi : dIn ≤ i.1 ∧ i.1 - dIn < w then L₁.bias ⟨i.1 - dIn, hi.2⟩ else 0 }
  resLayer₂ := ⟨0, 0⟩
  outLayer :=
    { weight := Matrix.of fun r k ↦
        if hk : dIn ≤ k.1 ∧ k.1 - dIn < w then L₂.weight r ⟨k.1 - dIn, hk.2⟩ else 0
      bias := L₂.bias }

/-- Forward evaluation of `ReluResNet.ofTwoLayerANN hw L₁ L₂` agrees pointwise everywhere with the
two-layer ReLU network `(L₁, L₂)`. -/
theorem ReluResNet.eval_ofTwoLayerANN {dIn w dHid dOut : ℕ} (hw : w ≤ dHid)
    (L₁ : NeuralNetwork.AffineLayer dIn w) (L₂ : NeuralNetwork.AffineLayer w dOut)
    (x : Fin dIn → ℝ) :
    (ReluResNet.ofTwoLayerANN hw L₁ L₂).eval x =
      L₂.eval (NeuralNetwork.multidimAct NeuralNetwork.relu (L₁.eval x)) := by
  let R := ReluResNet.ofTwoLayerANN hw L₁ L₂
  have hh₀ : ∀ i : Fin (dIn + dHid), R.inLayer.eval x i =
      if hi : i.1 < dIn then x ⟨i.1, hi⟩ else 0 := by
    intro i
    simp only [R, ReluResNet.ofTwoLayerANN, NeuralNetwork.AffineLayer.eval_apply, Pi.zero_apply,
      add_zero, Matrix.mulVec, dotProduct, Matrix.of_apply]
    by_cases hi : i.1 < dIn
    · simp only [hi, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨i.1, hi⟩]
      · simp
      · intro j _ hji
        have hne : i.1 ≠ j.1 := fun heq ↦ hji (Fin.ext heq.symm)
        simp [hne]
      · simp
    · simp only [hi, ↓reduceDIte]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have hne : i.1 ≠ j.1 := fun heq ↦ hi (heq ▸ j.isLt)
        simp [hne]
  have hh₁_hidden : ∀ u : Fin w,
      (R.inLayer.eval x +
        NeuralNetwork.multidimAct NeuralNetwork.relu (R.resLayer₁.eval (R.inLayer.eval x)))
        ⟨dIn + u.1, by omega⟩ =
      NeuralNetwork.relu (L₁.eval x u) := by
    intro u
    have hi_nlt : ¬ (dIn + u.1 < dIn) := by omega
    have hi_cond : dIn ≤ dIn + u.1 ∧ (dIn + u.1) - dIn < w := ⟨by omega, by simp [u.isLt]⟩
    have h0_at : R.inLayer.eval x ⟨dIn + u.1, by omega⟩ = 0 := by
      simp only [hh₀, hi_nlt, ↓reduceDIte]
    have hres_at : R.resLayer₁.eval (R.inLayer.eval x) ⟨dIn + u.1, by omega⟩ = L₁.eval x u := by
      rw [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_add, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
      have hbias : R.resLayer₁.bias ⟨dIn + u.1, by omega⟩ = L₁.bias u := by
        dsimp only [R, ReluResNet.ofTwoLayerANN]
        rw [dite_eq_left_of_eq_true (eq_true hi_cond)]
        exact congrArg L₁.bias (Fin.ext (Nat.add_sub_cancel_left dIn u.1))
      have hright : (∑ k : Fin dHid,
          R.resLayer₁.weight ⟨dIn + u.1, by omega⟩ (Fin.natAdd dIn k) *
            R.inLayer.eval x (Fin.natAdd dIn k)) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hk : ¬ (Fin.natAdd dIn k).1 < dIn := by simp [Fin.natAdd]
        have hw0 : R.resLayer₁.weight ⟨dIn + u.1, by omega⟩ (Fin.natAdd dIn k) = 0 := by
          dsimp only [R, ReluResNet.ofTwoLayerANN, Matrix.of_apply]
          rw [dite_eq_left_of_eq_true (eq_true hi_cond), dite_eq_right_of_eq_false (eq_false hk)]
        rw [hw0, zero_mul]
      have hleft : (∑ k : Fin dIn,
          R.resLayer₁.weight ⟨dIn + u.1, by omega⟩ (Fin.castAdd dHid k) *
            R.inLayer.eval x (Fin.castAdd dHid k)) =
          ∑ k : Fin dIn, L₁.weight u k * x k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk : (Fin.castAdd dHid k).1 < dIn := by simp
        rw [hh₀, dite_eq_left_of_eq_true (eq_true hk)]
        dsimp only [R, ReluResNet.ofTwoLayerANN, Matrix.of_apply]
        rw [dite_eq_left_of_eq_true (eq_true hi_cond), dite_eq_left_of_eq_true (eq_true hk)]
        exact congrArg₂ (· * ·)
          (congrArg₂ L₁.weight (Fin.ext (Nat.add_sub_cancel_left dIn u.1)) (Fin.ext rfl)) rfl
      rw [hleft, hright, add_zero, hbias]
    rw [Pi.add_apply, h0_at, zero_add, NeuralNetwork.multidimAct_apply, hres_at]
  have hh₂ : ∀ i : Fin (dIn + dHid),
      (let h₀ := R.inLayer.eval x
       let h₁ := h₀ + NeuralNetwork.multidimAct NeuralNetwork.relu (R.resLayer₁.eval h₀)
       h₁ + NeuralNetwork.multidimAct NeuralNetwork.relu (R.resLayer₂.eval h₁)) i =
      (R.inLayer.eval x +
        NeuralNetwork.multidimAct NeuralNetwork.relu (R.resLayer₁.eval (R.inLayer.eval x))) i := by
    intro i
    have hzero : R.resLayer₂.eval
        (R.inLayer.eval x +
          NeuralNetwork.multidimAct NeuralNetwork.relu (R.resLayer₁.eval (R.inLayer.eval x))) i =
        0 := by
      simp [R, ReluResNet.ofTwoLayerANN, NeuralNetwork.AffineLayer.eval_apply]
    simp only [Pi.add_apply, NeuralNetwork.multidimAct_apply, hzero, NeuralNetwork.relu_zero,
      add_zero]
  ext r
  simp only [ReluResNet.eval_def, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  congr 1
  change (∑ k : Fin (dIn + dHid), R.outLayer.weight r k *
    (let h₀ := R.inLayer.eval x
     let h₁ := h₀ + NeuralNetwork.multidimAct NeuralNetwork.relu (R.resLayer₁.eval h₀)
     h₁ + NeuralNetwork.multidimAct NeuralNetwork.relu (R.resLayer₂.eval h₁)) k) =
    ∑ u : Fin w, L₂.weight r u * NeuralNetwork.relu (L₁.eval x u)
  simp_rw [hh₂]
  rw [Fin.sum_univ_add]
  have hleft : (∑ k : Fin dIn, R.outLayer.weight r (Fin.castAdd dHid k) *
      (R.inLayer.eval x + NeuralNetwork.multidimAct NeuralNetwork.relu
        (R.resLayer₁.eval (R.inLayer.eval x))) (Fin.castAdd dHid k)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk : ¬ (dIn ≤ (Fin.castAdd dHid k).1 ∧ (Fin.castAdd dHid k).1 - dIn < w) := by
      simp only [Fin.val_castAdd, not_and, not_lt]; intro h; exact absurd h k.isLt.not_ge
    simp only [R, ReluResNet.ofTwoLayerANN, Matrix.of_apply, hk, ↓reduceDIte, zero_mul]
  rw [hleft, zero_add]
  let g : Fin dHid → ℝ := fun k ↦ if hk : k.1 < w then
    L₂.weight r ⟨k.1, hk⟩ * NeuralNetwork.relu (L₁.eval x ⟨k.1, hk⟩) else 0
  have hsplit : (∑ k : Fin dHid, R.outLayer.weight r (Fin.natAdd dIn k) *
      (R.inLayer.eval x + NeuralNetwork.multidimAct NeuralNetwork.relu
        (R.resLayer₁.eval (R.inLayer.eval x))) (Fin.natAdd dIn k)) =
      ∑ k : Fin dHid, g k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [g]
    by_cases hk : k.1 < w
    · have hcond : dIn ≤ (Fin.natAdd dIn k).1 ∧ (Fin.natAdd dIn k).1 - dIn < w := by
        simp [Fin.natAdd, hk]
      have hidx : (⟨(Fin.natAdd dIn k).1 - dIn, hcond.2⟩ : Fin w) = ⟨k.1, hk⟩ := by
        ext; simp [Fin.natAdd]
      have hw_eq : R.outLayer.weight r (Fin.natAdd dIn k) = L₂.weight r ⟨k.1, hk⟩ := by
        dsimp only [R, ReluResNet.ofTwoLayerANN, Matrix.of_apply]
        rw [dite_eq_left_of_eq_true (eq_true hcond), hidx]
      have hnat : Fin.natAdd dIn k = ⟨dIn + k.1, by omega⟩ := by rfl
      rw [hw_eq, hnat, hh₁_hidden ⟨k.1, hk⟩, dite_eq_left_of_eq_true (eq_true hk)]
    · have hcond : ¬ (dIn ≤ (Fin.natAdd dIn k).1 ∧ (Fin.natAdd dIn k).1 - dIn < w) := by
        simp [Fin.natAdd, hk]
      simp only [R, ReluResNet.ofTwoLayerANN, Matrix.of_apply, hcond, hk, ↓reduceDIte, zero_mul]
  rw [hsplit]
  have hcast : w + (dHid - w) = dHid := Nat.add_sub_cancel' hw
  rw [← Equiv.sum_comp (finCongr hcast) g, Fin.sum_univ_add]
  have hfirst : (∑ u : Fin w, g (finCongr hcast (Fin.castAdd (dHid - w) u))) =
      ∑ u : Fin w, L₂.weight r u * NeuralNetwork.relu (L₁.eval x u) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hu : (finCongr hcast (Fin.castAdd (dHid - w) u)).1 < w := by simp [u.isLt]
    simp only [g, hu, ↓reduceDIte]
    rfl
  have hsecond : (∑ v : Fin (dHid - w), g (finCongr hcast (Fin.natAdd w v))) = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hv : ¬ (finCongr hcast (Fin.natAdd w v)).1 < w := by simp [Fin.natAdd]
    simp only [g, hv, ↓reduceDIte]
  rw [hfirst, hsecond, add_zero]

private lemma exists_twoLayer_of_length_two (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 2) (hout : Φ.outDim = 1) (hlen : Φ.length = 2) :
    ∃ (w : ℕ) (L₁ : NeuralNetwork.AffineLayer 2 w) (L₂ : NeuralNetwork.AffineLayer w 1),
      ∀ x : Fin 2 → ℝ, Φ.realizeAt NeuralNetwork.relu hin hout x =
        L₂.eval (NeuralNetwork.multidimAct NeuralNetwork.relu (L₁.eval x)) := by
  rcases Φ with ⟨m, n, chain⟩
  dsimp only at hin hout hlen
  subst hin hout
  cases chain with
  | single _ => simp [NeuralNetwork.ANN.length, NeuralNetwork.ANNChain.length] at hlen
  | cons L₁ tail =>
    cases tail with
    | single L₂ =>
      refine ⟨_, L₁, L₂, fun x ↦ ?_⟩
      rfl
    | cons _ tail' =>
      have hpos := tail'.length_pos
      simp [NeuralNetwork.ANN.length, NeuralNetwork.ANNChain.length] at hlen
      omega

private lemma isCompact_helmholtzDomain_fem : IsCompact helmholtzDomain := by
  have hclosed : IsClosed helmholtzDomain := by
    rw [helmholtzDomain_def]
    exact (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
  have hbdd : Bornology.IsBounded helmholtzDomain := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : TauCeti.CoordinateSpace 2)]
    refine ⟨2 * Real.pi, fun x hx ↦ ?_⟩
    rw [mem_helmholtzDomain_iff] at hx
    rw [mem_closedBall_zero_iff, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0 : |x 0| ≤ Real.pi := abs_le.mpr hx.1
    have h1 : |x 1| ≤ Real.pi := abs_le.mpr hx.2
    have h0sq : x 0 ^ 2 ≤ Real.pi ^ 2 := by
      rw [← sq_abs (x 0)]; exact (sq_le_sq₀ (abs_nonneg _) Real.pi_pos.le).mpr h0
    have h1sq : x 1 ^ 2 ≤ Real.pi ^ 2 := by
      rw [← sq_abs (x 1)]; exact (sq_le_sq₀ (abs_nonneg _) Real.pi_pos.le).mpr h1
    have hsq : x 0 ^ 2 + x 1 ^ 2 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_pos]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- **Pure `ReluResNet` uniform `ε`-approximation on `helmholtzDomain`**: for any continuous
target `f : TauCeti.CoordinateSpace 2 → ℝ` on `helmholtzDomain = [-π, π]²` and any `ε > 0`, there
exist a hidden width `dHid : ℕ` and a pure `R : ReluResNet 2 dHid 1` (with no sinusoidal skip
augmentation) such that `∀ x ∈ helmholtzDomain, |R.evalEuclidScalar x - f x| < ε`. -/
theorem exists_reluResNet_uniform_approx_helmholtzDomain
    {f : TauCeti.CoordinateSpace 2 → ℝ} (hf : ContinuousOn f helmholtzDomain)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (dHid : ℕ) (R : ReluResNet 2 dHid 1),
      ∀ x ∈ helmholtzDomain, |R.evalEuclidScalar x - f x| < ε := by
  obtain ⟨Φ, hin, hout, hlen, happrox⟩ :=
    NeuralNetwork.exists_ann_relu_approx_compact_euclid_scalar isCompact_helmholtzDomain_fem hf hε
  obtain ⟨w, L₁, L₂, heval⟩ := exists_twoLayer_of_length_two Φ hin hout hlen
  refine ⟨2 + w, ReluResNet.ofTwoLayerANN le_rfl L₁ L₂, fun x hx ↦ ?_⟩
  have h_eq : (ReluResNet.ofTwoLayerANN le_rfl L₁ L₂).evalEuclidScalar x =
      Φ.realizeEuclidScalar NeuralNetwork.relu hin hout x := by
    rw [ReluResNet.evalEuclidScalar_def, ReluResNet.eval_ofTwoLayerANN, ← heval x.ofLp]
    rfl
  rw [h_eq]
  exact happrox x hx

/-- **Pure `PaperHelmholtzResNet` (`ReluResNet 2 256 1`) exact sensor interpolation**: for any
`k ≤ 84` (in particular `k = 25` sensors in Section 4.2 of `MAIN.tex`), any injective sensor
placement `obsX : Fin k → TauCeti.CoordinateSpace 2`, and any target values `obsU : Fin k → ℝ`,
there exists a pure `R : PaperHelmholtzResNet` (with no sinusoidal skip augmentation) interpolating
all observations exactly: `∀ i : Fin k, R.evalEuclidScalar (obsX i) = obsU i`. -/
theorem exists_paperHelmholtzResNet_sensor_interp {k : ℕ} (hk : k ≤ 84)
    (obsX : Fin k → TauCeti.CoordinateSpace 2) (hinj : Function.Injective obsX)
    (obsU : Fin k → ℝ) :
    ∃ R : PaperHelmholtzResNet, ∀ i : Fin k, R.evalEuclidScalar (obsX i) = obsU i := by
  let obsY : Fin k → EuclideanSpace ℝ (Fin 1) := fun i ↦ WithLp.toLp 2 ![obsU i]
  obtain ⟨Φ, hin, hout, hlen, hdim1, _, _, hinterp⟩ :=
    NeuralNetwork.ANN.exists_depthTwo_relu_interpolation_euclid obsX hinj obsY
  rcases Φ with ⟨m, n, chain⟩
  dsimp only at hin hout hlen hdim1
  subst hin hout
  cases chain with
  | single _ => simp [NeuralNetwork.ANN.length, NeuralNetwork.ANNChain.length] at hlen
  | cons L₁ tail =>
    cases tail with
    | single L₂ =>
      simp only [NeuralNetwork.ANN.dimAt, NeuralNetwork.ANNChain.dimAt_cons_succ,
        NeuralNetwork.ANNChain.dimAt_zero] at hdim1
      have hw : _ ≤ 254 :=
        hdim1.symm ▸ (Nat.mul_le_mul_left 3 hk).trans (by decide : 3 * 84 ≤ 254)
      refine ⟨ReluResNet.ofTwoLayerANN hw L₁ L₂, fun i ↦ ?_⟩
      have h_i := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (hinterp i)
      have h_lhs : (ReluResNet.ofTwoLayerANN hw L₁ L₂).evalEuclidScalar (obsX i) =
          (L₂.eval (NeuralNetwork.multidimAct NeuralNetwork.relu (L₁.eval (obsX i).ofLp))) 0 := by
        rw [ReluResNet.evalEuclidScalar_def, ReluResNet.eval_ofTwoLayerANN]
      rw [h_lhs]
      simpa [obsY, NeuralNetwork.ANN.realizeEuclidVec, NeuralNetwork.ANN.realizeAt,
        NeuralNetwork.ANN.realize, NeuralNetwork.ANNChain.realize] using h_i
    | cons _ tail' =>
      have hpos := tail'.length_pos
      simp [NeuralNetwork.ANN.length, NeuralNetwork.ANNChain.length] at hlen
      omega

end PureResNetExpressivity

/-! ### 3. Coupled `Q₁` FEM HYCO Losses, Potential Game, and Pure `ReluResNet` Consensus -/

section Q1FEMCouplingAndPureResNetConsensus

/-- **General Consensus Zero-Loss, Global Minimality, and Nash Equilibrium Theorem for Helmholtz
HYCO**: for any physical predictor family `uPhy : P → TauCeti.CoordinateSpace 2 → ℝ`, any
synthetic predictor family `uSyn : S → TauCeti.CoordinateSpace 2 → ℝ`, nonnegative weights
`0 ≤ α`, `0 ≤ β`, sensor locations `obsX` in `helmholtzDomain` observing a target field
`uTarget`, and parameters `(ΛStar, ΘStar)` matching `uTarget` on `helmholtzDomain`,
`(ΛStar, ΘStar)` achieves zero physical, synthetic, interaction, and total loss, globally
minimizes `totalLoss`, and forms a HYCO cost-minimization Nash equilibrium. -/
theorem helmholtz_general_consensus_nash_and_minOn.{u} {P S : Type u} {ι : Type*} [Fintype ι]
    {uPhy : P → TauCeti.CoordinateSpace 2 → ℝ} {uSyn : S → TauCeti.CoordinateSpace 2 → ℝ}
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (uTarget : TauCeti.CoordinateSpace 2 → ℝ)
    (obsX : ι → TauCeti.CoordinateSpace 2) (hobs : ∀ i : ι, obsX i ∈ helmholtzDomain)
    {ΛStar : P} {ΘStar : S}
    (hΛ : Set.EqOn (uPhy ΛStar) uTarget helmholtzDomain)
    (hΘ : Set.EqOn (uSyn ΘStar) uTarget helmholtzDomain) :
    let obsU : ι → ℝ := fun i ↦ uTarget (obsX i)
    let ℓ : ℝ → ℝ → ℝ := fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2
    phyLossMSE uPhy obsX obsU (fun _ ↦ 0) ΛStar = 0 ∧
      synLossMSE uSyn obsX obsU (fun _ ↦ 0) ΘStar = 0 ∧
      intLoss volume helmholtzDomain uPhy uSyn ΘStar ΛStar = 0 ∧
      totalLoss α β volume helmholtzDomain uPhy uSyn obsX obsU ℓ
        (fun _ ↦ 0) (fun _ ↦ 0) (ΛStar, ΘStar) = 0 ∧
      IsMinOn (totalLoss α β volume helmholtzDomain uPhy uSyn obsX obsU ℓ
        (fun _ ↦ 0) (fun _ ↦ 0)) Set.univ (ΛStar, ΘStar) ∧
      GameTheory.IsCostNashEquilibriumOn (fun _ ↦ Set.univ)
        (hycoPlayerCost α β volume helmholtzDomain uPhy uSyn obsX obsU ℓ
          (fun _ ↦ 0) (fun _ ↦ 0))
        ((hycoEquivProd P S).symm (ΛStar, ΘStar)) := by
  intro obsU ℓ
  have hphy0 : phyLossMSE uPhy obsX obsU (fun _ ↦ 0) ΛStar = 0 := by
    rw [phyLossMSE_apply]
    have hsum : ∑ i : ι, ‖uPhy ΛStar (obsX i) - obsU i‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [obsU, hΛ (hobs i)]
    rw [hsum, zero_div, add_zero]
  have hsyn0 : synLossMSE uSyn obsX obsU (fun _ ↦ 0) ΘStar = 0 := by
    rw [synLossMSE_apply]
    have hsum : ∑ i : ι, ‖uSyn ΘStar (obsX i) - obsU i‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [obsU, hΘ (hobs i)]
    rw [hsum, zero_div, add_zero]
  have hint0 : intLoss volume helmholtzDomain uPhy uSyn ΘStar ΛStar = 0 := by
    rw [intLoss_apply]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hΘ hx, hΛ hx]
  have htot0 : totalLoss α β volume helmholtzDomain uPhy uSyn obsX obsU ℓ
      (fun _ ↦ 0) (fun _ ↦ 0) (ΛStar, ΘStar) = 0 := by
    rw [totalLoss_def, ← synLossMSE_def, ← phyLossMSE_def, hsyn0, hphy0, hint0]; ring
  have hmin : IsMinOn (totalLoss α β volume helmholtzDomain uPhy uSyn obsX obsU ℓ
      (fun _ ↦ 0) (fun _ ↦ 0)) Set.univ (ΛStar, ΘStar) := fun _ _ ↦ by
    rw [htot0]
    exact totalLoss_nonneg hα hβ volume helmholtzDomain uPhy uSyn obsX obsU
      (fun _ _ ↦ sq_nonneg _) le_rfl le_rfl
  exact ⟨hphy0, hsyn0, hint0, htot0, hmin, isCostNashEquilibrium_hyco_of_isMinOn hmin⟩

section Q1FEMLosses

variable {ι : Type*} [Fintype ι]

/-- Physical-model empirical MSE loss for the `m × m` bilinear `Q₁` finite element solver
`helmholtzQ1FEMPhy m` with zero regularization. -/
noncomputable def helmholtzQ1PhyLossMSE (m : ℕ) (obsX : ι → TauCeti.CoordinateSpace 2)
    (obsU : ι → ℝ) (Λ : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  phyLossMSE (helmholtzQ1FEMPhy m) obsX obsU (fun _ ↦ 0) Λ

lemma helmholtzQ1PhyLossMSE_def (m : ℕ) (obsX : ι → TauCeti.CoordinateSpace 2)
    (obsU : ι → ℝ) (Λ : EuclideanSpace ℝ (Fin 6)) :
    helmholtzQ1PhyLossMSE m obsX obsU Λ =
      phyLossMSE (helmholtzQ1FEMPhy m) obsX obsU (fun _ ↦ 0) Λ := by rfl

/-- Domain interaction loss `intLoss` on `helmholtzDomain` coupling the `m × m` `Q₁` FEM physical
solver `helmholtzQ1FEMPhy m` and `ReluResNet.evalEuclidScalar`. -/
noncomputable def helmholtzQ1IntLoss (m : ℕ) (R : ReluResNet 2 256 1)
    (Λ : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  intLoss volume helmholtzDomain (helmholtzQ1FEMPhy m) ReluResNet.evalEuclidScalar R Λ

lemma helmholtzQ1IntLoss_def (m : ℕ) (R : ReluResNet 2 256 1)
    (Λ : EuclideanSpace ℝ (Fin 6)) :
    helmholtzQ1IntLoss m R Λ =
      intLoss volume helmholtzDomain (helmholtzQ1FEMPhy m) ReluResNet.evalEuclidScalar R Λ := by rfl

/-- Joint HYCO objective `totalLoss` on `helmholtzDomain` coupling the `m × m` `Q₁` FEM physical
solver `helmholtzQ1FEMPhy m` and `PaperHelmholtzResNet`. -/
noncomputable def helmholtzQ1TotalLoss (m : ℕ) (α β : ℝ)
    (obsX : ι → TauCeti.CoordinateSpace 2) (obsU : ι → ℝ)
    (p : EuclideanSpace ℝ (Fin 6) × ReluResNet 2 256 1) : ℝ :=
  totalLoss α β volume helmholtzDomain (helmholtzQ1FEMPhy m) ReluResNet.evalEuclidScalar
    obsX obsU (fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2) (fun _ ↦ 0) (fun _ ↦ 0) p

lemma helmholtzQ1TotalLoss_def (m : ℕ) (α β : ℝ)
    (obsX : ι → TauCeti.CoordinateSpace 2) (obsU : ι → ℝ)
    (p : EuclideanSpace ℝ (Fin 6) × ReluResNet 2 256 1) :
    helmholtzQ1TotalLoss m α β obsX obsU p =
      totalLoss α β volume helmholtzDomain (helmholtzQ1FEMPhy m) ReluResNet.evalEuclidScalar
        obsX obsU (fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2) (fun _ ↦ 0) (fun _ ↦ 0) p := by rfl

/-- Two-player HYCO cost profile coupling `helmholtzQ1FEMPhy m` and `PaperHelmholtzResNet`. -/
noncomputable def helmholtzQ1PlayerCost (m : ℕ) (α β : ℝ)
    (obsX : ι → TauCeti.CoordinateSpace 2) (obsU : ι → ℝ)
    (i : Fin 2) (x : ∀ j, HycoPlayers (EuclideanSpace ℝ (Fin 6)) (ReluResNet 2 256 1) j) : ℝ :=
  hycoPlayerCost α β volume helmholtzDomain (helmholtzQ1FEMPhy m) ReluResNet.evalEuclidScalar
    obsX obsU (fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2) (fun _ ↦ 0) (fun _ ↦ 0) i x

lemma helmholtzQ1PlayerCost_def (m : ℕ) (α β : ℝ)
    (obsX : ι → TauCeti.CoordinateSpace 2) (obsU : ι → ℝ)
    (i : Fin 2) (x : ∀ j, HycoPlayers (EuclideanSpace ℝ (Fin 6)) (ReluResNet 2 256 1) j) :
    helmholtzQ1PlayerCost m α β obsX obsU i x =
      hycoPlayerCost α β volume helmholtzDomain (helmholtzQ1FEMPhy m) ReluResNet.evalEuclidScalar
        obsX obsU (fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2) (fun _ ↦ 0) (fun _ ↦ 0) i x := by rfl

/-- Joint `ContinuousOn`, `IntegrableOn`, and `L²(ProbabilityTheory.cond volume helmholtzDomain)`
membership for every parameter-network pair `(Λ, R)` under the `m × m` `Q₁` FEM solver. -/
theorem continuousOn_and_integrableOn_helmholtzQ1 (m : ℕ) (Λ : EuclideanSpace ℝ (Fin 6))
    (R : PaperHelmholtzResNet) :
    ContinuousOn (helmholtzQ1FEMPhy m Λ) helmholtzDomain ∧
      ContinuousOn R.evalEuclidScalar helmholtzDomain ∧
      IntegrableOn (fun x ↦ ‖R.evalEuclidScalar x - helmholtzQ1FEMPhy m Λ x‖ ^ 2)
        helmholtzDomain volume ∧
      MemLp (fun x ↦ ‖R.evalEuclidScalar x - helmholtzQ1FEMPhy m Λ x‖ ^ 2) 2
        (ProbabilityTheory.cond volume helmholtzDomain) := by
  have hcompact : IsCompact helmholtzDomain := isCompact_helmholtzDomain_fem
  have hcontP : Continuous (helmholtzQ1FEMPhy m Λ) := continuous_helmholtzQ1FEMPhy m Λ
  have hcontR : Continuous R.evalEuclidScalar := R.continuous_evalEuclidScalar
  have hcontSq : Continuous (fun x ↦ ‖R.evalEuclidScalar x - helmholtzQ1FEMPhy m Λ x‖ ^ 2) :=
    ((hcontR.sub hcontP).norm).pow 2
  have hint : IntegrableOn (fun x ↦ ‖R.evalEuclidScalar x - helmholtzQ1FEMPhy m Λ x‖ ^ 2)
      helmholtzDomain volume := hcontSq.continuousOn.integrableOn_compact hcompact
  have hvol₀ : 0 < volume helmholtzDomain := by
    have hreal : 0 < volume.real helmholtzDomain := by
      rw [volume_real_helmholtzDomain]; positivity [Real.pi_pos]
    rw [Measure.real, ENNReal.toReal_pos_iff] at hreal
    exact hreal.1
  refine ⟨hcontP.continuousOn, hcontR.continuousOn, hint, ?_⟩
  have hcond_eq : ProbabilityTheory.cond volume helmholtzDomain =
      (volume helmholtzDomain)⁻¹ • volume.restrict helmholtzDomain := by rfl
  have hLp_rest : MemLp (fun x ↦ ‖R.evalEuclidScalar x - helmholtzQ1FEMPhy m Λ x‖ ^ 2) 2
      (volume.restrict helmholtzDomain) :=
    (memLp_two_iff_integrable_sq hcontSq.aestronglyMeasurable).mpr
      ((hcontSq.pow 2).continuousOn.integrableOn_compact hcompact)
  rw [hcond_eq]
  exact hLp_rest.smul_measure (ENNReal.inv_ne_top.mpr hvol₀.ne')

/-- Exact potential-game theorem for the `m × m` `Q₁` FEM Helmholtz HYCO cost profile. -/
theorem isExactPotential_neg_helmholtzQ1PlayerCost (m : ℕ) (α β : ℝ)
    (obsX : ι → TauCeti.CoordinateSpace 2) (obsU : ι → ℝ) :
    GameTheory.IsExactPotential
      (fun i x ↦ -helmholtzQ1PlayerCost m α β obsX obsU i x)
      (fun x ↦ -helmholtzQ1TotalLoss m α β obsX obsU
        (hycoEquivProd (EuclideanSpace ℝ (Fin 6)) (ReluResNet 2 256 1) x)) :=
  isExactPotential_neg_hycoPlayerCost α β _ _ _ _ obsX obsU _ _ _

/-- Unilateral minimization characterization of `Q₁` FEM Helmholtz HYCO Nash equilibria. -/
theorem isCostNashEquilibrium_helmholtzQ1_iff (m : ℕ) (α β : ℝ)
    (obsX : ι → TauCeti.CoordinateSpace 2) (obsU : ι → ℝ)
    (ΛStar : EuclideanSpace ℝ (Fin 6)) (RStar : ReluResNet 2 256 1) :
    GameTheory.IsCostNashEquilibriumOn (fun _ ↦ Set.univ)
        (helmholtzQ1PlayerCost m α β obsX obsU)
        ((hycoEquivProd (EuclideanSpace ℝ (Fin 6)) (ReluResNet 2 256 1)).symm (ΛStar, RStar)) ↔
      IsMinOn (fun Λ ↦ helmholtzQ1TotalLoss m α β obsX obsU (Λ, RStar)) Set.univ ΛStar ∧
        IsMinOn (fun R ↦ helmholtzQ1TotalLoss m α β obsX obsU (ΛStar, R)) Set.univ RStar :=
  isCostNashEquilibrium_hyco_iff α β _ _ _ _ obsX obsU _ _ _ ΛStar RStar

end Q1FEMLosses

/-- **Exact `Q₂` Sensor-Fitting Witness for Pure `PaperHelmholtzResNet` (`ReluResNet 2 256 1`)**:
for any `k ≤ 84` (in particular `k = 25` sensors as in Section 4.2) and any injective sensor
configuration `obsX : Fin k → TauCeti.CoordinateSpace 2` in `helmholtzQ2`, there exists a pure
`R : PaperHelmholtzResNet` (with no sinusoidal skip augmentation) achieving exact zero synthetic
data-mismatch loss `synLossMSE ReluResNet.evalEuclidScalar obsX obsU (fun _ ↦ 0) R = 0`. -/
theorem exists_paperHelmholtzResNet_q2_sensor_fit {k : ℕ} (hk : k ≤ 84)
    (obsX : Fin k → TauCeti.CoordinateSpace 2) (hinj : Function.Injective obsX)
    (_hQ2 : ∀ i : Fin k, obsX i ∈ helmholtzQ2) :
    let obsU : Fin k → ℝ := fun i ↦ helmholtzRefU (obsX i)
    ∃ R : PaperHelmholtzResNet,
      (∀ i : Fin k, R.evalEuclidScalar (obsX i) = obsU i) ∧
      synLossMSE ReluResNet.evalEuclidScalar obsX obsU (fun _ ↦ 0) R = 0 := by
  intro obsU
  obtain ⟨R, hR⟩ := exists_paperHelmholtzResNet_sensor_interp hk obsX hinj obsU
  refine ⟨R, hR, ?_⟩
  rw [synLossMSE_apply]
  have hsum : ∑ i : Fin k, ‖R.evalEuclidScalar (obsX i) - obsU i‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [hR i]
  rw [hsum, zero_div, add_zero]

/-- **Pure `ReluResNet` `ε`-Consensus with the `m × m` `Q₁` FEM Physical Solver**:
for every mesh resolution `m : ℕ`, every parameter vector `Λ : EuclideanSpace ℝ (Fin 6)`,
nonnegative weights `0 ≤ α`, `0 ≤ β`, finite sensor grid `obsX` in `helmholtzDomain` observing
`u_{h, Λ}`, and tolerance `ε > 0`, there exist a hidden width `dHid` and a pure
`R : ReluResNet 2 dHid 1` (with no sinusoidal skip augmentation) such that
`intLoss < ε` and `totalLoss < ε`. -/
theorem exists_reluResNet_eps_consensus_helmholtzQ1FEM (m : ℕ)
    (Λ : EuclideanSpace ℝ (Fin 6)) {ι : Type*} [Fintype ι]
    {α β : ℝ} (hα : 0 ≤ α) (_hβ : 0 ≤ β)
    (obsX : ι → TauCeti.CoordinateSpace 2) (hobs : ∀ i : ι, obsX i ∈ helmholtzDomain)
    {ε : ℝ} (hε : 0 < ε) :
    let obsU : ι → ℝ := fun i ↦ helmholtzQ1FEMPhy m Λ (obsX i)
    let ℓ : ℝ → ℝ → ℝ := fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2
    ∃ (dHid : ℕ) (R : ReluResNet 2 dHid 1),
      intLoss volume helmholtzDomain (helmholtzQ1FEMPhy m) ReluResNet.evalEuclidScalar R Λ < ε ∧
      totalLoss α β volume helmholtzDomain (helmholtzQ1FEMPhy m) ReluResNet.evalEuclidScalar
        obsX obsU ℓ (fun _ ↦ 0) (fun _ ↦ 0) (Λ, R) < ε := by
  intro obsU ℓ
  set C : ℝ := α + 4 * Real.pi ^ 2
  have hC : 0 < C := by positivity [Real.pi_pos]
  set δ : ℝ := Real.sqrt (ε / (2 * C))
  have hδ : 0 < δ := Real.sqrt_pos.mpr (div_pos hε (by positivity))
  obtain ⟨dHid, R, hR⟩ := exists_reluResNet_uniform_approx_helmholtzDomain
    (continuous_helmholtzQ1FEMPhy m Λ).continuousOn hδ
  have hsq : ∀ x ∈ helmholtzDomain,
      ‖R.evalEuclidScalar x - helmholtzQ1FEMPhy m Λ x‖ ^ 2 ≤ δ ^ 2 := fun x hx ↦ by
    rw [Real.norm_eq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) hδ.le).mpr (hR x hx).le
  have hint_le : intLoss volume helmholtzDomain (helmholtzQ1FEMPhy m)
      ReluResNet.evalEuclidScalar R Λ ≤ 4 * Real.pi ^ 2 * δ ^ 2 := by
    rw [intLoss_apply]
    have hcompact : IsCompact helmholtzDomain := isCompact_helmholtzDomain_fem
    have hint_f : IntegrableOn (fun x ↦ ‖R.evalEuclidScalar x - helmholtzQ1FEMPhy m Λ x‖ ^ 2)
        helmholtzDomain volume :=
      (((R.continuous_evalEuclidScalar.sub
        (continuous_helmholtzQ1FEMPhy m Λ)).norm).pow 2).continuousOn.integrableOn_compact
        hcompact
    have hconst : IntegrableOn (fun _ : TauCeti.CoordinateSpace 2 ↦ δ ^ 2)
        helmholtzDomain volume :=
      continuous_const.continuousOn.integrableOn_compact hcompact
    have hmono : ∫ x in helmholtzDomain, ‖R.evalEuclidScalar x - helmholtzQ1FEMPhy m Λ x‖ ^ 2 ≤
        ∫ _x in helmholtzDomain, δ ^ 2 :=
      setIntegral_mono_on hint_f hconst hcompact.isClosed.measurableSet hsq
    refine hmono.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, volume_real_helmholtzDomain]
  have hphy0 : phyLossMSE (helmholtzQ1FEMPhy m) obsX obsU (fun _ ↦ 0) Λ = 0 := by
    rw [phyLossMSE_apply]
    simp [obsU]
  have hsyn_le : synLossMSE ReluResNet.evalEuclidScalar obsX obsU (fun _ ↦ 0) R ≤ δ ^ 2 := by
    rw [synLossMSE_apply, add_zero]
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with hcard | hcard
    · simp only [hcard, CharP.cast_eq_zero, div_zero, sq_nonneg]
    · have hsum : ∑ i : ι, ‖R.evalEuclidScalar (obsX i) - obsU i‖ ^ 2 ≤
          (Fintype.card ι : ℝ) * δ ^ 2 := by
        calc ∑ i : ι, ‖R.evalEuclidScalar (obsX i) - obsU i‖ ^ 2
            ≤ ∑ _i : ι, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ hsq (obsX i) (hobs i)
          _ = (Fintype.card ι : ℝ) * δ ^ 2 := by simp [nsmul_eq_mul]
      have hc_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hcard
      exact (div_le_iff₀ hc_pos).mpr (by linarith)
  have hδsq : δ ^ 2 = ε / (2 * C) := Real.sq_sqrt (div_pos hε (by positivity)).le
  have hint_lt : intLoss volume helmholtzDomain (helmholtzQ1FEMPhy m)
      ReluResNet.evalEuclidScalar R Λ < ε := by
    refine hint_le.trans_lt ?_
    rw [hδsq]
    have h4pi : 4 * Real.pi ^ 2 ≤ C := by dsimp [C]; linarith
    have hmul : 4 * Real.pi ^ 2 * (ε / (2 * C)) ≤ C * (ε / (2 * C)) :=
      mul_le_mul_of_nonneg_right h4pi (div_pos hε (by positivity)).le
    have heq : C * (ε / (2 * C)) = ε / 2 := by field_simp [hC.ne']
    linarith
  have htot_lt : totalLoss α β volume helmholtzDomain (helmholtzQ1FEMPhy m)
      ReluResNet.evalEuclidScalar obsX obsU ℓ (fun _ ↦ 0) (fun _ ↦ 0) (Λ, R) < ε := by
    rw [totalLoss_def]
    dsimp only [ℓ]
    rw [← synLossMSE_def, ← phyLossMSE_def, hphy0, mul_zero, add_zero]
    have hle : α * synLossMSE ReluResNet.evalEuclidScalar obsX obsU (fun _ ↦ 0) R +
        intLoss volume helmholtzDomain (helmholtzQ1FEMPhy m) ReluResNet.evalEuclidScalar R Λ ≤
        C * δ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hsyn_le hα
      calc α * synLossMSE ReluResNet.evalEuclidScalar obsX obsU (fun _ ↦ 0) R +
            intLoss volume helmholtzDomain (helmholtzQ1FEMPhy m) ReluResNet.evalEuclidScalar R Λ
          ≤ α * δ ^ 2 + 4 * Real.pi ^ 2 * δ ^ 2 := add_le_add h1 hint_le
        _ = C * δ ^ 2 := by dsimp [C]; ring
    refine hle.trans_lt ?_
    rw [hδsq]
    have heq : C * (ε / (2 * C)) = ε / 2 := by field_simp [hC.ne']
    linarith
  exact ⟨dHid, R, hint_lt, htot_lt⟩

end Q1FEMCouplingAndPureResNetConsensus

end Papers.arxiv_2602_23859

