module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Bosca, Robert Ghrist, "Neural
   Networks as Local-to-Global Computations", arXiv:2603.14831,
   https://arxiv.org/abs/2603.14831v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DifferentialInclusion
public import Papers.arxiv_2603_14831.Defs
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.ODE.FilippovSignum
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Joint Weight–Cochain Dynamics, Parameter Sheaf, and Non-Coercivity

Formalizes the joint training dynamics of weights and activations, the parameter sheaf `ℋ^W`, and
the non-coercivity of the unregularized discrepancy energy in `arXiv:2603.14831`:

1. Trainable parameter Hilbert space `TrainableParams`, extended-weight Frobenius isometry,
   diagonal-sparsity projection `projTrainableWeightBias` (`Π_W`), local edge gradients, and
   partial gradients of the joint discrepancy energy `jointTrainingEnergy`.
2. Parameter sheaf `paramSheaf` (`ℋ^W`) with evaluation restriction maps, global-section
   characterization, and identification of the projected parameter-sheaf Laplacian with `Π_W`
   updates.
3. Non-coercivity of unregularized `jointTrainingEnergy`: existence of arbitrarily large-norm
   states `(ω, P)` with `jointTrainingEnergy xIn yTarget σ ω P = 0`.

## Source correspondence

- `main.tex` (`arXiv:2603.14831`):
  - `\label{sssec:evolving-maps}`,
    `\label{eq:joint-dynamics}`: `WeightBiasLayer`, `TrainableParams`, `projTrainableWeightBias`,
    `jointTrainingEnergy`, `hasGradientAt_edgeDiscrepancy_matrix`, `hasGradientAt_weightEdge_wb`,
    `hasGradientAt_jointTrainingEnergy_omega`, `hasGradientAt_jointTrainingEnergy_params`.
  - `\label{ap:structure-sheaf}`, `\label{eq:structure-diffusion}`: `ParamVertexStalk`,
    `paramSheaf`, `mem_globalSections_paramSheaf_iff`,
    `projParamTrainable_laplacian_networkToParamCochain`.
  - `\label{sssec:regularization}`, `\label{subsec:timescale}` (non-coercivity of `Ψ`):
    `exists_large_norm_jointTrainingEnergy_eq_zero`.

## Formalization Notes

None.
-/

public section

open CellularSheaf Filter Function intervalIntegral MeasureTheory Metric Set
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Topology

namespace Papers.arxiv_2603_14831

/-! ## 1. Parameter Space, Extended-Weight Projection `Π_W`, and Joint Energy -/

section ParameterSpaceAndProjection

/-- Trainable weight-bias pair `(W^{(ℓ+1)}, b^{(ℓ+1)})` for layer `ℓ` equipped with the
Euclidean product of the Frobenius and Euclidean norms. -/
abbrev WeightBiasLayer {k : ℕ} (widths : Fin (k + 2) → ℕ) (ℓ : Fin (k + 1)) : Type :=
  WithLp 2 (Matrix (Fin (widths ℓ.succ)) (Fin (widths ℓ.castSucc)) ℝ ×
    EuclideanSpace ℝ (Fin (widths ℓ.succ)))

/-- Hilbert space of all trainable network parameters `(W, b)` across `k + 1` layers. -/
abbrev TrainableParams {k : ℕ} (widths : Fin (k + 2) → ℕ) : Type :=
  PiLp 2 (WeightBiasLayer widths)

/-- Convert `TrainableParams` into a `ReLUNetwork`. -/
@[expose] noncomputable def TrainableParams.toReLUNetwork {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (P : TrainableParams widths) : ReLUNetwork k where
  widths := widths
  weights ℓ := (P ℓ).ofLp.1
  biases ℓ := (P ℓ).ofLp.2

/-- Extract `TrainableParams` from a `ReLUNetwork`. -/
noncomputable def ReLUNetwork.toTrainableParams {k : ℕ} (N : ReLUNetwork k) :
    TrainableParams N.widths :=
  WithLp.toLp 2 fun ℓ ↦ WithLp.toLp 2 (N.weights ℓ, N.biases ℓ)

@[simp] theorem toReLUNetwork_widths {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (P : TrainableParams widths) : P.toReLUNetwork.widths = widths := by rfl

@[simp] theorem toReLUNetwork_weights {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (P : TrainableParams widths) (ℓ : Fin (k + 1)) :
    P.toReLUNetwork.weights ℓ = (P ℓ).ofLp.1 := by rfl

@[simp] theorem toReLUNetwork_biases {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (P : TrainableParams widths) (ℓ : Fin (k + 1)) :
    P.toReLUNetwork.biases ℓ = (P ℓ).ofLp.2 := by rfl

@[simp] theorem toTrainableParams_apply {k : ℕ} (N : ReLUNetwork k) (ℓ : Fin (k + 1)) :
    N.toTrainableParams ℓ = WithLp.toLp 2 (N.weights ℓ, N.biases ℓ) := by rfl

@[simp] theorem toReLUNetwork_toTrainableParams {k : ℕ} (N : ReLUNetwork k) :
    N.toTrainableParams.toReLUNetwork = N := by
  ext <;> rfl

@[simp] theorem toTrainableParams_toReLUNetwork {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (P : TrainableParams widths) : P.toReLUNetwork.toTrainableParams = P := by
  ext ℓ : 1; rfl

/-- Rank-one outer product matrix `u vᵀ` with entries `u_i v_j`. -/
noncomputable def outerProd {ι κ : Type*} (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ u.ofLp i * v.ofLp j

theorem outerProd_def {ι κ : Type*} (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    outerProd u v = Matrix.of fun i j ↦ u.ofLp i * v.ofLp j := by rfl

@[simp, grind =] theorem outerProd_apply {ι κ : Type*} (u : EuclideanSpace ℝ ι)
    (v : EuclideanSpace ℝ κ) (i : ι) (j : κ) :
    outerProd u v i j = u.ofLp i * v.ofLp j := by rfl

private lemma matrix_frobenius_norm_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (H : Matrix ι κ ℝ) : ‖H‖ ^ 2 = ∑ i : ι, ∑ j : κ, H i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (H i j)).symm

private lemma norm_sq_toEuclideanLinear_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (H : Matrix ι κ ℝ) (a : EuclideanSpace ℝ κ) :
    ‖toEuclideanLinear H a‖ ^ 2 ≤ ‖a‖ ^ 2 * ‖H‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, matrix_frobenius_norm_sq, EuclideanSpace.norm_sq_eq,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, toEuclideanLinear_apply, Matrix.mulVec, dotProduct, mul_comm]
  simpa [Real.norm_eq_abs] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ H i j) (fun j ↦ a.ofLp j)

private lemma isLittleO_of_norm_le_const_mul_norm_sq {E : Type*} [SeminormedAddCommGroup E]
    {f : E → ℝ} {C : ℝ} (hC : 0 < C) (hf : ∀ H : E, ‖f H‖ ≤ C * ‖H‖ ^ 2) :
    f =o[𝓝 (0 : E)] (fun H ↦ H) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have h1 : ∀ᶠ H : E in 𝓝 0, ‖H‖ < c / C :=
    (continuous_norm (E := E)).continuousAt.eventually_lt
      continuousAt_const (by simpa using div_pos hc hC)
  filter_upwards [h1] with H hH
  calc ‖f H‖ ≤ C * ‖H‖ ^ 2 := hf H
    _ = (C * ‖H‖) * ‖H‖ := by ring
    _ ≤ c * ‖H‖ := mul_le_mul_of_nonneg_right ((le_div_iff₀' hC).mp hH.le) (norm_nonneg H)

/-- Frobenius inner product against a rank-one outer product `outerProd u v`. -/
theorem inner_outerProd_right {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) (H : Matrix ι κ ℝ) :
    inner ℝ (outerProd u v) H = inner ℝ u (toEuclideanLinear H v) := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, toEuclideanLinear_apply, Matrix.mulVec, dotProduct,
    outerProd_apply]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Squared Frobenius norm of `outerProd u v` equals `‖u‖² * ‖v‖²`. -/
theorem norm_sq_outerProd {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    ‖outerProd u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [matrix_frobenius_norm_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [outerProd_apply, Real.norm_eq_abs, sq_abs]; ring

/-- Frobenius norm of `outerProd u v` equals `‖u‖ * ‖v‖`. -/
theorem norm_outerProd {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    ‖outerProd u v‖ = ‖u‖ * ‖v‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mp ?_
  rw [norm_sq_outerProd, mul_pow]

/-- Frobenius inner product of extended weight matrices splits into weight and bias pairings. -/
theorem inner_extWeightMatrix {m n : ℕ} (W₁ W₂ : Matrix (Fin n) (Fin m) ℝ)
    (b₁ b₂ : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (extWeightMatrix W₁ b₁) (extWeightMatrix W₂ b₂) =
      inner ℝ W₁ W₂ + inner ℝ b₁ b₂ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Fintype.sum_sum_type,
    extWeightMatrix_apply_inl, extWeightMatrix_apply_inr, Finset.sum_add_distrib]
  congr 1; rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm])
    (fun h ↦ absurd (Finset.mem_univ i) h)]
  simp only [↓reduceIte, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Squared Frobenius norm of `extWeightMatrix W b` equals `‖W‖² + ‖b‖²`. -/
theorem extWeightFrobNormSq {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) :
    ‖extWeightMatrix W b‖ ^ 2 = ‖W‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_extWeightMatrix, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- Linear isometric embedding `(W, b) ↦ (W | diag(b))` under the Frobenius norm. -/
noncomputable def extWeightFrobIsometry {m n : ℕ} :
    WithLp 2 (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (Fin n)) →ₗᵢ[ℝ]
      Matrix (Fin n) (Fin m ⊕ Fin n) ℝ where
  toLinearMap :=
    { toFun := fun wb ↦ extWeightMatrix wb.ofLp.1 wb.ofLp.2
      map_add' := fun x y ↦ by
        ext i s; rcases s with j | k
        · simp [WithLp.ofLp_add]
        · simp only [extWeightMatrix_apply_inr, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add,
            PiLp.add_apply, Matrix.add_apply]; split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext i s; rcases s with j | k
        · simp [WithLp.ofLp_smul]
        · simp only [extWeightMatrix_apply_inr, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd,
            PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Matrix.smul_apply]; split_ifs <;> simp }
  norm_map' wb := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [extWeightFrobNormSq, WithLp.prod_norm_sq_eq_of_L2]; rfl

@[simp] theorem extWeightFrobIsometry_apply {m n : ℕ}
    (wb : WithLp 2 (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (Fin n))) :
    extWeightFrobIsometry wb = extWeightMatrix wb.ofLp.1 wb.ofLp.2 := by rfl

/-- Orthogonal projection `Π_W` onto trainable `(W, b)` components enforcing diagonal bias
sparsity (`eq:weight-bias-updates`, `eq:joint-dynamics`). -/
noncomputable def projTrainableWeightBias {m n : ℕ} :
    Matrix (Fin n) (Fin m ⊕ Fin n) ℝ →L[ℝ]
      WithLp 2 (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (Fin n)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ
    (Matrix (Fin n) (Fin m) ℝ) (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap.comp
    (LinearMap.toContinuousLinearMap
      { toFun := fun M ↦
          (Matrix.of fun i j ↦ M i (Sum.inl j), WithLp.toLp 2 fun i ↦ M i (Sum.inr i))
        map_add' := fun _ _ ↦ by refine Prod.ext (by ext i j; rfl) (by ext i; rfl)
        map_smul' := fun _ _ ↦ by refine Prod.ext (by ext i j; rfl) (by ext i; rfl) })

theorem projTrainableWeightBias_def {m n : ℕ} :
    (projTrainableWeightBias (m := m) (n := n)) =
      (WithLp.prodContinuousLinearEquiv 2 ℝ
        (Matrix (Fin n) (Fin m) ℝ) (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap.comp
        (LinearMap.toContinuousLinearMap
          { toFun := fun M ↦
              (Matrix.of fun i j ↦ M i (Sum.inl j), WithLp.toLp 2 fun i ↦ M i (Sum.inr i))
            map_add' := fun _ _ ↦ by refine Prod.ext (by ext i j; rfl) (by ext i; rfl)
            map_smul' := fun _ _ ↦ by refine Prod.ext (by ext i j; rfl) (by ext i; rfl) }) := by
  rfl

@[simp] theorem projTrainableWeightBias_fst {m n : ℕ} (M : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ)
    (i : Fin n) (j : Fin m) : (projTrainableWeightBias M).ofLp.1 i j = M i (Sum.inl j) := by
  rw [projTrainableWeightBias_def]; rfl

theorem projTrainableWeightBias_snd {m n : ℕ} (M : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ)
    (i : Fin n) : (projTrainableWeightBias M).ofLp.2.ofLp i = M i (Sum.inr i) := by
  rw [projTrainableWeightBias_def]; rfl

@[simp] theorem projTrainableWeightBias_extWeightMatrix {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) :
    projTrainableWeightBias (extWeightMatrix W b) = WithLp.toLp 2 (W, b) := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext (by ext i j; exact (projTrainableWeightBias_fst _ i j).trans (by simp))
    (PiLp.ext fun i ↦ (projTrainableWeightBias_snd _ i).trans (by simp))

/-- `projTrainableWeightBias` satisfies the adjoint pairing identity against
`extWeightFrobIsometry`. -/
theorem inner_projTrainableWeightBias_eq {m n : ℕ} (M : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ)
    (wb : WithLp 2 (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (Fin n))) :
    inner ℝ (projTrainableWeightBias M) wb =
      inner ℝ M (extWeightFrobIsometry wb) := by
  rw [extWeightFrobIsometry_apply, WithLp.prod_inner_apply,
    Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
    PiLp.inner_apply]
  simp only [Fintype.sum_sum_type, extWeightMatrix_apply_inl, extWeightMatrix_apply_inr,
    RCLike.inner_apply, conj_trivial, projTrainableWeightBias_fst, projTrainableWeightBias_snd,
    Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm])
    (fun h ↦ absurd (Finset.mem_univ i) h)]; simp [mul_comm]

/-- `projTrainableWeightBias` is nonexpansive in the Frobenius norm. -/
theorem norm_projTrainableWeightBias_le {m n : ℕ} (M : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ) :
    ‖projTrainableWeightBias M‖ ≤ ‖M‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [WithLp.prod_norm_sq_eq_of_L2, ← WithLp.ofLp_fst, ← WithLp.ofLp_snd,
    matrix_frobenius_norm_sq, matrix_frobenius_norm_sq, EuclideanSpace.norm_sq_eq]
  simp only [Fintype.sum_sum_type, Real.norm_eq_abs, sq_abs, projTrainableWeightBias_fst,
    projTrainableWeightBias_snd, Finset.sum_add_distrib]
  exact add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦
    Finset.single_le_sum (fun k _ ↦ sq_nonneg (M i (Sum.inr k))) (Finset.mem_univ i))

/-- Action of `Π_W` on a rank-one outer product against an extended vector `(a, 1_n)`. -/
@[simp] theorem projTrainableWeightBias_outerProd_extVec {m n : ℕ}
    (r : EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin m)) :
    projTrainableWeightBias (outerProd r (extVec a (onesVec n))) =
      WithLp.toLp 2 (outerProd r a, r) := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext (by ext i j; exact (projTrainableWeightBias_fst _ i j).trans (by simp))
    (PiLp.ext fun i ↦ (projTrainableWeightBias_snd _ i).trans (by simp))

private lemma half_norm_sq_wb_rem_le {m n : ℕ} (a : EuclideanSpace ℝ (Fin m))
    (h : WithLp 2 (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (Fin n))) :
    (1 / 2 : ℝ) * ‖toEuclideanLinear h.ofLp.1 a + h.ofLp.2‖ ^ 2 ≤ (‖a‖ ^ 2 + 1) * ‖h‖ ^ 2 := by
  have h1 := norm_sq_toEuclideanLinear_le h.ofLp.1 a
  have htri : ‖toEuclideanLinear h.ofLp.1 a + h.ofLp.2‖ ^ 2 ≤
      2 * (‖toEuclideanLinear h.ofLp.1 a‖ ^ 2 + ‖h.ofLp.2‖ ^ 2) := by
    have h0 := norm_add_le (toEuclideanLinear h.ofLp.1 a) h.ofLp.2
    nlinarith [norm_nonneg (toEuclideanLinear h.ofLp.1 a + h.ofLp.2),
      sq_nonneg (‖toEuclideanLinear h.ofLp.1 a‖ - ‖h.ofLp.2‖)]
  have hnorm : ‖h‖ ^ 2 = ‖h.ofLp.1‖ ^ 2 + ‖h.ofLp.2‖ ^ 2 := by
    simpa only [WithLp.ofLp_fst, WithLp.ofLp_snd] using WithLp.prod_norm_sq_eq_of_L2 h
  have h2 : ‖toEuclideanLinear h.ofLp.1 a‖ ^ 2 + ‖h.ofLp.2‖ ^ 2 ≤ (‖a‖ ^ 2 + 1) * ‖h‖ ^ 2 := by
    rw [hnorm]; nlinarith [sq_nonneg ‖h.ofLp.1‖, sq_nonneg ‖h.ofLp.2‖, sq_nonneg ‖a‖]
  linarith

/-- Local edge gradient (`eq:restriction-map-evolution`): gradient of
`Fv ↦ (1 / 2) * ‖Fv x_v - z‖²` equals `(Fv x_v - z) x_vᵀ`. -/
theorem hasGradientAt_edgeDiscrepancy_matrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : EuclideanSpace ℝ κ) (z : EuclideanSpace ℝ ι) (Fv : Matrix ι κ ℝ) :
    HasGradientAt (fun M : Matrix ι κ ℝ ↦ (1 / 2 : ℝ) * ‖toEuclideanLinear M a - z‖ ^ 2)
      (outerProd (toEuclideanLinear Fv a - z) a) Fv := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  set r := toEuclideanLinear Fv a - z
  have hdiff : (fun H : Matrix ι κ ℝ ↦
      (1 / 2 : ℝ) * ‖toEuclideanLinear (Fv + H) a - z‖ ^ 2 -
        (1 / 2 : ℝ) * ‖r‖ ^ 2 - inner ℝ (outerProd r a) H) =
      fun H : Matrix ι κ ℝ ↦ (1 / 2 : ℝ) * ‖toEuclideanLinear H a‖ ^ 2 := funext fun H ↦ by
    have hadd : toEuclideanLinear (Fv + H) a - z = r + toEuclideanLinear H a := by
      ext i; simp [r, Matrix.add_mulVec, add_sub_right_comm]
    rw [hadd, norm_add_sq_real, inner_outerProd_right]; ring
  rw [hdiff]
  refine isLittleO_of_norm_le_const_mul_norm_sq (C := (1 / 2 : ℝ) * ‖a‖ ^ 2 + 1)
    (by positivity) fun H ↦ ?_
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 := norm_sq_toEuclideanLinear_le H a
  nlinarith [sq_nonneg ‖H‖]

/-- Weight-bias gradient on a single weight edge (`eq:weight-bias-updates`): gradient of
`wb ↦ (1 / 2) * ‖W̄ ā - z‖²` equals `((W̄ ā - z) aᵀ, W̄ ā - z)`. -/
theorem hasGradientAt_weightEdge_wb {m n : ℕ} (a : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n))
    (wb : WithLp 2 (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (Fin n))) :
    HasGradientAt
      (fun p : WithLp 2 (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (Fin n)) ↦
        (1 / 2 : ℝ) * ‖extWeightLinear p.ofLp.1 p.ofLp.2 (extVec a (onesVec n)) - z‖ ^ 2)
      (WithLp.toLp 2
        (outerProd (extWeightLinear wb.ofLp.1 wb.ofLp.2 (extVec a (onesVec n)) - z) a,
          extWeightLinear wb.ofLp.1 wb.ofLp.2 (extVec a (onesVec n)) - z))
      wb := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  set r := extWeightLinear wb.ofLp.1 wb.ofLp.2 (extVec a (onesVec n)) - z
  let grad : WithLp 2 (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (Fin n)) :=
    WithLp.toLp 2 (outerProd r a, r)
  have hdiff : (fun h : WithLp 2 (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      (1 / 2 : ℝ) * ‖extWeightLinear (wb + h).ofLp.1 (wb + h).ofLp.2
          (extVec a (onesVec n)) - z‖ ^ 2 - (1 / 2 : ℝ) * ‖r‖ ^ 2 - inner ℝ grad h) =
      fun h ↦ (1 / 2 : ℝ) * ‖toEuclideanLinear h.ofLp.1 a + h.ofLp.2‖ ^ 2 := funext fun h ↦ by
    have hadd : extWeightLinear (wb + h).ofLp.1 (wb + h).ofLp.2 (extVec a (onesVec n)) - z =
        r + (toEuclideanLinear h.ofLp.1 a + h.ofLp.2) := by
      ext i
      simp only [extWeightLinear_extVec_ones, PiLp.sub_apply, PiLp.add_apply, WithLp.ofLp_add,
        Prod.fst_add, Prod.snd_add, Matrix.add_mulVec, toEuclideanLinear_apply, Pi.add_apply, r]
      abel
    have hin : inner ℝ r (toEuclideanLinear h.ofLp.1 a + h.ofLp.2) = inner ℝ grad h := by
      rw [inner_add_right, WithLp.prod_inner_apply, inner_outerProd_right]
    rw [hadd, norm_add_sq_real, hin]; ring
  rw [hdiff]
  refine isLittleO_of_norm_le_const_mul_norm_sq (C := ‖a‖ ^ 2 + 1) (by positivity) fun h ↦ ?_
  rw [Real.norm_of_nonneg (by positivity)]
  exact half_norm_sq_wb_rem_le a h


/-- Joint discrepancy energy `Ψ(ω, P) = (1 / 2) * ‖δ(P) ω̄‖²` (`sssec:joint-dynamics`). -/
noncomputable def jointTrainingEnergy {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) (ω : ReducedFreeCoords widths) (P : TrainableParams widths) : ℝ :=
  (1 / 2 : ℝ) *
    (neuralSheaf P.toReLUNetwork σ LinearMap.id).discord (reducedEmbedState widths xIn yTarget ω)

theorem jointTrainingEnergy_def {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) (ω : ReducedFreeCoords widths) (P : TrainableParams widths) :
    jointTrainingEnergy xIn yTarget σ ω P =
      (1 / 2 : ℝ) * (neuralSheaf P.toReLUNetwork σ LinearMap.id).discord
        (reducedEmbedState widths xIn yTarget ω) := by rfl

theorem jointTrainingEnergy_nonneg {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) (ω : ReducedFreeCoords widths) (P : TrainableParams widths) :
    0 ≤ jointTrainingEnergy xIn yTarget σ ω P :=
  mul_nonneg (by norm_num) (Sheaf.discord_nonneg _ _)

private noncomputable def layerOuterProd {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (x : ZeroCochain (vertexStalk widths)) (δx : OneCochain (edgeStalk widths))
    (ℓ : Fin (k + 1)) : WeightBiasLayer widths ℓ :=
  Fin.cases (motive := fun ℓ : Fin (k + 1) ↦ WeightBiasLayer widths ℓ)
    (projTrainableWeightBias (outerProd (-δx (.ew 0)) (x .vx)))
    (fun j ↦ projTrainableWeightBias (outerProd (-δx (.ew j.succ)) (x (.va j))))
    ℓ

/-- Trainable-parameter projection `Π_W (-(δx) xᵀ)` extracting weight-bias gradients from a
`0`-cochain `x` and `1`-cochain `δx` (`eq:joint-dynamics` second line). -/
noncomputable def trainableDeltaGrad {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (x : ZeroCochain (vertexStalk widths)) (δx : OneCochain (edgeStalk widths)) :
    TrainableParams widths :=
  WithLp.toLp 2 (layerOuterProd x δx)

@[simp] theorem trainableDeltaGrad_zero {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (x : ZeroCochain (vertexStalk widths)) (δx : OneCochain (edgeStalk widths)) :
    trainableDeltaGrad x δx 0 =
      projTrainableWeightBias (outerProd (-δx (.ew 0)) (x .vx)) := by rfl

@[simp] theorem trainableDeltaGrad_succ {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (x : ZeroCochain (vertexStalk widths)) (δx : OneCochain (edgeStalk widths)) (j : Fin k) :
    trainableDeltaGrad x δx j.succ =
      projTrainableWeightBias (outerProd (-δx (.ew j.succ)) (x (.va j))) := by rfl

private lemma neuralGraph_src_ew_injective (k : ℕ) :
    Function.Injective (fun ℓ : Fin (k + 1) ↦ (neuralGraph k).src (.ew ℓ)) := by
  intro ℓ₁ ℓ₂ h
  induction ℓ₁ using Fin.cases with
  | zero =>
      induction ℓ₂ using Fin.cases with
      | zero => rfl
      | succ j₂ => simp at h
  | succ j₁ =>
      induction ℓ₂ using Fin.cases with
      | zero => simp at h
      | succ j₂ =>
          simp only [neuralGraph_src_ew_succ, NeuralVertex.va.injEq] at h
          exact congrArg Fin.succ h

/-- Norm bound `‖Π_W (-(δx) xᵀ)‖ ≤ ‖δx‖ * ‖x‖` used in the stagnation estimate. -/
theorem norm_trainableDeltaGrad_le {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (x : ZeroCochain (vertexStalk widths)) (δx : OneCochain (edgeStalk widths)) :
    ‖trainableDeltaGrad x δx‖ ≤ ‖δx‖ * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [PiLp.norm_sq_eq_of_L2, mul_pow]
  have hterm : ∀ ℓ : Fin (k + 1),
      ‖trainableDeltaGrad x δx ℓ‖ ^ 2 ≤
        ‖δx (.ew ℓ)‖ ^ 2 * ‖x ((neuralGraph k).src (.ew ℓ))‖ ^ 2 := fun ℓ ↦ by
    induction ℓ using Fin.cases with
    | zero =>
        rw [trainableDeltaGrad_zero, neuralGraph_src_ew_zero]
        calc ‖projTrainableWeightBias (outerProd (-δx (.ew 0)) (x .vx))‖ ^ 2
            ≤ ‖outerProd (-δx (.ew 0)) (x .vx)‖ ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_projTrainableWeightBias_le _) 2
          _ = ‖δx (.ew 0)‖ ^ 2 * ‖x .vx‖ ^ 2 := by rw [norm_sq_outerProd, norm_neg]
    | succ j =>
        rw [trainableDeltaGrad_succ, neuralGraph_src_ew_succ]
        calc ‖projTrainableWeightBias (outerProd (-δx (.ew j.succ)) (x (.va j)))‖ ^ 2
            ≤ ‖outerProd (-δx (.ew j.succ)) (x (.va j))‖ ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_projTrainableWeightBias_le _) 2
          _ = ‖δx (.ew j.succ)‖ ^ 2 * ‖x (.va j)‖ ^ 2 := by rw [norm_sq_outerProd, norm_neg]
  have hsum_x : ∑ ℓ : Fin (k + 1), ‖x ((neuralGraph k).src (.ew ℓ))‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [ZeroCochain.norm_sq_eq_sum, ← Finset.sum_image (f := fun v ↦ ‖x v‖ ^ 2)
      (fun ℓ₁ _ ℓ₂ _ h ↦ neuralGraph_src_ew_injective k h)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hsum_δ : ∑ ℓ : Fin (k + 1), ‖δx (.ew ℓ)‖ ^ 2 ≤ ‖δx‖ ^ 2 := by
    rw [OneCochain.norm_sq_eq_sum, ← Finset.sum_image (f := fun e ↦ ‖δx e‖ ^ 2)
      (fun ℓ₁ _ ℓ₂ _ h ↦ NeuralEdge.ew.inj h)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  calc ∑ ℓ : Fin (k + 1), ‖trainableDeltaGrad x δx ℓ‖ ^ 2
      ≤ ∑ ℓ : Fin (k + 1), ‖δx (.ew ℓ)‖ ^ 2 * ‖x ((neuralGraph k).src (.ew ℓ))‖ ^ 2 :=
        Finset.sum_le_sum fun ℓ _ ↦ hterm ℓ
    _ ≤ ∑ ℓ : Fin (k + 1), ‖δx (.ew ℓ)‖ ^ 2 * ‖x‖ ^ 2 := Finset.sum_le_sum fun ℓ _ ↦
        mul_le_mul_of_nonneg_left ((Finset.single_le_sum
          (f := fun m ↦ ‖x ((neuralGraph k).src (.ew m))‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ ℓ)).trans hsum_x) (sq_nonneg _)
    _ = (∑ ℓ : Fin (k + 1), ‖δx (.ew ℓ)‖ ^ 2) * ‖x‖ ^ 2 := (Finset.sum_mul _ _ _).symm
    _ ≤ ‖δx‖ ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hsum_δ (sq_nonneg _)

private lemma sum_neuralVertex_loc {k : ℕ} {M : Type*} [AddCommMonoid M]
    (f : NeuralVertex k → M) :
    ∑ v : NeuralVertex k, f v =
      f .vx + (∑ ℓ : Fin (k + 1), f (.vz ℓ)) + (∑ ℓ : Fin k, f (.va ℓ)) + f .vy := by
  let e : NeuralVertex k ≃ Unit ⊕ Fin (k + 1) ⊕ Fin k ⊕ Unit :=
    { toFun := fun v ↦ match v with
        | .vx => .inl () | .vz ℓ => .inr (.inl ℓ)
        | .va ℓ => .inr (.inr (.inl ℓ)) | .vy => .inr (.inr (.inr ()))
      invFun := fun s ↦ match s with
        | .inl () => .vx | .inr (.inl ℓ) => .vz ℓ
        | .inr (.inr (.inl ℓ)) => .va ℓ | .inr (.inr (.inr ())) => .vy
      left_inv := fun v ↦ by cases v <;> rfl
      right_inv := fun s ↦ by rcases s with ⟨⟩ | ℓ | ℓ | ⟨⟩ <;> rfl }
  rw [Fintype.sum_equiv e f (fun s ↦ f (e.symm s)) (fun v ↦ congrArg f (e.left_inv v).symm)]
  simp [e, add_assoc]

private lemma sum_neuralEdge_loc {k : ℕ} {M : Type*} [AddCommMonoid M]
    (f : NeuralEdge k → M) :
    ∑ e : NeuralEdge k, f e =
      (∑ ℓ : Fin (k + 1), f (.ew ℓ)) + (∑ ℓ : Fin k, f (.ea ℓ)) + f .ey := by
  let e : NeuralEdge k ≃ Fin (k + 1) ⊕ Fin k ⊕ Unit :=
    { toFun := fun | .ew ℓ => .inl ℓ | .ea ℓ => .inr (.inl ℓ) | .ey => .inr (.inr ())
      invFun := fun | .inl ℓ => .ew ℓ | .inr (.inl ℓ) => .ea ℓ | .inr (.inr ()) => .ey
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun s ↦ by rcases s with ℓ | ℓ | ⟨⟩ <;> rfl }
  rw [Fintype.sum_equiv e f (fun s ↦ f (e.symm s)) (fun x ↦ congrArg f (e.left_inv x).symm)]
  simp [e, add_assoc]

private lemma sum_reducedEdge_loc {k : ℕ} {M : Type*} [AddCommMonoid M]
    (f : ReducedEdge k → M) :
    ∑ e : ReducedEdge k, f e = (∑ ℓ : Fin (k + 1), f (.rw ℓ)) + ∑ ℓ : Fin k, f (.ra ℓ) := by
  let e : ReducedEdge k ≃ Fin (k + 1) ⊕ Fin k :=
    { toFun := fun | .rw ℓ => .inl ℓ | .ra ℓ => .inr ℓ
      invFun := fun | .inl ℓ => .rw ℓ | .inr ℓ => .ra ℓ
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun s ↦ by rcases s with ℓ | ℓ <;> rfl }
  rw [Fintype.sum_equiv e f (fun s ↦ f (e.symm s)) (fun x ↦ congrArg f (e.left_inv x).symm)]
  simp [e]

/-- Adjoint of `reducedFreeInclude widths` is `extractReducedFreeCoords widths`. -/
theorem reducedFreeInclude_adjoint_eq {k : ℕ} (widths : Fin (k + 2) → ℕ) :
    (reducedFreeInclude widths).toContinuousLinearMap.adjoint =
      extractReducedFreeCoords widths := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_left ℝ fun ω ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap,
    ZeroCochain.inner_eq_sum, OneCochain.inner_eq_sum, sum_neuralVertex_loc, sum_reducedEdge_loc]
  simp only [reducedFreeInclude_vx, inner_zero_left, zero_add, reducedFreeInclude_vz,
    reducedFreeInclude_va, reducedFreeInclude_vy, add_zero, extractReducedFreeCoords_rw,
    extractReducedFreeCoords_ra]
  congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [← projFirstLinear_adjoint_apply, ContinuousLinearMap.adjoint_inner_left]; rfl

/-- Partial gradient of `jointTrainingEnergy` with respect to `ω` (`eq:joint-dynamics` line 1):
`∇_ω Ψ(ω, P) = P_Ω (δᵀ δ ω̄)`. -/
theorem hasGradientAt_jointTrainingEnergy_omega {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) (ω : ReducedFreeCoords widths) (P : TrainableParams widths) :
    HasGradientAt (fun ω' ↦ jointTrainingEnergy xIn yTarget σ ω' P)
      (extractReducedFreeCoords widths
        ((neuralSheaf P.toReLUNetwork σ LinearMap.id).laplacian
          (reducedEmbedState widths xIn yTarget ω)))
      ω := by
  let F : Sheaf (neuralGraph k) (vertexStalk widths) (edgeStalk widths) :=
    neuralSheaf P.toReLUNetwork σ LinearMap.id
  let emb : ReducedFreeCoords widths → OneCochain (edgeStalk widths) :=
    fun ω' ↦ F.coboundary (reducedEmbedState widths xIn yTarget ω')
  let dF : ReducedFreeCoords widths →L[ℝ] OneCochain (edgeStalk widths) :=
    F.coboundary.comp (reducedFreeInclude widths).toContinuousLinearMap
  have hemb_deriv : HasFDerivAt emb dF ω := by
    have heq : emb = fun ω' ↦ F.coboundary (reducedBoundaryCochain widths xIn yTarget) + dF ω' := by
      ext ω' e i
      have hstate : reducedEmbedState widths xIn yTarget ω' =
          reducedBoundaryCochain widths xIn yTarget + reducedFreeInclude widths ω' := by
        ext v : 1; cases v <;> simp [← extVec_add]
      dsimp only [emb, dF]
      rw [hstate, map_add, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, PiLp.add_apply]
    rw [heq]; exact dF.hasFDerivAt.const_add _
  have hnorm : HasFDerivAt (fun ω' ↦ (1 / 2 : ℝ) * ‖emb ω'‖ ^ 2)
      ((1 / 2 : ℝ) • (2 • (innerSL ℝ (emb ω)).comp dF)) ω :=
    hemb_deriv.norm_sq.const_mul (1 / 2 : ℝ)
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfun : (fun ω' ↦ jointTrainingEnergy xIn yTarget σ ω' P) =
      fun ω' ↦ (1 / 2 : ℝ) * ‖emb ω'‖ ^ 2 := funext fun ω' ↦
    (jointTrainingEnergy_def xIn yTarget σ ω' P).trans
      (congrArg ((1 / 2 : ℝ) * ·) (Sheaf.discord_def F _))
  rw [hfun]; refine hnorm.congr_fderiv ?_; ext h
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  change (1 / 2 : ℝ) * (2 * inner ℝ (emb ω) (F.coboundary (reducedFreeInclude widths h))) =
    inner ℝ (extractReducedFreeCoords widths (F.laplacian (reducedEmbedState widths xIn yTarget ω)))
      h
  rw [← reducedFreeInclude_adjoint_eq, ContinuousLinearMap.adjoint_inner_left,
    LinearIsometry.coe_toContinuousLinearMap, F.inner_laplacian_left]
  dsimp only [emb]; ring

private noncomputable def layerActIn {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0))) (ω : ReducedFreeCoords widths) :
    ∀ ℓ : Fin (k + 1), EuclideanSpace ℝ (Fin (widths ℓ.castSucc)) :=
  Fin.cases xIn (fun j ↦ ω (.ra j))

private lemma coboundary_reducedEmbed_ew {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) (ω : ReducedFreeCoords widths) (P : TrainableParams widths)
    (ℓ : Fin (k + 1)) :
    ((neuralSheaf P.toReLUNetwork σ LinearMap.id).coboundary
        (reducedEmbedState widths xIn yTarget ω)) (.ew ℓ) =
      ω (.rw ℓ) - extWeightLinear (P ℓ).ofLp.1 (P ℓ).ofLp.2
        (extVec (layerActIn xIn ω ℓ) (onesVec (widths ℓ.succ))) := by
  induction ℓ using Fin.cases with
  | zero =>
      rw [coboundary_neuralSheaf_ew_zero P.toReLUNetwork σ LinearMap.id
        (reducedEmbedState widths xIn yTarget ω), reducedEmbedState_vz, reducedEmbedState_vx]; rfl
  | succ j =>
      rw [coboundary_neuralSheaf_ew_succ P.toReLUNetwork σ LinearMap.id
        (reducedEmbedState widths xIn yTarget ω) j, reducedEmbedState_vz, reducedEmbedState_va]; rfl

private lemma jointTrainingEnergy_split {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) (ω : ReducedFreeCoords widths) (P : TrainableParams widths) :
    jointTrainingEnergy xIn yTarget σ ω P =
      (∑ ℓ : Fin (k + 1), (1 / 2 : ℝ) * ‖extWeightLinear (P ℓ).ofLp.1 (P ℓ).ofLp.2
        (extVec (layerActIn xIn ω ℓ) (onesVec (widths ℓ.succ))) - ω (.rw ℓ)‖ ^ 2) +
        (1 / 2 : ℝ) * ((∑ ℓ : Fin k, ‖ω (.ra ℓ) - reluLinear (σ ℓ) (ω (.rw ℓ.castSucc))‖ ^ 2) +
          ‖yTarget - show EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))) from
            ω (.rw (Fin.last k))‖ ^ 2) := by
  let F : Sheaf (neuralGraph k) (vertexStalk widths) (edgeStalk widths) :=
    neuralSheaf P.toReLUNetwork σ LinearMap.id
  rw [jointTrainingEnergy_def]
  change (1 / 2 : ℝ) * F.discord (reducedEmbedState widths xIn yTarget ω) = _
  rw [F.discord_eq_sum, sum_neuralEdge_loc]
  have hew : ∀ ℓ : Fin (k + 1),
      ‖(F.coboundary (reducedEmbedState widths xIn yTarget ω)) (.ew ℓ)‖ ^ 2 =
        ‖extWeightLinear (P ℓ).ofLp.1 (P ℓ).ofLp.2
          (extVec (layerActIn xIn ω ℓ) (onesVec (widths ℓ.succ))) - ω (.rw ℓ)‖ ^ 2 := fun ℓ ↦
    (congrArg (fun v ↦ ‖v‖ ^ 2) (coboundary_reducedEmbed_ew xIn yTarget σ ω P ℓ)).trans
      (congrArg (· ^ 2) (norm_sub_rev _ _))
  have hea : ∀ ℓ : Fin k,
      (F.coboundary (reducedEmbedState widths xIn yTarget ω)) (.ea ℓ) =
        ω (.ra ℓ) - reluLinear (σ ℓ) (ω (.rw ℓ.castSucc)) := fun ℓ ↦ by
    have h0 := coboundary_neuralSheaf_ea P.toReLUNetwork σ LinearMap.id
      (reducedEmbedState widths xIn yTarget ω) ℓ
    change (F.coboundary (reducedEmbedState widths xIn yTarget ω)) (.ea ℓ) = _ at h0
    rw [h0, reducedEmbedState_va, reducedEmbedState_vz]
    exact congrArg (· - reluLinear (σ ℓ) (ω (.rw ℓ.castSucc))) (projFirstLinear_extVec _ _)
  have hey : (F.coboundary (reducedEmbedState widths xIn yTarget ω)) .ey =
      yTarget - (show EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))) from
        ω (.rw (Fin.last k))) := by
    have h0 := coboundary_neuralSheaf_ey P.toReLUNetwork σ LinearMap.id
      (reducedEmbedState widths xIn yTarget ω)
    change (F.coboundary (reducedEmbedState widths xIn yTarget ω)) .ey = _ at h0
    rw [h0, reducedEmbedState_vy, reducedEmbedState_vz]; rfl
  simp_rw [hew, hea, hey, ← Finset.mul_sum, mul_add]; ring

/-- Partial gradient of `jointTrainingEnergy` with respect to `P` (`eq:joint-dynamics` line 2):
`∇_P Ψ(ω, P) = Π_W (-(δ ω̄) ω̄ᵀ)`. -/
theorem hasGradientAt_jointTrainingEnergy_params {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) (ω : ReducedFreeCoords widths) (P : TrainableParams widths) :
    HasGradientAt (fun P' ↦ jointTrainingEnergy xIn yTarget σ ω P')
      (trainableDeltaGrad (reducedEmbedState widths xIn yTarget ω)
        ((neuralSheaf P.toReLUNetwork σ LinearMap.id).coboundary
          (reducedEmbedState widths xIn yTarget ω)))
      P := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  let x := reducedEmbedState widths xIn yTarget ω
  let F : Sheaf (neuralGraph k) (vertexStalk widths) (edgeStalk widths) :=
    neuralSheaf P.toReLUNetwork σ LinearMap.id
  let grad := trainableDeltaGrad x (F.coboundary x)
  have hgrad_layer : ∀ (ℓ : Fin (k + 1)) (hℓ : WeightBiasLayer widths ℓ),
      (1 / 2 : ℝ) * ‖extWeightLinear (P ℓ + hℓ).ofLp.1 (P ℓ + hℓ).ofLp.2
          (extVec (layerActIn xIn ω ℓ) (onesVec (widths ℓ.succ))) - ω (.rw ℓ)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖extWeightLinear (P ℓ).ofLp.1 (P ℓ).ofLp.2
          (extVec (layerActIn xIn ω ℓ) (onesVec (widths ℓ.succ))) - ω (.rw ℓ)‖ ^ 2 -
        inner ℝ (grad ℓ) hℓ =
        (1 / 2 : ℝ) * ‖toEuclideanLinear hℓ.ofLp.1 (layerActIn xIn ω ℓ) + hℓ.ofLp.2‖ ^ 2 := by
    intro ℓ hℓ
    let rℓ := extWeightLinear (P ℓ).ofLp.1 (P ℓ).ofLp.2
      (extVec (layerActIn xIn ω ℓ) (onesVec (widths ℓ.succ))) - ω (.rw ℓ)
    have hrℓ : grad ℓ = WithLp.toLp 2 (outerProd rℓ (layerActIn xIn ω ℓ), rℓ) := by
      induction ℓ using Fin.cases with
      | zero =>
          change trainableDeltaGrad x (F.coboundary x) 0 = _
          rw [trainableDeltaGrad_zero]
          have h0 := coboundary_reducedEmbed_ew xIn yTarget σ ω P 0
          change (F.coboundary x) (.ew 0) = _ at h0
          rw [h0, neg_sub, show x .vx = extVec xIn (onesVec (widths 1)) from
            reducedEmbedState_vx _ _ _ _]
          exact projTrainableWeightBias_outerProd_extVec _ xIn
      | succ j =>
          change trainableDeltaGrad x (F.coboundary x) j.succ = _
          rw [trainableDeltaGrad_succ]
          have hj := coboundary_reducedEmbed_ew xIn yTarget σ ω P j.succ
          change (F.coboundary x) (.ew j.succ) = _ at hj
          rw [hj, neg_sub, show x (.va j) = extVec (ω (.ra j)) (onesVec (widths j.succ.succ)) from
            reducedEmbedState_va _ _ _ _ j]
          exact projTrainableWeightBias_outerProd_extVec _ (ω (.ra j))
    have hadd : extWeightLinear (P ℓ + hℓ).ofLp.1 (P ℓ + hℓ).ofLp.2
        (extVec (layerActIn xIn ω ℓ) (onesVec (widths ℓ.succ))) - ω (.rw ℓ) =
        rℓ + (toEuclideanLinear hℓ.ofLp.1 (layerActIn xIn ω ℓ) + hℓ.ofLp.2) := by
      ext i
      simp only [extWeightLinear_extVec_ones, PiLp.sub_apply, PiLp.add_apply, WithLp.ofLp_add,
        Prod.fst_add, Prod.snd_add, Matrix.add_mulVec, toEuclideanLinear_apply, Pi.add_apply, rℓ]
      abel
    have hin : inner ℝ rℓ (toEuclideanLinear hℓ.ofLp.1 (layerActIn xIn ω ℓ) + hℓ.ofLp.2) =
        inner ℝ (grad ℓ) hℓ := by
      rw [hrℓ, inner_add_right, WithLp.prod_inner_apply, inner_outerProd_right]
    rw [hadd, norm_add_sq_real, hin]; ring
  let C : ℝ := ∑ ℓ : Fin (k + 1), (‖layerActIn xIn ω ℓ‖ ^ 2 + 1)
  have hC_pos : 0 < C := by
    have hsum : ((k + 1 : ℕ) : ℝ) ≤ C := by
      simpa [C] using Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) ↦
        (by linarith [sq_nonneg ‖layerActIn xIn ω ℓ‖] : (1 : ℝ) ≤ ‖layerActIn xIn ω ℓ‖ ^ 2 + 1)
    have hkp : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    linarith
  refine isLittleO_of_norm_le_const_mul_norm_sq hC_pos fun H ↦ ?_
  have hsum_eq : jointTrainingEnergy xIn yTarget σ ω (P + H) -
      jointTrainingEnergy xIn yTarget σ ω P - inner ℝ grad H =
      ∑ ℓ : Fin (k + 1), (1 / 2 : ℝ) *
        ‖toEuclideanLinear (H ℓ).ofLp.1 (layerActIn xIn ω ℓ) + (H ℓ).ofLp.2‖ ^ 2 := by
    rw [jointTrainingEnergy_split xIn yTarget σ ω (P + H),
      jointTrainingEnergy_split xIn yTarget σ ω P, add_sub_add_right_eq_sub,
      ← Finset.sum_sub_distrib, PiLp.inner_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [PiLp.add_apply]; exact hgrad_layer ℓ (H ℓ)
  change ‖jointTrainingEnergy xIn yTarget σ ω (P + H) -
      jointTrainingEnergy xIn yTarget σ ω P - inner ℝ grad H‖ ≤ C * ‖H‖ ^ 2
  rw [hsum_eq, Real.norm_of_nonneg (Finset.sum_nonneg fun ℓ _ ↦ by positivity),
    show C * ‖H‖ ^ 2 = ∑ ℓ : Fin (k + 1), (‖layerActIn xIn ω ℓ‖ ^ 2 + 1) * ‖H‖ ^ 2 from
      Finset.sum_mul _ _ _]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  exact (half_norm_sq_wb_rem_le (layerActIn xIn ω ℓ) (H ℓ)).trans <|
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le H ℓ) 2)
      (by positivity)

end ParameterSpaceAndProjection

/-! ## 2. Parameter Sheaf `ℋ^W` and Coupled Diffusion -/

section ParameterSheaf

/-- Candidate restriction-map stalk `ℋ^W(v) = ∏_{e : v ◁ e} Hom(F(v), F(e))` at vertex `v`,
encoded as Euclidean blocks over `EdgeStalkIdx widths e × VertexStalkIdx widths v`
(`eq:structure-stalk`, `fig:coupled-sheaves`). -/
abbrev ParamVertexStalk {k : ℕ} (widths : Fin (k + 2) → ℕ) (v : NeuralVertex k) : Type :=
  PiLp 2 (fun e : {e : NeuralEdge k // (neuralGraph k).src e = v ∨ (neuralGraph k).tgt e = v} ↦
    EuclideanSpace ℝ (EdgeStalkIdx widths e.1 × VertexStalkIdx widths v))

/-- Coordinate index type for `ParamEdgeStalk`: matches `EdgeStalkIdx` on weight edges and `Fin 0`
on activation and output edges. -/
abbrev ParamEdgeStalkIdx {k : ℕ} (widths : Fin (k + 2) → ℕ) : NeuralEdge k → Type
  | .ew ℓ => Fin (widths ℓ.succ)
  | .ea _ => Fin 0
  | .ey => Fin 0

instance instFintypeParamEdgeStalkIdx {k : ℕ} (widths : Fin (k + 2) → ℕ) (e : NeuralEdge k) :
    Fintype (ParamEdgeStalkIdx widths e) :=
  match e with
  | .ew ℓ => inferInstanceAs (Fintype (Fin (widths ℓ.succ)))
  | .ea _ => inferInstanceAs (Fintype (Fin 0))
  | .ey => inferInstanceAs (Fintype (Fin 0))

instance instDecidableEqParamEdgeStalkIdx {k : ℕ} (widths : Fin (k + 2) → ℕ) (e : NeuralEdge k) :
    DecidableEq (ParamEdgeStalkIdx widths e) :=
  match e with
  | .ew ℓ => inferInstanceAs (DecidableEq (Fin (widths ℓ.succ)))
  | .ea _ => inferInstanceAs (DecidableEq (Fin 0))
  | .ey => inferInstanceAs (DecidableEq (Fin 0))

/-- Edge stalk of the parameter sheaf `ℋ^W` (`eq:structure-restriction`). -/
abbrev ParamEdgeStalk {k : ℕ} (widths : Fin (k + 2) → ℕ) (e : NeuralEdge k) : Type :=
  EuclideanSpace ℝ (ParamEdgeStalkIdx widths e)

/-- Evaluation map `M ↦ M x` on a Euclidean matrix block `EuclideanSpace ℝ (ι × κ)`. -/
noncomputable def evalMatrixBlock {ι κ : Type*} [Fintype κ]
    (x : EuclideanSpace ℝ κ) :
    EuclideanSpace ℝ (ι × κ) →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun M := WithLp.toLp 2 fun i ↦ ∑ j : κ, M.ofLp (i, j) * x.ofLp j
  map_add' _ _ := by ext i; simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]

theorem evalMatrixBlock_def {ι κ : Type*} [Fintype κ] (x : EuclideanSpace ℝ κ) :
    evalMatrixBlock (ι := ι) x =
      { toFun := fun M ↦ WithLp.toLp 2 fun i ↦ ∑ j : κ, M.ofLp (i, j) * x.ofLp j
        map_add' := fun _ _ ↦ by
          ext i; simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by
          ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
            ← Finset.mul_sum] } := by rfl

theorem evalMatrixBlock_apply {ι κ : Type*} [Fintype κ]
    (x : EuclideanSpace ℝ κ) (M : EuclideanSpace ℝ (ι × κ)) (i : ι) :
    (evalMatrixBlock x M).ofLp i = ∑ j : κ, M.ofLp (i, j) * x.ofLp j := by rfl

private lemma evalMatrixBlock_adjoint_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : EuclideanSpace ℝ κ) (r : EuclideanSpace ℝ ι) (p : ι × κ) :
    ((evalMatrixBlock x).toContinuousLinearMap.adjoint r).ofLp p = r.ofLp p.1 * x.ofLp p.2 := by
  classical
  let e : EuclideanSpace ℝ (ι × κ) := WithLp.toLp 2 fun q ↦ if q = p then (1 : ℝ) else 0
  have hadj := ContinuousLinearMap.adjoint_inner_right
    (evalMatrixBlock x).toContinuousLinearMap e r
  rw [PiLp.inner_apply, PiLp.inner_apply] at hadj
  have hl : (∑ q : ι × κ, inner ℝ (e.ofLp q)
      (((evalMatrixBlock x).toContinuousLinearMap.adjoint r).ofLp q)) =
      ((evalMatrixBlock x).toContinuousLinearMap.adjoint r).ofLp p := by
    rw [Finset.sum_eq_single p
      (fun q _ hq ↦ by simp [e, hq]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [e]
  have hr : (∑ i : ι, inner ℝ ((evalMatrixBlock x e).ofLp i) (r.ofLp i)) =
      r.ofLp p.1 * x.ofLp p.2 := by
    rw [Finset.sum_eq_single p.1
      (fun i _ hi ↦ by
        have hz : (evalMatrixBlock x e).ofLp i = 0 := Finset.sum_eq_zero fun j _ ↦ by
          simp [e, show (i, j) ≠ p from fun h ↦ hi (congrArg Prod.fst h)]
        simp [hz])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hj : (evalMatrixBlock x e).ofLp p.1 = x.ofLp p.2 := by
      rw [evalMatrixBlock_apply, Finset.sum_eq_single p.2
        (fun j _ hj ↦ by simp [e, show (p.1, j) ≠ p from fun h ↦ hj (congrArg Prod.snd h)])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [e]
    simp [hj, mul_comm]
  exact hl.symm.trans (hadj.trans hr)

private noncomputable def paramIncProj {k : ℕ} (widths : Fin (k + 2) → ℕ) (v : NeuralVertex k)
    (e : NeuralEdge k) (he : (neuralGraph k).src e = v ∨ (neuralGraph k).tgt e = v) :
    ParamVertexStalk widths v →L[ℝ]
      EuclideanSpace ℝ (EdgeStalkIdx widths e × VertexStalkIdx widths v) :=
  PiLp.proj 2 (fun e' : {e' : NeuralEdge k //
      (neuralGraph k).src e' = v ∨ (neuralGraph k).tgt e' = v} ↦
    EuclideanSpace ℝ (EdgeStalkIdx widths e'.1 × VertexStalkIdx widths v)) ⟨e, he⟩

/-- Parameter sheaf `ℋ^W` over `neuralGraph k` evaluated at a `0`-cochain `x`
(`eq:structure-stalk`, `eq:structure-restriction`). -/
noncomputable def paramSheaf {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (x : ZeroCochain (vertexStalk widths)) :
    Sheaf (neuralGraph k) (ParamVertexStalk widths) (ParamEdgeStalk widths) where
  srcMap
    | .ew ℓ => (evalMatrixBlock (x ((neuralGraph k).src (.ew ℓ)))).comp
        (paramIncProj widths ((neuralGraph k).src (.ew ℓ)) (.ew ℓ) (Or.inl rfl)).toLinearMap
    | .ea _ => 0
    | .ey => 0
  tgtMap
    | .ew ℓ => (evalMatrixBlock (x ((neuralGraph k).tgt (.ew ℓ)))).comp
        (paramIncProj widths ((neuralGraph k).tgt (.ew ℓ)) (.ew ℓ) (Or.inr rfl)).toLinearMap
    | .ea _ => 0
    | .ey => 0

theorem paramSheaf_ew_srcMap {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (x : ZeroCochain (vertexStalk widths)) (ℓ : Fin (k + 1))
    (ρv : ParamVertexStalk widths ((neuralGraph k).src (.ew ℓ))) :
    (paramSheaf x).srcMap (.ew ℓ) ρv =
      evalMatrixBlock (x ((neuralGraph k).src (.ew ℓ))) (ρv ⟨NeuralEdge.ew ℓ, Or.inl rfl⟩) := by
  rfl

theorem paramSheaf_ew_tgtMap {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (x : ZeroCochain (vertexStalk widths)) (ℓ : Fin (k + 1))
    (ρv : ParamVertexStalk widths ((neuralGraph k).tgt (.ew ℓ))) :
    (paramSheaf x).tgtMap (.ew ℓ) ρv =
      evalMatrixBlock (x ((neuralGraph k).tgt (.ew ℓ))) (ρv ⟨NeuralEdge.ew ℓ, Or.inr rfl⟩) := by
  rfl

/-- Embed a real matrix into a Euclidean block `EuclideanSpace ℝ (ι × κ)`. -/
noncomputable def matrixToBlock {ι κ : Type*} (M : Matrix ι κ ℝ) :
    EuclideanSpace ℝ (ι × κ) :=
  WithLp.toLp 2 fun p ↦ M p.1 p.2

theorem matrixToBlock_def {ι κ : Type*} (M : Matrix ι κ ℝ) :
    matrixToBlock M = WithLp.toLp 2 fun p ↦ M p.1 p.2 := by rfl

@[simp, grind =] theorem matrixToBlock_apply {ι κ : Type*} (M : Matrix ι κ ℝ) (p : ι × κ) :
    (matrixToBlock M).ofLp p = M p.1 p.2 := by rfl

/-- Extract a real matrix from a Euclidean block `EuclideanSpace ℝ (ι × κ)`. -/
noncomputable def blockToMatrix {ι κ : Type*} (M : EuclideanSpace ℝ (ι × κ)) :
    Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ M.ofLp (i, j)

theorem blockToMatrix_def {ι κ : Type*} (M : EuclideanSpace ℝ (ι × κ)) :
    blockToMatrix M = Matrix.of fun i j ↦ M.ofLp (i, j) := by rfl

@[simp, grind =] theorem blockToMatrix_apply {ι κ : Type*} (M : EuclideanSpace ℝ (ι × κ))
    (i : ι) (j : κ) : blockToMatrix M i j = M.ofLp (i, j) := by rfl

@[simp] theorem blockToMatrix_matrixToBlock {ι κ : Type*} (M : Matrix ι κ ℝ) :
    blockToMatrix (matrixToBlock M) = M := by ext i j; rfl

@[simp] theorem evalMatrixBlock_eq_toEuclideanLinear {ι κ : Type*} [Fintype κ]
    (x : EuclideanSpace ℝ κ) (M : EuclideanSpace ℝ (ι × κ)) :
    evalMatrixBlock x M = toEuclideanLinear (blockToMatrix M) x := by
  ext i; simp [evalMatrixBlock_apply, Matrix.mulVec, dotProduct]

private noncomputable def incWeightSrcMatrix {k : ℕ} (N : ReLUNetwork k) (ℓ : Fin (k + 1)) :
    Matrix (EdgeStalkIdx N.widths (.ew ℓ))
      (VertexStalkIdx N.widths ((neuralGraph k).src (.ew ℓ))) ℝ :=
  Fin.cases (motive := fun ℓ : Fin (k + 1) ↦
      Matrix (EdgeStalkIdx N.widths (.ew ℓ))
        (VertexStalkIdx N.widths ((neuralGraph k).src (.ew ℓ))) ℝ)
    (extWeightMatrix (N.weights 0) (N.biases 0))
    (fun j ↦ extWeightMatrix (N.weights j.succ) (N.biases j.succ)) ℓ

private noncomputable def networkToParamEntry {k : ℕ} (N : ReLUNetwork k)
    (σ : ActPattern N.widths) (v : NeuralVertex k) :
    ∀ e : NeuralEdge k, (neuralGraph k).src e = v ∨ (neuralGraph k).tgt e = v →
      EuclideanSpace ℝ (EdgeStalkIdx N.widths e × VertexStalkIdx N.widths v)
  | .ew ℓ, he =>
      if hsrc : (neuralGraph k).src (.ew ℓ) = v then
        matrixToBlock (hsrc ▸ incWeightSrcMatrix N ℓ)
      else
        let htgt : (neuralGraph k).tgt (.ew ℓ) = v := he.resolve_left hsrc
        let M : Matrix (EdgeStalkIdx N.widths (.ew ℓ))
            (VertexStalkIdx N.widths ((neuralGraph k).tgt (.ew ℓ))) ℝ :=
          (1 : Matrix (Fin (N.widths ℓ.succ)) (Fin (N.widths ℓ.succ)) ℝ)
        matrixToBlock (htgt ▸ M)
  | .ea ℓ, he =>
      if hsrc : (neuralGraph k).src (.ea ℓ) = v then
        let M : Matrix (EdgeStalkIdx N.widths (.ea ℓ))
            (VertexStalkIdx N.widths ((neuralGraph k).src (.ea ℓ))) ℝ := reluDiagMatrix (σ ℓ)
        matrixToBlock (hsrc ▸ M)
      else
        let htgt : (neuralGraph k).tgt (.ea ℓ) = v := he.resolve_left hsrc
        let M : Matrix (EdgeStalkIdx N.widths (.ea ℓ))
            (VertexStalkIdx N.widths ((neuralGraph k).tgt (.ea ℓ))) ℝ :=
          Matrix.of fun i s ↦ match s with | Sum.inl j => if i = j then 1 else 0 | Sum.inr _ => 0
        matrixToBlock (htgt ▸ M)
  | .ey, he =>
      if hsrc : (neuralGraph k).src .ey = v then
        let M : Matrix (EdgeStalkIdx N.widths .ey)
            (VertexStalkIdx N.widths ((neuralGraph k).src .ey)) ℝ :=
          (1 : Matrix (Fin (N.widths (Fin.last (k + 1))))
            (Fin (N.widths (Fin.last (k + 1)))) ℝ)
        matrixToBlock (hsrc ▸ M)
      else
        let htgt : (neuralGraph k).tgt .ey = v := he.resolve_left hsrc
        let M : Matrix (EdgeStalkIdx N.widths .ey)
            (VertexStalkIdx N.widths ((neuralGraph k).tgt .ey)) ℝ :=
          (1 : Matrix (Fin (N.widths (Fin.last (k + 1))))
            (Fin (N.widths (Fin.last (k + 1)))) ℝ)
        matrixToBlock (htgt ▸ M)

/-- Embed a `ReLUNetwork` (with fixed activation pattern `σ`) as a `0`-cochain of `ℋ^W`
carrying all restriction matrices on incident vertex-edge pairs (`fig:coupled-sheaves`). -/
noncomputable def networkToParamCochain {k : ℕ} (N : ReLUNetwork k) (σ : ActPattern N.widths) :
    ZeroCochain (ParamVertexStalk N.widths) :=
  WithLp.toLp 2 fun v ↦ WithLp.toLp 2 fun e ↦ networkToParamEntry N σ v e.1 e.2

/-- Embed `TrainableParams widths` directly with `σ` into `ZeroCochain (ParamVertexStalk widths)`.
-/
noncomputable def paramsToParamCochain {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (P : TrainableParams widths) (σ : ActPattern widths) :
    ZeroCochain (ParamVertexStalk widths) :=
  networkToParamCochain P.toReLUNetwork σ

/-- Projection `Π_W` from a `0`-cochain on `ℋ^W` onto trainable `(W, b)` parameters
(`eq:structure-diffusion`). -/
noncomputable def projParamTrainable {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (ρ : ZeroCochain (ParamVertexStalk widths)) : TrainableParams widths :=
  WithLp.toLp 2 fun ℓ ↦
    Fin.cases (motive := fun ℓ : Fin (k + 1) ↦ WeightBiasLayer widths ℓ)
      (projTrainableWeightBias
        (blockToMatrix ((ρ ((neuralGraph k).src (.ew 0))) ⟨NeuralEdge.ew 0, Or.inl rfl⟩)))
      (fun j ↦ projTrainableWeightBias
        (blockToMatrix
          ((ρ ((neuralGraph k).src (.ew j.succ))) ⟨NeuralEdge.ew j.succ, Or.inl rfl⟩)))
      ℓ

@[simp] theorem paramsToParamCochain_vx_ew_zero {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (P : TrainableParams widths) (σ : ActPattern widths) :
    (paramsToParamCochain P σ .vx) ⟨NeuralEdge.ew 0, Or.inl rfl⟩ =
      matrixToBlock (extWeightMatrix (P 0).ofLp.1 (P 0).ofLp.2) := by
  simp [paramsToParamCochain, networkToParamCochain, networkToParamEntry, incWeightSrcMatrix]; rfl

@[simp] theorem paramsToParamCochain_va_ew_succ {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (P : TrainableParams widths) (σ : ActPattern widths) (j : Fin k) :
    (paramsToParamCochain P σ (.va j)) ⟨NeuralEdge.ew j.succ, Or.inl rfl⟩ =
      matrixToBlock (extWeightMatrix (P j.succ).ofLp.1 (P j.succ).ofLp.2) := by
  simp [paramsToParamCochain, networkToParamCochain, networkToParamEntry, incWeightSrcMatrix]; rfl

@[simp] theorem projParamTrainable_zero {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (ρ : ZeroCochain (ParamVertexStalk widths)) :
    projParamTrainable widths ρ 0 =
      projTrainableWeightBias
        (blockToMatrix ((ρ .vx) ⟨NeuralEdge.ew 0, Or.inl rfl⟩)) := by
  rfl

@[simp] theorem projParamTrainable_succ {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (ρ : ZeroCochain (ParamVertexStalk widths)) (j : Fin k) :
    projParamTrainable widths ρ j.succ =
      projTrainableWeightBias
        (blockToMatrix ((ρ (.va j)) ⟨NeuralEdge.ew j.succ, Or.inl rfl⟩)) := by
  rfl

/-- Global sections of `paramSheaf x` are precisely the candidate parameter `0`-cochains under
which `x` satisfies local weight-edge consistency (`eq:structure-restriction`). -/
theorem mem_globalSections_paramSheaf_iff {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (x : ZeroCochain (vertexStalk widths)) (ρ : ZeroCochain (ParamVertexStalk widths)) :
    ρ ∈ (paramSheaf x).globalSections ↔
      ∀ ℓ : Fin (k + 1),
        toEuclideanLinear
          (blockToMatrix ((ρ ((neuralGraph k).tgt (.ew ℓ))) ⟨NeuralEdge.ew ℓ, Or.inr rfl⟩))
          (x ((neuralGraph k).tgt (.ew ℓ))) =
        toEuclideanLinear
          (blockToMatrix ((ρ ((neuralGraph k).src (.ew ℓ))) ⟨NeuralEdge.ew ℓ, Or.inl rfl⟩))
          (x ((neuralGraph k).src (.ew ℓ))) := by
  rw [Sheaf.mem_globalSections_iff_forall]
  constructor
  · intro h ℓ; have hℓ := h (.ew ℓ)
    rw [paramSheaf_ew_tgtMap, paramSheaf_ew_srcMap,
      evalMatrixBlock_eq_toEuclideanLinear, evalMatrixBlock_eq_toEuclideanLinear] at hℓ
    exact hℓ
  · intro h e; cases e with
    | ew ℓ =>
        rw [paramSheaf_ew_tgtMap, paramSheaf_ew_srcMap,
          evalMatrixBlock_eq_toEuclideanLinear, evalMatrixBlock_eq_toEuclideanLinear]
        exact h ℓ
    | ea _ => exact Subsingleton.elim _ _
    | ey => exact Subsingleton.elim _ _

private lemma coboundary_paramSheaf_ew {k : ℕ} (N : ReLUNetwork k) (σ : ActPattern N.widths)
    (x : ZeroCochain (vertexStalk N.widths)) (m : Fin (k + 1)) :
    ((paramSheaf x).coboundary (networkToParamCochain N σ)) (.ew m) =
      ((neuralSheaf N σ LinearMap.id).coboundary x) (.ew m) := by
  rw [Sheaf.coboundary_apply, paramSheaf_ew_tgtMap, paramSheaf_ew_srcMap]
  change evalMatrixBlock (x ((neuralGraph k).tgt (.ew m)))
      (networkToParamEntry N σ ((neuralGraph k).tgt (.ew m)) (.ew m) (Or.inr rfl)) -
    evalMatrixBlock (x ((neuralGraph k).src (.ew m)))
      (networkToParamEntry N σ ((neuralGraph k).src (.ew m)) (.ew m) (Or.inl rfl)) =
    ((neuralSheaf N σ LinearMap.id).coboundary x) (.ew m)
  dsimp only [networkToParamEntry]
  rw [dite_eq_right
      ((OrientedGraph.isLoopless_iff (neuralGraph k)).mp (neuralGraph_isLoopless k) (.ew m)),
    dite_eq_left rfl]
  have htgt : evalMatrixBlock (x ((neuralGraph k).tgt (.ew m)))
      (matrixToBlock (1 : Matrix (Fin (N.widths m.succ)) (Fin (N.widths m.succ)) ℝ)) =
      x (.vz m) := by
    ext i
    rw [evalMatrixBlock_apply]
    change ∑ j : Fin (N.widths m.succ),
      (matrixToBlock (1 : Matrix (Fin (N.widths m.succ)) (Fin (N.widths m.succ)) ℝ)).ofLp (i, j) *
        (x (.vz m)).ofLp j = (x (.vz m)).ofLp i
    simp [Matrix.one_apply]
  refine (congrArg (· - _) htgt).trans ?_
  induction m using Fin.cases with
  | zero =>
      rw [coboundary_neuralSheaf_ew_zero N σ LinearMap.id x]
      congr 1; ext i; rw [evalMatrixBlock_apply]
      let x0 : EuclideanSpace ℝ (Fin (N.widths (Fin.castSucc 0)) ⊕ Fin (N.widths (Fin.succ 0))) :=
        x .vx
      have hR : ((extWeightLinear (N.weights 0) (N.biases 0)) x0).ofLp i =
          ∑ j : Fin (N.widths (Fin.castSucc 0)) ⊕ Fin (N.widths (Fin.succ 0)),
            (extWeightMatrix (N.weights 0) (N.biases 0) i j) * x0.ofLp j := by
        rw [extWeightLinear_def, toEuclideanLinear_apply, Matrix.mulVec, dotProduct]
      exact hR.symm
  | succ j =>
      rw [coboundary_neuralSheaf_ew_succ N σ LinearMap.id x j]
      congr 1; ext i; rw [evalMatrixBlock_apply]
      let xj : EuclideanSpace ℝ (Fin (N.widths j.castSucc.succ) ⊕ Fin (N.widths j.succ.succ)) :=
        x (.va j)
      have hR : ((extWeightLinear (N.weights j.succ) (N.biases j.succ)) xj).ofLp i =
          ∑ s : Fin (N.widths j.castSucc.succ) ⊕ Fin (N.widths j.succ.succ),
            (extWeightMatrix (N.weights j.succ) (N.biases j.succ) i s) * xj.ofLp s := by
        rw [extWeightLinear_def, toEuclideanLinear_apply, Matrix.mulVec, dotProduct]; rfl
      exact hR.symm

/-- **Parameter-sheaf diffusion identity (`eq:structure-diffusion`)**: applying `Π_W` to the
parameter-sheaf Laplacian `(L_{ℋ^W} ρ)` at `ρ = paramsToParamCochain P σ` equals
the exact parameter gradient `trainableDeltaGrad x (F.coboundary x)` (`Π_W(L_{ℋ^W} ρ) = ∇_P Ψ`).
-/
theorem projParamTrainable_laplacian_networkToParamCochain {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (x : ZeroCochain (vertexStalk widths)) (σ : ActPattern widths) (P : TrainableParams widths) :
    projParamTrainable widths
        ((paramSheaf x).laplacian (paramsToParamCochain P σ)) =
      trainableDeltaGrad x ((neuralSheaf P.toReLUNetwork σ LinearMap.id).coboundary x) := by
  ext ℓ : 1
  have hcob_ew : ∀ m : Fin (k + 1),
      ((paramSheaf x).coboundary (paramsToParamCochain P σ)) (.ew m) =
        ((neuralSheaf P.toReLUNetwork σ LinearMap.id).coboundary x) (.ew m) :=
    coboundary_paramSheaf_ew P.toReLUNetwork σ x
  have hlap_entry : ∀ (m : Fin (k + 1)) (i : EdgeStalkIdx widths (.ew m))
      (j : VertexStalkIdx widths ((neuralGraph k).src (.ew m))),
      (((paramSheaf x).laplacian (paramsToParamCochain P σ)
          ((neuralGraph k).src (.ew m))) ⟨NeuralEdge.ew m, Or.inl rfl⟩).ofLp (i, j) =
        (-((neuralSheaf P.toReLUNetwork σ LinearMap.id).coboundary x) (.ew m)).ofLp i *
          (x ((neuralGraph k).src (.ew m))).ofLp j := by
    intro m i j
    let v := (neuralGraph k).src (.ew m)
    let rhs : OneCochain (ParamEdgeStalk widths) :=
      (paramSheaf x).coboundary (paramsToParamCochain P σ)
    have hsum : (∑ e : NeuralEdge k,
        (((paramSheaf x).tgtIncMap v e).adjoint (rhs e) -
          ((paramSheaf x).srcIncMap v e).adjoint (rhs e)))
        ⟨NeuralEdge.ew m, Or.inl rfl⟩ =
        (-((paramSheaf x).srcIncMap v (.ew m)).adjoint (rhs (.ew m)))
          ⟨NeuralEdge.ew m, Or.inl rfl⟩ := by
      have hterm : ∀ e : NeuralEdge k,
          ((((paramSheaf x).tgtIncMap v e).adjoint (rhs e) -
            ((paramSheaf x).srcIncMap v e).adjoint (rhs e)) ⟨NeuralEdge.ew m, Or.inl rfl⟩) =
          if e = .ew m then
            (-((paramSheaf x).srcIncMap v (.ew m)).adjoint (rhs (.ew m)))
              ⟨NeuralEdge.ew m, Or.inl rfl⟩
          else 0 := by
        intro e; cases e with
        | ea ℓ' => have hz : rhs (.ea ℓ') = 0 := Subsingleton.elim _ _; simp [hz]
        | ey => have hz : rhs .ey = 0 := Subsingleton.elim _ _; simp [hz]
        | ew m' =>
            by_cases hm' : m' = m
            · subst hm'
              rw [(paramSheaf x).tgtIncMap_of_ne ((OrientedGraph.isLoopless_iff (neuralGraph k)).mp
                  (neuralGraph_isLoopless k) (.ew m')).symm, map_zero, zero_apply, zero_sub]
              simp
            · have htgt : (neuralGraph k).tgt (.ew m') ≠ v := fun h ↦ by
                dsimp only [v] at h; induction m using Fin.cases <;> cases h
              rw [(paramSheaf x).tgtIncMap_of_ne htgt,
                (paramSheaf x).srcIncMap_of_ne (fun h ↦ hm' (neuralGraph_src_ew_injective k h))]
              simp [hm']
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single (NeuralEdge.ew m)]
      · exact (hterm (.ew m)).trans (ite_eq_left rfl)
      · intro e _ he; exact (hterm e).trans (ite_eq_right he)
      · intro h; exact absurd (Finset.mem_univ (NeuralEdge.ew m)) h
    have hproj_comp : (((evalMatrixBlock (x v)).comp
          (paramIncProj widths v (.ew m) (Or.inl rfl)).toLinearMap).toContinuousLinearMap) =
        (paramSheaf x).srcIncMap v (.ew m) := by
      rw [Sheaf.srcIncMap_def, dite_eq_left rfl]; ext u idx; rfl
    have hadj_eval : ∀ r : ParamEdgeStalk widths (.ew m),
        (((paramSheaf x).srcIncMap v (.ew m)).adjoint r) ⟨NeuralEdge.ew m, Or.inl rfl⟩ =
          (evalMatrixBlock (x v)).toContinuousLinearMap.adjoint r := by
      intro r; rw [← hproj_comp]; refine ext_inner_left ℝ fun u ↦ ?_
      let su : ParamVertexStalk widths v := WithLp.toLp 2 fun e ↦
        if h : e = ⟨NeuralEdge.ew m, Or.inl rfl⟩ then h ▸ u else 0
      have hl : inner ℝ u
          ((((evalMatrixBlock (x v)).comp
            (paramIncProj widths v (.ew m)
              (Or.inl rfl)).toLinearMap).toContinuousLinearMap.adjoint r)
            ⟨NeuralEdge.ew m, Or.inl rfl⟩) =
          inner ℝ su
            (((evalMatrixBlock (x v)).comp
              (paramIncProj widths v (.ew m)
                (Or.inl rfl)).toLinearMap).toContinuousLinearMap.adjoint r) := by
        conv_rhs => rw [PiLp.inner_apply]
        rw [Finset.sum_eq_single ⟨NeuralEdge.ew m, Or.inl rfl⟩]
        · simp [su]
        · intro e _ he; simp [su, he]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hl, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
      change inner ℝ (evalMatrixBlock (x v) (su ⟨NeuralEdge.ew m, Or.inl rfl⟩)) r =
        inner ℝ ((evalMatrixBlock (x v)).toContinuousLinearMap u) r
      simp [su]
    have hlap := (paramSheaf x).laplacian_apply (paramsToParamCochain P σ) v
    change (((paramSheaf x).laplacian (paramsToParamCochain P σ) v)
        ⟨NeuralEdge.ew m, Or.inl rfl⟩).ofLp (i, j) = _
    rw [hlap]
    change (((∑ e : NeuralEdge k,
        (((paramSheaf x).tgtIncMap v e).adjoint (rhs e) -
          ((paramSheaf x).srcIncMap v e).adjoint (rhs e)))
        ⟨NeuralEdge.ew m, Or.inl rfl⟩).ofLp (i, j)) = _
    rw [hsum, PiLp.neg_apply, PiLp.neg_apply, hadj_eval]
    change -(((evalMatrixBlock (x v)).toContinuousLinearMap.adjoint (rhs (.ew m))).ofLp (i, j)) = _
    rw [evalMatrixBlock_adjoint_apply, hcob_ew m]
    exact (neg_mul _ _).symm
  induction ℓ using Fin.cases with
  | zero =>
      rw [projParamTrainable, WithLp.ofLp_toLp]; dsimp only; rw [Fin.cases_zero]
      apply WithLp.ofLp_injective 2
      exact Prod.ext (by ext i k; exact hlap_entry 0 i (Sum.inl k))
        (PiLp.ext fun i ↦ hlap_entry 0 i (Sum.inr i))
  | succ j =>
      rw [projParamTrainable, WithLp.ofLp_toLp]; dsimp only; rw [Fin.cases_succ]
      apply WithLp.ofLp_injective 2
      exact Prod.ext (by ext i k; exact hlap_entry j.succ i (Sum.inl k))
        (PiLp.ext fun i ↦ hlap_entry j.succ i (Sum.inr i))

end ParameterSheaf

/-! ## 3. Non-Coercivity of `Ψ`, Regularization, and Reluctance Sheaves -/

section RegularizationAndReluctance

/-- **Non-coercivity of unregularized `Ψ`** (`sssec:regularization`, `subsec:timescale`):
for any network with at least one hidden layer (`1 ≤ k`) and positive first hidden width
(`0 < widths 1`), and any `M : ℝ`, there exist `(ω, P)` with `‖ω‖ ≥ M`, `‖P‖ ≥ M`, and
`jointTrainingEnergy xIn yTarget σ ω P = 0`. -/
theorem exists_large_norm_jointTrainingEnergy_eq_zero {k : ℕ} (hk : 1 ≤ k)
    {widths : Fin (k + 2) → ℕ} (hw1 : 0 < widths 1) (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) (M : ℝ) :
    ∃ (ω : ReducedFreeCoords widths) (P : TrainableParams widths),
      M ≤ ‖ω‖ ∧ M ≤ ‖P‖ ∧ jointTrainingEnergy xIn yTarget σ ω P = 0 := by
  let i₀ : Fin (widths 1) := ⟨0, hw1⟩
  let s : ℝ := max (|M| + 1) 1
  have hs_pos : 0 < s := by positivity
  let e0 : EuclideanSpace ℝ (Fin (widths 1)) := WithLp.toLp 2 (fun i ↦ if i = i₀ then 1 else 0)
  have he0_norm : ‖e0‖ = 1 := by
    refine sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp ?_
    rw [EuclideanSpace.norm_sq_eq]; simp [e0, Finset.sum_ite_eq']
  have hlast_ne : Fin.last k ≠ (0 : Fin (k + 1)) := by
    intro h; have h0 := congrArg Fin.val h; simp at h0; omega
  let z1 : EuclideanSpace ℝ (Fin (widths (Fin.succ 0))) := s • e0
  have hz1_norm : ‖z1‖ = s := by
    change ‖s • e0‖ = s
    rw [norm_smul, Real.norm_of_nonneg hs_pos.le, he0_norm, mul_one]
  let ωz : ∀ ℓ : Fin (k + 1), EuclideanSpace ℝ (Fin (widths ℓ.succ)) := fun ℓ ↦
    if h0 : ℓ = 0 then h0 ▸ z1
    else if hlast : ℓ = Fin.last k then
      (congrArg (fun idx ↦ EuclideanSpace ℝ (Fin (widths idx)))
        ((congrArg Fin.succ hlast).trans (Fin.succ_last k))).mpr yTarget
    else 0
  let ωa : ∀ ℓ : Fin k, EuclideanSpace ℝ (Fin (widths ℓ.castSucc.succ)) := fun ℓ ↦
    reluLinear (σ ℓ) (ωz ℓ.castSucc)
  let ω : ReducedFreeCoords widths := mkReducedFreeCoords ωz ωa
  let P : TrainableParams widths := WithLp.toLp 2 fun ℓ ↦ WithLp.toLp 2 (0, ωz ℓ)
  have hωz0 : ωz 0 = z1 := dite_eq_left rfl
  have hωz_last : ωz (Fin.last k) = (congrArg (fun idx ↦ EuclideanSpace ℝ (Fin (widths idx)))
      (Fin.succ_last k)).mpr yTarget := by
    dsimp only [ωz]
    rw [dite_eq_right hlast_ne, dite_eq_left rfl]
  refine ⟨ω, P, ?_, ?_, ?_⟩
  · have hnorm_ew0 : ‖ω (.rw 0)‖ = s := by
      rw [mkReducedFreeCoords_rw, hωz0, hz1_norm]
    have hle : s ≤ ‖ω‖ := hnorm_ew0 ▸ PiLp.norm_apply_le ω (.rw 0)
    exact (le_abs_self M).trans (by linarith [le_max_left (|M| + 1) (1 : ℝ)])
  · have hnorm_P0 : ‖P 0‖ = s := by
      refine sq_eq_sq₀ (norm_nonneg _) hs_pos.le |>.mp ?_
      rw [WithLp.prod_norm_sq_eq_of_L2, ← WithLp.ofLp_fst, ← WithLp.ofLp_snd]
      change ‖(0 : Matrix (Fin (widths (Fin.succ 0))) (Fin (widths 0)) ℝ)‖ ^ 2 +
        ‖ωz 0‖ ^ 2 = s ^ 2
      rw [hωz0, hz1_norm, norm_zero, zero_pow two_ne_zero, zero_add]
    have hle : s ≤ ‖P‖ := hnorm_P0 ▸ PiLp.norm_apply_le P 0
    exact (le_abs_self M).trans (by linarith [le_max_left (|M| + 1) (1 : ℝ)])
  · rw [jointTrainingEnergy_split]
    have hw_zero : ∀ ℓ : Fin (k + 1),
        extWeightLinear (P ℓ).ofLp.1 (P ℓ).ofLp.2
          (extVec (layerActIn xIn ω ℓ) (onesVec (widths ℓ.succ))) - ω (.rw ℓ) = 0 := fun ℓ ↦ by
      simp [P, ω, extWeightLinear_extVec_ones]
    have ha_zero : ∀ ℓ : Fin k, ω (.ra ℓ) - reluLinear (σ ℓ) (ω (.rw ℓ.castSucc)) = 0 :=
      fun ℓ ↦ by simp [ω, ωa]
    have hy_zero : yTarget - (show EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))) from
        ω (.rw (Fin.last k))) = 0 := by
      have hcast : (show EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))) from
          ω (.rw (Fin.last k))) = yTarget := by
        rw [mkReducedFreeCoords_rw, hωz_last]
        exact Equiv.symm_apply_apply (Equiv.cast (congrArg (fun idx ↦
          EuclideanSpace ℝ (Fin (widths idx))) (Fin.succ_last k))) yTarget
      rw [hcast, sub_self]
    simp_rw [hw_zero, ha_zero, hy_zero]
    simp

end RegularizationAndReluctance

end Papers.arxiv_2603_14831
