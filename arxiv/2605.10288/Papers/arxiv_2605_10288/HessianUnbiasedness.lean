module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Hengrui Zhang, Boao Kong, Engao Zhang, and Kun Yuan, "BROS: Bias-Corrected Randomized
   Subspaces for Memory-Efficient Single-Loop Bilevel Optimization", arXiv:2605.10288 (v2),
   https://arxiv.org/abs/2605.10288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2605_10288.ProbeCorrection

/-!
# Deterministic Projected-Hessian Moments and Multilayer HVP Unbiasedness

Formalizes blockwise representations of multilayer Hessian operators on `MatrixBlockSpace`,
partial-transpose (`hessSelfSharp`, `projHessSelfSharp`) and trace-matrix (`hessTraceMatrix`,
`projTraceMatrix`) nuisance operators, the deterministic projected Hessian operator `detProjHess`,
off-diagonal and self-layer Weingarten expectation identities for `maskedLiftedHVP`, conditional and
total Haar-and-Rademacher bi-probe expectations of `corrTermC` and `corrTermBSharp`, and exact
first-moment unbiasedness of both `diagCorrHVPBlock` and the assembled multilayer estimator
`multilayerCorrHVP` from *BROS: Bias-Corrected Randomized Subspaces for Memory-Efficient Single-Loop
Bilevel Optimization* (`arXiv:2605.10288v2`).

## Main declarations

* `hessBlock`, `hessColMatrix`, `hessSelfSharp`, `hessTraceMatrix`, `projTraceMatrix`,
  `projHessSelfSharp`, `detProjHess`: blockwise Hessian decomposition, column-to-column block
  matrices, self-layer partial-transpose and trace operators, and deterministic projected Hessians.
* `integral_haarLayerMeasure_maskedLiftedHVP_offDiag`,
  `integral_haarLayerMeasure_maskedLiftedHVP_diag`: off-diagonal unbiasedness and self-layer
  fourth-moment Weingarten expansion for `maskedLiftedHVP`.
* `integral_rademacher_corrTermC_self`, `integral_haar_rademacher_corrTermC`,
  `integral_rademacher_corrTermBSharp_self`, `integral_haar_rademacher_corrTermBSharp`: conditional
  bi-probe and total Haar-and-probe expectations of the trace and transpose nuisance estimators.
* `integral_haar_rademacher_diagCorrHVPBlock`, `integral_haar_rademacher_multilayerCorrHVP`: exact
  diagonal-block and full multilayer unbiasedness of the Rademacher bi-probe corrected HVP
  estimator for self-adjoint Hessians with $2 \le r_\ell \le m_\ell$.

## Source correspondence

* Lemma 4 Steps 1–3 ↔ `hessBlock`,
  `hessColMatrix`, `hessSelfSharp`, `hessTraceMatrix`, `projTraceMatrix`, `projHessSelfSharp`,
  `detProjHess`, `integral_haarLayerMeasure_maskedLiftedHVP_offDiag`,
  `integral_haarLayerMeasure_maskedLiftedHVP_diag`, `integral_rademacher_corrTermC_self`,
  `integral_haar_rademacher_corrTermC`, `integral_rademacher_corrTermBSharp_self`,
  `integral_haar_rademacher_corrTermBSharp`, `integral_haar_rademacher_diagCorrHVPBlock`,
  `integral_haar_rademacher_multilayerCorrHVP`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2605_10288

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### Blockwise Hessian Representations and Deterministic Projected-Hessian Moments

Source: Lemma 4 Steps 1–3. -/

section DeterministicMoments
variable {L : ℕ} {m r n : Fin L → ℕ}

/-- $(\ell, t)$-block operator $H_{\ell t} : \mathbb{R}^{m_t \times n_t} \to_L
\mathbb{R}^{m_\ell \times n_\ell}$ of a multilayer Hessian $H$. -/
@[expose] def hessBlock (H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n) (ℓ t : Fin L) :
    Matrix (Fin (m t)) (Fin (n t)) ℝ →L[ℝ] Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ :=
  (blockExtract ℓ).comp (H.comp (blockInsert t))

@[simp, grind =] theorem hessBlock_apply (H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n)
    (ℓ t : Fin L) (U : Matrix (Fin (m t)) (Fin (n t)) ℝ) :
    hessBlock H ℓ t U = (H (blockInsert t U)) ℓ := rfl

/-- Blockwise decomposition $(H[\boldsymbol{Z}])_\ell = \sum_{t=1}^L H_{\ell t}[Z_t]$. -/
theorem hessBlock_sum_eq_apply (H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n)
    (Z : MatrixBlockSpace m n) (ℓ : Fin L) :
    (∑ t : Fin L, hessBlock H ℓ t (Z t)) = (H Z) ℓ := by
  calc
    (∑ t : Fin L, hessBlock H ℓ t (Z t))
      = blockExtract ℓ (H (∑ t : Fin L, blockInsert t (Z t))) := by
          rw [map_sum, map_sum]; rfl
    _ = (H Z) ℓ := by rw [sum_blockInsert_apply]; rfl

/-- Column-to-column block matrix $H_{i j}^{\ell t} \in \mathbb{R}^{m_\ell \times m_t}$
representing the action of $H_{\ell t}$ from column $j$ of block $t$ to column $i$ of block
$\ell$. -/
@[expose] def hessColMatrix (H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n) (ℓ t : Fin L)
    (i : Fin (n ℓ)) (j : Fin (n t)) : Matrix (Fin (m ℓ)) (Fin (m t)) ℝ :=
  Matrix.of fun a b ↦ hessBlock H ℓ t (Matrix.single b j 1) a i

@[simp, grind =] theorem hessColMatrix_apply (H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n)
    (ℓ t : Fin L) (i : Fin (n ℓ)) (j : Fin (n t)) (a : Fin (m ℓ)) (b : Fin (m t)) :
    hessColMatrix H ℓ t i j a b = hessBlock H ℓ t (Matrix.single b j 1) a i := rfl

private theorem matrix_eq_sum_single {p q : ℕ} (U : Matrix (Fin p) (Fin q) ℝ) :
    U = ∑ b : Fin p, ∑ j : Fin q, U b j • Matrix.single b j (1 : ℝ) := by
  ext a i
  simp [Matrix.sum_apply, Matrix.single, ite_and]

/-- Columnwise representation
$(H_{\ell t}[U])_{a, i} = \sum_j (H_{i j}^{\ell t} u_{\cdot, j})_a$. -/
theorem hessBlock_apply_entry (H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n)
    (ℓ t : Fin L) (U : Matrix (Fin (m t)) (Fin (n t)) ℝ) (a : Fin (m ℓ)) (i : Fin (n ℓ)) :
    hessBlock H ℓ t U a i =
      ∑ j : Fin (n t), (hessColMatrix H ℓ t i j).mulVec (fun b ↦ U b j) a := by
  conv_lhs => rw [matrix_eq_sum_single U]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, hessColMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ mul_comm _ _

/-- Self-adjointness of $H$ on `MatrixBlockSpace m n` implies $H_{j i}^{t \ell} =
(H_{i j}^{\ell t})^\top$. -/
theorem hessColMatrix_transpose_of_selfAdjoint
    {H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n}
    (hSA : ∀ U V : MatrixBlockSpace m n, ⟪H U, V⟫ = ⟪U, H V⟫)
    (ℓ t : Fin L) (i : Fin (n ℓ)) (j : Fin (n t)) :
    hessColMatrix H t ℓ j i = (hessColMatrix H ℓ t i j)ᵀ := by
  ext b a
  have h := hSA (blockInsert t (Matrix.single b j 1)) (blockInsert ℓ (Matrix.single a i 1))
  rw [inner_blockInsert_right, inner_blockInsert_left] at h
  have hlhs : ⟪(H (blockInsert t (Matrix.single b j 1))) ℓ, Matrix.single a i 1⟫ =
      hessColMatrix H ℓ t i j a b := by
    rw [show ⟪(H (blockInsert t (Matrix.single b j 1))) ℓ, Matrix.single a i 1⟫ =
        ∑ a' : Fin (m ℓ), ∑ i' : Fin (n ℓ),
          hessBlock H ℓ t (Matrix.single b j 1) a' i' * (Matrix.single a i (1 : ℝ)) a' i' from
      Matrix.frobenius_real_inner_eq_sum_mul _ _]
    simp [Matrix.single, ite_and]
  have hrhs : ⟪Matrix.single b j 1, (H (blockInsert ℓ (Matrix.single a i 1))) t⟫ =
      hessColMatrix H t ℓ j i b a := by
    rw [show ⟪Matrix.single b j 1, (H (blockInsert ℓ (Matrix.single a i 1))) t⟫ =
        ∑ b' : Fin (m t), ∑ j' : Fin (n t),
          (Matrix.single b j (1 : ℝ)) b' j' * hessBlock H t ℓ (Matrix.single a i 1) b' j' from
      Matrix.frobenius_real_inner_eq_sum_mul _ _]
    simp [Matrix.single, ite_and]
  rw [hlhs, hrhs] at h
  exact h.symm

/-- Self-layer partial-transpose operator $(H_{tt}^\sharp[Z_t])_{:, i} :=
\sum_j (H_{i j}^{tt})^\top (Z_t)_{:, j}$. -/
@[expose] def hessSelfSharp (H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n) (t : Fin L)
    (Z_t : Matrix (Fin (m t)) (Fin (n t)) ℝ) : Matrix (Fin (m t)) (Fin (n t)) ℝ :=
  Matrix.of fun a i ↦
    ∑ j : Fin (n t), (hessColMatrix H t t i j)ᵀ.mulVec (fun b ↦ Z_t b j) a

@[simp, grind =] theorem hessSelfSharp_apply (H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n)
    (t : Fin L) (Z_t : Matrix (Fin (m t)) (Fin (n t)) ℝ) (a : Fin (m t)) (i : Fin (n t)) :
    hessSelfSharp H t Z_t a i =
      ∑ j : Fin (n t), (hessColMatrix H t t i j)ᵀ.mulVec (fun b ↦ Z_t b j) a := rfl

/-- Self-layer trace matrix $(T_t)_{i j} := \mathrm{tr}(H_{i j}^{tt})$. -/
@[expose] def hessTraceMatrix (H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n) (t : Fin L) :
    Matrix (Fin (n t)) (Fin (n t)) ℝ :=
  Matrix.of fun i j ↦ (hessColMatrix H t t i j).trace

@[simp, grind =] theorem hessTraceMatrix_apply (H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n)
    (t : Fin L) (i j : Fin (n t)) :
    hessTraceMatrix H t i j = (hessColMatrix H t t i j).trace := rfl

/-- For self-adjoint $H$, `hessTraceMatrix H t` is symmetric. -/
theorem hessTraceMatrix_transpose_of_selfAdjoint
    {H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n}
    (hSA : ∀ U V : MatrixBlockSpace m n, ⟪H U, V⟫ = ⟪U, H V⟫) (t : Fin L) :
    (hessTraceMatrix H t)ᵀ = hessTraceMatrix H t := by
  ext i j
  simp [hessColMatrix_transpose_of_selfAdjoint hSA t t i j]

/-- Projected self-layer trace matrix $(\tilde{T}_t)_{i j} :=
\mathrm{tr}(P_t^\top H_{i j}^{tt} P_t)$. -/
@[expose] def projTraceMatrix (P : LayerProjector m r)
    (H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n) (t : Fin L) :
    Matrix (Fin (n t)) (Fin (n t)) ℝ :=
  Matrix.of fun i j ↦ ((P t)ᵀ * hessColMatrix H t t i j * P t).trace

@[simp, grind =] theorem projTraceMatrix_apply (P : LayerProjector m r)
    (H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n) (t : Fin L) (i j : Fin (n t)) :
    projTraceMatrix P H t i j = ((P t)ᵀ * hessColMatrix H t t i j * P t).trace := rfl

/-- Projected self-layer partial-transpose operator
$(\bar{H}_{tt}^\sharp[W_t])_{:, i} := \sum_j (P_t^\top H_{i j}^{tt} P_t)^\top (W_t)_{:, j}$. -/
@[expose] def projHessSelfSharp (P : LayerProjector m r)
    (H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n) (t : Fin L)
    (W_t : Matrix (Fin (r t)) (Fin (n t)) ℝ) : Matrix (Fin (r t)) (Fin (n t)) ℝ :=
  Matrix.of fun k i ↦
    ∑ j : Fin (n t), ((P t)ᵀ * hessColMatrix H t t i j * P t)ᵀ.mulVec (fun k' ↦ W_t k' j) k

@[simp, grind =] theorem projHessSelfSharp_apply (P : LayerProjector m r)
    (H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n) (t : Fin L)
    (W_t : Matrix (Fin (r t)) (Fin (n t)) ℝ) (k : Fin (r t)) (i : Fin (n t)) :
    projHessSelfSharp P H t W_t k i =
      ∑ j : Fin (n t),
        ((P t)ᵀ * hessColMatrix H t t i j * P t)ᵀ.mulVec (fun k' ↦ W_t k' j) k := rfl

/-- Deterministic projected Hessian operator $\bar{\mathcal{H}} := \boldsymbol{P}^\top H
\boldsymbol{P}$ on `MatrixBlockSpace r n`. -/
@[expose] def detProjHess (P : LayerProjector m r)
    (H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n) :
    MatrixBlockSpace r n →L[ℝ] MatrixBlockSpace r n :=
  (projCompress P).comp (H.comp (projLift P))

@[simp, grind =] theorem detProjHess_apply (P : LayerProjector m r)
    (H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n) (W : MatrixBlockSpace r n) :
    detProjHess P H W = projCompress P (H (projLift P W)) := rfl

private theorem projLift_blockInsert (P : LayerProjector m r) (t : Fin L)
    (W : Matrix (Fin (r t)) (Fin (n t)) ℝ) :
    projLift P (blockInsert t W) = blockInsert t (P t * W) := by
  apply PiLp.ext; intro ℓ
  by_cases h : ℓ = t
  · subst h; simp
  · simp [blockInsert_apply_of_ne h]

private theorem mul_col_eq_mulVec {p q k : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin k) ℝ) (j : Fin k) :
    (fun b : Fin p ↦ (A * B) b j) = A.mulVec (fun c ↦ B c j) := by
  ext b; rfl

private theorem detProjHess_blockInsert_apply_entry (P : LayerProjector m r)
    (H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n) (t ℓ : Fin L)
    (W : Matrix (Fin (r t)) (Fin (n t)) ℝ) (k : Fin (r ℓ)) (i : Fin (n ℓ)) :
    (detProjHess P H (blockInsert t W)) ℓ k i =
      ∑ j : Fin (n t), ((P ℓ)ᵀ * hessColMatrix H ℓ t i j * P t).mulVec (fun k' ↦ W k' j) k := by
  have h1 : (detProjHess P H (blockInsert t W)) ℓ = (P ℓ)ᵀ * hessBlock H ℓ t (P t * W) := by
    simp [detProjHess_apply, projLift_blockInsert]
  rw [h1, Matrix.mul_apply]
  simp_rw [hessBlock_apply_entry, mul_col_eq_mulVec (P t) W, Matrix.mulVec_mulVec,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ((P ℓ)ᵀ.mulVec ((hessColMatrix H ℓ t i j * P t).mulVec (fun k' ↦ W k' j))) k = _
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]

private theorem maskedLiftedHVP_detProjHess_entry (P : LayerProjector m r)
    (H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n) (Z : MatrixBlockSpace m n)
    (t ℓ : Fin L) (a : Fin (m ℓ)) (i : Fin (n ℓ)) :
    maskedLiftedHVP P Z (detProjHess P H) t ℓ a i =
      ∑ j : Fin (n t),
        ((P ℓ * (P ℓ)ᵀ) * hessColMatrix H ℓ t i j * (P t * (P t)ᵀ)).mulVec
          (fun b ↦ Z t b j) a := by
  have h1 : maskedLiftedHVP P Z (detProjHess P H) t ℓ =
      (P ℓ * (P ℓ)ᵀ) * hessBlock H ℓ t ((P t * (P t)ᵀ) * Z t) := by
    simp [maskedLiftedHVP_def, detProjHess_apply, projLift_blockInsert, Matrix.mul_assoc]
  rw [h1, Matrix.mul_apply]
  simp_rw [hessBlock_apply_entry, mul_col_eq_mulVec (P t * (P t)ᵀ) (Z t), Matrix.mulVec_mulVec,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ((P ℓ * (P ℓ)ᵀ).mulVec
    ((hessColMatrix H ℓ t i j * (P t * (P t)ᵀ)).mulVec (fun b ↦ Z t b j))) a = _
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]

private lemma continuous_maskedLiftedHVP_layerProj
    (H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n)
    (Z : MatrixBlockSpace m n) (t ℓ : Fin L) :
    Continuous fun P : LayerProjector m r ↦ maskedLiftedHVP P Z (detProjHess P H) t ℓ := by
  have h2 : Continuous fun P : LayerProjector m r ↦
      projLift P (blockInsert t ((P t)ᵀ * Z t)) := by
    simp_rw [projLift_blockInsert]
    exact (blockInsert t).continuous.comp
      ((continuous_apply t).matrix_mul
        ((continuous_apply t).matrix_transpose.matrix_mul continuous_const))
  exact (continuous_apply ℓ).matrix_mul
    ((continuous_apply ℓ).matrix_transpose.matrix_mul
      ((PiLp.continuous_apply 2 _ ℓ).comp (H.continuous.comp h2)))

private lemma continuous_maskedLiftedHVP_scaledHaarLayerProj
    (hr : ∀ i, r i ≤ m i) (H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n)
    (Z : MatrixBlockSpace m n) (t ℓ : Fin L) :
    Continuous fun O : ∀ i : Fin L, Matrix.orthogonalGroup (Fin (m i)) ℝ ↦
      maskedLiftedHVP (scaledHaarLayerProj hr O) Z
        (detProjHess (scaledHaarLayerProj hr O) H) t ℓ :=
  (continuous_maskedLiftedHVP_layerProj H Z t ℓ).comp (continuous_scaledHaarLayerProj hr)

/-- Off-diagonal masked lifted HVP unbiasedness: for $\ell \ne t$ and $0 < r_i \le m_i$,
$\mathbb{E}[\bar{A}_\ell^{(t)}] = H_{\ell t}[Z_t]$ under `haarLayerMeasure m`. -/
theorem integral_haarLayerMeasure_maskedLiftedHVP_offDiag
    (hr0 : ∀ i, 0 < r i) (hr : ∀ i, r i ≤ m i)
    (H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n) (Z : MatrixBlockSpace m n)
    {ℓ t : Fin L} (hne : ℓ ≠ t) :
    ∫ O, maskedLiftedHVP (scaledHaarLayerProj hr O) Z
      (detProjHess (scaledHaarLayerProj hr O) H) t ℓ ∂haarLayerMeasure m =
      hessBlock H ℓ t (Z t) := by
  have hcont := continuous_maskedLiftedHVP_scaledHaarLayerProj hr H Z t ℓ
  ext a i
  rw [eval_integral_matrix (integrable_of_continuous_on_compact hcont)]
  simp only [maskedLiftedHVP_detProjHess_entry, scaledHaarLayerProj_apply, ← liftedHaarProj_def]
  rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_of_continuous_on_compact (by fun_prop),
    hessBlock_apply_entry]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  rw [integral_finsetSum Finset.univ fun b _ ↦ integrable_of_continuous_on_compact (by fun_prop)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_mul_const]
  have hoff := congr_arg (fun M ↦ M a b)
    (integral_haarLayerMeasure_offDiag_mul hr0 hr hne (hessColMatrix H ℓ t i j))
  rw [eval_integral_matrix (integrable_of_continuous_on_compact (by fun_prop))] at hoff
  simpa using congr_arg (· * Z t b j) hoff

/-- Self-layer masked lifted HVP Weingarten identity: for self-adjoint $H$ and
$2 \le r_t \le m_t$,
$\mathbb{E}[\bar{A}_t^{(t)}] = (a_t - b_t) H_{tt}[Z_t] + b_t H_{tt}^\sharp[Z_t] + b_t Z_t T_t$. -/
theorem integral_haarLayerMeasure_maskedLiftedHVP_diag
    (hr : ∀ i, r i ≤ m i) {H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n}
    (hSA : ∀ U V : MatrixBlockSpace m n, ⟪H U, V⟫ = ⟪U, H V⟫) (Z : MatrixBlockSpace m n)
    (t : Fin L) (hr2 : 2 ≤ r t) :
    ∫ O, maskedLiftedHVP (scaledHaarLayerProj hr O) Z
      (detProjHess (scaledHaarLayerProj hr O) H) t t ∂haarLayerMeasure m =
      (weingartenA (m t) (r t) - weingartenB (m t) (r t)) • hessBlock H t t (Z t) +
        weingartenB (m t) (r t) • hessSelfSharp H t (Z t) +
        weingartenB (m t) (r t) • (Z t * hessTraceMatrix H t) := by
  have hcont := continuous_maskedLiftedHVP_scaledHaarLayerProj hr H Z t t
  ext a i
  rw [eval_integral_matrix (integrable_of_continuous_on_compact hcont)]
  simp only [maskedLiftedHVP_detProjHess_entry, scaledHaarLayerProj_apply, ← liftedHaarProj_def]
  rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_of_continuous_on_compact (by fun_prop)]
  have hterm : ∀ j : Fin (n t),
      ∫ O, (liftedHaarProj (hr t) (O t) * hessColMatrix H t t i j *
          liftedHaarProj (hr t) (O t)).mulVec (fun b ↦ Z t b j) a ∂haarLayerMeasure m =
        (weingartenA (m t) (r t) - weingartenB (m t) (r t)) *
            (hessColMatrix H t t i j).mulVec (fun b ↦ Z t b j) a +
          weingartenB (m t) (r t) *
            (hessColMatrix H t t i j)ᵀ.mulVec (fun b ↦ Z t b j) a +
          weingartenB (m t) (r t) * (Z t a j * hessTraceMatrix H t j i) := fun j ↦ by
    simp only [Matrix.mulVec, dotProduct]
    rw [integral_finsetSum Finset.univ fun b _ ↦ integrable_of_continuous_on_compact (by fun_prop)]
    have hdiag := integral_haarLayerMeasure_diag_mul t hr2 (hr t) (hessColMatrix H t t i j)
    have hb : ∀ b : Fin (m t),
        ∫ O, (liftedHaarProj (hr t) (O t) * hessColMatrix H t t i j *
            liftedHaarProj (hr t) (O t)) a b * Z t b j ∂haarLayerMeasure m =
          ((weingartenA (m t) (r t) - weingartenB (m t) (r t)) * hessColMatrix H t t i j a b +
            weingartenB (m t) (r t) * (hessColMatrix H t t i j)ᵀ a b +
            weingartenB (m t) (r t) * (hessColMatrix H t t i j).trace *
              (1 : Matrix (Fin (m t)) (Fin (m t)) ℝ) a b) * Z t b j := fun b ↦ by
      rw [integral_mul_const]
      have hab := congr_arg (fun M ↦ M a b) hdiag
      rw [eval_integral_matrix (integrable_of_continuous_on_compact (by fun_prop))] at hab
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hab
      rw [hab]
    simp_rw [hb, add_mul]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsymm : (hessColMatrix H t t i j).trace = hessTraceMatrix H t j i := by
      have ht := congr_fun (congr_fun (hessTraceMatrix_transpose_of_selfAdjoint hSA t) i) j
      simpa using ht.symm
    have htr : (∑ b : Fin (m t), weingartenB (m t) (r t) * (hessColMatrix H t t i j).trace *
        (1 : Matrix (Fin (m t)) (Fin (m t)) ℝ) a b * Z t b j) =
        weingartenB (m t) (r t) * (Z t a j * hessTraceMatrix H t j i) := by
      rw [hsymm]; simp [Matrix.one_apply, mul_assoc, mul_left_comm, mul_comm]
    rw [htr]
    simp [Finset.mul_sum, mul_assoc]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← hessBlock_apply_entry, ← hessSelfSharp_apply]
  simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]

/-- Single-layer bi-probe expectation of `corrTermC` conditioned on $P$:
$\mathbb{E}_{u_t, \xi_t}[\widehat{C}_t^{\mathrm{self}}] = Z_t \tilde{T}_t$. -/
theorem integral_rademacher_corrTermC_self (P : LayerProjector m r)
    (H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n) (Z : MatrixBlockSpace m n) (t : Fin L) :
    ∫ uv, corrTermC (Z t)
      ((detProjHess P H (blockInsert t
        (Matrix.vecMulVec (rademacherSignVec uv.2) (rademacherSignVec uv.1)))) t)
      (rademacherSignVec uv.1) (rademacherSignVec uv.2)
      ∂((rademacherVecMeasure (n t)).prod (rademacherVecMeasure (r t))) =
      Z t * projTraceMatrix P H t := by
  have houter : ∫ uv, Matrix.vecMulVec
      (((detProjHess P H (blockInsert t
        (Matrix.vecMulVec (rademacherSignVec uv.2) (rademacherSignVec uv.1)))) t)ᵀ.mulVec
          (rademacherSignVec uv.2))
      (rademacherSignVec uv.1)
      ∂((rademacherVecMeasure (n t)).prod (rademacherVecMeasure (r t))) =
      projTraceMatrix P H t := by
    ext j' i
    rw [eval_integral_matrix Integrable.of_finite]
    simp only [Matrix.vecMulVec_apply, projTraceMatrix_apply]
    let A := fun j : Fin (n t) ↦ (P t)ᵀ * hessColMatrix H t t j' j * P t
    have hpt : ∀ uv : (Fin (n t) → Bool) × (Fin (r t) → Bool),
        ((detProjHess P H (blockInsert t
          (Matrix.vecMulVec (rademacherSignVec uv.2) (rademacherSignVec uv.1)))) t)ᵀ.mulVec
            (rademacherSignVec uv.2) j' * rademacherSignVec uv.1 i =
          ∑ j : Fin (n t), (rademacherSignVec uv.1 j * rademacherSignVec uv.1 i) *
            ∑ k : Fin (r t), ∑ k' : Fin (r t),
              A j k k' * (rademacherSignVec uv.2 k' * rademacherSignVec uv.2 k) := fun uv ↦ by
      change (∑ k : Fin (r t),
          (detProjHess P H (blockInsert t
            (Matrix.vecMulVec (rademacherSignVec uv.2) (rademacherSignVec uv.1)))) t k j' *
            rademacherSignVec uv.2 k) * rademacherSignVec uv.1 i = _
      simp_rw [detProjHess_blockInsert_apply_entry, Matrix.vecMulVec_apply]
      change (∑ k : Fin (r t),
          (∑ j : Fin (n t), ∑ k' : Fin (r t),
            A j k k' * (rademacherSignVec uv.2 k' * rademacherSignVec uv.1 j)) *
            rademacherSignVec uv.2 k) * rademacherSignVec uv.1 i = _
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k' _ ↦ by ring
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    have hj : ∀ j : Fin (n t),
        ∫ uv, (rademacherSignVec uv.1 j * rademacherSignVec uv.1 i) *
          (∑ k : Fin (r t), ∑ k' : Fin (r t),
            A j k k' * (rademacherSignVec uv.2 k' * rademacherSignVec uv.2 k))
          ∂((rademacherVecMeasure (n t)).prod (rademacherVecMeasure (r t))) =
          if j = i then (A j).trace else 0 := fun j ↦ by
      rw [integral_prod_mul (f := fun u ↦ rademacherSignVec u j * rademacherSignVec u i)
        (g := fun ξ ↦ ∑ k : Fin (r t), ∑ k' : Fin (r t),
          A j k k' * (rademacherSignVec ξ k' * rademacherSignVec ξ k)),
        integral_rademacherSignVec_mul]
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte, one_mul]
        rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
        have hk : ∀ k : Fin (r t),
            ∫ s, (∑ k' : Fin (r t), A j k k' *
              (rademacherSignVec s k' * rademacherSignVec s k)) ∂rademacherVecMeasure (r t) =
              A j k k := fun k ↦ by
          rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
          have hk' : ∀ k' : Fin (r t),
              ∫ s, A j k k' * (rademacherSignVec s k' * rademacherSignVec s k)
                ∂rademacherVecMeasure (r t) =
                if k' = k then A j k k' else 0 := fun k' ↦ by
            rw [integral_const_mul, integral_rademacherSignVec_mul, mul_ite, mul_one, mul_zero]
          simp_rw [hk']
          simp
        simp_rw [hk]
        rfl
      · simp [hji]
    simp_rw [hj]
    simp [A]
  have hmul := (matrixMulLeftCLM (Z t)).integral_comp_comm
    (μ := (rademacherVecMeasure (n t)).prod (rademacherVecMeasure (r t)))
    (φ := fun uv ↦ Matrix.vecMulVec
      (((detProjHess P H (blockInsert t
        (Matrix.vecMulVec (rademacherSignVec uv.2) (rademacherSignVec uv.1)))) t)ᵀ.mulVec
          (rademacherSignVec uv.2)) (rademacherSignVec uv.1)) Integrable.of_finite
  refine hmul.trans ?_
  rw [houter]; rfl

/-- Total Haar-and-probe expectation of `corrTermC` on the global probe: for $0 < r_t \le m_t$,
$\mathbb{E}[\widehat{C}_t] = Z_t T_t$. -/
theorem integral_haar_rademacher_corrTermC {t : Fin L} (hr0 : 0 < r t) (hr : ∀ i, r i ≤ m i)
    (H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n) (Z : MatrixBlockSpace m n) :
    ∫ O, (∫ p, corrTermC (Z t)
        ((detProjHess (scaledHaarLayerProj hr O) H
          (globalProbeBlock (layerProbeU p) (layerProbeXi p))) t)
        (layerProbeU p t) (layerProbeXi p t) ∂layerBiProbeMeasure r n) ∂haarLayerMeasure m =
      Z t * hessTraceMatrix H t := by
  have hstep1 : ∀ O,
      ∫ p, corrTermC (Z t)
          ((detProjHess (scaledHaarLayerProj hr O) H
            (globalProbeBlock (layerProbeU p) (layerProbeXi p))) t)
          (layerProbeU p t) (layerProbeXi p t) ∂layerBiProbeMeasure r n =
        Z t * projTraceMatrix (scaledHaarLayerProj hr O) H t := fun O ↦ by
    set P := scaledHaarLayerProj hr O
    simp_rw [globalProbeBlock_apply_eq_self_add_cross (detProjHess P H) _ _ t, corrTermC_add]
    rw [integral_add Integrable.of_finite Integrable.of_finite]
    have h0 : ∫ p, corrTermC (Z t)
        (probeOutCross (detProjHess P H) (layerProbeU p) (layerProbeXi p) t)
        (layerProbeU p t) (layerProbeXi p t) ∂layerBiProbeMeasure r n = 0 := by
      have hmul := (matrixMulLeftCLM (Z t)).integral_comp_comm (μ := layerBiProbeMeasure r n)
        (φ := fun p ↦ Matrix.vecMulVec
          (probeVecVCross (detProjHess P H) (layerProbeU p) (layerProbeXi p) t)
          (layerProbeU p t)) Integrable.of_finite
      refine hmul.trans ?_
      rw [integral_layerBiProbeMeasure_cross_trace_eq_zero (detProjHess P H) t]
      exact Matrix.mul_zero (Z t)
    rw [h0, add_zero]
    have hmp := measurePreserving_eval_layerBiProbeMeasure r n t
    have hpush := integral_comp_measurePreserving_finite hmp
      (fun uv : (Fin (n t) → Bool) × (Fin (r t) → Bool) ↦
        corrTermC (Z t) ((detProjHess P H (blockInsert t
          (Matrix.vecMulVec (rademacherSignVec uv.2) (rademacherSignVec uv.1)))) t)
          (rademacherSignVec uv.1) (rademacherSignVec uv.2))
    rw [← integral_rademacher_corrTermC_self P H Z t, ← hpush]
    rfl
  simp_rw [hstep1]
  have hcontZ : Continuous fun O : ∀ i : Fin L, Matrix.orthogonalGroup (Fin (m i)) ℝ ↦
      projTraceMatrix (scaledHaarLayerProj hr O) H t := by
    have hP : Continuous fun P : LayerProjector m r ↦ projTraceMatrix P H t := by
      unfold projTraceMatrix
      refine continuous_matrix fun i j ↦ ?_
      simp only [Matrix.of_apply, Matrix.trace, Matrix.diag_apply]
      fun_prop
    exact hP.comp (continuous_scaledHaarLayerProj hr)
  have htr : ∫ O, projTraceMatrix (scaledHaarLayerProj hr O) H t ∂haarLayerMeasure m =
      hessTraceMatrix H t := by
    ext i j
    rw [eval_integral_matrix (integrable_of_continuous_on_compact hcontZ)]
    simp only [projTraceMatrix_apply, hessTraceMatrix_apply, scaledHaarLayerProj_apply]
    have hcyc : ∀ O : ∀ i' : Fin L, Matrix.orthogonalGroup (Fin (m i')) ℝ,
        ((scaledHaarProj (hr t) (O t))ᵀ * hessColMatrix H t t i j *
          scaledHaarProj (hr t) (O t)).trace =
          (liftedHaarProj (hr t) (O t) * hessColMatrix H t t i j).trace := fun O ↦ by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, liftedHaarProj_def]
    simp_rw [hcyc, Matrix.trace, Matrix.diag_apply]
    rw [integral_finsetSum Finset.univ fun a _ ↦ integrable_of_continuous_on_compact (by fun_prop)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_haarLayerMeasure_eval t
      (F := fun O_t ↦ (liftedHaarProj (hr t) O_t * hessColMatrix H t t i j) a a) (by fun_prop)]
    have hm := congr_arg (fun M ↦ M a a)
      (integral_liftedHaarProj_mul hr0 (hr t) (hessColMatrix H t t i j))
    rw [eval_integral_matrix (integrable_of_continuous_on_compact (by fun_prop))] at hm
    exact hm
  have hmul := (matrixMulLeftCLM (Z t)).integral_comp_comm (μ := haarLayerMeasure m)
    (integrable_of_continuous_on_compact hcontZ)
  refine hmul.trans ?_
  rw [htr]; rfl

/-- Single-layer bi-probe expectation of `corrTermBSharp` conditioned on $P$:
$\mathbb{E}_{u_t, \xi_t}[\widehat{B}_{\sharp, t}^{\mathrm{self}}] =
P_t \bar{H}_{tt}^\sharp[P_t^\top Z_t]$. -/
theorem integral_rademacher_corrTermBSharp_self (P : LayerProjector m r)
    (H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n) (Z : MatrixBlockSpace m n) (t : Fin L) :
    ∫ uv, corrTermBSharp (P t) (Z t)
      ((detProjHess P H (blockInsert t
        (Matrix.vecMulVec (rademacherSignVec uv.2) (rademacherSignVec uv.1)))) t)
      (rademacherSignVec uv.1) (rademacherSignVec uv.2)
      ∂((rademacherVecMeasure (n t)).prod (rademacherVecMeasure (r t))) =
      P t * projHessSelfSharp P H t ((P t)ᵀ * Z t) := by
  have houter : ∫ uv, Matrix.vecMulVec (rademacherSignVec uv.2)
      (((detProjHess P H (blockInsert t
        (Matrix.vecMulVec (rademacherSignVec uv.2) (rademacherSignVec uv.1)))) t)ᵀ.mulVec
          (((P t)ᵀ * Z t).mulVec (rademacherSignVec uv.1)))
      ∂((rademacherVecMeasure (n t)).prod (rademacherVecMeasure (r t))) =
      projHessSelfSharp P H t ((P t)ᵀ * Z t) := by
    ext k₀ i
    rw [eval_integral_matrix Integrable.of_finite]
    simp only [Matrix.vecMulVec_apply, projHessSelfSharp_apply]
    let A := fun j : Fin (n t) ↦ (P t)ᵀ * hessColMatrix H t t i j * P t
    let Ztilde := (P t)ᵀ * Z t
    have hpt : ∀ uv : (Fin (n t) → Bool) × (Fin (r t) → Bool),
        rademacherSignVec uv.2 k₀ *
          ((detProjHess P H (blockInsert t
            (Matrix.vecMulVec (rademacherSignVec uv.2) (rademacherSignVec uv.1)))) t)ᵀ.mulVec
              (Ztilde.mulVec (rademacherSignVec uv.1)) i =
          ∑ j : Fin (n t), ∑ k : Fin (r t),
            (Ztilde.mulVec (rademacherSignVec uv.1) k * rademacherSignVec uv.1 j) *
            (∑ k' : Fin (r t), A j k k' *
              (rademacherSignVec uv.2 k₀ * rademacherSignVec uv.2 k')) := fun uv ↦ by
      change rademacherSignVec uv.2 k₀ *
        (∑ k : Fin (r t),
          (detProjHess P H (blockInsert t
            (Matrix.vecMulVec (rademacherSignVec uv.2) (rademacherSignVec uv.1)))) t k i *
            Ztilde.mulVec (rademacherSignVec uv.1) k) = _
      simp_rw [detProjHess_blockInsert_apply_entry, Matrix.vecMulVec_apply]
      change rademacherSignVec uv.2 k₀ *
        (∑ k : Fin (r t),
          (∑ j : Fin (n t), ∑ k' : Fin (r t),
            A j k k' * (rademacherSignVec uv.2 k' * rademacherSignVec uv.1 j)) *
            Ztilde.mulVec (rademacherSignVec uv.1) k) = _
      rw [Finset.mul_sum]
      conv_lhs =>
        arg 2; ext k
        rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k' _ ↦ by ring
    change ∫ uv, rademacherSignVec uv.2 k₀ *
      ((detProjHess P H (blockInsert t
        (Matrix.vecMulVec (rademacherSignVec uv.2) (rademacherSignVec uv.1)))) t)ᵀ.mulVec
          (Ztilde.mulVec (rademacherSignVec uv.1)) i
      ∂((rademacherVecMeasure (n t)).prod (rademacherVecMeasure (r t))) = _
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    change (∑ k : Fin (r t), ∫ uv,
        (Ztilde.mulVec (rademacherSignVec uv.1) k * rademacherSignVec uv.1 j) *
          (∑ k' : Fin (r t), A j k k' * (rademacherSignVec uv.2 k₀ * rademacherSignVec uv.2 k'))
        ∂((rademacherVecMeasure (n t)).prod (rademacherVecMeasure (r t)))) =
      ∑ k : Fin (r t), A j k k₀ * Ztilde k j
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_prod_mul (f := fun u ↦ Ztilde.mulVec (rademacherSignVec u) k *
        rademacherSignVec u j)
      (g := fun ξ ↦ ∑ k' : Fin (r t), A j k k' *
        (rademacherSignVec ξ k₀ * rademacherSignVec ξ k')),
      integral_mulVec_mul_rademacherSignVec]
    have hξ : ∫ s, (∑ k' : Fin (r t), A j k k' *
        (rademacherSignVec s k₀ * rademacherSignVec s k')) ∂rademacherVecMeasure (r t) =
        A j k k₀ := by
      rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
      have hk' : ∀ k' : Fin (r t),
          ∫ s, A j k k' * (rademacherSignVec s k₀ * rademacherSignVec s k')
            ∂rademacherVecMeasure (r t) =
            if k₀ = k' then A j k k' else 0 := fun k' ↦ by
        rw [integral_const_mul, integral_rademacherSignVec_mul, mul_ite, mul_one, mul_zero]
      simp_rw [hk']
      simp
    rw [hξ, mul_comm]
  have hmul := (matrixMulLeftCLM (P t)).integral_comp_comm
    (μ := (rademacherVecMeasure (n t)).prod (rademacherVecMeasure (r t)))
    (φ := fun uv ↦ Matrix.vecMulVec (rademacherSignVec uv.2)
      (((detProjHess P H (blockInsert t
        (Matrix.vecMulVec (rademacherSignVec uv.2) (rademacherSignVec uv.1)))) t)ᵀ.mulVec
          (((P t)ᵀ * Z t).mulVec (rademacherSignVec uv.1)))) Integrable.of_finite
  refine hmul.trans ?_
  rw [houter]; rfl

private theorem mul_projHessSelfSharp_entry (P : LayerProjector m r)
    (H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n) (Z : MatrixBlockSpace m n)
    (t : Fin L) (a : Fin (m t)) (i : Fin (n t)) :
    (P t * projHessSelfSharp P H t ((P t)ᵀ * Z t)) a i =
      ∑ j : Fin (n t),
        ((P t * (P t)ᵀ) * (hessColMatrix H t t i j)ᵀ * (P t * (P t)ᵀ)).mulVec
          (fun b ↦ Z t b j) a := by
  rw [Matrix.mul_apply]
  simp_rw [projHessSelfSharp_apply, Matrix.transpose_mul, Matrix.transpose_transpose,
    mul_col_eq_mulVec (P t)ᵀ (Z t), Matrix.mulVec_mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ((P t).mulVec
    ((((P t)ᵀ * ((hessColMatrix H t t i j)ᵀ * P t)) * (P t)ᵀ).mulVec (fun b ↦ Z t b j))) a = _
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Total Haar-and-probe expectation of `corrTermBSharp` on the global probe: for self-adjoint $H$
and $2 \le r_t \le m_t$,
$\mathbb{E}[\widehat{B}_{\sharp, t}] = b_t H_{tt}[Z_t] + (a_t - b_t) H_{tt}^\sharp[Z_t] +
b_t Z_t T_t$. -/
theorem integral_haar_rademacher_corrTermBSharp (hr : ∀ i, r i ≤ m i)
    {H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n}
    (hSA : ∀ U V : MatrixBlockSpace m n, ⟪H U, V⟫ = ⟪U, H V⟫)
    (Z : MatrixBlockSpace m n) (t : Fin L) (hr2 : 2 ≤ r t) :
    ∫ O, (∫ p, corrTermBSharp (scaledHaarProj (hr t) (O t)) (Z t)
        ((detProjHess (scaledHaarLayerProj hr O) H
          (globalProbeBlock (layerProbeU p) (layerProbeXi p))) t)
        (layerProbeU p t) (layerProbeXi p t) ∂layerBiProbeMeasure r n) ∂haarLayerMeasure m =
      weingartenB (m t) (r t) • hessBlock H t t (Z t) +
        (weingartenA (m t) (r t) - weingartenB (m t) (r t)) • hessSelfSharp H t (Z t) +
        weingartenB (m t) (r t) • (Z t * hessTraceMatrix H t) := by
  have hstep1 : ∀ O,
      ∫ p, corrTermBSharp (scaledHaarProj (hr t) (O t)) (Z t)
          ((detProjHess (scaledHaarLayerProj hr O) H
            (globalProbeBlock (layerProbeU p) (layerProbeXi p))) t)
          (layerProbeU p t) (layerProbeXi p t) ∂layerBiProbeMeasure r n =
        scaledHaarProj (hr t) (O t) *
          projHessSelfSharp (scaledHaarLayerProj hr O) H t
            ((scaledHaarProj (hr t) (O t))ᵀ * Z t) := fun O ↦ by
    let P := scaledHaarLayerProj hr O
    change ∫ p, corrTermBSharp (P t) (Z t)
        ((detProjHess P H (globalProbeBlock (layerProbeU p) (layerProbeXi p))) t)
        (layerProbeU p t) (layerProbeXi p t) ∂layerBiProbeMeasure r n =
      P t * projHessSelfSharp P H t ((P t)ᵀ * Z t)
    simp_rw [globalProbeBlock_apply_eq_self_add_cross (detProjHess P H) _ _ t, corrTermBSharp_add]
    rw [integral_add Integrable.of_finite Integrable.of_finite]
    have h0 : ∫ p, corrTermBSharp (P t) (Z t)
        (probeOutCross (detProjHess P H) (layerProbeU p) (layerProbeXi p) t)
        (layerProbeU p t) (layerProbeXi p t) ∂layerBiProbeMeasure r n = 0 := by
      have hmul := (matrixMulLeftCLM (P t)).integral_comp_comm (μ := layerBiProbeMeasure r n)
        (φ := fun p ↦ Matrix.vecMulVec (layerProbeXi p t)
          (probeVecWCross P Z (detProjHess P H) (layerProbeU p) (layerProbeXi p) t))
        Integrable.of_finite
      refine hmul.trans ?_
      rw [integral_layerBiProbeMeasure_cross_sharp_eq_zero P Z (detProjHess P H) t]
      exact Matrix.mul_zero (P t)
    rw [h0, add_zero]
    have hmp := measurePreserving_eval_layerBiProbeMeasure r n t
    have hpush := integral_comp_measurePreserving_finite hmp
      (fun uv : (Fin (n t) → Bool) × (Fin (r t) → Bool) ↦
        corrTermBSharp (P t) (Z t) ((detProjHess P H (blockInsert t
          (Matrix.vecMulVec (rademacherSignVec uv.2) (rademacherSignVec uv.1)))) t)
          (rademacherSignVec uv.1) (rademacherSignVec uv.2))
    rw [← integral_rademacher_corrTermBSharp_self P H Z t, ← hpush]
    rfl
  simp_rw [hstep1]
  have hcont : Continuous fun O : ∀ i : Fin L, Matrix.orthogonalGroup (Fin (m i)) ℝ ↦
      scaledHaarProj (hr t) (O t) *
        projHessSelfSharp (scaledHaarLayerProj hr O) H t
          ((scaledHaarProj (hr t) (O t))ᵀ * Z t) := by
    have hP : Continuous fun P : LayerProjector m r ↦
        P t * projHessSelfSharp P H t ((P t)ᵀ * Z t) := by
      refine (continuous_apply t).matrix_mul ?_
      unfold projHessSelfSharp
      refine continuous_matrix fun k i ↦ ?_
      simp only [Matrix.of_apply, Matrix.mulVec, dotProduct]
      fun_prop
    exact hP.comp (continuous_scaledHaarLayerProj hr)
  ext a i
  rw [eval_integral_matrix (integrable_of_continuous_on_compact hcont)]
  have hpt : ∀ O : ∀ i' : Fin L, Matrix.orthogonalGroup (Fin (m i')) ℝ,
      (scaledHaarProj (hr t) (O t) *
        projHessSelfSharp (scaledHaarLayerProj hr O) H t
          ((scaledHaarProj (hr t) (O t))ᵀ * Z t)) a i =
        ∑ j : Fin (n t),
          (liftedHaarProj (hr t) (O t) * (hessColMatrix H t t i j)ᵀ *
            liftedHaarProj (hr t) (O t)).mulVec (fun b ↦ Z t b j) a := fun O ↦ by
    simpa [scaledHaarLayerProj_apply, ← liftedHaarProj_def] using
      mul_projHessSelfSharp_entry (scaledHaarLayerProj hr O) H Z t a i
  simp_rw [hpt]
  rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_of_continuous_on_compact (by fun_prop)]
  have hterm : ∀ j : Fin (n t),
      ∫ O, (liftedHaarProj (hr t) (O t) * (hessColMatrix H t t i j)ᵀ *
          liftedHaarProj (hr t) (O t)).mulVec (fun b ↦ Z t b j) a ∂haarLayerMeasure m =
        weingartenB (m t) (r t) *
            (hessColMatrix H t t i j).mulVec (fun b ↦ Z t b j) a +
          (weingartenA (m t) (r t) - weingartenB (m t) (r t)) *
            (hessColMatrix H t t i j)ᵀ.mulVec (fun b ↦ Z t b j) a +
          weingartenB (m t) (r t) * (Z t a j * hessTraceMatrix H t j i) := fun j ↦ by
    simp only [Matrix.mulVec, dotProduct]
    rw [integral_finsetSum Finset.univ fun b _ ↦ integrable_of_continuous_on_compact (by fun_prop)]
    have hdiag := integral_haarLayerMeasure_diag_mul t hr2 (hr t) (hessColMatrix H t t i j)ᵀ
    have hb : ∀ b : Fin (m t),
        ∫ O, (liftedHaarProj (hr t) (O t) * (hessColMatrix H t t i j)ᵀ *
            liftedHaarProj (hr t) (O t)) a b * Z t b j ∂haarLayerMeasure m =
          (weingartenB (m t) (r t) * hessColMatrix H t t i j a b +
            (weingartenA (m t) (r t) - weingartenB (m t) (r t)) * (hessColMatrix H t t i j)ᵀ a b +
            weingartenB (m t) (r t) * (hessColMatrix H t t i j).trace *
              (1 : Matrix (Fin (m t)) (Fin (m t)) ℝ) a b) * Z t b j := fun b ↦ by
      rw [integral_mul_const]
      have hab := congr_arg (fun M ↦ M a b) hdiag
      rw [eval_integral_matrix (integrable_of_continuous_on_compact (by fun_prop))] at hab
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.transpose_transpose, Matrix.trace_transpose] at hab
      rw [hab]; ring
    simp_rw [hb, add_mul]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsymm : (hessColMatrix H t t i j).trace = hessTraceMatrix H t j i := by
      have ht := congr_fun (congr_fun (hessTraceMatrix_transpose_of_selfAdjoint hSA t) i) j
      simpa using ht.symm
    have htr : (∑ b : Fin (m t), weingartenB (m t) (r t) * (hessColMatrix H t t i j).trace *
        (1 : Matrix (Fin (m t)) (Fin (m t)) ℝ) a b * Z t b j) =
        weingartenB (m t) (r t) * (Z t a j * hessTraceMatrix H t j i) := by
      rw [hsymm]; simp [Matrix.one_apply, mul_assoc, mul_left_comm, mul_comm]
    rw [htr]
    simp [Finset.mul_sum, mul_assoc]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← hessBlock_apply_entry, ← hessSelfSharp_apply]
  simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]

private lemma continuous_sum_finset {X E ι : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) {f : ι → X → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_integral_layerBiProbeMeasure {X E : Type*}
    [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : X → LayerBiProbe r n → E}
    (hF : ∀ p : LayerBiProbe r n, Continuous fun x ↦ F x p) :
    Continuous fun x ↦ ∫ p, F x p ∂layerBiProbeMeasure r n := by
  have heq : (fun x ↦ ∫ p, F x p ∂layerBiProbeMeasure r n) =
      fun x ↦ ∑ p : LayerBiProbe r n, (layerBiProbeMeasure r n).real {p} • F x p := by
    ext x; exact integral_fintype Integrable.of_finite
  rw [heq]
  exact continuous_sum_finset Finset.univ fun p _ ↦ continuous_const.smul (hF p)

private lemma continuous_detProjHess_globalProbe_layerProj
    (H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n) (p : LayerBiProbe r n) (t : Fin L) :
    Continuous fun P : LayerProjector m r ↦
      (detProjHess P H (globalProbeBlock (layerProbeU p) (layerProbeXi p))) t := by
  have h1 : Continuous fun P : LayerProjector m r ↦
      projLift P (globalProbeBlock (layerProbeU p) (layerProbeXi p)) :=
    (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun ℓ ↦
      (continuous_apply ℓ).matrix_mul continuous_const
  exact (continuous_apply t).matrix_transpose.matrix_mul
    ((PiLp.continuous_apply 2 _ t).comp (H.continuous.comp h1))

private lemma continuous_corrTermBSharp_pair {m₀ r₀ n₀ : ℕ}
    (Z : Matrix (Fin m₀) (Fin n₀) ℝ) (u : Fin n₀ → ℝ) (ξ : Fin r₀ → ℝ) :
    Continuous fun q : Matrix (Fin m₀) (Fin r₀) ℝ × Matrix (Fin r₀) (Fin n₀) ℝ ↦
      corrTermBSharp q.1 Z q.2 u ξ := by
  have houter : Continuous fun q : Matrix (Fin m₀) (Fin r₀) ℝ × Matrix (Fin r₀) (Fin n₀) ℝ ↦
      Matrix.vecMulVec ξ (q.2ᵀ.mulVec ((q.1ᵀ * Z).mulVec u)) := by
    refine continuous_matrix fun a b ↦ ?_
    simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.mul_apply]
    fun_prop
  simpa only [corrTermBSharp_def] using continuous_fst.matrix_mul houter

private lemma continuous_corrTermBSharp_globalProbe_scaledHaarLayerProj
    (hr : ∀ i, r i ≤ m i) (H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n)
    (Z : MatrixBlockSpace m n) (p : LayerBiProbe r n) (t : Fin L) :
    Continuous fun O : ∀ i : Fin L, Matrix.orthogonalGroup (Fin (m i)) ℝ ↦
      corrTermBSharp (scaledHaarProj (hr t) (O t)) (Z t)
        ((detProjHess (scaledHaarLayerProj hr O) H
          (globalProbeBlock (layerProbeU p) (layerProbeXi p))) t)
        (layerProbeU p t) (layerProbeXi p t) := by
  have hP : Continuous fun P : LayerProjector m r ↦
      corrTermBSharp (P t) (Z t)
        ((detProjHess P H (globalProbeBlock (layerProbeU p) (layerProbeXi p))) t)
        (layerProbeU p t) (layerProbeXi p t) :=
    (continuous_corrTermBSharp_pair (Z t) (layerProbeU p t) (layerProbeXi p t)).comp
      ((continuous_apply t).prodMk (continuous_detProjHess_globalProbe_layerProj H p t))
  exact hP.comp (continuous_scaledHaarLayerProj hr)

private lemma continuous_corrTermC_globalProbe_scaledHaarLayerProj
    (hr : ∀ i, r i ≤ m i) (H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n)
    (Z : MatrixBlockSpace m n) (p : LayerBiProbe r n) (t : Fin L) :
    Continuous fun O : ∀ i : Fin L, Matrix.orthogonalGroup (Fin (m i)) ℝ ↦
      corrTermC (Z t)
        ((detProjHess (scaledHaarLayerProj hr O) H
          (globalProbeBlock (layerProbeU p) (layerProbeXi p))) t)
        (layerProbeU p t) (layerProbeXi p t) :=
  ((corrTermCCLM (Z t) (layerProbeU p t) (layerProbeXi p t)).continuous.comp
    (continuous_detProjHess_globalProbe_layerProj H p t)).comp (continuous_scaledHaarLayerProj hr)

private lemma continuous_pt_smul {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [SMul ℝ E] [ContinuousSMul ℝ E] (c : ℝ) {f : X → E} (hf : Continuous f) :
    Continuous fun x ↦ c • f x :=
  continuous_smul.comp (continuous_const.prodMk hf)

private lemma continuous_pt_sub {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [Sub E] [ContinuousSub E] {f g : X → E} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ f x - g x :=
  continuous_sub.comp (hf.prodMk hg)

private lemma continuous_diagCorrHVPBlock_scaledHaarLayerProj
    (hr : ∀ i, r i ≤ m i) (H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n)
    (Z : MatrixBlockSpace m n) (p : LayerBiProbe r n) (t : Fin L) :
    Continuous fun O : ∀ i : Fin L, Matrix.orthogonalGroup (Fin (m i)) ℝ ↦
      diagCorrHVPBlock (scaledHaarLayerProj hr O) Z
        (detProjHess (scaledHaarLayerProj hr O) H) (layerProbeU p) (layerProbeXi p) t := by
  simpa only [diagCorrHVPBlock_def, scaledHaarLayerProj_apply] using
    continuous_pt_sub
      (continuous_pt_sub
        (continuous_pt_smul (corrCoeffA (m t) (r t))
          (continuous_maskedLiftedHVP_scaledHaarLayerProj hr H Z t t))
        (continuous_pt_smul (corrCoeffB (m t) (r t))
          (continuous_corrTermBSharp_globalProbe_scaledHaarLayerProj hr H Z p t)))
      (continuous_pt_smul (corrCoeffC (m t) (r t))
        (continuous_corrTermC_globalProbe_scaledHaarLayerProj hr H Z p t))

/-- Diagonal-block unbiasedness of `diagCorrHVPBlock` on the deterministic projected Hessian: for
self-adjoint $H$ and $2 \le r_t \le m_t$,
$\mathbb{E}[\widehat{\mathcal{H}_{tt}[Z_t]}] = H_{tt}[Z_t]$. -/
theorem integral_haar_rademacher_diagCorrHVPBlock (hr : ∀ i, r i ≤ m i)
    {H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n}
    (hSA : ∀ U V : MatrixBlockSpace m n, ⟪H U, V⟫ = ⟪U, H V⟫)
    (Z : MatrixBlockSpace m n) (t : Fin L) (hr2 : 2 ≤ r t) :
    ∫ O, (∫ p, diagCorrHVPBlock (scaledHaarLayerProj hr O) Z
        (detProjHess (scaledHaarLayerProj hr O) H) (layerProbeU p) (layerProbeXi p) t
        ∂layerBiProbeMeasure r n) ∂haarLayerMeasure m =
      hessBlock H t t (Z t) := by
  have hr0 : 0 < r t := by omega
  have hcontA := continuous_maskedLiftedHVP_scaledHaarLayerProj hr H Z t t
  have hcontB := continuous_integral_layerBiProbeMeasure fun p ↦
    continuous_corrTermBSharp_globalProbe_scaledHaarLayerProj hr H Z p t
  have hcontC := continuous_integral_layerBiProbeMeasure fun p ↦
    continuous_corrTermC_globalProbe_scaledHaarLayerProj hr H Z p t
  have hpt : ∀ O,
      ∫ p, diagCorrHVPBlock (scaledHaarLayerProj hr O) Z
          (detProjHess (scaledHaarLayerProj hr O) H) (layerProbeU p) (layerProbeXi p) t
          ∂layerBiProbeMeasure r n =
        corrCoeffA (m t) (r t) • maskedLiftedHVP (scaledHaarLayerProj hr O) Z
            (detProjHess (scaledHaarLayerProj hr O) H) t t -
          corrCoeffB (m t) (r t) • (∫ p, corrTermBSharp (scaledHaarProj (hr t) (O t)) (Z t)
            ((detProjHess (scaledHaarLayerProj hr O) H
              (globalProbeBlock (layerProbeU p) (layerProbeXi p))) t)
            (layerProbeU p t) (layerProbeXi p t) ∂layerBiProbeMeasure r n) -
          corrCoeffC (m t) (r t) • (∫ p, corrTermC (Z t)
            ((detProjHess (scaledHaarLayerProj hr O) H
              (globalProbeBlock (layerProbeU p) (layerProbeXi p))) t)
            (layerProbeU p t) (layerProbeXi p t) ∂layerBiProbeMeasure r n) := fun O ↦ by
    simp_rw [diagCorrHVPBlock_def, scaledHaarLayerProj_apply]
    rw [integral_sub Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite,
      integral_smul, integral_smul, integral_smul, integral_const, probReal_univ, one_smul]
  simp_rw [hpt]
  have hA := continuous_pt_smul (corrCoeffA (m t) (r t)) hcontA
  have hB := continuous_pt_smul (corrCoeffB (m t) (r t)) hcontB
  have hC := continuous_pt_smul (corrCoeffC (m t) (r t)) hcontC
  rw [integral_sub (integrable_of_continuous_on_compact (continuous_pt_sub hA hB))
      (integrable_of_continuous_on_compact hC),
    integral_sub (integrable_of_continuous_on_compact hA)
      (integrable_of_continuous_on_compact hB),
    integral_smul, integral_smul, integral_smul,
    integral_haarLayerMeasure_maskedLiftedHVP_diag hr hSA Z t hr2,
    integral_haar_rademacher_corrTermBSharp hr hSA Z t hr2,
    integral_haar_rademacher_corrTermC hr0 hr H Z]
  exact corrCoeff_linear_inversion hr2 (hr t)
    (hessBlock H t t (Z t)) (hessSelfSharp H t (Z t)) (Z t * hessTraceMatrix H t)

/-- Full multilayer unbiasedness of `multilayerCorrHVP` on the deterministic projected Hessian:
for self-adjoint $H$ and $2 \le r_\ell \le m_\ell$ across all layers,
$\mathbb{E}[\widehat{\mathcal{H}[\boldsymbol{Z}]}] = H[\boldsymbol{Z}]$. -/
theorem integral_haar_rademacher_multilayerCorrHVP (hr2 : ∀ ℓ, 2 ≤ r ℓ) (hr : ∀ ℓ, r ℓ ≤ m ℓ)
    {H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n}
    (hSA : ∀ U V : MatrixBlockSpace m n, ⟪H U, V⟫ = ⟪U, H V⟫) (Z : MatrixBlockSpace m n) :
    ∫ O, (∫ p, multilayerCorrHVP (scaledHaarLayerProj hr O) Z
        (detProjHess (scaledHaarLayerProj hr O) H) (layerProbeU p) (layerProbeXi p)
        ∂layerBiProbeMeasure r n) ∂haarLayerMeasure m =
      H Z := by
  have hr0 : ∀ ℓ, 0 < r ℓ := fun ℓ ↦ by have := hr2 ℓ; omega
  have hcont_masked := fun t ℓ ↦ continuous_maskedLiftedHVP_scaledHaarLayerProj hr H Z t ℓ
  have hcont_all : Continuous fun O : ∀ i : Fin L, Matrix.orthogonalGroup (Fin (m i)) ℝ ↦
      ∫ p, multilayerCorrHVP (scaledHaarLayerProj hr O) Z
        (detProjHess (scaledHaarLayerProj hr O) H) (layerProbeU p) (layerProbeXi p)
        ∂layerBiProbeMeasure r n := by
    refine continuous_integral_layerBiProbeMeasure fun p ↦ ?_
    refine (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun ℓ ↦ ?_
    exact (continuous_diagCorrHVPBlock_scaledHaarLayerProj hr H Z p ℓ).add
      (continuous_sum_finset _ fun t _ ↦ hcont_masked t ℓ)
  apply PiLp.ext; intro ℓ
  have hint_all := integrable_of_continuous_on_compact (μ := haarLayerMeasure m) hcont_all
  calc
    (∫ O, (∫ p, multilayerCorrHVP (scaledHaarLayerProj hr O) Z
        (detProjHess (scaledHaarLayerProj hr O) H) (layerProbeU p) (layerProbeXi p)
        ∂layerBiProbeMeasure r n) ∂haarLayerMeasure m) ℓ
      = ∫ O, blockExtract ℓ (∫ p, multilayerCorrHVP (scaledHaarLayerProj hr O) Z
          (detProjHess (scaledHaarLayerProj hr O) H) (layerProbeU p) (layerProbeXi p)
          ∂layerBiProbeMeasure r n) ∂haarLayerMeasure m :=
          ((blockExtract ℓ).integral_comp_comm hint_all).symm
    _ = ∫ O, ((∫ p, diagCorrHVPBlock (scaledHaarLayerProj hr O) Z
            (detProjHess (scaledHaarLayerProj hr O) H) (layerProbeU p) (layerProbeXi p) ℓ
            ∂layerBiProbeMeasure r n) +
          ∑ t ∈ Finset.univ.erase ℓ,
            maskedLiftedHVP (scaledHaarLayerProj hr O) Z
              (detProjHess (scaledHaarLayerProj hr O) H) t ℓ) ∂haarLayerMeasure m := by
          refine integral_congr_ae (Eventually.of_forall fun O ↦ ?_)
          dsimp only
          refine ((blockExtract ℓ).integral_comp_comm Integrable.of_finite).symm.trans ?_
          refine (integral_congr_ae (Eventually.of_forall fun p ↦
            multilayerCorrHVP_apply (scaledHaarLayerProj hr O) Z
              (detProjHess (scaledHaarLayerProj hr O) H) (layerProbeU p) (layerProbeXi p) ℓ)).trans
            ?_
          rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const,
            probReal_univ, one_smul]
    _ = hessBlock H ℓ ℓ (Z ℓ) + ∑ t ∈ Finset.univ.erase ℓ, hessBlock H ℓ t (Z t) := by
          have hcont_diag := continuous_integral_layerBiProbeMeasure fun p ↦
            continuous_diagCorrHVPBlock_scaledHaarLayerProj hr H Z p ℓ
          rw [integral_add (integrable_of_continuous_on_compact hcont_diag)
              (integrable_finsetSum _ fun t _ ↦
                integrable_of_continuous_on_compact (hcont_masked t ℓ)),
            integral_haar_rademacher_diagCorrHVPBlock hr hSA Z ℓ (hr2 ℓ),
            integral_finsetSum _ fun t _ ↦
              integrable_of_continuous_on_compact (hcont_masked t ℓ)]
          congr 1
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          exact integral_haarLayerMeasure_maskedLiftedHVP_offDiag hr0 hr H Z
            (Finset.ne_of_mem_erase ht).symm
    _ = (H Z) ℓ := by
          rw [Finset.add_sum_erase Finset.univ (fun t ↦ hessBlock H ℓ t (Z t))
            (Finset.mem_univ ℓ), hessBlock_sum_eq_apply]

end DeterministicMoments

end Papers.arxiv_2605_10288

end
