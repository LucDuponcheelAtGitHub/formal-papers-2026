module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Hallman, "A Variational Equation and
   Lower Bound for the Linear Least-Squares Backward Error", arXiv:2605.09211 (v1),
   https://arxiv.org/abs/2605.09211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.PencilInertia
public import PaperLib.NumericalAnalysis.LinearAlgebra.IndefinitePencil.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquaresBackwardError.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquaresBackwardError.KarlsonWalden

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquaresBackwardError.Spectral
import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Indefinite Variational Characterization and Generalized Eigenvalue Formulations

Section 3 of Eric Hallman, *A Variational Equation and Lower Bound for the Linear Least-Squares
Backward Error* (`arXiv:2605.09211v1`).

## Main declarations & source correspondence (`main.tex` §3)

- Lemma 5 (`307-312`), Eq. (7) (`309`): `lsBinaryBackwardError_sq_eq_sSup_indefinite`,
  `lsBinaryBackwardError_eq_sSup_indefinite`, `exists_indefinite_attaining_of_injective`.
- Example 1 (`344-347`): `example_unattained_indefinite_supremum`.
- Remark 2 (`349-364`, `ℝ`/`ℂ`): `blockIndefiniteGEVPMatrix`, `blockIndefiniteGEVPSignature`,
  `blockIndefiniteGEVP_eigenvector_relations`, `blockIndefiniteGEVP_of_pos_eigenvalue`,
  `not_exists_blockIndefiniteGEVP_of_neg_eigenvalue`,
  `blockIndefiniteGEVP_eigenvector_relations_complex`,
  `blockIndefiniteGEVP_eigenvalue_real_or_imag`, `blockIndefiniteGEVP_of_eigenvalue_complex`,
  `blockIndefiniteGEVP_of_neg_eigenvalue_complex`.
- Waldén–Karlson–Sun (`367-370`): `lsBinaryBackwardError_replicateCol_eq_min_singularValue`.
- Thm. 2 (`374-382`) & secular det (`386-392`): `gevpMatrix`,
  `charpoly_indefiniteSignature_mul_gevpMatrix`, `isLeast_genEigenvalues_gevpMatrix`,
  `lsBinaryBackwardError_replicateCol_eq_sqrt_sInf_genEigenvalues`,
  `det_gevpMatrix_sub_smul_eq_zero_iff`.
- Cor. 1 (`394-399`) & (`400`): `isLeast_fixedPoint_pinv_lsBinaryBackwardError`,
  `isLeast_fixedPoint_inv_lsBinaryBackwardError_of_lt`,
  `isLeast_fixedPoint_inv_lsBinaryBackwardError_of_injective`,
  `fixedPointRhs_zero_eq_karlsonWaldenVec_sq`, `sqrt_fixedPointRhs_zero_eq_karlsonWaldenVec`,
  `monotoneOn_fixedPointRhs`, `convexOn_fixedPointRhs`.
-/

public section

open Filter
open scoped BigOperators ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius
open scoped MatrixOrder Polynomial Topology

namespace Papers.arxiv_2605_09211

/-! ### Private Algebraic and Spectral Helpers -/

section PrivateHelpers

private lemma fromBlocks_mulVec_sumElim {R : Type*} [Semiring R]
    {α β γ δ : Type*} [Fintype β] [Fintype δ]
    (A : Matrix α β R) (B : Matrix α δ R) (C : Matrix γ β R) (D : Matrix γ δ R)
    (v : β → R) (w : δ → R) : Matrix.fromBlocks A B C D *ᵥ Sum.elim v w =
      Sum.elim (A *ᵥ v + B *ᵥ w) (C *ᵥ v + D *ᵥ w) := by
  ext (i | j) <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma smul_sumElim {R : Type*} [SMul R R] {α β : Type*}
    (c : R) (v : α → R) (w : β → R) :
    c • Sum.elim v w = Sum.elim (c • v) (c • w) := by ext (i | j) <;> rfl

private lemma dotProduct_mulVec_comm {α β : Type*} [Fintype α] [Fintype β]
    (u : α → ℝ) (K : Matrix α β ℝ) (w : β → ℝ) : (K *ᵥ w) ⬝ᵥ u = (Kᵀ *ᵥ u) ⬝ᵥ w := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma dotProduct_mulVec_eq {α β : Type*} [Fintype α] [Fintype β]
    (u : α → ℝ) (K : Matrix α β ℝ) (w : β → ℝ) : u ⬝ᵥ (K *ᵥ w) = (Kᵀ *ᵥ u) ⬝ᵥ w :=
  (dotProduct_comm u (K *ᵥ w)).trans (dotProduct_mulVec_comm u K w)

private lemma dotProduct_mul_transpose_mulVec {α β : Type*} [Fintype α] [Fintype β]
    (B : Matrix α β ℝ) (z : α → ℝ) : z ⬝ᵥ ((B * Bᵀ) *ᵥ z) = (Bᵀ *ᵥ z) ⬝ᵥ (Bᵀ *ᵥ z) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma dotProduct_proj_self {α : Type*} [Fintype α] (Q : Matrix α α ℝ)
    (hQs : Qᵀ = Q) (hQi : Q * Q = Q) (r : α → ℝ) : (Q *ᵥ r) ⬝ᵥ (Q *ᵥ r) = r ⬝ᵥ (Q *ᵥ r) := by
  rw [dotProduct_mulVec_comm, hQs, Matrix.mulVec_mulVec, hQi, dotProduct_comm]

private lemma transpose_mul_self_mul_pinv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Aᵀ * A * A.pinv = Aᵀ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.conjTranspose_mul_self_mul_pinv A

private lemma fromCols_mul_indefiniteSignature_mul_fromCols_transpose {m : Type*} (n d : ℕ)
    (A : Matrix m (Fin n) ℝ) (R : Matrix m (Fin d) ℝ) : Matrix.fromCols A R *
      Matrix.indefiniteSignature n d * (Matrix.fromCols A R)ᵀ = A * Aᵀ - R * Rᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Fintype.sum_sum_type,
    Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.indefiniteSignature_inl_inl,
    Matrix.indefiniteSignature_inl_inr, Matrix.indefiniteSignature_inr_inl,
    Matrix.indefiniteSignature_inr_inr, mul_ite, mul_one, mul_zero, mul_neg, neg_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero, zero_add]
  rw [Finset.sum_neg_distrib, ← sub_eq_add_neg]

private lemma frobenius_norm_sq_one_fin (d : ℕ) : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ^ 2 = d := by
  rw [Matrix.frobenius_norm_sq_eq_trace_mul_transpose, Matrix.transpose_one, Matrix.mul_one,
    Matrix.trace_one, Fintype.card_fin]

private lemma frobenius_norm_sq_replicateCol {m : ℕ} (r : Fin m → ℝ) :
    ‖Matrix.replicateCol (Fin 1) r‖ ^ 2 = ‖WithLp.toLp 2 r‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul, EuclideanSpace.norm_sq_eq]
  simp [Matrix.trace, Matrix.mul_apply, sq]

private lemma frobenius_norm_replicateCol {m : ℕ} (r : Fin m → ℝ) :
    ‖Matrix.replicateCol (Fin 1) r‖ = ‖WithLp.toLp 2 r‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (frobenius_norm_sq_replicateCol r)

private lemma transpose_replicateCol_mul_self {m : ℕ} (r : Fin m → ℝ) :
    (Matrix.replicateCol (Fin 1) r)ᵀ * Matrix.replicateCol (Fin 1) r =
      (‖WithLp.toLp 2 r‖ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j; rw [Matrix.mul_apply, EuclideanSpace.norm_sq_eq]; simp [sq]

private lemma replicateCol_mul_transpose {m : ℕ} (r : Fin m → ℝ) :
    Matrix.replicateCol (Fin 1) r * (Matrix.replicateCol (Fin 1) r)ᵀ = Matrix.vecMulVec r r := by
  ext i j; simp [Matrix.mul_apply, Matrix.vecMulVec_apply]

private lemma charpoly_add_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (c : ℝ) : (K + c • (1 : Matrix ι ι ℝ)).charpoly =
      K.charpoly.comp (Polynomial.X - Polynomial.C c) := by
  let φ : ℝ[X] →+* ℝ[X] := Polynomial.compRingHom (Polynomial.X - Polynomial.C c)
  rw [Matrix.charpoly, show Matrix.charmatrix (K + c • (1 : Matrix ι ι ℝ)) =
    RingHom.mapMatrix φ (Matrix.charmatrix K) by
      ext i j; by_cases hij : i = j <;> simp [φ, hij]; ring, ← RingHom.map_det]; rfl

private lemma roots_prod_X_sub_C {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∏ k : ι, (Polynomial.X - Polynomial.C (f k))).roots = Multiset.map f Finset.univ.val := by
  rw [Polynomial.roots_prod] <;> simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

private lemma charpoly_indefiniteSignature_mul_posSemidef (n d : ℕ)
    {G : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ} (hG : G.PosSemidef) :
    (Matrix.indefiniteSignature n d * G).charpoly = ∏ k : Fin (n + d),
        (Polynomial.X - Polynomial.C (Matrix.indefinitePencilEigenvalues₀ n d G k)) := by
  rw [Matrix.charpoly_indefiniteSignature_mul_eq hG]
  let S := CFC.sqrt G; let H := S * Matrix.indefiniteSignature n d * Sᵀ
  have hST : Sᵀ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian.isSymm.eq
  have hH := Matrix.isHermitian_mul_mul_transpose S (Matrix.isHermitian_indefiniteSignature n d)
  let U : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ := hH.eigenvectorUnitary
  have hUtU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : H = U * Matrix.diagonal hH.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, RCLike.ofReal_real_eq_id,
      Function.id_comp] using hH.spectral_theorem
  rw [show S * Matrix.indefiniteSignature n d * S = H by dsimp [H]; rw [hST],
    show H.charpoly = (Matrix.diagonal hH.eigenvalues).charpoly by
      conv_lhs => rw [hspec]
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul],
    Matrix.charpoly_diagonal]
  let e : Fin (n + d) ≃ Fin n ⊕ Fin d := (finCongr (by simp)).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n ⊕ Fin d))))
  refine (Fintype.prod_equiv e _ _ fun k ↦ ?_).symm
  simp [Matrix.indefinitePencilEigenvalues₀_def, Matrix.IsHermitian.eigenvalues, e]

private lemma exists_mulVec_eq_smul_indefiniteSignature_iff (n d : ℕ)
    (M : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ) (γ : ℝ) :
    (∃ v : Fin n ⊕ Fin d → ℝ, v ≠ 0 ∧ M *ᵥ v = γ • (Matrix.indefiniteSignature n d *ᵥ v)) ↔
      (Matrix.indefiniteSignature n d * M).charpoly.eval γ = 0 := by
  have h0 : (∃ v : Fin n ⊕ Fin d → ℝ, v ≠ 0 ∧ (Matrix.indefiniteSignature n d * M) *ᵥ v = γ • v) ↔
      (Matrix.indefiniteSignature n d * M).charpoly.eval γ = 0 := by
    rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
    exact exists_congr fun v ↦ and_congr_right fun _ ↦ by
      rw [Matrix.sub_mulVec, Matrix.scalar_apply,
        show (Matrix.diagonal fun _ : Fin n ⊕ Fin d ↦ γ) *ᵥ v = γ • v by ext i; simp,
        sub_eq_zero, eq_comm]
  rw [← h0]; refine exists_congr fun v ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.indefiniteSignature_mul_self, Matrix.one_mulVec]
  · simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.indefiniteSignature_mul_self,
      Matrix.one_mul, Matrix.mulVec_smul] using congrArg (Matrix.indefiniteSignature n d *ᵥ ·) h

private noncomputable def perturbA {m n d : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) :
    Matrix (Fin m ⊕ (Fin n ⊕ Fin d)) (Fin n) ℝ :=
  Matrix.fromRows A (Matrix.fromRows (ε • (1 : Matrix (Fin n) (Fin n) ℝ)) 0)
private noncomputable def perturbR {m n d : ℕ} (R : Matrix (Fin m) (Fin d) ℝ) (ε : ℝ) :
    Matrix (Fin m ⊕ (Fin n ⊕ Fin d)) (Fin d) ℝ :=
  Matrix.fromRows R (Matrix.fromRows 0 (ε • (1 : Matrix (Fin d) (Fin d) ℝ)))

private lemma frobenius_norm_sq_perturb {m n d : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin d) ℝ) (ε : ℝ) (X : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ) :
    ‖Matrix.fromCols (perturbA (d := d) A ε) (perturbR (n := n) R ε) * X‖ ^ 2 =
      ‖Matrix.fromCols A R * X‖ ^ 2 + ε ^ 2 * ‖X‖ ^ 2 := by
  rw [show Matrix.fromCols (perturbA (d := d) A ε) (perturbR (n := n) R ε) * X =
      Matrix.fromRows (Matrix.fromCols A R * X) (ε • X) by
    ext (i | (i | i)) j <;> simp [perturbA, perturbR, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.one_apply],
    Matrix.frobenius_norm_fromRows_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma frobenius_norm_sq_R_perturb {m n d : ℕ} (R : Matrix (Fin m) (Fin d) ℝ) (ε : ℝ) :
    ‖perturbR (n := n) R ε‖ ^ 2 = ‖R‖ ^ 2 + (d : ℝ) * ε ^ 2 := by
  rw [perturbR, Matrix.frobenius_norm_fromRows_sq, Matrix.frobenius_norm_fromRows_sq, norm_zero,
    zero_pow two_ne_zero, zero_add, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    frobenius_norm_sq_one_fin, mul_comm]

private lemma tendsto_inv_nat_add_one : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  simpa only [one_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝 0))

private lemma tendsto_const_add_const_mul_sq {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) (a b : ℝ) :
    Tendsto (fun k : ℕ ↦ a + b * u k ^ 2) atTop (𝓝 a) := by
  simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul (hu.pow 2)) :
    Tendsto (fun k : ℕ ↦ a + b * u k ^ 2) atTop (𝓝 (a + b * 0 ^ 2)))

end PrivateHelpers

section IndefiniteVariational

private lemma trace_proj_mul_indefinite_diag_le {m' : Type*} [Fintype m'] {n d : ℕ}
    (W : Matrix m' (Fin n ⊕ Fin d) ℝ) (lam : Fin n ⊕ Fin d → ℝ) (hWtW : Wᵀ * W = 1)
    (hpos : ∀ i, 0 < lam (Sum.inl i)) (hneg : ∀ j, lam (Sum.inr j) < 0)
    {P : Matrix m' m' ℝ} (hPs : P.IsSymm) (hPi : P * P = P) :
    ∑ j : Fin d, lam (Sum.inr j) ≤ (P * (W * Matrix.diagonal lam * Wᵀ)).trace := by
  rw [show (P * (W * Matrix.diagonal lam * Wᵀ)).trace = ((Wᵀ * P * W) * Matrix.diagonal lam).trace
    by rw [show P * (W * Matrix.diagonal lam * Wᵀ) = (P * W * Matrix.diagonal lam) * Wᵀ by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Fintype.sum_sum_type]
  have hQ_bounds : ∀ k : Fin n ⊕ Fin d, 0 ≤ (Wᵀ * P * W) k k ∧ (Wᵀ * P * W) k k ≤ 1 := by
    intro k; let wk : m' → ℝ := fun i ↦ W i k
    have hQkk : (Wᵀ * P * W) k k = wk ⬝ᵥ (P *ᵥ wk) := by
      simp only [wk, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    have hP2 : wk ⬝ᵥ (P *ᵥ wk) = (P *ᵥ wk) ⬝ᵥ (P *ᵥ wk) := by
      conv_lhs => rw [← hPi, ← Matrix.mulVec_mulVec, dotProduct_mulVec_eq, hPs.eq]
    refine ⟨hQkk ▸ hP2 ▸ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _, hQkk ▸ ?_⟩
    have hnn : 0 ≤ (wk - P *ᵥ wk) ⬝ᵥ (wk - P *ᵥ wk) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hexp : (wk - P *ᵥ wk) ⬝ᵥ (wk - P *ᵥ wk) = 1 - wk ⬝ᵥ (P *ᵥ wk) := by
      rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, show wk ⬝ᵥ wk = 1 by
          simpa [wk, Matrix.mul_apply, dotProduct] using congrFun (congrFun hWtW k) k,
        dotProduct_comm (P *ᵥ wk) wk, ← hP2]; ring
    linarith
  have hpos_sum : 0 ≤ ∑ i : Fin n, (Wᵀ * P * W) (Sum.inl i) (Sum.inl i) * lam (Sum.inl i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hQ_bounds (Sum.inl i)).1 (hpos i).le
  have hneg_sum : ∑ j : Fin d, lam (Sum.inr j) ≤
      ∑ j : Fin d, (Wᵀ * P * W) (Sum.inr j) (Sum.inr j) * lam (Sum.inr j) :=
    Finset.sum_le_sum fun j _ ↦ by nlinarith [(hQ_bounds (Sum.inr j)).2, hneg j]
  linarith

private lemma sum_neg_indefinite_congruence_eq {n d : ℕ}
    {G V : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ} {lam : Fin n ⊕ Fin d → ℝ}
    (hG : G.PosDef) (hV : IsUnit V)
    (hcol : ∀ k, G *ᵥ (fun r ↦ V r k) = lam k • (Matrix.indefiniteSignature n d *ᵥ fun r ↦ V r k))
    (hpos : ∀ i, 0 < lam (Sum.inl i)) (hneg : ∀ j, lam (Sum.inr j) < 0) :
    ∑ j : Fin d, lam (Sum.inr j) =
      ∑ j : Fin d, Matrix.indefinitePencilEigenvalues₀ n d G ⟨n + j.1, by omega⟩ := by
  let J := Matrix.indefiniteSignature n d; have hVdet := (Matrix.isUnit_iff_isUnit_det V).mp hV
  have hGV : G * V = J * V * Matrix.diagonal lam := by
    ext r k; have hrk := congrFun (hcol k) r; dsimp only [J]; rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrk ⊢
    rw [hrk, mul_comm]
  have hJGV : (J * G) * V = V * Matrix.diagonal lam := by
    rw [Matrix.mul_assoc, hGV]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc J J, Matrix.indefiniteSignature_mul_self, Matrix.one_mul]
  have hchar_lam : (J * G).charpoly =
      ∏ k : Fin n ⊕ Fin d, (Polynomial.X - Polynomial.C (lam k)) := by
    rw [← Matrix.mul_one (J * G), ← Matrix.mul_nonsing_inv V hVdet, ← Matrix.mul_assoc, hJGV,
      Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul V hVdet,
      Matrix.one_mul, Matrix.charpoly_diagonal]
  have hsum_multiset := congrArg (fun s ↦ (Multiset.filter (· < 0) s).sum) (by
    rw [← roots_prod_X_sub_C (Matrix.indefinitePencilEigenvalues₀ n d G), ← roots_prod_X_sub_C lam,
      ← charpoly_indefiniteSignature_mul_posSemidef n d hG.posSemidef, hchar_lam] :
    Multiset.map (Matrix.indefinitePencilEigenvalues₀ n d G) Finset.univ.val =
      Multiset.map lam Finset.univ.val)
  have hlhs : (Multiset.filter (· < 0)
      (Multiset.map (Matrix.indefinitePencilEigenvalues₀ n d G) Finset.univ.val)).sum =
      ∑ j : Fin d, Matrix.indefinitePencilEigenvalues₀ n d G ⟨n + j.1, by omega⟩ := by
    rw [Multiset.filter_map, ← Finset.filter_val, Finset.sum_map_val]
    refine (Finset.sum_bij (fun (j : Fin d) _ ↦ (⟨n + j.1, by omega⟩ : Fin (n + d)))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG.indefinitePencilEigenvalues₀_neg j.2⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun k hk ↦ ?_) (fun _ _ ↦ rfl)).symm
    have hk_ge : n ≤ k.1 := by
      by_contra hlt; push Not at hlt
      exact absurd (Finset.mem_filter.mp hk).2
        (not_lt.mpr (hG.indefinitePencilEigenvalues₀_pos hlt).le)
    exact ⟨⟨k.1 - n, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  have hrhs : (Multiset.filter (· < 0) (Multiset.map lam Finset.univ.val)).sum =
      ∑ j : Fin d, lam (Sum.inr j) := by
    rw [Multiset.filter_map, ← Finset.filter_val, Finset.sum_map_val]
    refine (Finset.sum_bij (fun (j : Fin d) _ ↦ Sum.inr j)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg j⟩)
      (fun _ _ _ _ h ↦ Sum.inr.inj h) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)).symm
    rcases k with i | j
    · exact absurd (Finset.mem_filter.mp hk).2 (not_lt.mpr (hpos i).le)
    · exact ⟨j, Finset.mem_univ _, rfl⟩
  rw [← hlhs, ← hrhs]; exact hsum_multiset.symm

private lemma lsBinaryBackwardError_sq_eq_sum_neg_of_injective {m' : Type*} [Fintype m']
    [DecidableEq m'] {n d : ℕ} (A : Matrix m' (Fin n) ℝ) (R : Matrix m' (Fin d) ℝ)
    (hM : Function.Injective (Matrix.fromCols A R).mulVec) :
    let G := (Matrix.fromCols A R)ᵀ * Matrix.fromCols A R
    Matrix.lsBinaryBackwardError A R ^ 2 =
      ‖R‖ ^ 2 + ∑ j : Fin d, Matrix.indefinitePencilEigenvalues₀ n d G ⟨n + j.1, by omega⟩ := by
  intro G; let M := Matrix.fromCols A R; let J := Matrix.indefiniteSignature n d
  have hG : G.PosDef := by
    simpa only [G, M, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posDef_conjTranspose_mul_self_of_mulVec_injective hM
  obtain ⟨V, lam, hV, hVJV, hVAV, hlam_pos, hlam_neg, hcol⟩ :=
    hG.exists_indefiniteSignature_congruence_diag
  have hVJVt : V * J * Vᵀ = J := by
    have h1 : Vᵀ * (J * V * J) = 1 := by
      calc Vᵀ * (J * V * J) = (Vᵀ * Matrix.indefiniteSignature n d * V) * J := by
            simp only [J, Matrix.mul_assoc]
        _ = 1 := by rw [hVJV]; exact Matrix.indefiniteSignature_mul_self n d
    calc V * J * Vᵀ = (J * J) * (V * J * Vᵀ) := by
          rw [Matrix.indefiniteSignature_mul_self, Matrix.one_mul]
      _ = J * ((J * V * J) * Vᵀ) := by simp only [Matrix.mul_assoc]
      _ = J := by rw [mul_eq_one_comm.mp h1, Matrix.mul_one]
  let s : Fin n ⊕ Fin d → ℝ := fun k ↦ (Real.sqrt |lam k|)⁻¹
  have hs_sq_abs : ∀ k, s k * |lam k| * s k = 1 := fun k ↦ by
    have hk_ne : lam k ≠ 0 := by
      cases k with | inl i => exact (hlam_pos i).ne' | inr j => exact (hlam_neg j).ne
    have hrt : Real.sqrt |lam k| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hk_ne)).ne'
    simp only [s]; field_simp [hrt]; rw [Real.sq_sqrt (abs_nonneg _)]
  have hs_sq_signed : ∀ k, s k * lam k * s k = if ∃ i, k = Sum.inl i then 1 else -1 := fun k ↦ by
    cases k with
    | inl i => simpa [abs_of_pos (hlam_pos i)] using hs_sq_abs (Sum.inl i)
    | inr j =>
      have h1 := hs_sq_abs (Sum.inr j); rw [abs_of_neg (hlam_neg j)] at h1
      simp only [reduceCtorEq, exists_false, ↓reduceIte]; linarith
  let W : Matrix m' (Fin n ⊕ Fin d) ℝ := M * V * Matrix.diagonal s
  have hWtW : Wᵀ * W = 1 := by
    rw [show Wᵀ * W = Matrix.diagonal s * (Vᵀ * G * V) * Matrix.diagonal s by
      dsimp only [W, M, G]; simp only [Matrix.transpose_mul, Matrix.diagonal_transpose,
        Matrix.mul_assoc], hVAV, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext k l; by_cases hkl : k = l
    · subst hkl; simp [hs_sq_abs k]
    · simp [hkl]
  have hW_diag : W * Matrix.diagonal lam * Wᵀ = A * Aᵀ - R * Rᵀ := by
    have hmid : Matrix.diagonal s * Matrix.diagonal lam * Matrix.diagonal s = J := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext k l; by_cases hkl : k = l
      · subst hkl; rcases k with i | j <;> simp [J, hs_sq_signed]
      · rcases k with i | j <;> rcases l with i' | j' <;> simp_all [J]
    rw [show W * Matrix.diagonal lam * Wᵀ =
      M * V * (Matrix.diagonal s * Matrix.diagonal lam * Matrix.diagonal s) * Vᵀ * Mᵀ by
      simp only [W, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc], hmid,
      show M * V * J * Vᵀ * Mᵀ = M * (V * J * Vᵀ) * Mᵀ by simp only [Matrix.mul_assoc],
      hVJVt, fromCols_mul_indefiniteSignature_mul_fromCols_transpose]
  have hsum_lam : Matrix.lsBinaryBackwardError A R ^ 2 =
      ‖R‖ ^ 2 + ∑ j : Fin d, lam (Sum.inr j) := by
    apply le_antisymm
    · let Wneg : Matrix m' (Fin d) ℝ := fun i j ↦ W i (Sum.inr j); let P := Wneg * Wnegᵀ
      have hPs : P.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
      have hWnegT : Wnegᵀ * Wneg = 1 := by
        ext j₁ j₂; have h := congrFun (congrFun hWtW (Sum.inr j₁)) (Sum.inr j₂)
        simp only [Matrix.one_apply, Sum.inr.injEq] at h; rw [Matrix.one_apply]; exact h
      have hPi : P * P = P := by
        rw [show P * P = Wneg * (Wnegᵀ * Wneg) * Wnegᵀ by simp only [P, Matrix.mul_assoc],
          hWnegT, Matrix.mul_one]
      refine (Matrix.lsBinaryBackwardError_sq_le_of_proj A R hPs hPi).trans ?_
      rw [Matrix.frobenius_norm_sq_add_compl_eq_trace A R hPs hPi, ← hW_diag,
        show P * (W * Matrix.diagonal lam * Wᵀ) = Wneg * ((Wnegᵀ * W * Matrix.diagonal lam) * Wᵀ)
          by simp only [P, Matrix.mul_assoc], Matrix.trace_mul_comm,
        show ((Wnegᵀ * W * Matrix.diagonal lam) * Wᵀ) * Wneg =
          (Wnegᵀ * W * Matrix.diagonal lam) * (Wᵀ * Wneg) by simp only [Matrix.mul_assoc]]
      have hL : ∀ j : Fin d, ∀ k : Fin n ⊕ Fin d,
          (Wnegᵀ * W * Matrix.diagonal lam) j k = if k = Sum.inr j then lam k else 0 := by
        intro j k; rw [Matrix.mul_diagonal]
        have h := congrFun (congrFun hWtW (Sum.inr j)) k; simp only [Matrix.one_apply, eq_comm] at h
        change (Wnegᵀ * W) j k * lam k = _
        rw [show (Wnegᵀ * W) j k = if k = Sum.inr j then 1 else 0 from h.symm]; split_ifs <;> simp
      have htr_eq : ((Wnegᵀ * W * Matrix.diagonal lam) * (Wᵀ * Wneg)).trace =
          ∑ j : Fin d, lam (Sum.inr j) := by
        simp only [Matrix.trace, Matrix.diag]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hW_inr : (Wᵀ * Wneg) (Sum.inr j) j = 1 := by
          rw [Matrix.mul_apply]
          simpa [Wneg, Matrix.mul_apply, Matrix.transpose_apply] using
            congrFun (congrFun hWtW (Sum.inr j)) (Sum.inr j)
        rw [Matrix.mul_apply]; simp [hL j, hW_inr]
      rw [htr_eq]
    · rw [Matrix.lsBinaryBackwardError_sq_eq_sInf_proj]
      refine le_csInf ⟨‖R‖ ^ 2, 0, Matrix.isSymm_zero, Matrix.zero_mul 0, by simp⟩ ?_
      rintro _ ⟨P, hPs, hPi, rfl⟩
      rw [Matrix.frobenius_norm_sq_add_compl_eq_trace A R hPs hPi, ← hW_diag]
      exact add_le_add_right
        (trace_proj_mul_indefinite_diag_le W lam hWtW hlam_pos hlam_neg hPs hPi) (‖R‖ ^ 2)
  rw [hsum_lam, sum_neg_indefinite_congruence_eq hG hV hcol hlam_pos hlam_neg]

private lemma exists_indefinite_attaining_of_injective_aux {m' : Type*} [Fintype m']
    [DecidableEq m'] {n d : ℕ} (A : Matrix m' (Fin n) ℝ) (R : Matrix m' (Fin d) ℝ)
    (hM : Function.Injective (Matrix.fromCols A R).mulVec) :
    ∃ X : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ, Xᵀ * Matrix.indefiniteSignature n d * X = -1 ∧
        Matrix.lsBinaryBackwardError A R ^ 2 = ‖R‖ ^ 2 - ‖Matrix.fromCols A R * X‖ ^ 2 := by
  let M := Matrix.fromCols A R; let G := Mᵀ * M
  obtain ⟨X, hXJ, _, htr⟩ := (by
    simpa only [G, M, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posDef_conjTranspose_mul_self_of_mulVec_injective hM :
    G.PosDef).exists_eigenvectors_indefinitePencil
  refine ⟨X, hXJ, ?_⟩
  rw [lsBinaryBackwardError_sq_eq_sum_neg_of_injective A R hM,
    Matrix.frobenius_norm_sq_eq_trace_transpose_mul (M * X),
    show (M * X)ᵀ * (M * X) = Xᵀ * G * X by simp only [G, Matrix.transpose_mul, Matrix.mul_assoc],
    htr]; ring

private lemma le_lsBinaryBackwardError_sq_of_injective {m' : Type*} [Fintype m']
    [DecidableEq m'] {n d : ℕ} (A : Matrix m' (Fin n) ℝ) (R : Matrix m' (Fin d) ℝ)
    (hM : Function.Injective (Matrix.fromCols A R).mulVec)
    {X : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ} (hX : Xᵀ * Matrix.indefiniteSignature n d * X = -1) :
    ‖R‖ ^ 2 - ‖Matrix.fromCols A R * X‖ ^ 2 ≤ Matrix.lsBinaryBackwardError A R ^ 2 := by
  let M := Matrix.fromCols A R; let G := Mᵀ * M
  have hge := Matrix.trace_transpose_mul_mul_ge_of_posSemidef (by
    simpa only [G, M, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self M : G.PosSemidef) hX
  rw [lsBinaryBackwardError_sq_eq_sum_neg_of_injective A R hM,
    Matrix.frobenius_norm_sq_eq_trace_transpose_mul (M * X),
    show (M * X)ᵀ * (M * X) = Xᵀ * G * X by simp only [G, Matrix.transpose_mul, Matrix.mul_assoc]]
  linarith

/-- Nonemptiness of the feasible indefinite variational set for all `A` and `R`. -/
theorem nonempty_indefiniteVariationalSet {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin d) ℝ) :
    {v : ℝ | ∃ X : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ,
      Xᵀ * Matrix.indefiniteSignature n d * X = -1 ∧
        v = ‖R‖ ^ 2 - ‖Matrix.fromCols A R * X‖ ^ 2}.Nonempty := by
  refine ⟨_, Matrix.fromRows (0 : Matrix (Fin n) (Fin d) ℝ) (1 : Matrix (Fin d) (Fin d) ℝ), ?_, rfl⟩
  ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
    Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add, Matrix.indefiniteSignature_inr_inl,
    Matrix.indefiniteSignature_inr_inr, mul_ite, mul_one, mul_zero, mul_neg, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.neg_apply, Matrix.one_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]

/-- Upper boundedness of the feasible indefinite variational set for all `A` and `R`. -/
theorem bddAbove_indefiniteVariationalSet {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin d) ℝ) :
    BddAbove {v : ℝ | ∃ X : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ,
      Xᵀ * Matrix.indefiniteSignature n d * X = -1 ∧
        v = ‖R‖ ^ 2 - ‖Matrix.fromCols A R * X‖ ^ 2} :=
  ⟨‖R‖ ^ 2, by rintro _ ⟨X, _, rfl⟩; exact sub_le_self _ (sq_nonneg _)⟩

/-- Attainment of the indefinite variational supremum when `[A, R]` has injective `mulVec`. -/
theorem exists_indefinite_attaining_of_injective {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin d) ℝ)
    (hM : Function.Injective (Matrix.fromCols A R).mulVec) :
    ∃ X : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ, Xᵀ * Matrix.indefiniteSignature n d * X = -1 ∧
        Matrix.lsBinaryBackwardError A R ^ 2 = ‖R‖ ^ 2 - ‖Matrix.fromCols A R * X‖ ^ 2 :=
  exists_indefinite_attaining_of_injective_aux A R hM

/-- Indefinite variational formula for the squared binary backward error:
`μ(A, R)² = sup_{Xᵀ J_{n,d} X = -I_d} (‖R‖_F² - ‖[A, R] X‖_F²)`. -/
theorem lsBinaryBackwardError_sq_eq_sSup_indefinite {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin d) ℝ) :
    Matrix.lsBinaryBackwardError A R ^ 2 = sSup {v : ℝ | ∃ X : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ,
        Xᵀ * Matrix.indefiniteSignature n d * X = -1 ∧
          v = ‖R‖ ^ 2 - ‖Matrix.fromCols A R * X‖ ^ 2} := by
  let S : Set ℝ := {v : ℝ | ∃ X : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ,
    Xᵀ * Matrix.indefiniteSignature n d * X = -1 ∧ v = ‖R‖ ^ 2 - ‖Matrix.fromCols A R * X‖ ^ 2}
  let u : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hu_ne : ∀ k : ℕ, u k ≠ 0 := fun k ↦ by positivity
  have hμ_lim := ((Matrix.tendsto_lsBinaryBackwardError_perturb A R).comp
    tendsto_inv_nat_add_one).pow 2
  have hle : ∀ v ∈ S, v ≤ Matrix.lsBinaryBackwardError A R ^ 2 := by
    rintro _ ⟨X, hX, rfl⟩
    refine le_of_tendsto_of_tendsto' (tendsto_const_add_const_mul_sq tendsto_inv_nat_add_one
      (‖R‖ ^ 2 - ‖Matrix.fromCols A R * X‖ ^ 2) ((d : ℝ) - ‖X‖ ^ 2)) hμ_lim fun k ↦ ?_
    have hbound := le_lsBinaryBackwardError_sq_of_injective (perturbA (d := d) A (u k))
      (perturbR (n := n) R (u k)) (Matrix.mulVec_fromCols_fromRows_perturb_injective A R
        (hu_ne k)) hX
    rw [frobenius_norm_sq_R_perturb, frobenius_norm_sq_perturb] at hbound
    dsimp only [Function.comp_def, perturbA, perturbR, u] at hbound ⊢; linarith
  have hge : Matrix.lsBinaryBackwardError A R ^ 2 ≤ sSup S := by
    refine le_of_tendsto_of_tendsto' hμ_lim
      (tendsto_const_add_const_mul_sq tendsto_inv_nat_add_one (sSup S) (d : ℝ)) fun k ↦ ?_
    obtain ⟨Xε, hXε, heq⟩ := exists_indefinite_attaining_of_injective_aux
      (perturbA (d := d) A (u k)) (perturbR (n := n) R (u k))
      (Matrix.mulVec_fromCols_fromRows_perturb_injective A R (hu_ne k))
    rw [frobenius_norm_sq_R_perturb, frobenius_norm_sq_perturb] at heq
    have hmem := le_csSup (bddAbove_indefiniteVariationalSet A R) ⟨Xε, hXε, rfl⟩
    dsimp only [Function.comp_def, perturbA, perturbR, u] at heq ⊢
    nlinarith [show 0 ≤ ((k : ℝ) + 1)⁻¹ ^ 2 * ‖Xε‖ ^ 2 by positivity]
  exact le_antisymm hge (Real.sSup_le hle (sq_nonneg _))

/-- Indefinite variational formula for the binary backward error:
`μ(A, R) = √(sup_{Xᵀ J_{n,d} X = -I_d} (‖R‖_F² - ‖[A, R] X‖_F²))`. -/
theorem lsBinaryBackwardError_eq_sSup_indefinite {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin d) ℝ) :
    Matrix.lsBinaryBackwardError A R =
      Real.sqrt (sSup {v : ℝ | ∃ X : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ,
        Xᵀ * Matrix.indefiniteSignature n d * X = -1 ∧
          v = ‖R‖ ^ 2 - ‖Matrix.fromCols A R * X‖ ^ 2}) := by
  rw [← lsBinaryBackwardError_sq_eq_sSup_indefinite A R,
    Real.sqrt_sq (Matrix.lsBinaryBackwardError_nonneg A R)]

end IndefiniteVariational

section UnattainedWitness

/-- For `A = 1` and `R = 1` (`1 × 1`), `μ(A, R) = 1` is not attained by any `X` satisfying
`Xᵀ J_{1,1} X = -1`, while `X_seq s = [s, -√(1 + s²)]ᵀ` approaches `1` as `s → ∞`. -/
theorem example_unattained_indefinite_supremum :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let X_seq : ℝ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ := fun s ↦
      Matrix.fromRows (Matrix.of fun _ _ ↦ s) (Matrix.of fun _ _ ↦ -Real.sqrt (1 + s ^ 2))
    Matrix.lsBinaryBackwardError A R = 1 ∧ (¬ ∃ X : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ,
        Xᵀ * Matrix.indefiniteSignature 1 1 * X = -1 ∧
          ‖R‖ ^ 2 - ‖Matrix.fromCols A R * X‖ ^ 2 = 1) ∧
      (∀ s : ℝ, (X_seq s)ᵀ * Matrix.indefiniteSignature 1 1 * X_seq s = -1) ∧ Filter.Tendsto
        (fun s : ℝ ↦ Real.sqrt (‖R‖ ^ 2 - ‖Matrix.fromCols A R * X_seq s‖ ^ 2))
        Filter.atTop (nhds 1) := by
  intro A R X_seq
  have hR2 : ‖R‖ ^ 2 = 1 := by simpa using frobenius_norm_sq_one_fin 1
  have hμ : Matrix.lsBinaryBackwardError A R = 1 := by
    refine (sq_eq_sq₀ (Matrix.lsBinaryBackwardError_nonneg A R) zero_le_one).mp ?_
    rw [one_pow, Matrix.lsBinaryBackwardError_sq_eq_sInf_proj, show {v : ℝ | ∃ P : Matrix (Fin 1)
        (Fin 1) ℝ, P.IsSymm ∧ P * P = P ∧ v = ‖P * A‖ ^ 2 + ‖(1 - P) * R‖ ^ 2} = {1} by
      ext v; refine ⟨fun ⟨P, hPs, hPi, h⟩ ↦ ?_, fun h ↦ ?_⟩
      · rw [h, Matrix.frobenius_norm_sq_add_compl_eq_trace A R hPs hPi, hR2]; simp [A, R]
      · exact h ▸ ⟨0, Matrix.isSymm_zero, Matrix.zero_mul 0,
          by simp [R, frobenius_norm_sq_one_fin]⟩, csInf_singleton]
  have hnot_att : ¬ ∃ X : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ,
      Xᵀ * Matrix.indefiniteSignature 1 1 * X = -1 ∧
        ‖R‖ ^ 2 - ‖Matrix.fromCols A R * X‖ ^ 2 = 1 := by
    rintro ⟨X, hXJ, hval⟩; let x := X (Sum.inl 0) 0; let y := X (Sum.inr 0) 0
    have hhyp : x ^ 2 - y ^ 2 = -1 := by
      simpa [x, y, Matrix.mul_apply, Fintype.sum_sum_type, sq, sub_eq_add_neg] using
        congrFun (congrFun hXJ 0) 0
    rw [hR2, show ‖Matrix.fromCols A R * X‖ ^ 2 = (x + y) ^ 2 by
      rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul]
      simp [A, R, x, y, Matrix.trace, Matrix.mul_apply, Fintype.sum_sum_type, sq]] at hval
    nlinarith
  have hfeas : ∀ s : ℝ, (X_seq s)ᵀ * Matrix.indefiniteSignature 1 1 * X_seq s = -1 := fun s ↦ by
    ext i j; fin_cases i; fin_cases j; simp [X_seq, Matrix.mul_apply, Fintype.sum_sum_type]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + s ^ 2)]
  have hlim_diff :
      Filter.Tendsto (fun s : ℝ ↦ Real.sqrt (1 + s ^ 2) - s) Filter.atTop (nhds 0) := by
    have hrewrite : ∀ᶠ s : ℝ in Filter.atTop,
        Real.sqrt (1 + s ^ 2) - s = (Real.sqrt (1 + s ^ 2) + s)⁻¹ := by
      filter_upwards [Filter.eventually_gt_atTop 0] with s hs
      have hden : Real.sqrt (1 + s ^ 2) + s ≠ 0 := by positivity
      have hsq : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [hden]; linarith
    exact (tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_mono
      (fun s ↦ by simp only [id_eq]; linarith [Real.sqrt_nonneg (1 + s ^ 2)])
      Filter.tendsto_id)).congr' (EventuallyEq.symm hrewrite)
  have htend : Filter.Tendsto
      (fun s : ℝ ↦ Real.sqrt (‖R‖ ^ 2 - ‖Matrix.fromCols A R * X_seq s‖ ^ 2))
      Filter.atTop (nhds 1) := by
    simp_rw [show ∀ s : ℝ, ‖R‖ ^ 2 - ‖Matrix.fromCols A R * X_seq s‖ ^ 2 =
        1 - (Real.sqrt (1 + s ^ 2) - s) ^ 2 from fun s ↦ by
      rw [hR2, Matrix.frobenius_norm_sq_eq_trace_transpose_mul]
      simp [A, R, X_seq, Matrix.trace, Matrix.mul_apply, Fintype.sum_sum_type]; ring]
    simpa only [Real.sqrt_one] using
      (show Filter.Tendsto (fun s : ℝ ↦ 1 - (Real.sqrt (1 + s ^ 2) - s) ^ 2) Filter.atTop (nhds 1)
        from by simpa using tendsto_const_nhds.sub (hlim_diff.pow 2)).sqrt
  exact ⟨hμ, hnot_att, hfeas, htend⟩

end UnattainedWitness

section BlockIndefiniteGEVP

/-- Symmetric `(n + d + m) × (n + d + m)` block matrix `[[0, [A, R]ᵀ], [[A, R], 0]]`. -/
@[expose] def blockIndefiniteGEVPMatrix {m n d : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin d) ℝ) : Matrix ((Fin n ⊕ Fin d) ⊕ Fin m) ((Fin n ⊕ Fin d) ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 0 (Matrix.fromCols A R)ᵀ (Matrix.fromCols A R) 0

/-- Definitional expansion of `blockIndefiniteGEVPMatrix`. -/
theorem blockIndefiniteGEVPMatrix_def {m n d : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin d) ℝ) : blockIndefiniteGEVPMatrix A R =
      Matrix.fromBlocks 0 (Matrix.fromCols A R)ᵀ (Matrix.fromCols A R) 0 := rfl

/-- `blockIndefiniteGEVPMatrix A R` is symmetric. -/
theorem isSymm_blockIndefiniteGEVPMatrix {m n d : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin d) ℝ) : (blockIndefiniteGEVPMatrix A R).IsSymm := by
  rw [blockIndefiniteGEVPMatrix_def, Matrix.IsSymm, Matrix.fromBlocks_transpose]; simp

/-- Augmented indefinite signature matrix `diag(J_{n,d}, I_m)` on `(Fin n ⊕ Fin d) ⊕ Fin m`. -/
@[expose] def blockIndefiniteGEVPSignature (m n d : ℕ) :
    Matrix ((Fin n ⊕ Fin d) ⊕ Fin m) ((Fin n ⊕ Fin d) ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (Matrix.indefiniteSignature n d) 0 0 (1 : Matrix (Fin m) (Fin m) ℝ)

/-- Definitional expansion of `blockIndefiniteGEVPSignature`. -/
theorem blockIndefiniteGEVPSignature_def (m n d : ℕ) : blockIndefiniteGEVPSignature m n d =
    Matrix.fromBlocks (Matrix.indefiniteSignature n d) 0 0 (1 : Matrix (Fin m) (Fin m) ℝ) := rfl

/-- `blockIndefiniteGEVPSignature m n d` is symmetric. -/
theorem isSymm_blockIndefiniteGEVPSignature (m n d : ℕ) :
    (blockIndefiniteGEVPSignature m n d).IsSymm := by
  rw [blockIndefiniteGEVPSignature_def, Matrix.IsSymm, Matrix.fromBlocks_transpose]
  simp [(Matrix.isSymm_indefiniteSignature n d).eq]

/-- Eigenvector relations for the augmented block indefinite generalized eigenvalue problem. -/
theorem blockIndefiniteGEVP_eigenvector_relations {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin d) ℝ)
    (v : Fin n ⊕ Fin d → ℝ) (u : Fin m → ℝ) (ξ : ℝ)
    (h : blockIndefiniteGEVPMatrix A R *ᵥ Sum.elim v u =
      ξ • (blockIndefiniteGEVPSignature m n d *ᵥ Sum.elim v u)) :
    (A * Aᵀ - R * Rᵀ) *ᵥ u = (ξ ^ 2) • u ∧ ((Matrix.fromCols A R)ᵀ * Matrix.fromCols A R) *ᵥ v =
        (ξ ^ 2) • (Matrix.indefiniteSignature n d *ᵥ v) ∧ 0 ≤ ξ ^ 2 := by
  let M := Matrix.fromCols A R; let J := Matrix.indefiniteSignature n d
  rw [blockIndefiniteGEVPMatrix_def, blockIndefiniteGEVPSignature_def, fromBlocks_mulVec_sumElim,
    fromBlocks_mulVec_sumElim, smul_sumElim] at h
  simp only [Matrix.zero_mulVec, zero_add, add_zero, Matrix.one_mulVec] at h
  have hv_eq : Mᵀ *ᵥ u = ξ • (J *ᵥ v) := funext fun k ↦ congrFun h (Sum.inl k)
  have hu_eq : M *ᵥ v = ξ • u := funext fun i ↦ congrFun h (Sum.inr i)
  exact ⟨by rw [← fromCols_mul_indefiniteSignature_mul_fromCols_transpose n d A R,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv_eq, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.indefiniteSignature_mul_self, Matrix.one_mulVec,
      Matrix.mulVec_smul, hu_eq, smul_smul, sq],
    by rw [← Matrix.mulVec_mulVec, hu_eq, Matrix.mulVec_smul, hv_eq, smul_smul, sq], sq_nonneg ξ⟩

/-- Positive generalized eigenvalues `λ > 0` of `([A, R]ᵀ [A, R], J_{n,d})` lift to real
generalized eigenvectors of the augmented block pencil with `ξ = √λ`. -/
theorem blockIndefiniteGEVP_of_pos_eigenvalue {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin d) ℝ)
    (v : Fin n ⊕ Fin d → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hv : ((Matrix.fromCols A R)ᵀ * Matrix.fromCols A R) *ᵥ v =
      lam • (Matrix.indefiniteSignature n d *ᵥ v)) :
    let ξ : ℝ := Real.sqrt lam
    let u : Fin m → ℝ := ξ⁻¹ • (Matrix.fromCols A R *ᵥ v)
    blockIndefiniteGEVPMatrix A R *ᵥ Sum.elim v u =
      ξ • (blockIndefiniteGEVPSignature m n d *ᵥ Sum.elim v u) := by
  intro ξ u; have hξ_ne : ξ ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  rw [blockIndefiniteGEVPMatrix_def, blockIndefiniteGEVPSignature_def, fromBlocks_mulVec_sumElim,
    fromBlocks_mulVec_sumElim, smul_sumElim]
  simp only [Matrix.zero_mulVec, zero_add, add_zero, Matrix.one_mulVec]; congr 1
  · rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hv, smul_smul, ← Real.sq_sqrt hlam.le, sq,
      ← mul_assoc, inv_mul_cancel₀ hξ_ne, one_mul]
  · rw [smul_smul, mul_inv_cancel₀ hξ_ne, one_smul]

/-- Negative generalized eigenvalues `λ < 0` of `([A, R]ᵀ [A, R], J_{n,d})` admit no real
generalized eigenvalue `ξ` in the augmented block pencil. -/
theorem not_exists_blockIndefiniteGEVP_of_neg_eigenvalue {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin d) ℝ)
    {v : Fin n ⊕ Fin d → ℝ} (hv_ne : v ≠ 0) {lam : ℝ} (hlam : lam < 0)
    (hv : ((Matrix.fromCols A R)ᵀ * Matrix.fromCols A R) *ᵥ v =
      lam • (Matrix.indefiniteSignature n d *ᵥ v)) :
    ¬ ∃ (u : Fin m → ℝ) (ξ : ℝ), blockIndefiniteGEVPMatrix A R *ᵥ Sum.elim v u =
        ξ • (blockIndefiniteGEVPSignature m n d *ᵥ Sum.elim v u) := by
  rintro ⟨u, ξ, h⟩; obtain ⟨_, hvξ, _⟩ := blockIndefiniteGEVP_eigenvector_relations A R v u ξ h
  have hdiff : (ξ ^ 2 - lam) • (Matrix.indefiniteSignature n d *ᵥ v) = 0 := by
    rw [sub_smul, ← hvξ, ← hv, sub_self]
  rcases smul_eq_zero.mp hdiff with hzero | hzero
  · nlinarith [sq_nonneg ξ]
  · exact hv_ne (by
      simpa only [Matrix.mulVec_mulVec, Matrix.indefiniteSignature_mul_self,
        Matrix.one_mulVec, Matrix.mulVec_zero] using
        congrArg (fun x ↦ Matrix.indefiniteSignature n d *ᵥ x) hzero)

private lemma matrix_map_ofReal_zero {α β : Type*} :
    (0 : Matrix α β ℝ).map Complex.ofReal = 0 := by ext; simp
private lemma matrix_map_ofReal_one {α : Type*} [DecidableEq α] :
    (1 : Matrix α α ℝ).map Complex.ofReal = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
private lemma matrix_map_ofReal_mul {α β γ : Type*} [Fintype β]
    (X : Matrix α β ℝ) (Y : Matrix β γ ℝ) :
    (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
private lemma star_mulVec_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (v : β → ℂ) (w : α → ℂ) :
    star (M.map Complex.ofReal *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (Mᵀ.map Complex.ofReal *ᵥ w) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Matrix.transpose_apply, Pi.star_apply,
    star_sum, star_mul', Complex.star_def, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
private lemma blockIndefiniteGEVP_complex_iff {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin d) ℝ)
    (v : Fin n ⊕ Fin d → ℂ) (u : Fin m → ℂ) (ξ : ℂ) :
    ((blockIndefiniteGEVPMatrix A R).map Complex.ofReal *ᵥ Sum.elim v u =
      ξ • ((blockIndefiniteGEVPSignature m n d).map Complex.ofReal *ᵥ Sum.elim v u)) ↔
      ((Matrix.fromCols A R)ᵀ.map Complex.ofReal *ᵥ u =
        ξ • ((Matrix.indefiniteSignature n d).map Complex.ofReal *ᵥ v) ∧
      (Matrix.fromCols A R).map Complex.ofReal *ᵥ v = ξ • u) := by
  rw [blockIndefiniteGEVPMatrix_def, blockIndefiniteGEVPSignature_def, Matrix.fromBlocks_map,
    Matrix.fromBlocks_map, matrix_map_ofReal_zero, matrix_map_ofReal_zero, matrix_map_ofReal_zero,
    matrix_map_ofReal_zero, matrix_map_ofReal_one, fromBlocks_mulVec_sumElim,
    fromBlocks_mulVec_sumElim, smul_sumElim]
  simp only [Matrix.zero_mulVec, zero_add, add_zero, Matrix.one_mulVec]
  exact ⟨fun h ↦ ⟨funext fun k ↦ congrFun h (Sum.inl k), funext fun i ↦ congrFun h (Sum.inr i)⟩,
    fun ⟨h1, h2⟩ ↦ by ext (k | i) <;> simp [h1, h2]⟩

/-- Complex eigenvector relations for the augmented block indefinite generalized eigenvalue
problem (Remark 2, `main.tex:349-364`): over `ℂ`,
`[[0, [A, R]ᵀ], [[A, R], 0]] [v; u] = ξ [[J_{n,d}, 0], [0, I_m]] [v; u]` implies
`(A * Aᵀ - R * Rᵀ) u = ξ^2 u` and `([A, R]ᵀ * [A, R]) v = ξ^2 J_{n,d} v`. -/
theorem blockIndefiniteGEVP_eigenvector_relations_complex {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin d) ℝ)
    (v : Fin n ⊕ Fin d → ℂ) (u : Fin m → ℂ) (ξ : ℂ)
    (h : (blockIndefiniteGEVPMatrix A R).map Complex.ofReal *ᵥ Sum.elim v u =
      ξ • ((blockIndefiniteGEVPSignature m n d).map Complex.ofReal *ᵥ Sum.elim v u)) :
    (A * Aᵀ - R * Rᵀ).map Complex.ofReal *ᵥ u = (ξ ^ 2) • u ∧
      ((Matrix.fromCols A R)ᵀ * Matrix.fromCols A R).map Complex.ofReal *ᵥ v =
        (ξ ^ 2) • ((Matrix.indefiniteSignature n d).map Complex.ofReal *ᵥ v) := by
  obtain ⟨hv_eq, hu_eq⟩ := (blockIndefiniteGEVP_complex_iff A R v u ξ).mp h
  exact ⟨by rw [← fromCols_mul_indefiniteSignature_mul_fromCols_transpose n d A R,
      matrix_map_ofReal_mul, matrix_map_ofReal_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hv_eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← matrix_map_ofReal_mul,
      Matrix.indefiniteSignature_mul_self, matrix_map_ofReal_one, Matrix.one_mulVec,
      Matrix.mulVec_smul, hu_eq, smul_smul, sq],
    by rw [matrix_map_ofReal_mul, ← Matrix.mulVec_mulVec, hu_eq, Matrix.mulVec_smul, hv_eq,
      smul_smul, sq]⟩

/-- Every complex generalized eigenvalue `ξ : ℂ` of the augmented block indefinite pencil
(with nonzero eigenvector `[v; u]`) has real square `(ξ ^ 2).im = 0`, and so is either real
(`ξ.im = 0`) or purely imaginary (`ξ.re = 0`) (Remark 2, `main.tex:349-364`). -/
theorem blockIndefiniteGEVP_eigenvalue_real_or_imag {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin d) ℝ)
    {v : Fin n ⊕ Fin d → ℂ} {u : Fin m → ℂ} (hne : v ≠ 0 ∨ u ≠ 0) {ξ : ℂ}
    (h : (blockIndefiniteGEVPMatrix A R).map Complex.ofReal *ᵥ Sum.elim v u =
      ξ • ((blockIndefiniteGEVPSignature m n d).map Complex.ofReal *ᵥ Sum.elim v u)) :
    (ξ ^ 2).im = 0 ∧ (ξ.im = 0 ∨ ξ.re = 0) := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · let M := Matrix.fromCols A R; let J := Matrix.indefiniteSignature n d
    obtain ⟨hv_eq, hu_eq⟩ := (blockIndefiniteGEVP_complex_iff A R v u ξ).mp h
    have hv_ne : v ≠ 0 := fun hv0 ↦ by
      subst hv0; rw [Matrix.mulVec_zero] at hu_eq
      exact hne.elim (fun h0 ↦ h0 rfl) (· ((smul_eq_zero.mp hu_eq.symm).resolve_left hξ))
    have hquad : star (M.map Complex.ofReal *ᵥ v) ⬝ᵥ (M.map Complex.ofReal *ᵥ v) =
        (ξ ^ 2) * (star v ⬝ᵥ (J.map Complex.ofReal *ᵥ v)) := by
      rw [star_mulVec_dotProduct, Matrix.mulVec_mulVec, ← matrix_map_ofReal_mul,
        (blockIndefiniteGEVP_eigenvector_relations_complex A R v u ξ h).2, dotProduct_smul,
        smul_eq_mul]
    have hrhs_im : (star v ⬝ᵥ (J.map Complex.ofReal *ᵥ v)).im = 0 := by
      apply Complex.conj_eq_iff_im.mp
      calc star (star v ⬝ᵥ (J.map Complex.ofReal *ᵥ v))
          = star (J.map Complex.ofReal *ᵥ v) ⬝ᵥ v := by
              simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
              exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        _ = star v ⬝ᵥ (Jᵀ.map Complex.ofReal *ᵥ v) := star_mulVec_dotProduct J v v
        _ = star v ⬝ᵥ (J.map Complex.ofReal *ᵥ v) := by
              rw [(Matrix.isSymm_indefiniteSignature n d).eq]
    have hden_ne : star v ⬝ᵥ (J.map Complex.ofReal *ᵥ v) ≠ 0 := fun hden0 ↦ by
      rw [hden0, mul_zero] at hquad
      have hMv0 : M.map Complex.ofReal *ᵥ v = 0 := by
        have hsum : ∑ i : Fin m, Complex.normSq ((M.map Complex.ofReal *ᵥ v) i) = 0 := by
          simpa only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum, Complex.mul_re,
            Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add, Complex.normSq_apply,
            Complex.zero_re] using congrArg Complex.re hquad
        ext i; exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ ↦ Complex.normSq_nonneg _)).mp hsum i (Finset.mem_univ i))
      rw [hMv0] at hu_eq
      rw [(smul_eq_zero.mp hu_eq.symm).resolve_left hξ, Matrix.mulVec_zero] at hv_eq
      have hJv0 : J.map Complex.ofReal *ᵥ v = 0 := (smul_eq_zero.mp hv_eq.symm).resolve_left hξ
      exact hv_ne (by
        simpa [J, Matrix.mulVec_mulVec, ← matrix_map_ofReal_mul,
          Matrix.indefiniteSignature_mul_self, matrix_map_ofReal_one, Matrix.one_mulVec] using
          congrArg (fun x ↦ J.map Complex.ofReal *ᵥ x) hJv0)
    have ha_re : (star v ⬝ᵥ (J.map Complex.ofReal *ᵥ v)).re ≠ 0 :=
      fun hre ↦ hden_ne (Complex.ext hre hrhs_im)
    have hξ2_im : (ξ ^ 2).im = 0 := by
      have hquad_im := congrArg Complex.im hquad
      rw [show (star (M.map Complex.ofReal *ᵥ v) ⬝ᵥ (M.map Complex.ofReal *ᵥ v)).im = 0 by
        simp [dotProduct, Pi.star_apply, Complex.mul_im, mul_comm],
        Complex.mul_im, hrhs_im, mul_zero, zero_add] at hquad_im
      exact (mul_eq_zero.mp hquad_im.symm).resolve_right ha_re
    refine ⟨hξ2_im, (mul_eq_zero.mp ?_).symm⟩
    have h2 : (ξ ^ 2).im = ξ.re * ξ.im + ξ.im * ξ.re := by simp [sq, Complex.mul_im]
    linarith

private lemma i_mul_sqrt_neg_sq {lam : ℝ} (hlam : lam ≤ 0) :
    (Complex.I * (Real.sqrt (-lam) : ℂ)) ^ 2 = (lam : ℂ) := by
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (neg_nonneg.mpr hlam)]
  push_cast; ring

private lemma blockIndefiniteGEVP_of_nonzero_complex {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin d) ℝ) (v : Fin n ⊕ Fin d → ℝ)
    {lam : ℝ} (hv : ((Matrix.fromCols A R)ᵀ * Matrix.fromCols A R) *ᵥ v =
      lam • (Matrix.indefiniteSignature n d *ᵥ v)) {ξ : ℂ} (hξ_ne : ξ ≠ 0) (hξ2 : ξ ^ 2 = lam) :
    let u : Fin m → ℂ := ξ⁻¹ • ((Matrix.fromCols A R).map Complex.ofReal *ᵥ (Complex.ofReal ∘ v))
    (blockIndefiniteGEVPMatrix A R).map Complex.ofReal *ᵥ Sum.elim (Complex.ofReal ∘ v) u =
      ξ • ((blockIndefiniteGEVPSignature m n d).map Complex.ofReal *ᵥ
        Sum.elim (Complex.ofReal ∘ v) u) := by
  have hvC : ((Matrix.fromCols A R)ᵀ * Matrix.fromCols A R).map Complex.ofReal *ᵥ
      (Complex.ofReal ∘ v) = (lam : ℂ) •
      ((Matrix.indefiniteSignature n d).map Complex.ofReal *ᵥ (Complex.ofReal ∘ v)) := by
    ext k; simpa [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul] using
      congrArg Complex.ofReal (congrFun hv k)
  refine (blockIndefiniteGEVP_complex_iff A R _ _ ξ).mpr
    ⟨?_, by rw [smul_smul, mul_inv_cancel₀ hξ_ne, one_smul]⟩
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← matrix_map_ofReal_mul, hvC, smul_smul, ← hξ2, sq,
    ← mul_assoc, inv_mul_cancel₀ hξ_ne, one_mul]

/-- Every real generalized eigenvalue `λ : ℝ` of `([A, R]ᵀ [A, R], J_{n,d})` lifts to a complex
generalized eigenvector of `(blockIndefiniteGEVPMatrix A R, blockIndefiniteGEVPSignature m n d)`
with eigenvalue `ξ : ℂ` satisfying `ξ ^ 2 = λ` and `ξ.im = 0 ∨ ξ.re = 0`. -/
theorem blockIndefiniteGEVP_of_eigenvalue_complex {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin d) ℝ)
    (v : Fin n ⊕ Fin d → ℝ) {lam : ℝ}
    (hv : ((Matrix.fromCols A R)ᵀ * Matrix.fromCols A R) *ᵥ v =
      lam • (Matrix.indefiniteSignature n d *ᵥ v)) :
    let ξ : ℂ := if 0 ≤ lam then (Real.sqrt lam : ℂ) else Complex.I * (Real.sqrt (-lam) : ℂ)
    ∃ u : Fin m → ℂ,
      (blockIndefiniteGEVPMatrix A R).map Complex.ofReal *ᵥ Sum.elim (Complex.ofReal ∘ v) u =
        ξ • ((blockIndefiniteGEVPSignature m n d).map Complex.ofReal *ᵥ
          Sum.elim (Complex.ofReal ∘ v) u) ∧
      ξ ^ 2 = (lam : ℂ) ∧ (ξ.im = 0 ∨ ξ.re = 0) := by
  intro ξ; let M := Matrix.fromCols A R
  have hξ2 : ξ ^ 2 = (lam : ℂ) := by
    dsimp only [ξ]; split_ifs with hlam
    · rw [← Complex.ofReal_pow, Real.sq_sqrt hlam]
    · exact i_mul_sqrt_neg_sq (le_of_not_ge hlam)
  have hξ_kind : ξ.im = 0 ∨ ξ.re = 0 := by dsimp only [ξ]; split_ifs <;> simp
  by_cases hlam0 : lam = 0
  · subst hlam0
    have hMv0 : M *ᵥ v = 0 := dotProduct_self_eq_zero.mp <| by
      rw [dotProduct_mulVec_comm, Matrix.mulVec_mulVec,
        show (Mᵀ * M) *ᵥ v = 0 by simpa [M] using hv, zero_dotProduct]
    refine ⟨0, (blockIndefiniteGEVP_complex_iff A R _ 0 ξ).mpr ⟨by simp [ξ, Matrix.mulVec_zero],
      by ext i; simpa [ξ, M, Matrix.mulVec, dotProduct, Complex.ofReal_sum,
        Complex.ofReal_mul] using congrArg Complex.ofReal (congrFun hMv0 i)⟩, hξ2, hξ_kind⟩
  · have hξ_ne : ξ ≠ 0 := fun h0 ↦
      hlam0 (Complex.ofReal_eq_zero.mp (by rw [← hξ2, h0, zero_pow two_ne_zero]))
    exact ⟨_, blockIndefiniteGEVP_of_nonzero_complex A R v hv hξ_ne hξ2, hξ2, hξ_kind⟩

/-- Negative generalized eigenvalues `λ < 0` of `([A, R]ᵀ [A, R], J_{n,d})` lift to purely
imaginary generalized eigenvectors of the augmented block pencil with `ξ = i √(-λ)`. -/
theorem blockIndefiniteGEVP_of_neg_eigenvalue_complex {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin d) ℝ)
    (v : Fin n ⊕ Fin d → ℝ) {lam : ℝ} (hlam : lam < 0)
    (hv : ((Matrix.fromCols A R)ᵀ * Matrix.fromCols A R) *ᵥ v =
      lam • (Matrix.indefiniteSignature n d *ᵥ v)) :
    let ξ : ℂ := Complex.I * (Real.sqrt (-lam) : ℂ)
    let u : Fin m → ℂ := ξ⁻¹ • ((Matrix.fromCols A R).map Complex.ofReal *ᵥ (Complex.ofReal ∘ v))
    (blockIndefiniteGEVPMatrix A R).map Complex.ofReal *ᵥ Sum.elim (Complex.ofReal ∘ v) u =
      ξ • ((blockIndefiniteGEVPSignature m n d).map Complex.ofReal *ᵥ
        Sum.elim (Complex.ofReal ∘ v) u) ∧
      ξ ^ 2 = (lam : ℂ) ∧ ξ.re = 0 := by
  intro ξ u
  exact ⟨blockIndefiniteGEVP_of_nonzero_complex A R v hv (mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hlam)).ne'))
    (i_mul_sqrt_neg_sq hlam.le), i_mul_sqrt_neg_sq hlam.le, by simp [ξ]⟩

end BlockIndefiniteGEVP

section SingularValueFormula

private lemma isHermitian_eigenvalues₀_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian) (hXY : X = Y) :
    hX.eigenvalues₀ = hY.eigenvalues₀ := by subst hXY; rfl

private lemma replicateCol_mul_pinv {m : ℕ} (r : Fin m → ℝ) (hr : r ≠ 0) :
    Matrix.replicateCol (Fin 1) r * (Matrix.replicateCol (Fin 1) r).pinv =
      (‖WithLp.toLp 2 r‖ ^ 2)⁻¹ • Matrix.vecMulVec r r := by
  let R1 := Matrix.replicateCol (Fin 1) r; let ρ := ‖WithLp.toLp 2 r‖
  have hρ : 0 < ρ := norm_pos_iff.mpr fun h0 ↦ hr (by simpa using congrArg WithLp.ofLp h0)
  have hρ2_ne : ρ ^ 2 ≠ 0 := (sq_pos_of_pos hρ).ne'
  have hMP : Matrix.IsMoorePenroseInverse R1 ((ρ ^ 2)⁻¹ • R1ᵀ) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc R1 * ((ρ ^ 2)⁻¹ • R1ᵀ) * R1
          = (ρ ^ 2)⁻¹ • (R1 * (R1ᵀ * R1)) := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = (ρ ^ 2)⁻¹ • (R1 * ((ρ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
              rw [transpose_replicateCol_mul_self r]
        _ = R1 := by
              rw [Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hρ2_ne, one_smul]
    · calc ((ρ ^ 2)⁻¹ • R1ᵀ) * R1 * ((ρ ^ 2)⁻¹ • R1ᵀ)
          = (ρ ^ 2)⁻¹ • (((ρ ^ 2)⁻¹ • (R1ᵀ * R1)) * R1ᵀ) := by
              simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
        _ = (ρ ^ 2)⁻¹ • (((ρ ^ 2)⁻¹ • ((ρ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) * R1ᵀ) := by
              rw [transpose_replicateCol_mul_self r]
        _ = (ρ ^ 2)⁻¹ • R1ᵀ := by rw [smul_smul, inv_mul_cancel₀ hρ2_ne, one_smul, Matrix.one_mul]
    · rw [Matrix.mul_smul]
      exact (Matrix.posSemidef_self_mul_conjTranspose R1).isHermitian.smul (IsSelfAdjoint.all _)
    · rw [Matrix.smul_mul, transpose_replicateCol_mul_self r, smul_smul, inv_mul_cancel₀ hρ2_ne,
        one_smul]; exact Matrix.isHermitian_one
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr hMP, Matrix.mul_smul, replicateCol_mul_transpose]

/-- Waldén–Karlson–Sun singular value formula for a single right-hand side `r : Fin m → ℝ`:
`μ(A, [r]) = min ‖r‖₂ (σ_{m-1}([A, ‖r‖₂ (I - r r†)]))`. -/
theorem lsBinaryBackwardError_replicateCol_eq_min_singularValue {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) :
    let R1 : Matrix (Fin m) (Fin 1) ℝ := Matrix.replicateCol (Fin 1) r
    let M : Matrix (Fin m) (Fin n ⊕ Fin m) ℝ :=
      Matrix.fromCols A (‖WithLp.toLp 2 r‖ • (1 - R1 * R1.pinv))
    Matrix.lsBinaryBackwardError A R1 =
      min ‖WithLp.toLp 2 r‖ ((Matrix.toEuclideanLin M).singularValues (m - 1)) := by
  intro R1 M; by_cases hr : r = 0
  · subst hr; have hR0 : R1 = 0 := by ext i j; simp [R1]
    rw [hR0, Matrix.lsBinaryBackwardError_zero_right, WithLp.toLp_zero, norm_zero]
    exact (min_eq_left (LinearMap.singularValues_nonneg _ _)).symm
  · have hm : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ hr (by subst hm0; exact Subsingleton.elim r 0)
    let ρ := ‖WithLp.toLp 2 r‖
    have hρ : 0 < ρ := norm_pos_iff.mpr fun h0 ↦ hr (by simpa using congrArg WithLp.ofLp h0)
    have hρ2_ne : ρ ^ 2 ≠ 0 := (sq_pos_of_pos hρ).ne'
    have hR1_norm : ‖R1‖ ^ 2 = ρ ^ 2 := frobenius_norm_sq_replicateCol r
    let Q := 1 - R1 * R1.pinv; let H := A * Aᵀ - R1 * R1ᵀ
    let D : Matrix (Fin m) (Fin m) ℝ := (ρ ^ 2) • 1
    have hH := Matrix.isHermitian_sub_mul_transpose A R1
    have hD : D.IsHermitian := Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)
    have hMMT_eq : M * Mᵀ = H + D := by
      rw [show M * Mᵀ = A * Aᵀ + (ρ • Q) * (ρ • Q)ᵀ by
          dsimp only [M, Q, ρ]; simp only [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows],
        show (ρ • Q) * (ρ • Q)ᵀ = D - R1 * R1ᵀ by
          rw [Matrix.transpose_smul, (Matrix.isSymm_one_sub_mul_pinv R1).eq, Matrix.mul_smul,
            Matrix.smul_mul, smul_smul, ← sq, Matrix.one_sub_mul_pinv_mul_self R1]
          dsimp only [Q, D]; rw [smul_sub, replicateCol_mul_pinv r hr, smul_smul,
            mul_inv_cancel₀ hρ2_ne, one_smul, replicateCol_mul_transpose]]
      simp only [H, sub_eq_add_neg, add_assoc, add_comm D]
    have hMMT : (M * Mᵀ).IsHermitian := by rw [hMMT_eq]; exact hH.add hD
    have hcard_m : Fintype.card (Fin m) = m := Fintype.card_fin m
    have hD_eig : ∀ j : Fin (Fintype.card (Fin m)), hD.eigenvalues₀ j = ρ ^ 2 := fun j ↦ by
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
      have hv_ne : (⇑(hD.eigenvectorBasis (e j)) : Fin m → ℝ) ≠ 0 := fun h0 ↦
        hD.eigenvectorBasis.orthonormal.ne_zero (e j) (by ext i; exact congrFun h0 i)
      simpa [Matrix.IsHermitian.eigenvalues, e] using smul_left_injective ℝ hv_ne
        ((hD.mulVec_eigenvectorBasis (e j)).symm.trans
          (by rw [Matrix.smul_mulVec, Matrix.one_mulVec]))
    have hMMT_eig : ∀ k : Fin (Fintype.card (Fin m)),
        hMMT.eigenvalues₀ k = hH.eigenvalues₀ k + ρ ^ 2 := fun k ↦ by
      rw [isHermitian_eigenvalues₀_congr hMMT (hH.add hD) hMMT_eq]
      have hle := hH.eigenvalues₀_add_le hD (i := k) (j := ⟨0, by omega⟩) (k := k) (by simp)
      have hge := hH.le_eigenvalues₀_add hD (i := k) (j := ⟨m - 1, by omega⟩) (k := k)
        (by simp; omega)
      rw [hD_eig ⟨0, by omega⟩] at hle; rw [hD_eig ⟨m - 1, by omega⟩] at hge; linarith
    have hneg_le : hH.negInertia ≤ 1 := (hH.negInertia_le_rank_of_add_posSemidef
      (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose R1)
      (by simpa [H, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose A)).trans
      ((Matrix.rank_mul_le_left R1 R1ᵀ).trans (by simpa using Matrix.rank_le_card_width R1))
    have hnonneg_prefix :
        ∀ k : Fin (Fintype.card (Fin m)), k.1 < m - 1 → 0 ≤ hH.eigenvalues₀ k := by
      intro k hk; by_contra hlt; push Not at hlt
      let i₀ : Fin (Fintype.card (Fin m)) := ⟨0, by omega⟩
      let i₁ : Fin (Fintype.card (Fin m)) := ⟨1, by omega⟩
      have hk_rev : i₁ ≤ k.rev := Fin.mk_le_mk.mpr (by simp; omega)
      have h0_lt : i₀ < i₁ := Fin.mk_lt_mk.mpr (by simp)
      have hsub : {i₀, i₁} ⊆
          Finset.univ.filter (fun i : Fin (Fintype.card (Fin m)) ↦ hH.eigenvaluesInc i < 0) := by
        intro i hi; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ i, ?_⟩
        have hik : i ≤ k.rev := by
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact h0_lt.le.trans hk_rev
          · rw [Finset.mem_singleton.mp hi']; exact hk_rev
        have hmono := hH.eigenvaluesInc_mono hik
        rw [Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀] at hmono
        exact hmono.trans_lt hlt
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair h0_lt.ne, ← hH.negInertia_eq_card_eigenvaluesInc] at hle; omega
    let k₀ : Fin (Fintype.card (Fin m)) := ⟨m - 1, by omega⟩
    have hsum_neg : ∑ i : Fin m, min (hH.eigenvalues i) 0 = min (hH.eigenvalues₀ k₀) 0 := by
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
      have he : ∑ i : Fin m, min (hH.eigenvalues i) 0 =
          ∑ k : Fin (Fintype.card (Fin m)), min (hH.eigenvalues₀ k) 0 :=
        (Fintype.sum_equiv e _ _ fun k ↦ by simp [Matrix.IsHermitian.eigenvalues, e]).symm
      rw [he, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀),
        Finset.sum_eq_zero (fun k hk ↦ min_eq_right (hnonneg_prefix k
          (by have : k.1 ≠ m - 1 := fun h ↦ Finset.ne_of_mem_erase hk (Fin.ext h); omega))),
        add_zero]
    have hsv_sq : (Matrix.toEuclideanLin M).singularValues (m - 1) ^ 2 = hMMT.eigenvalues₀ k₀ := by
      have hm_dim := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m)
      have hop : (Matrix.toEuclideanLin M) ∘ₗ LinearMap.adjoint (Matrix.toEuclideanLin M) =
          Matrix.toEuclideanLin (M * Mᵀ) := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial]; ext x i; simp [Matrix.mulVec_mulVec]
      refine ((Matrix.toEuclideanLin M).sq_singularValues_eq_eigenvalues_self_comp_adjoint
        hm_dim (i := m - 1) (Nat.sub_lt hm zero_lt_one)).trans ((le_antisymm
          (LinearMap.IsSymmetric.eigenvalue_mono _ (Matrix.isSymmetric_toEuclideanLin_iff.mpr hMMT)
            hm_dim (fun x ↦ by rw [hop]) _)
          (LinearMap.IsSymmetric.eigenvalue_mono (Matrix.isSymmetric_toEuclideanLin_iff.mpr hMMT)
            _ hm_dim (fun x ↦ by rw [hop]) _)).trans ?_)
      exact (LinearMap.IsSymmetric.eigenvalues_cast (Matrix.isSymmetric_toEuclideanLin_iff.mpr hMMT)
        finrank_euclideanSpace hm_dim hcard_m k₀).symm
    have hsq_eq : Matrix.lsBinaryBackwardError A R1 ^ 2 =
        (min ρ ((Matrix.toEuclideanLin M).singularValues (m - 1))) ^ 2 := by
      rw [Matrix.lsBinaryBackwardError_sq_eq_frobenius_add_negEigSum, hR1_norm, hsum_neg,
        add_min, add_zero, add_comm (ρ ^ 2), ← hMMT_eig k₀, ← hsv_sq, min_comm]
      rcases le_total ρ ((Matrix.toEuclideanLin M).singularValues (m - 1)) with hle | hle
      · rw [min_eq_left hle, min_eq_left (pow_le_pow_left₀ hρ.le hle 2)]
      · rw [min_eq_right hle,
          min_eq_right (pow_le_pow_left₀ (LinearMap.singularValues_nonneg _ _) hle 2)]
    exact (sq_eq_sq₀ (Matrix.lsBinaryBackwardError_nonneg A R1)
      (le_min hρ.le (LinearMap.singularValues_nonneg _ _))).mp hsq_eq

end SingularValueFormula

section GEVPAndSecular

/-- Symmetric `(n + 1) × (n + 1)` matrix `[[Aᵀ A + ‖r‖₂² I_n, Aᵀ r], [rᵀ A, 0]]`. -/
@[expose] noncomputable def gevpMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) :
    Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks (Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
    (Aᵀ * Matrix.replicateCol (Fin 1) r) ((Matrix.replicateCol (Fin 1) r)ᵀ * A) 0

/-- Definitional expansion of `gevpMatrix`. -/
theorem gevpMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) : gevpMatrix A r =
    Matrix.fromBlocks (Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
      (Aᵀ * Matrix.replicateCol (Fin 1) r) ((Matrix.replicateCol (Fin 1) r)ᵀ * A) 0 := rfl

/-- `gevpMatrix A r` is symmetric. -/
theorem isSymm_gevpMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) :
    (gevpMatrix A r).IsSymm := by
  rw [gevpMatrix_def, Matrix.IsSymm, Matrix.fromBlocks_transpose]; simp [Matrix.transpose_mul]

private lemma gevpMatrix_eq_gram_add_smul {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) :
    let R1 := Matrix.replicateCol (Fin 1) r
    gevpMatrix A r = (Matrix.fromCols A R1)ᵀ * Matrix.fromCols A R1 +
      (‖WithLp.toLp 2 r‖ ^ 2) • Matrix.indefiniteSignature n 1 := by
  intro R1; dsimp only [R1]
  rw [gevpMatrix_def, Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols,
    transpose_replicateCol_mul_self, Matrix.indefiniteSignature_def, Matrix.fromBlocks_smul,
    Matrix.fromBlocks_add]; simp

private lemma gevpMatrix_sub_smul_indefiniteSignature {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) (μ : ℝ) :
    gevpMatrix A r - (μ ^ 2) • Matrix.indefiniteSignature n 1 = Matrix.fromBlocks
        (Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2 - μ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
        (Aᵀ * Matrix.replicateCol (Fin 1) r)
        ((Matrix.replicateCol (Fin 1) r)ᵀ * A) ((μ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  ext (i | i) (j | j) <;>
    (try by_cases hij : i = j) <;> simp [gevpMatrix_def, *, sub_eq_add_neg, add_assoc]

/-- Characteristic polynomial factorization of `J_{n,1} * gevpMatrix A r`. -/
theorem charpoly_indefiniteSignature_mul_gevpMatrix {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) :
    (Matrix.indefiniteSignature n 1 * gevpMatrix A r).charpoly = ∏ k : Fin (n + 1),
        (Polynomial.X - Polynomial.C (‖WithLp.toLp 2 r‖ ^ 2 +
          Matrix.indefinitePencilEigenvalues₀ n 1
            ((Matrix.fromCols A (Matrix.replicateCol (Fin 1) r))ᵀ *
              Matrix.fromCols A (Matrix.replicateCol (Fin 1) r)) k)) := by
  let R1 := Matrix.replicateCol (Fin 1) r; let G := (Matrix.fromCols A R1)ᵀ * Matrix.fromCols A R1
  have hG : G.PosSemidef := by
    simpa only [G, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (Matrix.fromCols A R1)
  rw [gevpMatrix_eq_gram_add_smul A r, Matrix.mul_add, Matrix.mul_smul,
    Matrix.indefiniteSignature_mul_self, charpoly_add_smul_one,
    charpoly_indefiniteSignature_mul_posSemidef n 1 hG, Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  dsimp only [G, R1]; simp [Polynomial.sub_comp, sub_sub, add_comm]

private lemma lsBinaryBackwardError_sq_replicateCol_eq_add_last {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) :
    let R1 := Matrix.replicateCol (Fin 1) r; let G := (Matrix.fromCols A R1)ᵀ * Matrix.fromCols A R1
    Matrix.lsBinaryBackwardError A R1 ^ 2 = ‖WithLp.toLp 2 r‖ ^ 2 +
        Matrix.indefinitePencilEigenvalues₀ n 1 G ⟨n, Nat.lt_succ_self n⟩ := by
  intro R1 G
  let Gε : ℝ → Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ := fun ε ↦
    (Matrix.fromCols (perturbA (d := 1) A ε) (perturbR (n := n) R1 ε))ᵀ *
      Matrix.fromCols (perturbA (d := 1) A ε) (perturbR (n := n) R1 ε)
  have hGε_eq : ∀ ε : ℝ, Gε ε = G + (ε ^ 2) • 1 := fun ε ↦ by
    ext (i | i) (j | j)
    · by_cases hij : i = j <;> simp [Gε, G, perturbA, perturbR, Matrix.mul_apply,
        Fintype.sum_sum_type, Matrix.one_apply, hij, eq_comm, sq]
    · simp [Gε, G, perturbA, perturbR, Matrix.mul_apply, Fintype.sum_sum_type]
    · simp [Gε, G, perturbA, perturbR, Matrix.mul_apply, Fintype.sum_sum_type]
    · fin_cases i; fin_cases j
      simp [Gε, G, perturbA, perturbR, Matrix.mul_apply, Fintype.sum_sum_type]; ring
  have hGε_cont : Continuous Gε := by
    rw [show Gε = fun ε : ℝ ↦ G + (ε ^ 2) • 1 from funext hGε_eq]
    exact continuous_const.add ((continuous_id.pow 2).smul continuous_const)
  have hsqrt_cont : Continuous (fun ε : ℝ ↦ CFC.sqrt (Gε ε)) :=
    Matrix.continuousOn_cfc_sqrt.comp_continuous hGε_cont fun ε ↦ by
      rw [Set.mem_ofPred_eq]; dsimp only [Gε]
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self
          (Matrix.fromCols (perturbA (d := 1) A ε) (perturbR (n := n) R1 ε))
  let Hε := fun ε : ℝ ↦ CFC.sqrt (Gε ε) * Matrix.indefiniteSignature n 1 * (CFC.sqrt (Gε ε))ᵀ
  let hHε : ∀ ε : ℝ, (Hε ε).IsHermitian := fun ε ↦ Matrix.isHermitian_mul_mul_transpose
    (CFC.sqrt (Gε ε)) (Matrix.isHermitian_indefiniteSignature n 1)
  have heig_cont : Continuous (fun ε : ℝ ↦
      Matrix.indefinitePencilEigenvalues₀ n 1 (Gε ε) ⟨n, Nat.lt_succ_self n⟩) := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n ⊕ Fin 1)))
    let idx := e (Fin.cast (by simp) (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)))
    rw [show (fun ε : ℝ ↦ Matrix.indefinitePencilEigenvalues₀ n 1 (Gε ε) ⟨n, Nat.lt_succ_self n⟩) =
        fun ε : ℝ ↦ (hHε ε).eigenvalues idx from funext fun ε ↦ by
      simp [Hε, Matrix.indefinitePencilEigenvalues₀_def, Matrix.IsHermitian.eigenvalues, idx, e]]
    exact (continuous_apply idx).comp (Matrix.continuous_eigenvalues.comp (Continuous.subtype_mk
      ((hsqrt_cont.mul continuous_const).mul (continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply i).comp ((continuous_apply j).comp hsqrt_cont))) hHε))
  let u : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hlhs_lim := ((Matrix.tendsto_lsBinaryBackwardError_perturb A R1).comp
    tendsto_inv_nat_add_one).pow 2
  have hRε_lim : Tendsto (fun k : ℕ ↦ ‖perturbR (n := n) R1 (u k)‖ ^ 2) atTop
      (𝓝 (‖WithLp.toLp 2 r‖ ^ 2)) := by
    rw [show (fun k : ℕ ↦ ‖perturbR (n := n) R1 (u k)‖ ^ 2) = fun k ↦ ‖R1‖ ^ 2 + (1 : ℕ) * u k ^ 2
      from funext fun k ↦ frobenius_norm_sq_R_perturb R1 (u k), frobenius_norm_sq_replicateCol r]
    exact tendsto_const_add_const_mul_sq tendsto_inv_nat_add_one _ _
  have hrhs_lim : Tendsto (fun k : ℕ ↦ ‖perturbR (n := n) R1 (u k)‖ ^ 2 +
      Matrix.indefinitePencilEigenvalues₀ n 1 (Gε (u k)) ⟨n, Nat.lt_succ_self n⟩) atTop
      (𝓝 (‖WithLp.toLp 2 r‖ ^ 2 +
        Matrix.indefinitePencilEigenvalues₀ n 1 G ⟨n, Nat.lt_succ_self n⟩)) :=
    hRε_lim.add (by
      rw [← show Gε 0 = G by simp [hGε_eq]]
      exact heig_cont.continuousAt.tendsto.comp tendsto_inv_nat_add_one)
  refine tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun k ↦ ?_)
  have hinj := Matrix.mulVec_fromCols_fromRows_perturb_injective A R1 (by positivity : u k ≠ 0)
  have heq := (lsBinaryBackwardError_sq_eq_sum_neg_of_injective
    (perturbA (d := 1) A (u k)) (perturbR (n := n) R1 (u k)) hinj).symm
  dsimp only [Gε, perturbA, perturbR, u] at heq ⊢
  simpa only [Fin.sum_univ_one, Fin.val_zero, add_zero, Function.comp_def] using heq

/-- Variational generalized eigenvalue characterization for a single right-hand side:
`μ(A, [r])²` is the least generalized eigenvalue of `(gevpMatrix A r, J_{n,1})`. -/
theorem isLeast_genEigenvalues_gevpMatrix {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) :
    IsLeast
      {γ : ℝ | ∃ v : Fin n ⊕ Fin 1 → ℝ, v ≠ 0 ∧
        gevpMatrix A r *ᵥ v = γ • (Matrix.indefiniteSignature n 1 *ᵥ v)}
      (Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r) ^ 2) := by
  let R1 := Matrix.replicateCol (Fin 1) r; let G := (Matrix.fromCols A R1)ᵀ * Matrix.fromCols A R1
  have hmem_iff : ∀ γ : ℝ, (∃ v : Fin n ⊕ Fin 1 → ℝ, v ≠ 0 ∧
        gevpMatrix A r *ᵥ v = γ • (Matrix.indefiniteSignature n 1 *ᵥ v)) ↔ ∃ k : Fin (n + 1),
        γ = ‖WithLp.toLp 2 r‖ ^ 2 + Matrix.indefinitePencilEigenvalues₀ n 1 G k := fun γ ↦ by
    rw [exists_mulVec_eq_smul_indefiniteSignature_iff, charpoly_indefiniteSignature_mul_gevpMatrix,
      Polynomial.eval_prod, Finset.prod_eq_zero_iff]; simp [G, R1, sub_eq_zero]
  rw [lsBinaryBackwardError_sq_replicateCol_eq_add_last A r]
  refine ⟨(hmem_iff _).mpr ⟨⟨n, Nat.lt_succ_self n⟩, rfl⟩, fun γ hγ ↦ ?_⟩
  obtain ⟨k, rfl⟩ := (hmem_iff γ).mp hγ
  have hanti : Matrix.indefinitePencilEigenvalues₀ n 1 G ⟨n, Nat.lt_succ_self n⟩ ≤
      Matrix.indefinitePencilEigenvalues₀ n 1 G k :=
    Matrix.indefinitePencilEigenvalues₀_antitone n 1 G (Fin.le_last k)
  linarith

/-- Generalized eigenvalue formula for the single-right-hand-side binary backward error:
`μ(A, [r]) = √(inf {γ | ∃ v ≠ 0, gevpMatrix A r *ᵥ v = γ • (J_{n,1} *ᵥ v)})`. -/
theorem lsBinaryBackwardError_replicateCol_eq_sqrt_sInf_genEigenvalues {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) :
    Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r) =
      Real.sqrt (sInf {γ : ℝ | ∃ v : Fin n ⊕ Fin 1 → ℝ, v ≠ 0 ∧
        gevpMatrix A r *ᵥ v = γ • (Matrix.indefiniteSignature n 1 *ᵥ v)}) := by
  rw [(isLeast_genEigenvalues_gevpMatrix A r).csInf_eq,
    Real.sqrt_sq (Matrix.lsBinaryBackwardError_nonneg A _)]

/-- Secular determinant equivalence: `μ²` is a generalized eigenvalue of
`(gevpMatrix A r, J_{n,1})` if and only if
`det [[Aᵀ A + (‖r‖₂² - μ²) I_n, Aᵀ r], [rᵀ A, μ²]] = 0`. -/
theorem det_gevpMatrix_sub_smul_eq_zero_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) (μ : ℝ) :
    (Matrix.fromBlocks
      (Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2 - μ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
      (Aᵀ * Matrix.replicateCol (Fin 1) r) ((Matrix.replicateCol (Fin 1) r)ᵀ * A)
      ((μ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))).det = 0 ↔ ∃ v : Fin n ⊕ Fin 1 → ℝ, v ≠ 0 ∧
        gevpMatrix A r *ᵥ v = (μ ^ 2) • (Matrix.indefiniteSignature n 1 *ᵥ v) := by
  rw [← gevpMatrix_sub_smul_indefiniteSignature, ← Matrix.exists_mulVec_eq_zero_iff]
  exact exists_congr fun v ↦ and_congr_right fun _ ↦ by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero]

end GEVPAndSecular

section FixedPointCharacterization

private noncomputable abbrev shiftedGram {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2 - t) • (1 : Matrix (Fin n) (Fin n) ℝ)

private lemma posDef_transpose_mul_self_add_smul_one {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (Aᵀ * A + δ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  rw [add_comm]; exact (Matrix.PosDef.one.smul hδ).add_posSemidef (by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A)

private lemma mulVec_pinv_transpose_mul_self_mulVec {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) {t : ℝ} (ht : t ≤ ‖WithLp.toLp 2 r‖ ^ 2) :
    shiftedGram A r t *ᵥ ((shiftedGram A r t).pinv *ᵥ (Aᵀ *ᵥ r)) = Aᵀ *ᵥ r := by
  by_cases hlt : t < ‖WithLp.toLp 2 r‖ ^ 2
  · have hK_pd := posDef_transpose_mul_self_add_smul_one A (sub_pos.mpr hlt)
    rw [Matrix.IsUnit.pinv_eq_inv hK_pd.isUnit, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hK_pd.isUnit),
      Matrix.one_mulVec]
  · have hnorm := transpose_mul_self_mul_pinv A
    rw [show shiftedGram A r t = Aᵀ * A by simp [shiftedGram, le_antisymm ht (not_lt.mp hlt)]]
    calc (Aᵀ * A) *ᵥ ((Aᵀ * A).pinv *ᵥ (Aᵀ *ᵥ r))
        = (Aᵀ * A) *ᵥ ((Aᵀ * A).pinv *ᵥ ((Aᵀ * A * A.pinv) *ᵥ r)) := by rw [hnorm]
      _ = ((Aᵀ * A) * (Aᵀ * A).pinv * (Aᵀ * A)) *ᵥ (A.pinv *ᵥ r) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Aᵀ *ᵥ r := by rw [Matrix.mul_pinv_mul_self, Matrix.mulVec_mulVec, hnorm]

private lemma dotProduct_pinv_eq_norm_sq_of_sq_eq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ)
    (ht_eq : Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r) ^ 2 =
      ‖WithLp.toLp 2 r‖ ^ 2) :
    dotProduct (Aᵀ *ᵥ r) ((Aᵀ * A).pinv *ᵥ (Aᵀ *ᵥ r)) = ‖WithLp.toLp 2 r‖ ^ 2 := by
  let R1 := Matrix.replicateCol (Fin 1) r; let hH := Matrix.isHermitian_sub_mul_transpose A R1
  have hsum0 : ∑ i : Fin m, min (hH.eigenvalues i) 0 = 0 := by
    have hspec := Matrix.lsBinaryBackwardError_sq_eq_frobenius_add_negEigSum A R1
    rw [ht_eq, frobenius_norm_sq_replicateCol r] at hspec; linarith
  have hH_psd : (A * Aᵀ - R1 * R1ᵀ).PosSemidef :=
    hH.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦ by
      have hle := (Finset.sum_eq_zero_iff_of_nonpos
        (fun j _ ↦ min_le_right (hH.eigenvalues j) (0 : ℝ))).mp hsum0 i (Finset.mem_univ i)
      exact (le_total (0 : ℝ) (hH.eigenvalues i)).elim id fun h ↦ (min_eq_left h ▸ hle).ge
  let z := (1 - A * A.pinv) *ᵥ r; have hnorm := transpose_mul_self_mul_pinv A
  have hAtz : Aᵀ *ᵥ z = 0 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hnorm, sub_self,
      Matrix.zero_mulVec]
  have hrz : dotProduct r z = 0 := by
    have hq := hH_psd.dotProduct_mulVec_nonneg z
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, dotProduct_mul_transpose_mulVec A z,
      dotProduct_mul_transpose_mulVec R1 z, hAtz, dotProduct_zero,
      show dotProduct (R1ᵀ *ᵥ z) (R1ᵀ *ᵥ z) = dotProduct r z ^ 2 by
        have hR1z : (R1ᵀ *ᵥ z) 0 = dotProduct r z := by simp [R1, Matrix.mulVec, dotProduct]
        simp [dotProduct, hR1z, sq]] at hq; nlinarith
  have hAApinvr : (A * A.pinv) *ᵥ r = r := by
    simpa [z, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm] using
      dotProduct_self_eq_zero.mp ((dotProduct_proj_self (1 - A * A.pinv)
        (Matrix.isSymm_one_sub_mul_pinv A).eq (Matrix.one_sub_mul_pinv_mul_self A) r).trans hrz)
  let y := (Aᵀ * A).pinv *ᵥ (Aᵀ *ᵥ r)
  have hAy : A *ᵥ y = r := by
    have hAA : (A.pinv)ᵀ * (Aᵀ * A) = A := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using
        congrArg Matrix.transpose hnorm
    have hAtAy : (Aᵀ * A) *ᵥ y = Aᵀ *ᵥ r := by
      simpa only [shiftedGram, sub_self, zero_smul, add_zero] using
        mulVec_pinv_transpose_mul_self_mulVec A r le_rfl
    rw [← hAA, ← Matrix.mulVec_mulVec, hAtAy, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      (Matrix.isSymm_mul_pinv A).eq, hAApinvr]
  rw [(dotProduct_mulVec_eq r A y).symm, hAy, EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]

private lemma fixedPoint_sq_eq_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) :
    let R1 := Matrix.replicateCol (Fin 1) r; let t := Matrix.lsBinaryBackwardError A R1 ^ 2
    t = dotProduct r (A *ᵥ ((shiftedGram A r t).pinv *ᵥ (Aᵀ *ᵥ r))) := by
  intro R1 t; let K := shiftedGram A r t
  have hKt : Kᵀ = K := by simp [K, shiftedGram, Matrix.transpose_add, Matrix.transpose_mul]
  have ht_le : t ≤ ‖WithLp.toLp 2 r‖ ^ 2 := pow_le_pow_left₀
    (Matrix.lsBinaryBackwardError_nonneg A R1)
    (frobenius_norm_replicateCol r ▸ Matrix.lsBinaryBackwardError_le_frobenius A R1) 2
  have hK_range := mulVec_pinv_transpose_mul_self_mulVec A r ht_le
  obtain ⟨v, hv_ne, hv_eig⟩ := (isLeast_genEigenvalues_gevpMatrix A r).1
  have hsub0 : (gevpMatrix A r - t • Matrix.indefiniteSignature n 1) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hv_eig, sub_self]
  let v₁ : Fin n → ℝ := fun i ↦ v (Sum.inl i); let v₂ : Fin 1 → ℝ := fun j ↦ v (Sum.inr j)
  have hv_split : v = Sum.elim v₁ v₂ := by ext (i | j) <;> rfl
  rw [gevpMatrix_sub_smul_indefiniteSignature, hv_split, fromBlocks_mulVec_sumElim] at hsub0
  have htop : K *ᵥ v₁ + (Aᵀ * R1) *ᵥ v₂ = 0 := funext fun i ↦ congrFun hsub0 (Sum.inl i)
  have hbot : (R1ᵀ * A) *ᵥ v₁ + (t • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ v₂ = 0 :=
    funext fun j ↦ congrFun hsub0 (Sum.inr j)
  have hAtr_col : (Aᵀ * R1) *ᵥ v₂ = v₂ 0 • (Aᵀ *ᵥ r) := by
    ext i; simp [R1, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hrtA_row : ((R1ᵀ * A) *ᵥ v₁) 0 = dotProduct (Aᵀ *ᵥ r) v₁ := by
    simp only [R1, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.replicateCol_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  change t = r ⬝ᵥ (A *ᵥ (K.pinv *ᵥ (Aᵀ *ᵥ r))); rw [dotProduct_mulVec_eq r A _]
  by_cases hv₂ : v₂ 0 = 0
  · have hv₂_zero : v₂ = 0 := by ext j; fin_cases j; exact hv₂
    have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ hv_ne (by rw [hv_split, h0, hv₂_zero]; ext (i | j) <;> rfl)
    rw [hv₂_zero, Matrix.mulVec_zero, add_zero] at htop
    have hquad : 0 = dotProduct (A *ᵥ v₁) (A *ᵥ v₁) +
        (‖WithLp.toLp 2 r‖ ^ 2 - t) * dotProduct v₁ v₁ := by
      have h0 : dotProduct v₁ (K *ᵥ v₁) = 0 := by rw [htop, dotProduct_zero]
      simp only [K, shiftedGram, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec v₁ Aᵀ A,
        dotProduct_mulVec_eq v₁ Aᵀ (A *ᵥ v₁), Matrix.transpose_transpose] at h0; exact h0.symm
    have hv₁_pos : 0 < dotProduct v₁ v₁ := lt_of_le_of_ne
      (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      (fun h0 ↦ hv₁_ne (dotProduct_self_eq_zero.mp h0.symm))
    have ht_eq : t = ‖WithLp.toLp 2 r‖ ^ 2 := by
      have h1 : 0 ≤ dotProduct (A *ᵥ v₁) (A *ᵥ v₁) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      nlinarith [sub_nonneg.mpr ht_le]
    rw [show K = Aᵀ * A by simp [K, shiftedGram, ht_eq], ht_eq]
    exact (dotProduct_pinv_eq_norm_sq_of_sq_eq A r ht_eq).symm
  · rw [hAtr_col] at htop; let c := v₂ 0; let u : Fin n → ℝ := (-c⁻¹) • v₁
    have hKu : K *ᵥ u = Aᵀ *ᵥ r := by
      rw [Matrix.mulVec_smul, eq_neg_of_add_eq_zero_left htop, smul_neg, neg_smul, neg_neg,
        smul_smul, inv_mul_cancel₀ hv₂, one_smul]
    have hbot0 : dotProduct (Aᵀ *ᵥ r) v₁ + t * c = 0 := by
      simpa [hrtA_row, Matrix.smul_mulVec, Matrix.one_mulVec, smul_eq_mul] using congrFun hbot 0
    have hdot_u : dotProduct (Aᵀ *ᵥ r) u = t := by
      rw [dotProduct_smul, smul_eq_mul, eq_neg_of_add_eq_zero_left hbot0]
      field_simp [hv₂]; exact mul_div_cancel_left₀ t hv₂
    calc t = (K *ᵥ (K.pinv *ᵥ (Aᵀ *ᵥ r))) ⬝ᵥ u := by rw [hK_range, hdot_u]
      _ = (Aᵀ *ᵥ r) ⬝ᵥ (K.pinv *ᵥ (Aᵀ *ᵥ r)) := by rw [dotProduct_mulVec_comm u K _, hKt, hKu]

private lemma lsBinaryBackwardError_le_of_fixedPoint_pinv {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (heq : μ ^ 2 = dotProduct r (A *ᵥ ((shiftedGram A r (μ ^ 2)).pinv *ᵥ (Aᵀ *ᵥ r)))) :
    Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r) ≤ μ := by
  let R1 := Matrix.replicateCol (Fin 1) r
  by_cases hgt : ‖WithLp.toLp 2 r‖ < μ
  · exact (frobenius_norm_replicateCol r ▸ Matrix.lsBinaryBackwardError_le_frobenius A R1).trans
      hgt.le
  · let K := shiftedGram A r (μ ^ 2); let x := K.pinv *ᵥ (Aᵀ *ᵥ r)
    let v : Fin n ⊕ Fin 1 → ℝ := Sum.elim (-x) (fun _ ↦ 1)
    have hv_eig : gevpMatrix A r *ᵥ v = (μ ^ 2) • (Matrix.indefiniteSignature n 1 *ᵥ v) := by
      rw [← sub_eq_zero, ← Matrix.smul_mulVec, ← Matrix.sub_mulVec,
        gevpMatrix_sub_smul_indefiniteSignature, fromBlocks_mulVec_sumElim]
      ext (i | j)
      · exact congrFun (by
          rw [Matrix.mulVec_neg,
            mulVec_pinv_transpose_mul_self_mulVec A r (pow_le_pow_left₀ hμ (not_lt.mp hgt) 2),
            show (Aᵀ * R1) *ᵥ (fun _ : Fin 1 ↦ 1) = Aᵀ *ᵥ r by
              ext k; simp [R1, Matrix.mul_apply, Matrix.mulVec, dotProduct], neg_add_cancel] :
          K *ᵥ (-x) + (Aᵀ * R1) *ᵥ (fun _ : Fin 1 ↦ 1) = 0) i
      · fin_cases j
        have hrow : ((R1ᵀ * A) *ᵥ (-x)) 0 = -dotProduct r (A *ᵥ x) := by
          simp only [R1, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.replicateCol_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib,
            Finset.sum_mul]
          rw [Finset.sum_comm]; simp_rw [mul_assoc, ← Finset.mul_sum]
        change ((R1ᵀ * A) *ᵥ (-x)) 0 +
          (((μ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ (fun _ : Fin 1 ↦ 1)) 0 = 0
        rw [hrow]
        simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, mul_one]
        linarith [heq]
    exact (sq_le_sq₀ (Matrix.lsBinaryBackwardError_nonneg A R1) hμ).mp
      ((isLeast_genEigenvalues_gevpMatrix A r).2
        ⟨v, fun h0 ↦ by simpa [v] using congrFun h0 (Sum.inr 0), hv_eig⟩)

/-- Unconditional Moore–Penrose pseudoinverse fixed-point characterization:
`μ(A, [r])` is the least nonnegative real number solving
`μ² = rᵀ A (Aᵀ A + (‖r‖₂² - μ²) I_n)† Aᵀ r`. -/
theorem isLeast_fixedPoint_pinv_lsBinaryBackwardError {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) :
    IsLeast
      {μ : ℝ | 0 ≤ μ ∧ μ ^ 2 = dotProduct r (A *ᵥ
          ((Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2 - μ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).pinv *ᵥ
            (Aᵀ *ᵥ r)))}
      (Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r)) :=
  ⟨⟨Matrix.lsBinaryBackwardError_nonneg _ _, fixedPoint_sq_eq_self A r⟩,
    fun _ ⟨hμ, heq⟩ ↦ lsBinaryBackwardError_le_of_fixedPoint_pinv A r hμ heq⟩

/-- Conditional inverse fixed-point characterization under strict backward-error bound:
when `μ(A, [r]) < ‖r‖₂`, `μ(A, [r])` is the least nonnegative real number solving
`μ² = rᵀ A (Aᵀ A + (‖r‖₂² - μ²) I_n)⁻¹ Aᵀ r`. -/
theorem isLeast_fixedPoint_inv_lsBinaryBackwardError_of_lt {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ)
    (hlt : Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r) < ‖WithLp.toLp 2 r‖) :
    IsLeast
      {μ : ℝ | 0 ≤ μ ∧ μ ^ 2 = dotProduct r (A *ᵥ
          ((Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2 - μ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ
            (Aᵀ *ᵥ r)))}
      (Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r)) := by
  let R1 := Matrix.replicateCol (Fin 1) r
  have hpinv_eq : ∀ {μ : ℝ}, 0 ≤ μ → μ < ‖WithLp.toLp 2 r‖ →
      (shiftedGram A r (μ ^ 2)).pinv = (shiftedGram A r (μ ^ 2))⁻¹ := fun hμ hltμ ↦
    Matrix.IsUnit.pinv_eq_inv
      (posDef_transpose_mul_self_add_smul_one A (sub_pos.mpr (sq_lt_sq' (by linarith) hltμ))).isUnit
  refine ⟨⟨Matrix.lsBinaryBackwardError_nonneg _ _,
    (hpinv_eq (Matrix.lsBinaryBackwardError_nonneg A R1) hlt ▸ fixedPoint_sq_eq_self A r)⟩, ?_⟩
  rintro μ ⟨hμ, heq⟩; by_cases hltμ : μ < ‖WithLp.toLp 2 r‖
  · rw [← hpinv_eq hμ hltμ] at heq; exact lsBinaryBackwardError_le_of_fixedPoint_pinv A r hμ heq
  · exact hlt.le.trans (not_lt.mp hltμ)

/-- Conditional inverse fixed-point characterization under full column rank of `A`:
when `Function.Injective A.mulVec`, `μ(A, [r])` is the least nonnegative real number solving
`μ² = rᵀ A (Aᵀ A + (‖r‖₂² - μ²) I_n)⁻¹ Aᵀ r`. -/
theorem isLeast_fixedPoint_inv_lsBinaryBackwardError_of_injective {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) (hA : Function.Injective A.mulVec) :
    IsLeast
      {μ : ℝ | 0 ≤ μ ∧ μ ^ 2 = dotProduct r (A *ᵥ
          ((Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2 - μ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ
            (Aᵀ *ᵥ r)))}
      (Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r)) := by
  let R1 := Matrix.replicateCol (Fin 1) r
  have hAtA : (Aᵀ * A).PosDef := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posDef_conjTranspose_mul_self_of_mulVec_injective hA
  have hpinv_eq : ∀ {μ : ℝ}, 0 ≤ μ → μ ≤ ‖WithLp.toLp 2 r‖ →
      (shiftedGram A r (μ ^ 2)).pinv = (shiftedGram A r (μ ^ 2))⁻¹ := fun hμ hleμ ↦
    Matrix.IsUnit.pinv_eq_inv (hAtA.add_posSemidef
      (Matrix.PosSemidef.one.smul (sub_nonneg.mpr (pow_le_pow_left₀ hμ hleμ 2)))).isUnit
  have hμ_le : Matrix.lsBinaryBackwardError A R1 ≤ ‖WithLp.toLp 2 r‖ :=
    frobenius_norm_replicateCol r ▸ Matrix.lsBinaryBackwardError_le_frobenius A R1
  refine ⟨⟨Matrix.lsBinaryBackwardError_nonneg _ _,
    (hpinv_eq (Matrix.lsBinaryBackwardError_nonneg A R1) hμ_le ▸ fixedPoint_sq_eq_self A r)⟩, ?_⟩
  rintro μ ⟨hμ, heq⟩; by_cases hleμ : μ ≤ ‖WithLp.toLp 2 r‖
  · rw [← hpinv_eq hμ hleμ] at heq; exact lsBinaryBackwardError_le_of_fixedPoint_pinv A r hμ heq
  · exact hμ_le.trans (lt_of_not_ge hleμ).le

/-- Evaluating the right-hand side of the fixed-point equation at `t = 0` recovers the squared
Karlson–Waldén single-right-hand-side backward-error estimate `ν(A, r)²`. -/
theorem fixedPointRhs_zero_eq_karlsonWaldenVec_sq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) :
    dotProduct r (A *ᵥ
        ((Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2 - 0) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ
          (Aᵀ *ᵥ r))) =
      Matrix.karlsonWaldenVec A r ^ 2 := by
  by_cases hr : r = 0
  · subst hr; simp [Matrix.karlsonWaldenVec_zero_rhs]
  · rw [sub_zero, Matrix.karlsonWaldenVec_sq_eq_dotProduct A hr, dotProduct_mulVec_eq r A _]

/-- The square root of the right-hand side of the fixed-point equation evaluated at `t = 0`
equals the Karlson–Waldén single-right-hand-side backward-error estimate `ν(A, r)`. -/
theorem sqrt_fixedPointRhs_zero_eq_karlsonWaldenVec {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) :
    Real.sqrt (dotProduct r (A *ᵥ
        ((Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2 - 0) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ
          (Aᵀ *ᵥ r)))) =
      Matrix.karlsonWaldenVec A r := by
  rw [fixedPointRhs_zero_eq_karlsonWaldenVec_sq, Real.sqrt_sq (Matrix.karlsonWaldenVec_nonneg A r)]

private lemma isHermitian_transpose_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Aᵀ * A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_transpose]
private lemma eigenval_transpose_mul_self_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin n) : 0 ≤ (isHermitian_transpose_mul_self A).eigenvalues i :=
  (isHermitian_transpose_mul_self A).posSemidef_iff_eigenvalues_nonneg.mp (by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A) i
private lemma fixedPointRhs_eq_spectral_sum {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) {t : ℝ} (ht : t < ‖WithLp.toLp 2 r‖ ^ 2) :
    let hAtA := isHermitian_transpose_mul_self A
    let w : Fin n → ℝ := (hAtA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ (Aᵀ *ᵥ r)
    dotProduct r (A *ᵥ ((Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2 - t) •
        (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ (Aᵀ *ᵥ r))) =
      ∑ i : Fin n, w i ^ 2 * (hAtA.eigenvalues i + ‖WithLp.toLp 2 r‖ ^ 2 - t)⁻¹ := by
  intro hAtA w; let U : Matrix (Fin n) (Fin n) ℝ := hAtA.eigenvectorUnitary
  have hU_mul_Ut : U * Uᵀ = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hAtA.eigenvectorUnitary
  have hUt_mul_U : Uᵀ * U = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hAtA.eigenvectorUnitary
  have hspec : Aᵀ * A = U * Matrix.diagonal hAtA.eigenvalues * Uᵀ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def, RCLike.ofReal_real_eq_id,
      id_eq] using hAtA.spectral_theorem
  let c : Fin n → ℝ := fun i ↦ hAtA.eigenvalues i + ‖WithLp.toLp 2 r‖ ^ 2 - t
  have hc_pos : ∀ i : Fin n, 0 < c i := fun i ↦ by
    have := eigenval_transpose_mul_self_nonneg A i; dsimp only [c]; linarith
  have hM_fac : Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2 - t) • (1 : Matrix (Fin n) (Fin n) ℝ) =
      U * Matrix.diagonal c * Uᵀ := by
    rw [show Matrix.diagonal c = Matrix.diagonal hAtA.eigenvalues +
        (‖WithLp.toLp 2 r‖ ^ 2 - t) • (1 : Matrix (Fin n) (Fin n) ℝ) by
      ext i j; simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
        Matrix.one_apply, c, smul_eq_mul]; split_ifs <;> ring,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hU_mul_Ut, ← hspec]
  have hMinv : (Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2 - t) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      U * Matrix.diagonal (fun i ↦ (c i)⁻¹) * Uᵀ := by
    rw [hM_fac]; apply Matrix.inv_eq_left_inv
    have hdiag : Matrix.diagonal (fun i ↦ (c i)⁻¹) * Matrix.diagonal c = 1 := by
      rw [Matrix.diagonal_mul_diagonal]; ext i j
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij, (hc_pos _).ne']
    rw [show (U * Matrix.diagonal (fun i ↦ (c i)⁻¹) * Uᵀ) * (U * Matrix.diagonal c * Uᵀ) =
        U * (Matrix.diagonal (fun i ↦ (c i)⁻¹) * (Uᵀ * U) * Matrix.diagonal c) * Uᵀ by
      simp only [Matrix.mul_assoc], hUt_mul_U, Matrix.mul_one, hdiag, Matrix.mul_one, hU_mul_Ut]
  rw [dotProduct_mulVec_eq r A _, hMinv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec_eq (Aᵀ *ᵥ r) U _]
  change dotProduct w (Matrix.diagonal (fun i ↦ (c i)⁻¹) *ᵥ w) = _
  simp only [dotProduct, Matrix.mulVec_diagonal, c]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Considered as a function of `t = μ²` on `{t : ℝ | t < ‖r‖₂²}`, the right-hand side
`rᵀ A (Aᵀ A + (‖r‖₂² - t) I_n)⁻¹ Aᵀ r` of the fixed-point equation is monotonically increasing. -/
theorem monotoneOn_fixedPointRhs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) :
    MonotoneOn (fun t : ℝ ↦ dotProduct r (A *ᵥ ((Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2 - t) •
        (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ (Aᵀ *ᵥ r)))) {t : ℝ | t < ‖WithLp.toLp 2 r‖ ^ 2} := by
  intro t₁ ht₁ t₂ ht₂ hle; dsimp only
  rw [fixedPointRhs_eq_spectral_sum A r ht₁, fixedPointRhs_eq_spectral_sum A r ht₂]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have heig := eigenval_transpose_mul_self_nonneg A i
  have hd₂ : 0 < (isHermitian_transpose_mul_self A).eigenvalues i + ‖WithLp.toLp 2 r‖ ^ 2 - t₂ :=
    by linarith [show t₂ < ‖WithLp.toLp 2 r‖ ^ 2 from ht₂]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hd₂ (by linarith)) (sq_nonneg _)

/-- Considered as a function of `t = μ²` on `{t : ℝ | t < ‖r‖₂²}`, the right-hand side
`rᵀ A (Aᵀ A + (‖r‖₂² - t) I_n)⁻¹ Aᵀ r` of the fixed-point equation is convex. -/
theorem convexOn_fixedPointRhs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) :
    ConvexOn ℝ {t : ℝ | t < ‖WithLp.toLp 2 r‖ ^ 2}
      (fun t : ℝ ↦ dotProduct r (A *ᵥ ((Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2 - t) •
        (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ (Aᵀ *ᵥ r)))) := by
  refine ⟨convex_Iio (‖WithLp.toLp 2 r‖ ^ 2), fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
  have ht_comb : a * t₁ + b * t₂ < ‖WithLp.toLp 2 r‖ ^ 2 := by
    have h1 : t₁ < ‖WithLp.toLp 2 r‖ ^ 2 := ht₁; have h2 : t₂ < ‖WithLp.toLp 2 r‖ ^ 2 := ht₂
    rcases eq_or_lt_of_le ha with rfl | _ <;> rcases eq_or_lt_of_le hb with rfl | _ <;> nlinarith
  dsimp only; simp only [smul_eq_mul]
  rw [fixedPointRhs_eq_spectral_sum A r ht_comb, fixedPointRhs_eq_spectral_sum A r ht₁,
    fixedPointRhs_eq_spectral_sum A r ht₂, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have heig := eigenval_transpose_mul_self_nonneg A i
  set lam := (isHermitian_transpose_mul_self A).eigenvalues i
  set d₁ := lam + ‖WithLp.toLp 2 r‖ ^ 2 - t₁; set d₂ := lam + ‖WithLp.toLp 2 r‖ ^ 2 - t₂
  have hd₁ : 0 < d₁ := by dsimp [d₁]; linarith [show t₁ < ‖WithLp.toLp 2 r‖ ^ 2 from ht₁]
  have hd₂ : 0 < d₂ := by dsimp [d₂]; linarith [show t₂ < ‖WithLp.toLp 2 r‖ ^ 2 from ht₂]
  rw [show lam + ‖WithLp.toLp 2 r‖ ^ 2 - (a * t₁ + b * t₂) = a * d₁ + b * d₂ by
    dsimp [d₁, d₂]; nlinarith [hab]]
  have hinv_conv : (a * d₁ + b * d₂)⁻¹ ≤ a * d₁⁻¹ + b * d₂⁻¹ := by
    have hden : 0 < a * d₁ + b * d₂ := by rcases eq_or_lt_of_le ha with rfl | _ <;> nlinarith
    rw [inv_le_iff_one_le_mul₀ hden]; field_simp [hd₁.ne', hd₂.ne']
    have h1 : (a + b) ^ 2 = 1 := by rw [hab, one_pow]
    have h2 : (a * d₂ + d₁ * b) * (a * d₁ + b * d₂) - (a + b) ^ 2 * (d₁ * d₂) =
        a * b * (d₁ - d₂) ^ 2 := by ring
    have h3 : 0 ≤ a * b * (d₁ - d₂) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    rw [← one_mul (d₁ * d₂), ← h1]; linarith
  calc _ * (a * d₁ + b * d₂)⁻¹ ≤ _ * (a * d₁⁻¹ + b * d₂⁻¹) :=
        mul_le_mul_of_nonneg_left hinv_conv (sq_nonneg _)
    _ = a * (_ * d₁⁻¹) + b * (_ * d₂⁻¹) := by ring

end FixedPointCharacterization

end Papers.arxiv_2605_09211
