module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvio C. Patricio, "Boundary inference for
   the Makeham term in mortality models", arXiv:2610.03685 (v2),
   https://arxiv.org/abs/2610.03685v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_03685.LocalTaylorBounds
public import PaperLib.Probability.Cdf.QuantileConvergence

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Distributions.BivariateGaussianOrthant
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Zero-Frailty Boundary Geometry and Negative-Correlation Anti-Conservatism

Block-partitioned joint LAN reduction for `(κ, γ) = (0, 0)` against interior nuisance `η ∈ ℝ^q`,
explicit evaluation of `T_0(W)`, uncorrelated `(1/2) δ_0 + (1/2) χ²_1` recovery, and
negative-covariance `k_{12} < 0` point-mass and upper-tail bounds.

## Source correspondence
Appendix D, D.1,
D.2, and D.3 in `main.tex` (`arXiv:2610.03685v2`).

## Formalization Notes
None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2610_03685

/-! ### 0. Private Linear Algebra Helpers -/

section Helpers
private abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)
private abbrev E2 := E 2
private abbrev clm {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) := Matrix.toEuclideanCLM (𝕜 := ℝ) A
private abbrev lin {k₁ k₂ : ℕ} (A : Matrix (Fin k₁) (Fin k₂) ℝ) := A.toEuclideanLin
private abbrev lp2 (f : Fin 2 → ℝ) : E2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm f
private lemma posDef_isSymm {k} {A : Matrix (Fin k) (Fin k) ℝ} (h : A.PosDef) : A.IsSymm := by
  simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq
private lemma isHerm_symm {k} {A : Matrix (Fin k) (Fin k) ℝ} (h : A.IsSymm) : A.IsHermitian := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h.eq
private lemma clm_mul_inv {k} {A : Matrix (Fin k) (Fin k) ℝ} (h : A.PosDef) (x : E k) :
    clm A (clm A⁻¹ x) = x :=
  Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply h.det_pos.ne' x
private lemma clm_inv_mul {k} {A : Matrix (Fin k) (Fin k) ℝ} (h : A.PosDef) (x : E k) :
    clm A⁻¹ (clm A x) = x := by
  ext j; simp [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det_pos.ne')]
private lemma inner_clm_symm {k} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) (x y : E k) :
    ⟪x, clm A y⟫ = ⟪y, clm A x⟫ := by
  simp only [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by
    rw [hA.apply j l]; ring
private lemma dot_mulVec_inner {k} (A : Matrix (Fin k) (Fin k) ℝ) (x : E k) :
    x.ofLp ⬝ᵥ A.mulVec x.ofLp = ⟪x, clm A x⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanCLM_apply,
    Matrix.toLpLin_apply, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private lemma inner_clm_nonneg {k} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosSemidef) (x : E k) :
    0 ≤ ⟪x, clm A x⟫ := by simpa [dot_mulVec_inner] using hA.dotProduct_mulVec_nonneg x.ofLp
private lemma inner_clm_pos {k} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) {x : E k}
    (hx : x ≠ 0) : 0 < ⟪x, clm A x⟫ := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hA
  simpa [dot_mulVec_inner] using hA.2 (x := x.ofLp) fun h0 ↦ hx (by ext j; exact congrFun h0 j)
private lemma finTwo_clm (A : Matrix (Fin 2) (Fin 2) ℝ) (v : E2) (i : Fin 2) :
    clm A v i = A i 0 * v 0 + A i 1 * v 1 := by
  simp [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
private lemma finTwo_inner (u v : E2) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, mul_comm]
end Helpers

/-! ### 1. Joint Boundary Block Partition `(ψ ∈ ℝ^2, η ∈ ℝ^q)` in `MakehamModel m (1 + q)` -/

section JointBlockPartition
variable {m q : ℕ}
private lemma fin_one_val {q : ℕ} : ((1 : Fin (1 + q + 1)) : ℕ) = 1 := by
  rw [Fin.coe_ofNat_eq_mod]; exact Nat.mod_eq_of_lt (by omega)
private lemma sum_fin_add_two {q : ℕ} (f : Fin (1 + q + 1) → ℝ) :
    ∑ k : Fin (1 + q + 1), f k = f 0 + f 1 + ∑ j : Fin q, f ⟨2 + j.1, by omega⟩ := by
  let e : Fin (2 + q) ≃ Fin (1 + q + 1) := finCongr (by omega)
  rw [← e.sum_comp, Fin.sum_univ_add, Fin.sum_univ_two, show e (Fin.castAdd q 0) = 0 from rfl,
    show e (Fin.castAdd q 1) = 1 from
      Fin.ext (by change (1 : Fin 2).1 = _; rw [fin_one_val]; rfl)]
  simp_rw [show ∀ j : Fin q, e (Fin.natAdd 2 j) = ⟨2 + j.1, by omega⟩ from fun _ ↦ Fin.ext rfl]

/-- Extract the two boundary coordinates `v_ψ = (v_0, v_1)^⊤ ∈ ℝ^2` from `v ∈ ℝ^{2+q}`. -/
def head2 (v : EuclideanSpace ℝ (Fin (1 + q + 1))) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![v 0, v 1]
@[simp] theorem head2_zero (v : EuclideanSpace ℝ (Fin (1 + q + 1))) : head2 v 0 = v 0 := by
  unfold head2; rfl
@[simp] theorem head2_one (v : EuclideanSpace ℝ (Fin (1 + q + 1))) : head2 v 1 = v 1 := by
  unfold head2; rfl
/-- Extract the `q` interior nuisance coordinates `v_η ∈ ℝ^q` from `v ∈ ℝ^{2+q}`. -/
def tailQ (v : EuclideanSpace ℝ (Fin (1 + q + 1))) : EuclideanSpace ℝ (Fin q) :=
  (WithLp.equiv 2 (Fin q → ℝ)).symm fun j : Fin q ↦ v ⟨2 + j.1, by omega⟩
@[simp] theorem tailQ_apply (v : EuclideanSpace ℝ (Fin (1 + q + 1))) (j : Fin q) :
    tailQ v j = v ⟨2 + j.1, by omega⟩ := by unfold tailQ; rfl
/-- Concatenate boundary displacement `z ∈ ℝ^2` and nuisance displacement `t ∈ ℝ^q`. -/
def join2 (z : EuclideanSpace ℝ (Fin 2)) (t : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin (1 + q + 1)) :=
  (WithLp.equiv 2 (Fin (1 + q + 1) → ℝ)).symm fun k : Fin (1 + q + 1) ↦
    if hk : 2 ≤ k.1 then t ⟨k.1 - 2, by omega⟩ else z ⟨k.1, by omega⟩
@[simp] theorem join2_zero (z : EuclideanSpace ℝ (Fin 2)) (t : EuclideanSpace ℝ (Fin q)) :
    join2 z t 0 = z 0 := by unfold join2; simp
@[simp] theorem join2_one (z : EuclideanSpace ℝ (Fin 2)) (t : EuclideanSpace ℝ (Fin q)) :
    join2 z t 1 = z 1 := by
  unfold join2; simp only [WithLp.equiv_symm_apply_ofLp]; split_ifs with h
  · rw [fin_one_val] at h; omega
  · exact congrArg z (Fin.ext (by dsimp; exact fin_one_val))
@[simp] theorem join2_tail (z : EuclideanSpace ℝ (Fin 2)) (t : EuclideanSpace ℝ (Fin q))
    (j : Fin q) : join2 z t ⟨2 + j.1, by omega⟩ = t j := by
  unfold join2; simp only [WithLp.equiv_symm_apply_ofLp]
  split_ifs <;> [exact congrArg t (Fin.ext (by dsimp; omega)); omega]
@[simp] theorem head2_join2 (z : EuclideanSpace ℝ (Fin 2)) (t : EuclideanSpace ℝ (Fin q)) :
    head2 (join2 z t) = z := by ext i; fin_cases i <;> simp
@[simp] theorem tailQ_join2 (z : EuclideanSpace ℝ (Fin 2)) (t : EuclideanSpace ℝ (Fin q)) :
    tailQ (join2 z t) = t := by ext j; simp
@[simp] theorem join2_head2_tailQ (v : EuclideanSpace ℝ (Fin (1 + q + 1))) :
    join2 (head2 v) (tailQ v) = v := by
  ext k; by_cases hk : 2 ≤ k.1
  · rw [show k = ⟨2 + (⟨k.1 - 2, by omega⟩ : Fin q).1, by omega⟩ from
      Fin.ext (by dsimp; omega), join2_tail, tailQ_apply]
  · rcases (by omega : k.1 = 0 ∨ k.1 = 1) with h0 | h1 <;> [rw [show k = 0 from Fin.ext h0];
      rw [show k = 1 from Fin.ext (h1.trans fin_one_val.symm)]] <;> simp
private lemma inner_join2 (z₁ z₂ : E2) (t₁ t₂ : E q) :
    ⟪join2 z₁ t₁, join2 z₂ t₂⟫ = ⟪z₁, z₂⟫ + ⟪t₁, t₂⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sum_fin_add_two,
    join2_zero, join2_one, join2_tail, Fin.sum_univ_two]
theorem norm_sq_join2 (z : EuclideanSpace ℝ (Fin 2)) (t : EuclideanSpace ℝ (Fin q)) :
    ‖join2 z t‖ ^ 2 = ‖z‖ ^ 2 + ‖t‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_join2]

/-- Boundary `(ψ, ψ)` block `I_{ψψ} ∈ ℝ^{2 × 2}` of `fisherInfoMatrix M`. -/
def blockPsiPsi (M : MakehamModel m (1 + q)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ fisherInfoMatrix M ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
@[simp] theorem blockPsiPsi_apply (M : MakehamModel m (1 + q)) (i j : Fin 2) :
    blockPsiPsi M i j = fisherInfoMatrix M ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := by
  unfold blockPsiPsi; rfl
/-- Cross-information block `I_{ψη} ∈ ℝ^{2 × q}` of `fisherInfoMatrix M`. -/
def blockPsiEta (M : MakehamModel m (1 + q)) : Matrix (Fin 2) (Fin q) ℝ :=
  Matrix.of fun (i : Fin 2) (j : Fin q) ↦ fisherInfoMatrix M ⟨i.1, by omega⟩ ⟨2 + j.1, by omega⟩
@[simp] theorem blockPsiEta_apply (M : MakehamModel m (1 + q)) (i : Fin 2) (j : Fin q) :
    blockPsiEta M i j = fisherInfoMatrix M ⟨i.1, by omega⟩ ⟨2 + j.1, by omega⟩ := by
  unfold blockPsiEta; rfl
/-- Cross-information block `I_{ηψ} ∈ ℝ^{q × 2}` of `fisherInfoMatrix M`. -/
def blockEtaPsi (M : MakehamModel m (1 + q)) : Matrix (Fin q) (Fin 2) ℝ :=
  Matrix.of fun (i : Fin q) (j : Fin 2) ↦ fisherInfoMatrix M ⟨2 + i.1, by omega⟩ ⟨j.1, by omega⟩
@[simp] theorem blockEtaPsi_apply (M : MakehamModel m (1 + q)) (i : Fin q) (j : Fin 2) :
    blockEtaPsi M i j = fisherInfoMatrix M ⟨2 + i.1, by omega⟩ ⟨j.1, by omega⟩ := by
  unfold blockEtaPsi; rfl
/-- Interior nuisance block `I_{ηη} ∈ ℝ^{q × q}` of `fisherInfoMatrix M`. -/
def blockEtaEta (M : MakehamModel m (1 + q)) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i j : Fin q ↦ fisherInfoMatrix M ⟨2 + i.1, by omega⟩ ⟨2 + j.1, by omega⟩
@[simp] theorem blockEtaEta_apply (M : MakehamModel m (1 + q)) (i j : Fin q) :
    blockEtaEta M i j = fisherInfoMatrix M ⟨2 + i.1, by omega⟩ ⟨2 + j.1, by omega⟩ := by
  unfold blockEtaEta; rfl

/-- Effective boundary Fisher information `K = I_{ψψ} - I_{ψη} I_{ηη}^{-1} I_{ηψ}`. -/
def jointInfoK (M : MakehamModel m (1 + q)) : Matrix (Fin 2) (Fin 2) ℝ :=
  blockPsiPsi M - blockPsiEta M * (blockEtaEta M)⁻¹ * blockEtaPsi M
theorem jointInfoK_def (M : MakehamModel m (1 + q)) :
    jointInfoK M = blockPsiPsi M - blockPsiEta M * (blockEtaEta M)⁻¹ * blockEtaPsi M := by
  unfold jointInfoK; rfl
/-- Adjusted score vector `W_n = S_{ψ,n} - I_{ψη} I_{ηη}^{-1} S_{η,n} ∈ ℝ^2`. -/
def jointEffScore (M : MakehamModel m (1 + q)) (n : ℕ) (d : Fin m → ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  head2 (normScore M n d) - (blockPsiEta M).toEuclideanLin
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (blockEtaEta M)⁻¹ (tailQ (normScore M n d)))
theorem jointEffScore_def (M : MakehamModel m (1 + q)) (n : ℕ) (d : Fin m → ℕ) :
    jointEffScore M n d = head2 (normScore M n d) - (blockPsiEta M).toEuclideanLin
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (blockEtaEta M)⁻¹ (tailQ (normScore M n d))) := by
  unfold jointEffScore; rfl
/-- Optimal nuisance displacement `T_{η,*}(z) = I_{ηη}^{-1} (S_{η,n} - I_{ηψ} z)`. -/
def jointEtaMinimizer (M : MakehamModel m (1 + q)) (n : ℕ) (d : Fin m → ℕ)
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin q) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (blockEtaEta M)⁻¹
    (tailQ (normScore M n d) - (blockEtaPsi M).toEuclideanLin z)
theorem jointEtaMinimizer_def (M : MakehamModel m (1 + q)) (n : ℕ) (d : Fin m → ℕ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    jointEtaMinimizer M n d z = Matrix.toEuclideanCLM (𝕜 := ℝ) (blockEtaEta M)⁻¹
      (tailQ (normScore M n d) - (blockEtaPsi M).toEuclideanLin z) := by
  unfold jointEtaMinimizer; rfl

private lemma blockPsiPsi_isSymm (M : MakehamModel m (1 + q)) : (blockPsiPsi M).IsSymm := by
  ext i j; exact (fisherInfoMatrix_isSymm M).apply ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
theorem blockEtaEta_isSymm (M : MakehamModel m (1 + q)) : (blockEtaEta M).IsSymm := by
  ext i j; exact (fisherInfoMatrix_isSymm M).apply ⟨2 + i.1, by omega⟩ ⟨2 + j.1, by omega⟩
private lemma blockPsiEta_transpose (M : MakehamModel m (1 + q)) :
    (blockPsiEta M).transpose = blockEtaPsi M := by
  ext i j; exact (fisherInfoMatrix_isSymm M).apply ⟨2 + i.1, by omega⟩ ⟨j.1, by omega⟩
private lemma inner_blockEtaPsi_eq (M : MakehamModel m (1 + q)) (t : E q) (z : E2) :
    ⟪t, lin (blockEtaPsi M) z⟫ = ⟪z, lin (blockPsiEta M) t⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [← blockPsiEta_transpose M, Matrix.transpose_apply]; ring
theorem fisherInfoMatrix_quadraticForm_jointBlock (M : MakehamModel m (1 + q))
    (z : EuclideanSpace ℝ (Fin 2)) (t : EuclideanSpace ℝ (Fin q)) :
    ⟪join2 z t, Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M) (join2 z t)⟫ =
      ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) (blockPsiPsi M) z⟫ +
        2 * ⟪t, (blockEtaPsi M).toEuclideanLin z⟫ +
        ⟪t, Matrix.toEuclideanCLM (𝕜 := ℝ) (blockEtaEta M) t⟫ := by
  have hc a (j : Fin q) : fisherInfoMatrix M a ⟨2 + j.1, by omega⟩ =
      fisherInfoMatrix M ⟨2 + j.1, by omega⟩ a := (fisherInfoMatrix_isSymm M).apply _ _
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanCLM_apply,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, sum_fin_add_two, join2_zero, join2_one,
    join2_tail, Fin.sum_univ_two, blockPsiPsi_apply, blockEtaPsi_apply, blockEtaEta_apply,
    show (⟨(0 : Fin 2).1, by omega⟩ : Fin (1 + q + 1)) = 0 from rfl,
    show (⟨(1 : Fin 2).1, by omega⟩ : Fin (1 + q + 1)) = 1 from Fin.ext fin_one_val.symm,
    hc 0, hc 1, Finset.mul_sum, Finset.sum_mul, add_mul, mul_add, Finset.sum_add_distrib]
  have hcr a c : (∑ x : Fin q, fisherInfoMatrix M ⟨2 + x.1, by omega⟩ a * c * t x) +
      (∑ x : Fin q, fisherInfoMatrix M ⟨2 + x.1, by omega⟩ a * t x * c) =
      ∑ x : Fin q, 2 * (fisherInfoMatrix M ⟨2 + x.1, by omega⟩ a * c * t x) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith [hcr 0 (z 0), hcr 1 (z 1)]
theorem blockEtaEta_posDef (M : MakehamModel m (1 + q)) (hI : (fisherInfoMatrix M).PosDef) :
    (blockEtaEta M).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHerm_symm (blockEtaEta_isSymm M), fun t ht ↦ ?_⟩
  have hpos := inner_clm_pos hI (x := join2 0 ((WithLp.equiv 2 (Fin q → ℝ)).symm t)) fun h0 ↦
    ht (funext fun j ↦ by simpa using congrArg (fun x ↦ tailQ x j) h0)
  rw [fisherInfoMatrix_quadraticForm_jointBlock, map_zero, inner_zero_left, map_zero,
    inner_zero_right, zero_add, mul_zero, zero_add, ← dot_mulVec_inner] at hpos; rwa [star_trivial]
theorem jointInfoK_isSymm (M : MakehamModel m (1 + q)) : (jointInfoK M).IsSymm := by
  rw [jointInfoK_def, Matrix.IsSymm, Matrix.transpose_sub, (blockPsiPsi_isSymm M).eq,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
    (blockEtaEta_isSymm M).eq, blockPsiEta_transpose, show (blockEtaPsi M).transpose =
      blockPsiEta M from by rw [← blockPsiEta_transpose M, Matrix.transpose_transpose],
    Matrix.mul_assoc]
private lemma clm_jointInfoK_apply (M : MakehamModel m (1 + q)) (z : E2) :
    clm (jointInfoK M) z = clm (blockPsiPsi M) z -
      lin (blockPsiEta M) (clm (blockEtaEta M)⁻¹ (lin (blockEtaPsi M) z)) := by
  ext i; rw [jointInfoK_def]; simp only [PiLp.sub_apply, Matrix.toEuclideanCLM_apply,
    Matrix.toLpLin_apply, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
private lemma fisherInfoMatrix_qf_schur (M : MakehamModel m (1 + q))
    (hIη : (blockEtaEta M).PosDef) (z : E2) :
    let u := clm (blockEtaEta M)⁻¹ (lin (blockEtaPsi M) z)
    ⟪join2 z (-u), clm (fisherInfoMatrix M) (join2 z (-u))⟫ = ⟪z, clm (jointInfoK M) z⟫ := by
  intro u; rw [fisherInfoMatrix_quadraticForm_jointBlock, map_neg, inner_neg_left,
    inner_neg_right, inner_neg_left, neg_neg]
  change _ + 2 * -⟪u, lin (blockEtaPsi M) z⟫ + ⟪u, clm (blockEtaEta M) u⟫ = _
  rw [clm_mul_inv hIη _, clm_jointInfoK_apply, inner_sub_right, inner_blockEtaPsi_eq]; ring
theorem jointInfoK_posDef (M : MakehamModel m (1 + q)) (hI : (fisherInfoMatrix M).PosDef) :
    (jointInfoK M).PosDef := by
  have hIη := blockEtaEta_posDef M hI; rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHerm_symm (jointInfoK_isSymm M), fun z hz ↦ ?_⟩
  have hpos := inner_clm_pos hI (x := join2 (lp2 z) (-clm (blockEtaEta M)⁻¹
      (lin (blockEtaPsi M) (lp2 z)))) fun h0' ↦ hz (funext fun i ↦ by
    have hi := congrArg (fun x ↦ head2 x i) h0'; fin_cases i <;> simpa [lp2] using hi)
  rw [fisherInfoMatrix_qf_schur M hIη (lp2 z), ← dot_mulVec_inner] at hpos; rwa [star_trivial]
theorem lanQuad_join2_sub_opt (M : MakehamModel m (1 + q)) (hIη : (blockEtaEta M).PosDef)
    (n : ℕ) (d : Fin m → ℕ) (z : EuclideanSpace ℝ (Fin 2)) (t : EuclideanSpace ℝ (Fin q)) :
    lanQuad M n d (join2 z t) = lanQuad M n d (join2 z (jointEtaMinimizer M n d z)) - (1 / 2) *
      ⟪t - jointEtaMinimizer M n d z,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (blockEtaEta M) (t - jointEtaMinimizer M n d z)⟫ := by
  set tOpt := jointEtaMinimizer M n d z
  have htOpt : clm (blockEtaEta M) tOpt = tailQ (normScore M n d) - lin (blockEtaPsi M) z := by
    rw [show tOpt = jointEtaMinimizer M n d z from rfl, jointEtaMinimizer_def]
    exact clm_mul_inv hIη _
  rw [lanQuad_def, lanQuad_def, ← join2_head2_tailQ (normScore M n d), inner_join2, inner_join2,
    fisherInfoMatrix_quadraticForm_jointBlock, fisherInfoMatrix_quadraticForm_jointBlock,
    inner_sub_left, map_sub, inner_sub_right, inner_sub_right,
    inner_clm_symm (blockEtaEta_isSymm M) tOpt t, htOpt, inner_sub_right, inner_sub_right]
  linarith
theorem lanQuad_join2_sub_zero_min (M : MakehamModel m (1 + q)) (hIη : (blockEtaEta M).PosDef)
    (n : ℕ) (d : Fin m → ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    lanQuad M n d (join2 z (jointEtaMinimizer M n d z)) -
        lanQuad M n d (join2 0 (jointEtaMinimizer M n d 0)) =
      ⟪z, jointEffScore M n d⟫ -
        (1 / 2) * ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) (jointInfoK M) z⟫ := by
  set Sη := tailQ (normScore M n d); set t0 := clm (blockEtaEta M)⁻¹ Sη
  set u := clm (blockEtaEta M)⁻¹ (lin (blockEtaPsi M) z)
  have ht0 := clm_mul_inv hIη Sη; have hu := clm_mul_inv hIη (lin (blockEtaPsi M) z)
  have hs := inner_clm_symm (blockEtaEta_isSymm M) u t0
  have hq : ⟪t0 - u, clm (blockEtaEta M) (t0 - u)⟫ =
      ⟪t0, Sη⟫ - 2 * ⟪z, lin (blockPsiEta M) t0⟫ + ⟪z, lin (blockPsiEta M) u⟫ := by
    rw [inner_sub_left, map_sub, inner_sub_right, inner_sub_right, hs, ht0, hu,
      inner_blockEtaPsi_eq M t0 z, inner_blockEtaPsi_eq M u z]; ring
  rw [lanQuad_def, lanQuad_def, ← join2_head2_tailQ (normScore M n d),
    show jointEtaMinimizer M n d z = t0 - u from by rw [jointEtaMinimizer_def, map_sub],
    show jointEtaMinimizer M n d 0 = t0 from by rw [jointEtaMinimizer_def, map_zero, sub_zero],
    inner_join2, inner_join2, fisherInfoMatrix_quadraticForm_jointBlock,
    fisherInfoMatrix_quadraticForm_jointBlock, map_zero, inner_zero_left, map_zero,
    inner_zero_right, inner_zero_right, zero_add, mul_zero, zero_add, ht0, zero_add, hq,
    inner_sub_left, inner_sub_left, inner_blockEtaPsi_eq M t0 z, inner_blockEtaPsi_eq M u z,
    show ⟪u, Sη⟫ = ⟪z, lin (blockPsiEta M) t0⟫ by rwa [ht0, hu, inner_blockEtaPsi_eq] at hs,
    jointEffScore_def, clm_jointInfoK_apply, inner_sub_right, inner_sub_right]; ring
theorem measurable_jointEffScore (M : MakehamModel m (1 + q)) (n : ℕ) :
    Measurable (jointEffScore M n) := by
  have hp k : Continuous (fun v : E (1 + q + 1) ↦ v k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  rw [show jointEffScore M n = (fun v ↦ head2 v - lin (blockPsiEta M) (clm (blockEtaEta M)⁻¹
      (tailQ v))) ∘ normScore M n from funext fun _ ↦ jointEffScore_def _ _ _]
  exact (((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ by fin_cases i <;> exact hp _)).sub
    ((lin (blockPsiEta M)).continuous_of_finiteDimensional.comp
      ((clm (blockEtaEta M)⁻¹).continuous.comp ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun _ ↦ hp _))))).measurable.comp (measurable_normScore M n)
/-- Bivariate Gaussian CLT for `W_n ->_d N_2(0, K)` under `H_0 : κ = 0, γ = 0`. -/
theorem jointEffScore_tendstoInDistribution (M : MakehamModel m (1 + q))
    (hh_pos : ∀ i : Fin m, 0 < M.h i M.theta0) (hI : (fisherInfoMatrix M).PosDef) :
    TendstoInDistribution (jointEffScore M) atTop (id : EuclideanSpace ℝ (Fin 2) → _)
      (fun n ↦ poissonExperiment M n 0 M.theta0) (multivariateGaussian 0 (jointInfoK M)) := by
  have hIη := blockEtaEta_posDef M hI; have hK_psd := (jointInfoK_posDef M hI).posSemidef
  let μ n := poissonExperiment M n 0 M.theta0
  have hm n : AEMeasurable (jointEffScore M n) (μ n) := (measurable_jointEffScore M n).aemeasurable
  rw [tendstoInDistribution_multivariateGaussian_iff hK_psd hm HasLaw.id]; intro u
  let v := join2 u (-clm (blockEtaEta M)⁻¹ (lin (blockEtaPsi M) u))
  let v_u : ℝ≥0 := ⟨u.ofLp ⬝ᵥ (jointInfoK M).mulVec u.ofLp, hK_psd.dotProduct_mulVec_nonneg _⟩
  have hinn (n : ℕ) (d : Fin m → ℕ) : ⟪jointEffScore M n d, u⟫ = ⟪normScore M n d, v⟫ := by
    let t0 := clm (blockEtaEta M)⁻¹ (tailQ (normScore M n d))
    let w := clm (blockEtaEta M)⁻¹ (lin (blockEtaPsi M) u)
    have h1 := inner_clm_symm (blockEtaEta_isSymm M) w t0
    rw [clm_mul_inv hIη, clm_mul_inv hIη, inner_blockEtaPsi_eq] at h1; dsimp only [v]
    conv_rhs => rw [← join2_head2_tailQ (normScore M n d)]
    rw [jointEffScore_def, inner_sub_left, inner_join2, inner_neg_right, real_inner_comm w _, h1,
      real_inner_comm _ u, sub_eq_add_neg]
  have _ : IsProbabilityMeasure ((gaussianReal 0 v_u).map id) := by
    rw [Measure.map_id]; infer_instance
  have hmap : (multivariateGaussian 0 (fisherInfoMatrix M)).map ((fun x ↦ ⟪x, v⟫) ∘ id) =
      (gaussianReal 0 v_u).map id := by
    rw [Function.comp_id, Measure.map_id, map_inner_right_multivariateGaussian 0 v
      (fisherInfoMatrix_posSemidef M hh_pos), inner_zero_left]
    congr 1; apply NNReal.coe_injective; change v.ofLp ⬝ᵥ (fisherInfoMatrix M).mulVec v.ofLp =
      u.ofLp ⬝ᵥ (jointInfoK M).mulVec u.ofLp
    rw [dot_mulVec_inner, dot_mulVec_inner]; exact fisherInfoMatrix_qf_schur M hIη u
  have ht := ((normScore_tendstoInDistribution M hh_pos).continuous_comp
    (g := fun x ↦ ⟪x, v⟫) (continuous_id.inner continuous_const)).tendsto
  rw [show (fun n ↦ (⟨(μ n).map ((fun x ↦ ⟪x, v⟫) ∘ normScore M n), inferInstance⟩ :
      ProbabilityMeasure ℝ)) = fun n ↦ ⟨(μ n).map (fun d ↦ ⟪jointEffScore M n d, u⟫),
        inferInstance⟩ from funext fun n ↦ Subtype.ext (congrArg (Measure.map · (μ n))
      (funext fun d ↦ (hinn n d).symm)),
    show (⟨(multivariateGaussian 0 (fisherInfoMatrix M)).map ((fun x ↦ ⟪x, v⟫) ∘ id),
      inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨(gaussianReal 0 v_u).map id, inferInstance⟩ from
      Subtype.ext hmap] at ht
  rw [inner_zero_left]; exact ⟨fun n ↦ (continuous_id.inner continuous_const).measurable
    |>.comp_aemeasurable (hm n), aemeasurable_id, ht⟩
end JointBlockPartition

/-! ### 2. Quadrant-vs-Edge Quadratic Statistic -/

section QuadrantStatistic
/-- Quadratic objective `q_w(z) = ⟪z, w⟫ - (1/2) ⟪z, K z⟫` on `ℝ^2`. -/
def quadrantQuad (K : Matrix (Fin 2) (Fin 2) ℝ) (w z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪z, w⟫ - (1 / 2) * ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) K z⟫
theorem quadrantQuad_def (K : Matrix (Fin 2) (Fin 2) ℝ) (w z : EuclideanSpace ℝ (Fin 2)) :
    quadrantQuad K w z = ⟪z, w⟫ - (1 / 2) * ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) K z⟫ := by
  unfold quadrantQuad; rfl
/-- Zero-frailty limiting likelihood-ratio statistic `T_0(w)`. -/
def zeroFrailtyLimitStat (K : Matrix (Fin 2) (Fin 2) ℝ) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * (sSup {y | ∃ z : EuclideanSpace ℝ (Fin 2), 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ y = quadrantQuad K w z} -
    sSup {y | ∃ t : ℝ, 0 ≤ t ∧ y = quadrantQuad K w ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, t])})
theorem zeroFrailtyLimitStat_def (K : Matrix (Fin 2) (Fin 2) ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    zeroFrailtyLimitStat K w = 2 * (sSup {y | ∃ z : EuclideanSpace ℝ (Fin 2),
        0 ≤ z 0 ∧ 0 ≤ z 1 ∧ y = quadrantQuad K w z} - sSup {y | ∃ t : ℝ, 0 ≤ t ∧
        y = quadrantQuad K w ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, t])}) := by
  unfold zeroFrailtyLimitStat; rfl

private lemma quadrantQuad_le_bound {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef) (w : E2) :
    ∃ B : ℝ, ∀ z : E2, quadrantQuad K w z ≤ B := by
  obtain ⟨c, hc, hco⟩ := exists_pos_mul_norm_sq_le_inner_of_posDef hK
  refine ⟨‖w‖ ^ 2 / (2 * c), fun z ↦ ?_⟩
  have hr : ‖w‖ ^ 2 / (2 * c) - (‖z‖ * ‖w‖ - (1 / 2) * (c * ‖z‖ ^ 2)) =
      (c / 2) * (‖z‖ - ‖w‖ / c) ^ 2 := by field_simp [hc.ne']; ring
  rw [quadrantQuad_def]; nlinarith [real_inner_le_norm z w, hco z,
    mul_nonneg (by positivity : 0 ≤ c / 2) (sq_nonneg (‖z‖ - ‖w‖ / c))]
theorem bddAbove_quadrantQuad_quadrant {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef)
    (w : EuclideanSpace ℝ (Fin 2)) :
    BddAbove {y | ∃ z : EuclideanSpace ℝ (Fin 2), 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ y = quadrantQuad K w z} :=
  let ⟨B, hB⟩ := quadrantQuad_le_bound hK w; ⟨B, fun _ ⟨z, _, _, hy⟩ ↦ hy ▸ hB z⟩
theorem bddAbove_quadrantQuad_edge {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef)
    (w : EuclideanSpace ℝ (Fin 2)) : BddAbove {y | ∃ t : ℝ, 0 ≤ t ∧
      y = quadrantQuad K w ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, t])} :=
  let ⟨B, hB⟩ := quadrantQuad_le_bound hK w; ⟨B, fun _ ⟨_, _, hy⟩ ↦ hy ▸ hB _⟩
private lemma two_mul_quadrantQuad_eq_sq {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef)
    (w z : E2) :
    2 * quadrantQuad K w z = ⟪w, clm K⁻¹ w⟫ - ⟪z - clm K⁻¹ w, clm K (z - clm K⁻¹ w)⟫ := by
  let zu := clm K⁻¹ w; have hKzu := clm_mul_inv hK w
  rw [quadrantQuad_def, inner_sub_left, map_sub, inner_sub_right, inner_sub_right, hKzu,
    inner_clm_symm (posDef_isSymm hK) zu z, hKzu, real_inner_comm zu w]; ring
private lemma two_mul_quadrantQuad_edge0 (K : Matrix (Fin 2) (Fin 2) ℝ) (w : E2) (t : ℝ) :
    2 * quadrantQuad K w (lp2 ![t, 0]) = 2 * t * w 0 - t ^ 2 * K 0 0 := by
  rw [quadrantQuad_def]; simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring
private lemma two_mul_quadrantQuad_edge1 (K : Matrix (Fin 2) (Fin 2) ℝ) (w : E2) (t : ℝ) :
    2 * quadrantQuad K w (lp2 ![0, t]) = 2 * t * w 1 - t ^ 2 * K 1 1 := by
  rw [quadrantQuad_def]; simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring
private lemma oneD_quad_le {a b t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    2 * t * b - t ^ 2 * a ≤ (max b 0) ^ 2 / a := by
  rcases le_or_gt b 0 with hb | hb
  · rw [max_eq_right hb, zero_pow two_ne_zero, zero_div]; nlinarith [mul_nonpos_of_nonneg_of_nonpos
      (by positivity : 0 ≤ 2 * t) hb, mul_nonneg (sq_nonneg t) ha.le]
  · rw [max_eq_left hb.le]; nlinarith [mul_nonneg ha.le (sq_nonneg (t - b / a)),
      show b ^ 2 / a - (2 * t * b - t ^ 2 * a) = a * (t - b / a) ^ 2 by field_simp [ha.ne']; ring]
private lemma oneD_quad_eq {a : ℝ} (ha : 0 < a) (b : ℝ) :
    0 ≤ max b 0 / a ∧ 2 * (max b 0 / a) * b - (max b 0 / a) ^ 2 * a = (max b 0) ^ 2 / a := by
  refine ⟨div_nonneg (le_max_right _ _) ha.le, ?_⟩
  rcases le_or_gt b 0 with hb | hb <;>
    [simp [max_eq_right hb]; (rw [max_eq_left hb.le]; field_simp [ha.ne']; ring)]
private lemma quadrantQuad_le_max_edges_of_neg {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef)
    {w z : E2} (hz0 : 0 ≤ z 0) (hz1 : 0 ≤ z 1) (hlt : (clm K⁻¹ w) 0 < 0 ∨ (clm K⁻¹ w) 1 < 0) :
    2 * quadrantQuad K w z ≤ max ((max (w 0) 0) ^ 2 / K 0 0) ((max (w 1) 0) ^ 2 / K 1 1) := by
  let zu := clm K⁻¹ w; let step (a z0 : ℝ) := if a < 0 then z0 / (z0 - a) else 1
  let s := min (step (zu 0) (z 0)) (step (zu 1) (z 1))
  have hstep {a z0 : ℝ} (hz : 0 ≤ z0) : 0 ≤ step a z0 ∧ (a < 0 → step a z0 < 1) := by
    by_cases ha : a < 0
    · simp only [step, ha, ↓reduceIte]
      exact ⟨div_nonneg hz (by linarith), fun _ ↦ (div_lt_one (by linarith)).mpr (by linarith)⟩
    · simp [step, ha]
  have hs_nn : 0 ≤ s := le_min (hstep hz0).1 (hstep hz1).1
  have hs_lt : s < 1 := hlt.elim (fun h0 ↦ (min_le_left _ _).trans_lt ((hstep hz0).2 h0))
    (fun h1 ↦ (min_le_right _ _).trans_lt ((hstep hz1).2 h1))
  let b : E2 := (1 - s) • z + s • zu
  have hq : 2 * quadrantQuad K w z ≤ 2 * quadrantQuad K w b := by
    have hb := two_mul_quadrantQuad_eq_sq hK w b
    rw [show b - zu = (1 - s) • (z - zu) from by ext i; simp [b]; ring, map_smul,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hb
    nlinarith [two_mul_quadrantQuad_eq_sq hK w z, inner_clm_nonneg hK.posSemidef (z - zu),
      show (1 - s) * (1 - s) ≤ 1 by nlinarith]
  have hco {a z0 : ℝ} (hz : 0 ≤ z0) (hle : s ≤ step a z0) : 0 ≤ (1 - s) * z0 + s * a := by
    by_cases ha : a < 0
    · simp only [step, ha, ↓reduceIte] at hle; linarith [(le_div_iff₀ (by linarith)).mp hle]
    · exact add_nonneg (mul_nonneg (by linarith) hz) (mul_nonneg hs_nn (not_lt.mp ha))
  have hhit {a z0 : ℝ} (hz : 0 ≤ z0) (he : s = step a z0) : (1 - s) * z0 + s * a = 0 := by
    have ha : a < 0 := by by_contra hn; simp [step, hn] at he; linarith
    rw [he]; simp only [step, ha, ↓reduceIte]; field_simp [show z0 - a ≠ 0 by linarith]; ring
  rcases min_cases (step (zu 0) (z 0)) (step (zu 1) (z 1)) with ⟨he, _⟩ | ⟨he, _⟩
  · rw [show b = lp2 ![0, b 1] from by ext i; fin_cases i <;> simp [b, hhit hz0 he],
      two_mul_quadrantQuad_edge1] at hq
    exact hq.trans <| (oneD_quad_le hK.diag_pos (hco hz1 (min_le_right _ _))).trans
      (le_max_right _ _)
  · rw [show b = lp2 ![b 0, 0] from by ext i; fin_cases i <;> simp [b, hhit hz1 he],
      two_mul_quadrantQuad_edge0] at hq
    exact hq.trans <| (oneD_quad_le hK.diag_pos (hco hz0 (min_le_left _ _))).trans
      (le_max_left _ _)
/-- **Explicit closed-form candidate maximum**:
`T_0(w) = max A_1 (max A_2 (if 0 ≤ z_u 0 ∧ 0 ≤ z_u 1 then ⟪w, z_u⟫ else 0)) - A_2`. -/
theorem zeroFrailtyLimitStat_eq_explicit {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef)
    (w : EuclideanSpace ℝ (Fin 2)) :
    let A₁ := (max (w 0) 0) ^ 2 / K 0 0; let A₂ := (max (w 1) 0) ^ 2 / K 1 1
    let zu := Matrix.toEuclideanCLM (𝕜 := ℝ) K⁻¹ w
    zeroFrailtyLimitStat K w =
      max A₁ (max A₂ (if 0 ≤ zu 0 ∧ 0 ≤ zu 1 then ⟪w, zu⟫ else 0)) - A₂ := by
  intro A₁ A₂ zu; have hK00 : 0 < K 0 0 := hK.diag_pos; have hK11 : 0 < K 1 1 := hK.diag_pos
  have hE0 := oneD_quad_eq hK00 (w 0); have hE1 := oneD_quad_eq hK11 (w 1)
  let Sq := {y | ∃ z : E2, 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ y = quadrantQuad K w z}
  let Se := {y | ∃ t : ℝ, 0 ≤ t ∧ y = quadrantQuad K w (lp2 ![0, t])}
  have hEdge : 2 * sSup Se = A₂ := by
    have hle : sSup Se ≤ A₂ / 2 := csSup_le ⟨quadrantQuad K w 0, 0, le_rfl,
      congrArg (quadrantQuad K w) (by ext i; fin_cases i <;> simp)⟩ fun _ ⟨t, ht, hy⟩ ↦ by
      subst hy; linarith [oneD_quad_le hK11 ht (b := w 1), two_mul_quadrantQuad_edge1 K w t]
    linarith [le_csSup (bddAbove_quadrantQuad_edge hK w) ⟨_, hE1.1, rfl⟩,
      two_mul_quadrantQuad_edge1 K w (max (w 1) 0 / K 1 1), hE1.2]
  let M := max A₁ (max A₂ (if 0 ≤ zu 0 ∧ 0 ≤ zu 1 then ⟪w, zu⟫ else 0))
  have hPt (z : E2) (h0 : 0 ≤ z 0) (h1 : 0 ≤ z 1) : 2 * quadrantQuad K w z ≤ 2 * sSup Sq := by
    linarith [le_csSup (bddAbove_quadrantQuad_quadrant hK w) ⟨z, h0, h1, rfl⟩]
  have hGe : M ≤ 2 * sSup Sq := max_le
    (by linarith [hPt (lp2 ![max (w 0) 0 / K 0 0, 0]) (by simpa using hE0.1) (by simp),
      two_mul_quadrantQuad_edge0 K w (max (w 0) 0 / K 0 0), hE0.2])
    (max_le (by linarith [hPt (lp2 ![0, max (w 1) 0 / K 1 1]) (by simp) (by simpa using hE1.1),
      two_mul_quadrantQuad_edge1 K w (max (w 1) 0 / K 1 1), hE1.2])
      (by split_ifs with hzu
          · have hsq := two_mul_quadrantQuad_eq_sq hK w zu; dsimp only [zu] at hsq
            simp only [sub_self, map_zero, inner_zero_right, sub_zero] at hsq
            linarith [hPt zu hzu.1 hzu.2]
          · have hle := hPt 0 le_rfl le_rfl; simp [quadrantQuad_def] at hle; linarith))
  have hLe : 2 * sSup Sq ≤ M := by
    suffices hsub : sSup Sq ≤ M / 2 by linarith
    refine csSup_le ⟨quadrantQuad K w 0, 0, le_rfl, le_rfl, rfl⟩ fun _ ⟨z, hz0, hz1, hy⟩ ↦ ?_
    subst hy; suffices h : 2 * quadrantQuad K w z ≤ M by linarith
    by_cases hzu : 0 ≤ zu 0 ∧ 0 ≤ zu 1
    · have hA3 : ⟪w, zu⟫ ≤ M := le_trans (le_trans (le_of_eq
        (ite_eq_left_iff.mpr fun h ↦ absurd hzu h).symm) (le_max_right _ _)) (le_max_right _ _)
      linarith [inner_clm_nonneg hK.posSemidef (z - zu), two_mul_quadrantQuad_eq_sq hK w z]
    · exact (quadrantQuad_le_max_edges_of_neg hK hz0 hz1 (by by_contra! hge; exact hzu hge)).trans
        (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)))
  rw [zeroFrailtyLimitStat_def]; change 2 * (sSup Sq - sSup Se) = M - A₂
  linarith [le_antisymm hLe hGe]
theorem zeroFrailtyLimitStat_nonneg {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef)
    (w : EuclideanSpace ℝ (Fin 2)) : 0 ≤ zeroFrailtyLimitStat K w := by
  rw [zeroFrailtyLimitStat_eq_explicit hK w]
  exact sub_nonneg.mpr ((le_max_left _ _).trans (le_max_right _ _))
theorem continuous_zeroFrailtyLimitStat {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef) :
    Continuous (zeroFrailtyLimitStat K) := by
  let zu (w : E2) := clm K⁻¹ w; let e (i : Fin 2) (w : E2) := (max (w i) 0) ^ 2 / K i i
  let g₁ (w : E2) := ⟪w, zu w⟫ - e 1 w; let g₂ (w : E2) := max (e 0 w) (e 1 w) - e 1 w
  let F₁ : Set E2 := {w | 0 ≤ zu w 0 ∧ 0 ≤ zu w 1}
  let F₂ : Set E2 := {w | zu w 0 ≤ 0} ∪ {w | zu w 1 ≤ 0}
  have hzu : Continuous zu := (clm K⁻¹).continuous
  have hp i : Continuous (fun w : E2 ↦ zu w i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hzu
  have he i : Continuous (e i) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.max continuous_const).pow 2).div_const _
  have hE (w p : E2) : 2 * quadrantQuad K w p ≤ ⟪w, zu w⟫ := by
    linarith [two_mul_quadrantQuad_eq_sq hK w p, inner_clm_nonneg hK.posSemidef (p - zu w)]
  have he0 w : e 0 w ≤ ⟪w, zu w⟫ := by
    simpa [two_mul_quadrantQuad_edge0, (oneD_quad_eq hK.diag_pos _).2]
      using hE w (lp2 ![max (w 0) 0 / K 0 0, 0])
  have he1 w : e 1 w ≤ ⟪w, zu w⟫ := by
    simpa [two_mul_quadrantQuad_edge1, (oneD_quad_eq hK.diag_pos _).2]
      using hE w (lp2 ![0, max (w 1) 0 / K 1 1])
  have heq1 : ∀ w ∈ F₁, zeroFrailtyLimitStat K w = g₁ w := fun w hw ↦ by
    rw [zeroFrailtyLimitStat_eq_explicit hK w]
    change max (e 0 w) (max (e 1 w) (if 0 ≤ zu w 0 ∧ 0 ≤ zu w 1 then ⟪w, zu w⟫ else 0)) - _ = _
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (show 0 ≤ zu w 0 ∧ 0 ≤ zu w 1 from hw) h,
      max_eq_right (he1 w), max_eq_right (he0 w)]
  have heq2 : ∀ w ∈ F₂, zeroFrailtyLimitStat K w = g₂ w := fun w hw ↦ by
    rw [zeroFrailtyLimitStat_eq_explicit hK w]
    change max (e 0 w) (max (e 1 w) (if 0 ≤ zu w 0 ∧ 0 ≤ zu w 1 then ⟪w, zu w⟫ else 0)) - _ = _
    by_cases h : 0 ≤ zu w 0 ∧ 0 ≤ zu w 1
    · have hbd : ⟪w, zu w⟫ ≤ max (e 0 w) (e 1 w) := hw.elim
        (fun h0 ↦ le_trans (by
          have hq := two_mul_quadrantQuad_edge1 K w (zu w 1)
          rw [show lp2 ![0, zu w 1] = zu w from by ext i; fin_cases i <;>
            simp [le_antisymm h0 h.1], two_mul_quadrantQuad_eq_sq hK w (zu w),
            show zu w - clm K⁻¹ w = 0 from sub_self _, map_zero, inner_zero_right, sub_zero] at hq
          exact hq.symm ▸ oneD_quad_le hK.diag_pos h.2) (le_max_right _ _))
        (fun h1 ↦ le_trans (by
          have hq := two_mul_quadrantQuad_edge0 K w (zu w 0)
          rw [show lp2 ![zu w 0, 0] = zu w from by ext i; fin_cases i <;>
            simp [le_antisymm h1 h.2], two_mul_quadrantQuad_eq_sq hK w (zu w),
            show zu w - clm K⁻¹ w = 0 from sub_self _, map_zero, inner_zero_right, sub_zero] at hq
          exact hq.symm ▸ oneD_quad_le hK.diag_pos h.1) (le_max_left _ _))
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc, ← max_assoc, max_eq_left hbd]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h,
        max_eq_left (div_nonneg (sq_nonneg _) hK.diag_pos.le)]
  rw [continuous_iff_isClosed]; intro s hs
  have hpre : zeroFrailtyLimitStat K ⁻¹' s = (F₁ ∩ g₁ ⁻¹' s) ∪ (F₂ ∩ g₂ ⁻¹' s) := by
    ext w; simp only [mem_preimage, mem_union, mem_inter_iff]
    refine ⟨fun hw ↦ ?_, fun h ↦ h.elim (fun x ↦ heq1 w x.1 ▸ x.2) (fun x ↦ heq2 w x.1 ▸ x.2)⟩
    rcases le_or_gt (zu w 0) 0 with h0 | h0
    · exact Or.inr ⟨Or.inl h0, heq2 w (Or.inl h0) ▸ hw⟩
    · rcases le_or_gt (zu w 1) 0 with h1 | h1 <;>
        [exact Or.inr ⟨Or.inr h1, heq2 w (Or.inr h1) ▸ hw⟩;
         exact Or.inl ⟨⟨h0.le, h1.le⟩, heq1 w ⟨h0.le, h1.le⟩ ▸ hw⟩]
  rw [hpre]
  exact (((isClosed_le continuous_const (hp 0)).inter (isClosed_le continuous_const (hp 1))).inter
    (hs.preimage ((continuous_id.inner hzu).sub (he 1)))).union
    (((isClosed_le (hp 0) continuous_const).union (isClosed_le (hp 1) continuous_const)).inter
      (hs.preimage (((he 0).max (he 1)).sub (he 1))))
theorem measurable_zeroFrailtyLimitStat {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef) :
    Measurable (zeroFrailtyLimitStat K) := (continuous_zeroFrailtyLimitStat hK).measurable
end QuadrantStatistic

/-! ### 3. Uncorrelated Recovery and Negative Correlation Analysis -/

section UncorrelatedAndNegCorr
private lemma ne01 : (0 : Fin 2) ≠ 1 := by decide
private lemma ne10 : (1 : Fin 2) ≠ 0 := by decide
private lemma measurable_coord (i : Fin 2) : Measurable (fun w : E2 ↦ w i) := by fun_prop
private lemma measurable_orthog (K : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    Measurable (fun w : E2 ↦ w i - (K 0 1 / K j j) * w j) := by fun_prop
private lemma map_inner_finTwo_gaussianReal {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef)
    (u : E2) (v : ℝ≥0) (hv : ⟪u, clm K u⟫ = v) :
    (multivariateGaussian 0 K).map (fun w ↦ ⟪w, u⟫) = gaussianReal 0 v := by
  rw [map_inner_right_multivariateGaussian 0 u hK.posSemidef, inner_zero_left]
  exact congrArg (gaussianReal 0) <| Subtype.ext
    (by change u.ofLp ⬝ᵥ K.mulVec u.ofLp = (v : ℝ); rw [dot_mulVec_inner, hv])
private lemma cond_var_pos {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef) {i j : Fin 2}
    (hij : i ≠ j) : 0 < K i i - K 0 1 ^ 2 / K j j := by
  have hdet := hK.det_pos; rw [Matrix.det_fin_two, (posDef_isSymm hK).apply 0 1] at hdet
  have h0 := hK.diag_pos (i := 0); have h1 := hK.diag_pos (i := 1)
  fin_cases i <;> fin_cases j <;> simp_all [sub_pos, div_lt_iff₀] <;> linarith
private abbrev condVarNN {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef) {i j : Fin 2}
    (hij : i ≠ j) : ℝ≥0 := ⟨K i i - K 0 1 ^ 2 / K j j, (cond_var_pos hK hij).le⟩
private lemma condVarNN_ne_zero {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef) {i j : Fin 2}
    (hij : i ≠ j) : condVarNN hK hij ≠ 0 := NNReal.coe_ne_zero.mp (cond_var_pos hK hij).ne'
private lemma diagNN_ne {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef) (i : Fin 2) :
    (⟨K i i, (hK.diag_pos (i := i)).le⟩ : ℝ≥0) ≠ 0 :=
  NNReal.coe_ne_zero.mp (hK.diag_pos (i := i)).ne'
private lemma gaussianReal_singleton_zero (v : ℝ≥0) (hv : v ≠ 0) (r : ℝ) :
    gaussianReal 0 v {r} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) hv; exact measure_singleton r
private lemma finTwo_single_inner_K (K : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    ⟪EuclideanSpace.single i (1 : ℝ), clm K (EuclideanSpace.single j (1 : ℝ))⟫ = K i j := by
  rw [EuclideanSpace.inner_single_left]; simp [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
private lemma map_coord_multivariateGaussian {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef)
    (i : Fin 2) : (multivariateGaussian 0 K).map (fun w : E2 ↦ w i) =
      gaussianReal 0 ⟨K i i, (hK.diag_pos (i := i)).le⟩ := by
  rw [show (fun w : E2 ↦ w i) = fun w ↦ ⟪w, EuclideanSpace.single i 1⟫ from
    funext fun w ↦ by simp [EuclideanSpace.inner_single_right]]
  exact map_inner_finTwo_gaussianReal hK _ _ (finTwo_single_inner_K K i i)
private lemma map_orthog_multivariateGaussian {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef)
    {i j : Fin 2} (hij : i ≠ j) : (multivariateGaussian 0 K).map
      (fun w : E2 ↦ w i - (K 0 1 / K j j) * w j) = gaussianReal 0 (condVarNN hK hij) := by
  let u : E2 := EuclideanSpace.single i 1 - (K 0 1 / K j j) • EuclideanSpace.single j 1
  have hs : K j i = K 0 1 ∧ K i j = K 0 1 := by
    fin_cases i <;> fin_cases j <;> simp_all [(posDef_isSymm hK).apply 0 1]
  rw [show (fun w : E2 ↦ w i - (K 0 1 / K j j) * w j) = fun w ↦ ⟪w, u⟫ from funext fun w ↦ by
    simp [u, inner_sub_right, inner_smul_right, EuclideanSpace.inner_single_right]]
  refine map_inner_finTwo_gaussianReal hK u (condVarNN hK hij) ?_
  simp only [u, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, finTwo_single_inner_K, hs.1, hs.2]
  change _ = K i i - K 0 1 ^ 2 / K j j; field_simp [(hK.diag_pos (i := j)).ne']; ring
private lemma indepFun_orthogonal_component_swap {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef) :
    IndepFun (fun w : E2 ↦ w 1 - (K 0 1 / K 0 0) * w 0) (fun w : E2 ↦ w 0)
      (multivariateGaussian 0 K) := by
  let L0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  have hid : HasGaussianLaw (id : E2 → E2) (multivariateGaussian 0 K) :=
    IsGaussian.hasGaussianLaw_id
  have hm i : MemLp (fun w : E2 ↦ w i) 2 (multivariateGaussian 0 K) := by
    simpa [Function.comp_id] using (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hid.memLp_two
  refine (hid.map ((EuclideanSpace.proj (𝕜 := ℝ) 1 -
    (K 0 1 / K 0 0) • L0).prod L0)).indepFun_of_covariance_eq_zero ?_
  change cov[(fun w : E2 ↦ w 1) - (K 0 1 / K 0 0) • (fun w : E2 ↦ w 0),
    fun w : E2 ↦ w 0; _] = 0
  rw [covariance_sub_left (hm 1) ((hm 0).const_smul _) (hm 0), covariance_smul_left,
    covariance_eval_multivariateGaussian hK.posSemidef 1 0,
    covariance_eval_multivariateGaussian hK.posSemidef 0 0, (posDef_isSymm hK).apply 0 1]
  field_simp [(hK.diag_pos (i := 0)).ne']; ring
private lemma gaussianReal_Ioi_sqrt_mul_eq (v : ℝ≥0) (hv : v ≠ 0) {c x : ℝ} (hc : 0 ≤ c)
    (hx : (v : ℝ) = x) : (gaussianReal 0 v).real (Set.Ioi (Real.sqrt (c * x))) =
      (gaussianReal 0 1).real (Set.Ioi (Real.sqrt c)) := by
  subst hx; rw [measureReal_Ioi_gaussianReal_eq_cdf 0 hv, measureReal_Ioi_gaussianReal_eq_cdf 0
    one_ne_zero]; congr 1; simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one]
  rw [Real.sqrt_mul hc, neg_div, mul_div_cancel_right₀ _
    (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))).ne']
private lemma measureReal_orthog01_inter_coord1_pos {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef)
    {s : Set ℝ} (hs : MeasurableSet s) : (multivariateGaussian 0 K).real
      ((fun w ↦ w 0 - (K 0 1 / K 1 1) * w 1) ⁻¹' s ∩ (fun w ↦ w 1) ⁻¹' Set.Ioi 0) =
      (gaussianReal 0 (condVarNN hK ne01)).real s * (1 / 2) := by
  rw [Measure.real, (indepFun_orthogonal_component_multivariateGaussian_finTwo
      hK).measure_inter_preimage_eq_mul _ _ hs measurableSet_Ioi, ENNReal.toReal_mul,
    ← Measure.map_apply (measurable_orthog K 0 1) hs, map_orthog_multivariateGaussian hK ne01,
    ← Measure.map_apply (measurable_coord 1) measurableSet_Ioi, map_coord_multivariateGaussian hK 1]
  change _ * (gaussianReal 0 ⟨K 1 1, _⟩).real (Set.Ioi 0) = _
  rw [measureReal_Ioi_gaussianReal_eq_cdf 0 (diagNN_ne hK 1) 0, sub_zero, zero_div,
    cdf_gaussianReal_self 0 one_ne_zero]; rfl
private lemma max_sq_div_gt_iff {x a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    c < (max x 0) ^ 2 / a ↔ Real.sqrt (c * a) < x := by
  have hp : 0 < Real.sqrt (c * a) := Real.sqrt_pos.mpr (mul_pos hc ha)
  conv_lhs => rw [lt_div_iff₀ ha, ← Real.sq_sqrt (mul_pos hc ha).le, sq_lt_sq,
    abs_of_pos hp, abs_of_nonneg (le_max_right x 0), lt_max_iff]
  exact or_iff_left (not_lt.mpr hp.le)
private lemma neg_cov_zu_identities {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef) (w : E2) :
    let w₁_2 := w 0 - (K 0 1 / K 1 1) * w 1; let w₂_1 := w 1 - (K 0 1 / K 0 0) * w 0
    let k₁₁_2 := K 0 0 - K 0 1 ^ 2 / K 1 1; let k₂₂_1 := K 1 1 - K 0 1 ^ 2 / K 0 0
    let v : E2 := lp2 ![w₁_2 / k₁₁_2, w₂_1 / k₂₂_1]
    clm K v = w ∧ clm K⁻¹ w = v ∧ ⟪w, v⟫ = w 1 ^ 2 / K 1 1 + w₁_2 ^ 2 / k₁₁_2 ∧
      ⟪w, v⟫ = w 0 ^ 2 / K 0 0 + w₂_1 ^ 2 / k₂₂_1 := by
  intro w₁_2 w₂_1 k₁₁_2 k₂₂_1 v; have hK00 := hK.diag_pos (i := 0)
  have hK11 := hK.diag_pos (i := 1); have h10 : K 1 0 = K 0 1 := (posDef_isSymm hK).apply 0 1
  let D := K 0 0 * K 1 1 - K 0 1 ^ 2
  have hdet : D ≠ 0 := ne_of_gt (by
    have h := hK.det_pos; rw [Matrix.det_fin_two, h10] at h; dsimp only [D]; linarith)
  have hk1 : k₁₁_2 = D / K 1 1 := by simp only [k₁₁_2, D]; field_simp [hK11.ne']
  have hk2 : k₂₂_1 = D / K 0 0 := by simp only [k₂₂_1, D]; field_simp [hK00.ne']
  have hKv : clm K v = w := by
    ext i; rw [finTwo_clm]; simp only [v, lp2, WithLp.equiv_symm_apply_ofLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hk1, hk2]
    fin_cases i <;> [change K 0 0 * _ + K 0 1 * _ = w 0;
        (change K 1 0 * _ + K 1 1 * _ = w 1; rw [h10])] <;>
      (dsimp only [w₁_2, w₂_1]; field_simp [hdet, hK00.ne', hK11.ne']; ring)
  refine ⟨hKv, by rw [← hKv, clm_inv_mul hK v], ?_, ?_⟩ <;>
  · rw [finTwo_inner]; simp only [v, lp2, WithLp.equiv_symm_apply_ofLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hk1, hk2]
    dsimp only [w₁_2, w₂_1]; field_simp [hdet, hK00.ne', hK11.ne']; ring
/-- When `K 0 1 = 0`, `T_0(w)` simplifies to `max(w 0, 0)^2 / K 0 0`. -/
theorem zeroFrailtyLimitStat_eq_of_diag {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef)
    (hK01 : K 0 1 = 0) (w : EuclideanSpace ℝ (Fin 2)) :
    zeroFrailtyLimitStat K w = (max (w 0) 0) ^ 2 / K 0 0 := by
  have hK00 : 0 < K 0 0 := hK.diag_pos; have hK11 : 0 < K 1 1 := hK.diag_pos
  obtain ⟨_, hzu, hwzu, _⟩ := neg_cov_zu_identities hK w
  simp only [hK01, zero_div, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at hzu hwzu
  rw [zeroFrailtyLimitStat_eq_explicit hK w, hzu, hwzu]
  change max _ (max _ (if 0 ≤ w 0 / K 0 0 ∧ 0 ≤ w 1 / K 1 1 then _ else 0)) - _ = _
  simp only [div_nonneg_iff, hK00.le, hK00.not_ge, hK11.le, hK11.not_ge, and_true, and_false,
    or_false]
  rcases le_or_gt 0 (w 0) with h0 | h0 <;> rcases le_or_gt 0 (w 1) with h1 | h1
  · simp [h0, h1, div_nonneg, sq_nonneg, hK00.le, hK11.le]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 h1.not_ge, max_eq_right h1.le]
    simp only [zero_pow two_ne_zero, zero_div, max_self, sub_zero,
      max_eq_left (div_nonneg (sq_nonneg _) hK00.le)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 h0.not_ge, max_eq_right h0.le]
    simp only [zero_pow two_ne_zero, zero_div, max_eq_left (div_nonneg (sq_nonneg _) hK11.le),
      max_eq_right (div_nonneg (sq_nonneg _) hK11.le), sub_self]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 h0.not_ge, max_eq_right h0.le,
      max_eq_right h1.le]
    simp
/-- Under uncorrelated adjusted scores (`K 0 1 = 0`), `T_0(W) ~ (1/2) δ_0 + (1/2) χ²_1`. -/
theorem map_zeroFrailtyLimitStat_of_diag {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef)
    (hK01 : K 0 1 = 0) :
    (multivariateGaussian 0 K).map (zeroFrailtyLimitStat K) = halfChiSqOneMeasure := by
  have hK00 := hK.diag_pos (i := 0); have hs00 : 0 < Real.sqrt (K 0 0) := Real.sqrt_pos.mpr hK00
  let u : E2 := (Real.sqrt (K 0 0))⁻¹ • EuclideanSpace.single 0 1
  have hvar : ⟪u, clm K u⟫ = 1 := by
    simp only [u, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      finTwo_single_inner_K]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hK00.le, inv_mul_cancel₀ hK00.ne']
  have hcomp : zeroFrailtyLimitStat K = (fun z : ℝ ↦ (max z 0) ^ 2) ∘ fun w ↦ ⟪w, u⟫ := by
    ext w; rw [zeroFrailtyLimitStat_eq_of_diag hK hK01 w, Function.comp_apply, show ⟪w, u⟫ =
      (Real.sqrt (K 0 0))⁻¹ * w 0 from by simp [u, inner_smul_right,
        EuclideanSpace.inner_single_right]]
    rw [← mul_zero (Real.sqrt (K 0 0))⁻¹, ← mul_max_of_nonneg _ _ (by positivity), mul_zero,
      mul_pow, inv_pow, Real.sq_sqrt hK00.le, inv_mul_eq_div]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), map_inner_finTwo_gaussianReal hK u 1
    hvar, map_max_zero_sq_gaussianReal_eq_halfChiSqOneMeasure]
/-- Three-branch piecewise formula for `T_0(W)` under `K 0 1 < 0`. -/
theorem zeroFrailtyLimitStat_eq_of_neg_cov {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef)
    (hK01 : K 0 1 < 0) (w : EuclideanSpace ℝ (Fin 2)) :
    let w₁_2 := w 0 - (K 0 1 / K 1 1) * w 1; let w₂_1 := w 1 - (K 0 1 / K 0 0) * w 0
    let k₁₁_2 := K 0 0 - K 0 1 ^ 2 / K 1 1; let k₂₂_1 := K 1 1 - K 0 1 ^ 2 / K 0 0
    zeroFrailtyLimitStat K w = if 0 < w 1 then (max w₁_2 0) ^ 2 / k₁₁_2
      else if 0 < w 0 then w 0 ^ 2 / K 0 0 + (max w₂_1 0) ^ 2 / k₂₂_1 else 0 := by
  intro w₁_2 w₂_1 k₁₁_2 k₂₂_1; have hK00 := hK.diag_pos (i := 0)
  have hK11 := hK.diag_pos (i := 1); have hk1 := cond_var_pos hK ne01
  have hk2 := cond_var_pos hK ne10; have h10 : K 1 0 = K 0 1 := (posDef_isSymm hK).apply 0 1
  obtain ⟨hKv, hzu, hA3_1, hA3_2⟩ := neg_cov_zu_identities hK w
  let v := lp2 ![w₁_2 / k₁₁_2, w₂_1 / k₂₂_1]
  rw [zeroFrailtyLimitStat_eq_explicit hK w, show clm K⁻¹ w = v from hzu]
  have hsq (x : ℝ) : (max x 0) ^ 2 ≤ x ^ 2 := by
    rcases le_or_gt x 0 with h | h <;> [simpa [max_eq_right h] using sq_nonneg x;
      simp [max_eq_left h.le]]
  have hle1 : (max (w 0) 0) ^ 2 / K 0 0 ≤ ⟪w, v⟫ := hA3_2 ▸ le_trans
    (div_le_div_of_nonneg_right (hsq _) hK00.le) (le_add_of_nonneg_right (by positivity))
  have hle2 : (max (w 1) 0) ^ 2 / K 1 1 ≤ ⟪w, v⟫ := hA3_1 ▸ le_trans
    (div_le_div_of_nonneg_right (hsq _) hK11.le) (le_add_of_nonneg_right (by positivity))
  by_cases hw1 : 0 < w 1
  · simp only [hw1, ↓reduceIte]
    by_cases hw12 : 0 < w₁_2
    · have hz0 : 0 ≤ v 0 := (div_pos hw12 hk1).le
      have hKv1 : K 1 0 * v 0 + K 1 1 * v 1 = w 1 := by rw [← finTwo_clm K v 1, hKv]
      have hz1 : 0 ≤ v 1 := (pos_of_mul_pos_right (by
        linarith [mul_nonpos_of_nonpos_of_nonneg (h10 ▸ hK01.le) hz0]) hK11.le).le
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hz0, hz1⟩ h, max_eq_right hle2, max_eq_right hle1,
        hA3_1, max_eq_left hw1.le, max_eq_left hw12.le]; ring
    · have hw0 : w 0 < 0 := by
        have := mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hK01 hK11) hw1
        dsimp only [w₁_2] at hw12; linarith [not_lt.mp hw12]
      rw [max_eq_left hw1.le, max_eq_right hw0.le, max_eq_right (not_lt.mp hw12)]
      simp only [zero_pow two_ne_zero, zero_div]; split_ifs with hnn
      · have h0 : w₁_2 = 0 := (div_eq_zero_iff.mp (le_antisymm (div_nonpos_of_nonpos_of_nonneg
          (not_lt.mp hw12) hk1.le) hnn.1)).resolve_right hk1.ne'
        rw [hA3_1, show w 0 - K 0 1 / K 1 1 * w 1 = 0 from h0, zero_pow two_ne_zero, zero_div,
          add_zero, max_self, max_eq_right (by positivity), sub_self]
      · rw [max_eq_left (by positivity : 0 ≤ w 1 ^ 2 / K 1 1),
          max_eq_right (by positivity : 0 ≤ w 1 ^ 2 / K 1 1), sub_self]
  · by_cases hw0 : 0 < w 0
    · simp only [hw1, hw0, ↓reduceIte, max_eq_right (not_lt.mp hw1), zero_pow two_ne_zero,
        zero_div, sub_zero]
      by_cases hw21 : 0 ≤ w₂_1
      · have hz1 : 0 ≤ v 1 := div_nonneg hw21 hk2.le
        have hKv0 : K 0 0 * v 0 + K 0 1 * v 1 = w 0 := by rw [← finTwo_clm K v 0, hKv]
        have hz0 : 0 ≤ v 0 := (pos_of_mul_pos_right (by
          linarith [mul_nonpos_of_nonpos_of_nonneg hK01.le hz1]) hK00.le).le
        have h0le : 0 ≤ ⟪w, v⟫ := by rw [hA3_2]; positivity
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hz0, hz1⟩ h, max_eq_right h0le,
          max_eq_right hle1, hA3_2, max_eq_left hw21]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 (div_neg_of_neg_of_pos (not_le.mp hw21)
          hk2).not_ge, max_self, max_eq_left (by positivity), max_eq_left hw0.le,
          max_eq_right (not_le.mp hw21).le]; simp
    · simp only [hw1, hw0, ↓reduceIte, max_eq_right (not_lt.mp hw1), max_eq_right (not_lt.mp hw0),
        zero_pow two_ne_zero, zero_div, sub_zero]
      split_ifs with hnn
      · have hle : ⟪w, v⟫ ≤ 0 := by
          rw [finTwo_inner]; exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hw0)
            hnn.1) (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hw1) hnn.2)
        simp [max_eq_left hle]
      · simp
/-- Exact point mass at zero under `K 0 1 < 0`. -/
theorem measureReal_zeroFrailtyLimitStat_eq_zero {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef)
    (hK01 : K 0 1 < 0) :
    (multivariateGaussian 0 K).real {w | zeroFrailtyLimitStat K w = 0} =
      1 / 2 + Real.arcsin (K 0 1 / (Real.sqrt (K 0 0) * Real.sqrt (K 1 1))) / (2 * Real.pi) := by
  let μ := multivariateGaussian 0 K
  have hk1 := cond_var_pos hK ne01; have hk2 := cond_var_pos hK ne10
  let S₁ : Set E2 := {w | w 0 ≤ 0 ∧ w 1 ≤ 0}
  let S₂ : Set E2 := {w | 0 < w 1 ∧ w 0 - (K 0 1 / K 1 1) * w 1 ≤ 0}
  have hset : {w | zeroFrailtyLimitStat K w = 0} = S₁ ∪ S₂ := by
    ext w; simp only [Set.mem_ofPred_eq, mem_union, S₁, S₂,
      zeroFrailtyLimitStat_eq_of_neg_cov hK hK01 w]
    split_ifs with hw1 hw0
    · simp [hw1, hw1.not_ge, hk1.ne']
    · have hp : 0 < w 0 ^ 2 / K 0 0 + (max (w 1 - (K 0 1 / K 0 0) * w 0) 0) ^ 2 /
          (K 1 1 - K 0 1 ^ 2 / K 0 0) := add_pos_of_pos_of_nonneg
        (div_pos (sq_pos_of_ne_zero hw0.ne') hK.diag_pos) (div_nonneg (sq_nonneg _) hk2.le)
      simp [hw1, hw0.not_ge, hp.ne']
    · simp [hw1, not_lt.mp hw0, not_lt.mp hw1]
  have hS2 : μ.real S₂ = 1 / 4 := by
    rw [show S₂ = (fun w ↦ w 0 - (K 0 1 / K 1 1) * w 1) ⁻¹' Set.Iic 0 ∩
        (fun w ↦ w 1) ⁻¹' Set.Ioi 0 by ext w; simp [S₂, and_comm],
      measureReal_orthog01_inter_coord1_pos hK measurableSet_Iic, ← cdf_eq_real,
      cdf_gaussianReal_self 0 (condVarNN_ne_zero hK ne01)]; norm_num
  have hS2m : MeasurableSet S₂ := (measurableSet_Ioi.preimage (measurable_coord 1)).inter
    (measurableSet_Iic.preimage (measurable_orthog K 0 1))
  change μ.real {w | zeroFrailtyLimitStat K w = 0} = _
  rw [hset, measureReal_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]) hS2m
    (measure_ne_top μ S₁) (measure_ne_top μ S₂),
    measureReal_multivariateGaussian_finTwo_nonpos hK, hS2]; ring
/-- Under negative correlation `K 0 1 < 0`, the point mass at zero is strictly `< 1 / 2`. -/
theorem measureReal_zeroFrailtyLimitStat_eq_zero_lt_half {K : Matrix (Fin 2) (Fin 2) ℝ}
    (hK : K.PosDef) (hK01 : K 0 1 < 0) :
    (multivariateGaussian 0 K).real {w | zeroFrailtyLimitStat K w = 0} < 1 / 2 := by
  rw [measureReal_zeroFrailtyLimitStat_eq_zero hK hK01]
  have h0 := hK.diag_pos (i := 0); have h1 := hK.diag_pos (i := 1)
  let ρ := K 0 1 / (Real.sqrt (K 0 0) * Real.sqrt (K 1 1))
  have hsq : K 0 1 ^ 2 < (Real.sqrt (K 0 0) * Real.sqrt (K 1 1)) ^ 2 := by
    have hdet := hK.det_pos; rw [Matrix.det_fin_two, (posDef_isSymm hK).apply 0 1] at hdet
    rw [mul_pow, Real.sq_sqrt h0.le, Real.sq_sqrt h1.le]; linarith
  have hρ_gt : -1 ≤ ρ :=
    (le_div_iff₀ (by positivity)).mpr (by linarith [(abs_lt_of_sq_lt_sq' hsq (by positivity)).1])
  have hρ_neg : ρ < 0 := div_neg_of_neg_of_pos hK01 (by positivity)
  have harc : Real.arcsin ρ < 0 := by
    by_contra! hnn
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hnn (by
      linarith [Real.pi_pos, Real.arcsin_le_pi_div_two ρ])
    rw [Real.sin_arcsin hρ_gt (by linarith : ρ ≤ 1)] at hsin; linarith
  linarith [div_neg_of_neg_of_pos harc (by positivity : 0 < 2 * Real.pi)]
/-- Strict upper-tail domination under `K 0 1 < 0`: `(1/2) P(χ²_1 > c) < P(T_0(W) > c)`. -/
theorem measureReal_zeroFrailtyLimitStat_Ioi_gt {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef)
    (hK01 : K 0 1 < 0) {c : ℝ} (hc : 0 < c) :
    (1 / 2) * (chiSquaredMeasure 1).real (Set.Ioi c) <
      (multivariateGaussian 0 K).real {w | c < zeroFrailtyLimitStat K w} := by
  let μ := multivariateGaussian 0 K; have hK00 := hK.diag_pos (i := 0)
  have hk1 := cond_var_pos hK ne01; have hk2 := cond_var_pos hK ne10
  let a := Real.sqrt (c * K 0 0); have ha : 0 < a := Real.sqrt_pos.mpr (mul_pos hc hK00)
  let E₁ : Set E2 := {w | 0 < w 1 ∧ c < zeroFrailtyLimitStat K w}
  let E₂ : Set E2 := {w | w 1 ≤ 0 ∧ c < zeroFrailtyLimitStat K w}
  let tgt := (1 / 2) * (chiSquaredMeasure 1).real (Set.Ioi c)
  have htail : tgt = (gaussianReal 0 1).real (Set.Ioi √c) :=
    half_chiSquared_Ioi_eq_gaussianReal_Ioi_sqrt hc
  have hE1 : μ.real E₁ = (1 / 2) * tgt := by
    have hs : E₁ = (fun w ↦ w 0 - (K 0 1 / K 1 1) * w 1) ⁻¹'
        Set.Ioi (Real.sqrt (c * (K 0 0 - K 0 1 ^ 2 / K 1 1))) ∩ (fun w ↦ w 1) ⁻¹' Set.Ioi 0 := by
      ext w; by_cases hw1 : 0 < w 1
      · simp only [E₁, Set.mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi,
          zeroFrailtyLimitStat_eq_of_neg_cov hK hK01 w, ite_eq_left_iff.mpr fun h ↦ absurd hw1 h]
        rw [max_sq_div_gt_iff hk1 hc]; exact ⟨fun ⟨_, h⟩ ↦ ⟨h, hw1⟩, fun ⟨h, _⟩ ↦ ⟨hw1, h⟩⟩
      · simp [E₁, hw1]
    rw [show μ.real E₁ = _ from congrArg μ.real hs,
      measureReal_orthog01_inter_coord1_pos hK measurableSet_Ioi, htail,
      gaussianReal_Ioi_sqrt_mul_eq (condVarNN hK ne01) (condVarNN_ne_zero hK ne01) hc.le
        (x := K 0 0 - K 0 1 ^ 2 / K 1 1) rfl, mul_comm]
  let m0 := -(K 0 1 / K 0 0) * a
  let E₂s := (fun w : E2 ↦ w 1 - (K 0 1 / K 0 0) * w 0) ⁻¹' Set.Iic m0 ∩
    (fun w ↦ w 0) ⁻¹' Set.Ioi a
  have hE2s : E₂s ⊆ E₂ := fun w ⟨hm, ha_lt⟩ ↦ by
    simp only [mem_preimage, mem_Iic, mem_Ioi] at hm ha_lt
    have hw1 : w 1 < 0 := by
      have := mul_lt_mul_of_neg_left ha_lt (div_neg_of_neg_of_pos hK01 hK00); linarith
    refine ⟨hw1.le, ?_⟩
    rw [zeroFrailtyLimitStat_eq_of_neg_cov hK hK01 w, ite_eq_right_iff.mpr fun h ↦ absurd h
      hw1.not_gt, ite_eq_left_iff.mpr fun h ↦ absurd (ha.trans ha_lt) h]
    have h1 : c < w 0 ^ 2 / K 0 0 := by
      rw [lt_div_iff₀ hK00, ← Real.sq_sqrt (mul_pos hc hK00).le]
      exact pow_lt_pow_left₀ ha_lt ha.le two_ne_zero
    linarith [div_nonneg (sq_nonneg (max (w 1 - (K 0 1 / K 0 0) * w 0) 0)) hk2.le]
  have hE2gt : (1 / 2) * tgt < μ.real E₂s := by
    rw [Measure.real, (indepFun_orthogonal_component_swap hK).measure_inter_preimage_eq_mul _ _
      measurableSet_Iic measurableSet_Ioi, ENNReal.toReal_mul]
    have h1 : 1 / 2 < (μ ((fun w ↦ w 1 - (K 0 1 / K 0 0) * w 0) ⁻¹' Set.Iic m0)).toReal := by
      rw [← Measure.map_apply (measurable_orthog K 1 0) measurableSet_Iic,
        map_orthog_multivariateGaussian hK ne10]
      change 1 / 2 < (gaussianReal 0 (condVarNN hK ne10)).real (Set.Iic m0)
      rw [← cdf_eq_real, ← cdf_gaussianReal_self 0 (condVarNN_ne_zero hK ne10)]
      exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 (condVarNN_ne_zero hK ne10)
        (mul_pos (neg_pos.mpr (div_neg_of_neg_of_pos hK01 hK00)) ha)
    have h2 : (μ ((fun w ↦ w 0) ⁻¹' Set.Ioi a)).toReal = tgt := by
      rw [← Measure.map_apply (measurable_coord 0) measurableSet_Ioi,
        map_coord_multivariateGaussian hK 0, htail]
      exact gaussianReal_Ioi_sqrt_mul_eq ⟨K 0 0, hK00.le⟩ (diagNN_ne hK 0) hc.le rfl
    rw [h2]; exact mul_lt_mul_of_pos_right h1 (by
      rw [htail, measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero √c]
      exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _)
  have hsplit : {w | c < zeroFrailtyLimitStat K w} = E₁ ∪ E₂ := by
    ext w; exact ⟨fun hw ↦ (lt_or_ge 0 (w 1)).elim (fun h ↦ Or.inl ⟨h, hw⟩)
      (fun h ↦ Or.inr ⟨h, hw⟩), fun h ↦ h.elim (·.2) (·.2)⟩
  have hE2m : MeasurableSet E₂ := (measurableSet_Iic.preimage (measurable_coord 1)).inter
    (measurableSet_Ioi.preimage (measurable_zeroFrailtyLimitStat hK))
  change tgt < μ.real {w | c < zeroFrailtyLimitStat K w}
  rw [hsplit, measureReal_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.1, h2.1])
    hE2m (measure_ne_top μ E₁) (measure_ne_top μ E₂)]
  linarith [measureReal_mono hE2s (measure_ne_top μ E₂)]
/-- Asymptotic Type I error inflation under `K 0 1 < 0` for `α ∈ (0, 1/2)`. -/
theorem measureReal_zeroFrailtyLimitStat_Ioi_quantile_gt_alpha {K : Matrix (Fin 2) (Fin 2) ℝ}
    (hK : K.PosDef) (hK01 : K 0 1 < 0) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    α < (multivariateGaussian 0 K).real
      {w | stdNormalUpperQuantile α ^ 2 < zeroFrailtyLimitStat K w} := by
  have hz : 0 < stdNormalUpperQuantile α := by
    rw [stdNormalUpperQuantile_apply, ← stdNormalQuantile_one_half]
    exact strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩
      (by linarith)
  have hgt := measureReal_zeroFrailtyLimitStat_Ioi_gt hK hK01 (sq_pos_of_pos hz)
  rwa [show (1 / 2) * (chiSquaredMeasure 1).real (Set.Ioi (stdNormalUpperQuantile α ^ 2)) = α by
    rw [half_chiSquared_Ioi_eq_gaussianReal_Ioi_sqrt (sq_pos_of_pos hz), Real.sqrt_sq hz.le,
      Measure.measureReal_Ioi_eq_one_sub_cdf,
      cdf_gaussianReal_stdNormalUpperQuantile hα0 (by linarith)]; ring] at hgt
/-- Atomlessness of `T_0(W)` on `(0, ∞)` under negative correlation `K 0 1 < 0`. -/
theorem measure_zeroFrailtyLimitStat_eq_const_zero {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef)
    (hK01 : K 0 1 < 0) {c : ℝ} (hc : 0 < c) :
    (multivariateGaussian 0 K) {w | zeroFrailtyLimitStat K w = c} = 0 := by
  let μ := multivariateGaussian 0 K; have hK00 := hK.diag_pos (i := 0)
  have hk1 := cond_var_pos hK ne01
  let X (w : E2) := w 0; let Y (w : E2) := w 1 - (K 0 1 / K 0 0) * w 0
  let Z (w : E2) := w 0 - (K 0 1 / K 1 1) * w 1
  let A₁ : Set E2 := {w | 0 < w 1 ∧ zeroFrailtyLimitStat K w = c}
  let A₂ : Set E2 := {w | w 1 ≤ 0 ∧ 0 < w 0 ∧ zeroFrailtyLimitStat K w = c}
  have hsub : {w | zeroFrailtyLimitStat K w = c} ⊆ A₁ ∪ A₂ := fun w hw ↦ by
    rcases lt_or_ge 0 (w 1) with hw1 | hw1
    · exact Or.inl ⟨hw1, hw⟩
    · rcases lt_or_ge 0 (w 0) with hw0 | hw0
      · exact Or.inr ⟨hw1, hw0, hw⟩
      · have h0 := zeroFrailtyLimitStat_eq_of_neg_cov hK hK01 w
        simp only [hw1.not_gt, hw0.not_gt, ↓reduceIte] at h0; change _ = c at hw; linarith
  have hA1 : μ A₁ = 0 := by
    let r := Real.sqrt (c * (K 0 0 - K 0 1 ^ 2 / K 1 1))
    have hA1s : A₁ ⊆ Z ⁻¹' {r} := fun w ⟨hw1, hw⟩ ↦ by
      rw [zeroFrailtyLimitStat_eq_of_neg_cov hK hK01 w,
        ite_eq_left_iff.mpr fun h ↦ absurd hw1 h] at hw
      have hsq : (max (Z w) 0) ^ 2 = c * (K 0 0 - K 0 1 ^ 2 / K 1 1) := (div_eq_iff hk1.ne').mp hw
      have hZw : 0 < Z w := by
        by_contra! hle; rw [max_eq_right hle, zero_pow two_ne_zero] at hsq
        linarith [mul_pos hc hk1]
      rw [max_eq_left hZw.le] at hsq; simp only [mem_preimage, mem_singleton_iff]
      rw [← Real.sqrt_sq hZw.le, hsq]
    refine measure_mono_null hA1s ?_
    rw [← Measure.map_apply (measurable_orthog K 0 1) (measurableSet_singleton r),
      map_orthog_multivariateGaussian hK ne01]
    exact gaussianReal_singleton_zero (condVarNN hK ne01) (condVarNN_ne_zero hK ne01) r
  have hA2 : μ A₂ = 0 := by
    let S : Set (ℝ × ℝ) :=
      {p : ℝ × ℝ | p.1 ^ 2 / K 0 0 + (max p.2 0) ^ 2 / (K 1 1 - K 0 1 ^ 2 / K 0 0) = c}
    have hSm : MeasurableSet S := measurableSet_eq_fun ((measurable_fst.pow_const 2).div_const _
      |>.add (((measurable_snd.max measurable_const).pow_const 2).div_const _)) measurable_const
    have hA2s : A₂ ⊆ (fun w ↦ (X w, Y w)) ⁻¹' S := fun w ⟨hw1, hw0, hw⟩ ↦ by
      rw [zeroFrailtyLimitStat_eq_of_neg_cov hK hK01 w, ite_eq_right_iff.mpr fun h ↦ absurd h
        (not_lt.mpr hw1), ite_eq_left_iff.mpr fun h ↦ absurd hw0 h] at hw; exact hw
    have hmp : μ.map (fun w ↦ (X w, Y w)) = (μ.map X).prod (μ.map Y) :=
      (indepFun_iff_map_prod_eq_prod_map_map (measurable_coord 0).aemeasurable
        (measurable_orthog K 1 0).aemeasurable).mp (indepFun_orthogonal_component_swap hK).symm
    refine measure_mono_null hA2s ?_
    rw [← Measure.map_apply ((measurable_coord 0).prodMk (measurable_orthog K 1 0)) hSm,
      hmp, Measure.prod_apply_symm hSm]
    have hslice (y : ℝ) : (μ.map X) ((fun x ↦ (x, y)) ⁻¹' S) = 0 := by
      let r := Real.sqrt (K 0 0 * (c - (max y 0) ^ 2 / (K 1 1 - K 0 1 ^ 2 / K 0 0)))
      have hs : (fun x ↦ (x, y)) ⁻¹' S ⊆ {-r} ∪ {r} := fun x hx ↦ by
        have h1 : x ^ 2 / K 0 0 = c - (max y 0) ^ 2 / (K 1 1 - K 0 1 ^ 2 / K 0 0) := by
          linarith [show x ^ 2 / K 0 0 + (max y 0) ^ 2 / (K 1 1 - K 0 1 ^ 2 / K 0 0) = c from hx]
        have hxsq : x ^ 2 = r ^ 2 := by
          rw [Real.sq_sqrt (by rw [← h1]; positivity), ← h1, mul_div_cancel₀ _ hK00.ne']
        simpa [Set.singleton_union, or_comm] using sq_eq_sq_iff_eq_or_eq_neg.mp hxsq
      refine measure_mono_null hs ?_; rw [map_coord_multivariateGaussian hK 0]
      exact measure_union_null (gaussianReal_singleton_zero _ (diagNN_ne hK 0) _)
        (gaussianReal_singleton_zero _ (diagNN_ne hK 0) _)
    simp [hslice]
  exact measure_mono_null hsub (measure_union_null hA1 hA2)
end UncorrelatedAndNegCorr
end Papers.arxiv_2610_03685
end
