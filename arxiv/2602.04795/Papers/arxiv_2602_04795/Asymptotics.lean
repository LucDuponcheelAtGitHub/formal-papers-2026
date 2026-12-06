module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Vu Thanh, Nicolas Gillis,
   "Maximum-Volume Nonnegative Matrix Factorization", arXiv:2602.04795 (v1),
   https://arxiv.org/abs/2602.04795. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LogDet
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2602_04795.NormalizedMaxVol
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.PosDef

/-!
# Large-$\lambda$ Asymptotics, Fenchel Conjugates, Repaired Duality, and Volume Bounds

Formalization under standard Lean axioms of the Fenchel conjugate of
$f_0(G) = -\log\det(G + \delta I)$, large-$\lambda$ asymptotics and Lagrangian duality
for MaxVol NMF and Normalized MaxVol NMF, and the volume criterion range and endpoint attainment
theorems of Olivier Vu Thanh and Nicolas Gillis,
*Maximum-Volume Nonnegative Matrix Factorization* (`arXiv:2602.04795v1`).

## Main declarations

- **Fenchel conjugate of $f_0$**: `f0Barrier`, `f0ConjugateVal`,
  `f0Conjugate_eq_of_neg_posDef`, `f0_rankOne_line_eq`,
  `f0Conjugate_unbounded_of_not_neg_posDef`.
- **MaxVol NMF asymptotics & repaired duality**: `AppAFeasible`, `appA_unique_minimizer`,
  `appADualPaper`, `appADualRepaired`, `errata_appA_dual_sign_discrepancy`,
  `appA_repaired_weak_and_strong_duality`.
- **Normalized MaxVol NMF asymptotics, volume range & repaired minimization**: `AppBFeasible`,
  `appB_max_unique_minimizer_negLogDet`, `appBMaxDual`, `appB_max_weak_and_strong_duality`,
  `appBMinDualPaper`, `appBMinLagrangian`, `errata_appB_min_unconstrained_counterexample`,
  `errata_appB_min_conjugate_and_duality_counterexample`, `appB_min_psd_unique_minimizer`,
  `normMaxVol_volume_range`, `exists_rowNormalize_gram_eq_allOnes`,
  `exists_rowNormalize_gram_eq_one`, `normMaxVol_volume_range_width_eq`.

## Formalization Notes

- **MaxVol NMF asymptotic dual sign and multipliers (`MaxVol-NMF-arXiv.tex`)**:
  The stated dual writes $+\delta \mathrm{tr}(\lambda J - \nu)$ instead of
  $-\delta \mathrm{tr}(\lambda J - \nu)$, violating weak duality (witnessed at
  $r = a = \delta = 1$, $G = 0$, $\lambda = 10$, $\nu = 0$), and lists multipliers
  $(\lambda^*, \nu^*)$ with nonzero diagonal entries in $\nu^*$ that fail complementary
  slackness and do not attain zero duality gap (`errata_appA_dual_sign_discrepancy`).
  Theorem `appA_repaired_weak_and_strong_duality` proves weak and strong duality for
  `appADualRepaired` with $\lambda^* = (a / r + \delta)^{-1}$ and
  $\nu^* = (a / r + \delta)^{-1}(J - I)$.
- **Normalized MaxVol NMF lower-bound minimization: missing PSD constraint & convex conjugate**:
  The stated minimization problem omits $G \succeq 0$, allowing non-PSD symmetric matrices with
  strictly smaller objective at $r = 3$, $\delta = 1/2$
  (`errata_appB_min_unconstrained_counterexample`). Moreover, since
  $f_1(G) = \log\det(G + \delta I)$ is strictly concave, its convex Fenchel conjugate is
  $+\infty$ everywhere and the stated dual maximizes rather than minimizes the Lagrangian
  (`errata_appB_min_conjugate_and_duality_counterexample`). Adding $G \succeq 0$ yields global
  minimality and uniqueness of $G^* = J$ (`appB_min_psd_unique_minimizer`).
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix Topology
open scoped Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2602_04795

section PrivateHelpers

private def allOnesMatrix (r : ℕ) : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)

@[simp]
private lemma allOnesMatrix_apply {r : ℕ} (i j : Fin r) : allOnesMatrix r i j = 1 := rfl

private lemma allOnesMatrix_isSymm (r : ℕ) : (allOnesMatrix r).IsSymm := by ext i j; rfl

private lemma allOnesMatrix_posSemidef (r : ℕ) : (allOnesMatrix r).PosSemidef := by
  have h : allOnesMatrix r = Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) := by
    ext i j; simp [Matrix.vecMulVec]
  rw [h]; simpa using Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin r ↦ (1 : ℝ))

private lemma isHermitian_of_isSymm {r : ℕ} {G : Matrix (Fin r) (Fin r) ℝ}
    (hG : G.IsSymm) : G.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hG

private lemma isSymm_of_isHermitian {r : ℕ} {G : Matrix (Fin r) (Fin r) ℝ}
    (hG : G.IsHermitian) : G.IsSymm := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hG
  exact hG

private lemma frobenius_inner_eq_trace_transpose_mul {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℝ) : ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B

private lemma frobenius_inner_eq_trace_mul_of_isSymm {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsSymm) (B : Matrix (Fin r) (Fin r) ℝ) :
    ⟪A, B⟫_ℝ = (A * B).trace := by
  rw [frobenius_inner_eq_trace_transpose_mul, hA.eq]

private lemma posDef_add_smul_one_of_posSemidef {r : ℕ} {G : Matrix (Fin r) (Fin r) ℝ}
    (hG : G.PosSemidef) {delta : ℝ} (hdelta : 0 < delta) :
    (G + delta • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  have h1 : (delta • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := Matrix.PosDef.one.smul hdelta
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by simpa using hG.isHermitian.add h1.isHermitian, fun x hx ↦ ?_⟩
  simpa [Matrix.add_mulVec, dotProduct_add, star_trivial] using
    add_pos_of_nonneg_of_pos (hG.dotProduct_mulVec_nonneg x) (h1.dotProduct_mulVec_pos hx)

private lemma posDef_smul_one {r : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := Matrix.PosDef.one.smul hc

private lemma inv_smul_one {r : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin r) (Fin r) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  apply Matrix.inv_eq_right_inv; ext i j; simp [Matrix.mul_apply, Matrix.one_apply, hc]

private lemma det_smul_one {r : ℕ} (c : ℝ) :
    (c • (1 : Matrix (Fin r) (Fin r) ℝ)).det = c ^ r := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

private lemma log_det_smul_one {r : ℕ} (c : ℝ) :
    Real.log (c • (1 : Matrix (Fin r) (Fin r) ℝ)).det = r * Real.log c := by
  rw [det_smul_one, Real.log_pow]

private lemma det_one_add_vecMulVec {r : ℕ} (t : ℝ) {v : Fin r → ℝ} (hv : v ⬝ᵥ v = 1) :
    ((1 : Matrix (Fin r) (Fin r) ℝ) + t • Matrix.vecMulVec v v).det = 1 + t := by
  have hmat : (1 : Matrix (Fin r) (Fin r) ℝ) + t • Matrix.vecMulVec v v =
      1 + Matrix.replicateCol Unit (t • v) * Matrix.replicateRow Unit v := by
    rw [← Matrix.vecMulVec_eq Unit]; ext i j; simp [Matrix.vecMulVec, mul_assoc]
  rw [hmat, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, hv, smul_eq_mul,
    mul_one]

private lemma negLogDet_minimizer_of_trace_sub_nonpos {r : ℕ}
    {G_star G : Matrix (Fin r) (Fin r) ℝ} {delta c : ℝ} (hc : 0 < c)
    (hadd : G_star + delta • 1 = c • (1 : Matrix (Fin r) (Fin r) ℝ))
    (hB : (G + delta • 1).PosDef) (htr : (G - G_star).trace ≤ 0) :
    -r * Real.log c ≤ -Real.log (G + delta • 1).det ∧
      (-Real.log (G + delta • 1).det = -r * Real.log c ↔ G = G_star) := by
  have hA : (G_star + delta • 1).PosDef := by rw [hadd]; exact posDef_smul_one hc
  have hval : -Real.log (G_star + delta • 1).det = -r * Real.log c := by
    rw [hadd, log_det_smul_one]; ring
  have htr_le : ((G_star + delta • 1)⁻¹ * ((G + delta • 1) - (G_star + delta • 1))).trace ≤ 0 := by
    have hdiff : (G + delta • (1 : Matrix (Fin r) (Fin r) ℝ)) - c • 1 = G - G_star := by
      ext i j; by_cases hij : i = j <;> simp [← hadd, hij]
    rw [hadd, inv_smul_one hc.ne', hdiff, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hc.le) htr
  have hle := (Matrix.log_det_le_add_trace_mul_sub hA hB).trans (add_le_of_nonpos_right htr_le)
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq, hval]⟩⟩
  by_contra hne
  have hne' : G_star + delta • 1 ≠ G + delta • 1 := fun h ↦ hne (add_right_cancel h).symm
  have hlt := (Matrix.log_det_lt_add_trace_mul_sub hA hB hne').trans_le
    (add_le_of_nonpos_right htr_le)
  linarith

private lemma unitary_mul_transpose_self {r : ℕ} {G : Matrix (Fin r) (Fin r) ℝ}
    (hHerm : G.IsHermitian) :
    let U : Matrix (Fin r) (Fin r) ℝ := (hHerm.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
    U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ G = U * Matrix.diagonal hHerm.eigenvalues * Uᵀ := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [Matrix.conjTranspose_eq_transpose_of_trivial, star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
  · simpa [Matrix.conjTranspose_eq_transpose_of_trivial, star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
  · simpa [Unitary.conjStarAlgAut_apply, Matrix.conjTranspose_eq_transpose_of_trivial,
      Function.comp_def, star_eq_conjTranspose] using hHerm.spectral_theorem

private lemma log_det_add_smul_one_eq_sum {r : ℕ} {G : Matrix (Fin r) (Fin r) ℝ}
    (hHerm : G.IsHermitian) {delta : ℝ} (hpos : ∀ i, 0 < hHerm.eigenvalues i + delta) :
    Real.log (G + delta • (1 : Matrix (Fin r) (Fin r) ℝ)).det =
      ∑ i : Fin r, Real.log (hHerm.eigenvalues i + delta) := by
  obtain ⟨hUU, _, hspec⟩ := unitary_mul_transpose_self hHerm
  set U : Matrix (Fin r) (Fin r) ℝ := (hHerm.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
  have hsum_mat : G + delta • (1 : Matrix (Fin r) (Fin r) ℝ) =
      U * Matrix.diagonal (fun i ↦ hHerm.eigenvalues i + delta) * Uᵀ := by
    calc G + delta • (1 : Matrix (Fin r) (Fin r) ℝ)
        = U * Matrix.diagonal hHerm.eigenvalues * Uᵀ + delta • (U * Uᵀ) := by
          conv_lhs => rw [hspec]
          rw [hUU]
      _ = U * (Matrix.diagonal hHerm.eigenvalues +
            delta • (1 : Matrix (Fin r) (Fin r) ℝ)) * Uᵀ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one]
      _ = U * Matrix.diagonal (fun i ↦ hHerm.eigenvalues i + delta) * Uᵀ := by
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hdet : (G + delta • (1 : Matrix (Fin r) (Fin r) ℝ)).det =
      ∏ i : Fin r, (hHerm.eigenvalues i + delta) := by
    rw [hsum_mat, Matrix.det_mul, Matrix.det_mul, mul_comm _ (Matrix.diagonal _).det,
      mul_assoc, ← Matrix.det_mul, hUU, Matrix.det_one, mul_one, Matrix.det_diagonal]
  rw [hdet, Real.log_prod fun i _ ↦ (hpos i).ne']

private lemma iSup_eq_top_of_forall_coe_le {α : Type*} (f : α → EReal)
    (h : ∀ C : ℝ, ∃ a : α, ((C : ℝ) : EReal) ≤ f a) : (⨆ a : α, f a) = ⊤ := by
  refine top_le_iff.mp (le_of_forall_lt fun x hx ↦ ?_)
  induction x using EReal.rec with
  | top => exact absurd hx (lt_irrefl ⊤)
  | bot =>
    obtain ⟨a, ha⟩ := h 0
    exact lt_of_lt_of_le (EReal.bot_lt_coe 0) (ha.trans (le_iSup f a))
  | coe C =>
    obtain ⟨a, ha⟩ := h (C + 1)
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (lt_add_one C)) (ha.trans (le_iSup f a))

end PrivateHelpers

/-! ### Section 1: Fenchel Conjugate of $f_0(G) = -\log\det(G + \delta I)$ -/

section FenchelConjugate

variable {r : ℕ}

/-- Extended-real barrier $f_0(G) = -\log\det(G + \delta I)$ on $\mathbb{R}^{r \times r}$. -/
def f0Barrier (delta : ℝ) (G : Matrix (Fin r) (Fin r) ℝ) : EReal :=
  Matrix.negLogDetEReal (G + delta • 1)

/-- Definitional expansion of `f0Barrier`. -/
theorem f0Barrier_def (delta : ℝ) (G : Matrix (Fin r) (Fin r) ℝ) :
    f0Barrier delta G = Matrix.negLogDetEReal (G + delta • 1) := rfl

@[simp, grind =]
theorem f0Barrier_of_posDef {delta : ℝ} {G : Matrix (Fin r) (Fin r) ℝ}
    (hG : (G + delta • 1).PosDef) :
    f0Barrier delta G = ((-Real.log (G + delta • 1).det : ℝ) : EReal) :=
  Matrix.negLogDetEReal_of_posDef hG

@[simp, grind =]
theorem f0Barrier_of_not_posDef {delta : ℝ} {G : Matrix (Fin r) (Fin r) ℝ}
    (hG : ¬ (G + delta • 1).PosDef) : f0Barrier delta G = ⊤ :=
  Matrix.negLogDetEReal_of_not_posDef hG

/-- Closed-form Fenchel conjugate value
$f_0^*(Y) = \log\det(-Y)^{-1} - r - \delta\mathrm{tr}(Y)$ on $-\mathbb{S}^r_{++}$. -/
def f0ConjugateVal (delta : ℝ) (Y : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  Real.log (-Y)⁻¹.det - r - delta * Y.trace

/-- Definitional expansion of `f0ConjugateVal`. -/
theorem f0ConjugateVal_def (delta : ℝ) (Y : Matrix (Fin r) (Fin r) ℝ) :
    f0ConjugateVal delta Y = Real.log (-Y)⁻¹.det - r - delta * Y.trace := rfl

/-- Exact Fenchel conjugate of $f_0(G) = -\log\det(G + \delta I)$ when $-Y \succ 0$: both the
pointwise Fenchel–Young bound with unique equality at $G = (-Y)^{-1} - \delta I$ and the
extended-real supremum identity. -/
theorem f0Conjugate_eq_of_neg_posDef (delta : ℝ) {Y : Matrix (Fin r) (Fin r) ℝ}
    (hY : (-Y).PosDef) :
    (∀ G : Matrix (Fin r) (Fin r) ℝ, (G + delta • 1).PosDef →
      ⟪Y, G⟫_ℝ + Real.log (G + delta • 1).det ≤ f0ConjugateVal delta Y ∧
        (⟪Y, G⟫_ℝ + Real.log (G + delta • 1).det = f0ConjugateVal delta Y ↔
          G = (-Y)⁻¹ - delta • 1)) ∧
      (⨆ G : Matrix (Fin r) (Fin r) ℝ, (⟪Y, G⟫_ℝ : EReal) - f0Barrier delta G) =
        ((f0ConjugateVal delta Y : ℝ) : EReal) := by
  have hYsymm : Y.IsSymm := by
    have hneg := isSymm_of_isHermitian hY.isHermitian
    ext i j; have h := congrFun (congrFun hneg.eq i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; exact neg_inj.mp h
  set A : Matrix (Fin r) (Fin r) ℝ := (-Y)⁻¹
  have hA : A.PosDef := Matrix.posDef_inv_iff.mpr hY
  have hAinv : A⁻¹ = -Y :=
    Matrix.nonsing_inv_nonsing_inv (-Y) (isUnit_iff_ne_zero.mpr hY.det_pos.ne')
  have hpoint : ∀ G : Matrix (Fin r) (Fin r) ℝ, (G + delta • 1).PosDef →
      ⟪Y, G⟫_ℝ + Real.log (G + delta • 1).det ≤ f0ConjugateVal delta Y ∧
        (⟪Y, G⟫_ℝ + Real.log (G + delta • 1).det = f0ConjugateVal delta Y ↔
          G = (-Y)⁻¹ - delta • 1) := by
    intro G hG
    set B : Matrix (Fin r) (Fin r) ℝ := G + delta • 1
    have htr : (A⁻¹ * (B - A)).trace = -⟪Y, G⟫_ℝ - delta * Y.trace - r := by
      have h1 : (-Y) * ((G + delta • 1) - (-Y)⁻¹) = -(Y * G) - delta • Y - (-Y) * (-Y)⁻¹ := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.neg_apply, smul_eq_mul, mul_sub, mul_add, neg_mul, mul_ite,
          mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      have hmul : A⁻¹ * (B - A) = -(Y * G) - delta • Y - 1 := by
        rw [hAinv, h1, Matrix.mul_nonsing_inv (-Y) (isUnit_iff_ne_zero.mpr hY.det_pos.ne')]
      rw [hmul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_neg, Matrix.trace_smul,
        Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
        frobenius_inner_eq_trace_mul_of_isSymm hYsymm G]
    have hle := Matrix.log_det_le_add_trace_mul_sub hA hG
    have heq := Matrix.log_det_eq_add_trace_mul_sub_iff hA hG
    rw [htr] at hle heq
    refine ⟨by rw [f0ConjugateVal_def]; linarith, ?_⟩
    rw [f0ConjugateVal_def]
    have hiff1 : ⟪Y, G⟫_ℝ + Real.log B.det = Real.log A.det - r - delta * Y.trace ↔
        Real.log B.det = Real.log A.det + (-⟪Y, G⟫_ℝ - delta * Y.trace - r) := by
      constructor <;> intro h <;> linarith
    rw [hiff1, heq]
    exact ⟨fun h ↦ eq_sub_of_add_eq h.symm, fun h ↦ by subst h; exact (sub_add_cancel _ _).symm⟩
  refine ⟨hpoint, le_antisymm ?_ ?_⟩
  · refine iSup_le fun G ↦ ?_
    by_cases hG : (G + delta • 1).PosDef
    · rw [f0Barrier_of_posDef hG, ← EReal.coe_sub, EReal.coe_le_coe_iff, sub_neg_eq_add]
      exact (hpoint G hG).1
    · rw [f0Barrier_of_not_posDef hG]; simp
  · set G_star : Matrix (Fin r) (Fin r) ℝ := (-Y)⁻¹ - delta • 1
    have hG_star : (G_star + delta • 1).PosDef := by simpa [G_star, A] using hA
    refine le_iSup_of_le G_star ?_
    rw [f0Barrier_of_posDef hG_star, ← EReal.coe_sub, EReal.coe_le_coe_iff, sub_neg_eq_add]
    exact ((hpoint G_star hG_star).2.mpr rfl).ge

/-- Exact rank-one line identity for $G_t = I + t v v^\top$ with $\|v\|_2 = 1$:
$\langle Y, G_t \rangle + \log\det(G_t + \delta I) = \mathrm{tr}(Y) + t (v^\top Y v) +
r \log(1 + \delta) + \log(1 + t / (1 + \delta))$. -/
theorem f0_rankOne_line_eq (delta t : ℝ) (hdelta : 0 < 1 + delta)
    (ht : 0 < 1 + t / (1 + delta)) (Y : Matrix (Fin r) (Fin r) ℝ)
    {v : Fin r → ℝ} (hv : v ⬝ᵥ v = 1) :
    ⟪Y, (1 : Matrix (Fin r) (Fin r) ℝ) + t • Matrix.vecMulVec v v⟫_ℝ +
        Real.log (((1 : Matrix (Fin r) (Fin r) ℝ) + t • Matrix.vecMulVec v v) +
          delta • 1).det =
      Y.trace + t * (v ⬝ᵥ Y *ᵥ v) + r * Real.log (1 + delta) +
        Real.log (1 + t / (1 + delta)) := by
  have hinner : ⟪Y, (1 : Matrix (Fin r) (Fin r) ℝ) + t • Matrix.vecMulVec v v⟫_ℝ =
      Y.trace + t * (v ⬝ᵥ Y *ᵥ v) := by
    rw [frobenius_inner_eq_trace_transpose_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_transpose, Matrix.mul_vecMulVec,
      Matrix.trace_vecMulVec, smul_eq_mul, dotProduct_comm (Yᵀ *ᵥ v) v, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, dotProduct_comm (Y *ᵥ v) v]
  have hmat : ((1 : Matrix (Fin r) (Fin r) ℝ) + t • Matrix.vecMulVec v v) + delta • 1 =
      (1 + delta) • ((1 : Matrix (Fin r) (Fin r) ℝ) +
        (t / (1 + delta)) • Matrix.vecMulVec v v) := by
    ext i j; by_cases hij : i = j
    · simp [Matrix.vecMulVec, hij]; field_simp [hdelta.ne']; ring
    · simp [Matrix.vecMulVec, hij]; field_simp [hdelta.ne']
  have hdet2 : ((1 : Matrix (Fin r) (Fin r) ℝ) +
      (t / (1 + delta)) • Matrix.vecMulVec v v).det = 1 + t / (1 + delta) :=
    det_one_add_vecMulVec (t / (1 + delta)) hv
  rw [hinner, hmat, Matrix.det_smul, Fintype.card_fin, hdet2,
    Real.log_mul (pow_pos hdelta r).ne' ht.ne', Real.log_pow]
  ring

/-- When $Y$ is symmetric and $-Y \not\succ 0$ (with $r > 0$), the extended-real Fenchel conjugate
of $f_0$ at $Y$ is $+\infty$ (`⊤`). -/
theorem f0Conjugate_unbounded_of_not_neg_posDef (hr : 0 < r) (delta : ℝ)
    {Y : Matrix (Fin r) (Fin r) ℝ} (hYsymm : Y.IsSymm) (hY : ¬ (-Y).PosDef) :
    (⨆ G : Matrix (Fin r) (Fin r) ℝ, (⟪Y, G⟫_ℝ : EReal) - f0Barrier delta G) = ⊤ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hHermNeg : (-Y).IsHermitian := isHermitian_of_isSymm (by simpa using hYsymm.neg)
  have hnot_all : ¬ ∀ x : Fin (m + 1) → ℝ, x ≠ 0 → 0 < star x ⬝ᵥ (-Y) *ᵥ x := fun hall ↦
    hY ((Matrix.posDef_iff_dotProduct_mulVec).mpr ⟨hHermNeg, hall⟩)
  push Not at hnot_all
  obtain ⟨x, hx_ne, hx_le⟩ := hnot_all
  have hxx_pos : 0 < x ⬝ᵥ x := by
    have hnn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
    refine lt_of_le_of_ne hnn fun h0 ↦ hx_ne ?_
    ext i
    have hsingle := Finset.single_le_sum
      (f := fun j ↦ x j * x j) (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)
    exact mul_self_eq_zero.mp (le_antisymm (hsingle.trans h0.symm.le) (mul_self_nonneg (x i)))
  set nx : ℝ := Real.sqrt (x ⬝ᵥ x)
  have hnx_pos : 0 < nx := Real.sqrt_pos.mpr hxx_pos
  set v : Fin (m + 1) → ℝ := nx⁻¹ • x
  have hv : v ⬝ᵥ v = 1 := by
    simp only [v, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt hxx_pos.le, inv_mul_cancel₀ hxx_pos.ne']
  have hvYv : 0 ≤ v ⬝ᵥ Y *ᵥ v := by
    have hx_nonneg : 0 ≤ x ⬝ᵥ Y *ᵥ x := by simpa [Matrix.neg_mulVec, dotProduct_neg] using hx_le
    simp only [v, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hnx_pos.le) (mul_nonneg (inv_nonneg.mpr hnx_pos.le) hx_nonneg)
  refine iSup_eq_top_of_forall_coe_le _ fun C ↦ ?_
  set t : ℝ := max 0 (Real.exp (C - (1 - delta) * Y.trace))
  have ht_nn : 0 ≤ t := le_max_left _ _
  set G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := (1 - delta) • 1 + t • Matrix.vecMulVec v v
  have hG_add : G + delta • 1 = 1 + t • Matrix.vecMulVec v v := by
    ext i j; by_cases hij : i = j
    · simp [G, hij]; ring
    · simp [G, hij]
  have hG_pd : (G + delta • 1).PosDef := by
    rw [hG_add]
    have hpsd : (t • Matrix.vecMulVec v v).PosSemidef := by
      have hvv : (Matrix.vecMulVec v v).PosSemidef := by
        simpa using Matrix.posSemidef_vecMulVec_self_star v
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨isHermitian_of_isSymm (by ext i j; simp [Matrix.vecMulVec, mul_comm]), fun y ↦ ?_⟩
      simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
        mul_nonneg ht_nn (hvv.dotProduct_mulVec_nonneg y)
    have h1 : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) = (1 : ℝ) • 1 := (one_smul ℝ _).symm
    rw [add_comm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ), h1]
    exact posDef_add_smul_one_of_posSemidef hpsd zero_lt_one
  refine ⟨G, ?_⟩
  rw [f0Barrier_of_posDef hG_pd, ← EReal.coe_sub, EReal.coe_le_coe_iff, sub_neg_eq_add, hG_add,
    det_one_add_vecMulVec t hv]
  have hinner_G : ⟪Y, G⟫_ℝ = (1 - delta) * Y.trace + t * (v ⬝ᵥ Y *ᵥ v) := by
    rw [frobenius_inner_eq_trace_transpose_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_transpose, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, smul_eq_mul,
      smul_eq_mul, dotProduct_comm (Yᵀ *ᵥ v) v, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, dotProduct_comm (Y *ᵥ v) v]
  have hlog_ge : C - (1 - delta) * Y.trace ≤ Real.log (1 + t) := by
    have hexp_le : Real.exp (C - (1 - delta) * Y.trace) ≤ 1 + t :=
      (le_max_right 0 _).trans (le_add_of_nonneg_left zero_le_one)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le
  have htv_nn : 0 ≤ t * (v ⬝ᵥ Y *ᵥ v) := mul_nonneg ht_nn hvYv
  linarith

end FenchelConjugate

/-! ### Section 2: Appendix A Optimality and Repaired Duality -/

section AppendixA

variable {r : ℕ}

/-- Primal feasibility predicate for the MaxVol NMF asymptotic Gram problem:
$G \in \mathbb{S}^r$, $G + \delta I \succ 0$, $\sum_{i,j} G_{ij} \le a$, and $G \ge 0$. -/
def AppAFeasible (a delta : ℝ) (G : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  G.IsSymm ∧ (G + delta • 1).PosDef ∧ (∑ i, ∑ j, G i j ≤ a) ∧ G.IsEntrywiseNonneg

/-- Definitional expansion of `AppAFeasible`. -/
theorem appAFeasible_def (a delta : ℝ) (G : Matrix (Fin r) (Fin r) ℝ) :
    AppAFeasible a delta G =
      (G.IsSymm ∧ (G + delta • 1).PosDef ∧ (∑ i, ∑ j, G i j ≤ a) ∧ G.IsEntrywiseNonneg) := rfl

@[simp, grind =]
theorem appAFeasible_iff (a delta : ℝ) (G : Matrix (Fin r) (Fin r) ℝ) :
    AppAFeasible a delta G ↔
      G.IsSymm ∧ (G + delta • 1).PosDef ∧ (∑ i, ∑ j, G i j ≤ a) ∧ G.IsEntrywiseNonneg :=
  Iff.rfl

/-- Primal optimality for the MaxVol NMF asymptotic Gram problem: for $r > 0$, $a > 0$,
$\delta > 0$, $G^* = \frac{a}{r} I$ is feasible and is the strict global unique minimizer of
$G \mapsto -\log\det(G + \delta I)$ on `{G | AppAFeasible a delta G}` with minimum
$-r \log(a / r + \delta)$. -/
theorem appA_unique_minimizer (hr : 0 < r) {a delta : ℝ} (ha : 0 < a) (hdelta : 0 < delta) :
    let G_star : Matrix (Fin r) (Fin r) ℝ := (a / r : ℝ) • 1
    AppAFeasible a delta G_star ∧
      -Real.log (G_star + delta • 1).det = -r * Real.log (a / r + delta) ∧
      (∀ G : Matrix (Fin r) (Fin r) ℝ, AppAFeasible a delta G →
        -r * Real.log (a / r + delta) ≤ -Real.log (G + delta • 1).det ∧
          (-Real.log (G + delta • 1).det = -r * Real.log (a / r + delta) ↔ G = G_star)) := by
  intro G_star
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  set c : ℝ := a / r + delta
  have hc_pos : 0 < c := by positivity
  have hGstar_add : G_star + delta • 1 = c • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    ext i j; by_cases hij : i = j
    · simp [G_star, c, hij]
    · simp [G_star, c, hij]
  have hA : (G_star + delta • 1).PosDef := by rw [hGstar_add]; exact posDef_smul_one hc_pos
  have hfeas : AppAFeasible a delta G_star := by
    refine ⟨?_, hA, ?_, ?_⟩
    · ext i j; simp [G_star, Matrix.one_apply, eq_comm]
    · have hrow : ∀ i : Fin r, (∑ j : Fin r, G_star i j) = a / r := fun i ↦ by
        simp [G_star, Matrix.one_apply]
      have hsum : (∑ i : Fin r, ∑ j : Fin r, G_star i j) = a := by
        simp_rw [hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        exact mul_div_cancel₀ a hr_ne
      exact hsum.le
    · intro i j; by_cases hij : i = j
      · subst hij; simp only [G_star, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
        positivity
      · simp [G_star, hij]
  have hval : -Real.log (G_star + delta • 1).det = -r * Real.log (a / r + delta) := by
    rw [hGstar_add, log_det_smul_one]; ring
  refine ⟨hfeas, hval, fun G ⟨_, hB, hsum_le, hnonneg⟩ ↦ ?_⟩
  have hGstar_tr : G_star.trace = a := by
    simp only [G_star, Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ a hr_ne
  have hG_tr : G.trace ≤ a :=
    (Finset.sum_le_sum fun i _ ↦
      Finset.single_le_sum (fun j _ ↦ hnonneg i j) (Finset.mem_univ i)).trans hsum_le
  exact negLogDet_minimizer_of_trace_sub_nonpos hc_pos hGstar_add hB
    (by rw [Matrix.trace_sub, hGstar_tr]; linarith)

/-- Stated dual objective with $+\delta \mathrm{tr}(\lambda J - \nu)$. -/
def appADualPaper (a delta lam : ℝ) (nu : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  Real.log (lam • Matrix.of (fun (_ _ : Fin r) ↦ (1 : ℝ)) - nu).det + r +
    delta * (lam • Matrix.of (fun _ _ ↦ (1 : ℝ)) - nu).trace - lam * a

/-- Definitional expansion of `appADualPaper`. -/
theorem appADualPaper_def (a delta lam : ℝ) (nu : Matrix (Fin r) (Fin r) ℝ) :
    appADualPaper a delta lam nu =
      Real.log (lam • Matrix.of (fun (_ _ : Fin r) ↦ (1 : ℝ)) - nu).det + r +
        delta * (lam • Matrix.of (fun _ _ ↦ (1 : ℝ)) - nu).trace - lam * a := rfl

/-- True Lagrangian dual objective with the corrected $-\delta \mathrm{tr}$ sign. -/
def appADualRepaired (a delta lam : ℝ) (nu : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  Real.log (lam • Matrix.of (fun (_ _ : Fin r) ↦ (1 : ℝ)) - nu).det + r -
    delta * (lam • Matrix.of (fun _ _ ↦ (1 : ℝ)) - nu).trace - lam * a

/-- Definitional expansion of `appADualRepaired`. -/
theorem appADualRepaired_def (a delta lam : ℝ) (nu : Matrix (Fin r) (Fin r) ℝ) :
    appADualRepaired a delta lam nu =
      Real.log (lam • Matrix.of (fun (_ _ : Fin r) ↦ (1 : ℝ)) - nu).det + r -
        delta * (lam • Matrix.of (fun _ _ ↦ (1 : ℝ)) - nu).trace - lam * a := rfl

/-- Concrete $r = a = \delta = 1$ counterexamples to the stated dual formula and multipliers:
1. At $G = 0$ (feasible with primal objective $0$), `appADualPaper 1 1 10 0 = Real.log 10 + 1 > 0`,
   violating weak duality.
2. At the stated multipliers $(\lambda^*, \nu^*) = (3/2, 1)$, the true Lagrangian dual evaluates
   to `appADualRepaired 1 1 (3/2) 1 = -Real.log 2 - 1 ≠ -Real.log 2`. -/
theorem errata_appA_dual_sign_discrepancy :
    (AppAFeasible (1 : ℝ) 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      -Real.log ((0 : Matrix (Fin 1) (Fin 1) ℝ) + (1 : ℝ) • 1).det = 0 ∧
      appADualPaper (1 : ℝ) 1 (10 : ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) = Real.log 10 + 1 ∧
      0 < appADualPaper (1 : ℝ) 1 (10 : ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
    (appADualRepaired (1 : ℝ) 1 (3 / 2 : ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      -Real.log 2 - 1 ∧
      appADualRepaired (1 : ℝ) 1 (3 / 2 : ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) ≠ -Real.log 2) := by
  have hJ1 : Matrix.of (fun (_ _ : Fin 1) ↦ (1 : ℝ)) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; rfl
  have hhalf : (3 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - 1 =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; norm_num
  have h10 : appADualPaper (1 : ℝ) 1 (10 : ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) =
      Real.log 10 + 1 := by
    rw [appADualPaper_def, hJ1, sub_zero, det_smul_one, pow_one, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    norm_num
  have hrep : appADualRepaired (1 : ℝ) 1 (3 / 2 : ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      -Real.log 2 - 1 := by
    rw [appADualRepaired_def, hJ1, hhalf, det_smul_one, pow_one, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul, one_div, Real.log_inv]
    norm_num; ring
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  exact ⟨⟨⟨Matrix.isSymm_zero, by simpa using Matrix.PosDef.one, by simp,
    Matrix.isEntrywiseNonneg_zero⟩, by simp, h10, by linarith⟩, ⟨hrep, by linarith⟩⟩

/-- Weak and strong duality for the repaired dual `appADualRepaired`:
- Weak duality holds globally for all $\lambda \ge 0$, $\nu \ge 0$ with $\lambda J - \nu \succ 0$
  and all `AppAFeasible a delta G`.
- Strong duality (zero duality gap $-r \log(a / r + \delta)$) is attained at the dual-feasible
  multipliers $\lambda^* = (a / r + \delta)^{-1}$ and $\nu^* = (a / r + \delta)^{-1}(J - I)$. -/
theorem appA_repaired_weak_and_strong_duality (hr : 0 < r) {a delta : ℝ}
    (ha : 0 < a) (hdelta : 0 < delta) :
    (∀ (lam : ℝ) (nu : Matrix (Fin r) (Fin r) ℝ),
      0 ≤ lam → nu.IsEntrywiseNonneg →
      (lam • Matrix.of (fun (_ _ : Fin r) ↦ (1 : ℝ)) - nu).PosDef →
      ∀ G : Matrix (Fin r) (Fin r) ℝ, AppAFeasible a delta G →
        appADualRepaired a delta lam nu ≤ -Real.log (G + delta • 1).det) ∧
    (let J : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
     let lam_star : ℝ := (a / r + delta)⁻¹
     let nu_star : Matrix (Fin r) (Fin r) ℝ := (a / r + delta)⁻¹ • (J - 1)
     0 ≤ lam_star ∧ nu_star.IsEntrywiseNonneg ∧ (lam_star • J - nu_star).PosDef ∧
       appADualRepaired a delta lam_star nu_star = -r * Real.log (a / r + delta)) := by
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  constructor
  · intro lam nu hlam hnu hpd G ⟨_, hGpd, hsum, hGnn⟩
    set J : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    set Y : Matrix (Fin r) (Fin r) ℝ := -(lam • J - nu)
    have hYpd : (-Y).PosDef := by simpa [Y] using hpd
    have hfy := (f0Conjugate_eq_of_neg_posDef delta hYpd).1 G hGpd
    have hinner_ge : -lam * a ≤ ⟪Y, G⟫_ℝ := by
      have h1 : ⟪Y, G⟫_ℝ = -lam * (∑ i : Fin r, ∑ j : Fin r, G i j) +
          ∑ i : Fin r, ∑ j : Fin r, nu i j * G i j := by
        simp only [Y, Matrix.frobenius_real_inner_eq_sum_mul, Matrix.neg_apply, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul]
        have hsum1 : (∑ x : Fin r, ∑ x_1 : Fin r, -(lam * J x x_1 - nu x x_1) * G x x_1) =
            -lam * (∑ x : Fin r, ∑ x_1 : Fin r, J x x_1 * G x x_1) +
              ∑ x : Fin r, ∑ x_1 : Fin r, nu x x_1 * G x x_1 := by
          calc (∑ x : Fin r, ∑ x_1 : Fin r, -(lam * J x x_1 - nu x x_1) * G x x_1)
              = ∑ x : Fin r, ∑ x_1 : Fin r, (nu x x_1 * G x x_1 - lam * (J x x_1 * G x x_1)) :=
                  Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x_1 _ ↦ by ring
            _ = (∑ x : Fin r, ∑ x_1 : Fin r, nu x x_1 * G x x_1) -
                  lam * (∑ x : Fin r, ∑ x_1 : Fin r, J x x_1 * G x x_1) := by
                  simp only [Finset.sum_sub_distrib, Finset.mul_sum]
            _ = -lam * (∑ x : Fin r, ∑ x_1 : Fin r, J x x_1 * G x x_1) +
                  ∑ x : Fin r, ∑ x_1 : Fin r, nu x x_1 * G x x_1 := by ring
        have hJsum : (∑ i : Fin r, ∑ j : Fin r, J i j * G i j) =
            ∑ i : Fin r, ∑ j : Fin r, G i j :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [J]
        rw [hsum1, hJsum]
      have h2 : -lam * a ≤ -lam * (∑ i : Fin r, ∑ j : Fin r, G i j) := by nlinarith
      have h3 : 0 ≤ ∑ i : Fin r, ∑ j : Fin r, nu i j * G i j :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hnu i j) (hGnn i j)
      linarith
    have hconj_eq : f0ConjugateVal delta Y =
        -Real.log (lam • J - nu).det - r + delta * (lam • J - nu).trace := by
      rw [f0ConjugateVal_def]
      have hnegY : -Y = lam • J - nu := neg_neg _
      rw [hnegY, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
        Real.log_inv (lam • J - nu).det, Matrix.trace_neg]
      ring
    rw [appADualRepaired_def]
    change Real.log (lam • J - nu).det + r - delta * (lam • J - nu).trace - lam * a ≤
      -Real.log (G + delta • 1).det
    linarith [hfy.1]
  · intro J lam_star nu_star
    set c : ℝ := a / r + delta
    have hc_pos : 0 < c := by positivity
    have hdiff : lam_star • J - nu_star = c⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [lam_star, nu_star, J, c, hij]
    refine ⟨inv_nonneg.mpr hc_pos.le, fun i j ↦ ?_, ?_, ?_⟩
    · by_cases hij : i = j
      · subst hij; simp [nu_star, J]
      · simp only [nu_star, J, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
          Matrix.one_apply_ne hij, sub_zero, smul_eq_mul, mul_one]
        positivity
    · rw [hdiff]; exact posDef_smul_one (inv_pos.mpr hc_pos)
    · rw [appADualRepaired_def]
      change Real.log (lam_star • J - nu_star).det + r -
        delta * (lam_star • J - nu_star).trace - lam_star * a = -r * Real.log c
      rw [hdiff, log_det_smul_one, Real.log_inv, Matrix.trace_smul, Matrix.trace_one,
        Fintype.card_fin, smul_eq_mul]
      have halg : (r : ℝ) - delta * ((r : ℝ) * c⁻¹) - lam_star * a = 0 := by
        have h1 : lam_star * a = a * c⁻¹ := by ring
        have h2 : (r : ℝ) - delta * ((r : ℝ) * c⁻¹) - a * c⁻¹ =
            (r : ℝ) * (1 - (a / r + delta) * c⁻¹) := by field_simp [hr_ne]; ring
        rw [h1, h2, show a / r + delta = c from rfl, mul_inv_cancel₀ hc_pos.ne', sub_self, mul_zero]
      linarith

end AppendixA

/-! ### Section 3: Appendix B Asymptotics, Volume Criterion Range, and Repaired Minimization -/

section AppendixB

variable {r : ℕ}

/-- Primal feasibility predicate for the Normalized MaxVol NMF asymptotic Gram problem:
$G \in \mathbb{S}^r$, $G + \delta I \succ 0$, $\mathrm{diag}(G) = e$, and $0 \le G_{ij} \le 1$. -/
def AppBFeasible (delta : ℝ) (G : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  G.IsSymm ∧ (G + delta • 1).PosDef ∧ (∀ i, G i i = 1) ∧ (∀ i j, 0 ≤ G i j ∧ G i j ≤ 1)

/-- Definitional expansion of `AppBFeasible`. -/
theorem appBFeasible_def (delta : ℝ) (G : Matrix (Fin r) (Fin r) ℝ) :
    AppBFeasible delta G =
      (G.IsSymm ∧ (G + delta • 1).PosDef ∧ (∀ i, G i i = 1) ∧ (∀ i j, 0 ≤ G i j ∧ G i j ≤ 1)) :=
  rfl

@[simp, grind =]
theorem appBFeasible_iff (delta : ℝ) (G : Matrix (Fin r) (Fin r) ℝ) :
    AppBFeasible delta G ↔
      G.IsSymm ∧ (G + delta • 1).PosDef ∧ (∀ i, G i i = 1) ∧ (∀ i j, 0 ≤ G i j ∧ G i j ≤ 1) :=
  Iff.rfl

/-- Primal optimality for Normalized MaxVol NMF asymptotic maximization: for $\delta > 0$,
$G^* = I$ is feasible and is the strict global unique minimizer of
$G \mapsto -\log\det(G + \delta I)$ on `{G | AppBFeasible delta G}` with optimal value
$-r \log(1 + \delta)$. -/
theorem appB_max_unique_minimizer_negLogDet {delta : ℝ} (hdelta : 0 < delta) :
    AppBFeasible delta (1 : Matrix (Fin r) (Fin r) ℝ) ∧
      -Real.log ((1 : Matrix (Fin r) (Fin r) ℝ) + delta • 1).det =
        -r * Real.log (1 + delta) ∧
      (∀ G : Matrix (Fin r) (Fin r) ℝ, AppBFeasible delta G →
        -r * Real.log (1 + delta) ≤ -Real.log (G + delta • 1).det ∧
          (-Real.log (G + delta • 1).det = -r * Real.log (1 + delta) ↔ G = 1)) := by
  set c : ℝ := 1 + delta
  have hc_pos : 0 < c := by positivity
  have h1_add : (1 : Matrix (Fin r) (Fin r) ℝ) + delta • 1 =
      c • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [c, hij]
  have hA : ((1 : Matrix (Fin r) (Fin r) ℝ) + delta • 1).PosDef := by
    rw [h1_add]; exact posDef_smul_one hc_pos
  have hfeas : AppBFeasible delta (1 : Matrix (Fin r) (Fin r) ℝ) := by
    refine ⟨Matrix.isSymm_one, hA, fun i ↦ Matrix.one_apply_eq i, fun i j ↦ ?_⟩
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hval : -Real.log ((1 : Matrix (Fin r) (Fin r) ℝ) + delta • 1).det =
      -r * Real.log (1 + delta) := by
    rw [h1_add, log_det_smul_one]; ring
  refine ⟨hfeas, hval, fun G ⟨_, hB, hdiag, _⟩ ↦ ?_⟩
  have htr0 : (G - 1 : Matrix (Fin r) (Fin r) ℝ).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
    simp [Matrix.trace, hdiag]
  exact negLogDet_minimizer_of_trace_sub_nonpos hc_pos h1_add hB htr0.le

/-- Dual objective for Normalized MaxVol NMF maximization, with
$-\delta \mathrm{tr}(\mathrm{Diag}(\nu) + \gamma - \lambda)$. -/
def appBMaxDual (delta : ℝ) (lam gamma : Matrix (Fin r) (Fin r) ℝ) (nu : Fin r → ℝ) : ℝ :=
  Real.log (Matrix.diagonal nu + gamma - lam).det -
    ⟪Matrix.of fun (_ _ : Fin r) ↦ (1 : ℝ), gamma⟫_ℝ - (∑ i, nu i) + r -
    delta * (Matrix.diagonal nu + gamma - lam).trace

/-- Definitional expansion of `appBMaxDual`. -/
theorem appBMaxDual_def (delta : ℝ) (lam gamma : Matrix (Fin r) (Fin r) ℝ) (nu : Fin r → ℝ) :
    appBMaxDual delta lam gamma nu =
      Real.log (Matrix.diagonal nu + gamma - lam).det -
        ⟪Matrix.of fun (_ _ : Fin r) ↦ (1 : ℝ), gamma⟫_ℝ - (∑ i, nu i) + r -
        delta * (Matrix.diagonal nu + gamma - lam).trace := rfl

/-- Global weak duality and zero duality gap for `appBMaxDual`. -/
theorem appB_max_weak_and_strong_duality {delta : ℝ} (hdelta : 0 < delta) :
    (∀ (lam gamma : Matrix (Fin r) (Fin r) ℝ) (nu : Fin r → ℝ),
      lam.IsEntrywiseNonneg → gamma.IsEntrywiseNonneg →
      (Matrix.diagonal nu + gamma - lam).PosDef →
      ∀ G : Matrix (Fin r) (Fin r) ℝ, AppBFeasible delta G →
        appBMaxDual delta lam gamma nu ≤ -Real.log (G + delta • 1).det) ∧
    (let nu_star : Fin r → ℝ := fun _ ↦ (1 + delta)⁻¹
     (0 : Matrix (Fin r) (Fin r) ℝ).IsEntrywiseNonneg ∧
       (Matrix.diagonal nu_star + 0 - 0).PosDef ∧
       appBMaxDual delta 0 0 nu_star = -r * Real.log (1 + delta)) := by
  constructor
  · intro lam gamma nu hlam hgamma hpd G ⟨_, hGpd, hdiag, hbounds⟩
    set J : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    set S : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal nu + gamma - lam
    set Y : Matrix (Fin r) (Fin r) ℝ := -S
    have hYpd : (-Y).PosDef := by simpa [Y] using hpd
    have hfy := (f0Conjugate_eq_of_neg_posDef delta hYpd).1 G hGpd
    have hinner_ge : -(∑ i, nu i) - ⟪J, gamma⟫_ℝ ≤ ⟪Y, G⟫_ℝ := by
      have hSG : ⟪S, G⟫_ℝ = (∑ i, nu i * G i i) + ⟪gamma, G⟫_ℝ - ⟪lam, G⟫_ℝ := by
        rw [frobenius_inner_eq_trace_transpose_mul]
        simp only [S, Matrix.transpose_sub, Matrix.transpose_add, Matrix.diagonal_transpose,
          Matrix.sub_mul, Matrix.add_mul, Matrix.trace_sub, Matrix.trace_add,
          ← frobenius_inner_eq_trace_transpose_mul]
        congr 2
        simp [Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply]
      have hdiag_sum : (∑ i, nu i * G i i) = ∑ i, nu i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hdiag i, mul_one]
      have hgamma_le : ⟪gamma, G⟫_ℝ ≤ ⟪J, gamma⟫_ℝ := by
        simp only [Matrix.frobenius_real_inner_eq_sum_mul, J, Matrix.of_apply, one_mul]
        exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_of_le_one_right (hgamma i j) (hbounds i j).2
      have hlam_nn : 0 ≤ ⟪lam, G⟫_ℝ := by
        simp only [Matrix.frobenius_real_inner_eq_sum_mul]
        exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (hlam i j) (hbounds i j).1
      have hYG : ⟪Y, G⟫_ℝ = -⟪S, G⟫_ℝ := inner_neg_left S G
      linarith
    have hconj_eq : f0ConjugateVal delta Y = -Real.log S.det - r + delta * S.trace := by
      rw [f0ConjugateVal_def]
      have hnegY : -Y = S := neg_neg _
      rw [hnegY, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv S.det,
        Matrix.trace_neg]
      ring
    rw [appBMaxDual_def]
    change Real.log S.det - ⟪J, gamma⟫_ℝ - (∑ i, nu i) + r - delta * S.trace ≤
      -Real.log (G + delta • 1).det
    linarith [hfy.1]
  · intro nu_star
    set c : ℝ := 1 + delta
    have hc_pos : 0 < c := by positivity
    have hS : Matrix.diagonal nu_star + (0 : Matrix (Fin r) (Fin r) ℝ) - 0 =
        c⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [nu_star, c, hij]
    refine ⟨Matrix.isEntrywiseNonneg_zero, ?_, ?_⟩
    · rw [hS]; exact posDef_smul_one (inv_pos.mpr hc_pos)
    · rw [appBMaxDual_def, hS, log_det_smul_one, Real.log_inv, Matrix.trace_smul,
        Matrix.trace_one, Fintype.card_fin, smul_eq_mul, inner_zero_right]
      have hsum_nu : (∑ i : Fin r, nu_star i) = r * c⁻¹ := by simp [nu_star, c]
      rw [hsum_nu]
      have halg : -(r * c⁻¹) + (r : ℝ) - delta * ((r : ℝ) * c⁻¹) = 0 := by
        have h1 : -(r * c⁻¹) + (r : ℝ) - delta * ((r : ℝ) * c⁻¹) =
            (r : ℝ) * (1 - (1 + delta) * c⁻¹) := by ring
        rw [h1, show (1 + delta : ℝ) = c from rfl, mul_inv_cancel₀ hc_pos.ne', sub_self, mul_zero]
      linarith

/-- Stated dual objective for Normalized MaxVol NMF minimization. -/
def appBMinDualPaper (delta : ℝ) (lam gamma : Matrix (Fin r) (Fin r) ℝ)
    (nu : Fin r → ℝ) : ℝ :=
  delta * (lam - gamma - Matrix.diagonal nu).trace -
    Real.log (lam - gamma - Matrix.diagonal nu).det -
    ⟪Matrix.of fun (_ _ : Fin r) ↦ (1 : ℝ), gamma⟫_ℝ - (∑ i, nu i) - r

/-- Definitional expansion of `appBMinDualPaper`. -/
theorem appBMinDualPaper_def (delta : ℝ) (lam gamma : Matrix (Fin r) (Fin r) ℝ)
    (nu : Fin r → ℝ) :
    appBMinDualPaper delta lam gamma nu =
      delta * (lam - gamma - Matrix.diagonal nu).trace -
        Real.log (lam - gamma - Matrix.diagonal nu).det -
        ⟪Matrix.of fun (_ _ : Fin r) ↦ (1 : ℝ), gamma⟫_ℝ - (∑ i, nu i) - r := rfl

/-- Primal Lagrangian for Normalized MaxVol NMF minimization. -/
def appBMinLagrangian (delta : ℝ) (G lam gamma : Matrix (Fin r) (Fin r) ℝ)
    (nu : Fin r → ℝ) : ℝ :=
  Real.log (G + delta • 1).det + (∑ i, nu i * (G i i - 1)) -
    ⟪lam, G⟫_ℝ + ⟪gamma, G - Matrix.of fun (_ _ : Fin r) ↦ (1 : ℝ)⟫_ℝ

/-- Definitional expansion of `appBMinLagrangian`. -/
theorem appBMinLagrangian_def (delta : ℝ) (G lam gamma : Matrix (Fin r) (Fin r) ℝ)
    (nu : Fin r → ℝ) :
    appBMinLagrangian delta G lam gamma nu =
      Real.log (G + delta • 1).det + (∑ i, nu i * (G i i - 1)) -
        ⟪lam, G⟫_ℝ + ⟪gamma, G - Matrix.of fun (_ _ : Fin r) ↦ (1 : ℝ)⟫_ℝ := rfl

/-- Counterexample to Normalized MaxVol NMF minimization without $G \succeq 0$: at $r = 3$,
$\delta = 1/2$, the symmetric matrix `G_cex` with diagonal `1` and `(0,1), (1,2)` entries `1`
satisfies `AppBFeasible (1/2) G_cex`, fails `G_cex.PosSemidef`, and has
$\log\det(G_{\mathrm{cex}} + \frac{1}{2} I) = \log(3/8) < \log(7/8)
= \log\det(J + \frac{1}{2} I)$. -/
theorem errata_appB_min_unconstrained_counterexample :
    let G_cex : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![
        ![1, 1, 0],
        ![1, 1, 1],
        ![0, 1, 1]
      ]
    let J₃ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    AppBFeasible (1 / 2 : ℝ) G_cex ∧ ¬ G_cex.PosSemidef ∧
      Real.log (G_cex + (1 / 2 : ℝ) • 1).det = Real.log (3 / 8) ∧
      Real.log (J₃ + (1 / 2 : ℝ) • 1).det = Real.log (7 / 8) ∧
      Real.log (G_cex + (1 / 2 : ℝ) • 1).det < Real.log (J₃ + (1 / 2 : ℝ) • 1).det := by
  intro G_cex J₃
  have hsymm : G_cex.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hpd : (G_cex + (1 / 2 : ℝ) • 1).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_of_isSymm (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [G_cex]), fun x hx ↦ ?_⟩
    have hquad : star x ⬝ᵥ (G_cex + (1 / 2 : ℝ) • 1) *ᵥ x =
        (3 / 2 : ℝ) * (x 0 + (2 / 3 : ℝ) * x 1) ^ 2 +
          (5 / 6 : ℝ) * (x 1 + (6 / 5 : ℝ) * x 2) ^ 2 + (3 / 10 : ℝ) * x 2 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, G_cex,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, smul_eq_mul]
      norm_num; ring
    rw [hquad]
    by_contra hle; push Not at hle
    have hx2 : x 2 = 0 := by
      nlinarith [sq_nonneg (x 0 + 2 / 3 * x 1), sq_nonneg (x 1 + 6 / 5 * x 2)]
    have hx1 : x 1 = 0 := by
      have h1 : (5 / 6 : ℝ) * (x 1 + (6 / 5 : ℝ) * x 2) ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg (x 0 + 2 / 3 * x 1), sq_nonneg (x 2)]
      nlinarith [sq_nonneg (x 1 + 6 / 5 * x 2)]
    have hx0 : x 0 = 0 := by
      have h0 : (3 / 2 : ℝ) * (x 0 + (2 / 3 : ℝ) * x 1) ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg (x 1 + 6 / 5 * x 2), sq_nonneg (x 2)]
      nlinarith [sq_nonneg (x 0 + 2 / 3 * x 1)]
    exact hx (by ext i; fin_cases i <;> assumption)
  have hfeas : AppBFeasible (1 / 2 : ℝ) G_cex := by
    refine ⟨hsymm, hpd, fun i ↦ by fin_cases i <;> rfl, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> norm_num [G_cex]
  have hnpsd : ¬ G_cex.PosSemidef := by
    intro hpsd
    have h0 := hpsd.dotProduct_mulVec_nonneg (![1, -1, 1] : Fin 3 → ℝ)
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, G_cex,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h0
    norm_num at h0
  have hdet_cex : (G_cex + (1 / 2 : ℝ) • 1).det = 3 / 8 := by
    rw [Matrix.det_fin_three]; simp [G_cex]; norm_num
  have hdet_J : (J₃ + (1 / 2 : ℝ) • 1).det = 7 / 8 := by
    rw [Matrix.det_fin_three]; simp [J₃]; norm_num
  refine ⟨hfeas, hnpsd, by rw [hdet_cex], by rw [hdet_J], ?_⟩
  rw [hdet_cex, hdet_J]; exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Counterexample to the convex Fenchel conjugate and Lagrangian duality for Normalized MaxVol
NMF minimization:
1. For every $r > 0$, $\delta \in \mathbb{R}$, and $Y \in \mathbb{R}^{r \times r}$, the convex
   Fenchel conjugate of $f_1(G) = \log\det(G + \delta I)$ equals $+\infty$ (`⊤`).
2. At $r = 2$, $\delta = 1$, $\lambda^* = 0$, $\gamma^* = \frac{1}{3} J$, $\nu^* = (-1, -1)$,
   and $G = I$, the stated dual expression `appBMinDualPaper` evaluates to $\log 3$, which is
   strictly greater than the Lagrangian value $\log 4 - 2/3$ at $G = I$. -/
theorem errata_appB_min_conjugate_and_duality_counterexample :
    (∀ {r : ℕ}, 0 < r → ∀ (delta : ℝ) (Y : Matrix (Fin r) (Fin r) ℝ),
      (⨆ G : Matrix (Fin r) (Fin r) ℝ, (⟪Y, G⟫_ℝ : EReal) -
        @ite EReal (G + delta • 1).PosDef (Classical.propDecidable _)
          ((Real.log (G + delta • 1).det : ℝ) : EReal) ⊤) = ⊤) ∧
    (let J₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
     let gamma_star : Matrix (Fin 2) (Fin 2) ℝ := (1 / 3 : ℝ) • J₂
     let nu_star : Fin 2 → ℝ := fun _ ↦ -1
     AppBFeasible (1 : ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
       (0 - gamma_star - Matrix.diagonal nu_star).PosDef ∧
       appBMinDualPaper (1 : ℝ) 0 gamma_star nu_star = Real.log 3 ∧
       appBMinLagrangian (1 : ℝ) 1 0 gamma_star nu_star = Real.log 4 - 2 / 3 ∧
       appBMinLagrangian (1 : ℝ) 1 0 gamma_star nu_star <
         appBMinDualPaper (1 : ℝ) 0 gamma_star nu_star) := by
  constructor
  · intro r hr delta Y
    refine iSup_eq_top_of_forall_coe_le _ fun C ↦ ?_
    set M : ℝ := |C| + |delta| * |Y.trace| + |Y.trace| + 1
    have hM_ge : 1 ≤ M := by
      have h1 : 0 ≤ |C| := abs_nonneg C
      have h2 : 0 ≤ |delta| * |Y.trace| := mul_nonneg (abs_nonneg delta) (abs_nonneg Y.trace)
      have h3 : 0 ≤ |Y.trace| := abs_nonneg Y.trace
      linarith
    set eps : ℝ := Real.exp (-M)
    have heps_pos : 0 < eps := Real.exp_pos (-M)
    have heps_le : eps ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    set G : Matrix (Fin r) (Fin r) ℝ := (-delta + eps) • 1
    have hG_add : G + delta • 1 = eps • (1 : Matrix (Fin r) (Fin r) ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [G, hij]
    have hG_pd : (G + delta • 1).PosDef := by rw [hG_add]; exact posDef_smul_one heps_pos
    refine ⟨G, ?_⟩
    have hite : @ite EReal (G + delta • 1).PosDef (Classical.propDecidable _)
        ((Real.log (G + delta • 1).det : ℝ) : EReal) ⊤ =
        ((Real.log (G + delta • 1).det : ℝ) : EReal) :=
      ite_eq_left_of_eq_true _ _ (eq_true hG_pd)
    rw [hite, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hinner : ⟪Y, G⟫_ℝ = (-delta + eps) * Y.trace := by
      rw [frobenius_inner_eq_trace_transpose_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_smul, Matrix.trace_transpose, smul_eq_mul]
    have hlog : Real.log (G + delta • 1).det = -(r : ℝ) * M := by
      rw [hG_add, log_det_smul_one, Real.log_exp]; ring
    have hinner_ge : -(|delta| * |Y.trace| + |Y.trace|) ≤ (-delta + eps) * Y.trace := by
      have habs : |(-delta + eps) * Y.trace| ≤ |delta| * |Y.trace| + |Y.trace| := by
        rw [abs_mul]
        have h1 : |-delta + eps| ≤ |delta| + 1 := by
          calc |-delta + eps| ≤ |-delta| + |eps| := abs_add_le _ _
            _ = |delta| + eps := by rw [abs_neg, abs_of_pos heps_pos]
            _ ≤ |delta| + 1 := by linarith
        exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans_eq (by ring)
      linarith [neg_abs_le ((-delta + eps) * Y.trace)]
    have hr_ge : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
    have hrM : M ≤ (r : ℝ) * M := by nlinarith
    rw [hinner, hlog]; linarith [le_abs_self C]
  · intro J₂ gamma_star nu_star
    have hfeas1 : AppBFeasible (1 : ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      (appB_max_unique_minimizer_negLogDet zero_lt_one).1
    have hM_pd : (0 - gamma_star - Matrix.diagonal nu_star).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨isHermitian_of_isSymm (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [gamma_star, nu_star, J₂]), fun x hx ↦ ?_⟩
      have hq : star x ⬝ᵥ (0 - gamma_star - Matrix.diagonal nu_star) *ᵥ x =
          (1 / 3 : ℝ) * (x 0 - x 1) ^ 2 + (1 / 3 : ℝ) * x 0 ^ 2 + (1 / 3 : ℝ) * x 1 ^ 2 := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, gamma_star,
          nu_star, J₂, Matrix.sub_apply, Matrix.zero_apply, Matrix.smul_apply, Matrix.of_apply,
          Matrix.diagonal_apply, smul_eq_mul]
        norm_num; ring
      rw [hq]
      by_contra hle; push Not at hle
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0)]
      exact hx (by ext i; fin_cases i <;> assumption)
    have hdual_val : appBMinDualPaper (1 : ℝ) 0 gamma_star nu_star = Real.log 3 := by
      rw [appBMinDualPaper_def]
      have hdet : (0 - gamma_star - Matrix.diagonal nu_star).det = 1 / 3 := by
        rw [Matrix.det_fin_two]; simp [gamma_star, nu_star, J₂]; norm_num
      have htr : (0 - gamma_star - Matrix.diagonal nu_star).trace = 4 / 3 := by
        simp [Matrix.trace, gamma_star, nu_star, J₂]; norm_num
      have hinner : ⟪Matrix.of fun (_ _ : Fin 2) ↦ (1 : ℝ), gamma_star⟫_ℝ = 4 / 3 := by
        simp only [Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two, gamma_star, J₂,
          Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        norm_num
      have hsum_nu : (∑ i : Fin 2, nu_star i) = -2 := by simp [nu_star]
      rw [hdet, htr, hinner, hsum_nu, one_div, Real.log_inv]
      ring
    have hlag_val : appBMinLagrangian (1 : ℝ) 1 0 gamma_star nu_star = Real.log 4 - 2 / 3 := by
      rw [appBMinLagrangian_def]
      have hdet : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 : ℝ) • 1).det = 4 := by
        rw [Matrix.det_fin_two]; norm_num
      have hsum : (∑ i : Fin 2, nu_star i * ((1 : Matrix (Fin 2) (Fin 2) ℝ) i i - 1)) = 0 := by
        simp
      have hinner : ⟪gamma_star, (1 : Matrix (Fin 2) (Fin 2) ℝ) -
          Matrix.of fun (_ _ : Fin 2) ↦ (1 : ℝ)⟫_ℝ = -2 / 3 := by
        simp only [Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two, gamma_star, J₂,
          Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        norm_num
      rw [hdet, hsum, inner_zero_left, hinner]; ring
    refine ⟨hfeas1, hM_pd, hdual_val, hlag_val, ?_⟩
    rw [hdual_val, hlag_val]
    have hlog_div : Real.log 4 - Real.log 3 < 2 / 3 := by
      have h1 : Real.log (4 / 3 : ℝ) < (4 / 3 : ℝ) - 1 :=
        Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
      rw [Real.log_div (by norm_num) (by norm_num)] at h1; linarith
    linarith

/-- Sharp repaired Normalized MaxVol NMF minimization theorem with `G.PosSemidef`:
for $r > 0$ and $\delta > 0$, $J = e e^\top$ satisfies `AppBFeasible delta J` and `J.PosSemidef`
with $\log\det(J + \delta I) = \log((r + \delta)\delta^{r-1})$, and for every `G` with
`AppBFeasible delta G` and `G.PosSemidef`:
1. every eigenvalue of `G` lies in `[0, r]`,
2. $\log((r + \delta)\delta^{r-1}) \le \log\det(G + \delta I)$, and
3. equality holds if and only if $G = J$. -/
theorem appB_min_psd_unique_minimizer (hr : 0 < r) {delta : ℝ} (hdelta : 0 < delta) :
    let J : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    AppBFeasible delta J ∧ J.PosSemidef ∧
      Real.log (J + delta • 1).det = Real.log ((r + delta) * delta ^ (r - 1)) ∧
      (∀ (G : Matrix (Fin r) (Fin r) ℝ), AppBFeasible delta G → ∀ (hGpsd : G.PosSemidef),
        (∀ k : Fin r, hGpsd.isHermitian.eigenvalues k ∈ Set.Icc (0 : ℝ) r) ∧
          Real.log ((r + delta) * delta ^ (r - 1)) ≤ Real.log (G + delta • 1).det ∧
          (Real.log (G + delta • 1).det = Real.log ((r + delta) * delta ^ (r - 1)) ↔ G = J)) := by
  intro J
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  have hr_sub_add : (r - 1) + 1 = r := Nat.sub_add_cancel hr
  have hJ_symm : J.IsSymm := allOnesMatrix_isSymm r
  have hJ_psd : J.PosSemidef := allOnesMatrix_posSemidef r
  have hJ_pd : (J + delta • 1).PosDef := posDef_add_smul_one_of_posSemidef hJ_psd hdelta
  have hJ_feas : AppBFeasible delta J :=
    ⟨hJ_symm, hJ_pd, fun _ ↦ rfl, fun _ _ ↦ ⟨zero_le_one, le_refl 1⟩⟩
  have hJ_det : (J + delta • 1).det = (r + delta) * delta ^ (r - 1) := by
    set e : Fin r → ℝ := fun _ ↦ 1
    have hmat : J + delta • (1 : Matrix (Fin r) (Fin r) ℝ) =
        delta • ((1 : Matrix (Fin r) (Fin r) ℝ) + delta⁻¹ • Matrix.vecMulVec e e) := by
      ext i j; by_cases hij : i = j
      · simp [J, e, Matrix.vecMulVec, hij]; field_simp [hdelta.ne']; ring
      · simp [J, e, Matrix.vecMulVec, hij]; field_simp [hdelta.ne']
    have hee : e ⬝ᵥ e = r := by simp [e, dotProduct]
    have hdet2 : ((1 : Matrix (Fin r) (Fin r) ℝ) + delta⁻¹ • Matrix.vecMulVec e e).det =
        1 + delta⁻¹ * r := by
      have hmat2 : (1 : Matrix (Fin r) (Fin r) ℝ) + delta⁻¹ • Matrix.vecMulVec e e =
          1 + Matrix.replicateCol Unit (delta⁻¹ • e) * Matrix.replicateRow Unit e := by
        rw [← Matrix.vecMulVec_eq Unit]; ext i j; simp [Matrix.vecMulVec, mul_assoc]
      rw [hmat2, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, hee,
        smul_eq_mul]
    have hpow : delta ^ r = delta * delta ^ (r - 1) := by rw [← pow_succ', hr_sub_add]
    rw [hmat, Matrix.det_smul, Fintype.card_fin, hdet2, hpow]
    field_simp [hdelta.ne']; ring
  have hJ_log : Real.log (J + delta • 1).det = Real.log ((r + delta) * delta ^ (r - 1)) := by
    rw [hJ_det]
  refine ⟨hJ_feas, hJ_psd, hJ_log, fun G hG hGpsd ↦ ?_⟩
  rcases hG with ⟨hGsymm, _, hdiag, hbounds⟩
  have hGherm : G.IsHermitian := hGpsd.isHermitian
  set mu : Fin r → ℝ := hGherm.eigenvalues
  have hmu_bounds : ∀ k : Fin r, mu k ∈ Set.Icc (0 : ℝ) r := by
    intro k
    refine ⟨hGpsd.eigenvalues_nonneg k, ?_⟩
    set v : Fin r → ℝ := ⇑(hGherm.eigenvectorBasis k)
    have hv_norm : ∑ i : Fin r, v i ^ 2 = 1 := by
      have hn : ‖hGherm.eigenvectorBasis k‖ = 1 := hGherm.eigenvectorBasis.orthonormal.1 k
      have hsq : ‖hGherm.eigenvectorBasis k‖ ^ 2 = 1 := by rw [hn, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [v, Real.norm_eq_abs, sq_abs] using hsq
    have hmu_eq : mu k = ∑ i : Fin r, ∑ j : Fin r, v i * G i j * v j := by
      have heq := hGherm.eigenvalues_eq k
      simp only [RCLike.re_to_real, star_trivial, dotProduct, Matrix.mulVec,
        Finset.mul_sum] at heq
      change hGherm.eigenvalues k = _
      rw [heq]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hle_abs : mu k ≤ (∑ i : Fin r, |v i|) ^ 2 := by
      rw [hmu_eq, sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      calc v i * G i j * v j ≤ |v i * G i j * v j| := le_abs_self _
        _ = |v i| * |G i j| * |v j| := by rw [abs_mul, abs_mul]
        _ ≤ |v i| * 1 * |v j| := by
            gcongr; rw [abs_of_nonneg (hbounds i j).1]; exact (hbounds i j).2
        _ = |v i| * |v j| := by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
      (fun i ↦ |v i|) (fun _ ↦ (1 : ℝ))
    simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      hv_norm, one_mul] at hcs
    exact hle_abs.trans hcs
  have hlog_G : Real.log (G + delta • 1).det = ∑ k : Fin r, Real.log (mu k + delta) :=
    log_det_add_smul_one_eq_sum hGherm fun k ↦ by linarith [hGpsd.eigenvalues_nonneg k]
  have hmu_sum : ∑ k : Fin r, mu k = r := by
    have htr : G.trace = ∑ k : Fin r, mu k := by simpa [mu] using hGherm.trace_eq_sum_eigenvalues
    rw [← htr]; simp [Matrix.trace, hdiag]
  have hlog_target : Real.log ((r + delta) * delta ^ (r - 1)) =
      ∑ k : Fin r, ((mu k / r) * Real.log (r + delta) + (1 - mu k / r) * Real.log delta) := by
    have h1 : Real.log ((r + delta) * delta ^ (r - 1)) =
        Real.log (r + delta) + ((r - 1 : ℕ) : ℝ) * Real.log delta := by
      rw [Real.log_mul (by positivity) (pow_pos hdelta _).ne', Real.log_pow]
    have h2 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      have hcast : ((r - 1 : ℕ) : ℝ) + 1 = r := by exact_mod_cast hr_sub_add
      linarith
    rw [h1, h2]
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.sum_div, hmu_sum,
      div_self hr_ne]
    ring
  have hterm_le : ∀ k : Fin r,
      (mu k / r) * Real.log (r + delta) + (1 - mu k / r) * Real.log delta ≤
        Real.log (mu k + delta) := fun k ↦ by
    have hk0 : 0 ≤ mu k := (hmu_bounds k).1
    have hkr : mu k ≤ r := (hmu_bounds k).2
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2
      (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < r + delta))
      (Set.mem_Ioi.mpr hdelta)
      (div_nonneg hk0 hr_pos.le) (sub_nonneg.mpr ((div_le_one hr_pos).mpr hkr))
      (add_sub_cancel _ _)
    have harg : (mu k / r) • ((r : ℝ) + delta) + (1 - mu k / r) • delta = mu k + delta := by
      simp only [smul_eq_mul]; field_simp [hr_ne]; ring
    rw [harg] at hconc
    simpa [smul_eq_mul] using hconc
  have hmin_le : Real.log ((r + delta) * delta ^ (r - 1)) ≤ Real.log (G + delta • 1).det := by
    rw [hlog_target, hlog_G]; exact Finset.sum_le_sum fun k _ ↦ hterm_le k
  refine ⟨hmu_bounds, hmin_le, ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq, hJ_log]⟩⟩
  rw [hlog_target, hlog_G] at heq
  have hterm_eq : ∀ k ∈ (Finset.univ : Finset (Fin r)),
      (mu k / r) * Real.log (r + delta) + (1 - mu k / r) * Real.log delta =
        Real.log (mu k + delta) :=
    (Finset.sum_eq_sum_iff_of_le fun k _ ↦ hterm_le k).mp heq.symm
  have hmu_ext : ∀ k : Fin r, mu k = 0 ∨ mu k = r := by
    intro k
    have hk0 : 0 ≤ mu k := (hmu_bounds k).1
    have hkr : mu k ≤ r := (hmu_bounds k).2
    rcases eq_or_lt_of_le hk0 with hk_zero | hk_pos
    · exact Or.inl hk_zero.symm
    · rcases eq_or_lt_of_le hkr with hk_r | hk_lt
      · exact Or.inr hk_r
      · exfalso
        have hlt := strictConcaveOn_log_Ioi.2
          (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < r + delta))
          (Set.mem_Ioi.mpr hdelta)
          (by linarith : (r : ℝ) + delta ≠ delta)
          (div_pos hk_pos hr_pos) (sub_pos.mpr ((div_lt_one hr_pos).mpr hk_lt))
          (add_sub_cancel _ _)
        have harg : (mu k / r) • ((r : ℝ) + delta) + (1 - mu k / r) • delta = mu k + delta := by
          simp only [smul_eq_mul]; field_simp [hr_ne]; ring
        have heq_k := hterm_eq k (Finset.mem_univ k)
        rw [harg] at hlt
        simp only [smul_eq_mul] at hlt
        linarith
  have hmu_sq_sum : ∑ k : Fin r, mu k ^ 2 = (r : ℝ) ^ 2 := by
    have hsq_eq : ∀ k : Fin r, mu k ^ 2 = (r : ℝ) * mu k := fun k ↦ by
      rcases hmu_ext k with h0 | h1
      · simp [h0]
      · simp [h1, sq]
    simp_rw [hsq_eq, ← Finset.mul_sum, hmu_sum, sq]
  have hfrob_eq : (∑ i : Fin r, ∑ j : Fin r, G i j ^ 2) = (r : ℝ) ^ 2 := by
    obtain ⟨_, hUU', hspec⟩ := unitary_mul_transpose_self hGherm
    set U : Matrix (Fin r) (Fin r) ℝ := (hGherm.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
    have hGG : G * G = U * Matrix.diagonal (fun k ↦ mu k ^ 2) * Uᵀ := by
      calc G * G
          = (U * Matrix.diagonal mu * Uᵀ) * (U * Matrix.diagonal mu * Uᵀ) := by
            conv_lhs => rw [show G = U * Matrix.diagonal mu * Uᵀ from hspec]
        _ = U * (Matrix.diagonal mu * (Uᵀ * (U * (Matrix.diagonal mu * Uᵀ)))) := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal mu * Matrix.diagonal mu * Uᵀ) := by
            rw [← Matrix.mul_assoc Uᵀ U (Matrix.diagonal mu * Uᵀ), hUU', Matrix.one_mul,
              Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k ↦ mu k ^ 2) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc]
            congr 2; ext i; simp [sq]
    have htr_GG : (G * G).trace = ∑ k : Fin r, mu k ^ 2 := by
      rw [hGG, Matrix.trace_mul_cycle, hUU', Matrix.one_mul, Matrix.trace_diagonal]
    have htr_frob : (G * G).trace = ∑ i : Fin r, ∑ j : Fin r, G i j ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : G j i = G i j := congrFun (congrFun hGsymm.eq i) j
      rw [hij, sq]
    rw [← htr_frob, htr_GG, hmu_sq_sum]
  have hentry_le : ∀ i j : Fin r, G i j ^ 2 ≤ (1 : ℝ) := fun i j ↦ by
    have h0 := (hbounds i j).1; have h1 := (hbounds i j).2; nlinarith
  have hsum_ones : (∑ i : Fin r, ∑ j : Fin r, (1 : ℝ)) = (r : ℝ) ^ 2 := by simp [sq]
  have hentry_sq : ∀ i ∈ (Finset.univ : Finset (Fin r)),
      (∑ j : Fin r, G i j ^ 2) = ∑ _j : Fin r, (1 : ℝ) :=
    (Finset.sum_eq_sum_iff_of_le fun i _ ↦
      Finset.sum_le_sum fun j _ ↦ hentry_le i j).mp (by linarith)
  ext i j
  have hentry_ij : G i j ^ 2 = 1 :=
    (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hentry_le i j).mp
      (hentry_sq i (Finset.mem_univ i)) j (Finset.mem_univ j)
  have h0 := (hbounds i j).1; have h1 := (hbounds i j).2
  change G i j = 1; nlinarith

/-- Volume criterion range theorem: for $r > 0$, $\delta > 0$, and any entrywise nonnegative
$H \in \mathbb{R}^{r \times n}$ with nonzero rows,
$\log((r + \delta)\delta^{r-1}) \le \log\det(\widetilde{H}\widetilde{H}^\top + \delta I) \le
r \log(1 + \delta)$, with lower equality iff $\widetilde{H}\widetilde{H}^\top = J$ and upper
equality iff $\widetilde{H}\widetilde{H}^\top = I$. -/
theorem normMaxVol_volume_range {r n : ℕ} (hr : 0 < r) {delta : ℝ} (hdelta : 0 < delta)
    {H : Matrix (Fin r) (Fin n) ℝ} (hnonneg : H.IsEntrywiseNonneg)
    (hH : ∀ i, rowNorm H i ≠ 0) :
    let G := rowNormalize H * (rowNormalize H)ᵀ
    let J : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    Real.log ((r + delta) * delta ^ (r - 1)) ≤ Real.log (G + delta • 1).det ∧
      Real.log (G + delta • 1).det ≤ r * Real.log (1 + delta) ∧
      (Real.log (G + delta • 1).det = Real.log ((r + delta) * delta ^ (r - 1)) ↔ G = J) ∧
      (Real.log (G + delta • 1).det = r * Real.log (1 + delta) ↔ G = 1) := by
  intro G J
  have hG_symm : G.IsSymm := by ext i j; simp [G, Matrix.mul_apply, mul_comm]
  have hG_psd : G.PosSemidef := rowNormalize_gram_posSemidef H
  have hG_pd : (G + delta • 1).PosDef := posDef_add_smul_one_of_posSemidef hG_psd hdelta
  have hG_feas : AppBFeasible delta G :=
    ⟨hG_symm, hG_pd, rowNormalize_gram_diag hH, rowNormalize_gram_entry_bounds hnonneg hH⟩
  have hmin := (appB_min_psd_unique_minimizer hr hdelta).2.2.2 G hG_feas hG_psd
  have hmax := (appB_max_unique_minimizer_negLogDet hdelta).2.2 G hG_feas
  refine ⟨hmin.2.1, by linarith [hmax.1], hmin.2.2, ?_⟩
  have hiff : Real.log (G + delta • 1).det = r * Real.log (1 + delta) ↔
      -Real.log (G + delta • 1).det = -r * Real.log (1 + delta) := by
    constructor <;> intro h <;> linarith
  exact hiff.trans hmax.2

/-- Lower-endpoint attainment for `normMaxVol_volume_range`: for $r > 0$, $n > 0$, and $\delta > 0$,
the all-ones matrix $H = e e^\top \in \mathbb{R}^{r \times n}$ is entrywise nonnegative with
nonzero rows and satisfies $\widetilde{H}\widetilde{H}^\top = J$ and
$\log\det(\widetilde{H}\widetilde{H}^\top + \delta I) = \log((r + \delta)\delta^{r-1})$. -/
theorem exists_rowNormalize_gram_eq_allOnes {r n : ℕ} (hr : 0 < r) (hn : 0 < n)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∃ H : Matrix (Fin r) (Fin n) ℝ,
      H.IsEntrywiseNonneg ∧ (∀ i, rowNorm H i ≠ 0) ∧
        rowNormalize H * (rowNormalize H)ᵀ = Matrix.of (fun _ _ ↦ (1 : ℝ)) ∧
        Real.log (rowNormalize H * (rowNormalize H)ᵀ + delta • 1).det =
          Real.log ((r + delta) * delta ^ (r - 1)) := by
  let H : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrn : ∀ i : Fin r, rowNorm H i = Real.sqrt n := fun i ↦ by
    simp [rowNorm_def, H]
  have hH : ∀ i : Fin r, rowNorm H i ≠ 0 := fun i ↦ by
    rw [hrn i]; exact Real.sqrt_ne_zero'.mpr hn_pos
  have hG : rowNormalize H * (rowNormalize H)ᵀ = Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, rowNormalize_apply, hrn, H,
      Matrix.of_apply, ← sq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le, mul_one_div_cancel hn_pos.ne']
  have hrange := normMaxVol_volume_range hr hdelta (fun _ _ ↦ zero_le_one) hH
  exact ⟨H, fun _ _ ↦ zero_le_one, hH, hG, hrange.2.2.1.mpr hG⟩

/-- Upper-endpoint attainment for `normMaxVol_volume_range`: for $0 < r \le n$ and $\delta > 0$,
the truncated identity matrix $H \in \mathbb{R}^{r \times n}$ ($H_{i,i} = 1$ and $H_{i,j} = 0$ for
$i \ne j$) is entrywise nonnegative with nonzero rows and satisfies
$\widetilde{H}\widetilde{H}^\top = I$ and
$\log\det(\widetilde{H}\widetilde{H}^\top + \delta I) = r \log(1 + \delta)$. -/
theorem exists_rowNormalize_gram_eq_one {r n : ℕ} (hr : 0 < r) (hrn : r ≤ n)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∃ H : Matrix (Fin r) (Fin n) ℝ,
      H.IsEntrywiseNonneg ∧ (∀ i, rowNorm H i ≠ 0) ∧
        rowNormalize H * (rowNormalize H)ᵀ = 1 ∧
        Real.log (rowNormalize H * (rowNormalize H)ᵀ + delta • 1).det =
          r * Real.log (1 + delta) := by
  let H : Matrix (Fin r) (Fin n) ℝ :=
    Matrix.of fun (i : Fin r) (j : Fin n) ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
  have hnonneg : H.IsEntrywiseNonneg := fun i j ↦ by
    dsimp [H]; split_ifs <;> norm_num
  have hnorm1 : ∀ i : Fin r, rowNorm H i = 1 := fun i ↦ by
    let k₀ : Fin n := ⟨i.1, lt_of_lt_of_le i.2 hrn⟩
    have hsum : ∑ j : Fin n, H i j ^ 2 = 1 := by
      rw [Finset.sum_eq_single k₀]
      · simp [H, k₀]
      · intro j _ hne
        have hne_val : (i : ℕ) ≠ (j : ℕ) := fun heq ↦ hne (Fin.ext heq.symm)
        simp [H, hne_val]
      · intro hk₀; exact absurd (Finset.mem_univ k₀) hk₀
    rw [rowNorm_def, hsum, Real.sqrt_one]
  have hH : ∀ i : Fin r, rowNorm H i ≠ 0 := fun i ↦ by rw [hnorm1 i]; exact one_ne_zero
  have hG : rowNormalize H * (rowNormalize H)ᵀ = 1 := by
    ext i₁ i₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, rowNormalize_apply, hnorm1, div_one,
      Matrix.one_apply]
    by_cases h12 : i₁ = i₂
    · subst h12
      simp only [↓reduceIte]
      let k₀ : Fin n := ⟨i₁.1, lt_of_lt_of_le i₁.2 hrn⟩
      rw [Finset.sum_eq_single k₀]
      · simp [H, k₀]
      · intro j _ hne
        have hne_val : (i₁ : ℕ) ≠ (j : ℕ) := fun heq ↦ hne (Fin.ext heq.symm)
        simp [H, hne_val]
      · intro hk₀; exact absurd (Finset.mem_univ k₀) hk₀
    · simp only [h12, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      dsimp [H]
      split_ifs with h1 h2
      · exact absurd (Fin.ext (h1.trans h2.symm)) h12
      all_goals simp
  have hrange := normMaxVol_volume_range hr hdelta hnonneg hH
  exact ⟨H, hnonneg, hH, hG, hrange.2.2.2.mpr hG⟩

/-- Volume range width algebraic identity:
$r \log(1 + \delta) - \log((r + \delta)\delta^{r-1}) =
r \log(1 + \delta) - \log(1 + r \delta^{-1}) - r \log \delta$. -/
theorem normMaxVol_volume_range_width_eq {r : ℕ} (hr : 0 < r) {delta : ℝ} (hdelta : 0 < delta) :
    r * Real.log (1 + delta) - Real.log ((r + delta) * delta ^ (r - 1)) =
      r * Real.log (1 + delta) - Real.log (1 + r * delta⁻¹) - r * Real.log delta := by
  have hr_sub_add : (r - 1) + 1 = r := Nat.sub_add_cancel hr
  have hprod : (r + delta) * delta ^ (r - 1) = (1 + r * delta⁻¹) * delta ^ r := by
    have hpow : delta ^ r = delta * delta ^ (r - 1) := by rw [← pow_succ', hr_sub_add]
    rw [hpow]; field_simp [hdelta.ne']; ring
  have h1 : 0 < 1 + (r : ℝ) * delta⁻¹ := by positivity
  rw [hprod, Real.log_mul h1.ne' (pow_pos hdelta r).ne', Real.log_pow]
  ring

end AppendixB

end Papers.arxiv_2602_04795
