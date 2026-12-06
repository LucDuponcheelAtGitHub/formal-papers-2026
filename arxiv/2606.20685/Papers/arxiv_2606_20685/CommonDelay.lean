/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Cattani, "A Delayed Generalized
   Lotka--Volterra Model for Threshold Instability and Structural Recognition",
   arXiv:2606.20685, https://arxiv.org/abs/2606.20685. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20685.Linearization
public import Papers.arxiv_2606_20685.StabilityPrinciple
public import Papers.arxiv_2606_20685.LambertWStrip
public import PaperLib.Analysis.SpecialFunctions.LambertWBranches

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Common-Delay Spectral Factorization and Lambert $W$ Criterion

Formalization of the common-delay linearized equation (`\eqref{eq:common-delay-linearized}`),
transcendental characteristic factorization (`\eqref{eq:common-delay-characteristic}`), scalar
eigenvalue reduction (`\eqref{eq:scalar-characteristic-rho}`), Lambert $W$ branch representation
(`\eqref{eq:lambda-lambert}`), infinitude of complex roots, real-branch formulas, and the spectral
common-delay criterion for Carlo Cattani's delayed
generalized Lotka–Volterra model (`arXiv:2606.20685`, Section 5.3).

## Main declarations

* `Papers.arxiv_2606_20685.commonDelay`, `Papers.arxiv_2606_20685.commonDelayMatrix_eq`,
  `Papers.arxiv_2606_20685.charDet_commonDelay_eq`,
  `Papers.arxiv_2606_20685.charDet_commonDelay_eq_zero_iff_aeval`,
  `Papers.arxiv_2606_20685.charDet_commonDelay_eq_zero_iff_exists_eigenvalue`,
  `Papers.arxiv_2606_20685.exists_eigenvalue_family`.
* `Papers.arxiv_2606_20685.IsLambertWBranchRoot`, `Papers.arxiv_2606_20685.lambertWStrip`,
  `Papers.arxiv_2606_20685.existsUnique_lambertWStrip_of_root`,
  `Papers.arxiv_2606_20685.lambertWStrip_unique`,
  `Papers.arxiv_2606_20685.charDet_commonDelay_eq_zero_iff_exists_lambertW`,
  `Papers.arxiv_2606_20685.exists_infinite_charDet_commonDelay_roots`,
  `Papers.arxiv_2606_20685.exists_strictMono_conjugate_pair_charDet_commonDelay`,
  `Papers.arxiv_2606_20685.charDet_commonDelay_lambertW_eq_zero`,
  `Papers.arxiv_2606_20685.charDet_commonDelay_lambertWNeg_eq_zero`.
* `Papers.arxiv_2606_20685.forall_charDet_commonDelay_re_neg_iff_lambertW`,
  `Papers.arxiv_2606_20685.forall_charDet_commonDelay_re_neg_iff_lambertWStrip`,
  `Papers.arxiv_2606_20685.exists_charDet_commonDelay_re_pos_iff_lambertW`,
  `Papers.arxiv_2606_20685.exists_charDet_commonDelay_in_upperStrip`,
  `Papers.arxiv_2606_20685.exists_charDet_commonDelay_in_lowerStrip`.
* `Papers.arxiv_2606_20685.exists_root_charDet_commonDelay`,
  `Papers.arxiv_2606_20685.spectralBound_commonDelay_lt_zero_iff_lambertWStrip`,
  `Papers.arxiv_2606_20685.commonDelay_expStable_of_lambertW`,
  `Papers.arxiv_2606_20685.commonDelay_asymptoticallyStable_of_lambertWStrip`,
  `Papers.arxiv_2606_20685.commonDelay_unstable_of_exists_lambertWStrip_re_pos`.

## Source correspondence

* Source: `4_delayed.tex` (`arXiv:2606.20685`), Section 5.3
  (`\eqref{eq:common-delay-linearized}` L1589, `\eqref{eq:common-delay-characteristic}` L492,
  `\eqref{eq:scalar-characteristic-rho}` L1596, `\eqref{eq:lambda-lambert}` L1610, and
  `\label{thm:common-delay-spectral}` L1673–1705).

## Formalization notes

See `Papers/arxiv_2606_20685/README.md` (`## Formalization Notes`) for the supercritical Hopf
counterexample and sharp repair of `\label{thm:common-delay-spectral}` (the literal nonlinear
forward implication fails at $\delta_0 = \pi / 2$ for the scalar delayed logistic model, while
the linear spectral equivalence `spectralBound_commonDelay_lt_zero_iff_lambertWStrip`, nonlinear
stability sufficiency, and $\mathrm{Re} > 0$ instability hold as stated here).
-/

public section

namespace Papers.arxiv_2606_20685

open Filter Set
open scoped Matrix

/-! ### 1. Common-Delay Matrix and Spectral Factorization -/

section CommonDelayFactorization

/-- Constant interaction delay matrix $\delta_{ij} = \delta_0$ for all $i, j \in \iota$. -/
@[expose]
def commonDelay (ι : Type*) (δ₀ : ℝ) : ι → ι → ℝ := fun _ _ ↦ δ₀

/-- Definitional unfolding of `commonDelay`. -/
theorem commonDelay_def (ι : Type*) (δ₀ : ℝ) : commonDelay ι δ₀ = fun _ _ ↦ δ₀ := by rfl

/-- Entrywise evaluation of `commonDelay`. -/
@[simp, grind =]
theorem commonDelay_apply (ι : Type*) (δ₀ : ℝ) (i j : ι) : commonDelay ι δ₀ i j = δ₀ := by rfl

/-- Constant delay $\delta_0 \ge 0$ is a valid interaction delay. -/
theorem isInteractionDelay_commonDelay {ι : Type*} {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀) :
    IsInteractionDelay (commonDelay ι δ₀) := fun _ _ ↦ hδ₀

/-- Equivalence characterizing when `commonDelay ι δ₀` is an interaction delay. -/
theorem isInteractionDelay_commonDelay_iff {ι : Type*} [Nonempty ι] {δ₀ : ℝ} :
    IsInteractionDelay (commonDelay ι δ₀) ↔ 0 ≤ δ₀ :=
  ⟨fun h ↦ h (Classical.arbitrary ι) (Classical.arbitrary ι), isInteractionDelay_commonDelay⟩

/-- On a nonempty index type, `maxDelay (commonDelay ι δ₀)` equals `δ₀`. -/
@[simp]
theorem maxDelay_commonDelay {ι : Type*} [Nonempty ι] (δ₀ : ℝ) :
    maxDelay (commonDelay ι δ₀) = δ₀ := by
  rw [maxDelay_def]
  have hrange : (Set.range fun p : ι × ι ↦ commonDelay ι δ₀ p.1 p.2) = {δ₀} := by
    ext x; simp [commonDelay_apply]
  rw [hrange, csSup_singleton]

/-- Under a common delay $\delta_0$, `delayedLVLinearPathOp` equals
$(\mathrm{diag}(x^\ast) A) *ᵥ \phi(-\delta_0)$ (`\eqref{eq:common-delay-linearized}`). -/
theorem delayedLVLinearPathOp_commonDelay {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (δ₀ : ℝ) (xStar : ι → ℝ) (ϕ : ℝ → ι → ℝ) :
    delayedLVLinearPathOp A (commonDelay ι δ₀) xStar ϕ =
      (Matrix.diagonal xStar * A) *ᵥ ϕ (-δ₀) := by
  ext i
  simp only [delayedLVLinearPathOp_apply, commonDelay_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Common-delay characteristic matrix factorization:
$M(\lambda) = e^{-\lambda \delta_0} (\mathrm{diag}(x^\ast) A)_{\mathbb{C}}$. -/
theorem commonDelayMatrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (δ₀ : ℝ) (xStar : ι → ℝ) (lam : ℂ) :
    charMatrix A (commonDelay ι δ₀) xStar lam =
      Complex.exp (-lam * (δ₀ : ℂ)) • (Matrix.diagonal xStar * A).map (algebraMap ℝ ℂ) := by
  ext i j
  simp only [charMatrix_apply, commonDelay_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, Complex.coe_algebraMap, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_mul, Complex.ofReal_mul]
  ring

private lemma aeval_charpoly_eq_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (z : ℂ) :
    Polynomial.aeval z B.charpoly = (z • (1 : Matrix ι ι ℂ) - B.map (algebraMap ℝ ℂ)).det := by
  rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly,
    Matrix.scalar_apply]
  have hdiag : Matrix.diagonal (fun _ : ι ↦ z) = z • (1 : Matrix ι ι ℂ) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [hdiag]

/-- **Common-delay spectral factorization** (`\eqref{eq:common-delay-characteristic}`):
$\Delta(\lambda) = e^{-\lambda \delta_0 |\iota|} \chi_B(\lambda e^{\lambda \delta_0})$. -/
theorem charDet_commonDelay_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (δ₀ : ℝ) (xStar : ι → ℝ) (lam : ℂ) :
    charDet A (commonDelay ι δ₀) xStar lam =
      Complex.exp (-lam * (δ₀ : ℂ)) ^ Fintype.card ι *
        Polynomial.aeval (lam * Complex.exp (lam * (δ₀ : ℂ)))
          (Matrix.diagonal xStar * A).charpoly := by
  have hexp : Complex.exp (-lam * (δ₀ : ℂ)) * Complex.exp (lam * (δ₀ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hmat : lam • (1 : Matrix ι ι ℂ) - charMatrix A (commonDelay ι δ₀) xStar lam =
      Complex.exp (-lam * (δ₀ : ℂ)) •
        ((lam * Complex.exp (lam * (δ₀ : ℂ))) • (1 : Matrix ι ι ℂ) -
          (Matrix.diagonal xStar * A).map (algebraMap ℝ ℂ)) := by
    rw [commonDelayMatrix_eq, smul_sub, smul_smul]
    congr 2
    calc lam = lam * (Complex.exp (-lam * (δ₀ : ℂ)) * Complex.exp (lam * (δ₀ : ℂ))) := by
          rw [hexp, mul_one]
      _ = Complex.exp (-lam * (δ₀ : ℂ)) * (lam * Complex.exp (lam * (δ₀ : ℂ))) := by ring
  rw [charDet_def, hmat, Matrix.det_smul, aeval_charpoly_eq_det]

/-- At zero delay $\delta_0 = 0$, `charDet` reduces to $\chi_B(\lambda)$. -/
@[simp]
theorem charDet_commonDelay_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (xStar : ι → ℝ) (lam : ℂ) :
    charDet A (commonDelay ι 0) xStar lam =
      Polynomial.aeval lam (Matrix.diagonal xStar * A).charpoly := by
  simp [charDet_commonDelay_eq]

/-- Vanishing of `charDet` reduces to vanishing of $\chi_B(\lambda e^{\lambda \delta_0})$. -/
theorem charDet_commonDelay_eq_zero_iff_aeval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (δ₀ : ℝ) (xStar : ι → ℝ) (lam : ℂ) :
    charDet A (commonDelay ι δ₀) xStar lam = 0 ↔
      Polynomial.aeval (lam * Complex.exp (lam * (δ₀ : ℂ)))
        (Matrix.diagonal xStar * A).charpoly = 0 := by
  rw [charDet_commonDelay_eq, mul_eq_zero, pow_eq_zero_iff',
    or_iff_right (by simp [Complex.exp_ne_zero])]

/-- $\Delta(\lambda) = 0$ iff some eigenvalue $\rho$ of $B$ satisfies
$\lambda e^{\lambda \delta_0} = \rho$. -/
theorem charDet_commonDelay_eq_zero_iff_exists_mul_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (δ₀ : ℝ) (xStar : ι → ℝ) (lam : ℂ) :
    charDet A (commonDelay ι δ₀) xStar lam = 0 ↔
      ∃ ρ : ℂ, Polynomial.aeval ρ (Matrix.diagonal xStar * A).charpoly = 0 ∧
        lam * Complex.exp (lam * (δ₀ : ℂ)) = ρ := by
  rw [charDet_commonDelay_eq_zero_iff_aeval]
  exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, h, heq⟩ ↦ heq ▸ h⟩

/-- **Scalar eigenvalue equation** (`\eqref{eq:scalar-characteristic-rho}`): $\Delta(\lambda) = 0$
iff some eigenvalue $\rho$ of $B = \mathrm{diag}(x^\ast) A$ satisfies
$\lambda = \rho e^{-\lambda \delta_0}$. -/
theorem charDet_commonDelay_eq_zero_iff_exists_eigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (δ₀ : ℝ) (xStar : ι → ℝ) (lam : ℂ) :
    charDet A (commonDelay ι δ₀) xStar lam = 0 ↔
      ∃ ρ : ℂ, Polynomial.aeval ρ (Matrix.diagonal xStar * A).charpoly = 0 ∧
        lam = ρ * Complex.exp (-lam * (δ₀ : ℂ)) := by
  rw [charDet_commonDelay_eq_zero_iff_exists_mul_exp]
  refine exists_congr fun ρ ↦ and_congr_right fun _ ↦ ?_
  have hexp : Complex.exp (lam * (δ₀ : ℂ)) * Complex.exp (-lam * (δ₀ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  refine ⟨fun h ↦ by rw [← h, mul_assoc, hexp, mul_one], fun h ↦ ?_⟩
  calc lam * Complex.exp (lam * (δ₀ : ℂ))
      = (ρ * Complex.exp (-lam * (δ₀ : ℂ))) * Complex.exp (lam * (δ₀ : ℂ)) := by rw [← h]
    _ = ρ := by rw [mul_assoc, ← Complex.exp_add]; simp

/-- For $\delta_0 \ne 0$, $\Delta(\lambda) = 0$ iff some eigenvalue $\rho$ of $B$ satisfies
$(\lambda \delta_0) e^{\lambda \delta_0} = \rho \delta_0$. -/
theorem charDet_commonDelay_eq_zero_iff_exists_mul_delay_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ₀ : ℝ} (hδ₀ : δ₀ ≠ 0) (xStar : ι → ℝ) (lam : ℂ) :
    charDet A (commonDelay ι δ₀) xStar lam = 0 ↔
      ∃ ρ : ℂ, Polynomial.aeval ρ (Matrix.diagonal xStar * A).charpoly = 0 ∧
        (lam * (δ₀ : ℂ)) * Complex.exp (lam * (δ₀ : ℂ)) = ρ * (δ₀ : ℂ) := by
  rw [charDet_commonDelay_eq_zero_iff_exists_mul_exp]
  refine exists_congr fun ρ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ by linear_combination (δ₀ : ℂ) * h,
      fun h ↦ mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hδ₀) (by linear_combination h)⟩

/-- Multiset root-product factorization of the common-delay characteristic determinant. -/
theorem charDet_commonDelay_eq_prod_aroots {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (δ₀ : ℝ) (xStar : ι → ℝ) (lam : ℂ) :
    charDet A (commonDelay ι δ₀) xStar lam =
      Complex.exp (-lam * (δ₀ : ℂ)) ^ Fintype.card ι *
        (((Matrix.diagonal xStar * A).charpoly.aroots ℂ).map
          (lam * Complex.exp (lam * (δ₀ : ℂ)) - ·)).prod := by
  rw [charDet_commonDelay_eq, Polynomial.Splits.aeval_eq_prod_aroots_of_monic
    (IsAlgClosed.splits _) (Matrix.charpoly_monic _)]

private lemma list_prod_map_eq_fin_prod {α : Type*} (l : List α) (f : α → ℂ) :
    (l.map f).prod = ∏ k : Fin l.length, f l[k] := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.map_cons, List.prod_cons, ih]
      exact (Fin.prod_univ_succ fun k : Fin (a :: t).length ↦ f (a :: t)[k]).symm

/-- **Indexed eigenvalue family**: $\chi_B$ splits over $\mathbb{C}$ into
$\rho : \mathrm{Fin}\,|\iota| \to \mathbb{C}$, yielding the product formula for $\Delta(\lambda)$
and indexed scalar equations $\lambda = \rho_k e^{-\lambda\delta_0}$. -/
theorem exists_eigenvalue_family {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (δ₀ : ℝ) (xStar : ι → ℝ) :
    ∃ ρ : Fin (Fintype.card ι) → ℂ,
      (∀ z : ℂ, Polynomial.aeval z (Matrix.diagonal xStar * A).charpoly = 0 ↔ ∃ k, z = ρ k) ∧
      (∀ lam : ℂ, charDet A (commonDelay ι δ₀) xStar lam =
        Complex.exp (-lam * (δ₀ : ℂ)) ^ Fintype.card ι *
          ∏ k : Fin (Fintype.card ι), (lam * Complex.exp (lam * (δ₀ : ℂ)) - ρ k)) ∧
      (∀ lam : ℂ, charDet A (commonDelay ι δ₀) xStar lam = 0 ↔
        ∃ k : Fin (Fintype.card ι), lam = ρ k * Complex.exp (-lam * (δ₀ : ℂ))) := by
  let S : Multiset ℂ := (Matrix.diagonal xStar * A).charpoly.aroots ℂ
  have hl : S.toList.length = Fintype.card ι := by
    rw [Multiset.length_toList, IsAlgClosed.card_aroots_eq_natDegree,
      Matrix.charpoly_natDegree_eq_dim]
  let e : Fin (Fintype.card ι) ≃ Fin S.toList.length := finCongr hl.symm
  let ρ : Fin (Fintype.card ι) → ℂ := fun k ↦ S.toList[e k]
  have hmem : ∀ z : ℂ,
      Polynomial.aeval z (Matrix.diagonal xStar * A).charpoly = 0 ↔ ∃ k, z = ρ k := by
    intro z
    have hne : ((Matrix.diagonal xStar * A).charpoly.map (algebraMap ℝ ℂ)) ≠ 0 :=
      ((Matrix.charpoly_monic _).map (algebraMap ℝ ℂ)).ne_zero
    rw [← Polynomial.eval_map_algebraMap, ← Polynomial.IsRoot.def, ← Polynomial.mem_roots hne]
    change z ∈ S ↔ ∃ k : Fin (Fintype.card ι), z = S.toList[e k]
    rw [← Multiset.mem_toList]
    refine ⟨fun hz ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ List.getElem_mem ..⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
    exact ⟨e.symm ⟨j, hj⟩, by dsimp [ρ]; simp⟩
  refine ⟨ρ, hmem, fun lam ↦ ?_, fun lam ↦ ?_⟩
  · rw [charDet_commonDelay_eq_prod_aroots]
    congr 1
    change (S.map (lam * Complex.exp (lam * (δ₀ : ℂ)) - ·)).prod = _
    rw [← Multiset.coe_toList S, Multiset.map_coe, Multiset.prod_coe, list_prod_map_eq_fin_prod]
    exact (Fintype.prod_equiv e (fun k ↦ lam * Complex.exp (lam * (δ₀ : ℂ)) - ρ k)
      (fun j ↦ lam * Complex.exp (lam * (δ₀ : ℂ)) - S.toList[j]) fun _ ↦ rfl).symm
  · rw [charDet_commonDelay_eq_zero_iff_exists_eigenvalue]
    exact ⟨fun ⟨z, hz, hlam⟩ ↦ let ⟨k, hk⟩ := (hmem z).mp hz; ⟨k, hk ▸ hlam⟩,
      fun ⟨k, hlam⟩ ↦ ⟨ρ k, (hmem (ρ k)).mpr ⟨k, rfl⟩, hlam⟩⟩

/-- Reduction of $\Delta(\lambda) = 0$ to any enumeration $\rho : \kappa \to \mathbb{C}$ of the
eigenvalues of $B = \mathrm{diag}(x^\ast) A$. -/
theorem charDet_commonDelay_eq_zero_iff_of_eigenvalue_family {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) (δ₀ : ℝ) (xStar : ι → ℝ) {ρ : κ → ℂ}
    (hρ : ∀ z : ℂ, Polynomial.aeval z (Matrix.diagonal xStar * A).charpoly = 0 ↔ ∃ k, z = ρ k)
    (lam : ℂ) :
    charDet A (commonDelay ι δ₀) xStar lam = 0 ↔
      ∃ k : κ, lam = ρ k * Complex.exp (-lam * (δ₀ : ℂ)) := by
  rw [charDet_commonDelay_eq_zero_iff_exists_eigenvalue]
  exact ⟨fun ⟨z, hz, hlam⟩ ↦ let ⟨k, hk⟩ := (hρ z).mp hz; ⟨k, hk ▸ hlam⟩,
    fun ⟨k, hlam⟩ ↦ ⟨ρ k, (hρ (ρ k)).mpr ⟨k, rfl⟩, hlam⟩⟩

end CommonDelayFactorization

/-! ### 2. Lambert $W$ Branches, Strips, and Root Classification -/

section LambertWBranchesSection

/-- For $\delta_0 \ne 0$, any $w$ solving $w e^w = \rho \delta_0$ for an eigenvalue $\rho$ of $B$
gives a characteristic root $\lambda = w / \delta_0$. -/
theorem charDet_commonDelay_div_eq_zero_of_isLambertWBranchRoot {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) {δ₀ : ℝ} (hδ₀ : δ₀ ≠ 0) (xStar : ι → ℝ) {ρ w : ℂ}
    (hρ : Polynomial.aeval ρ (Matrix.diagonal xStar * A).charpoly = 0)
    (hw : IsLambertWBranchRoot (ρ * (δ₀ : ℂ)) w) :
    charDet A (commonDelay ι δ₀) xStar (w / (δ₀ : ℂ)) = 0 := by
  rw [charDet_commonDelay_eq_zero_iff_exists_mul_delay_exp A hδ₀]
  refine ⟨ρ, hρ, ?_⟩
  rw [div_mul_cancel₀ w (Complex.ofReal_ne_zero.mpr hδ₀)]
  exact isLambertWBranchRoot_iff.mp hw

/-- Every characteristic root $\lambda$ yields an eigenvalue $\rho$ of $B$ and branch root
$w = \lambda \delta_0$ solving $w e^w = \rho \delta_0$. -/
theorem isLambertWBranchRoot_of_charDet_commonDelay_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (δ₀ : ℝ) (xStar : ι → ℝ) {lam : ℂ}
    (hlam : charDet A (commonDelay ι δ₀) xStar lam = 0) :
    ∃ ρ : ℂ, Polynomial.aeval ρ (Matrix.diagonal xStar * A).charpoly = 0 ∧
      IsLambertWBranchRoot (ρ * (δ₀ : ℂ)) (lam * (δ₀ : ℂ)) := by
  obtain ⟨ρ, hρ, hmul⟩ := (charDet_commonDelay_eq_zero_iff_exists_mul_exp A δ₀ xStar lam).mp hlam
  exact ⟨ρ, hρ, by rw [isLambertWBranchRoot_iff]; linear_combination (δ₀ : ℂ) * hmul⟩

/-- **Lambert $W$ representation of characteristic roots** (`\eqref{eq:lambda-lambert}`):
for $\delta_0 \ne 0$, $\Delta(\lambda) = 0$ iff $\lambda = w / \delta_0$ for some eigenvalue
$\rho$ of $B$ and branch root $w e^w = \rho \delta_0$. -/
theorem charDet_commonDelay_eq_zero_iff_exists_lambertW {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ₀ : ℝ} (hδ₀ : δ₀ ≠ 0) (xStar : ι → ℝ) (lam : ℂ) :
    charDet A (commonDelay ι δ₀) xStar lam = 0 ↔
      ∃ ρ : ℂ, Polynomial.aeval ρ (Matrix.diagonal xStar * A).charpoly = 0 ∧
        ∃ w : ℂ, IsLambertWBranchRoot (ρ * (δ₀ : ℂ)) w ∧ lam = w / (δ₀ : ℂ) := by
  have hδc : (δ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ₀
  constructor
  · intro hlam
    obtain ⟨ρ, hρ, hw⟩ := isLambertWBranchRoot_of_charDet_commonDelay_eq_zero A δ₀ xStar hlam
    exact ⟨ρ, hρ, lam * (δ₀ : ℂ), hw, (mul_div_cancel_right₀ lam hδc).symm⟩
  · rintro ⟨ρ, hρ, w, hw, rfl⟩
    exact charDet_commonDelay_div_eq_zero_of_isLambertWBranchRoot A hδ₀ xStar hρ hw

/-- **Infinitude of common-delay characteristic roots**: if $\delta_0 > 0$ and $B$ has a nonzero
eigenvalue $\rho \ne 0$, then $\Delta(\lambda) = 0$ has infinitely many complex roots. -/
theorem exists_infinite_charDet_commonDelay_roots {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (xStar : ι → ℝ) {ρ : ℂ}
    (hρ_eig : Polynomial.aeval ρ (Matrix.diagonal xStar * A).charpoly = 0) (hρ_ne : ρ ≠ 0) :
    {lam : ℂ | charDet A (commonDelay ι δ₀) xStar lam = 0}.Infinite := by
  have hδc : (δ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ₀.ne'
  refine ((Complex.infinite_mul_exp_eq (mul_ne_zero hρ_ne hδc)).image
    (f := fun w : ℂ ↦ w / (δ₀ : ℂ)) fun _ _ _ _ h ↦ (div_left_inj₀ hδc).mp h).mono ?_
  rintro _ ⟨w, hw, rfl⟩
  exact charDet_commonDelay_div_eq_zero_of_isLambertWBranchRoot A hδ₀.ne' xStar hρ_eig
    (isLambertWBranchRoot_iff.mpr hw)

/-- If $\iota$ is nonempty, $\delta_0 > 0$, and $\det(\mathrm{diag}(x^\ast) A) \ne 0$, then
$\Delta(\lambda) = 0$ has infinitely many complex roots. -/
theorem infinite_charDet_commonDelay_roots_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι ℝ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (xStar : ι → ℝ)
    (hdet : (Matrix.diagonal xStar * A).det ≠ 0) :
    {lam : ℂ | charDet A (commonDelay ι δ₀) xStar lam = 0}.Infinite := by
  let B : Matrix ι ι ℝ := Matrix.diagonal xStar * A
  have hdeg : B.charpoly.degree ≠ 0 := by
    rw [Matrix.charpoly_degree_eq_dim]; exact_mod_cast Fintype.card_ne_zero
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ B.charpoly hdeg
  have hρ_ne : ρ ≠ 0 := by
    rintro rfl
    have h0 : Polynomial.aeval (0 : ℂ) B.charpoly = ((B.charpoly.eval 0 : ℝ) : ℂ) := by
      rw [← Polynomial.eval_map_algebraMap, ← Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero, Complex.coe_algebraMap]
    have hre : B.charpoly.eval 0 = 0 := Complex.ofReal_injective (h0.symm.trans hρ)
    rw [Matrix.eval_charpoly, Matrix.scalar_apply] at hre
    have hz : Matrix.diagonal (fun _ : ι ↦ (0 : ℝ)) = 0 := by ext; simp
    rw [hz, zero_sub, Matrix.det_neg] at hre
    exact hdet ((mul_eq_zero.mp hre).resolve_left (pow_ne_zero _ (by norm_num)))
  exact exists_infinite_charDet_commonDelay_roots A hδ₀ xStar hρ hρ_ne

private lemma aeval_ofReal_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} {ρ : ℝ} (hρ : Polynomial.aeval ρ B.charpoly = 0) :
    Polynomial.aeval (ρ : ℂ) B.charpoly = 0 := by
  have h := congrArg (Algebra.ofId ℝ ℂ) hρ
  rw [← Polynomial.aeval_algHom_apply] at h; simpa using h

/-- If $\delta_0 > 0$ and $B = \mathrm{diag}(x^\ast) A$ has a nonzero real eigenvalue $\rho \ne 0$,
then $\Delta(\lambda) = 0$ admits ascending complex conjugate root pairs $\alpha_k \pm i\beta_k$.
-/
theorem exists_strictMono_conjugate_pair_charDet_commonDelay {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (xStar : ι → ℝ) {ρ : ℝ}
    (hρ_eig : Polynomial.aeval ρ (Matrix.diagonal xStar * A).charpoly = 0) (hρ_ne : ρ ≠ 0) :
    ∃ α β : ℕ → ℝ, (∀ k, 0 < β k) ∧ StrictMono β ∧
      (∀ k, charDet A (commonDelay ι δ₀) xStar (α k + β k * Complex.I) = 0) ∧
      (∀ k, charDet A (commonDelay ι δ₀) xStar (α k - β k * Complex.I) = 0) := by
  obtain ⟨ξ, η, hη_pos, hη_mono, hplus, hminus⟩ :=
    Complex.exists_strictMono_conjugate_pair_mul_exp_eq (mul_ne_zero hρ_ne hδ₀.ne')
  have hρ_c := aeval_ofReal_eq_zero hρ_eig
  refine ⟨fun k ↦ ξ k / δ₀, fun k ↦ η k / δ₀, fun k ↦ div_pos (hη_pos k) hδ₀,
    fun _ _ hij ↦ div_lt_div_of_pos_right (hη_mono hij) hδ₀, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hEq : ((ξ k / δ₀ : ℝ) : ℂ) + ((η k / δ₀ : ℝ) : ℂ) * Complex.I =
        ((ξ k : ℂ) + (η k : ℂ) * Complex.I) / (δ₀ : ℂ) := by push_cast; ring
    rw [hEq]
    exact charDet_commonDelay_div_eq_zero_of_isLambertWBranchRoot A hδ₀.ne' xStar hρ_c
      (by simpa [isLambertWBranchRoot_iff, Complex.ofReal_mul] using hplus k)
  · have hEq : ((ξ k / δ₀ : ℝ) : ℂ) - ((η k / δ₀ : ℝ) : ℂ) * Complex.I =
        ((ξ k : ℂ) - (η k : ℂ) * Complex.I) / (δ₀ : ℂ) := by push_cast; ring
    rw [hEq]
    exact charDet_commonDelay_div_eq_zero_of_isLambertWBranchRoot A hδ₀.ne' xStar hρ_c
      (by simpa [isLambertWBranchRoot_iff, Complex.ofReal_mul] using hminus k)

/-- **Principal real branch root**: if $\delta_0 > 0$, $\rho \in \mathbb{R}$ is a real eigenvalue
of $B$, and $\rho \delta_0 \ge -e^{-1}$, then $W_0(\rho \delta_0) / \delta_0$ is a root. -/
theorem charDet_commonDelay_lambertW_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (xStar : ι → ℝ) {ρ : ℝ}
    (hρ_eig : Polynomial.aeval ρ (Matrix.diagonal xStar * A).charpoly = 0)
    (hge : -Real.exp (-1) ≤ ρ * δ₀) :
    charDet A (commonDelay ι δ₀) xStar ((Real.lambertW (ρ * δ₀) / δ₀ : ℝ) : ℂ) = 0 := by
  rw [Complex.ofReal_div]
  refine charDet_commonDelay_div_eq_zero_of_isLambertWBranchRoot A hδ₀.ne' xStar
    (aeval_ofReal_eq_zero hρ_eig) ?_
  rw [← Complex.ofReal_mul]; exact (lambertWStrip_zero_ofReal hge).isLambertWBranchRoot

/-- **Lower real branch root**: if $\delta_0 > 0$, $\rho < 0$ is a negative real eigenvalue of
$B$, and $\rho \delta_0 \ge -e^{-1}$, then $W_{-1}(\rho \delta_0) / \delta_0$ is a root. -/
theorem charDet_commonDelay_lambertWNeg_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (xStar : ι → ℝ) {ρ : ℝ}
    (hρ_eig : Polynomial.aeval ρ (Matrix.diagonal xStar * A).charpoly = 0)
    (hge : -Real.exp (-1) ≤ ρ * δ₀) (hρ_neg : ρ < 0) :
    charDet A (commonDelay ι δ₀) xStar ((Real.lambertWNeg (ρ * δ₀) / δ₀ : ℝ) : ℂ) = 0 := by
  rw [Complex.ofReal_div]
  refine charDet_commonDelay_div_eq_zero_of_isLambertWBranchRoot A hδ₀.ne' xStar
    (aeval_ofReal_eq_zero hρ_eig) ?_
  rw [isLambertWBranchRoot_iff, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  exact congrArg Complex.ofReal (Real.lambertWNeg_mul_exp hge (mul_neg_of_neg_of_pos hρ_neg hδ₀))

/-- Complete real root classification of $\lambda e^{\lambda \delta_0} = \rho$ ($\delta_0 > 0$). -/
theorem real_commonDelay_eigenmode_classification {δ₀ ρ lam : ℝ} (hδ₀ : 0 < δ₀) :
    (ρ * δ₀ < -Real.exp (-1) → (lam * Real.exp (lam * δ₀) = ρ → False)) ∧
    (-Real.exp (-1) < ρ * δ₀ → ρ < 0 →
      (lam * Real.exp (lam * δ₀) = ρ ↔
        lam = Real.lambertW (ρ * δ₀) / δ₀ ∨ lam = Real.lambertWNeg (ρ * δ₀) / δ₀)) ∧
    (0 ≤ ρ → (lam * Real.exp (lam * δ₀) = ρ ↔ lam = Real.lambertW (ρ * δ₀) / δ₀)) := by
  have heq : lam * Real.exp (lam * δ₀) = ρ ↔ (lam * δ₀) * Real.exp (lam * δ₀) = ρ * δ₀ :=
    ⟨fun h ↦ by linear_combination δ₀ * h, fun h ↦ mul_right_cancel₀ hδ₀.ne' (by linarith)⟩
  refine ⟨fun hlt hsol ↦ Real.not_exists_mul_exp_eq_of_lt hlt ⟨lam * δ₀, heq.mp hsol⟩,
    fun hlo hneg ↦ ?_, fun hnn ↦ ?_⟩
  · rw [heq, Real.mul_exp_eq_iff_of_neg_exp_neg_one_lt hlo (mul_neg_of_neg_of_pos hneg hδ₀)]
    simp [eq_div_iff hδ₀.ne']
  · rw [heq, Real.mul_exp_eq_iff_of_nonneg (mul_nonneg hnn hδ₀.le)]
    simp [eq_div_iff hδ₀.ne']

end LambertWBranchesSection

/-! ### 3. Common-Delay Spectral Criterion -/

section CommonDelaySpectralCriterion

private lemma re_div_ofReal_lt_zero_iff {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (w : ℂ) :
    (w / (δ₀ : ℂ)).re < 0 ↔ w.re < 0 := by
  rw [Complex.div_ofReal_re, div_lt_iff₀ hδ₀, zero_mul]

private lemma zero_lt_re_div_ofReal_iff {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (w : ℂ) :
    0 < (w / (δ₀ : ℂ)).re ↔ 0 < w.re := by
  rw [Complex.div_ofReal_re, lt_div_iff₀ hδ₀, zero_mul]

/-- **Common-delay spectral criterion** (`\label{thm:common-delay-spectral}`, spectral level):
for $\delta_0 > 0$, all roots of $\Delta(\lambda) = 0$ satisfy $\mathrm{Re}\,\lambda < 0$ iff for
every eigenvalue $\rho$ of $B = \mathrm{diag}(x^\ast) A$ and every solution $w$ of
$w e^w = \rho \delta_0$, $\mathrm{Re}(w / \delta_0) < 0$. -/
theorem forall_charDet_commonDelay_re_neg_iff_lambertW {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (xStar : ι → ℝ) :
    (∀ lam : ℂ, charDet A (commonDelay ι δ₀) xStar lam = 0 → lam.re < 0) ↔
      ∀ ρ : ℂ, Polynomial.aeval ρ (Matrix.diagonal xStar * A).charpoly = 0 →
        ∀ w : ℂ, w * Complex.exp w = ρ * (δ₀ : ℂ) → (w / (δ₀ : ℂ)).re < 0 := by
  refine ⟨fun hall ρ hρ w hw ↦ hall (w / (δ₀ : ℂ))
      (charDet_commonDelay_div_eq_zero_of_isLambertWBranchRoot A hδ₀.ne' xStar hρ
        (isLambertWBranchRoot_iff.mpr hw)),
    fun hlambert lam hlam ↦ ?_⟩
  obtain ⟨ρ, hρ, w, hw, rfl⟩ :=
    (charDet_commonDelay_eq_zero_iff_exists_lambertW A hδ₀.ne' xStar lam).mp hlam
  exact hlambert ρ hρ w (isLambertWBranchRoot_iff.mp hw)

/-- Equivalent form of `forall_charDet_commonDelay_re_neg_iff_lambertW` with $\mathrm{Re}\,w < 0$.
-/
theorem forall_charDet_commonDelay_re_neg_iff_lambertW_re_neg {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (xStar : ι → ℝ) :
    (∀ lam : ℂ, charDet A (commonDelay ι δ₀) xStar lam = 0 → lam.re < 0) ↔
      ∀ ρ : ℂ, Polynomial.aeval ρ (Matrix.diagonal xStar * A).charpoly = 0 →
        ∀ w : ℂ, w * Complex.exp w = ρ * (δ₀ : ℂ) → w.re < 0 := by
  rw [forall_charDet_commonDelay_re_neg_iff_lambertW A hδ₀ xStar]
  exact forall₂_congr fun ρ _ ↦ forall₂_congr fun w _ ↦ re_div_ofReal_lt_zero_iff hδ₀ w

/-- Integer-branch-indexed form of the common-delay spectral criterion over `lambertWStrip m`. -/
theorem forall_charDet_commonDelay_re_neg_iff_lambertWStrip {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (xStar : ι → ℝ) :
    (∀ lam : ℂ, charDet A (commonDelay ι δ₀) xStar lam = 0 → lam.re < 0) ↔
      ∀ ρ : ℂ, Polynomial.aeval ρ (Matrix.diagonal xStar * A).charpoly = 0 →
        ∀ m : ℤ, ∀ w : ℂ, lambertWStrip m (ρ * (δ₀ : ℂ)) w → (w / (δ₀ : ℂ)).re < 0 := by
  rw [forall_charDet_commonDelay_re_neg_iff_lambertW A hδ₀ xStar]
  refine forall₂_congr fun ρ _ ↦
    ⟨fun h m w hw ↦ h w (isLambertWBranchRoot_iff.mp hw.isLambertWBranchRoot), fun h w hw ↦ ?_⟩
  obtain ⟨m, hm, _⟩ := existsUnique_lambertWStrip_of_root (isLambertWBranchRoot_iff.mpr hw)
  exact h m w hm

/-- Spectral criterion over an indexed eigenvalue family $\rho : \kappa \to \mathbb{C}$ of $B$. -/
theorem forall_charDet_commonDelay_re_neg_iff_eigenvalue_family {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (xStar : ι → ℝ) {ρ : κ → ℂ}
    (hρ : ∀ z : ℂ, Polynomial.aeval z (Matrix.diagonal xStar * A).charpoly = 0 ↔ ∃ k, z = ρ k) :
    (∀ lam : ℂ, charDet A (commonDelay ι δ₀) xStar lam = 0 → lam.re < 0) ↔
      ∀ k : κ, ∀ m : ℤ, ∀ w : ℂ, lambertWStrip m (ρ k * (δ₀ : ℂ)) w →
        (w / (δ₀ : ℂ)).re < 0 := by
  rw [forall_charDet_commonDelay_re_neg_iff_lambertWStrip A hδ₀ xStar]
  exact ⟨fun h k m w hw ↦ h (ρ k) ((hρ (ρ k)).mpr ⟨k, rfl⟩) m w hw,
    fun h z hz m w hw ↦ let ⟨k, hk⟩ := (hρ z).mp hz; h k m w (hk ▸ hw)⟩

/-- At $\delta_0 = 0$, the common-delay spectral condition equals `Matrix.IsHurwitzStable`. -/
theorem forall_charDet_commonDelay_zero_re_neg_iff_isHurwitzStable {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) (xStar : ι → ℝ) :
    (∀ lam : ℂ, charDet A (commonDelay ι 0) xStar lam = 0 → lam.re < 0) ↔
      (Matrix.diagonal xStar * A).IsHurwitzStable := by
  simp only [charDet_commonDelay_zero, Matrix.isHurwitzStable_iff]

/-- **Dual instability equivalence**: for $\delta_0 > 0$, an unstable characteristic root
($\mathrm{Re}\,\lambda > 0$) exists iff some eigenvalue $\rho$ of $B$ and some $w$ solving
$w e^w = \rho \delta_0$ satisfy $\mathrm{Re}(w / \delta_0) > 0$. -/
theorem exists_charDet_commonDelay_re_pos_iff_lambertW {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (xStar : ι → ℝ) :
    (∃ lam : ℂ, charDet A (commonDelay ι δ₀) xStar lam = 0 ∧ 0 < lam.re) ↔
      ∃ ρ : ℂ, Polynomial.aeval ρ (Matrix.diagonal xStar * A).charpoly = 0 ∧
        ∃ w : ℂ, w * Complex.exp w = ρ * (δ₀ : ℂ) ∧ 0 < (w / (δ₀ : ℂ)).re := by
  refine ⟨fun ⟨lam, hlam, hre⟩ ↦ ?_, fun ⟨ρ, hρ, w, hw, hre⟩ ↦ ⟨w / (δ₀ : ℂ),
    charDet_commonDelay_div_eq_zero_of_isLambertWBranchRoot A hδ₀.ne' xStar hρ
      (isLambertWBranchRoot_iff.mpr hw), hre⟩⟩
  obtain ⟨ρ, hρ, w, hw, rfl⟩ :=
    (charDet_commonDelay_eq_zero_iff_exists_lambertW A hδ₀.ne' xStar lam).mp hlam
  exact ⟨ρ, hρ, w, isLambertWBranchRoot_iff.mp hw, hre⟩

/-- Strip-indexed dual instability equivalence in terms of `lambertWStrip` and $\mathrm{Re}\,w > 0$.
-/
theorem exists_charDet_commonDelay_re_pos_iff_lambertWStrip {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (xStar : ι → ℝ) :
    (∃ lam : ℂ, charDet A (commonDelay ι δ₀) xStar lam = 0 ∧ 0 < lam.re) ↔
      ∃ ρ : ℂ, Polynomial.aeval ρ (Matrix.diagonal xStar * A).charpoly = 0 ∧
        ∃ m : ℤ, ∃ w : ℂ, lambertWStrip m (ρ * (δ₀ : ℂ)) w ∧ 0 < w.re := by
  rw [exists_charDet_commonDelay_re_pos_iff_lambertW A hδ₀ xStar]
  refine exists_congr fun ρ ↦ and_congr_right fun _ ↦ ⟨?_, fun ⟨_, w, hw, hre⟩ ↦
    ⟨w, isLambertWBranchRoot_iff.mp hw.isLambertWBranchRoot,
      (zero_lt_re_div_ofReal_iff hδ₀ w).mpr hre⟩⟩
  rintro ⟨w, hw, hre⟩
  obtain ⟨m, hm, _⟩ := existsUnique_lambertWStrip_of_root (isLambertWBranchRoot_iff.mpr hw)
  exact ⟨m, w, hm, (zero_lt_re_div_ofReal_iff hδ₀ w).mp hre⟩

/-- **Upper-strip characteristic root existence**: for $\delta_0 > 0$, a nonzero eigenvalue
$\rho \ne 0$ of $B$, and $k \ge 1$, there exists a root in the $k$-th upper strip. -/
theorem exists_charDet_commonDelay_in_upperStrip {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (xStar : ι → ℝ) {ρ : ℂ}
    (hρ_eig : Polynomial.aeval ρ (Matrix.diagonal xStar * A).charpoly = 0) (hρ_ne : ρ ≠ 0)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ lam : ℂ, charDet A (commonDelay ι δ₀) xStar lam = 0 ∧
      ((2 * (k : ℝ) + 1) * Real.pi + Complex.arg ρ) / δ₀ < lam.im ∧
      lam.im < ((2 * (k : ℝ) + 2) * Real.pi + Complex.arg ρ) / δ₀ := by
  have hprod_ne : ρ * (δ₀ : ℂ) ≠ 0 := mul_ne_zero hρ_ne (Complex.ofReal_ne_zero.mpr hδ₀.ne')
  obtain ⟨w, hw_eq, hw_lo, hw_hi⟩ := Complex.exists_mul_exp_eq_in_strip hprod_ne k hk
  rw [mul_comm ρ (δ₀ : ℂ), Complex.arg_real_mul ρ hδ₀] at hw_lo hw_hi
  refine ⟨w / (δ₀ : ℂ),
    charDet_commonDelay_div_eq_zero_of_isLambertWBranchRoot A hδ₀.ne' xStar hρ_eig
      (isLambertWBranchRoot_iff.mpr hw_eq),
    by rw [Complex.div_ofReal_im]; exact div_lt_div_of_pos_right hw_lo hδ₀,
    by rw [Complex.div_ofReal_im]; exact div_lt_div_of_pos_right hw_hi hδ₀⟩

/-- **Lower-strip characteristic root existence**: for $\delta_0 > 0$, a nonzero eigenvalue
$\rho \ne 0$ of $B$, and $k \ge 1$, there exists a root in the $k$-th conjugate lower strip. -/
theorem exists_charDet_commonDelay_in_lowerStrip {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (xStar : ι → ℝ) {ρ : ℂ}
    (hρ_eig : Polynomial.aeval ρ (Matrix.diagonal xStar * A).charpoly = 0) (hρ_ne : ρ ≠ 0)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ lam : ℂ, charDet A (commonDelay ι δ₀) xStar lam = 0 ∧
      -(((2 * (k : ℝ) + 2) * Real.pi + Complex.arg (starRingEnd ℂ ρ)) / δ₀) < lam.im ∧
      lam.im < -(((2 * (k : ℝ) + 1) * Real.pi + Complex.arg (starRingEnd ℂ ρ)) / δ₀) := by
  have hprod_ne : starRingEnd ℂ ρ * (δ₀ : ℂ) ≠ 0 :=
    mul_ne_zero (star_ne_zero.mpr hρ_ne) (Complex.ofReal_ne_zero.mpr hδ₀.ne')
  obtain ⟨w₀, hw₀_eq, hw₀_lo, hw₀_hi⟩ := Complex.exists_mul_exp_eq_in_strip hprod_ne k hk
  rw [mul_comm (starRingEnd ℂ ρ) (δ₀ : ℂ), Complex.arg_real_mul _ hδ₀] at hw₀_lo hw₀_hi
  let w : ℂ := starRingEnd ℂ w₀
  have hw_eq : IsLambertWBranchRoot (ρ * (δ₀ : ℂ)) w := by
    rw [isLambertWBranchRoot_iff]
    simpa [w, Complex.exp_conj, Complex.conj_ofReal] using congrArg (starRingEnd ℂ) hw₀_eq
  refine ⟨w / (δ₀ : ℂ),
    charDet_commonDelay_div_eq_zero_of_isLambertWBranchRoot A hδ₀.ne' xStar hρ_eig hw_eq, ?_, ?_⟩
  · rw [Complex.div_ofReal_im, show w.im = -w₀.im from Complex.conj_im w₀]
    simpa only [← neg_div] using div_lt_div_of_pos_right (neg_lt_neg hw₀_hi) hδ₀
  · rw [Complex.div_ofReal_im, show w.im = -w₀.im from Complex.conj_im w₀]
    simpa only [← neg_div] using div_lt_div_of_pos_right (neg_lt_neg hw₀_lo) hδ₀

end CommonDelaySpectralCriterion

/-! ### 4. Nonlinear Stability and Instability Bridges -/

section CommonDelayNonlinearBridge

/-- On any nonempty finite index set with $\delta_0 \ge 0$, the common-delay characteristic
equation $\Delta(\lambda) = 0$ admits at least one complex root. -/
theorem exists_root_charDet_commonDelay {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀) (xStar : ι → ℝ) :
    ∃ lam : ℂ, charDet A (commonDelay ι δ₀) xStar lam = 0 := by
  obtain ⟨ρ, hρ_mem, _, hchar⟩ := exists_eigenvalue_family A δ₀ xStar
  let k₀ : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  have hk₀ : Polynomial.aeval (ρ k₀) (Matrix.diagonal xStar * A).charpoly = 0 :=
    (hρ_mem (ρ k₀)).mpr ⟨k₀, rfl⟩
  rcases eq_or_lt_of_le hδ₀ with rfl | hδ₀_pos
  · exact ⟨ρ k₀, (hchar (ρ k₀)).mpr ⟨k₀, by simp⟩⟩
  · by_cases hzero : ρ k₀ = 0
    · exact ⟨0, (hchar 0).mpr ⟨k₀, by simp [hzero]⟩⟩
    · obtain ⟨lam, hlam, _⟩ :=
        exists_charDet_commonDelay_in_upperStrip A hδ₀_pos xStar hk₀ hzero 1 le_rfl
      exact ⟨lam, hlam⟩

/-- **Linear asymptotic stability equivalence (`s(\mathcal{L}) < 0`)**: for a nonempty finite
system with common delay $\delta_0 > 0$, `spectralBound < 0` holds iff every Lambert $W$ branch
root $\frac{1}{\delta_0} W_m(\rho \delta_0)$ has negative real part. Note that
`4_delayed.tex:1702` identifies local asymptotic stability with all characteristic roots having
negative real part; for the nonlinear system this gives exponential/asymptotic stability (`→`) and
instability when a root enters $\mathrm{Re}\,\lambda > 0$, avoiding boundary roots with
$\mathrm{Re}\,\lambda = 0$. -/
theorem spectralBound_commonDelay_lt_zero_iff_lambertWStrip {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι ℝ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (xStar : ι → ℝ) :
    spectralBound A (commonDelay ι δ₀) xStar < 0 ↔
      ∀ ρ : ℂ, Polynomial.aeval ρ (Matrix.diagonal xStar * A).charpoly = 0 →
        ∀ m : ℤ, ∀ w : ℂ, lambertWStrip m (ρ * (δ₀ : ℂ)) w → (w / (δ₀ : ℂ)).re < 0 := by
  rw [← forall_charDet_commonDelay_re_neg_iff_lambertWStrip A hδ₀ xStar]
  let S : Set ℝ := {s : ℝ | ∃ lam : ℂ, charDet A (commonDelay ι δ₀) xStar lam = 0 ∧ lam.re = s}
  have hS_ne : S.Nonempty := by
    obtain ⟨lam, hlam⟩ := exists_root_charDet_commonDelay A hδ₀.le xStar
    exact ⟨lam.re, lam, hlam, rfl⟩
  constructor
  · intro hs lam hlam
    have hbdd : BddAbove S := by
      obtain ⟨ρ, hρ_mem, _, hchar⟩ := exists_eigenvalue_family A δ₀ xStar
      let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k ↦ ‖ρ k‖
      refine ⟨max 0 M, ?_⟩
      rintro s ⟨z, hz, rfl⟩
      rcases le_or_gt z.re 0 with hz_le | hz_pos
      · exact hz_le.trans (le_max_left 0 M)
      · obtain ⟨k, hzk⟩ := (hchar z).mp hz
        have hexp : ‖Complex.exp (-z * (δ₀ : ℂ))‖ ≤ 1 := by
          rw [Complex.norm_exp, Real.exp_le_one_iff]
          simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, sub_zero]
          nlinarith [hδ₀]
        have hz_norm : ‖z‖ ≤ M := by
          calc ‖z‖ = ‖ρ k * Complex.exp (-z * (δ₀ : ℂ))‖ := congrArg norm hzk
            _ = ‖ρ k‖ * ‖Complex.exp (-z * (δ₀ : ℂ))‖ := norm_mul _ _
            _ ≤ ‖ρ k‖ * 1 := mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
            _ = ‖ρ k‖ := mul_one _
            _ ≤ M := Finset.le_sup' (fun j ↦ ‖ρ j‖) (Finset.mem_univ k)
        exact (Complex.re_le_norm z).trans (hz_norm.trans (le_max_right 0 M))
    exact (le_csSup hbdd ⟨lam, hlam, rfl⟩).trans_lt (by simpa [spectralBound_def, S] using hs)
  · intro hall
    obtain ⟨α, hα, hα_bd⟩ := spectralBound_lt_zero_of_forall_re_neg A
      (isInteractionDelay_commonDelay hδ₀.le) xStar hall
    have hsup : sSup S ≤ -α := by
      refine csSup_le hS_ne ?_
      rintro s ⟨lam, hlam, rfl⟩
      exact hα_bd lam hlam
    rw [spectralBound_def]
    exact hsup.trans_lt (neg_lt_zero.mpr hα)

/-- **Common-delay nonlinear exponential stability**:
if $\delta_0 > 0$, $r + A x^\ast = 0$, and every Lambert $W$ branch root $\frac{1}{\delta_0}
W_m(\rho \delta_0)$ has negative real part, then $x^\ast$ is locally exponentially stable. -/
theorem commonDelay_expStable_of_lambertW {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ℝ} {A : Matrix ι ι ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {xStar : ι → ℝ}
    (hr : r + A *ᵥ xStar = 0)
    (hW : ∀ ρ : ℂ, Polynomial.aeval ρ (Matrix.diagonal xStar * A).charpoly = 0 →
      ∀ w : ℂ, w * Complex.exp w = ρ * (δ₀ : ℂ) → (w / (δ₀ : ℂ)).re < 0) :
    IsEquilibriumExpStable r A (commonDelay ι δ₀) (isInteractionDelay_commonDelay hδ₀.le) xStar :=
  isEquilibriumExpStable_of_forall_charDet_re_neg (isInteractionDelay_commonDelay hδ₀.le) hr
    ((forall_charDet_commonDelay_re_neg_iff_lambertW A hδ₀ xStar).mpr hW)

/-- **Common-delay nonlinear asymptotic stability**:
strip-indexed formulation concluding `IsEquilibriumAsymptoticallyStable` from negative real
parts across all integer branches `lambertWStrip m`. -/
theorem commonDelay_asymptoticallyStable_of_lambertWStrip {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ℝ} {A : Matrix ι ι ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {xStar : ι → ℝ}
    (hr : r + A *ᵥ xStar = 0)
    (hW : ∀ ρ : ℂ, Polynomial.aeval ρ (Matrix.diagonal xStar * A).charpoly = 0 →
      ∀ m : ℤ, ∀ w : ℂ, lambertWStrip m (ρ * (δ₀ : ℂ)) w → (w / (δ₀ : ℂ)).re < 0) :
    IsEquilibriumAsymptoticallyStable r A (commonDelay ι δ₀)
      (isInteractionDelay_commonDelay hδ₀.le) xStar :=
  isEquilibriumAsymptoticallyStable_of_forall_charDet_re_neg (isInteractionDelay_commonDelay hδ₀.le)
    hr ((forall_charDet_commonDelay_re_neg_iff_lambertWStrip A hδ₀ xStar).mpr hW)

/-- Interior-equilibrium wrapper for `commonDelay_asymptoticallyStable_of_lambertWStrip`. -/
theorem commonDelay_asymptoticallyStable_of_interior_lambertWStrip {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ι → ℝ} {A : Matrix ι ι ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {xStar : ι → ℝ}
    (hx : IsInteriorEquilibrium r A xStar)
    (hW : ∀ ρ : ℂ, Polynomial.aeval ρ (Matrix.diagonal xStar * A).charpoly = 0 →
      ∀ m : ℤ, ∀ w : ℂ, lambertWStrip m (ρ * (δ₀ : ℂ)) w → (w / (δ₀ : ℂ)).re < 0) :
    IsEquilibriumAsymptoticallyStable r A (commonDelay ι δ₀)
      (isInteractionDelay_commonDelay hδ₀.le) xStar :=
  commonDelay_asymptoticallyStable_of_lambertWStrip hδ₀
    ((isInteriorEquilibrium_iff_add_mulVec_eq_zero hx.2).mp hx.1) hW

/-- **Common-delay nonlinear instability**: if some
eigenvalue $\rho$ of $B$ and some Lambert $W$ branch root $w$ satisfies $\mathrm{Re}(w / \delta_0) >
0$, then $x^\ast$ is not Lyapunov stable (hence not asymptotically stable). -/
theorem commonDelay_unstable_of_exists_lambertWStrip_re_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ℝ} {A : Matrix ι ι ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {xStar : ι → ℝ}
    (hr : r + A *ᵥ xStar = 0)
    (hW : ∃ ρ : ℂ, Polynomial.aeval ρ (Matrix.diagonal xStar * A).charpoly = 0 ∧
      ∃ m : ℤ, ∃ w : ℂ, lambertWStrip m (ρ * (δ₀ : ℂ)) w ∧ 0 < w.re) :
    ¬ IsEquilibriumLyapunovStable r A (commonDelay ι δ₀)
      (isInteractionDelay_commonDelay hδ₀.le) xStar :=
  not_isEquilibriumLyapunovStable_of_exists_charDet_re_pos (isInteractionDelay_commonDelay hδ₀.le)
    hr ((exists_charDet_commonDelay_re_pos_iff_lambertWStrip A hδ₀ xStar).mpr hW)

/-- Interior-equilibrium wrapper for `commonDelay_unstable_of_exists_lambertWStrip_re_pos`. -/
theorem commonDelay_unstable_of_interior_exists_lambertWStrip_re_pos {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ι → ℝ} {A : Matrix ι ι ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {xStar : ι → ℝ}
    (hx : IsInteriorEquilibrium r A xStar)
    (hW : ∃ ρ : ℂ, Polynomial.aeval ρ (Matrix.diagonal xStar * A).charpoly = 0 ∧
      ∃ m : ℤ, ∃ w : ℂ, lambertWStrip m (ρ * (δ₀ : ℂ)) w ∧ 0 < w.re) :
    ¬ IsEquilibriumLyapunovStable r A (commonDelay ι δ₀)
      (isInteractionDelay_commonDelay hδ₀.le) xStar :=
  commonDelay_unstable_of_exists_lambertWStrip_re_pos hδ₀
    ((isInteriorEquilibrium_iff_add_mulVec_eq_zero hx.2).mp hx.1) hW

end CommonDelayNonlinearBridge

/-! ### 5. Concrete Spectral Witnesses -/

section CommonDelayWitnesses

/-- Concrete stable witness: for $n = 1$, $B = [-1]$, and $\delta_0 = 1/4$, every characteristic
root has $\mathrm{Re}\,\lambda < 0$, hence every root of $w e^w = -1/4$ satisfies
$\mathrm{Re}\,w < 0$. -/
theorem witness_negOne_quarter_all_roots_re_neg :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ (-1 : ℝ))
    let xStar : Fin 1 → ℝ := fun _ ↦ 1
    (∀ lam : ℂ, charDet A (commonDelay (Fin 1) (1 / 4)) xStar lam = 0 → lam.re < 0) ∧
      (∀ w : ℂ, w * Complex.exp w = (-1 / 4 : ℂ) → w.re < 0) := by
  intro A xStar
  have hB : Matrix.diagonal xStar * A = A := by simp [xStar]
  have hchar : A.charpoly = Polynomial.X - Polynomial.C (-1 : ℝ) := by
    rw [Matrix.charpoly_diagonal]; simp
  have hroots : ∀ lam : ℂ, charDet A (commonDelay (Fin 1) (1 / 4)) xStar lam = 0 →
      lam.re < 0 := by
    intro lam hlam
    rw [charDet_commonDelay_eq_zero_iff_aeval, hB, hchar, map_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, sub_eq_zero] at hlam
    have heig : lam * Complex.exp (lam * ((1 / 4 : ℝ) : ℂ)) = (-1 : ℂ) := by simpa using hlam
    have hlam_eq : lam = -Complex.exp (-lam * ((1 / 4 : ℝ) : ℂ)) := by
      have h1 : Complex.exp (lam * ((1 / 4 : ℝ) : ℂ)) *
          Complex.exp (-lam * ((1 / 4 : ℝ) : ℂ)) = 1 := by rw [← Complex.exp_add]; simp
      calc lam = (lam * Complex.exp (lam * ((1 / 4 : ℝ) : ℂ))) *
            Complex.exp (-lam * ((1 / 4 : ℝ) : ℂ)) := by rw [mul_assoc, h1, mul_one]
        _ = -Complex.exp (-lam * ((1 / 4 : ℝ) : ℂ)) := by rw [heig]; ring
    by_contra hge; push Not at hge
    have hnorm : ‖lam‖ ≤ 1 := by
      rw [hlam_eq, norm_neg, Complex.norm_exp, Real.exp_le_one_iff]
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      linarith
    have him : |lam.im / 4| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [(Complex.abs_im_le_norm lam).trans hnorm]
    have hcos : 0 < Real.cos (-lam.im / 4) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [abs_le.mp him, Real.pi_gt_three],
       by linarith [abs_le.mp him, Real.pi_gt_three]⟩
    have hre : lam.re = -Real.exp (-lam.re / 4) * Real.cos (-lam.im / 4) := by
      calc lam.re = (-Complex.exp (-lam * ((1 / 4 : ℝ) : ℂ))).re := congrArg Complex.re hlam_eq
        _ = -Real.exp (-lam.re / 4) * Real.cos (-lam.im / 4) := by
            simp only [Complex.neg_re, Complex.exp_re, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, mul_zero, sub_zero, Complex.mul_im, Complex.neg_im]
            ring_nf
    linarith [mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.exp_pos (-lam.re / 4))) hcos]
  refine ⟨hroots, fun w hw ↦ ?_⟩
  have hcrit := (forall_charDet_commonDelay_re_neg_iff_lambertW_re_neg A
    (by norm_num : (0 : ℝ) < 1 / 4) xStar).mp hroots (-1 : ℂ) (by
      rw [hB, hchar, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; simp)
  exact hcrit w (by convert hw using 1; push_cast; ring)

/-- Concrete unstable witness: for $n = 1$, $B = [1]$, and $\delta_0 = 1$, $\lambda = W_0(1) > 0$
is a positive real characteristic root. -/
theorem witness_posOne_one_exists_re_pos :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ (1 : ℝ))
    let xStar : Fin 1 → ℝ := fun _ ↦ 1
    ∃ lam : ℂ, charDet A (commonDelay (Fin 1) 1) xStar lam = 0 ∧ 0 < lam.re := by
  intro A xStar
  have hρ : Polynomial.aeval (1 : ℝ) (Matrix.diagonal xStar * A).charpoly = 0 := by
    have hB : Matrix.diagonal xStar * A = A := by simp [xStar]
    rw [hB, Matrix.charpoly_diagonal]; simp
  exact ⟨(Real.lambertW 1 : ℂ), by
    simpa using charDet_commonDelay_lambertW_eq_zero A zero_lt_one xStar hρ
      (by linarith [Real.exp_pos (-1)]), Real.lambertW_one_pos⟩

end CommonDelayWitnesses

end Papers.arxiv_2606_20685
