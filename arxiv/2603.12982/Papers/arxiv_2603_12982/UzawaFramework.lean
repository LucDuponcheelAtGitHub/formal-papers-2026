module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pablo Herrera, Jamie M. Taylor, Carlos Uriarte,
Ignacio Muga, David Pardo, and Kristoffer G. van der Zee, "RUNNs: Ritz-Uzawa Neural Networks for
Solving Variational Problems", arXiv:2603.12982 (v2), https://arxiv.org/abs/2603.12982.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Basic
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# Abstract Ritz–Uzawa Framework: Well-Posedness and Contraction Analysis

Continuous Hilbert-space framework for Ritz–Uzawa Neural Networks (`arXiv:2603.12982v2`,
Sections 2.1–2.3): Babuška–Nečas trial/test operators $B$ and $B'$ and equality of optimal
inf–sup constants, residual and correction Riesz representatives and three-way convergence
equivalence, and contraction and optimal step size of $I - \rho B' B$ (including single-step
convergence under the graph inner product).

## Main declarations

- `Papers.arxiv_2603_12982.trialToTestOp`, `Papers.arxiv_2603_12982.testToTrialOp`,
  `Papers.arxiv_2603_12982.trialToTestEquiv`, `Papers.arxiv_2603_12982.variationalSol`,
  `Papers.arxiv_2603_12982.existsUnique_variationalSol`,
  `Papers.arxiv_2603_12982.infSupConstant_eq_inv_norm_symm`,
  `Papers.arxiv_2603_12982.infSupConstant_eq_flip_infSupConstant`.
- `Papers.arxiv_2603_12982.residualRep`, `Papers.arxiv_2603_12982.correctionRep`,
  `Papers.arxiv_2603_12982.tendsto_uzawa_tfae`, `Papers.arxiv_2603_12982.uzawaIter`,
  `Papers.arxiv_2603_12982.uzawaIter_eq_add_sum`.
- `Papers.arxiv_2603_12982.uzawaErrorOp`, `Papers.arxiv_2603_12982.optimalUzawaStep`,
  `Papers.arxiv_2603_12982.norm_uzawaErrorOp_eq_max`,
  `Papers.arxiv_2603_12982.norm_uzawaErrorOp_lt_one`,
  `Papers.arxiv_2603_12982.tendsto_uzawaIter`,
  `Papers.arxiv_2603_12982.norm_uzawaErrorOp_optimalUzawaStep`,
  `Papers.arxiv_2603_12982.norm_uzawaErrorOp_optimalUzawaStep_lt_of_ne`,
  `Papers.arxiv_2603_12982.uzawaIter_one_one_of_graph_inner`.

## Source correspondence

- `main.tex` (`arXiv:2603.12982v2`, Sections 2.1–2.3, lines 81–222):
  - Section 2.1 (`\eqref{eq:variational_form_problem}`–`\eqref{eq:dual_inf-sup}`):
    `trialToTestOp`, `testToTrialOp`, `trialToTestEquiv`, `variationalSol`,
    `existsUnique_variationalSol`, `infSupConstant_eq_inv_norm_symm`,
    `infSupConstant_eq_flip_infSupConstant`, `infSupConstant_mul_norm_le_and_le_norm`.
  - Section 2.2 (`\eqref{eq:residual}`, `\eqref{eq:delta}`,
    `\eqref{eq:uzawa}`): `residualRep`, `existsUnique_residualRep`,
    `residualRep_eq_trialToTestOp_sub`, `correctionRep`, `existsUnique_correctionRep`,
    `correctionRep_residualRep_eq`, `norm_residualRep_le`, `norm_correctionRep_le`,
    `norm_sub_variationalSol_le_residualRep`, `norm_residualRep_le_correctionRep`,
    `norm_sub_variationalSol_le_correctionRep`, `tendsto_uzawa_tfae`, `uzawaIter`,
    `uzawaIter_eq_add_sum`, `uzawaIter_succ_eq_add_smul_sum`.
  - Section 2.3 (`\eqref{eq:contraction}`, `\eqref{Uzawa_iterative}`): `uzawaErrorOp`,
    `isSymmetric_uzawaErrorOp`, `rayleighQuotient_uzawaErrorOp`,
    `variationalSol_sub_uzawaIter_succ`, `variationalSol_sub_uzawaIter`, `optimalUzawaStep`,
    `norm_uzawaErrorOp_eq_max`, `norm_uzawaErrorOp_of_ge`, `norm_uzawaErrorOp_of_le`,
    `norm_uzawaErrorOp_lt_one`, `tendsto_uzawaIter`, `norm_uzawaErrorOp_optimalUzawaStep`,
    `norm_uzawaErrorOp_optimalUzawaStep_le`, `norm_uzawaErrorOp_optimalUzawaStep_lt_of_ne`,
    `adjoint_linearIsometryEquiv`, `uzawaErrorOp_linearIsometryEquiv`,
    `optimalUzawaStep_linearIsometryEquiv`, `uzawaErrorOp_linearIsometryEquiv_one`,
    `variationalSol_sub_uzawaIter_succ_of_graph_inner`, `uzawaIter_one_one_of_graph_inner`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2603_12982

/-! ### 1. Model Problem and Babuška–Nečas Operators -/

section PreHilbertModel

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A test-space inf–sup condition on `b.flip` implies adjoint nondegeneracy of `b`. -/
theorem isAdjointNondegenerate_of_flip_satisfiesInfSupWith {b : U →L[ℝ] V →L[ℝ] ℝ} {γ₂ : ℝ}
    (hγ₂ : b.flip.SatisfiesInfSupWith γ₂) : b.IsAdjointNondegenerate :=
  b.isAdjointNondegenerate_iff_ker_flip_eq_bot.mpr hγ₂.ker_eq_bot

/-- Two-sided dual-norm bounds `b.infSupConstant * ‖u‖ ≤ ‖b u‖` and `‖b u‖ ≤ ‖b‖ * ‖u‖`. -/
theorem infSupConstant_mul_norm_le_and_le_norm (b : U →L[ℝ] V →L[ℝ] ℝ) (u : U) :
    b.infSupConstant * ‖u‖ ≤ ‖b u‖ ∧ ‖b u‖ ≤ ‖b‖ * ‖u‖ :=
  ⟨b.infSupConstant_mul_norm_le u, b.le_opNorm u⟩

section CompleteTest

variable [CompleteSpace V]

/-- The trial-to-test operator $B : \mathbb{U} \to \mathbb{V}$ inherited from a continuous bilinear
form $b : \mathbb{U} \times \mathbb{V} \to \mathbb{R}$ via $(Bu, v)_{\mathbb{V}} = b(u, v)$. -/
def trialToTestOp (b : U →L[ℝ] V →L[ℝ] ℝ) : U →L[ℝ] V :=
  (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp b

lemma trialToTestOp_def (b : U →L[ℝ] V →L[ℝ] ℝ) :
    trialToTestOp b =
      (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp b :=
  rfl
lemma trialToTestOp_apply (b : U →L[ℝ] V →L[ℝ] ℝ) (u : U) :
    trialToTestOp b u = (InnerProductSpace.toDual ℝ V).symm (b u) := rfl
@[simp, grind =] lemma inner_trialToTestOp_left (b : U →L[ℝ] V →L[ℝ] ℝ) (u : U) (v : V) :
    ⟪trialToTestOp b u, v⟫_ℝ = b u v := by
  change ⟪(InnerProductSpace.toDual ℝ V).symm (b u), v⟫_ℝ = b u v
  exact InnerProductSpace.toDual_symm_apply
@[simp, grind =] lemma inner_trialToTestOp_right (b : U →L[ℝ] V →L[ℝ] ℝ) (v : V) (u : U) :
    ⟪v, trialToTestOp b u⟫_ℝ = b u v := by rw [real_inner_comm, inner_trialToTestOp_left]
@[simp, grind =] lemma norm_trialToTestOp_apply (b : U →L[ℝ] V →L[ℝ] ℝ) (u : U) :
    ‖trialToTestOp b u‖ = ‖b u‖ := (InnerProductSpace.toDual ℝ V).symm.norm_map (b u)
@[simp, grind =] lemma norm_trialToTestOp (b : U →L[ℝ] V →L[ℝ] ℝ) : ‖trialToTestOp b‖ = ‖b‖ := by
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg b) fun u ↦ by
      rw [norm_trialToTestOp_apply]; exact b.le_opNorm u)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ by
      rw [← norm_trialToTestOp_apply]; exact (trialToTestOp b).le_opNorm u)

end CompleteTest
end PreHilbertModel

section HilbertModel

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The test-to-trial operator $B' : \mathbb{V} \to \mathbb{U}$ defined as the Hilbert adjoint of
`trialToTestOp b`, satisfying $(u, B'v)_{\mathbb{U}} = b(u, v)$. -/
def testToTrialOp (b : U →L[ℝ] V →L[ℝ] ℝ) : V →L[ℝ] U :=
  ContinuousLinearMap.adjoint (trialToTestOp b)

lemma testToTrialOp_def (b : U →L[ℝ] V →L[ℝ] ℝ) :
    testToTrialOp b = ContinuousLinearMap.adjoint (trialToTestOp b) := rfl

@[simp, grind =]
lemma inner_testToTrialOp_right (b : U →L[ℝ] V →L[ℝ] ℝ) (u : U) (v : V) :
    ⟪u, testToTrialOp b v⟫_ℝ = b u v := by
  rw [testToTrialOp_def, ContinuousLinearMap.adjoint_inner_right, inner_trialToTestOp_left]

@[simp, grind =]
lemma inner_testToTrialOp_left (b : U →L[ℝ] V →L[ℝ] ℝ) (v : V) (u : U) :
    ⟪testToTrialOp b v, u⟫_ℝ = b u v := by
  rw [real_inner_comm, inner_testToTrialOp_right]

/-- The test-to-trial operator coincides with the Riesz representation of `b.flip`. -/
theorem testToTrialOp_eq_toDual_symm_flip (b : U →L[ℝ] V →L[ℝ] ℝ) :
    testToTrialOp b =
      (InnerProductSpace.toDual ℝ U).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        b.flip := by
  ext v
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [inner_testToTrialOp_left]
  change b u v = ⟪(InnerProductSpace.toDual ℝ U).symm (b.flip v), u⟫_ℝ
  rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.flip_apply]

/-- The test-to-trial operator of `b` equals `trialToTestOp b.flip`. -/
theorem testToTrialOp_eq_trialToTestOp_flip (b : U →L[ℝ] V →L[ℝ] ℝ) :
    testToTrialOp b = trialToTestOp b.flip :=
  testToTrialOp_eq_toDual_symm_flip b

@[simp, grind =]
lemma norm_testToTrialOp_apply (b : U →L[ℝ] V →L[ℝ] ℝ) (v : V) :
    ‖testToTrialOp b v‖ = ‖b.flip v‖ := by
  rw [testToTrialOp_eq_trialToTestOp_flip, norm_trialToTestOp_apply]

@[simp, grind =]
lemma norm_testToTrialOp (b : U →L[ℝ] V →L[ℝ] ℝ) : ‖testToTrialOp b‖ = ‖b‖ := by
  rw [testToTrialOp_def, LinearIsometryEquiv.norm_map, norm_trialToTestOp]

/-- Under trial and test inf–sup conditions, `trialToTestOp b` upgrades to a continuous linear
equivalence `U ≃L[ℝ] V`. -/
def trialToTestEquiv (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂) : U ≃L[ℝ] V :=
  (b.necasBabuskaEquiv hγ₁ (isAdjointNondegenerate_of_flip_satisfiesInfSupWith hγ₂)).trans
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv

lemma trialToTestEquiv_def (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂) :
    trialToTestEquiv b hγ₁ hγ₂ =
      (b.necasBabuskaEquiv hγ₁ (isAdjointNondegenerate_of_flip_satisfiesInfSupWith hγ₂)).trans
        (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv := rfl

@[simp, grind =]
lemma trialToTestEquiv_apply (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂) (u : U) :
    trialToTestEquiv b hγ₁ hγ₂ u = trialToTestOp b u := by
  simp [trialToTestEquiv_def, trialToTestOp_def]

@[simp]
lemma trialToTestEquiv_toContinuousLinearMap (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂) :
    (trialToTestEquiv b hγ₁ hγ₂).toContinuousLinearMap = trialToTestOp b := by
  ext u; exact trialToTestEquiv_apply b hγ₁ hγ₂ u

/-- The unique solution $u^* \in \mathbb{U}$ of $b(u^*, v) = \ell(v)$ for all $v \in \mathbb{V}$
under trial and test inf–sup conditions. -/
def variationalSol (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂)
    (ℓ : StrongDual ℝ V) : U :=
  (b.necasBabuskaEquiv hγ₁ (isAdjointNondegenerate_of_flip_satisfiesInfSupWith hγ₂)).symm ℓ

lemma variationalSol_def (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂) (ℓ : StrongDual ℝ V) :
    variationalSol b hγ₁ hγ₂ ℓ =
      (b.necasBabuskaEquiv hγ₁ (isAdjointNondegenerate_of_flip_satisfiesInfSupWith hγ₂)).symm ℓ :=
  rfl

@[simp, grind =]
lemma apply_variationalSol (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂)
    (ℓ : StrongDual ℝ V) (v : V) :
    b (variationalSol b hγ₁ hγ₂ ℓ) v = ℓ v :=
  b.apply_necasBabuskaEquiv_symm hγ₁ (isAdjointNondegenerate_of_flip_satisfiesInfSupWith hγ₂) ℓ v

/-- Any vector solving $b(u, v) = \ell(v)$ for all $v \in \mathbb{V}$ equals `variationalSol`. -/
theorem eq_variationalSol (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂)
    {ℓ : StrongDual ℝ V} {u : U} (hu : ∀ v : V, b u v = ℓ v) :
    u = variationalSol b hγ₁ hγ₂ ℓ :=
  b.eq_necasBabuskaEquiv_symm hγ₁ (isAdjointNondegenerate_of_flip_satisfiesInfSupWith hγ₂) hu

/-- Existence and uniqueness of the solution to $b(u, v) = \ell(v)$ for all $v \in \mathbb{V}$
under trial and test inf–sup stability. -/
theorem existsUnique_variationalSol (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂) (ℓ : StrongDual ℝ V) :
    ∃! u : U, ∀ v : V, b u v = ℓ v :=
  ⟨variationalSol b hγ₁ hγ₂ ℓ, apply_variationalSol b hγ₁ hγ₂ ℓ,
    fun _ hu ↦ eq_variationalSol b hγ₁ hγ₂ hu⟩

/-- On a nontrivial trial space `U`, `b.infSupConstant` equals the reciprocal operator norm
`‖(trialToTestEquiv b hγ₁ hγ₂).symm.toContinuousLinearMap‖⁻¹`. -/
theorem infSupConstant_eq_inv_norm_symm [Nontrivial U] (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂) :
    b.infSupConstant = ‖(trialToTestEquiv b hγ₁ hγ₂).symm.toContinuousLinearMap‖⁻¹ := by
  let E := trialToTestEquiv b hγ₁ hγ₂
  have hSpos : 0 < ‖E.symm.toContinuousLinearMap‖ := by
    obtain ⟨u₀, hu₀⟩ := exists_ne (0 : U)
    have hle : ‖u₀‖ ≤ ‖E.symm.toContinuousLinearMap‖ * ‖E u₀‖ := by
      simpa using E.symm.toContinuousLinearMap.le_opNorm (E u₀)
    by_contra hnp
    rw [le_antisymm (not_lt.mp hnp) (norm_nonneg _), zero_mul] at hle
    exact hu₀ (norm_le_zero_iff.mp hle)
  have hγpos : 0 < b.infSupConstant :=
    lt_of_lt_of_le hγ₁.pos (b.satisfiesInfSupWith_iff_le_infSupConstant.mp hγ₁).2
  refine le_antisymm ((le_inv_comm₀ hγpos hSpos).mpr ?_) (b.le_infSupConstant_iff.mpr fun u ↦ ?_)
  · refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hγpos.le) fun v ↦ ?_
    rw [le_inv_mul_iff₀ hγpos]
    have hbv : ‖b (E.symm v)‖ = ‖v‖ := by
      rw [← norm_trialToTestOp_apply, ← trialToTestEquiv_apply b hγ₁ hγ₂]; simp [E]
    simpa [hbv] using b.infSupConstant_mul_norm_le (E.symm v)
  · rw [inv_mul_le_iff₀ hSpos]
    calc ‖u‖ = ‖E.symm.toContinuousLinearMap (E u)‖ := by simp
      _ ≤ ‖E.symm.toContinuousLinearMap‖ * ‖E u‖ := E.symm.toContinuousLinearMap.le_opNorm (E u)
      _ = ‖E.symm.toContinuousLinearMap‖ * ‖b u‖ := by
          rw [trialToTestEquiv_apply, norm_trialToTestOp_apply]

/-- Equality of optimal trial and test inf–sup constants on real Hilbert spaces: when both `b` and
`b.flip` satisfy inf–sup conditions, `b.infSupConstant = b.flip.infSupConstant`. -/
theorem infSupConstant_eq_flip_infSupConstant (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂) :
    b.infSupConstant = b.flip.infSupConstant := by
  let E₁ := trialToTestEquiv b hγ₁ hγ₂
  have hbflip : b.flip.flip = b := by ext u v; rfl
  have hγ₁' : b.flip.flip.SatisfiesInfSupWith γ₁ := hbflip.symm ▸ hγ₁
  let E₂ := trialToTestEquiv b.flip hγ₂ hγ₁'
  by_cases hU : Nontrivial U
  · have : Nontrivial V := E₁.injective.nontrivial
    rw [infSupConstant_eq_inv_norm_symm b hγ₁ hγ₂, infSupConstant_eq_inv_norm_symm b.flip hγ₂ hγ₁']
    congr 1
    have hadj : ContinuousLinearMap.adjoint E₁.symm.toContinuousLinearMap =
        E₂.symm.toContinuousLinearMap := by
      have hcomp : E₂.toContinuousLinearMap.comp
          (ContinuousLinearMap.adjoint E₁.symm.toContinuousLinearMap) = .id ℝ U := by
        have hE₂ : E₂.toContinuousLinearMap =
            ContinuousLinearMap.adjoint E₁.toContinuousLinearMap := by
          rw [trialToTestEquiv_toContinuousLinearMap, trialToTestEquiv_toContinuousLinearMap,
            ← testToTrialOp_eq_trialToTestOp_flip, testToTrialOp_def]
        have hid : E₁.symm.toContinuousLinearMap.comp E₁.toContinuousLinearMap = .id ℝ U := by
          ext u; simp
        rw [hE₂, ← ContinuousLinearMap.adjoint_comp, hid, ContinuousLinearMap.adjoint_id]
      ext u; apply E₂.injective
      calc E₂ (ContinuousLinearMap.adjoint E₁.symm.toContinuousLinearMap u)
          = (E₂.toContinuousLinearMap.comp
              (ContinuousLinearMap.adjoint E₁.symm.toContinuousLinearMap)) u := rfl
        _ = u := by rw [hcomp]; rfl
        _ = E₂ (E₂.symm u) := (E₂.apply_symm_apply u).symm
    rw [← hadj, LinearIsometryEquiv.norm_map]
  · rw [not_nontrivial_iff_subsingleton] at hU
    have : Subsingleton V := E₁.symm.injective.subsingleton
    rw [b.infSupConstant_of_subsingleton, b.flip.infSupConstant_of_subsingleton]

end HilbertModel

/-! ### 2. Residual and Correction Representatives, Convergence Equivalence, and Exact Uzawa -/

section ResidualDef

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The residual Riesz representative $r(u) \in \mathbb{V}$ of $\ell - b(u, \cdot)$, satisfying
$(r(u), v)_{\mathbb{V}} = \ell(v) - b(u, v)$ for all $v \in \mathbb{V}$. -/
def residualRep (b : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (u : U) : V :=
  (InnerProductSpace.toDual ℝ V).symm (ℓ - b u)

lemma residualRep_def (b : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (u : U) :
    residualRep b ℓ u = (InnerProductSpace.toDual ℝ V).symm (ℓ - b u) := rfl

@[simp, grind =]
lemma inner_residualRep_left (b : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (u : U) (v : V) :
    ⟪residualRep b ℓ u, v⟫_ℝ = ℓ v - b u v := by
  change ⟪(InnerProductSpace.toDual ℝ V).symm (ℓ - b u), v⟫_ℝ = (ℓ - b u) v
  exact InnerProductSpace.toDual_symm_apply

@[simp, grind =]
lemma inner_residualRep_right (b : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (u : U) (v : V) :
    ⟪v, residualRep b ℓ u⟫_ℝ = ℓ v - b u v := by
  rw [real_inner_comm, inner_residualRep_left]

@[simp, grind =]
lemma norm_residualRep (b : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (u : U) :
    ‖residualRep b ℓ u‖ = ‖ℓ - b u‖ :=
  (InnerProductSpace.toDual ℝ V).symm.norm_map (ℓ - b u)

/-- Uniqueness of the residual representative solving $(r, v)_{\mathbb{V}} = \ell(v) - b(u, v)$
for all $v \in \mathbb{V}$. -/
theorem eq_residualRep (b : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (u : U) {r : V}
    (hr : ∀ v : V, ⟪r, v⟫_ℝ = ℓ v - b u v) : r = residualRep b ℓ u :=
  ext_inner_right ℝ fun v ↦ by rw [hr v, inner_residualRep_left]

/-- Existence and uniqueness of $r \in \mathbb{V}$ solving
$(r, v)_{\mathbb{V}} = \ell(v) - b(u, v)$ for all $v \in \mathbb{V}$. -/
theorem existsUnique_residualRep (b : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (u : U) :
    ∃! r : V, ∀ v : V, ⟪r, v⟫_ℝ = ℓ v - b u v :=
  ⟨residualRep b ℓ u, inner_residualRep_left b ℓ u, fun _ hr ↦ eq_residualRep b ℓ u hr⟩

end ResidualDef

section UzawaMethod

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Operator representation of the residual: $r(u) = B(u^* - u)$. -/
theorem residualRep_eq_trialToTestOp_sub (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂)
    (ℓ : StrongDual ℝ V) (u : U) :
    residualRep b ℓ u = trialToTestOp b (variationalSol b hγ₁ hγ₂ ℓ - u) :=
  ext_inner_right ℝ fun v ↦ by
    rw [inner_residualRep_left, inner_trialToTestOp_left, map_sub, sub_apply, apply_variationalSol]

@[simp]
lemma residualRep_variationalSol (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂) (ℓ : StrongDual ℝ V) :
    residualRep b ℓ (variationalSol b hγ₁ hγ₂ ℓ) = 0 := by
  rw [residualRep_eq_trialToTestOp_sub b hγ₁ hγ₂, sub_self, map_zero]

/-- The trial-space correction representative $\delta(r) \in \mathbb{U}$ solving
$(\delta(r), w)_{\mathbb{U}} = b(w, r)$ for all $w \in \mathbb{U}$. -/
def correctionRep (b : U →L[ℝ] V →L[ℝ] ℝ) (r : V) : U := testToTrialOp b r
lemma correctionRep_def (b : U →L[ℝ] V →L[ℝ] ℝ) (r : V) :
    correctionRep b r = testToTrialOp b r := rfl
@[simp, grind =] lemma inner_correctionRep_left (b : U →L[ℝ] V →L[ℝ] ℝ) (r : V) (w : U) :
    ⟪correctionRep b r, w⟫_ℝ = b w r := inner_testToTrialOp_left b r w
@[simp, grind =] lemma inner_correctionRep_right (b : U →L[ℝ] V →L[ℝ] ℝ) (w : U) (r : V) :
    ⟪w, correctionRep b r⟫_ℝ = b w r := inner_testToTrialOp_right b w r
@[simp] lemma correctionRep_zero (b : U →L[ℝ] V →L[ℝ] ℝ) : correctionRep b 0 = 0 :=
  map_zero (testToTrialOp b)
@[simp, grind =] lemma norm_correctionRep (b : U →L[ℝ] V →L[ℝ] ℝ) (r : V) :
    ‖correctionRep b r‖ = ‖b.flip r‖ := norm_testToTrialOp_apply b r

/-- Uniqueness of the correction representative solving $(\delta, w)_{\mathbb{U}} = b(w, r)$ for
all $w \in \mathbb{U}$. -/
theorem eq_correctionRep (b : U →L[ℝ] V →L[ℝ] ℝ) (r : V) {δ : U}
    (hδ : ∀ w : U, ⟪δ, w⟫_ℝ = b w r) : δ = correctionRep b r :=
  ext_inner_right ℝ fun w ↦ by rw [hδ w, inner_correctionRep_left]

/-- Existence and uniqueness of $\delta \in \mathbb{U}$ solving
$(\delta, w)_{\mathbb{U}} = b(w, r)$ for all $w \in \mathbb{U}$. -/
theorem existsUnique_correctionRep (b : U →L[ℝ] V →L[ℝ] ℝ) (r : V) :
    ∃! δ : U, ∀ w : U, ⟪δ, w⟫_ℝ = b w r :=
  ⟨correctionRep b r, inner_correctionRep_left b r, fun _ hδ ↦ eq_correctionRep b r hδ⟩

/-- Operator representation of the composite correction: $\delta(r(u)) = B' B (u^* - u)$. -/
theorem correctionRep_residualRep_eq (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂)
    (ℓ : StrongDual ℝ V) (u : U) :
    correctionRep b (residualRep b ℓ u) =
      testToTrialOp b (trialToTestOp b (variationalSol b hγ₁ hγ₂ ℓ - u)) := by
  rw [correctionRep_def, residualRep_eq_trialToTestOp_sub b hγ₁ hγ₂ ℓ u]

/-- Continuity bound $\|r(u)\|_{\mathbb{V}} \le \|b\| \|u^* - u\|_{\mathbb{U}}$. -/
theorem norm_residualRep_le (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂)
    (ℓ : StrongDual ℝ V) (u : U) :
    ‖residualRep b ℓ u‖ ≤ ‖b‖ * ‖variationalSol b hγ₁ hγ₂ ℓ - u‖ := by
  rw [residualRep_eq_trialToTestOp_sub b hγ₁ hγ₂ ℓ u]
  simpa only [norm_trialToTestOp] using
    (trialToTestOp b).le_opNorm (variationalSol b hγ₁ hγ₂ ℓ - u)

/-- Continuity bound $\|\delta(r)\|_{\mathbb{U}} \le \|b\| \|r\|_{\mathbb{V}}$. -/
theorem norm_correctionRep_le (b : U →L[ℝ] V →L[ℝ] ℝ) (r : V) :
    ‖correctionRep b r‖ ≤ ‖b‖ * ‖r‖ := by
  rw [correctionRep_def]
  simpa only [norm_testToTrialOp] using (testToTrialOp b).le_opNorm r

/-- Trial inf–sup error bound $\|u^* - u\|_{\mathbb{U}} \le \gamma_1^{-1} \|r(u)\|_{\mathbb{V}}$. -/
theorem norm_sub_variationalSol_le_residualRep (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂)
    (ℓ : StrongDual ℝ V) (u : U) :
    ‖variationalSol b hγ₁ hγ₂ ℓ - u‖ ≤ γ₁⁻¹ * ‖residualRep b ℓ u‖ := by
  rw [residualRep_eq_trialToTestOp_sub b hγ₁ hγ₂ ℓ u, norm_trialToTestOp_apply,
    le_inv_mul_iff₀ hγ₁.pos]
  exact hγ₁.mul_norm_le _

/-- Test inf–sup bound $\|r\|_{\mathbb{V}} \le \gamma_2^{-1} \|\delta(r)\|_{\mathbb{U}}$. -/
theorem norm_le_correctionRep (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₂ : ℝ}
    (hγ₂ : b.flip.SatisfiesInfSupWith γ₂) (r : V) :
    ‖r‖ ≤ γ₂⁻¹ * ‖correctionRep b r‖ := by
  rw [norm_correctionRep, le_inv_mul_iff₀ hγ₂.pos]
  exact hγ₂.mul_norm_le r

/-- Test inf–sup bound $\|r(u)\|_{\mathbb{V}} \le \gamma_2^{-1} \|\delta(r(u))\|_{\mathbb{U}}$. -/
theorem norm_residualRep_le_correctionRep (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₂ : ℝ}
    (hγ₂ : b.flip.SatisfiesInfSupWith γ₂) (ℓ : StrongDual ℝ V) (u : U) :
    ‖residualRep b ℓ u‖ ≤ γ₂⁻¹ * ‖correctionRep b (residualRep b ℓ u)‖ :=
  norm_le_correctionRep b hγ₂ (residualRep b ℓ u)

/-- Composite inf–sup error bound
$\|u^* - u\|_{\mathbb{U}} \le \gamma_1^{-1} (\gamma_2^{-1} \|\delta(r(u))\|_{\mathbb{U}})$. -/
theorem norm_sub_variationalSol_le_correctionRep (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂)
    (ℓ : StrongDual ℝ V) (u : U) :
    ‖variationalSol b hγ₁ hγ₂ ℓ - u‖ ≤
      γ₁⁻¹ * (γ₂⁻¹ * ‖correctionRep b (residualRep b ℓ u)‖) :=
  (norm_sub_variationalSol_le_residualRep b hγ₁ hγ₂ ℓ u).trans
    (mul_le_mul_of_nonneg_left (norm_residualRep_le_correctionRep b hγ₂ ℓ u)
      (inv_nonneg.mpr hγ₁.pos.le))

/-- Sharp composite error bound in terms of the optimal inf–sup constant $\gamma = \beta(b)$:
$\|u^* - u\|_{\mathbb{U}} \le \gamma^{-2} \|\delta(r(u))\|_{\mathbb{U}}$. -/
theorem norm_sub_variationalSol_le_correctionRep_infSupConstant (b : U →L[ℝ] V →L[ℝ] ℝ)
    {γ₁ γ₂ : ℝ} (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂)
    (ℓ : StrongDual ℝ V) (u : U) :
    ‖variationalSol b hγ₁ hγ₂ ℓ - u‖ ≤
      (b.infSupConstant ^ 2)⁻¹ * ‖correctionRep b (residualRep b ℓ u)‖ := by
  by_cases hU : Nontrivial U
  · have hpos : 0 < b.infSupConstant :=
      lt_of_lt_of_le hγ₁.pos (b.satisfiesInfSupWith_iff_le_infSupConstant.mp hγ₁).2
    have hopt₁ : b.SatisfiesInfSupWith b.infSupConstant := b.satisfiesInfSupWith_infSupConstant hpos
    have hpos₂ : 0 < b.flip.infSupConstant := by
      rwa [← infSupConstant_eq_flip_infSupConstant b hγ₁ hγ₂]
    have hopt₂ : b.flip.SatisfiesInfSupWith b.infSupConstant := by
      rw [infSupConstant_eq_flip_infSupConstant b hγ₁ hγ₂]
      exact b.flip.satisfiesInfSupWith_infSupConstant hpos₂
    have heq : variationalSol b hγ₁ hγ₂ ℓ = variationalSol b hopt₁ hopt₂ ℓ :=
      eq_variationalSol b hopt₁ hopt₂ (apply_variationalSol b hγ₁ hγ₂ ℓ)
    rw [heq]
    exact (norm_sub_variationalSol_le_correctionRep b hopt₁ hopt₂ ℓ u).trans_eq (by ring)
  · rw [not_nontrivial_iff_subsingleton] at hU
    rw [Subsingleton.elim (variationalSol b hγ₁ hγ₂ ℓ - u) 0, norm_zero,
      b.infSupConstant_of_subsingleton]
    simp

/-- Three-way equivalence of primal convergence $u^k \to u^*$, residual convergence $r(u^k) \to 0$,
and correction convergence $\delta(r(u^k)) \to 0$. -/
theorem tendsto_uzawa_tfae (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂)
    (ℓ : StrongDual ℝ V) (u : ℕ → U) :
    List.TFAE
      [Tendsto u atTop (𝓝 (variationalSol b hγ₁ hγ₂ ℓ)),
       Tendsto (fun k ↦ residualRep b ℓ (u k)) atTop (𝓝 0),
       Tendsto (fun k ↦ correctionRep b (residualRep b ℓ (u k))) atTop (𝓝 0)] := by
  tfae_have 1 → 2 := fun hu ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsub : Tendsto (fun k ↦ ‖variationalSol b hγ₁ hγ₂ ℓ - u k‖) atTop (𝓝 0) := by
      simpa only [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp hu
    have hg : Tendsto (fun k ↦ ‖b‖ * ‖variationalSol b hγ₁ hγ₂ ℓ - u k‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hsub.const_mul ‖b‖
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ norm_residualRep_le b hγ₁ hγ₂ ℓ (u k)) hg
  tfae_have 2 → 3 := fun hr ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hg : Tendsto (fun k ↦ ‖b‖ * ‖residualRep b ℓ (u k)‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.mp hr).const_mul ‖b‖
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ norm_correctionRep_le b (residualRep b ℓ (u k))) hg
  tfae_have 3 → 1 := fun hδ ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hg : Tendsto (fun k ↦ γ₁⁻¹ * (γ₂⁻¹ * ‖correctionRep b (residualRep b ℓ (u k))‖))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ((tendsto_zero_iff_norm_tendsto_zero.mp hδ).const_mul γ₂⁻¹).const_mul γ₁⁻¹
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (norm_sub_rev (u k) _).trans_le
        (norm_sub_variationalSol_le_correctionRep b hγ₁ hγ₂ ℓ (u k))) hg
  tfae_finish

/-- Equivalence between primal convergence $u^k \to u^*$ and residual convergence $r(u^k) \to 0$. -/
theorem tendsto_variationalSol_iff_tendsto_residualRep (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂)
    (ℓ : StrongDual ℝ V) (u : ℕ → U) :
    Tendsto u atTop (𝓝 (variationalSol b hγ₁ hγ₂ ℓ)) ↔
      Tendsto (fun k ↦ residualRep b ℓ (u k)) atTop (𝓝 0) :=
  tendsto_uzawa_tfae b hγ₁ hγ₂ ℓ u _ (.head _) _ (.tail _ (.head _))

/-- Equivalence between primal convergence $u^k \to u^*$ and correction convergence
$\delta(r(u^k)) \to 0$. -/
theorem tendsto_variationalSol_iff_tendsto_correctionRep (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂)
    (ℓ : StrongDual ℝ V) (u : ℕ → U) :
    Tendsto u atTop (𝓝 (variationalSol b hγ₁ hγ₂ ℓ)) ↔
      Tendsto (fun k ↦ correctionRep b (residualRep b ℓ (u k))) atTop (𝓝 0) :=
  tendsto_uzawa_tfae b hγ₁ hγ₂ ℓ u _ (.head _) _ (.tail _ (.tail _ (.head _)))

/-- Equivalence between residual convergence $r(u^k) \to 0$ and correction convergence
$\delta(r(u^k)) \to 0$. -/
theorem tendsto_residualRep_iff_tendsto_correctionRep (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂)
    (ℓ : StrongDual ℝ V) (u : ℕ → U) :
    Tendsto (fun k ↦ residualRep b ℓ (u k)) atTop (𝓝 0) ↔
      Tendsto (fun k ↦ correctionRep b (residualRep b ℓ (u k))) atTop (𝓝 0) :=
  tendsto_uzawa_tfae b hγ₁ hγ₂ ℓ u _ (.tail _ (.head _)) _ (.tail _ (.tail _ (.head _)))

/-- The exact Uzawa iterative sequence $u^{k+1} = u^k + \rho \delta(r(u^k))$ starting from $u^0$. -/
def uzawaIter (b : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (ρ : ℝ) (u₀ : U) : ℕ → U
  | 0 => u₀
  | k + 1 => uzawaIter b ℓ ρ u₀ k + ρ • correctionRep b (residualRep b ℓ (uzawaIter b ℓ ρ u₀ k))

@[simp, grind =]
lemma uzawaIter_zero (b : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (ρ : ℝ) (u₀ : U) :
    uzawaIter b ℓ ρ u₀ 0 = u₀ := rfl

@[simp, grind =]
lemma uzawaIter_succ (b : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (ρ : ℝ) (u₀ : U) (k : ℕ) :
    uzawaIter b ℓ ρ u₀ (k + 1) =
      uzawaIter b ℓ ρ u₀ k + ρ • correctionRep b (residualRep b ℓ (uzawaIter b ℓ ρ u₀ k)) := rfl

/-- Cumulative-sum representation $u^k = u^0 + \sum_{j=0}^{k-1} \rho \delta^j$ of `uzawaIter`. -/
theorem uzawaIter_eq_add_sum (b : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (ρ : ℝ) (u₀ : U)
    (k : ℕ) :
    uzawaIter b ℓ ρ u₀ k =
      u₀ + ∑ j ∈ Finset.range k, ρ • correctionRep b (residualRep b ℓ (uzawaIter b ℓ ρ u₀ j)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [uzawaIter_succ, Finset.sum_range_succ, ← add_assoc, ← ih]

/-- Cumulative-sum representation $u^{k+1} = u^0 + \rho \sum_{j=0}^k \delta^j$ at step $k + 1$. -/
theorem uzawaIter_succ_eq_add_smul_sum (b : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (ρ : ℝ)
    (u₀ : U) (k : ℕ) :
    uzawaIter b ℓ ρ u₀ (k + 1) =
      u₀ + ρ • ∑ j ∈ Finset.range (k + 1),
        correctionRep b (residualRep b ℓ (uzawaIter b ℓ ρ u₀ j)) := by
  rw [uzawaIter_eq_add_sum, Finset.smul_sum]

end UzawaMethod

/-! ### 3. Contraction of $I - \rho B' B$, Optimal Step Size, and Graph Inner Product -/

section OptimalStepDefs

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The optimal Uzawa step size $\rho^* := 2 / (\|B\|^2 + \|B^{-1}\|^{-2})$ for a continuous
linear equivalence $B : \mathbb{U} \simeq_L \mathbb{V}$. -/
def optimalUzawaStep (B : U ≃L[ℝ] V) : ℝ :=
  2 / (‖B.toContinuousLinearMap‖ ^ 2 + ‖B.symm.toContinuousLinearMap‖⁻¹ ^ 2)

lemma optimalUzawaStep_def (B : U ≃L[ℝ] V) :
    optimalUzawaStep B =
      2 / (‖B.toContinuousLinearMap‖ ^ 2 + ‖B.symm.toContinuousLinearMap‖⁻¹ ^ 2) := rfl

private lemma opNorm_pos_of_equiv [Nontrivial U] (B : U ≃L[ℝ] V) :
    0 < ‖B.toContinuousLinearMap‖ := by
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : U)
  have hpos : 0 < ‖B.toContinuousLinearMap u₀‖ :=
    norm_pos_iff.mpr fun h0 ↦ hu₀ (B.injective (by simpa using h0))
  have hle := B.toContinuousLinearMap.le_opNorm u₀
  by_contra hnp
  rw [le_antisymm (not_lt.mp hnp) (norm_nonneg _), zero_mul] at hle
  linarith

private lemma opNorm_symm_pos_of_equiv [Nontrivial U] (B : U ≃L[ℝ] V) :
    0 < ‖B.symm.toContinuousLinearMap‖ := by
  have : Nontrivial V := B.injective.nontrivial
  exact opNorm_pos_of_equiv B.symm

private lemma inv_opNorm_symm_le_opNorm [Nontrivial U] (B : U ≃L[ℝ] V) :
    ‖B.symm.toContinuousLinearMap‖⁻¹ ≤ ‖B.toContinuousLinearMap‖ := by
  have hSpos := opNorm_symm_pos_of_equiv B
  rw [inv_le_iff_one_le_mul₀' hSpos]
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : U)
  have hle : ‖u₀‖ ≤ ‖B.symm.toContinuousLinearMap‖ * (‖B.toContinuousLinearMap‖ * ‖u₀‖) :=
    calc ‖u₀‖ = ‖B.symm.toContinuousLinearMap (B u₀)‖ := by simp
      _ ≤ ‖B.symm.toContinuousLinearMap‖ * ‖B u₀‖ := B.symm.toContinuousLinearMap.le_opNorm (B u₀)
      _ ≤ ‖B.symm.toContinuousLinearMap‖ * (‖B.toContinuousLinearMap‖ * ‖u₀‖) :=
          mul_le_mul_of_nonneg_left (B.toContinuousLinearMap.le_opNorm u₀) hSpos.le
  rw [← mul_assoc] at hle
  exact (le_mul_iff_one_le_left (norm_pos_iff.mpr hu₀)).mp hle

/-- On a nontrivial inner product space, `optimalUzawaStep B` is strictly positive. -/
theorem optimalUzawaStep_pos [Nontrivial U] (B : U ≃L[ℝ] V) : 0 < optimalUzawaStep B := by
  have := opNorm_pos_of_equiv B; have := opNorm_symm_pos_of_equiv B
  rw [optimalUzawaStep_def]; positivity

/-- On a nontrivial inner product space, `optimalUzawaStep B < 2 * ‖B‖⁻¹ ^ 2`. -/
theorem optimalUzawaStep_lt_two_mul_inv_sq [Nontrivial U] (B : U ≃L[ℝ] V) :
    optimalUzawaStep B < 2 * ‖B.toContinuousLinearMap‖⁻¹ ^ 2 := by
  have hB := opNorm_pos_of_equiv B; have hS := opNorm_symm_pos_of_equiv B
  simp only [optimalUzawaStep_def, inv_pow, ← div_eq_mul_inv]
  exact div_lt_div_of_pos_left zero_lt_two (sq_pos_of_pos hB)
    (lt_add_of_pos_right _ (inv_pos.mpr (sq_pos_of_pos hS)))

/-- For a linear isometric equivalence on a nontrivial space, `optimalUzawaStep` equals `1`. -/
theorem optimalUzawaStep_linearIsometryEquiv [Nontrivial U] (B : U ≃ₗᵢ[ℝ] V) :
    optimalUzawaStep B.toContinuousLinearEquiv = 1 := by
  have : Nontrivial V := B.injective.nontrivial
  have hB : ‖B.toContinuousLinearEquiv.toContinuousLinearMap‖ = 1 :=
    B.toLinearIsometry.norm_toContinuousLinearMap
  have hS : ‖B.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ = 1 :=
    B.symm.toLinearIsometry.norm_toContinuousLinearMap
  have hsymm : B.toContinuousLinearEquiv.symm = B.symm.toContinuousLinearEquiv := rfl
  rw [optimalUzawaStep_def, hB, hsymm, hS]; norm_num

end OptimalStepDefs

section Contraction

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The Uzawa error propagation operator $I - \rho B' B : \mathbb{U} \to \mathbb{U}$. -/
def uzawaErrorOp (B : U →L[ℝ] V) (ρ : ℝ) : U →L[ℝ] U :=
  ContinuousLinearMap.id ℝ U - ρ • (B.adjoint.comp B)

lemma uzawaErrorOp_def (B : U →L[ℝ] V) (ρ : ℝ) :
    uzawaErrorOp B ρ = ContinuousLinearMap.id ℝ U - ρ • (B.adjoint.comp B) := rfl

@[simp, grind =]
lemma uzawaErrorOp_apply (B : U →L[ℝ] V) (ρ : ℝ) (u : U) :
    uzawaErrorOp B ρ u = u - ρ • B.adjoint (B u) := rfl

@[simp]
lemma uzawaErrorOp_zero (B : U →L[ℝ] V) : uzawaErrorOp B 0 = ContinuousLinearMap.id ℝ U := by
  simp [uzawaErrorOp_def]

/-- Quadratic form identity $\langle (I - \rho B' B) u, u \rangle = \|u\|^2 - \rho \|B u\|^2$. -/
theorem inner_uzawaErrorOp_self (B : U →L[ℝ] V) (ρ : ℝ) (u : U) :
    ⟪uzawaErrorOp B ρ u, u⟫_ℝ = ‖u‖ ^ 2 - ρ * ‖B u‖ ^ 2 := by
  rw [uzawaErrorOp_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- The Uzawa error operator $I - \rho B' B$ is symmetric on $\mathbb{U}$. -/
theorem isSymmetric_uzawaErrorOp (B : U →L[ℝ] V) (ρ : ℝ) :
    (uzawaErrorOp B ρ).IsSymmetric := fun x y ↦ by
  simp only [ContinuousLinearMap.coe_coe, uzawaErrorOp_apply, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]

/-- The Uzawa error operator $I - \rho B' B$ is self-adjoint in `U →L[ℝ] U`. -/
theorem isSelfAdjoint_uzawaErrorOp (B : U →L[ℝ] V) (ρ : ℝ) :
    IsSelfAdjoint (uzawaErrorOp B ρ) :=
  (isSymmetric_uzawaErrorOp B ρ).clm_adjoint_eq

/-- Rayleigh quotient of $I - \rho B' B$ at $u \ne 0$:
$\langle (I - \rho B' B) u, u \rangle / \|u\|^2 = 1 - \rho (\|B u\|^2 / \|u\|^2)$. -/
theorem rayleighQuotient_uzawaErrorOp (B : U →L[ℝ] V) (ρ : ℝ) {u : U} (hu : u ≠ 0) :
    (uzawaErrorOp B ρ).rayleighQuotient u = 1 - ρ * (‖B u‖ ^ 2 / ‖u‖ ^ 2) := by
  have hsq : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  change RCLike.re ⟪uzawaErrorOp B ρ u, u⟫_ℝ / ‖u‖ ^ 2 = 1 - ρ * (‖B u‖ ^ 2 / ‖u‖ ^ 2)
  rw [RCLike.re_to_real, inner_uzawaErrorOp_self, sub_div, div_self hsq, mul_div_assoc]

/-- One-step error recursion $u^* - u^{k+1} = (I - \rho B' B)(u^* - u^k)$ for `uzawaIter`. -/
theorem variationalSol_sub_uzawaIter_succ (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂)
    (ℓ : StrongDual ℝ V) (ρ : ℝ) (u₀ : U) (k : ℕ) :
    variationalSol b hγ₁ hγ₂ ℓ - uzawaIter b ℓ ρ u₀ (k + 1) =
      uzawaErrorOp (trialToTestOp b) ρ (variationalSol b hγ₁ hγ₂ ℓ - uzawaIter b ℓ ρ u₀ k) := by
  rw [uzawaIter_succ, sub_add_eq_sub_sub, correctionRep_residualRep_eq b hγ₁ hγ₂,
    testToTrialOp_def, uzawaErrorOp_apply]

/-- Closed-form error propagation $u^* - u^k = (I - \rho B' B)^k (u^* - u^0)$ for `uzawaIter`. -/
theorem variationalSol_sub_uzawaIter (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂)
    (ℓ : StrongDual ℝ V) (ρ : ℝ) (u₀ : U) (k : ℕ) :
    variationalSol b hγ₁ hγ₂ ℓ - uzawaIter b ℓ ρ u₀ k =
      ((uzawaErrorOp (trialToTestOp b) ρ) ^ k) (variationalSol b hγ₁ hγ₂ ℓ - u₀) := by
  induction k with
  | zero => simp
  | succ k ih => rw [variationalSol_sub_uzawaIter_succ b hγ₁ hγ₂, ih, pow_succ']; rfl

/-- Exact operator-norm formula on a nontrivial real Hilbert space for $\rho \ge 0$:
$\|I - \rho B' B\| = \max(\rho \|B\|^2 - 1, 1 - \rho / \|B^{-1}\|^2)$. -/
theorem norm_uzawaErrorOp_eq_max [Nontrivial U] (B : U ≃L[ℝ] V) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ‖uzawaErrorOp B.toContinuousLinearMap ρ‖ =
      max (ρ * ‖B.toContinuousLinearMap‖ ^ 2 - 1)
        (1 - ρ / ‖B.symm.toContinuousLinearMap‖ ^ 2) := by
  set T := uzawaErrorOp B.toContinuousLinearMap ρ
  set M := ‖B.toContinuousLinearMap‖
  set S := ‖B.symm.toContinuousLinearMap‖
  have hMpos : 0 < M := opNorm_pos_of_equiv B
  have hSpos : 0 < S := opNorm_symm_pos_of_equiv B
  have hmsqle : S⁻¹ ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr hSpos.le) (inv_opNorm_symm_le_opNorm B) 2
  have hdiv_eq : ρ / S ^ 2 = ρ * S⁻¹ ^ 2 := by rw [inv_pow, div_eq_mul_inv]
  have hmax_nonneg : 0 ≤ max (ρ * M ^ 2 - 1) (1 - ρ / S ^ 2) := by
    by_contra hlt; push Not at hlt
    have h1 : ρ * M ^ 2 - 1 < 0 := lt_of_le_of_lt (le_max_left _ _) hlt
    have h2 : 1 - ρ * S⁻¹ ^ 2 < 0 := hdiv_eq ▸ lt_of_le_of_lt (le_max_right _ _) hlt
    linarith [mul_le_mul_of_nonneg_left hmsqle hρ]
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [T.norm_eq_iSup_rayleighQuotient (isSymmetric_uzawaErrorOp _ _)]
    refine ciSup_le fun u ↦ ?_
    rcases eq_or_ne u 0 with rfl | hu
    · simpa using hmax_nonneg
    · rw [rayleighQuotient_uzawaErrorOp B.toContinuousLinearMap ρ hu, abs_le]
      have hu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
      have hup : ‖B.toContinuousLinearMap u‖ ^ 2 / ‖u‖ ^ 2 ≤ M ^ 2 := by
        rw [div_le_iff₀ hu2, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (B.toContinuousLinearMap.le_opNorm u) 2
      have hlow : S⁻¹ ^ 2 ≤ ‖B.toContinuousLinearMap u‖ ^ 2 / ‖u‖ ^ 2 := by
        rw [le_div_iff₀ hu2, ← mul_pow]
        have huB : S⁻¹ * ‖u‖ ≤ ‖B.toContinuousLinearMap u‖ :=
          (inv_mul_le_iff₀ hSpos).mpr (by simpa using B.symm.toContinuousLinearMap.le_opNorm (B u))
        exact pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hSpos.le) (norm_nonneg u)) huB 2
      have hle1 : ρ * M ^ 2 - 1 ≤ max (ρ * M ^ 2 - 1) (1 - ρ / S ^ 2) := le_max_left _ _
      have hle2 : 1 - ρ * S⁻¹ ^ 2 ≤ max (ρ * M ^ 2 - 1) (1 - ρ / S ^ 2) :=
        hdiv_eq ▸ le_max_right _ _
      have hρup := mul_le_mul_of_nonneg_left hup hρ
      have hρlow := mul_le_mul_of_nonneg_left hlow hρ
      exact ⟨by linarith, by linarith⟩
  · rcases eq_or_lt_of_le hρ with rfl | hρpos
    · linarith [norm_nonneg T]
    · have hnn : 0 ≤ (‖T‖ + 1) / ρ := div_nonneg (by positivity) hρpos.le
      have hMbound : M ≤ Real.sqrt ((‖T‖ + 1) / ρ) := by
        refine B.toContinuousLinearMap.opNorm_le_bound (Real.sqrt_nonneg _) fun u ↦ ?_
        rcases eq_or_ne u 0 with rfl | hu
        · simp
        · have hray := (abs_le.mp (T.rayleighQuotient_le_norm u)).1
          rw [rayleighQuotient_uzawaErrorOp B.toContinuousLinearMap ρ hu] at hray
          have hu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
          have h1 : ‖B.toContinuousLinearMap u‖ ^ 2 ≤ (‖T‖ + 1) / ρ * ‖u‖ ^ 2 := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hρpos, mul_comm]
            exact (div_le_iff₀ hu2).mp (by rw [mul_div_assoc]; linarith)
          exact le_of_sq_le_sq (by rwa [mul_pow, Real.sq_sqrt hnn])
            (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))
      have hM2 : M ^ 2 ≤ (‖T‖ + 1) / ρ := by
        simpa [Real.sq_sqrt hnn] using pow_le_pow_left₀ (norm_nonneg _) hMbound 2
      rw [le_div_iff₀ hρpos, mul_comm] at hM2; linarith
  · by_cases hT1 : 1 ≤ ‖T‖
    · linarith [div_nonneg hρ (sq_nonneg S)]
    · push Not at hT1
      have h1T : 0 < 1 - ‖T‖ := sub_pos.mpr hT1
      have hnn : 0 ≤ ρ / (1 - ‖T‖) := div_nonneg hρ h1T.le
      have hSbound : S ≤ Real.sqrt (ρ / (1 - ‖T‖)) := by
        refine B.symm.toContinuousLinearMap.opNorm_le_bound (Real.sqrt_nonneg _) fun v ↦ ?_
        rcases eq_or_ne v 0 with rfl | hv
        · simp
        · have hu : B.symm v ≠ 0 := fun h0 ↦ hv (by simpa using congr(B $h0))
          have hray := (abs_le.mp (T.rayleighQuotient_le_norm (B.symm v))).2
          rw [rayleighQuotient_uzawaErrorOp B.toContinuousLinearMap ρ hu,
            ContinuousLinearEquiv.coe_coe, B.apply_symm_apply] at hray
          have hu2 : 0 < ‖B.symm v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
          have h1 : ‖B.symm v‖ ^ 2 ≤ ρ / (1 - ‖T‖) * ‖v‖ ^ 2 := by
            rw [div_mul_eq_mul_div, le_div_iff₀ h1T, mul_comm]
            exact (le_div_iff₀ hu2).mp (by rw [mul_div_assoc]; linarith)
          exact le_of_sq_le_sq (by rwa [mul_pow, Real.sq_sqrt hnn])
            (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))
      have hS2 : S ^ 2 ≤ ρ / (1 - ‖T‖) := by
        simpa [Real.sq_sqrt hnn] using pow_le_pow_left₀ (norm_nonneg _) hSbound 2
      have hdiv : 1 - ‖T‖ ≤ ρ / S ^ 2 :=
        (le_div_iff₀' (sq_pos_of_pos hSpos)).mpr ((le_div_iff₀ h1T).mp hS2)
      linarith

/-- Upper-branch piecewise formula: for $\rho \ge \rho^*$,
$\|I - \rho B' B\| = \rho \|B\|^2 - 1$. -/
theorem norm_uzawaErrorOp_of_ge [Nontrivial U] (B : U ≃L[ℝ] V) {ρ : ℝ}
    (hρ : optimalUzawaStep B ≤ ρ) :
    ‖uzawaErrorOp B.toContinuousLinearMap ρ‖ = ρ * ‖B.toContinuousLinearMap‖ ^ 2 - 1 := by
  rw [norm_uzawaErrorOp_eq_max B ((optimalUzawaStep_pos B).le.trans hρ), max_eq_left_iff]
  have hM := opNorm_pos_of_equiv B; have hS := opNorm_symm_pos_of_equiv B
  rw [optimalUzawaStep_def, div_le_iff₀ (by positivity)] at hρ
  have hdiv : ρ / ‖B.symm.toContinuousLinearMap‖ ^ 2 =
      ρ * ‖B.symm.toContinuousLinearMap‖⁻¹ ^ 2 := by rw [inv_pow, div_eq_mul_inv]
  linarith

/-- Lower-branch piecewise formula: for $0 \le \rho \le \rho^*$,
$\|I - \rho B' B\| = 1 - \rho / \|B^{-1}\|^2$. -/
theorem norm_uzawaErrorOp_of_le [Nontrivial U] (B : U ≃L[ℝ] V) {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ optimalUzawaStep B) :
    ‖uzawaErrorOp B.toContinuousLinearMap ρ‖ = 1 - ρ / ‖B.symm.toContinuousLinearMap‖ ^ 2 := by
  rw [norm_uzawaErrorOp_eq_max B hρ₀, max_eq_right_iff]
  have hM := opNorm_pos_of_equiv B; have hS := opNorm_symm_pos_of_equiv B
  rw [optimalUzawaStep_def, le_div_iff₀ (by positivity)] at hρ
  have hdiv : ρ / ‖B.symm.toContinuousLinearMap‖ ^ 2 =
      ρ * ‖B.symm.toContinuousLinearMap‖⁻¹ ^ 2 := by rw [inv_pow, div_eq_mul_inv]
  linarith

/-- Contraction bound $\|I - \rho B' B\| < 1$ whenever $0 < \rho < 2 \|B\|^{-2}$. -/
theorem norm_uzawaErrorOp_lt_one [Nontrivial U] (B : U ≃L[ℝ] V) {ρ : ℝ}
    (hρ₀ : 0 < ρ) (hρ : ρ < 2 * ‖B.toContinuousLinearMap‖⁻¹ ^ 2) :
    ‖uzawaErrorOp B.toContinuousLinearMap ρ‖ < 1 := by
  have hM := opNorm_pos_of_equiv B; have hS := opNorm_symm_pos_of_equiv B
  rw [norm_uzawaErrorOp_eq_max B hρ₀.le, max_lt_iff]
  rw [inv_pow, ← div_eq_mul_inv, lt_div_iff₀ (sq_pos_of_pos hM)] at hρ
  exact ⟨by linarith, by linarith [div_pos hρ₀ (sq_pos_of_pos hS)]⟩

/-- Global convergence of `uzawaIter` to `variationalSol` whenever $0 < \rho < 2 \|B\|^{-2}$. -/
theorem tendsto_uzawaIter (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂)
    (ℓ : StrongDual ℝ V) (u₀ : U) {ρ : ℝ}
    (hρ₀ : 0 < ρ) (hρ : ρ < 2 * ‖trialToTestOp b‖⁻¹ ^ 2) :
    Tendsto (uzawaIter b ℓ ρ u₀) atTop (𝓝 (variationalSol b hγ₁ hγ₂ ℓ)) := by
  by_cases hU : Nontrivial U
  · let E := trialToTestEquiv b hγ₁ hγ₂
    have hE : E.toContinuousLinearMap = trialToTestOp b :=
      trialToTestEquiv_toContinuousLinearMap b hγ₁ hγ₂
    have hlt : ‖uzawaErrorOp (trialToTestOp b) ρ‖ < 1 := by
      rw [← hE] at hρ ⊢; exact norm_uzawaErrorOp_lt_one E hρ₀ hρ
    set T := uzawaErrorOp (trialToTestOp b) ρ
    have hpow : ∀ k : ℕ, ∀ e : U, ‖(T ^ k) e‖ ≤ ‖T‖ ^ k * ‖e‖ := fun k e ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, pow_succ']
        calc ‖T ((T ^ k) e)‖ ≤ ‖T‖ * ‖(T ^ k) e‖ := T.le_opNorm _
          _ ≤ ‖T‖ * (‖T‖ ^ k * ‖e‖) := mul_le_mul_of_nonneg_left ih (norm_nonneg T)
          _ = ‖T‖ * ‖T‖ ^ k * ‖e‖ := (mul_assoc _ _ _).symm
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hg : Tendsto (fun k ↦ ‖T‖ ^ k * ‖variationalSol b hγ₁ hγ₂ ℓ - u₀‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg T) hlt).mul_const
          ‖variationalSol b hγ₁ hγ₂ ℓ - u₀‖
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hg
    rw [norm_sub_rev, variationalSol_sub_uzawaIter b hγ₁ hγ₂]; exact hpow k _
  · rw [not_nontrivial_iff_subsingleton] at hU
    exact tendsto_const_nhds.congr fun k ↦ Subsingleton.elim _ _

/-- Optimal contraction rate $\|I - \rho^* B' B\| = (\|B\|^2 - \|B^{-1}\|^{-2}) /
(\|B\|^2 + \|B^{-1}\|^{-2})$ at $\rho^* = \text{`optimalUzawaStep` } B$. -/
theorem norm_uzawaErrorOp_optimalUzawaStep [Nontrivial U] (B : U ≃L[ℝ] V) :
    ‖uzawaErrorOp B.toContinuousLinearMap (optimalUzawaStep B)‖ =
      (‖B.toContinuousLinearMap‖ ^ 2 - ‖B.symm.toContinuousLinearMap‖⁻¹ ^ 2) /
        (‖B.toContinuousLinearMap‖ ^ 2 + ‖B.symm.toContinuousLinearMap‖⁻¹ ^ 2) := by
  have hM := opNorm_pos_of_equiv B; have hS := opNorm_symm_pos_of_equiv B
  have hpos : ‖B.toContinuousLinearMap‖ ^ 2 + ‖B.symm.toContinuousLinearMap‖⁻¹ ^ 2 ≠ 0 :=
    ne_of_gt (by positivity)
  rw [norm_uzawaErrorOp_of_ge B le_rfl, optimalUzawaStep_def]
  field_simp [hpos]; ring

/-- Strict global optimality of `optimalUzawaStep B` over all $\rho \ne \rho^*$. -/
theorem norm_uzawaErrorOp_optimalUzawaStep_lt_of_ne [Nontrivial U] (B : U ≃L[ℝ] V) {ρ : ℝ}
    (hρ : ρ ≠ optimalUzawaStep B) :
    ‖uzawaErrorOp B.toContinuousLinearMap (optimalUzawaStep B)‖ <
      ‖uzawaErrorOp B.toContinuousLinearMap ρ‖ := by
  have hM := opNorm_pos_of_equiv B; have hS := opNorm_symm_pos_of_equiv B
  by_cases hρ₀ : 0 ≤ ρ
  · rcases lt_trichotomy ρ (optimalUzawaStep B) with hlt | heq | hgt
    · rw [norm_uzawaErrorOp_of_le B (optimalUzawaStep_pos B).le le_rfl,
        norm_uzawaErrorOp_of_le B hρ₀ hlt.le]
      linarith [div_lt_div_of_pos_right hlt (sq_pos_of_pos hS)]
    · exact absurd heq hρ
    · rw [norm_uzawaErrorOp_of_ge B le_rfl, norm_uzawaErrorOp_of_ge B hgt.le]
      linarith [mul_lt_mul_of_pos_right hgt (sq_pos_of_pos hM)]
  · push Not at hρ₀
    have hopt := norm_uzawaErrorOp_lt_one B (optimalUzawaStep_pos B)
      (optimalUzawaStep_lt_two_mul_inv_sq B)
    obtain ⟨u₀, hu₀⟩ := exists_ne (0 : U)
    have hBu₀ : B u₀ ≠ 0 := fun h0 ↦ hu₀ (B.injective (by simpa using h0))
    have hquot : 0 < ‖B.toContinuousLinearMap u₀‖ ^ 2 / ‖u₀‖ ^ 2 :=
      div_pos (sq_pos_of_pos (norm_pos_iff.mpr hBu₀)) (sq_pos_of_pos (norm_pos_iff.mpr hu₀))
    have hray := (uzawaErrorOp B.toContinuousLinearMap ρ).rayleighQuotient_le_norm u₀
    rw [rayleighQuotient_uzawaErrorOp B.toContinuousLinearMap ρ hu₀] at hray
    have hneg : ρ * (‖B.toContinuousLinearMap u₀‖ ^ 2 / ‖u₀‖ ^ 2) < 0 :=
      mul_neg_of_neg_of_pos hρ₀ hquot
    have hle := le_abs_self (1 - ρ * (‖B.toContinuousLinearMap u₀‖ ^ 2 / ‖u₀‖ ^ 2))
    linarith

/-- Global optimality of `optimalUzawaStep B` over all step sizes $\rho \in \mathbb{R}$. -/
theorem norm_uzawaErrorOp_optimalUzawaStep_le [Nontrivial U] (B : U ≃L[ℝ] V) (ρ : ℝ) :
    ‖uzawaErrorOp B.toContinuousLinearMap (optimalUzawaStep B)‖ ≤
      ‖uzawaErrorOp B.toContinuousLinearMap ρ‖ := by
  rcases eq_or_ne ρ (optimalUzawaStep B) with rfl | hne
  · exact le_rfl
  · exact (norm_uzawaErrorOp_optimalUzawaStep_lt_of_ne B hne).le

/-- For a linear isometric equivalence $B : \mathbb{U} \simeq_{\ell i} \mathbb{V}$, the Hilbert
adjoint satisfies $B' = B^{-1}$. -/
theorem adjoint_linearIsometryEquiv (B : U ≃ₗᵢ[ℝ] V) :
    ContinuousLinearMap.adjoint B.toContinuousLinearEquiv.toContinuousLinearMap =
      B.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]
  intro v u
  change ⟪B.symm v, u⟫_ℝ = ⟪v, B u⟫_ℝ
  rw [← B.inner_map_map, B.apply_symm_apply]

/-- For a linear isometric equivalence, `uzawaErrorOp` reduces to $(1 - \rho) I$. -/
theorem uzawaErrorOp_linearIsometryEquiv (B : U ≃ₗᵢ[ℝ] V) (ρ : ℝ) :
    uzawaErrorOp B.toContinuousLinearEquiv.toContinuousLinearMap ρ =
      (1 - ρ) • ContinuousLinearMap.id ℝ U := by
  ext u
  rw [uzawaErrorOp_apply, adjoint_linearIsometryEquiv]
  change u - ρ • B.symm (B u) = (1 - ρ) • u
  rw [B.symm_apply_apply, sub_smul, one_smul]

@[simp]
theorem uzawaErrorOp_linearIsometryEquiv_one (B : U ≃ₗᵢ[ℝ] V) :
    uzawaErrorOp B.toContinuousLinearEquiv.toContinuousLinearMap 1 = 0 := by
  rw [uzawaErrorOp_linearIsometryEquiv, sub_self, zero_smul]

/-- Under the graph inner product $(u, w)_{\mathbb{U}} = (B u, B w)_{\mathbb{V}}$ of
`trialToTestOp b`, the Uzawa error satisfies $e^{k+1} = (1 - \rho) e^k$. -/
theorem variationalSol_sub_uzawaIter_succ_of_graph_inner (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂)
    (hgraph : ∀ u w : U, ⟪u, w⟫_ℝ = ⟪trialToTestOp b u, trialToTestOp b w⟫_ℝ)
    (ℓ : StrongDual ℝ V) (ρ : ℝ) (u₀ : U) (k : ℕ) :
    variationalSol b hγ₁ hγ₂ ℓ - uzawaIter b ℓ ρ u₀ (k + 1) =
      (1 - ρ) • (variationalSol b hγ₁ hγ₂ ℓ - uzawaIter b ℓ ρ u₀ k) := by
  let Biso : U ≃ₗᵢ[ℝ] V :=
    { (trialToTestEquiv b hγ₁ hγ₂).toLinearEquiv with
      norm_map' := fun u ↦ by
        have hsq : ‖trialToTestOp b u‖ ^ 2 = ‖u‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← hgraph u u]
        have h1 : ‖trialToTestEquiv b hγ₁ hγ₂ u‖ = ‖trialToTestOp b u‖ := by simp
        exact h1.trans ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq) }
  have hB : Biso.toContinuousLinearEquiv.toContinuousLinearMap = trialToTestOp b := by
    ext u; exact trialToTestEquiv_apply b hγ₁ hγ₂ u
  rw [variationalSol_sub_uzawaIter_succ b hγ₁ hγ₂, ← hB, uzawaErrorOp_linearIsometryEquiv]; rfl

/-- Single-step exact convergence under the graph inner product at $\rho = 1$. -/
theorem uzawaIter_one_one_of_graph_inner (b : U →L[ℝ] V →L[ℝ] ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : b.SatisfiesInfSupWith γ₁) (hγ₂ : b.flip.SatisfiesInfSupWith γ₂)
    (hgraph : ∀ u w : U, ⟪u, w⟫_ℝ = ⟪trialToTestOp b u, trialToTestOp b w⟫_ℝ)
    (ℓ : StrongDual ℝ V) (u₀ : U) :
    uzawaIter b ℓ 1 u₀ 1 = variationalSol b hγ₁ hγ₂ ℓ := by
  have h0 := variationalSol_sub_uzawaIter_succ_of_graph_inner b hγ₁ hγ₂ hgraph ℓ 1 u₀ 0
  rw [sub_self, zero_smul, sub_eq_zero] at h0; exact h0.symm

end Contraction


end Papers.arxiv_2603_12982

end
