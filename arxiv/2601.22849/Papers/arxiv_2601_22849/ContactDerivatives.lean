module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Dietz, Sebastian Albrecht,
   Gianluca Frison, Moritz Diehl, Armin Nurkanović, "Robust Rigid Body Assembly via
   Contact-Implicit Optimal Control with Exact Second-Order Derivatives", arXiv:2601.22849 (v1),
   https://arxiv.org/abs/2601.22849. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.AdjointSensitivity.SecondOrder
public import Papers.arxiv_2601_22849.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# First- and Second-Order Contact Derivatives and Appendix A IFT Analysis

Formalization of Section 3.C and Appendix A of Dietz, Albrecht, Frison, Diehl, and Nurkanović
(arXiv:2601.22849v1, CC BY 4.0) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), reusing `BarrierCentralPath`, `AdjointSensitivity.{FirstOrder,SecondOrder}`, and
`Papers.arxiv_2601_22849.Defs`:

1. **Contact information (`\eqref{contactinformation}`)**: `contactInfo` (repaired `2 * α`
   coordinate matching `\eqref{sdfopt}` and `smoothSDF`), `literalContactInfo`,
   `contactInfoApprox`.
2. **Smoothness & first-order IFT**: $C^\omega$ regularity of `pairKKTMap`, `contactInfo`,
   `pairCentralSol`, `contactInfoApprox`; full column rank of `pairLPMatrix`; strict primal/dual
   feasibility; nonsingularity of `partialJacX pairKKTMap`; `\eqref{firstderF}`–`\eqref{firstderw}`.
3. **Second-order directional derivatives (`\eqref{secondderw}`–`\eqref{secondderfF}`)**:
   `dirSecondDeriv`, `dirPartialHess{XX,XU,UX,UU}`, `\eqref{secondderadjeq}`, `\eqref{secondderw}`,
   and `\eqref{secondderfF}` via `coordHessian_reduced_eq_congruence`.
4. **Selection vector**: `selectionSeed` (`s_s = (0, 1)`) and `-(∂_q F_τ)ᵀ s_s = n_τ(γ, q)`.
5. **Appendix A (`\eqref{app:IFT}`–`\eqref{app:simpleform}`) & Case-1 erratum**: `coordMatDeriv`,
   lines 881–894, `+s_γ` vs `-s_γ` sign discrepancy `erratum_appendixA_adjoint_sign_discrepancy`,
   and regular `mkBoxPolytope` non-vacuity.

## Source correspondence & errata

- `main.tex`: §1.2 (`dirSecondDeriv`, `dirPartialHess*`), §3.C
  (lines 371–430, §§1–4), Appendix A (lines 853–896, §5).
- See `Papers/arxiv_2601_22849/README.md` (`## Formalization Notes`) for the
  `\eqref{contactinformation}` factor-2 typo (`erratum_contactInfo_factor_two`) and Appendix A
  `+s_γ` vs `\eqref{secondderadjeq}` `-s_γ` sign discrepancy
  (`erratum_appendixA_adjoint_sign_discrepancy`).
-/

public section

namespace Papers.arxiv_2601_22849

open Filter Set Topology
open scoped ContDiff Matrix

/-! ### 1. Contact Information Vector -/

section ContactInformation

/-- Repaired contact information vector `w_τ(γ, q) = (2 * α, n_τ(γ, q)) ∈ ℝ⁸`
(`\eqref{contactinformation}`), matching the scaled SDF objective `2 * α` in `\eqref{sdfopt}`. -/
@[expose] noncomputable def contactInfo (P₁ P₂ : PlacedPolytope) (_τ : ℝ)
    (γ : Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) (q : Pose) : Fin 8 → ℝ :=
  Fin.cons (2 * γ (Sum.inl 3)) (contactNormalVec P₁ P₂ γ q)

lemma contactInfo_def (P₁ P₂ : PlacedPolytope) (τ : ℝ)
    (γ : Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) (q : Pose) :
    contactInfo P₁ P₂ τ γ q = Fin.cons (2 * γ (Sum.inl 3)) (contactNormalVec P₁ P₂ γ q) := rfl

@[simp, grind =] lemma contactInfo_zero (P₁ P₂ : PlacedPolytope) (τ : ℝ)
    (γ : Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) (q : Pose) :
    contactInfo P₁ P₂ τ γ q 0 = 2 * γ (Sum.inl 3) := Fin.cons_zero _ _

@[simp, grind =] lemma contactInfo_succ (P₁ P₂ : PlacedPolytope) (τ : ℝ)
    (γ : Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) (q : Pose) (i : Fin 7) :
    contactInfo P₁ P₂ τ γ q i.succ = contactNormalVec P₁ P₂ γ q i := Fin.cons_succ _ _ i

/-- Literal contact information vector `(α, n_τ(γ, q)) ∈ ℝ⁸` in `\eqref{contactinformation}`. -/
@[expose] noncomputable def literalContactInfo (P₁ P₂ : PlacedPolytope) (_τ : ℝ)
    (γ : Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) (q : Pose) : Fin 8 → ℝ :=
  Fin.cons (γ (Sum.inl 3)) (contactNormalVec P₁ P₂ γ q)

lemma literalContactInfo_def (P₁ P₂ : PlacedPolytope) (τ : ℝ)
    (γ : Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) (q : Pose) :
    literalContactInfo P₁ P₂ τ γ q =
      Fin.cons (γ (Sum.inl 3)) (contactNormalVec P₁ P₂ γ q) := rfl

@[grind =] lemma literalContactInfo_zero (P₁ P₂ : PlacedPolytope) (τ : ℝ)
    (γ : Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) (q : Pose) :
    literalContactInfo P₁ P₂ τ γ q 0 = γ (Sum.inl 3) := Fin.cons_zero _ _

@[grind =] lemma literalContactInfo_succ (P₁ P₂ : PlacedPolytope) (τ : ℝ)
    (γ : Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) (q : Pose) (i : Fin 7) :
    literalContactInfo P₁ P₂ τ γ q i.succ = contactNormalVec P₁ P₂ γ q i := Fin.cons_succ _ _ i

lemma contactInfo_zero_eq_two_mul_literal (P₁ P₂ : PlacedPolytope) (τ : ℝ)
    (γ : Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) (q : Pose) :
    contactInfo P₁ P₂ τ γ q 0 = 2 * literalContactInfo P₁ P₂ τ γ q 0 := by
  rw [contactInfo_zero, literalContactInfo_zero]

lemma contactInfo_succ_eq_literal (P₁ P₂ : PlacedPolytope) (τ : ℝ)
    (γ : Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) (q : Pose) (i : Fin 7) :
    contactInfo P₁ P₂ τ γ q i.succ = literalContactInfo P₁ P₂ τ γ q i.succ := by
  rw [contactInfo_succ, literalContactInfo_succ]

/-- Reduced central-path contact information vector `w_τ(γ_τ(q), q) = (Φ_τ(q), n_τ(q))`. -/
@[expose] noncomputable def contactInfoApprox (P₁ P₂ : PlacedPolytope) (τ : ℝ) (q : Pose) :
    Fin 8 → ℝ := contactInfo P₁ P₂ τ (pairCentralSol P₁ P₂ τ q) q

lemma contactInfoApprox_def (P₁ P₂ : PlacedPolytope) (τ : ℝ) (q : Pose) :
    contactInfoApprox P₁ P₂ τ q = contactInfo P₁ P₂ τ (pairCentralSol P₁ P₂ τ q) q := rfl

@[grind =] lemma contactInfoApprox_zero (P₁ P₂ : PlacedPolytope) (τ : ℝ) (q : Pose) :
    contactInfoApprox P₁ P₂ τ q 0 = smoothSDF P₁ P₂ τ q := by
  rw [contactInfoApprox_def, contactInfo_zero, pairCentralSol_inl, smoothSDF_eq_two_mul]

@[grind =] lemma contactInfoApprox_succ (P₁ P₂ : PlacedPolytope) (τ : ℝ) (q : Pose) (i : Fin 7) :
    contactInfoApprox P₁ P₂ τ q i.succ = contactNormalApprox P₁ P₂ τ q i := by
  rw [contactInfoApprox_def, contactInfo_succ, contactNormalApprox_def]

end ContactInformation

/-! ### 2. Smoothness, Central-Path Regularity, and First-Order IFT -/

section SmoothnessAndFirstOrder

private lemma eq_zero_of_halfspaceMat_mulVec_le {P : PlacedPolytope} (hP : P.IsRegular)
    {v : Fin 3 → ℝ} (hv : ∀ r, (P.halfspaceMat *ᵥ v) r ≤ 0) : v = 0 := by
  by_contra hne
  obtain ⟨d, hd⟩ : ∃ d : Fin 3, v d ≠ 0 := by by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨R, hR⟩ := hP.1.subset_closedBall (0 : Fin 3 → ℝ)
  let t : ℝ := (max R 0 + 1) / |v d|
  have ht : 0 < t := div_pos (by linarith [le_max_right R 0]) (abs_pos.mpr hd)
  have hmem : t • v ∈ P.localSet := (P.mem_localSet_iff _).mpr fun r ↦ by
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact (mul_nonpos_of_nonneg_of_nonpos ht.le (hv r)).trans (hP.2.2.2.1 r).le
  have hnorm : ‖t • v‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
  have hle : |t * v d| ≤ R := by
    simpa [Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul] using
      (norm_le_pi_norm (t • v) d).trans hnorm
  rw [abs_mul, abs_of_pos ht, show t = (max R 0 + 1) / |v d| from rfl,
    div_mul_cancel₀ _ (abs_pos.mpr hd).ne'] at hle
  linarith [le_max_left R 0]

private lemma eq_zero_of_quatRot_transpose_mulVec {ξ : Fin 4 → ℝ} (hξ : IsUnitQuat ξ)
    {p : Fin 3 → ℝ} (hp : (quatRot ξ)ᵀ *ᵥ p = 0) : p = 0 := by
  have horth : quatRot ξ * (quatRot ξ)ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp (quatRot_mem_specialOrthogonalGroup hξ)).1
  rw [← Matrix.one_mulVec p, ← horth, ← Matrix.mulVec_mulVec, hp, Matrix.mulVec_zero]

/-- A regular polytope's LP constraint block `[(G * R(ξ)ᵀ) | -1]` has full column rank. -/
theorem injective_polytopeLPBlock_mulVec {P : PlacedPolytope} (hP : P.IsRegular) :
    Function.Injective (polytopeLPBlock P P.offset *ᵥ ·) := by
  intro z₁ z₂ hz; dsimp only at hz
  have hsub : polytopeLPBlock P P.offset *ᵥ (z₁ - z₂) = 0 := by rw [Matrix.mulVec_sub, hz, sub_self]
  let z := z₁ - z₂; let p : Fin 3 → ℝ := fun k ↦ z k.castSucc
  let v : Fin 3 → ℝ := (quatRot P.offset.2)ᵀ *ᵥ p
  have hp_const : ∀ r : Fin P.numHalfspaces, (P.halfspaceMat *ᵥ v) r = z 3 := fun r ↦ by
    have hr := congr_fun hsub r
    rw [polytopeLPBlock_mulVec, Pi.sub_apply, Pi.zero_apply, ← Matrix.mulVec_mulVec,
      sub_eq_zero] at hr
    exact hr
  have hv0 : v = 0 := by
    by_cases hα : z 3 ≤ 0
    · exact eq_zero_of_halfspaceMat_mulVec_le hP fun r ↦ by rw [hp_const r]; exact hα
    · exact neg_eq_zero.mp (eq_zero_of_halfspaceMat_mulVec_le hP fun r ↦ by
        rw [Matrix.mulVec_neg, Pi.neg_apply, hp_const r]; linarith)
  have hp0 := eq_zero_of_quatRot_transpose_mulVec hP.2.2.2.2 hv0
  have h0 : (P.halfspaceMat *ᵥ v) ⟨0, PlacedPolytope.numHalfspaces_pos_of_bounded hP.1⟩ = z 3 :=
    hp_const _
  rw [hv0, Matrix.mulVec_zero, Pi.zero_apply] at h0
  apply sub_eq_zero.mp; ext j
  fin_cases j
  · exact congr_fun hp0 0
  · exact congr_fun hp0 1
  · exact congr_fun hp0 2
  · exact h0.symm

/-- Full column rank of `pairLPMatrix P₁ P₂ q` whenever `P₂.IsRegular`, for every pose `q`. -/
theorem injective_pairLPMatrix_mulVec (P₁ : PlacedPolytope) {P₂ : PlacedPolytope}
    (hP₂ : P₂.IsRegular) (q : Pose) : Function.Injective (pairLPMatrix P₁ P₂ q *ᵥ ·) := by
  intro z₁ z₂ hz; apply injective_polytopeLPBlock_mulVec hP₂; ext r
  simpa only [pairLPMatrix_mulVec_inr] using congr_fun hz (Sum.inr r)

/-- Strict primal feasibility for the pair LP at any pose `q`. -/
theorem exists_strictPrimal_pairLPMatrix (P₁ P₂ : PlacedPolytope) (q : Pose) :
    ∃ z₀ : Fin 4 → ℝ,
      z₀ ∈ LinearProgramming.IneqPrimalStrictSet (pairLPMatrix P₁ P₂ q) (pairLPRHS P₁ P₂ q) := by
  let α₀ : ℝ := 1 + ∑ r, |pairLPRHS P₁ P₂ q r|
  refine ⟨![0, 0, 0, α₀], fun r ↦ ?_⟩
  have hmul : (pairLPMatrix P₁ P₂ q *ᵥ ![0, 0, 0, α₀]) r = -α₀ := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rcases r with r₁ | r₂ <;> simp [pairLPMatrix_inl, pairLPMatrix_inr]
  have hle : -pairLPRHS P₁ P₂ q r ≤ ∑ r', |pairLPRHS P₁ P₂ q r'| :=
    (neg_le_abs _).trans (Finset.single_le_sum (f := fun r' ↦ |pairLPRHS P₁ P₂ q r'|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r))
  linarith

private lemma exists_pos_halfspaceMat_transpose_mulVec_eq_zero {P : PlacedPolytope}
    (hP : P.IsRegular) :
    ∃ μ : Fin P.numHalfspaces → ℝ, (∀ r, 1 ≤ μ r) ∧ P.halfspaceMatᵀ *ᵥ μ = 0 := by
  have hfeas : ∀ r₀ : Fin P.numHalfspaces, ∃ y : Fin P.numHalfspaces → ℝ,
      (∀ r, 0 ≤ y r) ∧ P.halfspaceMatᵀ *ᵥ (y + Pi.single r₀ (1 : ℝ)) = 0 := fun r₀ ↦ by
    have hbd : ∀ v : Fin 3 → ℝ,
        LinearProgramming.IsUnrestrictedIneqPrimalFeasible (-P.halfspaceMat) 0 v →
          (0 : ℝ) ≤ (P.halfspaceMat r₀) ⬝ᵥ v := fun v hv ↦ by
      have hv0 := eq_zero_of_halfspaceMat_mulVec_le hP fun r ↦ by
        have hr := hv r
        simp only [Matrix.neg_mulVec, Pi.zero_apply, Pi.neg_apply, neg_nonneg] at hr
        exact hr
      simp [hv0]
    obtain ⟨y, hy, _⟩ :=
      LinearProgramming.exists_isUnrestrictedIneqDualFeasible_le_dotProduct_of_forall_le
        ⟨0, fun _ ↦ by simp⟩ hbd
    refine ⟨y, hy.nonneg, ?_⟩
    have hst := hy.transpose_mulVec_eq
    rw [Matrix.transpose_neg, Matrix.neg_mulVec, neg_eq_iff_add_eq_zero] at hst
    have hsingle : P.halfspaceMatᵀ *ᵥ (Pi.single r₀ (1 : ℝ) : Fin P.numHalfspaces → ℝ) =
        P.halfspaceMat r₀ := by ext j; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [Matrix.mulVec_add, hsingle]; exact hst
  choose y hy_nn hy_eq using hfeas
  refine ⟨fun r ↦ (∑ r₀, y r₀ r) + 1,
    fun r ↦ le_add_of_nonneg_left (Finset.sum_nonneg fun r₀ _ ↦ hy_nn r₀ r), ?_⟩
  have hsum : (fun r ↦ (∑ r₀, y r₀ r) + 1) =
      ∑ r₀ : Fin P.numHalfspaces, (y r₀ + Pi.single r₀ (1 : ℝ)) := by
    ext r; simp [Finset.sum_apply, Finset.sum_add_distrib, Pi.single_apply]
  rw [hsum, Matrix.mulVec_sum]; exact Finset.sum_eq_zero fun r₀ _ ↦ hy_eq r₀

/-- Strict dual feasibility for the pair LP at any pose `q`, for regular polytopes `P₁, P₂`. -/
theorem exists_strictDual_pairLPMatrix {P₁ P₂ : PlacedPolytope} (hP₁ : P₁.IsRegular)
    (hP₂ : P₂.IsRegular) (q : Pose) :
    ∃ lam₀ : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ,
      (∀ r, 0 < lam₀ r) ∧ pairObjCost + (pairLPMatrix P₁ P₂ q)ᵀ *ᵥ lam₀ = 0 := by
  obtain ⟨μ₁, hμ₁_ge, hμ₁_eq⟩ := exists_pos_halfspaceMat_transpose_mulVec_eq_zero hP₁
  obtain ⟨μ₂, hμ₂_ge, hμ₂_eq⟩ := exists_pos_halfspaceMat_transpose_mulVec_eq_zero hP₂
  let raw : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ := Sum.elim μ₁ μ₂
  have hraw : ∀ r, 0 < raw r := by
    rintro (r₁ | r₂); exacts [lt_of_lt_of_le zero_lt_one (hμ₁_ge r₁),
      lt_of_lt_of_le zero_lt_one (hμ₂_ge r₂)]
  let S : ℝ := ∑ r, raw r
  have hS : 0 < S := Finset.sum_pos (fun r _ ↦ hraw r)
    ⟨Sum.inl ⟨0, PlacedPolytope.numHalfspaces_pos_of_bounded hP₁.1⟩, Finset.mem_univ _⟩
  let lam₀ : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ := (2 / S) • raw
  have hsum : ∑ r, lam₀ r = 2 := by
    simp only [lam₀, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; exact div_mul_cancel₀ 2 hS.ne'
  refine ⟨lam₀, fun r ↦ mul_pos (div_pos two_pos hS) (hraw r), ?_⟩
  have hrot : ∀ (P : PlacedPolytope) (wPose : Pose) (μ : Fin P.numHalfspaces → ℝ) (k : Fin 3),
      P.halfspaceMatᵀ *ᵥ μ = 0 → ((polytopeLPBlock P wPose)ᵀ *ᵥ μ) k.castSucc = 0 := by
    intro P wPose μ k hμ
    have hcol : (polytopeLPBlock P wPose)ᵀ k.castSucc =
        ((P.halfspaceMat * (quatRot wPose.2)ᵀ)ᵀ) k := by
      ext r; simp [polytopeLPBlock_apply_castSucc]
    change ((polytopeLPBlock P wPose)ᵀ k.castSucc) ⬝ᵥ μ = 0; rw [hcol]
    change (((P.halfspaceMat * (quatRot wPose.2)ᵀ)ᵀ) *ᵥ μ) k = 0
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec, hμ,
      Matrix.mulVec_zero, Pi.zero_apply]
  have hsplit : (pairLPMatrix P₁ P₂ q)ᵀ *ᵥ lam₀ =
      (polytopeLPBlock P₁ (P₁.actuatedWorldPose q))ᵀ *ᵥ (fun r₁ ↦ lam₀ (Sum.inl r₁)) +
        (polytopeLPBlock P₂ P₂.offset)ᵀ *ᵥ (fun r₂ ↦ lam₀ (Sum.inr r₂)) := by
    rw [pairLPMatrix_def]
    convert LinearProgramming.fromRows_transpose_mulVec
      (polytopeLPBlock P₁ (P₁.actuatedWorldPose q)) (polytopeLPBlock P₂ P₂.offset)
      (fun r₁ ↦ lam₀ (Sum.inl r₁)) (fun r₂ ↦ lam₀ (Sum.inr r₂))
    ext (r₁ | r₂) <;> rfl
  have hcast : ∀ k : Fin 3, ((pairLPMatrix P₁ P₂ q)ᵀ *ᵥ lam₀) k.castSucc = 0 := fun k ↦ by
    have h1 := hrot P₁ (P₁.actuatedWorldPose q) (fun r₁ ↦ lam₀ (Sum.inl r₁)) k (by
      change P₁.halfspaceMatᵀ *ᵥ ((2 / S) • μ₁) = 0; rw [Matrix.mulVec_smul, hμ₁_eq, smul_zero])
    have h2 := hrot P₂ P₂.offset (fun r₂ ↦ lam₀ (Sum.inr r₂)) k (by
      change P₂.halfspaceMatᵀ *ᵥ ((2 / S) • μ₂) = 0; rw [Matrix.mulVec_smul, hμ₂_eq, smul_zero])
    rw [hsplit, Pi.add_apply, h1, h2, add_zero]
  ext j; fin_cases j
  · simpa [pairObjCost_def] using hcast 0
  · simpa [pairObjCost_def] using hcast 1
  · simpa [pairObjCost_def] using hcast 2
  · have hbot : ((pairLPMatrix P₁ P₂ q)ᵀ *ᵥ lam₀) 3 = -∑ r, lam₀ r := by
      rw [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rcases r with r₁ | r₂ <;> simp [pairLPMatrix_inl, pairLPMatrix_inr]
    simp [pairObjCost_def, hbot, hsum]

/-- `pairCentralSol P₁ P₂ τ q` is a strict central-path primal-dual pair for `P₁.IsRegular`,
`P₂.IsRegular`, and `0 < τ`. -/
theorem isIneqCentralPathPoint_pairCentralSol {P₁ P₂ : PlacedPolytope} (hP₁ : P₁.IsRegular)
    (hP₂ : P₂.IsRegular) {τ : ℝ} (hτ : 0 < τ) (q : Pose) :
    LinearProgramming.IsIneqCentralPathPoint (pairLPMatrix P₁ P₂ q) (pairLPRHS P₁ P₂ q)
      pairObjCost τ (pairPrimalCentral P₁ P₂ τ q) (pairDualCentral P₁ P₂ τ q) :=
  LinearProgramming.isIneqCentralPathPoint_centralPath (injective_pairLPMatrix_mulVec P₁ hP₂ q)
    (exists_strictPrimal_pairLPMatrix P₁ P₂ q) (exists_strictDual_pairLPMatrix hP₁ hP₂ q) hτ

/-- `pairCentralSol P₁ P₂ τ q` solves the perturbed KKT equation `pairKKTMap P₁ P₂ τ γ q = 0`. -/
theorem pairKKTMap_pairCentralSol_eq_zero {P₁ P₂ : PlacedPolytope} (hP₁ : P₁.IsRegular)
    (hP₂ : P₂.IsRegular) {τ : ℝ} (hτ : 0 < τ) (q : Pose) :
    pairKKTMap P₁ P₂ τ (pairCentralSol P₁ P₂ τ q) q = 0 := by
  have hcp := isIneqCentralPathPoint_pairCentralSol hP₁ hP₂ hτ q
  ext (j | i); exacts [congr_fun hcp.stat j, sub_eq_zero.mpr (hcp.compSlack i)]

/-- Joint $C^k$ (`k : ℕ∞ω`, including `⊤`) smoothness of `(γ, q) ↦ pairKKTMap P₁ P₂ τ γ q`. -/
theorem contDiff_pairKKTMap (P₁ P₂ : PlacedPolytope) (τ : ℝ) {k : ℕ∞ω} :
    ContDiff ℝ k
      (fun p : (Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) × (Fin 7 → ℝ) ↦
        pairKKTMap P₁ P₂ τ p.1 (poseEquiv.symm p.2)) := by
  rw [contDiff_pi]
  have hcoord : ∀ r, ContDiff ℝ k
      (fun p : (Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) × (Fin 7 → ℝ) ↦
        p.1 r) := fun r ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) r).contDiff.comp contDiff_fst
  have hA : ∀ r c, ContDiff ℝ k
      (fun p : (Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) × (Fin 7 → ℝ) ↦
        pairLPMatrix P₁ P₂ (poseEquiv.symm p.2) r c) := fun r c ↦
    (contDiff_pairLPMatrix P₁ P₂ r c).comp contDiff_snd
  have hb : ∀ r, ContDiff ℝ k
      (fun p : (Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) × (Fin 7 → ℝ) ↦
        pairLPRHS P₁ P₂ (poseEquiv.symm p.2) r) := fun r ↦
    (contDiff_pairLPRHS P₁ P₂ r).comp contDiff_snd
  rintro (j | i)
  · have heq : (fun p : (Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) ×
        (Fin 7 → ℝ) ↦ pairKKTMap P₁ P₂ τ p.1 (poseEquiv.symm p.2) (Sum.inl j)) =
        fun p ↦ pairObjCost j +
          ∑ r, pairLPMatrix P₁ P₂ (poseEquiv.symm p.2) r j * p.1 (Sum.inr r) := by
      ext p; simp [pairKKTMap_inl, Matrix.mulVec, dotProduct]
    rw [heq]; exact contDiff_const.add (ContDiff.sum fun r _ ↦ (hA r j).mul (hcoord (Sum.inr r)))
  · have heq : (fun p : (Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) ×
        (Fin 7 → ℝ) ↦ pairKKTMap P₁ P₂ τ p.1 (poseEquiv.symm p.2) (Sum.inr i)) =
        fun p ↦ p.1 (Sum.inr i) * (pairLPRHS P₁ P₂ (poseEquiv.symm p.2) i -
          ∑ j, pairLPMatrix P₁ P₂ (poseEquiv.symm p.2) i j * p.1 (Sum.inl j)) - τ := by
      ext p; simp [pairKKTMap_inr, Matrix.mulVec, dotProduct]
    rw [heq]; exact ((hcoord (Sum.inr i)).mul
      ((hb i).sub (ContDiff.sum fun j _ ↦ (hA i j).mul (hcoord (Sum.inl j))))).sub contDiff_const

private lemma pairGradQ_entry_eq (P₁ P₂ : PlacedPolytope) (z : Fin 4 → ℝ) (q : Fin 7 → ℝ)
    (r : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) (i : Fin 7) :
    pairGradQ P₁ P₂ z (poseEquiv.symm q) r i =
      (∑ c : Fin 4, z c * fderiv ℝ (fun q' ↦ pairLPMatrix P₁ P₂ (poseEquiv.symm q') r c) q
          (Pi.single i 1)) -
        fderiv ℝ (fun q' ↦ pairLPRHS P₁ P₂ (poseEquiv.symm q') r) q (Pi.single i 1) := by
  rw [pairGradQ_def, poseEquiv.apply_symm_apply, AdjointSensitivity.coordJacobian_apply]
  let fA : Fin 4 → (Fin 7 → ℝ) → ℝ := fun c q' ↦ pairLPMatrix P₁ P₂ (poseEquiv.symm q') r c
  let fb : (Fin 7 → ℝ) → ℝ := fun q' ↦ pairLPRHS P₁ P₂ (poseEquiv.symm q') r
  have hfA : ∀ c, HasFDerivAt (fA c) (fderiv ℝ (fA c) q) q := fun c ↦
    ((contDiff_pairLPMatrix P₁ P₂ (k := 1) r c).differentiable one_ne_zero q).hasFDerivAt
  have hfb : HasFDerivAt fb (fderiv ℝ fb q) q :=
    ((contDiff_pairLPRHS P₁ P₂ (k := 1) r).differentiable one_ne_zero q).hasFDerivAt
  have hsum : HasFDerivAt (fun q' ↦ ∑ c : Fin 4, z c * fA c q')
      (∑ c : Fin 4, z c • fderiv ℝ (fA c) q) q :=
    HasFDerivAt.fun_sum fun c _ ↦ (hfA c).const_mul (z c)
  have heq : (fun q' ↦ pairConstraintResidual P₁ P₂ z (poseEquiv.symm q') r) =
      fun q' ↦ (∑ c : Fin 4, z c * fA c q') - fb q' := by
    ext q'; simp only [pairConstraintResidual_apply, Matrix.mulVec, dotProduct, fA, fb]
    congr 1; exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
  rw [heq, (hsum.fun_sub hfb).fderiv]; simp [sum_apply, smul_eq_mul, fA, fb]

/-- Joint $C^k$ (`k : ℕ∞ω`, including `⊤`) smoothness of `(γ, q) ↦ contactInfo P₁ P₂ τ γ q`. -/
theorem contDiff_contactInfo (P₁ P₂ : PlacedPolytope) (τ : ℝ) {k : ℕ∞ω} :
    ContDiff ℝ k
      (fun p : (Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) × (Fin 7 → ℝ) ↦
        contactInfo P₁ P₂ τ p.1 (poseEquiv.symm p.2)) := by
  have hk_top : ContDiff ℝ ⊤
      (fun p : (Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) × (Fin 7 → ℝ) ↦
        contactInfo P₁ P₂ τ p.1 (poseEquiv.symm p.2)) := by
    rw [contDiff_pi]
    have hcoord : ∀ r, ContDiff ℝ ⊤
        (fun p : (Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) × (Fin 7 → ℝ) ↦
          p.1 r) := fun r ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) r).contDiff.comp contDiff_fst
    intro idx; refine Fin.cases ?_ ?_ idx
    · simp only [contactInfo_zero]; exact contDiff_const.mul (hcoord (Sum.inl 3))
    · intro i; simp only [contactInfo_succ, contactNormalVec_def]
      have hmv : (fun p : (Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) ×
            (Fin 7 → ℝ) ↦ ((pairGradQ P₁ P₂ (fun j ↦ p.1 (Sum.inl j))
            (poseEquiv.symm p.2))ᵀ *ᵥ fun r ↦ p.1 (Sum.inr r)) i) =
          fun p ↦ ∑ r, pairGradQ P₁ P₂ (fun j ↦ p.1 (Sum.inl j)) (poseEquiv.symm p.2) r i *
            p.1 (Sum.inr r) := by ext p; simp [Matrix.mulVec, dotProduct]
      rw [hmv]; refine ContDiff.sum fun r _ ↦ ContDiff.mul ?_ (hcoord (Sum.inr r))
      have heq : (fun p : (Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) ×
            (Fin 7 → ℝ) ↦ pairGradQ P₁ P₂ (fun j ↦ p.1 (Sum.inl j)) (poseEquiv.symm p.2) r i) =
          fun p ↦ (∑ c : Fin 4, p.1 (Sum.inl c) *
            fderiv ℝ (fun q' ↦ pairLPMatrix P₁ P₂ (poseEquiv.symm q') r c) p.2 (Pi.single i 1)) -
            fderiv ℝ (fun q' ↦ pairLPRHS P₁ P₂ (poseEquiv.symm q') r) p.2 (Pi.single i 1) := by
        ext p; exact pairGradQ_entry_eq P₁ P₂ (fun j ↦ p.1 (Sum.inl j)) p.2 r i
      rw [heq]
      have ev_cd : ContDiff ℝ ⊤
          (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : Fin 7 → ℝ) :
            ((Fin 7 → ℝ) →L[ℝ] ℝ) → ℝ) := ContinuousLinearMap.contDiff _
      exact (ContDiff.sum fun c _ ↦ (hcoord (Sum.inl c)).mul
        ((ev_cd.comp ((contDiff_pairLPMatrix P₁ P₂ (k := ⊤) r c).fderiv_right
          (by simp))).comp contDiff_snd)).sub
        ((ev_cd.comp ((contDiff_pairLPRHS P₁ P₂ (k := ⊤) r).fderiv_right
          (by simp))).comp contDiff_snd)
  exact hk_top.of_le le_top

/-- Global $C^k$ (`k : ℕ∞ω`, including `⊤`) smoothness of `q ↦ pairCentralSol P₁ P₂ τ q` for
regular polytopes `P₁, P₂` and `τ > 0`. -/
theorem contDiff_pairCentralSol {P₁ P₂ : PlacedPolytope} (hP₁ : P₁.IsRegular)
    (hP₂ : P₂.IsRegular) {τ : ℝ} (hτ : 0 < τ) {k : ℕ∞ω} :
    ContDiff ℝ k (fun q : Fin 7 → ℝ ↦ pairCentralSol P₁ P₂ τ (poseEquiv.symm q)) := by
  have hpair : ContDiff ℝ ⊤ (fun q : Fin 7 → ℝ ↦
      (pairPrimalCentral P₁ P₂ τ (poseEquiv.symm q),
       pairDualCentral P₁ P₂ τ (poseEquiv.symm q))) := by
    rw [← contDiffOn_univ]
    exact LinearProgramming.contDiffOn_centralPath isOpen_univ (by simp) pairObjCost
      (fun i j ↦ (contDiff_pairLPMatrix P₁ P₂ i j).contDiffOn)
      (fun i ↦ (contDiff_pairLPRHS P₁ P₂ i).contDiffOn)
      (fun q _ ↦ injective_pairLPMatrix_mulVec P₁ hP₂ (poseEquiv.symm q))
      (fun q _ ↦ exists_strictPrimal_pairLPMatrix P₁ P₂ (poseEquiv.symm q))
      (fun q _ ↦ exists_strictDual_pairLPMatrix hP₁ hP₂ (poseEquiv.symm q)) hτ
  have hk_top : ContDiff ℝ ⊤ (fun q : Fin 7 → ℝ ↦ pairCentralSol P₁ P₂ τ (poseEquiv.symm q)) := by
    rw [contDiff_pi]; rintro (j | i)
    · exact (contDiff_pi.mp (contDiff_fst.comp hpair)) j
    · exact (contDiff_pi.mp (contDiff_snd.comp hpair)) i
  exact hk_top.of_le le_top

/-- Global $C^k$ (`k : ℕ∞ω`, including `⊤`) smoothness of `contactInfoApprox P₁ P₂ τ`. -/
theorem contDiff_contactInfoApprox {P₁ P₂ : PlacedPolytope} (hP₁ : P₁.IsRegular)
    (hP₂ : P₂.IsRegular) {τ : ℝ} (hτ : 0 < τ) {k : ℕ∞ω} :
    ContDiff ℝ k (fun q : Fin 7 → ℝ ↦ contactInfoApprox P₁ P₂ τ (poseEquiv.symm q)) :=
  (contDiff_contactInfo P₁ P₂ τ).comp ((contDiff_pairCentralSol hP₁ hP₂ hτ).prodMk contDiff_id)

/-- Exact identification of `partialJacX` of `pairKKTMap` with `centralPathKKTMatrix`. -/
theorem partialJacX_pairKKTMap_eq (P₁ P₂ : PlacedPolytope) (τ : ℝ)
    (γ₀ : Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) (q₀ : Fin 7 → ℝ) :
    AdjointSensitivity.partialJacX (fun γ q' ↦ pairKKTMap P₁ P₂ τ γ (poseEquiv.symm q')) γ₀ q₀ =
      LinearProgramming.centralPathKKTMatrix
        (pairLPMatrix P₁ P₂ (poseEquiv.symm q₀)) (fun i ↦ γ₀ (Sum.inr i))
        (fun i ↦ pairLPRHS P₁ P₂ (poseEquiv.symm q₀) i -
          (pairLPMatrix P₁ P₂ (poseEquiv.symm q₀) *ᵥ fun j ↦ γ₀ (Sum.inl j)) i) := by
  have hfd := LinearProgramming.hasFDerivAt_centralPathKKTMap
    (pairLPMatrix P₁ P₂ (poseEquiv.symm q₀)) (pairLPRHS P₁ P₂ (poseEquiv.symm q₀))
    pairObjCost τ γ₀
  ext r t
  rw [AdjointSensitivity.partialJacX_def,
    show (fun x' ↦ pairKKTMap P₁ P₂ τ x' (poseEquiv.symm q₀)) = LinearProgramming.centralPathKKTMap
      (pairLPMatrix P₁ P₂ (poseEquiv.symm q₀)) (pairLPRHS P₁ P₂ (poseEquiv.symm q₀))
      pairObjCost τ from rfl,
    AdjointSensitivity.coordJacobian_apply_eq_fderiv hfd.differentiableAt, hfd.fderiv]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Nonsingularity of `partialJacX` of `pairKKTMap` at any central-path point (`main.tex:389`). -/
theorem isUnit_partialJacX_pairKKTMap_of_isCentralPath (P₁ : PlacedPolytope)
    {P₂ : PlacedPolytope} (hP₂ : P₂.IsRegular) (τ : ℝ)
    {γ₀ : Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ} {q₀ : Fin 7 → ℝ}
    (hcp : LinearProgramming.IsIneqCentralPathPoint
      (pairLPMatrix P₁ P₂ (poseEquiv.symm q₀)) (pairLPRHS P₁ P₂ (poseEquiv.symm q₀))
      pairObjCost τ (fun j ↦ γ₀ (Sum.inl j)) (fun i ↦ γ₀ (Sum.inr i))) :
    IsUnit (AdjointSensitivity.partialJacX
      (fun γ q' ↦ pairKKTMap P₁ P₂ τ γ (poseEquiv.symm q')) γ₀ q₀) := by
  rw [partialJacX_pairKKTMap_eq]
  exact LinearProgramming.isUnit_centralPathKKTMatrix
    (injective_pairLPMatrix_mulVec P₁ hP₂ (poseEquiv.symm q₀))
    hcp.lam_pos (fun i ↦ sub_pos.mpr (hcp.mulVec_lt i))

/-- Nonsingularity of `partialJacX` of `pairKKTMap` along `pairCentralSol`. -/
theorem isUnit_partialJacX_pairKKTMap_pairCentralSol {P₁ P₂ : PlacedPolytope}
    (hP₁ : P₁.IsRegular) (hP₂ : P₂.IsRegular) {τ : ℝ} (hτ : 0 < τ) (q₀ : Fin 7 → ℝ) :
    IsUnit (AdjointSensitivity.partialJacX
      (fun γ q' ↦ pairKKTMap P₁ P₂ τ γ (poseEquiv.symm q'))
      (pairCentralSol P₁ P₂ τ (poseEquiv.symm q₀)) q₀) :=
  isUnit_partialJacX_pairKKTMap_of_isCentralPath P₁ hP₂ τ
    (isIneqCentralPathPoint_pairCentralSol hP₁ hP₂ hτ (poseEquiv.symm q₀))

/-- Abstract first-order IFT identity `\eqref{firstderF}`: `∂_γ F * D_q γ = -∂_q F`. -/
theorem partialJacX_mul_coordJacobian_eq_neg_partialJacU
    {XIdx UIdx RIdx : Type*} [Fintype XIdx] [Finite UIdx] [Finite RIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {F : (XIdx → ℝ) → (UIdx → ℝ) → (RIdx → ℝ)} {γMap : (UIdx → ℝ) → (XIdx → ℝ)} {q : UIdx → ℝ}
    (hF_ev : ∀ᶠ q' in 𝓝 q, F (γMap q') q' = 0)
    (hF : DifferentiableAt ℝ (Function.uncurry F) (γMap q, q))
    (hγ : DifferentiableAt ℝ γMap q) :
    AdjointSensitivity.partialJacX F (γMap q) q * AdjointSensitivity.coordJacobian γMap q =
      -AdjointSensitivity.partialJacU F (γMap q) q := by
  have hzero : AdjointSensitivity.coordJacobian (fun q' ↦ F (γMap q') q') q = 0 := by
    rw [AdjointSensitivity.coordJacobian_congr hF_ev, AdjointSensitivity.coordJacobian_const]
  rw [AdjointSensitivity.coordJacobian_comp_stateMap hF hγ] at hzero
  exact eq_neg_of_add_eq_zero_right hzero

/-- First-order IFT equation `\eqref{firstderF}` for the pair-LP central path. -/
theorem partialJacX_pairKKTMap_mul_coordJacobian_pairCentralSol {P₁ P₂ : PlacedPolytope}
    (hP₁ : P₁.IsRegular) (hP₂ : P₂.IsRegular) {τ : ℝ} (hτ : 0 < τ) (q : Fin 7 → ℝ) :
    AdjointSensitivity.partialJacX (fun γ q' ↦ pairKKTMap P₁ P₂ τ γ (poseEquiv.symm q'))
        (pairCentralSol P₁ P₂ τ (poseEquiv.symm q)) q *
      AdjointSensitivity.coordJacobian
        (fun q' ↦ pairCentralSol P₁ P₂ τ (poseEquiv.symm q')) q =
      -AdjointSensitivity.partialJacU (fun γ q' ↦ pairKKTMap P₁ P₂ τ γ (poseEquiv.symm q'))
        (pairCentralSol P₁ P₂ τ (poseEquiv.symm q)) q :=
  partialJacX_mul_coordJacobian_eq_neg_partialJacU
    (Filter.Eventually.of_forall fun q' ↦
      pairKKTMap_pairCentralSol_eq_zero hP₁ hP₂ hτ (poseEquiv.symm q'))
    ((contDiff_pairKKTMap P₁ P₂ τ (k := 1)).differentiable one_ne_zero _)
    ((contDiff_pairCentralSol hP₁ hP₂ hτ (k := 1)).differentiable one_ne_zero q)

/-- Explicit sensitivity-matrix formula `D_q γ_τ = -(∂_γ F_τ)⁻¹ ∂_q F_τ` for `pairCentralSol`. -/
theorem coordJacobian_pairCentralSol_eq_sensitivityMatrix {P₁ P₂ : PlacedPolytope}
    (hP₁ : P₁.IsRegular) (hP₂ : P₂.IsRegular) {τ : ℝ} (hτ : 0 < τ) (q : Fin 7 → ℝ) :
    AdjointSensitivity.coordJacobian (fun q' ↦ pairCentralSol P₁ P₂ τ (poseEquiv.symm q')) q =
      AdjointSensitivity.sensitivityMatrix
        (fun γ q' ↦ pairKKTMap P₁ P₂ τ γ (poseEquiv.symm q'))
        (pairCentralSol P₁ P₂ τ (poseEquiv.symm q)) q :=
  AdjointSensitivity.coordJacobian_eq_sensitivityMatrix
    (Filter.Eventually.of_forall fun q' ↦
      pairKKTMap_pairCentralSol_eq_zero hP₁ hP₂ hτ (poseEquiv.symm q'))
    ((contDiff_pairKKTMap P₁ P₂ τ (k := 1)).differentiable one_ne_zero _)
    ((contDiff_pairCentralSol hP₁ hP₂ hτ (k := 1)).differentiable one_ne_zero q)
    (isUnit_partialJacX_pairKKTMap_pairCentralSol hP₁ hP₂ hτ q)

/-- Abstract first-order chain rule `\eqref{firstderw}`:
`D_q (w(γ(q), q)) = ∂_γ w * D_q γ + ∂_q w`. -/
theorem coordJacobian_comp_stateMap_add_comm
    {XIdx UIdx WIdx : Type*} [Fintype XIdx] [Finite UIdx] [Finite WIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    (w : (XIdx → ℝ) → (UIdx → ℝ) → (WIdx → ℝ))
    {γMap : (UIdx → ℝ) → (XIdx → ℝ)} {q : UIdx → ℝ}
    (hw : DifferentiableAt ℝ (Function.uncurry w) (γMap q, q))
    (hγ : DifferentiableAt ℝ γMap q) :
    AdjointSensitivity.coordJacobian (fun q' ↦ w (γMap q') q') q =
      AdjointSensitivity.partialJacX w (γMap q) q * AdjointSensitivity.coordJacobian γMap q +
        AdjointSensitivity.partialJacU w (γMap q) q := by
  rw [AdjointSensitivity.coordJacobian_comp_stateMap hw hγ, add_comm]

/-- First-order Jacobian `\eqref{firstderw}` of the pair-LP contact information map. -/
theorem coordJacobian_contactInfoApprox_eq {P₁ P₂ : PlacedPolytope} (hP₁ : P₁.IsRegular)
    (hP₂ : P₂.IsRegular) {τ : ℝ} (hτ : 0 < τ) (q : Fin 7 → ℝ) :
    AdjointSensitivity.coordJacobian
        (fun q' ↦ contactInfoApprox P₁ P₂ τ (poseEquiv.symm q')) q =
      AdjointSensitivity.partialJacX (fun γ q' ↦ contactInfo P₁ P₂ τ γ (poseEquiv.symm q'))
          (pairCentralSol P₁ P₂ τ (poseEquiv.symm q)) q *
        AdjointSensitivity.coordJacobian
          (fun q' ↦ pairCentralSol P₁ P₂ τ (poseEquiv.symm q')) q +
        AdjointSensitivity.partialJacU (fun γ q' ↦ contactInfo P₁ P₂ τ γ (poseEquiv.symm q'))
          (pairCentralSol P₁ P₂ τ (poseEquiv.symm q)) q :=
  coordJacobian_comp_stateMap_add_comm
    (fun γ q' ↦ contactInfo P₁ P₂ τ γ (poseEquiv.symm q'))
    ((contDiff_contactInfo P₁ P₂ τ (k := 1)).differentiable one_ne_zero _)
    ((contDiff_pairCentralSol hP₁ hP₂ hτ (k := 1)).differentiable one_ne_zero q)

end SmoothnessAndFirstOrder

/-! ### 3. Second-Order Directional Derivatives and Adjoint Equations -/

section SecondOrderDirectional

/-- Second-order total directional derivative `⟨s, D²_{zz} f(z)⟩ = ∑ i, s i • ∇²_{zz} f_i(z)`
(`main.tex:122–125`). -/
@[expose] noncomputable def dirSecondDeriv {ι RIdx : Type*} [Fintype RIdx] [DecidableEq ι]
    (s : RIdx → ℝ) (f : (ι → ℝ) → (RIdx → ℝ)) (z : ι → ℝ) : Matrix ι ι ℝ :=
  ∑ i : RIdx, s i • AdjointSensitivity.coordHessian (fun z' ↦ f z' i) z

/-- Second-order state-state partial directional derivative `⟨s, ∂²_{xx} f(x, u)⟩`. -/
@[expose] noncomputable def dirPartialHessXX {XIdx UIdx RIdx : Type*} [Fintype RIdx]
    [DecidableEq XIdx] (s : RIdx → ℝ) (f : (XIdx → ℝ) → (UIdx → ℝ) → (RIdx → ℝ))
    (x : XIdx → ℝ) (u : UIdx → ℝ) : Matrix XIdx XIdx ℝ :=
  ∑ i : RIdx, s i • AdjointSensitivity.hessXX (fun x' u' ↦ f x' u' i) x u

/-- Second-order state-control partial directional derivative `⟨s, ∂²_{xu} f(x, u)⟩`. -/
@[expose] noncomputable def dirPartialHessXU {XIdx UIdx RIdx : Type*} [Fintype RIdx]
    [DecidableEq XIdx] [DecidableEq UIdx] (s : RIdx → ℝ)
    (f : (XIdx → ℝ) → (UIdx → ℝ) → (RIdx → ℝ)) (x : XIdx → ℝ) (u : UIdx → ℝ) :
    Matrix XIdx UIdx ℝ :=
  ∑ i : RIdx, s i • AdjointSensitivity.hessXU (fun x' u' ↦ f x' u' i) x u

/-- Second-order control-state partial directional derivative `⟨s, ∂²_{ux} f(x, u)⟩`. -/
@[expose] noncomputable def dirPartialHessUX {XIdx UIdx RIdx : Type*} [Fintype RIdx]
    [DecidableEq XIdx] [DecidableEq UIdx] (s : RIdx → ℝ)
    (f : (XIdx → ℝ) → (UIdx → ℝ) → (RIdx → ℝ)) (x : XIdx → ℝ) (u : UIdx → ℝ) :
    Matrix UIdx XIdx ℝ :=
  ∑ i : RIdx, s i • AdjointSensitivity.hessUX (fun x' u' ↦ f x' u' i) x u

/-- Second-order control-control partial directional derivative `⟨s, ∂²_{uu} f(x, u)⟩`. -/
@[expose] noncomputable def dirPartialHessUU {XIdx UIdx RIdx : Type*} [Fintype RIdx]
    [DecidableEq UIdx] (s : RIdx → ℝ) (f : (XIdx → ℝ) → (UIdx → ℝ) → (RIdx → ℝ))
    (x : XIdx → ℝ) (u : UIdx → ℝ) : Matrix UIdx UIdx ℝ :=
  ∑ i : RIdx, s i • AdjointSensitivity.hessUU (fun x' u' ↦ f x' u' i) x u

lemma dirSecondDeriv_def {ι RIdx : Type*} [Fintype RIdx] [DecidableEq ι]
    (s : RIdx → ℝ) (f : (ι → ℝ) → (RIdx → ℝ)) (z : ι → ℝ) :
    dirSecondDeriv s f z =
      ∑ i : RIdx, s i • AdjointSensitivity.coordHessian (fun z' ↦ f z' i) z := rfl

lemma dirPartialHessXX_def {XIdx UIdx RIdx : Type*} [Fintype RIdx] [DecidableEq XIdx]
    (s : RIdx → ℝ) (f : (XIdx → ℝ) → (UIdx → ℝ) → (RIdx → ℝ)) (x : XIdx → ℝ) (u : UIdx → ℝ) :
    dirPartialHessXX s f x u =
      ∑ i : RIdx, s i • AdjointSensitivity.hessXX (fun x' u' ↦ f x' u' i) x u := rfl

lemma dirPartialHessXU_def {XIdx UIdx RIdx : Type*} [Fintype RIdx]
    [DecidableEq XIdx] [DecidableEq UIdx] (s : RIdx → ℝ)
    (f : (XIdx → ℝ) → (UIdx → ℝ) → (RIdx → ℝ)) (x : XIdx → ℝ) (u : UIdx → ℝ) :
    dirPartialHessXU s f x u =
      ∑ i : RIdx, s i • AdjointSensitivity.hessXU (fun x' u' ↦ f x' u' i) x u := rfl

lemma dirPartialHessUX_def {XIdx UIdx RIdx : Type*} [Fintype RIdx]
    [DecidableEq XIdx] [DecidableEq UIdx] (s : RIdx → ℝ)
    (f : (XIdx → ℝ) → (UIdx → ℝ) → (RIdx → ℝ)) (x : XIdx → ℝ) (u : UIdx → ℝ) :
    dirPartialHessUX s f x u =
      ∑ i : RIdx, s i • AdjointSensitivity.hessUX (fun x' u' ↦ f x' u' i) x u := rfl

lemma dirPartialHessUU_def {XIdx UIdx RIdx : Type*} [Fintype RIdx] [DecidableEq UIdx]
    (s : RIdx → ℝ) (f : (XIdx → ℝ) → (UIdx → ℝ) → (RIdx → ℝ)) (x : XIdx → ℝ) (u : UIdx → ℝ) :
    dirPartialHessUU s f x u =
      ∑ i : RIdx, s i • AdjointSensitivity.hessUU (fun x' u' ↦ f x' u' i) x u := rfl

private lemma eventually_diffAt_of_contDiffAt2 {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {z : E}
    (hf : ContDiffAt ℝ 2 f z) : ∀ᶠ z' in 𝓝 z, DifferentiableAt ℝ f z' :=
  ((hf.of_le (by simp : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono fun _ hz' ↦
    hz'.differentiableAt one_ne_zero

private lemma coordJacobian_sum_const_mul {ι κ RIdx : Type*} [Finite ι] [Finite κ]
    [Fintype RIdx] [DecidableEq ι] (s : RIdx → ℝ)
    {G : (ι → ℝ) → (κ → ℝ)} {H : RIdx → (ι → ℝ) → (κ → ℝ)} {z : ι → ℝ}
    (hH : ∀ i k, DifferentiableAt ℝ (fun z' ↦ H i z' k) z)
    (hev : ∀ k, (fun z' ↦ G z' k) =ᶠ[𝓝 z] fun z' ↦ ∑ i : RIdx, s i * H i z' k) :
    AdjointSensitivity.coordJacobian G z =
      ∑ i : RIdx, s i • AdjointSensitivity.coordJacobian (H i) z := by
  cases nonempty_fintype ι; cases nonempty_fintype κ; ext k l
  have hfd : HasFDerivAt (fun z' ↦ ∑ i : RIdx, s i * H i z' k)
      (∑ i : RIdx, s i • fderiv ℝ (fun z' ↦ H i z' k) z) z :=
    HasFDerivAt.fun_sum fun i _ ↦ (hH i k).hasFDerivAt.const_mul (s i)
  rw [AdjointSensitivity.coordJacobian_apply, (hev k).fderiv_eq, hfd.fderiv]
  simp [Matrix.sum_apply, sum_apply, smul_eq_mul]

private lemma coordGrad_dotProduct_const_apply {ι RIdx : Type*} [Finite ι] [Fintype RIdx]
    [DecidableEq ι] {f : (ι → ℝ) → (RIdx → ℝ)} {z : ι → ℝ} (hf : DifferentiableAt ℝ f z)
    (s : RIdx → ℝ) (k : ι) :
    AdjointSensitivity.coordGrad (fun z' ↦ f z' ⬝ᵥ s) z k =
      ∑ i : RIdx, s i * AdjointSensitivity.coordGrad (fun z' ↦ f z' i) z k := by
  rw [AdjointSensitivity.coordGrad_dotProduct_const hf s, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_apply, AdjointSensitivity.coordJacobian_apply,
    AdjointSensitivity.coordGrad_apply, mul_comm]

private lemma differentiableAt_coordGrad_of_contDiffAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : (ι → ℝ) → ℝ} {z : ι → ℝ} (hφ : ContDiffAt ℝ 2 φ z) (k : ι) :
    DifferentiableAt ℝ (fun z' ↦ AdjointSensitivity.coordGrad φ z' k) z := by
  rw [show (fun z' ↦ AdjointSensitivity.coordGrad φ z' k) =
      fun z' ↦ fderiv ℝ φ z' (Pi.single k 1) from
    funext fun z' ↦ AdjointSensitivity.coordGrad_apply φ z' k]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1)).differentiableAt.comp z
    ((hφ.fderiv_right (le_rfl : (1 + 1 : ℕ∞ω) ≤ 2)).differentiableAt one_ne_zero)

private lemma differentiableAt_partialGradX_of_contDiffAt {XIdx UIdx : Type*} [Fintype XIdx]
    [Fintype UIdx] [DecidableEq XIdx] (φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) {x : XIdx → ℝ}
    {u : UIdx → ℝ} (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (x, u)) (i : XIdx) :
    DifferentiableAt ℝ (fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦
      AdjointSensitivity.partialGradX φ q.1 q.2 i) (x, u) := by
  have hfd := (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ), (0 : UIdx → ℝ))).hasFDerivAt.comp
    (x, u) ((hφ.fderiv_right (le_rfl : (1 + 1 : ℕ∞ω) ≤ 2)).differentiableAt one_ne_zero).hasFDerivAt
  refine (hfd.congr_of_eventuallyEq
    ((eventually_diffAt_of_contDiffAt2 hφ).mono fun p hp ↦ ?_)).differentiableAt
  have hx : HasFDerivAt (fun x' ↦ φ x' p.2)
      ((fderiv ℝ (Function.uncurry φ) p).comp (.inl ℝ _ _)) p.1 :=
    HasFDerivAt.comp (g := Function.uncurry φ) (f := fun x' ↦ (x', p.2)) p.1 hp.hasFDerivAt
      ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))
  rw [AdjointSensitivity.partialGradX_apply, hx.fderiv]; rfl

private lemma differentiableAt_partialGradU_of_contDiffAt {XIdx UIdx : Type*} [Fintype XIdx]
    [Fintype UIdx] [DecidableEq UIdx] (φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) {x : XIdx → ℝ}
    {u : UIdx → ℝ} (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (x, u)) (j : UIdx) :
    DifferentiableAt ℝ (fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦
      AdjointSensitivity.partialGradU φ q.1 q.2 j) (x, u) := by
  have hfd := (ContinuousLinearMap.apply ℝ ℝ ((0 : XIdx → ℝ), Pi.single j (1 : ℝ))).hasFDerivAt.comp
    (x, u) ((hφ.fderiv_right (le_rfl : (1 + 1 : ℕ∞ω) ≤ 2)).differentiableAt one_ne_zero).hasFDerivAt
  refine (hfd.congr_of_eventuallyEq
    ((eventually_diffAt_of_contDiffAt2 hφ).mono fun p hp ↦ ?_)).differentiableAt
  have hu : HasFDerivAt (fun u' ↦ φ p.1 u')
      ((fderiv ℝ (Function.uncurry φ) p).comp (.inr ℝ _ _)) p.2 :=
    HasFDerivAt.comp (g := Function.uncurry φ) (f := fun u' ↦ (p.1, u')) p.2 hp.hasFDerivAt
      ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
  rw [AdjointSensitivity.partialGradU_apply, hu.fderiv]; rfl

/-- For a $C^2$ vector map, `dirSecondDeriv s f z` equals `coordHessian (fun z' ↦ f z' ⬝ᵥ s) z`. -/
theorem dirSecondDeriv_eq_coordHessian_dotProduct {ι RIdx : Type*} [Fintype ι] [Fintype RIdx]
    [DecidableEq ι] (s : RIdx → ℝ) {f : (ι → ℝ) → (RIdx → ℝ)} {z : ι → ℝ}
    (hf : ContDiffAt ℝ 2 f z) :
    dirSecondDeriv s f z = AdjointSensitivity.coordHessian (fun z' ↦ f z' ⬝ᵥ s) z :=
  (coordJacobian_sum_const_mul s
    (H := fun i z' ↦ AdjointSensitivity.coordGrad (fun z'' ↦ f z'' i) z')
    (fun i k ↦ differentiableAt_coordGrad_of_contDiffAt (contDiffAt_pi.mp hf i) k)
    (fun k ↦ (eventually_diffAt_of_contDiffAt2 hf).mono fun _ hz' ↦
      coordGrad_dotProduct_const_apply hz' s k)).symm

theorem dirPartialHessXX_eq_hessXX_dotProduct {XIdx UIdx RIdx : Type*} [Fintype XIdx]
    [Fintype UIdx] [Fintype RIdx] [DecidableEq XIdx] (s : RIdx → ℝ)
    {f : (XIdx → ℝ) → (UIdx → ℝ) → (RIdx → ℝ)} {x : XIdx → ℝ} {u : UIdx → ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, u)) :
    dirPartialHessXX s f x u =
      AdjointSensitivity.hessXX (fun x' u' ↦ f x' u' ⬝ᵥ s) x u := by
  have hpi := eventually_diffAt_of_contDiffAt2 (hf.comp x (contDiffAt_id.prodMk contDiffAt_const))
  refine (coordJacobian_sum_const_mul s (fun i k ↦ ?_)
    (fun k ↦ hpi.mono fun _ hx' ↦ coordGrad_dotProduct_const_apply hx' s k)).symm
  exact (differentiableAt_partialGradX_of_contDiffAt (fun x'' u'' ↦ f x'' u'' i)
    (contDiffAt_pi.mp hf i) k).comp (f := fun x' ↦ (x', u)) x
      (differentiableAt_id.prodMk (differentiableAt_const u))

theorem dirPartialHessXU_eq_hessXU_dotProduct {XIdx UIdx RIdx : Type*} [Fintype XIdx]
    [Fintype UIdx] [Fintype RIdx] [DecidableEq XIdx] [DecidableEq UIdx] (s : RIdx → ℝ)
    {f : (XIdx → ℝ) → (UIdx → ℝ) → (RIdx → ℝ)} {x : XIdx → ℝ} {u : UIdx → ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, u)) :
    dirPartialHessXU s f x u =
      AdjointSensitivity.hessXU (fun x' u' ↦ f x' u' ⬝ᵥ s) x u := by
  have hslice : ∀ᶠ u' in 𝓝 u, DifferentiableAt ℝ (fun x'' ↦ f x'' u') x :=
    ((continuousAt_const.prodMk continuousAt_id).eventually
      (eventually_diffAt_of_contDiffAt2 hf)).mono fun u' hu' ↦
        DifferentiableAt.comp (g := Function.uncurry f) (f := fun x'' ↦ (x'', u')) x hu'
          (differentiableAt_id.prodMk (differentiableAt_const u'))
  refine (coordJacobian_sum_const_mul s (fun i k ↦ ?_)
    (fun k ↦ hslice.mono fun _ hu' ↦ coordGrad_dotProduct_const_apply hu' s k)).symm
  exact (differentiableAt_partialGradX_of_contDiffAt (fun x'' u'' ↦ f x'' u'' i)
    (contDiffAt_pi.mp hf i) k).comp (f := fun u' ↦ (x, u')) u
      ((differentiableAt_const x).prodMk differentiableAt_id)

theorem dirPartialHessUX_eq_hessUX_dotProduct {XIdx UIdx RIdx : Type*} [Fintype XIdx]
    [Fintype UIdx] [Fintype RIdx] [DecidableEq XIdx] [DecidableEq UIdx] (s : RIdx → ℝ)
    {f : (XIdx → ℝ) → (UIdx → ℝ) → (RIdx → ℝ)} {x : XIdx → ℝ} {u : UIdx → ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, u)) :
    dirPartialHessUX s f x u =
      AdjointSensitivity.hessUX (fun x' u' ↦ f x' u' ⬝ᵥ s) x u := by
  have hslice : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ (fun u'' ↦ f x' u'') u :=
    ((continuousAt_id.prodMk continuousAt_const).eventually
      (eventually_diffAt_of_contDiffAt2 hf)).mono fun x' hx' ↦
        DifferentiableAt.comp (g := Function.uncurry f) (f := fun u'' ↦ (x', u'')) u hx'
          ((differentiableAt_const x').prodMk differentiableAt_id)
  refine (coordJacobian_sum_const_mul s (fun i k ↦ ?_)
    (fun k ↦ hslice.mono fun _ hx' ↦ coordGrad_dotProduct_const_apply hx' s k)).symm
  exact (differentiableAt_partialGradU_of_contDiffAt (fun x'' u'' ↦ f x'' u'' i)
    (contDiffAt_pi.mp hf i) k).comp (f := fun x' ↦ (x', u)) x
      (differentiableAt_id.prodMk (differentiableAt_const u))

theorem dirPartialHessUU_eq_hessUU_dotProduct {XIdx UIdx RIdx : Type*} [Fintype XIdx]
    [Fintype UIdx] [Fintype RIdx] [DecidableEq UIdx] (s : RIdx → ℝ)
    {f : (XIdx → ℝ) → (UIdx → ℝ) → (RIdx → ℝ)} {x : XIdx → ℝ} {u : UIdx → ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, u)) :
    dirPartialHessUU s f x u =
      AdjointSensitivity.hessUU (fun x' u' ↦ f x' u' ⬝ᵥ s) x u := by
  have hpi := eventually_diffAt_of_contDiffAt2 (hf.comp u (contDiffAt_const.prodMk contDiffAt_id))
  refine (coordJacobian_sum_const_mul s (fun i k ↦ ?_)
    (fun k ↦ hpi.mono fun _ hu' ↦ coordGrad_dotProduct_const_apply hu' s k)).symm
  exact (differentiableAt_partialGradU_of_contDiffAt (fun x'' u'' ↦ f x'' u'' i)
    (contDiffAt_pi.mp hf i) k).comp (f := fun u' ↦ (x, u')) u
      ((differentiableAt_const x).prodMk differentiableAt_id)

private lemma hasFDerivAt_dotProduct_const {XIdx : Type*} [Fintype XIdx] (s x : XIdx → ℝ) :
    HasFDerivAt (fun x' : XIdx → ℝ ↦ x' ⬝ᵥ s)
      (∑ i : XIdx, s i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : XIdx ↦ ℝ) i) x := by
  have hsum : (fun x' : XIdx → ℝ ↦ x' ⬝ᵥ s) =
      fun x' ↦ ∑ i : XIdx, s i * ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i x' := by
    ext x'; simp [dotProduct, mul_comm]
  rw [hsum]; exact HasFDerivAt.fun_sum
    fun i _ ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).hasFDerivAt.const_mul (s i)

private lemma coordGrad_dotProduct_linear {XIdx : Type*} [Fintype XIdx] [DecidableEq XIdx]
    (s x : XIdx → ℝ) : AdjointSensitivity.coordGrad (fun x' : XIdx → ℝ ↦ x' ⬝ᵥ s) x = s := by
  ext j; rw [AdjointSensitivity.coordGrad_apply, (hasFDerivAt_dotProduct_const s x).fderiv]
  simp [Pi.single_apply]

private lemma isFirstOrderAdjoint_linear_iff {XIdx UIdx : Type*} [Fintype XIdx] [DecidableEq XIdx]
    (F : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)) (x : XIdx → ℝ) (u : UIdx → ℝ)
    (s_γ r_γ : XIdx → ℝ) :
    AdjointSensitivity.IsFirstOrderAdjoint (fun x' _ ↦ x' ⬝ᵥ s_γ) F x u r_γ ↔
      (AdjointSensitivity.partialJacX F x u)ᵀ *ᵥ r_γ = -s_γ := by
  rw [AdjointSensitivity.isFirstOrderAdjoint_iff, AdjointSensitivity.partialGradX_def,
    coordGrad_dotProduct_linear]

/-- Unique solvability `\eqref{secondderadjeq}` of `(∂_γ F)ᵀ r_γ = -s_γ`. -/
theorem existsUnique_secondOrderAdjoint_eq {XIdx UIdx : Type*} [Fintype XIdx] [DecidableEq XIdx]
    (F : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)) {x : XIdx → ℝ} {u : UIdx → ℝ}
    (hJ : IsUnit (AdjointSensitivity.partialJacX F x u)) (s_γ : XIdx → ℝ) :
    ∃! r_γ : XIdx → ℝ, (AdjointSensitivity.partialJacX F x u)ᵀ *ᵥ r_γ = -s_γ := by
  simpa only [isFirstOrderAdjoint_linear_iff] using
    AdjointSensitivity.existsUnique_isFirstOrderAdjoint (fun x' (_ : UIdx → ℝ) ↦ x' ⬝ᵥ s_γ) hJ

private lemma contDiffAt_linear_dot {XIdx UIdx : Type*} [Fintype XIdx] [Fintype UIdx]
    (s : XIdx → ℝ) (p : (XIdx → ℝ) × (UIdx → ℝ)) :
    ContDiffAt ℝ 2 (Function.uncurry fun (x' : XIdx → ℝ) (_ : UIdx → ℝ) ↦ x' ⬝ᵥ s) p := by
  have hsum : (Function.uncurry fun (x' : XIdx → ℝ) (_ : UIdx → ℝ) ↦ x' ⬝ᵥ s) =
      fun q ↦ ∑ i : XIdx, s i * (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (XIdx → ℝ) (UIdx → ℝ)) q := by
    ext q; simp [Function.uncurry, dotProduct, mul_comm]
  rw [hsum]
  exact ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (ContinuousLinearMap.contDiff _).contDiffAt

private lemma hess_linearX_add_add_fnU {XIdx UIdx : Type*} [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx] {φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {ψ : (UIdx → ℝ) → ℝ}
    {x : XIdx → ℝ} {u : UIdx → ℝ}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (x, u)) (hψ : ContDiffAt ℝ 2 ψ u) (a : XIdx → ℝ) :
    let Φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ := fun x' u' ↦ x' ⬝ᵥ a + φ x' u' + ψ u'
    AdjointSensitivity.hessUU Φ x u =
        AdjointSensitivity.hessUU φ x u + AdjointSensitivity.coordHessian ψ u ∧
      AdjointSensitivity.hessUX Φ x u = AdjointSensitivity.hessUX φ x u ∧
      AdjointSensitivity.hessXU Φ x u = AdjointSensitivity.hessXU φ x u ∧
      AdjointSensitivity.hessXX Φ x u = AdjointSensitivity.hessXX φ x u := by
  have hevU : ∀ᶠ p : (XIdx → ℝ) × (UIdx → ℝ) in 𝓝 (x, u), ∀ k,
      AdjointSensitivity.partialGradU (fun x'' u'' ↦ x'' ⬝ᵥ a + φ x'' u'' + ψ u'') p.1 p.2 k =
        AdjointSensitivity.partialGradU φ p.1 p.2 k + AdjointSensitivity.coordGrad ψ p.2 k := by
    filter_upwards [eventually_diffAt_of_contDiffAt2 hφ,
      continuousAt_snd.eventually (eventually_diffAt_of_contDiffAt2 hψ)] with p hp hψp k
    have hpu : DifferentiableAt ℝ (fun u'' ↦ φ p.1 u'') p.2 :=
      DifferentiableAt.comp (g := Function.uncurry φ) (f := fun u'' ↦ (p.1, u'')) p.2 hp
        ((differentiableAt_const p.1).prodMk differentiableAt_id)
    have h1 : AdjointSensitivity.coordGrad (fun u' ↦ (p.1 ⬝ᵥ a + φ p.1 u') + ψ u') p.2 =
        AdjointSensitivity.coordGrad (fun u' ↦ p.1 ⬝ᵥ a + φ p.1 u') p.2 +
          AdjointSensitivity.coordGrad ψ p.2 :=
      AdjointSensitivity.coordGrad_add ((differentiableAt_const _).add hpu) hψp
    have h2 : AdjointSensitivity.coordGrad (fun u' ↦ p.1 ⬝ᵥ a + φ p.1 u') p.2 =
        AdjointSensitivity.coordGrad (fun _ ↦ p.1 ⬝ᵥ a) p.2 +
          AdjointSensitivity.coordGrad (fun u' ↦ φ p.1 u') p.2 :=
      AdjointSensitivity.coordGrad_add (differentiableAt_const _) hpu
    rw [AdjointSensitivity.partialGradU_def, h1, h2, AdjointSensitivity.coordGrad_const, zero_add]
    rfl
  have hevX : ∀ᶠ p : (XIdx → ℝ) × (UIdx → ℝ) in 𝓝 (x, u), ∀ k,
      AdjointSensitivity.partialGradX (fun x'' u'' ↦ x'' ⬝ᵥ a + φ x'' u'' + ψ u'') p.1 p.2 k =
        a k + AdjointSensitivity.partialGradX φ p.1 p.2 k := by
    filter_upwards [eventually_diffAt_of_contDiffAt2 hφ] with p hp k
    have hpx : DifferentiableAt ℝ (fun x'' ↦ φ x'' p.2) p.1 :=
      DifferentiableAt.comp (g := Function.uncurry φ) (f := fun x'' ↦ (x'', p.2)) p.1 hp
        (differentiableAt_id.prodMk (differentiableAt_const p.2))
    have h1 : AdjointSensitivity.coordGrad (fun x' ↦ (x' ⬝ᵥ a + φ x' p.2) + ψ p.2) p.1 =
        AdjointSensitivity.coordGrad (fun x' ↦ x' ⬝ᵥ a + φ x' p.2) p.1 +
          AdjointSensitivity.coordGrad (fun _ ↦ ψ p.2) p.1 :=
      AdjointSensitivity.coordGrad_add
        ((hasFDerivAt_dotProduct_const a p.1).differentiableAt.add hpx) (differentiableAt_const _)
    have h2 : AdjointSensitivity.coordGrad (fun x' ↦ x' ⬝ᵥ a + φ x' p.2) p.1 =
        AdjointSensitivity.coordGrad (fun x' ↦ x' ⬝ᵥ a) p.1 +
          AdjointSensitivity.coordGrad (fun x' ↦ φ x' p.2) p.1 :=
      AdjointSensitivity.coordGrad_add (hasFDerivAt_dotProduct_const a p.1).differentiableAt hpx
    rw [AdjointSensitivity.partialGradX_def, h1, AdjointSensitivity.coordGrad_const, add_zero, h2,
      coordGrad_dotProduct_linear]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext k l
  · have hd1 : DifferentiableAt ℝ (fun u' ↦ AdjointSensitivity.partialGradU φ x u' k) u :=
      (differentiableAt_partialGradU_of_contDiffAt φ hφ k).comp (f := fun u' ↦ (x, u')) u
        ((differentiableAt_const x).prodMk differentiableAt_id)
    have heq : (fun u' ↦ AdjointSensitivity.partialGradU
        (fun x'' u'' ↦ x'' ⬝ᵥ a + φ x'' u'' + ψ u'') x u' k) =ᶠ[𝓝 u]
        fun u' ↦ AdjointSensitivity.partialGradU φ x u' k + AdjointSensitivity.coordGrad ψ u' k :=
      Filter.Eventually.mono
        ((continuousAt_const.prodMk continuousAt_id :
          ContinuousAt (fun u' ↦ (x, u')) u).eventually hevU) fun _ h ↦ h k
    rw [AdjointSensitivity.hessUU_apply, heq.fderiv_eq,
      (hd1.hasFDerivAt.fun_add
        (differentiableAt_coordGrad_of_contDiffAt hψ k).hasFDerivAt).fderiv]
    rfl
  · have heq : (fun x' ↦ AdjointSensitivity.partialGradU
        (fun x'' u'' ↦ x'' ⬝ᵥ a + φ x'' u'' + ψ u'') x' u k) =ᶠ[𝓝 x]
        fun x' ↦ AdjointSensitivity.partialGradU φ x' u k + AdjointSensitivity.coordGrad ψ u k :=
      Filter.Eventually.mono
        ((continuousAt_id.prodMk continuousAt_const :
          ContinuousAt (fun x' ↦ (x', u)) x).eventually hevU) fun _ h ↦ h k
    rw [AdjointSensitivity.hessUX_apply, AdjointSensitivity.hessUX_apply, heq.fderiv_eq,
      fderiv_add_const]
  · have heq : (fun u' ↦ AdjointSensitivity.partialGradX
        (fun x'' u'' ↦ x'' ⬝ᵥ a + φ x'' u'' + ψ u'') x u' k) =ᶠ[𝓝 u]
        fun u' ↦ a k + AdjointSensitivity.partialGradX φ x u' k :=
      Filter.Eventually.mono
        ((continuousAt_const.prodMk continuousAt_id :
          ContinuousAt (fun u' ↦ (x, u')) u).eventually hevX) fun _ h ↦ h k
    rw [AdjointSensitivity.hessXU_apply, AdjointSensitivity.hessXU_apply, heq.fderiv_eq,
      fderiv_const_add]
  · have heq : (fun x' ↦ AdjointSensitivity.partialGradX
        (fun x'' u'' ↦ x'' ⬝ᵥ a + φ x'' u'' + ψ u'') x' u k) =ᶠ[𝓝 x]
        fun x' ↦ a k + AdjointSensitivity.partialGradX φ x' u k :=
      Filter.Eventually.mono
        ((continuousAt_id.prodMk continuousAt_const :
          ContinuousAt (fun x' ↦ (x', u)) x).eventually hevX) fun _ h ↦ h k
    rw [AdjointSensitivity.hessXX_apply, AdjointSensitivity.hessXX_apply, heq.fderiv_eq,
      fderiv_const_add]

/-- Abstract `\eqref{secondderfF}`: for `r_γ` solving `(∂_γ F)ᵀ r_γ = -s_γ`,
`⟨s_γ, D²_{qq} γ⟩` equals the 4 partial directional second derivatives of `F` seeded by `r_γ`,
deduced from `AdjointSensitivity.coordHessian_reduced_eq_congruence`. -/
theorem dirSecondDeriv_implicit_eq
    {XIdx UIdx : Type*} [Fintype XIdx] [Fintype UIdx] [DecidableEq XIdx] [DecidableEq UIdx]
    {F : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)} {W : Set (UIdx → ℝ)}
    {γMap : (UIdx → ℝ) → (XIdx → ℝ)} {q : UIdx → ℝ} {s_γ r_γ : XIdx → ℝ}
    (hW : IsOpen W) (hq : q ∈ W) (hF : ContDiffAt ℝ 2 (Function.uncurry F) (γMap q, q))
    (hγ : ContDiffOn ℝ 2 γMap W) (hF_zero : ∀ q' ∈ W, F (γMap q') q' = 0)
    (hJ : IsUnit (AdjointSensitivity.partialJacX F (γMap q) q))
    (hr : (AdjointSensitivity.partialJacX F (γMap q) q)ᵀ *ᵥ r_γ = -s_γ) :
    dirSecondDeriv s_γ γMap q =
      dirPartialHessUU r_γ F (γMap q) q +
        dirPartialHessUX r_γ F (γMap q) q * AdjointSensitivity.coordJacobian γMap q +
        (AdjointSensitivity.coordJacobian γMap q)ᵀ * dirPartialHessXU r_γ F (γMap q) q +
        (AdjointSensitivity.coordJacobian γMap q)ᵀ *
          dirPartialHessXX r_γ F (γMap q) q * AdjointSensitivity.coordJacobian γMap q := by
  let c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ := fun x' _ ↦ x' ⬝ᵥ s_γ
  have hcongr := AdjointSensitivity.coordHessian_reduced_eq_congruence hW hq
    (contDiffAt_linear_dot s_γ _) hF hγ hF_zero hJ
  have hlam : AdjointSensitivity.firstOrderAdjoint c F (γMap q) q = r_γ :=
    ((AdjointSensitivity.eq_firstOrderAdjoint_iff_isFirstOrderAdjoint hJ).mpr
      ((isFirstOrderAdjoint_linear_iff F (γMap q) q s_γ r_γ).mpr hr)).symm
  have hF_dot : ContDiffAt ℝ 2 (Function.uncurry fun x' u' ↦ F x' u' ⬝ᵥ r_γ) (γMap q, q) := by
    have hsum : (Function.uncurry fun x' u' ↦ F x' u' ⬝ᵥ r_γ) =
        fun p ↦ ∑ i : XIdx, r_γ i * Function.uncurry F p i := by
      ext p; simp [Function.uncurry, dotProduct, mul_comm]
    rw [hsum]; exact ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (contDiffAt_pi.mp hF i)
  have hhess := hess_linearX_add_add_fnU hF_dot (contDiffAt_const (c := (0 : ℝ))) s_γ
  have hzero_hess : AdjointSensitivity.coordHessian (fun _ : UIdx → ℝ ↦ (0 : ℝ)) q = 0 := by
    ext i j; simp [AdjointSensitivity.coordHessian_apply]
  have hS : AdjointSensitivity.sensitivityMatrix F (γMap q) q =
      AdjointSensitivity.coordJacobian γMap q :=
    (AdjointSensitivity.coordJacobian_eq_sensitivityMatrix
      (Filter.Eventually.mono (hW.mem_nhds hq) hF_zero) (hF.differentiableAt two_ne_zero)
      ((hγ.contDiffAt (hW.mem_nhds hq)).differentiableAt two_ne_zero) hJ).symm
  have hlhs : AdjointSensitivity.coordHessian (fun q' ↦ c (γMap q') q') q =
      dirSecondDeriv s_γ γMap q :=
    (dirSecondDeriv_eq_coordHessian_dotProduct s_γ (hγ.contDiffAt (hW.mem_nhds hq))).symm
  have hlag : (fun x' u' ↦ AdjointSensitivity.reducedLagrangian
      (fun x' _ ↦ x' ⬝ᵥ s_γ) F x' u' r_γ) =
      fun x' u' ↦ x' ⬝ᵥ s_γ + F x' u' ⬝ᵥ r_γ + 0 := by
    ext x' u'; simp [AdjointSensitivity.reducedLagrangian_def]
  dsimp only at hcongr hhess
  rw [hlhs, hlam, hS, hlag, hhess.1, hhess.2.1, hhess.2.2.1, hhess.2.2.2, hzero_hess, add_zero,
    ← dirPartialHessUU_eq_hessUU_dotProduct r_γ hF, ← dirPartialHessUX_eq_hessUX_dotProduct r_γ hF,
    ← dirPartialHessXU_eq_hessXU_dotProduct r_γ hF, ← dirPartialHessXX_eq_hessXX_dotProduct r_γ hF]
    at hcongr
  exact hcongr

/-- Abstract `\eqref{secondderw}`: second-order directional derivative of `w(γ(q), q)` wrt `s_w`,
deduced cleanly from `AdjointSensitivity.coordHessian_reduced_eq_congruence`. -/
theorem dirSecondDeriv_comp_stateMap
    {XIdx UIdx WIdx : Type*} [Fintype XIdx] [Fintype UIdx] [Fintype WIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    (w : (XIdx → ℝ) → (UIdx → ℝ) → (WIdx → ℝ)) {W : Set (UIdx → ℝ)}
    {γMap : (UIdx → ℝ) → (XIdx → ℝ)} {q : UIdx → ℝ} (s_w : WIdx → ℝ)
    (hW : IsOpen W) (hq : q ∈ W) (hw : ContDiffAt ℝ 2 (Function.uncurry w) (γMap q, q))
    (hγ : ContDiffOn ℝ 2 γMap W) :
    let s_γ := (AdjointSensitivity.partialJacX w (γMap q) q)ᵀ *ᵥ s_w
    dirSecondDeriv s_w (fun q' ↦ w (γMap q') q') q =
      dirPartialHessUU s_w w (γMap q) q +
        dirPartialHessUX s_w w (γMap q) q * AdjointSensitivity.coordJacobian γMap q +
        (AdjointSensitivity.coordJacobian γMap q)ᵀ * dirPartialHessXU s_w w (γMap q) q +
        (AdjointSensitivity.coordJacobian γMap q)ᵀ *
          dirPartialHessXX s_w w (γMap q) q * AdjointSensitivity.coordJacobian γMap q +
        dirSecondDeriv s_γ γMap q := by
  intro s_γ
  let c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ := fun x' u' ↦ w x' u' ⬝ᵥ s_w
  let g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ) := fun x' u' ↦ x' - γMap u'
  have hc : ContDiffAt ℝ 2 (Function.uncurry c) (γMap q, q) := by
    have hsum : Function.uncurry c = fun p ↦ ∑ i : WIdx, s_w i * Function.uncurry w p i := by
      ext p; simp [c, Function.uncurry, dotProduct, mul_comm]
    rw [hsum]; exact ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (contDiffAt_pi.mp hw i)
  have hg : ContDiffAt ℝ 2 (Function.uncurry g) (γMap q, q) :=
    contDiffAt_fst.sub ((hγ.contDiffAt (hW.mem_nhds hq)).comp (γMap q, q) contDiffAt_snd)
  have hg_zero : ∀ q' ∈ W, g (γMap q') q' = 0 := fun q' _ ↦ sub_self _
  have hJX : AdjointSensitivity.partialJacX g (γMap q) q = 1 := by
    have hfd : HasFDerivAt (fun x'' : XIdx → ℝ ↦ x'' - γMap q)
        (ContinuousLinearMap.id ℝ (XIdx → ℝ)) (γMap q) := (hasFDerivAt_id (γMap q)).sub_const _
    ext i j; rw [AdjointSensitivity.partialJacX_def,
      AdjointSensitivity.coordJacobian_apply_eq_fderiv hfd.differentiableAt, hfd.fderiv]
    simp [Matrix.one_apply, Pi.single_apply]
  have hJ : IsUnit (AdjointSensitivity.partialJacX g (γMap q) q) := by rw [hJX]; exact isUnit_one
  have hcongr := AdjointSensitivity.coordHessian_reduced_eq_congruence hW hq hc hg hγ hg_zero hJ
  have hlam : AdjointSensitivity.firstOrderAdjoint c g (γMap q) q = -s_γ := by
    have hgrad : AdjointSensitivity.partialGradX c (γMap q) q = s_γ := by
      have hwX : DifferentiableAt ℝ (fun x' ↦ w x' q) (γMap q) :=
        DifferentiableAt.comp (g := Function.uncurry w) (f := fun x' ↦ (x', q)) (γMap q)
          (hw.differentiableAt two_ne_zero) (differentiableAt_id.prodMk (differentiableAt_const q))
      rw [AdjointSensitivity.partialGradX_def]
      exact AdjointSensitivity.coordGrad_dotProduct_const hwX s_w
    rw [AdjointSensitivity.firstOrderAdjoint_def, hJX, hgrad, Matrix.transpose_one, inv_one,
      Matrix.neg_mulVec, Matrix.one_mulVec]
  have hS : AdjointSensitivity.sensitivityMatrix g (γMap q) q =
      AdjointSensitivity.coordJacobian γMap q :=
    (AdjointSensitivity.coordJacobian_eq_sensitivityMatrix
      (Filter.Eventually.mono (hW.mem_nhds hq) hg_zero) (hg.differentiableAt two_ne_zero)
      ((hγ.contDiffAt (hW.mem_nhds hq)).differentiableAt two_ne_zero) hJ).symm
  have hcomp_cd : ContDiffAt ℝ 2 (fun q' ↦ w (γMap q') q') q :=
    ContDiffAt.comp (g := Function.uncurry w) (f := fun q' ↦ (γMap q', q')) q hw
      ((hγ.contDiffAt (hW.mem_nhds hq)).prodMk (contDiffAt_id : ContDiffAt ℝ 2 (fun q' ↦ q') q))
  have hlhs : AdjointSensitivity.coordHessian (fun q' ↦ c (γMap q') q') q =
      dirSecondDeriv s_w (fun q' ↦ w (γMap q') q') q :=
    (dirSecondDeriv_eq_coordHessian_dotProduct s_w hcomp_cd).symm
  have hγ_dot_cd : ContDiffAt ℝ 2 (fun q' ↦ γMap q' ⬝ᵥ s_γ) q := by
    have hsum : (fun q' ↦ γMap q' ⬝ᵥ s_γ) = fun q' ↦ ∑ i : XIdx, s_γ i * γMap q' i := by
      ext q'; simp [dotProduct, mul_comm]
    rw [hsum]; exact ContDiffAt.sum fun i _ ↦
      contDiffAt_const.mul (contDiffAt_pi.mp (hγ.contDiffAt (hW.mem_nhds hq)) i)
  have hhess := hess_linearX_add_add_fnU hc hγ_dot_cd (-s_γ)
  have hlag : (fun x' u' ↦ AdjointSensitivity.reducedLagrangian
      (fun x' u' ↦ w x' u' ⬝ᵥ s_w) (fun x' u' ↦ x' - γMap u') x' u' (-s_γ)) =
      fun x' u' ↦ x' ⬝ᵥ (-s_γ) + c x' u' + γMap u' ⬝ᵥ s_γ := by
    ext x' u'; simp only [AdjointSensitivity.reducedLagrangian_def, c, dotProduct_neg,
      sub_dotProduct]; ring
  dsimp only at hcongr hhess
  rw [hlhs, hlam, hS, hlag, hhess.1, hhess.2.1, hhess.2.2.1, hhess.2.2.2,
    ← dirSecondDeriv_eq_coordHessian_dotProduct s_γ (hγ.contDiffAt (hW.mem_nhds hq)),
    ← dirPartialHessUU_eq_hessUU_dotProduct s_w hw, ← dirPartialHessUX_eq_hessUX_dotProduct s_w hw,
    ← dirPartialHessXU_eq_hessXU_dotProduct s_w hw, ← dirPartialHessXX_eq_hessXX_dotProduct s_w hw]
    at hcongr
  rw [hcongr]; abel

/-- Unique solvability `\eqref{secondderadjeq}` for the pair-LP KKT system. -/
theorem existsUnique_secondOrderContactAdjoint {P₁ P₂ : PlacedPolytope} (hP₁ : P₁.IsRegular)
    (hP₂ : P₂.IsRegular) {τ : ℝ} (hτ : 0 < τ) (q : Fin 7 → ℝ) (s_w : Fin 8 → ℝ) :
    let F := fun γ q' ↦ pairKKTMap P₁ P₂ τ γ (poseEquiv.symm q')
    let w := fun γ q' ↦ contactInfo P₁ P₂ τ γ (poseEquiv.symm q')
    let γ₀ := pairCentralSol P₁ P₂ τ (poseEquiv.symm q)
    let s_γ := (AdjointSensitivity.partialJacX w γ₀ q)ᵀ *ᵥ s_w
    ∃! r_γ, (AdjointSensitivity.partialJacX F γ₀ q)ᵀ *ᵥ r_γ = -s_γ :=
  existsUnique_secondOrderAdjoint_eq _ (isUnit_partialJacX_pairKKTMap_pairCentralSol hP₁ hP₂ hτ q) _

/-- Pair-LP specialization of `\eqref{secondderfF}`. -/
theorem dirSecondDeriv_pairCentralSol {P₁ P₂ : PlacedPolytope} (hP₁ : P₁.IsRegular)
    (hP₂ : P₂.IsRegular) {τ : ℝ} (hτ : 0 < τ) (q : Fin 7 → ℝ)
    (s_γ r_γ : Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ)
    (hr : (AdjointSensitivity.partialJacX
      (fun γ q' ↦ pairKKTMap P₁ P₂ τ γ (poseEquiv.symm q'))
      (pairCentralSol P₁ P₂ τ (poseEquiv.symm q)) q)ᵀ *ᵥ r_γ = -s_γ) :
    let F := fun γ q' ↦ pairKKTMap P₁ P₂ τ γ (poseEquiv.symm q')
    let γMap := fun q' ↦ pairCentralSol P₁ P₂ τ (poseEquiv.symm q')
    dirSecondDeriv s_γ γMap q =
      dirPartialHessUU r_γ F (γMap q) q +
        dirPartialHessUX r_γ F (γMap q) q * AdjointSensitivity.coordJacobian γMap q +
        (AdjointSensitivity.coordJacobian γMap q)ᵀ * dirPartialHessXU r_γ F (γMap q) q +
        (AdjointSensitivity.coordJacobian γMap q)ᵀ *
          dirPartialHessXX r_γ F (γMap q) q * AdjointSensitivity.coordJacobian γMap q :=
  dirSecondDeriv_implicit_eq isOpen_univ (Set.mem_univ q)
    ((contDiff_pairKKTMap P₁ P₂ τ (k := 2)).contDiffAt)
    (contDiff_pairCentralSol hP₁ hP₂ hτ).contDiffOn
    (fun q' _ ↦ pairKKTMap_pairCentralSol_eq_zero hP₁ hP₂ hτ (poseEquiv.symm q'))
    (isUnit_partialJacX_pairKKTMap_pairCentralSol hP₁ hP₂ hτ q) hr

/-- Pair-LP specialization of `\eqref{secondderw}`. -/
theorem dirSecondDeriv_contactInfoApprox {P₁ P₂ : PlacedPolytope} (hP₁ : P₁.IsRegular)
    (hP₂ : P₂.IsRegular) {τ : ℝ} (hτ : 0 < τ) (q : Fin 7 → ℝ) (s_w : Fin 8 → ℝ) :
    let w := fun γ q' ↦ contactInfo P₁ P₂ τ γ (poseEquiv.symm q')
    let γMap := fun q' ↦ pairCentralSol P₁ P₂ τ (poseEquiv.symm q')
    let s_γ := (AdjointSensitivity.partialJacX w (γMap q) q)ᵀ *ᵥ s_w
    dirSecondDeriv s_w (fun q' ↦ contactInfoApprox P₁ P₂ τ (poseEquiv.symm q')) q =
      dirPartialHessUU s_w w (γMap q) q +
        dirPartialHessUX s_w w (γMap q) q * AdjointSensitivity.coordJacobian γMap q +
        (AdjointSensitivity.coordJacobian γMap q)ᵀ * dirPartialHessXU s_w w (γMap q) q +
        (AdjointSensitivity.coordJacobian γMap q)ᵀ *
          dirPartialHessXX s_w w (γMap q) q * AdjointSensitivity.coordJacobian γMap q +
        dirSecondDeriv s_γ γMap q :=
  dirSecondDeriv_comp_stateMap (fun γ q' ↦ contactInfo P₁ P₂ τ γ (poseEquiv.symm q')) s_w
    isOpen_univ (Set.mem_univ q) ((contDiff_contactInfo P₁ P₂ τ (k := 2)).contDiffAt)
    (contDiff_pairCentralSol hP₁ hP₂ hτ).contDiffOn

/-- Full expanded directional second derivative combining `\eqref{secondderw}` and
`\eqref{secondderfF}` for `contactInfoApprox`. -/
theorem dirSecondDeriv_contactInfoApprox_expanded {P₁ P₂ : PlacedPolytope} (hP₁ : P₁.IsRegular)
    (hP₂ : P₂.IsRegular) {τ : ℝ} (hτ : 0 < τ) (q : Fin 7 → ℝ) (s_w : Fin 8 → ℝ)
    (r_γ : Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ)
    (hr : (AdjointSensitivity.partialJacX
      (fun γ q' ↦ pairKKTMap P₁ P₂ τ γ (poseEquiv.symm q'))
      (pairCentralSol P₁ P₂ τ (poseEquiv.symm q)) q)ᵀ *ᵥ r_γ =
      -((AdjointSensitivity.partialJacX (fun γ q' ↦ contactInfo P₁ P₂ τ γ (poseEquiv.symm q'))
        (pairCentralSol P₁ P₂ τ (poseEquiv.symm q)) q)ᵀ *ᵥ s_w)) :
    let F := fun γ q' ↦ pairKKTMap P₁ P₂ τ γ (poseEquiv.symm q')
    let w := fun γ q' ↦ contactInfo P₁ P₂ τ γ (poseEquiv.symm q')
    let γMap := fun q' ↦ pairCentralSol P₁ P₂ τ (poseEquiv.symm q')
    dirSecondDeriv s_w (fun q' ↦ contactInfoApprox P₁ P₂ τ (poseEquiv.symm q')) q =
      (dirPartialHessUU s_w w (γMap q) q +
        dirPartialHessUX s_w w (γMap q) q * AdjointSensitivity.coordJacobian γMap q +
        (AdjointSensitivity.coordJacobian γMap q)ᵀ * dirPartialHessXU s_w w (γMap q) q +
        (AdjointSensitivity.coordJacobian γMap q)ᵀ *
          dirPartialHessXX s_w w (γMap q) q * AdjointSensitivity.coordJacobian γMap q) +
      (dirPartialHessUU r_γ F (γMap q) q +
        dirPartialHessUX r_γ F (γMap q) q * AdjointSensitivity.coordJacobian γMap q +
        (AdjointSensitivity.coordJacobian γMap q)ᵀ * dirPartialHessXU r_γ F (γMap q) q +
        (AdjointSensitivity.coordJacobian γMap q)ᵀ *
          dirPartialHessXX r_γ F (γMap q) q * AdjointSensitivity.coordJacobian γMap q) := by
  dsimp only; rw [dirSecondDeriv_contactInfoApprox hP₁ hP₂ hτ q s_w,
    dirSecondDeriv_pairCentralSol hP₁ hP₂ hτ q _ r_γ hr]

end SecondOrderDirectional

/-! ### 4. Selection-Vector Relation -/

section SelectionVector

/-- Selection seed `s_s = (0, 1) ∈ ℝ^{4 + (n₁ + n₂)}` (`main.tex:425`). -/
@[expose] def selectionSeed (P₁ P₂ : PlacedPolytope) :
    Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ := Sum.elim 0 (fun _ ↦ 1)

lemma selectionSeed_def (P₁ P₂ : PlacedPolytope) :
    selectionSeed P₁ P₂ = Sum.elim (0 : Fin 4 → ℝ) (fun _ ↦ (1 : ℝ)) := rfl

@[simp, grind =] lemma selectionSeed_inl (P₁ P₂ : PlacedPolytope) (j : Fin 4) :
    selectionSeed P₁ P₂ (Sum.inl j) = 0 := rfl

@[simp, grind =] lemma selectionSeed_inr (P₁ P₂ : PlacedPolytope)
    (i : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) :
    selectionSeed P₁ P₂ (Sum.inr i) = 1 := rfl

/-- Selection-vector relation (`main.tex:427`) at any `(γ, q)`:
`-(∂_q F_τ(γ, q))ᵀ s_s = (∂_q g(z, q))ᵀ λ = n_τ(γ, q)`. -/
theorem neg_partialJacU_pairKKTMap_transpose_mulVec_selectionSeed (P₁ P₂ : PlacedPolytope)
    (τ : ℝ) (γ : Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) (q : Pose) :
    -(AdjointSensitivity.partialJacU
      (fun γ' q' ↦ pairKKTMap P₁ P₂ τ γ' (poseEquiv.symm q')) γ (poseEquiv q))ᵀ *ᵥ
        selectionSeed P₁ P₂ =
      contactNormalVec P₁ P₂ γ q := by
  let z : Fin 4 → ℝ := fun j ↦ γ (Sum.inl j)
  let lam : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ := fun i ↦ γ (Sum.inr i)
  have hF_diff : DifferentiableAt ℝ
      (fun q' : Fin 7 → ℝ ↦ pairKKTMap P₁ P₂ τ γ (poseEquiv.symm q')) (poseEquiv q) :=
    ((contDiff_pairKKTMap P₁ P₂ τ (k := 1)).differentiable one_ne_zero (γ, poseEquiv q)).comp
      (f := fun q' ↦ (γ, q')) (poseEquiv q) ((differentiableAt_const γ).prodMk differentiableAt_id)
  have hg_diff : DifferentiableAt ℝ
      (fun q' : Fin 7 → ℝ ↦ pairConstraintResidual P₁ P₂ z (poseEquiv.symm q')) (poseEquiv q) :=
    (contDiff_pairConstraintResidual P₁ P₂ z (k := 1)).differentiable one_ne_zero (poseEquiv q)
  have hdot_eq : (fun q' : Fin 7 → ℝ ↦ pairKKTMap P₁ P₂ τ γ (poseEquiv.symm q') ⬝ᵥ
      selectionSeed P₁ P₂) = fun q' ↦
      -(pairConstraintResidual P₁ P₂ z (poseEquiv.symm q') ⬝ᵥ lam) -
        ∑ _ : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces, τ := by
    ext q'; rw [dotProduct, Fintype.sum_sum_type]
    have hL : ∑ j : Fin 4, pairKKTMap P₁ P₂ τ γ (poseEquiv.symm q') (Sum.inl j) *
        selectionSeed P₁ P₂ (Sum.inl j) = 0 := by simp
    have hR : ∑ i, pairKKTMap P₁ P₂ τ γ (poseEquiv.symm q') (Sum.inr i) *
        selectionSeed P₁ P₂ (Sum.inr i) =
        -(pairConstraintResidual P₁ P₂ z (poseEquiv.symm q') ⬝ᵥ lam) -
          ∑ _ : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces, τ := by
      simp only [selectionSeed_inr, mul_one, pairKKTMap_inr, pairConstraintResidual_apply,
        dotProduct, Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [z, lam]; ring
    rw [hL, zero_add, hR]
  have hgd_diff : DifferentiableAt ℝ
      (fun q' ↦ pairConstraintResidual P₁ P₂ z (poseEquiv.symm q') ⬝ᵥ lam) (poseEquiv q) := by
    have hsum : (fun q' ↦ pairConstraintResidual P₁ P₂ z (poseEquiv.symm q') ⬝ᵥ lam) =
        fun q' ↦ ∑ i, lam i * pairConstraintResidual P₁ P₂ z (poseEquiv.symm q') i := by
      ext q'; simp [dotProduct, mul_comm]
    rw [hsum]
    exact DifferentiableAt.fun_sum fun i _ ↦ ((differentiableAt_pi.mp hg_diff) i).const_mul _
  have h1 : AdjointSensitivity.coordGrad
      (fun q' ↦ -(pairConstraintResidual P₁ P₂ z (poseEquiv.symm q') ⬝ᵥ lam) -
        ∑ _ : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces, τ) (poseEquiv q) =
      AdjointSensitivity.coordGrad
          (fun q' ↦ -(pairConstraintResidual P₁ P₂ z (poseEquiv.symm q') ⬝ᵥ lam)) (poseEquiv q) -
        AdjointSensitivity.coordGrad
          (fun _ ↦ ∑ _ : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces, τ) (poseEquiv q) :=
    AdjointSensitivity.coordGrad_sub hgd_diff.neg (differentiableAt_const _)
  rw [Matrix.neg_mulVec, AdjointSensitivity.partialJacU_def,
    ← AdjointSensitivity.coordGrad_dotProduct_const hF_diff (selectionSeed P₁ P₂), hdot_eq, h1,
    AdjointSensitivity.coordGrad_const, sub_zero, AdjointSensitivity.coordGrad_neg, neg_neg,
    AdjointSensitivity.coordGrad_dotProduct_const hg_diff lam]; rfl

/-- Selection-vector identity at the central path (`main.tex:427`):
`n_τ(q) = -(∂_q F_τ(γ_τ(q), q))ᵀ s_s`. -/
theorem contactNormalApprox_eq_neg_partialJacU_transpose_mulVec (P₁ P₂ : PlacedPolytope)
    (τ : ℝ) (q : Pose) :
    contactNormalApprox P₁ P₂ τ q =
      -(AdjointSensitivity.partialJacU
        (fun γ' q' ↦ pairKKTMap P₁ P₂ τ γ' (poseEquiv.symm q'))
        (pairCentralSol P₁ P₂ τ q) (poseEquiv q))ᵀ *ᵥ selectionSeed P₁ P₂ :=
  (neg_partialJacU_pairKKTMap_transpose_mulVec_selectionSeed P₁ P₂ τ
    (pairCentralSol P₁ P₂ τ q) q).symm

end SelectionVector

/-! ### 5. Appendix A Block Linear IFT Derivation and Sign Discrepancy -/

section AppendixA

/-- Entrywise partial derivative `D_{q_k} M(q)` wrt scalar coordinate `q_k` (`main.tex:879–891`). -/
@[expose] noncomputable def coordMatDeriv {UIdx RIdx CIdx : Type*} [DecidableEq UIdx]
    (M : (UIdx → ℝ) → Matrix RIdx CIdx ℝ) (q : UIdx → ℝ) (k : UIdx) : Matrix RIdx CIdx ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun q' ↦ M q' i j) q (Pi.single k 1)

lemma coordMatDeriv_def {UIdx RIdx CIdx : Type*} [DecidableEq UIdx]
    (M : (UIdx → ℝ) → Matrix RIdx CIdx ℝ) (q : UIdx → ℝ) (k : UIdx) :
    coordMatDeriv M q k = Matrix.of fun i j ↦ fderiv ℝ (fun q' ↦ M q' i j) q (Pi.single k 1) :=
  rfl

@[simp, grind =] lemma coordMatDeriv_apply {UIdx RIdx CIdx : Type*} [DecidableEq UIdx]
    (M : (UIdx → ℝ) → Matrix RIdx CIdx ℝ) (q : UIdx → ℝ) (k : UIdx) (i : RIdx) (j : CIdx) :
    coordMatDeriv M q k i j = fderiv ℝ (fun q' ↦ M q' i j) q (Pi.single k 1) := rfl

theorem coordMatDeriv_congr {UIdx RIdx CIdx : Type*} [DecidableEq UIdx]
    {M N : (UIdx → ℝ) → Matrix RIdx CIdx ℝ} {q : UIdx → ℝ} (h : M =ᶠ[𝓝 q] N) (k : UIdx) :
    coordMatDeriv M q k = coordMatDeriv N q k := by
  ext i j
  have hij : (fun q' ↦ M q' i j) =ᶠ[𝓝 q] fun q' ↦ N q' i j :=
    Filter.Eventually.mono h fun q' hq' ↦ congr_fun (congr_fun hq' i) j
  rw [coordMatDeriv_apply, coordMatDeriv_apply, hij.fderiv_eq]

theorem coordMatDeriv_neg {UIdx RIdx CIdx : Type*} [Finite UIdx] [DecidableEq UIdx]
    (M : (UIdx → ℝ) → Matrix RIdx CIdx ℝ) (q : UIdx → ℝ) (k : UIdx) :
    coordMatDeriv (fun q' ↦ -M q') q k = -coordMatDeriv M q k := by
  cases nonempty_fintype UIdx; ext i j
  change fderiv ℝ (fun q' ↦ -(M q' i j)) q (Pi.single k 1) = -coordMatDeriv M q k i j
  rw [fderiv_fun_neg, neg_apply, coordMatDeriv_apply]

theorem coordMatDeriv_mul {UIdx RIdx MIdx CIdx : Type*} [Finite UIdx] [Fintype MIdx]
    [DecidableEq UIdx]
    {A : (UIdx → ℝ) → Matrix RIdx MIdx ℝ} {X : (UIdx → ℝ) → Matrix MIdx CIdx ℝ} {q : UIdx → ℝ}
    (hA : ∀ i m, DifferentiableAt ℝ (fun q' ↦ A q' i m) q)
    (hX : ∀ m j, DifferentiableAt ℝ (fun q' ↦ X q' m j) q) (k : UIdx) :
    coordMatDeriv (fun q' ↦ A q' * X q') q k =
      coordMatDeriv A q k * X q + A q * coordMatDeriv X q k := by
  cases nonempty_fintype UIdx; ext i j
  have hsum : (fun q' ↦ (A q' * X q') i j) = fun q' ↦ ∑ m : MIdx, A q' i m * X q' m j := by
    ext q'; simp [Matrix.mul_apply]
  have hfd : HasFDerivAt (fun q' ↦ ∑ m : MIdx, A q' i m * X q' m j)
      (∑ m : MIdx, (A q i m • fderiv ℝ (fun q' ↦ X q' m j) q +
        X q m j • fderiv ℝ (fun q' ↦ A q' i m) q)) q :=
    HasFDerivAt.fun_sum fun m _ ↦ (hA i m).hasFDerivAt.fun_mul (hX m j).hasFDerivAt
  rw [coordMatDeriv_apply, hsum, hfd.fderiv]
  simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.mul_apply,
    coordMatDeriv_apply]
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_; ring

theorem coordMatDeriv_transpose_mulVec {UIdx XIdx CIdx : Type*} [Finite UIdx] [Fintype XIdx]
    [DecidableEq UIdx] {X : (UIdx → ℝ) → Matrix XIdx CIdx ℝ} {q : UIdx → ℝ}
    (hX : ∀ i j, DifferentiableAt ℝ (fun q' ↦ X q' i j) q) (s : XIdx → ℝ) (k : UIdx) :
    fderiv ℝ (fun q' ↦ (X q')ᵀ *ᵥ s) q (Pi.single k 1) = (coordMatDeriv X q k)ᵀ *ᵥ s := by
  cases nonempty_fintype UIdx
  have hpi : ∀ j, HasFDerivAt (fun q' ↦ ((X q')ᵀ *ᵥ s) j)
      (∑ i : XIdx, s i • fderiv ℝ (fun q' ↦ X q' i j) q) q := fun j ↦ by
    have hsum : (fun q' ↦ ((X q')ᵀ *ᵥ s) j) = fun q' ↦ ∑ i : XIdx, s i * X q' i j := by
      ext q'; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hsum]; exact HasFDerivAt.fun_sum fun i _ ↦ (hX i j).hasFDerivAt.const_mul (s i)
  change fderiv ℝ (fun q' j ↦ ((X q')ᵀ *ᵥ s) j) q (Pi.single k 1) = _
  rw [(hasFDerivAt_pi.mpr hpi).fderiv]; ext j
  simp [Matrix.mulVec, dotProduct, coordMatDeriv_apply, mul_comm]

/-- Appendix A (`main.tex:881`): differentiating `A(q) * X(q) = B(q)` yields
`D_{q_k} X = A(q)⁻¹ * (D_{q_k} B - (D_{q_k} A) * X(q))`. -/
theorem coordMatDeriv_of_mul_eq {UIdx XIdx CIdx : Type*} [Finite UIdx] [Fintype XIdx]
    [DecidableEq UIdx] [DecidableEq XIdx]
    {A : (UIdx → ℝ) → Matrix XIdx XIdx ℝ} {X B : (UIdx → ℝ) → Matrix XIdx CIdx ℝ} {q : UIdx → ℝ}
    (hAB : ∀ᶠ q' in 𝓝 q, A q' * X q' = B q')
    (hA : ∀ i m, DifferentiableAt ℝ (fun q' ↦ A q' i m) q)
    (hX : ∀ m j, DifferentiableAt ℝ (fun q' ↦ X q' m j) q) (hUnit : IsUnit (A q)) (k : UIdx) :
    coordMatDeriv X q k = (A q)⁻¹ * (coordMatDeriv B q k - coordMatDeriv A q k * X q) := by
  have hprod : coordMatDeriv A q k * X q + A q * coordMatDeriv X q k = coordMatDeriv B q k := by
    rw [← coordMatDeriv_mul hA hX k]; exact coordMatDeriv_congr hAB k
  calc coordMatDeriv X q k
      = (1 : Matrix XIdx XIdx ℝ) * coordMatDeriv X q k := (Matrix.one_mul _).symm
    _ = ((A q)⁻¹ * A q) * coordMatDeriv X q k := by
        rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)]
    _ = (A q)⁻¹ * (A q * coordMatDeriv X q k) := Matrix.mul_assoc _ _ _
    _ = (A q)⁻¹ * (coordMatDeriv B q k - coordMatDeriv A q k * X q) := by
        rw [eq_sub_of_add_eq' hprod]

/-- Appendix A (`main.tex:890`): under `A(q)ᵀ r_app = +s_γ`,
`D_{q_k}(Xᵀ s_γ) = (D_{q_k} B)ᵀ r_app - Xᵀ (D_{q_k} A)ᵀ r_app`. -/
theorem coordMatDeriv_transpose_mulVec_of_mul_eq {UIdx XIdx CIdx : Type*} [Finite UIdx]
    [Fintype XIdx] [DecidableEq UIdx]
    {A : (UIdx → ℝ) → Matrix XIdx XIdx ℝ} {X B : (UIdx → ℝ) → Matrix XIdx CIdx ℝ}
    {q : UIdx → ℝ} {s_γ r_app : XIdx → ℝ} (hAB : ∀ᶠ q' in 𝓝 q, A q' * X q' = B q')
    (hA : ∀ i m, DifferentiableAt ℝ (fun q' ↦ A q' i m) q)
    (hX : ∀ m j, DifferentiableAt ℝ (fun q' ↦ X q' m j) q) (hr : (A q)ᵀ *ᵥ r_app = s_γ) (k : UIdx) :
    fderiv ℝ (fun q' ↦ (X q')ᵀ *ᵥ s_γ) q (Pi.single k 1) =
      (coordMatDeriv B q k)ᵀ *ᵥ r_app - (X q)ᵀ *ᵥ ((coordMatDeriv A q k)ᵀ *ᵥ r_app) := by
  have hprod : A q * coordMatDeriv X q k = coordMatDeriv B q k - coordMatDeriv A q k * X q :=
    eq_sub_of_add_eq' (by rw [← coordMatDeriv_mul hA hX k]; exact coordMatDeriv_congr hAB k)
  rw [coordMatDeriv_transpose_mulVec hX s_γ k, ← hr, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    hprod, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mulVec, Matrix.mulVec_mulVec]

/-- Full matrix form of Appendix A (`\eqref{app:simpleform}`, `main.tex:894`). -/
theorem coordJacobian_transpose_mulVec_of_mul_eq {UIdx XIdx CIdx : Type*} [Finite UIdx]
    [Fintype XIdx] [Finite CIdx] [DecidableEq UIdx]
    {A : (UIdx → ℝ) → Matrix XIdx XIdx ℝ} {X B : (UIdx → ℝ) → Matrix XIdx CIdx ℝ}
    {q : UIdx → ℝ} {s_γ r_app : XIdx → ℝ} (hAB : ∀ᶠ q' in 𝓝 q, A q' * X q' = B q')
    (hA : ∀ i m, DifferentiableAt ℝ (fun q' ↦ A q' i m) q)
    (hX : ∀ m j, DifferentiableAt ℝ (fun q' ↦ X q' m j) q)
    (hr : (A q)ᵀ *ᵥ r_app = s_γ) (i : CIdx) (k : UIdx) :
    AdjointSensitivity.coordJacobian (fun q' ↦ (X q')ᵀ *ᵥ s_γ) q i k =
      ((coordMatDeriv B q k)ᵀ *ᵥ r_app - (X q)ᵀ *ᵥ ((coordMatDeriv A q k)ᵀ *ᵥ r_app)) i := by
  cases nonempty_fintype UIdx; cases nonempty_fintype CIdx
  have htot : DifferentiableAt ℝ (fun q' j ↦ ((X q')ᵀ *ᵥ s_γ) j) q := differentiableAt_pi.mpr
    fun j ↦ by
      have hsum : (fun q' ↦ ((X q')ᵀ *ᵥ s_γ) j) = fun q' ↦ ∑ m : XIdx, s_γ m * X q' m j := by
        ext q'; simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [hsum]; exact DifferentiableAt.fun_sum fun m _ ↦ (hX m j).const_mul _
  rw [AdjointSensitivity.coordJacobian_apply_eq_fderiv htot,
    coordMatDeriv_transpose_mulVec_of_mul_eq hAB hA hX hr k]

/-- Sign resolution between Appendix A (`Aᵀ r_app = +s_γ`, `B = -∂_q F`) and
`\eqref{secondderadjeq}` (`∂_γ Fᵀ r_main = -s_γ`, `\eqref{secondderfF}`). -/
theorem appendixA_sign_discrepancy
    {XIdx UIdx : Type*} [Fintype XIdx] [Fintype UIdx] [DecidableEq XIdx] [DecidableEq UIdx]
    {F : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)} {W : Set (UIdx → ℝ)}
    {γMap : (UIdx → ℝ) → (XIdx → ℝ)} {q : UIdx → ℝ} {s_γ r_app : XIdx → ℝ}
    (hW : IsOpen W) (hq : q ∈ W) (hF : ContDiffAt ℝ 2 (Function.uncurry F) (γMap q, q))
    (hγ : ContDiffOn ℝ 2 γMap W) (hF_zero : ∀ q' ∈ W, F (γMap q') q' = 0)
    (hJ : IsUnit (AdjointSensitivity.partialJacX F (γMap q) q))
    (hr_app : (AdjointSensitivity.partialJacX F (γMap q) q)ᵀ *ᵥ r_app = s_γ) :
    let rhs := dirPartialHessUU r_app F (γMap q) q +
      dirPartialHessUX r_app F (γMap q) q * AdjointSensitivity.coordJacobian γMap q +
      (AdjointSensitivity.coordJacobian γMap q)ᵀ * dirPartialHessXU r_app F (γMap q) q +
      (AdjointSensitivity.coordJacobian γMap q)ᵀ *
        dirPartialHessXX r_app F (γMap q) q * AdjointSensitivity.coordJacobian γMap q
    rhs = -dirSecondDeriv s_γ γMap q := by
  have hmain := dirSecondDeriv_implicit_eq hW hq hF hγ hF_zero hJ
    (show (AdjointSensitivity.partialJacX F (γMap q) q)ᵀ *ᵥ (-r_app) = -s_γ by
      rw [Matrix.mulVec_neg, hr_app])
  simp only [dirPartialHessUU_def, dirPartialHessUX_def, dirPartialHessXU_def,
    dirPartialHessXX_def, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib] at hmain
  intro rhs
  have hrhs : dirSecondDeriv s_γ γMap q = -rhs := by
    rw [hmain]; simp only [rhs, dirPartialHessUU_def, dirPartialHessUX_def, dirPartialHessXU_def,
      dirPartialHessXX_def, Matrix.neg_mul, Matrix.mul_neg]; abel
  rw [hrhs, neg_neg]

/-- **Case-1 Counterexample (`erratum_appendixA_adjoint_sign_discrepancy`)**: on
`F(γ, q) = ![γ 0 - (q 0)^2]` with `γ(q) = ![q 0 ^ 2]` and `s_γ = ![1]`, Appendix A's
`Aᵀ r_app = +s_γ` gives `!![-2] ≠ !![2]`, whereas `\eqref{secondderadjeq}` (`Aᵀ r_main = -s_γ`)
gives `!![2]`. -/
theorem erratum_appendixA_adjoint_sign_discrepancy :
    ∃ (F : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ)) (γMap : (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (q₀ s_γ r_app r_main : Fin 1 → ℝ),
      ContDiff ℝ ⊤ (Function.uncurry F) ∧ ContDiff ℝ ⊤ γMap ∧
      (∀ q, F (γMap q) q = 0) ∧ IsUnit (AdjointSensitivity.partialJacX F (γMap q₀) q₀) ∧
      (AdjointSensitivity.partialJacX F (γMap q₀) q₀)ᵀ *ᵥ r_app = s_γ ∧
      (AdjointSensitivity.partialJacX F (γMap q₀) q₀)ᵀ *ᵥ r_main = -s_γ ∧
      dirSecondDeriv s_γ γMap q₀ = !![(2 : ℝ)] ∧
      let evalFormula := fun r ↦
        dirPartialHessUU r F (γMap q₀) q₀ +
          dirPartialHessUX r F (γMap q₀) q₀ * AdjointSensitivity.coordJacobian γMap q₀ +
          (AdjointSensitivity.coordJacobian γMap q₀)ᵀ * dirPartialHessXU r F (γMap q₀) q₀ +
          (AdjointSensitivity.coordJacobian γMap q₀)ᵀ *
            dirPartialHessXX r F (γMap q₀) q₀ * AdjointSensitivity.coordJacobian γMap q₀
      evalFormula r_main = dirSecondDeriv s_γ γMap q₀ ∧
      evalFormula r_app = -dirSecondDeriv s_γ γMap q₀ ∧
      evalFormula r_app ≠ dirSecondDeriv s_γ γMap q₀ := by
  let F : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun γ q ↦ ![γ 0 - q 0 ^ 2]
  let γMap : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun q ↦ ![q 0 ^ 2]
  let q₀ : Fin 1 → ℝ := 0; let s_γ : Fin 1 → ℝ := ![1]
  let r_app : Fin 1 → ℝ := ![1]; let r_main : Fin 1 → ℝ := ![-1]
  let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have hF_cd : ContDiff ℝ ⊤ (Function.uncurry F) := by
    rw [contDiff_pi]; intro i; fin_cases i
    exact (proj0.contDiff.comp contDiff_fst).sub ((proj0.contDiff.comp contDiff_snd).pow 2)
  have hγ_cd : ContDiff ℝ ⊤ γMap := by
    rw [contDiff_pi]; intro i; fin_cases i; exact proj0.contDiff.pow 2
  have hzero : ∀ q, F (γMap q) q = 0 := fun q ↦ by ext i; fin_cases i; simp [F, γMap]
  have hJX : AdjointSensitivity.partialJacX F (γMap q₀) q₀ = 1 := by
    have heq : (fun x' : Fin 1 → ℝ ↦ F x' q₀) = id := by ext x' i; fin_cases i; simp [F, q₀]
    ext i j; fin_cases i; fin_cases j; rw [AdjointSensitivity.partialJacX_def, heq,
      AdjointSensitivity.coordJacobian_apply_eq_fderiv (hasFDerivAt_id _).differentiableAt,
      fderiv_id]; simp
  have hJ : IsUnit (AdjointSensitivity.partialJacX F (γMap q₀) q₀) := by rw [hJX]; exact isUnit_one
  have hr_app_eq : (AdjointSensitivity.partialJacX F (γMap q₀) q₀)ᵀ *ᵥ r_app = s_γ := by
    rw [hJX, Matrix.transpose_one, Matrix.one_mulVec]
  have hr_main_eq : (AdjointSensitivity.partialJacX F (γMap q₀) q₀)ᵀ *ᵥ r_main = -s_γ := by
    rw [hJX, Matrix.transpose_one, Matrix.one_mulVec]; ext i; fin_cases i; simp [r_main, s_γ]
  have hhess0 : AdjointSensitivity.coordHessian (fun u ↦ γMap u 0) q₀ 0 0 = 2 := by
    have hgrad : ∀ q' : Fin 1 → ℝ, AdjointSensitivity.coordGrad (fun u ↦ γMap u 0) q' 0 =
        (2 : ℝ) * q' 0 := fun q' ↦ by
      have hsq : HasFDerivAt (fun u : Fin 1 → ℝ ↦ γMap u 0) ((2 * q' 0) • proj0) q' := by
        convert (proj0.hasFDerivAt (x := q')).fun_mul (proj0.hasFDerivAt (x := q')) using 1
        · ext u; simp [γMap, pow_two, proj0]
        · rw [← add_smul, two_mul]; rfl
      rw [AdjointSensitivity.coordGrad_apply, hsq.fderiv]; simp [proj0]
    have hf2 : HasFDerivAt (fun x : Fin 1 → ℝ ↦ (2 : ℝ) * x 0) ((2 : ℝ) • proj0) q₀ :=
      (proj0.hasFDerivAt (x := q₀)).const_mul (2 : ℝ)
    rw [AdjointSensitivity.coordHessian_apply, funext hgrad, hf2.fderiv]; simp [proj0]
  have hhess_val : dirSecondDeriv s_γ γMap q₀ = !![(2 : ℝ)] := by
    ext i j
    simp only [Subsingleton.elim i 0, Subsingleton.elim j 0, dirSecondDeriv_def, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_one, s_γ, one_mul, hhess0, Matrix.of_apply,
      Matrix.cons_val_fin_one]
  have hmain := dirSecondDeriv_implicit_eq isOpen_univ (Set.mem_univ q₀)
    ((hF_cd.of_le le_top).contDiffAt) ((hγ_cd.of_le le_top).contDiffOn) (fun q _ ↦ hzero q) hJ
    hr_main_eq
  have happ := appendixA_sign_discrepancy isOpen_univ (Set.mem_univ q₀)
    ((hF_cd.of_le le_top).contDiffAt) ((hγ_cd.of_le le_top).contDiffOn) (fun q _ ↦ hzero q) hJ
    hr_app_eq
  refine ⟨F, γMap, q₀, s_γ, r_app, r_main, hF_cd, hγ_cd, hzero, hJ, hr_app_eq, hr_main_eq,
    hhess_val, hmain.symm, happ, ?_⟩
  intro hbad; dsimp only at hbad happ; have h00 := congr_fun (congr_fun hbad 0) 0
  rw [happ, hhess_val] at h00; norm_num at h00

/-- **Case-1 Counterexample (`erratum_contactInfo_factor_two`)**: on two separated regular
`mkBoxPolytope` unit cubes (`P₁` at `idPose`, `P₂` at `(![4, 0, 0], idQuat)`) with `τ = 1` and
`q₀ = idPose`, `1 < α_τ(q₀)` so literal `\eqref{contactinformation}` (`α_τ(q₀)`) differs from
`smoothSDF` (`2 * α_τ(q₀)`), whereas `contactInfoApprox` equals `smoothSDF`. -/
theorem erratum_contactInfo_factor_two :
    let P₁ := mkBoxPolytope (fun _ ↦ 1) idPose
    let P₂ := mkBoxPolytope (fun _ ↦ 1) (![4, 0, 0], idQuat)
    let τ : ℝ := 1; let q₀ : Pose := idPose
    P₁.IsRegular ∧ P₂.IsRegular ∧ IsUnitQuat q₀.2 ∧
      literalContactInfo P₁ P₂ τ (pairCentralSol P₁ P₂ τ q₀) q₀ 0 ≠ smoothSDF P₁ P₂ τ q₀ ∧
      contactInfoApprox P₁ P₂ τ q₀ 0 = smoothSDF P₁ P₂ τ q₀ := by
  intro P₁ P₂ τ q₀
  have hP₁ : P₁.IsRegular := isRegular_mkBoxPolytope (fun _ ↦ zero_lt_one) isUnitQuat_idQuat
  have hP₂ : P₂.IsRegular := isRegular_mkBoxPolytope (fun _ ↦ zero_lt_one) isUnitQuat_idQuat
  let z := pairPrimalCentral P₁ P₂ τ q₀
  have hcp := isIneqCentralPathPoint_pairCentralSol hP₁ hP₂ zero_lt_one q₀
  change LinearProgramming.IsIneqCentralPathPoint (pairLPMatrix P₁ P₂ q₀) (pairLPRHS P₁ P₂ q₀)
    pairObjCost 1 z (pairDualCentral P₁ P₂ τ q₀) at hcp
  have hlt1 : z 0 - z 3 < 1 := by
    let r₀ : Fin P₁.numHalfspaces := ⟨0, by dsimp [P₁]; decide⟩
    have h := hcp.mulVec_lt (Sum.inl r₀)
    have h00 : P₁.halfspaceMat r₀ 0 = 1 := rfl
    have h01 : P₁.halfspaceMat r₀ 1 = 0 := rfl
    have h02 : P₁.halfspaceMat r₀ 2 = 0 := rfl
    have hv0 : P₁.halfspaceVec r₀ = 1 := rfl
    have ho : P₁.offset = idPose := rfl
    rw [pairLPMatrix_def, pairLPRHS_def] at h
    simp [q₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four, polytopeLPBlock_def,
      polytopeLPRHS_apply, PlacedPolytope.actuatedWorldPose_def,
      PlacedPolytope.actuatedWorldPos_def, PlacedPolytope.actuatedWorldQuat_def,
      ho, h00, h01, h02, hv0] at h
    linarith
  have hlt2 : -z 0 - z 3 < -3 := by
    let r₃ : Fin P₂.numHalfspaces := ⟨3, by dsimp [P₂]; decide⟩
    have h := hcp.mulVec_lt (Sum.inr r₃)
    have h30 : P₂.halfspaceMat r₃ 0 = -1 := rfl
    have h31 : P₂.halfspaceMat r₃ 1 = 0 := rfl
    have h32 : P₂.halfspaceMat r₃ 2 = 0 := rfl
    have hv3 : P₂.halfspaceVec r₃ = 1 := rfl
    have ho : P₂.offset = (![4, 0, 0], idQuat) := rfl
    rw [pairLPMatrix_def, pairLPRHS_def] at h
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three,
      polytopeLPBlock_def, polytopeLPRHS_apply, ho, h30, h31, h32, hv3] at h
    linarith
  have hα : 1 < z 3 := by linarith
  refine ⟨hP₁, hP₂, isUnitQuat_idQuat, ?_, contactInfoApprox_zero P₁ P₂ τ q₀⟩
  rw [literalContactInfo_zero, pairCentralSol_inl, smoothSDF_eq_two_mul]
  change z 3 ≠ 2 * z 3
  linarith

end AppendixA

/-! ### 6. Non-Vacuity Witness on Regular `mkBoxPolytope` Cubes -/

section NonVacuity

/-- Joint non-vacuity witness on two regular concrete `mkBoxPolytope` unit cubes at `τ = 1`,
`q₀ = idPose`: KKT solvability, IFT Jacobian invertibility, contact-information evaluation,
selection-vector identity, and unique first- and second-order sensitivity solutions all hold. -/
theorem exists_regular_box_contactDerivatives_witness :
    let P₁ := mkBoxPolytope (fun _ ↦ 1) idPose
    let P₂ := mkBoxPolytope (fun _ ↦ 1) (![3, 0, 0], idQuat)
    let τ : ℝ := 1; let q₀ : Pose := idPose; let s_w : Fin 8 → ℝ := fun _ ↦ 1
    P₁.IsRegular ∧ P₂.IsRegular ∧ IsUnitQuat q₀.2 ∧
      pairKKTMap P₁ P₂ τ (pairCentralSol P₁ P₂ τ q₀) q₀ = 0 ∧
      IsUnit (AdjointSensitivity.partialJacX
        (fun γ q' ↦ pairKKTMap P₁ P₂ τ γ (poseEquiv.symm q'))
        (pairCentralSol P₁ P₂ τ q₀) (poseEquiv q₀)) ∧
      contactInfoApprox P₁ P₂ τ q₀ 0 = smoothSDF P₁ P₂ τ q₀ ∧
      -(AdjointSensitivity.partialJacU
        (fun γ q' ↦ pairKKTMap P₁ P₂ τ γ (poseEquiv.symm q'))
        (pairCentralSol P₁ P₂ τ q₀) (poseEquiv q₀))ᵀ *ᵥ selectionSeed P₁ P₂ =
        contactNormalApprox P₁ P₂ τ q₀ ∧
      ∃! r_γ, (AdjointSensitivity.partialJacX
        (fun γ q' ↦ pairKKTMap P₁ P₂ τ γ (poseEquiv.symm q'))
        (pairCentralSol P₁ P₂ τ q₀) (poseEquiv q₀))ᵀ *ᵥ r_γ =
        -((AdjointSensitivity.partialJacX (fun γ q' ↦ contactInfo P₁ P₂ τ γ (poseEquiv.symm q'))
          (pairCentralSol P₁ P₂ τ q₀) (poseEquiv q₀))ᵀ *ᵥ s_w) := by
  intro P₁ P₂ τ q₀ s_w
  have hP₁ : P₁.IsRegular := isRegular_mkBoxPolytope (fun _ ↦ zero_lt_one) isUnitQuat_idQuat
  have hP₂ : P₂.IsRegular := isRegular_mkBoxPolytope (fun _ ↦ zero_lt_one) isUnitQuat_idQuat
  refine ⟨hP₁, hP₂, isUnitQuat_idQuat, pairKKTMap_pairCentralSol_eq_zero hP₁ hP₂ zero_lt_one q₀, ?_,
    contactInfoApprox_zero P₁ P₂ τ q₀,
    (contactNormalApprox_eq_neg_partialJacU_transpose_mulVec P₁ P₂ τ q₀).symm, ?_⟩
  · simpa only [poseEquiv.symm_apply_apply] using
      isUnit_partialJacX_pairKKTMap_pairCentralSol hP₁ hP₂ zero_lt_one (poseEquiv q₀)
  · simpa only [poseEquiv.symm_apply_apply] using
      existsUnique_secondOrderContactAdjoint hP₁ hP₂ zero_lt_one (poseEquiv q₀) s_w

end NonVacuity

end Papers.arxiv_2601_22849
