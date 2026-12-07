module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Local
   Second-Order Limit Dynamics of the Alternating Direction Method of Multipliers for
   Semidefinite Programming", arXiv:2602.20103 (v3), https://arxiv.org/abs/2602.20103. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20103.PrimalDualMdv
public import Papers.arxiv_2602_20103.TangentCone

import Mathlib.Analysis.Matrix.PosDef

/-!
# Penalty Parameter $\sigma$'s Effect on $\phi(\bar{Z}; \cdot)$

Formalizes Section 9 (`sections/mdvZ_sigma.tex`, lines 1–341) of Kang & Yang (`arXiv:2602.20103v3`)
under standard Lean axioms:

1. **First-order effect**:
   - Optimal-set equivalence `StandardSdp.mem_diffOptSet_sigma_update_iff` and Moreau recovery
     identities `sigma_update_posPart_eq` and `sigma_update_negPart_eq` under $\sigma \mapsto
     \sigma'$ ($0 < \sigma$, $0 < \sigma'$).
   - **Lemma 12 (`lem:mdvZ-sigma:H-new-partition`)**: under strict complementarity or aligned
     coordinates, for $\bar{H} \in \mathcal{C}(\bar{Z})$ and
     $\bar{H}' := \Pi_+'(\bar{Z}; \bar{H}) + \frac{\sigma'}{\sigma} \Pi_-'(\bar{Z}; \bar{H})$,
     we have $\Pi_+'(\bar{Z}'; \bar{H}') = \Pi_+'(\bar{Z}; \bar{H})$ and
     $\Pi_-'(\bar{Z}'; \bar{H}') = \frac{\sigma'}{\sigma} \Pi_-'(\bar{Z}; \bar{H})$
     (`StandardSdp.IsAlignedDiag.firstDirDeriv_sigma_update`,
     `StandardSdp.firstDirDeriv_sigma_update`).
   - **Lemma 13 (`lem:mdvZ-sigma:H-still-stall`)**: $\bar{H} \in \mathcal{C}(\bar{Z}) \implies
     \bar{H}' \in \mathcal{C}(\bar{Z}')$, $\bar{H}' \in \mathcal{T}_{\mathcal{Z}_\star'}(\bar{Z}')
     \iff \bar{H} \in \mathcal{T}_{\mathcal{Z}_\star}(\bar{Z})$, and
     $\bar{H} \in \mathcal{C}(\bar{Z}) \setminus \mathcal{T}_{\mathcal{Z}_\star}(\bar{Z}) \implies
     \bar{H}' \in \mathcal{C}(\bar{Z}') \setminus \mathcal{T}_{\mathcal{Z}_\star'}(\bar{Z}')$
     (`StandardSdp.sigma_update_mem_coneC`, `StandardSdp.sigma_update_mem_coneT_iff`,
     `StandardSdp.sigma_update_mem_coneC_diff_coneT`).

2. **Second-order effect and primal/dual infeasibility invariance**:
   - **Proposition 12 (`prop:mdvZ-sigma:update`)**: cone invariance
     $\mathcal{K}^\circ_{\mathsf{P}}$, $\mathcal{K}^\circ_{\mathsf{D}}$
     (`StandardSdp.IsAlignedDiag.coneKPX_coneKPS_sigma_update`) and second-order scaling laws
     $\phi_{\mathsf{P}}(\bar{Z}'; \bar{H}') = \frac{\sigma'}{\sigma} \phi_{\mathsf{P}}(\bar{Z};
     \bar{H})$,
     $\phi_{\mathsf{D}}(\bar{Z}'; \bar{H}') = \frac{\sigma}{\sigma'} \phi_{\mathsf{D}}(\bar{Z};
     \bar{H})$,
     and $\phi(\bar{Z}'; \bar{H}') = \frac{\sigma'}{\sigma} \phi_{\mathsf{P}}(\bar{Z}; \bar{H}) -
     \sigma \phi_{\mathsf{D}}(\bar{Z}; \bar{H})$ in both aligned and coordinate-free forms.
   - **Corollary 3 (`cor:mdvZ-sigma:pdinf-irrelevant-sigma`)**: invariance of the second-order
     limiting primal and dual infeasibilities
     $\sigma' \lVert \mathcal{A} \phi_{\mathsf{D}}(\bar{Z}'; \bar{H}') \rVert / (1 + \lVert b
     \rVert) =
     \sigma \lVert \mathcal{A} \phi_{\mathsf{D}}(\bar{Z}; \bar{H}) \rVert / (1 + \lVert b \rVert)$
     and
     $(\sigma'^{-1} \lVert \phi_{\mathsf{P}}(\bar{Z}'; \bar{H}') \rVert) / (1 + \lVert C \rVert) =
     (\sigma^{-1} \lVert \phi_{\mathsf{P}}(\bar{Z}; \bar{H}) \rVert) / (1 + \lVert C \rVert)$,
     together with three-step ADMM residual convergence to these $\sigma$-invariant limits.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_20103

open Filter Topology
open Matrix (SymmFrobenius orthogonalGroup)
open scoped Matrix

/-! ### 1. First-order effect of $\sigma \mapsto \sigma'$ (Lemmas 12 and 13) -/

section FirstOrderSigmaEffect
variable {n m : Type*} [Fintype n] [Fintype m]

private lemma posPart_add_smul_negPart {α : Type*} [Fintype α] (Z : SymmFrobenius α)
    {c : ℝ} (hc : 0 < c) :
    (Z.posPart + c • Z.negPart).posPart = Z.posPart ∧
      (Z.posPart + c • Z.negPart).negPart = c • Z.negPart := by
  have hpol : c • Z.negPart ∈ (ProperCone.psdCone α).polar :=
    (ProperCone.psdCone α).polar.smul_mem Z.negPart_mem_polar_psdCone hc.le
  have horth : inner ℝ Z.posPart (c • Z.negPart) = 0 := by
    rw [inner_smul_right, Z.inner_posPart_negPart, mul_zero]
  have hmor := (ProperCone.eq_proj_and_polar_proj_iff (K := ProperCone.psdCone α)
    (z := Z.posPart + c • Z.negPart) (x := Z.posPart) (y := c • Z.negPart)).mpr
    ⟨Z.posPart_mem_psdCone, hpol, horth, rfl⟩
  rw [ProperCone.psdCone_proj_eq_posPart, ProperCone.polar_psdCone_proj_eq_negPart] at hmor
  exact ⟨hmor.1.symm, hmor.2.symm⟩

/-- Positive part of $\bar{Z}' = \bar{Z}_+ + \frac{\sigma'}{\sigma} \bar{Z}_-$ for
$0 < \sigma, \sigma'$. -/
theorem sigma_update_posPart_eq (Z : SymmFrobenius n) {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ') :
    (Z.posPart + (σ' / σ) • Z.negPart).posPart = Z.posPart :=
  (posPart_add_smul_negPart Z (div_pos hσ' hσ)).1

/-- Negative part of $\bar{Z}' = \bar{Z}_+ + \frac{\sigma'}{\sigma} \bar{Z}_-$ for
$0 < \sigma, \sigma'$. -/
theorem sigma_update_negPart_eq (Z : SymmFrobenius n) {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ') :
    (Z.posPart + (σ' / σ) • Z.negPart).negPart = (σ' / σ) • Z.negPart :=
  (posPart_add_smul_negPart Z (div_pos hσ' hσ)).2

/-- Dual recovery identity $\sigma'^{-1} (-\bar{Z}'_-) = \sigma^{-1} (-\bar{Z}_-)$ for
$0 < \sigma, \sigma'$. -/
theorem sigma_update_dual_recover (Z : SymmFrobenius n) {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ') :
    σ'⁻¹ • (-(Z.posPart + (σ' / σ) • Z.negPart).negPart) = σ⁻¹ • (-Z.negPart) := by
  rw [sigma_update_negPart_eq Z hσ hσ', ← smul_neg, smul_smul,
    show σ'⁻¹ * (σ' / σ) = σ⁻¹ by field_simp [hσ.ne', hσ'.ne']]

/-- Optimal-set equivalence under penalty update $\sigma \mapsto \sigma'$ ($0 < \sigma, \sigma'$):
$\bar{Z} \in \mathcal{Z}_\star(\sigma) \iff \bar{Z}_+ +
  \frac{\sigma'}{\sigma}\bar{Z}_- \in \mathcal{Z}_\star(\sigma')$. -/
theorem StandardSdp.mem_diffOptSet_sigma_update_iff (P : StandardSdp n m) {σ σ' : ℝ}
    (hσ : 0 < σ) (hσ' : 0 < σ') (Z : SymmFrobenius n) :
    Z ∈ P.diffOptSet σ ↔ Z.posPart + (σ' / σ) • Z.negPart ∈ P.diffOptSet σ' := by
  rw [P.mem_diffOptSet_iff_posPart_negPart hσ, P.mem_diffOptSet_iff_posPart_negPart hσ',
    sigma_update_posPart_eq Z hσ hσ', sigma_update_dual_recover Z hσ hσ']

/-- Orthogonal equivariance of the $\sigma \mapsto \sigma'$ update map
$Z \mapsto Z_+ + \frac{\sigma'}{\sigma} Z_-$. -/
theorem sigma_update_conjOrth [DecidableEq n] (Q : orthogonalGroup n ℝ) (c : ℝ)
    (Z : SymmFrobenius n) :
    (conjOrth Q Z).posPart + c • (conjOrth Q Z).negPart =
      conjOrth Q (Z.posPart + c • Z.negPart) := by
  rw [posPart_conjOrth, negPart_conjOrth, ← conjOrth_smul, ← conjOrth_add]

private lemma sigma_update_dir_conjOrth [DecidableEq n] (Q : orthogonalGroup n ℝ) (c : ℝ)
    (Z H : SymmFrobenius n) :
    firstDirDeriv SymmFrobenius.posPart (arxiv_2602_20103.conjOrth Q⁻¹ Z)
        (arxiv_2602_20103.conjOrth Q⁻¹ H) +
      c • firstDirDeriv SymmFrobenius.negPart (arxiv_2602_20103.conjOrth Q⁻¹ Z)
        (arxiv_2602_20103.conjOrth Q⁻¹ H) =
      arxiv_2602_20103.conjOrth Q⁻¹ (firstDirDeriv SymmFrobenius.posPart Z H +
        c • firstDirDeriv SymmFrobenius.negPart Z H) := by
  simp only [firstDirDeriv_posPart_conjOrth, firstDirDeriv_negPart_conjOrth,
    conjOrth_inv_conjOrth, ← conjOrth_smul, ← conjOrth_add]

private lemma exists_aligned_sigma_context [DecidableEq n] (P : StandardSdp n m)
    (hSC : P.HasStrictComplementarity) {σ : ℝ} (hσ : 0 < σ)
    {Zbar : SymmFrobenius n} (hZbar : Zbar ∈ P.diffOptSet σ)
    {Hbar : SymmFrobenius n} (hHbar : Hbar ∈ P.coneC Zbar) :
    ∃ (Q : orthogonalGroup n ℝ) (Xsc' Ssc' : SymmFrobenius n) (isP : n → Prop) (d : n → ℝ),
      (P.conjOrth Q).IsAlignedDiag σ (arxiv_2602_20103.conjOrth Q⁻¹ Zbar) Xsc' Ssc' isP d ∧
        arxiv_2602_20103.conjOrth Q⁻¹ Hbar ∈
          (P.conjOrth Q).coneC (arxiv_2602_20103.conjOrth Q⁻¹ Zbar) := by
  obtain ⟨Q, Xsc', Ssc', isP, d, hAlign⟩ := P.exists_orth_isAlignedDiag hSC hσ hZbar
  refine ⟨Q, Xsc', Ssc', isP, d, hAlign, (P.mem_coneC_conjOrth_iff Q Zbar _).mpr ?_⟩
  simpa using hHbar

private lemma sigma_update_d_sign_iff {n : Type*} {d : n → ℝ} {c : ℝ} (hc : 0 < c) (i : n) :
    let d' := if 0 ≤ d i then d i else c * d i
    (0 < d' ↔ 0 < d i) ∧ (d' = 0 ↔ d i = 0) ∧ (d' < 0 ↔ d i < 0) := by
  intro d'
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [d']; split_ifs with h
    · exact Iff.rfl
    · exact iff_of_false (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hc.le (not_le.mp h).le))
        (not_lt.mpr (not_le.mp h).le)
  · dsimp only [d']; split_ifs with h
    · exact Iff.rfl
    · exact iff_of_false (mul_ne_zero hc.ne' (ne_of_lt (not_le.mp h))) (ne_of_lt (not_le.mp h))
  · dsimp only [d']; split_ifs with h
    · exact iff_of_false (not_lt.mpr h) (not_lt.mpr h)
    · exact ⟨fun _ ↦ not_le.mp h, fun hi ↦ mul_neg_of_pos_of_neg hc hi⟩

private lemma conjOrth_diagSymm_apply {α : Type*} [Fintype α] [DecidableEq α]
    (Q : orthogonalGroup α ℝ) (f : α → ℝ) (a b : α) :
    (conjOrth Q (diagSymm f)).toMatrix a b = ∑ u : α, Q.1 a u * f u * Q.1 b u := by
  rw [conjOrth_toMatrix, toMatrix_diagSymm, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single u
    (fun v _ huv ↦ by simp [huv])
    (fun hu ↦ absurd (Finset.mem_univ u) hu)]
  simp [Matrix.transpose_apply]

private lemma posPart_principalSubmatrix_conjOrth_eq [DecidableEq n]
    {P : StandardSdp n m} {σ : ℝ} {Zbar Xsc Ssc Hbar : SymmFrobenius n}
    {isP : n → Prop} [DecidablePred isP] {d : n → ℝ}
    (_hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d)
    {Q0 : orthogonalGroup {i // d i = 0} ℝ} {e0 : {i // d i = 0} → ℝ}
    (hH00 : principalSubmatrix (fun i ↦ d i = 0) Hbar = conjOrth Q0 (diagSymm e0))
    (he0_P : ∀ a, isP a.1 → 0 ≤ e0 a) (he0_D : ∀ a, ¬ isP a.1 → e0 a ≤ 0) :
    let H0 := principalSubmatrix (fun i ↦ d i = 0) Hbar
    H0.posPart = conjOrth Q0 (diagSymm (fun a ↦ if isP a.1 then e0 a else 0)) ∧
      H0.negPart = conjOrth Q0 (diagSymm (fun a ↦ if isP a.1 then 0 else e0 a)) := by
  intro H0
  dsimp only [H0]
  have hpos : (principalSubmatrix (fun i ↦ d i = 0) Hbar).posPart =
      conjOrth Q0 (diagSymm (fun a ↦ if isP a.1 then e0 a else 0)) := by
    rw [hH00, posPart_conjOrth, posPart_diagSymm]
    congr 1; ext a b; by_cases hab : a = b
    · subst hab; by_cases ha : isP a.1
      · simp [ha, max_eq_left (he0_P a ha)]
      · simp [ha, max_eq_right (he0_D a ha)]
    · simp [hab]
  have hneg : (principalSubmatrix (fun i ↦ d i = 0) Hbar).negPart =
      conjOrth Q0 (diagSymm (fun a ↦ if isP a.1 then 0 else e0 a)) := by
    rw [hH00, negPart_conjOrth, negPart_diagSymm]
    congr 1; ext a b; by_cases hab : a = b
    · subst hab; by_cases ha : isP a.1
      · simp [ha, min_eq_right (he0_P a ha)]
      · simp [ha, min_eq_left (he0_D a ha)]
    · simp [hab]
  exact ⟨hpos, hneg⟩

private lemma sigma_update_Hbar_entry [DecidableEq n]
    {P : StandardSdp n m} {σ : ℝ} {Zbar Xsc Ssc Hbar : SymmFrobenius n}
    {isP : n → Prop} [DecidablePred isP] {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d) (hHbar : Hbar ∈ P.coneC Zbar)
    (c : ℝ) (i j : n) :
    (firstDirDeriv SymmFrobenius.posPart Zbar Hbar +
        c • firstDirDeriv SymmFrobenius.negPart Zbar Hbar).toMatrix i j =
      (if (0 < d i ∧ 0 ≤ d j) ∨ (0 ≤ d i ∧ 0 < d j) ∨
          (d i = 0 ∧ d j = 0 ∧ isP i ∧ isP j) then 1 else c) * Hbar.toMatrix i j := by
  rw [hAlign.Zbar_eq, firstDirDeriv_posPart_diag, firstDirDeriv_negPart_diag,
    map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  obtain ⟨_, _, h14, h00, _, _⟩ := P.mem_coneC_aligned_decomp hAlign hHbar
  rcases lt_trichotomy (d i) 0 with hi | hi | hi <;>
    rcases lt_trichotomy (d j) 0 with hj | hj | hj
  · rw [toMatrix_posPartFirstDerivDiag_neg_nonpos d Hbar hi hj.le,
      toMatrix_negPartFirstDerivDiag_neg_nonpos d Hbar hi hj.le]
    simp [not_lt.mpr hi.le, not_le.mpr hi, hi.ne]
  · rw [toMatrix_posPartFirstDerivDiag_neg_nonpos d Hbar hi hj.le,
      toMatrix_negPartFirstDerivDiag_neg_nonpos d Hbar hi hj.le]
    simp [not_lt.mpr hi.le, not_le.mpr hi, hi.ne]
  · rw [toMatrix_posPartFirstDerivDiag_neg_pos d Hbar hi hj,
      toMatrix_negPartFirstDerivDiag_neg_pos d Hbar hi hj, h14 i j (Or.inr ⟨hi, hj⟩)]
    simp
  · rw [toMatrix_posPartFirstDerivDiag_zero_neg d Hbar hi hj,
      toMatrix_negPartFirstDerivDiag_zero_neg d Hbar hi hj]
    simp [not_lt.mpr hj.le, not_le.mpr hj, hj.ne]
  · rw [toMatrix_posPartFirstDerivDiag_zero_zero d Hbar hi hj,
      toMatrix_negPartFirstDerivDiag_zero_zero d Hbar hi hj]
    obtain ⟨Q0, e0, hQ0_blk, hH00, he0_P, he0_D⟩ := exists_blockDiag_orth_diag_H00 hAlign hHbar
    obtain ⟨hpos, hneg⟩ := posPart_principalSubmatrix_conjOrth_eq hAlign hH00 he0_P he0_D
    have hHij : Hbar.toMatrix i j =
        (conjOrth Q0 (diagSymm e0)).toMatrix ⟨i, hi⟩ ⟨j, hj⟩ := by
      rw [← hH00, toMatrix_principalSubmatrix_apply]
    rw [hpos, hneg, hHij, conjOrth_diagSymm_apply, conjOrth_diagSymm_apply,
      conjOrth_diagSymm_apply, Finset.mul_sum]
    rw [← Finset.sum_add_distrib (f := fun u : {k // d k = 0} ↦
        (Q0.1 ⟨i, hi⟩ u * (if isP u.1 then e0 u else 0)) * Q0.1 ⟨j, hj⟩ u)
      (g := fun u : {k // d k = 0} ↦
        c * ((Q0.1 ⟨i, hi⟩ u * (if isP u.1 then 0 else e0 u)) * Q0.1 ⟨j, hj⟩ u))]
    by_cases hpi : isP i <;> by_cases hpj : isP j
    · have hcond : (0 < d i ∧ 0 ≤ d j) ∨ (0 ≤ d i ∧ 0 < d j) ∨
          (d i = 0 ∧ d j = 0 ∧ isP i ∧ isP j) := Or.inr (Or.inr ⟨hi, hj, hpi, hpj⟩)
      split_ifs
      rw [one_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hpu : isP u.1
      · simp [hpu]
      · have hq : Q0.1 ⟨i, hi⟩ u = 0 := hQ0_blk ⟨i, hi⟩ u (by simp [hpi, hpu])
        simp [hq]
    · have hzero : (conjOrth Q0 (diagSymm e0)).toMatrix ⟨i, hi⟩ ⟨j, hj⟩ = 0 := by
        rw [← hHij]; exact h00 i j hi hj (Or.inl ⟨hpi, hpj⟩)
      rw [conjOrth_diagSymm_apply] at hzero
      rw [hzero, mul_zero]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hpu : isP u.1
      · have hq : Q0.1 ⟨j, hj⟩ u = 0 := hQ0_blk ⟨j, hj⟩ u (by simp [hpj, hpu])
        simp [hq]
      · have hq : Q0.1 ⟨i, hi⟩ u = 0 := hQ0_blk ⟨i, hi⟩ u (by simp [hpi, hpu])
        simp [hq]
    · have hzero : (conjOrth Q0 (diagSymm e0)).toMatrix ⟨i, hi⟩ ⟨j, hj⟩ = 0 := by
        rw [← hHij]; exact h00 i j hi hj (Or.inr ⟨hpi, hpj⟩)
      rw [conjOrth_diagSymm_apply] at hzero
      rw [hzero, mul_zero]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hpu : isP u.1
      · have hq : Q0.1 ⟨i, hi⟩ u = 0 := hQ0_blk ⟨i, hi⟩ u (by simp [hpi, hpu])
        simp [hq]
      · have hq : Q0.1 ⟨j, hj⟩ u = 0 := hQ0_blk ⟨j, hj⟩ u (by simp [hpj, hpu])
        simp [hq]
    · have hcond : ¬ ((0 < d i ∧ 0 ≤ d j) ∨ (0 ≤ d i ∧ 0 < d j) ∨
          (d i = 0 ∧ d j = 0 ∧ isP i ∧ isP j)) := by simp [hi, hj, hpi, hpj]
      split_ifs
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hpu : isP u.1
      · have hq : Q0.1 ⟨i, hi⟩ u = 0 := hQ0_blk ⟨i, hi⟩ u (by simp [hpi, hpu])
        simp [hq]
      · simp [hpu]
  · rw [toMatrix_posPartFirstDerivDiag_zero_pos d Hbar hi hj,
      toMatrix_negPartFirstDerivDiag_zero_pos d Hbar hi hj]
    simp [hi, hj]
  · rw [toMatrix_posPartFirstDerivDiag_pos_neg d Hbar hi hj,
      toMatrix_negPartFirstDerivDiag_pos_neg d Hbar hi hj, h14 i j (Or.inl ⟨hi, hj⟩)]
    simp
  · rw [toMatrix_posPartFirstDerivDiag_pos_nonneg d Hbar hi hj.ge,
      toMatrix_negPartFirstDerivDiag_pos_nonneg d Hbar hi hj.ge]
    simp [hi, hj]
  · rw [toMatrix_posPartFirstDerivDiag_pos_nonneg d Hbar hi hj.le,
      toMatrix_negPartFirstDerivDiag_pos_nonneg d Hbar hi hj.le]
    simp [hi, hj.le]

/-- Alignment preservation under $\sigma \mapsto \sigma'$ ($0 < \sigma, \sigma'$):
if `(P, σ, Zbar, Xsc, Ssc, isP, d)` is aligned, then `(P, σ', Zbar', Xsc, Ssc, isP, d')` is aligned
with $d'_i = d_i$ for $d_i \ge 0$ and $d'_i = \frac{\sigma'}{\sigma} d_i$ for $d_i < 0$. -/
theorem StandardSdp.IsAlignedDiag.sigma_update [DecidableEq n] {P : StandardSdp n m} {σ σ' : ℝ}
    (hσ' : 0 < σ') {Zbar Xsc Ssc : SymmFrobenius n} {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d) :
    let d' : n → ℝ := fun i ↦ if 0 ≤ d i then d i else (σ' / σ) * d i
    P.IsAlignedDiag σ' (Zbar.posPart + (σ' / σ) • Zbar.negPart) Xsc Ssc isP d' := by
  intro d'
  have hσ := hAlign.sigma_pos
  have hc : 0 < σ' / σ := div_pos hσ' hσ
  have hZ' : Zbar.posPart + (σ' / σ) • Zbar.negPart = diagSymm d' := by
    rw [hAlign.Zbar_eq, posPart_diagSymm, negPart_diagSymm]
    ext i j
    simp only [map_add, map_smul, toMatrix_diagSymm, Matrix.add_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      by_cases hi : 0 ≤ d i
      · simp [d', hi]
      · have hi' : d i < 0 := lt_of_not_ge hi
        simp [d', hi, max_eq_right hi'.le, min_eq_left hi'.le]
    · simp [hij]
  refine ⟨hAlign.surjective_A, hσ', hAlign.Xsc_mem, hAlign.Ssc_mem, hZ',
    (P.mem_diffOptSet_sigma_update_iff hσ hσ' Zbar).mp hAlign.Zbar_mem,
    fun i hpi ↦ ?_, fun i hni ↦ ?_, hAlign.Xsc_posDef, hAlign.Xsc_zero, hAlign.Ssc_posDef,
    hAlign.Ssc_zero⟩
  · have hdi := hAlign.d_nonneg_of_isP i hpi
    simp [d', hdi]
  · have hdi := hAlign.d_nonpos_of_not_isP i hni
    dsimp only [d']
    split_ifs with h0
    · exact le_antisymm hdi h0 ▸ le_rfl
    · exact mul_nonpos_of_nonneg_of_nonpos hc.le hdi

/-- **Lemma 12 (`lem:mdvZ-sigma:H-new-partition`)**, aligned form:
for `Hbar ∈ P.coneC Zbar`, setting
`Hbar' := firstDirDeriv posPart Zbar Hbar + (σ' / σ) • firstDirDeriv negPart Zbar Hbar` and
`Zbar' := Zbar.posPart + (σ' / σ) • Zbar.negPart`, we have
`firstDirDeriv posPart Zbar' Hbar' = firstDirDeriv posPart Zbar Hbar` and
`firstDirDeriv negPart Zbar' Hbar' = (σ' / σ) • firstDirDeriv negPart Zbar Hbar`. -/
theorem StandardSdp.IsAlignedDiag.firstDirDeriv_sigma_update [DecidableEq n]
    {P : StandardSdp n m} {σ σ' : ℝ} (hσ' : 0 < σ')
    {Zbar Xsc Ssc Hbar : SymmFrobenius n} {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d) (hHbar : Hbar ∈ P.coneC Zbar) :
    let Zbar' := Zbar.posPart + (σ' / σ) • Zbar.negPart
    let Hbar' := firstDirDeriv SymmFrobenius.posPart Zbar Hbar +
      (σ' / σ) • firstDirDeriv SymmFrobenius.negPart Zbar Hbar
    firstDirDeriv SymmFrobenius.posPart Zbar' Hbar' =
        firstDirDeriv SymmFrobenius.posPart Zbar Hbar ∧
      firstDirDeriv SymmFrobenius.negPart Zbar' Hbar' =
        (σ' / σ) • firstDirDeriv SymmFrobenius.negPart Zbar Hbar := by
  intro Zbar' Hbar'
  have hσ := hAlign.sigma_pos
  have hc : 0 < σ' / σ := div_pos hσ' hσ
  obtain ⟨hU, hV, _, _, _, _⟩ := P.mem_coneC_aligned_decomp hAlign hHbar
  set U := firstDirDeriv SymmFrobenius.posPart Zbar Hbar
  set V := firstDirDeriv SymmFrobenius.negPart Zbar Hbar
  let d' : n → ℝ := fun i ↦ if 0 ≤ d i then d i else (σ' / σ) * d i
  have hAlign' := hAlign.sigma_update hσ'
  have hU' : U ∈ P.coneCX isP d' := by
    obtain ⟨hUA, hUneg, hUz, hUpsd⟩ := (P.mem_coneCX_iff isP d U).mp hU
    refine (P.mem_coneCX_iff isP d' U).mpr ⟨hUA, fun i j hij ↦ ?_, fun i j hi hj hnp ↦ ?_, ?_⟩
    · apply hUneg; rcases hij with hi | hj
      · left; exact (sigma_update_d_sign_iff hc i).2.2.mp hi
      · right; exact (sigma_update_d_sign_iff hc j).2.2.mp hj
    · exact hUz i j ((sigma_update_d_sign_iff hc i).2.1.mp hi)
        ((sigma_update_d_sign_iff hc j).2.1.mp hj) hnp
    · exact psd_submatrix_of_eq hUpsd
        (fun a ↦ ⟨a.1, (sigma_update_d_sign_iff hc a.1).2.1.mp a.2.1, a.2.2⟩) fun _ _ ↦ rfl
  have hV' : (σ' / σ) • V ∈ P.coneCS isP d' := by
    have hVsmul : (σ' / σ) • V ∈ P.coneCS isP d := (P.coneCS isP d).smul_mem hV hc.le
    obtain ⟨hVA, hVpos, hVz, hVnsd⟩ := (P.mem_coneCS_iff isP d ((σ' / σ) • V)).mp hVsmul
    refine (P.mem_coneCS_iff isP d' ((σ' / σ) • V)).mpr
      ⟨hVA, fun i j hij ↦ ?_, fun i j hi hj hp ↦ ?_, ?_⟩
    · apply hVpos; rcases hij with hi | hj
      · left; exact (sigma_update_d_sign_iff hc i).1.mp hi
      · right; exact (sigma_update_d_sign_iff hc j).1.mp hj
    · exact hVz i j ((sigma_update_d_sign_iff hc i).2.1.mp hi)
        ((sigma_update_d_sign_iff hc j).2.1.mp hj) hp
    · exact psd_submatrix_of_eq hVnsd
        (fun a ↦ ⟨a.1, (sigma_update_d_sign_iff hc a.1).2.1.mp a.2.1, a.2.2⟩) fun _ _ ↦ rfl
  exact P.coneCX_add_coneCS_deriv hAlign' hU' hV'

/-- **Lemma 12 (`lem:mdvZ-sigma:H-new-partition`)**, coordinate-free form:
under strict complementarity (`P.HasStrictComplementarity`), for `0 < σ`, `0 < σ'`,
`Zbar ∈ P.diffOptSet σ`, and `Hbar ∈ P.coneC Zbar`, setting
`Zbar' := Zbar.posPart + (σ' / σ) • Zbar.negPart` and
`Hbar' := firstDirDeriv posPart Zbar Hbar + (σ' / σ) • firstDirDeriv negPart Zbar Hbar`,
we have
`firstDirDeriv posPart Zbar' Hbar' = firstDirDeriv posPart Zbar Hbar` and
`firstDirDeriv negPart Zbar' Hbar' = (σ' / σ) • firstDirDeriv negPart Zbar Hbar`. -/
theorem StandardSdp.firstDirDeriv_sigma_update (P : StandardSdp n m)
    (hSC : P.HasStrictComplementarity) {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ')
    {Zbar : SymmFrobenius n} (hZbar : Zbar ∈ P.diffOptSet σ)
    {Hbar : SymmFrobenius n} (hHbar : Hbar ∈ P.coneC Zbar) :
    let Zbar' := Zbar.posPart + (σ' / σ) • Zbar.negPart
    let Hbar' := firstDirDeriv SymmFrobenius.posPart Zbar Hbar +
      (σ' / σ) • firstDirDeriv SymmFrobenius.negPart Zbar Hbar
    firstDirDeriv SymmFrobenius.posPart Zbar' Hbar' =
        firstDirDeriv SymmFrobenius.posPart Zbar Hbar ∧
      firstDirDeriv SymmFrobenius.negPart Zbar' Hbar' =
        (σ' / σ) • firstDirDeriv SymmFrobenius.negPart Zbar Hbar := by
  classical
  obtain ⟨Q, Xsc', Ssc', isP, d, hAlign, hHq⟩ :=
    exists_aligned_sigma_context P hSC hσ hZbar hHbar
  have hfd := hAlign.firstDirDeriv_sigma_update hσ' hHq
  dsimp only at hfd ⊢
  rw [sigma_update_conjOrth, sigma_update_dir_conjOrth,
    firstDirDeriv_posPart_conjOrth, firstDirDeriv_posPart_conjOrth,
    firstDirDeriv_negPart_conjOrth, firstDirDeriv_negPart_conjOrth,
    conjOrth_inv_conjOrth, conjOrth_inv_conjOrth, ← conjOrth_smul] at hfd
  exact ⟨(conjOrthLinearIsometryEquiv Q⁻¹).injective hfd.1,
    (conjOrthLinearIsometryEquiv Q⁻¹).injective hfd.2⟩

/-- **Lemma 13 (`lem:mdvZ-sigma:H-still-stall`)**, Part (i):
under strict complementarity,
  $\bar{H} \in \mathcal{C}(\bar{Z}) \implies \bar{H}' \in \mathcal{C}(\bar{Z}')$. -/
theorem StandardSdp.sigma_update_mem_coneC (P : StandardSdp n m)
    (hSC : P.HasStrictComplementarity) {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ')
    {Zbar : SymmFrobenius n} (hZbar : Zbar ∈ P.diffOptSet σ)
    {Hbar : SymmFrobenius n} (hHbar : Hbar ∈ P.coneC Zbar) :
    firstDirDeriv SymmFrobenius.posPart Zbar Hbar +
      (σ' / σ) • firstDirDeriv SymmFrobenius.negPart Zbar Hbar ∈
      P.coneC (Zbar.posPart + (σ' / σ) • Zbar.negPart) := by
  obtain ⟨hpA, hpP⟩ := (P.mem_coneC_iff_proj Zbar Hbar).mp hHbar
  obtain ⟨hp, hn⟩ := P.firstDirDeriv_sigma_update hSC hσ hσ' hZbar hHbar
  rw [P.mem_coneC_iff_proj, hp, hn, map_smul, hpA, hpP, smul_zero]
  exact ⟨rfl, rfl⟩

/-- **Lemma 13 (`lem:mdvZ-sigma:H-still-stall`)**, tangent-cone equivalence:
under strict complementarity, for `Hbar ∈ P.coneC Zbar`,
$\bar{H}' \in \mathcal{T}_{\mathcal{Z}_\star'}(\bar{Z}') \iff
\bar{H} \in \mathcal{T}_{\mathcal{Z}_\star}(\bar{Z})$. -/
theorem StandardSdp.sigma_update_mem_coneT_iff (P : StandardSdp n m)
    (hSC : P.HasStrictComplementarity) {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ')
    {Zbar : SymmFrobenius n} (hZbar : Zbar ∈ P.diffOptSet σ)
    {Hbar : SymmFrobenius n} (hHbar : Hbar ∈ P.coneC Zbar) :
    firstDirDeriv SymmFrobenius.posPart Zbar Hbar +
      (σ' / σ) • firstDirDeriv SymmFrobenius.negPart Zbar Hbar ∈
        P.coneT σ' (Zbar.posPart + (σ' / σ) • Zbar.negPart) ↔
      Hbar ∈ P.coneT σ Zbar := by
  classical
  obtain ⟨Q, Xsc', Ssc', isP, d, hAlign, hHq⟩ :=
    exists_aligned_sigma_context P hSC hσ hZbar hHbar
  set Zq := arxiv_2602_20103.conjOrth Q⁻¹ Zbar
  set Hq := arxiv_2602_20103.conjOrth Q⁻¹ Hbar
  set Zq' := Zq.posPart + (σ' / σ) • Zq.negPart
  set Hq' := firstDirDeriv SymmFrobenius.posPart Zq Hq +
    (σ' / σ) • firstDirDeriv SymmFrobenius.negPart Zq Hq
  have hZq' : Zq' = arxiv_2602_20103.conjOrth Q⁻¹ (Zbar.posPart + (σ' / σ) • Zbar.negPart) := by
    rw [← sigma_update_conjOrth]
  have hHq' : Hq' = arxiv_2602_20103.conjOrth Q⁻¹
      (firstDirDeriv SymmFrobenius.posPart Zbar Hbar +
        (σ' / σ) • firstDirDeriv SymmFrobenius.negPart Zbar Hbar) :=
    sigma_update_dir_conjOrth Q (σ' / σ) Zbar Hbar
  have h1 : firstDirDeriv SymmFrobenius.posPart Zbar Hbar +
      (σ' / σ) • firstDirDeriv SymmFrobenius.negPart Zbar Hbar ∈
      P.coneT σ' (Zbar.posPart + (σ' / σ) • Zbar.negPart) ↔
      Hq' ∈ (P.conjOrth Q).coneT σ' Zq' := by
    rw [hZq', P.mem_coneT_conjOrth_iff Q σ' _ Hq', hHq', conjOrth_conjOrth_inv]
  have h2 : Hbar ∈ P.coneT σ Zbar ↔ Hq ∈ (P.conjOrth Q).coneT σ Zq := by
    have h := (P.mem_coneT_conjOrth_iff Q σ Zbar Hq).symm
    rwa [conjOrth_conjOrth_inv] at h
  rw [h1, h2]
  have hAlign' := hAlign.sigma_update hσ'
  have hHq'C : Hq' ∈ (P.conjOrth Q).coneC Zq' := by
    rw [hZq', P.mem_coneC_conjOrth_iff Q _ Hq', hHq', conjOrth_conjOrth_inv]
    exact P.sigma_update_mem_coneC hSC hσ hσ' hZbar hHbar
  rw [(P.conjOrth Q).coneT_eq_coneC_inter_zero_blocks hAlign,
    (P.conjOrth Q).coneT_eq_coneC_inter_zero_blocks hAlign']
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq]
  have hc : 0 < σ' / σ := div_pos hσ' hσ
  have hHq'_entry : ∀ i j : n,
      Hq'.toMatrix i j = (if (0 < d i ∧ 0 ≤ d j) ∨ (0 ≤ d i ∧ 0 < d j) ∨
        (d i = 0 ∧ d j = 0 ∧ isP i ∧ isP j) then 1 else σ' / σ) * Hq.toMatrix i j :=
    sigma_update_Hbar_entry hAlign hHq (σ' / σ)
  refine ⟨fun ⟨_, h13', h24'⟩ ↦ ⟨hHq, fun i j hi hj hnj ↦ ?_, fun i j hi hpi hj ↦ ?_⟩,
      fun ⟨_, h13, h24⟩ ↦ ⟨hHq'C, fun i j hi hj hnj ↦ ?_, fun i j hi hpi hj ↦ ?_⟩⟩
  · have h := h13' i j ((sigma_update_d_sign_iff hc i).1.mpr hi)
      ((sigma_update_d_sign_iff hc j).2.1.mpr hj) hnj
    rw [hHq'_entry, mul_eq_zero] at h
    exact h.resolve_left (by split_ifs <;> positivity)
  · have h := h24' i j ((sigma_update_d_sign_iff hc i).2.1.mpr hi) hpi
      ((sigma_update_d_sign_iff hc j).2.2.mpr hj)
    rw [hHq'_entry, mul_eq_zero] at h
    exact h.resolve_left (by split_ifs <;> positivity)
  · rw [hHq'_entry, h13 i j ((sigma_update_d_sign_iff hc i).1.mp hi)
      ((sigma_update_d_sign_iff hc j).2.1.mp hj) hnj, mul_zero]
  · rw [hHq'_entry, h24 i j ((sigma_update_d_sign_iff hc i).2.1.mp hi) hpi
      ((sigma_update_d_sign_iff hc j).2.2.mp hj), mul_zero]

/-- **Lemma 13 (`lem:mdvZ-sigma:H-still-stall`)**: under strict complementarity,
if $\bar{H} \in \mathcal{C}(\bar{Z}) \setminus \mathcal{T}_{\mathcal{Z}_\star}(\bar{Z})$, then
$\bar{H}' \in \mathcal{C}(\bar{Z}') \setminus \mathcal{T}_{\mathcal{Z}_\star'}(\bar{Z}')$. -/
theorem StandardSdp.sigma_update_mem_coneC_diff_coneT (P : StandardSdp n m)
    (hSC : P.HasStrictComplementarity) {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ')
    {Zbar : SymmFrobenius n} (hZbar : Zbar ∈ P.diffOptSet σ)
    {Hbar : SymmFrobenius n}
    (hHbar : Hbar ∈ (P.coneC Zbar : Set (SymmFrobenius n)) \ P.coneT σ Zbar) :
    firstDirDeriv SymmFrobenius.posPart Zbar Hbar +
        (σ' / σ) • firstDirDeriv SymmFrobenius.negPart Zbar Hbar ∈
      (P.coneC (Zbar.posPart + (σ' / σ) • Zbar.negPart) : Set (SymmFrobenius n)) \
        P.coneT σ' (Zbar.posPart + (σ' / σ) • Zbar.negPart) :=
  ⟨P.sigma_update_mem_coneC hSC hσ hσ' hZbar hHbar.1,
    fun hT' ↦ hHbar.2 ((P.sigma_update_mem_coneT_iff hSC hσ hσ' hZbar hHbar.1).mp hT')⟩

end FirstOrderSigmaEffect

/-! ### 2. Second-order effect of $\sigma \mapsto \sigma'$ (Proposition 12) -/

section SecondOrderSigmaEffect
variable {n m : Type*} [Fintype n] [Fintype m]

private noncomputable def sigmaZeroEquiv (d : n → ℝ) (c : ℝ) (hc : c ≠ 0) :
    {i // (if 0 ≤ d i then d i else c * d i) = 0} ≃ {i // d i = 0} :=
  Equiv.subtypeEquivRight fun i ↦ by
    split_ifs with h
    · exact Iff.rfl
    · exact ⟨fun hmul ↦ (mul_eq_zero.mp hmul).resolve_left hc, fun hi ↦ by rw [hi, mul_zero]⟩

private noncomputable def sigmaZeroOrth [DecidableEq n] (d : n → ℝ) (c : ℝ) (hc : c ≠ 0)
    (Q0 : orthogonalGroup {i // d i = 0} ℝ) :
    orthogonalGroup {i // (if 0 ≤ d i then d i else c * d i) = 0} ℝ :=
  let e := sigmaZeroEquiv d c hc
  ⟨Q0.1.submatrix e e, by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply]
    rw [e.sum_comp (fun j ↦ Q0.1 (e a) j * Q0.1 (e b) j)]
    have h := congrFun (congrFun (orth_mul_transpose Q0) (e a)) (e b)
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simpa [e.apply_eq_iff_eq] using h⟩

private lemma conjOrth_sigmaZeroOrth [DecidableEq n] (d : n → ℝ) (c : ℝ) (hc : c ≠ 0)
    (Q0 : orthogonalGroup {i // d i = 0} ℝ) (X : SymmFrobenius n) :
    (conjOrth (sigmaZeroOrth d c hc Q0)⁻¹
        (principalSubmatrix (fun i ↦ (if 0 ≤ d i then d i else c * d i) = 0) X)).toMatrix =
      (conjOrth Q0⁻¹ (principalSubmatrix (fun i ↦ d i = 0) X)).toMatrix.submatrix
        (sigmaZeroEquiv d c hc) (sigmaZeroEquiv d c hc) := by
  ext a b
  simp only [conjOrth_toMatrix, orth_inv_val, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply, toMatrix_principalSubmatrix_apply, sigmaZeroOrth]
  let e := sigmaZeroEquiv d c hc
  have hinner : ∀ u : {i // (if 0 ≤ d i then d i else c * d i) = 0},
      (∑ v : {i // (if 0 ≤ d i then d i else c * d i) = 0},
        Q0.1 (e v) (e a) * X.toMatrix v.1 u.1) =
      ∑ v : {i // d i = 0}, Q0.1 v (e a) * X.toMatrix v.1 u.1 := fun u ↦
    e.sum_comp (fun v : {i // d i = 0} ↦ Q0.1 v (e a) * X.toMatrix v.1 u.1)
  have houter : (∑ u : {i // (if 0 ≤ d i then d i else c * d i) = 0},
      (∑ v : {i // d i = 0}, Q0.1 v (e a) * X.toMatrix v.1 (e u).1) * Q0.1 (e u) (e b)) =
      ∑ u : {i // d i = 0},
        (∑ v : {i // d i = 0}, Q0.1 v (e a) * X.toMatrix v.1 u.1) * Q0.1 u (e b) :=
    e.sum_comp (fun u : {i // d i = 0} ↦
      (∑ v : {i // d i = 0}, Q0.1 v (e a) * X.toMatrix v.1 u.1) * Q0.1 u (e b))
  calc ∑ j : {i // (if 0 ≤ d i then d i else c * d i) = 0},
        (∑ j_1 : {i // (if 0 ≤ d i then d i else c * d i) = 0},
          Q0.1 (e j_1) (e a) * X.toMatrix j_1.1 j.1) * Q0.1 (e j) (e b)
      = ∑ u : {i // (if 0 ≤ d i then d i else c * d i) = 0},
          (∑ v : {i // d i = 0}, Q0.1 v (e a) * X.toMatrix v.1 (e u).1) * Q0.1 (e u) (e b) :=
        Finset.sum_congr rfl fun u _ ↦ congrArg (· * Q0.1 (e u) (e b)) (hinner u)
    _ = ∑ u : {i // d i = 0},
          (∑ v : {i // d i = 0}, Q0.1 v (e a) * X.toMatrix v.1 u.1) * Q0.1 u (e b) := houter

private lemma sigma_update_H00_diag [DecidableEq n]
    {P : StandardSdp n m} {σ : ℝ} {Zbar Xsc Ssc Hbar : SymmFrobenius n}
    {isP : n → Prop} [DecidablePred isP] {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d)
    {Q0 : orthogonalGroup {i // d i = 0} ℝ} {e0 : {i // d i = 0} → ℝ}
    (hH00 : principalSubmatrix (fun i ↦ d i = 0) Hbar = conjOrth Q0 (diagSymm e0))
    (he0_P : ∀ a, isP a.1 → 0 ≤ e0 a) (he0_D : ∀ a, ¬ isP a.1 → e0 a ≤ 0)
    (c : ℝ) (hc : c ≠ 0) :
    let d' : n → ℝ := fun i ↦ if 0 ≤ d i then d i else c * d i
    let Hbar' := firstDirDeriv SymmFrobenius.posPart Zbar Hbar +
      c • firstDirDeriv SymmFrobenius.negPart Zbar Hbar
    let Q0' := sigmaZeroOrth d c hc Q0
    let e0' : {i // d' i = 0} → ℝ := fun a ↦
      let b := sigmaZeroEquiv d c hc a
      if isP a.1 then e0 b else c * e0 b
    principalSubmatrix (fun i ↦ d' i = 0) Hbar' = conjOrth Q0' (diagSymm e0') := by
  intro d' Hbar' Q0' e0'
  let e := sigmaZeroEquiv d c hc
  obtain ⟨hH0pos, hH0neg⟩ := posPart_principalSubmatrix_conjOrth_eq hAlign hH00 he0_P he0_D
  ext a b
  have ha0 : d a.1 = 0 := (e a).2
  have hb0 : d b.1 = 0 := (e b).2
  have h1 := congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix ⟨a.1, ha0⟩ ⟨b.1, hb0⟩) hH0pos
  have h2 := congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix ⟨a.1, ha0⟩ ⟨b.1, hb0⟩) hH0neg
  rw [toMatrix_principalSubmatrix_apply]
  dsimp only [Hbar']
  rw [hAlign.Zbar_eq, firstDirDeriv_posPart_diag, firstDirDeriv_negPart_diag, map_add, map_smul,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    toMatrix_posPartFirstDerivDiag_zero_zero d Hbar ha0 hb0,
    toMatrix_negPartFirstDerivDiag_zero_zero d Hbar ha0 hb0, h1, h2,
    conjOrth_diagSymm_apply, conjOrth_diagSymm_apply, conjOrth_diagSymm_apply]
  have hs1 : (∑ u : {i // d i = 0}, Q0.1 ⟨a.1, ha0⟩ u * (if isP u.1 then e0 u else 0) *
      Q0.1 ⟨b.1, hb0⟩ u) = ∑ u : {i // d' i = 0},
      Q0.1 (e a) (e u) * (if isP u.1 then e0 (e u) else 0) * Q0.1 (e b) (e u) :=
    (e.sum_comp (fun u : {i // d i = 0} ↦
      Q0.1 (e a) u * (if isP u.1 then e0 u else 0) * Q0.1 (e b) u)).symm
  have hs2 : (∑ u : {i // d i = 0}, Q0.1 ⟨a.1, ha0⟩ u * (if isP u.1 then 0 else e0 u) *
      Q0.1 ⟨b.1, hb0⟩ u) = ∑ u : {i // d' i = 0},
      Q0.1 (e a) (e u) * (if isP u.1 then 0 else e0 (e u)) * Q0.1 (e b) (e u) :=
    (e.sum_comp (fun u : {i // d i = 0} ↦
      Q0.1 (e a) u * (if isP u.1 then 0 else e0 u) * Q0.1 (e b) u)).symm
  rw [hs1, hs2, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  dsimp only [Q0', sigmaZeroOrth, e0', Matrix.submatrix_apply]
  by_cases hu : isP u.1 <;> simp [hu] <;> ring

private lemma sigma_update_cone_submatrix_iff {α β : Type*} [Finite α] [Finite β]
    (f : α ≃ β) (M : Matrix α α ℝ) (N : Matrix β β ℝ) (hmat : M = N.submatrix f f) :
    M.PosSemidef ↔ N.PosSemidef := by
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  rw [hmat]
  exact ⟨fun h ↦ by
      have h2 := h.submatrix f.symm
      convert h2 using 1
      ext x y; simp [Matrix.submatrix_apply],
    fun h ↦ h.submatrix f⟩

/-- **Proposition 12 (`prop:mdvZ-sigma:update`)**, cone invariance:
under aligned coordinates and sign-aligned diagonalization `(Q0, e0)` of `H00`, the updated `Hbar'`
admits a block-diagonal diagonalization `(Q0', e0')` of `H00'` for which
`P.coneKPX isP d' Q0' e0' = P.coneKPX isP d Q0 e0` and
`P.coneKPS isP d' Q0' e0' = P.coneKPS isP d Q0 e0`. -/
theorem StandardSdp.IsAlignedDiag.coneKPX_coneKPS_sigma_update [DecidableEq n]
    {P : StandardSdp n m} {σ σ' : ℝ} (hσ' : 0 < σ')
    {Zbar Xsc Ssc Hbar : SymmFrobenius n} {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d)
    {Q0 : orthogonalGroup {i // d i = 0} ℝ} {e0 : {i // d i = 0} → ℝ}
    (hQ0_blk : ∀ a b, isP a.1 ≠ isP b.1 → Q0.1 a b = 0)
    (hH00 : principalSubmatrix (fun i ↦ d i = 0) Hbar =
      arxiv_2602_20103.conjOrth Q0 (diagSymm e0))
    (he0_P : ∀ a, isP a.1 → 0 ≤ e0 a) (he0_D : ∀ a, ¬ isP a.1 → e0 a ≤ 0) :
    let d' : n → ℝ := fun i ↦ if 0 ≤ d i then d i else (σ' / σ) * d i
    let Hbar' := firstDirDeriv SymmFrobenius.posPart Zbar Hbar +
      (σ' / σ) • firstDirDeriv SymmFrobenius.negPart Zbar Hbar
    ∃ (Q0' : orthogonalGroup {i // d' i = 0} ℝ) (e0' : {i // d' i = 0} → ℝ),
      (∀ a b, isP a.1 ≠ isP b.1 → Q0'.1 a b = 0) ∧
      principalSubmatrix (fun i ↦ d' i = 0) Hbar' =
        arxiv_2602_20103.conjOrth Q0' (diagSymm e0') ∧
      (∀ a, isP a.1 → 0 ≤ e0' a) ∧ (∀ a, ¬ isP a.1 → e0' a ≤ 0) ∧
      P.coneKPX isP d' Q0' e0' = P.coneKPX isP d Q0 e0 ∧
      P.coneKPS isP d' Q0' e0' = P.coneKPS isP d Q0 e0 := by
  classical
  intro d' Hbar'
  have hσ := hAlign.sigma_pos
  have hc : 0 < σ' / σ := div_pos hσ' hσ
  let e := sigmaZeroEquiv d (σ' / σ) hc.ne'
  let Q0' := sigmaZeroOrth d (σ' / σ) hc.ne' Q0
  let e0' : {i // d' i = 0} → ℝ := fun a ↦
    if isP a.1 then e0 (e a) else (σ' / σ) * e0 (e a)
  have hQ0' : ∀ a b : {i // d' i = 0}, isP a.1 ≠ isP b.1 → Q0'.1 a b = 0 := fun a b hab ↦
    hQ0_blk (e a) (e b) hab
  have hH00' : principalSubmatrix (fun i ↦ d' i = 0) Hbar' =
      arxiv_2602_20103.conjOrth Q0' (diagSymm e0') :=
    sigma_update_H00_diag hAlign hH00 he0_P he0_D (σ' / σ) hc.ne'
  have he0'P : ∀ a, isP a.1 → 0 ≤ e0' a := fun a ha ↦ by
    dsimp only [e0']; simp [ha, he0_P (e a) ha]
  have he0'D : ∀ a, ¬ isP a.1 → e0' a ≤ 0 := fun a ha ↦ by
    dsimp only [e0']; simp [ha, mul_nonpos_of_nonneg_of_nonpos hc.le (he0_D (e a) ha)]
  have he0'_neg : ∀ a, e0' a < 0 ↔ e0 (e a) < 0 := fun a ↦ by
    dsimp only [e0']; split_ifs with ha
    · exact Iff.rfl
    · exact ⟨fun h ↦ by_contra fun hle ↦ h.not_ge (mul_nonneg hc.le (not_lt.mp hle)),
        fun h ↦ mul_neg_of_pos_of_neg hc h⟩
  have he0'_pos : ∀ a, 0 < e0' a ↔ 0 < e0 (e a) := fun a ↦ by
    dsimp only [e0']; split_ifs with ha
    · exact Iff.rfl
    · exact iff_of_false (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hc.le (he0_D (e a) ha)))
        (not_lt.mpr (he0_D (e a) ha))
  have he0'_zero : ∀ a, e0' a = 0 ↔ e0 (e a) = 0 := fun a ↦ by
    dsimp only [e0']; split_ifs with ha
    · exact Iff.rfl
    · exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left hc.ne', fun h ↦ by rw [h, mul_zero]⟩
  have hKPX : P.coneKPX isP d' Q0' e0' = P.coneKPX isP d Q0 e0 := by
    apply SetLike.coe_injective; ext W
    simp only [SetLike.mem_coe, P.mem_coneKPX_iff]
    refine and_congr_right fun _ ↦ and_congr ?_ (and_congr ?_ ?_)
    · dsimp only [d']; simp_rw [(sigma_update_d_sign_iff hc _).2.2]
    · refine ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ ?_⟩
      · have hea : e (e.symm a) = a := Subtype.ext rfl
        have heb : e (e.symm b) = b := Subtype.ext rfl
        have h' := h (e.symm a) (e.symm b) (by
          rcases hab with ha | hb | ⟨ha0, hb0, hnp⟩
          · exact Or.inl ((he0'_neg (e.symm a)).mpr (by rw [hea]; exact ha))
          · exact Or.inr (Or.inl ((he0'_neg (e.symm b)).mpr (by rw [heb]; exact hb)))
          · exact Or.inr (Or.inr ⟨(he0'_zero (e.symm a)).mpr (by rw [hea]; exact ha0),
              (he0'_zero (e.symm b)).mpr (by rw [heb]; exact hb0), hnp⟩))
        have hcz := congrFun (congrFun (conjOrth_sigmaZeroOrth d (σ' / σ) hc.ne' Q0 W)
          (e.symm a)) (e.symm b)
        rw [Matrix.submatrix_apply, hea, heb] at hcz
        exact hcz.symm.trans h'
      · have hcz := congrFun (congrFun (conjOrth_sigmaZeroOrth d (σ' / σ) hc.ne' Q0 W) a) b
        rw [hcz, Matrix.submatrix_apply]
        exact h (e a) (e b) (by
          rcases hab with ha | hb | ⟨ha0, hb0, hnp⟩
          · exact Or.inl ((he0'_neg a).mp ha)
          · exact Or.inr (Or.inl ((he0'_neg b).mp hb))
          · exact Or.inr (Or.inr ⟨(he0'_zero a).mp ha0, (he0'_zero b).mp hb0, hnp⟩))
    · let f : {a : {i // d' i = 0} // e0' a = 0 ∧ isP a.1} ≃
          {a : {i // d i = 0} // e0 a = 0 ∧ isP a.1} :=
        ⟨fun x ↦ ⟨e x.1, (he0'_zero x.1).mp x.2.1, x.2.2⟩,
          fun x ↦ ⟨e.symm x.1, (he0'_zero (e.symm x.1)).mpr (by
            rw [show e (e.symm x.1) = x.1 from Subtype.ext rfl]; exact x.2.1), x.2.2⟩,
          fun x ↦ Subtype.ext (Subtype.ext rfl),
          fun x ↦ Subtype.ext (Subtype.ext rfl)⟩
      refine sigma_update_cone_submatrix_iff f _ _ ?_
      ext x y
      simp only [toMatrix_principalSubmatrix_apply, Matrix.submatrix_apply]
      exact congrFun (congrFun (conjOrth_sigmaZeroOrth d (σ' / σ) hc.ne' Q0 W) x.1) y.1
  have hKPS : P.coneKPS isP d' Q0' e0' = P.coneKPS isP d Q0 e0 := by
    apply SetLike.coe_injective; ext W
    simp only [SetLike.mem_coe, P.mem_coneKPS_iff]
    refine and_congr_right fun _ ↦ and_congr ?_ (and_congr ?_ ?_)
    · dsimp only [d']; simp_rw [(sigma_update_d_sign_iff hc _).1]
    · refine ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ ?_⟩
      · have hea : e (e.symm a) = a := Subtype.ext rfl
        have heb : e (e.symm b) = b := Subtype.ext rfl
        have h' := h (e.symm a) (e.symm b) (by
          rcases hab with ha | hb | ⟨ha0, hb0, hp⟩
          · exact Or.inl ((he0'_pos (e.symm a)).mpr (by rw [hea]; exact ha))
          · exact Or.inr (Or.inl ((he0'_pos (e.symm b)).mpr (by rw [heb]; exact hb)))
          · exact Or.inr (Or.inr ⟨(he0'_zero (e.symm a)).mpr (by rw [hea]; exact ha0),
              (he0'_zero (e.symm b)).mpr (by rw [heb]; exact hb0), hp⟩))
        have hcz := congrFun (congrFun (conjOrth_sigmaZeroOrth d (σ' / σ) hc.ne' Q0 W)
          (e.symm a)) (e.symm b)
        rw [Matrix.submatrix_apply, hea, heb] at hcz
        exact hcz.symm.trans h'
      · have hcz := congrFun (congrFun (conjOrth_sigmaZeroOrth d (σ' / σ) hc.ne' Q0 W) a) b
        rw [hcz, Matrix.submatrix_apply]
        exact h (e a) (e b) (by
          rcases hab with ha | hb | ⟨ha0, hb0, hp⟩
          · exact Or.inl ((he0'_pos a).mp ha)
          · exact Or.inr (Or.inl ((he0'_pos b).mp hb))
          · exact Or.inr (Or.inr ⟨(he0'_zero a).mp ha0, (he0'_zero b).mp hb0, hp⟩))
    · let f : {a : {i // d' i = 0} // e0' a = 0 ∧ ¬ isP a.1} ≃
          {a : {i // d i = 0} // e0 a = 0 ∧ ¬ isP a.1} :=
        ⟨fun x ↦ ⟨e x.1, (he0'_zero x.1).mp x.2.1, x.2.2⟩,
          fun x ↦ ⟨e.symm x.1, (he0'_zero (e.symm x.1)).mpr (by
            rw [show e (e.symm x.1) = x.1 from Subtype.ext rfl]; exact x.2.1), x.2.2⟩,
          fun x ↦ Subtype.ext (Subtype.ext rfl),
          fun x ↦ Subtype.ext (Subtype.ext rfl)⟩
      refine sigma_update_cone_submatrix_iff f _ _ ?_
      ext x y
      simp only [Matrix.neg_apply, toMatrix_principalSubmatrix_apply, Matrix.submatrix_apply]
      exact congrArg Neg.neg
        (congrFun (congrFun (conjOrth_sigmaZeroOrth d (σ' / σ) hc.ne' Q0 W) x.1) y.1)
  exact ⟨Q0', e0', hQ0', hH00', he0'P, he0'D, hKPX, hKPS⟩

private lemma posPart_principalSubmatrix_sigma_update [DecidableEq n]
    {P : StandardSdp n m} {σ : ℝ} {Zbar Xsc Ssc Hbar : SymmFrobenius n}
    {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d)
    {Q0 : orthogonalGroup {i // d i = 0} ℝ} {e0 : {i // d i = 0} → ℝ}
    (hH00 : principalSubmatrix (fun i ↦ d i = 0) Hbar = conjOrth Q0 (diagSymm e0))
    (he0_P : ∀ a, isP a.1 → 0 ≤ e0 a) (he0_D : ∀ a, ¬ isP a.1 → e0 a ≤ 0)
    (c : ℝ) (hc : 0 < c) :
    let d' : n → ℝ := fun i ↦ if 0 ≤ d i then d i else c * d i
    let Hbar' := firstDirDeriv SymmFrobenius.posPart Zbar Hbar +
      c • firstDirDeriv SymmFrobenius.negPart Zbar Hbar
    let H0 := principalSubmatrix (fun i ↦ d i = 0) Hbar
    let H0' := principalSubmatrix (fun i ↦ d' i = 0) Hbar'
    let e := sigmaZeroEquiv d c hc.ne'
    (∀ a b : {i // d' i = 0}, H0'.posPart.toMatrix a b = H0.posPart.toMatrix (e a) (e b)) ∧
      (∀ a b : {i // d' i = 0},
        H0'.negPart.toMatrix a b = c * H0.negPart.toMatrix (e a) (e b)) ∧
      (∀ a b : {i // d' i = 0},
        (-H0').posPart.toMatrix a b = c * (-H0).posPart.toMatrix (e a) (e b)) ∧
      (∀ a b : {i // d' i = 0},
        (-H0').negPart.toMatrix a b = (-H0).negPart.toMatrix (e a) (e b)) := by
  classical
  intro d' Hbar' H0 H0' e
  let Q0' := sigmaZeroOrth d c hc.ne' Q0
  let e0' : {i // d' i = 0} → ℝ := fun a ↦
    if isP a.1 then e0 (e a) else c * e0 (e a)
  obtain ⟨hH0pos, hH0neg⟩ := posPart_principalSubmatrix_conjOrth_eq hAlign hH00 he0_P he0_D
  have hH00' : H0' = conjOrth Q0' (diagSymm e0') :=
    sigma_update_H00_diag hAlign hH00 he0_P he0_D c hc.ne'
  have he0'P : ∀ a, isP a.1 → 0 ≤ e0' a := fun a ha ↦ by
    dsimp only [e0']; simp [ha, he0_P (e a) ha]
  have he0'D : ∀ a, ¬ isP a.1 → e0' a ≤ 0 := fun a ha ↦ by
    dsimp only [e0']; simp [ha, mul_nonpos_of_nonneg_of_nonpos hc.le (he0_D (e a) ha)]
  have hpos' : H0'.posPart = conjOrth Q0' (diagSymm (fun a ↦ if isP a.1 then e0' a else 0)) := by
    rw [hH00', posPart_conjOrth, posPart_diagSymm]
    congr 1; ext a b; by_cases hab : a = b
    · subst hab; by_cases ha : isP a.1
      · simp [ha, max_eq_left (he0'P a ha)]
      · simp [ha, max_eq_right (he0'D a ha)]
    · simp [hab]
  have hneg' : H0'.negPart = conjOrth Q0' (diagSymm (fun a ↦ if isP a.1 then 0 else e0' a)) := by
    rw [hH00', negPart_conjOrth, negPart_diagSymm]
    congr 1; ext a b; by_cases hab : a = b
    · subst hab; by_cases ha : isP a.1
      · simp [ha, min_eq_right (he0'P a ha)]
      · simp [ha, min_eq_left (he0'D a ha)]
    · simp [hab]
  have hp : ∀ a b : {i // d' i = 0}, H0'.posPart.toMatrix a b =
      H0.posPart.toMatrix (e a) (e b) := by
    intro a b
    rw [hpos', hH0pos, conjOrth_diagSymm_apply, conjOrth_diagSymm_apply]
    have hs : (∑ u : {i // d' i = 0},
        Q0'.1 a u * (if isP u.1 then e0' u else 0) * Q0'.1 b u) =
        ∑ u : {i // d' i = 0},
          Q0.1 (e a) (e u) * (if isP u.1 then e0 (e u) else 0) * Q0.1 (e b) (e u) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp only [Q0', sigmaZeroOrth, e0', Matrix.submatrix_apply]
      by_cases hu : isP u.1 <;> simp [hu]; rfl
    exact hs.trans (e.sum_comp (fun u : {i // d i = 0} ↦
      Q0.1 (e a) u * (if isP u.1 then e0 u else 0) * Q0.1 (e b) u))
  have hn : ∀ a b : {i // d' i = 0},
      H0'.negPart.toMatrix a b = c * H0.negPart.toMatrix (e a) (e b) := by
    intro a b
    rw [hneg', hH0neg, conjOrth_diagSymm_apply, conjOrth_diagSymm_apply, Finset.mul_sum]
    have hs : (∑ u : {i // d' i = 0},
        Q0'.1 a u * (if isP u.1 then 0 else e0' u) * Q0'.1 b u) =
        ∑ u : {i // d' i = 0},
          c * (Q0.1 (e a) (e u) * (if isP u.1 then 0 else e0 (e u)) * Q0.1 (e b) (e u)) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp only [Q0', sigmaZeroOrth, e0', Matrix.submatrix_apply]
      by_cases hu : isP u.1 <;> simp [hu]; ring
    exact hs.trans (e.sum_comp (fun u : {i // d i = 0} ↦
      c * (Q0.1 (e a) u * (if isP u.1 then 0 else e0 u) * Q0.1 (e b) u)))
  refine ⟨hp, hn, fun a b ↦ ?_, fun a b ↦ ?_⟩
  · rw [posPart_neg, map_neg, Matrix.neg_apply, posPart_neg, map_neg, Matrix.neg_apply, hn a b]
    ring
  · rw [negPart_neg, map_neg, Matrix.neg_apply, negPart_neg, map_neg, Matrix.neg_apply, hp a b]

private lemma sum_filter_sigma_pos_eq (d : n → ℝ) (c : ℝ) (hc : 0 < c) (g : n → ℝ) :
    ∑ k ∈ Finset.univ.filter (fun k : n ↦ 0 < if 0 ≤ d k then d k else c * d k), g k =
      ∑ k ∈ Finset.univ.filter (fun k : n ↦ 0 < d k), g k := by
  classical
  congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (sigma_update_d_sign_iff hc k).1

private lemma sum_filter_sigma_neg_eq (d : n → ℝ) (c : ℝ) (hc : 0 < c) (g : n → ℝ) :
    ∑ k ∈ Finset.univ.filter (fun k : n ↦ (if 0 ≤ d k then d k else c * d k) < 0), g k =
      ∑ k ∈ Finset.univ.filter (fun k : n ↦ d k < 0), g k := by
  classical
  congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (sigma_update_d_sign_iff hc k).2.2

private lemma proj_eq_of_inner_sub_zero_pos_neg
    (K : ProperCone ℝ (SymmFrobenius n)) (A B : SymmFrobenius n)
    (horth_all : ∀ W ∈ K, inner ℝ (A - B) W = 0) :
    K.proj B = K.proj A := by
  rw [eq_comm, ProperCone.eq_proj_iff]
  refine ⟨K.proj_mem A, ?_, ?_⟩
  · have hdiff := horth_all (K.proj A) (K.proj_mem A)
    have horth := K.inner_sub_proj_self A
    have heq : inner ℝ (B - K.proj A) (K.proj A) =
        inner ℝ (A - K.proj A) (K.proj A) - inner ℝ (A - B) (K.proj A) := by
      rw [← inner_sub_left]; congr 1; abel
    rw [heq, horth, hdiff, sub_zero]
  · rw [ProperCone.mem_polar_iff]; intro W hW
    have hdiff := horth_all W hW
    rw [real_inner_comm] at hdiff
    have hpol := ProperCone.mem_polar_iff.mp (K.sub_proj_mem_polar A) W hW
    have heq : inner ℝ W (B - K.proj A) =
        inner ℝ W (A - K.proj A) - inner ℝ W (A - B) := by
      rw [← inner_sub_right]; congr 1; abel
    rw [heq, hdiff, sub_zero]; exact hpol

private lemma inner_coneKPX_eq_zero_of_neg [DecidableEq n]
    {P : StandardSdp n m} {d : n → ℝ} {isP : n → Prop}
    {Q0 : orthogonalGroup {i // d i = 0} ℝ} {e0 : {i // d i = 0} → ℝ}
    {W M : SymmFrobenius n} (hW : W ∈ P.coneKPX isP d Q0 e0)
    (hM : ∀ i j : n, M.toMatrix i j = 0 ∨ d i < 0 ∨ d j < 0) :
    inner ℝ M W = 0 := by
  obtain ⟨_, hWneg, _, _⟩ := (P.mem_coneKPX_iff isP d Q0 e0 W).mp hW
  rw [SymmFrobenius.inner_eq_sum]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rcases hM i j with h0 | hi | hj
  · rw [h0, zero_mul]
  · rw [hWneg i j (Or.inl hi), mul_zero]
  · rw [hWneg i j (Or.inr hj), mul_zero]

private lemma inner_coneKPS_eq_zero_of_pos [DecidableEq n]
    {P : StandardSdp n m} {d : n → ℝ} {isP : n → Prop}
    {Q0 : orthogonalGroup {i // d i = 0} ℝ} {e0 : {i // d i = 0} → ℝ}
    {W M : SymmFrobenius n} (hW : W ∈ P.coneKPS isP d Q0 e0)
    (hM : ∀ i j : n, M.toMatrix i j = 0 ∨ 0 < d i ∨ 0 < d j) :
    inner ℝ M W = 0 := by
  obtain ⟨_, hWpos, _, _⟩ := (P.mem_coneKPS_iff isP d Q0 e0 W).mp hW
  rw [SymmFrobenius.inner_eq_sum]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rcases hM i j with h0 | hi | hj
  · rw [h0, zero_mul]
  · rw [hWpos i j (Or.inl hi), mul_zero]
  · rw [hWpos i j (Or.inr hj), mul_zero]

/-- **Proposition 12 (`prop:mdvZ-sigma:update`)**, aligned form:
under aligned coordinates, for `0 < σ'`, `Hbar ∈ P.coneC Zbar`,
`Zbar' := Zbar.posPart + (σ' / σ) • Zbar.negPart`, and
`Hbar' := firstDirDeriv posPart Zbar Hbar + (σ' / σ) • firstDirDeriv negPart Zbar Hbar`,
we have:
- `P.mdvX Zbar' Hbar' = (σ' / σ) • P.mdvX Zbar Hbar`
- `P.mdvS σ' Zbar' Hbar' = (σ / σ') • P.mdvS σ Zbar Hbar`
- `P.mdvZ Zbar' Hbar' = (σ' / σ) • P.mdvX Zbar Hbar - σ • P.mdvS σ Zbar Hbar`. -/
theorem StandardSdp.IsAlignedDiag.mdv_sigma_update [DecidableEq n]
    {P : StandardSdp n m} {σ σ' : ℝ} (hσ' : 0 < σ')
    {Zbar Xsc Ssc Hbar : SymmFrobenius n} {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d) (hHbar : Hbar ∈ P.coneC Zbar) :
    let Zbar' := Zbar.posPart + (σ' / σ) • Zbar.negPart
    let Hbar' := firstDirDeriv SymmFrobenius.posPart Zbar Hbar +
      (σ' / σ) • firstDirDeriv SymmFrobenius.negPart Zbar Hbar
    P.mdvX Zbar' Hbar' = (σ' / σ) • P.mdvX Zbar Hbar ∧
      P.mdvS σ' Zbar' Hbar' = (σ / σ') • P.mdvS σ Zbar Hbar ∧
      P.mdvZ Zbar' Hbar' = (σ' / σ) • P.mdvX Zbar Hbar - σ • P.mdvS σ Zbar Hbar := by
  classical
  intro Zbar' Hbar'
  have hσ := hAlign.sigma_pos
  have hc : 0 < σ' / σ := div_pos hσ' hσ
  obtain ⟨Q0, e0, hQ0_blk, hH00, he0_P, he0_D⟩ := exists_blockDiag_orth_diag_H00 hAlign hHbar
  obtain ⟨Q0', e0', hQ0', hH00', he0'P, he0'D, hKPX, hKPS⟩ :=
    hAlign.coneKPX_coneKPS_sigma_update hσ' hQ0_blk hH00 he0_P he0_D
  have hAlign' := hAlign.sigma_update hσ'
  let d' : n → ℝ := fun i ↦ if 0 ≤ d i then d i else (σ' / σ) * d i
  have hHbar' : Hbar' ∈ P.coneC Zbar' :=
    P.sigma_update_mem_coneC hAlign.hasStrictComplementarity hσ hσ' hAlign.Zbar_mem hHbar
  have h14 := (P.mem_coneC_aligned_decomp hAlign hHbar).2.2.1
  have h14' := (P.mem_coneC_aligned_decomp hAlign' hHbar').2.2.1
  have hHbar'_entry : ∀ i j : n,
      Hbar'.toMatrix i j = (if (0 < d i ∧ 0 ≤ d j) ∨ (0 ≤ d i ∧ 0 < d j) ∨
        (d i = 0 ∧ d j = 0 ∧ isP i ∧ isP j) then 1 else σ' / σ) * Hbar.toMatrix i j :=
    sigma_update_Hbar_entry hAlign hHbar (σ' / σ)
  obtain ⟨hH0'pos, hH0'neg, hH0'negPos, _⟩ :=
    posPart_principalSubmatrix_sigma_update hAlign hH00 he0_P he0_D (σ' / σ) hc
  let e := sigmaZeroEquiv d (σ' / σ) hc.ne'
  have hZbar' : Zbar' = diagSymm d' := hAlign'.Zbar_eq
  have hcalEP_diff : ∀ i j : n,
      (calEP Zbar' Hbar' - (σ' / σ) • calEP Zbar Hbar).toMatrix i j = 0 ∨ d i < 0 ∨ d j < 0 := by
    intro i j
    rw [map_sub, map_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hZbar', hAlign.Zbar_eq]
    rcases lt_trichotomy (d i) 0 with hi | hi | hi <;>
      rcases lt_trichotomy (d j) 0 with hj | hj | hj
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hj)
    · left
      rw [toMatrix_calEP_diag_zero_zero d' Hbar' ((sigma_update_d_sign_iff hc i).2.1.mpr hi)
          ((sigma_update_d_sign_iff hc j).2.1.mpr hj),
        toMatrix_calEP_diag_zero_zero d Hbar hi hj]
      dsimp only [d']
      rw [sum_filter_sigma_neg_eq d (σ' / σ) hc]
      simp_rw [Finset.mul_sum]
      rw [sub_eq_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hdk : d k < 0 := (Finset.mem_filter.mp hk).2
      have hdk' : (if 0 ≤ d k then d k else (σ' / σ) * d k) = (σ' / σ) * d k := by
        simp [not_le.mpr hdk]
      have hHik : Hbar'.toMatrix i k = (σ' / σ) * Hbar.toMatrix i k := by
        have hcond : ¬ ((0 < d i ∧ 0 ≤ d k) ∨ (0 ≤ d i ∧ 0 < d k) ∨
            (d i = 0 ∧ d k = 0 ∧ isP i ∧ isP k)) := by
          simp [not_lt.mpr hdk.le, not_le.mpr hdk, hdk.ne]
        rw [hHbar'_entry]; split_ifs; rfl
      have hHkj : Hbar'.toMatrix k j = (σ' / σ) * Hbar.toMatrix k j := by
        have hcond : ¬ ((0 < d k ∧ 0 ≤ d j) ∨ (0 ≤ d k ∧ 0 < d j) ∨
            (d k = 0 ∧ d j = 0 ∧ isP k ∧ isP j)) := by
          simp [not_lt.mpr hdk.le, not_le.mpr hdk, hdk.ne]
        rw [hHbar'_entry]; split_ifs; rfl
      rw [hdk', hHik, hHkj]; field_simp [hc.ne', hdk.ne]
    · left
      rw [toMatrix_calEP_diag_zero_pos d' h14' ((sigma_update_d_sign_iff hc i).2.1.mpr hi)
          ((sigma_update_d_sign_iff hc j).1.mpr hj),
        toMatrix_calEP_diag_zero_pos d h14 hi hj]
      have hd'j : d' j = d j := by simp [d', hj.le]
      rw [hd'j]
      rw [← Equiv.sum_comp e.symm (fun k : {m // d' m = 0} ↦
        (principalSubmatrix (fun m ↦ d' m = 0) Hbar').negPart.toMatrix
          ⟨i, (sigma_update_d_sign_iff hc i).2.1.mpr hi⟩ k * Hbar'.toMatrix k.1 j)]
      rw [mul_left_comm (σ' / σ) (2 / -d j), ← mul_sub, mul_eq_zero]
      right
      rw [Finset.mul_sum, sub_eq_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk0 : d (e.symm k).1 = 0 := (sigma_update_d_sign_iff hc _).2.1.mp (e.symm k).2
      have hk_eq : (e.symm k).1 = k.1 := rfl
      have hH : Hbar'.toMatrix (e.symm k).1 j = Hbar.toMatrix k.1 j := by
        rw [hHbar'_entry, hk_eq]; split_ifs with h
        · exact one_mul _
        · exact absurd (Or.inr (Or.inl ⟨(hk_eq ▸ hk0).ge, hj⟩)) h
      have hn := hH0'neg ⟨i, (sigma_update_d_sign_iff hc i).2.1.mpr hi⟩ (e.symm k)
      have he1 : e ⟨i, (sigma_update_d_sign_iff hc i).2.1.mpr hi⟩ = ⟨i, hi⟩ := Subtype.ext rfl
      have he2 : e (e.symm k) = k := e.apply_symm_apply k
      rw [he1, he2] at hn; rw [hH, hn]; ring
    · exact Or.inr (Or.inr hj)
    · left
      rw [toMatrix_calEP_diag_pos_zero d' h14' ((sigma_update_d_sign_iff hc i).1.mpr hi)
          ((sigma_update_d_sign_iff hc j).2.1.mpr hj),
        toMatrix_calEP_diag_pos_zero d h14 hi hj]
      have hd'i : d' i = d i := by simp [d', hi.le]
      rw [hd'i]
      rw [← Equiv.sum_comp e.symm (fun k : {m // d' m = 0} ↦
        Hbar'.toMatrix i k.1 *
          (principalSubmatrix (fun m ↦ d' m = 0) Hbar').negPart.toMatrix k
            ⟨j, (sigma_update_d_sign_iff hc j).2.1.mpr hj⟩)]
      rw [mul_left_comm (σ' / σ) (2 / -d i), ← mul_sub, mul_eq_zero]
      right
      rw [Finset.mul_sum, sub_eq_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk0 : d (e.symm k).1 = 0 := (sigma_update_d_sign_iff hc _).2.1.mp (e.symm k).2
      have hk_eq : (e.symm k).1 = k.1 := rfl
      have hH : Hbar'.toMatrix i (e.symm k).1 = Hbar.toMatrix i k.1 := by
        rw [hHbar'_entry, hk_eq]; split_ifs with h
        · exact one_mul _
        · exact absurd (Or.inl ⟨hi, (hk_eq ▸ hk0).ge⟩) h
      have hn := hH0'neg (e.symm k) ⟨j, (sigma_update_d_sign_iff hc j).2.1.mpr hj⟩
      have he1 : e (e.symm k) = k := e.apply_symm_apply k
      have he2 : e ⟨j, (sigma_update_d_sign_iff hc j).2.1.mpr hj⟩ = ⟨j, hj⟩ := Subtype.ext rfl
      rw [he1, he2] at hn; rw [hH, hn]; ring
    · left
      rw [toMatrix_calEP_diag_pos_pos d' h14' ((sigma_update_d_sign_iff hc i).1.mpr hi)
          ((sigma_update_d_sign_iff hc j).1.mpr hj),
        toMatrix_calEP_diag_pos_pos d h14 hi hj]
      ring
  have hcalE_diff : ∀ i j : n,
      (calE Zbar' Hbar' - calE Zbar Hbar).toMatrix i j = 0 ∨ 0 < d i ∨ 0 < d j := by
    intro i j
    rw [map_sub, Matrix.sub_apply, hZbar', hAlign.Zbar_eq]
    rcases lt_trichotomy (d i) 0 with hi | hi | hi <;>
      rcases lt_trichotomy (d j) 0 with hj | hj | hj
    · left
      rw [toMatrix_calE_diag_neg_neg d' h14' ((sigma_update_d_sign_iff hc i).2.2.mpr hi)
          ((sigma_update_d_sign_iff hc j).2.2.mpr hj),
        toMatrix_calE_diag_neg_neg d h14 hi hj, sub_self]
    · left
      rw [toMatrix_calE_diag_neg_zero d' h14' ((sigma_update_d_sign_iff hc i).2.2.mpr hi)
          ((sigma_update_d_sign_iff hc j).2.1.mpr hj),
        toMatrix_calE_diag_neg_zero d h14 hi hj]
      have hd'i : d' i = (σ' / σ) * d i := by simp [d', not_le.mpr hi]
      rw [hd'i, sub_eq_zero]
      rw [← Equiv.sum_comp e.symm (fun k : {m // d' m = 0} ↦
        Hbar'.toMatrix i k.1 *
          (principalSubmatrix (fun m ↦ d' m = 0) Hbar').posPart.toMatrix k
            ⟨j, (sigma_update_d_sign_iff hc j).2.1.mpr hj⟩)]
      have hsum : ∑ k : {k // d k = 0},
          Hbar'.toMatrix i (e.symm k).1 *
            (principalSubmatrix (fun m ↦ d' m = 0) Hbar').posPart.toMatrix (e.symm k)
              ⟨j, (sigma_update_d_sign_iff hc j).2.1.mpr hj⟩ =
          (σ' / σ) * ∑ k : {k // d k = 0},
            Hbar.toMatrix i k.1 *
              (principalSubmatrix (fun m ↦ d m = 0) Hbar).posPart.toMatrix k ⟨j, hj⟩ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk_eq : (e.symm k).1 = k.1 := rfl
        have hH : Hbar'.toMatrix i (e.symm k).1 = (σ' / σ) * Hbar.toMatrix i k.1 := by
          rw [hHbar'_entry, hk_eq]; split_ifs with h
          · exfalso; simp [not_lt.mpr hi.le, not_le.mpr hi, hi.ne] at h
          · rfl
        have hp := hH0'pos (e.symm k) ⟨j, (sigma_update_d_sign_iff hc j).2.1.mpr hj⟩
        have he1 : e (e.symm k) = k := e.apply_symm_apply k
        have he2 : e ⟨j, (sigma_update_d_sign_iff hc j).2.1.mpr hj⟩ = ⟨j, hj⟩ := Subtype.ext rfl
        rw [he1, he2] at hp; rw [hH, hp]; ring
      rw [hsum]; field_simp [hc.ne', hi.ne]
    · exact Or.inr (Or.inr hj)
    · left
      rw [toMatrix_calE_diag_zero_neg d' h14' ((sigma_update_d_sign_iff hc i).2.1.mpr hi)
          ((sigma_update_d_sign_iff hc j).2.2.mpr hj),
        toMatrix_calE_diag_zero_neg d h14 hi hj]
      have hd'j : d' j = (σ' / σ) * d j := by simp [d', not_le.mpr hj]
      rw [hd'j, sub_eq_zero]
      rw [← Equiv.sum_comp e.symm (fun k : {m // d' m = 0} ↦
        (principalSubmatrix (fun m ↦ d' m = 0) Hbar').posPart.toMatrix
          ⟨i, (sigma_update_d_sign_iff hc i).2.1.mpr hi⟩ k * Hbar'.toMatrix k.1 j)]
      have hsum : ∑ k : {k // d k = 0},
          (principalSubmatrix (fun m ↦ d' m = 0) Hbar').posPart.toMatrix
              ⟨i, (sigma_update_d_sign_iff hc i).2.1.mpr hi⟩ (e.symm k) *
              Hbar'.toMatrix (e.symm k).1 j =
          (σ' / σ) * ∑ k : {k // d k = 0},
            (principalSubmatrix (fun m ↦ d m = 0) Hbar).posPart.toMatrix ⟨i, hi⟩ k *
              Hbar.toMatrix k.1 j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk_eq : (e.symm k).1 = k.1 := rfl
        have hH : Hbar'.toMatrix (e.symm k).1 j = (σ' / σ) * Hbar.toMatrix k.1 j := by
          rw [hHbar'_entry, hk_eq]; split_ifs with h
          · exfalso; simp [not_lt.mpr hj.le, not_le.mpr hj, hj.ne] at h
          · rfl
        have hp := hH0'pos ⟨i, (sigma_update_d_sign_iff hc i).2.1.mpr hi⟩ (e.symm k)
        have he1 : e ⟨i, (sigma_update_d_sign_iff hc i).2.1.mpr hi⟩ = ⟨i, hi⟩ := Subtype.ext rfl
        have he2 : e (e.symm k) = k := e.apply_symm_apply k
        rw [he1, he2] at hp; rw [hH, hp]; ring
      rw [hsum]; field_simp [hc.ne', hj.ne]
    · left
      rw [toMatrix_calE_diag_zero_zero d' Hbar' ((sigma_update_d_sign_iff hc i).2.1.mpr hi)
          ((sigma_update_d_sign_iff hc j).2.1.mpr hj),
        toMatrix_calE_diag_zero_zero d Hbar hi hj]
      dsimp only [d']; rw [sum_filter_sigma_pos_eq d (σ' / σ) hc, sub_eq_zero]
      congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hdk : 0 < d k := (Finset.mem_filter.mp hk).2
      have hdk' : (if 0 ≤ d k then d k else (σ' / σ) * d k) = d k := by simp [hdk.le]
      have hHik : Hbar'.toMatrix i k = Hbar.toMatrix i k := by
        rw [hHbar'_entry]; simp [hi, hdk]
      have hHkj : Hbar'.toMatrix k j = Hbar.toMatrix k j := by
        rw [hHbar'_entry]; simp [hdk, hj]
      rw [hdk', hHik, hHkj]
    · exact Or.inr (Or.inr hj)
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inl hi)
  have hmdvX : P.mdvX Zbar' Hbar' = (σ' / σ) • P.mdvX Zbar Hbar := by
    rw [P.mdvX_eq_proj_coneKPX hAlign' hQ0' hH00' he0'P he0'D,
      P.mdvX_eq_proj_coneKPX hAlign hQ0_blk hH00 he0_P he0_D,
      ← ProperCone.proj_smul_of_nonneg hc.le, hKPX]
    exact (proj_eq_of_inner_sub_zero_pos_neg (P.coneKPX isP d Q0 e0)
      (-calEP Zbar' Hbar') ((σ' / σ) • (-calEP Zbar Hbar)) fun W hW ↦
      inner_coneKPX_eq_zero_of_neg hW fun i j ↦ by
        rw [show (-calEP Zbar' Hbar' - (σ' / σ) • (-calEP Zbar Hbar)).toMatrix i j =
          -(calEP Zbar' Hbar' - (σ' / σ) • calEP Zbar Hbar).toMatrix i j by
          simp only [map_sub, map_neg, map_smul, Matrix.sub_apply, Matrix.neg_apply,
            Matrix.smul_apply, smul_eq_mul]; ring]
        rcases hcalEP_diff i j with h0 | hi | hj
        · left; rw [h0, neg_zero]
        · right; left; exact hi
        · right; right; exact hj).symm
  have hmdvS : P.mdvS σ' Zbar' Hbar' = (σ / σ') • P.mdvS σ Zbar Hbar := by
    rw [P.mdvS_eq_smul_proj_coneKPS hAlign' hQ0' hH00' he0'P he0'D,
      P.mdvS_eq_smul_proj_coneKPS hAlign hQ0_blk hH00 he0_P he0_D, hKPS]
    have hproj := proj_eq_of_inner_sub_zero_pos_neg (P.coneKPS isP d Q0 e0)
      (-calE Zbar' Hbar') (-calE Zbar Hbar) fun W hW ↦
      inner_coneKPS_eq_zero_of_pos hW fun i j ↦ by
        rw [show (-calE Zbar' Hbar' - (-calE Zbar Hbar)).toMatrix i j =
          -(calE Zbar' Hbar' - calE Zbar Hbar).toMatrix i j by
          simp only [map_sub, map_neg, Matrix.sub_apply, Matrix.neg_apply]; ring]
        rcases hcalE_diff i j with h0 | hi | hj
        · left; rw [h0, neg_zero]
        · right; left; exact hi
        · right; right; exact hj
    have hproj' : (P.coneKPS isP d Q0 e0).proj (-calE Zbar' Hbar') =
        (P.coneKPS isP d Q0 e0).proj (-calE Zbar Hbar) := hproj.symm
    have hcoeff : (-σ'⁻¹ : ℝ) = (σ / σ') * (-σ⁻¹) := by field_simp [hσ.ne', hσ'.ne']
    rw [hproj', hcoeff, mul_smul]
  have hmdvZ : P.mdvZ Zbar' Hbar' = (σ' / σ) • P.mdvX Zbar Hbar - σ • P.mdvS σ Zbar Hbar := by
    rw [P.mdvZ_eq_mdvX_sub_smul_mdvS hσ'.ne', hmdvX, hmdvS, smul_smul,
      show σ' * (σ / σ') = σ by field_simp [hσ'.ne']]
  exact ⟨hmdvX, hmdvS, hmdvZ⟩

private theorem StandardSdp.mdvX_conjOrth [DecidableEq n] (P : StandardSdp n m)
    (Q : orthogonalGroup n ℝ) (Zbar Hbar : SymmFrobenius n) :
    (P.conjOrth Q).mdvX (arxiv_2602_20103.conjOrth Q⁻¹ Zbar)
      (arxiv_2602_20103.conjOrth Q⁻¹ Hbar) =
      arxiv_2602_20103.conjOrth Q⁻¹ (P.mdvX Zbar Hbar) := by
  rw [mdvX_def, mdvX_def, P.mdvZ_conjOrth Q Zbar Hbar, thetaPos_conjOrth]

private theorem StandardSdp.mdvS_conjOrth [DecidableEq n] (P : StandardSdp n m)
    (Q : orthogonalGroup n ℝ) (σ : ℝ) (Zbar Hbar : SymmFrobenius n) :
    (P.conjOrth Q).mdvS σ (arxiv_2602_20103.conjOrth Q⁻¹ Zbar)
      (arxiv_2602_20103.conjOrth Q⁻¹ Hbar) =
      arxiv_2602_20103.conjOrth Q⁻¹ (P.mdvS σ Zbar Hbar) := by
  rw [mdvS_def, mdvS_def, P.mdvZ_conjOrth Q Zbar Hbar, thetaNeg_conjOrth, conjOrth_smul]

/-- **Proposition 12 (`prop:mdvZ-sigma:update`)**, coordinate-free form:
under strict complementarity (`P.HasStrictComplementarity`), for `0 < σ`, `0 < σ'`,
`Zbar ∈ P.diffOptSet σ`, and `Hbar ∈ P.coneC Zbar`, setting
`Zbar' := Zbar.posPart + (σ' / σ) • Zbar.negPart` and
`Hbar' := firstDirDeriv posPart Zbar Hbar + (σ' / σ) • firstDirDeriv negPart Zbar Hbar`,
we have:
- `P.mdvX Zbar' Hbar' = (σ' / σ) • P.mdvX Zbar Hbar`
- `P.mdvS σ' Zbar' Hbar' = (σ / σ') • P.mdvS σ Zbar Hbar`
- `P.mdvZ Zbar' Hbar' = (σ' / σ) • P.mdvX Zbar Hbar - σ • P.mdvS σ Zbar Hbar`. -/
theorem StandardSdp.mdv_sigma_update (P : StandardSdp n m)
    (hSC : P.HasStrictComplementarity) {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ')
    {Zbar : SymmFrobenius n} (hZbar : Zbar ∈ P.diffOptSet σ)
    {Hbar : SymmFrobenius n} (hHbar : Hbar ∈ P.coneC Zbar) :
    let Zbar' := Zbar.posPart + (σ' / σ) • Zbar.negPart
    let Hbar' := firstDirDeriv SymmFrobenius.posPart Zbar Hbar +
      (σ' / σ) • firstDirDeriv SymmFrobenius.negPart Zbar Hbar
    P.mdvX Zbar' Hbar' = (σ' / σ) • P.mdvX Zbar Hbar ∧
      P.mdvS σ' Zbar' Hbar' = (σ / σ') • P.mdvS σ Zbar Hbar ∧
      P.mdvZ Zbar' Hbar' = (σ' / σ) • P.mdvX Zbar Hbar - σ • P.mdvS σ Zbar Hbar := by
  classical
  obtain ⟨Q, Xsc', Ssc', isP, d, hAlign, hHq⟩ :=
    exists_aligned_sigma_context P hSC hσ hZbar hHbar
  obtain ⟨hmX, hmS, hmZ⟩ := hAlign.mdv_sigma_update hσ' hHq
  have hZq' : (arxiv_2602_20103.conjOrth Q⁻¹ Zbar).posPart +
      (σ' / σ) • (arxiv_2602_20103.conjOrth Q⁻¹ Zbar).negPart =
      arxiv_2602_20103.conjOrth Q⁻¹ (Zbar.posPart + (σ' / σ) • Zbar.negPart) := by
    rw [← sigma_update_conjOrth]
  have hHq' := sigma_update_dir_conjOrth Q (σ' / σ) Zbar Hbar
  have hX : P.mdvX (Zbar.posPart + (σ' / σ) • Zbar.negPart)
      (firstDirDeriv SymmFrobenius.posPart Zbar Hbar +
        (σ' / σ) • firstDirDeriv SymmFrobenius.negPart Zbar Hbar) =
      (σ' / σ) • P.mdvX Zbar Hbar := by
    apply (conjOrthLinearIsometryEquiv Q⁻¹).injective
    simp only [conjOrthLinearIsometryEquiv_apply]
    rw [← P.mdvX_conjOrth Q, ← hZq', ← hHq', hmX, P.mdvX_conjOrth Q, ← conjOrth_smul]
  have hS : P.mdvS σ' (Zbar.posPart + (σ' / σ) • Zbar.negPart)
      (firstDirDeriv SymmFrobenius.posPart Zbar Hbar +
        (σ' / σ) • firstDirDeriv SymmFrobenius.negPart Zbar Hbar) =
      (σ / σ') • P.mdvS σ Zbar Hbar := by
    apply (conjOrthLinearIsometryEquiv Q⁻¹).injective
    simp only [conjOrthLinearIsometryEquiv_apply]
    rw [← P.mdvS_conjOrth Q, ← hZq', ← hHq', hmS, P.mdvS_conjOrth Q, ← conjOrth_smul]
  have hZ : P.mdvZ (Zbar.posPart + (σ' / σ) • Zbar.negPart)
      (firstDirDeriv SymmFrobenius.posPart Zbar Hbar +
        (σ' / σ) • firstDirDeriv SymmFrobenius.negPart Zbar Hbar) =
      (σ' / σ) • P.mdvX Zbar Hbar - σ • P.mdvS σ Zbar Hbar := by
    rw [P.mdvZ_eq_mdvX_sub_smul_mdvS hσ'.ne', hX, hS, smul_smul,
      show σ' * (σ / σ') = σ by field_simp [hσ'.ne']]
  exact ⟨hX, hS, hZ⟩

/-- Second-order limiting primal infeasibility surrogate
$\sigma \lVert \mathcal{A} \phi_{\mathsf{D}}(\bar{Z}; \bar{H}) \rVert / (1 + \lVert b \rVert)$. -/
noncomputable def StandardSdp.limitPrimalInfeas (P : StandardSdp n m) (σ : ℝ)
    (Zbar Hbar : SymmFrobenius n) : ℝ :=
  σ * ‖P.A (P.mdvS σ Zbar Hbar)‖ / (1 + ‖P.b‖)

lemma StandardSdp.limitPrimalInfeas_def (P : StandardSdp n m) (σ : ℝ)
    (Zbar Hbar : SymmFrobenius n) :
    P.limitPrimalInfeas σ Zbar Hbar = σ * ‖P.A (P.mdvS σ Zbar Hbar)‖ / (1 + ‖P.b‖) := by rfl

/-- Second-order limiting dual infeasibility surrogate
$(\sigma^{-1} \lVert \phi_{\mathsf{P}}(\bar{Z}; \bar{H}) \rVert) / (1 + \lVert C \rVert)$. -/
noncomputable def StandardSdp.limitDualInfeas (P : StandardSdp n m) (σ : ℝ)
    (Zbar Hbar : SymmFrobenius n) : ℝ :=
  (σ⁻¹ * ‖P.mdvX Zbar Hbar‖) / (1 + ‖P.C‖)

lemma StandardSdp.limitDualInfeas_def (P : StandardSdp n m) (σ : ℝ)
    (Zbar Hbar : SymmFrobenius n) :
    P.limitDualInfeas σ Zbar Hbar = (σ⁻¹ * ‖P.mdvX Zbar Hbar‖) / (1 + ‖P.C‖) := by rfl

/-- Three-step ADMM primal infeasibility convergence: if `S (k + 1) - S k → mdvS`, then
`P.primalInfeas (P.admmThreeStep hsurj σ (X k) (S k)).1` converges to
`P.limitPrimalInfeas σ Zbar Hbar`. -/
theorem StandardSdp.tendsto_primalInfeas_admmThreeStep (P : StandardSdp n m)
    (hsurj : Function.Surjective P.A) {σ : ℝ} (hσ : 0 < σ)
    (Zbar Hbar : SymmFrobenius n) (X S : ℕ → SymmFrobenius n)
    (hS : Tendsto (fun k ↦ (P.admmThreeStep hsurj σ (X k) (S k)).2.2 - S k)
      atTop (𝓝 (P.mdvS σ Zbar Hbar))) :
    Tendsto (fun k ↦ P.primalInfeas (P.admmThreeStep hsurj σ (X k) (S k)).1)
      atTop (𝓝 (P.limitPrimalInfeas σ Zbar Hbar)) := by
  simp_rw [P.primalInfeas_admmThreeStep hsurj hσ, P.limitPrimalInfeas_def]
  rw [← mul_div_assoc']
  have hA : Tendsto (fun k ↦ P.A ((P.admmThreeStep hsurj σ (X k) (S k)).2.2 - S k))
      atTop (𝓝 (P.A (P.mdvS σ Zbar Hbar))) :=
    (P.A.continuous_of_finiteDimensional.tendsto _).comp hS
  exact (hA.norm.div_const (1 + ‖P.b‖)).const_mul σ

/-- Three-step ADMM dual infeasibility convergence: if `X (k + 1) - X k → mdvX`, then
`P.dualInfeas (P.admmThreeStep hsurj σ (X k) (S k)).2.1 (P.admmThreeStep hsurj σ (X k) (S k)).2.2`
converges to `P.limitDualInfeas σ Zbar Hbar`. -/
theorem StandardSdp.tendsto_dualInfeas_admmThreeStep (P : StandardSdp n m)
    (hsurj : Function.Surjective P.A) {σ : ℝ} (hσ : 0 < σ)
    (Zbar Hbar : SymmFrobenius n) (X S : ℕ → SymmFrobenius n)
    (hX : Tendsto (fun k ↦ (P.admmThreeStep hsurj σ (X k) (S k)).1 - X k)
      atTop (𝓝 (P.mdvX Zbar Hbar))) :
    Tendsto (fun k ↦ P.dualInfeas (P.admmThreeStep hsurj σ (X k) (S k)).2.1
      (P.admmThreeStep hsurj σ (X k) (S k)).2.2)
      atTop (𝓝 (P.limitDualInfeas σ Zbar Hbar)) := by
  simp_rw [P.dualInfeas_admmThreeStep hsurj hσ, P.limitDualInfeas_def]
  rw [← mul_div_assoc']
  exact (hX.norm.div_const (1 + ‖P.C‖)).const_mul σ⁻¹

/-- **Corollary 3 (`cor:mdvZ-sigma:pdinf-irrelevant-sigma`)**:
under strict complementarity (`P.HasStrictComplementarity`), for `0 < σ`, `0 < σ'`,
`Zbar ∈ P.diffOptSet σ`, and `Hbar ∈ P.coneC Zbar`, setting
`Zbar' := Zbar.posPart + (σ' / σ) • Zbar.negPart` and
`Hbar' := firstDirDeriv posPart Zbar Hbar + (σ' / σ) • firstDirDeriv negPart Zbar Hbar`,
both the second-order limiting primal infeasibility and the second-order limiting dual
infeasibility are invariant under $\sigma \mapsto \sigma'$:
- `σ' * P.mdvS σ' Zbar' Hbar' = σ * P.mdvS σ Zbar Hbar`
- `σ'⁻¹ * ‖P.mdvX Zbar' Hbar'‖ = σ⁻¹ * ‖P.mdvX Zbar Hbar‖`
- `P.limitPrimalInfeas σ' Zbar' Hbar' = P.limitPrimalInfeas σ Zbar Hbar`
- `P.limitDualInfeas σ' Zbar' Hbar' = P.limitDualInfeas σ Zbar Hbar`. -/
theorem StandardSdp.limitInfeas_sigma_update (P : StandardSdp n m)
    (hSC : P.HasStrictComplementarity) {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ')
    {Zbar : SymmFrobenius n} (hZbar : Zbar ∈ P.diffOptSet σ)
    {Hbar : SymmFrobenius n} (hHbar : Hbar ∈ P.coneC Zbar) :
    let Zbar' := Zbar.posPart + (σ' / σ) • Zbar.negPart
    let Hbar' := firstDirDeriv SymmFrobenius.posPart Zbar Hbar +
      (σ' / σ) • firstDirDeriv SymmFrobenius.negPart Zbar Hbar
    σ' • P.mdvS σ' Zbar' Hbar' = σ • P.mdvS σ Zbar Hbar ∧
      σ'⁻¹ • P.mdvX Zbar' Hbar' = σ⁻¹ • P.mdvX Zbar Hbar ∧
      P.limitPrimalInfeas σ' Zbar' Hbar' = P.limitPrimalInfeas σ Zbar Hbar ∧
      P.limitDualInfeas σ' Zbar' Hbar' = P.limitDualInfeas σ Zbar Hbar := by
  intro Zbar' Hbar'
  obtain ⟨hmX, hmS, _⟩ := P.mdv_sigma_update hSC hσ hσ' hZbar hHbar
  have hS : σ' • P.mdvS σ' Zbar' Hbar' = σ • P.mdvS σ Zbar Hbar := by
    rw [hmS, smul_smul, show σ' * (σ / σ') = σ by field_simp [hσ'.ne']]
  have hX : σ'⁻¹ • P.mdvX Zbar' Hbar' = σ⁻¹ • P.mdvX Zbar Hbar := by
    rw [hmX, smul_smul, show σ'⁻¹ * (σ' / σ) = σ⁻¹ by field_simp [hσ.ne', hσ'.ne']]
  have hp : P.limitPrimalInfeas σ' Zbar' Hbar' = P.limitPrimalInfeas σ Zbar Hbar := by
    rw [P.limitPrimalInfeas_def, P.limitPrimalInfeas_def]
    have hn : σ' * ‖P.A (P.mdvS σ' Zbar' Hbar')‖ = σ * ‖P.A (P.mdvS σ Zbar Hbar)‖ := by
      have h1 : ‖P.A (σ' • P.mdvS σ' Zbar' Hbar')‖ = ‖P.A (σ • P.mdvS σ Zbar Hbar)‖ :=
        congrArg (fun M ↦ ‖P.A M‖) hS
      rwa [map_smul, map_smul, norm_smul, norm_smul, Real.norm_of_nonneg hσ'.le,
        Real.norm_of_nonneg hσ.le] at h1
    rw [hn]
  have hd : P.limitDualInfeas σ' Zbar' Hbar' = P.limitDualInfeas σ Zbar Hbar := by
    rw [P.limitDualInfeas_def, P.limitDualInfeas_def]
    have hn : σ'⁻¹ * ‖P.mdvX Zbar' Hbar'‖ = σ⁻¹ * ‖P.mdvX Zbar Hbar‖ := by
      have h1 : ‖σ'⁻¹ • P.mdvX Zbar' Hbar'‖ = ‖σ⁻¹ • P.mdvX Zbar Hbar‖ :=
        congrArg norm hX
      rwa [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ'.le),
        Real.norm_of_nonneg (inv_nonneg.mpr hσ.le)] at h1
    rw [hn]
  exact ⟨hS, hX, hp, hd⟩

end SecondOrderSigmaEffect

end Papers.arxiv_2602_20103
