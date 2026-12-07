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

public import Papers.arxiv_2602_20103.Decoupling
public import Papers.arxiv_2602_20103.TangentCone

import Mathlib.Analysis.Matrix.PosDef

/-!
# Kernel of the Second-Order Limit Map $\phi(\bar{Z}; \cdot)$

Formalizes Section 6 (`sections/mdvZ_kernel.tex`, lines 1–507) of Kang & Yang
(`arXiv:2602.20103v3`) under standard Lean axioms:

1. $\bar{H} \in \mathcal{C} \setminus \mathcal{T} \Longrightarrow \phi(\bar{Z}; \bar{H}) \ne 0$
   (**Lemma 6**, `lemma:mdvZ-kernel:direction-1`): aligned
   `StandardSdp.IsAlignedDiag.mem_coneT_of_mdvZ_eq_zero` and coordinate-free
   `StandardSdp.mem_coneT_of_mdvZ_eq_zero`.
2. $\bar{H} \in \mathcal{T} \Longrightarrow \phi(\bar{Z}; \bar{H}) = 0$
   (**Lemma 7**, `lemma:mdvZ-kernel:direction-2`): aligned
   `StandardSdp.IsAlignedDiag.mdvZ_eq_zero_of_mem_coneT` and coordinate-free
   `StandardSdp.mdvZ_eq_zero_of_mem_coneT`.
3. Kernel characterization $\ker(\phi(\bar{Z}; \cdot)) = \mathcal{T}_{\mathcal{Z}_\star}(\bar{Z})$
   (**Proposition 6**, `prop:mdvZ-kernel:kernel`): `StandardSdp.ker_mdvZ_eq_coneT`.

## Formalization Notes

In `sections/mdvZ_kernel.tex:489`, the dual drift term $\mathcal{E}^\perp$ in the proof of Lemma 7
prints $\bar{H}_{\beta_{0,\mathsf{P}} c}$ on the $(\beta_{0,\mathsf{D}}, \beta_{0,\mathsf{D}})$
block where $\bar{H}_{\beta_{0,\mathsf{D}} c}$ is meant (matching line 299). Our proof via the
polar cone decomposition (`StandardSdp.coneKP_eq_coneKPX_add_coneKPS`) avoids this explicit $W$
ansatz and establishes both directions directly.
-/

public section

namespace Papers.arxiv_2602_20103

open Matrix (SymmFrobenius orthogonalGroup)
open scoped Matrix

section KernelProofs
variable {n m : Type*} [Fintype n] [Fintype m]

private lemma inner_opeP_eq_of_mem_coneKPX_coneKPS [DecidableEq n]
    {P : StandardSdp n m} {Zbar Hbar U V : SymmFrobenius n} {isP : n → Prop} {d : n → ℝ}
    {Q0 : orthogonalGroup {i // d i = 0} ℝ} {e0 : {i // d i = 0} → ℝ}
    (hU : U ∈ P.coneKPX isP d Q0 e0) (hV : V ∈ P.coneKPS isP d Q0 e0) :
    inner ℝ (U + V) (P.opeP Zbar Hbar) =
      inner ℝ U (-calEP Zbar Hbar) + inner ℝ V (-calE Zbar Hbar) := by
  have hU_A : P.projA U = 0 := P.projA_eq_zero_of_mem_coneKPX hU
  have hV_P : P.projAPerp V = 0 := P.projAPerp_eq_zero_of_mem_coneKPS hV
  have hU_P : P.projAPerp U = U := by rw [P.projAPerp_apply, hU_A, sub_zero]
  have hV_A : P.projA V = V := by
    have h := P.projAPerp_apply V; rw [hV_P] at h; exact (sub_eq_zero.mp h.symm).symm
  rw [P.opeP_def, inner_add_left, inner_sub_right, inner_sub_right, inner_neg_right,
    inner_neg_right, inner_neg_right, inner_neg_right, ← P.inner_projA_left U, hU_A,
    inner_zero_left, ← P.inner_projAPerp_left U, hU_P, ← P.inner_projA_left V, hV_A,
    ← P.inner_projAPerp_left V, hV_P, inner_zero_left]
  ring

private lemma mdvZ_eq_zero_iff_polar_of_aligned [DecidableEq n]
    {P : StandardSdp n m} {σ : ℝ} {Zbar Xsc Ssc Hbar : SymmFrobenius n}
    {isP : n → Prop} {d : n → ℝ} (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d)
    {Q0 : orthogonalGroup {i // d i = 0} ℝ} {e0 : {i // d i = 0} → ℝ}
    (hQ0_blk : ∀ a b, isP a.1 ≠ isP b.1 → Q0.1 a b = 0)
    (hH00 : principalSubmatrix (fun i ↦ d i = 0) Hbar =
      arxiv_2602_20103.conjOrth Q0 (diagSymm e0))
    (he0_P : ∀ a, isP a.1 → 0 ≤ e0 a) (he0_D : ∀ a, ¬ isP a.1 → e0 a ≤ 0) :
    P.mdvZ Zbar Hbar = 0 ↔
      -calEP Zbar Hbar ∈ (P.coneKPX isP d Q0 e0).polar ∧
        -calE Zbar Hbar ∈ (P.coneKPS isP d Q0 e0).polar := by
  rw [P.mdvZ_def, ProperCone.proj_eq_zero_iff, ProperCone.mem_polar_iff,
    ProperCone.mem_polar_iff, ProperCone.mem_polar_iff]
  have hdec := P.coneKP_eq_coneKPX_add_coneKPS hAlign hQ0_blk hH00 he0_P he0_D
  refine ⟨fun hpol ↦ ⟨fun U hU ↦ ?_, fun V hV ↦ ?_⟩, fun ⟨hpolX, hpolS⟩ Y hY ↦ ?_⟩
  · have h := hpol U (by
      rw [← SetLike.mem_coe, hdec]; exact ⟨U, hU, 0, (P.coneKPS isP d Q0 e0).zero_mem, add_zero U⟩)
    have heq := inner_opeP_eq_of_mem_coneKPX_coneKPS (Zbar := Zbar) (Hbar := Hbar) hU
      (P.coneKPS isP d Q0 e0).zero_mem
    rw [add_zero, inner_zero_left, add_zero] at heq; linarith
  · have h := hpol V (by
      rw [← SetLike.mem_coe, hdec]; exact ⟨0, (P.coneKPX isP d Q0 e0).zero_mem, V, hV, zero_add V⟩)
    have heq := inner_opeP_eq_of_mem_coneKPX_coneKPS (Zbar := Zbar) (Hbar := Hbar)
      (P.coneKPX isP d Q0 e0).zero_mem hV
    rw [zero_add, inner_zero_left, zero_add] at heq; linarith
  · rw [← SetLike.mem_coe, hdec] at hY
    obtain ⟨U, hU, V, hV, rfl⟩ := hY
    rw [inner_opeP_eq_of_mem_coneKPX_coneKPS hU hV]
    exact add_nonpos (hpolX U hU) (hpolS V hV)

private lemma conjOrth_blockDiag_zero_of_zero_off {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Prop) (Q : orthogonalGroup α ℝ) (hQ : ∀ a b, p a ≠ p b → Q.1 a b = 0)
    (M : SymmFrobenius α) (hM : ∀ a b, (¬ p a ∨ ¬ p b) → M.toMatrix a b = 0)
    {a b : α} (hab : ¬ p a ∨ ¬ p b) : (conjOrth Q M).toMatrix a b = 0 := by
  classical
  rw [conjOrth_toMatrix, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases hc : p c
  · by_cases hd : p d
    · rcases hab with ha | hb
      · rw [hQ a c (by simp [ha, hc]), zero_mul, zero_mul]
      · rw [Matrix.transpose_apply, hQ b d (by simp [hb, hd]), mul_zero]
    · rw [hM c d (Or.inr hd), mul_zero, zero_mul]
  · rw [hM c d (Or.inl hc), mul_zero, zero_mul]

private lemma conjOrth_blockDiag_zero_of_zero_diag {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Prop) (Q : orthogonalGroup α ℝ) (hQ : ∀ a b, p a ≠ p b → Q.1 a b = 0)
    (M : SymmFrobenius α) (hM : ∀ a b, ¬ p a → ¬ p b → M.toMatrix a b = 0)
    {a b : α} (ha : ¬ p a) (hb : ¬ p b) : (conjOrth Q M).toMatrix a b = 0 := by
  classical
  rw [conjOrth_toMatrix, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases hc : p c
  · rw [hQ a c (by simp [ha, hc]), zero_mul, zero_mul]
  · by_cases hd : p d
    · rw [Matrix.transpose_apply, hQ b d (by simp [hb, hd]), mul_zero]
    · rw [hM c d hc hd, mul_zero, zero_mul]

private lemma mem_coneKPX_Xsc_sub_Xbar [DecidableEq n]
    {P : StandardSdp n m} {σ : ℝ} {Zbar Xsc Ssc : SymmFrobenius n}
    {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d)
    {Q0 : orthogonalGroup {i // d i = 0} ℝ} {e0 : {i // d i = 0} → ℝ}
    (hQ0_blk : ∀ a b, isP a.1 ≠ isP b.1 → Q0.1 a b = 0)
    (he0_P : ∀ a, isP a.1 → 0 ≤ e0 a) :
    Xsc - Zbar.posPart ∈ P.coneKPX isP d Q0 e0 := by
  have hsub0 : principalSubmatrix (fun i ↦ d i = 0) Zbar.posPart = 0 := by
    ext a b
    rw [toMatrix_principalSubmatrix_apply, hAlign.Zbar_eq, posPart_diagSymm, toMatrix_diagSymm,
      Matrix.diagonal_apply, map_zero, Matrix.zero_apply]
    by_cases h : a = b
    · subst h; simp [a.2]
    · have hne : a.1 ≠ b.1 := fun h' ↦ h (Subtype.ext h')
      simp [hne]
  have hsub : principalSubmatrix (fun i ↦ d i = 0) (Xsc - Zbar.posPart) =
      principalSubmatrix (fun i ↦ d i = 0) Xsc := by
    ext a b
    rw [toMatrix_principalSubmatrix_apply, map_sub, Matrix.sub_apply,
      ← toMatrix_principalSubmatrix_apply (fun i ↦ d i = 0) Zbar.posPart a b, hsub0,
      map_zero, Matrix.zero_apply, sub_zero, toMatrix_principalSubmatrix_apply]
  have hQ0inv_blk : ∀ a b : {i // d i = 0}, isP a.1 ≠ isP b.1 → (Q0⁻¹).1 a b = 0 := by
    intro a b hab; rw [orth_inv_val, Matrix.transpose_apply]; exact hQ0_blk b a hab.symm
  refine (P.mem_coneKPX_iff isP d Q0 e0 _).mpr ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨y1, S1, hK1⟩ := (P.mem_primalOptSet_iff _).mp hAlign.Xsc_mem
    obtain ⟨y2, S2, hK2⟩ := (P.mem_primalOptSet_iff _).mp hAlign.Xbar_mem_primalOptSet
    exact (P.projA_eq_zero_iff _).mpr <| by
      rw [map_sub, ((P.isKktPoint_iff _ _ _).mp hK1).1,
        ((P.isKktPoint_iff _ _ _).mp hK2).1, sub_self]
  · intro i j hij
    have hij' := hij.imp hAlign.not_isP_of_neg hAlign.not_isP_of_neg
    rw [map_sub, Matrix.sub_apply, hAlign.primal_zero_of_not_isP hAlign.Xsc_mem hij',
      hAlign.primal_zero_of_not_isP hAlign.Xbar_mem_primalOptSet hij', sub_zero]
  · intro a b hab
    rw [hsub]
    refine conjOrth_blockDiag_zero_of_zero_off (fun c : {i // d i = 0} ↦ isP c.1) Q0⁻¹
      hQ0inv_blk (principalSubmatrix (fun i ↦ d i = 0) Xsc)
      (fun u v huv ↦ hAlign.Xsc_zero u.1 v.1 huv) ?_
    rcases hab with ha | hb | ⟨_, _, hnp⟩
    · exact Or.inl fun h ↦ (he0_P a h).not_gt ha
    · exact Or.inr fun h ↦ (he0_P b h).not_gt hb
    · exact hnp
  · rw [hsub]
    have hXsc_psd :
        (conjOrth Q0⁻¹ (principalSubmatrix (fun i ↦ d i = 0) Xsc)).toMatrix.PosSemidef := by
      rw [← ProperCone.mem_psdCone_iff, conjOrth_mem_psdCone_iff, ProperCone.mem_psdCone_iff]
      exact (ProperCone.mem_psdCone_iff.mp
        (P.mem_psdCone_of_mem_primalOptSet hAlign.Xsc_mem)).submatrix _
    exact hXsc_psd.submatrix _

private lemma mem_coneKPS_Sbar_sub_Ssc [DecidableEq n]
    {P : StandardSdp n m} {σ : ℝ} {Zbar Xsc Ssc : SymmFrobenius n}
    {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d)
    {Q0 : orthogonalGroup {i // d i = 0} ℝ} {e0 : {i // d i = 0} → ℝ}
    (hQ0_blk : ∀ a b, isP a.1 ≠ isP b.1 → Q0.1 a b = 0)
    (he0_D : ∀ a, ¬ isP a.1 → e0 a ≤ 0) :
    σ⁻¹ • (-Zbar.negPart) - Ssc ∈ P.coneKPS isP d Q0 e0 := by
  set Sbar := σ⁻¹ • (-Zbar.negPart)
  have hsub0 : principalSubmatrix (fun i ↦ d i = 0) Sbar = 0 := by
    ext a b
    rw [toMatrix_principalSubmatrix_apply,
      show Sbar = diagSymm (fun i ↦ σ⁻¹ * (-min (d i) 0)) by
        rw [show Sbar = σ⁻¹ • (-Zbar.negPart) from rfl, hAlign.Zbar_eq, diagSymm_negPart_scaled],
      toMatrix_diagSymm, Matrix.diagonal_apply, map_zero, Matrix.zero_apply]
    by_cases h : a = b
    · subst h; simp [a.2]
    · have hne : a.1 ≠ b.1 := fun h' ↦ h (Subtype.ext h')
      simp [hne]
  have hsub : principalSubmatrix (fun i ↦ d i = 0) (Sbar - Ssc) =
      -principalSubmatrix (fun i ↦ d i = 0) Ssc := by
    ext a b
    rw [toMatrix_principalSubmatrix_apply, map_sub, Matrix.sub_apply,
      ← toMatrix_principalSubmatrix_apply (fun i ↦ d i = 0) Sbar a b, hsub0,
      map_zero, Matrix.zero_apply, zero_sub, map_neg, Matrix.neg_apply,
      toMatrix_principalSubmatrix_apply]
  have hQ0inv_not : ∀ a b : {i // d i = 0}, (¬ isP a.1) ≠ (¬ isP b.1) → (Q0⁻¹).1 a b = 0 := by
    intro a b hab
    rw [orth_inv_val, Matrix.transpose_apply]
    exact hQ0_blk b a fun h ↦ hab (by simp [h])
  refine (P.mem_coneKPS_iff isP d Q0 e0 _).mpr ⟨?_, ?_, ?_, ?_⟩
  · have hSbar_C : P.projAPerp (Sbar - P.C) = 0 :=
      (P.dualOptSet_eq_of_mem_primalOptSet hAlign.Xsc_mem ▸ hAlign.Sbar_mem_dualOptSet).1
    have hSsc_C : P.projAPerp (Ssc - P.C) = 0 :=
      (P.dualOptSet_eq_of_mem_primalOptSet hAlign.Xsc_mem ▸ hAlign.Ssc_mem).1
    rw [show Sbar - Ssc = (Sbar - P.C) - (Ssc - P.C) by abel, map_sub, hSbar_C, hSsc_C, sub_self]
  · intro i j hij
    have hij' := hij.imp hAlign.isP_of_pos hAlign.isP_of_pos
    rw [map_sub, Matrix.sub_apply, hAlign.dual_zero_of_isP hAlign.Sbar_mem_dualOptSet hij',
      hAlign.Ssc_zero i j hij', sub_zero]
  · intro a b hab
    rw [hsub, conjOrth_neg_eq, map_neg, Matrix.neg_apply, neg_eq_zero]
    refine conjOrth_blockDiag_zero_of_zero_off (fun c : {i // d i = 0} ↦ ¬ isP c.1) Q0⁻¹
      hQ0inv_not (principalSubmatrix (fun i ↦ d i = 0) Ssc)
      (fun u v huv ↦ hAlign.Ssc_zero u.1 v.1 (huv.imp not_not.mp not_not.mp)) ?_
    rcases hab with ha | hb | ⟨_, _, hp⟩
    · exact Or.inl fun h ↦ (he0_D a h).not_gt ha
    · exact Or.inr fun h ↦ (he0_D b h).not_gt hb
    · exact hp.imp not_not.mpr not_not.mpr
  · rw [hsub, conjOrth_neg_eq]
    have hSsc_psd :
        (conjOrth Q0⁻¹ (principalSubmatrix (fun i ↦ d i = 0) Ssc)).toMatrix.PosSemidef := by
      rw [← ProperCone.mem_psdCone_iff, conjOrth_mem_psdCone_iff, ProperCone.mem_psdCone_iff]
      exact (ProperCone.mem_psdCone_iff.mp
        (P.mem_psdCone_of_mem_dualOptSet hAlign.Ssc_mem)).submatrix _
    exact psd_submatrix_of_eq hSsc_psd (fun a ↦ a.1) fun _ _ ↦ by simp

private lemma posPart_negPart_zero_blocks_of_mem_coneC [DecidableEq n]
    {P : StandardSdp n m} {σ : ℝ} {Zbar Xsc Ssc Hbar : SymmFrobenius n}
    {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d) (hHbar : Hbar ∈ P.coneC Zbar) :
    (∀ a b : {i // d i = 0}, (¬ isP a.1 ∨ ¬ isP b.1) →
      (principalSubmatrix (fun i ↦ d i = 0) Hbar).posPart.toMatrix a b = 0) ∧
    (∀ a b : {i // d i = 0}, (isP a.1 ∨ isP b.1) →
      (principalSubmatrix (fun i ↦ d i = 0) Hbar).negPart.toMatrix a b = 0) := by
  obtain ⟨hU, hV, _, _, _, _⟩ := P.mem_coneC_aligned_decomp hAlign hHbar
  rw [hAlign.Zbar_eq, firstDirDeriv_posPart_diag] at hU
  rw [hAlign.Zbar_eq, firstDirDeriv_negPart_diag] at hV
  refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
  · have h := ((P.mem_coneCX_iff isP d _).mp hU).2.2.1 a.1 b.1 a.2 b.2 hab
    rwa [toMatrix_posPartFirstDerivDiag_zero_zero d Hbar a.2 b.2] at h
  · have h := ((P.mem_coneCS_iff isP d _).mp hV).2.2.1 a.1 b.1 a.2 b.2 hab
    rwa [toMatrix_negPartFirstDerivDiag_zero_zero d Hbar a.2 b.2] at h

private lemma posSemidef_sum_outer {α β : Type*} [Finite α]
    (s : Finset β) (w : β → ℝ) (hw : ∀ k ∈ s, 0 ≤ w k) (f : α → β → ℝ)
    {M : SymmFrobenius α}
    (hM : ∀ a b, M.toMatrix a b = 2 * ∑ k ∈ s, w k * f a k * f b k) :
    M.toMatrix.PosSemidef := by
  let _ := Fintype.ofFinite α
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨M.isHermitian_toMatrix, fun x ↦ ?_⟩
  rw [star_trivial]
  have hquad : x ⬝ᵥ (M.toMatrix *ᵥ x) = 2 * ∑ k ∈ s, w k * (∑ a : α, x a * f a k) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, hM, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    have hswap : ∑ a : α, ∑ b : α, ∑ k ∈ s, x a * (2 * (w k * (f a k * (f b k * x b)))) =
        ∑ k ∈ s, ∑ a : α, ∑ b : α, x a * (2 * (w k * (f a k * (f b k * x b)))) := by
      trans ∑ a : α, ∑ k ∈ s, ∑ b : α, x a * (2 * (w k * (f a k * (f b k * x b))))
      · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      · exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hquad]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk ↦ mul_nonneg (hw k hk) (sq_nonneg _))

private lemma calE_zero_of_not_isP_and_nonpos [DecidableEq n]
    {P : StandardSdp n m} {σ : ℝ} {Zbar Xsc Ssc Hbar : SymmFrobenius n}
    {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d) (hHbar : Hbar ∈ P.coneC Zbar)
    {i j : n} (hni : ¬ isP i) (hnj : ¬ isP j) (hnot : ¬ (d i = 0 ∧ d j = 0)) :
    (calE Zbar Hbar).toMatrix i j = 0 := by
  have h14 := (P.mem_coneC_aligned_decomp hAlign hHbar).2.2.1
  have hH0pos := (posPart_negPart_zero_blocks_of_mem_coneC hAlign hHbar).1
  have hdi := hAlign.d_nonpos_of_not_isP i hni
  have hdj := hAlign.d_nonpos_of_not_isP j hnj
  rw [hAlign.Zbar_eq]
  rcases lt_or_eq_of_le hdi with hi | hi <;> rcases lt_or_eq_of_le hdj with hj | hj
  · exact toMatrix_calE_diag_neg_neg d h14 hi hj
  · rw [toMatrix_calE_diag_neg_zero d h14 hi hj, mul_eq_zero]
    right; exact Finset.sum_eq_zero fun k _ ↦ by rw [hH0pos k ⟨j, hj⟩ (Or.inr hnj), mul_zero]
  · rw [toMatrix_calE_diag_zero_neg d h14 hi hj, mul_eq_zero]
    right; exact Finset.sum_eq_zero fun k _ ↦ by rw [hH0pos ⟨i, hi⟩ k (Or.inl hni), zero_mul]
  · exact absurd ⟨hi, hj⟩ hnot

private lemma calEP_zero_of_isP_and_nonneg [DecidableEq n]
    {P : StandardSdp n m} {σ : ℝ} {Zbar Xsc Ssc Hbar : SymmFrobenius n}
    {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d) (hHbar : Hbar ∈ P.coneC Zbar)
    {i j : n} (hpi : isP i) (hpj : isP j) (hnot : ¬ (d i = 0 ∧ d j = 0)) :
    (calEP Zbar Hbar).toMatrix i j = 0 := by
  have h14 := (P.mem_coneC_aligned_decomp hAlign hHbar).2.2.1
  have hH0neg := (posPart_negPart_zero_blocks_of_mem_coneC hAlign hHbar).2
  have hdi := hAlign.d_nonneg_of_isP i hpi
  have hdj := hAlign.d_nonneg_of_isP j hpj
  rw [hAlign.Zbar_eq]
  rcases eq_or_lt_of_le hdi with hi | hi <;> rcases eq_or_lt_of_le hdj with hj | hj
  · exact absurd ⟨hi.symm, hj.symm⟩ hnot
  · rw [toMatrix_calEP_diag_zero_pos d h14 hi.symm hj, mul_eq_zero]
    right; exact Finset.sum_eq_zero fun k _ ↦ by rw [hH0neg ⟨i, hi.symm⟩ k (Or.inl hpi), zero_mul]
  · rw [toMatrix_calEP_diag_pos_zero d h14 hi hj.symm, mul_eq_zero]
    right; exact Finset.sum_eq_zero fun k _ ↦ by rw [hH0neg k ⟨j, hj.symm⟩ (Or.inr hpj), mul_zero]
  · exact toMatrix_calEP_diag_pos_pos d h14 hi hj

private lemma eq_zero_of_psd_rankOne_inner_posDef
    (s : Finset n) (w : n → ℝ) (hw : ∀ k ∈ s, 0 < w k)
    (Hbar : SymmFrobenius n) {p : n → Prop} [DecidablePred p] {E B : SymmFrobenius n}
    (hE_eq : ∀ a b : {i // p i},
      (principalSubmatrix p E).toMatrix a b =
        2 * ∑ k ∈ s, w k * Hbar.toMatrix a.1 k * Hbar.toMatrix k b.1)
    (hB_pd : (principalSubmatrix p B).toMatrix.PosDef)
    (hinner_le : inner ℝ (principalSubmatrix p E) (principalSubmatrix p B) ≤ 0)
    {a : n} (ha : p a) {k : n} (hk : k ∈ s) : Hbar.toMatrix a k = 0 := by
  set E0 := principalSubmatrix p E
  set B0 := principalSubmatrix p B
  have hE_psd : E0.toMatrix.PosSemidef :=
    posSemidef_sum_outer s w (fun c hc ↦ (hw c hc).le) (fun x c ↦ Hbar.toMatrix x.1 c)
      fun x y ↦ by
        rw [hE_eq x y]; congr 1
        exact Finset.sum_congr rfl fun c _ ↦ by rw [Hbar.toMatrix_apply_comm c y.1]
  have h0 : inner ℝ E0 B0 = 0 := le_antisymm hinner_le
    (ProperCone.inner_nonneg_of_mem_psdCone (ProperCone.mem_psdCone_iff.mpr hE_psd)
      (ProperCone.mem_psdCone_iff.mpr hB_pd.posSemidef))
  have hent := congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix ⟨a, ha⟩ ⟨a, ha⟩)
    (eq_zero_of_psd_inner_posDef hE_psd hB_pd h0)
  rw [hE_eq ⟨a, ha⟩ ⟨a, ha⟩, map_zero, Matrix.zero_apply] at hent
  have hsum : ∑ c ∈ s, w c * Hbar.toMatrix a c ^ 2 = 0 := by
    have h1 : 2 * ∑ c ∈ s, w c * Hbar.toMatrix a c ^ 2 = 0 := by
      rw [← hent]; congr 1
      exact Finset.sum_congr rfl fun c _ ↦ by rw [Hbar.toMatrix_apply_comm c a]; ring
    exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun c hc ↦
    mul_nonneg (hw c hc).le (sq_nonneg _)).mp hsum k hk
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left (hw k hk).ne')

/-- If a first-order critical direction $\bar{H} \in \mathcal{C}(\bar{Z})$ lies in the kernel of
$\phi(\bar{Z}; \cdot)$ under aligned strict-complementarity coordinates, then $\bar{H}$ belongs
to the tangent cone $\mathcal{T}_{\mathcal{Z}_\star}(\bar{Z})$. -/
theorem StandardSdp.IsAlignedDiag.mem_coneT_of_mdvZ_eq_zero [DecidableEq n]
    {P : StandardSdp n m} {σ : ℝ} {Zbar Xsc Ssc : SymmFrobenius n}
    {isP : n → Prop} {d : n → ℝ} (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d)
    {Hbar : SymmFrobenius n} (hHbar : Hbar ∈ P.coneC Zbar)
    (hmdv : P.mdvZ Zbar Hbar = 0) : Hbar ∈ P.coneT σ Zbar := by
  classical
  obtain ⟨Q0, e0, hQ0_blk, hH00, he0_P, he0_D⟩ := exists_blockDiag_orth_diag_H00 hAlign hHbar
  obtain ⟨hpolX, hpolS⟩ :=
    (mdvZ_eq_zero_iff_polar_of_aligned hAlign hQ0_blk hH00 he0_P he0_D).mp hmdv
  have h14 := (P.mem_coneC_aligned_decomp hAlign hHbar).2.2.1
  have h13 : ∀ i j, 0 < d i → d j = 0 → ¬ isP j → Hbar.toMatrix i j = 0 := by
    have hinner_Sbar : inner ℝ (calE Zbar Hbar) (σ⁻¹ • (-Zbar.negPart)) = 0 := by
      rw [hAlign.Zbar_eq, diagSymm_negPart_scaled]
      refine inner_diagSymm_eq_zero_of_diag_zero _ _ fun i ↦ ?_
      rcases lt_or_ge (d i) 0 with hi | hi
      · rw [toMatrix_calE_diag_neg_neg d h14 hi hi, zero_mul]
      · simp [min_eq_right hi]
    have hinner_Ssc : inner ℝ (calE Zbar Hbar) Ssc =
        inner ℝ (principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) (calE Zbar Hbar))
          (principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) Ssc) := by
      refine (inner_principalSubmatrix_eq_of_zero_outside _ (calE Zbar Hbar) Ssc fun i j hnot ↦
        ?_).symm
      by_cases hpi : isP i; · rw [hAlign.Ssc_zero i j (Or.inl hpi), mul_zero]
      by_cases hpj : isP j; · rw [hAlign.Ssc_zero i j (Or.inr hpj), mul_zero]
      rw [calE_zero_of_not_isP_and_nonpos hAlign hHbar hpi hpj
        (fun ⟨hi0, hj0⟩ ↦ hnot ⟨⟨hi0, hpi⟩, ⟨hj0, hpj⟩⟩), zero_mul]
    have hle := ProperCone.mem_polar_iff.mp hpolS _ (mem_coneKPS_Sbar_sub_Ssc hAlign hQ0_blk he0_D)
    have hle' : inner ℝ (principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) (calE Zbar Hbar))
        (principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) Ssc) ≤ 0 := by
      have hrew : inner ℝ (σ⁻¹ • (-Zbar.negPart) - Ssc) (-calE Zbar Hbar) =
          inner ℝ (calE Zbar Hbar) Ssc - inner ℝ (calE Zbar Hbar) (σ⁻¹ • (-Zbar.negPart)) := by
        rw [real_inner_comm, inner_neg_left, inner_sub_right, neg_sub]
      linarith
    intro i j hi hj hnj
    rw [Hbar.toMatrix_apply_comm]
    exact eq_zero_of_psd_rankOne_inner_posDef (Finset.univ.filter fun k : n ↦ 0 < d k)
      (fun k ↦ 1 / d k) (fun k hk ↦ one_div_pos.mpr (Finset.mem_filter.mp hk).2) Hbar
      (fun a b ↦ by rw [toMatrix_principalSubmatrix_apply, hAlign.Zbar_eq,
        toMatrix_calE_diag_zero_zero d Hbar a.2.1 b.2.1])
      (posDef_principalSubmatrix_of_imp (fun _ h ↦ h.2) hAlign.Ssc_posDef) hle'
      ⟨hj, hnj⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  have h24 : ∀ i j, d i = 0 → isP i → d j < 0 → Hbar.toMatrix i j = 0 := by
    have hinner_Xbar : inner ℝ (-calEP Zbar Hbar) Zbar.posPart = 0 := by
      rw [hAlign.Zbar_eq, posPart_diagSymm]
      refine inner_diagSymm_eq_zero_of_diag_zero _ _ fun i ↦ ?_
      rcases le_or_gt (d i) 0 with hi | hi
      · simp [max_eq_right hi]
      · rw [map_neg, Matrix.neg_apply, toMatrix_calEP_diag_pos_pos d h14 hi hi, neg_zero, zero_mul]
    have hinner_Xsc : inner ℝ (-calEP Zbar Hbar) Xsc =
        inner ℝ (principalSubmatrix (fun i ↦ d i = 0 ∧ isP i) (-calEP Zbar Hbar))
          (principalSubmatrix (fun i ↦ d i = 0 ∧ isP i) Xsc) := by
      refine (inner_principalSubmatrix_eq_of_zero_outside _ (-calEP Zbar Hbar) Xsc
        fun i j hnot ↦ ?_).symm
      by_cases hpi : isP i; swap; · rw [hAlign.Xsc_zero i j (Or.inl hpi), mul_zero]
      by_cases hpj : isP j; swap; · rw [hAlign.Xsc_zero i j (Or.inr hpj), mul_zero]
      rw [map_neg, Matrix.neg_apply, calEP_zero_of_isP_and_nonneg hAlign hHbar hpi hpj
        (fun ⟨hi0, hj0⟩ ↦ hnot ⟨⟨hi0, hpi⟩, ⟨hj0, hpj⟩⟩), neg_zero, zero_mul]
    have hle := ProperCone.mem_polar_iff.mp hpolX _ (mem_coneKPX_Xsc_sub_Xbar hAlign hQ0_blk he0_P)
    have hle' : inner ℝ (principalSubmatrix (fun i ↦ d i = 0 ∧ isP i) (-calEP Zbar Hbar))
        (principalSubmatrix (fun i ↦ d i = 0 ∧ isP i) Xsc) ≤ 0 := by
      have hrew : inner ℝ (Xsc - Zbar.posPart) (-calEP Zbar Hbar) =
          inner ℝ (-calEP Zbar Hbar) Xsc - inner ℝ (-calEP Zbar Hbar) Zbar.posPart := by
        rw [real_inner_comm, inner_sub_right]
      linarith
    intro i j hi hpi hj
    exact eq_zero_of_psd_rankOne_inner_posDef (Finset.univ.filter fun k : n ↦ d k < 0)
      (fun k ↦ 1 / (-d k))
      (fun k hk ↦ one_div_pos.mpr (neg_pos.mpr (Finset.mem_filter.mp hk).2)) Hbar
      (fun a b ↦ by
        rw [toMatrix_principalSubmatrix_apply, map_neg, Matrix.neg_apply, hAlign.Zbar_eq,
          toMatrix_calEP_diag_zero_zero d Hbar a.2.1 b.2.1, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring)
      (posDef_principalSubmatrix_of_imp (fun _ h ↦ h.2) hAlign.Xsc_posDef) hle'
      ⟨hi, hpi⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  rw [P.coneT_eq_coneC_inter_zero_blocks hAlign]
  exact ⟨hHbar, h13, h24⟩

/-- Under strict complementarity, any first-order critical direction
$\bar{H} \in \mathcal{C}(\bar{Z})$ satisfying $\phi(\bar{Z}; \bar{H}) = 0$ belongs to the tangent
cone $\mathcal{T}_{\mathcal{Z}_\star}(\bar{Z})$. -/
theorem StandardSdp.mem_coneT_of_mdvZ_eq_zero (P : StandardSdp n m)
    (hSC : P.HasStrictComplementarity) {σ : ℝ} (hσ : 0 < σ)
    {Zbar : SymmFrobenius n} (hZbar : Zbar ∈ P.diffOptSet σ)
    {Hbar : SymmFrobenius n} (hHbar : Hbar ∈ P.coneC Zbar)
    (hmdv : P.mdvZ Zbar Hbar = 0) : Hbar ∈ P.coneT σ Zbar := by
  classical
  obtain ⟨Q, Xsc', Ssc', isP, d, hAlign⟩ := P.exists_orth_isAlignedDiag hSC hσ hZbar
  set Zbar' := arxiv_2602_20103.conjOrth Q⁻¹ Zbar
  set Hbar' := arxiv_2602_20103.conjOrth Q⁻¹ Hbar
  have hHbar' : Hbar' ∈ (P.conjOrth Q).coneC Zbar' :=
    (P.mem_coneC_conjOrth_iff Q Zbar Hbar').mpr <| by
      rwa [show arxiv_2602_20103.conjOrth Q Hbar' = Hbar from conjOrth_conjOrth_inv Q Hbar]
  have hmdv' : (P.conjOrth Q).mdvZ Zbar' Hbar' = 0 := by
    dsimp only [Zbar', Hbar']
    rw [P.mdvZ_conjOrth Q Zbar Hbar, hmdv]
    ext i j; simp [conjOrth_toMatrix]
  have hmem := (P.mem_coneT_conjOrth_iff Q σ Zbar Hbar').mp
    (hAlign.mem_coneT_of_mdvZ_eq_zero hHbar' hmdv')
  rwa [show arxiv_2602_20103.conjOrth Q Hbar' = Hbar from conjOrth_conjOrth_inv Q Hbar] at hmem

private lemma calE_eq_zero_outside_P0_of_mem_coneT [DecidableEq n]
    {P : StandardSdp n m} {σ : ℝ} {Zbar Xsc Ssc Hbar : SymmFrobenius n}
    {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d) (hHbar : Hbar ∈ P.coneC Zbar)
    (h13 : ∀ i j, 0 < d i → d j = 0 → ¬ isP j → Hbar.toMatrix i j = 0)
    (h24 : ∀ i j, d i = 0 → isP i → d j < 0 → Hbar.toMatrix i j = 0)
    {i j : n} (hnot : ¬ (d i = 0 ∧ d j = 0 ∧ isP i ∧ isP j)) :
    (calE Zbar Hbar).toMatrix i j = 0 := by
  have h14 := (P.mem_coneC_aligned_decomp hAlign hHbar).2.2.1
  have ⟨hH0pos, hH0neg⟩ := posPart_negPart_zero_blocks_of_mem_coneC hAlign hHbar
  have hsymm : ∀ a b, (calE (diagSymm d) Hbar).toMatrix a b =
      (calE (diagSymm d) Hbar).toMatrix b a :=
    fun a b ↦ (calE (diagSymm d) Hbar).toMatrix_apply_comm a b
  have hpos_zero : ∀ a b, 0 < d a → d b = 0 → (calE (diagSymm d) Hbar).toMatrix a b = 0 := by
    intro a b ha hb; rw [toMatrix_calE_diag_pos_zero d h14 ha hb, mul_eq_zero]
    right; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : isP k.1
    · rw [posPart_neg, map_neg, Matrix.neg_apply, hH0neg k ⟨b, hb⟩ (Or.inl hk), neg_zero,
        mul_zero]
    · rw [h13 a k.1 ha k.2 hk, zero_mul]
  have hpos_neg : ∀ a b, 0 < d a → d b < 0 → (calE (diagSymm d) Hbar).toMatrix a b = 0 := by
    intro a b ha hb; rw [toMatrix_calE_diag_pos_neg d h14 ha hb, mul_eq_zero]
    right; refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk0 : d k = 0 := (Finset.mem_filter.mp hk).2
    by_cases hkp : isP k
    · rw [h24 k b hk0 hkp hb, mul_zero]
    · rw [h13 a k ha hk0 hkp, mul_zero, zero_mul]
  have hzero_neg : ∀ a b, d a = 0 → d b < 0 → (calE (diagSymm d) Hbar).toMatrix a b = 0 := by
    intro a b ha hb; rw [toMatrix_calE_diag_zero_neg d h14 ha hb, mul_eq_zero]
    right; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : isP k.1
    · rw [h24 k.1 b k.2 hk hb, mul_zero]
    · rw [hH0pos ⟨a, ha⟩ k (Or.inr hk), zero_mul]
  rw [hAlign.Zbar_eq]
  rcases lt_trichotomy (d i) 0 with hi | hi | hi <;>
    rcases lt_trichotomy (d j) 0 with hj | hj | hj
  · exact toMatrix_calE_diag_neg_neg d h14 hi hj
  · rw [hsymm]; exact hzero_neg j i hj hi
  · rw [hsymm]; exact hpos_neg j i hj hi
  · exact hzero_neg i j hi hj
  · rw [toMatrix_calE_diag_zero_zero d Hbar hi hj, mul_eq_zero]
    right; refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_pos : 0 < d k := (Finset.mem_filter.mp hk).2
    rcases not_and_or.mp fun ⟨hpi, hpj⟩ ↦ hnot ⟨hi, hj, hpi, hpj⟩ with hni | hnj
    · rw [Hbar.toMatrix_apply_comm i k, h13 k i hk_pos hi hni, mul_zero, zero_mul]
    · rw [h13 k j hk_pos hj hnj, mul_zero]
  · rw [hsymm]; exact hpos_zero j i hj hi
  · exact hpos_neg i j hi hj
  · exact hpos_zero i j hi hj
  · exact toMatrix_calE_diag_pos_pos d h14 hi hj

private lemma calEP_eq_zero_outside_D0_of_mem_coneT [DecidableEq n]
    {P : StandardSdp n m} {σ : ℝ} {Zbar Xsc Ssc Hbar : SymmFrobenius n}
    {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d) (hHbar : Hbar ∈ P.coneC Zbar)
    (h13 : ∀ i j, 0 < d i → d j = 0 → ¬ isP j → Hbar.toMatrix i j = 0)
    (h24 : ∀ i j, d i = 0 → isP i → d j < 0 → Hbar.toMatrix i j = 0)
    {i j : n} (hnot : ¬ (d i = 0 ∧ d j = 0 ∧ ¬ isP i ∧ ¬ isP j)) :
    (calEP Zbar Hbar).toMatrix i j = 0 := by
  have h14 := (P.mem_coneC_aligned_decomp hAlign hHbar).2.2.1
  have ⟨hH0pos, hH0neg⟩ := posPart_negPart_zero_blocks_of_mem_coneC hAlign hHbar
  have hsymm : ∀ a b, (calEP (diagSymm d) Hbar).toMatrix a b =
      (calEP (diagSymm d) Hbar).toMatrix b a :=
    fun a b ↦ (calEP (diagSymm d) Hbar).toMatrix_apply_comm a b
  have hpos_zero : ∀ a b, 0 < d a → d b = 0 → (calEP (diagSymm d) Hbar).toMatrix a b = 0 := by
    intro a b ha hb; rw [toMatrix_calEP_diag_pos_zero d h14 ha hb, mul_eq_zero]
    right; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : isP k.1
    · rw [hH0neg k ⟨b, hb⟩ (Or.inl hk), mul_zero]
    · rw [h13 a k.1 ha k.2 hk, zero_mul]
  have hpos_neg : ∀ a b, 0 < d a → d b < 0 → (calEP (diagSymm d) Hbar).toMatrix a b = 0 := by
    intro a b ha hb; rw [toMatrix_calEP_diag_pos_neg d h14 ha hb, mul_eq_zero]
    right; refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk0 : d k = 0 := (Finset.mem_filter.mp hk).2
    by_cases hkp : isP k
    · rw [h24 k b hk0 hkp hb, mul_zero]
    · rw [h13 a k ha hk0 hkp, mul_zero, zero_mul]
  have hzero_neg : ∀ a b, d a = 0 → d b < 0 → (calEP (diagSymm d) Hbar).toMatrix a b = 0 := by
    intro a b ha hb; rw [toMatrix_calEP_diag_zero_neg d h14 ha hb, mul_eq_zero]
    right; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : isP k.1
    · rw [h24 k.1 b k.2 hk hb, mul_zero]
    · rw [negPart_neg, map_neg, Matrix.neg_apply, hH0pos ⟨a, ha⟩ k (Or.inr hk), neg_zero,
        zero_mul]
  rw [hAlign.Zbar_eq]
  rcases lt_trichotomy (d i) 0 with hi | hi | hi <;>
    rcases lt_trichotomy (d j) 0 with hj | hj | hj
  · exact toMatrix_calEP_diag_neg_neg d h14 hi hj
  · rw [hsymm]; exact hzero_neg j i hj hi
  · rw [hsymm]; exact hpos_neg j i hj hi
  · exact hzero_neg i j hi hj
  · rw [toMatrix_calEP_diag_zero_zero d Hbar hi hj, mul_eq_zero]
    right; refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_neg : d k < 0 := (Finset.mem_filter.mp hk).2
    have hor : isP i ∨ isP j := by by_contra! hall; exact hnot ⟨hi, hj, hall.1, hall.2⟩
    rcases hor with hpi | hpj
    · rw [h24 i k hi hpi hk_neg, mul_zero, zero_mul]
    · rw [Hbar.toMatrix_apply_comm k j, h24 j k hj hpj hk_neg, mul_zero]
  · rw [hsymm]; exact hpos_zero j i hj hi
  · exact hpos_neg i j hi hj
  · exact hpos_zero i j hi hj
  · exact toMatrix_calEP_diag_pos_pos d h14 hi hj

/-- If $\bar{H} \in \mathcal{T}_{\mathcal{Z}_\star}(\bar{Z})$ under aligned
strict-complementarity coordinates, then $\phi(\bar{Z}; \bar{H}) = 0$. -/
theorem StandardSdp.IsAlignedDiag.mdvZ_eq_zero_of_mem_coneT [DecidableEq n]
    {P : StandardSdp n m} {σ : ℝ} {Zbar Xsc Ssc : SymmFrobenius n}
    {isP : n → Prop} {d : n → ℝ} (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d)
    {Hbar : SymmFrobenius n} (hHbar : Hbar ∈ P.coneT σ Zbar) :
    P.mdvZ Zbar Hbar = 0 := by
  classical
  rw [P.coneT_eq_coneC_inter_zero_blocks hAlign] at hHbar
  obtain ⟨hHbarC, h13, h24⟩ := hHbar
  obtain ⟨Q0, e0, hQ0_blk, hH00, he0_P, he0_D⟩ := exists_blockDiag_orth_diag_H00 hAlign hHbarC
  refine (mdvZ_eq_zero_iff_polar_of_aligned hAlign hQ0_blk hH00 he0_P he0_D).mpr ⟨?_, ?_⟩
  · rw [ProperCone.mem_polar_iff]; intro U hU
    obtain ⟨_, _, hUhat_0, _⟩ := (P.mem_coneKPX_iff isP d Q0 e0 U).mp hU
    have hU0_eq : principalSubmatrix (fun i ↦ d i = 0) U = arxiv_2602_20103.conjOrth Q0
        (arxiv_2602_20103.conjOrth Q0⁻¹ (principalSubmatrix (fun i ↦ d i = 0) U)) :=
      (conjOrth_conjOrth_inv Q0 _).symm
    have hU_D0 : ∀ i j, d i = 0 → d j = 0 → ¬ isP i → ¬ isP j → U.toMatrix i j = 0 :=
      fun i j hi hj hni hnj ↦ by
        have hsub := congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix ⟨i, hi⟩ ⟨j, hj⟩) hU0_eq
        rw [toMatrix_principalSubmatrix_apply] at hsub; rw [hsub]
        refine conjOrth_blockDiag_zero_of_zero_diag (fun a : {k // d k = 0} ↦ isP a.1) Q0
          hQ0_blk _ (fun a b ha hb ↦ ?_) hni hnj
        rcases lt_or_eq_of_le (he0_D a ha) with ha0 | ha0
        · exact hUhat_0 a b (Or.inl ha0)
        · rcases lt_or_eq_of_le (he0_D b hb) with hb0 | hb0
          · exact hUhat_0 a b (Or.inr (Or.inl hb0))
          · exact hUhat_0 a b (Or.inr (Or.inr ⟨ha0, hb0, Or.inl ha⟩))
    have hinner : inner ℝ U (-calEP Zbar Hbar) = 0 := by
      rw [SymmFrobenius.inner_eq_sum]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hD0 : d i = 0 ∧ d j = 0 ∧ ¬ isP i ∧ ¬ isP j
      · rw [hU_D0 i j hD0.1 hD0.2.1 hD0.2.2.1 hD0.2.2.2, zero_mul]
      · rw [map_neg, Matrix.neg_apply,
          calEP_eq_zero_outside_D0_of_mem_coneT hAlign hHbarC h13 h24 hD0, neg_zero, mul_zero]
    exact hinner.le
  · rw [ProperCone.mem_polar_iff]; intro V hV
    obtain ⟨_, _, hVhat_0, _⟩ := (P.mem_coneKPS_iff isP d Q0 e0 V).mp hV
    have hV0_eq : principalSubmatrix (fun i ↦ d i = 0) V = arxiv_2602_20103.conjOrth Q0
        (arxiv_2602_20103.conjOrth Q0⁻¹ (principalSubmatrix (fun i ↦ d i = 0) V)) :=
      (conjOrth_conjOrth_inv Q0 _).symm
    have hQ0_not : ∀ a b : {i // d i = 0}, (¬ isP a.1) ≠ (¬ isP b.1) → Q0.1 a b = 0 :=
      fun a b hab ↦ hQ0_blk a b fun h ↦ hab (by simp [h])
    have hV_P0 : ∀ i j, d i = 0 → d j = 0 → isP i → isP j → V.toMatrix i j = 0 :=
      fun i j hi hj hpi hpj ↦ by
        have hsub := congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix ⟨i, hi⟩ ⟨j, hj⟩) hV0_eq
        rw [toMatrix_principalSubmatrix_apply] at hsub; rw [hsub]
        refine conjOrth_blockDiag_zero_of_zero_diag (fun a : {k // d k = 0} ↦ ¬ isP a.1) Q0
          hQ0_not _ (fun a b ha hb ↦ ?_) (not_not.mpr hpi) (not_not.mpr hpj)
        have ha' := not_not.mp ha; have hb' := not_not.mp hb
        rcases eq_or_lt_of_le (he0_P a ha') with ha0 | ha0
        · rcases eq_or_lt_of_le (he0_P b hb') with hb0 | hb0
          · exact hVhat_0 a b (Or.inr (Or.inr ⟨ha0.symm, hb0.symm, Or.inl ha'⟩))
          · exact hVhat_0 a b (Or.inr (Or.inl hb0))
        · exact hVhat_0 a b (Or.inl ha0)
    have hinner : inner ℝ V (-calE Zbar Hbar) = 0 := by
      rw [SymmFrobenius.inner_eq_sum]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hP0 : d i = 0 ∧ d j = 0 ∧ isP i ∧ isP j
      · rw [hV_P0 i j hP0.1 hP0.2.1 hP0.2.2.1 hP0.2.2.2, zero_mul]
      · rw [map_neg, Matrix.neg_apply,
          calE_eq_zero_outside_P0_of_mem_coneT hAlign hHbarC h13 h24 hP0, neg_zero, mul_zero]
    exact hinner.le

/-- Under strict complementarity, $\phi(\bar{Z}; \bar{H}) = 0$ for every tangent direction
$\bar{H} \in \mathcal{T}_{\mathcal{Z}_\star}(\bar{Z})$. -/
theorem StandardSdp.mdvZ_eq_zero_of_mem_coneT (P : StandardSdp n m)
    (hSC : P.HasStrictComplementarity) {σ : ℝ} (hσ : 0 < σ)
    {Zbar : SymmFrobenius n} (hZbar : Zbar ∈ P.diffOptSet σ)
    {Hbar : SymmFrobenius n} (hHbar : Hbar ∈ P.coneT σ Zbar) :
    P.mdvZ Zbar Hbar = 0 := by
  classical
  obtain ⟨Q, Xsc', Ssc', isP, d, hAlign⟩ := P.exists_orth_isAlignedDiag hSC hσ hZbar
  set Zbar' := arxiv_2602_20103.conjOrth Q⁻¹ Zbar
  set Hbar' := arxiv_2602_20103.conjOrth Q⁻¹ Hbar
  have hHbar' : Hbar' ∈ (P.conjOrth Q).coneT σ Zbar' :=
    (P.mem_coneT_conjOrth_iff Q σ Zbar Hbar').mpr <| by
      rwa [show arxiv_2602_20103.conjOrth Q Hbar' = Hbar from conjOrth_conjOrth_inv Q Hbar]
  have hmdv' : (P.conjOrth Q).mdvZ Zbar' Hbar' = 0 :=
    hAlign.mdvZ_eq_zero_of_mem_coneT hHbar'
  have hconj : arxiv_2602_20103.conjOrth Q⁻¹ (P.mdvZ Zbar Hbar) = 0 := by
    rw [← P.mdvZ_conjOrth Q Zbar Hbar]; exact hmdv'
  have h := congrArg (arxiv_2602_20103.conjOrth Q) hconj
  rw [conjOrth_conjOrth_inv] at h
  rw [h]; ext i j; simp [conjOrth_toMatrix]

/-- Under strict complementarity, the kernel of $\phi(\bar{Z}; \cdot)$ in
$\mathcal{C}(\bar{Z})$ equals the tangent cone $\mathcal{T}_{\mathcal{Z}_\star}(\bar{Z})$. -/
theorem StandardSdp.ker_mdvZ_eq_coneT (P : StandardSdp n m)
    (hSC : P.HasStrictComplementarity) {σ : ℝ} (hσ : 0 < σ)
    {Zbar : SymmFrobenius n} (hZbar : Zbar ∈ P.diffOptSet σ) :
    {Hbar : SymmFrobenius n | Hbar ∈ P.coneC Zbar ∧ P.mdvZ Zbar Hbar = 0} =
      P.coneT σ Zbar := by
  ext Hbar
  exact ⟨fun ⟨hC, hmdv⟩ ↦ P.mem_coneT_of_mdvZ_eq_zero hSC hσ hZbar hC hmdv,
    fun hT ↦ ⟨P.coneT_subset_coneC hσ hZbar hT, P.mdvZ_eq_zero_of_mem_coneT hSC hσ hZbar hT⟩⟩

end KernelProofs

end Papers.arxiv_2602_20103
