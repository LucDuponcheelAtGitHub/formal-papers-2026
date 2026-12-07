module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Ghaemi-Dizicheh, Shahram Dehdashti,
   Janis Nötzel, "Transport in spinful non-Hermitian gauge lattices", arXiv:2610.40317 (v2),
   https://arxiv.org/abs/2610.40317. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases

/-!
# General Active-Channel Transfer Framework and Transport Boundary Conditions

This module formalizes Section II and Appendix A of Ghaemi-Dizicheh, Dehdashti, and Nötzel,
*Transport in spinful non-Hermitian gauge lattices* (`arXiv:2610.40317v2`), using standard Lean
axioms.

## Main definitions and results

* `rangeTwoJL`, `rangeTwoJR`, `rangeTwoK`, `rangeTwo_supercell_recursion_iff`: range-2
  two-site supercell block matrices and equivalence with the site-level Schrödinger recursion.
* `ActiveChannelDecomp`, `canonicalActiveChannelDecomp`, `expand_superstate_unique`,
  `JL_mulVec_decomp`, `JR_mulVec_decomp`: orthonormal active/inactive subspace decomposition,
  unique superstate expansion, and projected inter-supercell hoppings.
* `projBlock`, `schurBlock`, `reducedTransfer`, `activeChannel_recursion_iff_reducedTransfer`,
  `reducedTransfer_noInactive_eq`: Schur-complement elimination of the inactive sector,
  equivalence with the reduced active-channel transfer matrix, and no-inactive specialization.
* `wideBandOneSiteLead`, `reducedTransfer_wideBand_eq`, `modalBasisQ`, `modalBasisQInv`,
  `modalBasisQInv_mul_wideBandOneSiteLead_pow_mul_Q`: wide-band lead reduction, propagating-wave
  basis change `Q`, and `N`-step reference phase `τ₀ = I ^ N`.
* `modalTransfer`, `modalBlock₁₁`, `modalBlock₁₂`, `modalBlock₂₁`, `modalBlock₂₂`,
  `rL`, `tLR`, `rR`, `tRL`, `scatteringMatrix`, `scattering_relation_iff_modalTransfer_relation`:
  modal transfer matrix and scattering-matrix equivalence when `ℳ₂₂` is invertible.
* `openBC_realSpace_iff_modal`, `periodicBC_iff_modal`, `quasibound_realSpace_iff_modal`,
  `scatteringZero_realSpace_iff_modal`, `leftReflectionless_realSpace_iff_modal`,
  `rightReflectionless_realSpace_iff_modal`, `leftTransparent_realSpace_iff_modal`,
  `leftTransparent_modal_iff_tLR`, `rightTransparent_realSpace_iff_modal`,
  `rightTransparent_modal_iff_tRL`, `leftInvisible_realSpace_iff_modal`,
  `leftInvisible_modal_iff_scattering`, `rightInvisible_realSpace_iff_modal`,
  `rightInvisible_modal_iff_scattering`: all ten strong transport boundary conditions (Table 1).
* `exists_mulVec_eq_zero_iff_det_eq_zero`, `leftReflectionless_eigenchannel_iff`,
  `rightReflectionless_eigenchannel_iff`, `leftInvisible_eigenchannel_iff`,
  `rightInvisible_eigenchannel_iff`, `strong_leftReflectionless_det_zero`,
  `strong_rightReflectionless_det_zero`, `exists_fin2_det_zero_ne_zero`,
  `exists_fin2_separate_zeros_not_leftInvisible`: eigenchannel null-vector equivalences,
  strong-implies-eigenchannel, and `Fin 2` counterexamples showing converses fail.
-/

public section

namespace Papers.arxiv_2610_40317

open Matrix Complex

private theorem sum_elim_eq_iff {α β : Type*} (f₁ g₁ f₂ g₂ : α → β) :
    Sum.elim f₁ f₂ = Sum.elim g₁ g₂ ↔ f₁ = g₁ ∧ f₂ = g₂ :=
  ⟨fun h => ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩,
    fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

/-! ### Range-2 supercell blocks -/

section RangeTwo

variable {q : Type*}

/-- Range-2 supercell left-hopping matrix `J_{L,n}`. -/
noncomputable def rangeTwoJL (tL1Next tL2Prev tL2Curr : Matrix q q ℂ) :
    Matrix (q ⊕ q) (q ⊕ q) ℂ :=
  fromBlocks tL2Prev 0 tL1Next tL2Curr

/-- Definitional unfolding lemma for `rangeTwoJL`. -/
theorem rangeTwoJL_def (tL1Next tL2Prev tL2Curr : Matrix q q ℂ) :
    rangeTwoJL tL1Next tL2Prev tL2Curr = fromBlocks tL2Prev 0 tL1Next tL2Curr := by
  unfold rangeTwoJL; rfl

/-- Range-2 supercell right-hopping matrix `J_{R,n}`. -/
noncomputable def rangeTwoJR (tR1Prev tR2PrevPrev tR2Prev : Matrix q q ℂ) :
    Matrix (q ⊕ q) (q ⊕ q) ℂ :=
  fromBlocks tR2PrevPrev tR1Prev 0 tR2Prev

/-- Definitional unfolding lemma for `rangeTwoJR`. -/
theorem rangeTwoJR_def (tR1Prev tR2PrevPrev tR2Prev : Matrix q q ℂ) :
    rangeTwoJR tR1Prev tR2PrevPrev tR2Prev = fromBlocks tR2PrevPrev tR1Prev 0 tR2Prev := by
  unfold rangeTwoJR; rfl

/-- Range-2 supercell intracell matrix `K_n`. -/
noncomputable def rangeTwoK (t0Prev t0Curr tL1Prev tR1Prev : Matrix q q ℂ) :
    Matrix (q ⊕ q) (q ⊕ q) ℂ :=
  fromBlocks t0Prev tL1Prev tR1Prev t0Curr

/-- Definitional unfolding lemma for `rangeTwoK`. -/
theorem rangeTwoK_def (t0Prev t0Curr tL1Prev tR1Prev : Matrix q q ℂ) :
    rangeTwoK t0Prev t0Curr tL1Prev tR1Prev = fromBlocks t0Prev tL1Prev tR1Prev t0Curr := by
  unfold rangeTwoK; rfl

/-- Equivalence between the site-level range-2 Schrödinger recursion at physical sites `2n - 1`
and `2n` and the 2-site supercell recursion `(E • 1 - K_n) *ᵥ Ψ_n = J_{R,n} *ᵥ Ψ_{n-1} +
J_{L,n} *ᵥ Ψ_{n+1}` with `Ψ_m = (ψ_{2m-1}, ψ_{2m})ᵀ`. -/
theorem rangeTwo_supercell_recursion_iff [Fintype q] [DecidableEq q] (E : ℂ)
    (t0 tL1 tR1 tL2 tR2 : ℤ → Matrix q q ℂ) (ψ : ℤ → q → ℂ) (n : ℤ) :
    (E • ψ (2 * n - 1) =
        t0 (2 * n - 1) *ᵥ ψ (2 * n - 1) + tL1 (2 * n - 1) *ᵥ ψ (2 * n) +
          tL2 (2 * n - 1) *ᵥ ψ (2 * n + 1) + tR1 (2 * n - 2) *ᵥ ψ (2 * n - 2) +
          tR2 (2 * n - 3) *ᵥ ψ (2 * n - 3)) ∧
      (E • ψ (2 * n) =
        t0 (2 * n) *ᵥ ψ (2 * n) + tL1 (2 * n) *ᵥ ψ (2 * n + 1) +
          tL2 (2 * n) *ᵥ ψ (2 * n + 2) + tR1 (2 * n - 1) *ᵥ ψ (2 * n - 1) +
          tR2 (2 * n - 2) *ᵥ ψ (2 * n - 2)) ↔
      (E • (1 : Matrix (q ⊕ q) (q ⊕ q) ℂ) -
          rangeTwoK (t0 (2 * n - 1)) (t0 (2 * n)) (tL1 (2 * n - 1)) (tR1 (2 * n - 1))) *ᵥ
          Sum.elim (ψ (2 * n - 1)) (ψ (2 * n)) =
        rangeTwoJR (tR1 (2 * n - 2)) (tR2 (2 * n - 3)) (tR2 (2 * n - 2)) *ᵥ
            Sum.elim (ψ (2 * (n - 1) - 1)) (ψ (2 * (n - 1))) +
          rangeTwoJL (tL1 (2 * n)) (tL2 (2 * n - 1)) (tL2 (2 * n)) *ᵥ
            Sum.elim (ψ (2 * (n + 1) - 1)) (ψ (2 * (n + 1))) := by
  have hi : 2 * (n - 1) - 1 = 2 * n - 3 ∧ 2 * (n - 1) = 2 * n - 2 ∧
      2 * (n + 1) - 1 = 2 * n + 1 ∧ 2 * (n + 1) = 2 * n + 2 := ⟨by ring, by ring, by ring, by ring⟩
  rw [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    rangeTwoK_def, rangeTwoJR_def, rangeTwoJL_def, fromBlocks_mulVec, fromBlocks_mulVec,
    fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add]
  constructor
  · rintro ⟨h1, h2⟩
    ext (i | i)
    · have hi1 := congrFun h1 i
      simp only [Sum.elim_inl, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi1 ⊢
      exact sub_eq_iff_eq_add.mpr (by rw [hi1]; ring)
    · have hi2 := congrFun h2 i
      simp only [Sum.elim_inr, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi2 ⊢
      exact sub_eq_iff_eq_add.mpr (by rw [hi2]; ring)
  · intro h
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩
    · have hi1 := congrFun h (Sum.inl i)
      simp only [Sum.elim_inl, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi1 ⊢
      have h' := sub_eq_iff_eq_add.mp hi1; rw [h']; ring
    · have hi2 := congrFun h (Sum.inr i)
      simp only [Sum.elim_inr, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi2 ⊢
      have h' := sub_eq_iff_eq_add.mp hi2; rw [h']; ring

end RangeTwo

/-! ### Active-channel basis and Schur reduction -/

section ActiveChannel

variable {nAct ρAct yAct : Type*}

/-- Orthonormal active/inactive subspace decomposition `(V, W, Y)` of `ℂ^nAct`. -/
structure ActiveChannelDecomp [Fintype nAct] [Fintype ρAct] [Fintype yAct]
    [DecidableEq nAct] [DecidableEq ρAct] [DecidableEq yAct]
    (V W : Matrix nAct ρAct ℂ) (Y : Matrix nAct yAct ℂ) : Prop where
  /-- Orthonormality `Vᴴ V = 1`. -/
  v_orth : Vᴴ * V = 1
  /-- Orthonormality `Wᴴ W = 1`. -/
  w_orth : Wᴴ * W = 1
  /-- Orthonormality `Yᴴ Y = 1`. -/
  y_orth : Yᴴ * Y = 1
  /-- Mutual orthogonality `Vᴴ W = 0`. -/
  vw_orth : Vᴴ * W = 0
  /-- Mutual orthogonality `Vᴴ Y = 0`. -/
  vy_orth : Vᴴ * Y = 0
  /-- Mutual orthogonality `Wᴴ Y = 0`. -/
  wy_orth : Wᴴ * Y = 0
  /-- Completeness `V Vᴴ + W Wᴴ + Y Yᴴ = 1`. -/
  complete : V * Vᴴ + W * Wᴴ + Y * Yᴴ = 1

/-- Canonical `V`-block embedding `ρAct → (ρAct ⊕ ρAct) ⊕ yAct`. -/
noncomputable def canonicalBasisV (ρAct yAct : Type*) [DecidableEq ρAct] :
    Matrix ((ρAct ⊕ ρAct) ⊕ yAct) ρAct ℂ :=
  Matrix.of fun i j => match i with
    | Sum.inl (Sum.inl i₁) => (1 : Matrix ρAct ρAct ℂ) i₁ j
    | _ => 0

/-- Canonical `W`-block embedding `ρAct → (ρAct ⊕ ρAct) ⊕ yAct`. -/
noncomputable def canonicalBasisW (ρAct yAct : Type*) [DecidableEq ρAct] :
    Matrix ((ρAct ⊕ ρAct) ⊕ yAct) ρAct ℂ :=
  Matrix.of fun i j => match i with
    | Sum.inl (Sum.inr i₂) => (1 : Matrix ρAct ρAct ℂ) i₂ j
    | _ => 0

/-- Canonical `Y`-block embedding `yAct → (ρAct ⊕ ρAct) ⊕ yAct`. -/
noncomputable def canonicalBasisY (ρAct yAct : Type*) [DecidableEq yAct] :
    Matrix ((ρAct ⊕ ρAct) ⊕ yAct) yAct ℂ :=
  Matrix.of fun i j => match i with
    | Sum.inr i₃ => (1 : Matrix yAct yAct ℂ) i₃ j
    | _ => 0

/-- Canonical instantiation of `ActiveChannelDecomp` on `(ρAct ⊕ ρAct) ⊕ yAct`. -/
theorem canonicalActiveChannelDecomp (ρAct yAct : Type*)
    [Fintype ρAct] [Fintype yAct] [DecidableEq ρAct] [DecidableEq yAct] :
    ActiveChannelDecomp (canonicalBasisV ρAct yAct) (canonicalBasisW ρAct yAct)
      (canonicalBasisY ρAct yAct) where
  v_orth := by ext i j; simp [canonicalBasisV, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  w_orth := by ext i j; simp [canonicalBasisW, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  y_orth := by ext i j; simp [canonicalBasisY, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  vw_orth := by ext i j; simp [canonicalBasisV, canonicalBasisW, Matrix.mul_apply]
  vy_orth := by ext i j; simp [canonicalBasisV, canonicalBasisY, Matrix.mul_apply]
  wy_orth := by ext i j; simp [canonicalBasisW, canonicalBasisY, Matrix.mul_apply]
  complete := by
    ext ((i | i) | i) ((j | j) | j) <;>
      simp [canonicalBasisV, canonicalBasisW, canonicalBasisY, Matrix.mul_apply,
        Matrix.one_apply, eq_comm]

/-- Projected matrix block `G_{ab} = Aᴴ * G * B`. -/
noncomputable def projBlock {aAct bAct : Type*} [Fintype nAct]
    (A : Matrix nAct aAct ℂ) (B : Matrix nAct bAct ℂ) (G : Matrix nAct nAct ℂ) :
    Matrix aAct bAct ℂ :=
  Aᴴ * G * B

/-- Definitional unfolding lemma for `projBlock`. -/
theorem projBlock_def {aAct bAct : Type*} [Fintype nAct]
    (A : Matrix nAct aAct ℂ) (B : Matrix nAct bAct ℂ) (G : Matrix nAct nAct ℂ) :
    projBlock A B G = Aᴴ * G * B := by
  unfold projBlock; rfl

/-- Schur-complement block `Gbar_{ab} = G_{ab} - G_{ay} G_{yy}⁻¹ G_{yb}`. -/
noncomputable def schurBlock [Fintype nAct] [Fintype yAct] [DecidableEq yAct]
    (G : Matrix nAct nAct ℂ) (A B : Matrix nAct ρAct ℂ) (Y : Matrix nAct yAct ℂ) :
    Matrix ρAct ρAct ℂ :=
  projBlock A B G - projBlock A Y G * (projBlock Y Y G)⁻¹ * projBlock Y B G

/-- Definitional unfolding lemma for `schurBlock`. -/
theorem schurBlock_def [Fintype nAct] [Fintype yAct] [DecidableEq yAct]
    (G : Matrix nAct nAct ℂ) (A B : Matrix nAct ρAct ℂ) (Y : Matrix nAct yAct ℂ) :
    schurBlock G A B Y =
      projBlock A B G - projBlock A Y G * (projBlock Y Y G)⁻¹ * projBlock Y B G := by
  unfold schurBlock; rfl

/-- When `yAct` is empty, `schurBlock G A B Y` collapses to `projBlock A B G`. -/
@[simp]
theorem schurBlock_of_isEmpty [Fintype nAct] [Fintype yAct] [DecidableEq yAct] [IsEmpty yAct]
    (G : Matrix nAct nAct ℂ) (A B : Matrix nAct ρAct ℂ) (Y : Matrix nAct yAct ℂ) :
    schurBlock G A B Y = projBlock A B G := by
  rw [schurBlock_def]
  have hzero : projBlock A Y G * (projBlock Y Y G)⁻¹ * projBlock Y B G = 0 := by
    ext i j; simp [Matrix.mul_apply]
  rw [hzero, sub_zero]

/-- Reduced `2ρ × 2ρ` active-channel transfer matrix `M_n(E)`. -/
noncomputable def reducedTransfer [Fintype nAct] [Fintype ρAct] [Fintype yAct]
    [DecidableEq ρAct] [DecidableEq yAct]
    (V W : Matrix nAct ρAct ℂ) (Y : Matrix nAct yAct ℂ)
    (G : Matrix nAct nAct ℂ) (XL XR : Matrix ρAct ρAct ℂ) :
    Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ :=
  let Gvv := schurBlock G V V Y
  let Gvw := schurBlock G V W Y
  let Gwv := schurBlock G W V Y
  let Gww := schurBlock G W W Y
  fromBlocks (XL⁻¹ * (Gvw - Gvv * Gwv⁻¹ * Gww)) (XL⁻¹ * Gvv * Gwv⁻¹ * XR)
    (-(Gwv⁻¹ * Gww)) (Gwv⁻¹ * XR)

/-- Definitional unfolding lemma for `reducedTransfer`. -/
theorem reducedTransfer_def [Fintype nAct] [Fintype ρAct] [Fintype yAct]
    [DecidableEq ρAct] [DecidableEq yAct]
    (V W : Matrix nAct ρAct ℂ) (Y : Matrix nAct yAct ℂ)
    (G : Matrix nAct nAct ℂ) (XL XR : Matrix ρAct ρAct ℂ) :
    reducedTransfer V W Y G XL XR =
      fromBlocks
        (XL⁻¹ * (schurBlock G V W Y -
          schurBlock G V V Y * (schurBlock G W V Y)⁻¹ * schurBlock G W W Y))
        (XL⁻¹ * schurBlock G V V Y * (schurBlock G W V Y)⁻¹ * XR)
        (-((schurBlock G W V Y)⁻¹ * schurBlock G W W Y))
        ((schurBlock G W V Y)⁻¹ * XR) := by
  unfold reducedTransfer; rfl

private theorem isUnit_mulVec_eq_iff [Fintype ρAct] [DecidableEq ρAct]
    {A : Matrix ρAct ρAct ℂ} (hA : IsUnit A) (x y : ρAct → ℂ) :
    A *ᵥ x = y ↔ x = A⁻¹ *ᵥ y := by
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  exact ⟨fun h => by rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec],
    fun h => by rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]⟩

private theorem isUnit_mulVec_add_eq_iff [Fintype ρAct] [DecidableEq ρAct]
    {A : Matrix ρAct ρAct ℂ} (hA : IsUnit A) (x r s : ρAct → ℂ) :
    A *ᵥ x + r = s ↔ x = -(A⁻¹ *ᵥ r) + A⁻¹ *ᵥ s := by
  have h1 : A *ᵥ x + r = s ↔ A *ᵥ x = -r + s :=
    ⟨fun h => by rw [← h]; abel, fun h => by rw [h]; abel⟩
  rw [h1, isUnit_mulVec_eq_iff hA, Matrix.mulVec_add, Matrix.mulVec_neg]

private theorem schur_mulVec_elim [Fintype nAct] [Fintype ρAct] [Fintype yAct] [DecidableEq yAct]
    (G : Matrix nAct nAct ℂ) (A V W : Matrix nAct ρAct ℂ) (Y : Matrix nAct yAct ℂ)
    (α β : ρAct → ℂ) :
    projBlock A V G *ᵥ α + projBlock A W G *ᵥ β +
        projBlock A Y G *ᵥ (-(projBlock Y Y G)⁻¹ *ᵥ (projBlock Y V G *ᵥ α + projBlock Y W G *ᵥ β)) =
      schurBlock G A V Y *ᵥ α + schurBlock G A W Y *ᵥ β := by
  rw [Matrix.neg_mulVec, Matrix.mulVec_neg]
  simp only [schurBlock_def, Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]
  abel

private theorem matrix_inv_neg [Fintype ρAct] [DecidableEq ρAct] (A : Matrix ρAct ρAct ℂ) :
    (-A)⁻¹ = -A⁻¹ := by
  by_cases h : IsUnit A
  · exact Matrix.inv_eq_right_inv
      (by rw [neg_mul_neg, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp h)])
  · have hneg : ¬IsUnit (-A) := fun hn => h (by simpa using hn.neg)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ (mt (Matrix.isUnit_iff_isUnit_det (-A)).mpr hneg),
      Matrix.nonsing_inv_apply_not_isUnit _ (mt (Matrix.isUnit_iff_isUnit_det A).mpr h), neg_zero]

section ActiveDecompProps

variable [Fintype nAct] [Fintype ρAct] [Fintype yAct]
  [DecidableEq nAct] [DecidableEq ρAct] [DecidableEq yAct]

/-- Derived orthogonality `Wᴴ * V = 0`. -/
theorem ActiveChannelDecomp.wv_orth {V W : Matrix nAct ρAct ℂ} {Y : Matrix nAct yAct ℂ}
    (h : ActiveChannelDecomp V W Y) : Wᴴ * V = 0 := by
  simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose h.vw_orth

/-- Derived orthogonality `Yᴴ * V = 0`. -/
theorem ActiveChannelDecomp.yv_orth {V W : Matrix nAct ρAct ℂ} {Y : Matrix nAct yAct ℂ}
    (h : ActiveChannelDecomp V W Y) : Yᴴ * V = 0 := by
  simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose h.vy_orth

/-- Derived orthogonality `Yᴴ * W = 0`. -/
theorem ActiveChannelDecomp.yw_orth {V W : Matrix nAct ρAct ℂ} {Y : Matrix nAct yAct ℂ}
    (h : ActiveChannelDecomp V W Y) : Yᴴ * W = 0 := by
  simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose h.wy_orth

/-- Uniqueness of coefficients in `Ψ = V α + W β + Y ζ`. -/
theorem expand_superstate_unique {V W : Matrix nAct ρAct ℂ} {Y : Matrix nAct yAct ℂ}
    (h : ActiveChannelDecomp V W Y) {α₁ α₂ β₁ β₂ : ρAct → ℂ} {ζ₁ ζ₂ : yAct → ℂ}
    (heq : V *ᵥ α₁ + W *ᵥ β₁ + Y *ᵥ ζ₁ = V *ᵥ α₂ + W *ᵥ β₂ + Y *ᵥ ζ₂) :
    α₁ = α₂ ∧ β₁ = β₂ ∧ ζ₁ = ζ₂ := by
  have hV := congrArg (Vᴴ *ᵥ ·) heq
  have hW := congrArg (Wᴴ *ᵥ ·) heq
  have hY := congrArg (Yᴴ *ᵥ ·) heq
  simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, h.v_orth, h.w_orth, h.y_orth,
    h.vw_orth, h.vy_orth, h.wy_orth, h.wv_orth, h.yv_orth, h.yw_orth,
    Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, zero_add] at hV hW hY
  exact ⟨hV, hW, hY⟩

/-- Active-channel reduction of the left-hopping term `J_L Ψ = V X_L β`. -/
theorem JL_mulVec_decomp {V W : Matrix nAct ρAct ℂ} {Y : Matrix nAct yAct ℂ}
    (h : ActiveChannelDecomp V W Y) {JL : Matrix nAct nAct ℂ} {XL : Matrix ρAct ρAct ℂ}
    (hJL : JL = V * XL * Wᴴ) (α β : ρAct → ℂ) (ζ : yAct → ℂ) :
    JL *ᵥ (V *ᵥ α + W *ᵥ β + Y *ᵥ ζ) = V *ᵥ (XL *ᵥ β) := by
  rw [hJL, Matrix.mulVec_add, Matrix.mulVec_add]
  simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec, h.wv_orth, h.w_orth, h.wy_orth,
    Matrix.mul_zero, Matrix.mul_one, Matrix.zero_mulVec, zero_add, add_zero]

/-- Active-channel reduction of the right-hopping term `J_R Ψ = W X_R α`. -/
theorem JR_mulVec_decomp {V W : Matrix nAct ρAct ℂ} {Y : Matrix nAct yAct ℂ}
    (h : ActiveChannelDecomp V W Y) {JR : Matrix nAct nAct ℂ} {XR : Matrix ρAct ρAct ℂ}
    (hJR : JR = W * XR * Vᴴ) (α β : ρAct → ℂ) (ζ : yAct → ℂ) :
    JR *ᵥ (V *ᵥ α + W *ᵥ β + Y *ᵥ ζ) = W *ᵥ (XR *ᵥ α) := by
  rw [hJR, Matrix.mulVec_add, Matrix.mulVec_add]
  simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec, h.v_orth, h.vw_orth, h.vy_orth,
    Matrix.mul_zero, Matrix.mul_one, Matrix.zero_mulVec, add_zero]

/-- Projected equations on `V`, `W`, and `Y` equivalent to the supercell recursion. -/
theorem activeChannel_recursion_iff_proj {V W : Matrix nAct ρAct ℂ} {Y : Matrix nAct yAct ℂ}
    (h : ActiveChannelDecomp V W Y) {G JL JR : Matrix nAct nAct ℂ} {XL XR : Matrix ρAct ρAct ℂ}
    (hJL : JL = V * XL * Wᴴ) (hJR : JR = W * XR * Vᴴ)
    (αprev βprev : ρAct → ℂ) (ζprev : yAct → ℂ)
    (αcurr βcurr : ρAct → ℂ) (ζcurr : yAct → ℂ)
    (αnext βnext : ρAct → ℂ) (ζnext : yAct → ℂ) :
    G *ᵥ (V *ᵥ αcurr + W *ᵥ βcurr + Y *ᵥ ζcurr) =
        JR *ᵥ (V *ᵥ αprev + W *ᵥ βprev + Y *ᵥ ζprev) +
          JL *ᵥ (V *ᵥ αnext + W *ᵥ βnext + Y *ᵥ ζnext) ↔
      (projBlock V V G *ᵥ αcurr + projBlock V W G *ᵥ βcurr + projBlock V Y G *ᵥ ζcurr =
          XL *ᵥ βnext) ∧
        (projBlock W V G *ᵥ αcurr + projBlock W W G *ᵥ βcurr + projBlock W Y G *ᵥ ζcurr =
          XR *ᵥ αprev) ∧
        (projBlock Y V G *ᵥ αcurr + projBlock Y W G *ᵥ βcurr + projBlock Y Y G *ᵥ ζcurr = 0) := by
  rw [JR_mulVec_decomp h hJR αprev βprev ζprev, JL_mulVec_decomp h hJL αnext βnext ζnext]
  let lhs := G *ᵥ (V *ᵥ αcurr + W *ᵥ βcurr + Y *ᵥ ζcurr)
  let rhs := W *ᵥ (XR *ᵥ αprev) + V *ᵥ (XL *ᵥ βnext)
  have hVL : Vᴴ *ᵥ lhs = projBlock V V G *ᵥ αcurr + projBlock V W G *ᵥ βcurr +
      projBlock V Y G *ᵥ ζcurr := by
    simp only [lhs, Matrix.mulVec_add, Matrix.mulVec_mulVec, projBlock_def, Matrix.mul_assoc]
  have hWL : Wᴴ *ᵥ lhs = projBlock W V G *ᵥ αcurr + projBlock W W G *ᵥ βcurr +
      projBlock W Y G *ᵥ ζcurr := by
    simp only [lhs, Matrix.mulVec_add, Matrix.mulVec_mulVec, projBlock_def, Matrix.mul_assoc]
  have hYL : Yᴴ *ᵥ lhs = projBlock Y V G *ᵥ αcurr + projBlock Y W G *ᵥ βcurr +
      projBlock Y Y G *ᵥ ζcurr := by
    simp only [lhs, Matrix.mulVec_add, Matrix.mulVec_mulVec, projBlock_def, Matrix.mul_assoc]
  have hVR : Vᴴ *ᵥ rhs = XL *ᵥ βnext := by
    simp only [rhs, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h.v_orth,
      h.vw_orth, Matrix.zero_mul, Matrix.one_mul, Matrix.zero_mulVec, zero_add]
  have hWR : Wᴴ *ᵥ rhs = XR *ᵥ αprev := by
    simp only [rhs, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h.w_orth,
      h.wv_orth, Matrix.zero_mul, Matrix.one_mul, Matrix.zero_mulVec, add_zero]
  have hYR : Yᴴ *ᵥ rhs = 0 := by
    simp only [rhs, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h.yw_orth,
      h.yv_orth, Matrix.zero_mul, Matrix.zero_mulVec, add_zero]
  constructor
  · intro heq
    exact ⟨hVL.symm.trans ((congrArg (Vᴴ *ᵥ ·) heq).trans hVR),
      hWL.symm.trans ((congrArg (Wᴴ *ᵥ ·) heq).trans hWR),
      hYL.symm.trans ((congrArg (Yᴴ *ᵥ ·) heq).trans hYR)⟩
  · rintro ⟨hV, hW, hY⟩
    calc lhs = (V * Vᴴ + W * Wᴴ + Y * Yᴴ) *ᵥ lhs := by rw [h.complete, Matrix.one_mulVec]
      _ = V *ᵥ (Vᴴ *ᵥ lhs) + W *ᵥ (Wᴴ *ᵥ lhs) + Y *ᵥ (Yᴴ *ᵥ lhs) := by
          simp only [Matrix.add_mulVec, Matrix.mulVec_mulVec]
      _ = V *ᵥ (Vᴴ *ᵥ rhs) + W *ᵥ (Wᴴ *ᵥ rhs) + Y *ᵥ (Yᴴ *ᵥ rhs) := by
          rw [hVL, hWL, hYL, hV, hW, hY, hVR, hWR, hYR]
      _ = (V * Vᴴ + W * Wᴴ + Y * Yᴴ) *ᵥ rhs := by
          simp only [Matrix.add_mulVec, Matrix.mulVec_mulVec]
      _ = rhs := by rw [h.complete, Matrix.one_mulVec]

/-- Main Schur-complement equivalence between the supercell recursion on `ℂ^nAct` and the
`2ρ × 2ρ` reduced active-channel transfer equation `Φ_{n+1} = M_n(E) Φ_n`, eliminating the
inactive amplitude `ζ_n = -G_{yy}⁻¹ (G_{yv} α_n + G_{yw} β_n)`. -/
theorem activeChannel_recursion_iff_reducedTransfer
    {V W : Matrix nAct ρAct ℂ} {Y : Matrix nAct yAct ℂ} (h : ActiveChannelDecomp V W Y)
    {G JL JR : Matrix nAct nAct ℂ} {XL XR : Matrix ρAct ρAct ℂ}
    (hJL : JL = V * XL * Wᴴ) (hJR : JR = W * XR * Vᴴ)
    (hGyy : IsUnit (projBlock Y Y G)) (hGbar : IsUnit (schurBlock G W V Y)) (hXL : IsUnit XL)
    (αprev βprev : ρAct → ℂ) (ζprev : yAct → ℂ)
    (αcurr βcurr : ρAct → ℂ) (ζcurr : yAct → ℂ)
    (αnext βnext : ρAct → ℂ) (ζnext : yAct → ℂ) :
    G *ᵥ (V *ᵥ αcurr + W *ᵥ βcurr + Y *ᵥ ζcurr) =
        JR *ᵥ (V *ᵥ αprev + W *ᵥ βprev + Y *ᵥ ζprev) +
          JL *ᵥ (V *ᵥ αnext + W *ᵥ βnext + Y *ᵥ ζnext) ↔
      ζcurr = -(projBlock Y Y G)⁻¹ *ᵥ
          (projBlock Y V G *ᵥ αcurr + projBlock Y W G *ᵥ βcurr) ∧
        Sum.elim βnext αcurr = reducedTransfer V W Y G XL XR *ᵥ Sum.elim βcurr αprev := by
  rw [activeChannel_recursion_iff_proj h hJL hJR]
  have hζ : projBlock Y V G *ᵥ αcurr + projBlock Y W G *ᵥ βcurr + projBlock Y Y G *ᵥ ζcurr = 0 ↔
      ζcurr = -(projBlock Y Y G)⁻¹ *ᵥ
        (projBlock Y V G *ᵥ αcurr + projBlock Y W G *ᵥ βcurr) := by
    rw [add_comm, isUnit_mulVec_add_eq_iff hGyy, Matrix.mulVec_zero, add_zero, Matrix.neg_mulVec]
  let Gvv := schurBlock G V V Y; let Gvw := schurBlock G V W Y
  let Gwv := schurBlock G W V Y; let Gww := schurBlock G W W Y
  have hWred : Gwv *ᵥ αcurr + Gww *ᵥ βcurr = XR *ᵥ αprev ↔
      αcurr = -(Gwv⁻¹ * Gww) *ᵥ βcurr + (Gwv⁻¹ * XR) *ᵥ αprev := by
    rw [isUnit_mulVec_add_eq_iff hGbar, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.neg_mulVec]
  have hmul : reducedTransfer V W Y G XL XR *ᵥ Sum.elim βcurr αprev =
      Sum.elim ((XL⁻¹ * (Gvw - Gvv * Gwv⁻¹ * Gww)) *ᵥ βcurr + (XL⁻¹ * Gvv * Gwv⁻¹ * XR) *ᵥ αprev)
        (-(Gwv⁻¹ * Gww) *ᵥ βcurr + (Gwv⁻¹ * XR) *ᵥ αprev) := by
    rw [reducedTransfer_def, fromBlocks_mulVec]; simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    rfl
  have hsub : XL⁻¹ *ᵥ (Gvv *ᵥ (-(Gwv⁻¹ * Gww) *ᵥ βcurr + (Gwv⁻¹ * XR) *ᵥ αprev) + Gvw *ᵥ βcurr) =
      (XL⁻¹ * (Gvw - Gvv * Gwv⁻¹ * Gww)) *ᵥ βcurr + (XL⁻¹ * Gvv * Gwv⁻¹ * XR) *ᵥ αprev := by
    simp only [Matrix.mulVec_add, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_sub, Matrix.sub_mulVec, Matrix.mul_assoc]
    abel
  have htr : (Gvv *ᵥ αcurr + Gvw *ᵥ βcurr = XL *ᵥ βnext ∧
        Gwv *ᵥ αcurr + Gww *ᵥ βcurr = XR *ᵥ αprev) ↔
      Sum.elim βnext αcurr = reducedTransfer V W Y G XL XR *ᵥ Sum.elim βcurr αprev := by
    rw [hmul, sum_elim_eq_iff]
    refine ⟨fun ⟨hV', hW'⟩ => ?_, fun ⟨hβ, hα⟩ => ?_⟩
    · have hα := hWred.mp hW'
      have hβ := (isUnit_mulVec_eq_iff hXL _ _).mp hV'.symm
      rw [hα, hsub] at hβ; exact ⟨hβ, hα⟩
    · exact ⟨((isUnit_mulVec_eq_iff hXL _ _).mpr (by rwa [hα, hsub])).symm, hWred.mpr hα⟩
  constructor
  · rintro ⟨hV, hW, hY⟩
    have hζeq := hζ.mp hY
    exact ⟨hζeq, htr.mp ⟨(schur_mulVec_elim G V V W Y αcurr βcurr).symm.trans (by rw [← hζeq, hV]),
      (schur_mulVec_elim G W V W Y αcurr βcurr).symm.trans (by rw [← hζeq, hW])⟩⟩
  · rintro ⟨hζeq, htr'⟩
    obtain ⟨hV', hW'⟩ := htr.mpr htr'
    exact ⟨(by rw [hζeq, ← hV']; exact schur_mulVec_elim G V V W Y αcurr βcurr),
      (by rw [hζeq, ← hW']; exact schur_mulVec_elim G W V W Y αcurr βcurr), hζ.mpr hζeq⟩

/-- If `V * Vᴴ + W * Wᴴ = 1` in an `ActiveChannelDecomp`, then `yAct` is empty. -/
theorem isEmpty_of_active_complete {V W : Matrix nAct ρAct ℂ} {Y : Matrix nAct yAct ℂ}
    (h : ActiveChannelDecomp V W Y) (hVW : V * Vᴴ + W * Wᴴ = 1) : IsEmpty yAct := by
  have hYYH : Y * Yᴴ = 0 :=
    add_left_cancel (by simpa [hVW, add_zero] using h.complete :
      (1 : Matrix nAct nAct ℂ) + Y * Yᴴ = 1 + 0)
  have h1 : (1 : Matrix yAct yAct ℂ) = 0 := by
    calc (1 : Matrix yAct yAct ℂ) = (Yᴴ * Y) * (Yᴴ * Y) := by rw [h.y_orth, Matrix.mul_one]
      _ = Yᴴ * (Y * Yᴴ) * Y := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hYYH, Matrix.mul_zero, Matrix.zero_mul]
  exact ⟨fun y => by have h01 := congrFun (congrFun h1 y) y; simp at h01⟩

/-- No-inactive specialization of `reducedTransfer` when `G = E • 1 - K` and `yAct` is empty. -/
theorem reducedTransfer_noInactive_eq [IsEmpty yAct]
    {V W : Matrix nAct ρAct ℂ} {Y : Matrix nAct yAct ℂ}
    (h : ActiveChannelDecomp V W Y) (E : ℂ) (K : Matrix nAct nAct ℂ)
    (XL XR : Matrix ρAct ρAct ℂ) :
    reducedTransfer V W Y (E • 1 - K) XL XR =
      let Gvv := projBlock V V (E • 1 - K)
      let Gww := projBlock W W (E • 1 - K)
      let Kvw := projBlock V W K
      let Kwv := projBlock W V K
      fromBlocks (XL⁻¹ * (Gvv * Kwv⁻¹ * Gww - Kvw)) (-(XL⁻¹ * Gvv * Kwv⁻¹ * XR))
        (Kwv⁻¹ * Gww) (-(Kwv⁻¹ * XR)) := by
  have hGvw : projBlock V W (E • 1 - K) = -projBlock V W K := by
    simp only [projBlock_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, h.vw_orth, smul_zero, zero_sub]
  have hGwv : projBlock W V (E • 1 - K) = -projBlock W V K := by
    simp only [projBlock_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, h.wv_orth, smul_zero, zero_sub]
  rw [reducedTransfer_def]
  simp only [schurBlock_of_isEmpty, hGvw, hGwv, matrix_inv_neg, Matrix.mul_neg, Matrix.neg_mul,
    neg_neg, sub_neg_eq_add]
  congr 1; rw [add_comm, ← sub_eq_add_neg]

end ActiveDecompProps

end ActiveChannel

/-! ### Wide-band leads, modal basis `Q`, and scattering matrix -/

section WideBandAndModal

/-- One-site transfer matrix of a featureless wide-band lead: `fromBlocks 0 (-1) 1 0`. -/
noncomputable def wideBandOneSiteLead (ρAct : Type*) [DecidableEq ρAct] :
    Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ :=
  fromBlocks 0 (-1) 1 0

/-- Definitional unfolding lemma for `wideBandOneSiteLead`. -/
theorem wideBandOneSiteLead_def (ρAct : Type*) [DecidableEq ρAct] :
    wideBandOneSiteLead ρAct = fromBlocks 0 (-1) 1 0 := by
  unfold wideBandOneSiteLead; rfl

/-- Propagating-wave basis transformation matrix `Q = [[i I, I], [I, i I]]`. -/
noncomputable def modalBasisQ (ρAct : Type*) [DecidableEq ρAct] :
    Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ :=
  fromBlocks (I • 1) 1 1 (I • 1)

/-- Explicit inverse `Q⁻¹ = (1 / 2) • [[-i I, I], [I, -i I]]`. -/
noncomputable def modalBasisQInv (ρAct : Type*) [DecidableEq ρAct] :
    Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ :=
  ((1 / 2 : ℂ)) • fromBlocks ((-I) • 1) 1 1 ((-I) • 1)

/-- Definitional unfolding lemma for `modalBasisQ`. -/
theorem modalBasisQ_def (ρAct : Type*) [DecidableEq ρAct] :
    modalBasisQ ρAct = fromBlocks (I • 1) 1 1 (I • 1) := by
  unfold modalBasisQ; rfl

/-- Definitional unfolding lemma for `modalBasisQInv`. -/
theorem modalBasisQInv_def (ρAct : Type*) [DecidableEq ρAct] :
    modalBasisQInv ρAct = ((1 / 2 : ℂ)) • fromBlocks ((-I) • 1) 1 1 ((-I) • 1) := by
  unfold modalBasisQInv; rfl

section WideBandFintype

variable {ρAct : Type*} [Fintype ρAct] [DecidableEq ρAct]

/-- Equivalence between wide-band Schur blocks `(0, 0, -w I, -w I)` and conventional wide-band
parameters `(E I, E I, w I, w I)` when `yAct` is empty. -/
theorem wideBand_noInactive_blocks_iff {nAct yAct : Type*}
    [Fintype nAct] [Fintype yAct] [DecidableEq nAct] [DecidableEq yAct] [IsEmpty yAct]
    {V W : Matrix nAct ρAct ℂ} {Y : Matrix nAct yAct ℂ}
    (h : ActiveChannelDecomp V W Y) (E w : ℂ) (K : Matrix nAct nAct ℂ) :
    (schurBlock (E • 1 - K) V V Y = 0 ∧ schurBlock (E • 1 - K) W W Y = 0 ∧
        schurBlock (E • 1 - K) V W Y = -(w • 1) ∧ schurBlock (E • 1 - K) W V Y = -(w • 1)) ↔
      (projBlock V V K = E • 1 ∧ projBlock W W K = E • 1 ∧
        projBlock V W K = w • 1 ∧ projBlock W V K = w • 1) := by
  have hvv : projBlock V V (E • 1 - K) = E • 1 - projBlock V V K := by
    simp only [projBlock_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, h.v_orth]
  have hww : projBlock W W (E • 1 - K) = E • 1 - projBlock W W K := by
    simp only [projBlock_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, h.w_orth]
  have hvw : projBlock V W (E • 1 - K) = -projBlock V W K := by
    simp only [projBlock_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, h.vw_orth, smul_zero, zero_sub]
  have hwv : projBlock W V (E • 1 - K) = -projBlock W V K := by
    simp only [projBlock_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, h.wv_orth, smul_zero, zero_sub]
  simp only [schurBlock_of_isEmpty, hvv, hww, hvw, hwv, neg_inj]
  have hsub : ∀ A : Matrix ρAct ρAct ℂ, E • 1 - A = 0 ↔ A = E • 1 :=
    fun A => by rw [sub_eq_zero, eq_comm]
  rw [hsub, hsub]

/-- Specialization of `reducedTransfer` to wide-band lead parameters equals `-1` and
`wideBandOneSiteLead ρAct ^ 2`. -/
theorem reducedTransfer_wideBand_eq {nAct yAct : Type*}
    [Fintype nAct] [Fintype yAct] [DecidableEq yAct]
    (V W : Matrix nAct ρAct ℂ) (Y : Matrix nAct yAct ℂ) (G : Matrix nAct nAct ℂ)
    {w : ℂ} (hw : w ≠ 0)
    (hvv : schurBlock G V V Y = 0) (hww : schurBlock G W W Y = 0)
    (hvw : schurBlock G V W Y = -(w • 1)) (hwv : schurBlock G W V Y = -(w • 1)) :
    reducedTransfer V W Y G (w • 1) (w • 1) = wideBandOneSiteLead ρAct ^ 2 ∧
      reducedTransfer V W Y G (w • 1) (w • 1) = -1 := by
  have hsq : wideBandOneSiteLead ρAct ^ 2 = -1 := by
    rw [wideBandOneSiteLead_def, sq, fromBlocks_multiply]; simp [← fromBlocks_one, fromBlocks_neg]
  have hinv_w : (w • (1 : Matrix ρAct ρAct ℂ))⁻¹ = w⁻¹ • 1 := Matrix.inv_eq_right_inv
    (by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hw,
      one_smul])
  have hinv_nw : (-(w • (1 : Matrix ρAct ρAct ℂ)))⁻¹ = -(w⁻¹ • 1) := by rw [matrix_inv_neg, hinv_w]
  have hred : reducedTransfer V W Y G (w • 1) (w • 1) = -1 := by
    rw [reducedTransfer_def, hvv, hww, hvw, hwv, hinv_w, hinv_nw]
    simp only [Matrix.zero_mul, Matrix.mul_zero, sub_zero, neg_zero, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_zero, smul_neg,
      smul_smul, mul_inv_cancel₀ hw, one_smul, ← fromBlocks_one, fromBlocks_neg]
  exact ⟨hred.trans hsq.symm, hred⟩

/-- Right inverse identity `Q * Q⁻¹ = 1`. -/
@[simp]
theorem modalBasisQ_mul_modalBasisQInv : modalBasisQ ρAct * modalBasisQInv ρAct = 1 := by
  rw [modalBasisQ_def, modalBasisQInv_def, Matrix.mul_smul, fromBlocks_multiply, ← fromBlocks_one]
  ext (i | i) (j | j) <;> simp [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply] <;>
    by_cases hij : i = j <;> simp [hij] <;> norm_num

/-- Left inverse identity `Q⁻¹ * Q = 1`. -/
@[simp]
theorem modalBasisQInv_mul_modalBasisQ : modalBasisQInv ρAct * modalBasisQ ρAct = 1 := by
  rw [modalBasisQ_def, modalBasisQInv_def, Matrix.smul_mul, fromBlocks_multiply, ← fromBlocks_one]
  ext (i | i) (j | j) <;> simp [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply] <;>
    by_cases hij : i = j <;> simp [hij] <;> norm_num

/-- The matrix inverse of `modalBasisQ` is `modalBasisQInv`. -/
@[simp]
theorem modalBasisQ_inv : (modalBasisQ ρAct)⁻¹ = modalBasisQInv ρAct :=
  Matrix.inv_eq_right_inv modalBasisQ_mul_modalBasisQInv

/-- Diagonalization `Q⁻¹ M₁^WB Q = diag(i I_ρ, -i I_ρ)` of the 1-site wide-band step. -/
theorem modalBasisQInv_mul_wideBandOneSiteLead_mul_Q :
    modalBasisQInv ρAct * wideBandOneSiteLead ρAct * modalBasisQ ρAct =
      fromBlocks (I • 1) 0 0 ((-I) • 1) := by
  rw [modalBasisQInv_def, wideBandOneSiteLead_def, modalBasisQ_def, Matrix.smul_mul,
    Matrix.smul_mul, fromBlocks_multiply, fromBlocks_multiply]
  ext (i | i) (j | j) <;> simp [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply] <;>
    by_cases hij : i = j <;> simp [hij] <;> ring

private theorem smul_one_pow (c : ℂ) (N : ℕ) :
    (c • (1 : Matrix ρAct ρAct ℂ)) ^ N = (c ^ N) • (1 : Matrix ρAct ρAct ℂ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← pow_succ]

/-- `N`-step wide-band reference propagation in the modal basis:
`Q⁻¹ (M₁^WB)^N Q = diag(τ₀ I_ρ, τ₀⁻¹ I_ρ)` where `τ₀ = i^N`. -/
theorem modalBasisQInv_mul_wideBandOneSiteLead_pow_mul_Q (N : ℕ) :
    modalBasisQInv ρAct * wideBandOneSiteLead ρAct ^ N * modalBasisQ ρAct =
      fromBlocks ((I ^ N) • 1) 0 0 (((I ^ N)⁻¹) • 1) := by
  have hconj : modalBasisQInv ρAct * wideBandOneSiteLead ρAct ^ N * modalBasisQ ρAct =
      (modalBasisQInv ρAct * wideBandOneSiteLead ρAct * modalBasisQ ρAct) ^ N := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (modalBasisQ ρAct), modalBasisQ_mul_modalBasisQInv, Matrix.one_mul]
  rw [hconj, modalBasisQInv_mul_wideBandOneSiteLead_mul_Q, fromBlocks_diagonal_pow,
    smul_one_pow, smul_one_pow, show (-I : ℂ) = I⁻¹ by simp, inv_pow]

/-- Propagating-wave transfer matrix `ℳ = Q⁻¹ M Q`. -/
noncomputable def modalTransfer (M : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ :=
  modalBasisQInv ρAct * M * modalBasisQ ρAct

/-- Definitional unfolding lemma for `modalTransfer`. -/
theorem modalTransfer_def (M : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    modalTransfer M = modalBasisQInv ρAct * M * modalBasisQ ρAct := by
  unfold modalTransfer; rfl

end WideBandFintype

/-- `modalBasisQ` is invertible for every `ρAct`. -/
theorem isUnit_modalBasisQ (ρAct : Type*) [Fintype ρAct] [DecidableEq ρAct] :
    IsUnit (modalBasisQ ρAct) :=
  isUnit_iff_exists_inv.mpr ⟨modalBasisQInv ρAct, modalBasisQ_mul_modalBasisQInv⟩

end WideBandAndModal

section ModalBlocks

variable {ρAct : Type*}

/-- Top-left block `ℳ₁₁` of a modal transfer matrix. -/
noncomputable def modalBlock₁₁ (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) : Matrix ρAct ρAct ℂ :=
  ℳ.toBlocks₁₁

/-- Top-right block `ℳ₁₂` of a modal transfer matrix. -/
noncomputable def modalBlock₁₂ (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) : Matrix ρAct ρAct ℂ :=
  ℳ.toBlocks₁₂

/-- Bottom-left block `ℳ₂₁` of a modal transfer matrix. -/
noncomputable def modalBlock₂₁ (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) : Matrix ρAct ρAct ℂ :=
  ℳ.toBlocks₂₁

/-- Bottom-right block `ℳ₂₂` of a modal transfer matrix. -/
noncomputable def modalBlock₂₂ (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) : Matrix ρAct ρAct ℂ :=
  ℳ.toBlocks₂₂

/-- Unfolding lemma for `modalBlock₁₁`. -/
theorem modalBlock₁₁_def (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    modalBlock₁₁ ℳ = ℳ.toBlocks₁₁ := by unfold modalBlock₁₁; rfl

/-- Unfolding lemma for `modalBlock₁₂`. -/
theorem modalBlock₁₂_def (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    modalBlock₁₂ ℳ = ℳ.toBlocks₁₂ := by unfold modalBlock₁₂; rfl

/-- Unfolding lemma for `modalBlock₂₁`. -/
theorem modalBlock₂₁_def (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    modalBlock₂₁ ℳ = ℳ.toBlocks₂₁ := by unfold modalBlock₂₁; rfl

/-- Unfolding lemma for `modalBlock₂₂`. -/
theorem modalBlock₂₂_def (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    modalBlock₂₂ ℳ = ℳ.toBlocks₂₂ := by unfold modalBlock₂₂; rfl

end ModalBlocks

section ScatteringAndModalFormulas

variable {ρAct : Type*} [Fintype ρAct] [DecidableEq ρAct]

/-- Block expansion `ℳ = Q⁻¹ M Q` in terms of `M₁₁, M₁₂, M₂₁, M₂₂`. -/
theorem modalTransfer_fromBlocks (M : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    modalTransfer M =
      ((1 / 2 : ℂ)) • fromBlocks
        (M.toBlocks₁₁ + M.toBlocks₂₂ - I • M.toBlocks₁₂ + I • M.toBlocks₂₁)
        (-I • M.toBlocks₁₁ + M.toBlocks₁₂ + M.toBlocks₂₁ + I • M.toBlocks₂₂)
        (I • M.toBlocks₁₁ + M.toBlocks₁₂ + M.toBlocks₂₁ - I • M.toBlocks₂₂)
        (M.toBlocks₁₁ + M.toBlocks₂₂ + I • M.toBlocks₁₂ - I • M.toBlocks₂₁) := by
  rw [modalTransfer_def, modalBasisQInv_def, modalBasisQ_def]
  nth_rw 1 [← Matrix.fromBlocks_toBlocks M]
  rw [Matrix.smul_mul, fromBlocks_multiply, Matrix.smul_mul, fromBlocks_multiply]
  congr 1
  ext (i | i) (j | j)
  · simp only [neg_smul, neg_mul, Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm, mul_one,
      smul_add, smul_neg, fromBlocks_apply₁₁, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.sub_apply]
    ring_nf; simp only [Complex.I_sq]; ring
  · simp only [neg_smul, neg_mul, Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm, mul_one,
      smul_add, smul_neg, fromBlocks_apply₁₂, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring_nf; simp only [Complex.I_sq]; ring
  · simp only [neg_smul, neg_mul, Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm, mul_one,
      smul_add, smul_neg, fromBlocks_apply₂₁, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.sub_apply]
    ring_nf; simp only [Complex.I_sq]; ring
  · simp only [neg_smul, neg_mul, Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm, mul_one,
      smul_add, smul_neg, fromBlocks_apply₂₂, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.sub_apply]
    ring_nf; simp only [Complex.I_sq]; ring

/-- Explicit formula for `modalBlock₁₁ (modalTransfer M)`. -/
theorem modalBlock₁₁_modalTransfer (M : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    modalBlock₁₁ (modalTransfer M) =
      ((1 / 2 : ℂ)) • (M.toBlocks₁₁ + M.toBlocks₂₂ - I • M.toBlocks₁₂ + I • M.toBlocks₂₁) := by
  rw [modalBlock₁₁_def, modalTransfer_fromBlocks]; ext i j; rfl

/-- Explicit formula for `modalBlock₁₂ (modalTransfer M)`. -/
theorem modalBlock₁₂_modalTransfer (M : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    modalBlock₁₂ (modalTransfer M) =
      ((1 / 2 : ℂ)) • (-I • M.toBlocks₁₁ + M.toBlocks₁₂ + M.toBlocks₂₁ + I • M.toBlocks₂₂) := by
  rw [modalBlock₁₂_def, modalTransfer_fromBlocks]; ext i j; rfl

/-- Explicit formula for `modalBlock₂₁ (modalTransfer M)`. -/
theorem modalBlock₂₁_modalTransfer (M : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    modalBlock₂₁ (modalTransfer M) =
      ((1 / 2 : ℂ)) • (I • M.toBlocks₁₁ + M.toBlocks₁₂ + M.toBlocks₂₁ - I • M.toBlocks₂₂) := by
  rw [modalBlock₂₁_def, modalTransfer_fromBlocks]; ext i j; rfl

/-- Explicit formula for `modalBlock₂₂ (modalTransfer M)`. -/
theorem modalBlock₂₂_modalTransfer (M : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    modalBlock₂₂ (modalTransfer M) =
      ((1 / 2 : ℂ)) • (M.toBlocks₁₁ + M.toBlocks₂₂ + I • M.toBlocks₁₂ - I • M.toBlocks₂₁) := by
  rw [modalBlock₂₂_def, modalTransfer_fromBlocks]; ext i j; rfl

private theorem modalBasisQ_mul_modalTransfer_mul_QInv
    (M : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    modalBasisQ ρAct * modalTransfer M * modalBasisQInv ρAct = M := by
  calc modalBasisQ ρAct * modalTransfer M * modalBasisQInv ρAct
      = (modalBasisQ ρAct * modalBasisQInv ρAct) * M *
          (modalBasisQ ρAct * modalBasisQInv ρAct) := by
          rw [modalTransfer_def]; simp only [Matrix.mul_assoc]
    _ = M := by simp

/-- Inverse transformation `M = Q ℳ Q⁻¹` expanded in terms of `ℳ₁₁, ℳ₁₂, ℳ₂₁, ℳ₂₂`. -/
theorem eq_fromBlocks_of_modalTransfer (M : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    M =
      ((1 / 2 : ℂ)) • fromBlocks
        (modalBlock₁₁ (modalTransfer M) + modalBlock₂₂ (modalTransfer M) +
          I • modalBlock₁₂ (modalTransfer M) - I • modalBlock₂₁ (modalTransfer M))
        (I • modalBlock₁₁ (modalTransfer M) + modalBlock₁₂ (modalTransfer M) +
          modalBlock₂₁ (modalTransfer M) - I • modalBlock₂₂ (modalTransfer M))
        (-I • modalBlock₁₁ (modalTransfer M) + modalBlock₁₂ (modalTransfer M) +
          modalBlock₂₁ (modalTransfer M) + I • modalBlock₂₂ (modalTransfer M))
        (modalBlock₁₁ (modalTransfer M) + modalBlock₂₂ (modalTransfer M) -
          I • modalBlock₁₂ (modalTransfer M) + I • modalBlock₂₁ (modalTransfer M)) := by
  nth_rw 1 [← modalBasisQ_mul_modalTransfer_mul_QInv M]
  rw [modalBasisQ_def, modalBasisQInv_def]
  nth_rw 1 [← Matrix.fromBlocks_toBlocks (modalTransfer M)]
  rw [fromBlocks_multiply, Matrix.mul_smul, fromBlocks_multiply]
  congr 1
  simp only [modalBlock₁₁_def, modalBlock₁₂_def, modalBlock₂₁_def, modalBlock₂₂_def]
  ext (i | i) (j | j)
  · simp only [Algebra.smul_mul_assoc, one_mul, neg_smul, mul_neg, Algebra.mul_smul_comm, mul_one,
      smul_add, neg_add_rev, fromBlocks_apply₁₁, Matrix.add_apply, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
    ring_nf; simp only [Complex.I_sq]; ring
  · simp only [Algebra.smul_mul_assoc, one_mul, neg_smul, mul_neg, Algebra.mul_smul_comm, mul_one,
      smul_add, neg_add_rev, fromBlocks_apply₁₂, Matrix.add_apply, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
    ring_nf; simp only [Complex.I_sq]; ring
  · simp only [Algebra.smul_mul_assoc, one_mul, neg_smul, mul_neg, Algebra.mul_smul_comm, mul_one,
      smul_add, neg_add_rev, fromBlocks_apply₂₁, Matrix.add_apply, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring_nf; simp only [Complex.I_sq]; ring
  · simp only [Algebra.smul_mul_assoc, one_mul, neg_smul, mul_neg, Algebra.mul_smul_comm, mul_one,
      smul_add, neg_add_rev, fromBlocks_apply₂₂, Matrix.add_apply, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
    ring_nf; simp only [Complex.I_sq]; ring

/-- Explicit formula for `M₁₁` in terms of `ℳ = modalTransfer M`. -/
theorem toBlocks₁₁_eq_of_modalTransfer (M : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    M.toBlocks₁₁ =
      ((1 / 2 : ℂ)) • (modalBlock₁₁ (modalTransfer M) + modalBlock₂₂ (modalTransfer M) +
        I • modalBlock₁₂ (modalTransfer M) - I • modalBlock₂₁ (modalTransfer M)) := by
  nth_rw 1 [eq_fromBlocks_of_modalTransfer M]; ext i j; rfl

/-- `modalTransfer` commutes with matrix inversion. -/
theorem modalTransfer_inv (M : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    (modalTransfer M)⁻¹ = modalTransfer M⁻¹ := by
  by_cases hM : IsUnit M
  · have hdet := (Matrix.isUnit_iff_isUnit_det M).mp hM
    refine Matrix.inv_eq_right_inv ?_
    calc modalTransfer M * modalTransfer M⁻¹
        = modalBasisQInv ρAct * (M * ((modalBasisQ ρAct * modalBasisQInv ρAct) *
            (M⁻¹ * modalBasisQ ρAct))) := by
            rw [modalTransfer_def, modalTransfer_def]; simp only [Matrix.mul_assoc]
      _ = modalBasisQInv ρAct * ((M * M⁻¹) * modalBasisQ ρAct) := by
            rw [modalBasisQ_mul_modalBasisQInv, Matrix.one_mul, Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv M hdet, Matrix.one_mul, modalBasisQInv_mul_modalBasisQ]
  · have hM' : ¬IsUnit (modalTransfer M) := fun htr => hM <| by
      rw [← modalBasisQ_mul_modalTransfer_mul_QInv M]
      exact ((isUnit_modalBasisQ ρAct).mul htr).mul
        (isUnit_iff_exists_inv'.mpr ⟨modalBasisQ ρAct, modalBasisQ_mul_modalBasisQInv⟩)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ (mt (Matrix.isUnit_iff_isUnit_det M).mpr hM),
      Matrix.nonsing_inv_apply_not_isUnit _ (mt (Matrix.isUnit_iff_isUnit_det _).mpr hM'),
      modalTransfer_def, Matrix.mul_zero, Matrix.zero_mul]

/-- Left reflection matrix `r_L = -ℳ₂₂⁻¹ ℳ₂₁`. -/
noncomputable def rL (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) : Matrix ρAct ρAct ℂ :=
  -((modalBlock₂₂ ℳ)⁻¹ * modalBlock₂₁ ℳ)

/-- Left-to-right transmission matrix `t_{L→R} = ℳ₁₁ - ℳ₁₂ ℳ₂₂⁻¹ ℳ₂₁`. -/
noncomputable def tLR (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) : Matrix ρAct ρAct ℂ :=
  modalBlock₁₁ ℳ - modalBlock₁₂ ℳ * (modalBlock₂₂ ℳ)⁻¹ * modalBlock₂₁ ℳ

/-- Right reflection matrix `r_R = ℳ₁₂ ℳ₂₂⁻¹`. -/
noncomputable def rR (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) : Matrix ρAct ρAct ℂ :=
  modalBlock₁₂ ℳ * (modalBlock₂₂ ℳ)⁻¹

/-- Right-to-left transmission matrix `t_{R→L} = ℳ₂₂⁻¹`. -/
noncomputable def tRL (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) : Matrix ρAct ρAct ℂ :=
  (modalBlock₂₂ ℳ)⁻¹

/-- Definitional unfolding lemma for `rL`. -/
theorem rL_def (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    rL ℳ = -((modalBlock₂₂ ℳ)⁻¹ * modalBlock₂₁ ℳ) := by unfold rL; rfl

/-- Definitional unfolding lemma for `tLR`. -/
theorem tLR_def (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    tLR ℳ = modalBlock₁₁ ℳ - modalBlock₁₂ ℳ * (modalBlock₂₂ ℳ)⁻¹ * modalBlock₂₁ ℳ := by
  unfold tLR; rfl

/-- Definitional unfolding lemma for `rR`. -/
theorem rR_def (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    rR ℳ = modalBlock₁₂ ℳ * (modalBlock₂₂ ℳ)⁻¹ := by unfold rR; rfl

/-- Definitional unfolding lemma for `tRL`. -/
theorem tRL_def (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    tRL ℳ = (modalBlock₂₂ ℳ)⁻¹ := by unfold tRL; rfl

/-- Scattering matrix `S = [[r_L, t_{R→L}], [t_{L→R}, r_R]]` associated to `ℳ`. -/
noncomputable def scatteringMatrix (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ :=
  fromBlocks (rL ℳ) (tRL ℳ) (tLR ℳ) (rR ℳ)

/-- Definitional unfolding lemma for `scatteringMatrix`. -/
theorem scatteringMatrix_def (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    scatteringMatrix ℳ = fromBlocks (rL ℳ) (tRL ℳ) (tLR ℳ) (rR ℳ) := by
  unfold scatteringMatrix; rfl

/-- Equivalence between the propagating-wave transfer relation `(η_R, χ_R)ᵀ = ℳ (χ_L, η_L)ᵀ`
and the scattering relation `(η_L, η_R)ᵀ = S (χ_L, χ_R)ᵀ` when `ℳ₂₂` is invertible. -/
theorem scattering_relation_iff_modalTransfer_relation
    {ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ} (h22 : IsUnit (modalBlock₂₂ ℳ))
    (χL ηL ηR χR : ρAct → ℂ) :
    Sum.elim ηR χR = ℳ *ᵥ Sum.elim χL ηL ↔
      Sum.elim ηL ηR = scatteringMatrix ℳ *ᵥ Sum.elim χL χR := by
  have hM : ℳ = fromBlocks (modalBlock₁₁ ℳ) (modalBlock₁₂ ℳ) (modalBlock₂₁ ℳ) (modalBlock₂₂ ℳ) := by
    rw [modalBlock₁₁_def, modalBlock₁₂_def, modalBlock₂₁_def, modalBlock₂₂_def, fromBlocks_toBlocks]
  have hS : scatteringMatrix ℳ *ᵥ Sum.elim χL χR =
      Sum.elim (rL ℳ *ᵥ χL + tRL ℳ *ᵥ χR) (tLR ℳ *ᵥ χL + rR ℳ *ᵥ χR) := by
    rw [scatteringMatrix_def, fromBlocks_mulVec]; simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hℳv : ℳ *ᵥ Sum.elim χL ηL = Sum.elim (modalBlock₁₁ ℳ *ᵥ χL + modalBlock₁₂ ℳ *ᵥ ηL)
      (modalBlock₂₁ ℳ *ᵥ χL + modalBlock₂₂ ℳ *ᵥ ηL) := by
    nth_rw 1 [hM]; rw [fromBlocks_mulVec]; simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hrow2 : χR = modalBlock₂₁ ℳ *ᵥ χL + modalBlock₂₂ ℳ *ᵥ ηL ↔
      ηL = rL ℳ *ᵥ χL + tRL ℳ *ᵥ χR := by
    rw [eq_comm (a := χR), add_comm, isUnit_mulVec_add_eq_iff h22, rL_def, tRL_def,
      Matrix.neg_mulVec, Matrix.mulVec_mulVec]
  have hsub1 : modalBlock₁₁ ℳ *ᵥ χL + modalBlock₁₂ ℳ *ᵥ (rL ℳ *ᵥ χL + tRL ℳ *ᵥ χR) =
      tLR ℳ *ᵥ χL + rR ℳ *ᵥ χR := by
    simp only [rL_def, tRL_def, tLR_def, rR_def, Matrix.mulVec_add, Matrix.neg_mulVec,
      Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]; abel
  rw [hℳv, hS, sum_elim_eq_iff, sum_elim_eq_iff]
  refine ⟨fun ⟨hr1, hr2⟩ => ⟨hrow2.mp hr2, ?_⟩, fun ⟨hηL, hηR⟩ => ⟨?_, hrow2.mpr hηL⟩⟩
  · rw [hr1, hrow2.mp hr2, hsub1]
  · rw [hηR, hηL, hsub1]

end ScatteringAndModalFormulas

/-! ### Strong transport boundary conditions (Table 1) -/

section BoundaryConditions

variable {ρAct : Type*}

private theorem half_smul_eq_zero_iff (A : Matrix ρAct ρAct ℂ) : ((1 / 2 : ℂ)) • A = 0 ↔ A = 0 :=
  ⟨fun h => by simpa [smul_smul] using congrArg ((2 : ℂ) • ·) h, fun h => by rw [h, smul_zero]⟩

private theorem half_smul_eq_smul_iff [DecidableEq ρAct] (A : Matrix ρAct ρAct ℂ) (c : ℂ) :
    ((1 / 2 : ℂ)) • A = c • (1 : Matrix ρAct ρAct ℂ) ↔
      A = (2 * c) • (1 : Matrix ρAct ρAct ℂ) :=
  ⟨fun h => by simpa [smul_smul] using congrArg ((2 : ℂ) • ·) h,
    fun h => by rw [h, smul_smul]; congr 1; ring⟩

variable [Fintype ρAct] [DecidableEq ρAct]

/-- Table 1, Row 1 (Open): `M₁₁ = 0 ↔ ℳ₁₁ + ℳ₂₂ + i ℳ₁₂ - i ℳ₂₁ = 0`. -/
theorem openBC_realSpace_iff_modal (M : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    M.toBlocks₁₁ = 0 ↔
      modalBlock₁₁ (modalTransfer M) + modalBlock₂₂ (modalTransfer M) +
        I • modalBlock₁₂ (modalTransfer M) - I • modalBlock₂₁ (modalTransfer M) = 0 := by
  rw [toBlocks₁₁_eq_of_modalTransfer M, half_smul_eq_zero_iff]

/-- Table 1, Row 2 determinant identity: `det (ℳ - β I) = det (M - β I)`. -/
theorem periodicBC_det_eq (M : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) (β : ℂ) :
    (modalTransfer M - β • 1).det = (M - β • 1).det := by
  have hconj : modalTransfer M - β • 1 = modalBasisQInv ρAct * (M - β • 1) * modalBasisQ ρAct := by
    rw [modalTransfer_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, modalBasisQInv_mul_modalBasisQ]
  rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    modalBasisQInv_mul_modalBasisQ, Matrix.det_one, one_mul]

/-- Table 1, Row 2 (Periodic): `det (M - β I) = 0 ↔ det (ℳ - β I) = 0`. -/
theorem periodicBC_iff_modal (M : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) (β : ℂ) :
    (M - β • 1).det = 0 ↔ (modalTransfer M - β • 1).det = 0 := by
  rw [periodicBC_det_eq]

/-- Table 1, Row 2 specialization at Bloch factor `β = exp (I * k)`. -/
theorem periodicBC_exp_iff_modal (M : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) (k : ℂ) :
    (M - Complex.exp (I * k) • 1).det = 0 ↔
      (modalTransfer M - Complex.exp (I * k) • 1).det = 0 :=
  periodicBC_iff_modal M (Complex.exp (I * k))

/-- Table 1, Row 3 (Quasibound / lasing): `M₁₁ + M₂₂ + i M₁₂ - i M₂₁ = 0 ↔ ℳ₂₂ = 0`. -/
theorem quasibound_realSpace_iff_modal (M : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    M.toBlocks₁₁ + M.toBlocks₂₂ + I • M.toBlocks₁₂ - I • M.toBlocks₂₁ = 0 ↔
      modalBlock₂₂ (modalTransfer M) = 0 := by
  rw [modalBlock₂₂_modalTransfer, half_smul_eq_zero_iff]

/-- Table 1, Row 4 (Scattering zero / CPA): `M₁₁ + M₂₂ - i M₁₂ + i M₂₁ = 0 ↔ ℳ₁₁ = 0`. -/
theorem scatteringZero_realSpace_iff_modal (M : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    M.toBlocks₁₁ + M.toBlocks₂₂ - I • M.toBlocks₁₂ + I • M.toBlocks₂₁ = 0 ↔
      modalBlock₁₁ (modalTransfer M) = 0 := by
  rw [modalBlock₁₁_modalTransfer, half_smul_eq_zero_iff]

/-- Table 1, Row 5 (Left reflectionless): `i M₁₁ + M₁₂ + M₂₁ - i M₂₂ = 0 ↔ ℳ₂₁ = 0`. -/
theorem leftReflectionless_realSpace_iff_modal (M : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    I • M.toBlocks₁₁ + M.toBlocks₁₂ + M.toBlocks₂₁ - I • M.toBlocks₂₂ = 0 ↔
      modalBlock₂₁ (modalTransfer M) = 0 := by
  rw [modalBlock₂₁_modalTransfer, half_smul_eq_zero_iff]

/-- Table 1, Row 6 (Right reflectionless): `-i M₁₁ + M₁₂ + M₂₁ + i M₂₂ = 0 ↔ ℳ₁₂ = 0`. -/
theorem rightReflectionless_realSpace_iff_modal (M : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    -I • M.toBlocks₁₁ + M.toBlocks₁₂ + M.toBlocks₂₁ + I • M.toBlocks₂₂ = 0 ↔
      modalBlock₁₂ (modalTransfer M) = 0 := by
  rw [modalBlock₁₂_modalTransfer, half_smul_eq_zero_iff]

/-- Table 1, Row 7 (Left transparent, real-space vs modal inverse):
`(M⁻¹)₁₁ + (M⁻¹)₂₂ - i (M⁻¹)₁₂ + i (M⁻¹)₂₁ = 2 τ₀⁻¹ I ↔ (ℳ⁻¹)₁₁ = τ₀⁻¹ I`. -/
theorem leftTransparent_realSpace_iff_modal (M : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ)
    (τ₀ : ℂ) :
    (M⁻¹).toBlocks₁₁ + (M⁻¹).toBlocks₂₂ - I • (M⁻¹).toBlocks₁₂ + I • (M⁻¹).toBlocks₂₁ =
        (2 * τ₀⁻¹) • 1 ↔
      modalBlock₁₁ ((modalTransfer M)⁻¹) = τ₀⁻¹ • 1 := by
  rw [modalTransfer_inv, modalBlock₁₁_modalTransfer, half_smul_eq_smul_iff]

/-- Table 1, Row 7 (Left transparent, modal inverse vs `t_{L→R}`):
when `ℳ₂₂` is invertible and `τ₀ ≠ 0`, `(ℳ⁻¹)₁₁ = τ₀⁻¹ I ↔ t_{L→R} = τ₀ I`. -/
theorem leftTransparent_modal_iff_tLR {ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ}
    (h22 : IsUnit (modalBlock₂₂ ℳ)) {τ₀ : ℂ} (hτ : τ₀ ≠ 0) :
    modalBlock₁₁ (ℳ⁻¹) = τ₀⁻¹ • 1 ↔ tLR ℳ = τ₀ • 1 := by
  cases isEmpty_or_nonempty ρAct with
  | inl _ => simp [Subsingleton.elim _ (0 : Matrix ρAct ρAct ℂ)]
  | inr hne =>
    let := h22.invertible
    have hℳ_block : ℳ = fromBlocks (modalBlock₁₁ ℳ) (modalBlock₁₂ ℳ)
        (modalBlock₂₁ ℳ) (modalBlock₂₂ ℳ) := by
      rw [modalBlock₁₁_def, modalBlock₁₂_def, modalBlock₂₁_def, modalBlock₂₂_def,
        fromBlocks_toBlocks]
    have hτ_inv : (τ₀ • (1 : Matrix ρAct ρAct ℂ))⁻¹ = τ₀⁻¹ • 1 := Matrix.inv_eq_right_inv
      (by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hτ,
        one_smul])
    have hτ_unit : IsUnit (τ₀ • (1 : Matrix ρAct ρAct ℂ)) := isUnit_iff_exists_inv.mpr ⟨τ₀⁻¹ • 1,
      by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hτ,
        one_smul]⟩
    have hinv_block : IsUnit ℳ → modalBlock₁₁ (ℳ⁻¹) = (tLR ℳ)⁻¹ := fun hℳ => by
      let := hℳ.invertible; let := (hℳ.invertible).copy _ hℳ_block.symm
      have : Invertible (modalBlock₁₁ ℳ - modalBlock₁₂ ℳ * ⅟(modalBlock₂₂ ℳ) * modalBlock₂₁ ℳ) :=
        Matrix.invertibleOfFromBlocks₂₂Invertible _ _ _ _
      have heq := Matrix.invOf_fromBlocks₂₂_eq (modalBlock₁₁ ℳ) (modalBlock₁₂ ℳ)
        (modalBlock₂₁ ℳ) (modalBlock₂₂ ℳ)
      rw [Matrix.invOf_eq_nonsing_inv] at heq
      rw [congrArg Inv.inv hℳ_block, heq, modalBlock₁₁_def, Matrix.toBlocks_fromBlocks₁₁, tLR_def,
        Matrix.invOf_eq_nonsing_inv, Matrix.invOf_eq_nonsing_inv]
    constructor
    · intro h11
      have hℳ : IsUnit ℳ := by
        by_contra hnot
        have hzero : modalBlock₁₁ (ℳ⁻¹) = 0 := by
          rw [Matrix.nonsing_inv_apply_not_isUnit _ (mt (Matrix.isUnit_iff_isUnit_det ℳ).mpr hnot),
            modalBlock₁₁_def]; ext i j; rfl
        rw [hzero] at h11; obtain ⟨i₀⟩ := hne
        have hentry := congrFun (congrFun h11 i₀) i₀
        simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one] at hentry
        exact inv_ne_zero hτ hentry.symm
      have htLR_unit : IsUnit (tLR ℳ) := by
        rw [hℳ_block, Matrix.isUnit_fromBlocks_iff_of_invertible₂₂] at hℳ
        rwa [tLR_def, ← Matrix.invOf_eq_nonsing_inv]
      exact Matrix.inv_inj (((hinv_block hℳ).symm.trans h11).trans hτ_inv.symm)
        ((Matrix.isUnit_iff_isUnit_det _).mp htLR_unit)
    · intro htLR
      have hℳ : IsUnit ℳ := by
        rw [hℳ_block, Matrix.isUnit_fromBlocks_iff_of_invertible₂₂, Matrix.invOf_eq_nonsing_inv,
          ← tLR_def, htLR]
        exact hτ_unit
      rw [hinv_block hℳ, htLR, hτ_inv]

/-- Table 1, Row 7 combined equivalence between the real-space left transparency condition
and `t_{L→R} = τ₀ I`. -/
theorem leftTransparent_realSpace_iff_tLR (M : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ)
    (h22 : IsUnit (modalBlock₂₂ (modalTransfer M))) {τ₀ : ℂ} (hτ : τ₀ ≠ 0) :
    (M⁻¹).toBlocks₁₁ + (M⁻¹).toBlocks₂₂ - I • (M⁻¹).toBlocks₁₂ + I • (M⁻¹).toBlocks₂₁ =
        (2 * τ₀⁻¹) • 1 ↔
      tLR (modalTransfer M) = τ₀ • 1 :=
  (leftTransparent_realSpace_iff_modal M τ₀).trans (leftTransparent_modal_iff_tLR h22 hτ)

/-- Table 1, Row 8 (Right transparent, real-space vs modal):
`M₁₁ + M₂₂ + i M₁₂ - i M₂₁ = 2 τ₀⁻¹ I ↔ ℳ₂₂ = τ₀⁻¹ I`. -/
theorem rightTransparent_realSpace_iff_modal (M : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ)
    (τ₀ : ℂ) :
    M.toBlocks₁₁ + M.toBlocks₂₂ + I • M.toBlocks₁₂ - I • M.toBlocks₂₁ = (2 * τ₀⁻¹) • 1 ↔
      modalBlock₂₂ (modalTransfer M) = τ₀⁻¹ • 1 := by
  rw [modalBlock₂₂_modalTransfer, half_smul_eq_smul_iff]

/-- Table 1, Row 8 (Right transparent, modal vs `t_{R→L}`):
when `ℳ₂₂` is invertible and `τ₀ ≠ 0`, `ℳ₂₂ = τ₀⁻¹ I ↔ t_{R→L} = τ₀ I`. -/
theorem rightTransparent_modal_iff_tRL {ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ}
    (h22 : IsUnit (modalBlock₂₂ ℳ)) {τ₀ : ℂ} (hτ : τ₀ ≠ 0) :
    modalBlock₂₂ ℳ = τ₀⁻¹ • 1 ↔ tRL ℳ = τ₀ • 1 := by
  rw [tRL_def]
  have hτ_inv : (τ₀⁻¹ • (1 : Matrix ρAct ρAct ℂ))⁻¹ = τ₀ • 1 := Matrix.inv_eq_right_inv
    (by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hτ,
      one_smul])
  exact ⟨fun h => by rw [h, hτ_inv],
    fun h => Matrix.inv_inj (h.trans hτ_inv.symm) ((Matrix.isUnit_iff_isUnit_det _).mp h22)⟩

/-- Table 1, Row 9 (Left invisible, real-space vs modal). -/
theorem leftInvisible_realSpace_iff_modal (M : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) (τ₀ : ℂ) :
    (I • M.toBlocks₁₁ + M.toBlocks₁₂ + M.toBlocks₂₁ - I • M.toBlocks₂₂ = 0 ∧
        M.toBlocks₁₁ + M.toBlocks₂₂ - I • M.toBlocks₁₂ + I • M.toBlocks₂₁ = (2 * τ₀) • 1) ↔
      (modalBlock₂₁ (modalTransfer M) = 0 ∧ modalBlock₁₁ (modalTransfer M) = τ₀ • 1) := by
  rw [leftReflectionless_realSpace_iff_modal, modalBlock₁₁_modalTransfer, half_smul_eq_smul_iff]

/-- Table 1, Row 9 (Left invisible, modal vs scattering blocks). -/
theorem leftInvisible_modal_iff_scattering {ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ}
    (h22 : IsUnit (modalBlock₂₂ ℳ)) (τ₀ : ℂ) :
    (modalBlock₂₁ ℳ = 0 ∧ modalBlock₁₁ ℳ = τ₀ • 1) ↔ (rL ℳ = 0 ∧ tLR ℳ = τ₀ • 1) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp h22
  refine ⟨fun ⟨h21, h11⟩ => by simp [rL_def, tLR_def, h21, h11], fun ⟨hrL, htLR⟩ => ?_⟩
  have h21 : modalBlock₂₁ ℳ = 0 := by
    have h0 : -((modalBlock₂₂ ℳ)⁻¹ * modalBlock₂₁ ℳ) = 0 := by rwa [← rL_def]
    have h1 : modalBlock₂₂ ℳ * ((modalBlock₂₂ ℳ)⁻¹ * modalBlock₂₁ ℳ) = 0 := by
      rw [neg_eq_zero.mp h0, Matrix.mul_zero]
    rwa [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul] at h1
  rw [tLR_def, h21, Matrix.mul_zero, sub_zero] at htLR
  exact ⟨h21, htLR⟩

/-- Table 1, Row 10 (Right invisible, real-space vs modal). -/
theorem rightInvisible_realSpace_iff_modal (M : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) (τ₀ : ℂ) :
    (-I • M.toBlocks₁₁ + M.toBlocks₁₂ + M.toBlocks₂₁ + I • M.toBlocks₂₂ = 0 ∧
        M.toBlocks₁₁ + M.toBlocks₂₂ + I • M.toBlocks₁₂ - I • M.toBlocks₂₁ = (2 * τ₀⁻¹) • 1) ↔
      (modalBlock₁₂ (modalTransfer M) = 0 ∧ modalBlock₂₂ (modalTransfer M) = τ₀⁻¹ • 1) := by
  rw [rightReflectionless_realSpace_iff_modal, rightTransparent_realSpace_iff_modal]

/-- Table 1, Row 10 (Right invisible, modal vs scattering blocks). -/
theorem rightInvisible_modal_iff_scattering {ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ}
    (h22 : IsUnit (modalBlock₂₂ ℳ)) {τ₀ : ℂ} (hτ : τ₀ ≠ 0) :
    (modalBlock₁₂ ℳ = 0 ∧ modalBlock₂₂ ℳ = τ₀⁻¹ • 1) ↔ (rR ℳ = 0 ∧ tRL ℳ = τ₀ • 1) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp h22
  rw [← rightTransparent_modal_iff_tRL h22 hτ]
  refine ⟨fun ⟨h12, h22eq⟩ => ⟨by simp [rR_def, h12], h22eq⟩, fun ⟨hrR, h22eq⟩ => ⟨?_, h22eq⟩⟩
  have h0 : modalBlock₁₂ ℳ * (modalBlock₂₂ ℳ)⁻¹ = 0 := by rwa [← rR_def]
  have h1 : modalBlock₁₂ ℳ * (modalBlock₂₂ ℳ)⁻¹ * modalBlock₂₂ ℳ = 0 := by
    rw [h0, Matrix.zero_mul]
  rwa [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one] at h1

end BoundaryConditions

/-! ### Eigenchannel null-vector conditions and counterexamples -/

section Eigenchannels

variable {ρAct : Type*} [Fintype ρAct]

private theorem mulVec_fromBlocks_split (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ)
    (v₁ v₂ : ρAct → ℂ) :
    ℳ *ᵥ Sum.elim v₁ v₂ = Sum.elim (modalBlock₁₁ ℳ *ᵥ v₁ + modalBlock₁₂ ℳ *ᵥ v₂)
      (modalBlock₂₁ ℳ *ᵥ v₁ + modalBlock₂₂ ℳ *ᵥ v₂) := by
  have hM : ℳ = fromBlocks (modalBlock₁₁ ℳ) (modalBlock₁₂ ℳ) (modalBlock₂₁ ℳ) (modalBlock₂₂ ℳ) := by
    rw [modalBlock₁₁_def, modalBlock₁₂_def, modalBlock₂₁_def, modalBlock₂₂_def, fromBlocks_toBlocks]
  nth_rw 1 [hM]; rw [fromBlocks_mulVec]; simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- Quasibound eigenchannel equations: `(η_R, 0)ᵀ = ℳ (0, η_L)ᵀ ↔ ℳ₂₂ η_L = 0 ∧ η_R = ℳ₁₂ η_L`. -/
theorem quasibound_eigenchannel_iff (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ)
    (ηL ηR : ρAct → ℂ) :
    Sum.elim ηR (0 : ρAct → ℂ) = ℳ *ᵥ Sum.elim 0 ηL ↔
      modalBlock₂₂ ℳ *ᵥ ηL = 0 ∧ ηR = modalBlock₁₂ ℳ *ᵥ ηL := by
  rw [mulVec_fromBlocks_split, sum_elim_eq_iff, Matrix.mulVec_zero, zero_add, Matrix.mulVec_zero,
    zero_add, and_comm, eq_comm (a := (0 : ρAct → ℂ))]

/-- Scattering-zero / CPA eigenchannel equations:
`(0, χ_R)ᵀ = ℳ (χ_L, 0)ᵀ ↔ ℳ₁₁ χ_L = 0 ∧ χ_R = ℳ₂₁ χ_L`. -/
theorem scatteringZero_eigenchannel_iff (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ)
    (χL χR : ρAct → ℂ) :
    Sum.elim (0 : ρAct → ℂ) χR = ℳ *ᵥ Sum.elim χL 0 ↔
      modalBlock₁₁ ℳ *ᵥ χL = 0 ∧ χR = modalBlock₂₁ ℳ *ᵥ χL := by
  rw [mulVec_fromBlocks_split, sum_elim_eq_iff, Matrix.mulVec_zero, add_zero, Matrix.mulVec_zero,
    add_zero, eq_comm (a := (0 : ρAct → ℂ))]

/-- Left-reflectionless eigenchannel equations:
`(η_R, 0)ᵀ = ℳ (χ_L, 0)ᵀ ↔ ℳ₂₁ χ_L = 0 ∧ η_R = ℳ₁₁ χ_L`. -/
theorem leftReflectionless_eigenchannel_iff (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ)
    (χL ηR : ρAct → ℂ) :
    Sum.elim ηR (0 : ρAct → ℂ) = ℳ *ᵥ Sum.elim χL 0 ↔
      modalBlock₂₁ ℳ *ᵥ χL = 0 ∧ ηR = modalBlock₁₁ ℳ *ᵥ χL := by
  rw [mulVec_fromBlocks_split, sum_elim_eq_iff, Matrix.mulVec_zero, add_zero, Matrix.mulVec_zero,
    add_zero, and_comm, eq_comm (a := (0 : ρAct → ℂ))]

/-- Right-reflectionless eigenchannel equations:
`(0, χ_R)ᵀ = ℳ (0, η_L)ᵀ ↔ ℳ₁₂ η_L = 0 ∧ χ_R = ℳ₂₂ η_L`. -/
theorem rightReflectionless_eigenchannel_iff (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ)
    (ηL χR : ρAct → ℂ) :
    Sum.elim (0 : ρAct → ℂ) χR = ℳ *ᵥ Sum.elim 0 ηL ↔
      modalBlock₁₂ ℳ *ᵥ ηL = 0 ∧ χR = modalBlock₂₂ ℳ *ᵥ ηL := by
  rw [mulVec_fromBlocks_split, sum_elim_eq_iff, Matrix.mulVec_zero, zero_add, Matrix.mulVec_zero,
    zero_add, eq_comm (a := (0 : ρAct → ℂ))]

variable [DecidableEq ρAct]

/-- General null-vector / determinant equivalence `(∃ v ≠ 0, A *ᵥ v = 0) ↔ det A = 0`. -/
theorem exists_mulVec_eq_zero_iff_det_eq_zero (A : Matrix ρAct ρAct ℂ) :
    (∃ v : ρAct → ℂ, v ≠ 0 ∧ A *ᵥ v = 0) ↔ A.det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff

/-- Existence of a nonzero quasibound eigenchannel is equivalent to `det ℳ₂₂ = 0`. -/
theorem exists_quasibound_eigenchannel_iff (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    (∃ ηL : ρAct → ℂ, ηL ≠ 0 ∧ modalBlock₂₂ ℳ *ᵥ ηL = 0) ↔ (modalBlock₂₂ ℳ).det = 0 :=
  exists_mulVec_eq_zero_iff_det_eq_zero (modalBlock₂₂ ℳ)

/-- Existence of a nonzero scattering-zero eigenchannel is equivalent to `det ℳ₁₁ = 0`. -/
theorem exists_scatteringZero_eigenchannel_iff (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    (∃ χL : ρAct → ℂ, χL ≠ 0 ∧ modalBlock₁₁ ℳ *ᵥ χL = 0) ↔ (modalBlock₁₁ ℳ).det = 0 :=
  exists_mulVec_eq_zero_iff_det_eq_zero (modalBlock₁₁ ℳ)

/-- Existence of a nonzero left-reflectionless eigenchannel `r_L χ_L = 0` is equivalent to
`det ℳ₂₁ = 0` when `ℳ₂₂` is invertible. -/
theorem exists_rL_mulVec_eq_zero_iff {ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ}
    (h22 : IsUnit (modalBlock₂₂ ℳ)) :
    (∃ χL : ρAct → ℂ, χL ≠ 0 ∧ rL ℳ *ᵥ χL = 0) ↔ (modalBlock₂₁ ℳ).det = 0 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp h22
  have hmul : (-1 : ℂ) ^ Fintype.card ρAct * ((modalBlock₂₂ ℳ)⁻¹).det ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (Matrix.isUnit_nonsing_inv_det _ hdet).ne_zero
  rw [exists_mulVec_eq_zero_iff_det_eq_zero, rL_def, Matrix.det_neg, Matrix.det_mul,
    ← mul_assoc, mul_eq_zero, or_iff_right hmul]

/-- Existence of a nonzero right-reflectionless eigenchannel `r_R χ_R = 0` is equivalent to
`det ℳ₁₂ = 0` when `ℳ₂₂` is invertible. -/
theorem exists_rR_mulVec_eq_zero_iff {ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ}
    (h22 : IsUnit (modalBlock₂₂ ℳ)) :
    (∃ χR : ρAct → ℂ, χR ≠ 0 ∧ rR ℳ *ᵥ χR = 0) ↔ (modalBlock₁₂ ℳ).det = 0 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp h22
  rw [exists_mulVec_eq_zero_iff_det_eq_zero, rR_def, Matrix.det_mul, mul_eq_zero,
    or_iff_left (Matrix.isUnit_nonsing_inv_det _ hdet).ne_zero]

/-- Left-transparent eigenchannel equivalence:
`(∃ χ_L ≠ 0, t_{L→R} χ_L = τ₀ χ_L) ↔ det (t_{L→R} - τ₀ I) = 0`. -/
theorem leftTransparent_eigenchannel_iff (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) (τ₀ : ℂ) :
    (∃ χL : ρAct → ℂ, χL ≠ 0 ∧ tLR ℳ *ᵥ χL = τ₀ • χL) ↔ (tLR ℳ - τ₀ • 1).det = 0 := by
  rw [← exists_mulVec_eq_zero_iff_det_eq_zero]
  exact exists_congr fun χL => and_congr_right fun _ => by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]

/-- Right-transparent eigenchannel equivalence:
`(∃ χ_R ≠ 0, t_{R→L} χ_R = τ₀ χ_R) ↔ det (t_{R→L} - τ₀ I) = 0`. -/
theorem rightTransparent_eigenchannel_iff (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) (τ₀ : ℂ) :
    (∃ χR : ρAct → ℂ, χR ≠ 0 ∧ tRL ℳ *ᵥ χR = τ₀ • χR) ↔ (tRL ℳ - τ₀ • 1).det = 0 := by
  rw [← exists_mulVec_eq_zero_iff_det_eq_zero]
  exact exists_congr fun χR => and_congr_right fun _ => by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]

/-- Left-invisible eigenchannel equations:
`(τ₀ χ_L, 0)ᵀ = ℳ (χ_L, 0)ᵀ ↔ ℳ₂₁ χ_L = 0 ∧ (ℳ₁₁ - τ₀ I) χ_L = 0`. -/
theorem leftInvisible_eigenchannel_iff (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ)
    (τ₀ : ℂ) (χL : ρAct → ℂ) :
    Sum.elim (τ₀ • χL) 0 = ℳ *ᵥ Sum.elim χL 0 ↔
      modalBlock₂₁ ℳ *ᵥ χL = 0 ∧ (modalBlock₁₁ ℳ - τ₀ • 1) *ᵥ χL = 0 := by
  rw [leftReflectionless_eigenchannel_iff, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, sub_eq_zero, eq_comm (a := τ₀ • χL)]

/-- Right-invisible eigenchannel equations for `χ_R = ℳ₂₂ η_L` with `η_L = τ₀ χ_R` and `τ₀ ≠ 0`. -/
theorem rightInvisible_eigenchannel_iff (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ)
    {τ₀ : ℂ} (hτ : τ₀ ≠ 0) (χR : ρAct → ℂ) :
    Sum.elim (0 : ρAct → ℂ) χR = ℳ *ᵥ Sum.elim 0 (τ₀ • χR) ↔
      modalBlock₁₂ ℳ *ᵥ (τ₀ • χR) = 0 ∧ (modalBlock₂₂ ℳ - τ₀⁻¹ • 1) *ᵥ (τ₀ • χR) = 0 := by
  rw [rightReflectionless_eigenchannel_iff, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, sub_eq_zero, smul_smul, inv_mul_cancel₀ hτ, one_smul, eq_comm (a := χR)]

/-- Strong left reflectionlessness `ℳ₂₁ = 0` implies `det ℳ₂₁ = 0` on nonempty channel spaces. -/
theorem strong_leftReflectionless_det_zero [Nonempty ρAct]
    {ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ} (h : modalBlock₂₁ ℳ = 0) :
    (modalBlock₂₁ ℳ).det = 0 := by
  rw [h, Matrix.det_zero]

/-- Strong right reflectionlessness `ℳ₁₂ = 0` implies `det ℳ₁₂ = 0` on nonempty channel spaces. -/
theorem strong_rightReflectionless_det_zero [Nonempty ρAct]
    {ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ} (h : modalBlock₁₂ ℳ = 0) :
    (modalBlock₁₂ ℳ).det = 0 := by
  rw [h, Matrix.det_zero]

/-- Strong left-invisibility implies every active vector `χ_L` satisfies the left-invisible
eigenchannel equations. -/
theorem strong_leftInvisible_implies_eigenchannel
    {ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ} {τ₀ : ℂ}
    (hstrong : modalBlock₂₁ ℳ = 0 ∧ modalBlock₁₁ ℳ = τ₀ • 1) (χL : ρAct → ℂ) :
    Sum.elim (τ₀ • χL) 0 = ℳ *ᵥ Sum.elim χL 0 := by
  rw [leftInvisible_eigenchannel_iff, hstrong.1, hstrong.2, sub_self, Matrix.zero_mulVec]
  exact ⟨rfl, rfl⟩

end Eigenchannels

/-- Explicit `Fin 2` counterexample proving `det ℳ₂₁ = 0` does not imply `ℳ₂₁ = 0` or `r_L = 0`. -/
theorem exists_fin2_det_zero_ne_zero :
    ∃ ℳ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ,
      IsUnit (modalBlock₂₂ ℳ) ∧ (modalBlock₂₁ ℳ).det = 0 ∧ modalBlock₂₁ ℳ ≠ 0 ∧ rL ℳ ≠ 0 := by
  refine ⟨fromBlocks 1 0 (diagonal ![1, 0]) 1, ?_, ?_, ?_, ?_⟩
  · rw [modalBlock₂₂_def, toBlocks_fromBlocks₂₂]; exact isUnit_one
  · rw [modalBlock₂₁_def, toBlocks_fromBlocks₂₁, det_diagonal]; simp
  · rw [modalBlock₂₁_def, toBlocks_fromBlocks₂₁]
    intro h; have h0 := congrFun (congrFun h 0) 0; simp at h0
  · rw [rL_def, modalBlock₂₂_def, modalBlock₂₁_def, toBlocks_fromBlocks₂₂, toBlocks_fromBlocks₂₁,
      inv_one, Matrix.one_mul]
    intro h; have h0 := congrFun (congrFun h 0) 0; simp at h0

/-- Explicit `Fin 2` counterexample proving separate zeros `det ℳ₂₁ = 0` and
`det (t_{L→R} - τ₀ I) = 0` do not guarantee a common left-invisible eigenchannel. -/
theorem exists_fin2_separate_zeros_not_leftInvisible (τ₀ : ℂ) :
    ∃ ℳ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ,
      IsUnit (modalBlock₂₂ ℳ) ∧ (modalBlock₂₁ ℳ).det = 0 ∧
        (tLR ℳ - τ₀ • 1).det = 0 ∧ (modalBlock₁₁ ℳ - τ₀ • 1).det = 0 ∧
        ¬∃ χL : Fin 2 → ℂ, χL ≠ 0 ∧ modalBlock₂₁ ℳ *ᵥ χL = 0 ∧
          (modalBlock₁₁ ℳ - τ₀ • 1) *ᵥ χL = 0 := by
  have hsub : diagonal ![τ₀, τ₀ + 1] - τ₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) = diagonal ![0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨fromBlocks (diagonal ![τ₀, τ₀ + 1]) 0 (diagonal ![1, 0]) 1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [modalBlock₂₂_def, toBlocks_fromBlocks₂₂]; exact isUnit_one
  · rw [modalBlock₂₁_def, toBlocks_fromBlocks₂₁, det_diagonal]; simp
  · rw [tLR_def, modalBlock₁₁_def, modalBlock₁₂_def, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
      Matrix.zero_mul, Matrix.zero_mul, sub_zero, hsub, det_diagonal]; simp
  · rw [modalBlock₁₁_def, toBlocks_fromBlocks₁₁, hsub, det_diagonal]; simp
  · rintro ⟨χL, hne, h1, h2⟩
    have hχ0 : χL 0 = 0 := by
      rw [modalBlock₂₁_def, toBlocks_fromBlocks₂₁] at h1
      simpa [Matrix.mulVec_diagonal] using congrFun h1 0
    have hχ1 : χL 1 = 0 := by
      rw [modalBlock₁₁_def, toBlocks_fromBlocks₁₁, hsub] at h2
      simpa [Matrix.mulVec_diagonal] using congrFun h2 1
    apply hne; ext i; fin_cases i <;> assumption

end Papers.arxiv_2610_40317
