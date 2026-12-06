module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Azuaje, Juan Carlos Marrero, Edith
   Padrón, "Fouling maps and polynomial first integrals from symmetric tensor fields",
   arXiv:2607.17407 (v2), https://arxiv.org/abs/2607.17407. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17407.TwoSphereBasis

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Two-Sphere Polynomial Fouling Systems (Sections 6.1–6.3)

This module formalizes the degree 0–3 obstruction equations, tensor characterizations, and
polynomial fouling-map theorems of Sections 6.1–6.3 (`ReebCosy.tex`, lines 1268–1435,
`arXiv:2607.17407v2`) on `(uS2, gS2)`.

## Source correspondence

- `ReebCosy.tex` (`arXiv:2607.17407v2`): Sections 6.1–6.3
  (lines 1268–1435).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_17407

open Bundle Filter Function Set Manifold TauCeti VectorField
open SmoothForm (degreeOneEquiv degreeOneEquiv_mextDeriv_ofFunction evalVectorField
  evalVectorField_apply degreeOneEquiv_apply_apply_vec isClosed_iff_mextDerivₗ_eq_zero
  isClosed_mextDerivₗ)
open ContravariantTensor (ext_evalForms isSymmetric_iff isSymmetric_iff_evalForms
  isSymmetric_of_le_one)
open ContMDiffSection (vectorFieldDerivation_apply_apply)
open scoped ContDiff Manifold Topology

/-! ### Section 6.1: Degree 0 (`T₀`) and Degree 1 (`T₀ + T₁`) on `uS2` -/

section SphereDeg0AndDeg1

local notation "I_S2" => 𝓘(ℝ, ℝ × ℝ)
local notation "Ω¹S2" => SmoothForm 𝓘(ℝ, ℝ × ℝ) uS2 ℝ 1
local notation "𝒯S2" => ContravariantTensor 𝓘(ℝ, ℝ × ℝ) uS2

private theorem card_true_fin2 (b₀ b₁ : Bool) :
    (Finset.univ.filter fun j : Fin 2 ↦ ![b₀, b₁] j = true).card =
      (if b₀ then 1 else 0) + (if b₁ then 1 else 0) := by
  cases b₀ <;> cases b₁ <;> decide

private theorem card_true_fin3 (b₀ b₁ b₂ : Bool) :
    (Finset.univ.filter fun j : Fin 3 ↦ ![b₀, b₁, b₂] j = true).card =
      (if b₀ then 1 else 0) + (if b₁ then 1 else 0) + (if b₂ then 1 else 0) := by
  cases b₀ <;> cases b₁ <;> cases b₂ <;> decide

private theorem card_true_fin4 (b₀ b₁ b₂ b₃ : Bool) :
    (Finset.univ.filter fun j : Fin 4 ↦ ![b₀, b₁, b₂, b₃] j = true).card =
      (if b₀ then 1 else 0) + (if b₁ then 1 else 0) +
        (if b₂ then 1 else 0) + (if b₃ then 1 else 0) := by
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> decide

private theorem evalForms_sphereSymmTensor1_bool (A B C : C^∞⟮I_S2, uS2; ℝ⟯)
    (b₀ b₁ : Bool) (q : uS2) :
    evalForms (sphereSymmTensor1 A B C) (fun j ↦ sphereBasisForm (![b₀, b₁] j)) q =
      ![A, B, C] ⟨(if b₀ then 1 else 0) + (if b₁ then 1 else 0), by
        cases b₀ <;> cases b₁ <;> decide⟩ q := by
  rw [sphereSymmTensor1_def, evalForms_sphereSymmTensor_basis]
  congr 2; exact Fin.ext (card_true_fin2 b₀ b₁)

private theorem evalForms_sphereSymmTensor2_bool (A B C D : C^∞⟮I_S2, uS2; ℝ⟯)
    (b₀ b₁ b₂ : Bool) (q : uS2) :
    evalForms (sphereSymmTensor2 A B C D) (fun j ↦ sphereBasisForm (![b₀, b₁, b₂] j)) q =
      ![A, B, C, D] ⟨(if b₀ then 1 else 0) + (if b₁ then 1 else 0) + (if b₂ then 1 else 0), by
        cases b₀ <;> cases b₁ <;> cases b₂ <;> decide⟩ q := by
  rw [sphereSymmTensor2_def, evalForms_sphereSymmTensor_basis]
  congr 2; exact Fin.ext (card_true_fin3 b₀ b₁ b₂)

private theorem evalForms_sphereSymmTensor3_bool (A B C D F : C^∞⟮I_S2, uS2; ℝ⟯)
    (b₀ b₁ b₂ b₃ : Bool) (q : uS2) :
    evalForms (sphereSymmTensor3 A B C D F)
        (fun j ↦ sphereBasisForm (![b₀, b₁, b₂, b₃] j)) q =
      ![A, B, C, D, F] ⟨(if b₀ then 1 else 0) + (if b₁ then 1 else 0) +
        (if b₂ then 1 else 0) + (if b₃ then 1 else 0), by
          cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> decide⟩ q := by
  rw [sphereSymmTensor3_def, evalForms_sphereSymmTensor_basis]
  congr 2; exact Fin.ext (card_true_fin4 b₀ b₁ b₂ b₃)

/-- Closedness of `A₀ dθ + B₀ dφ` on `uS2`: equivalent to `∂_θ B₀ - ∂_φ A₀ = 0`. -/
theorem isClosed_dθ_dφ_iff (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) :
    (A₀ • dθ + B₀ • dφ).IsClosed ↔
      ∀ q : uS2, partialTheta B₀ q - partialPhi A₀ q = 0 := by
  let T₀ := sharpOneForm gS2 (A₀ • dθ + B₀ • dφ)
  have hfl : flatVectorField gS2 T₀ = A₀ • dθ + B₀ • dφ := flatVectorField_sharpOneForm gS2 _
  rw [← hfl, ← vectorObstruction_eq_zero_iff_isClosed_flat]
  have hvec (α β : Ω¹S2) (q : uS2) :
      evalForms (vectorObstruction gS2 T₀) ![α, β] q =
        (mextDerivₗ I_S2 1 (A₀ • dθ + B₀ • dφ)).1 q
          ![sharpOneForm gS2 α q, sharpOneForm gS2 β q] := by
    rw [vectorObstruction_eq_mextDeriv_flat, hfl]
  have heval (q : uS2) :
      evalForms (vectorObstruction gS2 T₀) ![dθ, dφ] q =
        (Real.sin q.1.1 ^ 2)⁻¹ * (partialTheta B₀ q - partialPhi A₀ q) := by
    have hfn1 : (fun y ↦ (A₀ • dθ + B₀ • dφ).1 y ![dθVf y]) = A₀ := funext fun y ↦ by
      rw [← degreeOneEquiv_apply_apply_vec, map_add, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
        SmoothForm.degreeOneEquiv_smul_contMDiffMap]
      simp
    have hfn2 : (fun y ↦ (A₀ • dθ + B₀ • dφ).1 y ![dφVf y]) = B₀ := funext fun y ↦ by
      rw [← degreeOneEquiv_apply_apply_vec, map_add, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
        SmoothForm.degreeOneEquiv_smul_contMDiffMap]
      simp
    have hd := SmoothForm.mextDeriv_apply_one (φ := A₀ • dθ + B₀ • dφ)
      (dθVf.contMDiff.mdifferentiableAt (by simp))
      (dφVf.contMDiff.mdifferentiableAt (by simp)) (x := q)
    rw [hvec dθ dφ q, sharpOneForm_dθ, sharpOneForm_dφ, ContMDiffSection.smul_apply,
      invSinSq_apply]
    have hlin : (mextDerivₗ I_S2 1 (A₀ • dθ + B₀ • dφ)).1 q
        ![dθVf q, (Real.sin q.1.1 ^ 2)⁻¹ • dφVf q] =
        (Real.sin q.1.1 ^ 2)⁻¹ * (mextDerivₗ I_S2 1 (A₀ • dθ + B₀ • dφ)).1 q
          ![dθVf q, dφVf q] := by
      have hupd : ![dθVf q, (Real.sin q.1.1 ^ 2)⁻¹ • dφVf q] =
          Function.update ![dθVf q, dφVf q] 1 ((Real.sin q.1.1 ^ 2)⁻¹ • dφVf q) := by
        ext i; fin_cases i <;> rfl
      have hupd1 : Function.update ![dθVf q, dφVf q] 1 (dφVf q) = ![dθVf q, dφVf q] := by
        ext i; fin_cases i <;> rfl
      rw [hupd, ContinuousAlternatingMap.map_update_smul, smul_eq_mul, hupd1]
    rw [hlin, mextDerivₗ_apply, hd, hfn1, hfn2, mlieBracket_dθ_vf_dφ_vf,
      ContinuousAlternatingMap.map_coord_zero _ 0 rfl, sub_zero,
      ← vectorFieldDerivation_apply_apply dθVf B₀ q,
      ← vectorFieldDerivation_apply_apply dφVf A₀ q,
      ← partialTheta_eq_vectorFieldDerivation, ← partialPhi_eq_vectorFieldDerivation]
  refine ⟨fun h q ↦ ?_, fun h0 ↦ sphere_evalForms_eq_zero_of_basis fun b ↦ ?_⟩
  · have hq := congrArg (fun S : 𝒯S2 2 ↦ evalForms S ![dθ, dφ] q) h
    rw [heval q, evalForms_zero, ContMDiffMap.coe_zero, Pi.zero_apply] at hq
    exact (mul_eq_zero.mp hq).resolve_left (inv_ne_zero (pow_ne_zero 2 (sin_ne_zero_of_mem_U_S2 q)))
  · ext q; rw [ContMDiffMap.coe_zero, Pi.zero_apply]
    have hanti := congrArg (· q) (vectorObstruction_antisymm gS2 T₀ dθ dφ)
    have h0q := h0 q
    cases hb0 : b 0 <;> cases hb1 : b 1
    · rw [show (fun j : Fin 2 ↦ sphereBasisForm (b j)) = ![dθ, dθ] from funext fun j ↦ by
        fin_cases j <;> simp [hb0, hb1]]
      have ha := congrArg (· q) (vectorObstruction_antisymm gS2 T₀ dθ dθ)
      simp only [ContMDiffMap.coe_neg, Pi.neg_apply] at ha; linarith
    · rw [show (fun j : Fin 2 ↦ sphereBasisForm (b j)) = ![dθ, dφ] from funext fun j ↦ by
        fin_cases j <;> simp [hb0, hb1]]
      rw [heval q, h0q, mul_zero]
    · rw [show (fun j : Fin 2 ↦ sphereBasisForm (b j)) = ![dφ, dθ] from funext fun j ↦ by
        fin_cases j <;> simp [hb0, hb1]]
      have h1 : evalForms (vectorObstruction gS2 T₀) ![dθ, dφ] q = 0 := by
        rw [heval q, h0q, mul_zero]
      simp only [ContMDiffMap.coe_neg, Pi.neg_apply] at hanti; linarith
    · rw [show (fun j : Fin 2 ↦ sphereBasisForm (b j)) = ![dφ, dφ] from funext fun j ↦ by
        fin_cases j <;> simp [hb0, hb1]]
      have ha := congrArg (· q) (vectorObstruction_antisymm gS2 T₀ dφ dφ)
      simp only [ContMDiffMap.coe_neg, Pi.neg_apply] at ha; linarith

/-- **Equation** (`ReebCosy.tex`, line 1285): for `T₀ = A₀ ∂_θ + B₀ ∂_φ`,
`d(♭ T₀) = 0` iff `∂_φ A₀ - sin² θ · ∂_θ B₀ - sin(2θ) · B₀ = 0`. -/
theorem isClosed_flatVectorField_S2_iff (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) :
    (flatVectorField gS2 (A₀ • dθVf + B₀ • dφVf)).IsClosed ↔
      ∀ q : uS2, partialPhi A₀ q - Real.sin q.1.1 ^ 2 * partialTheta B₀ q -
        Real.sin (2 * q.1.1) * B₀ q = 0 := by
  rw [flatVectorField_add, flatVectorField_smul_contMDiffMap, flatVectorField_smul_contMDiffMap,
    flatVectorField_dθ_vf, flatVectorField_dφ_vf, ← smul_assoc, smul_eq_mul, isClosed_dθ_dφ_iff]
  refine forall_congr' fun q ↦ ?_
  have hsq_fn : (⇑sinSq : uS2 → ℝ) = fun y ↦ Real.sin y.1.1 ^ 2 := funext sinSq_apply
  have hθ_sq : partialTheta (⇑sinSq) q = 2 * Real.sin q.1.1 * Real.cos q.1.1 := by
    rw [hsq_fn]; simpa using partialTheta_sin_pow (m := 2) q
  have hθ : partialTheta (⇑(B₀ * sinSq)) q =
      B₀ q * (2 * Real.sin q.1.1 * Real.cos q.1.1) + Real.sin q.1.1 ^ 2 * partialTheta B₀ q := by
    rw [show ⇑(B₀ * sinSq) = fun y ↦ B₀ y * sinSq y from rfl,
      partialTheta_mul (B₀.contMDiff.mdifferentiableAt (by simp))
        (sinSq.contMDiff.mdifferentiableAt (by simp)), hθ_sq, sinSq_apply]
  rw [hθ, Real.sin_two_mul]; constructor <;> intro h <;> linarith

/-- Vanishing of `R_{T₀}` for `T₀ = A₀ ∂_θ + B₀ ∂_φ` on `uS2`. -/
theorem foulingObstruction_S2_ofVectorField_eq_zero_iff (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) :
    foulingObstruction gS2 (ofVectorField (A₀ • dθVf + B₀ • dφVf)) = 0 ↔
      ∀ q : uS2, partialPhi A₀ q - Real.sin q.1.1 ^ 2 * partialTheta B₀ q -
        Real.sin (2 * q.1.1) * B₀ q = 0 := by
  rw [foulingObstruction_ofVectorField, neg_eq_zero,
    vectorObstruction_eq_zero_iff_isClosed_flat, isClosed_flatVectorField_S2_iff]

/-- Degree-0 fouling characterization on `uS2` (Eq. (6.7), line 1285). -/
theorem isFoulingMap_S2_deg0_iff (V A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) :
    IsFoulingMap (mechanicalHamiltonian gS2 V)
        (bundleMapOfTensor gS2 (ofVectorField (A₀ • dθVf + B₀ • dφVf))) ↔
      ∀ q : uS2, partialPhi A₀ q - Real.sin q.1.1 ^ 2 * partialTheta B₀ q -
        Real.sin (2 * q.1.1) * B₀ q = 0 :=
  (isFoulingMap_ofVectorField_iff_isClosed_flat gS2 _ V).trans
    (isClosed_flatVectorField_S2_iff A₀ B₀)

/-- Momentum coordinates `(p_θ, p_φ)` of `Ψ_{T₀}` for `T₀ = A₀ ∂_θ + B₀ ∂_φ`. -/
theorem S2_deg0_bundleMap_px_py (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯)
    (α : CotangentBundle I_S2 uS2) :
    pθ (bundleMapOfTensor gS2 (ofVectorField (A₀ • dθVf + B₀ • dφVf)) α) = A₀ α.proj ∧
      pφ (bundleMapOfTensor gS2 (ofVectorField (A₀ • dθVf + B₀ • dφVf)) α) =
        Real.sin α.proj.1.1 ^ 2 * B₀ α.proj := by
  refine ⟨?_, ?_⟩
  · rw [pθ_bundleMapOverId_apply, bundleMapOfTensor_ofVectorField]; simp
  · rw [pφ_bundleMapOverId_apply, bundleMapOfTensor_ofVectorField]; simp; ring

/-- Momentum coordinates `(p_θ, p_φ)` of `Ψ_{♯(A₀ dθ + B₀ dφ)}` are `(A₀, B₀)`. -/
theorem S2_deg0_sharp_bundleMap_px_py (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯)
    (α : CotangentBundle I_S2 uS2) :
    pθ (bundleMapOfTensor gS2 (ofVectorField (sharpOneForm gS2 (A₀ • dθ + B₀ • dφ))) α) =
        A₀ α.proj ∧
      pφ (bundleMapOfTensor gS2 (ofVectorField (sharpOneForm gS2 (A₀ • dθ + B₀ • dφ))) α) =
        B₀ α.proj := by
  rw [sharpOneForm_add, sharpOneForm_smul_contMDiffMap, sharpOneForm_smul_contMDiffMap,
    sharpOneForm_dθ, sharpOneForm_dφ, ← smul_assoc, smul_eq_mul]
  have h := S2_deg0_bundleMap_px_py A₀ (B₀ * invSinSq) α
  refine ⟨h.1, h.2.trans ?_⟩
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply, invSinSq_apply]
  rw [mul_left_comm, mul_inv_cancel₀ (pow_ne_zero 2 (sin_ne_zero_of_mem_U_S2 α.proj)), mul_one]

/-- Covariant derivatives `∇_{∂_θ} T₁` and `∇_{∂_φ} T₁` for `T₁ = sphereSymmTensor1 A₁ B₁ C₁`
(`ReebCosy.tex`, lines 1302–1311). -/
theorem evalForms_covDerivTensor_sphereSymmTensor1 (A₁ B₁ C₁ : C^∞⟮I_S2, uS2; ℝ⟯) (q : uS2) :
    (evalForms (covDerivTensor gS2 dθVf (sphereSymmTensor1 A₁ B₁ C₁)) ![dθ, dθ] q =
        partialTheta A₁ q ∧
      evalForms (covDerivTensor gS2 dθVf (sphereSymmTensor1 A₁ B₁ C₁)) ![dθ, dφ] q =
        partialTheta B₁ q + (Real.cos q.1.1 / Real.sin q.1.1) * B₁ q ∧
      evalForms (covDerivTensor gS2 dθVf (sphereSymmTensor1 A₁ B₁ C₁)) ![dφ, dφ] q =
        partialTheta C₁ q + 2 * (Real.cos q.1.1 / Real.sin q.1.1) * C₁ q) ∧
      (evalForms (covDerivTensor gS2 dφVf (sphereSymmTensor1 A₁ B₁ C₁)) ![dθ, dθ] q =
        partialPhi A₁ q - 2 * Real.sin q.1.1 * Real.cos q.1.1 * B₁ q ∧
      evalForms (covDerivTensor gS2 dφVf (sphereSymmTensor1 A₁ B₁ C₁)) ![dθ, dφ] q =
        partialPhi B₁ q - Real.sin q.1.1 * Real.cos q.1.1 * C₁ q +
          (Real.cos q.1.1 / Real.sin q.1.1) * A₁ q ∧
      evalForms (covDerivTensor gS2 dφVf (sphereSymmTensor1 A₁ B₁ C₁)) ![dφ, dφ] q =
        partialPhi C₁ q + 2 * (Real.cos q.1.1 / Real.sin q.1.1) * B₁ q) := by
  have hd0 : ![dθ, dθ] = fun j : Fin 2 ↦ sphereBasisForm (![false, false] j) :=
    funext fun j ↦ by fin_cases j <;> simp
  have hd1 : ![dθ, dφ] = fun j : Fin 2 ↦ sphereBasisForm (![false, true] j) :=
    funext fun j ↦ by fin_cases j <;> simp
  have hd2 : ![dφ, dφ] = fun j : Fin 2 ↦ sphereBasisForm (![true, true] j) :=
    funext fun j ↦ by fin_cases j <;> simp
  rw [sphereSymmTensor1_def]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [hd0, evalForms_covDeriv_dθ_tuple _ _ (m := 0) (by decide) (by omega)]; norm_num
  · rw [hd1, evalForms_covDeriv_dθ_tuple _ _ (m := 1) (by decide) (by omega)]; norm_num
  · rw [hd2, evalForms_covDeriv_dθ_tuple _ _ (m := 2) (by decide) (by omega)]; norm_num
  · rw [hd0, evalForms_covDeriv_dφ_tuple _ _ (m := 0) (by decide) (by omega),
      cGetS2_lt _ (by omega), cGetS2_lt _ (by omega), show ((2 - 0 : ℕ) : ℝ) = 2 by norm_num]
    dsimp; simp only [Nat.cast_zero, zero_mul, add_zero]; ring
  · rw [hd1, evalForms_covDeriv_dφ_tuple _ _ (m := 1) (by decide) (by omega),
      cGetS2_lt _ (by omega), cGetS2_lt _ (by omega), show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num]
    dsimp; ring
  · rw [hd2, evalForms_covDeriv_dφ_tuple _ _ (m := 2) (by decide) (by omega),
      cGetS2_ge _ (by omega), cGetS2_lt _ (by omega), show ((2 - 2 : ℕ) : ℝ) = 0 by norm_num]
    dsimp; simp only [mul_zero, sub_zero]

private theorem evalForms_covDeriv_dθ_2 (A₁ B₁ C₁ : C^∞⟮I_S2, uS2; ℝ⟯)
    (b₀ b₁ : Bool) (q : uS2) :
    evalForms (covDerivTensor gS2 dθVf (sphereSymmTensor1 A₁ B₁ C₁))
        (fun j : Fin 2 ↦ sphereBasisForm (![b₀, b₁] j)) q =
      match b₀, b₁ with
      | false, false => partialTheta A₁ q
      | false, true => partialTheta B₁ q + (Real.cos q.1.1 / Real.sin q.1.1) * B₁ q
      | true, false => partialTheta B₁ q + (Real.cos q.1.1 / Real.sin q.1.1) * B₁ q
      | true, true => partialTheta C₁ q + 2 * (Real.cos q.1.1 / Real.sin q.1.1) * C₁ q := by
  rw [sphereSymmTensor1_def]
  cases b₀ <;> cases b₁
  · rw [evalForms_covDeriv_dθ_tuple _ _ (m := 0) (by decide) (by omega)]; norm_num
  · rw [evalForms_covDeriv_dθ_tuple _ _ (m := 1) (by decide) (by omega)]; norm_num
  · rw [evalForms_covDeriv_dθ_tuple _ _ (m := 1) (by decide) (by omega)]; norm_num
  · rw [evalForms_covDeriv_dθ_tuple _ _ (m := 2) (by decide) (by omega)]; norm_num

private theorem evalForms_covDeriv_dφ_2 (A₁ B₁ C₁ : C^∞⟮I_S2, uS2; ℝ⟯)
    (b₀ b₁ : Bool) (q : uS2) :
    evalForms (covDerivTensor gS2 dφVf (sphereSymmTensor1 A₁ B₁ C₁))
        (fun j : Fin 2 ↦ sphereBasisForm (![b₀, b₁] j)) q =
      match b₀, b₁ with
      | false, false => partialPhi A₁ q - 2 * Real.sin q.1.1 * Real.cos q.1.1 * B₁ q
      | false, true => partialPhi B₁ q - Real.sin q.1.1 * Real.cos q.1.1 * C₁ q +
          (Real.cos q.1.1 / Real.sin q.1.1) * A₁ q
      | true, false => partialPhi B₁ q - Real.sin q.1.1 * Real.cos q.1.1 * C₁ q +
          (Real.cos q.1.1 / Real.sin q.1.1) * A₁ q
      | true, true => partialPhi C₁ q + 2 * (Real.cos q.1.1 / Real.sin q.1.1) * B₁ q := by
  rw [sphereSymmTensor1_def]
  cases b₀ <;> cases b₁
  · rw [evalForms_covDeriv_dφ_tuple _ _ (m := 0) (by decide) (by omega),
      cGetS2_lt _ (by omega), cGetS2_lt _ (by omega), show ((2 - 0 : ℕ) : ℝ) = 2 by norm_num]
    dsimp; simp only [Nat.cast_zero, zero_mul, add_zero]; ring
  · rw [evalForms_covDeriv_dφ_tuple _ _ (m := 1) (by decide) (by omega),
      cGetS2_lt _ (by omega), cGetS2_lt _ (by omega), show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num]
    dsimp; ring
  · rw [evalForms_covDeriv_dφ_tuple _ _ (m := 1) (by decide) (by omega),
      cGetS2_lt _ (by omega), cGetS2_lt _ (by omega), show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num]
    dsimp; ring
  · rw [evalForms_covDeriv_dφ_tuple _ _ (m := 2) (by decide) (by omega),
      cGetS2_ge _ (by omega), cGetS2_lt _ (by omega), show ((2 - 2 : ℕ) : ℝ) = 0 by norm_num]
    dsimp; simp only [mul_zero, sub_zero]

private theorem evalForms_RT1_S2_formula (A₁ B₁ C₁ : C^∞⟮I_S2, uS2; ℝ⟯)
    (b : Fin 3 → Bool) (q : uS2) :
    evalForms (foulingObstruction gS2 (sphereSymmTensor1 A₁ B₁ C₁))
        (fun j ↦ sphereBasisForm (b j)) q =
      let s2 := Real.sin q.1.1 ^ 2
      let sc := Real.sin q.1.1 * Real.cos q.1.1
      let cotθ := Real.cos q.1.1 / Real.sin q.1.1
      match b 0, b 1, b 2 with
      | false, false, false => partialTheta A₁ q
      | false, false, true => s2⁻¹ * (partialPhi A₁ q - 2 * sc * B₁ q)
      | false, true, false => s2⁻¹ * (partialPhi A₁ q - 2 * sc * B₁ q)
      | true, false, false => 2 * (partialTheta B₁ q + cotθ * B₁ q) -
          s2⁻¹ * (partialPhi A₁ q - 2 * sc * B₁ q)
      | true, true, false => partialTheta C₁ q + 2 * cotθ * C₁ q
      | true, false, true => partialTheta C₁ q + 2 * cotθ * C₁ q
      | false, true, true => 2 * s2⁻¹ * (partialPhi B₁ q - sc * C₁ q + cotθ * A₁ q) -
          partialTheta C₁ q - 2 * cotθ * C₁ q
      | true, true, true => s2⁻¹ * (partialPhi C₁ q + 2 * cotθ * B₁ q) := by
  have hb' : (fun j ↦ sphereBasisForm (b j)) =
      fun j ↦ sphereBasisForm (![b 0, b 1, b 2] j) := funext fun j ↦ by fin_cases j <;> rfl
  have hu0 (b₀ b₁ b₂ : Bool) :
      (fun j : Fin 2 ↦ sphereBasisForm (Function.update (Fin.tail ![b₀, b₁, b₂])
        (0 : Fin 2) b₀ j)) = fun j ↦ sphereBasisForm (![b₀, b₂] j) := by
    ext j; fin_cases j <;> rfl
  have hu1 (b₀ b₁ b₂ : Bool) :
      (fun j : Fin 2 ↦ sphereBasisForm (Function.update (Fin.tail ![b₀, b₁, b₂])
        (1 : Fin 2) b₀ j)) = fun j ↦ sphereBasisForm (![b₁, b₀] j) := by
    ext j; fin_cases j <;> rfl
  have hut (b₀ b₁ b₂ : Bool) :
      (fun j : Fin 2 ↦ sphereBasisForm (Fin.tail ![b₀, b₁, b₂] j)) =
        fun j ↦ sphereBasisForm (![b₁, b₂] j) := by
    ext j; fin_cases j <;> rfl
  conv_lhs =>
    rw [hb', evalForms_foulingObstruction_sphereBasis, Fin.sum_univ_two,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      evalForms_covDeriv_sharp_basis, evalForms_covDeriv_sharp_basis,
      evalForms_covDeriv_sharp_basis]
  have hsin := sin_ne_zero_of_mem_U_S2 q
  have hv0 (b₀ b₁ b₂ : Bool) : ![b₀, b₁, b₂] 0 = b₀ := rfl
  have hv1 (b₀ b₁ b₂ : Bool) : ![b₀, b₁, b₂] 1 = b₁ := rfl
  have hv2 (b₀ b₁ b₂ : Bool) : ![b₀, b₁, b₂] 2 = b₂ := rfl
  rcases b 0 <;> rcases b 1 <;> rcases b 2
  · rw [hv0, hv1, hv2, hu0, hu1, hut]; dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte]; rw [evalForms_covDeriv_dθ_2]; ring
  · rw [hv0, hv1, hv2, hu0, hu1, hut]; dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [evalForms_covDeriv_dθ_2, evalForms_covDeriv_dφ_2]; field_simp [hsin]; ring
  · rw [hv0, hv1, hv2, hu0, hu1, hut]; dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [evalForms_covDeriv_dθ_2, evalForms_covDeriv_dφ_2]; field_simp [hsin]; ring
  · rw [hv0, hv1, hv2, hu0, hu1, hut]; dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [evalForms_covDeriv_dθ_2, evalForms_covDeriv_dφ_2, evalForms_covDeriv_dφ_2]
    field_simp [hsin]; ring
  · rw [hv0, hv1, hv2, hu0, hu1, hut]; dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [evalForms_covDeriv_dθ_2, evalForms_covDeriv_dθ_2, evalForms_covDeriv_dφ_2]
    field_simp [hsin]; ring
  · rw [hv0, hv1, hv2, hu0, hu1, hut]; dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [evalForms_covDeriv_dθ_2, evalForms_covDeriv_dφ_2]; field_simp [hsin]; ring
  · rw [hv0, hv1, hv2, hu0, hu1, hut]; dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [evalForms_covDeriv_dθ_2, evalForms_covDeriv_dφ_2]; field_simp [hsin]; ring
  · rw [hv0, hv1, hv2, hu0, hu1, hut]; dsimp only
    simp only [↓reduceIte]; rw [evalForms_covDeriv_dφ_2]; ring

/-- Six spanning basis evaluations of `R_{T₁}` on `{dθ, dφ}³` for `T₁ = sphereSymmTensor1 A₁ B₁ C₁`
(`ReebCosy.tex`, lines 1302–1312). -/
theorem evalForms_foulingObstruction_sphereSymmTensor1 (A₁ B₁ C₁ : C^∞⟮I_S2, uS2; ℝ⟯)
    (q : uS2) :
    let s2 := Real.sin q.1.1 ^ 2
    let sc := Real.sin q.1.1 * Real.cos q.1.1
    let cotθ := Real.cos q.1.1 / Real.sin q.1.1
    evalForms (foulingObstruction gS2 (sphereSymmTensor1 A₁ B₁ C₁)) ![dθ, dθ, dθ] q =
        partialTheta A₁ q ∧
      evalForms (foulingObstruction gS2 (sphereSymmTensor1 A₁ B₁ C₁)) ![dθ, dθ, dφ] q =
        s2⁻¹ * (partialPhi A₁ q - 2 * sc * B₁ q) ∧
      evalForms (foulingObstruction gS2 (sphereSymmTensor1 A₁ B₁ C₁)) ![dφ, dφ, dθ] q =
        partialTheta C₁ q + 2 * cotθ * C₁ q ∧
      evalForms (foulingObstruction gS2 (sphereSymmTensor1 A₁ B₁ C₁)) ![dφ, dφ, dφ] q =
        s2⁻¹ * (partialPhi C₁ q + 2 * cotθ * B₁ q) ∧
      evalForms (foulingObstruction gS2 (sphereSymmTensor1 A₁ B₁ C₁)) ![dθ, dφ, dφ] q =
        2 * s2⁻¹ * (partialPhi B₁ q - sc * C₁ q + cotθ * A₁ q) -
          partialTheta C₁ q - 2 * cotθ * C₁ q ∧
      evalForms (foulingObstruction gS2 (sphereSymmTensor1 A₁ B₁ C₁)) ![dφ, dθ, dθ] q =
        2 * (partialTheta B₁ q + cotθ * B₁ q) - s2⁻¹ * (partialPhi A₁ q - 2 * sc * B₁ q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show ![dθ, dθ, dθ] = fun j ↦ sphereBasisForm (![false, false, false] j) from
      funext fun j ↦ by fin_cases j <;> simp, evalForms_RT1_S2_formula]; rfl
  · rw [show ![dθ, dθ, dφ] = fun j ↦ sphereBasisForm (![false, false, true] j) from
      funext fun j ↦ by fin_cases j <;> simp, evalForms_RT1_S2_formula]; rfl
  · rw [show ![dφ, dφ, dθ] = fun j ↦ sphereBasisForm (![true, true, false] j) from
      funext fun j ↦ by fin_cases j <;> simp, evalForms_RT1_S2_formula]; rfl
  · rw [show ![dφ, dφ, dφ] = fun j ↦ sphereBasisForm (![true, true, true] j) from
      funext fun j ↦ by fin_cases j <;> simp, evalForms_RT1_S2_formula]; rfl
  · rw [show ![dθ, dφ, dφ] = fun j ↦ sphereBasisForm (![false, true, true] j) from
      funext fun j ↦ by fin_cases j <;> simp, evalForms_RT1_S2_formula]; rfl
  · rw [show ![dφ, dθ, dθ] = fun j ↦ sphereBasisForm (![true, false, false] j) from
      funext fun j ↦ by fin_cases j <;> simp, evalForms_RT1_S2_formula]; rfl

/-- Vanishing of `R_{T₁}` on `uS2` (`ReebCosy.tex`, line 1314):
`R_{T₁} = 0 ↔ ∃ a₁ : ℝ, A₁ = constSphere a₁ ∧ B₁ = 0 ∧ C₁ = a₁ • invSinSq`. -/
theorem foulingObstruction_sphereSymmTensor1_eq_zero_iff (A₁ B₁ C₁ : C^∞⟮I_S2, uS2; ℝ⟯) :
    foulingObstruction gS2 (sphereSymmTensor1 A₁ B₁ C₁) = 0 ↔
      ∃ a₁ : ℝ, A₁ = constSphere a₁ ∧ B₁ = 0 ∧ C₁ = a₁ • invSinSq := by
  refine ⟨fun h ↦ ?_, fun ⟨a₁, hA, hB, hC⟩ ↦ sphere_evalForms_eq_zero_of_basis fun b ↦ ?_⟩
  · have htab (q : uS2) := evalForms_foulingObstruction_sphereSymmTensor1 A₁ B₁ C₁ q
    have ev0 (α : Fin 3 → Ω¹S2) (q : uS2) :
        evalForms (foulingObstruction gS2 (sphereSymmTensor1 A₁ B₁ C₁)) α q = 0 := by
      rw [h, evalForms_zero]; rfl
    have h1 (q : uS2) : partialTheta A₁ q = 0 := by
      have hq := ev0 ![dθ, dθ, dθ] q; rwa [(htab q).1] at hq
    have h2 (q : uS2) : partialPhi A₁ q - 2 * (Real.sin q.1.1 * Real.cos q.1.1) * B₁ q = 0 := by
      have hq := ev0 ![dθ, dθ, dφ] q; rw [(htab q).2.1] at hq
      exact (mul_eq_zero.mp hq).resolve_left
        (inv_ne_zero (pow_ne_zero 2 (sin_ne_zero_of_mem_U_S2 q)))
    have h3 (q : uS2) : partialTheta C₁ q + 2 * (Real.cos q.1.1 / Real.sin q.1.1) * C₁ q = 0 := by
      have hq := ev0 ![dφ, dφ, dθ] q; rwa [(htab q).2.2.1] at hq
    have h5 (q : uS2) :
        partialPhi B₁ q - Real.sin q.1.1 * Real.cos q.1.1 * C₁ q +
          (Real.cos q.1.1 / Real.sin q.1.1) * A₁ q = 0 := by
      have hq := ev0 ![dθ, dφ, dφ] q; rw [(htab q).2.2.2.2.1] at hq
      have h3q := h3 q
      have hq' : 2 * (Real.sin q.1.1 ^ 2)⁻¹ *
          (partialPhi B₁ q - Real.sin q.1.1 * Real.cos q.1.1 * C₁ q +
            (Real.cos q.1.1 / Real.sin q.1.1) * A₁ q) = 0 := by linarith
      exact (mul_eq_zero.mp hq').resolve_left
        (mul_ne_zero two_ne_zero (inv_ne_zero (pow_ne_zero 2 (sin_ne_zero_of_mem_U_S2 q))))
    have h6 (q : uS2) : partialTheta B₁ q + (Real.cos q.1.1 / Real.sin q.1.1) * B₁ q = 0 := by
      have hq := ev0 ![dφ, dθ, dθ] q; rw [(htab q).2.2.2.2.2, h2 q, mul_zero, sub_zero] at hq
      linarith
    have h4 (q : uS2) : partialPhi C₁ q + 2 * (Real.cos q.1.1 / Real.sin q.1.1) * B₁ q = 0 := by
      have hq := ev0 ![dφ, dφ, dφ] q; rw [(htab q).2.2.2.1] at hq
      exact (mul_eq_zero.mp hq).resolve_left
        (inv_ne_zero (pow_ne_zero 2 (sin_ne_zero_of_mem_U_S2 q)))
    obtain ⟨hA_ode, hAφ⟩ := eq_const_div_sin_pow_of_ode A₁ 0
      (fun q ↦ by simpa using h1 q)
      (fun φ ↦ by simpa [Real.cos_pi_div_two] using h2 ⟨(Real.pi / 2, φ), mem_U_S2_half_pi φ⟩)
    obtain ⟨hB_ode, hBφ⟩ := eq_const_div_sin_pow_of_ode B₁ 1
      (fun q ↦ by simpa using h6 q)
      (fun φ ↦ by simpa [Real.cos_pi_div_two] using h5 ⟨(Real.pi / 2, φ), mem_U_S2_half_pi φ⟩)
    obtain ⟨hC_ode, _⟩ := eq_const_div_sin_pow_of_ode C₁ 2
      (fun q ↦ by simpa using h3 q)
      (fun φ ↦ by simpa [Real.cos_pi_div_two] using h4 ⟨(Real.pi / 2, φ), mem_U_S2_half_pi φ⟩)
    let a₁ := A₁ ⟨(Real.pi / 2, 0), mem_U_S2_half_pi 0⟩
    let q₄ : uS2 := ⟨(Real.pi / 4, 0), mem_U_S2_quarter_pi 0⟩
    have hsqrt : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsc4 : Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) = 1 / 2 := by
      rw [Real.sin_pi_div_four, Real.cos_pi_div_four]; nlinarith
    have hsin4 : Real.sin (Real.pi / 4) ≠ 0 := by rw [Real.sin_pi_div_four]; positivity
    have hsin4sq : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
      rw [Real.sin_pi_div_four]; nlinarith
    have hcot4 : Real.cos (Real.pi / 4) / Real.sin (Real.pi / 4) = 1 := by
      rw [Real.sin_pi_div_four, Real.cos_pi_div_four, div_self (by positivity)]
    have hB0 : B₁ ⟨(Real.pi / 2, 0), mem_U_S2_half_pi 0⟩ = 0 := by
      have hq4 := h2 q₄; rw [hAφ q₄, hB_ode q₄] at hq4
      change 0 - 2 * (Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4)) *
        (B₁ ⟨(Real.pi / 2, 0), mem_U_S2_half_pi 0⟩ / Real.sin (Real.pi / 4) ^ 1) = 0 at hq4
      rw [hsc4, pow_one] at hq4
      exact (div_eq_zero_iff.mp (by linarith)).resolve_right hsin4
    have hC0 : C₁ ⟨(Real.pi / 2, 0), mem_U_S2_half_pi 0⟩ = a₁ := by
      have hq4 := h5 q₄; rw [hBφ q₄, hC_ode q₄, hA_ode q₄] at hq4
      change 0 - (Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4)) *
        (C₁ ⟨(Real.pi / 2, 0), mem_U_S2_half_pi 0⟩ / Real.sin (Real.pi / 4) ^ 2) +
        (Real.cos (Real.pi / 4) / Real.sin (Real.pi / 4)) * (a₁ / Real.sin (Real.pi / 4) ^ 0) = 0
        at hq4
      rw [hsc4, hsin4sq, hcot4, pow_zero, div_one] at hq4; linarith
    refine ⟨a₁, ContMDiffMap.ext fun q ↦ by simpa using hA_ode q,
      ContMDiffMap.ext fun q ↦ by rw [hB_ode q, hB0]; simp,
      ContMDiffMap.ext fun q ↦ by rw [hC_ode q, hC0]; simp [invSinSq_apply, div_eq_mul_inv]⟩
  · subst hA; subst hB; subst hC; ext q
    rw [evalForms_RT1_S2_formula, ContMDiffMap.coe_zero, Pi.zero_apply]
    have hsin := sin_ne_zero_of_mem_U_S2 q
    have hθ_c : partialTheta (⇑(constSphere a₁)) q = 0 := by
      rw [show (⇑(constSphere a₁) : uS2 → ℝ) = fun _ ↦ a₁ from
        funext (constSphere_apply _), partialTheta_const]
    have hφ_c : partialPhi (⇑(constSphere a₁)) q = 0 := by
      rw [show (⇑(constSphere a₁) : uS2 → ℝ) = fun _ ↦ a₁ from
        funext (constSphere_apply _), partialPhi_const]
    have hθ_0 : partialTheta (0 : uS2 → ℝ) q = 0 := partialTheta_const 0 q
    have hφ_0 : partialPhi (0 : uS2 → ℝ) q = 0 := partialPhi_const 0 q
    have hθ_inv : partialTheta (⇑(a₁ • invSinSq)) q =
        -(2 * a₁ * Real.cos q.1.1 / Real.sin q.1.1 ^ 3) := by
      have hfn : (⇑(a₁ • invSinSq) : uS2 → ℝ) = fun y ↦ a₁ * (Real.sin y.1.1 ^ 2)⁻¹ :=
        funext fun y ↦ by simp [invSinSq_apply]
      rw [hfn, partialTheta_const_mul_inv_sin_pow]; ring
    have hφ_inv : partialPhi (⇑(a₁ • invSinSq)) q = 0 :=
      partialPhi_eq_zero_of_eq_div_sin_pow a₁ 2
        (fun y ↦ by simp [invSinSq_apply, div_eq_mul_inv]) q
    cases b 0 <;> cases b 1 <;> cases b 2
    · exact hθ_c
    · rw [hφ_c]; ring
    · rw [hφ_c]; ring
    · rw [hφ_0, hθ_inv, ContMDiffMap.coe_smul, Pi.smul_apply, invSinSq_apply, constSphere_apply,
        smul_eq_mul]; field_simp [hsin]; ring
    · rw [hθ_0, hφ_c]; ring
    · rw [hθ_inv, ContMDiffMap.coe_smul, Pi.smul_apply, invSinSq_apply, smul_eq_mul]
      field_simp [hsin]; ring
    · rw [hθ_inv, ContMDiffMap.coe_smul, Pi.smul_apply, invSinSq_apply, smul_eq_mul]
      field_simp [hsin]; ring
    · rw [hφ_inv]; ring

/-- Automatic closedness `d(♭(i_{dV} T₁)) = 0` (`a₁ d(dV) = 0`) when `T₁ = (a₁, 0, a₁ / sin² θ)`
(`ReebCosy.tex`, line 1317). -/
theorem isClosed_flat_contractFirst_sphereSymmTensor1_const
    (V : C^∞⟮I_S2, uS2; ℝ⟯) (a₁ : ℝ) :
    (flatTensorOne gS2
      (contractFirst (mextDerivₗ I_S2 0 (SmoothForm.ofFunction V))
        (sphereSymmTensor1 (constSphere a₁) 0 (a₁ • invSinSq)))).IsClosed := by
  let S := contractFirst (mextDerivₗ I_S2 0 (SmoothForm.ofFunction V))
    (sphereSymmTensor1 (constSphere a₁) 0 (a₁ • invSinSq))
  have hS : S = ofVectorField (evalForms S ![dθ] • dθVf + evalForms S ![dφ] • dφVf) :=
    eq_sphereVectorField S
  have hev (α : Fin 1 → Ω¹S2) (q : uS2) :
      evalForms S α q =
        vectorFieldDerivation dθVf V q *
            evalForms (sphereSymmTensor1 (constSphere a₁) 0 (a₁ • invSinSq)) (Fin.cons dθ α) q +
          vectorFieldDerivation dφVf V q *
            evalForms (sphereSymmTensor1 (constSphere a₁) 0 (a₁ • invSinSq)) (Fin.cons dφ α) q := by
    change evalForms (contractFirst (mextDerivₗ I_S2 0 (SmoothForm.ofFunction V)) _) α q = _
    rw [mextDeriv_ofFunction_eq_S2 V, contractFirst_add_left, contractFirst_smul_contMDiffMap_left,
      contractFirst_smul_contMDiffMap_left, evalForms_add, evalForms_smul_contMDiffMap,
      evalForms_smul_contMDiffMap, evalForms_contractFirst, evalForms_contractFirst]
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply]
  have hF1 : evalForms S ![dθ] = a₁ • vectorFieldDerivation dθVf V := by
    ext q
    rw [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, hev ![dθ] q]
    have hθθ : Fin.cons dθ ![dθ] = fun j : Fin 2 ↦ sphereBasisForm (![false, false] j) :=
      funext fun j ↦ by fin_cases j <;> simp
    have hφθ : Fin.cons dφ ![dθ] = fun j : Fin 2 ↦ sphereBasisForm (![true, false] j) :=
      funext fun j ↦ by fin_cases j <;> simp
    rw [hθθ, hφθ, evalForms_sphereSymmTensor1_bool, evalForms_sphereSymmTensor1_bool,
      ← partialTheta_eq_vectorFieldDerivation, ← partialPhi_eq_vectorFieldDerivation]
    simp [constSphere_apply]; ring
  have hF2 : evalForms S ![dφ] * sinSq = a₁ • vectorFieldDerivation dφVf V := by
    ext q; simp only [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.coe_smul, Pi.smul_apply,
      smul_eq_mul, hev ![dφ] q]
    have hθφ : Fin.cons dθ ![dφ] = fun j : Fin 2 ↦ sphereBasisForm (![false, true] j) :=
      funext fun j ↦ by fin_cases j <;> simp
    have hφφ : Fin.cons dφ ![dφ] = fun j : Fin 2 ↦ sphereBasisForm (![true, true] j) :=
      funext fun j ↦ by fin_cases j <;> simp
    rw [hθφ, hφφ, evalForms_sphereSymmTensor1_bool, evalForms_sphereSymmTensor1_bool,
      ← partialTheta_eq_vectorFieldDerivation, ← partialPhi_eq_vectorFieldDerivation]
    have hsin := sin_ne_zero_of_mem_U_S2 q
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Bool.false_eq_true, ↓reduceIte, zero_add,
      Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, ContMDiffMap.coe_zero,
      Pi.zero_apply, mul_zero, Fin.reduceFinMk, Matrix.cons_val, ContMDiffMap.coe_smul,
      Pi.smul_apply, invSinSq_apply, smul_eq_mul, sinSq_apply]
    rw [show partialPhi V q * (a₁ * (Real.sin q.1.1 ^ 2)⁻¹) * Real.sin q.1.1 ^ 2 =
        a₁ * partialPhi V q * ((Real.sin q.1.1 ^ 2)⁻¹ * Real.sin q.1.1 ^ 2) by ring,
      inv_mul_cancel₀ (pow_ne_zero 2 hsin), mul_one]
  have heq : flatTensorOne gS2 S = a₁ • mextDerivₗ I_S2 0 (SmoothForm.ofFunction V) := by
    have hfl : flatTensorOne gS2 S =
        evalForms S ![dθ] • dθ + (evalForms S ![dφ] * sinSq) • dφ := by
      nth_rw 1 [hS]
      rw [flatTensorOne_ofVectorField, flatVectorField_add, flatVectorField_smul_contMDiffMap,
        flatVectorField_smul_contMDiffMap, flatVectorField_dθ_vf, flatVectorField_dφ_vf,
        ← smul_assoc, smul_eq_mul]
    rw [hfl, hF1, hF2, mextDeriv_ofFunction_eq_S2 V]
    apply degreeOneEquiv.injective; ext q v
    simp only [map_add, map_smul, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
      ContMDiffSection.coe_add, ContMDiffSection.coe_smul, Pi.add_apply,
      ContMDiffSection.smul_apply, ContMDiffMap.coe_smul, Pi.smul_apply, add_apply, smul_apply,
      smul_eq_mul]
    ring
  change (flatTensorOne gS2 S).IsClosed
  rw [heq, isClosed_iff_mextDerivₗ_eq_zero, LinearMap.map_smul,
    (isClosed_iff_mextDerivₗ_eq_zero _).mp (isClosed_mextDerivₗ _), smul_zero]

/-- **Degree-1 characterization on `uS2`** (`ReebCosy.tex`, line 1321):
`Ψ_{T₀} + Ψ_{T₁}` is a fouling map for `H = (1/2)(p_θ² + p_φ² / sin² θ) + V` iff `T₀` satisfies
Eq. (6.7) and `∃ a₁ : ℝ, A₁ = constSphere a₁ ∧ B₁ = 0 ∧ C₁ = a₁ • invSinSq`. -/
theorem isFoulingMap_S2_deg1_iff (V A₀ B₀ A₁ B₁ C₁ : C^∞⟮I_S2, uS2; ℝ⟯) :
    IsFoulingMap (mechanicalHamiltonian gS2 V)
        (bundleMapOfTensor gS2 (ofVectorField (A₀ • dθVf + B₀ • dφVf)) +
          bundleMapOfTensor gS2 (sphereSymmTensor1 A₁ B₁ C₁)) ↔
      (∀ q : uS2, partialPhi A₀ q - Real.sin q.1.1 ^ 2 * partialTheta B₀ q -
        Real.sin (2 * q.1.1) * B₀ q = 0) ∧
        ∃ a₁ : ℝ, A₁ = constSphere a₁ ∧ B₁ = 0 ∧ C₁ = a₁ • invSinSq := by
  let T : (k : ℕ) → 𝒯S2 (k + 1)
    | 0 => ofVectorField (A₀ • dθVf + B₀ • dφVf)
    | 1 => sphereSymmTensor1 A₁ B₁ C₁
    | _ + 2 => 0
  have hT : ∀ k ≤ 1, (T k).IsSymmetric := fun k hk ↦ by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact isSymmetric_of_le_one le_rfl _
    · exact isSymmetric_sphereSymmTensor1 _ _ _
  have hsum : ∑ k ∈ Finset.range (1 + 1), bundleMapOfTensor gS2 (T k) =
      bundleMapOfTensor gS2 (ofVectorField (A₀ • dθVf + B₀ • dφVf)) +
        bundleMapOfTensor gS2 (sphereSymmTensor1 A₁ B₁ C₁) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
  rw [← hsum, isFoulingMap_poly_iff gS2 le_rfl T hT V]
  constructor
  · rintro ⟨_, ⟨hR1, h0⟩, _⟩
    exact ⟨(foulingObstruction_S2_ofVectorField_eq_zero_iff A₀ B₀).mp h0,
      (foulingObstruction_sphereSymmTensor1_eq_zero_iff A₁ B₁ C₁).mp hR1⟩
  · rintro ⟨h0, a₁, rfl, rfl, rfl⟩
    refine ⟨fun k hk ↦ absurd hk (by omega), ⟨?_, ?_⟩, ?_⟩
    · exact (foulingObstruction_sphereSymmTensor1_eq_zero_iff _ _ _).mpr ⟨a₁, rfl, rfl, rfl⟩
    · exact (foulingObstruction_S2_ofVectorField_eq_zero_iff A₀ B₀).mpr h0
    · exact isClosed_flat_contractFirst_sphereSymmTensor1_const V a₁

/-- Momentum coordinates `(p_θ, p_φ)` of `Ψ_{T₁}` for `T₁ = sphereSymmTensor1 A₁ B₁ C₁`. -/
theorem S2_deg1_tensor_bundleMap_px_py (A₁ B₁ C₁ : C^∞⟮I_S2, uS2; ℝ⟯)
    (α : CotangentBundle I_S2 uS2) :
    pθ (bundleMapOfTensor gS2 (sphereSymmTensor1 A₁ B₁ C₁) α) =
        A₁ α.proj * pθ α + B₁ α.proj * pφ α ∧
      pφ (bundleMapOfTensor gS2 (sphereSymmTensor1 A₁ B₁ C₁) α) =
        Real.sin α.proj.1.1 ^ 2 * (B₁ α.proj * pθ α + C₁ α.proj * pφ α) := by
  have hgθ : gS2 α.proj (dθVf α.proj) = degreeOneEquiv dθ α.proj := by
    ext v; simp [g_S2_apply]
  have hgφ : gS2 α.proj (dφVf α.proj) = Real.sin α.proj.1.1 ^ 2 • degreeOneEquiv dφ α.proj := by
    ext v; simp [g_S2_apply]
  refine ⟨?_, ?_⟩
  · rw [pθ_bundleMapOverId_apply, bundleMapOfTensor_fiberMap_apply, sphereSymmTensor1_def,
      sphereSymmTensor_snoc,
      show (fun m : Fin 2 ↦ ![A₁, B₁, C₁] ⟨m.val, by omega⟩) = ![A₁, B₁] from
        funext fun m ↦ by fin_cases m <;> rfl,
      show (fun m : Fin 2 ↦ ![A₁, B₁, C₁] ⟨m.val + 1, by omega⟩) = ![B₁, C₁] from
        funext fun m ↦ by fin_cases m <;> rfl,
      sphereSymmTensor_repeat1, sphereSymmTensor_repeat1, hgθ]
    simp [Nat.factorial]
  · rw [pφ_bundleMapOverId_apply, bundleMapOfTensor_fiberMap_apply, sphereSymmTensor1_def,
      sphereSymmTensor_snoc,
      show (fun m : Fin 2 ↦ ![A₁, B₁, C₁] ⟨m.val, by omega⟩) = ![A₁, B₁] from
        funext fun m ↦ by fin_cases m <;> rfl,
      show (fun m : Fin 2 ↦ ![A₁, B₁, C₁] ⟨m.val + 1, by omega⟩) = ![B₁, C₁] from
        funext fun m ↦ by fin_cases m <;> rfl,
      sphereSymmTensor_repeat1, sphereSymmTensor_repeat1, hgφ]
    simp [Nat.factorial]; ring

/-- Coordinate formula for `Ψ_{T₀} + Ψ_{T₁}` on `T* uS2` (`ReebCosy.tex`, line 1323):
`Ψ_T(θ, φ, p_θ, p_φ) = (θ, φ, A₀ + a₁ p_θ, B₀ sin² θ + a₁ p_φ)`. -/
theorem S2_deg1_bundleMap_apply (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₁ : ℝ)
    (α : CotangentBundle I_S2 uS2) :
    let Ψ := bundleMapOfTensor gS2 (ofVectorField (A₀ • dθVf + B₀ • dφVf)) +
      bundleMapOfTensor gS2 (sphereSymmTensor1 (constSphere a₁) 0 (a₁ • invSinSq))
    (Ψ α).proj = α.proj ∧
      pθ (Ψ α) = A₀ α.proj + a₁ * pθ α ∧
      pφ (Ψ α) = B₀ α.proj * Real.sin α.proj.1.1 ^ 2 + a₁ * pφ α := by
  intro Ψ
  have h0 := S2_deg0_bundleMap_px_py A₀ B₀ α
  have h1 := S2_deg1_tensor_bundleMap_px_py (constSphere a₁) 0 (a₁ • invSinSq) α
  have hsin := sin_ne_zero_of_mem_U_S2 α.proj
  refine ⟨BundleMapOverId.proj_apply Ψ α, ?_, ?_⟩
  · rw [pθ_bundleMapOverId_apply]; dsimp [Ψ]; rw [BundleMapOverId.add_fiberMap, add_apply,
      ← pθ_bundleMapOverId_apply, ← pθ_bundleMapOverId_apply, h0.1, h1.1]; simp
  · rw [pφ_bundleMapOverId_apply]; dsimp [Ψ]; rw [BundleMapOverId.add_fiberMap, add_apply,
      ← pφ_bundleMapOverId_apply, ← pφ_bundleMapOverId_apply, h0.2, h1.2]
    simp only [ContMDiffMap.coe_zero, Pi.zero_apply, ContMDiffMap.coe_smul, Pi.smul_apply,
      invSinSq_apply, smul_eq_mul, zero_mul, zero_add]
    field_simp [hsin]

/-- Pullback symplectic identity `Ψ_T^* ω = a₁ ω` for a degree-1 fouling map on `uS2`
(`ReebCosy.tex`, line 1325). -/
theorem pulledBackSymplecticForm_S2_deg1 {A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯} (a₁ : ℝ)
    (h0 : ∀ q : uS2, partialPhi A₀ q - Real.sin q.1.1 ^ 2 * partialTheta B₀ q -
      Real.sin (2 * q.1.1) * B₀ q = 0) :
    pulledBackSymplecticForm
        (bundleMapOfTensor gS2 (ofVectorField (A₀ • dθVf + B₀ • dφVf)) +
          bundleMapOfTensor gS2 (sphereSymmTensor1 (constSphere a₁) 0 (a₁ • invSinSq))) =
      a₁ • CotangentBundle.symplecticForm I_S2 uS2 := by
  have hclosed := (isClosed_flatVectorField_S2_iff A₀ B₀).mpr h0
  have hω₀ := (isClosed_flat_pulledBackSymplecticForm_eq_zero gS2 hclosed).1
  have hid : bundleMapOfTensor gS2 (sphereSymmTensor1 (constSphere a₁) 0 (a₁ • invSinSq)) =
      a₁ • BundleMapOverId.idMap := by
    ext α v
    have h1 := S2_deg1_tensor_bundleMap_px_py (constSphere a₁) 0 (a₁ • invSinSq) α
    have hsin := sin_ne_zero_of_mem_U_S2 α.proj
    have hp1 : ((bundleMapOfTensor gS2
        (sphereSymmTensor1 (constSphere a₁) 0 (a₁ • invSinSq))).fiberMap α) (dθVf α.proj) =
        (a₁ • α.2) (dθVf α.proj) := by
      rw [← pθ_bundleMapOverId_apply, h1.1]; simp [← pθ_apply]
    have hp2 : ((bundleMapOfTensor gS2
        (sphereSymmTensor1 (constSphere a₁) 0 (a₁ • invSinSq))).fiberMap α) (dφVf α.proj) =
        (a₁ • α.2) (dφVf α.proj) := by
      rw [← pφ_bundleMapOverId_apply, h1.2]
      simp only [ContMDiffMap.coe_zero, Pi.zero_apply, ContMDiffMap.coe_smul, Pi.smul_apply,
        invSinSq_apply, smul_eq_mul, zero_mul, zero_add, smul_apply, ← pφ_apply]
      field_simp [hsin]
    rw [covector_eq_dθ_dφ α.proj ((bundleMapOfTensor gS2 _).fiberMap α), hp1, hp2,
      BundleMapOverId.smul_fiberMap, BundleMapOverId.idMap_fiberMap]
    conv_rhs => rw [covector_eq_dθ_dφ α.proj (a₁ • α.2)]
  rw [pulledBackSymplecticForm_add, hω₀, zero_add, hid, pulledBackSymplecticForm_smul,
    pulledBackSymplecticForm_idMap]

end SphereDeg0AndDeg1

/-! ### Section 6.2: Degree 2 (`R_{T₂} = 0 ↔ T₂ = 0`) on `uS2` -/

section SphereDeg2

local notation "I_S2" => 𝓘(ℝ, ℝ × ℝ)
local notation "Ω¹S2" => SmoothForm 𝓘(ℝ, ℝ × ℝ) uS2 ℝ 1
local notation "𝒯S2" => ContravariantTensor 𝓘(ℝ, ℝ × ℝ) uS2

/-- All 8 covariant-derivative PDEs `∇_{∂_θ} T₂` and `∇_{∂_φ} T₂` for `T₂ = sphereSymmTensor2
A₂ B₂ C₂ D₂` (`ReebCosy.tex`, lines 1353–1360). -/
theorem evalForms_covDerivTensor_sphereSymmTensor2 (A₂ B₂ C₂ D₂ : C^∞⟮I_S2, uS2; ℝ⟯) (q : uS2) :
    let cotθ := Real.cos q.1.1 / Real.sin q.1.1
    let sc := Real.sin q.1.1 * Real.cos q.1.1
    (evalForms (covDerivTensor gS2 dθVf (sphereSymmTensor2 A₂ B₂ C₂ D₂)) ![dθ, dθ, dθ] q =
        partialTheta A₂ q ∧
      evalForms (covDerivTensor gS2 dθVf (sphereSymmTensor2 A₂ B₂ C₂ D₂)) ![dθ, dθ, dφ] q =
        partialTheta B₂ q + cotθ * B₂ q ∧
      evalForms (covDerivTensor gS2 dθVf (sphereSymmTensor2 A₂ B₂ C₂ D₂)) ![dθ, dφ, dφ] q =
        partialTheta C₂ q + 2 * cotθ * C₂ q ∧
      evalForms (covDerivTensor gS2 dθVf (sphereSymmTensor2 A₂ B₂ C₂ D₂)) ![dφ, dφ, dφ] q =
        partialTheta D₂ q + 3 * cotθ * D₂ q) ∧
      (evalForms (covDerivTensor gS2 dφVf (sphereSymmTensor2 A₂ B₂ C₂ D₂)) ![dθ, dθ, dθ] q =
        partialPhi A₂ q - 3 * sc * B₂ q ∧
      evalForms (covDerivTensor gS2 dφVf (sphereSymmTensor2 A₂ B₂ C₂ D₂)) ![dθ, dθ, dφ] q =
        partialPhi B₂ q - 2 * sc * C₂ q + cotθ * A₂ q ∧
      evalForms (covDerivTensor gS2 dφVf (sphereSymmTensor2 A₂ B₂ C₂ D₂)) ![dθ, dφ, dφ] q =
        partialPhi C₂ q - sc * D₂ q + 2 * cotθ * B₂ q ∧
      evalForms (covDerivTensor gS2 dφVf (sphereSymmTensor2 A₂ B₂ C₂ D₂)) ![dφ, dφ, dφ] q =
        partialPhi D₂ q + 3 * cotθ * C₂ q) := by
  have hd0 : ![dθ, dθ, dθ] = fun j : Fin 3 ↦ sphereBasisForm (![false, false, false] j) :=
    funext fun j ↦ by fin_cases j <;> simp
  have hd1 : ![dθ, dθ, dφ] = fun j : Fin 3 ↦ sphereBasisForm (![false, false, true] j) :=
    funext fun j ↦ by fin_cases j <;> simp
  have hd2 : ![dθ, dφ, dφ] = fun j : Fin 3 ↦ sphereBasisForm (![false, true, true] j) :=
    funext fun j ↦ by fin_cases j <;> simp
  have hd3 : ![dφ, dφ, dφ] = fun j : Fin 3 ↦ sphereBasisForm (![true, true, true] j) :=
    funext fun j ↦ by fin_cases j <;> simp
  rw [sphereSymmTensor2_def]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hd0, evalForms_covDeriv_dθ_tuple _ _ (m := 0) (by decide) (by omega)]; norm_num
  · rw [hd1, evalForms_covDeriv_dθ_tuple _ _ (m := 1) (by decide) (by omega)]; norm_num
  · rw [hd2, evalForms_covDeriv_dθ_tuple _ _ (m := 2) (by decide) (by omega)]; norm_num
  · rw [hd3, evalForms_covDeriv_dθ_tuple _ _ (m := 3) (by decide) (by omega)]; norm_num
  · rw [hd0, evalForms_covDeriv_dφ_tuple _ _ (m := 0) (by decide) (by omega),
      cGetS2_lt _ (by omega), cGetS2_lt _ (by omega)]
    dsimp; norm_num
  · rw [hd1, evalForms_covDeriv_dφ_tuple _ _ (m := 1) (by decide) (by omega),
      cGetS2_lt _ (by omega), cGetS2_lt _ (by omega)]
    dsimp; norm_num
  · rw [hd2, evalForms_covDeriv_dφ_tuple _ _ (m := 2) (by decide) (by omega),
      cGetS2_lt _ (by omega), cGetS2_lt _ (by omega)]
    dsimp; norm_num
  · rw [hd3, evalForms_covDeriv_dφ_tuple _ _ (m := 3) (by decide) (by omega),
      cGetS2_ge _ (by omega), cGetS2_lt _ (by omega)]
    dsimp; norm_num

private theorem sphereSymmTensor2_zero_eq :
    sphereSymmTensor2 (0 : C^∞⟮I_S2, uS2; ℝ⟯) 0 0 0 = 0 :=
  sphere_evalForms_eq_zero_of_basis fun b ↦ by
    ext q
    rw [sphereSymmTensor2_def, evalForms_sphereSymmTensor_basis, ContMDiffMap.coe_zero,
      Pi.zero_apply]
    have h4 : ∀ m : Fin 4, (![(0 : C^∞⟮I_S2, uS2; ℝ⟯), 0, 0, 0] m) q = 0 :=
      fun m ↦ by fin_cases m <;> rfl
    exact h4 _

/-- **Degree-2 vanishing theorem** (`ReebCosy.tex`, line 1363): on `(uS2, gS2)`,
`R_{T₂} = 0 ↔ A₂ = 0 ∧ B₂ = 0 ∧ C₂ = 0 ∧ D₂ = 0`. -/
theorem foulingObstruction_sphereSymmTensor2_eq_zero_iff (A₂ B₂ C₂ D₂ : C^∞⟮I_S2, uS2; ℝ⟯) :
    foulingObstruction gS2 (sphereSymmTensor2 A₂ B₂ C₂ D₂) = 0 ↔
      A₂ = 0 ∧ B₂ = 0 ∧ C₂ = 0 ∧ D₂ = 0 := by
  rw [foulingObstruction_eq_zero_iff_forall_covDerivTensor gS2
    (isSymmetric_sphereSymmTensor2 _ _ _ _) (by decide)]
  refine ⟨fun h ↦ ?_, fun ⟨hA, hB, hC, hD⟩ ↦ ?_⟩
  · have hcθ (α : Fin 3 → Ω¹S2) (q : uS2) :
        evalForms (covDerivTensor gS2 dθVf (sphereSymmTensor2 A₂ B₂ C₂ D₂)) α q = 0 := by
      rw [h dθVf, evalForms_zero]; rfl
    have hcφ (α : Fin 3 → Ω¹S2) (q : uS2) :
        evalForms (covDerivTensor gS2 dφVf (sphereSymmTensor2 A₂ B₂ C₂ D₂)) α q = 0 := by
      rw [h dφVf, evalForms_zero]; rfl
    have htab (q : uS2) := evalForms_covDerivTensor_sphereSymmTensor2 A₂ B₂ C₂ D₂ q
    have e1 (q : uS2) : partialTheta A₂ q = 0 := by
      have hq := hcθ ![dθ, dθ, dθ] q; rwa [(htab q).1.1] at hq
    have e2 (q : uS2) : partialTheta B₂ q + (Real.cos q.1.1 / Real.sin q.1.1) * B₂ q = 0 := by
      have hq := hcθ ![dθ, dθ, dφ] q; rwa [(htab q).1.2.1] at hq
    have e3 (q : uS2) :
        partialTheta C₂ q + 2 * (Real.cos q.1.1 / Real.sin q.1.1) * C₂ q = 0 := by
      have hq := hcθ ![dθ, dφ, dφ] q; rwa [(htab q).1.2.2.1] at hq
    have e4 (q : uS2) :
        partialTheta D₂ q + 3 * (Real.cos q.1.1 / Real.sin q.1.1) * D₂ q = 0 := by
      have hq := hcθ ![dφ, dφ, dφ] q; rwa [(htab q).1.2.2.2] at hq
    have f1 (q : uS2) : partialPhi A₂ q - 3 * (Real.sin q.1.1 * Real.cos q.1.1) * B₂ q = 0 := by
      have hq := hcφ ![dθ, dθ, dθ] q; rwa [(htab q).2.1] at hq
    have f2 (q : uS2) :
        partialPhi B₂ q - 2 * (Real.sin q.1.1 * Real.cos q.1.1) * C₂ q +
          (Real.cos q.1.1 / Real.sin q.1.1) * A₂ q = 0 := by
      have hq := hcφ ![dθ, dθ, dφ] q; rwa [(htab q).2.2.1] at hq
    have f3 (q : uS2) :
        partialPhi C₂ q - (Real.sin q.1.1 * Real.cos q.1.1) * D₂ q +
          2 * (Real.cos q.1.1 / Real.sin q.1.1) * B₂ q = 0 := by
      have hq := hcφ ![dθ, dφ, dφ] q; rwa [(htab q).2.2.2.1] at hq
    have f4 (q : uS2) : partialPhi D₂ q + 3 * (Real.cos q.1.1 / Real.sin q.1.1) * C₂ q = 0 := by
      have hq := hcφ ![dφ, dφ, dφ] q; rwa [(htab q).2.2.2.2] at hq
    obtain ⟨hA_ode, hA_φ⟩ := eq_const_div_sin_pow_of_ode A₂ 0
      (fun q ↦ by simpa using e1 q)
      (fun φ ↦ by simpa [Real.cos_pi_div_two] using f1 ⟨(Real.pi / 2, φ), mem_U_S2_half_pi φ⟩)
    obtain ⟨hB_ode, hB_φ⟩ := eq_const_div_sin_pow_of_ode B₂ 1
      (fun q ↦ by simpa using e2 q)
      (fun φ ↦ by simpa [Real.cos_pi_div_two] using f2 ⟨(Real.pi / 2, φ), mem_U_S2_half_pi φ⟩)
    obtain ⟨hC_ode, hC_φ⟩ := eq_const_div_sin_pow_of_ode C₂ 2
      (fun q ↦ by simpa using e3 q)
      (fun φ ↦ by simpa [Real.cos_pi_div_two] using f3 ⟨(Real.pi / 2, φ), mem_U_S2_half_pi φ⟩)
    obtain ⟨hD_ode, hD_φ⟩ := eq_const_div_sin_pow_of_ode D₂ 3
      (fun q ↦ by simpa using e4 q)
      (fun φ ↦ by simpa [Real.cos_pi_div_two] using f4 ⟨(Real.pi / 2, φ), mem_U_S2_half_pi φ⟩)
    let q₄ : uS2 := ⟨(Real.pi / 4, 0), mem_U_S2_quarter_pi 0⟩
    have hsin4 : Real.sin (Real.pi / 4) ≠ 0 := by rw [Real.sin_pi_div_four]; positivity
    have hsqrt : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsc4 : Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) = 1 / 2 := by
      rw [Real.sin_pi_div_four, Real.cos_pi_div_four]; nlinarith
    have hsin4sq : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
      rw [Real.sin_pi_div_four]; nlinarith
    have hcot4 : Real.cos (Real.pi / 4) / Real.sin (Real.pi / 4) = 1 := by
      rw [Real.sin_pi_div_four, Real.cos_pi_div_four, div_self (by positivity)]
    have hb2_0 : B₂ ⟨(Real.pi / 2, 0), mem_U_S2_half_pi 0⟩ = 0 := by
      have h := f1 q₄; rw [hA_φ q₄, hB_ode q₄] at h
      change 0 - 3 * (Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4)) *
        (B₂ ⟨(Real.pi / 2, 0), mem_U_S2_half_pi 0⟩ / Real.sin (Real.pi / 4) ^ 1) = 0 at h
      rw [hsc4, pow_one] at h
      exact (div_eq_zero_iff.mp (by linarith)).resolve_right hsin4
    have hc2_0 : C₂ ⟨(Real.pi / 2, 0), mem_U_S2_half_pi 0⟩ = 0 := by
      have h := f4 q₄; rw [hD_φ q₄, hC_ode q₄] at h
      change 0 + 3 * (Real.cos (Real.pi / 4) / Real.sin (Real.pi / 4)) *
        (C₂ ⟨(Real.pi / 2, 0), mem_U_S2_half_pi 0⟩ / Real.sin (Real.pi / 4) ^ 2) = 0 at h
      rw [hcot4, hsin4sq] at h; linarith
    have hd2_0 : D₂ ⟨(Real.pi / 2, 0), mem_U_S2_half_pi 0⟩ = 0 := by
      have h := f3 q₄; rw [hC_φ q₄, hB_ode q₄, hb2_0, hD_ode q₄] at h
      change 0 - (Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4)) *
        (D₂ ⟨(Real.pi / 2, 0), mem_U_S2_half_pi 0⟩ / Real.sin (Real.pi / 4) ^ 3) +
        2 * _ * (0 / _) = 0 at h
      rw [hsc4, zero_div, mul_zero, add_zero] at h
      exact (div_eq_zero_iff.mp (by linarith)).resolve_right (pow_ne_zero 3 hsin4)
    have ha2_0 : A₂ ⟨(Real.pi / 2, 0), mem_U_S2_half_pi 0⟩ = 0 := by
      have h := f2 q₄; rw [hB_φ q₄, hC_ode q₄, hc2_0, hA_ode q₄] at h
      change 0 - 2 * _ * (0 / _) + (Real.cos (Real.pi / 4) / Real.sin (Real.pi / 4)) *
        (A₂ ⟨(Real.pi / 2, 0), mem_U_S2_half_pi 0⟩ / Real.sin (Real.pi / 4) ^ 0) = 0 at h
      rw [hcot4, zero_div, mul_zero, sub_zero, pow_zero, div_one] at h; linarith
    refine ⟨ContMDiffMap.ext fun q ↦ by rw [hA_ode q, ha2_0]; simp,
      ContMDiffMap.ext fun q ↦ by rw [hB_ode q, hb2_0]; simp,
      ContMDiffMap.ext fun q ↦ by rw [hC_ode q, hc2_0]; simp,
      ContMDiffMap.ext fun q ↦ by rw [hD_ode q, hd2_0]; simp⟩
  · subst hA; subst hB; subst hC; subst hD
    intro X; rw [sphereSymmTensor2_zero_eq, covDerivTensor_zero_right]

/-- Basis-free degree-2 vanishing theorem on `uS2`: any symmetric `(3, 0)`-tensor with
`R_{T₂} = 0` vanishes (`ReebCosy.tex`, line 1363). -/
theorem foulingObstruction_S2_three_eq_zero_iff {T₂ : 𝒯S2 3} (hT₂ : T₂.IsSymmetric) :
    foulingObstruction gS2 T₂ = 0 ↔ T₂ = 0 := by
  obtain ⟨⟨A₂, B₂, C₂, D₂⟩, hT_eq, _⟩ := exists_unique_sphereSymmTensor2 hT₂
  dsimp only at hT_eq
  rw [hT_eq, foulingObstruction_sphereSymmTensor2_eq_zero_iff]
  refine ⟨?_, fun h0 ↦ ?_⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact sphereSymmTensor2_zero_eq
  · have hev (b : Fin 3 → Bool) (q : uS2) :
        evalForms (sphereSymmTensor2 A₂ B₂ C₂ D₂) (fun j ↦ sphereBasisForm (b j)) q = 0 := by
      rw [h0, evalForms_zero, ContMDiffMap.coe_zero, Pi.zero_apply]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext q <;> rw [ContMDiffMap.coe_zero, Pi.zero_apply]
    · have h := hev ![false, false, false] q
      rw [evalForms_sphereSymmTensor2_bool] at h; simpa using h
    · have h := hev ![true, false, false] q
      rw [evalForms_sphereSymmTensor2_bool] at h; simpa using h
    · have h := hev ![true, true, false] q
      rw [evalForms_sphereSymmTensor2_bool] at h; simpa using h
    · have h := hev ![true, true, true] q
      rw [evalForms_sphereSymmTensor2_bool] at h; simpa using h

end SphereDeg2

/-! ### Section 6.3: Degree 3 (`R_{T₃} = 0`, `R_{T₁} = i_{dV} T₃`, `d(♭(i_{dV} T₁)) = 0`) -/

section SphereDeg3

local notation "I_S2" => 𝓘(ℝ, ℝ × ℝ)
local notation "Ω¹S2" => SmoothForm 𝓘(ℝ, ℝ × ℝ) uS2 ℝ 1
local notation "𝒯S2" => ContravariantTensor 𝓘(ℝ, ℝ × ℝ) uS2

/-- Canonical degree-3 symmetric tensor solution `sphereT3 a₃` of `R_{T₃} = 0` (Eq. (6.12),
`ReebCosy.tex`, lines 1408–1414). -/
def sphereT3 (a₃ : ℝ) : 𝒯S2 4 :=
  sphereSymmTensor3 (constSphere (3 * a₃)) 0 (a₃ • invSinSq) 0 ((3 * a₃) • invSinSqSq)

theorem sphereT3_def (a₃ : ℝ) :
    sphereT3 a₃ =
      sphereSymmTensor3 (constSphere (3 * a₃)) 0 (a₃ • invSinSq) 0 ((3 * a₃) • invSinSqSq) := by
  rfl

theorem isSymmetric_sphereT3 (a₃ : ℝ) : (sphereT3 a₃).IsSymmetric :=
  isSymmetric_sphereSymmTensor3 _ _ _ _ _

/-- All 10 covariant-derivative PDEs `∇_{∂_θ} T₃` and `∇_{∂_φ} T₃` for `T₃ = sphereSymmTensor3
A₃ B₃ C₃ D₃ F₃` (`ReebCosy.tex`, lines 1393–1402). -/
theorem evalForms_covDerivTensor_sphereSymmTensor3
    (A₃ B₃ C₃ D₃ F₃ : C^∞⟮I_S2, uS2; ℝ⟯) (q : uS2) :
    let cotθ := Real.cos q.1.1 / Real.sin q.1.1
    let sc := Real.sin q.1.1 * Real.cos q.1.1
    (evalForms (covDerivTensor gS2 dθVf (sphereSymmTensor3 A₃ B₃ C₃ D₃ F₃))
        ![dθ, dθ, dθ, dθ] q = partialTheta A₃ q ∧
      evalForms (covDerivTensor gS2 dθVf (sphereSymmTensor3 A₃ B₃ C₃ D₃ F₃))
        ![dθ, dθ, dθ, dφ] q = partialTheta B₃ q + cotθ * B₃ q ∧
      evalForms (covDerivTensor gS2 dθVf (sphereSymmTensor3 A₃ B₃ C₃ D₃ F₃))
        ![dθ, dθ, dφ, dφ] q = partialTheta C₃ q + 2 * cotθ * C₃ q ∧
      evalForms (covDerivTensor gS2 dθVf (sphereSymmTensor3 A₃ B₃ C₃ D₃ F₃))
        ![dθ, dφ, dφ, dφ] q = partialTheta D₃ q + 3 * cotθ * D₃ q ∧
      evalForms (covDerivTensor gS2 dθVf (sphereSymmTensor3 A₃ B₃ C₃ D₃ F₃))
        ![dφ, dφ, dφ, dφ] q = partialTheta F₃ q + 4 * cotθ * F₃ q) ∧
      (evalForms (covDerivTensor gS2 dφVf (sphereSymmTensor3 A₃ B₃ C₃ D₃ F₃))
        ![dθ, dθ, dθ, dθ] q = partialPhi A₃ q - 4 * sc * B₃ q ∧
      evalForms (covDerivTensor gS2 dφVf (sphereSymmTensor3 A₃ B₃ C₃ D₃ F₃))
        ![dθ, dθ, dθ, dφ] q = partialPhi B₃ q - 3 * sc * C₃ q + cotθ * A₃ q ∧
      evalForms (covDerivTensor gS2 dφVf (sphereSymmTensor3 A₃ B₃ C₃ D₃ F₃))
        ![dθ, dθ, dφ, dφ] q = partialPhi C₃ q - 2 * sc * D₃ q + 2 * cotθ * B₃ q ∧
      evalForms (covDerivTensor gS2 dφVf (sphereSymmTensor3 A₃ B₃ C₃ D₃ F₃))
        ![dθ, dφ, dφ, dφ] q = partialPhi D₃ q - sc * F₃ q + 3 * cotθ * C₃ q ∧
      evalForms (covDerivTensor gS2 dφVf (sphereSymmTensor3 A₃ B₃ C₃ D₃ F₃))
        ![dφ, dφ, dφ, dφ] q = partialPhi F₃ q + 4 * cotθ * D₃ q) := by
  have hd0 : ![dθ, dθ, dθ, dθ] =
      fun j : Fin 4 ↦ sphereBasisForm (![false, false, false, false] j) :=
    funext fun j ↦ by fin_cases j <;> simp
  have hd1 : ![dθ, dθ, dθ, dφ] = fun j : Fin 4 ↦ sphereBasisForm (![false, false, false, true] j) :=
    funext fun j ↦ by fin_cases j <;> simp
  have hd2 : ![dθ, dθ, dφ, dφ] = fun j : Fin 4 ↦ sphereBasisForm (![false, false, true, true] j) :=
    funext fun j ↦ by fin_cases j <;> simp
  have hd3 : ![dθ, dφ, dφ, dφ] = fun j : Fin 4 ↦ sphereBasisForm (![false, true, true, true] j) :=
    funext fun j ↦ by fin_cases j <;> simp
  have hd4 : ![dφ, dφ, dφ, dφ] = fun j : Fin 4 ↦ sphereBasisForm (![true, true, true, true] j) :=
    funext fun j ↦ by fin_cases j <;> simp
  rw [sphereSymmTensor3_def]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hd0, evalForms_covDeriv_dθ_tuple _ _ (m := 0) (by decide) (by omega)]; norm_num
  · rw [hd1, evalForms_covDeriv_dθ_tuple _ _ (m := 1) (by decide) (by omega)]; norm_num
  · rw [hd2, evalForms_covDeriv_dθ_tuple _ _ (m := 2) (by decide) (by omega)]; norm_num
  · rw [hd3, evalForms_covDeriv_dθ_tuple _ _ (m := 3) (by decide) (by omega)]; norm_num
  · rw [hd4, evalForms_covDeriv_dθ_tuple _ _ (m := 4) (by decide) (by omega)]; norm_num
  · rw [hd0, evalForms_covDeriv_dφ_tuple _ _ (m := 0) (by decide) (by omega),
      cGetS2_lt _ (by omega), cGetS2_lt _ (by omega)]
    dsimp; norm_num
  · rw [hd1, evalForms_covDeriv_dφ_tuple _ _ (m := 1) (by decide) (by omega),
      cGetS2_lt _ (by omega), cGetS2_lt _ (by omega)]
    dsimp; norm_num
  · rw [hd2, evalForms_covDeriv_dφ_tuple _ _ (m := 2) (by decide) (by omega),
      cGetS2_lt _ (by omega), cGetS2_lt _ (by omega)]
    dsimp
  · rw [hd3, evalForms_covDeriv_dφ_tuple _ _ (m := 3) (by decide) (by omega),
      cGetS2_lt _ (by omega), cGetS2_lt _ (by omega)]
    dsimp; norm_num
  · rw [hd4, evalForms_covDeriv_dφ_tuple _ _ (m := 4) (by decide) (by omega),
      cGetS2_ge _ (by omega), cGetS2_lt _ (by omega)]
    dsimp; norm_num

/-- **Eq. (6.12)** (`ReebCosy.tex`, line 1408):
`R_{T₃} = 0 ↔ ∃ a₃ : ℝ, A₃ = 3 a₃ ∧ B₃ = 0 ∧ C₃ = a₃ / sin² θ ∧ D₃ = 0 ∧ F₃ = 3 a₃ / sin⁴ θ`. -/
theorem foulingObstruction_sphereSymmTensor3_eq_zero_iff
    (A₃ B₃ C₃ D₃ F₃ : C^∞⟮I_S2, uS2; ℝ⟯) :
    foulingObstruction gS2 (sphereSymmTensor3 A₃ B₃ C₃ D₃ F₃) = 0 ↔
      ∃ a₃ : ℝ, A₃ = constSphere (3 * a₃) ∧ B₃ = 0 ∧ C₃ = a₃ • invSinSq ∧ D₃ = 0 ∧
        F₃ = (3 * a₃) • invSinSqSq := by
  rw [foulingObstruction_eq_zero_iff_forall_covDerivTensor gS2
    (isSymmetric_sphereSymmTensor3 _ _ _ _ _) (by decide)]
  refine ⟨fun h ↦ ?_, fun ⟨a₃, hA, hB, hC, hD, hF⟩ X ↦ ?_⟩
  · have hcθ (α : Fin 4 → Ω¹S2) (q : uS2) :
        evalForms (covDerivTensor gS2 dθVf (sphereSymmTensor3 A₃ B₃ C₃ D₃ F₃)) α q = 0 := by
      rw [h dθVf, evalForms_zero]; rfl
    have hcφ (α : Fin 4 → Ω¹S2) (q : uS2) :
        evalForms (covDerivTensor gS2 dφVf (sphereSymmTensor3 A₃ B₃ C₃ D₃ F₃)) α q = 0 := by
      rw [h dφVf, evalForms_zero]; rfl
    have htab (q : uS2) := evalForms_covDerivTensor_sphereSymmTensor3 A₃ B₃ C₃ D₃ F₃ q
    have e1 (q : uS2) : partialTheta A₃ q = 0 := by
      have hq := hcθ ![dθ, dθ, dθ, dθ] q; rwa [(htab q).1.1] at hq
    have e2 (q : uS2) : partialTheta B₃ q + (Real.cos q.1.1 / Real.sin q.1.1) * B₃ q = 0 := by
      have hq := hcθ ![dθ, dθ, dθ, dφ] q; rwa [(htab q).1.2.1] at hq
    have e3 (q : uS2) :
        partialTheta C₃ q + 2 * (Real.cos q.1.1 / Real.sin q.1.1) * C₃ q = 0 := by
      have hq := hcθ ![dθ, dθ, dφ, dφ] q; rwa [(htab q).1.2.2.1] at hq
    have e4 (q : uS2) :
        partialTheta D₃ q + 3 * (Real.cos q.1.1 / Real.sin q.1.1) * D₃ q = 0 := by
      have hq := hcθ ![dθ, dφ, dφ, dφ] q; rwa [(htab q).1.2.2.2.1] at hq
    have e5 (q : uS2) :
        partialTheta F₃ q + 4 * (Real.cos q.1.1 / Real.sin q.1.1) * F₃ q = 0 := by
      have hq := hcθ ![dφ, dφ, dφ, dφ] q; rwa [(htab q).1.2.2.2.2] at hq
    have f1 (q : uS2) : partialPhi A₃ q - 4 * (Real.sin q.1.1 * Real.cos q.1.1) * B₃ q = 0 := by
      have hq := hcφ ![dθ, dθ, dθ, dθ] q; rwa [(htab q).2.1] at hq
    have f2 (q : uS2) :
        partialPhi B₃ q - 3 * (Real.sin q.1.1 * Real.cos q.1.1) * C₃ q +
          (Real.cos q.1.1 / Real.sin q.1.1) * A₃ q = 0 := by
      have hq := hcφ ![dθ, dθ, dθ, dφ] q; rwa [(htab q).2.2.1] at hq
    have f3 (q : uS2) :
        partialPhi C₃ q - 2 * (Real.sin q.1.1 * Real.cos q.1.1) * D₃ q +
          2 * (Real.cos q.1.1 / Real.sin q.1.1) * B₃ q = 0 := by
      have hq := hcφ ![dθ, dθ, dφ, dφ] q; rwa [(htab q).2.2.2.1] at hq
    have f4 (q : uS2) :
        partialPhi D₃ q - (Real.sin q.1.1 * Real.cos q.1.1) * F₃ q +
          3 * (Real.cos q.1.1 / Real.sin q.1.1) * C₃ q = 0 := by
      have hq := hcφ ![dθ, dφ, dφ, dφ] q; rwa [(htab q).2.2.2.2.1] at hq
    have f5 (q : uS2) : partialPhi F₃ q + 4 * (Real.cos q.1.1 / Real.sin q.1.1) * D₃ q = 0 := by
      have hq := hcφ ![dφ, dφ, dφ, dφ] q; rwa [(htab q).2.2.2.2.2] at hq
    obtain ⟨hA_ode, hA_φ⟩ := eq_const_div_sin_pow_of_ode A₃ 0
      (fun q ↦ by simpa using e1 q)
      (fun φ ↦ by simpa [Real.cos_pi_div_two] using f1 ⟨(Real.pi / 2, φ), mem_U_S2_half_pi φ⟩)
    obtain ⟨hB_ode, hB_φ⟩ := eq_const_div_sin_pow_of_ode B₃ 1
      (fun q ↦ by simpa using e2 q)
      (fun φ ↦ by simpa [Real.cos_pi_div_two] using f2 ⟨(Real.pi / 2, φ), mem_U_S2_half_pi φ⟩)
    obtain ⟨hC_ode, hC_φ⟩ := eq_const_div_sin_pow_of_ode C₃ 2
      (fun q ↦ by simpa using e3 q)
      (fun φ ↦ by simpa [Real.cos_pi_div_two] using f3 ⟨(Real.pi / 2, φ), mem_U_S2_half_pi φ⟩)
    obtain ⟨hD_ode, hD_φ⟩ := eq_const_div_sin_pow_of_ode D₃ 3
      (fun q ↦ by simpa using e4 q)
      (fun φ ↦ by simpa [Real.cos_pi_div_two] using f4 ⟨(Real.pi / 2, φ), mem_U_S2_half_pi φ⟩)
    obtain ⟨hF_ode, _⟩ := eq_const_div_sin_pow_of_ode F₃ 4
      (fun q ↦ by simpa using e5 q)
      (fun φ ↦ by simpa [Real.cos_pi_div_two] using f5 ⟨(Real.pi / 2, φ), mem_U_S2_half_pi φ⟩)
    let q₄ : uS2 := ⟨(Real.pi / 4, 0), mem_U_S2_quarter_pi 0⟩
    let a₃ := C₃ ⟨(Real.pi / 2, 0), mem_U_S2_half_pi 0⟩
    have hsin4 : Real.sin (Real.pi / 4) ≠ 0 := by rw [Real.sin_pi_div_four]; positivity
    have hsqrt : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsc4 : Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) = 1 / 2 := by
      rw [Real.sin_pi_div_four, Real.cos_pi_div_four]; nlinarith
    have hsin4sq : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
      rw [Real.sin_pi_div_four]; nlinarith
    have hsin4_4 : Real.sin (Real.pi / 4) ^ 4 = 1 / 4 := by nlinarith [hsin4sq]
    have hcot4 : Real.cos (Real.pi / 4) / Real.sin (Real.pi / 4) = 1 := by
      rw [Real.sin_pi_div_four, Real.cos_pi_div_four, div_self (by positivity)]
    have hb_0 : B₃ ⟨(Real.pi / 2, 0), mem_U_S2_half_pi 0⟩ = 0 := by
      have h := f1 q₄; rw [hA_φ q₄, hB_ode q₄] at h
      change 0 - 4 * (Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4)) *
        (B₃ ⟨(Real.pi / 2, 0), mem_U_S2_half_pi 0⟩ / Real.sin (Real.pi / 4) ^ 1) = 0 at h
      rw [hsc4, pow_one] at h
      exact (div_eq_zero_iff.mp (by linarith)).resolve_right hsin4
    have hd_0 : D₃ ⟨(Real.pi / 2, 0), mem_U_S2_half_pi 0⟩ = 0 := by
      have h := f3 q₄; rw [hC_φ q₄, hB_ode q₄, hb_0, hD_ode q₄] at h
      change 0 - 2 * (Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4)) *
        (D₃ ⟨(Real.pi / 2, 0), mem_U_S2_half_pi 0⟩ / Real.sin (Real.pi / 4) ^ 3) +
        2 * _ * (0 / _) = 0 at h
      rw [hsc4, zero_div, mul_zero, add_zero] at h
      exact (div_eq_zero_iff.mp (by linarith)).resolve_right (pow_ne_zero 3 hsin4)
    have ha_3 : A₃ ⟨(Real.pi / 2, 0), mem_U_S2_half_pi 0⟩ = 3 * a₃ := by
      have h := f2 q₄; rw [hB_φ q₄, hC_ode q₄, hA_ode q₄] at h
      change 0 - 3 * (Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4)) *
        (a₃ / Real.sin (Real.pi / 4) ^ 2) + (Real.cos (Real.pi / 4) / Real.sin (Real.pi / 4)) *
        (A₃ ⟨(Real.pi / 2, 0), mem_U_S2_half_pi 0⟩ / Real.sin (Real.pi / 4) ^ 0) = 0 at h
      rw [hsc4, hsin4sq, hcot4, pow_zero, div_one] at h; linarith
    have hf_3 : F₃ ⟨(Real.pi / 2, 0), mem_U_S2_half_pi 0⟩ = 3 * a₃ := by
      have h := f4 q₄; rw [hD_φ q₄, hF_ode q₄, hC_ode q₄] at h
      change 0 - (Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4)) *
        (F₃ ⟨(Real.pi / 2, 0), mem_U_S2_half_pi 0⟩ / Real.sin (Real.pi / 4) ^ 4) +
        3 * (Real.cos (Real.pi / 4) / Real.sin (Real.pi / 4)) *
        (a₃ / Real.sin (Real.pi / 4) ^ 2) = 0 at h
      rw [hsc4, hsin4_4, hsin4sq, hcot4] at h; linarith
    refine ⟨a₃, ContMDiffMap.ext fun q ↦ by rw [hA_ode q, ha_3]; simp,
      ContMDiffMap.ext fun q ↦ by rw [hB_ode q, hb_0]; simp,
      ContMDiffMap.ext fun q ↦ by rw [hC_ode q]; simp [a₃, invSinSq_apply, div_eq_mul_inv],
      ContMDiffMap.ext fun q ↦ by rw [hD_ode q, hd_0]; simp,
      ContMDiffMap.ext fun q ↦ by rw [hF_ode q, hf_3]; simp [invSinSqSq_apply, div_eq_mul_inv]⟩
  · subst hA; subst hB; subst hC; subst hD; subst hF
    have heq_X : X = evalVectorField (flatVectorField gS2 X) dθVf • dθVf +
        (evalVectorField (flatVectorField gS2 X) dφVf * invSinSq) • dφVf := by
      ext q
      have hx : sharpOneForm gS2 (flatVectorField gS2 X) q =
          sharpOneForm gS2 (evalVectorField (flatVectorField gS2 X) dθVf • dθ +
            evalVectorField (flatVectorField gS2 X) dφVf • dφ) q := by
        rw [← oneForm_eq_dθ_dφ]
      rw [sharpOneForm_flatVectorField, sharpOneForm_add, sharpOneForm_smul_contMDiffMap,
        sharpOneForm_smul_contMDiffMap, sharpOneForm_dθ, sharpOneForm_dφ] at hx
      simpa [← smul_assoc, smul_eq_mul, mul_comm] using hx
    have hθ0 : covDerivTensor gS2 dθVf (sphereT3 a₃) = 0 := by
      apply sphere_evalForms_eq_zero_of_basis; intro b; ext q
      rw [sphereT3_def, sphereSymmTensor3_def, evalForms_covDeriv_dθ_symm,
        ContMDiffMap.coe_zero, Pi.zero_apply]
      have hsin := sin_ne_zero_of_mem_U_S2 q
      have hc0 : partialTheta (⇑(constSphere (3 * a₃))) q = 0 := by
        rw [show (⇑(constSphere (3 * a₃)) : uS2 → ℝ) = fun _ ↦ 3 * a₃ from
          funext (constSphere_apply _), partialTheta_const]
      have hθ_z : partialTheta (0 : uS2 → ℝ) q = 0 := partialTheta_const 0 q
      have hc2 : partialTheta (a₃ • (invSinSq : uS2 → ℝ)) q =
          -(2 * a₃ * Real.cos q.1.1 / Real.sin q.1.1 ^ 3) := by
        have hfn : (a₃ • (invSinSq : uS2 → ℝ)) = fun y ↦ a₃ * (Real.sin y.1.1 ^ 2)⁻¹ :=
          funext fun y ↦ by simp [invSinSq_apply]
        rw [hfn, partialTheta_const_mul_inv_sin_pow]; ring
      have hc4 : partialTheta ((3 * a₃) • (invSinSqSq : uS2 → ℝ)) q =
          -(12 * a₃ * Real.cos q.1.1 / Real.sin q.1.1 ^ 5) := by
        have hfn : ((3 * a₃) • (invSinSqSq : uS2 → ℝ)) =
            fun y ↦ (3 * a₃) * (Real.sin y.1.1 ^ 4)⁻¹ :=
          funext fun y ↦ by simp [invSinSqSq_apply]
        rw [hfn, partialTheta_const_mul_inv_sin_pow]; ring
      let c := ![constSphere (3 * a₃), 0, a₃ • invSinSq, 0, (3 * a₃) • invSinSqSq]
      suffices hall : ∀ m : Fin 5, countTrueS2 b = m →
          partialTheta (c (countTrueS2 b)) q +
            ((countTrueS2 b).1 : ℝ) * (Real.cos q.1.1 / Real.sin q.1.1) *
              c (countTrueS2 b) q = 0 from hall _ rfl
      intro m hm; rw [hm]; fin_cases m
      · dsimp [c]; rw [hc0]; simp
      · dsimp [c]; rw [hθ_z]; simp
      · dsimp [c]; rw [hc2, invSinSq_apply]; field_simp [hsin]; ring
      · dsimp [c]; rw [hθ_z]; simp
      · dsimp [c]; rw [hc4, invSinSqSq_apply]; field_simp [hsin]; ring
    have hφ0 : covDerivTensor gS2 dφVf (sphereT3 a₃) = 0 := by
      apply sphere_evalForms_eq_zero_of_basis; intro b; ext q
      rw [sphereT3_def, sphereSymmTensor3_def, evalForms_covDeriv_dφ_symm,
        ContMDiffMap.coe_zero, Pi.zero_apply]
      have hsin := sin_ne_zero_of_mem_U_S2 q
      have hφ_const (k : ℝ) : partialPhi (⇑(constSphere k)) q = 0 := by
        rw [show (⇑(constSphere k) : uS2 → ℝ) = fun _ ↦ k from
          funext (constSphere_apply k), partialPhi_const]
      have hφ_z : partialPhi (0 : uS2 → ℝ) q = 0 := partialPhi_const 0 q
      have hφ_inv2 : partialPhi (a₃ • (invSinSq : uS2 → ℝ)) q = 0 :=
        partialPhi_eq_zero_of_eq_div_sin_pow a₃ 2
          (fun y ↦ by simp [invSinSq_apply, div_eq_mul_inv]) q
      have hφ_inv4 : partialPhi ((3 * a₃) • (invSinSqSq : uS2 → ℝ)) q = 0 :=
        partialPhi_eq_zero_of_eq_div_sin_pow (3 * a₃) 4
          (fun y ↦ by simp [invSinSqSq_apply, div_eq_mul_inv]) q
      let c := ![constSphere (3 * a₃), 0, a₃ • invSinSq, 0, (3 * a₃) • invSinSqSq]
      suffices hall : ∀ m : Fin 5, countTrueS2 b = m →
          partialPhi (c (countTrueS2 b)) q -
            ((4 - (countTrueS2 b).1 : ℕ) : ℝ) * (Real.sin q.1.1 * Real.cos q.1.1) *
              cGetS2 c ((countTrueS2 b).1 + 1) q +
            ((countTrueS2 b).1 : ℝ) * (Real.cos q.1.1 / Real.sin q.1.1) *
              cGetS2 c ((countTrueS2 b).1 - 1) q = 0 from hall _ rfl
      intro m hm; rw [hm]; fin_cases m
      · dsimp [c]; rw [cGetS2_lt _ (by omega), cGetS2_lt _ (by omega), hφ_const]; simp
      · dsimp [c]; rw [cGetS2_lt _ (by omega), cGetS2_lt _ (by omega), hφ_z]
        simp; field_simp [hsin]; ring
      · dsimp [c]; rw [cGetS2_lt _ (by omega), cGetS2_lt _ (by omega), hφ_inv2]; simp
      · dsimp [c]; rw [cGetS2_lt _ (by omega), cGetS2_lt _ (by omega), hφ_z]
        simp; field_simp [hsin]; ring
      · dsimp [c]; rw [cGetS2_ge _ (by omega), cGetS2_lt _ (by omega), hφ_inv4]; simp
    rw [heq_X, covDerivTensor_add_left, covDerivTensor_smul_left, covDerivTensor_smul_left,
      ← sphereT3_def, hθ0, hφ0, smul_zero, smul_zero, add_zero]

/-- Basis-free degree-3 obstruction characterization on `uS2` (Eq. (6.12), line 1408). -/
theorem foulingObstruction_S2_four_eq_zero_iff {T₃ : 𝒯S2 4} (hT₃ : T₃.IsSymmetric) :
    foulingObstruction gS2 T₃ = 0 ↔ ∃ a₃ : ℝ, T₃ = sphereT3 a₃ := by
  obtain ⟨⟨A₃, B₃, C₃, D₃, F₃⟩, hT_eq, _⟩ := exists_unique_sphereSymmTensor3 hT₃
  dsimp only at hT_eq
  rw [hT_eq, foulingObstruction_sphereSymmTensor3_eq_zero_iff]
  refine ⟨?_, fun ⟨a₃, heq⟩ ↦ ?_⟩
  · rintro ⟨a₃, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨a₃, (sphereT3_def a₃).symm⟩
  · have hev (b₀ b₁ b₂ b₃ : Bool) (q : uS2) :
        evalForms (sphereSymmTensor3 A₃ B₃ C₃ D₃ F₃)
            (fun j ↦ sphereBasisForm (![b₀, b₁, b₂, b₃] j)) q =
          evalForms (sphereSymmTensor3 (constSphere (3 * a₃)) 0 (a₃ • invSinSq) 0
            ((3 * a₃) • invSinSqSq)) (fun j ↦ sphereBasisForm (![b₀, b₁, b₂, b₃] j)) q := by
      rw [← sphereT3_def, heq]
    refine ⟨a₃, ?_, ?_, ?_, ?_, ?_⟩ <;> ext q
    · have h := hev false false false false q
      rw [evalForms_sphereSymmTensor3_bool, evalForms_sphereSymmTensor3_bool] at h; simpa using h
    · have h := hev true false false false q
      rw [evalForms_sphereSymmTensor3_bool, evalForms_sphereSymmTensor3_bool] at h; simpa using h
    · have h := hev true true false false q
      rw [evalForms_sphereSymmTensor3_bool, evalForms_sphereSymmTensor3_bool] at h; simpa using h
    · have h := hev true true true false q
      rw [evalForms_sphereSymmTensor3_bool, evalForms_sphereSymmTensor3_bool] at h; simpa using h
    · have h := hev true true true true q
      rw [evalForms_sphereSymmTensor3_bool, evalForms_sphereSymmTensor3_bool] at h; simpa using h

private theorem d_eval_S2 (V : C^∞⟮I_S2, uS2; ℝ⟯) {k : ℕ} (T : 𝒯S2 (k + 1))
    (β : Fin k → Ω¹S2) (q : uS2) :
    evalForms (contractFirst (mextDerivₗ I_S2 0 (SmoothForm.ofFunction V)) T) β q =
      partialTheta V q * evalForms T (Fin.cons dθ β) q +
        partialPhi V q * evalForms T (Fin.cons dφ β) q := by
  rw [mextDeriv_ofFunction_eq_S2 V, contractFirst_add_left, contractFirst_smul_contMDiffMap_left,
    contractFirst_smul_contMDiffMap_left, evalForms_add, evalForms_smul_contMDiffMap,
    evalForms_smul_contMDiffMap, evalForms_contractFirst, evalForms_contractFirst]
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply,
    vectorFieldDerivation_apply_apply]
  rw [partialTheta_eq_vectorFieldDerivation, partialPhi_eq_vectorFieldDerivation,
    vectorFieldDerivation_apply_apply, vectorFieldDerivation_apply_apply]

private theorem evalForms_contractFirst_sphereT3_basis (V : C^∞⟮I_S2, uS2; ℝ⟯)
    (a₃ : ℝ) (b : Fin 3 → Bool) (q : uS2) :
    evalForms (contractFirst (mextDerivₗ I_S2 0 (SmoothForm.ofFunction V)) (sphereT3 a₃))
        (fun j ↦ sphereBasisForm (b j)) q =
      match b 0, b 1, b 2 with
      | false, false, false => 3 * a₃ * partialTheta V q
      | false, false, true => (a₃ / Real.sin q.1.1 ^ 2) * partialPhi V q
      | false, true, false => (a₃ / Real.sin q.1.1 ^ 2) * partialPhi V q
      | true, false, false => (a₃ / Real.sin q.1.1 ^ 2) * partialPhi V q
      | true, true, false => (a₃ / Real.sin q.1.1 ^ 2) * partialTheta V q
      | true, false, true => (a₃ / Real.sin q.1.1 ^ 2) * partialTheta V q
      | false, true, true => (a₃ / Real.sin q.1.1 ^ 2) * partialTheta V q
      | true, true, true => (3 * a₃ / Real.sin q.1.1 ^ 4) * partialPhi V q := by
  have hsin := sin_ne_zero_of_mem_U_S2 q
  rw [d_eval_S2, sphereT3_def]
  have hc0 : Fin.cons dθ (fun j : Fin 3 ↦ sphereBasisForm (b j)) =
      fun j : Fin 4 ↦ sphereBasisForm (![false, b 0, b 1, b 2] j) := by
    ext j; cases j using Fin.cases with
    | zero => simp
    | succ i => rw [Fin.cons_succ]; fin_cases i <;> rfl
  have hc1 : Fin.cons dφ (fun j : Fin 3 ↦ sphereBasisForm (b j)) =
      fun j : Fin 4 ↦ sphereBasisForm (![true, b 0, b 1, b 2] j) := by
    ext j; cases j using Fin.cases with
    | zero => simp
    | succ i => rw [Fin.cons_succ]; fin_cases i <;> rfl
  rw [hc0, hc1, evalForms_sphereSymmTensor3_bool, evalForms_sphereSymmTensor3_bool]
  cases b 0 <;> cases b 1 <;> cases b 2 <;>
    · dsimp
      (try rw [constSphere_apply])
      (try rw [invSinSq_apply])
      (try rw [invSinSqSq_apply])
      field_simp [hsin]; ring

/-- **Eq. (6.13)** (`ReebCosy.tex`, lines 1417–1427):
`R_{T₁} = i_{dV} T₃` holds iff the 6 displayed PDEs hold. -/
theorem foulingObstruction_sphereSymmTensor1_eq_contractFirst_sphereT3_iff
    (V A₁ B₁ C₁ : C^∞⟮I_S2, uS2; ℝ⟯) (a₃ : ℝ) :
    foulingObstruction gS2 (sphereSymmTensor1 A₁ B₁ C₁) =
        contractFirst (mextDerivₗ I_S2 0 (SmoothForm.ofFunction V)) (sphereT3 a₃) ↔
      ∀ q : uS2,
        let s2 := Real.sin q.1.1 ^ 2
        let s4 := Real.sin q.1.1 ^ 4
        let sc := Real.sin q.1.1 * Real.cos q.1.1
        let cotθ := Real.cos q.1.1 / Real.sin q.1.1
        partialTheta A₁ q = 3 * a₃ * partialTheta V q ∧
          s2⁻¹ * (partialPhi A₁ q - 2 * sc * B₁ q) = (a₃ / s2) * partialPhi V q ∧
          partialTheta C₁ q + 2 * cotθ * C₁ q = (a₃ / s2) * partialTheta V q ∧
          s2⁻¹ * (partialPhi C₁ q + 2 * cotθ * B₁ q) = (3 * a₃ / s4) * partialPhi V q ∧
          2 * s2⁻¹ * (partialPhi B₁ q - sc * C₁ q + cotθ * A₁ q) -
            partialTheta C₁ q - 2 * cotθ * C₁ q = (a₃ / s2) * partialTheta V q ∧
          2 * (partialTheta B₁ q + cotθ * B₁ q) - s2⁻¹ * (partialPhi A₁ q - 2 * sc * B₁ q) =
            (a₃ / s2) * partialPhi V q := by
  refine ⟨fun h q ↦ ?_, fun h ↦ sphere_ext_evalForms fun b ↦ ?_⟩
  · have hq (b : Fin 3 → Bool) := congrArg (fun S : 𝒯S2 3 ↦
      evalForms S (fun j ↦ sphereBasisForm (b j)) q) h
    have hev1 := evalForms_RT1_S2_formula A₁ B₁ C₁
    have hev2 := evalForms_contractFirst_sphereT3_basis V a₃
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := hq ![false, false, false]; rwa [hev1, hev2] at this
    · have := hq ![false, false, true]; rwa [hev1, hev2] at this
    · have := hq ![true, true, false]; rwa [hev1, hev2] at this
    · have := hq ![true, true, true]; rwa [hev1, hev2] at this
    · have := hq ![false, true, true]; rwa [hev1, hev2] at this
    · have := hq ![true, false, false]; rwa [hev1, hev2] at this
  · ext q
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h q
    rw [evalForms_RT1_S2_formula, evalForms_contractFirst_sphereT3_basis]
    cases b 0 <;> cases b 1 <;> cases b 2 <;>
      first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6

/-- **Eq. (6.14)** (`ReebCosy.tex`, line 1431):
`d(♭(i_{dV} T₁)) = 0` iff
`sin² θ ∂_θ(B₁ ∂_θ V + C₁ ∂_φ V) + 2 sin θ cos θ (B₁ ∂_θ V + C₁ ∂_φ V)`
`- ∂_φ(A₁ ∂_θ V + B₁ ∂_φ V) = 0`. -/
theorem isClosed_flat_contractFirst_sphereSymmTensor1_iff
    (V A₁ B₁ C₁ : C^∞⟮I_S2, uS2; ℝ⟯) :
    (flatTensorOne gS2
      (contractFirst (mextDerivₗ I_S2 0 (SmoothForm.ofFunction V))
        (sphereSymmTensor1 A₁ B₁ C₁))).IsClosed ↔
      ∀ q : uS2,
        Real.sin q.1.1 ^ 2 *
            partialTheta (fun y ↦ B₁ y * partialTheta V y + C₁ y * partialPhi V y) q +
          2 * Real.sin q.1.1 * Real.cos q.1.1 * (B₁ q * partialTheta V q + C₁ q * partialPhi V q) -
          partialPhi (fun y ↦ A₁ y * partialTheta V y + B₁ y * partialPhi V y) q = 0 := by
  let S := contractFirst (mextDerivₗ I_S2 0 (SmoothForm.ofFunction V)) (sphereSymmTensor1 A₁ B₁ C₁)
  let F₁ : C^∞⟮I_S2, uS2; ℝ⟯ := evalForms S ![dθ]
  let F₂ : C^∞⟮I_S2, uS2; ℝ⟯ := evalForms S ![dφ]
  have hS : S = ofVectorField (F₁ • dθVf + F₂ • dφVf) := eq_sphereVectorField S
  have hF₁ (q : uS2) : F₁ q = A₁ q * partialTheta V q + B₁ q * partialPhi V q := by
    change evalForms S ![dθ] q = _
    rw [d_eval_S2 V (sphereSymmTensor1 A₁ B₁ C₁) ![dθ] q]
    have hθθ : Fin.cons dθ ![dθ] = fun j : Fin 2 ↦ sphereBasisForm (![false, false] j) :=
      funext fun j ↦ by fin_cases j <;> simp
    have hφθ : Fin.cons dφ ![dθ] = fun j : Fin 2 ↦ sphereBasisForm (![true, false] j) :=
      funext fun j ↦ by fin_cases j <;> simp
    rw [hθθ, hφθ, evalForms_sphereSymmTensor1_bool, evalForms_sphereSymmTensor1_bool]
    dsimp; ring
  have hF₂ (q : uS2) : F₂ q = B₁ q * partialTheta V q + C₁ q * partialPhi V q := by
    change evalForms S ![dφ] q = _
    rw [d_eval_S2 V (sphereSymmTensor1 A₁ B₁ C₁) ![dφ] q]
    have hθφ : Fin.cons dθ ![dφ] = fun j : Fin 2 ↦ sphereBasisForm (![false, true] j) :=
      funext fun j ↦ by fin_cases j <;> simp
    have hφφ : Fin.cons dφ ![dφ] = fun j : Fin 2 ↦ sphereBasisForm (![true, true] j) :=
      funext fun j ↦ by fin_cases j <;> simp
    rw [hθφ, hφφ, evalForms_sphereSymmTensor1_bool, evalForms_sphereSymmTensor1_bool]
    dsimp; ring
  have hfl : flatTensorOne gS2 S = flatVectorField gS2 (F₁ • dθVf + F₂ • dφVf) := by
    nth_rw 1 [hS]; exact flatTensorOne_ofVectorField gS2 _
  rw [hfl, isClosed_flatVectorField_S2_iff]
  refine forall_congr' fun q ↦ ?_
  have heq1 : partialPhi (⇑F₁) q =
      partialPhi (fun y ↦ A₁ y * partialTheta V y + B₁ y * partialPhi V y) q := by
    congr 1; exact funext hF₁
  have heq2 : partialTheta (⇑F₂) q =
      partialTheta (fun y ↦ B₁ y * partialTheta V y + C₁ y * partialPhi V y) q := by
    congr 1; exact funext hF₂
  rw [heq1, heq2, hF₂ q, Real.sin_two_mul]
  constructor <;> intro h <;> linarith

/-- Momentum coordinates `(p_θ, p_φ)` of `Ψ_{T₃}` for `T₃ = sphereSymmTensor3 A₃ B₃ C₃ D₃ F₃`. -/
theorem S2_deg3_tensor_bundleMap_px_py (A₃ B₃ C₃ D₃ F₃ : C^∞⟮I_S2, uS2; ℝ⟯)
    (α : CotangentBundle I_S2 uS2) :
    pθ (bundleMapOfTensor gS2 (sphereSymmTensor3 A₃ B₃ C₃ D₃ F₃) α) =
        (6⁻¹ : ℝ) * (A₃ α.proj * pθ α ^ 3 + 3 * B₃ α.proj * pθ α ^ 2 * pφ α +
          3 * C₃ α.proj * pθ α * pφ α ^ 2 + D₃ α.proj * pφ α ^ 3) ∧
      pφ (bundleMapOfTensor gS2 (sphereSymmTensor3 A₃ B₃ C₃ D₃ F₃) α) =
        Real.sin α.proj.1.1 ^ 2 * (6⁻¹ : ℝ) *
          (B₃ α.proj * pθ α ^ 3 + 3 * C₃ α.proj * pθ α ^ 2 * pφ α +
            3 * D₃ α.proj * pθ α * pφ α ^ 2 + F₃ α.proj * pφ α ^ 3) := by
  have hgθ : gS2 α.proj (dθVf α.proj) = degreeOneEquiv dθ α.proj := by
    ext v; simp [g_S2_apply]
  have hgφ : gS2 α.proj (dφVf α.proj) = Real.sin α.proj.1.1 ^ 2 • degreeOneEquiv dφ α.proj := by
    ext v; simp [g_S2_apply]
  refine ⟨?_, ?_⟩
  · rw [pθ_bundleMapOverId_apply, bundleMapOfTensor_fiberMap_apply, sphereSymmTensor3_def,
      sphereSymmTensor_snoc,
      show (fun m : Fin 4 ↦ ![A₃, B₃, C₃, D₃, F₃] ⟨m.val, by omega⟩) = ![A₃, B₃, C₃, D₃] from
        funext fun m ↦ by fin_cases m <;> rfl,
      show (fun m : Fin 4 ↦ ![A₃, B₃, C₃, D₃, F₃] ⟨m.val + 1, by omega⟩) = ![B₃, C₃, D₃, F₃] from
        funext fun m ↦ by fin_cases m <;> rfl,
      sphereSymmTensor_repeat3, sphereSymmTensor_repeat3, hgθ]
    norm_num [Nat.factorial]
  · rw [pφ_bundleMapOverId_apply, bundleMapOfTensor_fiberMap_apply, sphereSymmTensor3_def,
      sphereSymmTensor_snoc,
      show (fun m : Fin 4 ↦ ![A₃, B₃, C₃, D₃, F₃] ⟨m.val, by omega⟩) = ![A₃, B₃, C₃, D₃] from
        funext fun m ↦ by fin_cases m <;> rfl,
      show (fun m : Fin 4 ↦ ![A₃, B₃, C₃, D₃, F₃] ⟨m.val + 1, by omega⟩) = ![B₃, C₃, D₃, F₃] from
        funext fun m ↦ by fin_cases m <;> rfl,
      sphereSymmTensor_repeat3, sphereSymmTensor_repeat3, hgφ]
    norm_num [Nat.factorial]; ring

/-- Coordinate formula for `Ψ_{sphereT3 a₃}` on `T* uS2`:
`(p_θ, p_φ) ↦ ((a₃ / 2) p_θ (p_θ² + csc² θ p_φ²), (a₃ / 2) p_φ (p_θ² + csc² θ p_φ²))`. -/
theorem S2_deg3_sphereT3_bundleMap_px_py (a₃ : ℝ) (α : CotangentBundle I_S2 uS2) :
    pθ (bundleMapOfTensor gS2 (sphereT3 a₃) α) =
        (a₃ / 2) * pθ α * (pθ α ^ 2 + pφ α ^ 2 / Real.sin α.proj.1.1 ^ 2) ∧
      pφ (bundleMapOfTensor gS2 (sphereT3 a₃) α) =
        (a₃ / 2) * pφ α * (pθ α ^ 2 + pφ α ^ 2 / Real.sin α.proj.1.1 ^ 2) := by
  have h := S2_deg3_tensor_bundleMap_px_py (constSphere (3 * a₃)) 0 (a₃ • invSinSq) 0
    ((3 * a₃) • invSinSqSq) α
  have hsin := sin_ne_zero_of_mem_U_S2 α.proj
  rw [← sphereT3_def] at h
  refine ⟨h.1.trans ?_, h.2.trans ?_⟩
  · simp [invSinSq_apply]; field_simp [hsin]; ring
  · simp [invSinSq_apply, invSinSqSq_apply]; field_simp [hsin]; ring

/-- Coordinate formula for `Ψ_{♯(A₀ dθ + B₀ dφ)} + Ψ_{T₁} + Ψ_{sphereT3 a₃}` on `T* uS2`
(used in Examples 6.1 and 6.2). -/
theorem S2_deg3_sharp_bundleMap_apply (A₀ B₀ A₁ B₁ C₁ : C^∞⟮I_S2, uS2; ℝ⟯) (a₃ : ℝ)
    (α : CotangentBundle I_S2 uS2) :
    let Ψ := bundleMapOfTensor gS2 (ofVectorField (sharpOneForm gS2 (A₀ • dθ + B₀ • dφ))) +
      bundleMapOfTensor gS2 (sphereSymmTensor1 A₁ B₁ C₁) +
      bundleMapOfTensor gS2 (sphereT3 a₃)
    (Ψ α).proj = α.proj ∧
      pθ (Ψ α) = A₀ α.proj + (A₁ α.proj * pθ α + B₁ α.proj * pφ α) +
        (a₃ / 2) * pθ α * (pθ α ^ 2 + pφ α ^ 2 / Real.sin α.proj.1.1 ^ 2) ∧
      pφ (Ψ α) = B₀ α.proj + Real.sin α.proj.1.1 ^ 2 * (B₁ α.proj * pθ α + C₁ α.proj * pφ α) +
        (a₃ / 2) * pφ α * (pθ α ^ 2 + pφ α ^ 2 / Real.sin α.proj.1.1 ^ 2) := by
  intro Ψ
  have h0 := S2_deg0_sharp_bundleMap_px_py A₀ B₀ α
  have h1 := S2_deg1_tensor_bundleMap_px_py A₁ B₁ C₁ α
  have h3 := S2_deg3_sphereT3_bundleMap_px_py a₃ α
  refine ⟨BundleMapOverId.proj_apply Ψ α, ?_, ?_⟩
  · rw [pθ_bundleMapOverId_apply]; dsimp [Ψ]
    rw [BundleMapOverId.add_fiberMap, BundleMapOverId.add_fiberMap, add_apply, add_apply,
      ← pθ_bundleMapOverId_apply, ← pθ_bundleMapOverId_apply, ← pθ_bundleMapOverId_apply,
      h0.1, h1.1, h3.1]
  · rw [pφ_bundleMapOverId_apply]; dsimp [Ψ]
    rw [BundleMapOverId.add_fiberMap, BundleMapOverId.add_fiberMap, add_apply, add_apply,
      ← pφ_bundleMapOverId_apply, ← pφ_bundleMapOverId_apply, ← pφ_bundleMapOverId_apply,
      h0.2, h1.2, h3.2]

/-- **Degree-3 polynomial fouling-map characterization on `uS2`** (`ReebCosy.tex`, line 1434). -/
theorem isFoulingMap_S2_deg3_iff
    (V A₀ B₀ A₁ B₁ C₁ A₂ B₂ C₂ D₂ A₃ B₃ C₃ D₃ F₃ : C^∞⟮I_S2, uS2; ℝ⟯) :
    IsFoulingMap (mechanicalHamiltonian gS2 V)
        (bundleMapOfTensor gS2 (ofVectorField (A₀ • dθVf + B₀ • dφVf)) +
          bundleMapOfTensor gS2 (sphereSymmTensor1 A₁ B₁ C₁) +
          bundleMapOfTensor gS2 (sphereSymmTensor2 A₂ B₂ C₂ D₂) +
          bundleMapOfTensor gS2 (sphereSymmTensor3 A₃ B₃ C₃ D₃ F₃)) ↔
      (∀ q : uS2, partialPhi A₀ q - Real.sin q.1.1 ^ 2 * partialTheta B₀ q -
        Real.sin (2 * q.1.1) * B₀ q = 0) ∧
        (A₂ = 0 ∧ B₂ = 0 ∧ C₂ = 0 ∧ D₂ = 0) ∧
        (∃ a₃ : ℝ, A₃ = constSphere (3 * a₃) ∧ B₃ = 0 ∧ C₃ = a₃ • invSinSq ∧ D₃ = 0 ∧
          F₃ = (3 * a₃) • invSinSqSq ∧
          ∀ q : uS2,
            let s2 := Real.sin q.1.1 ^ 2
            let s4 := Real.sin q.1.1 ^ 4
            let sc := Real.sin q.1.1 * Real.cos q.1.1
            let cotθ := Real.cos q.1.1 / Real.sin q.1.1
            partialTheta A₁ q = 3 * a₃ * partialTheta V q ∧
              s2⁻¹ * (partialPhi A₁ q - 2 * sc * B₁ q) = (a₃ / s2) * partialPhi V q ∧
              partialTheta C₁ q + 2 * cotθ * C₁ q = (a₃ / s2) * partialTheta V q ∧
              s2⁻¹ * (partialPhi C₁ q + 2 * cotθ * B₁ q) = (3 * a₃ / s4) * partialPhi V q ∧
              2 * s2⁻¹ * (partialPhi B₁ q - sc * C₁ q + cotθ * A₁ q) -
                partialTheta C₁ q - 2 * cotθ * C₁ q = (a₃ / s2) * partialTheta V q ∧
              2 * (partialTheta B₁ q + cotθ * B₁ q) - s2⁻¹ * (partialPhi A₁ q - 2 * sc * B₁ q) =
                (a₃ / s2) * partialPhi V q) ∧
        (∀ q : uS2,
          Real.sin q.1.1 ^ 2 *
              partialTheta (fun y ↦ B₁ y * partialTheta V y + C₁ y * partialPhi V y) q +
            2 * Real.sin q.1.1 * Real.cos q.1.1 *
                (B₁ q * partialTheta V q + C₁ q * partialPhi V q) -
              partialPhi (fun y ↦ A₁ y * partialTheta V y + B₁ y * partialPhi V y) q = 0) := by
  let T : (k : ℕ) → 𝒯S2 (k + 1)
    | 0 => ofVectorField (A₀ • dθVf + B₀ • dφVf)
    | 1 => sphereSymmTensor1 A₁ B₁ C₁
    | 2 => sphereSymmTensor2 A₂ B₂ C₂ D₂
    | 3 => sphereSymmTensor3 A₃ B₃ C₃ D₃ F₃
    | _ + 4 => 0
  have hT : ∀ k ≤ 3, (T k).IsSymmetric := fun k hk ↦ by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · exact isSymmetric_of_le_one le_rfl _
    · exact isSymmetric_sphereSymmTensor1 _ _ _
    · exact isSymmetric_sphereSymmTensor2 _ _ _ _
    · exact isSymmetric_sphereSymmTensor3 _ _ _ _ _
  have hsum : ∑ k ∈ Finset.range (3 + 1), bundleMapOfTensor gS2 (T k) =
      bundleMapOfTensor gS2 (ofVectorField (A₀ • dθVf + B₀ • dφVf)) +
        bundleMapOfTensor gS2 (sphereSymmTensor1 A₁ B₁ C₁) +
        bundleMapOfTensor gS2 (sphereSymmTensor2 A₂ B₂ C₂ D₂) +
        bundleMapOfTensor gS2 (sphereSymmTensor3 A₃ B₃ C₃ D₃ F₃) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [← hsum, isFoulingMap_poly_iff gS2 (by omega : 1 ≤ 3) T hT V]
  constructor
  · rintro ⟨hrec, ⟨hR3, hR2⟩, hcl⟩
    have h02 := (foulingObstruction_zero_eq_contractFirst_iff gS2 (T 0) (hT 2 (by omega)) V).mp
      (hrec 0 (by omega))
    have h0 := (foulingObstruction_S2_ofVectorField_eq_zero_iff A₀ B₀).mp h02.1
    obtain ⟨rfl, rfl, rfl, rfl⟩ :=
      (foulingObstruction_sphereSymmTensor2_eq_zero_iff A₂ B₂ C₂ D₂).mp hR2
    obtain ⟨a₃, rfl, rfl, rfl, rfl, rfl⟩ :=
      (foulingObstruction_sphereSymmTensor3_eq_zero_iff A₃ B₃ C₃ D₃ F₃).mp hR3
    have hsys13 := (foulingObstruction_sphereSymmTensor1_eq_contractFirst_sphereT3_iff
      V A₁ B₁ C₁ a₃).mp ((hrec 1 (by omega)).trans (congrArg _ (sphereT3_def a₃).symm))
    exact ⟨h0, ⟨rfl, rfl, rfl, rfl⟩, ⟨a₃, rfl, rfl, rfl, rfl, rfl, hsys13⟩,
      (isClosed_flat_contractFirst_sphereSymmTensor1_iff V A₁ B₁ C₁).mp hcl⟩
  · rintro ⟨h0, ⟨rfl, rfl, rfl, rfl⟩, ⟨a₃, rfl, rfl, rfl, rfl, rfl, hsys13⟩, hcl⟩
    refine ⟨fun k hk ↦ ?_, ⟨?_, ?_⟩, ?_⟩
    · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · refine (foulingObstruction_zero_eq_contractFirst_iff gS2 (T 0)
          (hT 2 (by omega)) V).mpr ⟨(foulingObstruction_S2_ofVectorField_eq_zero_iff A₀ B₀).mpr h0,
          ?_⟩
        change contractFirst _ (sphereSymmTensor2 0 0 0 0) = 0
        rw [sphereSymmTensor2_zero_eq]; ext q ξ; simp
      · exact (foulingObstruction_sphereSymmTensor1_eq_contractFirst_sphereT3_iff
          V A₁ B₁ C₁ a₃).mpr hsys13 |>.trans (congrArg _ (sphereT3_def a₃))
    · exact (foulingObstruction_sphereSymmTensor3_eq_zero_iff _ _ _ _ _).mpr
        ⟨a₃, rfl, rfl, rfl, rfl, rfl⟩
    · exact (foulingObstruction_sphereSymmTensor2_eq_zero_iff 0 0 0 0).mpr ⟨rfl, rfl, rfl, rfl⟩
    · exact (isClosed_flat_contractFirst_sphereSymmTensor1_iff V A₁ B₁ C₁).mpr hcl

end SphereDeg3

end Papers.arxiv_2607_17407
