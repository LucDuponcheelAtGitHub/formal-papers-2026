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

public import Papers.arxiv_2607_17407.TwoSphereExamples

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Two-Sphere Example 6.2 and Section 6 `P_φ` Formalization Note

This module formalizes Section 6 Example 6.2 (`ReebCosy.tex`, lines 1479–1524, `arXiv:2607.17407v2`)
on `(uS2, gS2)`, together with trace first integrals, the Killing vector field `J₁`
identities, functional independence on an
open dense locus, and the counterexample for the missing `sin² θ` factor in the degree-0 term of
`P_φ` at lines 1463 and 1489.

## Source correspondence

- `ReebCosy.tex` (`arXiv:2607.17407v2`): Example 6.2
  (lines 1479–1524) and Section 6 `P_φ` degree-0 coefficient (lines 1463, 1466, 1489, 1493).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_17407

open Bundle Filter Function Set Manifold TauCeti VectorField
open scoped ContDiff Manifold Topology

local notation "I_S2" => 𝓘(ℝ, ℝ × ℝ)
local notation "F_S2" => (ℝ × ℝ) →L[ℝ] ℝ
local notation "T*U_S2" => CotangentBundle 𝓘(ℝ, ℝ × ℝ) uS2
local notation "I_cotS2" => ModelWithCorners.prod 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ)

/-! ### Example 6.2: `V(θ, φ) = sin² φ + cos² θ cos² φ = 1 - sin² θ cos² φ` -/

section Example62

/-- Potential `V(θ, φ) = sin² φ + cos² θ cos² φ` of Example 6.2. -/
def ex62Potential : C^∞⟮I_S2, uS2; ℝ⟯ :=
  ⟨fun q ↦ Real.sin q.1.2 ^ 2 + Real.cos q.1.1 ^ 2 * Real.cos q.1.2 ^ 2,
    (contMDiff_sin_φ.pow 2).add ((contMDiff_cos_θ.pow 2).mul (contMDiff_cos_φ.pow 2))⟩
theorem ex62Potential_def : (⇑ex62Potential : uS2 → ℝ) =
    fun q ↦ Real.sin q.1.2 ^ 2 + Real.cos q.1.1 ^ 2 * Real.cos q.1.2 ^ 2 := by rfl
@[simp] theorem ex62Potential_apply (q : uS2) :
    ex62Potential q = Real.sin q.1.2 ^ 2 + Real.cos q.1.1 ^ 2 * Real.cos q.1.2 ^ 2 := by rfl

/-- Equivalent representation `V(θ, φ) = 1 - sin² θ cos² φ` of `ex62Potential`. -/
theorem ex62Potential_eq_one_sub (q : uS2) :
    ex62Potential q = 1 - Real.sin q.1.1 ^ 2 * Real.cos q.1.2 ^ 2 := by
  rw [ex62Potential_apply]; nlinarith [Real.sin_sq_add_cos_sq q.1.1, Real.sin_sq_add_cos_sq q.1.2]

/-- Tensor coefficient `A₁(θ, φ) = a₁ + a₃ (3 cos² θ cos² φ + sin² φ)` of Example 6.2. -/
def ex62A1 (a₁ a₃ : ℝ) : C^∞⟮I_S2, uS2; ℝ⟯ :=
  ⟨fun q ↦ a₁ + a₃ * (3 * Real.cos q.1.1 ^ 2 * Real.cos q.1.2 ^ 2 + Real.sin q.1.2 ^ 2),
    contMDiff_const.add (contMDiff_const.mul
      (((contMDiff_const.mul (contMDiff_cos_θ.pow 2)).mul (contMDiff_cos_φ.pow 2)).add
        (contMDiff_sin_φ.pow 2)))⟩
theorem ex62A1_def (a₁ a₃ : ℝ) : (⇑(ex62A1 a₁ a₃) : uS2 → ℝ) =
    fun q ↦ a₁ + a₃ * (3 * Real.cos q.1.1 ^ 2 * Real.cos q.1.2 ^ 2 + Real.sin q.1.2 ^ 2) := by rfl
@[simp] theorem ex62A1_apply (a₁ a₃ : ℝ) (q : uS2) : ex62A1 a₁ a₃ q =
    a₁ + a₃ * (3 * Real.cos q.1.1 ^ 2 * Real.cos q.1.2 ^ 2 + Real.sin q.1.2 ^ 2) := by rfl

/-- Tensor coefficient `B₁(θ, φ) = -2 a₃ cot θ sin φ cos φ` of Example 6.2. -/
def ex62B1 (a₃ : ℝ) : C^∞⟮I_S2, uS2; ℝ⟯ :=
  ⟨fun q ↦ -2 * a₃ * (Real.cos q.1.1 / Real.sin q.1.1) * Real.sin q.1.2 * Real.cos q.1.2,
    ((contMDiff_const.mul (contMDiff_cos_θ.div₀ contMDiff_sin_θ sin_ne_zero_of_mem_U_S2)).mul
      contMDiff_sin_φ).mul contMDiff_cos_φ⟩
theorem ex62B1_def (a₃ : ℝ) : (⇑(ex62B1 a₃) : uS2 → ℝ) = fun q ↦
    -2 * a₃ * (Real.cos q.1.1 / Real.sin q.1.1) * Real.sin q.1.2 * Real.cos q.1.2 := by rfl
@[simp] theorem ex62B1_apply (a₃ : ℝ) (q : uS2) : ex62B1 a₃ q =
    -2 * a₃ * (Real.cos q.1.1 / Real.sin q.1.1) * Real.sin q.1.2 * Real.cos q.1.2 := by rfl

/-- Tensor coefficient `C₁(θ, φ) = a₁ csc² θ + a₃ csc² θ (3 sin² φ + cos² θ cos² φ)` of
Example 6.2. -/
def ex62C1 (a₁ a₃ : ℝ) : C^∞⟮I_S2, uS2; ℝ⟯ :=
  ⟨fun q ↦ a₁ / Real.sin q.1.1 ^ 2 +
      a₃ / Real.sin q.1.1 ^ 2 * (3 * Real.sin q.1.2 ^ 2 + Real.cos q.1.1 ^ 2 * Real.cos q.1.2 ^ 2),
    (contMDiff_const.div₀ (contMDiff_sin_θ.pow 2)
        fun q ↦ pow_ne_zero 2 (sin_ne_zero_of_mem_U_S2 q)).add
      ((contMDiff_const.div₀ (contMDiff_sin_θ.pow 2)
          fun q ↦ pow_ne_zero 2 (sin_ne_zero_of_mem_U_S2 q)).mul
        ((contMDiff_const.mul (contMDiff_sin_φ.pow 2)).add
          ((contMDiff_cos_θ.pow 2).mul (contMDiff_cos_φ.pow 2))))⟩
theorem ex62C1_def (a₁ a₃ : ℝ) : (⇑(ex62C1 a₁ a₃) : uS2 → ℝ) = fun q ↦
    a₁ / Real.sin q.1.1 ^ 2 + a₃ / Real.sin q.1.1 ^ 2 *
      (3 * Real.sin q.1.2 ^ 2 + Real.cos q.1.1 ^ 2 * Real.cos q.1.2 ^ 2) := by rfl
@[simp] theorem ex62C1_apply (a₁ a₃ : ℝ) (q : uS2) : ex62C1 a₁ a₃ q =
    a₁ / Real.sin q.1.1 ^ 2 + a₃ / Real.sin q.1.1 ^ 2 *
      (3 * Real.sin q.1.2 ^ 2 + Real.cos q.1.1 ^ 2 * Real.cos q.1.2 ^ 2) := by rfl

private theorem partials_ex62Potential (q : uS2) :
    partialTheta ex62Potential q = -2 * Real.sin q.1.1 * Real.cos q.1.1 * Real.cos q.1.2 ^ 2 ∧
      partialPhi ex62Potential q = 2 * Real.sin q.1.1 ^ 2 * Real.sin q.1.2 * Real.cos q.1.2 := by
  have h := partials_of_hasFDerivAt ex62Potential_eq_one_sub ((hasFDerivAt_const (1 : ℝ) q.1).sub
    (((hasFDerivAt_sin_fst q.1).pow 2).mul ((hasFDerivAt_cos_snd q.1).pow 2)))
  simp only [sub_apply, zero_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; ring⟩

private theorem partials_ex62A1 (a₁ a₃ : ℝ) (q : uS2) :
    partialTheta (ex62A1 a₁ a₃) q =
        -6 * a₃ * Real.sin q.1.1 * Real.cos q.1.1 * Real.cos q.1.2 ^ 2 ∧
      partialPhi (ex62A1 a₁ a₃) q =
        2 * a₃ * (1 - 3 * Real.cos q.1.1 ^ 2) * Real.sin q.1.2 * Real.cos q.1.2 := by
  have h := partials_of_hasFDerivAt (ex62A1_apply a₁ a₃) ((hasFDerivAt_const a₁ q.1).add
    ((((((hasFDerivAt_cos_fst q.1).pow 2).const_mul 3).mul ((hasFDerivAt_cos_snd q.1).pow 2)).add
      ((hasFDerivAt_sin_snd q.1).pow 2)).const_mul a₃))
  simp only [add_apply, zero_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; ring⟩

private theorem partials_ex62B1 (a₃ : ℝ) (q : uS2) :
    partialTheta (ex62B1 a₃) q =
        2 * a₃ * (Real.sin q.1.1 ^ 2)⁻¹ * Real.sin q.1.2 * Real.cos q.1.2 ∧
      partialPhi (ex62B1 a₃) q = -2 * a₃ * (Real.cos q.1.1 / Real.sin q.1.1) *
        (Real.cos q.1.2 ^ 2 - Real.sin q.1.2 ^ 2) := by
  have h := partials_of_hasFDerivAt (ex62B1_apply a₃)
    ((((hasFDerivAt_cot_fst (sin_ne_zero_of_mem_U_S2 q)).const_mul (-2 * a₃)).mul
      (hasFDerivAt_sin_snd q.1)).mul (hasFDerivAt_cos_snd q.1))
  simp only [Pi.mul_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; ring⟩

private theorem partials_ex62C1 (a₁ a₃ : ℝ) (q : uS2) :
    partialTheta (ex62C1 a₁ a₃) q = -2 * a₁ * Real.cos q.1.1 / Real.sin q.1.1 ^ 3 +
        a₃ * (-2 * Real.cos q.1.1 / Real.sin q.1.1 ^ 3 *
          (3 * Real.sin q.1.2 ^ 2 + Real.cos q.1.1 ^ 2 * Real.cos q.1.2 ^ 2) -
          2 * Real.cos q.1.1 / Real.sin q.1.1 * Real.cos q.1.2 ^ 2) ∧
      partialPhi (ex62C1 a₁ a₃) q = 2 * a₃ * (Real.sin q.1.1 ^ 2)⁻¹ *
        (3 - Real.cos q.1.1 ^ 2) * Real.sin q.1.2 * Real.cos q.1.2 := by
  have hsin := sin_ne_zero_of_mem_U_S2 q; have hinv := hasFDerivAt_inv_sinSq_fst hsin
  have h := partials_of_hasFDerivAt (f := ⇑(ex62C1 a₁ a₃))
    (fun y ↦ by simp only [ex62C1_apply, div_eq_mul_inv, Pi.add_apply, Pi.mul_apply])
    ((hinv.const_mul a₁).add ((hinv.const_mul a₃).mul
      ((((hasFDerivAt_sin_snd q.1).pow 2).const_mul 3).add
        (((hasFDerivAt_cos_fst q.1).pow 2).mul ((hasFDerivAt_cos_snd q.1).pow 2)))))
  simp only [Pi.add_apply, Pi.mul_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h
  exact ⟨by rw [h.1]; field_simp [hsin]; ring, by rw [h.2]; field_simp [hsin]; ring⟩

/-- Obstruction identity `R_{T₁} = i_{dV} T₃` for Example 6.2. -/
theorem foulingObstruction_ex62 (a₁ a₃ : ℝ) :
    foulingObstruction gS2 (sphereSymmTensor1 (ex62A1 a₁ a₃) (ex62B1 a₃) (ex62C1 a₁ a₃)) =
      contractFirst (mextDerivₗ I_S2 0 (SmoothForm.ofFunction ex62Potential)) (sphereT3 a₃) := by
  rw [foulingObstruction_sphereSymmTensor1_eq_contractFirst_sphereT3_iff]; intro q
  have hsin := sin_ne_zero_of_mem_U_S2 q
  obtain ⟨hVθ, hVφ⟩ := partials_ex62Potential q; obtain ⟨hAθ, hAφ⟩ := partials_ex62A1 a₁ a₃ q
  obtain ⟨hBθ, hBφ⟩ := partials_ex62B1 a₃ q; obtain ⟨hCθ, hCφ⟩ := partials_ex62C1 a₁ a₃ q
  simp only [hAθ, hAφ, hBθ, hBφ, hCθ, hCφ, hVθ, hVφ, ex62A1_apply, ex62B1_apply, ex62C1_apply]
  refine ⟨by ring, ?_, ?_, ?_, ?_, ?_⟩ <;> [skip; (field_simp [hsin]; ring); skip; skip; skip] <;>
    (field_simp [hsin]; rw [eq_sub_of_add_eq' (Real.sin_sq_add_cos_sq q.1.1)]; ring)

/-- Closedness condition `d(♭(i_{dV} T₁)) = 0` for Example 6.2. -/
theorem isClosed_flat_contractFirst_ex62 (a₁ a₃ : ℝ) :
    (flatTensorOne gS2 (contractFirst (mextDerivₗ I_S2 0 (SmoothForm.ofFunction ex62Potential))
      (sphereSymmTensor1 (ex62A1 a₁ a₃) (ex62B1 a₃) (ex62C1 a₁ a₃)))).IsClosed := by
  rw [isClosed_flat_contractFirst_sphereSymmTensor1_iff]; intro q
  let V₀ : ℝ × ℝ → ℝ := fun p ↦ 1 - Real.sin p.1 ^ 2 * Real.cos p.2 ^ 2
  have hC := (hasFDerivAt_const a₁ q.1).add (((hasFDerivAt_const (1 : ℝ) q.1).sub
    (((hasFDerivAt_sin_fst q.1).pow 2).mul ((hasFDerivAt_cos_snd q.1).pow 2))).const_mul (3 * a₃))
  have hfn1 : ∀ y : uS2, ex62B1 a₃ y * partialTheta ex62Potential y +
      ex62C1 a₁ a₃ y * partialPhi ex62Potential y =
      (a₁ + 3 * a₃ * V₀ y.1) * (2 * Real.sin y.1.2 * Real.cos y.1.2) := fun y ↦ by
    have hs := sin_ne_zero_of_mem_U_S2 y; obtain ⟨hVθ, hVφ⟩ := partials_ex62Potential y
    simp only [V₀, ex62B1_apply, ex62C1_apply, hVθ, hVφ]; field_simp [hs]
    rw [eq_sub_of_add_eq' (Real.sin_sq_add_cos_sq y.1.1),
      eq_sub_of_add_eq' (Real.sin_sq_add_cos_sq y.1.2)]; ring
  have hfn2 : ∀ y : uS2, ex62A1 a₁ a₃ y * partialTheta ex62Potential y +
      ex62B1 a₃ y * partialPhi ex62Potential y =
      (a₁ + 3 * a₃ * V₀ y.1) * (-2 * Real.sin y.1.1 * Real.cos y.1.1 * Real.cos y.1.2 ^ 2) :=
    fun y ↦ by
      have hs := sin_ne_zero_of_mem_U_S2 y; obtain ⟨hVθ, hVφ⟩ := partials_ex62Potential y
      simp only [V₀, ex62A1_apply, ex62B1_apply, hVθ, hVφ]; field_simp [hs]
      rw [eq_sub_of_add_eq' (Real.sin_sq_add_cos_sq y.1.1),
        eq_sub_of_add_eq' (Real.sin_sq_add_cos_sq y.1.2)]; ring
  have hp1 := (partials_of_hasFDerivAt hfn1
    (hC.mul (((hasFDerivAt_sin_snd q.1).const_mul 2).mul (hasFDerivAt_cos_snd q.1)))).1
  have hp2 := (partials_of_hasFDerivAt hfn2
    (hC.mul ((((hasFDerivAt_sin_fst q.1).const_mul (-2)).mul (hasFDerivAt_cos_fst q.1)).mul
      ((hasFDerivAt_cos_snd q.1).pow 2)))).2
  rw [hp1, hp2, hfn1 q]
  simp only [V₀, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, add_apply, sub_apply, zero_apply,
    smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring

/-- Polynomial degree-3 bundle map of Example 6.2. -/
def ex62Map (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₁ a₃ : ℝ) : BundleMapOverId I_S2 uS2 :=
  bundleMapOfTensor gS2 (ofVectorField (sharpOneForm gS2 (A₀ • dθ + B₀ • dφ))) +
    bundleMapOfTensor gS2 (sphereSymmTensor1 (ex62A1 a₁ a₃) (ex62B1 a₃) (ex62C1 a₁ a₃)) +
    bundleMapOfTensor gS2 (sphereT3 a₃)
theorem ex62Map_def (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₁ a₃ : ℝ) : ex62Map A₀ B₀ a₁ a₃ =
    bundleMapOfTensor gS2 (ofVectorField (sharpOneForm gS2 (A₀ • dθ + B₀ • dφ))) +
      bundleMapOfTensor gS2 (sphereSymmTensor1 (ex62A1 a₁ a₃) (ex62B1 a₃) (ex62C1 a₁ a₃)) +
      bundleMapOfTensor gS2 (sphereT3 a₃) := by rfl

/-- Coordinate formulas `(P_θ, P_φ)` for `ex62Map A₀ B₀ a₁ a₃`. -/
theorem ex62Map_coord (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₁ a₃ : ℝ) (α : T*U_S2) :
    (ex62Map A₀ B₀ a₁ a₃ α).proj = α.proj ∧
      pθ (ex62Map A₀ B₀ a₁ a₃ α) = A₀ α.proj +
        (a₁ + a₃ * (3 * Real.cos α.proj.1.1 ^ 2 * Real.cos α.proj.1.2 ^ 2 +
          Real.sin α.proj.1.2 ^ 2)) * pθ α -
        2 * a₃ * (Real.cos α.proj.1.1 / Real.sin α.proj.1.1) *
          Real.sin α.proj.1.2 * Real.cos α.proj.1.2 * pφ α +
        (a₃ / 2) * pθ α * (pθ α ^ 2 + pφ α ^ 2 / Real.sin α.proj.1.1 ^ 2) ∧
      pφ (ex62Map A₀ B₀ a₁ a₃ α) = B₀ α.proj -
        2 * a₃ * Real.sin α.proj.1.1 * Real.cos α.proj.1.1 *
          Real.sin α.proj.1.2 * Real.cos α.proj.1.2 * pθ α +
        (a₁ + a₃ * (3 * Real.sin α.proj.1.2 ^ 2 +
          Real.cos α.proj.1.1 ^ 2 * Real.cos α.proj.1.2 ^ 2)) * pφ α +
        (a₃ / 2) * pφ α * (pθ α ^ 2 + pφ α ^ 2 / Real.sin α.proj.1.1 ^ 2) := by
  have h := S2_deg3_sharp_bundleMap_apply A₀ B₀ (ex62A1 a₁ a₃) (ex62B1 a₃) (ex62C1 a₁ a₃) a₃ α
  have hsin := sin_ne_zero_of_mem_U_S2 α.proj; dsimp only at h; rw [← ex62Map_def] at h
  refine ⟨h.1, h.2.1.trans (by simp [ex62A1_apply, ex62B1_apply]; ring),
    h.2.2.trans (by simp only [ex62B1_apply, ex62C1_apply]; field_simp [hsin]; ring)⟩

/-- Characterization of when `ex62Map A₀ B₀ a₁ a₃` is a fouling map for Example 6.2. -/
theorem isFoulingMap_ex62Map_iff (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₁ a₃ : ℝ) :
    IsFoulingMap (mechanicalHamiltonian gS2 ex62Potential) (ex62Map A₀ B₀ a₁ a₃) ↔
      ∀ q : uS2, partialTheta B₀ q - partialPhi A₀ q = 0 := by
  rw [ex62Map_def, isFoulingMap_S2_deg3_sharp_iff]
  exact ⟨fun ⟨h, _, _⟩ ↦ h,
    fun h ↦ ⟨h, foulingObstruction_ex62 a₁ a₃, isClosed_flat_contractFirst_ex62 a₁ a₃⟩⟩

/-- Closed-form reformulation of the fouling condition for `ex62Map`. -/
theorem isFoulingMap_ex62Map_iff_isClosed (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₁ a₃ : ℝ) :
    IsFoulingMap (mechanicalHamiltonian gS2 ex62Potential) (ex62Map A₀ B₀ a₁ a₃) ↔
      (A₀ • dθ + B₀ • dφ).IsClosed :=
  (isFoulingMap_ex62Map_iff A₀ B₀ a₁ a₃).trans (isClosed_dθ_dφ_iff A₀ B₀).symm

/-- Polynomial degree-3 bundle map `Ψ_{A₀ ∂_θ + B₀ ∂_φ} + Ψ_{T₁} + Ψ_{T₃}` of Example 6.2
(vector-field `T₀` with `P_φ = sin² θ B₀ + ...`, satisfying the Eq. (6.7) fouling condition
at `ReebCosy.tex` v2, line 1493). -/
def ex62VecMap (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₁ a₃ : ℝ) : BundleMapOverId I_S2 uS2 :=
  bundleMapOfTensor gS2 (ofVectorField (A₀ • dθVf + B₀ • dφVf)) +
    bundleMapOfTensor gS2 (sphereSymmTensor1 (ex62A1 a₁ a₃) (ex62B1 a₃) (ex62C1 a₁ a₃)) +
    bundleMapOfTensor gS2 (sphereT3 a₃)
theorem ex62VecMap_def (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₁ a₃ : ℝ) : ex62VecMap A₀ B₀ a₁ a₃ =
    bundleMapOfTensor gS2 (ofVectorField (A₀ • dθVf + B₀ • dφVf)) +
      bundleMapOfTensor gS2 (sphereSymmTensor1 (ex62A1 a₁ a₃) (ex62B1 a₃) (ex62C1 a₁ a₃)) +
      bundleMapOfTensor gS2 (sphereT3 a₃) := by rfl

/-- Coordinate formulas `(P_θ, P_φ)` for `ex62VecMap A₀ B₀ a₁ a₃`. -/
theorem ex62VecMap_coord (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₁ a₃ : ℝ) (α : T*U_S2) :
    (ex62VecMap A₀ B₀ a₁ a₃ α).proj = α.proj ∧
      pθ (ex62VecMap A₀ B₀ a₁ a₃ α) = A₀ α.proj +
        (a₁ + a₃ * (3 * Real.cos α.proj.1.1 ^ 2 * Real.cos α.proj.1.2 ^ 2 +
          Real.sin α.proj.1.2 ^ 2)) * pθ α -
        2 * a₃ * (Real.cos α.proj.1.1 / Real.sin α.proj.1.1) *
          Real.sin α.proj.1.2 * Real.cos α.proj.1.2 * pφ α +
        (a₃ / 2) * pθ α * (pθ α ^ 2 + pφ α ^ 2 / Real.sin α.proj.1.1 ^ 2) ∧
      pφ (ex62VecMap A₀ B₀ a₁ a₃ α) = Real.sin α.proj.1.1 ^ 2 * B₀ α.proj -
        2 * a₃ * Real.sin α.proj.1.1 * Real.cos α.proj.1.1 *
          Real.sin α.proj.1.2 * Real.cos α.proj.1.2 * pθ α +
        (a₁ + a₃ * (3 * Real.sin α.proj.1.2 ^ 2 +
          Real.cos α.proj.1.1 ^ 2 * Real.cos α.proj.1.2 ^ 2)) * pφ α +
        (a₃ / 2) * pφ α * (pθ α ^ 2 + pφ α ^ 2 / Real.sin α.proj.1.1 ^ 2) := by
  have h := S2_deg3_vec_bundleMap_apply A₀ B₀ (ex62A1 a₁ a₃) (ex62B1 a₃) (ex62C1 a₁ a₃) a₃ α
  have hsin := sin_ne_zero_of_mem_U_S2 α.proj; dsimp only at h; rw [← ex62VecMap_def] at h
  refine ⟨h.1, h.2.1.trans (by simp [ex62A1_apply, ex62B1_apply]; ring),
    h.2.2.trans (by simp only [ex62B1_apply, ex62C1_apply]; field_simp [hsin]; ring)⟩

/-- Fouling characterization for `ex62VecMap A₀ B₀ a₁ a₃` (`ReebCosy.tex` v2, line 1493). -/
theorem isFoulingMap_ex62VecMap_iff (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₁ a₃ : ℝ) :
    IsFoulingMap (mechanicalHamiltonian gS2 ex62Potential) (ex62VecMap A₀ B₀ a₁ a₃) ↔
      ∀ q : uS2, partialPhi A₀ q - Real.sin q.1.1 ^ 2 * partialTheta B₀ q -
        Real.sin (2 * q.1.1) * B₀ q = 0 := by
  rw [ex62VecMap_def, isFoulingMap_S2_deg3_vec_iff]
  exact ⟨fun ⟨h, _, _⟩ ↦ h,
    fun h ↦ ⟨h, foulingObstruction_ex62 a₁ a₃, isClosed_flat_contractFirst_ex62 a₁ a₃⟩⟩

/-- Quadratic first integral `I₂ = D² + E²` appearing in `Tr(L_Ψ²)` for Example 6.2
(`ReebCosy.tex` v2, lines 1501–1508). -/
def ex62I2 (α : T*U_S2) : ℝ :=
  (Real.cos α.proj.1.1 ^ 2 * Real.cos α.proj.1.2 ^ 2 - Real.sin α.proj.1.2 ^ 2 +
      2⁻¹ * (pθ α ^ 2 - pφ α ^ 2 / Real.sin α.proj.1.1 ^ 2)) ^ 2 +
    (pθ α * pφ α / Real.sin α.proj.1.1 -
      2 * Real.cos α.proj.1.1 * Real.sin α.proj.1.2 * Real.cos α.proj.1.2) ^ 2
theorem ex62I2_def : ex62I2 = fun α ↦
    (Real.cos α.proj.1.1 ^ 2 * Real.cos α.proj.1.2 ^ 2 - Real.sin α.proj.1.2 ^ 2 +
        2⁻¹ * (pθ α ^ 2 - pφ α ^ 2 / Real.sin α.proj.1.1 ^ 2)) ^ 2 +
      (pθ α * pφ α / Real.sin α.proj.1.1 -
        2 * Real.cos α.proj.1.1 * Real.sin α.proj.1.2 * Real.cos α.proj.1.2) ^ 2 := by rfl
@[simp] theorem ex62I2_apply (α : T*U_S2) : ex62I2 α =
    (Real.cos α.proj.1.1 ^ 2 * Real.cos α.proj.1.2 ^ 2 - Real.sin α.proj.1.2 ^ 2 +
        2⁻¹ * (pθ α ^ 2 - pφ α ^ 2 / Real.sin α.proj.1.1 ^ 2)) ^ 2 +
      (pθ α * pφ α / Real.sin α.proj.1.1 -
        2 * Real.cos α.proj.1.1 * Real.sin α.proj.1.2 * Real.cos α.proj.1.2) ^ 2 := by rfl

/-- Linear trace invariant `f₁ = 4 (a₁ + 2 a₃ H)` for Example 6.2
(`ReebCosy.tex` v2, line 1497). -/
def ex62F1 (a₁ a₃ : ℝ) (α : T*U_S2) : ℝ :=
  4 * a₁ + 8 * a₃ * mechanicalHamiltonian gS2 ex62Potential α
theorem ex62F1_def (a₁ a₃ : ℝ) :
    ex62F1 a₁ a₃ = fun α ↦ 4 * a₁ + 8 * a₃ * mechanicalHamiltonian gS2 ex62Potential α := by rfl
@[simp] theorem ex62F1_apply (a₁ a₃ : ℝ) (α : T*U_S2) :
    ex62F1 a₁ a₃ α = 4 * a₁ + 8 * a₃ * mechanicalHamiltonian gS2 ex62Potential α := by rfl

/-- Quadratic trace invariant `f₂ = (1/4) f₁² + 4 a₃² (D² + E²)` for Example 6.2
(`ReebCosy.tex` v2, line 1501). -/
def ex62F2 (a₁ a₃ : ℝ) (α : T*U_S2) : ℝ :=
  4 * (a₁ + 2 * a₃ * mechanicalHamiltonian gS2 ex62Potential α) ^ 2 + 4 * a₃ ^ 2 * ex62I2 α
theorem ex62F2_def (a₁ a₃ : ℝ) : ex62F2 a₁ a₃ = fun α ↦
    4 * (a₁ + 2 * a₃ * mechanicalHamiltonian gS2 ex62Potential α) ^ 2 +
      4 * a₃ ^ 2 * ex62I2 α := by rfl
@[simp] theorem ex62F2_apply (a₁ a₃ : ℝ) (α : T*U_S2) : ex62F2 a₁ a₃ α =
    4 * (a₁ + 2 * a₃ * mechanicalHamiltonian gS2 ex62Potential α) ^ 2 +
      4 * a₃ ^ 2 * ex62I2 α := by rfl

/-- Trace formula `\mathrm{Tr}(L_Ψ) = 4 a₁ + 8 a₃ H` for `ex62Map A₀ B₀ a₁ a₃`. -/
theorem trace_foulingOperator_ex62Map (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₁ a₃ : ℝ) (α : T*U_S2) :
    traceCotangentEnd (foulingOperator (ex62Map A₀ B₀ a₁ a₃)) α = ex62F1 a₁ a₃ α := by
  have h := (deg3_sharp_traces A₀ B₀ (ex62A1 a₁ a₃) (ex62B1 a₃) (ex62C1 a₁ a₃) a₃ α).1
  have hsin := sin_ne_zero_of_mem_U_S2 α.proj; rw [← ex62Map_def] at h
  rw [h, ex62F1_apply, mechanicalHamiltonian_S2_apply, ex62Potential_apply]
  simp only [ex62A1_apply, ex62C1_apply]; field_simp [hsin]; ring

/-- Quadratic trace formula `\mathrm{Tr}(L_Ψ²) = (1/4) f₁² + 4 a₃² (D² + E²)` for
`ex62Map A₀ B₀ a₁ a₃`. -/
theorem trace_foulingOperator_sq_ex62Map (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₁ a₃ : ℝ)
    (α : T*U_S2) :
    traceCotangentEnd (cotangentEndPow (foulingOperator (ex62Map A₀ B₀ a₁ a₃)) 2) α =
      ex62F2 a₁ a₃ α := by
  have h := (deg3_sharp_traces A₀ B₀ (ex62A1 a₁ a₃) (ex62B1 a₃) (ex62C1 a₁ a₃) a₃ α).2
  have hsin := sin_ne_zero_of_mem_U_S2 α.proj; rw [← ex62Map_def] at h
  rw [h, ex62F2_apply, ex62I2_apply, mechanicalHamiltonian_S2_apply, ex62Potential_apply]
  simp only [ex62A1_apply, ex62B1_apply, ex62C1_apply]; field_simp [hsin]; ring

/-- Trace formula `\mathrm{Tr}(L_Ψ) = 4 a₁ + 8 a₃ H` for `ex62VecMap A₀ B₀ a₁ a₃`. -/
theorem trace_foulingOperator_ex62VecMap (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₁ a₃ : ℝ)
    (α : T*U_S2) :
    traceCotangentEnd (foulingOperator (ex62VecMap A₀ B₀ a₁ a₃)) α = ex62F1 a₁ a₃ α := by
  have h := (deg3_vec_traces A₀ B₀ (ex62A1 a₁ a₃) (ex62B1 a₃) (ex62C1 a₁ a₃) a₃ α).1
  have hsin := sin_ne_zero_of_mem_U_S2 α.proj; rw [← ex62VecMap_def] at h
  rw [h, ex62F1_apply, mechanicalHamiltonian_S2_apply, ex62Potential_apply]
  simp only [ex62A1_apply, ex62C1_apply]; field_simp [hsin]; ring

/-- Quadratic trace formula `\mathrm{Tr}(L_Ψ²) = (1/4) f₁² + 4 a₃² (D² + E²)` for
`ex62VecMap A₀ B₀ a₁ a₃`. -/
theorem trace_foulingOperator_sq_ex62VecMap (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₁ a₃ : ℝ)
    (α : T*U_S2) :
    traceCotangentEnd (cotangentEndPow (foulingOperator (ex62VecMap A₀ B₀ a₁ a₃)) 2) α =
      ex62F2 a₁ a₃ α := by
  have h := (deg3_vec_traces A₀ B₀ (ex62A1 a₁ a₃) (ex62B1 a₃) (ex62C1 a₁ a₃) a₃ α).2
  have hsin := sin_ne_zero_of_mem_U_S2 α.proj; rw [← ex62VecMap_def] at h
  rw [h, ex62F2_apply, ex62I2_apply, mechanicalHamiltonian_S2_apply, ex62Potential_apply]
  simp only [ex62A1_apply, ex62B1_apply, ex62C1_apply]; field_simp [hsin]; ring

/-- Killing vector field `J₁ = -(sin φ ∂_θ + cot θ cos φ ∂_φ)` generating rotations about the
`x₁`-axis (`ReebCosy.tex` v2, line 1509). -/
def ex62J1 : Cₛ^∞⟮I_S2; ℝ × ℝ, (TangentSpace I_S2 : uS2 → Type _)⟯ :=
  let cθ : C^∞⟮I_S2, uS2; ℝ⟯ := ⟨fun q ↦ -Real.sin q.1.2, contMDiff_sin_φ.neg⟩
  let cφ : C^∞⟮I_S2, uS2; ℝ⟯ :=
    ⟨fun q ↦ -(Real.cos q.1.1 / Real.sin q.1.1) * Real.cos q.1.2,
      ((contMDiff_cos_θ.div₀ contMDiff_sin_θ sin_ne_zero_of_mem_U_S2).neg).mul contMDiff_cos_φ⟩
  cθ • dθVf + cφ • dφVf

/-- Linear function `J₁^ℓ = -(sin φ p_θ + cot θ cos φ p_φ)` on `T* uS2`
(`ReebCosy.tex` v2, line 1513). -/
theorem linearFunction_ex62J1_apply (α : T*U_S2) :
    linearFunction ex62J1 α =
      -(Real.sin α.proj.1.2 * pθ α +
        (Real.cos α.proj.1.1 / Real.sin α.proj.1.1) * Real.cos α.proj.1.2 * pφ α) := by
  let cθ : C^∞⟮I_S2, uS2; ℝ⟯ := ⟨fun q ↦ -Real.sin q.1.2, contMDiff_sin_φ.neg⟩
  let cφ : C^∞⟮I_S2, uS2; ℝ⟯ :=
    ⟨fun q ↦ -(Real.cos q.1.1 / Real.sin q.1.1) * Real.cos q.1.2,
      ((contMDiff_cos_θ.div₀ contMDiff_sin_θ sin_ne_zero_of_mem_U_S2).neg).mul contMDiff_cos_φ⟩
  rw [linearFunction_apply, show ex62J1 = cθ • dθVf + cφ • dφVf from rfl,
    ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply,
    ContMDiffSection.smul_apply, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← pθ_apply, ← pφ_apply]
  change (-Real.sin α.proj.1.2) * pθ α +
    (-(Real.cos α.proj.1.1 / Real.sin α.proj.1.1) * Real.cos α.proj.1.2) * pφ α = _
  ring

/-- Algebraic identity `D² + E² = H² - 2 (J₁^ℓ)²` for Example 6.2
(`ReebCosy.tex` v2, line 1517). -/
theorem ex62I2_eq_H_sq_sub_two_J1_sq (α : T*U_S2) :
    ex62I2 α = mechanicalHamiltonian gS2 ex62Potential α ^ 2 -
      2 * linearFunction ex62J1 α ^ 2 := by
  have hsin := sin_ne_zero_of_mem_U_S2 α.proj
  rw [ex62I2_apply, mechanicalHamiltonian_S2_apply, ex62Potential_apply,
    linearFunction_ex62J1_apply]
  field_simp [hsin]
  have h1 : Real.cos α.proj.1.1 ^ 2 = 1 - Real.sin α.proj.1.1 ^ 2 :=
    eq_sub_of_add_eq' (Real.sin_sq_add_cos_sq α.proj.1.1)
  have h2 : Real.cos α.proj.1.2 ^ 2 = 1 - Real.sin α.proj.1.2 ^ 2 :=
    eq_sub_of_add_eq' (Real.sin_sq_add_cos_sq α.proj.1.2)
  have h3 : Real.cos α.proj.1.1 ^ 4 = (1 - Real.sin α.proj.1.1 ^ 2) ^ 2 := by
    rw [show Real.cos α.proj.1.1 ^ 4 = (Real.cos α.proj.1.1 ^ 2) ^ 2 by ring, h1]
  have h4 : Real.cos α.proj.1.2 ^ 4 = (1 - Real.sin α.proj.1.2 ^ 2) ^ 2 := by
    rw [show Real.cos α.proj.1.2 ^ 4 = (Real.cos α.proj.1.2 ^ 2) ^ 2 by ring, h2]
  nlinarith [h1, h2, h3, h4]

/-- Equivalent expression `f₂ = (1/4) f₁² + 4 a₃² (H² - 2 (J₁^ℓ)²)` for Example 6.2
(`ReebCosy.tex` v2, line 1521). -/
theorem ex62F2_eq_f1_sq_add_H_J1 (a₁ a₃ : ℝ) (α : T*U_S2) :
    ex62F2 a₁ a₃ α = 4⁻¹ * ex62F1 a₁ a₃ α ^ 2 +
      4 * a₃ ^ 2 * (mechanicalHamiltonian gS2 ex62Potential α ^ 2 -
        2 * linearFunction ex62J1 α ^ 2) := by
  rw [ex62F2_apply, ex62F1_apply, ex62I2_eq_H_sq_sub_two_J1_sq]; ring

private theorem isFoulingMap_ex62_zero (a₁ a₃ : ℝ) :
    IsFoulingMap (mechanicalHamiltonian gS2 ex62Potential) (ex62Map 0 0 a₁ a₃) :=
  (isFoulingMap_ex62Map_iff 0 0 a₁ a₃).mpr fun _ ↦ by rw [partialTheta_zero, partialPhi_zero,
    sub_zero]

/-- First-integral invariance `X_H(ex62F1 a₁ a₃) = 0` for Example 6.2. -/
theorem isFirstIntegral_ex62F1 (a₁ a₃ : ℝ) (α : T*U_S2) :
    mvfderiv I_cotS2 (ex62F1 a₁ a₃) α
        (hamiltonianSection (mechanicalHamiltonian gS2 ex62Potential) α) = 0 :=
  isFirstIntegral_of_eq_trace_pow _ (isFoulingMap_ex62_zero a₁ a₃) 1 (fun z ↦ by
    rw [traceCotangentEnd_def, cotangentEndPow_one_apply, ← traceCotangentEnd_def]
    exact trace_foulingOperator_ex62Map 0 0 a₁ a₃ z) α

/-- Poisson bracket `{ex62F1 a₁ a₃, H} = 0` for Example 6.2. -/
theorem poissonBracket_ex62F1_eq_zero (a₁ a₃ : ℝ) :
    (CotangentBundle.symplecticForm I_S2 uS2).poissonBracket
        (ex62F1 a₁ a₃) (mechanicalHamiltonian gS2 ex62Potential) = 0 :=
  poissonBracket_eq_zero_of_isFirstIntegral (isFirstIntegral_ex62F1 a₁ a₃)

/-- First-integral invariance `X_H(ex62F2 a₁ a₃) = 0` for Example 6.2. -/
theorem isFirstIntegral_ex62F2 (a₁ a₃ : ℝ) (α : T*U_S2) :
    mvfderiv I_cotS2 (ex62F2 a₁ a₃) α
        (hamiltonianSection (mechanicalHamiltonian gS2 ex62Potential) α) = 0 :=
  isFirstIntegral_of_eq_trace_pow _ (isFoulingMap_ex62_zero a₁ a₃) 2
    (trace_foulingOperator_sq_ex62Map 0 0 a₁ a₃) α

/-- Poisson bracket `{ex62F2 a₁ a₃, H} = 0` for Example 6.2. -/
theorem poissonBracket_ex62F2_eq_zero (a₁ a₃ : ℝ) :
    (CotangentBundle.symplecticForm I_S2 uS2).poissonBracket
        (ex62F2 a₁ a₃) (mechanicalHamiltonian gS2 ex62Potential) = 0 :=
  poissonBracket_eq_zero_of_isFirstIntegral (isFirstIntegral_ex62F2 a₁ a₃)

private theorem mdifferentiableAt_ex62I2 (α : T*U_S2) :
    MDifferentiableAt I_cotS2 𝓘(ℝ, ℝ) ex62I2 α := by
  have hs := Real.contDiff_sin.contMDiff.comp contMDiff_basic_θ
  have hc := Real.contDiff_cos.contMDiff.comp contMDiff_basic_θ
  have hsf := Real.contDiff_sin.contMDiff.comp contMDiff_basic_φ
  have hcf := Real.contDiff_cos.contMDiff.comp contMDiff_basic_φ
  have hne : ∀ z : T*U_S2, Real.sin z.proj.1.1 ≠ 0 := fun z ↦ sin_ne_zero_of_mem_U_S2 z.proj
  exact (((((hc.pow 2).mul (hcf.pow 2)).sub (hsf.pow 2)).add
    ((contMDiff_const (c := (2⁻¹ : ℝ))).mul ((pθ.contMDiff.pow 2).sub
      ((pφ.contMDiff.pow 2).div₀ (hs.pow 2) fun z ↦ pow_ne_zero 2 (hne z))))).pow 2 |>.add
    ((((pθ.contMDiff.mul pφ.contMDiff).div₀ hs hne).sub
      ((((contMDiff_const (c := (2 : ℝ))).mul hc).mul hsf).mul hcf)).pow 2)
    |>.contMDiffAt (x := α)).mdifferentiableAt (by simp)

private theorem mvfderiv_const_smul_S2 (c : ℝ) {f : T*U_S2 → ℝ} {α : T*U_S2}
    (hf : MDifferentiableAt I_cotS2 𝓘(ℝ, ℝ) f α) :
    mvfderiv I_cotS2 ((fun _ : T*U_S2 ↦ c) • f) α = c • mvfderiv I_cotS2 f α := by
  have h := mvfderiv_smul (I := I_cotS2) (a := fun _ : T*U_S2 ↦ c)
    (mdifferentiableAt_const (c := c)) hf
  simpa only [mvfderiv_const, ContinuousLinearMap.zero_smulRight, add_zero] using h

private theorem mvfderiv_ex62F2 (a₁ a₃ : ℝ) (α : T*U_S2) :
    mvfderiv I_cotS2 (ex62F2 a₁ a₃) α =
      (16 * a₃ * (a₁ + 2 * a₃ * mechanicalHamiltonian gS2 ex62Potential α)) •
        mvfderiv I_cotS2 (mechanicalHamiltonian gS2 ex62Potential) α +
      (4 * a₃ ^ 2) • mvfderiv I_cotS2 ex62I2 α := by
  let H₀ := mechanicalHamiltonian gS2 ex62Potential
  let g : T*U_S2 → ℝ := (fun _ : T*U_S2 ↦ a₁) + (fun _ : T*U_S2 ↦ 2 * a₃) • ⇑H₀
  have hH : MDifferentiableAt I_cotS2 𝓘(ℝ, ℝ) H₀ α := H₀.contMDiff.mdifferentiableAt (by simp)
  have hg : MDifferentiableAt I_cotS2 𝓘(ℝ, ℝ) g α :=
    (mdifferentiableAt_const (c := a₁)).add ((mdifferentiableAt_const (c := 2 * a₃)).smul hH)
  have hdg : mvfderiv I_cotS2 g α = (2 * a₃) • mvfderiv I_cotS2 H₀ α := by
    rw [mvfderiv_add (mdifferentiableAt_const (c := a₁))
        ((mdifferentiableAt_const (c := 2 * a₃)).smul hH),
      mvfderiv_const, zero_add, mvfderiv_const_smul_S2 (2 * a₃) hH]
  rw [show ex62F2 a₁ a₃ =
        (fun _ : T*U_S2 ↦ (4 : ℝ)) • (g * g) + (fun _ : T*U_S2 ↦ 4 * a₃ ^ 2) • ex62I2 from
      funext fun _ ↦ by simp only [Pi.add_apply, Pi.mul_apply, smul_eq_mul, ex62F2_apply, g]; ring,
    mvfderiv_add ((mdifferentiableAt_const (c := (4 : ℝ))).smul (hg.mul hg))
      ((mdifferentiableAt_const (c := 4 * a₃ ^ 2)).smul (mdifferentiableAt_ex62I2 α)),
    mvfderiv_const_smul_S2 4 (hg.mul hg),
    mvfderiv_const_smul_S2 (4 * a₃ ^ 2) (mdifferentiableAt_ex62I2 α), mvfderiv_mul hg hg, hdg]
  ext v; dsimp only [H₀]
  simp only [add_apply, smul_apply, Pi.add_apply, Pi.mul_apply, smul_eq_mul, g]; ring

/-- First-integral invariance `X_H(ex62I2) = 0` for Example 6.2. -/
theorem isFirstIntegral_ex62I2 (α : T*U_S2) :
    mvfderiv I_cotS2 ex62I2 α (hamiltonianSection (mechanicalHamiltonian gS2 ex62Potential) α) =
      0 := by
  let H₀ := mechanicalHamiltonian gS2 ex62Potential; let X := hamiltonianSection H₀ α
  have hHX : mvfderiv I_cotS2 H₀ α X = 0 := by
    have hnd :=
      (CotangentBundle.isSymplectic_symplecticForm (I := I_S2) (M := uS2)).isNondegenerate
    rw [show X = hamiltonianSection H₀ α from rfl, hamiltonianSection_apply,
      ← hnd.poissonBracket_eq_mvfderiv, SmoothTwoForm.poissonBracket_self]
  dsimp only [H₀] at hHX
  have h0 := DFunLike.congr_fun (mvfderiv_ex62F2 0 1 α) X
  rw [isFirstIntegral_ex62F2 0 1 α] at h0
  simp only [add_apply, smul_apply, smul_eq_mul, hHX, mul_zero, zero_add] at h0; linarith

/-- Poisson bracket `{ex62I2, H} = 0` for Example 6.2. -/
theorem poissonBracket_ex62I2_eq_zero :
    (CotangentBundle.symplecticForm I_S2 uS2).poissonBracket
        ex62I2 (mechanicalHamiltonian gS2 ex62Potential) = 0 :=
  poissonBracket_eq_zero_of_isFirstIntegral isFirstIntegral_ex62I2

/-- Open dense functional-independence locus for Example 6.2 where the vertical Jacobian
determinant of `(H, I₂)` is nonzero. -/
def ex62IndepLocus : Set T*U_S2 :=
  {α : T*U_S2 |
    (pθ α ^ 2 - pφ α ^ 2 / Real.sin α.proj.1.1 ^ 2) *
        (-2 * Real.cos α.proj.1.1 * Real.sin α.proj.1.2 * Real.cos α.proj.1.2) -
      (2 / Real.sin α.proj.1.1) * pθ α * pφ α *
        (Real.cos α.proj.1.1 ^ 2 * Real.cos α.proj.1.2 ^ 2 - Real.sin α.proj.1.2 ^ 2) ≠ 0}

theorem isOpen_ex62IndepLocus : IsOpen ex62IndepLocus := by
  have hs := Real.continuous_sin.comp contMDiff_basic_θ.continuous
  have hc := Real.continuous_cos.comp contMDiff_basic_θ.continuous
  have hsf := Real.continuous_sin.comp contMDiff_basic_φ.continuous
  have hcf := Real.continuous_cos.comp contMDiff_basic_φ.continuous
  have hne : ∀ z : T*U_S2, Real.sin z.proj.1.1 ≠ 0 := fun z ↦ sin_ne_zero_of_mem_U_S2 z.proj
  exact (((((pθ.contMDiff.continuous.pow 2).sub ((pφ.contMDiff.continuous.pow 2).div (hs.pow 2)
      fun z ↦ pow_ne_zero 2 (hne z))).mul (((continuous_const.mul hc).mul hsf).mul hcf)).sub
    ((((continuous_const.div hs hne).mul pθ.contMDiff.continuous).mul pφ.contMDiff.continuous).mul
      (((hc.pow 2).mul (hcf.pow 2)).sub (hsf.pow 2)))) |>.isOpen_preimage _ isOpen_ne)

theorem nonempty_ex62IndepLocus : ex62IndepLocus.Nonempty := by
  refine ⟨mkCotS2 ⟨(Real.pi / 2, Real.pi / 4), mem_U_S2_half_pi _⟩
    (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ), ?_⟩
  rw [ex62IndepLocus, mem_ofPred_eq, pθ_mk, pφ_mk]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

theorem dense_ex62IndepLocus : Dense ex62IndepLocus := by
  intro z₀
  let θ₀ := z₀.proj.1.1; let φ₀ := z₀.proj.1.2; let u₀ := pθ z₀; let v₀ := pφ z₀
  let s := Real.sin θ₀; let c := Real.cos θ₀
  have hs_ne : s ≠ 0 := sin_ne_zero_of_mem_U_S2 z₀.proj
  let δ : ℕ → ℝ := fun n ↦ (Real.pi / 8) / (n + 1 : ℝ)
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun _ ↦ by positivity
  have h2δ_lt (n : ℕ) : 2 * δ n < Real.pi := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (div_le_self (by positivity)
      (by exact_mod_cast Nat.succ_pos n)) zero_le_two) (by linarith [Real.pi_pos])
  let A : ℝ → ℝ := fun φ ↦ c ^ 2 * Real.cos φ ^ 2 - Real.sin φ ^ 2
  have hA_exists : ∀ n : ℕ, A φ₀ ≠ 0 ∨ A (φ₀ + δ n) ≠ 0 ∨ A (φ₀ + 2 * δ n) ≠ 0 := fun n ↦ by
    by_contra h; push Not at h; obtain ⟨h0, h1, h2⟩ := h
    have hAeq : ∀ φ, A φ = (c ^ 2 + 1) * Real.cos φ ^ 2 - 1 := fun φ ↦ by
      dsimp [A]; nlinarith [Real.sin_sq_add_cos_sq φ]
    have hsinδ : Real.sin (-(δ n)) ≠ 0 := by
      rw [Real.sin_neg]; exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (hδ_pos n)
        (by linarith [hδ_pos n, h2δ_lt n])).ne'
    have hs_zero : ∀ x, A x = 0 → A (x + δ n) = 0 → Real.sin (2 * x + δ n) = 0 := fun x hx hy ↦ by
      rw [hAeq] at hx hy
      have hm := (mul_eq_zero.mp (by linear_combination hy - hx :
        (c ^ 2 + 1) * (Real.cos (x + δ n) ^ 2 - Real.cos x ^ 2) = 0)).resolve_left (by positivity)
      have hdiff : Real.cos (x + δ n) ^ 2 - Real.cos x ^ 2 =
          Real.sin (2 * x + δ n) * Real.sin (-(δ n)) := by
        rw [show 2 * x + δ n = x + (x + δ n) by ring, show -(δ n) = x - (x + δ n) by ring,
          Real.sin_add, Real.sin_sub]
        nlinarith [Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq (x + δ n)]
      exact (mul_eq_zero.mp (hdiff ▸ hm)).resolve_right hsinδ
    have hs1 := hs_zero φ₀ h0 h1
    have hs2 := hs_zero (φ₀ + δ n) h1 (by rw [add_assoc, ← two_mul]; exact h2)
    rw [show 2 * (φ₀ + δ n) + δ n = 2 * φ₀ + 3 * δ n by ring] at hs2
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hδ_pos n]) (h2δ_lt n)).ne'
      (by rw [show 2 * δ n = (2 * φ₀ + 3 * δ n) - (2 * φ₀ + δ n) by ring,
        Real.sin_sub, hs2, hs1]; ring)
  let φn : ℕ → ℝ := fun n ↦
    if A φ₀ ≠ 0 then φ₀ else if A (φ₀ + δ n) ≠ 0 then φ₀ + δ n else φ₀ + 2 * δ n
  have hA_ne : ∀ n : ℕ, A (φn n) ≠ 0 := fun n ↦ by
    rcases hA_exists n with h | h | h <;> dsimp [φn] <;> split_ifs <;> assumption
  let vn : ℕ → ℝ := fun n ↦ if v₀ ≠ 0 then v₀ else v₀ + δ n
  have hvn_ne : ∀ n : ℕ, vn n ≠ 0 := fun n ↦ by
    by_cases hv : v₀ = 0 <;> simp [vn, hv, (hδ_pos n).ne']
  let P : ℕ → ℝ → ℝ := fun n u ↦
    (u ^ 2 - vn n ^ 2 / s ^ 2) * (-2 * c * Real.sin (φn n) * Real.cos (φn n)) -
      (2 / s) * u * vn n * A (φn n)
  let un : ℕ → ℝ := fun n ↦
    if P n u₀ ≠ 0 then u₀ else if P n (u₀ + δ n) ≠ 0 then u₀ + δ n else u₀ + 2 * δ n
  have hP_ne : ∀ n : ℕ, P n (un n) ≠ 0 := fun n ↦ by
    by_cases h0 : P n u₀ = 0
    · by_cases h1 : P n (u₀ + δ n) = 0
      · simp only [un, h0, h1, ne_eq, not_true_eq_false, ↓reduceIte]; intro h2
        have hc2 : -2 * c * Real.sin (φn n) * Real.cos (φn n) = 0 :=
          (mul_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h2 - 2 * h1 + h0 :
            2 * (-2 * c * Real.sin (φn n) * Real.cos (φn n)) * δ n ^ 2 = 0)).resolve_right
            (pow_ne_zero 2 (hδ_pos n).ne'))).resolve_left two_ne_zero
        have h1st : P n (u₀ + δ n) - P n u₀ = 0 := by linarith
        dsimp [P] at h1st; rw [hc2] at h1st
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero two_ne_zero hs_ne) (hvn_ne n))
          (hA_ne n)) (hδ_pos n).ne' (by linarith)
      · simp [un, h0, h1]
    · simp [un, h0]
  have hsqz (a : ℝ) (f : ℕ → ℝ) (h1 : ∀ n, a ≤ f n) (h2 : ∀ n, f n ≤ a + 2 * δ n) :
      Tendsto f atTop (𝓝 a) :=
    tendsto_squeeze_div f a 2 (Real.pi / 8) (tendsto_div_add_one _) h1 h2
  let qn : ℕ → uS2 :=
    fun n ↦ ⟨(θ₀, φn n), (mem_U_S2_iff _).mpr ((mem_U_S2_iff z₀.proj.1).mp z₀.proj.2)⟩
  refine mem_closure_of_tendsto (tendsto_mkCotS2_coords (q := qn)
    (by
      simpa [qn, θ₀, φ₀] using (tendsto_const_nhds (x := θ₀)).prodMk_nhds
        (hsqz φ₀ φn (fun n ↦ by dsimp [φn]; split_ifs <;> linarith [hδ_pos n])
          (fun n ↦ by dsimp [φn]; split_ifs <;> linarith [hδ_pos n])))
    (hsqz u₀ un (fun n ↦ by dsimp [un]; split_ifs <;> linarith [hδ_pos n])
      (fun n ↦ by dsimp [un]; split_ifs <;> linarith [hδ_pos n]))
    (hsqz v₀ vn (fun n ↦ by dsimp [vn]; split_ifs <;> linarith [hδ_pos n])
      (fun n ↦ by dsimp [vn]; split_ifs <;> linarith [hδ_pos n])))
    (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [ex62IndepLocus, mem_ofPred_eq, pθ_mk, pφ_mk]; simpa [qn, P, A, s, c] using hP_ne n

private theorem hasDerivAt_ex62I2_vert (α : T*U_S2) :
    let s := Real.sin α.proj.1.1; let c := Real.cos α.proj.1.1
    let sf := Real.sin α.proj.1.2; let cf := Real.cos α.proj.1.2
    let u₀ := pθ α; let v₀ := pφ α
    let X := c ^ 2 * cf ^ 2 - sf ^ 2 + 2⁻¹ * (u₀ ^ 2 - v₀ ^ 2 / s ^ 2)
    let Y := u₀ * v₀ / s - 2 * c * sf * cf
    HasDerivAt (fun t : ℝ ↦ ex62I2 (mkVert α (SmoothForm.degreeOneEquiv dθ α.proj) t))
        (2 * X * u₀ + 2 * Y * (v₀ / s)) 0 ∧
      HasDerivAt (fun t : ℝ ↦ ex62I2 (mkVert α (SmoothForm.degreeOneEquiv dφ α.proj) t))
        (-2 * X * (v₀ / s ^ 2) + 2 * Y * (u₀ / s)) 0 := by
  intro s c sf cf u₀ v₀ X Y; have hu1 := hasDerivAt_pθ_fst α; have hv2 := hasDerivAt_pφ_snd α
  have hX1 := (((hu1.pow 2).sub_const (v₀ ^ 2 / s ^ 2)).const_mul (2⁻¹ : ℝ)).const_add
    (c ^ 2 * cf ^ 2 - sf ^ 2)
  have hY1 := ((hu1.mul_const v₀).div_const s).sub_const (2 * c * sf * cf)
  have hX2 := (((hasDerivAt_const 0 (u₀ ^ 2)).sub
    ((hv2.pow 2).div_const (s ^ 2))).const_mul (2⁻¹ : ℝ)).const_add (c ^ 2 * cf ^ 2 - sf ^ 2)
  have hY2 := ((hv2.const_mul u₀).div_const s).sub_const (2 * c * sf * cf)
  refine ⟨(((hX1.pow 2).add (hY1.pow 2)).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun _ ↦ by simp only [Pi.add_apply, Pi.pow_apply, ex62I2_apply, pθ_mk_dθ, pφ_mk_dθ,
        s, c, sf, cf, v₀])).congr_deriv (by
      dsimp only [X, Y, u₀, v₀, s, c, sf, cf]
      simp only [Pi.pow_apply, mkVert_zero, Nat.add_one_sub_one, pow_one]; ring),
    (((hX2.pow 2).add (hY2.pow 2)).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun _ ↦ by simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, ex62I2_apply, pθ_mk_dφ,
        pφ_mk_dφ, s, c, sf, cf, u₀])).congr_deriv (by
      dsimp only [X, Y, u₀, v₀, s, c, sf, cf]
      simp only [Pi.sub_apply, Pi.pow_apply, mkVert_zero, Nat.add_one_sub_one, pow_one]; ring)⟩

/-- Functional independence of `H` and `ex62I2` on `ex62IndepLocus`. -/
theorem linearIndependent_mvfderiv_ex62_I2 {α : T*U_S2} (hα : α ∈ ex62IndepLocus) :
    LinearIndependent ℝ
      ![mvfderiv I_cotS2 (mechanicalHamiltonian gS2 ex62Potential) α,
        mvfderiv I_cotS2 ex62I2 α] := by
  let H₀ := mechanicalHamiltonian gS2 ex62Potential
  obtain ⟨hI1, hI2⟩ := hasDerivAt_ex62I2_vert α
  let s := Real.sin α.proj.1.1; let c := Real.cos α.proj.1.1
  let sf := Real.sin α.proj.1.2; let cf := Real.cos α.proj.1.2
  let X := c ^ 2 * cf ^ 2 - sf ^ 2 + 2⁻¹ * (pθ α ^ 2 - pφ α ^ 2 / s ^ 2)
  let Y := pθ α * pφ α / s - 2 * c * sf * cf
  have hsin : s ≠ 0 := sin_ne_zero_of_mem_U_S2 α.proj
  refine linIndep_vert_S2 (H₀.contMDiff.mdifferentiableAt (by simp)) (mdifferentiableAt_ex62I2 α)
    (hasDerivAt_mechanicalHamiltonian_fst ex62Potential α)
    (hasDerivAt_mechanicalHamiltonian_snd ex62Potential α) hI1 hI2 ?_
  rw [ex62IndepLocus, mem_ofPred_eq] at hα
  rw [show pθ α * (-2 * X * (pφ α / s ^ 2) + 2 * Y * (pθ α / s)) -
      (2 * X * pθ α + 2 * Y * (pφ α / s)) * (pφ α / s ^ 2) =
      (2 / s) * ((pθ α ^ 2 - pφ α ^ 2 / s ^ 2) * (-2 * c * sf * cf) -
        (2 / s) * pθ α * pφ α * (c ^ 2 * cf ^ 2 - sf ^ 2)) from by
    dsimp [X, Y]; field_simp [hsin]; ring]
  exact mul_ne_zero (div_ne_zero two_ne_zero hsin) hα

private theorem linearIndependent_two_comb {E : Type*} [AddCommGroup E] [Module ℝ E]
    {u v : E} (huv : LinearIndependent ℝ ![u, v]) (a b d : ℝ) (ha : a ≠ 0) (hd : d ≠ 0) :
    LinearIndependent ℝ ![a • u, b • u + d • v] := by
  rw [Fintype.linearIndependent_iff] at huv ⊢
  intro c hc
  have h0 := huv ![c 0 * a + c 1 * b, c 1 * d] (by
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc ⊢
    change (c 0 * a + c 1 * b) • u + (c 1 * d) • v = 0
    change c 0 • (a • u) + c 1 • (b • u + d • v) = 0 at hc
    rw [← hc]; module)
  have hc1 : c 1 = 0 := (mul_eq_zero.mp (h0 1)).resolve_right hd
  have h00 := h0 0; simp only [Matrix.cons_val_zero, hc1, zero_mul, add_zero] at h00
  have hc0 : c 0 = 0 := (mul_eq_zero.mp h00).resolve_right ha
  intro i; fin_cases i <;> [exact hc0; exact hc1]

/-- Functional independence of `ex62F1 a₁ a₃` and `ex62F2 a₁ a₃` for `a₃ ≠ 0` on
`ex62IndepLocus`. -/
theorem linearIndependent_mvfderiv_ex62 (a₁ : ℝ) {a₃ : ℝ} (ha₃ : a₃ ≠ 0) {α : T*U_S2}
    (hα : α ∈ ex62IndepLocus) :
    LinearIndependent ℝ
      ![mvfderiv I_cotS2 (ex62F1 a₁ a₃) α, mvfderiv I_cotS2 (ex62F2 a₁ a₃) α] := by
  let H₀ := mechanicalHamiltonian gS2 ex62Potential
  have hH_md : MDifferentiableAt I_cotS2 𝓘(ℝ, ℝ) H₀ α := H₀.contMDiff.mdifferentiableAt (by simp)
  have hdF1 : mvfderiv I_cotS2 (ex62F1 a₁ a₃) α = (8 * a₃) • mvfderiv I_cotS2 H₀ α := by
    have hF1_eq : ex62F1 a₁ a₃ =
        (fun _ : T*U_S2 ↦ 4 * a₁) + (fun _ : T*U_S2 ↦ 8 * a₃) • ⇑H₀ :=
      funext fun z ↦ ex62F1_apply a₁ a₃ z
    rw [hF1_eq, mvfderiv_add (mdifferentiableAt_const (c := 4 * a₁))
        ((mdifferentiableAt_const (c := 8 * a₃)).smul hH_md),
      mvfderiv_const, zero_add, mvfderiv_const_smul_S2 (8 * a₃) hH_md]
  have hdF2 : mvfderiv I_cotS2 (ex62F2 a₁ a₃) α =
      (16 * a₃ * (a₁ + 2 * a₃ * H₀ α)) • mvfderiv I_cotS2 H₀ α +
        (4 * a₃ ^ 2) • mvfderiv I_cotS2 ex62I2 α :=
    mvfderiv_ex62F2 a₁ a₃ α
  rw [hdF1, hdF2]
  exact linearIndependent_two_comb (linearIndependent_mvfderiv_ex62_I2 hα)
    (8 * a₃) (16 * a₃ * (a₁ + 2 * a₃ * H₀ α)) (4 * a₃ ^ 2)
    (mul_ne_zero (by norm_num) ha₃) (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha₃))

end Example62

/-! ### Section 6 Note on the Degree-0 Term in `P_φ` (`ReebCosy.tex` v2, lines 1463 & 1489) -/

section Section6FormalizationNote

/-- Counterexample for the omitted `sin² θ` factor on `B₀` in `P_φ` at `ReebCosy.tex`
(`arXiv:2607.17407v2`, lines 1463+1466 and 1489+1493): for `A₀ = 0` and `B₀ = csc² θ`,
1. `(A₀, B₀)` satisfies the printed condition `∂_φ A₀ - sin² θ ∂_θ B₀ - sin(2θ) B₀ = 0` globally;
2. the literal printed Example 6.1 map `ex61SharpMap A₀ B₀ a₁ a₃` (with `B₀` in `P_φ`) is not a
   fouling map for any `a₁, a₃`;
3. the literal printed Example 6.2 map `ex62Map A₀ B₀ a₁ a₃` (with `B₀` in `P_φ`) is not a
   fouling map for any `a₁, a₃`;
4. restoring the `sin² θ` factor on `B₀` in `P_φ` (`ex61Map` and `ex62VecMap`) makes both maps
   fouling maps for all `a₁, a₃`. -/
theorem erratum_sec6_Pphi_sinSq_L1463_L1489 :
    let A₀ : C^∞⟮I_S2, uS2; ℝ⟯ := 0
    let B₀ : C^∞⟮I_S2, uS2; ℝ⟯ := invSinSq
    (∀ q : uS2, partialPhi A₀ q - Real.sin q.1.1 ^ 2 * partialTheta B₀ q -
        Real.sin (2 * q.1.1) * B₀ q = 0) ∧
      (∀ a₁ a₃ : ℝ,
        ¬ IsFoulingMap (mechanicalHamiltonian gS2 ex61Potential) (ex61SharpMap A₀ B₀ a₁ a₃)) ∧
      (∀ a₁ a₃ : ℝ,
        ¬ IsFoulingMap (mechanicalHamiltonian gS2 ex62Potential) (ex62Map A₀ B₀ a₁ a₃)) ∧
      (∀ a₁ a₃ : ℝ,
        IsFoulingMap (mechanicalHamiltonian gS2 ex61Potential) (ex61Map A₀ B₀ a₁ a₃) ∧
          IsFoulingMap (mechanicalHamiltonian gS2 ex62Potential) (ex62VecMap A₀ B₀ a₁ a₃)) := by
  intro A₀ B₀
  have hBθ (q : uS2) : partialTheta B₀ q = -(2 * Real.cos q.1.1 / Real.sin q.1.1 ^ 3) := by
    have h := (partials_of_hasFDerivAt (f := ⇑B₀) (fun y ↦ invSinSq_apply y)
      (hasFDerivAt_inv_sinSq_fst (sin_ne_zero_of_mem_U_S2 q))).1
    simpa only [smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, mul_one] using h
  have hT0 : ∀ q : uS2, partialPhi A₀ q - Real.sin q.1.1 ^ 2 * partialTheta B₀ q -
      Real.sin (2 * q.1.1) * B₀ q = 0 := fun q ↦ by
    have hsin := sin_ne_zero_of_mem_U_S2 q
    rw [partialPhi_zero, hBθ q, invSinSq_apply, Real.sin_two_mul]
    field_simp [hsin]; ring
  have hnot_closed : ¬ ∀ q : uS2, partialTheta B₀ q - partialPhi A₀ q = 0 := fun h ↦ by
    let q : uS2 := ⟨(Real.pi / 4, 0), mem_U_S2_quarter_pi 0⟩
    have hq := h q
    rw [hBθ q, partialPhi_zero, sub_zero] at hq
    have hsin_pos : 0 < Real.sin (Real.pi / 4) := sin_pos_of_mem_U_S2 q
    have hcos_pos : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
    have hnum : 2 * Real.cos (Real.pi / 4) / Real.sin (Real.pi / 4) ^ 3 > 0 := by positivity
    change -(2 * Real.cos (Real.pi / 4) / Real.sin (Real.pi / 4) ^ 3) = 0 at hq
    linarith
  refine ⟨hT0, fun a₁ a₃ h ↦ hnot_closed ((isFoulingMap_ex61SharpMap_iff A₀ B₀ a₁ a₃).mp h),
    fun a₁ a₃ h ↦ hnot_closed ((isFoulingMap_ex62Map_iff A₀ B₀ a₁ a₃).mp h),
    fun a₁ a₃ ↦ ⟨(isFoulingMap_ex61Map_iff A₀ B₀ a₁ a₃).mpr hT0,
      (isFoulingMap_ex62VecMap_iff A₀ B₀ a₁ a₃).mpr hT0⟩⟩

end Section6FormalizationNote

end Papers.arxiv_2607_17407
