module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Hoa Dinh, "Demailly's Conjecture in
   Quantum Language and Its Solution", arXiv:2609.05866 (v2), https://arxiv.org/abs/2609.05866.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPolynomial.Apolarity
public import Papers.arxiv_2609_05866.FockSpace
public import TauCeti.LinearAlgebra.Projectivization.Veronese

import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Section 1 (Part 2): Coherent Product States, Veronese Geometry, and Evaluation Overlaps

This module formalizes the coherent-state and Veronese-geometry layer from Section 1 of
Trung Hoa Dinh, *Demailly's Conjecture in Quantum Language and Its Solution*
(`arXiv:2609.05866v2`), under standard Lean axioms:

1. **Directional creation operators**: the linear form `oneParticleLinearForm` (`L_ψ`),
   directional creation `modeCreationOp` (`a†(ψ)`), its symmetric-tensor action via `consMul` and
   polynomial intertwining with multiplication by `L_ψ`, and iterated creation `modeCreationIter`
   (`(a†(ψ))^k`).
2. **Coherent product states and overlaps**: the symmetric product state `coherentProductState`
   (`|ψ; d⟩`), its Fischer–Bargmann realization `U_d(L_ψ^d / √(d!))`, generation from the vacuum
   via `(a†(ψ))^d`, exact overlap `⟪|ψ; d⟩, |φ; d⟩⟫_ℂ = ⟪ψ, φ⟫_ℂ ^ d`, and normalization.
3. **Veronese geometry and evaluation amplitudes**: the coordinate equivalence
   `veroneseCoordEquiv` intertwining `|ψ; d⟩` with `TauCeti.veroneseMonomials d ψ.ofLp` and
   `Projectivization.veronese`, conjugate polynomial states `polyState` (`|Φ_f⟩ = U_d(f^♯)`), and
   the transition-amplitude formula `f(ψ) = (√(d!))⁻¹ ⟪Φ_f, |ψ; d⟩⟫_ℂ`.
-/

public section

namespace Papers.arxiv_2609_05866

open MvPolynomial QuantumInformation
open scoped InnerProductSpace TensorProduct

private theorem equivMvPolynomial_modeBasis_ι (n : ℕ) (ψ : OneParticleSpace n) :
    SymmetricAlgebra.equivMvPolynomial (modeBasis n).toBasis
        (SymmetricAlgebra.ι ℂ (OneParticleSpace n) ψ) =
      linearForm ψ.ofLp := by
  rw [SymmetricAlgebra.equivMvPolynomial_ι, Module.Basis.constr_apply_fintype, linearForm_def]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Module.Basis.equivFun_apply, modeBasis_repr_apply, smul_eq_C_mul]

private theorem sqrt_factorial_pos (d : ℕ) : 0 < Real.sqrt (d.factorial : ℝ) :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos d))

private theorem sqrt_factorial_ne_zero (d : ℕ) : (Real.sqrt (d.factorial : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (sqrt_factorial_pos d).ne'

/-- One-particle linear form `L_ψ(y) = ∑_j ψ_j y_j` attached to `ψ : OneParticleSpace n`. -/
noncomputable def oneParticleLinearForm {n : ℕ} (ψ : OneParticleSpace n) :
    MvPolynomial (Fin (n + 1)) ℂ :=
  linearForm ψ.ofLp

/-- Definitional expansion of `oneParticleLinearForm`. -/
theorem oneParticleLinearForm_def {n : ℕ} (ψ : OneParticleSpace n) :
    oneParticleLinearForm ψ = linearForm ψ.ofLp := (rfl)

/-- Directional bosonic creation operator `a†(ψ) = ∑_j ψ_j a_j† : ℋ_d →ₗ[ℂ] ℋ_{d+1}`. -/
noncomputable def modeCreationOp (n d : ℕ) (ψ : OneParticleSpace n) :
    BosonicSector n d →ₗ[ℂ] BosonicSector n (d + 1) :=
  ∑ j : Fin (n + 1), ψ.ofLp j • creationOp n d j

/-- Pointwise action of `modeCreationOp n d ψ`. -/
theorem modeCreationOp_apply (n d : ℕ) (ψ : OneParticleSpace n) (x : BosonicSector n d) :
    modeCreationOp n d ψ x = ∑ j : Fin (n + 1), ψ.ofLp j • creationOp n d j x := by
  rw [modeCreationOp, LinearMap.sum_apply]
  rfl

/-- `a†(ψ)` corresponds under `U_d` to multiplication by `L_ψ(y)`. -/
theorem modeCreationOp_polyToBosonic (n d : ℕ) (ψ : OneParticleSpace n)
    (p : homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    modeCreationOp n d ψ (polyToBosonic n d p) =
      polyToBosonic n (d + 1)
        ⟨oneParticleLinearForm ψ * p.1,
          (mem_homogeneousSubmodule (d + 1) _).mpr (by
            rw [Nat.add_comm d 1]
            exact (isHomogeneous_linearForm ψ.ofLp).mul
              ((mem_homogeneousSubmodule d p.1).mp p.2))⟩ := by
  rw [modeCreationOp]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, creationOp_polyToBosonic, ← map_smul,
    ← map_sum]
  congr 1
  ext1
  simp [oneParticleLinearForm_def, linearForm_def, mulXHom_apply, smul_eq_C_mul, Finset.sum_mul,
    mul_assoc]

/-- `a†(ψ)` acts on symmetric tensors as `√(d + 1) • consMul ψ`. -/
theorem modeCreationOp_eq_consMul (n d : ℕ) (ψ : OneParticleSpace n) :
    modeCreationOp n d ψ =
      (Real.sqrt ((d + 1 : ℕ) : ℝ) : ℂ) •
        ((BosonicSector.symEquiv n (d + 1)).toLinearMap ∘ₗ
          SymmetricPower.consMul ℂ (OneParticleSpace n) d ψ ∘ₗ
          (BosonicSector.symEquiv n d).symm.toLinearMap) := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨p, rfl⟩ := (polyToBosonic n d).surjective x
  apply (bosonicToPoly n (d + 1)).injective
  ext1
  have hfac : ((d + 1).factorial : ℝ) = (d + 1 : ℕ) * (d.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ d
  have hsqrt : (Real.sqrt (((d + 1).factorial : ℕ) : ℝ) : ℂ) =
      (Real.sqrt ((d + 1 : ℕ) : ℝ) : ℂ) * (Real.sqrt (d.factorial : ℝ) : ℂ) := by
    rw [hfac, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul]
  have hne : (Real.sqrt ((d + 1 : ℕ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos d))).ne'
  have hsym : SymmetricAlgebra.equivMvPolynomial (modeBasis n).toBasis
      (TauCeti.SymmetricPower.toSymmetricAlgebra ℂ (OneParticleSpace n) d
        ((symToHomogeneousPoly n d).symm ((Real.sqrt (d.factorial : ℝ) : ℂ) • p))) =
      ((Real.sqrt (d.factorial : ℝ) : ℂ) • p : homogeneousSubmodule (Fin (n + 1)) ℂ d).1 := by
    rw [← coe_symToHomogeneousPoly_apply]
    exact congrArg Subtype.val ((symToHomogeneousPoly n d).apply_symm_apply _)
  rw [modeCreationOp_polyToBosonic, ← polyToBosonic_symm, LinearEquiv.symm_apply_apply,
    polyToBosonic_symm, bosonicToPoly_apply, Submodule.coe_smul, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, BosonicSector.symEquiv_symm_apply, BosonicSector.symEquiv_apply,
    BosonicSector.ofSym_smul, BosonicSector.ofSym_toSym, polyToBosonic_apply,
    BosonicSector.ofSym_toSym, coe_symToHomogeneousPoly_apply, map_smul,
    SymmetricPower.toSymmetricAlgebra_consMul, map_smul, map_mul,
    equivMvPolynomial_modeBasis_ι, ← oneParticleLinearForm_def, hsym, Submodule.coe_smul,
    hsqrt, mul_inv]
  simp only [smul_eq_C_mul, map_mul]
  calc oneParticleLinearForm ψ * p.1
      = (C ((Real.sqrt ((d + 1 : ℕ) : ℝ) : ℂ)⁻¹ * (Real.sqrt ((d + 1 : ℕ) : ℝ) : ℂ)) *
          C ((Real.sqrt (d.factorial : ℝ) : ℂ)⁻¹ * (Real.sqrt (d.factorial : ℝ) : ℂ))) *
          (oneParticleLinearForm ψ * p.1) := by
        rw [inv_mul_cancel₀ hne, inv_mul_cancel₀ (sqrt_factorial_ne_zero d), map_one, one_mul,
          one_mul]
    _ = C (Real.sqrt ((d + 1 : ℕ) : ℝ) : ℂ)⁻¹ * C (Real.sqrt (d.factorial : ℝ) : ℂ)⁻¹ *
          (C (Real.sqrt ((d + 1 : ℕ) : ℝ) : ℂ) *
            (oneParticleLinearForm ψ * (C (Real.sqrt (d.factorial : ℝ) : ℂ) * p.1))) := by
        simp only [map_mul]
        ring

/-- Iterated directional creation `(a†(ψ))^k : ℋ_r →ₗ[ℂ] ℋ_{r + k}`. -/
noncomputable def modeCreationIter (n r : ℕ) :
    ∀ k : ℕ, OneParticleSpace n → BosonicSector n r →ₗ[ℂ] BosonicSector n (r + k)
  | 0, _ => LinearMap.id
  | k + 1, ψ => modeCreationOp n (r + k) ψ ∘ₗ modeCreationIter n r k ψ

/-- Base case `k = 0` of `modeCreationIter`. -/
@[simp, grind =]
theorem modeCreationIter_zero (n r : ℕ) (ψ : OneParticleSpace n) :
    modeCreationIter n r 0 ψ = LinearMap.id := (rfl)

/-- Recursive step of `modeCreationIter`. -/
theorem modeCreationIter_succ (n r k : ℕ) (ψ : OneParticleSpace n) :
    modeCreationIter n r (k + 1) ψ =
      modeCreationOp n (r + k) ψ ∘ₗ modeCreationIter n r k ψ := (rfl)

/-- Iterated creation `(a†(ψ))^k` corresponds under `U_r` to multiplication by `L_ψ(y)^k`. -/
theorem modeCreationIter_polyToBosonic (n r : ℕ) :
    ∀ (k : ℕ) (ψ : OneParticleSpace n) (p : homogeneousSubmodule (Fin (n + 1)) ℂ r),
      modeCreationIter n r k ψ (polyToBosonic n r p) =
        polyToBosonic n (r + k)
          ⟨oneParticleLinearForm ψ ^ k * p.1,
            (mem_homogeneousSubmodule (r + k) _).mpr (by
              have h1 := (isHomogeneous_linearForm ψ.ofLp).pow k
              rw [one_mul] at h1
              rw [Nat.add_comm r k]
              exact h1.mul ((mem_homogeneousSubmodule r p.1).mp p.2))⟩
  | 0, _, p => by
    simp only [modeCreationIter, LinearMap.id_apply, pow_zero, one_mul, Nat.add_zero]
  | k + 1, ψ, p => by
    rw [modeCreationIter, LinearMap.comp_apply, modeCreationIter_polyToBosonic n r k ψ p,
      modeCreationOp_polyToBosonic]
    congr 1
    ext1
    simp [pow_succ', mul_assoc]

/-- Coherent `d`-boson symmetric product state `|ψ; d⟩ = |ψ⟩^{⊗ d}` in `BosonicSector n d`. -/
noncomputable def coherentProductState (n d : ℕ) (ψ : OneParticleSpace n) :
    BosonicSector n d :=
  BosonicSector.toSym (⨂ₛ[ℂ] (_ : Fin d), ψ)

/-- Definitional expansion of `coherentProductState n d ψ` as the symmetric tensor power
`⨂ₛ[ℂ] _, ψ`. -/
theorem coherentProductState_eq_tprod (n d : ℕ) (ψ : OneParticleSpace n) :
    coherentProductState n d ψ = BosonicSector.toSym (⨂ₛ[ℂ] (_ : Fin d), ψ) := (rfl)

/-- Fischer–Bargmann realization of the coherent product state:
`U_d(L_ψ^d / √(d!)) = |ψ; d⟩`. -/
theorem coherentProductState_eq_fischerBargmann_linearForm_pow (n d : ℕ)
    (ψ : OneParticleSpace n) :
    polyToBosonic n d
      ⟨((Real.sqrt (d.factorial : ℝ) : ℂ)⁻¹) • oneParticleLinearForm ψ ^ d,
        Submodule.smul_mem _ _ ((mem_homogeneousSubmodule d _).mpr (by
          have h1 := (isHomogeneous_linearForm ψ.ofLp).pow d
          rwa [one_mul] at h1))⟩ =
      coherentProductState n d ψ := by
  apply (bosonicToPoly n d).injective
  rw [← polyToBosonic_symm, LinearEquiv.symm_apply_apply]
  ext1
  rw [polyToBosonic_symm, bosonicToPoly_apply, Submodule.coe_smul,
    coherentProductState_eq_tprod, BosonicSector.ofSym_toSym, coe_symToHomogeneousPoly_apply,
    TauCeti.SymmetricPower.toSymmetricAlgebra_tprod, map_prod, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, equivMvPolynomial_modeBasis_ι,
    ← oneParticleLinearForm_def]

/-- Degree cast equivalence `ℋ_a ≃ₗ[ℂ] ℋ_b` along `h : a = b`. -/
noncomputable def bosonicCast (n : ℕ) {a b : ℕ} (h : a = b) :
    BosonicSector n a ≃ₗ[ℂ] BosonicSector n b where
  toFun x := h ▸ x
  invFun y := h.symm ▸ y
  left_inv x := by subst h; rfl
  right_inv y := by subst h; rfl
  map_add' x y := by subst h; rfl
  map_smul' c x := by subst h; rfl

/-- Definitional action of `bosonicCast`. -/
theorem bosonicCast_apply (n : ℕ) {a b : ℕ} (h : a = b) (x : BosonicSector n a) :
    bosonicCast n h x = h ▸ x := (rfl)

/-- Casting a sector to itself is the identity. -/
@[simp, grind =]
theorem bosonicCast_rfl (n a : ℕ) (h : a = a) (x : BosonicSector n a) :
    bosonicCast n h x = x := by
  cases h
  rfl

/-- `bosonicCast` intertwines `polyToBosonic` across equal degrees. -/
theorem bosonicCast_polyToBosonic (n : ℕ) {a b : ℕ} (h : a = b)
    (p : homogeneousSubmodule (Fin (n + 1)) ℂ a) :
    bosonicCast n h (polyToBosonic n a p) =
      polyToBosonic n b ⟨p.1, h ▸ p.2⟩ := by
  subst h; rfl

/-- Creation-operator generation from the vacuum:
`((a†(ψ))^d / √(d!)) |Ω⟩ = |ψ; d⟩` (up to the canonical degree cast `0 + d = d`). -/
theorem coherentProductState_eq_modeCreationIter_vacuum (n d : ℕ) (ψ : OneParticleSpace n) :
    ((Real.sqrt (d.factorial : ℝ) : ℂ)⁻¹) •
        bosonicCast n (Nat.zero_add d) (modeCreationIter n 0 d ψ (fockVacuum n)) =
      coherentProductState n d ψ := by
  rw [← polyToBosonic_one_eq_fockVacuum, modeCreationIter_polyToBosonic,
    bosonicCast_polyToBosonic, ← map_smul,
    ← coherentProductState_eq_fischerBargmann_linearForm_pow]
  congr 1
  ext1
  simp

private lemma fischerInner_linearForm_pow (n d : ℕ) (ψ φ : OneParticleSpace n) :
    fischerInner (oneParticleLinearForm ψ ^ d) (oneParticleLinearForm φ ^ d) =
      (d.factorial : ℂ) * ⟪ψ, φ⟫_ℂ ^ d := by
  have hconj : map (starRingEnd ℂ) (oneParticleLinearForm ψ) =
      linearForm (fun j ↦ star (ψ.ofLp j)) := by
    simp [oneParticleLinearForm_def, linearForm_def, map_sum, RCLike.star_def]
  have hhom : (linearForm (fun j ↦ star (ψ.ofLp j)) ^ d).IsHomogeneous d := by
    have h1 := (isHomogeneous_linearForm (fun j ↦ star (ψ.ofLp j))).pow d
    rwa [one_mul] at h1
  rw [fischerInner_eq_fischerBilin_map_conj, RingHom.map_pow, hconj, oneParticleLinearForm_def φ,
    fischerBilin_linearForm_pow φ.ofLp hhom, RingHom.map_pow, eval_linearForm,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Exact overlap of two coherent product states: `⟪|ψ; d⟩, |φ; d⟩⟫_ℂ = ⟪ψ, φ⟫_ℂ ^ d`. -/
theorem inner_coherentProductState (n d : ℕ) (ψ φ : OneParticleSpace n) :
    ⟪coherentProductState n d ψ, coherentProductState n d φ⟫_ℂ = ⟪ψ, φ⟫_ℂ ^ d := by
  rw [← coherentProductState_eq_fischerBargmann_linearForm_pow n d ψ,
    ← coherentProductState_eq_fischerBargmann_linearForm_pow n d φ,
    inner_polyToBosonic, fischerInner_smul_left, fischerInner_smul_right,
    fischerInner_linearForm_pow]
  have hpos : (0 : ℝ) < d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hsq : (Real.sqrt (d.factorial : ℝ) : ℂ) * (Real.sqrt (d.factorial : ℝ) : ℂ) =
      (d.factorial : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hpos.le
  have hs_ne : (Real.sqrt (d.factorial : ℝ) : ℂ) ≠ 0 := sqrt_factorial_ne_zero d
  rw [RCLike.star_def, map_inv₀, Complex.conj_ofReal, ← hsq]
  calc (Real.sqrt (d.factorial : ℝ) : ℂ)⁻¹ *
        ((Real.sqrt (d.factorial : ℝ) : ℂ)⁻¹ *
          ((Real.sqrt (d.factorial : ℝ) : ℂ) * (Real.sqrt (d.factorial : ℝ) : ℂ) *
            ⟪ψ, φ⟫_ℂ ^ d))
      = ((Real.sqrt (d.factorial : ℝ) : ℂ)⁻¹ * (Real.sqrt (d.factorial : ℝ) : ℂ)) *
          ((Real.sqrt (d.factorial : ℝ) : ℂ)⁻¹ * (Real.sqrt (d.factorial : ℝ) : ℂ)) *
          ⟪ψ, φ⟫_ℂ ^ d := by ring
    _ = ⟪ψ, φ⟫_ℂ ^ d := by rw [inv_mul_cancel₀ hs_ne, one_mul, one_mul]

/-- If `ψ` is a normalized one-particle state, then `|ψ; d⟩` is a normalized `d`-boson state. -/
theorem isNormalizedState_coherentProductState (n d : ℕ) {ψ : OneParticleSpace n}
    (hψ : IsNormalizedState ψ) : IsNormalizedState (coherentProductState n d ψ) := by
  rw [isNormalizedState_iff] at hψ ⊢
  have hsq : ‖coherentProductState n d ψ‖ ^ 2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_coherentProductState,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ, hψ]
    simp
  nlinarith [norm_nonneg (coherentProductState n d ψ)]

/-- `ℂ`-linear isomorphism identifying `BosonicSector n d` with the degree-`d` Veronese
coordinate space `Fin (TauCeti.veroneseDim (n + 1) d) → ℂ`, sending `|ψ; d⟩` to
`TauCeti.veroneseMonomials d ψ.ofLp`. -/
noncomputable def veroneseCoordEquiv (n d : ℕ) :
    BosonicSector n d ≃ₗ[ℂ] (Fin (TauCeti.veroneseDim (n + 1) d) → ℂ) :=
  (bosonicToPoly n d).trans <|
    (TauCeti.homogeneousMonomialBasis (σ := Fin (n + 1)) (R := ℂ) d).repr.trans <|
      (Finsupp.linearEquivFunOnFinite ℂ ℂ _).trans <|
        { toFun := fun f k ↦
            ((multiFactorial (Finsupp.equivFunOnFinite.symm
                (TauCeti.veroneseExponent (n + 1) d k)) : ℂ) /
              (Real.sqrt (d.factorial : ℝ) : ℂ)) *
              f ⟨Finsupp.equivFunOnFinite.symm (TauCeti.veroneseExponent (n + 1) d k), by
                rw [Finsupp.degree_eq_sum]
                simp⟩
          invFun := fun g α ↦
            ((Real.sqrt (d.factorial : ℝ) : ℂ) / (multiFactorial α.1 : ℂ)) *
              g ((TauCeti.veroneseExponentEquiv (n + 1) d).symm
                ⟨Finsupp.equivFunOnFinite α.1, by
                  simpa [Finsupp.degree_eq_sum] using α.2⟩)
          left_inv := fun f ↦ by
            ext α
            dsimp only
            have hm_ne : (multiFactorial α.1 : ℂ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α.1)
            have hs_ne : (Real.sqrt (d.factorial : ℝ) : ℂ) ≠ 0 := sqrt_factorial_ne_zero d
            have hk : Finsupp.equivFunOnFinite.symm (TauCeti.veroneseExponent (n + 1) d
                ((TauCeti.veroneseExponentEquiv (n + 1) d).symm
                  ⟨Finsupp.equivFunOnFinite α.1, by
                    simpa [Finsupp.degree_eq_sum] using α.2⟩)) =
                α.1 := by
              rw [TauCeti.veroneseExponent_veroneseExponentEquiv_symm,
                Finsupp.equivFunOnFinite.symm_apply_apply]
            have hksub : (⟨Finsupp.equivFunOnFinite.symm (TauCeti.veroneseExponent (n + 1) d
                ((TauCeti.veroneseExponentEquiv (n + 1) d).symm
                  ⟨Finsupp.equivFunOnFinite α.1, by
                    simpa [Finsupp.degree_eq_sum] using α.2⟩)),
                by rw [hk]; exact α.2⟩ :
                {β : Fin (n + 1) →₀ ℕ // β.degree = d}) = α := Subtype.ext hk
            rw [hksub, hk]
            field_simp
          right_inv := fun g ↦ by
            ext k
            dsimp only
            let α : {β : Fin (n + 1) →₀ ℕ // β.degree = d} :=
              ⟨Finsupp.equivFunOnFinite.symm (TauCeti.veroneseExponent (n + 1) d k), by
                rw [Finsupp.degree_eq_sum]; simp⟩
            have hm_ne : (multiFactorial α.1 : ℂ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α.1)
            have hs_ne : (Real.sqrt (d.factorial : ℝ) : ℂ) ≠ 0 := sqrt_factorial_ne_zero d
            have hk : (TauCeti.veroneseExponentEquiv (n + 1) d).symm
                ⟨Finsupp.equivFunOnFinite α.1, by
                  simpa [Finsupp.degree_eq_sum] using α.2⟩ = k := by
              apply (TauCeti.veroneseExponentEquiv (n + 1) d).injective
              ext i
              simp [α]
            change ((multiFactorial α.1 : ℂ) / (Real.sqrt (d.factorial : ℝ) : ℂ)) *
                ((Real.sqrt (d.factorial : ℝ) : ℂ) / (multiFactorial α.1 : ℂ) *
                  g ((TauCeti.veroneseExponentEquiv (n + 1) d).symm
                    ⟨Finsupp.equivFunOnFinite α.1, by
                      simpa [Finsupp.degree_eq_sum] using α.2⟩)) = g k
            rw [hk]
            field_simp
          map_add' := fun f₁ f₂ ↦ by ext k; simp [mul_add]
          map_smul' := fun c f ↦ by ext k; simp [mul_left_comm] }

/-- `veroneseCoordEquiv` maps `|ψ; d⟩` to `TauCeti.veroneseMonomials d ψ.ofLp`. -/
theorem veroneseCoordEquiv_coherentProductState (n d : ℕ) (ψ : OneParticleSpace n) :
    veroneseCoordEquiv n d (coherentProductState n d ψ) =
      TauCeti.veroneseMonomials d ψ.ofLp := by
  ext k
  rw [← coherentProductState_eq_fischerBargmann_linearForm_pow]
  set α : Fin (n + 1) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (TauCeti.veroneseExponent (n + 1) d k)
  have hdeg : α.degree = d := by
    rw [Finsupp.degree_eq_sum]
    simp [α]
  have hcoeff : (oneParticleLinearForm ψ ^ d).coeff α =
      (α.multinomial : ℂ) * α.prod (fun i m ↦ ψ.ofLp i ^ m) := by
    rw [oneParticleLinearForm_def, linearForm_def]
    have hsum : (∑ i : Fin (n + 1), C (ψ.ofLp i) * X i : MvPolynomial (Fin (n + 1)) ℂ) =
        ∑ i : Fin (n + 1), ψ.ofLp i • X i :=
      Finset.sum_congr rfl fun _ _ ↦ (smul_eq_C_mul _ _).symm
    rw [hsum, coeff_linearCombination_X_pow_of_fintype]
    change (if α.degree = d then _ else _) = _
    simp [hdeg]
  have hspec : (multiFactorial α : ℂ) * (α.multinomial : ℂ) = (d.factorial : ℂ) := by
    exact_mod_cast (show multiFactorial α * α.multinomial = d.factorial by
      rw [Finsupp.multinomial_eq, multiFactorial_def]
      simpa [Finsupp.prod, Finsupp.sum] using
        (Nat.multinomial_spec α.support α).trans (congrArg Nat.factorial hdeg))
  have hm_ne : (multiFactorial α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)
  have hd_ne : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hs_ne : (Real.sqrt (d.factorial : ℝ) : ℂ) ≠ 0 := sqrt_factorial_ne_zero d
  have hsq : (Real.sqrt (d.factorial : ℝ) : ℂ) * (Real.sqrt (d.factorial : ℝ) : ℂ) =
      (d.factorial : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)
  rw [veroneseCoordEquiv, LinearEquiv.trans_apply, ← polyToBosonic_symm,
    LinearEquiv.symm_apply_apply]
  simp only [LinearEquiv.trans_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Finsupp.linearEquivFunOnFinite_apply, TauCeti.homogeneousMonomialBasis_repr_apply,
    MvPolynomial.coeff_smul, smul_eq_mul, TauCeti.veroneseMonomials_apply]
  have hprod : α.prod (fun i m ↦ ψ.ofLp i ^ m) =
      ∏ i : Fin (n + 1), ψ.ofLp i ^ TauCeti.veroneseExponent (n + 1) d k i := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    rfl
  rw [hcoeff, hprod]
  calc ((multiFactorial α : ℂ) / (Real.sqrt (d.factorial : ℝ) : ℂ)) *
        ((Real.sqrt (d.factorial : ℝ) : ℂ)⁻¹ *
          ((α.multinomial : ℂ) * ∏ i, ψ.ofLp i ^ TauCeti.veroneseExponent (n + 1) d k i))
      = (((multiFactorial α : ℂ) * (α.multinomial : ℂ)) /
          ((Real.sqrt (d.factorial : ℝ) : ℂ) * (Real.sqrt (d.factorial : ℝ) : ℂ))) *
          ∏ i, ψ.ofLp i ^ TauCeti.veroneseExponent (n + 1) d k i := by ring
    _ = ∏ i, ψ.ofLp i ^ TauCeti.veroneseExponent (n + 1) d k i := by
        rw [hspec, hsq, div_self hd_ne, one_mul]

/-- Projectively, `[ψ] ↦ [|ψ; d⟩]` agrees via `veroneseCoordEquiv` with the degree-`d` Veronese
embedding `Projectivization.veronese ℂ d`. -/
theorem veronese_coherentProductState (n d : ℕ) {ψ : OneParticleSpace n} (hψ : ψ.ofLp ≠ 0)
    (hcoh : coherentProductState n d ψ ≠ 0) :
    Projectivization.map (veroneseCoordEquiv n d).toLinearMap (veroneseCoordEquiv n d).injective
        (Projectivization.mk ℂ (coherentProductState n d ψ) hcoh) =
      Projectivization.veronese ℂ d (Projectivization.mk ℂ ψ.ofLp hψ) := by
  rw [Projectivization.map_mk, Projectivization.veronese_mk]
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    ⟨1, by rw [one_smul, LinearEquiv.coe_toLinearMap, veroneseCoordEquiv_coherentProductState]⟩

/-- Conjugate-coefficient polynomial `f^♯(y) = ∑_α conj(f_α) y^α`. -/
noncomputable def sharpPoly {σ : Type*} (f : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  map (starRingEnd ℂ) f

/-- Definitional expansion of `sharpPoly`. -/
theorem sharpPoly_def {σ : Type*} (f : MvPolynomial σ ℂ) :
    sharpPoly f = map (starRingEnd ℂ) f := (rfl)

/-- Applying `sharpPoly` to zero gives zero. -/
@[simp, grind =]
theorem sharpPoly_zero {σ : Type*} : sharpPoly (0 : MvPolynomial σ ℂ) = 0 := by
  rw [sharpPoly_def, map_zero]

/-- `sharpPoly` preserves homogeneity of degree `d`. -/
theorem isHomogeneous_sharpPoly {σ : Type*} {f : MvPolynomial σ ℂ} {d : ℕ}
    (hf : f.IsHomogeneous d) : (sharpPoly f).IsHomogeneous d := by
  rw [sharpPoly_def]
  exact hf.map _

/-- `sharpPoly` is an involution. -/
@[simp, grind =]
theorem sharpPoly_sharpPoly {σ : Type*} (f : MvPolynomial σ ℂ) :
    sharpPoly (sharpPoly f) = f := by
  ext α
  simp only [sharpPoly_def, coeff_map, starRingEnd_apply, star_star]

/-- Bosonic state `|Φ_f⟩ = U_d(f^♯)` representing a degree-`d` homogeneous polynomial `f`. -/
noncomputable def polyState (n d : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ)
    (hf : f ∈ homogeneousSubmodule (Fin (n + 1)) ℂ d) : BosonicSector n d :=
  polyToBosonic n d ⟨sharpPoly f,
    (mem_homogeneousSubmodule d _).mpr
      (isHomogeneous_sharpPoly ((mem_homogeneousSubmodule d f).mp hf))⟩

/-- Definitional expansion of `polyState`. -/
theorem polyState_def (n d : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ)
    (hf : f ∈ homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    polyState n d f hf =
      polyToBosonic n d ⟨sharpPoly f,
        (mem_homogeneousSubmodule d _).mpr
          (isHomogeneous_sharpPoly ((mem_homogeneousSubmodule d f).mp hf))⟩ :=
  (rfl)

/-- `bosonicToPoly` recovers `sharpPoly f` from `polyState n d f hf`. -/
@[simp, grind =]
theorem bosonicToPoly_polyState (n d : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ)
    (hf : f ∈ homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    (bosonicToPoly n d (polyState n d f hf) : MvPolynomial (Fin (n + 1)) ℂ) = sharpPoly f := by
  rw [polyState_def, ← polyToBosonic_symm, LinearEquiv.symm_apply_apply]

/-- Transition-amplitude evaluation formula:
`f(ψ) = (1 / √(d!)) ⟪Φ_f, |ψ; d⟩⟫_ℂ`. -/
theorem eval_eq_overlap_coherentProductState (n d : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ)
    (hf : f ∈ homogeneousSubmodule (Fin (n + 1)) ℂ d) (ψ : OneParticleSpace n) :
    eval ψ.ofLp f =
      ((Real.sqrt (d.factorial : ℝ) : ℂ)⁻¹) *
        ⟪polyState n d f hf, coherentProductState n d ψ⟫_ℂ := by
  rw [polyState, ← coherentProductState_eq_fischerBargmann_linearForm_pow, inner_polyToBosonic,
    fischerInner_smul_right, fischerInner_eq_fischerBilin_map_conj,
    show map (starRingEnd ℂ) (sharpPoly f) = f from sharpPoly_sharpPoly f,
    oneParticleLinearForm_def,
    fischerBilin_linearForm_pow ψ.ofLp ((mem_homogeneousSubmodule d f).mp hf)]
  have hpos : (0 : ℝ) < d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hsq : (Real.sqrt (d.factorial : ℝ) : ℂ) * (Real.sqrt (d.factorial : ℝ) : ℂ) =
      (d.factorial : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hpos.le
  have hs_ne : (Real.sqrt (d.factorial : ℝ) : ℂ) ≠ 0 := sqrt_factorial_ne_zero d
  rw [← hsq]
  calc (eval ψ.ofLp) f
      = ((Real.sqrt (d.factorial : ℝ) : ℂ)⁻¹ * (Real.sqrt (d.factorial : ℝ) : ℂ)) *
          ((Real.sqrt (d.factorial : ℝ) : ℂ)⁻¹ * (Real.sqrt (d.factorial : ℝ) : ℂ)) *
          (eval ψ.ofLp) f := by
        rw [inv_mul_cancel₀ hs_ne, one_mul, one_mul]
    _ = (Real.sqrt (d.factorial : ℝ) : ℂ)⁻¹ *
          ((Real.sqrt (d.factorial : ℝ) : ℂ)⁻¹ *
            ((Real.sqrt (d.factorial : ℝ) : ℂ) * (Real.sqrt (d.factorial : ℝ) : ℂ) *
              (eval ψ.ofLp) f)) := by
        ring

end Papers.arxiv_2609_05866
