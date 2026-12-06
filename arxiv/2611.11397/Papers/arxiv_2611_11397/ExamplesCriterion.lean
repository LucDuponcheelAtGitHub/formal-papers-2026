module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruyong Feng, "Inverse problem in difference
   Galois theory", arXiv:2611.11397 (v1), https://arxiv.org/abs/2611.11397. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_11397.Examples
public import Papers.arxiv_2611_11397.ExamplesNormalizer
import Papers.arxiv_2611_11397.Criterion

/-!
# Picard--Vessiot Realization of the Section 4.1--4.3 Examples

This module pairs the rigidity criterion (`Criterion.criterion`) with the explicit verifications
in `Examples` and `ExamplesNormalizer` for Sections 4.1--4.3 of Ruyong Feng's
*Inverse problem in difference Galois theory*:
- **§4.1** (`\label{sub_original_8_1}`): `slTwoEx_isPV_and_gal_eq` realizes $\mathrm{SL}_2(C)$
  as the difference Galois group of $\sigma(Y) = A Y$ over $(C(x), \sigma)$;
- **§4.2** (`\label{sub_original_8_2}`): `glOneEx_isPV_and_gal_eq` realizes $\mathrm{GL}_1(C)$
  using $t \in C$ with $t^3 = 2$ (whose existence over an algebraically closed field $C$ is
  recorded in `exists_cube_root_two`);
- **§4.3** (`\label{sub_original_8_3}`): `normalizerEx_isPV_and_gal_eq` realizes the nonsplit
  normalizer $N_{\mathrm{SL}_2}(T)$ as a difference Galois group over $(C(x), \sigma)$.
-/

namespace Papers.arxiv_2611_11397

public section

universe u

open CategoryTheory WithConv

/-- Over an algebraically closed field $C$, there exists $t \in C$ with $t^3 = 2$. -/
theorem exists_cube_root_two (C : Type*) [Field C] [IsAlgClosed C] :
    ∃ t : C, t ^ 3 = 2 := by
  have hdeg : (Polynomial.X ^ 3 - Polynomial.C (2 : C)).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num) (2 : C)]
    decide
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 3 - Polynomial.C (2 : C)) hdeg
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at ht
  exact ⟨t, ht⟩

/-- **§4.1** (`\label{sub_original_8_1}`): The system $\sigma(Y) = \mathrm{slTwoExA}\, Y$ admits
a difference Picard--Vessiot ring over $(C(x), \sigma)$ with fundamental matrix
$Z \in \mathrm{SL}_2(R)$ and difference Galois group $\mathrm{SL}_2(C)$. -/
theorem slTwoEx_isPV_and_gal_eq (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra (RatFunc C) R) (_ : Algebra C R)
      (_ : IsScalarTower C (RatFunc C) R) (σ_R : R →+* R)
      (Z : Matrix.GeneralLinearGroup (Fin 2) R),
      σ_R.IsDifferencePicardVessiotRingFor (shiftHom C)
          (slTwoExA C : Matrix (Fin 2) (Fin 2) (RatFunc C)) Z ∧
        (TauCeti.GeneralLinear.pointsMulEquiv 2).symm Z ∈
          TauCeti.CommHopfAlgCat.quotientPointsSubgroup
            (TauCeti.GeneralLinear.coordinateHopfAlgebra C 2) (slTwoHopfIdeal C)
            (CommAlgCat.of C R) ∧
        Set.range (fun τ : RingHom.DifferenceGal (shiftHom C) σ_R ↦
            RingHom.differenceGalMatrix Z τ.toAlgEquiv) =
          Set.range (fun g : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
              (TauCeti.GeneralLinear.coordinateHopfAlgebra C 2) (slTwoHopfIdeal C)
              (CommAlgCat.of C C) ↦
            Matrix.GeneralLinearGroup.map (algebraMap C R)
              (TauCeti.GeneralLinear.pointsMulEquiv 2 g.1)) := by
  let A_pt : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C 2) (slTwoHopfIdeal C)
      (CommAlgCat.of C (RatFunc C)) :=
    ⟨(TauCeti.GeneralLinear.pointsMulEquiv 2).symm (slTwoExA C), slTwoExA_mem_slTwo C⟩
  have hrig : IsRigidityHypothesis (slTwoHopfIdeal C) A_pt := by
    rw [isRigidityHypothesis_iff]
    refine ⟨1, ?_, ?_, ?_⟩
    · have h1 : liftSubgroupPoint (slTwoHopfIdeal C)
          (1 : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
            (TauCeti.GeneralLinear.coordinateHopfAlgebra C 2) (slTwoHopfIdeal C)
            (CommAlgCat.of C C)) = 1 := by
        apply TauCeti.CommHopfAlgCat.quotientPointsHom_injective
        rw [quotientPointsHom_liftSubgroupPoint, map_one]
        rfl
      rw [h1]
      exact TauCeti.HopfAlgebra.isSemisimplePoint_one
    · simpa [A_pt] using hasZeroFirstJetAtInfty_slTwoExA C
    · have hle : Submodule.span ℚ ((poleSet (slTwoExA C) : Finset C) : Set C) ≤ ⊥ := by
        rw [Submodule.span_le]
        intro s hs
        have hs0 := poleSet_slTwoExA_subset C (Finset.mem_coe.mp hs)
        rw [Finset.mem_singleton] at hs0
        subst hs0
        exact Submodule.zero_mem _
      intro h1
      exact one_ne_zero ((Submodule.mem_bot ℚ).mp (hle (by simpa [A_pt] using h1)))
  have hTA : coeffGroupHopfIdeal
      (TauCeti.GeneralLinear.pointsMulEquiv 2 A_pt.1) = slTwoHopfIdeal C := by
    simpa [A_pt] using coeffGroupHopfIdeal_slTwoExA C
  simpa [A_pt] using criterion (slTwoHopfIdeal C) A_pt hrig hTA

/-- **§4.2** (`\label{sub_original_8_2}`): For $t \in C$ with $t^3 = 2$, the system
$\sigma(Y) = \mathrm{glOneExA}(t)\, Y$ admits a difference Picard--Vessiot ring over
$(C(x), \sigma)$ with fundamental matrix $Z \in \mathrm{GL}_1(R)$ and difference Galois group
$\mathrm{GL}_1(C)$. -/
theorem glOneEx_isPV_and_gal_eq {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    {t : C} (ht : t ^ 3 = 2) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra (RatFunc C) R) (_ : Algebra C R)
      (_ : IsScalarTower C (RatFunc C) R) (σ_R : R →+* R)
      (Z : Matrix.GeneralLinearGroup (Fin 1) R),
      σ_R.IsDifferencePicardVessiotRingFor (shiftHom C)
          (glOneExA C t : Matrix (Fin 1) (Fin 1) (RatFunc C)) Z ∧
        (TauCeti.GeneralLinear.pointsMulEquiv 1).symm Z ∈
          TauCeti.CommHopfAlgCat.quotientPointsSubgroup
            (TauCeti.GeneralLinear.coordinateHopfAlgebra C 1)
            (⊥ : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C 1))
            (CommAlgCat.of C R) ∧
        Set.range (fun τ : RingHom.DifferenceGal (shiftHom C) σ_R ↦
            RingHom.differenceGalMatrix Z τ.toAlgEquiv) =
          Set.range (fun g : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
              (TauCeti.GeneralLinear.coordinateHopfAlgebra C 1)
              (⊥ : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C 1))
              (CommAlgCat.of C C) ↦
            Matrix.GeneralLinearGroup.map (algebraMap C R)
              (TauCeti.GeneralLinear.pointsMulEquiv 1 g.1)) := by
  let I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C 1) := ⊥
  let A_pt : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C 1) I (CommAlgCat.of C (RatFunc C)) :=
    ⟨(TauCeti.GeneralLinear.pointsMulEquiv 1).symm (glOneExA C t), by
      rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]; simp [I]⟩
  have hrig : IsRigidityHypothesis I A_pt := isRigidityHypothesis_glOneExA ht
  have hTA : coeffGroupHopfIdeal (TauCeti.GeneralLinear.pointsMulEquiv 1 A_pt.1) = I := by
    simpa [A_pt, I] using coeffGroupHopfIdeal_glOneExA ht
  simpa [A_pt, I] using criterion I A_pt hrig hTA

/-- **§4.3** (`\label{sub_original_8_3}`): For $t \in C$ with $t^3 = 2$, the system
$\sigma(Y) = \mathrm{normalizerExA}(t)\, Y$ admits a difference Picard--Vessiot ring over
$(C(x), \sigma)$ with fundamental matrix $Z \in N_{\mathrm{SL}_2}(T)(R)$ and difference Galois
group $N_{\mathrm{SL}_2}(T)(C)$. -/
theorem normalizerEx_isPV_and_gal_eq {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    {t : C} (ht : t ^ 3 = 2) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra (RatFunc C) R) (_ : Algebra C R)
      (_ : IsScalarTower C (RatFunc C) R) (σ_R : R →+* R)
      (Z : Matrix.GeneralLinearGroup (Fin 2) R),
      σ_R.IsDifferencePicardVessiotRingFor (shiftHom C)
          (normalizerExA C t : Matrix (Fin 2) (Fin 2) (RatFunc C)) Z ∧
        (TauCeti.GeneralLinear.pointsMulEquiv 2).symm Z ∈
          TauCeti.CommHopfAlgCat.quotientPointsSubgroup
            (TauCeti.GeneralLinear.coordinateHopfAlgebra C 2) (normalizerSL2TorusHopfIdeal C)
            (CommAlgCat.of C R) ∧
        Set.range (fun τ : RingHom.DifferenceGal (shiftHom C) σ_R ↦
            RingHom.differenceGalMatrix Z τ.toAlgEquiv) =
          Set.range (fun g : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
              (TauCeti.GeneralLinear.coordinateHopfAlgebra C 2) (normalizerSL2TorusHopfIdeal C)
              (CommAlgCat.of C C) ↦
            Matrix.GeneralLinearGroup.map (algebraMap C R)
              (TauCeti.GeneralLinear.pointsMulEquiv 2 g.1)) := by
  let A_pt : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C 2) (normalizerSL2TorusHopfIdeal C)
      (CommAlgCat.of C (RatFunc C)) :=
    ⟨(TauCeti.GeneralLinear.pointsMulEquiv 2).symm (normalizerExA C t), normalizerExA_mem t⟩
  have hrig := isRigidityHypothesis_normalizerExA ht
  have hTA : coeffGroupHopfIdeal (TauCeti.GeneralLinear.pointsMulEquiv 2 A_pt.1) =
      normalizerSL2TorusHopfIdeal C := by
    simpa [A_pt] using coeffGroupHopfIdeal_normalizerExA ht
  simpa [A_pt] using criterion (normalizerSL2TorusHopfIdeal C) A_pt hrig hTA

end

end Papers.arxiv_2611_11397
