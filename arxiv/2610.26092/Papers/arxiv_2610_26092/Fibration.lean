module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Gripaios, "Millicharged particles and
   the degree-3 Prouhet-Tarry-Escott problem", arXiv:2610.26092 (v2),
   https://arxiv.org/abs/2610.26092. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.PartialMap
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2610_26092.OrbitVariety

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 2: Quadric Fibration, Permutation Section, Fiber Geometry, and Secant Lines

Formalizes Section 2 (lines 288–323) of Ben Gripaios, *Millicharged particles and the degree-3
Prouhet-Tarry-Escott problem* (`arXiv:2610.26092v2`), under standard Lean axioms:
`baseSchemeOver`, `baseSchemeIsoProjectiveSpace`, `projDomainOpen`, `projPartialHom`,
`projDomainOpen_ne_top`, `sectionU`, `isPTEUV_sectionU`, `sectionU_eq_zero_iff`, `sectionMor`,
`sectionLift`, `sectionLift_comp_projPartialHom`, `fiberSubspace`, `fiberSubspaceBilinForm`,
`mem_orthogonal_fiberSubspace_iff`, `nondegenerate_fiberSubspaceBilinForm`,
`exists_isSingularFiberPoint_iff`, `secantLambda`, `secantPoint`, and `isPTEUV_secantPoint`.

## Source correspondence
* `millicharge.tex` (`arXiv:2610.26092v2`), lines 288–323.
-/

public section
universe u
namespace Papers.arxiv_2610_26092
open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
local notation3 (prettyPrint := false) "HomIdeal" K:arg n:arg =>
  HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K)
local notation3 (prettyPrint := false) "botHomIdeal" K:arg n:arg => (⊥ : HomIdeal K n)
local notation3 (prettyPrint := false) "orbitIdeal" K:arg hm2:arg =>
  affineOrbitIdeal K (Nat.one_le_of_lt hm2)
local notation3 (prettyPrint := false) "orbitEq" K:arg hm2:arg =>
  affineOrbitSchemeOver_def K (Nat.one_le_of_lt hm2)

/-! ### 1. Base projective space $\mathbb{P}^{m-2}_K = V(\sum_i v_i) \subset \mathbb{P}^{m-1}_K$ -/

private noncomputable def aevalQuotGradedHom {K : Type u} [CommRing K] {M N : ℕ}
    (I : HomIdeal K M) (J : HomIdeal K N) (vars : Fin (M + 1) → MvPolynomial (Fin (N + 1)) K)
    (hvars : ∀ i, (vars i).IsHomogeneous 1)
    (hle : I.toIdeal ≤ J.toIdeal.comap (aeval vars).toRingHom) :
    I.quotientGrading →+*ᵍ J.quotientGrading where
  toRingHom := Ideal.quotientMap J.toIdeal (aeval vars).toRingHom hle
  map_mem {d x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    have hp' : aeval vars p ∈ homogeneousSubmodule _ K d := by
      rw [mem_homogeneousSubmodule]
      simpa only [one_mul] using ((mem_homogeneousSubmodule d p).mp hp).aeval vars hvars
    simpa only [Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using
      TauCeti.GradedAlgebra.mk_mem_quotientPiece _ J.toIdeal hp'

private theorem map_aevalQuotGradedHom_toSpecCoeff {K : Type u} [CommRing K] {M N : ℕ}
    (I : HomIdeal K M) (J : HomIdeal K N) (vars : Fin (M + 1) → MvPolynomial (Fin (N + 1)) K)
    (hvars : ∀ i, (vars i).IsHomogeneous 1)
    (hle : I.toIdeal ≤ J.toIdeal.comap (aeval vars).toRingHom)
    (hirr : HomogeneousIdeal.irrelevant J.quotientGrading ≤
      (HomogeneousIdeal.irrelevant I.quotientGrading).map (aevalQuotGradedHom I J vars hvars hle)) :
    Proj.map (aevalQuotGradedHom I J vars hvars hle) hirr ≫ Proj.toSpecCoeff I.quotientGrading =
      Proj.toSpecCoeff J.quotientGrading :=
  Proj.map_toSpecCoeff _ (aevalQuotGradedHom I J vars hvars hle) hirr fun r ↦ Subtype.ext <| by
    change Ideal.Quotient.mk J.toIdeal (aeval vars (C r)) = Ideal.Quotient.mk _ (C r)
    rw [aeval_C]; rfl

private theorem hom_spec_rat_eq {Y : Scheme.{0}} (f₁ f₂ : Y ⟶ Spec (.of ℚ)) : f₁ = f₂ :=
  (ΓSpec.adjunction.homEquiv _ _).symm.injective
    (Quiver.Hom.unop_inj (CommRingCat.hom_ext (RingHom.ext_rat _ _)))

section BaseAndProjOverRing
variable (K : Type u) [CommRing K] {m : ℕ} (hm2 : 2 ≤ m)

/-- Single-element linear family cutting out $\sum_{i=1}^m v_i = 0$ on $\mathbb{P}^{m-1}_K$. -/
noncomputable def baseSumForm (_hm2 : 2 ≤ m) : Fin 1 → MvPolynomial (Fin (m - 1 + 1)) K :=
  fun _ ↦ ∑ i : Fin (m - 1 + 1), X i
@[simp] theorem baseSumForm_apply (k : Fin 1) :
    baseSumForm K hm2 k = ∑ i : Fin (m - 1 + 1), X i := by rfl
theorem isHomogeneous_baseSumForm (k : Fin 1) : (baseSumForm K hm2 k).IsHomogeneous 1 := by
  rw [baseSumForm_apply]; exact IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_X K i

/-- Homogeneous ideal $(\sum_{i=0}^{m-1} X_i) \subset K[X_0, \dots, X_{m-1}]$ for $m \ge 2$. -/
@[expose] noncomputable def baseIdeal :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m - 1 + 1)) K) :=
  homogeneousSpanIdeal (isHomogeneous_baseSumForm K hm2)
@[simp, grind =] theorem toIdeal_baseIdeal :
    (baseIdeal K hm2).toIdeal = Ideal.span (Set.range (baseSumForm K hm2)) := by rfl

/-- Base projective hyperplane $V(\sum_i v_i) \subset \mathbb{P}^{m-1}_K$ over `Spec (.of K)`. -/
@[expose] noncomputable def baseSchemeOver : Scheme.{u} :=
  projectiveClosedSubscheme (isHomogeneous_baseSumForm K hm2)
theorem baseSchemeOver_def : baseSchemeOver K hm2 = Proj (baseIdeal K hm2).quotientGrading := by rfl
noncomputable instance instOverBaseSchemeOver : (baseSchemeOver K hm2).Over (Spec (.of K)) :=
  inferInstanceAs ((Proj (baseIdeal K hm2).quotientGrading).Over (Spec (.of K)))
theorem over_baseSchemeOver :
    (baseSchemeOver K hm2 ↘ Spec (.of K)) = Proj.toSpecCoeff (baseIdeal K hm2).quotientGrading := by
  rfl
instance instIsProperBaseSchemeOver : IsProper (baseSchemeOver K hm2 ↘ Spec (.of K)) :=
  inferInstanceAs (IsProper (Proj (baseIdeal K hm2).quotientGrading ↘ Spec (.of K)))

private noncomputable def baseIncVars (j : Fin (m - 2 + 1)) : MvPolynomial (Fin (m - 1 + 1)) K :=
  X ⟨j.1, by omega⟩
private theorem isHomogeneous_baseIncVars (j : Fin (m - 2 + 1)) :
    (baseIncVars K hm2 j).IsHomogeneous 1 := by rw [baseIncVars]; exact isHomogeneous_X K _
private noncomputable def baseElimLastVar (m : ℕ) (i : Fin (m - 1 + 1)) :
    MvPolynomial (Fin (m - 2 + 1)) K :=
  if hi : i.1 < m - 2 + 1 then X ⟨i.1, hi⟩ else -∑ j : Fin (m - 2 + 1), X j
private theorem isHomogeneous_baseElimLastVar (m : ℕ) (i : Fin (m - 1 + 1)) :
    (baseElimLastVar K m i).IsHomogeneous 1 := by
  dsimp only [baseElimLastVar]; split_ifs
  · exact isHomogeneous_X K _
  · exact (IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_X K j).neg
private theorem aeval_baseElimLastVar_sum_X (hm2 : 2 ≤ m) :
    aeval (baseElimLastVar K m) (∑ i : Fin (m - 1 + 1), (X i : MvPolynomial _ K)) = 0 := by
  have hcast : ∑ k : Fin (m - 1),
      aeval (baseElimLastVar K m) (X k.castSucc : MvPolynomial (Fin (m - 1 + 1)) K) =
      ∑ j : Fin (m - 2 + 1), (X j : MvPolynomial (Fin (m - 2 + 1)) K) := by
    rw [← (finCongr (by omega) : Fin (m - 1) ≃ Fin (m - 2 + 1)).sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (k.castSucc).1 < m - 2 + 1 := (by simp [Fin.val_castSucc]; omega)
    simp only [aeval_X, baseElimLastVar, hk, ↓reduceDIte]; rfl
  have hnot : ¬ (Fin.last (m - 1)).1 < m - 2 + 1 := (by simp; omega)
  rw [map_sum, Fin.sum_univ_castSucc, hcast, aeval_X]
  simp only [baseElimLastVar, hnot, ↓reduceDIte, add_neg_cancel]
private noncomputable def projSpaceToBaseGradedHom :
    (botHomIdeal K (m - 2)).quotientGrading →+*ᵍ (baseIdeal K hm2).quotientGrading :=
  aevalQuotGradedHom (botHomIdeal K (m - 2)) (baseIdeal K hm2) (baseIncVars K hm2)
    (isHomogeneous_baseIncVars K hm2)
    (fun p hp ↦ by rw [Ideal.mem_bot.mp (show p ∈ (⊥ : Ideal _) from hp)]; exact zero_mem _)
private noncomputable def baseToProjSpaceGradedHom :
    (baseIdeal K hm2).quotientGrading →+*ᵍ (botHomIdeal K (m - 2)).quotientGrading :=
  aevalQuotGradedHom (baseIdeal K hm2) (botHomIdeal K (m - 2)) (baseElimLastVar K m)
    (isHomogeneous_baseElimLastVar K m) <| by
      rw [toIdeal_baseIdeal, Ideal.span_le]; rintro _ ⟨k, rfl⟩
      change aeval (baseElimLastVar K m) (baseSumForm K hm2 k) ∈ (⊥ : Ideal _)
      rw [Ideal.mem_bot, baseSumForm_apply]; exact aeval_baseElimLastVar_sum_X K hm2
private theorem baseGradedHom_rightInverse :
    Function.RightInverse (baseToProjSpaceGradedHom K hm2) (projSpaceToBaseGradedHom K hm2) := by
  intro x; obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  let φ₁ := (Ideal.Quotient.mkₐ K (baseIdeal K hm2).toIdeal).comp
    ((aeval (baseIncVars K hm2)).comp (aeval (baseElimLastVar K m)))
  suffices hφ : φ₁ = Ideal.Quotient.mkₐ K (baseIdeal K hm2).toIdeal from DFunLike.congr_fun hφ q
  refine algHom_ext fun i ↦ ?_; simp only [φ₁, AlgHom.comp_apply, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
  by_cases hi : i.1 < m - 2 + 1
  · simp [baseElimLastVar, hi, baseIncVars]
  · simp only [baseElimLastVar, hi, ↓reduceDIte]
    rw [Ideal.Quotient.eq, map_neg, map_sum]; simp only [aeval_X]
    obtain rfl : i = Fin.last (m - 1) := Fin.ext (by simp; omega)
    have hsum : (∑ j, baseIncVars K hm2 j) + X (Fin.last (m - 1)) = baseSumForm K hm2 0 := by
      rw [baseSumForm_apply, Fin.sum_univ_castSucc (n := m - 1),
        ← (finCongr (by omega) : Fin (m - 2 + 1) ≃ Fin (m - 1)).sum_comp]; rfl
    rw [show (-∑ j, baseIncVars K hm2 j) - X (Fin.last (m - 1)) = -baseSumForm K hm2 0 by
      rw [← hsum]; ring]
    exact neg_mem (by rw [toIdeal_baseIdeal]; exact Ideal.subset_span ⟨0, rfl⟩)
private theorem baseGradedHom_leftInverse :
    Function.LeftInverse (baseToProjSpaceGradedHom K hm2) (projSpaceToBaseGradedHom K hm2) := by
  intro y; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hcomp : (aeval (baseElimLastVar K m)).comp (aeval (baseIncVars K hm2)) = AlgHom.id K _ :=
    algHom_ext fun j ↦ by simp [baseIncVars, baseElimLastVar, j.2]
  exact congrArg (Ideal.Quotient.mk _) (DFunLike.congr_fun hcomp p)

/-- Explicit isomorphism `baseSchemeOver K hm2 ≅ AlgebraicGeometry.projectiveSpace K (m - 2)`. -/
noncomputable def baseSchemeIsoProjectiveSpace :
    baseSchemeOver K hm2 ≅ AlgebraicGeometry.projectiveSpace K (m - 2) :=
  Proj.mapIso (projSpaceToBaseGradedHom K hm2) (baseToProjSpaceGradedHom K hm2)
    (baseGradedHom_rightInverse K hm2) (baseGradedHom_leftInverse K hm2)
instance instIsOverBaseSchemeIsoProjectiveSpaceHom :
    Scheme.Hom.IsOver (baseSchemeIsoProjectiveSpace K hm2).hom (Spec (.of K)) where
  comp_over := by
    change (Proj.mapIso (projSpaceToBaseGradedHom K hm2) (baseToProjSpaceGradedHom K hm2)
      (baseGradedHom_rightInverse K hm2) (baseGradedHom_leftInverse K hm2)).hom ≫
      Proj.toSpecCoeff (botHomIdeal K (m - 2)).quotientGrading =
      Proj.toSpecCoeff (baseIdeal K hm2).quotientGrading
    rw [Proj.mapIso_hom]
    exact map_aevalQuotGradedHom_toSpecCoeff (botHomIdeal K (m - 2)) (baseIdeal K hm2) _ _ _ _
instance instIsOverBaseSchemeIsoProjectiveSpaceInv :
    Scheme.Hom.IsOver (baseSchemeIsoProjectiveSpace K hm2).inv (Spec (.of K)) where
  comp_over := by
    rw [Iso.inv_comp_eq]; exact (comp_over (baseSchemeIsoProjectiveSpace K hm2).hom _).symm

/-! ### 2. Rational projection $p : X_m \dashrightarrow \mathbb{P}^{m-2}_K$ -/

private noncomputable def projVars (i : Fin (m - 1 + 1)) : MvPolynomial (Fin (2 * m - 1 + 1)) K :=
  X (projCoordEquiv (Nat.one_le_of_lt hm2) (vCoord ⟨i.1, by omega⟩))
private theorem isHomogeneous_projVars (i : Fin (m - 1 + 1)) :
    (projVars K hm2 i).IsHomogeneous 1 := by rw [projVars]; exact isHomogeneous_X K _
private theorem baseIdeal_le_comap_projVars :
    (baseIdeal K hm2).toIdeal ≤
      (orbitIdeal K hm2).toIdeal.comap (aeval (projVars K hm2)).toRingHom := by
  rw [toIdeal_baseIdeal, Ideal.span_le]; rintro _ ⟨k, rfl⟩
  have heq : aeval (projVars K hm2) (baseSumForm K hm2 k) =
      pteForm K (Nat.one_le_of_lt hm2) 1 := by
    rw [baseSumForm_apply, pteForm_apply, pteFormPoly_one, map_sum, map_sum,
      ← (finCongr (by omega) : Fin m ≃ Fin (m - 1 + 1)).sum_comp]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [projVars]
  change aeval (projVars K hm2) (baseSumForm K hm2 k) ∈ (orbitIdeal K hm2).toIdeal
  rw [heq, toIdeal_affineOrbitIdeal]; exact Ideal.subset_span ⟨1, rfl⟩

/-- Graded ring homomorphism inducing $p : X_m \dashrightarrow \mathbb{P}^{m-2}_K$. -/
noncomputable def projGradedHom : (baseIdeal K hm2).quotientGrading →+*ᵍ
    (affineOrbitIdeal K (Nat.one_le_of_lt hm2)).quotientGrading :=
  aevalQuotGradedHom (baseIdeal K hm2) (orbitIdeal K hm2) (projVars K hm2)
    (isHomogeneous_projVars K hm2) (baseIdeal_le_comap_projVars K hm2)
theorem projGradedHom_mk_X (i : Fin (m - 1 + 1)) :
    projGradedHom K hm2 (Ideal.Quotient.mk (baseIdeal K hm2).toIdeal (X i)) =
      Ideal.Quotient.mk (affineOrbitIdeal K (Nat.one_le_of_lt hm2)).toIdeal
        (X (projCoordEquiv (Nat.one_le_of_lt hm2) (vCoord ⟨i.1, by omega⟩))) := by
  change Ideal.Quotient.mk _ (aeval (projVars K hm2) (X i)) = _
  rw [aeval_X, projVars]

/-- Zariski open domain of definition of $p : X_m \dashrightarrow \mathbb{P}^{m-2}_K$. -/
@[expose] noncomputable def projDomainOpen :
    (affineOrbitSchemeOver K (Nat.one_le_of_lt hm2)).Opens :=
  (eqToHom (affineOrbitSchemeOver_def K (Nat.one_le_of_lt hm2))) ⁻¹ᵁ
    Proj.domainOpen (projGradedHom K hm2)
theorem projDomainOpen_def : projDomainOpen K hm2 =
    (eqToHom (affineOrbitSchemeOver_def K (Nat.one_le_of_lt hm2))) ⁻¹ᵁ
      Proj.domainOpen (projGradedHom K hm2) := by rfl

/-- Partial morphism `(projDomainOpen K hm2).toScheme ⟶ baseSchemeOver K hm2` representing $p$. -/
noncomputable def projPartialHom : (projDomainOpen K hm2).toScheme ⟶ baseSchemeOver K hm2 :=
  (eqToHom (affineOrbitSchemeOver_def K (Nat.one_le_of_lt hm2)) ∣_
    Proj.domainOpen (projGradedHom K hm2)) ≫ Proj.partialMap (projGradedHom K hm2)
theorem projPartialHom_def : projPartialHom K hm2 =
    (eqToHom (affineOrbitSchemeOver_def K (Nat.one_le_of_lt hm2)) ∣_
      Proj.domainOpen (projGradedHom K hm2)) ≫ Proj.partialMap (projGradedHom K hm2) := by rfl
theorem projPartialHom_toSpecCoeff :
    projPartialHom K hm2 ≫ (baseSchemeOver K hm2 ↘ Spec (.of K)) =
      (projDomainOpen K hm2).ι ≫ eqToHom (affineOrbitSchemeOver_def K (Nat.one_le_of_lt hm2)) ≫
        Proj.toSpecCoeff (affineOrbitIdeal K (Nat.one_le_of_lt hm2)).quotientGrading := by
  let hEq := orbitEq K hm2
  let f := projGradedHom K hm2
  change ((eqToHom hEq ∣_ Proj.domainOpen f) ≫ Proj.partialMap f) ≫
      Proj.toSpecCoeff (baseIdeal K hm2).quotientGrading =
    (eqToHom hEq ⁻¹ᵁ Proj.domainOpen f).ι ≫ eqToHom hEq ≫ Proj.toSpecCoeff _
  rw [Category.assoc, Proj.toSpecCoeff_def, Proj.partialMap_toSpecZero_assoc,
    ← Category.assoc _ (Proj.domainOpen _).ι, morphismRestrict_ι, Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, Proj.toSpecCoeff_def]
  have hhom : CommRingCat.ofHom (f.gradedZeroRingHom.comp (algebraMap K _)) =
      CommRingCat.ofHom (algebraMap K ((orbitIdeal K hm2).quotientGrading 0)) :=
    CommRingCat.hom_ext <| RingHom.ext fun r ↦ Subtype.ext <| by
      change Ideal.Quotient.mk _ (aeval (projVars K hm2) (C r)) = Ideal.Quotient.mk _ (C r)
      rw [aeval_C]; rfl
  rw [hhom]
end BaseAndProjOverRing

/-- Rational base projective space $V(\sum_i v_i) \subset \mathbb{P}^{m-1}_{\mathbb{Q}}$. -/
noncomputable abbrev baseScheme {m : ℕ} (hm2 : 2 ≤ m) : Scheme.{0} := baseSchemeOver ℚ hm2

instance instIsOverProjPartialHomRat {m : ℕ} (hm2 : 2 ≤ m) :
    Scheme.Hom.IsOver (projPartialHom ℚ hm2) (Spec (.of ℚ)) where comp_over := hom_spec_rat_eq _ _

private noncomputable def diagRayGradedHom (K : Type u) [CommRing K] {m : ℕ} (hm2 : 2 ≤ m) :
    (orbitIdeal K hm2).quotientGrading →+*ᵍ homogeneousSubmodule (Fin 1) K := by
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  let u₀ : Fin m → K := Pi.single i₀ 1 - Pi.single i₁ 1
  let w := joinUV u₀ 0 ∘ (projCoordEquiv (Nat.one_le_of_lt hm2)).symm
  let φ : MvPolynomial (Fin (2 * m - 1 + 1)) K →ₐ[K] MvPolynomial (Fin 1) K :=
    aeval fun k ↦ C (w k) * X 0
  have hker : ∀ p ∈ (orbitIdeal K hm2).toIdeal, φ.toRingHom p = 0 := by
    intro p hp; apply RingHom.mem_ker.mp; revert p
    change (orbitIdeal K hm2).toIdeal ≤ RingHom.ker φ.toRingHom
    rw [toIdeal_affineOrbitIdeal, Ideal.span_le]; rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, pteForm_apply]
    have hu : ∀ i, φ (X (projCoordEquiv (Nat.one_le_of_lt hm2) (uCoord i))) = C (u₀ i) * X 0 :=
      fun i ↦ by simp [φ, w]
    have hv : ∀ i, φ (X (projCoordEquiv (Nat.one_le_of_lt hm2) (vCoord i))) = 0 :=
      fun i ↦ by simp [φ, w]
    fin_cases j <;> dsimp
    · rw [pteFormPoly_zero, map_sum, map_sum]
      simp only [rename_X, hu, ← Finset.sum_mul, ← map_sum]
      rw [show ∑ i, u₀ i = 0 by simp [u₀, Finset.sum_sub_distrib], map_zero, zero_mul]
    · simp [pteFormPoly_one, hv]
    · simp [pteFormPoly_two, hv]
    · simp [pteFormPoly_three, hv]
  exact { toRingHom := Ideal.Quotient.lift _ φ.toRingHom hker
          map_mem := fun {d x} hx ↦ by
            obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
            rw [Ideal.Quotient.lift_mk, mem_homogeneousSubmodule]; dsimp only [φ]
            simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, one_mul] using
              ((mem_homogeneousSubmodule d p).mp hp).aeval _ fun k ↦ isHomogeneous_C_mul_X (w k) 0 }

/-- Over any integral domain $K$ and $m \ge 2$, `projDomainOpen K hm2 ≠ ⊤`. -/
theorem projDomainOpen_ne_top {K : Type u} [CommRing K] [IsDomain K] {m : ℕ} (hm2 : 2 ≤ m) :
    projDomainOpen K hm2 ≠ ⊤ := by
  let ψ := diagRayGradedHom K hm2
  let botI : HomogeneousIdeal (homogeneousSubmodule (Fin 1) K) := ⊥
  have _ : botI.toIdeal.IsPrime := Ideal.isPrime_bot
  let q : Proj (orbitIdeal K hm2).quotientGrading :=
    { asHomogeneousIdeal := botI.comap ψ, isPrime := Ideal.IsPrime.comap ψ.toRingHom
      not_irrelevant_le := fun hle ↦ by
        let k₀ := projCoordEquiv (Nat.one_le_of_lt hm2) (uCoord ⟨0, Nat.zero_lt_of_lt hm2⟩)
        have h0 : ψ (Ideal.Quotient.mk _ (X k₀)) = 0 := hle (HomogeneousIdeal.mem_irrelevant_of_mem
          _ one_pos ((orbitIdeal K hm2).mk_X_mem_quotientGrading k₀))
        have h1 : ψ (Ideal.Quotient.mk _ (X k₀)) = (X 0 : MvPolynomial (Fin 1) K) := by
          change aeval _ (X k₀) = X 0
          simp [k₀]
        exact MvPolynomial.X_ne_zero (0 : Fin 1) (h1 ▸ h0) }
  intro htop
  let e := eqToIso (orbitEq K hm2)
  have hmem : e.inv q ∈ projDomainOpen K hm2 := by rw [htop]; trivial
  rw [projDomainOpen_def, Scheme.Hom.mem_preimage] at hmem
  change e.hom (e.inv q) ∈ Proj.domainOpen (projGradedHom K hm2) at hmem
  rw [show e.hom (e.inv q) = q by rw [← Scheme.Hom.comp_apply, e.inv_hom_id]; rfl,
    Proj.mem_domainOpen_iff] at hmem
  refine hmem ((baseIdeal K hm2).irrelevant_le_span_range_mk_X.trans ?_)
  rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
  change ψ (projGradedHom K hm2 (Ideal.Quotient.mk (baseIdeal K hm2).toIdeal (X i))) = 0
  rw [projGradedHom_mk_X]
  change aeval _ (X (projCoordEquiv _ (vCoord ⟨i.1, by omega⟩))) = 0; simp

theorem projDomainOpen_rat_ne_top {m : ℕ} (hm2 : 2 ≤ m) : projDomainOpen ℚ hm2 ≠ ⊤ :=
  projDomainOpen_ne_top hm2

/-! ### 3. Permutation-cycle section $s : \mathbb{P}^{m-2}_K \to X_m$ (`\label{eq:sec}`) -/

private theorem sum_neg_one_pow_odd {R : Type*} [CommRing R] :
    ∀ k : ℕ, ∑ i ∈ Finset.range (2 * k + 1), (-1 : R) ^ i = 1
  | 0 => by simp
  | k + 1 => by
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, sum_neg_one_pow_odd k, pow_add, pow_add,
      show (-1 : R) ^ (2 * k) = 1 by rw [pow_mul]; norm_num]; ring
private def sectionCyclePerm {m : ℕ} (hm : 1 ≤ m) : Equiv.Perm (Fin m) where
  toFun i := if i.1 = 0 then ⟨m - 1, by omega⟩ else ⟨i.1 - 1, by have := i.2; omega⟩
  invFun i := if h : i.1 + 1 = m then ⟨0, hm⟩ else ⟨i.1 + 1, by have := i.2; omega⟩
  left_inv i := by
    ext; dsimp; by_cases h0 : i.1 = 0
    · simp only [h0, ↓reduceIte, show m - 1 + 1 = m by omega, ↓reduceDIte]
    · simp only [h0, ↓reduceIte, show ¬ (i.1 - 1 + 1 = m) by have := i.2; omega, ↓reduceDIte]; omega
  right_inv i := by
    ext; dsimp; by_cases hlast : i.1 + 1 = m
    · simp only [hlast, ↓reduceDIte, ↓reduceIte]; omega
    · simp only [hlast, ↓reduceDIte, show ¬ (i.1 + 1 = 0) by omega, ↓reduceIte]; omega

section SectionField
variable {K : Type*} [Field K] {m : ℕ}

/-- Unshifted cumulative linear expression in `\label{eq:sec}`. -/
def sectionRaw (v : Fin m → K) (i : Fin m) : K :=
  if i.1 = 0 then 0 else v ⟨0, Nat.zero_lt_of_lt i.2⟩ +
    (2 : K) * (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ 1 ≤ j.1 ∧ j.1 < i.1), v j) + v i
/-- Zero-sum normalization constant $c = -(\sum_i \mathrm{sectionRaw}\,v\,i)/m$. -/
def sectionConst (v : Fin m → K) : K := -(∑ i : Fin m, sectionRaw v i) / (m : K)
/-- **Permutation-cycle section $u$-coordinates (`\label{eq:sec}`)**. -/
def sectionU (v : Fin m → K) (i : Fin m) : K := sectionConst v + sectionRaw v i
theorem sectionU_def (v : Fin m → K) :
    sectionU v = fun i : Fin m ↦ sectionConst v + sectionRaw v i := by ext i; rfl
@[simp] theorem sectionRaw_zero (hm : 1 ≤ m) (v : Fin m → K) : sectionRaw v ⟨0, hm⟩ = 0 := by
  simp [sectionRaw]
theorem sectionU_zero (hm : 1 ≤ m) (v : Fin m → K) : sectionU v ⟨0, hm⟩ = sectionConst v := by
  simp [sectionU]
theorem sectionRaw_succ_sub {k : ℕ} (hk : k + 1 < m) (v : Fin m → K) :
    sectionRaw v ⟨k + 1, hk⟩ - sectionRaw v ⟨k, by omega⟩ = v ⟨k, by omega⟩ + v ⟨k + 1, hk⟩ := by
  rcases eq_or_ne k 0 with rfl | hk0
  · have hemp : Finset.univ.filter (fun j : Fin m ↦ 1 ≤ j.1 ∧ j.1 < 0 + 1) = ∅ := by
      ext j; simp; omega
    simp only [sectionRaw, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hemp,
      Finset.sum_empty, mul_zero, add_zero]; ring
  · have hfilt : Finset.univ.filter (fun j : Fin m ↦ 1 ≤ j.1 ∧ j.1 < k + 1) =
        insert ⟨k, by omega⟩ (Finset.univ.filter (fun j : Fin m ↦ 1 ≤ j.1 ∧ j.1 < k)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnot : (⟨k, by omega⟩ : Fin m) ∉
        Finset.univ.filter (fun j : Fin m ↦ 1 ≤ j.1 ∧ j.1 < k) := by simp
    simp only [sectionRaw, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hk0, hfilt,
      Finset.sum_insert hnot]; ring
theorem sectionU_succ_sub {k : ℕ} (hk : k + 1 < m) (v : Fin m → K) :
    sectionU v ⟨k + 1, hk⟩ - sectionU v ⟨k, by omega⟩ = v ⟨k, by omega⟩ + v ⟨k + 1, hk⟩ := by
  simp only [sectionU]; linear_combination sectionRaw_succ_sub hk v
theorem sum_sectionU_eq_zero [CharZero K] (hm : 1 ≤ m) (v : Fin m → K) :
    ∑ i : Fin m, sectionU v i = 0 := by
  have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [sectionU, sectionConst, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; field_simp [hm0]; ring
theorem sectionU_last_eq (hm2 : 2 ≤ m) {v : Fin m → K} (hv : ∑ i : Fin m, v i = 0) :
    sectionU v ⟨m - 1, by omega⟩ = sectionConst v - v ⟨0, by omega⟩ - v ⟨m - 1, by omega⟩ := by
  let i₀ : Fin m := ⟨0, by omega⟩
  let iL : Fin m := ⟨m - 1, by omega⟩
  let S : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ 1 ≤ j.1 ∧ j.1 < m - 1)
  have huniv : (Finset.univ : Finset (Fin m)) = insert i₀ (insert iL S) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
      Fin.ext_iff, i₀, iL, S]; omega
  have hsum : v i₀ + (v iL + ∑ j ∈ S, v j) = 0 := by
    rw [← Finset.sum_insert (by simp [iL, S]), ← Finset.sum_insert (by simp [i₀, iL, S]; omega),
      ← huniv]; exact hv
  simp only [sectionU, sectionRaw, show ¬ (m - 1 = 0) by omega, ↓reduceIte]
  change sectionConst v + (v i₀ + 2 * ∑ j ∈ S, v j + v iL) = sectionConst v - v i₀ - v iL
  linear_combination 2 * hsum
theorem fromUVY_sectionU_eq_comp_cycle (hm : 1 ≤ m) {v : Fin m → K} (hv : ∑ i : Fin m, v i = 0) :
    ∃ σ : Equiv.Perm (Fin m), fromUVY (sectionU v) v = fromUVX (sectionU v) v ∘ σ := by
  refine ⟨sectionCyclePerm hm, funext fun i ↦ ?_⟩
  simp only [Function.comp_apply, fromUVY_apply, fromUVX_apply, sectionCyclePerm, Equiv.coe_fn_mk]
  by_cases hi0 : i.1 = 0
  · rw [show i = ⟨0, hm⟩ from Fin.ext hi0]; simp only [↓reduceIte]
    rcases eq_or_lt_of_le hm with rfl | hm2
    · change sectionU v 0 - v 0 = sectionU v 0 + v 0; rw [show v 0 = 0 by simpa using hv]; ring
    · rw [sectionU_zero hm v, sectionU_last_eq hm2 hv]; ring
  · simp only [hi0, ↓reduceIte]
    have hk : (i.1 - 1) + 1 < m := by have := i.2; omega
    have hrec := sectionU_succ_sub hk v
    rw [← (show i = ⟨(i.1 - 1) + 1, hk⟩ from Fin.ext (by dsimp; omega))] at hrec
    linear_combination hrec

/-- **Section property (`millicharge.tex`, lines 306–316)**. -/
theorem isPTEUV_sectionU [CharZero K] {v : Fin m → K} (hv : ∑ i : Fin m, v i = 0) :
    IsPTEUV (sectionU v) v := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [isPTEUV_iff]; simp
  · rw [isPTEUV_iff_isDegreeThreePTE_fromUV]; obtain ⟨σ, hσ⟩ := fromUVY_sectionU_eq_comp_cycle hm hv
    exact ⟨by rw [hσ, isDegreeThreePTE_def]; simpa using IsPTE.perm (IsPTE.refl 3 _) (.refl _) σ,
      by simp only [fromUVX_apply, Finset.sum_add_distrib, sum_sectionU_eq_zero hm v, hv, add_zero]⟩
theorem sectionU_smul (c : K) (v : Fin m → K) :
    sectionU (fun i ↦ c * v i) = fun i ↦ c * sectionU v i := by
  have hraw : ∀ i : Fin m, sectionRaw (fun j ↦ c * v j) i = c * sectionRaw v i := fun i ↦ by
    dsimp [sectionRaw]; split_ifs; · ring
    · rw [← Finset.mul_sum]; ring
  ext i; simp only [sectionU, sectionConst, hraw, ← Finset.mul_sum]; ring
theorem sectionU_eq_zero_iff (hm : 1 ≤ m) {v : Fin m → K} :
    sectionU v = 0 ↔ ∀ i : Fin m, v i = (-1 : K) ^ i.1 * v ⟨0, hm⟩ := by
  refine ⟨fun h0 i ↦ ?_, fun halt ↦ ?_⟩
  · obtain ⟨n, hn⟩ : ∃ n, i.1 = n := ⟨i.1, rfl⟩
    induction n generalizing i with
    | zero => obtain rfl : i = ⟨0, hm⟩ := Fin.ext hn; simp
    | succ k ih =>
      have hk : k + 1 < m := hn ▸ i.2; obtain rfl : i = ⟨k + 1, hk⟩ := Fin.ext hn
      have hsub := sectionU_succ_sub hk v; simp only [h0, Pi.zero_apply, sub_self] at hsub
      rw [show v ⟨k + 1, hk⟩ = -v ⟨k, by omega⟩ by linear_combination -hsub,
        ih (i := ⟨k, by omega⟩) rfl, pow_succ]; ring
  · have hraw : ∀ n (hn : n < m), sectionRaw v ⟨n, hn⟩ = 0 := fun n ↦ by
      induction n with
      | zero => intro _; simp [sectionRaw]
      | succ k ih =>
        intro hk; have hsub := sectionRaw_succ_sub hk v
        rw [ih (by omega), sub_zero, halt ⟨k, by omega⟩, halt ⟨k + 1, hk⟩, pow_succ] at hsub
        linear_combination hsub
    ext i; simp [sectionU, sectionConst, show sectionRaw v = 0 from funext fun j ↦ hraw j.1 j.2]
theorem sectionU_eq_zero_iff_of_odd (hodd : Odd m) {v : Fin m → K} (hv : ∑ i : Fin m, v i = 0) :
    sectionU v = 0 ↔ v = 0 := by
  obtain ⟨k, rfl⟩ := hodd; have hm : 1 ≤ 2 * k + 1 := by omega
  rw [sectionU_eq_zero_iff hm]; refine ⟨fun halt ↦ ?_, by rintro rfl _; simp⟩
  have hsum : ∑ i : Fin (2 * k + 1), v i = v ⟨0, hm⟩ := by
    rw [Finset.sum_congr rfl fun i _ ↦ halt i, ← Finset.sum_mul,
      Fin.sum_univ_eq_sum_range (fun i ↦ (-1 : K) ^ i), sum_neg_one_pow_odd k, one_mul]
  ext i; rw [halt i, hsum.symm.trans hv, mul_zero]; rfl
end SectionField

theorem sectionU_alternating_four_eq_zero :
    let v : Fin 4 → ℚ := ![1, -1, 1, -1]
    v ≠ 0 ∧ (∑ i : Fin 4, v i = 0) ∧ sectionU v = 0 := by
  intro v; refine ⟨fun h0 ↦ by have := congrFun h0 0; norm_num [v] at this,
    by simp [Fin.sum_univ_four, v], ?_⟩
  rw [sectionU_eq_zero_iff (by decide : 1 ≤ 4)]; intro i; fin_cases i <;> norm_num [v]

private noncomputable def sectionRawPoly {K : Type*} [Field K] {m : ℕ} (i : Fin m) :
    MvPolynomial (Fin m) K :=
  if i.1 = 0 then 0 else X ⟨0, Nat.zero_lt_of_lt i.2⟩ +
    C (2 : K) * (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ 1 ≤ j.1 ∧ j.1 < i.1), X j) + X i
private theorem isHomogeneous_sectionRawPoly {K : Type*} [Field K] {m : ℕ} (i : Fin m) :
    (sectionRawPoly (K := K) i).IsHomogeneous 1 := by
  dsimp only [sectionRawPoly]; split_ifs
  · exact isHomogeneous_zero _ _ _
  · exact ((isHomogeneous_X K _).add
      ((IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_X K j).C_mul 2)).add (isHomogeneous_X K i)

/-- Homogeneous degree-1 linear polynomial representing $u_i(v)$ (`\label{eq:sec}`). -/
noncomputable def sectionLinearPoly (K : Type*) [Field K] (m : ℕ) (i : Fin m) :
    MvPolynomial (Fin m) K :=
  C (-(m : K)⁻¹) * (∑ j : Fin m, sectionRawPoly j) + sectionRawPoly i
@[simp] theorem eval_sectionLinearPoly {K : Type*} [Field K] {m : ℕ} (v : Fin m → K) (i : Fin m) :
    MvPolynomial.eval v (sectionLinearPoly K m i) = sectionU v i := by
  have hraw : ∀ j : Fin m, MvPolynomial.eval v (sectionRawPoly j) = sectionRaw v j := fun j ↦ by
    by_cases hj : j.1 = 0 <;> simp [sectionRawPoly, sectionRaw, hj]
  simp only [sectionLinearPoly, sectionU, sectionConst, map_add, map_mul, eval_C, map_sum, hraw]
  ring
theorem isHomogeneous_sectionLinearPoly (K : Type*) [Field K] (m : ℕ) (i : Fin m) :
    (sectionLinearPoly K m i).IsHomogeneous 1 :=
  ((IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_sectionRawPoly j).C_mul _).add
    (isHomogeneous_sectionRawPoly i)

section SectionSchemeOver
variable (K : Type u) [Field K] [CharZero K] {m : ℕ} (hm2 : 2 ≤ m)

private noncomputable def sectionPolyVar :
    Fin (2 * m - 1 + 1) → MvPolynomial (Fin (m - 1 + 1)) K :=
  let e : Fin m ≃ Fin (m - 1 + 1) := finCongr (by omega)
  joinUV (fun i ↦ rename e (sectionLinearPoly K m i)) (fun i ↦ X (e i)) ∘
    (projCoordEquiv (Nat.one_le_of_lt hm2)).symm
omit [CharZero K] in
private theorem isHomogeneous_sectionPolyVar (k : Fin (2 * m - 1 + 1)) :
    (sectionPolyVar K hm2 k).IsHomogeneous 1 := by
  dsimp only [sectionPolyVar, Function.comp_apply]; rw [joinUV_def]; dsimp only; split_ifs with hk
  · exact (isHomogeneous_sectionLinearPoly K m ⟨_, hk⟩).rename_isHomogeneous
  · exact isHomogeneous_X K _
private theorem affineOrbitIdeal_le_comap_sectionPoly :
    (orbitIdeal K hm2).toIdeal ≤
      (baseIdeal K hm2).toIdeal.comap (aeval (sectionPolyVar K hm2)).toRingHom := by
  rw [toIdeal_affineOrbitIdeal, Ideal.span_le]; rintro _ ⟨j, rfl⟩
  set P := aeval (sectionPolyVar K hm2) (pteForm K (Nat.one_le_of_lt hm2) j)
  change P ∈ (baseIdeal K hm2).toIdeal
  rw [← Ideal.Quotient.eq_zero_iff_mem,
    ← baseGradedHom_rightInverse K hm2 (Ideal.Quotient.mk (baseIdeal K hm2).toIdeal P)]
  suffices h0 : aeval (baseElimLastVar K m) P = 0 by
    have hg0 : baseToProjSpaceGradedHom K hm2 (Ideal.Quotient.mk (baseIdeal K hm2).toIdeal P) =
        0 := by change Ideal.Quotient.mk _ (aeval _ P) = 0; rw [h0, map_zero]
    rw [hg0, map_zero]
  apply MvPolynomial.funext; intro w; rw [map_zero]
  let e : Fin m ≃ Fin (m - 1 + 1) := finCongr (by omega)
  let ψ := (aeval w).comp (aeval (baseElimLastVar K m))
  let v : Fin m → K := fun i ↦ ψ (X (e i))
  have hv_sum : ∑ i, v i = 0 := by
    change ∑ i, ψ (X (e i)) = 0
    rw [← map_sum, e.sum_comp fun i ↦ (X i : MvPolynomial (Fin (m - 1 + 1)) K)]
    change aeval w (aeval (baseElimLastVar K m) (∑ i, X i)) = 0
    rw [aeval_baseElimLastVar_sum_X K hm2, map_zero]
  have hpoly_eval : (ψ.comp (aeval (sectionPolyVar K hm2))).comp
      (rename (projCoordEquiv (Nat.one_le_of_lt hm2))) = aeval (joinUV (sectionU v) v) :=
    algHom_ext fun k ↦ by
      simp only [AlgHom.comp_apply, rename_X, aeval_X, sectionPolyVar, Function.comp_apply,
        Equiv.symm_apply_apply]; rw [joinUV_def, joinUV_def]; dsimp only; split_ifs with hk
      · exact (DFunLike.congr_fun (algHom_ext fun r ↦ by simp [v, e] :
          ψ.comp (rename e) = aeval v) _).trans (eval_sectionLinearPoly v ⟨k.1, hk⟩)
      · rfl
  change ψ P = 0; dsimp only [P]; rw [pteForm_apply]
  exact (DFunLike.congr_fun hpoly_eval (pteFormPoly m j)).trans
    ((forall_eval_pteFormPoly_eq_zero_iff _ _).mpr (isPTEUV_sectionU hv_sum) j)

/-- Graded ring homomorphism inducing $s : \mathbb{P}^{m-2}_K \to X_m$. -/
noncomputable def sectionGradedHom :
    (affineOrbitIdeal K (Nat.one_le_of_lt hm2)).quotientGrading →+*ᵍ
      (baseIdeal K hm2).quotientGrading :=
  aevalQuotGradedHom (orbitIdeal K hm2) (baseIdeal K hm2) (sectionPolyVar K hm2)
    (isHomogeneous_sectionPolyVar K hm2) (affineOrbitIdeal_le_comap_sectionPoly K hm2)
@[simp] theorem sectionGradedHom_comp_projGradedHom :
    (sectionGradedHom K hm2).comp (projGradedHom K hm2) =
      GradedRingHom.id (baseIdeal K hm2).quotientGrading := by
  ext x; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hcomp : (aeval (sectionPolyVar K hm2)).comp (aeval (projVars K hm2)) = AlgHom.id K _ :=
    algHom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, aeval_X, projVars, sectionPolyVar, Function.comp_apply,
        Equiv.symm_apply_apply, joinUV_vCoord, AlgHom.id_apply]; congr 1
  exact congrArg (Ideal.Quotient.mk _) (DFunLike.congr_fun hcomp p)
theorem irrelevant_le_map_sectionGradedHom :
    HomogeneousIdeal.irrelevant (baseIdeal K hm2).quotientGrading ≤
      (HomogeneousIdeal.irrelevant (affineOrbitIdeal K (Nat.one_le_of_lt hm2)).quotientGrading).map
        (sectionGradedHom K hm2) := by
  refine (baseIdeal K hm2).irrelevant_le_span_range_mk_X.trans ?_
  rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
  let a := projGradedHom K hm2 (Ideal.Quotient.mk (baseIdeal K hm2).toIdeal (X i))
  have ha := HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos
    (Graded.map_mem (projGradedHom K hm2) ((baseIdeal K hm2).mk_X_mem_quotientGrading i))
  have hmap : sectionGradedHom K hm2 a = Ideal.Quotient.mk (baseIdeal K hm2).toIdeal (X i) := by
    rw [← GradedRingHom.comp_apply, sectionGradedHom_comp_projGradedHom]; rfl
  dsimp only; rw [← hmap]; exact Ideal.mem_map_of_mem _ ha
private theorem irrelevant_le_rad_sectionGradedHom :
    HomogeneousIdeal.irrelevant (baseIdeal K hm2).quotientGrading ≤
      ((HomogeneousIdeal.irrelevant (orbitIdeal K hm2).quotientGrading).map
        (sectionGradedHom K hm2)).radical :=
  (irrelevant_le_map_sectionGradedHom K hm2).trans fun _ hx ↦ Ideal.le_radical hx

/-- **Global permutation-cycle section morphism $s : \mathbb{P}^{m-2}_K \to X_m$**. -/
noncomputable def sectionMor :
    baseSchemeOver K hm2 ⟶ affineOrbitSchemeOver K (Nat.one_le_of_lt hm2) :=
  Proj.map (sectionGradedHom K hm2) (irrelevant_le_map_sectionGradedHom K hm2) ≫
    (eqToIso (affineOrbitSchemeOver_def K (Nat.one_le_of_lt hm2))).inv
theorem sectionMor_def : sectionMor K hm2 =
    Proj.map (sectionGradedHom K hm2) (irrelevant_le_map_sectionGradedHom K hm2) ≫
      (eqToIso (affineOrbitSchemeOver_def K (Nat.one_le_of_lt hm2))).inv := by rfl
theorem sectionMor_toSpecCoeff :
    sectionMor K hm2 ≫ eqToHom (affineOrbitSchemeOver_def K (Nat.one_le_of_lt hm2)) ≫
      Proj.toSpecCoeff (affineOrbitIdeal K (Nat.one_le_of_lt hm2)).quotientGrading =
      (baseSchemeOver K hm2 ↘ Spec (.of K)) := by
  let e := eqToIso (orbitEq K hm2)
  change (Proj.map (sectionGradedHom K hm2) (irrelevant_le_map_sectionGradedHom K hm2) ≫ e.inv) ≫
    e.hom ≫ Proj.toSpecCoeff _ = Proj.toSpecCoeff (baseIdeal K hm2).quotientGrading
  rw [Category.assoc, ← Category.assoc e.inv, e.inv_hom_id, Category.id_comp]
  exact map_aevalQuotGradedHom_toSpecCoeff _ (baseIdeal K hm2) (sectionPolyVar K hm2) _ _ _
theorem range_sectionMor_subset_projDomainOpen :
    Set.range (sectionMor K hm2) ⊆ projDomainOpen K hm2 := by
  let e := eqToIso (orbitEq K hm2)
  let sMap := Proj.map (sectionGradedHom K hm2) (irrelevant_le_map_sectionGradedHom K hm2)
  change Set.range (sMap ≫ e.inv) ⊆ e.hom ⁻¹ᵁ Proj.domainOpen (projGradedHom K hm2)
  rintro _ ⟨q, rfl⟩
  have hmap : e.hom ((sMap ≫ e.inv) q) = Proj.mapOfIrrelevantLERadical (sectionGradedHom K hm2)
      (irrelevant_le_rad_sectionGradedHom K hm2) q := by
    rw [← Scheme.Hom.comp_apply, Category.assoc, e.inv_hom_id, Category.comp_id]
    dsimp only [sMap]; rw [Proj.mapOfIrrelevantLERadical_eq_map]
  change e.hom ((sMap ≫ e.inv) q) ∈ Proj.domainOpen (projGradedHom K hm2)
  rw [hmap, Proj.mem_domainOpen_iff, Proj.mapOfIrrelevantLERadical_asHomogeneousIdeal]
  change ¬ HomogeneousIdeal.irrelevant _ ≤
    q.asHomogeneousIdeal.comap ((sectionGradedHom K hm2).comp (projGradedHom K hm2))
  rw [sectionGradedHom_comp_projGradedHom]; exact q.not_irrelevant_le

/-- Lift of `sectionMor K hm2` into `(projDomainOpen K hm2).toScheme`. -/
noncomputable def sectionLift : baseSchemeOver K hm2 ⟶ (projDomainOpen K hm2).toScheme :=
  IsOpenImmersion.lift (projDomainOpen K hm2).ι (sectionMor K hm2) <| by
    rw [Scheme.Opens.range_ι]; exact range_sectionMor_subset_projDomainOpen K hm2
@[reassoc (attr := simp)] theorem sectionLift_ι :
    sectionLift K hm2 ≫ (projDomainOpen K hm2).ι = sectionMor K hm2 :=
  IsOpenImmersion.lift_fac _ _ _

/-- **Section identity (`millicharge.tex`, lines 315–316)**. -/
@[reassoc (attr := simp), grind =] theorem sectionLift_comp_projPartialHom :
    sectionLift K hm2 ≫ projPartialHom K hm2 = 𝟙 (baseSchemeOver K hm2) := by
  let f := projGradedHom K hm2
  let g := sectionGradedHom K hm2
  let e := eqToIso (orbitEq K hm2)
  let B := (baseIdeal K hm2).quotientGrading
  let Df := Proj.domainOpen f
  let Dg := Proj.domainOpen g
  let V := Proj.partialMap g ⁻¹ᵁ Df
  let sMap := Proj.map g (irrelevant_le_map_sectionGradedHom K hm2)
  let sProj : Proj B ⟶ (e.hom ⁻¹ᵁ Df).toScheme :=
    IsOpenImmersion.lift (e.hom ⁻¹ᵁ Df).ι (sMap ≫ e.inv)
      (by rw [Scheme.Opens.range_ι]; exact range_sectionMor_subset_projDomainOpen K hm2)
  change sProj ≫ ((e.hom ∣_ Df) ≫ Proj.partialMap f) = 𝟙 (Proj B)
  have hsProj_ι : sProj ≫ ((e.hom ⁻¹ᵁ Df).ι ≫ e.hom) = sMap := by
    rw [← Category.assoc, IsOpenImmersion.lift_fac (e.hom ⁻¹ᵁ Df).ι, Category.assoc,
      e.inv_hom_id, Category.comp_id]
  have hg_rad := irrelevant_le_rad_sectionGradedHom K hm2
  have hcomp_id := sectionGradedHom_comp_projGradedHom K hm2
  let W : (Proj B).Opens := Dg.ι ''ᵁ V
  have hW_top : W = ⊤ := by
    change Dg.ι ''ᵁ V = ⊤
    rw [Proj.ι_image_partialMap_preimage_domainOpen_eq f g, hcomp_id, Proj.domainOpen_id]
  have _ : IsIso W.ι := by rw [hW_top, ← Scheme.topIso_hom]; infer_instance
  rw [← cancel_epi W.ι, Category.comp_id]
  have hLHS : W.ι ≫ sProj ≫ (e.hom ∣_ Df) = (Dg.ι.isoImage V).inv ≫ (Proj.partialMap g ∣_ Df) := by
    rw [← cancel_mono Df.ι]
    have h1 : (W.ι ≫ sProj ≫ (e.hom ∣_ Df)) ≫ Df.ι = W.ι ≫ Proj.mapOfIrrelevantLERadical g hg_rad :=
      by rw [Category.assoc, Category.assoc, morphismRestrict_ι]; exact (whisker_eq W.ι
        hsProj_ι).trans (whisker_eq W.ι (Proj.mapOfIrrelevantLERadical_eq_map g _).symm)
    have h2 : ((Dg.ι.isoImage V).inv ≫ (Proj.partialMap g ∣_ Df)) ≫ Df.ι =
        W.ι ≫ Proj.mapOfIrrelevantLERadical g hg_rad := by
      rw [Category.assoc, morphismRestrict_ι]
      refine (whisker_eq _ (whisker_eq _ (Proj.ι_mapOfIrrelevantLERadical g hg_rad).symm)).trans ?_
      simp only [Scheme.Hom.isoImage_inv_ι_assoc, W, Dg, V]
    exact h1.trans h2.symm
  have hRHS : ∀ (k : B →+*ᵍ B) (_ : k = GradedRingHom.id _) (hle : W ≤ Proj.domainOpen k),
      (Proj B).homOfLE hle ≫ Proj.partialMap k = W.ι := by
    rintro _ rfl hle; rw [Proj.partialMap_id, Scheme.homOfLE_ι]
  refine (by simp only [Category.assoc] : W.ι ≫ sProj ≫ (e.hom ∣_ Df) ≫ Proj.partialMap f =
    (W.ι ≫ sProj ≫ (e.hom ∣_ Df)) ≫ Proj.partialMap f).trans ?_
  refine ((eq_whisker hLHS (Proj.partialMap f)).trans (Category.assoc _ _ _)).trans ?_
  exact (Proj.partialMap_comp f g).trans
    (hRHS (g.comp f) hcomp_id ((Proj.partialMap_preimage_domainOpen f g).trans_le inf_le_right))
theorem surjective_projPartialHom : Function.Surjective (projPartialHom K hm2) := fun y ↦
  ⟨sectionLift K hm2 y, by rw [← Scheme.Hom.comp_apply, sectionLift_comp_projPartialHom]; rfl⟩
end SectionSchemeOver

instance instIsOverSectionMorRat {m : ℕ} (hm2 : 2 ≤ m) :
    Scheme.Hom.IsOver (sectionMor ℚ hm2) (Spec (.of ℚ)) where comp_over := hom_spec_rat_eq _ _
instance instIsOverSectionLiftRat {m : ℕ} (hm2 : 2 ≤ m) :
    Scheme.Hom.IsOver (sectionLift ℚ hm2) (Spec (.of ℚ)) where comp_over := hom_spec_rat_eq _ _

/-! ### 4. Fiber subspace, bilinear form, smoothness, and secant parameter (`\label{eq:lambda}`) -/

/-- Ambient weighted symmetric bilinear form $B_v(u, u') = \sum_{i=1}^m v_i u_i u'_i$ on $R^m$. -/
def fiberBilinForm {R : Type*} [CommRing R] {m : ℕ} (v : Fin m → R) :
    LinearMap.BilinForm R (Fin m → R) :=
  LinearMap.mk₂ R (fun u u' : Fin m → R ↦ ∑ i, v i * u i * u' i)
    (fun _ _ _ ↦ by simp only [Pi.add_apply, ← Finset.sum_add_distrib, mul_add, add_mul])
    (fun _ _ _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm, mul_assoc])
    (fun _ _ _ ↦ by simp only [Pi.add_apply, ← Finset.sum_add_distrib, mul_add])
    (fun _ _ _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm, mul_assoc])
@[simp, grind =] theorem fiberBilinForm_apply {R : Type*} [CommRing R] {m : ℕ}
    (v u u' : Fin m → R) : fiberBilinForm v u u' = ∑ i : Fin m, v i * u i * u' i := by rfl
theorem isSymm_fiberBilinForm {R : Type*} [CommRing R] {m : ℕ} (v : Fin m → R) :
    (fiberBilinForm v).IsSymm :=
  ⟨fun _ _ ↦ by simp only [fiberBilinForm_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring⟩

section FiberOverField
variable {K : Type*} [Field K] {m : ℕ}

/-- Linear subspace $V(v) = \{u \in K^m \mid \sum_i u_i = 0 \wedge \sum_i u_i v_i = 0\}$. -/
def fiberSubspace (v : Fin m → K) : Submodule K (Fin m → K) where
  carrier := {u | (∑ i, u i = 0) ∧ (∑ i, u i * v i = 0)}
  add_mem' {_ _} h₁ h₂ := ⟨by simp [Finset.sum_add_distrib, h₁.1, h₂.1],
    by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h₁.2, h₂.2, add_zero]⟩
  zero_mem' := by simp
  smul_mem' _ {_} h := ⟨by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h.1, mul_zero],
    by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, h.2, mul_zero]⟩
@[simp, grind =] theorem mem_fiberSubspace_iff {v u : Fin m → K} :
    u ∈ fiberSubspace v ↔ (∑ i : Fin m, u i = 0) ∧ (∑ i : Fin m, u i * v i = 0) := by rfl
theorem exists_ne_of_sum_zero_of_ne_zero [CharZero K] {v : Fin m → K}
    (hv_sum : ∑ i : Fin m, v i = 0) (hv_ne : v ≠ 0) : ∃ i j : Fin m, v i ≠ v j := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, v i₀ ≠ 0 := Function.ne_iff.mp hv_ne; by_contra! hall
  have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by have := i₀.2; omega)
  have hsum : ∑ i, v i = (m : K) * v i₀ :=
    (Finset.sum_congr rfl fun i _ ↦ hall i i₀).trans (by simp)
  exact hi₀ ((mul_eq_zero.mp (hsum.symm.trans hv_sum)).resolve_left hm0)
theorem finrank_fiberSubspace_eq [CharZero K] {v : Fin m → K}
    (hv_sum : ∑ i : Fin m, v i = 0) (hv_ne : v ≠ 0) :
    Module.finrank K (fiberSubspace v) = m - 2 := by
  classical
  obtain ⟨i, j, hij⟩ := exists_ne_of_sum_zero_of_ne_zero hv_sum hv_ne
  let L : (Fin m → K) →ₗ[K] K × K :=
    { toFun := fun u ↦ (∑ k, u k, ∑ k, u k * v k)
      map_add' := fun _ _ ↦ by ext <;> simp [Finset.sum_add_distrib, add_mul]
      map_smul' := fun _ _ ↦ by ext <;> simp [Finset.mul_sum, mul_assoc] }
  have hker : LinearMap.ker L = fiberSubspace v := by ext u; simp [L, LinearMap.mem_ker]
  have hsurj : Function.Surjective L := by
    rintro ⟨a, b⟩; have hsub : v i - v j ≠ 0 := sub_ne_zero.mpr hij
    refine ⟨((b - a * v j) / (v i - v j)) • Pi.single i 1 +
      ((a * v i - b) / (v i - v j)) • Pi.single j 1, ?_⟩
    have hL : ∀ r, L (Pi.single r 1) = (1, v r) := fun r ↦ by simp [L, Pi.single_apply]
    rw [map_add, map_smul, map_smul, hL i, hL j]; ext <;> dsimp <;> field_simp [hsub] <;> ring
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr hsurj, hker, finrank_top, Module.finrank_prod,
    Module.finrank_self, Module.finrank_fin_fun] at hrk; omega

/-- Restriction of `fiberBilinForm v` to `fiberSubspace v`. -/
def fiberSubspaceBilinForm (v : Fin m → K) : LinearMap.BilinForm K (fiberSubspace v) :=
  (fiberBilinForm v).restrict (fiberSubspace v)
theorem fiberSubspaceBilinForm_def (v : Fin m → K) :
    fiberSubspaceBilinForm v = (fiberBilinForm v).restrict (fiberSubspace v) := by rfl
@[simp, grind =] theorem fiberSubspaceBilinForm_apply (v : Fin m → K) (u u' : fiberSubspace v) :
    fiberSubspaceBilinForm v u u' = ∑ i : Fin m, v i * u.1 i * u'.1 i := by rfl
private theorem nondegenerate_fiberBilinForm {v : Fin m → K} (hv_ne : ∀ i : Fin m, v i ≠ 0) :
    (fiberBilinForm v).Nondegenerate := by
  classical
  have hleft : (fiberBilinForm v).SeparatingLeft := fun u hu ↦ funext fun j ↦ by
    have hj := hu (Pi.single j 1)
    simp only [fiberBilinForm_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
    exact (mul_eq_zero.mp hj).resolve_left (hv_ne j)
  exact ⟨hleft, fun u hu ↦ hleft u fun w ↦ (isSymm_fiberBilinForm v).eq u w ▸ hu w⟩

theorem mem_orthogonal_fiberSubspace_iff [CharZero K] (hm : 1 ≤ m) {v : Fin m → K}
    (hv_sum : ∑ i : Fin m, v i = 0) (hv_ne : ∀ i : Fin m, v i ≠ 0) {w : Fin m → K} :
    w ∈ (fiberBilinForm v).orthogonal (fiberSubspace v) ↔
      ∃ α β : K, ∀ i : Fin m, w i = α + β / v i := by
  have hm2 : 2 ≤ m := by
    by_contra hlt; obtain rfl : m = 1 := by omega
    exact hv_ne 0 (by simpa using hv_sum)
  have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Φ : (K × K) →ₗ[K] (Fin m → K) :=
    { toFun := fun p i ↦ p.1 + p.2 / v i
      map_add' := fun _ _ ↦ funext fun _ ↦ by dsimp; ring
      map_smul' := fun _ _ ↦ funext fun _ ↦ by dsimp; ring }
  have hle : LinearMap.range Φ ≤ (fiberBilinForm v).orthogonal (fiberSubspace v) := by
    rintro _ ⟨⟨α, β⟩, rfl⟩ u hu; rw [mem_fiberSubspace_iff] at hu
    change ∑ i, v i * u i * (α + β / v i) = 0
    rw [show ∑ i, v i * u i * (α + β / v i) = α * (∑ i, u i * v i) + β * (∑ i, u i) by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by have hvi := hv_ne i; field_simp [hvi],
      hu.2, hu.1, mul_zero, mul_zero, add_zero]
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨α, β⟩ hker
    have hmul : ∀ i, α * v i + β = 0 := fun i ↦ by
      have hi : α + β / v i = 0 := congrFun hker i; have hvi := hv_ne i
      calc α * v i + β = (α + β / v i) * v i := by field_simp [hvi]
        _ = 0 := by rw [hi, zero_mul]
    have hβ_mul : (m : K) * β = 0 := by
      simpa [Finset.sum_add_distrib, ← Finset.mul_sum, hv_sum] using
        (Finset.sum_eq_zero fun i _ ↦ hmul i : ∑ i, (α * v i + β) = 0)
    have hβ : β = 0 := (mul_eq_zero.mp hβ_mul).resolve_left hm0
    exact Prod.ext (by simpa [Φ, hβ] using congrFun hker ⟨0, hm⟩) hβ
  have hfin_eq : Module.finrank K (LinearMap.range Φ) =
      Module.finrank K ((fiberBilinForm v).orthogonal (fiberSubspace v)) := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_self,
      LinearMap.BilinForm.finrank_orthogonal (nondegenerate_fiberBilinForm hv_ne),
      Module.finrank_fin_fun,
      finrank_fiberSubspace_eq hv_sum fun h0 ↦ hv_ne ⟨0, hm⟩ (congrFun h0 _)]; omega
  rw [← Submodule.eq_of_le_of_finrank_eq hle hfin_eq]
  simp only [Φ, LinearMap.mem_range, LinearMap.coe_mk, AddHom.coe_mk, Prod.exists]
  exact ⟨fun ⟨a, b, h⟩ ↦ ⟨a, b, fun i ↦ (congrFun h i).symm⟩,
    fun ⟨a, b, h⟩ ↦ ⟨a, b, funext fun i ↦ (h i).symm⟩⟩

/-- **Nondegeneracy of `fiberSubspaceBilinForm` (`millicharge.tex`, lines 294–295)**. -/
theorem nondegenerate_fiberSubspaceBilinForm [CharZero K] (hm : 1 ≤ m) {v : Fin m → K}
    (hv_sum : ∑ i : Fin m, v i = 0) (hv_ne : ∀ i : Fin m, v i ≠ 0) :
    (fiberSubspaceBilinForm v).Nondegenerate := by
  refine LinearMap.BilinForm.nondegenerate_restrict_of_disjoint_orthogonal (fiberBilinForm v)
    (isSymm_fiberBilinForm v).isRefl (Submodule.disjoint_def.mpr fun w hw_sub hw_orth ↦ ?_)
  obtain ⟨α, β, hw⟩ := (mem_orthogonal_fiberSubspace_iff hm hv_sum hv_ne).mp hw_orth
  rw [mem_fiberSubspace_iff] at hw_sub
  have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hβ_sum : ∑ i, w i * v i = (m : K) * β := by
    rw [Finset.sum_congr rfl fun i _ ↦ (show w i * v i = α * v i + β by
      have hvi := hv_ne i; rw [hw i]; field_simp [hvi])]
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, hv_sum]
  have hβ : β = 0 := (mul_eq_zero.mp (hβ_sum.symm.trans hw_sub.2)).resolve_left hm0
  have hα_sum : ∑ i, w i = (m : K) * α :=
    (Finset.sum_congr rfl fun i _ ↦ (show w i = α by simp [hw i, hβ])).trans (by simp)
  ext i; simp [hw i, (mul_eq_zero.mp (hα_sum.symm.trans hw_sub.1)).resolve_left hm0, hβ]

/-- Jacobian singularity predicate on the affine fiber quadric inside `fiberSubspace v`. -/
def IsSingularFiberPoint (v : Fin m → K) (u : fiberSubspace v) : Prop :=
  (3 * (∑ i : Fin m, u.1 i ^ 2 * v i) + ∑ i : Fin m, v i ^ 3 = 0) ∧
    (∀ t : fiberSubspace v, 6 * (∑ i : Fin m, u.1 i * t.1 i * v i) = 0)
@[simp, grind =] theorem isSingularFiberPoint_iff {v : Fin m → K} {u : fiberSubspace v} :
    IsSingularFiberPoint v u ↔
      (3 * (∑ i : Fin m, u.1 i ^ 2 * v i) + ∑ i : Fin m, v i ^ 3 = 0) ∧
        (∀ t : fiberSubspace v, 6 * (∑ i : Fin m, u.1 i * t.1 i * v i) = 0) := by rfl
theorem eq_zero_of_isSingularFiberPoint [CharZero K] (hm : 1 ≤ m) {v : Fin m → K}
    (hv_sum : ∑ i : Fin m, v i = 0) (hv_ne : ∀ i : Fin m, v i ≠ 0) {u : fiberSubspace v}
    (hu : IsSingularFiberPoint v u) : u = 0 := by
  refine (nondegenerate_fiberSubspaceBilinForm hm hv_sum hv_ne).1 u fun t ↦ ?_
  have ht := (mul_eq_zero.mp (hu.2 t)).resolve_left (by norm_num : (6 : K) ≠ 0)
  rw [fiberSubspaceBilinForm_apply, ← ht]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Fiber smoothness criterion (`millicharge.tex`, line 300)**. -/
theorem exists_isSingularFiberPoint_iff [CharZero K] (hm : 1 ≤ m) {v : Fin m → K}
    (hv_sum : ∑ i : Fin m, v i = 0) (hv_ne : ∀ i : Fin m, v i ≠ 0) :
    (∃ u : fiberSubspace v, IsSingularFiberPoint v u) ↔ ∑ i : Fin m, v i ^ 3 = 0 := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hcube ↦ ⟨0, by simp [hcube]⟩⟩
  have hq := hu.1; rw [eq_zero_of_isSingularFiberPoint hm hv_sum hv_ne hu] at hq; simpa using hq

/-- **Secant intersection parameter `\label{eq:lambda}`**. -/
def secantLambda (s t v : Fin m → K) : K :=
  (-2 * ∑ i : Fin m, s i * t i * v i) / (∑ i : Fin m, t i ^ 2 * v i)
theorem secantLambda_def (s t v : Fin m → K) :
    secantLambda s t v = (-2 * ∑ i : Fin m, s i * t i * v i) / (∑ i : Fin m, t i ^ 2 * v i) := by
  rfl
/-- **Secant intersection point** $u_i = s_i + \lambda(s, t, v)\, t_i$. -/
def secantPoint (s t v : Fin m → K) (i : Fin m) : K := s i + secantLambda s t v * t i
theorem secantPoint_def (s t v : Fin m → K) :
    secantPoint s t v = fun i : Fin m ↦ s i + secantLambda s t v * t i := by ext i; rfl
@[simp, grind =] theorem secantPoint_apply (s t v : Fin m → K) (i : Fin m) :
    secantPoint s t v i = s i + secantLambda s t v * t i := by rfl
theorem isPTEUV_line_iff [CharZero K] {s t v : Fin m → K} (hs : IsPTEUV s v)
    (ht : t ∈ fiberSubspace v) (hq : ∑ i : Fin m, t i ^ 2 * v i ≠ 0) (μ : K) :
    IsPTEUV (fun i ↦ s i + μ * t i) v ↔ μ = 0 ∨ μ = secantLambda s t v := by
  rcases isPTEUV_iff.mp hs with ⟨hs1, hs2, hs3, hs4⟩
  rcases mem_fiberSubspace_iff.mp ht with ⟨ht1, ht2⟩; rw [isPTEUV_iff]
  have hlin1 : ∑ i, (s i + μ * t i) = 0 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hs1, ht1, mul_zero, add_zero]
  have hlin2 : ∑ i, (s i + μ * t i) * v i = 0 := by
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hs3, ht2, mul_zero,
      add_zero]
  have hcub : ∑ i, (3 * (s i + μ * t i) ^ 2 * v i + v i ^ 3) =
      3 * μ * (2 * (∑ i, s i * t i * v i) + μ * (∑ i, t i ^ 2 * v i)) := by
    rw [show ∑ i, (3 * (s i + μ * t i) ^ 2 * v i + v i ^ 3) =
        (∑ i, (3 * s i ^ 2 * v i + v i ^ 3)) + (6 * μ) * (∑ i, s i * t i * v i) +
          (3 * μ ^ 2) * (∑ i, t i ^ 2 * v i) by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring, hs4]; ring
  simp only [hlin1, hs2, hlin2, hcub, true_and]
  rw [mul_assoc, mul_eq_zero, or_iff_right (by norm_num : (3 : K) ≠ 0), mul_eq_zero,
    secantLambda_def]
  exact or_congr Iff.rfl ⟨fun h ↦ (eq_div_iff hq).mpr (by linear_combination h),
    fun h ↦ by rw [h]; field_simp [hq]; ring⟩

/-- **Secant point lies on the fiber (`\label{eq:lambda}`)**. -/
theorem isPTEUV_secantPoint [CharZero K] {s t v : Fin m → K} (hs : IsPTEUV s v)
    (ht : t ∈ fiberSubspace v) (hq : ∑ i : Fin m, t i ^ 2 * v i ≠ 0) :
    IsPTEUV (secantPoint s t v) v :=
  (isPTEUV_line_iff hs ht hq (secantLambda s t v)).mpr (Or.inr rfl)
theorem secantPoint_scale_t (s t v : Fin m → K) {c : K} (hc : c ≠ 0) :
    secantPoint s (fun i ↦ c * t i) v = secantPoint s t v := by
  have hlam : secantLambda s (fun i ↦ c * t i) v = c⁻¹ * secantLambda s t v := by
    rw [secantLambda_def, secantLambda_def,
      show (∑ i, s i * (c * t i) * v i) = c * ∑ i, s i * t i * v i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      show (∑ i, (c * t i) ^ 2 * v i) = c * (c * ∑ i, t i ^ 2 * v i) by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      mul_left_comm (-2) c, mul_div_mul_left _ _ hc, div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
  ext i; simp only [secantPoint_apply, hlam]
  rw [show s i + c⁻¹ * secantLambda s t v * (c * t i) =
      s i + (c⁻¹ * c) * (secantLambda s t v * t i) by ring, inv_mul_cancel₀ hc, one_mul]
theorem sub_mem_fiberSubspace_of_isPTEUV {u s v : Fin m → K} (hu : IsPTEUV u v)
    (hs : IsPTEUV s v) : (fun i ↦ u i - s i) ∈ fiberSubspace v := by
  rcases isPTEUV_iff.mp hu with ⟨hu1, -, hu3, -⟩; rcases isPTEUV_iff.mp hs with ⟨hs1, -, hs3, -⟩
  exact ⟨by simp [Finset.sum_sub_distrib, hu1, hs1],
    by simp [sub_mul, Finset.sum_sub_distrib, hu3, hs3]⟩
theorem secantPoint_sub_eq [CharZero K] {u s v : Fin m → K} (hu : IsPTEUV u v) (hs : IsPTEUV s v)
    (hq : ∑ i : Fin m, (u i - s i) ^ 2 * v i ≠ 0) :
    secantPoint s (fun i ↦ u i - s i) v = u := by
  have ht := sub_mem_fiberSubspace_of_isPTEUV hu hs
  have hline : IsPTEUV (fun i ↦ s i + (1 : K) * (u i - s i)) v := by
    rwa [show (fun i ↦ s i + (1 : K) * (u i - s i)) = u from funext fun _ ↦ by ring]
  have h1 := ((isPTEUV_line_iff hs ht hq 1).mp hline).resolve_left one_ne_zero
  ext i; rw [secantPoint_apply, ← h1]; ring
end FiberOverField
end Papers.arxiv_2610_26092
end
