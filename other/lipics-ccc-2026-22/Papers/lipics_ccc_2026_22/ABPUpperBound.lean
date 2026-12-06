module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Borém Fabris, Nutan Limaye, Srikanth
   Srinivasan, and Amir Yehudayoff, "Multilinear Algebraic Branching Programs and the
   Min-Partition Rank Method", lipics-ccc-2026-22, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2026.22. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Localization.FractionRing
public import Papers.lipics_ccc_2026_22.ABPDefs
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_ccc_2026_22.BalancedChain
import Papers.lipics_ccc_2026_22.RazLowerBound
import Papers.lipics_ccc_2026_22.UpperBound

/-!
# Full-Rank Multilinear ABPs from Balanced-Chain Set Systems (Sections 5.1–5.2)

This module formalizes Sections 5.1 and 5.2 of
*Multilinear Algebraic Branching Programs and the Min-Partition Rank Method*
(Fabris, Limaye, Srinivasan, Yehudayoff; LIPIcs CCC 2026, `doi:10.4230/LIPIcs.CCC.2026.22`),
entirely under standard Lean axioms (`0` megatheorems, `0` external axioms).

## Main definitions

* `liftToFrac`: canonical image of a polynomial in `ℤ[X ⊕ (Fin n × X)]` inside `F(W_X)[X]`.

## Main results

* `theorem24_full_rank_mlabp_from_one_balanced` (Theorem 24): any `1`-balanced-chain set system
  `𝒳` over an even-sized `X` yields a `0/1`-coefficient polynomial `P_𝒳 ∈ ℤ[X ⊕ W_X]` that is
  full-rank over `F(W_X)[X]` and computed by an mlABP of size at most `|𝒳|` over `F(W_X)` for
  every field `F`.
* `theorem25_full_rank_mlabp_from_l_balanced` (Theorem 25): generalization to `l`-balanced-chain
  set systems with mlABP size at most `|𝒳| · ∑_{j ≤ l} C(|X|, j)`.
* `theorem26_full_rank_mlabp_infinite_field` (Theorem 26 / Theorem 3 part 2): over any infinite
  field `F`, specializing the `W_X`-variables yields a full-rank polynomial in `F[X]` computed by
  an mlABP over `F` of size at most `|𝒳| · ∑_{j ≤ l} C(|X|, j)`.
* `corollary27_mlabp_formula_separation` (Corollary 27): superpolynomial separation between
  mlABPs of size `n^{O(ln n / ln ln n)}` and syntactically multilinear formulas of size
  `n^{Ω(ln n)}` over every infinite field `F`.
-/

public section

namespace Papers.lipics_ccc_2026_22

open Finset MvPolynomial

/-- Canonical image of a polynomial in `ℤ[X ⊕ (Fin |X| × X)]` inside `F(W_X)[X]`, where
`W_X = Fin |X| × X` and `F(W_X)` is the fraction field `FractionRing (MvPolynomial W_X F)`. -/
@[nolint defsWithUnderscore]
noncomputable def liftToFrac {X F : Type*} [Fintype X] [Field F]
    (P : MvPolynomial (X ⊕ (Fin (Fintype.card X) × X)) ℤ) :
    MvPolynomial X (FractionRing (MvPolynomial (Fin (Fintype.card X) × X) F)) :=
  MvPolynomial.map (algebraMap (MvPolynomial (Fin (Fintype.card X) × X) F) _)
    (MvPolynomial.sumAlgEquiv F X (Fin (Fintype.card X) × X)
      (MvPolynomial.map (Int.castRingHom F) P))

/-! ### 1. Ring-Homomorphism Functoriality for `MlABP` and `coeffMatrix` -/

section Functoriality

/-- Push forward an affine linear polynomial along a ring homomorphism. -/
private abbrev AffineLinear.map {X R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (ℓ : AffineLinear X R) : AffineLinear X S where
  const := φ ℓ.const
  coeff x := φ (ℓ.coeff x)

private theorem AffineLinear.toMvPolynomial_map {X R S : Type*} [Fintype X]
    [CommSemiring R] [CommSemiring S] (φ : R →+* S) (ℓ : AffineLinear X R) :
    (ℓ.map φ).toMvPolynomial = MvPolynomial.map φ ℓ.toMvPolynomial := by
  simp [AffineLinear.toMvPolynomial_eq, map_add, map_sum, map_mul,
    MvPolynomial.map_C, MvPolynomial.map_X]

/-- Push forward an `MlABP X R` along a ring homomorphism `φ : R →+* S`, preserving size and
syntactic multilinearity. -/
private abbrev MlABP.map {X R S : Type*} [Fintype X] [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (A : MlABP X R) : MlABP X S where
  size := A.size
  src := A.src
  snk := A.snk
  edge := A.edge
  acyclic := A.acyclic
  label u v := (A.label u v).map φ
  syntactic_multilinear p hp i j hi hj hij x hne := by
    have hne' : (A.label p[i] p[i + 1]).coeff x ≠ 0 := by
      intro h0
      exact hne (by simp [h0])
    have h0 := A.syntactic_multilinear p hp i j hi hj hij x hne'
    simp [h0]

private theorem MlABP.evalFromTo_map {X R S : Type*} [Fintype X]
    [CommSemiring R] [CommSemiring S] (φ : R →+* S) (A : MlABP X R) (u v : Fin A.size) :
    (A.map φ).evalFromTo u v = MvPolynomial.map φ (A.evalFromTo u v) := by
  induction v using A.wf_edge.induction with
  | h v ih =>
    rw [(A.map φ).evalFromTo_eq u v, A.evalFromTo_eq u v, map_add, map_sum]
    congr 1
    · by_cases h : u = v <;> simp [h]
    · refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hwv : A.edge w v = true
      · simp only [hwv, ↓reduceIte, map_mul]
        rw [ih w hwv, AffineLinear.toMvPolynomial_map]
      · simp [hwv]

private theorem MlABP.eval_map {X R S : Type*} [Fintype X] [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (A : MlABP X R) :
    (A.map φ).eval = MvPolynomial.map φ A.eval :=
  A.evalFromTo_map φ A.src A.snk

private theorem coeffMatrix_map {X R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : X → Bool) (P : MvPolynomial X R) :
    coeffMatrix f (MvPolynomial.map φ P) = (coeffMatrix f P).map φ := by
  ext A B
  simp [coeffMatrix_apply, MvPolynomial.coeff_map]

private theorem isMultilinear_map {X R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {P : MvPolynomial X R} (hP : IsMultilinear P) :
    IsMultilinear (MvPolynomial.map φ P) := by
  intro x
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  have hm' : m ∈ P.support := by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    intro h0
    apply hm
    rw [MvPolynomial.coeff_map, h0, map_zero]
  exact (MvPolynomial.degreeOf_le_iff.mp (hP x)) m hm'

private theorem sumAlgEquiv_map_symm {X W F : Type*} [CommRing F]
    (Q : MvPolynomial X (MvPolynomial W ℤ)) :
    MvPolynomial.sumAlgEquiv F X W
        (MvPolynomial.map (Int.castRingHom F) ((MvPolynomial.sumAlgEquiv ℤ X W).symm Q)) =
      MvPolynomial.map (MvPolynomial.map (Int.castRingHom F)) Q := by
  let lhs : MvPolynomial X (MvPolynomial W ℤ) →+* MvPolynomial X (MvPolynomial W F) :=
    (MvPolynomial.sumAlgEquiv F X W).toRingHom.comp
      ((MvPolynomial.map (Int.castRingHom F)).comp
        (MvPolynomial.sumAlgEquiv ℤ X W).symm.toRingHom)
  let rhs : MvPolynomial X (MvPolynomial W ℤ) →+* MvPolynomial X (MvPolynomial W F) :=
    MvPolynomial.map (MvPolynomial.map (Int.castRingHom F))
  change lhs Q = rhs Q
  have heq : lhs = rhs := by
    refine MvPolynomial.ringHom_ext' ?_ (fun x => ?_)
    · refine MvPolynomial.ringHom_ext' ?_ (fun t => ?_)
      · exact RingHom.ext_int _ _
      · simp [lhs, rhs]
    · simp [lhs, rhs]
  rw [heq]

private theorem coeff_sumAlgEquiv_symm {X W : Type*}
    (Q : MvPolynomial X (MvPolynomial W ℤ)) (m : X ⊕ W →₀ ℕ) :
    ((MvPolynomial.sumAlgEquiv ℤ X W).symm Q).coeff m =
      (Q.coeff (m.comapDomain Sum.inl Sum.inl_injective.injOn)).coeff
        (m.comapDomain Sum.inr Sum.inr_injective.injOn) := by
  classical
  let mX : X →₀ ℕ := m.comapDomain Sum.inl Sum.inl_injective.injOn
  let mW : W →₀ ℕ := m.comapDomain Sum.inr Sum.inr_injective.injOn
  have hm_eq : m = mX.mapDomain Sum.inl + mW.mapDomain Sum.inr := by
    ext z
    cases z with
    | inl x =>
      simp only [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
      have h0 : mW.mapDomain Sum.inr (Sum.inl x) = 0 := by
        rw [Finsupp.mapDomain_of_notMem_range]
        rintro ⟨w, hw⟩; cases hw
      rw [h0, add_zero]
      simp [mX]
    | inr w =>
      simp only [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
      have h0 : mX.mapDomain Sum.inl (Sum.inr w) = 0 := by
        rw [Finsupp.mapDomain_of_notMem_range]
        rintro ⟨x, hx⟩; cases hx
      rw [h0, zero_add]
      simp [mW]
  have hmon : ∀ (d₁ : X →₀ ℕ) (d₂ : W →₀ ℕ) (c : ℤ),
      (MvPolynomial.sumAlgEquiv ℤ X W).symm
          (MvPolynomial.monomial d₁ (MvPolynomial.monomial d₂ c)) =
        MvPolynomial.monomial (d₁.mapDomain Sum.inl + d₂.mapDomain Sum.inr) c := by
    intro d₁ d₂ c
    have h1 : MvPolynomial.monomial d₁ (MvPolynomial.monomial d₂ c) =
        MvPolynomial.C (MvPolynomial.monomial d₂ c) *
          ∏ x ∈ d₁.support, (MvPolynomial.X x) ^ (d₁ x) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod]
    have h2 : MvPolynomial.monomial d₂ c =
        MvPolynomial.C c * ∏ w ∈ d₂.support, (MvPolynomial.X w) ^ (d₂ w) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod]
    rw [h1, h2, map_mul, map_mul, map_prod, map_prod, map_mul, map_prod]
    simp only [map_pow, MvPolynomial.sumAlgEquiv_symm_C_C, MvPolynomial.sumAlgEquiv_symm_C_X,
      MvPolynomial.sumAlgEquiv_symm_X]
    rw [MvPolynomial.monomial_eq, Finsupp.prod_add_index' (fun _ => pow_zero _)
      (fun _ _ _ => pow_add _ _ _), mul_assoc,
      mul_comm (∏ w ∈ d₂.support, (MvPolynomial.X (Sum.inr w) : MvPolynomial (X ⊕ W) ℤ) ^ d₂ w)]
    congr 1
    congr 1
    · rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      rfl
    · rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      rfl
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ d₁ ∈ Q.support,
      ((MvPolynomial.sumAlgEquiv ℤ X W).symm (MvPolynomial.monomial d₁ (Q.coeff d₁))).coeff m =
        if d₁ = mX then (Q.coeff d₁).coeff mW else 0 := by
    intro d₁ _
    conv_lhs => rw [(Q.coeff d₁).as_sum]
    rw [map_sum (MvPolynomial.monomial d₁), map_sum, MvPolynomial.coeff_sum]
    have hsub : ∀ d₂ ∈ (Q.coeff d₁).support,
        ((MvPolynomial.sumAlgEquiv ℤ X W).symm
            (MvPolynomial.monomial d₁ (MvPolynomial.monomial d₂ ((Q.coeff d₁).coeff d₂)))).coeff m =
          if d₁ = mX ∧ d₂ = mW then (Q.coeff d₁).coeff d₂ else 0 := by
      intro d₂ _
      rw [hmon, MvPolynomial.coeff_monomial]
      have hiff : d₁.mapDomain Sum.inl + d₂.mapDomain Sum.inr = m ↔ d₁ = mX ∧ d₂ = mW := by
        constructor
        · intro heq
          constructor
          · ext x
            have hx := congrArg (fun g : X ⊕ W →₀ ℕ => g (Sum.inl x)) heq
            simp only [Finsupp.add_apply,
              Finsupp.mapDomain_apply_of_injective Sum.inl_injective] at hx
            have h0 : d₂.mapDomain Sum.inr (Sum.inl x) = 0 := by
              rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨w, hw⟩; cases hw
            rw [h0, add_zero] at hx
            exact hx
          · ext w
            have hw := congrArg (fun g : X ⊕ W →₀ ℕ => g (Sum.inr w)) heq
            simp only [Finsupp.add_apply,
              Finsupp.mapDomain_apply_of_injective Sum.inr_injective] at hw
            have h0 : d₁.mapDomain Sum.inl (Sum.inr w) = 0 := by
              rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨x, hx⟩; cases hx
            rw [h0, zero_add] at hw
            exact hw
        · rintro ⟨rfl, rfl⟩; exact hm_eq.symm
      rw [if_congr hiff rfl rfl]
    rw [Finset.sum_congr rfl hsub]
    by_cases hd1 : d₁ = mX
    · simp only [hd1, true_and, ↓reduceIte]
      by_cases hmW : mW ∈ (Q.coeff mX).support
      · rw [Finset.sum_ite_eq']; simp [hmW]
      · rw [Finset.sum_ite_eq']; simp [hmW, MvPolynomial.notMem_support_iff.mp hmW]
    · simp [hd1]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmX : mX ∈ Q.support
  · rw [Finset.sum_ite_eq']; simp only [hmX, ↓reduceIte]; rfl
  · rw [Finset.sum_ite_eq']
    simp only [hmX, ↓reduceIte]
    have h0 : Q.coeff mX = 0 := MvPolynomial.notMem_support_iff.mp hmX
    change 0 = (Q.coeff mX).coeff mW
    rw [h0]; simp

/-- Complement column bijection aligning rows and columns of a paired linear-form product. -/
private def pairComplEquiv {X : Type*} [Fintype X] [DecidableEq X] {f : X → Bool} {m : ℕ}
    (ey : Fin m ≃ {x : X // f x = true}) (ez : Fin m ≃ {x : X // f x = false}) :
    Finset {x : X // f x = true} ≃ Finset {x : X // f x = false} where
  toFun A := Finset.univ.filter fun w => ey (ez.symm w) ∉ A
  invFun B := Finset.univ.filter fun u => ez (ey.symm u) ∉ B
  left_inv A := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply,
      Equiv.apply_symm_apply, not_not]
  right_inv B := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply,
      Equiv.apply_symm_apply, not_not]

/-- Determinant of a paired linear-form product `∏ j, (X (y j) + X (z j))` is `1` after aligning
columns by `pairComplEquiv ey ez`. -/
private theorem coeffMatrix_pairProd_submatrix_eq_one {X F : Type*} [Fintype X] [DecidableEq X]
    [CommRing F] {f : X → Bool} {m : ℕ}
    (ey : Fin m ≃ {x : X // f x = true}) (ez : Fin m ≃ {x : X // f x = false}) :
    (coeffMatrix f
        (∏ j : Fin m,
          (MvPolynomial.X (ey j).1 + MvPolynomial.X (ez j).1 : MvPolynomial X F))).submatrix
      id (pairComplEquiv ey ez) = 1 := by
  classical
  let φ := pairComplEquiv ey ez
  have hprod : ∏ j : Fin m,
      (MvPolynomial.X (ey j).1 + MvPolynomial.X (ez j).1 : MvPolynomial X F) =
      ∑ I : Finset (Fin m),
        MvPolynomial.monomial
          (subsetMonomial (I.image fun j => (ey j).1) +
           subsetMonomial (Iᶜ.image fun j => (ez j).1)) (1 : F) := by
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun I _ => ?_
    have h1 : ∀ (S : Finset (Fin m)) (g : Fin m → X), Function.Injective g →
        ∏ j ∈ S, (MvPolynomial.X (g j) : MvPolynomial X F) =
          MvPolynomial.monomial (subsetMonomial (S.image g)) (1 : F) := by
      intro S g hg
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        refine congrArg (fun d => MvPolynomial.monomial d (1 : F)) ?_
        ext x
        simp only [Finsupp.add_apply, Finsupp.single_apply, subsetMonomial_apply,
          Finset.image_insert, Finset.mem_insert]
        by_cases hxa : x = g a
        · subst hxa
          have hnot : g a ∉ s.image g := by
            intro hm; obtain ⟨b, hbs, hba⟩ := Finset.mem_image.mp hm
            exact ha (hg hba ▸ hbs)
          simp [hnot]
        · have hne : g a ≠ x := Ne.symm hxa
          simp [hxa, hne]
    have hys : ∏ j ∈ I, (MvPolynomial.X (ey j).1 : MvPolynomial X F) =
        MvPolynomial.monomial (subsetMonomial (I.image fun j => (ey j).1)) (1 : F) :=
      h1 I (fun j => (ey j).1) fun j₁ j₂ h => ey.injective (Subtype.ext h)
    have hzs : ∏ j ∈ Finset.univ \ I, (MvPolynomial.X (ez j).1 : MvPolynomial X F) =
        MvPolynomial.monomial (subsetMonomial (Iᶜ.image fun j => (ez j).1)) (1 : F) := by
      have hc : Finset.univ \ I = Iᶜ := rfl
      rw [hc]
      exact h1 Iᶜ (fun j => (ez j).1) fun j₁ j₂ h => ez.injective (Subtype.ext h)
    rw [hys, hzs, MvPolynomial.monomial_mul_monomial, one_mul]
  refine Matrix.ext fun A B => ?_
  rw [Matrix.submatrix_apply, id_eq, coeffMatrix_apply, Matrix.one_apply, hprod,
    MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  let I_A : Finset (Fin m) := A.map ey.symm.toEmbedding
  have hiff : ∀ I : Finset (Fin m),
      (subsetMonomial (I.image fun j => (ey j).1) +
        subsetMonomial (Iᶜ.image fun j => (ez j).1) =
       subsetMonomial (A.map (Function.Embedding.subtype _)) +
        subsetMonomial ((φ B).map (Function.Embedding.subtype _))) ↔
      (I = I_A ∧ A = B) := by
    intro I
    constructor
    · intro heq
      have hI : I = I_A := by
        ext j
        have hv := congrArg (fun g : X →₀ ℕ => g (ey j).1) heq
        simp only [Finsupp.add_apply, subsetMonomial_apply, Finset.mem_image, Finset.mem_map,
          Function.Embedding.coe_subtype] at hv
        have hnot1 : ¬ ∃ j' ∈ Iᶜ, (ez j').1 = (ey j).1 := by
          rintro ⟨j', _, h⟩
          have hf1 := (ez j').2; have hf2 := (ey j).2
          rw [h] at hf1; rw [hf1] at hf2; exact Bool.noConfusion hf2
        have hnot2 : ¬ ∃ w ∈ φ B, w.1 = (ey j).1 := by
          rintro ⟨w, _, h⟩
          have hf1 := w.2; have hf2 := (ey j).2
          rw [h] at hf1; rw [hf1] at hf2; exact Bool.noConfusion hf2
        simp only [hnot1, hnot2, ↓reduceIte, add_zero] at hv
        have h1 : (∃ j' ∈ I, (ey j').1 = (ey j).1) ↔ j ∈ I :=
          ⟨fun ⟨j', hj', h⟩ => ey.injective (Subtype.ext h) ▸ hj', fun hj => ⟨j, hj, rfl⟩⟩
        have h2 : (∃ u ∈ A, u.1 = (ey j).1) ↔ ey j ∈ A :=
          ⟨fun ⟨u, hu, h⟩ => Subtype.ext h ▸ hu, fun h => ⟨ey j, h, rfl⟩⟩
        simp only [h1, h2] at hv
        have hmem_IA : j ∈ I_A ↔ ey j ∈ A := by
          simp only [I_A, Finset.mem_map, Equiv.coe_toEmbedding]
          refine ⟨fun ⟨u, hu, h⟩ => ?_, fun h => ⟨ey j, h, Equiv.symm_apply_apply _ _⟩⟩
          have : ey j = u := by rw [← h, Equiv.apply_symm_apply]
          exact this ▸ hu
        rw [hmem_IA]
        by_cases hj : j ∈ I <;> by_cases ha : ey j ∈ A <;> simp [hj, ha] at hv ⊢
      refine ⟨hI, ?_⟩
      ext u
      let j := ey.symm u
      have hv := congrArg (fun g : X →₀ ℕ => g (ez j).1) heq
      simp only [Finsupp.add_apply, subsetMonomial_apply, Finset.mem_image, Finset.mem_map,
        Function.Embedding.coe_subtype] at hv
      have hnot1 : ¬ ∃ j' ∈ I, (ey j').1 = (ez j).1 := by
        rintro ⟨j', _, h⟩
        have hf1 := (ey j').2; have hf2 := (ez j).2
        rw [h] at hf1; rw [hf1] at hf2; exact Bool.noConfusion hf2
      have hnot2 : ¬ ∃ v ∈ A, v.1 = (ez j).1 := by
        rintro ⟨v, _, h⟩
        have hf1 := v.2; have hf2 := (ez j).2
        rw [h] at hf1; rw [hf1] at hf2; exact Bool.noConfusion hf2
      simp only [hnot1, hnot2, ↓reduceIte, zero_add] at hv
      have h1 : (∃ j' ∈ Iᶜ, (ez j').1 = (ez j).1) ↔ j ∈ Iᶜ :=
        ⟨fun ⟨j', hj', h⟩ => ez.injective (Subtype.ext h) ▸ hj', fun hj => ⟨j, hj, rfl⟩⟩
      have h2 : (∃ w ∈ φ B, w.1 = (ez j).1) ↔ ez j ∈ φ B :=
        ⟨fun ⟨w, hw, h⟩ => Subtype.ext h ▸ hw, fun h => ⟨ez j, h, rfl⟩⟩
      simp only [h1, h2] at hv
      have h1' : j ∈ Iᶜ ↔ u ∉ A := by
        rw [hI, Finset.mem_compl]
        simp only [I_A, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · intro h hu; exact h ⟨u, hu, rfl⟩
        · rintro h ⟨v, hv, heqv⟩; exact h (ey.symm.injective heqv ▸ hv)
      have h2' : ez j ∈ φ B ↔ u ∉ B := by
        simp [φ, pairComplEquiv, j]
      simp only [h1', h2'] at hv
      by_cases huA : u ∈ A <;> by_cases huB : u ∈ B <;> simp [huA, huB] at hv ⊢
    · rintro ⟨rfl, rfl⟩
      ext x
      simp only [Finsupp.add_apply, subsetMonomial_apply, Finset.mem_image, Finset.mem_map,
        Function.Embedding.coe_subtype]
      by_cases hfx : f x = true
      · let u : {y : X // f y = true} := ⟨x, hfx⟩
        have hnot1 : ¬ ∃ j ∈ I_Aᶜ, (ez j).1 = x := by
          rintro ⟨j, _, rfl⟩; have := (ez j).2; rw [hfx] at this; exact Bool.noConfusion this
        have hnot2 : ¬ ∃ w ∈ φ A, w.1 = x := by
          rintro ⟨w, _, rfl⟩; have := w.2; rw [hfx] at this; exact Bool.noConfusion this
        simp only [hnot1, hnot2, ↓reduceIte, add_zero]
        have h1 : (∃ j ∈ I_A, (ey j).1 = x) ↔ u ∈ A := by
          simp only [I_A, Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨j, ⟨v, hv, rfl⟩, h⟩
            have : v = u := Subtype.ext (by simpa [u] using h)
            exact this ▸ hv
          · intro hu; exact ⟨ey.symm u, ⟨u, hu, rfl⟩, by simp [u]⟩
        have h2 : (∃ v ∈ A, v.1 = x) ↔ u ∈ A :=
          ⟨fun ⟨v, hv, h⟩ => (Subtype.ext h : v = u) ▸ hv, fun hu => ⟨u, hu, rfl⟩⟩
        simp only [h1, h2]
      · have hfx' : f x = false := Bool.eq_false_iff.mpr hfx
        let w : {y : X // f y = false} := ⟨x, hfx'⟩
        have hnot1 : ¬ ∃ j ∈ I_A, (ey j).1 = x := by
          rintro ⟨j, _, rfl⟩; have := (ey j).2; rw [hfx'] at this; exact Bool.noConfusion this
        have hnot2 : ¬ ∃ v ∈ A, v.1 = x := by
          rintro ⟨v, _, rfl⟩; have := v.2; rw [hfx'] at this; exact Bool.noConfusion this
        simp only [hnot1, hnot2, ↓reduceIte, zero_add]
        have h1 : (∃ j ∈ I_Aᶜ, (ez j).1 = x) ↔ ey (ez.symm w) ∉ A := by
          simp only [Finset.mem_compl, I_A, Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨j, hj, h⟩ hmem
            have hjeq : j = ez.symm w := ez.injective (Subtype.ext (by simpa [w] using h))
            exact hj ⟨ey (ez.symm w), hmem, by simp [hjeq]⟩
          · intro hnot
            refine ⟨ez.symm w, ?_, by simp [w]⟩
            rintro ⟨v, hv, hveq⟩
            have : v = ey (ez.symm w) := by rw [← hveq, Equiv.apply_symm_apply]
            exact hnot (this ▸ hv)
        have h2 : (∃ w' ∈ φ A, w'.1 = x) ↔ ey (ez.symm w) ∉ A := by
          constructor
          · rintro ⟨w', hw', h⟩
            have : w' = w := Subtype.ext h
            rw [this] at hw'
            exact (Finset.mem_filter.mp hw').2
          · intro hnot
            exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩, rfl⟩
        simp only [h1, h2]
  rw [Finset.sum_congr rfl fun I _ => if_congr (hiff I) rfl rfl]
  by_cases hAB : A = B
  · simp [hAB]
  · simp [hAB]

/-- A square matrix over a field with nonzero determinant has full rank equal to its dimension. -/
private theorem rank_eq_card_of_det_ne_zero {α β F : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [Field F] (M : Matrix α β F) (e : α ≃ β)
    (hdet : (M.submatrix id e).det ≠ 0) :
    M.rank = Fintype.card α := by
  have hsub_rank : (M.submatrix id e).rank = Fintype.card α := by
    have hmul := Matrix.rank_mul_eq_left_of_det_ne_zero (M.submatrix id e) (1 : Matrix α α F) hdet
    rw [Matrix.one_mul, Matrix.rank_one] at hmul
    exact hmul
  have heq : (M.submatrix id e).rank = M.rank := Matrix.rank_submatrix M (Equiv.refl α) e
  omega

end Functoriality

/-! ### 2. Universal `0/1` Construction from a `1`-Balanced-Chain Set System (Theorem 24) -/

section Theorem24

/-- Core universal construction: given an even-sized `X` and a `1`-balanced-chain set system `𝒳`,
build the universal mlABP `A_ℤ` over `R_ℤ = ℤ[Fin |X| × X]` of size `≤ |𝒳|`, with `0/1` joint
coefficients, multilinear in `X`, and full-rank determinant over `F[Fin |X| × X]` for every field
`F` and balanced partition `f`. -/
private theorem exists_universal_one_balanced_abp {X : Type*} [Fintype X] [DecidableEq X]
    (heven : Even (Fintype.card X)) {𝒳 : Finset (Finset X)} (h𝒳 : IsBalancedChain 1 𝒳) :
    ∃ (A : MlABP X (MvPolynomial (Fin (Fintype.card X) × X) ℤ)),
      A.size ≤ 𝒳.card ∧
      IsMultilinear A.eval ∧
      (∀ m, ((MvPolynomial.sumAlgEquiv ℤ X (Fin (Fintype.card X) × X)).symm A.eval).coeff m = 0 ∨
            ((MvPolynomial.sumAlgEquiv ℤ X (Fin (Fintype.card X) × X)).symm A.eval).coeff m = 1) ∧
      ∀ (F : Type*) [Field F] (f : X → Bool), IsBalanced f →
        ∃ e : Finset {x : X // f x = true} ≃ Finset {x : X // f x = false},
          ((coeffMatrix f (MvPolynomial.map
              (MvPolynomial.map (Int.castRingHom F)) A.eval)).submatrix id e).det ≠ 0 := by
  classical
  set n := Fintype.card X
  let V : Finset (Finset X) := 𝒳.filter fun S => Even S.card
  -- `∅` and `univ` belong to `V` (witnessed by any balanced partition).
  obtain ⟨f₀, hf₀⟩ := balancedPartitions_nonempty_of_even heven
  obtain ⟨C₀, hC₀, _⟩ := isBalancedChain_iff.mp h𝒳 f₀ (mem_balancedPartitions.mp hf₀)
  have hempty_V : (∅ : Finset X) ∈ V :=
    Finset.mem_filter.mpr ⟨hC₀.zero_eq_empty ▸ hC₀.1 0, by simp⟩
  have huniv_V : (Finset.univ : Finset X) ∈ V :=
    Finset.mem_filter.mpr ⟨hC₀.last_eq_univ ▸ hC₀.1 (Fin.last n), by simpa [n] using heven⟩
  let s : ℕ := V.card
  have hs_le : s ≤ 𝒳.card := Finset.card_le_card (Finset.filter_subset _ _)
  let eV : Fin s ≃ V := (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm
  let srcV : Fin s := eV.symm ⟨∅, hempty_V⟩
  let snkV : Fin s := eV.symm ⟨Finset.univ, huniv_V⟩
  have heV_src : (eV srcV).1 = ∅ := by simp [srcV]
  have heV_snk : (eV snkV).1 = Finset.univ := by simp [snkV]
  let edgeV : Fin s → Fin s → Bool := fun u v =>
    decide ((eV u).1 ⊆ (eV v).1 ∧ (eV v).1.card = (eV u).1.card + 2)
  have hedgeV_iff : ∀ u v, edgeV u v = true ↔
      (eV u).1 ⊆ (eV v).1 ∧ (eV v).1.card = (eV u).1.card + 2 := fun u v => by
    simp [edgeV]
  have hacyc : ∀ v, ¬ Relation.TransGen (fun a b => edgeV a b = true) v v := by
    have hlt : ∀ a b, Relation.TransGen (fun u v => edgeV u v = true) a b →
        (eV a).1.card < (eV b).1.card := by
      intro a b h
      induction h with
      | single hab => have := (hedgeV_iff _ _).mp hab; omega
      | tail _ hbc ih => have := (hedgeV_iff _ _).mp hbc; omega
    intro v hv
    have := hlt v v hv
    omega
  let Rℤ := MvPolynomial (Fin n × X) ℤ
  let wtV (u v : Fin s) : Rℤ :=
    if h : (eV u).1 ⊆ (eV v).1 ∧ (eV v).1.card = (eV u).1.card + 2 then
      let iu : Fin n := ⟨(eV u).1.card, by
        have := Finset.card_le_univ (eV v).1; omega⟩
      ∏ y ∈ (eV v).1 \ (eV u).1, MvPolynomial.X (iu, y)
    else 0
  let labelV (u v : Fin s) : AffineLinear X Rℤ :=
    { const := 0
      coeff := fun x =>
        if edgeV u v = true ∧ x ∈ (eV v).1 \ (eV u).1 then wtV u v else 0 }
  have hml : ∀ (p : List (Fin s)), IsDagPath edgeV p →
      ∀ (i j : ℕ) (hi : i + 1 < p.length) (hj : j + 1 < p.length),
        i ≠ j → ∀ x : X, (labelV p[i] p[i + 1]).coeff x ≠ 0 →
          (labelV p[j] p[j + 1]).coeff x = 0 := by
    -- Along any DAG path `p`, vertex sets increase monotonically: `p[a] ⊆ p[b]` for `a ≤ b`.
    have hpath_sub : ∀ (p : List (Fin s)), IsDagPath edgeV p →
        ∀ a b : ℕ, (ha : a < p.length) → (hb : b < p.length) → a ≤ b →
          (eV p[a]).1 ⊆ (eV p[b]).1 := by
      intro p hp a b ha hb hab
      have haux : ∀ d : ℕ, ∀ b : ℕ, (hb : b < p.length) → b - a = d → a ≤ b →
          (eV p[a]).1 ⊆ (eV p[b]).1 := by
        intro d; induction d with
        | zero =>
          intro b hb hd hab; have hab_eq : b = a := by omega
          subst hab_eq; exact Subset.rfl
        | succ d ih =>
          intro b hb hd hab
          have hb1 : b - 1 < p.length := by omega
          have hedge := (hedgeV_iff _ _).mp (hp.2 (b - 1) (by omega))
          have hbe : b - 1 + 1 = b := by omega
          rw [show p[b - 1 + 1]'(by omega) = p[b] from by congr 1] at hedge
          exact (ih (b - 1) hb1 (by omega) (by omega)).trans hedge.1
      exact haux (b - a) b hb rfl hab
    intro p hp i j hi hj hij x hxi
    have hx_diff : x ∈ (eV p[i + 1]).1 \ (eV p[i]).1 := by
      by_contra hnot
      exact hxi (by simp [labelV, hnot])
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hsub : (eV p[i + 1]).1 ⊆ (eV p[j]).1 :=
        hpath_sub p hp (i + 1) j hi (by omega) (by omega)
      have hxj : x ∈ (eV p[j]).1 := hsub (Finset.mem_sdiff.mp hx_diff).1
      have hnot : x ∉ (eV p[j + 1]).1 \ (eV p[j]).1 := fun h => (Finset.mem_sdiff.mp h).2 hxj
      simp [labelV, hnot]
    · have hsub : (eV p[j + 1]).1 ⊆ (eV p[i]).1 :=
        hpath_sub p hp (j + 1) i hj (by omega) (by omega)
      have hnot : x ∉ (eV p[j + 1]).1 \ (eV p[j]).1 := fun h =>
        (Finset.mem_sdiff.mp hx_diff).2 (hsub (Finset.mem_sdiff.mp h).1)
      simp [labelV, hnot]
  let A : MlABP X Rℤ :=
    { size := s
      src := srcV
      snk := snkV
      edge := edgeV
      acyclic := hacyc
      label := labelV
      syntactic_multilinear := hml }
  -- Step 1: Joint support, multilinearity, and 0/1 coefficient invariant by WF induction on `v`.
  have hinv : ∀ v : Fin s,
      (∀ mX mW, ((A.evalFromTo srcV v).coeff mX).coeff mW ≠ 0 →
        (∀ x, mX x ≤ 1) ∧
        (∀ x, mX x ≠ 0 → x ∈ (eV v).1) ∧
        (∀ t : Fin n × X, mW t ≠ 0 → t.1.val < (eV v).1.card)) ∧
      (∀ mX mW, ((A.evalFromTo srcV v).coeff mX).coeff mW = 0 ∨
        ((A.evalFromTo srcV v).coeff mX).coeff mW = 1) := by
    intro v
    induction v using A.wf_edge.induction with
    | h v ih =>
      by_cases hv : v = srcV
      · subst hv
        have hno_in : ∀ w : Fin s, A.edge w srcV = false := by
          intro w
          by_contra hne
          have htrue : A.edge w srcV = true := Bool.eq_true_of_not_eq_false hne
          have := (hedgeV_iff w srcV).mp htrue
          rw [heV_src, Finset.card_empty] at this
          omega
        have heval_src : A.evalFromTo srcV srcV = 1 := by
          rw [A.evalFromTo_eq]
          simp [hno_in]
        rw [heval_src]
        refine ⟨fun mX mW hne => ?_, fun mX mW => ?_⟩
        · have hmX0 : mX = 0 := by
            by_contra h
            simp only [MvPolynomial.coeff_one, Ne.symm h, ↓reduceIte] at hne
            simp at hne
          subst hmX0
          simp only [MvPolynomial.coeff_one, ↓reduceIte] at hne
          have hmW0 : mW = 0 := by
            by_contra h
            simp only [Ne.symm h, ↓reduceIte] at hne
            exact hne rfl
          subst hmW0
          exact ⟨fun _ => by simp, fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
        · by_cases hmX : 0 = mX
          · subst hmX; simp only [MvPolynomial.coeff_one, ↓reduceIte]
            split_ifs <;> simp
          · simp only [MvPolynomial.coeff_one, hmX, ↓reduceIte]; simp
      · have hne_src : srcV ≠ v := Ne.symm hv
        have hev_v : Even (eV v).1.card := (Finset.mem_filter.mp (eV v).2).2
        have hv_ne_empty : (eV v).1 ≠ ∅ :=
          fun h0 => hv (eV.injective (Subtype.ext (h0.trans heV_src.symm)))
        have hv_card2 : 2 ≤ (eV v).1.card := by
          obtain ⟨q, hq⟩ := hev_v
          have hpos : 0 < (eV v).1.card :=
            Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hv_ne_empty)
          omega
        -- Helper for computing `((P * (label u v).toMvPolynomial).coeff mX).coeff mW`.
        have hterm_coeff : ∀ (u : Fin s) (huv : A.edge u v = true) (mX : X →₀ ℕ)
            (mW : Fin n × X →₀ ℕ),
            let iu : Fin n := ⟨(eV u).1.card, by
              have := (hedgeV_iff u v).mp huv; have := Finset.card_le_univ (eV v).1; omega⟩
            let dW : Fin n × X →₀ ℕ :=
              ∑ y ∈ (eV v).1 \ (eV u).1, Finsupp.single (iu, y) 1
            ((A.evalFromTo srcV u * (A.label u v).toMvPolynomial).coeff mX).coeff mW =
              ∑ x ∈ (eV v).1 \ (eV u).1,
                if mX x ≠ 0 ∧ dW ≤ mW then
                  ((A.evalFromTo srcV u).coeff (mX - Finsupp.single x (1 : ℕ))).coeff (mW - dW)
                else 0 := by
          intro u huv mX mW iu dW
          have hcond := (hedgeV_iff u v).mp huv
          have hwt_mon : wtV u v = MvPolynomial.monomial dW (1 : ℤ) := by
            simp only [wtV, hcond, and_self, ↓reduceDIte]
            have hprod_mon : ∀ S : Finset X,
                ∏ y ∈ S, (MvPolynomial.X (iu, y) : Rℤ) =
                  MvPolynomial.monomial (∑ y ∈ S, Finsupp.single (iu, y) 1) (1 : ℤ) := by
              intro S
              induction S using Finset.induction_on with
              | empty => simp
              | @insert a s ha ih =>
                rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
                  MvPolynomial.monomial_mul_monomial, one_mul]
            exact hprod_mon ((eV v).1 \ (eV u).1)
          have hlab_eq : (A.label u v).toMvPolynomial =
              ∑ x ∈ (eV v).1 \ (eV u).1, MvPolynomial.C (wtV u v) * MvPolynomial.X x := by
            simp only [AffineLinear.toMvPolynomial_eq, A, labelV, map_zero, zero_add]
            have hfilt : (Finset.univ.filter fun x : X => x ∈ (eV v).1 \ (eV u).1) =
                (eV v).1 \ (eV u).1 := by ext x; simp
            have huv' : edgeV u v = true := huv
            calc ∑ x : X, MvPolynomial.C (if edgeV u v = true ∧ x ∈ (eV v).1 \ (eV u).1
                    then wtV u v else 0) * MvPolynomial.X x
                = ∑ x : X, if x ∈ (eV v).1 \ (eV u).1 then
                    MvPolynomial.C (wtV u v) * MvPolynomial.X x else 0 := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  by_cases hx : x ∈ (eV v).1 \ (eV u).1 <;> simp [huv', hx]
              _ = ∑ x ∈ Finset.univ.filter (fun x : X => x ∈ (eV v).1 \ (eV u).1),
                    MvPolynomial.C (wtV u v) * MvPolynomial.X x := by rw [← Finset.sum_filter]
              _ = _ := by rw [hfilt]
          rw [hlab_eq, Finset.mul_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hmul_c :
              (A.evalFromTo srcV u * (MvPolynomial.C (wtV u v) * MvPolynomial.X x)).coeff mX =
              wtV u v * (A.evalFromTo srcV u * MvPolynomial.X x).coeff mX := by
            rw [show A.evalFromTo srcV u * (MvPolynomial.C (wtV u v) * MvPolynomial.X x) =
                MvPolynomial.C (wtV u v) * (A.evalFromTo srcV u * MvPolynomial.X x) by ring,
              MvPolynomial.coeff_C_mul]
          rw [hmul_c, hwt_mon]
          have hmon_mul : ∀ Q : Rℤ,
              (MvPolynomial.monomial dW (1 : ℤ) * Q).coeff mW =
                if dW ≤ mW then Q.coeff (mW - dW) else 0 := by
            intro Q
            conv_lhs => rw [Q.as_sum]
            rw [Finset.mul_sum, MvPolynomial.coeff_sum]
            simp only [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
            by_cases hle : dW ≤ mW
            · simp only [hle, ↓reduceIte]
              have hiff : ∀ d ∈ Q.support, dW + d = mW ↔ d = mW - dW := fun d _ => by
                constructor
                · intro h; ext t
                  have ht := congrArg (fun g : Fin n × X →₀ ℕ => g t) h
                  simp only [Finsupp.add_apply] at ht
                  simp only [Finsupp.tsub_apply]; omega
                · intro h; subst h; ext t
                  simp only [Finsupp.add_apply, Finsupp.tsub_apply]
                  have ht : dW t ≤ mW t := hle t
                  omega
              rw [Finset.sum_congr rfl fun d hd => if_congr (hiff d hd) rfl rfl]
              by_cases hm : mW - dW ∈ Q.support
              · rw [Finset.sum_ite_eq']; simp [hm]
              · rw [Finset.sum_ite_eq']; simp [hm, MvPolynomial.notMem_support_iff.mp hm]
            · simp only [hle, ↓reduceIte]
              refine Finset.sum_eq_zero fun d _ => ?_
              simp only [ite_eq_right_iff]
              intro heq; exfalso; apply hle; intro t
              have ht := congrArg (fun g : Fin n × X →₀ ℕ => g t) heq
              simp only [Finsupp.add_apply] at ht; omega
          rw [hmon_mul]
          by_cases hle : dW ≤ mW
          · simp only [hle, and_true, ↓reduceIte]
            by_cases hmx : mX x = 0
            · have h0 : (A.evalFromTo srcV u * MvPolynomial.X x).coeff mX = 0 := by
                rw [mul_comm, MvPolynomial.coeff_X_mul']
                simp [hmx]
              simp [hmx, h0]
            · have hX : (A.evalFromTo srcV u * MvPolynomial.X x).coeff mX =
                  (A.evalFromTo srcV u).coeff (mX - Finsupp.single x (1 : ℕ)) := by
                rw [mul_comm, MvPolynomial.coeff_X_mul']
                simp [Finsupp.mem_support_iff.mpr hmx]
              simp [hmx, hX]
          · simp [hle]
        have heval_v : ((A.evalFromTo srcV v).coeff ·) = fun mX =>
            ∑ u : Fin s, if A.edge u v = true then
              (A.evalFromTo srcV u * (A.label u v).toMvPolynomial).coeff mX else 0 := by
          funext mX
          rw [A.evalFromTo_eq]
          simp only [hne_src, ↓reduceIte, zero_add, MvPolynomial.coeff_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          split_ifs <;> simp
        -- Show every nonzero summand `(u, x)` recovers `u` and `x` uniquely from `(mX, mW)`!
        have hterm_nz : ∀ (u : Fin s) (huv : A.edge u v = true) (x : X)
            (hx : x ∈ (eV v).1 \ (eV u).1) (mX : X →₀ ℕ) (mW : Fin n × X →₀ ℕ),
            let iu : Fin n := ⟨(eV u).1.card, by
              have := (hedgeV_iff u v).mp huv; have := Finset.card_le_univ (eV v).1; omega⟩
            let dW : Fin n × X →₀ ℕ :=
              ∑ y ∈ (eV v).1 \ (eV u).1, Finsupp.single (iu, y) 1
            mX x ≠ 0 → dW ≤ mW →
            ((A.evalFromTo srcV u).coeff (mX - Finsupp.single x (1 : ℕ))).coeff (mW - dW) ≠ 0 →
            ((∀ z, mX z ≤ 1) ∧
             (∀ z, mX z ≠ 0 → z ∈ (eV v).1) ∧
             (∀ t : Fin n × X, mW t ≠ 0 → t.1.val < (eV v).1.card)) ∧
            (∀ y : X, y ∈ (eV v).1 \ (eV u).1 ↔ mW (iu, y) ≠ 0) ∧
            (∀ y ∈ (eV v).1 \ (eV u).1, y = x ↔ mX y ≠ 0) := by
          intro u huv x hx mX mW iu dW hmx hdW hnz
          have hcond := (hedgeV_iff u v).mp huv
          have ⟨hihu_1, hihu_2, hihu_3⟩ :=
            (ih u huv).1 (mX - Finsupp.single x (1 : ℕ)) (mW - dW) hnz
          have hx_not_u : x ∉ (eV u).1 := (Finset.mem_sdiff.mp hx).2
          have hmX_x1 : mX x = 1 := by
            have h0 : (mX - Finsupp.single x (1 : ℕ)) x = 0 := by
              by_contra h; exact hx_not_u (hihu_2 x h)
            simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at h0
            omega
          have hdW_apply : ∀ t : Fin n × X, dW t =
              if t.1 = iu ∧ t.2 ∈ (eV v).1 \ (eV u).1 then 1 else 0 := by
            intro t
            have hsum_apply : ∀ (T : Finset X),
                (∑ y ∈ T, (Finsupp.single (iu, y) 1 : Fin n × X →₀ ℕ)) t =
                  ∑ y ∈ T, if (iu, y) = t then 1 else 0 := by
              intro T
              induction T using Finset.induction_on with
              | empty => simp
              | @insert a s ha ih =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply,
                  Finsupp.single_apply, ih]
            change (∑ y ∈ (eV v).1 \ (eV u).1, (Finsupp.single (iu, y) 1 : Fin n × X →₀ ℕ)) t = _
            rw [hsum_apply]
            by_cases ht1 : t.1 = iu
            · by_cases ht2 : t.2 ∈ (eV v).1 \ (eV u).1
              · simp only [ht1, ht2, and_self, ↓reduceIte]
                rw [Finset.sum_eq_single t.2]
                · have : (iu, t.2) = t := Prod.ext ht1.symm rfl
                  simp [this]
                · intro y _ hne
                  simp only [ite_eq_right_iff]
                  intro h; exfalso; exact hne (congrArg Prod.snd h)
                · intro h; exact absurd ht2 h
              · simp only [ht1, ht2, and_false, ↓reduceIte]
                refine Finset.sum_eq_zero fun y hy => ?_
                simp only [ite_eq_right_iff]
                intro h; exfalso; exact ht2 ((congrArg Prod.snd h) ▸ hy)
            · simp only [ht1, false_and, ↓reduceIte]
              refine Finset.sum_eq_zero fun y _ => ?_
              simp only [ite_eq_right_iff]
              intro h; exfalso; exact ht1 (congrArg Prod.fst h).symm
          refine ⟨⟨fun z => ?_, fun z hz => ?_, fun t ht => ?_⟩, fun y => ?_, fun y hy => ?_⟩
          · by_cases hzx : z = x
            · rw [hzx, hmX_x1]
            · have := hihu_1 z
              simp only [Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm hzx, ↓reduceIte,
                Nat.sub_zero] at this
              exact this
          · by_cases hzx : z = x
            · rw [hzx]; exact (Finset.mem_sdiff.mp hx).1
            · have : (mX - Finsupp.single x (1 : ℕ)) z ≠ 0 := by
                simp only [Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm hzx, ↓reduceIte,
                  Nat.sub_zero]
                exact hz
              exact hcond.1 (hihu_2 z this)
          · by_cases hdt : dW t = 0
            · have : (mW - dW) t ≠ 0 := by simp [Finsupp.tsub_apply, hdt, ht]
              have := hihu_3 t this
              omega
            · rw [hdW_apply] at hdt
              split_ifs at hdt with h1
              · have : t.1.val = (eV u).1.card := congrArg Fin.val h1.1
                omega
              · exact absurd rfl hdt
          · have hsub0 : (mW - dW) (iu, y) = 0 := by
              by_contra h
              have := hihu_3 (iu, y) h
              dsimp only [iu] at this; omega
            have hle_t : dW (iu, y) ≤ mW (iu, y) := hdW (iu, y)
            have heq_t : mW (iu, y) = dW (iu, y) := by
              simp only [Finsupp.tsub_apply] at hsub0; omega
            rw [heq_t, hdW_apply]
            simp
          · constructor
            · rintro rfl; exact hmx
            · intro hmy
              by_contra hne
              have : (mX - Finsupp.single x (1 : ℕ)) y ≠ 0 := by
                simp only [Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm hne, ↓reduceIte,
                  Nat.sub_zero]
                exact hmy
              exact (Finset.mem_sdiff.mp hy).2 (hihu_2 y this)
        -- Now prove both parts of the invariant for `v`.
        have hexpand : ∀ mX mW, ((A.evalFromTo srcV v).coeff mX).coeff mW =
            ∑ u : Fin s, if huv : A.edge u v = true then
              ∑ x ∈ (eV v).1 \ (eV u).1,
                let iu : Fin n := ⟨(eV u).1.card, by
                  have := (hedgeV_iff u v).mp huv; have := Finset.card_le_univ (eV v).1; omega⟩
                let dW : Fin n × X →₀ ℕ :=
                  ∑ y ∈ (eV v).1 \ (eV u).1, Finsupp.single (iu, y) 1
                if mX x ≠ 0 ∧ dW ≤ mW then
                  ((A.evalFromTo srcV u).coeff (mX - Finsupp.single x (1 : ℕ))).coeff (mW - dW)
                else 0
            else 0 := by
          intro mX mW
          rw [congrFun heval_v mX, MvPolynomial.coeff_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases huv : A.edge u v = true
          · simp only [huv, ↓reduceIte, ↓reduceDIte]
            exact hterm_coeff u huv mX mW
          · simp [huv]
        refine ⟨fun mX mW hne => ?_, fun mX mW => ?_⟩
        · rw [hexpand] at hne
          obtain ⟨u, _, hu_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          by_cases huv : A.edge u v = true
          · simp only [huv, ↓reduceDIte] at hu_nz
            obtain ⟨x, hx, hx_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu_nz
            split_ifs at hx_nz with hcond
            · exact (hterm_nz u huv x hx mX mW hcond.1 hcond.2 hx_nz).1
            · exact absurd rfl hx_nz
          · simp [huv] at hu_nz
        · by_cases hzero : ((A.evalFromTo srcV v).coeff mX).coeff mW = 0
          · exact Or.inl hzero
          · right
            rw [hexpand] at hzero ⊢
            obtain ⟨u₀, _, hu₀_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hzero
            have huv₀ : A.edge u₀ v = true := by
              by_contra h; simp [h] at hu₀_nz
            simp only [huv₀, ↓reduceDIte] at hu₀_nz
            obtain ⟨x₀, hx₀, hx₀_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu₀_nz
            split_ifs at hx₀_nz with hcond₀
            · have huniq₀ := hterm_nz u₀ huv₀ x₀ hx₀ mX mW hcond₀.1 hcond₀.2 hx₀_nz
              -- Every other `u ≠ u₀` contributes `0`, and within `u₀` every `x ≠ x₀` gives `0`.
              rw [Finset.sum_eq_single u₀]
              · simp only [huv₀, ↓reduceDIte]
                rw [Finset.sum_eq_single x₀]
                · split_ifs
                  rcases (ih u₀ huv₀).2 _ _ with h0 | h1
                  · exact absurd h0 hx₀_nz
                  · exact h1
                · intro x hx hne
                  split_ifs with hc
                  · by_contra hnz
                    have := (hterm_nz u₀ huv₀ x hx mX mW hc.1 hc.2 hnz).2.2 x₀ hx₀
                    exact hne ((this.mpr hcond₀.1).symm)
                  · rfl
                · intro h; exact absurd hx₀ h
              · intro u _ hne
                by_cases huv : A.edge u v = true
                · simp only [huv, ↓reduceDIte]
                  refine Finset.sum_eq_zero fun x hx => ?_
                  split_ifs with hc
                  · by_contra hnz
                    have hu_info := hterm_nz u huv x hx mX mW hc.1 hc.2 hnz
                    have hc1 := (hedgeV_iff u v).mp huv
                    have hc0 := (hedgeV_iff u₀ v).mp huv₀
                    have hiu_eq : (⟨(eV u).1.card, by
                        have := Finset.card_le_univ (eV v).1; omega⟩ : Fin n) =
                        ⟨(eV u₀).1.card, by have := Finset.card_le_univ (eV v).1; omega⟩ :=
                      Fin.ext (by dsimp only; omega)
                    have hdiff_eq : (eV v).1 \ (eV u).1 = (eV v).1 \ (eV u₀).1 := by
                      ext y
                      rw [hu_info.2.1 y, hiu_eq, ← huniq₀.2.1 y]
                    have hev_eq : (eV u).1 = (eV u₀).1 := by
                      rw [← Finset.sdiff_sdiff_eq_self hc1.1, hdiff_eq,
                        Finset.sdiff_sdiff_eq_self hc0.1]
                    exact hne (eV.injective (Subtype.ext hev_eq))
                  · rfl
                · simp [huv]
              · intro h; exact absurd (Finset.mem_univ u₀) h
            · exact absurd rfl hx₀_nz
  -- Assemble the 4 required properties of `A`.
  refine ⟨A, hs_le, ?_, ?_, ?_⟩
  · -- `IsMultilinear A.eval`.
    intro x
    rw [MvPolynomial.degreeOf_le_iff]
    intro mX hmX
    rw [MvPolynomial.mem_support_iff] at hmX
    have hex : ∃ mW, (A.eval.coeff mX).coeff mW ≠ 0 := by
      by_contra hall; push Not at hall
      exact hmX (MvPolynomial.ext _ _ fun mW => by rw [hall mW]; simp)
    obtain ⟨mW, hmW⟩ := hex
    exact ((hinv snkV).1 mX mW hmW).1 x
  · -- `0/1` coefficients of `(sumAlgEquiv ℤ).symm A.eval`.
    intro m
    rw [coeff_sumAlgEquiv_symm]
    exact (hinv snkV).2 _ _
  · -- Nonzero determinant over `F[Fin n × X]` for every field `F` and balanced `f`.
    intro F _ f hf
    obtain ⟨C, hC, hCbal⟩ := isBalancedChain_iff.mp h𝒳 f hf
    obtain ⟨m, hm_eq⟩ := heven
    have hn_eq : n = 2 * m := by omega
    -- Even layers `S r = C (2 * r)` lie in `V` and have `partSum f (S r) = 0`.
    let S : Fin (m + 1) → Finset X := fun r => C ⟨2 * r.val, by simp; omega⟩
    have hS_card : ∀ r : Fin (m + 1), (S r).card = 2 * r.val := fun r => hC.2.1 _
    have hS_V : ∀ r : Fin (m + 1), S r ∈ V := fun r =>
      Finset.mem_filter.mpr ⟨hC.1 _, ⟨r.val, by rw [hS_card r]; omega⟩⟩
    have hS_ps : ∀ r : Fin (m + 1), partSum f (S r) = 0 := by
      intro r
      have hbal : (partSum f (S r)).natAbs ≤ 1 := hCbal ⟨2 * r.val, by simp; omega⟩
      have hps := partSum_eq_two_mul_filter_sub_card f (S r)
      rw [hS_card r] at hps
      omega
    -- Each step `S (r + 1) \ S r` has size 2 and `partSum = 0`, so it contains unique `y r, z r`.
    have hstep_pair : ∀ r : Fin m,
        ∃ y z : X, f y = true ∧ f z = false ∧ S r.succ \ S r.castSucc = {y, z} := by
      intro r
      have hsub : S r.castSucc ⊆ S r.succ :=
        hC.2.2 _ _ (by change 2 * r.val ≤ 2 * (r.val + 1); omega)
      have hcard2 : (S r.succ \ S r.castSucc).card = 2 := by
        rw [Finset.card_sdiff_of_subset hsub, hS_card, hS_card]; simp; omega
      have hps_diff : partSum f (S r.succ \ S r.castSucc) = 0 := by
        have hun : S r.castSucc ∪ (S r.succ \ S r.castSucc) = S r.succ :=
          Finset.union_sdiff_of_subset hsub
        have h := partSum_union (f := f) (S := S r.castSucc) (T := S r.succ \ S r.castSucc)
          Finset.disjoint_sdiff
        rw [hun, hS_ps, hS_ps] at h; omega
      have hpt := partSum_eq_two_mul_filter_sub_card f (S r.succ \ S r.castSucc)
      rw [hps_diff, hcard2] at hpt
      have hcT : ((S r.succ \ S r.castSucc).filter fun x => f x = true).card = 1 := by omega
      have hcF : ((S r.succ \ S r.castSucc).filter fun x => f x = false).card = 1 := by
        have hsum := Finset.card_filter_add_card_filter_not
          (s := S r.succ \ S r.castSucc) (p := fun x => f x = true)
        have hne : ((S r.succ \ S r.castSucc).filter fun x => ¬ f x = true) =
            ((S r.succ \ S r.castSucc).filter fun x => f x = false) := by ext; simp
        rw [hne, hcT, hcard2] at hsum; omega
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcT
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcF
      have hy_mem := Finset.mem_filter.mp (hy ▸ Finset.mem_singleton_self y)
      have hz_mem := Finset.mem_filter.mp (hz ▸ Finset.mem_singleton_self z)
      refine ⟨y, z, hy_mem.2, hz_mem.2, ?_⟩
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        cases hfx : f x
        · right
          have : x ∈ (S r.succ \ S r.castSucc).filter (fun w => f w = false) :=
            Finset.mem_filter.mpr ⟨hx, hfx⟩
          rw [hz, Finset.mem_singleton] at this; exact this
        · left
          have : x ∈ (S r.succ \ S r.castSucc).filter (fun w => f w = true) :=
            Finset.mem_filter.mpr ⟨hx, hfx⟩
          rw [hy, Finset.mem_singleton] at this; exact this
      · rintro (rfl | rfl)
        · exact hy_mem.1
        · exact hz_mem.1
    choose y z hy_true hz_false hdiff_pair using hstep_pair
    -- `y` and `z` are injective (since `S r.succ \ S r.castSucc` are pairwise disjoint).
    have hy_inj : Function.Injective y := by
      intro r₁ r₂ heq
      by_contra hne
      have hmem : ∀ r : Fin m, y r ∈ S r.succ \ S r.castSucc := fun r => by
        rw [hdiff_pair r]; simp
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : S r₁.succ ⊆ S r₂.castSucc :=
          hC.2.2 _ _ (by change 2 * (r₁.val + 1) ≤ 2 * r₂.val; omega)
        exact (Finset.mem_sdiff.mp (hmem r₂)).2 (hsub (heq ▸ (Finset.mem_sdiff.mp (hmem r₁)).1))
      · have hsub : S r₂.succ ⊆ S r₁.castSucc :=
          hC.2.2 _ _ (by change 2 * (r₂.val + 1) ≤ 2 * r₁.val; omega)
        exact (Finset.mem_sdiff.mp (hmem r₁)).2
          (hsub (heq.symm ▸ (Finset.mem_sdiff.mp (hmem r₂)).1))
    have hz_inj : Function.Injective z := by
      intro r₁ r₂ heq
      by_contra hne
      have hmem : ∀ r : Fin m, z r ∈ S r.succ \ S r.castSucc := fun r => by
        rw [hdiff_pair r]; simp
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : S r₁.succ ⊆ S r₂.castSucc :=
          hC.2.2 _ _ (by change 2 * (r₁.val + 1) ≤ 2 * r₂.val; omega)
        exact (Finset.mem_sdiff.mp (hmem r₂)).2 (hsub (heq ▸ (Finset.mem_sdiff.mp (hmem r₁)).1))
      · have hsub : S r₂.succ ⊆ S r₁.castSucc :=
          hC.2.2 _ _ (by change 2 * (r₂.val + 1) ≤ 2 * r₁.val; omega)
        exact (Finset.mem_sdiff.mp (hmem r₁)).2
          (hsub (heq.symm ▸ (Finset.mem_sdiff.mp (hmem r₂)).1))
    have hcardT : Fintype.card {x : X // f x = true} = m := by
      rw [Fintype.card_subtype]
      have := (isBalanced_iff_card_filter f).mp hf; omega
    have hcardF : Fintype.card {x : X // f x = false} = m := by
      rw [Fintype.card_subtype]
      have := (isBalanced_iff_card_false f).mp hf; omega
    let ey : Fin m ≃ {x : X // f x = true} :=
      Equiv.ofBijective (fun r => ⟨y r, hy_true r⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun r₁ r₂ h => hy_inj (congrArg Subtype.val h), by simp [hcardT]⟩)
    let ez : Fin m ≃ {x : X // f x = false} :=
      Equiv.ofBijective (fun r => ⟨z r, hz_false r⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun r₁ r₂ h => hz_inj (congrArg Subtype.val h), by simp [hcardF]⟩)
    let φ := pairComplEquiv ey ez
    refine ⟨φ, ?_⟩
    -- Specialize `W_X` along `a : Fin n × X → F` selecting ONLY the chain `S 0 ⊂ S 1 ⊂ ... ⊂ S m`.
    let a : Fin n × X → F := fun t =>
      if h : ∃ r : Fin m, 2 * r.val = t.1.val ∧ t.2 ∈ S r.succ \ S r.castSucc then 1 else 0
    let A_F : MlABP X F := A.map ((MvPolynomial.eval a).comp (MvPolynomial.map (Int.castRingHom F)))
    -- Prove by induction on `r ≤ m` that `A_F.evalFromTo srcV v` vanishes outside `S r` and equals
    -- `∏_{j < r} (X (y j) + X (z j))` at `S r`.
    have hspec : ∀ r : Fin (m + 1), ∀ v : Fin s, (eV v).1.card = 2 * r.val →
        A_F.evalFromTo srcV v =
          if (eV v).1 = S r then
            ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.val < r.val),
              (MvPolynomial.X (y j) + MvPolynomial.X (z j))
          else 0 := by
      intro r v
      have haux : ∀ k : ℕ, ∀ hk : k < m + 1, ∀ v : Fin s, (eV v).1.card = 2 * k →
          A_F.evalFromTo srcV v =
            if (eV v).1 = S ⟨k, hk⟩ then
              ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.val < k),
                (MvPolynomial.X (y j) + MvPolynomial.X (z j))
            else 0 := by
        intro k
        induction k with
        | zero =>
          intro hk v hvcard
          have hv0 : (eV v).1 = ∅ := Finset.card_eq_zero.mp (by simpa using hvcard)
          have hS0 : S ⟨0, hk⟩ = ∅ := Finset.card_eq_zero.mp (hS_card _)
          have hv_src : v = srcV := eV.injective (Subtype.ext (hv0.trans heV_src.symm))
          subst hv_src
          have hno_in : ∀ w : Fin s, A_F.edge w srcV = false := by
            intro w; by_contra hne
            have := (hedgeV_iff w srcV).mp (Bool.eq_true_of_not_eq_false hne)
            rw [heV_src, Finset.card_empty] at this; omega
          rw [A_F.evalFromTo_eq]
          simp only [↓reduceIte, hno_in, Bool.false_eq_true, Finset.sum_const_zero,
            add_zero, hv0, hS0]
          simp
        | succ k ih =>
          intro hk v hvcard
          have hv_ne_src : srcV ≠ v := fun h => by
            rw [← h, heV_src, Finset.card_empty] at hvcard; omega
          rw [A_F.evalFromTo_eq]
          simp only [hv_ne_src, ↓reduceIte, zero_add]
          let rk : Fin m := ⟨k, by omega⟩
          let uStar : Fin s := eV.symm ⟨S rk.castSucc, hS_V rk.castSucc⟩
          have huStar_eq : (eV uStar).1 = S rk.castSucc := by simp [uStar]
          -- Only `u = uStar` can have nonzero `evalFromTo srcV u`!
          have hterm_zero : ∀ u : Fin s, u ≠ uStar →
              (if A_F.edge u v = true then
                A_F.evalFromTo srcV u * (A_F.label u v).toMvPolynomial else 0) = 0 := by
            intro u hne
            split_ifs with huv
            · have hcond := (hedgeV_iff u v).mp huv
              have hucard : (eV u).1.card = 2 * k := by omega
              have hiu := ih (by omega) u hucard
              have hne_S : (eV u).1 ≠ S ⟨k, by omega⟩ := fun h =>
                hne (eV.injective (Subtype.ext (h.trans huStar_eq.symm)))
              simp only [hiu, hne_S, ↓reduceIte, zero_mul]
            · rfl
          rw [Finset.sum_eq_single uStar (fun u _ hne => hterm_zero u hne)
            (fun h => absurd (Finset.mem_univ uStar) h)]
          -- Compute the weight of edge `(uStar, v)` under specialization `a`.
          by_cases hvS : (eV v).1 = S ⟨k + 1, hk⟩
          · simp only [hvS, ↓reduceIte]
            have huv : A_F.edge uStar v = true := by
              rw [show A_F.edge = edgeV from rfl, hedgeV_iff, huStar_eq, hvS]
              exact ⟨hC.2.2 _ _ (by change 2 * k ≤ 2 * (k + 1); omega), by
                rw [hS_card, hS_card]; simp [rk]; omega⟩
            simp only [huv, ↓reduceIte]
            have hprev := ih (by omega) uStar (by rw [huStar_eq, hS_card]; rfl)
            simp only [huStar_eq, show rk.castSucc = (⟨k, by omega⟩ : Fin (m + 1)) from rfl,
              ↓reduceIte] at hprev
            rw [hprev]
            -- Evaluate `(A_F.label uStar v).toMvPolynomial = X (y rk) + X (z rk)`.
            have hcond := (hedgeV_iff uStar v).mp huv
            have hdiff_uv : (eV v).1 \ (eV uStar).1 = {y rk, z rk} := by
              rw [hvS, huStar_eq]
              exact hdiff_pair rk
            have hwt_one :
                MvPolynomial.eval a (MvPolynomial.map (Int.castRingHom F) (wtV uStar v)) = 1 := by
              simp only [wtV, hcond, and_self, ↓reduceDIte, map_prod, MvPolynomial.map_X,
                MvPolynomial.eval_X]
              refine Finset.prod_eq_one fun x hx => ?_
              have hex : ∃ r' : Fin m, 2 * r'.val = (eV uStar).1.card ∧
                  x ∈ S r'.succ \ S r'.castSucc := by
                refine ⟨rk, ?_, ?_⟩
                · rw [huStar_eq, hS_card]; rfl
                · have hsucc : rk.succ = ⟨k + 1, hk⟩ := rfl
                  rw [hsucc, ← hvS, ← huStar_eq]; exact hx
              simp only [a, hex, ↓reduceDIte]
            have hlab_eq : (A_F.label uStar v).toMvPolynomial =
                MvPolynomial.X (y rk) + MvPolynomial.X (z rk) := by
              have hlab_map := AffineLinear.toMvPolynomial_map
                ((MvPolynomial.eval a).comp (MvPolynomial.map (Int.castRingHom F)))
                (A.label uStar v)
              change ((A.label uStar v).map _).toMvPolynomial = _
              rw [hlab_map]
              simp only [AffineLinear.toMvPolynomial_eq, A, labelV, map_zero, zero_add,
                map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
              have hfilt : (Finset.univ.filter fun x : X => x ∈ (eV v).1 \ (eV uStar).1) =
                  {y rk, z rk} := by rw [← hdiff_uv]; ext; simp
              have huv' : edgeV uStar v = true := huv
              have hsum_eq : ∑ x : X,
                    MvPolynomial.C (((MvPolynomial.eval a).comp
                      (MvPolynomial.map (Int.castRingHom F)))
                      (if edgeV uStar v = true ∧ x ∈ (eV v).1 \ (eV uStar).1
                        then wtV uStar v else 0)) *
                      MvPolynomial.X x =
                  ∑ x ∈ {y rk, z rk}, (MvPolynomial.X x : MvPolynomial X F) := by
                rw [← hfilt, Finset.sum_filter]
                refine Finset.sum_congr rfl fun x _ => ?_
                by_cases hx : x ∈ (eV v).1 \ (eV uStar).1
                · simp only [huv', hx, and_self, ↓reduceIte, RingHom.comp_apply, hwt_one, map_one,
                    one_mul]
                · simp [hx]
              rw [hsum_eq]
              have hyz_ne : y rk ≠ z rk := fun heq => by
                have h1 := hy_true rk; have h2 := hz_false rk
                rw [heq] at h1; rw [h1] at h2; exact Bool.noConfusion h2
              rw [Finset.sum_pair hyz_ne]
            rw [hlab_eq]
            have hsplit : Finset.univ.filter (fun j : Fin m => j.val < k + 1) =
                insert rk (Finset.univ.filter (fun j : Fin m => j.val < k)) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff, rk]; omega
            have hnot_rk : rk ∉ Finset.univ.filter (fun j : Fin m => j.val < k) := by simp [rk]
            rw [hsplit, Finset.prod_insert hnot_rk, mul_comm]
          · simp only [hvS, ↓reduceIte]
            split_ifs with huv
            · have hcond := (hedgeV_iff uStar v).mp huv
              -- Since `(eV v).1 ≠ S (k+1)` and `|diff| = 2`, some `x` lies outside `S(k+1) \ S k`.
              have hnot_sub : ¬ (eV v).1 \ (eV uStar).1 ⊆ S rk.succ \ S rk.castSucc := by
                intro hsub
                have hc1 : ((eV v).1 \ (eV uStar).1).card = 2 := by
                  rw [Finset.card_sdiff_of_subset hcond.1]; omega
                have hc2 : (S rk.succ \ S rk.castSucc).card = 2 := by
                  rw [Finset.card_sdiff_of_subset (hC.2.2 _ _
                    (by change 2 * k ≤ 2 * (k + 1); omega)), hS_card, hS_card]; simp [rk]; omega
                have heq_diff := Finset.eq_of_subset_of_card_le hsub (by omega)
                apply hvS
                have h1 := Finset.union_sdiff_of_subset hcond.1
                have h2 := Finset.union_sdiff_of_subset
                  (hC.2.2 ⟨2 * k, by simp; omega⟩ ⟨2 * (k + 1), by simp; omega⟩
                    (by change 2 * k ≤ 2 * (k + 1); omega))
                rw [← h1, heq_diff, huStar_eq]
                exact h2
              rw [Finset.not_subset] at hnot_sub
              obtain ⟨x₀, hx₀_in, hx₀_out⟩ := hnot_sub
              have hwt_zero :
                  MvPolynomial.eval a
                    (MvPolynomial.map (Int.castRingHom F) (wtV uStar v)) = 0 := by
                simp only [wtV, hcond, and_self, ↓reduceDIte, map_prod, MvPolynomial.map_X,
                  MvPolynomial.eval_X]
                refine Finset.prod_eq_zero hx₀_in ?_
                have hno : ¬ ∃ r' : Fin m, 2 * r'.val = (eV uStar).1.card ∧
                    x₀ ∈ S r'.succ \ S r'.castSucc := by
                  rintro ⟨r', hr', hmem⟩
                  have hreq : r' = rk :=
                    Fin.ext (by rw [huStar_eq, hS_card] at hr'; simp [rk] at hr' ⊢; omega)
                  exact hx₀_out (hreq ▸ hmem)
                simp only [a, hno, ↓reduceDIte]
              have hlab0 : (A_F.label uStar v).toMvPolynomial = 0 := by
                have hlab_map := AffineLinear.toMvPolynomial_map
                  ((MvPolynomial.eval a).comp (MvPolynomial.map (Int.castRingHom F)))
                  (A.label uStar v)
                change ((A.label uStar v).map _).toMvPolynomial = 0
                rw [hlab_map]
                simp only [AffineLinear.toMvPolynomial_eq, A, labelV, map_zero, zero_add,
                  map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
                refine Finset.sum_eq_zero fun x _ => ?_
                split_ifs with hx
                · simp [hwt_zero]
                · simp
              rw [hlab0, mul_zero]
            · rfl
      exact haux r.val r.isLt v
    have hsnk_eval : A_F.eval = ∏ j : Fin m, (MvPolynomial.X (y j) + MvPolynomial.X (z j)) := by
      have h := hspec (Fin.last m) snkV (by
        rw [heV_snk, Finset.card_univ]; change n = 2 * (Fin.last m).val; simp [hn_eq])
      have hSm : S (Fin.last m) = Finset.univ := by
        have hidx : (⟨2 * (Fin.last m).val, by simp; omega⟩ : Fin (Fintype.card X + 1)) =
            Fin.last (Fintype.card X) :=
          Fin.ext (by simp only [Fin.val_last]; change 2 * m = n; exact hn_eq.symm)
        change C ⟨2 * (Fin.last m).val, _⟩ = Finset.univ
        rw [hidx, hC.last_eq_univ]
      have hfilt :
          Finset.univ.filter (fun j : Fin m => j.val < (Fin.last m).val) = Finset.univ := by
        ext j; simp
      simpa [MlABP.eval_eq_evalFromTo, A_F, heV_snk, hSm, hfilt] using h
    -- Evaluate `det` at `a`: equals `det (1) = 1 ≠ 0`!
    have hmat_eval :
        ((coeffMatrix f (MvPolynomial.map (MvPolynomial.map (Int.castRingHom F)) A.eval)).submatrix
          id φ).map (MvPolynomial.eval a) = 1 := by
      have h1 :
          ((coeffMatrix f (MvPolynomial.map
              (MvPolynomial.map (Int.castRingHom F)) A.eval)).submatrix
            id φ).map (MvPolynomial.eval a) =
          (coeffMatrix f A_F.eval).submatrix id φ := by
        ext r c
        have hev : A_F.eval = MvPolynomial.map (MvPolynomial.eval a)
            (MvPolynomial.map (MvPolynomial.map (Int.castRingHom F)) A.eval) := by
          rw [MlABP.eval_map, MvPolynomial.map_map]
        simp [hev, coeffMatrix_map]
      rw [h1, hsnk_eval]
      exact coeffMatrix_pairProd_submatrix_eq_one ey ez
    intro hdet0
    have h1 := congrArg (MvPolynomial.eval a) hdet0
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hmat_eval, Matrix.det_one, map_zero] at h1
    exact one_ne_zero h1

/-- **Theorem 24**: Given an even-sized finite variable set `X` and a `1`-balanced-chain set system
`𝒳` over `X`, there exists a polynomial `P_𝒳 ∈ ℤ[X ⊕ (Fin |X| × X)]` with all coefficients in
`{0, 1}` such that for every field `F`, `liftToFrac P_𝒳 ∈ F(W_X)[X]` is full-rank and computed by
a syntactically multilinear ABP of size at most `|𝒳|` over `F(W_X)`. -/
theorem theorem24_full_rank_mlabp_from_one_balanced {X : Type*} [Fintype X]
    (heven : Even (Fintype.card X)) {𝒳 : Finset (Finset X)} (h𝒳 : IsBalancedChain 1 𝒳) :
    ∃ P : MvPolynomial (X ⊕ (Fin (Fintype.card X) × X)) ℤ,
      (∀ m, P.coeff m = 0 ∨ P.coeff m = 1) ∧
      ∀ (F : Type*) [Field F],
        IsFullRank (liftToFrac (F := F) P) ∧
        ∃ A : MlABP X (FractionRing (MvPolynomial (Fin (Fintype.card X) × X) F)),
          A.size ≤ 𝒳.card ∧ A.eval = liftToFrac (F := F) P := by
  classical
  obtain ⟨Aℤ, hA_size, hA_ml, hA_01, hA_det⟩ := exists_universal_one_balanced_abp heven h𝒳
  let P : MvPolynomial (X ⊕ (Fin (Fintype.card X) × X)) ℤ :=
    (MvPolynomial.sumAlgEquiv ℤ X (Fin (Fintype.card X) × X)).symm Aℤ.eval
  refine ⟨P, hA_01, fun F _ => ?_⟩
  let R := MvPolynomial (Fin (Fintype.card X) × X) F
  let K := FractionRing R
  have hlift : liftToFrac (F := F) P =
      MvPolynomial.map (algebraMap R K)
        (MvPolynomial.map (MvPolynomial.map (Int.castRingHom F)) Aℤ.eval) := by
    unfold liftToFrac
    rw [sumAlgEquiv_map_symm]
  let A_K : MlABP X K :=
    Aℤ.map ((algebraMap R K).comp (MvPolynomial.map (Int.castRingHom F)))
  have hAK_eval : A_K.eval = liftToFrac (F := F) P := by
    rw [MlABP.eval_map, hlift, MvPolynomial.map_map]
  refine ⟨⟨?_, ?_⟩, A_K, hA_size, hAK_eval⟩
  · rw [← hAK_eval, MlABP.eval_map]
    exact isMultilinear_map _ hA_ml
  · intro f hf
    obtain ⟨e, hdet⟩ := hA_det F f hf
    have hdetK : ((coeffMatrix f (liftToFrac (F := F) P)).submatrix id e).det ≠ 0 := by
      have hmap : (coeffMatrix f (liftToFrac (F := F) P)).submatrix id e =
          ((coeffMatrix f (MvPolynomial.map
              (MvPolynomial.map (Int.castRingHom F)) Aℤ.eval)).submatrix
            id e).map (algebraMap R K) := by
        ext r c
        simp [hlift, coeffMatrix_map]
      rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      intro h0
      exact hdet ((IsFractionRing.injective R K) (h0.trans (map_zero _).symm))
    have hrank := rank_eq_card_of_det_ne_zero (coeffMatrix f (liftToFrac (F := F) P)) e hdetK
    rw [hrank, Fintype.card_finset, Fintype.card_subtype]
    have hbal := (isBalanced_iff_card_filter f).mp hf
    congr 1; omega

/-- **Theorem 25**: Given an even-sized finite variable set `X` and an `l`-balanced-chain set system
`𝒳` over `X`, there exists a polynomial `P_𝒳 ∈ ℤ[X ⊕ (Fin |X| × X)]` with all coefficients in
`{0, 1}` such that for every field `F`, `liftToFrac P_𝒳 ∈ F(W_X)[X]` is full-rank and computed by
a syntactically multilinear ABP of size at most `|𝒳| · ∑_{j ≤ l} C(|X|, j)` over `F(W_X)`. -/
theorem theorem25_full_rank_mlabp_from_l_balanced {X : Type*} [Fintype X]
    (heven : Even (Fintype.card X)) {l : ℕ} {𝒳 : Finset (Finset X)}
    (h𝒳 : IsBalancedChain l 𝒳) :
    ∃ P : MvPolynomial (X ⊕ (Fin (Fintype.card X) × X)) ℤ,
      (∀ m, P.coeff m = 0 ∨ P.coeff m = 1) ∧
      ∀ (F : Type*) [Field F],
        IsFullRank (liftToFrac (F := F) P) ∧
        ∃ A : MlABP X (FractionRing (MvPolynomial (Fin (Fintype.card X) × X) F)),
          A.size ≤ 𝒳.card * ∑ j ∈ Finset.range (l + 1), (Fintype.card X).choose j ∧
          A.eval = liftToFrac (F := F) P := by
  classical
  obtain ⟨𝒴, h𝒴_bal, h𝒴_card⟩ := lemma15_reduce_balance_to_one heven h𝒳
  obtain ⟨P, hP01, hPF⟩ := theorem24_full_rank_mlabp_from_one_balanced heven h𝒴_bal
  refine ⟨P, hP01, fun F _ => ?_⟩
  obtain ⟨hfull, A, hA_size, hA_eval⟩ := hPF F
  exact ⟨hfull, A, hA_size.trans h𝒴_card, hA_eval⟩

end Theorem24

/-! ### 3. Theorem 26 (Infinite Fields) and Corollary 27 (mlABP vs. Multilinear Formulas) -/

section Theorem26

/-- Specialization step of Theorem 26 for a `1`-balanced-chain set system `𝒳` over any infinite
field `F` (no binomial blow-up factor). -/
theorem full_rank_mlabp_infinite_field_of_one_balanced {X F : Type*} [Fintype X]
    [Field F] [Infinite F] (heven : Even (Fintype.card X)) {𝒳 : Finset (Finset X)}
    (h𝒳 : IsBalancedChain 1 𝒳) :
    ∃ (P : MvPolynomial X F) (A : MlABP X F),
      IsFullRank P ∧ A.size ≤ 𝒳.card ∧ A.eval = P := by
  classical
  obtain ⟨Aℤ, hA_size, hA_ml, _, hA_det⟩ := exists_universal_one_balanced_abp heven h𝒳
  let R := MvPolynomial (Fin (Fintype.card X) × X) F
  let A_R : MlABP X R := Aℤ.map (MvPolynomial.map (Int.castRingHom F))
  -- For each balanced `f`, pick column bijection `e f` making `det ≠ 0`.
  have hdet_each : ∀ f ∈ balancedPartitions X,
      ∃ e : Finset {x : X // f x = true} ≃ Finset {x : X // f x = false},
        ((coeffMatrix f A_R.eval).submatrix id e).det ≠ 0 := by
    intro f hf
    simpa [A_R, MlABP.eval_map] using hA_det F f (mem_balancedPartitions.mp hf)
  choose e he_det using hdet_each
  -- Product of all nonzero determinants over balanced partitions is nonzero in the domain `R`.
  let Q : R := ∏ f ∈ (balancedPartitions X).attach,
    ((coeffMatrix f.1 A_R.eval).submatrix id (e f.1 f.2)).det
  have hQ_ne : Q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun f _ => he_det f.1 f.2
  -- Apply Schwartz–Zippel over infinite `F` to find a specialization `a` with `eval a Q ≠ 0`.
  obtain ⟨S, hS_card⟩ := Infinite.exists_subset_card_eq F (Q.totalDegree + 1)
  obtain ⟨a, _, ha_ne⟩ := MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card
    hQ_ne (by omega : Q.totalDegree < S.card)
  let A_F : MlABP X F := A_R.map (MvPolynomial.eval a)
  refine ⟨A_F.eval, A_F, ⟨?_, ?_⟩, hA_size, rfl⟩
  · rw [MlABP.eval_map, MlABP.eval_map]
    exact isMultilinear_map _ (isMultilinear_map _ hA_ml)
  · intro f hf
    have hf_mem : f ∈ balancedPartitions X := mem_balancedPartitions.mpr hf
    have hdet_a : ((coeffMatrix f A_F.eval).submatrix id (e f hf_mem)).det ≠ 0 := by
      have hfactor_ne : MvPolynomial.eval a
          ((coeffMatrix f A_R.eval).submatrix id (e f hf_mem)).det ≠ 0 := by
        intro h0
        apply ha_ne
        simp only [Q, map_prod]
        exact Finset.prod_eq_zero (Finset.mem_attach _ ⟨f, hf_mem⟩) h0
      have hmat : (coeffMatrix f A_F.eval).submatrix id (e f hf_mem) =
          ((coeffMatrix f A_R.eval).submatrix id (e f hf_mem)).map (MvPolynomial.eval a) := by
        ext r c
        simp [A_F, MlABP.eval_map, coeffMatrix_map]
      rw [hmat, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact hfactor_ne
    have hrank := rank_eq_card_of_det_ne_zero (coeffMatrix f A_F.eval) (e f hf_mem) hdet_a
    rw [hrank, Fintype.card_finset, Fintype.card_subtype]
    have hbal := (isBalanced_iff_card_filter f).mp hf
    congr 1; omega

/-- **Theorem 26 (Second part of Theorem 3)**: Given an even-sized finite variable set `X` and an
`l`-balanced-chain set system `𝒳` over `X`, for every infinite field `F`, there exists a full-rank
polynomial `P ∈ F[X]` computed by a syntactically multilinear ABP over `F` of size at most
`|𝒳| · ∑_{j ≤ l} C(|X|, j)`. -/
theorem theorem26_full_rank_mlabp_infinite_field {X F : Type*} [Fintype X]
    [Field F] [Infinite F] (heven : Even (Fintype.card X)) {l : ℕ} {𝒳 : Finset (Finset X)}
    (h𝒳 : IsBalancedChain l 𝒳) :
    ∃ (P : MvPolynomial X F) (A : MlABP X F),
      IsFullRank P ∧
      A.size ≤ 𝒳.card * ∑ j ∈ Finset.range (l + 1), (Fintype.card X).choose j ∧
      A.eval = P := by
  classical
  obtain ⟨𝒴, h𝒴_bal, h𝒴_card⟩ := lemma15_reduce_balance_to_one heven h𝒳
  obtain ⟨P, A, hfull, hA_size, hA_eval⟩ :=
    full_rank_mlabp_infinite_field_of_one_balanced (F := F) heven h𝒴_bal
  exact ⟨P, A, hfull, hA_size.trans h𝒴_card, hA_eval⟩

/-- **Corollary 27**: There exist universal constants `C, c > 0` and `N₀ : ℕ` such that for every
even `n ≥ N₀` and every infinite field `F`, there exists an `n`-variate polynomial `P ∈ F[Fin n]`
computed by an mlABP of size at most `n ^ (C * ln n / ln (ln n))`, whereas every syntactically
multilinear formula computing `P` has size at least `n ^ (c * ln n)`. -/
theorem corollary27_mlabp_formula_separation :
    ∃ (C c : ℝ) (N₀ : ℕ), 0 < C ∧ 0 < c ∧
      ∀ (n : ℕ), N₀ ≤ n → Even n →
        ∀ (F : Type*) [Field F] [Infinite F],
          ∃ (P : MvPolynomial (Fin n) F) (A : MlABP (Fin n) F),
            A.eval = P ∧
            (A.size : ℝ) ≤ (n : ℝ) ^ (C * Real.log n / Real.log (Real.log n)) ∧
            ∀ (Φ : ArithFormula (Fin n) F),
              Φ.IsSyntacticMultilinear → Φ.eval = P →
              (n : ℝ) ^ (c * Real.log n) ≤ (Φ.size : ℝ) := by
  obtain ⟨C, N₁, hC, hthm18⟩ := theorem18_balanced_chain_upper_bound
  obtain ⟨c, N₂, hc, hthm1⟩ := theorem1_raz_multilinear_formula_lower_bound
  refine ⟨C, c, max N₁ N₂, hC, hc, fun n hn heven F _ _ => ?_⟩
  obtain ⟨𝒳, h𝒳_bal, h𝒳_card⟩ := hthm18 n (le_trans (le_max_left _ _) hn) heven
  obtain ⟨P, A, hfull, hA_size, hA_eval⟩ :=
    full_rank_mlabp_infinite_field_of_one_balanced (F := F) (by simpa using heven) h𝒳_bal
  refine ⟨P, A, hA_eval, (show (A.size : ℝ) ≤ (𝒳.card : ℝ) by exact_mod_cast hA_size).trans h𝒳_card,
    fun Φ hML hΦ_eval => ?_⟩
  have hfullΦ : IsFullRank Φ.eval := hΦ_eval ▸ hfull
  simpa using hthm1 (by simpa using heven) (by simpa using le_trans (le_max_right _ _) hn)
    Φ hML hfullΦ

end Theorem26

end Papers.lipics_ccc_2026_22
