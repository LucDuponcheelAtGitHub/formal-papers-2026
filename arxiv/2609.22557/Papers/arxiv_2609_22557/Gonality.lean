module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cesar Hilario, Rodrigo Salomão, Renato Vidal
   Martins, "Maximal singular curves over finite fields from elliptic and hyperelliptic curves",
   arXiv:2609.22557 (v3), https://arxiv.org/abs/2609.22557. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22557.EllipticAndCone
public import Papers.arxiv_2609_22557.LinearSystems
public import Papers.arxiv_2609_22557.MainConstruction
public import Papers.arxiv_2609_22557.SmoothDivisorCriteria

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.Divisor.Equiv
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.RationalSubfield
import TauCeti.FieldTheory.FunctionField.Place.Equiv
import TauCeti.FieldTheory.FunctionField.Place.Map
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv

/-!
# Gonality of Singular Curves from Elliptic and Hyperelliptic Models (Sections 4.3–4.4)

This module formalizes the general gonality theorems of Sections 4.3–4.4 of Hilario, Salomão,
and Martins (arXiv:2609.22557v3):

* Function-field isomorphism transfer lemmas for pole divisors, linear equivalence, local
  regularity, and singular gonality lower bounds;
* **Theorem 4.8 (`thm:gonality`)**: exact singular gonality of the modified elliptic curve `C_e`
  (part (a), `gon(C_e) = 2`), of the main curve `C` for `2 ≤ g ≤ 3`, `β ∉ k` and the cone curve
  `C'` for `g ≥ 4` (part (b), `gon = 3`), of `C` for `g = 1` (part (c), `gon(C) = 3` for either
  position of `β`), and of `C` for `β ∈ k`, `g = 3` (`gon(C) = 4`) and `g = 2` (`gon(C) ∈ {3, 4}`)
  (part (d));
* **Remark 4.9 (`rem:gong4`)**: the lower bound `3 ≤ gon(C)` for the main curve `C` with `g ≥ 4`,
  proved via the two values `-2` and `2g - 7` in `v_{P_∞}(𝒪_{C,Q_∞} + x 𝒪_{C,Q_∞}) \ S(Q_∞)` and
  Möbius equivalence to `𝒪⟨1, x⟩`;
* **Theorem 4.11 (`thm:char`)**: exact divisor-theoretic characterization of `gon(C) = 3` (versus
  `gon(C) = 4`) when `g = 2` and `β ∈ k`;
* **Remark 4.14 (`rem:tetragonalcriterion`)**: every genus-`2` model with `β ∈ k` and unique
  rational place `P_∞` yields a tetragonal curve `gon(C) = 4`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField

namespace Papers.arxiv_2609_22557

universe u u₂ v₁ v₂

/-! ### Section 1: Function-Field Transfer Helpers and General Gonality Bounds -/

section FieldTransfer

variable {k : Type u} {K₁ : Type v₁} {K₂ : Type v₂}
  [Field k] [Field K₁] [Field K₂] [Algebra k K₁] [Algebra k K₂]

/-- Membership outside the constant field is preserved by a `k`-algebra equivalence. -/
theorem notMem_range_algEquiv_iff (e : K₁ ≃ₐ[k] K₂) (fn : K₁) :
    e fn ∉ Set.range (algebraMap k K₂) ↔ fn ∉ Set.range (algebraMap k K₁) :=
  not_congr ⟨fun ⟨c, hc⟩ ↦ ⟨c, e.injective ((e.commutes c).trans hc)⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, (e.commutes c).symm.trans (congrArg e hc)⟩⟩

/-- Membership outside the constant field is preserved by the inverse of a `k`-algebra
equivalence. -/
theorem notMem_range_algEquiv_symm_iff (e : K₁ ≃ₐ[k] K₂) (fn : K₂) :
    e.symm fn ∉ Set.range (algebraMap k K₁) ↔ fn ∉ Set.range (algebraMap k K₂) :=
  notMem_range_algEquiv_iff e.symm fn

/-- Any element with nonzero valuation at some place lies outside the constant field. -/
theorem notMem_range_of_ord_ne_zero {P : Place k K₁} {z : K₁} (hord : P.ord z ≠ 0) :
    z ∉ Set.range (algebraMap k K₁) := by
  rintro ⟨c, hc⟩
  have h1 := congrArg P.ord hc
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [map_zero, Place.ord_zero] at h1; exact hord h1.symm
  · rw [P.ord_algebraMap] at h1; exact hord h1.symm

/-- Reindexing a point divisor along `Place.mapEquiv e` sends `ofPoint P` to `ofPoint (P.map e)`. -/
theorem domCongr_mapEquiv_ofPoint (e : K₁ ≃ₐ[k] K₂) (P : Place k K₁) :
    Finsupp.domCongr (Place.mapEquiv e) (WeilDivisor.ofPoint P) =
      WeilDivisor.ofPoint (P.map e) := by
  ext Q; obtain ⟨R, rfl⟩ := (Place.mapEquiv e).surjective Q
  simp only [WeilDivisor.coeff, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
    Equiv.symm_apply_apply]
  rw [Place.mapEquiv_apply, ← WeilDivisor.coeff, ← WeilDivisor.coeff]
  by_cases h : R = P
  · subst h; rw [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_self]
  · rw [WeilDivisor.coeff_ofPoint_of_ne h, WeilDivisor.coeff_ofPoint_of_ne fun heq ↦
      h ((Place.mapEquiv e).injective (by simpa [Place.mapEquiv_apply] using heq))]

/-- Transporting a pole divisor along `e : K₁ ≃ₐ[k] K₂` yields the pole divisor of `e fn`. -/
theorem domCongr_mapEquiv_poles (e : K₁ ≃ₐ[k] K₂) (hK₁ : IsFunctionField k K₁)
    (hK₂ : IsFunctionField k K₂) {fn : K₁} (hfn : fn ≠ 0) :
    Finsupp.domCongr (Place.mapEquiv e) (Divisor.poles hK₁ (Units.mk0 fn hfn)) =
      Divisor.poles hK₂ (Units.mk0 (e fn) ((_root_.map_ne_zero _).mpr hfn)) := by
  ext Q; obtain ⟨P, rfl⟩ := (Place.mapEquiv e).surjective Q
  simp only [WeilDivisor.coeff, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
    Equiv.symm_apply_apply]
  rw [← WeilDivisor.coeff, ← WeilDivisor.coeff, Divisor.coeff_poles, Divisor.coeff_poles,
    Units.val_mk0, Units.val_mk0, Place.mapEquiv_apply, Place.ord_map, AlgEquiv.symm_apply_apply]

/-- Transporting a divisor along `e : K₁ ≃ₐ[k] K₂` preserves its degree. -/
theorem degree_domCongr_mapEquiv (e : K₁ ≃ₐ[k] K₂) (D : Divisor k K₁) :
    Divisor.degree (Finsupp.domCongr (Place.mapEquiv e) D) = Divisor.degree D := by
  rw [Place.mapEquiv_eq_equivOfRingEquiv]
  exact Divisor.degree_domCongr_equivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv
    (fun c ↦ by simp) D

/-- A `k`-algebra isomorphism preserves the degree of pole divisors. -/
theorem degree_poles_algEquiv (e : K₁ ≃ₐ[k] K₂) (hK₁ : IsFunctionField k K₁)
    (hK₂ : IsFunctionField k K₂) {fn : K₁} (hfn : fn ≠ 0) :
    Divisor.degree (Divisor.poles hK₂ (Units.mk0 (e fn) ((_root_.map_ne_zero _).mpr hfn))) =
      Divisor.degree (Divisor.poles hK₁ (Units.mk0 fn hfn)) := by
  rw [← domCongr_mapEquiv_poles e hK₁ hK₂ hfn, degree_domCongr_mapEquiv]

/-- The inverse of a `k`-algebra isomorphism preserves the degree of pole divisors. -/
theorem degree_poles_algEquiv_symm (e : K₁ ≃ₐ[k] K₂) (hK₁ : IsFunctionField k K₁)
    (hK₂ : IsFunctionField k K₂) {fn : K₂} (hfn : fn ≠ 0) :
    Divisor.degree (Divisor.poles hK₁ (Units.mk0 (e.symm fn) ((_root_.map_ne_zero _).mpr hfn))) =
      Divisor.degree (Divisor.poles hK₂ (Units.mk0 fn hfn)) :=
  degree_poles_algEquiv e.symm hK₂ hK₁ hfn

/-- Transporting a divisor along `e : K₁ ≃ₐ[k] K₂` preserves effectivity (`0 ≤ D`). -/
theorem domCongr_mapEquiv_nonneg_iff (e : K₁ ≃ₐ[k] K₂) (D : Divisor k K₁) :
    0 ≤ Finsupp.domCongr (Place.mapEquiv e) D ↔ 0 ≤ D := by
  constructor
  · intro h; refine WeilDivisor.le_iff.mpr fun P ↦ ?_
    have hP := WeilDivisor.coeff_le_coeff h (P.map e)
    simpa [WeilDivisor.coeff, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
      Place.mapEquiv_apply] using hP
  · intro h; refine WeilDivisor.le_iff.mpr fun Q ↦ ?_
    obtain ⟨P, rfl⟩ := (Place.mapEquiv e).surjective Q
    have hP := WeilDivisor.coeff_le_coeff h P
    simpa [WeilDivisor.coeff, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply] using hP

/-- Transporting divisors along `e : K₁ ≃ₐ[k] K₂` preserves and reflects linear equivalence. -/
theorem linearlyEquivalent_domCongr_mapEquiv_iff (e : K₁ ≃ₐ[k] K₂) (hK₁ : IsFunctionField k K₁)
    (hK₂ : IsFunctionField k K₂) (A B : Divisor k K₁) :
    (Place.orderSystem hK₂).LinearlyEquivalent
        (Finsupp.domCongr (Place.mapEquiv e) A) (Finsupp.domCongr (Place.mapEquiv e) B) ↔
      (Place.orderSystem hK₁).LinearlyEquivalent A B := by
  have hcomm : ∀ c : k, e.toRingEquiv (algebraMap k K₁ c) = algebraMap k K₂ (RingEquiv.refl k c) :=
    fun c ↦ by simp
  let eqv := Divisor.classGroupEquivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv hcomm hK₁ hK₂
  rw [Place.mapEquiv_eq_equivOfRingEquiv, ← (Place.orderSystem hK₂).divisorClass_eq_iff,
    ← (Place.orderSystem hK₁).divisorClass_eq_iff,
    ← Divisor.classGroupEquivOfRingEquiv_divisorClass (RingEquiv.refl k) e.toRingEquiv hcomm
      hK₁ hK₂ A,
    ← Divisor.classGroupEquivOfRingEquiv_divisorClass (RingEquiv.refl k) e.toRingEquiv hcomm
      hK₁ hK₂ B]
  exact eqv.injective.eq_iff

private def integersEquivMapSymm (e : K₁ ≃ₐ[k] K₂) (P : Place k K₂) :
    (P.map e.symm).integers ≃+* P.integers where
  toFun x := ⟨e x.1, by
    have hx := x.2; rwa [Place.mem_integers_map_iff, AlgEquiv.symm_symm] at hx⟩
  invFun y := ⟨e.symm y.1, by
    rw [Place.mem_integers_map_iff, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply]; exact y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_mul' _ _ := Subtype.ext (map_mul e _ _)
  map_add' _ _ := Subtype.ext (map_add e _ _)

/-- Regularity with rational residue at `P.map e.symm` corresponds under `e : K₁ ≃ₐ[k] K₂` to
regularity with rational residue at `P`. -/
theorem exists_residue_mem_range_map_symm_iff (e : K₁ ≃ₐ[k] K₂) (P : Place k K₂) (fn : K₁) :
    (∃ hmem : fn ∈ (P.map e.symm).integers,
        IsLocalRing.residue (P.map e.symm).integers ⟨fn, hmem⟩ ∈
          Set.range (algebraMap k (P.map e.symm).ResidueField)) ↔
      (∃ hmem : e fn ∈ P.integers,
        IsLocalRing.residue P.integers ⟨e fn, hmem⟩ ∈ Set.range (algebraMap k P.ResidueField)) := by
  let eInt := integersEquivMapSymm e P
  have : IsLocalHom eInt.toRingHom :=
    ⟨fun _ ha ↦ by simpa using eInt.symm.toRingHom.isUnit_map ha⟩
  let eRes := IsLocalRing.ResidueField.mapEquiv eInt
  have hcomm : ∀ c : k, eRes (algebraMap k (P.map e.symm).ResidueField c) =
      algebraMap k P.ResidueField c := fun c ↦ by
    rw [Place.algebraMap_residueField, Place.algebraMap_residueField]
    exact (IsLocalRing.ResidueField.map_residue eInt.toRingHom _).trans
      (congrArg (IsLocalRing.residue P.integers) (Subtype.ext (e.commutes c)))
  have hmap : ∀ (hmem : fn ∈ (P.map e.symm).integers),
      eRes (IsLocalRing.residue (P.map e.symm).integers ⟨fn, hmem⟩) =
        IsLocalRing.residue P.integers
          ⟨e fn, (Place.mem_integers_map_iff e.symm P).mp hmem⟩ :=
    fun hmem ↦ IsLocalRing.ResidueField.map_residue eInt.toRingHom ⟨fn, hmem⟩
  refine ⟨fun ⟨hmem, c, hc⟩ ↦ ⟨(Place.mem_integers_map_iff e.symm P).mp hmem, c, ?_⟩,
    fun ⟨hmem, c, hc⟩ ↦
      ⟨(Place.mem_integers_map_iff e.symm P).mpr (by simpa using hmem), c, ?_⟩⟩
  · rw [← hcomm c, hc, hmap hmem]
  · apply eRes.injective; rw [hcomm c, hc, hmap]

/-- An effective divisor of degree zero on a function field is the zero divisor. -/
theorem eq_zero_of_nonneg_of_degree_eq_zero (hK₁ : IsFunctionField k K₁) {D : Divisor k K₁}
    (hD0 : 0 ≤ D) (hdeg : D.degree = 0) : D = 0 :=
  (Divisor.eq_of_le_of_degree_eq hK₁ hD0 (by rw [Divisor.degree_zero, hdeg])).symm

end FieldTransfer

section CurveTransfer

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]

/-- At a non-split singularity `Q`, `0 ≤ ε_Q(fn)`. -/
theorem localGonalityDiscrepancy_nonneg_of_isNonSplit {Q : CodimensionOnePoint X}
    {P : Place k X.functionField} (hns : IsNonSplitSingularity k X Q) (hP : P ∈ branches k X Q)
    (fn : X.functionField) : 0 ≤ localGonalityDiscrepancy k X Q fn := by
  rcases localGonalityDiscrepancy_mem_zero_one_of_isNonSplit hns hP fn with h | h <;> omega

/-- At a non-split singularity `Q` with branch `P.map e.symm`, `ε_Q(fn) = 0` holds iff `e fn`
either has a pole at `P` or is regular at `P` with residue in `k`. -/
theorem localGonalityDiscrepancy_eq_zero_iff_ord_neg_or_residue_of_isNonSplit_map
    {F : Type u} [Field F] [Algebra k F] (e : X.functionField ≃ₐ[k] F)
    {Q : CodimensionOnePoint X} {P : Place k F}
    (hns : IsNonSplitSingularity k X Q) (hP : P.map e.symm ∈ branches k X Q)
    (fn : X.functionField) :
    localGonalityDiscrepancy k X Q fn = 0 ↔
      P.ord (e fn) < 0 ∨
        ∃ hmem : e fn ∈ P.integers,
          IsLocalRing.residue P.integers ⟨e fn, hmem⟩ ∈
            Set.range (algebraMap k P.ResidueField) := by
  rw [localGonalityDiscrepancy_eq_zero_iff_of_isNonSplit hns hP fn,
    mem_localSubring_iff_of_isNonSplit hns hP fn, exists_residue_mem_range_map_symm_iff e P fn,
    Place.mem_integers_map_iff, AlgEquiv.symm_symm]
  by_cases hmem : e fn ∈ P.integers
  · have hnn : 0 ≤ P.ord (e fn) := P.mem_integers_iff_ord_nonneg.mp hmem
    simp [hmem, not_lt.mpr hnn]
  · have hneg : P.ord (e fn) < 0 :=
      lt_of_not_ge fun h ↦ hmem (P.mem_integers_iff_ord_nonneg.mpr h)
    simp [hmem, hneg]

/-- On a curve of positive geometric genus with exact constant field whose singularities are all
either non-split or rational unibranch with a rational branch, `2 ≤ gon(X)`. -/
theorem two_le_singularGonality_of_genus_pos (hex : IsIntegrallyClosedIn k X.functionField)
    (hg : 1 ≤ genus k X.functionField)
    (hsing : ∀ Q ∈ singularLocus k X, IsNonSplitSingularity k X Q ∨
      (IsRationalPoint k X Q ∧ IsUnibranch k X Q ∧ ∀ P ∈ branches k X Q, P.degree = 1)) :
    2 ≤ singularGonality k X := by
  obtain ⟨fn, hfn_nc, -, hdeg⟩ := exists_adjoinOneDivisor_realizing_gonality (k := k) (X := X)
  have hfn0 : fn ≠ 0 := ne_zero_of_notMem_range hfn_nc
  have hpol := two_le_degree_poles_of_genus_pos (Scheme.IsCurveOver.isFunctionField (k := k))
    hex hg hfn_nc
  have hle := degree_poles_le_degree_adjoinOneDivisor hsing hfn0
  omega

/-- On any curve `X` whose function field is isomorphic via `e` to an odd-degree hyperelliptic
function field of genus `g ≥ 2`, every nonconstant function `fn` with `deg (fn)_∞ = 2` satisfies
`deg_X 𝒪⟨1, fn⟩ = deg_X 𝒪⟨1, e⁻¹(x)⟩`. -/
theorem degree_adjoinOneDivisor_eq_coordX_of_degree_poles_eq_two
    {F : Type u} [Field F] [Algebra (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
    (e : X.functionField ≃ₐ[k] F) {g : ℕ} (hg : 2 ≤ g) (h2 : (2 : k) ≠ 0) {f : k[X]}
    (hf : Squarefree f) (hdeg : f.natDegree = 2 * g + 1) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    {fn : X.functionField} (hfn : fn ∉ Set.range (algebraMap k X.functionField))
    (hpoles : Divisor.degree (Divisor.poles (Scheme.IsCurveOver.isFunctionField (k := k))
      (Units.mk0 fn (ne_zero_of_notMem_range hfn))) = 2) :
    (adjoinOneDivisor k X fn).degree = (adjoinOneDivisor k X (e.symm (coordX k F))).degree := by
  have hodd := odd_of_eq_two_mul_add_one hdeg
  have hF := isFunctionField_of_oddModel hodd hgen hy
  have hefn_nc : e fn ∉ Set.range (algebraMap k F) := (notMem_range_algEquiv_iff e fn).mpr hfn
  have hefn_pol : Divisor.degree
      (Divisor.poles hF (Units.mk0 (e fn) (ne_zero_of_notMem_range hefn_nc))) = 2 := by
    rw [degree_poles_algEquiv e (Scheme.IsCurveOver.isFunctionField (k := k)) hF
      (ne_zero_of_notMem_range hfn)]
    exact hpoles
  obtain ⟨a, b, c, d, hdet, hdenF, hmob⟩ :=
    exists_mobius_of_degree_poles_eq_two hg h2 hf hdeg hgen hy hefn_nc hefn_pol
  have hdenX : algebraMap k X.functionField c * e.symm (coordX k F) +
      algebraMap k X.functionField d ≠ 0 := fun h0 ↦ hdenF (by
    have h1 := congrArg e h0
    simpa only [map_add, map_mul, map_zero, AlgEquiv.commutes, AlgEquiv.apply_symm_apply] using h1)
  have hfn_eq : fn = (algebraMap k X.functionField a * e.symm (coordX k F) +
      algebraMap k X.functionField b) /
      (algebraMap k X.functionField c * e.symm (coordX k F) +
        algebraMap k X.functionField d) := by
    apply e.injective
    simpa only [map_div₀, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.apply_symm_apply] using hmob
  rw [hfn_eq]
  exact degree_adjoinOneDivisor_mobius hdet hdenX

private theorem three_le_singularGonality_of_coordX_degree_ge_three
    {F : Type u} [Field F] [Algebra (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
    (e : X.functionField ≃ₐ[k] F) {g : ℕ} (hg : 2 ≤ g) (h2 : (2 : k) ≠ 0) {f : k[X]}
    (hf : Squarefree f) (hdeg : f.natDegree = 2 * g + 1) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    (hex : IsIntegrallyClosedIn k X.functionField) (hgeom : 1 ≤ genus k X.functionField)
    (hsing : ∀ Q ∈ singularLocus k X, IsNonSplitSingularity k X Q ∨
      (IsRationalPoint k X Q ∧ IsUnibranch k X Q ∧ ∀ P ∈ branches k X Q, P.degree = 1))
    (hx3 : 3 ≤ (adjoinOneDivisor k X (e.symm (coordX k F))).degree) :
    3 ≤ singularGonality k X := by
  have hge2 := two_le_singularGonality_of_genus_pos hex hgeom hsing
  have hne2 : singularGonality k X ≠ 2 := fun h2eq ↦ by
    obtain ⟨fn, hfn_nc, -, hdeg_fn⟩ := exists_adjoinOneDivisor_realizing_gonality (k := k) (X := X)
    have hfn0 : fn ≠ 0 := ne_zero_of_notMem_range hfn_nc
    have hpol_ge := two_le_degree_poles_of_genus_pos
      (Scheme.IsCurveOver.isFunctionField (k := k)) hex hgeom hfn_nc
    have hpol_le := (degree_poles_le_degree_adjoinOneDivisor hsing hfn0).trans_eq hdeg_fn
    have hpol2 : Divisor.degree (Divisor.poles (Scheme.IsCurveOver.isFunctionField (k := k))
        (Units.mk0 fn hfn0)) = 2 := by omega
    have hmob := degree_adjoinOneDivisor_eq_coordX_of_degree_poles_eq_two e hg h2 hf hdeg hgen
      hy hfn_nc hpol2
    rw [hdeg_fn, h2eq] at hmob; omega
  omega

private theorem degree_poles_coordX_algEquiv
    {F : Type u} [Field F] [Algebra (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
    (e : X.functionField ≃ₐ[k] F) {g : ℕ} {f : k[X]} (hdeg : f.natDegree = 2 * g + 1) {y : F}
    (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    (hx0 : e.symm (coordX k F) ≠ 0) :
    Divisor.degree (Divisor.poles (Scheme.IsCurveOver.isFunctionField (k := k))
      (Units.mk0 (e.symm (coordX k F)) hx0)) = 2 := by
  have hodd := odd_of_eq_two_mul_add_one hdeg
  have hF := isFunctionField_of_oddModel hodd hgen hy
  rw [degree_poles_algEquiv_symm e (Scheme.IsCurveOver.isFunctionField (k := k)) hF
    (coordX_ne_zero (k := k)), poles_coordX hodd hgen hy hF, Divisor.degree_zsmul,
    Divisor.degree_ofPoint, degree_placeInfty]; norm_num

private theorem coordX_notMem_range_algEquiv_symm
    {F : Type u} [Field F] [Algebra (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
    (e : X.functionField ≃ₐ[k] F) :
    e.symm (coordX k F) ∉ Set.range (algebraMap k X.functionField) :=
  (notMem_range_algEquiv_symm_iff e (coordX k F)).mpr fun ⟨c, hc⟩ ↦
    transcendental_coordX (k := k) (F := F) (hc ▸ isAlgebraic_algebraMap c)

end CurveTransfer

/-! ### Section 2: Theorem 4.8(a) — Gonality of the Modified Elliptic Curve `C_e` -/

section MainTheorems

variable {k F : Type u} {k₂ : Type u₂} [Field k] [Finite k] [Field k₂] [Algebra k k₂]
  [Field F] [Algebra (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F]

/-- **Theorem 4.8(a)**: the modified elliptic curve `C_e` of
Theorem 3.4 (`g = 1`, for either position of `β`) has singular gonality `gon(C_e) = 2`. -/
theorem singularGonality_ellipticCurve
    (hfin : Module.finrank k k₂ = 2) {α : k₂} (hα : α ∉ Set.range (algebraMap k k₂))
    {f : k[X]} (hdeg : f.natDegree = 3) (β : k₂) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    (h2 : (2 : k) ≠ 0) (hf : Squarefree f) (hβ : β ^ 2 = Polynomial.aeval α f)
    (hfα : Polynomial.aeval α f ≠ 0) {P : Place k F}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
    (ht : 1 ≤ P.ord (shiftedY hfin hα β y)) :
    let _ : (ellipticCurve hfin hα hdeg β hgen hy).IsCurveOver k :=
      isCurveOver_ellipticCurve hfin hα hdeg β hgen hy
    singularGonality k (ellipticCurve hfin hα hdeg β hgen hy) = 2 := by
  classical
  intro _
  let C := ellipticCurve hfin hα hdeg β hgen hy
  let Q := ellipticPointOfPlace hfin hα hdeg β hgen hy P
  have hodd := odd_of_eq_two_mul_add_one (g := 1) hdeg
  have hF := isFunctionField_of_oddModel hodd hgen hy
  have hexF := isIntegrallyClosedIn_of_oddModel hodd hgen hy
  have hgF : genus k F = 1 := genus_eq_of_oddModel (g := 1) hdeg hgen hy h2 hf
  let eC : C.functionField ≃ₐ[k] F :=
    imageCurveFunctionFieldEquiv hF (coordX_ne_zero (k := k)) transcendental_coordX
      (ellipticTuple hfin hα β y) (by simp) (by simp)
      (elliptic_birational_chart3 hfin hα hdeg β hgen hy)
  obtain ⟨hnsQ, hbrQ, hsing, hgeom, -, -, -⟩ :=
    theorem_elliptic hfin hα hdeg β hgen hy h2 hf hβ hfα hP ht
  have hge2 : 2 ≤ singularGonality k C :=
    two_le_singularGonality_of_genus_pos (isIntegrallyClosedIn_ellipticCurve hfin hα hdeg β hgen hy)
      (by rw [← geometricGenus_def, hgeom])
      fun Q' hQ' ↦ Or.inl (by rw [hsing, Set.mem_singleton_iff] at hQ'; exact hQ' ▸ hnsQ)
  have hPdeg : P.degree = 2 :=
    (degree_eq_two_and_fibre_over_minpoly h2 hfin hα (g := 1) le_rfl hf hdeg hβ hfα hgen hy hP).1
  obtain ⟨fn, hfn0, hfn_nc, hpol⟩ := exists_poles_eq_ofPoint_of_genus_eq_one hF hexF hgF hPdeg
  let fnC : C.functionField := eC.symm fn
  have hfnC_nc : fnC ∉ Set.range (algebraMap k C.functionField) :=
    (notMem_range_algEquiv_symm_iff eC fn).mpr hfn_nc
  have hfnC0 : fnC ≠ 0 := ne_zero_of_notMem_range hfnC_nc
  have hdeg_pol : Divisor.degree (Divisor.poles (Scheme.IsCurveOver.isFunctionField (k := k))
      (Units.mk0 fnC hfnC0)) = 2 := by
    rw [degree_poles_algEquiv_symm eC (Scheme.IsCurveOver.isFunctionField (k := k)) hF hfn0,
      hpol, Divisor.degree_ofPoint, hPdeg]; norm_num
  have hPord_neg : P.ord fn < 0 := by
    have hc := congrArg (fun E : Divisor k F ↦ E.coeff P) hpol
    rw [Divisor.coeff_poles, Units.val_mk0, WeilDivisor.coeff_ofPoint_self] at hc; omega
  have hPmem : P.map eC.symm ∈ branches k C Q := by rw [hbrQ]; exact Set.mem_singleton _
  have hε0 : localGonalityDiscrepancy k C Q fnC = 0 :=
    (localGonalityDiscrepancy_eq_zero_iff_ord_neg_or_residue_of_isNonSplit_map eC hnsQ hPmem
      fnC).mpr (Or.inl (by simpa [fnC] using hPord_neg))
  have hfinS : (finite_singularLocus (k := k) (X := C)).toFinset = {Q} := by
    ext X; rw [Set.Finite.mem_toFinset, hsing]; simp [Q]
  have hdeg_adj : (adjoinOneDivisor k C fnC).degree = 2 := by
    rw [degree_adjoinOneDivisor_eq hfnC0, hfinS, Finset.sum_singleton, hdeg_pol, hε0, add_zero]
  have hle2 : (singularGonality k C : ℤ) ≤ 2 :=
    hdeg_adj ▸ singularGonality_le_degree_adjoinOneDivisor (k := k) (X := C) hfnC_nc
  change singularGonality k C = 2; omega

/-! ### Section 3: Theorem 4.8(b) — Trigonal Curves (`2 ≤ g ≤ 3`, `β ∉ k` and Cone `g ≥ 4`) -/

/-- **Theorem 4.8(b)** (main curve): for `2 ≤ g ≤ 3` and `β ∉ k`,
the curve `C = mainCurve ...` of Theorem 3.3 has singular gonality `gon(C) = 3`. -/
theorem singularGonality_mainCurve_of_not_mem_range_two_three
    (hfin : Module.finrank k k₂ = 2) {α : k₂} (hα : α ∉ Set.range (algebraMap k k₂))
    {g : ℕ} (hg2 : 2 ≤ g) (hg3 : g ≤ 3) {f : k[X]} (hdeg : f.natDegree = 2 * g + 1)
    (β : k₂) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    (h2 : (2 : k) ≠ 0) (hf : Squarefree f) (hβ : β ^ 2 = Polynomial.aeval α f)
    (hfα : Polynomial.aeval α f ≠ 0) (hβnot : β ∉ Set.range (algebraMap k k₂))
    {P : Place k F}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
    (ht : 1 ≤ P.ord (shiftedY hfin hα β y)) :
    let _ : (mainCurve hfin hα hdeg β hgen hy).IsCurveOver k :=
      isCurveOver_mainCurve hfin hα hdeg β hgen hy
    singularGonality k (mainCurve hfin hα hdeg β hgen hy) = 3 := by
  classical
  intro _
  let C := mainCurve hfin hα hdeg β hgen hy
  let Q := pointQ hfin hα hdeg β hgen hy P
  let eC := mainCurveFunctionFieldEquiv hfin hα hdeg β hgen hy
  have hodd := odd_of_eq_two_mul_add_one hdeg
  obtain ⟨hnsQ, hsing_if, -, -, -⟩ :=
    thm_construction_c hfin hα hdeg β hgen hy hP h2 (by omega) hf hβ hfα ht hβnot
  have hsing : singularLocus k C = {Q} := by
    rw [hsing_if]; exact ite_eq_right_iff.mpr fun h ↦ by omega
  have hsing_all : ∀ Q' ∈ singularLocus k C, IsNonSplitSingularity k C Q' ∨
      (IsRationalPoint k C Q' ∧ IsUnibranch k C Q' ∧ ∀ B ∈ branches k C Q', B.degree = 1) :=
    fun Q' hQ' ↦ Or.inl (by rw [hsing, Set.mem_singleton_iff] at hQ'; exact hQ' ▸ hnsQ)
  let xC : C.functionField := eC.symm (coordX k F)
  have hxC_nc : xC ∉ Set.range (algebraMap k C.functionField) :=
    coordX_notMem_range_algEquiv_symm eC
  have hxC0 : xC ≠ 0 := ne_zero_of_notMem_range hxC_nc
  have hPbr : placeOfMainCurve hfin hα hdeg β hgen hy P ∈ branches k C Q :=
    (mem_branches_mainCurve_iff hfin hα hdeg β hgen hy Q P).mpr rfl
  have hxC_int : xC ∈ (placeOfMainCurve hfin hα hdeg β hgen hy P).integers := by
    rw [placeOfMainCurve_def, Place.mem_integers_map_iff, AlgEquiv.symm_symm,
      AlgEquiv.apply_symm_apply]
    exact coordX_mem_integers_of_ne_placeInfty hodd hgen hy
      (ne_placeInfty_of_restrict_eq_minpoly hfin hodd hgen hy hP)
  have hxC_notR : xC ∉ localSubring k C Q :=
    (cor_standardfunctions_pointQ hfin hα hdeg β hgen hy hP h2 (by omega) hf hβ hfα ht).1
  have hεQ : localGonalityDiscrepancy k C Q xC = 1 :=
    (localGonalityDiscrepancy_of_isNonSplit hnsQ hPbr xC).1 ⟨hxC_int, hxC_notR⟩
  have hfinS : (finite_singularLocus (k := k) (X := C)).toFinset = {Q} := by
    ext X; rw [Set.Finite.mem_toFinset, hsing]; simp
  have hdeg_xC : (adjoinOneDivisor k C xC).degree = 3 := by
    rw [degree_adjoinOneDivisor_eq hxC0, hfinS, Finset.sum_singleton, hεQ,
      degree_poles_coordX_algEquiv eC hdeg hgen hy hxC0]; norm_num
  have hle3 : (singularGonality k C : ℤ) ≤ 3 :=
    hdeg_xC ▸ singularGonality_le_degree_adjoinOneDivisor (k := k) (X := C) hxC_nc
  have hge3 := three_le_singularGonality_of_coordX_degree_ge_three eC hg2 h2 hf hdeg hgen hy
    (isIntegrallyClosedIn_mainCurve hfin hα hdeg β hgen hy)
    (by rw [← geometricGenus_def, geometricGenus_mainCurve hfin hα hdeg β hgen hy h2 hf]; omega)
    hsing_all (by dsimp only [C, xC] at hdeg_xC; omega)
  dsimp only [C] at hle3; omega

/-- **Theorem 4.8(b)** (cone curve): for every `g ≥ 4` and either
position of `β`, the Rosa–Stöhr cone curve `C' = coneCurve ...` of Theorem 3.5 has singular
gonality `gon(C') = 3`. -/
theorem singularGonality_coneCurve
    (hfin : Module.finrank k k₂ = 2) {α : k₂} (hα : α ∉ Set.range (algebraMap k k₂))
    {g : ℕ} (hg : 4 ≤ g) {f : k[X]} (hdeg : f.natDegree = 2 * g + 1) (β : k₂) {y : F}
    (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    (h2 : (2 : k) ≠ 0) (hf : Squarefree f) (hβ : β ^ 2 = Polynomial.aeval α f)
    (hfα : Polynomial.aeval α f ≠ 0) {P : Place k F}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
    (ht : 1 ≤ P.ord (shiftedY hfin hα β y)) :
    let _ : (coneCurve hfin hα hdeg β hgen hy).IsCurveOver k :=
      isCurveOver_coneCurve hfin hα hg hdeg β hgen hy
    singularGonality k (coneCurve hfin hα hdeg β hgen hy) = 3 := by
  classical
  intro _
  let C := coneCurve hfin hα hdeg β hgen hy
  let Q' := coneVertex hfin hα hg hdeg β hgen hy P
  have hodd := odd_of_eq_two_mul_add_one hdeg
  have hF := isFunctionField_of_oddModel hodd hgen hy
  let Pconj := conjugatePlace hodd hgen hy P
  have hs0 : coneTuple hfin hα g β y 0 ≠ 0 := by
    rw [coneTuple_zero hfin hα (by omega)]; exact one_ne_zero
  let eC : C.functionField ≃ₐ[k] F :=
    imageCurveFunctionFieldEquiv hF (coordX_ne_zero (k := k)) transcendental_coordX
      (coneTuple hfin hα g β y) hs0 hs0 (cone_birational_chart0 hfin hα hg β hgen)
  obtain ⟨-, hnsQ', hbrQ', hsing, hgeom, -, -, -, -, -, -, -, -, -, -⟩ :=
    theorem_cone hfin hα hg hdeg β hgen hy h2 hf hβ hfα hP ht
  have hsing_all : ∀ Q ∈ singularLocus k C, IsNonSplitSingularity k C Q ∨
      (IsRationalPoint k C Q ∧ IsUnibranch k C Q ∧ ∀ B ∈ branches k C Q, B.degree = 1) :=
    fun Q hQ ↦ Or.inl (by rw [hsing, Set.mem_singleton_iff] at hQ; exact hQ ▸ hnsQ')
  let xC : C.functionField := eC.symm (coordX k F)
  have hxC_nc : xC ∉ Set.range (algebraMap k C.functionField) :=
    coordX_notMem_range_algEquiv_symm eC
  have hxC0 : xC ≠ 0 := ne_zero_of_notMem_range hxC_nc
  have hPbr : Pconj.map eC.symm ∈ branches k C Q' := by rw [hbrQ']; exact Set.mem_singleton _
  have hPdeg : P.degree = 2 :=
    (degree_eq_two_and_fibre_over_minpoly h2 hfin hα (by omega) hf hdeg hβ hfα hgen hy hP).1
  have hεQ' : localGonalityDiscrepancy k C Q' xC = 1 := by
    rcases localGonalityDiscrepancy_mem_zero_one_of_isNonSplit hnsQ' hPbr xC with h0 | h1
    · exfalso
      rcases (localGonalityDiscrepancy_eq_zero_iff_ord_neg_or_residue_of_isNonSplit_map eC hnsQ'
          hPbr xC).mp h0 with hneg | ⟨_, hres⟩
      · have hnn := Pconj.mem_integers_iff_ord_nonneg.mp
          (coordX_mem_integers_of_ne_placeInfty hodd hgen hy
            (conjugate_ne_placeInfty hfin hodd hgen hy hP))
        rw [AlgEquiv.apply_symm_apply] at hneg; omega
      · exact residue_coordX_conjugate_notMem_range hfin hodd hgen hy hα hP hPdeg
          (by simpa [xC] using hres)
    · exact h1
  have hfinS : (finite_singularLocus (k := k) (X := C)).toFinset = {Q'} := by
    ext X; rw [Set.Finite.mem_toFinset, hsing]; simp [Q']
  have hdeg_xC : (adjoinOneDivisor k C xC).degree = 3 := by
    rw [degree_adjoinOneDivisor_eq hxC0, hfinS, Finset.sum_singleton, hεQ',
      degree_poles_coordX_algEquiv eC hdeg hgen hy hxC0]; norm_num
  have hle3 : (singularGonality k C : ℤ) ≤ 3 :=
    hdeg_xC ▸ singularGonality_le_degree_adjoinOneDivisor (k := k) (X := C) hxC_nc
  have hge3 := three_le_singularGonality_of_coordX_degree_ge_three eC (by omega) h2 hf hdeg hgen hy
    (isIntegrallyClosedIn_coneCurve hfin hα hg hdeg β hgen hy)
    (by rw [← geometricGenus_def, hgeom]; omega) hsing_all (by dsimp only [xC] at hdeg_xC; omega)
  change singularGonality k C = 3; omega

/-! ### Section 4: Theorem 4.8(c) — Genus `g = 1` with Ordinary Cusp at Infinity -/

omit [Finite k] in
private theorem poles_linearlyEquivalent_two_ofPoint_of_cusp {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [X.IsCurveOver k] {Q : CodimensionOnePoint X}
    {P : Place k X.functionField} (huni : IsUnibranch k X Q) (hP : P ∈ branches k X Q)
    (hdeg1 : P.degree = 1) (hcusp : IsOrdinaryCusp k X Q P)
    {fn : X.functionField} (hfn_nc : fn ∉ Set.range (algebraMap k X.functionField))
    (hpol2 : Divisor.degree (Divisor.poles (Scheme.IsCurveOver.isFunctionField (k := k))
      (Units.mk0 fn (ne_zero_of_notMem_range hfn_nc))) = 2)
    (hε0 : localGonalityDiscrepancy k X Q fn = 0) :
    let hX := Scheme.IsCurveOver.isFunctionField (k := k) (X := X)
    (Place.orderSystem hX).LinearlyEquivalent
      (Divisor.poles hX (Units.mk0 fn (ne_zero_of_notMem_range hfn_nc)))
      ((2 : ℤ) • WeilDivisor.ofPoint P) := by
  intro hX
  have hfn0 : fn ≠ 0 := ne_zero_of_notMem_range hfn_nc
  have hcusp_props := localGonalityDiscrepancy_of_isOrdinaryCusp huni hP hdeg1 hcusp hfn0
  have hord_ge : -2 ≤ P.ord fn := by
    have hcoeff_le : (Divisor.poles hX (Units.mk0 fn hfn0)).coeff P ≤ 2 := by
      have hle : ((Divisor.poles hX (Units.mk0 fn hfn0)).coeff P : ℤ) • WeilDivisor.ofPoint P ≤
          Divisor.poles hX (Units.mk0 fn hfn0) := WeilDivisor.le_iff.mpr fun R ↦ by
        rcases eq_or_ne R P with rfl | hRP
        · simp
        · simp [WeilDivisor.coeff_ofPoint_of_ne hRP, Divisor.coeff_poles]
      have hd := Divisor.degree_le_of_le hle
      rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, hdeg1, hpol2] at hd; omega
    rw [Divisor.coeff_poles, Units.val_mk0] at hcoeff_le; omega
  have hord_ne1 : P.ord fn ≠ -1 := fun h1 ↦ by have := hcusp_props.2.1 h1; omega
  by_cases hord2 : P.ord fn = -2
  · have hle : (2 : ℤ) • WeilDivisor.ofPoint P ≤ Divisor.poles hX (Units.mk0 fn hfn0) :=
      WeilDivisor.le_iff.mpr fun R ↦ by
        rcases eq_or_ne R P with rfl | hRP
        · simp [Divisor.coeff_poles, hord2]
        · simp [WeilDivisor.coeff_ofPoint_of_ne hRP, Divisor.coeff_poles]
    have heq := Divisor.eq_of_le_of_degree_eq hX hle (by
      rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, hdeg1, hpol2]; norm_num)
    rw [← heq]; exact (Divisor.linearlyEquivalent_iff hX).mpr ⟨1, by simp⟩
  · have hmem : fn ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
    let c : k := (P.residueFieldEquivOfDegreeEqOne hdeg1).symm
      (IsLocalRing.residue P.integers ⟨fn, hmem⟩)
    let g : X.functionField := fn - algebraMap k X.functionField c
    have hg0 : g ≠ 0 := fun h0 ↦ hfn_nc ⟨c, (sub_eq_zero.mp h0).symm⟩
    have hg_int : g ∈ P.integers := sub_mem hmem (P.algebraMap_mem_integers c)
    have hg_pos : 0 < P.ord g := (P.residue_eq_zero_iff_ord_pos (f := ⟨g, hg_int⟩) hg0).mp (by
      rw [show (⟨g, hg_int⟩ : P.integers) = ⟨fn, hmem⟩ - algebraMap k P.integers c from
          Subtype.ext rfl, map_sub, ← P.algebraMap_residueField,
        ← P.residueFieldEquivOfDegreeEqOne_apply hdeg1 c, AlgEquiv.apply_symm_apply, sub_self])
    have hg_ne1 : P.ord g ≠ 1 := ((hcusp_props.2.2.2.1 hmem).mp hε0) c
    have hg_ge2 : 2 ≤ P.ord g := by omega
    have hpoles_eq : Divisor.poles hX (Units.mk0 g hg0) = Divisor.poles hX (Units.mk0 fn hfn0) := by
      ext R; rw [Divisor.coeff_poles, Divisor.coeff_poles, Units.val_mk0, Units.val_mk0]
      by_cases hneg : R.ord fn < 0
      · by_cases hc0 : c = 0
        · simp [g, hc0]
        · have hcF : algebraMap k X.functionField c ≠ 0 := (_root_.map_ne_zero _).mpr hc0
          rw [show g = fn + (-algebraMap k X.functionField c) by simp [g, sub_eq_add_neg],
            R.ord_add_eq_min_of_ord_ne hfn0 (neg_ne_zero.mpr hcF)
              (by rw [Place.ord_neg, R.ord_algebraMap]; omega),
            Place.ord_neg, R.ord_algebraMap, min_eq_left (by omega)]
      · have hgnn : 0 ≤ R.ord g := R.mem_integers_iff_ord_nonneg.mp (sub_mem
          (R.mem_integers_iff_ord_nonneg.mpr (not_lt.mp hneg)) (R.algebraMap_mem_integers c))
        omega
    have hleZ : (2 : ℤ) • WeilDivisor.ofPoint P ≤ Divisor.zeros hX (Units.mk0 g hg0) :=
      WeilDivisor.le_iff.mpr fun R ↦ by
        rcases eq_or_ne R P with rfl | hRP
        · simp [Divisor.coeff_zeros, hg_ge2]
        · simp [WeilDivisor.coeff_ofPoint_of_ne hRP, Divisor.coeff_zeros]
    have hZeq : Divisor.zeros hX (Units.mk0 g hg0) = (2 : ℤ) • WeilDivisor.ofPoint P :=
      (Divisor.eq_of_le_of_degree_eq hX hleZ (by
        rw [Divisor.degree_zeros_eq_degree_poles, hpoles_eq, hpol2, Divisor.degree_zsmul,
          Divisor.degree_ofPoint, hdeg1]; norm_num)).symm
    exact (Divisor.linearlyEquivalent_iff hX).mpr ⟨(Units.mk0 g hg0)⁻¹, by
      rw [Divisor.principal_inv, ← Divisor.zeros_sub_poles, hpoles_eq, hZeq]; abel⟩

/-- **Theorem 4.8(c)**: for `g = 1` (either `β ∈ k` or `β ∉ k`),
the curve `C = mainCurve ...` of Theorem 3.3 (which carries the ordinary cusp `Q_∞`) has
singular gonality `gon(C) = 3`. -/
theorem singularGonality_mainCurve_genus_one
    (hfin : Module.finrank k k₂ = 2) {α : k₂} (hα : α ∉ Set.range (algebraMap k k₂))
    {f : k[X]} (hdeg : f.natDegree = 3) (β : k₂) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    (h2 : (2 : k) ≠ 0) (hf : Squarefree f) (hβ : β ^ 2 = Polynomial.aeval α f)
    (hfα : Polynomial.aeval α f ≠ 0) {P : Place k F}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
    (ht : 1 ≤ P.ord (shiftedY hfin hα β y)) :
    let _ : (mainCurve hfin hα (g := 1) hdeg β hgen hy).IsCurveOver k :=
      isCurveOver_mainCurve hfin hα (g := 1) hdeg β hgen hy
    singularGonality k (mainCurve hfin hα (g := 1) hdeg β hgen hy) = 3 := by
  classical
  intro _
  let C := mainCurve hfin hα (g := 1) hdeg β hgen hy
  let Q := pointQ hfin hα (g := 1) hdeg β hgen hy P
  let Q' := pointQConj hfin hα (g := 1) hdeg β hgen hy P
  let Qinf := pointQInfty hfin hα (g := 1) hdeg β hgen hy
  let eC := mainCurveFunctionFieldEquiv hfin hα (g := 1) hdeg β hgen hy
  have hodd := odd_of_eq_two_mul_add_one (g := 1) hdeg
  have hF := isFunctionField_of_oddModel hodd hgen hy
  let Pinf := placeInfty hodd hgen hy
  let PinfC := placeOfMainCurve hfin hα (g := 1) hdeg β hgen hy Pinf
  let PC := placeOfMainCurve hfin hα (g := 1) hdeg β hgen hy P
  let P'C := placeOfMainCurve hfin hα (g := 1) hdeg β hgen hy (conjugatePlace hodd hgen hy P)
  have hcusp := (pointQInfty_genus_one hfin hα (g := 1) hdeg β hgen hy rfl).1
  have huniInf := isUnibranch_pointQInfty hfin hα (g := 1) hdeg β hgen hy
  have hratInf := isRationalPoint_pointQInfty hfin hα (g := 1) hdeg β hgen hy
  have hPinf_br : PinfC ∈ branches k C Qinf := (mem_branches_mainCurve_iff _ _ _ _ _ _ _ _).mpr rfl
  have hPinf_deg1 : PinfC.degree = 1 := by
    dsimp only [PinfC]; rw [placeOfMainCurve_def, Place.degree_map, degree_placeInfty]
  have hPinf_all : ∀ B ∈ branches k C Qinf, B.degree = 1 := fun B hB ↦ by
    rw [((isUnibranch_def Qinf).mp huniInf).1 hB hPinf_br, hPinf_deg1]
  have hPbr : PC ∈ branches k C Q := (mem_branches_mainCurve_iff _ _ _ _ _ _ _ _).mpr rfl
  have hP'br : P'C ∈ branches k C Q' := (mem_branches_mainCurve_iff _ _ _ _ _ _ _ _).mpr rfl
  have hQneInf : Q ≠ Qinf := pointQ_ne_pointQInfty hfin hα (g := 1) hdeg β hgen hy hP
  have hQ'neInf : Q' ≠ Qinf := pointQConj_ne_pointQInfty hfin hα (g := 1) hdeg β hgen hy hP
  have hQneQ' : Q ≠ Q' :=
    pointQ_ne_pointQConj hfin hα (g := 1) hdeg β hgen hy hP h2 le_rfl hf hβ hfα ht
  have hgeom1 : genus k C.functionField = 1 := by
    rw [← geometricGenus_def, geometricGenus_mainCurve hfin hα (g := 1) hdeg β hgen hy h2 hf]
  have hhexC := isIntegrallyClosedIn_mainCurve hfin hα (g := 1) hdeg β hgen hy
  change singularGonality k C = 3
  by_cases hβm : β ∈ Set.range (algebraMap k k₂)
  · obtain ⟨hnsQ, hnsQ', hsing_if, -, -, -⟩ :=
      thm_construction_d hfin hα (g := 1) hdeg β hgen hy hP h2 le_rfl hf hβ hfα ht hβm
    have hsing : singularLocus k C = {Q, Q', Qinf} := by
      rw [hsing_if]; exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h
    have hsing_all : ∀ R ∈ singularLocus k C, IsNonSplitSingularity k C R ∨
        (IsRationalPoint k C R ∧ IsUnibranch k C R ∧ ∀ B ∈ branches k C R, B.degree = 1) := by
      intro R hR; rw [hsing] at hR; rcases hR with rfl | rfl | rfl
      · exact Or.inl hnsQ
      · exact Or.inl hnsQ'
      · exact Or.inr ⟨hratInf, huniInf, hPinf_all⟩
    have hge2 : 2 ≤ singularGonality k C :=
      two_le_singularGonality_of_genus_pos hhexC (by omega) hsing_all
    have hfinS : (finite_singularLocus (k := k) (X := C)).toFinset = {Q, Q', Qinf} := by
      ext X; rw [Set.Finite.mem_toFinset, hsing]; simp
    let yC : C.functionField := eC.symm y
    have hy_nc : y ∉ Set.range (algebraMap k F) :=
      notMem_range_of_ord_ne_zero (P := Pinf)
        (by rw [ord_placeInfty_y (g := 1) hdeg hgen hy]; omega)
    have hyC_nc : yC ∉ Set.range (algebraMap k C.functionField) :=
      (notMem_range_algEquiv_symm_iff eC y).mpr hy_nc
    have hyC0 : yC ≠ 0 := ne_zero_of_notMem_range hyC_nc
    have hdeg_y : Divisor.degree (Divisor.poles (Scheme.IsCurveOver.isFunctionField (k := k))
        (Units.mk0 yC hyC0)) = 3 := by
      rw [degree_poles_algEquiv_symm eC (Scheme.IsCurveOver.isFunctionField (k := k)) hF
        (y_ne_zero_of_oddModel hodd hy), poles_y (g := 1) hdeg hgen hy hF, Divisor.degree_zsmul,
        Divisor.degree_ofPoint, degree_placeInfty]; norm_num
    have hy_Q : yC ∈ localSubring k C Q :=
      (cor_standardfunctions_pointQ hfin hα (g := 1) hdeg β hgen hy hP h2 le_rfl hf hβ hfα
        ht).2.1.mpr hβm
    have hy_Q' : yC ∈ localSubring k C Q' :=
      (cor_standardfunctions_pointQConj hfin hα (g := 1) hdeg β hgen hy hP h2 le_rfl hf hβ hfα
        ht hβm).2.1
    have hεQ_y : localGonalityDiscrepancy k C Q yC = 0 :=
      (localGonalityDiscrepancy_of_isNonSplit hnsQ hPbr yC).2 (fun h ↦ h.2 hy_Q)
    have hεQ'_y : localGonalityDiscrepancy k C Q' yC = 0 :=
      (localGonalityDiscrepancy_of_isNonSplit hnsQ' hP'br yC).2 (fun h ↦ h.2 hy_Q')
    have hεInf_y : localGonalityDiscrepancy k C Qinf yC = 0 :=
      (localGonalityDiscrepancy_of_isOrdinaryCusp huniInf hPinf_br hPinf_deg1 hcusp hyC0).2.2.2.2
        (Or.inr (by
          dsimp only [PinfC, yC]
          rw [placeOfMainCurve_def, Place.ord_map, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply,
            ord_placeInfty_y (g := 1) hdeg hgen hy]; norm_num))
    have hdeg_adj_y : (adjoinOneDivisor k C yC).degree = 3 := by
      rw [degree_adjoinOneDivisor_eq hyC0, hfinS, Finset.sum_insert (by simp [hQneQ', hQneInf]),
        Finset.sum_pair hQ'neInf, hdeg_y, hεQ_y, hεQ'_y, hεInf_y]; norm_num
    have hle3 : (singularGonality k C : ℤ) ≤ 3 :=
      hdeg_adj_y ▸ singularGonality_le_degree_adjoinOneDivisor (k := k) (X := C) hyC_nc
    have hne2 : singularGonality k C ≠ 2 := fun h2eq ↦ by
      obtain ⟨fn, hfn_nc, -, hdeg_fn⟩ :=
        exists_adjoinOneDivisor_realizing_gonality (k := k) (X := C)
      have hfn0 : fn ≠ 0 := ne_zero_of_notMem_range hfn_nc
      have hpol_ge := two_le_degree_poles_of_genus_pos
        (Scheme.IsCurveOver.isFunctionField (k := k)) hhexC
        (by dsimp only [C] at hgeom1; omega) hfn_nc
      have hεQ_nn := localGonalityDiscrepancy_nonneg_of_isNonSplit hnsQ hPbr fn
      have hεQ'_nn := localGonalityDiscrepancy_nonneg_of_isNonSplit hnsQ' hP'br fn
      have hεInf_nn :=
        (localGonalityDiscrepancy_bounds_of_isUnibranch_degree_one huniInf hPinf_br hPinf_deg1
          hfn0).1
      rw [degree_adjoinOneDivisor_eq hfn0, hfinS, Finset.sum_insert (by simp [hQneQ', hQneInf]),
        Finset.sum_pair hQ'neInf, h2eq] at hdeg_fn
      dsimp only [C, Q, Q', Qinf] at hdeg_fn hpol_ge hεQ_nn hεQ'_nn hεInf_nn
      have hpol2 : Divisor.degree (Divisor.poles (Scheme.IsCurveOver.isFunctionField (k := k))
          (Units.mk0 fn hfn0)) = 2 := by omega
      have hεQ0 : localGonalityDiscrepancy k C Q fn = 0 := by dsimp only [C, Q]; omega
      have hεQ'0 : localGonalityDiscrepancy k C Q' fn = 0 := by dsimp only [C, Q']; omega
      obtain ⟨E₁, hE₁0, hE₁d, hlin₁⟩ :=
        exists_effective_linearlyEquivalent_of_discrepancy_eq_zero hnsQ hPbr hfn_nc hεQ0
      obtain ⟨E₂, hE₂0, hE₂d, hlin₂⟩ :=
        exists_effective_linearlyEquivalent_of_discrepancy_eq_zero hnsQ' hP'br hfn_nc hεQ'0
      have hE₁z := eq_zero_of_nonneg_of_degree_eq_zero
        (Scheme.IsCurveOver.isFunctionField (k := k)) hE₁0 (by omega)
      have hE₂z := eq_zero_of_nonneg_of_degree_eq_zero
        (Scheme.IsCurveOver.isFunctionField (k := k)) hE₂0 (by omega)
      rw [hE₁z, add_zero] at hlin₁; rw [hE₂z, add_zero] at hlin₂
      have hlinF := (linearlyEquivalent_domCongr_mapEquiv_iff eC
        (Scheme.IsCurveOver.isFunctionField (k := k)) hF _ _).mpr (hlin₁.symm.trans hlin₂)
      dsimp only [PC, P'C, eC] at hlinF
      rw [domCongr_mapEquiv_ofPoint, domCongr_mapEquiv_ofPoint, placeOfMainCurve_def,
        placeOfMainCurve_def, Place.map_map_symm, Place.map_map_symm] at hlinF
      exact not_linearlyEquivalent_place_conjugate_of_g1_beta_mem h2 hfin hα hf hdeg hβ hfα hβm
        hgen hy hP ht hlinF
    omega
  · obtain ⟨hnsQ, hsing_if, -, -, -⟩ :=
      thm_construction_c hfin hα (g := 1) hdeg β hgen hy hP h2 le_rfl hf hβ hfα ht hβm
    have hsing : singularLocus k C = {Q, Qinf} := by
      rw [hsing_if]; exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h
    have hsing_all : ∀ R ∈ singularLocus k C, IsNonSplitSingularity k C R ∨
        (IsRationalPoint k C R ∧ IsUnibranch k C R ∧ ∀ B ∈ branches k C R, B.degree = 1) := by
      intro R hR; rw [hsing] at hR; rcases hR with rfl | rfl
      · exact Or.inl hnsQ
      · exact Or.inr ⟨hratInf, huniInf, hPinf_all⟩
    have hge2 : 2 ≤ singularGonality k C :=
      two_le_singularGonality_of_genus_pos hhexC (by omega) hsing_all
    have hfinS : (finite_singularLocus (k := k) (X := C)).toFinset = {Q, Qinf} := by
      ext X; rw [Set.Finite.mem_toFinset, hsing]; simp
    let xC : C.functionField := eC.symm (coordX k F)
    have hxC_nc : xC ∉ Set.range (algebraMap k C.functionField) :=
      coordX_notMem_range_algEquiv_symm eC
    have hxC0 : xC ≠ 0 := ne_zero_of_notMem_range hxC_nc
    have hxC_int : xC ∈ PC.integers := by
      dsimp only [PC, xC]
      rw [placeOfMainCurve_def, Place.mem_integers_map_iff, AlgEquiv.symm_symm,
        AlgEquiv.apply_symm_apply]
      exact coordX_mem_integers_of_ne_placeInfty hodd hgen hy
        (ne_placeInfty_of_restrict_eq_minpoly hfin hodd hgen hy hP)
    have hxC_notR : xC ∉ localSubring k C Q :=
      (cor_standardfunctions_pointQ hfin hα (g := 1) hdeg β hgen hy hP h2 le_rfl hf hβ hfα ht).1
    have hεQ_x : localGonalityDiscrepancy k C Q xC = 1 :=
      (localGonalityDiscrepancy_of_isNonSplit hnsQ hPbr xC).1 ⟨hxC_int, hxC_notR⟩
    have hεInf_x : localGonalityDiscrepancy k C Qinf xC = 0 :=
      (localGonalityDiscrepancy_of_isOrdinaryCusp huniInf hPinf_br hPinf_deg1 hcusp hxC0).2.2.2.2
        (Or.inl (by
          dsimp only [PinfC, xC]
          rw [placeOfMainCurve_def, Place.ord_map, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply,
            ord_placeInfty_coordX]))
    have hdeg_adj_x : (adjoinOneDivisor k C xC).degree = 3 := by
      rw [degree_adjoinOneDivisor_eq hxC0, hfinS, Finset.sum_pair hQneInf,
        degree_poles_coordX_algEquiv eC (g := 1) hdeg hgen hy hxC0, hεQ_x, hεInf_x]; norm_num
    have hle3 : (singularGonality k C : ℤ) ≤ 3 :=
      hdeg_adj_x ▸ singularGonality_le_degree_adjoinOneDivisor (k := k) (X := C) hxC_nc
    have hne2 : singularGonality k C ≠ 2 := fun h2eq ↦ by
      obtain ⟨fn, hfn_nc, -, hdeg_fn⟩ :=
        exists_adjoinOneDivisor_realizing_gonality (k := k) (X := C)
      have hfn0 : fn ≠ 0 := ne_zero_of_notMem_range hfn_nc
      have hpol_ge := two_le_degree_poles_of_genus_pos
        (Scheme.IsCurveOver.isFunctionField (k := k)) hhexC
        (by dsimp only [C] at hgeom1; omega) hfn_nc
      have hεQ_nn := localGonalityDiscrepancy_nonneg_of_isNonSplit hnsQ hPbr fn
      have hεInf_nn :=
        (localGonalityDiscrepancy_bounds_of_isUnibranch_degree_one huniInf hPinf_br hPinf_deg1
          hfn0).1
      rw [degree_adjoinOneDivisor_eq hfn0, hfinS, Finset.sum_pair hQneInf, h2eq] at hdeg_fn
      dsimp only [C, Q, Qinf] at hdeg_fn hpol_ge hεQ_nn hεInf_nn
      have hpol2 : Divisor.degree (Divisor.poles (Scheme.IsCurveOver.isFunctionField (k := k))
          (Units.mk0 fn hfn0)) = 2 := by omega
      have hεQ0 : localGonalityDiscrepancy k C Q fn = 0 := by dsimp only [C, Q]; omega
      have hεInf0 : localGonalityDiscrepancy k C Qinf fn = 0 := by dsimp only [C, Qinf]; omega
      obtain ⟨E, hE0, hEd, hlinP⟩ :=
        exists_effective_linearlyEquivalent_of_discrepancy_eq_zero hnsQ hPbr hfn_nc hεQ0
      have hEz := eq_zero_of_nonneg_of_degree_eq_zero
        (Scheme.IsCurveOver.isFunctionField (k := k)) hE0 (by omega)
      rw [hEz, add_zero] at hlinP
      have hlinInf := poles_linearlyEquivalent_two_ofPoint_of_cusp huniInf hPinf_br hPinf_deg1
        hcusp hfn_nc hpol2 hεInf0
      have hlinF := (linearlyEquivalent_domCongr_mapEquiv_iff eC
        (Scheme.IsCurveOver.isFunctionField (k := k)) hF _ _).mpr (hlinP.symm.trans hlinInf)
      dsimp only [PC, PinfC, eC] at hlinF
      rw [domCongr_mapEquiv_ofPoint, map_zsmul, domCongr_mapEquiv_ofPoint, placeOfMainCurve_def,
        placeOfMainCurve_def, Place.map_map_symm, Place.map_map_symm] at hlinF
      exact not_linearlyEquivalent_place_two_infty_of_g1 h2 hfin hα hf hdeg hβ hfα hgen hy hP ht
        hlinF
    omega

/-! ### Section 5: Theorem 4.8(d) — Two Non-Split Nodes (`2 ≤ g ≤ 3`, `β ∈ k`) -/

private theorem degree_adjoinOneDivisor_coordX_eq_four_of_mem_range_two_three
    (hfin : Module.finrank k k₂ = 2) {α : k₂} (hα : α ∉ Set.range (algebraMap k k₂))
    {g : ℕ} (hg2 : 2 ≤ g) (hg3 : g ≤ 3) {f : k[X]} (hdeg : f.natDegree = 2 * g + 1)
    (β : k₂) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    (h2 : (2 : k) ≠ 0) (hf : Squarefree f) (hβ : β ^ 2 = Polynomial.aeval α f)
    (hfα : Polynomial.aeval α f ≠ 0) (hβmem : β ∈ Set.range (algebraMap k k₂))
    {P : Place k F}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
    (ht : 1 ≤ P.ord (shiftedY hfin hα β y)) :
    let _ : (mainCurve hfin hα hdeg β hgen hy).IsCurveOver k :=
      isCurveOver_mainCurve hfin hα hdeg β hgen hy
    let C := mainCurve hfin hα hdeg β hgen hy
    let eC := mainCurveFunctionFieldEquiv hfin hα hdeg β hgen hy
    (adjoinOneDivisor k C (eC.symm (coordX k F))).degree = 4 := by
  classical
  intro _ C eC
  let Q := pointQ hfin hα hdeg β hgen hy P
  let Q' := pointQConj hfin hα hdeg β hgen hy P
  have hodd := odd_of_eq_two_mul_add_one hdeg
  obtain ⟨hnsQ, hnsQ', hsing_if, -, -, -⟩ :=
    thm_construction_d hfin hα hdeg β hgen hy hP h2 (by omega) hf hβ hfα ht hβmem
  have hsing : singularLocus k C = {Q, Q'} := by
    rw [hsing_if]; exact ite_eq_right_iff.mpr fun h ↦ by omega
  have hfinS : (finite_singularLocus (k := k) (X := C)).toFinset = {Q, Q'} := by
    ext X; rw [Set.Finite.mem_toFinset, hsing]; simp
  have hQneQ' : Q ≠ Q' :=
    pointQ_ne_pointQConj hfin hα hdeg β hgen hy hP h2 (by omega) hf hβ hfα ht
  have hx0 : eC.symm (coordX k F) ≠ 0 := (_root_.map_ne_zero _).mpr coordX_ne_zero
  have hPbr : placeOfMainCurve hfin hα hdeg β hgen hy P ∈ branches k C Q :=
    (mem_branches_mainCurve_iff hfin hα hdeg β hgen hy Q P).mpr rfl
  have hP'br : placeOfMainCurve hfin hα hdeg β hgen hy (conjugatePlace hodd hgen hy P) ∈
      branches k C Q' :=
    (mem_branches_mainCurve_iff hfin hα hdeg β hgen hy Q' _).mpr rfl
  have hx_intP : eC.symm (coordX k F) ∈ (placeOfMainCurve hfin hα hdeg β hgen hy P).integers := by
    rw [placeOfMainCurve_def, Place.mem_integers_map_iff, AlgEquiv.symm_symm,
      AlgEquiv.apply_symm_apply]
    exact coordX_mem_integers_of_ne_placeInfty hodd hgen hy
      (ne_placeInfty_of_restrict_eq_minpoly hfin hodd hgen hy hP)
  have hx_intP' : eC.symm (coordX k F) ∈
      (placeOfMainCurve hfin hα hdeg β hgen hy (conjugatePlace hodd hgen hy P)).integers := by
    rw [placeOfMainCurve_def, Place.mem_integers_map_iff, AlgEquiv.symm_symm,
      AlgEquiv.apply_symm_apply]
    exact coordX_mem_integers_of_ne_placeInfty hodd hgen hy
      (conjugate_ne_placeInfty hfin hodd hgen hy hP)
  have hεQ : localGonalityDiscrepancy k C Q (eC.symm (coordX k F)) = 1 :=
    (localGonalityDiscrepancy_of_isNonSplit hnsQ hPbr _).1 ⟨hx_intP,
      (cor_standardfunctions_pointQ hfin hα hdeg β hgen hy hP h2 (by omega) hf hβ hfα ht).1⟩
  have hεQ' : localGonalityDiscrepancy k C Q' (eC.symm (coordX k F)) = 1 :=
    (localGonalityDiscrepancy_of_isNonSplit hnsQ' hP'br _).1 ⟨hx_intP',
      (cor_standardfunctions_pointQConj hfin hα hdeg β hgen hy hP h2 (by omega) hf hβ hfα ht
        hβmem).1⟩
  rw [degree_adjoinOneDivisor_eq hx0, hfinS, Finset.sum_pair hQneQ',
    degree_poles_coordX_algEquiv eC hdeg hgen hy hx0, hεQ, hεQ']; norm_num

private theorem singularGonality_mem_three_four_of_mem_range_two_three
    (hfin : Module.finrank k k₂ = 2) {α : k₂} (hα : α ∉ Set.range (algebraMap k k₂))
    {g : ℕ} (hg2 : 2 ≤ g) (hg3 : g ≤ 3) {f : k[X]} (hdeg : f.natDegree = 2 * g + 1)
    (β : k₂) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    (h2 : (2 : k) ≠ 0) (hf : Squarefree f) (hβ : β ^ 2 = Polynomial.aeval α f)
    (hfα : Polynomial.aeval α f ≠ 0) (hβmem : β ∈ Set.range (algebraMap k k₂))
    {P : Place k F}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
    (ht : 1 ≤ P.ord (shiftedY hfin hα β y)) :
    let _ : (mainCurve hfin hα hdeg β hgen hy).IsCurveOver k :=
      isCurveOver_mainCurve hfin hα hdeg β hgen hy
    singularGonality k (mainCurve hfin hα hdeg β hgen hy) = 3 ∨
      singularGonality k (mainCurve hfin hα hdeg β hgen hy) = 4 := by
  classical
  intro _
  let C := mainCurve hfin hα hdeg β hgen hy
  let Q := pointQ hfin hα hdeg β hgen hy P
  let Q' := pointQConj hfin hα hdeg β hgen hy P
  let eC := mainCurveFunctionFieldEquiv hfin hα hdeg β hgen hy
  have hodd := odd_of_eq_two_mul_add_one hdeg
  have hF := isFunctionField_of_oddModel hodd hgen hy
  obtain ⟨hnsQ, hnsQ', hsing_if, -, -, -⟩ :=
    thm_construction_d hfin hα hdeg β hgen hy hP h2 (by omega) hf hβ hfα ht hβmem
  have hsing : singularLocus k C = {Q, Q'} := by
    rw [hsing_if]; exact ite_eq_right_iff.mpr fun h ↦ by omega
  have hsing_all : ∀ R ∈ singularLocus k C, IsNonSplitSingularity k C R ∨
      (IsRationalPoint k C R ∧ IsUnibranch k C R ∧ ∀ B ∈ branches k C R, B.degree = 1) :=
    fun R hR ↦ by rw [hsing] at hR; rcases hR with rfl | rfl; exacts [Or.inl hnsQ, Or.inl hnsQ']
  have hfinS : (finite_singularLocus (k := k) (X := C)).toFinset = {Q, Q'} := by
    ext X; rw [Set.Finite.mem_toFinset, hsing]; simp
  have hQneQ' : Q ≠ Q' :=
    pointQ_ne_pointQConj hfin hα hdeg β hgen hy hP h2 (by omega) hf hβ hfα ht
  have hPbr : placeOfMainCurve hfin hα hdeg β hgen hy P ∈ branches k C Q :=
    (mem_branches_mainCurve_iff _ _ _ _ _ _ _ _).mpr rfl
  have hP'br : placeOfMainCurve hfin hα hdeg β hgen hy (conjugatePlace hodd hgen hy P) ∈
      branches k C Q' := (mem_branches_mainCurve_iff _ _ _ _ _ _ _ _).mpr rfl
  let u := polyToF k F (minpoly k α); let uC : C.functionField := eC.symm u
  have hu_nc : u ∉ Set.range (algebraMap k F) :=
    notMem_range_of_ord_ne_zero (P := placeInfty hodd hgen hy)
      (by rw [ord_placeInfty_u hfin hα hdeg hgen hy]; norm_num)
  have huC_nc : uC ∉ Set.range (algebraMap k C.functionField) :=
    (notMem_range_algEquiv_symm_iff eC u).mpr hu_nc
  have huC0 : uC ≠ 0 := ne_zero_of_notMem_range huC_nc
  have hdeg_u : Divisor.degree (Divisor.poles (Scheme.IsCurveOver.isFunctionField (k := k))
      (Units.mk0 uC huC0)) = 4 := by
    rw [degree_poles_algEquiv_symm eC (Scheme.IsCurveOver.isFunctionField (k := k)) hF
      (polyToF_ne_zero (irreducible_minpoly_quad hfin α).ne_zero),
      poles_u hfin hodd hgen hy hα hF, Divisor.degree_zsmul, Divisor.degree_ofPoint,
      degree_placeInfty]; norm_num
  have hεQ_u : localGonalityDiscrepancy k C Q uC = 0 :=
    (localGonalityDiscrepancy_of_isNonSplit hnsQ hPbr uC).2 (fun h ↦ h.2
      (cor_standardfunctions_pointQ hfin hα hdeg β hgen hy hP h2 (by omega) hf hβ hfα ht).2.2.1)
  have hεQ'_u : localGonalityDiscrepancy k C Q' uC = 0 :=
    (localGonalityDiscrepancy_of_isNonSplit hnsQ' hP'br uC).2 (fun h ↦ h.2
      (cor_standardfunctions_pointQConj hfin hα hdeg β hgen hy hP h2 (by omega) hf hβ hfα ht
        hβmem).2.2)
  have hdeg_adj_u : (adjoinOneDivisor k C uC).degree = 4 := by
    rw [degree_adjoinOneDivisor_eq huC0, hfinS, Finset.sum_pair hQneQ', hdeg_u, hεQ_u, hεQ'_u]
    norm_num
  have hle4 : (singularGonality k C : ℤ) ≤ 4 :=
    hdeg_adj_u ▸ singularGonality_le_degree_adjoinOneDivisor (k := k) (X := C) huC_nc
  have hdeg_x := degree_adjoinOneDivisor_coordX_eq_four_of_mem_range_two_three hfin hα hg2 hg3 hdeg
    β hgen hy h2 hf hβ hfα hβmem hP ht
  have hge3 := three_le_singularGonality_of_coordX_degree_ge_three eC hg2 h2 hf hdeg hgen hy
    (isIntegrallyClosedIn_mainCurve hfin hα hdeg β hgen hy)
    (by rw [← geometricGenus_def, geometricGenus_mainCurve hfin hα hdeg β hgen hy h2 hf]; omega)
    hsing_all (by dsimp only [C, eC] at hdeg_x ⊢; omega)
  dsimp only [C] at hle4; omega

/-- **Theorem 4.8(d)** (`g = 3`): for `g = 3` and `β ∈ k`, the curve
`C = mainCurve ...` of Theorem 3.3 has singular gonality `gon(C) = 4`. -/
theorem singularGonality_mainCurve_genus_three_of_mem_range
    (hfin : Module.finrank k k₂ = 2) {α : k₂} (hα : α ∉ Set.range (algebraMap k k₂))
    {f : k[X]} (hdeg : f.natDegree = 7) (β : k₂) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    (h2 : (2 : k) ≠ 0) (hf : Squarefree f) (hβ : β ^ 2 = Polynomial.aeval α f)
    (hfα : Polynomial.aeval α f ≠ 0) (hβmem : β ∈ Set.range (algebraMap k k₂))
    {P : Place k F}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
    (ht : 1 ≤ P.ord (shiftedY hfin hα β y)) :
    let _ : (mainCurve hfin hα (g := 3) hdeg β hgen hy).IsCurveOver k :=
      isCurveOver_mainCurve hfin hα (g := 3) hdeg β hgen hy
    singularGonality k (mainCurve hfin hα (g := 3) hdeg β hgen hy) = 4 := by
  classical
  intro _
  let C := mainCurve hfin hα (g := 3) hdeg β hgen hy
  let Q := pointQ hfin hα (g := 3) hdeg β hgen hy P
  let Q' := pointQConj hfin hα (g := 3) hdeg β hgen hy P
  let eC := mainCurveFunctionFieldEquiv hfin hα (g := 3) hdeg β hgen hy
  have hodd := odd_of_eq_two_mul_add_one (g := 3) hdeg
  have hF := isFunctionField_of_oddModel hodd hgen hy
  have h34 := singularGonality_mem_three_four_of_mem_range_two_three hfin hα (g := 3) (by omega)
    le_rfl hdeg β hgen hy h2 hf hβ hfα hβmem hP ht
  obtain ⟨hnsQ, hnsQ', hsing_if, -, -, -⟩ :=
    thm_construction_d hfin hα (g := 3) hdeg β hgen hy hP h2 (by omega) hf hβ hfα ht hβmem
  have hsing : singularLocus k C = {Q, Q'} := by
    rw [hsing_if]; exact ite_eq_right_iff.mpr fun h ↦ by omega
  have hsing_all : ∀ R ∈ singularLocus k C, IsNonSplitSingularity k C R ∨
      (IsRationalPoint k C R ∧ IsUnibranch k C R ∧ ∀ B ∈ branches k C R, B.degree = 1) := by
    intro R hR; rw [hsing] at hR; rcases hR with rfl | rfl
    · exact Or.inl hnsQ
    · exact Or.inl hnsQ'
  have hdeg_x := degree_adjoinOneDivisor_coordX_eq_four_of_mem_range_two_three hfin hα (g := 3)
    (by omega) le_rfl hdeg β hgen hy h2 hf hβ hfα hβmem hP ht
  refine h34.resolve_left fun h3eq ↦ ?_
  obtain ⟨fn, hfn_nc, -, hdeg_fn⟩ := exists_adjoinOneDivisor_realizing_gonality (k := k) (X := C)
  have hfn0 : fn ≠ 0 := ne_zero_of_notMem_range hfn_nc
  have hpol_ge := two_le_degree_poles_of_genus_pos
    (Scheme.IsCurveOver.isFunctionField (k := k))
    (isIntegrallyClosedIn_mainCurve hfin hα (g := 3) hdeg β hgen hy)
    (by rw [← geometricGenus_def, geometricGenus_mainCurve hfin hα (g := 3) hdeg β hgen hy h2 hf]
        omega) hfn_nc
  have hpol_le := (degree_poles_le_degree_adjoinOneDivisor hsing_all hfn0).trans_eq hdeg_fn
  rw [h3eq] at hpol_le hdeg_fn
  have hcases : Divisor.degree (Divisor.poles (Scheme.IsCurveOver.isFunctionField (k := k))
      (Units.mk0 fn hfn0)) = 2 ∨
      Divisor.degree (Divisor.poles (Scheme.IsCurveOver.isFunctionField (k := k))
        (Units.mk0 fn hfn0)) = 3 := by omega
  rcases hcases with h2p | h3p
  · have hmob := degree_adjoinOneDivisor_eq_coordX_of_degree_poles_eq_two eC (g := 3) (by omega)
      h2 hf hdeg hgen hy hfn_nc h2p
    rw [hdeg_fn, hdeg_x] at hmob; omega
  · have hefn_nc : eC fn ∉ Set.range (algebraMap k F) :=
      (notMem_range_algEquiv_iff eC fn).mpr hfn_nc
    have hpolF : Divisor.degree (Divisor.poles hF
        (Units.mk0 (eC fn) (ne_zero_of_notMem_range hefn_nc))) = 3 := by
      rw [degree_poles_algEquiv eC (Scheme.IsCurveOver.isFunctionField (k := k)) hF hfn0]; exact h3p
    exact degree_poles_ne_three_of_genus_eq_three h2 hf hdeg hgen hy hefn_nc hpolF

/-- **Theorem 4.8(d)** (`g = 2`): for `g = 2` and `β ∈ k`, the curve
`C = mainCurve ...` of Theorem 3.3 satisfies `gon(C) ∈ {3, 4}`. -/
theorem singularGonality_mainCurve_genus_two_of_mem_range_mem
    (hfin : Module.finrank k k₂ = 2) {α : k₂} (hα : α ∉ Set.range (algebraMap k k₂))
    {f : k[X]} (hdeg : f.natDegree = 5) (β : k₂) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    (h2 : (2 : k) ≠ 0) (hf : Squarefree f) (hβ : β ^ 2 = Polynomial.aeval α f)
    (hfα : Polynomial.aeval α f ≠ 0) (hβmem : β ∈ Set.range (algebraMap k k₂))
    {P : Place k F}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
    (ht : 1 ≤ P.ord (shiftedY hfin hα β y)) :
    let _ : (mainCurve hfin hα (g := 2) hdeg β hgen hy).IsCurveOver k :=
      isCurveOver_mainCurve hfin hα (g := 2) hdeg β hgen hy
    singularGonality k (mainCurve hfin hα (g := 2) hdeg β hgen hy) = 3 ∨
      singularGonality k (mainCurve hfin hα (g := 2) hdeg β hgen hy) = 4 :=
  singularGonality_mem_three_four_of_mem_range_two_three hfin hα (g := 2) le_rfl (by omega) hdeg β
    hgen hy h2 hf hβ hfα hβmem hP ht

/-! ### Section 6: Remark 4.9 — Lower Bound `3 ≤ gon(C)` for `g ≥ 4` -/

omit [FiniteDimensional (RatFunc k) F] in
/-- **Remark 4.9** local value-set step: for `g ≥ 4`, the valuations `-2` and `2g - 7` both lie
in `v_{P_∞}(𝒪_{C,Q_∞} + x 𝒪_{C,Q_∞}) \ S(Q_∞)`, whence `0 ≤ ε_{Q_∞}(x)`. -/
theorem neg_two_and_two_mul_sub_seven_mem_valueSet_sdiff_of_ge_four
    (hfin : Module.finrank k k₂ = 2) {α : k₂} (hα : α ∉ Set.range (algebraMap k k₂))
    {g : ℕ} (hg4 : 4 ≤ g) {f : k[X]} (hdeg : f.natDegree = 2 * g + 1) (β : k₂) {y : F}
    (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    let _ : (mainCurve hfin hα hdeg β hgen hy).IsCurveOver k :=
      isCurveOver_mainCurve hfin hα hdeg β hgen hy
    let C := mainCurve hfin hα hdeg β hgen hy
    let Qinf := pointQInfty hfin hα hdeg β hgen hy
    let Pinf := placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy
    let PinfC := placeOfMainCurve hfin hα hdeg β hgen hy Pinf
    let xC := (mainCurveFunctionFieldEquiv hfin hα hdeg β hgen hy).symm (coordX k F)
    let diffSet : Set ℤ :=
      valueSet PinfC ((adjoinOneDivisor k C xC).stalk Qinf : Set C.functionField) \
        ((Nat.cast : ℕ → ℤ) '' (valueSemigroup k C Qinf PinfC : Set ℕ))
    (-2 : ℤ) ∈ diffSet ∧ ((2 * g - 7 : ℕ) : ℤ) ∈ diffSet ∧
      0 ≤ localGonalityDiscrepancy k C Qinf xC := by
  intro _ C Qinf Pinf PinfC xC diffSet
  have hodd := odd_of_eq_two_mul_add_one hdeg
  have hxC0 : xC ≠ 0 := (_root_.map_ne_zero _).mpr coordX_ne_zero
  have hxC_ord : PinfC.ord xC = -2 := by
    dsimp only [PinfC, xC]
    rw [placeOfMainCurve_def, Place.ord_map, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply,
      ord_placeInfty_coordX]
  have hxC_stalk : xC ∈ (adjoinOneDivisor k C xC).stalk Qinf := by
    rw [stalk_adjoinOneDivisor]; exact Submodule.subset_span (by simp)
  have hneg2 : (-2 : ℤ) ∈ diffSet :=
    ⟨(mem_valueSet_iff PinfC _ _).mpr ⟨xC, hxC_stalk, hxC0, hxC_ord⟩, fun ⟨_, _, hn⟩ ↦ by omega⟩
  have h2g5_mem : 2 * g - 5 ∈ valueSemigroup k C Qinf PinfC :=
    (pointQInfty_ge_four hfin hα hdeg β hgen hy hg4).1
      (AddSubmonoid.subset_closure (by simp))
  obtain ⟨a, haR, ha0, ha_ord⟩ := (mem_valueSemigroup_iff Qinf PinfC _).mp h2g5_mem
  have h2g7_val : ((2 * g - 7 : ℕ) : ℤ) ∈
      valueSet PinfC ((adjoinOneDivisor k C xC).stalk Qinf : Set C.functionField) :=
    (mem_valueSet_iff PinfC _ _).mpr ⟨a * xC,
      Submodule.smul_mem _ (⟨a, haR⟩ : localSubring k C Qinf) hxC_stalk,
      mul_ne_zero ha0 hxC0, by rw [PinfC.ord_mul ha0 hxC0, ha_ord, hxC_ord]; omega⟩
  have h2g7_notS : ((2 * g - 7 : ℕ) : ℤ) ∉
      (Nat.cast : ℕ → ℤ) '' (valueSemigroup k C Qinf PinfC : Set ℕ) := by
    rintro ⟨n, hnS, hneq⟩
    have hn_eq : n = 2 * g - 7 := Nat.cast_injective hneq
    subst hn_eq
    obtain ⟨z, hz, -, hord⟩ :=
      (mem_valueSemigroup_mainCurve_iff hfin hα hdeg β hgen hy Qinf Pinf _).mp hnS
    have hQ2 : (Qinf : C) ∈ chartOpenOnImageCurve
        (isFunctionField_of_oddModel hodd hgen hy) (coordX_ne_zero (k := k) (F := F))
        (transcendental_coordX (k := k) (F := F)) (mainTuple hfin hα β y) 3 2 := by
      rw [chartOpenOnImageCurve_def, mainPointOfPlace_val]
      change mainCurveι hfin hα hdeg β hgen hy (toMainCurve hfin hα hdeg β hgen hy _) ∈
        projectiveSpaceBasicOpen k 3 2
      rw [← Scheme.Hom.comp_apply, toImageCurve_comp_imageCurveι]
      exact (mainMorphism_placeInfty_ge_three hfin hα hdeg β hgen hy (by omega)).1
    have h2ne := mainTuple_two_ne_zero hfin hα hdeg β hgen hy (by omega)
    obtain ⟨u, hu, v, hv, hv0, hvord, rfl⟩ := (mem_stalkSubalgebra_iff_exists_div _ _ _ _
      (mainTuple_three_ne_zero hfin hα β y) h2ne hQ2
      (mainPointOfPlace_val hfin hα hdeg β hgen hy Pinf).symm z).mp hz
    rw [chartSubalgebra_def] at hu hv
    obtain ⟨h0, h1, h3⟩ := ord_placeInfty_chart2_ratios hfin hα hdeg β hgen hy (by omega)
    have hgen_ge : ∀ r ∈ Set.range (fun j : Fin 3 ↦
        mainTuple hfin hα β y ((2 : Fin 4).succAbove j) / mainTuple hfin hα β y 2),
        r ≠ 0 → ((2 * g - 5 : ℕ) : ℤ) ≤ Pinf.ord r := by
      rintro _ ⟨j, rfl⟩ _; fin_cases j
      · change ((2 * g - 5 : ℕ) : ℤ) ≤
            Pinf.ord (mainTuple hfin hα β y ((2 : Fin 4).succAbove 0) / _)
        rw [show (2 : Fin 4).succAbove 0 = 0 by decide]; dsimp only [Pinf]; omega
      · change ((2 * g - 5 : ℕ) : ℤ) ≤
            Pinf.ord (mainTuple hfin hα β y ((2 : Fin 4).succAbove 1) / _)
        rw [show (2 : Fin 4).succAbove 1 = 1 by decide]; dsimp only [Pinf]; omega
      · change ((2 * g - 5 : ℕ) : ℤ) ≤
            Pinf.ord (mainTuple hfin hα β y ((2 : Fin 4).succAbove 2) / _)
        rw [show (2 : Fin 4).succAbove 2 = 3 by decide]; dsimp only [Pinf]; omega
    have hnot := notMem_valueSemigroup_of_generators_ord_ge Pinf (m := 2 * g - 5) (by omega)
      hgen_ge hu hv hv0 hvord (by omega)
    omega
  have h2g7 : ((2 * g - 7 : ℕ) : ℤ) ∈ diffSet := ⟨h2g7_val, h2g7_notS⟩
  have huniInf := isUnibranch_pointQInfty hfin hα hdeg β hgen hy
  have hPinf_br : PinfC ∈ branches k C Qinf :=
    (mem_branches_mainCurve_iff hfin hα hdeg β hgen hy Qinf Pinf).mpr rfl
  have hPinf_deg1 : PinfC.degree = 1 := by
    dsimp only [PinfC]; rw [placeOfMainCurve_def, Place.degree_map, degree_placeInfty]
  have hε_nn : 0 ≤ localGonalityDiscrepancy k C Qinf xC := by
    rw [localGonalityDiscrepancy_of_isUnibranch_of_degree_eq_one huniInf hPinf_br hPinf_deg1,
      hxC_ord, show max (0 : ℤ) (-(-2)) = 2 by norm_num]
    have hld := ByProductDivisor.localDegree_sub_localDegree_of_le
      (one_le_adjoinOneDivisor (k := k) (X := C) xC) Qinf
    rw [ByProductDivisor.localDegree_one, sub_zero, ByProductDivisor.stalk_one,
      ByProductDivisor.one_stalk_restrictScalars] at hld
    have hfin_eq := finrank_fractionalIdeal_quot_eq_ncard_valueSet_sdiff Qinf PinfC huniInf
      hPinf_br hPinf_deg1 ((adjoinOneDivisor k C xC).stalk Qinf)
      (by rw [← ByProductDivisor.one_stalk_restrictScalars, ← ByProductDivisor.stalk_one Qinf]
          exact one_le_adjoinOneDivisor (k := k) (X := C) xC Qinf)
      ((adjoinOneDivisor k C xC).exists_denom Qinf)
    dsimp only [C, Qinf] at hld hfin_eq ⊢
    rw [hld, Submodule.submoduleOf, hfin_eq]
    have hdiff_fin : diffSet.Finite := by
      obtain ⟨d, hdR, hd0, hdD⟩ := (adjoinOneDivisor k C xC).exists_denom Qinf
      refine ((Finset.finite_toSet (Finset.Ico (-PinfC.ord d) 0)).union
        ((finite_compl_valueSemigroup Qinf PinfC huniInf hPinf_br).image Nat.cast)).subset
        fun m ⟨hmV, hnotS⟩ ↦ ?_
      obtain ⟨z, hzD, hz0, rfl⟩ := (mem_valueSet_iff PinfC _ _).mp hmV
      by_cases hneg : PinfC.ord z < 0
      · left; rw [Finset.mem_coe, Finset.mem_Ico]
        have hdz := PinfC.mem_integers_iff_ord_nonneg.mp
          (((mem_branches_iff Qinf PinfC).mp hPinf_br).1 (hdD z hzD))
        rw [PinfC.ord_mul hd0 hz0] at hdz; omega
      · right; refine ⟨(PinfC.ord z).toNat, fun hS ↦ hnotS ⟨_, hS, Int.toNat_of_nonneg (by omega)⟩,
          Int.toNat_of_nonneg (by omega)⟩
    have h2le : 2 ≤ diffSet.ncard := by
      rw [← Set.ncard_pair (by omega : (-2 : ℤ) ≠ ((2 * g - 7 : ℕ) : ℤ))]
      exact Set.ncard_le_ncard (Set.pair_subset hneg2 h2g7) hdiff_fin
    dsimp only [diffSet, C, Qinf] at h2le; omega
  exact ⟨hneg2, h2g7, hε_nn⟩

/-- **Remark 4.9**: for `g ≥ 4` (and either position of `β`), the curve
`C = mainCurve ...` of Theorem 3.3 satisfies `3 ≤ gon(C)`. -/
theorem three_le_singularGonality_mainCurve_ge_four
    (hfin : Module.finrank k k₂ = 2) {α : k₂} (hα : α ∉ Set.range (algebraMap k k₂))
    {g : ℕ} (hg4 : 4 ≤ g) {f : k[X]} (hdeg : f.natDegree = 2 * g + 1) (β : k₂) {y : F}
    (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    (h2 : (2 : k) ≠ 0) (hf : Squarefree f) (hβ : β ^ 2 = Polynomial.aeval α f)
    (hfα : Polynomial.aeval α f ≠ 0) {P : Place k F}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
    (ht : 1 ≤ P.ord (shiftedY hfin hα β y)) :
    let _ : (mainCurve hfin hα hdeg β hgen hy).IsCurveOver k :=
      isCurveOver_mainCurve hfin hα hdeg β hgen hy
    3 ≤ singularGonality k (mainCurve hfin hα hdeg β hgen hy) := by
  classical
  intro _
  let C := mainCurve hfin hα hdeg β hgen hy
  let Q := pointQ hfin hα hdeg β hgen hy P
  let Q' := pointQConj hfin hα hdeg β hgen hy P
  let Qinf := pointQInfty hfin hα hdeg β hgen hy
  let eC := mainCurveFunctionFieldEquiv hfin hα hdeg β hgen hy
  have hodd := odd_of_eq_two_mul_add_one hdeg
  let Pinf := placeInfty hodd hgen hy
  let PinfC := placeOfMainCurve hfin hα hdeg β hgen hy Pinf
  have huniInf := isUnibranch_pointQInfty hfin hα hdeg β hgen hy
  have hratInf := isRationalPoint_pointQInfty hfin hα hdeg β hgen hy
  have hPinf_br : PinfC ∈ branches k C Qinf := (mem_branches_mainCurve_iff _ _ _ _ _ _ _ _).mpr rfl
  have hPinf_all : ∀ B ∈ branches k C Qinf, B.degree = 1 := fun B hB ↦ by
    rw [((isUnibranch_def Qinf).mp huniInf).1 hB hPinf_br]
    dsimp only [PinfC]; rw [placeOfMainCurve_def, Place.degree_map, degree_placeInfty]
  have hQneInf : Q ≠ Qinf := pointQ_ne_pointQInfty hfin hα hdeg β hgen hy hP
  have hQ'neInf : Q' ≠ Qinf := pointQConj_ne_pointQInfty hfin hα hdeg β hgen hy hP
  have hQneQ' : Q ≠ Q' :=
    pointQ_ne_pointQConj hfin hα hdeg β hgen hy hP h2 (by omega) hf hβ hfα ht
  have hPbr : placeOfMainCurve hfin hα hdeg β hgen hy P ∈ branches k C Q :=
    (mem_branches_mainCurve_iff _ _ _ _ _ _ _ _).mpr rfl
  have hP'br : placeOfMainCurve hfin hα hdeg β hgen hy (conjugatePlace hodd hgen hy P) ∈
      branches k C Q' := (mem_branches_mainCurve_iff _ _ _ _ _ _ _ _).mpr rfl
  let xC : C.functionField := eC.symm (coordX k F)
  have hxC0 : xC ≠ 0 := (_root_.map_ne_zero _).mpr coordX_ne_zero
  have hεInf_x : 0 ≤ localGonalityDiscrepancy k C Qinf xC :=
    (neg_two_and_two_mul_sub_seven_mem_valueSet_sdiff_of_ge_four hfin hα hg4 hdeg β hgen hy).2.2
  have hx_intP : xC ∈ (placeOfMainCurve hfin hα hdeg β hgen hy P).integers := by
    rw [placeOfMainCurve_def, Place.mem_integers_map_iff, AlgEquiv.symm_symm,
      AlgEquiv.apply_symm_apply]
    exact coordX_mem_integers_of_ne_placeInfty hodd hgen hy
      (ne_placeInfty_of_restrict_eq_minpoly hfin hodd hgen hy hP)
  have hx_notQ : xC ∉ localSubring k C Q :=
    (cor_standardfunctions_pointQ hfin hα hdeg β hgen hy hP h2 (by omega) hf hβ hfα ht).1
  have hgeom_pos : 1 ≤ genus k C.functionField := by
    rw [← geometricGenus_def, geometricGenus_mainCurve hfin hα hdeg β hgen hy h2 hf]; omega
  have hhexC := isIntegrallyClosedIn_mainCurve hfin hα hdeg β hgen hy
  by_cases hβm : β ∈ Set.range (algebraMap k k₂)
  · obtain ⟨hnsQ, hnsQ', hsing_if, -, -, -⟩ :=
      thm_construction_d hfin hα hdeg β hgen hy hP h2 (by omega) hf hβ hfα ht hβm
    have hsing : singularLocus k C = {Q, Q', Qinf} := by
      rw [hsing_if]; exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hg4) h
    have hfinS : (finite_singularLocus (k := k) (X := C)).toFinset = {Q, Q', Qinf} := by
      ext X; rw [Set.Finite.mem_toFinset, hsing]; simp
    have hεQ : localGonalityDiscrepancy k C Q xC = 1 :=
      (localGonalityDiscrepancy_of_isNonSplit hnsQ hPbr xC).1 ⟨hx_intP, hx_notQ⟩
    have hx_intP' : xC ∈
        (placeOfMainCurve hfin hα hdeg β hgen hy (conjugatePlace hodd hgen hy P)).integers := by
      rw [placeOfMainCurve_def, Place.mem_integers_map_iff, AlgEquiv.symm_symm,
        AlgEquiv.apply_symm_apply]
      exact coordX_mem_integers_of_ne_placeInfty hodd hgen hy
        (conjugate_ne_placeInfty hfin hodd hgen hy hP)
    have hεQ' : localGonalityDiscrepancy k C Q' xC = 1 :=
      (localGonalityDiscrepancy_of_isNonSplit hnsQ' hP'br xC).1 ⟨hx_intP',
        (cor_standardfunctions_pointQConj hfin hα hdeg β hgen hy hP h2 (by omega) hf hβ hfα ht
          hβm).1⟩
    refine three_le_singularGonality_of_coordX_degree_ge_three eC (by omega) h2 hf hdeg hgen hy
      hhexC hgeom_pos (fun R hR ↦ ?_) ?_
    · rw [hsing] at hR; rcases hR with rfl | rfl | rfl
      exacts [Or.inl hnsQ, Or.inl hnsQ', Or.inr ⟨hratInf, huniInf, hPinf_all⟩]
    · rw [degree_adjoinOneDivisor_eq hxC0, hfinS, Finset.sum_insert (by simp [hQneQ', hQneInf]),
        Finset.sum_pair hQ'neInf, degree_poles_coordX_algEquiv eC hdeg hgen hy hxC0, hεQ, hεQ']
      omega
  · obtain ⟨hnsQ, hsing_if, -, -, -⟩ :=
      thm_construction_c hfin hα hdeg β hgen hy hP h2 (by omega) hf hβ hfα ht hβm
    have hsing : singularLocus k C = {Q, Qinf} := by
      rw [hsing_if]; exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hg4) h
    have hfinS : (finite_singularLocus (k := k) (X := C)).toFinset = {Q, Qinf} := by
      ext X; rw [Set.Finite.mem_toFinset, hsing]; simp
    have hεQ : localGonalityDiscrepancy k C Q xC = 1 :=
      (localGonalityDiscrepancy_of_isNonSplit hnsQ hPbr xC).1 ⟨hx_intP, hx_notQ⟩
    refine three_le_singularGonality_of_coordX_degree_ge_three eC (by omega) h2 hf hdeg hgen hy
      hhexC hgeom_pos (fun R hR ↦ ?_) ?_
    · rw [hsing] at hR; rcases hR with rfl | rfl
      exacts [Or.inl hnsQ, Or.inr ⟨hratInf, huniInf, hPinf_all⟩]
    · rw [degree_adjoinOneDivisor_eq hxC0, hfinS, Finset.sum_pair hQneInf,
        degree_poles_coordX_algEquiv eC hdeg hgen hy hxC0, hεQ]
      omega

/-! ### Section 7: Theorem 4.11 and Remark 4.14 — Genus `g = 2`, `β ∈ k` Characterization -/

/-- **Theorem 4.11**: for `g = 2` and `β ∈ k`, the curve `C = mainCurve ...`
has `gon(C) = 3` if and only if there exists an effective divisor `D` of degree `3` on `C̃` such
that `D ~ P + R₁` and `D ~ P⁻ + R₂` for some rational places `R₁, R₂`, while `D ≁ W + R` for
every rational place `R` (where `W` is any canonical divisor on `C̃`). -/
theorem singularGonality_mainCurve_genus_two_eq_three_iff
    (hfin : Module.finrank k k₂ = 2) {α : k₂} (hα : α ∉ Set.range (algebraMap k k₂))
    {f : k[X]} (hdeg : f.natDegree = 5) (β : k₂) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    (h2 : (2 : k) ≠ 0) (hf : Squarefree f) (hβ : β ^ 2 = Polynomial.aeval α f)
    (hfα : Polynomial.aeval α f ≠ 0) (hβmem : β ∈ Set.range (algebraMap k k₂))
    {P : Place k F}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
    (ht : 1 ≤ P.ord (shiftedY hfin hα β y))
    {W : Divisor k F}
    (hW : (Place.orderSystem (isFunctionField_of_oddModel
        (odd_of_eq_two_mul_add_one (g := 2) hdeg) hgen hy)).divisorClass W =
      canonicalClass (isFunctionField_of_oddModel
        (odd_of_eq_two_mul_add_one (g := 2) hdeg) hgen hy)
        (isIntegrallyClosedIn_of_oddModel (odd_of_eq_two_mul_add_one (g := 2) hdeg) hgen hy)) :
    let _ : (mainCurve hfin hα (g := 2) hdeg β hgen hy).IsCurveOver k :=
      isCurveOver_mainCurve hfin hα (g := 2) hdeg β hgen hy
    let hodd := odd_of_eq_two_mul_add_one (g := 2) hdeg
    let hF := isFunctionField_of_oddModel hodd hgen hy
    singularGonality k (mainCurve hfin hα (g := 2) hdeg β hgen hy) = 3 ↔
      ∃ D : Divisor k F, 0 ≤ D ∧ D.degree = 3 ∧
        (∃ R₁ : Place k F, R₁.degree = 1 ∧
          (Place.orderSystem hF).LinearlyEquivalent D
            (WeilDivisor.ofPoint P + WeilDivisor.ofPoint R₁)) ∧
        (∃ R₂ : Place k F, R₂.degree = 1 ∧
          (Place.orderSystem hF).LinearlyEquivalent D
            (WeilDivisor.ofPoint (conjugatePlace hodd hgen hy P) + WeilDivisor.ofPoint R₂)) ∧
        (∀ R : Place k F, R.degree = 1 →
          ¬ (Place.orderSystem hF).LinearlyEquivalent D (W + WeilDivisor.ofPoint R)) := by
  classical
  intro _ hodd hF
  let C := mainCurve hfin hα (g := 2) hdeg β hgen hy
  let Q := pointQ hfin hα (g := 2) hdeg β hgen hy P
  let Q' := pointQConj hfin hα (g := 2) hdeg β hgen hy P
  let eC := mainCurveFunctionFieldEquiv hfin hα (g := 2) hdeg β hgen hy
  have hexF := isIntegrallyClosedIn_of_oddModel hodd hgen hy
  have hgF : genus k F = 2 := genus_eq_of_oddModel (g := 2) hdeg hgen hy h2 hf
  have hPdeg : P.degree = 2 :=
    (degree_eq_two_and_fibre_over_minpoly h2 hfin hα (g := 2) (by omega) hf hdeg hβ hfα hgen hy
      hP).1
  have hP'deg : (conjugatePlace hodd hgen hy P).degree = 2 := by
    rw [degree_conjugatePlace, hPdeg]
  obtain ⟨hnsQ, hnsQ', hsing_if, -, -, -⟩ :=
    thm_construction_d hfin hα (g := 2) hdeg β hgen hy hP h2 (by omega) hf hβ hfα ht hβmem
  have hsing : singularLocus k C = {Q, Q'} := by
    rw [hsing_if]; exact ite_eq_right_iff.mpr fun h ↦ by omega
  have hfinS : (finite_singularLocus (k := k) (X := C)).toFinset = {Q, Q'} := by
    ext X; rw [Set.Finite.mem_toFinset, hsing]; simp
  have hQneQ' : Q ≠ Q' :=
    pointQ_ne_pointQConj hfin hα (g := 2) hdeg β hgen hy hP h2 (by omega) hf hβ hfα ht
  have hPbr : P.map eC.symm ∈ branches k C Q := by
    rw [← placeOfMainCurve_def]
    exact (mem_branches_mainCurve_iff hfin hα (g := 2) hdeg β hgen hy Q P).mpr rfl
  have hP'br : (conjugatePlace hodd hgen hy P).map eC.symm ∈ branches k C Q' := by
    rw [← placeOfMainCurve_def]
    exact (mem_branches_mainCurve_iff hfin hα (g := 2) hdeg β hgen hy Q' _).mpr rfl
  have hdeg_x := degree_adjoinOneDivisor_coordX_eq_four_of_mem_range_two_three hfin hα (g := 2)
    le_rfl (by omega) hdeg β hgen hy h2 hf hβ hfα hβmem hP ht
  have h34 := singularGonality_mainCurve_genus_two_of_mem_range_mem hfin hα hdeg β hgen hy h2 hf
    hβ hfα hβmem hP ht
  change singularGonality k C = 3 ↔ _
  constructor
  · intro hgon3
    obtain ⟨fnC, hfnC_nc, -, hdeg_fnC⟩ :=
      exists_adjoinOneDivisor_realizing_gonality (k := k) (X := C)
    have hfnC0 : fnC ≠ 0 := ne_zero_of_notMem_range hfnC_nc
    have hpol_ge := two_le_degree_poles_of_genus_pos
      (Scheme.IsCurveOver.isFunctionField (k := k))
      (isIntegrallyClosedIn_mainCurve hfin hα (g := 2) hdeg β hgen hy)
      (by rw [← geometricGenus_def, geometricGenus_mainCurve hfin hα (g := 2) hdeg β hgen hy h2 hf]
          omega) hfnC_nc
    have hεQ_nn := localGonalityDiscrepancy_nonneg_of_isNonSplit hnsQ hPbr fnC
    have hεQ'_nn := localGonalityDiscrepancy_nonneg_of_isNonSplit hnsQ' hP'br fnC
    have hdeg_eq := hdeg_fnC
    rw [degree_adjoinOneDivisor_eq hfnC0, hfinS, Finset.sum_pair hQneQ', hgon3] at hdeg_eq
    have hpol_ne2 : Divisor.degree (Divisor.poles (Scheme.IsCurveOver.isFunctionField (k := k))
        (Units.mk0 fnC hfnC0)) ≠ 2 := fun h2p ↦ by
      have hmob := degree_adjoinOneDivisor_eq_coordX_of_degree_poles_eq_two eC (g := 2) le_rfl h2
        hf hdeg hgen hy hfnC_nc h2p
      rw [hdeg_fnC, hgon3, hdeg_x] at hmob; omega
    dsimp only [C, Q, Q'] at hdeg_eq hpol_ge hεQ_nn hεQ'_nn hpol_ne2
    have hpol3C : Divisor.degree (Divisor.poles (Scheme.IsCurveOver.isFunctionField (k := k))
        (Units.mk0 fnC hfnC0)) = 3 := by omega
    have hεQ0 : localGonalityDiscrepancy k C Q fnC = 0 := by dsimp only [C, Q]; omega
    have hεQ'0 : localGonalityDiscrepancy k C Q' fnC = 0 := by dsimp only [C, Q']; omega
    let fn : F := eC fnC
    have hfn0 : fn ≠ 0 := (_root_.map_ne_zero _).mpr hfnC0
    have hpol3 : Divisor.degree (Divisor.poles hF (Units.mk0 fn hfn0)) = 3 := by
      rw [degree_poles_algEquiv eC (Scheme.IsCurveOver.isFunctionField (k := k)) hF hfnC0]
      exact hpol3C
    have hD0 : 0 ≤ Divisor.poles hF (Units.mk0 fn hfn0) := Divisor.poles_nonneg hF _
    have hbpf : (Divisor.poles hF (Units.mk0 fn hfn0)).IsBasepointFree :=
      (dim_eq_two_and_isBasepointFree_iff_exists_poles_of_genus_eq_two hF hexF hgF hD0 hpol3).2.mpr
        ⟨fn, hfn0, rfl⟩
    refine ⟨Divisor.poles hF (Units.mk0 fn hfn0), hD0, hpol3,
      (ord_neg_or_residue_mem_range_iff_exists_linearlyEquivalent_add_of_genus_eq_two hF hexF hgF
        hfn0 hpol3 hPdeg).mp
        ((localGonalityDiscrepancy_eq_zero_iff_ord_neg_or_residue_of_isNonSplit_map eC hnsQ hPbr
          fnC).mp hεQ0),
      (ord_neg_or_residue_mem_range_iff_exists_linearlyEquivalent_add_of_genus_eq_two hF hexF hgF
        hfn0 hpol3 hP'deg).mp
        ((localGonalityDiscrepancy_eq_zero_iff_ord_neg_or_residue_of_isNonSplit_map eC hnsQ' hP'br
          fnC).mp hεQ'0),
      (isBasepointFree_iff_not_linearlyEquivalent_canonical_add_of_genus_eq_two hF hexF hgF hD0
        hpol3 hW).mp hbpf⟩
  · rintro ⟨D, hD0, hD3, h1, h2', hcan⟩
    have hbpf : D.IsBasepointFree :=
      (isBasepointFree_iff_not_linearlyEquivalent_canonical_add_of_genus_eq_two hF hexF hgF hD0
        hD3 hW).mpr hcan
    obtain ⟨fn, hfn0, hDeq⟩ :=
      (dim_eq_two_and_isBasepointFree_iff_exists_poles_of_genus_eq_two hF hexF hgF hD0 hD3).2.mp
        hbpf
    have hpol3 : Divisor.degree (Divisor.poles hF (Units.mk0 fn hfn0)) = 3 := hDeq ▸ hD3
    have hfn_nc : fn ∉ Set.range (algebraMap k F) := fun ⟨c, hc⟩ ↦ by
      have hpr0 : Divisor.principal hF (Units.mk0 fn hfn0) = 0 :=
        Divisor.principal_eq_zero_of_isAlgebraic hF (hc ▸ isAlgebraic_algebraMap c)
      have hpol0 : Divisor.poles hF (Units.mk0 fn hfn0) = 0 := by
        ext R; rw [Divisor.coeff_poles, WeilDivisor.coeff_zero, Units.val_mk0]
        have hcR := congrArg (fun E : Divisor k F ↦ E.coeff R) hpr0
        rw [Divisor.coeff_principal, WeilDivisor.coeff_zero, Units.val_mk0] at hcR; simp [hcR]
      rw [hpol0, Divisor.degree_zero] at hpol3; norm_num at hpol3
    let fnC : C.functionField := eC.symm fn
    have hfnC_nc : fnC ∉ Set.range (algebraMap k C.functionField) :=
      (notMem_range_algEquiv_symm_iff eC fn).mpr hfn_nc
    have hfnC0 : fnC ≠ 0 := ne_zero_of_notMem_range hfnC_nc
    have hεQ0 : localGonalityDiscrepancy k C Q fnC = 0 :=
      (localGonalityDiscrepancy_eq_zero_iff_ord_neg_or_residue_of_isNonSplit_map eC hnsQ hPbr
        fnC).mpr (by
          rw [AlgEquiv.apply_symm_apply]
          exact (ord_neg_or_residue_mem_range_iff_exists_linearlyEquivalent_add_of_genus_eq_two hF
            hexF hgF hfn0 hpol3 hPdeg).mpr (hDeq ▸ h1))
    have hεQ'0 : localGonalityDiscrepancy k C Q' fnC = 0 :=
      (localGonalityDiscrepancy_eq_zero_iff_ord_neg_or_residue_of_isNonSplit_map eC hnsQ' hP'br
        fnC).mpr (by
          rw [AlgEquiv.apply_symm_apply]
          exact (ord_neg_or_residue_mem_range_iff_exists_linearlyEquivalent_add_of_genus_eq_two hF
            hexF hgF hfn0 hpol3 hP'deg).mpr (hDeq ▸ h2'))
    have hdeg_fnC : (adjoinOneDivisor k C fnC).degree = 3 := by
      rw [degree_adjoinOneDivisor_eq hfnC0, hfinS, Finset.sum_pair hQneQ',
        degree_poles_algEquiv_symm eC (Scheme.IsCurveOver.isFunctionField (k := k)) hF hfn0,
        hpol3, hεQ0, hεQ'0]; norm_num
    have hle3 : (singularGonality k C : ℤ) ≤ 3 :=
      hdeg_fnC ▸ singularGonality_le_degree_adjoinOneDivisor (k := k) (X := C) hfnC_nc
    dsimp only [C] at hle3 ⊢; omega

/-- **Theorem 4.11** (complementary clause): when no effective degree-`3`
divisor satisfies the conditions of Theorem 4.11, `gon(C) = 4`. -/
theorem singularGonality_mainCurve_genus_two_eq_four_of_not
    (hfin : Module.finrank k k₂ = 2) {α : k₂} (hα : α ∉ Set.range (algebraMap k k₂))
    {f : k[X]} (hdeg : f.natDegree = 5) (β : k₂) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    (h2 : (2 : k) ≠ 0) (hf : Squarefree f) (hβ : β ^ 2 = Polynomial.aeval α f)
    (hfα : Polynomial.aeval α f ≠ 0) (hβmem : β ∈ Set.range (algebraMap k k₂))
    {P : Place k F}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
    (ht : 1 ≤ P.ord (shiftedY hfin hα β y))
    {W : Divisor k F}
    (hW : (Place.orderSystem (isFunctionField_of_oddModel
        (odd_of_eq_two_mul_add_one (g := 2) hdeg) hgen hy)).divisorClass W =
      canonicalClass (isFunctionField_of_oddModel
        (odd_of_eq_two_mul_add_one (g := 2) hdeg) hgen hy)
        (isIntegrallyClosedIn_of_oddModel (odd_of_eq_two_mul_add_one (g := 2) hdeg) hgen hy))
    (hnot : ¬ ∃ D : Divisor k F, 0 ≤ D ∧ D.degree = 3 ∧
      (∃ R₁ : Place k F, R₁.degree = 1 ∧
        (Place.orderSystem (isFunctionField_of_oddModel
          (odd_of_eq_two_mul_add_one (g := 2) hdeg) hgen hy)).LinearlyEquivalent D
          (WeilDivisor.ofPoint P + WeilDivisor.ofPoint R₁)) ∧
      (∃ R₂ : Place k F, R₂.degree = 1 ∧
        (Place.orderSystem (isFunctionField_of_oddModel
          (odd_of_eq_two_mul_add_one (g := 2) hdeg) hgen hy)).LinearlyEquivalent D
          (WeilDivisor.ofPoint (conjugatePlace (odd_of_eq_two_mul_add_one (g := 2) hdeg) hgen hy P)
            + WeilDivisor.ofPoint R₂)) ∧
      (∀ R : Place k F, R.degree = 1 →
        ¬ (Place.orderSystem (isFunctionField_of_oddModel
          (odd_of_eq_two_mul_add_one (g := 2) hdeg) hgen hy)).LinearlyEquivalent D
          (W + WeilDivisor.ofPoint R))) :
    let _ : (mainCurve hfin hα (g := 2) hdeg β hgen hy).IsCurveOver k :=
      isCurveOver_mainCurve hfin hα (g := 2) hdeg β hgen hy
    singularGonality k (mainCurve hfin hα (g := 2) hdeg β hgen hy) = 4 := by
  intro _
  have h34 := singularGonality_mainCurve_genus_two_of_mem_range_mem hfin hα hdeg β hgen hy h2 hf
    hβ hfα hβmem hP ht
  have hiff := singularGonality_mainCurve_genus_two_eq_three_iff hfin hα hdeg β hgen hy h2 hf hβ
    hfα hβmem hP ht hW
  exact h34.resolve_left (fun h3 ↦ hnot (hiff.mp h3))

/-- **Remark 4.14**: for a genus-`2` odd-degree model with
`β ∈ k`, if `P_∞` is the unique rational place of `C̃`, then `gon(C) = 4`. -/
theorem singularGonality_mainCurve_genus_two_eq_four_of_rationalPlaces_eq_singleton
    (hfin : Module.finrank k k₂ = 2) {α : k₂} (hα : α ∉ Set.range (algebraMap k k₂))
    {f : k[X]} (hdeg : f.natDegree = 5) (β : k₂) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    (h2 : (2 : k) ≠ 0) (hf : Squarefree f) (hβ : β ^ 2 = Polynomial.aeval α f)
    (hfα : Polynomial.aeval α f ≠ 0) (hβmem : β ∈ Set.range (algebraMap k k₂))
    {P : Place k F}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
    (ht : 1 ≤ P.ord (shiftedY hfin hα β y))
    (huniq : {R : Place k F | R.degree = 1} =
      {placeInfty (odd_of_eq_two_mul_add_one (g := 2) hdeg) hgen hy}) :
    let _ : (mainCurve hfin hα (g := 2) hdeg β hgen hy).IsCurveOver k :=
      isCurveOver_mainCurve hfin hα (g := 2) hdeg β hgen hy
    singularGonality k (mainCurve hfin hα (g := 2) hdeg β hgen hy) = 4 := by
  intro _
  have hodd := odd_of_eq_two_mul_add_one (g := 2) hdeg
  have hF := isFunctionField_of_oddModel hodd hgen hy
  have hexF := isIntegrallyClosedIn_of_oddModel hodd hgen hy
  have hgF : genus k F = 2 := genus_eq_of_oddModel (g := 2) hdeg hgen hy h2 hf
  have hW : (Place.orderSystem hF).divisorClass
      ((2 : ℤ) • WeilDivisor.ofPoint (placeInfty hodd hgen hy)) = canonicalClass hF hexF := by
    have hx_rank : Module.finrank k⟮coordX k F⟯ F = 2 := by
      rw [coordX_def, finrank_adjoin_algebraMap_X, finrank_ratFunc_eq_two_of_oddModel hodd hgen hy]
    have hc := divisorClass_sub_one_zsmul_poles_eq_canonicalClass hF hexF
      (transcendental_coordX (k := k) (F := F)) hx_rank
    rwa [hgF, Nat.cast_ofNat, show (2 - 1 : ℤ) = 1 by norm_num, one_zsmul,
      poles_coordX hodd hgen hy hF] at hc
  exact singularGonality_mainCurve_genus_two_eq_four_of_not hfin hα hdeg β hgen hy h2 hf hβ hfα
    hβmem hP ht hW fun ⟨D, hD0, hD3, h1, h2', _⟩ ↦
      not_exists_trigonal_divisor_of_rationalPlaces_eq_singleton h2 hfin hα hf hdeg hβ hfα hgen hy
        hP huniq ⟨D, hD0, hD3, h1, h2'⟩

end MainTheorems

end Papers.arxiv_2609_22557
