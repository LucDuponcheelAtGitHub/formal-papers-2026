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

public import Papers.arxiv_2609_22557.SingularCurves
public import TauCeti.FieldTheory.FunctionField.Divisor.Principal

import Mathlib.RingTheory.FractionalIdeal.Operations
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.Place.Approximation
import TauCeti.FieldTheory.FunctionField.Place.Filtration
import TauCeti.LinearAlgebra.Dimension.Tower

/-!
# By-Product Divisors, Linear Systems, Singular Gonality, and Local Discrepancy

This module formalizes Sections 4.1–4.2 and Lemma 4.7 of Hilario, Salomão, and Martins
(arXiv:2609.22557v3): Stöhr–Carvalho by-product divisors (fractional ideal sheaves on an integral
proper curve), local and global degrees, invariance of degree under linear equivalence, linear
systems (`g^r_d`), free and base-point-free systems, removable and non-removable base points,
singular gonality, the normalized-pencil lemma (Lemma 4.2), Möbius invariance of `𝒪⟨1, f⟩`, the
degree decomposition formula for `𝒪⟨1, f⟩` (Proposition 4.3), regularity and linkage at non-split
singularities (Lemmas 4.4 and 4.6), and the ordinary-cusp discrepancy analysis (Lemma 4.7).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace TauCeti TauCeti.AlgebraicGeometry

namespace Papers.arxiv_2609_22557

universe u

/-! ### Shared Curve-Branch Helpers -/

section SharedHelpers
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]

private def placeOfCodim (P : Place k X.functionField) : CodimensionOnePoint X :=
  ⟨curveNormalizationHom X ((normalizationEquivPlace k X).symm P : curveNormalization X),
    coheight_curveNormalizationHom_eq_one (k := k) (X := X) _
      ((normalizationEquivPlace k X).symm P).2⟩
private theorem mem_branches_iff_placeOfCodim_eq (Q : CodimensionOnePoint X)
    (P : Place k X.functionField) : P ∈ branches k X Q ↔ placeOfCodim (k := k) P = Q :=
  (mem_branches_iff_curveNormalizationHom_symm Q P).trans
    (Subtype.ext_iff (a1 := placeOfCodim (k := k) P) (a2 := Q)).symm
private theorem branches_toFinset_eq_singleton {Q : CodimensionOnePoint X}
    {P : Place k X.functionField} (huni : IsUnibranch k X Q) (hP : P ∈ branches k X Q) :
    (branches_finite (k := k) Q).toFinset = {P} := by
  ext P'; rw [Set.Finite.mem_toFinset, Finset.mem_singleton]
  exact ⟨fun hP' ↦ ((isUnibranch_def Q).mp huni).1 hP' hP, fun h ↦ h ▸ hP⟩
private theorem integralClosureLocal_eq_integers_unibranch {Q : CodimensionOnePoint X}
    {P : Place k X.functionField} (huni : IsUnibranch k X Q) (hP : P ∈ branches k X Q) :
    (integralClosureLocal k X Q : Set X.functionField) = (P.integers : Set X.functionField) := by
  rw [integralClosureLocal_eq_iInf_branches]; ext z; simp only [Set.mem_iInter, SetLike.mem_coe]
  exact ⟨fun h ↦ h P hP, fun h P' hP' ↦ ((isUnibranch_def Q).mp huni).1 hP' hP ▸ h⟩
private theorem localSubring_eq_integers_of_smooth {Q : CodimensionOnePoint X}
    (hQ : Q ∉ singularLocus k X) {P : Place k X.functionField} (hP : P ∈ branches k X Q) :
    (localSubring k X Q : Set X.functionField) = (P.integers : Set X.functionField) := by
  have hδ := Nat.eq_zero_of_not_pos ((mem_singularLocus_iff Q).not.mp hQ)
  rw [(singularityDegree_eq_zero_iff Q).mp hδ]
  exact integralClosureLocal_eq_integers_unibranch (branches_of_singularityDegree_eq_zero Q hδ).1 hP
private theorem finite_codimOne_branch_ord_ne_zero (h : X.functionField) :
    {Q : CodimensionOnePoint X | ∃ P ∈ branches k X Q, P.ord h ≠ 0}.Finite :=
  ((Place.finite_setOf_ord_ne_zero (Scheme.IsCurveOver.isFunctionField (k := k)) h).image
    (placeOfCodim (k := k))).subset
    fun Q ⟨P, hP, hord⟩ ↦ ⟨P, hord, (mem_branches_iff_placeOfCodim_eq Q P).mp hP⟩
private theorem finrank_quotient_submoduleOf_tower {p q r : Submodule k X.functionField}
    (hpq : p ≤ q) (hqr : q ≤ r) (hfin : FiniteDimensional k (↥r ⧸ p.submoduleOf r)) :
    FiniteDimensional k (↥q ⧸ p.submoduleOf q) ∧ FiniteDimensional k (↥r ⧸ q.submoduleOf r) ∧
      Module.finrank k (↥r ⧸ p.submoduleOf r) =
        Module.finrank k (↥q ⧸ p.submoduleOf q) + Module.finrank k (↥r ⧸ q.submoduleOf r) := by
  have hrank := TauCeti.rank_quotient_submoduleOf_tower hpq hqr
  have hlt := Module.rank_lt_aleph0_iff.mpr hfin
  have hlt1 := lt_of_le_of_lt (hrank ▸ le_self_add) hlt
  have hlt2 := lt_of_le_of_lt (hrank ▸ le_add_self) hlt
  refine ⟨Module.rank_lt_aleph0_iff.mp hlt1, Module.rank_lt_aleph0_iff.mp hlt2, ?_⟩
  simp only [Module.finrank, hrank]; exact Cardinal.toNat_add hlt1 hlt2
private theorem ord_nonneg_of_mem_localSubring {Q : CodimensionOnePoint X}
    {P : Place k X.functionField} (hP : P ∈ branches k X Q) {z : X.functionField}
    (hz : z ∈ localSubring k X Q) : 0 ≤ P.ord z :=
  P.mem_integers_iff_ord_nonneg.mp (((mem_branches_iff Q P).mp hP).1 hz)
private theorem exists_frac_localSubring (Q : CodimensionOnePoint X) (h : X.functionField) :
    ∃ (a b : localSubring k X Q), (b : X.functionField) ≠ 0 ∧
      h * (b : X.functionField) = (a : X.functionField) := by
  have : IsFractionRing (localSubring k X Q) X.functionField := isFractionRing_localSubring Q
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (localSubring k X Q)) h
  exact ⟨a, b.1, fun h0 ↦ nonZeroDivisors.ne_zero b.2 (Subtype.ext h0), hab⟩
private theorem sum_codim_branches_eq_sum_places {S_P : Finset (Place k X.functionField)}
    {S_Q : Finset (CodimensionOnePoint X)} (hmap : ∀ P ∈ S_P, placeOfCodim (k := k) P ∈ S_Q)
    (g : Place k X.functionField → ℤ) (hzero : ∀ P, P ∉ S_P → g P = 0) :
    ∑ Q ∈ S_Q, ∑ P ∈ (branches_finite (k := k) Q).toFinset, g P = ∑ P ∈ S_P, g P := by
  classical
  rw [Finset.sum_congr rfl fun Q _ ↦ (Finset.sum_subset_zero_on_sdiff
        (fun P hP ↦ (branches_finite (k := k) Q).mem_toFinset.mpr
          ((mem_branches_iff_placeOfCodim_eq Q P).mpr (Finset.mem_filter.mp hP).2))
        (fun P hP ↦ hzero P fun hPS ↦ (Finset.mem_sdiff.mp hP).2 (Finset.mem_filter.mpr
          ⟨hPS, (mem_branches_iff_placeOfCodim_eq Q P).mp
            ((branches_finite (k := k) Q).mem_toFinset.mp (Finset.mem_sdiff.mp hP).1)⟩))
        (fun _ _ ↦ rfl)).symm]
  exact Finset.sum_fiberwise_of_maps_to (f := g) (g := placeOfCodim (k := k)) hmap
private theorem mem_localSubring_of_smooth_ord_nonneg {Q : CodimensionOnePoint X}
    (hQ : Q ∉ singularLocus k X) {P : Place k X.functionField} (hP : P ∈ branches k X Q)
    {z : X.functionField} (hz : 0 ≤ P.ord z) : z ∈ localSubring k X Q :=
  (Set.ext_iff.mp (localSubring_eq_integers_of_smooth hQ hP) z).mpr
    (P.mem_integers_iff_ord_nonneg.mpr hz)
end SharedHelpers

/-! ### Section 1: By-Product Divisors and Local/Global Degree -/

section ByProductDivisors
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
variable (k X) in
/-- A Stöhr–Carvalho **by-product divisor** on an integral curve `X / k` assigns a nonzero
fractional ideal `D_Q ⊆ k(X)` of `𝒪_{X,Q}` to every `Q`, equal to `𝒪_{X,Q}` almost everywhere. -/
@[ext] structure ByProductDivisor [IsIntegral X] where
  /-- The fractional ideal stalk `D_Q ⊆ k(X)` at `Q`. -/
  stalk : ∀ Q : CodimensionOnePoint X, Submodule (localSubring k X Q) X.functionField
  /-- Each stalk `D_Q` contains a nonzero element. -/
  exists_ne_zero : ∀ Q : CodimensionOnePoint X, ∃ a ∈ stalk Q, a ≠ 0
  /-- Each stalk `D_Q` has a nonzero denominator in `𝒪_{X,Q}`. -/
  exists_denom : ∀ Q : CodimensionOnePoint X,
    ∃ d ∈ localSubring k X Q, d ≠ 0 ∧ ∀ z ∈ stalk Q, d * z ∈ localSubring k X Q
  /-- Almost all stalks equal `𝒪_{X,Q}`. -/
  finite_support : {Q : CodimensionOnePoint X | stalk Q ≠ 1}.Finite

namespace ByProductDivisor
section BasicOps
variable [IsIntegral X]
theorem mem_one_stalk_iff (Q : CodimensionOnePoint X) (z : X.functionField) :
    z ∈ (1 : Submodule (localSubring k X Q) X.functionField) ↔ z ∈ localSubring k X Q := by
  rw [Submodule.mem_one]; exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.2, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩
theorem one_stalk_restrictScalars (Q : CodimensionOnePoint X) :
    (1 : Submodule (localSubring k X Q) X.functionField).restrictScalars k =
      (localSubring k X Q).toSubmodule := Submodule.ext (mem_one_stalk_iff Q)
variable (k X) in
/-- The structure sheaf `𝒪 = ∏_Q 𝒪_{X,Q}` as a by-product divisor. -/
def structureSheaf : ByProductDivisor k X where
  stalk _ := 1
  exists_ne_zero Q := ⟨1, (mem_one_stalk_iff Q 1).mpr (localSubring k X Q).one_mem, one_ne_zero⟩
  exists_denom Q := ⟨1, (localSubring k X Q).one_mem, one_ne_zero, fun z hz ↦ by
    rw [one_mul]; exact (mem_one_stalk_iff Q z).mp hz⟩
  finite_support := by simp
instance : One (ByProductDivisor k X) := ⟨structureSheaf k X⟩
@[simp] theorem stalk_structureSheaf (Q : CodimensionOnePoint X) :
    (structureSheaf k X).stalk Q = 1 := by rfl
@[simp] theorem stalk_one (Q : CodimensionOnePoint X) :
    (1 : ByProductDivisor k X).stalk Q = 1 := by rfl
instance : PartialOrder (ByProductDivisor k X) where
  le D E := ∀ Q, D.stalk Q ≤ E.stalk Q
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 Q := (h1 Q).trans (h2 Q)
  le_antisymm _ _ h1 h2 := ByProductDivisor.ext (funext fun Q ↦ le_antisymm (h1 Q) (h2 Q))
theorem le_def {D E : ByProductDivisor k X} : D ≤ E ↔ ∀ Q, D.stalk Q ≤ E.stalk Q := by rfl
instance : Mul (ByProductDivisor k X) where
  mul D E :=
    { stalk := fun Q ↦ D.stalk Q * E.stalk Q
      exists_ne_zero := fun Q ↦ let ⟨a, ha, ha0⟩ := D.exists_ne_zero Q
        let ⟨b, hb, hb0⟩ := E.exists_ne_zero Q
        ⟨a * b, Submodule.mul_mem_mul ha hb, mul_ne_zero ha0 hb0⟩
      exists_denom := fun Q ↦ by
        obtain ⟨d₁, hd₁R, hd₁0, hD⟩ := D.exists_denom Q
        obtain ⟨d₂, hd₂R, hd₂0, hE⟩ := E.exists_denom Q
        exact ⟨d₁ * d₂, (localSubring k X Q).mul_mem hd₁R hd₂R, mul_ne_zero hd₁0 hd₂0,
          fun z hz ↦ Submodule.mul_induction_on hz (fun x hx y hy ↦ by
              rw [show d₁ * d₂ * (x * y) = (d₁ * x) * (d₂ * y) by ring]
              exact (localSubring k X Q).mul_mem (hD x hx) (hE y hy))
            (fun _ _ hx hy ↦ by rw [mul_add]; exact (localSubring k X Q).add_mem hx hy)⟩
      finite_support := (D.finite_support.union E.finite_support).subset fun Q hQ ↦ by
        by_contra hnot
        rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_not, not_not] at hnot
        exact hQ (by simp [hnot.1, hnot.2]) }
@[simp] theorem stalk_mul (D E : ByProductDivisor k X) (Q : CodimensionOnePoint X) :
    (D * E).stalk Q = D.stalk Q * E.stalk Q := by rfl
theorem mul_comm_divisor (D E : ByProductDivisor k X) : D * E = E * D :=
  ByProductDivisor.ext (funext fun Q ↦ mul_comm (D.stalk Q) (E.stalk Q))
theorem mul_assoc_divisor (D E F : ByProductDivisor k X) : D * E * F = D * (E * F) :=
  ByProductDivisor.ext (funext fun Q ↦ mul_assoc (D.stalk Q) (E.stalk Q) (F.stalk Q))
theorem one_mul_divisor (D : ByProductDivisor k X) : 1 * D = D :=
  ByProductDivisor.ext (funext fun Q ↦ one_mul (D.stalk Q))
theorem mul_one_divisor (D : ByProductDivisor k X) : D * 1 = D :=
  ByProductDivisor.ext (funext fun Q ↦ mul_one (D.stalk Q))
/-- The `k`-vector space `H^0(D) = ⋂_Q D_Q` of global sections of a by-product divisor `D`. -/
def globalSections (D : ByProductDivisor k X) : Submodule k X.functionField where
  carrier := {z : X.functionField | ∀ Q, z ∈ D.stalk Q}
  zero_mem' Q := (D.stalk Q).zero_mem
  add_mem' ha hb Q := (D.stalk Q).add_mem (ha Q) (hb Q)
  smul_mem' c _ ha Q := (D.stalk Q).smul_mem
    ⟨algebraMap k X.functionField c, (localSubring k X Q).algebraMap_mem c⟩ (ha Q)
@[simp] theorem mem_globalSections_iff (D : ByProductDivisor k X) (z : X.functionField) :
    z ∈ D.globalSections ↔ ∀ Q, z ∈ D.stalk Q := by rfl
theorem globalSections_mono {D E : ByProductDivisor k X} (h : D ≤ E) :
    D.globalSections ≤ E.globalSections := fun _ hz Q ↦ h Q (hz Q)
/-- The submodule `h⁻¹ • 𝒪_{X,Q}` of `k(X)` at a codimension-one point `Q`. -/
def principalStalk (Q : CodimensionOnePoint X) (h : X.functionField) :
    Submodule (localSubring k X Q) X.functionField := Submodule.span (localSubring k X Q) {h⁻¹}
theorem mem_principalStalk_iff (Q : CodimensionOnePoint X) {h : X.functionField} (hh : h ≠ 0)
    (z : X.functionField) : z ∈ principalStalk (k := k) Q h ↔ h * z ∈ localSubring k X Q := by
  rw [principalStalk, Submodule.mem_span_singleton]
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun hz ↦ ⟨⟨h * z, hz⟩, by
    change (h * z) * h⁻¹ = z; field_simp [hh]⟩⟩
  rw [← hr]; change h * ((r : X.functionField) * h⁻¹) ∈ localSubring k X Q
  rw [mul_left_comm, mul_inv_cancel₀ hh, mul_one]; exact r.2
theorem mem_mul_principalStalk_iff (Q : CodimensionOnePoint X)
    (M : Submodule (localSubring k X Q) X.functionField) {h : X.functionField} (hh : h ≠ 0)
    (z : X.functionField) : z ∈ M * principalStalk (k := k) Q h ↔ h * z ∈ M :=
  ⟨fun hz ↦ Submodule.mul_induction_on hz (fun x hx y hy ↦ by
      rw [show h * (x * y) = (h * y) * x by ring]
      exact M.smul_mem ⟨h * y, (mem_principalStalk_iff Q hh y).mp hy⟩ hx)
      (fun _ _ hx hy ↦ by rw [mul_add]; exact M.add_mem hx hy), fun hhz ↦ by
    rw [show z = (h * z) * h⁻¹ by rw [mul_comm, inv_mul_cancel_left₀ hh]]
    exact Submodule.mul_mem_mul hhz (Submodule.subset_span rfl)⟩
theorem one_lt_mul_principalStalk_iff (Q : CodimensionOnePoint X)
    {M : Submodule (localSubring k X Q) X.functionField} {s : X.functionField}
    (hs0 : s ≠ 0) (hsM : s ∈ M) :
    (1 : Submodule (localSubring k X Q) X.functionField) < M * principalStalk (k := k) Q s ↔
      M ≠ Submodule.span (localSubring k X Q) {s} := by
  have h1 : (1 : Submodule (localSubring k X Q) X.functionField) ≤
      M * principalStalk (k := k) Q s := fun z hz ↦ by
    rw [mem_mul_principalStalk_iff Q M hs0, mul_comm]
    exact M.smul_mem ⟨z, (mem_one_stalk_iff Q z).mp hz⟩ hsM
  have heq : M * principalStalk (k := k) Q s = 1 ↔ M = Submodule.span (localSubring k X Q) {s} :=
    ⟨fun h ↦ le_antisymm (fun z hz ↦ by
        have hmem : s⁻¹ * z ∈ localSubring k X Q := (mem_one_stalk_iff Q _).mp
          (by rwa [← h, mem_mul_principalStalk_iff Q M hs0, mul_inv_cancel_left₀ hs0])
        exact Submodule.mem_span_singleton.mpr ⟨⟨s⁻¹ * z, hmem⟩, by
          change (s⁻¹ * z) * s = z; rw [mul_comm, mul_inv_cancel_left₀ hs0]⟩)
        (Submodule.span_le.mpr (by simpa)),
      fun h ↦ le_antisymm (fun z hz ↦ by
        rw [mem_mul_principalStalk_iff Q M hs0, h, Submodule.mem_span_singleton] at hz
        obtain ⟨r, hr⟩ := hz
        have hzr : z = r.1 := mul_left_cancel₀ hs0 (by rw [← hr]; exact mul_comm _ s)
        exact (mem_one_stalk_iff Q z).mpr (hzr ▸ r.2)) h1⟩
  exact ⟨fun h ↦ heq.mpr.mt h.ne.symm, fun h ↦ lt_of_le_of_ne h1 (Ne.symm (heq.mp.mt h))⟩
end BasicOps

section PrincipalAndDegree
variable [X.IsCurveOver k]
variable (k X) in
/-- The **principal by-product divisor** `div(h) = ∏_Q h⁻¹ 𝒪_{X,Q}` of `h ∈ k(X)ˣ`. -/
def principal (h : X.functionField) (hh : h ≠ 0) : ByProductDivisor k X where
  stalk Q := principalStalk (k := k) Q h
  exists_ne_zero Q := ⟨h⁻¹, Submodule.subset_span rfl, inv_ne_zero hh⟩
  exists_denom Q := by
    obtain ⟨a, b, hb0, hab⟩ := exists_frac_localSubring (k := k) Q h
    refine ⟨a.1, a.2, fun h0 ↦ hh (mul_right_cancel₀ hb0 (by simpa [h0] using hab)), fun z hz ↦ ?_⟩
    rw [show (a : X.functionField) * z = (b : X.functionField) * (h * z) by rw [← hab]; ring]
    exact (localSubring k X Q).mul_mem b.2 ((mem_principalStalk_iff Q hh z).mp hz)
  finite_support := ((finite_singularLocus (k := k) (X := X)).union
      (finite_codimOne_branch_ord_ne_zero (k := k) (X := X) h)).subset fun Q hQ ↦ by
    by_contra hnot; rw [Set.mem_union, not_or] at hnot
    obtain ⟨P, hP⟩ := branches_nonempty (k := k) Q
    have hord0 : P.ord h = 0 := not_not.mp fun hne ↦ hnot.2 ⟨P, hP, hne⟩
    have hhR := mem_localSubring_of_smooth_ord_nonneg hnot.1 hP (by omega : 0 ≤ P.ord h)
    have hhinvR := mem_localSubring_of_smooth_ord_nonneg hnot.1 hP
      (by rw [P.ord_inv]; omega : 0 ≤ P.ord h⁻¹)
    refine hQ (Submodule.ext fun z ↦ ?_); rw [mem_principalStalk_iff Q hh, mem_one_stalk_iff]
    exact ⟨fun hhz ↦ by
        rw [← inv_mul_cancel_left₀ hh z]; exact (localSubring k X Q).mul_mem hhinvR hhz,
      (localSubring k X Q).mul_mem hhR⟩
@[simp] theorem mem_stalk_principal_iff {h : X.functionField} (hh : h ≠ 0)
    (Q : CodimensionOnePoint X) (z : X.functionField) :
    z ∈ (principal k X h hh).stalk Q ↔ h * z ∈ localSubring k X Q := mem_principalStalk_iff Q hh z
theorem mem_stalk_mul_principal_iff (D : ByProductDivisor k X) {h : X.functionField} (hh : h ≠ 0)
    (Q : CodimensionOnePoint X) (z : X.functionField) :
    z ∈ (D * principal k X h hh).stalk Q ↔ h * z ∈ D.stalk Q :=
  mem_mul_principalStalk_iff Q (D.stalk Q) hh z
theorem principal_one : principal k X (1 : X.functionField) one_ne_zero = 1 :=
  ByProductDivisor.ext (funext fun Q ↦ Submodule.ext fun z ↦ by
    rw [mem_stalk_principal_iff one_ne_zero, one_mul, stalk_one, mem_one_stalk_iff])
theorem principal_mul {h₁ h₂ : X.functionField} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) :
    principal k X (h₁ * h₂) (mul_ne_zero hh₁ hh₂) =
      principal k X h₁ hh₁ * principal k X h₂ hh₂ :=
  ByProductDivisor.ext (funext fun Q ↦ Submodule.ext fun z ↦ by
    rw [mem_stalk_mul_principal_iff, mem_stalk_principal_iff, mem_stalk_principal_iff,
      mul_assoc, mul_left_comm])
theorem principal_mul_inv {h : X.functionField} (hh : h ≠ 0) :
    principal k X h hh * principal k X h⁻¹ (inv_ne_zero hh) = 1 := by
  rw [← principal_mul, ← principal_one (k := k) (X := X)]; congr 1; exact mul_inv_cancel₀ hh
theorem one_le_mul_principal_of_mem_globalSections (D : ByProductDivisor k X) {s : X.functionField}
    (hs : s ∈ D.globalSections) (hs0 : s ≠ 0) : 1 ≤ D * principal k X s hs0 := fun Q z hz ↦ by
  rw [mem_stalk_mul_principal_iff, mul_comm]
  exact (D.stalk Q).smul_mem ⟨z, (mem_one_stalk_iff Q z).mp hz⟩ (hs Q)
/-- **Linear equivalence** of by-product divisors: `D ~ E` iff `D = E · div(h)` for some `h ≠ 0`. -/
def LinearlyEquivalent (D E : ByProductDivisor k X) : Prop :=
  ∃ (h : X.functionField) (hh : h ≠ 0), D = E * principal k X h hh
theorem linearlyEquivalent_refl (D : ByProductDivisor k X) : D.LinearlyEquivalent D :=
  ⟨1, one_ne_zero, by rw [principal_one, mul_one_divisor]⟩
theorem linearlyEquivalent_symm {D E : ByProductDivisor k X} (h : D.LinearlyEquivalent E) :
    E.LinearlyEquivalent D := let ⟨f, hf0, hf⟩ := h
  ⟨f⁻¹, inv_ne_zero hf0, by rw [hf, mul_assoc_divisor, principal_mul_inv, mul_one_divisor]⟩
theorem linearlyEquivalent_trans {D E F : ByProductDivisor k X}
    (h1 : D.LinearlyEquivalent E) (h2 : E.LinearlyEquivalent F) : D.LinearlyEquivalent F :=
  let ⟨f₁, hf₁, h₁⟩ := h1; let ⟨f₂, hf₂, h₂⟩ := h2
  ⟨f₂ * f₁, mul_ne_zero hf₂ hf₁, by rw [h₁, h₂, principal_mul, mul_assoc_divisor]⟩

/-! #### Local CRT filtration engine and `localDegree` -/

private theorem finrank_quotient_iInf_filtration (B : Finset (Place k X.functionField))
    (a b : Place k X.functionField → ℤ) (hab : ∀ P ∈ B, a P ≤ b P) :
    let M_a : Submodule k X.functionField := ⨅ P ∈ B, P.filtration (a P)
    let M_b : Submodule k X.functionField := ⨅ P ∈ B, P.filtration (b P)
    FiniteDimensional k (↥M_a ⧸ M_b.submoduleOf M_a) ∧
      (Module.finrank k (↥M_a ⧸ M_b.submoduleOf M_a) : ℤ) =
        ∑ P ∈ B, (b P - a P) * (P.degree : ℤ) := by
  classical
  intro M_a M_b; have hF := Scheme.IsCurveOver.isFunctionField (k := k) (X := X)
  let Q_P (P : B) :=
    ↥(P.1.filtration (a P.1)) ⧸ (P.1.filtration (b P.1)).submoduleOf (P.1.filtration (a P.1))
  have : ∀ P : B, FiniteDimensional k (Q_P P) := fun P ↦ by
    have := P.1.finiteDimensional_residueField hF
    exact P.1.finiteDimensional_quotient_filtration _ _
  let Φ : M_a →ₗ[k] (∀ P : B, Q_P P) :=
    { toFun := fun z P ↦ Submodule.Quotient.mk ⟨z.1, by
        have hz := z.2; simp only [M_a, Submodule.mem_iInf] at hz; exact hz P.1 P.2⟩
      map_add' := fun _ _ ↦ funext fun _ ↦ rfl, map_smul' := fun _ _ ↦ funext fun _ ↦ rfl }
  have hker : LinearMap.ker Φ = M_b.submoduleOf M_a := by
    ext z; simp only [LinearMap.mem_ker, Submodule.submoduleOf, Submodule.mem_comap,
      Submodule.coe_subtype, funext_iff, Pi.zero_apply, M_b, Submodule.mem_iInf]
    exact ⟨fun h P hP ↦ Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero _).mp (h ⟨P, hP⟩)),
      fun h P ↦ (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_comap.mpr (h P.1 P.2))⟩
  have hsurj : Function.Surjective Φ := fun y ↦ by
    choose f hf using fun P : B ↦ Submodule.mkQ_surjective _ (y P)
    obtain ⟨g, hg⟩ := Place.exists_forall_mem_valuation_sub_le B
      (fun P ↦ if h : P ∈ B then (f ⟨P, h⟩ : X.functionField) else 0) (fun P ↦ -b P)
    have hg_sub : ∀ P : B, g - (f P : X.functionField) ∈ P.1.filtration (b P.1) := fun P ↦ by
      rw [Place.mem_filtration_iff]; simpa [P.2] using hg P.1 P.2
    have hg_mem : g ∈ M_a := by
      simp only [M_a, Submodule.mem_iInf]; exact fun P hP ↦ by
        simpa [sub_add_cancel] using (P.filtration (a P)).add_mem
          (P.filtration_antitone (hab P hP) (hg_sub ⟨P, hP⟩)) (f ⟨P, hP⟩).2
    refine ⟨⟨g, hg_mem⟩, funext fun P ↦ ?_⟩
    rw [← hf P]; exact (Submodule.Quotient.eq _).mpr (hg_sub P)
  let e := (Submodule.quotEquivOfEq _ _ hker.symm).trans (Φ.quotKerEquivOfSurjective hsurj)
  refine ⟨Module.Finite.equiv e.symm, ?_⟩
  rw [e.finrank_eq, Module.finrank_pi_fintype, Nat.cast_sum,
    ← Finset.sum_coe_sort B (fun P ↦ (b P - a P) * (P.degree : ℤ))]
  exact Finset.sum_congr rfl fun P _ ↦ P.1.finrank_quotient_filtration (hab P.1 P.2)
private theorem finiteDimensional_quotient_of_bounds (Q : CodimensionOnePoint X)
    {A B : Submodule (localSubring k X Q) X.functionField} (hAB : A ≤ B) (ha : ∃ a ∈ A, a ≠ 0)
    (hd : ∃ d ∈ localSubring k X Q, d ≠ 0 ∧ ∀ z ∈ B, d * z ∈ localSubring k X Q) :
    FiniteDimensional k (↥(B.restrictScalars k) ⧸
      (A.restrictScalars k).submoduleOf (B.restrictScalars k)) := by
  obtain ⟨a, haA, ha0⟩ := ha; obtain ⟨d, hdR, hd0, hdB⟩ := hd
  obtain ⟨c, hcR, hc0, hcond⟩ := exists_conductor_localSubring (k := k) Q
  let BP := (branches_finite (k := k) Q).toFinset
  have hle : ∀ P ∈ BP, -P.ord d ≤ P.ord (a * c) := fun P hP ↦ by
    have hnn := ord_nonneg_of_mem_localSubring ((branches_finite (k := k) Q).mem_toFinset.mp hP)
      (show d * (a * c) ∈ localSubring k X Q by
        rw [← mul_assoc]; exact (localSubring k X Q).mul_mem (hdB a (hAB haA)) hcR)
    rw [P.ord_mul hd0 (mul_ne_zero ha0 hc0)] at hnn; omega
  have hMhi_le : (⨅ P ∈ BP, P.filtration (P.ord (a * c))) ≤ A.restrictScalars k := fun z hz ↦ by
    by_cases hz0 : z = 0; · rw [hz0]; exact A.zero_mem
    have hza : z / a ∈ localSubring k X Q := by
      have := hcond _ ((mem_integralClosureLocal_iff_forall_branches Q (z / (a * c))).mpr
        fun P hP ↦ by
          simp only [Submodule.mem_iInf] at hz
          have := (P.mem_filtration_iff_le_ord hz0).mp
            (hz P ((branches_finite (k := k) Q).mem_toFinset.mpr hP))
          rw [P.mem_integers_iff_ord_nonneg, P.ord_div hz0 (mul_ne_zero ha0 hc0)]; omega)
      rwa [show c * (z / (a * c)) = z / a by field_simp [ha0, hc0]] at this
    rw [← div_mul_cancel₀ z ha0]; exact A.smul_mem ⟨z / a, hza⟩ haA
  have hB_le : B.restrictScalars k ≤ ⨅ P ∈ BP, P.filtration (-P.ord d) := fun z hz ↦ by
    simp only [Submodule.mem_iInf]; intro P hP
    by_cases hz0 : z = 0; · rw [hz0]; exact (P.filtration _).zero_mem
    have hdz := ord_nonneg_of_mem_localSubring ((branches_finite (k := k) Q).mem_toFinset.mp hP)
      (hdB z hz)
    rw [P.ord_mul hd0 hz0] at hdz; exact (P.mem_filtration_iff_le_ord hz0).mpr (by omega)
  exact (finrank_quotient_submoduleOf_tower (hAB : A.restrictScalars k ≤ B.restrictScalars k) hB_le
    (finrank_quotient_submoduleOf_tower hMhi_le ((hAB : A.restrictScalars k ≤ _).trans hB_le)
      (finrank_quotient_iInf_filtration (k := k) (X := X) BP _ _ hle).1).2.1).1
private theorem exists_denom_sup (Q : CodimensionOnePoint X)
    {A B : Submodule (localSubring k X Q) X.functionField}
    (hdA : ∃ d ∈ localSubring k X Q, d ≠ 0 ∧ ∀ z ∈ A, d * z ∈ localSubring k X Q)
    (hdB : ∃ d ∈ localSubring k X Q, d ≠ 0 ∧ ∀ z ∈ B, d * z ∈ localSubring k X Q) :
    ∃ d ∈ localSubring k X Q, d ≠ 0 ∧ ∀ z ∈ A ⊔ B, d * z ∈ localSubring k X Q := by
  obtain ⟨d₁, hd₁R, hd₁0, hA⟩ := hdA; obtain ⟨d₂, hd₂R, hd₂0, hB⟩ := hdB
  refine ⟨d₁ * d₂, (localSubring k X Q).mul_mem hd₁R hd₂R, mul_ne_zero hd₁0 hd₂0, fun z hz ↦ ?_⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
  rw [mul_add, show d₁ * d₂ * x = d₂ * (d₁ * x) by ring, show d₁ * d₂ * y = d₁ * (d₂ * y) by ring]
  exact (localSubring k X Q).add_mem ((localSubring k X Q).mul_mem hd₂R (hA x hx))
    ((localSubring k X Q).mul_mem hd₁R (hB y hy))
/-- The **local degree** `deg_Q(D_Q)` of a fractional ideal stalk `D_Q` at `Q`. -/
def localDegreeOfSubmodule (Q : CodimensionOnePoint X)
    (M : Submodule (localSubring k X Q) X.functionField) : ℤ :=
  let Mk := M.restrictScalars k; let Rk := (localSubring k X Q).toSubmodule
  (Module.finrank k (↥(Mk ⊔ Rk) ⧸ Rk.submoduleOf (Mk ⊔ Rk)) : ℤ) -
    (Module.finrank k (↥(Mk ⊔ Rk) ⧸ Mk.submoduleOf (Mk ⊔ Rk)) : ℤ)
/-- The **local degree** `deg_Q(D)` of a by-product divisor `D` at a codimension-one point `Q`. -/
def localDegree (D : ByProductDivisor k X) (Q : CodimensionOnePoint X) : ℤ :=
  localDegreeOfSubmodule (k := k) Q (D.stalk Q)
@[simp] theorem localDegreeOfSubmodule_one (Q : CodimensionOnePoint X) :
    localDegreeOfSubmodule (k := k) Q 1 = 0 := by
  dsimp only [localDegreeOfSubmodule]; rw [one_stalk_restrictScalars, sub_self]
@[simp] theorem localDegree_one (Q : CodimensionOnePoint X) :
    localDegree (1 : ByProductDivisor k X) Q = 0 := by simp [localDegree, stalk_one]
@[simp] theorem localDegree_structureSheaf (Q : CodimensionOnePoint X) :
    localDegree (structureSheaf k X) Q = 0 := localDegreeOfSubmodule_one Q
theorem localDegreeOfSubmodule_eq_finrank_of_one_le (Q : CodimensionOnePoint X)
    {M : Submodule (localSubring k X Q) X.functionField} (h1M : 1 ≤ M) :
    localDegreeOfSubmodule (k := k) Q M =
      (Module.finrank k (↥(M.restrictScalars k) ⧸
        (localSubring k X Q).toSubmodule.submoduleOf (M.restrictScalars k)) : ℤ) := by
  have hsup : M.restrictScalars k ⊔ (localSubring k X Q).toSubmodule = M.restrictScalars k :=
    sup_eq_left.mpr (by rw [← one_stalk_restrictScalars]; exact h1M)
  dsimp only [localDegreeOfSubmodule]
  rw [show Module.finrank k (↥(M.restrictScalars k ⊔ (localSubring k X Q).toSubmodule) ⧸
      (M.restrictScalars k).submoduleOf (M.restrictScalars k ⊔ (localSubring k X Q).toSubmodule)) =
      0 from by rw [Submodule.submoduleOf_eq_top.mpr (by rw [hsup])]
                exact Module.finrank_zero_of_subsingleton, Nat.cast_zero, sub_zero]; congr 1
  exact (Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hsup)
    (by ext x; simp [Submodule.submoduleOf])).finrank_eq
theorem localDegreeOfSubmodule_sub_of_le (Q : CodimensionOnePoint X)
    {A B : Submodule (localSubring k X Q) X.functionField} (hAB : A ≤ B) (ha : ∃ a ∈ A, a ≠ 0)
    (hd : ∃ d ∈ localSubring k X Q, d ≠ 0 ∧ ∀ z ∈ B, d * z ∈ localSubring k X Q) :
    localDegreeOfSubmodule (k := k) Q B - localDegreeOfSubmodule (k := k) Q A =
      (Module.finrank k (↥(B.restrictScalars k) ⧸
        (A.restrictScalars k).submoduleOf (B.restrictScalars k)) : ℤ) := by
  have hd_sup := exists_denom_sup Q hd ((1 : ByProductDivisor k X).exists_denom Q)
  rw [stalk_one] at hd_sup
  have hsup_eq : (B ⊔ 1).restrictScalars k =
      B.restrictScalars k ⊔ (localSubring k X Q).toSubmodule := by
    ext z; simp only [Submodule.restrictScalars_mem, Submodule.mem_sup,
      Subalgebra.mem_toSubmodule, mem_one_stalk_iff]
  have hfin_EA := finiteDimensional_quotient_of_bounds Q (hAB.trans le_sup_left) ha hd_sup
  have hfin_ER := finiteDimensional_quotient_of_bounds Q le_sup_right
    ⟨1, (mem_one_stalk_iff Q 1).mpr (localSubring k X Q).one_mem, one_ne_zero⟩ hd_sup
  rw [hsup_eq] at hfin_EA hfin_ER; rw [one_stalk_restrictScalars] at hfin_ER
  have := (finrank_quotient_submoduleOf_tower (hAB : A.restrictScalars k ≤ B.restrictScalars k)
    (le_sup_left : B.restrictScalars k ≤ B.restrictScalars k ⊔ (localSubring k X Q).toSubmodule)
    hfin_EA).2.2
  have := (finrank_quotient_submoduleOf_tower (le_sup_left : A.restrictScalars k ≤
    A.restrictScalars k ⊔ (localSubring k X Q).toSubmodule)
    (sup_le_sup_right (hAB : A.restrictScalars k ≤ _) _) hfin_EA).2.2
  have := (finrank_quotient_submoduleOf_tower (le_sup_right : (localSubring k X Q).toSubmodule ≤
    A.restrictScalars k ⊔ (localSubring k X Q).toSubmodule)
    (sup_le_sup_right (hAB : A.restrictScalars k ≤ _) _) hfin_ER).2.2
  dsimp only [localDegreeOfSubmodule]; omega
theorem localDegree_sub_localDegree_of_le {D E : ByProductDivisor k X} (h : E ≤ D)
    (Q : CodimensionOnePoint X) :
    localDegree D Q - localDegree E Q =
      (Module.finrank k (↥((D.stalk Q).restrictScalars k) ⧸
        ((E.stalk Q).restrictScalars k).submoduleOf ((D.stalk Q).restrictScalars k)) : ℤ) :=
  localDegreeOfSubmodule_sub_of_le Q (h Q) (E.exists_ne_zero Q) (D.exists_denom Q)
theorem localDegree_mono {D E : ByProductDivisor k X} (h : E ≤ D) (Q : CodimensionOnePoint X) :
    localDegree E Q ≤ localDegree D Q := by
  have := localDegree_sub_localDegree_of_le h Q; omega
theorem localDegree_eq_of_eq_stalk {D E : ByProductDivisor k X} (Q : CodimensionOnePoint X)
    (h : D.stalk Q = E.stalk Q) : localDegree D Q = localDegree E Q := by simp only [localDegree, h]
private theorem localDegreeOfSubmodule_mul_left_sub (Q : CodimensionOnePoint X)
    {A B : Submodule (localSubring k X Q) X.functionField} {h : X.functionField} (hh : h ≠ 0)
    (ha : ∃ a ∈ A, a ≠ 0) (hb : ∃ b ∈ B, b ≠ 0)
    (hdA : ∃ d ∈ localSubring k X Q, d ≠ 0 ∧ ∀ z ∈ A, d * z ∈ localSubring k X Q)
    (hdB : ∃ d ∈ localSubring k X Q, d ≠ 0 ∧ ∀ z ∈ B, d * z ∈ localSubring k X Q) :
    localDegreeOfSubmodule (k := k) Q (B * principalStalk (k := k) Q h) -
        localDegreeOfSubmodule (k := k) Q (A * principalStalk (k := k) Q h) =
      localDegreeOfSubmodule (k := k) Q B - localDegreeOfSubmodule (k := k) Q A := by
  have hstep : ∀ (P M : Submodule (localSubring k X Q) X.functionField), P ≤ M →
      (∃ a ∈ P, a ≠ 0) →
      (∃ d ∈ localSubring k X Q, d ≠ 0 ∧ ∀ z ∈ M, d * z ∈ localSubring k X Q) →
      localDegreeOfSubmodule (k := k) Q (M * principalStalk (k := k) Q h) -
          localDegreeOfSubmodule (k := k) Q (P * principalStalk (k := k) Q h) =
        localDegreeOfSubmodule (k := k) Q M - localDegreeOfSubmodule (k := k) Q P := by
    intro P M hPM ⟨a, haP, ha0⟩ ⟨d, hdR, hd0, hdM⟩
    obtain ⟨u, v, hv0, huv⟩ := exists_frac_localSubring (k := k) Q h
    have hPM' : P * principalStalk (k := k) Q h ≤ M * principalStalk (k := k) Q h := fun _ hz ↦
      (mem_mul_principalStalk_iff Q M hh _).mpr (hPM ((mem_mul_principalStalk_iff Q P hh _).mp hz))
    rw [localDegreeOfSubmodule_sub_of_le Q hPM'
        ⟨h⁻¹ * a, (mem_mul_principalStalk_iff Q P hh _).mpr (by rwa [mul_inv_cancel_left₀ hh]),
          mul_ne_zero (inv_ne_zero hh) ha0⟩
        ⟨d * u.1, (localSubring k X Q).mul_mem hdR u.2,
          mul_ne_zero hd0 fun h0 ↦ hh (mul_right_cancel₀ hv0 (by simpa [h0] using huv)),
          fun z hz ↦ by
            rw [show d * (u : X.functionField) * z = (v : X.functionField) * (d * (h * z)) by
              rw [← huv]; ring]
            exact (localSubring k X Q).mul_mem v.2
              (hdM _ ((mem_mul_principalStalk_iff Q M hh z).mp hz))⟩,
      localDegreeOfSubmodule_sub_of_le Q hPM ⟨a, haP, ha0⟩ ⟨d, hdR, hd0, hdM⟩]; congr 1
    let eSub : (M.restrictScalars k) ≃ₗ[k] ((M * principalStalk (k := k) Q h).restrictScalars k) :=
      { toFun := fun x ↦ ⟨h⁻¹ * x.1,
          (mem_mul_principalStalk_iff Q M hh _).mpr (by rw [mul_inv_cancel_left₀ hh]; exact x.2)⟩
        invFun := fun y ↦ ⟨h * y.1, (mem_mul_principalStalk_iff Q M hh y.1).mp y.2⟩
        left_inv := fun x ↦ Subtype.ext (mul_inv_cancel_left₀ hh x.1)
        right_inv := fun y ↦ Subtype.ext (inv_mul_cancel_left₀ hh y.1)
        map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _)
        map_smul' := fun c x ↦ Subtype.ext (by
          change h⁻¹ * (algebraMap k _ c * x.1) = algebraMap k _ c * (h⁻¹ * x.1); ring) }
    exact (Submodule.Quotient.equiv _ _ eSub (Submodule.ext fun y ↦ by
      simp only [Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap,
        Submodule.coe_subtype]
      exact ⟨fun ⟨x, hxP, hxy⟩ ↦ by
          change y.1 ∈ P * principalStalk (k := k) Q h
          rw [← congrArg Subtype.val hxy, mem_mul_principalStalk_iff Q P hh]
          change h * (h⁻¹ * x.1) ∈ P; rwa [mul_inv_cancel_left₀ hh],
        fun hyP ↦ ⟨⟨h * y.1, hPM ((mem_mul_principalStalk_iff Q P hh y.1).mp hyP)⟩,
          (mem_mul_principalStalk_iff Q P hh y.1).mp hyP,
          Subtype.ext (inv_mul_cancel_left₀ hh y.1)⟩⟩)).finrank_eq.symm
  have hdAB := exists_denom_sup Q hdA hdB
  have := hstep A (A ⊔ B) le_sup_left ha hdAB; have := hstep B (A ⊔ B) le_sup_right hb hdAB; omega
/-- Local degree of a principal divisor: `deg_Q(div(h)) = ∑_{P ∈ branches Q} v_P(h) · deg(P)`. -/
theorem localDegree_principal {h : X.functionField} (hh : h ≠ 0) (Q : CodimensionOnePoint X) :
    localDegree (principal k X h hh) Q =
      ∑ P ∈ (branches_finite (k := k) Q).toFinset, P.ord h * (P.degree : ℤ) := by
  classical
  let BP := (branches_finite (k := k) Q).toFinset
  let IC : Submodule (localSubring k X Q) X.functionField :=
    (integralClosure (localSubring k X Q) X.functionField).toSubmodule
  have hIC_eq : IC.restrictScalars k = ⨅ P ∈ BP, P.filtration 0 := by
    ext z; rw [show (z ∈ IC.restrictScalars k) ↔ z ∈ integralClosureLocal k X Q from
      (mem_integralClosureLocal_iff Q z).symm, mem_integralClosureLocal_iff_forall_branches]
    simp [BP, Submodule.mem_iInf]
  have hIC_mul_eq : (IC * principalStalk (k := k) Q h).restrictScalars k =
      ⨅ P ∈ BP, P.filtration (-P.ord h) := by
    ext z; simp only [Submodule.restrictScalars_mem, mem_mul_principalStalk_iff Q IC hh,
      Submodule.mem_iInf]
    rw [show h * z ∈ IC ↔ ∀ P ∈ BP, h * z ∈ P.integers by
      change h * z ∈ IC.restrictScalars k ↔ _; rw [hIC_eq]; simp]
    refine forall₂_congr fun P _ ↦ ?_; by_cases hz0 : z = 0; · simp [hz0]
    rw [P.mem_integers_iff_ord_nonneg, P.ord_mul hh hz0, P.mem_filtration_iff_le_ord hz0]; omega
  obtain ⟨c, hcR, hc0, hcond⟩ := exists_conductor_localSubring (k := k) Q
  have h1 := localDegreeOfSubmodule_mul_left_sub Q hh (A := 1) (B := IC)
    ⟨1, (mem_one_stalk_iff Q 1).mpr (localSubring k X Q).one_mem, one_ne_zero⟩
    ⟨1, isIntegral_one, one_ne_zero⟩
    ⟨1, (localSubring k X Q).one_mem, one_ne_zero, fun z hz ↦ by
      rw [one_mul]; exact (mem_one_stalk_iff Q z).mp hz⟩
    ⟨c, hcR, hc0, fun z (hz : z ∈ IC) ↦ hcond z ((mem_integralClosureLocal_iff Q z).mpr hz)⟩
  rw [one_mul, localDegreeOfSubmodule_one, sub_zero] at h1
  let lo : Place k X.functionField → ℤ := fun P ↦ min 0 (-P.ord h)
  let M_lo_R : Submodule (localSubring k X Q) X.functionField :=
    { carrier := {z : X.functionField | ∀ P ∈ BP, z ∈ P.filtration (lo P)}
      zero_mem' := fun P _ ↦ (P.filtration _).zero_mem
      add_mem' := fun ha hb P hP ↦ (P.filtration _).add_mem (ha P hP) (hb P hP)
      smul_mem' := fun r _ hx P hP ↦ by
        simpa [Algebra.smul_def] using P.mul_mem_filtration (P.mem_filtration_zero_iff.mpr
          (((mem_branches_iff Q P).mp ((branches_finite (k := k) Q).mem_toFinset.mp hP)).1 r.2))
          (hx P hP) }
  have hdMlo : ∃ d ∈ localSubring k X Q, d ≠ 0 ∧ ∀ z ∈ M_lo_R, d * z ∈ localSubring k X Q := by
    obtain ⟨a, b, hb0, hab⟩ := exists_frac_localSubring (k := k) Q h
    have ha0 : (a : X.functionField) ≠ 0 :=
      fun h0 ↦ hh (mul_right_cancel₀ hb0 (by simpa [h0] using hab))
    refine ⟨c * a.1, (localSubring k X Q).mul_mem hcR a.2, mul_ne_zero hc0 ha0, fun z hz ↦ ?_⟩
    rw [mul_assoc]
    refine hcond _ ((mem_integralClosureLocal_iff_forall_branches Q _).mpr fun P hP ↦ ?_)
    by_cases hz0 : z = 0; · simp [hz0]
    have hza := (P.mem_filtration_iff_le_ord hz0).mp
      (hz P ((branches_finite (k := k) Q).mem_toFinset.mpr hP))
    have := ord_nonneg_of_mem_localSubring hP a.2; have := ord_nonneg_of_mem_localSubring hP b.2
    have hord_ab := congrArg P.ord hab; rw [P.ord_mul hh hb0] at hord_ab
    rw [P.mem_integers_iff_ord_nonneg, P.ord_mul ha0 hz0]; dsimp only [lo] at hza; omega
  have hdeg_filt : ∀ (A : Submodule (localSubring k X Q) X.functionField)
      (f : Place k X.functionField → ℤ), (∀ P ∈ BP, lo P ≤ f P) →
      A.restrictScalars k = (⨅ P ∈ BP, P.filtration (f P)) → (∃ a ∈ A, a ≠ 0) →
      localDegreeOfSubmodule (k := k) Q M_lo_R - localDegreeOfSubmodule (k := k) Q A =
        ∑ P ∈ BP, (f P - lo P) * (P.degree : ℤ) := fun A f hle hAk ha ↦ by
    rw [localDegreeOfSubmodule_sub_of_le Q (fun z hz P hP ↦ P.filtration_antitone (hle P hP)
        (by have hm : z ∈ A.restrictScalars k := hz; rw [hAk] at hm
            simp only [Submodule.mem_iInf] at hm; exact hm P hP)) ha hdMlo,
      ← (finrank_quotient_iInf_filtration (k := k) (X := X) BP lo f hle).2]; congr 1
    exact (Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (by
      ext z; simp [M_lo_R, Submodule.mem_iInf]))
      (by ext x; simp [Submodule.submoduleOf, hAk])).finrank_eq
  have := hdeg_filt IC (fun _ ↦ 0) (fun _ _ ↦ min_le_left _ _) hIC_eq
    ⟨1, isIntegral_one, one_ne_zero⟩
  have := hdeg_filt (IC * principalStalk (k := k) Q h) (fun P ↦ -P.ord h)
    (fun _ _ ↦ min_le_right _ _) hIC_mul_eq ⟨h⁻¹, (mem_mul_principalStalk_iff Q IC hh _).mpr
      (by rw [mul_inv_cancel₀ hh]; exact isIntegral_one), inv_ne_zero hh⟩
  rw [show localDegree (principal k X h hh) Q = (∑ P ∈ BP, (0 - lo P) * (P.degree : ℤ)) -
      (∑ P ∈ BP, (-P.ord h - lo P) * (P.degree : ℤ)) by
        change localDegreeOfSubmodule (k := k) Q (principalStalk (k := k) Q h) = _; omega,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun P _ ↦ by ring
/-- Shifting a by-product divisor by `div(h)` adds `deg_Q(div(h))` to its local degree at `Q`. -/
theorem localDegree_mul_principal (D : ByProductDivisor k X) {h : X.functionField} (hh : h ≠ 0)
    (Q : CodimensionOnePoint X) :
    localDegree (D * principal k X h hh) Q =
      localDegree D Q + localDegree (principal k X h hh) Q := by
  have h1 := localDegreeOfSubmodule_mul_left_sub Q hh (A := 1) (B := D.stalk Q)
    ⟨1, (mem_one_stalk_iff Q 1).mpr (localSubring k X Q).one_mem, one_ne_zero⟩ (D.exists_ne_zero Q)
    ⟨1, (localSubring k X Q).one_mem, one_ne_zero, fun z hz ↦ by
      rw [one_mul]; exact (mem_one_stalk_iff Q z).mp hz⟩ (D.exists_denom Q)
  rw [one_mul, localDegreeOfSubmodule_one, sub_zero] at h1
  change localDegreeOfSubmodule (k := k) Q (D.stalk Q * principalStalk (k := k) Q h) =
    localDegreeOfSubmodule (k := k) Q (D.stalk Q) +
      localDegreeOfSubmodule (k := k) Q (principalStalk (k := k) Q h); omega
/-- The **global degree** `deg_X(D) = ∑_Q deg_Q(D)` of a by-product divisor `D`. -/
def degree (D : ByProductDivisor k X) : ℤ := ∑ᶠ Q : CodimensionOnePoint X, localDegree D Q
theorem degree_def (D : ByProductDivisor k X) :
    degree D = ∑ᶠ Q : CodimensionOnePoint X, localDegree D Q := by rfl
theorem finite_support_localDegree (D : ByProductDivisor k X) :
    (Function.support (localDegree D)).Finite :=
  D.finite_support.subset fun Q hQ h1 ↦ hQ (by simp [localDegree, h1])
theorem degree_eq_sum_of_subset (D : ByProductDivisor k X) {S : Finset (CodimensionOnePoint X)}
    (hS : Function.support (localDegree D) ⊆ S) : degree D = ∑ Q ∈ S, localDegree D Q :=
  finsum_eq_sum_of_support_subset (localDegree D) hS
@[simp] theorem degree_one : degree (1 : ByProductDivisor k X) = 0 := by
  simp [degree_def, localDegree, stalk_one]
@[simp] theorem degree_structureSheaf : degree (structureSheaf k X) = 0 := degree_one
theorem degree_mono {D E : ByProductDivisor k X} (h : E ≤ D) : degree E ≤ degree D := by
  classical
  let S := (finite_support_localDegree D).toFinset ∪ (finite_support_localDegree E).toFinset
  have hE : Function.support (localDegree E) ⊆ S := fun Q hQ ↦ Finset.mem_coe.mpr
    (Finset.mem_union_right _ ((finite_support_localDegree E).mem_toFinset.mpr hQ))
  have hD : Function.support (localDegree D) ⊆ S := fun Q hQ ↦ Finset.mem_coe.mpr
    (Finset.mem_union_left _ ((finite_support_localDegree D).mem_toFinset.mpr hQ))
  rw [degree_eq_sum_of_subset E hE, degree_eq_sum_of_subset D hD]
  exact Finset.sum_le_sum fun Q _ ↦ localDegree_mono h Q
/-- **Principal divisors have degree zero**: `deg_X(div(h)) = 0`. -/
theorem degree_principal_eq_zero {h : X.functionField} (hh : h ≠ 0) :
    degree (principal k X h hh) = 0 := by
  classical
  have hF := Scheme.IsCurveOver.isFunctionField (k := k) (X := X)
  let u : X.functionFieldˣ := Units.mk0 h hh; let S_P := (Divisor.principal hF u).support
  let S_Q := (finite_support_localDegree (principal k X h hh)).toFinset ∪
    S_P.image (placeOfCodim (k := k))
  rw [degree_eq_sum_of_subset _ (S := S_Q) fun Q hQ ↦ Finset.mem_coe.mpr (Finset.mem_union_left _
        ((finite_support_localDegree _).mem_toFinset.mpr hQ)),
      Finset.sum_congr rfl fun Q _ ↦ localDegree_principal hh Q,
      sum_codim_branches_eq_sum_places (S_P := S_P)
        (fun P hP ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hP))
        (fun P ↦ P.ord h * (P.degree : ℤ)) fun P hnot ↦ by
        have h0 : P.ord h = 0 := not_not.mp fun hne ↦ hnot
          ((Divisor.mem_support_principal_iff hF).mpr (by simpa [u] using hne))
        rw [h0, zero_mul]]
  have hprod := Divisor.degree_principal hF u; rw [Divisor.degree_eq_sum_support] at hprod
  rw [← hprod]; exact Finset.sum_congr rfl fun P _ ↦ by
    change P.ord h * (P.degree : ℤ) = (Divisor.principal hF u).coeff P * (P.degree : ℤ)
    rw [Divisor.coeff_principal]; rfl
/-- Multiplying a by-product divisor by a principal divisor preserves its global degree. -/
theorem degree_mul_principal (D : ByProductDivisor k X) {h : X.functionField} (hh : h ≠ 0) :
    degree (D * principal k X h hh) = degree D := by
  rw [degree_def, finsum_congr fun Q ↦ localDegree_mul_principal D hh Q,
    finsum_add_distrib (finite_support_localDegree D)
      (finite_support_localDegree (principal k X h hh)),
    ← degree_def, ← degree_def, degree_principal_eq_zero hh, add_zero]
/-- Linearly equivalent by-product divisors have equal global degrees. -/
theorem degree_eq_of_linearlyEquivalent {D E : ByProductDivisor k X}
    (h : D.LinearlyEquivalent E) : degree D = degree E := let ⟨_, hf0, h⟩ := h
  h ▸ degree_mul_principal E hf0
end PrincipalAndDegree
end ByProductDivisor
end ByProductDivisors
/-! ### Section 2: Linear Systems, Singular Gonality, Lemma 4.2, and Möbius Invariance -/
section LinearSystemsAndGonality
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

variable (k X) in
/-- A **linear system** `g^r_d` on `X`: a divisor `D` of degree `d` and an `(r+1)`-space
`V ⊆ H^0(D)`. -/
def IsLinearSystem [X.IsCurveOver k] (r d : ℕ) (D : ByProductDivisor k X)
    (V : Submodule k X.functionField) : Prop :=
  D.degree = (d : ℤ) ∧ V ≤ D.globalSections ∧ Module.finrank k V = r + 1
@[simp] theorem isLinearSystem_iff [X.IsCurveOver k] (r d : ℕ) (D : ByProductDivisor k X)
    (V : Submodule k X.functionField) :
    IsLinearSystem k X r d D V ↔
      D.degree = (d : ℤ) ∧ V ≤ D.globalSections ∧ Module.finrank k V = r + 1 := by rfl

variable (k X) in
/-- The **generated divisor** `E = ∏_Q (𝒪_{X,Q} · V)` of a nonzero finite-dimensional `V ⊆ k(X)`. -/
def generatedDivisor [X.IsCurveOver k] (V : Submodule k X.functionField)
    (hVne : V ≠ ⊥) (hVfin : FiniteDimensional k V) : ByProductDivisor k X where
  stalk Q := Submodule.span (localSubring k X Q) (V : Set X.functionField)
  exists_ne_zero _ := let ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVne
    ⟨v, Submodule.subset_span hvV, hv0⟩
  exists_denom Q := by
    classical
    let b := Module.finBasis k V
    have hfrac : ∀ i : Fin (Module.finrank k V), ∃ d ∈ localSubring k X Q, d ≠ 0 ∧
        d * (b i : X.functionField) ∈ localSubring k X Q := fun i ↦ by
      obtain ⟨a, s, hs0, has⟩ := exists_frac_localSubring (k := k) Q (b i : X.functionField)
      exact ⟨s.1, s.2, hs0, by rw [mul_comm, has]; exact a.2⟩
    choose d hdR hd0 hdb using hfrac; let D₀ := ∏ i : Fin (Module.finrank k V), d i
    refine ⟨D₀, (localSubring k X Q).prod_mem fun i _ ↦ hdR i,
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd0 i, fun z hz ↦ Submodule.span_induction
      (fun v hv ↦ ?_) (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [mul_add]; exact (localSubring k X Q).add_mem hx hy)
      (fun r _ _ hx ↦ by
        change D₀ * ((r : X.functionField) * _) ∈ _; rw [mul_left_comm]
        exact (localSubring k X Q).mul_mem r.2 hx) hz⟩
    rw [show v = ∑ i, algebraMap k X.functionField (b.repr ⟨v, hv⟩ i) * (b i : X.functionField) by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Algebra.smul_def] using
          (congrArg Subtype.val (b.sum_repr ⟨v, hv⟩)).symm, Finset.mul_sum]
    refine (localSubring k X Q).sum_mem fun i _ ↦ ?_
    rw [show D₀ * (algebraMap k X.functionField (b.repr ⟨v, hv⟩ i) * (b i : X.functionField)) =
        algebraMap k X.functionField (b.repr ⟨v, hv⟩ i) *
          ((∏ j ∈ Finset.univ.erase i, d j) * (d i * (b i : X.functionField))) by
      rw [show D₀ = d i * ∏ j ∈ Finset.univ.erase i, d j from
        (Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)).symm]; ring]
    exact (localSubring k X Q).mul_mem ((localSubring k X Q).algebraMap_mem _)
      ((localSubring k X Q).mul_mem ((localSubring k X Q).prod_mem fun j _ ↦ hdR j) (hdb i))
  finite_support := by
    classical
    let b := Module.finBasis k V; have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hVne
    let i₀ : Fin (Module.finrank k V) := ⟨0, Module.finrank_pos⟩
    refine ((finite_singularLocus (k := k) (X := X)).union (Set.finite_iUnion fun i ↦
      finite_codimOne_branch_ord_ne_zero (k := k) (X := X) (b i : X.functionField))).subset
      fun Q hQ ↦ ?_
    by_contra hnot; rw [Set.mem_union, not_or, Set.mem_iUnion, not_exists] at hnot
    obtain ⟨P, hP⟩ := branches_nonempty (k := k) Q
    have hbR : ∀ i, (b i : X.functionField) ∈ localSubring k X Q := fun i ↦
      mem_localSubring_of_smooth_ord_nonneg hnot.1 hP
        (by have := not_not.mp fun hne ↦ hnot.2 i ⟨P, hP, hne⟩; omega)
    have hb0_inv : ((b i₀ : X.functionField))⁻¹ ∈ localSubring k X Q :=
      mem_localSubring_of_smooth_ord_nonneg hnot.1 hP
        (by have := not_not.mp fun hne ↦ hnot.2 i₀ ⟨P, hP, hne⟩; rw [P.ord_inv]; omega)
    refine hQ (le_antisymm (Submodule.span_le.mpr fun v hv ↦ ?_) fun z hz ↦ ?_)
    · rw [SetLike.mem_coe, ByProductDivisor.mem_one_stalk_iff,
        show v = ∑ i, algebraMap k X.functionField (b.repr ⟨v, hv⟩ i) * (b i : X.functionField) by
          simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Algebra.smul_def] using
            (congrArg Subtype.val (b.sum_repr ⟨v, hv⟩)).symm]
      exact (localSubring k X Q).sum_mem fun i _ ↦
        (localSubring k X Q).mul_mem ((localSubring k X Q).algebraMap_mem _) (hbR i)
    · rw [show z = (z * (b i₀ : X.functionField)⁻¹) * (b i₀ : X.functionField) by
        rw [mul_assoc, inv_mul_cancel₀ (fun h0 ↦ b.ne_zero i₀ (Subtype.ext h0)), mul_one]]
      exact Submodule.smul_mem _ (⟨z * (b i₀ : X.functionField)⁻¹, (localSubring k X Q).mul_mem
        ((ByProductDivisor.mem_one_stalk_iff Q z).mp hz) hb0_inv⟩ : localSubring k X Q)
        (Submodule.subset_span (b i₀).2)
@[simp] theorem stalk_generatedDivisor [X.IsCurveOver k] (V : Submodule k X.functionField)
    (hVne : V ≠ ⊥) (hVfin : FiniteDimensional k V) (Q : CodimensionOnePoint X) :
    (generatedDivisor k X V hVne hVfin).stalk Q =
      Submodule.span (localSubring k X Q) (V : Set X.functionField) := by rfl
theorem le_globalSections_generatedDivisor [X.IsCurveOver k] (V : Submodule k X.functionField)
    (hVne : V ≠ ⊥) (hVfin : FiniteDimensional k V) :
    V ≤ (generatedDivisor k X V hVne hVfin).globalSections := fun _ hv _ ↦ Submodule.subset_span hv
theorem generatedDivisor_le_of_le_globalSections [X.IsCurveOver k] {D : ByProductDivisor k X}
    {V : Submodule k X.functionField} (hVne : V ≠ ⊥) (hVfin : FiniteDimensional k V)
    (hVD : V ≤ D.globalSections) : generatedDivisor k X V hVne hVfin ≤ D := fun Q ↦
  Submodule.span_le.mpr fun _ hv ↦ hVD hv Q
variable (k X) in
/-- A linear system `(D, V)` is **free** when `𝒪_{X,Q} · V = D_Q` for every `Q`. -/
def IsFree [IsIntegral X] (D : ByProductDivisor k X) (V : Submodule k X.functionField) : Prop :=
  ∀ Q : CodimensionOnePoint X,
    Submodule.span (localSubring k X Q) (V : Set X.functionField) = D.stalk Q
theorem isFree_def [IsIntegral X] (D : ByProductDivisor k X) (V : Submodule k X.functionField) :
    IsFree k X D V ↔
      ∀ Q, Submodule.span (localSubring k X Q) (V : Set X.functionField) = D.stalk Q := by rfl
variable (k X) in
/-- A codimension-one point `Q` is a **base point** of `(D, V)` when
`𝒪_{X,Q} ⊊ s⁻¹ D_Q` for every nonzero `s ∈ V`. -/
def IsBasePoint [IsIntegral X] (D : ByProductDivisor k X) (V : Submodule k X.functionField)
    (Q : CodimensionOnePoint X) : Prop :=
  ∀ s ∈ V, s ≠ 0 → (1 : Submodule (localSubring k X Q) X.functionField) <
    D.stalk Q * ByProductDivisor.principalStalk (k := k) Q s
theorem isBasePoint_def [IsIntegral X] (D : ByProductDivisor k X)
    (V : Submodule k X.functionField) (Q : CodimensionOnePoint X) :
    IsBasePoint k X D V Q ↔ ∀ s ∈ V, s ≠ 0 →
      (1 : Submodule (localSubring k X Q) X.functionField) <
        D.stalk Q * ByProductDivisor.principalStalk (k := k) Q s := by cases D; rfl
variable (k X) in
/-- A linear system `(D, V)` is **base-point-free** when it has no base point. -/
def IsBasePointFree [IsIntegral X] (D : ByProductDivisor k X)
    (V : Submodule k X.functionField) : Prop :=
  ∀ Q : CodimensionOnePoint X, ¬ IsBasePoint k X D V Q
theorem isBasePointFree_iff_forall_not_isBasePoint [IsIntegral X] {D : ByProductDivisor k X}
    {V : Submodule k X.functionField} :
    IsBasePointFree k X D V ↔ ∀ Q, ¬ IsBasePoint k X D V Q := Iff.rfl
theorem isBasePointFree_iff_exists_stalk_eq_span [IsIntegral X] {D : ByProductDivisor k X}
    {V : Submodule k X.functionField} (hVD : V ≤ D.globalSections) :
    IsBasePointFree k X D V ↔
      ∀ Q, ∃ s ∈ V, s ≠ 0 ∧ D.stalk Q = Submodule.span (localSubring k X Q) {s} :=
  forall_congr' fun Q ↦ by
    simp only [IsBasePoint, not_forall, exists_prop]
    exact exists_congr fun s ↦ and_congr_right fun hsV ↦ and_congr_right fun hs0 ↦
      (ByProductDivisor.one_lt_mul_principalStalk_iff Q hs0 (hVD hsV Q)).not.trans not_not
theorem isFree_of_isBasePointFree [IsIntegral X] {D : ByProductDivisor k X}
    {V : Submodule k X.functionField} (hVD : V ≤ D.globalSections)
    (hbpf : IsBasePointFree k X D V) : IsFree k X D V := fun Q ↦
  let ⟨_, hsV, _, hEq⟩ := (isBasePointFree_iff_exists_stalk_eq_span hVD).mp hbpf Q
  le_antisymm (Submodule.span_le.mpr fun _ hv ↦ hVD hv Q)
    (hEq ▸ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span hsV)))
variable (k X) in
/-- The **singular gonality** `gon(X) = min { d : ∃ g^1_d on X }` of an integral proper curve. -/
def singularGonality [X.IsCurveOver k] : ℕ :=
  sInf {d : ℕ | ∃ (D : ByProductDivisor k X) (V : Submodule k X.functionField),
    IsLinearSystem k X 1 d D V}
theorem singularGonality_def [X.IsCurveOver k] :
    singularGonality k X =
      sInf {d : ℕ | ∃ (D : ByProductDivisor k X) (V : Submodule k X.functionField),
        IsLinearSystem k X 1 d D V} := by rfl
variable (k X) in
/-- The normalized divisor `𝒪⟨1, f⟩ = ∏_Q (𝒪_{X,Q} + f 𝒪_{X,Q})` associated to `f ∈ k(X)`. -/
def adjoinOneDivisor [X.IsCurveOver k] (f : X.functionField) : ByProductDivisor k X :=
  generatedDivisor k X (Submodule.span k ({1, f} : Set X.functionField))
    (fun hbot ↦ one_ne_zero ((Submodule.mem_bot k).mp
      (hbot ▸ Submodule.subset_span (Set.mem_insert (1 : X.functionField) {f}))))
    (FiniteDimensional.span_of_finite k (Set.toFinite ({1, f} : Set X.functionField)))
@[simp] theorem stalk_adjoinOneDivisor [X.IsCurveOver k] (f : X.functionField)
    (Q : CodimensionOnePoint X) :
    (adjoinOneDivisor k X f).stalk Q =
      Submodule.span (localSubring k X Q) ({1, f} : Set X.functionField) := by
  dsimp only [adjoinOneDivisor]; rw [stalk_generatedDivisor]
  refine le_antisymm (Submodule.span_le.mpr fun v hv ↦ ?_)
    (Submodule.span_mono (Submodule.subset_span (R := k)))
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
  exact Submodule.add_mem _
    (Submodule.smul_mem _ (⟨algebraMap k _ a, (localSubring k X Q).algebraMap_mem a⟩ :
      localSubring k X Q) (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ (⟨algebraMap k _ b, (localSubring k X Q).algebraMap_mem b⟩ :
      localSubring k X Q) (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
theorem one_le_adjoinOneDivisor [X.IsCurveOver k] (f : X.functionField) :
    1 ≤ adjoinOneDivisor k X f := fun Q z hz ↦ by
  rw [stalk_adjoinOneDivisor]
  simpa [Algebra.smul_def] using Submodule.smul_mem _
    (⟨z, (ByProductDivisor.mem_one_stalk_iff Q z).mp hz⟩ : localSubring k X Q)
    (Submodule.subset_span (Set.mem_insert (1 : X.functionField) {f}))
theorem degree_adjoinOneDivisor_nonneg [X.IsCurveOver k] (f : X.functionField) :
    0 ≤ (adjoinOneDivisor k X f).degree := by
  simpa using ByProductDivisor.degree_mono (one_le_adjoinOneDivisor (k := k) (X := X) f)
theorem span_pair_le_globalSections_adjoinOneDivisor [X.IsCurveOver k] (f : X.functionField) :
    Submodule.span k ({1, f} : Set X.functionField) ≤ (adjoinOneDivisor k X f).globalSections :=
  fun _ hv _ ↦ Submodule.subset_span hv
private theorem finrank_span_pair_one_eq_two [IsIntegral X] {f : X.functionField}
    (hf : f ∉ Set.range (algebraMap k X.functionField)) :
    Module.finrank k (Submodule.span k ({1, f} : Set X.functionField)) = 2 := by
  have hli : LinearIndependent k ![(1 : X.functionField), f] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Algebra.smul_def, mul_one] at hg
    have hg1 : g 1 = 0 := by_contra fun h1 ↦ by
      have h1' : algebraMap k X.functionField (g 1) ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors _
        (RingHom.injective _) (mem_nonZeroDivisors_of_ne_zero h1)
      refine hf ⟨-(g 0 / g 1), ?_⟩; rw [map_neg, map_div₀]
      apply mul_left_cancel₀ h1'; rw [mul_neg, mul_div_cancel₀ _ h1']; linear_combination -hg
    have hg0 : g 0 = 0 := (algebraMap k X.functionField).injective (by
      rw [hg1, map_zero, zero_mul, add_zero] at hg; exact hg.trans (map_zero _).symm)
    intro i; fin_cases i <;> assumption
  rw [show Submodule.span k ({1, f} : Set X.functionField) =
    Submodule.span k (Set.range ![(1 : X.functionField), f]) by congr 1; ext z; simp [or_comm],
    finrank_span_eq_card hli, Fintype.card_fin]
theorem isLinearSystem_adjoinOneDivisor [X.IsCurveOver k] {f : X.functionField}
    (hf : f ∉ Set.range (algebraMap k X.functionField)) :
    IsLinearSystem k X 1 (adjoinOneDivisor k X f).degree.toNat (adjoinOneDivisor k X f)
      (Submodule.span k ({1, f} : Set X.functionField)) :=
  ⟨(Int.toNat_of_nonneg (degree_adjoinOneDivisor_nonneg (k := k) (X := X) f)).symm,
    span_pair_le_globalSections_adjoinOneDivisor f, finrank_span_pair_one_eq_two hf⟩
/-- **Lemma 4.2**: there exists `f ∈ k(X) \ k` such that
`(𝒪⟨1, f⟩, k + k f)` is a `g^1_{gon(X)}` linear system. -/
theorem exists_adjoinOneDivisor_realizing_gonality [X.IsCurveOver k] :
    ∃ f : X.functionField, f ∉ Set.range (algebraMap k X.functionField) ∧
      IsLinearSystem k X 1 (singularGonality k X) (adjoinOneDivisor k X f)
        (Submodule.span k ({1, f} : Set X.functionField)) ∧
      (adjoinOneDivisor k X f).degree = (singularGonality k X : ℤ) := by
  obtain ⟨D, V, hDdeg, hVD, hVdim⟩ := Nat.sInf_mem (s := {d : ℕ | ∃ (D : ByProductDivisor k X)
    (V : Submodule k X.functionField), IsLinearSystem k X 1 d D V}) (by
      obtain ⟨x, hx⟩ := (Scheme.IsCurveOver.isFunctionField (k := k) (X := X)).exists_transcendental
      exact ⟨_, adjoinOneDivisor k X x, Submodule.span k {1, x},
        isLinearSystem_adjoinOneDivisor fun ⟨c, hc⟩ ↦ hx (hc ▸ isAlgebraic_algebraMap c)⟩)
  have hVfin : FiniteDimensional k V := Module.finite_of_finrank_pos (by omega)
  have hVne : V ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hVdim; omega
  let b := Module.finBasisOfFinrankEq k V hVdim; let g : X.functionField := b 0
  let h : X.functionField := b 1; have hg0 : g ≠ 0 := fun h0 ↦ b.ne_zero 0 (Subtype.ext h0)
  set E := generatedDivisor k X V hVne hVfin
  have hE_nn : 0 ≤ E.degree := by
    have h1 := ByProductDivisor.degree_mono
      (ByProductDivisor.one_le_mul_principal_of_mem_globalSections E
        (le_globalSections_generatedDivisor V hVne hVfin (b 0).2) hg0)
    rwa [ByProductDivisor.degree_one, ByProductDivisor.degree_mul_principal] at h1
  have hE_le : E.degree ≤ (singularGonality k X : ℤ) :=
    (ByProductDivisor.degree_mono
      (generatedDivisor_le_of_le_globalSections hVne hVfin hVD)).trans (le_of_eq hDdeg)
  have hgon_le : singularGonality k X ≤ E.degree.toNat := Nat.sInf_le
    ⟨E, V, (Int.toNat_of_nonneg hE_nn).symm, le_globalSections_generatedDivisor V hVne hVfin, hVdim⟩
  have hE_deg : E.degree = (singularGonality k X : ℤ) := by
    have := Int.toNat_of_nonneg hE_nn; omega
  let f : X.functionField := h / g
  have hf_nc : f ∉ Set.range (algebraMap k X.functionField) := fun ⟨c, hc⟩ ↦ by
    have hrelV : b 1 = c • b 0 := Subtype.ext (by
      change h = algebraMap k X.functionField c * g
      rw [(hc : algebraMap k X.functionField c = h / g), div_mul_cancel₀ _ hg0])
    exact one_ne_zero (Fintype.linearIndependent_iff.mp b.linearIndependent ![(-c : k), (1 : k)]
      (by rw [Fin.sum_univ_two]; simp [hrelV]) 1)
  have hadj_eq : adjoinOneDivisor k X f = E * ByProductDivisor.principal k X g hg0 := by
    refine ByProductDivisor.ext (funext fun Q ↦ Submodule.ext fun z ↦ ?_)
    have hV_eq : E.stalk Q = Submodule.span (localSubring k X Q) ({g, h} : Set X.functionField) :=
      le_antisymm (Submodule.span_le.mpr fun v hv ↦ by
        have hsr := congrArg Subtype.val (b.sum_repr ⟨v, hv⟩); rw [Fin.sum_univ_two] at hsr
        rw [show v = algebraMap k X.functionField (b.repr ⟨v, hv⟩ 0) * g +
            algebraMap k X.functionField (b.repr ⟨v, hv⟩ 1) * h by
          simpa only [Submodule.coe_add, Submodule.coe_smul_of_tower, Algebra.smul_def] using
            hsr.symm]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ (⟨_, (localSubring k X Q).algebraMap_mem _⟩ : localSubring k X Q)
            (Submodule.subset_span (Set.mem_insert g {h})))
          (Submodule.smul_mem _ (⟨_, (localSubring k X Q).algebraMap_mem _⟩ : localSubring k X Q)
            (Submodule.subset_span (Set.mem_insert_of_mem g (Set.mem_singleton h)))))
        (Submodule.span_mono (Set.insert_subset (b 0).2 (Set.singleton_subset_iff.mpr (b 1).2)))
    rw [ByProductDivisor.mem_stalk_mul_principal_iff, stalk_adjoinOneDivisor, hV_eq,
      Submodule.mem_span_pair, Submodule.mem_span_pair]
    exact ⟨fun ⟨r₁, r₂, hr⟩ ↦ ⟨r₁, r₂, by
        change (r₁ : X.functionField) * g + (r₂ : X.functionField) * h = g * z
        rw [← hr]; change _ = g * ((r₁ : X.functionField) * 1 + (r₂ : X.functionField) * (h / g))
        field_simp [hg0]⟩,
      fun ⟨r₁, r₂, hr⟩ ↦ ⟨r₁, r₂, by
        change (r₁ : X.functionField) * 1 + (r₂ : X.functionField) * (h / g) = z
        apply mul_left_cancel₀ hg0; rw [← hr]
        change g * ((r₁ : X.functionField) * 1 + (r₂ : X.functionField) * (h / g)) =
          (r₁ : X.functionField) * g + (r₂ : X.functionField) * h; field_simp [hg0]⟩⟩
  have hdeg_f : (adjoinOneDivisor k X f).degree = (singularGonality k X : ℤ) := by
    rw [hadj_eq, ByProductDivisor.degree_mul_principal, hE_deg]
  exact ⟨f, hf_nc, ⟨hdeg_f, span_pair_le_globalSections_adjoinOneDivisor f,
    finrank_span_pair_one_eq_two hf_nc⟩, hdeg_f⟩
/-- Lower bound from **Lemma 4.2**: `gon(X) ≤ deg_X 𝒪⟨1, f⟩` for `f ∈ k(X) \ k`. -/
theorem singularGonality_le_degree_adjoinOneDivisor [X.IsCurveOver k] {f : X.functionField}
    (hf : f ∉ Set.range (algebraMap k X.functionField)) :
    (singularGonality k X : ℤ) ≤ (adjoinOneDivisor k X f).degree := by
  have hle : singularGonality k X ≤ (adjoinOneDivisor k X f).degree.toNat := Nat.sInf_le
    ⟨adjoinOneDivisor k X f, Submodule.span k {1, f}, isLinearSystem_adjoinOneDivisor hf⟩
  have hnn := degree_adjoinOneDivisor_nonneg (k := k) (X := X) f; omega
/-- **Equation (11)**: `gon(X) = min { deg_X 𝒪⟨1, f⟩ : f ∈ k(X) \ k }`. -/
theorem singularGonality_eq_sInf_adjoinOneDivisor [X.IsCurveOver k] :
    singularGonality k X =
      sInf {d : ℕ | ∃ f : X.functionField, f ∉ Set.range (algebraMap k X.functionField) ∧
        (adjoinOneDivisor k X f).degree = (d : ℤ)} := by
  obtain ⟨f₀, hf₀, -, hdeg₀⟩ := exists_adjoinOneDivisor_realizing_gonality (k := k) (X := X)
  exact le_antisymm (le_csInf ⟨singularGonality k X, f₀, hf₀, hdeg₀⟩ fun d ⟨f, hf, hdeg⟩ ↦ by
    have := singularGonality_le_degree_adjoinOneDivisor (k := k) (X := X) hf; omega)
    (Nat.sInf_le ⟨f₀, hf₀, hdeg₀⟩)
/-- **Möbius invariance of `𝒪⟨1, x⟩`**: `𝒪⟨1, (ax+b)/(cx+d)⟩ ~ 𝒪⟨1, x⟩` for `ad - bc ≠ 0`. -/
theorem adjoinOneDivisor_mobius_linearlyEquivalent [X.IsCurveOver k]
    {a b c d : k} (hdet : a * d - b * c ≠ 0) {x : X.functionField}
    (hden : algebraMap k X.functionField c * x + algebraMap k X.functionField d ≠ 0) :
    (adjoinOneDivisor k X
        ((algebraMap k X.functionField a * x + algebraMap k X.functionField b) /
          (algebraMap k X.functionField c * x + algebraMap k X.functionField d))).LinearlyEquivalent
      (adjoinOneDivisor k X x) := by
  set u := algebraMap k X.functionField c * x + algebraMap k X.functionField d
  set v := algebraMap k X.functionField a * x + algebraMap k X.functionField b
  set Δ : k := a * d - b * c
  have hΔ : algebraMap k X.functionField Δ ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors _
    (RingHom.injective _) (mem_nonZeroDivisors_of_ne_zero hdet)
  refine ⟨u, hden, ByProductDivisor.ext (funext fun Q ↦ Submodule.ext fun z ↦ ?_)⟩
  rw [ByProductDivisor.mem_stalk_mul_principal_iff, stalk_adjoinOneDivisor,
    stalk_adjoinOneDivisor, Submodule.mem_span_pair, Submodule.mem_span_pair]
  have hm : ∀ (p : k) (r : localSubring k X Q), algebraMap k X.functionField p * r.1 ∈
      localSubring k X Q := fun p r ↦
    (localSubring k X Q).mul_mem ((localSubring k X Q).algebraMap_mem p) r.2
  refine ⟨fun ⟨r₁, r₂, hr⟩ ↦ ⟨⟨_, (localSubring k X Q).add_mem (hm d r₁) (hm b r₂)⟩,
      ⟨_, (localSubring k X Q).add_mem (hm c r₁) (hm a r₂)⟩, ?_⟩,
    fun ⟨s₁, s₂, hs⟩ ↦ ⟨⟨_, (localSubring k X Q).sub_mem (hm (a / Δ) s₁) (hm (b / Δ) s₂)⟩,
      ⟨_, (localSubring k X Q).sub_mem (hm (d / Δ) s₂) (hm (c / Δ) s₁)⟩, ?_⟩⟩
  · change (algebraMap k _ d * r₁.1 + algebraMap k _ b * r₂.1) * 1 +
      (algebraMap k _ c * r₁.1 + algebraMap k _ a * r₂.1) * x = u * z
    rw [← hr]; change _ = u * ((r₁ : X.functionField) * 1 + (r₂ : X.functionField) * (v / u))
    field_simp [hden]; simp only [u, v]; ring
  · change (algebraMap k _ (a / Δ) * s₁.1 - algebraMap k _ (b / Δ) * s₂.1) * 1 +
      (algebraMap k _ (d / Δ) * s₂.1 - algebraMap k _ (c / Δ) * s₁.1) * (v / u) = z
    apply mul_left_cancel₀ hden; apply mul_left_cancel₀ hΔ
    rw [← hs]; change algebraMap k _ Δ * (u * _) =
      algebraMap k _ Δ * ((s₁ : X.functionField) * 1 + (s₂ : X.functionField) * x)
    have hD : algebraMap k X.functionField Δ = algebraMap k X.functionField a *
        algebraMap k X.functionField d - algebraMap k X.functionField b *
        algebraMap k X.functionField c := by simp [Δ]
    simp only [map_div₀]; field_simp [hden, hΔ]; rw [hD]; simp only [u, v]; ring
/-- Nondegenerate Möbius transformations preserve `deg_X 𝒪⟨1, x⟩`. -/
theorem degree_adjoinOneDivisor_mobius [X.IsCurveOver k]
    {a b c d : k} (hdet : a * d - b * c ≠ 0) {x : X.functionField}
    (hden : algebraMap k X.functionField c * x + algebraMap k X.functionField d ≠ 0) :
    (adjoinOneDivisor k X
        ((algebraMap k X.functionField a * x + algebraMap k X.functionField b) /
          (algebraMap k X.functionField c * x + algebraMap k X.functionField d))).degree =
      (adjoinOneDivisor k X x).degree :=
  ByProductDivisor.degree_eq_of_linearlyEquivalent
    (adjoinOneDivisor_mobius_linearlyEquivalent hdet hden)
end LinearSystemsAndGonality
/-! ### Section 3: Local Discrepancy and Proposition 4.3 -/

section DegreeFormula
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
private theorem stalk_adjoinOneDivisor_eq_one_of_mem {Q : CodimensionOnePoint X}
    {f : X.functionField} (hfR : f ∈ localSubring k X Q) :
    (adjoinOneDivisor k X f).stalk Q = (1 : ByProductDivisor k X).stalk Q := by
  refine le_antisymm ?_ (one_le_adjoinOneDivisor f Q)
  rw [stalk_adjoinOneDivisor]; exact Submodule.span_le.mpr fun w hw ↦ by
    rw [SetLike.mem_coe, ByProductDivisor.stalk_one, ByProductDivisor.mem_one_stalk_iff]
    exact (Set.mem_insert_iff.mp hw).elim (fun h ↦ h ▸ (localSubring k X Q).one_mem)
      fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hfR
private theorem stalk_adjoinOneDivisor_eq_principal_inv {Q : CodimensionOnePoint X}
    {f : X.functionField} (hf0 : f ≠ 0) (hfinvR : f⁻¹ ∈ localSubring k X Q) :
    (adjoinOneDivisor k X f).stalk Q =
      (ByProductDivisor.principal k X f⁻¹ (inv_ne_zero hf0)).stalk Q := by
  refine Submodule.ext fun z ↦ ?_
  rw [stalk_adjoinOneDivisor, ByProductDivisor.mem_stalk_principal_iff (inv_ne_zero hf0),
    Submodule.mem_span_pair]
  refine ⟨fun ⟨r₁, r₂, hr⟩ ↦ ?_, fun hfz ↦ ⟨0, ⟨f⁻¹ * z, hfz⟩, by
    change (0 : X.functionField) * 1 + (f⁻¹ * z) * f = z; field_simp [hf0]; ring⟩⟩
  rw [← (hr : (r₁ : X.functionField) * 1 + (r₂ : X.functionField) * f = z)]
  change f⁻¹ * ((r₁ : X.functionField) * 1 + (r₂ : X.functionField) * f) ∈ localSubring k X Q
  rw [mul_add, mul_one, mul_left_comm, inv_mul_cancel₀ hf0, mul_one]
  exact (localSubring k X Q).add_mem ((localSubring k X Q).mul_mem hfinvR r₁.2) r₂.2
variable (k X) in
/-- The **local gonality discrepancy** `ε_Q(f)` of `𝒪⟨1, f⟩` at `Q`: the excess of
`deg_Q(𝒪_{X,Q} + f 𝒪_{X,Q})` over `∑_{P ∈ branches Q} max(0, -v_P(f)) · deg P`. -/
def localGonalityDiscrepancy (Q : CodimensionOnePoint X) (f : X.functionField) : ℤ :=
  (adjoinOneDivisor k X f).localDegree Q -
    ∑ P ∈ (branches_finite (k := k) Q).toFinset, max 0 (-P.ord f) * (P.degree : ℤ)
theorem localGonalityDiscrepancy_def (Q : CodimensionOnePoint X) (f : X.functionField) :
    localGonalityDiscrepancy k X Q f =
      (adjoinOneDivisor k X f).localDegree Q -
        ∑ P ∈ (branches_finite (k := k) Q).toFinset, max 0 (-P.ord f) * (P.degree : ℤ) := by rfl
theorem localGonalityDiscrepancy_of_isUnibranch {Q : CodimensionOnePoint X}
    {P : Place k X.functionField} (huni : IsUnibranch k X Q) (hP : P ∈ branches k X Q)
    (f : X.functionField) :
    localGonalityDiscrepancy k X Q f =
      (adjoinOneDivisor k X f).localDegree Q - max 0 (-P.ord f) * (P.degree : ℤ) := by
  rw [localGonalityDiscrepancy_def, branches_toFinset_eq_singleton huni hP, Finset.sum_singleton]
theorem localGonalityDiscrepancy_of_isUnibranch_of_degree_eq_one {Q : CodimensionOnePoint X}
    {P : Place k X.functionField} (huni : IsUnibranch k X Q) (hP : P ∈ branches k X Q)
    (hdeg : P.degree = 1) (f : X.functionField) :
    localGonalityDiscrepancy k X Q f =
      (adjoinOneDivisor k X f).localDegree Q - max 0 (-P.ord f) := by
  rw [localGonalityDiscrepancy_of_isUnibranch huni hP, hdeg, Nat.cast_one, mul_one]
/-- At a smooth point `Q` with unique branch `P`, `deg_Q 𝒪⟨1, f⟩ = max(0, -v_P(f)) · deg P`. -/
theorem localDegree_adjoinOneDivisor_of_notMem_singularLocus {Q : CodimensionOnePoint X}
    (hQ : Q ∉ singularLocus k X) {P : Place k X.functionField} (hP : P ∈ branches k X Q)
    (f : X.functionField) :
    (adjoinOneDivisor k X f).localDegree Q = max 0 (-P.ord f) * (P.degree : ℤ) := by
  have huni := (branches_of_singularityDegree_eq_zero Q
    (Nat.eq_zero_of_not_pos ((mem_singularLocus_iff Q).not.mp hQ))).1
  by_cases hord : 0 ≤ P.ord f
  · rw [ByProductDivisor.localDegree_eq_of_eq_stalk Q
        (stalk_adjoinOneDivisor_eq_one_of_mem (mem_localSubring_of_smooth_ord_nonneg hQ hP hord)),
      ByProductDivisor.localDegree_one, max_eq_left (by omega), zero_mul]
  · push Not at hord
    have hf0 : f ≠ 0 := fun h0 ↦ by rw [h0, Place.ord_zero] at hord; omega
    rw [ByProductDivisor.localDegree_eq_of_eq_stalk Q (stalk_adjoinOneDivisor_eq_principal_inv hf0
        (mem_localSubring_of_smooth_ord_nonneg hQ hP (by rw [P.ord_inv]; omega))),
      ByProductDivisor.localDegree_principal (inv_ne_zero hf0) Q,
      branches_toFinset_eq_singleton huni hP, Finset.sum_singleton, P.ord_inv,
      max_eq_right (by omega)]
/-- At every smooth point `Q`, the local gonality discrepancy vanishes: `ε_Q(f) = 0`. -/
theorem localGonalityDiscrepancy_eq_zero_of_notMem_singularLocus {Q : CodimensionOnePoint X}
    (hQ : Q ∉ singularLocus k X) (f : X.functionField) : localGonalityDiscrepancy k X Q f = 0 := by
  obtain ⟨P, hP⟩ := branches_nonempty (k := k) Q
  rw [localGonalityDiscrepancy_of_isUnibranch (branches_of_singularityDegree_eq_zero Q
      (Nat.eq_zero_of_not_pos ((mem_singularLocus_iff Q).not.mp hQ))).1 hP,
    localDegree_adjoinOneDivisor_of_notMem_singularLocus hQ hP, sub_self]
/-- At a non-split singularity `Q` with branch `P`, `ε_Q(f) = 1` iff `f ∈ 𝒪_P \ 𝒪_{X,Q}`, and
`ε_Q(f) = 0` otherwise. -/
theorem localGonalityDiscrepancy_of_isNonSplit {Q : CodimensionOnePoint X}
    {P : Place k X.functionField} (hns : IsNonSplitSingularity k X Q) (hP : P ∈ branches k X Q)
    (f : X.functionField) :
    (f ∈ P.integers ∧ f ∉ localSubring k X Q → localGonalityDiscrepancy k X Q f = 1) ∧
      (¬(f ∈ P.integers ∧ f ∉ localSubring k X Q) → localGonalityDiscrepancy k X Q f = 0) := by
  obtain ⟨_, hδQ, huni, _⟩ := (isNonSplitSingularity_iff Q).mp hns
  rw [localGonalityDiscrepancy_of_isUnibranch huni hP]
  refine ⟨fun ⟨hfP, hfR⟩ ↦ ?_, fun hnot ↦ ?_⟩
  · have hord := P.mem_integers_iff_ord_nonneg.mp hfP
    have hst_le : ((adjoinOneDivisor k X f).stalk Q).restrictScalars k ≤
        (integralClosureLocal k X Q).toSubmodule := fun z hz ↦ by
      change z ∈ (integralClosureLocal k X Q : Set X.functionField)
      rw [integralClosureLocal_eq_integers_unibranch huni hP]
      obtain ⟨r₁, r₂, rfl⟩ := Submodule.mem_span_pair.mp (by rwa [stalk_adjoinOneDivisor] at hz)
      change (r₁ : X.functionField) * 1 + (r₂ : X.functionField) * f ∈ P.integers; rw [mul_one]
      exact add_mem (((mem_branches_iff Q P).mp hP).1 r₁.2)
        (mul_mem (((mem_branches_iff Q P).mp hP).1 r₂.2) hfP)
    have ht := finrank_quotient_submoduleOf_tower (by
      rw [← ByProductDivisor.one_stalk_restrictScalars]; exact one_le_adjoinOneDivisor f Q)
      hst_le (finiteDimensional_integralClosureLocal_quot (k := k) Q)
    have hpos : 0 < Module.finrank k (↥(((adjoinOneDivisor k X f).stalk Q).restrictScalars k) ⧸
        (localSubring k X Q).toSubmodule.submoduleOf
          (((adjoinOneDivisor k X f).stalk Q).restrictScalars k)) := by
      have := ht.1; exact Module.finrank_pos_iff.mpr ⟨⟨0, Submodule.Quotient.mk ⟨f, by
        rw [Submodule.restrictScalars_mem, stalk_adjoinOneDivisor]
        exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩,
        fun h0 ↦ hfR ((Submodule.Quotient.mk_eq_zero _).mp h0.symm)⟩⟩
    have htot : Module.finrank k (↥(integralClosureLocal k X Q).toSubmodule ⧸
        (localSubring k X Q).toSubmodule.submoduleOf (integralClosureLocal k X Q).toSubmodule) =
        1 := by rw [← hδQ, singularityDegree_def]; rfl
    rw [ByProductDivisor.localDegree,
      ByProductDivisor.localDegreeOfSubmodule_eq_finrank_of_one_le Q (one_le_adjoinOneDivisor f Q),
      max_eq_left (by omega), zero_mul, sub_zero]; omega
  · by_cases hfP : f ∈ P.integers
    · have hord := P.mem_integers_iff_ord_nonneg.mp hfP
      rw [ByProductDivisor.localDegree_eq_of_eq_stalk Q
            (stalk_adjoinOneDivisor_eq_one_of_mem (by tauto)),
        ByProductDivisor.localDegree_one, max_eq_left (by omega), zero_mul, sub_self]
    · have hord : P.ord f < 0 := lt_of_not_ge fun h ↦ hfP (P.mem_integers_iff_ord_nonneg.mpr h)
      have hf0 : f ≠ 0 := fun h0 ↦ by rw [h0, Place.ord_zero] at hord; omega
      have hfinvR : f⁻¹ ∈ localSubring k X Q :=
        (localSubring_eq_constants_add_maxIdeal_of_isNonSplit Q P hns hP f⁻¹).mpr
          ⟨0, f⁻¹, P.mem_integers_iff_ord_nonneg.mpr (by rw [P.ord_inv]; omega),
            (P.valuation_lt_one_iff_ord_pos (inv_ne_zero hf0)).mpr (by rw [P.ord_inv]; omega),
            by simp⟩
      rw [ByProductDivisor.localDegree_eq_of_eq_stalk Q
            (stalk_adjoinOneDivisor_eq_principal_inv hf0 hfinvR),
        ByProductDivisor.localDegree_principal (inv_ne_zero hf0) Q,
        branches_toFinset_eq_singleton huni hP, Finset.sum_singleton, P.ord_inv,
        max_eq_right (by omega), sub_self]
theorem localGonalityDiscrepancy_eq_one_iff_of_isNonSplit {Q : CodimensionOnePoint X}
    {P : Place k X.functionField} (hns : IsNonSplitSingularity k X Q) (hP : P ∈ branches k X Q)
    (f : X.functionField) :
    localGonalityDiscrepancy k X Q f = 1 ↔ f ∈ P.integers ∧ f ∉ localSubring k X Q :=
  let ⟨h1, h0⟩ := localGonalityDiscrepancy_of_isNonSplit hns hP f
  ⟨fun heq ↦ by_contra fun hnot ↦ by have := h0 hnot; omega, h1⟩
theorem localGonalityDiscrepancy_eq_zero_iff_of_isNonSplit {Q : CodimensionOnePoint X}
    {P : Place k X.functionField} (hns : IsNonSplitSingularity k X Q) (hP : P ∈ branches k X Q)
    (f : X.functionField) :
    localGonalityDiscrepancy k X Q f = 0 ↔ ¬(f ∈ P.integers ∧ f ∉ localSubring k X Q) :=
  let ⟨h1, h0⟩ := localGonalityDiscrepancy_of_isNonSplit hns hP f
  ⟨fun heq h ↦ by have := h1 h; omega, h0⟩
theorem localGonalityDiscrepancy_mem_zero_one_of_isNonSplit {Q : CodimensionOnePoint X}
    {P : Place k X.functionField} (hns : IsNonSplitSingularity k X Q) (hP : P ∈ branches k X Q)
    (f : X.functionField) :
    localGonalityDiscrepancy k X Q f = 0 ∨ localGonalityDiscrepancy k X Q f = 1 :=
  (em (f ∈ P.integers ∧ f ∉ localSubring k X Q)).elim
    (fun h ↦ Or.inr ((localGonalityDiscrepancy_of_isNonSplit hns hP f).1 h))
    fun h ↦ Or.inl ((localGonalityDiscrepancy_of_isNonSplit hns hP f).2 h)
/-- At a rational unibranch point `Q` with rational branch `P`, `0 ≤ ε_Q(f) ≤ δ_Q`. -/
theorem localGonalityDiscrepancy_bounds_of_isUnibranch_degree_one {Q : CodimensionOnePoint X}
    {P : Place k X.functionField} (huni : IsUnibranch k X Q) (hP : P ∈ branches k X Q)
    (hdeg : P.degree = 1) {f : X.functionField} (hf0 : f ≠ 0) :
    0 ≤ localGonalityDiscrepancy k X Q f ∧
      localGonalityDiscrepancy k X Q f ≤ (singularityDegree k X Q : ℤ) := by
  rw [localGonalityDiscrepancy_of_isUnibranch_of_degree_eq_one huni hP hdeg,
    ByProductDivisor.localDegree, ByProductDivisor.localDegreeOfSubmodule_eq_finrank_of_one_le Q
      (one_le_adjoinOneDivisor f Q), stalk_adjoinOneDivisor]
  obtain ⟨hlo, hhi⟩ := finrank_adjoin_principal_bounds Q P huni hP hdeg f hf0
  change _ ≤ Module.finrank k (↥(_ : Submodule k _) ⧸
    (localSubring k X Q).toSubmodule.submoduleOf _) at hlo
  change Module.finrank k (↥(_ : Submodule k _) ⧸
    (localSubring k X Q).toSubmodule.submoduleOf _) ≤ _ at hhi
  rw [show max (0 : ℤ) (-P.ord f) = ((-P.ord f).toNat : ℤ) by
    by_cases h : 0 ≤ -P.ord f
    · rw [max_eq_right h, Int.toNat_of_nonneg h]
    · rw [max_eq_left (by omega), Int.toNat_of_nonpos (by omega), Nat.cast_zero]]
  exact ⟨by omega, by omega⟩
theorem abs_localGonalityDiscrepancy_le_of_isUnibranch_degree_one {Q : CodimensionOnePoint X}
    {P : Place k X.functionField} (huni : IsUnibranch k X Q) (hP : P ∈ branches k X Q)
    (hdeg : P.degree = 1) {f : X.functionField} (hf0 : f ≠ 0) :
    |localGonalityDiscrepancy k X Q f| ≤ (singularityDegree k X Q : ℤ) :=
  let ⟨h0, hle⟩ := localGonalityDiscrepancy_bounds_of_isUnibranch_degree_one huni hP hdeg hf0
  (abs_of_nonneg h0).symm ▸ hle
/-- **Proposition 4.3** (Equation (12)):
`deg_X 𝒪⟨1, f⟩ = deg_X̃(div_∞(f)) + ∑_{Q ∈ Sing(X)} ε_Q(f)`. -/
theorem degree_adjoinOneDivisor_eq {f : X.functionField} (hf0 : f ≠ 0) :
    (adjoinOneDivisor k X f).degree =
      (Divisor.poles (Scheme.IsCurveOver.isFunctionField (k := k)) (Units.mk0 f hf0)).degree +
        ∑ Q ∈ (finite_singularLocus (k := k) (X := X)).toFinset,
          localGonalityDiscrepancy k X Q f := by
  classical
  have hF : IsFunctionField k X.functionField := Scheme.IsCurveOver.isFunctionField (k := k)
  let u : X.functionFieldˣ := Units.mk0 f hf0; let S_P := (Divisor.poles hF u).support
  let S_Q := (ByProductDivisor.finite_support_localDegree (adjoinOneDivisor k X f)).toFinset ∪
    (finite_singularLocus (k := k) (X := X)).toFinset ∪ S_P.image (placeOfCodim (k := k))
  rw [ByProductDivisor.degree_eq_sum_of_subset _ (S := S_Q) fun Q hQ ↦ Finset.mem_coe.mpr
    (Finset.mem_union_left _ (Finset.mem_union_left _
      ((ByProductDivisor.finite_support_localDegree _).mem_toFinset.mpr hQ))),
    Finset.sum_congr rfl fun Q _ ↦ (show (adjoinOneDivisor k X f).localDegree Q =
      (∑ P ∈ (branches_finite (k := k) Q).toFinset, max 0 (-P.ord f) * (P.degree : ℤ)) +
        localGonalityDiscrepancy k X Q f by rw [localGonalityDiscrepancy_def]; ring),
    Finset.sum_add_distrib]
  congr 1
  · rw [sum_codim_branches_eq_sum_places (S_P := S_P)
          (fun P hP ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hP))
          (fun P ↦ max 0 (-P.ord f) * (P.degree : ℤ)) fun P hnot ↦ by
          have : 0 ≤ P.ord f := not_lt.mp fun hlt ↦
            hnot ((Divisor.mem_support_poles_iff hF).mpr (by simpa [u] using hlt))
          rw [max_eq_left (by omega), zero_mul], Divisor.degree_eq_sum_support]
    exact Finset.sum_congr rfl fun P _ ↦ by
      change max 0 (-P.ord f) * (P.degree : ℤ) = (Divisor.poles hF u).coeff P * (P.degree : ℤ)
      rw [Divisor.coeff_poles, max_comm]; rfl
  · exact (Finset.sum_subset_zero_on_sdiff
      (fun Q hQ ↦ Finset.mem_union_left _ (Finset.mem_union_right _ hQ))
      (fun Q hQ ↦ localGonalityDiscrepancy_eq_zero_of_notMem_singularLocus (fun hsing ↦
        (Finset.mem_sdiff.mp hQ).2
          ((finite_singularLocus (k := k) (X := X)).mem_toFinset.mpr hsing)) f)
      (fun _ _ ↦ rfl)).symm
/-- **Corollary of Proposition 4.3** (cf. [Car99, Theorem 2.2]): if every singularity of `X`
is non-split or rational unibranch with rational branch, then `deg_X̃(div_∞(f)) ≤ deg_X 𝒪⟨1, f⟩`. -/
theorem degree_poles_le_degree_adjoinOneDivisor
    (hsing : ∀ Q ∈ singularLocus k X, IsNonSplitSingularity k X Q ∨
      (IsRationalPoint k X Q ∧ IsUnibranch k X Q ∧ ∀ P ∈ branches k X Q, P.degree = 1))
    {f : X.functionField} (hf0 : f ≠ 0) :
    (Divisor.poles (Scheme.IsCurveOver.isFunctionField (k := k)) (Units.mk0 f hf0)).degree ≤
      (adjoinOneDivisor k X f).degree := by
  rw [degree_adjoinOneDivisor_eq hf0]
  have hnn : 0 ≤ ∑ Q ∈ (finite_singularLocus (k := k) (X := X)).toFinset,
      localGonalityDiscrepancy k X Q f := Finset.sum_nonneg fun Q hQ ↦ by
    obtain ⟨P, hP⟩ := branches_nonempty (k := k) Q
    rcases hsing Q ((finite_singularLocus (k := k) (X := X)).mem_toFinset.mp hQ) with
      hns | ⟨_, huni, hdeg1⟩
    · rcases localGonalityDiscrepancy_mem_zero_one_of_isNonSplit hns hP f with h | h <;> omega
    · exact (localGonalityDiscrepancy_bounds_of_isUnibranch_degree_one huni hP (hdeg1 P hP) hf0).1
  omega
end DegreeFormula

/-! ### Section 4: Regularity, Linkage, and Ordinary-Cusp Discrepancy (Lemmas 4.4–4.6) -/
section RegularityLinkageAndCusp
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
/-- **Lemma 4.4**: at a non-split singularity `Q` with branch `P`,
`f ∈ 𝒪_{X,Q}` iff `f ∈ 𝒪_P` and `f mod 𝔪_P ∈ k`. -/
theorem mem_localSubring_iff_of_isNonSplit {Q : CodimensionOnePoint X}
    {P : Place k X.functionField} (hns : IsNonSplitSingularity k X Q) (hP : P ∈ branches k X Q)
    (f : X.functionField) :
    f ∈ localSubring k X Q ↔
      ∃ hf : f ∈ P.integers,
        IsLocalRing.residue P.integers ⟨f, hf⟩ ∈ Set.range (algebraMap k P.ResidueField) :=
  mem_localSubring_iff_residue_mem_range_of_isNonSplit Q P hns hP f
/-- **Lemma 4.6**: if `Q` is a non-split singularity with branch `P` and
`f ∈ k(X) \ k` satisfies `ε_Q(f) = 0`, then `div_∞(f) ~ P + E` on `X̃` for some effective divisor
`E ≥ 0` with `deg(E) = deg(div_∞(f)) - 2`. -/
theorem exists_effective_linearlyEquivalent_of_discrepancy_eq_zero {Q : CodimensionOnePoint X}
    {P : Place k X.functionField} (hns : IsNonSplitSingularity k X Q) (hP : P ∈ branches k X Q)
    {f : X.functionField} (hf_nc : f ∉ Set.range (algebraMap k X.functionField))
    (hε : localGonalityDiscrepancy k X Q f = 0) :
    have hf0 : f ≠ 0 := fun h0 ↦ hf_nc ⟨0, by rw [map_zero, h0]⟩
    ∃ E : Divisor k X.functionField, 0 ≤ E ∧
      E.degree =
        (Divisor.poles (Scheme.IsCurveOver.isFunctionField (k := k)) (Units.mk0 f hf0)).degree - 2 ∧
      (Place.orderSystem (Scheme.IsCurveOver.isFunctionField (k := k))).LinearlyEquivalent
        (Divisor.poles (Scheme.IsCurveOver.isFunctionField (k := k)) (Units.mk0 f hf0))
        (WeilDivisor.ofPoint P + E) := by
  have hf0 : f ≠ 0 := fun h0 ↦ hf_nc ⟨0, by rw [map_zero, h0]⟩
  have hF : IsFunctionField k X.functionField := Scheme.IsCurveOver.isFunctionField (k := k)
  obtain ⟨_, _, _, hdeg2⟩ := (isNonSplitSingularity_iff Q).mp hns
  have hnot := (localGonalityDiscrepancy_eq_zero_iff_of_isNonSplit hns hP f).mp hε
  let u : X.functionFieldˣ := Units.mk0 f hf0
  have hsub_nn : ∀ D : Divisor k X.functionField, (∀ P', 0 ≤ D.coeff P') → 1 ≤ D.coeff P →
      0 ≤ D - WeilDivisor.ofPoint P := fun D hnn h1 P' ↦ by
    change 0 ≤ (D - WeilDivisor.ofPoint P).coeff P'; rw [WeilDivisor.coeff_sub]
    by_cases hPP' : P' = P
    · subst hPP'; rw [WeilDivisor.coeff_ofPoint_self]; omega
    · rw [WeilDivisor.coeff_ofPoint_of_ne hPP', sub_zero]; exact hnn P'
  by_cases hfP : f ∈ P.integers
  · obtain ⟨_, c, hc⟩ := (mem_localSubring_iff_of_isNonSplit hns hP f).mp (by tauto)
    let g : X.functionField := f - algebraMap k X.functionField c
    have hg0 : g ≠ 0 := fun h0 ↦ hf_nc ⟨c, (sub_eq_zero.mp h0).symm⟩
    have hgP : g ∈ P.integers := sub_mem hfP (P.algebraMap_mem_integers c)
    have hg_pos : 0 < P.ord g := (P.residue_eq_zero_iff_ord_pos (f := ⟨g, hgP⟩) hg0).mp (by
      rw [show (⟨g, hgP⟩ : P.integers) = ⟨f, hfP⟩ - algebraMap k P.integers c from Subtype.ext rfl,
        map_sub, ← P.algebraMap_residueField, hc, sub_self])
    let ug : X.functionFieldˣ := Units.mk0 g hg0
    have hpoles_eq : Divisor.poles hF ug = Divisor.poles hF u := WeilDivisor.ext fun P' ↦ by
      rw [Divisor.coeff_poles, Divisor.coeff_poles]; change max (-P'.ord g) 0 = max (-P'.ord f) 0
      by_cases hneg : P'.ord f < 0
      · by_cases hc0 : c = 0; · simp [g, hc0]
        have halg0 : algebraMap k X.functionField c ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors _
          (RingHom.injective _) (mem_nonZeroDivisors_of_ne_zero hc0)
        rw [show g = f + (-algebraMap k X.functionField c) by ring,
          P'.ord_add_eq_min_of_ord_ne hf0 (neg_ne_zero.mpr halg0)
            (by rw [P'.ord_neg, P'.ord_algebraMap]; omega),
          P'.ord_neg, P'.ord_algebraMap, min_eq_left (by omega)]
      · have hg_nn : 0 ≤ P'.ord g := P'.mem_integers_iff_ord_nonneg.mp (sub_mem
          (P'.mem_integers_iff_ord_nonneg.mpr (not_lt.mp hneg)) (P'.algebraMap_mem_integers c))
        rw [max_eq_right (by omega), max_eq_right (by omega)]
    refine ⟨Divisor.zeros hF ug - WeilDivisor.ofPoint P,
      hsub_nn _ (fun P' ↦ by rw [Divisor.coeff_zeros]; exact le_max_right _ _)
        (by rw [Divisor.coeff_zeros]; change 1 ≤ max (P.ord g) 0; omega),
      by rw [Divisor.degree_sub, Divisor.degree_zeros_eq_degree_poles hF ug, hpoles_eq,
        Divisor.degree_ofPoint, hdeg2 P hP]; rfl, by
      rw [add_sub_cancel, ← hpoles_eq]; exact (Divisor.linearlyEquivalent_iff hF).mpr ⟨ug⁻¹, by
        rw [Divisor.principal_inv, ← Divisor.zeros_sub_poles]; abel⟩⟩
  · have hord : P.ord f < 0 := lt_of_not_ge fun h ↦ hfP (P.mem_integers_iff_ord_nonneg.mpr h)
    refine ⟨Divisor.poles hF u - WeilDivisor.ofPoint P,
      hsub_nn _ (fun P' ↦ by rw [Divisor.coeff_poles]; exact le_max_right _ _)
        (by rw [Divisor.coeff_poles]; change 1 ≤ max (-P.ord f) 0; omega),
      by rw [Divisor.degree_sub, Divisor.degree_ofPoint, hdeg2 P hP]; rfl,
      by rw [add_sub_cancel]; exact (Divisor.linearlyEquivalent_iff hF).mpr ⟨1, by simp [u]⟩⟩
private theorem mem_closure_two_three_iff (n : ℕ) :
    n ∈ AddSubmonoid.closure ({2, 3} : Set ℕ) ↔ n ≠ 1 := by
  refine ⟨fun hn h1 ↦ ?_, fun hne ↦ ?_⟩
  · subst h1
    let S : AddSubmonoid ℕ :=
      { carrier := {m : ℕ | m ≠ 1}
        zero_mem' := by decide
        add_mem' := fun {a b} (ha : a ≠ 1) (hb : b ≠ 1) (h : a + b = 1) ↦ by omega }
    exact (AddSubmonoid.closure_le (S := S)).mpr (fun m hm ↦ (Set.mem_insert_iff.mp hm).elim
      (fun h ↦ by subst h; exact (by decide : (2 : ℕ) ≠ 1))
      fun h ↦ by rw [Set.mem_singleton_iff.mp h]; exact (by decide : (3 : ℕ) ≠ 1)) hn rfl
  · induction n using Nat.strong_induction_on with
    | ind n ih => match n with
      | 0 => exact zero_mem _ | 1 => exact (hne rfl).elim
      | 2 => exact AddSubmonoid.subset_closure (Set.mem_insert _ _)
      | 3 => exact AddSubmonoid.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      | m + 4 =>
        exact (show (m + 2) + 2 = m + 4 by omega) ▸ add_mem (ih (m + 2) (by omega) (by omega))
          (AddSubmonoid.subset_closure (Set.mem_insert (2 : ℕ) {3}))
/-- At an ordinary cusp `Q` with rational branch `P`, `δ_Q = 1`. -/
theorem singularityDegree_eq_one_of_isOrdinaryCusp {Q : CodimensionOnePoint X}
    {P : Place k X.functionField} (huni : IsUnibranch k X Q) (hP : P ∈ branches k X Q)
    (hdeg : P.degree = 1) (hcusp : IsOrdinaryCusp k X Q P) : singularityDegree k X Q = 1 := by
  rw [singularityDegree_eq_ncard_gaps Q P huni hP hdeg, (isOrdinaryCusp_iff Q P).mp hcusp,
    show (AddSubmonoid.closure ({2, 3} : Set ℕ) : Set ℕ)ᶜ = {1} from by
      ext n; simp [mem_closure_two_three_iff], Set.ncard_singleton]
private theorem sub_residue_mem_filtration_two {P : Place k X.functionField} (hdeg : P.degree = 1)
    {u : X.functionField} (huP : u ∈ P.integers)
    (hu : ∀ d : k, P.ord (u - algebraMap k _ d) ≠ 1) :
    ∃ d : k, u - algebraMap k _ d ∈ P.filtration 2 := by
  let d := (P.residueFieldEquivOfDegreeEqOne hdeg).symm (IsLocalRing.residue P.integers ⟨u, huP⟩)
  refine ⟨d, ?_⟩; by_cases h0 : u - algebraMap k _ d = 0
  · rw [h0]; exact (P.filtration 2).zero_mem
  · have hdP : u - algebraMap k _ d ∈ P.integers := sub_mem huP (P.algebraMap_mem_integers d)
    have hpos : 0 < P.ord (u - algebraMap k _ d) := (P.residue_eq_zero_iff_ord_pos
      (f := ⟨_, hdP⟩) h0).mp (by
        rw [show (⟨_, hdP⟩ : P.integers) = ⟨u, huP⟩ - algebraMap k P.integers d from
            Subtype.ext rfl, map_sub, ← P.algebraMap_residueField,
          ← P.residueFieldEquivOfDegreeEqOne_apply hdeg, AlgEquiv.apply_symm_apply, sub_self])
    have := hu d; exact (P.mem_filtration_iff_le_ord h0).mpr (by omega)
/-- At an ordinary cusp `Q` with rational branch `P`, `𝒪_{X,Q} = k + 𝔪_P²`, i.e., `z ∈ 𝒪_{X,Q}`
iff `z ∈ 𝒪_P` and `v_P(z - c) ≠ 1` for every `c ∈ k`. -/
theorem mem_localSubring_iff_of_isOrdinaryCusp {Q : CodimensionOnePoint X}
    {P : Place k X.functionField} (huni : IsUnibranch k X Q) (hP : P ∈ branches k X Q)
    (hdeg : P.degree = 1) (hcusp : IsOrdinaryCusp k X Q P) (z : X.functionField) :
    z ∈ localSubring k X Q ↔ z ∈ P.integers ∧ ∀ c : k, P.ord (z - algebraMap k _ c) ≠ 1 := by
  have hR_ne1 : ∀ r ∈ localSubring k X Q, ∀ c : k, P.ord (r - algebraMap k _ c) ≠ 1 :=
    fun r hr c hc1 ↦ (mem_closure_two_three_iff 1).mp ((isOrdinaryCusp_iff Q P).mp hcusp ▸
      (mem_valueSemigroup_iff Q P 1).mpr ⟨_, (localSubring k X Q).sub_mem hr
        ((localSubring k X Q).algebraMap_mem c),
        fun h0 ↦ by rw [h0, Place.ord_zero] at hc1; exact one_ne_zero hc1.symm, hc1⟩) rfl
  refine ⟨fun hzR ↦ ⟨((mem_branches_iff Q P).mp hP).1 hzR, hR_ne1 z hzR⟩, fun ⟨hzP, hne1⟩ ↦ ?_⟩
  set M : Submodule k X.functionField :=
    (localSubring k X Q).toSubmodule ⊔ Submodule.span k ({z} : Set X.functionField)
  have hM_le_IC : M ≤ (integralClosureLocal k X Q).toSubmodule := sup_le
    (fun w hw ↦ (mem_integralClosureLocal_iff_forall_branches Q w).mpr fun P' hP' ↦
      ((mem_branches_iff Q P').mp hP').1 hw)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (by
      change z ∈ (integralClosureLocal k X Q : Set X.functionField)
      rwa [integralClosureLocal_eq_integers_unibranch huni hP])))
  have hM_ne1 : ∀ w ∈ M, P.ord w ≠ 1 := fun w hw hw1 ↦ by
    obtain ⟨r, hr, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    obtain ⟨cr, hcr⟩ := sub_residue_mem_filtration_two hdeg
      (((mem_branches_iff Q P).mp hP).1 hr) (hR_ne1 r hr)
    obtain ⟨cz, hcz⟩ := sub_residue_mem_filtration_two hdeg hzP hne1
    have htail : (r + c • z) - algebraMap k _ (cr + c * cz) ∈ P.filtration 2 := by
      rw [show (r + c • z) - algebraMap k _ (cr + c * cz) = (r - algebraMap k _ cr) +
          algebraMap k _ c * (z - algebraMap k _ cz) by
            simp [Algebra.smul_def, map_add, map_mul]; ring]
      exact (P.filtration 2).add_mem hcr ((P.filtration 2).smul_mem c hcz)
    by_cases hc0 : cr + c * cz = 0
    · rw [hc0, map_zero, sub_zero] at htail
      have := (P.mem_filtration_iff_le_ord fun h0 ↦ by rw [h0, Place.ord_zero] at hw1; omega).mp
        htail; omega
    · have halg0 : algebraMap k X.functionField (cr + c * cz) ≠ 0 :=
        map_ne_zero_of_mem_nonZeroDivisors _ (RingHom.injective _)
          (mem_nonZeroDivisors_of_ne_zero hc0)
      rw [show r + c • z = ((r + c • z) - algebraMap k _ (cr + c * cz)) +
          algebraMap k _ (cr + c * cz) by ring] at hw1
      by_cases ht0 : (r + c • z) - algebraMap k _ (cr + c * cz) = 0
      · rw [ht0, zero_add, P.ord_algebraMap] at hw1; exact one_ne_zero hw1.symm
      · have ht2 := (P.mem_filtration_iff_le_ord ht0).mp htail
        rw [P.ord_add_eq_min_of_ord_ne ht0 halg0 (by rw [P.ord_algebraMap]; omega),
          P.ord_algebraMap, min_eq_right (by omega)] at hw1; exact one_ne_zero hw1.symm
  have hle_M : (localSubring k X Q).toSubmodule ≤ M := le_sup_left
  have ht := finrank_quotient_submoduleOf_tower hle_M hM_le_IC
    (finiteDimensional_integralClosureLocal_quot (k := k) Q)
  obtain ⟨π, hπ1, _⟩ := P.exists_ord_eq_one_and_forall_mem_ord_eq_zero (s := ∅)
  have hpos2 : 0 < Module.finrank k (↥(integralClosureLocal k X Q).toSubmodule ⧸
      M.submoduleOf (integralClosureLocal k X Q).toSubmodule) := by
    have := ht.2.1; exact Module.finrank_pos_iff.mpr ⟨⟨0, Submodule.Quotient.mk ⟨π, by
      change π ∈ (integralClosureLocal k X Q : Set X.functionField)
      rw [integralClosureLocal_eq_integers_unibranch huni hP]
      exact P.mem_integers_iff_ord_nonneg.mpr (by omega)⟩, fun h0 ↦
        hM_ne1 π (Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero _).mp h0.symm)) hπ1⟩⟩
  have htot : Module.finrank k (↥(integralClosureLocal k X Q).toSubmodule ⧸
      (localSubring k X Q).toSubmodule.submoduleOf (integralClosureLocal k X Q).toSubmodule) = 1 :=
    by rw [← singularityDegree_eq_one_of_isOrdinaryCusp huni hP hdeg hcusp, singularityDegree_def]
       rfl
  have := ht.1; have : Subsingleton (↥M ⧸ (localSubring k X Q).toSubmodule.submoduleOf M) :=
    Module.finrank_zero_iff.mp (show Module.finrank k _ = 0 by omega)
  exact Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim
    (Submodule.Quotient.mk (p := (localSubring k X Q).toSubmodule.submoduleOf M)
      ⟨z, Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton z))⟩) 0))
/-- **Lemma 4.7**: at an ordinary cusp `Q` with rational branch `P`, for every
nonzero `f ∈ k(X)ˣ`: `ε_Q(f) ∈ {0, 1}`, `ε_Q(f) = 1` when `v_P(f) = -1`, (i) for `f ∈ 𝒪_P`,
`ε_Q(f) = 0 ↔ f ∈ 𝒪_{X,Q}` (equivalently `∀ c : k, v_P(f - c) ≠ 1`), and (ii) `ε_Q(f) = 0` when
`v_P(f) ∈ {-2, -3}`. -/
theorem localGonalityDiscrepancy_of_isOrdinaryCusp {Q : CodimensionOnePoint X}
    {P : Place k X.functionField} (huni : IsUnibranch k X Q) (hP : P ∈ branches k X Q)
    (hdeg : P.degree = 1) (hcusp : IsOrdinaryCusp k X Q P) {f : X.functionField} (hf0 : f ≠ 0) :
    (localGonalityDiscrepancy k X Q f = 0 ∨ localGonalityDiscrepancy k X Q f = 1) ∧
      (P.ord f = -1 → localGonalityDiscrepancy k X Q f = 1) ∧
      (f ∈ P.integers → (localGonalityDiscrepancy k X Q f = 0 ↔ f ∈ localSubring k X Q)) ∧
      (f ∈ P.integers → (localGonalityDiscrepancy k X Q f = 0 ↔
        ∀ c : k, P.ord (f - algebraMap k _ c) ≠ 1)) ∧
      (P.ord f = -2 ∨ P.ord f = -3 → localGonalityDiscrepancy k X Q f = 0) := by
  have hbnds := localGonalityDiscrepancy_bounds_of_isUnibranch_degree_one huni hP hdeg hf0
  rw [singularityDegree_eq_one_of_isOrdinaryCusp huni hP hdeg hcusp, Nat.cast_one] at hbnds
  have hS : ∀ n : ℕ, n ∈ valueSemigroup k X Q P ↔ n ≠ 1 := fun n ↦ by
    rw [(isOrdinaryCusp_iff Q P).mp hcusp]; exact mem_closure_two_three_iff n
  have hvs_eq : (adjoinOneDivisor k X f).localDegree Q =
      ((valueSet P ((adjoinOneDivisor k X f).stalk Q : Set X.functionField) \
        ((Nat.cast : ℕ → ℤ) '' (valueSemigroup k X Q P : Set ℕ))).ncard : ℤ) := by
    rw [ByProductDivisor.localDegree, ByProductDivisor.localDegreeOfSubmodule_eq_finrank_of_one_le Q
      (one_le_adjoinOneDivisor f Q)]; congr 1
    exact finrank_fractionalIdeal_quot_eq_ncard_valueSet_sdiff Q P huni hP hdeg _
      (by rw [← ByProductDivisor.one_stalk_restrictScalars]; exact one_le_adjoinOneDivisor f Q)
      ((adjoinOneDivisor k X f).exists_denom Q)
  have hmem_S_Z : ∀ m : ℤ, m ∈ (Nat.cast : ℕ → ℤ) '' (valueSemigroup k X Q P : Set ℕ) ↔
      0 ≤ m ∧ m ≠ 1 := fun m ↦ by
    simp only [Set.mem_image, SetLike.mem_coe, hS]
    exact ⟨fun ⟨_, _, _⟩ ↦ ⟨by omega, by omega⟩,
      fun ⟨h0, _⟩ ↦ ⟨m.toNat, by omega, Int.toNat_of_nonneg h0⟩⟩
  have hfinG : (valueSet P ((adjoinOneDivisor k X f).stalk Q : Set X.functionField) \
      ((Nat.cast : ℕ → ℤ) '' (valueSemigroup k X Q P : Set ℕ))).Finite := by
    obtain ⟨d, hdR, hd0, hdD⟩ := (adjoinOneDivisor k X f).exists_denom Q
    have := ord_nonneg_of_mem_localSubring hP hdR
    exact (Finset.finite_toSet (Finset.Icc (-P.ord d) 1)).subset fun m ⟨hmV, hnotS⟩ ↦ by
      obtain ⟨z, hzD, hz0, rfl⟩ := (mem_valueSet_iff P _ _).mp hmV
      have hdz := ord_nonneg_of_mem_localSubring hP (hdD z hzD)
      rw [P.ord_mul hd0 hz0] at hdz; rw [Finset.mem_coe, Finset.mem_Icc]
      exact ⟨by omega, by_contra fun hgt ↦ hnotS ((hmem_S_Z _).mpr ⟨by omega, by omega⟩)⟩
  have hfD : f ∈ (adjoinOneDivisor k X f).stalk Q := by
    rw [stalk_adjoinOneDivisor]; exact Submodule.subset_span (by simp)
  have hreg_iff : f ∈ P.integers → (localGonalityDiscrepancy k X Q f = 0 ↔
      f ∈ localSubring k X Q) := fun hfP ↦ by
    have hord_nn := P.mem_integers_iff_ord_nonneg.mp hfP
    rw [localGonalityDiscrepancy_of_isUnibranch_of_degree_eq_one huni hP hdeg,
      max_eq_left (by omega), sub_zero]
    refine ⟨fun hdeg0 ↦ (mem_localSubring_iff_of_isOrdinaryCusp huni hP hdeg hcusp f).mpr
        ⟨hfP, fun c h1 ↦ ?_⟩, fun hfR ↦ by
      rw [ByProductDivisor.localDegree_eq_of_eq_stalk Q (stalk_adjoinOneDivisor_eq_one_of_mem hfR),
        ByProductDivisor.localDegree_one]⟩
    rw [hvs_eq] at hdeg0
    exact (Set.eq_empty_iff_forall_notMem.mp ((Set.ncard_eq_zero hfinG).mp (Int.ofNat.inj hdeg0)) 1)
      ⟨(mem_valueSet_iff P _ _).mpr ⟨f - algebraMap k _ c, Submodule.sub_mem _ hfD
        (one_le_adjoinOneDivisor f Q ((ByProductDivisor.mem_one_stalk_iff Q _).mpr
          ((localSubring k X Q).algebraMap_mem c))),
        fun h0 ↦ by rw [h0, Place.ord_zero] at h1; exact one_ne_zero h1.symm, h1⟩,
        fun h ↦ ((hmem_S_Z 1).mp h).2 rfl⟩
  refine ⟨by omega, fun hord1 ↦ ?_, hreg_iff, fun hfP ↦ (hreg_iff hfP).trans
      ⟨fun h ↦ ((mem_localSubring_iff_of_isOrdinaryCusp huni hP hdeg hcusp f).mp h).2,
       fun h ↦ (mem_localSubring_iff_of_isOrdinaryCusp huni hP hdeg hcusp f).mpr ⟨hfP, h⟩⟩,
    fun h23 ↦ ?_⟩
  · have h2mem : ({-1, 1} : Set ℤ) ⊆
        valueSet P ((adjoinOneDivisor k X f).stalk Q : Set X.functionField) \
          ((Nat.cast : ℕ → ℤ) '' (valueSemigroup k X Q P : Set ℕ)) := by
      rintro m (rfl | rfl)
      · exact ⟨(mem_valueSet_iff P _ _).mpr ⟨f, hfD, hf0, hord1⟩,
          fun h ↦ by have := (hmem_S_Z (-1)).mp h; omega⟩
      · obtain ⟨g, hgR, hg0, hg2⟩ := (mem_valueSemigroup_iff Q P 2).mp ((hS 2).mpr (by decide))
        exact ⟨(mem_valueSet_iff P _ _).mpr ⟨g * f,
          Submodule.smul_mem _ (⟨g, hgR⟩ : localSubring k X Q) hfD, mul_ne_zero hg0 hf0,
          by rw [P.ord_mul hg0 hf0, hg2, hord1]; norm_num⟩,
          fun h ↦ by have := (hmem_S_Z 1).mp h; omega⟩
    have hge2 := (Set.ncard_pair (by decide : (-1 : ℤ) ≠ 1)) ▸ Set.ncard_le_ncard h2mem hfinG
    have hle2 := hbnds.2; rw [localGonalityDiscrepancy_of_isUnibranch_of_degree_eq_one huni hP hdeg,
      hvs_eq, hord1] at hle2 ⊢; omega
  · have hbound : ∀ (n : ℕ) (S_up : Finset ℤ), P.ord f = -(n : ℤ) → S_up.card = n →
        (∀ m : ℤ, 0 ≤ m → m ≠ 1 → m - (n : ℤ) < 0 → m - (n : ℤ) ∈ S_up) → (1 : ℤ) ∈ S_up →
        localGonalityDiscrepancy k X Q f = 0 := fun n S_up hn hc hSneg h1S ↦ by
      have hle : (valueSet P ((adjoinOneDivisor k X f).stalk Q : Set X.functionField) \
          ((Nat.cast : ℕ → ℤ) '' (valueSemigroup k X Q P : Set ℕ))).ncard ≤ n := by
        rw [← hc, ← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard (fun m ⟨hmV, hnotS⟩ ↦ ?_) (Finset.finite_toSet S_up)
        obtain ⟨z, hzD, hz0, rfl⟩ := (mem_valueSet_iff P _ _).mp hmV
        by_cases hlt : P.ord z < 0
        · obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp (by rwa [stalk_adjoinOneDivisor] at hzD)
          rw [show a • (1 : X.functionField) + b • f = (a : X.functionField) +
              (b : X.functionField) * f by simp [Algebra.smul_def]] at hz0 hlt ⊢
          have ha_nn := ord_nonneg_of_mem_localSubring hP a.2
          have hb0 : (b : X.functionField) ≠ 0 :=
            fun h0 ↦ by rw [h0, zero_mul, add_zero] at hlt; omega
          have hb_nn := ord_nonneg_of_mem_localSubring hP b.2
          have hb_ne1 : (P.ord b.1).toNat ≠ 1 := (hS _).mp ((mem_valueSemigroup_iff Q P _).mpr
            ⟨b.1, b.2, hb0, (Int.toNat_of_nonneg hb_nn).symm⟩)
          have hord_eq : P.ord ((a : X.functionField) + (b : X.functionField) * f) =
              P.ord b.1 - (n : ℤ) := by
            by_cases ha0 : (a : X.functionField) = 0
            · rw [ha0, zero_add, P.ord_mul hb0 hf0, hn]; ring
            by_cases hbf : P.ord ((b : X.functionField) * f) < 0
            · rw [add_comm, P.ord_add_eq_min_of_ord_ne (mul_ne_zero hb0 hf0) ha0 (by omega),
                min_eq_left (by omega), P.ord_mul hb0 hf0, hn]; ring
            · have := P.mem_integers_iff_ord_nonneg.mp (add_mem
                (((mem_branches_iff Q P).mp hP).1 a.2)
                (P.mem_integers_iff_ord_nonneg.mpr (not_lt.mp hbf))); omega
          rw [hord_eq]; exact Finset.mem_coe.mpr (hSneg _ hb_nn (by omega) (by omega))
        · rw [show P.ord z = 1 from by_contra fun hne1 ↦ hnotS ((hmem_S_Z _).mpr
            ⟨not_lt.mp hlt, hne1⟩)]; exact Finset.mem_coe.mpr h1S
      have hleZ : localGonalityDiscrepancy k X Q f ≤ 0 := by
        rw [localGonalityDiscrepancy_of_isUnibranch_of_degree_eq_one huni hP hdeg, hvs_eq, hn,
          neg_neg, max_eq_right (Nat.cast_nonneg n)]; omega
      omega
    rcases h23 with h2 | h3
    · exact hbound 2 {-2, 1} h2 (by decide)
        (fun m _ _ _ ↦ by rw [show m = 0 by omega]; decide) (by decide)
    · exact hbound 3 {-3, -1, 1} h3 (by decide) (fun m _ _ _ ↦ by
        rcases (show m = 0 ∨ m = 2 by omega) with rfl | rfl <;> decide) (by decide)
end RegularityLinkageAndCusp
attribute [nolint defsWithUnderscore] ByProductDivisor.stalk ByProductDivisor.structureSheaf
  ByProductDivisor.instOne ByProductDivisor.instPartialOrder ByProductDivisor.instMul
  ByProductDivisor.globalSections ByProductDivisor.principalStalk ByProductDivisor.principal
  ByProductDivisor.LinearlyEquivalent ByProductDivisor.localDegreeOfSubmodule
  ByProductDivisor.localDegree ByProductDivisor.degree IsLinearSystem generatedDivisor IsFree
  IsBasePoint IsBasePointFree singularGonality adjoinOneDivisor localGonalityDiscrepancy
end Papers.arxiv_2609_22557
