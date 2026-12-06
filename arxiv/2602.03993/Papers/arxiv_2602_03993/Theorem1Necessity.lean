module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Arskyi and Oksana Bezushchak,
   "When Is a Bogolyubov Automorphism Inner?", arXiv:2602.03993 (2026-02-03),
   https://arxiv.org/abs/2602.03993v1. Original paper copyright (c) 2026 Nikita Arskyi and
   Oksana Bezushchak, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Papers.arxiv_2602_03993.Lemmas

import Mathlib.LinearAlgebra.CliffordAlgebra.Inversion
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Basic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalBasis

/-!
# Section 3 (Part 1): Clifford Volume Helpers and Necessity of the Innerness Criterion

This module establishes shared Clifford volume element, parity grading, and invariant subspace
determinant lemmas together with the necessity (`→`) direction `bogolyubov_isInner_mp` of the
main innerness criterion of Arskyi and Bezushchak (`arXiv:2602.03993`, Section 3).

## Main declarations

* `Papers.arxiv_2602_03993.ι_ne_zero_of_ne_zero`: injectivity of `CliffordAlgebra.ι` at nonzero
  vectors over a field of characteristic different from `2`.
* `Papers.arxiv_2602_03993.isUnit_list_prod` and
  `Papers.arxiv_2602_03993.isUnit_prod_map_ι_of_ortho`: invertibility of the Clifford volume
  element associated to an orthogonal basis of a finite-dimensional nondegenerate quadratic space.
* `Papers.arxiv_2602_03993.prod_map_ι_mul_eq_involute_mul`,
  `Papers.arxiv_2602_03993.mem_evenOdd_zero_of_commute_volume`, and
  `Papers.arxiv_2602_03993.mem_evenOdd_one_of_anticommute_volume`: supercommutation of an
  even-dimensional orthogonal volume element and parity detection via commutation/anticommutation.
* `Papers.arxiv_2602_03993.invariant_of_orthogonal_le_eigenspace`,
  `Papers.arxiv_2602_03993.det_restrictInvariant_eq_pow_mul_det_mapQ`, and
  `Papers.arxiv_2602_03993.finiteDimensional_cliffordAlgebra_of_finite`: invariance of
  orthogonal complements of eigenspaces, determinant reduction to the quotient by the `±1`
  eigenspace, and finite dimensionality of finite-dimensional Clifford algebras.
* `Papers.arxiv_2602_03993.bogolyubov_isInner_mp`: necessity direction of the innerness
  criterion for Bogolyubov automorphisms.

Source correspondence: Section 3 (`Proof of the Theorem`, necessity direction) of
`V3__1_.tex` (`arXiv:2602.03993`).

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2602_03993

open CliffordAlgebra

section Helpers

/-- Over a field of characteristic different from `2`, `ι f u ≠ 0` whenever `u ≠ 0`. -/
theorem ι_ne_zero_of_ne_zero {F V : Type*} [Field F] [NeZero (2 : F)]
    [AddCommGroup V] [Module F V] (f : QuadraticForm F V) {u : V} (hu : u ≠ 0) :
    ι f u ≠ 0 := by
  classical
  let _ : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne 2)
  let I := Module.Basis.ofVectorSpaceIndex F V
  let _ : LinearOrder I := linearOrderOfSTO WellOrderingRel
  let b : Module.Basis I F V := Module.Basis.ofVectorSpace F V
  let B := pbwBasis f b
  have hrepr : b.repr u ≠ 0 := fun h ↦ hu (b.repr.injective (by simp [h]))
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hrepr
  have hcoord : B.coord {i} (ι f u) = b.repr u i := by
    conv_lhs => rw [← b.linearCombination_repr u, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [map_sum, map_sum]
    rw [Finset.sum_eq_single i]
    · rw [map_smul, map_smul, ← orderedProd_singleton f b, ← pbwBasis_apply,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    · intro j _ hji
      rw [map_smul, map_smul, ← orderedProd_singleton f b, ← pbwBasis_apply,
        Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne (by simp [hji.symm]), smul_zero]
    · intro hni
      exact absurd hi hni
  intro h0
  rw [h0, map_zero] at hcoord
  exact (Finsupp.mem_support_iff.mp hi) hcoord.symm

/-- A product of units in a monoid is a unit. -/
theorem isUnit_list_prod {M : Type*} [Monoid M] :
    ∀ {l : List M}, (∀ x ∈ l, IsUnit x) → IsUnit l.prod
  | [], _ => isUnit_one
  | a :: _, h =>
    (h a (List.mem_cons_self ..)).mul
      (isUnit_list_prod fun x hx ↦ h x (List.mem_cons_of_mem _ hx))

/-- The product of `ι Q (b i)` over an orthogonal basis `b` of a finite-dimensional nondegenerate
quadratic space `(W, Q)` is a unit in `CliffordAlgebra Q`. -/
theorem isUnit_prod_map_ι_of_ortho {F W : Type*} [Field F] [NeZero (2 : F)]
    [AddCommGroup W] [Module F W] {Q : QuadraticForm F W} (hQ : Q.Nondegenerate) {n : ℕ}
    (b : Module.Basis (Fin n) F W) (hb : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) :
    IsUnit (((List.ofFn b).map (ι Q)).prod) := by
  have hQbi : ∀ i : Fin n, Q (b i) ≠ 0 := by
    intro i h0
    have hpolar : ∀ w : W, QuadraticMap.polar Q (b i) w = 0 := by
      intro w
      change Q.polarBilin (b i) w = 0
      rw [← b.linearCombination_repr w, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, QuadraticMap.polarBilin_apply_apply]
      by_cases hij : i = j
      · subst hij
        simp [QuadraticMap.polar_self, h0]
      · rw [(hb i j hij).polar_eq_zero, mul_zero]
    exact b.ne_zero i ((nondegenerate_iff_forall_polar_eq_zero Q).mp hQ (b i) hpolar)
  refine isUnit_list_prod fun x hx ↦ ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
  exact isUnit_ι_of_isUnit Q (isUnit_iff_ne_zero.mpr (hQbi i))

/-- Multiplying on the left by the volume element of an even-dimensional orthogonal basis twists any
Clifford element `y` by the grade involution `involute y`. -/
theorem prod_map_ι_mul_eq_involute_mul {F W : Type*} [Field F]
    [AddCommGroup W] [Module F W] {Q : QuadraticForm F W} {n : ℕ} (heven : Even n)
    (b : Module.Basis (Fin n) F W) (hb : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j))
    (y : CliffordAlgebra Q) :
    ((List.ofFn b).map (ι Q)).prod * y = involute y * ((List.ofFn b).map (ι Q)).prod := by
  let l : List W := List.ofFn b
  have hl : l.Pairwise Q.IsOrtho := List.pairwise_ofFn.mpr fun _ _ hij ↦ hb _ _ hij.ne
  have hlen : Even l.length := by simpa [l] using heven
  have hspan : Submodule.span F {x : W | x ∈ l} = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hw : w ∈ Submodule.span F (Set.range b) := by
      rw [b.span_eq]
      exact Submodule.mem_top
    have hset : Set.range b = {x : W | x ∈ l} := by
      ext x
      simp [l]
    rwa [hset] at hw
  induction y using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [involute.commutes, Algebra.commutes]
  | ι w =>
    rw [involute_ι, neg_mul, prod_map_ι_mul_ι_of_even_length hl hlen (hspan ▸ Submodule.mem_top)]
  | mul a b ha hb =>
    rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
  | add a b ha hb =>
    rw [map_add, mul_add, add_mul, ha, hb]

/-- An element commuting with the volume element of an even-dimensional nondegenerate orthogonal
basis lies in the even part `evenOdd Q 0`. -/
theorem mem_evenOdd_zero_of_commute_volume {F W : Type*} [Field F] [NeZero (2 : F)]
    [AddCommGroup W] [Module F W] {Q : QuadraticForm F W} (hQ : Q.Nondegenerate) {n : ℕ}
    (heven : Even n) (b : Module.Basis (Fin n) F W) (hb : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j))
    {u : CliffordAlgebra Q}
    (hcomm : u * ((List.ofFn b).map (ι Q)).prod = ((List.ofFn b).map (ι Q)).prod * u) :
    u ∈ evenOdd Q 0 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne 2)
  rw [← involute_eq_self_iff]
  have hunit : IsUnit (((List.ofFn b).map (ι Q)).prod) := isUnit_prod_map_ι_of_ortho hQ b hb
  have heq : involute u * ((List.ofFn b).map (ι Q)).prod = u * ((List.ofFn b).map (ι Q)).prod :=
    (prod_map_ι_mul_eq_involute_mul heven b hb u).symm.trans hcomm.symm
  exact hunit.mul_right_cancel heq

/-- An element anticommuting with the volume element of an even-dimensional nondegenerate orthogonal
basis lies in the odd part `evenOdd Q 1`. -/
theorem mem_evenOdd_one_of_anticommute_volume {F W : Type*} [Field F] [NeZero (2 : F)]
    [AddCommGroup W] [Module F W] {Q : QuadraticForm F W} (hQ : Q.Nondegenerate) {n : ℕ}
    (heven : Even n) (b : Module.Basis (Fin n) F W) (hb : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j))
    {u : CliffordAlgebra Q}
    (hanti : u * ((List.ofFn b).map (ι Q)).prod = -(((List.ofFn b).map (ι Q)).prod * u)) :
    u ∈ evenOdd Q 1 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne 2)
  rw [← involute_eq_neg_iff]
  have hunit : IsUnit (((List.ofFn b).map (ι Q)).prod) := isUnit_prod_map_ι_of_ortho hQ b hb
  have heq : involute u * ((List.ofFn b).map (ι Q)).prod =
      (-u) * ((List.ofFn b).map (ι Q)).prod := by
    rw [neg_mul, ← prod_map_ι_mul_eq_involute_mul heven b hb u, hanti, neg_neg]
  exact hunit.mul_right_cancel heq

/-- If a finite-dimensional nondegenerate subspace `W` has orthogonal complement contained in the
`ε`-eigenspace of an isometry `φ` (with `ε * ε = 1`), then `W` is `φ`-invariant. -/
theorem invariant_of_orthogonal_le_eigenspace {F V : Type*} [Field F] [NeZero (2 : F)]
    [AddCommGroup V] [Module F V] {f : QuadraticForm F V} (hf : f.Nondegenerate)
    (φ : f.IsometryEquiv f) {W : Submodule F V} [FiniteDimensional F W]
    (hWnd : (f.restrict W).Nondegenerate) {ε : F} (hε : ε * ε = 1)
    (hperp :
      LinearMap.BilinForm.orthogonal f.polarBilin W ≤ Module.End.eigenspace φ.toLinearMap ε) :
    ∀ w ∈ W, φ w ∈ W := by
  have : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne 2)
  let WOrtho := LinearMap.BilinForm.orthogonal f.polarBilin W
  have hcompl : IsCompl W WOrtho := hWnd.isCompl_orthogonal
  have hperp_nd : (f.restrict WOrtho).Nondegenerate := hf.nondegenerate_restrict_orthogonal hWnd
  intro w hw
  let p : W := W.projectionOnto WOrtho hcompl (φ w)
  let b : V := φ w - (p : V)
  have hb_mem : b ∈ WOrtho := by
    simpa [b, p, Submodule.coe_projectionOnto_apply] using Submodule.sub_projection_mem hcompl (φ w)
  have hb0 : (⟨b, hb_mem⟩ : WOrtho) = 0 := by
    refine (nondegenerate_iff_forall_polar_eq_zero (f.restrict WOrtho)).mp hperp_nd _ fun z ↦ ?_
    change QuadraticMap.polar f b (z : V) = 0
    have hz_eig : φ (z : V) = ε • (z : V) :=
      Module.End.mem_eigenspace_iff.mp (hperp z.2)
    have hbw : QuadraticMap.polar f (φ w) (z : V) = 0 := by
      have h1 : QuadraticMap.polar f (φ w) (φ (z : V)) = QuadraticMap.polar f w (z : V) := by
        simp only [QuadraticMap.polar, ← map_add, φ.map_app]
      have h2 : QuadraticMap.polar f w (z : V) = 0 :=
        (QuadraticMap.isOrtho_polarBilin.mp (z.2 w hw)).polar_eq_zero
      rw [hz_eig, QuadraticMap.polar_comm, QuadraticMap.polar_smul_left,
        QuadraticMap.polar_comm, smul_eq_mul] at h1
      calc QuadraticMap.polar f (φ w) (z : V)
          = (ε * ε) * QuadraticMap.polar f (φ w) (z : V) := by rw [hε, one_mul]
        _ = ε * (ε * QuadraticMap.polar f (φ w) (z : V)) := mul_assoc _ _ _
        _ = ε * QuadraticMap.polar f w (z : V) := by rw [h1]
        _ = 0 := by rw [h2, mul_zero]
    have hproj_w : QuadraticMap.polar f (p : V) (z : V) = 0 :=
      (QuadraticMap.isOrtho_polarBilin.mp (z.2 _ p.2)).polar_eq_zero
    simp only [b, QuadraticMap.polar_sub_left, hbw, hproj_w, sub_zero]
  have hb_eq : φ w - (p : V) = 0 := congrArg Subtype.val hb0
  have hφw_eq : φ w = (p : V) := sub_eq_zero.mp hb_eq
  rw [hφw_eq]
  exact p.2

/-- Relation between the determinant of `φ` restricted to a finite-dimensional invariant subspace
`W` (whose orthogonal complement lies in the `ε`-eigenspace) and the determinant of the induced map
on the quotient `V ⧸ eigenspace φ ε`. -/
theorem det_restrictInvariant_eq_pow_mul_det_mapQ {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {f : QuadraticForm F V} (φ : f.IsometryEquiv f)
    {W : Submodule F V} [FiniteDimensional F W] (hWinv : ∀ w ∈ W, φ w ∈ W)
    (hcompl : IsCompl W (LinearMap.BilinForm.orthogonal f.polarBilin W))
    {ε : F}
    (hperp :
      LinearMap.BilinForm.orthogonal f.polarBilin W ≤ Module.End.eigenspace φ.toLinearMap ε) :
    LinearMap.det (restrictInvariant φ hWinv).toLinearMap =
      ε ^ Module.finrank F ↥((Module.End.eigenspace φ.toLinearMap ε).comap W.subtype) *
        LinearMap.det
          (Submodule.mapQ (Module.End.eigenspace φ.toLinearMap ε)
            (Module.End.eigenspace φ.toLinearMap ε)
            φ.toLinearMap (eigenspace_invariant φ.toLinearMap ε)) := by
  let K := Module.End.eigenspace φ.toLinearMap ε
  let KW := K.comap W.subtype
  have hKW : KW ≤ Module.End.eigenspace (φ.toLinearMap.restrict hWinv) ε := by
    intro x hx
    rw [Module.End.mem_eigenspace_iff]
    ext
    exact Module.End.mem_eigenspace_iff.mp hx
  rw [toLinearMap_restrictInvariant, det_eq_pow_mul_det_mapQ (φ.toLinearMap.restrict hWinv) hKW,
    det_mapQ_restrict_eq φ.toLinearMap hcompl hperp hWinv (eigenspace_invariant φ.toLinearMap ε)]

private theorem exists_three_linearIndependent_of_infinite {F U : Type*} [Field F]
    [AddCommGroup U] [Module F U] (hinf : ¬ Module.Finite F U) {v : U} (hv : v ≠ 0) :
    ∃ v₁ v₂ : U, LinearIndependent F ![v, v₁, v₂] := by
  have hv₁_ex : ∃ v₁ : U, v₁ ∉ F ∙ v := by
    by_contra! hall
    have htop : (F ∙ v) = ⊤ := eq_top_iff.mpr fun x _ ↦ hall x
    exact hinf (Module.Finite.equiv (LinearEquiv.ofTop (F ∙ v) htop))
  obtain ⟨v₁, hv₁⟩ := hv₁_ex
  let S₁ : Submodule F U := Submodule.span F {v, v₁}
  have hS₁_fin : Module.Finite F ↥S₁ :=
    FiniteDimensional.span_of_finite F (Set.toFinite {v, v₁})
  have hv₂_ex : ∃ v₂ : U, v₂ ∉ S₁ := by
    by_contra! hall
    have htop : S₁ = ⊤ := eq_top_iff.mpr fun x _ ↦ hall x
    exact hinf (Module.Finite.equiv (LinearEquiv.ofTop S₁ htop))
  obtain ⟨v₂, hv₂⟩ := hv₂_ex
  refine ⟨v₁, v₂, Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_⟩
  rw [Fin.sum_univ_three] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hc
  have hc2 : c 2 = 0 := by
    by_contra hc2_ne
    apply hv₂
    have hv₂_eq : v₂ = (-(c 2)⁻¹ * c 0) • v + (-(c 2)⁻¹ * c 1) • v₁ := by
      have h1 : c 2 • v₂ = -(c 0 • v + c 1 • v₁) := eq_neg_of_add_eq_zero_right hc
      calc v₂ = (c 2)⁻¹ • (c 2 • v₂) := (inv_smul_smul₀ hc2_ne v₂).symm
        _ = (c 2)⁻¹ • (-(c 0 • v + c 1 • v₁)) := by rw [h1]
        _ = (-(c 2)⁻¹ * c 0) • v + (-(c 2)⁻¹ * c 1) • v₁ := by
          rw [smul_neg, smul_add, neg_add, mul_smul, mul_smul, neg_smul, neg_smul]
    rw [hv₂_eq]
    exact S₁.add_mem
      (S₁.smul_mem _ (Submodule.subset_span (Set.mem_insert v {v₁})))
      (S₁.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem v (Set.mem_singleton v₁))))
  rw [hc2, zero_smul, add_zero] at hc
  have hc1 : c 1 = 0 := by
    by_contra hc1_ne
    apply hv₁
    rw [Submodule.mem_span_singleton]
    refine ⟨-(c 1)⁻¹ * c 0, ?_⟩
    have h1 : c 1 • v₁ = -(c 0 • v) := eq_neg_of_add_eq_zero_right hc
    calc (-(c 1)⁻¹ * c 0) • v = (c 1)⁻¹ • (-(c 0 • v)) := by
          rw [mul_smul, neg_smul, smul_neg]
      _ = (c 1)⁻¹ • (c 1 • v₁) := by rw [← h1]
      _ = v₁ := inv_smul_smul₀ hc1_ne v₁
  rw [hc1, zero_smul, add_zero] at hc
  have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right hv
  fin_cases i <;> assumption

private theorem span_pair_inf_eq_singleton {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {v v₁ v₂ : V} (hlin : LinearIndependent F ![v, v₁, v₂]) :
    Submodule.span F {v, v₁} ⊓ Submodule.span F {v, v₂} = F ∙ v := by
  apply le_antisymm
  · intro x hx
    have hx₁ : x ∈ Submodule.span F {v, v₁} := hx.1
    have hx₂ : x ∈ Submodule.span F {v, v₂} := hx.2
    rw [Submodule.mem_span_pair] at hx₁ hx₂
    obtain ⟨a₁, b₁, rfl⟩ := hx₁
    obtain ⟨a₂, b₂, hEq⟩ := hx₂
    rw [Fintype.linearIndependent_iff] at hlin
    have h0 : (a₁ - a₂) • (![v, v₁, v₂] 0) + b₁ • (![v, v₁, v₂] 1) +
        (-b₂) • (![v, v₁, v₂] 2) = 0 := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        sub_smul, neg_smul]
      calc a₁ • v - a₂ • v + b₁ • v₁ + -(b₂ • v₂)
          = (a₁ • v + b₁ • v₁) - (a₂ • v + b₂ • v₂) := by abel
        _ = 0 := sub_eq_zero.mpr hEq.symm
    have hsum3 : ∑ i : Fin 3, (![a₁ - a₂, b₁, -b₂] i) • (![v, v₁, v₂] i) = 0 := by
      rw [Fin.sum_univ_three]
      exact h0
    have hb₁0 : b₁ = 0 := by
      simpa using hlin ![a₁ - a₂, b₁, -b₂] hsum3 1
    rw [hb₁0, zero_smul, add_zero]
    exact Submodule.mem_span_singleton.mpr ⟨a₁, rfl⟩
  · refine le_inf ?_ ?_
    · exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert v {v₁}))
    · exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert v {v₂}))

/-- The Clifford algebra of a finite-dimensional quadratic space over a field of characteristic
different from `2` is finite-dimensional. -/
theorem finiteDimensional_cliffordAlgebra_of_finite {F W : Type*} [Field F]
    [NeZero (2 : F)] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (Q : QuadraticForm F W) :
    FiniteDimensional F (CliffordAlgebra Q) := by
  classical
  let _ : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne 2)
  let I := Module.Basis.ofVectorSpaceIndex F W
  let _ : LinearOrder I := linearOrderOfSTO WellOrderingRel
  exact Module.Finite.of_basis (pbwBasis Q (Module.Basis.ofVectorSpace F W))

end Helpers

section Necessity

/-- **Necessity direction of the innerness criterion** (Arskyi–Bezushchak, `arXiv:2602.03993`,
Section 3): if the Bogolyubov automorphism `equivOfIsometry φ` of `CliffordAlgebra f` is inner
(where `(V, f)` is an infinite-dimensional nondegenerate quadratic space over a field `F` of
characteristic different from `2`), then either:
1. `φ` is finitary and either `φ = QuadraticMap.IsometryEquiv.refl f` or
   `det(φ|_{V / V(1)}) = 1`; or
2. `-φ` is finitary, `φ ≠ -Id`, `k = dim_F(V / V(-1)) ≥ 1`, and
   `(-1)^k * det(φ|_{V / V(-1)}) = -1`. -/
theorem bogolyubov_isInner_mp {F V : Type*} [Field F] [NeZero (2 : F)]
    [AddCommGroup V] [Module F V] (hinf : ¬ Module.Finite F V)
    {f : QuadraticForm F V} (hf : f.Nondegenerate) (φ : f.IsometryEquiv f)
    (hinner : IsInner (equivOfIsometry φ)) :
    (IsFinitary φ.toLinearMap ∧
      (φ = QuadraticMap.IsometryEquiv.refl f ∨
        LinearMap.det
          (Submodule.mapQ (Module.End.eigenspace φ.toLinearMap 1)
            (Module.End.eigenspace φ.toLinearMap 1)
            φ.toLinearMap (eigenspace_invariant φ.toLinearMap 1)) = 1)) ∨
    (IsFinitary (negSelf φ).toLinearMap ∧
      φ ≠ negSelf (QuadraticMap.IsometryEquiv.refl f) ∧
      1 ≤ Module.finrank F (V ⧸ Module.End.eigenspace φ.toLinearMap (-1)) ∧
      (-1 : F) ^ Module.finrank F (V ⧸ Module.End.eigenspace φ.toLinearMap (-1)) *
        LinearMap.det
          (Submodule.mapQ (Module.End.eigenspace φ.toLinearMap (-1))
            (Module.End.eigenspace φ.toLinearMap (-1))
            φ.toLinearMap (eigenspace_invariant φ.toLinearMap (-1))) = -1) := by
  let _ : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne 2)
  rw [isInner_def] at hinner
  obtain ⟨x, hx⟩ := hinner
  obtain ⟨W₀, hW₀fin, hxW₀⟩ := exists_finiteDimensional_subspace_mem f (x : CliffordAlgebra f)
  obtain ⟨V', hW₀V', hV'fin, hV'even, hV'nd⟩ := exists_nondegenerate_even_supmodule hinf hf W₀
  have hxV' : (x : CliffordAlgebra f) ∈ subspaceAlgebra f V' :=
    subspaceAlgebra_mono hW₀V' hxW₀
  let V'Ortho := LinearMap.BilinForm.orthogonal f.polarBilin V'
  have hcompl : IsCompl V' V'Ortho := hV'nd.isCompl_orthogonal
  have hperp_nd : (f.restrict V'Ortho).Nondegenerate :=
    hf.nondegenerate_restrict_orthogonal hV'nd
  have hperp_inf : ¬ Module.Finite F V'Ortho := by
    intro hfin_perp
    exact hinf (Module.Finite.equiv (Submodule.prodEquivOfIsCompl V' V'Ortho hcompl))
  have hfix_cent : ∀ g ∈ Subalgebra.centralizer F
      (subspaceAlgebra f V' : Set (CliffordAlgebra f)),
      equivOfIsometry φ g = g := by
    intro g hg
    have hcomm : g * (x : CliffordAlgebra f) = (x : CliffordAlgebra f) * g :=
      ((Subalgebra.mem_centralizer_iff F).mp hg (x : CliffordAlgebra f) hxV').symm
    rw [hx, ← hcomm, mul_assoc, Units.mul_inv, mul_one]
  let n := Module.finrank F V'
  have hn_even : Even n := hV'even
  obtain ⟨v, hv_ortho, _⟩ := hV'nd.exists_orthogonal_basis
  have hEigVec : ∀ u : V'Ortho, ∃ c : F, φ.toLinearMap (u : V) = c • (u : V) := by
    intro u
    by_cases hu0 : (u : V) = 0
    · exact ⟨1, by simp [hu0]⟩
    · have hu_ne : u ≠ 0 := fun h ↦ hu0 (congrArg Subtype.val h)
      obtain ⟨u₁, u₂, hlin3⟩ := exists_three_linearIndependent_of_infinite hperp_inf hu_ne
      have hlin3V : LinearIndependent F ![(u : V), (u₁ : V), (u₂ : V)] := by
        have hmap := hlin3.map' V'Ortho.subtype (Submodule.ker_subtype V'Ortho)
        have heq : (⇑V'Ortho.subtype ∘ ![u, u₁, u₂]) = ![(u : V), (u₁ : V), (u₂ : V)] := by
          ext i; fin_cases i <;> rfl
        rwa [heq] at hmap
      have hlin01 : LinearIndependent F ![(u : V), (u₁ : V)] := by
        have hsub : (![(u : V), (u₁ : V)] : Fin 2 → V) =
            ![(u : V), (u₁ : V), (u₂ : V)] ∘ Fin.castSucc := by
          ext i; fin_cases i <;> rfl
        rw [hsub]
        exact hlin3V.comp _ (Fin.castSucc_injective 2)
      have hlin02 : LinearIndependent F ![(u : V), (u₂ : V)] := by
        have hsub : (![(u : V), (u₂ : V)] : Fin 2 → V) =
            ![(u : V), (u₁ : V), (u₂ : V)] ∘ ![0, 2] := by
          ext i; fin_cases i <;> rfl
        rw [hsub]
        exact hlin3V.comp _ (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
      have hmem_cent : ∀ w : V'Ortho,
          ι f (u : V) * ι f (w : V) ∈
            Subalgebra.centralizer F (subspaceAlgebra f V' : Set (CliffordAlgebra f)) := by
        intro w
        rw [mem_centralizer_subspaceAlgebra_iff hV'nd hn_even v hv_ortho]
        refine ⟨ι (f.restrict V'Ortho) u * ι (f.restrict V'Ortho) w, ?_, 0,
          Submodule.zero_mem _, ?_⟩
        · simpa using prod_map_ι_mem_evenOdd_zero_of_even_length (Q := f.restrict V'Ortho)
            (l := [u, w]) (by simp)
        · rw [map_mul, subspaceMap_ι, subspaceMap_ι, map_zero, mul_zero, add_zero]
      have hinv1 := span_pair_invariant_of_equivOfIsometry_mul_eq φ hlin01
        (hfix_cent _ (hmem_cent u₁))
      have hinv2 := span_pair_invariant_of_equivOfIsometry_mul_eq φ hlin02
        (hfix_cent _ (hmem_cent u₂))
      have hmem_inter : φ (u : V) ∈
          Submodule.span F {(u : V), (u₁ : V)} ⊓ Submodule.span F {(u : V), (u₂ : V)} :=
        ⟨hinv1.1, hinv2.1⟩
      rw [span_pair_inf_eq_singleton hlin3V, Submodule.mem_span_singleton] at hmem_inter
      obtain ⟨c, hc⟩ := hmem_inter
      exact ⟨c, hc.symm⟩
  obtain ⟨c, hc⟩ :=
    exists_eq_smul_of_forall_mem_span (W := V'Ortho) φ.toLinearMap fun w hw ↦ hEigVec ⟨w, hw⟩
  have hc_sq : c ^ 2 = 1 := by
    have : Nontrivial V'Ortho := by
      rw [Submodule.nontrivial_iff_ne_bot]
      intro hbot
      apply hperp_inf
      rw [hbot]
      infer_instance
    obtain ⟨z, hz⟩ := hperp_nd.exists_isUnit
    have hfz : f (z : V) ≠ 0 := IsUnit.ne_zero hz
    have hmap : f (φ (z : V)) = f (z : V) := φ.map_app (z : V)
    have hφz : φ (z : V) = c • (z : V) := hc (z : V) z.2
    rw [hφz, QuadraticMap.map_smul, smul_eq_mul, ← sq, mul_eq_right₀ hfz] at hmap
    exact hmap
  have hc_cases : c = 1 ∨ c = -1 := sq_eq_one_iff.mp hc_sq
  let ω : CliffordAlgebra f := ((List.ofFn fun i : Fin n ↦ (v i : V)).map (ι f)).prod
  have hω_eq : ω = subspaceMap f V' (((List.ofFn v).map (ι (f.restrict V'))).prod) := by
    rw [subspaceMap_def, map_list_prod, List.map_map]
    refine congrArg List.prod (List.ext_getElem (by simp [n]) fun i hi₁ hi₂ ↦ ?_)
    simp
  have hω_unit : IsUnit ω := by
    rw [hω_eq]
    exact (isUnit_prod_map_ι_of_ortho hV'nd v hv_ortho).map _
  have hperp_nontriv : Nontrivial V'Ortho := by
    rw [Submodule.nontrivial_iff_ne_bot]
    intro hbot
    apply hperp_inf
    rw [hbot]
    infer_instance
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : V'Ortho)
  have hu₀V : (u₀ : V) ≠ 0 := fun h ↦ hu₀ (Subtype.ext h)
  have hωu_cent : ω * ι f (u₀ : V) ∈
      Subalgebra.centralizer F (subspaceAlgebra f V' : Set (CliffordAlgebra f)) := by
    rw [mem_centralizer_subspaceAlgebra_iff hV'nd hn_even v hv_ortho]
    refine ⟨0, Submodule.zero_mem _, ι (f.restrict V'Ortho) u₀,
      ι_mem_evenOdd_one _ u₀, ?_⟩
    rw [map_zero, zero_add, subspaceMap_ι]
  have hωu_fix : equivOfIsometry φ (ω * ι f (u₀ : V)) = ω * ι f (u₀ : V) :=
    hfix_cent _ hωu_cent
  rcases hc_cases with rfl | rfl
  · left
    have hperp_le : V'Ortho ≤ Module.End.eigenspace φ.toLinearMap 1 := by
      intro w hw
      rw [Module.End.mem_eigenspace_iff]
      simpa using hc w hw
    have hfin : IsFinitary φ.toLinearMap := by
      rw [isFinitary_def]
      exact finite_quotient_of_isCompl hcompl hperp_le
    have hV'inv : ∀ w ∈ V', φ w ∈ V' :=
      invariant_of_orthogonal_le_eigenspace hf φ hV'nd (one_mul 1) hperp_le
    let φV' := restrictInvariant φ hV'inv
    have hω_act : equivOfIsometry φ ω = LinearMap.det φV'.toLinearMap • ω := by
      rw [hω_eq, equivOfIsometry_subspaceMap φ φV' (coe_restrictInvariant_apply φ hV'inv),
        equivOfIsometry_prod_map_ι_eq_det_smul φV' v hv_ortho, map_smul]
    have hu₀_act : equivOfIsometry φ (ι f (u₀ : V)) = ι f (u₀ : V) := by
      rw [equivOfIsometry_apply, map_apply_ι]
      have h1 : φ.toIsometry (u₀ : V) = (u₀ : V) := by
        change φ.toLinearMap (u₀ : V) = (u₀ : V)
        simpa using hc (u₀ : V) u₀.2
      rw [h1]
    rw [map_mul, hω_act, hu₀_act, smul_mul_assoc] at hωu_fix
    have hdet1 : LinearMap.det φV'.toLinearMap = 1 := by
      have hsub : (LinearMap.det φV'.toLinearMap - 1) • (ω * ι f (u₀ : V)) = 0 := by
        rw [sub_smul, one_smul, hωu_fix, sub_self]
      have hnz : ω * ι f (u₀ : V) ≠ 0 := by
        intro h0
        exact ι_ne_zero_of_ne_zero f hu₀V
          (hω_unit.mul_right_inj.mp (h0.trans (mul_zero _).symm))
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hnz)
    have hdet_quot : LinearMap.det
        (Submodule.mapQ (Module.End.eigenspace φ.toLinearMap 1)
          (Module.End.eigenspace φ.toLinearMap 1)
          φ.toLinearMap (eigenspace_invariant φ.toLinearMap 1)) = 1 := by
      rw [det_restrictInvariant_eq_pow_mul_det_mapQ φ hV'inv hcompl hperp_le, one_pow,
        one_mul] at hdet1
      exact hdet1
    exact ⟨hfin, Or.inr hdet_quot⟩
  · right
    have hperp_le : V'Ortho ≤ Module.End.eigenspace φ.toLinearMap (-1) := by
      intro w hw
      rw [Module.End.mem_eigenspace_iff]
      exact hc w hw
    have hfin_neg_aux : Module.Finite F (V ⧸ Module.End.eigenspace φ.toLinearMap (-1)) :=
      finite_quotient_of_isCompl hcompl hperp_le
    have hfin_neg : IsFinitary (negSelf φ).toLinearMap := by
      rw [isFinitary_def, toLinearMap_negSelf, eigenspace_neg_one_eq_neg_eigenspace_one]
      exact hfin_neg_aux
    have hV'inv : ∀ w ∈ V', φ w ∈ V' :=
      invariant_of_orthogonal_le_eigenspace hf φ hV'nd (by norm_num) hperp_le
    let φV' := restrictInvariant φ hV'inv
    have hω_act : equivOfIsometry φ ω = LinearMap.det φV'.toLinearMap • ω := by
      rw [hω_eq, equivOfIsometry_subspaceMap φ φV' (coe_restrictInvariant_apply φ hV'inv),
        equivOfIsometry_prod_map_ι_eq_det_smul φV' v hv_ortho, map_smul]
    have hu₀_act : equivOfIsometry φ (ι f (u₀ : V)) = -(ι f (u₀ : V)) := by
      rw [equivOfIsometry_apply, map_apply_ι]
      have h1 : φ.toIsometry (u₀ : V) = -(u₀ : V) := by
        change φ.toLinearMap (u₀ : V) = -(u₀ : V)
        simpa using hc (u₀ : V) u₀.2
      rw [h1, map_neg]
    rw [map_mul, hω_act, hu₀_act, smul_mul_assoc, mul_neg, smul_neg] at hωu_fix
    have hdet_neg1 : LinearMap.det φV'.toLinearMap = -1 := by
      have hsub : (-LinearMap.det φV'.toLinearMap - 1) • (ω * ι f (u₀ : V)) = 0 := by
        rw [sub_smul, neg_smul, one_smul, hωu_fix, sub_self]
      have hnz : ω * ι f (u₀ : V) ≠ 0 := by
        intro h0
        exact ι_ne_zero_of_ne_zero f hu₀V
          (hω_unit.mul_right_inj.mp (h0.trans (mul_zero _).symm))
      have hneg : -LinearMap.det φV'.toLinearMap = 1 :=
        sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hnz)
      exact neg_eq_iff_eq_neg.mp hneg
    have hformula :
        (-1 : F) ^ Module.finrank F (V ⧸ Module.End.eigenspace φ.toLinearMap (-1)) *
          LinearMap.det
            (Submodule.mapQ (Module.End.eigenspace φ.toLinearMap (-1))
              (Module.End.eigenspace φ.toLinearMap (-1))
              φ.toLinearMap (eigenspace_invariant φ.toLinearMap (-1))) = -1 := by
      rw [det_restrictInvariant_eq_pow_mul_det_mapQ φ hV'inv hcompl hperp_le,
        neg_one_pow_finrank_comap_eq_of_even hcompl hperp_le hn_even] at hdet_neg1
      exact hdet_neg1
    have hk_pos : 1 ≤ Module.finrank F (V ⧸ Module.End.eigenspace φ.toLinearMap (-1)) := by
      by_contra hk0
      push Not at hk0
      have hk_eq0 : Module.finrank F (V ⧸ Module.End.eigenspace φ.toLinearMap (-1)) = 0 := by
        omega
      have : Subsingleton (V ⧸ Module.End.eigenspace φ.toLinearMap (-1)) :=
        Module.finrank_zero_iff.mp hk_eq0
      have hdet_triv : LinearMap.det
          (Submodule.mapQ (Module.End.eigenspace φ.toLinearMap (-1))
            (Module.End.eigenspace φ.toLinearMap (-1))
            φ.toLinearMap (eigenspace_invariant φ.toLinearMap (-1))) = 1 :=
        LinearMap.det_eq_one_of_subsingleton _
      rw [hk_eq0, pow_zero, one_mul, hdet_triv] at hformula
      have h2 : (2 : F) = 0 := by
        calc (2 : F) = 1 - (-1) := by ring
          _ = 0 := sub_eq_zero.mpr hformula
      exact NeZero.ne 2 h2
    have hne_negId : φ ≠ negSelf (QuadraticMap.IsometryEquiv.refl f) := by
      intro heq
      have htop : Module.End.eigenspace φ.toLinearMap (-1) = ⊤ := by
        ext w
        rw [Module.End.mem_eigenspace_iff]
        have hw : φ w = -w := by
          have h0 := DFunLike.congr_fun heq w
          rw [negSelf_apply] at h0
          exact h0
        simp [hw]
      have hk0 : Module.finrank F (V ⧸ Module.End.eigenspace φ.toLinearMap (-1)) = 0 := by
        rw [htop]
        exact Module.finrank_zero_of_subsingleton
      omega
    exact ⟨hfin_neg, hne_negId, hk_pos, hformula⟩

end Necessity

end Papers.arxiv_2602_03993
