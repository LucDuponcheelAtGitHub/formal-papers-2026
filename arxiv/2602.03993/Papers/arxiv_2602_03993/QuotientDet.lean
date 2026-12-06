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

public import PaperLib.LinearAlgebra.QuadraticForm.NondegenerateSubspace
public import Mathlib.LinearAlgebra.Determinant
public import Papers.arxiv_2602_03993.Defs

import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.QuadraticForm.Radical

/-!
# Quotient determinants and nondegenerate subspace recalls

This module provides linear-algebraic helpers for determinants on quotient spaces, scalar
multiples on subspaces, and recalls of nondegenerate finite-dimensional subspace existence for
quadratic forms.

## Main declarations

* `Papers.arxiv_2602_03993.nondegenerate_iff_forall_polar_eq_zero`,
  `Papers.arxiv_2602_03993.exists_nondegenerate_supmodule`, and
  `Papers.arxiv_2602_03993.exists_nondegenerate_even_supmodule`: recalls of nondegeneracy and
  nondegenerate subspace embedding results from
  `PaperLib.LinearAlgebra.QuadraticForm.NondegenerateSubspace`.
* `Papers.arxiv_2602_03993.det_eq_pow_mul_det_mapQ`: determinant factorization across an
  eigenspace submodule and the induced quotient endomorphism.
* `Papers.arxiv_2602_03993.exists_eq_smul_of_forall_mem_span`: global scalar action from
  pointwise collinearity on a subspace.
* `Papers.arxiv_2602_03993.quotientRestrictEquivOfIsCompl`,
  `Papers.arxiv_2602_03993.quotientRestrictEquivOfIsCompl_apply_mk`,
  `Papers.arxiv_2602_03993.finite_quotient_of_isCompl`,
  `Papers.arxiv_2602_03993.det_mapQ_restrict_eq`, and
  `Papers.arxiv_2602_03993.neg_one_pow_finrank_comap_eq_of_even`: quotient restriction
  equivalence, finiteness, determinant invariance, and parity sign identities across complementary
  submodules.
-/

public section

namespace Papers.arxiv_2602_03993

section NondegenerateSupmoduleRecalls

/-- Over a field of characteristic different from `2`, a quadratic form is nondegenerate if and
only if only the zero vector is polar-orthogonal to the entire space. -/
theorem nondegenerate_iff_forall_polar_eq_zero {F V : Type*} [Field F] [NeZero (2 : F)]
    [AddCommGroup V] [Module F V] (f : QuadraticForm F V) :
    f.Nondegenerate ↔ ∀ v : V, (∀ w : V, QuadraticMap.polar f v w = 0) → v = 0 :=
  QuadraticForm.nondegenerate_iff_forall_polar_eq_zero f

/-- Every finite-dimensional subspace of a nondegenerate quadratic space over a field of
characteristic different from `2` embeds into a finite-dimensional nondegenerate subspace. -/
theorem exists_nondegenerate_supmodule {F V : Type*} [Field F] [NeZero (2 : F)]
    [AddCommGroup V] [Module F V] {f : QuadraticForm F V} (hf : f.Nondegenerate)
    (W : Submodule F V) [FiniteDimensional F W] :
    ∃ U : Submodule F V, W ≤ U ∧ FiniteDimensional F U ∧ (f.restrict U).Nondegenerate :=
  QuadraticForm.exists_nondegenerate_supmodule hf W

/-- Every finite-dimensional subspace of an infinite-dimensional nondegenerate quadratic space
over a field of characteristic different from `2` embeds into an even-dimensional finite-dimensional
nondegenerate subspace. -/
theorem exists_nondegenerate_even_supmodule {F V : Type*} [Field F] [NeZero (2 : F)]
    [AddCommGroup V] [Module F V] {f : QuadraticForm F V}
    (hinf : ¬ Module.Finite F V) (hf : f.Nondegenerate)
    (W : Submodule F V) [FiniteDimensional F W] :
    ∃ V' : Submodule F V,
      W ≤ V' ∧ FiniteDimensional F V' ∧ Even (Module.finrank F V') ∧
        (f.restrict V').Nondegenerate :=
  QuadraticForm.exists_nondegenerate_even_supmodule hinf hf W

end NondegenerateSupmoduleRecalls

section EndomorphismHelpers

/-- Determinant of an endomorphism on a finite-dimensional space factored across an eigenspace
submodule `K` and the induced quotient endomorphism on `V ⧸ K`. -/
theorem det_eq_pow_mul_det_mapQ {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (T : Module.End F V) {K : Submodule F V} {ε : F}
    (hK : K ≤ T.eigenspace ε)
    (hK_inv : K ≤ K.comap T := fun x hx ↦ by
      rw [Submodule.mem_comap, Module.End.mem_eigenspace_iff.mp (hK hx)]
      exact K.smul_mem ε hx) :
    LinearMap.det T = ε ^ Module.finrank F K * LinearMap.det (Submodule.mapQ K K T hK_inv) := by
  rw [LinearMap.det_eq_det_mul_det K T hK_inv]
  have hres : T.restrict hK_inv = ε • (LinearMap.id : K →ₗ[F] K) := by
    ext x
    simp [Module.End.mem_eigenspace_iff.mp (hK x.2)]
  rw [hres, LinearMap.det_smul, LinearMap.det_id, mul_one]

/-- If a linear endomorphism maps every vector of a subspace `W` to a scalar multiple of itself,
then there is a single scalar `c` such that `T w = c • w` for all `w ∈ W`. -/
theorem exists_eq_smul_of_forall_mem_span {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {W : Submodule F V} (T : Module.End F V) (hT : ∀ w ∈ W, ∃ c : F, T w = c • w) :
    ∃ c : F, ∀ w ∈ W, T w = c • w := by
  by_cases hW : W = ⊥
  · refine ⟨0, fun w hw ↦ ?_⟩
    rw [hW, Submodule.mem_bot] at hw
    simp [hw]
  · obtain ⟨w₀, hw₀, hw₀_ne⟩ := (Submodule.ne_bot_iff W).mp hW
    obtain ⟨c₀, hc₀⟩ := hT w₀ hw₀
    refine ⟨c₀, fun w hw ↦ ?_⟩
    by_cases hspan : w ∈ F ∙ w₀
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hspan
      rw [map_smul, hc₀, smul_comm]
    · obtain ⟨c, hc⟩ := hT w hw
      obtain ⟨d, hd⟩ := hT (w₀ + w) (W.add_mem hw₀ hw)
      have hlin : (c₀ - d) • w₀ = (d - c) • w := by
        have hsum : c₀ • w₀ + c • w = d • w₀ + d • w := by
          rw [← hc₀, ← hc, ← map_add, hd, smul_add]
        calc
          (c₀ - d) • w₀ = c₀ • w₀ - d • w₀ := sub_smul c₀ d w₀
          _ = d • w - c • w := sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using hsum)
          _ = (d - c) • w := (sub_smul d c w).symm
      have hdc : d - c = 0 := by
        by_contra hdc_ne
        apply hspan
        rw [Submodule.mem_span_singleton]
        refine ⟨(d - c)⁻¹ * (c₀ - d), ?_⟩
        rw [mul_smul, hlin, inv_smul_smul₀ hdc_ne]
      have hd_eq_c : d = c := sub_eq_zero.mp hdc
      have hc₀d : (c₀ - d) • w₀ = 0 := by
        rw [hlin, hdc, zero_smul]
      have hc₀_eq_d : c₀ = d := sub_eq_zero.mp ((smul_eq_zero.mp hc₀d).resolve_right hw₀_ne)
      rw [hc, ← hd_eq_c, ← hc₀_eq_d]

end EndomorphismHelpers

section QuotientHelpers

/-- When `V'` and `W` are complementary submodules with `W ≤ K`, the quotient `V' ⧸ K ∩ V'` is
canonically linearly equivalent to `V ⧸ K`. -/
noncomputable def quotientRestrictEquivOfIsCompl {R V : Type*} [Ring R] [AddCommGroup V]
    [Module R V] {V' W K : Submodule R V} (hVW : IsCompl V' W) (hWK : W ≤ K) :
    (V' ⧸ K.comap V'.subtype) ≃ₗ[R] (V ⧸ K) where
  toFun := (K.comap V'.subtype).liftQ (K.mkQ ∘ₗ V'.subtype) (by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ])
  invFun := K.liftQ ((K.comap V'.subtype).mkQ ∘ₗ V'.projectionOnto W hVW) (fun x hx ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
      Submodule.coe_projectionOnto_apply]
    have hsub : x - V'.projection W hVW x ∈ W := Submodule.sub_projection_mem hVW x
    have hmem : x - (x - V'.projection W hVW x) ∈ K := K.sub_mem hx (hWK hsub)
    simpa using hmem)
  left_inv x := by
    induction x using Submodule.Quotient.induction_on with
    | H v' => simp
  right_inv x := by
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      simp only [LinearMap.coe_comp, Submodule.liftQ_apply, Function.comp_apply,
        Submodule.mkQ_apply, Submodule.coe_subtype, Submodule.coe_projectionOnto_apply]
      rw [Submodule.Quotient.eq]
      have hsub : V'.projection W hVW v - v ∈ W := by
        simpa using neg_mem (Submodule.sub_projection_mem hVW v)
      exact hWK hsub
  map_add' := map_add _
  map_smul' := map_smul _

@[simp]
theorem quotientRestrictEquivOfIsCompl_apply_mk {R V : Type*} [Ring R] [AddCommGroup V]
    [Module R V] {V' W K : Submodule R V} (hVW : IsCompl V' W) (hWK : W ≤ K) (v' : V') :
    quotientRestrictEquivOfIsCompl hVW hWK (Submodule.Quotient.mk v') =
      Submodule.Quotient.mk (v' : V) :=
  (rfl)

/-- If `V'` is finite and complementary to `W ≤ K`, then `V ⧸ K` is finite. -/
theorem finite_quotient_of_isCompl {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {V' W K : Submodule R V} (hVW : IsCompl V' W) (hWK : W ≤ K) [Module.Finite R V'] :
    Module.Finite R (V ⧸ K) :=
  Module.Finite.equiv (quotientRestrictEquivOfIsCompl hVW hWK)

/-- If `V'` and `W` are complementary submodules with `W ≤ K`, and both `V'` and `K` are
`T`-invariant, then the quotient endomorphism induced by `T` on `V ⧸ K` has the same determinant
as the quotient endomorphism induced by `T|_V'` on `V' ⧸ K ∩ V'`. -/
theorem det_mapQ_restrict_eq {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {V' W K : Submodule R V} (T : Module.End R V) (hVW : IsCompl V' W) (hWK : W ≤ K)
    (hV' : V' ≤ V'.comap T) (hK : K ≤ K.comap T)
    (hK_res : K.comap V'.subtype ≤
        (K.comap V'.subtype).comap (T.restrict (p := V') (q := V') hV') :=
      fun _ hx ↦ hK hx) :
    LinearMap.det
        (Submodule.mapQ (K.comap V'.subtype) (K.comap V'.subtype)
          (T.restrict (p := V') (q := V') hV') hK_res) =
      LinearMap.det (Submodule.mapQ K K T hK) := by
  let e := quotientRestrictEquivOfIsCompl hVW hWK
  rw [← LinearMap.det_conj _ e]
  refine congrArg LinearMap.det (LinearMap.ext fun q ↦ ?_)
  induction q using Submodule.Quotient.induction_on with
  | H v =>
    obtain ⟨q', hq'⟩ := e.surjective (Submodule.Quotient.mk v)
    induction q' using Submodule.Quotient.induction_on with
    | H v' =>
      rw [← hq']
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
      change quotientRestrictEquivOfIsCompl hVW hWK
          (Submodule.mapQ (K.comap V'.subtype) (K.comap V'.subtype)
            (T.restrict (p := V') (q := V') hV') hK_res
            (e.symm (e (Submodule.Quotient.mk v')))) =
        Submodule.mapQ K K T hK (e (Submodule.Quotient.mk v'))
      rw [e.symm_apply_apply]
      simp [e]

/-- If `V'` is finite-dimensional of even dimension and complementary to `W ≤ K`, then
`(-1) ^ dim (K ∩ V') = (-1) ^ dim (V ⧸ K)`. -/
theorem neg_one_pow_finrank_comap_eq_of_even {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {V' W K : Submodule F V} (hVW : IsCompl V' W) (hWK : W ≤ K)
    [FiniteDimensional F V'] (heven : Even (Module.finrank F V')) :
    (-1 : F) ^ Module.finrank F ↥(K.comap V'.subtype) =
      (-1 : F) ^ Module.finrank F (V ⧸ K) := by
  have hsum : Module.finrank F (V ⧸ K) + Module.finrank F ↥(K.comap V'.subtype) =
      Module.finrank F V' := by
    rw [← (quotientRestrictEquivOfIsCompl hVW hWK).finrank_eq]
    exact (K.comap V'.subtype).finrank_quotient_add_finrank
  obtain ⟨m, hm⟩ := heven
  have hpow_sum : (-1 : F) ^ (Module.finrank F (V ⧸ K) + Module.finrank F ↥(K.comap V'.subtype)) =
      1 := by
    rw [hsum, hm, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hsq : (-1 : F) ^ Module.finrank F (V ⧸ K) * (-1 : F) ^ Module.finrank F (V ⧸ K) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc
    (-1 : F) ^ Module.finrank F ↥(K.comap V'.subtype)
        = 1 * (-1 : F) ^ Module.finrank F ↥(K.comap V'.subtype) := (one_mul _).symm
    _ = ((-1 : F) ^ Module.finrank F (V ⧸ K) * (-1 : F) ^ Module.finrank F (V ⧸ K)) *
          (-1 : F) ^ Module.finrank F ↥(K.comap V'.subtype) := by rw [hsq]
    _ = (-1 : F) ^ Module.finrank F (V ⧸ K) *
          ((-1 : F) ^ Module.finrank F (V ⧸ K) *
            (-1 : F) ^ Module.finrank F ↥(K.comap V'.subtype)) := mul_assoc _ _ _
    _ = (-1 : F) ^ Module.finrank F (V ⧸ K) *
          (-1 : F) ^ (Module.finrank F (V ⧸ K) + Module.finrank F ↥(K.comap V'.subtype)) := by
      rw [pow_add]
    _ = (-1 : F) ^ Module.finrank F (V ⧸ K) := by rw [hpow_sum, mul_one]

end QuotientHelpers

end Papers.arxiv_2602_03993
