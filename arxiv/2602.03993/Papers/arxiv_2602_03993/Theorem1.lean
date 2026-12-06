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

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Papers.arxiv_2602_03993.Theorem1Necessity

import Mathlib.LinearAlgebra.CliffordAlgebra.Inversion
import TauCeti.Algebra.CentralSimple.SkolemNoether
import TauCeti.LinearAlgebra.CliffordAlgebra.CentralSimple.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalBasis

/-!
# Section 3 (Part 2): Sufficiency and Main Criterion for Inner Bogolyubov Automorphisms

This module proves the sufficiency (`←`) direction `bogolyubov_isInner_mpr` via the
Skolem–Noether theorem on finite-dimensional even Clifford algebras and combines it with
`bogolyubov_isInner_mp` to establish the main characterization theorem of Arskyi and Bezushchak
(`arXiv:2602.03993`, Section 3).

## Main declarations

* `Papers.arxiv_2602_03993.bogolyubov_isInner_mpr`: sufficiency direction of the innerness
  criterion for Bogolyubov automorphisms.
* `Papers.arxiv_2602_03993.bogolyubov_isInner_iff`: necessary and sufficient condition for the
  Bogolyubov automorphism `equivOfIsometry φ` of `CliffordAlgebra f` to be inner over any field
  `F` of characteristic different from `2`.
* `Papers.arxiv_2602_03993.bogolyubov_isInner_iff_of_isAlgClosed`: specialization of
  `bogolyubov_isInner_iff` to an algebraically closed field `F` of characteristic different
  from `2`, matching Theorem `\label{Th_1}` of `V3__1_.tex` verbatim.

Source correspondence: Theorem `\label{Th_1}` and Section 3 (`Proof of the Theorem`, sufficiency
direction) of `V3__1_.tex` (`arXiv:2602.03993`).

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2602_03993

open CliffordAlgebra

section MainTheorem

/-- **Sufficiency direction of the innerness criterion** (Arskyi–Bezushchak, `arXiv:2602.03993`,
Section 3): if `(V, f)` is an infinite-dimensional nondegenerate quadratic space over a field `F`
of characteristic different from `2` and `φ : f.IsometryEquiv f` satisfies either:
1. `φ` is finitary and either `φ = QuadraticMap.IsometryEquiv.refl f` or
   `det(φ|_{V / V(1)}) = 1`; or
2. `-φ` is finitary, `φ ≠ -Id`, `k = dim_F(V / V(-1)) ≥ 1`, and
   `(-1)^k * det(φ|_{V / V(-1)}) = -1`,
then the Bogolyubov automorphism `equivOfIsometry φ` of `CliffordAlgebra f` is inner. -/
theorem bogolyubov_isInner_mpr {F V : Type*} [Field F] [NeZero (2 : F)]
    [AddCommGroup V] [Module F V] (hinf : ¬ Module.Finite F V)
    {f : QuadraticForm F V} (hf : f.Nondegenerate) (φ : f.IsometryEquiv f)
    (hcond :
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
              φ.toLinearMap (eigenspace_invariant φ.toLinearMap (-1))) = -1)) :
    IsInner (equivOfIsometry φ) := by
  let _ : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne 2)
  rcases hcond with ⟨hfin, hcases⟩ | ⟨hfin_neg, _, _, hformula⟩
  · rcases hcases with rfl | hdet1
    · rw [equivOfIsometry_refl]
      exact isInner_refl
    · obtain ⟨V', hV'fin, hV'even, hV'nd, hV'inv, hperp_le⟩ :=
        exists_even_nondegenerate_invariant_orthogonal_le_eigenspace_one hinf hf φ hfin
      let V'Ortho := LinearMap.BilinForm.orthogonal f.polarBilin V'
      have hcompl : IsCompl V' V'Ortho := hV'nd.isCompl_orthogonal
      let φV' := restrictInvariant φ hV'inv
      have : FiniteDimensional F (CliffordAlgebra (f.restrict V')) :=
        finiteDimensional_cliffordAlgebra_of_finite (f.restrict V')
      have : Algebra.IsCentral F (CliffordAlgebra (f.restrict V')) :=
        CliffordAlgebra.isCentral_of_even_finrank hV'nd hV'even
      have : IsSimpleRing (CliffordAlgebra (f.restrict V')) :=
        CliffordAlgebra.isSimpleRing_of_even_finrank hV'nd hV'even
      obtain ⟨u, hu⟩ := TauCeti.exists_unit_conj_of_algEquiv (K := F) (equivOfIsometry φV')
      let n := Module.finrank F V'
      have hn_even : Even n := hV'even
      obtain ⟨v, hv_ortho, _⟩ := hV'nd.exists_orthogonal_basis
      let ωV' : CliffordAlgebra (f.restrict V') := ((List.ofFn v).map (ι (f.restrict V'))).prod
      have hdetV' : LinearMap.det φV'.toLinearMap = 1 := by
        rw [det_restrictInvariant_eq_pow_mul_det_mapQ φ hV'inv hcompl hperp_le, one_pow,
          one_mul, hdet1]
      have hu_comm_ω : (u : CliffordAlgebra (f.restrict V')) * ωV' =
          ωV' * (u : CliffordAlgebra (f.restrict V')) := by
        have h1 : equivOfIsometry φV' ωV' = ωV' := by
          rw [equivOfIsometry_prod_map_ι_eq_det_smul φV' v hv_ortho, hdetV', one_smul]
        rw [hu ωV'] at h1
        calc (u : CliffordAlgebra (f.restrict V')) * ωV'
            = ((u : CliffordAlgebra (f.restrict V')) * ωV' *
                (↑u⁻¹ : CliffordAlgebra (f.restrict V'))) *
                (u : CliffordAlgebra (f.restrict V')) := by
              rw [mul_assoc, Units.inv_mul, mul_one]
          _ = ωV' * (u : CliffordAlgebra (f.restrict V')) := by rw [h1]
      have hu_even : (u : CliffordAlgebra (f.restrict V')) ∈ evenOdd (f.restrict V') 0 :=
        mem_evenOdd_zero_of_commute_volume hV'nd hn_even v hv_ortho hu_comm_ω
      let x : (CliffordAlgebra f)ˣ := Units.map (subspaceMap f V').toMonoidHom u
      rw [isInner_def]
      refine ⟨x, fun a ↦ ?_⟩
      suffices h : (equivOfIsometry φ).toAlgHom =
          { toRingHom :=
              { toFun := fun b ↦ (x : CliffordAlgebra f) * b * (↑x⁻¹ : CliffordAlgebra f)
                map_one' := by simp
                map_mul' := fun a b ↦ by
                  simp only [mul_assoc]
                  congr 2
                  rw [← mul_assoc (↑x⁻¹ : CliffordAlgebra f), Units.inv_mul, one_mul]
                map_zero' := by simp
                map_add' := fun a b ↦ by simp only [mul_add, add_mul] }
            commutes' := fun r ↦ by
              dsimp only
              rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one,
                Units.mul_inv] } from
        AlgHom.congr_fun h a
      apply CliffordAlgebra.hom_ext
      ext w
      change (equivOfIsometry φ) (ι f w) =
        (x : CliffordAlgebra f) * ι f w * (↑x⁻¹ : CliffordAlgebra f)
      rw [equivOfIsometry_apply, map_apply_ι]
      let w₁ : V' := V'.projectionOnto V'Ortho hcompl w
      have hdecomp : w = (w₁ : V) + (w - (w₁ : V)) := by abel
      rw [hdecomp, map_add, map_add, map_add, mul_add, add_mul]
      congr 1
      · have h1 : ι f (φ.toIsometry (w₁ : V)) =
            subspaceMap f V' (equivOfIsometry φV' (ι (f.restrict V') w₁)) := by
          rw [← equivOfIsometry_subspaceMap φ φV' (coe_restrictInvariant_apply φ hV'inv),
            subspaceMap_ι, equivOfIsometry_apply, map_apply_ι]
        rw [h1, hu, map_mul, map_mul, subspaceMap_ι]
        simp [x, Units.coe_map]
      · have hw₂ : w - (w₁ : V) ∈ V'Ortho := by
          simpa [w₁, Submodule.coe_projectionOnto_apply] using
            Submodule.sub_projection_mem hcompl w
        have hφw₂ : φ.toIsometry (w - (w₁ : V)) = w - (w₁ : V) := by
          have hmem := hperp_le hw₂
          rw [Module.End.mem_eigenspace_iff, one_smul] at hmem
          exact hmem
        rw [hφw₂]
        have hcomm_x : Commute (ι f (w - (w₁ : V))) (x : CliffordAlgebra f) := by
          have heq_ι : ι f (w - (w₁ : V)) =
              subspaceMap f V'Ortho (ι (f.restrict V'Ortho) ⟨_, hw₂⟩) :=
            (subspaceMap_ι f V'Ortho ⟨_, hw₂⟩).symm
          rw [heq_ι]
          have hcomm_raw := commute_map_mul_map_of_isOrtho_of_mem_evenOdd_zero_right
            (subspaceIsometry f V'Ortho) (subspaceIsometry f V')
            (fun a b ↦ by
              rw [subspaceIsometry_apply, subspaceIsometry_apply]
              exact (QuadraticMap.isOrtho_polarBilin.mp (a.2 (b : V) b.2)).symm)
            (ι (f.restrict V'Ortho) ⟨_, hw₂⟩) (u : CliffordAlgebra (f.restrict V'))
            (ι_mem_evenOdd_one _ _) hu_even
          rw [← subspaceMap_def, ← subspaceMap_def] at hcomm_raw
          simpa [x, Units.coe_map] using hcomm_raw
        rw [← hcomm_x.eq, mul_assoc, Units.mul_inv, mul_one]
  · have hfin_aux : Module.Finite F (V ⧸ Module.End.eigenspace φ.toLinearMap (-1)) := by
      rw [isFinitary_def, toLinearMap_negSelf, eigenspace_neg_one_eq_neg_eigenspace_one]
        at hfin_neg
      exact hfin_neg
    obtain ⟨V', hV'fin, hV'even, hV'nd, hV'inv, hperp_le⟩ :=
      exists_even_nondegenerate_invariant_orthogonal_le_eigenspace_neg_one hinf hf φ hfin_aux
    let V'Ortho := LinearMap.BilinForm.orthogonal f.polarBilin V'
    have hcompl : IsCompl V' V'Ortho := hV'nd.isCompl_orthogonal
    let φV' := restrictInvariant φ hV'inv
    let ψV' := negSelf φV'
    have : FiniteDimensional F (CliffordAlgebra (f.restrict V')) :=
      finiteDimensional_cliffordAlgebra_of_finite (f.restrict V')
    have : Algebra.IsCentral F (CliffordAlgebra (f.restrict V')) :=
      CliffordAlgebra.isCentral_of_even_finrank hV'nd hV'even
    have : IsSimpleRing (CliffordAlgebra (f.restrict V')) :=
      CliffordAlgebra.isSimpleRing_of_even_finrank hV'nd hV'even
    obtain ⟨u, hu⟩ := TauCeti.exists_unit_conj_of_algEquiv (K := F) (equivOfIsometry ψV')
    let n := Module.finrank F V'
    have hn_even : Even n := hV'even
    obtain ⟨v, hv_ortho, _⟩ := hV'nd.exists_orthogonal_basis
    let ωV' : CliffordAlgebra (f.restrict V') := ((List.ofFn v).map (ι (f.restrict V'))).prod
    have hωV'_unit : IsUnit ωV' := isUnit_prod_map_ι_of_ortho hV'nd v hv_ortho
    have hdetV' : LinearMap.det φV'.toLinearMap = -1 := by
      rw [det_restrictInvariant_eq_pow_mul_det_mapQ φ hV'inv hcompl hperp_le,
        neg_one_pow_finrank_comap_eq_of_even hcompl hperp_le hn_even, hformula]
    have hdet_ψV' : LinearMap.det ψV'.toLinearMap = -1 := by
      have hneg_map : ψV'.toLinearMap = (-1 : F) • φV'.toLinearMap := by
        ext z
        simp [ψV']
      rw [hneg_map, LinearMap.det_smul, hdetV']
      have hpow1 : (-1 : F) ^ Module.finrank F V' = 1 := hn_even.neg_one_pow
      rw [hpow1, one_mul]
    have hu_anti_ω : (u : CliffordAlgebra (f.restrict V')) * ωV' =
        -(ωV' * (u : CliffordAlgebra (f.restrict V'))) := by
      have h1 : equivOfIsometry ψV' ωV' = -ωV' := by
        rw [equivOfIsometry_prod_map_ι_eq_det_smul ψV' v hv_ortho, hdet_ψV', neg_one_smul]
      rw [hu ωV'] at h1
      calc (u : CliffordAlgebra (f.restrict V')) * ωV'
          = ((u : CliffordAlgebra (f.restrict V')) * ωV' *
              (↑u⁻¹ : CliffordAlgebra (f.restrict V'))) *
              (u : CliffordAlgebra (f.restrict V')) := by
            rw [mul_assoc, Units.inv_mul, mul_one]
        _ = (-ωV') * (u : CliffordAlgebra (f.restrict V')) := by rw [h1]
        _ = -(ωV' * (u : CliffordAlgebra (f.restrict V'))) := neg_mul _ _
    have hu_odd : (u : CliffordAlgebra (f.restrict V')) ∈ evenOdd (f.restrict V') 1 :=
      mem_evenOdd_one_of_anticommute_volume hV'nd hn_even v hv_ortho hu_anti_ω
    let x : (CliffordAlgebra f)ˣ :=
      Units.map (subspaceMap f V').toMonoidHom (hωV'_unit.unit * u)
    rw [isInner_def]
    refine ⟨x, fun a ↦ ?_⟩
    suffices h : (equivOfIsometry φ).toAlgHom =
        { toRingHom :=
            { toFun := fun b ↦ (x : CliffordAlgebra f) * b * (↑x⁻¹ : CliffordAlgebra f)
              map_one' := by simp
              map_mul' := fun a b ↦ by
                simp only [mul_assoc]
                congr 2
                rw [← mul_assoc (↑x⁻¹ : CliffordAlgebra f), Units.inv_mul, one_mul]
              map_zero' := by simp
              map_add' := fun a b ↦ by simp only [mul_add, add_mul] }
          commutes' := fun r ↦ by
            dsimp only
            rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one,
              Units.mul_inv] } from
      AlgHom.congr_fun h a
    apply CliffordAlgebra.hom_ext
    ext w
    change (equivOfIsometry φ) (ι f w) =
      (x : CliffordAlgebra f) * ι f w * (↑x⁻¹ : CliffordAlgebra f)
    rw [equivOfIsometry_apply, map_apply_ι]
    let w₁ : V' := V'.projectionOnto V'Ortho hcompl w
    have hdecomp : w = (w₁ : V) + (w - (w₁ : V)) := by abel
    rw [hdecomp, map_add, map_add, map_add, mul_add, add_mul]
    congr 1
    · have hstep1 :
          (u : CliffordAlgebra (f.restrict V')) * ι (f.restrict V') w₁ *
            (↑u⁻¹ : CliffordAlgebra (f.restrict V')) =
          -(ι (f.restrict V') (φV' w₁)) := by
        have huw := hu (ι (f.restrict V') w₁)
        rw [equivOfIsometry_apply, map_apply_ι] at huw
        change ι (f.restrict V') (ψV' w₁) = _ at huw
        rw [negSelf_apply, map_neg] at huw
        exact huw.symm
      have hstep2 :
          ωV' * (-(ι (f.restrict V') (φV' w₁))) *
            (↑hωV'_unit.unit⁻¹ : CliffordAlgebra (f.restrict V')) =
          ι (f.restrict V') (φV' w₁) := by
        have hanti :=
          prod_map_ι_mul_eq_involute_mul hn_even v hv_ortho (ι (f.restrict V') (φV' w₁))
        rw [involute_ι] at hanti
        calc ωV' * (-(ι (f.restrict V') (φV' w₁))) *
                (↑hωV'_unit.unit⁻¹ : CliffordAlgebra (f.restrict V'))
            = (-(ωV' * ι (f.restrict V') (φV' w₁))) *
                (↑hωV'_unit.unit⁻¹ : CliffordAlgebra (f.restrict V')) := by rw [mul_neg]
          _ = (-((-ι (f.restrict V') (φV' w₁)) * ωV')) *
                (↑hωV'_unit.unit⁻¹ : CliffordAlgebra (f.restrict V')) := by rw [hanti]
          _ = (ι (f.restrict V') (φV' w₁) *
                (hωV'_unit.unit : CliffordAlgebra (f.restrict V'))) *
                (↑hωV'_unit.unit⁻¹ : CliffordAlgebra (f.restrict V')) := by
              simp only [neg_mul, neg_neg]
              rfl
          _ = ι (f.restrict V') (φV' w₁) := by rw [mul_assoc, Units.mul_inv, mul_one]
      have hconj_V' :
          ((hωV'_unit.unit * u : (CliffordAlgebra (f.restrict V'))ˣ) :
              CliffordAlgebra (f.restrict V')) *
            ι (f.restrict V') w₁ *
            (↑(hωV'_unit.unit * u)⁻¹ : CliffordAlgebra (f.restrict V')) =
          ι (f.restrict V') (φV' w₁) := by
        rw [Units.val_mul, mul_inv_rev, Units.val_mul]
        calc ((hωV'_unit.unit : CliffordAlgebra (f.restrict V')) *
                (u : CliffordAlgebra (f.restrict V'))) * ι (f.restrict V') w₁ *
                ((↑u⁻¹ : CliffordAlgebra (f.restrict V')) *
                  (↑hωV'_unit.unit⁻¹ : CliffordAlgebra (f.restrict V')))
            = (hωV'_unit.unit : CliffordAlgebra (f.restrict V')) *
                ((u : CliffordAlgebra (f.restrict V')) * ι (f.restrict V') w₁ *
                  (↑u⁻¹ : CliffordAlgebra (f.restrict V'))) *
                (↑hωV'_unit.unit⁻¹ : CliffordAlgebra (f.restrict V')) := by simp only [mul_assoc]
          _ = ωV' * (-(ι (f.restrict V') (φV' w₁))) *
                (↑hωV'_unit.unit⁻¹ : CliffordAlgebra (f.restrict V')) := by
              rw [hstep1]
              rfl
          _ = ι (f.restrict V') (φV' w₁) := hstep2
      have hmap := congrArg (subspaceMap f V') hconj_V'
      rw [map_mul, map_mul, subspaceMap_ι] at hmap
      have hφw₁ : (φ.toIsometry (w₁ : V)) = (φV' w₁ : V) :=
        (coe_restrictInvariant_apply φ hV'inv w₁).symm
      rw [hφw₁, ← subspaceMap_ι f V' (φV' w₁)]
      simpa [x, Units.coe_map] using hmap.symm
    · have hw₂ : w - (w₁ : V) ∈ V'Ortho := by
        simpa [w₁, Submodule.coe_projectionOnto_apply] using Submodule.sub_projection_mem hcompl w
      have hφw₂ : φ.toIsometry (w - (w₁ : V)) = -(w - (w₁ : V)) := by
        have hmem := hperp_le hw₂
        rw [Module.End.mem_eigenspace_iff, neg_one_smul] at hmem
        exact hmem
      rw [hφw₂, map_neg]
      have hω_even : ωV' ∈ evenOdd (f.restrict V') 0 := by
        have hlen_v : Even ((List.ofFn v).length) := by simpa using hn_even
        exact prod_map_ι_mem_evenOdd_zero_of_even_length hlen_v
      have hxV'_odd : ((hωV'_unit.unit * u : (CliffordAlgebra (f.restrict V'))ˣ) :
          CliffordAlgebra (f.restrict V')) ∈ evenOdd (f.restrict V') 1 := by
        have hmul := evenOdd_mul_le (Q := f.restrict V') 0 1
          (Submodule.mul_mem_mul hω_even hu_odd)
        simpa using hmul
      have heq_ι : ι f (w - (w₁ : V)) =
          subspaceMap f V'Ortho (ι (f.restrict V'Ortho) ⟨_, hw₂⟩) :=
        (subspaceMap_ι f V'Ortho ⟨_, hw₂⟩).symm
      have hanti_x :
          ι f (w - (w₁ : V)) * (x : CliffordAlgebra f) =
            -((x : CliffordAlgebra f) * ι f (w - (w₁ : V))) := by
        rw [heq_ι]
        have hanti_raw := map_mul_map_eq_neg_of_isOrtho_of_mem_evenOdd_one
          (subspaceIsometry f V'Ortho) (subspaceIsometry f V')
          (fun a b ↦ by
            rw [subspaceIsometry_apply, subspaceIsometry_apply]
            exact (QuadraticMap.isOrtho_polarBilin.mp (a.2 (b : V) b.2)).symm)
          (ι (f.restrict V'Ortho) ⟨_, hw₂⟩)
          ((hωV'_unit.unit * u : (CliffordAlgebra (f.restrict V'))ˣ) :
            CliffordAlgebra (f.restrict V'))
          (ι_mem_evenOdd_one _ _) hxV'_odd
        rw [← subspaceMap_def, ← subspaceMap_def] at hanti_raw
        simpa [x, Units.coe_map] using hanti_raw
      calc -(ι f (w - (w₁ : V)))
          = -(ι f (w - (w₁ : V)) * ((x : CliffordAlgebra f) * (↑x⁻¹ : CliffordAlgebra f))) := by
            rw [Units.mul_inv, mul_one]
        _ = -((ι f (w - (w₁ : V)) * (x : CliffordAlgebra f)) * (↑x⁻¹ : CliffordAlgebra f)) := by
            rw [mul_assoc]
        _ = -((-((x : CliffordAlgebra f) * ι f (w - (w₁ : V)))) *
              (↑x⁻¹ : CliffordAlgebra f)) := by
            rw [hanti_x]
        _ = (x : CliffordAlgebra f) * ι f (w - (w₁ : V)) * (↑x⁻¹ : CliffordAlgebra f) := by
            rw [neg_mul, neg_neg]

/-- **Criterion for a Bogolyubov automorphism to be inner** (Arskyi–Bezushchak,
`arXiv:2602.03993`, Theorem 1).

Let `F` be a field of characteristic different from `2`, let `V` be an infinite-dimensional
vector space over `F` equipped with a nondegenerate quadratic form `f`, and let `φ` be an
orthogonal linear transformation (`f.IsometryEquiv f`). Then the Bogolyubov automorphism
`equivOfIsometry φ` of `CliffordAlgebra f` is inner if and only if either:
1. `φ` is finitary and either `φ = QuadraticMap.IsometryEquiv.refl f` or
   `det(φ|_{V / V(1)}) = 1`; or
2. `-φ` is finitary, `φ ≠ -Id`, `k = dim_F(V / V(-1)) ≥ 1`, and
   `(-1)^k * det(φ|_{V / V(-1)}) = -1`. -/
theorem bogolyubov_isInner_iff {F V : Type*} [Field F] [NeZero (2 : F)]
    [AddCommGroup V] [Module F V] (hinf : ¬ Module.Finite F V)
    {f : QuadraticForm F V} (hf : f.Nondegenerate) (φ : f.IsometryEquiv f) :
    IsInner (equivOfIsometry φ) ↔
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
              φ.toLinearMap (eigenspace_invariant φ.toLinearMap (-1))) = -1) :=
  ⟨bogolyubov_isInner_mp hinf hf φ, bogolyubov_isInner_mpr hinf hf φ⟩

/-- Specialization of `bogolyubov_isInner_iff` to an algebraically closed field `F` of
characteristic different from `2`, matching Theorem `\label{Th_1}` of `V3__1_.tex` verbatim
(preserving `[IsAlgClosed F]` for exact statement correspondence although the proof does not
require algebraic closure). -/
@[nolint unusedArguments]
theorem bogolyubov_isInner_iff_of_isAlgClosed {F V : Type*} [Field F] [IsAlgClosed F]
    [NeZero (2 : F)] [AddCommGroup V] [Module F V] (hinf : ¬ Module.Finite F V)
    {f : QuadraticForm F V} (hf : f.Nondegenerate) (φ : f.IsometryEquiv f) :
    IsInner (equivOfIsometry φ) ↔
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
              φ.toLinearMap (eigenspace_invariant φ.toLinearMap (-1))) = -1) :=
  bogolyubov_isInner_iff hinf hf φ

end MainTheorem

end Papers.arxiv_2602_03993
