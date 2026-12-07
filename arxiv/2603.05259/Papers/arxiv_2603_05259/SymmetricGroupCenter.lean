/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Garreth Kemp, Sanjaye Ramgoolam,
   "Gauge-string duality, monomial bases and graph determinants", arXiv:2603.05259 (v2),
   https://arxiv.org/abs/2603.05259v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.SymmetricGroup.Immanant
public import PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Papers.arxiv_2603_05259.DegeneracyGraph
public import Papers.arxiv_2603_05259.DeterminantAndMainTheorem

import PaperLib.RepresentationTheory.Symmetric.GelfandTsetlin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.RepresentationTheory.Symmetric.Specht.AbsoluteIrreducibility
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength
import TauCeti.RepresentationTheory.Symmetric.Specht.MurnaghanNakayama
import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality

/-!
# Centres of Symmetric Group Algebras: General Framework and `S_5`

Formalization of Section 8.1 (general `Z(ℚ[S_n])` framework and Section 8.1.1, `n = 5`) of
Garreth Kemp and Sanjaye Ramgoolam, *Gauge-string duality, monomial bases and graph determinants*
(`arXiv:2603.05259v2`), working directly in `MonoidAlgebra ℚ (Equiv.Perm (Fin n))` and
`Subalgebra.center ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin n)))`. Section 8.1.2 (`n = 10`) is
formalized in `Papers.arxiv_2603_05259.SymmetricGroupCenterS10`.

## Main declarations & source correspondence (`PaperV6.tex`, `arXiv:2603.05259v2`)

* Section 8.1 (lines 1119--1130): `spechtCentralIdempotent_complete`,
  `spechtCentralIdempotent_center_complete`, `normalizedSpechtChar`,
  `asAlgebraHom_center_spechtModule`, `center_mul_spechtCentralIdempotent`,
  `eq_sum_smul_spechtCentralIdempotent`, `spechtCentralIdempotent_center_basis`,
  `transpositionSum_mem_center`, `transpositionSum_mul_spechtCentralIdempotent`.
* Universal quadratic identity (Section 8.1): `threeCycleSum`, `twoTwoCycleSum`,
  `transpositionSum_sq` (`T_2^2 = C(n, 2) + 3 T_3 + 2 C_{(2,2)}`),
  `asAlgebraHom_threeCycleSum_spechtModule`, `threeCycleSum_mul_spechtCentralIdempotent`,
  `twoTwoCycleSum_mul_spechtCentralIdempotent`.
* Section 8.1.1 (lines 1132--1192, `n = 5`): `s5Part`, `s5Graph`, `s5Graph_monomialExponents`,
  `s5MonomialEquiv`, `s5Matrix`, `s5Matrix_eq_changeOfBasisMatrix`, `isUnit_det_s5Matrix`,
  `s5MatrixInv`, `s5Matrix_mul_inv`, `s5MatrixInv_mul`, `s5CenterMonomialBasis`,
  `s5CenterMonomialBasis_apply`, `s5CenterMonomialBasis_val`,
  `s5_transpositionSum_pow_eq_sum_proj`, `s5_spechtCentralIdempotent_eq_sum_pow`,
  `s5FiveCycleSum`, `s5FiveCycleSum_eq_poly`, `s5FiveCycleSum_mul_spechtCentralIdempotent`,
  `s5_fiveCycle_printed_triv_counterexample`, `s5_fiveCycle_printed_311_counterexample`.

## Formalization Notes

* Section 8.1.1 (`PaperV6.tex`, lines 1189--1190, `arXiv:2603.05259v2`): the right-hand sides of
  `C_5 P_{(5)} = 24 P_{(4,1)}` and `C_5 P_{(3,1,1)} = 4 P_{(4,1)}` carry `P_{(4,1)}` instead of
  `P_{(5)}` and `P_{(3,1,1)}`; `s5_fiveCycle_printed_triv_counterexample` and
  `s5_fiveCycle_printed_311_counterexample` disprove both printed equations in `ℚ[S_5]`, while
  `s5FiveCycleSum_mul_spechtCentralIdempotent` establishes all seven repaired eigenvalue equations.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2603_05259

/-! ### Section 8.1: General `Z(ℚ[S_n])` Eigenvalue and Basis Framework -/

section CenterFramework

/-- Over any characteristic-zero field `K`, the rational central Specht idempotents
`TauCeti.spechtCentralIdempotent K` form a complete orthogonal idempotent family in `K[S_n]`. -/
theorem spechtCentralIdempotent_complete (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    CompleteOrthogonalIdempotents (TauCeti.spechtCentralIdempotent K (n := n)) where
  idem μ := by
    change TauCeti.spechtCentralIdempotent K μ * TauCeti.spechtCentralIdempotent K μ = _
    rw [TauCeti.spechtCentralIdempotent_mul_spechtCentralIdempotent, ite_eq_left rfl]
  ortho μ ν h := by
    dsimp only
    rw [TauCeti.spechtCentralIdempotent_mul_spechtCentralIdempotent, ite_eq_right h]
  complete := TauCeti.sum_spechtCentralIdempotent K n

/-- The normalized Specht character `χ̂_μ(z) = tr_{S^μ}(ρ(z)) / dim(S^μ)` of an element
`z ∈ ℚ[S_n]` at a partition `μ ⊢ n`. -/
noncomputable def normalizedSpechtChar {n : ℕ}
    (z : MonoidAlgebra ℚ (Equiv.Perm (Fin n))) (μ : n.Partition) : ℚ :=
  LinearMap.trace ℚ (TauCeti.spechtModule (R := ℚ) μ)
      (Representation.asAlgebraHom (TauCeti.spechtModule (R := ℚ) μ).ρ z) /
    (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ) : ℚ)

/-- Every central element `z ∈ Z(ℚ[S_n])` acts on the Specht module `S^μ` by scalar
multiplication by `normalizedSpechtChar z μ`. -/
theorem asAlgebraHom_center_spechtModule {n : ℕ}
    {z : MonoidAlgebra ℚ (Equiv.Perm (Fin n))}
    (hz : z ∈ Subalgebra.center ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin n))))
    (μ : n.Partition) :
    Representation.asAlgebraHom (TauCeti.spechtModule (R := ℚ) μ).ρ z =
      normalizedSpechtChar z μ • LinearMap.id := by
  let ρ : Representation ℚ (Equiv.Perm (Fin n)) (TauCeti.spechtModule (R := ℚ) μ) :=
    (TauCeti.spechtModule (R := ℚ) μ).ρ
  let f : Representation.IntertwiningMap ρ ρ :=
    { toLinearMap := ρ.asAlgebraHom z
      isIntertwining' g := by
        have h := congrArg ρ.asAlgebraHom
          (Subalgebra.mem_center_iff.mp hz (MonoidAlgebra.single g (1 : ℚ))).symm
        simpa only [map_mul, Module.End.mul_eq_comp, Representation.asAlgebraHom_single_one]
          using h }
  obtain ⟨α, hα⟩ := (TauCeti.algebraMap_intertwiningMap_spechtModule_bijective μ).surjective f
  have hT : ρ.asAlgebraHom z = α • LinearMap.id := LinearMap.ext fun v ↦ by
    have hv : α • v = ρ.asAlgebraHom z v := DFunLike.congr_fun hα v
    simpa only [LinearMap.smul_apply, LinearMap.id_apply] using hv.symm
  have htr : LinearMap.trace ℚ (TauCeti.spechtModule (R := ℚ) μ) (ρ.asAlgebraHom z) =
      α * (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ) : ℚ) := by
    rw [hT, map_smul, LinearMap.trace_id, smul_eq_mul]
  rw [normalizedSpechtChar, htr, mul_div_cancel_right₀ α
    (Nat.cast_ne_zero.mpr (TauCeti.finrank_spechtModule_pos μ).ne')]; exact hT

private lemma mul_spechtCentralIdempotent_of_asAlgebraHom_eq_smul {n : ℕ}
    {z : MonoidAlgebra ℚ (Equiv.Perm (Fin n))} {μ : n.Partition} {α : ℚ}
    (hact : Representation.asAlgebraHom (TauCeti.spechtModule (R := ℚ) μ).ρ z =
      α • LinearMap.id) :
    z * TauCeti.spechtCentralIdempotent ℚ μ = α • TauCeti.spechtCentralIdempotent ℚ μ := by
  let V := TauCeti.spechtModule (R := ℚ) μ
  let ρ : Representation ℚ (Equiv.Perm (Fin n)) V := V.ρ
  have hz_sum : z = ∑ g : Equiv.Perm (Fin n), z.coeff g • MonoidAlgebra.single g 1 := by
    classical ext σ; simp [MonoidAlgebra.coeff_sum]
  rw [TauCeti.spechtCentralIdempotent_def ℚ μ, Algebra.algebraMap_self, RingHom.id_apply,
    mul_smul_comm, smul_comm α]; congr 1
  have hinner (g : Equiv.Perm (Fin n)) :
      (z.coeff g • MonoidAlgebra.single g (1 : ℚ)) *
        (∑ h : Equiv.Perm (Fin n), (TauCeti.spechtChar μ h : ℚ) • MonoidAlgebra.single h 1) =
      ∑ τ : Equiv.Perm (Fin n),
        (z.coeff g * LinearMap.trace ℚ V (ρ g ∘ₗ ρ τ⁻¹)) • MonoidAlgebra.single τ 1 := by
    rw [Finset.mul_sum]
    refine (Equiv.sum_comp (Equiv.mulLeft g⁻¹) _).symm.trans (Finset.sum_congr rfl fun τ _ ↦ ?_)
    change (z.coeff g • MonoidAlgebra.single g (1 : ℚ)) *
      ((TauCeti.spechtChar μ (g⁻¹ * τ) : ℚ) • MonoidAlgebra.single (g⁻¹ * τ) 1) = _
    rw [smul_mul_assoc, mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul,
      mul_inv_cancel_left, smul_smul]; congr 1
    have hinv : TauCeti.spechtChar μ (g⁻¹ * τ) = TauCeti.spechtChar μ (g * τ⁻¹) := by
      rw [← TauCeti.spechtChar_inv, mul_inv_rev, inv_inv]
      simpa [mul_assoc] using (TauCeti.spechtChar_conj μ (τ⁻¹ * g) τ).symm
    rw [hinv, TauCeti.spechtChar_cast, ← Module.End.mul_eq_comp, ← map_mul]; rfl
  have hlin (τ : Equiv.Perm (Fin n)) :
      ∑ g : Equiv.Perm (Fin n), z.coeff g * LinearMap.trace ℚ V (ρ g ∘ₗ ρ τ⁻¹) =
        α * (TauCeti.spechtChar μ τ : ℚ) := by
    have hsum : ∑ g : Equiv.Perm (Fin n), z.coeff g * LinearMap.trace ℚ V (ρ g ∘ₗ ρ τ⁻¹) =
        LinearMap.trace ℚ V (ρ.asAlgebraHom z ∘ₗ ρ τ⁻¹) := by
      rw [Representation.asAlgebraHom_eq_sum, ← Module.End.mul_eq_comp, Finset.sum_mul, map_sum]
      exact Finset.sum_congr rfl fun g _ ↦ by
        rw [smul_mul_assoc, Module.End.mul_eq_comp, map_smul, smul_eq_mul]
    rw [hsum, show ρ.asAlgebraHom z = α • LinearMap.id from hact, LinearMap.smul_comp,
      LinearMap.id_comp, map_smul, smul_eq_mul, ← TauCeti.spechtChar_inv μ τ,
      TauCeti.spechtChar_cast]; rfl
  conv_lhs => rw [hz_sum]
  rw [Finset.sum_mul]; simp_rw [hinner]; rw [Finset.sum_comm, Finset.smul_sum]
  exact Finset.sum_congr rfl fun τ _ ↦ by rw [← Finset.sum_smul, hlin τ, ← smul_smul]

/-- Eigenvalue equation in `ℚ[S_n]` (Section 8.1, line 1180): for any central element
`z ∈ Z(ℚ[S_n])` and partition `μ ⊢ n`, `z * z_μ = χ̂_μ(z) • z_μ`. -/
theorem center_mul_spechtCentralIdempotent {n : ℕ}
    {z : MonoidAlgebra ℚ (Equiv.Perm (Fin n))}
    (hz : z ∈ Subalgebra.center ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin n)))) (μ : n.Partition) :
    z * TauCeti.spechtCentralIdempotent ℚ μ =
      normalizedSpechtChar z μ • TauCeti.spechtCentralIdempotent ℚ μ :=
  mul_spechtCentralIdempotent_of_asAlgebraHom_eq_smul (asAlgebraHom_center_spechtModule hz μ)

/-- Spectral expansion in `ℚ[S_n]`: any element `z` acting on every `z_μ` with eigenvalue `c μ`
equals `∑ μ, c μ • z_μ`. -/
theorem eq_sum_smul_spechtCentralIdempotent {n : ℕ}
    (z : MonoidAlgebra ℚ (Equiv.Perm (Fin n))) (c : n.Partition → ℚ)
    (h : ∀ μ : n.Partition, z * TauCeti.spechtCentralIdempotent ℚ μ =
      c μ • TauCeti.spechtCentralIdempotent ℚ μ) :
    z = ∑ μ : n.Partition, c μ • TauCeti.spechtCentralIdempotent ℚ μ := by
  rw [← mul_one z, ← TauCeti.sum_spechtCentralIdempotent ℚ n, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ h μ

/-- Powers of an element acting by scalar multiplication on an eigenvector `p`. -/
theorem pow_mul_eigenvector {A : Type*} [Ring A] [Algebra ℚ A] {u p : A} {c : ℚ}
    (hu : u * p = c • p) (k : ℕ) : u ^ k * p = c ^ k • p := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, ih, mul_smul_comm, hu, smul_smul, pow_succ', mul_comm c]

/-- The rational central Specht idempotents form a `ℚ`-basis of the centre `Z(ℚ[S_n])`. -/
noncomputable def spechtCentralIdempotent_center_basis (n : ℕ) :
    Module.Basis n.Partition ℚ (Subalgebra.center ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin n)))) :=
  let v : n.Partition → Subalgebra.center ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin n))) :=
    fun μ ↦ ⟨TauCeti.spechtCentralIdempotent ℚ μ, TauCeti.spechtCentralIdempotent_mem_center ℚ μ⟩
  Module.Basis.mk (v := v)
    (Fintype.linearIndependent_iff.mpr fun c hc ν ↦ by
      have h0 : TauCeti.spechtCentralIdempotent ℚ ν *
          (∑ μ : n.Partition, c μ • TauCeti.spechtCentralIdempotent ℚ μ) = 0 := by
        simpa [v] using congrArg
          (fun x : Subalgebra.center ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin n))) ↦
            TauCeti.spechtCentralIdempotent ℚ ν * x.1) hc
      rw [(spechtCentralIdempotent_complete ℚ n).sum_smul_mul] at h0
      exact (smul_eq_zero.mp h0).resolve_right (TauCeti.spechtCentralIdempotent_ne_zero ℚ ν))
    (fun ⟨z, hz⟩ _ ↦ by
      rw [show (⟨z, hz⟩ : Subalgebra.center ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin n)))) =
          ∑ μ : n.Partition, normalizedSpechtChar z μ • v μ from Subtype.ext <| by
        simpa [v] using eq_sum_smul_spechtCentralIdempotent z (normalizedSpechtChar z)
          (center_mul_spechtCentralIdempotent hz)]
      exact Submodule.sum_mem _ fun μ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, rfl⟩))

/-- The `μ`-th basis vector of `spechtCentralIdempotent_center_basis n` has underlying element
`TauCeti.spechtCentralIdempotent ℚ μ`. -/
@[simp] theorem spechtCentralIdempotent_center_basis_apply (n : ℕ) (μ : n.Partition) :
    (spechtCentralIdempotent_center_basis n μ : MonoidAlgebra ℚ (Equiv.Perm (Fin n))) =
      TauCeti.spechtCentralIdempotent ℚ μ := by simp [spechtCentralIdempotent_center_basis]

/-- The central Specht idempotents form a complete orthogonal idempotent family inside the
commutative centre `Z(ℚ[S_n])`. -/
theorem spechtCentralIdempotent_center_complete (n : ℕ) :
    CompleteOrthogonalIdempotents (spechtCentralIdempotent_center_basis n) where
  idem μ := Subtype.ext <| by
    rw [Subalgebra.coe_mul, spechtCentralIdempotent_center_basis_apply]
    exact ((spechtCentralIdempotent_complete ℚ n).idem μ).eq
  ortho μ ν h := Subtype.ext <| by
    rw [Subalgebra.coe_mul, spechtCentralIdempotent_center_basis_apply,
      spechtCentralIdempotent_center_basis_apply, ZeroMemClass.coe_zero]
    exact (spechtCentralIdempotent_complete ℚ n).ortho h
  complete := Subtype.ext <| by
    simp [TauCeti.sum_spechtCentralIdempotent]

/-- Reindexing a `CompleteOrthogonalIdempotents` family along a finite-type equivalence. -/
theorem completeOrthogonalIdempotents_reindex {A ι κ : Type*} [Semiring A] [Fintype ι] [Fintype κ]
    {P : ι → A} (hP : CompleteOrthogonalIdempotents P) (e : κ ≃ ι) :
    CompleteOrthogonalIdempotents (fun k ↦ P (e k)) where
  idem k := hP.idem (e k)
  ortho _ _ h := hP.ortho fun he ↦ h (e.injective he)
  complete := (Equiv.sum_comp e P).trans hP.complete

/-- Eigenvalue equation for the transposition class sum `T_2` acting on central Specht idempotents:
`T_2 * z_μ = c(μ) • z_μ`. -/
theorem transpositionSum_mul_spechtCentralIdempotent (n : ℕ) (μ : n.Partition) :
    Equiv.Perm.transpositionSum ℚ n * TauCeti.spechtCentralIdempotent ℚ μ =
      ((YoungDiagram.ofPartition μ).contentSum : ℚ) • TauCeti.spechtCentralIdempotent ℚ μ :=
  mul_spechtCentralIdempotent_of_asAlgebraHom_eq_smul
    (TauCeti.asAlgebraHom_transpositionSum_spechtModule μ)

end CenterFramework

/-! ### General Cycle-Type Class Sums `T_3` and `C_{(2,2)}` in `ℚ[S_n]` -/

section CycleTypeClassSums

/-- The conjugacy-class sum `C_t = ∑_{σ.cycleType = t} σ` in `R[S_n]`. -/
noncomputable def cycleTypeSum (R : Type*) [Semiring R] (n : ℕ) (t : Multiset ℕ) :
    MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.cycleType = t),
    MonoidAlgebra.single σ 1

/-- Every conjugacy-class sum `cycleTypeSum R n t` lies in the centre `Z(R[S_n])`. -/
theorem cycleTypeSum_mem_center (R : Type*) [CommSemiring R] (n : ℕ) (t : Multiset ℕ) :
    cycleTypeSum R n t ∈ Subalgebra.center R (MonoidAlgebra R (Equiv.Perm (Fin n))) := by
  rw [Subalgebra.mem_center_iff]; intro a
  induction a using MonoidAlgebra.induction_on with
  | of τ =>
    simp only [MonoidAlgebra.of_apply, cycleTypeSum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_bij (fun σ _ ↦ τ * σ * τ⁻¹)
      (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Equiv.Perm.cycleType_conj (σ := σ) (τ := τ)).trans (Finset.mem_filter.mp hσ).2⟩)
      (fun _ _ _ _ h ↦ by simpa [mul_assoc] using congrArg (fun x ↦ τ⁻¹ * x * τ) h)
      (fun ρ hρ ↦ ⟨τ⁻¹ * ρ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [mul_assoc] using (Equiv.Perm.cycleType_conj (σ := ρ) (τ := τ⁻¹)).trans
          (Finset.mem_filter.mp hρ).2⟩, by group⟩)
      (fun _ _ ↦ by simp [MonoidAlgebra.single_mul_single, mul_assoc])
  | add _ _ ihx ihy => rw [add_mul, mul_add, ihx, ihy]
  | smul _ _ ih => rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ih]

/-- The 3-cycle class sum `T_3 = ∑_{σ.cycleType = {3}} σ` in `R[S_n]`. -/
noncomputable def threeCycleSum (R : Type*) [Semiring R] (n : ℕ) :
    MonoidAlgebra R (Equiv.Perm (Fin n)) := cycleTypeSum R n {3}

/-- The `(2, 2)`-cycle class sum `C_{(2,2)} = ∑_{σ.cycleType = {2, 2}} σ` in `R[S_n]`. -/
noncomputable def twoTwoCycleSum (R : Type*) [Semiring R] (n : ℕ) :
    MonoidAlgebra R (Equiv.Perm (Fin n)) := cycleTypeSum R n {2, 2}

/-- Over any commutative semiring `R`, `threeCycleSum R n` belongs to `Z(R[S_n])`. -/
theorem threeCycleSum_mem_center (R : Type*) [CommSemiring R] (n : ℕ) :
    threeCycleSum R n ∈ Subalgebra.center R (MonoidAlgebra R (Equiv.Perm (Fin n))) :=
  cycleTypeSum_mem_center R n {3}

/-- Over any commutative semiring `R`, `twoTwoCycleSum R n` belongs to `Z(R[S_n])`. -/
theorem twoTwoCycleSum_mem_center (R : Type*) [CommSemiring R] (n : ℕ) :
    twoTwoCycleSum R n ∈ Subalgebra.center R (MonoidAlgebra R (Equiv.Perm (Fin n))) :=
  cycleTypeSum_mem_center R n {2, 2}

private lemma cycleTypeSum_coeff (n : ℕ) (t : Multiset ℕ) (σ : Equiv.Perm (Fin n)) :
    (cycleTypeSum ℚ n t).coeff σ = if σ.cycleType = t then 1 else 0 := by
  classical
  rw [cycleTypeSum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp [MonoidAlgebra.coeff_single, Finsupp.single_apply, eq_comm]

private lemma swap_injOn_lt {n : ℕ} {a b c d : Fin n} (hab : a < b) (hcd : c < d)
    (h : Equiv.swap a b = Equiv.swap c d) : a = c ∧ b = d := by
  have hsupp : ({a, b} : Finset (Fin n)) = {c, d} := by
    rw [← Equiv.Perm.support_swap hab.ne, ← Equiv.Perm.support_swap hcd.ne, h]
  have ha : a ∈ ({c, d} : Finset (Fin n)) := hsupp ▸ by simp
  have hb : b ∈ ({c, d} : Finset (Fin n)) := hsupp ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb; constructor <;> omega

private lemma swap_pair_iff {n : ℕ} {τ : Equiv.Perm (Fin n)} :
    τ.cycleType = {2} ↔ ∃ a b : Fin n, a < b ∧ Equiv.swap a b = τ := by
  rw [← Equiv.Perm.isSwap_iff_cycleType]
  refine ⟨fun ⟨a, b, hab, h⟩ ↦ ?_, fun ⟨a, b, hab, h⟩ ↦ ⟨a, b, hab.ne, h.symm⟩⟩
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨a, b, hlt, h.symm⟩
  · exact ⟨b, a, hgt, (Equiv.swap_comm b a).trans h.symm⟩

private lemma card_swaps_support_subset {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦
      τ.cycleType = {2} ∧ τ.support ⊆ S).card = S.card.choose 2 := by
  classical
  rw [← Finset.card_product_filter_lt]
  refine (Finset.card_bij (fun p : Fin n × Fin n ↦ fun _ ↦ Equiv.swap p.1 p.2)
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, swap_pair_iff.mpr ⟨p.1, p.2, hp.2, rfl⟩, ?_⟩
      rw [Equiv.Perm.support_swap hp.2.ne]; intro x hx
      rcases by simpa using hx with rfl | rfl <;> tauto)
    (fun _ hp₁ _ hp₂ h ↦
      have ⟨ha, hb⟩ := swap_injOn_lt (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2 h
      Prod.ext ha hb)
    (fun τ hτ ↦ by
      rcases Finset.mem_filter.mp hτ with ⟨_, hct, hsub⟩
      rcases swap_pair_iff.mp hct with ⟨a, b, hlt, rfl⟩
      have hsub' := (Equiv.Perm.support_swap hlt.ne) ▸ hsub
      exact ⟨(a, b), by simp [hsub' (by simp : a ∈ {a, b}),
        hsub' (by simp : b ∈ {a, b}), hlt], rfl⟩)).symm

private lemma transpositionSum_eq_cycleTypeSum (n : ℕ) :
    Equiv.Perm.transpositionSum ℚ n = cycleTypeSum ℚ n {2} := by
  rw [Equiv.Perm.transpositionSum_def, cycleTypeSum]
  refine Finset.sum_bij (fun p _ ↦ Equiv.swap p.1 p.2)
    (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      swap_pair_iff.mpr ⟨p.1, p.2, Equiv.Perm.mem_transpositionPairs_iff.mp hp, rfl⟩⟩)
    (fun _ hp₁ _ hp₂ h ↦
      have ⟨ha, hb⟩ := swap_injOn_lt (Equiv.Perm.mem_transpositionPairs_iff.mp hp₁)
        (Equiv.Perm.mem_transpositionPairs_iff.mp hp₂) h
      Prod.ext ha hb)
    (fun τ hτ ↦ by
      rcases swap_pair_iff.mp (Finset.mem_filter.mp hτ).2 with ⟨a, b, hlt, rfl⟩
      exact ⟨(a, b), Equiv.Perm.mem_transpositionPairs_iff.mpr hlt, rfl⟩)
    (fun _ _ ↦ rfl)

/-- The transposition class sum `T_2` belongs to the centre `Z(ℚ[S_n])`. -/
theorem transpositionSum_mem_center (n : ℕ) :
    Equiv.Perm.transpositionSum ℚ n ∈
      Subalgebra.center ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin n))) :=
  transpositionSum_eq_cycleTypeSum n ▸ cycleTypeSum_mem_center ℚ n {2}

private lemma isThreeCycle_iff_cycleType_eq_three {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ.IsThreeCycle ↔ σ.cycleType = {3} :=
  ⟨Equiv.Perm.IsThreeCycle.cycleType, fun h ↦ by
    rw [← card_support_eq_three_iff, ← Equiv.Perm.sum_cycleType, h, Multiset.sum_singleton]⟩

private lemma swap_mul_swap_cases {n : ℕ} {τ₁ τ₂ : Equiv.Perm (Fin n)}
    (h₁ : τ₁.IsSwap) (h₂ : τ₂.IsSwap) :
    (τ₁ = τ₂ ∧ τ₁ * τ₂ = 1) ∨
      ((τ₁ * τ₂).IsThreeCycle ∧ τ₁.support ⊆ (τ₁ * τ₂).support) ∨
      (Equiv.Perm.Disjoint τ₁ τ₂ ∧ (τ₁ * τ₂).cycleType = {2, 2} ∧
        τ₁ ∈ (τ₁ * τ₂).cycleFactorsFinset) := by
  have h3case {a b d : Fin n} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
      (Equiv.swap a b * Equiv.swap a d).IsThreeCycle ∧
        (Equiv.swap a b).support ⊆ (Equiv.swap a b * Equiv.swap a d).support := by
    refine ⟨Equiv.Perm.isThreeCycle_swap_mul_swap_same hab had hbd, fun x hx ↦ ?_⟩
    rw [Equiv.Perm.support_swap hab] at hx
    rcases by simpa using hx with rfl | rfl
    · rw [Equiv.Perm.mem_support, Equiv.Perm.coe_mul, Function.comp_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]; exact had.symm
    · rw [Equiv.Perm.mem_support, Equiv.Perm.coe_mul, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hab.symm hbd, Equiv.swap_apply_right]; exact hab
  rcases h₁ with ⟨a, b, hab, rfl⟩; rcases h₂ with ⟨c, d, hcd, rfl⟩
  by_cases ha : a = c ∨ a = d <;> by_cases hb : b = c ∨ b = d
  · have heq : Equiv.swap a b = Equiv.swap c d := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact (hab rfl).elim | rfl | exact Equiv.swap_comm _ _
    exact Or.inl ⟨heq, by rw [heq, Equiv.swap_mul_self]⟩
  · right; left; push Not at hb
    rcases ha with rfl | rfl
    · exact h3case hab hcd hb.2
    · rw [Equiv.swap_comm c a]; exact h3case hab hcd.symm hb.1
  · right; left; push Not at ha; rw [Equiv.swap_comm a b]
    rcases hb with rfl | rfl
    · exact h3case hab.symm hcd ha.2
    · rw [Equiv.swap_comm c b]; exact h3case hab.symm hcd.symm ha.1
  · right; right; push Not at ha hb
    have hdisj : Equiv.Perm.Disjoint (Equiv.swap a b) (Equiv.swap c d) := by
      rw [Equiv.Perm.disjoint_iff_disjoint_support, Equiv.Perm.support_swap hab,
        Equiv.Perm.support_swap hcd, Finset.disjoint_left]
      intro x hx1 hx2; simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;> tauto
    have hct : (Equiv.swap a b * Equiv.swap c d).cycleType = {2, 2} := by
      rw [hdisj.cycleType_mul, Equiv.Perm.isSwap_iff_cycleType.mp ⟨a, b, hab, rfl⟩,
        Equiv.Perm.isSwap_iff_cycleType.mp ⟨c, d, hcd, rfl⟩]; rfl
    have hne : Equiv.swap a b ≠ Equiv.swap c d := fun heq ↦ ha.1 (by
      simpa [Equiv.swap_apply_of_ne_of_ne ha.1 ha.2, hab.symm] using
        congrArg (fun f : Equiv.Perm (Fin n) ↦ f a) heq)
    have hcf : (Equiv.swap a b * Equiv.swap c d).cycleFactorsFinset =
        {Equiv.swap a b, Equiv.swap c d} := by
      rw [Equiv.Perm.cycleFactorsFinset_eq_finset]
      refine ⟨fun f hf ↦ by rcases by simpa using hf with rfl | rfl <;>
          [exact Equiv.Perm.isCycle_swap hab; exact Equiv.Perm.isCycle_swap hcd],
        fun f hf g hg hfg ↦ by
          rcases by simpa using hf with rfl | rfl <;> rcases by simpa using hg with rfl | rfl <;>
            first | exact (hfg rfl).elim | exact hdisj | exact hdisj.symm,
        by rw [Finset.noncommProd_insert_of_notMem _ _ _ _ (by simp [hne]),
          Finset.noncommProd_singleton]; rfl⟩
    exact ⟨hdisj, hct, by rw [hcf]; simp⟩

private lemma swap_mul_isThreeCycle_isSwap {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ.IsThreeCycle) {u v : Fin n} (huv : u ≠ v)
    (hu : u ∈ σ.support) (hv : v ∈ σ.support) : (Equiv.swap u v * σ).IsSwap := by
  have h3 := hσ.support_eq_iff_mem_support.mpr hu
  have hv' : v ∈ ({u, σ u, σ (σ u)} : Finset (Fin n)) := h3 ▸ hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
  have hnodup := hσ.nodup_iff_mem_support.mpr hu
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hnodup
  have hσ3 : σ (σ (σ u)) = u := by
    simpa [pow_succ, pow_zero] using congrArg (fun f : Equiv.Perm (Fin n) ↦ f u)
      (by rw [← hσ.orderOf, pow_orderOf_eq_one] : σ ^ 3 = 1)
  rcases hv' with rfl | hvu | hvu2
  · exact (huv rfl).elim
  · refine ⟨σ u, σ (σ u), hnodup.2, Equiv.ext fun x ↦ ?_⟩
    rw [Equiv.Perm.coe_mul, Function.comp_apply, hvu]
    by_cases hx1 : x = u; · subst hx1; simp [Equiv.swap_apply_of_ne_of_ne hnodup.1.1 hnodup.1.2]
    by_cases hx2 : x = σ u
    · subst hx2; simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm hnodup.1.2) (Ne.symm hnodup.2)]
    by_cases hx3 : x = σ (σ u); · subst hx3; simp [hσ3]
    have hxσ : σ x = x := Equiv.Perm.notMem_support.mp (by rw [h3]; simp [hx1, hx2, hx3])
    rw [hxσ, Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hx2 hx3]
  · refine ⟨u, σ u, hnodup.1.1, Equiv.ext fun x ↦ ?_⟩
    rw [Equiv.Perm.coe_mul, Function.comp_apply, hvu2]
    by_cases hx1 : x = u
    · subst hx1; simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm hnodup.1.1) hnodup.2]
    by_cases hx2 : x = σ u; · subst hx2; simp
    by_cases hx3 : x = σ (σ u)
    · subst hx3; simp [hσ3, Equiv.swap_apply_of_ne_of_ne (Ne.symm hnodup.1.2) (Ne.symm hnodup.2)]
    have hxσ : σ x = x := Equiv.Perm.notMem_support.mp (by rw [h3]; simp [hx1, hx2, hx3])
    rw [hxσ, Equiv.swap_apply_of_ne_of_ne hx1 hx3, Equiv.swap_apply_of_ne_of_ne hx1 hx2]

/-- Universal quadratic identity in `ℚ[S_n]`:
`T_2^2 = C(n, 2) • 1 + 3 • T_3 + 2 • C_{(2,2)}`. -/
theorem transpositionSum_sq (n : ℕ) :
    (Equiv.Perm.transpositionSum ℚ n) ^ 2 =
      (n.choose 2 : ℚ) • 1 + (3 : ℚ) • threeCycleSum ℚ n + (2 : ℚ) • twoTwoCycleSum ℚ n := by
  classical
  ext σ
  rw [sq, transpositionSum_eq_cycleTypeSum, cycleTypeSum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul]
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hsq_of {τ : Equiv.Perm (Fin n)} (h : τ.cycleType = {2}) : τ * τ = 1 := by
    rcases Equiv.Perm.isSwap_iff_cycleType.mpr h with ⟨a, b, _, rfl⟩; exact Equiv.swap_mul_self a b
  have hlhs :
      (∑ τ₁ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦ τ.cycleType = {2}),
        (∑ τ₂ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦ τ.cycleType = {2}),
          MonoidAlgebra.single (τ₁ * τ₂) (1 : ℚ)).coeff σ) =
      ((Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦
        τ.cycleType = {2} ∧ (τ * σ).cycleType = {2})).card : ℚ) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
    by_cases h₁ : τ₁.cycleType = {2}
    · have heq_iff (τ₂ : Equiv.Perm (Fin n)) : τ₁ * τ₂ = σ ↔ τ₂ = τ₁ * σ :=
        ⟨fun e ↦ by rw [← e, ← mul_assoc, hsq_of h₁, one_mul],
         fun e ↦ by rw [e, ← mul_assoc, hsq_of h₁, one_mul]⟩
      rw [ite_eq_left h₁, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      simp [MonoidAlgebra.coeff_single, Finsupp.single_apply, heq_iff, h₁]
    · rw [ite_eq_right h₁, ite_eq_right (fun h ↦ h₁ h.1), Nat.cast_zero]
  rw [hlhs]
  simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, threeCycleSum, twoTwoCycleSum, cycleTypeSum_coeff,
    eq_comm (a := (1 : Equiv.Perm (Fin n)))]
  have hcases (τ : Equiv.Perm (Fin n)) (h₁ : τ.cycleType = {2})
      (h₂ : (τ * σ).cycleType = {2}) :
      σ = 1 ∨ (σ.cycleType = {3} ∧ τ.support ⊆ σ.support) ∨
        (σ.cycleType = {2, 2} ∧ τ ∈ σ.cycleFactorsFinset) := by
    have hprod : τ * (τ * σ) = σ := by rw [← mul_assoc, hsq_of h₁, one_mul]
    rcases swap_mul_swap_cases (Equiv.Perm.isSwap_iff_cycleType.mpr h₁)
      (Equiv.Perm.isSwap_iff_cycleType.mpr h₂) with ⟨_, h0⟩ | ⟨h3, hsub⟩ | ⟨_, h22, hmem⟩
    · exact Or.inl (hprod.symm.trans h0)
    · rw [hprod] at h3 hsub; exact Or.inr (Or.inl ⟨h3.cycleType, hsub⟩)
    · rw [hprod] at h22 hmem; exact Or.inr (Or.inr ⟨h22, hmem⟩)
  by_cases hσ1 : σ = 1
  · subst hσ1
    simp only [Equiv.Perm.cycleType_one, ite_true,
      ite_eq_right (by decide : (0 : Multiset ℕ) ≠ {3}),
      ite_eq_right (by decide : (0 : Multiset ℕ) ≠ {2, 2}), mul_one, mul_zero, add_zero]
    rw [show (Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦
          τ.cycleType = {2} ∧ τ.cycleType = {2}) =
        Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦
          τ.cycleType = {2} ∧ τ.support ⊆ Finset.univ by ext τ; simp,
      card_swaps_support_subset, Finset.card_univ, Fintype.card_fin]
  · by_cases hσ3 : σ.cycleType = {3}
    · have h22 : σ.cycleType ≠ {2, 2} := by rw [hσ3]; decide
      simp only [ite_eq_right hσ1, ite_eq_left hσ3, ite_eq_right h22, mul_zero, mul_one, zero_add,
        add_zero]
      have h3c := isThreeCycle_iff_cycleType_eq_three.mpr hσ3
      have hfilt : (Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦
          τ.cycleType = {2} ∧ (τ * σ).cycleType = {2}) =
          Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦
            τ.cycleType = {2} ∧ τ.support ⊆ σ.support := by
        ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun ⟨h₁, hsub⟩ ↦ ⟨h₁, ?_⟩⟩
        · rcases hcases τ h₁ h₂ with h0 | ⟨_, hsub⟩ | ⟨h22', _⟩ <;>
            first | exact (hσ1 h0).elim | exact ⟨h₁, hsub⟩ | exact (h22 h22').elim
        · rcases Equiv.Perm.isSwap_iff_cycleType.mpr h₁ with ⟨a, b, hab, rfl⟩
          exact Equiv.Perm.isSwap_iff_cycleType.mp (swap_mul_isThreeCycle_isSwap h3c hab
            (hsub (by rw [Equiv.Perm.support_swap hab]; simp))
            (hsub (by rw [Equiv.Perm.support_swap hab]; simp)))
      rw [hfilt, card_swaps_support_subset, h3c.card_support]; norm_num
    · by_cases hσ22 : σ.cycleType = {2, 2}
      · simp only [ite_eq_right hσ1, ite_eq_right hσ3, ite_eq_left hσ22, mul_zero, mul_one,
          zero_add]
        have hcf_card : σ.cycleFactorsFinset.card = 2 := by
          have := congrArg Multiset.card (Equiv.Perm.cycleType_def σ)
          rw [hσ22] at this; simpa using this.symm
        have hfilt : (Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦
            τ.cycleType = {2} ∧ (τ * σ).cycleType = {2}) = σ.cycleFactorsFinset := by
          ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun hτ ↦ ?_⟩
          · rcases hcases τ h₁ h₂ with h0 | ⟨h3', _⟩ | ⟨_, hmem⟩ <;>
              first | exact (hσ1 h0).elim | exact (hσ3 h3').elim | exact hmem
          · have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hτ).1
            have hle := Equiv.Perm.cycleType_le_of_mem_cycleFactorsFinset hτ
            rw [hcyc.cycleType, hσ22] at hle
            have hτ2 : τ.cycleType = {2} := by
              rw [hcyc.cycleType]
              simpa using Multiset.subset_of_le hle (Multiset.mem_singleton_self _)
            have hcomm : Commute τ σ := by
              rw [← Equiv.Perm.cycleFactorsFinset_noncommProd σ fun _ hf _ hg hne ↦
                (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ hf hg hne).commute]
              exact Finset.noncommProd_commute _ _ _ _ fun f hf ↦ by
                rcases eq_or_ne τ f with rfl | hne
                · exact Commute.refl _
                · exact (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ hτ hf hne).commute
            have hsub := Equiv.Perm.cycleType_mul_inv_mem_cycleFactorsFinset_eq_sub hτ
            have hτinv : τ⁻¹ = τ := by
              rcases Equiv.Perm.isSwap_iff_cycleType.mpr hτ2 with ⟨a, b, _, rfl⟩
              exact Equiv.swap_inv a b
            rw [hτinv, ← hcomm.eq, hσ22, hτ2] at hsub; exact ⟨hτ2, hsub.trans (by decide)⟩
        rw [hfilt, hcf_card]; norm_num
      · simp only [ite_eq_right hσ1, ite_eq_right hσ3, ite_eq_right hσ22, mul_zero, add_zero]
        rw [Finset.filter_eq_empty_iff.mpr fun τ _ ⟨h₁, h₂⟩ ↦ by
          rcases hcases τ h₁ h₂ with h0 | ⟨h3', _⟩ | ⟨h22', _⟩ <;>
            first | exact hσ1 h0 | exact hσ3 h3' | exact hσ22 h22',
          Finset.card_empty, Nat.cast_zero]

/-! #### Jucys–Murphy sum of squares and Specht eigenvalues of `T_3` and `C_{(2,2)}` -/

private lemma sum_fin_val (n : ℕ) : ∑ k : Fin n, k.val = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, ih, Nat.choose_succ_succ,
      Nat.choose_one_right, add_comm]

private lemma sum_jucysMurphy_sq (R : Type*) [CommSemiring R] (n : ℕ) :
    ∑ k : Fin n, (Equiv.Perm.jucysMurphy R k) ^ 2 =
      (n.choose 2 : R) • 1 + threeCycleSum R n := by
  classical
  let f : Fin n × Fin n × Fin n → Equiv.Perm (Fin n) := fun x ↦
    Equiv.swap x.2.1 x.1 * Equiv.swap x.2.2 x.1
  have hf_eval (k a b : Fin n) (ha : a < k) (hb : b < k) (hab : a ≠ b) :
      f (k, a, b) k = b ∧ f (k, a, b) b = a ∧ f (k, a, b) a = k ∧
      (f (k, a, b)).support = {k, a, b} := by
    have h1 : f (k, a, b) k = b := by simp [f, Equiv.swap_apply_of_ne_of_ne hab.symm hb.ne]
    have h2 : f (k, a, b) b = a := by simp [f]
    have h3 : f (k, a, b) a = k := by simp [f, Equiv.swap_apply_of_ne_of_ne hab ha.ne]
    refine ⟨h1, h2, h3, ?_⟩
    ext x; simp only [Equiv.Perm.mem_support, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · by_contra hnot; push Not at hnot
      exact hx (by simp [f, Equiv.swap_apply_of_ne_of_ne hnot.2.2 hnot.1,
        Equiv.swap_apply_of_ne_of_ne hnot.2.1 hnot.1])
    · rcases hx with rfl | rfl | rfl <;>
        [exact h1.symm ▸ hb.ne; exact h3.symm ▸ ha.ne'; exact h2.symm ▸ hab]
  have hsq (k : Fin n) : (Equiv.Perm.jucysMurphy R k) ^ 2 =
      (k.val : R) • 1 + ∑ a ∈ Finset.univ.filter (· < k),
        ∑ b ∈ (Finset.univ.filter (· < k)).erase a,
          MonoidAlgebra.single (f (k, a, b)) (1 : R) := by
    rw [sq, Equiv.Perm.jucysMurphy_def, Finset.sum_mul]
    have hstep (a : Fin n) (ha : a ∈ Finset.univ.filter (· < k)) :
        MonoidAlgebra.single (Equiv.swap a k) (1 : R) *
          (∑ b ∈ Finset.univ.filter (· < k), MonoidAlgebra.single (Equiv.swap b k) (1 : R)) =
        (1 : MonoidAlgebra R (Equiv.Perm (Fin n))) +
          ∑ b ∈ (Finset.univ.filter (· < k)).erase a,
            MonoidAlgebra.single (f (k, a, b)) (1 : R) := by
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ ha, MonoidAlgebra.single_mul_single, one_mul,
        Equiv.swap_mul_self, MonoidAlgebra.one_def]
      exact congrArg _ (Finset.sum_congr rfl fun b _ ↦ by simp [f, MonoidAlgebra.single_mul_single])
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_const,
      show (Finset.univ.filter (· < k)).card = k.val by
        rw [show Finset.univ.filter (· < k) = Finset.Iio k by ext i; simp, Fin.card_Iio],
      ← Nat.cast_smul_eq_nsmul R]
  simp_rw [hsq, Finset.sum_add_distrib, ← Finset.sum_smul, ← Nat.cast_sum, sum_fin_val]
  congr 1
  let triples := (Finset.univ : Finset (Fin n × Fin n × Fin n)).filter fun x ↦
    x.2.1 < x.1 ∧ x.2.2 < x.1 ∧ x.2.1 ≠ x.2.2
  have htrip :
      (∑ k : Fin n, ∑ a ∈ Finset.univ.filter (· < k),
        ∑ b ∈ (Finset.univ.filter (· < k)).erase a, MonoidAlgebra.single (f (k, a, b)) (1 : R)) =
      ∑ x ∈ triples, MonoidAlgebra.single (f x) (1 : R) := by
    rw [Finset.sum_filter]; simp_rw [Fintype.sum_prod_type, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a < k
    · rw [ite_eq_left ha, show (Finset.univ.filter (· < k)).erase a =
        Finset.univ.filter fun b ↦ a < k ∧ b < k ∧ a ≠ b by
          ext b; simp [Finset.mem_erase, ha, ne_comm, and_comm], Finset.sum_filter]
    · rw [ite_eq_right ha]; exact (Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ ha h.1).symm
  rw [htrip, threeCycleSum, cycleTypeSum]
  refine Finset.sum_bij (fun x _ ↦ f x)
    (fun x hx ↦ by
      rcases (Finset.mem_filter.mp hx).2 with ⟨ha, hb, hab⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change (Equiv.swap x.2.1 x.1 * Equiv.swap x.2.2 x.1).IsThreeCycle at *
      rw [Equiv.swap_comm x.2.1 x.1, Equiv.swap_comm x.2.2 x.1]
      exact (Equiv.Perm.isThreeCycle_swap_mul_swap_same ha.ne' hb.ne' hab).cycleType)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ by
      rcases (Finset.mem_filter.mp hx₁).2 with ⟨h1a, h1b, h1ab⟩
      rcases (Finset.mem_filter.mp hx₂).2 with ⟨h2a, h2b, h2ab⟩
      have he1 := hf_eval _ _ _ h1a h1b h1ab; have he2 := hf_eval _ _ _ h2a h2b h2ab
      have hsupp : ({x₁.1, x₁.2.1, x₁.2.2} : Finset (Fin n)) = {x₂.1, x₂.2.1, x₂.2.2} := by
        rw [← he1.2.2.2, ← he2.2.2.2, heq]
      have hle (u v a b : Fin n) (ha : a < v) (hb : b < v)
          (hm : u ∈ ({v, a, b} : Finset (Fin n))) : u ≤ v := by
        rcases by simpa using hm with rfl | rfl | rfl <;> [exact le_rfl; exact ha.le; exact hb.le]
      have hk : x₁.1 = x₂.1 := le_antisymm
        (hle _ _ _ _ h2a h2b (hsupp ▸ by simp)) (hle _ _ _ _ h1a h1b (hsupp.symm ▸ by simp))
      have hb : x₁.2.2 = x₂.2.2 := by rw [← he1.1, ← he2.1, heq, hk]
      exact Prod.ext hk (Prod.ext (by rw [← he1.2.1, ← he2.2.1, heq, hb]) hb))
    (fun σ hσ ↦ by
      have h3 := isThreeCycle_iff_cycleType_eq_three.mpr (Finset.mem_filter.mp hσ).2
      have hne : σ.support.Nonempty := Finset.card_pos.mp (by rw [h3.card_support]; omega)
      let k : Fin n := σ.support.max' hne
      have hk : k ∈ σ.support := Finset.max'_mem _ hne
      have hsupp := h3.support_eq_iff_mem_support.mpr hk
      have hnodup := h3.nodup_iff_mem_support.mpr hk
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true] at hnodup
      have hσ3 : σ (σ (σ k)) = k := by
        simpa [pow_succ, pow_zero] using congrArg (fun g : Equiv.Perm (Fin n) ↦ g k)
          (by rw [← h3.orderOf, pow_orderOf_eq_one] : σ ^ 3 = 1)
      have hbk : σ k < k :=
        lt_of_le_of_ne (Finset.le_max' _ _ (hsupp ▸ by simp)) (Ne.symm hnodup.1.1)
      have hak : σ (σ k) < k :=
        lt_of_le_of_ne (Finset.le_max' _ _ (hsupp ▸ by simp)) (Ne.symm hnodup.1.2)
      refine ⟨(k, σ (σ k), σ k), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hak, hbk, Ne.symm hnodup.2⟩, Equiv.ext fun x ↦ ?_⟩
      have hev := hf_eval k (σ (σ k)) (σ k) hak hbk (Ne.symm hnodup.2)
      by_cases hx1 : x = k; · subst hx1; exact hev.1
      by_cases hx2 : x = σ k; · subst hx2; exact hev.2.1
      by_cases hx3 : x = σ (σ k); · subst hx3; rw [hev.2.2.1, hσ3]
      rw [Equiv.Perm.notMem_support.mp (by rw [hev.2.2.2]; simp [hx1, hx2, hx3]),
        Equiv.Perm.notMem_support.mp (by rw [hsupp]; simp [hx1, hx2, hx3])])
    (fun _ _ ↦ rfl)

/-- On the rational Specht module `S^μ` (`μ ⊢ n`), the 3-cycle class sum `T_3 ∈ ℚ[S_n]` acts as
scalar multiplication by `∑_{(i,j) ∈ μ} (j - i)^2 - C(n, 2)`. -/
theorem asAlgebraHom_threeCycleSum_spechtModule {n : ℕ} (μ : n.Partition) :
    Representation.asAlgebraHom (TauCeti.spechtModule (R := ℚ) μ).ρ (threeCycleSum ℚ n) =
      (((∑ c ∈ (YoungDiagram.ofPartition μ).cells, (YoungDiagram.cellContent c) ^ 2) -
        (n.choose 2 : ℤ) : ℤ) : ℚ) • LinearMap.id := by
  let α : ℚ := normalizedSpechtChar (threeCycleSum ℚ n) μ
  have hα : Representation.asAlgebraHom (TauCeti.spechtModule (R := ℚ) μ).ρ (threeCycleSum ℚ n) =
      α • LinearMap.id := asAlgebraHom_center_spechtModule (threeCycleSum_mem_center ℚ n) μ
  suffices hval : (α : ℝ) =
      (((∑ c ∈ (YoungDiagram.ofPartition μ).cells, (YoungDiagram.cellContent c) ^ 2) -
        (n.choose 2 : ℤ) : ℤ) : ℝ) by
    rw [hα, show α = (((∑ c ∈ (YoungDiagram.ofPartition μ).cells,
      (YoungDiagram.cellContent c) ^ 2) - (n.choose 2 : ℤ) : ℤ) : ℚ) by exact_mod_cast hval]
  have hmap_base (x : MonoidAlgebra ℚ (Equiv.Perm (Fin n))) :
      (Representation.baseChange ℝ (TauCeti.spechtModule (R := ℚ) μ).ρ).asAlgebraHom
        (MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin n)) (Algebra.ofId ℚ ℝ) x) =
      (Representation.asAlgebraHom (TauCeti.spechtModule (R := ℚ) μ).ρ x).baseChange ℝ :=
    MonoidAlgebra.induction_linear x (by simp)
      (fun _ _ ha hb ↦ by rw [map_add, map_add, ha, hb, ← LinearMap.baseChange_add, ← map_add])
      (fun g r ↦ by
        rw [MonoidAlgebra.mapAlgHom_single, Representation.asAlgebraHom_single,
          Representation.asAlgebraHom_single, Representation.baseChange_apply,
          LinearMap.baseChange_smul, ← IsScalarTower.algebraMap_smul ℝ r]; rfl)
  have hmap3 : MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin n)) (Algebra.ofId ℚ ℝ) (threeCycleSum ℚ n) =
      threeCycleSum ℝ n := by
    rw [threeCycleSum, threeCycleSum, cycleTypeSum, cycleTypeSum, map_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [MonoidAlgebra.mapAlgHom_single]
  have hR : Representation.asAlgebraHom (TauCeti.spechtModuleℝ μ).ρ (threeCycleSum ℝ n) =
      (α : ℝ) • LinearMap.id := by
    suffices ∀ X : FDRep ℝ (Equiv.Perm (Fin n)),
        X = FDRep.of (Representation.baseChange ℝ (TauCeti.spechtModule (R := ℚ) μ).ρ) →
        Representation.asAlgebraHom X.ρ (threeCycleSum ℝ n) = (α : ℝ) • LinearMap.id from
      this (TauCeti.spechtModuleℝ μ) (TauCeti.spechtModuleℝ_def μ)
    rintro _ rfl
    change (Representation.baseChange ℝ (TauCeti.spechtModule (R := ℚ) μ).ρ).asAlgebraHom
      (threeCycleSum ℝ n) = (α : ℝ) • LinearMap.id
    rw [← hmap3, hmap_base, hα, LinearMap.baseChange_smul, LinearMap.baseChange_id,
      ← IsScalarTower.algebraMap_smul ℝ α LinearMap.id]; rfl
  obtain ⟨e⟩ := TauCeti.nonempty_equiv_spechtOrthogonalRep μ
  have he_alg (a : MonoidAlgebra ℝ (Equiv.Perm (Fin n))) (v) :
      e.toLinearEquiv ((TauCeti.spechtOrthogonalRep μ).asAlgebraHom a v) =
        Representation.asAlgebraHom (TauCeti.spechtModuleℝ μ).ρ a (e.toLinearEquiv v) :=
    MonoidAlgebra.induction_linear a (by simp) (fun _ _ ha hb ↦ by simp [map_add, ha, hb])
      (fun g r ↦ by
        rw [Representation.asAlgebraHom_single, Representation.asAlgebraHom_single,
          LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
        exact congrArg (r • ·) (LinearMap.congr_fun (e.isIntertwining' g) v))
  have horth : (TauCeti.spechtOrthogonalRep μ).asAlgebraHom (threeCycleSum ℝ n) =
      (α : ℝ) • LinearMap.id :=
    LinearMap.ext fun v ↦ e.toLinearEquiv.injective <| by simp [he_alg, hR]
  obtain ⟨T⟩ : Nonempty (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ)) :=
    Fintype.card_pos_iff.mp <| by
      rw [← TauCeti.standardCount_def, ← TauCeti.finrank_spechtModule]
      exact TauCeti.finrank_spechtModule_pos μ
  let v := EuclideanSpace.single T (1 : ℝ)
  have heq := congrArg (fun x ↦ ((TauCeti.spechtOrthogonalRep μ).asAlgebraHom x v) T)
    (sum_jucysMurphy_sq ℝ n)
  have hterm (k : Fin n) :
      (TauCeti.spechtOrthogonalRep μ).asAlgebraHom ((Equiv.Perm.jucysMurphy ℝ k) ^ 2) v =
        ((YoungDiagram.cellContent (T.toTableau.symm
          (Fin.cast (YoungDiagram.card_ofPartition μ).symm k)).1 : ℝ) ^ 2) • v := by
    rw [sq, map_mul, mul_apply_eq_comp,
      TauCeti.spechtOrthogonalRep_asAlgebraHom_jucysMurphy_single, map_smul,
      TauCeti.spechtOrthogonalRep_asAlgebraHom_jucysMurphy_single, smul_smul, sq]
  have hlhs : ((TauCeti.spechtOrthogonalRep μ).asAlgebraHom
      (∑ k : Fin n, (Equiv.Perm.jucysMurphy ℝ k) ^ 2) v) T =
      ∑ c ∈ (YoungDiagram.ofPartition μ).cells, ((YoungDiagram.cellContent c : ℝ) ^ 2) := by
    rw [map_sum, LinearMap.sum_apply]; simp_rw [hterm, ← Finset.sum_smul]
    change (∑ k : Fin n, ((YoungDiagram.cellContent
      (T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition μ).symm k)).1 : ℝ) ^ 2)) *
      (EuclideanSpace.single T (1 : ℝ) T) = _
    rw [PiLp.single_apply, ite_eq_left rfl, mul_one]
    let eT : Fin n ≃ ↥(YoungDiagram.ofPartition μ).cells :=
      (finCongr (YoungDiagram.card_ofPartition μ).symm).trans T.toTableau.symm
    simpa [eT] using (Equiv.sum_comp eT (fun c : ↥(YoungDiagram.ofPartition μ).cells ↦
      (YoungDiagram.cellContent c.1 : ℝ) ^ 2)).trans (Finset.sum_attach
        (YoungDiagram.ofPartition μ).cells (fun c ↦ (YoungDiagram.cellContent c : ℝ) ^ 2))
  have hrhs : ((TauCeti.spechtOrthogonalRep μ).asAlgebraHom
      ((n.choose 2 : ℝ) • 1 + threeCycleSum ℝ n) v) T = (n.choose 2 : ℝ) + (α : ℝ) := by
    rw [map_add, map_smul, map_one, horth]; simp [v]
  rw [hlhs, hrhs] at heq; push_cast; linarith

/-- Eigenvalue equation for the 3-cycle class sum `T_3` acting on central Specht idempotents in
`ℚ[S_n]`: `T_3 * z_μ = (∑_{(i,j) ∈ μ} (j - i)^2 - C(n, 2)) • z_μ`. -/
theorem threeCycleSum_mul_spechtCentralIdempotent (n : ℕ) (μ : n.Partition) :
    threeCycleSum ℚ n * TauCeti.spechtCentralIdempotent ℚ μ =
      (((∑ c ∈ (YoungDiagram.ofPartition μ).cells, (YoungDiagram.cellContent c) ^ 2) -
        (n.choose 2 : ℤ) : ℤ) : ℚ) • TauCeti.spechtCentralIdempotent ℚ μ :=
  mul_spechtCentralIdempotent_of_asAlgebraHom_eq_smul (asAlgebraHom_threeCycleSum_spechtModule μ)

/-- Eigenvalue equation for the `(2, 2)`-cycle class sum `C_{(2,2)}` acting on central Specht
idempotents in `ℚ[S_n]`, deduced from `transpositionSum_sq`. -/
theorem twoTwoCycleSum_mul_spechtCentralIdempotent (n : ℕ) (μ : n.Partition) :
    twoTwoCycleSum ℚ n * TauCeti.spechtCentralIdempotent ℚ μ =
      ((((YoungDiagram.ofPartition μ).contentSum : ℚ) ^ 2 - (n.choose 2 : ℚ) -
        3 * (((∑ c ∈ (YoungDiagram.ofPartition μ).cells, (YoungDiagram.cellContent c) ^ 2) -
          (n.choose 2 : ℤ) : ℤ) : ℚ)) / 2) • TauCeti.spechtCentralIdempotent ℚ μ := by
  have hsq := congrArg (· * TauCeti.spechtCentralIdempotent ℚ μ) (transpositionSum_sq n)
  have hlhs : (Equiv.Perm.transpositionSum ℚ n) ^ 2 * TauCeti.spechtCentralIdempotent ℚ μ =
      (((YoungDiagram.ofPartition μ).contentSum : ℚ) ^ 2) • TauCeti.spechtCentralIdempotent ℚ μ :=
    pow_mul_eigenvector (transpositionSum_mul_spechtCentralIdempotent n μ) 2
  rw [hlhs, add_mul, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, smul_mul_assoc,
    threeCycleSum_mul_spechtCentralIdempotent, smul_smul, add_assoc] at hsq
  have h2 : (2 : ℚ) • (twoTwoCycleSum ℚ n * TauCeti.spechtCentralIdempotent ℚ μ) =
      (((YoungDiagram.ofPartition μ).contentSum : ℚ) ^ 2 - (n.choose 2 : ℚ) -
        3 * (((∑ c ∈ (YoungDiagram.ofPartition μ).cells, (YoungDiagram.cellContent c) ^ 2) -
          (n.choose 2 : ℤ) : ℤ) : ℚ)) • TauCeti.spechtCentralIdempotent ℚ μ := by
    rw [sub_smul, sub_smul]; exact eq_sub_of_add_eq' (eq_sub_of_add_eq' hsq.symm)
  simpa [smul_smul, div_eq_inv_mul] using congrArg ((2 : ℚ)⁻¹ • ·) h2

end CycleTypeClassSums

/-! ### Computable Partition-List and Young-Diagram Evaluation Helpers -/

section PartitionListHelpers

/-- Computable enumeration of decreasing positive integer lists of bounded length summing to `n`
with parts at most `m`. -/
def decPartitions : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | _ + 1, 0, _ => [[]]
  | _ + 1, _ + 1, 0 => []
  | k + 1, n + 1, m + 1 =>
      (if m + 1 ≤ n + 1 then (decPartitions k (n - m) (m + 1)).map ((m + 1) :: ·) else []) ++
        decPartitions k (n + 1) m

private lemma mem_decPartitions : ∀ k n m (l : List ℕ), n + m < k →
    (∀ a ∈ l, 0 < a) → l.sum = n → l.Pairwise (· ≥ ·) → (∀ a ∈ l, a ≤ m) →
    l ∈ decPartitions k n m
  | 0, _, _, _, hk, _, _, _, _ => by omega
  | _ + 1, 0, _, [], _, _, _, _, _ => by simp [decPartitions]
  | _ + 1, 0, _, a :: _, _, hpos, hsum, _, _ => by have := hpos a (by simp); simp at hsum; omega
  | _ + 1, _ + 1, 0, [], _, _, hsum, _, _ => by simp at hsum
  | _ + 1, _ + 1, 0, a :: _, _, hpos, _, _, hle => by
      have := hpos a (by simp); have := hle a (by simp); omega
  | k + 1, n + 1, m + 1, [], _, _, hsum, _, _ => by simp at hsum
  | k + 1, n + 1, m + 1, a :: rest, hk, hpos, hsum, hsort, hle => by
      have ha_pos := hpos a (by simp); have ha_le := hle a (by simp)
      simp only [List.sum_cons] at hsum; simp only [decPartitions, List.mem_append]
      by_cases ham : a = m + 1
      · left; subst ham; rw [ite_eq_left (by omega), List.mem_map]
        exact ⟨rest, mem_decPartitions k (n - m) (m + 1) rest (by omega)
          (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx)) (by omega)
          (List.pairwise_cons.mp hsort).2 (fun x hx ↦ (List.pairwise_cons.mp hsort).1 x hx), rfl⟩
      · right
        exact mem_decPartitions k (n + 1) m (a :: rest) (by omega) hpos (by simpa using hsum) hsort
          (fun x hx ↦ by
            rcases List.mem_cons.mp hx with rfl | hx'
            · omega
            · have := (List.pairwise_cons.mp hsort).1 x hx'; omega)

/-- The descending-sorted parts list of any partition `μ ⊢ n` lies in
`decPartitions (2 * n + 1) n n`. -/
theorem sort_parts_mem_decPartitions {n : ℕ} (μ : n.Partition) :
    μ.parts.sort (· ≥ ·) ∈ decPartitions (2 * n + 1) n n :=
  mem_decPartitions (2 * n + 1) n n _ (by omega)
    (fun a ha ↦ μ.parts_pos ((Multiset.mem_sort _).mp ha))
    (by rw [← Multiset.sum_coe, Multiset.sort_eq, μ.parts_sum])
    (Multiset.pairwise_sort _ _)
    (fun a ha ↦ Nat.Partition.le_of_mem_parts ((Multiset.mem_sort _).mp ha))

/-- Sorting a multiset constructed from a weakly decreasing list recovers that list. -/
theorem sort_ofList_of_pairwise {l : List ℕ} (hs : l.Pairwise (· ≥ ·)) :
    (Multiset.ofList l).sort (· ≥ ·) = l :=
  (Multiset.coe_eq_coe.mp (Multiset.sort_eq (Multiset.ofList l) (· ≥ ·))).eq_of_pairwise
    (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1) (Multiset.pairwise_sort _ _) hs

private lemma cells_ofParts {n : ℕ} {μ : n.Partition} {l : List ℕ}
    (hμ : μ.parts = Multiset.ofList l) (hs : l.Pairwise (· ≥ ·)) :
    (YoungDiagram.ofPartition μ).cells =
      (Finset.range l.length).biUnion fun i ↦ (Finset.range (l.getD i 0)).image fun j ↦ (i, j) := by
  have hrow (i : ℕ) : (YoungDiagram.ofPartition μ).rowLen i = l.getD i 0 := by
    rw [YoungDiagram.rowLen_ofPartition, hμ, sort_ofList_of_pairwise hs]
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hrow, Finset.mem_biUnion,
    Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
  refine ⟨fun hj ↦ ⟨i, ?_, j, hj, rfl, rfl⟩, fun ⟨_, _, _, hj', hi, hj⟩ ↦ hi ▸ hj ▸ hj'⟩
  by_contra hlt; have := List.getD_eq_default l 0 (Nat.not_lt.mp hlt); omega

private lemma disjoint_row_images {l : List ℕ} {i₁ i₂ : ℕ} (hne : i₁ ≠ i₂) :
    Disjoint ((Finset.range (l.getD i₁ 0)).image fun j ↦ (i₁, j))
      ((Finset.range (l.getD i₂ 0)).image fun j ↦ (i₂, j)) := by
  rw [Finset.disjoint_left]; intro _ hc1 hc2
  rcases Finset.mem_image.mp hc1 with ⟨_, _, rfl⟩
  rcases Finset.mem_image.mp hc2 with ⟨_, _, h⟩
  exact hne (Prod.mk.inj h).1.symm

/-- Computable Young-diagram cell-content sum `∑_{(i,j)} (j - i)` from a row-length list. -/
def listContentSum (l : List ℕ) : ℤ :=
  ∑ i ∈ Finset.range l.length, ∑ j ∈ Finset.range (l.getD i 0), ((j : ℤ) - (i : ℤ))

/-- Computable sum of squared cell contents `∑_{(i,j)} (j - i)^2` from a row-length list. -/
def listContentSqSum (l : List ℕ) : ℤ :=
  ∑ i ∈ Finset.range l.length, ∑ j ∈ Finset.range (l.getD i 0), ((j : ℤ) - (i : ℤ)) ^ 2

private def listHookProd (l : List ℕ) : ℕ :=
  ∏ i ∈ Finset.range l.length, ∏ j ∈ Finset.range (l.getD i 0),
    ((l.getD i 0 - j - 1) + ((l.filter (j < ·)).length - i - 1) + 1)

private lemma sum_cells_ofParts {n : ℕ} {μ : n.Partition} {l : List ℕ}
    (hμ : μ.parts = Multiset.ofList l) (hs : l.Pairwise (· ≥ ·)) (g : ℕ × ℕ → ℤ) :
    ∑ c ∈ (YoungDiagram.ofPartition μ).cells, g c =
      ∑ i ∈ Finset.range l.length, ∑ j ∈ Finset.range (l.getD i 0), g (i, j) := by
  rw [cells_ofParts hμ hs, Finset.sum_biUnion (fun _ _ _ _ h ↦ disjoint_row_images h)]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).2

/-- The Young-diagram content sum of `μ` agrees with `listContentSum l` for its sorted parts `l`. -/
theorem contentSum_ofParts {n : ℕ} {μ : n.Partition} {l : List ℕ}
    (hμ : μ.parts = Multiset.ofList l) (hs : l.Pairwise (· ≥ ·)) :
    (YoungDiagram.ofPartition μ).contentSum = listContentSum l := by
  rw [YoungDiagram.contentSum_def, sum_cells_ofParts hμ hs, listContentSum]
  simp [YoungDiagram.cellContent_mk]

/-- The sum of squared cell contents of `μ` agrees with `listContentSqSum l` for its sorted parts
`l`. -/
theorem sum_cellContent_sq_ofParts {n : ℕ} {μ : n.Partition} {l : List ℕ}
    (hμ : μ.parts = Multiset.ofList l) (hs : l.Pairwise (· ≥ ·)) :
    ∑ c ∈ (YoungDiagram.ofPartition μ).cells, (YoungDiagram.cellContent c) ^ 2 =
      listContentSqSum l := by
  rw [sum_cells_ofParts hμ hs, listContentSqSum]; simp [YoungDiagram.cellContent_mk]

private lemma prod_hookLength_ofParts {n : ℕ} {μ : n.Partition} {l : List ℕ}
    (hμ : μ.parts = Multiset.ofList l) (hs : l.Pairwise (· ≥ ·)) :
    ∏ c ∈ (YoungDiagram.ofPartition μ).cells, (YoungDiagram.ofPartition μ).hookLength c =
      listHookProd l := by
  have hrow (i : ℕ) : (YoungDiagram.ofPartition μ).rowLen i = l.getD i 0 := by
    rw [YoungDiagram.rowLen_ofPartition, hμ, sort_ofList_of_pairwise hs]
  have hcol (j : ℕ) : (YoungDiagram.ofPartition μ).colLen j = (l.filter (j < ·)).length := by
    rw [YoungDiagram.colLen_ofPartition, hμ]; simp
  rw [cells_ofParts hμ hs, Finset.prod_biUnion (fun _ _ _ _ h ↦ disjoint_row_images h)]
  exact Finset.prod_congr rfl fun i _ ↦ (Finset.prod_image fun _ _ _ _ h ↦ (Prod.mk.inj h).2).trans
    (Finset.prod_congr rfl fun j _ ↦ by
      simp [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
        hrow, hcol])

end PartitionListHelpers

/-! ### Section 8.1.1: `n = 5` in `Z(ℚ[S_5])` -/

section Section811_S5

/-- The seven partitions of `5` in the order of Section 8.1.1 (`PaperV6.tex`, line 1141):
`(5), (4,1), (3,2), (3,1,1), (2,2,1), (2,1,1,1), (1^5)`. -/
def s5Part (j : Fin 7) : Nat.Partition 5 :=
  let L : Fin 7 → List ℕ :=
    ![[5], [4, 1], [3, 2], [3, 1, 1], [2, 2, 1], [2, 1, 1, 1], [1, 1, 1, 1, 1]]
  ⟨Multiset.ofList (L j),
    fun {_} ha ↦ (by decide : ∀ k : Fin 7, ∀ a ∈ L k, 0 < a) j _ (Multiset.mem_coe.mp ha),
    by simpa using (by decide : ∀ k : Fin 7, (L k).sum = 5) j⟩

private def s5PartList : Fin 7 → List ℕ :=
  ![[5], [4, 1], [3, 2], [3, 1, 1], [2, 2, 1], [2, 1, 1, 1], [1, 1, 1, 1, 1]]

private lemma s5Part_parts (j : Fin 7) : (s5Part j).parts = Multiset.ofList (s5PartList j) := rfl

private lemma s5PartList_sorted : ∀ j : Fin 7, (s5PartList j).Pairwise (· ≥ ·) := by decide

/-- `s5Part` enumerates all partitions of `5` bijectively. -/
theorem s5Part_bijective : Function.Bijective s5Part :=
  ⟨fun i j h ↦ (by decide : ∀ a b : Fin 7, s5PartList a = s5PartList b → a = b) i j <| by
      have hs := congrArg (fun s : Multiset ℕ ↦ s.sort (· ≥ ·)) (congrArg Nat.Partition.parts h)
      simpa [s5Part_parts, sort_ofList_of_pairwise (s5PartList_sorted i),
        sort_ofList_of_pairwise (s5PartList_sorted j)] using hs,
    fun μ ↦
      have ⟨j, hj⟩ := (by decide : ∀ l ∈ decPartitions 11 5 5, ∃ j : Fin 7, s5PartList j = l)
        _ (sort_parts_mem_decPartitions μ)
      ⟨j, Nat.Partition.ext (by rw [s5Part_parts, hj, Multiset.sort_eq])⟩⟩

/-- Degeneracy graph data `D = (1; 7)` for `Z(ℚ[S_5])` (Section 8.1.1, line 1134). -/
abbrev s5Graph : DegeneracyGraphData 0 where
  dim _ := 7
  dim_pos _ := by norm_num
  dim_strictMono i j h := by fin_cases i; fin_cases j; exact (lt_irrefl _ h).elim
  partSize i := i.elim0
  partSize_pos i := i.elim0
  sum_partSize i := i.elim0
  partSize_zero_mono h := (Nat.lt_irrefl 0 h).elim

/-- Explicit monomial exponent set of `s5Graph`: `{![0], ![1], ..., ![6]}` (`PaperV6.tex`,
line 1139). -/
theorem s5Graph_monomialExponents :
    s5Graph.monomialExponents = (Finset.univ : Finset (Fin 7)).image (fun k ↦ ![k.val]) := by
  ext m
  simp only [DegeneracyGraphData.mem_monomialExponents, Finset.mem_image, Finset.mem_univ,
    true_and]
  have hcard : (s5Graph.thresholdSet 0 (fun r ↦ m r.succ + 1)).card = 7 := by
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, s5Graph.thresholdSet_last, Finset.card_univ,
      Fintype.card_fin]
  rw [hcard]
  exact ⟨fun hm ↦ ⟨⟨m 0, hm⟩, funext fun i ↦ by fin_cases i; rfl⟩,
    fun ⟨k, hk⟩ ↦ by rw [← hk]; exact k.isLt⟩

/-- Column equivalence `Fin 7 ≃ s5Graph.monomialExponents` mapping `k` to `![k.val]`. -/
noncomputable def s5MonomialEquiv : Fin 7 ≃ s5Graph.monomialExponents :=
  Equiv.ofBijective
    (fun k ↦ ⟨![k.val], by
      rw [s5Graph_monomialExponents]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
    ⟨fun i j h ↦ Fin.ext (by simpa using congrFun (congrArg Subtype.val h) 0),
     fun ⟨m, hm⟩ ↦ by
       rw [s5Graph_monomialExponents, Finset.mem_image] at hm
       rcases hm with ⟨k, _, rfl⟩; exact ⟨k, rfl⟩⟩

/-- Eigenvalues of the transposition sum `T_2` on the seven irreps of `S_5` (line 1145–1151). -/
def s5Eig : Fin 7 → ℚ := ![10, 5, 2, 0, -2, -5, -10]

/-- Exact match between Young-diagram cell-content sums and `s5Eig` for `S_5`. -/
theorem s5_contentSum_eq (j : Fin 7) :
    ((YoungDiagram.ofPartition (s5Part j)).contentSum : ℚ) = s5Eig j := by
  have hint : ∀ k : Fin 7, listContentSum (s5PartList k) =
      (![10, 5, 2, 0, -2, -5, -10] : Fin 7 → ℤ) k := by decide
  rw [contentSum_ofParts (s5Part_parts j) (s5PartList_sorted j), hint j]
  fin_cases j <;> rfl

/-- The `7 × 7` Vandermonde change-of-basis matrix `M` (`M_{j, k} = (s5Eig j)^k`, line 1143). -/
def s5Matrix : Matrix (Fin 7) (Fin 7) ℚ := Matrix.of fun j k ↦ (s5Eig j) ^ k.val

/-- `s5Matrix` equals the reindexed `changeOfBasisMatrix` of `s5Graph` on `s5Eig`. -/
theorem s5Matrix_eq_changeOfBasisMatrix :
    s5Matrix = Matrix.reindex (Equiv.refl _) s5MonomialEquiv.symm
      (changeOfBasisMatrix s5Graph (fun i ↦ match i with | ⟨0, _⟩ => s5Eig)) := by
  ext j k
  change (s5Eig j) ^ k.val =
    changeOfBasisMatrix s5Graph (fun i ↦ match i with | ⟨0, _⟩ => s5Eig) j (s5MonomialEquiv k)
  rw [changeOfBasisMatrix_apply, Fin.prod_univ_one]
  have hanc : s5Graph.toLayeredTree.ancestor j 0 = j :=
    Matrix.LayeredTree.ancestor_last s5Graph.toLayeredTree j
  rw [hanc]; rfl

/-- The explicit inverse matrix `M⁻¹` from `PaperV6.tex` lines 1159–1175 (`eq:InverseMneq5`). -/
def s5MatrixInv : Matrix (Fin 7) (Fin 7) ℚ :=
  Matrix.of ![![0, 0, 0, 1, 0, 0, 0],
    ![1 / 1440, -8 / 315, 625 / 2016, 0, -625 / 2016, 8 / 315, -1 / 1440],
    ![1 / 14400, -8 / 1575, 625 / 4032, -3 / 10, 625 / 4032, -8 / 1575, 1 / 14400],
    ![-29 / 144000, 52 / 7875, -125 / 8064, 0, 125 / 8064, -52 / 7875, 29 / 144000],
    ![-29 / 1440000, 52 / 39375, -125 / 16128, 129 / 10000, -125 / 16128, 52 / 39375,
      -29 / 1440000],
    ![1 / 144000, -1 / 15750, 1 / 8064, 0, -1 / 8064, 1 / 15750, -1 / 144000],
    ![1 / 1440000, -1 / 78750, 1 / 16128, -1 / 10000, 1 / 16128, -1 / 78750, 1 / 1440000]]

/-- Right inverse identity `s5Matrix * s5MatrixInv = 1` (line 1159). -/
theorem s5Matrix_mul_inv : s5Matrix * s5MatrixInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [s5Matrix, s5MatrixInv, s5Eig, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

/-- Left inverse identity `s5MatrixInv * s5Matrix = 1` (line 1159). -/
theorem s5MatrixInv_mul : s5MatrixInv * s5Matrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [s5Matrix, s5MatrixInv, s5Eig, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

/-- `s5Matrix` has unit (nonzero) determinant in `ℚ`. -/
theorem isUnit_det_s5Matrix : IsUnit s5Matrix.det :=
  isUnit_iff_exists_inv.mpr ⟨s5MatrixInv.det, by
    rw [← Matrix.det_mul, s5Matrix_mul_inv, Matrix.det_one]⟩

/-- Monomial expansion in `ℚ[S_5]` (line 1141): `T_2^k = ∑ j, M_{j, k} • P_{s5Part j}`. -/
theorem s5_transpositionSum_pow_eq_sum_proj (k : Fin 7) :
    (Equiv.Perm.transpositionSum ℚ 5) ^ k.val =
      ∑ j : Fin 7, s5Matrix j k • TauCeti.spechtCentralIdempotent ℚ (s5Part j) := by
  rw [eq_sum_smul_spechtCentralIdempotent _
      (fun μ ↦ ((YoungDiagram.ofPartition μ).contentSum : ℚ) ^ k.val)
      (fun μ ↦ pow_mul_eigenvector (transpositionSum_mul_spechtCentralIdempotent 5 μ) k.val),
    ← Equiv.sum_comp (Equiv.ofBijective s5Part s5Part_bijective)]
  exact Finset.sum_congr rfl fun j _ ↦ by dsimp [s5Matrix]; rw [s5_contentSum_eq j]

/-- Projector expansion in `ℚ[S_5]` (line 1157, `eq:InverseMneq5`):
`P_{s5Part j} = ∑ k, (M⁻¹)_{k, j} • T_2^k`. -/
theorem s5_spechtCentralIdempotent_eq_sum_pow (j : Fin 7) :
    TauCeti.spechtCentralIdempotent ℚ (s5Part j) =
      ∑ k : Fin 7, s5MatrixInv k j • (Equiv.Perm.transpositionSum ℚ 5) ^ k.val := by
  simp_rw [s5_transpositionSum_pow_eq_sum_proj, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  have hcoeff (i : Fin 7) :
      (∑ k : Fin 7, s5MatrixInv k j * s5Matrix i k) = if i = j then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using
      congrFun (congrFun s5Matrix_mul_inv i) j
  simp_rw [← Finset.sum_smul, hcoeff]; simp

/-- The seven `T_2`-eigenvalues on `S_5` are pairwise distinct. -/
theorem s5Eig_ne {p q : Fin 7} (hne : p ≠ q) : s5Eig p ≠ s5Eig q := fun heq ↦ by
  let v : Fin 7 → ℤ := ![10, 5, 2, 0, -2, -5, -10]
  have hv (k : Fin 7) : s5Eig k = (v k : ℚ) := by fin_cases k <;> rfl
  rw [hv p, hv q] at heq
  exact hne ((by decide : ∀ a b : Fin 7, v a = v b → a = b) p q (Int.cast_injective heq))

/-- Monomial basis `{1, T_2, T_2^2, ..., T_2^6}` of `Z(ℚ[S_5])` indexed by
`s5Graph.monomialExponents`, constructed directly via `monomialBasisOfSplit`
(Section 8.1.1, lines 1134--1141). -/
noncomputable def s5CenterMonomialBasis :
    Module.Basis s5Graph.monomialExponents ℚ
      (Subalgebra.center ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 5)))) :=
  let e5 : Fin 7 ≃ Nat.Partition 5 := Equiv.ofBijective s5Part s5Part_bijective
  monomialBasisOfSplit s5Graph
    (completeOrthogonalIdempotents_reindex (spechtCentralIdempotent_center_complete 5) e5)
    ((spechtCentralIdempotent_center_basis 5).reindex e5.symm)
    (fun _ ↦ by rw [Module.Basis.reindex_apply, Equiv.symm_symm])
    (fun i ↦ match i with | ⟨0, _⟩ => s5Eig)
    (fun _ _ hne ↦ s5Eig_ne hne)
    (fun i ↦ i.elim0)

/-- Each basis vector of `s5CenterMonomialBasis` is the generator monomial
`genMonomial ![T_2] m.1` in `Z(ℚ[S_5])`. -/
@[simp] theorem s5CenterMonomialBasis_apply (m : s5Graph.monomialExponents) :
    s5CenterMonomialBasis m =
      genMonomial ![⟨Equiv.Perm.transpositionSum ℚ 5, transpositionSum_mem_center 5⟩] m.1 := by
  let e5 : Fin 7 ≃ Nat.Partition 5 := Equiv.ofBijective s5Part s5Part_bijective
  refine monomialBasisOfSplit_apply_of_eq s5Graph
    (completeOrthogonalIdempotents_reindex (spechtCentralIdempotent_center_complete 5) e5)
    ((spechtCentralIdempotent_center_basis 5).reindex e5.symm)
    (fun _ ↦ by rw [Module.Basis.reindex_apply, Equiv.symm_symm])
    (fun i ↦ match i with | ⟨0, _⟩ => s5Eig) _ _
    ![⟨Equiv.Perm.transpositionSum ℚ 5, transpositionSum_mem_center 5⟩] (fun k ↦ ?_) m
  fin_cases k; apply Subtype.ext
  trans (∑ leaf : Fin 7,
    s5Eig (s5Graph.toLayeredTree.ancestor leaf 0) •
      TauCeti.spechtCentralIdempotent ℚ (s5Part leaf))
  · change Equiv.Perm.transpositionSum ℚ 5 = _
    have h1 := s5_transpositionSum_pow_eq_sum_proj 1
    simp only [Fin.val_one, pow_one, s5Matrix, Matrix.of_apply] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun leaf _ ↦ ?_
    have hanc : s5Graph.toLayeredTree.ancestor leaf 0 = leaf :=
      Matrix.LayeredTree.ancestor_last s5Graph.toLayeredTree leaf
    rw [hanc]
  · change _ = (Subalgebra.val _) (∑ leaf : Fin 7, _)
    rw [map_sum]
    refine Finset.sum_congr rfl fun leaf _ ↦ ?_
    rw [map_smul]
    exact congrArg (_ • ·) (spechtCentralIdempotent_center_basis_apply 5 _).symm

/-- Underlying element of `s5CenterMonomialBasis m` in `ℚ[S_5]` is `T_2^(m 0)`. -/
theorem s5CenterMonomialBasis_val (m : s5Graph.monomialExponents) :
    (s5CenterMonomialBasis m : MonoidAlgebra ℚ (Equiv.Perm (Fin 5))) =
      (Equiv.Perm.transpositionSum ℚ 5) ^ (m.1 0) := by
  rw [s5CenterMonomialBasis_apply, genMonomial_def, Fin.prod_univ_one]; rfl

/-- The 5-cycle conjugacy-class sum `C_5 = ∑_{σ.cycleType = {5}} σ` in `ℚ[S_5]` (line 1182). -/
noncomputable def s5FiveCycleSum : MonoidAlgebra ℚ (Equiv.Perm (Fin 5)) := cycleTypeSum ℚ 5 {5}

/-- `s5FiveCycleSum` belongs to the centre `Z(ℚ[S_5])`. -/
theorem s5FiveCycleSum_mem_center :
    s5FiveCycleSum ∈ Subalgebra.center ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 5))) :=
  cycleTypeSum_mem_center ℚ 5 {5}

/-- Normalized 5-cycle characters `χ̂_R(C_5)` on the seven irreps of `S_5` (line 1185). -/
def s5FiveCycleEig : Fin 7 → ℚ := ![24, -6, 0, 4, 0, -6, 24]

private lemma spechtChar_finRotate_five (j : Fin 7) :
    TauCeti.spechtChar (s5Part j) (finRotate 5) = (![1, -1, 0, 1, 0, -1, 1] : Fin 7 → ℤ) j := by
  classical
  have hpart0 : ∀ τ : (0 : ℕ).Partition, τ.parts = 0 := fun τ ↦
    Multiset.eq_zero_of_forall_notMem fun a ha ↦ by
      have := τ.parts_pos ha; have := Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) a ha
      have := τ.parts_sum; omega
  let τ₀ : (0 : ℕ).Partition := (1 : Equiv.Perm (Fin 0)).partition
  have hparts : (finRotate 5).partition.parts = 5 ::ₘ τ₀.parts := by
    rw [TauCeti.parts_partition_finRotate (by decide), hpart0 _]; rfl
  rw [TauCeti.spechtChar_eq_sum_rimHook (s5Part j) (finRotate 5) (1 : Equiv.Perm (Fin 0)) hparts]
  have hbot : YoungDiagram.ofPartition τ₀ = ⊥ := by
    ext c; refine ⟨fun hc ↦ ?_, fun hc ↦ (YoungDiagram.notMem_bot c hc).elim⟩
    have hcpos : 0 < (YoungDiagram.ofPartition τ₀).card :=
      Finset.card_pos.mpr ⟨c, (YoungDiagram.mem_cells c).mpr hc⟩
    rw [YoungDiagram.card_ofPartition] at hcpos; omega
  have hchar0 : TauCeti.spechtChar τ₀ (1 : Equiv.Perm (Fin 0)) = 1 := by
    rw [TauCeti.spechtChar_one, TauCeti.finrank_spechtModule_eq_factorial_div_prod_hookLength,
      hbot]; simp
  rw [Finset.sum_filter,
    Finset.sum_eq_single τ₀ (fun τ _ hne ↦ (hne (Nat.Partition.ext (by rw [hpart0, hpart0]))).elim)
      (fun h ↦ (h (Finset.mem_univ τ₀)).elim), hbot, hchar0, mul_one]
  let D := YoungDiagram.ofPartition (s5Part j)
  have hrow (i : ℕ) : D.rowLen i = (s5PartList j).getD i 0 := by
    rw [YoungDiagram.rowLen_ofPartition, s5Part_parts,
      sort_ofList_of_pairwise (s5PartList_sorted j)]
  have hcol0 : D.colLen 0 = (s5PartList j).length := by
    rw [YoungDiagram.colLen_zero_ofPartition, s5Part_parts]; simp
  have hlen_pos : 0 < (s5PartList j).length :=
    (by decide : ∀ k : Fin 7, 0 < (s5PartList k).length) j
  have hrim_iff : D.IsRimHook ⊥ ↔ (s5PartList j).getD 1 0 ≤ 1 := by
    refine ⟨fun hr ↦ ?_, fun hle ↦ ⟨bot_le, fun hbot' ↦ ?_, ⟨fun a _ b hb c hc ↦ ?_⟩,
      fun i _ hi1 ↦ ?_⟩⟩
    · by_contra hgt
      have hanti := D.rowLen_anti 0 1 (Nat.zero_le 1)
      have heq := hr.rowLen_succ 0
        (by rw [YoungDiagram.rowLen_bot, hrow 0]; rw [hrow 0, hrow 1] at hanti; omega)
        (by rw [YoungDiagram.rowLen_bot, hrow 1]; omega)
      rw [hrow 1, YoungDiagram.rowLen_bot] at heq; omega
    · exact YoungDiagram.notMem_bot (0, 0)
        (hbot' ▸ D.mem_iff_lt_colLen.mpr (by rw [hcol0]; exact hlen_pos))
    · have hb' : 0 < D.rowLen b := by simpa [YoungDiagram.rowLen_bot] using hb
      simpa [YoungDiagram.rowLen_bot] using lt_of_lt_of_le hb' (D.rowLen_anti c b hc.2)
    · rw [YoungDiagram.rowLen_bot] at hi1 ⊢
      have hanti := D.rowLen_anti 1 (i + 1) (Nat.succ_le_succ (Nat.zero_le i))
      rw [hrow 1] at hanti; omega
  have hrows : D.rimHookRows ⊥ = Finset.Icc 0 ((s5PartList j).length - 1) := by
    ext i; simp only [YoungDiagram.mem_rimHookRows, YoungDiagram.rowLen_bot, Finset.mem_Icc,
      ← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen, hcol0]
    exact ⟨fun h ↦ ⟨Nat.zero_le i, Nat.le_sub_one_of_lt h⟩,
      fun h ↦ Nat.lt_of_le_of_lt h.2 (Nat.sub_lt hlen_pos Nat.one_pos)⟩
  have hheight : D.rimHookHeight ⊥ = (s5PartList j).length - 1 := by
    simpa using YoungDiagram.rimHookHeight_eq_sub hrows
  change (if D.IsRimHook ⊥ then (-1 : ℤ) ^ D.rimHookHeight ⊥ else 0) = _
  by_cases hr : D.IsRimHook ⊥
  · rw [ite_eq_left hr, hheight]
    exact (by decide : ∀ k : Fin 7, (s5PartList k).getD 1 0 ≤ 1 →
      (-1 : ℤ) ^ ((s5PartList k).length - 1) = (![1, -1, 0, 1, 0, -1, 1] : Fin 7 → ℤ) k) j
      (hrim_iff.mp hr)
  · rw [ite_eq_right hr]
    exact (by decide : ∀ k : Fin 7, ¬ (s5PartList k).getD 1 0 ≤ 1 →
      (0 : ℤ) = (![1, -1, 0, 1, 0, -1, 1] : Fin 7 → ℤ) k) j (mt hrim_iff.mpr hr)

/-- Repaired eigenvalue equations for the 5-cycle class sum `C_5` in `ℚ[S_5]` (Section 8.1.1,
lines 1184–1191): `C_5 * P_{s5Part j} = s5FiveCycleEig j • P_{s5Part j}` for all 7 irreps. -/
theorem s5FiveCycleSum_mul_spechtCentralIdempotent (j : Fin 7) :
    s5FiveCycleSum * TauCeti.spechtCentralIdempotent ℚ (s5Part j) =
      s5FiveCycleEig j • TauCeti.spechtCentralIdempotent ℚ (s5Part j) := by
  rw [center_mul_spechtCentralIdempotent s5FiveCycleSum_mem_center (s5Part j)]
  congr 1
  let V := TauCeti.spechtModule (R := ℚ) (s5Part j)
  have hcard : (Finset.univ.filter fun σ : Equiv.Perm (Fin 5) ↦ σ.cycleType = {5}).card = 24 := by
    rw [Equiv.Perm.card_of_cycleType_singleton (α := Fin 5) (n := 5) (by decide) (by simp)]; decide
  have htr : LinearMap.trace ℚ V (Representation.asAlgebraHom V.ρ s5FiveCycleSum) =
      24 * (TauCeti.spechtChar (s5Part j) (finRotate 5) : ℚ) := by
    rw [s5FiveCycleSum, cycleTypeSum, map_sum, map_sum]
    have hterm (σ : Equiv.Perm (Fin 5))
        (hσ : σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) ↦ σ.cycleType = {5})) :
        LinearMap.trace ℚ V (Representation.asAlgebraHom V.ρ (MonoidAlgebra.single σ 1)) =
          (TauCeti.spechtChar (s5Part j) (finRotate 5) : ℚ) := by
      rw [Representation.asAlgebraHom_single_one]; change V.character σ = _
      rw [← TauCeti.spechtChar_cast]
      exact congrArg Int.cast (TauCeti.spechtChar_eq_of_isConj (s5Part j)
        (Equiv.Perm.isConj_of_cycleType_eq <| by
          rw [(Finset.mem_filter.mp hσ).2]; exact (cycleType_finRotate (n := 3)).symm))
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
  have hdim : Module.finrank ℚ V = (![1, 4, 5, 6, 5, 4, 1] : Fin 7 → ℕ) j := by
    rw [TauCeti.finrank_spechtModule_eq_factorial_div_prod_hookLength,
      prod_hookLength_ofParts (s5Part_parts j) (s5PartList_sorted j)]
    exact (by decide : ∀ k : Fin 7, (5 : ℕ).factorial / listHookProd (s5PartList k) =
      (![1, 4, 5, 6, 5, 4, 1] : Fin 7 → ℕ) k) j
  rw [normalizedSpechtChar, htr, spechtChar_finRotate_five j, hdim]
  fin_cases j <;> norm_num [s5FiveCycleEig]

/-- Explicit polynomial expansion of the 5-cycle class sum `C_5` in terms of `T_2` in `ℚ[S_5]`:
`C_5 = 4 - (159/140) T_2^2 + (487/14000) T_2^4 - (3/14000) T_2^6`. -/
theorem s5FiveCycleSum_eq_poly :
    s5FiveCycleSum =
      (4 : ℚ) • (1 : MonoidAlgebra ℚ (Equiv.Perm (Fin 5))) -
        (159 / 140 : ℚ) • (Equiv.Perm.transpositionSum ℚ 5) ^ 2 +
        (487 / 14000 : ℚ) • (Equiv.Perm.transpositionSum ℚ 5) ^ 4 -
        (3 / 14000 : ℚ) • (Equiv.Perm.transpositionSum ℚ 5) ^ 6 := by
  have hpow (m : ℕ) (j : Fin 7) :
      (Equiv.Perm.transpositionSum ℚ 5) ^ m * TauCeti.spechtCentralIdempotent ℚ (s5Part j) =
        (s5Eig j) ^ m • TauCeti.spechtCentralIdempotent ℚ (s5Part j) :=
    pow_mul_eigenvector (by rw [transpositionSum_mul_spechtCentralIdempotent, s5_contentSum_eq]) m
  let rhs : MonoidAlgebra ℚ (Equiv.Perm (Fin 5)) :=
    (4 : ℚ) • 1 - (159 / 140 : ℚ) • (Equiv.Perm.transpositionSum ℚ 5) ^ 2 +
      (487 / 14000 : ℚ) • (Equiv.Perm.transpositionSum ℚ 5) ^ 4 -
      (3 / 14000 : ℚ) • (Equiv.Perm.transpositionSum ℚ 5) ^ 6
  change s5FiveCycleSum = rhs
  rw [eq_sum_smul_spechtCentralIdempotent s5FiveCycleSum (normalizedSpechtChar s5FiveCycleSum)
        (center_mul_spechtCentralIdempotent s5FiveCycleSum_mem_center),
      eq_sum_smul_spechtCentralIdempotent rhs (normalizedSpechtChar s5FiveCycleSum) fun μ ↦ ?_]
  obtain ⟨j, rfl⟩ := s5Part_bijective.surjective μ
  rw [← center_mul_spechtCentralIdempotent s5FiveCycleSum_mem_center,
    s5FiveCycleSum_mul_spechtCentralIdempotent j]
  simp only [rhs, sub_mul, add_mul, smul_mul_assoc, one_mul, hpow, smul_smul, ← sub_smul,
    ← add_smul]; congr 1; fin_cases j <;> norm_num [s5Eig, s5FiveCycleEig]

private lemma s5_fiveCycle_ne_wrong_proj {j k : Fin 7} {c : ℚ} (hjk : j ≠ k) (hc : c ≠ 0) :
    s5FiveCycleSum * TauCeti.spechtCentralIdempotent ℚ (s5Part j) ≠
      c • TauCeti.spechtCentralIdempotent ℚ (s5Part k) := fun h ↦ by
  have hm := congrArg (· * TauCeti.spechtCentralIdempotent ℚ (s5Part k)) h
  rw [s5FiveCycleSum_mul_spechtCentralIdempotent j, smul_mul_assoc, smul_mul_assoc,
    (spechtCentralIdempotent_complete ℚ 5).ortho (fun e ↦ hjk (s5Part_bijective.injective e)),
    ((spechtCentralIdempotent_complete ℚ 5).idem _).eq, smul_zero] at hm
  exact (smul_eq_zero.mp hm.symm).elim hc (TauCeti.spechtCentralIdempotent_ne_zero ℚ _)

/-- Source erratum counterexample (`PaperV6.tex`, `arXiv:2603.05259v2`, Section 8.1.1, line 1189):
the printed equation `C_5 P_{(5)} = 24 P_{(4,1)}` fails in `ℚ[S_5]`. -/
theorem s5_fiveCycle_printed_triv_counterexample :
    s5FiveCycleSum * TauCeti.spechtCentralIdempotent ℚ (s5Part 0) ≠
      (24 : ℚ) • TauCeti.spechtCentralIdempotent ℚ (s5Part 1) :=
  s5_fiveCycle_ne_wrong_proj (by decide) (by norm_num)

/-- Source erratum counterexample (`PaperV6.tex`, `arXiv:2603.05259v2`, Section 8.1.1, line 1190):
the printed equation `C_5 P_{(3,1,1)} = 4 P_{(4,1)}` fails in `ℚ[S_5]`. -/
theorem s5_fiveCycle_printed_311_counterexample :
    s5FiveCycleSum * TauCeti.spechtCentralIdempotent ℚ (s5Part 3) ≠
      (4 : ℚ) • TauCeti.spechtCentralIdempotent ℚ (s5Part 1) :=
  s5_fiveCycle_ne_wrong_proj (by decide) (by norm_num)

end Section811_S5

end Papers.arxiv_2603_05259
