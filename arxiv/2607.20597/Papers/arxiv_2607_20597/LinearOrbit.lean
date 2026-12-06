module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Jelonek, "On mappings with
   Jacobian one", arXiv:2607.20597v2, https://arxiv.org/abs/2607.20597. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Jacobian.BoundedDegree
public import Papers.arxiv_2607_20597.Space

import PaperLib.AlgebraicGeometry.Variety.Constructible
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.Topology.NoetherianSpace

/-!
# Right Special Linear Orbits, Component Dimension Bounds, and Bounded-Degree Bridges

This module formalizes the geometric right-composition action `M ↦ F ∘ M` of `SL_n(ℂ)` on the
Jacobian-one affine variety `XVar n d` (`X(n, d)`) in `OmegaSpace n d` (`Ω(n, d)`), proves
Jelonek's irreducible-component avoidance and orbit-containment arguments establishing the
dimension lower bound `dim Y ≥ n ^ 2 - 1` for every irreducible component `Y` of `X(n, d)`, and
relates the inclusion `X(n, d) ⊆ A(n, d)` to `MvPolynomial.JacobianConjectureBound ℂ n d` together
with concrete intended-domain witnesses.

## Main declarations

- `Papers.arxiv_2607_20597.slOrbit`, `Papers.arxiv_2607_20597.slOrbitHomeomorph`: the right
  `SL_n(ℂ)`-orbit `F ∘ 𝓛` of `F : OmegaSpace n d` and its Zariski subspace homeomorphism with
  `AlgebraicGeometry.specialLinearSet ℂ n` when `F ∈ XVar n d`.
- `Papers.arxiv_2607_20597.isIrreducible_affineZariski_slOrbit`,
  `Papers.arxiv_2607_20597.topologicalKrullDim_slOrbit`: Zariski irreducibility of `slOrbit F`
  and exact Zariski subspace Krull dimension `n ^ 2 - 1` for `1 ≤ n` and `F ∈ XVar n d`.
- `Papers.arxiv_2607_20597.exists_mem_not_mem_other_component`,
  `Papers.arxiv_2607_20597.slOrbit_subset_component_of_not_mem_other`,
  `Papers.arxiv_2607_20597.le_topologicalKrullDim_of_mem_irreducibleComponents_XVar`:
  irreducible-component point selection outside all other components of `XVar n d`, containment of
  `slOrbit F` in that component, and the dimension lower bound `n ^ 2 - 1 ≤ dim Y`.
- `Papers.arxiv_2607_20597.XVar_subset_AVar_iff_jacobianConjectureBound`,
  `Papers.arxiv_2607_20597.not_XVar_subset_AVar_of_not_jacobianConjectureBound_three_seven`,
  `Papers.arxiv_2607_20597.not_XVar_subset_AVar_of_not_jacobianConjectureBound_three_six`:
  equivalence between `XVar n d ⊆ AVar n d` and `MvPolynomial.JacobianConjectureBound ℂ n d`, and
  dimension/degree stabilization from `(3, 7)` to `(n, d)` for `3 ≤ n` and `7 ≤ d` (plus the
  preserved `(3, 6)` specialization).
- `Papers.arxiv_2607_20597.nonempty_irreducibleComponents_XVar`,
  `Papers.arxiv_2607_20597.XVar_one_eq_AVar_one`,
  `Papers.arxiv_2607_20597.isIrreducible_affineZariski_XVar_one`,
  `Papers.arxiv_2607_20597.exists_quadratic_shear_mem_AVar`: non-vacuity and intended-domain
  witnesses for `XVar n d`, affine maps at `d = 1`, and nonlinear quadratic shears in `AVar n d`.

## Source correspondence

- Zbigniew Jelonek, *On mappings with Jacobian one*, `arXiv:2607.20597v2`
  (`jacobian-copy.tex`, Theorem 2.2 & Corollary 2.3, lines 120–133):
  - Right `SL_n(ℂ)`-orbit `F ∘ 𝓛`, Zariski irreducibility, and `dim (F ∘ 𝓛) = n ^ 2 - 1`
    (`slOrbit`, `slOrbit_subset_XVar`, `slOrbitHomeomorph`, `isIrreducible_affineZariski_slOrbit`,
    `topologicalKrullDim_slOrbit`).
  - Selection of `F ∈ Y` outside all other irreducible components of `X(n, d)`, containment
    `F ∘ 𝓛 ⊆ Y`, and `dim Y ≥ n ^ 2 - 1` (`exists_mem_not_mem_other_component`,
    `slOrbit_subset_component_of_not_mem_other`,
    `le_topologicalKrullDim_of_mem_irreducibleComponents_XVar`).
  - Stabilization of counterexamples from `(3, 7)` to `(n, d)` for `n ≥ 3, d ≥ 7`
    (`XVar_subset_AVar_iff_jacobianConjectureBound`,
    `not_XVar_subset_AVar_of_not_jacobianConjectureBound_three_seven`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_20597

open Set TopologicalSpace Topology

/-! ### 1. Right `SL_n(ℂ)`-orbit `F ∘ 𝓛`, Zariski homeomorphism, and Krull dimension -/

/-- The right `SL_n(ℂ)`-orbit `F ∘ 𝓛 = {F ∘ M | det M = 1}` of `F : OmegaSpace n d` inside
`OmegaSpace n d`. -/
@[nolint defsWithUnderscore]
noncomputable def slOrbit {n d : ℕ} (F : OmegaSpace n d) : Set (OmegaSpace n d) :=
  compLinearOmega F '' AlgebraicGeometry.specialLinearSet ℂ n

/-- Definitional expansion of `slOrbit`. -/
theorem slOrbit_def {n d : ℕ} (F : OmegaSpace n d) :
    slOrbit F = compLinearOmega F '' AlgebraicGeometry.specialLinearSet ℂ n := by
  rfl

@[simp, grind =]
theorem mem_slOrbit_iff {n d : ℕ} {F G : OmegaSpace n d} :
    G ∈ slOrbit F ↔
      ∃ M ∈ AlgebraicGeometry.specialLinearSet ℂ n, compLinearOmega F M = G := by
  rfl

/-- Every polynomial mapping `F : OmegaSpace n d` belongs to its own right `SL_n(ℂ)`-orbit
`slOrbit F` via the identity matrix `idMat n`. -/
theorem self_mem_slOrbit {n d : ℕ} (F : OmegaSpace n d) : F ∈ slOrbit F :=
  ⟨idMat n, idMat_mem_specialLinearSet n, compLinearOmega_id F⟩

/-- If `F ∈ XVar n d`, then its right `SL_n(ℂ)`-orbit `slOrbit F` is contained in `XVar n d`. -/
theorem slOrbit_subset_XVar {n d : ℕ} {F : OmegaSpace n d} (hF : F ∈ XVar n d) :
    slOrbit F ⊆ XVar n d := by
  rintro _ ⟨M, hM, rfl⟩
  exact compLinearOmega_mem_XVar hF hM

/-- If `F ∈ AVar n d`, then its right `SL_n(ℂ)`-orbit `slOrbit F` is contained in `AVar n d`. -/
theorem slOrbit_subset_AVar {n d : ℕ} {F : OmegaSpace n d} (hF : F ∈ AVar n d) :
    slOrbit F ⊆ AVar n d := by
  rintro _ ⟨M, hM, rfl⟩
  exact compLinearOmega_mem_AVar hF hM

private lemma compLinearRetract_mem_specialLinearSet {n d : ℕ} {F G : OmegaSpace n d}
    (hF : F ∈ XVar n d) (hG : G ∈ slOrbit F) :
    (fun p ↦ MvPolynomial.aeval G (compLinearRetractCoordPoly F p)) ∈
      AlgebraicGeometry.specialLinearSet ℂ n := by
  obtain ⟨M, hM, rfl⟩ := hG
  rwa [aeval_compLinearRetractCoordPoly hF M]

/-- For `F ∈ XVar n d`, right-composition `M ↦ compLinearOmega F M` restricts to a homeomorphism
between `AlgebraicGeometry.specialLinearSet ℂ n` and `slOrbit F` in their respective classical
affine Zariski subspace topologies, with polynomial inverse given by `compLinearRetractCoordPoly F`.
-/
@[nolint defsWithUnderscore]
noncomputable def slOrbitHomeomorph {n d : ℕ} {F : OmegaSpace n d} (hF : F ∈ XVar n d) :
    @Homeomorph {M // M ∈ AlgebraicGeometry.specialLinearSet ℂ n} {G // G ∈ slOrbit F}
      (@instTopologicalSpaceSubtype _ _
        (AlgebraicGeometry.affineZariskiTopology ℂ (Fin n × Fin n)))
      (@instTopologicalSpaceSubtype _ _
        (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d))) := by
  let _ : TopologicalSpace (Fin n × Fin n → ℂ) :=
    AlgebraicGeometry.affineZariskiTopology ℂ (Fin n × Fin n)
  let _ : TopologicalSpace (OmegaSpace n d) :=
    AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d)
  exact
    { toFun := fun M ↦ ⟨compLinearOmega F M.1, ⟨M.1, M.2, rfl⟩⟩
      invFun := fun G ↦
        ⟨fun p ↦ MvPolynomial.aeval G.1 (compLinearRetractCoordPoly F p),
          compLinearRetract_mem_specialLinearSet hF G.2⟩
      left_inv := fun M ↦ Subtype.ext (aeval_compLinearRetractCoordPoly hF M.1)
      right_inv := fun G ↦ by
        obtain ⟨M, _, hMG⟩ := G.2
        apply Subtype.ext
        dsimp only
        rw [← hMG, aeval_compLinearRetractCoordPoly hF M]
      continuous_toFun :=
        ((continuous_affineZariski_compLinearOmega F).comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        ((AlgebraicGeometry.continuous_polynomialMap_affineZariski
          (compLinearRetractCoordPoly F)).comp continuous_subtype_val).subtype_mk _ }

@[simp]
theorem slOrbitHomeomorph_apply_coe {n d : ℕ} {F : OmegaSpace n d} (hF : F ∈ XVar n d)
    (M : {M // M ∈ AlgebraicGeometry.specialLinearSet ℂ n}) :
    ((slOrbitHomeomorph hF M : {G // G ∈ slOrbit F}) : OmegaSpace n d) =
      compLinearOmega F M.1 := by
  rfl

@[simp]
theorem slOrbitHomeomorph_symm_apply_coe {n d : ℕ} {F : OmegaSpace n d} (hF : F ∈ XVar n d)
    (G : {G // G ∈ slOrbit F}) :
    ((@Homeomorph.symm _ _
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology ℂ (Fin n × Fin n)))
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d)))
        (slOrbitHomeomorph hF) G : {M // M ∈ AlgebraicGeometry.specialLinearSet ℂ n}) :
        Fin n × Fin n → ℂ) =
      fun p ↦ MvPolynomial.aeval G.1 (compLinearRetractCoordPoly F p) := by
  rfl

private lemma isIrreducible_affineZariski_specialLinearSet_all (n : ℕ) :
    @IsIrreducible (Fin n × Fin n → ℂ)
      (AlgebraicGeometry.affineZariskiTopology ℂ (Fin n × Fin n))
      (AlgebraicGeometry.specialLinearSet ℂ n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact AlgebraicGeometry.isIrreducible_affineZariski_specialLinearSet_zero ℂ
  · exact AlgebraicGeometry.isIrreducible_affineZariski_specialLinearSet ℂ hn

/-- For every `F : OmegaSpace n d`, the right `SL_n(ℂ)`-orbit `slOrbit F` is irreducible in the
classical affine Zariski topology on `OmegaSpace n d`. -/
theorem isIrreducible_affineZariski_slOrbit {n d : ℕ} (F : OmegaSpace n d) :
    @IsIrreducible (OmegaSpace n d)
      (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d)) (slOrbit F) := by
  let _ : TopologicalSpace (Fin n × Fin n → ℂ) :=
    AlgebraicGeometry.affineZariskiTopology ℂ (Fin n × Fin n)
  let _ : TopologicalSpace (OmegaSpace n d) :=
    AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d)
  exact (isIrreducible_affineZariski_specialLinearSet_all n).image (compLinearOmega F)
    (continuous_affineZariski_compLinearOmega F).continuousOn

/-- For `1 ≤ n` and `F ∈ XVar n d`, the Zariski subspace topological Krull dimension of `slOrbit F`
is `n ^ 2 - 1`. -/
theorem topologicalKrullDim_slOrbit {n d : ℕ} (hn : 1 ≤ n) {F : OmegaSpace n d}
    (hF : F ∈ XVar n d) :
    @topologicalKrullDim {G // G ∈ slOrbit F}
      (@instTopologicalSpaceSubtype _ _
        (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d))) =
      ((n ^ 2 - 1 : ℕ) : WithBot ℕ∞) := by
  let _ : TopologicalSpace (Fin n × Fin n → ℂ) :=
    AlgebraicGeometry.affineZariskiTopology ℂ (Fin n × Fin n)
  let _ : TopologicalSpace (OmegaSpace n d) :=
    AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d)
  rw [← (slOrbitHomeomorph hF).isHomeomorph.topologicalKrullDim_eq]
  exact AlgebraicGeometry.topologicalKrullDim_specialLinearSet ℂ hn

/-! ### 2. Irreducible-component avoidance, orbit containment, and dimension lower bound -/

/-- Every Zariski irreducible component `Y` of `XVar n d` contains a point `F ∈ Y` that does not
belong to any other Zariski irreducible component `Z ≠ Y` of `XVar n d`. -/
theorem exists_mem_not_mem_other_component {n d : ℕ} {Y : Set (OmegaSpace n d)}
    (hY : Y ∈ AlgebraicGeometry.affineZariskiIrreducibleComponents (XVar n d)) :
    ∃ F ∈ Y, ∀ Z ∈ AlgebraicGeometry.affineZariskiIrreducibleComponents (XVar n d),
      Z ≠ Y → F ∉ Z := by
  let _ : TopologicalSpace (OmegaSpace n d) :=
    AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d)
  have hcomp_eq :=
    AlgebraicGeometry.affineZariskiIrreducibleComponents_eq_image_irreducibleComponents (XVar n d)
  obtain ⟨A, hA, hAY⟩ : ∃ A ∈ irreducibleComponents (XVar n d), Subtype.val '' A = Y := by
    rwa [hcomp_eq] at hY
  let S : Set (Set (XVar n d)) := irreducibleComponents (XVar n d) \ {A}
  have hS_fin : S.Finite := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.sdiff
  have hnot_sub : ¬ (A ⊆ ⋃₀ S) := fun hsub ↦
    (mem_of_subset_sUnion_irreducibleComponents A hA S hS_fin Set.sdiff_subset hsub).2 rfl
  obtain ⟨x, hxA, hxS⟩ := Set.not_subset.mp hnot_sub
  refine ⟨x.1, hAY ▸ ⟨x, hxA, rfl⟩, fun Z hZ hZY hFZ ↦ hxS ?_⟩
  obtain ⟨B, hB, hBZ⟩ : ∃ B ∈ irreducibleComponents (XVar n d), Subtype.val '' B = Z := by
    rwa [hcomp_eq] at hZ
  have hBA : B ≠ A := fun heq ↦ hZY (hBZ.symm.trans (heq ▸ hAY))
  obtain ⟨y, hyB, hyx⟩ := hBZ ▸ hFZ
  exact ⟨B, ⟨hB, hBA⟩, (Subtype.val_injective hyx) ▸ hyB⟩

/-- If `Y` is a Zariski irreducible component of `XVar n d` and `F ∈ Y` belongs to no other
irreducible component `Z ≠ Y` of `XVar n d`, then `slOrbit F ⊆ Y`. -/
theorem slOrbit_subset_component_of_not_mem_other {n d : ℕ} {Y : Set (OmegaSpace n d)}
    (hY : Y ∈ AlgebraicGeometry.affineZariskiIrreducibleComponents (XVar n d))
    {F : OmegaSpace n d} (hFY : F ∈ Y)
    (hnot : ∀ Z ∈ AlgebraicGeometry.affineZariskiIrreducibleComponents (XVar n d),
      Z ≠ Y → F ∉ Z) :
    slOrbit F ⊆ Y := by
  let _ : TopologicalSpace (Fin n × Fin n → ℂ) :=
    AlgebraicGeometry.affineZariskiTopology ℂ (Fin n × Fin n)
  let _ : TopologicalSpace (OmegaSpace n d) :=
    AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d)
  have hFX : F ∈ XVar n d :=
    (AlgebraicGeometry.mem_affineZariskiIrreducibleComponents_iff.mp hY).1.1 hFY
  let orbMap : {M // M ∈ AlgebraicGeometry.specialLinearSet ℂ n} → XVar n d :=
    fun M ↦ ⟨compLinearOmega F M.1, compLinearOmega_mem_XVar hFX M.2⟩
  have horb_cont : Continuous orbMap :=
    ((continuous_affineZariski_compLinearOmega F).comp continuous_subtype_val).subtype_mk _
  have hirr_SL_sub :
      IsIrreducible (Set.univ : Set {M // M ∈ AlgebraicGeometry.specialLinearSet ℂ n}) :=
    let _ : IrreducibleSpace {M // M ∈ AlgebraicGeometry.specialLinearSet ℂ n} :=
      Subtype.irreducibleSpace (isIrreducible_affineZariski_specialLinearSet_all n)
    IrreducibleSpace.isIrreducible_univ _
  have hirr_sub : IsIrreducible (orbMap '' Set.univ) :=
    hirr_SL_sub.image orbMap horb_cont.continuousOn
  obtain ⟨A, hA, hsubA⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible (orbMap '' Set.univ) hirr_sub
  let Z : Set (OmegaSpace n d) := Subtype.val '' A
  have hZ : Z ∈ AlgebraicGeometry.affineZariskiIrreducibleComponents (XVar n d) := by
    rw [AlgebraicGeometry.affineZariskiIrreducibleComponents_eq_image_irreducibleComponents]
    exact ⟨A, hA, rfl⟩
  have horb_Z : slOrbit F ⊆ Z := by
    rintro _ ⟨M, hM, rfl⟩
    exact ⟨orbMap ⟨M, hM⟩, hsubA ⟨⟨M, hM⟩, Set.mem_univ _, rfl⟩, rfl⟩
  have hZY : Z = Y := by
    by_contra hne
    exact hnot Z hZ hne (horb_Z (self_mem_slOrbit F))
  exact hZY ▸ horb_Z

/-- For `1 ≤ n`, every Zariski irreducible component `Y` of `XVar n d` has Zariski subspace
topological Krull dimension at least `n ^ 2 - 1`. -/
theorem le_topologicalKrullDim_of_mem_irreducibleComponents_XVar {n d : ℕ} (hn : 1 ≤ n)
    {Y : Set (OmegaSpace n d)}
    (hY : Y ∈ AlgebraicGeometry.affineZariskiIrreducibleComponents (XVar n d)) :
    ((n ^ 2 - 1 : ℕ) : WithBot ℕ∞) ≤
      @topologicalKrullDim {G // G ∈ Y}
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d))) := by
  let _ : TopologicalSpace (OmegaSpace n d) :=
    AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d)
  obtain ⟨F, hFY, hnot⟩ := exists_mem_not_mem_other_component hY
  have hFX : F ∈ XVar n d :=
    (AlgebraicGeometry.mem_affineZariskiIrreducibleComponents_iff.mp hY).1.1 hFY
  rw [← topologicalKrullDim_slOrbit hn hFX]
  have hsub : slOrbit F ⊆ Y := slOrbit_subset_component_of_not_mem_other hY hFY hnot
  let ι : {G // G ∈ slOrbit F} → {G // G ∈ Y} := fun x ↦ ⟨x.1, hsub x.2⟩
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  let f : IrreducibleCloseds {G // G ∈ slOrbit F} → IrreducibleCloseds {G // G ∈ Y} :=
    fun Z ↦ ⟨closure (ι '' (Z : Set {G // G ∈ slOrbit F})),
      (Z.isIrreducible.image ι hι.continuousOn).closure, isClosed_closure⟩
  have hf : StrictMono f := by
    refine strictMono_of_le_iff_le fun Z₁ Z₂ ↦ ⟨fun hle ↦ closure_mono (Set.image_mono hle),
      fun hle x hx ↦ ?_⟩
    obtain ⟨K, hK, hZK⟩ := isClosed_induced_iff.mp Z₂.isClosed
    have hsub_cl : closure (ι '' (Z₂ : Set {G // G ∈ slOrbit F})) ⊆ Subtype.val ⁻¹' K :=
      closure_minimal (by rintro _ ⟨y, hy, rfl⟩; rw [← hZK] at hy; exact hy)
        (hK.preimage continuous_subtype_val)
    have hx_cl : ι x ∈ closure (ι '' (Z₂ : Set {G // G ∈ slOrbit F})) :=
      hle (subset_closure ⟨x, hx, rfl⟩)
    change x ∈ (Z₂ : Set {G // G ∈ slOrbit F})
    rw [← hZK]
    exact hsub_cl hx_cl
  rw [topologicalKrullDim, topologicalKrullDim]
  exact Order.krullDim_le_of_strictMono f hf

/-! ### 3. Bounded-degree Jacobian Conjecture bridge and intended-domain witnesses -/

/-- The inclusion `XVar n d ⊆ AVar n d` holds if and only if the bounded-degree Jacobian Conjecture
`MvPolynomial.JacobianConjectureBound ℂ n d` holds. -/
theorem XVar_subset_AVar_iff_jacobianConjectureBound (n d : ℕ) :
    XVar n d ⊆ AVar n d ↔ MvPolynomial.JacobianConjectureBound ℂ n d := by
  rw [MvPolynomial.jacobianConjectureBound_iff_det_eq_one]
  refine ⟨fun h P hdeg hdet ↦ ?_, fun h F hF ↦ ?_⟩
  · have hmem : ofPoly d P hdeg ∈ XVar n d := by
      rw [mem_XVar_iff, polyOf_ofPoly]
      exact hdet
    have hA := (mem_AVar_iff.mp (h hmem)).2
    rwa [polyOf_ofPoly] at hA
  · exact mem_AVar_iff.mpr
      ⟨mem_XVar_iff.mp hF, h (polyOf F) (totalDegree_polyOf_le F) (mem_XVar_iff.mp hF)⟩

/-- If `MvPolynomial.JacobianConjectureBound ℂ 3 7` fails, then `XVar n d ⊆ AVar n d` fails for
every `n ≥ 3` and `d ≥ 7`. -/
theorem not_XVar_subset_AVar_of_not_jacobianConjectureBound_three_seven {n d : ℕ}
    (hn : 3 ≤ n) (hd : 7 ≤ d) (h_cjc : ¬ MvPolynomial.JacobianConjectureBound ℂ 3 7) :
    ¬ (XVar n d ⊆ AVar n d) := by
  rw [XVar_subset_AVar_iff_jacobianConjectureBound]
  exact MvPolynomial.not_jacobianConjectureBound_mono hn (by decide) hd h_cjc

/-- If `MvPolynomial.JacobianConjectureBound ℂ 3 6` fails, then `XVar n d ⊆ AVar n d` fails for
every `n ≥ 3` and `d ≥ 6` (preserved `(3, 6)` specialization alongside the `arXiv:2607.20597v2`
`(3, 7)` bound). -/
theorem not_XVar_subset_AVar_of_not_jacobianConjectureBound_three_six {n d : ℕ}
    (hn : 3 ≤ n) (hd : 6 ≤ d) (h_cjc : ¬ MvPolynomial.JacobianConjectureBound ℂ 3 6) :
    ¬ (XVar n d ⊆ AVar n d) := by
  rw [XVar_subset_AVar_iff_jacobianConjectureBound]
  exact MvPolynomial.not_jacobianConjectureBound_mono hn (by decide) hd h_cjc

/-- For `1 ≤ d`, `XVar n d` is nonempty (`idOmega n d hd ∈ XVar n d`), so its set of Zariski
irreducible components is nonempty. -/
theorem nonempty_irreducibleComponents_XVar {n d : ℕ} (hd : 1 ≤ d) :
    (AlgebraicGeometry.affineZariskiIrreducibleComponents (XVar n d)).Nonempty := by
  let _ : TopologicalSpace (OmegaSpace n d) :=
    AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d)
  let x₀ : XVar n d := ⟨idOmega n d hd, idOmega_mem_XVar n d hd⟩
  rw [AlgebraicGeometry.affineZariskiIrreducibleComponents_eq_image_irreducibleComponents]
  exact ⟨Subtype.val '' irreducibleComponent x₀, irreducibleComponent x₀,
    irreducibleComponent_mem_irreducibleComponents x₀, rfl⟩

/-- At degree bound `d = 1`, every Jacobian-one affine-linear map over `ℂ` is a polynomial
automorphism, so `XVar n 1 = AVar n 1`. -/
theorem XVar_one_eq_AVar_one (n : ℕ) : XVar n 1 = AVar n 1 := by
  refine Set.Subset.antisymm ?_ (AVar_subset_XVar n 1)
  rw [XVar_subset_AVar_iff_jacobianConjectureBound]
  exact MvPolynomial.jacobianConjectureBound_of_le_one n le_rfl

private lemma isPrime_span_rename_inr_detPoly_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (Ideal.span {(MvPolynomial.rename (Sum.inr : Fin n × Fin n → Fin n ⊕ (Fin n × Fin n))
      (Matrix.detPoly ℂ n - 1))}).IsPrime := by
  let d₀ : MvPolynomial (Fin n × Fin n) ℂ := Matrix.detPoly ℂ n - 1
  let P₀ : Ideal (MvPolynomial (Fin n × Fin n) ℂ) := Ideal.span {d₀}
  have hd₀_prime : Prime d₀ := Matrix.prime_detPoly_sub_one hn
  have hP₀ : P₀.IsPrime := (Ideal.span_singleton_prime hd₀_prime.ne_zero).mpr hd₀_prime
  let _ : IsDomain (MvPolynomial (Fin n × Fin n) ℂ ⧸ P₀) :=
    (Ideal.Quotient.isDomain_iff_prime P₀).mpr hP₀
  let mapP₀ : Ideal (MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) ℂ)) :=
    Ideal.map MvPolynomial.C P₀
  have hdom_quot :
      IsDomain (MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) ℂ) ⧸ mapP₀) :=
    (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := Fin n) P₀).symm.toMulEquiv.isDomain
      (MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) ℂ ⧸ P₀))
  have hmapP₀_prime : mapP₀.IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime mapP₀).mp hdom_quot
  let e := MvPolynomial.sumAlgEquiv ℂ (Fin n) (Fin n × Fin n)
  have hcomap_prime : (Ideal.comap e.toRingHom mapP₀).IsPrime :=
    Ideal.IsPrime.comap e.toRingHom
  have he_inr : e (MvPolynomial.rename Sum.inr d₀) = MvPolynomial.C d₀ := by
    have hcomp := DFunLike.congr_fun
      (MvPolynomial.sumAlgEquiv_comp_rename_inr (R := ℂ) (S₁ := Fin n) (S₂ := Fin n × Fin n)) d₀
    simpa [IsScalarTower.toAlgHom_apply, MvPolynomial.algebraMap_eq] using hcomp
  have hcomap_eq :
      Ideal.comap e.toRingHom mapP₀ =
        Ideal.span {(MvPolynomial.rename Sum.inr d₀)} := by
    have hmap_span : mapP₀ = Ideal.span {MvPolynomial.C d₀} := by
      simp [mapP₀, P₀, Ideal.map_span]
    rw [hmap_span, ← he_inr]
    ext f
    rw [Ideal.mem_comap, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    exact map_dvd_iff e.toRingEquiv
  rwa [hcomap_eq] at hcomap_prime

private lemma eq_single_of_finsupp_degree_eq_one {n : ℕ} {m : Fin n →₀ ℕ} (hm : m.degree = 1) :
    ∃ j : Fin n, m = Finsupp.single j 1 := by
  have hm_ne : m ≠ 0 := fun h0 ↦ by simp [h0] at hm
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hm_ne
  have hj_pos : 1 ≤ m j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
  refine ⟨j, Finsupp.ext fun k ↦ ?_⟩
  by_cases hkj : k = j
  · subst hkj
    have hle : m k ≤ m.degree := by
      rw [Finsupp.degree_apply]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
    simp only [Finsupp.single_eq_same]
    omega
  · by_cases hk : k ∈ m.support
    · have hsum_le : m j + m k ≤ m.degree := by
        rw [Finsupp.degree_apply]
        exact Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) hj hk (Ne.symm hkj)
      simp only [Finsupp.single_apply, Ne.symm hkj, ↓reduceIte]
      omega
    · simp [Finsupp.notMem_support_iff.mp hk, Ne.symm hkj]

/-- For `1 ≤ n`, the degree-`1` Jacobian-one affine-linear variety `XVar n 1` is irreducible in the
classical affine Zariski topology on `OmegaSpace n 1`. -/
theorem isIrreducible_affineZariski_XVar_one {n : ℕ} (hn : 1 ≤ n) :
    @IsIrreducible (OmegaSpace n 1)
      (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n 1)) (XVar n 1) := by
  classical
  let σ := Fin n ⊕ (Fin n × Fin n)
  let _ : TopologicalSpace (σ → ℂ) := AlgebraicGeometry.affineZariskiTopology ℂ σ
  let _ : TopologicalSpace (OmegaSpace n 1) :=
    AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n 1)
  let S : Set (σ → ℂ) := {x | x ∘ Sum.inr ∈ AlgebraicGeometry.specialLinearSet ℂ n}
  let gSL : MvPolynomial σ ℂ :=
    MvPolynomial.rename (Sum.inr : Fin n × Fin n → σ) (Matrix.detPoly ℂ n - 1)
  have hS_eq : S = MvPolynomial.zeroLocus ℂ (Ideal.span {gSL}) := by
    ext x; change x ∘ Sum.inr ∈ AlgebraicGeometry.specialLinearSet ℂ n ↔ _
    rw [AlgebraicGeometry.specialLinearSet_eq_zeroLocus, MvPolynomial.zeroLocus_span,
      MvPolynomial.zeroLocus_span]
    simp [gSL, MvPolynomial.eval_rename]
  have hS_irr : IsIrreducible S := by
    have hg_prime : (Ideal.span {gSL}).IsPrime := isPrime_span_rename_inr_detPoly_sub_one hn
    rw [hS_eq]
    exact AlgebraicGeometry.isIrreducible_affineZariski_of_zeroLocus_isPrime hg_prime
      (MvPolynomial.IsPrime.vanishingIdeal_zeroLocus _)
  let Q : BoundedPolyCoord n 1 → MvPolynomial σ ℂ := fun p ↦
    (if (0 : Fin n →₀ ℕ) = p.2.1 then MvPolynomial.X (Sum.inl p.1) else 0) +
      MvPolynomial.rename Sum.inr (compLinearCoordPoly (idOmega n 1 le_rfl) p)
  let Φ : (σ → ℂ) → OmegaSpace n 1 := fun x ↦
    constOmega 1 (x ∘ Sum.inl) + compLinearOmega (idOmega n 1 le_rfl) (x ∘ Sum.inr)
  have hΦ_poly : Φ = fun x p ↦ MvPolynomial.aeval x (Q p) := by
    funext x p
    simp only [Φ, Q, Pi.add_apply, constOmega_def, ofPoly_apply, MvPolynomial.coeff_C, map_add,
      MvPolynomial.aeval_rename, aeval_compLinearCoordPoly_apply]
    split_ifs <;> simp
  have hΦ_cont : Continuous Φ :=
    hΦ_poly ▸ AlgebraicGeometry.continuous_polynomialMap_affineZariski Q
  have hΦ_img : Φ '' S = XVar n 1 := by
    refine Set.Subset.antisymm ?_ fun F hF ↦ ?_
    · rintro _ ⟨x, hx, rfl⟩
      dsimp only [Φ]; rw [add_comm, add_constOmega_mem_XVar_iff]
      exact compLinearOmega_mem_XVar (idOmega_mem_XVar n 1 le_rfl) hx
    · let b : Fin n → ℂ := fun i ↦ (polyOf F i).coeff 0
      let M : Fin n × Fin n → ℂ := fun p ↦ TauCeti.jacobiMatrixAt (polyOf F) 0 p.1 p.2
      let x : σ → ℂ := Sum.elim b M
      have hinl : x ∘ Sum.inl = b := funext fun _ ↦ rfl
      have hinr : x ∘ Sum.inr = M := funext fun _ ↦ rfl
      have hxS : x ∈ S := by
        change x ∘ Sum.inr ∈ AlgebraicGeometry.specialLinearSet ℂ n
        rw [hinr, AlgebraicGeometry.mem_specialLinearSet_iff]
        exact det_jacobiMatrixAt_polyOf_eq_one hF 0
      refine ⟨x, hxS, ext_polyOf (funext fun i ↦ ?_)⟩
      ext m
      have hpolyΦ : polyOf (Φ x) i = MvPolynomial.C (b i) + linearPolyMap M i := by
        simp [Φ, hinl, hinr]
      rw [hpolyΦ]
      change (MvPolynomial.C (b i)).coeff m + (linearPolyMap M i).coeff m = (polyOf F i).coeff m
      rw [MvPolynomial.coeff_C, linearPolyMap_apply, MvPolynomial.coeff_sum]
      rcases lt_trichotomy m.degree 1 with hm0 | hm1 | hm_gt
      · obtain rfl : m = 0 := (Finsupp.degree_eq_zero_iff m).mp (by omega)
        simp [b]
      · obtain ⟨j₀, rfl⟩ := eq_single_of_finsupp_degree_eq_one hm1
        have h0_ne : (0 : Fin n →₀ ℕ) ≠ Finsupp.single j₀ 1 := fun h0 ↦ by
          have := congrArg Finsupp.degree h0; simp at this
        simp only [h0_ne, ↓reduceIte, zero_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        rw [Finset.sum_eq_single j₀]
        · simp [M, TauCeti.jacobiMatrixAt_apply, MvPolynomial.eval_zero,
            MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_pderiv]
        · intro j _ hj
          simp [show Finsupp.single j 1 ≠ Finsupp.single j₀ 1 from fun heq ↦
            hj (Finsupp.single_left_injective one_ne_zero heq)]
        · intro hj₀; exact (hj₀ (Finset.mem_univ j₀)).elim
      · have h0_ne : (0 : Fin n →₀ ℕ) ≠ m := fun h0 ↦ by subst h0; simp at hm_gt
        have hlin0 : (∑ j : Fin n,
            (MvPolynomial.C (M (i, j)) * MvPolynomial.X j).coeff m) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            have hne : Finsupp.single j 1 ≠ m := by rintro rfl; simp at hm_gt
            simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne]
        simp only [h0_ne, ↓reduceIte, zero_add, hlin0, coeff_polyOf_of_gt i hm_gt]
  exact hΦ_img ▸ hS_irr.image Φ hΦ_cont.continuousOn

/-- For `2 ≤ n` and `2 ≤ d`, `AVar n d` contains a genuine nonlinear quadratic elementary shear
`(x_0 + x_1 ^ 2, x_1, …, x_{n - 1})` whose `0`-th coordinate has exact total degree `2`. -/
theorem exists_quadratic_shear_mem_AVar {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) :
    ∃ F ∈ AVar n d, (polyOf F ⟨0, by omega⟩).totalDegree = 2 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₀, i₁] at this
  let P : Fin n → MvPolynomial (Fin n) ℂ := fun i ↦
    if i = i₀ then MvPolynomial.X i₀ + MvPolynomial.X i₁ ^ 2 else MvPolynomial.X i
  let Q : Fin n → MvPolynomial (Fin n) ℂ := fun i ↦
    if i = i₀ then MvPolynomial.X i₀ - MvPolynomial.X i₁ ^ 2 else MvPolynomial.X i
  have hsq_eq : (MvPolynomial.X i₁ ^ 2 : MvPolynomial (Fin n) ℂ) =
      MvPolynomial.monomial (Finsupp.single i₁ 2) 1 := by
    rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, ← Finsupp.single_add]
  have hdeg_i₀ : (P i₀).totalDegree = 2 := by
    simp only [P, ↓reduceIte]
    refine le_antisymm ((MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_X i₀).le.trans (by decide))
      (by rw [hsq_eq, MvPolynomial.totalDegree_monomial _ one_ne_zero]; simp))) ?_
    have hcoeff : (MvPolynomial.X i₀ + MvPolynomial.X i₁ ^ 2 :
        MvPolynomial (Fin n) ℂ).coeff (Finsupp.single i₁ 2) ≠ 0 := by
      change (MvPolynomial.X i₀ : MvPolynomial (Fin n) ℂ).coeff (Finsupp.single i₁ 2) +
          (MvPolynomial.X i₁ ^ 2 : MvPolynomial (Fin n) ℂ).coeff (Finsupp.single i₁ 2) ≠ 0
      have hne : Finsupp.single i₀ 1 ≠ Finsupp.single i₁ 2 := fun heq ↦ by
        have := congrArg Finsupp.degree heq; simp at this
      rw [MvPolynomial.coeff_X, hsq_eq, MvPolynomial.coeff_monomial]; simp [hne]
    simpa [Finsupp.degree_single] using
      MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff)
  have hdeg_le : ∀ i : Fin n, (P i).totalDegree ≤ d := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; exact hdeg_i₀.le.trans hd
    · simp only [P, hi, ↓reduceIte]; exact (MvPolynomial.totalDegree_X i).le.trans (by omega)
  have hinv : MvPolynomial.HasPolyInverse P := by
    rw [MvPolynomial.hasPolyInverse_def]
    refine ⟨Q, (MvPolynomial.isPolyInverse_def P Q).mpr ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩⟩
    · rw [MvPolynomial.compPoly_apply]; by_cases hi : i = i₀
      · subst hi; simp [P, Q, hi₀₁.symm]
      · simp [P, Q, hi]
    · rw [MvPolynomial.compPoly_apply]; by_cases hi : i = i₀
      · subst hi; simp [P, Q, hi₀₁.symm]
      · simp [P, Q, hi]
  have hjac_eq : MvPolynomial.jacobianMatrix P =
      Matrix.transvection i₀ i₁ (2 * MvPolynomial.X i₁) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [MvPolynomial.jacobianMatrix_apply, Matrix.transvection, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply]
    by_cases hi : i = i₀
    · subst hi; simp only [P, ↓reduceIte, map_add, Derivation.leibniz_pow, smul_eq_mul]
      by_cases hj₀ : j = i₀
      · subst hj₀; simp [MvPolynomial.pderiv_X_of_ne hi₀₁.symm, hi₀₁.symm]
      · by_cases hj₁ : j = i₁
        · subst hj₁; simp [MvPolynomial.pderiv_X_of_ne hi₀₁, hi₀₁]
        · simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hj₀),
            MvPolynomial.pderiv_X_of_ne (Ne.symm hj₁), Ne.symm hj₀, Ne.symm hj₁]
    · simp only [P, hi, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp [Ne.symm hi]
      · simp [MvPolynomial.pderiv_X_of_ne hij, hij, Ne.symm hi]
  have hdet : (MvPolynomial.jacobianMatrix P).det = 1 :=
    hjac_eq ▸ Matrix.det_transvection_of_ne i₀ i₁ hi₀₁ _
  exact ⟨ofPoly d P hdeg_le, by rw [mem_AVar_iff, polyOf_ofPoly]; exact ⟨hdet, hinv⟩,
    by rw [polyOf_ofPoly]; exact hdeg_i₀⟩

end Papers.arxiv_2607_20597
