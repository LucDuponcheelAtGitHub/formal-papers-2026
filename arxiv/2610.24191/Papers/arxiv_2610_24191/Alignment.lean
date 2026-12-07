module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dustin G. Mixon, Tom Needham, Nathan
   Willey, "Certifiably Correct Fréchet Means in Orbit Spaces", arXiv:2610.24191 (v2),
   https://arxiv.org/abs/2610.24191. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.WeylChamber.RootSystem
public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Papers.arxiv_2610_24191.Basic

import PaperLib.Analysis.PDE.WeylChamber.ChamberSeparation
import Mathlib.Algebra.Order.Monovary
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Cone Identification of Sign-Invariant Space, Aligned Sets, and Maximally Aligned Cones

This file formalizes the cone-over-projective-space identification of sign-invariant orbit spaces
and the geometric theory of aligned and maximally aligned sets from Mixon, Needham, and Willey,
*Certifiably Correct Fréchet Means in Orbit Spaces* (`arXiv:2610.24191v2`), under standard Lean
axioms.

## Main declarations

* `signOrbitSpaceEquivConeRP`, `orbitNorm_signOrbitSpaceEquivConeRP_symm`,
  `orbitNorm_eq_coneRadius`:
  bijection between $V / \{\pm I\}$ and `Option (Projectivization ℝ V × ℝ_{>0})` over
  $\mathbb{P}_{\mathbb{R}}(V)$, compatible with the radial quotient norm `orbitNorm`.
* `IsAligned`, `IsAlignedFamily`, `isAligned_iff_isometry_domRestrict`,
  `isAligned_iff_forall_norm_le`, `isAligned_iff_forall_inner_sub_nonneg`,
  `isAligned_signGroup_iff`: aligned subsets and families and their isometric, norm, and
  inner-product characterizations.
* `IsMaximallyAligned`, `IsMaximallyAligned.toPointedCone`, `IsMaximallyAligned.toProperCone`,
  `isMaximallyAligned_signGroup_iff_selfDual`: maximally aligned sets as closed convex cones and
  self-duality under sign invariance.
* `coordPermGroup`, `inner_euclideanSpace_eq_sum`, `isAligned_pair_coordPermGroup_iff_comonotone`,
  `isAligned_pair_coordPermGroup_iff_exists_perm_monotone`, `monotoneWeylChamber`,
  `isMaximallyAligned_monotoneWeylChamber`, `isMaximallyAligned_closure_weylChamber`,
  `isMaximallyAligned_closure_weylChamber_of_reflectionGroup`:
  coordinate-permutation alignment, comonotonicity, and reflection Weyl chambers.
* `so2Subgroup`, `sectorCone`, `isMaximallyAligned_so2Subgroup_iff_exists_sectorCone`:
  classification of maximally aligned sets for finite cyclic subgroups of $SO(2)$ as closed sector
  cones of angular width $\pi / k$.
* `nonnegOctant3`, `iceCreamCone3`, `isMaximallyAligned_signGroup_nonnegOctant3`,
  `isMaximallyAligned_signGroup_iceCreamCone3`,
  `not_exists_linearIsometryEquiv_nonnegOctant3_eq_iceCreamCone3`: non-isometric maximally aligned
  cones in $\mathbb{R}^3$ under sign invariance.

## Source correspondence

* `ex:pm` (`Introduction.tex:48-53`): `signOrbitSpaceEquivConeRP` and `orbitNorm_eq_coneRadius`.
* Alignment definitions and inner-product characterization (`Alignment.tex:11-20, 53-56`):
  `IsAligned`, `IsAlignedFamily`, `IsMaximallyAligned`, `isAligned_iff_isometry_domRestrict`,
  `isAligned_iff_forall_norm_le`, `isAligned_iff_forall_inner_sub_nonneg`, and
  `isAligned_signGroup_iff`.
* Closed convex cone proposition (`Alignment.tex:47-60`):
  `IsMaximallyAligned.eq_closure_pointedCone_span`,
  `IsMaximallyAligned.isClosed_and_convex_and_smul_mem`, and `IsMaximallyAligned.toProperCone`.
* `ex:perm_alignment` and `ex:reflection` (`Alignment.tex:22-28`):
  `isAligned_pair_coordPermGroup_iff_comonotone`,
  `isAligned_pair_coordPermGroup_iff_exists_perm_monotone`,
  `isMaximallyAligned_monotoneWeylChamber`, `isMaximallyAligned_closure_weylChamber`,
  `isMaximallyAligned_closure_weylChamber_of_reflectionGroup`, and
  `isMaximallyAligned_closure_weylChamber_witness`.
* `ex:rotation` (`Alignment.tex:30-33`): `isMaximallyAligned_so2Subgroup_iff_exists_sectorCone`.
* `ex.two cones` and `fig:aligned_sets` (`Alignment.tex:35-43, 62-173`):
  `isMaximallyAligned_signGroup_nonnegOctant3`, `isMaximallyAligned_signGroup_iceCreamCone3`,
  `mem_nonnegOctant3_section_iff`, `mem_iceCreamCone3_section_iff`, and
  `not_exists_linearIsometryEquiv_nonnegOctant3_eq_iceCreamCone3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_24191

open scoped Matrix Topology InnerProductSpace

/-! ## Sign-Invariant Orbit Space as a Cone over Real Projective Space -/

section SignConeRP

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private noncomputable def signToConeRP (x : V) :
    Option (Projectivization ℝ V × {r : ℝ // 0 < r}) := by
  classical
  exact if hx : x = 0 then none else some (Projectivization.mk ℝ x hx, ⟨‖x‖, norm_pos_iff.mpr hx⟩)

private theorem signToConeRP_smul (g : signGroup V) (x : V) :
    signToConeRP ((g : V ≃ₗᵢ[ℝ] V) x) = signToConeRP x := by
  rcases (mem_signGroup_iff (V := V)).mp g.2 with hg | hg
  · simp [hg]
  · rw [show (g : V ≃ₗᵢ[ℝ] V) x = -x from by simp [hg]]
    dsimp only [signToConeRP]
    split_ifs with hnx hx hx
    · rfl
    · exact False.elim (hx (neg_eq_zero.mp hnx))
    · exact False.elim (hnx (neg_eq_zero.mpr hx))
    · simp only [norm_neg, Option.some.injEq, Prod.mk.injEq, and_true]
      exact (Projectivization.mk_eq_mk_iff ℝ (-x) x hnx hx).mpr
        ⟨Units.mk0 (-1) (by norm_num), by simp [Units.smul_def]⟩

private noncomputable def coneRPToSign :
    Option (Projectivization ℝ V × {r : ℝ // 0 < r}) → OrbitSpace (signGroup V) V
  | none => orbitMk (signGroup V) 0
  | some (ℓ, r) => orbitMk (signGroup V) (r.1 • ‖ℓ.rep‖⁻¹ • ℓ.rep)

private theorem norm_coneRPRep (ℓ : Projectivization ℝ V) (r : {r : ℝ // 0 < r}) :
    ‖r.1 • ‖ℓ.rep‖⁻¹ • ℓ.rep‖ = r.1 := by
  have hnorm : ‖ℓ.rep‖ ≠ 0 := norm_ne_zero_iff.mpr ℓ.rep_ne_zero
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos r.2,
    abs_inv, abs_norm, inv_mul_cancel₀ hnorm, mul_one]

private theorem coneRPToSign_signToConeRP (x : V) :
    coneRPToSign (signToConeRP x) = orbitMk (signGroup V) x := by
  dsimp only [signToConeRP]
  split_ifs with hx
  · simp [hx, coneRPToSign]
  · dsimp only [coneRPToSign]
    let ℓ : Projectivization ℝ V := Projectivization.mk ℝ x hx
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ x hx
    have hrep : ℓ.rep = (a : ℝ) • x := by simpa [Units.smul_def] using ha.symm
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hna : |(a : ℝ)| ≠ 0 := abs_ne_zero.mpr a.ne_zero
    have hvec : ‖x‖ • ‖ℓ.rep‖⁻¹ • ℓ.rep = ((a : ℝ) / |(a : ℝ)|) • x := by
      rw [hrep, norm_smul, Real.norm_eq_abs, smul_smul, smul_smul]
      congr 1
      field_simp [hnx, hna]
    rw [hvec, orbitMk_eq_orbitMk_iff]
    rcases lt_trichotomy (a : ℝ) 0 with hlt | heq | hgt
    · refine ⟨⟨LinearIsometryEquiv.neg ℝ, (mem_signGroup_iff (V := V)).mpr (Or.inr rfl)⟩, ?_⟩
      rw [abs_of_neg hlt, div_neg, div_self a.ne_zero, neg_one_smul]
      rfl
    · exact False.elim (a.ne_zero heq)
    · refine ⟨1, ?_⟩
      rw [abs_of_pos hgt, div_self a.ne_zero, one_smul]
      rfl

private theorem signToConeRP_coneRPToSign
    (p : Option (Projectivization ℝ V × {r : ℝ // 0 < r})) :
    orbitLift (signGroup V) signToConeRP signToConeRP_smul (coneRPToSign p) = p := by
  cases p with
  | none =>
    simp only [coneRPToSign, orbitLift_orbitMk, signToConeRP]
    split_ifs with h
    · rfl
    · simp at h
  | some lr =>
    rcases lr with ⟨ℓ, r⟩
    simp only [coneRPToSign, orbitLift_orbitMk]
    have hnorm_eq : ‖r.1 • ‖ℓ.rep‖⁻¹ • ℓ.rep‖ = r.1 := norm_coneRPRep ℓ r
    have hv : r.1 • ‖ℓ.rep‖⁻¹ • ℓ.rep ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hnorm_eq; exact r.2.ne' hnorm_eq.symm
    dsimp only [signToConeRP]
    split_ifs with h0
    · exact False.elim (hv h0)
    · simp only [Option.some.injEq, Prod.mk.injEq]
      refine ⟨?_, Subtype.ext hnorm_eq⟩
      calc Projectivization.mk ℝ (r.1 • ‖ℓ.rep‖⁻¹ • ℓ.rep) h0
          = Projectivization.mk ℝ ℓ.rep ℓ.rep_ne_zero := by
            rw [Projectivization.mk_eq_mk_iff]
            have ht : r.1 * ‖ℓ.rep‖⁻¹ ≠ 0 :=
              mul_ne_zero r.2.ne' (inv_ne_zero (norm_ne_zero_iff.mpr ℓ.rep_ne_zero))
            exact ⟨Units.mk0 (r.1 * ‖ℓ.rep‖⁻¹) ht, by simp [Units.smul_def, smul_smul]⟩
        _ = ℓ := ℓ.mk_rep

end SignConeRP

section SignConeRPMain

/-- Explicit identification of the sign-invariant orbit space $V / \{\pm I\}$ with the cone over
the real projective space $\mathbb{P}_{\mathbb{R}}(V)$, sending $[0]$ to the apex `none` and $[x]$
($x \neq 0$) to `some (Projectivization.mk ℝ x hx, ⟨‖x‖, _⟩)`. -/
noncomputable def signOrbitSpaceEquivConeRP (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] :
    OrbitSpace (signGroup V) V ≃ Option (Projectivization ℝ V × {r : ℝ // 0 < r}) where
  toFun := orbitLift (signGroup V) signToConeRP signToConeRP_smul
  invFun := coneRPToSign
  left_inv q := by
    obtain ⟨x, rfl⟩ := orbitMk_surjective (signGroup V) q
    rw [orbitLift_orbitMk]
    exact coneRPToSign_signToConeRP x
  right_inv := signToConeRP_coneRPToSign

@[simp, grind =]
theorem signOrbitSpaceEquivConeRP_orbitMk_zero (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] :
    signOrbitSpaceEquivConeRP V (orbitMk (signGroup V) 0) = none := by
  change orbitLift (signGroup V) signToConeRP signToConeRP_smul (orbitMk (signGroup V) 0) = none
  rw [orbitLift_orbitMk]
  dsimp only [signToConeRP]
  split_ifs with h
  · rfl
  · exact False.elim (h rfl)

@[simp, grind =]
theorem signOrbitSpaceEquivConeRP_orbitMk_of_ne_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {x : V} (hx : x ≠ 0) :
    signOrbitSpaceEquivConeRP V (orbitMk (signGroup V) x) =
      some (Projectivization.mk ℝ x hx, ⟨‖x‖, norm_pos_iff.mpr hx⟩) := by
  change orbitLift (signGroup V) signToConeRP signToConeRP_smul (orbitMk (signGroup V) x) = _
  rw [orbitLift_orbitMk]
  dsimp only [signToConeRP]
  split_ifs with h
  · exact False.elim (hx h)
  · rfl

@[simp, grind =]
theorem signOrbitSpaceEquivConeRP_symm_none (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] :
    (signOrbitSpaceEquivConeRP V).symm none = orbitMk (signGroup V) 0 := by
  dsimp only [signOrbitSpaceEquivConeRP, Equiv.coe_fn_symm_mk, coneRPToSign]

@[simp, grind =]
theorem signOrbitSpaceEquivConeRP_symm_some {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (ℓ : Projectivization ℝ V) (r : {r : ℝ // 0 < r}) :
    (signOrbitSpaceEquivConeRP V).symm (some (ℓ, r)) =
      orbitMk (signGroup V) (r.1 • ‖ℓ.rep‖⁻¹ • ℓ.rep) := by
  dsimp only [signOrbitSpaceEquivConeRP, Equiv.coe_fn_symm_mk, coneRPToSign]

/-- Radial norm compatibility on the inverse cone parameterization of $V / \{\pm I\}$. -/
@[simp]
theorem orbitNorm_signOrbitSpaceEquivConeRP_symm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (p : Option (Projectivization ℝ V × {r : ℝ // 0 < r})) :
    orbitNorm (signGroup V) ((signOrbitSpaceEquivConeRP V).symm p) =
      Option.elim p 0 (fun lr ↦ lr.2.1) := by
  cases p with
  | none => simp
  | some lr =>
    rcases lr with ⟨ℓ, r⟩
    simp [norm_coneRPRep]

/-- Radial norm compatibility on $V / \{\pm I\}$: the quotient norm `orbitNorm (signGroup V)`
coincides with the radial coordinate on the cone over $\mathbb{P}_{\mathbb{R}}(V)$ (and vanishes at
the apex `none`). -/
theorem orbitNorm_eq_coneRadius {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (q : OrbitSpace (signGroup V) V) :
    orbitNorm (signGroup V) q =
      Option.elim (signOrbitSpaceEquivConeRP V q) 0 (fun lr ↦ lr.2.1) := by
  have h := orbitNorm_signOrbitSpaceEquivConeRP_symm (V := V) (signOrbitSpaceEquivConeRP V q)
  rwa [(signOrbitSpaceEquivConeRP V).symm_apply_apply q] at h

end SignConeRPMain

/-! ## Aligned Sets and Characterizations -/

section AlignedDefs

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A subset $S \subseteq V$ is aligned with respect to $G \le O(V)$ if the orbital distance
equals the Euclidean distance for all $x, y \in S$. -/
def IsAligned (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (S : Set V) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → orbitDist G x y = ‖x - y‖

theorem isAligned_def (G : Subgroup (V ≃ₗᵢ[ℝ] V)) :
    IsAligned G (V := V) = fun S ↦ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → orbitDist G x y = ‖x - y‖ := by
  rfl

@[simp, grind =]
theorem isAligned_iff (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (S : Set V) :
    IsAligned G S ↔ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → orbitDist G x y = ‖x - y‖ := by rfl

/-- An indexed family $x : \iota \to V$ is aligned with respect to $G \le O(V)$ if its range is an
aligned set. -/
def IsAlignedFamily (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {ι : Type*} (x : ι → V) : Prop :=
  IsAligned G (Set.range x)

theorem isAlignedFamily_def (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {ι : Type*} :
    IsAlignedFamily G (V := V) (ι := ι) = fun x ↦ IsAligned G (Set.range x) := by rfl

theorem isAlignedFamily_iff_isAligned_range (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {ι : Type*} (x : ι → V) :
    IsAlignedFamily G x ↔ IsAligned G (Set.range x) := by rfl

@[simp, grind =]
theorem isAlignedFamily_iff (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {ι : Type*} (x : ι → V) :
    IsAlignedFamily G x ↔ ∀ i j : ι, orbitDist G (x i) (x j) = ‖x i - x j‖ := by
  simp [IsAlignedFamily]

theorem IsAligned.mono {G : Subgroup (V ≃ₗᵢ[ℝ] V)} {S T : Set V} (hT : IsAligned G T)
    (hST : S ⊆ T) : IsAligned G S := fun _ hx _ hy ↦ hT (hST hx) (hST hy)

theorem isAligned_empty (G : Subgroup (V ≃ₗᵢ[ℝ] V)) : IsAligned G (∅ : Set V) := by simp

theorem isAligned_singleton (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (x : V) :
    IsAligned G ({x} : Set V) := by simp

/-- Two points $x, y \in V$ form an aligned pair $\{x, y\}$ if and only if
`orbitDist G x y = ‖x - y‖`. -/
theorem isAligned_pair_iff (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (x y : V) :
    IsAligned G ({x, y} : Set V) ↔ orbitDist G x y = ‖x - y‖ := by
  rw [isAligned_iff]
  refine ⟨fun h ↦ h (Set.mem_insert x {y}) (Set.mem_insert_of_mem x rfl), ?_⟩
  rintro hxy a (rfl | rfl) b (rfl | rfl)
  · simp
  · exact hxy
  · rw [orbitDist_comm, norm_sub_rev, hxy]
  · simp

/-- A set $S \subseteq V$ is aligned if and only if the quotient map `orbitMk G` restricts to an
isometric embedding on $S$. -/
theorem isAligned_iff_isometry_domRestrict (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (S : Set V) :
    IsAligned G S ↔ Isometry (S.domRestrict (orbitMk G)) := by
  rw [isometry_iff_dist_eq, isAligned_iff]
  refine ⟨fun h ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · rw [Set.domRestrict_apply, Set.domRestrict_apply, dist_orbitMk, Subtype.dist_eq, dist_eq_norm]
    exact h hx hy
  · have hxy := h ⟨x, hx⟩ ⟨y, hy⟩
    rwa [Set.domRestrict_apply, Set.domRestrict_apply, dist_orbitMk, Subtype.dist_eq,
      dist_eq_norm] at hxy

/-- Alignment holds if and only if the identity element attains the minimum orbital distance for
all pairs in $S$. -/
theorem isAligned_iff_forall_norm_le (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (S : Set V) :
    IsAligned G S ↔ ∀ x ∈ S, ∀ y ∈ S, ∀ g : G, ‖x - y‖ ≤ ‖x - (g : V ≃ₗᵢ[ℝ] V) y‖ := by
  rw [isAligned_iff]
  refine ⟨fun h x hx y hy g ↦ h hx hy ▸ orbitDist_le_norm_sub_smul G x y g, fun h x hx y hy ↦ ?_⟩
  exact le_antisymm (orbitDist_le_norm_sub G x y)
    ((orbitDist_apply G x y).symm ▸ le_ciInf (h x hx y hy))

/-- Norm-to-inner-product equivalence for an orthogonal linear isometric equivalence. -/
theorem norm_sub_le_norm_sub_map_iff (e : V ≃ₗᵢ[ℝ] V) (x y : V) :
    ‖x - y‖ ≤ ‖x - e y‖ ↔ 0 ≤ ⟪x, y - e y⟫_ℝ := by
  have hsq : ‖x - y‖ ≤ ‖x - e y‖ ↔ ‖x - y‖ ^ 2 ≤ ‖x - e y‖ ^ 2 :=
    ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2,
      fun h ↦ by nlinarith [norm_nonneg (x - y), norm_nonneg (x - e y)]⟩
  rw [hsq, @norm_sub_sq_real V, @norm_sub_sq_real V, LinearIsometryEquiv.norm_map,
    inner_sub_right]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Orthogonal inner-product characterization of alignment: $S$ is aligned with respect to
$G \le O(V)$ if and only if $\langle x, y - g y \rangle \ge 0$ for all $x, y \in S$ and
$g \in G$. -/
theorem isAligned_iff_forall_inner_sub_nonneg (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (S : Set V) :
    IsAligned G S ↔ ∀ x ∈ S, ∀ y ∈ S, ∀ g : G, 0 ≤ ⟪x, y - (g : V ≃ₗᵢ[ℝ] V) y⟫_ℝ := by
  rw [isAligned_iff_forall_norm_le]
  exact forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ forall_congr' fun g ↦
    norm_sub_le_norm_sub_map_iff g.1 x y

/-- Pairwise orthogonal inner-product characterization of alignment. -/
theorem isAligned_pair_iff_forall_inner_sub_nonneg (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (x y : V) :
    IsAligned G ({x, y} : Set V) ↔ ∀ g : G, 0 ≤ ⟪x, y - (g : V ≃ₗᵢ[ℝ] V) y⟫_ℝ := by
  rw [isAligned_pair_iff]
  refine ⟨fun h g ↦ (norm_sub_le_norm_sub_map_iff g.1 x y).mp
      (h ▸ orbitDist_le_norm_sub_smul G x y g),
    fun h ↦ le_antisymm (orbitDist_le_norm_sub G x y) ?_⟩
  rw [orbitDist_apply]
  exact le_ciInf fun g ↦ (norm_sub_le_norm_sub_map_iff g.1 x y).mpr (h g)

/-- Under the sign-invariance subgroup $G = \{\pm I\}$, a set $S$ is aligned if and only if every
pair of vectors in $S$ has nonnegative inner product. -/
theorem isAligned_signGroup_iff (S : Set V) :
    IsAligned (signGroup V) S ↔ ∀ x ∈ S, ∀ y ∈ S, 0 ≤ ⟪x, y⟫_ℝ := by
  rw [isAligned_iff_forall_inner_sub_nonneg]
  refine ⟨fun h x hx y hy ↦ ?_, fun h x hx y hy ⟨g, hg⟩ ↦ ?_⟩
  · have hneg := h x hx y hy ⟨LinearIsometryEquiv.neg ℝ,
      (mem_signGroup_iff (V := V)).mpr (Or.inr rfl)⟩
    change 0 ≤ ⟪x, y - -y⟫_ℝ at hneg
    rw [sub_neg_eq_add, ← two_smul ℝ y, real_inner_smul_right] at hneg; linarith
  · rcases (mem_signGroup_iff (V := V)).mp hg with rfl | rfl
    · simp
    · change 0 ≤ ⟪x, y - -y⟫_ℝ
      rw [sub_neg_eq_add, ← two_smul ℝ y, real_inner_smul_right]; linarith [h x hx y hy]

theorem isAlignedFamily_signGroup_iff {ι : Type*} (x : ι → V) :
    IsAlignedFamily (signGroup V) x ↔ ∀ i j : ι, 0 ≤ ⟪x i, x j⟫_ℝ := by
  rw [isAlignedFamily_iff_isAligned_range, isAligned_signGroup_iff]
  exact ⟨fun h i j ↦ h (x i) ⟨i, rfl⟩ (x j) ⟨j, rfl⟩,
    fun h _ ⟨i, hi⟩ _ ⟨j, hj⟩ ↦ hi ▸ hj ▸ h i j⟩

theorem isAligned_pair_signGroup_iff (x y : V) :
    IsAligned (signGroup V) ({x, y} : Set V) ↔ 0 ≤ ⟪x, y⟫_ℝ := by
  rw [isAligned_signGroup_iff]
  refine ⟨fun h ↦ h x (Set.mem_insert x {y}) y (Set.mem_insert_of_mem x rfl), ?_⟩
  rintro hxy a (rfl | rfl) b (rfl | rfl)
  · exact real_inner_self_nonneg
  · exact hxy
  · rwa [real_inner_comm]
  · exact real_inner_self_nonneg

end AlignedDefs

/-! ## Maximally Aligned Sets and the Closed Convex Cone Property -/

section MaximallyAligned

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A subset $S \subseteq V$ is maximally aligned with respect to $G \le O(V)$ if it is maximal
with respect to inclusion among aligned subsets of $V$. -/
def IsMaximallyAligned (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (S : Set V) : Prop := Maximal (IsAligned G) S

theorem isMaximallyAligned_def (G : Subgroup (V ≃ₗᵢ[ℝ] V)) :
    IsMaximallyAligned G (V := V) = Maximal (IsAligned G) := by rfl

@[simp, grind =]
theorem isMaximallyAligned_iff (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (S : Set V) :
    IsMaximallyAligned G S ↔
      IsAligned G S ∧ ∀ ⦃T : Set V⦄, IsAligned G T → S ⊆ T → T ⊆ S := by rfl

/-- The conic hull (`Submodule.span (Nonneg ℝ) S`) of an aligned set remains aligned. -/
theorem IsAligned.pointedCone_span {G : Subgroup (V ≃ₗᵢ[ℝ] V)} {S : Set V}
    (hS : IsAligned G S) : IsAligned G (Submodule.span (Nonneg ℝ) S : Set V) := by
  rw [isAligned_iff_forall_inner_sub_nonneg] at hS ⊢
  have hleft : ∀ y ∈ S, ∀ g : G, ∀ x ∈ Submodule.span (Nonneg ℝ) S,
      0 ≤ ⟪x, y - (g : V ≃ₗᵢ[ℝ] V) y⟫_ℝ := fun y hy g x hx ↦
    Submodule.span_induction (fun z hz ↦ hS z hz y hy g) (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left]; linarith)
      (fun c a _ ha ↦ by
        change 0 ≤ ⟪(c : ℝ) • a, y - (g : V ≃ₗᵢ[ℝ] V) y⟫_ℝ
        rw [real_inner_smul_left]; exact mul_nonneg c.2 ha) hx
  exact fun x hx y hy g ↦
    Submodule.span_induction (fun z hz ↦ hleft z hz g x hx) (by simp)
      (fun a b _ _ ha hb ↦ by
        rw [show a + b - (g : V ≃ₗᵢ[ℝ] V) (a + b) =
          (a - (g : V ≃ₗᵢ[ℝ] V) a) + (b - (g : V ≃ₗᵢ[ℝ] V) b) by rw [map_add]; abel,
          inner_add_right]; linarith)
      (fun c a _ ha ↦ by
        change 0 ≤ ⟪x, (c : ℝ) • a - (g : V ≃ₗᵢ[ℝ] V) ((c : ℝ) • a)⟫_ℝ
        rw [map_smul, ← smul_sub, real_inner_smul_right]; exact mul_nonneg c.2 ha) hy

/-- The topological closure of an aligned set remains aligned. -/
theorem IsAligned.closure {G : Subgroup (V ≃ₗᵢ[ℝ] V)} {S : Set V}
    (hS : IsAligned G S) : IsAligned G (_root_.closure S) := by
  rw [isAligned_iff_forall_inner_sub_nonneg] at hS ⊢
  have hleft : ∀ y ∈ S, ∀ g : G, ∀ x ∈ _root_.closure S,
      0 ≤ ⟪x, y - (g : V ≃ₗᵢ[ℝ] V) y⟫_ℝ := fun y hy g _ hx ↦ by
    have hcl : IsClosed {x : V | 0 ≤ ⟪x, y - (g : V ≃ₗᵢ[ℝ] V) y⟫_ℝ} :=
      isClosed_le continuous_const (continuous_id.inner continuous_const)
    exact closure_minimal (fun z hz ↦ hS z hz y hy g) hcl hx
  intro x hx y hy g
  have hcl : IsClosed {z : V | 0 ≤ ⟪x, z - (g : V ≃ₗᵢ[ℝ] V) z⟫_ℝ} :=
    isClosed_le continuous_const
      (continuous_const.inner (continuous_id.sub (g : V ≃ₗᵢ[ℝ] V).continuous))
  exact closure_minimal (fun z hz ↦ hleft z hz g x hx) hcl hy

/-- Every maximally aligned set equals the topological closure of its conic hull. -/
theorem IsMaximallyAligned.eq_closure_pointedCone_span {G : Subgroup (V ≃ₗᵢ[ℝ] V)} {S : Set V}
    (hS : IsMaximallyAligned G S) :
    S = _root_.closure (Submodule.span (Nonneg ℝ) S : Set V) :=
  let hsub : S ⊆ _root_.closure (Submodule.span (Nonneg ℝ) S : Set V) :=
    Submodule.subset_span.trans subset_closure
  Set.Subset.antisymm hsub (hS.2 hS.1.pointedCone_span.closure hsub)

/-- Every maximally aligned set is closed. -/
theorem IsMaximallyAligned.isClosed {G : Subgroup (V ≃ₗᵢ[ℝ] V)} {S : Set V}
    (hS : IsMaximallyAligned G S) : IsClosed S :=
  hS.eq_closure_pointedCone_span ▸ isClosed_closure

/-- Every maximally aligned set is convex. -/
theorem IsMaximallyAligned.convex {G : Subgroup (V ≃ₗᵢ[ℝ] V)} {S : Set V}
    (hS : IsMaximallyAligned G S) : Convex ℝ S :=
  hS.eq_closure_pointedCone_span ▸ (PointedCone.convex (Submodule.span (Nonneg ℝ) S)).closure

/-- Every maximally aligned set contains the origin. -/
theorem IsMaximallyAligned.zero_mem {G : Subgroup (V ≃ₗᵢ[ℝ] V)} {S : Set V}
    (hS : IsMaximallyAligned G S) : (0 : V) ∈ S :=
  hS.eq_closure_pointedCone_span ▸ subset_closure (Submodule.span (Nonneg ℝ) S).zero_mem

/-- Every maximally aligned set is closed under nonnegative scalar multiplication. -/
theorem IsMaximallyAligned.smul_mem {G : Subgroup (V ≃ₗᵢ[ℝ] V)} {S : Set V}
    (hS : IsMaximallyAligned G S) {x : V} (hx : x ∈ S) {c : ℝ} (hc : 0 ≤ c) : c • x ∈ S := by
  rw [hS.eq_closure_pointedCone_span] at hx ⊢
  have hcl : IsClosed {z : V | c • z ∈ _root_.closure (Submodule.span (Nonneg ℝ) S : Set V)} :=
    isClosed_closure.preimage (continuous_const.smul continuous_id)
  exact closure_minimal
    (t := {z : V | c • z ∈ _root_.closure (Submodule.span (Nonneg ℝ) S : Set V)})
    (fun z hz ↦ subset_closure ((Submodule.span (Nonneg ℝ) S).smul_mem (⟨c, hc⟩ : Nonneg ℝ) hz))
    hcl hx

/-- Every maximally aligned set is closed under addition. -/
theorem IsMaximallyAligned.add_mem {G : Subgroup (V ≃ₗᵢ[ℝ] V)} {S : Set V}
    (hS : IsMaximallyAligned G S) {x y : V} (hx : x ∈ S) (hy : y ∈ S) : x + y ∈ S := by
  simpa [smul_smul] using hS.convex (hS.smul_mem hx (by norm_num : (0 : ℝ) ≤ 2))
    (hS.smul_mem hy (by norm_num : (0 : ℝ) ≤ 2))
    (a := (2 : ℝ)⁻¹) (b := (2 : ℝ)⁻¹) (by norm_num) (by norm_num) (by norm_num)

/-- Every maximally aligned subset with respect to $G \le O(V)$ is a closed convex cone. -/
theorem IsMaximallyAligned.isClosed_and_convex_and_smul_mem
    {G : Subgroup (V ≃ₗᵢ[ℝ] V)} {S : Set V} (hS : IsMaximallyAligned G S) :
    IsClosed S ∧ Convex ℝ S ∧ (0 : V) ∈ S ∧ ∀ x ∈ S, ∀ c : ℝ, 0 ≤ c → c • x ∈ S :=
  ⟨hS.isClosed, hS.convex, hS.zero_mem, fun _ hx _ hc ↦ hS.smul_mem hx hc⟩

/-- Bundled `PointedCone` associated with a maximally aligned set. -/
def IsMaximallyAligned.toPointedCone {G : Subgroup (V ≃ₗᵢ[ℝ] V)} {S : Set V}
    (hS : IsMaximallyAligned G S) : PointedCone ℝ V where
  carrier := S
  zero_mem' := hS.zero_mem
  add_mem' hx hy := hS.add_mem hx hy
  smul_mem' c {_} hx := hS.smul_mem hx c.2

/-- Bundled `ProperCone` (closed pointed convex cone) associated with a maximally aligned set. -/
def IsMaximallyAligned.toProperCone {G : Subgroup (V ≃ₗᵢ[ℝ] V)} {S : Set V}
    (hS : IsMaximallyAligned G S) : ProperCone ℝ V where
  toSubmodule := hS.toPointedCone
  isClosed' := hS.isClosed

@[simp]
theorem IsMaximallyAligned.coe_toProperCone {G : Subgroup (V ≃ₗᵢ[ℝ] V)} {S : Set V}
    (hS : IsMaximallyAligned G S) : (hS.toProperCone : Set V) = S := by rfl

/-- Under sign invariance $G = \{\pm I\}$, a subset $S \subseteq V$ is maximally aligned if and
only if it is self-dual: $\{y \in V \mid \forall x \in S,\, \langle x, y \rangle \ge 0\} = S$. -/
theorem isMaximallyAligned_signGroup_iff_selfDual (S : Set V) :
    IsMaximallyAligned (signGroup V) S ↔ {y : V | ∀ x ∈ S, 0 ≤ ⟪x, y⟫_ℝ} = S := by
  rw [isMaximallyAligned_iff]
  refine ⟨fun ⟨hal, hmax⟩ ↦ ?_, fun hdual ↦ ?_⟩
  · rw [isAligned_signGroup_iff] at hal
    refine Set.Subset.antisymm (fun y hy ↦ ?_) (fun y hy x hx ↦ hal x hx y hy)
    refine hmax ((isAligned_signGroup_iff _).mpr ?_) (Set.subset_insert y S) (Set.mem_insert y S)
    rintro a (rfl | ha) b (rfl | hb)
    · exact real_inner_self_nonneg
    · rw [real_inner_comm]; exact hy b hb
    · exact hy a ha
    · exact hal a ha b hb
  · refine ⟨(isAligned_signGroup_iff S).mpr fun x hx y hy ↦ ?_, fun T hT hST y hyT ↦ ?_⟩
    · rw [← hdual] at hy; exact hy x hx
    · rw [isAligned_signGroup_iff] at hT; rw [← hdual]; exact fun x hxS ↦ hT x (hST hxS) y hyT

end MaximallyAligned

/-! ## Coordinate Permutations, Comonotonicity, and Reflection Weyl Chambers -/

section PermutationsAndReflections

private theorem norm_coordPerm {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.toLp 2 (fun i : Fin d ↦ x.ofLp (σ.symm i))‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Equiv.sum_comp σ.symm fun i ↦ ‖x.ofLp i‖ ^ 2

/-- Group homomorphism from coordinate permutations `Equiv.Perm (Fin d)` to orthogonal linear
isometric equivalences on `EuclideanSpace ℝ (Fin d)` via
$(\sigma \cdot x)_i = x_{\sigma^{-1}(i)}$. -/
noncomputable def coordPermToLIE {d : ℕ} :
    Equiv.Perm (Fin d) →* (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) where
  toFun σ := LinearIsometryEquiv.ofLinearIsometry
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ x.ofLp (σ.symm i))
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, norm_map' := norm_coordPerm σ }
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ x.ofLp (σ i))
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (by ext x i; change x.ofLp (σ (σ.symm i)) = x.ofLp i; simp)
    (by ext x i; change x.ofLp (σ.symm (σ i)) = x.ofLp i; simp)
  map_one' := by ext x i; rfl
  map_mul' _ _ := by ext x i; rfl

@[simp, grind =]
theorem coordPermToLIE_apply_ofLp {d : ℕ} (σ : Equiv.Perm (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (coordPermToLIE σ x).ofLp i = x.ofLp (σ⁻¹ i) := by rfl

/-- The subgroup $S_d \le O(\mathbb{R}^d)$ of coordinate permutations on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def coordPermGroup (d : ℕ) :
    Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :=
  (coordPermToLIE (d := d)).range

theorem coordPermGroup_def (d : ℕ) : coordPermGroup d = (coordPermToLIE (d := d)).range := by rfl

@[simp, grind =]
theorem mem_coordPermGroup_iff {d : ℕ}
    {e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)} :
    e ∈ coordPermGroup d ↔ ∃ σ : Equiv.Perm (Fin d), coordPermToLIE σ = e := by rfl

instance instFiniteCoordPermGroup (d : ℕ) : Finite (coordPermGroup d) := Set.finite_range _

/-- Coordinate expansion of the real inner product on `EuclideanSpace ℝ (Fin d)`. -/
theorem inner_euclideanSpace_eq_sum {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, y⟫_ℝ = ∑ i : Fin d, x.ofLp i * y.ofLp i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]

/-- Inner product against a coordinate-permuted vector in `EuclideanSpace ℝ (Fin d)`. -/
theorem inner_coordPermToLIE {d : ℕ} (σ : Equiv.Perm (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, coordPermToLIE σ y⟫_ℝ = ∑ i : Fin d, x.ofLp i * y.ofLp (σ⁻¹ i) :=
  inner_euclideanSpace_eq_sum x (coordPermToLIE σ y)

/-- Two vectors in `EuclideanSpace ℝ (Fin d)` are aligned under $S_d$ if and only if they are
comonotone: $(x_i - x_j)(y_i - y_j) \ge 0$ for all coordinates $i, j$. -/
theorem isAligned_pair_coordPermGroup_iff_comonotone {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    IsAligned (coordPermGroup d) ({x, y} : Set (EuclideanSpace ℝ (Fin d))) ↔
      ∀ i j : Fin d, 0 ≤ (x.ofLp i - x.ofLp j) * (y.ofLp i - y.ofLp j) := by
  rw [isAligned_iff_forall_inner_sub_nonneg]
  refine ⟨fun h i j ↦ ?_, fun hcom a ha b hb ⟨e, he⟩ ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; simp
    · have hswap := h x (Set.mem_insert x {y}) y (Set.mem_insert_of_mem x rfl)
        ⟨coordPermToLIE (Equiv.swap i j), mem_coordPermGroup_iff.mpr ⟨Equiv.swap i j, rfl⟩⟩
      change 0 ≤ ⟪x, y - coordPermToLIE (Equiv.swap i j) y⟫_ℝ at hswap
      rw [inner_sub_right, inner_euclideanSpace_eq_sum, inner_coordPermToLIE, Equiv.swap_inv,
        ← Finset.sum_sub_distrib] at hswap
      have hdiff : (∑ k : Fin d, (x.ofLp k * y.ofLp k - x.ofLp k * y.ofLp (Equiv.swap i j k))) =
          (x.ofLp i - x.ofLp j) * (y.ofLp i - y.ofLp j) := by
        rw [← (Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin d))) fun k _ hk ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          rw [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2, sub_self]),
          Finset.sum_pair hij, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
      linarith
  · obtain ⟨σ, rfl⟩ := mem_coordPermGroup_iff.mp he
    have hab : Monovary a.ofLp b.ofLp := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact monovary_iff_forall_mul_nonneg.mpr fun _ _ ↦ mul_self_nonneg _
      · exact monovary_iff_forall_mul_nonneg.mpr fun i j ↦ hcom j i
      · exact monovary_iff_forall_mul_nonneg.mpr fun i j ↦ by linarith [hcom j i]
      · exact monovary_iff_forall_mul_nonneg.mpr fun _ _ ↦ mul_self_nonneg _
    change 0 ≤ ⟪a, b - coordPermToLIE σ b⟫_ℝ
    rw [inner_sub_right, inner_euclideanSpace_eq_sum, inner_coordPermToLIE]
    linarith [hab.sum_mul_comp_perm_le_sum_mul (σ := σ⁻¹)]

/-- Two vectors in `EuclideanSpace ℝ (Fin d)` are aligned under $S_d$ if and only if there exists
a common coordinate permutation sorting both in nondecreasing order. -/
theorem isAligned_pair_coordPermGroup_iff_exists_perm_monotone {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d)) :
    IsAligned (coordPermGroup d) ({x, y} : Set (EuclideanSpace ℝ (Fin d))) ↔
      ∃ σ : Equiv.Perm (Fin d), Monotone (x.ofLp ∘ σ) ∧ Monotone (y.ofLp ∘ σ) := by
  rw [isAligned_pair_coordPermGroup_iff_comonotone]
  refine ⟨fun hcom ↦ ?_, fun ⟨σ, hx, hy⟩ i j ↦ ?_⟩
  · let s : Fin d → ℝ := fun i ↦ x.ofLp i + y.ofLp i
    refine ⟨Tuple.sort s, fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩ <;>
    · have hs : s (Tuple.sort s a) ≤ s (Tuple.sort s b) := Tuple.monotone_sort s hab
      have hp := hcom (Tuple.sort s b) (Tuple.sort s a)
      dsimp only [s, Function.comp_apply] at hs ⊢
      by_contra hlt; push Not at hlt; nlinarith [hs, hp]
  · have hmv : Monovary x.ofLp y.ofLp := by
      simpa [Function.comp_assoc] using (hx.monovary hy).comp_right σ.symm
    exact (monovary_iff_forall_mul_nonneg.mp hmv) j i

/-- The closed Weyl chamber of nondecreasing vectors in `EuclideanSpace ℝ (Fin d)`. -/
def monotoneWeylChamber (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | Monotone x.ofLp}

theorem monotoneWeylChamber_def (d : ℕ) :
    monotoneWeylChamber d = {x : EuclideanSpace ℝ (Fin d) | Monotone x.ofLp} := by rfl

@[simp, grind =]
theorem mem_monotoneWeylChamber_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ monotoneWeylChamber d ↔ Monotone x.ofLp := by rfl

/-- The monotone Weyl chamber $\{x \in \mathbb{R}^d \mid x_1 \le \dots \le x_d\}$ is maximally
aligned under $S_d$. -/
theorem isMaximallyAligned_monotoneWeylChamber (d : ℕ) :
    IsMaximallyAligned (coordPermGroup d) (monotoneWeylChamber d) := by
  rw [isMaximallyAligned_iff]
  refine ⟨fun x hx y hy ↦ (isAligned_pair_iff _ _ _).mp
    ((isAligned_pair_coordPermGroup_iff_exists_perm_monotone x y).mpr ⟨Equiv.refl _, hx, hy⟩), ?_⟩
  intro T hT hWT y hyT i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_refl _
  · let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun k : Fin d ↦ (k.1 : ℝ))
    have hpair := (isAligned_pair_iff _ x₀ y).mpr (hT (hWT fun _ _ hab ↦ Nat.cast_le.mpr hab) hyT)
    have hprod := (isAligned_pair_coordPermGroup_iff_comonotone x₀ y).mp hpair j i
    nlinarith [sub_pos.mpr (Nat.cast_lt.mpr hlt : x₀.ofLp i < x₀.ofLp j)]

/-- **Example `ex:reflection` (`Alignment.tex:27-28`, root-system form)**: for any finite Euclidean
root system $R \subset V$ and regular point $x_0 \notin \bigcup_{\alpha \in R} \alpha^\perp$, the
closure of the open Weyl chamber `WeylChamber.weylChamber R x₀` is maximally aligned with respect to
the Weyl reflection group `WeylChamber.weylGroup R`. -/
theorem isMaximallyAligned_closure_weylChamber
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {R : Set V} (hR : WeylChamber.IsFiniteEuclideanRootSystem R)
    {x₀ : V} (hx₀ : x₀ ∉ WeylChamber.weylWallUnion R) :
    IsMaximallyAligned (WeylChamber.weylGroup R)
      (_root_.closure (WeylChamber.weylChamber R x₀)) := by
  have : Finite ↥(WeylChamber.weylGroup R) := hR.finite_weylGroup
  rw [isMaximallyAligned_iff]
  refine ⟨(isAligned_iff_forall_norm_le (WeylChamber.weylGroup R)
      (_root_.closure (WeylChamber.weylChamber R x₀))).mpr fun x hx y hy g ↦ ?_,
    fun T hT hCT y hyT ↦ ?_⟩
  · rw [norm_sub_rev x y, norm_sub_rev x ((g : V ≃ₗᵢ[ℝ] V) y)]
    exact WeylChamber.norm_sub_le_norm_apply_sub_of_mem_closure_weylChamber hR hx₀ hy hx g.2
  · have huniv := WeylChamber.iUnion_image_closure_weylChamber hR hx₀
    have hy_univ : y ∈ ⋃ g : WeylChamber.weylGroup R,
        (g : V ≃ₗᵢ[ℝ] V) '' _root_.closure (WeylChamber.weylChamber R x₀) := by
      rw [huniv]; trivial
    obtain ⟨g, z, hzC, rfl⟩ := by simpa only [Set.mem_iUnion, Set.mem_image] using hy_univ
    have hdist : orbitDist (WeylChamber.weylGroup R) ((g : V ≃ₗᵢ[ℝ] V) z) z = 0 := by
      apply le_antisymm _ (orbitDist_nonneg _ _ _)
      calc orbitDist (WeylChamber.weylGroup R) ((g : V ≃ₗᵢ[ℝ] V) z) z
          ≤ ‖(g : V ≃ₗᵢ[ℝ] V) z - (g : V ≃ₗᵢ[ℝ] V) z‖ :=
            orbitDist_le_norm_sub_smul (WeylChamber.weylGroup R) ((g : V ≃ₗᵢ[ℝ] V) z) z g
        _ = 0 := by rw [sub_self, norm_zero]
    have hnorm0 : ‖(g : V ≃ₗᵢ[ℝ] V) z - z‖ = 0 := (hT hyT (hCT hzC)).symm.trans hdist
    have heq : (g : V ≃ₗᵢ[ℝ] V) z = z := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    rwa [heq]

private theorem weylReflection_unit_eq_imp
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {α β : V} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1)
    (hrefl : WeylChamber.weylReflection α = WeylChamber.weylReflection β) :
    β = α ∨ β = -α := by
  have happ := DFunLike.congr_fun hrefl α
  rw [WeylChamber.weylReflection_apply_self, WeylChamber.weylReflection_apply, hβ, one_pow,
    div_one] at happ
  have hadd : -α + (2 * ⟪β, α⟫_ℝ) • β = α := by
    calc -α + (2 * ⟪β, α⟫_ℝ) • β
        = (α - (2 * ⟪β, α⟫_ℝ) • β) + (2 * ⟪β, α⟫_ℝ) • β := by rw [← happ]
      _ = α := sub_add_cancel _ _
  have hsmul : (2 * ⟪β, α⟫_ℝ) • β = (2 : ℝ) • α := by
    rw [two_smul]
    calc (2 * ⟪β, α⟫_ℝ) • β
        = (-α + (2 * ⟪β, α⟫_ℝ) • β) + α := by abel
      _ = α + α := by rw [hadd]
  have hα_eq : α = ⟪β, α⟫_ℝ • β := by
    have h2 : (2 : ℝ) • α = (2 : ℝ) • (⟪β, α⟫_ℝ • β) := by
      rw [smul_smul]; exact hsmul.symm
    exact (smul_right_inj (two_ne_zero : (2 : ℝ) ≠ 0)).mp h2
  have habs : |⟪β, α⟫_ℝ| = 1 := by
    have hn : ‖⟪β, α⟫_ℝ • β‖ = 1 := hα_eq ▸ hα
    rwa [norm_smul, Real.norm_eq_abs, hβ, mul_one] at hn
  rcases abs_eq zero_le_one |>.mp habs with h1 | hm1
  · left; rw [hα_eq, h1, one_smul]
  · right; rw [hα_eq, hm1, neg_one_smul, neg_neg]

private theorem isFiniteEuclideanRootSystem_unitReflections
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G] :
    WeylChamber.IsFiniteEuclideanRootSystem
      {α : V | ‖α‖ = 1 ∧ WeylChamber.weylReflection α ∈ G} := by
  let R : Set V := {α : V | ‖α‖ = 1 ∧ WeylChamber.weylReflection α ∈ G}
  rw [WeylChamber.isFiniteEuclideanRootSystem_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hGfin : (G : Set (V ≃ₗᵢ[ℝ] V)).Finite := Set.finite_coe_iff.mp inferInstance
    have hUfin : (⋃ g ∈ (G : Set (V ≃ₗᵢ[ℝ] V)),
        {α : V | ‖α‖ = 1 ∧ WeylChamber.weylReflection α = g}).Finite := by
      refine hGfin.biUnion fun g _ ↦ ?_
      by_cases hne : ({α : V | ‖α‖ = 1 ∧ WeylChamber.weylReflection α = g}).Nonempty
      · obtain ⟨α₀, hα₀_norm, hα₀_eq⟩ := hne
        refine ((Set.finite_singleton α₀).insert (-α₀)).subset fun β ⟨hβ_norm, hβ_eq⟩ ↦ ?_
        rcases weylReflection_unit_eq_imp hα₀_norm hβ_norm (hα₀_eq.trans hβ_eq.symm) with h | h
        · exact Or.inr h
        · exact Or.inl h
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [hne]
        exact Set.finite_empty
    refine hUfin.subset fun α ⟨hα_norm, hα_mem⟩ ↦ ?_
    exact Set.mem_biUnion hα_mem ⟨hα_norm, rfl⟩
  · rintro ⟨h0, -⟩
    norm_num at h0
  · intro α ⟨hα_norm, hα_mem⟩
    ext β
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Submodule.mem_span_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hβ_norm, _⟩, c, rfl⟩
      have habs : |c| = 1 := by
        rwa [norm_smul, Real.norm_eq_abs, hα_norm, mul_one] at hβ_norm
      rcases abs_eq zero_le_one |>.mp habs with rfl | rfl
      · left; exact one_smul ℝ α
      · right; exact neg_one_smul ℝ α
    · rintro (hβα | hβα)
      · rw [hβα]; exact ⟨⟨hα_norm, hα_mem⟩, 1, one_smul ℝ α⟩
      · rw [hβα]
        exact ⟨⟨(norm_neg α).trans hα_norm,
          (WeylChamber.weylReflection_neg α).symm ▸ hα_mem⟩, -1, neg_one_smul ℝ α⟩
  · intro α ⟨hα_norm, hα_mem⟩
    ext β
    simp only [Set.mem_image]
    constructor
    · rintro ⟨γ, ⟨hγ_norm, hγ_mem⟩, rfl⟩
      refine ⟨(WeylChamber.weylReflection α).norm_map γ ▸ hγ_norm, ?_⟩
      rw [WeylChamber.weylReflection_apply_linearIsometryEquiv, WeylChamber.weylReflection_inv]
      exact G.mul_mem (G.mul_mem hα_mem hγ_mem) hα_mem
    · rintro ⟨hβ_norm, hβ_mem⟩
      refine ⟨WeylChamber.weylReflection α β,
        ⟨(WeylChamber.weylReflection α).norm_map β ▸ hβ_norm, ?_⟩,
        WeylChamber.weylReflection_weylReflection α β⟩
      rw [WeylChamber.weylReflection_apply_linearIsometryEquiv, WeylChamber.weylReflection_inv]
      exact G.mul_mem (G.mul_mem hα_mem hβ_mem) hα_mem

private theorem weylGroup_unitReflections_eq
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : Subgroup (V ≃ₗᵢ[ℝ] V))
    (hG : G = Subgroup.closure
      {r : V ≃ₗᵢ[ℝ] V | r ∈ G ∧ ∃ α : V, α ≠ 0 ∧ r = WeylChamber.weylReflection α}) :
    WeylChamber.weylGroup {α : V | ‖α‖ = 1 ∧ WeylChamber.weylReflection α ∈ G} = G := by
  let R : Set V := {α : V | ‖α‖ = 1 ∧ WeylChamber.weylReflection α ∈ G}
  rw [WeylChamber.weylGroup_def]
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨α, ⟨-, hαG⟩, rfl⟩
    exact hαG
  · conv_lhs => rw [hG]
    rw [Subgroup.closure_le]
    rintro r ⟨hrG, α, hα0, rfl⟩
    let u : V := ‖α‖⁻¹ • α
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg α)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hα0)]
    have hrefl : WeylChamber.weylReflection u = WeylChamber.weylReflection α := by
      ext x
      simp only [WeylChamber.weylReflection_apply, u, hu_norm, one_pow, div_one,
        real_inner_smul_left, smul_smul]
      have hsc : 2 * (‖α‖⁻¹ * ⟪α, x⟫_ℝ) * ‖α‖⁻¹ = 2 * ⟪α, x⟫_ℝ / ‖α‖ ^ 2 := by
        field_simp [norm_ne_zero_iff.mpr hα0]
      rw [hsc]
    rw [← hrefl]
    exact Subgroup.subset_closure ⟨u, ⟨hu_norm, hrefl ▸ hrG⟩, rfl⟩

/-- **Example `ex:reflection` (`Alignment.tex:27-28`, general reflection-group form)**: whenever
$G \le O(V)$ is a finite orthogonal reflection group, the closure of any Weyl chamber of $G$ is a
maximally aligned set. -/
theorem isMaximallyAligned_closure_weylChamber_of_reflectionGroup
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G]
    (hG : G = Subgroup.closure
      {r : V ≃ₗᵢ[ℝ] V | r ∈ G ∧ ∃ α : V, α ≠ 0 ∧ r = WeylChamber.weylReflection α})
    {x₀ : V}
    (hx₀ : x₀ ∉ WeylChamber.weylWallUnion
      {α : V | ‖α‖ = 1 ∧ WeylChamber.weylReflection α ∈ G}) :
    IsMaximallyAligned G
      (_root_.closure (WeylChamber.weylChamber
        {α : V | ‖α‖ = 1 ∧ WeylChamber.weylReflection α ∈ G} x₀)) := by
  have hR := isFiniteEuclideanRootSystem_unitReflections G
  have hmax := isMaximallyAligned_closure_weylChamber hR hx₀
  rwa [weylGroup_unitReflections_eq G hG] at hmax

/-- Unconditional non-degenerate witness for `ex:reflection`: exhibits a finite Euclidean root
system $R \subset \mathbb{R}^2$ and regular point $x_0 = (1, 2) \notin \bigcup_{\alpha \in R}
\alpha^\perp$, proving `IsFiniteEuclideanRootSystem R`, `x₀ ∉ WeylChamber.weylWallUnion R`, and
maximal alignment of `_root_.closure (WeylChamber.weylChamber R x₀)` under
`WeylChamber.weylGroup R`. -/
theorem isMaximallyAligned_closure_weylChamber_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let R : Set (EuclideanSpace ℝ (Fin 2)) := {e₀, -e₀}
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    WeylChamber.IsFiniteEuclideanRootSystem R ∧
      x₀ ∉ WeylChamber.weylWallUnion R ∧
      IsMaximallyAligned (WeylChamber.weylGroup R)
        (_root_.closure (WeylChamber.weylChamber R x₀)) := by
  intro e₀ R x₀
  have hR : WeylChamber.IsFiniteEuclideanRootSystem R :=
    WeylChamber.isFiniteEuclideanRootSystem_witness
  have hx₀ : x₀ ∉ WeylChamber.weylWallUnion R := by
    rw [WeylChamber.mem_weylWallUnion_iff]
    rintro ⟨α, hα, hinner⟩
    have hin0 : ⟪x₀, e₀⟫_ℝ = 1 := by
      rw [inner_euclideanSpace_eq_sum, Fin.sum_univ_two]
      simp [x₀, e₀, EuclideanSpace.single]
    rcases hα with rfl | rfl
    · linarith
    · rw [inner_neg_right, hin0] at hinner
      norm_num at hinner
  exact ⟨hR, hx₀, isMaximallyAligned_closure_weylChamber hR hx₀⟩

/-- Unconditional non-degenerate witness instantiating
`isMaximallyAligned_closure_weylChamber_of_reflectionGroup` on $\mathbb{R}^2$ for the reflection
group $G = \langle s_{e_0} \rangle \le O(\mathbb{R}^2)$. -/
theorem isMaximallyAligned_closure_weylChamber_of_reflectionGroup_witness :
    let V := EuclideanSpace ℝ (Fin 2)
    let e₀ : V := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let G := WeylChamber.weylGroup ({e₀, -e₀} : Set V)
    let x₀ : V := WithLp.toLp 2 ![1, 2]
    Finite G ∧
      (G = Subgroup.closure
        {r : V ≃ₗᵢ[ℝ] V | r ∈ G ∧ ∃ α : V, α ≠ 0 ∧ r = WeylChamber.weylReflection α}) ∧
      x₀ ∉ WeylChamber.weylWallUnion
        {α : V | ‖α‖ = 1 ∧ WeylChamber.weylReflection α ∈ G} ∧
      IsMaximallyAligned G
        (_root_.closure (WeylChamber.weylChamber
          {α : V | ‖α‖ = 1 ∧ WeylChamber.weylReflection α ∈ G} x₀)) := by
  intro V e₀ G x₀
  have hR₀ : WeylChamber.IsFiniteEuclideanRootSystem ({e₀, -e₀} : Set V) :=
    WeylChamber.isFiniteEuclideanRootSystem_witness
  have hfin : Finite G := hR₀.finite_weylGroup
  have hG : G = Subgroup.closure
      {r : V ≃ₗᵢ[ℝ] V | r ∈ G ∧ ∃ α : V, α ≠ 0 ∧ r = WeylChamber.weylReflection α} := by
    apply le_antisymm
    · dsimp [G]
      rw [WeylChamber.weylGroup_def, Subgroup.closure_le]
      rintro _ ⟨α, hα, rfl⟩
      exact Subgroup.subset_closure
        ⟨WeylChamber.weylReflection_mem_weylGroup hα, α, hR₀.ne_zero hα, rfl⟩
    · rw [Subgroup.closure_le]
      rintro r ⟨hrG, -⟩
      exact hrG
  have hG_mem : ∀ g ∈ G, g = (1 : V ≃ₗᵢ[ℝ] V) ∨ g = WeylChamber.weylReflection e₀ := by
    intro g hg
    have hsub : G ≤ Subgroup.closure ({WeylChamber.weylReflection e₀} : Set (V ≃ₗᵢ[ℝ] V)) := by
      dsimp [G]
      rw [WeylChamber.weylGroup_def, Subgroup.closure_le]
      rintro _ ⟨α, hα, rfl⟩
      rcases hα with rfl | rfl
      · exact Subgroup.subset_closure rfl
      · rw [WeylChamber.weylReflection_neg]
        exact Subgroup.subset_closure rfl
    refine Subgroup.closure_induction (fun _ hx ↦ Or.inr hx) (Or.inl rfl)
      (fun a b _ _ ha hb ↦ ?_) (fun a _ ha ↦ ?_) (hsub hg)
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact Or.inl (mul_one 1)
      · exact Or.inr (one_mul _)
      · exact Or.inr (mul_one _)
      · exact Or.inl (WeylChamber.weylReflection_self e₀)
    · rcases ha with rfl | rfl
      · exact Or.inl inv_one
      · exact Or.inr (WeylChamber.weylReflection_inv e₀)
  have hx₀ : x₀ ∉ WeylChamber.weylWallUnion
      {α : V | ‖α‖ = 1 ∧ WeylChamber.weylReflection α ∈ G} := by
    rw [WeylChamber.mem_weylWallUnion_iff]
    rintro ⟨α, ⟨hα_norm, hαG⟩, hinner⟩
    have hα0 : α ≠ 0 := fun h0 ↦ by norm_num [h0] at hα_norm
    have hrefl_eq : WeylChamber.weylReflection α = WeylChamber.weylReflection e₀ :=
      (hG_mem _ hαG).resolve_left (WeylChamber.weylReflection_ne_one hα0)
    have he₀_norm : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [e₀, EuclideanSpace.single]
      nlinarith [norm_nonneg e₀]
    have hin0 : ⟪x₀, e₀⟫_ℝ = 1 := by
      rw [inner_euclideanSpace_eq_sum, Fin.sum_univ_two]
      simp [x₀, e₀, EuclideanSpace.single]
    rcases weylReflection_unit_eq_imp he₀_norm hα_norm hrefl_eq.symm with rfl | rfl
    · linarith
    · rw [inner_neg_right, hin0] at hinner
      norm_num at hinner
  exact ⟨hfin, hG, hx₀, isMaximallyAligned_closure_weylChamber_of_reflectionGroup G hG hx₀⟩

end PermutationsAndReflections

/-! ## Cyclic Planar Rotations and Sector Cones of Width `π / k` -/

section PlanarRotations

/-- Canonical inclusion of `Matrix.specialOrthogonalGroup (Fin 2) ℝ` into
`Matrix.orthogonalGroup (Fin 2) ℝ`. -/
def so2ToOrth : Matrix.specialOrthogonalGroup (Fin 2) ℝ →* Matrix.orthogonalGroup (Fin 2) ℝ where
  toFun g := ⟨g.1, g.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Cyclic subgroup $\langle g \rangle \le O(\mathbb{R}^2)$ generated by $g \in SO(2)$. -/
noncomputable def so2Subgroup (g : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    Subgroup (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  orthMatSubgroup (Subgroup.zpowers (so2ToOrth g))

theorem so2Subgroup_def (g : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    so2Subgroup g = orthMatSubgroup (Subgroup.zpowers (so2ToOrth g)) := by rfl

@[simp, grind =]
theorem mem_so2Subgroup_iff (g : Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    {e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)} :
    e ∈ so2Subgroup g ↔ ∃ m : ℤ, orthMatToLIE (so2ToOrth (g ^ m)) = e := by
  rw [so2Subgroup_def, mem_orthMatSubgroup_iff]
  refine ⟨fun ⟨x, hx, hxe⟩ ↦ ?_, fun ⟨m, hm⟩ ↦
    ⟨so2ToOrth g ^ m, Subgroup.zpow_mem_zpowers _ m, by rw [← map_zpow, hm]⟩⟩
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  exact ⟨m, by rw [map_zpow, hxe]⟩

/-- Closed angular sector cone in $\mathbb{R}^2$ of angular width $\pi / k$ starting at
$\theta_0$. -/
def sectorCone (θ₀ : ℝ) (k : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | ∃ r ≥ 0, ∃ θ ∈ Set.Icc θ₀ (θ₀ + Real.pi / (k : ℝ)),
    v = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]}

theorem sectorCone_def (θ₀ : ℝ) (k : ℕ) :
    sectorCone θ₀ k = {v | ∃ r ≥ 0, ∃ θ ∈ Set.Icc θ₀ (θ₀ + Real.pi / (k : ℝ)),
      v = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]} := by rfl

@[simp, grind =]
theorem mem_sectorCone_iff {θ₀ : ℝ} {k : ℕ} {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ sectorCone θ₀ k ↔ ∃ r ≥ 0, ∃ θ ∈ Set.Icc θ₀ (θ₀ + Real.pi / (k : ℝ)),
      v = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] := by rfl

private def so2ToComplex : Matrix.specialOrthogonalGroup (Fin 2) ℝ →* ℂ where
  toFun h := ⟨h.1 0 0, h.1 1 0⟩
  map_one' := by apply Complex.ext <;> simp
  map_mul' h₁ h₂ := by
    have ⟨hd₁, ho₁, _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp h₁.2
    apply Complex.ext <;> simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im, ho₁, ← hd₁] <;> ring

private theorem so2ToComplex_injective : Function.Injective so2ToComplex := fun h₁ h₂ heq ↦ by
  have hre : h₁.1 0 0 = h₂.1 0 0 := congrArg Complex.re heq
  have him : h₁.1 1 0 = h₂.1 1 0 := congrArg Complex.im heq
  have ⟨hd₁, ho₁, _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp h₁.2
  have ⟨hd₂, ho₂, _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp h₂.2
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp_all

private def vec2ToComplex (v : EuclideanSpace ℝ (Fin 2)) : ℂ := ⟨v.ofLp 0, v.ofLp 1⟩
private noncomputable def polarVec2 (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]

private theorem vec2ToComplex_orthMatToLIE (h : Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    vec2ToComplex (orthMatToLIE (so2ToOrth h) v) = so2ToComplex h * vec2ToComplex v := by
  have ⟨hd, ho, _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp h.2
  apply Complex.ext <;> simp only [vec2ToComplex, orthMatToLIE_apply_ofLp, so2ToOrth,
    MonoidHom.coe_mk, OneHom.coe_mk, so2ToComplex, Complex.mul_re, Complex.mul_im, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, ho, ← hd] <;> ring

private theorem inner_vec2_eq_re_mul_conj (u w : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, w⟫_ℝ = (vec2ToComplex u * star (vec2ToComplex w)).re := by
  rw [inner_euclideanSpace_eq_sum, Fin.sum_univ_two]; simp [vec2ToComplex]

private theorem forall_so2Subgroup_inner_iff {g : Matrix.specialOrthogonalGroup (Fin 2) ℝ}
    {k : ℕ} (hk : 1 < k) (hord : orderOf g = k) (u v : EuclideanSpace ℝ (Fin 2)) :
    (∀ e : so2Subgroup g, 0 ≤ ⟪u, v - (e : _ ≃ₗᵢ[ℝ] _) v⟫_ℝ) ↔
      ∀ j : ℤ, (vec2ToComplex u *
        star (Complex.exp (2 * ↑Real.pi * Complex.I * (j : ℂ) / (k : ℂ)) *
          vec2ToComplex v)).re ≤ (vec2ToComplex u * star (vec2ToComplex v)).re := by
  have hk0 : k ≠ 0 := by omega
  let _ : NeZero k := ⟨hk0⟩
  have hprim : IsPrimitiveRoot (so2ToComplex g) k := IsPrimitiveRoot.iff_orderOf.mpr
    ((orderOf_injective so2ToComplex so2ToComplex_injective g).trans hord)
  obtain ⟨i₀, _, _, hi₀_eq⟩ := (Complex.isPrimitiveRoot_iff (so2ToComplex g) k hk0).mp hprim
  refine ⟨fun h j ↦ ?_, fun h ⟨e, he⟩ ↦ ?_⟩
  · let ω : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I * (j : ℂ) / (k : ℂ))
    have hω_pow : ω ^ k = 1 := by
      dsimp only [ω]; rw [← Complex.exp_nat_mul]
      have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
      rw [show (k : ℂ) * (2 * ↑Real.pi * Complex.I * (j : ℂ) / (k : ℂ)) =
        (j : ℂ) * (2 * ↑Real.pi * Complex.I) by field_simp, Complex.exp_int_mul_two_pi_mul_I]
    obtain ⟨m, _, hm_eq⟩ := hprim.eq_pow_of_pow_eq_one hω_pow
    let e := orthMatToLIE (so2ToOrth (g ^ (m : ℤ)))
    have hle := h ⟨e, (mem_so2Subgroup_iff g).mpr ⟨m, rfl⟩⟩
    change 0 ≤ ⟪u, v - e v⟫_ℝ at hle
    rw [inner_sub_right, inner_vec2_eq_re_mul_conj, inner_vec2_eq_re_mul_conj,
      vec2ToComplex_orthMatToLIE, map_zpow, zpow_natCast, hm_eq] at hle; linarith
  · obtain ⟨m, rfl⟩ := (mem_so2Subgroup_iff g).mp he
    change 0 ≤ ⟪u, v - orthMatToLIE (so2ToOrth (g ^ m)) v⟫_ℝ
    rw [inner_sub_right, inner_vec2_eq_re_mul_conj, inner_vec2_eq_re_mul_conj,
      vec2ToComplex_orthMatToLIE, map_zpow, ← hi₀_eq, ← Complex.exp_int_mul,
      show Complex.exp ((m : ℂ) * (2 * ↑Real.pi * Complex.I * ((i₀ : ℂ) / (k : ℂ)))) =
        Complex.exp (2 * ↑Real.pi * Complex.I * (((m * (i₀ : ℤ) : ℤ) : ℂ)) / (k : ℂ)) by
        congr 1; push_cast; ring]
    linarith [h (m * (i₀ : ℤ))]

private theorem re_polarVec2_mul_exp (r₁ α r₂ β φ : ℝ) :
    (vec2ToComplex (polarVec2 r₁ α) *
      star (Complex.exp ((φ : ℂ) * Complex.I) * vec2ToComplex (polarVec2 r₂ β))).re =
      r₁ * r₂ * Real.cos (α - β - φ) := by
  rw [Complex.exp_mul_I,
    show Complex.cos (φ : ℂ) + Complex.sin (φ : ℂ) * Complex.I = ⟨Real.cos φ, Real.sin φ⟩ by
      apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.cos_ofReal_im,
        Complex.sin_ofReal_re, Complex.sin_ofReal_im],
    show α - β - φ = α - (β + φ) by ring, Real.cos_sub, Real.cos_add, Real.sin_add]
  simp only [vec2ToComplex, polarVec2, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]; ring

private theorem pi_div_k_bounds {k : ℕ} (hk : 1 < k) :
    0 < (k : ℝ) ∧ 0 < Real.pi / (k : ℝ) ∧
      Real.pi / (k : ℝ) + Real.pi / (k : ℝ) = 2 * Real.pi / (k : ℝ) ∧
      2 * Real.pi / (k : ℝ) ≤ Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  exact ⟨hk_pos, div_pos hpi hk_pos, by ring, (div_le_iff₀ hk_pos).mpr (by nlinarith)⟩

private theorem cos_shift_le_iff_abs_le {k : ℕ} (hk : 1 < k) {δ : ℝ}
    (hδ₁ : -Real.pi ≤ δ) (hδ₂ : δ ≤ Real.pi) :
    (∀ j : ℤ, Real.cos (δ - 2 * Real.pi * (j : ℝ) / (k : ℝ)) ≤ Real.cos δ) ↔
      |δ| ≤ Real.pi / (k : ℝ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨hk_pos, hpik_pos, hpik_add, hpik_le⟩ := pi_div_k_bounds hk
  have hgt_cos : ∀ θ : ℝ, Real.pi / (k : ℝ) < θ → θ ≤ Real.pi →
      Real.cos θ < Real.cos (θ - 2 * Real.pi / (k : ℝ)) := fun θ hlo hhi ↦ by
    have habs : |θ - 2 * Real.pi / (k : ℝ)| < |θ| := by
      nth_rw 2 [abs_of_pos (by linarith)]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hs := Real.strictAntiOn_cos
      ⟨abs_nonneg _, by linarith [abs_of_pos (by linarith : 0 < θ)]⟩
      ⟨abs_nonneg _, by rwa [abs_of_pos (by linarith)]⟩ habs
    rwa [Real.cos_abs, Real.cos_abs] at hs
  refine ⟨fun h ↦ abs_le.mpr ⟨?_, ?_⟩, fun habs j ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    have hj := h (-1)
    rw [show δ - 2 * Real.pi * ((-1 : ℤ) : ℝ) / (k : ℝ) = -(-δ - 2 * Real.pi / (k : ℝ))
      by push_cast; ring, Real.cos_neg, ← Real.cos_neg δ] at hj
    linarith [hgt_cos (-δ) (by linarith) (by linarith)]
  · by_contra hgt; push Not at hgt
    have hj := h 1
    rw [show δ - 2 * Real.pi * ((1 : ℤ) : ℝ) / (k : ℝ) = δ - 2 * Real.pi / (k : ℝ)
      by push_cast; ring] at hj
    linarith [hgt_cos δ hgt hδ₂]
  · let B : ℝ := δ - 2 * Real.pi * (j : ℝ) / (k : ℝ)
    let m : ℤ := ⌊(B + Real.pi) / (2 * Real.pi)⌋
    let B' : ℝ := B - (m : ℝ) * (2 * Real.pi)
    have hm_le : (m : ℝ) * (2 * Real.pi) ≤ B + Real.pi :=
      (le_div_iff₀ (by linarith)).mp (Int.floor_le _)
    have hm_gt : B + Real.pi < ((m : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ (by linarith)).mp (Int.lt_floor_add_one _)
    rw [← Real.cos_sub_int_mul_two_pi B m]
    change Real.cos B' ≤ Real.cos δ
    have hB'_eq : B' = δ - 2 * Real.pi * (((j + (k : ℤ) * m : ℤ) : ℝ)) / (k : ℝ) := by
      dsimp [B', B]; push_cast; field_simp [hk_pos.ne']; ring
    by_cases hjm : j + (k : ℤ) * m = 0
    · rw [hB'_eq, hjm]; simp
    · have hjm_abs : (1 : ℝ) ≤ |((j + (k : ℤ) * m : ℤ) : ℝ)| := mod_cast Int.one_le_abs hjm
      have hstep : 2 * Real.pi / (k : ℝ) ≤
          |2 * Real.pi * (((j + (k : ℤ) * m : ℤ) : ℝ)) / (k : ℝ)| := by
        rw [abs_div, abs_mul, abs_of_pos (by linarith), abs_of_pos hk_pos]
        exact div_le_div_of_nonneg_right (by nlinarith) hk_pos.le
      have habs_le : |δ| ≤ |B'| := by
        have htri := abs_sub_abs_le_abs_sub
          (2 * Real.pi * (((j + (k : ℤ) * m : ℤ) : ℝ)) / (k : ℝ)) δ
        rw [hB'_eq, abs_sub_comm δ]; linarith
      have hanti := Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, abs_le.mpr ⟨hδ₁, hδ₂⟩⟩
        ⟨abs_nonneg _, abs_le.mpr ⟨by dsimp [B']; linarith, by dsimp [B']; linarith⟩⟩ habs_le
      rwa [Real.cos_abs, Real.cos_abs] at hanti

private theorem so2Subgroup_polar_inner_iff_abs_le {g : Matrix.specialOrthogonalGroup (Fin 2) ℝ}
    {k : ℕ} (hk : 1 < k) (hord : orderOf g = k) {r₁ r₂ α β : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hlo : -Real.pi ≤ α - β) (hhi : α - β ≤ Real.pi) :
    (∀ e : so2Subgroup g,
        0 ≤ ⟪polarVec2 r₁ α, polarVec2 r₂ β - (e : _ ≃ₗᵢ[ℝ] _) (polarVec2 r₂ β)⟫_ℝ) ↔
      |α - β| ≤ Real.pi / (k : ℝ) := by
  rw [forall_so2Subgroup_inner_iff hk hord, ← cos_shift_le_iff_abs_le hk hlo hhi]
  refine forall_congr' fun j ↦ ?_
  have h1 := re_polarVec2_mul_exp r₁ α r₂ β (2 * Real.pi * (j : ℝ) / (k : ℝ))
  have h0 := re_polarVec2_mul_exp r₁ α r₂ β 0
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, sub_zero] at h0
  rw [show 2 * ↑Real.pi * Complex.I * (j : ℂ) / (k : ℂ) =
    (((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I) by push_cast; ring, h1, h0]
  exact ⟨fun h ↦ le_of_mul_le_mul_left h (mul_pos hr₁ hr₂),
    fun h ↦ mul_le_mul_of_nonneg_left h (mul_pos hr₁ hr₂).le⟩

private theorem polarVec2_norm_arg (v : EuclideanSpace ℝ (Fin 2)) :
    polarVec2 ‖v‖ (vec2ToComplex v).arg = v := by
  by_cases hv : v = 0
  · subst hv; ext i; fin_cases i <;> simp [polarVec2]
  · have hnorm : ‖vec2ToComplex v‖ = ‖v‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [vec2ToComplex, sq]
    have hid := Complex.norm_mul_exp_arg_mul_I (vec2ToComplex v)
    rw [hnorm, Complex.exp_mul_I] at hid
    have hre := congrArg Complex.re hid; have him := congrArg Complex.im hid
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im] at hre him
    change _ = v.ofLp 0 at hre; change _ = v.ofLp 1 at him
    ext i; fin_cases i
    · change ‖v‖ * Real.cos (vec2ToComplex v).arg = v.ofLp 0; linarith
    · change ‖v‖ * Real.sin (vec2ToComplex v).arg = v.ofLp 1; linarith

private theorem polarVec2_periodic (r θ : ℝ) (m : ℤ) :
    polarVec2 r (θ - (m : ℝ) * (2 * Real.pi)) = polarVec2 r θ := by
  simp [polarVec2, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]

private theorem exists_shifted_polar (v : EuclideanSpace ℝ (Fin 2)) (ref : ℝ) :
    ∃ φ : ℝ, -Real.pi ≤ φ - ref ∧ φ - ref ≤ Real.pi ∧ v = polarVec2 ‖v‖ φ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let φ₀ : ℝ := (vec2ToComplex v).arg
  let m : ℤ := ⌊(φ₀ - ref + Real.pi) / (2 * Real.pi)⌋
  let φ : ℝ := φ₀ - (m : ℝ) * (2 * Real.pi)
  have hm_le : (m : ℝ) * (2 * Real.pi) ≤ φ₀ - ref + Real.pi :=
    (le_div_iff₀ (by linarith)).mp (Int.floor_le _)
  have hm_gt : φ₀ - ref + Real.pi < ((m : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ (by linarith)).mp (Int.lt_floor_add_one _)
  exact ⟨φ, by dsimp [φ]; linarith, by dsimp [φ]; linarith,
    by rw [polarVec2_periodic, polarVec2_norm_arg]⟩

private theorem smul_inv_norm_polarVec2 {v : EuclideanSpace ℝ (Fin 2)} {φ : ℝ}
    (hv : v ≠ 0) (hv_eq : v = polarVec2 ‖v‖ φ) : ‖v‖⁻¹ • v = polarVec2 1 φ := by
  have hne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  nth_rw 2 [hv_eq]; ext i; fin_cases i <;>
    (change ‖v‖⁻¹ * (‖v‖ * _) = 1 * _; rw [one_mul, inv_mul_cancel_left₀ hne])

private theorem zero_mem_sectorCone {k : ℕ} (hk : 1 < k) (θ₀ : ℝ) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ sectorCone θ₀ k :=
  ⟨0, le_refl 0, θ₀, ⟨le_refl θ₀, by linarith [(pi_div_k_bounds hk).2.1]⟩,
    by ext i; fin_cases i <;> simp⟩

private theorem isAligned_sectorCone {g : Matrix.specialOrthogonalGroup (Fin 2) ℝ} {k : ℕ}
    (hk : 1 < k) (hord : orderOf g = k) (θ₀ : ℝ) :
    IsAligned (so2Subgroup g) (sectorCone θ₀ k) := by
  obtain ⟨_, hpik_pos, hpik_add, h2pik_le⟩ := pi_div_k_bounds hk
  rw [isAligned_iff_forall_inner_sub_nonneg]
  rintro u ⟨r₁, hr₁, α, hα, rfl⟩ v ⟨r₂, hr₂, β, hβ, rfl⟩
  rcases eq_or_lt_of_le hr₁ with rfl | hr₁_pos
  · intro e
    rw [show WithLp.toLp 2 ![0 * Real.cos α, 0 * Real.sin α] = (0 : EuclideanSpace ℝ (Fin 2))
      by ext i; fin_cases i <;> simp, inner_zero_left]
  · rcases eq_or_lt_of_le hr₂ with rfl | hr₂_pos
    · intro e
      rw [show WithLp.toLp 2 ![0 * Real.cos β, 0 * Real.sin β] = (0 : EuclideanSpace ℝ (Fin 2))
        by ext i; fin_cases i <;> simp, map_zero, sub_self, inner_zero_right]
    · have habs : |α - β| ≤ Real.pi / (k : ℝ) :=
        abs_le.mpr ⟨by linarith [hα.1, hβ.2], by linarith [hα.2, hβ.1]⟩
      exact (so2Subgroup_polar_inner_iff_abs_le hk hord hr₁_pos hr₂_pos
        (by linarith [(abs_le.mp habs).1]) (by linarith [(abs_le.mp habs).2])).mpr habs

private theorem isMaximallyAligned_sectorCone {g : Matrix.specialOrthogonalGroup (Fin 2) ℝ}
    {k : ℕ} (hk : 1 < k) (hord : orderOf g = k) (θ₀ : ℝ) :
    IsMaximallyAligned (so2Subgroup g) (sectorCone θ₀ k) := by
  obtain ⟨_, hpik_pos, hpik_add, h2pik_le⟩ := pi_div_k_bounds hk
  rw [isMaximallyAligned_iff]
  refine ⟨isAligned_sectorCone hk hord θ₀, fun T hT hsub v hvT ↦ ?_⟩
  by_cases hv0 : v = 0
  · exact hv0 ▸ zero_mem_sectorCone hk θ₀
  · obtain ⟨φ, hφ_lo, hφ_hi, hv_eq⟩ := exists_shifted_polar v θ₀
    have hr_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    rw [isAligned_iff_forall_inner_sub_nonneg] at hT
    have hb0 : |φ - θ₀| ≤ Real.pi / (k : ℝ) := by
      have hal := hT v hvT (polarVec2 1 θ₀)
        (hsub ⟨1, zero_le_one, θ₀, ⟨le_refl _, by linarith⟩, rfl⟩)
      rw [hv_eq] at hal
      exact (so2Subgroup_polar_inner_iff_abs_le hk hord hr_pos zero_lt_one hφ_lo hφ_hi).mp hal
    have hφ_le : φ ≤ θ₀ + Real.pi / (k : ℝ) := by linarith [(abs_le.mp hb0).2]
    have hφ_ge_pre : θ₀ - Real.pi / (k : ℝ) ≤ φ := by linarith [(abs_le.mp hb0).1]
    have hb1 : |φ - (θ₀ + Real.pi / (k : ℝ))| ≤ Real.pi / (k : ℝ) := by
      have hal := hT v hvT (polarVec2 1 (θ₀ + Real.pi / (k : ℝ)))
        (hsub ⟨1, zero_le_one, θ₀ + Real.pi / (k : ℝ), ⟨by linarith, le_refl _⟩, rfl⟩)
      rw [hv_eq] at hal
      exact (so2Subgroup_polar_inner_iff_abs_le hk hord hr_pos zero_lt_one
        (by linarith) (by linarith)).mp hal
    exact ⟨‖v‖, hr_pos.le, φ, ⟨by linarith [(abs_le.mp hb1).1], hφ_le⟩, hv_eq⟩

/-- For $g \in SO(2)$ of finite order $k > 1$, the maximally aligned subsets of $\mathbb{R}^2$
with respect to $\langle g \rangle$ are precisely the closed sector cones of angular width
$\pi / k$. -/
theorem isMaximallyAligned_so2Subgroup_iff_exists_sectorCone
    {g : Matrix.specialOrthogonalGroup (Fin 2) ℝ} {k : ℕ}
    (hk : 1 < k) (hord : orderOf g = k) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    IsMaximallyAligned (so2Subgroup g) S ↔ ∃ θ₀ : ℝ, S = sectorCone θ₀ k := by
  refine ⟨fun hS ↦ ?_, fun ⟨θ₀, hθ₀⟩ ↦ hθ₀ ▸ isMaximallyAligned_sectorCone hk hord θ₀⟩
  obtain ⟨_, hpik_pos, hpik_add, h2pik_le⟩ := pi_div_k_bounds hk
  have hex_nz : ∃ x₀ ∈ S, x₀ ≠ 0 := by
    by_contra hno; push Not at hno
    have hsub : S ⊆ sectorCone 0 k := fun x hx ↦ hno x hx ▸ zero_mem_sectorCone hk 0
    have hu0_mem : polarVec2 1 0 ∈ S := hS.2 (isAligned_sectorCone hk hord 0) hsub
      ⟨1, zero_le_one, 0, ⟨le_refl 0, by linarith⟩, rfl⟩
    have h10 : (polarVec2 1 0).ofLp 0 = 0 := congrArg (fun w ↦ w.ofLp 0) (hno _ hu0_mem)
    simp [polarVec2] at h10
  obtain ⟨x₀, hx₀S, hx₀_ne⟩ := hex_nz
  let α₀ : ℝ := (vec2ToComplex x₀).arg
  have hu_α₀ : polarVec2 1 α₀ ∈ S := by
    rw [← smul_inv_norm_polarVec2 hx₀_ne (polarVec2_norm_arg x₀).symm]
    exact hS.smul_mem hx₀S (inv_nonneg.mpr (norm_nonneg x₀))
  let A₀ : Set ℝ :=
    {θ ∈ Set.Icc (α₀ - Real.pi / (k : ℝ)) (α₀ + Real.pi / (k : ℝ)) | polarVec2 1 θ ∈ S}
  have hα₀_mem : α₀ ∈ A₀ := ⟨⟨by linarith, by linarith⟩, hu_α₀⟩
  have hcont_polar : Continuous (fun θ : ℝ ↦ polarVec2 1 θ) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp <| continuous_pi fun i ↦ by
      fin_cases i
      · simpa [polarVec2] using Real.continuous_cos
      · simpa [polarVec2] using Real.continuous_sin
  have hA₀_compact : IsCompact A₀ := isCompact_Icc.inter_right (hS.isClosed.preimage hcont_polar)
  let θ_min : ℝ := sInf A₀
  let θ_max : ℝ := sSup A₀
  have hmin_mem : θ_min ∈ A₀ := hA₀_compact.sInf_mem ⟨α₀, hα₀_mem⟩
  have hmax_mem : θ_max ∈ A₀ := hA₀_compact.sSup_mem ⟨α₀, hα₀_mem⟩
  have hmin_le_max : θ_min ≤ θ_max := le_csSup hA₀_compact.bddAbove hmin_mem
  have hspan_le : θ_max - θ_min ≤ Real.pi / (k : ℝ) := by
    have hal := (isAligned_iff_forall_inner_sub_nonneg (so2Subgroup g) S).mp hS.1
      (polarVec2 1 θ_max) hmax_mem.2 (polarVec2 1 θ_min) hmin_mem.2
    exact (abs_le.mp ((so2Subgroup_polar_inner_iff_abs_le hk hord zero_lt_one zero_lt_one
      (by linarith) (by linarith [hmin_mem.1.1, hmax_mem.1.2])).mp hal)).2
  have hS_sub : S ⊆ sectorCone θ_min k := fun v hvS ↦ by
    by_cases hv0 : v = 0
    · exact hv0 ▸ zero_mem_sectorCone hk θ_min
    · obtain ⟨φ, hφ_lo, hφ_hi, hv_eq⟩ := exists_shifted_polar v α₀
      have hr_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have huφ_mem : polarVec2 1 φ ∈ S := by
        rw [← smul_inv_norm_polarVec2 hv0 hv_eq]
        exact hS.smul_mem hvS (inv_nonneg.mpr hr_pos.le)
      have hal := (isAligned_iff_forall_inner_sub_nonneg (so2Subgroup g) S).mp hS.1
        (polarVec2 1 φ) huφ_mem (polarVec2 1 α₀) hu_α₀
      have habs := (so2Subgroup_polar_inner_iff_abs_le hk hord zero_lt_one zero_lt_one
        hφ_lo hφ_hi).mp hal
      have hφ_A₀ : φ ∈ A₀ :=
        ⟨⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩, huφ_mem⟩
      exact ⟨‖v‖, hr_pos.le, φ,
        ⟨csInf_le hA₀_compact.bddBelow hφ_A₀,
          by linarith [le_csSup hA₀_compact.bddAbove hφ_A₀]⟩, hv_eq⟩
  exact ⟨θ_min, Set.Subset.antisymm hS_sub (hS.2 (isAligned_sectorCone hk hord θ_min) hS_sub)⟩

end PlanarRotations

/-! ## Non-Equivalent Maximally Aligned Cones in `ℝ³` under Sign Invariance -/

section TwoConesInR3

/-- The nonnegative octant $\{x \in \mathbb{R}^3 \mid x_0, x_1, x_2 \ge 0\}$. -/
def nonnegOctant3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 0 ≤ x.ofLp 0 ∧ 0 ≤ x.ofLp 1 ∧ 0 ≤ x.ofLp 2}

theorem nonnegOctant3_def :
    nonnegOctant3 =
      {x : EuclideanSpace ℝ (Fin 3) | 0 ≤ x.ofLp 0 ∧ 0 ≤ x.ofLp 1 ∧ 0 ≤ x.ofLp 2} := by rfl

@[simp, grind =]
theorem mem_nonnegOctant3_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ nonnegOctant3 ↔ 0 ≤ x.ofLp 0 ∧ 0 ≤ x.ofLp 1 ∧ 0 ≤ x.ofLp 2 := by rfl

/-- Planar cross-section of `nonnegOctant3` with $x_0 + x_1 + x_2 = 1$: the standard triangle
$x_0 \ge 0$, $x_1 \ge 0$, $x_0 + x_1 \le 1$, $x_2 = 1 - x_0 - x_1$. -/
theorem mem_nonnegOctant3_section_iff {x : EuclideanSpace ℝ (Fin 3)} :
    (x ∈ nonnegOctant3 ∧ x.ofLp 0 + x.ofLp 1 + x.ofLp 2 = 1) ↔
      0 ≤ x.ofLp 0 ∧ 0 ≤ x.ofLp 1 ∧ x.ofLp 0 + x.ofLp 1 ≤ 1 ∧
        x.ofLp 2 = 1 - x.ofLp 0 - x.ofLp 1 := by
  rw [mem_nonnegOctant3_iff]
  exact ⟨fun ⟨⟨h0, h1, h2⟩, hs⟩ ↦ ⟨h0, h1, by linarith, by linarith⟩,
    fun ⟨h0, h1, hle, h2⟩ ↦ ⟨⟨h0, h1, by linarith⟩, by linarith⟩⟩

/-- The Lorentz "ice-cream cone" $\{x \in \mathbb{R}^3 \mid \sqrt{x_0^2 + x_1^2} \le x_2\}$. -/
def iceCreamCone3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) ≤ x.ofLp 2}

theorem iceCreamCone3_def :
    iceCreamCone3 =
      {x : EuclideanSpace ℝ (Fin 3) | Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) ≤ x.ofLp 2} := by
  rfl

@[simp, grind =]
theorem mem_iceCreamCone3_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ iceCreamCone3 ↔ Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) ≤ x.ofLp 2 := by rfl

/-- Planar cross-section of `iceCreamCone3` at height $x_2 = 1$: the closed unit disk
$x_0^2 + x_1^2 \le 1$. -/
theorem mem_iceCreamCone3_section_iff {x : EuclideanSpace ℝ (Fin 3)} :
    (x ∈ iceCreamCone3 ∧ x.ofLp 2 = 1) ↔ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 ≤ 1 ∧ x.ofLp 2 = 1 := by
  rw [mem_iceCreamCone3_iff]
  refine ⟨fun ⟨hle, hx2⟩ ↦ ⟨?_, hx2⟩, fun ⟨hle, hx2⟩ ↦
    ⟨hx2 ▸ (Real.sqrt_le_sqrt hle).trans_eq Real.sqrt_one, hx2⟩⟩
  rw [hx2] at hle
  nlinarith [Real.sq_sqrt (show 0 ≤ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 by positivity),
    Real.sqrt_nonneg (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)]

/-- The nonnegative octant in $\mathbb{R}^3$ is maximally aligned under sign invariance. -/
theorem isMaximallyAligned_signGroup_nonnegOctant3 :
    IsMaximallyAligned (signGroup (EuclideanSpace ℝ (Fin 3))) nonnegOctant3 := by
  rw [isMaximallyAligned_signGroup_iff_selfDual]; ext y
  rw [Set.mem_ofPred_eq, mem_nonnegOctant3_iff]
  refine ⟨fun hy ↦ ?_, fun ⟨hy0, hy1, hy2⟩ x ⟨hx0, hx1, hx2⟩ ↦ ?_⟩
  · have h0 := hy (WithLp.toLp 2 ![1, 0, 0]) (by simp)
    have h1 := hy (WithLp.toLp 2 ![0, 1, 0]) (by simp)
    have h2 := hy (WithLp.toLp 2 ![0, 0, 1]) (by simp)
    rw [inner_euclideanSpace_eq_sum, Fin.sum_univ_three] at h0 h1 h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rw [inner_euclideanSpace_eq_sum, Fin.sum_univ_three]; nlinarith

/-- The Lorentz ice-cream cone in $\mathbb{R}^3$ is maximally aligned under sign invariance. -/
theorem isMaximallyAligned_signGroup_iceCreamCone3 :
    IsMaximallyAligned (signGroup (EuclideanSpace ℝ (Fin 3))) iceCreamCone3 := by
  rw [isMaximallyAligned_signGroup_iff_selfDual]; ext y
  rw [Set.mem_ofPred_eq, mem_iceCreamCone3_iff]
  refine ⟨fun hy ↦ ?_, fun hy x hx ↦ ?_⟩
  · let r : ℝ := Real.sqrt (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2)
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2)) with hr0 | hr_pos
    · have h := hy (WithLp.toLp 2 ![0, 0, 1]) (by simp [iceCreamCone3])
      rw [inner_euclideanSpace_eq_sum, Fin.sum_univ_three] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at h; linarith
    · let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-y.ofLp 0, -y.ofLp 1, r]
      have h := hy x (by simp [iceCreamCone3, x, r])
      rw [inner_euclideanSpace_eq_sum, Fin.sum_univ_three] at h
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at h
      have hr_sq : r ^ 2 = y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 := Real.sq_sqrt (by positivity)
      change r ≤ y.ofLp 2; nlinarith
  · rw [mem_iceCreamCone3_iff] at hx; rw [inner_euclideanSpace_eq_sum, Fin.sum_univ_three]
    have hcs_sq : (x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1) ^ 2 ≤
        (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) * (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2) := by
      nlinarith [sq_nonneg (x.ofLp 0 * y.ofLp 1 - x.ofLp 1 * y.ofLp 0)]
    have hcs : -(x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1) ≤
        Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) * Real.sqrt (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2) :=
      (neg_le_abs _).trans <| (Real.sqrt_sq_eq_abs _).symm.le.trans <|
        (Real.sqrt_le_sqrt hcs_sq).trans_eq (Real.sqrt_mul (by positivity) _)
    linarith [mul_le_mul hx hy (Real.sqrt_nonneg _) (le_trans (Real.sqrt_nonneg _) hx)]

private theorem iceCreamCone3_rad_pos_of_orth {a b : EuclideanSpace ℝ (Fin 3)}
    (ha : a ∈ iceCreamCone3) (hb : b ∈ iceCreamCone3)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : ⟪a, b⟫_ℝ = 0) :
    0 < a.ofLp 2 ∧ 0 < Real.sqrt (a.ofLp 0 ^ 2 + a.ofLp 1 ^ 2) := by
  have coord2_pos : ∀ {v : EuclideanSpace ℝ (Fin 3)},
      v ∈ iceCreamCone3 → v ≠ 0 → 0 < v.ofLp 2 := fun {v} hv hv0 ↦ by
    rw [mem_iceCreamCone3_iff] at hv; by_contra hle; push Not at hle
    have hrv0 : Real.sqrt (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2) = 0 :=
      le_antisymm (hv.trans hle) (Real.sqrt_nonneg _)
    have hsq := Real.sq_sqrt (show 0 ≤ v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 by positivity)
    rw [hrv0] at hsq; apply hv0; ext i; fin_cases i
    · change v.ofLp 0 = 0; nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]
    · change v.ofLp 1 = 0; nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]
    · change v.ofLp 2 = 0; linarith [Real.sqrt_nonneg (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2)]
  have ha2 := coord2_pos ha ha0
  have hb2 := coord2_pos hb hb0
  refine ⟨ha2, ?_⟩
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (a.ofLp 0 ^ 2 + a.ofLp 1 ^ 2)) with hra0 | hpos
  · exfalso
    have hsq := Real.sq_sqrt (show 0 ≤ a.ofLp 0 ^ 2 + a.ofLp 1 ^ 2 by positivity)
    rw [← hra0] at hsq
    have ha00 : a.ofLp 0 = 0 := by nlinarith [sq_nonneg (a.ofLp 0), sq_nonneg (a.ofLp 1)]
    have ha01 : a.ofLp 1 = 0 := by nlinarith [sq_nonneg (a.ofLp 0), sq_nonneg (a.ofLp 1)]
    rw [inner_euclideanSpace_eq_sum, Fin.sum_univ_three, ha00, ha01] at hab; nlinarith
  · exact hpos

private theorem orth_in_iceCreamCone3_collinear {a b : EuclideanSpace ℝ (Fin 3)}
    (ha : a ∈ iceCreamCone3) (hb : b ∈ iceCreamCone3)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : ⟪a, b⟫_ℝ = 0) :
    let ra := Real.sqrt (a.ofLp 0 ^ 2 + a.ofLp 1 ^ 2)
    let rb := Real.sqrt (b.ofLp 0 ^ 2 + b.ofLp 1 ^ 2)
    0 < ra ∧ 0 < rb ∧ a.ofLp 0 * rb + b.ofLp 0 * ra = 0 ∧
      a.ofLp 1 * rb + b.ofLp 1 * ra = 0 := by
  intro ra rb
  obtain ⟨ha2_pos, hra_pos⟩ := iceCreamCone3_rad_pos_of_orth ha hb ha0 hb0 hab
  obtain ⟨_, hrb_pos⟩ := iceCreamCone3_rad_pos_of_orth hb ha hb0 ha0 (by rwa [real_inner_comm])
  rw [mem_iceCreamCone3_iff] at ha hb
  rw [inner_euclideanSpace_eq_sum, Fin.sum_univ_three] at hab
  have hra_sq : ra ^ 2 = a.ofLp 0 ^ 2 + a.ofLp 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hrb_sq : rb ^ 2 = b.ofLp 0 ^ 2 + b.ofLp 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hprod : ra * rb ≤ a.ofLp 2 * b.ofLp 2 := mul_le_mul ha hb hrb_pos.le ha2_pos.le
  have hsum_sq : (a.ofLp 0 * rb + b.ofLp 0 * ra) ^ 2 +
      (a.ofLp 1 * rb + b.ofLp 1 * ra) ^ 2 ≤ 0 := by
    calc (a.ofLp 0 * rb + b.ofLp 0 * ra) ^ 2 + (a.ofLp 1 * rb + b.ofLp 1 * ra) ^ 2
        = (a.ofLp 0 ^ 2 + a.ofLp 1 ^ 2) * rb ^ 2 + (b.ofLp 0 ^ 2 + b.ofLp 1 ^ 2) * ra ^ 2 +
            2 * ra * rb * (a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1) := by ring
      _ = (2 * ra * rb) * (ra * rb + a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1) := by
          rw [← hra_sq, ← hrb_sq]; ring
      _ ≤ (2 * ra * rb) * (a.ofLp 2 * b.ofLp 2 + a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 0 := by rw [show a.ofLp 2 * b.ofLp 2 + a.ofLp 0 * b.ofLp 0 +
          a.ofLp 1 * b.ofLp 1 = 0 by linarith, mul_zero]
  exact ⟨hra_pos, hrb_pos,
    by nlinarith [sq_nonneg (a.ofLp 0 * rb + b.ofLp 0 * ra),
      sq_nonneg (a.ofLp 1 * rb + b.ofLp 1 * ra)],
    by nlinarith [sq_nonneg (a.ofLp 0 * rb + b.ofLp 0 * ra),
      sq_nonneg (a.ofLp 1 * rb + b.ofLp 1 * ra)]⟩

/-- Although both `nonnegOctant3` and `iceCreamCone3` are maximally aligned under sign invariance
in $\mathbb{R}^3$, no orthogonal transformation maps one onto the other. -/
theorem not_exists_linearIsometryEquiv_nonnegOctant3_eq_iceCreamCone3 :
    ¬ ∃ Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      Q '' nonnegOctant3 = iceCreamCone3 := by
  rintro ⟨Q, hQ⟩
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 0, 1]]
  have he : ∀ i : Fin 3, Q (e i) ∈ iceCreamCone3 := fun i ↦
    hQ ▸ ⟨e i, by fin_cases i <;> simp [e], rfl⟩
  have hne : ∀ i : Fin 3, Q (e i) ≠ 0 := fun i h ↦ by
    have hi := congrArg (fun v ↦ v.ofLp i) (Q.injective (h.trans (map_zero Q).symm))
    fin_cases i <;> simp [e] at hi
  have horth : ∀ i j : Fin 3, i ≠ j → ⟪Q (e i), Q (e j)⟫_ℝ = 0 := fun i j hij ↦ by
    rw [LinearIsometryEquiv.inner_map_map, inner_euclideanSpace_eq_sum, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp_all [e]
  obtain ⟨hr0, hr1, hc01_0, hc01_1⟩ :=
    orth_in_iceCreamCone3_collinear (he 0) (he 1) (hne 0) (hne 1) (horth 0 1 (by decide))
  obtain ⟨_, hr2, hc02_0, hc02_1⟩ :=
    orth_in_iceCreamCone3_collinear (he 0) (he 2) (hne 0) (hne 2) (horth 0 2 (by decide))
  let r₀ := Real.sqrt ((Q (e 0)).ofLp 0 ^ 2 + (Q (e 0)).ofLp 1 ^ 2)
  let r₁ := Real.sqrt ((Q (e 1)).ofLp 0 ^ 2 + (Q (e 1)).ofLp 1 ^ 2)
  let r₂ := Real.sqrt ((Q (e 2)).ofLp 0 ^ 2 + (Q (e 2)).ofLp 1 ^ 2)
  have hr₀_sq : r₀ ^ 2 = (Q (e 0)).ofLp 0 ^ 2 + (Q (e 0)).ofLp 1 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have eq10 : (Q (e 1)).ofLp 0 * r₀ = -((Q (e 0)).ofLp 0 * r₁) := by
    dsimp [r₀, r₁]; linarith [hc01_0]
  have eq20 : (Q (e 2)).ofLp 0 * r₀ = -((Q (e 0)).ofLp 0 * r₂) := by
    dsimp [r₀, r₂]; linarith [hc02_0]
  have eq11 : (Q (e 1)).ofLp 1 * r₀ = -((Q (e 0)).ofLp 1 * r₁) := by
    dsimp [r₀, r₁]; linarith [hc01_1]
  have eq21 : (Q (e 2)).ofLp 1 * r₀ = -((Q (e 0)).ofLp 1 * r₂) := by
    dsimp [r₀, r₂]; linarith [hc02_1]
  have hdot12 : r₀ ^ 2 * ((Q (e 1)).ofLp 0 * (Q (e 2)).ofLp 0 +
      (Q (e 1)).ofLp 1 * (Q (e 2)).ofLp 1) = r₀ ^ 2 * (r₁ * r₂) := by
    calc r₀ ^ 2 * ((Q (e 1)).ofLp 0 * (Q (e 2)).ofLp 0 + (Q (e 1)).ofLp 1 * (Q (e 2)).ofLp 1)
        = ((Q (e 1)).ofLp 0 * r₀) * ((Q (e 2)).ofLp 0 * r₀) +
            ((Q (e 1)).ofLp 1 * r₀) * ((Q (e 2)).ofLp 1 * r₀) := by ring
      _ = ((Q (e 0)).ofLp 0 ^ 2 + (Q (e 0)).ofLp 1 ^ 2) * (r₁ * r₂) := by
          rw [eq10, eq20, eq11, eq21]; ring
      _ = r₀ ^ 2 * (r₁ * r₂) := by rw [← hr₀_sq]
  have heq12 := mul_left_cancel₀ (sq_pos_of_pos hr0).ne' hdot12
  have hz12_nn : 0 ≤ (Q (e 1)).ofLp 2 * (Q (e 2)).ofLp 2 :=
    mul_nonneg (le_trans hr1.le (he 1)) (le_trans hr2.le (he 2))
  have horth12 := horth 1 2 (by decide)
  rw [inner_euclideanSpace_eq_sum, Fin.sum_univ_three] at horth12
  linarith [mul_pos hr1 hr2]

end TwoConesInR3

end Papers.arxiv_2610_24191
