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

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Papers.arxiv_2602_03993.Theorem1

import Mathlib.LinearAlgebra.CliffordAlgebra.Inversion

/-!
# Section 1: Countable-Dimensional Orthonormal Example

This module formalizes the Example in Section 1 of Arskyi and Bezushchak
(`arXiv:2602.03993`, `V3__1_.tex` lines 209--219): on a countable-dimensional space `ℕ →₀ F`
equipped with the standard orthonormal quadratic form `f(x) = ∑ n, x(n)^2` and orthonormal basis
`v₁, v₂, ...` (`Finsupp.single 0 1, Finsupp.single 1 1, ...`), the orthogonal linear
transformation `φ` defined by `φ(v₁) = v₁` and `φ(vᵢ) = -vᵢ` for `i ≥ 2` satisfies:

* `dim_F(V / V(-1)) = 1`;
* `det(φ|_{V / V(-1)}) = 1`;
* `[φ](a) = v₁⁻¹ * a * v₁` for every `a ∈ Cl(V, f)`, so `[φ]` is inner (realizing case (2) of
  Theorem 1).

## Main declarations

* `Papers.arxiv_2602_03993.stdOrthonormalForm`: the standard orthonormal quadratic form on
  `ℕ →₀ F`, with `stdOrthonormalForm_nondegenerate`.
* `Papers.arxiv_2602_03993.exampleBasis`: the explicit countable orthonormal basis
  `v₁, v₂, ...` of `ℕ →₀ F`, with `exampleBasis_apply` and `exampleBasis_orthonormal`.
* `Papers.arxiv_2602_03993.exampleIsometry`: the orthogonal transformation fixing `v₁` and
  negating `vᵢ` for `i ≥ 2`.
* `Papers.arxiv_2602_03993.exampleIsometry_finrank_quotient_eigenspace_neg_one`:
  `dim_F((ℕ →₀ F) ⧸ V(-1)) = 1`.
* `Papers.arxiv_2602_03993.exampleIsometry_det_mapQ_eigenspace_neg_one`:
  `det(φ|_{V / V(-1)}) = 1`.
* `Papers.arxiv_2602_03993.exampleIsometry_equivOfIsometry_eq_conj`:
  `equivOfIsometry exampleIsometry a = v₁⁻¹ * a * v₁` for all `a`.
* `Papers.arxiv_2602_03993.exampleIsometry_isInner`: `IsInner (equivOfIsometry exampleIsometry)`.
* `Papers.arxiv_2602_03993.exampleIsometry_satisfies_theorem1_hypotheses`: non-degenerate
  joint-hypothesis witness over `AlgebraicClosure ℚ` realizing case (2) of Theorem 1.

Source correspondence: Example (`V3__1_.tex` lines 209--219) of `arXiv:2602.03993`.

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2602_03993

open CliffordAlgebra

section ExampleData

private def stdDot {F : Type*} [Field F] (x y : ℕ →₀ F) : F :=
  x.sum fun n c ↦ c * y n

private theorem stdDot_add_left {F : Type*} [Field F] (x₁ x₂ y : ℕ →₀ F) :
    stdDot (x₁ + x₂) y = stdDot x₁ y + stdDot x₂ y :=
  Finsupp.sum_add_index' (fun _ ↦ by ring) (fun _ _ _ ↦ by ring)

private theorem stdDot_smul_left {F : Type*} [Field F] (a : F) (x y : ℕ →₀ F) :
    stdDot (a • x) y = a * stdDot x y := by
  change (a • x).sum (fun n c ↦ c * y n) = a * x.sum (fun n c ↦ c * y n)
  rw [Finsupp.sum_smul_index' (fun _ ↦ by ring)]
  simp only [Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

private theorem stdDot_symm {F : Type*} [Field F] (x y : ℕ →₀ F) :
    stdDot x y = stdDot y x := by
  classical
  let s : Finset ℕ := x.support ∪ y.support
  have hx : stdDot x y = ∑ n ∈ s, x n * y n :=
    Finsupp.sum_of_support_subset x Finset.subset_union_left _ (fun _ _ ↦ by ring)
  have hy : stdDot y x = ∑ n ∈ s, y n * x n :=
    Finsupp.sum_of_support_subset y Finset.subset_union_right _ (fun _ _ ↦ by ring)
  rw [hx, hy]
  refine Finset.sum_congr rfl fun n _ ↦ mul_comm _ _

private theorem stdDot_single_single_of_ne {F : Type*} [Field F] {m n : ℕ} (hmn : m ≠ n) :
    stdDot (Finsupp.single m (1 : F)) (Finsupp.single n 1) = 0 := by
  change (Finsupp.single m (1 : F)).sum (fun k c ↦ c * (Finsupp.single n (1 : F)) k) = 0
  rw [Finsupp.sum_eq_single m]
  · simp [hmn]
  · intro k _ hkm
    rw [Finsupp.single_eq_of_ne hkm, zero_mul]
  · intro _
    simp

private theorem polar_stdDot_self {F : Type*} [Field F] (x y : ℕ →₀ F) :
    QuadraticMap.polar (fun z : ℕ →₀ F ↦ stdDot z z) x y = 2 * stdDot x y := by
  change stdDot (x + y) (x + y) - stdDot x x - stdDot y y = 2 * stdDot x y
  rw [stdDot_add_left, stdDot_symm x (x + y), stdDot_add_left,
    stdDot_symm y (x + y), stdDot_add_left, stdDot_symm y x]
  ring

/-- The standard orthonormal quadratic form `f(x) = ∑ n, x(n)^2` on the countable-dimensional
coordinate space `ℕ →₀ F`. -/
noncomputable def stdOrthonormalForm {F : Type*} [Field F] : QuadraticForm F (ℕ →₀ F) :=
  QuadraticMap.ofPolar
    (fun x ↦ stdDot x x)
    (fun a x ↦ by
      rw [stdDot_smul_left, stdDot_symm x (a • x), stdDot_smul_left]
      simp only [smul_eq_mul]
      ring)
    (fun x₁ x₂ y ↦ by
      rw [polar_stdDot_self, polar_stdDot_self, polar_stdDot_self, stdDot_add_left, mul_add])
    (fun a x y ↦ by
      rw [polar_stdDot_self, polar_stdDot_self, stdDot_smul_left, smul_eq_mul]
      ring)

theorem stdOrthonormalForm_apply {F : Type*} [Field F] (x : ℕ →₀ F) :
    stdOrthonormalForm x = x.sum fun n c ↦ c * x n := by
  simp [stdOrthonormalForm, stdDot]

@[simp]
theorem stdOrthonormalForm_single_one {F : Type*} [Field F] (n : ℕ) :
    stdOrthonormalForm (Finsupp.single n (1 : F)) = 1 := by
  simp [stdOrthonormalForm_apply]

theorem polar_stdOrthonormalForm {F : Type*} [Field F] (x y : ℕ →₀ F) :
    QuadraticMap.polar (stdOrthonormalForm (F := F)) x y = 2 * (x.sum fun n c ↦ c * y n) :=
  polar_stdDot_self x y

/-- Explicit countable orthonormal basis `v₁, v₂, ...` (`Finsupp.single 0 1, Finsupp.single 1 1`,
...) of `ℕ →₀ F`. -/
noncomputable abbrev exampleBasis (F : Type*) [Field F] : Module.Basis ℕ F (ℕ →₀ F) :=
  Finsupp.basisSingleOne

/-- Coordinate characterization `exampleBasis F n = Finsupp.single n 1` of the `n`-th basis
vector. -/
theorem exampleBasis_apply (F : Type*) [Field F] (n : ℕ) :
    exampleBasis F n = Finsupp.single n 1 := by
  simp [Finsupp.coe_basisSingleOne]

/-- The explicit basis `exampleBasis F` of `ℕ →₀ F` is orthonormal with respect to
`stdOrthonormalForm`. -/
theorem exampleBasis_orthonormal (F : Type*) [Field F] :
    (∀ n : ℕ, stdOrthonormalForm (exampleBasis F n) = 1) ∧
      (∀ m n : ℕ, m ≠ n →
        (stdOrthonormalForm (F := F)).IsOrtho (exampleBasis F m) (exampleBasis F n)) := by
  refine ⟨fun n ↦ by rw [exampleBasis_apply, stdOrthonormalForm_single_one], fun m n hmn ↦ ?_⟩
  rw [← QuadraticMap.isOrtho_polarBilin, exampleBasis_apply, exampleBasis_apply]
  change QuadraticMap.polar (stdOrthonormalForm (F := F))
    (Finsupp.single m (1 : F)) (Finsupp.single n 1) = 0
  rw [polar_stdOrthonormalForm]
  exact mul_eq_zero_of_right 2 (stdDot_single_single_of_ne hmn)

/-- The coordinate space `ℕ →₀ F` is infinite-dimensional. -/
theorem not_finite_finsupp_nat (F : Type*) [Field F] : ¬ Module.Finite F (ℕ →₀ F) := by
  intro hfin
  have hfin_nat : Finite ℕ := Module.Finite.finite_basis (exampleBasis F)
  exact not_finite ℕ

/-- The standard orthonormal quadratic form on `ℕ →₀ F` is nondegenerate when `2 ≠ 0`. -/
theorem stdOrthonormalForm_nondegenerate {F : Type*} [Field F] [NeZero (2 : F)] :
    (stdOrthonormalForm (F := F)).Nondegenerate := by
  rw [nondegenerate_iff_forall_polar_eq_zero]
  intro x hx
  ext n
  have h0 := hx (Finsupp.single n 1)
  rw [polar_stdOrthonormalForm] at h0
  have hdot : (x.sum fun m c ↦ c * (Finsupp.single n (1 : F)) m) = x n := by
    rw [Finsupp.sum_eq_single n]
    · simp
    · intro m _ hm
      rw [Finsupp.single_eq_of_ne hm, mul_zero]
    · intro _
      simp
  rw [hdot] at h0
  exact (mul_eq_zero.mp h0).resolve_left (NeZero.ne 2)

/-- Sign function `n ↦ if n = 0 then 1 else -1` defining the reflection in the Example of
`arXiv:2602.03993`. -/
def exampleSign {F : Type*} [Field F] (n : ℕ) : F :=
  if n = 0 then 1 else -1

@[simp]
theorem exampleSign_zero {F : Type*} [Field F] : exampleSign (F := F) 0 = 1 := by
  simp [exampleSign]

@[simp]
theorem exampleSign_of_ne_zero {F : Type*} [Field F] {n : ℕ} (hn : n ≠ 0) :
    exampleSign (F := F) n = -1 := by
  simp [exampleSign, hn]

private theorem exampleSign_mul_self {F : Type*} [Field F] (n : ℕ) :
    exampleSign n * exampleSign n = (1 : F) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn]

private theorem exampleSign_ne_zero {F : Type*} [Field F] (n : ℕ) :
    (exampleSign n : F) ≠ 0 := by
  intro h0
  have h1 := exampleSign_mul_self (F := F) n
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

private def exampleLinearMap {F : Type*} [Field F] : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F) where
  toFun x :=
    { support := x.support
      toFun := fun n ↦ exampleSign n * x n
      mem_support_toFun := fun n ↦ by
        simp [exampleSign_ne_zero n] }
  map_add' x y := by
    ext n
    simp only [Finsupp.coe_mk, Finsupp.coe_add, Pi.add_apply]
    ring
  map_smul' a x := by
    ext n
    simp only [Finsupp.coe_mk, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp]
private theorem exampleLinearMap_apply {F : Type*} [Field F] (x : ℕ →₀ F) (n : ℕ) :
    exampleLinearMap x n = exampleSign n * x n :=
  rfl

private theorem exampleLinearMap_involutive {F : Type*} [Field F] (x : ℕ →₀ F) :
    exampleLinearMap (exampleLinearMap x) = x := by
  ext n
  simp only [exampleLinearMap_apply, ← mul_assoc, exampleSign_mul_self, one_mul]

/-- The orthogonal linear transformation `φ` of `ℕ →₀ F` from the Example in `arXiv:2602.03993`,
fixing `v₁ = Finsupp.single 0 1` and negating `vᵢ = Finsupp.single (i - 1) 1` for `i ≥ 2`. -/
def exampleIsometry {F : Type*} [Field F] :
    (stdOrthonormalForm (F := F)).IsometryEquiv stdOrthonormalForm where
  toLinearEquiv :=
    { exampleLinearMap with
      invFun := exampleLinearMap
      left_inv := exampleLinearMap_involutive
      right_inv := exampleLinearMap_involutive }
  map_app' x := by
    change stdOrthonormalForm (exampleLinearMap x) = stdOrthonormalForm x
    simp only [stdOrthonormalForm_apply, exampleLinearMap_apply, Finsupp.sum]
    have hsupp : (exampleLinearMap x).support = x.support := rfl
    rw [hsupp]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    calc (exampleSign n * x n) * (exampleSign n * x n)
        = (exampleSign n * exampleSign n) * (x n * x n) := by ring
      _ = x n * x n := by rw [exampleSign_mul_self, one_mul]

@[simp]
theorem exampleIsometry_apply_coord {F : Type*} [Field F] (x : ℕ →₀ F) (n : ℕ) :
    exampleIsometry x n = exampleSign n * x n :=
  (rfl)

/-- Action of `exampleIsometry` on the first basis vector `v₁ = Finsupp.single 0 1`. -/
@[simp]
theorem exampleIsometry_single_zero {F : Type*} [Field F] :
    exampleIsometry (Finsupp.single 0 (1 : F)) = Finsupp.single 0 1 := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [exampleIsometry_apply_coord, Finsupp.single_eq_of_ne hn, mul_zero]

/-- Action of `exampleIsometry` on subsequent basis vectors `v_{k+2} = Finsupp.single (k + 1) 1`. -/
@[simp]
theorem exampleIsometry_single_succ {F : Type*} [Field F] (k : ℕ) :
    exampleIsometry (Finsupp.single (k + 1) (1 : F)) = -(Finsupp.single (k + 1) 1) := by
  ext n
  rcases eq_or_ne n (k + 1) with rfl | hn
  · simp
  · rw [exampleIsometry_apply_coord, Finsupp.single_eq_of_ne hn, mul_zero,
      Finsupp.neg_apply, Finsupp.single_eq_of_ne hn, neg_zero]

/-- The hyperplane `{x : ℕ →₀ F | x 0 = 0}` of sequences vanishing at index `0`. -/
def coordZeroKer (F : Type*) [Field F] : Submodule F (ℕ →₀ F) where
  carrier := {x | x 0 = 0}
  zero_mem' := rfl
  add_mem' {x y} hx hy := by
    change x 0 = 0 at hx
    change y 0 = 0 at hy
    change (x + y) 0 = 0
    simp [hx, hy]
  smul_mem' a {x} hx := by
    change x 0 = 0 at hx
    change (a • x) 0 = 0
    simp [hx]

private theorem coordZeroKer_eq_ker_lapply (F : Type*) [Field F] :
    coordZeroKer F = LinearMap.ker (Finsupp.lapply (0 : ℕ) : (ℕ →₀ F) →ₗ[F] F) :=
  rfl

/-- The `(-1)`-eigenspace of `exampleIsometry` is the hyperplane `{x | x 0 = 0}`. -/
theorem exampleIsometry_eigenspace_neg_one {F : Type*} [Field F] [NeZero (2 : F)] :
    Module.End.eigenspace (exampleIsometry (F := F)).toLinearMap (-1) =
      LinearMap.ker (Finsupp.lapply (0 : ℕ)) := by
  ext x
  rw [Module.End.mem_eigenspace_iff, LinearMap.mem_ker, Finsupp.lapply_apply]
  change exampleIsometry x = (-1 : F) • x ↔ x 0 = 0
  constructor
  · intro h
    have h0 := DFunLike.congr_fun h 0
    simp only [exampleIsometry_apply_coord, exampleSign_zero, one_mul, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, neg_one_mul] at h0
    have h2 : (2 : F) * x 0 = 0 := by
      calc (2 : F) * x 0 = x 0 - (-x 0) := by ring
        _ = 0 := sub_eq_zero.mpr h0
    exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne 2)
  · intro hx0
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hx0]
    · simp [hn]

/-- `dim_F(V / V(-1)) = 1` in the Example of `arXiv:2602.03993`. -/
theorem exampleIsometry_finrank_quotient_eigenspace_neg_one {F : Type*} [Field F]
    [NeZero (2 : F)] :
    Module.finrank F
      ((ℕ →₀ F) ⧸ Module.End.eigenspace (exampleIsometry (F := F)).toLinearMap (-1)) = 1 := by
  rw [exampleIsometry_eigenspace_neg_one]
  have hsurj : Function.Surjective (Finsupp.lapply (0 : ℕ) : (ℕ →₀ F) →ₗ[F] F) :=
    fun c ↦ ⟨Finsupp.single 0 c, by simp⟩
  let e := LinearMap.quotKerEquivOfSurjective (Finsupp.lapply (0 : ℕ)) hsurj
  rw [e.finrank_eq, Module.finrank_self]

private theorem det_mapQ_eq_one_of_eq_coordZeroKer {F : Type*} [Field F]
    (K : Submodule F (ℕ →₀ F)) (hK : K = coordZeroKer F)
    (T : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F))
    (hinv : K ≤ K.comap T)
    (h0 : T (Finsupp.single 0 1) = Finsupp.single 0 1) :
    LinearMap.det (Submodule.mapQ K K T hinv) = 1 := by
  have hinv' : coordZeroKer F ≤ (coordZeroKer F).comap T := hK ▸ hinv
  let e : ((ℕ →₀ F) ⧸ K) ≃ₗ[F] ((ℕ →₀ F) ⧸ coordZeroKer F) :=
    Submodule.quotEquivOfEq K (coordZeroKer F) hK
  have hconj :
      e.conj (Submodule.mapQ K K T hinv) =
        Submodule.mapQ (coordZeroKer F) (coordZeroKer F) T hinv' := by
    refine LinearMap.ext fun z ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rfl
  rw [← LinearMap.det_conj _ e]
  change LinearMap.det (e.conj (K.mapQ K T hinv)) = 1
  rw [hconj]
  have hmap_id : Submodule.mapQ (coordZeroKer F) (coordZeroKer F) T hinv' = LinearMap.id := by
    ext n
    rcases n with _ | k
    · simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Finsupp.lsingle_apply,
        Submodule.mapQ_apply, LinearMap.id_apply]
      exact congrArg (Submodule.Quotient.mk (p := coordZeroKer F)) h0
    · have hmem : Finsupp.single (k + 1) (1 : F) ∈ coordZeroKer F := by
        change (Finsupp.single (k + 1) (1 : F)) 0 = 0
        exact Finsupp.single_eq_of_ne (Nat.succ_ne_zero k).symm
      have hq0 :
          (Submodule.Quotient.mk (p := coordZeroKer F) (Finsupp.single (k + 1) (1 : F))) = 0 :=
        (Submodule.Quotient.mk_eq_zero (coordZeroKer F)).mpr hmem
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Finsupp.lsingle_apply, hq0, map_zero]
  rw [hmap_id, LinearMap.det_id]

/-- Invariance of the `(-1)`-eigenspace `{x | x 0 = 0}` under `exampleIsometry`. -/
theorem exampleIsometry_coordZeroKer_invariant {F : Type*} [Field F] :
    coordZeroKer F ≤ (coordZeroKer F).comap (exampleIsometry (F := F)).toLinearMap := by
  intro x hx
  change (exampleIsometry (F := F)) x 0 = 0
  simp [show x 0 = 0 from hx]

/-- `det(φ|_{V / coordZeroKer F}) = 1` in the Example of `arXiv:2602.03993`. -/
theorem exampleIsometry_det_mapQ_coordZeroKer {F : Type*} [Field F] :
    LinearMap.det
      (Submodule.mapQ (coordZeroKer F) (coordZeroKer F)
        (exampleIsometry (F := F)).toLinearMap
        (exampleIsometry_coordZeroKer_invariant (F := F))) = 1 :=
  det_mapQ_eq_one_of_eq_coordZeroKer (coordZeroKer F) rfl
    (exampleIsometry (F := F)).toLinearMap
    (exampleIsometry_coordZeroKer_invariant (F := F))
    (exampleIsometry_single_zero (F := F))

/-- `det(φ|_{V / V(-1)}) = 1` in the Example of `arXiv:2602.03993`, matching Theorem 1's quotient
`V ⧸ V(-1)` verbatim. -/
theorem exampleIsometry_det_mapQ_eigenspace_neg_one {F : Type*} [Field F] [NeZero (2 : F)] :
    LinearMap.det
      (Submodule.mapQ (Module.End.eigenspace (exampleIsometry (F := F)).toLinearMap (-1))
        (Module.End.eigenspace (exampleIsometry (F := F)).toLinearMap (-1))
        (exampleIsometry (F := F)).toLinearMap
        (eigenspace_invariant (exampleIsometry (F := F)).toLinearMap (-1))) = 1 :=
  det_mapQ_eq_one_of_eq_coordZeroKer _ (exampleIsometry_eigenspace_neg_one (F := F))
    (exampleIsometry (F := F)).toLinearMap
    (eigenspace_invariant (exampleIsometry (F := F)).toLinearMap (-1))
    (exampleIsometry_single_zero (F := F))

/-- The first basis vector `v₁ = ι f (Finsupp.single 0 1)` is a unit in `Cl(V, f)` whose square
is `1`. -/
noncomputable def exampleUnitV1 {F : Type*} [Field F] :
    (CliffordAlgebra (stdOrthonormalForm (F := F)))ˣ :=
  (isUnit_ι_of_isUnit (stdOrthonormalForm (F := F))
    (by simp [stdOrthonormalForm_single_one] :
      IsUnit (stdOrthonormalForm (F := F) (Finsupp.single 0 (1 : F))))).unit

theorem exampleUnitV1_val {F : Type*} [Field F] :
    (exampleUnitV1 (F := F) : CliffordAlgebra (stdOrthonormalForm (F := F))) =
      ι (stdOrthonormalForm (F := F)) (Finsupp.single 0 (1 : F)) :=
  (rfl)

theorem exampleUnitV1_inv_val {F : Type*} [Field F] :
    ((↑(exampleUnitV1 (F := F))⁻¹ : CliffordAlgebra (stdOrthonormalForm (F := F)))) =
      ι (stdOrthonormalForm (F := F)) (Finsupp.single 0 (1 : F)) := by
  have hsq :
      (exampleUnitV1 (F := F) : CliffordAlgebra (stdOrthonormalForm (F := F))) *
        (exampleUnitV1 (F := F) : CliffordAlgebra (stdOrthonormalForm (F := F))) = 1 := by
    rw [exampleUnitV1_val, ι_sq_scalar, stdOrthonormalForm_single_one, map_one]
  calc (↑(exampleUnitV1 (F := F))⁻¹ : CliffordAlgebra (stdOrthonormalForm (F := F)))
      = 1 * (↑(exampleUnitV1 (F := F))⁻¹ : CliffordAlgebra (stdOrthonormalForm (F := F))) :=
        (one_mul _).symm
    _ = ((exampleUnitV1 (F := F) : CliffordAlgebra (stdOrthonormalForm (F := F))) *
          (exampleUnitV1 (F := F) : CliffordAlgebra (stdOrthonormalForm (F := F)))) *
          (↑(exampleUnitV1 (F := F))⁻¹ : CliffordAlgebra (stdOrthonormalForm (F := F))) := by
        rw [← hsq]
    _ = (exampleUnitV1 (F := F) : CliffordAlgebra (stdOrthonormalForm (F := F))) := by
        rw [mul_assoc, Units.mul_inv, mul_one]

/-- Conjugation formula `[φ](a) = v₁⁻¹ * a * v₁` from the Example in `arXiv:2602.03993`. -/
theorem exampleIsometry_equivOfIsometry_eq_conj {F : Type*} [Field F]
    (a : CliffordAlgebra (stdOrthonormalForm (F := F))) :
    equivOfIsometry (exampleIsometry (F := F)) a =
      (↑(exampleUnitV1 (F := F))⁻¹ : CliffordAlgebra (stdOrthonormalForm (F := F))) * a *
        ι (stdOrthonormalForm (F := F)) (Finsupp.single 0 (1 : F)) := by
  let x : (CliffordAlgebra (stdOrthonormalForm (F := F)))ˣ := exampleUnitV1
  suffices h : (equivOfIsometry (exampleIsometry (F := F))).toAlgHom =
      { toRingHom :=
          { toFun := fun b ↦
              (↑x⁻¹ : CliffordAlgebra (stdOrthonormalForm (F := F))) * b *
                (x : CliffordAlgebra (stdOrthonormalForm (F := F)))
            map_one' := by simp
            map_mul' := fun b c ↦ by
              simp only [mul_assoc]
              congr 2
              rw [← mul_assoc (x : CliffordAlgebra (stdOrthonormalForm (F := F))),
                Units.mul_inv, one_mul]
            map_zero' := by simp
            map_add' := fun b c ↦ by simp only [mul_add, add_mul] }
        commutes' := fun r ↦ by
          dsimp only
          rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one,
            Units.inv_mul] } from
    AlgHom.congr_fun h a
  apply CliffordAlgebra.hom_ext
  ext n
  change equivOfIsometry (exampleIsometry (F := F))
      (ι (stdOrthonormalForm (F := F)) (Finsupp.single n (1 : F))) =
    (↑x⁻¹ : CliffordAlgebra (stdOrthonormalForm (F := F))) *
      ι (stdOrthonormalForm (F := F)) (Finsupp.single n (1 : F)) *
      (x : CliffordAlgebra (stdOrthonormalForm (F := F)))
  rcases n with _ | k
  · rw [equivOfIsometry_apply, map_apply_ι]
    change ι (stdOrthonormalForm (F := F)) (exampleIsometry (Finsupp.single 0 (1 : F))) = _
    rw [exampleIsometry_single_zero, exampleUnitV1_inv_val, exampleUnitV1_val]
    have hsq :
        ι (stdOrthonormalForm (F := F)) (Finsupp.single 0 (1 : F)) *
          ι (stdOrthonormalForm (F := F)) (Finsupp.single 0 (1 : F)) = 1 := by
      rw [ι_sq_scalar, stdOrthonormalForm_single_one, map_one]
    rw [hsq, one_mul]
  · rw [equivOfIsometry_apply, map_apply_ι]
    change ι (stdOrthonormalForm (F := F)) (exampleIsometry (Finsupp.single (k + 1) (1 : F))) = _
    rw [exampleIsometry_single_succ, map_neg, exampleUnitV1_inv_val, exampleUnitV1_val]
    have hortho :
        QuadraticMap.polar (stdOrthonormalForm (F := F))
          (Finsupp.single 0 (1 : F)) (Finsupp.single (k + 1) (1 : F)) = 0 := by
      rw [polar_stdOrthonormalForm]
      have hdot :
          ((Finsupp.single 0 (1 : F)).sum fun m c ↦
            c * (Finsupp.single (k + 1) (1 : F)) m) = 0 :=
        stdDot_single_single_of_ne (Nat.succ_ne_zero k).symm
      rw [hdot, mul_zero]
    have hanti :
        ι (stdOrthonormalForm (F := F)) (Finsupp.single 0 (1 : F)) *
          ι (stdOrthonormalForm (F := F)) (Finsupp.single (k + 1) (1 : F)) =
        -(ι (stdOrthonormalForm (F := F)) (Finsupp.single (k + 1) (1 : F)) *
          ι (stdOrthonormalForm (F := F)) (Finsupp.single 0 (1 : F))) :=
      eq_neg_of_add_eq_zero_left
        ((ι_mul_ι_add_swap _ _).trans (by rw [hortho, map_zero]))
    have hsq :
        ι (stdOrthonormalForm (F := F)) (Finsupp.single 0 (1 : F)) *
          ι (stdOrthonormalForm (F := F)) (Finsupp.single 0 (1 : F)) = 1 := by
      rw [ι_sq_scalar, stdOrthonormalForm_single_one, map_one]
    calc -(ι (stdOrthonormalForm (F := F)) (Finsupp.single (k + 1) (1 : F)))
        = -(ι (stdOrthonormalForm (F := F)) (Finsupp.single (k + 1) (1 : F)) * 1) := by
          rw [mul_one]
      _ = -(ι (stdOrthonormalForm (F := F)) (Finsupp.single (k + 1) (1 : F)) *
            (ι (stdOrthonormalForm (F := F)) (Finsupp.single 0 (1 : F)) *
              ι (stdOrthonormalForm (F := F)) (Finsupp.single 0 (1 : F)))) := by rw [← hsq]
      _ = (-(ι (stdOrthonormalForm (F := F)) (Finsupp.single (k + 1) (1 : F)) *
              ι (stdOrthonormalForm (F := F)) (Finsupp.single 0 (1 : F)))) *
            ι (stdOrthonormalForm (F := F)) (Finsupp.single 0 (1 : F)) := by
          rw [← mul_assoc, neg_mul]
      _ = ι (stdOrthonormalForm (F := F)) (Finsupp.single 0 (1 : F)) *
            ι (stdOrthonormalForm (F := F)) (Finsupp.single (k + 1) (1 : F)) *
            ι (stdOrthonormalForm (F := F)) (Finsupp.single 0 (1 : F)) := by rw [← hanti]

/-- The Bogolyubov automorphism `equivOfIsometry exampleIsometry` is inner. -/
theorem exampleIsometry_isInner {F : Type*} [Field F] :
    IsInner (equivOfIsometry (exampleIsometry (F := F))) := by
  rw [isInner_def]
  refine ⟨(exampleUnitV1 (F := F))⁻¹, fun a ↦ ?_⟩
  rw [inv_inv, exampleIsometry_equivOfIsometry_eq_conj, exampleUnitV1_val]

/-- `-exampleIsometry` is finitary when `2 ≠ 0`. -/
theorem exampleIsometry_negSelf_isFinitary {F : Type*} [Field F] [NeZero (2 : F)] :
    IsFinitary (negSelf (exampleIsometry (F := F))).toLinearMap := by
  rw [isFinitary_def, toLinearMap_negSelf, eigenspace_neg_one_eq_neg_eigenspace_one]
  exact Module.finite_of_finrank_pos
    (by rw [exampleIsometry_finrank_quotient_eigenspace_neg_one]; exact Nat.one_pos)

/-- `exampleIsometry` is not equal to `-Id` when `2 ≠ 0`. -/
theorem exampleIsometry_ne_negSelf_refl {F : Type*} [Field F] [NeZero (2 : F)] :
    exampleIsometry (F := F) ≠ negSelf (QuadraticMap.IsometryEquiv.refl stdOrthonormalForm) := by
  rw [ne_eq, eq_negSelf_refl_iff]
  intro h
  have h0 := DFunLike.congr_fun (LinearMap.congr_fun h (Finsupp.single 0 (1 : F))) 0
  change (exampleIsometry (Finsupp.single 0 (1 : F))) 0 = (-(Finsupp.single 0 (1 : F))) 0 at h0
  simp only [exampleIsometry_single_zero, Finsupp.neg_apply, Finsupp.single_eq_same] at h0
  have h2 : (2 : F) = 0 := by
    calc (2 : F) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 + (-1) := by rw [← h0]
      _ = 0 := add_neg_cancel 1
  exact NeZero.ne 2 h2

/-- Non-degenerate joint-hypothesis witness for Theorem 1 (`bogolyubov_isInner_iff_of_isAlgClosed`,
case (2)): over `AlgebraicClosure ℚ`, the countable-dimensional quadratic space
`(ℕ →₀ AlgebraicClosure ℚ, stdOrthonormalForm)` and the isometry `exampleIsometry` simultaneously
satisfy all hypotheses and case (2) conditions of Theorem 1, and `equivOfIsometry exampleIsometry`
is inner. -/
theorem exampleIsometry_satisfies_theorem1_hypotheses :
    ¬ Module.Finite (AlgebraicClosure ℚ) (ℕ →₀ AlgebraicClosure ℚ) ∧
      (stdOrthonormalForm (F := AlgebraicClosure ℚ)).Nondegenerate ∧
      IsFinitary (negSelf (exampleIsometry (F := AlgebraicClosure ℚ))).toLinearMap ∧
      exampleIsometry (F := AlgebraicClosure ℚ) ≠
        negSelf (QuadraticMap.IsometryEquiv.refl stdOrthonormalForm) ∧
      1 ≤ Module.finrank (AlgebraicClosure ℚ)
        ((ℕ →₀ AlgebraicClosure ℚ) ⧸
          Module.End.eigenspace (exampleIsometry (F := AlgebraicClosure ℚ)).toLinearMap (-1)) ∧
      (-1 : AlgebraicClosure ℚ) ^ Module.finrank (AlgebraicClosure ℚ)
          ((ℕ →₀ AlgebraicClosure ℚ) ⧸
            Module.End.eigenspace (exampleIsometry (F := AlgebraicClosure ℚ)).toLinearMap (-1)) *
        LinearMap.det
          (Submodule.mapQ
            (Module.End.eigenspace (exampleIsometry (F := AlgebraicClosure ℚ)).toLinearMap (-1))
            (Module.End.eigenspace (exampleIsometry (F := AlgebraicClosure ℚ)).toLinearMap (-1))
            (exampleIsometry (F := AlgebraicClosure ℚ)).toLinearMap
            (eigenspace_invariant (exampleIsometry (F := AlgebraicClosure ℚ)).toLinearMap (-1))) =
        -1 ∧
      IsInner (equivOfIsometry (exampleIsometry (F := AlgebraicClosure ℚ))) := by
  let F := AlgebraicClosure ℚ
  have hinf : ¬ Module.Finite F (ℕ →₀ F) := not_finite_finsupp_nat F
  have hnd : (stdOrthonormalForm (F := F)).Nondegenerate := stdOrthonormalForm_nondegenerate
  have hfin : IsFinitary (negSelf (exampleIsometry (F := F))).toLinearMap :=
    exampleIsometry_negSelf_isFinitary
  have hne : exampleIsometry (F := F) ≠
      negSelf (QuadraticMap.IsometryEquiv.refl stdOrthonormalForm) :=
    exampleIsometry_ne_negSelf_refl
  have hdim : 1 ≤ Module.finrank F
      ((ℕ →₀ F) ⧸ Module.End.eigenspace (exampleIsometry (F := F)).toLinearMap (-1)) := by
    rw [exampleIsometry_finrank_quotient_eigenspace_neg_one]
  have hdet : (-1 : F) ^ Module.finrank F
        ((ℕ →₀ F) ⧸ Module.End.eigenspace (exampleIsometry (F := F)).toLinearMap (-1)) *
      LinearMap.det
        (Submodule.mapQ
          (Module.End.eigenspace (exampleIsometry (F := F)).toLinearMap (-1))
          (Module.End.eigenspace (exampleIsometry (F := F)).toLinearMap (-1))
          (exampleIsometry (F := F)).toLinearMap
          (eigenspace_invariant (exampleIsometry (F := F)).toLinearMap (-1))) = -1 := by
    rw [exampleIsometry_finrank_quotient_eigenspace_neg_one,
      exampleIsometry_det_mapQ_eigenspace_neg_one, pow_one, mul_one]
  have hinner : IsInner (equivOfIsometry (exampleIsometry (F := F))) :=
    (bogolyubov_isInner_iff_of_isAlgClosed hinf hnd (exampleIsometry (F := F))).mpr
      (Or.inr ⟨hfin, hne, hdim, hdet⟩)
  exact ⟨hinf, hnd, hfin, hne, hdim, hdet, hinner⟩

end ExampleData

end Papers.arxiv_2602_03993
