module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Boolean degree one functions
   on the Grassmann scheme", arXiv:2606.23465, https://arxiv.org/abs/2606.23465. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.GrassmannSpace
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.Data.Matrix.Mul

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Boolean Degree One Functions on the Grassmann Scheme

This module develops the foundational objects, duality theory, algebraic representations, and
subspace-restriction machinery for Boolean degree one functions on the Grassmann scheme $J_q(n, k)$
over a finite field $F$, formalizing Section 1, Definition 1.1 (`exposition.tex:69-77`), and the
duality and subspace-restriction prerequisites of Section 4 of `arXiv:2606.23465v2`.

## Main declarations

- **Grassmann schemes and projective points**: `GrassmannScheme`, `GrassmannPoint`, `spanPoint`,
  `pointEquivProjectivization`, `exists_rep_point`.
- **Orthogonal complements and Grassmann duality**: `orthSubmodule`, `finrank_orthSubmodule`,
  `orthSubmodule_orthSubmodule`, `dualSlice`, `dualFun`, `AreOrthogonal`, `dualFun_xPoint`,
  `dualFun_yPoint`.
- **Point and hyperplane indicators**: `xPoint`, `yPoint`, `sum_xPoint_eq_qBinom`,
  `yPoint_eq_one_sub_inv_mul_sum_xPoint`.
- **Boolean degree one and trivial functions**: `IsBoolean`, `IsDegreeOne`, `IsTrivial`,
  `IsDegreeOneTrivial`, closure properties under complementation and duality, and `dot_duality`.
- **Subspace restriction helpers**: `SubspaceGrassmann`, `embedSlice`, `restrictToSubspace`,
  `subspaceSliceEquiv`, `isBoolean_restrictToSubspace`, `isDegreeOne_restrictToSubspace`.

## Source correspondence

From `exposition.tex` (`arXiv:2606.23465v2`):
- Section 1: Grassmann scheme $J_q(n, k)$, points $x_p$, dual
  indicators $y_r$, Boolean and degree-one functions, $\sum_p x_p = \binom{k}{1}_q$, the
  representation of $y_r$ in terms of $x_p$, and the duality $f \mapsto f^\perp$.
- Definition 1.1 (`exposition.tex:69-77`): `IsTrivial` and `IsDegreeOneTrivial`.
- Section 4: `dot_duality` and subspace
  restriction machinery `restrictToSubspace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23465

open scoped BigOperators

section GrassmannPoints

/-- The Grassmann scheme $J_q(n, k)$ of $k$-dimensional subspaces of $F^n$. -/
@[nolint defsWithUnderscore]
abbrev GrassmannScheme (F : Type*) [Field F] (n k : ℕ) :=
  Grassmann.Slice F (Fin n → F) k

/-- The set of points (one-dimensional subspaces) of $F^n$. -/
@[nolint defsWithUnderscore]
abbrev GrassmannPoint (F : Type*) [Field F] (n : ℕ) :=
  Grassmann.Slice F (Fin n → F) 1

/-- The point (one-dimensional subspace) spanned by a nonzero vector `v : Fin n → F`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def spanPoint (F : Type*) [Field F] {n : ℕ} (v : Fin n → F) (hv : v ≠ 0) :
    GrassmannPoint F n :=
  ⟨Submodule.span F {v}, finrank_span_singleton hv⟩

theorem spanPoint_def (F : Type*) [Field F] {n : ℕ} (v : Fin n → F) (hv : v ≠ 0) :
    spanPoint F v hv = ⟨Submodule.span F {v}, finrank_span_singleton hv⟩ := rfl

@[simp, grind =]
theorem spanPoint_submodule (F : Type*) [Field F] {n : ℕ} (v : Fin n → F) (hv : v ≠ 0) :
    (spanPoint F v hv).1 = Submodule.span F {v} := rfl

/-- Two nonzero vectors span the same point iff one is a nonzero scalar multiple of the other. -/
theorem spanPoint_eq_iff {F : Type*} [Field F] {n : ℕ} {u v : Fin n → F} (hu : u ≠ 0)
    (hv : v ≠ 0) :
    spanPoint F u hu = spanPoint F v hv ↔ ∃ c : F, c ≠ 0 ∧ c • u = v := by
  rw [Subtype.ext_iff, spanPoint_submodule, spanPoint_submodule,
    Submodule.span_singleton_eq_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨(c : F), c.ne_zero, hc⟩
  · rintro ⟨c, hc0, hc⟩
    exact ⟨Units.mk0 c hc0, hc⟩

/-- Equivalence between `Projectivization F (Fin n → F)` and `GrassmannPoint F n`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def pointEquivProjectivization (F : Type*) [Field F] (n : ℕ) :
    Projectivization F (Fin n → F) ≃ GrassmannPoint F n :=
  Projectivization.equivSubmodule F (Fin n → F)

theorem pointEquivProjectivization_def (F : Type*) [Field F] (n : ℕ) :
    pointEquivProjectivization F n = Projectivization.equivSubmodule F (Fin n → F) := rfl

@[simp, grind =]
theorem pointEquivProjectivization_submodule {F : Type*} [Field F] {n : ℕ}
    (x : Projectivization F (Fin n → F)) :
    (pointEquivProjectivization F n x).1 = x.submodule := rfl

@[simp, grind =]
theorem submodule_pointEquivProjectivization_symm {F : Type*} [Field F] {n : ℕ}
    (p : GrassmannPoint F n) :
    ((pointEquivProjectivization F n).symm p).submodule = p.1 :=
  Projectivization.submodule_mk'' p.1 p.2

@[simp, grind =]
theorem pointEquivProjectivization_mk {F : Type*} [Field F] {n : ℕ} (v : Fin n → F)
    (hv : v ≠ 0) :
    pointEquivProjectivization F n (Projectivization.mk F v hv) = spanPoint F v hv := rfl

/-- Every point `p : GrassmannPoint F n` is spanned by some nonzero vector. -/
theorem exists_rep_point {F : Type*} [Field F] {n : ℕ} (p : GrassmannPoint F n) :
    ∃ (v : Fin n → F) (hv : v ≠ 0), spanPoint F v hv = p := by
  let x := (pointEquivProjectivization F n).symm p
  refine ⟨x.rep, x.rep_ne_zero, ?_⟩
  rw [← pointEquivProjectivization_mk, Projectivization.mk_rep]
  exact (pointEquivProjectivization F n).apply_symm_apply p

end GrassmannPoints

section OrthogonalComplement

/-- The orthogonal complement of a subspace `W ≤ (Fin n → F)` with respect to the standard
dot product. -/
@[expose, nolint defsWithUnderscore]
def orthSubmodule {F : Type*} [Field F] {n : ℕ} (W : Submodule F (Fin n → F)) :
    Submodule F (Fin n → F) where
  carrier := {v | ∀ u ∈ W, u ⬝ᵥ v = 0}
  zero_mem' u _ := dotProduct_zero u
  add_mem' hv₁ hv₂ u hu := by rw [dotProduct_add, hv₁ u hu, hv₂ u hu, add_zero]
  smul_mem' c v hv u hu := by rw [dotProduct_smul, hv u hu, smul_zero]

theorem orthSubmodule_def {F : Type*} [Field F] {n : ℕ} (W : Submodule F (Fin n → F)) :
    (orthSubmodule W : Set (Fin n → F)) = {v | ∀ u ∈ W, u ⬝ᵥ v = 0} := rfl

@[simp, grind =]
theorem mem_orthSubmodule_iff {F : Type*} [Field F] {n : ℕ}
    (W : Submodule F (Fin n → F)) (v : Fin n → F) :
    v ∈ orthSubmodule W ↔ ∀ u ∈ W, u ⬝ᵥ v = 0 := Iff.rfl

theorem le_orthSubmodule_comm {F : Type*} [Field F] {n : ℕ}
    {U W : Submodule F (Fin n → F)} :
    U ≤ orthSubmodule W ↔ W ≤ orthSubmodule U := by
  refine ⟨fun h w hw u hu ↦ ?_, fun h u hu w hw ↦ ?_⟩
  · rw [dotProduct_comm]
    exact h hu w hw
  · rw [dotProduct_comm]
    exact h hw u hu

private def dotProductDualLin {F : Type*} [Field F] {n : ℕ}
    (W : Submodule F (Fin n → F)) : (Fin n → F) →ₗ[F] Module.Dual F W where
  toFun v :=
    { toFun := fun u ↦ (u : Fin n → F) ⬝ᵥ v
      map_add' := fun u₁ u₂ ↦ add_dotProduct _ _ _
      map_smul' := fun c u ↦ by simp [smul_dotProduct] }
  map_add' v₁ v₂ := by ext u; simp [dotProduct_add]
  map_smul' c v := by ext u; simp [dotProduct_smul]

private lemma ker_dotProductDualLin {F : Type*} [Field F] {n : ℕ}
    (W : Submodule F (Fin n → F)) :
    LinearMap.ker (dotProductDualLin W) = orthSubmodule W := by
  ext v
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, Subtype.forall,
    mem_orthSubmodule_iff]
  rfl

/-- Dimension of the orthogonal complement: $\dim_F(W^\perp) = n - \dim_F(W)$. -/
theorem finrank_orthSubmodule {F : Type*} [Field F] {n : ℕ} (W : Submodule F (Fin n → F)) :
    Module.finrank F (orthSubmodule W) = n - Module.finrank F W := by
  classical
  let T := dotProductDualLin W
  have hT_surj : Function.Surjective T := by
    rw [← LinearMap.dualMap_injective_iff]
    intro φ₁ φ₂ hφ
    apply (Module.evalEquiv F W).symm.injective
    apply Subtype.ext
    ext i
    have hi := LinearMap.congr_fun hφ (Pi.single i (1 : F))
    have hcomp : ∀ φ : Module.Dual F (Module.Dual F W),
        (T.dualMap φ) (Pi.single i (1 : F)) =
          (((Module.evalEquiv F W).symm φ : W) : Fin n → F) i := fun φ ↦ by
      let w := (Module.evalEquiv F W).symm φ
      have hφw : φ = Module.evalEquiv F W w := ((Module.evalEquiv F W).apply_symm_apply φ).symm
      rw [hφw, LinearMap.dualMap_apply, Module.evalEquiv_apply, Module.Dual.eval_apply]
      dsimp [T, dotProductDualLin, w]
      change (w : Fin n → F) ⬝ᵥ Pi.single i (1 : F) =
        (((Module.evalEquiv F W).symm (Module.evalEquiv F W w) : W) : Fin n → F) i
      rw [(Module.evalEquiv F W).symm_apply_apply]
      exact dotProduct_single_one (w : Fin n → F) i
    rwa [hcomp φ₁, hcomp φ₂] at hi
  have hrn := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hT_surj, finrank_top, Subspace.dual_finrank_eq,
    ker_dotProductDualLin, Module.finrank_fin_fun] at hrn
  omega

/-- Double orthogonal complement recovers the original subspace: $(W^\perp)^\perp = W$. -/
@[simp]
theorem orthSubmodule_orthSubmodule {F : Type*} [Field F] {n : ℕ}
    (W : Submodule F (Fin n → F)) :
    orthSubmodule (orthSubmodule W) = W := by
  have hle : W ≤ orthSubmodule (orthSubmodule W) := le_orthSubmodule_comm.mpr le_rfl
  have hW : Module.finrank F W ≤ n :=
    (Submodule.finrank_le W).trans_eq (Module.finrank_fin_fun F)
  have hdim : Module.finrank F (orthSubmodule (orthSubmodule W)) = Module.finrank F W := by
    rw [finrank_orthSubmodule, finrank_orthSubmodule]
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hdim.symm).symm

@[simp]
theorem orthSubmodule_le_iff_le {F : Type*} [Field F] {n : ℕ}
    {U W : Submodule F (Fin n → F)} :
    orthSubmodule U ≤ orthSubmodule W ↔ W ≤ U := by
  rw [le_orthSubmodule_comm, orthSubmodule_orthSubmodule]

theorem orthSubmodule_le_comm {F : Type*} [Field F] {n : ℕ}
    {U W : Submodule F (Fin n → F)} :
    orthSubmodule U ≤ W ↔ orthSubmodule W ≤ U := by
  nth_rw 1 [← orthSubmodule_orthSubmodule W]
  rw [orthSubmodule_le_iff_le]

@[simp]
theorem orthSubmodule_inj {F : Type*} [Field F] {n : ℕ}
    {U W : Submodule F (Fin n → F)} :
    orthSubmodule U = orthSubmodule W ↔ U = W := by
  simp only [le_antisymm_iff, orthSubmodule_le_iff_le, and_comm]

/-- Every hyperplane $W \le F^n$ of dimension $n - 1$ is the orthogonal complement of a point. -/
theorem exists_point_orthSubmodule_eq_of_finrank_eq_pred {F : Type*} [Field F] {n : ℕ}
    {W : Submodule F (Fin n → F)} (hW : Module.finrank F W = n - 1) (hn : 1 ≤ n) :
    ∃ r : GrassmannPoint F n, orthSubmodule r.1 = W := by
  refine ⟨⟨orthSubmodule W, ?_⟩, orthSubmodule_orthSubmodule W⟩
  rw [finrank_orthSubmodule, hW]
  omega

end OrthogonalComplement

section Duality

/-- Orthogonal dual of a $k$-dimensional subspace $U \in J_q(n, k)$ as an
$(n - k)$-dimensional subspace $U^\perp \in J_q(n, n - k)$. -/
@[expose, nolint defsWithUnderscore]
def dualSlice {F : Type*} [Field F] {n k : ℕ} (U : GrassmannScheme F n k) :
    GrassmannScheme F n (n - k) :=
  ⟨orthSubmodule U.1, by rw [finrank_orthSubmodule, U.2]⟩

theorem dualSlice_def {F : Type*} [Field F] {n k : ℕ} (U : GrassmannScheme F n k) :
    dualSlice U = ⟨orthSubmodule U.1, by rw [finrank_orthSubmodule, U.2]⟩ := rfl

@[simp, grind =]
theorem dualSlice_submodule {F : Type*} [Field F] {n k : ℕ} (U : GrassmannScheme F n k) :
    (dualSlice U).1 = orthSubmodule U.1 := rfl

theorem dualSlice_dualSlice_submodule {F : Type*} [Field F] {n k : ℕ}
    (U : GrassmannScheme F n k) :
    (dualSlice (dualSlice U)).1 = U.1 :=
  orthSubmodule_orthSubmodule U.1

private lemma slice_heq_cast {F : Type*} [Field F] {n k m : ℕ} (h : m = k)
    (W : GrassmannScheme F n m) (U : GrassmannScheme F n k) (hW : W.1 = U.1) :
    h ▸ W = U := by
  subst h
  exact Subtype.ext hW

theorem dualSlice_dualSlice {F : Type*} [Field F] {n k : ℕ} (hk : k ≤ n)
    (U : GrassmannScheme F n k) :
    Nat.sub_sub_self hk ▸ dualSlice (dualSlice U) = U :=
  slice_heq_cast (Nat.sub_sub_self hk) _ _ (dualSlice_dualSlice_submodule U)

/-- Dual function $f^\perp : J_q(n, n - k) \to \mathbb{R}$ defined by
$f^\perp(W) = f(W^\perp)$. -/
@[expose, nolint defsWithUnderscore]
def dualFun {F : Type*} [Field F] {n k : ℕ} (hk : k ≤ n)
    (f : GrassmannScheme F n k → ℝ) (W : GrassmannScheme F n (n - k)) : ℝ :=
  f ⟨orthSubmodule W.1, by rw [finrank_orthSubmodule, W.2, Nat.sub_sub_self hk]⟩

theorem dualFun_def {F : Type*} [Field F] {n k : ℕ} (hk : k ≤ n)
    (f : GrassmannScheme F n k → ℝ) (W : GrassmannScheme F n (n - k)) :
    dualFun hk f W =
      f ⟨orthSubmodule W.1, by rw [finrank_orthSubmodule, W.2, Nat.sub_sub_self hk]⟩ := rfl

@[simp, grind =]
theorem dualFun_apply {F : Type*} [Field F] {n k : ℕ} (hk : k ≤ n)
    (f : GrassmannScheme F n k → ℝ) (W : GrassmannScheme F n (n - k)) :
    dualFun hk f W =
      f ⟨orthSubmodule W.1, by rw [finrank_orthSubmodule, W.2, Nat.sub_sub_self hk]⟩ := rfl

theorem dualFun_dualSlice {F : Type*} [Field F] {n k : ℕ} (hk : k ≤ n)
    (f : GrassmannScheme F n k → ℝ) (U : GrassmannScheme F n k) :
    dualFun hk f (dualSlice U) = f U := by
  rw [dualFun_apply]
  congr 1
  exact Subtype.ext (orthSubmodule_orthSubmodule U.1)

theorem dualFun_dualFun {F : Type*} [Field F] {n k : ℕ} (hk : k ≤ n)
    (f : GrassmannScheme F n k → ℝ) (W : GrassmannScheme F n (n - (n - k))) :
    dualFun (Nat.sub_le n k) (dualFun hk f) W = f (Nat.sub_sub_self hk ▸ W) := by
  rw [dualFun_apply, dualFun_apply]
  congr 1
  exact (slice_heq_cast (Nat.sub_sub_self hk) W
    ⟨orthSubmodule (orthSubmodule W.1), by
      rw [finrank_orthSubmodule, finrank_orthSubmodule, W.2,
        Nat.sub_sub_self hk, Nat.sub_sub_self hk]⟩
    (orthSubmodule_orthSubmodule W.1).symm).symm

theorem dualFun_dualFun_dualSlice {F : Type*} [Field F] {n k : ℕ} (hk : k ≤ n)
    (f : GrassmannScheme F n k → ℝ) (U : GrassmannScheme F n k) :
    dualFun (Nat.sub_le n k) (dualFun hk f) (dualSlice (dualSlice U)) = f U := by
  rw [dualFun_dualSlice, dualFun_dualSlice]

end Duality

section Indicators

/-- Orthogonality relation $p \perp r$ between points `p, r : GrassmannPoint F n`. -/
@[expose, nolint defsWithUnderscore]
def AreOrthogonal {F : Type*} [Field F] {n : ℕ} (p r : GrassmannPoint F n) : Prop :=
  p.1 ≤ orthSubmodule r.1

theorem areOrthogonal_def {F : Type*} [Field F] {n : ℕ} (p r : GrassmannPoint F n) :
    AreOrthogonal p r ↔ p.1 ≤ orthSubmodule r.1 := Iff.rfl

theorem areOrthogonal_comm {F : Type*} [Field F] {n : ℕ} (p r : GrassmannPoint F n) :
    AreOrthogonal p r ↔ AreOrthogonal r p :=
  le_orthSubmodule_comm

@[simp, grind =]
theorem areOrthogonal_spanPoint_iff {F : Type*} [Field F] {n : ℕ}
    {u v : Fin n → F} (hu : u ≠ 0) (hv : v ≠ 0) :
    AreOrthogonal (spanPoint F u hu) (spanPoint F v hv) ↔ u ⬝ᵥ v = 0 := by
  rw [areOrthogonal_def, spanPoint_submodule, spanPoint_submodule,
    Submodule.span_singleton_le_iff_mem, mem_orthSubmodule_iff]
  constructor
  · intro h
    rw [dotProduct_comm]
    exact h v (Submodule.mem_span_singleton_self v)
  · intro huv w hw
    rw [Submodule.mem_span_singleton] at hw
    obtain ⟨c, rfl⟩ := hw
    rw [smul_dotProduct, dotProduct_comm, huv, smul_zero]

/-- Point containment indicator $x_p(U) = [p \le U]$ on $J_q(n, k)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def xPoint {F : Type*} [Field F] {n k : ℕ}
    (p : GrassmannPoint F n) (U : GrassmannScheme F n k) : ℝ :=
  @ite ℝ (p.1 ≤ U.1) (Classical.propDecidable _) 1 0

/-- Dual point indicator $y_r(U) = [U \le r^\perp]$ on $J_q(n, k)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def yPoint {F : Type*} [Field F] {n k : ℕ}
    (r : GrassmannPoint F n) (U : GrassmannScheme F n k) : ℝ :=
  @ite ℝ (U.1 ≤ orthSubmodule r.1) (Classical.propDecidable _) 1 0

theorem xPoint_def {F : Type*} [Field F] {n k : ℕ}
    (p : GrassmannPoint F n) (U : GrassmannScheme F n k) :
    xPoint p U = @ite ℝ (p.1 ≤ U.1) (Classical.propDecidable _) 1 0 := rfl

theorem yPoint_def {F : Type*} [Field F] {n k : ℕ}
    (r : GrassmannPoint F n) (U : GrassmannScheme F n k) :
    yPoint r U = @ite ℝ (U.1 ≤ orthSubmodule r.1) (Classical.propDecidable _) 1 0 := rfl

@[simp, grind =]
theorem xPoint_of_le {F : Type*} [Field F] {n k : ℕ} {p : GrassmannPoint F n}
    {U : GrassmannScheme F n k} (h : p.1 ≤ U.1) : xPoint p U = 1 := by
  classical
  simp [xPoint_def, h]

@[simp, grind =]
theorem xPoint_of_not_le {F : Type*} [Field F] {n k : ℕ} {p : GrassmannPoint F n}
    {U : GrassmannScheme F n k} (h : ¬ p.1 ≤ U.1) : xPoint p U = 0 := by
  classical
  simp [xPoint_def, h]

@[simp, grind =]
theorem yPoint_of_le {F : Type*} [Field F] {n k : ℕ} {r : GrassmannPoint F n}
    {U : GrassmannScheme F n k} (h : U.1 ≤ orthSubmodule r.1) : yPoint r U = 1 := by
  classical
  simp [yPoint_def, h]

@[simp, grind =]
theorem yPoint_of_not_le {F : Type*} [Field F] {n k : ℕ} {r : GrassmannPoint F n}
    {U : GrassmannScheme F n k} (h : ¬ U.1 ≤ orthSubmodule r.1) : yPoint r U = 0 := by
  classical
  simp [yPoint_def, h]

theorem xPoint_eq_one_iff {F : Type*} [Field F] {n k : ℕ} {p : GrassmannPoint F n}
    {U : GrassmannScheme F n k} : xPoint p U = 1 ↔ p.1 ≤ U.1 := by
  by_cases h : p.1 ≤ U.1 <;> simp [h]

theorem xPoint_eq_zero_iff {F : Type*} [Field F] {n k : ℕ} {p : GrassmannPoint F n}
    {U : GrassmannScheme F n k} : xPoint p U = 0 ↔ ¬ p.1 ≤ U.1 := by
  by_cases h : p.1 ≤ U.1 <;> simp [h]

theorem yPoint_eq_one_iff {F : Type*} [Field F] {n k : ℕ} {r : GrassmannPoint F n}
    {U : GrassmannScheme F n k} : yPoint r U = 1 ↔ U.1 ≤ orthSubmodule r.1 := by
  by_cases h : U.1 ≤ orthSubmodule r.1 <;> simp [h]

theorem yPoint_eq_zero_iff {F : Type*} [Field F] {n k : ℕ} {r : GrassmannPoint F n}
    {U : GrassmannScheme F n k} : yPoint r U = 0 ↔ ¬ U.1 ≤ orthSubmodule r.1 := by
  by_cases h : U.1 ≤ orthSubmodule r.1 <;> simp [h]

theorem xPoint_eq_zero_or_one {F : Type*} [Field F] {n k : ℕ}
    (p : GrassmannPoint F n) (U : GrassmannScheme F n k) :
    xPoint p U = 0 ∨ xPoint p U = 1 := by
  by_cases h : p.1 ≤ U.1 <;> simp [h]

theorem yPoint_eq_zero_or_one {F : Type*} [Field F] {n k : ℕ}
    (r : GrassmannPoint F n) (U : GrassmannScheme F n k) :
    yPoint r U = 0 ∨ yPoint r U = 1 := by
  by_cases h : U.1 ≤ orthSubmodule r.1 <;> simp [h]

@[simp]
theorem dualFun_xPoint {F : Type*} [Field F] {n k : ℕ} (hk : k ≤ n)
    (p : GrassmannPoint F n) :
    dualFun hk (xPoint p) = yPoint p := by
  ext W
  rw [dualFun_apply]
  by_cases h : W.1 ≤ orthSubmodule p.1
  · simp [h, le_orthSubmodule_comm.mpr h]
  · have h' : ¬ p.1 ≤ orthSubmodule W.1 := fun hp ↦ h (le_orthSubmodule_comm.mp hp)
    simp [h, h']

@[simp]
theorem dualFun_yPoint {F : Type*} [Field F] {n k : ℕ} (hk : k ≤ n)
    (r : GrassmannPoint F n) :
    dualFun hk (yPoint r) = xPoint r := by
  ext W
  rw [dualFun_apply]
  by_cases h : r.1 ≤ W.1
  · simp [h, orthSubmodule_le_iff_le.mpr h]
  · have h' : ¬ orthSubmodule W.1 ≤ orthSubmodule r.1 :=
      fun hw ↦ h (orthSubmodule_le_iff_le.mp hw)
    simp [h, h']

private lemma card_filter_univ_eq_natCard {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] :
    (Finset.univ.filter P).card = Nat.card {x : α // P x} := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]

private lemma sum_xPoint_subspace_eq {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    (U : GrassmannScheme F n k) (A : Submodule F (Fin n → F)) :
    (∑ p : GrassmannPoint F n,
        @ite ℝ (p.1 ≤ A) (Classical.propDecidable _) (xPoint p U) 0) =
      (qBinom (Fintype.card F) (Module.finrank F ↥(U.1 ⊓ A)) 1 : ℝ) := by
  classical
  have : Finite (Fin n → F) := Module.finite_of_finite F
  have hsum : (∑ p : GrassmannPoint F n,
      @ite ℝ (p.1 ≤ A) (Classical.propDecidable _) (xPoint p U) 0) =
      ∑ p : GrassmannPoint F n, if p.1 ≤ U.1 ⊓ A then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hA : p.1 ≤ A <;> by_cases hU : p.1 ≤ U.1 <;> simp [hA, hU, le_inf_iff]
  rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_filter_univ_eq_natCard]
  have hcard : Nat.card {p : GrassmannPoint F n // p.1 ≤ U.1 ⊓ A} =
      Nat.card {w : Submodule F (Fin n → F) // w ≤ U.1 ⊓ A ∧ Module.finrank F w = 1} :=
    Nat.card_congr
      { toFun := fun p ↦ ⟨p.1.1, p.2, p.1.2⟩
        invFun := fun w ↦ ⟨⟨w.1, w.2.2⟩, w.2.1⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl }
  rw [hcard, Submodule.natCard_le_and_finrank_eq (U.1 ⊓ A) 1, Nat.card_eq_fintype_card,
    qBinom_natCast]

/-- Over a finite field $F$ of cardinality $q$, the number of points in any $k$-dimensional
subspace $U \in J_q(n, k)$ is $\binom{k}{1}_q$: $\sum_p x_p(U) = \binom{k}{1}_q$. -/
theorem sum_xPoint_eq_qBinom {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    (U : GrassmannScheme F n k) :
    ∑ p : GrassmannPoint F n, xPoint p U = (qBinom (Fintype.card F) k 1 : ℝ) := by
  have h := sum_xPoint_subspace_eq U ⊤
  simp only [le_top, ↓reduceIte] at h
  rw [h, inf_top_eq, U.2]

/-- Representation of the dual point indicator $y_r$ as a linear combination of $1$ and $x_p$:
$y_r(U) = 1 - \left(\binom{k}{1}_q - \binom{k-1}{1}_q\right)^{-1} \sum_{p \not\perp r} x_p(U)$. -/
theorem yPoint_eq_one_sub_inv_mul_sum_xPoint {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    (hk : 1 ≤ k) (r : GrassmannPoint F n) (U : GrassmannScheme F n k) :
    yPoint r U =
      1 - ((qBinom (Fintype.card F) k 1 : ℝ) - (qBinom (Fintype.card F) (k - 1) 1 : ℝ))⁻¹ *
        ∑ p : GrassmannPoint F n,
          @ite ℝ (AreOrthogonal p r) (Classical.propDecidable _) 0 (xPoint p U) := by
  classical
  have hsplit : ∑ p : GrassmannPoint F n, xPoint p U =
      (∑ p : GrassmannPoint F n,
        @ite ℝ (p.1 ≤ orthSubmodule r.1) (Classical.propDecidable _) (xPoint p U) 0) +
      (∑ p : GrassmannPoint F n,
        @ite ℝ (AreOrthogonal p r) (Classical.propDecidable _) 0 (xPoint p U)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h : p.1 ≤ orthSubmodule r.1
    · have h' : AreOrthogonal p r := h
      simp [h, h']
    · have h' : ¬ AreOrthogonal p r := h
      simp [h, h']
  have hsum_nonorth : (∑ p : GrassmannPoint F n,
      @ite ℝ (AreOrthogonal p r) (Classical.propDecidable _) 0 (xPoint p U)) =
      (qBinom (Fintype.card F) k 1 : ℝ) -
        (qBinom (Fintype.card F) (Module.finrank F ↥(U.1 ⊓ orthSubmodule r.1)) 1 : ℝ) := by
    have h1 := sum_xPoint_eq_qBinom U
    have h2 := sum_xPoint_subspace_eq U (orthSubmodule r.1)
    linarith
  rw [hsum_nonorth]
  by_cases hU : U.1 ≤ orthSubmodule r.1
  · have hinf : U.1 ⊓ orthSubmodule r.1 = U.1 := inf_eq_left.mpr hU
    rw [yPoint_of_le hU, hinf, U.2, sub_self, mul_zero, sub_zero]
  · have hn1 : 1 ≤ n := by
      have hle := (Submodule.finrank_le r.1).trans_eq (Module.finrank_fin_fun F)
      omega
    have hsup_lt : orthSubmodule r.1 < U.1 ⊔ orthSubmodule r.1 :=
      lt_of_le_of_ne le_sup_right fun heq ↦ hU (le_sup_left.trans_eq heq.symm)
    have hdim_sup_gt : Module.finrank F (orthSubmodule r.1) <
        Module.finrank F ↥(U.1 ⊔ orthSubmodule r.1) :=
      Submodule.finrank_lt_finrank_of_lt hsup_lt
    have hdim_orth : Module.finrank F (orthSubmodule r.1) = n - 1 := by
      rw [finrank_orthSubmodule, r.2]
    have hdim_sup_le : Module.finrank F ↥(U.1 ⊔ orthSubmodule r.1) ≤ n :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun F)
    have hdim_sup : Module.finrank F ↥(U.1 ⊔ orthSubmodule r.1) = n := by omega
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U.1 (orthSubmodule r.1)
    rw [hdim_sup, U.2, hdim_orth] at hgrass
    have hdim_inf : Module.finrank F ↥(U.1 ⊓ orthSubmodule r.1) = k - 1 := by omega
    rw [yPoint_of_not_le hU, hdim_inf]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hq_pos : 0 < Fintype.card F := Fintype.card_pos
    have hlt : qBinom (Fintype.card F) m 1 < qBinom (Fintype.card F) (m + 1) 1 := by
      rw [qBinom_succ_succ_dual, Nat.sub_zero, qBinom_zero_right, mul_one]
      exact Nat.lt_add_of_pos_left (pow_pos hq_pos m)
    have hdiff_ne :
        ((qBinom (Fintype.card F) (m + 1) 1 : ℝ) -
          (qBinom (Fintype.card F) (m + 1 - 1) 1 : ℝ)) ≠ 0 := by
      simp only [Nat.add_sub_cancel]
      rw [← qBinom_natCast, ← qBinom_natCast]
      exact sub_ne_zero.mpr (Nat.cast_lt.mpr hlt).ne'
    rw [inv_mul_cancel₀ hdiff_ne, sub_self]

end Indicators

section PredicatesAndClosure

/-- A real-valued function $f : \alpha \to \mathbb{R}$ is Boolean if $f(x) \in \{0, 1\}$ for all
$x$. -/
@[expose, nolint defsWithUnderscore]
def IsBoolean {α : Type*} (f : α → ℝ) : Prop :=
  ∀ x, f x = 0 ∨ f x = 1

theorem isBoolean_def {α : Type*} (f : α → ℝ) :
    IsBoolean f ↔ ∀ x, f x = 0 ∨ f x = 1 := Iff.rfl

/-- A function $f : J_q(n, k) \to \mathbb{R}$ has degree one if $f = \sum_p c_p x_p$ for some
point weights $c : \text{GrassmannPoint}\,F\,n \to \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
def IsDegreeOne {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    (f : GrassmannScheme F n k → ℝ) : Prop :=
  ∃ c : GrassmannPoint F n → ℝ, ∀ U, f U = ∑ p : GrassmannPoint F n, c p * xPoint p U

theorem isDegreeOne_def {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    (f : GrassmannScheme F n k → ℝ) :
    IsDegreeOne f ↔
      ∃ c : GrassmannPoint F n → ℝ, ∀ U, f U = ∑ p : GrassmannPoint F n, c p * xPoint p U :=
  Iff.rfl

/-- A function $f : J_q(n, k) \to \mathbb{R}$ is trivial if it is one of
$0, 1, x_p, 1 - x_p, y_r, 1 - y_r, x_p + y_r, 1 - x_p - y_r$, with $p \not\perp r$ in the last
two cases. -/
@[expose, nolint defsWithUnderscore]
def IsTrivial {F : Type*} [Field F] {n k : ℕ} (f : GrassmannScheme F n k → ℝ) : Prop :=
  f = 0 ∨ f = (fun _ ↦ 1) ∨ (∃ p, f = xPoint p) ∨ (∃ p, f = fun U ↦ 1 - xPoint p U) ∨
    (∃ r, f = yPoint r) ∨ (∃ r, f = fun U ↦ 1 - yPoint r U) ∨
    (∃ p r, ¬ AreOrthogonal p r ∧ f = fun U ↦ xPoint p U + yPoint r U) ∨
    (∃ p r, ¬ AreOrthogonal p r ∧ f = fun U ↦ 1 - xPoint p U - yPoint r U)

theorem isTrivial_def {F : Type*} [Field F] {n k : ℕ} (f : GrassmannScheme F n k → ℝ) :
    IsTrivial f ↔
      f = 0 ∨ f = (fun _ ↦ 1) ∨ (∃ p, f = xPoint p) ∨ (∃ p, f = fun U ↦ 1 - xPoint p U) ∨
        (∃ r, f = yPoint r) ∨ (∃ r, f = fun U ↦ 1 - yPoint r U) ∨
        (∃ p r, ¬ AreOrthogonal p r ∧ f = fun U ↦ xPoint p U + yPoint r U) ∨
        (∃ p r, ¬ AreOrthogonal p r ∧ f = fun U ↦ 1 - xPoint p U - yPoint r U) :=
  Iff.rfl

/-- The Grassmann scheme $J_q(n, k)$ is degree-one trivial (DOT) if every Boolean degree one
function on $J_q(n, k)$ is trivial. -/
@[expose, nolint defsWithUnderscore]
def IsDegreeOneTrivial (F : Type*) [Field F] [Fintype F] (n k : ℕ) : Prop :=
  ∀ f : GrassmannScheme F n k → ℝ, IsBoolean f → IsDegreeOne f → IsTrivial f

theorem isDegreeOneTrivial_def (F : Type*) [Field F] [Fintype F] (n k : ℕ) :
    IsDegreeOneTrivial F n k ↔
      ∀ f : GrassmannScheme F n k → ℝ, IsBoolean f → IsDegreeOne f → IsTrivial f :=
  Iff.rfl

theorem IsBoolean.one_sub {α : Type*} {f : α → ℝ} (hf : IsBoolean f) :
    IsBoolean (fun x ↦ 1 - f x) := fun x ↦ by
  rcases hf x with h | h <;> simp [h]

theorem IsBoolean.xPoint {F : Type*} [Field F] {n k : ℕ} (p : GrassmannPoint F n) :
    IsBoolean (xPoint p : GrassmannScheme F n k → ℝ) :=
  fun U ↦ xPoint_eq_zero_or_one p U

theorem IsBoolean.yPoint {F : Type*} [Field F] {n k : ℕ} (r : GrassmannPoint F n) :
    IsBoolean (yPoint r : GrassmannScheme F n k → ℝ) :=
  fun U ↦ yPoint_eq_zero_or_one r U

theorem IsDegreeOne.zero {F : Type*} [Field F] [Fintype F] {n k : ℕ} :
    IsDegreeOne (0 : GrassmannScheme F n k → ℝ) :=
  ⟨fun _ ↦ 0, fun _ ↦ by simp⟩

theorem IsDegreeOne.one {F : Type*} [Field F] [Fintype F] {n k : ℕ} (hk : 1 ≤ k) :
    IsDegreeOne (fun _ : GrassmannScheme F n k ↦ (1 : ℝ)) := by
  have hpos : (0 : ℝ) < (qBinom (Fintype.card F) k 1 : ℝ) := by
    rw [← qBinom_natCast]
    exact Nat.cast_pos.mpr (Nat.qBinom_pos (Fintype.card F) hk)
  refine ⟨fun _ ↦ (qBinom (Fintype.card F) k 1 : ℝ)⁻¹, fun U ↦ ?_⟩
  rw [← Finset.mul_sum, sum_xPoint_eq_qBinom U, inv_mul_cancel₀ hpos.ne']

theorem IsDegreeOne.xPoint {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    (p : GrassmannPoint F n) :
    IsDegreeOne (Papers.arxiv_2606_23465.xPoint p : GrassmannScheme F n k → ℝ) := by
  classical
  refine ⟨fun q ↦ if q = p then 1 else 0, fun U ↦ ?_⟩
  simp

theorem IsDegreeOne.add {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    {f g : GrassmannScheme F n k → ℝ} (hf : IsDegreeOne f) (hg : IsDegreeOne g) :
    IsDegreeOne (f + g) := by
  obtain ⟨cf, hcf⟩ := hf
  obtain ⟨cg, hcg⟩ := hg
  refine ⟨fun p ↦ cf p + cg p, fun U ↦ ?_⟩
  simp only [Pi.add_apply, hcf U, hcg U, add_mul, Finset.sum_add_distrib]

theorem IsDegreeOne.sub {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    {f g : GrassmannScheme F n k → ℝ} (hf : IsDegreeOne f) (hg : IsDegreeOne g) :
    IsDegreeOne (f - g) := by
  obtain ⟨cf, hcf⟩ := hf
  obtain ⟨cg, hcg⟩ := hg
  refine ⟨fun p ↦ cf p - cg p, fun U ↦ ?_⟩
  simp only [Pi.sub_apply, hcf U, hcg U, sub_mul, Finset.sum_sub_distrib]

theorem IsDegreeOne.smul {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    (a : ℝ) {f : GrassmannScheme F n k → ℝ} (hf : IsDegreeOne f) :
    IsDegreeOne (a • f) := by
  obtain ⟨cf, hcf⟩ := hf
  refine ⟨fun p ↦ a * cf p, fun U ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, hcf U, mul_assoc, Finset.mul_sum]

theorem IsDegreeOne.sum {F : Type*} [Field F] [Fintype F] {n k : ℕ} {ι : Type*}
    (s : Finset ι) {f : ι → GrassmannScheme F n k → ℝ}
    (hf : ∀ i ∈ s, IsDegreeOne (f i)) :
    IsDegreeOne (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsDegreeOne.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem IsDegreeOne.one_sub {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    {f : GrassmannScheme F n k → ℝ} (hf : IsDegreeOne f) (hk : 1 ≤ k) :
    IsDegreeOne (fun U ↦ 1 - f U) :=
  (IsDegreeOne.one hk).sub hf

theorem IsDegreeOne.yPoint {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    (hk : 1 ≤ k) (r : GrassmannPoint F n) :
    IsDegreeOne (Papers.arxiv_2606_23465.yPoint r : GrassmannScheme F n k → ℝ) := by
  classical
  have h1 : IsDegreeOne (fun _ : GrassmannScheme F n k ↦ (1 : ℝ)) := IsDegreeOne.one hk
  let d : ℝ :=
    ((qBinom (Fintype.card F) k 1 : ℝ) - (qBinom (Fintype.card F) (k - 1) 1 : ℝ))⁻¹
  have hsum : IsDegreeOne (fun U : GrassmannScheme F n k ↦
      d * ∑ p : GrassmannPoint F n,
        @ite ℝ (AreOrthogonal p r) (Classical.propDecidable _) 0
          (Papers.arxiv_2606_23465.xPoint p U)) := by
    have hsum' : IsDegreeOne (d • ∑ p ∈ (Finset.univ : Finset (GrassmannPoint F n)),
        fun U : GrassmannScheme F n k ↦
          @ite ℝ (AreOrthogonal p r) (Classical.propDecidable _) 0
            (Papers.arxiv_2606_23465.xPoint p U)) := by
      refine (IsDegreeOne.sum (Finset.univ : Finset (GrassmannPoint F n)) fun p _ ↦ ?_).smul d
      by_cases hp : AreOrthogonal p r
      · simp only [hp, ↓reduceIte]
        exact IsDegreeOne.zero
      · simp only [hp, ↓reduceIte]
        exact IsDegreeOne.xPoint p
    convert hsum' using 1
    ext U
    simp [Finset.sum_apply]
  have heq : (Papers.arxiv_2606_23465.yPoint r : GrassmannScheme F n k → ℝ) =
      (fun _ ↦ 1) - (fun U ↦ d * ∑ p : GrassmannPoint F n,
        @ite ℝ (AreOrthogonal p r) (Classical.propDecidable _) 0
          (Papers.arxiv_2606_23465.xPoint p U)) := by
    ext U
    exact yPoint_eq_one_sub_inv_mul_sum_xPoint hk r U
  rw [heq]
  exact h1.sub hsum

theorem IsTrivial.one_sub {F : Type*} [Field F] {n k : ℕ}
    {f : GrassmannScheme F n k → ℝ} (hf : IsTrivial f) :
    IsTrivial (fun U ↦ 1 - f U) := by
  rcases hf with rfl | rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ |
    ⟨p, r, hpr, rfl⟩ | ⟨p, r, hpr, rfl⟩
  · right; left; ext U; simp
  · left; ext U; simp
  · right; right; right; left; exact ⟨p, rfl⟩
  · right; right; left; refine ⟨p, ?_⟩; ext U; ring
  · right; right; right; right; right; left; exact ⟨r, rfl⟩
  · right; right; right; right; left; refine ⟨r, ?_⟩; ext U; ring
  · right; right; right; right; right; right; right
    refine ⟨p, r, hpr, ?_⟩; ext U; ring
  · right; right; right; right; right; right; left
    refine ⟨p, r, hpr, ?_⟩; ext U; ring

theorem IsBoolean.dualFun {F : Type*} [Field F] {n k : ℕ} {hk : k ≤ n}
    {f : GrassmannScheme F n k → ℝ} (hf : IsBoolean f) :
    IsBoolean (Papers.arxiv_2606_23465.dualFun hk f) := fun W ↦ by
  rw [dualFun_apply]
  exact hf _

theorem IsDegreeOne.dualFun {F : Type*} [Field F] [Fintype F] {n k : ℕ} {hk : k ≤ n}
    {f : GrassmannScheme F n k → ℝ} (hf : IsDegreeOne f) (hkn : k + 1 ≤ n) :
    IsDegreeOne (Papers.arxiv_2606_23465.dualFun hk f) := by
  obtain ⟨c, hc⟩ := hf
  have hnk : 1 ≤ n - k := by omega
  have heq : Papers.arxiv_2606_23465.dualFun hk f =
      ∑ p : GrassmannPoint F n,
        c p • (Papers.arxiv_2606_23465.yPoint p : GrassmannScheme F n (n - k) → ℝ) := by
    ext W
    rw [dualFun_apply, hc, Finset.sum_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    congr 1
    have hx := congrFun (dualFun_xPoint hk p) W
    rw [dualFun_apply] at hx
    exact hx
  rw [heq]
  exact IsDegreeOne.sum (Finset.univ : Finset (GrassmannPoint F n)) fun p _ ↦
    (IsDegreeOne.yPoint hnk p).smul (c p)

theorem IsTrivial.dualFun {F : Type*} [Field F] {n k : ℕ} {hk : k ≤ n}
    {f : GrassmannScheme F n k → ℝ} (hf : IsTrivial f) :
    IsTrivial (Papers.arxiv_2606_23465.dualFun hk f) := by
  rcases hf with rfl | rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ |
    ⟨p, r, hpr, rfl⟩ | ⟨p, r, hpr, rfl⟩
  · left; ext W; simp
  · right; left; ext W; simp
  · right; right; right; right; left; exact ⟨p, dualFun_xPoint hk p⟩
  · right; right; right; right; right; left
    refine ⟨p, ?_⟩
    ext W
    rw [dualFun_apply, sub_eq_iff_eq_add]
    have hx := congrFun (dualFun_xPoint hk p) W
    rw [dualFun_apply] at hx
    linarith
  · right; right; left; exact ⟨r, dualFun_yPoint hk r⟩
  · right; right; right; left
    refine ⟨r, ?_⟩
    ext W
    rw [dualFun_apply]
    have hy := congrFun (dualFun_yPoint hk r) W
    rw [dualFun_apply] at hy
    linarith
  · right; right; right; right; right; right; left
    refine ⟨r, p, fun hrp ↦ hpr ((areOrthogonal_comm p r).mpr hrp), ?_⟩
    ext W
    rw [dualFun_apply]
    have hx := congrFun (dualFun_xPoint hk p) W
    have hy := congrFun (dualFun_yPoint hk r) W
    rw [dualFun_apply] at hx hy
    linarith
  · right; right; right; right; right; right; right
    refine ⟨r, p, fun hrp ↦ hpr ((areOrthogonal_comm p r).mpr hrp), ?_⟩
    ext W
    rw [dualFun_apply]
    have hx := congrFun (dualFun_xPoint hk p) W
    have hy := congrFun (dualFun_yPoint hk r) W
    rw [dualFun_apply] at hx hy
    linarith

private lemma isTrivial_comp_cast {F : Type*} [Field F] {n k₁ k₂ : ℕ} (h : k₁ = k₂)
    {f₁ : GrassmannScheme F n k₁ → ℝ} {f₂ : GrassmannScheme F n k₂ → ℝ}
    (hf : ∀ U : GrassmannScheme F n k₁, f₁ U = f₂ ⟨U.1, U.2.trans h⟩)
    (htriv : IsTrivial f₂) :
    IsTrivial f₁ := by
  subst h
  have heq : f₁ = f₂ := funext fun U ↦ hf U
  rwa [heq]

/-- Duality for the degree-one trivial property: if $J_q(a + b, a)$
is DOT, then $J_q(a + b, b)$ is DOT for all $a, b \in \mathbb{N}$. -/
theorem dot_duality {F : Type*} [Field F] [Fintype F] {a b : ℕ}
    (h : IsDegreeOneTrivial F (a + b) a) :
    IsDegreeOneTrivial F (a + b) b := by
  intro f hf_bool hf_deg
  rcases Nat.eq_zero_or_pos b with rfl | hb_pos
  · obtain ⟨c, hc⟩ := hf_deg
    left
    ext U
    have hU : U.1 = ⊥ := Submodule.finrank_eq_zero.mp U.2
    have hsum : ∀ p : GrassmannPoint F (a + 0), xPoint p U = 0 := fun p ↦ by
      apply xPoint_of_not_le
      intro hp
      rw [hU, le_bot_iff] at hp
      have hdim := p.2
      rw [hp, finrank_bot] at hdim
      exact one_ne_zero hdim.symm
    simp [hc U, hsum]
  · rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · have htop : ∀ U : GrassmannScheme F (0 + b) b, U.1 = ⊤ := fun U ↦
        Submodule.eq_top_of_finrank_eq (by rw [U.2, Module.finrank_fin_fun, zero_add])
      let U₀ : GrassmannScheme F (0 + b) b :=
        ⟨⊤, by rw [finrank_top, Module.finrank_fin_fun, zero_add]⟩
      have hconst : ∀ U : GrassmannScheme F (0 + b) b, f U = f U₀ := fun U ↦ by
        congr 1
        exact Subtype.ext ((htop U).trans (htop U₀).symm)
      rcases hf_bool U₀ with h0 | h1
      · left; ext U; rw [hconst U, h0]; rfl
      · right; left; ext U; rw [hconst U, h1]
    · have hb_le : b ≤ a + b := Nat.le_add_left b a
      have hbn : b + 1 ≤ a + b := by omega
      let g_raw : GrassmannScheme F (a + b) (a + b - b) → ℝ := dualFun hb_le f
      let g : GrassmannScheme F (a + b) a → ℝ :=
        fun U ↦ g_raw ⟨U.1, U.2.trans (Nat.add_sub_cancel a b).symm⟩
      have hg_bool : IsBoolean g := fun U ↦ hf_bool.dualFun _
      have hg_deg : IsDegreeOne g := by
        obtain ⟨c, hc⟩ := IsDegreeOne.dualFun (hk := hb_le) hf_deg hbn
        refine ⟨c, fun U ↦ ?_⟩
        change dualFun hb_le f ⟨U.1, U.2.trans (Nat.add_sub_cancel a b).symm⟩ =
          ∑ p : GrassmannPoint F (a + b), c p * xPoint p U
        rw [hc]
        exact Finset.sum_congr rfl fun p _ ↦ by
          by_cases hp : p.1 ≤ U.1 <;> simp [hp]
      have hg_triv : IsTrivial g := h g hg_bool hg_deg
      have hg_raw_triv : IsTrivial g_raw :=
        isTrivial_comp_cast (Nat.add_sub_cancel a b) (fun _ ↦ rfl) hg_triv
      have hg_dual_triv : IsTrivial (dualFun (Nat.sub_le (a + b) b) g_raw) :=
        hg_raw_triv.dualFun
      refine isTrivial_comp_cast (Nat.sub_sub_self hb_le).symm (fun W ↦ ?_) hg_dual_triv
      change f W = dualFun (Nat.sub_le (a + b) b) (dualFun hb_le f)
        ⟨W.1, W.2.trans (Nat.sub_sub_self hb_le).symm⟩
      rw [dualFun_dualFun]
      congr 1
      exact (slice_heq_cast (Nat.sub_sub_self hb_le)
        ⟨W.1, W.2.trans (Nat.sub_sub_self hb_le).symm⟩ W rfl).symm

end PredicatesAndClosure

section SubspaceRestriction

/-- Grassmann slice of $k$-dimensional subspaces of a subspace $V \le F^n$. -/
@[nolint defsWithUnderscore]
abbrev SubspaceGrassmann (F : Type*) [Field F] {n : ℕ}
    (V : Submodule F (Fin n → F)) (k : ℕ) :=
  Grassmann.Slice F V k

/-- Embedding of a $k$-dimensional subspace of $V$ into $J_q(n, k)$. -/
@[expose, nolint defsWithUnderscore]
def embedSlice {F : Type*} [Field F] {n k : ℕ} {V : Submodule F (Fin n → F)}
    (W : SubspaceGrassmann F V k) : GrassmannScheme F n k :=
  ⟨W.1.map V.subtype, (Submodule.finrank_map_subtype_eq V W.1).trans W.2⟩

theorem embedSlice_def {F : Type*} [Field F] {n k : ℕ} {V : Submodule F (Fin n → F)}
    (W : SubspaceGrassmann F V k) :
    embedSlice W = ⟨W.1.map V.subtype, (Submodule.finrank_map_subtype_eq V W.1).trans W.2⟩ :=
  rfl

@[simp, grind =]
theorem embedSlice_submodule {F : Type*} [Field F] {n k : ℕ} {V : Submodule F (Fin n → F)}
    (W : SubspaceGrassmann F V k) : (embedSlice W).1 = W.1.map V.subtype := rfl

theorem embedSlice_le_iff {F : Type*} [Field F] {n k₁ k₂ : ℕ} {V : Submodule F (Fin n → F)}
    (W₁ : SubspaceGrassmann F V k₁) (W₂ : SubspaceGrassmann F V k₂) :
    (embedSlice W₁).1 ≤ (embedSlice W₂).1 ↔ W₁.1 ≤ W₂.1 :=
  Submodule.map_le_map_iff_of_injective V.injective_subtype W₁.1 W₂.1

theorem embedSlice_le_subspace {F : Type*} [Field F] {n k : ℕ} {V : Submodule F (Fin n → F)}
    (W : SubspaceGrassmann F V k) : (embedSlice W).1 ≤ V :=
  Submodule.map_subtype_le V W.1

theorem embedSlice_injective {F : Type*} [Field F] {n k : ℕ}
    (V : Submodule F (Fin n → F)) :
    Function.Injective (embedSlice : SubspaceGrassmann F V k → GrassmannScheme F n k) := by
  intro W₁ W₂ h
  apply Subtype.ext
  exact Submodule.map_injective_of_injective V.injective_subtype (congrArg Subtype.val h)

/-- Restriction of $f : J_q(n, k) \to \mathbb{R}$ to subspaces of $V \le F^n$. -/
@[expose, nolint defsWithUnderscore]
def restrictToSubspace {F : Type*} [Field F] {n k : ℕ} (V : Submodule F (Fin n → F))
    (f : GrassmannScheme F n k → ℝ) (W : SubspaceGrassmann F V k) : ℝ :=
  f (embedSlice W)

theorem restrictToSubspace_def {F : Type*} [Field F] {n k : ℕ} (V : Submodule F (Fin n → F))
    (f : GrassmannScheme F n k → ℝ) (W : SubspaceGrassmann F V k) :
    restrictToSubspace V f W = f (embedSlice W) := rfl

@[simp, grind =]
theorem restrictToSubspace_apply {F : Type*} [Field F] {n k : ℕ} (V : Submodule F (Fin n → F))
    (f : GrassmannScheme F n k → ℝ) (W : SubspaceGrassmann F V k) :
    restrictToSubspace V f W = f (embedSlice W) := rfl

/-- Equivalence between `SubspaceGrassmann F V k` and `GrassmannScheme F m k` induced by a
linear equivalence `e : V ≃ₗ[F] (Fin m → F)`. -/
@[expose, nolint defsWithUnderscore]
def subspaceSliceEquiv {F : Type*} [Field F] {n m : ℕ} {V : Submodule F (Fin n → F)}
    (e : V ≃ₗ[F] (Fin m → F)) (k : ℕ) :
    SubspaceGrassmann F V k ≃ GrassmannScheme F m k where
  toFun W := ⟨W.1.map e.toLinearMap, (e.finrank_map_eq W.1).trans W.2⟩
  invFun U := ⟨U.1.map e.symm.toLinearMap, (e.symm.finrank_map_eq U.1).trans U.2⟩
  left_inv W := by
    apply Subtype.ext
    ext v
    simp
  right_inv U := by
    apply Subtype.ext
    ext v
    simp

theorem subspaceSliceEquiv_def {F : Type*} [Field F] {n m : ℕ}
    {V : Submodule F (Fin n → F)} (e : V ≃ₗ[F] (Fin m → F)) (k : ℕ)
    (W : SubspaceGrassmann F V k) :
    (subspaceSliceEquiv e k W).1 = W.1.map e.toLinearMap := rfl

@[simp, grind =]
theorem subspaceSliceEquiv_submodule {F : Type*} [Field F] {n m : ℕ}
    {V : Submodule F (Fin n → F)} (e : V ≃ₗ[F] (Fin m → F)) (k : ℕ)
    (W : SubspaceGrassmann F V k) :
    (subspaceSliceEquiv e k W).1 = W.1.map e.toLinearMap := rfl

@[simp, grind =]
theorem subspaceSliceEquiv_symm_submodule {F : Type*} [Field F] {n m : ℕ}
    {V : Submodule F (Fin n → F)} (e : V ≃ₗ[F] (Fin m → F)) (k : ℕ)
    (U : GrassmannScheme F m k) :
    ((subspaceSliceEquiv e k).symm U).1 = U.1.map e.symm.toLinearMap := rfl

theorem IsBoolean.restrictToSubspace {F : Type*} [Field F] {n k : ℕ}
    (V : Submodule F (Fin n → F)) {f : GrassmannScheme F n k → ℝ} (hf : IsBoolean f) :
    IsBoolean (restrictToSubspace V f) :=
  fun W ↦ hf (embedSlice W)

theorem isBoolean_restrictToSubspace {F : Type*} [Field F] {n k m : ℕ}
    {V : Submodule F (Fin n → F)} (e : V ≃ₗ[F] (Fin m → F))
    {f : GrassmannScheme F n k → ℝ} (hf : IsBoolean f) :
    IsBoolean (fun U : GrassmannScheme F m k ↦
      restrictToSubspace V f ((subspaceSliceEquiv e k).symm U)) :=
  fun U ↦ hf (embedSlice ((subspaceSliceEquiv e k).symm U))

/-- Explicit degree-one expansion of the restriction of $f = \sum_p c_p x_p$ to $V \le F^n$
pulled back along `e : V ≃ₗ[F] (Fin m → F)`. -/
theorem restrictToSubspace_eq_sum {F : Type*} [Field F] [Finite F] {n k m : ℕ}
    {V : Submodule F (Fin n → F)} (e : V ≃ₗ[F] (Fin m → F))
    {f : GrassmannScheme F n k → ℝ} {c : GrassmannPoint F n → ℝ}
    (hc : ∀ U, f U = ∑ p : GrassmannPoint F n, c p * xPoint p U)
    (U : GrassmannScheme F m k) :
    restrictToSubspace V f ((subspaceSliceEquiv e k).symm U) =
      ∑ q : GrassmannPoint F m,
        c (embedSlice ((subspaceSliceEquiv e 1).symm q)) * xPoint q U := by
  classical
  have : Fintype F := Fintype.ofFinite F
  let φ : GrassmannPoint F m → GrassmannPoint F n :=
    fun q ↦ embedSlice ((subspaceSliceEquiv e 1).symm q)
  have hφ_inj : Function.Injective φ :=
    (embedSlice_injective V).comp (subspaceSliceEquiv e 1).symm.injective
  have hφ_mem : ∀ q : GrassmannPoint F m, (φ q).1 ≤ V :=
    fun q ↦ embedSlice_le_subspace _
  have hφ_surj : ∀ p : GrassmannPoint F n, p.1 ≤ V → ∃ q : GrassmannPoint F m, φ q = p := by
    intro p hpV
    let pV : SubspaceGrassmann F V 1 :=
      ⟨p.1.comap V.subtype, (Submodule.comapSubtypeEquivOfLe hpV).finrank_eq.trans p.2⟩
    refine ⟨subspaceSliceEquiv e 1 pV, ?_⟩
    change embedSlice ((subspaceSliceEquiv e 1).symm (subspaceSliceEquiv e 1 pV)) = p
    rw [(subspaceSliceEquiv e 1).symm_apply_apply pV]
    apply Subtype.ext
    rw [embedSlice_submodule]
    exact (Submodule.map_comap_subtype V p.1).trans (inf_eq_right.mpr hpV)
  rw [restrictToSubspace_apply, hc]
  have hsplit : ∑ p : GrassmannPoint F n,
      c p * xPoint p (embedSlice ((subspaceSliceEquiv e k).symm U)) =
      ∑ p ∈ Finset.univ.filter (fun p : GrassmannPoint F n ↦ p.1 ≤ V),
        c p * xPoint p (embedSlice ((subspaceSliceEquiv e k).symm U)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (GrassmannPoint F n))
      (fun p ↦ p.1 ≤ V)]
    have hzero : ∑ p ∈ Finset.univ.filter (fun p : GrassmannPoint F n ↦ ¬ p.1 ≤ V),
        c p * xPoint p (embedSlice ((subspaceSliceEquiv e k).symm U)) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hnot : ¬ p.1 ≤ (embedSlice ((subspaceSliceEquiv e k).symm U)).1 :=
        fun hle ↦ hp (hle.trans (embedSlice_le_subspace _))
      rw [xPoint_of_not_le hnot, mul_zero]
    rw [hzero, add_zero]
  rw [hsplit]
  symm
  refine Finset.sum_bij (fun q _ ↦ φ q) ?_ ?_ ?_ ?_
  · intro q _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ_mem q⟩
  · intro q₁ _ q₂ _ h
    exact hφ_inj h
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨_, hpV⟩
    obtain ⟨q, hq⟩ := hφ_surj p hpV
    exact ⟨q, Finset.mem_univ q, hq⟩
  · intro q _
    congr 1
    by_cases hqU : q.1 ≤ U.1
    · have hle : (φ q).1 ≤ (embedSlice ((subspaceSliceEquiv e k).symm U)).1 := by
        change (embedSlice ((subspaceSliceEquiv e 1).symm q)).1 ≤
          (embedSlice ((subspaceSliceEquiv e k).symm U)).1
        rw [embedSlice_le_iff, subspaceSliceEquiv_symm_submodule,
          subspaceSliceEquiv_symm_submodule]
        exact Submodule.map_mono hqU
      rw [xPoint_of_le hqU, xPoint_of_le hle]
    · have hnle : ¬ (φ q).1 ≤ (embedSlice ((subspaceSliceEquiv e k).symm U)).1 := by
        change ¬ (embedSlice ((subspaceSliceEquiv e 1).symm q)).1 ≤
          (embedSlice ((subspaceSliceEquiv e k).symm U)).1
        rw [embedSlice_le_iff, subspaceSliceEquiv_symm_submodule,
          subspaceSliceEquiv_symm_submodule,
          Submodule.map_le_map_iff_of_injective e.symm.injective]
        exact hqU
      rw [xPoint_of_not_le hqU, xPoint_of_not_le hnle]

theorem isDegreeOne_restrictToSubspace {F : Type*} [Field F] [Fintype F] {n k m : ℕ}
    {V : Submodule F (Fin n → F)} (e : V ≃ₗ[F] (Fin m → F))
    {f : GrassmannScheme F n k → ℝ} (hf : IsDegreeOne f) :
    IsDegreeOne (fun U : GrassmannScheme F m k ↦
      restrictToSubspace V f ((subspaceSliceEquiv e k).symm U)) := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨fun q ↦ c (embedSlice ((subspaceSliceEquiv e 1).symm q)),
    fun U ↦ restrictToSubspace_eq_sum e hc U⟩

end SubspaceRestriction

end Papers.arxiv_2606_23465
