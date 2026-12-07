module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan D. Djordjevic, Nebojsa C. Dincic,
   Mihailo Djuric, "Commutator-based Solutions to $AXA = XAX$ when $A^n = tA^2$",
   arXiv:2607.09720, https://arxiv.org/abs/2607.09720. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09720.Preliminaries
public import PaperLib.LinearAlgebra.Eigenspace.Fitting
public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix

import PaperLib.LinearAlgebra.Basis.SubspaceComplement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex
import TauCeti.LinearAlgebra.End.RangePow

/-!
# Commutator-Based Reduction and Core–Nilpotent Splitting

This module formalizes Section 2 and Section 2.1 of the paper:
1. Repaired holomorphic-functional-calculus conjugation invariance for commutator-constrained
   solutions `commutatorSolSet A Y₀` (`commutatorSolSet_holomorphic_mul`,
   `commutatorSolSet_holomorphic_inv`).
2. The commutator power expansion Eq. (8) (`pow_mul_sub_mul_pow`) and
   Lemma 2.1 (Eq. (5), `necesY`).
3. Theorem 2.1 (Eqs. (11)–(12), L225): complementary splitting
   $\mathbb{C}^N = \mathcal{N}(A^2) \oplus \mathcal{R}(A^2)$
   (`isCompl_ker_range_sq_of_pow_eq_smul_sq`) and block-diagonal core–nilpotent similarity
   decomposition (`core_nilpotent_decomp`, `core_nilpotent_decomp_fin`).
4. Block-matrix reduction (`mem_commutatorSolSet_conj_submatrix_iff`,
   `mem_ybmeSolSet_fromBlocks_iff`, `commutator_fromBlocks_eq_iff`), Theorem 2.2
   (`nil_inv_Syl_left`, `nil_inv_Syl_right`), and the off-diagonal solutions `hatY₂`
   (`hatY₂_def`, `hatY₂_eq`, `hatY₂_zero`, `sylvester_eq_iff_eq_hatY₂`, `eq_hatY₂_of_sylvester`)
   and `hatY₃` (`hatY₃_def`, `hatY₃_eq`, `hatY₃_zero`, `sylvester_eq_iff_eq_hatY₃`,
   `eq_hatY₃_of_sylvester`).
5. Lemma 2.2 (`necesY1Y4_nil`, `necesY1Y4_inv_tY2`, `necesY1Y4_inv`, `necesY1Y4`,
   `necesY1Y4_of_sqc`) and the reduced system Eq. (27)
   (`mem_commutatorSolSet_fromBlocks_iff`).

## Source correspondence

* `Djordjevic_Dincic_Djuric-Manuscript.tex`:
  - Section 2 Corollary (L135–143, repaired): `commutatorSolSet_holomorphic_inv`,
    `commutatorSolSet_holomorphic_mul`.
  - Eq. (8) and Lemma 2.1 (Eq. (5)): `pow_mul_sub_mul_pow`, `necesY`.
  - Theorem 2.1 (Eqs. (11)–(12), L225):
    `isCompl_ker_range_sq_of_pow_eq_smul_sq`, `core_nilpotent_decomp`,
    `core_nilpotent_decomp_fin`.
  - Eq. (14), Eq. (16), Eq. (17):
    `mem_commutatorSolSet_conj_submatrix_iff`, `mem_ybmeSolSet_fromBlocks_iff`,
    `commutator_fromBlocks_eq_iff`.
  - Theorem 2.2 and Eqs. (18)–(21):
    `nil_inv_Syl_left`, `nil_inv_Syl_right`, `hatY₂`, `hatY₂_def`, `hatY₂_eq`, `hatY₂_zero`,
    `hatY₃`, `hatY₃_def`, `hatY₃_eq`, `hatY₃_zero`, `sylvester_eq_iff_eq_hatY₂`,
    `eq_hatY₂_of_sylvester`, `sylvester_eq_iff_eq_hatY₃`, `eq_hatY₃_of_sylvester`.
  - Lemma 2.2 (Eqs. (22)–(25)):
    `necesY1Y4_nil`, `necesY1Y4_inv_tY2`, `necesY1Y4_inv`, `necesY1Y4`, `necesY1Y4_of_sqc`.
  - Eq. (27): `mem_commutatorSolSet_fromBlocks_iff`.

## Formalization notes

* Section 2 Corollary (L135–143):
  - Part (a) wrote `S_A(f(A)⁻¹ Y₀ f(A))` instead of `S_A(f(A) Y₀ f(A)⁻¹)`.
  - Part (b) wrote `S_A(g(A) Y₀ f(A))` instead of `S_A(f(A) Y₀ g(A))` and assumed
    `f(z) g(z) = 1` only pointwise on `σ(A)` instead of on an open neighborhood of `σ(A)`.
-/

public section

namespace Papers.arxiv_2607_09720

open Matrix

section HolomorphicConjugation

open scoped Matrix.Norms.L2Operator

private lemma commute_holomorphicCalculusOn {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (U : TopologicalSpace.Opens ℂ) (ha : spectrum ℂ A ⊆ U)
    (f : TauCeti.holomorphicFunctions U) :
    Commute A (TauCeti.holomorphicCalculusOn A U ha f) := by
  have hmap := congrArg (TauCeti.holomorphicCalculusOn A U ha)
    (mul_comm (TauCeti.HolomorphicFunctions.of U id differentiableOn_id) f)
  simp only [map_mul, TauCeti.holomorphicCalculusOn_id] at hmap
  exact hmap

private lemma commutatorSolSet_holomorphic_of_mul_eq_one
    {m : Type*} [Fintype m] [DecidableEq m]
    {A X₀ Y₀ fA gA : Matrix m m ℂ} (hX₀ : X₀ ∈ commutatorSolSet A Y₀)
    (hfg : fA * gA = 1) (hgf : gA * fA = 1)
    (hcommF : Commute A fA) (hcommG : Commute A gA) :
    IsUnit fA ∧ IsUnit gA ∧ gA = fA⁻¹ ∧
      fA * X₀ * gA ∈ commutatorSolSet A (fA * Y₀ * gA) ∧
      (A * X₀ ≠ X₀ * A → A * (fA * X₀ * gA) ≠ (fA * X₀ * gA) * A) := by
  have hfUnit : IsUnit fA := ⟨⟨fA, gA, hfg, hgf⟩, rfl⟩
  have hgUnit : IsUnit gA := ⟨⟨gA, fA, hgf, hfg⟩, rfl⟩
  have hgEq : gA = fA⁻¹ := (Matrix.inv_eq_right_inv hfg).symm
  have hconjA : fA * A * fA⁻¹ = A := by
    rw [← hcommF.eq, Matrix.mul_assoc, ← hgEq, hfg, Matrix.mul_one]
  have hmem : fA * X₀ * gA ∈ commutatorSolSet A (fA * Y₀ * gA) := by
    rw [hgEq]
    simpa only [hconjA] using
      (conj_mem_commutatorSolSet_iff (U := fA) (A := A) (Y := Y₀) (X := X₀) hfUnit).mpr hX₀
  refine ⟨hfUnit, hgUnit, hgEq, hmem, fun hnc heq ↦ hnc ?_⟩
  have hsub : fA * (A * X₀ - X₀ * A) * gA = 0 := by
    rw [← sub_eq_zero.mpr heq]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A fA, hcommF.eq, Matrix.mul_assoc, hcommG.eq]
  exact sub_eq_zero.mp <| by
    calc A * X₀ - X₀ * A
        = gA * (fA * (A * X₀ - X₀ * A) * gA) * fA := by
            simp only [Matrix.mul_assoc]
            rw [hgf, Matrix.mul_one, ← Matrix.mul_assoc gA, hgf, Matrix.one_mul]
      _ = 0 := by rw [hsub, Matrix.mul_zero, Matrix.zero_mul]

/-- Repaired Section 2 Corollary (b): if `f` and `g` are holomorphic on an open neighborhood `U`
of `spectrum ℂ A` and satisfy `(f|_V) * (g|_V) = 1` on an open neighborhood `V ⊆ U` of
`spectrum ℂ A`, then `f(A) * X₀ * g(A) ∈ commutatorSolSet A (f(A) * Y₀ * g(A))` whenever
`X₀ ∈ commutatorSolSet A Y₀`, and non-commutativity with `A` is preserved.

(Repairs two source discrepancies: the commutator matrix is `f(A) * Y₀ * g(A)` rather than
`g(A) * Y₀ * f(A)`, and `f * g = 1` is required on an open neighborhood `V` of `spectrum ℂ A`
rather than pointwise on `spectrum ℂ A`.) -/
theorem commutatorSolSet_holomorphic_mul
    {m : Type*} [Fintype m] [DecidableEq m]
    {A X₀ Y₀ : Matrix m m ℂ} (hX₀ : X₀ ∈ commutatorSolSet A Y₀)
    {U V : TopologicalSpace.Opens ℂ} (ha : spectrum ℂ A ⊆ U) (hAV : spectrum ℂ A ⊆ V)
    (hVU : V ≤ U) {f g : TauCeti.holomorphicFunctions U}
    (hfg : TauCeti.HolomorphicFunctions.restrict hVU f *
      TauCeti.HolomorphicFunctions.restrict hVU g = 1) :
    let fA := TauCeti.holomorphicCalculusOn A U ha f
    let gA := TauCeti.holomorphicCalculusOn A U ha g
    IsUnit fA ∧ IsUnit gA ∧ gA = fA⁻¹ ∧ Commute A fA ∧ Commute A gA ∧
      fA * X₀ * gA ∈ commutatorSolSet A (fA * Y₀ * gA) ∧
      (A * X₀ ≠ X₀ * A → A * (fA * X₀ * gA) ≠ (fA * X₀ * gA) * A) := by
  intro fA gA
  have hfgV : fA * gA = 1 := by
    simpa only [map_mul, map_one, TauCeti.holomorphicCalculusOn_restrict] using
      congrArg (TauCeti.holomorphicCalculusOn A V hAV) hfg
  have hgfV : gA * fA = 1 := by
    have hgf := hfg; rw [mul_comm] at hgf
    simpa only [map_mul, map_one, TauCeti.holomorphicCalculusOn_restrict] using
      congrArg (TauCeti.holomorphicCalculusOn A V hAV) hgf
  have hcommF := commute_holomorphicCalculusOn A U ha f
  have hcommG := commute_holomorphicCalculusOn A U ha g
  obtain ⟨hfU, hgU, hgEq, hmem, hnc⟩ :=
    commutatorSolSet_holomorphic_of_mul_eq_one hX₀ hfgV hgfV hcommF hcommG
  exact ⟨hfU, hgU, hgEq, hcommF, hcommG, hmem, hnc⟩

/-- Repaired Section 2 Corollary (a): if `f` is holomorphic on an open neighborhood `U` of
`spectrum ℂ A` and has no zeros on `spectrum ℂ A`, then `f(A)` is invertible, commutes with `A`,
satisfies `f(A) * X₀ * f(A)⁻¹ ∈ commutatorSolSet A (f(A) * Y₀ * f(A)⁻¹)` whenever
`X₀ ∈ commutatorSolSet A Y₀`, and preserves non-commutativity with `A`.

(Repairs the source erratum where `f(A)⁻¹ * Y₀ * f(A)` appeared in place of
`f(A) * Y₀ * f(A)⁻¹`.) -/
theorem commutatorSolSet_holomorphic_inv
    {m : Type*} [Fintype m] [DecidableEq m]
    {A X₀ Y₀ : Matrix m m ℂ} (hX₀ : X₀ ∈ commutatorSolSet A Y₀)
    {U : TopologicalSpace.Opens ℂ} (ha : spectrum ℂ A ⊆ U)
    {f : TauCeti.holomorphicFunctions U}
    (hf : ∀ z : U, (z : ℂ) ∈ spectrum ℂ A → f.val z ≠ 0) :
    let fA := TauCeti.holomorphicCalculusOn A U ha f
    IsUnit fA ∧ Commute A fA ∧
      fA * X₀ * fA⁻¹ ∈ commutatorSolSet A (fA * Y₀ * fA⁻¹) ∧
      (A * X₀ ≠ X₀ * A → A * (fA * X₀ * fA⁻¹) ≠ (fA * X₀ * fA⁻¹) * A) := by
  intro fA
  let extF : ℂ → ℂ := TauCeti.HolomorphicFunctions.extend f
  let V : TopologicalSpace.Opens ℂ :=
    ⟨(U : Set ℂ) ∩ extF ⁻¹' ({(0 : ℂ)}ᶜ),
      (TauCeti.HolomorphicFunctions.differentiableOn_extend f).continuousOn.isOpen_inter_preimage
        U.isOpen isOpen_compl_singleton⟩
  have hVU : V ≤ U := Set.inter_subset_left
  have hAV : spectrum ℂ A ⊆ V := fun z hz ↦ ⟨ha hz, by
    change TauCeti.HolomorphicFunctions.extend f z ≠ 0
    rw [TauCeti.HolomorphicFunctions.extend_apply f ⟨z, ha hz⟩]
    exact hf ⟨z, ha hz⟩ hz⟩
  let gV : TauCeti.holomorphicFunctions V :=
    TauCeti.HolomorphicFunctions.of V (fun z ↦ (extF z)⁻¹)
      (((TauCeti.HolomorphicFunctions.differentiableOn_extend f).mono hVU).inv fun _ hz ↦ hz.2)
  have hfg : TauCeti.HolomorphicFunctions.restrict hVU f * gV = 1 := by
    apply Subtype.ext; ext z
    simp only [Subalgebra.coe_mul, ContinuousMap.mul_apply, Subalgebra.coe_one,
      ContinuousMap.one_apply, TauCeti.HolomorphicFunctions.restrict_apply]
    change f.val (Set.inclusion hVU z) * gV.val z = 1
    rw [show gV.val z = (extF z.1)⁻¹ from TauCeti.HolomorphicFunctions.of_apply _ _ z]
    dsimp only [extF]
    rw [← TauCeti.HolomorphicFunctions.extend_apply f (Set.inclusion hVU z)]
    exact mul_inv_cancel₀ z.2.2
  let gA := TauCeti.holomorphicCalculusOn A V hAV gV
  have hfgM : fA * gA = 1 := by
    simpa only [map_mul, map_one, TauCeti.holomorphicCalculusOn_restrict] using
      congrArg (TauCeti.holomorphicCalculusOn A V hAV) hfg
  have hgfM : gA * fA = 1 := by
    have hgf := hfg; rw [mul_comm] at hgf
    simpa only [map_mul, map_one, TauCeti.holomorphicCalculusOn_restrict] using
      congrArg (TauCeti.holomorphicCalculusOn A V hAV) hgf
  have hcommF := commute_holomorphicCalculusOn A U ha f
  obtain ⟨hfU, _, hgEq, hmem, hnc⟩ := commutatorSolSet_holomorphic_of_mul_eq_one hX₀ hfgM hgfM
    hcommF (commute_holomorphicCalculusOn A V hAV gV)
  rw [← hgEq]
  exact ⟨hfU, hcommF, hmem, hnc⟩

end HolomorphicConjugation

section NecessaryY

/-- Standard commutator power expansion Eq. (8): if `A * M - M * A = C`, then for
every `k : ℕ`, `A ^ k * M - M * A ^ k = ∑ s ∈ Finset.range k, A ^ s * C * A ^ (k - 1 - s)`. -/
theorem pow_mul_sub_mul_pow {m R : Type*} [Fintype m] [DecidableEq m] [Ring R]
    {A M C : Matrix m m R} (hC : A * M - M * A = C) (k : ℕ) :
    A ^ k * M - M * A ^ k = ∑ s ∈ Finset.range k, A ^ s * C * A ^ (k - 1 - s) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have hsplit : A ^ (k + 1) * M - M * A ^ (k + 1) =
        A * (A ^ k * M - M * A ^ k) + (A * M - M * A) * A ^ k := by
      rw [pow_succ', Matrix.mul_assoc]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [hsplit, ih, hC, Finset.mul_sum]
    simp only [Nat.add_sub_cancel, pow_zero, Matrix.one_mul, tsub_zero]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [pow_succ', Nat.sub_sub, Nat.add_comm 1 s]; simp only [Matrix.mul_assoc]

/-- Lemma 2.1 (Eq. (5)): if `2 < n`, `A ^ n = t • A ^ 2`, and
`A * X - X * A = Y`, then
`t • (A * Y * A) = ∑ s ∈ Finset.Icc 1 (n - 1), A ^ s * Y * A ^ (n - s)`.
(The source statement also includes `t ≠ 0`, which is not needed for this algebraic identity.)
-/
theorem necesY {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    {A X Y : Matrix m m R} {n : ℕ} {t : R} (hn : 2 < n)
    (hA : A ^ n = t • A ^ 2) (hY : A * X - X * A = Y) :
    t • (A * Y * A) = ∑ s ∈ Finset.Icc 1 (n - 1), A ^ s * Y * A ^ (n - s) := by
  have hAYA : A * (A * X * A) - (A * X * A) * A = A * Y * A := by
    rw [← hY]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hexp := pow_mul_sub_mul_pow hAYA (n - 1)
  have hLHS : A ^ (n - 1) * (A * X * A) - (A * X * A) * A ^ (n - 1) = t • (A * Y * A) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (A ^ (n - 1)), ← pow_succ, Nat.sub_add_cancel (by omega),
      ← pow_succ', Nat.sub_add_cancel (by omega), hA, ← hY]
    simp only [sq, Matrix.smul_mul, Matrix.mul_smul, smul_sub, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc]
  rw [hLHS] at hexp; rw [hexp]
  refine Finset.sum_bij (fun s _ ↦ s + 1)
    (fun s hs ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hs; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun b hb ↦ ⟨b - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hb; omega),
      by rw [Finset.mem_Icc] at hb; omega⟩) fun s hs ↦ ?_
  rw [Finset.mem_range] at hs
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (A ^ s), ← pow_succ, ← pow_succ',
    show n - 1 - 1 - s + 1 = n - (s + 1) by omega]

end NecessaryY

section CoreNilpotent

private lemma mulVecLin_pow {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (A : Matrix m m R) (k : ℕ) : (A ^ k).mulVecLin = A.mulVecLin ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Matrix.mulVecLin_one]; rfl
  | succ k ih => rw [pow_succ, pow_succ, Matrix.mulVecLin_mul, ih, Module.End.mul_eq_comp]

private lemma ker_mulVecLin_cubed_eq {m 𝕜 : Type*} [Fintype m] [DecidableEq m] [Field 𝕜]
    {A : Matrix m m 𝕜} {n : ℕ} {t : 𝕜} (hn : 2 < n) (ht : t ≠ 0) (hA : A ^ n = t • A ^ 2) :
    LinearMap.ker (A.mulVecLin ^ (2 + 1)) = LinearMap.ker (A.mulVecLin ^ 2) := by
  rw [show (2 + 1 : ℕ) = 3 by rfl, ← mulVecLin_pow A 3, ← mulVecLin_pow A 2]
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
    have hnx : (A ^ n) *ᵥ x = 0 := by
      rw [show n = (n - 3) + 3 by omega, pow_add, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    rw [hA, Matrix.smul_mulVec, smul_eq_zero] at hnx
    exact hnx.resolve_left ht
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
    rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one, ← Matrix.mulVec_mulVec, hx,
      Matrix.mulVec_zero]

private lemma range_mulVecLin_cubed_eq {m 𝕜 : Type*} [Fintype m] [DecidableEq m] [Field 𝕜]
    {A : Matrix m m 𝕜} {n : ℕ} {t : 𝕜} (hn : 2 < n) (ht : t ≠ 0) (hA : A ^ n = t • A ^ 2) :
    LinearMap.range (A.mulVecLin ^ (2 + 1)) = LinearMap.range (A.mulVecLin ^ 2) := by
  rw [show (2 + 1 : ℕ) = 3 by rfl, ← mulVecLin_pow A 3, ← mulVecLin_pow A 2]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨A *ᵥ x, by simp only [Matrix.mulVecLin_apply, show (3 : ℕ) = 2 + 1 by decide,
      pow_add, pow_one, Matrix.mulVec_mulVec]⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨t⁻¹ • ((A ^ (n - 3)) *ᵥ x), ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_add,
      show 3 + (n - 3) = n by omega, hA, Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ ht,
      one_smul]

/-- Complementary splitting Eq. (11) in Theorem 2.1: if `2 < n`, `t ≠ 0`,
and `A ^ n = t • A ^ 2`, then `ker (A ^ 2)` and `range (A ^ 2)` are complementary subspaces. -/
theorem isCompl_ker_range_sq_of_pow_eq_smul_sq {m 𝕜 : Type*} [Fintype m] [DecidableEq m]
    [Field 𝕜] {A : Matrix m m 𝕜} {n : ℕ} {t : 𝕜} (hn : 2 < n) (ht : t ≠ 0)
    (hA : A ^ n = t • A ^ 2) :
    IsCompl (LinearMap.ker (A ^ 2).mulVecLin) (LinearMap.range (A ^ 2).mulVecLin) := by
  rw [mulVecLin_pow A 2]
  exact LinearMap.isCompl_ker_pow_range_pow_of_stable
    (ker_mulVecLin_cubed_eq hn ht hA) (range_mulVecLin_cubed_eq hn ht hA)

private lemma basis_toMatrix_mul_conj {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (b : Module.Basis m R (m → R)) (A : Matrix m m R) :
    b.toMatrix (Pi.basisFun R m) * A * (Pi.basisFun R m).toMatrix b =
      LinearMap.toMatrix b b A.mulVecLin := by
  have hA : LinearMap.toMatrix (Pi.basisFun R m) (Pi.basisFun R m) A.mulVecLin = A := by
    ext i j
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Matrix.mulVecLin_apply,
      Pi.basisFun_apply, Matrix.mulVec_single_one, Matrix.col_apply]
  conv_lhs => rw [← hA]
  rw [basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]

private lemma spectrum_nilpotent_sq_subset_zero {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Field 𝕜] {A₁ : Matrix n n 𝕜} (hA₁ : A₁ ^ 2 = 0) :
    spectrum 𝕜 A₁ ⊆ {0} := by
  intro z hz
  by_contra hz0
  rw [Set.mem_singleton_iff] at hz0
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hz
  apply hz
  let invM : Matrix n n 𝕜 := z⁻¹ • 1 + (z⁻¹ ^ 2) • A₁
  refine ⟨⟨z • 1 - A₁, invM, ?_, ?_⟩, rfl⟩
  · simp only [invM, Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, ← sq A₁, hA₁, sub_zero, smul_sub, smul_smul,
      inv_mul_cancel₀ hz0, one_smul]
    rw [sq, mul_assoc, inv_mul_cancel₀ hz0, mul_one, sub_add_cancel]
  · simp only [invM, Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, ← sq A₁, hA₁, smul_zero, add_zero, smul_add, smul_smul,
      mul_inv_cancel₀ hz0, one_smul]
    rw [sq, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul, add_sub_cancel_right]

private lemma spectrum_conj_eq {m 𝕜 : Type*} [Fintype m] [DecidableEq m] [Field 𝕜]
    {Q A : Matrix m m 𝕜} (hQ : IsUnit Q) :
    spectrum 𝕜 (Q⁻¹ * A * Q) = spectrum 𝕜 A := by
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  have hQ1 : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hdet
  have hQ2 : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hdet
  have hQinv : IsUnit Q⁻¹ := ⟨⟨Q⁻¹, Q, hQ2, hQ1⟩, rfl⟩
  ext z
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, not_iff_not,
    show z • (1 : Matrix m m 𝕜) - Q⁻¹ * A * Q = Q⁻¹ * (z • 1 - A) * Q by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ2]]
  refine ⟨fun hU ↦ ?_, fun hU ↦ (hQinv.mul hU).mul hQ⟩
  have h := (hQ.mul hU).mul hQinv
  rwa [show Q * (Q⁻¹ * (z • 1 - A) * Q) * Q⁻¹ = z • 1 - A by
    simp only [Matrix.mul_assoc, hQ1, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hQ1, Matrix.one_mul]] at h

private lemma pow_fromBlocks_diag {n p R : Type*} [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] [Semiring R]
    (A₁ : Matrix n n R) (A₂ : Matrix p p R) (k : ℕ) :
    (fromBlocks A₁ 0 0 A₂) ^ k = fromBlocks (A₁ ^ k) 0 0 (A₂ ^ k) := by
  induction k with
  | zero => simp [fromBlocks_one]
  | succ k ih => rw [pow_succ, ih, fromBlocks_multiply]; simp [pow_succ]

private lemma core_nilpotent_decomp_of_equiv {m 𝕜 : Type*} [Fintype m] [DecidableEq m] [Field 𝕜]
    {A : Matrix m m 𝕜} {n : ℕ} {t : 𝕜} (hn : 2 < n) (ht : t ≠ 0) (hA : A ^ n = t • A ^ 2)
    (e : Fin (Module.finrank 𝕜 (LinearMap.ker (A ^ 2).mulVecLin)) ⊕
      Fin (Module.finrank 𝕜 (LinearMap.range (A ^ 2).mulVecLin)) ≃ m) :
    ∃ (Q : Matrix m m 𝕜)
      (A₁ : Matrix (Fin (Module.finrank 𝕜 (LinearMap.ker (A ^ 2).mulVecLin)))
        (Fin (Module.finrank 𝕜 (LinearMap.ker (A ^ 2).mulVecLin))) 𝕜)
      (A₂ : Matrix (Fin (Module.finrank 𝕜 (LinearMap.range (A ^ 2).mulVecLin)))
        (Fin (Module.finrank 𝕜 (LinearMap.range (A ^ 2).mulVecLin))) 𝕜),
      IsUnit Q ∧ A₁ ^ 2 = 0 ∧ IsUnit A₂ ∧
        (Q⁻¹ * A * Q).submatrix e e = fromBlocks A₁ 0 0 A₂ ∧
        A₂ ^ n = t • A₂ ^ 2 ∧ A₂ ^ (n - 2) = t • (1 : Matrix _ _ 𝕜) ∧
        spectrum 𝕜 A₂ = spectrum 𝕜 A \ {0} := by
  let V₁ := LinearMap.ker (A ^ 2).mulVecLin
  let V₂ := LinearMap.range (A ^ 2).mulVecLin
  have hc : IsCompl V₁ V₂ := isCompl_ker_range_sq_of_pow_eq_smul_sq hn ht hA
  let b₁ := Module.finBasis 𝕜 V₁
  let b₂ := Module.finBasis 𝕜 V₂
  let b := (Module.Basis.extendBasis hc b₁ b₂).reindex e
  let b₀ := Pi.basisFun 𝕜 m
  let Q := b₀.toMatrix b
  let Qinv := b.toMatrix b₀
  have hQQinv : Q * Qinv = 1 := by
    rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self]
  have hQinvQ : Qinv * Q = 1 := by
    rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self]
  have hQunit : IsUnit Q := ⟨⟨Q, Qinv, hQQinv, hQinvQ⟩, rfl⟩
  have hQinv : Q⁻¹ = Qinv := Matrix.inv_eq_right_inv hQQinv
  let f : Module.End 𝕜 (m → 𝕜) := A.mulVecLin
  have hmap₁ : ∀ x ∈ V₁, f x ∈ V₁ := fun x hx ↦ by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
    dsimp only [f]
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      (pow_succ A 2).symm.trans (pow_succ' A 2), ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  have hmap₂ : ∀ x ∈ V₂, f x ∈ V₂ := by
    rintro _ ⟨y, rfl⟩
    exact ⟨A *ᵥ y, by simp only [Matrix.mulVecLin_apply, f, Matrix.mulVec_mulVec,
      (pow_succ A 2).symm.trans (pow_succ' A 2)]⟩
  let f₁ : Module.End 𝕜 V₁ := f.restrict hmap₁
  let f₂ : Module.End 𝕜 V₂ := f.restrict hmap₂
  let A₁ := LinearMap.toMatrix b₁ b₁ f₁
  let A₂ := LinearMap.toMatrix b₂ b₂ f₂
  have hsubmat : (Q⁻¹ * A * Q).submatrix e e = fromBlocks A₁ 0 0 A₂ := by
    rw [hQinv, basis_toMatrix_mul_conj b A]
    ext (i | j) (i' | j') <;>
    · simp only [Matrix.submatrix_apply, LinearMap.toMatrix_apply, b, Module.Basis.reindex_apply,
        Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Module.Basis.extendBasis_apply_inl, Module.Basis.extendBasis_apply_inr,
        Module.Basis.repr_extendBasis_inl, Module.Basis.repr_extendBasis_inr, Matrix.zero_apply]
      first
      | (rw [show f (b₁ i' : m → 𝕜) = (f₁ (b₁ i') : m → 𝕜) from rfl,
          Submodule.prodEquivOfIsCompl_symm_apply_left]; simp [A₁, LinearMap.toMatrix_apply])
      | (rw [show f (b₂ j' : m → 𝕜) = (f₂ (b₂ j') : m → 𝕜) from rfl,
          Submodule.prodEquivOfIsCompl_symm_apply_right]; simp [A₂, LinearMap.toMatrix_apply])
  have hf₁_sq : f₁ ^ 2 = 0 := by
    rw [Module.End.pow_restrict 2 hmap₁]
    ext ⟨x, hx⟩ i
    simpa [f, ← mulVecLin_pow A 2] using congr_fun (LinearMap.mem_ker.mp hx) i
  have hA₁_sq : A₁ ^ 2 = 0 := by
    change LinearMap.toMatrixAlgEquiv b₁ f₁ ^ 2 = 0
    rw [← map_pow, hf₁_sq, map_zero]
  have hf₂_bij : Function.Bijective f₂ := by
    have hbij := LinearMap.bijective_restrict_range_pow_of_stable f 2
      (ker_mulVecLin_cubed_eq hn ht hA) (range_mulVecLin_cubed_eq hn ht hA)
    let eR : V₂ ≃ₗ[𝕜] LinearMap.range (f ^ 2) :=
      LinearEquiv.ofEq _ _ (congrArg LinearMap.range (mulVecLin_pow A 2))
    exact (show eR.symm ∘ (f.restrict (f.mapsTo_range_pow 2)) ∘ eR = f₂ from rfl) ▸
      eR.symm.bijective.comp (hbij.comp eR.bijective)
  have hA₂_unit : IsUnit A₂ := by
    let e₂ := LinearEquiv.ofBijective f₂ hf₂_bij
    have hf₂_unit : IsUnit f₂ := ⟨⟨f₂, e₂.symm.toLinearMap, LinearMap.ext e₂.apply_symm_apply,
      LinearMap.ext e₂.symm_apply_apply⟩, rfl⟩
    exact hf₂_unit.map (LinearMap.toMatrixAlgEquiv b₂)
  have hreidx : (Q⁻¹ * A * Q).submatrix e e =
      Matrix.reindexAlgEquiv 𝕜 𝕜 e.symm (Q⁻¹ * A * Q) := rfl
  have hB_sqc : (fromBlocks A₁ 0 0 A₂) ^ n = t • (fromBlocks A₁ 0 0 A₂) ^ 2 := by
    have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQunit
    have hQpow : ∀ k : ℕ, (Q⁻¹ * A * Q) ^ k = Q⁻¹ * A ^ k * Q := fun k ↦ by
      induction k with
      | zero => simp [Matrix.nonsing_inv_mul _ hdet]
      | succ k ih =>
        rw [pow_succ, ih, pow_succ]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Q Q⁻¹, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
    rw [← hsubmat, hreidx, ← map_pow, ← map_pow, hQpow n, hQpow 2, hA, Matrix.mul_smul,
      Matrix.smul_mul, map_smul]
  have hA₂_sqc : A₂ ^ n = t • A₂ ^ 2 := by
    rw [pow_fromBlocks_diag, pow_fromBlocks_diag, Matrix.fromBlocks_smul, smul_zero,
      Matrix.fromBlocks_inj] at hB_sqc
    exact hB_sqc.2.2.2
  have hA₂_pow : A₂ ^ (n - 2) = t • (1 : Matrix _ _ 𝕜) := (hA₂_unit.pow 2).mul_left_cancel <| by
    rw [← pow_add, show 2 + (n - 2) = n by omega, hA₂_sqc, Matrix.mul_smul, Matrix.mul_one]
  have hspec : spectrum 𝕜 A₂ = spectrum 𝕜 A \ {0} := by
    have h1 : spectrum 𝕜 (fromBlocks A₁ 0 0 A₂) = spectrum 𝕜 A := by
      rw [← hsubmat, hreidx, AlgEquiv.spectrum_eq, spectrum_conj_eq hQunit]
    have h2 : spectrum 𝕜 (fromBlocks A₁ 0 0 A₂) = spectrum 𝕜 A₁ ∪ spectrum 𝕜 A₂ := by
      ext z
      simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Set.mem_union]
      have hsub : z • (1 : Matrix _ _ 𝕜) - fromBlocks A₁ 0 0 A₂ =
          fromBlocks (z • 1 - A₁) 0 0 (z • 1 - A₂) := by
        ext (i | j) (i' | j') <;> simp [Matrix.one_apply]
      rw [hsub, Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₁₂, IsUnit.mul_iff,
        ← Matrix.isUnit_iff_isUnit_det, ← Matrix.isUnit_iff_isUnit_det, not_and_or]
    have h0_not_mem : (0 : 𝕜) ∉ spectrum 𝕜 A₂ := by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub, IsUnit.neg_iff]
      exact not_not.mpr hA₂_unit
    rw [← h1, h2, Set.union_sdiff_distrib,
      Set.sdiff_eq_empty.mpr (spectrum_nilpotent_sq_subset_zero hA₁_sq), Set.empty_union,
      Set.sdiff_singleton_eq_self h0_not_mem]
  exact ⟨Q, A₁, A₂, hQunit, hA₁_sq, hA₂_unit, hsubmat, hA₂_sqc, hA₂_pow, hspec⟩

/-- Theorem 2.1 (Eq. (11), Eq. (12), and L225): for any
square-cyclic matrix `A` (`A ^ n = t • A ^ 2` with `2 < n` and `t ≠ 0`), there exist
`N₁ = dim ker (A ^ 2)`, `N₂ = dim range (A ^ 2)`, a block-splitting equivalence
`e : Fin N₁ ⊕ Fin N₂ ≃ m`, an invertible matrix `Q`, a nilpotent block `A₁` (`A₁ ^ 2 = 0`), and
an invertible block `A₂` such that `(Q⁻¹ * A * Q).submatrix e e = fromBlocks A₁ 0 0 A₂`,
`A₂ ^ n = t • A₂ ^ 2`, `A₂ ^ (n - 2) = t • 1`, and `spectrum 𝕜 A₂ = spectrum 𝕜 A \ {0}`. -/
theorem core_nilpotent_decomp {m 𝕜 : Type*} [Fintype m] [DecidableEq m] [Field 𝕜]
    {A : Matrix m m 𝕜} {n : ℕ} {t : 𝕜} (hn : 2 < n) (ht : t ≠ 0) (hA : A ^ n = t • A ^ 2) :
    ∃ (N₁ N₂ : ℕ) (e : Fin N₁ ⊕ Fin N₂ ≃ m) (Q : Matrix m m 𝕜)
      (A₁ : Matrix (Fin N₁) (Fin N₁) 𝕜) (A₂ : Matrix (Fin N₂) (Fin N₂) 𝕜),
      N₁ = Module.finrank 𝕜 (LinearMap.ker (A ^ 2).mulVecLin) ∧
        N₂ = Module.finrank 𝕜 (LinearMap.range (A ^ 2).mulVecLin) ∧
        IsUnit Q ∧ A₁ ^ 2 = 0 ∧ IsUnit A₂ ∧
        (Q⁻¹ * A * Q).submatrix e e = fromBlocks A₁ 0 0 A₂ ∧
        A₂ ^ n = t • A₂ ^ 2 ∧
        A₂ ^ (n - 2) = t • (1 : Matrix (Fin N₂) (Fin N₂) 𝕜) ∧
        spectrum 𝕜 A₂ = spectrum 𝕜 A \ {0} := by
  have hc := isCompl_ker_range_sq_of_pow_eq_smul_sq hn ht hA
  let e := Fintype.equivOfCardEq (by
    simp [Submodule.finrank_add_eq_of_isCompl hc, Module.finrank_fintype_fun_eq_card] :
      Fintype.card (Fin (Module.finrank 𝕜 (LinearMap.ker (A ^ 2).mulVecLin)) ⊕
        Fin (Module.finrank 𝕜 (LinearMap.range (A ^ 2).mulVecLin))) = Fintype.card m)
  obtain ⟨Q, A₁, A₂, hQ, hA₁, hA₂, hsub, hsqc, hpow, hspec⟩ :=
    core_nilpotent_decomp_of_equiv hn ht hA e
  exact ⟨_, _, e, Q, A₁, A₂, rfl, rfl, hQ, hA₁, hA₂, hsub, hsqc, hpow, hspec⟩

/-- Specialization of Theorem 2.1 to `m = Fin N` using the canonical block
identification `finSumFinEquiv.trans (finCongr hN)`. -/
theorem core_nilpotent_decomp_fin {N : ℕ} {𝕜 : Type*} [Field 𝕜]
    {A : Matrix (Fin N) (Fin N) 𝕜} {n : ℕ} {t : 𝕜} (hn : 2 < n) (ht : t ≠ 0)
    (hA : A ^ n = t • A ^ 2) :
    ∃ (N₁ N₂ : ℕ) (hN : N₁ + N₂ = N) (Q : Matrix (Fin N) (Fin N) 𝕜)
      (A₁ : Matrix (Fin N₁) (Fin N₁) 𝕜) (A₂ : Matrix (Fin N₂) (Fin N₂) 𝕜),
      N₁ = Module.finrank 𝕜 (LinearMap.ker (A ^ 2).mulVecLin) ∧
        N₂ = Module.finrank 𝕜 (LinearMap.range (A ^ 2).mulVecLin) ∧
        IsUnit Q ∧ A₁ ^ 2 = 0 ∧ IsUnit A₂ ∧
        (Q⁻¹ * A * Q).submatrix (finSumFinEquiv.trans (finCongr hN))
          (finSumFinEquiv.trans (finCongr hN)) = fromBlocks A₁ 0 0 A₂ ∧
        A₂ ^ n = t • A₂ ^ 2 ∧
        A₂ ^ (n - 2) = t • (1 : Matrix (Fin N₂) (Fin N₂) 𝕜) ∧
        spectrum 𝕜 A₂ = spectrum 𝕜 A \ {0} := by
  have hc := isCompl_ker_range_sq_of_pow_eq_smul_sq hn ht hA
  have hsum : Module.finrank 𝕜 (LinearMap.ker (A ^ 2).mulVecLin) +
      Module.finrank 𝕜 (LinearMap.range (A ^ 2).mulVecLin) = N := by
    rw [Submodule.finrank_add_eq_of_isCompl hc, Module.finrank_fin_fun]
  obtain ⟨Q, A₁, A₂, hQ, hA₁, hA₂, hsub, hsqc, hpow, hspec⟩ :=
    core_nilpotent_decomp_of_equiv hn ht hA (finSumFinEquiv.trans (finCongr hsum))
  exact ⟨_, _, hsum, Q, A₁, A₂, rfl, rfl, hQ, hA₁, hA₂, hsub, hsqc, hpow, hspec⟩

end CoreNilpotent

section BlockReduction

/-- Similarity and reindexing preserve membership in `commutatorSolSet`, matching the WLOG
block-diagonal reduction in Eqs. (12)–(13). -/
theorem mem_commutatorSolSet_conj_submatrix_iff {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [CommRing R] {Q A Y X : Matrix m m R} (hQ : IsUnit Q) (e : n ≃ m) :
    (Q⁻¹ * X * Q).submatrix e e ∈
        commutatorSolSet ((Q⁻¹ * A * Q).submatrix e e) ((Q⁻¹ * Y * Q).submatrix e e) ↔
      X ∈ commutatorSolSet A Y := by
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  have hQinv : IsUnit Q⁻¹ :=
    ⟨⟨Q⁻¹, Q, Matrix.nonsing_inv_mul Q hdet, Matrix.mul_nonsing_inv Q hdet⟩, rfl⟩
  have hconj := conj_mem_commutatorSolSet_iff (A := A) (Y := Y) (X := X) hQinv
  rw [Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul Q hdet)] at hconj
  rw [← hconj, mem_commutatorSolSet_iff, mem_commutatorSolSet_iff]
  have hinj := Matrix.submatrix_injective (α := R) e.surjective e.surjective
  simp only [Matrix.submatrix_mul_equiv _ _ e e e, show ∀ M N : Matrix m m R,
    M.submatrix e e - N.submatrix e e = (M - N).submatrix e e from fun _ _ ↦ rfl,
    show ∀ M N : Matrix m m R, M.submatrix e e = N.submatrix e e ↔ M = N from
      fun _ _ ↦ ⟨fun h ↦ hinj h, fun h ↦ by rw [h]⟩]

/-- Block-matrix expansion Eq. (14) of the homogeneous Yang–Baxter equation
`A * X * A = X * A * X` for `A = fromBlocks A₁ 0 0 A₂` and `X = fromBlocks X₁ X₂ X₃ X₄`. -/
theorem mem_ybmeSolSet_fromBlocks_iff {n p R : Type*} [Fintype n] [Fintype p] [Semiring R]
    {A₁ : Matrix n n R} {A₂ : Matrix p p R}
    {X₁ : Matrix n n R} {X₂ : Matrix n p R} {X₃ : Matrix p n R} {X₄ : Matrix p p R} :
    fromBlocks X₁ X₂ X₃ X₄ ∈ ybmeSolSet (fromBlocks A₁ 0 0 A₂) ↔
      A₁ * X₁ * A₁ = X₁ * A₁ * X₁ + X₂ * A₂ * X₃ ∧
        A₁ * X₂ * A₂ = X₁ * A₁ * X₂ + X₂ * A₂ * X₄ ∧
        A₂ * X₃ * A₁ = X₃ * A₁ * X₁ + X₄ * A₂ * X₃ ∧
        A₂ * X₄ * A₂ = X₃ * A₁ * X₂ + X₄ * A₂ * X₄ := by
  rw [mem_ybmeSolSet_iff]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  exact Matrix.fromBlocks_inj

/-- Block-matrix expansion Eq. (16) / Eq. (17) of the commutator equation
`A * X - X * A = Y` for block-diagonal `A = fromBlocks A₁ 0 0 A₂`. -/
theorem commutator_fromBlocks_eq_iff {n p R : Type*} [Fintype n] [Fintype p] [Ring R]
    {A₁ : Matrix n n R} {A₂ : Matrix p p R}
    {X₁ Y₁ : Matrix n n R} {X₂ Y₂ : Matrix n p R}
    {X₃ Y₃ : Matrix p n R} {X₄ Y₄ : Matrix p p R} :
    fromBlocks A₁ 0 0 A₂ * fromBlocks X₁ X₂ X₃ X₄ -
        fromBlocks X₁ X₂ X₃ X₄ * fromBlocks A₁ 0 0 A₂ = fromBlocks Y₁ Y₂ Y₃ Y₄ ↔
      A₁ * X₁ - X₁ * A₁ = Y₁ ∧
        A₁ * X₂ - X₂ * A₂ = Y₂ ∧
        A₂ * X₃ - X₃ * A₁ = Y₃ ∧
        A₂ * X₄ - X₄ * A₂ = Y₄ := by
  have hsub : ∀ (A' A'' : Matrix n n R) (B' B'' : Matrix n p R)
      (C' C'' : Matrix p n R) (D' D'' : Matrix p p R),
      fromBlocks A' B' C' D' - fromBlocks A'' B'' C'' D'' =
        fromBlocks (A' - A'') (B' - B'') (C' - C'') (D' - D'') := fun _ _ _ _ _ _ _ _ ↦ by
    rw [sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]; simp [sub_eq_add_neg]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hsub]
  exact Matrix.fromBlocks_inj

/-- Theorem 2.2 (i): when `T` is invertible and `L ^ 2 = 0`, the Sylvester
equation `T * Z - Z * L = D` holds if and only if `Z = T⁻¹ * (D + T⁻¹ * D * L)`. -/
theorem nil_inv_Syl_left {r l R : Type*} [Fintype r] [Fintype l]
    [DecidableEq r] [DecidableEq l] [CommRing R]
    {T : Matrix r r R} {L : Matrix l l R} (hT : IsUnit T) (hL : L ^ 2 = 0)
    (Z D : Matrix r l R) :
    T * Z - Z * L = D ↔ Z = T⁻¹ * (D + T⁻¹ * D * L) := by
  have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hTT : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hdet
  have hTinvT : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hdet
  constructor
  · intro h
    have hZ : Z = T⁻¹ * (D + Z * L) := by
      calc Z = (T⁻¹ * T) * Z := by rw [hTinvT, Matrix.one_mul]
        _ = T⁻¹ * (D + Z * L) := by rw [Matrix.mul_assoc, ← h, sub_add_cancel]
    (conv_lhs => rw [hZ]); rw [hZ]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, ← sq L, hL, Matrix.mul_zero,
      add_zero]
  · intro hZ
    rw [hZ, show T * (T⁻¹ * (D + T⁻¹ * D * L)) = D + T⁻¹ * D * L by
      rw [← Matrix.mul_assoc, hTT, Matrix.one_mul]]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, ← sq L, hL, Matrix.mul_zero,
      add_zero, add_sub_cancel_right]

/-- Theorem 2.2 (ii): when `L` is invertible and `T ^ 2 = 0`, the Sylvester
equation `T * Z - Z * L = D` holds if and only if `Z = -(D + T * D * L⁻¹) * L⁻¹`. -/
theorem nil_inv_Syl_right {r l R : Type*} [Fintype r] [Fintype l]
    [DecidableEq r] [DecidableEq l] [CommRing R]
    {T : Matrix r r R} {L : Matrix l l R} (hL : IsUnit L) (hT : T ^ 2 = 0)
    (Z D : Matrix r l R) :
    T * Z - Z * L = D ↔ Z = -(D + T * D * L⁻¹) * L⁻¹ := by
  have hdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  have hLL : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hdet
  have hLinvL : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L hdet
  constructor
  · intro h
    have hZ : Z = (T * Z - D) * L⁻¹ := by
      calc Z = Z * (L * L⁻¹) := by rw [hLL, Matrix.mul_one]
        _ = (T * Z - D) * L⁻¹ := by rw [← Matrix.mul_assoc, ← h, sub_sub_cancel]
    (conv_lhs => rw [hZ]); rw [hZ]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T T, ← sq T, hT, Matrix.zero_mul, zero_sub]
    simp only [Matrix.neg_mul, Matrix.add_mul, Matrix.mul_assoc]; abel
  · intro hZ
    rw [hZ]
    have hTZ : T * (-(D + T * D * L⁻¹) * L⁻¹) = -(T * D * L⁻¹) := by
      simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc T T, ← sq T, hT, Matrix.zero_mul, add_zero]
    rw [hTZ, show -(D + T * D * L⁻¹) * L⁻¹ * L = -(D + T * D * L⁻¹) by
      rw [Matrix.mul_assoc, hLinvL, Matrix.mul_one]]
    abel

/-- Canonical unique solution Eq. (18) / Eq. (20) for `X₂` in terms of `Y₂` from
`A₁ * X₂ - X₂ * A₂ = Y₂`: `hatY₂ A₁ A₂ Y₂ = -(Y₂ + A₁ * Y₂ * A₂⁻¹) * A₂⁻¹`. -/
@[expose]
noncomputable def hatY₂ {n p R : Type*} [Fintype n] [Fintype p] [DecidableEq p] [CommRing R]
    (A₁ : Matrix n n R) (A₂ : Matrix p p R) (Y₂ : Matrix n p R) : Matrix n p R :=
  -(Y₂ + A₁ * Y₂ * A₂⁻¹) * A₂⁻¹

/-- Definitional characterization of `hatY₂`. -/
theorem hatY₂_def {n p R : Type*} [Fintype n] [Fintype p] [DecidableEq p] [CommRing R] :
    (hatY₂ : Matrix n n R → Matrix p p R → Matrix n p R → Matrix n p R) =
      fun A₁ A₂ Y₂ ↦ -(Y₂ + A₁ * Y₂ * A₂⁻¹) * A₂⁻¹ :=
  rfl

/-- Unfolding formula for `hatY₂ A₁ A₂ Y₂`. -/
theorem hatY₂_eq {n p R : Type*} [Fintype n] [Fintype p] [DecidableEq p] [CommRing R]
    (A₁ : Matrix n n R) (A₂ : Matrix p p R) (Y₂ : Matrix n p R) :
    hatY₂ A₁ A₂ Y₂ = -(Y₂ + A₁ * Y₂ * A₂⁻¹) * A₂⁻¹ :=
  rfl

/-- Vanishing of `hatY₂` when `Y₂ = 0`. -/
@[simp, grind =]
theorem hatY₂_zero {n p R : Type*} [Fintype n] [Fintype p] [DecidableEq p] [CommRing R]
    (A₁ : Matrix n n R) (A₂ : Matrix p p R) :
    hatY₂ A₁ A₂ 0 = 0 := by
  simp [hatY₂]

/-- Canonical unique solution Eq. (19) / Eq. (21) for `X₃` in terms of `Y₃` from
`A₂ * X₃ - X₃ * A₁ = Y₃`: `hatY₃ A₁ A₂ Y₃ = A₂⁻¹ * (Y₃ + A₂⁻¹ * Y₃ * A₁)`. -/
@[expose]
noncomputable def hatY₃ {n p R : Type*} [Fintype n] [Fintype p] [DecidableEq p] [CommRing R]
    (A₁ : Matrix n n R) (A₂ : Matrix p p R) (Y₃ : Matrix p n R) : Matrix p n R :=
  A₂⁻¹ * (Y₃ + A₂⁻¹ * Y₃ * A₁)

/-- Definitional characterization of `hatY₃`. -/
theorem hatY₃_def {n p R : Type*} [Fintype n] [Fintype p] [DecidableEq p] [CommRing R] :
    (hatY₃ : Matrix n n R → Matrix p p R → Matrix p n R → Matrix p n R) =
      fun A₁ A₂ Y₃ ↦ A₂⁻¹ * (Y₃ + A₂⁻¹ * Y₃ * A₁) :=
  rfl

/-- Unfolding formula for `hatY₃ A₁ A₂ Y₃`. -/
theorem hatY₃_eq {n p R : Type*} [Fintype n] [Fintype p] [DecidableEq p] [CommRing R]
    (A₁ : Matrix n n R) (A₂ : Matrix p p R) (Y₃ : Matrix p n R) :
    hatY₃ A₁ A₂ Y₃ = A₂⁻¹ * (Y₃ + A₂⁻¹ * Y₃ * A₁) :=
  rfl

/-- Vanishing of `hatY₃` when `Y₃ = 0`. -/
@[simp, grind =]
theorem hatY₃_zero {n p R : Type*} [Fintype n] [Fintype p] [DecidableEq p] [CommRing R]
    (A₁ : Matrix n n R) (A₂ : Matrix p p R) :
    hatY₃ A₁ A₂ 0 = 0 := by
  simp [hatY₃]

/-- Equivalence `A₁ * X₂ - X₂ * A₂ = Y₂ ↔ X₂ = hatY₂ A₁ A₂ Y₂` when `A₁ ^ 2 = 0` and `A₂` is
invertible. -/
theorem sylvester_eq_iff_eq_hatY₂ {n p R : Type*} [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] [CommRing R]
    {A₁ : Matrix n n R} {A₂ : Matrix p p R} (hA₁ : A₁ ^ 2 = 0) (hA₂ : IsUnit A₂)
    (X₂ Y₂ : Matrix n p R) :
    A₁ * X₂ - X₂ * A₂ = Y₂ ↔ X₂ = hatY₂ A₁ A₂ Y₂ :=
  nil_inv_Syl_right hA₂ hA₁ X₂ Y₂

/-- Forward form of `sylvester_eq_iff_eq_hatY₂`. -/
theorem eq_hatY₂_of_sylvester {n p R : Type*} [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] [CommRing R]
    {A₁ : Matrix n n R} {A₂ : Matrix p p R} (hA₁ : A₁ ^ 2 = 0) (hA₂ : IsUnit A₂)
    {X₂ Y₂ : Matrix n p R} (h : A₁ * X₂ - X₂ * A₂ = Y₂) :
    X₂ = hatY₂ A₁ A₂ Y₂ :=
  (sylvester_eq_iff_eq_hatY₂ hA₁ hA₂ X₂ Y₂).mp h

/-- Equivalence `A₂ * X₃ - X₃ * A₁ = Y₃ ↔ X₃ = hatY₃ A₁ A₂ Y₃` when `A₂` is invertible and
`A₁ ^ 2 = 0`. -/
theorem sylvester_eq_iff_eq_hatY₃ {n p R : Type*} [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] [CommRing R]
    {A₁ : Matrix n n R} {A₂ : Matrix p p R} (hA₂ : IsUnit A₂) (hA₁ : A₁ ^ 2 = 0)
    (X₃ Y₃ : Matrix p n R) :
    A₂ * X₃ - X₃ * A₁ = Y₃ ↔ X₃ = hatY₃ A₁ A₂ Y₃ :=
  nil_inv_Syl_left hA₂ hA₁ X₃ Y₃

/-- Forward form of `sylvester_eq_iff_eq_hatY₃`. -/
theorem eq_hatY₃_of_sylvester {n p R : Type*} [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] [CommRing R]
    {A₁ : Matrix n n R} {A₂ : Matrix p p R} (hA₂ : IsUnit A₂) (hA₁ : A₁ ^ 2 = 0)
    {X₃ Y₃ : Matrix p n R} (h : A₂ * X₃ - X₃ * A₁ = Y₃) :
    X₃ = hatY₃ A₁ A₂ Y₃ :=
  (sylvester_eq_iff_eq_hatY₃ hA₂ hA₁ X₃ Y₃).mp h

end BlockReduction

section NecessaryY1Y4AndReducedSystem

/-- Nilpotent part (Eq. (22) and Eq. (23)) of Lemma 2.2: if
`A₁ ^ 2 = 0` and `A₁ * X₁ - X₁ * A₁ = Y₁`, then `A₁ * Y₁ + Y₁ * A₁ = 0` and `A₁ * Y₁ * A₁ = 0`.
-/
theorem necesY1Y4_nil {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {A₁ X₁ Y₁ : Matrix n n R} (hA₁ : A₁ ^ 2 = 0) (hY₁ : A₁ * X₁ - X₁ * A₁ = Y₁) :
    A₁ * Y₁ + Y₁ * A₁ = 0 ∧ A₁ * Y₁ * A₁ = 0 := by
  have hL : A₁ * Y₁ = -(A₁ * X₁ * A₁) := by
    rw [← hY₁, Matrix.mul_sub, ← Matrix.mul_assoc A₁ A₁, ← sq, hA₁, Matrix.zero_mul, zero_sub,
      ← Matrix.mul_assoc]
  have hR : Y₁ * A₁ = A₁ * X₁ * A₁ := by
    rw [← hY₁, Matrix.sub_mul, Matrix.mul_assoc X₁, ← sq, hA₁, Matrix.mul_zero, sub_zero]
  refine ⟨by rw [hL, hR, neg_add_cancel], ?_⟩
  rw [hL, Matrix.neg_mul, Matrix.mul_assoc, ← sq, hA₁, Matrix.mul_zero, neg_zero]

/-- Eq. (24) of Lemma 2.2: if `A₂` is invertible, `2 < n`,
`A₂ ^ n = t • A₂ ^ 2`, and `A₂ * X₄ - X₄ * A₂ = Y₄`, then
`t • Y₄ = ∑ s ∈ Finset.range (n - 1), A₂ ^ s * Y₄ * A₂ ^ (n - 2 - s)`.
(Does not require `t ≠ 0`.) -/
theorem necesY1Y4_inv_tY2 {p R : Type*} [Fintype p] [DecidableEq p] [CommRing R]
    {A₂ X₄ Y₄ : Matrix p p R} {n : ℕ} {t : R}
    (hA₂ : IsUnit A₂) (hn : 2 < n) (hA₂_sqc : A₂ ^ n = t • A₂ ^ 2)
    (hY₄ : A₂ * X₄ - X₄ * A₂ = Y₄) :
    t • Y₄ = ∑ s ∈ Finset.range (n - 1), A₂ ^ s * Y₄ * A₂ ^ (n - 2 - s) := by
  have hdet : IsUnit A₂.det := (Matrix.isUnit_iff_isUnit_det A₂).mp hA₂
  have hconj := congrArg (fun M ↦ A₂⁻¹ * M * A₂⁻¹) (necesY hn hA₂_sqc hY₄)
  have hL : A₂⁻¹ * (t • (A₂ * Y₄ * A₂)) * A₂⁻¹ = t • Y₄ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one, ← Matrix.mul_assoc A₂⁻¹ A₂,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  rw [hL, Finset.mul_sum, Finset.sum_mul] at hconj
  rw [hconj]
  refine Finset.sum_bij (fun s _ ↦ s - 1)
    (fun s hs ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hs; omega))
    (fun s₁ hs₁ s₂ hs₂ h ↦ by rw [Finset.mem_Icc] at hs₁ hs₂; omega)
    (fun b hb ↦ ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hb; omega⟩,
      by omega⟩) fun s hs ↦ ?_
  rw [Finset.mem_Icc] at hs
  have hs1 : A₂⁻¹ * A₂ ^ s = A₂ ^ (s - 1) := by
    conv_lhs => rw [show s = 1 + (s - 1) by omega, pow_add, pow_one]
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  have hs2 : A₂ ^ (n - s) * A₂⁻¹ = A₂ ^ (n - 2 - (s - 1)) := by
    conv_lhs => rw [show n - s = (n - 2 - (s - 1)) + 1 by omega, pow_add, pow_one]
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  simp only [Matrix.mul_assoc] at *
  rw [← Matrix.mul_assoc A₂⁻¹ (A₂ ^ s), hs1, hs2]

/-- Invertible part (Eq. (24) and Eq. (25)) of Lemma 2.2: if `A₂` is
invertible, `2 < n`, `t ≠ 0`, `A₂ ^ n = t • A₂ ^ 2`, and `A₂ * X₄ - X₄ * A₂ = Y₄`, then both
`t • Y₄ = ∑ s ∈ Finset.range (n - 1), A₂ ^ s * Y₄ * A₂ ^ (n - 2 - s)` and
`0 = Y₄ + ∑ s ∈ Finset.Icc 1 (n - 3), A₂ ^ s * Y₄ * (A₂⁻¹) ^ s` hold. -/
theorem necesY1Y4_inv {p R : Type*} [Fintype p] [DecidableEq p] [Field R]
    {A₂ X₄ Y₄ : Matrix p p R} {n : ℕ} {t : R}
    (hA₂ : IsUnit A₂) (hn : 2 < n) (ht : t ≠ 0) (hA₂_sqc : A₂ ^ n = t • A₂ ^ 2)
    (hY₄ : A₂ * X₄ - X₄ * A₂ = Y₄) :
    t • Y₄ = ∑ s ∈ Finset.range (n - 1), A₂ ^ s * Y₄ * A₂ ^ (n - 2 - s) ∧
      0 = Y₄ + ∑ s ∈ Finset.Icc 1 (n - 3), A₂ ^ s * Y₄ * (A₂⁻¹) ^ s := by
  have htY₂ := necesY1Y4_inv_tY2 hA₂ hn hA₂_sqc hY₄
  refine ⟨htY₂, ?_⟩
  have hdet : IsUnit A₂.det := (Matrix.isUnit_iff_isUnit_det A₂).mp hA₂
  have hA₂_pow : A₂ ^ (n - 2) = t • (1 : Matrix p p R) :=
    (hA₂.pow 2).mul_left_cancel <| by
      rw [← pow_add, show 2 + (n - 2) = n by omega, hA₂_sqc, Matrix.mul_smul, Matrix.mul_one]
  have hterm : ∀ s ∈ Finset.Icc 1 (n - 3),
      A₂ ^ s * Y₄ * A₂ ^ (n - 2 - s) = t • (A₂ ^ s * Y₄ * (A₂⁻¹) ^ s) := fun s hs ↦ by
    rw [Finset.mem_Icc] at hs
    have hcomm : Commute A₂ A₂⁻¹ :=
      (Matrix.mul_nonsing_inv A₂ hdet).trans (Matrix.nonsing_inv_mul A₂ hdet).symm
    have hpow_inv : A₂ ^ (n - 2 - s) = t • (A₂⁻¹) ^ s := by
      calc A₂ ^ (n - 2 - s)
          = (A₂ ^ (n - 2 - s) * A₂ ^ s) * (A₂⁻¹) ^ s := by
              rw [Matrix.mul_assoc, ← hcomm.mul_pow, Matrix.mul_nonsing_inv A₂ hdet,
                one_pow, Matrix.mul_one]
        _ = t • (A₂⁻¹) ^ s := by
              rw [← pow_add, show n - 2 - s + s = n - 2 by omega, hA₂_pow, Matrix.smul_mul,
                Matrix.one_mul]
    rw [hpow_inv, Matrix.mul_smul]
  have hsplit : ∑ s ∈ Finset.range (n - 1), A₂ ^ s * Y₄ * A₂ ^ (n - 2 - s) =
      t • Y₄ + ∑ s ∈ Finset.Icc 1 (n - 3), A₂ ^ s * Y₄ * A₂ ^ (n - 2 - s) + t • Y₄ := by
    have hmid : ∑ k ∈ Finset.range (n - 3), A₂ ^ (k + 1) * Y₄ * A₂ ^ (n - 2 - (k + 1)) =
        ∑ s ∈ Finset.Icc 1 (n - 3), A₂ ^ s * Y₄ * A₂ ^ (n - 2 - s) :=
      Finset.sum_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun b hb ↦ ⟨b - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hb; omega),
          by rw [Finset.mem_Icc] at hb; omega⟩) (fun _ _ ↦ rfl)
    rw [show n - 1 = (n - 2) + 1 by omega, Finset.sum_range_succ, tsub_self, pow_zero,
      Matrix.mul_one, hA₂_pow, Matrix.smul_mul, Matrix.one_mul]
    conv_lhs =>
      lhs; rw [show n - 2 = (n - 3) + 1 by omega, Finset.sum_range_succ',
        ← show n - 2 = (n - 3) + 1 by omega]
    rw [pow_zero, Matrix.one_mul, tsub_zero, hA₂_pow, Matrix.mul_smul, Matrix.mul_one, hmid]
    abel
  rw [hsplit, Finset.sum_congr rfl hterm, ← Finset.smul_sum] at htY₂
  have ht_zero : 0 = t • (Y₄ + ∑ s ∈ Finset.Icc 1 (n - 3), A₂ ^ s * Y₄ * (A₂⁻¹) ^ s) := by
    rw [smul_add]
    simpa [sub_self, add_sub_cancel_left] using congrArg (fun M ↦ M - t • Y₄) htY₂
  simpa [smul_smul, inv_mul_cancel₀ ht, one_smul] using congrArg (fun M ↦ t⁻¹ • M) ht_zero

/-- Lemma 2.2 on the block decomposition Eq. (12), Eq. (13),
Eq. (15) with `A₁ ^ 2 = 0`, `IsUnit A₂`, and `A₂ ^ n = t • A₂ ^ 2`. -/
theorem necesY1Y4 {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] [Field R]
    {A₁ : Matrix n₁ n₁ R} {A₂ : Matrix n₂ n₂ R}
    {X₁ Y₁ : Matrix n₁ n₁ R} {X₂ Y₂ : Matrix n₁ n₂ R}
    {X₃ Y₃ : Matrix n₂ n₁ R} {X₄ Y₄ : Matrix n₂ n₂ R}
    {n : ℕ} {t : R}
    (hA₁ : A₁ ^ 2 = 0) (hA₂ : IsUnit A₂) (hn : 2 < n) (ht : t ≠ 0)
    (hA₂_sqc : A₂ ^ n = t • A₂ ^ 2)
    (hY : fromBlocks A₁ 0 0 A₂ * fromBlocks X₁ X₂ X₃ X₄ -
      fromBlocks X₁ X₂ X₃ X₄ * fromBlocks A₁ 0 0 A₂ = fromBlocks Y₁ Y₂ Y₃ Y₄) :
    A₁ * Y₁ + Y₁ * A₁ = 0 ∧
      A₁ * Y₁ * A₁ = 0 ∧
      t • Y₄ = ∑ s ∈ Finset.range (n - 1), A₂ ^ s * Y₄ * A₂ ^ (n - 2 - s) ∧
      0 = Y₄ + ∑ s ∈ Finset.Icc 1 (n - 3), A₂ ^ s * Y₄ * (A₂⁻¹) ^ s := by
  rcases commutator_fromBlocks_eq_iff.mp hY with ⟨hY₁, _, _, hY₄⟩
  have hn1 := necesY1Y4_nil hA₁ hY₁
  have hn2 := necesY1Y4_inv hA₂ hn ht hA₂_sqc hY₄
  exact ⟨hn1.1, hn1.2, hn2.1, hn2.2⟩

/-- Variant of Lemma 2.2 deriving `A₂ ^ n = t • A₂ ^ 2` directly from the
square-cyclic condition on the block matrix `fromBlocks A₁ 0 0 A₂`. -/
theorem necesY1Y4_of_sqc {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] [Field R]
    {A₁ : Matrix n₁ n₁ R} {A₂ : Matrix n₂ n₂ R}
    {X₁ Y₁ : Matrix n₁ n₁ R} {X₂ Y₂ : Matrix n₁ n₂ R}
    {X₃ Y₃ : Matrix n₂ n₁ R} {X₄ Y₄ : Matrix n₂ n₂ R}
    {n : ℕ} {t : R}
    (hA₁ : A₁ ^ 2 = 0) (hA₂ : IsUnit A₂) (hn : 2 < n) (ht : t ≠ 0)
    (hA_sqc : (fromBlocks A₁ 0 0 A₂) ^ n = t • (fromBlocks A₁ 0 0 A₂) ^ 2)
    (hY : fromBlocks A₁ 0 0 A₂ * fromBlocks X₁ X₂ X₃ X₄ -
      fromBlocks X₁ X₂ X₃ X₄ * fromBlocks A₁ 0 0 A₂ = fromBlocks Y₁ Y₂ Y₃ Y₄) :
    A₁ * Y₁ + Y₁ * A₁ = 0 ∧
      A₁ * Y₁ * A₁ = 0 ∧
      t • Y₄ = ∑ s ∈ Finset.range (n - 1), A₂ ^ s * Y₄ * A₂ ^ (n - 2 - s) ∧
      0 = Y₄ + ∑ s ∈ Finset.Icc 1 (n - 3), A₂ ^ s * Y₄ * (A₂⁻¹) ^ s :=
  necesY1Y4 hA₁ hA₂ hn ht (by
    rw [pow_fromBlocks_diag, pow_fromBlocks_diag, Matrix.fromBlocks_smul, smul_zero,
      Matrix.fromBlocks_inj] at hA_sqc
    exact hA_sqc.2.2.2) hY

/-- Full reduction Eq. (27) of `commutatorSolSet (fromBlocks A₁ 0 0 A₂)
(fromBlocks Y₁ Y₂ Y₃ Y₄)` when `A₁ ^ 2 = 0` and `IsUnit A₂`. -/
theorem mem_commutatorSolSet_fromBlocks_iff {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] [CommRing R]
    {A₁ : Matrix n₁ n₁ R} {A₂ : Matrix n₂ n₂ R}
    (hA₁ : A₁ ^ 2 = 0) (hA₂ : IsUnit A₂)
    (X₁ Y₁ : Matrix n₁ n₁ R) (X₂ Y₂ : Matrix n₁ n₂ R)
    (X₃ Y₃ : Matrix n₂ n₁ R) (X₄ Y₄ : Matrix n₂ n₂ R) :
    fromBlocks X₁ X₂ X₃ X₄ ∈
        commutatorSolSet (fromBlocks A₁ 0 0 A₂) (fromBlocks Y₁ Y₂ Y₃ Y₄) ↔
      X₂ = hatY₂ A₁ A₂ Y₂ ∧
        X₃ = hatY₃ A₁ A₂ Y₃ ∧
        A₁ * X₁ - X₁ * A₁ = Y₁ ∧
        A₂ * X₄ - X₄ * A₂ = Y₄ ∧
        A₁ * X₁ * A₁ = X₁ * A₁ * X₁ + hatY₂ A₁ A₂ Y₂ * A₂ * hatY₃ A₁ A₂ Y₃ ∧
        X₁ * A₁ * hatY₂ A₁ A₂ Y₂ + hatY₂ A₁ A₂ Y₂ * A₂ * X₄ =
          A₁ * hatY₂ A₁ A₂ Y₂ * A₂ ∧
        hatY₃ A₁ A₂ Y₃ * A₁ * X₁ + X₄ * A₂ * hatY₃ A₁ A₂ Y₃ =
          A₂ * hatY₃ A₁ A₂ Y₃ * A₁ ∧
        A₂ * X₄ * A₂ = X₄ * A₂ * X₄ + hatY₃ A₁ A₂ Y₃ * A₁ * hatY₂ A₁ A₂ Y₂ := by
  rw [mem_commutatorSolSet_iff, ← mem_ybmeSolSet_iff, mem_ybmeSolSet_fromBlocks_iff,
    commutator_fromBlocks_eq_iff]
  constructor
  · rintro ⟨⟨e1, e2, e3, e4⟩, ⟨c1, c2, c3, c4⟩⟩
    have hX₂ := eq_hatY₂_of_sylvester hA₁ hA₂ c2
    have hX₃ := eq_hatY₃_of_sylvester hA₂ hA₁ c3
    subst hX₂ hX₃
    exact ⟨rfl, rfl, c1, c4, e1, e2.symm, e3.symm, by rw [add_comm]; exact e4⟩
  · rintro ⟨rfl, rfl, c1, c4, e1, e2, e3, e4⟩
    exact ⟨⟨e1, e2.symm, e3.symm, by rw [add_comm]; exact e4⟩,
      ⟨c1, (sylvester_eq_iff_eq_hatY₂ hA₁ hA₂ _ Y₂).mpr rfl,
        (sylvester_eq_iff_eq_hatY₃ hA₂ hA₁ _ Y₃).mpr rfl, c4⟩⟩

end NecessaryY1Y4AndReducedSystem

end Papers.arxiv_2607_09720
