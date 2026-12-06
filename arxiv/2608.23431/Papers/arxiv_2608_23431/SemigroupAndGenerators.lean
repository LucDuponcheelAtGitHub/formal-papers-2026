module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghislain Fourier, "Makhlin polytopes are
   Demazure string polytopes", arXiv:2608.23431, https://arxiv.org/abs/2608.23431. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23431.MainTheorem

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lattice Points, Multigraded Semigroups, and Generator Degrees

Formalizes Section 5 (`\label{sec:semigroup}`) of Ghislain Fourier,
*"Makhlin polytopes are Demazure string polytopes"* (`arXiv:2608.23431`):

1. **Integer lattice map and bijection (`phiStringZ`, `phiStringZ_intCast`, `phiStringZ_add_apply`,
   `phiStringZ_image_makhlinLatticePts`)**: explicit bijection on `ℤ^N` induced by `Φ_{n, λ}`,
   mapping `S_Mak(λ)` onto `S_Str(\widetilde{λ})` (`\label{eq:lattice}`).
2. **Semigroup properties and isomorphism (`makhlinLatticePts_add_subset`,
   `stringLatticePts_add_subset`, `makhlinSemigroupEquivStringSemigroup`)**: homogeneous addition
   inclusions for `S_Mak` and `S_Str`, and the explicit `AddEquiv` isomorphism
   `Σ_Mak ≃+ Σ_Str` (`\label{cor:semigroup}`).
3. **Generator degrees (`makhlinGeneratorWeights`, `makhlinGeneratorSet`, `stringGeneratorSet`,
   `closure_makhlinGeneratorSet_eq_top`, `closure_stringGeneratorSet_eq_top`,
   `bLiftWeight_single_one`, `bLiftWeight_single_two`, `makhlinPolytope_two_omega_n`)**:
   generation of `Σ_Mak` and `Σ_Str` (`\label{cor:generators}`) in degrees
   `ω_1, ..., ω_n, 2ω_n` (equivalently `\widetilde{ω}_1, \widetilde{ω}_3, ...,
   \widetilde{ω}_{2n-1}, 2\widetilde{ω}_{2n-1}`), together with `P_Mak^{B_n}(2ω_n) =
   2 P_Mak^{B_n}(ω_n)`.

All results in this file are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`); the polytope lattice bijection
`phiStringZ_image_makhlinLatticePts`, `Σ_Mak ≃+ Σ_Str` isomorphism
`makhlinSemigroupEquivStringSemigroup`, and string-semigroup generator theorem
`closure_stringGeneratorSet_eq_top` assume
`Papers.arxiv_2608_23431.FflvDemazureStringEquivHypothesis` (`arXiv:2402.01492`, Theorem 3.1) as an
explicit `Prop` hypothesis.
-/

public section

open scoped Matrix Pointwise
open TauCeti TauCeti.DynkinType TauCeti.LSPath LatticePolytope DemazureString
open PaperLib.DemazureString PaperLib.LSPath

namespace Papers.arxiv_2608_23431

section LatticeMap

/-- Integer-coordinate bijection `ℤ^{FFLVIdx n} ≃ ℤ^{len(w_n)}` induced by `Φ_{n, λ}`. -/
noncomputable def phiStringZ (n : ℕ) (lam : Fin n → ℤ) :
    (FFLVIdx n → ℤ) ≃ (Fin (typeBWord (2 * n - 1) (cflDemazureWord n)).length → ℤ) where
  toFun z k :=
    ((compositeIntMatrix n) *ᵥ z + compositeTranslation n lam)
      ((cflWordIdxEquiv n).symm (k.cast (length_typeBWord (2 * n - 1) (cflDemazureWord n))))
  invFun w :=
    ((((compositeLinearGL n)⁻¹ : Matrix.GeneralLinearGroup (FFLVIdx n) ℤ) :
        Matrix (FFLVIdx n) (FFLVIdx n) ℤ) *ᵥ
      ((fun c ↦ w ((cflWordIdxEquiv n c).cast
          (length_typeBWord (2 * n - 1) (cflDemazureWord n)).symm)) -
        compositeTranslation n lam))
  left_inv z := by
    apply intCast_injective
    have hinv :
        intCast ((((compositeLinearGL n)⁻¹ : Matrix.GeneralLinearGroup (FFLVIdx n) ℤ) :
            Matrix (FFLVIdx n) (FFLVIdx n) ℤ) *ᵥ
          ((fun c ↦ ((compositeIntMatrix n) *ᵥ z + compositeTranslation n lam)
              ((cflWordIdxEquiv n).symm
                (((cflWordIdxEquiv n c).cast
                  (length_typeBWord (2 * n - 1) (cflDemazureWord n)).symm).cast
                  (length_typeBWord (2 * n - 1) (cflDemazureWord n))))) -
            compositeTranslation n lam)) =
          (phiFFLVEquiv n lam).symm (phiFFLVEquiv n lam (intCast z)) := by
      rw [phiFFLVEquiv_intCast, phiFFLVEquiv_symm_apply, intCast_mulVec, intCast_sub]
      congr 2
      ext c
      simp only [intCast_apply]
      congr 2
      have hc :
          (((cflWordIdxEquiv n c).cast
            (length_typeBWord (2 * n - 1) (cflDemazureWord n)).symm).cast
            (length_typeBWord (2 * n - 1) (cflDemazureWord n))) =
            cflWordIdxEquiv n c := Fin.ext rfl
      rw [hc, Equiv.symm_apply_apply]
    simpa only [Equiv.symm_apply_apply, AffineEquiv.symm_apply_apply] using hinv
  right_inv w := by
    apply intCast_injective
    have hidx : ∀ k : Fin (typeBWord (2 * n - 1) (cflDemazureWord n)).length,
        (((cflWordIdxEquiv n
            ((cflWordIdxEquiv n).symm (k.cast (length_typeBWord (2 * n - 1)
              (cflDemazureWord n))))).cast
          (length_typeBWord (2 * n - 1) (cflDemazureWord n)).symm)) = k := by
      intro k
      rw [Equiv.apply_symm_apply]
      exact Fin.ext rfl
    have hmul : (compositeIntMatrix n) *
        (((compositeLinearGL n)⁻¹ : Matrix.GeneralLinearGroup (FFLVIdx n) ℤ) :
          Matrix (FFLVIdx n) (FFLVIdx n) ℤ) = 1 := by
      rw [← coe_compositeLinearGL n]
      exact Units.mul_inv (compositeLinearGL n)
    have hvec :
        (compositeIntMatrix n) *ᵥ
          ((((compositeLinearGL n)⁻¹ : Matrix.GeneralLinearGroup (FFLVIdx n) ℤ) :
              Matrix (FFLVIdx n) (FFLVIdx n) ℤ) *ᵥ
            ((fun c ↦ w ((cflWordIdxEquiv n c).cast
                (length_typeBWord (2 * n - 1) (cflDemazureWord n)).symm)) -
              compositeTranslation n lam)) +
          compositeTranslation n lam =
        fun c ↦ w ((cflWordIdxEquiv n c).cast
          (length_typeBWord (2 * n - 1) (cflDemazureWord n)).symm) := by
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, sub_add_cancel]
    ext k
    simp only [intCast_apply]
    rw [hvec]
    dsimp only
    rw [hidx k]

/-- Real embedding of `phiStringZ n lam z` equals `phiStringEquiv n lam (intCast z)` (standard
Lean axioms). -/
@[simp, grind =] theorem phiStringZ_intCast (n : ℕ) (lam : Fin n → ℤ) (z : FFLVIdx n → ℤ) :
    intCast (phiStringZ n lam z) = phiStringEquiv n lam (intCast z) := by
  rw [phiStringEquiv_intCast]
  rfl

/-- Additivity `phiStringZ n (lam₁ + lam₂) (z₁ + z₂) = phiStringZ n lam₁ z₁ + phiStringZ n lam₂
z₂` (standard Lean axioms). -/
theorem phiStringZ_add_apply (n : ℕ) (lam₁ lam₂ : Fin n → ℤ) (z₁ z₂ : FFLVIdx n → ℤ) :
    phiStringZ n (lam₁ + lam₂) (z₁ + z₂) =
      phiStringZ n lam₁ z₁ + phiStringZ n lam₂ z₂ := by
  apply intCast_injective
  rw [intCast_add, phiStringZ_intCast, phiStringZ_intCast, phiStringZ_intCast, intCast_add,
    phiStringEquiv_add_apply]

/-- Zero evaluation `phiStringZ n 0 0 = 0` (standard Lean axioms). -/
@[simp] theorem phiStringZ_zero (n : ℕ) : phiStringZ n 0 0 = 0 := by
  apply intCast_injective
  rw [phiStringZ_intCast, intCast_zero, intCast_zero, phiStringEquiv_apply, phiFFLVEquiv_apply,
    compositeTranslation_zero, intCast_zero, Matrix.mulVec_zero, add_zero, map_zero, map_zero]

/-- Lattice-point bijection (`\label{eq:lattice}`):
`Φ_{n, λ}(S_Mak(λ)) = S_Str(\widetilde{λ})` (assumes `FflvDemazureStringEquivHypothesis`;
standard Lean axioms). -/
theorem phiStringZ_image_makhlinLatticePts
    (hCFL : FflvDemazureStringEquivHypothesis)
    {n : ℕ} (hn : 2 ≤ n) (lam : Fin n → ℤ) (hlam : ∀ i, 0 ≤ lam i)
    (tail : List (Fin (2 * n - 1)))
    (hred : (weylCoxeterSystem (typeBSimplyConnectedRootDatum (2 * n - 1))
      (typeBSimplyConnectedBase (2 * n - 1))).IsReduced
        (typeBWord (2 * n - 1) (cflDemazureWord n ++ tail)))
    (hlong : (weylCoxeterSystem (typeBSimplyConnectedRootDatum (2 * n - 1))
      (typeBSimplyConnectedBase (2 * n - 1))).wordProd
        (typeBWord (2 * n - 1) (cflDemazureWord n ++ tail)) =
          longestWeyl (typeBSimplyConnectedRootDatum (2 * n - 1))
            (typeBSimplyConnectedBase (2 * n - 1))) :
    phiStringZ n lam '' makhlinLatticePts n lam =
      stringLatticePts n (typeBWord (2 * n - 1) tail) lam := by
  have himg := phiStringEquiv_image_makhlinPolytope hCFL hn lam hlam tail hred hlong
  ext w
  rw [Set.mem_image, mem_stringLatticePts_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_makhlinLatticePts_iff] at hz
    rw [phiStringZ_intCast, ← himg]
    exact ⟨intCast z, hz, rfl⟩
  · intro hw
    have hw' : intCast w ∈ phiStringEquiv n lam '' makhlinPolytope n (fun i ↦ (lam i : ℝ)) := by
      rwa [himg]
    rcases hw' with ⟨x, hx, hfx⟩
    refine ⟨(phiStringZ n lam).symm w, ?_, (phiStringZ n lam).apply_symm_apply w⟩
    rw [mem_makhlinLatticePts_iff]
    have hx_eq : intCast ((phiStringZ n lam).symm w) = x := by
      apply (phiStringEquiv n lam).injective
      rw [← phiStringZ_intCast, Equiv.apply_symm_apply, hfx]
    rwa [hx_eq]

end LatticeMap

section SemigroupIsomorphism

/-- Semigroup addition inclusion `S_Mak(λ) + S_Mak(ν) ⊆ S_Mak(λ + ν)` (standard Lean axioms). -/
theorem makhlinLatticePts_add_subset (n : ℕ) (lam₁ lam₂ : Fin n → ℤ) :
    {z | ∃ z₁ ∈ makhlinLatticePts n lam₁, ∃ z₂ ∈ makhlinLatticePts n lam₂, z = z₁ + z₂} ⊆
      makhlinLatticePts n (lam₁ + lam₂) := by
  rintro z ⟨z₁, hz₁, z₂, hz₂, rfl⟩
  rw [mem_makhlinLatticePts_iff] at hz₁ hz₂ ⊢
  rw [intCast_add, show (fun i : Fin n ↦ ((lam₁ + lam₂) i : ℝ)) =
      (fun i ↦ (lam₁ i : ℝ)) + (fun i ↦ (lam₂ i : ℝ)) from by ext i; simp]
  exact makhlinPolytope_add_mem hz₁ hz₂

/-- Semigroup addition inclusion `S_Str(\widetilde{λ}) + S_Str(\widetilde{ν}) ⊆
S_Str(\widetilde{λ + ν})` (standard Lean axioms). -/
theorem stringLatticePts_add_subset (n : ℕ)
    (tail : List (typeBSimplyConnectedBase (2 * n - 1)).support) (lam₁ lam₂ : Fin n → ℤ) :
    {w | ∃ w₁ ∈ stringLatticePts n tail lam₁, ∃ w₂ ∈ stringLatticePts n tail lam₂, w = w₁ + w₂} ⊆
      stringLatticePts n tail (lam₁ + lam₂) := by
  rintro w ⟨w₁, hw₁, w₂, hw₂, rfl⟩
  rw [mem_stringLatticePts_iff] at hw₁ hw₂ ⊢
  rw [intCast_add, map_add]
  exact add_mem_demazureStringPolytope _ _ hw₁ hw₂

/-- Multigraded semigroup isomorphism `Σ_Mak ≃+ Σ_Str` (`\label{cor:semigroup}`):
`(λ, x) ↦ (λ, Φ_{n, λ}(x))` (assumes `FflvDemazureStringEquivHypothesis`; standard Lean axioms). -/
noncomputable def makhlinSemigroupEquivStringSemigroup
    (hCFL : FflvDemazureStringEquivHypothesis)
    {n : ℕ} (hn : 2 ≤ n) (tail : List (Fin (2 * n - 1)))
    (hred : (weylCoxeterSystem (typeBSimplyConnectedRootDatum (2 * n - 1))
      (typeBSimplyConnectedBase (2 * n - 1))).IsReduced
        (typeBWord (2 * n - 1) (cflDemazureWord n ++ tail)))
    (hlong : (weylCoxeterSystem (typeBSimplyConnectedRootDatum (2 * n - 1))
      (typeBSimplyConnectedBase (2 * n - 1))).wordProd
        (typeBWord (2 * n - 1) (cflDemazureWord n ++ tail)) =
          longestWeyl (typeBSimplyConnectedRootDatum (2 * n - 1))
            (typeBSimplyConnectedBase (2 * n - 1))) :
    makhlinSemigroup n ≃+ stringSemigroup n (typeBWord (2 * n - 1) tail) where
  toFun p := ⟨(p.1.1, phiStringZ n p.1.1 p.1.2), by
    have hp := (mem_makhlinSemigroup_iff).mp p.2
    refine (mem_stringSemigroup_iff).mpr ⟨hp.1, ?_⟩
    rw [← phiStringZ_image_makhlinLatticePts hCFL hn p.1.1 hp.1 tail hred hlong]
    exact ⟨p.1.2, hp.2, rfl⟩⟩
  invFun q := ⟨(q.1.1, (phiStringZ n q.1.1).symm q.1.2), by
    have hq := (mem_stringSemigroup_iff).mp q.2
    refine (mem_makhlinSemigroup_iff).mpr ⟨hq.1, ?_⟩
    have hmem := hq.2
    rw [← phiStringZ_image_makhlinLatticePts hCFL hn q.1.1 hq.1 tail hred hlong] at hmem
    rcases hmem with ⟨z, hz, hfz⟩
    rwa [← hfz, Equiv.symm_apply_apply]⟩
  left_inv p := by
    ext <;> simp
  right_inv q := by
    ext <;> simp
  map_add' p₁ p₂ :=
    Subtype.ext (Prod.ext rfl (phiStringZ_add_apply n p₁.1.1 p₂.1.1 p₁.1.2 p₂.1.2))

/-- Coordinate evaluation of `makhlinSemigroupEquivStringSemigroup`. -/
@[simp, grind =] theorem makhlinSemigroupEquivStringSemigroup_apply
    (hCFL : FflvDemazureStringEquivHypothesis)
    {n : ℕ} (hn : 2 ≤ n) (tail : List (Fin (2 * n - 1)))
    (hred : (weylCoxeterSystem (typeBSimplyConnectedRootDatum (2 * n - 1))
      (typeBSimplyConnectedBase (2 * n - 1))).IsReduced
        (typeBWord (2 * n - 1) (cflDemazureWord n ++ tail)))
    (hlong : (weylCoxeterSystem (typeBSimplyConnectedRootDatum (2 * n - 1))
      (typeBSimplyConnectedBase (2 * n - 1))).wordProd
        (typeBWord (2 * n - 1) (cflDemazureWord n ++ tail)) =
          longestWeyl (typeBSimplyConnectedRootDatum (2 * n - 1))
            (typeBSimplyConnectedBase (2 * n - 1)))
    (p : makhlinSemigroup n) :
    ((makhlinSemigroupEquivStringSemigroup hCFL hn tail hred hlong p :
        stringSemigroup n (typeBWord (2 * n - 1) tail)) :
        (Fin n → ℤ) × (Fin (typeBWord (2 * n - 1) (cflDemazureWord n)).length → ℤ)) =
      (p.1.1, phiStringZ n p.1.1 p.1.2) := by
  rfl

end SemigroupIsomorphism

section Generators

/-- Generator degree set `{ω_1, ..., ω_n, 2ω_n}` for type `B_n` dominant integral weights. -/
def makhlinGeneratorWeights (n : ℕ) : Set (Fin n → ℤ) :=
  (Set.range fun i : Fin n ↦ Pi.single i (1 : ℤ)) ∪
    if hn : 0 < n then {Pi.single ⟨n - 1, Nat.sub_lt hn one_pos⟩ (2 : ℤ)} else ∅

/-- Membership characterization for `makhlinGeneratorWeights`. -/
@[simp, grind =] theorem mem_makhlinGeneratorWeights_iff {n : ℕ} {lam : Fin n → ℤ} :
    lam ∈ makhlinGeneratorWeights n ↔
      (∃ i : Fin n, lam = Pi.single i (1 : ℤ)) ∨
        ∃ hn : 0 < n, lam = Pi.single ⟨n - 1, Nat.sub_lt hn one_pos⟩ (2 : ℤ) := by
  simp only [makhlinGeneratorWeights, Set.mem_union, Set.mem_range, eq_comm (b := lam)]
  split_ifs with hn
  · simp [hn]
  · simp [hn]

/-- Homogeneous generating components of `Σ_Mak` in degrees `{ω_1, ..., ω_n, 2ω_n}`. -/
def makhlinGeneratorSet (n : ℕ) : Set (makhlinSemigroup n) :=
  {p | p.1.1 ∈ makhlinGeneratorWeights n}

/-- Membership characterization for `makhlinGeneratorSet`. -/
@[simp, grind =] theorem mem_makhlinGeneratorSet_iff {n : ℕ} {p : makhlinSemigroup n} :
    p ∈ makhlinGeneratorSet n ↔ p.1.1 ∈ makhlinGeneratorWeights n := Iff.rfl

/-- Homogeneous generating components of `Σ_Str` in degrees `{ω_1, ..., ω_n, 2ω_n}`. -/
def stringGeneratorSet (n : ℕ)
    (tail : List (typeBSimplyConnectedBase (2 * n - 1)).support) :
    Set (stringSemigroup n tail) :=
  {q | q.1.1 ∈ makhlinGeneratorWeights n}

/-- Membership characterization for `stringGeneratorSet`. -/
@[simp, grind =] theorem mem_stringGeneratorSet_iff {n : ℕ}
    {tail : List (typeBSimplyConnectedBase (2 * n - 1)).support}
    {q : stringSemigroup n tail} :
    q ∈ stringGeneratorSet n tail ↔ q.1.1 ∈ makhlinGeneratorWeights n := Iff.rfl

private lemma makhlinLatticePts_zero_eq_singleton (n : ℕ) :
    makhlinLatticePts n 0 = {0} := by
  ext z
  rw [Set.mem_singleton_iff, mem_makhlinLatticePts_iff]
  constructor
  · intro hz
    rw [mem_makhlinPolytope_iff] at hz
    rcases hz with ⟨hnonneg, hdyck⟩
    ext c
    have hzc_nonneg : 0 ≤ z c := by
      have h := hnonneg c
      rw [intCast_apply] at h
      exact_mod_cast h
    obtain ⟨p, hc_mem⟩ := exists_dyckPath_mem c
    have hsum_le : dyckSumB p (intCast z) ≤ 0 := by
      have hp := hdyck p
      have hbd0 : dyckBoundB (fun i : Fin n ↦ ((0 : Fin n → ℤ) i : ℝ)) p = 0 := by
        rw [show (fun i : Fin n ↦ ((0 : Fin n → ℤ) i : ℝ)) = 0 from by ext; simp]
        exact dyckBoundB_zero p
      linarith
    have hterm_le : dyckWeightB c * intCast z c ≤ dyckSumB p (intCast z) := by
      rw [dyckSumB_def]
      refine mem_le_list_sum_map (fun d ↦ mul_nonneg (dyckWeightB_nonneg d) ?_) hc_mem
      simpa [intCast_apply] using hnonneg d
    have hhalf : (1 / 2 : ℝ) * (z c : ℝ) ≤ dyckWeightB c * intCast z c := by
      rw [intCast_apply]
      exact mul_le_mul_of_nonneg_right (half_le_dyckWeightB c) (Int.cast_nonneg hzc_nonneg)
    have hzc_le : z c ≤ 0 := by exact_mod_cast (by linarith : (z c : ℝ) ≤ 0)
    exact le_antisymm hzc_le hzc_nonneg
  · rintro rfl
    rw [intCast_zero]
    exact zero_mem_makhlinPolytope (fun _ ↦ by simp)

private lemma makhlinAtomWeight_intCast_mem {n : ℕ} (hn : 0 < n) (lamN : Fin n → ℕ)
    (hlam : ∃ i, 0 < lamN i) :
    (fun i : Fin n ↦ (makhlinAtomWeight hn lamN hlam i : ℤ)) ∈ makhlinGeneratorWeights n := by
  rw [mem_makhlinGeneratorWeights_iff, makhlinAtomWeight_def]
  dsimp only
  split_ifs with hl
  · left
    refine ⟨makhlinFirstPos lamN hlam, ?_⟩
    ext i
    rw [Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp
  · right
    refine ⟨hn, ?_⟩
    ext i
    rw [Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp

private lemma makhlinAtomWeight_pos_at_firstPos {n : ℕ} (hn : 0 < n) (lamN : Fin n → ℕ)
    (hlam : ∃ i, 0 < lamN i) :
    0 < makhlinAtomWeight hn lamN hlam (makhlinFirstPos lamN hlam) := by
  rw [makhlinAtomWeight_def]
  dsimp only
  split_ifs with hl
  · simp
  · have hlt : (makhlinFirstPos lamN hlam : ℕ) < n := (makhlinFirstPos lamN hlam).isLt
    have heq : makhlinFirstPos lamN hlam = ⟨n - 1, Nat.sub_lt hn one_pos⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [heq, Pi.single_eq_same]
    decide

/-- Generation of `Σ_Mak` by its homogeneous components of degrees `ω_1, ..., ω_n, 2ω_n`
(standard Lean axioms). -/
theorem closure_makhlinGeneratorSet_eq_top (n : ℕ) :
    AddSubmonoid.closure (makhlinGeneratorSet n) = ⊤ := by
  rw [eq_top_iff]
  intro p _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hz : p = 0 := by
      ext i
      · exact Fin.elim0 i
      · exact Fin.elim0 i.row
    rw [hz]
    exact AddSubmonoid.zero_mem _
  · suffices hmain : ∀ M : ℕ, ∀ p : makhlinSemigroup n,
        (∑ i : Fin n, (p.1.1 i).toNat) ≤ M → p ∈ AddSubmonoid.closure (makhlinGeneratorSet n) by
      exact hmain (∑ i : Fin n, (p.1.1 i).toNat) p le_rfl
    intro M
    induction M using Nat.strong_induction_on with
    | ind M ih =>
      rintro ⟨⟨lam, z⟩, hmem⟩ hsum
      have hp_mem := (mem_makhlinSemigroup_iff).mp hmem
      have hlam_nonneg : ∀ i, 0 ≤ lam i := hp_mem.1
      have hz_nonneg : ∀ c, 0 ≤ z c := fun c ↦ by
        have h := (mem_makhlinPolytope_iff.mp (mem_makhlinLatticePts_iff.mp hp_mem.2)).1 c
        rw [intCast_apply] at h
        exact_mod_cast h
      let lamN : Fin n → ℕ := fun i ↦ (lam i).toNat
      let qN : FFLVIdx n → ℕ := fun c ↦ (z c).toNat
      have hlam_cast : ∀ i, (lamN i : ℤ) = lam i := fun i ↦ Int.toNat_of_nonneg (hlam_nonneg i)
      have hz_cast : ∀ c, (qN c : ℤ) = z c := fun c ↦ Int.toNat_of_nonneg (hz_nonneg c)
      by_cases hpos : ∃ i : Fin n, 0 < lamN i
      · by_cases hspin : lamN = Pi.single ⟨n - 1, Nat.sub_lt hn one_pos⟩ 1
        · refine AddSubmonoid.subset_closure ?_
          rw [mem_makhlinGeneratorSet_iff, mem_makhlinGeneratorWeights_iff]
          left
          refine ⟨⟨n - 1, Nat.sub_lt hn one_pos⟩, ?_⟩
          ext i
          dsimp only
          rw [← hlam_cast i, hspin, Pi.single_apply, Pi.single_apply]
          split_ifs <;> simp
        · have hqN_mem :
              intCast (fun c ↦ (qN c : ℤ)) ∈ makhlinPolytope n (fun i ↦ (lamN i : ℝ)) := by
            have h1 : (fun c : FFLVIdx n ↦ (qN c : ℤ)) = z := funext hz_cast
            have h2 : (fun i : Fin n ↦ (lamN i : ℝ)) = fun i ↦ (lam i : ℝ) := by
              ext i; rw [← hlam_cast i]; rfl
            rw [h1, h2]
            exact mem_makhlinLatticePts_iff.mp hp_mem.2
          obtain ⟨r, q', hsplit, hr_mem, hq'_mem⟩ :=
            makhlin_lattice_splitting_of_ne_single hn lamN hpos hspin qN hqN_mem
          let ν : Fin n → ℕ := makhlinAtomWeight hn lamN hpos
          have hν_le : ∀ k, ν k ≤ lamN k := (makhlinAtomWeight_le_iff hn lamN hpos).mpr hspin
          let νZ : Fin n → ℤ := fun i ↦ (ν i : ℤ)
          let rZ : FFLVIdx n → ℤ := fun c ↦ (r c : ℤ)
          let lam'Z : Fin n → ℤ := fun i ↦ ((lamN i - ν i : ℕ) : ℤ)
          let q'Z : FFLVIdx n → ℤ := fun c ↦ (q' c : ℤ)
          have hν_mem : (⟨(νZ, rZ), (mem_makhlinSemigroup_iff).mpr
              ⟨fun _ ↦ Int.natCast_nonneg _, mem_makhlinLatticePts_iff.mpr hr_mem⟩⟩ :
                makhlinSemigroup n) ∈ makhlinGeneratorSet n :=
            makhlinAtomWeight_intCast_mem hn lamN hpos
          have hlam'_mem : (⟨(lam'Z, q'Z), (mem_makhlinSemigroup_iff).mpr
              ⟨fun _ ↦ Int.natCast_nonneg _, mem_makhlinLatticePts_iff.mpr hq'_mem⟩⟩ :
                makhlinSemigroup n) ∈ AddSubmonoid.closure (makhlinGeneratorSet n) := by
            have hsum_lt : ∑ i : Fin n, (lam'Z i).toNat < ∑ i : Fin n, lamN i := by
              have hl_pos := makhlinAtomWeight_pos_at_firstPos hn lamN hpos
              have hfl_pos := makhlinFirstPos_pos lamN hpos
              have htoNat : ∀ i : Fin n, (lam'Z i).toNat = lamN i - ν i := fun i ↦ by
                dsimp only [lam'Z]; exact Int.toNat_natCast _
              simp_rw [htoNat]
              exact Finset.sum_lt_sum (fun i _ ↦ Nat.sub_le (lamN i) (ν i))
                ⟨makhlinFirstPos lamN hpos, Finset.mem_univ _, Nat.sub_lt hfl_pos hl_pos⟩
            have hsum_le : ∑ i : Fin n, lamN i ≤ M := hsum
            exact ih (∑ i : Fin n, (lam'Z i).toNat) (lt_of_lt_of_le hsum_lt hsum_le) _ le_rfl
          have hdecomp : (⟨(lam, z), hmem⟩ : makhlinSemigroup n) =
              ⟨(νZ, rZ), (mem_makhlinSemigroup_iff).mpr
                ⟨fun _ ↦ Int.natCast_nonneg _, mem_makhlinLatticePts_iff.mpr hr_mem⟩⟩ +
              ⟨(lam'Z, q'Z), (mem_makhlinSemigroup_iff).mpr
                ⟨fun _ ↦ Int.natCast_nonneg _, mem_makhlinLatticePts_iff.mpr hq'_mem⟩⟩ := by
            ext i
            · simp only [AddSubmonoid.coe_add, Prod.fst_add, Pi.add_apply, νZ, lam'Z, ← hlam_cast i]
              have hle := hν_le i
              omega
            · simp only [AddSubmonoid.coe_add, Prod.snd_add, Pi.add_apply, rZ, q'Z, ← hz_cast i]
              have hadd := congrFun hsplit i
              simp only [Pi.add_apply] at hadd
              omega
          rw [hdecomp]
          exact AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure hν_mem) hlam'_mem
      · push Not at hpos
        have hlam0 : lam = 0 := by
          ext i
          have h0 : lamN i = 0 := Nat.eq_zero_of_le_zero (hpos i)
          rw [← hlam_cast i, h0]; rfl
        have hz_zero : z = 0 := by
          have hz_mem := hp_mem.2
          rw [hlam0, makhlinLatticePts_zero_eq_singleton] at hz_mem
          exact hz_mem
        have hzero : (⟨(lam, z), hmem⟩ : makhlinSemigroup n) = 0 := by
          ext i <;> simp [hlam0, hz_zero]
        rw [hzero]
        exact AddSubmonoid.zero_mem _

/-- Generation of `Σ_Str` (`\label{cor:generators}`) by its homogeneous components in degrees
`ω_1, ..., ω_n, 2ω_n` (assumes `FflvDemazureStringEquivHypothesis`; standard Lean axioms). -/
theorem closure_stringGeneratorSet_eq_top
    (hCFL : FflvDemazureStringEquivHypothesis)
    {n : ℕ} (hn : 2 ≤ n) (tail : List (Fin (2 * n - 1)))
    (hred : (weylCoxeterSystem (typeBSimplyConnectedRootDatum (2 * n - 1))
      (typeBSimplyConnectedBase (2 * n - 1))).IsReduced
        (typeBWord (2 * n - 1) (cflDemazureWord n ++ tail)))
    (hlong : (weylCoxeterSystem (typeBSimplyConnectedRootDatum (2 * n - 1))
      (typeBSimplyConnectedBase (2 * n - 1))).wordProd
        (typeBWord (2 * n - 1) (cflDemazureWord n ++ tail)) =
          longestWeyl (typeBSimplyConnectedRootDatum (2 * n - 1))
            (typeBSimplyConnectedBase (2 * n - 1))) :
    AddSubmonoid.closure (stringGeneratorSet n (typeBWord (2 * n - 1) tail)) = ⊤ := by
  let e := makhlinSemigroupEquivStringSemigroup hCFL hn tail hred hlong
  rw [eq_top_iff]
  intro q _
  let p : makhlinSemigroup n := e.symm q
  have hp : p ∈ AddSubmonoid.closure (makhlinGeneratorSet n) := by
    rw [closure_makhlinGeneratorSet_eq_top]
    trivial
  have himage : ∀ x : makhlinSemigroup n,
      x ∈ AddSubmonoid.closure (makhlinGeneratorSet n) →
        e x ∈ AddSubmonoid.closure (stringGeneratorSet n (typeBWord (2 * n - 1) tail)) := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem y hy =>
      refine AddSubmonoid.subset_closure ?_
      simpa [mem_stringGeneratorSet_iff, e] using hy
    | zero =>
      rw [map_zero]
      exact AddSubmonoid.zero_mem _
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      rw [map_add]
      exact AddSubmonoid.add_mem _ ih₁ ih₂
  simpa only [p, AddEquiv.apply_symm_apply] using himage p hp

/-- Explicit lifted degree formula `\widetilde{ω}_{2i - 1}` (in 0-based indexing: `i ↦ 2 * i`)
for `i < n` (standard Lean axioms). -/
theorem bLiftWeight_single_one (n : ℕ) (i : Fin n) :
    bLiftWeight n (Pi.single i (1 : ℤ)) =
      Pi.single ⟨2 * i.1, by have := i.isLt; omega⟩ (1 : ℤ) := by
  ext k
  rw [bLiftWeight_apply]
  by_cases he : Even k.1
  · obtain ⟨j, hj⟩ := he
    have hj_lt : j < n := by have := k.isLt; omega
    let jF : Fin n := ⟨j, hj_lt⟩
    have hk_eq : k = ⟨2 * jF.1, by have := jF.isLt; omega⟩ := Fin.ext (by dsimp [jF]; omega)
    by_cases h1 : jF = i
    · subst h1
      rw [hk_eq, cflLiftWeight_even, Pi.single_eq_same, Pi.single_eq_same]
    · have h2 : (⟨2 * jF.1, by have := jF.isLt; omega⟩ : Fin (2 * n - 1)) ≠
          ⟨2 * i.1, by have := i.isLt; omega⟩ := by
        intro heq
        apply h1
        exact Fin.ext (by
          have hval : 2 * jF.1 = 2 * i.1 := congrArg Fin.val heq
          omega)
      rw [hk_eq, cflLiftWeight_even, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
  · have hne : k ≠ ⟨2 * i.1, by have := i.isLt; omega⟩ := by
      intro h
      apply he
      rw [h]
      exact even_two_mul i.1
    rw [Pi.single_eq_of_ne hne]
    obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp he
    have hi_lt : 2 * j + 1 < 2 * n - 1 := by have := k.isLt; omega
    have hj_lt : j < n := by omega
    let jF : Fin n := ⟨j, hj_lt⟩
    have hk_eq : k = ⟨2 * jF.1 + 1, by dsimp [jF]; exact hi_lt⟩ :=
      Fin.ext (by dsimp [jF]; omega)
    rw [hk_eq, cflLiftWeight_odd]

/-- Explicit lifted degree formula `2 \widetilde{ω}_{2n - 1}` (in 0-based indexing: `2 * n - 2`)
for `0 < n` (standard Lean axioms). -/
theorem bLiftWeight_single_two {n : ℕ} (hn : 0 < n) :
    bLiftWeight n (Pi.single ⟨n - 1, Nat.sub_lt hn one_pos⟩ (2 : ℤ)) =
      Pi.single ⟨2 * n - 2, by omega⟩ (2 : ℤ) := by
  have hsingle :
      (Pi.single ⟨n - 1, Nat.sub_lt hn one_pos⟩ (2 : ℤ) : Fin n → ℤ) =
        (2 : ℤ) • Pi.single ⟨n - 1, Nat.sub_lt hn one_pos⟩ (1 : ℤ) := by
    ext j
    simp [Pi.single_apply]
  rw [hsingle, map_zsmul, bLiftWeight_single_one]
  ext k
  simp [Pi.single_apply, show 2 * (n - 1) = 2 * n - 2 by omega]

/-- Dilation identity `P_Mak^{B_n}(2ω_n) = 2 P_Mak^{B_n}(ω_n)` (`main.tex:616`, standard Lean
axioms). -/
theorem makhlinPolytope_two_omega_n {n : ℕ} (hn : 0 < n) :
    makhlinPolytope n
        (fun i ↦ ((Pi.single ⟨n - 1, Nat.sub_lt hn one_pos⟩ (2 : ℤ) : Fin n → ℤ) i : ℝ)) =
      (2 : ℝ) • makhlinPolytope n
        (fun i ↦ ((Pi.single ⟨n - 1, Nat.sub_lt hn one_pos⟩ (1 : ℤ) : Fin n → ℤ) i : ℝ)) := by
  have hfun :
      (fun i : Fin n ↦
          ((Pi.single ⟨n - 1, Nat.sub_lt hn one_pos⟩ (2 : ℤ) : Fin n → ℤ) i : ℝ)) =
        fun i ↦ 2 * ((Pi.single ⟨n - 1, Nat.sub_lt hn one_pos⟩ (1 : ℤ) : Fin n → ℤ) i : ℝ) := by
    ext i
    simp [Pi.single_apply]
  rw [hfun]
  exact makhlinPolytope_two_mul n _

end Generators

end Papers.arxiv_2608_23431
