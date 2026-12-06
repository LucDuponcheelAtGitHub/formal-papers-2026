/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feida Jiang, Neil S. Trudinger, Qiao-Qiao
   Xu, "On a class of Cauchy problems with applications in nonlinear partial differential
   equations", arXiv:2601.05550, https://arxiv.org/abs/2601.05550, DOI:
   https://doi.org/10.1016/j.jde.2026.114525. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2601_05550.Defs

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Spectral Monotonicity and $p$-Hessian Matrix Factorization (`arXiv:2601.05550`)

Establishes eigenvalue invariants for `HasRealEigenvalues`, Weyl monotonicity and cone monotonicity
for both the $k$-Hessian operator $S_k^{1/k}$ on $\Gamma_k$ and the $\Pi_k$-Hessian operator
$\Pi_k^{1/C_n^k}$ on $\mathcal{P}_k$, the symmetric square-root factorization of the $p$-Laplacian
coefficient matrix $A_p(\xi)$, and the comparison principle at a local maximum of $u - w$.
-/

public section

noncomputable section

open Filter Finset Matrix Polynomial Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2601_05550

/-! ### 1. Eigenvalue & Polynomial Invariants -/

/-- If `M` has real eigenvalues `lam`, then `TauCeti.PDE.elemSymmMatrix j M = elemSymmVec j lam`
for all `j ≤ n`. -/
theorem elemSymmMatrix_eq_elemSymmVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (h : HasRealEigenvalues M lam) {j : ℕ} (hj : j ≤ n) :
    TauCeti.PDE.elemSymmMatrix j M = elemSymmVec j lam := by
  set s : Multiset ℝ := Finset.univ.val.map lam
  have hcard : Multiset.card s = n := by simp [s]
  rw [elemSymmVec_def, ← Finset.esymm_map_val, TauCeti.PDE.elemSymmMatrix_of_le hj]
  have hpoly : M.charpoly = (s.map fun t : ℝ ↦ Polynomial.X - Polynomial.C t).prod := by
    rw [hasRealEigenvalues_def] at h
    rw [h]
    simp [s, Finset.prod_eq_multiset_prod, Function.comp_def]
  rw [hpoly, Multiset.prod_X_sub_C_coeff s (by omega), hcard, Nat.sub_sub_self hj, ← mul_assoc,
    ← mul_pow]
  simp [s]

/-- For `n ≥ 0`, `elemSymmVec 1 lam = ∑ i, lam i`. -/
theorem elemSymmVec_one {n : ℕ} (lam : Fin n → ℝ) :
    elemSymmVec 1 lam = ∑ i : Fin n, lam i := by
  rw [elemSymmVec_def, Finset.powersetCard_one]
  simp

/-- If `M` has real eigenvalues `lam`, then `M.trace = ∑ i, lam i`. -/
theorem trace_eq_sum_of_hasRealEigenvalues {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (h : HasRealEigenvalues M lam) :
    M.trace = ∑ i : Fin n, lam i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Matrix.trace]
  · rw [← TauCeti.PDE.elemSymmMatrix_one hn M, elemSymmMatrix_eq_elemSymmVec h hn, elemSymmVec_one]

private lemma exists_perm_of_map_val_eq {n : ℕ} {f g : Fin n → ℝ}
    (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ σ : Equiv.Perm (Fin n), g = f ∘ σ := by
  have hcard : ∀ y : ℝ, Fintype.card {i : Fin n // g i = y} =
      Fintype.card {i : Fin n // f i = y} := fun y ↦ by
    have hc := congrArg (Multiset.count y) h
    have hcnt : ∀ (k : Fin n → ℝ),
        Multiset.count y (Finset.univ.val.map k) = Fintype.card {i : Fin n // k i = y} :=
      fun k ↦ by
        rw [Multiset.count_map, Fintype.card_subtype]
        change (Finset.univ.filter (fun a ↦ y = k a)).card =
          (Finset.univ.filter (fun a ↦ k a = y)).card
        congr 1
        ext a
        simp [eq_comm]
    rw [hcnt f, hcnt g] at hc
    exact hc.symm
  let e : ∀ y : ℝ, {i : Fin n // g i = y} ≃ {i : Fin n // f i = y} :=
    fun y ↦ Fintype.equivOfCardEq (hcard y)
  let σfun : Fin n → Fin n := fun i ↦ (e (g i) ⟨i, rfl⟩).1
  have hcomp : ∀ i, f (σfun i) = g i := fun i ↦ (e (g i) ⟨i, rfl⟩).2
  have htr : ∀ (y₁ y₂ : ℝ) (hy : y₁ = y₂) (a : {k : Fin n // g k = y₂}),
      (e y₁ ⟨a.1, a.2.trans hy.symm⟩).1 = (e y₂ a).1 := by
    rintro y _ rfl a; rfl
  have hinj : Function.Injective σfun := fun i j hij ↦ by
    have hgy : g i = g j := by rw [← hcomp i, ← hcomp j, hij]
    have hsub : e (g i) ⟨i, rfl⟩ = e (g i) ⟨j, hgy.symm⟩ := by
      apply Subtype.ext
      exact hij.trans (htr (g i) (g j) hgy ⟨j, rfl⟩).symm
    have harg := (e (g i)).injective hsub
    simpa using congrArg Subtype.val harg
  exact ⟨Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hinj),
    funext fun i ↦ (hcomp i).symm⟩

/-- Eigenvalue tuples of the same matrix differ by a permutation of `Fin n`. -/
theorem hasRealEigenvalues_perm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {lam₁ lam₂ : Fin n → ℝ}
    (h₁ : HasRealEigenvalues M lam₁) (h₂ : HasRealEigenvalues M lam₂) :
    ∃ σ : Equiv.Perm (Fin n), lam₂ = lam₁ ∘ σ := by
  rw [hasRealEigenvalues_def] at h₁ h₂
  have hprod : ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam₁ i)) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam₂ i)) := h₁.symm.trans h₂
  have hroots := congrArg Polynomial.roots hprod
  have hne : ∀ (lam : Fin n → ℝ), (∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i))) ≠ 0 :=
    fun lam ↦ Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (lam i)
  rw [Polynomial.roots_prod _ _ (hne lam₁), Polynomial.roots_prod _ _ (hne lam₂)] at hroots
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hroots
  have hmap : Finset.univ.val.map lam₁ = Finset.univ.val.map lam₂ := by
    simpa [Multiset.map_id', Multiset.sum_map_singleton] using hroots
  exact exists_perm_of_map_val_eq hmap

/-- `piKVec` is invariant under permutations of the eigenvalue tuple. -/
theorem piKVec_comp_perm {n : ℕ} (k : ℕ) (lam : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    piKVec k (lam ∘ σ) = piKVec k lam := by
  rw [piKVec_def, piKVec_def]
  refine Finset.prod_equiv (Equiv.finsetCongr σ) ?_ ?_
  · intro s
    simp [Finset.mem_powersetCard, Equiv.finsetCongr_apply]
  · intro s _
    simp only [Equiv.finsetCongr_apply, Finset.sum_map, Function.comp_apply,
      Equiv.coe_toEmbedding]

/-- `PiKVecCone` is invariant under permutations of the eigenvalue tuple. -/
theorem mem_piKVecCone_comp_perm_iff {n k : ℕ} {lam : Fin n → ℝ} (σ : Equiv.Perm (Fin n)) :
    lam ∘ σ ∈ PiKVecCone n k ↔ lam ∈ PiKVecCone n k := by
  simp only [mem_piKVecCone_iff, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · intro h s hs
    have hpre := h (s.map σ.symm.toEmbedding) (by simp [hs])
    simpa [Finset.sum_map, Function.comp_apply] using hpre
  · intro h s hs
    have hmap := h (s.map σ.toEmbedding) (by simp [hs])
    simpa [Finset.sum_map, Function.comp_apply] using hmap

/-- `piKVec` is independent of the choice of eigenvalue ordering for `M`. -/
theorem piKVec_eq_of_hasRealEigenvalues {n : ℕ} (k : ℕ) {M : Matrix (Fin n) (Fin n) ℝ}
    {lam₁ lam₂ : Fin n → ℝ} (h₁ : HasRealEigenvalues M lam₁) (h₂ : HasRealEigenvalues M lam₂) :
    piKVec k lam₁ = piKVec k lam₂ := by
  obtain ⟨σ, rfl⟩ := hasRealEigenvalues_perm h₁ h₂
  exact (piKVec_comp_perm k lam₁ σ).symm

/-- `normalizedPiKVec` is independent of the choice of eigenvalue ordering for `M`. -/
theorem normalizedPiKVec_eq_of_hasRealEigenvalues {n : ℕ} (k : ℕ) {M : Matrix (Fin n) (Fin n) ℝ}
    {lam₁ lam₂ : Fin n → ℝ} (h₁ : HasRealEigenvalues M lam₁) (h₂ : HasRealEigenvalues M lam₂) :
    normalizedPiKVec k lam₁ = normalizedPiKVec k lam₂ := by
  rw [normalizedPiKVec_def, normalizedPiKVec_def, piKVec_eq_of_hasRealEigenvalues k h₁ h₂]

/-- Membership in `PiKVecCone` is independent of the choice of eigenvalue ordering for `M`. -/
theorem mem_piKVecCone_iff_of_hasRealEigenvalues {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {lam₁ lam₂ : Fin n → ℝ} (h₁ : HasRealEigenvalues M lam₁) (h₂ : HasRealEigenvalues M lam₂) :
    lam₁ ∈ PiKVecCone n k ↔ lam₂ ∈ PiKVecCone n k := by
  obtain ⟨σ, rfl⟩ := hasRealEigenvalues_perm h₁ h₂
  exact (mem_piKVecCone_comp_perm_iff σ).symm

/-- Every real symmetric matrix has real eigenvalues `hM.eigenvalues`. -/
theorem hasRealEigenvalues_isHermitian {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    HasRealEigenvalues M hM.eigenvalues := by
  rw [hasRealEigenvalues_def]
  simpa using hM.charpoly_eq

/-- Every real symmetric matrix has real eigenvalues given by its sorted tuple `hM.eigenvalues₀`. -/
theorem hasRealEigenvalues_isHermitian_eigenvalues₀ {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    HasRealEigenvalues M
      (hM.eigenvalues₀ ∘ (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm) :=
  by
  rw [hasRealEigenvalues_def]
  have hchar : M.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (hM.eigenvalues i)) := by
    simpa using hM.charpoly_eq
  rw [hchar]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have heq : ∀ i : Fin n, hM.eigenvalues i = hM.eigenvalues₀ (e.symm i) := fun i ↦ by
    have h0 := hM.eigenvalues_apply_equivOfCardEq (e.symm i)
    simpa [e] using h0
  simp only [Function.comp_apply, heq, e]

/-- Similarity preserves `HasRealEigenvalues`. -/
theorem hasRealEigenvalues_similar {n : ℕ} {M S P : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hS : HasRealEigenvalues S lam) (hM : M = P * S * P⁻¹) (hP : IsUnit P.det) :
    HasRealEigenvalues M lam := by
  rw [hasRealEigenvalues_def] at hS ⊢
  rw [hM, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP,
    Matrix.one_mul, hS]

/-- Every tuple in `GardingVecCone n k` (`1 ≤ k`) has positive trace sum. -/
theorem trace_pos_of_mem_gardingVecCone {n k : ℕ} (hk1 : 1 ≤ k) {lam : Fin n → ℝ}
    (h : lam ∈ GardingVecCone n k) :
    0 < ∑ i : Fin n, lam i := by
  rw [← elemSymmVec_one]
  exact (mem_gardingVecCone_iff.mp h) 1 (Finset.mem_Icc.mpr ⟨le_rfl, hk1⟩)

/-- Every tuple in `PiKVecCone n k` (`1 ≤ k ≤ n`) has positive trace sum. -/
theorem trace_pos_of_mem_piKVecCone {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {lam : Fin n → ℝ}
    (h : lam ∈ PiKVecCone n k) :
    0 < ∑ i : Fin n, lam i := by
  have hsum_pos : 0 < ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∑ i ∈ s, lam i := by
    refine Finset.sum_pos (fun s hs ↦ (mem_piKVecCone_iff.mp h) s hs) ?_
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard := congrArg Finset.card hemp
    simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      Finset.card_empty] at hcard
    exact (Nat.choose_pos hkn).ne' hcard
  have hdouble :
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∑ i ∈ s, lam i =
        ((Nat.choose (n - 1) (k - 1) : ℕ) : ℝ) * ∑ i : Fin n, lam i := by
    rw [Finset.sum_comm' (t' := Finset.univ)
      (s' := fun i ↦ ((Finset.univ : Finset (Fin n)).powersetCard k).filter (i ∈ ·))]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard_i : (((Finset.univ : Finset (Fin n)).powersetCard k).filter (i ∈ ·)).card =
          Nat.choose (n - 1) (k - 1) := by
        have hbij :
            (((Finset.univ : Finset (Fin n)).powersetCard k).filter (i ∈ ·)).card =
              ((Finset.univ.erase i).powersetCard (k - 1)).card := by
          refine Finset.card_bij (fun s _ ↦ s.erase i) ?_ ?_ ?_
          · intro s hs
            simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
              true_and] at hs
            simp only [Finset.mem_powersetCard, Finset.card_erase_of_mem hs.2, hs.1, and_true]
            intro x hx
            exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
          · intro s₁ hs₁ s₂ hs₂ heq
            have h1 : i ∈ s₁ := (Finset.mem_filter.mp hs₁).2
            have h2 : i ∈ s₂ := (Finset.mem_filter.mp hs₂).2
            rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
          · intro t ht
            simp only [Finset.mem_powersetCard] at ht
            refine ⟨insert i t, ?_, ?_⟩
            · have hi : i ∉ t := fun hmem ↦ (Finset.mem_erase.mp (ht.1 hmem)).1 rfl
              simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
                true_and, Finset.mem_insert_self, and_true, Finset.card_insert_of_notMem hi, ht.2]
              omega
            · have hi : i ∉ t := fun hmem ↦ (Finset.mem_erase.mp (ht.1 hmem)).1 rfl
              exact Finset.erase_insert hi
        rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
      exact_mod_cast hcard_i
    · intro s i
      simp
  rw [hdouble] at hsum_pos
  have hc_pos : (0 : ℝ) < (Nat.choose (n - 1) (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ n - 1)
  exact pos_of_mul_pos_right hsum_pos hc_pos.le

/-! ### 2. Weyl Eigenvalue Monotonicity & Cone Monotonicity -/

/-- Weyl eigenvalue monotonicity: if `A, B` are real symmetric and `B - A` is positive
semidefinite, then `hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i` for every index `i`. -/
theorem weyl_eigenvalues₀_mono {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hpsd : ∀ ξ : Fin n → ℝ, 0 ≤ ξ ⬝ᵥ ((B - A) *ᵥ ξ)) :
    ∀ i : Fin (Fintype.card (Fin n)), hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i := by
  intro i
  have hcard_pos : 0 < Fintype.card (Fin n) := Nat.pos_of_ne_zero (by
    intro h0; exact Fin.elim0 (h0 ▸ i))
  have hD : (B - A).IsHermitian := hB.sub hA
  have hD_psd : (B - A).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    exact ⟨hD, fun x ↦ by simpa [star_trivial] using hpsd x⟩
  let j : Fin (Fintype.card (Fin n)) := ⟨Fintype.card (Fin n) - 1, Nat.sub_lt hcard_pos one_pos⟩
  have hle := hA.le_eigenvalues₀_add hD (i := i) (j := j) (k := i) (by
    dsimp [j]; omega)
  have hj_nn : 0 ≤ hD.eigenvalues₀ j := hD_psd.eigenvalues₀_nonneg j
  have hadd : A + (B - A) = B := add_sub_cancel A B
  have heq : (hA.add hD).eigenvalues₀ i = hB.eigenvalues₀ i := by
    congr 1
  linarith

/-- Monotonicity of `PiKVecCone`, `piKVec`, and `normalizedPiKVec` under adding a real symmetric
positive semidefinite matrix. -/
theorem piK_mono_of_psd {n k : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hpsd : ∀ ξ : Fin n → ℝ, 0 ≤ ξ ⬝ᵥ ((B - A) *ᵥ ξ))
    (_hk1 : 1 ≤ k) (_hkn : k ≤ n)
    {lamA lamB : Fin n → ℝ}
    (hlamA : HasRealEigenvalues A lamA) (hlamB : HasRealEigenvalues B lamB)
    (hcone : lamA ∈ PiKVecCone n k) :
    lamB ∈ PiKVecCone n k ∧
      piKVec k lamA ≤ piKVec k lamB ∧
      normalizedPiKVec k lamA ≤ normalizedPiKVec k lamB := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let μA : Fin n → ℝ := hA.eigenvalues₀ ∘ e.symm
  let μB : Fin n → ℝ := hB.eigenvalues₀ ∘ e.symm
  have hμA : HasRealEigenvalues A μA := hasRealEigenvalues_isHermitian_eigenvalues₀ hA
  have hμB : HasRealEigenvalues B μB := hasRealEigenvalues_isHermitian_eigenvalues₀ hB
  have hμA_cone : μA ∈ PiKVecCone n k :=
    (mem_piKVecCone_iff_of_hasRealEigenvalues hlamA hμA).mp hcone
  have hmono : ∀ i : Fin n, μA i ≤ μB i := fun i ↦ weyl_eigenvalues₀_mono hA hB hpsd (e.symm i)
  have hμB_cone : μB ∈ PiKVecCone n k := by
    rw [mem_piKVecCone_iff] at hμA_cone ⊢
    intro s hs
    exact lt_of_lt_of_le (hμA_cone s hs) (Finset.sum_le_sum fun i _ ↦ hmono i)
  have hpi_le : piKVec k μA ≤ piKVec k μB := by
    rw [piKVec_def, piKVec_def]
    have hstep : ∀ S : Finset (Finset (Fin n)),
        (∀ s ∈ S, 0 ≤ ∑ i ∈ s, μA i) →
        (∀ s ∈ S, ∑ i ∈ s, μA i ≤ ∑ i ∈ s, μB i) →
        ∏ s ∈ S, ∑ i ∈ s, μA i ≤ ∏ s ∈ S, ∑ i ∈ s, μB i := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert a S ha ih =>
        intro h0 hle
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hle a (Finset.mem_insert_self a S))
          (ih (fun s hs ↦ h0 s (Finset.mem_insert_of_mem hs))
            (fun s hs ↦ hle s (Finset.mem_insert_of_mem hs)))
          (Finset.prod_nonneg fun s hs ↦ h0 s (Finset.mem_insert_of_mem hs))
          (le_trans (h0 a (Finset.mem_insert_self a S)) (hle a (Finset.mem_insert_self a S)))
    exact hstep _ (fun s hs ↦ le_of_lt ((mem_piKVecCone_iff.mp hμA_cone) s hs))
      (fun s _ ↦ Finset.sum_le_sum fun i _ ↦ hmono i)
  have hpiA_nn : 0 ≤ piKVec k μA := by
    rw [piKVec_def]
    exact Finset.prod_nonneg fun s hs ↦ le_of_lt ((mem_piKVecCone_iff.mp hμA_cone) s hs)
  have hnorm_le : normalizedPiKVec k μA ≤ normalizedPiKVec k μB := by
    rw [normalizedPiKVec_def, normalizedPiKVec_def]
    exact Real.rpow_le_rpow hpiA_nn hpi_le (by positivity)
  refine ⟨(mem_piKVecCone_iff_of_hasRealEigenvalues hμB hlamB).mp hμB_cone, ?_, ?_⟩
  · rwa [piKVec_eq_of_hasRealEigenvalues k hlamA hμA, piKVec_eq_of_hasRealEigenvalues k hlamB hμB]
  · rwa [normalizedPiKVec_eq_of_hasRealEigenvalues k hlamA hμA,
      normalizedPiKVec_eq_of_hasRealEigenvalues k hlamB hμB]

/-- Monotonicity of `normalizedSK` on `GardingVecCone n k` under adding a real symmetric positive
semidefinite matrix. -/
theorem sK_mono_of_psd {n k : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hpsd : ∀ ξ : Fin n → ℝ, 0 ≤ ξ ⬝ᵥ ((B - A) *ᵥ ξ))
    (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {lamA : Fin n → ℝ} (hlamA : HasRealEigenvalues A lamA)
    (hcone : lamA ∈ GardingVecCone n k) :
    normalizedSK k A ≤ normalizedSK k B := by
  have hA_adm : TauCeti.PDE.IsKAdmissibleMatrix k A := by
    rw [TauCeti.PDE.isKAdmissibleMatrix_iff]
    refine ⟨hA, fun j hj1 hjk ↦ ?_⟩
    rw [elemSymmMatrix_eq_elemSymmVec hlamA (hjk.trans hkn)]
    exact le_of_lt ((mem_gardingVecCone_iff.mp hcone) j (Finset.mem_Icc.mpr ⟨hj1, hjk⟩))
  have hstep := TauCeti.PDE.elemSymmMatrix_le_add_posSemidef hkn hA_adm (hB.sub hA) hpsd
  have hle : TauCeti.PDE.elemSymmMatrix k A ≤ TauCeti.PDE.elemSymmMatrix k B := by
    simpa [add_sub_cancel] using hstep.2 k hk1 le_rfl
  have hSA_nn : 0 ≤ TauCeti.PDE.elemSymmMatrix k A := by
    rw [elemSymmMatrix_eq_elemSymmVec hlamA hkn]
    exact le_of_lt ((mem_gardingVecCone_iff.mp hcone) k (Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩))
  rw [normalizedSK_def, normalizedSK_def]
  exact Real.rpow_le_rpow hSA_nn hle (by positivity)

/-! ### 3. $p$-Laplacian Matrix Factorization and Maximum-Point Comparison -/

/-- The coefficient matrix
$A_p(\xi) = |\xi|^{p-2}\bigl(I + (p - 2)\frac{\xi\otimes\xi}{|\xi|^2}\bigr)$
arising in the linearization $D(|Du|^{p-2} Du) = A_p(Du) D^2 u$. -/
def pGradJac {n : ℕ} (p : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  ‖ξ‖ ^ (p - 2) •
    ((1 : Matrix (Fin n) (Fin n) ℝ) +
      (p - 2) • Matrix.vecMulVec (fun i ↦ ξ i / ‖ξ‖) (fun i ↦ ξ i / ‖ξ‖))

/-- Definitional unfolding of `pGradJac`. -/
theorem pGradJac_def {n : ℕ} (p : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    pGradJac p ξ =
      ‖ξ‖ ^ (p - 2) •
        ((1 : Matrix (Fin n) (Fin n) ℝ) +
          (p - 2) • Matrix.vecMulVec (fun i ↦ ξ i / ‖ξ‖) (fun i ↦ ξ i / ‖ξ‖)) := by
  rw [pGradJac]

/-- Symmetric positive-definite square root of `pGradJac p ξ` for `p > 1` and `ξ ≠ 0`:
$A_p^{1/2}(\xi) = |\xi|^{(p-2)/2}\bigl(I + (\sqrt{p-1}-1)\frac{\xi\otimes\xi}{|\xi|^2}\bigr)$. -/
def pGradJacSqrt {n : ℕ} (p : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  ‖ξ‖ ^ ((p - 2) / 2) •
    ((1 : Matrix (Fin n) (Fin n) ℝ) +
      (Real.sqrt (p - 1) - 1) • Matrix.vecMulVec (fun i ↦ ξ i / ‖ξ‖) (fun i ↦ ξ i / ‖ξ‖))

/-- Definitional unfolding of `pGradJacSqrt`. -/
theorem pGradJacSqrt_def {n : ℕ} (p : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    pGradJacSqrt p ξ =
      ‖ξ‖ ^ ((p - 2) / 2) •
        ((1 : Matrix (Fin n) (Fin n) ℝ) +
          (Real.sqrt (p - 1) - 1) •
            Matrix.vecMulVec (fun i ↦ ξ i / ‖ξ‖) (fun i ↦ ξ i / ‖ξ‖)) := by
  rw [pGradJacSqrt]

private lemma unitVec_dot_self {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    (fun i ↦ ξ i / ‖ξ‖) ⬝ᵥ (fun i ↦ ξ i / ‖ξ‖) = 1 := by
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  have hsq : ∑ i : Fin n, (ξ i) ^ 2 = ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  calc (fun i ↦ ξ i / ‖ξ‖) ⬝ᵥ (fun i ↦ ξ i / ‖ξ‖)
      = (∑ i : Fin n, (ξ i) ^ 2) / ‖ξ‖ ^ 2 := by
          simp only [dotProduct, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 1 := by rw [hsq, div_self (pow_ne_zero 2 hn)]

private lemma vecMulVec_unit_sq {n : ℕ} {v : Fin n → ℝ} (hv : v ⬝ᵥ v = 1) :
    Matrix.vecMulVec v v * Matrix.vecMulVec v v = Matrix.vecMulVec v v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
  calc ∑ m : Fin n, v i * v m * (v m * v j)
      = v i * (v ⬝ᵥ v) * v j := by
          simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
    _ = v i * v j := by rw [hv, mul_one]

private lemma one_add_smul_proj_mul {n : ℕ} {v : Fin n → ℝ} (hv : v ⬝ᵥ v = 1) (c d : ℝ) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) + c • Matrix.vecMulVec v v) *
      ((1 : Matrix (Fin n) (Fin n) ℝ) + d • Matrix.vecMulVec v v) =
    (1 : Matrix (Fin n) (Fin n) ℝ) + (c + d + c * d) • Matrix.vecMulVec v v := by
  simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, vecMulVec_unit_sq hv]
  rw [add_assoc, ← add_smul, ← add_smul]
  congr 2
  ring

/-- `pGradJacSqrt p ξ` is symmetric. -/
theorem pGradJacSqrt_isHermitian {n : ℕ} (p : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    (pGradJacSqrt p ξ).IsHermitian := by
  rw [pGradJacSqrt_def, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
    Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, star_trivial]
  congr 3
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

/-- `pGradJacSqrt p ξ * pGradJacSqrt p ξ = pGradJac p ξ` for `p > 1` and `ξ ≠ 0`. -/
theorem pGradJacSqrt_mul_self {n : ℕ} {p : ℝ} (hp : 1 < p)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    pGradJacSqrt p ξ * pGradJacSqrt p ξ = pGradJac p ξ := by
  rw [pGradJacSqrt_def, pGradJac_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    one_add_smul_proj_mul (unitVec_dot_self hξ)]
  have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hpow : ‖ξ‖ ^ ((p - 2) / 2) * ‖ξ‖ ^ ((p - 2) / 2) = ‖ξ‖ ^ (p - 2) := by
    rw [← Real.rpow_add hnorm_pos]
    congr 1; ring
  have hcoeff :
      Real.sqrt (p - 1) - 1 + (Real.sqrt (p - 1) - 1) +
        (Real.sqrt (p - 1) - 1) * (Real.sqrt (p - 1) - 1) = p - 2 := by
    have hsq : Real.sqrt (p - 1) ^ 2 = p - 1 := Real.sq_sqrt (by linarith)
    nlinarith
  rw [hpow, hcoeff]

/-- `pGradJacSqrt p ξ` is invertible for `p > 1` and `ξ ≠ 0`. -/
theorem isUnit_det_pGradJacSqrt {n : ℕ} {p : ℝ} (hp : 1 < p)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    IsUnit (pGradJacSqrt p ξ).det := by
  let v : Fin n → ℝ := fun i ↦ ξ i / ‖ξ‖
  let Q : Matrix (Fin n) (Fin n) ℝ :=
    ‖ξ‖ ^ (-((p - 2) / 2)) •
      ((1 : Matrix (Fin n) (Fin n) ℝ) + (1 / Real.sqrt (p - 1) - 1) • Matrix.vecMulVec v v)
  have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hsq_pos : 0 < Real.sqrt (p - 1) := Real.sqrt_pos.mpr (by linarith)
  have hmul : pGradJacSqrt p ξ * Q = 1 := by
    rw [pGradJacSqrt_def]
    simp only [Q, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [one_add_smul_proj_mul (unitVec_dot_self hξ)]
    have hpow : ‖ξ‖ ^ (-((p - 2) / 2)) * ‖ξ‖ ^ ((p - 2) / 2) = 1 := by
      rw [← Real.rpow_add hnorm_pos, neg_add_cancel, Real.rpow_zero]
    have hcoeff :
        Real.sqrt (p - 1) - 1 + (1 / Real.sqrt (p - 1) - 1) +
          (Real.sqrt (p - 1) - 1) * (1 / Real.sqrt (p - 1) - 1) = 0 := by
      field_simp [hsq_pos.ne']
      ring
    rw [hpow, hcoeff, zero_smul, add_zero, one_smul]
  have hdet : (pGradJacSqrt p ξ).det * Q.det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨Q.det, hdet⟩

private lemma fderiv_gradient_apply_single {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (i j : Fin n) :
    fderiv ℝ (gradient u) x (EuclideanSpace.single j 1) i =
      TauCeti.PDE.hessianMatrix u x i j := by
  have hfd_c1 : ContDiffAt ℝ 1 (fderiv ℝ u) x := hu.fderiv_right (by norm_num)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ u) x := hfd_c1.differentiableAt (by norm_num)
  have hdiff_grad : DifferentiableAt ℝ (gradient u) x := by
    have hgrad_eq : gradient u = fun y ↦ (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ u y) := by
      funext y; rfl
    rw [hgrad_eq]
    exact (((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap).differentiableAt).comp x
      hfd_diff
  have hcoord_eq : (fun y ↦ gradient u y i) = fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1) := by
    funext y
    have hinner : inner ℝ (gradient u y) (EuclideanSpace.single i (1 : ℝ)) =
        fderiv ℝ u y (EuclideanSpace.single i 1) := by
      change inner ℝ ((InnerProductSpace.toDual ℝ _).symm (fderiv ℝ u y))
        (EuclideanSpace.single i (1 : ℝ)) = _
      exact InnerProductSpace.toDual_symm_apply
    rw [EuclideanSpace.inner_single_right] at hinner
    simpa using hinner
  have h1 : fderiv ℝ (gradient u) x (EuclideanSpace.single j 1) i =
      fderiv ℝ (fun y ↦ gradient u y i) x (EuclideanSpace.single j 1) := by
    have hclm : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ v i)
        (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) (gradient u x) := by
      have heq : (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) =
          fun v ↦ inner ℝ (EuclideanSpace.single i (1 : ℝ)) v := by
        funext v; simp [EuclideanSpace.inner_single_left]
      rw [heq]
      exact (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt
    have hcomp : HasFDerivAt (fun y ↦ gradient u y i)
        ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).comp (fderiv ℝ (gradient u) x)) x :=
      hclm.comp x hdiff_grad.hasFDerivAt
    rw [hcomp.fderiv]
    simp [EuclideanSpace.inner_single_left]
  rw [h1, hcoord_eq]
  have hclm_eval :
      HasFDerivAt (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)) (fderiv ℝ u x) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).hasFDerivAt
  have hcomp2 : HasFDerivAt (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).comp
        (fderiv ℝ (fderiv ℝ u) x)) x :=
    hclm_eval.comp x hfd_diff.hasFDerivAt
  rw [hcomp2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  have hsymm := TauCeti.PDE.hessianMatrix_isSymm hu
  have hji : TauCeti.PDE.hessianMatrix u x j i = TauCeti.PDE.hessianMatrix u x i j := by
    have h := congrFun (congrFun hsymm i) j
    simpa [Matrix.transpose_apply] using h
  rw [← hji, TauCeti.PDE.hessianMatrix_apply]

/-- For `u` twice continuously differentiable at `x` with `gradient u x ≠ 0`,
`pHessianMatrix p u x = pGradJac p (gradient u x) * TauCeti.PDE.hessianMatrix u x`. -/
theorem pHessianMatrix_eq_pGradJac_mul_hessianMatrix {n : ℕ} {p : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) (hgrad : gradient u x ≠ 0) :
    pHessianMatrix p u x = pGradJac p (gradient u x) * TauCeti.PDE.hessianMatrix u x := by
  set g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := gradient u
  have hfd_c1 : ContDiffAt ℝ 1 (fderiv ℝ u) x := hu.fderiv_right (by norm_num)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ u) x := hfd_c1.differentiableAt (by norm_num)
  have hg_diff : DifferentiableAt ℝ g x := by
    have hgrad_eq : g = fun y ↦ (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ u y) := by
      funext y; rfl
    rw [hgrad_eq]
    exact (((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap).differentiableAt).comp x
      hfd_diff
  have hg_cont : ContinuousAt g x := hg_diff.continuousAt
  have hne_ev : ∀ᶠ y in 𝓝 x, g y ≠ 0 := hg_cont.eventually_ne hgrad
  have hpeq : pGrad p u =ᶠ[𝓝 x] fun y ↦ (‖g y‖ ^ 2) ^ ((p - 2) / 2) • g y := by
    filter_upwards [hne_ev] with y hy
    have hy' : gradient u y ≠ 0 := hy
    simp only [pGrad_def, hy', ↓reduceIte]
    congr 1
    rw [← Real.rpow_natCast ‖g y‖ 2, ← Real.rpow_mul (norm_nonneg (g y))]
    congr 1; ring
  have hnorm_sq : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ ‖v‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (g x)) (g x) := by
    have h0 := (hasFDerivAt_id (g x)).inner ℝ (hasFDerivAt_id (g x))
    convert h0 using 1
    · funext v; exact (real_inner_self_eq_norm_sq v).symm
    · ext v; simp [two_smul, real_inner_comm]
  have hnsq_pos : 0 < ‖g x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgrad)
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ ((p - 2) / 2))
      (((p - 2) / 2) * (‖g x‖ ^ 2) ^ ((p - 2) / 2 - 1)) (‖g x‖ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl hnsq_pos.ne')
  have hscal := hrpow.comp_hasFDerivAt x (hnorm_sq.comp x hg_diff.hasFDerivAt)
  have hprod := hscal.smul hg_diff.hasFDerivAt
  have hfderiv_pGrad : fderiv ℝ (pGrad p u) x =
      (‖g x‖ ^ 2) ^ ((p - 2) / 2) • fderiv ℝ g x +
        ((((p - 2) / 2) * (‖g x‖ ^ 2) ^ ((p - 2) / 2 - 1)) •
          (((2 : ℝ) • innerSL ℝ (g x)).comp (fderiv ℝ g x))).smulRight (g x) :=
    hpeq.fderiv_eq.trans hprod.fderiv
  have hnorm_pos : 0 < ‖g x‖ := norm_pos_iff.mpr hgrad
  have hrpow1 : (‖g x‖ ^ 2) ^ ((p - 2) / 2) = ‖g x‖ ^ (p - 2) := by
    rw [← Real.rpow_natCast ‖g x‖ 2, ← Real.rpow_mul hnorm_pos.le]
    congr 1; ring
  have hrpow2 : (‖g x‖ ^ 2) ^ ((p - 2) / 2 - 1) = ‖g x‖ ^ (p - 2) / ‖g x‖ ^ 2 := by
    rw [Real.rpow_sub hnsq_pos, hrpow1, Real.rpow_one]
  rw [pGradJac_def, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  ext i j
  rw [pHessianMatrix_apply, hfderiv_pGrad]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, hrpow1, hrpow2]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [star_trivial, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  have hfg : ∀ m : Fin n, fderiv ℝ g x (EuclideanSpace.single j 1) m =
      TauCeti.PDE.hessianMatrix u x m j := fun m ↦ fderiv_gradient_apply_single hu m j
  simp only [hfg]
  have hsum :
      ∑ m : Fin n, g x i / ‖g x‖ * (g x m / ‖g x‖) * TauCeti.PDE.hessianMatrix u x m j =
        (g x i / ‖g x‖ ^ 2) * ∑ m : Fin n, TauCeti.PDE.hessianMatrix u x m j * g x m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsum]
  ring

/-- Similarity of `pHessianMatrix p u x` to the symmetric matrix
`pGradJacSqrt p (gradient u x) * hessianMatrix u x * pGradJacSqrt p (gradient u x)`. -/
theorem pHessianMatrix_similar_symm {n : ℕ} {p : ℝ} (hp : 1 < p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) (hgrad : gradient u x ≠ 0) :
    let A := pGradJacSqrt p (gradient u x)
    let S := A * TauCeti.PDE.hessianMatrix u x * A
    S.IsHermitian ∧
      pHessianMatrix p u x = A * S * A⁻¹ ∧
      IsUnit A.det ∧
      (pHessianMatrix p u x).charpoly = S.charpoly := by
  intro A S
  have hA_herm : A.IsHermitian := pGradJacSqrt_isHermitian p (gradient u x)
  have hH_herm : (TauCeti.PDE.hessianMatrix u x).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact TauCeti.PDE.hessianMatrix_isSymm hu
  have hS_herm : S.IsHermitian := by
    simp only [S, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hA_herm.eq, hH_herm.eq]
  have hA_unit : IsUnit A.det := isUnit_det_pGradJacSqrt hp hgrad
  have hsim : pHessianMatrix p u x = A * S * A⁻¹ := by
    rw [pHessianMatrix_eq_pGradJac_mul_hessianMatrix hu hgrad,
      ← pGradJacSqrt_mul_self hp hgrad]
    simp only [S, Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv A hA_unit, Matrix.mul_one]
  have hchar : (pHessianMatrix p u x).charpoly = S.charpoly := by
    rw [hsim, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA_unit,
      Matrix.one_mul]
  exact ⟨hS_herm, hsim, hA_unit, hchar⟩

private lemma second_deriv_nonneg_of_isLocalMin_real {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hmin : IsLocalMin f 0) :
    0 ≤ deriv (deriv f) 0 := by
  by_contra hlt
  push Not at hlt
  have hf1 : ContDiffAt ℝ 1 (deriv f) 0 := by
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) 0 := hf.fderiv_right (by norm_num)
    have hderiv_eq : deriv f = fun t ↦ (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (fderiv ℝ f t) := by
      funext t; rfl
    rw [hderiv_eq]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0 hfd
  have hd0 : deriv f 0 = 0 := hmin.deriv_eq_zero
  have hdd_cont : ContinuousAt (deriv (deriv f)) 0 := by
    have hfd1 : ContDiffAt ℝ 0 (fderiv ℝ (deriv f)) 0 := hf1.fderiv_right (by norm_num)
    have hderiv_eq : deriv (deriv f) =
        fun t ↦ (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (fderiv ℝ (deriv f) t) := by
      funext t; rfl
    rw [hderiv_eq]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt).comp
      hfd1.continuousAt
  have hdd_neg : ∀ᶠ t in 𝓝 (0 : ℝ), deriv (deriv f) t < 0 :=
    hdd_cont.eventually (gt_mem_nhds hlt)
  have hdiff1 : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (deriv f) t :=
    (hf1.eventually (by norm_num)).mono fun t ht ↦ ht.differentiableAt (by norm_num)
  have hdiff0 : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f t :=
    (hf.eventually (by norm_num)).mono fun t ht ↦ ht.differentiableAt (by norm_num)
  have hall := hdd_neg.and (hdiff1.and (hdiff0.and hmin))
  rw [Metric.eventually_nhds_iff] at hall
  obtain ⟨δ, hδ, hball⟩ := hall
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hderiv_neg : ∀ t ∈ Set.Ioo 0 (δ / 2), deriv f t < 0 := fun t ht ↦ by
    have hcont : ContinuousOn (deriv f) (Set.Icc 0 t) := fun s hs ↦
      (hball (show dist s 0 < δ by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith [ht.2, hs.2, hδ])
      ).2.1.continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (deriv f) (Set.Ioo 0 t) := fun s hs ↦
      (hball (show dist s 0 < δ by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1.le]; linarith [ht.2, hs.2, hδ])
      ).2.1.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (deriv f) ht.1 hcont hdiff
    have hc_neg : deriv (deriv f) c < 0 :=
      (hball (show dist c 0 < δ by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hc.1.le]; linarith [ht.2, hc.2, hδ])).1
    rw [hslope, hd0, sub_zero, sub_zero] at hc_neg
    exact ((div_neg_iff.mp hc_neg).resolve_left (fun h ↦ by linarith [ht.1, h.2])).1
  have hcont0 : ContinuousOn f (Set.Icc 0 (δ / 2)) := fun s hs ↦
    (hball (show dist s 0 < δ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith [hs.2, hδ])
    ).2.2.1.continuousAt.continuousWithinAt
  have hdiff0' : DifferentiableOn ℝ f (Set.Ioo 0 (δ / 2)) := fun s hs ↦
    (hball (show dist s 0 < δ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1.le]; linarith [hs.2, hδ])
    ).2.2.1.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hδ2 hcont0 hdiff0'
  have hc_neg : deriv f c < 0 := hderiv_neg c hc
  rw [hslope, sub_zero] at hc_neg
  have hf_lt : f (δ / 2) < f 0 := by
    have hsub_neg := ((div_neg_iff.mp hc_neg).resolve_left (fun h ↦ by linarith [hδ2, h.2])).1
    linarith
  have hf_ge : f 0 ≤ f (δ / 2) :=
    (hball (show dist (δ / 2) 0 < δ by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ2]; linarith)).2.2.2
  linarith

private lemma second_deriv_line_eq_hessian {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ x)
    (v : EuclideanSpace ℝ (Fin n)) :
    deriv (deriv (fun t : ℝ ↦ φ (x + t • v))) 0 =
      v.ofLp ⬝ᵥ (TauCeti.PDE.hessianMatrix φ x *ᵥ v.ofLp) := by
  let line : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • v
  have hline_diff : ∀ t : ℝ, HasDerivAt line v t := fun t ↦ by
    simpa [line] using ((hasDerivAt_id t).smul_const v).const_add x
  have hφ_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ y :=
    (hφ.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hline_cont : ContinuousAt line 0 := (hline_diff 0).continuousAt
  have hderiv_ev : deriv (fun t ↦ φ (line t)) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ fderiv ℝ φ (line t) v := by
    have h0 : line 0 = x := by simp [line]
    filter_upwards [hline_cont.eventually (h0.symm ▸ hφ_ev)] with t ht
    exact ((ht.hasFDerivAt).comp_hasDerivAt t (hline_diff t)).deriv
  rw [hderiv_ev.deriv_eq]
  have hfd_c1 : ContDiffAt ℝ 1 (fderiv ℝ φ) x := hφ.fderiv_right (by norm_num)
  have hfd : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) x :=
    (hfd_c1.differentiableAt (by norm_num)).hasFDerivAt
  have h0 : line 0 = x := by simp [line]
  have hcomp : HasDerivAt (fun t ↦ fderiv ℝ φ (line t) v)
      (fderiv ℝ (fderiv ℝ φ) x v v) 0 := by
    have hclm := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt (x := fderiv ℝ φ x)
    have h1 : HasFDerivAt (fun y ↦ fderiv ℝ φ y v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ φ) x)) (line 0) := by
      rw [h0]
      exact hclm.comp x hfd
    exact h1.comp_hasDerivAt (0 : ℝ) (hline_diff 0)
  rw [hcomp.deriv]
  have hv_sum : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv_sum]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, TauCeti.PDE.hessianMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- At a local maximum `x` of `u - w` (both `C²` at `x`), `gradient u x = gradient w x` and
`hessianMatrix w x - hessianMatrix u x` is positive semidefinite. -/
theorem gradient_eq_and_hessianMatrix_sub_psd_of_isLocalMax {n : ℕ}
    {u w : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) (hw : ContDiffAt ℝ 2 w x)
    (hmax : IsLocalMax (fun y ↦ u y - w y) x) :
    gradient u x = gradient w x ∧
      ∀ ξ : Fin n → ℝ,
        0 ≤ ξ ⬝ᵥ ((TauCeti.PDE.hessianMatrix w x - TauCeti.PDE.hessianMatrix u x) *ᵥ ξ) := by
  have hdiff_u : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hdiff_w : DifferentiableAt ℝ w x := hw.differentiableAt (by norm_num)
  have hgrad_eq : gradient u x = gradient w x := by
    have h0 : fderiv ℝ (fun y ↦ u y - w y) x = 0 := hmax.fderiv_eq_zero
    have hsub : fderiv ℝ (fun y ↦ u y - w y) x = fderiv ℝ u x - fderiv ℝ w x :=
      fderiv_fun_sub hdiff_u hdiff_w
    have hfdeq : fderiv ℝ u x = fderiv ℝ w x := sub_eq_zero.mp (hsub ▸ h0)
    change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ u x) =
      (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ w x)
    rw [hfdeq]
  refine ⟨hgrad_eq, fun ξ ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ξ
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ w y - u y
  have hφ : ContDiffAt ℝ 2 φ x := hw.sub hu
  have hmin : IsLocalMin φ x := by
    filter_upwards [hmax] with y hy
    change w x - u x ≤ w y - u y
    linarith
  have hline_min : IsLocalMin (fun t : ℝ ↦ φ (x + t • v)) 0 := by
    have hcont : ContinuousAt (fun t : ℝ ↦ x + t • v) 0 := by fun_prop
    have h0 : x + (0 : ℝ) • v = x := by simp
    filter_upwards [hcont.eventually (h0.symm ▸ hmin)] with t ht
    simpa [h0] using ht
  have hline_c2 : ContDiffAt ℝ 2 (fun t : ℝ ↦ φ (x + t • v)) 0 := by
    have hline : ContDiffAt ℝ 2 (fun t : ℝ ↦ x + t • v) 0 :=
      contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    have hφ0 : ContDiffAt ℝ 2 φ (x + (0 : ℝ) • v) := by simpa using hφ
    exact hφ0.comp 0 hline
  have hnn : 0 ≤ deriv (deriv (fun t : ℝ ↦ φ (x + t • v))) 0 :=
    second_deriv_nonneg_of_isLocalMin_real hline_c2 hline_min
  rw [second_deriv_line_eq_hessian hφ v] at hnn
  have hHsub : TauCeti.PDE.hessianMatrix φ x =
      TauCeti.PDE.hessianMatrix w x - TauCeti.PDE.hessianMatrix u x := by
    have hφ_eq : φ = w + (-u) := by funext y; simp [φ, sub_eq_add_neg]
    have hneg : ContDiffAt ℝ 2 (-u) x := hu.neg
    rw [hφ_eq, TauCeti.PDE.hessianMatrix_add hw hneg, TauCeti.PDE.hessianMatrix_neg,
      sub_eq_add_neg]
  rwa [hHsub] at hnn

/-- Maximum-point comparison lemma for the $p$-$k$-Hessian and $p$-$\Pi_k$-Hessian operators:
at a local maximum `x` of `u - w` with `gradient w x ≠ 0`, `p > 1`, `1 ≤ k ≤ n`, both
`normalizedSK` (on `GardingVecCone n k`) and `normalizedPiKVec` (on `PiKVecCone n k`) are
monotone from `u` to `w`. -/
theorem pHessian_comparison_at_max {n k : ℕ} {p : ℝ} (hp : 1 < p) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {u w : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) (hw : ContDiffAt ℝ 2 w x)
    (hmax : IsLocalMax (fun y ↦ u y - w y) x) (hgrad : gradient w x ≠ 0) :
    (∀ {lamU : Fin n → ℝ},
      HasRealEigenvalues (pHessianMatrix p u x) lamU →
      lamU ∈ GardingVecCone n k →
      normalizedSK k (pHessianMatrix p u x) ≤ normalizedSK k (pHessianMatrix p w x)) ∧
    (∀ {lamU lamW : Fin n → ℝ},
      HasRealEigenvalues (pHessianMatrix p u x) lamU →
      HasRealEigenvalues (pHessianMatrix p w x) lamW →
      lamU ∈ PiKVecCone n k →
      normalizedPiKVec k lamU ≤ normalizedPiKVec k lamW) := by
  obtain ⟨hgrad_eq, hH_psd⟩ := gradient_eq_and_hessianMatrix_sub_psd_of_isLocalMax hu hw hmax
  have hgrad_u : gradient u x ≠ 0 := hgrad_eq ▸ hgrad
  obtain ⟨hSu_herm, hSu_sim, hAu_unit, hSu_char⟩ := pHessianMatrix_similar_symm hp hu hgrad_u
  obtain ⟨hSw_herm, hSw_sim, hAw_unit, hSw_char⟩ := pHessianMatrix_similar_symm hp hw hgrad
  set A := pGradJacSqrt p (gradient w x)
  set Su := A * TauCeti.PDE.hessianMatrix u x * A
  set Sw := A * TauCeti.PDE.hessianMatrix w x * A
  have hSu_herm' : Su.IsHermitian := by simpa [A, Su, hgrad_eq] using hSu_herm
  have hSu_char' : (pHessianMatrix p u x).charpoly = Su.charpoly := by
    simpa [A, Su, hgrad_eq] using hSu_char
  have hA_symm : Aᵀ = A := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      pGradJacSqrt_isHermitian p (gradient w x)
  have hS_psd : ∀ ξ : Fin n → ℝ, 0 ≤ ξ ⬝ᵥ ((Sw - Su) *ᵥ ξ) := fun ξ ↦ by
    have hdiff : Sw - Su =
        A * (TauCeti.PDE.hessianMatrix w x - TauCeti.PDE.hessianMatrix u x) * A := by
      simp only [Sw, Su, Matrix.mul_sub, Matrix.sub_mul]
    rw [hdiff, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hvm : ξ ᵥ* A = A *ᵥ ξ := by
      rw [← hA_symm, Matrix.vecMul_transpose, hA_symm]
    rw [hvm, ← Matrix.mulVec_mulVec]
    exact hH_psd (A *ᵥ ξ)
  constructor
  · intro lamU hlamU hcone
    have hlamU_Su : HasRealEigenvalues Su lamU := by
      rw [hasRealEigenvalues_def] at hlamU ⊢
      rw [← hSu_char', hlamU]
    have hle := sK_mono_of_psd hSu_herm' hSw_herm hS_psd hk1 hkn hlamU_Su hcone
    have heqU : normalizedSK k (pHessianMatrix p u x) = normalizedSK k Su := by
      simp only [normalizedSK_def, TauCeti.PDE.elemSymmMatrix_def, hSu_char']
    have heqW : normalizedSK k (pHessianMatrix p w x) = normalizedSK k Sw := by
      simp only [normalizedSK_def, TauCeti.PDE.elemSymmMatrix_def, hSw_char]
    rw [heqU, heqW]
    exact hle
  · intro lamU lamW hlamU hlamW hcone
    have hlamU_Su : HasRealEigenvalues Su lamU := by
      rw [hasRealEigenvalues_def] at hlamU ⊢
      rw [← hSu_char', hlamU]
    have hlamW_Sw : HasRealEigenvalues Sw lamW := by
      rw [hasRealEigenvalues_def] at hlamW ⊢
      rw [← hSw_char, hlamW]
    exact (piK_mono_of_psd hSu_herm' hSw_herm hS_psd hk1 hkn hlamU_Su hlamW_Sw hcone).2.2

end Papers.arxiv_2601_05550
