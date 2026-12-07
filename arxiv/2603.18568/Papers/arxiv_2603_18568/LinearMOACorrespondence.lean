module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Bajalan, Peter Boyvalenkov, Ferruh
   Özbudak, "Some structural properties of mixed orthogonal arrays and their irredundancy",
   arXiv:2603.18568 (v1), https://arxiv.org/abs/2603.18568. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18568.TraceDuality

import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Correspondence Between `𝔽_q`-Linear Mixed Orthogonal Arrays and Linear Error-Block Codes

This module formalizes Section 5 of Maryam Bajalan, Peter Boyvalenkov, and Ferruh Özbudak,
*Some structural properties of mixed orthogonal arrays and their irredundancy*
(`arXiv:2603.18568v1`), under standard Lean axioms.

## Main declarations

* `blockSubspaceProj`, `blockSubspaceProj_apply`: the `F`-linear block projection from
  `BlockCoord n → F` onto `∀ k : Fin t, Fin (n (cols k)) → F`.
* `euclideanDual_ne_bot_of_not_surjective`, `piMinDist_euclideanDual_le_of_not_surjective`: if the
  restriction of `blockSubspaceProj F n cols` to a linear error-block code `C` is not surjective,
  then `C.euclideanDual ≠ ⊥` and `piMinDist n C.euclideanDual ≤ t`.
* `card_fiber_eq_card_ker_of_surjective`, `finset_card_fiber_eq_card_ker_of_surjective`: every
  fiber of a surjective linear map has the same cardinality as its kernel.
* `extColsProj`, `extColsProj_apply`, `isLinearMOA_of_linearIndependent_blockCols`,
  `linearIndependent_blockCols_of_isLinearMOA`, `isLinearMOA_iff_linearIndependent_blockCols`,
  `isLinearMOA_iff_dualFunctional_indep`, `isLinearMOA_of_linearIndependent_cols`,
  `card_ker_blockColsProj_eq_div`, `counterexample_ma20_literal`: sharp characterization of
  `F`-linear mixed orthogonal arrays of strength `t` via block-column independence and via
  basis-free dual-functional independence, plus the single-extension specialization (`n i = 1`) and
  a concrete counterexample to the literal columnwise statement when block degrees exceed `1`.
* `isLinearMOAEquivCode`, `le_piMinDist_euclideanDual_of_isLinearMOA`,
  `piMinDist_euclideanDual_eq_of_isLinearMOA_not_succ`: if `C` is an `F`-linear MOA of strength
  `t ≤ s`, then `C ≃ₗ[F] C.map (rho b).toLinearMap`, `t + 1 ≤ piMinDist n (ρ(C))⊥` whenever
  `(ρ(C))⊥ ≠ ⊥`, and `piMinDist n (ρ(C))⊥ = t + 1` when `t + 1 ≤ s` and `C` does not have
  strength `t + 1`.
* `isLinearMOA_rho_symm_map`, `natCard_rho_symm_map`: for any linear error-block code `C`, its
  preimage `C.map (rho b).symm.toLinearMap` is an `F`-linear MOA of strength
  `piMinDist n C.euclideanDual - 1` and cardinality `|F| ^ Module.finrank F C`.

## Source correspondence

* Lemma 5.1: `blockSubspaceProj`, `euclideanDual_ne_bot_of_not_surjective`,
  `piMinDist_euclideanDual_le_of_not_surjective`.
* Lemma 5.2: `card_fiber_eq_card_ker_of_surjective`,
  `finset_card_fiber_eq_card_ker_of_surjective`.
* Theorem 5.3 (and Eq. (16)): `counterexample_ma20_literal`,
  `isLinearMOA_of_linearIndependent_blockCols`, `linearIndependent_blockCols_of_isLinearMOA`,
  `isLinearMOA_iff_linearIndependent_blockCols`, `isLinearMOA_iff_dualFunctional_indep`,
  `isLinearMOA_of_linearIndependent_cols`, `card_ker_blockColsProj_eq_div`.
* Theorem 5.4: `isLinearMOAEquivCode`,
  `le_piMinDist_euclideanDual_of_isLinearMOA`,
  `piMinDist_euclideanDual_eq_of_isLinearMOA_not_succ`.
* Theorem 5.5: `isLinearMOA_rho_symm_map`, `natCard_rho_symm_map`.

## Formalization Notes

* Theorem 5.3 (`arXiv:2603.18568v1`, line 652) literally states that if every set of `t`
  columns of an `𝔽_q`-linear array `C` is `𝔽_q`-linearly independent, then `C` is an
  `𝔽_q`-linear MOA of strength `t`. When block degrees exceed `1` (`n_i > 1`), `𝔽_q`-linear
  independence of `t` columns in `∏ F_{q^{n_i}}` is strictly weaker than `𝔽_q`-linear
  independence of the `∑ n_{i_k}` coordinate columns under `ρ` (and `C` can have fewer than
  `∏ q^{n_{i_k}}` rows): `counterexample_ma20_literal` exhibits a `2`-row `𝔽_2`-linear code in
  `𝔽_4^2` whose columns are `𝔽_2`-linearly independent for `t = 1, 2` yet fails to be an MOA
  of strength `1` or `2`. The sharp repaired characterizations are
  `isLinearMOA_iff_linearIndependent_blockCols` (block-column independence under `ρ`) and
  `isLinearMOA_iff_dualFunctional_indep` (basis-free dual-functional independence).
-/

public section

namespace Papers.arxiv_2603_18568

open Finset Submodule TauCeti

/-! ### Block Projection and Dual Distance Bound -/

/-- The `F`-linear projection onto the `t` blocks indexed by `cols : Fin t ↪ Fin s`. -/
@[expose] def blockSubspaceProj (F : Type*) [Semiring F] {s : ℕ} (n : Fin s → ℕ) {t : ℕ}
    (cols : Fin t ↪ Fin s) :
    (BlockCoord n → F) →ₗ[F] (∀ k : Fin t, Fin (n (cols k)) → F) where
  toFun c k j := c ⟨cols k, j⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forward evaluation of `blockSubspaceProj`. -/
@[simp]
theorem blockSubspaceProj_apply (F : Type*) [Semiring F] {s : ℕ} (n : Fin s → ℕ) {t : ℕ}
    (cols : Fin t ↪ Fin s) (c : BlockCoord n → F) (k : Fin t) (j : Fin (n (cols k))) :
    blockSubspaceProj F n cols c k j = c ⟨cols k, j⟩ :=
  rfl

private def blockBasisVec {F : Type*} [Zero F] [One F] {s : ℕ} {n : Fin s → ℕ} {t : ℕ}
    (cols : Fin t ↪ Fin s) (k : Fin t) (j : Fin (n (cols k))) :
    ∀ k' : Fin t, Fin (n (cols k')) → F :=
  fun k' j' ↦ if hk : k' = k then (if j' = hk ▸ j then 1 else 0) else 0

private lemma sum_blockBasisVec {F : Type*} [Semiring F] {s : ℕ} {n : Fin s → ℕ} {t : ℕ}
    (cols : Fin t ↪ Fin s) (u : ∀ k : Fin t, Fin (n (cols k)) → F) :
    (∑ k : Fin t, ∑ j : Fin (n (cols k)), u k j • blockBasisVec cols k j) = u := by
  ext k₀ j₀
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single k₀]
  · rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single j₀]
    · simp [blockBasisVec]
    · intro j _ hj
      simp [blockBasisVec, Ne.symm hj]
    · intro hj₀; exact absurd (Finset.mem_univ j₀) hj₀
  · intro k _ hk
    rw [Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero (M := F) fun j _ ↦ ?_
    simp [blockBasisVec, Ne.symm hk]
  · intro hk₀; exact absurd (Finset.mem_univ k₀) hk₀

private lemma exists_nonzero_dual_vec_of_not_surjective {F : Type*} [Field F] {s : ℕ}
    {n : Fin s → ℕ} {C : LinearCode F (BlockCoord n)} {t : ℕ} (cols : Fin t ↪ Fin s)
    (hsurj : ¬ Function.Surjective ((blockSubspaceProj F n cols).domRestrict C)) :
    ∃ h : BlockCoord n → F,
      h ≠ 0 ∧ h ∈ C.euclideanDual ∧
        ∀ i ∉ Finset.univ.image cols, ∀ j : Fin (n i), h ⟨i, j⟩ = 0 := by
  classical
  let W := ∀ k : Fin t, Fin (n (cols k)) → F
  let μ : C →ₗ[F] W := (blockSubspaceProj F n cols).domRestrict C
  have hrange : LinearMap.range μ < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    exact hsurj (LinearMap.range_eq_top.mp htop)
  obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range μ) hrange
  let h' : W := fun k j ↦ φ (blockBasisVec cols k j)
  have hφ_expand : ∀ u : W, φ u = ∑ k : Fin t, ∑ j : Fin (n (cols k)), u k j * h' k j := by
    intro u
    conv_lhs => rw [← sum_blockBasisVec cols u]
    simp only [map_sum, map_smul, smul_eq_mul, h']
  have hh'_ne : h' ≠ 0 := by
    intro hh'0
    apply hφ_ne
    refine LinearMap.ext fun u ↦ ?_
    have hh'0' : ∀ k j, h' k j = 0 := fun k j ↦ congrFun (congrFun hh'0 k) j
    rw [LinearMap.zero_apply, hφ_expand u]
    simp [hh'0']
  let h : BlockCoord n → F :=
    fun p ↦ ∑ k : Fin t, if hk : cols k = p.1 then h' k (hk ▸ p.2) else 0
  have hh_col : ∀ (k₀ : Fin t) (j : Fin (n (cols k₀))), h ⟨cols k₀, j⟩ = h' k₀ j := by
    intro k₀ j
    dsimp [h]
    rw [Finset.sum_eq_single k₀]
    · simp
    · intro k _ hk
      have hne : cols k ≠ cols k₀ := fun hcol ↦ hk (cols.injective hcol)
      simp [hne]
    · intro hk₀; exact absurd (Finset.mem_univ k₀) hk₀
  have hh_outside : ∀ i ∉ Finset.univ.image cols, ∀ j : Fin (n i), h ⟨i, j⟩ = 0 := by
    intro i hi j
    dsimp [h]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : cols k ≠ i := fun hcol ↦ hi (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hcol⟩)
    simp [hne]
  have hh_ne : h ≠ 0 := by
    intro hh0
    apply hh'_ne
    ext k₀ j₀
    have hval := congrFun hh0 ⟨cols k₀, j₀⟩
    rw [hh_col] at hval
    exact hval
  have hh_dual : h ∈ C.euclideanDual := by
    rw [Submodule.mem_euclideanDual]
    intro c hc
    have hdot : c ⬝ᵥ h = ∑ i : Fin s, ∑ j : Fin (n i), c ⟨i, j⟩ * h ⟨i, j⟩ := by
      simp only [dotProduct]
      exact Fintype.sum_sigma (fun p : BlockCoord n ↦ c p * h p)
    have hsum_img :
        (∑ i : Fin s, ∑ j : Fin (n i), c ⟨i, j⟩ * h ⟨i, j⟩) =
          ∑ i ∈ Finset.univ.image cols, ∑ j : Fin (n i), c ⟨i, j⟩ * h ⟨i, j⟩ := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hh_outside i hi j, mul_zero]
    rw [hdot, hsum_img, Finset.sum_image (fun _ _ _ _ hcol ↦ cols.injective hcol)]
    have hcongr :
        (∑ k : Fin t, ∑ j : Fin (n (cols k)), c ⟨cols k, j⟩ * h ⟨cols k, j⟩) =
          φ (μ ⟨c, hc⟩) := by
      rw [hφ_expand (μ ⟨c, hc⟩)]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hh_col]
      rfl
    rw [hcongr]
    exact hφ_ker ⟨⟨c, hc⟩, rfl⟩
  exact ⟨h, hh_ne, hh_dual, hh_outside⟩

/-- If the block projection onto `t` blocks is not surjective on `C`, then the Euclidean dual
`C.euclideanDual` is nonzero. -/
theorem euclideanDual_ne_bot_of_not_surjective {F : Type*} [Field F] {s : ℕ} {n : Fin s → ℕ}
    {C : LinearCode F (BlockCoord n)} {t : ℕ} (cols : Fin t ↪ Fin s)
    (hsurj : ¬ Function.Surjective ((blockSubspaceProj F n cols).domRestrict C)) :
    C.euclideanDual ≠ ⊥ := by
  obtain ⟨h, hh_ne, hh_dual, _⟩ := exists_nonzero_dual_vec_of_not_surjective cols hsurj
  intro hbot
  rw [hbot, Submodule.mem_bot] at hh_dual
  exact hh_ne hh_dual

/-- **Lemma `surjective` (Section 5)**: if the block projection onto `t` blocks is not surjective
on `C`, then `piMinDist n C.euclideanDual ≤ t`. -/
theorem piMinDist_euclideanDual_le_of_not_surjective {F : Type*} [Field F] [DecidableEq F] {s : ℕ}
    {n : Fin s → ℕ} {C : LinearCode F (BlockCoord n)} {t : ℕ} (cols : Fin t ↪ Fin s)
    (hsurj : ¬ Function.Surjective ((blockSubspaceProj F n cols).domRestrict C)) :
    piMinDist n C.euclideanDual ≤ t := by
  obtain ⟨h, hh_ne, hh_dual, hh_outside⟩ := exists_nonzero_dual_vec_of_not_surjective cols hsurj
  have hwt : piWeight n h ≤ t := by
    rw [piWeight_eq_card]
    have hsub :
        Finset.univ.filter (fun i : Fin s ↦ (fun j : Fin (n i) ↦ h ⟨i, j⟩) ≠ 0) ⊆
          Finset.univ.image cols := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hnot
      exact hi (funext fun j ↦ hh_outside i hnot j)
    calc
      #{i : Fin s | (fun j : Fin (n i) ↦ h ⟨i, j⟩) ≠ 0}
        ≤ (Finset.univ.image cols).card := Finset.card_le_card hsub
      _ = t := by
          rw [Finset.card_image_of_injective Finset.univ cols.injective, Finset.card_univ,
            Fintype.card_fin]
  exact (piMinDist_le n hh_dual hh_ne).trans hwt

/-! ### Fiber Cardinality of Surjective Linear Maps -/

/-- **Lemma `coset` (Section 5)**: for any surjective `F`-linear map `f : A →ₗ[F] B` and any
`b : B`, the fiber `{a : A // f a = b}` has the same cardinality as `LinearMap.ker f`. -/
theorem card_fiber_eq_card_ker_of_surjective {F A B : Type*} [Field F]
    [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    (f : A →ₗ[F] B) (hf : Function.Surjective f) (b : B) :
    Nat.card {a : A // f a = b} = Nat.card (LinearMap.ker f) := by
  obtain ⟨a₀, ha₀⟩ := hf b
  let e : LinearMap.ker f ≃ {a : A // f a = b} :=
    { toFun := fun k ↦ ⟨a₀ + k.1, by rw [map_add, ha₀, LinearMap.mem_ker.mp k.2, add_zero]⟩
      invFun := fun a ↦ ⟨a.1 - a₀, by rw [LinearMap.mem_ker, map_sub, a.2, ha₀, sub_self]⟩
      left_inv := fun k ↦ Subtype.ext (add_sub_cancel_left a₀ k.1)
      right_inv := fun a ↦ Subtype.ext (add_sub_cancel a₀ a.1) }
  exact Nat.card_congr e.symm

/-- Finite-set version of `card_fiber_eq_card_ker_of_surjective`. -/
theorem finset_card_fiber_eq_card_ker_of_surjective {F A B : Type*} [Field F]
    [AddCommGroup A] [Module F A] [Fintype A] [AddCommGroup B] [Module F B] [DecidableEq B]
    (f : A →ₗ[F] B) (hf : Function.Surjective f) (b : B) :
    Finset.card (Finset.univ.filter fun a : A ↦ f a = b) = Nat.card (LinearMap.ker f) := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact card_fiber_eq_card_ker_of_surjective f hf b

/-! ### Characterization of `F`-Linear MOAs via Linear Independence of Columns -/

/-- The `F`-linear projection of a subspace `C ⊆ ∀ i : Fin s, E i` onto the `t` columns selected
by `cols : Fin t ↪ Fin s`. -/
@[expose] def extColsProj (F : Type*) [Semiring F] {s : ℕ} {E : Fin s → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)]
    (C : Submodule F (∀ i : Fin s, E i)) {t : ℕ} (cols : Fin t ↪ Fin s) :
    C →ₗ[F] (∀ k : Fin t, E (cols k)) where
  toFun c k := (c : ∀ i : Fin s, E i) (cols k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forward evaluation of `extColsProj`. -/
@[simp]
theorem extColsProj_apply (F : Type*) [Semiring F] {s : ℕ} {E : Fin s → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)]
    (C : Submodule F (∀ i : Fin s, E i)) {t : ℕ} (cols : Fin t ↪ Fin s)
    (c : C) (k : Fin t) :
    extColsProj F C cols c k = (c : ∀ i : Fin s, E i) (cols k) :=
  rfl

private noncomputable def rhoColsEquiv {F : Type*} [Field F] {s : ℕ} {n : Fin s → ℕ}
    {E : Fin s → Type*} [∀ i, Field (E i)] [∀ i, Algebra F (E i)]
    (b : ∀ i : Fin s, Module.Basis (Fin (n i)) F (E i)) {t : ℕ} (cols : Fin t ↪ Fin s) :
    (∀ k : Fin t, E (cols k)) ≃ₗ[F] (∀ k : Fin t, Fin (n (cols k)) → F) where
  toFun u k := coordMap (b (cols k)) (u k)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ map_smul _ _ _
  invFun v k := (coordMap (b (cols k))).symm (v k)
  left_inv _ := funext fun _ ↦ (coordMap (b _)).symm_apply_apply _
  right_inv _ := funext fun _ ↦ (coordMap (b _)).apply_symm_apply _

private lemma surjective_extColsProj_iff_blockSubspaceProj {F : Type*} [Field F] {s : ℕ}
    {n : Fin s → ℕ} {E : Fin s → Type*} [∀ i, Field (E i)] [∀ i, Algebra F (E i)]
    (b : ∀ i : Fin s, Module.Basis (Fin (n i)) F (E i))
    (C : Submodule F (∀ i : Fin s, E i)) {t : ℕ} (cols : Fin t ↪ Fin s) :
    Function.Surjective (extColsProj F C cols) ↔
      Function.Surjective
        ((blockSubspaceProj F n cols).domRestrict (C.map (rho b).toLinearMap)) := by
  let eC : C ≃ₗ[F] C.map (rho b).toLinearMap := (rho b).submoduleMap C
  let eW := rhoColsEquiv b cols
  have hcomm :
      ∀ c : C, (blockSubspaceProj F n cols).domRestrict (C.map (rho b).toLinearMap) (eC c) =
        eW (extColsProj F C cols c) := by
    intro c
    ext k j
    rfl
  constructor
  · intro hsurj w
    obtain ⟨c, hc⟩ := hsurj (eW.symm w)
    refine ⟨eC c, ?_⟩
    rw [hcomm, hc, eW.apply_symm_apply]
  · intro hsurj u
    obtain ⟨y, hy⟩ := hsurj (eW u)
    refine ⟨eC.symm y, eW.injective ?_⟩
    rw [← hcomm, eC.apply_symm_apply, hy]

private lemma surjective_blockSubspaceProj_iff_linearIndependent {F : Type*} [Field F] {s : ℕ}
    {n : Fin s → ℕ} {E : Fin s → Type*} [∀ i, Field (E i)] [∀ i, Algebra F (E i)]
    (b : ∀ i : Fin s, Module.Basis (Fin (n i)) F (E i))
    (C : Submodule F (∀ i : Fin s, E i)) {t : ℕ} (cols : Fin t ↪ Fin s) :
    Function.Surjective
        ((blockSubspaceProj F n cols).domRestrict (C.map (rho b).toLinearMap)) ↔
      LinearIndependent F
        (fun (p : (k : Fin t) × Fin (n (cols k))) (c : C) ↦
          rho b (c : ∀ i, E i) ⟨cols p.1, p.2⟩) := by
  classical
  let C' := C.map (rho b).toLinearMap
  let eC : C ≃ₗ[F] C' := (rho b).submoduleMap C
  let μ : C' →ₗ[F] (∀ k : Fin t, Fin (n (cols k)) → F) :=
    (blockSubspaceProj F n cols).domRestrict C'
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hsurj a hsum p₀
    let target : ∀ k : Fin t, Fin (n (cols k)) → F := blockBasisVec cols p₀.1 p₀.2
    obtain ⟨y, hy⟩ := hsurj target
    let c : C := eC.symm y
    have hcy : (eC c : BlockCoord n → F) = (y : BlockCoord n → F) :=
      congrArg Subtype.val (eC.apply_symm_apply y)
    have heval := congrFun hsum c
    rw [Finset.sum_apply, Pi.zero_apply] at heval
    have hterm :
        ∀ p : (k : Fin t) × Fin (n (cols k)),
          (a p • fun c' : C ↦ rho b (c' : ∀ i, E i) ⟨cols p.1, p.2⟩) c =
            a p * target p.1 p.2 := by
      intro p
      simp only [Pi.smul_apply, smul_eq_mul]
      congr 1
      have hp : rho b (c : ∀ i, E i) ⟨cols p.1, p.2⟩ = μ y p.1 p.2 := by
        change (eC c : BlockCoord n → F) ⟨cols p.1, p.2⟩ = (y : BlockCoord n → F) ⟨cols p.1, p.2⟩
        rw [hcy]
      rw [hp, hy]
    simp_rw [hterm] at heval
    rw [Finset.sum_eq_single p₀] at heval
    · simpa [target, blockBasisVec] using heval
    · intro p _ hp
      dsimp [target, blockBasisVec]
      by_cases hk : p.1 = p₀.1
      · by_cases hj : p.2 = hk ▸ p₀.2
        · exfalso
          apply hp
          rcases p with ⟨k, j⟩
          rcases p₀ with ⟨k₀, j₀⟩
          dsimp at hk hj
          subst hk; subst hj
          rfl
        · simp [hk, hj]
      · simp [hk]
    · intro hp₀; exact absurd (Finset.mem_univ p₀) hp₀
  · intro hli
    by_contra hsurj
    have hrange : LinearMap.range μ < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      exact hsurj (LinearMap.range_eq_top.mp htop)
    obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range μ) hrange
    let a : (k : Fin t) × Fin (n (cols k)) → F := fun p ↦ φ (blockBasisVec cols p.1 p.2)
    have ha_sum :
        ∑ p : (k : Fin t) × Fin (n (cols k)),
          a p • (fun c : C ↦ rho b (c : ∀ i, E i) ⟨cols p.1, p.2⟩) = 0 := by
      ext c
      rw [Finset.sum_apply, Pi.zero_apply]
      have hμc : μ (eC c) =
          ∑ k : Fin t, ∑ j : Fin (n (cols k)),
            rho b (c : ∀ i, E i) ⟨cols k, j⟩ • blockBasisVec cols k j := by
        symm
        exact sum_blockBasisVec cols (μ (eC c))
      have hzero : φ (μ (eC c)) = 0 := hφ_ker ⟨eC c, rfl⟩
      rw [hμc, map_sum] at hzero
      simp only [map_sum, map_smul, smul_eq_mul] at hzero
      rw [Fintype.sum_sigma (fun p : (k : Fin t) × Fin (n (cols k)) ↦
        (a p • fun c' : C ↦ rho b (c' : ∀ i, E i) ⟨cols p.1, p.2⟩) c)]
      simpa only [Pi.smul_apply, smul_eq_mul, a, mul_comm] using hzero
    have ha0 := hli a ha_sum
    apply hφ_ne
    refine LinearMap.ext fun u ↦ ?_
    rw [LinearMap.zero_apply]
    conv_lhs => rw [← sum_blockBasisVec cols u]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hp0 : a ⟨k, j⟩ = 0 := ha0 ⟨k, j⟩
    simp [a] at hp0
    simp [hp0]

private lemma surjective_extColsProj_of_isLinearMOA {F : Type*} [Field F] {s : ℕ}
    {E : Fin s → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)]
    [∀ i, Fintype (E i)] {C : Submodule F (∀ i : Fin s, E i)} {t : ℕ}
    (hC : IsLinearMOA F C t) (cols : Fin t ↪ Fin s) :
    Function.Surjective (extColsProj F C cols) := by
  classical
  intro u
  let instFinC : Fintype C := Fintype.ofFinite C
  have hmoa : @IsMixedOrthogonalArray C instFinC s E _
      (fun c : C ↦ (c : ∀ i : Fin s, E i)) t := hC
  have h1 :
      1 ≤ @subarrayIndex C instFinC s E _ (fun c : C ↦ (c : ∀ i : Fin s, E i)) t cols :=
    @IsMixedOrthogonalArray.one_le_subarrayIndex C instFinC ⟨0⟩ s E _
      (fun c : C ↦ (c : ∀ i : Fin s, E i)) t hmoa cols
  rw [← @IsMixedOrthogonalArray.card_filter_eq_subarrayIndex C instFinC ⟨0⟩ s E _ _
    (fun c : C ↦ (c : ∀ i : Fin s, E i)) t hmoa cols u, Finset.one_le_card] at h1
  obtain ⟨c, hc⟩ := h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
  exact ⟨c, hc⟩

private lemma isLinearMOA_of_surjective_extColsProj {F : Type*} [Field F] {s : ℕ}
    {E : Fin s → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)]
    [∀ i, Fintype (E i)] (C : Submodule F (∀ i : Fin s, E i)) (t : ℕ)
    (hsurj : ∀ cols : Fin t ↪ Fin s, Function.Surjective (extColsProj F C cols)) :
    IsLinearMOA F C t := by
  classical
  refine ⟨@Fintype.card_pos C (Fintype.ofFinite C) ⟨0⟩, fun _ ↦ Fintype.card_pos, fun cols u v ↦ ?_⟩
  let instFinC : Fintype C := Fintype.ofFinite C
  have hfiber :
      ∀ w : ∀ k : Fin t, E (cols k),
        @Finset.card C
            (@Finset.filter C (fun r : C ↦ (fun k ↦ (r : ∀ i, E i) (cols k)) = w) _
              (@Finset.univ C instFinC)) =
          Nat.card (LinearMap.ker (extColsProj F C cols)) := by
    intro w
    rw [← @Fintype.card_subtype C instFinC
          (fun r : C ↦ (fun k ↦ (r : ∀ i, E i) (cols k)) = w),
      ← Nat.card_eq_fintype_card]
    exact card_fiber_eq_card_ker_of_surjective (extColsProj F C cols) (hsurj cols) w
  exact (hfiber u).trans (hfiber v).symm

/-- **Theorem `ma20` (Section 5, block-column sufficiency)**: if for every `t`-column selection
`cols`, the union of the `t` block columns of `C` under `rho b` is `F`-linearly independent, then
`C` is an `F`-linear mixed orthogonal array of strength `t`. -/
theorem isLinearMOA_of_linearIndependent_blockCols {F : Type*} [Field F] {s : ℕ} {n : Fin s → ℕ}
    {E : Fin s → Type*} [∀ i, Field (E i)] [∀ i, Fintype (E i)] [∀ i, Algebra F (E i)]
    (b : ∀ i : Fin s, Module.Basis (Fin (n i)) F (E i))
    (C : Submodule F (∀ i : Fin s, E i)) (t : ℕ)
    (hind : ∀ cols : Fin t ↪ Fin s,
      LinearIndependent F
        (fun (p : (k : Fin t) × Fin (n (cols k))) (c : C) ↦
          rho b (c : ∀ i, E i) ⟨cols p.1, p.2⟩)) :
    IsLinearMOA F C t :=
  isLinearMOA_of_surjective_extColsProj C t fun cols ↦
    (surjective_extColsProj_iff_blockSubspaceProj b C cols).mpr
      ((surjective_blockSubspaceProj_iff_linearIndependent b C cols).mpr (hind cols))

/-- Converse direction of Theorem `ma20`: in an `F`-linear MOA `C` of strength `t`, for every
`t`-column selection `cols`, the union of the `t` block columns of `C` under `rho b` is
`F`-linearly independent. -/
theorem linearIndependent_blockCols_of_isLinearMOA {F : Type*} [Field F] {s : ℕ} {n : Fin s → ℕ}
    {E : Fin s → Type*} [∀ i, Field (E i)] [∀ i, Fintype (E i)] [∀ i, Algebra F (E i)]
    (b : ∀ i : Fin s, Module.Basis (Fin (n i)) F (E i))
    {C : Submodule F (∀ i : Fin s, E i)} {t : ℕ}
    (hC : IsLinearMOA F C t) (cols : Fin t ↪ Fin s) :
    LinearIndependent F
      (fun (p : (k : Fin t) × Fin (n (cols k))) (c : C) ↦
        rho b (c : ∀ i, E i) ⟨cols p.1, p.2⟩) := by
  rw [← surjective_blockSubspaceProj_iff_linearIndependent b C cols,
    ← surjective_extColsProj_iff_blockSubspaceProj b C cols]
  exact surjective_extColsProj_of_isLinearMOA hC cols

/-- **Sharp repair of Theorem `ma20` (block-column form)**: `C` is an `F`-linear MOA of strength
`t` if and only if for every `t`-column selection `cols`, the union of the `t` block columns of `C`
under `rho b` is `F`-linearly independent. -/
theorem isLinearMOA_iff_linearIndependent_blockCols {F : Type*} [Field F] {s : ℕ} {n : Fin s → ℕ}
    {E : Fin s → Type*} [∀ i, Field (E i)] [∀ i, Fintype (E i)] [∀ i, Algebra F (E i)]
    (b : ∀ i : Fin s, Module.Basis (Fin (n i)) F (E i))
    (C : Submodule F (∀ i : Fin s, E i)) (t : ℕ) :
    IsLinearMOA F C t ↔
      ∀ cols : Fin t ↪ Fin s,
        LinearIndependent F
          (fun (p : (k : Fin t) × Fin (n (cols k))) (c : C) ↦
            rho b (c : ∀ i, E i) ⟨cols p.1, p.2⟩) :=
  ⟨fun hC cols ↦ linearIndependent_blockCols_of_isLinearMOA b hC cols,
   fun hind ↦ isLinearMOA_of_linearIndependent_blockCols b C t hind⟩

/-- **Sharp repair of Theorem `ma20` (basis-free dual-functional form)**: `C` is an `F`-linear MOA
of strength `t` if and only if for every `t`-column selection `cols`, no nontrivial tuple of
`F`-linear functionals `φ k : E (cols k) →ₗ[F] F` vanishes identically on `C` via
`c ↦ ∑ k, φ k (c (cols k))`. -/
theorem isLinearMOA_iff_dualFunctional_indep {F : Type*} [Field F] {s : ℕ}
    {E : Fin s → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)]
    [∀ i, Fintype (E i)] (C : Submodule F (∀ i : Fin s, E i)) (t : ℕ) :
    IsLinearMOA F C t ↔
      ∀ (cols : Fin t ↪ Fin s) (φ : ∀ k : Fin t, E (cols k) →ₗ[F] F),
        (∀ c : C, ∑ k : Fin t, φ k ((c : ∀ i, E i) (cols k)) = 0) →
          ∀ k : Fin t, φ k = 0 := by
  classical
  constructor
  · intro hC cols φ hvan k₀
    ext x
    obtain ⟨c, hc⟩ := surjective_extColsProj_of_isLinearMOA hC cols
      (Pi.single (M := fun k : Fin t ↦ E (cols k)) k₀ x)
    have hc_k : ∀ k : Fin t, (c : ∀ i, E i) (cols k) =
        (Pi.single (M := fun k : Fin t ↦ E (cols k)) k₀ x) k :=
      fun k ↦ congrFun hc k
    have hsum := hvan c
    simp only [hc_k] at hsum
    rw [Finset.sum_eq_single k₀] at hsum
    · simpa only [Pi.single_eq_same, LinearMap.zero_apply] using hsum
    · intro k _ hk
      simp only [Pi.single_eq_of_ne hk, map_zero]
    · intro hk₀
      exact absurd (Finset.mem_univ k₀) hk₀
  · intro hind
    refine isLinearMOA_of_surjective_extColsProj C t fun cols ↦ ?_
    by_contra hnot
    have hrange : LinearMap.range (extColsProj F C cols) < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      exact hnot (LinearMap.range_eq_top.mp htop)
    obtain ⟨ψ, hψ_ne, hψ_ker⟩ :=
      Submodule.exists_le_ker_of_lt_top (LinearMap.range (extColsProj F C cols)) hrange
    let φ : ∀ k : Fin t, E (cols k) →ₗ[F] F :=
      fun k ↦ ψ.comp (LinearMap.single F (fun k ↦ E (cols k)) k)
    have hφ_van : ∀ c : C, ∑ k : Fin t, φ k ((c : ∀ i, E i) (cols k)) = 0 := by
      intro c
      have hdecomp :
          (∑ k : Fin t, LinearMap.single F (fun k ↦ E (cols k)) k ((c : ∀ i, E i) (cols k))) =
            extColsProj F C cols c := by
        ext k₀
        rw [Finset.sum_apply, extColsProj_apply]
        rw [Finset.sum_eq_single k₀]
        · simp
        · intro k _ hk
          simp [LinearMap.single_apply, Pi.single_eq_of_ne hk.symm]
        · intro hk₀
          exact absurd (Finset.mem_univ k₀) hk₀
      calc
        ∑ k : Fin t, φ k ((c : ∀ i, E i) (cols k))
          = ψ (∑ k : Fin t,
              LinearMap.single F (fun k ↦ E (cols k)) k ((c : ∀ i, E i) (cols k))) := by
              simp only [φ, LinearMap.comp_apply, map_sum]
        _ = ψ (extColsProj F C cols c) := by rw [hdecomp]
        _ = 0 := hψ_ker ⟨c, rfl⟩
    have hφ0 := hind cols φ hφ_van
    apply hψ_ne
    refine LinearMap.ext fun u ↦ ?_
    have hu : (∑ k : Fin t, LinearMap.single F (fun k ↦ E (cols k)) k (u k)) = u := by
      ext k₀
      rw [Finset.sum_apply, Finset.sum_eq_single k₀]
      · simp
      · intro k _ hk
        simp [LinearMap.single_apply, Pi.single_eq_of_ne hk.symm]
      · intro hk₀
        exact absurd (Finset.mem_univ k₀) hk₀
    calc
      ψ u = ψ (∑ k : Fin t, LinearMap.single F (fun k ↦ E (cols k)) k (u k)) := by rw [hu]
      _ = ∑ k : Fin t, φ k (u k) := by simp only [φ, LinearMap.comp_apply, map_sum]
      _ = 0 := Finset.sum_eq_zero fun k _ ↦ by simp [hφ0 k]
      _ = (0 : (∀ k : Fin t, E (cols k)) →ₗ[F] F) u := rfl

private lemma zmod2_pair_eq_zero {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {α : E} (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (a b : ZMod 2) (h : a • α + b • (1 : E) = 0) : a = 0 ∧ b = 0 := by
  have h2 : (1 : E) + 1 = 0 := by
    have hz : (1 + 1 : ZMod 2) • (1 : E) = 0 := by
      rw [show (1 + 1 : ZMod 2) = 0 by decide, zero_smul]
    simpa only [add_smul, one_smul] using hz
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exfalso; simp only [zero_smul, one_smul, zero_add] at h; exact one_ne_zero h
  · exfalso; simp only [one_smul, zero_smul, add_zero] at h; exact hα0 h
  · exfalso
    simp only [one_smul] at h
    have hα_eq : α = 1 := by
      calc
        α = α + (1 + 1) := by rw [h2, add_zero]
        _ = (α + 1) + 1 := (add_assoc α 1 1).symm
        _ = 1 := by rw [h, zero_add]
    exact hα1 hα_eq

/-- **Counterexample to the literal statement of Theorem 5.3**: when block
degrees exceed `1`, `𝔽_q`-linear independence of every `t` columns of `C` in `∏ E_i` does not
imply that `C` is an `𝔽_q`-linear MOA of strength `t`. Over `F = 𝔽_2`, for any `4`-element
extension field `E` (such as `𝔽_4`), the `1`-dimensional `𝔽_2`-subspace spanned by `(α, 1)`
(`α ∈ E \ {0, 1}`) has `2` rows and every `1` or `2` columns `𝔽_2`-linearly independent, yet
fails to be an MOA of strength `1` or `2`. -/
theorem counterexample_ma20_literal {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 2) E]
    (hcard4 : Fintype.card E = 4) :
    ∃ C : Submodule (ZMod 2) (Fin 2 → E),
      Nat.card C = 2 ∧
      (∀ cols : Fin 2 ↪ Fin 2,
        LinearIndependent (ZMod 2)
          (fun (k : Fin 2) (c : C) ↦ (c : Fin 2 → E) (cols k))) ∧
      (∀ cols : Fin 1 ↪ Fin 2,
        LinearIndependent (ZMod 2)
          (fun (k : Fin 1) (c : C) ↦ (c : Fin 2 → E) (cols k))) ∧
      ¬ IsLinearMOA (ZMod 2) C 2 ∧
      ¬ IsLinearMOA (ZMod 2) C 1 := by
  classical
  have hex_α : ∃ α : E, α ≠ 0 ∧ α ≠ 1 := by
    have hne : (Finset.univ \ ({0, 1} : Finset E)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : (Finset.univ : Finset E) ⊆ {0, 1} :=
        Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ, hcard4] at hle
      have hle2 : ({0, 1} : Finset E).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨α, hα⟩ := hne
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hα
    exact ⟨α, fun h0 ↦ hα.2 (Or.inl h0), fun h1 ↦ hα.2 (Or.inr h1)⟩
  obtain ⟨α, hα0, hα1⟩ := hex_α
  let v : Fin 2 → E := ![α, 1]
  let C : Submodule (ZMod 2) (Fin 2 → E) := Submodule.span (ZMod 2) {v}
  have hv_mem : v ∈ C := Submodule.subset_span (Set.mem_singleton v)
  let c₀ : C := ⟨v, hv_mem⟩
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 := congrFun h0 1
    simp [v] at h1
  have hcardC : Nat.card C = 2 := by
    let _ : Fintype C := Fintype.ofFinite C
    have hfin : Module.finrank (ZMod 2) C = 1 := finrank_span_singleton hv_ne
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2) (V := C),
      hfin, ZMod.card, pow_one]
  have h02 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have hind2 : ∀ cols : Fin 2 ↪ Fin 2,
      LinearIndependent (ZMod 2)
        (fun (k : Fin 2) (c : C) ↦ (c : Fin 2 → E) (cols k)) := by
    intro cols
    rw [Fintype.linearIndependent_iff]
    intro a hsum
    have heval := congrFun hsum c₀
    rw [Finset.sum_apply, Pi.zero_apply, Fin.sum_univ_two] at heval
    simp only [Pi.smul_apply] at heval
    have h01 : cols 0 ≠ cols 1 := fun h ↦ absurd (cols.injective h) (by decide)
    have hpair : a 0 = 0 ∧ a 1 = 0 := by
      rcases h02 (cols 0) with h0 | h0 <;> rcases h02 (cols 1) with h1 | h1
      · exact absurd (h0.trans h1.symm) h01
      · have hev : a 0 • α + a 1 • (1 : E) = 0 := by
          simpa only [c₀, v, h0, h1, Matrix.cons_val_zero, Matrix.cons_val_one] using heval
        exact zmod2_pair_eq_zero hα0 hα1 (a 0) (a 1) hev
      · have hev : a 1 • α + a 0 • (1 : E) = 0 := by
          rw [add_comm]
          simpa only [c₀, v, h0, h1, Matrix.cons_val_zero, Matrix.cons_val_one] using heval
        exact (zmod2_pair_eq_zero hα0 hα1 (a 1) (a 0) hev).symm
      · exact absurd (h0.trans h1.symm) h01
    intro k
    fin_cases k
    · exact hpair.1
    · exact hpair.2
  have hind1 : ∀ cols : Fin 1 ↪ Fin 2,
      LinearIndependent (ZMod 2)
        (fun (k : Fin 1) (c : C) ↦ (c : Fin 2 → E) (cols k)) := by
    intro cols
    rw [Fintype.linearIndependent_iff]
    intro a hsum k
    have hk0 : k = 0 := Fin.ext (by omega)
    subst hk0
    have heval := congrFun hsum c₀
    rw [Finset.sum_apply, Pi.zero_apply, Finset.univ_unique, Finset.sum_singleton] at heval
    simp only [Fin.default_eq_zero, Pi.smul_apply] at heval
    have hvcol_ne : v (cols 0) ≠ 0 := by
      rcases h02 (cols 0) with h0 | h0
      · simpa only [v, h0, Matrix.cons_val_zero] using hα0
      · simpa only [v, h0, Matrix.cons_val_one, Matrix.cons_val_fin_one] using one_ne_zero
    have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hz2 (a 0) with h | h
    · exact h
    · exfalso
      simp only [c₀, h, one_smul] at heval
      exact hvcol_ne heval
  have hnot1 : ¬ IsLinearMOA (ZMod 2) C 1 := by
    intro hmoa1
    let instFinC : Fintype C := Fintype.ofFinite C
    have hle := @IsMixedOrthogonalArray.prod_card_le_card C instFinC ⟨0⟩ 2
      (fun _ ↦ E) _ (fun c : C ↦ (c : Fin 2 → E)) 1 hmoa1
      (Fin.castLEEmb (by decide : 1 ≤ 2))
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, hcard4] at hle
    rw [← Nat.card_eq_fintype_card, hcardC] at hle
    omega
  have hnot2 : ¬ IsLinearMOA (ZMod 2) C 2 := by
    intro hmoa2
    let instFinC : Fintype C := Fintype.ofFinite C
    exact hnot1 (@IsMixedOrthogonalArray.isMixedOrthogonalArray_of_le C instFinC ⟨0⟩ 2
      (fun _ ↦ E) _ (fun c : C ↦ (c : Fin 2 → E)) 2 1 hmoa2
      (by decide) le_rfl)
  exact ⟨C, hcardC, hind2, hind1, hnot2, hnot1⟩

/-- Non-vacuous concrete witness for `counterexample_ma20_literal` instantiated at
`E = GaloisField 2 2`. -/
theorem exists_counterexample_ma20_literal :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 2) E),
      Fintype.card E = 4 ∧
      ∃ C : Submodule (ZMod 2) (Fin 2 → E),
        Nat.card C = 2 ∧
        (∀ cols : Fin 2 ↪ Fin 2,
          LinearIndependent (ZMod 2) (fun (k : Fin 2) (c : C) ↦ (c : Fin 2 → E) (cols k))) ∧
        (∀ cols : Fin 1 ↪ Fin 2,
          LinearIndependent (ZMod 2) (fun (k : Fin 1) (c : C) ↦ (c : Fin 2 → E) (cols k))) ∧
        ¬ IsLinearMOA (ZMod 2) C 2 ∧
        ¬ IsLinearMOA (ZMod 2) C 1 := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcard4 : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
    norm_num
  exact ⟨GaloisField 2 2, inferInstance, inferInstance, inferInstance, hcard4,
    counterexample_ma20_literal hcard4⟩

/-- Equation (16): for any `t`-column selection `cols` in an `F`-linear MOA `C` of
strength `t`, the kernel of the `t`-column projection has cardinality
`Nat.card C / ∏ k : Fin t, Fintype.card (E (cols k))`. -/
theorem card_ker_blockColsProj_eq_div {F : Type*} [Field F] {s : ℕ} {E : Fin s → Type*}
    [∀ i, Field (E i)] [∀ i, Fintype (E i)] [∀ i, Algebra F (E i)]
    {C : Submodule F (∀ i : Fin s, E i)} {t : ℕ}
    (hC : IsLinearMOA F C t) (cols : Fin t ↪ Fin s) :
    Nat.card (LinearMap.ker (extColsProj F C cols)) =
      Nat.card C / ∏ k : Fin t, Fintype.card (E (cols k)) := by
  classical
  let instFinC : Fintype C := Fintype.ofFinite C
  have hmoa : @IsMixedOrthogonalArray C instFinC s E _
      (fun c : C ↦ (c : ∀ i : Fin s, E i)) t := hC
  have hsurj : Function.Surjective (extColsProj F C cols) :=
    surjective_extColsProj_of_isLinearMOA hC cols
  rw [← card_fiber_eq_card_ker_of_surjective (extColsProj F C cols) hsurj 0,
    Nat.card_eq_fintype_card,
    @Fintype.card_subtype C instFinC (fun a : C ↦ extColsProj F C cols a = 0),
    @Nat.card_eq_fintype_card C instFinC,
    ← subarrayIndex_def (fun c : C ↦ (c : ∀ i : Fin s, E i)) cols]
  exact @IsMixedOrthogonalArray.card_filter_eq_subarrayIndex C instFinC ⟨0⟩ s E _ _
    (fun c : C ↦ (c : ∀ i : Fin s, E i)) t hmoa cols 0

/-- Single-extension specialization of Theorem `ma20` (`n i = 1` for all `i`): when every block has
degree `1` over `F` and every `t` columns embedded into an `F`-algebra `K` via
`ι : ∀ i, E i →ₐ[F] K` are `F`-linearly independent, `C` is an `F`-linear MOA of strength `t`. -/
theorem isLinearMOA_of_linearIndependent_cols {F : Type*} [Field F] {s : ℕ}
    {n : Fin s → ℕ} (hn : ∀ i, n i = 1) {E : Fin s → Type*}
    [∀ i, Field (E i)] [∀ i, Fintype (E i)] [∀ i, Algebra F (E i)]
    (b : ∀ i : Fin s, Module.Basis (Fin (n i)) F (E i))
    (C : Submodule F (∀ i : Fin s, E i)) (t : ℕ)
    {K : Type*} [Ring K] [Algebra F K] (ι : ∀ i : Fin s, E i →ₐ[F] K)
    (hind : ∀ cols : Fin t ↪ Fin s,
      LinearIndependent F (fun (k : Fin t) (c : C) ↦ ι (cols k) ((c : ∀ i, E i) (cols k)))) :
    IsLinearMOA F C t := by
  refine isLinearMOA_of_linearIndependent_blockCols b C t fun cols ↦ ?_
  rw [Fintype.linearIndependent_iff]
  intro a hsum p₀
  have halg_surj : ∀ i : Fin s, Function.Surjective (algebraMap F (E i)) := by
    intro i
    have _ : Finite F := Finite.of_injective _ (algebraMap F (E i)).injective
    let _ : Fintype F := Fintype.ofFinite F
    have hfin : Module.finrank F (E i) = 1 := by
      rw [Module.finrank_eq_card_basis (b i), Fintype.card_fin, hn i]
    have hcard : Fintype.card F = Fintype.card (E i) := by
      rw [Module.card_eq_pow_finrank (K := F) (V := E i), hfin, pow_one]
    exact ((Fintype.bijective_iff_injective_and_card (algebraMap F (E i))).mpr
      ⟨(algebraMap F (E i)).injective, hcard⟩).2
  have hunit : ∀ i : Fin s, coordMap (b i) 1 ⟨0, by simp [hn i]⟩ ≠ 0 := by
    intro i h0
    have h1 : coordMap (b i) (1 : E i) = 0 := by
      ext j
      have hj : j = ⟨0, by simp [hn i]⟩ := Fin.ext (by have := j.2; have := hn i; omega)
      subst hj
      exact h0
    exact one_ne_zero ((coordMap (b i)).injective (h1.trans (map_zero _).symm))
  let a' : Fin t → F := fun k ↦
    a ⟨k, ⟨0, by simp [hn (cols k)]⟩⟩ * coordMap (b (cols k)) 1 ⟨0, by simp [hn (cols k)]⟩
  have ha'_sum :
      ∑ k : Fin t, a' k • (fun c : C ↦ ι (cols k) ((c : ∀ i, E i) (cols k))) = 0 := by
    ext c
    rw [Finset.sum_apply, Pi.zero_apply]
    have heval := congrFun hsum c
    rw [Finset.sum_apply, Pi.zero_apply, Fintype.sum_sigma] at heval
    have hcongr :
        (∑ k : Fin t, (a' k • fun c' : C ↦ ι (cols k) ((c' : ∀ i, E i) (cols k))) c) =
          algebraMap F K
            (∑ k : Fin t, ∑ j : Fin (n (cols k)),
              (a ⟨k, j⟩ • fun c' : C ↦ rho b (c' : ∀ i, E i) ⟨cols k, j⟩) c) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have huniq :
          Finset.univ = ({⟨0, by simp [hn (cols k)]⟩} : Finset (Fin (n (cols k)))) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Fin.ext (by have := j.2; have := hn (cols k); omega)
      rw [huniq, Finset.sum_singleton]
      obtain ⟨r, hr⟩ := halg_surj (cols k) ((c : ∀ i, E i) (cols k))
      simp only [Pi.smul_apply, smul_eq_mul, rho_apply, a', ← hr,
        Algebra.algebraMap_eq_smul_one, map_smul, map_mul, map_one, smul_mul_assoc,
        mul_smul_comm, one_mul, smul_smul]
      congr 1
      ring
    rw [hcongr, heval, map_zero]
  have ha'0 := Fintype.linearIndependent_iff.mp (hind cols) a' ha'_sum p₀.1
  rcases p₀ with ⟨k, j⟩
  have hj_eq : j = ⟨0, by simp [hn (cols k)]⟩ :=
    Fin.ext (by have := j.2; have := hn (cols k); omega)
  subst hj_eq
  exact (mul_eq_zero.mp ha'0).resolve_right (hunit (cols k))

/-! ### Main Correspondence Theorems -/

/-- **Theorem `necessary-condition` (part 1)**: `rho b` restricts to an `F`-linear isomorphism
between an `F`-linear subspace `C` and the linear error-block code `C.map (rho b).toLinearMap`. -/
@[expose] noncomputable def isLinearMOAEquivCode {F : Type*} [Field F] {s : ℕ} {n : Fin s → ℕ}
    {E : Fin s → Type*} [∀ i, Field (E i)] [∀ i, Algebra F (E i)]
    (b : ∀ i : Fin s, Module.Basis (Fin (n i)) F (E i))
    (C : Submodule F (∀ i : Fin s, E i)) :
    C ≃ₗ[F] C.map (rho b).toLinearMap :=
  (rho b).submoduleMap C

/-- **Theorem `necessary-condition` (part 2)**: if `C` is an `F`-linear MOA of strength `t ≤ s`
whose image code has nonzero Euclidean dual, then
`t + 1 ≤ piMinDist n (C.map (rho b).toLinearMap).euclideanDual`. -/
theorem le_piMinDist_euclideanDual_of_isLinearMOA {F : Type*} [Field F] [DecidableEq F] {s : ℕ}
    {n : Fin s → ℕ} {E : Fin s → Type*}
    [∀ i, Field (E i)] [∀ i, Fintype (E i)] [∀ i, Algebra F (E i)]
    (b : ∀ i : Fin s, Module.Basis (Fin (n i)) F (E i))
    {C : Submodule F (∀ i : Fin s, E i)} {t : ℕ}
    (hC : IsLinearMOA F C t) (ht : t ≤ s)
    (hdual : (C.map (rho b).toLinearMap).euclideanDual ≠ ⊥) :
    t + 1 ≤ piMinDist n (C.map (rho b).toLinearMap).euclideanDual := by
  rw [le_piMinDist_iff n hdual]
  intro h hh_dual hh0
  by_contra! hlt
  have hwt : piWeight n h ≤ t := Nat.lt_succ_iff.mp hlt
  let S₀ : Finset (Fin s) :=
    Finset.univ.filter (fun i : Fin s ↦ (fun j : Fin (n i) ↦ h ⟨i, j⟩) ≠ 0)
  have hS₀_card : S₀.card ≤ t := by
    simpa only [S₀, piWeight_eq_card] using hwt
  obtain ⟨S, hS₀S, hScard⟩ := Finset.exists_superset_card_eq hS₀_card (by simpa using ht)
  let cols : Fin t ↪ Fin s :=
    ⟨fun k ↦ ((S.equivFinOfCardEq hScard).symm k).1,
      fun k₁ k₂ hk ↦ (S.equivFinOfCardEq hScard).symm.injective (Subtype.ext hk)⟩
  have hzero_out : ∀ i ∉ Finset.univ.image cols, ∀ j : Fin (n i), h ⟨i, j⟩ = 0 := by
    intro i hi j
    have hiS : i ∉ S := by
      intro hiS
      apply hi
      refine Finset.mem_image.mpr ⟨S.equivFinOfCardEq hScard ⟨i, hiS⟩, Finset.mem_univ _, ?_⟩
      exact congrArg Subtype.val ((S.equivFinOfCardEq hScard).symm_apply_apply ⟨i, hiS⟩)
    have hiS₀ : i ∉ S₀ := fun hmem ↦ hiS (hS₀S hmem)
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hiS₀
    exact congrFun hiS₀ j
  have hsurj :
      Function.Surjective
        ((blockSubspaceProj F n cols).domRestrict (C.map (rho b).toLinearMap)) :=
    (surjective_blockSubspaceProj_iff_linearIndependent b C cols).mpr
      (linearIndependent_blockCols_of_isLinearMOA b hC cols)
  apply hh0
  ext ⟨i, j⟩
  by_cases hi : i ∈ Finset.univ.image cols
  · obtain ⟨k₀, _, rfl⟩ := Finset.mem_image.mp hi
    let target : ∀ k : Fin t, Fin (n (cols k)) → F := blockBasisVec cols k₀ j
    obtain ⟨⟨v, hv⟩, hproj⟩ := hsurj target
    have hdot : v ⬝ᵥ h = 0 := (Submodule.mem_euclideanDual.mp hh_dual) v hv
    have hsum_eq : v ⬝ᵥ h = h ⟨cols k₀, j⟩ := by
      have h1 : v ⬝ᵥ h = ∑ i' : Fin s, ∑ j' : Fin (n i'), v ⟨i', j'⟩ * h ⟨i', j'⟩ := by
        simp only [dotProduct]
        exact Fintype.sum_sigma (fun p : BlockCoord n ↦ v p * h p)
      have h2 :
          (∑ i' : Fin s, ∑ j' : Fin (n i'), v ⟨i', j'⟩ * h ⟨i', j'⟩) =
            ∑ i' ∈ Finset.univ.image cols, ∑ j' : Fin (n i'), v ⟨i', j'⟩ * h ⟨i', j'⟩ := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i' _ hi' ↦ ?_
        refine Finset.sum_eq_zero fun j' _ ↦ ?_
        rw [hzero_out i' hi' j', mul_zero]
      rw [h1, h2, Finset.sum_image (fun _ _ _ _ hcol ↦ cols.injective hcol),
        Finset.sum_eq_single k₀]
      · rw [Finset.sum_eq_single j]
        · have hv0 : v ⟨cols k₀, j⟩ = 1 := by
            have := congrFun (congrFun hproj k₀) j
            simpa [target, blockBasisVec] using this
          rw [hv0, one_mul]
        · intro j' _ hj'
          have hv0 : v ⟨cols k₀, j'⟩ = 0 := by
            have := congrFun (congrFun hproj k₀) j'
            simpa [target, blockBasisVec, hj'] using this
          rw [hv0, zero_mul]
        · intro hj0; exact absurd (Finset.mem_univ j) hj0
      · intro k _ hk
        refine Finset.sum_eq_zero fun j' _ ↦ ?_
        have hv0 : v ⟨cols k, j'⟩ = 0 := by
          have := congrFun (congrFun hproj k) j'
          simpa [target, blockBasisVec, hk] using this
        rw [hv0, zero_mul]
      · intro hk0; exact absurd (Finset.mem_univ k₀) hk0
    rw [hsum_eq] at hdot
    exact hdot
  · exact hzero_out i hi j

/-- **Theorem `necessary-condition` (part 3)**: if `C` is an `F`-linear MOA of strength `t`
with `t + 1 ≤ s` and `C` does not have strength `t + 1`, then
`piMinDist n (C.map (rho b).toLinearMap).euclideanDual = t + 1`. -/
theorem piMinDist_euclideanDual_eq_of_isLinearMOA_not_succ {F : Type*} [Field F] [DecidableEq F]
    {s : ℕ} {n : Fin s → ℕ} {E : Fin s → Type*}
    [∀ i, Field (E i)] [∀ i, Fintype (E i)] [∀ i, Algebra F (E i)]
    (b : ∀ i : Fin s, Module.Basis (Fin (n i)) F (E i))
    {C : Submodule F (∀ i : Fin s, E i)} {t : ℕ}
    (hC : IsLinearMOA F C t) (ht1 : t + 1 ≤ s) (hnot : ¬ IsLinearMOA F C (t + 1)) :
    piMinDist n (C.map (rho b).toLinearMap).euclideanDual = t + 1 := by
  have hex_not_ind :
      ∃ cols : Fin (t + 1) ↪ Fin s,
        ¬ LinearIndependent F
          (fun (p : (k : Fin (t + 1)) × Fin (n (cols k))) (c : C) ↦
            rho b (c : ∀ i, E i) ⟨cols p.1, p.2⟩) := by
    by_contra hall
    push Not at hall
    exact hnot (isLinearMOA_of_linearIndependent_blockCols b C (t + 1) hall)
  obtain ⟨cols, hnot_ind⟩ := hex_not_ind
  have hnot_surj :
      ¬ Function.Surjective
        ((blockSubspaceProj F n cols).domRestrict (C.map (rho b).toLinearMap)) := by
    rwa [surjective_blockSubspaceProj_iff_linearIndependent b C cols]
  have hle : piMinDist n (C.map (rho b).toLinearMap).euclideanDual ≤ t + 1 :=
    piMinDist_euclideanDual_le_of_not_surjective cols hnot_surj
  have hdual : (C.map (rho b).toLinearMap).euclideanDual ≠ ⊥ :=
    euclideanDual_ne_bot_of_not_surjective cols hnot_surj
  have hge : t + 1 ≤ piMinDist n (C.map (rho b).toLinearMap).euclideanDual :=
    le_piMinDist_euclideanDual_of_isLinearMOA b hC (by omega) hdual
  exact le_antisymm hle hge

/-- **Theorem `th:so` (strength)**: for any `F`-linear error-block code
`C : TauCeti.LinearCode F (BlockCoord n)`, the preimage `C.map (rho b).symm.toLinearMap` is an
`F`-linear MOA of strength `piMinDist n C.euclideanDual - 1`. -/
theorem isLinearMOA_rho_symm_map {F : Type*} [Field F] [DecidableEq F] {s : ℕ}
    {n : Fin s → ℕ} {E : Fin s → Type*}
    [∀ i, Field (E i)] [∀ i, Fintype (E i)] [∀ i, Algebra F (E i)]
    (b : ∀ i : Fin s, Module.Basis (Fin (n i)) F (E i))
    (C : LinearCode F (BlockCoord n)) :
    IsLinearMOA F (C.map (rho b).symm.toLinearMap) (piMinDist n C.euclideanDual - 1) := by
  let C_E := C.map (rho b).symm.toLinearMap
  have hmap_eq : C_E.map (rho b).toLinearMap = C := by
    dsimp [C_E]
    rw [← Submodule.map_comp]
    have hcomp : (rho b).toLinearMap.comp (rho b).symm.toLinearMap = LinearMap.id := by
      ext u
      simp
    rw [hcomp, Submodule.map_id]
  refine isLinearMOA_of_linearIndependent_blockCols b C_E (piMinDist n C.euclideanDual - 1) ?_
  intro cols
  rw [← surjective_blockSubspaceProj_iff_linearIndependent b C_E cols, hmap_eq]
  by_contra hnot_surj
  have hle : piMinDist n C.euclideanDual ≤ piMinDist n C.euclideanDual - 1 :=
    piMinDist_euclideanDual_le_of_not_surjective cols hnot_surj
  have hdual : C.euclideanDual ≠ ⊥ :=
    euclideanDual_ne_bot_of_not_surjective cols hnot_surj
  have hpos : 0 < piMinDist n C.euclideanDual :=
    (piMinDist_pos_iff n C.euclideanDual).mpr hdual
  omega

/-- **Theorem `th:so` (cardinality)**: the preimage `C.map (rho b).symm.toLinearMap` has
cardinality `Fintype.card F ^ Module.finrank F C`. -/
theorem natCard_rho_symm_map {F : Type*} [Field F] [Fintype F] {s : ℕ} {n : Fin s → ℕ}
    {E : Fin s → Type*} [∀ i, Field (E i)] [∀ i, Algebra F (E i)]
    (b : ∀ i : Fin s, Module.Basis (Fin (n i)) F (E i))
    (C : LinearCode F (BlockCoord n)) :
    Nat.card (C.map (rho b).symm.toLinearMap) = Fintype.card F ^ Module.finrank F C := by
  let _ : Fintype C := Fintype.ofFinite C
  have hequiv : C ≃ₗ[F] C.map (rho b).symm.toLinearMap := (rho b).symm.submoduleMap C
  rw [← Nat.card_congr hequiv.toEquiv, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := F) (V := C)]

end Papers.arxiv_2603_18568
