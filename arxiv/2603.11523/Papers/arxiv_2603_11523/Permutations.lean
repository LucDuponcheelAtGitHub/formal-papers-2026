module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingen Pan, "Strict Optimality of Frequency
   and Distribution Estimation Under Local Differential Privacy", arXiv:2603.11523 (v2),
   https://arxiv.org/abs/2603.11523v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2603_11523.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Permutation-Matrix Conjugation Averaging (`arXiv:2603.11523v2`)

This module formalizes column-permutation matrices $Z_\sigma$ and Lemma `lem:perm_A`
(`usenix.tex:335-344`) of Mingen Pan, *"Strict Optimality of Frequency and Distribution Estimation
Under Local Differential Privacy"* (`arXiv:2603.11523v2`).

## Main declarations
- `permColMatrix`: column-permutation matrix $Z_\sigma \in \mathbb{R}^{d \times d}$ satisfying
  $(A Z_\sigma)_{o, x} = A_{o, \sigma(x)}$ and $Z_\sigma^T Z_\sigma = Z_\sigma Z_\sigma^T = I_d$.
- `perm_conj_avg` (`lem:perm_A`): uniform permutation average
  $\frac{1}{d!} \sum_{\sigma \in S_d} Z_\sigma^T A Z_\sigma = (a - b) I_d + b J_d$.

## Source correspondence
- `usenix.tex` lines 334–344 (`arXiv:2603.11523v2`).

## Formalization Notes
None.
-/

public section

open scoped BigOperators Matrix Nat

namespace Papers.arxiv_2603_11523

section PermutationMatrices

variable {d : ℕ}

/-- Permutation matrix $Z_\sigma \in \mathbb{R}^{d \times d}$ satisfying
$(A Z_\sigma)_{o, x} = A_{o, \sigma(x)}$ (`Z σ = (σ⁻¹).permMatrix ℝ`). -/
noncomputable def permColMatrix (σ : Equiv.Perm (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (σ⁻¹).permMatrix ℝ

private lemma transpose_permColMatrix_apply (σ : Equiv.Perm (Fin d)) (x z : Fin d) :
    (permColMatrix σ)ᵀ x z = if z = σ x then 1 else 0 := by
  dsimp only [permColMatrix]
  rw [Matrix.transpose_permMatrix, inv_inv, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  simp [eq_comm]

private lemma permColMatrix_apply (σ : Equiv.Perm (Fin d)) (z x : Fin d) :
    permColMatrix σ z x = if z = σ x then 1 else 0 := by
  simpa [Matrix.transpose_apply] using transpose_permColMatrix_apply σ x z

/-- Left multiplication by `(permColMatrix σ)ᵀ` permutes rows by `σ`. -/
@[simp, grind =]
lemma transpose_permColMatrix_mul_left_apply {C : Type*} (B : Matrix (Fin d) C ℝ)
    (σ : Equiv.Perm (Fin d)) (x : Fin d) (c : C) :
    ((permColMatrix σ)ᵀ * B) x c = B (σ x) c := by
  rw [Matrix.mul_apply]
  simp only [transpose_permColMatrix_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Multiplication on the right by `permColMatrix σ` permutes columns by `σ`. -/
@[simp, grind =]
lemma mul_permColMatrix_apply {R : Type*} (A : Matrix R (Fin d) ℝ)
    (σ : Equiv.Perm (Fin d)) (o : R) (x : Fin d) :
    (A * permColMatrix σ) o x = A o (σ x) := by
  rw [Matrix.mul_apply]
  simp only [permColMatrix_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- Conjugation by `permColMatrix σ` evaluates at `(σ x, σ y)`. -/
@[grind =]
lemma transpose_permColMatrix_mul_apply (A : Matrix (Fin d) (Fin d) ℝ)
    (σ : Equiv.Perm (Fin d)) (x y : Fin d) :
    ((permColMatrix σ)ᵀ * A * permColMatrix σ) x y = A (σ x) (σ y) := by
  rw [Matrix.mul_assoc, transpose_permColMatrix_mul_left_apply, mul_permColMatrix_apply]

/-- Orthogonality of `permColMatrix σ`: `Zᵀ * Z = 1`. -/
@[simp]
lemma transpose_permColMatrix_mul_self (σ : Equiv.Perm (Fin d)) :
    (permColMatrix σ)ᵀ * permColMatrix σ = 1 := by
  ext x y
  have h := transpose_permColMatrix_mul_apply (1 : Matrix (Fin d) (Fin d) ℝ) σ x y
  simp only [Matrix.mul_one, Matrix.one_apply, σ.injective.eq_iff] at h
  simpa [Matrix.one_apply] using h

/-- Orthogonality of `permColMatrix σ`: `Z * Zᵀ = 1`. -/
@[simp]
lemma permColMatrix_mul_transpose (σ : Equiv.Perm (Fin d)) :
    permColMatrix σ * (permColMatrix σ)ᵀ = 1 := by
  ext x y
  have hinv := transpose_permColMatrix_mul_self (σ⁻¹)
  have htr : permColMatrix σ = (permColMatrix σ⁻¹)ᵀ := by
    dsimp only [permColMatrix]
    rw [Matrix.transpose_permMatrix, inv_inv]
  simpa [htr] using congr_fun (congr_fun hinv x) y

private lemma card_perm_eval_eq (x i : Fin d) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin d) ↦ σ x = i).card = (d - 1)! := by
  let τ : Equiv.Perm (Fin d) := Equiv.swap i x
  let S₀ := Finset.univ.filter fun σ : Equiv.Perm (Fin d) ↦ σ x = x
  have hbij1 : (Finset.univ.filter fun σ : Equiv.Perm (Fin d) ↦ σ x = i).card = S₀.card := by
    refine Finset.card_bij (fun σ _ ↦ τ * σ) ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      exact ⟨Finset.mem_univ _, by simp [Equiv.Perm.mul_apply, hσ.2, τ]⟩
    · intro σ₁ _ σ₂ _ h
      exact mul_left_cancel h
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      refine ⟨τ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp [Equiv.Perm.mul_apply, hσ.2, τ]
      · simp [← mul_assoc, τ]
  have hcard_ne : Fintype.card {a : Fin d // a ≠ x} = d - 1 := by
    simp [Fintype.card_subtype_compl]
  have hS₀ : S₀.card = Fintype.card (Equiv.Perm {a : Fin d // a ≠ x}) := by
    refine Finset.card_bij (fun σ hσ ↦
      { toFun := fun a ↦
          ⟨σ a.1, fun hax ↦ a.2 (σ.injective (hax.trans (Finset.mem_filter.mp hσ).2.symm))⟩
        invFun := fun a ↦
          ⟨σ⁻¹ a.1, fun hax ↦
            a.2 (((Equiv.symm_apply_eq σ).mp hax).trans (Finset.mem_filter.mp hσ).2)⟩
        left_inv := fun a ↦ Subtype.ext (σ.left_inv a.1)
        right_inv := fun a ↦ Subtype.ext (σ.right_inv a.1) }) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro σ₁ hσ₁ σ₂ hσ₂ h
      refine Equiv.Perm.ext fun a ↦ ?_
      by_cases hax : a = x
      · subst hax
        exact (Finset.mem_filter.mp hσ₁).2.trans (Finset.mem_filter.mp hσ₂).2.symm
      · exact congrArg Subtype.val (Equiv.Perm.congr_fun h ⟨a, hax⟩)
    · intro ρ _
      refine ⟨
        { toFun := fun a ↦ if h : a = x then x else (ρ ⟨a, h⟩).1
          invFun := fun a ↦ if h : a = x then x else (ρ⁻¹ ⟨a, h⟩).1
          left_inv := fun a ↦ by
            dsimp only
            by_cases h : a = x
            · simp [h]
            · rw [dite_eq_right (fun ha ↦ absurd ha h),
                dite_eq_right (fun ha ↦ absurd ha (ρ ⟨a, h⟩).2)]
              exact congrArg Subtype.val (ρ.left_inv ⟨a, h⟩)
          right_inv := fun a ↦ by
            dsimp only
            by_cases h : a = x
            · simp [h]
            · rw [dite_eq_right (fun ha ↦ absurd ha h),
                dite_eq_right (fun ha ↦ absurd ha (ρ⁻¹ ⟨a, h⟩).2)]
              exact congrArg Subtype.val (ρ.right_inv ⟨a, h⟩) },
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
      refine Equiv.Perm.ext fun a ↦ Subtype.ext ?_
      exact dite_eq_right fun ha ↦ absurd ha a.2
  rw [hbij1, hS₀, Fintype.card_perm, hcard_ne]

private def restrictPermTwo {x y : Fin d}
    (σ : {σ : Equiv.Perm (Fin d) // σ x = x ∧ σ y = y}) :
    Equiv.Perm {a : Fin d // a ≠ x ∧ a ≠ y} where
  toFun a := ⟨σ.1 a.1,
    fun hax ↦ a.2.1 (σ.1.injective (hax.trans σ.2.1.symm)),
    fun hay ↦ a.2.2 (σ.1.injective (hay.trans σ.2.2.symm))⟩
  invFun a := ⟨σ.1⁻¹ a.1,
    fun hax ↦ a.2.1 (((Equiv.symm_apply_eq σ.1).mp hax).trans σ.2.1),
    fun hay ↦ a.2.2 (((Equiv.symm_apply_eq σ.1).mp hay).trans σ.2.2)⟩
  left_inv a := Subtype.ext (σ.1.left_inv a.1)
  right_inv a := Subtype.ext (σ.1.right_inv a.1)

private def extendPermTwo {x y : Fin d}
    (ρ : Equiv.Perm {a : Fin d // a ≠ x ∧ a ≠ y}) :
    {σ : Equiv.Perm (Fin d) // σ x = x ∧ σ y = y} :=
  ⟨Equiv.Perm.ofSubtype ρ,
    Equiv.Perm.ofSubtype_apply_of_not_mem ρ (fun h ↦ h.1 rfl),
    Equiv.Perm.ofSubtype_apply_of_not_mem ρ (fun h ↦ h.2 rfl)⟩

private lemma card_perm_eval_pair_eq {x y i j : Fin d} (hxy : x ≠ y) (hij : i ≠ j) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin d) ↦ σ x = i ∧ σ y = j).card = (d - 2)! := by
  let S₀ := Finset.univ.filter fun σ : Equiv.Perm (Fin d) ↦ σ x = x ∧ σ y = y
  have hbij0 :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin d) ↦ σ x = i ∧ σ y = j).card = S₀.card := by
    let τ₁ : Equiv.Perm (Fin d) := Equiv.swap i x
    let τ₂ : Equiv.Perm (Fin d) := Equiv.swap (τ₁ j) y
    have hτ₁_j_ne_x : τ₁ j ≠ x := by
      intro heq
      have h2 : τ₁ j = τ₁ i := by simpa [τ₁] using heq
      exact hij.symm (τ₁.injective h2)
    have hτ₂x : τ₂ x = x := Equiv.swap_apply_of_ne_of_ne hτ₁_j_ne_x.symm hxy
    have hτ₁_self : ∀ z : Fin d, τ₁ (τ₁ z) = z := fun z ↦ by simp [τ₁]
    have hτ₂_self : ∀ z : Fin d, τ₂ (τ₂ z) = z := fun z ↦ by simp [τ₂]
    refine Finset.card_bij (fun σ _ ↦ τ₂ * τ₁ * σ) ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · simp [Equiv.Perm.mul_apply, hσ.2.1, τ₁, hτ₂x]
      · simp [Equiv.Perm.mul_apply, hσ.2.2, τ₂]
    · intro σ₁ _ σ₂ _ h
      exact mul_left_cancel h
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      refine ⟨τ₁ * τ₂ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · simp [Equiv.Perm.mul_apply, hσ.2.1, hτ₂x, τ₁]
      · simp [Equiv.Perm.mul_apply, hσ.2.2, τ₂, hτ₁_self]
      · ext z
        simp [Equiv.Perm.mul_apply, hτ₁_self, hτ₂_self]
  have hcard_ne : Fintype.card {a : Fin d // a ≠ x ∧ a ≠ y} = d - 2 := by
    have hsub : {a : Fin d // a ≠ x ∧ a ≠ y} ≃ {a : {b : Fin d // b ≠ x} // a.1 ≠ y} :=
      { toFun := fun a ↦ ⟨⟨a.1, a.2.1⟩, a.2.2⟩
        invFun := fun a ↦ ⟨a.1.1, a.1.2, a.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hsub2 : {a : {b : Fin d // b ≠ x} // a.1 ≠ y} ≃
        {a : {b : Fin d // b ≠ x} // a ≠ ⟨y, hxy.symm⟩} :=
      { toFun := fun a ↦ ⟨a.1, fun heq ↦ a.2 (congrArg Subtype.val heq)⟩
        invFun := fun a ↦ ⟨a.1, fun heq ↦ a.2 (Subtype.ext heq)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hx : Fintype.card {b : Fin d // b ≠ x} = d - 1 := by
      simp [Fintype.card_subtype_compl]
    have hy : Fintype.card {a : {b : Fin d // b ≠ x} // a ≠ ⟨y, hxy.symm⟩} =
        Fintype.card {b : Fin d // b ≠ x} - 1 := by
      simp [Fintype.card_subtype_compl]
    rw [Fintype.card_congr (hsub.trans hsub2), hy, hx]
    omega
  have heq_type : {σ : Equiv.Perm (Fin d) // σ x = x ∧ σ y = y} ≃
      Equiv.Perm {a : Fin d // a ≠ x ∧ a ≠ y} :=
    { toFun := restrictPermTwo
      invFun := extendPermTwo
      left_inv := fun σ ↦ Subtype.ext (Equiv.Perm.ext fun a ↦ by
        dsimp only [extendPermTwo]
        by_cases hax : a ≠ x
        · by_cases hay : a ≠ y
          · exact Equiv.Perm.ofSubtype_apply_of_mem (p := fun b : Fin d ↦ b ≠ x ∧ b ≠ y)
              (restrictPermTwo σ) ⟨hax, hay⟩
          · have hnot : ¬ (a ≠ x ∧ a ≠ y) := fun h ↦ hay h.2
            rw [Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun b : Fin d ↦ b ≠ x ∧ b ≠ y)
              (restrictPermTwo σ) hnot]
            have hya : a = y := not_not.mp hay
            rw [hya, σ.2.2]
        · have hnot : ¬ (a ≠ x ∧ a ≠ y) := fun h ↦ hax h.1
          rw [Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun b : Fin d ↦ b ≠ x ∧ b ≠ y)
            (restrictPermTwo σ) hnot]
          have hxa : a = x := not_not.mp hax
          rw [hxa, σ.2.1])
      right_inv := fun ρ ↦ Equiv.Perm.ext fun a ↦ Subtype.ext <| by
        exact Equiv.Perm.ofSubtype_apply_of_mem (p := fun b : Fin d ↦ b ≠ x ∧ b ≠ y) ρ a.2 }
  have hS₀ : S₀.card = Fintype.card {σ : Equiv.Perm (Fin d) // σ x = x ∧ σ y = y} := by
    simpa [S₀] using (Fintype.card_subtype (fun σ : Equiv.Perm (Fin d) ↦ σ x = x ∧ σ y = y)).symm
  rw [hbij0, hS₀, Fintype.card_congr heq_type, Fintype.card_perm, hcard_ne]

/-- Lemma (`lem:perm_A`, `usenix.tex:335`): For any $d \times d$ matrix $A$ with $d \ge 2$,
averaging $Z_\sigma^T A Z_\sigma$ over all $D = d!$ permutations $\sigma \in S_d$ yields
$(a - b) I_d + b J_d$, where $a = \frac{1}{d} \sum_i A_{i, i}$ and
$b = \frac{1}{d(d - 1)} \sum_{i \ne j} A_{i, j}$. -/
theorem perm_conj_avg (hd : 2 ≤ d) (A : Matrix (Fin d) (Fin d) ℝ) :
    let D : ℝ := (Nat.factorial d : ℝ)
    let a : ℝ := (∑ i : Fin d, A i i) / d
    let b : ℝ := (∑ i : Fin d, ∑ j : Fin d, if i = j then 0 else A i j) / (d * (d - 1 : ℕ))
    (1 / D) • ∑ σ : Equiv.Perm (Fin d), (permColMatrix σ)ᵀ * A * permColMatrix σ =
      (a - b) • (1 : Matrix (Fin d) (Fin d) ℝ) + b • allOnesMat d d := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd1_pos : (0 : ℝ) < (d - 1 : ℕ) := by
    have : 1 ≤ d - 1 := Nat.le_sub_of_add_le hd
    positivity
  have hD_eq1 : (Nat.factorial d : ℝ) = (d : ℝ) * (Nat.factorial (d - 1) : ℝ) := by
    have hnat : d.factorial = d * (d - 1).factorial := by
      cases d with
      | zero => omega
      | succ k => simp [Nat.factorial_succ]
    exact_mod_cast hnat
  have hD_eq2 : (Nat.factorial d : ℝ) =
      (d : ℝ) * ((d - 1 : ℕ) : ℝ) * (Nat.factorial (d - 2) : ℝ) := by
    have hnat : d.factorial = d * (d - 1) * (d - 2).factorial := by
      rcases exists_add_of_le hd with ⟨k, rfl⟩
      rw [show 2 + k = k + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
      simp; ring
    exact_mod_cast hnat
  ext x y
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul,
    transpose_permColMatrix_mul_apply, Matrix.one_apply, allOnesMat_apply, mul_one]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have hfib : ∑ σ : Equiv.Perm (Fin d), A (σ x) (σ x) =
        ∑ i : Fin d, ((Finset.univ.filter fun σ : Equiv.Perm (Fin d) ↦ σ x = i).card : ℝ) *
          A i i := by
      have h := Finset.sum_fiberwise (s := (Finset.univ : Finset (Equiv.Perm (Fin d))))
        (g := fun σ ↦ σ x) (f := fun σ ↦ A (σ x) (σ x))
      rw [← h]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]]
      simp [nsmul_eq_mul]
    rw [hfib]
    simp_rw [card_perm_eval_eq, ← Finset.mul_sum]
    rw [hD_eq1]
    field_simp [hd_pos.ne', (Nat.cast_pos.mpr (Nat.factorial_pos (d - 1))).ne']
    ring
  · simp only [hxy, ↓reduceIte, mul_zero, zero_add]
    have hfib : ∑ σ : Equiv.Perm (Fin d), A (σ x) (σ y) =
        ∑ p : Fin d × Fin d,
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin d) ↦ σ x = p.1 ∧ σ y = p.2).card : ℝ) *
            A p.1 p.2 := by
      have h := Finset.sum_fiberwise (s := (Finset.univ : Finset (Equiv.Perm (Fin d))))
        (g := fun σ ↦ (σ x, σ y)) (f := fun σ ↦ A (σ x) (σ y))
      rw [← h]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hsub : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d) ↦ (σ x, σ y) = p),
          A (σ x) (σ y) = A p.1 p.2 := fun σ hσ ↦ by
        have hp := (Finset.mem_filter.mp hσ).2
        rw [Prod.ext_iff] at hp
        rw [show σ x = p.1 from hp.1, show σ y = p.2 from hp.2]
      rw [Finset.sum_congr rfl hsub]
      simp [Prod.ext_iff, nsmul_eq_mul]
    rw [hfib, Fintype.sum_prod_type]
    have hdiag : ∀ i : Fin d,
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin d) ↦ σ x = i ∧ σ y = i).card : ℝ) = 0 :=
      fun i ↦ by
        have hempty : Finset.univ.filter (fun σ : Equiv.Perm (Fin d) ↦ σ x = i ∧ σ y = i) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro σ _ ⟨h1, h2⟩
          exact hxy (σ.injective (h1.trans h2.symm))
        simp [hempty]
    have hterms : ∀ i j : Fin d,
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin d) ↦ σ x = i ∧ σ y = j).card : ℝ) *
          A i j =
          ((Nat.factorial (d - 2) : ℝ)) * (if i = j then 0 else A i j) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [hdiag i]
      · simp [hij, card_perm_eval_pair_eq hxy hij]
    simp_rw [hterms, ← Finset.mul_sum]
    rw [hD_eq2]
    field_simp [hd_pos.ne', hd1_pos.ne', (Nat.cast_pos.mpr (Nat.factorial_pos (d - 2))).ne']

end PermutationMatrices

end Papers.arxiv_2603_11523
