module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amílcar Branquinho, Ana Foulquié-Moreno,
   Manuel Mañas, "Spectral theory for Markov chains with transition matrix admitting a
   stochastic bidiagonal factorization", arXiv:2601.10890, https://arxiv.org/abs/2601.10890.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10890.Defs

/-!
# Positive and Normalized Bidiagonal Factorizations

Normalization of positive bidiagonal factorizations (PBFs), leading principal truncations,
strict positivity within the band, irreducibility of banded matrices admitting a PBF, and
diagonal similarity invariance for both semi-infinite and finite banded matrices. All
declarations are proved under standard Lean axioms.

## Main declarations

* Normalization (semi-infinite and finite): `PosBidiagFactorization.toNormPosBidiagFactorization`,
  `NormPosBidiagFactorization.toPosBidiagFactorizationOfDiagFactor`,
  `NormPosBidiagFactorization.toPosBidiagFactorization`, `exists_posBidiagFactorization_iff_norm`,
  `FinPosBidiagFactorization.toFinNormPosBidiagFactorization`,
  `FinNormPosBidiagFactorization.toFinPosBidiagFactorizationOfDiagFactor`,
  `FinNormPosBidiagFactorization.toFinPosBidiagFactorization`,
  `exists_finPosBidiagFactorization_iff_norm`.
* Truncations: `NormPosBidiagFactorization.truncMat`, `PosBidiagFactorization.truncMat`.
* Band positivity & irreducibility: `PosBidiagFactorization.entry_pos_of_band`,
  `NormPosBidiagFactorization.entry_pos_of_band`, `FinPosBidiagFactorization.entry_pos_of_band`,
  `FinNormPosBidiagFactorization.entry_pos_of_band`,
  `PosBidiagFactorization.exists_semiPow_entry_pos`,
  `NormPosBidiagFactorization.exists_semiPow_entry_pos`,
  `FinPosBidiagFactorization.exists_pow_entry_pos`,
  `FinNormPosBidiagFactorization.exists_pow_entry_pos`.
* Diagonal similarity invariance: `FinPosBidiagFactorization.diagConj`,
  `FinNormPosBidiagFactorization.smul_diagConj`, `FinPosBidiagFactorization.smul_diagConj`.
-/

public section

namespace Papers.arxiv_2601_10890

open ProbabilityTheory Function
open scoped BigOperators

/-! ### Private algebraic helpers -/

private lemma take_succ_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) {k : ℕ} (hk : k < n) :
    (List.ofFn f).take (k + 1) = (List.ofFn f).take k ++ [f ⟨k, hk⟩] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hk)]
  simp

private lemma take_ofFn_self {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.ofFn f).take n = List.ofFn f :=
  List.take_of_length_le (by simp)

private lemma prod_filter_lt_zero {n : ℕ} (g : Fin n → ℝ) :
    (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < 0), g r) = 1 := by
  simp

private lemma prod_filter_lt_all {n : ℕ} (g : Fin n → ℝ) :
    (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < n), g r) = ∏ r : Fin n, g r := by
  congr 1; ext r; simp

private lemma prod_filter_lt_succ {n : ℕ} (g : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < k + 1), g r) =
      (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < k), g r) * g ⟨k, hk⟩ := by
  have hmem : (⟨k, hk⟩ : Fin n) ∉ Finset.univ.filter (fun r : Fin n ↦ r.1 < k) := by simp
  have hset : Finset.univ.filter (fun r : Fin n ↦ r.1 < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun r : Fin n ↦ r.1 < k)) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  rw [hset, Finset.prod_insert hmem, mul_comm]

private lemma prod_ite_zero_eq {n : ℕ} (hn : 0 < n) (x : ℝ) :
    (∏ r : Fin n, if r.1 = 0 then x else 1) = x := by
  rw [Finset.prod_eq_single (⟨0, hn⟩ : Fin n)]
  · simp
  · intro r _ hr; split_ifs with h
    · exact absurd (Fin.ext h) hr
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma semiDiag_onesVec : semiDiag onesVec = semiOne := by
  ext i j; simp [semiDiag_apply, semiOne_apply, onesVec_apply]

private lemma semiMul_isRowFinite_ofFn_lower {p : ℕ} {L : Fin p → ℕ → ℕ → ℝ}
    (hL : ∀ r, IsPosLowerBidiag (L r)) :
    ∀ A ∈ List.ofFn L, Kernel.IsRowFiniteMatrix A := fun A hA ↦ by
  rcases List.mem_ofFn.mp hA with ⟨r, rfl⟩; exact (hL r).isRowFiniteMatrix

private lemma inv_diagonal_of_pos {N : ℕ} {h : Fin (N + 1) → ℝ} (hh : ∀ i, 0 < h i) :
    (Matrix.diagonal h)⁻¹ = Matrix.diagonal (fun i ↦ (h i)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.diagonal_mul_diagonal]
  have h1 : (fun i ↦ (h i)⁻¹ * h i) = fun _ ↦ (1 : ℝ) :=
    funext fun i ↦ inv_mul_cancel₀ (ne_of_gt (hh i))
  rw [h1, Matrix.diagonal_one]

private lemma diagonal_mul_inv_of_pos {N : ℕ} {h : Fin (N + 1) → ℝ} (hh : ∀ i, 0 < h i) :
    Matrix.diagonal h * (Matrix.diagonal h)⁻¹ = 1 := by
  rw [inv_diagonal_of_pos hh, Matrix.diagonal_mul_diagonal]
  have h1 : (fun i ↦ h i * (h i)⁻¹) = fun _ ↦ (1 : ℝ) :=
    funext fun i ↦ mul_inv_cancel₀ (ne_of_gt (hh i))
  rw [h1, Matrix.diagonal_one]

/-- Every entry of a finite positive lower bidiagonal matrix is nonnegative. -/
theorem IsFinPosLowerBidiag.nonneg {N : ℕ} {L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hL : IsFinPosLowerBidiag L) (i j : Fin (N + 1)) : 0 ≤ L i j := by
  by_cases h1 : i.1 = j.1
  · have : i = j := Fin.ext h1; subst this; exact le_of_lt (hL.1 i)
  · by_cases h2 : i.1 = j.1 + 1
    · have hj : j.1 < N := by omega
      have hpos := hL.2.1 ⟨j.1, hj⟩
      have hjeq : (⟨j.1, hj⟩ : Fin N).castSucc = j := Fin.ext rfl
      have hieq : (⟨j.1, hj⟩ : Fin N).succ = i := Fin.ext h2.symm
      rw [hieq, hjeq] at hpos; exact le_of_lt hpos
    · rw [hL.2.2 i j h1 h2]

/-- Every entry of a finite positive upper bidiagonal matrix is nonnegative. -/
theorem IsFinPosUpperBidiag.nonneg {N : ℕ} {U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hU : IsFinPosUpperBidiag U) (i j : Fin (N + 1)) : 0 ≤ U i j := by
  by_cases h1 : i.1 = j.1
  · have : i = j := Fin.ext h1; subst this; exact le_of_lt (hU.1 i)
  · by_cases h2 : j.1 = i.1 + 1
    · have hi : i.1 < N := by omega
      have hpos := hU.2.1 ⟨i.1, hi⟩
      have hieq : (⟨i.1, hi⟩ : Fin N).castSucc = i := Fin.ext rfl
      have hjeq : (⟨i.1, hi⟩ : Fin N).succ = j := Fin.ext h2.symm
      rw [hieq, hjeq] at hpos; exact le_of_lt hpos
    · rw [hU.2.2 i j h1 h2]

/-! ### 1. Normalization of positive bidiagonal factorizations -/

/-- Left and right multiplication of a positive lower bidiagonal matrix by positive diagonals
preserves positive lower bidiagonality. -/
theorem isPosLowerBidiag_diag_mul_diag {L : ℕ → ℕ → ℝ} (hL : IsPosLowerBidiag L)
    {d₁ d₂ : ℕ → ℝ} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ i, 0 < d₂ i) :
    IsPosLowerBidiag (semiMul (semiDiag d₁) (semiMul L (semiDiag d₂))) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j h1 h2 ↦ ?_⟩
  · rw [semiDiag_mul, semiMul_diag]; exact mul_pos (hd₁ i) (mul_pos (hL.1 i) (hd₂ i))
  · rw [semiDiag_mul, semiMul_diag]; exact mul_pos (hd₁ (i + 1)) (mul_pos (hL.2.1 i) (hd₂ i))
  · rw [semiDiag_mul, semiMul_diag, hL.2.2 i j h1 h2]; simp

/-- Left and right multiplication of a positive upper bidiagonal matrix by positive diagonals
preserves positive upper bidiagonality. -/
theorem isPosUpperBidiag_diag_mul_diag {U : ℕ → ℕ → ℝ} (hU : IsPosUpperBidiag U)
    {d₁ d₂ : ℕ → ℝ} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ i, 0 < d₂ i) :
    IsPosUpperBidiag (semiMul (semiDiag d₁) (semiMul U (semiDiag d₂))) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j h1 h2 ↦ ?_⟩
  · rw [semiDiag_mul, semiMul_diag]; exact mul_pos (hd₁ i) (mul_pos (hU.1 i) (hd₂ i))
  · rw [semiDiag_mul, semiMul_diag]; exact mul_pos (hd₁ i) (mul_pos (hU.2.1 i) (hd₂ (i + 1)))
  · rw [semiDiag_mul, semiMul_diag, hU.2.2 i j h1 h2]; simp

/-- Single-factor normalization of a semi-infinite positive lower bidiagonal matrix:
`L = L̃ * δ(diag L)` with `L̃` normalized positive lower bidiagonal. -/
theorem IsPosLowerBidiag.eq_norm_mul_diag {L : ℕ → ℕ → ℝ} (hL : IsPosLowerBidiag L) :
    IsNormPosLowerBidiag (semiMul L (semiDiag (fun i ↦ (L i i)⁻¹))) ∧
      L = semiMul (semiMul L (semiDiag (fun i ↦ (L i i)⁻¹))) (semiDiag (fun i ↦ L i i)) := by
  refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_, fun i j h1 h2 ↦ ?_⟩, ?_⟩
  · rw [semiMul_diag]; exact mul_inv_cancel₀ (ne_of_gt (hL.1 i))
  · rw [semiMul_diag]; exact mul_pos (hL.2.1 i) (inv_pos.mpr (hL.1 i))
  · rw [semiMul_diag, hL.2.2 i j h1 h2, zero_mul]
  · ext i j; rw [semiMul_diag, semiMul_diag, mul_assoc, inv_mul_cancel₀ (ne_of_gt (hL.1 j)),
      mul_one]

/-- Single-factor normalization of a semi-infinite positive upper bidiagonal matrix:
`U = δ(diag U) * Ũ` with `Ũ` normalized positive upper bidiagonal. -/
theorem IsPosUpperBidiag.eq_diag_mul_norm {U : ℕ → ℕ → ℝ} (hU : IsPosUpperBidiag U) :
    IsNormPosUpperBidiag (semiMul (semiDiag (fun i ↦ (U i i)⁻¹)) U) ∧
      U = semiMul (semiDiag (fun i ↦ U i i)) (semiMul (semiDiag (fun i ↦ (U i i)⁻¹)) U) := by
  refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_, fun i j h1 h2 ↦ ?_⟩, ?_⟩
  · rw [semiDiag_mul]; exact inv_mul_cancel₀ (ne_of_gt (hU.1 i))
  · rw [semiDiag_mul]; exact mul_pos (inv_pos.mpr (hU.1 i)) (hU.2.1 i)
  · rw [semiDiag_mul, hU.2.2 i j h1 h2, mul_zero]
  · ext i j; rw [semiDiag_mul, semiDiag_mul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt (hU.1 i)),
      one_mul]

/-- Conjugation of a normalized positive lower bidiagonal matrix by a positive diagonal preserves
normalized positive lower bidiagonality. -/
theorem isNormPosLowerBidiag_diag_conj {L : ℕ → ℕ → ℝ} (hL : IsNormPosLowerBidiag L)
    {d : ℕ → ℝ} (hd : ∀ i, 0 < d i) :
    IsNormPosLowerBidiag (semiMul (semiDiag d) (semiMul L (semiDiag (fun i ↦ (d i)⁻¹)))) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j h1 h2 ↦ ?_⟩
  · rw [semiDiag_mul, semiMul_diag, hL.1 i, one_mul, mul_inv_cancel₀ (ne_of_gt (hd i))]
  · rw [semiDiag_mul, semiMul_diag]
    exact mul_pos (hd (i + 1)) (mul_pos (hL.2.1 i) (inv_pos.mpr (hd i)))
  · rw [semiDiag_mul, semiMul_diag, hL.2.2 i j h1 h2]; simp

/-- Conjugation of a normalized positive upper bidiagonal matrix by a positive diagonal preserves
normalized positive upper bidiagonality. -/
theorem isNormPosUpperBidiag_diag_conj {U : ℕ → ℕ → ℝ} (hU : IsNormPosUpperBidiag U)
    {d : ℕ → ℝ} (hd : ∀ i, 0 < d i) :
    IsNormPosUpperBidiag (semiMul (semiDiag (fun i ↦ (d i)⁻¹)) (semiMul U (semiDiag d))) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j h1 h2 ↦ ?_⟩
  · rw [semiDiag_mul, semiMul_diag, hU.1 i, one_mul, inv_mul_cancel₀ (ne_of_gt (hd i))]
  · rw [semiDiag_mul, semiMul_diag]
    exact mul_pos (inv_pos.mpr (hd i)) (mul_pos (hU.2.1 i) (hd (i + 1)))
  · rw [semiDiag_mul, semiMul_diag, hU.2.2 i j h1 h2]; simp

private lemma semiLower_diag_pull {p : ℕ} {A B : Fin p → ℕ → ℕ → ℝ} {D : ℕ → ℕ → ℝ}
    (hA : ∀ r, Kernel.IsRowFiniteMatrix (A r)) (hB : ∀ r, Kernel.IsRowFiniteMatrix (B r))
    (hD0 : D 0 = onesVec)
    (hstep : ∀ r : Fin p,
      semiMul (B r) (semiDiag (D (r.1 + 1))) = semiMul (semiDiag (D r.1)) (A r)) :
    ∀ k ≤ p,
      semiMul (semiListProd ((List.ofFn B).take k)) (semiDiag (D k)) =
        semiListProd ((List.ofFn A).take k)
  | 0, _ => by simp [semiDiag_onesVec, hD0]
  | k + 1, hk => by
    have hk' : k < p := Nat.lt_of_succ_le hk
    have hfinB : ∀ M ∈ (List.ofFn B).take k, Kernel.IsRowFiniteMatrix M := fun M hM ↦ by
      rcases List.mem_ofFn.mp (List.mem_of_mem_take hM) with ⟨r, rfl⟩; exact hB r
    have hfinA : ∀ M ∈ (List.ofFn A).take k, Kernel.IsRowFiniteMatrix M := fun M hM ↦ by
      rcases List.mem_ofFn.mp (List.mem_of_mem_take hM) with ⟨r, rfl⟩; exact hA r
    rw [take_succ_ofFn B hk', take_succ_ofFn A hk', semiListProd_append _ _ hfinB,
      semiListProd_append _ _ hfinA, semiListProd_singleton, semiListProd_singleton,
      semiMul_assoc (semiListProd_isRowFiniteMatrix _ hfinB) (hB ⟨k, hk'⟩),
      hstep ⟨k, hk'⟩,
      ← semiMul_assoc (semiListProd_isRowFiniteMatrix _ hfinB) (isRowFiniteMatrix_semiDiag _),
      semiLower_diag_pull hA hB hD0 hstep k (Nat.le_of_lt hk')]

/-- Diagonal-pulling identity for a reversed product of semi-infinite row-finite matrices. -/
theorem semiUpper_diag_pull {q : ℕ} {A B : Fin q → ℕ → ℕ → ℝ} {D : ℕ → ℕ → ℝ}
    (hA : ∀ s, Kernel.IsRowFiniteMatrix (A s)) (hB : ∀ s, Kernel.IsRowFiniteMatrix (B s))
    (hD0 : D 0 = onesVec)
    (hstep : ∀ s : Fin q,
      semiMul (semiDiag (D (s.1 + 1))) (B s) = semiMul (A s) (semiDiag (D s.1))) :
    ∀ k ≤ q,
      semiMul (semiDiag (D k)) (semiListProd ((List.ofFn B).take k).reverse) =
        semiListProd ((List.ofFn A).take k).reverse
  | 0, _ => by simp [semiDiag_onesVec, hD0]
  | k + 1, hk => by
    have hk' : k < q := Nat.lt_of_succ_le hk
    rw [take_succ_ofFn B hk', take_succ_ofFn A hk', List.reverse_append, List.reverse_append,
      List.reverse_singleton, List.reverse_singleton, List.singleton_append, List.singleton_append,
      semiListProd_cons, semiListProd_cons,
      ← semiMul_assoc (isRowFiniteMatrix_semiDiag _) (hB ⟨k, hk'⟩),
      hstep ⟨k, hk'⟩,
      semiMul_assoc (hA ⟨k, hk'⟩) (isRowFiniteMatrix_semiDiag _),
      semiUpper_diag_pull hA hB hD0 hstep k (Nat.le_of_lt hk')]

/-- Every semi-infinite positive bidiagonal factorization `T = ℒ_1 ⋯ ℒ_p 𝒰_q ⋯ 𝒰_1` can be
written in normalized form `T = L_1 ⋯ L_p Δ U_q ⋯ U_1`. -/
noncomputable def PosBidiagFactorization.toNormPosBidiagFactorization {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) : NormPosBidiagFactorization p q T :=
  let prefL : ℕ → ℕ → ℝ := fun k i ↦
    ∏ r ∈ Finset.univ.filter (fun r : Fin p ↦ r.1 < k), F.L r i i
  let prefU : ℕ → ℕ → ℝ := fun k i ↦
    ∏ s ∈ Finset.univ.filter (fun s : Fin q ↦ s.1 < k), F.U s i i
  let L' : Fin p → ℕ → ℕ → ℝ := fun r ↦
    semiMul (semiDiag (prefL r.1))
      (semiMul (semiMul (F.L r) (semiDiag (fun i ↦ (F.L r i i)⁻¹)))
        (semiDiag (fun i ↦ (prefL r.1 i)⁻¹)))
  let U' : Fin q → ℕ → ℕ → ℝ := fun s ↦
    semiMul (semiDiag (fun i ↦ (prefU s.1 i)⁻¹))
      (semiMul (semiMul (semiDiag (fun i ↦ (F.U s i i)⁻¹)) (F.U s))
        (semiDiag (prefU s.1)))
  have hprefL_pos : ∀ k i, 0 < prefL k i := fun k i ↦ Finset.prod_pos fun r _ ↦ (F.hL r).1 i
  have hprefU_pos : ∀ k i, 0 < prefU k i := fun k i ↦ Finset.prod_pos fun s _ ↦ (F.hU s).1 i
  have hL' : ∀ r, IsNormPosLowerBidiag (L' r) := fun r ↦
    isNormPosLowerBidiag_diag_conj (F.hL r).eq_norm_mul_diag.1 (hprefL_pos r.1)
  have hU' : ∀ s, IsNormPosUpperBidiag (U' s) := fun s ↦
    isNormPosUpperBidiag_diag_conj (F.hU s).eq_diag_mul_norm.1 (hprefU_pos s.1)
  { L := L'
    Δ := fun i ↦ prefL p i * prefU q i
    U := U'
    hL := hL'
    hΔ := fun i ↦ mul_pos (hprefL_pos p i) (hprefU_pos q i)
    hU := hU'
    factor_eq := by
      have hLpull := semiLower_diag_pull (A := F.L) (B := L') (D := prefL)
        (fun r ↦ (F.hL r).isRowFiniteMatrix)
        (fun r ↦ (hL' r).isPosLowerBidiag.isRowFiniteMatrix)
        (funext fun i ↦ prod_filter_lt_zero (fun r ↦ F.L r i i))
        (fun r ↦ by
          ext i j
          dsimp only [L', prefL]
          rw [semiMul_diag, semiDiag_mul, semiMul_diag, semiMul_diag, semiDiag_mul,
            prod_filter_lt_succ (fun r' ↦ F.L r' j j) r.2]
          have h1 : F.L r j j ≠ 0 := ne_of_gt ((F.hL r).1 j)
          have h2 : prefL r.1 j ≠ 0 := ne_of_gt (hprefL_pos r.1 j)
          dsimp only [prefL] at h2; field_simp [h1, h2]) p le_rfl
      have hUpull := semiUpper_diag_pull (A := F.U) (B := U') (D := prefU)
        (fun s ↦ (F.hU s).isRowFiniteMatrix)
        (fun s ↦ (hU' s).isPosUpperBidiag.isRowFiniteMatrix)
        (funext fun i ↦ prod_filter_lt_zero (fun s ↦ F.U s i i))
        (fun s ↦ by
          ext i j
          dsimp only [U', prefU]
          rw [semiDiag_mul, semiDiag_mul, semiMul_diag, semiDiag_mul, semiMul_diag,
            prod_filter_lt_succ (fun s' ↦ F.U s' i i) s.2]
          have h1 : F.U s i i ≠ 0 := ne_of_gt ((F.hU s).1 i)
          have h2 : prefU s.1 i ≠ 0 := ne_of_gt (hprefU_pos s.1 i)
          dsimp only [prefU] at h2; field_simp [h1, h2]) q le_rfl
      rw [take_ofFn_self, take_ofFn_self] at hLpull hUpull
      rw [F.factor_eq, ← hLpull, ← hUpull]
      have hfinL' : Kernel.IsRowFiniteMatrix (semiListProd (List.ofFn L')) :=
        semiListProd_isRowFiniteMatrix _
          (semiMul_isRowFinite_ofFn_lower fun r ↦ (hL' r).isPosLowerBidiag)
      rw [semiMul_assoc hfinL' (isRowFiniteMatrix_semiDiag _),
        ← semiMul_assoc (isRowFiniteMatrix_semiDiag _) (isRowFiniteMatrix_semiDiag _),
        semiDiag_mul_semiDiag] }

/-- Any factorization `Δ = Δ_1 ⋯ Δ_p ∇_q ⋯ ∇_1` into positive diagonals converts a normalized
positive bidiagonal factorization into a positive bidiagonal factorization. -/
noncomputable def NormPosBidiagFactorization.toPosBidiagFactorizationOfDiagFactor {p q : ℕ}
    {T : ℕ → ℕ → ℝ} (F : NormPosBidiagFactorization p q T)
    (dL : Fin p → ℕ → ℝ) (dU : Fin q → ℕ → ℝ)
    (hdL : ∀ r i, 0 < dL r i) (hdU : ∀ s i, 0 < dU s i)
    (hΔ : ∀ i, F.Δ i = (∏ r : Fin p, dL r i) * (∏ s : Fin q, dU s i)) :
    PosBidiagFactorization p q T :=
  let prefL : ℕ → ℕ → ℝ := fun k i ↦
    ∏ r ∈ Finset.univ.filter (fun r : Fin p ↦ r.1 < k), dL r i
  let prefU : ℕ → ℕ → ℝ := fun k i ↦
    ∏ s ∈ Finset.univ.filter (fun s : Fin q ↦ s.1 < k), dU s i
  let L' : Fin p → ℕ → ℕ → ℝ := fun r ↦
    semiMul (semiDiag (fun i ↦ (prefL r.1 i)⁻¹))
      (semiMul (F.L r) (semiDiag (prefL (r.1 + 1))))
  let U' : Fin q → ℕ → ℕ → ℝ := fun s ↦
    semiMul (semiDiag (prefU (s.1 + 1)))
      (semiMul (F.U s) (semiDiag (fun i ↦ (prefU s.1 i)⁻¹)))
  have hprefL_pos : ∀ k i, 0 < prefL k i := fun k i ↦ Finset.prod_pos fun r _ ↦ hdL r i
  have hprefU_pos : ∀ k i, 0 < prefU k i := fun k i ↦ Finset.prod_pos fun s _ ↦ hdU s i
  have hL' : ∀ r, IsPosLowerBidiag (L' r) := fun r ↦
    isPosLowerBidiag_diag_mul_diag (F.hL r).isPosLowerBidiag
      (fun i ↦ inv_pos.mpr (hprefL_pos r.1 i)) (hprefL_pos (r.1 + 1))
  have hU' : ∀ s, IsPosUpperBidiag (U' s) := fun s ↦
    isPosUpperBidiag_diag_mul_diag (F.hU s).isPosUpperBidiag
      (hprefU_pos (s.1 + 1)) (fun i ↦ inv_pos.mpr (hprefU_pos s.1 i))
  { L := L'
    U := U'
    hL := hL'
    hU := hU'
    factor_eq := by
      have hLpull := semiLower_diag_pull (A := L') (B := F.L) (D := prefL)
        (fun r ↦ (hL' r).isRowFiniteMatrix)
        (fun r ↦ (F.hL r).isPosLowerBidiag.isRowFiniteMatrix)
        (funext fun i ↦ prod_filter_lt_zero (fun r ↦ dL r i))
        (fun r ↦ by
          ext i j
          dsimp only [L']
          rw [semiMul_diag, semiDiag_mul, semiDiag_mul, semiMul_diag, ← mul_assoc,
            mul_inv_cancel₀ (ne_of_gt (hprefL_pos r.1 i)), one_mul]) p le_rfl
      have hUpull := semiUpper_diag_pull (A := U') (B := F.U) (D := prefU)
        (fun s ↦ (hU' s).isRowFiniteMatrix)
        (fun s ↦ (F.hU s).isPosUpperBidiag.isRowFiniteMatrix)
        (funext fun i ↦ prod_filter_lt_zero (fun s ↦ dU s i))
        (fun s ↦ by
          ext i j
          dsimp only [U']
          rw [semiDiag_mul, semiMul_diag, semiDiag_mul, semiMul_diag, mul_assoc, mul_assoc,
            inv_mul_cancel₀ (ne_of_gt (hprefU_pos s.1 j)), mul_one]) q le_rfl
      rw [take_ofFn_self, take_ofFn_self] at hLpull hUpull
      have hΔeq : semiDiag F.Δ = semiMul (semiDiag (prefL p)) (semiDiag (prefU q)) := by
        rw [semiDiag_mul_semiDiag]; congr 1; ext i
        dsimp only [prefL, prefU]
        rw [hΔ i, prod_filter_lt_all, prod_filter_lt_all]
      have hfinL : Kernel.IsRowFiniteMatrix (semiListProd (List.ofFn F.L)) :=
        semiListProd_isRowFiniteMatrix _
          (semiMul_isRowFinite_ofFn_lower fun r ↦ (F.hL r).isPosLowerBidiag)
      rw [F.factor_eq, hΔeq,
        semiMul_assoc (isRowFiniteMatrix_semiDiag _) (isRowFiniteMatrix_semiDiag _),
        ← semiMul_assoc hfinL (isRowFiniteMatrix_semiDiag _), hLpull, hUpull] }

/-- Default conversion from a normalized positive bidiagonal factorization to a positive
bidiagonal factorization when `0 < p ∨ 0 < q`. -/
noncomputable def NormPosBidiagFactorization.toPosBidiagFactorization {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hpq : 0 < p ∨ 0 < q) :
    PosBidiagFactorization p q T :=
  if hp : 0 < p then
    F.toPosBidiagFactorizationOfDiagFactor
      (fun r i ↦ if r.1 = 0 then F.Δ i else 1) (fun _ _ ↦ 1)
      (fun r i ↦ by by_cases h : r.1 = 0 <;> simp [h, F.hΔ i]) (fun _ _ ↦ zero_lt_one)
      (fun i ↦ by simp [prod_ite_zero_eq hp])
  else
    have hq : 0 < q := hpq.resolve_left hp
    F.toPosBidiagFactorizationOfDiagFactor
      (fun _ _ ↦ 1) (fun s i ↦ if s.1 = 0 then F.Δ i else 1)
      (fun _ _ ↦ zero_lt_one) (fun s i ↦ by by_cases h : s.1 = 0 <;> simp [h, F.hΔ i])
      (fun i ↦ by simp [prod_ite_zero_eq hq])

/-- A semi-infinite matrix admits a `(p, q)` positive bidiagonal factorization if and only if it
admits a normalized `(p, q)` positive bidiagonal factorization (when `0 < p ∨ 0 < q`). -/
theorem exists_posBidiagFactorization_iff_norm {p q : ℕ} (hpq : 0 < p ∨ 0 < q) (T : ℕ → ℕ → ℝ) :
    Nonempty (PosBidiagFactorization p q T) ↔ Nonempty (NormPosBidiagFactorization p q T) :=
  ⟨fun ⟨F⟩ ↦ ⟨F.toNormPosBidiagFactorization⟩, fun ⟨F⟩ ↦ ⟨F.toPosBidiagFactorization hpq⟩⟩

/-! #### Finite normalization -/

/-- Left and right multiplication of a finite positive lower bidiagonal matrix by positive
diagonals preserves positive lower bidiagonality. -/
theorem isFinPosLowerBidiag_diag_mul_diag {N : ℕ} {L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hL : IsFinPosLowerBidiag L) {d₁ d₂ : Fin (N + 1) → ℝ}
    (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ i, 0 < d₂ i) :
    IsFinPosLowerBidiag (Matrix.diagonal d₁ * L * Matrix.diagonal d₂) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j h1 h2 ↦ ?_⟩
  · simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact mul_pos (mul_pos (hd₁ i) (hL.1 i)) (hd₂ i)
  · simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact mul_pos (mul_pos (hd₁ i.succ) (hL.2.1 i)) (hd₂ i.castSucc)
  · simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, hL.2.2 i j h1 h2, mul_zero, zero_mul]

/-- Left and right multiplication of a finite positive upper bidiagonal matrix by positive
diagonals preserves positive upper bidiagonality. -/
theorem isFinPosUpperBidiag_diag_mul_diag {N : ℕ} {U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hU : IsFinPosUpperBidiag U) {d₁ d₂ : Fin (N + 1) → ℝ}
    (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ i, 0 < d₂ i) :
    IsFinPosUpperBidiag (Matrix.diagonal d₁ * U * Matrix.diagonal d₂) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j h1 h2 ↦ ?_⟩
  · simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact mul_pos (mul_pos (hd₁ i) (hU.1 i)) (hd₂ i)
  · simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact mul_pos (mul_pos (hd₁ i.castSucc) (hU.2.1 i)) (hd₂ i.succ)
  · simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, hU.2.2 i j h1 h2, mul_zero, zero_mul]

/-- Conjugation of a finite normalized positive lower bidiagonal matrix by a positive diagonal
preserves normalized positive lower bidiagonality. -/
theorem isFinNormPosLowerBidiag_diag_conj {N : ℕ} {L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hL : IsFinNormPosLowerBidiag L) {d : Fin (N + 1) → ℝ} (hd : ∀ i, 0 < d i) :
    IsFinNormPosLowerBidiag (Matrix.diagonal d * L * Matrix.diagonal (fun i ↦ (d i)⁻¹)) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j h1 h2 ↦ ?_⟩
  · simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, hL.1 i, mul_one]
    exact mul_inv_cancel₀ (ne_of_gt (hd i))
  · simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact mul_pos (mul_pos (hd i.succ) (hL.2.1 i)) (inv_pos.mpr (hd i.castSucc))
  · simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, hL.2.2 i j h1 h2, mul_zero, zero_mul]

/-- Conjugation of a finite normalized positive upper bidiagonal matrix by a positive diagonal
preserves normalized positive upper bidiagonality. -/
theorem isFinNormPosUpperBidiag_diag_conj {N : ℕ} {U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hU : IsFinNormPosUpperBidiag U) {d : Fin (N + 1) → ℝ} (hd : ∀ i, 0 < d i) :
    IsFinNormPosUpperBidiag (Matrix.diagonal (fun i ↦ (d i)⁻¹) * U * Matrix.diagonal d) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j h1 h2 ↦ ?_⟩
  · simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, hU.1 i, mul_one]
    exact inv_mul_cancel₀ (ne_of_gt (hd i))
  · simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact mul_pos (mul_pos (inv_pos.mpr (hd i.castSucc)) (hU.2.1 i)) (hd i.succ)
  · simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, hU.2.2 i j h1 h2, mul_zero, zero_mul]

private lemma finLower_diag_pull {N p : ℕ}
    {A B : Fin p → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {D : ℕ → Fin (N + 1) → ℝ}
    (hD0 : D 0 = fun _ ↦ 1)
    (hstep : ∀ r : Fin p, B r * Matrix.diagonal (D (r.1 + 1)) = Matrix.diagonal (D r.1) * A r) :
    ∀ k ≤ p,
      ((List.ofFn B).take k).prod * Matrix.diagonal (D k) = ((List.ofFn A).take k).prod
  | 0, _ => by simp [hD0]
  | k + 1, hk => by
    have hk' : k < p := Nat.lt_of_succ_le hk
    rw [take_succ_ofFn B hk', take_succ_ofFn A hk', List.prod_append, List.prod_append,
      List.prod_singleton, List.prod_singleton, Matrix.mul_assoc, hstep ⟨k, hk'⟩,
      ← Matrix.mul_assoc, finLower_diag_pull hD0 hstep k (Nat.le_of_lt hk')]

/-- Diagonal-pulling identity for a reversed product of finite matrices. -/
theorem finUpper_diag_pull {N q : ℕ}
    {A B : Fin q → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {D : ℕ → Fin (N + 1) → ℝ}
    (hD0 : D 0 = fun _ ↦ 1)
    (hstep : ∀ s : Fin q, Matrix.diagonal (D (s.1 + 1)) * B s = A s * Matrix.diagonal (D s.1)) :
    ∀ k ≤ q,
      Matrix.diagonal (D k) * ((List.ofFn B).take k).reverse.prod =
        ((List.ofFn A).take k).reverse.prod
  | 0, _ => by simp [hD0]
  | k + 1, hk => by
    have hk' : k < q := Nat.lt_of_succ_le hk
    rw [take_succ_ofFn B hk', take_succ_ofFn A hk', List.reverse_append, List.reverse_append,
      List.reverse_singleton, List.reverse_singleton, List.singleton_append, List.singleton_append,
      List.prod_cons, List.prod_cons, ← Matrix.mul_assoc, hstep ⟨k, hk'⟩, Matrix.mul_assoc,
      finUpper_diag_pull hD0 hstep k (Nat.le_of_lt hk')]

/-- Normalization of a finite positive bidiagonal factorization. -/
noncomputable def FinPosBidiagFactorization.toFinNormPosBidiagFactorization {N p q : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (F : FinPosBidiagFactorization N p q A) :
    FinNormPosBidiagFactorization N p q A :=
  let prefL : ℕ → Fin (N + 1) → ℝ := fun k i ↦
    ∏ r ∈ Finset.univ.filter (fun r : Fin p ↦ r.1 < k), F.L r i i
  let prefU : ℕ → Fin (N + 1) → ℝ := fun k i ↦
    ∏ s ∈ Finset.univ.filter (fun s : Fin q ↦ s.1 < k), F.U s i i
  let L' : Fin p → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := fun r ↦
    Matrix.diagonal (prefL r.1) * (F.L r * Matrix.diagonal (fun i ↦ (F.L r i i)⁻¹)) *
      Matrix.diagonal (fun i ↦ (prefL r.1 i)⁻¹)
  let U' : Fin q → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := fun s ↦
    Matrix.diagonal (fun i ↦ (prefU s.1 i)⁻¹) *
      (Matrix.diagonal (fun i ↦ (F.U s i i)⁻¹) * F.U s) * Matrix.diagonal (prefU s.1)
  have hprefL_pos : ∀ k i, 0 < prefL k i := fun k i ↦ Finset.prod_pos fun r _ ↦ (F.hL r).1 i
  have hprefU_pos : ∀ k i, 0 < prefU k i := fun k i ↦ Finset.prod_pos fun s _ ↦ (F.hU s).1 i
  have hLnorm : ∀ r, IsFinNormPosLowerBidiag (F.L r * Matrix.diagonal (fun i ↦ (F.L r i i)⁻¹)) :=
    fun r ↦ ⟨fun i ↦ by simp [Matrix.mul_diagonal, mul_inv_cancel₀ (ne_of_gt ((F.hL r).1 i))],
      fun (i : Fin N) ↦ by
        simp only [Matrix.mul_diagonal]
        exact mul_pos ((F.hL r).2.1 i) (inv_pos.mpr ((F.hL r).1 i.castSucc)),
      fun i j h1 h2 ↦ by simp [Matrix.mul_diagonal, (F.hL r).2.2 i j h1 h2]⟩
  have hUnorm : ∀ s, IsFinNormPosUpperBidiag (Matrix.diagonal (fun i ↦ (F.U s i i)⁻¹) * F.U s) :=
    fun s ↦ ⟨fun i ↦ by simp [Matrix.diagonal_mul, inv_mul_cancel₀ (ne_of_gt ((F.hU s).1 i))],
      fun (i : Fin N) ↦ by
        simp only [Matrix.diagonal_mul]
        exact mul_pos (inv_pos.mpr ((F.hU s).1 i.castSucc)) ((F.hU s).2.1 i),
      fun i j h1 h2 ↦ by simp [Matrix.diagonal_mul, (F.hU s).2.2 i j h1 h2]⟩
  { L := L'
    Δ := fun i ↦ prefL p i * prefU q i
    U := U'
    hL := fun r ↦ isFinNormPosLowerBidiag_diag_conj (hLnorm r) (hprefL_pos r.1)
    hΔ := fun i ↦ mul_pos (hprefL_pos p i) (hprefU_pos q i)
    hU := fun s ↦ isFinNormPosUpperBidiag_diag_conj (hUnorm s) (hprefU_pos s.1)
    factor_eq := by
      have hLpull := finLower_diag_pull (A := F.L) (B := L') (D := prefL)
        (funext fun i ↦ prod_filter_lt_zero (fun r ↦ F.L r i i))
        (fun r ↦ by
          ext i j
          simp only [L', Matrix.mul_diagonal, Matrix.diagonal_mul]
          dsimp only [prefL]
          rw [prod_filter_lt_succ (fun r' ↦ F.L r' j j) r.2]
          have h1 : F.L r j j ≠ 0 := ne_of_gt ((F.hL r).1 j)
          have h2 : prefL r.1 j ≠ 0 := ne_of_gt (hprefL_pos r.1 j)
          dsimp only [prefL] at h2; field_simp [h1, h2]) p le_rfl
      have hUpull := finUpper_diag_pull (A := F.U) (B := U') (D := prefU)
        (funext fun i ↦ prod_filter_lt_zero (fun s ↦ F.U s i i))
        (fun s ↦ by
          ext i j
          simp only [U', Matrix.mul_diagonal, Matrix.diagonal_mul]
          dsimp only [prefU]
          rw [prod_filter_lt_succ (fun s' ↦ F.U s' i i) s.2]
          have h1 : F.U s i i ≠ 0 := ne_of_gt ((F.hU s).1 i)
          have h2 : prefU s.1 i ≠ 0 := ne_of_gt (hprefU_pos s.1 i)
          dsimp only [prefU] at h2; field_simp [h1, h2]) q le_rfl
      rw [take_ofFn_self, take_ofFn_self] at hLpull hUpull
      rw [F.factor_eq, ← hLpull, ← hUpull, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _),
        Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc] }

/-- Conversion from a finite normalized positive bidiagonal factorization to a finite positive
bidiagonal factorization given any positive diagonal factorization `Δ = Δ_1 ⋯ Δ_p ∇_q ⋯ ∇_1`. -/
noncomputable def FinNormPosBidiagFactorization.toFinPosBidiagFactorizationOfDiagFactor {N p q : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (F : FinNormPosBidiagFactorization N p q A)
    (dL : Fin p → Fin (N + 1) → ℝ) (dU : Fin q → Fin (N + 1) → ℝ)
    (hdL : ∀ r i, 0 < dL r i) (hdU : ∀ s i, 0 < dU s i)
    (hΔ : ∀ i, F.Δ i = (∏ r : Fin p, dL r i) * (∏ s : Fin q, dU s i)) :
    FinPosBidiagFactorization N p q A :=
  let prefL : ℕ → Fin (N + 1) → ℝ := fun k i ↦
    ∏ r ∈ Finset.univ.filter (fun r : Fin p ↦ r.1 < k), dL r i
  let prefU : ℕ → Fin (N + 1) → ℝ := fun k i ↦
    ∏ s ∈ Finset.univ.filter (fun s : Fin q ↦ s.1 < k), dU s i
  let L' : Fin p → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := fun r ↦
    Matrix.diagonal (fun i ↦ (prefL r.1 i)⁻¹) * F.L r * Matrix.diagonal (prefL (r.1 + 1))
  let U' : Fin q → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := fun s ↦
    Matrix.diagonal (prefU (s.1 + 1)) * F.U s * Matrix.diagonal (fun i ↦ (prefU s.1 i)⁻¹)
  have hprefL_pos : ∀ k i, 0 < prefL k i := fun k i ↦ Finset.prod_pos fun r _ ↦ hdL r i
  have hprefU_pos : ∀ k i, 0 < prefU k i := fun k i ↦ Finset.prod_pos fun s _ ↦ hdU s i
  { L := L'
    U := U'
    hL := fun r ↦ isFinPosLowerBidiag_diag_mul_diag (F.hL r).isFinPosLowerBidiag
      (fun i ↦ inv_pos.mpr (hprefL_pos r.1 i)) (hprefL_pos (r.1 + 1))
    hU := fun s ↦ isFinPosUpperBidiag_diag_mul_diag (F.hU s).isFinPosUpperBidiag
      (hprefU_pos (s.1 + 1)) (fun i ↦ inv_pos.mpr (hprefU_pos s.1 i))
    factor_eq := by
      have hLpull := finLower_diag_pull (A := L') (B := F.L) (D := prefL)
        (funext fun i ↦ prod_filter_lt_zero (fun r ↦ dL r i))
        (fun r ↦ by
          ext i j
          simp only [L', Matrix.mul_diagonal, Matrix.diagonal_mul, ← mul_assoc]
          rw [mul_inv_cancel₀ (ne_of_gt (hprefL_pos r.1 i)), one_mul]) p le_rfl
      have hUpull := finUpper_diag_pull (A := U') (B := F.U) (D := prefU)
        (funext fun i ↦ prod_filter_lt_zero (fun s ↦ dU s i))
        (fun s ↦ by
          ext i j
          simp only [U', Matrix.mul_diagonal, Matrix.diagonal_mul, mul_assoc]
          rw [inv_mul_cancel₀ (ne_of_gt (hprefU_pos s.1 j)), mul_one]) q le_rfl
      rw [take_ofFn_self, take_ofFn_self] at hLpull hUpull
      have hΔeq : Matrix.diagonal F.Δ =
          Matrix.diagonal (prefL p) * Matrix.diagonal (prefU q) := by
        rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i
        dsimp only [prefL, prefU]
        rw [hΔ i, prod_filter_lt_all, prod_filter_lt_all]
      rw [F.factor_eq, hΔeq, ← Matrix.mul_assoc, hLpull, Matrix.mul_assoc, hUpull] }

/-- Default conversion from a finite normalized positive bidiagonal factorization to a finite
positive bidiagonal factorization when `0 < p ∨ 0 < q`. -/
noncomputable def FinNormPosBidiagFactorization.toFinPosBidiagFactorization {N p q : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (F : FinNormPosBidiagFactorization N p q A)
    (hpq : 0 < p ∨ 0 < q) : FinPosBidiagFactorization N p q A :=
  if hp : 0 < p then
    F.toFinPosBidiagFactorizationOfDiagFactor
      (fun r i ↦ if r.1 = 0 then F.Δ i else 1) (fun _ _ ↦ 1)
      (fun r i ↦ by by_cases h : r.1 = 0 <;> simp [h, F.hΔ i]) (fun _ _ ↦ zero_lt_one)
      (fun i ↦ by simp [prod_ite_zero_eq hp])
  else
    have hq : 0 < q := hpq.resolve_left hp
    F.toFinPosBidiagFactorizationOfDiagFactor
      (fun _ _ ↦ 1) (fun s i ↦ if s.1 = 0 then F.Δ i else 1)
      (fun _ _ ↦ zero_lt_one) (fun s i ↦ by by_cases h : s.1 = 0 <;> simp [h, F.hΔ i])
      (fun i ↦ by simp [prod_ite_zero_eq hq])

/-- A finite matrix admits a `(p, q)` positive bidiagonal factorization if and only if it admits
a normalized `(p, q)` positive bidiagonal factorization (when `0 < p ∨ 0 < q`). -/
theorem exists_finPosBidiagFactorization_iff_norm {N p q : ℕ} (hpq : 0 < p ∨ 0 < q)
    (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    Nonempty (FinPosBidiagFactorization N p q A) ↔
      Nonempty (FinNormPosBidiagFactorization N p q A) :=
  ⟨fun ⟨F⟩ ↦ ⟨F.toFinNormPosBidiagFactorization⟩,
    fun ⟨F⟩ ↦ ⟨F.toFinPosBidiagFactorization hpq⟩⟩

/-! ### 2. Leading principal truncations, band positivity, irreducibility, and similarity -/

private lemma semiListProd_eq_zero_of_upper :
    ∀ (l : List (ℕ → ℕ → ℝ)), (∀ A ∈ l, ∀ i j, j < i → A i j = 0) →
      ∀ i j, j < i → semiListProd l i j = 0
  | [], _, i, j, hij => by simp [show i ≠ j by omega]
  | A :: l, hl, i, j, hij => by
    rw [semiListProd_cons, semiMul_apply]
    refine (tsum_congr fun k ↦ ?_).trans tsum_zero
    by_cases hki : k < i
    · simp [hl A List.mem_cons_self i k hki]
    · simp [semiListProd_eq_zero_of_upper l (fun B hB ↦ hl B (List.mem_cons_of_mem A hB))
        k j (by omega)]

private lemma truncMat_semiListProd_of_lower (N : ℕ) :
    ∀ (l : List (ℕ → ℕ → ℝ)), (∀ A ∈ l, ∀ i j, i < j → A i j = 0) →
      truncMat N (semiListProd l) = (l.map (truncMat N)).prod
  | [], _ => by simp
  | A :: l, hl => by
    rw [semiListProd_cons, truncMat_semiMul_of_lower N (hl A List.mem_cons_self),
      truncMat_semiListProd_of_lower N l (fun B hB ↦ hl B (List.mem_cons_of_mem A hB)),
      List.map_cons, List.prod_cons]

private lemma truncMat_semiListProd_of_upper (N : ℕ) :
    ∀ (l : List (ℕ → ℕ → ℝ)), (∀ A ∈ l, ∀ i j, j < i → A i j = 0) →
      truncMat N (semiListProd l) = (l.map (truncMat N)).prod
  | [], _ => by simp
  | A :: l, hl => by
    have hl' : ∀ B ∈ l, ∀ i j, j < i → B i j = 0 := fun B hB ↦ hl B (List.mem_cons_of_mem A hB)
    rw [semiListProd_cons, truncMat_semiMul_of_upper N (semiListProd_eq_zero_of_upper l hl'),
      truncMat_semiListProd_of_upper N l hl', List.map_cons, List.prod_cons]

/-- Leading `(N + 1) × (N + 1)` truncation of a normalized positive bidiagonal factorization. -/
def NormPosBidiagFactorization.truncMat {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (N : ℕ) :
    FinNormPosBidiagFactorization N p q (Papers.arxiv_2601_10890.truncMat N T) where
  L := fun r ↦ Papers.arxiv_2601_10890.truncMat N (F.L r)
  Δ := fun i ↦ F.Δ i.1
  U := fun s ↦ Papers.arxiv_2601_10890.truncMat N (F.U s)
  hL := fun r ↦ (F.hL r).truncMat N
  hΔ := fun i ↦ F.hΔ i.1
  hU := fun s ↦ (F.hU s).truncMat N
  factor_eq := by
    have hLlow : ∀ A ∈ List.ofFn F.L, ∀ i j, i < j → A i j = 0 := fun A hA i j hij ↦ by
      rcases List.mem_ofFn.mp hA with ⟨r, rfl⟩; exact (F.hL r).isPosLowerBidiag.eq_zero_of_lt hij
    have hUup : ∀ A ∈ (List.ofFn F.U).reverse, ∀ i j, j < i → A i j = 0 := fun A hA i j hij ↦ by
      rw [List.mem_reverse] at hA; rcases List.mem_ofFn.mp hA with ⟨s, rfl⟩
      exact (F.hU s).isPosUpperBidiag.eq_zero_of_lt hij
    have hLprodLow : ∀ i j, i < j → semiListProd (List.ofFn F.L) i j = 0 := fun i j hij ↦
      (semiListProd_isBanded (p := 1) (q := 0) (List.ofFn F.L) fun A hA ↦ by
        rcases List.mem_ofFn.mp hA with ⟨r, rfl⟩
        exact (F.hL r).isPosLowerBidiag.isBanded).eq_zero_of_add_lt_right (by simp; omega)
    conv_lhs => rw [F.factor_eq]
    rw [truncMat_semiMul_of_lower N hLprodLow,
      truncMat_semiMul_of_lower N (fun i j hij ↦ (isBanded_semiDiag F.Δ).eq_zero_of_add_lt_right
        (by omega)),
      truncMat_semiDiag, truncMat_semiListProd_of_lower N _ hLlow,
      truncMat_semiListProd_of_upper N _ hUup, Matrix.mul_assoc]
    simp [List.map_reverse, List.map_ofFn, Function.comp_def]

@[simp] theorem NormPosBidiagFactorization.truncMat_L {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (N : ℕ) (r : Fin p) :
    (F.truncMat N).L r = Papers.arxiv_2601_10890.truncMat N (F.L r) := by rfl

@[simp] theorem NormPosBidiagFactorization.truncMat_Δ {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (N : ℕ) (i : Fin (N + 1)) :
    (F.truncMat N).Δ i = F.Δ i.1 := by rfl

@[simp] theorem NormPosBidiagFactorization.truncMat_U {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (N : ℕ) (s : Fin q) :
    (F.truncMat N).U s = Papers.arxiv_2601_10890.truncMat N (F.U s) := by rfl

/-- Leading `(N + 1) × (N + 1)` truncation of a positive bidiagonal factorization. -/
def PosBidiagFactorization.truncMat {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) (N : ℕ) :
    FinPosBidiagFactorization N p q (Papers.arxiv_2601_10890.truncMat N T) where
  L := fun r ↦ Papers.arxiv_2601_10890.truncMat N (F.L r)
  U := fun s ↦ Papers.arxiv_2601_10890.truncMat N (F.U s)
  hL := fun r ↦ (F.hL r).truncMat N
  hU := fun s ↦ (F.hU s).truncMat N
  factor_eq := by
    have hLlow : ∀ A ∈ List.ofFn F.L, ∀ i j, i < j → A i j = 0 := fun A hA i j hij ↦ by
      rcases List.mem_ofFn.mp hA with ⟨r, rfl⟩; exact (F.hL r).eq_zero_of_lt hij
    have hUup : ∀ A ∈ (List.ofFn F.U).reverse, ∀ i j, j < i → A i j = 0 := fun A hA i j hij ↦ by
      rw [List.mem_reverse] at hA; rcases List.mem_ofFn.mp hA with ⟨s, rfl⟩
      exact (F.hU s).eq_zero_of_lt hij
    have hLprodLow : ∀ i j, i < j → semiListProd (List.ofFn F.L) i j = 0 := fun i j hij ↦
      (semiListProd_isBanded (p := 1) (q := 0) (List.ofFn F.L) fun A hA ↦ by
        rcases List.mem_ofFn.mp hA with ⟨r, rfl⟩; exact (F.hL r).isBanded).eq_zero_of_add_lt_right
        (by simp; omega)
    conv_lhs => rw [F.factor_eq]
    rw [truncMat_semiMul_of_lower N hLprodLow,
      truncMat_semiListProd_of_lower N _ hLlow, truncMat_semiListProd_of_upper N _ hUup]
    simp [List.map_reverse, List.map_ofFn, Function.comp_def]

@[simp] theorem PosBidiagFactorization.truncMat_L {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) (N : ℕ) (r : Fin p) :
    (F.truncMat N).L r = Papers.arxiv_2601_10890.truncMat N (F.L r) := by rfl

@[simp] theorem PosBidiagFactorization.truncMat_U {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) (N : ℕ) (s : Fin q) :
    (F.truncMat N).U s = Papers.arxiv_2601_10890.truncMat N (F.U s) := by rfl

/-! #### Band positivity (semi-infinite and finite) -/

private lemma semiMul_pos_of_term {A B : ℕ → ℕ → ℝ} (hA : Kernel.IsRowFiniteMatrix A)
    (hAnn : ∀ i k, 0 ≤ A i k) (hBnn : ∀ k j, 0 ≤ B k j) {i j k : ℕ}
    (h1 : 0 < A i k) (h2 : 0 < B k j) : 0 < semiMul A B i j := by
  rw [semiMul_apply]
  exact lt_of_lt_of_le (mul_pos h1 h2)
    (Summable.le_tsum (Kernel.summable_mul_of_isRowFiniteMatrix hA (fun m ↦ B m j) i) k
      fun m _ ↦ mul_nonneg (hAnn i m) (hBnn m j))

private lemma semiListProd_lower_nonneg_pos :
    ∀ (l : List (ℕ → ℕ → ℝ)), (∀ A ∈ l, IsPosLowerBidiag A) →
      (∀ i j, 0 ≤ semiListProd l i j) ∧
        (∀ i j, j ≤ i → i ≤ j + l.length → 0 < semiListProd l i j)
  | [], _ => ⟨fun i j ↦ by simp only [semiListProd_nil, semiOne_apply]; split_ifs <;> norm_num,
      fun i j h1 h2 ↦ by
        have hij : i = j := by simp at h2; omega
        subst hij; simp⟩
  | A :: l, hl => by
    have hA : IsPosLowerBidiag A := hl A List.mem_cons_self
    have ih := semiListProd_lower_nonneg_pos l fun B hB ↦ hl B (List.mem_cons_of_mem A hB)
    refine ⟨fun i j ↦ tsum_nonneg fun k ↦ mul_nonneg (hA.nonneg i k) (ih.1 k j), fun i j h1 h2 ↦ ?_⟩
    rw [List.length_cons] at h2
    by_cases hle : i ≤ j + l.length
    · exact semiMul_pos_of_term hA.isRowFiniteMatrix hA.nonneg ih.1 (hA.1 i) (ih.2 i j h1 hle)
    · have hi : i = (j + l.length) + 1 := by omega
      rw [hi]
      exact semiMul_pos_of_term hA.isRowFiniteMatrix hA.nonneg ih.1 (hA.2.1 (j + l.length))
        (ih.2 (j + l.length) j (by omega) le_rfl)

private lemma semiListProd_upper_nonneg_pos :
    ∀ (l : List (ℕ → ℕ → ℝ)), (∀ A ∈ l, IsPosUpperBidiag A) →
      (∀ i j, 0 ≤ semiListProd l i j) ∧
        (∀ i j, i ≤ j → j ≤ i + l.length → 0 < semiListProd l i j)
  | [], _ => ⟨fun i j ↦ by simp only [semiListProd_nil, semiOne_apply]; split_ifs <;> norm_num,
      fun i j h1 h2 ↦ by
        have hij : i = j := by simp at h2; omega
        subst hij; simp⟩
  | A :: l, hl => by
    have hA : IsPosUpperBidiag A := hl A List.mem_cons_self
    have ih := semiListProd_upper_nonneg_pos l fun B hB ↦ hl B (List.mem_cons_of_mem A hB)
    refine ⟨fun i j ↦ tsum_nonneg fun k ↦ mul_nonneg (hA.nonneg i k) (ih.1 k j), fun i j h1 h2 ↦ ?_⟩
    rw [List.length_cons] at h2
    by_cases hle : j ≤ i + l.length
    · exact semiMul_pos_of_term hA.isRowFiniteMatrix hA.nonneg ih.1 (hA.1 i) (ih.2 i j h1 hle)
    · exact semiMul_pos_of_term hA.isRowFiniteMatrix hA.nonneg ih.1 (hA.2.1 i)
        (ih.2 (i + 1) j (by omega) (by omega))

/-- Every entry of a semi-infinite matrix admitting a normalized PBF is nonnegative. -/
theorem NormPosBidiagFactorization.entry_nonneg {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (i j : ℕ) : 0 ≤ T i j := by
  rw [F.factor_eq]
  have hL := semiListProd_lower_nonneg_pos (List.ofFn F.L) fun A hA ↦ by
    rcases List.mem_ofFn.mp hA with ⟨r, rfl⟩; exact (F.hL r).isPosLowerBidiag
  have hU := semiListProd_upper_nonneg_pos (List.ofFn F.U).reverse fun A hA ↦ by
    rw [List.mem_reverse] at hA; rcases List.mem_ofFn.mp hA with ⟨s, rfl⟩
    exact (F.hU s).isPosUpperBidiag
  exact tsum_nonneg fun k ↦ mul_nonneg (hL.1 i k)
    (by rw [semiDiag_mul]; exact mul_nonneg (le_of_lt (F.hΔ k)) (hU.1 k j))

/-- Every entry within the `(p, q)` band of a semi-infinite matrix admitting a normalized PBF is
strictly positive. -/
theorem NormPosBidiagFactorization.entry_pos_of_band {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) {i j : ℕ} (hi : i ≤ j + p) (hj : j ≤ i + q) :
    0 < T i j := by
  rw [F.factor_eq]
  have hL := semiListProd_lower_nonneg_pos (List.ofFn F.L) fun A hA ↦ by
    rcases List.mem_ofFn.mp hA with ⟨r, rfl⟩; exact (F.hL r).isPosLowerBidiag
  have hU := semiListProd_upper_nonneg_pos (List.ofFn F.U).reverse fun A hA ↦ by
    rw [List.mem_reverse] at hA; rcases List.mem_ofFn.mp hA with ⟨s, rfl⟩
    exact (F.hU s).isPosUpperBidiag
  have hfinL : Kernel.IsRowFiniteMatrix (semiListProd (List.ofFn F.L)) :=
    semiListProd_isRowFiniteMatrix _
      (semiMul_isRowFinite_ofFn_lower fun r ↦ (F.hL r).isPosLowerBidiag)
  refine semiMul_pos_of_term hfinL hL.1
    (fun k l ↦ by rw [semiDiag_mul]; exact mul_nonneg (le_of_lt (F.hΔ k)) (hU.1 k l))
    (k := min i j)
    (hL.2 i (min i j) (min_le_left i j) (by simp only [List.length_ofFn]; omega)) ?_
  rw [semiDiag_mul]
  exact mul_pos (F.hΔ (min i j))
    (hU.2 (min i j) j (min_le_right i j)
      (by simp only [List.length_reverse, List.length_ofFn]; omega))

theorem NormPosBidiagFactorization.diag_pos {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (i : ℕ) : 0 < T i i :=
  F.entry_pos_of_band (by omega) (by omega)

theorem NormPosBidiagFactorization.extreme_subdiag_pos {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (i : ℕ) : 0 < T (i + p) i :=
  F.entry_pos_of_band le_rfl (by omega)

theorem NormPosBidiagFactorization.extreme_superdiag_pos {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (i : ℕ) : 0 < T i (i + q) :=
  F.entry_pos_of_band (by omega) le_rfl

theorem NormPosBidiagFactorization.subdiag_pos {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 1 ≤ p) (i : ℕ) : 0 < T (i + 1) i :=
  F.entry_pos_of_band (by omega) (by omega)

theorem NormPosBidiagFactorization.superdiag_pos {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hq : 1 ≤ q) (i : ℕ) : 0 < T i (i + 1) :=
  F.entry_pos_of_band (by omega) (by omega)

/-- Every entry of a semi-infinite matrix admitting a PBF is nonnegative. -/
theorem PosBidiagFactorization.entry_nonneg {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) (i j : ℕ) : 0 ≤ T i j :=
  F.toNormPosBidiagFactorization.entry_nonneg i j

/-- Every entry within the `(p, q)` band of a semi-infinite matrix admitting a PBF is strictly
positive. -/
theorem PosBidiagFactorization.entry_pos_of_band {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) {i j : ℕ} (hi : i ≤ j + p) (hj : j ≤ i + q) :
    0 < T i j :=
  F.toNormPosBidiagFactorization.entry_pos_of_band hi hj

theorem PosBidiagFactorization.diag_pos {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) (i : ℕ) : 0 < T i i :=
  F.entry_pos_of_band (by omega) (by omega)

theorem PosBidiagFactorization.extreme_subdiag_pos {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) (i : ℕ) : 0 < T (i + p) i :=
  F.entry_pos_of_band le_rfl (by omega)

theorem PosBidiagFactorization.extreme_superdiag_pos {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) (i : ℕ) : 0 < T i (i + q) :=
  F.entry_pos_of_band (by omega) le_rfl

theorem PosBidiagFactorization.subdiag_pos {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) (hp : 1 ≤ p) (i : ℕ) : 0 < T (i + 1) i :=
  F.entry_pos_of_band (by omega) (by omega)

theorem PosBidiagFactorization.superdiag_pos {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) (hq : 1 ≤ q) (i : ℕ) : 0 < T i (i + 1) :=
  F.entry_pos_of_band (by omega) (by omega)

/-! #### Finite band positivity and irreducibility -/

private lemma finMul_pos_of_term {N : ℕ} {A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hAnn : ∀ i k, 0 ≤ A i k) (hBnn : ∀ k j, 0 ≤ B k j) {i j k : Fin (N + 1)}
    (h1 : 0 < A i k) (h2 : 0 < B k j) : 0 < (A * B) i j := by
  rw [Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos h1 h2)
    (Finset.single_le_sum (fun m _ ↦ mul_nonneg (hAnn i m) (hBnn m j)) (Finset.mem_univ k))

private lemma finListProd_lower_nonneg_pos {N : ℕ} :
    ∀ (l : List (Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)), (∀ A ∈ l, IsFinPosLowerBidiag A) →
      (∀ i j, 0 ≤ l.prod i j) ∧
        (∀ i j, j.1 ≤ i.1 → i.1 ≤ j.1 + l.length → 0 < l.prod i j)
  | [], _ => ⟨fun i j ↦ by simp only [List.prod_nil, Matrix.one_apply]; split_ifs <;> norm_num,
      fun i j h1 h2 ↦ by
        have hij : i = j := Fin.ext (by simp at h2; omega)
        subst hij; simp⟩
  | A :: l, hl => by
    have hA : IsFinPosLowerBidiag A := hl A List.mem_cons_self
    have ih := finListProd_lower_nonneg_pos l fun B hB ↦ hl B (List.mem_cons_of_mem A hB)
    refine ⟨fun i j ↦ by
        rw [List.prod_cons, Matrix.mul_apply]
        exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA.nonneg i k) (ih.1 k j),
      fun i j h1 h2 ↦ ?_⟩
    rw [List.length_cons] at h2
    rw [List.prod_cons]
    by_cases hle : i.1 ≤ j.1 + l.length
    · exact finMul_pos_of_term hA.nonneg ih.1 (hA.1 i) (ih.2 i j h1 hle)
    · have hklt : j.1 + l.length < N := by omega
      let k₀ : Fin N := ⟨j.1 + l.length, hklt⟩
      have hieq : i = k₀.succ := Fin.ext (by simp [k₀]; omega)
      refine finMul_pos_of_term hA.nonneg ih.1 (k := k₀.castSucc) ?_ ?_
      · rw [hieq]; exact hA.2.1 k₀
      · exact ih.2 k₀.castSucc j (by simp [k₀]) (by simp [k₀])

private lemma finListProd_upper_nonneg_pos {N : ℕ} :
    ∀ (l : List (Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)), (∀ A ∈ l, IsFinPosUpperBidiag A) →
      (∀ i j, 0 ≤ l.prod i j) ∧
        (∀ i j, i.1 ≤ j.1 → j.1 ≤ i.1 + l.length → 0 < l.prod i j)
  | [], _ => ⟨fun i j ↦ by simp only [List.prod_nil, Matrix.one_apply]; split_ifs <;> norm_num,
      fun i j h1 h2 ↦ by
        have hij : i = j := Fin.ext (by simp at h2; omega)
        subst hij; simp⟩
  | A :: l, hl => by
    have hA : IsFinPosUpperBidiag A := hl A List.mem_cons_self
    have ih := finListProd_upper_nonneg_pos l fun B hB ↦ hl B (List.mem_cons_of_mem A hB)
    refine ⟨fun i j ↦ by
        rw [List.prod_cons, Matrix.mul_apply]
        exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA.nonneg i k) (ih.1 k j),
      fun i j h1 h2 ↦ ?_⟩
    rw [List.length_cons] at h2
    rw [List.prod_cons]
    by_cases hle : j.1 ≤ i.1 + l.length
    · exact finMul_pos_of_term hA.nonneg ih.1 (hA.1 i) (ih.2 i j h1 hle)
    · have hilt : i.1 < N := by omega
      let i₀ : Fin N := ⟨i.1, hilt⟩
      have hieq : i = i₀.castSucc := Fin.ext rfl
      refine finMul_pos_of_term hA.nonneg ih.1 (k := i₀.succ) ?_ ?_
      · rw [hieq]; exact hA.2.1 i₀
      · exact ih.2 i₀.succ j (by simp [i₀]; omega) (by simp [i₀]; omega)

/-- Every entry of a finite matrix admitting a normalized PBF is nonnegative. -/
theorem FinNormPosBidiagFactorization.entry_nonneg {N p q : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (F : FinNormPosBidiagFactorization N p q A)
    (i j : Fin (N + 1)) : 0 ≤ A i j := by
  rw [F.factor_eq, Matrix.mul_assoc, Matrix.mul_apply]
  have hL := finListProd_lower_nonneg_pos (List.ofFn F.L) fun M hM ↦ by
    rcases List.mem_ofFn.mp hM with ⟨r, rfl⟩; exact (F.hL r).isFinPosLowerBidiag
  have hU := finListProd_upper_nonneg_pos (List.ofFn F.U).reverse fun M hM ↦ by
    rw [List.mem_reverse] at hM; rcases List.mem_ofFn.mp hM with ⟨s, rfl⟩
    exact (F.hU s).isFinPosUpperBidiag
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hL.1 i k)
    (by simp only [Matrix.diagonal_mul]; exact mul_nonneg (le_of_lt (F.hΔ k)) (hU.1 k j))

/-- Every entry within the `(p, q)` band of a finite matrix admitting a normalized PBF is
strictly positive. -/
theorem FinNormPosBidiagFactorization.entry_pos_of_band {N p q : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (F : FinNormPosBidiagFactorization N p q A)
    {i j : Fin (N + 1)} (hi : i.1 ≤ j.1 + p) (hj : j.1 ≤ i.1 + q) : 0 < A i j := by
  rw [F.factor_eq, Matrix.mul_assoc]
  have hL := finListProd_lower_nonneg_pos (List.ofFn F.L) fun M hM ↦ by
    rcases List.mem_ofFn.mp hM with ⟨r, rfl⟩; exact (F.hL r).isFinPosLowerBidiag
  have hU := finListProd_upper_nonneg_pos (List.ofFn F.U).reverse fun M hM ↦ by
    rw [List.mem_reverse] at hM; rcases List.mem_ofFn.mp hM with ⟨s, rfl⟩
    exact (F.hU s).isFinPosUpperBidiag
  refine finMul_pos_of_term hL.1
    (fun k l ↦ by simp only [Matrix.diagonal_mul]; exact mul_nonneg (le_of_lt (F.hΔ k)) (hU.1 k l))
    (k := min i j)
    (hL.2 i (min i j) (min_le_left i j)
      (by simp only [List.length_ofFn, Fin.val_min]; omega)) ?_
  simp only [Matrix.diagonal_mul]
  exact mul_pos (F.hΔ (min i j))
    (hU.2 (min i j) j (min_le_right i j)
      (by simp only [List.length_reverse, List.length_ofFn, Fin.val_min]; omega))

theorem FinNormPosBidiagFactorization.diag_pos {N p q : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (F : FinNormPosBidiagFactorization N p q A)
    (i : Fin (N + 1)) : 0 < A i i :=
  F.entry_pos_of_band (by omega) (by omega)

theorem FinNormPosBidiagFactorization.subdiag_pos {N p q : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (F : FinNormPosBidiagFactorization N p q A)
    (hp : 1 ≤ p) (i : Fin N) : 0 < A i.succ i.castSucc :=
  F.entry_pos_of_band (by simp; omega) (by simp; omega)

theorem FinNormPosBidiagFactorization.superdiag_pos {N p q : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (F : FinNormPosBidiagFactorization N p q A)
    (hq : 1 ≤ q) (i : Fin N) : 0 < A i.castSucc i.succ :=
  F.entry_pos_of_band (by simp; omega) (by simp; omega)

/-- Every entry of a finite matrix admitting a PBF is nonnegative. -/
theorem FinPosBidiagFactorization.entry_nonneg {N p q : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (F : FinPosBidiagFactorization N p q A)
    (i j : Fin (N + 1)) : 0 ≤ A i j :=
  F.toFinNormPosBidiagFactorization.entry_nonneg i j

/-- Every entry within the `(p, q)` band of a finite matrix admitting a PBF is strictly
positive. -/
theorem FinPosBidiagFactorization.entry_pos_of_band {N p q : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (F : FinPosBidiagFactorization N p q A)
    {i j : Fin (N + 1)} (hi : i.1 ≤ j.1 + p) (hj : j.1 ≤ i.1 + q) : 0 < A i j :=
  F.toFinNormPosBidiagFactorization.entry_pos_of_band hi hj

theorem FinPosBidiagFactorization.diag_pos {N p q : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (F : FinPosBidiagFactorization N p q A)
    (i : Fin (N + 1)) : 0 < A i i :=
  F.entry_pos_of_band (by omega) (by omega)

theorem FinPosBidiagFactorization.subdiag_pos {N p q : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (F : FinPosBidiagFactorization N p q A)
    (hp : 1 ≤ p) (i : Fin N) : 0 < A i.succ i.castSucc :=
  F.entry_pos_of_band (by simp; omega) (by simp; omega)

theorem FinPosBidiagFactorization.superdiag_pos {N p q : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (F : FinPosBidiagFactorization N p q A)
    (hq : 1 ≤ q) (i : Fin N) : 0 < A i.castSucc i.succ :=
  F.entry_pos_of_band (by simp; omega) (by simp; omega)

private lemma semiPow_pos_of_tridiag {T : ℕ → ℕ → ℝ} (hfin : Kernel.IsRowFiniteMatrix T)
    (hnn : ∀ i j, 0 ≤ T i j) (hd : ∀ i, 0 < T i i)
    (hsub : ∀ i, 0 < T (i + 1) i) (hsup : ∀ i, 0 < T i (i + 1)) :
    ∀ n : ℕ, (∀ i j, 0 ≤ semiPow T n i j) ∧
      (∀ i j, i ≤ j + n → j ≤ i + n → 0 < semiPow T n i j)
  | 0 => ⟨fun i j ↦ by simp only [semiPow_zero, semiOne_apply]; split_ifs <;> norm_num,
      fun i j h1 h2 ↦ by
        have hij : i = j := by omega
        subst hij; simp⟩
  | n + 1 => by
    have ih := semiPow_pos_of_tridiag hfin hnn hd hsub hsup n
    refine ⟨fun i j ↦ tsum_nonneg fun k ↦ mul_nonneg (ih.1 i k) (hnn k j), fun i j h1 h2 ↦ ?_⟩
    rw [semiPow_succ_right]
    have hfinN := semiPow_isRowFiniteMatrix hfin n
    by_cases hle1 : i ≤ j + n
    · by_cases hle2 : j ≤ i + n
      · exact semiMul_pos_of_term hfinN ih.1 hnn (ih.2 i j hle1 hle2) (hd j)
      · have hj : j = (i + n) + 1 := by omega
        rw [hj]
        exact semiMul_pos_of_term hfinN ih.1 hnn
          (ih.2 i (i + n) (by omega) le_rfl) (hsup (i + n))
    · exact semiMul_pos_of_term hfinN ih.1 hnn
        (ih.2 i (j + 1) (by omega) (by omega)) (hsub j)

private lemma finPow_pos_of_tridiag {N : ℕ} {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hnn : ∀ i j, 0 ≤ A i j) (hd : ∀ i, 0 < A i i)
    (hsub : ∀ i : Fin N, 0 < A i.succ i.castSucc)
    (hsup : ∀ i : Fin N, 0 < A i.castSucc i.succ) :
    ∀ n : ℕ, (∀ i j, 0 ≤ (A ^ n) i j) ∧
      (∀ i j, i.1 ≤ j.1 + n → j.1 ≤ i.1 + n → 0 < (A ^ n) i j)
  | 0 => ⟨fun i j ↦ by simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num,
      fun i j h1 h2 ↦ by
        have hij : i = j := Fin.ext (by omega)
        subst hij; simp⟩
  | n + 1 => by
    have ih := finPow_pos_of_tridiag hnn hd hsub hsup n
    refine ⟨fun i j ↦ by
        rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ih.1 i k) (hnn k j),
      fun i j h1 h2 ↦ ?_⟩
    rw [pow_succ]
    by_cases hle1 : i.1 ≤ j.1 + n
    · by_cases hle2 : j.1 ≤ i.1 + n
      · exact finMul_pos_of_term ih.1 hnn (ih.2 i j hle1 hle2) (hd j)
      · have hjlt : i.1 + n < N := by omega
        let k₀ : Fin N := ⟨i.1 + n, hjlt⟩
        have hjeq : j = k₀.succ := Fin.ext (by simp [k₀]; omega)
        refine finMul_pos_of_term ih.1 hnn (k := k₀.castSucc) ?_ ?_
        · exact ih.2 i k₀.castSucc (by simp [k₀]; omega) (by simp [k₀])
        · rw [hjeq]; exact hsup k₀
    · have hjlt : j.1 < N := by omega
      let j₀ : Fin N := ⟨j.1, hjlt⟩
      have hjeq : j = j₀.castSucc := Fin.ext rfl
      refine finMul_pos_of_term ih.1 hnn (k := j₀.succ) ?_ ?_
      · exact ih.2 i j₀.succ (by simp [j₀]; omega) (by simp [j₀]; omega)
      · rw [hjeq]; exact hsub j₀

/-- Positive-power irreducibility for semi-infinite matrices admitting a normalized PBF
with `1 ≤ p, q`. -/
theorem NormPosBidiagFactorization.exists_semiPow_entry_pos {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 1 ≤ p) (hq : 1 ≤ q) (i j : ℕ) :
    ∃ n, 1 ≤ n ∧ 0 < semiPow T n i j :=
  ⟨i + j + 1, by omega,
    (semiPow_pos_of_tridiag F.isRowFiniteMatrix F.entry_nonneg F.diag_pos (F.subdiag_pos hp)
      (F.superdiag_pos hq) (i + j + 1)).2 i j (by omega) (by omega)⟩

/-- Positive-power irreducibility for semi-infinite matrices admitting a PBF with `1 ≤ p, q`. -/
theorem PosBidiagFactorization.exists_semiPow_entry_pos {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) (hp : 1 ≤ p) (hq : 1 ≤ q) (i j : ℕ) :
    ∃ n, 1 ≤ n ∧ 0 < semiPow T n i j :=
  F.toNormPosBidiagFactorization.exists_semiPow_entry_pos hp hq i j

/-- Positive-power irreducibility for finite matrices admitting a normalized PBF with `1 ≤ p, q`. -/
theorem FinNormPosBidiagFactorization.exists_pow_entry_pos {N p q : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (F : FinNormPosBidiagFactorization N p q A)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (i j : Fin (N + 1)) :
    ∃ n, 1 ≤ n ∧ 0 < (A ^ n) i j :=
  ⟨N + 1, by omega,
    (finPow_pos_of_tridiag F.entry_nonneg F.diag_pos (F.subdiag_pos hp) (F.superdiag_pos hq)
      (N + 1)).2 i j (by omega) (by omega)⟩

/-- Positive-power irreducibility for finite matrices admitting a PBF with `1 ≤ p, q`. -/
theorem FinPosBidiagFactorization.exists_pow_entry_pos {N p q : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (F : FinPosBidiagFactorization N p q A)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (i j : Fin (N + 1)) :
    ∃ n, 1 ≤ n ∧ 0 < (A ^ n) i j :=
  F.toFinNormPosBidiagFactorization.exists_pow_entry_pos hp hq i j

/-! #### Diagonal similarity invariance of finite PBFs -/

private lemma finListProd_diagConj {N : ℕ} {h : Fin (N + 1) → ℝ} (hh : ∀ i, 0 < h i) :
    ∀ (l : List (Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)),
      (l.map fun M ↦ (Matrix.diagonal h)⁻¹ * M * Matrix.diagonal h).prod =
        (Matrix.diagonal h)⁻¹ * l.prod * Matrix.diagonal h
  | [] => by
    rw [List.map_nil, List.prod_nil, Matrix.mul_one, inv_diagonal_of_pos hh,
      Matrix.diagonal_mul_diagonal]
    have h1 : (fun i ↦ (h i)⁻¹ * h i) = fun _ ↦ (1 : ℝ) :=
      funext fun i ↦ inv_mul_cancel₀ (ne_of_gt (hh i))
    rw [h1, Matrix.diagonal_one]
  | M :: l => by
    have hmul := diagonal_mul_inv_of_pos hh
    rw [List.map_cons, List.prod_cons, List.prod_cons, finListProd_diagConj hh l]
    calc ((Matrix.diagonal h)⁻¹ * M * Matrix.diagonal h) *
          ((Matrix.diagonal h)⁻¹ * l.prod * Matrix.diagonal h)
        = (Matrix.diagonal h)⁻¹ * M * (Matrix.diagonal h * (Matrix.diagonal h)⁻¹) *
            l.prod * Matrix.diagonal h := by simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal h)⁻¹ * (M * l.prod) * Matrix.diagonal h := by
            rw [hmul, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Diagonal similarity `(diag h)⁻¹ * A * diag h` by a positive vector `h` preserves finite
positive bidiagonal factorizations. -/
noncomputable def FinPosBidiagFactorization.diagConj {N p q : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (F : FinPosBidiagFactorization N p q A)
    {h : Fin (N + 1) → ℝ} (hh : ∀ i, 0 < h i) :
    FinPosBidiagFactorization N p q ((Matrix.diagonal h)⁻¹ * A * Matrix.diagonal h) where
  L := fun r ↦ (Matrix.diagonal h)⁻¹ * F.L r * Matrix.diagonal h
  U := fun s ↦ (Matrix.diagonal h)⁻¹ * F.U s * Matrix.diagonal h
  hL := fun r ↦ by
    rw [inv_diagonal_of_pos hh]
    exact isFinPosLowerBidiag_diag_mul_diag (F.hL r) (fun i ↦ inv_pos.mpr (hh i)) hh
  hU := fun s ↦ by
    rw [inv_diagonal_of_pos hh]
    exact isFinPosUpperBidiag_diag_mul_diag (F.hU s) (fun i ↦ inv_pos.mpr (hh i)) hh
  factor_eq := by
    have hL : (List.ofFn fun r ↦ (Matrix.diagonal h)⁻¹ * F.L r * Matrix.diagonal h).prod =
        (Matrix.diagonal h)⁻¹ * (List.ofFn F.L).prod * Matrix.diagonal h := by
      rw [← finListProd_diagConj hh, List.map_ofFn]; rfl
    have hU : (List.ofFn fun s ↦ (Matrix.diagonal h)⁻¹ * F.U s * Matrix.diagonal h).reverse.prod =
        (Matrix.diagonal h)⁻¹ * (List.ofFn F.U).reverse.prod * Matrix.diagonal h := by
      rw [← finListProd_diagConj hh, List.map_reverse, List.map_ofFn]; rfl
    rw [hL, hU]; conv_lhs => rw [F.factor_eq]
    calc (Matrix.diagonal h)⁻¹ * ((List.ofFn F.L).prod * (List.ofFn F.U).reverse.prod) *
          Matrix.diagonal h
        = (Matrix.diagonal h)⁻¹ * (List.ofFn F.L).prod * 1 *
            (List.ofFn F.U).reverse.prod * Matrix.diagonal h := by
              rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = ((Matrix.diagonal h)⁻¹ * (List.ofFn F.L).prod * Matrix.diagonal h) *
            ((Matrix.diagonal h)⁻¹ * (List.ofFn F.U).reverse.prod * Matrix.diagonal h) := by
              rw [← diagonal_mul_inv_of_pos hh]; simp only [Matrix.mul_assoc]

/-- Positive scalar multiple of a diagonal similarity preserves finite normalized positive
bidiagonal factorizations. -/
noncomputable def FinNormPosBidiagFactorization.smul_diagConj {N p q : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (F : FinNormPosBidiagFactorization N p q A)
    {h : Fin (N + 1) → ℝ} (hh : ∀ i, 0 < h i) {c : ℝ} (hc : 0 < c) :
    FinNormPosBidiagFactorization N p q (c • ((Matrix.diagonal h)⁻¹ * A * Matrix.diagonal h)) where
  L := fun r ↦ (Matrix.diagonal h)⁻¹ * F.L r * Matrix.diagonal h
  Δ := fun i ↦ c * F.Δ i
  U := fun s ↦ (Matrix.diagonal h)⁻¹ * F.U s * Matrix.diagonal h
  hL := fun r ↦ by
    rw [inv_diagonal_of_pos hh]
    simpa only [inv_inv] using
      isFinNormPosLowerBidiag_diag_conj (F.hL r) (fun i ↦ inv_pos.mpr (hh i))
  hΔ := fun i ↦ mul_pos hc (F.hΔ i)
  hU := fun s ↦ by
    rw [inv_diagonal_of_pos hh]
    exact isFinNormPosUpperBidiag_diag_conj (F.hU s) hh
  factor_eq := by
    have hL : (List.ofFn fun r ↦ (Matrix.diagonal h)⁻¹ * F.L r * Matrix.diagonal h).prod =
        (Matrix.diagonal h)⁻¹ * (List.ofFn F.L).prod * Matrix.diagonal h := by
      rw [← finListProd_diagConj hh, List.map_ofFn]; rfl
    have hU : (List.ofFn fun s ↦ (Matrix.diagonal h)⁻¹ * F.U s * Matrix.diagonal h).reverse.prod =
        (Matrix.diagonal h)⁻¹ * (List.ofFn F.U).reverse.prod * Matrix.diagonal h := by
      rw [← finListProd_diagConj hh, List.map_reverse, List.map_ofFn]; rfl
    have hcomm : Matrix.diagonal h * Matrix.diagonal F.Δ * (Matrix.diagonal h)⁻¹ =
        Matrix.diagonal F.Δ := by
      rw [inv_diagonal_of_pos hh, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; ext i; field_simp [ne_of_gt (hh i)]
    have hΔsmul : Matrix.diagonal (fun i ↦ c * F.Δ i) = c • Matrix.diagonal F.Δ := by
      ext i j; simp [Matrix.diagonal_apply]
    rw [hL, hU, hΔsmul, Matrix.mul_smul, Matrix.smul_mul]
    conv_lhs => rw [F.factor_eq]
    congr 1
    calc (Matrix.diagonal h)⁻¹ * ((List.ofFn F.L).prod * Matrix.diagonal F.Δ *
          (List.ofFn F.U).reverse.prod) * Matrix.diagonal h
        = (Matrix.diagonal h)⁻¹ * (List.ofFn F.L).prod *
            (Matrix.diagonal h * Matrix.diagonal F.Δ * (Matrix.diagonal h)⁻¹) *
            (List.ofFn F.U).reverse.prod * Matrix.diagonal h := by
              rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = ((Matrix.diagonal h)⁻¹ * (List.ofFn F.L).prod * Matrix.diagonal h) *
            Matrix.diagonal F.Δ *
            ((Matrix.diagonal h)⁻¹ * (List.ofFn F.U).reverse.prod * Matrix.diagonal h) := by
              simp only [Matrix.mul_assoc]

/-- Positive scalar multiple of a diagonal similarity preserves finite positive bidiagonal
factorizations whenever `0 < p ∨ 0 < q`. -/
noncomputable def FinPosBidiagFactorization.smul_diagConj {N p q : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (F : FinPosBidiagFactorization N p q A)
    (hpq : 0 < p ∨ 0 < q) {h : Fin (N + 1) → ℝ} (hh : ∀ i, 0 < h i) {c : ℝ} (hc : 0 < c) :
    FinPosBidiagFactorization N p q (c • ((Matrix.diagonal h)⁻¹ * A * Matrix.diagonal h)) :=
  (F.toFinNormPosBidiagFactorization.smul_diagConj hh hc).toFinPosBidiagFactorization hpq

end Papers.arxiv_2601_10890
