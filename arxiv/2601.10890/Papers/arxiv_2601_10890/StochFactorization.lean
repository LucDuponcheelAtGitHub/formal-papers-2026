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

public import Papers.arxiv_2601_10890.BidiagonalFactorization

/-!
# Stochastic Bidiagonal Factorizations via Recursive Positive Diagonals

Explicit construction of stochastic bidiagonal factorizations from positive bidiagonal
factorizations (PBFs) via recursive positive diagonal matrices `δ_k = δ(v_k)`, for both
semi-infinite and finite banded stochastic matrices. All declarations are proved under standard
Lean axioms.

## Main declarations

* Semi-infinite construction: `stochDiagVec`, `stochDiagMat`, `hatU`, `hatL`,
  `PosBidiagFactorization.factor_eq_stochDiag_mul`,
  `PosBidiagFactorization.stochDiagVec_top_eq_ones`,
  `PosBidiagFactorization.toStochBidiagFactorization`,
  `NormPosBidiagFactorization.toStochBidiagFactorization`.
* Finite construction: `finStochDiagVec`, `finStochDiagMat`, `finHatU`, `finHatL`,
  `FinPosBidiagFactorization.factor_eq_finStochDiag_mul`,
  `FinPosBidiagFactorization.finStochDiagVec_top_eq_ones`,
  `FinPosBidiagFactorization.toFinStochBidiagFactorization`,
  `FinNormPosBidiagFactorization.toFinStochBidiagFactorization`.
-/

public section

namespace Papers.arxiv_2601_10890

open ProbabilityTheory Function
open scoped BigOperators

/-! ### Private algebraic helpers -/

private lemma drop_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) {k : ℕ} (hk : k < n) :
    (List.ofFn f).drop k = f ⟨k, hk⟩ :: (List.ofFn f).drop (k + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using hk)]
  simp

private lemma take_ofFn_self {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.ofFn f).take n = List.ofFn f :=
  List.take_of_length_le (by simp)

private lemma semiDiag_onesVec : semiDiag onesVec = semiOne := by
  ext i j; simp [semiDiag_apply, semiOne_apply, onesVec_apply]

private lemma semiMulVec_semiDiag_ones (v : ℕ → ℝ) :
    semiMulVec (semiDiag v) onesVec = v := by
  ext i; simp [semiMulVec_apply, semiDiag_apply, onesVec_apply, tsum_ite_eq']

private lemma semiMulVec_semiDiag_mul (v : ℕ → ℝ) (A : ℕ → ℕ → ℝ) (w : ℕ → ℝ) (i : ℕ) :
    semiMulVec (semiMul (semiDiag v) A) w i = v i * semiMulVec A w i := by
  rw [semiMulVec_apply, semiMulVec_apply, ← tsum_mul_left]
  exact tsum_congr fun j ↦ by rw [semiDiag_mul, mul_assoc]

private lemma semiMul_isRowFinite_ofFn_lower {p : ℕ} {L : Fin p → ℕ → ℕ → ℝ}
    (hL : ∀ r, IsPosLowerBidiag (L r)) :
    ∀ A ∈ List.ofFn L, Kernel.IsRowFiniteMatrix A := fun A hA ↦ by
  rcases List.mem_ofFn.mp hA with ⟨r, rfl⟩; exact (hL r).isRowFiniteMatrix

private lemma semiMul_isRowFinite_ofFn_upper_rev {q : ℕ} {U : Fin q → ℕ → ℕ → ℝ}
    (hU : ∀ s, IsPosUpperBidiag (U s)) :
    ∀ A ∈ (List.ofFn U).reverse, Kernel.IsRowFiniteMatrix A := fun A hA ↦ by
  rw [List.mem_reverse] at hA; rcases List.mem_ofFn.mp hA with ⟨s, rfl⟩
  exact (hU s).isRowFiniteMatrix

/-! ### 1. Semi-infinite recursive positive diagonals and stochastic factorization -/

/-- Recursive positive diagonal vectors `v_k` (`δ_k = δ(v_k)`) associated with a semi-infinite
positive bidiagonal factorization `F`:
`v_0 = e`, `v_j = 𝒰_j v_{j-1}` for `1 ≤ j ≤ q`, `v_{q+i} = ℒ_{p+1-i} v_{q+i-1}` for `1 ≤ i ≤ p`. -/
noncomputable def stochDiagVec {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) : ℕ → ℕ → ℝ
  | 0 => onesVec
  | k + 1 =>
    if hk : k < q then
      semiMulVec (F.U ⟨k, hk⟩) (stochDiagVec F k)
    else if hkp : k - q < p then
      semiMulVec (F.L ⟨p - 1 - (k - q), by omega⟩) (stochDiagVec F k)
    else
      stochDiagVec F k

@[simp] theorem stochDiagVec_zero {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) : stochDiagVec F 0 = onesVec := by rfl

theorem stochDiagVec_succ_of_lt {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) {k : ℕ} (hk : k < q) :
    stochDiagVec F (k + 1) = semiMulVec (F.U ⟨k, hk⟩) (stochDiagVec F k) := by
  simp [stochDiagVec, hk]

theorem stochDiagVec_add_succ {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) {m : ℕ} (hm : m < p) :
    stochDiagVec F (q + m + 1) =
      semiMulVec (F.L ⟨p - 1 - m, by omega⟩) (stochDiagVec F (q + m)) := by
  have h1 : ¬ (q + m < q) := by omega
  simp [stochDiagVec, h1, hm]

/-- Recursive positive diagonal matrices `δ_k = δ(v_k)` associated with a semi-infinite PBF. -/
noncomputable def stochDiagMat {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) (k : ℕ) : ℕ → ℕ → ℝ :=
  semiDiag (stochDiagVec F k)

theorem stochDiagMat_def {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) (k : ℕ) :
    stochDiagMat F k = semiDiag (stochDiagVec F k) := by rfl

@[simp] theorem stochDiagMat_apply {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) (k i j : ℕ) :
    stochDiagMat F k i j = if i = j then stochDiagVec F k i else 0 := by rfl

/-- Every entry of every recursive diagonal vector `stochDiagVec F k` is strictly positive. -/
theorem stochDiagVec_pos {p q : ℕ} {T : ℕ → ℕ → ℝ} (F : PosBidiagFactorization p q T) :
    ∀ k n, 0 < stochDiagVec F k n
  | 0, _ => by simp
  | k + 1, n => by
    have ih := stochDiagVec_pos F k
    unfold stochDiagVec
    split_ifs with hk hkp
    · rw [semiMulVec_apply]
      have hU := F.hU ⟨k, hk⟩
      exact lt_of_lt_of_le (mul_pos (hU.1 n) (ih n))
        (Summable.le_tsum (Kernel.summable_mul_of_isRowFiniteMatrix hU.isRowFiniteMatrix _ n) n
          fun m _ ↦ mul_nonneg (hU.nonneg n m) (le_of_lt (ih m)))
    · rw [semiMulVec_apply]
      have hL := F.hL ⟨p - 1 - (k - q), by omega⟩
      exact lt_of_lt_of_le (mul_pos (hL.1 n) (ih n))
        (Summable.le_tsum (Kernel.summable_mul_of_isRowFiniteMatrix hL.isRowFiniteMatrix _ n) n
          fun m _ ↦ mul_nonneg (hL.nonneg n m) (le_of_lt (ih m)))
    · exact ih n

/-- Stochastic upper bidiagonal factor `Û_j = δ_j⁻¹ 𝒰_j δ_{j-1}` (0-indexed `s : Fin q`). -/
noncomputable def hatU {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) (s : Fin q) : ℕ → ℕ → ℝ :=
  semiMul (semiDiag (fun n ↦ (stochDiagVec F (s.1 + 1) n)⁻¹))
    (semiMul (F.U s) (stochDiagMat F s.1))

theorem hatU_def {p q : ℕ} {T : ℕ → ℕ → ℝ} (F : PosBidiagFactorization p q T) (s : Fin q) :
    hatU F s = semiMul (semiDiag (fun n ↦ (stochDiagVec F (s.1 + 1) n)⁻¹))
      (semiMul (F.U s) (stochDiagMat F s.1)) := by rfl

@[simp] theorem hatU_apply {p q : ℕ} {T : ℕ → ℕ → ℝ} (F : PosBidiagFactorization p q T)
    (s : Fin q) (i j : ℕ) :
    hatU F s i j = (stochDiagVec F (s.1 + 1) i)⁻¹ * (F.U s i j * stochDiagVec F s.1 j) := by
  rw [hatU_def, stochDiagMat_def, semiDiag_mul, semiMul_diag]

/-- Stochastic lower bidiagonal factor `L̂_i = δ_{q+p-i+1}⁻¹ ℒ_i δ_{q+p-i}`
(0-indexed `r : Fin p`). -/
noncomputable def hatL {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) (r : Fin p) : ℕ → ℕ → ℝ :=
  semiMul (semiDiag (fun n ↦ (stochDiagVec F (q + (p - 1 - r.1) + 1) n)⁻¹))
    (semiMul (F.L r) (stochDiagMat F (q + (p - 1 - r.1))))

theorem hatL_def {p q : ℕ} {T : ℕ → ℕ → ℝ} (F : PosBidiagFactorization p q T) (r : Fin p) :
    hatL F r = semiMul (semiDiag (fun n ↦ (stochDiagVec F (q + (p - 1 - r.1) + 1) n)⁻¹))
      (semiMul (F.L r) (stochDiagMat F (q + (p - 1 - r.1)))) := by rfl

@[simp] theorem hatL_apply {p q : ℕ} {T : ℕ → ℕ → ℝ} (F : PosBidiagFactorization p q T)
    (r : Fin p) (i j : ℕ) :
    hatL F r i j = (stochDiagVec F (q + (p - 1 - r.1) + 1) i)⁻¹ *
      (F.L r i j * stochDiagVec F (q + (p - 1 - r.1)) j) := by
  rw [hatL_def, stochDiagMat_def, semiDiag_mul, semiMul_diag]

/-- Each rescaled upper factor `hatU F s` is positive upper bidiagonal. -/
theorem isPosUpperBidiag_hatU {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) (s : Fin q) : IsPosUpperBidiag (hatU F s) :=
  isPosUpperBidiag_diag_mul_diag (F.hU s)
    (fun n ↦ inv_pos.mpr (stochDiagVec_pos F (s.1 + 1) n)) (stochDiagVec_pos F s.1)

/-- Each rescaled lower factor `hatL F r` is positive lower bidiagonal. -/
theorem isPosLowerBidiag_hatL {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) (r : Fin p) : IsPosLowerBidiag (hatL F r) :=
  isPosLowerBidiag_diag_mul_diag (F.hL r)
    (fun n ↦ inv_pos.mpr (stochDiagVec_pos F (q + (p - 1 - r.1) + 1) n))
    (stochDiagVec_pos F (q + (p - 1 - r.1)))

/-- Each rescaled upper factor `hatU F s` is a stochastic matrix. -/
theorem isStochasticMatrix_hatU {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) (s : Fin q) : Kernel.IsStochasticMatrix (hatU F s) := by
  rw [isStochasticMatrix_iff_semiMulVec_ones (isPosUpperBidiag_hatU F s).isRowFiniteMatrix]
  refine ⟨(isPosUpperBidiag_hatU F s).nonneg, funext fun i ↦ ?_⟩
  rw [hatU_def, stochDiagMat_def, semiMulVec_semiDiag_mul,
    semiMulVec_semiMul (F.hU s).isRowFiniteMatrix (isRowFiniteMatrix_semiDiag _),
    semiMulVec_semiDiag_ones, ← stochDiagVec_succ_of_lt F s.2]
  exact inv_mul_cancel₀ (ne_of_gt (stochDiagVec_pos F (s.1 + 1) i))

/-- Each rescaled lower factor `hatL F r` is a stochastic matrix. -/
theorem isStochasticMatrix_hatL {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) (r : Fin p) : Kernel.IsStochasticMatrix (hatL F r) := by
  rw [isStochasticMatrix_iff_semiMulVec_ones (isPosLowerBidiag_hatL F r).isRowFiniteMatrix]
  refine ⟨(isPosLowerBidiag_hatL F r).nonneg, funext fun i ↦ ?_⟩
  have hsub : p - 1 - (p - 1 - r.1) = r.1 := by omega
  have hr' : (⟨p - 1 - (p - 1 - r.1), by omega⟩ : Fin p) = r := Fin.ext hsub
  rw [hatL_def, stochDiagMat_def, semiMulVec_semiDiag_mul,
    semiMulVec_semiMul (F.hL r).isRowFiniteMatrix (isRowFiniteMatrix_semiDiag _),
    semiMulVec_semiDiag_ones]
  have hvec := stochDiagVec_add_succ F (m := p - 1 - r.1) (by omega)
  rw [hr'] at hvec
  rw [← hvec]
  exact inv_mul_cancel₀ (ne_of_gt (stochDiagVec_pos F (q + (p - 1 - r.1) + 1) i))

private lemma isRowFiniteMatrix_stochDiagMat {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) (k : ℕ) : Kernel.IsRowFiniteMatrix (stochDiagMat F k) := by
  rw [stochDiagMat_def]; exact isRowFiniteMatrix_semiDiag _

private lemma semiLower_stoch_pull {p q : ℕ} {T : ℕ → ℕ → ℝ} (F : PosBidiagFactorization p q T) :
    ∀ m ≤ p,
      semiMul (semiListProd ((List.ofFn F.L).drop (p - m))) (stochDiagMat F q) =
        semiMul (stochDiagMat F (q + m))
          (semiListProd ((List.ofFn (hatL F)).drop (p - m)))
  | 0, _ => by simp [List.drop_of_length_le]
  | m + 1, hm => by
    have hm' : m < p := Nat.lt_of_succ_le hm
    have hidx : p - (m + 1) < p := by omega
    have hstep : p - (m + 1) + 1 = p - m := by omega
    let r : Fin p := ⟨p - (m + 1), hidx⟩
    have hmr : p - 1 - r.1 = m := by simp [r]; omega
    have hhat : semiMul (F.L r) (stochDiagMat F (q + m)) =
        semiMul (stochDiagMat F (q + (m + 1))) (hatL F r) := by
      ext i j
      rw [stochDiagMat_def, stochDiagMat_def, semiMul_diag, semiDiag_mul, hatL_apply, hmr,
        ← Nat.add_assoc, ← mul_assoc,
        mul_inv_cancel₀ (ne_of_gt (stochDiagVec_pos F (q + m + 1) i)), one_mul]
    have hfinDrop : Kernel.IsRowFiniteMatrix (semiListProd ((List.ofFn F.L).drop (p - m))) :=
      semiListProd_isRowFiniteMatrix _ fun A hA ↦
        semiMul_isRowFinite_ofFn_lower F.hL A (List.mem_of_mem_drop hA)
    rw [drop_ofFn F.L hidx, drop_ofFn (hatL F) hidx, hstep, semiListProd_cons, semiListProd_cons,
      semiMul_assoc (F.hL r).isRowFiniteMatrix hfinDrop,
      semiLower_stoch_pull F m (Nat.le_of_lt hm'),
      ← semiMul_assoc (F.hL r).isRowFiniteMatrix (isRowFiniteMatrix_stochDiagMat F (q + m)),
      hhat,
      semiMul_assoc (isRowFiniteMatrix_stochDiagMat F (q + (m + 1)))
        (isPosLowerBidiag_hatL F r).isRowFiniteMatrix]

/-- Telescoping factorization identity `T = δ_{q+p} L̂_1 ⋯ L̂_p Û_q ⋯ Û_1`. -/
theorem PosBidiagFactorization.factor_eq_stochDiag_mul {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) :
    T = semiMul (stochDiagMat F (q + p))
      (semiMul (semiListProd (List.ofFn (hatL F)))
        (semiListProd (List.ofFn (hatU F)).reverse)) := by
  have hUpull := semiUpper_diag_pull (A := F.U) (B := hatU F) (D := stochDiagVec F)
    (fun s ↦ (F.hU s).isRowFiniteMatrix)
    (fun s ↦ (isPosUpperBidiag_hatU F s).isRowFiniteMatrix) rfl
    (fun s ↦ by
      ext i j
      rw [semiDiag_mul, hatU_apply, semiMul_diag, ← mul_assoc,
        mul_inv_cancel₀ (ne_of_gt (stochDiagVec_pos F (s.1 + 1) i)), one_mul]) q le_rfl
  rw [take_ofFn_self, take_ofFn_self] at hUpull
  have hLpull := semiLower_stoch_pull F p le_rfl
  simp only [Nat.sub_self, List.drop_zero] at hLpull
  have hfinL : Kernel.IsRowFiniteMatrix (semiListProd (List.ofFn F.L)) :=
    semiListProd_isRowFiniteMatrix _ (semiMul_isRowFinite_ofFn_lower F.hL)
  have hfinHatL : Kernel.IsRowFiniteMatrix (semiListProd (List.ofFn (hatL F))) :=
    semiListProd_isRowFiniteMatrix _
      (semiMul_isRowFinite_ofFn_lower fun r ↦ isPosLowerBidiag_hatL F r)
  conv_lhs => rw [F.factor_eq]
  rw [← hUpull, ← stochDiagMat_def,
    ← semiMul_assoc hfinL (isRowFiniteMatrix_stochDiagMat F q), hLpull,
    semiMul_assoc (isRowFiniteMatrix_stochDiagMat F (q + p)) hfinHatL]

/-- If `T` is stochastic and admits a PBF `F`, then the top recursive diagonal vector satisfies
`stochDiagVec F (q + p) = onesVec`. -/
theorem PosBidiagFactorization.stochDiagVec_top_eq_ones {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) (hT : Kernel.IsStochasticMatrix T) :
    stochDiagVec F (q + p) = onesVec := by
  have hfinHatL : ∀ A ∈ List.ofFn (hatL F), Kernel.IsRowFiniteMatrix A :=
    semiMul_isRowFinite_ofFn_lower (isPosLowerBidiag_hatL F)
  have hfinHatU : ∀ A ∈ (List.ofFn (hatU F)).reverse, Kernel.IsRowFiniteMatrix A :=
    semiMul_isRowFinite_ofFn_upper_rev (isPosUpperBidiag_hatU F)
  have hprodFin : Kernel.IsRowFiniteMatrix
      (semiMul (semiListProd (List.ofFn (hatL F)))
        (semiListProd (List.ofFn (hatU F)).reverse)) :=
    semiMul_isRowFiniteMatrix (semiListProd_isRowFiniteMatrix _ hfinHatL)
      (semiListProd_isRowFiniteMatrix _ hfinHatU)
  have hprodStoch : Kernel.IsStochasticMatrix
      (semiMul (semiListProd (List.ofFn (hatL F)))
        (semiListProd (List.ofFn (hatU F)).reverse)) :=
    semiMul_stochastic (semiListProd_isRowFiniteMatrix _ hfinHatL)
      (semiListProd_isRowFiniteMatrix _ hfinHatU)
      (semiListProd_stochastic _ hfinHatL fun A hA ↦ by
        rcases List.mem_ofFn.mp hA with ⟨r, rfl⟩; exact isStochasticMatrix_hatL F r)
      (semiListProd_stochastic _ hfinHatU fun A hA ↦ by
        rw [List.mem_reverse] at hA; rcases List.mem_ofFn.mp hA with ⟨s, rfl⟩
        exact isStochasticMatrix_hatU F s)
  have h1 := ((isStochasticMatrix_iff_semiMulVec_ones F.isRowFiniteMatrix).mp hT).2
  have h2 := ((isStochasticMatrix_iff_semiMulVec_ones hprodFin).mp hprodStoch).2
  rw [F.factor_eq_stochDiag_mul, stochDiagMat_def,
    semiMulVec_semiMul (isRowFiniteMatrix_semiDiag _) hprodFin, h2,
    semiMulVec_semiDiag_ones] at h1
  exact h1

/-- Any semi-infinite stochastic matrix admitting a positive bidiagonal factorization admits a
stochastic bidiagonal factorization with factors `hatL F` and `hatU F`. -/
noncomputable def PosBidiagFactorization.toStochBidiagFactorization {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) (hT : Kernel.IsStochasticMatrix T) :
    StochBidiagFactorization p q T where
  L := hatL F
  U := hatU F
  hL := isPosLowerBidiag_hatL F
  hU := isPosUpperBidiag_hatU F
  hL_stoch := isStochasticMatrix_hatL F
  hU_stoch := isStochasticMatrix_hatU F
  factor_eq := by
    conv_lhs => rw [F.factor_eq_stochDiag_mul]
    rw [stochDiagMat_def, F.stochDiagVec_top_eq_ones hT, semiDiag_onesVec, semiOne_mul]

@[simp] theorem PosBidiagFactorization.toStochBidiagFactorization_L {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) (hT : Kernel.IsStochasticMatrix T) (r : Fin p) :
    (F.toStochBidiagFactorization hT).L r = hatL F r := by rfl

@[simp] theorem PosBidiagFactorization.toStochBidiagFactorization_U {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) (hT : Kernel.IsStochasticMatrix T) (s : Fin q) :
    (F.toStochBidiagFactorization hT).U s = hatU F s := by rfl

/-- Any semi-infinite stochastic matrix admitting a normalized positive bidiagonal factorization
admits a stochastic bidiagonal factorization. -/
noncomputable def NormPosBidiagFactorization.toStochBidiagFactorization {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hT : Kernel.IsStochasticMatrix T) :
    StochBidiagFactorization p q T :=
  if hpq : 0 < p ∨ 0 < q then
    (F.toPosBidiagFactorization hpq).toStochBidiagFactorization hT
  else
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    { L := fun r ↦ absurd r.2 (by omega)
      U := fun s ↦ absurd s.2 (by omega)
      hL := fun r ↦ absurd r.2 (by omega)
      hU := fun s ↦ absurd s.2 (by omega)
      hL_stoch := fun r ↦ absurd r.2 (by omega)
      hU_stoch := fun s ↦ absurd s.2 (by omega)
      factor_eq := by
        subst hp; subst hq
        have hTeq : T = semiDiag F.Δ := by
          simpa [List.ofFn_zero] using F.factor_eq
        have hones : F.Δ = onesVec := by
          have h1 := ((isStochasticMatrix_iff_semiMulVec_ones F.isRowFiniteMatrix).mp hT).2
          rw [hTeq, semiMulVec_semiDiag_ones] at h1
          exact h1
        simp [hTeq, hones, semiDiag_onesVec, List.ofFn_zero] }

/-! ### 2. Finite recursive positive diagonals and stochastic factorization -/

/-- Recursive positive diagonal vectors associated with a finite PBF. -/
noncomputable def finStochDiagVec {N p q : ℕ} {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (F : FinPosBidiagFactorization N p q A) : ℕ → Fin (N + 1) → ℝ
  | 0 => fun _ ↦ 1
  | k + 1 =>
    if hk : k < q then
      (F.U ⟨k, hk⟩).mulVec (finStochDiagVec F k)
    else if hkp : k - q < p then
      (F.L ⟨p - 1 - (k - q), by omega⟩).mulVec (finStochDiagVec F k)
    else
      finStochDiagVec F k

@[simp] theorem finStochDiagVec_zero {N p q : ℕ} {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (F : FinPosBidiagFactorization N p q A) : finStochDiagVec F 0 = fun _ ↦ 1 := by rfl

theorem finStochDiagVec_succ_of_lt {N p q : ℕ} {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (F : FinPosBidiagFactorization N p q A) {k : ℕ} (hk : k < q) :
    finStochDiagVec F (k + 1) = (F.U ⟨k, hk⟩).mulVec (finStochDiagVec F k) := by
  simp [finStochDiagVec, hk]

theorem finStochDiagVec_add_succ {N p q : ℕ} {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (F : FinPosBidiagFactorization N p q A) {m : ℕ} (hm : m < p) :
    finStochDiagVec F (q + m + 1) =
      (F.L ⟨p - 1 - m, by omega⟩).mulVec (finStochDiagVec F (q + m)) := by
  have h1 : ¬ (q + m < q) := by omega
  simp [finStochDiagVec, h1, hm]

/-- Recursive positive diagonal matrices associated with a finite PBF. -/
noncomputable def finStochDiagMat {N p q : ℕ} {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (F : FinPosBidiagFactorization N p q A) (k : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal (finStochDiagVec F k)

theorem finStochDiagMat_def {N p q : ℕ} {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (F : FinPosBidiagFactorization N p q A) (k : ℕ) :
    finStochDiagMat F k = Matrix.diagonal (finStochDiagVec F k) := by rfl

@[simp] theorem finStochDiagMat_apply {N p q : ℕ} {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (F : FinPosBidiagFactorization N p q A) (k : ℕ) (i j : Fin (N + 1)) :
    finStochDiagMat F k i j = if i = j then finStochDiagVec F k i else 0 := by
  simp [finStochDiagMat, Matrix.diagonal_apply]

/-- Every entry of every finite recursive diagonal vector `finStochDiagVec F k` is positive. -/
theorem finStochDiagVec_pos {N p q : ℕ} {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (F : FinPosBidiagFactorization N p q A) : ∀ k i, 0 < finStochDiagVec F k i
  | 0, _ => by simp
  | k + 1, i => by
    have ih := finStochDiagVec_pos F k
    unfold finStochDiagVec
    split_ifs with hk hkp
    · have hU := F.hU ⟨k, hk⟩
      rw [Matrix.mulVec, dotProduct]
      exact lt_of_lt_of_le (mul_pos (hU.1 i) (ih i))
        (Finset.single_le_sum (fun m _ ↦ mul_nonneg (hU.nonneg i m) (le_of_lt (ih m)))
          (Finset.mem_univ i))
    · have hL := F.hL ⟨p - 1 - (k - q), by omega⟩
      rw [Matrix.mulVec, dotProduct]
      exact lt_of_lt_of_le (mul_pos (hL.1 i) (ih i))
        (Finset.single_le_sum (fun m _ ↦ mul_nonneg (hL.nonneg i m) (le_of_lt (ih m)))
          (Finset.mem_univ i))
    · exact ih i

/-- Finite stochastic upper bidiagonal factor `Û_j = δ_j⁻¹ 𝒰_j δ_{j-1}` (0-indexed `s : Fin q`). -/
noncomputable def finHatU {N p q : ℕ} {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (F : FinPosBidiagFactorization N p q A) (s : Fin q) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal (fun i ↦ (finStochDiagVec F (s.1 + 1) i)⁻¹) * F.U s * finStochDiagMat F s.1

theorem finHatU_def {N p q : ℕ} {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (F : FinPosBidiagFactorization N p q A) (s : Fin q) :
    finHatU F s = Matrix.diagonal (fun i ↦ (finStochDiagVec F (s.1 + 1) i)⁻¹) *
      F.U s * finStochDiagMat F s.1 := by rfl

@[simp] theorem finHatU_apply {N p q : ℕ} {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (F : FinPosBidiagFactorization N p q A) (s : Fin q) (i j : Fin (N + 1)) :
    finHatU F s i j = (finStochDiagVec F (s.1 + 1) i)⁻¹ * F.U s i j *
      finStochDiagVec F s.1 j := by
  simp [finHatU, finStochDiagMat, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Finite stochastic lower bidiagonal factor `L̂_i = δ_{q+p-i+1}⁻¹ ℒ_i δ_{q+p-i}`. -/
noncomputable def finHatL {N p q : ℕ} {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (F : FinPosBidiagFactorization N p q A) (r : Fin p) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal (fun i ↦ (finStochDiagVec F (q + (p - 1 - r.1) + 1) i)⁻¹) *
    F.L r * finStochDiagMat F (q + (p - 1 - r.1))

theorem finHatL_def {N p q : ℕ} {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (F : FinPosBidiagFactorization N p q A) (r : Fin p) :
    finHatL F r = Matrix.diagonal (fun i ↦ (finStochDiagVec F (q + (p - 1 - r.1) + 1) i)⁻¹) *
      F.L r * finStochDiagMat F (q + (p - 1 - r.1)) := by rfl

@[simp] theorem finHatL_apply {N p q : ℕ} {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (F : FinPosBidiagFactorization N p q A) (r : Fin p) (i j : Fin (N + 1)) :
    finHatL F r i j = (finStochDiagVec F (q + (p - 1 - r.1) + 1) i)⁻¹ *
      F.L r i j * finStochDiagVec F (q + (p - 1 - r.1)) j := by
  simp [finHatL, finStochDiagMat, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Each finite rescaled upper factor `finHatU F s` is positive upper bidiagonal. -/
theorem isFinPosUpperBidiag_finHatU {N p q : ℕ} {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (F : FinPosBidiagFactorization N p q A) (s : Fin q) : IsFinPosUpperBidiag (finHatU F s) :=
  isFinPosUpperBidiag_diag_mul_diag (F.hU s)
    (fun i ↦ inv_pos.mpr (finStochDiagVec_pos F (s.1 + 1) i)) (finStochDiagVec_pos F s.1)

/-- Each finite rescaled lower factor `finHatL F r` is positive lower bidiagonal. -/
theorem isFinPosLowerBidiag_finHatL {N p q : ℕ} {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (F : FinPosBidiagFactorization N p q A) (r : Fin p) : IsFinPosLowerBidiag (finHatL F r) :=
  isFinPosLowerBidiag_diag_mul_diag (F.hL r)
    (fun i ↦ inv_pos.mpr (finStochDiagVec_pos F (q + (p - 1 - r.1) + 1) i))
    (finStochDiagVec_pos F (q + (p - 1 - r.1)))

/-- Each finite rescaled upper factor `finHatU F s` is a stochastic matrix. -/
theorem isStochasticMatrix_finHatU {N p q : ℕ} {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (F : FinPosBidiagFactorization N p q A) (s : Fin q) :
    ProbabilityTheory.IsStochasticMatrix (finHatU F s) := by
  rw [ProbabilityTheory.isStochasticMatrix_iff]
  refine ⟨(isFinPosUpperBidiag_finHatU F s).nonneg, fun i ↦ ?_⟩
  have hsum : ∑ j, finHatU F s i j =
      (finStochDiagVec F (s.1 + 1) i)⁻¹ *
        ((F.U s).mulVec (finStochDiagVec F s.1) i) := by
    simp only [finHatU_apply, Matrix.mulVec, dotProduct, mul_assoc, Finset.mul_sum]
  rw [hsum, ← finStochDiagVec_succ_of_lt F s.2]
  exact inv_mul_cancel₀ (ne_of_gt (finStochDiagVec_pos F (s.1 + 1) i))

/-- Each finite rescaled lower factor `finHatL F r` is a stochastic matrix. -/
theorem isStochasticMatrix_finHatL {N p q : ℕ} {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (F : FinPosBidiagFactorization N p q A) (r : Fin p) :
    ProbabilityTheory.IsStochasticMatrix (finHatL F r) := by
  rw [ProbabilityTheory.isStochasticMatrix_iff]
  refine ⟨(isFinPosLowerBidiag_finHatL F r).nonneg, fun i ↦ ?_⟩
  have hsub : p - 1 - (p - 1 - r.1) = r.1 := by omega
  have hr' : (⟨p - 1 - (p - 1 - r.1), by omega⟩ : Fin p) = r := Fin.ext hsub
  have hvec := finStochDiagVec_add_succ F (m := p - 1 - r.1) (by omega)
  rw [hr'] at hvec
  have hsum : ∑ j, finHatL F r i j =
      (finStochDiagVec F (q + (p - 1 - r.1) + 1) i)⁻¹ *
        ((F.L r).mulVec (finStochDiagVec F (q + (p - 1 - r.1))) i) := by
    simp only [finHatL_apply, Matrix.mulVec, dotProduct, mul_assoc, Finset.mul_sum]
  rw [hsum, ← hvec]
  exact inv_mul_cancel₀ (ne_of_gt (finStochDiagVec_pos F (q + (p - 1 - r.1) + 1) i))

private lemma finLower_stoch_pull {N p q : ℕ} {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (F : FinPosBidiagFactorization N p q A) :
    ∀ m ≤ p,
      ((List.ofFn F.L).drop (p - m)).prod * finStochDiagMat F q =
        finStochDiagMat F (q + m) * ((List.ofFn (finHatL F)).drop (p - m)).prod
  | 0, _ => by simp [List.drop_of_length_le]
  | m + 1, hm => by
    have hm' : m < p := Nat.lt_of_succ_le hm
    have hidx : p - (m + 1) < p := by omega
    have hstep : p - (m + 1) + 1 = p - m := by omega
    let r : Fin p := ⟨p - (m + 1), hidx⟩
    have hmr : p - 1 - r.1 = m := by simp [r]; omega
    have hhat : F.L r * finStochDiagMat F (q + m) =
        finStochDiagMat F (q + (m + 1)) * finHatL F r := by
      ext i j
      simp only [finStochDiagMat_def, Matrix.mul_diagonal, Matrix.diagonal_mul, finHatL_apply, hmr]
      rw [← Nat.add_assoc, ← mul_assoc, ← mul_assoc,
        mul_inv_cancel₀ (ne_of_gt (finStochDiagVec_pos F (q + m + 1) i)), one_mul]
    rw [drop_ofFn F.L hidx, drop_ofFn (finHatL F) hidx, hstep, List.prod_cons, List.prod_cons,
      Matrix.mul_assoc, finLower_stoch_pull F m (Nat.le_of_lt hm'), ← Matrix.mul_assoc, hhat,
      Matrix.mul_assoc]

/-- Finite telescoping factorization identity `A = δ_{q+p} L̂_1 ⋯ L̂_p Û_q ⋯ Û_1`. -/
theorem FinPosBidiagFactorization.factor_eq_finStochDiag_mul {N p q : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (F : FinPosBidiagFactorization N p q A) :
    A = finStochDiagMat F (q + p) *
      ((List.ofFn (finHatL F)).prod * (List.ofFn (finHatU F)).reverse.prod) := by
  have hUpull := finUpper_diag_pull (A := F.U) (B := finHatU F) (D := finStochDiagVec F) rfl
    (fun s ↦ by
      ext i j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, finHatU_apply]
      rw [← mul_assoc, ← mul_assoc,
        mul_inv_cancel₀ (ne_of_gt (finStochDiagVec_pos F (s.1 + 1) i)), one_mul]) q le_rfl
  rw [take_ofFn_self, take_ofFn_self] at hUpull
  have hLpull := finLower_stoch_pull F p le_rfl
  simp only [Nat.sub_self, List.drop_zero] at hLpull
  conv_lhs => rw [F.factor_eq]
  rw [← hUpull, ← finStochDiagMat_def, ← Matrix.mul_assoc, hLpull, Matrix.mul_assoc]

private lemma isStochasticMatrix_listProd_fin {N : ℕ} :
    ∀ (l : List (Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)),
      (∀ M ∈ l, ProbabilityTheory.IsStochasticMatrix M) →
      ProbabilityTheory.IsStochasticMatrix l.prod
  | [], _ => ProbabilityTheory.isStochasticMatrix_one
  | M :: l, hl => (hl M List.mem_cons_self).mul
      (isStochasticMatrix_listProd_fin l fun B hB ↦ hl B (List.mem_cons_of_mem M hB))

/-- If a finite matrix `A` is stochastic and admits a PBF `F`, then `finStochDiagVec F (q + p)`
is identically `1`. -/
theorem FinPosBidiagFactorization.finStochDiagVec_top_eq_ones {N p q : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (F : FinPosBidiagFactorization N p q A)
    (hA : ProbabilityTheory.IsStochasticMatrix A) :
    finStochDiagVec F (q + p) = fun _ ↦ 1 := by
  have hprodStoch : ProbabilityTheory.IsStochasticMatrix
      ((List.ofFn (finHatL F)).prod * (List.ofFn (finHatU F)).reverse.prod) :=
    (isStochasticMatrix_listProd_fin _ fun M hM ↦ by
      rcases List.mem_ofFn.mp hM with ⟨r, rfl⟩; exact isStochasticMatrix_finHatL F r).mul
      (isStochasticMatrix_listProd_fin _ fun M hM ↦ by
        rw [List.mem_reverse] at hM; rcases List.mem_ofFn.mp hM with ⟨s, rfl⟩
        exact isStochasticMatrix_finHatU F s)
  ext i
  have h1 : ∑ j, A i j = 1 := ((ProbabilityTheory.isStochasticMatrix_iff A).mp hA).2 i
  have h2 : ∑ j, ((List.ofFn (finHatL F)).prod * (List.ofFn (finHatU F)).reverse.prod) i j = 1 :=
    ((ProbabilityTheory.isStochasticMatrix_iff _).mp hprodStoch).2 i
  rw [F.factor_eq_finStochDiag_mul, finStochDiagMat_def] at h1
  simp only [Matrix.diagonal_mul, ← Finset.mul_sum, h2, mul_one] at h1
  exact h1

/-- Any finite stochastic matrix admitting a positive bidiagonal factorization admits a finite
stochastic bidiagonal factorization with factors `finHatL F` and `finHatU F`. -/
noncomputable def FinPosBidiagFactorization.toFinStochBidiagFactorization {N p q : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (F : FinPosBidiagFactorization N p q A)
    (hA : ProbabilityTheory.IsStochasticMatrix A) :
    FinStochBidiagFactorization N p q A where
  L := finHatL F
  U := finHatU F
  hL := isFinPosLowerBidiag_finHatL F
  hU := isFinPosUpperBidiag_finHatU F
  hL_stoch := isStochasticMatrix_finHatL F
  hU_stoch := isStochasticMatrix_finHatU F
  factor_eq := by
    conv_lhs => rw [F.factor_eq_finStochDiag_mul]
    rw [finStochDiagMat_def, F.finStochDiagVec_top_eq_ones hA, Matrix.diagonal_one, Matrix.one_mul]

@[simp] theorem FinPosBidiagFactorization.toFinStochBidiagFactorization_L {N p q : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (F : FinPosBidiagFactorization N p q A)
    (hA : ProbabilityTheory.IsStochasticMatrix A) (r : Fin p) :
    (F.toFinStochBidiagFactorization hA).L r = finHatL F r := by rfl

@[simp] theorem FinPosBidiagFactorization.toFinStochBidiagFactorization_U {N p q : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (F : FinPosBidiagFactorization N p q A)
    (hA : ProbabilityTheory.IsStochasticMatrix A) (s : Fin q) :
    (F.toFinStochBidiagFactorization hA).U s = finHatU F s := by rfl

/-- Any finite stochastic matrix admitting a normalized positive bidiagonal factorization admits
a finite stochastic bidiagonal factorization. -/
noncomputable def FinNormPosBidiagFactorization.toFinStochBidiagFactorization {N p q : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (F : FinNormPosBidiagFactorization N p q A)
    (hA : ProbabilityTheory.IsStochasticMatrix A) :
    FinStochBidiagFactorization N p q A :=
  if hpq : 0 < p ∨ 0 < q then
    (F.toFinPosBidiagFactorization hpq).toFinStochBidiagFactorization hA
  else
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    { L := fun r ↦ absurd r.2 (by omega)
      U := fun s ↦ absurd s.2 (by omega)
      hL := fun r ↦ absurd r.2 (by omega)
      hU := fun s ↦ absurd s.2 (by omega)
      hL_stoch := fun r ↦ absurd r.2 (by omega)
      hU_stoch := fun s ↦ absurd s.2 (by omega)
      factor_eq := by
        subst hp; subst hq
        have hAeq : A = Matrix.diagonal F.Δ := by
          simpa [List.ofFn_zero] using F.factor_eq
        have hΔ1 : F.Δ = fun _ ↦ 1 := by
          ext i
          have h1 := ((ProbabilityTheory.isStochasticMatrix_iff A).mp hA).2 i
          simpa [hAeq, Matrix.diagonal_apply] using h1
        simp [hAeq, hΔ1, Matrix.diagonal_one, List.ofFn_zero] }

end Papers.arxiv_2601_10890
