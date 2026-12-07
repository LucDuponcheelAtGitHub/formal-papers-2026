module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdessatar Souissi, Amenallah Andolsi,
   "AKLT State is Indeed the Observation Process of a causal Hidden quantum Markov Model",
   arXiv:2605.24431 (v2), https://arxiv.org/abs/2605.24431. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24431.AKLTRealization

/-!
# Counterexamples and Sharp Repairs for Local Typographical / Normalization Discrepancies

This module records formal counterexamples under standard Lean axioms for four minor repairable
typographical/normalization discrepancies in `arXiv:2605.24431v2` (all resolved by the authors' own
proof formulas or standard Kraus order so that 100% of downstream theorems hold; see
`README.md#formalization-notes`):

1. **Lemma 2.2(b) composition order (Lemma 2.2(b), Eq. (8),
   `AKLT_as_observation_of_HQMM.tex:238-240`)**: prints covariant composition
   `\widehat{Y ⊗ Z} = \widehat{Y} ∘ \widehat{Z}`, whereas Appendix A line 1009 derives
   the sharp contravariant composition `\widehat{Y ⊗ Z} = \widehat{Z} ∘ \widehat{Y}` (formalized in
   `Papers.arxiv_2605_24431.akltHatOp_blockTensor`). We prove
   `Papers.arxiv_2605_24431.akltHatOp_blockTensor_ne_comp` and
   `Papers.arxiv_2605_24431.not_forall_akltHatOp_blockTensor_eq_comp`.
2. **FCS transition expectation matrix-element transposition (Eq. (12),
   `AKLT_as_observation_of_HQMM.tex:422-431`)**: prints `⟨k'|Y|k⟩ A_kᴴ X A_{k'}` instead of
   `⟨k|Y|k'⟩ A_kᴴ X A_{k'}` and claims complete positivity at line 431. We prove that the literal
   map `akltLiteralFCSTransition` is not even positive
   (`not_isPositiveMap_akltLiteralFCSTransition`,
   `not_isCompletelyPositiveMap_akltLiteralFCSTransition`,
   `not_isTransitionExpectation_akltLiteralFCSTransition`), whereas the repaired `akltFCSTransition`
   is a completely positive unital transition expectation
   (`isTransitionExpectation_akltFCSTransition`) and reality of `akltA` still makes factorized
   traces agree (`iterated_literal_akltFCSSlice_eq_akltLocalState`).
3. **Trace normalization `Tr` vs. `(1/2) Tr` (Eq. (13),
   `AKLT_as_observation_of_HQMM.tex:418,450-460`, and Theorem 3.2,
   `AKLT_as_observation_of_HQMM.tex:682`)**: writes
   unnormalized `Tr` on `M_2(ℂ)` before the proof of Theorem 3.2 (`line 697`) specifies the
   normalized trace state `φ_{H,1} = (1/2) Tr`. Because `Tr(1_2) = 2 ≠ 1`, unnormalized `Tr` gives
   `2 ≠ 1 = ω_AKLT(1)` on identity observables
   (`Papers.arxiv_2605_24431.unnormalized_trace_fcs_ne_akltLocalState`,
   `Papers.arxiv_2605_24431.unnormalized_trace_hqmm_ne_akltLocalState`).
4. **Single-step Kraus matrix-element transposition (Eq. (18),
   `AKLT_as_observation_of_HQMM.tex:670-676`)**: writes `⟨l_t|Y_t|k_t⟩` instead of `⟨k_t|Y_t|l_t⟩`
   when expanding Eq. (17) via Eq. (14). We prove that the
   single-step operators differ on `M_2(ℂ)`
   (`Papers.arxiv_2605_24431.akltCausalBlockMap_ne_transposed_kraus`), while also proving that
   their `n`-fold iteration on `1_2` under `(1/2) Tr` nevertheless agrees with `akltLocalState` by
   reality of `akltA`
   (`Papers.arxiv_2605_24431.iterated_transposed_akltBlockMap_eq_akltLocalState`).
-/

public section

noncomputable section

open Matrix Complex
open scoped ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_2605_24431

/-! ### 1. Counterexample to Literal Covariant Order in Lemma 2.2(b) -/

/-- Explicit `n = m = 1` counterexample to the literal covariant order
`\widehat{Y ⊗ Z} = \widehat{Y} ∘ \widehat{Z}` in Eq. (8): for
`Y = |+⟩⟨+|` and `Z = |-⟩⟨-|`, `\widehat{Y ⊗ Z}(|↑⟩⟨↑|) = (4/9) |↑⟩⟨↑|` whereas
`(\widehat{Y} ∘ \widehat{Z})(|↑⟩⟨↑|) = 0`. -/
theorem akltHatOp_blockTensor_ne_comp :
    let Y : Matrix (Fin 1 → Fin 3) (Fin 1 → Fin 3) ℂ := Matrix.single (fun _ ↦ 0) (fun _ ↦ 0) 1
    let Z : Matrix (Fin 1 → Fin 3) (Fin 1 → Fin 3) ℂ := Matrix.single (fun _ ↦ 2) (fun _ ↦ 2) 1
    akltHatOp (1 + 1) (blockTensor 1 1 Y Z) ≠ (akltHatOp 1 Y).comp (akltHatOp 1 Z) := by
  intro Y Z hEq
  have hM := congr_fun₂ (LinearMap.congr_fun hEq (Matrix.single 0 0 1)) 0 0
  rw [akltHatOp_blockTensor, LinearMap.comp_apply, LinearMap.comp_apply] at hM
  have hsingle {x : Fin 3} (M : Matrix (Fin 2) (Fin 2) ℂ) :
      akltHatOp 1 (Matrix.single (fun _ ↦ x) (fun _ ↦ x) 1) M =
        (akltA x)ᴴ * M * akltA x := by
    let c₀ : Fin 1 → Fin 3 := fun _ ↦ x
    rw [akltHatOp_apply, Finset.sum_eq_single c₀]
    · rw [Finset.sum_eq_single c₀]
      · simp [c₀]
      · intro l _ hlc
        rw [Matrix.single_apply, ite_eq_right_iff.mpr fun h ↦ (hlc h.2.symm).elim, zero_smul]
      · simp
    · intro k _ hkc
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [Matrix.single_apply, ite_eq_right_iff.mpr fun h ↦ (hkc h.1.symm).elim, zero_smul]
    · simp
  dsimp only [Y, Z] at hM
  rw [hsingle, hsingle, hsingle, hsingle] at hM
  rw [akltA_conjTranspose_zero, akltA_conjTranspose_two, akltA_zero_eq, akltA_two_eq] at hM
  have hsq : ((Real.sqrt (2 / 3) : ℂ)) * ((Real.sqrt (2 / 3) : ℂ)) = (2 / 3 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.single_apply, and_self, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero,
    zero_add] at hM
  have hcalc :
      (-(Real.sqrt (2 / 3) : ℂ)) * (-(Real.sqrt (2 / 3) : ℂ)) * (Real.sqrt (2 / 3) : ℂ) *
          (Real.sqrt (2 / 3) : ℂ) = (4 / 9 : ℂ) := by
    calc (-(Real.sqrt (2 / 3) : ℂ)) * (-(Real.sqrt (2 / 3) : ℂ)) * (Real.sqrt (2 / 3) : ℂ) *
            (Real.sqrt (2 / 3) : ℂ)
        = ((Real.sqrt (2 / 3) : ℂ) * (Real.sqrt (2 / 3) : ℂ)) *
            ((Real.sqrt (2 / 3) : ℂ) * (Real.sqrt (2 / 3) : ℂ)) := by ring
      _ = (2 / 3 : ℂ) * (2 / 3 : ℂ) := by rw [hsq]
      _ = (4 / 9 : ℂ) := by norm_num
  have h49 : (4 / 9 : ℂ) = 0 := by linear_combination -hcalc + hM
  norm_num at h49

/-- Negation of the universally quantified covariant composition law in
Eq. (8) (`AKLT_as_observation_of_HQMM.tex:238-240`). -/
theorem not_forall_akltHatOp_blockTensor_eq_comp :
    ¬ ∀ (n m : ℕ)
        (Y : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ)
        (Z : Matrix (Fin m → Fin 3) (Fin m → Fin 3) ℂ),
        akltHatOp (n + m) (blockTensor n m Y Z) = (akltHatOp n Y).comp (akltHatOp m Z) := by
  intro hall
  exact akltHatOp_blockTensor_ne_comp (hall 1 1 _ _)

/-! ### 2. Counterexamples to Unnormalized Trace `Tr` on `M_2(ℂ)` -/

/-- Unnormalized `Matrix.trace` on `Matrix (Fin 2) (Fin 2) ℂ` is not unital (`Tr(1_2) = 2 ≠ 1`). -/
theorem unnormalized_trace_one_ne_one :
    (1 : Matrix (Fin 2) (Fin 2) ℂ).trace ≠ 1 := by
  rw [Matrix.trace_one]
  norm_num

/-- Disproof of the unnormalized FCS trace formula Eq. (13)
(`AKLT_as_observation_of_HQMM.tex:451-459`): without the `1/2` normalization factor on `ρ = Tr`,
evaluating on `1_3^{⊗ m}` gives `2 ≠ 1 = ω_AKLT(1_3^{⊗ m})`. -/
theorem unnormalized_trace_fcs_ne_akltLocalState (m : ℕ) :
    let Y : Fin m → Matrix (Fin 3) (Fin 3) ℂ := fun _ ↦ 1
    (Fin.foldr m (fun i X ↦ akltFCSSlice (Y i) X) 1).trace ≠
      akltLocalState m (Matrix.piKronecker Y) := by
  intro Y hEq
  have h1 : Matrix.piKronecker Y = 1 := Matrix.piKronecker_one
  have hlhs := akltLocalState_piKronecker_eq_fcs m Y
  rw [h1, akltLocalState_one] at hlhs hEq
  rw [hEq] at hlhs
  norm_num at hlhs

/-- Disproof of using the unnormalized trace `φ_{H,0} = Tr` in Theorem 3.2
(`AKLT_as_observation_of_HQMM.tex:682`, repaired to
`φ_{H,1} = (1/2) Tr` on line 697): applying `Matrix.trace` to the `n`-site causal chain map at `1`
gives `2 ≠ 1 = akltLocalState n 1`. -/
theorem unnormalized_trace_hqmm_ne_akltLocalState (n : ℕ) :
    (akltCausalHQMM.causalChainMap 0 n (observableEmbed 2 3 n 1)).trace ≠
      akltLocalState n 1 := by
  have hhalf :
      (1 / 2 : ℂ) * (akltCausalHQMM.causalChainMap 0 n (observableEmbed 2 3 n 1)).trace = 1 := by
    calc (1 / 2 : ℂ) * (akltCausalHQMM.causalChainMap 0 n (observableEmbed 2 3 n 1)).trace
        = akltInitState (akltCausalHQMM.causalChainMap 0 n (observableEmbed 2 3 n 1)) :=
            (akltInitState_apply _).symm
      _ = akltCausalHQMM.observableLocalFunctional n 1 := by
            rw [CausalHQMM.observableLocalFunctional_apply, CausalHQMM.jointLocalFunctional_apply,
              akltCausalHQMM_initFunctional]
      _ = 1 := akltCausalHQMM.observableLocalFunctional_one n
  rw [akltLocalState_one]
  intro hEq
  rw [hEq] at hhalf
  norm_num at hhalf

/-! ### 3. Single-Step vs. Iterated Transposed Kraus Block Map -/

/-- Transposed single-step AKLT block map written in Eq. (18)
(`AKLT_as_observation_of_HQMM.tex:670-676`) with `⟨l|Y|k⟩` in place of `⟨k|Y|l⟩`. -/
def akltTransposedBlockMap (X_t : Matrix (Fin 2) (Fin 2) ℂ) (Y_t : Matrix (Fin 3) (Fin 3) ℂ)
    (Z : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℂ) * X_t.trace) • ∑ k : Fin 3, ∑ l : Fin 3, Y_t l k • (akltA k * Z * (akltA l)ᴴ)

/-- As operators on `Matrix (Fin 2) (Fin 2) ℂ`, `akltCausalHQMM.causalBlockMap`
(Eq. (17)) and `akltTransposedBlockMap` (Eq. (18))
do not coincide: at `X_t = 1_2`, `Y_t = |+⟩⟨0|`, and `Z = |↓⟩⟨↓|`, one gives `(-√2/3) |↑⟩⟨↓|` while
the other vanishes. -/
theorem akltCausalBlockMap_ne_transposed_kraus :
    let Y_t : Matrix (Fin 3) (Fin 3) ℂ := Matrix.single 0 1 1
    let Z : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 1 1
    akltCausalHQMM.causalBlockMap 0 1 Y_t Z ≠ akltTransposedBlockMap 1 Y_t Z := by
  intro Y_t Z hEq
  have h01 := congr_fun₂ hEq 0 1
  rw [akltCausalHQMM_causalBlockMap_apply, akltTransposedBlockMap, Matrix.trace_one] at h01
  have h01' : (akltA 0 * Z * (akltA 1)ᴴ) 0 1 = (akltA 1 * Z * (akltA 0)ᴴ) 0 1 := by
    simpa [Y_t, Fin.sum_univ_three] using h01
  rw [akltA_conjTranspose_one, akltA_conjTranspose_zero, akltA_zero_eq, akltA_one_eq,
    akltA_two_eq] at h01'
  simp only [Z, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.single_apply,
    Matrix.neg_apply] at h01'
  simp at h01'

/-- Iterating `akltTransposedBlockMap 1 (b m)` on `1_2` and applying `akltInitState = (1/2) Tr`
nevertheless yields `akltLocalState n (Matrix.piKronecker b)`
(Eq. (19)), because `akltTransposedBlockMap 1 (b m)` equals
`akltCausalHQMM.causalBlockMap m 1 (b m)ᵀ` and the AKLT matrices are real
(`trace_akltProd_mul_conjTranspose_comm`). -/
theorem iterated_transposed_akltBlockMap_eq_akltLocalState (n : ℕ)
    (b : Fin n → Matrix (Fin 3) (Fin 3) ℂ) :
    akltInitState (Fin.foldr n (fun m Z ↦ akltTransposedBlockMap 1 (b m) Z) 1) =
      akltLocalState n (Matrix.piKronecker b) := by
  have hstep (m : Fin n) (Z : Matrix (Fin 2) (Fin 2) ℂ) :
      akltTransposedBlockMap 1 (b m) Z = akltCausalHQMM.causalBlockMap m 1 (b m)ᵀ Z := by
    rw [akltTransposedBlockMap, akltCausalHQMM_causalBlockMap_apply]
    rfl
  have hfold :
      Fin.foldr n (fun m Z ↦ akltTransposedBlockMap 1 (b m) Z) 1 =
        Fin.foldr n (fun m Z ↦ akltCausalHQMM.causalBlockMap m 1 (b m)ᵀ Z) 1 :=
    congrArg (fun f ↦ Fin.foldr n f 1) (funext fun m ↦ funext fun Z ↦ hstep m Z)
  have hobs :
      akltInitState (Fin.foldr n (fun m Z ↦ akltCausalHQMM.causalBlockMap m 1 (b m)ᵀ Z) 1) =
        akltCausalHQMM.observableLocalFunctional n (Matrix.piKronecker fun m ↦ (b m)ᵀ) := by
    rw [CausalHQMM.observableLocalFunctional_kron, akltCausalHQMM_initFunctional]
  rw [hfold, hobs, akltCausalHQMM_observableLocalFunctional_kron,
    ← akltCausalHQMM_observableLocalFunctional_apply_eq,
    akltCausalHQMM_observableLocalFunctional_kron_transposed]
  rfl

/-! ### 4. Literal Eq. (12) FCS Transition Map Counterexample -/

/-- Literal FCS transition map written in Eq. (12)
(`AKLT_as_observation_of_HQMM.tex:423-430`) with transposed observable matrix element
`⟨k'|Y|k⟩` in place of `⟨k|Y|k'⟩`. -/
def akltLiteralFCSTransition :
    Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun M := ∑ k : Fin 3, ∑ k' : Fin 3, (akltA k)ᴴ * M.submatrix (·, k') (·, k) * akltA k'
  map_add' M N := by
    simp only [show ∀ k' k, (M + N).submatrix (·, k') (·, k) =
        M.submatrix (·, k') (·, k) + N.submatrix (·, k') (·, k) from fun _ _ ↦ rfl,
      Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [show ∀ k' k, (c • M).submatrix (·, k') (·, k) =
        c • M.submatrix (·, k') (·, k) from fun _ _ ↦ rfl,
      Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]

/-- Definitional evaluation of `akltLiteralFCSTransition`. -/
theorem akltLiteralFCSTransition_apply (M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) :
    akltLiteralFCSTransition M =
      ∑ k : Fin 3, ∑ k' : Fin 3, (akltA k)ᴴ * M.submatrix (·, k') (·, k) * akltA k' := by
  rfl

/-- Evaluation of `akltLiteralFCSTransition` on `X ⊗ₖ Y`. -/
@[simp]
theorem akltLiteralFCSTransition_kron
    (X : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (Fin 3) (Fin 3) ℂ) :
    akltLiteralFCSTransition (X ⊗ₖ Y) =
      ∑ k : Fin 3, ∑ k' : Fin 3, Y k' k • ((akltA k)ᴴ * X * akltA k') := by
  rw [akltLiteralFCSTransition_apply]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
  have hsub : (X ⊗ₖ Y).submatrix (·, k') (·, k) = Y k' k • X := by
    ext i j
    simp [mul_comm]
  rw [hsub, Matrix.mul_smul, Matrix.smul_mul]

/-- `akltFCSTransition` and `akltLiteralFCSTransition` do not coincide on `M_2(ℂ) ⊗ M_3(ℂ)`:
at `1 ⊗ₖ |+⟩⟨0|`, entry `(0, 1)` vanishes for `akltFCSTransition` but equals `√2 / 3` for
`akltLiteralFCSTransition`. -/
theorem akltFCSTransition_ne_literal :
    let Y : Matrix (Fin 3) (Fin 3) ℂ := Matrix.single 0 1 1
    akltFCSTransition ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Y) ≠
      akltLiteralFCSTransition ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Y) := by
  intro Y hEq
  have h01 := congr_fun₂ hEq 0 1
  rw [akltFCSTransition_kron, akltLiteralFCSTransition_kron] at h01
  have hL :
      (∑ k : Fin 3, ∑ k' : Fin 3,
          Y k k' • ((akltA k)ᴴ * (1 : Matrix (Fin 2) (Fin 2) ℂ) * akltA k')) 0 1 =
        ((akltA 0)ᴴ * akltA 1) 0 1 := by
    simp [Y, Fin.sum_univ_three]
  have hR :
      (∑ k : Fin 3, ∑ k' : Fin 3,
          Y k' k • ((akltA k)ᴴ * (1 : Matrix (Fin 2) (Fin 2) ℂ) * akltA k')) 0 1 =
        ((akltA 1)ᴴ * akltA 0) 0 1 := by
    simp [Y, Fin.sum_univ_three]
  rw [hL, hR, akltA_conjTranspose_zero, akltA_conjTranspose_one, akltA_zero_eq, akltA_one_eq,
    akltA_two_eq] at h01
  simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
    zero_mul, add_zero, neg_zero] at h01
  have hpos : (0 : ℝ) < Real.sqrt (1 / 3) * Real.sqrt (2 / 3) := by positivity
  have hc : (Real.sqrt (1 / 3) : ℂ) * (Real.sqrt (2 / 3) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_mul]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  exact hc (by simpa using h01.symm)

/-- The literal Eq. (12) map `akltLiteralFCSTransition` is not positive (hence neither completely
positive nor a transition expectation): for the rank-1 positive semidefinite matrix
`M = |v⟩⟨v|` with `v = |↑, -⟩ + |↓, +⟩`, `akltLiteralFCSTransition M = !![0, -2/3; -2/3, 0]`,
which fails positive semidefiniteness on `u = ![1, 1]`. -/
theorem not_isPositiveMap_akltLiteralFCSTransition :
    ¬ Matrix.IsPositiveMap akltLiteralFCSTransition := by
  intro hpos
  let W : Matrix (Fin 2 × Fin 3) Unit ℂ :=
    Matrix.of fun p _ ↦ if p = (0, 2) ∨ p = (1, 0) then 1 else 0
  let M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ := W * (1 : Matrix Unit Unit ℂ) * Wᴴ
  have hM : M.PosSemidef := Matrix.PosSemidef.one.mul_mul_conjTranspose_same W
  have hFM : (akltLiteralFCSTransition M).PosSemidef := hpos hM
  have hsq :
      ((Real.sqrt 2 : ℂ) / Real.sqrt 3) * ((Real.sqrt 2 : ℂ) / Real.sqrt 3) = (2 / 3 : ℂ) := by
    rw [div_mul_div_comm, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hmat : akltLiteralFCSTransition M = !![0, -(2 / 3 : ℂ); -(2 / 3 : ℂ), 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [akltLiteralFCSTransition_apply, M, W, Matrix.mul_apply, Fin.sum_univ_three,
        Fin.sum_univ_two, akltA_zero_eq, akltA_one_eq, akltA_two_eq, hsq]
  rw [hmat] at hFM
  have hquad := hFM.dotProduct_mulVec_nonneg ![1, 1]
  have hval :
      star (![1, 1] : Fin 2 → ℂ) ⬝ᵥ
          ((!![(0 : ℂ), -(2 / 3 : ℂ); -(2 / 3 : ℂ), 0] : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, 1]) =
        -(4 / 3 : ℂ) := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    norm_num
  rw [hval, Complex.nonneg_iff] at hquad
  norm_num at hquad

/-- The literal Eq. (12) map `akltLiteralFCSTransition` is not completely positive, refuting the
complete-positivity claim at `AKLT_as_observation_of_HQMM.tex:431` for the literal index order. -/
theorem not_isCompletelyPositiveMap_akltLiteralFCSTransition :
    ¬ Matrix.IsCompletelyPositiveMap akltLiteralFCSTransition :=
  fun hcp ↦ not_isPositiveMap_akltLiteralFCSTransition hcp.isPositiveMap

/-- The literal Eq. (12) map `akltLiteralFCSTransition` is not a transition expectation. -/
theorem not_isTransitionExpectation_akltLiteralFCSTransition :
    ¬ IsTransitionExpectation akltLiteralFCSTransition :=
  fun hte ↦ not_isPositiveMap_akltLiteralFCSTransition hte.isPositiveMap

/-- On factorized observables `Matrix.piKronecker Y`, iterating the literal Eq. (12) slice
`X ↦ akltLiteralFCSTransition (X ⊗ₖ Y i)` on `1_2` under `(1/2) Tr` nevertheless agrees with
`akltLocalState m (Matrix.piKronecker Y)` by reality of `akltA`
(`trace_akltProd_mul_conjTranspose_comm`). -/
theorem iterated_literal_akltFCSSlice_eq_akltLocalState (m : ℕ)
    (Y : Fin m → Matrix (Fin 3) (Fin 3) ℂ) :
    (1 / 2 : ℂ) *
        (Fin.foldr m (fun i X ↦ akltLiteralFCSTransition (X ⊗ₖ Y i)) 1).trace =
      akltLocalState m (Matrix.piKronecker Y) := by
  have hstep (i : Fin m) (X : Matrix (Fin 2) (Fin 2) ℂ) :
      akltLiteralFCSTransition (X ⊗ₖ Y i) = akltFCSSlice (Y i)ᵀ X := by
    rw [akltLiteralFCSTransition_kron, akltFCSSlice_apply]
    rfl
  have hfold :
      Fin.foldr m (fun i X ↦ akltLiteralFCSTransition (X ⊗ₖ Y i)) 1 =
        Fin.foldr m (fun i X ↦ akltFCSSlice (Y i)ᵀ X) 1 :=
    congrArg (fun f ↦ Fin.foldr m f 1) (funext fun i ↦ funext fun X ↦ hstep i X)
  rw [hfold, ← akltLocalState_piKronecker_eq_fcs m (fun i ↦ (Y i)ᵀ)]
  simp only [akltLocalState_apply, Matrix.piKronecker_apply, Matrix.transpose_apply]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [trace_akltProd_mul_conjTranspose_comm]

end Papers.arxiv_2605_24431
