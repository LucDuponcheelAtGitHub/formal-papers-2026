module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Xu, "Rate-Distortion Theory for
   Deductive Sources under Closure Fidelity", arXiv:2604.15698 (v1),
   https://arxiv.org/abs/2604.15698. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15698.DepthThresholds

import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
import PaperLib.InformationTheory.ChannelCapacity.Converse
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Message-Set Converse Bounds, Core-Projected Codes, and Achievability

Formalization of Theorems 7.2–7.3 and Remark 7.4 of Jianfeng Xu,
*Rate-Distortion Theory for Deductive Sources under Closure Fidelity* (`arXiv:2604.15698v1`):

- **Message-set converse bounds (Theorem 7.2)**: `hamming_converse_mul_le_of_avg`,
  `hamming_converse_mul_le`, `hamming_converse_le_div`, `closure_converse_mul_le_of_avg`,
  `closure_converse_mul_le`, `closure_converse_le_div`.
- **Core-projected block codes and block closure error**: `coreProjectedCode`,
  `msgClosureError_coreProjectedCode_le_of_mem`,
  `msgClosureError_coreProjectedCode_eq_zero_of_mem_redundantPart`,
  `maxClosureError_coreProjectedCode_le`, `blockClosureError`, `maxBlockClosureError`.
- **Asymptotic achievability and compression ratio (Theorem 7.3, Remark 7.4)**:
  `hamming_achievable_of_logb_div_lt`, `closure_achievable_of_logb_div_lt`,
  `heuristicCompressionRatio_lt_one`.

## Main declarations

- `Papers.arxiv_2604_15698.hamming_converse_le_div`,
  `Papers.arxiv_2604_15698.closure_converse_le_div`,
  `Papers.arxiv_2604_15698.coreProjectedCode`,
  `Papers.arxiv_2604_15698.maxClosureError_coreProjectedCode_le`,
  `Papers.arxiv_2604_15698.blockClosureError`,
  `Papers.arxiv_2604_15698.maxBlockClosureError`,
  `Papers.arxiv_2604_15698.hamming_achievable_of_logb_div_lt`,
  `Papers.arxiv_2604_15698.closure_achievable_of_logb_div_lt`,
  `Papers.arxiv_2604_15698.heuristicCompressionRatio_lt_one`.

## Source correspondence

- Theorem 7.2 (Eqs. (7.9)–(7.10), `main.tex:1948-1988`), Theorem 7.3 (`main.tex:1990-2024`),
  and Remark 7.4 (`main.tex:2026-2052`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2604_15698

/-! ### Message-set converse bounds and closure-reliable achievability -/

section MessageSetConverse

variable {X Y S : Type*} [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq S] {n : ℕ}

/-- **Theorem 7.2(i)** (average-error form): for any nonempty message set `M_set : Finset S` and
block code `C` with `avgHammingError W C M_set ≤ ε`, `(1 - ε) * log₂ |M_set| ≤ n * infoCapacity W +
1`. -/
theorem hamming_converse_mul_le_of_avg {M_set : Finset S} (hM : M_set.Nonempty)
    (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n) {ε : ℝ}
    (herr : avgHammingError W C M_set ≤ ε) :
    (1 - ε) * Real.logb 2 M_set.card ≤ (n : ℝ) * infoCapacity W + 1 := by
  let e : ↥M_set ≃ Fin M_set.card := M_set.equivFin
  let C_fin : ChannelBlockCode X Y n M_set.card :=
    { encoder := fun i ↦ C.encoder (e.symm i).1
      decoder := fun y ↦
        if hy : C.decoder y ∈ M_set then e ⟨C.decoder y, hy⟩
        else e ⟨hM.choose, hM.choose_spec⟩ }
  have hword : ∀ i : Fin M_set.card,
      codeWordError W C_fin i ≤ msgHammingError W C (e.symm i).1 := fun i ↦ by
    rw [codeWordError_def, msgHammingError_def]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · push Not at h₂
      have hy : C.decoder y ∈ M_set := h₂ ▸ (e.symm i).2
      have hdec : C_fin.decoder y = i := by
        dsimp [C_fin]; simp only [hy, ↓reduceDIte]
        have hsub : (⟨C.decoder y, hy⟩ : ↥M_set) = e.symm i := Subtype.ext h₂
        rw [hsub, e.apply_symm_apply]
      exact False.elim (h₁ hdec)
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  have havg_le : avgBlockError W C_fin ≤ avgHammingError W C M_set := by
    rw [avgBlockError_def, avgHammingError_def]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    calc ∑ i : Fin M_set.card, codeWordError W C_fin i
        ≤ ∑ i : Fin M_set.card, msgHammingError W C (e.symm i).1 :=
          Finset.sum_le_sum fun i _ ↦ hword i
      _ = ∑ m : ↥M_set, msgHammingError W C m.1 :=
          e.symm.sum_comp (fun m : ↥M_set ↦ msgHammingError W C m.1)
      _ = ∑ m ∈ M_set, msgHammingError W C m := Finset.sum_coe_sort M_set (msgHammingError W C)
  have hlog_nn : 0 ≤ Real.logb 2 M_set.card :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hM.card_pos)
  calc (1 - ε) * Real.logb 2 M_set.card
      ≤ (1 - avgBlockError W C_fin) * Real.logb 2 M_set.card :=
        mul_le_mul_of_nonneg_right (by linarith) hlog_nn
    _ ≤ (n : ℝ) * infoCapacity W + 1 :=
        one_sub_avgBlockError_mul_logb_le hM.card_pos W C_fin

/-- **Classical message-set converse bound** under `maxHammingError W C M_set ≤ ε`: `(1 - ε) * log₂
|M_set| ≤ n * infoCapacity W + 1`. -/
theorem hamming_converse_mul_le {M_set : Finset S} (hM : M_set.Nonempty)
    (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n) {ε : ℝ}
    (herr : maxHammingError W C M_set ≤ ε) :
    (1 - ε) * Real.logb 2 M_set.card ≤ (n : ℝ) * infoCapacity W + 1 :=
  hamming_converse_mul_le_of_avg hM W C ((avgHammingError_le_maxHammingError W C hM).trans herr)

/-- **Theorem 7.2(i)** (Eq. (7.9), `main.tex:1955`): for `ε < 1`,
`log₂ |M_set| ≤ (n * infoCapacity W + 1) / (1 - ε)`. -/
theorem hamming_converse_le_div {M_set : Finset S} (hM : M_set.Nonempty)
    (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n) {ε : ℝ}
    (herr : maxHammingError W C M_set ≤ ε) (hε : ε < 1) :
    Real.logb 2 M_set.card ≤ ((n : ℝ) * infoCapacity W + 1) / (1 - ε) := by
  rw [le_div_iff₀' (sub_pos.mpr hε)]; exact hamming_converse_mul_le hM W C herr

/-- **Theorem 7.2(ii)** (average-error form): if `A = atomCore Cn S_O order` is nonempty,
`∀ y, C.decoder y ∈ S_hat`, `IsCoreDisjoint Cn S_O S_hat order`, and
`avgClosureError Cn S_O W C A ≤ ε`, then `(1 - ε) * log₂ |A| ≤ n * infoCapacity W + 1`. -/
theorem closure_converse_mul_le_of_avg {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} (hA : (atomCore Cn S_O order).Nonempty)
    (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n)
    (hdec : ∀ y, C.decoder y ∈ S_hat) (hdisj : IsCoreDisjoint Cn S_O S_hat order) {ε : ℝ}
    (herr : avgClosureError Cn S_O W C (atomCore Cn S_O order) ≤ ε) :
    (1 - ε) * Real.logb 2 (atomCore Cn S_O order).card ≤ (n : ℝ) * infoCapacity W + 1 := by
  rw [isCoreDisjoint_iff] at hdisj
  set A := atomCore Cn S_O order; let e : ↥A ≃ Fin A.card := A.equivFin
  let C_A : ChannelBlockCode X Y n A.card :=
    { encoder := fun i ↦ C.encoder (e.symm i).1
      decoder := fun y ↦
        if h : ∃ a : ↥A, C.decoder y ∈ zeroDistortionSet Cn S_O S_hat a.1 then e h.choose
        else e ⟨hA.choose, hA.choose_spec⟩ }
  have hword : ∀ i : Fin A.card,
      codeWordError W C_A i ≤ msgClosureError Cn S_O W C (e.symm i).1 := fun i ↦ by
    rw [codeWordError_def, msgClosureError_def]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · have h0 : closureDistortion Cn S_O (e.symm i).1 (C.decoder y) = 0 :=
        le_antisymm (not_lt.mp h₂) (closureDistortion_nonneg Cn S_O _ _)
      have hmem : C.decoder y ∈ zeroDistortionSet Cn S_O S_hat (e.symm i).1 :=
        mem_zeroDistortionSet_iff.mpr ⟨hdec y, h0⟩
      have hex : ∃ a : ↥A, C.decoder y ∈ zeroDistortionSet Cn S_O S_hat a.1 := ⟨e.symm i, hmem⟩
      have hchoose_eq : hex.choose = e.symm i := by
        apply Subtype.ext; by_contra hne
        exact Finset.disjoint_left.mp
          (hdisj hex.choose.1 hex.choose.2 (e.symm i).1 (e.symm i).2 hne) hex.choose_spec hmem
      have hdec_eq : C_A.decoder y = i := by
        dsimp [C_A]; simp only [hex, ↓reduceDIte, hchoose_eq, e.apply_symm_apply]
      exact False.elim (h₁ hdec_eq)
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  have havg_le : avgBlockError W C_A ≤ avgClosureError Cn S_O W C A := by
    rw [avgBlockError_def, avgClosureError_def]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    calc ∑ i : Fin A.card, codeWordError W C_A i
        ≤ ∑ i : Fin A.card, msgClosureError Cn S_O W C (e.symm i).1 :=
          Finset.sum_le_sum fun i _ ↦ hword i
      _ = ∑ a : ↥A, msgClosureError Cn S_O W C a.1 :=
          e.symm.sum_comp (fun a : ↥A ↦ msgClosureError Cn S_O W C a.1)
      _ = ∑ a ∈ A, msgClosureError Cn S_O W C a :=
          Finset.sum_coe_sort A (msgClosureError Cn S_O W C)
  have hlog_nn : 0 ≤ Real.logb 2 A.card :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hA.card_pos)
  calc (1 - ε) * Real.logb 2 A.card
      ≤ (1 - avgBlockError W C_A) * Real.logb 2 A.card :=
        mul_le_mul_of_nonneg_right (by linarith) hlog_nn
    _ ≤ (n : ℝ) * infoCapacity W + 1 :=
        one_sub_avgBlockError_mul_logb_le hA.card_pos W C_A

/-- **Closure-reliable message-set converse bound**: if `A = atomCore Cn S_O order` is nonempty, `∀
y, C.decoder y ∈ S_hat`, `IsCoreDisjoint Cn S_O S_hat order`, and `maxClosureError Cn S_O W C S_O ≤
ε`, then `(1 - ε) * log₂ |A| ≤ n * infoCapacity W + 1`. -/
theorem closure_converse_mul_le {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} (hA : (atomCore Cn S_O order).Nonempty)
    (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n)
    (hdec : ∀ y, C.decoder y ∈ S_hat) (hdisj : IsCoreDisjoint Cn S_O S_hat order) {ε : ℝ}
    (herr : maxClosureError Cn S_O W C S_O ≤ ε) :
    (1 - ε) * Real.logb 2 (atomCore Cn S_O order).card ≤ (n : ℝ) * infoCapacity W + 1 :=
  closure_converse_mul_le_of_avg hA W C hdec hdisj
    ((avgClosureError_le_maxClosureError Cn S_O W C hA).trans
      ((maxClosureError_mono Cn S_O W C hA (atomCore_subset Cn S_O order)).trans herr))

/-- **Theorem 7.2(ii)** (Eq. (7.10), `main.tex:1963`): for `ε < 1`,
`log₂ |A| ≤ (n * infoCapacity W + 1) / (1 - ε)`. -/
theorem closure_converse_le_div {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} (hA : (atomCore Cn S_O order).Nonempty)
    (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n)
    (hdec : ∀ y, C.decoder y ∈ S_hat) (hdisj : IsCoreDisjoint Cn S_O S_hat order) {ε : ℝ}
    (herr : maxClosureError Cn S_O W C S_O ≤ ε) (hε : ε < 1) :
    Real.logb 2 (atomCore Cn S_O order).card ≤ ((n : ℝ) * infoCapacity W + 1) / (1 - ε) := by
  rw [le_div_iff₀' (sub_pos.mpr hε)]; exact closure_converse_mul_le hA W C hdec hdisj herr

end MessageSetConverse

section CoreProjectedAchievability

variable {X Y S : Type*} [DecidableEq S] {n : ℕ}

/-- Core-projected block code extending a core codebook `C_A` to all of `S` by encoding every
non-core symbol `s ∉ A` with the codeword of a fixed representative `a₀ ∈ A`. -/
def coreProjectedCode (A : Finset S) (a₀ : S) (C_A : DeductiveBlockCode X Y S n) :
    DeductiveBlockCode X Y S n where
  encoder s := if s ∈ A then C_A.encoder s else C_A.encoder a₀
  decoder := C_A.decoder

theorem coreProjectedCode_def (A : Finset S) (a₀ : S) (C_A : DeductiveBlockCode X Y S n) :
    coreProjectedCode A a₀ C_A =
      { encoder := fun s ↦ if s ∈ A then C_A.encoder s else C_A.encoder a₀
        decoder := C_A.decoder } := by
  unfold coreProjectedCode; rfl

variable [Fintype Y]

/-- On any core symbol `a ∈ A`, the closure error of `coreProjectedCode A a₀ C_A` is at most the
Hamming error of `C_A` at `a`. -/
theorem msgClosureError_coreProjectedCode_le_of_mem (Cn : ClosureOperator (Finset S))
    (S_O A : Finset S) (a₀ : S) (W : DiscreteChannel X Y)
    (C_A : DeductiveBlockCode X Y S n) {a : S} (ha : a ∈ A) :
    msgClosureError Cn S_O W (coreProjectedCode A a₀ C_A) a ≤ msgHammingError W C_A a := by
  have heq : msgClosureError Cn S_O W (coreProjectedCode A a₀ C_A) a =
      msgClosureError Cn S_O W C_A a := by simp [msgClosureError_def, coreProjectedCode_def, ha]
  rw [heq]; exact msgClosureError_le_msgHammingError Cn S_O W C_A a

/-- On any redundant symbol `j ∈ redundantPart Cn S_O order`, if the decoder of `C_A` always
outputs elements of `Cn S_O`, the closure error of `coreProjectedCode` vanishes identically. -/
theorem msgClosureError_coreProjectedCode_eq_zero_of_mem_redundantPart
    {Cn : ClosureOperator (Finset S)} {S_O : Finset S} {order : List S} (A : Finset S) (a₀ : S)
    (W : DiscreteChannel X Y) (C_A : DeductiveBlockCode X Y S n)
    (hdec : ∀ y, C_A.decoder y ∈ Cn S_O) {j : S} (hj : j ∈ redundantPart Cn S_O order) :
    msgClosureError Cn S_O W (coreProjectedCode A a₀ C_A) j = 0 := by
  rw [msgClosureError_def, coreProjectedCode_def]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  have h0 : closureDistortion Cn S_O j (C_A.decoder y) = 0 :=
    closureDistortion_eq_zero_of_mem_redundantPart hj (hdec y)
  simp [h0]

/-- Extending a core block code `C_A` whose decoder outputs lie in `Cn S_O` (in particular, in
`atomCore Cn S_O order`) to all of `S_O` via `coreProjectedCode` achieves maximum closure error on
`S_O` at most the maximum Hamming error of `C_A` on `atomCore Cn S_O order`. -/
theorem maxClosureError_coreProjectedCode_le {Cn : ClosureOperator (Finset S)}
    {S_O : Finset S} {order : List S} (hA : (atomCore Cn S_O order).Nonempty) (a₀ : S)
    (W : DiscreteChannel X Y) (C_A : DeductiveBlockCode X Y S n)
    (hdec : ∀ y, C_A.decoder y ∈ Cn S_O) :
    maxClosureError Cn S_O W (coreProjectedCode (atomCore Cn S_O order) a₀ C_A) S_O ≤
      maxHammingError W C_A (atomCore Cn S_O order) := by
  set A := atomCore Cn S_O order
  have hS_O : S_O.Nonempty := hA.mono (atomCore_subset Cn S_O order)
  rw [maxClosureError_le_iff Cn S_O W _ hS_O]
  intro s hs
  by_cases hsA : s ∈ A
  · exact (msgClosureError_coreProjectedCode_le_of_mem Cn S_O A a₀ W C_A hsA).trans
      (msgHammingError_le_maxHammingError W C_A hsA)
  · have hj : s ∈ redundantPart Cn S_O order := mem_sdiff.mpr ⟨hs, hsA⟩
    rw [msgClosureError_coreProjectedCode_eq_zero_of_mem_redundantPart A a₀ W C_A hdec hj]
    obtain ⟨a₁, ha₁⟩ := hA
    exact (msgHammingError_nonneg W C_A a₁).trans (msgHammingError_le_maxHammingError W C_A ha₁)

/-- Coordinatewise closure-error probability of a length-`k` source-block channel code `C` of
blocklength `n`: probability that at least one coordinate `i : Fin k` incurs positive closure
distortion. -/
def blockClosureError {k n : ℕ} (Cn : ClosureOperator (Finset S)) (S_O : Finset S)
    (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y (Fin k → S) n) (x : Fin k → S) : ℝ :=
  ∑ y : Fin n → Y,
    if ∃ i : Fin k, 0 < closureDistortion Cn S_O (x i) (C.decoder y i)
    then (dmcExtend n W (C.encoder x) y).toReal
    else 0

theorem blockClosureError_def {k n : ℕ} (Cn : ClosureOperator (Finset S)) (S_O : Finset S)
    (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y (Fin k → S) n) (x : Fin k → S) :
    blockClosureError Cn S_O W C x =
      ∑ y : Fin n → Y,
        if ∃ i : Fin k, 0 < closureDistortion Cn S_O (x i) (C.decoder y i)
        then (dmcExtend n W (C.encoder x) y).toReal
        else 0 := by
  cases C; unfold blockClosureError; rfl

theorem blockClosureError_nonneg {k n : ℕ} (Cn : ClosureOperator (Finset S)) (S_O : Finset S)
    (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y (Fin k → S) n) (x : Fin k → S) :
    0 ≤ blockClosureError Cn S_O W C x := by
  rw [blockClosureError_def (C := C)]
  exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

theorem blockClosureError_le_one {k n : ℕ} (Cn : ClosureOperator (Finset S)) (S_O : Finset S)
    (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y (Fin k → S) n) (x : Fin k → S) :
    blockClosureError Cn S_O W C x ≤ 1 := by
  refine (Finset.sum_le_sum fun y _ ↦ ?_).trans_eq (dmcExtend n W (C.encoder x)).sum_toReal_eq_one
  split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

/-- Maximum coordinatewise closure-error probability over a finite set of length-`k` message
blocks `M_set : Finset (Fin k → S)`. -/
def maxBlockClosureError {k n : ℕ} (Cn : ClosureOperator (Finset S)) (S_O : Finset S)
    (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y (Fin k → S) n)
    (M_set : Finset (Fin k → S)) : ℝ :=
  sSup ((blockClosureError Cn S_O W C) '' (M_set : Set (Fin k → S)))

theorem maxBlockClosureError_def {k n : ℕ} (Cn : ClosureOperator (Finset S)) (S_O : Finset S)
    (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y (Fin k → S) n)
    (M_set : Finset (Fin k → S)) :
    maxBlockClosureError Cn S_O W C M_set =
      sSup ((blockClosureError Cn S_O W C) '' (M_set : Set (Fin k → S))) := by
  cases C; unfold maxBlockClosureError; rfl

private lemma bddAbove_image_blockClosureError {k n : ℕ} (Cn : ClosureOperator (Finset S))
    (S_O : Finset S) (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y (Fin k → S) n)
    (M_set : Finset (Fin k → S)) :
    BddAbove ((blockClosureError Cn S_O W C) '' (M_set : Set (Fin k → S))) :=
  ⟨1, by rintro _ ⟨x, _, rfl⟩; exact blockClosureError_le_one Cn S_O W C x⟩

theorem blockClosureError_le_maxBlockClosureError {k n : ℕ} (Cn : ClosureOperator (Finset S))
    (S_O : Finset S) (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y (Fin k → S) n)
    {M_set : Finset (Fin k → S)} {x : Fin k → S} (hx : x ∈ M_set) :
    blockClosureError Cn S_O W C x ≤ maxBlockClosureError Cn S_O W C M_set :=
  le_csSup (bddAbove_image_blockClosureError Cn S_O W C M_set) (Set.mem_image_of_mem _ hx)

theorem maxBlockClosureError_nonneg {k n : ℕ} (Cn : ClosureOperator (Finset S)) (S_O : Finset S)
    (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y (Fin k → S) n)
    {M_set : Finset (Fin k → S)} (hM : M_set.Nonempty) :
    0 ≤ maxBlockClosureError Cn S_O W C M_set :=
  (blockClosureError_nonneg Cn S_O W C hM.choose).trans
    (blockClosureError_le_maxBlockClosureError Cn S_O W C hM.choose_spec)

theorem maxBlockClosureError_le_iff {k n : ℕ} (Cn : ClosureOperator (Finset S)) (S_O : Finset S)
    (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y (Fin k → S) n)
    {M_set : Finset (Fin k → S)} (hM : M_set.Nonempty) {ε : ℝ} :
    maxBlockClosureError Cn S_O W C M_set ≤ ε ↔
      ∀ x ∈ M_set, blockClosureError Cn S_O W C x ≤ ε := by
  rw [maxBlockClosureError_def, csSup_le_iff (bddAbove_image_blockClosureError Cn S_O W C M_set)
    (hM.to_set.image _), Set.forall_mem_image]; rfl

/-- **Theorem 7.3(i) — asymptotic Hamming-reliable achievability**:
whenever `S_O.Nonempty`, `S_O ⊆ S_hat`, and `(log₂ |S_O|) / n₀ < infoCapacity W` (`1 ≤ n₀`), the
full source `S_O` can be transmitted Hamming-reliably over `k * n₀` uses of `W` (`maxHammingError
→ 0` as `k → ∞`) with all decoded symbols in `S_hat`. -/
theorem hamming_achievable_of_logb_div_lt [Fintype X] [Nonempty X]
    (W : DiscreteChannel X Y) {S_O S_hat : Finset S} {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hSO : S_O.Nonempty) (hSO_sub : S_O ⊆ S_hat)
    (hlt : Real.logb 2 S_O.card / (n₀ : ℝ) < infoCapacity W) :
    ∃ C : ∀ k : ℕ, DeductiveBlockCode X Y (Fin k → S) (k * n₀),
      (∀ k y i, (C k).decoder y i ∈ S_hat) ∧
        Tendsto (fun k ↦ maxHammingError W (C k) (Fintype.piFinset fun _ : Fin k ↦ S_O))
          atTop (𝓝 0) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hSO_card : 0 < S_O.card := hSO.card_pos
  obtain ⟨s₀, hs₀⟩ := hSO
  set R : ℝ := Real.logb 2 S_O.card / (n₀ : ℝ)
  have hR0 : 0 ≤ R := div_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast hSO_card))
    (Nat.cast_nonneg n₀)
  obtain ⟨_, M, C_ch, hM, herr_ch⟩ := isAchievableMaxRate_of_lt_infoCapacity hR0 hlt
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B : ∀ k : ℕ, Finset (Fin k → S) := fun k ↦ Fintype.piFinset fun _ : Fin k ↦ S_O
  have hB_card : ∀ k : ℕ, (B k).card = S_O.card ^ k := fun k ↦ by
    simp [B, Fintype.card_piFinset]
  have hk_le_M : ∀ k : ℕ, 1 ≤ k → (B k).card ≤ M (k * n₀) := fun k hk ↦ by
    have hkn : 1 ≤ k * n₀ := Nat.mul_pos hk hn₀
    have hM1 : 1 ≤ M (k * n₀) := (hM (k * n₀) hkn).1
    have hrate : R ≤ Real.logb 2 (M (k * n₀)) / ((k * n₀ : ℕ) : ℝ) := (hM (k * n₀) hkn).2
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
    have hkn_pos : (0 : ℝ) < ((k * n₀ : ℕ) : ℝ) := by exact_mod_cast hkn
    have hmul : (k : ℝ) * Real.logb 2 S_O.card ≤ Real.logb 2 (M (k * n₀)) := by
      have h1 := mul_le_mul_of_nonneg_left hrate hkn_pos.le
      rw [mul_div_cancel₀ _ hkn_pos.ne'] at h1
      refine le_trans (le_of_eq ?_) h1
      dsimp [R]; push_cast; field_simp
    have hlog_pow : Real.log ((S_O.card : ℝ) ^ k) ≤ Real.log (M (k * n₀)) := by
      rw [Real.log_pow]
      rw [Real.logb, Real.logb, mul_div_assoc', div_le_div_iff_of_pos_right hlog2] at hmul
      exact hmul
    have hpow_pos : (0 : ℝ) < (S_O.card : ℝ) ^ k :=
      pow_pos (Nat.cast_pos.mpr hSO_card) k
    have hM_pos : (0 : ℝ) < M (k * n₀) := by exact_mod_cast hM1
    have hreal := (Real.log_le_log_iff hpow_pos hM_pos).mp hlog_pow
    rw [hB_card k]; exact_mod_cast hreal
  let C : ∀ k : ℕ, DeductiveBlockCode X Y (Fin k → S) (k * n₀) := fun k ↦
    if hk : 1 ≤ k then
      let e : ↥(B k) ≃ Fin (B k).card := (B k).equivFin
      { encoder := fun x ↦
          if hx : x ∈ B k then (C_ch (k * n₀)).encoder (Fin.castLE (hk_le_M k hk) (e ⟨x, hx⟩))
          else (C_ch (k * n₀)).encoder ⟨0, (hM (k * n₀) (Nat.mul_pos hk hn₀)).1⟩
        decoder := fun y ↦
          let j := (C_ch (k * n₀)).decoder y
          if hj : j.val < (B k).card then (e.symm ⟨j.val, hj⟩).1 else fun _ ↦ s₀ }
    else
      { encoder := fun _ _ ↦ x₀, decoder := fun _ i ↦ Fin.elim0 (by
          have hk0 : k = 0 := by omega
          exact hk0 ▸ i) }
  refine ⟨C, fun k y i ↦ ?_, ?_⟩
  · by_cases hk : 1 ≤ k
    · dsimp only [C]; simp only [hk, ↓reduceDIte]
      split_ifs with hj
      · exact hSO_sub ((Fintype.mem_piFinset.mp ((B k).equivFin.symm ⟨_, hj⟩).2) i)
      · exact hSO_sub hs₀
    · exfalso; exact hk (Nat.succ_le_of_lt (Fin.pos i))
  · have herr_bound : ∀ k : ℕ, 1 ≤ k →
        maxHammingError W (C k) (B k) ≤ maxBlockError W (C_ch (k * n₀)) := fun k hk ↦ by
      have hBk_ne : (B k).Nonempty := ⟨fun _ ↦ s₀, Fintype.mem_piFinset.mpr fun _ ↦ hs₀⟩
      rw [maxHammingError_le_iff W (C k) hBk_ne]
      intro x hx
      let e : ↥(B k) ≃ Fin (B k).card := (B k).equivFin
      let idx : Fin (M (k * n₀)) := Fin.castLE (hk_le_M k hk) (e ⟨x, hx⟩)
      have hword : msgHammingError W (C k) x ≤ codeWordError W (C_ch (k * n₀)) idx := by
        rw [msgHammingError_def, codeWordError_def]
        refine Finset.sum_le_sum fun y _ ↦ ?_
        have henc : (C k).encoder x = (C_ch (k * n₀)).encoder idx := by
          dsimp only [C]; simp [hk, hx, idx, e]
        rw [henc]
        by_cases hok : (C_ch (k * n₀)).decoder y = idx
        · have hdec : (C k).decoder y = x := by
            dsimp only [C]; simp only [hk, ↓reduceDIte]
            have hj : ((C_ch (k * n₀)).decoder y).val < (B k).card := by
              rw [hok]; exact (e ⟨x, hx⟩).isLt
            simp only [hj, ↓reduceDIte]
            have hfin : (⟨((C_ch (k * n₀)).decoder y).val, hj⟩ : Fin (B k).card) = e ⟨x, hx⟩ := by
              apply Fin.ext; simp [hok, idx]
            rw [hfin, e.symm_apply_apply]
          simp [hdec, hok]
        · split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
      exact hword.trans (codeWordError_le_maxBlockError W (C_ch (k * n₀)) idx)
    have hmul_tend : Tendsto (fun k : ℕ ↦ k * n₀) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_right k hn₀) tendsto_id
    refine squeeze_zero' ?_ ?_ (herr_ch.comp hmul_tend)
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hBk_ne : (B k).Nonempty := ⟨fun _ ↦ s₀, Fintype.mem_piFinset.mpr fun _ ↦ hs₀⟩
      exact maxHammingError_nonneg W (C k) hBk_ne
    · filter_upwards [eventually_ge_atTop 1] with k hk
      exact herr_bound k hk

/-- **Theorem 7.3(ii) — asymptotic closure-reliable achievability**:
whenever `A = atomCore Cn S_O order` is nonempty, `A ⊆ S_hat`, and `(log₂ |A|) / n₀ <
infoCapacity W` (`1 ≤ n₀`), projecting each length-`k` source block coordinatewise onto `A` yields
block codes over `k * n₀` uses of `W` whose decoder outputs lie in `S_hat` and whose maximum
block closure error vanishes (`maxBlockClosureError → 0` as `k → ∞`). -/
theorem closure_achievable_of_logb_div_lt [Fintype X] [Nonempty X]
    {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S} {order : List S}
    (W : DiscreteChannel X Y) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hA : (atomCore Cn S_O order).Nonempty) (hA_sub : atomCore Cn S_O order ⊆ S_hat)
    (hlt : Real.logb 2 (atomCore Cn S_O order).card / (n₀ : ℝ) < infoCapacity W) :
    ∃ C : ∀ k : ℕ, DeductiveBlockCode X Y (Fin k → S) (k * n₀),
      (∀ k y i, (C k).decoder y i ∈ S_hat) ∧
        Tendsto (fun k ↦ maxBlockClosureError Cn S_O W (C k)
          (Fintype.piFinset fun _ : Fin k ↦ S_O)) atTop (𝓝 0) := by
  set A := atomCore Cn S_O order
  obtain ⟨C_A, hCA_dec, hCA_tend⟩ :=
    hamming_achievable_of_logb_div_lt W hn₀ hA (Finset.Subset.rfl : A ⊆ A) hlt
  have hSO_ne : S_O.Nonempty := hA.mono (atomCore_subset Cn S_O order)
  obtain ⟨a₀, ha₀⟩ := hA
  let C : ∀ k : ℕ, DeductiveBlockCode X Y (Fin k → S) (k * n₀) := fun k ↦
    { encoder := fun x ↦ (C_A k).encoder fun i ↦ if x i ∈ A then x i else a₀
      decoder := (C_A k).decoder }
  obtain ⟨s₀, hs₀⟩ := hSO_ne
  refine ⟨C, fun k y i ↦ hA_sub (hCA_dec k y i), ?_⟩
  have hle : ∀ k : ℕ,
      maxBlockClosureError Cn S_O W (C k) (Fintype.piFinset fun _ : Fin k ↦ S_O) ≤
        maxHammingError W (C_A k) (Fintype.piFinset fun _ : Fin k ↦ A) := fun k ↦ by
    have hBSO_ne : (Fintype.piFinset fun _ : Fin k ↦ S_O).Nonempty :=
      ⟨fun _ ↦ s₀, Fintype.mem_piFinset.mpr fun _ ↦ hs₀⟩
    rw [maxBlockClosureError_le_iff Cn S_O W (C k) hBSO_ne]
    intro x hx
    have hxSO : ∀ i : Fin k, x i ∈ S_O := Fintype.mem_piFinset.mp hx
    let x_A : Fin k → S := fun i ↦ if x i ∈ A then x i else a₀
    have hxA : x_A ∈ Fintype.piFinset fun _ : Fin k ↦ A :=
      Fintype.mem_piFinset.mpr fun i ↦ by by_cases hi : x i ∈ A <;> simp [x_A, hi, ha₀]
    have hpt : blockClosureError Cn S_O W (C k) x ≤ msgHammingError W (C_A k) x_A := by
      rw [blockClosureError_def, msgHammingError_def]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      change (if ∃ i : Fin k, 0 < closureDistortion Cn S_O (x i) ((C_A k).decoder y i)
          then (dmcExtend (k * n₀) W ((C_A k).encoder x_A) y).toReal else 0) ≤
        if (C_A k).decoder y ≠ x_A
        then (dmcExtend (k * n₀) W ((C_A k).encoder x_A) y).toReal else 0
      split_ifs with h₁ h₂ h₂
      · exact le_rfl
      · push Not at h₂
        exfalso
        obtain ⟨i, hi_pos⟩ := h₁
        have hdec_i : (C_A k).decoder y i = x_A i := congrFun h₂ i
        by_cases hiA : x i ∈ A
        · have hxA_i : x_A i = x i := by simp [x_A, hiA]
          rw [hdec_i, hxA_i, closureDistortion_self] at hi_pos
          exact (lt_irrefl 0) hi_pos
        · have hj : x i ∈ redundantPart Cn S_O order := mem_sdiff.mpr ⟨hxSO i, hiA⟩
          have hdec_Cn : (C_A k).decoder y i ∈ Cn S_O :=
            Cn.le_closure S_O (atomCore_subset Cn S_O order (hCA_dec k y i))
          rw [closureDistortion_eq_zero_of_mem_redundantPart hj hdec_Cn] at hi_pos
          exact (lt_irrefl 0) hi_pos
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
    exact hpt.trans (msgHammingError_le_maxHammingError W (C_A k) hxA)
  refine squeeze_zero (fun k ↦ ?_) hle hCA_tend
  exact maxBlockClosureError_nonneg Cn S_O W (C k)
    ⟨fun _ ↦ s₀, Fintype.mem_piFinset.mpr fun _ ↦ hs₀⟩

omit [Fintype Y] in
/-- **Remark 7.4**: whenever the irredundant core `atomCore Cn S_O
order` is nonempty and the redundant part `redundantPart Cn S_O order` is nonempty, the heuristic
operational blocklength compression ratio `log₂ |A| / log₂ |S_O|` is strictly less than `1`. -/
theorem heuristicCompressionRatio_lt_one {Cn : ClosureOperator (Finset S)}
    {S_O : Finset S} {order : List S} (hA : (atomCore Cn S_O order).Nonempty)
    (hJ : (redundantPart Cn S_O order).Nonempty) :
    Real.logb 2 (atomCore Cn S_O order).card / Real.logb 2 S_O.card < 1 := by
  set A := atomCore Cn S_O order; set J := redundantPart Cn S_O order
  have hcard_add : A.card + J.card = S_O.card := by
    rw [← Finset.card_union_of_disjoint (disjoint_atomCore_redundantPart Cn S_O order),
      atomCore_union_redundantPart]
  have hA_pos : 1 ≤ A.card := hA.card_pos; have hJ_pos : 1 ≤ J.card := hJ.card_pos
  have hA_lt_S : (A.card : ℝ) < (S_O.card : ℝ) := by exact_mod_cast (by omega : A.card < S_O.card)
  have hS_gt1 : (1 : ℝ) < (S_O.card : ℝ) := by exact_mod_cast (by omega : 1 < S_O.card)
  have hA_ge1 : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  rw [div_lt_one (Real.logb_pos (by norm_num) hS_gt1)]
  exact Real.logb_lt_logb (by norm_num) hA_ge1 hA_lt_S

end CoreProjectedAchievability

end Papers.arxiv_2604_15698

end
