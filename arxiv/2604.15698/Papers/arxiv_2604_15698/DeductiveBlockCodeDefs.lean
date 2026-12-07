module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Xu, "Rate-Distortion Theory for
   Deductive Sources under Closure Fidelity", arXiv:2604.15698 (v4),
   https://arxiv.org/abs/2604.15698. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15698.ConfusableCore
public import Papers.arxiv_2604_15698.LimitedInference
public import Papers.arxiv_2604_15698.OperationalCoding

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Deductive Block Codes and Reliability Criteria

Deterministic length-`n` channel block codes for statement alphabets and their symbolwise Hamming
and deductive closure decoding error probabilities (average and maximum over finite message sets),
underlying Section VII.A of
Jianfeng Xu, *Rate-Distortion Theory for Deductive Sources under Closure Fidelity*
(`arXiv:2604.15698v4`).

## Main declarations

- `Papers.arxiv_2604_15698.DeductiveBlockCode`,
  `Papers.arxiv_2604_15698.msgHammingError`, `Papers.arxiv_2604_15698.msgClosureError`,
  `Papers.arxiv_2604_15698.avgHammingError`, `Papers.arxiv_2604_15698.maxHammingError`,
  `Papers.arxiv_2604_15698.avgClosureError`, `Papers.arxiv_2604_15698.maxClosureError`.

## Source correspondence

- Section VII.A (`main.tex:1723-1773`) and Definition 7.1 (Eqs. (7.1)–(7.2), `main.tex:1740-1764`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_2604_15698

/-! ### Operational block codes and reliability criteria -/

section BlockCodeDefinitions

/-- Length-`n` deterministic block code for statement alphabet `S` over discrete channel alphabets
`X` and `Y`, consisting of an encoder `S → (Fin n → X)` and a decoder `(Fin n → Y) → S`. -/
@[ext]
structure DeductiveBlockCode (X Y S : Type*) (n : ℕ) where
  /-- Block encoder mapping each statement symbol `m : S` to a length-`n` channel input word. -/
  encoder : S → (Fin n → X)
  /-- Block decoder mapping each received length-`n` channel output word to a reconstructed
  statement symbol in `S`. -/
  decoder : (Fin n → Y) → S

variable {X Y S : Type*} [Fintype Y] [DecidableEq S] {n : ℕ}

/-- Symbolwise Hamming decoding error probability when message `m : S` is transmitted across
`dmcExtend n W` using block code `C`. -/
def msgHammingError (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n) (m : S) : ℝ :=
  ∑ y : Fin n → Y, if C.decoder y ≠ m then (dmcExtend n W (C.encoder m) y).toReal else 0

theorem msgHammingError_def (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n) (m : S) :
    msgHammingError W C m =
      ∑ y : Fin n → Y, if C.decoder y ≠ m then (dmcExtend n W (C.encoder m) y).toReal else 0 := by
  cases C; unfold msgHammingError; rfl

/-- Deductive closure decoding error probability `\Pr[d_{\Cn}(m, g_n(Y^n) | S_O) > 0]` when message
`m : S` is transmitted across `dmcExtend n W` using block code `C`. -/
def msgClosureError (Cn : ClosureOperator (Finset S)) (S_O : Finset S) (W : DiscreteChannel X Y)
    (C : DeductiveBlockCode X Y S n) (m : S) : ℝ :=
  ∑ y : Fin n → Y,
    if 0 < closureDistortion Cn S_O m (C.decoder y) then (dmcExtend n W (C.encoder m) y).toReal
    else 0

theorem msgClosureError_def (Cn : ClosureOperator (Finset S)) (S_O : Finset S)
    (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n) (m : S) :
    msgClosureError Cn S_O W C m = ∑ y : Fin n → Y,
      if 0 < closureDistortion Cn S_O m (C.decoder y) then (dmcExtend n W (C.encoder m) y).toReal
      else 0 := by
  cases C; unfold msgClosureError; rfl

theorem msgHammingError_nonneg (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n)
    (m : S) : 0 ≤ msgHammingError W C m := by
  rw [msgHammingError_def (C := C)]
  exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

theorem msgHammingError_le_one (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n)
    (m : S) : msgHammingError W C m ≤ 1 := by
  refine (Finset.sum_le_sum fun y _ ↦ ?_).trans_eq (dmcExtend n W (C.encoder m)).sum_toReal_eq_one
  split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

theorem msgClosureError_nonneg (Cn : ClosureOperator (Finset S)) (S_O : Finset S)
    (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n) (m : S) :
    0 ≤ msgClosureError Cn S_O W C m := by
  rw [msgClosureError_def (C := C)]
  exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

theorem msgClosureError_le_one (Cn : ClosureOperator (Finset S)) (S_O : Finset S)
    (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n) (m : S) :
    msgClosureError Cn S_O W C m ≤ 1 := by
  refine (Finset.sum_le_sum fun y _ ↦ ?_).trans_eq (dmcExtend n W (C.encoder m)).sum_toReal_eq_one
  split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

/-- Because exact symbol recovery always implies zero closure distortion, the closure decoding
error probability for any message `m` never exceeds its Hamming decoding error probability. -/
theorem msgClosureError_le_msgHammingError (Cn : ClosureOperator (Finset S)) (S_O : Finset S)
    (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n) (m : S) :
    msgClosureError Cn S_O W C m ≤ msgHammingError W C m := by
  rw [msgClosureError_def (C := C), msgHammingError_def (C := C)]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · push Not at h₂; rw [h₂, closureDistortion_self] at h₁; exact False.elim ((lt_irrefl 0) h₁)
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- Average Hamming error probability over a finite message set `M_set : Finset S`. -/
def avgHammingError (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n)
    (M_set : Finset S) : ℝ :=
  (∑ m ∈ M_set, msgHammingError W C m) / (M_set.card : ℝ)

theorem avgHammingError_def (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n)
    (M_set : Finset S) :
    avgHammingError W C M_set = (∑ m ∈ M_set, msgHammingError W C m) / (M_set.card : ℝ) := by
  cases C; unfold avgHammingError; rfl

/-- Maximum Hamming error probability `P_e^{(n)}` over a finite message set `M_set : Finset S`. -/
def maxHammingError (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n)
    (M_set : Finset S) : ℝ :=
  sSup ((msgHammingError W C) '' (M_set : Set S))

theorem maxHammingError_def (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n)
    (M_set : Finset S) :
    maxHammingError W C M_set = sSup ((msgHammingError W C) '' (M_set : Set S)) := by
  cases C; unfold maxHammingError; rfl

/-- Average closure error probability over a finite message set `M_set : Finset S`. -/
def avgClosureError (Cn : ClosureOperator (Finset S)) (S_O : Finset S) (W : DiscreteChannel X Y)
    (C : DeductiveBlockCode X Y S n) (M_set : Finset S) : ℝ :=
  (∑ m ∈ M_set, msgClosureError Cn S_O W C m) / (M_set.card : ℝ)

theorem avgClosureError_def (Cn : ClosureOperator (Finset S)) (S_O : Finset S)
    (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n) (M_set : Finset S) :
    avgClosureError Cn S_O W C M_set =
      (∑ m ∈ M_set, msgClosureError Cn S_O W C m) / (M_set.card : ℝ) := by
  cases C; unfold avgClosureError; rfl

/-- Maximum closure error probability `P_{e,\Cn}^{(n)}` over a finite message set
`M_set : Finset S`. -/
def maxClosureError (Cn : ClosureOperator (Finset S)) (S_O : Finset S) (W : DiscreteChannel X Y)
    (C : DeductiveBlockCode X Y S n) (M_set : Finset S) : ℝ :=
  sSup ((msgClosureError Cn S_O W C) '' (M_set : Set S))

theorem maxClosureError_def (Cn : ClosureOperator (Finset S)) (S_O : Finset S)
    (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n) (M_set : Finset S) :
    maxClosureError Cn S_O W C M_set =
      sSup ((msgClosureError Cn S_O W C) '' (M_set : Set S)) := by
  cases C; unfold maxClosureError; rfl

private lemma bddAbove_image_msgHammingError (W : DiscreteChannel X Y)
    (C : DeductiveBlockCode X Y S n) (M_set : Finset S) :
    BddAbove ((msgHammingError W C) '' (M_set : Set S)) :=
  ⟨1, by rintro _ ⟨m, _, rfl⟩; exact msgHammingError_le_one W C m⟩

private lemma bddAbove_image_msgClosureError (Cn : ClosureOperator (Finset S)) (S_O : Finset S)
    (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n) (M_set : Finset S) :
    BddAbove ((msgClosureError Cn S_O W C) '' (M_set : Set S)) :=
  ⟨1, by rintro _ ⟨m, _, rfl⟩; exact msgClosureError_le_one Cn S_O W C m⟩

theorem msgHammingError_le_maxHammingError (W : DiscreteChannel X Y)
    (C : DeductiveBlockCode X Y S n) {M_set : Finset S} {m : S} (hm : m ∈ M_set) :
    msgHammingError W C m ≤ maxHammingError W C M_set :=
  le_csSup (bddAbove_image_msgHammingError W C M_set) (Set.mem_image_of_mem _ hm)

theorem msgClosureError_le_maxClosureError (Cn : ClosureOperator (Finset S)) (S_O : Finset S)
    (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n) {M_set : Finset S} {m : S}
    (hm : m ∈ M_set) : msgClosureError Cn S_O W C m ≤ maxClosureError Cn S_O W C M_set :=
  le_csSup (bddAbove_image_msgClosureError Cn S_O W C M_set) (Set.mem_image_of_mem _ hm)

theorem maxHammingError_nonneg (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n)
    {M_set : Finset S} (hM : M_set.Nonempty) : 0 ≤ maxHammingError W C M_set :=
  (msgHammingError_nonneg W C hM.choose).trans
    (msgHammingError_le_maxHammingError W C hM.choose_spec)

theorem maxHammingError_le_iff (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n)
    {M_set : Finset S} (hM : M_set.Nonempty) {ε : ℝ} :
    maxHammingError W C M_set ≤ ε ↔ ∀ m ∈ M_set, msgHammingError W C m ≤ ε := by
  rw [maxHammingError_def, csSup_le_iff (bddAbove_image_msgHammingError W C M_set)
    (hM.to_set.image _), Set.forall_mem_image]; rfl

theorem maxClosureError_le_iff (Cn : ClosureOperator (Finset S)) (S_O : Finset S)
    (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n) {M_set : Finset S}
    (hM : M_set.Nonempty) {ε : ℝ} :
    maxClosureError Cn S_O W C M_set ≤ ε ↔ ∀ m ∈ M_set, msgClosureError Cn S_O W C m ≤ ε := by
  rw [maxClosureError_def, csSup_le_iff (bddAbove_image_msgClosureError Cn S_O W C M_set)
    (hM.to_set.image _), Set.forall_mem_image]; rfl

theorem avgHammingError_le_maxHammingError (W : DiscreteChannel X Y)
    (C : DeductiveBlockCode X Y S n) {M_set : Finset S} (hM : M_set.Nonempty) :
    avgHammingError W C M_set ≤ maxHammingError W C M_set := by
  rw [avgHammingError_def, div_le_iff₀ (Nat.cast_pos.mpr hM.card_pos)]
  calc ∑ m ∈ M_set, msgHammingError W C m
      ≤ ∑ _m ∈ M_set, maxHammingError W C M_set :=
        Finset.sum_le_sum fun m hm ↦ msgHammingError_le_maxHammingError W C hm
    _ = maxHammingError W C M_set * (M_set.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem avgClosureError_le_maxClosureError (Cn : ClosureOperator (Finset S)) (S_O : Finset S)
    (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n) {M_set : Finset S}
    (hM : M_set.Nonempty) :
    avgClosureError Cn S_O W C M_set ≤ maxClosureError Cn S_O W C M_set := by
  rw [avgClosureError_def, div_le_iff₀ (Nat.cast_pos.mpr hM.card_pos)]
  calc ∑ m ∈ M_set, msgClosureError Cn S_O W C m
      ≤ ∑ _m ∈ M_set, maxClosureError Cn S_O W C M_set :=
        Finset.sum_le_sum fun m hm ↦ msgClosureError_le_maxClosureError Cn S_O W C hm
    _ = maxClosureError Cn S_O W C M_set * (M_set.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem avgClosureError_le_avgHammingError (Cn : ClosureOperator (Finset S)) (S_O : Finset S)
    (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n) (M_set : Finset S) :
    avgClosureError Cn S_O W C M_set ≤ avgHammingError W C M_set := by
  rw [avgClosureError_def, avgHammingError_def]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun m _ ↦ msgClosureError_le_msgHammingError Cn S_O W C m)
    (Nat.cast_nonneg _)

theorem maxClosureError_le_maxHammingError (Cn : ClosureOperator (Finset S)) (S_O : Finset S)
    (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n) (M_set : Finset S) :
    maxClosureError Cn S_O W C M_set ≤ maxHammingError W C M_set := by
  rcases M_set.eq_empty_or_nonempty with rfl | hM
  · simp [maxClosureError_def, maxHammingError_def]
  · rw [maxClosureError_le_iff Cn S_O W C hM]
    exact fun m hm ↦ (msgClosureError_le_msgHammingError Cn S_O W C m).trans
      (msgHammingError_le_maxHammingError W C hm)

theorem maxClosureError_mono (Cn : ClosureOperator (Finset S)) (S_O : Finset S)
    (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n) {M₁ M₂ : Finset S}
    (hM₁ : M₁.Nonempty) (hsub : M₁ ⊆ M₂) :
    maxClosureError Cn S_O W C M₁ ≤ maxClosureError Cn S_O W C M₂ :=
  (maxClosureError_le_iff Cn S_O W C hM₁).mpr fun _ hm ↦
    msgClosureError_le_maxClosureError Cn S_O W C (hsub hm)

end BlockCodeDefinitions

end Papers.arxiv_2604_15698

end
