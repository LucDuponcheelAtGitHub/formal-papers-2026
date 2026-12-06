module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alistair Folster, "Counting Reachable
   Positions in a Simplified Model of Connect Four", arXiv:2609.33068 (v1),
   https://arxiv.org/abs/2609.33068, DOI: https://doi.org/10.61091/jcmcc131-04. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33068.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unconditional Upper Bound `λ_2 < 1.85296`

Proves `growthRate_two_lt_upper : growthRate 2 < 1.85296` under standard Lean axioms by observing
that on 2 columns the move block `[0, 0, 1, 1]` yields the same board position as `[1, 1, 0, 0]`
with strictly smaller binary value, so minimal-rank representatives avoid `[1, 1, 0, 0]`, giving
`F(2, k) ≤ 2.18 * 1.85^k`.
-/

public section

namespace Papers.arxiv_2609_33068

open Filter

private def binVal : List (Fin 2) → ℕ :=
  List.foldl (fun acc a ↦ 2 * acc + a.1) 0

private lemma foldl_binVal (acc₀ : ℕ) (xs : List (Fin 2)) :
    List.foldl (fun acc a ↦ 2 * acc + a.1) acc₀ xs = acc₀ * 2 ^ xs.length + binVal xs := by
  induction xs generalizing acc₀ with
  | nil => simp [binVal]
  | cons a as ih =>
    simp only [List.foldl_cons, List.length_cons, binVal]
    rw [ih (2 * acc₀ + a.1), ih (2 * 0 + a.1)]
    ring

private lemma binVal_append (xs ys : List (Fin 2)) :
    binVal (xs ++ ys) = binVal xs * 2 ^ ys.length + binVal ys := by
  unfold binVal
  rw [List.foldl_append, foldl_binVal]
  rfl

private lemma binVal_replace_1100 (u v : List (Fin 2)) :
    binVal (u ++ [0, 0, 1, 1] ++ v) < binVal (u ++ [1, 1, 0, 0] ++ v) := by
  rw [List.append_assoc, List.append_assoc, binVal_append, binVal_append, binVal_append,
    binVal_append]
  have hlen : ([0, 0, 1, 1] ++ v : List (Fin 2)).length = ([1, 1, 0, 0] ++ v).length := by simp
  have hv0 : binVal ([0, 0, 1, 1] : List (Fin 2)) = 3 := by decide
  have hv1 : binVal ([1, 1, 0, 0] : List (Fin 2)) = 12 := by decide
  rw [hlen, hv0, hv1]
  have hpow : 0 < 2 ^ v.length := pow_pos (by decide) _
  have hmul : 3 * 2 ^ v.length < 12 * 2 ^ v.length := Nat.mul_lt_mul_of_pos_right (by decide) hpow
  omega

private lemma applyMoves_two_0011_eq :
    applyMoves 2 [0, 0, 1, 1] = applyMoves 2 [1, 1, 0, 0] := by
  funext j
  apply FreeMonoid.toListEquiv.injective
  fin_cases j <;> simp [applyMoves_cons, applyMoves_nil]

private lemma applyMoves_two_replace_1100 (u v : List (Fin 2)) :
    applyMoves 2 (u ++ [0, 0, 1, 1] ++ v) = applyMoves 2 (u ++ [1, 1, 0, 0] ++ v) := by
  rw [List.append_assoc, List.append_assoc, applyMoves_append, applyMoves_append,
    applyMoves_append, applyMoves_append]
  simp [applyMoves_two_0011_eq]

private def stepNo1100 : Fin 4 → Fin 2 → Option (Fin 4)
  | 0, 0 => some 0
  | 0, 1 => some 1
  | 1, 0 => some 0
  | 1, 1 => some 2
  | 2, 0 => some 3
  | 2, 1 => some 2
  | 3, 0 => none
  | 3, 1 => some 1

private def goodList1100 : Fin 4 → List (Fin 2) → Bool
  | _, [] => true
  | st, a :: as =>
    match stepNo1100 st a with
    | none => false
    | some st' => goodList1100 st' as

private def prefixOfState1100 : Fin 4 → List (Fin 2)
  | 0 => []
  | 1 => [1]
  | 2 => [1, 1]
  | 3 => [1, 1, 0]

private lemma goodList1100_eq_false (st : Fin 4) (ms : List (Fin 2))
    (h : goodList1100 st ms = false) :
    ∃ u v : List (Fin 2), prefixOfState1100 st ++ ms = u ++ [1, 1, 0, 0] ++ v := by
  induction ms generalizing st with
  | nil => simp [goodList1100] at h
  | cons a as ih =>
    fin_cases st <;> fin_cases a <;>
      simp only [goodList1100, stepNo1100] at h
    · obtain ⟨u, v, huv⟩ := ih 0 h
      exact ⟨0 :: u, v, by simpa [prefixOfState1100] using huv⟩
    · obtain ⟨u, v, huv⟩ := ih 1 h
      exact ⟨u, v, by simpa [prefixOfState1100] using huv⟩
    · obtain ⟨u, v, huv⟩ := ih 0 h
      exact ⟨1 :: 0 :: u, v, by simpa [prefixOfState1100] using huv⟩
    · obtain ⟨u, v, huv⟩ := ih 2 h
      exact ⟨u, v, by simpa [prefixOfState1100] using huv⟩
    · obtain ⟨u, v, huv⟩ := ih 3 h
      exact ⟨u, v, by simpa [prefixOfState1100] using huv⟩
    · obtain ⟨u, v, huv⟩ := ih 2 h
      exact ⟨1 :: u, v, by simpa [prefixOfState1100] using huv⟩
    · exact ⟨[], as, by simp [prefixOfState1100]⟩
    · obtain ⟨u, v, huv⟩ := ih 1 h
      exact ⟨1 :: 1 :: 0 :: u, v, by simpa [prefixOfState1100] using huv⟩

private def cntNo1100 : ℕ → Fin 4 → ℕ
  | 0, _ => 1
  | k + 1, st =>
    (match stepNo1100 st 0 with | none => 0 | some st' => cntNo1100 k st') +
    (match stepNo1100 st 1 with | none => 0 | some st' => cntNo1100 k st')

private lemma card_goodList1100 (k : ℕ) (st : Fin 4) :
    Nat.card {m : Fin k → Fin 2 // goodList1100 st (List.ofFn m) = true} = cntNo1100 k st := by
  induction k generalizing st with
  | zero =>
    have : Unique {m : Fin 0 → Fin 2 // goodList1100 st (List.ofFn m) = true} :=
      ⟨⟨fun i ↦ i.elim0, rfl⟩, fun m ↦ Subtype.ext (funext fun i ↦ i.elim0)⟩
    rw [Nat.card_unique, cntNo1100]
  | succ k ih =>
    let P := {m : Fin (k + 1) → Fin 2 // goodList1100 st (List.ofFn m) = true}
    let P0 := {m : Fin (k + 1) → Fin 2 // m 0 = 0 ∧ goodList1100 st (List.ofFn m) = true}
    let P1 := {m : Fin (k + 1) → Fin 2 // m 0 = 1 ∧ goodList1100 st (List.ofFn m) = true}
    have hsplit : P ≃ P0 ⊕ P1 :=
      { toFun := fun m ↦
          if h0 : m.1 0 = 0 then .inl ⟨m.1, h0, m.2⟩
          else .inr ⟨m.1, Fin.ext (by
            have hlt := (m.1 0).2
            have hne : (m.1 0).1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
            omega), m.2⟩
        invFun := fun
          | .inl m => ⟨m.1, m.2.2⟩
          | .inr m => ⟨m.1, m.2.2⟩
        left_inv := fun m ↦ by by_cases h0 : m.1 0 = 0 <;> simp [h0]
        right_inv := fun
          | .inl m => by simp [m.2.1]
          | .inr m => by simp [m.2.1] }
    have hcard_branch : ∀ (a : Fin 2),
        Nat.card {m : Fin (k + 1) → Fin 2 // m 0 = a ∧ goodList1100 st (List.ofFn m) = true} =
          match stepNo1100 st a with | none => 0 | some st' => cntNo1100 k st' := by
      intro a
      cases hs : stepNo1100 st a with
      | none =>
        have hempty : IsEmpty
            {m : Fin (k + 1) → Fin 2 // m 0 = a ∧ goodList1100 st (List.ofFn m) = true} := by
          refine ⟨fun m ↦ ?_⟩
          have hg := m.2.2
          rw [List.ofFn_succ, m.2.1, goodList1100, hs] at hg
          simp at hg
        exact Nat.card_of_isEmpty
      | some st' =>
        let e : {m : Fin (k + 1) → Fin 2 // m 0 = a ∧ goodList1100 st (List.ofFn m) = true} ≃
            {m : Fin k → Fin 2 // goodList1100 st' (List.ofFn m) = true} :=
          { toFun := fun m ↦ ⟨Fin.tail m.1, by
              have hg := m.2.2
              rw [List.ofFn_succ, m.2.1, goodList1100, hs] at hg
              exact hg⟩
            invFun := fun m ↦ ⟨Fin.cons a m.1, by simp, by
              rw [List.ofFn_succ, Fin.cons_zero, goodList1100, hs]
              simpa [Fin.tail] using m.2⟩
            left_inv := fun m ↦ by
              apply Subtype.ext
              ext i
              refine Fin.cases ?_ ?_ i
              · simp [m.2.1]
              · intro j; simp [Fin.tail]
            right_inv := fun m ↦ by
              apply Subtype.ext
              ext i
              simp [Fin.tail] }
        rw [Nat.card_congr e, ih st']
    rw [Nat.card_congr hsplit, Nat.card_sum, hcard_branch 0, hcard_branch 1, cntNo1100]

private lemma cntNo1100_bound (k : ℕ) (st : Fin 4) :
    100 ^ k * cntNo1100 k st ≤ (![218, 185, 118, 100] : Fin 4 → ℕ) st * 185 ^ k := by
  induction k generalizing st with
  | zero => fin_cases st <;> decide
  | succ k ih =>
    have h0 := ih 0
    have h1 := ih 1
    have h2 := ih 2
    have h3 := ih 3
    fin_cases st <;> simp only [cntNo1100, stepNo1100, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1 h2 h3 ⊢
    · calc
        100 ^ (k + 1) * (cntNo1100 k 0 + cntNo1100 k 1)
          = 100 * (100 ^ k * cntNo1100 k 0 + 100 ^ k * cntNo1100 k 1) := by ring
        _ ≤ 100 * (218 * 185 ^ k + 185 * 185 ^ k) := by nlinarith
        _ = 40300 * 185 ^ k := by ring
        _ ≤ 40330 * 185 ^ k := Nat.mul_le_mul_right _ (by decide)
        _ = 218 * 185 ^ (k + 1) := by ring
    · calc
        100 ^ (k + 1) * (cntNo1100 k 0 + cntNo1100 k 2)
          = 100 * (100 ^ k * cntNo1100 k 0 + 100 ^ k * cntNo1100 k 2) := by ring
        _ ≤ 100 * (218 * 185 ^ k + 118 * 185 ^ k) := by nlinarith
        _ = 33600 * 185 ^ k := by ring
        _ ≤ 34225 * 185 ^ k := Nat.mul_le_mul_right _ (by decide)
        _ = 185 * 185 ^ (k + 1) := by ring
    · calc
        100 ^ (k + 1) * (cntNo1100 k 3 + cntNo1100 k 2)
          = 100 * (100 ^ k * cntNo1100 k 3 + 100 ^ k * cntNo1100 k 2) := by ring
        _ ≤ 100 * (100 * 185 ^ k + 118 * 185 ^ k) := by nlinarith
        _ = 21800 * 185 ^ k := by ring
        _ ≤ 21830 * 185 ^ k := Nat.mul_le_mul_right _ (by decide)
        _ = 118 * 185 ^ (k + 1) := by ring
    · calc
        100 ^ (k + 1) * (0 + cntNo1100 k 1)
          = 100 * (100 ^ k * cntNo1100 k 1) := by ring
        _ ≤ 100 * (185 * 185 ^ k) := by nlinarith
        _ = 100 * 185 ^ (k + 1) := by rw [pow_succ]; ring

private lemma exists_min_binVal_moves (k : ℕ) (P : Position 2) (hP : size P = k ∧ Reachable P) :
    ∃ m : Fin k → Fin 2, applyMoves 2 (List.ofFn m) = P ∧
      goodList1100 0 (List.ofFn m) = true := by
  classical
  let M : Finset (Fin k → Fin 2) :=
    Finset.univ.filter fun m ↦ applyMoves 2 (List.ofFn m) = P
  have hM : M.Nonempty := by
    rcases hP.2 with ⟨ms, hms⟩
    have hlen : ms.length = k := by rw [← size_applyMoves 2 ms, hms, hP.1]
    refine ⟨fun i ↦ ms[i.1]'(hlen ▸ i.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hof : List.ofFn (fun i : Fin k ↦ ms[i.1]'(hlen ▸ i.2)) = ms :=
      List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ by simp
    rw [hof, hms]
  obtain ⟨m₀, hm₀_mem, hm₀_min⟩ := Finset.exists_min_image M (fun m ↦ binVal (List.ofFn m)) hM
  refine ⟨m₀, (Finset.mem_filter.mp hm₀_mem).2, ?_⟩
  by_contra hfalse
  have hbf : goodList1100 0 (List.ofFn m₀) = false := Bool.eq_false_iff.mpr hfalse
  obtain ⟨u, v, huv⟩ := goodList1100_eq_false 0 (List.ofFn m₀) hbf
  simp only [prefixOfState1100, List.nil_append] at huv
  have hlen_rep : (u ++ [0, 0, 1, 1] ++ v).length = k := by
    have hlen0 : (List.ofFn m₀).length = k := List.length_ofFn
    rw [huv] at hlen0
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen0 ⊢
    omega
  let m' : Fin k → Fin 2 := fun i ↦ (u ++ [0, 0, 1, 1] ++ v)[i.1]'(hlen_rep ▸ i.2)
  have hofFn : List.ofFn m' = u ++ [0, 0, 1, 1] ++ v :=
    List.ext_getElem (by simpa [List.length_ofFn] using hlen_rep.symm) fun i hi1 hi2 ↦ by
      simp [m']
  have hm'_mem : m' ∈ M := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hofFn, applyMoves_two_replace_1100, ← huv]
    exact (Finset.mem_filter.mp hm₀_mem).2
  have hlt : binVal (List.ofFn m') < binVal (List.ofFn m₀) := by
    rw [hofFn, huv]
    exact binVal_replace_1100 u v
  exact absurd (hm₀_min m' hm'_mem) (Nat.not_le_of_lt hlt)

private lemma F_two_le_cntNo1100 (k : ℕ) : F 2 k ≤ cntNo1100 k 0 := by
  classical
  let pickMin : {P : Position 2 // size P = k ∧ Reachable P} →
      {m : Fin k → Fin 2 // goodList1100 0 (List.ofFn m) = true} := fun P ↦
    ⟨Classical.choose (exists_min_binVal_moves k P.1 P.2),
     (Classical.choose_spec (exists_min_binVal_moves k P.1 P.2)).2⟩
  have hinj : Function.Injective pickMin := by
    intro P Q hPQ
    have hm_eq : (pickMin P).1 = (pickMin Q).1 := congrArg Subtype.val hPQ
    have hP_app : applyMoves 2 (List.ofFn (pickMin P).1) = P.1 :=
      (Classical.choose_spec (exists_min_binVal_moves k P.1 P.2)).1
    have hQ_app : applyMoves 2 (List.ofFn (pickMin Q).1) = Q.1 :=
      (Classical.choose_spec (exists_min_binVal_moves k Q.1 Q.2)).1
    apply Subtype.ext
    rw [← hP_app, ← hQ_app, hm_eq]
  rw [F_def, ← card_goodList1100 k 0]
  exact Nat.card_le_card_of_injective pickMin hinj

/-- Unconditional upper bound `λ_2 < 1.85296` deduced from `F(2, k) ≤ 2.18 * 1.85^k` (via
`[1, 1, 0, 0]`-avoiding move sequences). -/
theorem growthRate_two_lt_upper : growthRate 2 < 1.85296 := by
  have hlim : Tendsto (fun k : ℕ ↦ ((1.85296 : ℝ) / 1.85) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  rcases eventually_atTop.mp (hlim.eventually_gt_atTop 218) with ⟨K, hK⟩
  let k := max K 1
  have hk_pos : 0 < k := lt_of_lt_of_le Nat.one_pos (le_max_right K 1)
  have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hpow_gt : (218 : ℝ) < ((1.85296 : ℝ) / 1.85) ^ k := hK k (le_max_left K 1)
  have hF_nat : 100 ^ k * F 2 k ≤ 218 * 185 ^ k :=
    (Nat.mul_le_mul_left _ (F_two_le_cntNo1100 k)).trans (cntNo1100_bound k 0)
  have hF_real : (F 2 k : ℝ) < (1.85296 : ℝ) ^ k := by
    have h1 : (100 : ℝ) ^ k * (F 2 k : ℝ) ≤ 218 * (185 : ℝ) ^ k := by exact_mod_cast hF_nat
    have h2 : (F 2 k : ℝ) ≤ 218 * (1.85 : ℝ) ^ k := by
      have h100 : (0 : ℝ) < (100 : ℝ) ^ k := by positivity
      calc
        (F 2 k : ℝ) ≤ 218 * (185 : ℝ) ^ k / (100 : ℝ) ^ k := (le_div_iff₀ h100).mpr (by linarith)
        _ = 218 * (1.85 : ℝ) ^ k := by
          rw [mul_div_assoc, ← div_pow]
          norm_num
    have h3 : (218 : ℝ) * (1.85 : ℝ) ^ k < (1.85296 : ℝ) ^ k := by
      have h := mul_lt_mul_of_pos_right hpow_gt (by positivity : (0 : ℝ) < (1.85 : ℝ) ^ k)
      rw [← mul_pow, div_mul_cancel₀ _ (by norm_num)] at h
      exact h
    exact lt_of_le_of_lt h2 h3
  have hrpow : (F 2 k : ℝ) ^ ((k : ℝ)⁻¹) < 1.85296 := by
    refine lt_of_pow_lt_pow_left₀ k (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), inv_mul_cancel₀ hk_real.ne',
      Real.rpow_one]
    exact hF_real
  exact lt_of_le_of_lt (growthRate_le_rpow 2 hk_pos) hrpow

end Papers.arxiv_2609_33068
