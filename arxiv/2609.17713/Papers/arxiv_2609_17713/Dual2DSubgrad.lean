module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciccarelli, Fabio Furini, "A tight
   1/3-approximation algorithm and fully polynomial-time approximation schemes for the Colored
   Knapsack Problem", arXiv:2609.17713 (v1), https://arxiv.org/abs/2609.17713v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17713.LPSolverKP
public import Papers.arxiv_2609_17713.WeightedBoyerMoore
public import Papers.arxiv_2609_17713.LPSolver2D
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Time Primal Reconstruction and End-to-End $O(n)$ Solver for $\mathrm{LP_{Col}}$

This module combines `solveKPLPTimed`, `weightedBoyerMooreTimed`, and `solveDual2DTimed` with a
deterministic $O(n)$ primal reconstruction (`reconstructPrimal2DTimed`) to obtain the complete
computable $O(n)$ LP solver `ColoredKnapsack.lpSolveTimed` for $\mathrm{LP_{Col}}$.

## Main declarations

- `splitByRankTimed`: $O(|L|)$ BFPRT-based rank partition of a list by integer key.
- `isBasicLPFeasible_of_two_frac`: basic-feasibility criterion for two fractional variables with
  nonzero $2 \times 2$ determinant against capacity and the tight color constraint.
- `ColoredKnapsack.reconstructPrimal2DTimed`: $O(n)$ pair-walk primal recovery from `(u*, v*)`.
- `ColoredKnapsack.lpSolveTimed`: end-to-end $O(n)$ computable optimal basic LP solver for
  $\mathrm{LP_{Col}}$, with `lpSolveTimed_isOptimal`, `lpSolveTimed_isBasic`,
  `lpSolveTimed_steps_le`, and `lpSolveTimed_costIsBigO`.
-/

public section

namespace Papers.arxiv_2609_17713

open Finset

/-! ### Linear-Time Rank Splitting (`splitByRankTimed`) -/

/-- Step-counted list split `(l.take k, l.drop k)` charging at most `l.length + 1` steps. -/
@[expose] def splitAtTimed {α : Type*} : ℕ → List α → Timed (List α × List α)
  | 0, l => Timed.pure ([], l) |>.tick 1
  | _ + 1, [] => Timed.pure ([], []) |>.tick 1
  | k + 1, x :: xs =>
      (splitAtTimed k xs).map (fun (l1, l2) ↦ (x :: l1, l2)) |>.tick 1

theorem splitAtTimed_val {α : Type*} :
    ∀ (k : ℕ) (l : List α), (splitAtTimed k l).val = (l.take k, l.drop k)
  | 0, l => by simp [splitAtTimed]
  | k + 1, [] => by simp [splitAtTimed]
  | k + 1, x :: xs => by
      simp [splitAtTimed, splitAtTimed_val k xs]

theorem splitAtTimed_steps_le {α : Type*} :
    ∀ (k : ℕ) (l : List α), (splitAtTimed k l).steps ≤ l.length + 1
  | 0, l => by simp [splitAtTimed]
  | k + 1, [] => by simp [splitAtTimed]
  | k + 1, x :: xs => by
      have ih := splitAtTimed_steps_le k xs
      simp [splitAtTimed]
      omega

/-- Deterministic $O(|l|)$ partition of `l` into `(lo, hi)` with `lo.length = k` (for
`k ≤ l.length`) and `∀ a ∈ lo, ∀ b ∈ hi, key a ≤ key b`. -/
@[expose] def splitByRankTimed {α : Type*} (key : α → ℤ) (l : List α) (k : ℕ) :
    Timed (List α × List α) :=
  if k = 0 then
    Timed.pure ([], l) |>.tick 1
  else if l.length ≤ k then
    Timed.pure (l, []) |>.tick 1
  else
    match l with
    | [] => Timed.pure ([], []) |>.tick 1
    | x₀ :: _ =>
        (bfprtSelectTimed key x₀ l k).bind fun piv ↦
          (partition3Timed key (key piv) l).bind fun (ltL, eqL, gtL) ↦
            (splitAtTimed (k - ltL.length) eqL).bind fun (eqLo, eqHi) ↦
              (listAppendTimed ltL eqLo).bind fun lo ↦
                (listAppendTimed eqHi gtL).map fun hi ↦ (lo, hi)

theorem splitByRankTimed_steps_le {α : Type*} (key : α → ℤ) (l : List α) (k : ℕ) :
    (splitByRankTimed key l k).steps ≤ 1004 * l.length + 5 := by
  unfold splitByRankTimed
  split_ifs with h0 hle
  · simp
  · simp
  · cases l with
    | nil => simp
    | cons x₀ xs =>
        simp only [Timed.bind_steps, Timed.map_steps]
        have hbf := bfprtSelectTimed_steps_le key x₀ (x₀ :: xs) k
        have hpt := partition3Timed_steps key (key (bfprtSelectTimed key x₀ (x₀ :: xs) k).val)
          (x₀ :: xs)
        have hsp := partition3Timed_spec key (key (bfprtSelectTimed key x₀ (x₀ :: xs) k).val)
          (x₀ :: xs)
        set piv := (bfprtSelectTimed key x₀ (x₀ :: xs) k).val
        set pt := (partition3Timed key (key piv) (x₀ :: xs)).val
        set ltL := pt.1
        set eqL := pt.2.1
        set gtL := pt.2.2
        have hlen_sum : ltL.length + eqL.length + gtL.length = (x₀ :: xs).length := by
          have := hsp.1.length_eq
          simp only [List.length_append] at this
          exact this
        have hsa := splitAtTimed_steps_le (k - ltL.length) eqL
        set sp := (splitAtTimed (k - ltL.length) eqL).val
        set eqLo := sp.1
        set eqHi := sp.2
        have htake : eqLo = eqL.take (k - ltL.length) := by
          have := splitAtTimed_val (k - ltL.length) eqL
          exact congrArg Prod.fst this
        have hdrop : eqHi = eqL.drop (k - ltL.length) := by
          have := splitAtTimed_val (k - ltL.length) eqL
          exact congrArg Prod.snd this
        have ha1 := listAppendTimed_steps_le ltL eqLo
        have ha2 := listAppendTimed_steps_le eqHi gtL
        have hhi_le : eqHi.length ≤ eqL.length := by rw [hdrop, List.length_drop]; omega
        omega

theorem splitByRankTimed_spec {α : Type*} (key : α → ℤ) (l : List α) (k : ℕ)
    (hk : k ≤ l.length) :
    let res := (splitByRankTimed key l k).val
    (res.1 ++ res.2).Perm l ∧
      res.1.length = k ∧
      ∀ a ∈ res.1, ∀ b ∈ res.2, key a ≤ key b := by
  dsimp only
  unfold splitByRankTimed
  by_cases h0 : k = 0
  · simp [h0]
  · by_cases hle : l.length ≤ k
    · have hkeq : k = l.length := le_antisymm hk hle
      simp only [h0, ↓reduceIte, hle, Timed.tick_val, Timed.pure_val]
      simp [hkeq]
    · have hklt : k < l.length := lt_of_not_ge hle
      cases l with
      | nil => simp at hklt
      | cons x₀ xs =>
          simp only [h0, ↓reduceIte, hle, Timed.bind_val, Timed.map_val]
          set piv := (bfprtSelectTimed key x₀ (x₀ :: xs) k).val
          have hrk := bfprtSelectTimed_rank key x₀ hklt
          dsimp only at hrk
          have hsp := partition3Timed_spec key (key piv) (x₀ :: xs)
          dsimp only at hsp
          set pt := (partition3Timed key (key piv) (x₀ :: xs)).val
          set ltL := pt.1
          set eqL := pt.2.1
          set gtL := pt.2.2
          have hlt_count : (x₀ :: xs).countP (fun x ↦ decide (key x ≤ key piv)) =
              ltL.length + eqL.length := by
            rw [hsp.2.1, hsp.2.2.1]
            clear hsp hrk
            induction (x₀ :: xs) with
            | nil => simp
            | cons y ys ih =>
                simp only [List.countP_cons]
                by_cases hlt : key y < key piv
                · have hle' : key y ≤ key piv := le_of_lt hlt
                  have hne' : key y ≠ key piv := ne_of_lt hlt
                  simp [hlt, hle', hne', ih]; omega
                · by_cases heq : key y = key piv
                  · simp [heq, ih]; omega
                  · have hnle : ¬ key y ≤ key piv := fun h ↦
                      (lt_or_eq_of_le h).elim hlt heq
                    simp [hlt, hnle, heq, ih]
          have hlt_le : ltL.length ≤ k := by rw [hsp.2.1]; exact hrk.1
          have hk_lt_sum : k < ltL.length + eqL.length := by rw [← hlt_count]; exact hrk.2
          have hsa_val := splitAtTimed_val (k - ltL.length) eqL
          set sp := (splitAtTimed (k - ltL.length) eqL).val
          set eqLo := sp.1
          set eqHi := sp.2
          have heqLo : eqLo = eqL.take (k - ltL.length) := congrArg Prod.fst hsa_val
          have heqHi : eqHi = eqL.drop (k - ltL.length) := congrArg Prod.snd hsa_val
          rw [listAppendTimed_val, listAppendTimed_val]
          refine ⟨?_, ?_, ?_⟩
          · have hcat : (ltL ++ eqLo) ++ (eqHi ++ gtL) = ltL ++ (eqLo ++ eqHi) ++ gtL := by
              simp [List.append_assoc]
            have htd : eqLo ++ eqHi = eqL := by
              rw [heqLo, heqHi, List.take_append_drop]
            rw [hcat, htd]
            exact hsp.1
          · rw [List.length_append, heqLo, List.length_take]
            omega
          · intro a ha b hb
            rw [List.mem_append] at ha hb
            have ha_le : key a ≤ key piv := by
              rcases ha with ha1 | ha2
              · exact le_of_lt (hsp.2.2.2.2.1 a ha1)
              · rw [heqLo] at ha2
                exact le_of_eq (hsp.2.2.2.2.2.1 a (List.mem_of_mem_take ha2))
            have hb_ge : key piv ≤ key b := by
              rcases hb with hb1 | hb2
              · rw [heqHi] at hb1
                exact le_of_eq (hsp.2.2.2.2.2.1 b (List.mem_of_mem_drop hb1)).symm
              · exact le_of_lt (hsp.2.2.2.2.2.2 b hb2)
            exact le_trans ha_le hb_ge

theorem splitByRankTimed_len_le {α : Type*} (key : α → ℤ) (l : List α) (k : ℕ) :
    (splitByRankTimed key l k).val.1.length ≤ l.length ∧
      (splitByRankTimed key l k).val.2.length ≤ l.length := by
  by_cases hk : k ≤ l.length
  · have hlen := (splitByRankTimed_spec key l k hk).1.length_eq
    simp only [List.length_append] at hlen
    exact ⟨by omega, by omega⟩
  · have hk' : l.length ≤ k := by omega
    have hk0 : k ≠ 0 := by omega
    simp [splitByRankTimed, hk0, hk']

theorem splitByRankTimed_len_sum {α : Type*} (key : α → ℤ) (l : List α) (k : ℕ) :
    (splitByRankTimed key l k).val.1.length +
      (splitByRankTimed key l k).val.2.length = l.length := by
  by_cases hk : k ≤ l.length
  · have hlen := (splitByRankTimed_spec key l k hk).1.length_eq
    simpa [List.length_append] using hlen
  · have hk' : l.length ≤ k := by omega
    have hk0 : k ≠ 0 := by omega
    simp [splitByRankTimed, hk0, hk']

/-! ### Basic Feasible Solution Criterion for Two Fractional Variables -/

namespace ColoredKnapsack

variable {n m : ℕ} (I : ColoredKnapsack n m)

/-- If an LP-feasible vector `x` has fractional set `F = {a, b}` (`a ≠ b`), tight capacity
`I.lpWeight x = I.capacity`, tight color slack `I.lpColorSlack x cStar = 1`, and nonzero
determinant `(I.weight a : ℝ) * s b ≠ (I.weight b : ℝ) * s a`, then `x` is a basic feasible
solution (`IsBasicLPFeasible`) of $\mathrm{LP_{Col}}$. -/
theorem isBasicLPFeasible_of_two_frac {x : Fin n → ℝ} {a b : Fin n} {cStar : Fin m}
    (hfeas : I.IsLPFeasible x) (hab : a ≠ b)
    (hF : (Finset.univ.filter fun i : Fin n ↦ 0 < x i ∧ x i < 1) = {a, b})
    (hw_eq : I.lpWeight x = (I.capacity : ℝ))
    (hc_eq : I.lpColorSlack x cStar = 1)
    (hdet : (I.weight a : ℝ) * (if I.color b = cStar then (1 : ℝ) else -1) ≠
      (I.weight b : ℝ) * (if I.color a = cStar then (1 : ℝ) else -1)) :
    I.IsBasicLPFeasible x := by
  refine ⟨hfeas, ?_⟩
  rw [Submodule.eq_top_iff']
  intro y
  let M := Submodule.span ℝ (I.activeNormalSet x)
  have hei : ∀ i : Fin n, i ≠ a → i ≠ b → Pi.single i (1 : ℝ) ∈ M := by
    intro i hia hib
    have hiF : i ∉ Finset.univ.filter fun j : Fin n ↦ 0 < x j ∧ x j < 1 := by
      rw [hF]; simp [hia, hib]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hiF
    have hint : x i = 0 ∨ x i = 1 := by
      rcases eq_or_lt_of_le (hfeas.1 i).1 with h0 | hpos
      · exact Or.inl h0.symm
      · exact Or.inr (le_antisymm (hfeas.1 i).2 (hiF hpos))
    exact Submodule.subset_span (Or.inl ⟨i, hint, rfl⟩)
  let s : Fin n → ℝ := fun i ↦ if I.color i = cStar then 1 else -1
  have hw_mem : (fun i : Fin n ↦ (I.weight i : ℝ)) ∈ M :=
    Submodule.subset_span (Or.inr (Or.inl ⟨hw_eq, rfl⟩))
  have hs_mem : s ∈ M :=
    Submodule.subset_span (Or.inr (Or.inr ⟨cStar, hc_eq, rfl⟩))
  let rest := (Finset.univ.erase a).erase b
  have hw_rest : (∑ i ∈ rest, (I.weight i : ℝ) • Pi.single i (1 : ℝ)) ∈ M :=
    Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
      (hei i (Finset.ne_of_mem_erase (Finset.mem_erase.mp hi).2) (Finset.ne_of_mem_erase hi))
  have hs_rest : (∑ i ∈ rest, s i • Pi.single i (1 : ℝ)) ∈ M :=
    Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
      (hei i (Finset.ne_of_mem_erase (Finset.mem_erase.mp hi).2) (Finset.ne_of_mem_erase hi))
  let w2 : Fin n → ℝ := (I.weight a : ℝ) • Pi.single a 1 + (I.weight b : ℝ) • Pi.single b 1
  let s2 : Fin n → ℝ := s a • Pi.single a 1 + s b • Pi.single b 1
  have hw2_eq : w2 = (fun i : Fin n ↦ (I.weight i : ℝ)) -
      ∑ i ∈ rest, (I.weight i : ℝ) • Pi.single i (1 : ℝ) := by
    ext j
    simp only [w2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Finset.sum_apply,
      Pi.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hja : j = a
    · subst hja
      have h0 : ∑ i ∈ rest, (if j = i then (I.weight i : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hne : j ≠ i := fun heq ↦
            absurd heq.symm (Finset.ne_of_mem_erase (Finset.mem_erase.mp hi).2)
          simp [hne]
      simp [hab, h0]
    · by_cases hjb : j = b
      · subst hjb
        have h0 : ∑ i ∈ rest, (if j = i then (I.weight i : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hne : j ≠ i := fun heq ↦ absurd heq.symm (Finset.ne_of_mem_erase hi)
            simp [hne]
        simp [hja, h0]
      · have hjmem : j ∈ rest := Finset.mem_erase.mpr ⟨hjb, Finset.mem_erase.mpr ⟨hja, by simp⟩⟩
        have hsj : ∑ i ∈ rest, (if j = i then (I.weight i : ℝ) else 0) = (I.weight j : ℝ) := by
          rw [Finset.sum_eq_single j (fun i _ hne ↦ by simp [hne.symm]) (fun h ↦ absurd hjmem h)]
          simp
        simp [hja, hjb, hsj]
  have hs2_eq : s2 = s - ∑ i ∈ rest, s i • Pi.single i (1 : ℝ) := by
    ext j
    simp only [s2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Finset.sum_apply,
      Pi.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hja : j = a
    · subst hja
      have h0 : ∑ i ∈ rest, (if j = i then s i else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hne : j ≠ i := fun heq ↦
            absurd heq.symm (Finset.ne_of_mem_erase (Finset.mem_erase.mp hi).2)
          simp [hne]
      simp [hab, h0]
    · by_cases hjb : j = b
      · subst hjb
        have h0 : ∑ i ∈ rest, (if j = i then s i else 0) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hne : j ≠ i := fun heq ↦ absurd heq.symm (Finset.ne_of_mem_erase hi)
            simp [hne]
        simp [hja, h0]
      · have hjmem : j ∈ rest := Finset.mem_erase.mpr ⟨hjb, Finset.mem_erase.mpr ⟨hja, by simp⟩⟩
        have hsj : ∑ i ∈ rest, (if j = i then s i else 0) = s j := by
          rw [Finset.sum_eq_single j (fun i _ hne ↦ by simp [hne.symm]) (fun h ↦ absurd hjmem h)]
          simp
        simp [hja, hjb, hsj]
  have hw2_mem : w2 ∈ M := by rw [hw2_eq]; exact Submodule.sub_mem _ hw_mem hw_rest
  have hs2_mem : s2 ∈ M := by rw [hs2_eq]; exact Submodule.sub_mem _ hs_mem hs_rest
  let det : ℝ := (I.weight a : ℝ) * s b - (I.weight b : ℝ) * s a
  have hdet_ne : det ≠ 0 := sub_ne_zero.mpr hdet
  have ha_eq : Pi.single a (1 : ℝ) = det⁻¹ • (s b • w2 - (I.weight b : ℝ) • s2) := by
    ext j
    simp only [w2, s2, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, Pi.single_apply]
    by_cases hja : j = a
    · subst hja; simp only [↓reduceIte, hab, mul_one, mul_zero, add_zero]
      have : det⁻¹ * (s b * (I.weight j : ℝ) - (I.weight b : ℝ) * s j) = det⁻¹ * det := by
        dsimp only [det]; ring
      rw [this, inv_mul_cancel₀ hdet_ne]
    · by_cases hjb : j = b
      · subst hjb; simp only [hja, ↓reduceIte, mul_one, mul_zero, zero_add]; ring
      · simp [hja, hjb]
  have hb_eq : Pi.single b (1 : ℝ) = det⁻¹ • ((I.weight a : ℝ) • s2 - s a • w2) := by
    ext j
    simp only [w2, s2, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, Pi.single_apply]
    by_cases hjb : j = b
    · subst hjb; simp only [hab.symm, ↓reduceIte, mul_one, mul_zero, zero_add]
      have : det⁻¹ * ((I.weight a : ℝ) * s j - s a * (I.weight j : ℝ)) = det⁻¹ * det := by
        dsimp only [det]; ring
      rw [this, inv_mul_cancel₀ hdet_ne]
    · by_cases hja : j = a
      · subst hja; simp only [↓reduceIte, hab, mul_one, mul_zero, add_zero]; ring
      · simp [hja, hjb]
  have ha_mem : Pi.single a (1 : ℝ) ∈ M := by
    rw [ha_eq]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.smul_mem _ _ hw2_mem) (Submodule.smul_mem _ _ hs2_mem))
  have hb_mem : Pi.single b (1 : ℝ) ∈ M := by
    rw [hb_eq]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.smul_mem _ _ hs2_mem) (Submodule.smul_mem _ _ hw2_mem))
  have heq : y = ∑ i : Fin n, y i • Pi.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  rw [heq]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  by_cases hia : i = a
  · rw [hia]; exact ha_mem
  · by_cases hib : i = b
    · rw [hib]; exact hb_mem
    · exact hei i hia hib

/-! ### 2D Dual Boundedness, Dual Multipliers, and Primal Extremal Bounds -/

private lemma exists_pos_forall_fin {k : ℕ} (P : Fin k → ℚ → Prop)
    (h : ∀ i : Fin k, ∃ δ₀ : ℚ, 0 < δ₀ ∧ ∀ δ : ℚ, 0 < δ → δ < δ₀ → P i δ) :
    ∃ δ₀ : ℚ, 0 < δ₀ ∧ ∀ δ : ℚ, 0 < δ → δ < δ₀ → ∀ i : Fin k, P i δ := by
  have hS : ∀ s : Finset (Fin k), ∃ δ₀ : ℚ, 0 < δ₀ ∧
      ∀ δ : ℚ, 0 < δ → δ < δ₀ → ∀ i ∈ s, P i δ := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_pos, fun _ _ _ _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
    | insert a s ha ih =>
        obtain ⟨δ₁, h1, hp1⟩ := h a
        obtain ⟨δ₂, h2, hp2⟩ := ih
        refine ⟨min δ₁ δ₂, lt_min h1 h2, fun δ hd hlt i hi ↦ ?_⟩
        rw [Finset.mem_insert] at hi
        rcases hi with rfl | his
        · exact hp1 δ hd (lt_of_lt_of_le hlt (min_le_left _ _))
        · exact hp2 δ hd (lt_of_lt_of_le hlt (min_le_right _ _)) i his
  obtain ⟨δ₀, hδ₀, hp⟩ := hS Finset.univ
  exact ⟨δ₀, hδ₀, fun δ hd hlt i ↦ hp δ hd hlt i (Finset.mem_univ i)⟩

/-- Whenever `1 < I.lpColorSlack xKPℝ cStar`, scaling `xKP` on `I.colorClass cStar` gives a
feasible point for $\mathrm{LP}_2^=(c^\ast)$, proving unconditional lower boundedness of
`I.dualObj2D cStar`. -/
theorem dual_bounded_of_colorSlack_gt_one {x : SizedArray ℚ n} {cStar : Fin m}
    (hx_bnd : ∀ i : Fin n, 0 ≤ x.get i.val i.isLt ∧ x.get i.val i.isLt ≤ 1)
    (hx_w : I.lpWeight (fun i ↦ (x.get i.val i.isLt : ℝ)) ≤ (I.capacity : ℝ))
    (hc_gt : 1 < I.lpColorSlack (fun i ↦ (x.get i.val i.isLt : ℝ)) cStar) :
    ∃ lb : ℚ, ∀ u v : ℚ, 0 ≤ u → lb ≤ I.dualObj2D cStar u v := by
  let xQ : Fin n → ℚ := fun i ↦ x.get i.val i.isLt
  let A : ℚ := ∑ i ∈ I.colorClass cStar, xQ i
  let B : ℚ := ∑ i ∈ Finset.univ \ I.colorClass cStar, xQ i
  have hslack_eq : (A - B : ℝ) = I.lpColorSlack (fun i ↦ (xQ i : ℝ)) cStar := by
    rw [lpColorSlack_def]
    simp [A, B]
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ (hx_bnd i).1
  have hAB : 1 + B < A := by
    have : (1 : ℝ) < (A - B : ℝ) := hslack_eq ▸ hc_gt
    have : (1 : ℚ) < A - B := by exact_mod_cast this
    linarith
  have hA_pos : 0 < A := by linarith
  let t : ℚ := (1 + B) / A
  have ht_pos : 0 < t := div_pos (by linarith) hA_pos
  have ht_le : t ≤ 1 := (div_le_one hA_pos).mpr (le_of_lt hAB)
  let x0 : Fin n → ℚ := fun i ↦ if I.color i = cStar then t * xQ i else xQ i
  have hx0_bnd : ∀ i : Fin n, 0 ≤ x0 i ∧ x0 i ≤ 1 := fun i ↦ by
    dsimp only [x0]
    split_ifs
    · refine ⟨mul_nonneg (le_of_lt ht_pos) (hx_bnd i).1, ?_⟩
      calc t * xQ i ≤ 1 * xQ i := mul_le_mul_of_nonneg_right ht_le (hx_bnd i).1
        _ ≤ 1 := by linarith [(hx_bnd i).2]
    · exact hx_bnd i
  have hx0_w : (∑ i : Fin n, (I.weight i : ℚ) * x0 i) ≤ (I.capacity : ℚ) := by
    have hle : ∑ i : Fin n, (I.weight i : ℚ) * x0 i ≤ ∑ i : Fin n, (I.weight i : ℚ) * xQ i := by
      apply Finset.sum_le_sum
      intro i _
      have hwi : (0 : ℚ) ≤ (I.weight i : ℚ) := by exact_mod_cast (le_of_lt (I.weight_pos i))
      apply mul_le_mul_of_nonneg_left _ hwi
      dsimp only [x0]
      split_ifs
      · exact mul_le_of_le_one_left (hx_bnd i).1 ht_le
      · exact le_rfl
    have hxq_w : (∑ i : Fin n, (I.weight i : ℚ) * xQ i : ℚ) ≤ (I.capacity : ℚ) := by
      have hr : ((∑ i : Fin n, (I.weight i : ℚ) * xQ i : ℚ) : ℝ) =
          I.lpWeight (fun i ↦ (xQ i : ℝ)) := by
        rw [lpWeight_def]; simp
      exact_mod_cast hr ▸ hx_w
    exact le_trans hle hxq_w
  have hx0_s : (∑ i : Fin n, (if I.color i = cStar then (1 : ℚ) else -1) * x0 i) = 1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ I.color i = cStar)]
    have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ I.color i = cStar),
        (if I.color i = cStar then (1 : ℚ) else -1) * x0 i) = t * A := by
      have hflt : Finset.univ.filter (fun i : Fin n ↦ I.color i = cStar) = I.colorClass cStar := by
        ext i; simp [I.mem_colorClass_iff]
      rw [hflt, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [I.mem_colorClass_iff] at hi
      simp [x0, hi]
    have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ I.color i = cStar),
        (if I.color i = cStar then (1 : ℚ) else -1) * x0 i) = -B := by
      have hflt : Finset.univ.filter (fun i : Fin n ↦ ¬ I.color i = cStar) =
          Finset.univ \ I.colorClass cStar := by
        ext i; simp [I.mem_colorClass_iff]
      rw [hflt, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hic : I.color i ≠ cStar := fun h ↦ by
        simp [I.mem_colorClass_iff, h] at hi
      simp [x0, hic]
    rw [h1, h2]
    dsimp only [t]
    field_simp [hA_pos.ne']
    ring
  refine ⟨∑ i : Fin n, (I.profit i : ℚ) * x0 i, fun u v hu ↦ ?_⟩
  have hsum : ∀ i : Fin n,
      x0 i * ((I.profit i : ℚ) - (I.weight i : ℚ) * u -
        (if I.color i = cStar then (1 : ℚ) else -1) * v) ≤
      max 0 ((I.profit i : ℚ) - (I.weight i : ℚ) * u -
        (if I.color i = cStar then (1 : ℚ) else -1) * v) := fun i ↦ by
    set d := (I.profit i : ℚ) - (I.weight i : ℚ) * u -
      (if I.color i = cStar then (1 : ℚ) else -1) * v
    rcases le_total d 0 with hd | hd
    · rw [max_eq_left hd]
      exact mul_nonpos_of_nonneg_of_nonpos (hx0_bnd i).1 hd
    · rw [max_eq_right hd]
      exact mul_le_of_le_one_left hd (hx0_bnd i).2
  have hterm_sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hsum i
  have hrearr : (∑ i : Fin n, (I.profit i : ℚ) * x0 i) =
      (∑ i : Fin n, (I.weight i : ℚ) * x0 i) * u +
      (∑ i : Fin n, (if I.color i = cStar then (1 : ℚ) else -1) * x0 i) * v +
      ∑ i : Fin n, x0 i * ((I.profit i : ℚ) - (I.weight i : ℚ) * u -
        (if I.color i = cStar then (1 : ℚ) else -1) * v) := by
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hrearr, hx0_s, one_mul]
  have hwu : (∑ i : Fin n, (I.weight i : ℚ) * x0 i) * u ≤ (I.capacity : ℚ) * u :=
    mul_le_mul_of_nonneg_right hx0_w hu
  rw [I.dualObj2D_def]
  linarith

/-- Whenever `1 < I.lpColorSlack xKPℝ cStar` and `(uStar, vStar)` minimizes `I.dualObj2D cStar`
over `0 ≤ u`, `0 ≤ vStar` holds. -/
theorem vStar_nonneg_of_opt {xKP : SizedArray ℚ n} {uKP : ℚ} {cStar : Fin m}
    (huKP : 0 ≤ uKP)
    (hxKP_bnd : ∀ i : Fin n, 0 ≤ xKP.get i.val i.isLt ∧ xKP.get i.val i.isLt ≤ 1)
    (hxKP_w : I.lpWeight (fun i ↦ (xKP.get i.val i.isLt : ℝ)) ≤ (I.capacity : ℝ))
    (hxKP_tight : 0 < uKP → I.lpWeight (fun i ↦ (xKP.get i.val i.isLt : ℝ)) = (I.capacity : ℝ))
    (hxKP_hi : ∀ i : Fin n, (uKP : ℝ) * (I.weight i : ℝ) < (I.profit i : ℝ) →
      (xKP.get i.val i.isLt : ℝ) = 1)
    (hxKP_lo : ∀ i : Fin n, (I.profit i : ℝ) < (uKP : ℝ) * (I.weight i : ℝ) →
      (xKP.get i.val i.isLt : ℝ) = 0)
    (hc_gt : 1 < I.lpColorSlack (fun i ↦ (xKP.get i.val i.isLt : ℝ)) cStar)
    {uStar vStar : ℚ} (huStar : 0 ≤ uStar)
    (hmin : ∀ u v : ℚ, 0 ≤ u → I.dualObj2D cStar uStar vStar ≤ I.dualObj2D cStar u v) :
    0 ≤ vStar := by
  by_contra hv_lt
  have hv_neg : vStar < 0 := lt_of_not_ge hv_lt
  let xQ : Fin n → ℚ := fun i ↦ xKP.get i.val i.isLt
  have hdual_KP : I.dualObj2D cStar uKP 0 = ∑ i : Fin n, (I.profit i : ℚ) * xQ i := by
    rw [I.dualObj2D_def]
    have hwu : (I.capacity : ℚ) * uKP = (∑ i : Fin n, (I.weight i : ℚ) * xQ i) * uKP := by
      rcases eq_or_lt_of_le huKP with h0 | hpos
      · rw [← h0]; ring
      · have heq := hxKP_tight hpos
        have hr_eq : ((I.capacity : ℚ) : ℝ) =
            ((∑ i : Fin n, (I.weight i : ℚ) * xQ i : ℚ) : ℝ) := by
          calc ((I.capacity : ℚ) : ℝ) = (I.capacity : ℝ) := by push_cast; rfl
            _ = I.lpWeight (fun i ↦ (xQ i : ℝ)) := heq.symm
            _ = _ := by rw [lpWeight_def]; simp [xQ]
        have hr : (I.capacity : ℚ) = ∑ i : Fin n, (I.weight i : ℚ) * xQ i := by exact_mod_cast hr_eq
        rw [hr]
    have hsum : ∑ i : Fin n, max 0 ((I.profit i : ℚ) - (I.weight i : ℚ) * uKP -
        (if I.color i = cStar then (1 : ℚ) else -1) * 0) =
        ∑ i : Fin n, xQ i * ((I.profit i : ℚ) - (I.weight i : ℚ) * uKP) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [mul_zero, sub_zero]
      rcases lt_trichotomy (uKP * (I.weight i : ℚ)) (I.profit i : ℚ) with hgt | heq | hlt
      · have hx1 : xQ i = 1 := by exact_mod_cast hxKP_hi i (by exact_mod_cast hgt)
        rw [hx1, one_mul, max_eq_right (by linarith)]
      · have hzero : (I.profit i : ℚ) - (I.weight i : ℚ) * uKP = 0 := by linarith
        rw [hzero, max_self, mul_zero]
      · have hx0 : xQ i = 0 := by exact_mod_cast hxKP_lo i (by exact_mod_cast hlt)
        rw [hx0, zero_mul, max_eq_left (by linarith)]
    rw [hwu, add_zero, hsum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  have hslack_gt : (1 : ℚ) < ∑ i : Fin n, (if I.color i = cStar then (1 : ℚ) else -1) * xQ i := by
    have hr : I.lpColorSlack (fun i ↦ (xQ i : ℝ)) cStar =
        ((∑ i : Fin n, (if I.color i = cStar then (1 : ℚ) else -1) * xQ i : ℚ) : ℝ) := by
      rw [lpColorSlack_eq_sum_ite]
      simp [apply_ite]
    exact_mod_cast hr ▸ hc_gt
  have hcap_ge : (∑ i : Fin n, (I.weight i : ℚ) * xQ i) ≤ (I.capacity : ℚ) := by
    have hr : ((∑ i : Fin n, (I.weight i : ℚ) * xQ i : ℚ) : ℝ) =
        I.lpWeight (fun i ↦ (xQ i : ℝ)) := by
      rw [lpWeight_def]; simp
    exact_mod_cast hr ▸ hxKP_w
  have hlb : (∑ i : Fin n, (I.profit i : ℚ) * xQ i) +
      vStar * (1 - ∑ i : Fin n, (if I.color i = cStar then (1 : ℚ) else -1) * xQ i) ≤
      I.dualObj2D cStar uStar vStar := by
    have hsum : ∑ i : Fin n, xQ i * ((I.profit i : ℚ) - (I.weight i : ℚ) * uStar -
          (if I.color i = cStar then (1 : ℚ) else -1) * vStar) ≤
        ∑ i : Fin n, max 0 ((I.profit i : ℚ) - (I.weight i : ℚ) * uStar -
          (if I.color i = cStar then (1 : ℚ) else -1) * vStar) := by
      apply Finset.sum_le_sum
      intro i _
      set d := (I.profit i : ℚ) - (I.weight i : ℚ) * uStar -
        (if I.color i = cStar then (1 : ℚ) else -1) * vStar
      rcases le_total d 0 with hd | hd
      · rw [max_eq_left hd]; exact mul_nonpos_of_nonneg_of_nonpos (hxKP_bnd i).1 hd
      · rw [max_eq_right hd]; exact mul_le_of_le_one_left hd (hxKP_bnd i).2
    have hwu : (∑ i : Fin n, (I.weight i : ℚ) * xQ i) * uStar ≤ (I.capacity : ℚ) * uStar :=
      mul_le_mul_of_nonneg_right hcap_ge huStar
    have hrearr : (∑ i : Fin n, (I.profit i : ℚ) * xQ i) +
        vStar * (1 - ∑ i : Fin n, (if I.color i = cStar then (1 : ℚ) else -1) * xQ i) =
        (∑ i : Fin n, (I.weight i : ℚ) * xQ i) * uStar + vStar +
        ∑ i : Fin n, xQ i * ((I.profit i : ℚ) - (I.weight i : ℚ) * uStar -
          (if I.color i = cStar then (1 : ℚ) else -1) * vStar) := by
      calc (∑ i : Fin n, (I.profit i : ℚ) * xQ i) +
            vStar * (1 - ∑ i : Fin n, (if I.color i = cStar then (1 : ℚ) else -1) * xQ i)
          = vStar + ∑ i : Fin n, ((I.profit i : ℚ) * xQ i -
              vStar * ((if I.color i = cStar then (1 : ℚ) else -1) * xQ i)) := by
            simp only [mul_sub, mul_one, Finset.mul_sum, Finset.sum_sub_distrib]; ring
        _ = vStar + ∑ i : Fin n, ((I.weight i : ℚ) * xQ i * uStar +
              xQ i * ((I.profit i : ℚ) - (I.weight i : ℚ) * uStar -
                (if I.color i = cStar then (1 : ℚ) else -1) * vStar)) := by
            congr 1; apply Finset.sum_congr rfl; intro i _; ring
        _ = (∑ i : Fin n, (I.weight i : ℚ) * xQ i) * uStar + vStar +
              ∑ i : Fin n, xQ i * ((I.profit i : ℚ) - (I.weight i : ℚ) * uStar -
                (if I.color i = cStar then (1 : ℚ) else -1) * vStar) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]; ring
    rw [I.dualObj2D_def]
    linarith
  have hv_pos : 0 < vStar * (1 - ∑ i : Fin n, (if I.color i = cStar then (1 : ℚ) else -1) * xQ i) :=
    mul_pos_of_neg_of_neg hv_neg (by linarith)
  have hle := hmin uKP 0 huKP
  linarith

/-- Color-balance multiplier `+1` (color `cStar`) or `-1` (other colors) in the 2D dual. -/
@[expose] def dualSlackSign {n m : ℕ} (I : ColoredKnapsack n m) (cStar : Fin m)
    (i : Fin n) : ℚ :=
  if I.color i = cStar then 1 else -1

theorem dualSlackSign_def {n m : ℕ} (I : ColoredKnapsack n m) (cStar : Fin m) (i : Fin n) :
    I.dualSlackSign cStar i = if I.color i = cStar then 1 else -1 := rfl

/-- Reduced profit `p_i - w_i * u - dualSlackSign cStar i * v` at dual multipliers `(u, v)`. -/
@[expose] def dualReducedProfit {n m : ℕ} (I : ColoredKnapsack n m) (cStar : Fin m)
    (u v : ℚ) (i : Fin n) : ℚ :=
  (I.profit i : ℚ) - (I.weight i : ℚ) * u - I.dualSlackSign cStar i * v

theorem dualReducedProfit_def {n m : ℕ} (I : ColoredKnapsack n m) (cStar : Fin m)
    (u v : ℚ) (i : Fin n) :
    I.dualReducedProfit cStar u v i =
      (I.profit i : ℚ) - (I.weight i : ℚ) * u - I.dualSlackSign cStar i * v := rfl

private lemma dualObj2D_pert {n m : ℕ} (I : ColoredKnapsack n m) (cStar : Fin m)
    {uStar vStar : ℚ} (du dv : ℚ)
    (hmin : ∀ u v : ℚ, 0 ≤ u → I.dualObj2D cStar uStar vStar ≤ I.dualObj2D cStar u v)
    (hu_feas : ∃ δ₀ : ℚ, 0 < δ₀ ∧ ∀ δ : ℚ, 0 < δ → δ < δ₀ → 0 ≤ uStar + δ * du) :
    0 ≤ (I.capacity : ℚ) * du + dv -
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < I.dualReducedProfit cStar uStar vStar i),
        ((I.weight i : ℚ) * du + I.dualSlackSign cStar i * dv)) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ I.dualReducedProfit cStar uStar vStar i = 0),
        max 0 (-((I.weight i : ℚ) * du + I.dualSlackSign cStar i * dv)) := by
  let d := fun i ↦ I.dualReducedProfit cStar uStar vStar i
  let g := fun i ↦ (I.weight i : ℚ) * du + I.dualSlackSign cStar i * dv
  have hfin : ∃ δ₀ : ℚ, 0 < δ₀ ∧ ∀ δ : ℚ, 0 < δ → δ < δ₀ → ∀ i : Fin n,
      max 0 (d i - δ * g i) =
        if 0 < d i then d i - δ * g i
        else if d i = 0 then δ * max 0 (-g i)
        else 0 := by
    apply exists_pos_forall_fin
    intro i
    rcases lt_trichotomy (d i) 0 with hneg | hzero | hpos
    · by_cases hgi : g i ≤ 0
      · refine ⟨if g i = 0 then 1 else (d i) / (g i), ?_, fun δ hd hlt ↦ ?_⟩
        · split_ifs with h0
          · exact one_pos
          · exact div_pos_of_neg_of_neg hneg (lt_of_le_of_ne hgi h0)
        · have hle0 : d i - δ * g i ≤ 0 := by
            by_cases h0 : g i = 0
            · simp [h0, le_of_lt hneg]
            · have hgneg : g i < 0 := lt_of_le_of_ne hgi h0
              have hdt : δ < d i / g i := by simpa [h0] using hlt
              have := mul_lt_mul_of_neg_right hdt hgneg
              rw [div_mul_cancel₀ _ h0] at this
              linarith
          simp [not_lt_of_gt hneg, ne_of_lt hneg, max_eq_left hle0]
      · have hgpos : 0 < g i := lt_of_not_ge hgi
        refine ⟨1, one_pos, fun δ hd _ ↦ ?_⟩
        have hle0 : d i - δ * g i ≤ 0 := by linarith [mul_pos hd hgpos]
        simp [not_lt_of_gt hneg, ne_of_lt hneg, max_eq_left hle0]
    · refine ⟨1, one_pos, fun δ hd _ ↦ ?_⟩
      simp only [hzero, zero_sub, lt_irrefl, ↓reduceIte]
      rcases le_total (g i) 0 with hg | hg
      · rw [max_eq_right (by nlinarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_left (by nlinarith), max_eq_left (by linarith), mul_zero]
    · by_cases hgi : g i ≤ 0
      · refine ⟨1, one_pos, fun δ hd _ ↦ ?_⟩
        have hge0 : 0 ≤ d i - δ * g i := by
          linarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt hd) hgi]
        simp [hpos, max_eq_right hge0]
      · have hgpos : 0 < g i := lt_of_not_ge hgi
        refine ⟨d i / g i, div_pos hpos hgpos, fun δ _ hlt ↦ ?_⟩
        have := mul_lt_mul_of_pos_right hlt hgpos
        rw [div_mul_cancel₀ _ hgpos.ne'] at this
        simp [hpos, max_eq_right (by linarith : 0 ≤ d i - δ * g i)]
  obtain ⟨δ₁, hδ₁, hstep⟩ := hfin
  obtain ⟨δ₂, hδ₂, huf⟩ := hu_feas
  set δ := min δ₁ δ₂ / 2
  have hδ_pos : 0 < δ := div_pos (lt_min hδ₁ hδ₂) (by norm_num)
  have hδ₁' : δ < δ₁ := lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _)
  have hδ₂' : δ < δ₂ := lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _)
  have hdiff := hmin (uStar + δ * du) (vStar + δ * dv) (huf δ hδ_pos hδ₂')
  have hobj_eq : I.dualObj2D cStar (uStar + δ * du) (vStar + δ * dv) -
      I.dualObj2D cStar uStar vStar =
      δ * ((I.capacity : ℚ) * du + dv -
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i), g i) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ d i = 0), max 0 (-g i)) := by
    have hsplit : ∀ i : Fin n,
        max 0 ((I.profit i : ℚ) - (I.weight i : ℚ) * (uStar + δ * du) -
          I.dualSlackSign cStar i * (vStar + δ * dv)) -
        max 0 (d i) =
        if 0 < d i then -(δ * g i)
        else if d i = 0 then δ * max 0 (-g i)
        else 0 := fun i ↦ by
      have harg : (I.profit i : ℚ) - (I.weight i : ℚ) * (uStar + δ * du) -
          I.dualSlackSign cStar i * (vStar + δ * dv) = d i - δ * g i := by
        dsimp only [d, g, dualReducedProfit]; ring
      rw [harg, hstep δ hδ_pos hδ₁' i]
      rcases lt_trichotomy (d i) 0 with hneg | hzero | hpos
      · simp [not_lt_of_gt hneg, ne_of_lt hneg, max_eq_left (le_of_lt hneg)]
      · simp [hzero]
      · simp [hpos, max_eq_right (le_of_lt hpos)]
    rw [I.dualObj2D_def, I.dualObj2D_def]
    have hd_sub : ∑ i : Fin n, max 0 ((I.profit i : ℚ) - (I.weight i : ℚ) * (uStar + δ * du) -
          I.dualSlackSign cStar i * (vStar + δ * dv)) -
        ∑ i : Fin n, max 0 (d i) =
        (-(δ * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i), g i)) +
          δ * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ d i = 0), max 0 (-g i) := by
      rw [← Finset.sum_sub_distrib]
      have hsub_eq : (∑ i : Fin n, (max 0 ((I.profit i : ℚ) -
            (I.weight i : ℚ) * (uStar + δ * du) -
            I.dualSlackSign cStar i * (vStar + δ * dv)) -
          max 0 (d i))) =
          ∑ i : Fin n, (if 0 < d i then -(δ * g i)
            else if d i = 0 then δ * max 0 (-g i) else 0) :=
        Finset.sum_congr rfl fun i _ ↦ hsplit i
      rw [hsub_eq]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ 0 < d i)]
      congr 1
      · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp [hi]
      · rw [← Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter fun i : Fin n ↦ ¬ 0 < d i) (fun i : Fin n ↦ d i = 0)]
        have hz2 : ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ ¬ 0 < d i).filter
            (fun i : Fin n ↦ ¬ d i = 0),
            (if 0 < d i then -(δ * g i) else if d i = 0 then δ * max 0 (-g i) else 0) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp [hi.1, hi.2]
        have hf1 : (Finset.univ.filter fun i : Fin n ↦ ¬ 0 < d i).filter
            (fun i : Fin n ↦ d i = 0) = Finset.univ.filter fun i : Fin n ↦ d i = 0 := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
          · exact fun h ↦ h.2
          · exact fun h ↦ ⟨by linarith, h⟩
        rw [hz2, add_zero, hf1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp [hi]
    have h0_eq : ∑ i : Fin n, max 0 ((I.profit i : ℚ) - (I.weight i : ℚ) * uStar -
        (if I.color i = cStar then (1 : ℚ) else -1) * vStar) = ∑ i : Fin n, max 0 (d i) := rfl
    have hs_eq : ∑ i : Fin n, max 0 ((I.profit i : ℚ) - (I.weight i : ℚ) * (uStar + δ * du) -
        (if I.color i = cStar then (1 : ℚ) else -1) * (vStar + δ * dv)) =
        ∑ i : Fin n, max 0 ((I.profit i : ℚ) - (I.weight i : ℚ) * (uStar + δ * du) -
          I.dualSlackSign cStar i * (vStar + δ * dv)) := rfl
    rw [h0_eq, hs_eq]
    have hdiff_s : (I.capacity : ℚ) * (uStar + δ * du) + (vStar + δ * dv) +
          ∑ i : Fin n, max 0 ((I.profit i : ℚ) - (I.weight i : ℚ) * (uStar + δ * du) -
            I.dualSlackSign cStar i * (vStar + δ * dv)) -
        ((I.capacity : ℚ) * uStar + vStar + ∑ i : Fin n, max 0 (d i)) =
        δ * ((I.capacity : ℚ) * du + dv) +
          (∑ i : Fin n, max 0 ((I.profit i : ℚ) - (I.weight i : ℚ) * (uStar + δ * du) -
            I.dualSlackSign cStar i * (vStar + δ * dv)) -
          ∑ i : Fin n, max 0 (d i)) := by ring
    rw [hdiff_s, hd_sub]; ring
  have hprod : 0 ≤ δ * ((I.capacity : ℚ) * du + dv -
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i), g i) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ d i = 0), max 0 (-g i)) := by linarith
  exact nonneg_of_mul_nonneg_right hprod hδ_pos

theorem dual_reqS_bounds {n m : ℕ} (I : ColoredKnapsack n m) (cStar : Fin m)
    {uStar vStar : ℚ} (huStar : 0 ≤ uStar)
    (hmin : ∀ u v : ℚ, 0 ≤ u → I.dualObj2D cStar uStar vStar ≤ I.dualObj2D cStar u v) :
    let d := fun i ↦ I.dualReducedProfit cStar uStar vStar i;
    let sP := ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i),
      (if I.color i = cStar then (1 : ℤ) else -1);
    let tPos := Finset.univ.filter (fun i : Fin n ↦ d i = 0 ∧ I.color i = cStar);
    let tNeg := Finset.univ.filter (fun i : Fin n ↦ d i = 0 ∧ I.color i ≠ cStar);
    -(tNeg.card : ℤ) ≤ 1 - sP ∧ 1 - sP ≤ (tPos.card : ℤ) := by
  dsimp only
  have hu0 : ∃ δ₀ : ℚ, 0 < δ₀ ∧ ∀ δ : ℚ, 0 < δ → δ < δ₀ → 0 ≤ uStar + δ * 0 :=
    ⟨1, one_pos, fun _ _ _ ↦ by simpa using huStar⟩
  have hvp := I.dualObj2D_pert cStar 0 1 hmin hu0
  have hvm := I.dualObj2D_pert cStar 0 (-1) hmin hu0
  simp only [mul_zero, zero_add, mul_one, mul_neg, neg_neg] at hvp hvm
  let d := fun i ↦ I.dualReducedProfit cStar uStar vStar i
  have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ d i = 0),
      max 0 (-I.dualSlackSign cStar i)) =
      ((Finset.univ.filter fun i : Fin n ↦ d i = 0 ∧ I.color i ≠ cStar).card : ℚ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun i : Fin n ↦ d i = 0)
      (fun i : Fin n ↦ I.color i = cStar)]
    have h0 : ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ d i = 0).filter
        (fun i : Fin n ↦ I.color i = cStar), max 0 (-I.dualSlackSign cStar i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [dualSlackSign, hi.2]
    have h1' : ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ d i = 0).filter
        (fun i : Fin n ↦ ¬ I.color i = cStar), max 0 (-I.dualSlackSign cStar i) =
        ((Finset.univ.filter fun i : Fin n ↦ d i = 0 ∧ I.color i ≠ cStar).card : ℚ) := by
      have hf : (Finset.univ.filter fun i : Fin n ↦ d i = 0).filter
          (fun i : Fin n ↦ ¬ I.color i = cStar) =
          Finset.univ.filter fun i : Fin n ↦ d i = 0 ∧ I.color i ≠ cStar := by
        ext i; simp
      rw [hf]
      simp only [dualSlackSign]
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ d i = 0 ∧ I.color i ≠ cStar),
            max 0 (-(if I.color i = cStar then (1 : ℚ) else -1))
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ d i = 0 ∧ I.color i ≠ cStar), (1 : ℚ) :=
            Finset.sum_congr rfl fun i hi ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              simp [hi.2]
        _ = _ := by simp
    rw [h0, zero_add, h1']
  have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ d i = 0),
      max 0 (I.dualSlackSign cStar i)) =
      ((Finset.univ.filter fun i : Fin n ↦ d i = 0 ∧ I.color i = cStar).card : ℚ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun i : Fin n ↦ d i = 0)
      (fun i : Fin n ↦ I.color i = cStar)]
    have h0 : ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ d i = 0).filter
        (fun i : Fin n ↦ ¬ I.color i = cStar), max 0 (I.dualSlackSign cStar i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [dualSlackSign, hi.2]
    have h1' : ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ d i = 0).filter
        (fun i : Fin n ↦ I.color i = cStar), max 0 (I.dualSlackSign cStar i) =
        ((Finset.univ.filter fun i : Fin n ↦ d i = 0 ∧ I.color i = cStar).card : ℚ) := by
      have hf : (Finset.univ.filter fun i : Fin n ↦ d i = 0).filter
          (fun i : Fin n ↦ I.color i = cStar) =
          Finset.univ.filter fun i : Fin n ↦ d i = 0 ∧ I.color i = cStar := by
        ext i; simp
      rw [hf]
      simp only [dualSlackSign]
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ d i = 0 ∧ I.color i = cStar),
            max 0 (if I.color i = cStar then (1 : ℚ) else -1)
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ d i = 0 ∧ I.color i = cStar), (1 : ℚ) :=
            Finset.sum_congr rfl fun i hi ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              simp [hi.2]
        _ = _ := by simp
    rw [h1', h0, add_zero]
  set sP : ℤ := ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i),
    (if I.color i = cStar then (1 : ℤ) else -1)
  have hsP : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i), I.dualSlackSign cStar i) =
      (sP : ℚ) := by
    simp [sP, dualSlackSign]
  have hsP_neg : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i), -I.dualSlackSign cStar i) =
      -(sP : ℚ) := by
    rw [Finset.sum_neg_distrib, hsP]
  change 0 ≤ 1 - (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i),
      I.dualSlackSign cStar i) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ d i = 0), max 0 (-I.dualSlackSign cStar i) at hvp
  change 0 ≤ -1 - (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i),
      -I.dualSlackSign cStar i) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ d i = 0), max 0 (I.dualSlackSign cStar i) at hvm
  rw [h1, hsP] at hvp
  rw [h2, hsP_neg] at hvm
  refine ⟨?_, ?_⟩
  · exact_mod_cast (by linarith :
      -((Finset.univ.filter fun i : Fin n ↦ d i = 0 ∧ I.color i ≠ cStar).card : ℚ) ≤ 1 - (sP : ℚ))
  · exact_mod_cast (by linarith :
      1 - (sP : ℚ) ≤ ((Finset.univ.filter fun i : Fin n ↦ d i = 0 ∧ I.color i = cStar).card : ℚ))

private lemma foldl_max_ge_of_mem (init : ℤ) (l : List ℤ) {a : ℤ} (ha : a ∈ l) :
    a ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp at ha
  | cons y ys ih =>
      simp only [List.mem_cons] at ha
      rcases ha with rfl | hy
      · have hstep : ∀ (z : ℤ) (zs : List ℤ), z ≤ zs.foldl max z := by
          intro z zs
          induction zs generalizing z with
          | nil => exact le_rfl
          | cons w ws ihw => exact le_trans (le_max_left z w) (ihw (max z w))
        exact le_trans (le_max_right init a) (hstep (max init a) ys)
      · exact ih (max init y) hy

private lemma foldl_max_le (c init : ℤ) (l : List ℤ)
    (hinit : init ≤ c) (hl : ∀ x ∈ l, x ≤ c) : l.foldl max init ≤ c := by
  induction l generalizing init with
  | nil => exact hinit
  | cons y ys ih =>
      exact ih (max init y) (max_le hinit (hl y List.mem_cons_self))
        (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))

theorem dual_minSol_weight_le {n m : ℕ} (I : ColoredKnapsack n m) (cStar : Fin m)
    {uStar vStar : ℚ} (huStar : 0 ≤ uStar)
    (hmin : ∀ u v : ℚ, 0 ≤ u → I.dualObj2D cStar uStar vStar ≤ I.dualObj2D cStar u v)
    (minPos minNeg remPos remNeg : List (Fin n))
    (hpos_perm : (minPos ++ remPos).Perm
      ((List.finRange n).filter fun i ↦
        decide (I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i = cStar)))
    (hneg_perm : (minNeg ++ remNeg).Perm
      ((List.finRange n).filter fun i ↦
        decide (I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i ≠ cStar)))
    (hpos_ord : ∀ a ∈ minPos, ∀ b ∈ remPos, I.weight a ≤ I.weight b)
    (hneg_ord : ∀ a ∈ minNeg, ∀ b ∈ remNeg, I.weight a ≤ I.weight b)
    (hs_bal : (∑ i ∈ Finset.univ.filter
        (fun i : Fin n ↦ 0 < I.dualReducedProfit cStar uStar vStar i),
        (if I.color i = cStar then (1 : ℤ) else -1)) +
      (minPos.length : ℤ) - (minNeg.length : ℤ) = 1)
    (hmin_disj : minPos = [] ∨ minNeg = []) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < I.dualReducedProfit cStar uStar vStar i),
      I.weight i) + (minPos.map I.weight).sum + (minNeg.map I.weight).sum ≤ I.capacity := by
  let d := fun i ↦ I.dualReducedProfit cStar uStar vStar i
  have hpos_nd : (minPos ++ remPos).Nodup :=
    hpos_perm.nodup_iff.mpr ((List.nodup_finRange n).filter _)
  have hneg_nd : (minNeg ++ remNeg).Nodup :=
    hneg_perm.nodup_iff.mpr ((List.nodup_finRange n).filter _)
  have hpos_mem : ∀ i : Fin n, i ∈ minPos ++ remPos ↔ d i = 0 ∧ I.color i = cStar := by
    intro i; simp [hpos_perm.mem_iff, d]
  have hneg_mem : ∀ i : Fin n, i ∈ minNeg ++ remNeg ↔ d i = 0 ∧ I.color i ≠ cStar := by
    intro i; simp [hneg_perm.mem_iff, d]
  have hu1 : ∃ δ₀ : ℚ, 0 < δ₀ ∧ ∀ δ : ℚ, 0 < δ → δ < δ₀ → 0 ≤ uStar + δ * 1 :=
    ⟨1, one_pos, fun δ hd _ ↦ by linarith⟩
  rcases hmin_disj with hpos_mt | hneg_mt
  · subst hpos_mt
    simp only [List.map_nil, List.sum_nil, add_zero, List.length_nil, Nat.cast_zero] at hs_bal ⊢
    cases minNeg with
    | nil =>
      simp only [List.length_nil, Nat.cast_zero, sub_zero] at hs_bal
      have hpert := I.dualObj2D_pert cStar 1 0 hmin hu1
      simp only [mul_one, mul_zero, add_zero] at hpert
      have hsum0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ d i = 0),
          max 0 (-(I.weight i : ℚ)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ max_eq_left
          (by exact_mod_cast le_of_lt (neg_lt_zero.mpr (I.weight_pos i)))
      change 0 ≤ (I.capacity : ℚ) - (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i),
          (I.weight i : ℚ)) + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ d i = 0),
          max 0 (-(I.weight i : ℚ)) at hpert
      rw [hsum0, add_zero] at hpert
      simp only [List.map_nil, List.sum_nil, add_zero]
      exact_mod_cast (by linarith : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i),
        (I.weight i : ℚ)) ≤ (I.capacity : ℚ))
    | cons a₀ minNeg' =>
      set wStar : ℤ := ((a₀ :: minNeg').map I.weight).foldl max 0
      have hw_le_star : ∀ a ∈ a₀ :: minNeg', I.weight a ≤ wStar := fun a ha ↦
        foldl_max_ge_of_mem 0 ((a₀ :: minNeg').map I.weight) (List.mem_map_of_mem ha)
      have hstar_le_rem : ∀ b ∈ remNeg, wStar ≤ I.weight b := fun b hb ↦ by
        refine foldl_max_le (I.weight b) 0 ((a₀ :: minNeg').map I.weight)
          (le_of_lt (I.weight_pos b)) fun x hx ↦ ?_
        obtain ⟨a, ha, ha_eq⟩ := List.mem_map.mp hx
        rw [← ha_eq]; exact hneg_ord a ha b hb
      have hpert := I.dualObj2D_pert cStar 1 (wStar : ℚ) hmin hu1
      have hsumT : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ d i = 0),
          max 0 (-((I.weight i : ℚ) * 1 + I.dualSlackSign cStar i * (wStar : ℚ)))) =
          ((a₀ :: minNeg').length : ℚ) * (wStar : ℚ) -
            (((a₀ :: minNeg').map I.weight).sum : ℚ) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun i : Fin n ↦ d i = 0)
          (fun i : Fin n ↦ ¬ I.color i = cStar)]
        have hpos_zero : ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ d i = 0).filter
            (fun i : Fin n ↦ ¬ ¬ I.color i = cStar),
            max 0 (-((I.weight i : ℚ) * 1 + I.dualSlackSign cStar i * (wStar : ℚ))) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
            have hwpos := I.weight_pos i
            have hwstar_pos : 0 < wStar := lt_of_lt_of_le (I.weight_pos a₀)
              (hw_le_star a₀ List.mem_cons_self)
            simp only [dualSlackSign, hi.2, ↓reduceIte, mul_one, one_mul]
            exact max_eq_left (by exact_mod_cast (by omega : -(I.weight i + wStar) ≤ 0))
        have hf_neg : (Finset.univ.filter fun i : Fin n ↦ d i = 0).filter
            (fun i : Fin n ↦ ¬ I.color i = cStar) = ((a₀ :: minNeg') ++ remNeg).toFinset := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, hneg_mem]
        rw [hpos_zero, add_zero, hf_neg, List.toFinset_append, Finset.sum_union]
        · have hrem0 : ∑ i ∈ remNeg.toFinset,
              max 0 (-((I.weight i : ℚ) * 1 + I.dualSlackSign cStar i * (wStar : ℚ))) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have him := List.mem_toFinset.mp hi
              have hic := (hneg_mem i).mp (List.mem_append_right _ him) |>.2
              simp only [dualSlackSign, hic, ↓reduceIte, mul_one, neg_one_mul]
              have hle : (wStar : ℚ) ≤ (I.weight i : ℚ) := by exact_mod_cast hstar_le_rem i him
              exact max_eq_left (by linarith)
          have hmin_eq : ∑ i ∈ (a₀ :: minNeg').toFinset,
              max 0 (-((I.weight i : ℚ) * 1 + I.dualSlackSign cStar i * (wStar : ℚ))) =
              ((a₀ :: minNeg').length : ℚ) * (wStar : ℚ) -
                (((a₀ :: minNeg').map I.weight).sum : ℚ) := by
            have hnd1 := (List.nodup_append.mp hneg_nd).1
            calc ∑ i ∈ (a₀ :: minNeg').toFinset,
                  max 0 (-((I.weight i : ℚ) * 1 + I.dualSlackSign cStar i * (wStar : ℚ)))
                = ∑ i ∈ (a₀ :: minNeg').toFinset, ((wStar : ℚ) - (I.weight i : ℚ)) :=
                  Finset.sum_congr rfl fun i hi ↦ by
                    have him := List.mem_toFinset.mp hi
                    have hic := (hneg_mem i).mp (List.mem_append_left _ him) |>.2
                    simp only [dualSlackSign, hic, ↓reduceIte, mul_one, neg_one_mul]
                    have hle : (I.weight i : ℚ) ≤ (wStar : ℚ) := by
                      exact_mod_cast hw_le_star i him
                    rw [max_eq_right (by linarith)]; ring
              _ = ((a₀ :: minNeg').map (fun i ↦ (wStar : ℚ) - (I.weight i : ℚ))).sum := by
                  rw [List.sum_toFinset _ hnd1]
              _ = ((a₀ :: minNeg').length : ℚ) * (wStar : ℚ) -
                    (((a₀ :: minNeg').map I.weight).sum : ℚ) := by
                  clear hnd1
                  induction (a₀ :: minNeg') with
                  | nil => simp
                  | cons x xs ih => simp [ih]; ring
          rw [hrem0, add_zero, hmin_eq]
        · rw [Finset.disjoint_left]; intro i hi1 hi2
          exact (List.nodup_append.mp hneg_nd).2.2 i (List.mem_toFinset.mp hi1)
            i (List.mem_toFinset.mp hi2) rfl
      have hsP_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i),
          ((I.weight i : ℚ) * 1 + I.dualSlackSign cStar i * (wStar : ℚ)) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i), (I.weight i : ℚ)) +
            (wStar : ℚ) * (1 + ((a₀ :: minNeg').length : ℚ)) := by
        have hs1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i),
            I.dualSlackSign cStar i) = 1 + ((a₀ :: minNeg').length : ℚ) := by
          have : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i),
              I.dualSlackSign cStar i) =
              ((∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i),
                (if I.color i = cStar then (1 : ℤ) else -1) : ℤ) : ℚ) := by
            simp [dualSlackSign]
          rw [this]; exact_mod_cast (by dsimp only [d] at hs_bal ⊢; linarith [hs_bal] :
            (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i),
              (if I.color i = cStar then (1 : ℤ) else -1)) =
            1 + ((a₀ :: minNeg').length : ℤ))
        simp only [mul_one, Finset.sum_add_distrib, ← Finset.sum_mul, hs1]
        ring
      change 0 ≤ (I.capacity : ℚ) * 1 + (wStar : ℚ) - _ + _ at hpert
      rw [hsP_eq, hsumT] at hpert
      have hle_q : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i), (I.weight i : ℚ)) +
          (((a₀ :: minNeg').map I.weight).sum : ℚ) ≤ (I.capacity : ℚ) := by linarith
      exact_mod_cast hle_q
  · subst hneg_mt
    simp only [List.map_nil, List.sum_nil, add_zero, List.length_nil, Nat.cast_zero,
      sub_zero] at hs_bal ⊢
    cases minPos with
    | nil =>
      simp only [List.length_nil, Nat.cast_zero, add_zero, List.map_nil, List.sum_nil]
        at hs_bal ⊢
      have hpert := I.dualObj2D_pert cStar 1 0 hmin hu1
      simp only [mul_one, mul_zero, add_zero] at hpert
      have hsum0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ d i = 0),
          max 0 (-(I.weight i : ℚ)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦
          max_eq_left (by exact_mod_cast le_of_lt (neg_lt_zero.mpr (I.weight_pos i)))
      change 0 ≤ (I.capacity : ℚ) - (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i),
          (I.weight i : ℚ)) + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ d i = 0),
          max 0 (-(I.weight i : ℚ)) at hpert
      rw [hsum0, add_zero] at hpert
      exact_mod_cast (by linarith : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i),
        (I.weight i : ℚ)) ≤ (I.capacity : ℚ))
    | cons a₀ minPos' =>
      set wStar : ℤ := ((a₀ :: minPos').map I.weight).foldl max 0
      have hw_le_star : ∀ a ∈ a₀ :: minPos', I.weight a ≤ wStar := fun a ha ↦
        foldl_max_ge_of_mem 0 ((a₀ :: minPos').map I.weight) (List.mem_map_of_mem ha)
      have hstar_le_rem : ∀ b ∈ remPos, wStar ≤ I.weight b := fun b hb ↦ by
        refine foldl_max_le (I.weight b) 0 ((a₀ :: minPos').map I.weight)
          (le_of_lt (I.weight_pos b)) fun x hx ↦ ?_
        obtain ⟨a, ha, ha_eq⟩ := List.mem_map.mp hx
        rw [← ha_eq]; exact hpos_ord a ha b hb
      have hpert := I.dualObj2D_pert cStar 1 (-(wStar : ℚ)) hmin hu1
      have hsumT : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ d i = 0),
          max 0 (-((I.weight i : ℚ) * 1 + I.dualSlackSign cStar i * (-(wStar : ℚ))))) =
          ((a₀ :: minPos').length : ℚ) * (wStar : ℚ) -
            (((a₀ :: minPos').map I.weight).sum : ℚ) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun i : Fin n ↦ d i = 0)
          (fun i : Fin n ↦ I.color i = cStar)]
        have hneg_zero : ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ d i = 0).filter
            (fun i : Fin n ↦ ¬ I.color i = cStar),
            max 0 (-((I.weight i : ℚ) * 1 + I.dualSlackSign cStar i * (-(wStar : ℚ)))) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have hwpos := I.weight_pos i
            have hwstar_pos : 0 < wStar := lt_of_lt_of_le (I.weight_pos a₀)
              (hw_le_star a₀ List.mem_cons_self)
            simp only [dualSlackSign, hi.2, ↓reduceIte, mul_one, mul_neg, neg_one_mul, neg_neg]
            exact max_eq_left (by exact_mod_cast (by omega : -(I.weight i + wStar) ≤ 0))
        have hf_pos : (Finset.univ.filter fun i : Fin n ↦ d i = 0).filter
            (fun i : Fin n ↦ I.color i = cStar) = ((a₀ :: minPos') ++ remPos).toFinset := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, hpos_mem]
        rw [hneg_zero, add_zero, hf_pos, List.toFinset_append, Finset.sum_union]
        · have hrem0 : ∑ i ∈ remPos.toFinset,
              max 0 (-((I.weight i : ℚ) * 1 + I.dualSlackSign cStar i * (-(wStar : ℚ)))) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have him := List.mem_toFinset.mp hi
              have hic := (hpos_mem i).mp (List.mem_append_right _ him) |>.2
              simp only [dualSlackSign, hic, ↓reduceIte, mul_one, mul_neg]
              have hle : (wStar : ℚ) ≤ (I.weight i : ℚ) := by exact_mod_cast hstar_le_rem i him
              exact max_eq_left (by linarith)
          have hmin_eq : ∑ i ∈ (a₀ :: minPos').toFinset,
              max 0 (-((I.weight i : ℚ) * 1 + I.dualSlackSign cStar i * (-(wStar : ℚ)))) =
              ((a₀ :: minPos').length : ℚ) * (wStar : ℚ) -
                (((a₀ :: minPos').map I.weight).sum : ℚ) := by
            have hnd1 := (List.nodup_append.mp hpos_nd).1
            calc ∑ i ∈ (a₀ :: minPos').toFinset,
                  max 0 (-((I.weight i : ℚ) * 1 + I.dualSlackSign cStar i * (-(wStar : ℚ))))
                = ∑ i ∈ (a₀ :: minPos').toFinset, ((wStar : ℚ) - (I.weight i : ℚ)) :=
                  Finset.sum_congr rfl fun i hi ↦ by
                    have him := List.mem_toFinset.mp hi
                    have hic := (hpos_mem i).mp (List.mem_append_left _ him) |>.2
                    simp only [dualSlackSign, hic, ↓reduceIte, mul_one, mul_neg]
                    have hle : (I.weight i : ℚ) ≤ (wStar : ℚ) := by
                      exact_mod_cast hw_le_star i him
                    rw [max_eq_right (by linarith)]; ring
              _ = ((a₀ :: minPos').map (fun i ↦ (wStar : ℚ) - (I.weight i : ℚ))).sum := by
                  rw [List.sum_toFinset _ hnd1]
              _ = ((a₀ :: minPos').length : ℚ) * (wStar : ℚ) -
                    (((a₀ :: minPos').map I.weight).sum : ℚ) := by
                  clear hnd1
                  induction (a₀ :: minPos') with
                  | nil => simp
                  | cons x xs ih => simp [ih]; ring
          rw [hrem0, add_zero, hmin_eq]
        · rw [Finset.disjoint_left]; intro i hi1 hi2
          exact (List.nodup_append.mp hpos_nd).2.2 i (List.mem_toFinset.mp hi1)
            i (List.mem_toFinset.mp hi2) rfl
      have hsP_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i),
          ((I.weight i : ℚ) * 1 + I.dualSlackSign cStar i * (-(wStar : ℚ))) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i), (I.weight i : ℚ)) -
            (wStar : ℚ) * (1 - ((a₀ :: minPos').length : ℚ)) := by
        have hs1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i),
            I.dualSlackSign cStar i) = 1 - ((a₀ :: minPos').length : ℚ) := by
          have : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i),
              I.dualSlackSign cStar i) =
              ((∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i),
                (if I.color i = cStar then (1 : ℤ) else -1) : ℤ) : ℚ) := by
            simp [dualSlackSign]
          rw [this]; exact_mod_cast (by dsimp only [d] at hs_bal ⊢; linarith [hs_bal] :
            (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i),
              (if I.color i = cStar then (1 : ℤ) else -1)) =
            1 - ((a₀ :: minPos').length : ℤ))
        simp_rw [mul_one, mul_neg, ← sub_eq_add_neg]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hs1]
        ring
      change 0 ≤ (I.capacity : ℚ) * 1 + (-(wStar : ℚ)) - _ + _ at hpert
      rw [hsP_eq, hsumT] at hpert
      have hle_q : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i), (I.weight i : ℚ)) +
          (((a₀ :: minPos').map I.weight).sum : ℚ) ≤ (I.capacity : ℚ) := by linarith
      exact_mod_cast hle_q

private lemma list_sum_map_add_const {n m : ℕ} (I : ColoredKnapsack n m) (w : ℤ) :
    ∀ l : List (Fin n),
      (l.map (fun i ↦ (I.weight i : ℚ) + (w : ℚ))).sum =
        ((l.map I.weight).sum : ℚ) + (w : ℚ) * (l.length : ℚ)
  | [] => by simp
  | x :: xs => by simp [list_sum_map_add_const I w xs]; ring

private lemma list_sum_map_sub_const {n m : ℕ} (I : ColoredKnapsack n m) (w : ℤ) :
    ∀ l : List (Fin n),
      (l.map (fun i ↦ (I.weight i : ℚ) - (w : ℚ))).sum =
        ((l.map I.weight).sum : ℚ) - (w : ℚ) * (l.length : ℚ)
  | [] => by simp
  | x :: xs => by simp [list_sum_map_sub_const I w xs]; ring

private lemma le_foldl_min (a init : ℤ) (l : List ℤ)
    (hinit : a ≤ init) (hl : ∀ x ∈ l, a ≤ x) : a ≤ l.foldl min init := by
  induction l generalizing init with
  | nil => exact hinit
  | cons y ys ih =>
      exact ih (min init y) (le_min hinit (hl y List.mem_cons_self))
        (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))

private lemma foldl_min_le_of_mem (init : ℤ) (l : List ℤ) {a : ℤ} (ha : a ∈ l) :
    l.foldl min init ≤ a := by
  induction l generalizing init with
  | nil => simp at ha
  | cons y ys ih =>
      simp only [List.mem_cons] at ha
      rcases ha with rfl | hy
      · have hstep : ∀ (z : ℤ) (zs : List ℤ), zs.foldl min z ≤ z := by
          intro z zs
          induction zs generalizing z with
          | nil => exact le_rfl
          | cons w ws ihw => exact le_trans (ihw (min z w)) (min_le_left z w)
        exact le_trans (hstep (min init a) ys) (min_le_right _ _)
      · exact ih (min init y) hy

theorem dual_maxSol_cap_le_of_uStar_pos {n m : ℕ} (I : ColoredKnapsack n m) (cStar : Fin m)
    {uStar vStar : ℚ} (hu_pos : 0 < uStar)
    (hmin : ∀ u v : ℚ, 0 ≤ u → I.dualObj2D cStar uStar vStar ≤ I.dualObj2D cStar u v)
    (maxPos maxNeg leftPos leftNeg : List (Fin n))
    (hpos_perm : (leftPos ++ maxPos).Perm
      ((List.finRange n).filter fun i ↦
        decide (I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i = cStar)))
    (hneg_perm : (leftNeg ++ maxNeg).Perm
      ((List.finRange n).filter fun i ↦
        decide (I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i ≠ cStar)))
    (hpos_ord : ∀ a ∈ leftPos, ∀ b ∈ maxPos, I.weight a ≤ I.weight b)
    (hneg_ord : ∀ a ∈ leftNeg, ∀ b ∈ maxNeg, I.weight a ≤ I.weight b)
    (hs_bal : (∑ i ∈ Finset.univ.filter
        (fun i : Fin n ↦ 0 < I.dualReducedProfit cStar uStar vStar i),
        (if I.color i = cStar then (1 : ℤ) else -1)) +
      (maxPos.length : ℤ) - (maxNeg.length : ℤ) = 1)
    (hfull : leftPos = [] ∨ leftNeg = []) :
    I.capacity ≤
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < I.dualReducedProfit cStar uStar vStar i),
        I.weight i) + (maxPos.map I.weight).sum + (maxNeg.map I.weight).sum := by
  let d := fun i ↦ I.dualReducedProfit cStar uStar vStar i
  have hpos_nd : (leftPos ++ maxPos).Nodup :=
    hpos_perm.nodup_iff.mpr ((List.nodup_finRange n).filter _)
  have hneg_nd : (leftNeg ++ maxNeg).Nodup :=
    hneg_perm.nodup_iff.mpr ((List.nodup_finRange n).filter _)
  have hpos_mem : ∀ i : Fin n, i ∈ leftPos ++ maxPos ↔ d i = 0 ∧ I.color i = cStar := by
    intro i; simp [hpos_perm.mem_iff, d]
  have hneg_mem : ∀ i : Fin n, i ∈ leftNeg ++ maxNeg ↔ d i = 0 ∧ I.color i ≠ cStar := by
    intro i; simp [hneg_perm.mem_iff, d]
  have hum : ∃ δ₀ : ℚ, 0 < δ₀ ∧ ∀ δ : ℚ, 0 < δ → δ < δ₀ → 0 ≤ uStar + δ * (-1) :=
    ⟨uStar, hu_pos, fun _ _ hlt ↦ by linarith⟩
  let M : ℤ := (∑ i : Fin n, I.weight i) + 1
  have hM_nonneg : 0 ≤ M := by
    have : 0 ≤ ∑ i : Fin n, I.weight i := Finset.sum_nonneg fun i _ ↦ le_of_lt (I.weight_pos i)
    omega
  rcases hfull with hpos_mt | hneg_mt
  · subst hpos_mt
    let wStar : ℤ := (maxNeg.map I.weight).foldl min M
    have hstar_nonneg : 0 ≤ wStar := by
      refine le_foldl_min 0 M (maxNeg.map I.weight) hM_nonneg fun x hx ↦ ?_
      obtain ⟨a, _, ha⟩ := List.mem_map.mp hx
      rw [← ha]; exact le_of_lt (I.weight_pos a)
    have hmax_ge : ∀ b ∈ maxNeg, wStar ≤ I.weight b := fun b hb ↦
      foldl_min_le_of_mem M (maxNeg.map I.weight) (List.mem_map_of_mem hb)
    have hleft_le : ∀ a ∈ leftNeg, I.weight a ≤ wStar := fun a ha ↦ by
      refine le_foldl_min (I.weight a) M (maxNeg.map I.weight) ?_ fun x hx ↦ ?_
      · have ha_le : I.weight a ≤ ∑ i : Fin n, I.weight i :=
          Finset.single_le_sum (fun i _ ↦ le_of_lt (I.weight_pos i)) (Finset.mem_univ a)
        omega
      · obtain ⟨b, hb, hb_eq⟩ := List.mem_map.mp hx
        rw [← hb_eq]; exact hneg_ord a ha b hb
    have hpert := I.dualObj2D_pert cStar (-1) (-(wStar : ℚ)) hmin hum
    have hsumT : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ d i = 0),
        max 0 (-((I.weight i : ℚ) * (-1) + I.dualSlackSign cStar i * (-(wStar : ℚ))))) =
        ((maxPos.map I.weight).sum : ℚ) + (wStar : ℚ) * (maxPos.length : ℚ) +
          ((maxNeg.map I.weight).sum : ℚ) - (wStar : ℚ) * (maxNeg.length : ℚ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun i : Fin n ↦ d i = 0)
        (fun i : Fin n ↦ I.color i = cStar)]
      have hpos_sum : ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ d i = 0).filter
          (fun i : Fin n ↦ I.color i = cStar),
          max 0 (-((I.weight i : ℚ) * (-1) + I.dualSlackSign cStar i * (-(wStar : ℚ)))) =
          ((maxPos.map I.weight).sum : ℚ) + (wStar : ℚ) * (maxPos.length : ℚ) := by
        have hf : (Finset.univ.filter fun i : Fin n ↦ d i = 0).filter
            (fun i : Fin n ↦ I.color i = cStar) = maxPos.toFinset := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
          simpa using (hpos_mem i).symm
        have hnd := hpos_nd; simp only [List.nil_append] at hnd
        rw [hf]
        calc ∑ i ∈ maxPos.toFinset,
              max 0 (-((I.weight i : ℚ) * (-1) + I.dualSlackSign cStar i * (-(wStar : ℚ))))
            = ∑ i ∈ maxPos.toFinset, ((I.weight i : ℚ) + (wStar : ℚ)) :=
              Finset.sum_congr rfl fun i hi ↦ by
                have him := List.mem_toFinset.mp hi
                have hic := (hpos_mem i).mp (by simpa using him) |>.2
                simp only [dualSlackSign, hic, ↓reduceIte, mul_neg, mul_one, one_mul]
                have hwi : (0 : ℚ) ≤ (I.weight i : ℚ) :=
                  by exact_mod_cast le_of_lt (I.weight_pos i)
                have hws : (0 : ℚ) ≤ (wStar : ℚ) := by exact_mod_cast hstar_nonneg
                rw [max_eq_right (by linarith)]; ring
          _ = (maxPos.map (fun i ↦ (I.weight i : ℚ) + (wStar : ℚ))).sum := by
              rw [List.sum_toFinset _ hnd]
          _ = ((maxPos.map I.weight).sum : ℚ) + (wStar : ℚ) * (maxPos.length : ℚ) :=
              I.list_sum_map_add_const wStar maxPos
      have hneg_sum : ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ d i = 0).filter
          (fun i : Fin n ↦ ¬ I.color i = cStar),
          max 0 (-((I.weight i : ℚ) * (-1) + I.dualSlackSign cStar i * (-(wStar : ℚ)))) =
          ((maxNeg.map I.weight).sum : ℚ) - (wStar : ℚ) * (maxNeg.length : ℚ) := by
        have hf : (Finset.univ.filter fun i : Fin n ↦ d i = 0).filter
            (fun i : Fin n ↦ ¬ I.color i = cStar) = (leftNeg ++ maxNeg).toFinset := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, hneg_mem]
        rw [hf, List.toFinset_append, Finset.sum_union]
        · have hl0 : ∑ i ∈ leftNeg.toFinset,
              max 0 (-((I.weight i : ℚ) * (-1) + I.dualSlackSign cStar i * (-(wStar : ℚ)))) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have him := List.mem_toFinset.mp hi
              have hic := (hneg_mem i).mp (List.mem_append_left _ him) |>.2
              simp only [dualSlackSign, hic, ↓reduceIte, mul_neg, mul_one, neg_one_mul]
              have hle : (I.weight i : ℚ) ≤ (wStar : ℚ) := by exact_mod_cast hleft_le i him
              exact max_eq_left (by linarith)
          have hm_eq : ∑ i ∈ maxNeg.toFinset,
              max 0 (-((I.weight i : ℚ) * (-1) + I.dualSlackSign cStar i * (-(wStar : ℚ)))) =
              ((maxNeg.map I.weight).sum : ℚ) - (wStar : ℚ) * (maxNeg.length : ℚ) := by
            have hnd := (List.nodup_append.mp hneg_nd).2.1
            calc ∑ i ∈ maxNeg.toFinset,
                  max 0 (-((I.weight i : ℚ) * (-1) + I.dualSlackSign cStar i * (-(wStar : ℚ))))
                = ∑ i ∈ maxNeg.toFinset, ((I.weight i : ℚ) - (wStar : ℚ)) :=
                  Finset.sum_congr rfl fun i hi ↦ by
                    have him := List.mem_toFinset.mp hi
                    have hic := (hneg_mem i).mp (List.mem_append_right _ him) |>.2
                    simp only [dualSlackSign, hic, ↓reduceIte, mul_neg, mul_one, neg_one_mul]
                    have hle : (wStar : ℚ) ≤ (I.weight i : ℚ) := by exact_mod_cast hmax_ge i him
                    rw [max_eq_right (by linarith)]; ring
              _ = (maxNeg.map (fun i ↦ (I.weight i : ℚ) - (wStar : ℚ))).sum := by
                  rw [List.sum_toFinset _ hnd]
              _ = ((maxNeg.map I.weight).sum : ℚ) - (wStar : ℚ) * (maxNeg.length : ℚ) :=
                  I.list_sum_map_sub_const wStar maxNeg
          rw [hl0, zero_add, hm_eq]
        · rw [Finset.disjoint_left]; intro i hi1 hi2
          exact (List.nodup_append.mp hneg_nd).2.2 i (List.mem_toFinset.mp hi1)
            i (List.mem_toFinset.mp hi2) rfl
      rw [hpos_sum, hneg_sum]; ring
    have hsP_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i),
        ((I.weight i : ℚ) * (-1) + I.dualSlackSign cStar i * (-(wStar : ℚ))) =
        -(∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i), (I.weight i : ℚ)) -
          (wStar : ℚ) * (1 - (maxPos.length : ℚ) + (maxNeg.length : ℚ)) := by
      have hs1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i),
          I.dualSlackSign cStar i) = 1 - (maxPos.length : ℚ) + (maxNeg.length : ℚ) := by
        have : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i),
            I.dualSlackSign cStar i) =
            ((∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i),
              (if I.color i = cStar then (1 : ℤ) else -1) : ℤ) : ℚ) := by
          simp [dualSlackSign]
        rw [this]; exact_mod_cast (by dsimp only [d] at hs_bal ⊢; linarith [hs_bal] :
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i),
            (if I.color i = cStar then (1 : ℤ) else -1)) =
          1 - (maxPos.length : ℤ) + (maxNeg.length : ℤ))
      simp only [mul_neg, mul_one, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_neg_distrib,
        hs1]
      ring
    change 0 ≤ (I.capacity : ℚ) * (-1) + (-(wStar : ℚ)) - _ + _ at hpert
    rw [hsP_eq, hsumT] at hpert
    exact_mod_cast (by linarith :
      (I.capacity : ℚ) ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i), (I.weight i : ℚ)) +
        ((maxPos.map I.weight).sum : ℚ) + ((maxNeg.map I.weight).sum : ℚ))
  · subst hneg_mt
    let wStar : ℤ := (maxPos.map I.weight).foldl min M
    have hstar_nonneg : 0 ≤ wStar := by
      refine le_foldl_min 0 M (maxPos.map I.weight) hM_nonneg fun x hx ↦ ?_
      obtain ⟨a, _, ha⟩ := List.mem_map.mp hx
      rw [← ha]; exact le_of_lt (I.weight_pos a)
    have hmax_ge : ∀ b ∈ maxPos, wStar ≤ I.weight b := fun b hb ↦
      foldl_min_le_of_mem M (maxPos.map I.weight) (List.mem_map_of_mem hb)
    have hleft_le : ∀ a ∈ leftPos, I.weight a ≤ wStar := fun a ha ↦ by
      refine le_foldl_min (I.weight a) M (maxPos.map I.weight) ?_ fun x hx ↦ ?_
      · have ha_le : I.weight a ≤ ∑ i : Fin n, I.weight i :=
          Finset.single_le_sum (fun i _ ↦ le_of_lt (I.weight_pos i)) (Finset.mem_univ a)
        omega
      · obtain ⟨b, hb, hb_eq⟩ := List.mem_map.mp hx
        rw [← hb_eq]; exact hpos_ord a ha b hb
    have hpert := I.dualObj2D_pert cStar (-1) (wStar : ℚ) hmin hum
    have hsumT : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ d i = 0),
        max 0 (-((I.weight i : ℚ) * (-1) + I.dualSlackSign cStar i * (wStar : ℚ)))) =
        ((maxNeg.map I.weight).sum : ℚ) + (wStar : ℚ) * (maxNeg.length : ℚ) +
          ((maxPos.map I.weight).sum : ℚ) - (wStar : ℚ) * (maxPos.length : ℚ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun i : Fin n ↦ d i = 0)
        (fun i : Fin n ↦ ¬ I.color i = cStar)]
      have hneg_sum : ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ d i = 0).filter
          (fun i : Fin n ↦ ¬ I.color i = cStar),
          max 0 (-((I.weight i : ℚ) * (-1) + I.dualSlackSign cStar i * (wStar : ℚ))) =
          ((maxNeg.map I.weight).sum : ℚ) + (wStar : ℚ) * (maxNeg.length : ℚ) := by
        have hf : (Finset.univ.filter fun i : Fin n ↦ d i = 0).filter
            (fun i : Fin n ↦ ¬ I.color i = cStar) = maxNeg.toFinset := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
          simpa using (hneg_mem i).symm
        have hnd := hneg_nd; simp only [List.nil_append] at hnd
        rw [hf]
        calc ∑ i ∈ maxNeg.toFinset,
              max 0 (-((I.weight i : ℚ) * (-1) + I.dualSlackSign cStar i * (wStar : ℚ)))
            = ∑ i ∈ maxNeg.toFinset, ((I.weight i : ℚ) + (wStar : ℚ)) :=
              Finset.sum_congr rfl fun i hi ↦ by
                have him := List.mem_toFinset.mp hi
                have hic := (hneg_mem i).mp (by simpa using him) |>.2
                simp only [dualSlackSign, hic, ↓reduceIte, mul_neg, mul_one, neg_one_mul]
                have hwi : (0 : ℚ) ≤ (I.weight i : ℚ) := by exact_mod_cast le_of_lt (I.weight_pos i)
                have hws : (0 : ℚ) ≤ (wStar : ℚ) := by exact_mod_cast hstar_nonneg
                rw [max_eq_right (by linarith)]; ring
          _ = (maxNeg.map (fun i ↦ (I.weight i : ℚ) + (wStar : ℚ))).sum := by
              rw [List.sum_toFinset _ hnd]
          _ = ((maxNeg.map I.weight).sum : ℚ) + (wStar : ℚ) * (maxNeg.length : ℚ) :=
              I.list_sum_map_add_const wStar maxNeg
      have hpos_sum : ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ d i = 0).filter
          (fun i : Fin n ↦ ¬ ¬ I.color i = cStar),
          max 0 (-((I.weight i : ℚ) * (-1) + I.dualSlackSign cStar i * (wStar : ℚ))) =
          ((maxPos.map I.weight).sum : ℚ) - (wStar : ℚ) * (maxPos.length : ℚ) := by
        have hf : (Finset.univ.filter fun i : Fin n ↦ d i = 0).filter
            (fun i : Fin n ↦ ¬ ¬ I.color i = cStar) = (leftPos ++ maxPos).toFinset := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not,
            List.mem_toFinset, hpos_mem]
        rw [hf, List.toFinset_append, Finset.sum_union]
        · have hl0 : ∑ i ∈ leftPos.toFinset,
              max 0 (-((I.weight i : ℚ) * (-1) + I.dualSlackSign cStar i * (wStar : ℚ))) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have him := List.mem_toFinset.mp hi
              have hic := (hpos_mem i).mp (List.mem_append_left _ him) |>.2
              simp only [dualSlackSign, hic, ↓reduceIte, mul_neg, mul_one, one_mul]
              have hle : (I.weight i : ℚ) ≤ (wStar : ℚ) := by exact_mod_cast hleft_le i him
              exact max_eq_left (by linarith)
          have hm_eq : ∑ i ∈ maxPos.toFinset,
              max 0 (-((I.weight i : ℚ) * (-1) + I.dualSlackSign cStar i * (wStar : ℚ))) =
              ((maxPos.map I.weight).sum : ℚ) - (wStar : ℚ) * (maxPos.length : ℚ) := by
            have hnd := (List.nodup_append.mp hpos_nd).2.1
            calc ∑ i ∈ maxPos.toFinset,
                  max 0 (-((I.weight i : ℚ) * (-1) + I.dualSlackSign cStar i * (wStar : ℚ)))
                = ∑ i ∈ maxPos.toFinset, ((I.weight i : ℚ) - (wStar : ℚ)) :=
                  Finset.sum_congr rfl fun i hi ↦ by
                    have him := List.mem_toFinset.mp hi
                    have hic := (hpos_mem i).mp (List.mem_append_right _ him) |>.2
                    simp only [dualSlackSign, hic, ↓reduceIte, mul_neg, mul_one, one_mul]
                    have hle : (wStar : ℚ) ≤ (I.weight i : ℚ) := by exact_mod_cast hmax_ge i him
                    rw [max_eq_right (by linarith)]; ring
              _ = (maxPos.map (fun i ↦ (I.weight i : ℚ) - (wStar : ℚ))).sum := by
                  rw [List.sum_toFinset _ hnd]
              _ = ((maxPos.map I.weight).sum : ℚ) - (wStar : ℚ) * (maxPos.length : ℚ) :=
                  I.list_sum_map_sub_const wStar maxPos
          rw [hl0, zero_add, hm_eq]
        · rw [Finset.disjoint_left]; intro i hi1 hi2
          exact (List.nodup_append.mp hpos_nd).2.2 i (List.mem_toFinset.mp hi1)
            i (List.mem_toFinset.mp hi2) rfl
      rw [hneg_sum, hpos_sum]; ring
    have hsP_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i),
        ((I.weight i : ℚ) * (-1) + I.dualSlackSign cStar i * (wStar : ℚ)) =
        -(∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i), (I.weight i : ℚ)) +
          (wStar : ℚ) * (1 - (maxPos.length : ℚ) + (maxNeg.length : ℚ)) := by
      have hs1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i),
          I.dualSlackSign cStar i) = 1 - (maxPos.length : ℚ) + (maxNeg.length : ℚ) := by
        have : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i),
            I.dualSlackSign cStar i) =
            ((∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i),
              (if I.color i = cStar then (1 : ℤ) else -1) : ℤ) : ℚ) := by
          simp [dualSlackSign]
        rw [this]; exact_mod_cast (by dsimp only [d] at hs_bal ⊢; linarith [hs_bal] :
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i),
            (if I.color i = cStar then (1 : ℤ) else -1)) =
          1 - (maxPos.length : ℤ) + (maxNeg.length : ℤ))
      simp only [mul_neg, mul_one, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.sum_neg_distrib, hs1]
      ring
    change 0 ≤ (I.capacity : ℚ) * (-1) + (wStar : ℚ) - _ + _ at hpert
    rw [hsP_eq, hsumT] at hpert
    exact_mod_cast (by linarith :
      (I.capacity : ℚ) ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < d i), (I.weight i : ℚ)) +
        ((maxPos.map I.weight).sum : ℚ) + ((maxNeg.map I.weight).sum : ℚ))


end ColoredKnapsack

end Papers.arxiv_2609_17713
