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

public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Papers.arxiv_2609_17713.Defs
public import Papers.arxiv_2609_17713.Structure
public import Papers.arxiv_2609_17713.LPApprox
public import Papers.arxiv_2609_17713.FirstDP
public import Papers.arxiv_2609_17713.FirstFPTAS
public import Papers.arxiv_2609_17713.FirstFPTASComplexity
public import Papers.arxiv_2609_17713.StepModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Executable Step-Counted Array Implementation of the First FPTAS (Algorithm 5.1)

This module provides a memoized, bottom-up `SizedArray`-backed step-counted implementation
`ColoredKnapsack.firstFPTASExec` of Algorithm 5.1 of Ciccarelli and Furini (`arXiv:2609.17713v1`),
covering color sorting, $O(n)$ color-block size precomputation, stage-by-stage DP array
allocation and forward push transitions with tight per-stage $a$-bounds, terminal scanning, and
$O(n)$ explicit history backtracking.

## Main declarations

- `ColoredKnapsack.firstFPTASCore`, `ColoredKnapsack.firstFPTASExec`: step-counted memoized
  bottom-up implementation of Algorithm 5.1.
- `ColoredKnapsack.firstFPTASExec_isFeasible`,
  `ColoredKnapsack.firstFPTASExec_approx_guarantee`,
  `ColoredKnapsack.firstFPTASExec_lpLowerBound_approx_guarantee`: feasibility and
  $(1 - \varepsilon)\mathrm{OPT}$ approximation guarantee matching Proposition 5.1.
- `ColoredKnapsack.firstFPTASExec_steps_le_nonneg`,
  `ColoredKnapsack.firstFPTASExec_steps_le_general`,
  `ColoredKnapsack.firstFPTASExec_work_nonneg_costIsBigO`,
  `ColoredKnapsack.firstFPTASExec_work_general_costIsBigO`: explicit $O(n^5 / \varepsilon)$ and
  $O(n^6 / \varepsilon)$ execution step bounds and `Cslib.CostIsBigO` bounds over actual execution
  steps matching Theorem 5.2.
-/

public section

namespace Papers.arxiv_2609_17713

open Finset

namespace ColoredKnapsack

variable {n m : ℕ} (I : ColoredKnapsack n m)

/-! ### Flat Array Indexing and Stage Tables -/

/-- Flat array index for `(t, d, a, r)` in a stage table of
`(n + 1) × (n + 1) × (aMax + 1) × width`. -/
@[expose] def firstIdx (n aMax width t d a r : ℕ) : ℕ :=
  (((t * (n + 1) + d) * (aMax + 1) + a) * width + r)

private lemma div_mod_pair_eq {a a' B r r' : ℕ} (hr : r < B) (hr' : r' < B)
    (h : a * B + r = a' * B + r') : a = a' ∧ r = r' := by
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le r) hr
  have h1 := congrArg (· % B) h
  have h2 := congrArg (· / B) h
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] at h1
  rw [Nat.mul_comm a B, Nat.mul_comm a' B, Nat.mul_add_div hB, Nat.mul_add_div hB,
    Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr', Nat.add_zero, Nat.add_zero] at h2
  exact ⟨h2, h1⟩

theorem firstIdx_lt {n aMax width t d a r : ℕ}
    (ht : t ≤ n) (hd : d ≤ n) (ha : a ≤ aMax) (hr : r < width) :
    firstIdx n aMax width t d a r < (n + 1) * (n + 1) * (aMax + 1) * width := by
  have ht' : t < n + 1 := Nat.lt_succ_of_le ht
  have hd' : d < n + 1 := Nat.lt_succ_of_le hd
  have ha' : a < aMax + 1 := Nat.lt_succ_of_le ha
  have h1 : t * (n + 1) + d < (n + 1) * (n + 1) := by nlinarith
  have h2 : (t * (n + 1) + d) * (aMax + 1) + a < (n + 1) * (n + 1) * (aMax + 1) := by
    nlinarith
  unfold firstIdx
  nlinarith

theorem firstIdx_inj {n aMax width t₁ d₁ a₁ r₁ t₂ d₂ a₂ r₂ : ℕ}
    (hd₁ : d₁ ≤ n) (hd₂ : d₂ ≤ n)
    (ha₁ : a₁ ≤ aMax) (ha₂ : a₂ ≤ aMax)
    (hr₁ : r₁ < width) (hr₂ : r₂ < width)
    (h : firstIdx n aMax width t₁ d₁ a₁ r₁ = firstIdx n aMax width t₂ d₂ a₂ r₂) :
    t₁ = t₂ ∧ d₁ = d₂ ∧ a₁ = a₂ ∧ r₁ = r₂ := by
  unfold firstIdx at h
  obtain ⟨h1, hr⟩ := div_mod_pair_eq hr₁ hr₂ h
  obtain ⟨h2, ha⟩ := div_mod_pair_eq (Nat.lt_succ_of_le ha₁) (Nat.lt_succ_of_le ha₂) h1
  obtain ⟨ht, hd⟩ := div_mod_pair_eq (Nat.lt_succ_of_le hd₁) (Nat.lt_succ_of_le hd₂) h2
  exact ⟨ht, hd, ha, hr⟩

/-- DP table at a single item stage, storing `(weight, backpointer)` entries where the
backpointer `(take, dPrev, aPrev)` records whether the stage item was packed and the predecessor
`(d, a)` indices. -/
structure FirstStage (n width : ℕ) where
  /-- Upper bound on the current-color counter `a` at this stage. -/
  aMax : ℕ
  /-- Backing array of size `(n + 1) * (n + 1) * (aMax + 1) * width`. -/
  table : SizedArray (WithTop ℤ × Option (Bool × ℕ × ℕ))
    ((n + 1) * (n + 1) * (aMax + 1) * width)

/-! ### Phase 1: Color Sorting into an Array -/

/-- Step-counted insertion of an item into `SizedArray α n`. -/
@[expose] def listToSizedArrayStep {α : Type*} (n : ℕ) (x : α)
    (st : ℕ × SizedArray α n) : Timed (ℕ × SizedArray α n) :=
  if h : st.1 < n then
    (st.2.writeSA st.1 h x).map fun arr ↦ (st.1 + 1, arr)
  else
    Timed.pure st

/-- Sort `Fin n` items by nondecreasing color index and materialize into a `SizedArray (Fin n) n`
in at most `n * (n + 1) + 3 * n + 1` elementary steps. -/
@[expose] def sortColorArrayTimed [NeZero n] : Timed (SizedArray (Fin n) n) :=
  (insertionSortTimed (fun i : Fin n ↦ (I.color i).val) (List.finRange n)).bind fun sorted ↦
    (SizedArray.mkTimed n ⟨0, NeZero.pos n⟩).bind fun init ↦
      (stepFoldl sorted 1 (listToSizedArrayStep n) (0, init)).map (·.2)

theorem sortColorArrayTimed_def [NeZero n] :
    I.sortColorArrayTimed =
      (insertionSortTimed (fun i : Fin n ↦ (I.color i).val) (List.finRange n)).bind
        fun sorted ↦
          (SizedArray.mkTimed n ⟨0, NeZero.pos n⟩).bind fun init ↦
            (stepFoldl sorted 1 (listToSizedArrayStep n) (0, init)).map (·.2) := rfl

private lemma listToSizedArray_aux {α : Type*} (n : ℕ) :
    ∀ (l seen : List α) (arr : SizedArray α n)
      (_hlen : seen.length + l.length = n),
      (∀ (k : ℕ) (hk : k < seen.length) (hkn : k < n), arr.get k hkn = seen[k]'hk) →
      (∀ (k : ℕ) (hk : k < n),
        (stepFoldl l 1 (listToSizedArrayStep n) (seen.length, arr)).val.2.get k hk =
          (seen ++ l)[k]'(by rw [List.length_append]; omega)) ∧
      (stepFoldl l 1 (listToSizedArrayStep n) (seen.length, arr)).steps ≤ 2 * l.length
  | [], seen, arr, hlen, hseen => by
      simp only [List.length_nil, Nat.add_zero] at hlen
      simp only [stepFoldl_nil, Timed.pure_val, Timed.pure_steps, List.append_nil, List.length_nil,
        Nat.mul_zero, le_refl, and_true]
      intro k hk
      exact hseen k (by rw [hlen]; exact hk) hk
  | x :: xs, seen, arr, hlen, hseen => by
      have hsl : seen.length < n := by simp only [List.length_cons] at hlen; omega
      let arr' := arr.set seen.length hsl x
      have hbody_val :
          (listToSizedArrayStep n x (seen.length, arr)).val = (seen.length + 1, arr') := by
        unfold listToSizedArrayStep
        simp only [hsl, ↓reduceDIte, Timed.map_val, SizedArray.writeSA_val, arr']
      have hbody_steps : (listToSizedArrayStep n x (seen.length, arr)).steps = 1 := by
        unfold listToSizedArrayStep
        simp only [hsl, ↓reduceDIte, Timed.map_steps, SizedArray.writeSA_steps]
      have hseen' : ∀ (k : ℕ) (hk : k < (seen ++ [x]).length) (hkn : k < n),
          arr'.get k hkn = (seen ++ [x])[k]'hk := by
        intro k hk hkn
        rw [List.length_append, List.length_singleton] at hk
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hk_lt | hk_eq
        · have hne : k ≠ seen.length := ne_of_lt hk_lt
          rw [SizedArray.get_set_ne arr hsl hkn hne, hseen k hk_lt hkn,
            List.getElem_append_left hk_lt]
        · subst hk_eq
          rw [SizedArray.get_set_self, List.getElem_append_right (le_refl _)]
          simp
      have hlen' : (seen ++ [x]).length + xs.length = n := by
        rw [List.length_append, List.length_singleton]
        simp only [List.length_cons] at hlen
        omega
      have ih := listToSizedArray_aux n xs (seen ++ [x]) arr' hlen' hseen'
      have hcongr : stepFoldl xs 1 (listToSizedArrayStep n) (seen.length + 1, arr') =
          stepFoldl xs 1 (listToSizedArrayStep n) ((seen ++ [x]).length, arr') := by
        rw [List.length_append, List.length_singleton]
      rw [stepFoldl_cons, Timed.tick_val, Timed.bind_val, hbody_val, hcongr]
      refine ⟨?_, ?_⟩
      · intro k hk
        simpa [List.append_assoc] using ih.1 k hk
      · simp only [Timed.tick_steps, Timed.bind_steps, hbody_val, hbody_steps,
          hcongr, List.length_cons]
        omega

theorem sortColorArrayTimed_spec [NeZero n] :
    ∃ σ : Fin n ≃ Fin n,
      (∀ k : Fin n, I.sortColorArrayTimed.val.get k.val k.isLt = σ k) ∧
      Monotone (I.permute σ).color ∧
      I.sortColorArrayTimed.steps ≤ n * (n + 1) + 3 * n + 1 := by
  let L := (insertionSortTimed (fun i : Fin n ↦ (I.color i).val) (List.finRange n)).val
  have hperm : L.Perm (List.finRange n) :=
    insertionSortTimed_perm (fun i : Fin n ↦ (I.color i).val) (List.finRange n)
  have hpair : L.Pairwise (fun a b ↦ (I.color a).val ≤ (I.color b).val) :=
    insertionSortTimed_pairwise (fun i : Fin n ↦ (I.color i).val) (List.finRange n)
  have hlen : L.length = n := by rw [hperm.length_eq, List.length_finRange]
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange n)
  let init : SizedArray (Fin n) n := (SizedArray.mkTimed n ⟨0, NeZero.pos n⟩).val
  have haux := listToSizedArray_aux n L [] init (by simpa using hlen) (fun _ hk _ ↦ by cases hk)
  have hget : ∀ k : Fin n,
      I.sortColorArrayTimed.val.get k.val k.isLt = L[k.val]'(by omega) := by
    intro k
    simpa [sortColorArrayTimed, init] using haux.1 k.val k.isLt
  let f : Fin n → Fin n := fun k ↦ I.sortColorArrayTimed.val.get k.val k.isLt
  have hinj : Function.Injective f := by
    intro a b hab
    have ha : L[a.val]'(by omega) = L[b.val]'(by omega) := by
      simpa [f, hget a, hget b] using hab
    have heq := (List.Nodup.getElem_inj_iff hnodup).mp ha
    exact Fin.ext heq
  have hbij : Function.Bijective f := (Finite.injective_iff_bijective).mp hinj
  let σ := Equiv.ofBijective f hbij
  refine ⟨σ, fun k ↦ rfl, ?_, ?_⟩
  · intro a b hab
    change (I.color (f a)).val ≤ (I.color (f b)).val
    simp only [f, hget a, hget b]
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_refl _
    · exact (List.pairwise_iff_getElem.mp hpair) a.val b.val (by omega) (by omega) hlt
  · have hsort_steps :=
      insertionSortTimed_steps_le (fun i : Fin n ↦ (I.color i).val) (List.finRange n)
    rw [List.length_finRange] at hsort_steps
    have hfold_steps : (stepFoldl L 1 (listToSizedArrayStep n) (0, init)).steps ≤ 2 * n := by
      simpa [hlen] using haux.2
    simp only [sortColorArrayTimed, Timed.bind_steps, Timed.map_steps, SizedArray.mkTimed_steps]
    change (insertionSortTimed (fun i : Fin n ↦ (I.color i).val) (List.finRange n)).steps +
        ((n + 1) + (stepFoldl L 1 (listToSizedArrayStep n) (0, init)).steps) ≤
      n * (n + 1) + 3 * n + 1
    omega

/-! ### Phase 2: $O(n)$ Color-Block Size Precomputation -/

/-- Left-to-right run-length scan step over sorted items `ord`. -/
@[expose] def prefLenStep (ord : SizedArray (Fin n) n) (i : ℕ)
    (st : ℕ × ℕ × SizedArray ℕ n) : Timed (ℕ × ℕ × SizedArray ℕ n) :=
  if hi : i < n then
    (ord.readSA i hi).bind fun item ↦
      let c := (I.color item).val
      let newLen := if i = 0 ∨ c ≠ st.1 then 1 else st.2.1 + 1
      ((st.2.2.writeSA i hi newLen).map fun arr' ↦ (c, newLen, arr')).tick 1
  else
    Timed.pure st

/-- Right-to-left block-size propagation scan step over sorted items `ord` and `prefLen`. -/
@[expose] def blockSizePropagateStep (ord : SizedArray (Fin n) n) (prefLen : SizedArray ℕ n)
    (k : ℕ) (st : ℕ × ℕ × SizedArray ℕ n) : Timed (ℕ × ℕ × SizedArray ℕ n) :=
  if hk : k < n then
    let i := n - 1 - k
    have hi : i < n := by omega
    (ord.readSA i hi).bind fun item ↦
      (prefLen.readSA i hi).bind fun pl ↦
        let c := (I.color item).val
        let newBlk := if k = 0 ∨ c ≠ st.1 then pl else st.2.1
        ((st.2.2.writeSA i hi newBlk).map fun arr' ↦ (c, newBlk, arr')).tick 1
  else
    Timed.pure st

/-- Precompute `blockSize[i] = |{j : color (ord[j]) = color (ord[i])}|` in $O(n)$ steps using two
linear passes over the color-sorted array `ord`, independent of the number of colors `m`. -/
@[expose] def computeBlockSizeTimed (ord : SizedArray (Fin n) n) : Timed (SizedArray ℕ n) :=
  (SizedArray.mkTimed n 0).bind fun initPref ↦
    (stepRange 0 n 1 (I.prefLenStep ord) (0, 0, initPref)).bind fun res1 ↦
      (SizedArray.mkTimed n 0).bind fun initBlk ↦
        (stepRange 0 n 1 (I.blockSizePropagateStep ord res1.2.2) (0, 0, initBlk)).map (·.2.2)

theorem computeBlockSizeTimed_spec {σ : Fin n ≃ Fin n}
    (ord : SizedArray (Fin n) n)
    (hord : ∀ k : Fin n, ord.get k.val k.isLt = σ k)
    (hmono : Monotone (I.permute σ).color) :
    (∀ (i : ℕ) (hi : i < n),
      (I.computeBlockSizeTimed ord).val.get i hi =
        (I.colorClass (I.color (ord.get i hi))).card) ∧
    (I.computeBlockSizeTimed ord).steps ≤ 11 * n + 2 := by
  have hcol_mono : ∀ {a b : ℕ} (ha : a < n) (hb : b < n), a ≤ b →
      (I.color (ord.get a ha)).val ≤ (I.color (ord.get b hb)).val := by
    intro a b ha hb hab
    rw [hord ⟨a, ha⟩, hord ⟨b, hb⟩]
    exact hmono (Fin.mk_le_mk.mpr hab)
  let prefCount (j : ℕ) (hj : j < n) : ℕ :=
    ((Finset.range (j + 1)).filter fun u ↦
      ∃ hu : u < n, I.color (ord.get u hu) = I.color (ord.get j hj)).card
  let P₁ : ℕ → ℕ × ℕ × SizedArray ℕ n → Prop := fun k st ↦
    (∀ (hk : 0 < k) (hk' : k - 1 < n),
      st.1 = (I.color (ord.get (k - 1) hk')).val ∧
      st.2.1 = prefCount (k - 1) hk') ∧
    ∀ (j : ℕ) (hj : j < k) (hjn : j < n), st.2.2.get j hjn = prefCount j hjn
  have hP₁0 : P₁ 0 (0, 0, (SizedArray.mkTimed n 0).val) :=
    ⟨fun hk _ ↦ by omega, fun j hj _ ↦ by omega⟩
  have hpass1 := stepRange_const_spec P₁ 1 3 (I.prefLenStep ord) n 0
    (0, 0, (SizedArray.mkTimed n 0).val) hP₁0
    fun j st _ hj ⟨hprev, hget⟩ ↦ by
      have hjn : j < n := by omega
      have hsteps : (I.prefLenStep ord j st).steps ≤ 3 := by
        unfold prefLenStep
        simp only [hjn, ↓reduceDIte, Timed.bind_steps, Timed.tick_steps, Timed.map_steps,
          SizedArray.readSA_steps, SizedArray.writeSA_steps]
        omega
      let c := (I.color (ord.get j hjn)).val
      let newLen := if j = 0 ∨ c ≠ st.1 then 1 else st.2.1 + 1
      have hval : (I.prefLenStep ord j st).val = (c, newLen, st.2.2.set j hjn newLen) := by
        unfold prefLenStep
        simp only [hjn, ↓reduceDIte, Timed.bind_val, Timed.tick_val, Timed.map_val,
          SizedArray.readSA_val, SizedArray.writeSA_val, c, newLen]
        rfl
      have hnewLen_eq : newLen = prefCount j hjn := by
        dsimp only [newLen, prefCount]
        have hfilt_ins :
            (Finset.range (j + 1)).filter
                (fun u ↦ ∃ hu : u < n, I.color (ord.get u hu) = I.color (ord.get j hjn)) =
              insert j ((Finset.range j).filter
                (fun u ↦ ∃ hu : u < n, I.color (ord.get u hu) = I.color (ord.get j hjn))) := by
          rw [Finset.range_add_one, Finset.filter_insert]
          split_ifs with h
          · rfl
          · exact absurd ⟨hjn, rfl⟩ h
        have hj_notmem :
            j ∉ (Finset.range j).filter
              (fun u ↦ ∃ hu : u < n, I.color (ord.get u hu) = I.color (ord.get j hjn)) := by
          simp
        rw [hfilt_ins, Finset.card_insert_of_notMem hj_notmem]
        by_cases hj0 : j = 0
        · subst hj0
          simp
        · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
          have hj1 : j - 1 < n := by omega
          obtain ⟨hst1, hst2⟩ := hprev hjpos hj1
          by_cases hc : c = st.1
          · have hj0_false : ¬ (j = 0 ∨ c ≠ st.1) := by simp [hj0, hc]
            simp only [hj0_false, ↓reduceIte, hst2]
            have hcol_eq : I.color (ord.get j hjn) = I.color (ord.get (j - 1) hj1) :=
              Fin.ext (by rw [← hst1]; exact hc)
            have hcard_eq :
                prefCount (j - 1) hj1 =
                  ((Finset.range j).filter fun u ↦
                    ∃ hu : u < n, I.color (ord.get u hu) = I.color (ord.get j hjn)).card := by
              dsimp only [prefCount]
              refine congrArg Finset.card (Finset.ext fun u ↦ ?_)
              simp only [Finset.mem_filter, Finset.mem_range, hcol_eq]
              constructor <;> rintro ⟨hu1, hu2⟩ <;> exact ⟨by omega, hu2⟩
            rw [hcard_eq]
          · have hj0_true : j = 0 ∨ c ≠ st.1 := Or.inr hc
            simp only [hj0_true, ↓reduceIte]
            have hle : st.1 ≤ c := by rw [hst1]; exact hcol_mono hj1 hjn (by omega)
            have hlt : st.1 < c := lt_of_le_of_ne hle (Ne.symm hc)
            have hempty : ((Finset.range j).filter fun u ↦
                ∃ hu : u < n, I.color (ord.get u hu) = I.color (ord.get j hjn)) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro u hu ⟨hun, hucol⟩
              have hu_le : u ≤ j - 1 := by
                have := Finset.mem_range.mp hu
                omega
              have hle_u : (I.color (ord.get u hun)).val ≤ st.1 := by
                rw [hst1]
                exact hcol_mono hun hj1 hu_le
              have heq_val : (I.color (ord.get u hun)).val = c := congrArg Fin.val hucol
              omega
            rw [hempty, Finset.card_empty]
      refine ⟨?_, hsteps⟩
      rw [hval]
      refine ⟨?_, ?_⟩
      · intro hk hk'
        have hjk : j + 1 - 1 = j := by omega
        simp only [hjk]
        exact ⟨rfl, hnewLen_eq⟩
      · intro j' hj' hj'n
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj') with hj'_lt | rfl
        · rw [SizedArray.get_set_ne _ hjn hj'n (ne_of_lt hj'_lt)]
          exact hget j' hj'_lt hj'n
        · rw [SizedArray.get_set_self]
          exact hnewLen_eq
  let prefArr := (stepRange 0 n 1 (I.prefLenStep ord) (0, 0, (SizedArray.mkTimed n 0).val)).val.2.2
  have hprefArr : ∀ (j : ℕ) (hjn : j < n), prefArr.get j hjn = prefCount j hjn := by
    intro j hjn
    exact hpass1.1.2 j (by omega) hjn
  let fullCount (j : ℕ) (hj : j < n) : ℕ :=
    ((Finset.range n).filter fun u ↦
      ∃ hu : u < n, I.color (ord.get u hu) = I.color (ord.get j hj)).card
  have hfull_eq_colorClass : ∀ (j : ℕ) (hj : j < n),
      fullCount j hj = (I.colorClass (I.color (ord.get j hj))).card := by
    intro j hj
    dsimp only [fullCount]
    refine Finset.card_bij (fun u hu ↦ ord.get u (Finset.mem_filter.mp hu).2.choose) ?_ ?_ ?_
    · intro u hu
      obtain ⟨_, hu_ex⟩ := Finset.mem_filter.mp hu
      rw [mem_colorClass_iff]
      exact hu_ex.choose_spec
    · intro u₁ hu₁ u₂ hu₂ heq
      obtain ⟨_, h1⟩ := Finset.mem_filter.mp hu₁
      obtain ⟨_, h2⟩ := Finset.mem_filter.mp hu₂
      rw [hord ⟨u₁, h1.choose⟩, hord ⟨u₂, h2.choose⟩] at heq
      have hfin := σ.injective heq
      exact congrArg Fin.val hfin
    · intro x hx
      rw [mem_colorClass_iff] at hx
      let k := σ.symm x
      refine ⟨k.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.isLt, ⟨k.isLt, ?_⟩⟩,
        ?_⟩
      · simpa [k, hord k] using hx
      · simp [k, hord k]
  let P₂ : ℕ → ℕ × ℕ × SizedArray ℕ n → Prop := fun s st ↦
    (∀ (hs : 0 < s) (hs' : n - s < n),
      st.1 = (I.color (ord.get (n - s) hs')).val ∧
      st.2.1 = fullCount (n - s) hs') ∧
    ∀ (j : ℕ) (hj1 : n - s ≤ j) (hjn : j < n), st.2.2.get j hjn = fullCount j hjn
  have hP₂0 : P₂ 0 (0, 0, (SizedArray.mkTimed n 0).val) :=
    ⟨fun hs _ ↦ by omega, fun j hj1 hjn ↦ by omega⟩
  have hpass2 := stepRange_const_spec P₂ 1 4 (I.blockSizePropagateStep ord prefArr) n 0
    (0, 0, (SizedArray.mkTimed n 0).val) hP₂0
    fun k st _ hk ⟨hnext, hget⟩ ↦ by
      have hkn : k < n := by omega
      let i := n - 1 - k
      have hin : i < n := by omega
      have hsteps : (I.blockSizePropagateStep ord prefArr k st).steps ≤ 4 := by
        unfold blockSizePropagateStep
        simp only [hkn, ↓reduceDIte, Timed.bind_steps, Timed.tick_steps, Timed.map_steps,
          SizedArray.readSA_steps, SizedArray.writeSA_steps]
        omega
      let c := (I.color (ord.get i hin)).val
      let pl := prefArr.get i hin
      let newBlk := if k = 0 ∨ c ≠ st.1 then pl else st.2.1
      have hval : (I.blockSizePropagateStep ord prefArr k st).val =
          (c, newBlk, st.2.2.set i hin newBlk) := by
        unfold blockSizePropagateStep
        simp only [hkn, ↓reduceDIte, Timed.bind_val, Timed.tick_val, Timed.map_val,
          SizedArray.readSA_val, SizedArray.writeSA_val, c, newBlk]
        rfl
      have hnewBlk_eq : newBlk = fullCount i hin := by
        dsimp only [newBlk]
        by_cases hk0 : k = 0
        · subst hk0
          have hi_eq : i + 1 = n := by omega
          simp only [true_or, ↓reduceIte, pl, hprefArr i hin]
          dsimp only [prefCount, fullCount]
          refine congrArg Finset.card (Finset.ext fun u ↦ ?_)
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor <;> rintro ⟨hu1, hu2⟩ <;> exact ⟨by omega, hu2⟩
        · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
          have hi1 : n - k < n := by omega
          have hi1_eq : n - k = i + 1 := by omega
          obtain ⟨hst1, hst2⟩ := hnext hkpos hi1
          by_cases hc : c = st.1
          · have hcond : ¬ (k = 0 ∨ c ≠ st.1) := by simp [hk0, hc]
            simp only [hcond, ↓reduceIte, hst2]
            have hcol_eq : I.color (ord.get (n - k) hi1) = I.color (ord.get i hin) := by
              apply Fin.ext
              rw [← hst1]
              exact hc.symm
            dsimp only [fullCount]
            refine congrArg Finset.card (Finset.filter_congr fun u _ ↦ ?_)
            simp only [hcol_eq]
          · simp only [hc, ne_eq, not_false_eq_true, or_true, ↓reduceIte, pl, hprefArr i hin]
            have hle : c ≤ st.1 := by
              rw [hst1]
              exact hcol_mono hin hi1 (by omega)
            have hlt : c < st.1 := lt_of_le_of_ne hle hc
            dsimp only [prefCount, fullCount]
            refine congrArg Finset.card (Finset.ext fun u ↦ ?_)
            simp only [Finset.mem_filter, Finset.mem_range]
            constructor
            · rintro ⟨hu_lt, hu_ex⟩
              exact ⟨by omega, hu_ex⟩
            · rintro ⟨hu_lt, hun, hu_eq⟩
              refine ⟨?_, hun, hu_eq⟩
              by_contra hu_ge
              have hu_ge' : n - k ≤ u := by omega
              have hle_u : st.1 ≤ (I.color (ord.get u hun)).val := by
                rw [hst1]
                exact hcol_mono hi1 hun hu_ge'
              have hu_val : (I.color (ord.get u hun)).val = c := congrArg Fin.val hu_eq
              omega
      refine ⟨?_, hsteps⟩
      rw [hval]
      refine ⟨?_, ?_⟩
      · intro hs hs'
        have hi_eq : n - (k + 1) = i := by omega
        simp only [hi_eq]
        exact ⟨rfl, hnewBlk_eq⟩
      · intro j hj1 hjn
        have hi_eq : n - (k + 1) = i := by omega
        rw [hi_eq] at hj1
        rcases eq_or_lt_of_le hj1 with rfl | hj_gt
        · rw [SizedArray.get_set_self]
          exact hnewBlk_eq
        · rw [SizedArray.get_set_ne _ hin hjn (ne_of_gt hj_gt)]
          exact hget j (by omega) hjn
  refine ⟨?_, ?_⟩
  · intro i hi
    have hb := hpass2.1.2 i (by omega) hi
    change _ = (I.colorClass (I.color (ord.get i hi))).card
    rw [← hfull_eq_colorClass i hi]
    simpa [computeBlockSizeTimed, prefArr] using hb
  · simp only [computeBlockSizeTimed, Timed.bind_steps, Timed.map_steps, SizedArray.mkTimed_steps]
    have hs1 := hpass1.2
    have hs2 := hpass2.2
    change (n + 1) +
        ((stepRange 0 n 1 (I.prefLenStep ord) (0, 0, (SizedArray.mkTimed n 0).val)).steps +
          ((n + 1) + (stepRange 0 n 1 (I.blockSizePropagateStep ord prefArr)
            (0, 0, (SizedArray.mkTimed n 0).val)).steps)) ≤ 11 * n + 2
    omega

/-! ### Phase 3–6: Bottom-Up Array Push DP, Terminal Scan, and Backtracking -/

/-- Current-color counter reset rule computed directly from sorted array `ord`. -/
@[expose] def resetColorOrd (ord : SizedArray (Fin n) n) (i : ℕ) (hi : i < n) (a : ℕ) : ℕ :=
  if h0 : 0 < i then
    if I.color (ord.get i hi) = I.color (ord.get (i - 1) (by omega)) then a else 0
  else 0

/-- Stage-0 table initialization for `firstFPTASCore`. -/
@[expose] def firstFPTASStage0 (n width : ℕ) (cap zMin zMax : ℤ) : Timed (FirstStage n width) :=
  let sz0 := (n + 1) * (n + 1) * 1 * width
  (SizedArray.mkTimed sz0
    ((⊤ : WithTop ℤ), (none : Option (Bool × ℕ × ℕ)))).bind fun arr0 ↦
    if h0 : zMin ≤ 0 ∧ 0 ≤ zMax ∧ (0 : ℤ) ≤ cap ∧ Int.toNat (0 - zMin) < width then
      let r0 := Int.toNat (0 - zMin)
      (arr0.writeSA (firstIdx n 0 width 0 0 0 r0)
        (firstIdx_lt (Nat.zero_le n) (Nat.zero_le n) (le_refl 0) h0.2.2.2)
        ((0 : WithTop ℤ), some (false, 0, 0))).map fun arr1 ↦ ⟨0, arr1⟩
    else
      Timed.pure ⟨0, arr0⟩

theorem firstFPTASStage0_def (n width : ℕ) (cap zMin zMax : ℤ) :
    firstFPTASStage0 n width cap zMin zMax =
      let sz0 := (n + 1) * (n + 1) * 1 * width
      (SizedArray.mkTimed sz0 ((⊤ : WithTop ℤ), (none : Option (Bool × ℕ × ℕ)))).bind
        fun arr0 ↦
          if h0 :
              zMin ≤ 0 ∧ 0 ≤ zMax ∧ (0 : ℤ) ≤ cap ∧ Int.toNat (0 - zMin) < width then
            let r0 := Int.toNat (0 - zMin)
            (arr0.writeSA (firstIdx n 0 width 0 0 0 r0)
              (firstIdx_lt (Nat.zero_le n) (Nat.zero_le n) (le_refl 0) h0.2.2.2)
              ((0 : WithTop ℤ), some (false, 0, 0))).map fun arr1 ↦ ⟨0, arr1⟩
          else
            Timed.pure ⟨0, arr0⟩ := rfl

theorem firstFPTASStage0_steps_le (n width : ℕ) (cap zMin zMax : ℤ) :
    (firstFPTASStage0 n width cap zMin zMax).steps ≤ (n + 1) * (n + 1) * width + 2 := by
  unfold firstFPTASStage0
  simp only [Timed.bind_steps, SizedArray.mkTimed_steps]
  split_ifs
  · simp [SizedArray.writeSA_steps]
  · simp

/-- Single-cell push transition from stage `i` state `(t, d, a, r)` into stage `i + 1`. -/
@[expose] def firstFPTASPushCell {width : ℕ} (pHat : Fin n → ℤ) (zMin zMax : ℤ)
    (ord : SizedArray (Fin n) n) (i : ℕ) (hi : i < n)
    (st : FirstStage n width) (t d a r : ℕ) (nxt : FirstStage n width) :
    Timed (FirstStage n width) :=
  if hb : t ≤ n ∧ d ≤ n ∧ a ≤ st.aMax ∧ r < width then
    let entry := st.table.get (firstIdx n st.aMax width t d a r)
      (firstIdx_lt hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)
    if hfin : entry.1 < ⊤ then
      let w := entry.1.untop (ne_of_lt hfin)
      let a0 := I.resetColorOrd ord i hi a
      let item := ord.get i hi
      let rNoPack : Timed (SizedArray (WithTop ℤ × Option (Bool × ℕ × ℕ))
          ((n + 1) * (n + 1) * (nxt.aMax + 1) * width)) :=
        if hnp : a0 ≤ nxt.aMax ∧ w ≤ I.capacity then
          nxt.table.relaxSA (firstIdx n nxt.aMax width t d a0 r)
            (firstIdx_lt hb.1 hb.2.1 hnp.1 hb.2.2.2) w (false, d, a)
        else
          Timed.pure nxt.table
      (rNoPack.bind fun tbl1 ↦
        let t' := t + 1
        let a' := a0 + 1
        let d' := d + firstDPSigma a0 d
        let z' := (zMin + (r : ℤ)) + pHat item
        let w' := w + I.weight item
        if hpk : t' ≤ n ∧ d' ≤ n ∧ a' ≤ nxt.aMax ∧ zMin ≤ z' ∧ z' ≤ zMax ∧
            w' ≤ I.capacity ∧ Int.toNat (z' - zMin) < width then
          let r' := Int.toNat (z' - zMin)
          (tbl1.relaxSA (firstIdx n nxt.aMax width t' d' a' r')
            (firstIdx_lt hpk.1 hpk.2.1 hpk.2.2.1 hpk.2.2.2.2.2.2) w' (true, d, a)).map
              fun tbl2 ↦ ⟨nxt.aMax, tbl2⟩
        else
          Timed.pure ⟨nxt.aMax, tbl1⟩).tick 2
    else
      Timed.pure nxt |>.tick 1
  else
    Timed.pure nxt

theorem firstFPTASPushCell_def {width : ℕ} (pHat : Fin n → ℤ) (zMin zMax : ℤ)
    (ord : SizedArray (Fin n) n) (i : ℕ) (hi : i < n)
    (st : FirstStage n width) (t d a r : ℕ) (nxt : FirstStage n width) :
    I.firstFPTASPushCell pHat zMin zMax ord i hi st t d a r nxt =
      if hb : t ≤ n ∧ d ≤ n ∧ a ≤ st.aMax ∧ r < width then
        let entry := st.table.get (firstIdx n st.aMax width t d a r)
          (firstIdx_lt hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)
        if hfin : entry.1 < ⊤ then
          let w := entry.1.untop (ne_of_lt hfin)
          let a0 := I.resetColorOrd ord i hi a
          let item := ord.get i hi
          let rNoPack : Timed (SizedArray (WithTop ℤ × Option (Bool × ℕ × ℕ))
              ((n + 1) * (n + 1) * (nxt.aMax + 1) * width)) :=
            if hnp : a0 ≤ nxt.aMax ∧ w ≤ I.capacity then
              nxt.table.relaxSA (firstIdx n nxt.aMax width t d a0 r)
                (firstIdx_lt hb.1 hb.2.1 hnp.1 hb.2.2.2) w (false, d, a)
            else
              Timed.pure nxt.table
          (rNoPack.bind fun tbl1 ↦
            let t' := t + 1
            let a' := a0 + 1
            let d' := d + firstDPSigma a0 d
            let z' := (zMin + (r : ℤ)) + pHat item
            let w' := w + I.weight item
            if hpk : t' ≤ n ∧ d' ≤ n ∧ a' ≤ nxt.aMax ∧ zMin ≤ z' ∧ z' ≤ zMax ∧
                w' ≤ I.capacity ∧ Int.toNat (z' - zMin) < width then
              let r' := Int.toNat (z' - zMin)
              (tbl1.relaxSA (firstIdx n nxt.aMax width t' d' a' r')
                (firstIdx_lt hpk.1 hpk.2.1 hpk.2.2.1 hpk.2.2.2.2.2.2) w' (true, d, a)).map
                  fun tbl2 ↦ ⟨nxt.aMax, tbl2⟩
            else
              Timed.pure ⟨nxt.aMax, tbl1⟩).tick 2
        else
          Timed.pure nxt |>.tick 1
      else
        Timed.pure nxt := rfl

theorem firstFPTASPushCell_aMax {width : ℕ} (pHat : Fin n → ℤ) (zMin zMax : ℤ)
    (ord : SizedArray (Fin n) n) (i : ℕ) (hi : i < n)
    (st : FirstStage n width) (t d a r : ℕ) (nxt : FirstStage n width) :
    (I.firstFPTASPushCell pHat zMin zMax ord i hi st t d a r nxt).val.aMax = nxt.aMax := by
  rcases ord with ⟨ordData, hord⟩
  unfold firstFPTASPushCell
  by_cases hb : t ≤ n ∧ d ≤ n ∧ a ≤ st.aMax ∧ r < width
  · rw [dite_eq_left_of_eq_true (eq_true hb)]
    by_cases hfin : (st.table.get (firstIdx n st.aMax width t d a r)
        (firstIdx_lt hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)).1 < ⊤
    · rw [dite_eq_left_of_eq_true (eq_true hfin), Timed.tick_val, Timed.bind_val]
      dsimp only
      by_cases hnp : I.resetColorOrd ⟨ordData, hord⟩ i hi a ≤ nxt.aMax ∧
          (st.table.get (firstIdx n st.aMax width t d a r)
            (firstIdx_lt hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)).1.untop (ne_of_lt hfin) ≤ I.capacity
      · simp only [hnp]
        split_ifs <;> rfl
      · simp only [hnp, ↓reduceDIte, Timed.pure_val]
        split_ifs <;> rfl
    · rw [dite_eq_right_of_eq_false (eq_false hfin), Timed.tick_val, Timed.pure_val]
  · rw [dite_eq_right_of_eq_false (eq_false hb), Timed.pure_val]

theorem firstFPTASPushCell_steps_le {width : ℕ} (pHat : Fin n → ℤ) (zMin zMax : ℤ)
    (ord : SizedArray (Fin n) n) (i : ℕ) (hi : i < n)
    (st : FirstStage n width) (t d a r : ℕ) (nxt : FirstStage n width) :
    (I.firstFPTASPushCell pHat zMin zMax ord i hi st t d a r nxt).steps ≤ 6 := by
  unfold firstFPTASPushCell
  by_cases hb : t ≤ n ∧ d ≤ n ∧ a ≤ st.aMax ∧ r < width
  · rw [dite_eq_left_of_eq_true (eq_true hb)]
    by_cases hfin : (st.table.get (firstIdx n st.aMax width t d a r)
        (firstIdx_lt hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)).1 < ⊤
    · rw [dite_eq_left_of_eq_true (eq_true hfin), Timed.tick_steps, Timed.bind_steps]
      have h1 :
          (if hnp : I.resetColorOrd ord i hi a ≤ nxt.aMax ∧
              (st.table.get (firstIdx n st.aMax width t d a r)
                (firstIdx_lt hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)).1.untop (ne_of_lt hfin) ≤
                I.capacity then
            nxt.table.relaxSA (firstIdx n nxt.aMax width t d (I.resetColorOrd ord i hi a) r)
              (firstIdx_lt hb.1 hb.2.1 hnp.1 hb.2.2.2)
              ((st.table.get (firstIdx n st.aMax width t d a r)
                (firstIdx_lt hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)).1.untop (ne_of_lt hfin))
              (false, d, a)
          else Timed.pure nxt.table).steps ≤ 2 := by
        split_ifs <;> simp [SizedArray.relaxSA_steps]
      have h2 : ∀ tbl1 : SizedArray (WithTop ℤ × Option (Bool × ℕ × ℕ))
          ((n + 1) * (n + 1) * (nxt.aMax + 1) * width),
          (if hpk : t + 1 ≤ n ∧
              d + firstDPSigma (I.resetColorOrd ord i hi a) d ≤ n ∧
              I.resetColorOrd ord i hi a + 1 ≤ nxt.aMax ∧
              zMin ≤ zMin + ↑r + pHat (ord.get i hi) ∧
              zMin + ↑r + pHat (ord.get i hi) ≤ zMax ∧
              (st.table.get (firstIdx n st.aMax width t d a r)
                (firstIdx_lt hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)).1.untop (ne_of_lt hfin) +
                I.weight (ord.get i hi) ≤ I.capacity ∧
              (zMin + ↑r + pHat (ord.get i hi) - zMin).toNat < width then
            (tbl1.relaxSA
              (firstIdx n nxt.aMax width (t + 1)
                (d + firstDPSigma (I.resetColorOrd ord i hi a) d)
                (I.resetColorOrd ord i hi a + 1)
                (zMin + ↑r + pHat (ord.get i hi) - zMin).toNat)
              (firstIdx_lt hpk.1 hpk.2.1 hpk.2.2.1 hpk.2.2.2.2.2.2)
              ((st.table.get (firstIdx n st.aMax width t d a r)
                (firstIdx_lt hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)).1.untop (ne_of_lt hfin) +
                I.weight (ord.get i hi))
              (true, d, a)).map fun tbl2 ↦ (⟨nxt.aMax, tbl2⟩ : FirstStage n width)
          else Timed.pure (⟨nxt.aMax, tbl1⟩ : FirstStage n width)).steps ≤ 2 := by
        intro tbl1
        split_ifs <;> simp [SizedArray.relaxSA_steps]
      exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add h1 (h2 _)) (le_refl 2)) (by decide)
    · rw [dite_eq_right_of_eq_false (eq_false hfin), Timed.tick_steps, Timed.pure_steps]
      omega
  · rw [dite_eq_right_of_eq_false (eq_false hb), Timed.pure_steps]
    omega

/-- Bottom-up push transition from stage `i` to stage `i + 1`, pushing stage `i + 1` onto the
head of the stage history list. -/
@[expose] def firstFPTASPushStage (pHat : Fin n → ℤ) (zMin zMax : ℤ)
    (ord : SizedArray (Fin n) n) (blockSize : SizedArray ℕ n) (width : ℕ)
    (i : ℕ) (hist : List (FirstStage n width)) : Timed (List (FirstStage n width)) :=
  if hi : i < n then
    match hist with
    | [] => Timed.pure []
    | st :: _ =>
        (blockSize.readSA i hi).bind fun aMaxNext ↦
          let szNext := (n + 1) * (n + 1) * (aMaxNext + 1) * width
          (SizedArray.mkTimed szNext
            ((⊤ : WithTop ℤ), (none : Option (Bool × ℕ × ℕ)))).bind
            fun initTbl ↦
              let nxt0 : FirstStage n width := ⟨aMaxNext, initTbl⟩
              let loopRes :=
                stepRange 0 (n + 1) 1 (fun t nxtT ↦
                  stepRange 0 (n + 1) 1 (fun d nxtD ↦
                    stepRange 0 (st.aMax + 1) 1 (fun a nxtA ↦
                      stepRange 0 width 1 (fun r nxtR ↦
                        I.firstFPTASPushCell pHat zMin zMax ord i hi st t d a r nxtR)
                        nxtA)
                      nxtD)
                    nxtT)
                  nxt0
              loopRes.map fun nxtFin ↦ nxtFin :: hist
  else
    Timed.pure hist

theorem firstFPTASPushStage_def (pHat : Fin n → ℤ) (zMin zMax : ℤ)
    (ord : SizedArray (Fin n) n) (blockSize : SizedArray ℕ n) (width : ℕ)
    (i : ℕ) (hist : List (FirstStage n width)) :
    I.firstFPTASPushStage pHat zMin zMax ord blockSize width i hist =
      if hi : i < n then
        match hist with
        | [] => Timed.pure []
        | st :: _ =>
            (blockSize.readSA i hi).bind fun aMaxNext ↦
              let szNext := (n + 1) * (n + 1) * (aMaxNext + 1) * width
              (SizedArray.mkTimed szNext
                ((⊤ : WithTop ℤ), (none : Option (Bool × ℕ × ℕ)))).bind
                fun initTbl ↦
                  let nxt0 : FirstStage n width := ⟨aMaxNext, initTbl⟩
                  let loopRes :=
                    stepRange 0 (n + 1) 1 (fun t nxtT ↦
                      stepRange 0 (n + 1) 1 (fun d nxtD ↦
                        stepRange 0 (st.aMax + 1) 1 (fun a nxtA ↦
                          stepRange 0 width 1 (fun r nxtR ↦
                            I.firstFPTASPushCell pHat zMin zMax ord i hi st t d a r nxtR)
                            nxtA)
                          nxtD)
                        nxtT)
                      nxt0
                  loopRes.map fun nxtFin ↦ nxtFin :: hist
      else
        Timed.pure hist := rfl

/-- Terminal scan step over stage-`n` table entries `(t, d, a, r)`, selecting a color-feasible
(`2 * d ≤ t + 1`) capacity-feasible (`w ≤ b`) state of maximum scaled profit level `r`. -/
@[expose] def firstFPTASTermStep {width : ℕ} (stN : FirstStage n width) (t d a r : ℕ)
    (best : Option (ℕ × ℕ × ℕ × ℕ)) : Timed (Option (ℕ × ℕ × ℕ × ℕ)) :=
  if hb : t ≤ n ∧ d ≤ n ∧ a ≤ stN.aMax ∧ r < width then
    let entry := stN.table.get (firstIdx n stN.aMax width t d a r)
      (firstIdx_lt hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)
    if 2 * d ≤ t + 1 ∧ entry.1 ≤ (I.capacity : WithTop ℤ) then
      match best with
      | none => Timed.pure (some (t, d, a, r)) |>.tick 2
      | some (_, _, _, br) =>
          if br < r then Timed.pure (some (t, d, a, r)) |>.tick 2
          else Timed.pure best |>.tick 2
    else
      Timed.pure best |>.tick 1
  else
    Timed.pure best

theorem firstFPTASTermStep_def {width : ℕ} (stN : FirstStage n width) (t d a r : ℕ)
    (best : Option (ℕ × ℕ × ℕ × ℕ)) :
    I.firstFPTASTermStep stN t d a r best =
      if hb : t ≤ n ∧ d ≤ n ∧ a ≤ stN.aMax ∧ r < width then
        let entry := stN.table.get (firstIdx n stN.aMax width t d a r)
          (firstIdx_lt hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)
        if 2 * d ≤ t + 1 ∧ entry.1 ≤ (I.capacity : WithTop ℤ) then
          match best with
          | none => Timed.pure (some (t, d, a, r)) |>.tick 2
          | some (_, _, _, br) =>
              if br < r then Timed.pure (some (t, d, a, r)) |>.tick 2
              else Timed.pure best |>.tick 2
        else
          Timed.pure best |>.tick 1
      else
        Timed.pure best := rfl

theorem firstFPTASTermStep_steps_le {width : ℕ} (stN : FirstStage n width) (t d a r : ℕ)
    (best : Option (ℕ × ℕ × ℕ × ℕ)) :
    (I.firstFPTASTermStep stN t d a r best).steps ≤ 2 := by
  unfold firstFPTASTermStep
  by_cases hb : t ≤ n ∧ d ≤ n ∧ a ≤ stN.aMax ∧ r < width
  · simp only [hb]
    by_cases hok : 2 * d ≤ t + 1 ∧
        (stN.table.get (firstIdx n stN.aMax width t d a r)
          (firstIdx_lt hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)).1 ≤ (I.capacity : WithTop ℤ)
    · simp only [hok]
      cases best
      · simp
      · dsimp only
        split_ifs <;> simp
    · simp [hok]
  · simp [hb]

/-- Terminal scan across all `(t, d, a, r)` at stage `n`. -/
@[expose] def firstFPTASTermScan (width : ℕ) (stN : FirstStage n width) :
    Timed (Option (ℕ × ℕ × ℕ × ℕ)) :=
  stepRange 0 (n + 1) 1 (fun t bT ↦
    stepRange 0 (n + 1) 1 (fun d bD ↦
      stepRange 0 (stN.aMax + 1) 1 (fun a bA ↦
        stepRange 0 width 1 (fun r bR ↦
          I.firstFPTASTermStep stN t d a r bR)
          bA)
        bD)
      bT)
    none

theorem firstFPTASTermScan_steps_le (width : ℕ) (stN : FirstStage n width) :
    (I.firstFPTASTermScan width stN).steps ≤
      (n + 1) * (n + 1) * (stN.aMax + 1) * (3 * width + 3) := by
  have hr_bd : ∀ t d a bA,
      (stepRange 0 width 1 (fun r bR ↦ I.firstFPTASTermStep stN t d a r bR) bA).steps ≤
        width * 3 := fun t d a bA ↦
    (stepRange_const_spec (fun _ _ ↦ True) 1 2
      (fun r bR ↦ I.firstFPTASTermStep stN t d a r bR) width 0 bA trivial
      fun r s _ _ _ ↦ ⟨trivial, I.firstFPTASTermStep_steps_le stN t d a r s⟩).2
  have ha_bd : ∀ t d bD,
      (stepRange 0 (stN.aMax + 1) 1 (fun a bA ↦
        stepRange 0 width 1 (fun r bR ↦ I.firstFPTASTermStep stN t d a r bR) bA) bD).steps ≤
        (stN.aMax + 1) * (3 * width + 1) := fun t d bD ↦ by
    have h := (stepRange_const_spec (fun _ _ ↦ True) 1 (width * 3)
      (fun a bA ↦ stepRange 0 width 1 (fun r bR ↦ I.firstFPTASTermStep stN t d a r bR) bA)
      (stN.aMax + 1) 0 bD trivial fun a s _ _ _ ↦ ⟨trivial, hr_bd t d a s⟩).2
    nlinarith
  have hd_bd : ∀ t bT,
      (stepRange 0 (n + 1) 1 (fun d bD ↦
        stepRange 0 (stN.aMax + 1) 1 (fun a bA ↦
          stepRange 0 width 1 (fun r bR ↦ I.firstFPTASTermStep stN t d a r bR) bA)
          bD) bT).steps ≤
        (n + 1) * (stN.aMax + 1) * (3 * width + 2) := fun t bT ↦ by
    have h := (stepRange_const_spec (fun _ _ ↦ True) 1 ((stN.aMax + 1) * (3 * width + 1))
      (fun d bD ↦ stepRange 0 (stN.aMax + 1) 1 (fun a bA ↦
        stepRange 0 width 1 (fun r bR ↦ I.firstFPTASTermStep stN t d a r bR) bA) bD)
      (n + 1) 0 bT trivial fun d s _ _ _ ↦ ⟨trivial, ha_bd t d s⟩).2
    have h1 : 1 ≤ stN.aMax + 1 := Nat.succ_pos _
    nlinarith
  have ht_bd := (stepRange_const_spec (fun _ _ ↦ True) 1
    ((n + 1) * (stN.aMax + 1) * (3 * width + 2))
    (fun t bT ↦ stepRange 0 (n + 1) 1 (fun d bD ↦
      stepRange 0 (stN.aMax + 1) 1 (fun a bA ↦
        stepRange 0 width 1 (fun r bR ↦ I.firstFPTASTermStep stN t d a r bR) bA) bD) bT)
    (n + 1) 0 none trivial fun t s _ _ _ ↦ ⟨trivial, hd_bd t s⟩).2
  have h1 : 1 ≤ (n + 1) * (stN.aMax + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  unfold firstFPTASTermScan
  nlinarith

/-- Explicit $O(n)$ history backtracking over recorded DP stages. -/
@[expose] def firstFPTASBacktrackList (pHat : Fin n → ℤ) (zMin zMax : ℤ)
    (ord : SizedArray (Fin n) n) (width : ℕ) :
    List (FirstStage n width) → ℕ → ℕ → ℕ → ℕ → ℕ → Timed (List (Fin n))
  | [], _, _, _, _, _ => Timed.pure []
  | _ :: _, 0, _, _, _, _ => Timed.pure []
  | st :: rest, i + 1, t, d, a, r =>
      if hb : i < n ∧ t ≤ n ∧ d ≤ n ∧ a ≤ st.aMax ∧ r < width then
        let entry := st.table.get (firstIdx n st.aMax width t d a r)
          (firstIdx_lt hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2)
        match entry.2 with
        | none => Timed.pure [] |>.tick 1
        | some (false, dPrev, aPrev) =>
            (firstFPTASBacktrackList pHat zMin zMax ord width rest i t dPrev aPrev r).tick 2
        | some (true, dPrev, aPrev) =>
            let item := ord.get i hb.1
            let z' := (zMin + (r : ℤ)) - pHat item
            if _hz' : zMin ≤ z' ∧ z' ≤ zMax ∧ Int.toNat (z' - zMin) < width then
              let r' := Int.toNat (z' - zMin)
              ((firstFPTASBacktrackList pHat zMin zMax ord width rest i (t - 1) dPrev aPrev r').map
                fun l ↦ item :: l).tick 3
            else
              Timed.pure [] |>.tick 2
      else
        Timed.pure []

theorem firstFPTASBacktrackList_steps_le (pHat : Fin n → ℤ) (zMin zMax : ℤ)
    (ord : SizedArray (Fin n) n) (width : ℕ) :
    ∀ (hist : List (FirstStage n width)) (i t d a r : ℕ),
      (firstFPTASBacktrackList pHat zMin zMax ord width hist i t d a r).steps ≤ 3 * i
  | [], _, _, _, _, _ => by simp [firstFPTASBacktrackList]
  | _ :: _, 0, _, _, _, _ => by simp [firstFPTASBacktrackList]
  | st :: rest, i + 1, t, d, a, r => by
      unfold firstFPTASBacktrackList
      split_ifs with hb
      · rcases hbp : (st.table.get (firstIdx n st.aMax width t d a r)
            (firstIdx_lt hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2)).2 with
            _ | ⟨take, dPrev, aPrev⟩
        · simp only [hbp, Timed.tick_steps, Timed.pure_steps]
          omega
        · cases take
          · have ih := firstFPTASBacktrackList_steps_le pHat zMin zMax ord width rest i t dPrev
              aPrev r
            simp only [hbp, Timed.tick_steps]
            omega
          · simp only [hbp]
            split_ifs
            · have ih := firstFPTASBacktrackList_steps_le pHat zMin zMax ord width rest i
                (t - 1) dPrev aPrev (Int.toNat ((zMin + (r : ℤ)) - pHat (ord.get i hb.1) - zMin))
              simp only [Timed.tick_steps, Timed.map_steps]
              omega
            · simp only [Timed.tick_steps, Timed.pure_steps]
              omega
      · simp

theorem firstFPTASBacktrackList_length_le (pHat : Fin n → ℤ) (zMin zMax : ℤ)
    (ord : SizedArray (Fin n) n) (width : ℕ) :
    ∀ (hist : List (FirstStage n width)) (i t d a r : ℕ),
      (firstFPTASBacktrackList pHat zMin zMax ord width hist i t d a r).val.length ≤ i
  | [], _, _, _, _, _ => by simp [firstFPTASBacktrackList]
  | _ :: _, 0, _, _, _, _ => by simp [firstFPTASBacktrackList]
  | st :: rest, i + 1, t, d, a, r => by
      unfold firstFPTASBacktrackList
      split_ifs with hb
      · rcases hbp : (st.table.get (firstIdx n st.aMax width t d a r)
            (firstIdx_lt hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2)).2 with
            _ | ⟨take, dPrev, aPrev⟩
        · simp [hbp]
        · cases take
          · have ih := firstFPTASBacktrackList_length_le pHat zMin zMax ord width rest i t dPrev
              aPrev r
            simp only [hbp, Timed.tick_val]
            omega
          · simp only [hbp]
            split_ifs
            · have ih := firstFPTASBacktrackList_length_le pHat zMin zMax ord width rest i
                (t - 1) dPrev aPrev (Int.toNat ((zMin + (r : ℤ)) - pHat (ord.get i hb.1) - zMin))
              simp only [Timed.tick_val, Timed.map_val, List.length_cons]
              omega
            · simp
      · simp

/-- Step-counted memoized bottom-up array implementation of Algorithm 5.1 given scaled profits
`pHat` and profit window `[zMin, zMax]`. -/
@[expose] def firstFPTASCore [NeZero n] (pHat : Fin n → ℤ) (zMin zMax : ℤ) :
    Timed (Finset (Fin n)) :=
  let width := Int.toNat (zMax - zMin + 1)
  I.sortColorArrayTimed.bind fun ord ↦
    (I.computeBlockSizeTimed ord).bind fun blockSize ↦
      (firstFPTASStage0 n width I.capacity zMin zMax).bind fun st0 ↦
        (stepRange 0 n 1 (I.firstFPTASPushStage pHat zMin zMax ord blockSize width) [st0]).bind
          fun hist ↦
            match hist with
            | [] => Timed.pure ∅
            | stN :: _ =>
                (I.firstFPTASTermScan width stN).bind fun bestOpt ↦
                  match bestOpt with
                  | none => Timed.pure ∅ |>.tick 1
                  | some (t, d, a, r) =>
                      (firstFPTASBacktrackList pHat zMin zMax ord width hist n t d a r).bind
                        listToFinsetTimed

theorem firstFPTASCore_def [NeZero n] (pHat : Fin n → ℤ) (zMin zMax : ℤ) :
    I.firstFPTASCore pHat zMin zMax =
      let width := Int.toNat (zMax - zMin + 1)
      I.sortColorArrayTimed.bind fun ord ↦
        (I.computeBlockSizeTimed ord).bind fun blockSize ↦
          (firstFPTASStage0 n width I.capacity zMin zMax).bind fun st0 ↦
            (stepRange 0 n 1 (I.firstFPTASPushStage pHat zMin zMax ord blockSize width)
              [st0]).bind fun hist ↦
                match hist with
                | [] => Timed.pure ∅
                | stN :: _ =>
                    (I.firstFPTASTermScan width stN).bind fun bestOpt ↦
                      match bestOpt with
                      | none => Timed.pure ∅ |>.tick 1
                      | some (t, d, a, r) =>
                          (firstFPTASBacktrackList pHat zMin zMax ord width hist n t d a r).bind
                            listToFinsetTimed := rfl

/-- Real-valued profit-window endpoint helper `[zMin, zMax]` for `firstFPTASExec`. -/
@[expose] noncomputable def firstFPTASMkWindowℝ (LB : ℤ) (ε : ℝ) (allNonneg : Bool)
    (pmax : ℤ) : ℤ × ℤ :=
  (if allNonneg then 0 else ⌊-(n : ℝ) * (pmax : ℝ) / fptasScaleFactor n LB ε⌋,
   if allNonneg then ⌈(fptasUB LB : ℝ) / fptasScaleFactor n LB ε⌉
   else ⌈((fptasUB LB : ℝ) + (n : ℝ) * (pmax : ℝ)) / fptasScaleFactor n LB ε⌉)

theorem firstFPTASMkWindowℝ_def (LB : ℤ) (ε : ℝ) (allNonneg : Bool) (pmax : ℤ) :
    firstFPTASMkWindowℝ (n := n) LB ε allNonneg pmax =
      (if allNonneg then 0 else ⌊-(n : ℝ) * (pmax : ℝ) / fptasScaleFactor n LB ε⌋,
       if allNonneg then ⌈(fptasUB LB : ℝ) / fptasScaleFactor n LB ε⌉
       else ⌈((fptasUB LB : ℝ) + (n : ℝ) * (pmax : ℝ)) / fptasScaleFactor n LB ε⌉) := rfl

/-- Executable step-counted implementation of Algorithm 5.1 (Ciccarelli & Furini,
`arXiv:2609.17713v1`), covering profit-window and scaling setup, sorting, $O(n)$ block-size
precomputation, memoized bottom-up array DP transitions, terminal scanning, $O(n)$ backtracking,
and `listToFinsetTimed`. -/
@[expose] noncomputable def firstFPTASExec [NeZero n] (LB : ℤ) (ε : ℝ) :
    Timed (Finset (Fin n)) :=
  (profitWindowSetupTimed I.profit (firstFPTASMkWindowℝ (n := n) LB ε)
    (fun pi ↦ ⌊(pi : ℝ) / fptasScaleFactor n LB ε⌋)).bind fun res ↦
      I.firstFPTASCore res.1 res.2.1 res.2.2

theorem firstFPTASExec_def [NeZero n] (LB : ℤ) (ε : ℝ) :
    I.firstFPTASExec LB ε =
      (profitWindowSetupTimed I.profit (firstFPTASMkWindowℝ (n := n) LB ε)
        (fun pi ↦ ⌊(pi : ℝ) / fptasScaleFactor n LB ε⌋)).bind fun res ↦
          I.firstFPTASCore res.1 res.2.1 res.2.2 := rfl

private lemma firstFPTASExec_setup_val [NeZero n] (LB : ℤ) (ε : ℝ) :
    (profitWindowSetupTimed I.profit (firstFPTASMkWindowℝ (n := n) LB ε)
      (fun pi ↦ ⌊(pi : ℝ) / fptasScaleFactor n LB ε⌋)).val =
      (I.scaledProfits LB ε, I.fptasZMin LB ε, I.fptasZMax LB ε) := by
  obtain ⟨b, pmax, hb, hle, ⟨imax, himax⟩, hval⟩ := profitWindowSetupTimed_spec I.profit
    (firstFPTASMkWindowℝ (n := n) LB ε) (fun pi ↦ ⌊(pi : ℝ) / fptasScaleFactor n LB ε⌋)
  have hpmax : pmax = I.pMax :=
    le_antisymm (himax ▸ I.profit_le_pMax imax) (Finset.sup'_le _ _ fun i _ ↦ hle i)
  subst hpmax
  rw [hval]
  have hscaled : (fun i : Fin n ↦ ⌊(I.profit i : ℝ) / fptasScaleFactor n LB ε⌋) =
      I.scaledProfits LB ε := rfl
  refine Prod.ext hscaled (Prod.ext ?_ ?_)
  · by_cases hall : ∀ i : Fin n, 0 ≤ I.profit i
    · have hbt : b = true := hb.mpr hall
      simp [firstFPTASMkWindowℝ, hbt, I.fptasZMin_of_forall_nonneg hall]
    · have hbf : b = false := Bool.eq_false_iff.mpr (mt hb.mp hall)
      simp [firstFPTASMkWindowℝ, hbf, I.fptasZMin_of_not_forall_nonneg hall]
  · by_cases hall : ∀ i : Fin n, 0 ≤ I.profit i
    · have hbt : b = true := hb.mpr hall
      simp [firstFPTASMkWindowℝ, hbt, I.fptasZMax_of_forall_nonneg hall]
    · have hbf : b = false := Bool.eq_false_iff.mpr (mt hb.mp hall)
      simp [firstFPTASMkWindowℝ, hbf, I.fptasZMax_of_not_forall_nonneg hall]

theorem firstFPTASExec_val_eq [NeZero n] (LB : ℤ) (ε : ℝ) :
    (I.firstFPTASExec LB ε).val =
      (I.firstFPTASCore (I.scaledProfits LB ε) (I.fptasZMin LB ε) (I.fptasZMax LB ε)).val := by
  rw [I.firstFPTASExec_def, Timed.bind_val, I.firstFPTASExec_setup_val LB ε]

theorem firstFPTASExec_steps_le_setup_add [NeZero n] (LB : ℤ) (ε : ℝ) :
    (I.firstFPTASExec LB ε).steps ≤
      (5 * n + 2) +
        (I.firstFPTASCore (I.scaledProfits LB ε) (I.fptasZMin LB ε) (I.fptasZMax LB ε)).steps := by
  rw [I.firstFPTASExec_def, Timed.bind_steps, I.firstFPTASExec_setup_val LB ε]
  dsimp only
  have hpre := profitWindowSetupTimed_steps_le I.profit (firstFPTASMkWindowℝ (n := n) LB ε)
    (fun pi ↦ ⌊(pi : ℝ) / fptasScaleFactor n LB ε⌋)
  omega

theorem firstFPTASExec_steps_ge_core [NeZero n] (LB : ℤ) (ε : ℝ) :
    (I.firstFPTASCore (I.scaledProfits LB ε) (I.fptasZMin LB ε) (I.fptasZMax LB ε)).steps ≤
      (I.firstFPTASExec LB ε).steps := by
  rw [I.firstFPTASExec_def, Timed.bind_steps, I.firstFPTASExec_setup_val LB ε]
  dsimp only
  omega

/-! ### Soundness, Feasibility, Completeness, and Approximation Guarantee -/

/-- History soundness invariant relating every recorded DP stage table to valid subsets. -/
inductive HistSound (pHat : Fin n → ℤ) (zMin zMax : ℤ) (ord : SizedArray (Fin n) n)
    (blockSize : SizedArray ℕ n) (width : ℕ) :
    ℕ → List (FirstStage n width) → Prop
  | zero (st0 : FirstStage n width) :
      st0.aMax = 0 →
      (∀ t d a r (ht : t ≤ n) (hd : d ≤ n) (ha : a ≤ st0.aMax) (hr : r < width),
        let e := st0.table.get (firstIdx n st0.aMax width t d a r) (firstIdx_lt ht hd ha hr)
        (e.1 < ⊤ →
          ∃ w : ℤ, e.1 = (w : WithTop ℤ) ∧ w ≤ I.capacity ∧
            ∃ take dPrev aPrev, e.2 = some (take, dPrev, aPrev) ∧
              take = false ∧ t = 0 ∧ d = 0 ∧ a = 0 ∧ zMin + (r : ℤ) = 0 ∧ w = 0)) →
      HistSound pHat zMin zMax ord blockSize width 0 [st0]
  | succ {i : ℕ} (hi : i < n) {st : FirstStage n width} {rest : List (FirstStage n width)}
      (hprev : HistSound pHat zMin zMax ord blockSize width i rest)
      (hhead : rest.head? = some st)
      (nxt : FirstStage n width) :
      nxt.aMax = blockSize.get i hi →
      (∀ t d a r (ht : t ≤ n) (hd : d ≤ n) (ha : a ≤ nxt.aMax) (hr : r < width),
        let e := nxt.table.get (firstIdx n nxt.aMax width t d a r) (firstIdx_lt ht hd ha hr)
        (e.1 < ⊤ →
          ∃ w : ℤ, e.1 = (w : WithTop ℤ) ∧ w ≤ I.capacity ∧
            ∃ take dPrev aPrev, e.2 = some (take, dPrev, aPrev) ∧
              ((take = false ∧
                ∃ (ha0 : aPrev ≤ st.aMax),
                  I.resetColorOrd ord i hi aPrev = a ∧
                  dPrev = d ∧
                  (st.table.get (firstIdx n st.aMax width t d aPrev r)
                    (firstIdx_lt ht hd ha0 hr)).1 = (w : WithTop ℤ)) ∨
               (take = true ∧
                1 ≤ t ∧ 1 ≤ a ∧
                ∃ (hd0 : dPrev ≤ n) (ha0 : aPrev ≤ st.aMax),
                  let a0 := I.resetColorOrd ord i hi aPrev
                  a0 + 1 = a ∧
                  dPrev + firstDPSigma a0 dPrev = d ∧
                  let item := ord.get i hi
                  let z' := (zMin + (r : ℤ)) - pHat item
                  ∃ hz' : zMin ≤ z' ∧ z' ≤ zMax ∧ Int.toNat (z' - zMin) < width,
                    ∃ w0 : ℤ,
                      (st.table.get
                        (firstIdx n st.aMax width (t - 1) dPrev aPrev (Int.toNat (z' - zMin)))
                        (firstIdx_lt (by omega) hd0 ha0 hz'.2.2)).1 = (w0 : WithTop ℤ) ∧
                      w0 + I.weight item = w)))) →
      HistSound pHat zMin zMax ord blockSize width (i + 1) (nxt :: rest)

theorem histSound_head_lt {pHat : Fin n → ℤ} {zMin zMax : ℤ}
    {ord : SizedArray (Fin n) n} {blockSize : SizedArray ℕ n} {width : ℕ}
    (hblk : ∀ (j : ℕ) (hj : j < n), blockSize.get j hj ≤ n) :
    ∀ {k : ℕ} {hist : List (FirstStage n width)},
      HistSound I pHat zMin zMax ord blockSize width k hist →
      ∃ st, hist.head? = some st ∧ st.aMax ≤ n
  | _, _, .zero st0 _ _ => ⟨st0, rfl, by omega⟩
  | _, _, .succ hi _ _ nxt hnxt _ => ⟨nxt, rfl, by rw [hnxt]; exact hblk _ hi⟩

theorem firstFPTASStage0_sound (pHat : Fin n → ℤ) (zMin zMax : ℤ)
    (ord : SizedArray (Fin n) n) (blockSize : SizedArray ℕ n) (width : ℕ) :
    HistSound I pHat zMin zMax ord blockSize width 0
      [(firstFPTASStage0 n width I.capacity zMin zMax).val] := by
  let sz0 := (n + 1) * (n + 1) * 1 * width
  let arr0 :=
    (SizedArray.mkTimed sz0 ((⊤ : WithTop ℤ), (none : Option (Bool × ℕ × ℕ)))).val
  unfold firstFPTASStage0
  by_cases h0 :
      zMin ≤ 0 ∧ 0 ≤ zMax ∧ (0 : ℤ) ≤ I.capacity ∧ Int.toNat (0 - zMin) < width
  · rw [Timed.bind_val, dite_eq_left_of_eq_true (eq_true h0)]
    simp only [Timed.map_val, SizedArray.writeSA_val]
    apply HistSound.zero _ rfl
    intro t d a r ht hd ha hr
    dsimp only
    intro hfin
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero ha
    subst ha0
    let r0 := Int.toNat (0 - zMin)
    have hr0 : r0 < width := h0.2.2.2
    by_cases hidx :
        firstIdx n 0 width t d 0 r = firstIdx n 0 width 0 0 0 r0
    · obtain ⟨rfl, rfl, _, rfl⟩ := firstIdx_inj hd (Nat.zero_le n)
        (le_refl 0) (le_refl 0) hr hr0 hidx
      rw [SizedArray.get_set_self] at hfin ⊢
      refine ⟨0, rfl, h0.2.2.1, false, 0, 0, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
      change zMin + (Int.toNat (0 - zMin) : ℤ) = 0
      omega
    · have hne : firstIdx n 0 width t d 0 r ≠ firstIdx n 0 width 0 0 0 r0 := hidx
      have heq := SizedArray.get_set_ne arr0 (firstIdx_lt (Nat.zero_le n) (Nat.zero_le n)
        (le_refl 0) hr0) (firstIdx_lt ht hd (le_refl 0) hr) hne
        ((0 : WithTop ℤ), some (false, 0, 0))
      dsimp only [arr0, sz0] at heq
      rw [heq, SizedArray.get_mkTimed] at hfin
      simp at hfin
  · rw [Timed.bind_val, dite_eq_right_of_eq_false (eq_false h0)]
    simp only [Timed.pure_val]
    apply HistSound.zero _ rfl
    intro t d a r ht hd ha hr
    dsimp only
    intro hfin
    rw [SizedArray.get_mkTimed] at hfin
    simp at hfin

theorem resetColorOrd_eq (σ : Fin n ≃ Fin n) (ord : SizedArray (Fin n) n)
    (hord : ∀ k : Fin n, ord.get k.val k.isLt = σ k) (i : ℕ) (hi : i < n) (a : ℕ) :
    I.resetColorOrd ord i hi a = (I.permute σ).resetColorCount i hi a := by
  unfold resetColorOrd
  rw [resetColorCount_def]
  by_cases h0 : 0 < i
  · simp only [h0, ↓reduceDIte, permute_color]
    have h1 : ord.get i hi = σ ⟨i, hi⟩ := hord ⟨i, hi⟩
    have h2 : ord.get (i - 1) (by omega) = σ ⟨i - 1, by omega⟩ := hord ⟨i - 1, by omega⟩
    rw [h1, h2]
    rfl
  · simp only [h0, ↓reduceDIte]

theorem withProfit_maxColorCount (p' : Fin n → ℤ) (S : Finset (Fin n)) :
    (I.withProfit p').maxColorCount S = I.maxColorCount S := rfl

theorem backtrack_histSound {pHat : Fin n → ℤ} {zMin zMax : ℤ}
    {ord : SizedArray (Fin n) n} {blockSize : SizedArray ℕ n} {width : ℕ}
    (σ : Fin n ≃ Fin n) (hord : ∀ k : Fin n, ord.get k.val k.isLt = σ k)
    (hmono : Monotone (I.permute σ).color) :
    ∀ {i : ℕ} {hist : List (FirstStage n width)},
      HistSound I pHat zMin zMax ord blockSize width i hist →
      ∀ {st : FirstStage n width}, hist.head? = some st →
      ∀ (t d a r : ℕ) (ht : t ≤ n) (hd : d ≤ n) (ha : a ≤ st.aMax) (hr : r < width),
        (st.table.get (firstIdx n st.aMax width t d a r) (firstIdx_lt ht hd ha hr)).1 < ⊤ →
        let L := (firstFPTASBacktrackList pHat zMin zMax ord width hist i t d a r).val
        L.Nodup ∧
          (∀ x ∈ L, ∃ j < i, ∃ hjn : j < n, x = ord.get j hjn) ∧
          L.toFinset.image σ.symm ∈
            ((I.permute σ).withProfit (pHat ∘ σ)).firstDPStates i t d a (zMin + (r : ℤ)) ∧
          ((I.totalWeight L.toFinset : WithTop ℤ) ≤
            (st.table.get (firstIdx n st.aMax width t d a r) (firstIdx_lt ht hd ha hr)).1)
  | 0, hist, hs, st, hhead, t, d, a, r, ht, hd, ha, hr, hfin => by
      cases hs with
      | zero st0 ha0 hspec =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          obtain ⟨w, hw, _, take, dPrev, aPrev, _, _, rfl, rfl, rfl, hz0, rfl⟩ :=
            hspec t d a r ht hd ha hr hfin
          simp only [firstFPTASBacktrackList, Timed.pure_val, List.nodup_nil, List.not_mem_nil,
            List.toFinset_nil, Finset.image_empty, mem_firstDPStates_iff, Finset.notMem_empty,
            Finset.card_empty, maxColorCount_empty, currentColorCount_empty, totalProfit_empty,
            totalWeight_empty, true_and]
          exact ⟨fun _ h ↦ False.elim h, ⟨fun _ h ↦ False.elim h, hz0.symm⟩, by rw [hw]⟩
  | i + 1, hist, hs, st, hhead, t, d, a, r, ht, hd, ha, hr, hfin => by
      cases hs with
      | succ hi hprev hprev_head nxt hnxt_aMax hspec =>
          rename_i stPrev rest
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          obtain ⟨w, hw, _, take, dPrev, aPrev, he2, hcase⟩ :=
            hspec t d a r ht hd ha hr hfin
          have hb : i < n ∧ t ≤ n ∧ d ≤ n ∧ a ≤ nxt.aMax ∧ r < width :=
            ⟨hi, ht, hd, ha, hr⟩
          let Iσ := (I.permute σ).withProfit (pHat ∘ σ)
          rcases hcase with
              ⟨htake, ha0, ha_eq, hd_eq, hst_w⟩ |
              ⟨htake, ht1, ha1, hd0, ha0, ha_eq, hd_eq, hz', hw_ex⟩
          · subst htake
            subst hd_eq
            have hst_fin : (stPrev.table.get (firstIdx n stPrev.aMax width t dPrev aPrev r)
                (firstIdx_lt ht hd ha0 hr)).1 < ⊤ := by
              rw [hst_w]; exact WithTop.coe_lt_top w
            have ih := backtrack_histSound σ hord hmono hprev hprev_head
              t dPrev aPrev r ht hd ha0 hr hst_fin
            have hL :
                (firstFPTASBacktrackList pHat zMin zMax ord width (nxt :: rest) (i + 1)
                  t dPrev a r).val =
                (firstFPTASBacktrackList pHat zMin zMax ord width rest i
                  t dPrev aPrev r).val := by
              dsimp only [firstFPTASBacktrackList]
              rw [dite_eq_left_of_eq_true (eq_true hb), he2]
              rfl
            rw [hL]
            obtain ⟨hnodup, hmem, hstate, hwt⟩ := ih
            rw [mem_firstDPStates_iff] at hstate
            refine ⟨hnodup, ?_, ?_, ?_⟩
            · intro x hx
              obtain ⟨j, hj, hjn, rfl⟩ := hmem x hx
              exact ⟨j, by omega, hjn, rfl⟩
            · rw [mem_firstDPStates_iff]
              refine ⟨?_, hstate.2.1, hstate.2.2.1, ?_, hstate.2.2.2.2⟩
              · intro j hj
                have hj' := hstate.1 j hj
                omega
              · simp only [withProfit_currentColorCount]
                rw [currentColorCount_succ_of_monotone (I.permute σ) hmono hi hstate.1]
                let Sprev := (firstFPTASBacktrackList pHat zMin zMax ord width rest i
                  t dPrev aPrev r).val.toFinset.image σ.symm
                have hcc : (I.permute σ).currentColorCount i Sprev = aPrev := by
                  simpa [Iσ, Sprev] using hstate.2.2.2.1
                rw [hcc, ← resetColorOrd_eq I σ ord hord i hi aPrev]
                exact ha_eq
            · rw [hw, ← hst_w]
              exact hwt
          · subst htake
            let item := ord.get i hi
            let z' := (zMin + (r : ℤ)) - pHat item
            let r' := Int.toNat (z' - zMin)
            have hr' : r' < width := hz'.2.2
            obtain ⟨w0, hst_w0, hw_sum⟩ := hw_ex
            have hst_fin : (stPrev.table.get
                (firstIdx n stPrev.aMax width (t - 1) dPrev aPrev r')
                (firstIdx_lt (by omega) hd0 ha0 hr')).1 < ⊤ := by
              rw [hst_w0]; exact WithTop.coe_lt_top w0
            have ih := backtrack_histSound σ hord hmono hprev hprev_head
              (t - 1) dPrev aPrev r' (by omega) hd0 ha0 hr' hst_fin
            have hL :
                (firstFPTASBacktrackList pHat zMin zMax ord width (nxt :: rest) (i + 1)
                    t d a r).val =
                  item :: (firstFPTASBacktrackList pHat zMin zMax ord width rest i (t - 1)
                    dPrev aPrev r').val := by
              dsimp only [firstFPTASBacktrackList]
              rw [dite_eq_left_of_eq_true (eq_true hb), he2]
              dsimp only
              rw [dite_eq_left_of_eq_true (eq_true ⟨hz'.1, hz'.2.1, hz'.2.2⟩)]
              rfl
            rw [hL]
            obtain ⟨hnodup, hmem, hstate, hwt⟩ := ih
            rw [mem_firstDPStates_iff] at hstate
            have hnot_mem : item ∉
                (firstFPTASBacktrackList pHat zMin zMax ord width rest i (t - 1) dPrev aPrev
                  r').val := by
              intro hcontra
              obtain ⟨j, hj, hjn, hj_eq⟩ := hmem item hcontra
              have h1 : ord.get i hi = σ ⟨i, hi⟩ := hord ⟨i, hi⟩
              have h2 : ord.get j hjn = σ ⟨j, hjn⟩ := hord ⟨j, hjn⟩
              have heq_s : σ ⟨i, hi⟩ = σ ⟨j, hjn⟩ := by simpa [item, h1, h2] using hj_eq
              have hfin_eq := σ.injective heq_s
              have : i = j := congrArg Fin.val hfin_eq
              omega
            have hnodup' :
                (item :: (firstFPTASBacktrackList pHat zMin zMax ord width rest i (t - 1)
                  dPrev aPrev r').val).Nodup := List.nodup_cons.mpr ⟨hnot_mem, hnodup⟩
            let S0 := (firstFPTASBacktrackList pHat zMin zMax ord width rest i (t - 1) dPrev aPrev
              r').val.toFinset
            have hitem_not_S0 : item ∉ S0 := by simpa [S0] using hnot_mem
            have himg_not : (⟨i, hi⟩ : Fin n) ∉ S0.image σ.symm := by
              intro hcontra
              rw [Finset.mem_image] at hcontra
              obtain ⟨y, hy, hy_eq⟩ := hcontra
              have hy_item : y = item := by
                have h1 : σ ⟨i, hi⟩ = item := (hord ⟨i, hi⟩).symm
                rw [← hy_eq, σ.apply_symm_apply] at h1
                exact h1
              exact hitem_not_S0 (hy_item ▸ hy)
            have himg_eq :
                (item :: (firstFPTASBacktrackList pHat zMin zMax ord width rest i (t - 1)
                  dPrev aPrev r').val).toFinset.image σ.symm =
                  insert ⟨i, hi⟩ (S0.image σ.symm) := by
              rw [List.toFinset_cons, Finset.image_insert]
              have hsym : σ.symm item = ⟨i, hi⟩ := by
                have h1 : item = σ ⟨i, hi⟩ := hord ⟨i, hi⟩
                rw [h1, σ.symm_apply_apply]
              rw [hsym]
            refine ⟨hnodup', ?_, ?_, ?_⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact ⟨i, Nat.lt_succ_self i, hi, rfl⟩
              · obtain ⟨j, hj, hjn, rfl⟩ := hmem x hx'
                exact ⟨j, by omega, hjn, rfl⟩
            · rw [himg_eq, mem_firstDPStates_iff]
              let Sprev := S0.image σ.symm
              have hcc_prev : (I.permute σ).currentColorCount i Sprev = aPrev := by
                simpa [Iσ, Sprev] using hstate.2.2.2.1
              have ha_cur :
                  I.resetColorOrd ord i hi aPrev =
                    (I.permute σ).colorCount Sprev ((I.permute σ).color ⟨i, hi⟩) := by
                rw [resetColorOrd_eq I σ ord hord i hi aPrev, ← hcc_prev,
                  ← (I.permute σ).currentColorCount_succ_of_monotone hmono hi hstate.1,
                  (I.permute σ).currentColorCount_succ hi]
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · intro j hj
                rcases Finset.mem_insert.mp hj with rfl | hj'
                · exact Nat.lt_succ_self i
                · exact Nat.lt_trans (hstate.1 j hj') (Nat.lt_succ_self i)
              · rw [Finset.card_insert_of_notMem himg_not, hstate.2.1]
                omega
              · rw [withProfit_maxColorCount, (I.permute σ).maxColorCount_insert_eq himg_not]
                have hmc_prev : (I.permute σ).maxColorCount Sprev = dPrev := by
                  simpa [Iσ, Sprev, withProfit_maxColorCount] using hstate.2.2.1
                rw [hmc_prev, ← ha_cur]
                exact hd_eq
              · simp only [withProfit_currentColorCount]
                rw [(I.permute σ).currentColorCount_succ hi,
                  (I.permute σ).colorCount_insert_of_eq himg_not, ← ha_cur]
                exact ha_eq
              · rw [totalProfit_insert _ himg_not]
                have hprof_prev : Iσ.totalProfit Sprev = zMin + (r' : ℤ) := hstate.2.2.2.2
                have hp_item : Iσ.profit ⟨i, hi⟩ = pHat item := by
                  simp [Iσ, item, hord ⟨i, hi⟩]
                have hr'_int : zMin + (r' : ℤ) = z' := by
                  have hzl : zMin ≤ z' := hz'.1
                  dsimp only [r', z', item] at hzl ⊢
                  omega
                rw [hprof_prev, hp_item, hr'_int]
                dsimp only [z']
                ring
            · rw [List.toFinset_cons, I.totalWeight_insert hitem_not_S0]
              have hitem_wt : I.weight item = I.weight (ord.get i hi) := rfl
              rw [hw, ← hw_sum, WithTop.coe_add, WithTop.coe_add,
                add_comm (I.weight item : WithTop ℤ), ← hst_w0]
              exact add_le_add hwt (le_of_eq (congrArg _ hitem_wt))

/-! ### Push-Stage Soundness and Completeness -/

/-- Soundness predicate relating stage `i + 1` table entries to stage `i` table entries. -/
@[expose] def StageCellSound {width : ℕ} (pHat : Fin n → ℤ) (zMin zMax : ℤ)
    (ord : SizedArray (Fin n) n) (i : ℕ) (hi : i < n) (st nxt : FirstStage n width) : Prop :=
  ∀ t d a r (ht : t ≤ n) (hd : d ≤ n) (ha : a ≤ nxt.aMax) (hr : r < width),
    let e := nxt.table.get (firstIdx n nxt.aMax width t d a r) (firstIdx_lt ht hd ha hr)
    e.1 < ⊤ →
      ∃ w : ℤ, e.1 = (w : WithTop ℤ) ∧ w ≤ I.capacity ∧
        ∃ take dPrev aPrev, e.2 = some (take, dPrev, aPrev) ∧
          ((take = false ∧
            ∃ (ha0 : aPrev ≤ st.aMax),
              I.resetColorOrd ord i hi aPrev = a ∧
              dPrev = d ∧
              (st.table.get (firstIdx n st.aMax width t d aPrev r)
                (firstIdx_lt ht hd ha0 hr)).1 = (w : WithTop ℤ)) ∨
           (take = true ∧
            1 ≤ t ∧ 1 ≤ a ∧
            ∃ (hd0 : dPrev ≤ n) (ha0 : aPrev ≤ st.aMax),
              let a0 := I.resetColorOrd ord i hi aPrev
              a0 + 1 = a ∧
              dPrev + firstDPSigma a0 dPrev = d ∧
              let item := ord.get i hi
              let z' := (zMin + (r : ℤ)) - pHat item
              ∃ hz' : zMin ≤ z' ∧ z' ≤ zMax ∧ Int.toNat (z' - zMin) < width,
                ∃ w0 : ℤ,
                  (st.table.get
                    (firstIdx n st.aMax width (t - 1) dPrev aPrev (Int.toNat (z' - zMin)))
                    (firstIdx_lt (by omega) hd0 ha0 hz'.2.2)).1 = (w0 : WithTop ℤ) ∧
                  w0 + I.weight item = w))

end ColoredKnapsack

end Papers.arxiv_2609_17713



