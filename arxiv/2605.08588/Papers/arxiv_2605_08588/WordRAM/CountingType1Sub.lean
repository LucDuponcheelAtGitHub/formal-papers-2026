module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyan Akmal, Nick Fischer, "Node-Weighted
   Triangles: Faster and Simpler", arXiv:2605.08588, https://arxiv.org/abs/2605.08588. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08588.Counting
public import Papers.arxiv_2605_08588.WordRAM.CountWeightFix
public import Papers.arxiv_2605_08588.WordRAM.ProcessWeightSub

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Section 4 Counting: Type-1 Building Blocks (`CountingType1Sub`)

Subroutines, register layout, loop invariant `LoopState`, and certified helper execution lemmas for
`CountingType1.code mm`.
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib.WordRAM

theorem posAt_eq {n d : ℕ} {wt' : Fin n → ℕ} {pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (wg : WeightGroups n d wt' pb ub fb sb mem) (k : ℕ) :
    posAt wg k = if hk : k < d then wg.start[k]'(by rw [wg.start_len]; exact hk) else n := rfl

namespace CountingType1

/-! ### 1. Exact Type-1 Slice/Range Mathematical Count -/

/-- Class-level strict tie-broken frequency predicate `i ≺ rIdx`: smaller frequency, breaking ties
by smaller class index (equivalently smaller weight `uniqW[i] < uniqW[rIdx]`). -/
@[expose] def ClassLt {n d : ℕ} {wt' : Fin n → ℕ} {pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (wg : WeightGroups n d wt' pb ub fb sb mem) (rIdx i : ℕ) : Prop :=
  ∃ (hi : i < d) (hr : rIdx < d),
    wg.freq[i]'(by rw [wg.freq_len]; exact hi) < wg.freq[rIdx]'(by rw [wg.freq_len]; exact hr) ∨
    (wg.freq[i]'(by rw [wg.freq_len]; exact hi) =
      wg.freq[rIdx]'(by rw [wg.freq_len]; exact hr) ∧ i < rIdx)

theorem classLt_iff_freqLt {n d : ℕ} {wt' : Fin n → ℕ} {pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (wg : WeightGroups n d wt' pb ub fb sb mem) {rIdx i : ℕ} (hr : rIdx < d) (hi : i < d) :
    ClassLt wg rIdx i ↔
      freqLt wt' (wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi))
        (wg.uniqW[rIdx]'(by rw [wg.uniqW_len]; exact hr)) := by
  have hfI := wg.freq_eq_weightFreq i hi
  have hfR := wg.freq_eq_weightFreq rIdx hr
  have hlt_iff : wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi) <
      wg.uniqW[rIdx]'(by rw [wg.uniqW_len]; exact hr) ↔ i < rIdx := by
    constructor
    · intro hlt
      by_contra hge
      rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
      · subst heq; exact Nat.lt_irrefl _ hlt
      · have h2 := List.pairwise_iff_getElem.mp wg.uniqW_strict rIdx i
          (by rw [wg.uniqW_len]; exact hr) (by rw [wg.uniqW_len]; exact hi) hgt
        omega
    · intro hlt
      exact List.pairwise_iff_getElem.mp wg.uniqW_strict i rIdx
        (by rw [wg.uniqW_len]; exact hi) (by rw [wg.uniqW_len]; exact hr) hlt
  simp only [ClassLt, freqLt_iff, hfI, hfR, hlt_iff]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hi, hr, h⟩⟩

/-- Exact set of Type-1 ordered triples `(x, y, z)` anchored at class `rIdx` with `y`'s class
lying in `[lo, hi)`. -/
@[expose] noncomputable def batchT1Triples {n d : ℕ} (G : SimpleGraph (Fin n))
    (wt' : Fin n → ℕ) (S : ℕ) {pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (wg : WeightGroups n d wt' pb ub fb sb mem) (rIdx lo hi : ℕ) (hr : rIdx < d) :
    Finset (Fin n × Fin n × Fin n) :=
  let _ := Classical.decRel G.Adj
  let _ := Classical.decPred fun y : Fin n =>
    ∃ i', lo ≤ i' ∧ i' < hi ∧ ClassLt wg rIdx i' ∧
      ∃ hi' : i' < d, wt' y = wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi')
  Finset.univ.filter fun p : Fin n × Fin n × Fin n =>
    G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.1 p.2.2 ∧
    wt' p.1 = wg.uniqW[rIdx]'(by rw [wg.uniqW_len]; exact hr) ∧
    (∃ i', lo ≤ i' ∧ i' < hi ∧ ClassLt wg rIdx i' ∧
      ∃ hi' : i' < d, wt' p.2.1 = wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi')) ∧
    wt' p.1 + wt' p.2.1 + wt' p.2.2 = S ∧
    wt' p.2.1 ≠ wt' p.2.2 ∧ wt' p.2.2 ≠ wt' p.1

/-- Count of Type-1 ordered triples anchored at `rIdx` with `y`'s class in `[lo, hi)`. -/
@[expose] noncomputable def t1Count {n d : ℕ} (G : SimpleGraph (Fin n))
    (wt' : Fin n → ℕ) (S : ℕ) {pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (wg : WeightGroups n d wt' pb ub fb sb mem) (rIdx lo hi : ℕ) (hr : rIdx < d) : ℕ :=
  (batchT1Triples G wt' S wg rIdx lo hi hr).card

theorem t1Count_eq {n d : ℕ} (G : SimpleGraph (Fin n))
    (wt' : Fin n → ℕ) (S : ℕ) {pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (wg : WeightGroups n d wt' pb ub fb sb mem) (rIdx lo hi : ℕ) (hr : rIdx < d) :
    t1Count G wt' S wg rIdx lo hi hr = (batchT1Triples G wt' S wg rIdx lo hi hr).card := rfl

theorem batchT1Triples_eq {n d : ℕ} (G : SimpleGraph (Fin n))
    (wt' : Fin n → ℕ) (S : ℕ) {pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (wg : WeightGroups n d wt' pb ub fb sb mem) (rIdx lo hi : ℕ) (hr : rIdx < d) :
    batchT1Triples G wt' S wg rIdx lo hi hr =
      (let _ := Classical.decRel G.Adj
      let _ := Classical.decPred fun y : Fin n =>
        ∃ i', lo ≤ i' ∧ i' < hi ∧ ClassLt wg rIdx i' ∧
          ∃ hi' : i' < d, wt' y = wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi')
      Finset.univ.filter fun p : Fin n × Fin n × Fin n =>
        G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.1 p.2.2 ∧
        wt' p.1 = wg.uniqW[rIdx]'(by rw [wg.uniqW_len]; exact hr) ∧
        (∃ i', lo ≤ i' ∧ i' < hi ∧ ClassLt wg rIdx i' ∧
          ∃ hi' : i' < d, wt' p.2.1 = wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi')) ∧
        wt' p.1 + wt' p.2.1 + wt' p.2.2 = S ∧
        wt' p.2.1 ≠ wt' p.2.2 ∧ wt' p.2.2 ≠ wt' p.1) := rfl

theorem t1Count_le {n d : ℕ} (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ) (S : ℕ)
    {pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (wg : WeightGroups n d wt' pb ub fb sb mem) (rIdx lo hi : ℕ) (hr : rIdx < d) :
    t1Count G wt' S wg rIdx lo hi hr ≤ n * n * n := by
  classical
  have h1 : (batchT1Triples G wt' S wg rIdx lo hi hr).card ≤
      (Finset.univ : Finset (Fin n × Fin n × Fin n)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  simpa [t1Count, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.mul_assoc] using h1

theorem t1Count_self {n d : ℕ} (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ) (S : ℕ)
    {pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (wg : WeightGroups n d wt' pb ub fb sb mem) (rIdx i : ℕ) (hr : rIdx < d) :
    t1Count G wt' S wg rIdx i i hr = 0 := by
  classical
  unfold t1Count batchT1Triples
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  rcases hp with ⟨_, _, _, _, ⟨i', h1, h2, _⟩, _⟩
  omega

theorem t1Count_split {n d : ℕ} (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ) (S : ℕ)
    {pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (wg : WeightGroups n d wt' pb ub fb sb mem) (rIdx lo mid hi : ℕ) (hr : rIdx < d)
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    t1Count G wt' S wg rIdx lo hi hr =
      t1Count G wt' S wg rIdx lo mid hr + t1Count G wt' S wg rIdx mid hi hr := by
  classical
  unfold t1Count
  have hunion : batchT1Triples G wt' S wg rIdx lo hi hr =
      batchT1Triples G wt' S wg rIdx lo mid hr ∪ batchT1Triples G wt' S wg rIdx mid hi hr := by
    ext p
    simp only [batchT1Triples, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a1, a2, a3, a4, ⟨i', hi1, hi2, hiCl, hiD, hwt⟩, a6, a7, a8⟩
      by_cases hm : i' < mid
      · left; exact ⟨a1, a2, a3, a4, ⟨i', hi1, hm, hiCl, hiD, hwt⟩, a6, a7, a8⟩
      · right; exact ⟨a1, a2, a3, a4, ⟨i', by omega, hi2, hiCl, hiD, hwt⟩, a6, a7, a8⟩
    · rintro (⟨a1, a2, a3, a4, ⟨i', hi1, hi2, hiCl, hiD, hwt⟩, a6, a7, a8⟩ |
        ⟨a1, a2, a3, a4, ⟨i', hi1, hi2, hiCl, hiD, hwt⟩, a6, a7, a8⟩)
      · exact ⟨a1, a2, a3, a4, ⟨i', hi1, by omega, hiCl, hiD, hwt⟩, a6, a7, a8⟩
      · exact ⟨a1, a2, a3, a4, ⟨i', by omega, hi2, hiCl, hiD, hwt⟩, a6, a7, a8⟩
  have hdisj : Disjoint (batchT1Triples G wt' S wg rIdx lo mid hr)
      (batchT1Triples G wt' S wg rIdx mid hi hr) := by
    rw [Finset.disjoint_left]
    rintro p hp1 hp2
    simp only [batchT1Triples, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    obtain ⟨i1, _, hi1, _, hi1D, hwt1⟩ := hp1.2.2.2.2.1
    obtain ⟨i2, hi2, _, _, hi2D, hwt2⟩ := hp2.2.2.2.2.1
    have hlt : wg.uniqW[i1]'(by rw [wg.uniqW_len]; exact hi1D) <
        wg.uniqW[i2]'(by rw [wg.uniqW_len]; exact hi2D) :=
      List.pairwise_iff_getElem.mp wg.uniqW_strict i1 i2
        (by rw [wg.uniqW_len]; exact hi1D) (by rw [wg.uniqW_len]; exact hi2D) (by omega)
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

theorem t1Count_succ_skip {n d : ℕ} (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ) (S : ℕ)
    {pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (wg : WeightGroups n d wt' pb ub fb sb mem) (rIdx lo i : ℕ) (hr : rIdx < d) (_hloi : lo ≤ i)
    (hnot : ¬ClassLt wg rIdx i) :
    t1Count G wt' S wg rIdx lo (i + 1) hr = t1Count G wt' S wg rIdx lo i hr := by
  classical
  unfold t1Count
  congr 1
  ext p
  simp only [batchT1Triples, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a1, a2, a3, a4, ⟨i', hi1, hi2, hiCl, hiD, hwt⟩, a6, a7, a8⟩
    have hne : i' ≠ i := fun heq => hnot (heq ▸ hiCl)
    exact ⟨a1, a2, a3, a4, ⟨i', hi1, by omega, hiCl, hiD, hwt⟩, a6, a7, a8⟩
  · rintro ⟨a1, a2, a3, a4, ⟨i', hi1, hi2, hiCl, hiD, hwt⟩, a6, a7, a8⟩
    exact ⟨a1, a2, a3, a4, ⟨i', hi1, by omega, hiCl, hiD, hwt⟩, a6, a7, a8⟩

/-- Exact equivalence between `sliceTriCount G wt' wVal S 1 X Y Z` and `t1Count` when `X`, `Y`,
and `Z` are injective enumerations of the `rIdx`-slice, packed `Y`-classes in `[lo, hi)`, and
matched `Z`-classes in `[lo, hi)`. -/
theorem sliceTriCount_eq_t1Count {n d s yLen zLen : ℕ} (G : SimpleGraph (Fin n))
    (wt' : Fin n → ℕ) (S : ℕ) {pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (wg : WeightGroups n d wt' pb ub fb sb mem) (rIdx lo hi : ℕ) (hr : rIdx < d)
    (X : Fin s → Fin n) (Y : Fin yLen → Fin n) (Z : Fin zLen → Fin n)
    (hX_inj : Function.Injective X)
    (hX_mem : ∀ x : Fin n, (∃ a : Fin s, X a = x) ↔
      wt' x = wg.uniqW[rIdx]'(by rw [wg.uniqW_len]; exact hr))
    (hY_inj : Function.Injective Y)
    (hY_mem : ∀ y : Fin n, (∃ b : Fin yLen, Y b = y) ↔
      ∃ i', lo ≤ i' ∧ i' < hi ∧ ClassLt wg rIdx i' ∧
        ∃ hi' : i' < d, wt' y = wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi'))
    (hZ_inj : Function.Injective Z)
    (hZ_mem : ∀ z : Fin n, (∃ c : Fin zLen, Z c = z) ↔
      ∃ i', lo ≤ i' ∧ i' < hi ∧ ClassLt wg rIdx i' ∧
        ∃ hi' : i' < d, wg.uniqW[rIdx]'(by rw [wg.uniqW_len]; exact hr) +
          wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi') + wt' z = S) :
    sliceTriCount G wt' (wg.uniqW[rIdx]'(by rw [wg.uniqW_len]; exact hr)) S 1 X Y Z =
      t1Count G wt' S wg rIdx lo hi hr := by
  classical
  let wVal := wg.uniqW[rIdx]'(by rw [wg.uniqW_len]; exact hr)
  rw [sliceTriCount_eq]
  unfold t1Count batchT1Triples
  refine Finset.card_bij (fun p _ => (X p.1, Y p.2.1, Z p.2.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rcases hp with ⟨hadj1, hadj2, hadj3, hsum, hmode⟩
    rcases hmode with h0 | ⟨hyz, hzw⟩
    · exact absurd h0 (by decide)
    · have hwx : wt' (X p.1) = wVal := (hX_mem (X p.1)).mp ⟨p.1, rfl⟩
      have hwy : ∃ i', lo ≤ i' ∧ i' < hi ∧ ClassLt wg rIdx i' ∧
          ∃ hi' : i' < d, wt' (Y p.2.1) = wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi') :=
        (hY_mem (Y p.2.1)).mp ⟨p.2.1, rfl⟩
      refine ⟨hadj1, hadj2, hadj3, hwx, hwy, ?_, hyz, ?_⟩
      · simpa [hwx] using hsum
      · simpa [hwx] using hzw
  · intro p1 _ p2 _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg (fun q => q.2.1) heq
    have h3 := congrArg (fun q => q.2.2) heq
    exact Prod.ext (hX_inj h1) (Prod.ext (hY_inj h2) (hZ_inj h3))
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨hadj1, hadj2, hadj3, hwx, ⟨i', hlo, hhi, hcl, hi', hwy⟩, hsum, hyz, hzw⟩
    obtain ⟨a, ha⟩ := (hX_mem q.1).mpr hwx
    obtain ⟨b, hb⟩ := (hY_mem q.2.1).mpr ⟨i', hlo, hhi, hcl, hi', hwy⟩
    have hwz : wVal + wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi') + wt' q.2.2 = S := by
      dsimp only [wVal]; omega
    obtain ⟨c, hc⟩ := (hZ_mem q.2.2).mpr ⟨i', hlo, hhi, hcl, hi', hwz⟩
    refine ⟨(a, b, c), ?_, Prod.ext ha (Prod.ext hb hc)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨ha ▸ hb ▸ hadj1, hb ▸ hc ▸ hadj2, ha ▸ hc ▸ hadj3, ?_, Or.inr ⟨?_, ?_⟩⟩
    · rw [hb, hc]; omega
    · rw [hb, hc]; exact hyz
    · rw [hc, ← hwx]; exact hzw

/-! ### 2. Register Layout and Compiled Word-RAM Code -/

/-- Number of caller registers (protocol `0..13`: inputs `0..12`, accumulator `rAcc = 13`,
plus cached constants and scratch `14..31`). -/
abbrev callerRegs : ℕ := 32
/-- Total register count `callerRegs + CountWeightFix.totalRegs r`. -/
abbrev totalRegs (r : ℕ) : ℕ := callerRegs + CountWeightFix.totalRegs r

theorem callerRegs_eq : callerRegs = 32 := rfl

theorem totalRegs_eq (r : ℕ) : totalRegs r = callerRegs + CountWeightFix.totalRegs r := rfl

/-- Protocol register `0`: vertex count `n`. -/
abbrev rN {r : ℕ} : Fin (totalRegs r) := ⟨0, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `1`: adjacency matrix base `adjBase`. -/
abbrev rAdj {r : ℕ} : Fin (totalRegs r) := ⟨1, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `2`: vertex weights base `wtBase`. -/
abbrev rWt {r : ℕ} : Fin (totalRegs r) := ⟨2, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `3`: target triangle weight `S`. -/
abbrev rTarget {r : ℕ} : Fin (totalRegs r) := ⟨3, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `4`: number of distinct weight classes `d`. -/
abbrev rD {r : ℕ} : Fin (totalRegs r) := ⟨4, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `5`: base address of sorted permutation `perm`. -/
abbrev rPerm {r : ℕ} : Fin (totalRegs r) := ⟨5, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `6`: base address of distinct weights `uniqW`. -/
abbrev rUniqW {r : ℕ} : Fin (totalRegs r) := ⟨6, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `7`: base address of frequencies `freq`. -/
abbrev rFreq {r : ℕ} : Fin (totalRegs r) := ⟨7, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `8`: base address of slice offsets `start`. -/
abbrev rStart {r : ℕ} : Fin (totalRegs r) := ⟨8, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `9`: base address of scratch buffer `yBuf`. -/
abbrev rYBuf {r : ℕ} : Fin (totalRegs r) := ⟨9, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `10`: base address of scratch buffer `zBuf`. -/
abbrev rZBuf {r : ℕ} : Fin (totalRegs r) := ⟨10, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `11`: scratch matrix base `matBase`. -/
abbrev rMat {r : ℕ} : Fin (totalRegs r) := ⟨11, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `12`: weight-class index `rIdx < d`. -/
abbrev rR {r : ℕ} : Fin (totalRegs r) := ⟨12, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `13`: Type-1 triangle-count accumulator `rAcc`. -/
abbrev rAcc {r : ℕ} : Fin (totalRegs r) := ⟨13, by unfold totalRegs callerRegs; omega⟩

theorem rN_val {r : ℕ} : (rN (r := r)).val = 0 := rfl
theorem rAdj_val {r : ℕ} : (rAdj (r := r)).val = 1 := rfl
theorem rWt_val {r : ℕ} : (rWt (r := r)).val = 2 := rfl
theorem rTarget_val {r : ℕ} : (rTarget (r := r)).val = 3 := rfl
theorem rD_val {r : ℕ} : (rD (r := r)).val = 4 := rfl
theorem rPerm_val {r : ℕ} : (rPerm (r := r)).val = 5 := rfl
theorem rUniqW_val {r : ℕ} : (rUniqW (r := r)).val = 6 := rfl
theorem rFreq_val {r : ℕ} : (rFreq (r := r)).val = 7 := rfl
theorem rStart_val {r : ℕ} : (rStart (r := r)).val = 8 := rfl
theorem rYBuf_val {r : ℕ} : (rYBuf (r := r)).val = 9 := rfl
theorem rZBuf_val {r : ℕ} : (rZBuf (r := r)).val = 10 := rfl
theorem rMat_val {r : ℕ} : (rMat (r := r)).val = 11 := rfl
theorem rR_val {r : ℕ} : (rR (r := r)).val = 12 := rfl
theorem rAcc_val {r : ℕ} : (rAcc (r := r)).val = 13 := rfl

/-- Constant register `14`: holds `0`. -/
abbrev rZero {r : ℕ} : Fin (totalRegs r) := ⟨14, by unfold totalRegs callerRegs; omega⟩
/-- Constant register `15`: holds `1`. -/
abbrev rOne {r : ℕ} : Fin (totalRegs r) := ⟨15, by unfold totalRegs callerRegs; omega⟩
/-- Cached weight value `w = uniqW[rIdx]`. -/
abbrev rW {r : ℕ} : Fin (totalRegs r) := ⟨16, by unfold totalRegs callerRegs; omega⟩
/-- Cached frequency `f = freq[rIdx]`. -/
abbrev rF {r : ℕ} : Fin (totalRegs r) := ⟨17, by unfold totalRegs callerRegs; omega⟩
/-- Cached greedy-pack capacity `2 * f`. -/
abbrev rTwoF {r : ℕ} : Fin (totalRegs r) := ⟨18, by unfold totalRegs callerRegs; omega⟩
/-- Cached `X` slice base `permBase + start[rIdx]`. -/
abbrev rXBase {r : ℕ} : Fin (totalRegs r) := ⟨19, by unfold totalRegs callerRegs; omega⟩
/-- Outer scan index `i` over `0..d`. -/
abbrev rI {r : ℕ} : Fin (totalRegs r) := ⟨20, by unfold totalRegs callerRegs; omega⟩
/-- Decreasing two-pointer index `j + 1` over `d..0`. -/
abbrev rJP1 {r : ℕ} : Fin (totalRegs r) := ⟨21, by unfold totalRegs callerRegs; omega⟩
/-- Current accumulated length of `yBuf`. -/
abbrev rYLen {r : ℕ} : Fin (totalRegs r) := ⟨22, by unfold totalRegs callerRegs; omega⟩
/-- Current accumulated length of `zBuf`. -/
abbrev rZLen {r : ℕ} : Fin (totalRegs r) := ⟨23, by unfold totalRegs callerRegs; omega⟩
/-- Reg `24`. -/
abbrev rAddr {r : ℕ} : Fin (totalRegs r) := ⟨24, by unfold totalRegs callerRegs; omega⟩
/-- Reg `25`. -/
abbrev rVal {r : ℕ} : Fin (totalRegs r) := ⟨25, by unfold totalRegs callerRegs; omega⟩
/-- Reg `26`. -/
abbrev rTmp {r : ℕ} : Fin (totalRegs r) := ⟨26, by unfold totalRegs callerRegs; omega⟩
/-- Reg `27`. -/
abbrev rSrc {r : ℕ} : Fin (totalRegs r) := ⟨27, by unfold totalRegs callerRegs; omega⟩
/-- Reg `28`. -/
abbrev rDst {r : ℕ} : Fin (totalRegs r) := ⟨28, by unfold totalRegs callerRegs; omega⟩
/-- Reg `29`. -/
abbrev rCnt {r : ℕ} : Fin (totalRegs r) := ⟨29, by unfold totalRegs callerRegs; omega⟩
/-- Reg `30`. -/
abbrev rK {r : ℕ} : Fin (totalRegs r) := ⟨30, by unfold totalRegs callerRegs; omega⟩
/-- Reg `31`. -/
abbrev rWi {r : ℕ} : Fin (totalRegs r) := ⟨31, by unfold totalRegs callerRegs; omega⟩

/-- Disjoint register bank for `CountWeightFix.code mm`. -/
abbrev cwfBank {r : ℕ} (k : Fin (CountWeightFix.totalRegs r)) : Fin (totalRegs r) :=
  ⟨callerRegs + k.val, by unfold totalRegs callerRegs; have := k.isLt; omega⟩

theorem cwfBank_injective {r : ℕ} : Function.Injective (cwfBank (r := r)) := by
  intro a b h; have hv := congrArg Fin.val h; dsimp only [cwfBank] at hv; exact Fin.ext (by omega)

theorem caller_ne_cwfBank {r : ℕ} (i : Fin (totalRegs r)) (hi : i.val < callerRegs)
    (k : Fin (CountWeightFix.totalRegs r)) : cwfBank k ≠ i := by
  intro h; have hv := congrArg Fin.val h; dsimp only [cwfBank] at hv; omega

private def copyBody {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rSrc + rK;
  rVal ← *rAddr;
  rAddr ← rDst + rK;
  *rAddr ← rVal;
  rK ← rK + rOne ]

/-- Copies `rCnt` words from `rSrc` to `rDst`. -/
def copySlice {r : ℕ} : Code .standard (totalRegs r) := ram[
  rK ← #0;
  while rK < rCnt do [ ⟪copyBody⟫ ] ]

private def prepCWF {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪.op (.copy (cwfBank CountWeightFix.rN) rN)⟫;
  ⟪.op (.copy (cwfBank CountWeightFix.rAdj) rAdj)⟫;
  ⟪.op (.copy (cwfBank CountWeightFix.rWt) rWt)⟫;
  ⟪.op (.copy (cwfBank CountWeightFix.rW) rW)⟫;
  ⟪.op (.copy (cwfBank CountWeightFix.rTarget) rTarget)⟫;
  ⟪.op (.copy (cwfBank CountWeightFix.rS) rF)⟫;
  ⟪.op (.copy (cwfBank CountWeightFix.rX) rXBase)⟫;
  ⟪.op (.copy (cwfBank CountWeightFix.rYBase) rYBuf)⟫;
  ⟪.op (.copy (cwfBank CountWeightFix.rYLen) rYLen)⟫;
  ⟪.op (.copy (cwfBank CountWeightFix.rZBase) rZBuf)⟫;
  ⟪.op (.copy (cwfBank CountWeightFix.rZLen) rZLen)⟫;
  ⟪.op (.copy (cwfBank CountWeightFix.rMat) rMat)⟫;
  ⟪.op (.const (cwfBank CountWeightFix.rMode) 1)⟫;
  ⟪.op (.copy (cwfBank CountWeightFix.rAcc) rAcc)⟫ ]

/-- Prepares arguments and calls `CountWeightFix.code mm` in Type-1 counting mode. -/
def callCWF {r : ℕ} (mm : SquareIntMMCallee r) : Code .standard (totalRegs r) := ram[
  ⟪prepCWF⟫;
  ⟪(CountWeightFix.code mm).rename cwfBank⟫;
  ⟪.op (.copy rAcc (cwfBank CountWeightFix.rAcc))⟫ ]

private def decJBody {r : ℕ} : Code .standard (totalRegs r) := ram[
  if rZero < rJP1 then [
    rTmp ← rJP1 - rOne;
    rAddr ← rUniqW + rTmp;
    rVal ← *rAddr;
    rVal ← rWi + rVal;
    if rTarget < rVal then [ rJP1 ← rTmp ] else [ rK ← #0 ]
  ] else [ rK ← #0 ] ]

/-- Decrements two-pointer `rJP1` while `rWi + uniqW[rJP1 - 1] > rTarget`. -/
def decJLoop {r : ℕ} : Code .standard (totalRegs r) := ram[
  rK ← #1;
  while rZero < rK do [ ⟪decJBody⟫ ] ]

private def matchZPrep {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rStart + rTmp;
  rVal ← *rAddr;
  rSrc ← rPerm + rVal;
  rDst ← rZBuf + rZLen;
  rAddr ← rFreq + rTmp;
  rCnt ← *rAddr ]

private def matchZFin {r : ℕ} : Code .standard (totalRegs r) := ram[
  rZLen ← rZLen + rCnt;
  rJP1 ← rTmp ]

private def matchZCopy {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪matchZPrep⟫;
  ⟪copySlice⟫;
  ⟪matchZFin⟫ ]

private def matchZCheck {r : ℕ} : Code .standard (totalRegs r) := ram[
  rTmp ← rJP1 - rOne;
  rAddr ← rUniqW + rTmp;
  rVal ← *rAddr;
  rVal ← rWi + rVal ]

/-- Appends the matching `Z`-class into `zBuf` if `rWi + uniqW[rJP1 - 1] = rTarget`. -/
def matchZ {r : ℕ} : Code .standard (totalRegs r) := ram[
  if rZero < rJP1 then [
    ⟪matchZCheck⟫;
    if rVal = rTarget then [ ⟪matchZCopy⟫ ] else [ rAddr ← rAddr ]
  ] else [ rAddr ← rAddr ] ]

/-- Resets `rYLen` and `rZLen` to `0`. -/
@[expose] def flushReset {r : ℕ} : Code .standard (totalRegs r) := ram[
  rYLen ← #0;
  rZLen ← #0 ]

/-- Flushes `(yBuf, zBuf)` via `callCWF mm` if `rYLen + rCnt > 2 * rF`. -/
@[expose] def flushIfFull {r : ℕ} (mm : SquareIntMMCallee r) : Code .standard (totalRegs r) := ram[
  rTmp ← rYLen + rCnt;
  if rTwoF < rTmp then [
    ⟪callCWF mm⟫;
    ⟪flushReset⟫
  ] else [ rAddr ← rAddr ] ]

/-- Sets source and destination pointers to append weight class `rI` into `yBuf`. -/
@[expose] def copyYPrep {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rStart + rI;
  rVal ← *rAddr;
  rSrc ← rPerm + rVal;
  rDst ← rYBuf + rYLen ]

/-- Advances `rYLen` by `rCnt` and computes `rWi = rW + uniqW[rI]`. -/
@[expose] def copyYAndWi {r : ℕ} : Code .standard (totalRegs r) := ram[
  rYLen ← rYLen + rCnt;
  rAddr ← rUniqW + rI;
  rVal ← *rAddr;
  rWi ← rW + rVal ]

/-- Packs weight class `rI` into `(yBuf, zBuf)`, flushing if full. -/
@[expose] def packAndMatch {r : ℕ} (mm : SquareIntMMCallee r) : Code .standard (totalRegs r) := ram[
  ⟪flushIfFull mm⟫;
  ⟪copyYPrep⟫;
  ⟪copySlice⟫;
  ⟪copyYAndWi⟫;
  ⟪decJLoop⟫;
  ⟪matchZ⟫ ]

/-- Loads frequency `freq[rI]` into `rCnt`. -/
@[expose] def loadCnt {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rFreq + rI;
  rCnt ← *rAddr ]

/-- Processes weight class `rI` iff it strictly precedes `rR` in greedy order. -/
@[expose] def iBranch {r : ℕ} (mm : SquareIntMMCallee r) : Code .standard (totalRegs r) := ram[
  if rCnt < rF then [
    ⟪packAndMatch mm⟫
  ] else [
    if rCnt = rF then [
      if rI < rR then [ ⟪packAndMatch mm⟫ ] else [ rAddr ← rAddr ]
    ] else [ rAddr ← rAddr ]
  ] ]

/-- One outer-loop iteration for weight class `rI`. -/
@[expose] def iBody {r : ℕ} (mm : SquareIntMMCallee r) : Code .standard (totalRegs r) := ram[
  ⟪loadCnt⟫;
  ⟪iBranch mm⟫;
  rI ← rI + rOne ]

/-- Initializes Type-1 counting registers for target class `rR`. -/
@[expose] def setup {r : ℕ} : Code .standard (totalRegs r) := ram[
  rZero ← #0;
  rOne ← #1;
  rAddr ← rUniqW + rR;
  rW ← *rAddr;
  rAddr ← rFreq + rR;
  rF ← *rAddr;
  rTwoF ← rF + rF;
  rAddr ← rStart + rR;
  rVal ← *rAddr;
  rXBase ← rPerm + rVal;
  rI ← #0;
  rJP1 ← rD;
  rYLen ← #0;
  rZLen ← #0 ]

/-- Flushes any remaining packed classes in `(yBuf, zBuf)` via `callCWF mm`. -/
@[expose] def finalFlush {r : ℕ} (mm : SquareIntMMCallee r) : Code .standard (totalRegs r) := ram[
  if rZero < rYLen then [ ⟪callCWF mm⟫ ] else [ rAddr ← rAddr ] ]

/-- Full Type-1 per-weight Word-RAM subroutine calling `CountWeightFix.code mm`. -/
@[expose] def code {r : ℕ} (mm : SquareIntMMCallee r) : Code .standard (totalRegs r) := ram[
  ⟪setup⟫;
  while rI < rD do [ ⟪iBody mm⟫ ];
  ⟪finalFlush mm⟫ ]

theorem flushReset_eq {r : ℕ} :
    (flushReset (r := r)) = ram[ rYLen ← #0; rZLen ← #0 ] := rfl

theorem flushIfFull_eq {r : ℕ} (mm : SquareIntMMCallee r) :
    flushIfFull mm = ram[
      rTmp ← rYLen + rCnt;
      if rTwoF < rTmp then [ ⟪callCWF mm⟫; ⟪flushReset⟫ ] else [ rAddr ← rAddr ] ] := rfl

theorem copyYPrep_eq {r : ℕ} :
    (copyYPrep (r := r)) = ram[
      rAddr ← rStart + rI;
      rVal ← *rAddr;
      rSrc ← rPerm + rVal;
      rDst ← rYBuf + rYLen ] := rfl

theorem copyYAndWi_eq {r : ℕ} :
    (copyYAndWi (r := r)) = ram[
      rYLen ← rYLen + rCnt;
      rAddr ← rUniqW + rI;
      rVal ← *rAddr;
      rWi ← rW + rVal ] := rfl

theorem packAndMatch_eq {r : ℕ} (mm : SquareIntMMCallee r) :
    packAndMatch mm = ram[
      ⟪flushIfFull mm⟫;
      ⟪copyYPrep⟫;
      ⟪copySlice⟫;
      ⟪copyYAndWi⟫;
      ⟪decJLoop⟫;
      ⟪matchZ⟫ ] := rfl

theorem loadCnt_eq {r : ℕ} :
    (loadCnt (r := r)) = ram[ rAddr ← rFreq + rI; rCnt ← *rAddr ] := rfl

theorem iBranch_eq {r : ℕ} (mm : SquareIntMMCallee r) :
    iBranch mm = ram[
      if rCnt < rF then [ ⟪packAndMatch mm⟫ ]
      else [ if rCnt = rF then [ if rI < rR then [ ⟪packAndMatch mm⟫ ] else [ rAddr ← rAddr ] ]
             else [ rAddr ← rAddr ] ] ] := rfl

theorem iBody_eq {r : ℕ} (mm : SquareIntMMCallee r) :
    iBody mm = ram[ ⟪loadCnt⟫; ⟪iBranch mm⟫; rI ← rI + rOne ] := rfl

theorem setup_eq {r : ℕ} :
    (setup (r := r)) = ram[
      rZero ← #0; rOne ← #1;
      rAddr ← rUniqW + rR; rW ← *rAddr;
      rAddr ← rFreq + rR; rF ← *rAddr;
      rTwoF ← rF + rF;
      rAddr ← rStart + rR; rVal ← *rAddr; rXBase ← rPerm + rVal;
      rI ← #0; rJP1 ← rD; rYLen ← #0; rZLen ← #0 ] := rfl

theorem finalFlush_eq {r : ℕ} (mm : SquareIntMMCallee r) :
    finalFlush mm = ram[ if rZero < rYLen then [ ⟪callCWF mm⟫ ] else [ rAddr ← rAddr ] ] := rfl

theorem code_eq {r : ℕ} (mm : SquareIntMMCallee r) :
    code mm = ram[ ⟪setup⟫; while rI < rD do [ ⟪iBody mm⟫ ]; ⟪finalFlush mm⟫ ] := rfl

/-! ### 3. Read-Only Protocol Registers and Helper Lemmas -/

/-- Read-only register invariant for `CountingType1`. -/
structure FixedRegs {r : ℕ}
    (n adjBase wtBase S d permBase uniqWBase freqBase startBase yBufBase zBufBase matBase
      rIdx wVal fVal xBase : ℕ)
    (u : Data (totalRegs r)) : Prop where
  hrN : u.regs rN = n
  hrAdj : u.regs rAdj = adjBase
  hrWt : u.regs rWt = wtBase
  hrT : u.regs rTarget = S
  hrD : u.regs rD = d
  hrPerm : u.regs rPerm = permBase
  hrUW : u.regs rUniqW = uniqWBase
  hrFr : u.regs rFreq = freqBase
  hrSt : u.regs rStart = startBase
  hrYB : u.regs rYBuf = yBufBase
  hrZB : u.regs rZBuf = zBufBase
  hrMat : u.regs rMat = matBase
  hrR : u.regs rR = rIdx
  hr0 : u.regs rZero = 0
  hr1 : u.regs rOne = 1
  hrW : u.regs rW = wVal
  hrF : u.regs rF = fVal
  hr2F : u.regs rTwoF = fVal + fVal
  hrX : u.regs rXBase = xBase

theorem FixedRegs.of_agree {r n adjBase wtBase S d permBase uniqWBase freqBase startBase
    yBufBase zBufBase matBase rIdx wVal fVal xBase : ℕ} {u v : Data (totalRegs r)}
    (h : FixedRegs n adjBase wtBase S d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase u)
    (hag : ∀ k : Fin (totalRegs r),
      (k.val ≤ 12 ∨ (14 ≤ k.val ∧ k.val ≤ 19)) → v.regs k = u.regs k) :
    FixedRegs n adjBase wtBase S d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase v where
  hrN := (hag _ (by simp)).trans h.hrN
  hrAdj := (hag _ (by simp)).trans h.hrAdj
  hrWt := (hag _ (by simp)).trans h.hrWt
  hrT := (hag _ (by simp)).trans h.hrT
  hrD := (hag _ (by simp)).trans h.hrD
  hrPerm := (hag _ (by simp)).trans h.hrPerm
  hrUW := (hag _ (by simp)).trans h.hrUW
  hrFr := (hag _ (by simp)).trans h.hrFr
  hrSt := (hag _ (by simp)).trans h.hrSt
  hrYB := (hag _ (by simp)).trans h.hrYB
  hrZB := (hag _ (by simp)).trans h.hrZB
  hrMat := (hag _ (by simp)).trans h.hrMat
  hrR := (hag _ (by simp)).trans h.hrR
  hr0 := (hag _ (by simp)).trans h.hr0
  hr1 := (hag _ (by simp)).trans h.hr1
  hrW := (hag _ (by simp)).trans h.hrW
  hrF := (hag _ (by simp)).trans h.hrF
  hr2F := (hag _ (by simp)).trans h.hr2F
  hrX := (hag _ (by simp)).trans h.hrX

theorem exec_copySlice {r w src dst cnt : ℕ} (u : Data (totalRegs r))
    (hdisj : src + cnt ≤ dst)
    (hfit : Fits w (dst + cnt + 1))
    (hr1 : u.regs rOne = 1) (hrSrc : u.regs rSrc = src)
    (hrDst : u.regs rDst = dst) (hrCnt : u.regs rCnt = cnt) :
    ∃ v : Data (totalRegs r),
      ExecWithin w copySlice u v (7 * cnt + 3) ∧
      (∀ k : Fin (totalRegs r), k ≠ rAddr → k ≠ rVal → k ≠ rK → v.regs k = u.regs k) ∧
      (∀ t < cnt, v.mem (dst + t) = u.mem (src + t)) ∧
      Modifies (Block.mk dst cnt).footprint u.mem v.mem := by
  let P (k : ℕ) (p : Data (totalRegs r)) : Prop :=
    p.regs rOne = 1 ∧ p.regs rSrc = src ∧ p.regs rDst = dst ∧ p.regs rCnt = cnt ∧
    (∀ r' : Fin (totalRegs r), r' ≠ rAddr → r' ≠ rVal → r' ≠ rK → p.regs r' = u.regs r') ∧
    (∀ t < k, p.mem (dst + t) = u.mem (src + t)) ∧
    Modifies (Block.mk dst cnt).footprint u.mem p.mem
  have hstep : ∀ p, P (p.regs rK) p → p.regs rK < cnt →
      ∃ q, ExecWithin w copyBody p q 5 ∧ P (p.regs rK + 1) q ∧ q.regs rK = p.regs rK + 1 := by
    intro p ⟨hp1, hpS, hpD, hpC, hpReg, hpCopied, hpMod⟩ hk_lt
    set kVal := p.regs rK
    have hpK : p.regs rK = kVal := rfl
    have hfS : Fits w (src + kVal) := hfit.of_le (by omega)
    have hfD : Fits w (dst + kVal) := hfit.of_le (by omega)
    have hfK1 : Fits w (kVal + 1) := hfit.of_le (by omega)
    have hrVal : p.mem (src + kVal) = u.mem (src + kVal) :=
      Modifies.block_iff.mp hpMod (src + kVal) (by dsimp only; omega)
    refine WP.exists_execWithin ?_
    unfold copyBody
    wram_exec [hpS, hpD, hpK, hp1, hfS, hfD, hfK1]
    refine ⟨⟨by wram_simp [hp1], by wram_simp [hpS], by wram_simp [hpD], by wram_simp [hpC],
      fun r' h1 h2 h3 => by wram_simp [hpReg r' h1 h2 h3], fun t ht => ?_, ?_⟩,
      by wram_simp⟩
    · wram_simp [Data.set_mem, Data.write_mem]
      by_cases htk : t = kVal
      · subst htk; simp [Function.update_self, hrVal]
      · rw [Function.update_of_ne (show dst + t ≠ dst + kVal by omega)]
        exact hpCopied t (by omega)
    · rw [Modifies.block_iff]
      intro a ha; dsimp only at ha
      wram_simp [Data.set_mem, Data.write_mem,
        Function.update_of_ne (by omega : a ≠ dst + kVal)]
      exact Modifies.block_iff.mp hpMod a (by dsimp only; omega)
  have hinit : ∃ p0, ExecWithin w (ram[ rK ← #0 ] : Code .standard (totalRegs r)) u p0 1 ∧
      P 0 p0 ∧ p0.regs rK = 0 := by
    refine WP.exists_execWithin ?_; wram_exec []
    exact ⟨⟨by wram_simp [hr1], by wram_simp [hrSrc], by wram_simp [hrDst], by wram_simp [hrCnt],
      fun r' _ _ h3 => by wram_simp [h3], fun _ h => absurd h (Nat.not_lt_zero _),
      Modifies.refl _ _⟩, by wram_simp⟩
  obtain ⟨p0, ep0, hP0, hp0K⟩ := hinit
  have hp0_le : p0.regs rK ≤ cnt := by rw [hp0K]; exact Nat.zero_le _
  obtain ⟨v, ev, hvP, _⟩ :=
    ExecWithin.loop_count P (fun _ hp => hp.2.2.2.1) hstep hp0_le (by rw [hp0K]; exact hP0)
  obtain ⟨_, _, _, _, hvReg, hvCopied, hvMod⟩ := hvP
  unfold copySlice
  refine ⟨v, (ep0.seq ev).mono ?_, hvReg, hvCopied, hvMod⟩
  rw [hp0K, Nat.sub_zero]; omega

theorem exec_callCWF {r w n adjBase wtBase S d permBase uniqWBase freqBase startBase
    yBufBase zBufBase matBase rIdx wVal fVal xBase yLen zLen maxW : ℕ}
    (mm : SquareIntMMCallee r) (u : Data (totalRegs r))
    (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (X : Fin fVal → Fin n) (Y : Fin yLen → Fin n) (Z : Fin zLen → Fin n)
    (hf : 0 < fVal) (hy_cap : yLen ≤ 2 * fVal)
    (hadj_lt : adjBase + n * n ≤ matBase) (hwt_lt : wtBase + n ≤ matBase)
    (hx_lt : xBase + fVal ≤ matBase) (hy_lt : yBufBase + yLen ≤ matBase)
    (hz_lt : zBufBase + zLen ≤ matBase)
    (hwt_le : ∀ v, wt' v ≤ maxW) (hwVal_le : wVal ≤ maxW)
    (hfit_mat : Fits w (matBase + 3 * (fVal * fVal) + fVal + 2))
    (hfit_wt : Fits w (3 * maxW + 1))
    (hfit_acc : Fits w (u.regs rAcc + fVal * (yLen * zLen)))
    (hw_mm : mm.widthCoeff * Nat.clog 2 (matBase + 3 * (fVal * fVal) + fVal + 2) ≤ w)
    (hFix : FixedRegs n adjBase wtBase S d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase u)
    (huYL : u.regs rYLen = yLen) (huZL : u.regs rZLen = zLen)
    (hmAdj : ∀ a b : Fin n, u.mem (adjBase + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmWt : ∀ v : Fin n, u.mem (wtBase + v.val) = wt' v)
    (hmX : ∀ i : Fin fVal, u.mem (xBase + i.val) = (X i).val)
    (hmY : ∀ j : Fin yLen, u.mem (yBufBase + j.val) = (Y j).val)
    (hmZ : ∀ k : Fin zLen, u.mem (zBufBase + k.val) = (Z k).val) :
    ∃ v : Data (totalRegs r),
      ExecWithin w (callCWF mm) u v
        (2 * ceilDiv zLen fVal * (mm.time fVal + 150 * (fVal * fVal)) + 44) ∧
      (∀ k : Fin (totalRegs r), k.val < callerRegs → k ≠ rAcc → v.regs k = u.regs k) ∧
      v.regs rAcc = u.regs rAcc + sliceTriCount G wt' wVal S 1 X Y Z ∧
      ∀ a < matBase, v.mem a = u.mem a := by
  have hr0 : u.regs 0 = n := hFix.hrN
  have hr1 : u.regs 1 = adjBase := hFix.hrAdj
  have hp : ∃ p, ExecWithin w prepCWF u p 14 ∧
      (∀ k : Fin (totalRegs r), k.val < callerRegs → p.regs k = u.regs k) ∧
      p.regs (cwfBank CountWeightFix.rN) = n ∧
      p.regs (cwfBank CountWeightFix.rAdj) = adjBase ∧
      p.regs (cwfBank CountWeightFix.rWt) = wtBase ∧
      p.regs (cwfBank CountWeightFix.rW) = wVal ∧
      p.regs (cwfBank CountWeightFix.rTarget) = S ∧
      p.regs (cwfBank CountWeightFix.rS) = fVal ∧
      p.regs (cwfBank CountWeightFix.rX) = xBase ∧
      p.regs (cwfBank CountWeightFix.rYBase) = yBufBase ∧
      p.regs (cwfBank CountWeightFix.rYLen) = yLen ∧
      p.regs (cwfBank CountWeightFix.rZBase) = zBufBase ∧
      p.regs (cwfBank CountWeightFix.rZLen) = zLen ∧
      p.regs (cwfBank CountWeightFix.rMat) = matBase ∧
      p.regs (cwfBank CountWeightFix.rMode) = 1 ∧
      p.regs (cwfBank CountWeightFix.rAcc) = u.regs rAcc ∧
      p.mem = u.mem := by
    refine WP.exists_execWithin ?_
    unfold prepCWF
    wram_exec []
    refine ⟨fun k hk => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · simp only [Data.set_regs, Function.update_of_ne (caller_ne_cwfBank k hk _).symm]
    all_goals
      simp only [Data.set_regs, Function.update, Fin.ext_iff, cwfBank, callerRegs]
      simp [hr0, hr1, hFix.hrWt, hFix.hrW, hFix.hrT, hFix.hrF, hFix.hrX,
        hFix.hrYB, huYL, hFix.hrZB, huZL, hFix.hrMat]
  obtain ⟨p, ep, hpReg, hpN, hpAdj, hpWt, hpW, hpT, hpS, hpX, hpYB, hpYL, hpZB, hpZL,
    hpMat, hpMode, hpAcc, hpMem⟩ := hp
  obtain ⟨q_sub, eq_sub, _, _, _, _, _, _, _, _, _, _, _, _, _, hq_acc, hqMem⟩ :=
    CountWeightFix.exec mm (p.comap cwfBank) G wt' X Y Z hf hadj_lt hwt_lt hx_lt hy_lt hz_lt
      hwt_le hwVal_le hfit_mat hfit_wt (by simpa [Data.comap, hpAcc] using hfit_acc) hw_mm
      hpN hpAdj hpWt hpW hpT hpS hpX hpYB hpYL hpZB hpZL hpMat hpMode
      (fun a b => by simpa [Data.comap, hpMem] using hmAdj a b)
      (fun v => by simpa [Data.comap, hpMem] using hmWt v)
      (fun i => by simpa [Data.comap, hpMem] using hmX i)
      (fun j => by simpa [Data.comap, hpMem] using hmY j)
      (fun k => by simpa [Data.comap, hpMem] using hmZ k)
  obtain ⟨q, eq_ren, hq_eq, hq_fr⟩ :=
    ExecWithin.rename_post (Q := fun d => d = q_sub) cwfBank_injective ⟨q_sub, eq_sub, rfl⟩
  have hqAcc : q.regs (cwfBank CountWeightFix.rAcc) =
      u.regs rAcc + sliceTriCount G wt' wVal S 1 X Y Z := by
    change (q.comap cwfBank).regs CountWeightFix.rAcc = _
    rw [hq_eq, hq_acc]; dsimp only [Data.comap]; rw [Function.comp_apply, hpAcc]
  have hf_fin : ∃ v, ExecWithin w
      (.op (.copy rAcc (cwfBank CountWeightFix.rAcc)) : Code .standard (totalRegs r)) q v 1 ∧
      (∀ k : Fin (totalRegs r), k.val < callerRegs → k ≠ rAcc → v.regs k = q.regs k) ∧
      v.regs rAcc = u.regs rAcc + sliceTriCount G wt' wVal S 1 X Y Z ∧
      v.mem = q.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hqAcc]
    exact ⟨fun k hk hne => by wram_simp [hne], by wram_simp [hqAcc], rfl⟩
  obtain ⟨v, ev, hvReg, hvAcc, hvMem⟩ := hf_fin
  have hceilY : ceilDiv yLen fVal ≤ 2 := by
    rw [ceilDiv_eq, Nat.div_le_iff_le_mul_add_pred hf]
    omega
  have hmul : ceilDiv yLen fVal * ceilDiv zLen fVal * (mm.time fVal + 150 * (fVal * fVal)) +
      12 * ceilDiv yLen fVal + 5 ≤
      2 * ceilDiv zLen fVal * (mm.time fVal + 150 * (fVal * fVal)) + 29 := by
    have h1 := Nat.mul_le_mul_right (ceilDiv zLen fVal) hceilY
    have h2 := Nat.mul_le_mul_right (mm.time fVal + 150 * (fVal * fVal)) h1
    omega
  unfold callCWF
  refine ⟨v, (ep.seq (eq_ren.seq ev)).mono (by omega), fun k hk hne => ?_, hvAcc, fun a ha => ?_⟩
  · rw [hvReg k hk hne, hq_fr k (fun k' h => caller_ne_cwfBank k hk k' h), hpReg k hk]
  · rw [hvMem]
    have hq_mem : (q.comap cwfBank).mem a = (p.comap cwfBank).mem a := hq_eq ▸ hqMem a ha
    exact hq_mem.trans (by rw [Data.comap, hpMem])

theorem exec_decJLoop {r w d uniqWBase S wiVal maxW : ℕ}
    (u : Data (totalRegs r)) (uniqW : List ℕ)
    (hUW_len : uniqW.length = d)
    (hUW_holds : Block.HoldsList uniqWBase uniqW u.mem)
    (hUW_le : ∀ j (hj : j < d), uniqW[j]'(by rw [hUW_len]; exact hj) ≤ maxW)
    (hwi_le : wiVal ≤ 2 * maxW)
    (hfit_addr : Fits w (uniqWBase + d + 1)) (hfit_wt : Fits w (3 * maxW + 1))
    (hr0 : u.regs rZero = 0) (hr1 : u.regs rOne = 1) (hrUW : u.regs rUniqW = uniqWBase)
    (hrT : u.regs rTarget = S) (hrWi : u.regs rWi = wiVal)
    (hjP1_le : u.regs rJP1 ≤ d) :
    ∃ (v : Data (totalRegs r)) (jNew : ℕ) (_ : jNew ≤ u.regs rJP1),
      ExecWithin w decJLoop u v (10 * (u.regs rJP1 - jNew) + 13) ∧
      v.regs rJP1 = jNew ∧ v.mem = u.mem ∧
      (∀ k : Fin (totalRegs r), k ≠ rJP1 → k ≠ rTmp → k ≠ rAddr → k ≠ rVal → k ≠ rK →
        v.regs k = u.regs k) ∧
      (∀ j (hj : j < d), jNew ≤ j → j < u.regs rJP1 →
        S < wiVal + uniqW[j]'(by rw [hUW_len]; exact hj)) ∧
      (∀ hj : 0 < jNew, wiVal + uniqW[jNew - 1]'(by rw [hUW_len]; omega) ≤ S) := by
  have hfit1 : Fits w 1 := hfit_addr.of_le (by omega)
  have hinit : ∃ u0, ExecWithin w (ram[ rK ← #1 ] : Code .standard (totalRegs r)) u u0 1 ∧
      u0.regs rK = 1 ∧ u0.regs rJP1 = u.regs rJP1 ∧ u0.mem = u.mem ∧
      (∀ k : Fin (totalRegs r), k ≠ rK → u0.regs k = u.regs k) := by
    refine WP.exists_execWithin ?_
    wram_exec [hfit1]
    exact ⟨by wram_simp, by wram_simp, rfl, fun k hk => by simp [Data.set_regs, hk]⟩
  obtain ⟨u0, eu0, hu0K, hu0JP, hu0Mem, hu0Reg⟩ := hinit
  have hloop : ∀ (jStart : ℕ) (p : Data (totalRegs r)),
      (_ : jStart ≤ d) → p.regs rJP1 = jStart → p.regs rK = 1 → p.mem = u.mem →
      (∀ k : Fin (totalRegs r), k ≠ rJP1 → k ≠ rTmp → k ≠ rAddr → k ≠ rVal → k ≠ rK →
        p.regs k = u.regs k) →
      ∃ (v : Data (totalRegs r)) (jNew : ℕ) (_ : jNew ≤ jStart),
        ExecWithin w (.loop (.lt rZero rK) decJBody) p v (10 * (jStart - jNew) + 12) ∧
        v.regs rJP1 = jNew ∧ v.mem = u.mem ∧
        (∀ k : Fin (totalRegs r), k ≠ rJP1 → k ≠ rTmp → k ≠ rAddr → k ≠ rVal → k ≠ rK →
          v.regs k = u.regs k) ∧
        (∀ j (hj : j < d), jNew ≤ j → j < jStart →
          S < wiVal + uniqW[j]'(by rw [hUW_len]; exact hj)) ∧
        (∀ hj : 0 < jNew, wiVal + uniqW[jNew - 1]'(by rw [hUW_len]; omega) ≤ S) := by
    intro jStart; induction jStart with
    | zero =>
      intro p _ hpJP hpK hpMem hpReg
      have hp0 : p.regs rZero = 0 := by
        rw [hpReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hr0]
      have hcond1 : (Cond.lt rZero rK).Holds p := by simp [Cond.holds_lt, hp0, hpK]
      have hbody : ∃ q, ExecWithin w decJBody p q 8 ∧ q.regs rK = 0 ∧ q.regs rJP1 = 0 ∧
          q.mem = u.mem ∧ (∀ k : Fin (totalRegs r),
            k ≠ rJP1 → k ≠ rTmp → k ≠ rAddr → k ≠ rVal → k ≠ rK → q.regs k = u.regs k) := by
        refine WP.exists_execWithin ?_; unfold decJBody; wram_exec [hp0, hpJP]
        exact ⟨by wram_simp, by wram_simp [hpJP], hpMem, fun k h1 h2 h3 h4 h5 => by
          simp only [Data.set_regs, Function.update_of_ne h5]; exact hpReg k h1 h2 h3 h4 h5⟩
      obtain ⟨q, eq, hqK, hqJP, hqMem, hqReg⟩ := hbody
      have hq0 : q.regs rZero = 0 := by
        rw [hqReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hr0]
      have hcond2 : ¬(Cond.lt rZero rK).Holds q := by simp [Cond.holds_lt, hq0, hqK]
      exact ⟨q, 0, le_rfl, (ExecWithin.loop_iter hcond1 eq (ExecWithin.loop_exit hcond2)).mono
        (by omega), hqJP, hqMem, hqReg, fun _ _ _ h => absurd h (Nat.not_lt_zero _),
        fun h => absurd h (Nat.not_lt_zero _)⟩
    | succ j' ih =>
      intro p hjle hpJP hpK hpMem hpReg
      have hp0 : p.regs rZero = 0 := by
        rw [hpReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hr0]
      have hp1 : p.regs rOne = 1 := by
        rw [hpReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hr1]
      have hpUW : p.regs rUniqW = uniqWBase := by
        rw [hpReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hrUW]
      have hpT : p.regs rTarget = S := by
        rw [hpReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hrT]
      have hpWi : p.regs rWi = wiVal := by
        rw [hpReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hrWi]
      have hcond1 : (Cond.lt rZero rK).Holds p := by simp [Cond.holds_lt, hp0, hpK]
      have hfJ' : Fits w j' := hfit_addr.of_le (by omega)
      have hfAddr : Fits w (uniqWBase + j') := hfit_addr.of_le (by omega)
      have hread : p.mem (uniqWBase + j') = uniqW[j']'(by omega) := by
        rw [hpMem]; exact hUW_holds.get j' (by omega)
      have hfSum : Fits w (wiVal + uniqW[j']'(by omega)) :=
        hfit_wt.of_le (by have := hUW_le j' (by omega); omega)
      by_cases hgt : S < wiVal + uniqW[j']'(by omega)
      · have hbody : ∃ q, ExecWithin w decJBody p q 8 ∧ q.regs rK = 1 ∧ q.regs rJP1 = j' ∧
            q.mem = u.mem ∧ (∀ k : Fin (totalRegs r),
              k ≠ rJP1 → k ≠ rTmp → k ≠ rAddr → k ≠ rVal → k ≠ rK → q.regs k = u.regs k) := by
          refine WP.exists_execWithin ?_; unfold decJBody
          wram_exec [hp0, hp1, hpJP, hpUW, hpWi, hpT, hread, hgt, hfJ', hfAddr, hfSum]
          exact ⟨by wram_simp [hpK], by wram_simp, hpMem, fun k h1 h2 h3 h4 h5 => by
            simp only [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2,
              Function.update_of_ne h3, Function.update_of_ne h4]
            exact hpReg k h1 h2 h3 h4 h5⟩
        obtain ⟨q, eq, hqK, hqJP, hqMem, hqReg⟩ := hbody
        obtain ⟨v, jNew, hjNew_le, ev, hvJP, hvMem, hvReg, hvGt, hvStop⟩ :=
          ih q (by omega) hqJP hqK hqMem hqReg
        refine ⟨v, jNew, by omega, (ExecWithin.loop_iter hcond1 eq ev).mono (by omega),
          hvJP, hvMem, hvReg, fun j hj hlo hhi => ?_, hvStop⟩
        by_cases hjeq : j = j'
        · subst hjeq; exact hgt
        · exact hvGt j hj hlo (by omega)
      · have hbody : ∃ q, ExecWithin w decJBody p q 8 ∧ q.regs rK = 0 ∧ q.regs rJP1 = j' + 1 ∧
            q.mem = u.mem ∧ (∀ k : Fin (totalRegs r),
              k ≠ rJP1 → k ≠ rTmp → k ≠ rAddr → k ≠ rVal → k ≠ rK → q.regs k = u.regs k) := by
          refine WP.exists_execWithin ?_; unfold decJBody
          wram_exec [hp0, hp1, hpJP, hpUW, hpWi, hpT, hread, hgt, hfJ', hfAddr, hfSum]
          exact ⟨by wram_simp, by wram_simp [hpJP], hpMem, fun k h1 h2 h3 h4 h5 => by
            simp only [Data.set_regs, Function.update_of_ne h2, Function.update_of_ne h3,
              Function.update_of_ne h4, Function.update_of_ne h5]
            exact hpReg k h1 h2 h3 h4 h5⟩
        obtain ⟨q, eq, hqK, hqJP, hqMem, hqReg⟩ := hbody
        have hq0 : q.regs rZero = 0 := by
          rw [hqReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hr0]
        have hcond2 : ¬(Cond.lt rZero rK).Holds q := by simp [Cond.holds_lt, hq0, hqK]
        exact ⟨q, j' + 1, le_rfl,
          (ExecWithin.loop_iter hcond1 eq (ExecWithin.loop_exit hcond2)).mono (by omega), hqJP,
            hqMem, hqReg, fun _ _ hlo hhi => by omega,
          fun _ => by simpa only [Nat.add_sub_cancel] using Nat.le_of_not_lt hgt⟩
  obtain ⟨v, jNew, hjle, ev, hvJP, hvMem, hvReg, hvGt, hvStop⟩ :=
    hloop (u.regs rJP1) u0 hjP1_le hu0JP hu0K hu0Mem (fun k _ _ _ _ h5 => hu0Reg k h5)
  unfold decJLoop
  exact ⟨v, jNew, hjle, (eu0.seq ev).mono (by omega), hvJP, hvMem, hvReg, hvGt, hvStop⟩

theorem exec_matchZ {r w n d adjBase wtBase S permBase uniqWBase freqBase startBase
    yBufBase zBufBase matBase rIdx wVal fVal xBase jP1 zLen wiVal maxW : ℕ}
    (u : Data (totalRegs r)) (wt' : Fin n → ℕ)
    (wg : WeightGroups n d wt' permBase uniqWBase freqBase startBase u.mem)
    (hperm_lt : permBase + n ≤ zBufBase)
    (hUW_lt : uniqWBase + d ≤ zBufBase) (hFr_lt : freqBase + d ≤ zBufBase)
    (hSt_lt : startBase + d ≤ zBufBase)
    (hUW_le : ∀ j (hj : j < d), wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj) ≤ maxW)
    (hwi_le : wiVal ≤ 2 * maxW) (hjP1_le : jP1 ≤ d) (hz_bound : zLen + posAt wg jP1 ≤ n)
    (hfit_addr : Fits w (zBufBase + n + 1)) (hfit_wt : Fits w (3 * maxW + 1))
    (hFix : FixedRegs n adjBase wtBase S d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase u)
    (huJP : u.regs rJP1 = jP1) (huZL : u.regs rZLen = zLen) (huWi : u.regs rWi = wiVal) :
    ∃ (v : Data (totalRegs r)) (jNew addedZ : ℕ),
      jNew ≤ jP1 ∧ addedZ + posAt wg jNew ≤ posAt wg jP1 ∧
      ExecWithin w matchZ u v (7 * addedZ + 18) ∧
      v.regs rJP1 = jNew ∧ v.regs rZLen = zLen + addedZ ∧
      (∀ k : Fin (totalRegs r), k.val ≤ 20 ∨ k = rYLen → v.regs k = u.regs k) ∧
      Modifies (Block.mk (zBufBase + zLen) addedZ).footprint u.mem v.mem ∧
      (∀ t < addedZ, v.mem (zBufBase + zLen + t) < n) ∧
      (∀ (j : ℕ) (hj : j < d), j < jP1 →
        wiVal + wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj) = S →
        (∀ hj0 : 0 < jP1, wiVal + wg.uniqW[jP1 - 1]'(by rw [wg.uniqW_len]; omega) ≤ S) →
        j = jP1 - 1 ∧ jNew = j ∧ addedZ = wg.freq[j]'(by rw [wg.freq_len]; exact hj) ∧
        ∀ (off : ℕ), off < wg.freq[j]'(by rw [wg.freq_len]; exact hj) →
          v.mem (zBufBase + zLen + off) =
            u.mem (permBase + (wg.start[j]'(by rw [wg.start_len]; exact hj) + off))) ∧
      (∀ (j : ℕ) (hj : j < d), jNew ≤ j → j < jP1 →
        S ≤ wiVal + wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj)) ∧
      (0 < addedZ → ∃ (j : ℕ) (hj : j < d),
        addedZ = wg.freq[j]'(by rw [wg.freq_len]; exact hj) ∧
        wiVal + wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj) = S ∧
        (∀ t < addedZ, ∃ v0 : Fin n,
          v.mem (zBufBase + zLen + t) = v0.val ∧
          wt' v0 = wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj)) ∧
        (∀ t1 t2, t1 < addedZ → t2 < addedZ →
          v.mem (zBufBase + zLen + t1) = v.mem (zBufBase + zLen + t2) → t1 = t2)) := by
  have hperm_len : wg.perm.length = n := by simpa using wg.perm_perm.length_eq
  have hperm_bound : ∀ p ∈ wg.perm, p < n := fun p hp => List.mem_range.mp (wg.perm_perm.subset hp)
  have huniq_match : ∀ (j : ℕ) (hj : j < d), j < jP1 →
      wiVal + wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj) = S →
      (∀ hj0 : 0 < jP1, wiVal + wg.uniqW[jP1 - 1]'(by rw [wg.uniqW_len]; omega) ≤ S) →
      j = jP1 - 1 := by
    intro j hj hjlt hEq hStop; by_contra hne
    have hlt : j < jP1 - 1 := by omega
    have hst := List.pairwise_iff_getElem.mp wg.uniqW_strict j (jP1 - 1)
      (by rw [wg.uniqW_len]; exact hj) (by rw [wg.uniqW_len]; omega) hlt
    have hle := hStop (by omega); omega
  by_cases hjpos : 0 < jP1
  · let j := jP1 - 1
    have hj_d : j < d := by omega
    have hfJ : Fits w j := hfit_addr.of_le (by omega)
    have hfUW : Fits w (uniqWBase + j) := hfit_addr.of_le (by have := wg.uniqW_len; omega)
    have hreadW : u.mem (uniqWBase + j) = wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj_d) :=
      wg.uniqW_holds.get j (by rw [wg.uniqW_len]; exact hj_d)
    have hfSum : Fits w (wiVal + wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj_d)) :=
      hfit_wt.of_le (by have := hUW_le j hj_d; omega)
    have hchk : ∃ u1, ExecWithin w matchZCheck u u1 4 ∧
        u1.regs rTmp = j ∧ u1.regs rVal = wiVal + wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj_d) ∧
        u1.mem = u.mem ∧
        (∀ k : Fin (totalRegs r), k ≠ rTmp → k ≠ rAddr → k ≠ rVal → u1.regs k = u.regs k) := by
      refine WP.exists_execWithin ?_; unfold matchZCheck
      wram_exec [huJP, hFix.hr1, hFix.hrUW, huWi, hreadW, hfJ, hfUW, hfSum]
      exact ⟨by wram_simp [j], by wram_simp [j, hreadW], rfl, fun k h1 h2 h3 => by
        simp only [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2,
          Function.update_of_ne h3]⟩
    obtain ⟨u1, eu1, h1Tmp, h1Val, h1Mem, h1Reg⟩ := hchk
    have hcond0 : (Cond.lt rZero rJP1).Holds u := by simp [Cond.holds_lt, hFix.hr0, huJP, hjpos]
    by_cases hEq : wiVal + wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj_d) = S
    · let fj := wg.freq[j]'(by rw [wg.freq_len]; exact hj_d)
      let stj := wg.start[j]'(by rw [wg.start_len]; exact hj_d)
      have hpos_step : posAt wg jP1 = stj + fj := by
        have hjp : jP1 = j + 1 := by omega
        rw [hjp, posAt_succ wg hj_d, posAt_eq wg]; simp only [hj_d, ↓reduceDIte]; rfl
      have hpos_j : posAt wg j = stj := by
        rw [posAt_eq wg]; simp only [hj_d, ↓reduceDIte]; rfl
      have hst_fj_le : stj + fj ≤ n := wg.start_add_le j hj_d
      have h1St : u1.regs rStart = startBase := by
        rw [h1Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
          hFix.hrSt]
      have h1Perm : u1.regs rPerm = permBase := by
        rw [h1Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
          hFix.hrPerm]
      have h1ZB : u1.regs rZBuf = zBufBase := by
        rw [h1Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
          hFix.hrZB]
      have h1Fr : u1.regs rFreq = freqBase := by
        rw [h1Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
          hFix.hrFr]
      have h1ZL : u1.regs rZLen = zLen := by
        rw [h1Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), huZL]
      have h1One : u1.regs rOne = 1 := by
        rw [h1Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
          hFix.hr1]
      have h1T : u1.regs rTarget = S := by
        rw [h1Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
          hFix.hrT]
      have hreadSt : u1.mem (startBase + j) = stj := by
        rw [h1Mem]; exact wg.start_holds.get j (by rw [wg.start_len]; exact hj_d)
      have hreadFr : u1.mem (freqBase + j) = fj := by
        rw [h1Mem]; exact wg.freq_holds.get j (by rw [wg.freq_len]; exact hj_d)
      have hz_fj : zLen + fj ≤ n := by
        have := hz_bound; rw [hpos_step] at this; omega
      have hprep : ∃ u2, ExecWithin w matchZPrep u1 u2 6 ∧
          u2.regs rSrc = permBase + stj ∧ u2.regs rDst = zBufBase + zLen ∧
          u2.regs rCnt = fj ∧ u2.mem = u.mem ∧ (∀ k : Fin (totalRegs r),
            k ≠ rAddr → k ≠ rVal → k ≠ rSrc → k ≠ rDst → k ≠ rCnt → u2.regs k = u1.regs k) := by
        have hfStJ : Fits w (startBase + j) := hfit_addr.of_le (by omega)
        have hfPermSt : Fits w (permBase + stj) := hfit_addr.of_le (by omega)
        have hfZBZ : Fits w (zBufBase + zLen) := hfit_addr.of_le (by omega)
        have hfFrJ : Fits w (freqBase + j) := hfit_addr.of_le (by omega)
        refine WP.exists_execWithin ?_; unfold matchZPrep
        wram_exec [h1St, h1Tmp, h1Perm, h1ZB, h1ZL, h1Fr, hreadSt, hreadFr,
          hfStJ, hfPermSt, hfZBZ, hfFrJ]
        exact ⟨by wram_simp, by wram_simp, by wram_simp, h1Mem, fun k h1 h2 h3 h4 h5 => by
          simp only [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2,
            Function.update_of_ne h3, Function.update_of_ne h4, Function.update_of_ne h5]⟩
      obtain ⟨u2, eu2, h2Src, h2Dst, h2Cnt, h2Mem, h2Reg⟩ := hprep
      have h2One : u2.regs rOne = 1 := by
        rw [h2Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h1One]
      obtain ⟨u3, eu3, h3Reg, h3Copied, h3Mod⟩ := exec_copySlice u2 (by omega)
        (hfit_addr.of_le (by omega)) h2One h2Src h2Dst h2Cnt
      have h3ZL : u3.regs rZLen = zLen := by
        rw [h3Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
          h2Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h1ZL]
      have h3Cnt : u3.regs rCnt = fj := by
        rw [h3Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h2Cnt]
      have h3Tmp : u3.regs rTmp = j := by
        rw [h3Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
          h2Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h1Tmp]
      have hfin : ∃ v, ExecWithin w matchZFin u3 v 2 ∧
          v.regs rZLen = zLen + fj ∧ v.regs rJP1 = j ∧ v.mem = u3.mem ∧
          (∀ k : Fin (totalRegs r), k ≠ rZLen → k ≠ rJP1 → v.regs k = u3.regs k) := by
        have hfZLFj : Fits w (zLen + fj) := hfit_addr.of_le (by omega)
        refine WP.exists_execWithin ?_; unfold matchZFin
        wram_exec [h3ZL, h3Cnt, h3Tmp, hfZLFj]
        exact ⟨by wram_simp, by wram_simp, rfl, fun k h1 h2 => by
          simp only [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2]⟩
      obtain ⟨v, ev, hvZL, hvJP, hvMem, hvReg⟩ := hfin
      have hcondEq : (Cond.eq rVal rTarget).Holds u1 := by simp [Cond.holds_eq, h1Val, h1T, hEq]
      have hcopy_exec : ExecWithin w matchZCopy u1 v (7 * fj + 11) := by
        unfold matchZCopy; exact (eu2.seq (eu3.seq ev)).mono (by omega)
      have hbr2 : ExecWithin w
          (.branch (.eq rVal rTarget) matchZCopy (.op (.copy rAddr rAddr))) u1 v (7 * fj + 12) :=
        (ExecWithin.branch_pos hcondEq hcopy_exec).mono (by omega)
      have hbr1 : ExecWithin w matchZ u v (7 * fj + 18) := by
        unfold matchZ; exact (ExecWithin.branch_pos hcond0 (eu1.seq hbr2)).mono (by omega)
      refine ⟨v, j, fj, by omega, by omega, hbr1, hvJP, hvZL, fun k hk => ?_,
        by rw [hvMem, ← h2Mem]; exact h3Mod, fun t ht => ?_, fun j' hj' hj'lt hEq' hStop => ?_,
        fun j' hj' hlo hhi => ?_, fun _ => ⟨j, hj_d, rfl, hEq, fun t ht => ?_,
        fun t1 t2 ht1 ht2 heq => ?_⟩⟩
      · have hneZL : k ≠ rZLen := by intro h; subst h; simp at hk
        have hneJP : k ≠ rJP1 := by intro h; subst h; simp at hk
        have hneA : k ≠ rAddr := by intro h; subst h; simp at hk
        have hneV : k ≠ rVal := by intro h; subst h; simp at hk
        have hneK : k ≠ rK := by intro h; subst h; simp at hk
        have hneSrc : k ≠ rSrc := by intro h; subst h; simp at hk
        have hneDst : k ≠ rDst := by intro h; subst h; simp at hk
        have hneCnt : k ≠ rCnt := by intro h; subst h; simp at hk
        have hneTmp : k ≠ rTmp := by intro h; subst h; simp at hk
        rw [hvReg k hneZL hneJP, h3Reg k hneA hneV hneK,
          h2Reg k hneA hneV hneSrc hneDst hneCnt, h1Reg k hneTmp hneA hneV]
      · rw [hvMem, h3Copied t ht, h2Mem, Nat.add_assoc]
        rw [wg.perm_holds.get (stj + t) (by omega)]
        exact hperm_bound _ (List.getElem_mem _)
      · have hj'eq : j' = j := huniq_match j' hj' hj'lt hEq' hStop
        subst hj'eq; refine ⟨rfl, rfl, rfl, fun off hoff => ?_⟩
        rw [hvMem, h3Copied off hoff, h2Mem, Nat.add_assoc]
      · have hj'eq : j' = j := by omega
        subst hj'eq; omega
      · have hget : v.mem (zBufBase + zLen + t) =
            wg.perm[stj + t]'(by rw [hperm_len]; omega) := by
          rw [hvMem, h3Copied t ht, h2Mem, Nat.add_assoc, wg.perm_holds.get (stj + t) (by omega)]
        obtain ⟨hv, hwt⟩ := wg.slice_wt j hj_d t ht
        exact ⟨⟨wg.perm[stj + t]'(by rw [hperm_len]; omega), hv⟩, hget, hwt⟩
      · have hg1 : v.mem (zBufBase + zLen + t1) =
            wg.perm[stj + t1]'(by rw [hperm_len]; omega) := by
          rw [hvMem, h3Copied t1 ht1, h2Mem, Nat.add_assoc, wg.perm_holds.get (stj + t1) (by omega)]
        have hg2 : v.mem (zBufBase + zLen + t2) =
            wg.perm[stj + t2]'(by rw [hperm_len]; omega) := by
          rw [hvMem, h3Copied t2 ht2, h2Mem, Nat.add_assoc, wg.perm_holds.get (stj + t2) (by omega)]
        rw [hg1, hg2] at heq
        have hinj := List.pairwise_iff_getElem.mp (wg.perm_perm.symm.nodup (@List.nodup_range n))
        by_contra hne
        rcases lt_or_gt_of_ne hne with h12 | h21
        · exact absurd heq (hinj (stj + t1) (stj + t2) (by omega) (by omega) (by omega))
        · exact absurd heq.symm (hinj (stj + t2) (stj + t1) (by omega) (by omega) (by omega))
    · have h1T : u1.regs rTarget = S := by
        rw [h1Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
          hFix.hrT]
      have hcondNe : ¬(Cond.eq rVal rTarget).Holds u1 := by simp [Cond.holds_eq, h1Val, h1T, hEq]
      have hnop : ∃ v,
          ExecWithin w (.op (.copy rAddr rAddr) : Code .standard (totalRegs r)) u1 v 1 ∧
          v.mem = u.mem ∧ (∀ k : Fin (totalRegs r), k ≠ rAddr → v.regs k = u1.regs k) := by
        refine WP.exists_execWithin ?_; wram_exec []
        exact ⟨h1Mem, fun k hk => by simp [Data.set_regs, hk]⟩
      obtain ⟨v, ev, hvMem, hvReg⟩ := hnop
      have hbr2 : ExecWithin w
          (.branch (.eq rVal rTarget) matchZCopy (.op (.copy rAddr rAddr))) u1 v 3 :=
        (ExecWithin.branch_neg hcondNe ev).mono (by omega)
      have hbr1 : ExecWithin w matchZ u v 18 := by
        unfold matchZ; exact (ExecWithin.branch_pos hcond0 (eu1.seq hbr2)).mono (by omega)
      refine ⟨v, jP1, 0, le_rfl, by omega, hbr1,
        by rw [hvReg _ (by simp [Fin.ext_iff]),
          h1Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), huJP],
        by rw [hvReg _ (by simp [Fin.ext_iff]),
          h1Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), huZL,
          Nat.add_zero],
        fun k hk => ?_, hvMem ▸ Modifies.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _),
        fun j' hj' hj'lt hEq' hStop => ?_, fun _ _ hlo hhi => by omega,
        fun h => absurd h (Nat.lt_irrefl _)⟩
      · have hneA : k ≠ rAddr := by intro h; subst h; simp at hk
        have hneTmp : k ≠ rTmp := by intro h; subst h; simp at hk
        have hneV : k ≠ rVal := by intro h; subst h; simp at hk
        rw [hvReg k hneA, h1Reg k hneTmp hneA hneV]
      · have hj'eq : j' = j := huniq_match j' hj' hj'lt hEq' hStop
        subst hj'eq; exact absurd hEq' hEq
  · have hjp0 : jP1 = 0 := by omega
    have hcond0 : ¬(Cond.lt rZero rJP1).Holds u := by simp [Cond.holds_lt, hFix.hr0, huJP, hjp0]
    have hnop : ∃ v,
        ExecWithin w (.op (.copy rAddr rAddr) : Code .standard (totalRegs r)) u v 1 ∧
        v.mem = u.mem ∧ (∀ k : Fin (totalRegs r), k ≠ rAddr → v.regs k = u.regs k) := by
      refine WP.exists_execWithin ?_; wram_exec []
      exact ⟨rfl, fun k hk => by simp [Data.set_regs, hk]⟩
    obtain ⟨v, ev, hvMem, hvReg⟩ := hnop
    have hbr1 : ExecWithin w matchZ u v 18 := by
      unfold matchZ; exact (ExecWithin.branch_neg hcond0 ev).mono (by omega)
    refine ⟨v, 0, 0, by omega, by simp [hjp0, posAt_zero], hbr1,
      by rw [hvReg _ (by simp [Fin.ext_iff]), huJP, hjp0],
      by rw [hvReg _ (by simp [Fin.ext_iff]), huZL, Nat.add_zero],
      fun k hk => hvReg k (by intro h; subst h; simp at hk),
      hvMem ▸ Modifies.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (by omega), fun _ _ _ h => absurd h (by omega),
      fun h => absurd h (Nat.lt_irrefl _)⟩

/-! ### 4. Streaming Greedy-Partition Loop Invariant -/

/-- Streaming greedy-partition loop invariant at outer class index `i`. -/
structure LoopState {r : ℕ}
    (n adjBase wtBase S d permBase uniqWBase freqBase startBase yBufBase zBufBase matBase
      rIdx wVal fVal xBase initAcc : ℕ)
    (hr_lt : rIdx < d) (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ) (xMem : ℕ → ℕ)
    (wg : WeightGroups n d wt' permBase uniqWBase freqBase startBase xMem)
    (i : ℕ) (u : Data (totalRegs r)) : Type where
  hFix : FixedRegs n adjBase wtBase S d permBase uniqWBase freqBase startBase
    yBufBase zBufBase matBase rIdx wVal fVal xBase u
  hMemPres : ∀ a < yBufBase, u.mem a = xMem a
  /-- Starting class index of the current unflushed greedy batch. -/
  batchStart : ℕ
  hBatchLe : batchStart ≤ i
  hAcc : u.regs rAcc = initAcc + t1Count G wt' S wg rIdx 0 batchStart hr_lt
  hjP1_le : u.regs rJP1 ≤ d
  hPtr : ∀ (j : ℕ) (hj : j < d), u.regs rJP1 ≤ j →
    ∀ (i' : ℕ) (hi' : i' < d), i ≤ i' →
      S < wVal + wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi') +
        wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj)
  hyLen_cap : u.regs rYLen ≤ 2 * fVal
  hYValid : ∀ t < u.regs rYLen, u.mem (yBufBase + t) < n
  hYInj : ∀ t1 t2, t1 < u.regs rYLen → t2 < u.regs rYLen →
    u.mem (yBufBase + t1) = u.mem (yBufBase + t2) → t1 = t2
  hYMem : ∀ y : Fin n, (∃ t < u.regs rYLen, u.mem (yBufBase + t) = y.val) ↔
    ∃ i', batchStart ≤ i' ∧ i' < i ∧ ClassLt wg rIdx i' ∧
      ∃ hi' : i' < d, wt' y = wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi')
  hZValid : ∀ t < u.regs rZLen, u.mem (zBufBase + t) < n
  hZInj : ∀ t1 t2, t1 < u.regs rZLen → t2 < u.regs rZLen →
    u.mem (zBufBase + t1) = u.mem (zBufBase + t2) → t1 = t2
  hZMem : ∀ z : Fin n, (∃ t < u.regs rZLen, u.mem (zBufBase + t) = z.val) ↔
    ∃ i', batchStart ≤ i' ∧ i' < i ∧ ClassLt wg rIdx i' ∧
      ∃ hi' : i' < d, wVal + wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi') + wt' z = S
  /-- Cumulative number of `Y`-vertices flushed so far. -/
  flushedY : ℕ
  /-- Cumulative number of `Z`-vertices flushed so far. -/
  flushedZ : ℕ
  /-- Number of mid-loop flushes executed so far. -/
  midFlushes : ℕ
  /-- Upper-bound counter on flushed `Z`-blocks. -/
  flushedZBlocks : ℕ
  hYTotal : flushedY + u.regs rYLen ≤ posAt wg i
  hZTotal : flushedZ + u.regs rZLen + posAt wg (u.regs rJP1) ≤ n
  hFlushY : midFlushes * fVal ≤ flushedY
  hFlushPair : midFlushes = 0 ∨ (midFlushes + 1) * fVal < flushedY + u.regs rYLen
  hZBlocks : flushedZBlocks ≤ flushedZ / fVal + midFlushes

/-- Transports a `LoopState` across an index equality `i = j`. -/
abbrev LoopState.castIdx {r n adjBase wtBase S d permBase uniqWBase freqBase startBase
    yBufBase zBufBase matBase rIdx wVal fVal xBase initAcc : ℕ}
    {hr_lt : rIdx < d} {G : SimpleGraph (Fin n)} {wt' : Fin n → ℕ} {xMem : ℕ → ℕ}
    {wg : WeightGroups n d wt' permBase uniqWBase freqBase startBase xMem}
    {i j : ℕ} {u : Data (totalRegs r)} (h : i = j)
    (hs : LoopState n adjBase wtBase S d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase initAcc hr_lt G wt' xMem wg i u) :
    LoopState n adjBase wtBase S d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase initAcc hr_lt G wt' xMem wg j u :=
  { hs with
    hBatchLe := h ▸ hs.hBatchLe
    hPtr := h ▸ hs.hPtr
    hYMem := h ▸ hs.hYMem
    hZMem := h ▸ hs.hZMem
    hYTotal := h ▸ hs.hYTotal }

theorem LoopState.castIdx_flushedY {r n adjBase wtBase S d permBase uniqWBase freqBase startBase
    yBufBase zBufBase matBase rIdx wVal fVal xBase initAcc : ℕ}
    {hr_lt : rIdx < d} {G : SimpleGraph (Fin n)} {wt' : Fin n → ℕ} {xMem : ℕ → ℕ}
    {wg : WeightGroups n d wt' permBase uniqWBase freqBase startBase xMem}
    {i j : ℕ} {u : Data (totalRegs r)} (h : i = j)
    (hs : LoopState n adjBase wtBase S d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase initAcc hr_lt G wt' xMem wg i u) :
    (hs.castIdx h).flushedY = hs.flushedY := rfl

theorem LoopState.castIdx_flushedZ {r n adjBase wtBase S d permBase uniqWBase freqBase startBase
    yBufBase zBufBase matBase rIdx wVal fVal xBase initAcc : ℕ}
    {hr_lt : rIdx < d} {G : SimpleGraph (Fin n)} {wt' : Fin n → ℕ} {xMem : ℕ → ℕ}
    {wg : WeightGroups n d wt' permBase uniqWBase freqBase startBase xMem}
    {i j : ℕ} {u : Data (totalRegs r)} (h : i = j)
    (hs : LoopState n adjBase wtBase S d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase initAcc hr_lt G wt' xMem wg i u) :
    (hs.castIdx h).flushedZ = hs.flushedZ := rfl

theorem LoopState.castIdx_midFlushes {r n adjBase wtBase S d permBase uniqWBase freqBase startBase
    yBufBase zBufBase matBase rIdx wVal fVal xBase initAcc : ℕ}
    {hr_lt : rIdx < d} {G : SimpleGraph (Fin n)} {wt' : Fin n → ℕ} {xMem : ℕ → ℕ}
    {wg : WeightGroups n d wt' permBase uniqWBase freqBase startBase xMem}
    {i j : ℕ} {u : Data (totalRegs r)} (h : i = j)
    (hs : LoopState n adjBase wtBase S d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase initAcc hr_lt G wt' xMem wg i u) :
    (hs.castIdx h).midFlushes = hs.midFlushes := rfl

theorem LoopState.castIdx_flushedZBlocks {r n adjBase wtBase S d permBase uniqWBase freqBase
    startBase yBufBase zBufBase matBase rIdx wVal fVal xBase initAcc : ℕ}
    {hr_lt : rIdx < d} {G : SimpleGraph (Fin n)} {wt' : Fin n → ℕ} {xMem : ℕ → ℕ}
    {wg : WeightGroups n d wt' permBase uniqWBase freqBase startBase xMem}
    {i j : ℕ} {u : Data (totalRegs r)} (h : i = j)
    (hs : LoopState n adjBase wtBase S d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase initAcc hr_lt G wt' xMem wg i u) :
    (hs.castIdx h).flushedZBlocks = hs.flushedZBlocks := rfl

theorem callCWF_state {r w n adjBase wtBase S d permBase uniqWBase freqBase startBase
    yBufBase zBufBase matBase rIdx wVal fVal xBase initAcc maxW : ℕ}
    (mm : SquareIntMMCallee r) (hr_lt : rIdx < d) (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (xMem : ℕ → ℕ) (wg : WeightGroups n d wt' permBase uniqWBase freqBase startBase xMem)
    (hwVal : wVal = wg.uniqW[rIdx]'(by rw [wg.uniqW_len]; exact hr_lt))
    (hfVal : fVal = wg.freq[rIdx]'(by rw [wg.freq_len]; exact hr_lt))
    (hxBase : xBase = permBase + wg.start[rIdx]'(by rw [wg.start_len]; exact hr_lt))
    (hadj_lt : adjBase + n * n ≤ yBufBase) (hwt_lt : wtBase + n ≤ yBufBase)
    (hperm_lt : permBase + n ≤ yBufBase)
    (hx_lt : xBase + fVal ≤ matBase) (hy_lt : yBufBase + n ≤ matBase)
    (_hz_lt : zBufBase + n ≤ matBase) (hwt_le : ∀ v, wt' v ≤ maxW)
    (hUW_le : ∀ j (hj : j < d), wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj) ≤ maxW)
    (hfit_mat : Fits w (matBase + 3 * (fVal * fVal) + fVal + 2))
    (hfit_wt : Fits w (3 * maxW + 1)) (hfit_acc : Fits w (initAcc + 2 * (n * n * n) + 1))
    (hw_mm : mm.widthCoeff * Nat.clog 2 (matBase + 3 * (fVal * fVal) + fVal + 2) ≤ w)
    (hmAdj : ∀ a b : Fin n, xMem (adjBase + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmWt : ∀ v : Fin n, xMem (wtBase + v.val) = wt' v)
    (iLim : ℕ) (u : Data (totalRegs r))
    (hs : LoopState n adjBase wtBase S d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase initAcc hr_lt G wt' xMem wg iLim u)
    (hyB_le : yBufBase + u.regs rYLen ≤ matBase) (hzB_le : zBufBase + u.regs rZLen ≤ matBase)
    (hy_mem_pres : ∀ a < yBufBase, u.mem a = xMem a) :
    ∃ v : Data (totalRegs r),
      ExecWithin w (callCWF mm) u v
        (2 * ceilDiv (u.regs rZLen) fVal * (mm.time fVal + 150 * (fVal * fVal)) + 44) ∧
      (∀ k : Fin (totalRegs r), k.val < callerRegs → k ≠ rAcc → v.regs k = u.regs k) ∧
      v.regs rAcc = initAcc + t1Count G wt' S wg rIdx 0 iLim hr_lt ∧
      ∀ a < matBase, v.mem a = u.mem a := by
  have hf_pos : 0 < fVal := hfVal ▸ wg.freq_pos rIdx hr_lt
  have hperm_len : wg.perm.length = n := by simpa using wg.perm_perm.length_eq
  have hperm_bound : ∀ p ∈ wg.perm, p < n := fun p hp => List.mem_range.mp (wg.perm_perm.subset hp)
  let Xvec : Fin fVal → Fin n := fun a =>
    ⟨u.mem (xBase + a.val), by
      have ha_lt : a.val < wg.freq[rIdx]'(by rw [wg.freq_len]; exact hr_lt) := by
        rw [← hfVal]; exact a.isLt
      have hx_lt_mem : xBase + a.val < yBufBase := by
        have := wg.start_add_le rIdx hr_lt; omega
      rw [hy_mem_pres _ hx_lt_mem, hxBase, Nat.add_assoc]
      have hget := wg.perm_holds.get (wg.start[rIdx]'(by rw [wg.start_len]; exact hr_lt) + a.val)
        (by rw [hperm_len]; have := wg.start_add_le rIdx hr_lt; omega)
      rw [hget]; exact hperm_bound _ (List.getElem_mem _)⟩
  let Yvec : Fin (u.regs rYLen) → Fin n := fun b =>
    ⟨u.mem (yBufBase + b.val), hs.hYValid b.val b.isLt⟩
  let Zvec : Fin (u.regs rZLen) → Fin n := fun c =>
    ⟨u.mem (zBufBase + c.val), hs.hZValid c.val c.isLt⟩
  have hX_inj : Function.Injective Xvec := by
    intro a1 a2 heq
    have hv := congrArg Fin.val heq
    dsimp only [Xvec] at hv
    have ha1_lt : a1.val < wg.freq[rIdx]'(by rw [wg.freq_len]; exact hr_lt) := by
      rw [← hfVal]; exact a1.isLt
    have ha2_lt : a2.val < wg.freq[rIdx]'(by rw [wg.freq_len]; exact hr_lt) := by
      rw [← hfVal]; exact a2.isLt
    have hx1 : xBase + a1.val < yBufBase := by
      have := wg.start_add_le rIdx hr_lt; omega
    have hx2 : xBase + a2.val < yBufBase := by
      have := wg.start_add_le rIdx hr_lt; omega
    rw [hy_mem_pres _ hx1, hy_mem_pres _ hx2, hxBase, Nat.add_assoc, Nat.add_assoc] at hv
    have h1 := wg.perm_holds.get (wg.start[rIdx]'(by rw [wg.start_len]; exact hr_lt) + a1.val)
      (by rw [hperm_len]; have := wg.start_add_le rIdx hr_lt; omega)
    have h2 := wg.perm_holds.get (wg.start[rIdx]'(by rw [wg.start_len]; exact hr_lt) + a2.val)
      (by rw [hperm_len]; have := wg.start_add_le rIdx hr_lt; omega)
    rw [h1, h2] at hv
    have hinj := List.pairwise_iff_getElem.mp (wg.perm_perm.symm.nodup (@List.nodup_range n))
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact absurd hv (hinj (wg.start[rIdx]'(by rw [wg.start_len]; exact hr_lt) + a1.val)
        (wg.start[rIdx]'(by rw [wg.start_len]; exact hr_lt) + a2.val)
        (by rw [hperm_len]; have := wg.start_add_le rIdx hr_lt; omega)
        (by rw [hperm_len]; have := wg.start_add_le rIdx hr_lt; omega) (by omega))
    · exact absurd hv.symm (hinj (wg.start[rIdx]'(by rw [wg.start_len]; exact hr_lt) + a2.val)
        (wg.start[rIdx]'(by rw [wg.start_len]; exact hr_lt) + a1.val)
        (by rw [hperm_len]; have := wg.start_add_le rIdx hr_lt; omega)
        (by rw [hperm_len]; have := wg.start_add_le rIdx hr_lt; omega) (by omega))
  have hX_mem : ∀ x : Fin n, (∃ a : Fin fVal, Xvec a = x) ↔
      wt' x = wg.uniqW[rIdx]'(by rw [wg.uniqW_len]; exact hr_lt) := by
    intro x; constructor
    · rintro ⟨a, rfl⟩
      have ha_lt : a.val < wg.freq[rIdx]'(by rw [wg.freq_len]; exact hr_lt) := by
        rw [← hfVal]; exact a.isLt
      have hx_lt_mem : xBase + a.val < yBufBase := by
        have := wg.start_add_le rIdx hr_lt; omega
      have hget : u.mem (xBase + a.val) =
          wg.perm[wg.start[rIdx]'(by rw [wg.start_len]; exact hr_lt) + a.val]'(by
            rw [hperm_len]; have := wg.start_add_le rIdx hr_lt; omega) := by
        rw [hy_mem_pres _ hx_lt_mem, hxBase, Nat.add_assoc]
        exact wg.perm_holds.get _ _
      obtain ⟨hv, hwt⟩ := wg.slice_wt rIdx hr_lt a.val ha_lt
      have hfin : Xvec a = ⟨_, hv⟩ := Fin.ext hget
      rw [hfin]; exact hwt
    · intro hwt
      obtain ⟨ir, hir, offr, hoffr, hmemr, hwtr⟩ := wg.exists_pos_of_vertex x
      have hir_eq : ir = rIdx := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := List.pairwise_iff_getElem.mp wg.uniqW_strict ir rIdx
            (by rw [wg.uniqW_len]; exact hir) (by rw [wg.uniqW_len]; exact hr_lt) hlt
          omega
        · have := List.pairwise_iff_getElem.mp wg.uniqW_strict rIdx ir
            (by rw [wg.uniqW_len]; exact hr_lt) (by rw [wg.uniqW_len]; exact hir) hgt
          omega
      subst hir_eq
      refine ⟨⟨offr, hfVal ▸ hoffr⟩, Fin.ext ?_⟩
      dsimp only [Xvec]
      have hx_lt_mem : xBase + offr < yBufBase := by
        have := wg.start_add_le ir hir; omega
      rw [hy_mem_pres _ hx_lt_mem, hxBase, Nat.add_assoc]; exact hmemr
  have hY_inj : Function.Injective Yvec := fun b1 b2 h => Fin.ext
    (hs.hYInj b1.val b2.val b1.isLt b2.isLt (congrArg Fin.val h))
  have hZ_inj : Function.Injective Zvec := fun c1 c2 h => Fin.ext
    (hs.hZInj c1.val c2.val c1.isLt c2.isLt (congrArg Fin.val h))
  have hY_mem : ∀ y : Fin n, (∃ b : Fin (u.regs rYLen), Yvec b = y) ↔
      ∃ i', hs.batchStart ≤ i' ∧ i' < iLim ∧ ClassLt wg rIdx i' ∧
        ∃ hi' : i' < d, wt' y = wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi') := fun y => by
    rw [← hs.hYMem y]
    exact ⟨fun ⟨b, hb⟩ => ⟨b.val, b.isLt, congrArg Fin.val hb⟩,
      fun ⟨t, ht, hmem⟩ => ⟨⟨t, ht⟩, Fin.ext hmem⟩⟩
  have hZ_mem : ∀ z : Fin n, (∃ c : Fin (u.regs rZLen), Zvec c = z) ↔
      ∃ i', hs.batchStart ≤ i' ∧ i' < iLim ∧ ClassLt wg rIdx i' ∧
        ∃ hi' : i' < d, wg.uniqW[rIdx]'(by rw [wg.uniqW_len]; exact hr_lt) +
          wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi') + wt' z = S := fun z => by
    rw [← hwVal, ← hs.hZMem z]
    exact ⟨fun ⟨c, hc⟩ => ⟨c.val, c.isLt, congrArg Fin.val hc⟩,
      fun ⟨t, ht, hmem⟩ => ⟨⟨t, ht⟩, Fin.ext hmem⟩⟩
  have hy_le_n : u.regs rYLen ≤ n := by
    have := hs.hYTotal; have := posAt_le_n wg iLim; omega
  have hz_le_n : u.regs rZLen ≤ n := by have := hs.hZTotal; omega
  have hf_le_n : fVal ≤ n := by
    have := wg.start_add_le rIdx hr_lt; omega
  have hacc_le : u.regs rAcc + fVal * (u.regs rYLen * u.regs rZLen) ≤
      initAcc + 2 * (n * n * n) + 1 := by
    have h1 := t1Count_le G wt' S wg rIdx 0 hs.batchStart hr_lt
    have h2 : fVal * (u.regs rYLen * u.regs rZLen) ≤ n * (n * n) :=
      Nat.mul_le_mul hf_le_n (Nat.mul_le_mul hy_le_n hz_le_n)
    have h3 : n * (n * n) = n * n * n := (Nat.mul_assoc n n n).symm
    rw [hs.hAcc]; omega
  obtain ⟨v, ev, hvReg, hvAcc, hvMem⟩ := exec_callCWF mm u G wt' Xvec Yvec Zvec hf_pos
    hs.hyLen_cap (by omega) (by omega) hx_lt hyB_le hzB_le hwt_le (hwVal ▸ hUW_le rIdx hr_lt)
    hfit_mat hfit_wt (hfit_acc.of_le hacc_le) hw_mm hs.hFix rfl rfl
    (fun a b => by
      have ha1 : (a.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n a.isLt
      rw [Nat.add_mul, Nat.one_mul] at ha1
      rw [hy_mem_pres _ (by have := b.isLt; omega)]; exact hmAdj a b)
    (fun wv => by rw [hy_mem_pres _ (by have := wv.isLt; omega)]; exact hmWt wv)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  refine ⟨v, ev, hvReg, ?_, hvMem⟩
  have hst := sliceTriCount_eq_t1Count G wt' S wg rIdx hs.batchStart iLim hr_lt Xvec Yvec Zvec
    hX_inj hX_mem hY_inj hY_mem hZ_inj hZ_mem
  rw [← hwVal] at hst
  rw [hvAcc, hs.hAcc, hst, Nat.add_assoc,
    ← t1Count_split G wt' S wg rIdx 0 hs.batchStart iLim hr_lt (Nat.zero_le _) hs.hBatchLe]

end CountingType1

end Papers.arxiv_2605_08588
