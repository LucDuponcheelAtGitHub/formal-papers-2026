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

public import Papers.arxiv_2605_08588.WordRAM.RealSub

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-RAM Weight Sorting (`RealSort`)

Defines `RealWeightGroups` (the real-weighted analogue of `WeightGroups` storing distinct weights
`.inr (uniqW[i])` alongside natural word permutation/frequency/start arrays) and the certified
16-register `Algebraic.real` routine `RealSortAndGroup.code` (`RealSortAndGroup.exec`) for
**Section 4 — Real Weights** (`main.tex:495-499`):

1. **`RealWeightGroups`**: partitions `Fin n` into `d` strictly increasing real weight classes
   with `RealWeightGroups.exists_pos_of_vertex` and `RealWeightGroups.freq_eq_weightFreq`.
2. **`RealSortAndGroup.code`**, **`RealSortAndGroup.exec`**: initializes `perm[i] = .inl i`,
   sorts `perm[0..n)` by exact real weights via `RealCond.rLt` in `O(n^2)` steps, and linearly
   scans with `RealCond.rEq` to populate `uniqW`, `freq`, `start`, and `rD = .inl d` in total
   `≤ 15 * (n * n) + 35 * n + 25` steps, preserving all memory `< workBase`.
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib Cslib.GenericRAM

/-! ### 1. Real-Weighted Partition Specification (`RealWeightGroups`) -/

/-- Exact postcondition of `RealSortAndGroup.code`: `perm`, `freq`, `start` (word arrays) and
`uniqW` (exact real array) partition `Fin n` into `d` strictly increasing weight classes. -/
structure RealWeightGroups (n d : ℕ) (wt : Fin n → ℝ)
    (permBase uniqWBase freqBase startBase : ℕ) (mem : ℕ → ℕ ⊕ ℝ) where
  hd_pos : 1 ≤ d
  hd_le : d ≤ n
  /-- Vertex permutation sorting `Fin n` by weight. -/
  perm : List ℕ
  perm_perm : perm.Perm (List.range n)
  perm_mem : ∀ (i : ℕ) (hi : i < n),
    mem (permBase + i) = .inl (perm[i]'(by
      have hlen : perm.length = n := by simpa using perm_perm.length_eq
      omega))
  /-- Strictly increasing list of distinct real vertex weights. -/
  uniqW : List ℝ
  uniqW_len : uniqW.length = d
  uniqW_mem : ∀ (i : ℕ) (hi : i < d), mem (uniqWBase + i) = .inr (uniqW[i]'(uniqW_len ▸ hi))
  uniqW_strict : uniqW.Pairwise (· < ·)
  /-- Frequencies of each distinct weight class. -/
  freq : List ℕ
  freq_len : freq.length = d
  freq_mem : ∀ (i : ℕ) (hi : i < d), mem (freqBase + i) = .inl (freq[i]'(freq_len ▸ hi))
  /-- Starting offsets of each weight class in `perm`. -/
  start : List ℕ
  start_len : start.length = d
  start_mem : ∀ (i : ℕ) (hi : i < d), mem (startBase + i) = .inl (start[i]'(start_len ▸ hi))
  freq_pos : ∀ (i : ℕ) (hi : i < d), 1 ≤ freq[i]'(freq_len ▸ hi)
  start_add_le : ∀ (i : ℕ) (hi : i < d), start[i]'(start_len ▸ hi) + freq[i]'(freq_len ▸ hi) ≤ n
  start_zero : start[0]'(by omega) = 0
  start_step : ∀ (i : ℕ) (hi : i + 1 < d),
    start[i + 1]'(by omega) = start[i]'(by omega) + freq[i]'(by omega)
  end_eq : start[d - 1]'(by omega) + freq[d - 1]'(by omega) = n
  slice_wt : ∀ (i : ℕ) (hi : i < d) (off : ℕ) (hoff : off < freq[i]'(freq_len ▸ hi)),
    ∃ (hv : perm[start[i]'(start_len ▸ hi) + off]'(by
        have hlen : perm.length = n := by simpa using perm_perm.length_eq
        have hle := start_add_le i hi
        omega) < n),
      wt ⟨perm[start[i]'(start_len ▸ hi) + off]'(by
        have hlen : perm.length = n := by simpa using perm_perm.length_eq
        have hle := start_add_le i hi
        omega), hv⟩ = uniqW[i]'(uniqW_len ▸ hi)

/-- Every vertex `v : Fin n` appears at a unique weight class `i < d` and slice offset
`off < freq[i]` in `RealWeightGroups`, with `wt v = uniqW[i]`. -/
theorem RealWeightGroups.exists_pos_of_vertex {n d : ℕ} {wt : Fin n → ℝ}
    {permBase uniqWBase freqBase startBase : ℕ} {mem : ℕ → ℕ ⊕ ℝ}
    (G : RealWeightGroups n d wt permBase uniqWBase freqBase startBase mem) (v : Fin n) :
    ∃ (i : ℕ) (hi : i < d) (off : ℕ), off < G.freq[i]'(by rw [G.freq_len]; exact hi) ∧
      mem (permBase + (G.start[i]'(by rw [G.start_len]; exact hi) + off)) = .inl v.val ∧
      wt v = G.uniqW[i]'(by rw [G.uniqW_len]; exact hi) := by
  have hmem : v.val ∈ G.perm := G.perm_perm.mem_iff.mpr (List.mem_range.mpr v.isLt)
  obtain ⟨pos, hpos_lt, hpos_eq⟩ := List.getElem_of_mem hmem
  have hplen : G.perm.length = n := by simpa using G.perm_perm.length_eq
  have hst_len : G.start.length = d := G.start_len
  have hfr_len : G.freq.length = d := G.freq_len
  have huw_len : G.uniqW.length = d := G.uniqW_len
  have hpos_n : pos < n := hplen ▸ hpos_lt
  have hex_slice : ∀ k (hk : k ≤ d) (hk1 : 1 ≤ k),
      pos < G.start[k - 1]'(by omega) + G.freq[k - 1]'(by omega) →
      ∃ (i : ℕ) (hi : i < k),
        G.start[i]'(by omega) ≤ pos ∧ pos < G.start[i]'(by omega) + G.freq[i]'(by omega) := by
    intro k
    induction k with
    | zero => intro _ h1; omega
    | succ k' ih =>
      intro hk _ hlt
      by_cases hk0 : k' = 0
      · subst hk0
        exact ⟨0, by omega, by rw [G.start_zero]; omega, hlt⟩
      · by_cases hlt' : pos < G.start[k']'(by omega)
        · have hstep := G.start_step (k' - 1) (by omega)
          have hsub : k' - 1 + 1 = k' := by omega
          have hstep' : G.start[k']'(by omega) =
              G.start[k' - 1]'(by omega) + G.freq[k' - 1]'(by omega) := by
            simpa only [hsub] using hstep
          obtain ⟨i, hi, h1, h2⟩ := ih (by omega) (by omega) (by omega)
          exact ⟨i, by omega, h1, h2⟩
        · exact ⟨k', by omega, by omega, hlt⟩
  obtain ⟨i, hi, hle, hlt⟩ := hex_slice d le_rfl G.hd_pos (by rw [G.end_eq]; exact hpos_n)
  let off := pos - G.start[i]'(by omega)
  have hoff : off < G.freq[i]'(by omega) := by omega
  have hpos_add : G.start[i]'(by omega) + off = pos := by omega
  obtain ⟨hv, hwt⟩ := G.slice_wt i hi off hoff
  refine ⟨i, hi, off, hoff, ?_, ?_⟩
  · have hget := G.perm_mem pos hpos_n
    rw [hpos_add, hget, hpos_eq]
  · have hv_eq : (⟨G.perm[G.start[i]'(by omega) + off]'(by omega), hv⟩ : Fin n) = v := by
      apply Fin.ext
      simp only [hpos_add, hpos_eq]
    rw [← hv_eq, hwt]

/-- Every vertex in `Fin n` with weight `uniqW[i]` lies in slice `i`, so `freq[i]` equals the
exact frequency `weightFreq wt (uniqW[i])`. -/
theorem RealWeightGroups.freq_eq_weightFreq {n d : ℕ} {wt : Fin n → ℝ}
    {permBase uniqWBase freqBase startBase : ℕ} {mem : ℕ → ℕ ⊕ ℝ}
    (G : RealWeightGroups n d wt permBase uniqWBase freqBase startBase mem)
    (i : ℕ) (hi : i < d) :
    G.freq[i]'(by rw [G.freq_len]; exact hi) =
      weightFreq wt (G.uniqW[i]'(by rw [G.uniqW_len]; exact hi)) := by
  have hplen : G.perm.length = n := by simpa using G.perm_perm.length_eq
  have hst_len : G.start.length = d := G.start_len
  have hfr_len : G.freq.length = d := G.freq_len
  have huw_len : G.uniqW.length = d := G.uniqW_len
  have hnodup : G.perm.Nodup := G.perm_perm.nodup_iff.mpr List.nodup_range
  let f : Fin (G.freq[i]'(by omega)) → Fin n := fun off =>
    ⟨G.perm[G.start[i]'(by omega) + off.val]'(by
        have := G.start_add_le i hi; omega),
      (G.slice_wt i hi off.val off.isLt).1⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hval := congrArg Fin.val hab
    dsimp only [f] at hval
    have heq := (List.Nodup.getElem_inj_iff hnodup).mp hval
    exact Fin.ext (by omega)
  have hcard_eq : (Finset.univ.filter fun v : Fin n => wt v = G.uniqW[i]'(by omega)).card =
      G.freq[i]'(by omega) := by
    have himg : Finset.univ.image f =
        Finset.univ.filter fun v : Fin n => wt v = G.uniqW[i]'(by omega) := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨off, rfl⟩
        exact (G.slice_wt i hi off.val off.isLt).2
      · intro hwt
        obtain ⟨j, hj, off, hoff, hmem_p, hwt_j⟩ := G.exists_pos_of_vertex v
        have hij : j = i := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hlt_w := List.pairwise_iff_getElem.mp G.uniqW_strict j i
              (by omega) (by omega) hlt
            linarith
          · have hlt_w := List.pairwise_iff_getElem.mp G.uniqW_strict i j
              (by omega) (by omega) hgt
            linarith
        subst hij
        refine ⟨⟨off, hoff⟩, Fin.ext ?_⟩
        dsimp only [f]
        have hget := G.perm_mem (G.start[j]'(by omega) + off) (by
          have := G.start_add_le j hj; omega)
        rw [hget] at hmem_p
        exact Sum.inl.inj hmem_p
    rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  exact hcard_eq.symm

/-! ### 2. `RealSortAndGroup`: 16-Register Real-RAM Sorting and Grouping -/

namespace RealSortAndGroup

/-- Protocol register `0`: vertex count `n`. -/
abbrev rN : Fin 16 := 0
/-- Protocol register `1`: base address of real vertex weights. -/
abbrev rWt : Fin 16 := 1
/-- Protocol register `2`: base address of `4 * n`-word workspace (`perm`, `uniqW`, `freq`,
`start`). -/
abbrev rWork : Fin 16 := 2
/-- Protocol register `3`: output count `d` of distinct weight classes. -/
abbrev rD : Fin 16 := 3
/-- Reg `4`. -/ abbrev rUniqW : Fin 16 := 4
/-- Reg `5`. -/ abbrev rFreq : Fin 16 := 5
/-- Reg `6`. -/ abbrev rStart : Fin 16 := 6
/-- Reg `7`. -/ abbrev rOne : Fin 16 := 7
/-- Reg `8`. -/ abbrev rI : Fin 16 := 8
/-- Reg `9`. -/ abbrev rJ : Fin 16 := 9
/-- Reg `10`. -/ abbrev rAddr : Fin 16 := 10
/-- Reg `11`. -/ abbrev rAddr2 : Fin 16 := 11
/-- Reg `12`. -/ abbrev rV : Fin 16 := 12
/-- Reg `13`. -/ abbrev rU : Fin 16 := 13
/-- Reg `14`. -/ abbrev rW : Fin 16 := 14
/-- Reg `15`. -/ abbrev rCurW : Fin 16 := 15

theorem set_regs_eq {r : ℕ} (x : RealData r) (i : Fin r) (v : ℕ ⊕ ℝ) :
    (x.set i v).regs i = v := Function.update_self ..

theorem set_regs_ne {r : ℕ} (x : RealData r) {i j : Fin r} (v : ℕ ⊕ ℝ)
    (h : j ≠ i := by decide) : (x.set i v).regs j = x.regs j := by
  simp [GenericRAM.Data.set, Function.update_of_ne h]

private theorem list_count_set {α : Type*} [DecidableEq α] (a : α) :
    ∀ (l : List α) (k : ℕ) (hk : k < l.length) (v : α),
      (l.set k v).count a + (if l[k] = a then 1 else 0) = l.count a + (if v = a then 1 else 0)
  | [], _, hk, _ => by simp at hk
  | _ :: xs, 0, _, v => by simp only [List.set_cons_zero, List.getElem_cons_zero,
      List.count_cons, beq_iff_eq]; omega
  | _ :: xs, k + 1, hk, v => by
    have ih := list_count_set a xs k (by simp at hk; omega) v
    simp only [List.set_cons_succ, List.getElem_cons_succ, List.count_cons] at ih ⊢
    omega

private theorem list_swap_perm_lt {α : Type*} (l : List α) {i j : ℕ}
    (hij : i < j) (hj : j < l.length) :
    ((l.set i l[j]).set j l[i]).Perm l := by
  classical
  rw [List.perm_iff_count]
  intro a
  have h1 := list_count_set a (l.set i l[j]) j (by simpa using hj) l[i]
  have h2 := list_count_set a l i (by omega) l[j]
  rw [List.getElem_set_ne (Nat.ne_of_lt hij) (by simpa using hj)] at h1
  omega

private theorem list_swap_perm {α : Type*} (l : List α) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) :
    ((l.set i l[j]).set j l[i]).Perm l := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact list_swap_perm_lt l h hj
  · simp [List.set_getElem_self]
  · rw [List.set_comm]
    · exact list_swap_perm_lt l h hi
    · exact (Nat.ne_of_lt h).symm

/-! #### Phase 1: Initialize `perm[i] = .inl i` -/

private def initPermBody : RealCode 16 :=
  .seq (.op (RealOp.wAdd rAddr rWork rI))
  (.seq (.op (.store rAddr rI))
        (.op (RealOp.wAdd rI rI rOne)))

/-- Initializes the identity permutation `perm[i] = i` for `i < n`. -/
def initPermCode : RealCode 16 :=
  .seq (.op (RealOp.wConst rOne 1))
  (.seq (.op (RealOp.wConst rI 0))
        (.loop (RealCond.wLt rI rN) initPermBody))

theorem initPermCode_size : initPermCode.size = 8 := by
  simp only [initPermCode, initPermBody,
    RealCode.size_op, RealCode.size_seq, RealCode.size_loop]

theorem exec_initPerm {w n wtBase workBase : ℕ} (x : RealData 16) (wt : Fin n → ℝ)
    (hn : 1 ≤ n) (hfit : workBase + 4 * n + 2 < 2 ^ w)
    (hrN : x.regs rN = .inl n) (hrWt : x.regs rWt = .inl wtBase)
    (hrWork : x.regs rWork = .inl workBase)
    (_hmWt : ∀ v : Fin n, x.mem (wtBase + v.val) = .inr (wt v)) :
    ∃ x1 : RealData 16, RealExecWithin w initPermCode x x1 (5 * n + 4) ∧
      x1.regs rN = .inl n ∧ x1.regs rWt = .inl wtBase ∧ x1.regs rWork = .inl workBase ∧
      x1.regs rOne = .inl 1 ∧
      (∀ i < n, x1.mem (workBase + i) = .inl i) ∧
      (∀ a, a < workBase ∨ workBase + n ≤ a → x1.mem a = x.mem a) := by
  have h1f : 1 < 2 ^ w := by omega
  have hnf : n < 2 ^ w := by omega
  let x0a := x.set rOne (.inl 1)
  have s0a : RealExecWithin w (.op (RealOp.wConst rOne 1)) x x0a 1 :=
    RealExecWithin.wConst (w := w) x rOne h1f
  let x0 := x0a.set rI (.inl 0)
  have s0b : RealExecWithin w (.op (RealOp.wConst rI 0)) x0a x0 1 :=
    RealExecWithin.wConst (w := w) x0a rI (by omega)
  let Inv : RealData 16 → Prop := fun u =>
    u.regs rN = .inl n ∧ u.regs rWt = .inl wtBase ∧ u.regs rWork = .inl workBase ∧
    u.regs rOne = .inl 1 ∧
    (∃ k : ℕ, k ≤ n ∧ u.regs rI = .inl k ∧
      (∀ i < k, u.mem (workBase + i) = .inl i)) ∧
    (∀ a, a < workBase ∨ workBase + n ≤ a → u.mem a = x.mem a)
  let μ : RealData 16 → ℕ := fun u =>
    n - (match u.regs rI with | .inl k => k | .inr _ => 0)
  have hx0_inv : Inv x0 := by
    refine ⟨?_, ?_, ?_, ?_, ⟨0, Nat.zero_le _, ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
      fun _ _ => rfl⟩
    · dsimp only [x0, x0a]; rw [set_regs_ne, set_regs_ne, hrN]
    · dsimp only [x0, x0a]; rw [set_regs_ne, set_regs_ne, hrWt]
    · dsimp only [x0, x0a]; rw [set_regs_ne, set_regs_ne, hrWork]
    · dsimp only [x0, x0a]; rw [set_regs_ne, set_regs_eq]
    · dsimp only [x0]; rw [set_regs_eq]
  have hbody : ∀ u, Inv u → (RealCond.wLt rI rN).eval w u = some true →
      ∃ y, RealExecWithin w initPermBody u y 3 ∧ Inv y ∧ μ y < μ u := by
    intro u ⟨huN, huWt, huWork, hu1, ⟨k, hkLe, huI, huPerm⟩, huPres⟩ hcond
    have hkf : k < 2 ^ w := by omega
    rw [RealCond.wLt_eval u rI rN huI huN hkf hnf, Option.some.injEq, decide_eq_true_eq] at hcond
    have hk_lt : k < n := hcond
    have hwf : workBase < 2 ^ w := by omega
    have hwkf : workBase + k < 2 ^ w := by omega
    have hk1f : k + 1 < 2 ^ w := by omega
    let u1 := u.set rAddr (.inl (workBase + k))
    have s1 : RealExecWithin w (.op (RealOp.wAdd rAddr rWork rI)) u u1 1 :=
      RealExecWithin.wAdd (w := w) u rAddr rWork rI huWork huI hwf hkf hwkf
    have hu1I : u1.regs rI = .inl k := by dsimp only [u1]; rw [set_regs_ne, huI]
    let u2 := u1.write (workBase + k) (.inl k)
    have s2 : RealExecWithin w (.op (.store rAddr rI)) u1 u2 1 := by
      simpa only [u2, hu1I] using RealExecWithin.store (w := w) u1 rAddr rI
        (by dsimp only [u1]; rw [set_regs_eq]) hwkf
        (by rw [hu1I]; simp [Algebraic.admissible]; omega)
    let u3 := u2.set rI (.inl (k + 1))
    have s3 : RealExecWithin w (.op (RealOp.wAdd rI rI rOne)) u2 u3 1 := by
      have hu2I : u2.regs rI = .inl k := hu1I
      have hu21 : u2.regs rOne = .inl 1 := by
        change u1.regs rOne = .inl 1; dsimp only [u1]; rw [set_regs_ne, hu1]
      exact RealExecWithin.wAdd (w := w) u2 rI rI rOne hu2I hu21 hkf h1f hk1f
    refine ⟨u3, s1.seq (s2.seq s3), ⟨?_, ?_, ?_, ?_, ⟨k + 1, by omega, ?_, ?_⟩, ?_⟩, ?_⟩
    · dsimp only [u3]; rw [set_regs_ne]; change u1.regs rN = .inl n
      dsimp only [u1]; rw [set_regs_ne, huN]
    · dsimp only [u3]; rw [set_regs_ne]; change u1.regs rWt = .inl wtBase
      dsimp only [u1]; rw [set_regs_ne, huWt]
    · dsimp only [u3]; rw [set_regs_ne]; change u1.regs rWork = .inl workBase
      dsimp only [u1]; rw [set_regs_ne, huWork]
    · dsimp only [u3]; rw [set_regs_ne]; change u1.regs rOne = .inl 1
      dsimp only [u1]; rw [set_regs_ne, hu1]
    · dsimp only [u3]; rw [set_regs_eq]
    · intro i hi
      change Function.update u1.mem (workBase + k) (.inl k) (workBase + i) = .inl i
      by_cases hik : i = k
      · subst hik; rw [Function.update_self]
      · rw [Function.update_of_ne (show workBase + i ≠ workBase + k by omega)]
        exact huPerm i (by omega)
    · intro a ha
      change Function.update u1.mem (workBase + k) (.inl k) a = x.mem a
      rw [Function.update_of_ne (show a ≠ workBase + k by rcases ha with h1 | h2 <;> omega)]
      exact huPres a ha
    · dsimp only [μ, u3]; rw [set_regs_eq, huI]; dsimp only
      exact Nat.sub_lt_sub_left hk_lt (Nat.lt_succ_self k)
  have hfalse : ∀ u, Inv u →
      (RealCond.wLt rI rN).eval w u = some true ∨
      (RealCond.wLt rI rN).eval w u = some false := by
    intro u ⟨huN, _, _, _, ⟨k, hkLe, huI, _⟩, _⟩
    rw [RealCond.wLt_eval u rI rN huI huN (by omega) hnf]
    cases decide (k < n) <;> simp
  obtain ⟨x1, ex1, ⟨h1N, h1Wt, h1Work, h11, ⟨k, hkLe, h1I, h1Perm⟩, h1Pres⟩, hcond⟩ :=
    RealExecWithin.loop_invariant (w := w) (T := 3) Inv μ hbody hfalse hx0_inv
  rw [RealCond.wLt_eval x1 rI rN h1I h1N (by omega) hnf, Option.some.injEq,
    decide_eq_false_iff_not, Nat.not_lt] at hcond
  have hk_eq : k = n := Nat.le_antisymm hkLe hcond
  have h1Perm' : ∀ i < n, x1.mem (workBase + i) = .inl i := by rw [← hk_eq]; exact h1Perm
  have hmu : μ x0 = n := by dsimp only [μ, x0]; rw [set_regs_eq]; dsimp only; omega
  have hex : RealExecWithin w initPermCode x x1 (5 * n + 4) := by
    unfold initPermCode
    refine (s0a.seq (s0b.seq ex1)).mono ?_
    rw [hmu]
    omega
  exact ⟨x1, hex, h1N, h1Wt, h1Work, h11, h1Perm', h1Pres⟩

/-! #### Phase 2: Sort `perm[0..n)` by `wt` via Nested Swap Scan (`O(n^2)`) -/

private def sortInnerBody : RealCode 16 :=
  .seq (.op (RealOp.wAdd rAddr2 rWork rJ))
  (.seq (.op (.load rU rAddr2))
  (.seq (.op (RealOp.wAdd rAddr rWt rU))
  (.seq (.op (.load rW rAddr))
  (.seq (.branch (RealCond.rLt rW rCurW)
          (.seq (.op (RealOp.wAdd rAddr rWork rI))
          (.seq (.op (.store rAddr rU))
          (.seq (.op (.store rAddr2 rV))
          (.seq (.op (.copy rV rU))
                (.op (.copy rCurW rW))))))
          (.op (.copy rV rV)))
        (.op (RealOp.wAdd rJ rJ rOne))))))

private def sortOuterBody : RealCode 16 :=
  .seq (.op (RealOp.wAdd rAddr rWork rI))
  (.seq (.op (.load rV rAddr))
  (.seq (.op (RealOp.wAdd rAddr rWt rV))
  (.seq (.op (.load rCurW rAddr))
  (.seq (.op (RealOp.wAdd rJ rI rOne))
  (.seq (.loop (RealCond.wLt rJ rN) sortInnerBody)
        (.op (RealOp.wAdd rI rI rOne)))))))

/-- Sorts the permutation array `perm[0..n)` by nondecreasing real weight. -/
def sortPermCode : RealCode 16 :=
  .seq (.op (RealOp.wConst rI 0))
       (.loop (RealCond.wLt rI rN) sortOuterBody)

theorem sortPermCode_size : sortPermCode.size = 26 := by
  simp only [sortPermCode, sortOuterBody, sortInnerBody,
    RealCode.size_op, RealCode.size_seq, RealCode.size_branch, RealCode.size_loop]

private theorem exec_sortInner {w n wtBase workBase iVal : ℕ} (x : RealData 16)
    (wt : Fin n → ℝ) (perm0 : List ℕ)
    (hi_lt : iVal < n) (hdisj : wtBase + n ≤ workBase)
    (hfit : workBase + 4 * n + 2 < 2 ^ w)
    (hplen : perm0.length = n) (hperm0 : perm0.Perm (List.range n))
    (hmono0 : ∀ (a : ℕ) (ha_lt : a < iVal) (b : ℕ), a < b → ∀ (hb_lt : b < n),
      ∃ (ha : perm0[a]'(hplen ▸ lt_trans ha_lt hi_lt) < n)
        (hb : perm0[b]'(hplen ▸ hb_lt) < n),
        wt ⟨perm0[a]'(hplen ▸ lt_trans ha_lt hi_lt), ha⟩ ≤ wt ⟨perm0[b]'(hplen ▸ hb_lt), hb⟩)
    (hrN : x.regs rN = .inl n) (hrWt : x.regs rWt = .inl wtBase)
    (hrWork : x.regs rWork = .inl workBase) (hr1 : x.regs rOne = .inl 1)
    (hrI : x.regs rI = .inl iVal) (hrJ : x.regs rJ = .inl (iVal + 1))
    (hrV : x.regs rV = .inl (perm0[iVal]'(hplen ▸ hi_lt)))
    (hrCW : x.regs rCurW = .inr (wt ⟨perm0[iVal]'(hplen ▸ hi_lt),
      List.mem_range.mp (hperm0.subset (List.getElem_mem _))⟩))
    (hmPerm : ∀ (k : ℕ) (hk : k < n), x.mem (workBase + k) = .inl (perm0[k]'(hplen ▸ hk)))
    (hmWt : ∀ v : Fin n, x.mem (wtBase + v.val) = .inr (wt v)) :
    ∃ (y : RealData 16) (perm1 : List ℕ) (hpl1 : perm1.length = n),
      RealExecWithin w (.loop (RealCond.wLt rJ rN) sortInnerBody) x y (n * 13 + 2) ∧
      y.regs rN = .inl n ∧ y.regs rWt = .inl wtBase ∧ y.regs rWork = .inl workBase ∧
      y.regs rOne = .inl 1 ∧ y.regs rI = .inl iVal ∧
      perm1.Perm (List.range n) ∧
      (∀ (a : ℕ) (ha_lt : a < iVal + 1) (b : ℕ), a < b → ∀ (hb_lt : b < n),
        ∃ (ha : perm1[a]'(hpl1 ▸ lt_of_lt_of_le ha_lt hi_lt) < n)
          (hb : perm1[b]'(hpl1 ▸ hb_lt) < n),
          wt ⟨perm1[a]'(hpl1 ▸ lt_of_lt_of_le ha_lt hi_lt), ha⟩ ≤
            wt ⟨perm1[b]'(hpl1 ▸ hb_lt), hb⟩) ∧
      (∀ (k : ℕ) (hk : k < n), y.mem (workBase + k) = .inl (perm1[k]'(hpl1 ▸ hk))) ∧
      (∀ a, a < workBase ∨ workBase + n ≤ a → y.mem a = x.mem a) := by
  have h1f : 1 < 2 ^ w := by omega
  have hnf : n < 2 ^ w := by omega
  have hwf : workBase < 2 ^ w := by omega
  have hwtf : wtBase < 2 ^ w := by omega
  have hif : iVal < 2 ^ w := by omega
  have hwif : workBase + iVal < 2 ^ w := by omega
  let Inv : RealData 16 → Prop := fun u =>
    u.regs rN = .inl n ∧ u.regs rWt = .inl wtBase ∧ u.regs rWork = .inl workBase ∧
    u.regs rOne = .inl 1 ∧ u.regs rI = .inl iVal ∧
    (∀ a, a < workBase ∨ workBase + n ≤ a → u.mem a = x.mem a) ∧
    ∃ (jVal : ℕ) (perm : List ℕ) (hpl : perm.length = n) (hj_le : jVal ≤ n),
      iVal + 1 ≤ jVal ∧ u.regs rJ = .inl jVal ∧
      perm.Perm (List.range n) ∧
      (∀ (k : ℕ) (hk : k < n), u.mem (workBase + k) = .inl (perm[k]'(hpl ▸ hk))) ∧
      u.regs rV = .inl (perm[iVal]'(hpl ▸ hi_lt)) ∧
      (∃ hi_p : perm[iVal]'(hpl ▸ hi_lt) < n,
        u.regs rCurW = .inr (wt ⟨perm[iVal]'(hpl ▸ hi_lt), hi_p⟩)) ∧
      (∀ (a : ℕ) (ha_lt : a < iVal) (b : ℕ), a < b → ∀ (hb_lt : b < n),
        ∃ (ha : perm[a]'(hpl ▸ lt_trans ha_lt hi_lt) < n) (hb : perm[b]'(hpl ▸ hb_lt) < n),
          wt ⟨perm[a]'(hpl ▸ lt_trans ha_lt hi_lt), ha⟩ ≤ wt ⟨perm[b]'(hpl ▸ hb_lt), hb⟩) ∧
      (∀ (k : ℕ), iVal < k → ∀ (hk_lt : k < jVal),
        ∃ (hi_p : perm[iVal]'(hpl ▸ hi_lt) < n)
          (hk_p : perm[k]'(hpl ▸ lt_of_lt_of_le hk_lt hj_le) < n),
          wt ⟨perm[iVal]'(hpl ▸ hi_lt), hi_p⟩ ≤
            wt ⟨perm[k]'(hpl ▸ lt_of_lt_of_le hk_lt hj_le), hk_p⟩)
  let μ : RealData 16 → ℕ := fun u =>
    n - (match u.regs rJ with | .inl j => j | .inr _ => 0)
  have hx_inv : Inv x := by
    refine ⟨hrN, hrWt, hrWork, hr1, hrI, fun _ _ => rfl, iVal + 1, perm0, hplen, hi_lt, le_rfl,
      hrJ, hperm0, hmPerm, hrV,
      ⟨List.mem_range.mp (hperm0.subset (List.getElem_mem _)), hrCW⟩,
      hmono0, fun _ h1 h2 => absurd h2 (by omega)⟩
  have hbody : ∀ u, Inv u → (RealCond.wLt rJ rN).eval w u = some true →
      ∃ y, RealExecWithin w sortInnerBody u y 11 ∧ Inv y ∧ μ y < μ u := by
    intro u ⟨huN, huWt, huWork, hu1, huI, huPres,
      jVal, perm, hpl, hj_le, hj_lo, huJ, hpp, hmP, huV, ⟨hip, huCW⟩, hmono, hmin⟩ hcond
    have hjf : jVal < 2 ^ w := by omega
    rw [RealCond.wLt_eval u rJ rN huJ huN hjf hnf, Option.some.injEq, decide_eq_true_eq] at hcond
    have hj_lt : jVal < n := hcond
    have hwjf : workBase + jVal < 2 ^ w := by omega
    have hj1f : jVal + 1 < 2 ^ w := by omega
    let uVal := perm[jVal]'(by rw [hpl]; omega)
    let vVal := perm[iVal]'(by rw [hpl]; omega)
    have hu_lt : uVal < n := List.mem_range.mp (hpp.subset (List.getElem_mem _))
    have huf : uVal < 2 ^ w := by omega
    have hvf : vVal < 2 ^ w := by omega
    have hwtuf : wtBase + uVal < 2 ^ w := by omega
    have hu_wt : u.mem (wtBase + uVal) = .inr (wt ⟨uVal, hu_lt⟩) := by
      rw [huPres _ (Or.inl (by omega))]; exact hmWt ⟨uVal, hu_lt⟩
    let u1 := u.set rAddr2 (.inl (workBase + jVal))
    have s1 : RealExecWithin w (.op (RealOp.wAdd rAddr2 rWork rJ)) u u1 1 :=
      RealExecWithin.wAdd (w := w) u rAddr2 rWork rJ huWork huJ hwf hjf hwjf
    let u2 := u1.set rU (.inl uVal)
    have s2 : RealExecWithin w (.op (.load rU rAddr2)) u1 u2 1 := by
      have hm1 : u1.mem (workBase + jVal) = .inl uVal := hmP jVal hj_lt
      simpa only [u2, hm1] using RealExecWithin.load (w := w) u1 rU rAddr2
        (by dsimp only [u1]; rw [set_regs_eq]) hwjf
        (by rw [hm1]; simp [Algebraic.admissible]; omega)
    let u3 := u2.set rAddr (.inl (wtBase + uVal))
    have s3 : RealExecWithin w (.op (RealOp.wAdd rAddr rWt rU)) u2 u3 1 := by
      have hu2Wt : u2.regs rWt = .inl wtBase := by
        dsimp only [u2, u1]; rw [set_regs_ne, set_regs_ne, huWt]
      have hu2U : u2.regs rU = .inl uVal := by dsimp only [u2]; rw [set_regs_eq]
      exact RealExecWithin.wAdd (w := w) u2 rAddr rWt rU hu2Wt hu2U hwtf huf hwtuf
    let u4 := u3.set rW (.inr (wt ⟨uVal, hu_lt⟩))
    have s4 : RealExecWithin w (.op (.load rW rAddr)) u3 u4 1 := by
      have hm3 : u3.mem (wtBase + uVal) = .inr (wt ⟨uVal, hu_lt⟩) := hu_wt
      simpa only [u4, hm3] using RealExecWithin.load (w := w) u3 rW rAddr
        (by dsimp only [u3]; rw [set_regs_eq]) hwtuf
        (by rw [hm3]; simp [Algebraic.admissible])
    have hu4W : u4.regs rW = .inr (wt ⟨uVal, hu_lt⟩) := by dsimp only [u4]; rw [set_regs_eq]
    have hu4CW : u4.regs rCurW = .inr (wt ⟨vVal, hip⟩) := by
      dsimp only [u4, u3, u2, u1]
      rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huCW]
    have hev_lt : (RealCond.rLt rW rCurW).eval w u4 =
        some (decide (wt ⟨uVal, hu_lt⟩ < wt ⟨vVal, hip⟩)) :=
      RealCond.rLt_eval u4 rW rCurW hu4W hu4CW
    by_cases hlt : wt ⟨uVal, hu_lt⟩ < wt ⟨vVal, hip⟩
    · have hev_t : (RealCond.rLt rW rCurW).eval w u4 = some true := by
        simpa [hlt] using hev_lt
      let u5 := u4.set rAddr (.inl (workBase + iVal))
      have s5 : RealExecWithin w (.op (RealOp.wAdd rAddr rWork rI)) u4 u5 1 := by
        have h4Wk : u4.regs rWork = .inl workBase := by
          dsimp only [u4, u3, u2, u1]
          rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huWork]
        have h4I : u4.regs rI = .inl iVal := by
          dsimp only [u4, u3, u2, u1]
          rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huI]
        exact RealExecWithin.wAdd (w := w) u4 rAddr rWork rI h4Wk h4I hwf hif hwif
      let u6 := u5.write (workBase + iVal) (.inl uVal)
      have s6 : RealExecWithin w (.op (.store rAddr rU)) u5 u6 1 := by
        have h5U : u5.regs rU = .inl uVal := by
          dsimp only [u5, u4, u3, u2]; rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_eq]
        simpa only [u6, h5U] using RealExecWithin.store (w := w) u5 rAddr rU
          (by dsimp only [u5]; rw [set_regs_eq]) hwif
          (by rw [h5U]; simp [Algebraic.admissible]; omega)
      let u7 := u6.write (workBase + jVal) (.inl vVal)
      have s7 : RealExecWithin w (.op (.store rAddr2 rV)) u6 u7 1 := by
        have h6A2 : u6.regs rAddr2 = .inl (workBase + jVal) := by
          change u5.regs rAddr2 = _
          dsimp only [u5, u4, u3, u2, u1]
          rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_eq]
        have h6V : u6.regs rV = .inl vVal := by
          change u5.regs rV = _
          dsimp only [u5, u4, u3, u2, u1]
          rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huV]
        simpa only [u7, h6V] using RealExecWithin.store (w := w) u6 rAddr2 rV h6A2 hwjf
          (by rw [h6V]; simp [Algebraic.admissible]; omega)
      let u8 := u7.set rV (.inl uVal)
      have s8 : RealExecWithin w (.op (.copy rV rU)) u7 u8 1 := by
        have h7U : u7.regs rU = .inl uVal := by
          change u5.regs rU = _
          dsimp only [u5, u4, u3, u2]
          rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_eq]
        simpa only [u8, h7U] using RealExecWithin.copy (w := w) u7 rV rU
          (by rw [h7U]; simp [Algebraic.admissible]; omega)
      let u9 := u8.set rCurW (.inr (wt ⟨uVal, hu_lt⟩))
      have s9 : RealExecWithin w (.op (.copy rCurW rW)) u8 u9 1 := by
        have h8W : u8.regs rW = .inr (wt ⟨uVal, hu_lt⟩) := by
          dsimp only [u8]; rw [set_regs_ne]
          change u5.regs rW = _
          dsimp only [u5, u4]; rw [set_regs_ne, set_regs_eq]
        simpa only [u9, h8W] using RealExecWithin.copy (w := w) u8 rCurW rW
          (by rw [h8W]; simp [Algebraic.admissible])
      have sbranch := RealExecWithin.branch_pos (neg := .op (.copy rV rV)) hev_t
        (s5.seq (s6.seq (s7.seq (s8.seq s9))))
      let u10 := u9.set rJ (.inl (jVal + 1))
      have s10 : RealExecWithin w (.op (RealOp.wAdd rJ rJ rOne)) u9 u10 1 := by
        have h9J : u9.regs rJ = .inl jVal := by
          dsimp only [u9, u8]; rw [set_regs_ne, set_regs_ne]
          change u5.regs rJ = _
          dsimp only [u5, u4, u3, u2, u1]
          rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huJ]
        have h91 : u9.regs rOne = .inl 1 := by
          dsimp only [u9, u8]; rw [set_regs_ne, set_regs_ne]
          change u5.regs rOne = _
          dsimp only [u5, u4, u3, u2, u1]
          rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, hu1]
        exact RealExecWithin.wAdd (w := w) u9 rJ rJ rOne h9J h91 hjf h1f hj1f
      have sfull : RealExecWithin w sortInnerBody u u10 11 :=
        (s1.seq (s2.seq (s3.seq (s4.seq (sbranch.seq s10))))).mono (by omega)
      let perm' := (perm.set iVal uVal).set jVal vVal
      have hpl' : perm'.length = n := by simp [perm', hpl]
      have hpp' : perm'.Perm (List.range n) :=
        (list_swap_perm perm (by omega) (by omega)).trans hpp
      have hpi_eq : perm'[iVal]'(by rw [hpl']; omega) = uVal := by
        dsimp only [perm']; rw [List.getElem_set_ne (by omega), List.getElem_set_self]
      have hpj_eq : perm'[jVal]'(by rw [hpl']; omega) = vVal := by
        dsimp only [perm']; rw [List.getElem_set_self]
      have hp_other : ∀ (k : ℕ) (hk : k < n), k ≠ iVal → k ≠ jVal →
          perm'[k]'(by rw [hpl']; omega) = perm[k]'(by rw [hpl]; omega) := by
        intro k hk hki hkj
        simp [perm', hkj.symm, hki.symm]
      refine ⟨u10, sfull, ⟨?_, ?_, ?_, ?_, ?_, ?_, jVal + 1, perm', hpl', hj_lt, by omega, ?_,
        hpp', ?_, ?_, ⟨by simpa [hpi_eq] using hu_lt, ?_⟩, ?_, ?_⟩, ?_⟩
      · dsimp only [u10, u9, u8]; rw [set_regs_ne, set_regs_ne, set_regs_ne]
        change u5.regs rN = _; dsimp only [u5, u4, u3, u2, u1]
        rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huN]
      · dsimp only [u10, u9, u8]; rw [set_regs_ne, set_regs_ne, set_regs_ne]
        change u5.regs rWt = _; dsimp only [u5, u4, u3, u2, u1]
        rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huWt]
      · dsimp only [u10, u9, u8]; rw [set_regs_ne, set_regs_ne, set_regs_ne]
        change u5.regs rWork = _; dsimp only [u5, u4, u3, u2, u1]
        rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huWork]
      · dsimp only [u10, u9, u8]; rw [set_regs_ne, set_regs_ne, set_regs_ne]
        change u5.regs rOne = _; dsimp only [u5, u4, u3, u2, u1]
        rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, hu1]
      · dsimp only [u10, u9, u8]; rw [set_regs_ne, set_regs_ne, set_regs_ne]
        change u5.regs rI = _; dsimp only [u5, u4, u3, u2, u1]
        rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huI]
      · intro a ha
        change Function.update (Function.update u.mem (workBase + iVal) (.inl uVal))
          (workBase + jVal) (.inl vVal) a = x.mem a
        have hne1 : a ≠ workBase + jVal := by rcases ha with h1 | h2 <;> omega
        have hne2 : a ≠ workBase + iVal := by rcases ha with h1 | h2 <;> omega
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
        exact huPres a ha
      · dsimp only [u10]; rw [set_regs_eq]
      · intro k hk
        change Function.update (Function.update u.mem (workBase + iVal) (.inl uVal))
          (workBase + jVal) (.inl vVal) (workBase + k) = .inl (perm'[k]'(by rw [hpl']; omega))
        by_cases hkj : k = jVal
        · subst hkj; rw [Function.update_self, hpj_eq]
        · rw [Function.update_of_ne (show workBase + k ≠ workBase + jVal by omega)]
          by_cases hki : k = iVal
          · subst hki; rw [Function.update_self, hpi_eq]
          · rw [Function.update_of_ne (show workBase + k ≠ workBase + iVal by omega),
              hp_other k hk hki hkj]
            exact hmP k hk
      · dsimp only [u10, u9, u8]; rw [set_regs_ne, set_regs_ne, set_regs_eq, hpi_eq]
      · dsimp only [u10, u9]; rw [set_regs_ne, set_regs_eq]; simp [hpi_eq]
      · intro a ha b hab hbn
        have ha_eq : perm'[a]'(by rw [hpl']; omega) = perm[a]'(by rw [hpl]; omega) :=
          hp_other a (by omega) (by omega) (by omega)
        by_cases hbi : b = iVal
        · have hb_eq : perm'[b]'(by rw [hpl']; omega) = uVal := by subst hbi; exact hpi_eq
          obtain ⟨ha0, hj0, hle⟩ := hmono a ha jVal (by omega) hj_lt
          refine ⟨ha_eq.symm ▸ ha0, hb_eq.symm ▸ hu_lt, ?_⟩
          simpa [ha_eq, hb_eq] using hle
        · by_cases hbj : b = jVal
          · have hb_eq : perm'[b]'(by rw [hpl']; omega) = vVal := by subst hbj; exact hpj_eq
            obtain ⟨ha0, hi0, hle⟩ := hmono a ha iVal (by omega) hi_lt
            refine ⟨ha_eq.symm ▸ ha0, hb_eq.symm ▸ hip, ?_⟩
            simpa [ha_eq, hb_eq] using hle
          · have hb_eq : perm'[b]'(by rw [hpl']; omega) = perm[b]'(by rw [hpl]; omega) :=
              hp_other b hbn hbi hbj
            obtain ⟨ha0, hb0, hle⟩ := hmono a ha b hab hbn
            refine ⟨ha_eq.symm ▸ ha0, hb_eq.symm ▸ hb0, ?_⟩
            simpa [ha_eq, hb_eq] using hle
      · intro k hki hkj
        by_cases hkj_eq : k = jVal
        · subst hkj_eq
          refine ⟨hpi_eq.symm ▸ hu_lt, hpj_eq.symm ▸ hip, ?_⟩
          have hle : wt ⟨uVal, hu_lt⟩ ≤ wt ⟨vVal, hip⟩ := hlt.le
          simpa [hpi_eq, hpj_eq] using hle
        · have hk_eq : perm'[k]'(by rw [hpl']; omega) = perm[k]'(by rw [hpl]; omega) :=
            hp_other k (by omega) (by omega) hkj_eq
          obtain ⟨hi0, hk0, hle⟩ := hmin k hki (by omega)
          refine ⟨hpi_eq.symm ▸ hu_lt, hk_eq.symm ▸ hk0, ?_⟩
          have hle' : wt ⟨uVal, hu_lt⟩ ≤ wt ⟨perm[k]'(by rw [hpl]; omega), hk0⟩ :=
            (hlt.le).trans hle
          simpa [hpi_eq, hk_eq] using hle'
      · dsimp only [μ, u10]; rw [set_regs_eq, huJ]; dsimp only
        exact Nat.sub_lt_sub_left hj_lt (Nat.lt_succ_self jVal)
    · have hev_f : (RealCond.rLt rW rCurW).eval w u4 = some false := by
        simpa [hlt] using hev_lt
      have hv_le_u : wt ⟨vVal, hip⟩ ≤ wt ⟨uVal, hu_lt⟩ := le_of_not_gt hlt
      let u5 := u4.set rV (.inl vVal)
      have s5 : RealExecWithin w (.op (.copy rV rV)) u4 u5 1 := by
        have h4V : u4.regs rV = .inl vVal := by
          dsimp only [u4, u3, u2, u1]; rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huV]
        simpa only [u5, h4V] using RealExecWithin.copy (w := w) u4 rV rV
          (by rw [h4V]; simp [Algebraic.admissible]; omega)
      have sbranch := RealExecWithin.branch_neg
        (pos := .seq (.op (RealOp.wAdd rAddr rWork rI))
          (.seq (.op (.store rAddr rU))
          (.seq (.op (.store rAddr2 rV))
          (.seq (.op (.copy rV rU))
                (.op (.copy rCurW rW))))))
        hev_f s5
      let u6 := u5.set rJ (.inl (jVal + 1))
      have s6 : RealExecWithin w (.op (RealOp.wAdd rJ rJ rOne)) u5 u6 1 := by
        have h5J : u5.regs rJ = .inl jVal := by
          dsimp only [u5, u4, u3, u2, u1]
          rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huJ]
        have h51 : u5.regs rOne = .inl 1 := by
          dsimp only [u5, u4, u3, u2, u1]
          rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, hu1]
        exact RealExecWithin.wAdd (w := w) u5 rJ rJ rOne h5J h51 hjf h1f hj1f
      have sfull : RealExecWithin w sortInnerBody u u6 11 :=
        (s1.seq (s2.seq (s3.seq (s4.seq (sbranch.seq s6))))).mono (by omega)
      refine ⟨u6, sfull, ⟨?_, ?_, ?_, ?_, ?_, huPres, jVal + 1, perm, hpl, hj_lt, by omega, ?_,
        hpp, hmP, ?_, ⟨hip, ?_⟩, hmono, ?_⟩, ?_⟩
      · dsimp only [u6, u5, u4, u3, u2, u1]; rw [set_regs_ne, set_regs_ne, set_regs_ne,
          set_regs_ne, set_regs_ne, set_regs_ne, huN]
      · dsimp only [u6, u5, u4, u3, u2, u1]; rw [set_regs_ne, set_regs_ne, set_regs_ne,
          set_regs_ne, set_regs_ne, set_regs_ne, huWt]
      · dsimp only [u6, u5, u4, u3, u2, u1]; rw [set_regs_ne, set_regs_ne, set_regs_ne,
          set_regs_ne, set_regs_ne, set_regs_ne, huWork]
      · dsimp only [u6, u5, u4, u3, u2, u1]; rw [set_regs_ne, set_regs_ne, set_regs_ne,
          set_regs_ne, set_regs_ne, set_regs_ne, hu1]
      · dsimp only [u6, u5, u4, u3, u2, u1]; rw [set_regs_ne, set_regs_ne, set_regs_ne,
          set_regs_ne, set_regs_ne, set_regs_ne, huI]
      · dsimp only [u6]; rw [set_regs_eq]
      · dsimp only [u6, u5]; rw [set_regs_ne, set_regs_eq]
      · dsimp only [u6, u5, u4, u3, u2, u1]; rw [set_regs_ne, set_regs_ne, set_regs_ne,
          set_regs_ne, set_regs_ne, set_regs_ne, huCW]
      · intro k hki hkj
        by_cases hkj_eq : k = jVal
        · subst hkj_eq; exact ⟨hip, hu_lt, hv_le_u⟩
        · exact hmin k hki (by omega)
      · dsimp only [μ, u6]; rw [set_regs_eq, huJ]; dsimp only
        exact Nat.sub_lt_sub_left hj_lt (Nat.lt_succ_self jVal)
  have hfalse : ∀ u, Inv u →
      (RealCond.wLt rJ rN).eval w u = some true ∨
      (RealCond.wLt rJ rN).eval w u = some false := by
    intro u ⟨huN, _, _, _, _, _, jVal, _, _, hj_le, _, huJ, _⟩
    rw [RealCond.wLt_eval u rJ rN huJ huN (by omega) hnf]
    cases decide (jVal < n) <;> simp
  obtain ⟨y, ey, ⟨hyN, hyWt, hyWork, hy1, hyI, hyPres,
      jVal, perm1, hpl, hj_le, hj_lo, hyJ, hpp, hmP, _, _, hmono, hmin⟩, hcond⟩ :=
    RealExecWithin.loop_invariant (w := w) (T := 11) Inv μ hbody hfalse hx_inv
  rw [RealCond.wLt_eval y rJ rN hyJ hyN (by omega) hnf, Option.some.injEq,
    decide_eq_false_iff_not, Nat.not_lt] at hcond
  have hj_eq : jVal = n := Nat.le_antisymm hj_le hcond
  have hmu : μ x ≤ n := by dsimp only [μ]; rw [hrJ]; omega
  refine ⟨y, perm1, hpl, ey.mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ hmu) 2),
    hyN, hyWt, hyWork, hy1, hyI, hpp, ?_, hmP, hyPres⟩
  intro a ha b hab hbn
  by_cases hai : a < iVal
  · exact hmono a hai b hab hbn
  · have ha_eq : a = iVal := by omega
    subst ha_eq
    exact hmin b hab (hj_eq ▸ hbn)

theorem exec_sortPerm {w n wtBase workBase : ℕ} (x1 : RealData 16) (wt : Fin n → ℝ)
    (hn : 1 ≤ n) (hdisj : wtBase + n ≤ workBase)
    (hfit : workBase + 4 * n + 2 < 2 ^ w)
    (hrN : x1.regs rN = .inl n) (hrWt : x1.regs rWt = .inl wtBase)
    (hrWork : x1.regs rWork = .inl workBase) (hr1 : x1.regs rOne = .inl 1)
    (hmPerm0 : ∀ i < n, x1.mem (workBase + i) = .inl i)
    (hmWt : ∀ v : Fin n, x1.mem (wtBase + v.val) = .inr (wt v)) :
    ∃ (x2 : RealData 16) (perm : List ℕ) (hpl : perm.length = n),
      RealExecWithin w sortPermCode x1 x2 (13 * (n * n) + 10 * n + 3) ∧
      x2.regs rN = .inl n ∧ x2.regs rWt = .inl wtBase ∧ x2.regs rWork = .inl workBase ∧
      x2.regs rOne = .inl 1 ∧
      perm.Perm (List.range n) ∧
      (∀ (a : ℕ) (ha_lt : a < n) (b : ℕ), a < b → ∀ (hb_lt : b < n),
        ∃ (ha : perm[a]'(hpl ▸ ha_lt) < n) (hb : perm[b]'(hpl ▸ hb_lt) < n),
          wt ⟨perm[a]'(hpl ▸ ha_lt), ha⟩ ≤ wt ⟨perm[b]'(hpl ▸ hb_lt), hb⟩) ∧
      (∀ (k : ℕ) (hk : k < n), x2.mem (workBase + k) = .inl (perm[k]'(hpl ▸ hk))) ∧
      (∀ a, a < workBase ∨ workBase + n ≤ a → x2.mem a = x1.mem a) := by
  have h1f : 1 < 2 ^ w := by omega
  have hnf : n < 2 ^ w := by omega
  have hwf : workBase < 2 ^ w := by omega
  have hwtf : wtBase < 2 ^ w := by omega
  let x1a := x1.set rI (.inl 0)
  have s0 : RealExecWithin w (.op (RealOp.wConst rI 0)) x1 x1a 1 :=
    RealExecWithin.wConst (w := w) x1 rI (by omega)
  let Inv : RealData 16 → Prop := fun u =>
    u.regs rN = .inl n ∧ u.regs rWt = .inl wtBase ∧ u.regs rWork = .inl workBase ∧
    u.regs rOne = .inl 1 ∧
    (∀ a, a < workBase ∨ workBase + n ≤ a → u.mem a = x1.mem a) ∧
    ∃ (iVal : ℕ) (hi_le : iVal ≤ n) (perm : List ℕ) (hpl : perm.length = n),
      u.regs rI = .inl iVal ∧
      perm.Perm (List.range n) ∧
      (∀ (k : ℕ) (hk : k < n), u.mem (workBase + k) = .inl (perm[k]'(hpl ▸ hk))) ∧
      (∀ (a : ℕ) (ha_lt : a < iVal) (b : ℕ), a < b → ∀ (hb_lt : b < n),
        ∃ (ha : perm[a]'(hpl ▸ lt_of_lt_of_le ha_lt hi_le) < n)
          (hb : perm[b]'(hpl ▸ hb_lt) < n),
          wt ⟨perm[a]'(hpl ▸ lt_of_lt_of_le ha_lt hi_le), ha⟩ ≤
            wt ⟨perm[b]'(hpl ▸ hb_lt), hb⟩)
  let μ : RealData 16 → ℕ := fun u =>
    n - (match u.regs rI with | .inl i => i | .inr _ => 0)
  have hx1a_inv : Inv x1a := by
    refine ⟨?_, ?_, ?_, ?_, fun _ _ => rfl, 0, Nat.zero_le _, List.range n, List.length_range,
      ?_, List.Perm.refl _, ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    · dsimp only [x1a]; rw [set_regs_ne, hrN]
    · dsimp only [x1a]; rw [set_regs_ne, hrWt]
    · dsimp only [x1a]; rw [set_regs_ne, hrWork]
    · dsimp only [x1a]; rw [set_regs_ne, hr1]
    · dsimp only [x1a]; rw [set_regs_eq]
    · intro k hk; change x1.mem (workBase + k) = _; simpa [List.getElem_range] using hmPerm0 k hk
  have hbody : ∀ u, Inv u → (RealCond.wLt rI rN).eval w u = some true →
      ∃ y, RealExecWithin w sortOuterBody u y (13 * n + 8) ∧ Inv y ∧ μ y < μ u := by
    intro u ⟨huN, huWt, huWork, hu1, huPres, iVal, hi_le, perm, hpl, huI, hpp, hmP, hmono⟩ hcond
    have hif : iVal < 2 ^ w := by omega
    rw [RealCond.wLt_eval u rI rN huI huN hif hnf, Option.some.injEq, decide_eq_true_eq] at hcond
    have hi_lt : iVal < n := hcond
    have hwif : workBase + iVal < 2 ^ w := by omega
    have hi1f : iVal + 1 < 2 ^ w := by omega
    let vVal := perm[iVal]'(hpl ▸ hi_lt)
    have hv_lt : vVal < n := List.mem_range.mp (hpp.subset (List.getElem_mem _))
    have hvf : vVal < 2 ^ w := by omega
    have hwtvf : wtBase + vVal < 2 ^ w := by omega
    have hu_wt : u.mem (wtBase + vVal) = .inr (wt ⟨vVal, hv_lt⟩) := by
      rw [huPres _ (Or.inl (by omega))]; exact hmWt ⟨vVal, hv_lt⟩
    let u1 := u.set rAddr (.inl (workBase + iVal))
    have s1 : RealExecWithin w (.op (RealOp.wAdd rAddr rWork rI)) u u1 1 :=
      RealExecWithin.wAdd (w := w) u rAddr rWork rI huWork huI hwf hif hwif
    let u2 := u1.set rV (.inl vVal)
    have s2 : RealExecWithin w (.op (.load rV rAddr)) u1 u2 1 := by
      have hm1 : u1.mem (workBase + iVal) = .inl vVal := hmP iVal hi_lt
      simpa only [u2, hm1] using RealExecWithin.load (w := w) u1 rV rAddr
        (by dsimp only [u1]; rw [set_regs_eq]) hwif
        (by rw [hm1]; simp [Algebraic.admissible]; omega)
    let u3 := u2.set rAddr (.inl (wtBase + vVal))
    have s3 : RealExecWithin w (.op (RealOp.wAdd rAddr rWt rV)) u2 u3 1 := by
      have h2Wt : u2.regs rWt = .inl wtBase := by
        dsimp only [u2, u1]; rw [set_regs_ne, set_regs_ne, huWt]
      have h2V : u2.regs rV = .inl vVal := by dsimp only [u2]; rw [set_regs_eq]
      exact RealExecWithin.wAdd (w := w) u2 rAddr rWt rV h2Wt h2V hwtf hvf hwtvf
    let u4 := u3.set rCurW (.inr (wt ⟨vVal, hv_lt⟩))
    have s4 : RealExecWithin w (.op (.load rCurW rAddr)) u3 u4 1 := by
      have hm3 : u3.mem (wtBase + vVal) = .inr (wt ⟨vVal, hv_lt⟩) := hu_wt
      simpa only [u4, hm3] using RealExecWithin.load (w := w) u3 rCurW rAddr
        (by dsimp only [u3]; rw [set_regs_eq]) hwtvf
        (by rw [hm3]; simp [Algebraic.admissible])
    let u5 := u4.set rJ (.inl (iVal + 1))
    have s5 : RealExecWithin w (.op (RealOp.wAdd rJ rI rOne)) u4 u5 1 := by
      have h4I : u4.regs rI = .inl iVal := by
        dsimp only [u4, u3, u2, u1]; rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huI]
      have h41 : u4.regs rOne = .inl 1 := by
        dsimp only [u4, u3, u2, u1]; rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, hu1]
      exact RealExecWithin.wAdd (w := w) u4 rJ rI rOne h4I h41 hif h1f hi1f
    have hm5Wt : ∀ v : Fin n, u5.mem (wtBase + v.val) = .inr (wt v) := fun v => by
      change u.mem (wtBase + v.val) = _; rw [huPres _ (Or.inl (by omega))]; exact hmWt v
    obtain ⟨u6, perm', hpl', s6, h6N, h6Wt, h6Work, h61, h6I, hpp', hmono', hmP', h6Pres⟩ :=
      exec_sortInner u5 wt perm hi_lt hdisj hfit hpl hpp hmono
        (by
          dsimp only [u5, u4, u3, u2, u1]
          rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huN])
        (by
          dsimp only [u5, u4, u3, u2, u1]
          rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huWt])
        (by
          dsimp only [u5, u4, u3, u2, u1]
          rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huWork])
        (by
          dsimp only [u5, u4, u3, u2, u1]
          rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, hu1])
        (by
          dsimp only [u5, u4, u3, u2, u1]
          rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huI])
        (by dsimp only [u5]; rw [set_regs_eq])
        (by dsimp only [u5, u4, u3, u2]; rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_eq])
        (by dsimp only [u5, u4]; rw [set_regs_ne, set_regs_eq])
        hmP hm5Wt
    let u7 := u6.set rI (.inl (iVal + 1))
    have s7 : RealExecWithin w (.op (RealOp.wAdd rI rI rOne)) u6 u7 1 :=
      RealExecWithin.wAdd (w := w) u6 rI rI rOne h6I h61 hif h1f hi1f
    have sfull : RealExecWithin w sortOuterBody u u7 (13 * n + 8) := by
      unfold sortOuterBody
      exact (s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq s7)))))).mono (by omega)
    refine ⟨u7, sfull, ⟨?_, ?_, ?_, ?_, ?_, iVal + 1, hi_lt, perm', hpl', ?_, hpp', hmP', hmono'⟩,
      ?_⟩
    · dsimp only [u7]; rw [set_regs_ne, h6N]
    · dsimp only [u7]; rw [set_regs_ne, h6Wt]
    · dsimp only [u7]; rw [set_regs_ne, h6Work]
    · dsimp only [u7]; rw [set_regs_ne, h61]
    · intro a ha; rw [show u7.mem = u6.mem from rfl, h6Pres a ha]
      exact huPres a ha
    · dsimp only [u7]; rw [set_regs_eq]
    · dsimp only [μ, u7]; rw [set_regs_eq, huI]; dsimp only
      exact Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self iVal)
  have hfalse : ∀ u, Inv u →
      (RealCond.wLt rI rN).eval w u = some true ∨
      (RealCond.wLt rI rN).eval w u = some false := by
    intro u ⟨huN, _, _, _, _, iVal, hi_le, _, _, huI, _⟩
    rw [RealCond.wLt_eval u rI rN huI huN (by omega) hnf]
    cases decide (iVal < n) <;> simp
  obtain ⟨x2, ex2, ⟨h2N, h2Wt, h2Work, h21, h2Pres, iVal, hi_le, perm, hpl, h2I,
      hpp, hmP, hmono⟩, hcond⟩ :=
    RealExecWithin.loop_invariant (w := w) (T := 13 * n + 8) Inv μ hbody hfalse hx1a_inv
  rw [RealCond.wLt_eval x2 rI rN h2I h2N (by omega) hnf, Option.some.injEq,
    decide_eq_false_iff_not, Nat.not_lt] at hcond
  have hi_eq : iVal = n := Nat.le_antisymm hi_le hcond
  have hmu : μ x1a = n := by dsimp only [μ, x1a]; rw [set_regs_eq]; dsimp only; omega
  have hex : RealExecWithin w sortPermCode x1 x2 (13 * (n * n) + 10 * n + 3) := by
    unfold sortPermCode
    refine (s0.seq ex2).mono ?_
    rw [hmu]
    nlinarith
  exact ⟨x2, perm, hpl, hex, h2N, h2Wt, h2Work, h21, hpp,
    fun a ha b hab hb => hmono a (hi_eq ▸ ha) b hab hb, hmP, h2Pres⟩


end RealSortAndGroup

end Papers.arxiv_2605_08588
