module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Dépernet, Engel Lefaucheux,
   "Execution-Time Opacity in (Controllable) Timed Automata is Hard", arXiv:2610.15478,
   https://arxiv.org/abs/2610.15478, DOI: https://doi.org/10.4204/EPTCS.454.7. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15478.ControlledHardnessCore
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block `B^2` Completeness for `diffTA` (Controlled Hardness, Part II)

This module proves that if a regular expression `e : RegExpDNF` matches a word `w` enabled by a
sequential strategy `σ` at even timestamps `2, 4, ..., 2|w|` followed by `♯` at `2(|w| + 1)`,
then `2(|w| + 1) + 3/2` is a private execution duration of `diffTA' e` under `σ`
(`b2_privDuration_of_matches`).
-/

open scoped NNReal

public section

namespace Papers.arxiv_2610_15478

/-! ### Part 5: Block `B^2` Completeness (`e.matches w` → Private Run at `2(|w|+1) + 3/2`) -/

private lemma term_dpath {e : RegExpDNF} {σ : SequentialStrategy (Fin (e.numChars + 1))}
    {bIdx i pos : ℕ} {B : List RegexTerm} {t : RegexTerm} {sub : List ℕ}
    (hb : bIdx < e.branches.length) (hB : e.branches[bIdx] = B)
    (hi : i < B.length) (ht : B[i] = t)
    (hmatch : t.matches e.numChars sub)
    (hσ : ∀ (r : ℕ) (hr : r < sub.length),
      ∃ hlt : sub[r] < e.numChars,
        (⟨sub[r], by omega⟩ : Fin (e.numChars + 1)) ∈ σ.atNat (2 * (pos + r + 1)))
    {val : (Fin 3 → ℝ≥0)} {p : Bool} (hx0 : val ⟨0, by omega⟩ = 0)
    (hprev : DPath e σ
      ⟨branchBase e bIdx + 2 * i,
        branchBase_add_lt' (off := 2 * i) hb (by
          have := branch_length_le_sum' (hB ▸ List.getElem_mem hb)
          unfold branchStride; omega)⟩
      val ((2 * pos : ℕ) : ℝ≥0) p) :
    ∃ val' : (Fin 3 → ℝ≥0),
      val' ⟨0, by omega⟩ = 0 ∧
      DPath e σ
        ⟨branchBase e bIdx + 2 * (i + 1),
          branchBase_add_lt' (off := 2 * (i + 1)) hb (by
            have := branch_length_le_sum' (hB ▸ List.getElem_mem hb)
            unfold branchStride; omega)⟩
        val' ((2 * (pos + sub.length) : ℕ) : ℝ≥0) p := by
  have h16 := diffNumLocs_ge e
  have hBlen : B.length ≤ (e.branches.map List.length).sum :=
    branch_length_le_sum' (hB ▸ List.getElem_mem hb)
  have hv_lt : branchBase e bIdx + 2 * i < diffNumLocs e :=
    branchBase_add_lt' (off := 2 * i) hb (by simp only [branchStride_def]; omega)
  have hu_lt : branchBase e bIdx + 2 * i + 1 < diffNumLocs e := by
    simpa [Nat.add_assoc] using
      branchBase_add_lt' (off := 2 * i + 1) hb (by simp only [branchStride_def]; omega)
  have hv'_lt : branchBase e bIdx + 2 * (i + 1) < diffNumLocs e :=
    branchBase_add_lt' (off := 2 * (i + 1)) hb (by simp only [branchStride_def]; omega)
  let lv : Fin (diffNumLocs e) := ⟨branchBase e bIdx + 2 * i, hv_lt⟩
  let lu : Fin (diffNumLocs e) := ⟨branchBase e bIdx + 2 * i + 1, hu_lt⟩
  let lv' : Fin (diffNumLocs e) := ⟨branchBase e bIdx + 2 * (i + 1), hv'_lt⟩
  have hbase_ge : e.numChars + 16 ≤ branchBase e bIdx := Nat.le_add_right ..
  have hmem_term : ∀ ce ∈ termEdges e.numChars lv.val lu.val lv'.val t, ce ∈ (diffTA e).edges := by
    intro ce hce
    simp only [diffTA_def, List.mem_append, b2Edges_def, List.mem_cons, List.mem_flatMap]
    refine Or.inr (Or.inr ⟨(B, bIdx), ?_, ?_⟩)
    · rw [List.mem_iff_getElem]
      exact ⟨bIdx, by simp [hb], by simp [List.getElem_zipIdx, hB]⟩
    · simp only [branchEdges_def, List.mem_cons, List.mem_flatMap]
      refine Or.inr (Or.inr ⟨(t, i), ?_, ?_⟩)
      · rw [List.mem_iff_getElem]
        exact ⟨i, by simp [hi], by simp [List.getElem_zipIdx, ht]⟩
      · simpa [lv, lu, lv', Nat.mul_add, Nat.add_assoc] using hce
  have hnf_v : lv ∉ (diffTA' e).final := by simp [diff_final_iff, lv]; omega
  have hnf_u : lu ∉ (diffTA' e).final := by simp [diff_final_iff, lu]; omega
  have hnp_u : decide
      (lu.val = 1 ∨ lu.val = e.numChars + 12 ∨ lu.val = e.numChars + 14) = false := by
    rw [decide_eq_false_iff_not]; dsimp [lu]; omega
  have hnp_v : decide
      (lv.val = 1 ∨ lv.val = e.numChars + 12 ∨ lv.val = e.numChars + 14) = false := by
    rw [decide_eq_false_iff_not]; dsimp [lv]; omega
  have hnp_v' : decide
      (lv'.val = 1 ∨ lv'.val = e.numChars + 12 ∨ lv'.val = e.numChars + 14) = false := by
    rw [decide_eq_false_iff_not]; dsimp [lv']; omega
  cases t with
  | char a =>
    rcases hmatch with ⟨ha, rfl⟩
    obtain ⟨_, ha_mem⟩ := hσ 0 (by simp)
    let ed : Edge (Fin (e.numChars + 1)) (Fin (diffNumLocs e)) (Fin 3) :=
      ⟨lv, toConstraint 3 [⟨0, .eq, 2⟩], some ⟨a, by omega⟩, {⟨0, by omega⟩}, lv'⟩
    have hed : ed ∈ (diffTA' e).edges := by
      refine diff_mem_edges (ce := ⟨lv.val, [⟨0, .eq, 2⟩], some a, [0], lv'.val⟩)
        (hmem_term _ (by simp [termEdges_def, ha])) ?_
      simp only [ConcreteEdge.toEdge?_def, lv.isLt, lv'.isLt, show a < e.numChars + 1 by omega,
        ↓reduceDIte, Option.some.injEq]
      dsimp only [ed]; congr 1; ext c
      simp only [Set.mem_ofPred_eq, List.mem_singleton, Set.mem_singleton_iff, Fin.ext_iff]
    let val' : (Fin 3 → ℝ≥0) := fun c ↦ if c = ⟨0, by omega⟩ then 0 else shiftVal val 2 c
    have hst := DPath.step hprev hnf_v hed rfl rfl (d := 2) (val' := val')
      (by intro atc hatc; simp only [ed, mem_toConstraint_iff, List.mem_singleton] at hatc
          rcases hatc with ⟨c, rfl, hclk, hop, hbd⟩
          have hc0 : atc.clock = ⟨0, by omega⟩ := Fin.ext hclk.symm
          rw [← hop, ← hbd, hc0]; simpa [CompOp.eval_def, shiftVal_def] using hx0)
      ⟨fun c hc ↦ by simp only [ed, Set.mem_singleton_iff] at hc; subst hc; simp [val'],
       fun c hc ↦ by simp [ed] at hc; simp [val', hc]⟩
      (Or.inr ⟨2 * (pos + 1), ⟨a, by omega⟩, by push_cast; ring, rfl, by simpa using ha_mem⟩)
    refine ⟨val', by simp [val'], ?_⟩
    have hcast : ((2 * pos : ℕ) : ℝ≥0) + 2 = ((2 * (pos + 1) : ℕ) : ℝ≥0) := by push_cast; ring
    rw [hcast] at hst; simpa [ed, hnp_v'] using hst
  | notChar a =>
    rcases hmatch with ⟨b, hb_lt, hb_ne, rfl⟩
    obtain ⟨_, hb_mem⟩ := hσ 0 (by simp)
    let ed : Edge (Fin (e.numChars + 1)) (Fin (diffNumLocs e)) (Fin 3) :=
      ⟨lv, toConstraint 3 [⟨0, .eq, 2⟩], some ⟨b, by omega⟩, {⟨0, by omega⟩}, lv'⟩
    have hed : ed ∈ (diffTA' e).edges := by
      refine diff_mem_edges (ce := ⟨lv.val, [⟨0, .eq, 2⟩], some b, [0], lv'.val⟩)
        (hmem_term _ (by
          simp only [termEdges_def, List.mem_map, List.mem_filter, List.mem_range,
            decide_eq_true_eq]
          exact ⟨b, ⟨hb_lt, hb_ne⟩, rfl⟩)) ?_
      simp only [ConcreteEdge.toEdge?_def, lv.isLt, lv'.isLt, show b < e.numChars + 1 by omega,
        ↓reduceDIte, Option.some.injEq]
      dsimp only [ed]; congr 1; ext c
      simp only [Set.mem_ofPred_eq, List.mem_singleton, Set.mem_singleton_iff, Fin.ext_iff]
    let val' : (Fin 3 → ℝ≥0) := fun c ↦ if c = ⟨0, by omega⟩ then 0 else shiftVal val 2 c
    have hst := DPath.step hprev hnf_v hed rfl rfl (d := 2) (val' := val')
      (by intro atc hatc; simp only [ed, mem_toConstraint_iff, List.mem_singleton] at hatc
          rcases hatc with ⟨c, rfl, hclk, hop, hbd⟩
          have hc0 : atc.clock = ⟨0, by omega⟩ := Fin.ext hclk.symm
          rw [← hop, ← hbd, hc0]; simpa [CompOp.eval_def, shiftVal_def] using hx0)
      ⟨fun c hc ↦ by simp only [ed, Set.mem_singleton_iff] at hc; subst hc; simp [val'],
       fun c hc ↦ by simp [ed] at hc; simp [val', hc]⟩
      (Or.inr ⟨2 * (pos + 1), ⟨b, by omega⟩, by push_cast; ring, rfl, by simpa using hb_mem⟩)
    refine ⟨val', by simp [val'], ?_⟩
    have hcast : ((2 * pos : ℕ) : ℝ≥0) + 2 = ((2 * (pos + 1) : ℕ) : ℝ≥0) := by push_cast; ring
    rw [hcast] at hst; simpa [ed, hnp_v'] using hst
  | anyStar =>
    -- Loop `sub.length` times at `lv`, then zero-delay exit `lv → lv'`.
    have hloop : ∀ m ≤ sub.length, ∃ val' : (Fin 3 → ℝ≥0),
        val' ⟨0, by omega⟩ = 0 ∧ DPath e σ lv val' ((2 * (pos + m) : ℕ) : ℝ≥0) p := by
      intro m
      induction m with
      | zero => intro _; exact ⟨val, hx0, by simpa using hprev⟩
      | succ m ih =>
        intro hm
        obtain ⟨vm, hxm0, hpm⟩ := ih (by omega)
        obtain ⟨hb_lt, hb_mem⟩ := hσ m (by omega)
        let b := sub[m]'(by omega)
        let ed : Edge (Fin (e.numChars + 1)) (Fin (diffNumLocs e)) (Fin 3) :=
          ⟨lv, toConstraint 3 [⟨0, .eq, 2⟩], some ⟨b, by omega⟩, {⟨0, by omega⟩}, lv⟩
        have hed : ed ∈ (diffTA' e).edges := by
          refine diff_mem_edges (ce := ⟨lv.val, [⟨0, .eq, 2⟩], some b, [0], lv.val⟩)
            (hmem_term _ (by
              simp only [termEdges_def, List.mem_cons, List.mem_map, List.mem_range]
              exact Or.inr ⟨b, hb_lt, rfl⟩)) ?_
          simp only [ConcreteEdge.toEdge?_def, lv.isLt, show b < e.numChars + 1 by omega,
            ↓reduceDIte, Option.some.injEq]
          dsimp only [ed]; congr 1; ext c
          simp only [Set.mem_ofPred_eq, List.mem_singleton, Set.mem_singleton_iff, Fin.ext_iff]
        let vm' : (Fin 3 → ℝ≥0) := fun c ↦ if c = ⟨0, by omega⟩ then 0 else shiftVal vm 2 c
        have hst := DPath.step hpm hnf_v hed rfl rfl (d := 2) (val' := vm')
          (by intro atc hatc; simp only [ed, mem_toConstraint_iff, List.mem_singleton] at hatc
              rcases hatc with ⟨c, rfl, hclk, hop, hbd⟩
              have hc0 : atc.clock = ⟨0, by omega⟩ := Fin.ext hclk.symm
              rw [← hop, ← hbd, hc0]; simpa [CompOp.eval_def, shiftVal_def] using hxm0)
          ⟨fun c hc ↦ by simp only [ed, Set.mem_singleton_iff] at hc; subst hc; simp [vm'],
           fun c hc ↦ by simp [ed] at hc; simp [vm', hc]⟩
          (Or.inr ⟨2 * (pos + m + 1), ⟨b, by omega⟩, by push_cast; ring, rfl, hb_mem⟩)
        refine ⟨vm', by simp [vm'], ?_⟩
        have hcast : ((2 * (pos + m) : ℕ) : ℝ≥0) + 2 = ((2 * (pos + (m + 1)) : ℕ) : ℝ≥0) := by
          push_cast; ring
        rw [hcast] at hst; simpa [ed, hnp_v] using hst
    obtain ⟨val', hx0', hp_end⟩ := hloop sub.length le_rfl
    let eExit : Edge (Fin (e.numChars + 1)) (Fin (diffNumLocs e)) (Fin 3) :=
      ⟨lv, toConstraint 3 [⟨0, .eq, 0⟩], none, ∅, lv'⟩
    have heExit : eExit ∈ (diffTA' e).edges := by
      refine diff_mem_edges (ce := ⟨lv.val, [⟨0, .eq, 0⟩], none, [], lv'.val⟩)
        (hmem_term _ (by simp [termEdges_def])) ?_
      simp only [ConcreteEdge.toEdge?_def, lv.isLt, lv'.isLt, ↓reduceDIte, Option.some.injEq]
      dsimp only [eExit]; congr 1; ext c; simp
    have hst := DPath.step hp_end hnf_v heExit rfl rfl (d := 0) (val' := val')
      (by intro atc hatc; simp only [eExit, mem_toConstraint_iff, List.mem_singleton] at hatc
          rcases hatc with ⟨c, rfl, hclk, hop, hbd⟩
          have hc0 : atc.clock = ⟨0, by omega⟩ := Fin.ext hclk.symm
          rw [← hop, ← hbd, hc0]; simpa [CompOp.eval_def, shiftVal_def] using hx0')
      ⟨fun _ h ↦ h.elim, fun c _ ↦ by simp [shiftVal_def]⟩ (Or.inl rfl)
    exact ⟨val', hx0', by simpa [eExit, hnp_v'] using hst⟩
  | anyPow k =>
    rcases hmatch with ⟨hlen_sub, _⟩
    -- Enter `lu` resetting clock 1.
    let eIn : Edge (Fin (e.numChars + 1)) (Fin (diffNumLocs e)) (Fin 3) :=
      ⟨lv, toConstraint 3 [⟨0, .eq, 0⟩], none, {⟨1, by omega⟩}, lu⟩
    have heIn : eIn ∈ (diffTA' e).edges := by
      refine diff_mem_edges (ce := ⟨lv.val, [⟨0, .eq, 0⟩], none, [1], lu.val⟩)
        (hmem_term _ (by simp [termEdges_def])) ?_
      simp only [ConcreteEdge.toEdge?_def, lv.isLt, lu.isLt, ↓reduceDIte, Option.some.injEq]
      dsimp only [eIn]; congr 1; ext c
      simp only [Set.mem_ofPred_eq, List.mem_singleton, Set.mem_singleton_iff, Fin.ext_iff]
    let v0 : (Fin 3 → ℝ≥0) := fun c ↦ if c = ⟨1, by omega⟩ then 0 else val c
    have hp_in : DPath e σ lu v0 ((2 * pos : ℕ) : ℝ≥0) p := by
      have hst := DPath.step hprev hnf_v heIn rfl rfl (d := 0) (val' := v0)
        (by intro atc hatc; simp only [eIn, mem_toConstraint_iff, List.mem_singleton] at hatc
            rcases hatc with ⟨c, rfl, hclk, hop, hbd⟩
            have hc0 : atc.clock = ⟨0, by omega⟩ := Fin.ext hclk.symm
            rw [← hop, ← hbd, hc0]; simpa [CompOp.eval_def, shiftVal_def] using hx0)
        ⟨fun c hc ↦ by simp only [eIn, Set.mem_singleton_iff] at hc; subst hc; simp [v0],
         fun c hc ↦ by simp [eIn] at hc; simp [v0, hc, shiftVal_def]⟩ (Or.inl rfl)
      simpa [eIn, hnp_u] using hst
    -- Loop `m` times (`m ≤ k = sub.length`) at `lu`, keeping `x_0 = 0`, `x_1 = 2m`.
    have hloop : ∀ m ≤ sub.length, ∃ vm : (Fin 3 → ℝ≥0),
        vm ⟨0, by omega⟩ = 0 ∧ vm ⟨1, by omega⟩ = ((2 * m : ℕ) : ℝ≥0) ∧
        DPath e σ lu vm ((2 * (pos + m) : ℕ) : ℝ≥0) p := by
      intro m
      induction m with
      | zero =>
        intro _
        refine ⟨v0, by simpa [v0] using hx0, by simp [v0], by simpa using hp_in⟩
      | succ m ih =>
        intro hm
        obtain ⟨vm, hxm0, hxm1, hpm⟩ := ih (by omega)
        obtain ⟨hb_lt, hb_mem⟩ := hσ m (by omega)
        let b := sub[m]'(by omega)
        let ed : Edge (Fin (e.numChars + 1)) (Fin (diffNumLocs e)) (Fin 3) :=
          ⟨lu, toConstraint 3 [⟨0, .eq, 2⟩, ⟨1, .le, k + k⟩], some ⟨b, by omega⟩,
            {⟨0, by omega⟩}, lu⟩
        have hed : ed ∈ (diffTA' e).edges := by
          refine diff_mem_edges
            (ce := ⟨lu.val, [⟨0, .eq, 2⟩, ⟨1, .le, k + k⟩], some b, [0], lu.val⟩)
            (hmem_term _ (by
              simp only [termEdges_def, List.mem_cons, List.mem_map, List.mem_range]
              exact Or.inr (Or.inr ⟨b, hb_lt, rfl⟩))) ?_
          simp only [ConcreteEdge.toEdge?_def, lu.isLt, show b < e.numChars + 1 by omega,
            ↓reduceDIte, Option.some.injEq]
          dsimp only [ed]; congr 1; ext c
          simp only [Set.mem_ofPred_eq, List.mem_singleton, Set.mem_singleton_iff, Fin.ext_iff]
        let vm' : (Fin 3 → ℝ≥0) := fun c ↦ if c = ⟨0, by omega⟩ then 0 else shiftVal vm 2 c
        have hst := DPath.step hpm hnf_u hed rfl rfl (d := 2) (val' := vm')
          (by
            intro atc hatc
            simp only [ed, mem_toConstraint_iff, List.mem_cons, List.not_mem_nil, or_false] at hatc
            rcases hatc with ⟨c, rfl | rfl, hclk, hop, hbd⟩
            · have hc0 : atc.clock = ⟨0, by omega⟩ := Fin.ext hclk.symm
              rw [← hop, ← hbd, hc0]; simpa [CompOp.eval_def, shiftVal_def] using hxm0
            · have hc1 : atc.clock = ⟨1, by omega⟩ := Fin.ext hclk.symm
              rw [← hop, ← hbd, hc1]; simp only [CompOp.eval_def, shiftVal_def, hxm1]
              exact_mod_cast (by omega : 2 * m + 2 ≤ k + k))
          ⟨fun c hc ↦ by simp only [ed, Set.mem_singleton_iff] at hc; subst hc; simp [vm'],
           fun c hc ↦ by simp [ed] at hc; simp [vm', hc]⟩
          (Or.inr ⟨2 * (pos + m + 1), ⟨b, by omega⟩, by push_cast; ring, rfl, hb_mem⟩)
        refine ⟨vm', by simp [vm'], ?_, ?_⟩
        · simp only [vm', Fin.mk.injEq, one_ne_zero, ↓reduceIte, shiftVal_def, hxm1]
          push_cast; ring
        · have hcast : ((2 * (pos + m) : ℕ) : ℝ≥0) + 2 = ((2 * (pos + (m + 1)) : ℕ) : ℝ≥0) := by
            push_cast; ring
          rw [hcast] at hst; simpa [ed, hnp_u] using hst
    obtain ⟨val', hx0', hx1', hp_end⟩ := hloop sub.length le_rfl
    let eOut : Edge (Fin (e.numChars + 1)) (Fin (diffNumLocs e)) (Fin 3) :=
      ⟨lu, toConstraint 3 [⟨0, .eq, 0⟩, ⟨1, .eq, k + k⟩], none, ∅, lv'⟩
    have heOut : eOut ∈ (diffTA' e).edges := by
      refine diff_mem_edges (ce := ⟨lu.val, [⟨0, .eq, 0⟩, ⟨1, .eq, k + k⟩], none, [], lv'.val⟩)
        (hmem_term _ (by simp [termEdges_def])) ?_
      simp only [ConcreteEdge.toEdge?_def, lu.isLt, lv'.isLt, ↓reduceDIte, Option.some.injEq]
      dsimp only [eOut]; congr 1; ext c; simp
    have hst := DPath.step hp_end hnf_u heOut rfl rfl (d := 0) (val' := val')
      (by
        intro atc hatc
        simp only [eOut, mem_toConstraint_iff, List.mem_cons, List.not_mem_nil, or_false] at hatc
        rcases hatc with ⟨c, rfl | rfl, hclk, hop, hbd⟩
        · have hc0 : atc.clock = ⟨0, by omega⟩ := Fin.ext hclk.symm
          rw [← hop, ← hbd, hc0]; simpa [CompOp.eval_def, shiftVal_def] using hx0'
        · have hc1 : atc.clock = ⟨1, by omega⟩ := Fin.ext hclk.symm
          rw [← hop, ← hbd, hc1]; simp only [CompOp.eval_def, shiftVal_def, hx1', add_zero]
          exact_mod_cast (by omega : 2 * sub.length = k + k))
      ⟨fun _ h ↦ h.elim, fun c _ ↦ by simp [shiftVal_def]⟩ (Or.inl rfl)
    exact ⟨val', hx0', by simpa [eOut, hnp_v'] using hst⟩
  | anyLt k =>
    rcases hmatch with ⟨hlen_sub, _⟩
    let eIn : Edge (Fin (e.numChars + 1)) (Fin (diffNumLocs e)) (Fin 3) :=
      ⟨lv, toConstraint 3 [⟨0, .eq, 0⟩], none, {⟨1, by omega⟩}, lu⟩
    have heIn : eIn ∈ (diffTA' e).edges := by
      refine diff_mem_edges (ce := ⟨lv.val, [⟨0, .eq, 0⟩], none, [1], lu.val⟩)
        (hmem_term _ (by simp [termEdges_def])) ?_
      simp only [ConcreteEdge.toEdge?_def, lv.isLt, lu.isLt, ↓reduceDIte, Option.some.injEq]
      dsimp only [eIn]; congr 1; ext c
      simp only [Set.mem_ofPred_eq, List.mem_singleton, Set.mem_singleton_iff, Fin.ext_iff]
    let v0 : (Fin 3 → ℝ≥0) := fun c ↦ if c = ⟨1, by omega⟩ then 0 else val c
    have hp_in : DPath e σ lu v0 ((2 * pos : ℕ) : ℝ≥0) p := by
      have hst := DPath.step hprev hnf_v heIn rfl rfl (d := 0) (val' := v0)
        (by intro atc hatc; simp only [eIn, mem_toConstraint_iff, List.mem_singleton] at hatc
            rcases hatc with ⟨c, rfl, hclk, hop, hbd⟩
            have hc0 : atc.clock = ⟨0, by omega⟩ := Fin.ext hclk.symm
            rw [← hop, ← hbd, hc0]; simpa [CompOp.eval_def, shiftVal_def] using hx0)
        ⟨fun c hc ↦ by simp only [eIn, Set.mem_singleton_iff] at hc; subst hc; simp [v0],
         fun c hc ↦ by simp [eIn] at hc; simp [v0, hc, shiftVal_def]⟩ (Or.inl rfl)
      simpa [eIn, hnp_u] using hst
    have hloop : ∀ m ≤ sub.length, ∃ vm : (Fin 3 → ℝ≥0),
        vm ⟨0, by omega⟩ = 0 ∧ vm ⟨1, by omega⟩ = ((2 * m : ℕ) : ℝ≥0) ∧
        DPath e σ lu vm ((2 * (pos + m) : ℕ) : ℝ≥0) p := by
      intro m
      induction m with
      | zero =>
        intro _; refine ⟨v0, by simpa [v0] using hx0, by simp [v0], by simpa using hp_in⟩
      | succ m ih =>
        intro hm
        obtain ⟨vm, hxm0, hxm1, hpm⟩ := ih (by omega)
        obtain ⟨hb_lt, hb_mem⟩ := hσ m (by omega)
        let b := sub[m]'(by omega)
        let ed : Edge (Fin (e.numChars + 1)) (Fin (diffNumLocs e)) (Fin 3) :=
          ⟨lu, toConstraint 3 [⟨0, .eq, 2⟩, ⟨1, .lt, k + k⟩], some ⟨b, by omega⟩,
            {⟨0, by omega⟩}, lu⟩
        have hed : ed ∈ (diffTA' e).edges := by
          refine diff_mem_edges
            (ce := ⟨lu.val, [⟨0, .eq, 2⟩, ⟨1, .lt, k + k⟩], some b, [0], lu.val⟩)
            (hmem_term _ (by
              simp only [termEdges_def, List.mem_cons, List.mem_map, List.mem_range]
              exact Or.inr (Or.inr ⟨b, hb_lt, rfl⟩))) ?_
          simp only [ConcreteEdge.toEdge?_def, lu.isLt, show b < e.numChars + 1 by omega,
            ↓reduceDIte, Option.some.injEq]
          dsimp only [ed]; congr 1; ext c
          simp only [Set.mem_ofPred_eq, List.mem_singleton, Set.mem_singleton_iff, Fin.ext_iff]
        let vm' : (Fin 3 → ℝ≥0) := fun c ↦ if c = ⟨0, by omega⟩ then 0 else shiftVal vm 2 c
        have hst := DPath.step hpm hnf_u hed rfl rfl (d := 2) (val' := vm')
          (by
            intro atc hatc
            simp only [ed, mem_toConstraint_iff, List.mem_cons, List.not_mem_nil, or_false] at hatc
            rcases hatc with ⟨c, rfl | rfl, hclk, hop, hbd⟩
            · have hc0 : atc.clock = ⟨0, by omega⟩ := Fin.ext hclk.symm
              rw [← hop, ← hbd, hc0]; simpa [CompOp.eval_def, shiftVal_def] using hxm0
            · have hc1 : atc.clock = ⟨1, by omega⟩ := Fin.ext hclk.symm
              rw [← hop, ← hbd, hc1]; simp only [CompOp.eval_def, shiftVal_def, hxm1]
              exact_mod_cast (by omega : 2 * m + 2 < k + k))
          ⟨fun c hc ↦ by simp only [ed, Set.mem_singleton_iff] at hc; subst hc; simp [vm'],
           fun c hc ↦ by simp [ed] at hc; simp [vm', hc]⟩
          (Or.inr ⟨2 * (pos + m + 1), ⟨b, by omega⟩, by push_cast; ring, rfl, hb_mem⟩)
        refine ⟨vm', by simp [vm'], ?_, ?_⟩
        · simp only [vm', Fin.mk.injEq, one_ne_zero, ↓reduceIte, shiftVal_def, hxm1]
          push_cast; ring
        · have hcast : ((2 * (pos + m) : ℕ) : ℝ≥0) + 2 = ((2 * (pos + (m + 1)) : ℕ) : ℝ≥0) := by
            push_cast; ring
          rw [hcast] at hst; simpa [ed, hnp_u] using hst
    obtain ⟨val', hx0', hx1', hp_end⟩ := hloop sub.length le_rfl
    let eOut : Edge (Fin (e.numChars + 1)) (Fin (diffNumLocs e)) (Fin 3) :=
      ⟨lu, toConstraint 3 [⟨0, .eq, 0⟩, ⟨1, .lt, k + k⟩], none, ∅, lv'⟩
    have heOut : eOut ∈ (diffTA' e).edges := by
      refine diff_mem_edges (ce := ⟨lu.val, [⟨0, .eq, 0⟩, ⟨1, .lt, k + k⟩], none, [], lv'.val⟩)
        (hmem_term _ (by simp [termEdges_def])) ?_
      simp only [ConcreteEdge.toEdge?_def, lu.isLt, lv'.isLt, ↓reduceDIte, Option.some.injEq]
      dsimp only [eOut]; congr 1; ext c; simp
    have hst := DPath.step hp_end hnf_u heOut rfl rfl (d := 0) (val' := val')
      (by
        intro atc hatc
        simp only [eOut, mem_toConstraint_iff, List.mem_cons, List.not_mem_nil, or_false] at hatc
        rcases hatc with ⟨c, rfl | rfl, hclk, hop, hbd⟩
        · have hc0 : atc.clock = ⟨0, by omega⟩ := Fin.ext hclk.symm
          rw [← hop, ← hbd, hc0]; simpa [CompOp.eval_def, shiftVal_def] using hx0'
        · have hc1 : atc.clock = ⟨1, by omega⟩ := Fin.ext hclk.symm
          rw [← hop, ← hbd, hc1]; simp only [CompOp.eval_def, shiftVal_def, hx1', add_zero]
          exact_mod_cast (by omega : 2 * sub.length < k + k))
      ⟨fun _ h ↦ h.elim, fun c _ ↦ by simp [shiftVal_def]⟩ (Or.inl rfl)
    exact ⟨val', hx0', by simpa [eOut, hnp_v'] using hst⟩

/-- Completeness of `B^2`: if `σ` enables `w` at `2, 4, ..., 2|w|` and `♯ = A` at `2(|w|+1)` and
`e.matches w`, then `2(|w|+1) + 3/2` is a private duration of `diffTA' e` under `σ`. -/
lemma b2_privDuration_of_matches {e : RegExpDNF}
    {σ : SequentialStrategy (Fin (e.numChars + 1))} {w : List ℕ}
    (hmatch : e.matches w)
    (hσw : ∀ (i : ℕ) (hi : i < w.length),
      ∃ hlt : w[i] < e.numChars,
        (⟨w[i], by omega⟩ : Fin (e.numChars + 1)) ∈ σ.atNat (2 * (i + 1)))
    (hσA : (⟨e.numChars, by omega⟩ : Fin (e.numChars + 1)) ∈ σ.atNat (2 * (w.length + 1))) :
    ((2 * (w.length + 1) : ℕ) : ℝ≥0) + 3 / 2 ∈ privDurationsUnder (diffTA' e) σ := by
  have h16 := diffNumLocs_ge e
  rcases hmatch with ⟨B, hBmem, hBm⟩
  rcases List.mem_iff_getElem.mp hBmem with ⟨bIdx, hb, hB⟩
  have hBlen : B.length ≤ (e.branches.map List.length).sum := branch_length_le_sum' hBmem
  have hbase_ge : e.numChars + 16 ≤ branchBase e bIdx := Nat.le_add_right ..
  have hv0_lt : branchBase e bIdx < diffNumLocs e := by
    simpa using branchBase_add_lt' (off := 0) hb (by simp only [branchStride_def]; omega)
  let eDisp : Edge (Fin (e.numChars + 1)) (Fin (diffNumLocs e)) (Fin 3) :=
    ⟨⟨0, by omega⟩, toConstraint 3 [⟨0, .eq, 0⟩], none, ∅, ⟨branchBase e bIdx, hv0_lt⟩⟩
  have heDisp : eDisp ∈ (diffTA' e).edges := by
    refine diff_mem_edges (ce := ⟨0, [⟨0, .eq, 0⟩], none, [], branchBase e bIdx⟩) ?_ ?_
    · simp only [diffTA_def, List.mem_append, b2Edges_def, List.mem_cons, List.mem_flatMap]
      refine Or.inr (Or.inr ⟨(B, bIdx), ?_, by simp [branchEdges_def]⟩)
      rw [List.mem_iff_getElem]
      exact ⟨bIdx, by simp [hb], by simp [List.getElem_zipIdx, hB]⟩
    · simp only [ConcreteEdge.toEdge?_def, show (0 : ℕ) < diffNumLocs e by omega, hv0_lt,
        ↓reduceDIte, Option.some.injEq]
      dsimp only [eDisp]; congr 1; ext c; simp
  have hp0 : DPath e σ ⟨branchBase e bIdx + 2 * 0, by simpa using hv0_lt⟩ zeroVal
      ((2 * 0 : ℕ) : ℝ≥0) false := by
    have hst := DPath.step (DPath.init (e := e) (σ := σ))
      (by simp [diff_final_iff]) heDisp rfl rfl (d := 0) (val' := zeroVal)
      (by intro a ha; simp only [eDisp, mem_toConstraint_iff, List.mem_singleton] at ha
          rcases ha with ⟨c, rfl, _, hop, hbd⟩
          rw [← hop, ← hbd]; simp [CompOp.eval_def, shiftVal_def, zeroVal_def])
      ⟨fun _ h ↦ h.elim, fun c _ ↦ by simp [shiftVal_def]⟩ (Or.inl rfl)
    have hnp : decide (branchBase e bIdx = 1 ∨ branchBase e bIdx = e.numChars + 12 ∨
        branchBase e bIdx = e.numChars + 14) = false := by
      rw [decide_eq_false_iff_not]; omega
    simpa [eDisp, hnp] using hst
  -- Walk through `B.drop i` starting at `(base + 2 * i, 2 * pos)`.
  have hwalk : ∀ (i pos : ℕ) (hi : i ≤ B.length) (hpos : pos ≤ w.length)
      {val : (Fin 3 → ℝ≥0)}, val ⟨0, by omega⟩ = 0 →
      branchMatches e.numChars (B.drop i) (w.drop pos) →
      DPath e σ
        ⟨branchBase e bIdx + 2 * i,
          branchBase_add_lt' (off := 2 * i) hb (by simp only [branchStride_def]; omega)⟩
        val ((2 * pos : ℕ) : ℝ≥0) false →
      ∃ val' : (Fin 3 → ℝ≥0),
        val' ⟨0, by omega⟩ = 0 ∧
        DPath e σ
          ⟨branchBase e bIdx + 2 * B.length,
            branchBase_add_lt' (off := 2 * B.length) hb (by simp only [branchStride_def]; omega)⟩
          val' ((2 * w.length : ℕ) : ℝ≥0) false := by
    intro i
    have hrec : ∀ rem : ℕ, ∀ (i pos : ℕ), B.length - i = rem →
        ∀ (hi : i ≤ B.length), pos ≤ w.length →
        ∀ {val : (Fin 3 → ℝ≥0)}, val ⟨0, by omega⟩ = 0 →
        branchMatches e.numChars (B.drop i) (w.drop pos) →
        DPath e σ
          ⟨branchBase e bIdx + 2 * i,
            branchBase_add_lt' (off := 2 * i) hb (by simp only [branchStride_def]; omega)⟩
          val ((2 * pos : ℕ) : ℝ≥0) false →
        ∃ val' : (Fin 3 → ℝ≥0),
          val' ⟨0, by omega⟩ = 0 ∧
          DPath e σ
            ⟨branchBase e bIdx + 2 * B.length,
              branchBase_add_lt' (off := 2 * B.length) hb (by simp only [branchStride_def]; omega)⟩
            val' ((2 * w.length : ℕ) : ℝ≥0) false := by
      intro rem
      induction rem with
      | zero =>
        intro i pos hrem hi hpos val hx0 hbm hp
        have hiB : i = B.length := by omega
        subst hiB
        rw [List.drop_length] at hbm
        simp only [branchMatches_def] at hbm
        have hpos_eq : pos = w.length := by
          have := congrArg List.length hbm
          simp at this; omega
        subst hpos_eq
        exact ⟨val, hx0, hp⟩
      | succ rem ih =>
        intro i pos hrem hi hpos val hx0 hbm hp
        have hi_lt : i < B.length := by omega
        rw [List.drop_eq_getElem_cons hi_lt] at hbm
        rcases hbm with ⟨u, v, huv, hu_m, hv_m⟩
        have hpos_u : pos + u.length ≤ w.length := by
          have := congrArg List.length huv
          simp at this; omega
        have hσ_u : ∀ (r : ℕ) (hr : r < u.length),
            ∃ hlt : u[r] < e.numChars,
              (⟨u[r], by omega⟩ : Fin (e.numChars + 1)) ∈ σ.atNat (2 * (pos + r + 1)) := by
          intro r hr
          have heq_u : u[r] = w[pos + r]'(by omega) := by
            have h1 := congrArg (fun l : List ℕ ↦ l[r]?) huv
            simp [List.getElem?_drop, hr, show pos + r < w.length by omega,
              List.getElem?_append_left] at h1
            exact h1.symm
          obtain ⟨hlt, hmem⟩ := hσw (pos + r) (by omega)
          exact ⟨by rw [heq_u]; exact hlt, by convert hmem using 2⟩
        obtain ⟨val1, hx01, hp1⟩ :=
          term_dpath hb hB hi_lt rfl hu_m hσ_u hx0 hp
        have hv_eq : v = w.drop (pos + u.length) := by
          have h1 := congrArg (List.drop u.length) huv
          simpa [List.drop_drop, Nat.add_comm] using h1.symm
        rw [hv_eq] at hv_m
        exact ih (i + 1) (pos + u.length) (by omega) (by omega) hpos_u hx01 hv_m hp1
    intro pos hi hpos val hx0 hbm hp
    exact hrec (B.length - i) i pos rfl hi hpos hx0 hbm hp
  obtain ⟨valEnd, hx0End, hpEnd⟩ :=
    hwalk 0 0 (Nat.zero_le _) (Nat.zero_le _) rfl (by simpa using hBm) hp0
  -- Transition `base + 2 * B.length → A + 14` on `some A` at `2 * (w.length + 1)`.
  let lEnd : Fin (diffNumLocs e) :=
    ⟨branchBase e bIdx + 2 * B.length,
      branchBase_add_lt' (off := 2 * B.length) hb (by simp only [branchStride_def]; omega)⟩
  let lPriv : Fin (diffNumLocs e) := ⟨e.numChars + 14, by omega⟩
  let lFin : Fin (diffNumLocs e) := ⟨e.numChars + 15, by omega⟩
  let eEnd : Edge (Fin (e.numChars + 1)) (Fin (diffNumLocs e)) (Fin 3) :=
    ⟨lEnd, toConstraint 3 [⟨0, .eq, 2⟩], some ⟨e.numChars, by omega⟩, {⟨0, by omega⟩}, lPriv⟩
  have heEnd : eEnd ∈ (diffTA' e).edges := by
    refine diff_mem_edges
      (ce := ⟨branchBase e bIdx + 2 * B.length, [⟨0, .eq, 2⟩], some e.numChars, [0],
        e.numChars + 14⟩) ?_ ?_
    · simp only [diffTA_def, List.mem_append, b2Edges_def, List.mem_cons, List.mem_flatMap]
      refine Or.inr (Or.inr ⟨(B, bIdx), ?_, by simp [branchEdges_def]⟩)
      rw [List.mem_iff_getElem]
      exact ⟨bIdx, by simp [hb], by simp [List.getElem_zipIdx, hB]⟩
    · simp only [ConcreteEdge.toEdge?_def,
        show branchBase e bIdx + 2 * B.length < diffNumLocs e from lEnd.isLt,
        show e.numChars + 14 < diffNumLocs e by omega, show e.numChars < e.numChars + 1 by omega,
        ↓reduceDIte, Option.some.injEq]
      dsimp only [eEnd, lEnd, lPriv]; congr 1; ext c
      simp only [Set.mem_ofPred_eq, List.mem_singleton, Set.mem_singleton_iff, Fin.ext_iff]
  let valPriv : (Fin 3 → ℝ≥0) := fun c ↦ if c = ⟨0, by omega⟩ then 0 else shiftVal valEnd 2 c
  have hpPriv : DPath e σ lPriv valPriv ((2 * (w.length + 1) : ℕ) : ℝ≥0) true := by
    have hnf_end : lEnd ∉ (diffTA' e).final := by
      rw [diff_final_iff]; dsimp only [lEnd]; omega
    have hst := DPath.step hpEnd hnf_end heEnd rfl rfl (d := 2)
      (val' := valPriv)
      (by intro atc hatc; simp only [eEnd, mem_toConstraint_iff, List.mem_singleton] at hatc
          rcases hatc with ⟨c, rfl, hclk, hop, hbd⟩
          have hc0 : atc.clock = ⟨0, by omega⟩ := Fin.ext hclk.symm
          rw [← hop, ← hbd, hc0]; simpa [CompOp.eval_def, shiftVal_def] using hx0End)
      ⟨fun c hc ↦ by simp only [eEnd, Set.mem_singleton_iff] at hc; subst hc; simp [valPriv],
       fun c hc ↦ by simp [eEnd] at hc; simp [valPriv, hc]⟩
      (Or.inr ⟨2 * (w.length + 1), ⟨e.numChars, by omega⟩, by push_cast; ring, rfl, hσA⟩)
    have hcast : ((2 * w.length : ℕ) : ℝ≥0) + 2 = ((2 * (w.length + 1) : ℕ) : ℝ≥0) := by
      push_cast; ring
    rw [hcast] at hst; simpa [eEnd, lPriv] using hst
  -- Final step `A + 14 → A + 15` with delay `3 / 2 ≥ 1`.
  let eFin : Edge (Fin (e.numChars + 1)) (Fin (diffNumLocs e)) (Fin 3) :=
    ⟨lPriv, toConstraint 3 [⟨0, .ge, 1⟩], none, ∅, lFin⟩
  have heFin : eFin ∈ (diffTA' e).edges := by
    refine diff_mem_edges (ce := ⟨e.numChars + 14, [⟨0, .ge, 1⟩], none, [], e.numChars + 15⟩)
      (by simp [diffTA_def, b2Edges_def]) ?_
    simp only [ConcreteEdge.toEdge?_def, show e.numChars + 14 < diffNumLocs e by omega,
      show e.numChars + 15 < diffNumLocs e by omega, ↓reduceDIte, Option.some.injEq]
    dsimp only [eFin, lPriv, lFin]; congr 1; ext c; simp
  have hpFin : DPath e σ lFin (shiftVal valPriv (3 / 2))
      (((2 * (w.length + 1) : ℕ) : ℝ≥0) + 3 / 2) true := by
    have hst := DPath.step hpPriv (by simp [diff_final_iff, lPriv]) heFin rfl rfl (d := 3 / 2)
      (val' := shiftVal valPriv (3 / 2))
      (by
        intro atc hatc; simp only [eFin, mem_toConstraint_iff, List.mem_singleton] at hatc
        rcases hatc with ⟨c, rfl, hclk, hop, hbd⟩
        have hc0 : atc.clock = ⟨0, by omega⟩ := Fin.ext hclk.symm
        rw [← hop, ← hbd, hc0]
        have h13 : (1 : ℝ≥0) ≤ 3 / 2 := by exact_mod_cast (by norm_num : (1 : ℝ) ≤ 3 / 2)
        simpa [CompOp.eval_def, shiftVal_def, valPriv] using h13)
      ⟨fun _ h ↦ h.elim, fun _ _ ↦ rfl⟩ (Or.inl rfl)
    simpa using hst
  obtain ⟨ρ, hcomp, hdur, hpriv⟩ := dpath_to_run hpFin (by simp [diff_final_iff, lFin])
  exact ⟨ρ, hcomp, hpriv.mpr rfl, hdur⟩


end Papers.arxiv_2610_15478
