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

public import Papers.arxiv_2610_15478.CountdownGadget
public import Papers.arxiv_2610_15478.RegExpSq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Reduction `diffTA` from `RegExpDNFNonUniversal` to Controlled ET-Opacity

This module constructs the timed automaton `diffTA e` (`ET-opacity.tex:1653-1870`) from a
union-of-concatenations regular expression `e : RegExpDNF` with binary-encoded fixed-length
wildcards, proves its syntactic well-formedness (`diffTA_wellFormed`), and proves that
`e ↦ diffTA e` is polynomial-time computable (`computableInPolyTime_diffTA`).

## Layout of `diffTA e` (with `A = e.numChars`, `N = 2 ^ (expBound e + 3) + 1`, clocks `0,1,2`)

* `0`: initial location (uncontrollable zero-time dispatch to all four blocks).
* Block `B_0` (`1 .. A + 4`): timing/uniqueness checker (`1 = l_test` private, `2 = l_end`,
  `3 = l_f^0` final, `4 + a = l^a` for `0 ≤ a ≤ A`).
* Block `B^1` (`A + 5 .. A + 7`): `Σ* · ♯` generator (`A + 5 = q_1`, `A + 6 = l^e`,
  `A + 7 = l_f^1` final).
* Block `B_♯` (`A + 8 .. A + 13`): shifted copy of `countdownTA N` (`A + 12` private,
  `A + 13` final).
* Block `B^2` (`A + 14 ..`): 2-clock timed automaton `A_e` (`A + 14 = l_priv^2` private,
  `A + 15 = l_f^2` final, and for each branch `bIdx < e.branches.length` a disjoint block of
  stride `branchStride e = 2 * sum(|B|) + 1` starting at `branchBase e bIdx`).
-/

open Turing.MultiTapeTM

public section

namespace Papers.arxiv_2610_15478

/-! ### Part 1: Parameters, Offsets, and Edge Blocks of `diffTA` -/

/-- Countdown parameter `N(e) = 2 ^ (expBound e + 3) + 1`. -/
@[expose] def diffN (e : RegExpDNF) : ℕ :=
  2 ^ (expBound e + 3) + 1

/-- Uniform per-branch location stride `2 * (∑ |B|) + 1` in `B^2`. -/
@[expose] def branchStride (e : RegExpDNF) : ℕ :=
  2 * (e.branches.map List.length).sum + 1

/-- Base location of branch `bIdx` inside `B^2`. -/
@[expose] def branchBase (e : RegExpDNF) (bIdx : ℕ) : ℕ :=
  e.numChars + 16 + bIdx * branchStride e

/-- Total number of locations of `diffTA e`. -/
@[expose] def diffNumLocs (e : RegExpDNF) : ℕ :=
  e.numChars + 16 + e.branches.length * branchStride e

/-- Edges of block `B_0` (strategy well-formedness checker) over action set `{0, ..., A}`. -/
@[expose] def b0Edges (A : ℕ) : List ConcreteEdge :=
  [ ⟨0, [⟨0, .eq, 0⟩], none, [], 1⟩,
    ⟨1, [⟨0, .eq, 2⟩], none, [0], 1⟩,
    ⟨2, [], none, [], 3⟩ ] ++
  (List.range (A + 1)).flatMap fun a ↦
    [ ⟨1, [], some a, [0], 4 + a⟩,
      ⟨1, [⟨0, .gt, 0⟩, ⟨0, .lt, 2⟩], some a, [], 2⟩ ] ++
    ((List.range (A + 1)).filter fun b ↦ decide (b ≠ a)).map fun b ↦
      ⟨4 + a, [⟨0, .eq, 0⟩], some b, [], 2⟩

/-- Edges of block `B^1` (`Σ* · ♯` generator) over alphabet `{0, ..., A - 1}` and `♯ = A`. -/
@[expose] def b1Edges (A : ℕ) : List ConcreteEdge :=
  [ ⟨0, [⟨0, .eq, 0⟩], none, [], A + 5⟩,
    ⟨A + 5, [⟨0, .eq, 2⟩], some A, [0], A + 6⟩,
    ⟨A + 6, [⟨0, .ge, 2⟩], none, [], A + 7⟩ ] ++
  (List.range A).map fun a ↦
    ⟨A + 5, [⟨0, .eq, 2⟩], some a, [0], A + 5⟩

/-- Edges of block `B_♯` (shifted copy of `countdownTA N` at offset `A + 8`). -/
@[expose] def bSharpEdges (A N : ℕ) : List ConcreteEdge :=
  ⟨0, [⟨0, .eq, 0⟩], none, [], A + 8⟩ ::
  (countdownTA N).edges.map fun ce ↦
    ⟨ce.src + (A + 8), ce.guard, ce.action, ce.reset, ce.dst + (A + 8)⟩

/-- Edges implementing a single `RegexTerm` from node `v` to `v'` using auxiliary node `u`. -/
@[expose] def termEdges (A v u v' : ℕ) : RegexTerm → List ConcreteEdge
  | .char a =>
    if a < A then [⟨v, [⟨0, .eq, 2⟩], some a, [0], v'⟩] else []
  | .notChar a =>
    ((List.range A).filter fun b ↦ decide (b ≠ a)).map fun b ↦
      ⟨v, [⟨0, .eq, 2⟩], some b, [0], v'⟩
  | .anyStar =>
    ⟨v, [⟨0, .eq, 0⟩], none, [], v'⟩ ::
    (List.range A).map fun b ↦ ⟨v, [⟨0, .eq, 2⟩], some b, [0], v⟩
  | .anyPow k =>
    ⟨v, [⟨0, .eq, 0⟩], none, [1], u⟩ ::
    ⟨u, [⟨0, .eq, 0⟩, ⟨1, .eq, k + k⟩], none, [], v'⟩ ::
    (List.range A).map fun b ↦ ⟨u, [⟨0, .eq, 2⟩, ⟨1, .le, k + k⟩], some b, [0], u⟩
  | .anyLt k =>
    ⟨v, [⟨0, .eq, 0⟩], none, [1], u⟩ ::
    ⟨u, [⟨0, .eq, 0⟩, ⟨1, .lt, k + k⟩], none, [], v'⟩ ::
    (List.range A).map fun b ↦ ⟨u, [⟨0, .eq, 2⟩, ⟨1, .lt, k + k⟩], some b, [0], u⟩

/-- Edges for a single branch `B` starting at `base` inside `B^2`. -/
@[expose] def branchEdges (A base : ℕ) (B : List RegexTerm) : List ConcreteEdge :=
  ⟨0, [⟨0, .eq, 0⟩], none, [], base⟩ ::
  ⟨base + 2 * B.length, [⟨0, .eq, 2⟩], some A, [0], A + 14⟩ ::
  B.zipIdx.flatMap fun p ↦
    termEdges A (base + 2 * p.2) (base + 2 * p.2 + 1) (base + 2 * p.2 + 2) p.1

/-- Edges of block `B^2` (`A_e`). -/
@[expose] def b2Edges (e : RegExpDNF) : List ConcreteEdge :=
  ⟨e.numChars + 14, [⟨0, .ge, 1⟩], none, [], e.numChars + 15⟩ ::
  e.branches.zipIdx.flatMap fun p ↦
    branchEdges e.numChars (branchBase e p.2) p.1

/-- The full controlled timed automaton `diffTA e` (`ET-opacity.tex:1653-1870`). -/
@[expose] def diffTA (e : RegExpDNF) : ConcreteTA where
  numActions := e.numChars + 1
  numLocs := diffNumLocs e
  numClocks := 3
  initLoc := 0
  privLocs := [1, e.numChars + 12, e.numChars + 14]
  finalLocs := [3, e.numChars + 7, e.numChars + 13, e.numChars + 15]
  invariants := List.replicate (diffNumLocs e) []
  edges := b0Edges e.numChars ++ b1Edges e.numChars ++ bSharpEdges e.numChars (diffN e) ++
    b2Edges e

/-! ### Part 2: Syntactic Well-Formedness of `diffTA` -/

private lemma branch_length_le_sum {e : RegExpDNF} {B : List RegexTerm}
    (hB : B ∈ e.branches) : B.length ≤ (e.branches.map List.length).sum := by
  exact List.le_sum_of_mem (List.mem_map_of_mem hB)

private lemma branchBase_add_lt {e : RegExpDNF} {bIdx off : ℕ}
    (hb : bIdx < e.branches.length) (hoff : off < branchStride e) :
    branchBase e bIdx + off < diffNumLocs e := by
  unfold branchBase diffNumLocs
  have hmul : (bIdx + 1) * branchStride e ≤ e.branches.length * branchStride e :=
    Nat.mul_le_mul_right _ hb
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

private lemma concreteEdge_wf {numAct numLocs numClocks : ℕ}
    {src dst : ℕ} {guard : List ConcreteAtom} {action : Option ℕ} {reset : List ℕ}
    (hsrc : src < numLocs) (hdst : dst < numLocs)
    (hact : match action with | none => True | some a => a < numAct)
    (hg : ∀ a ∈ guard, a.clock < numClocks)
    (hr : ∀ c ∈ reset, c < numClocks) :
    (ConcreteEdge.mk src guard action reset dst).wellFormedBool
      numAct numLocs numClocks = true := by
  simp only [ConcreteEdge.wellFormedBool_def, ConcreteAtom.wellFormedBool_def, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨hsrc, hdst⟩, hg⟩, ?_⟩, hr⟩
  cases action with
  | none => simp
  | some a => simpa using hact

private lemma termEdges_wellFormed {A numLocs v u v' : ℕ} {t : RegexTerm}
    (hv : v < numLocs) (hu : u < numLocs) (hv' : v' < numLocs) :
    ∀ ce ∈ termEdges A v u v' t, ce.wellFormedBool (A + 1) numLocs 3 = true := by
  intro ce hce
  cases t with
  | char a =>
    dsimp only [termEdges] at hce
    split_ifs at hce with ha
    · simp only [List.mem_singleton] at hce; subst hce
      exact concreteEdge_wf hv hv' (by omega) (by simp) (by simp)
    · simp at hce
  | notChar a =>
    simp only [termEdges, List.mem_map, List.mem_filter, List.mem_range] at hce
    rcases hce with ⟨b, ⟨hb, _⟩, rfl⟩
    exact concreteEdge_wf hv hv' (by omega) (by simp) (by simp)
  | anyStar =>
    simp only [termEdges, List.mem_cons, List.mem_map, List.mem_range] at hce
    rcases hce with rfl | ⟨b, hb, rfl⟩
    · exact concreteEdge_wf hv hv' trivial (by simp) (by simp)
    · exact concreteEdge_wf hv hv (by omega) (by simp) (by simp)
  | anyPow k =>
    simp only [termEdges, List.mem_cons, List.mem_map, List.mem_range] at hce
    rcases hce with rfl | rfl | ⟨b, hb, rfl⟩
    · exact concreteEdge_wf hv hu trivial (by simp) (by simp)
    · exact concreteEdge_wf hu hv' trivial (by simp) (by simp)
    · exact concreteEdge_wf hu hu (by omega) (by simp) (by simp)
  | anyLt k =>
    simp only [termEdges, List.mem_cons, List.mem_map, List.mem_range] at hce
    rcases hce with rfl | rfl | ⟨b, hb, rfl⟩
    · exact concreteEdge_wf hv hu trivial (by simp) (by simp)
    · exact concreteEdge_wf hu hv' trivial (by simp) (by simp)
    · exact concreteEdge_wf hu hu (by omega) (by simp) (by simp)

/-- `diffTA e` is syntactically well-formed for every `e : RegExpDNF`. -/
theorem diffTA_wellFormed (e : RegExpDNF) : (diffTA e).WellFormed := by
  have h16 : e.numChars + 16 ≤ diffNumLocs e := Nat.le_add_right ..
  unfold diffTA; simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_replicate,
    List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨⟨⟨⟨⟨⟨by omega, trivial⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro l hl; rcases hl with rfl | rfl | rfl <;> omega
  · intro l hl; rcases hl with rfl | rfl | rfl | rfl <;> omega
  · intro inv hinv; rcases hinv with ⟨_, rfl⟩; simp
  · intro ce hce
    simp only [List.mem_append] at hce
    rcases hce with ((h0 | h1) | hS) | h2
    · -- `b0Edges`
      simp only [b0Edges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at h0
      rcases h0 with (rfl | rfl | rfl) | ⟨a, ha, (rfl | rfl) | ⟨b, ⟨hb, _⟩, rfl⟩⟩
      · exact concreteEdge_wf (by omega) (by omega) trivial (by simp) (by simp)
      · exact concreteEdge_wf (by omega) (by omega) trivial (by simp) (by simp)
      · exact concreteEdge_wf (by omega) (by omega) trivial (by simp) (by simp)
      · exact concreteEdge_wf (by omega) (by omega) ha (by simp) (by simp)
      · exact concreteEdge_wf (by omega) (by omega) ha (by simp) (by simp)
      · exact concreteEdge_wf (by omega) (by omega) hb (by simp) (by simp)
    · -- `b1Edges`
      simp only [b1Edges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_range] at h1
      rcases h1 with (rfl | rfl | rfl) | ⟨a, ha, rfl⟩
      · exact concreteEdge_wf (by omega) (by omega) trivial (by simp) (by simp)
      · exact concreteEdge_wf (by omega) (by omega) (by omega) (by simp) (by simp)
      · exact concreteEdge_wf (by omega) (by omega) trivial (by simp) (by simp)
      · exact concreteEdge_wf (by omega) (by omega) (by omega) (by simp) (by simp)
    · -- `bSharpEdges`
      simp only [bSharpEdges, List.mem_cons, List.mem_map] at hS
      rcases hS with rfl | ⟨ce', hce', rfl⟩
      · exact concreteEdge_wf (by omega) (by omega) trivial (by simp) (by simp)
      · have hwf' := countdownTA_wellFormed (diffN e)
        simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
          List.all_eq_true] at hwf'
        have hcewf := hwf'.1.2 ce' hce'
        simp only [ConcreteEdge.wellFormedBool_def, countdownTA_def, Bool.and_eq_true,
          List.all_eq_true] at hcewf
        have hsrc' : ce'.src < 6 := decide_eq_true_eq.mp hcewf.1.1.1.1
        have hdst' : ce'.dst < 6 := decide_eq_true_eq.mp hcewf.1.1.1.2
        apply concreteEdge_wf (by omega) (by omega) ?_
          (fun a ha ↦ by
            have := hcewf.1.1.2 a ha
            simp only [ConcreteAtom.wellFormedBool_def, decide_eq_true_eq] at this
            exact this)
          (fun c hc ↦ decide_eq_true_eq.mp (hcewf.2 c hc))
        cases hact : ce'.action with
        | none => trivial
        | some a => simp [hact] at hcewf
    · -- `b2Edges`
      simp only [b2Edges, List.mem_cons, List.mem_flatMap] at h2
      rcases h2 with rfl | ⟨⟨B, bIdx⟩, hmem, hce⟩
      · exact concreteEdge_wf (by omega) (by omega) trivial (by simp) (by simp)
      · rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, heq⟩
        simp only [List.length_zipIdx] at hj
        simp only [List.getElem_zipIdx, Prod.mk.injEq, Nat.zero_add] at heq
        have hbIdx : bIdx < e.branches.length := by omega
        have hBmem : B ∈ e.branches := heq.1 ▸ List.getElem_mem hj
        have hBlen : B.length ≤ (e.branches.map List.length).sum := branch_length_le_sum hBmem
        have hstride : 2 * B.length < branchStride e := by unfold branchStride; omega
        simp only [branchEdges, List.mem_cons, List.mem_flatMap] at hce
        rcases hce with rfl | rfl | ⟨⟨t, i⟩, hti, hce⟩
        · have hlt : branchBase e bIdx < diffNumLocs e := by
            simpa using branchBase_add_lt (off := 0) hbIdx
              (show 0 < branchStride e by unfold branchStride; omega)
          exact concreteEdge_wf (by omega) hlt trivial (by simp) (by simp)
        · have hlt : branchBase e bIdx + 2 * B.length < diffNumLocs e :=
            branchBase_add_lt (off := 2 * B.length) hbIdx hstride
          exact concreteEdge_wf hlt (by omega) (by omega) (by simp) (by simp)
        · have hi : i < B.length := by
            rcases List.mem_iff_getElem.mp hti with ⟨j', hj', heq'⟩
            simp only [List.length_zipIdx] at hj'
            simp only [List.getElem_zipIdx, Prod.mk.injEq, Nat.zero_add] at heq'
            omega
          have hv : branchBase e bIdx + 2 * i < diffNumLocs e :=
            branchBase_add_lt (off := 2 * i) hbIdx (by unfold branchStride; omega)
          have hu : branchBase e bIdx + 2 * i + 1 < diffNumLocs e := by
            simpa [Nat.add_assoc] using
              branchBase_add_lt (off := 2 * i + 1) hbIdx (by unfold branchStride; omega)
          have hv' : branchBase e bIdx + 2 * i + 2 < diffNumLocs e := by
            simpa [Nat.add_assoc] using
              branchBase_add_lt (off := 2 * i + 2) hbIdx (by unfold branchStride; omega)
          exact termEdges_wellFormed hv hu hv' ce hce
  · intro a ha
    have hnil : (List.replicate (diffNumLocs e) ([] : List ConcreteAtom)).getD 0 [] = [] := by
      cases h : diffNumLocs e with
      | zero => omega
      | succ m => simp [List.replicate_succ]
    rw [hnil] at ha
    simp at ha

/-- Semantic timed automaton of `diffTA e`. -/
abbrev diffTA' (e : RegExpDNF) :
    TimedAutomaton (Fin (e.numChars + 1)) (Fin (diffNumLocs e)) (Fin 3) :=
  (diffTA e).toTA (diffTA_wellFormed e)

/-! ### Part 3: Polynomial-Time Computability of `diffTA` -/

private lemma pt_unary_sum' : ComputableInPolyTime List.sum (encList encUnary) encUnary := by
  have hflat : ComputableInPolyTime (fun l : List ℕ ↦ l.flatMap List.range)
      (encList encUnary) (encList encUnary) :=
    ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.snd (encList encUnary) encUnary))
  have hlen : ComputableInPolyTime (fun l : List ℕ ↦ (l.flatMap List.range).length)
      (encList encUnary) encUnary :=
    (ComputableInPolyTime.length encUnary).comp hflat
  refine hlen.of_enc_eq fun l ↦ congrArg encUnary ?_
  simp [List.length_flatMap]

private lemma pt_diffN : ComputableInPolyTime diffN encRegExpDNF encNat := by
  have hexp : ComputableInPolyTime (fun e : RegExpDNF ↦ expBound e + 3) encRegExpDNF encUnary :=
    ComputableInPolyTime.unary_add.comp (computableInPolyTime_expBound.prod
      (ComputableInPolyTime.const 3))
  have hpow : ComputableInPolyTime (fun e : RegExpDNF ↦ 2 ^ (expBound e + 3))
      encRegExpDNF encNat :=
    ComputableInPolyTime.binary_two_pow.comp hexp
  exact ComputableInPolyTime.binary_add.comp (hpow.prod (ComputableInPolyTime.const 1))

private lemma pt_branchStride : ComputableInPolyTime branchStride encRegExpDNF encUnary := by
  have hbr : ComputableInPolyTime (fun e : RegExpDNF ↦ e.branches)
      encRegExpDNF encRegexBranchList := by fun_prop
  have hmap : ComputableInPolyTime (fun e : RegExpDNF ↦ e.branches.map List.length)
      encRegExpDNF (encList encUnary) :=
    (ComputableInPolyTime.map (ComputableInPolyTime.length encRegexTerm)).comp hbr
  have hsum : ComputableInPolyTime (fun e : RegExpDNF ↦ (e.branches.map List.length).sum)
      encRegExpDNF encUnary :=
    pt_unary_sum'.comp hmap
  have h2 : ComputableInPolyTime (fun e : RegExpDNF ↦ 2 * (e.branches.map List.length).sum)
      encRegExpDNF encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hsum)
  exact ComputableInPolyTime.unary_add.comp (h2.prod (ComputableInPolyTime.const 1))

private lemma pt_diffNumLocs : ComputableInPolyTime diffNumLocs encRegExpDNF encUnary := by
  have hA : ComputableInPolyTime (fun e : RegExpDNF ↦ e.numChars) encRegExpDNF encUnary := by
    fun_prop
  have hlen : ComputableInPolyTime (fun e : RegExpDNF ↦ e.branches.length)
      encRegExpDNF encUnary := by
    have hbr : ComputableInPolyTime (fun e : RegExpDNF ↦ e.branches)
        encRegExpDNF encRegexBranchList := by fun_prop
    exact (ComputableInPolyTime.length encRegexBranch).comp hbr
  have hmul : ComputableInPolyTime (fun e : RegExpDNF ↦ e.branches.length * branchStride e)
      encRegExpDNF encUnary :=
    ComputableInPolyTime.unary_mul.comp (hlen.prod pt_branchStride)
  have hA16 : ComputableInPolyTime (fun e : RegExpDNF ↦ e.numChars + 16)
      encRegExpDNF encUnary :=
    ComputableInPolyTime.unary_add.comp (hA.prod (ComputableInPolyTime.const 16))
  exact ComputableInPolyTime.unary_add.comp (hA16.prod hmul)

private lemma pt_cons {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} {g : α → List β}
    (hf : ComputableInPolyTime f encA encB)
    (hg : ComputableInPolyTime g encA (encList encB)) :
    ComputableInPolyTime (fun x ↦ f x :: g x) encA (encList encB) :=
  (ComputableInPolyTime.cons encB).comp (hf.prod hg)

private lemma pt_some {α : Type} {encA : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encA encUnary) :
    ComputableInPolyTime (fun x ↦ some (f x)) encA encUnaryOption := by
  fun_prop

private lemma pt_not {α : Type} {encA : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f encA encBool) :
    ComputableInPolyTime (fun x ↦ !(f x)) encA encBool := by
  fun_prop

private lemma pt_atom {α : Type} {encA : α ↪ List Bool}
    {c : α → ℕ} {op : α → CompOp} {b : α → ℕ}
    (hc : ComputableInPolyTime c encA encUnary)
    (hop : ComputableInPolyTime op encA encCompOp)
    (hb : ComputableInPolyTime b encA encNat) :
    ComputableInPolyTime (fun x ↦ ConcreteAtom.mk (c x) (op x) (b x)) encA encConcreteAtom := by
  fun_prop

private lemma pt_edge {α : Type} {encA : α ↪ List Bool}
    {src dst : α → ℕ} {g : α → List ConcreteAtom} {act : α → Option ℕ} {res : α → List ℕ}
    (hsrc : ComputableInPolyTime src encA encUnary)
    (hg : ComputableInPolyTime g encA encConcreteAtomList)
    (hact : ComputableInPolyTime act encA encUnaryOption)
    (hres : ComputableInPolyTime res encA encUnaryList)
    (hdst : ComputableInPolyTime dst encA encUnary) :
    ComputableInPolyTime (fun x ↦ ConcreteEdge.mk (src x) (g x) (act x) (res x) (dst x))
      encA encConcreteEdge := by
  fun_prop

private lemma pt_ta {α : Type} {encA : α ↪ List Bool}
    {nA nL nC init : α → ℕ} {priv fin : α → List ℕ}
    {invs : α → List (List ConcreteAtom)} {edges : α → List ConcreteEdge}
    (hnA : ComputableInPolyTime nA encA encUnary)
    (hnL : ComputableInPolyTime nL encA encUnary)
    (hnC : ComputableInPolyTime nC encA encUnary)
    (hinit : ComputableInPolyTime init encA encUnary)
    (hpriv : ComputableInPolyTime priv encA encUnaryList)
    (hfin : ComputableInPolyTime fin encA encUnaryList)
    (hinvs : ComputableInPolyTime invs encA encConcreteInvList)
    (hedges : ComputableInPolyTime edges encA encConcreteEdgeList) :
    ComputableInPolyTime
      (fun x ↦ ConcreteTA.mk (nA x) (nL x) (nC x) (init x) (priv x) (fin x) (invs x) (edges x))
      encA encConcreteTA := by
  fun_prop

private lemma pt_b0Edges : ComputableInPolyTime b0Edges encUnary encConcreteEdgeList := by
  let encP := encPair encUnary encUnary
  have hA1 : ComputableInPolyTime (fun A : ℕ ↦ A + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp
      (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 1))
  have hrange : ComputableInPolyTime (fun A : ℕ ↦ List.range (A + 1))
      encUnary (encList encUnary) :=
    ComputableInPolyTime.range.comp hA1
  have hbody : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦
        [ConcreteEdge.mk 1 [] (some p.2) [0] (4 + p.2),
         ConcreteEdge.mk 1 [⟨0, .gt, 0⟩, ⟨0, .lt, 2⟩] (some p.2) [] 2] ++
        ((List.range (p.1 + 1)).filter fun b ↦ decide (b ≠ p.2)).map fun b ↦
          ConcreteEdge.mk (4 + p.2) [⟨0, .eq, 0⟩] (some b) [] 2)
      encP encConcreteEdgeList := by
    have hfilt : ComputableInPolyTime
        (fun p : ℕ × ℕ ↦ (List.range (p.1 + 1)).filter fun b ↦ decide (b ≠ p.2))
        encP (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput
        (list := fun p : ℕ × ℕ ↦ List.range (p.1 + 1))
        (test := fun (p : ℕ × ℕ) (b : ℕ) ↦ decide (b ≠ p.2))
        (hrange.comp (ComputableInPolyTime.fst encUnary encUnary)) ?_
      have heq : ComputableInPolyTime
          (fun q : (ℕ × ℕ) × ℕ ↦ !(decide (q.2 = q.1.2)))
          (encPair encP encUnary) encBool := by fun_prop
      exact heq.of_enc_eq fun q ↦ by cases h : decide (q.2 = q.1.2) <;> simp_all
    have hmap : ComputableInPolyTime
        (fun p : ℕ × ℕ ↦ ((List.range (p.1 + 1)).filter fun b ↦ decide (b ≠ p.2)).map fun b ↦
          ConcreteEdge.mk (4 + p.2) [⟨0, .eq, 0⟩] (some b) [] 2)
        encP encConcreteEdgeList := by
      refine ComputableInPolyTime.mapWith
        (par := fun p : ℕ × ℕ ↦ 4 + p.2)
        (list := fun p : ℕ × ℕ ↦ (List.range (p.1 + 1)).filter fun b ↦ decide (b ≠ p.2))
        (f := fun q : ℕ × ℕ ↦ ConcreteEdge.mk q.1 [⟨0, .eq, 0⟩] (some q.2) [] 2)
        (by fun_prop) (by fun_prop) hfilt
    have hpre : ComputableInPolyTime
        (fun p : ℕ × ℕ ↦
          [ConcreteEdge.mk 1 [] (some p.2) [0] (4 + p.2),
           ConcreteEdge.mk 1 [⟨0, .gt, 0⟩, ⟨0, .lt, 2⟩] (some p.2) [] 2])
        encP encConcreteEdgeList := by fun_prop
    exact (ComputableInPolyTime.listAppend encConcreteEdge).comp (hpre.prod hmap)
  have hflat : ComputableInPolyTime
      (fun A : ℕ ↦ (List.range (A + 1)).flatMap fun a ↦
        [ConcreteEdge.mk 1 [] (some a) [0] (4 + a),
         ConcreteEdge.mk 1 [⟨0, .gt, 0⟩, ⟨0, .lt, 2⟩] (some a) [] 2] ++
        ((List.range (A + 1)).filter fun b ↦ decide (b ≠ a)).map fun b ↦
          ConcreteEdge.mk (4 + a) [⟨0, .eq, 0⟩] (some b) [] 2)
      encUnary encConcreteEdgeList :=
    ComputableInPolyTime.flatMapWithInput hrange hbody
  have hhead : ComputableInPolyTime
      (fun _ : ℕ ↦ ([⟨0, [⟨0, .eq, 0⟩], none, [], 1⟩, ⟨1, [⟨0, .eq, 2⟩], none, [0], 1⟩,
        ⟨2, [], none, [], 3⟩] : List ConcreteEdge))
      encUnary encConcreteEdgeList := ComputableInPolyTime.const _
  exact (ComputableInPolyTime.listAppend encConcreteEdge).comp (hhead.prod hflat)

private lemma pt_b1Edges : ComputableInPolyTime b1Edges encUnary encConcreteEdgeList := by
  have hhead : ComputableInPolyTime
      (fun A : ℕ ↦
        [ConcreteEdge.mk 0 [⟨0, .eq, 0⟩] none [] (A + 5),
         ConcreteEdge.mk (A + 5) [⟨0, .eq, 2⟩] (some A) [0] (A + 6),
         ConcreteEdge.mk (A + 6) [⟨0, .ge, 2⟩] none [] (A + 7)])
      encUnary encConcreteEdgeList := by fun_prop
  have htail : ComputableInPolyTime
      (fun A : ℕ ↦ (List.range A).map fun a ↦
        ConcreteEdge.mk (A + 5) [⟨0, .eq, 2⟩] (some a) [0] (A + 5))
      encUnary encConcreteEdgeList :=
    ComputableInPolyTime.mapWith
      (par := fun A : ℕ ↦ A + 5) (list := List.range)
      (f := fun q : ℕ × ℕ ↦ ConcreteEdge.mk q.1 [⟨0, .eq, 2⟩] (some q.2) [0] q.1)
      (by fun_prop) (by fun_prop) ComputableInPolyTime.range
  exact (ComputableInPolyTime.listAppend encConcreteEdge).comp (hhead.prod htail)

private lemma pt_bSharpEdges :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ bSharpEdges p.1 p.2)
      (encPair encUnary encNat) encConcreteEdgeList := by
  let encP := encPair encUnary encNat
  have hcd : ComputableInPolyTime (fun p : ℕ × ℕ ↦ (countdownTA p.2).edges)
      encP encConcreteEdgeList := by
    have h1 : ComputableInPolyTime (fun A : ConcreteTA ↦ A.edges)
        encConcreteTA encConcreteEdgeList := by fun_prop
    exact h1.comp (computableInPolyTime_countdownTA.comp (ComputableInPolyTime.snd encUnary encNat))
  have hshift : ComputableInPolyTime
      (fun q : ℕ × ConcreteEdge ↦
        ConcreteEdge.mk (q.2.src + q.1) q.2.guard q.2.action q.2.reset (q.2.dst + q.1))
      (encPair encUnary encConcreteEdge) encConcreteEdge := by fun_prop
  have hmap : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ (countdownTA p.2).edges.map fun ce ↦
        ConcreteEdge.mk (ce.src + (p.1 + 8)) ce.guard ce.action ce.reset (ce.dst + (p.1 + 8)))
      encP encConcreteEdgeList :=
    ComputableInPolyTime.mapWith (par := fun p : ℕ × ℕ ↦ p.1 + 8)
      (list := fun p : ℕ × ℕ ↦ (countdownTA p.2).edges)
      (f := fun q : ℕ × ConcreteEdge ↦
        ConcreteEdge.mk (q.2.src + q.1) q.2.guard q.2.action q.2.reset (q.2.dst + q.1))
      hshift (by fun_prop) hcd
  have hdisp : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ ConcreteEdge.mk 0 [⟨0, .eq, 0⟩] none [] (p.1 + 8))
      encP encConcreteEdge := by fun_prop
  exact (ComputableInPolyTime.cons encConcreteEdge).comp (hdisp.prod hmap)

private lemma pt_termEdges :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × RegexTerm ↦ termEdges q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2)
      (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encRegexTerm)
      encConcreteEdgeList := by
  let encQ :=
    encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encRegexTerm
  have hdec : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × RegexTerm ↦ regexTermToTuple q.2)
      encQ (encPair encUnary (encPair encUnary encNat)) :=
    (ComputableInPolyTime.id'.of_enc_eq (fun _ ↦ rfl)).comp (ComputableInPolyTime.snd _ _)
  have hA : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × RegexTerm ↦ q.1.1.1)
      encQ encUnary := by fun_prop
  have hv : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × RegexTerm ↦ q.1.1.2)
      encQ encUnary := by fun_prop
  have hu : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × RegexTerm ↦ q.1.2.1)
      encQ encUnary := by fun_prop
  have hv' : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × RegexTerm ↦ q.1.2.2)
      encQ encUnary := by fun_prop
  have htag : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × RegexTerm ↦
      (regexTermToTuple q.2).1) encQ encUnary :=
    (ComputableInPolyTime.fst encUnary (encPair encUnary encNat)).comp hdec
  have huArg : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × RegexTerm ↦
      (regexTermToTuple q.2).2.1) encQ encUnary :=
    (ComputableInPolyTime.fst encUnary encNat).comp
      ((ComputableInPolyTime.snd encUnary (encPair encUnary encNat)).comp hdec)
  have hbArg : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × RegexTerm ↦
      (regexTermToTuple q.2).2.2) encQ encNat :=
    (ComputableInPolyTime.snd encUnary encNat).comp
      ((ComputableInPolyTime.snd encUnary (encPair encUnary encNat)).comp hdec)
  have h2k : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × RegexTerm ↦
      (regexTermToTuple q.2).2.2 + (regexTermToTuple q.2).2.2) encQ encNat :=
    ComputableInPolyTime.binary_add' hbArg hbArg
  have hchar : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × RegexTerm ↦
        if decide ((regexTermToTuple q.2).2.1 < q.1.1.1) then
          [ConcreteEdge.mk q.1.1.2 [⟨0, .eq, 2⟩] (some (regexTermToTuple q.2).2.1) [0] q.1.2.2]
        else [])
      encQ encConcreteEdgeList := by
    have hcond : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × RegexTerm ↦
          decide ((regexTermToTuple q.2).2.1 < q.1.1.1)) encQ encBool :=
      ComputableInPolyTime.unary_lt.comp (huArg.prod hA)
    have hact := pt_some huArg
    have hedge := pt_edge hv (ComputableInPolyTime.const ([⟨0, .eq, 2⟩] : List ConcreteAtom))
      hact (ComputableInPolyTime.const [0]) hv'
    have hthen := (ComputableInPolyTime.cons encConcreteEdge).comp
      (hedge.prod (ComputableInPolyTime.const []))
    exact ComputableInPolyTime.ite hcond hthen (ComputableInPolyTime.const [])
  have hnotChar : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × RegexTerm ↦
        ((List.range q.1.1.1).filter fun b ↦ decide (b ≠ (regexTermToTuple q.2).2.1)).map fun b ↦
          ConcreteEdge.mk q.1.1.2 [⟨0, .eq, 2⟩] (some b) [0] q.1.2.2)
      encQ encConcreteEdgeList := by
    have hfilt : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × RegexTerm ↦
          (List.range q.1.1.1).filter fun b ↦ decide (b ≠ (regexTermToTuple q.2).2.1))
        encQ (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hA) ?_
      have hL := ComputableInPolyTime.snd encQ encUnary
      have hR := huArg.comp (ComputableInPolyTime.fst encQ encUnary)
      have heq : ComputableInPolyTime
          (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × RegexTerm) × ℕ ↦
            !(decide (p.2 = (regexTermToTuple p.1.2).2.1)))
          (encPair encQ encUnary) encBool :=
        pt_not (ComputableInPolyTime.decide_eq' hL hR)
      exact heq.of_enc_eq fun p ↦ by
        cases h : decide (p.2 = (regexTermToTuple p.1.2).2.1) <;> simp_all
    have hf : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × ℕ ↦ ConcreteEdge.mk p.1.1 [⟨0, .eq, 2⟩] (some p.2) [0] p.1.2)
        (encPair (encPair encUnary encUnary) encUnary) encConcreteEdge :=
      pt_edge
        ((ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.const ([⟨0, .eq, 2⟩] : List ConcreteAtom))
        (pt_some (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary))
        (ComputableInPolyTime.const [0])
        ((ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.fst _ _))
    exact ComputableInPolyTime.mapWith
      (par := fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × RegexTerm ↦ (q.1.1.2, q.1.2.2))
      (f := fun p : (ℕ × ℕ) × ℕ ↦ ConcreteEdge.mk p.1.1 [⟨0, .eq, 2⟩] (some p.2) [0] p.1.2)
      hf (hv.prod hv') hfilt
  have hstar : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × RegexTerm ↦
        ConcreteEdge.mk q.1.1.2 [⟨0, .eq, 0⟩] none [] q.1.2.2 ::
        (List.range q.1.1.1).map fun b ↦
          ConcreteEdge.mk q.1.1.2 [⟨0, .eq, 2⟩] (some b) [0] q.1.1.2)
      encQ encConcreteEdgeList := by
    have hf : ComputableInPolyTime
        (fun p : ℕ × ℕ ↦ ConcreteEdge.mk p.1 [⟨0, .eq, 2⟩] (some p.2) [0] p.1)
        (encPair encUnary encUnary) encConcreteEdge :=
      pt_edge (ComputableInPolyTime.fst encUnary encUnary)
        (ComputableInPolyTime.const ([⟨0, .eq, 2⟩] : List ConcreteAtom))
        (pt_some (ComputableInPolyTime.snd encUnary encUnary))
        (ComputableInPolyTime.const [0]) (ComputableInPolyTime.fst encUnary encUnary)
    have hloop : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × RegexTerm ↦
          (List.range q.1.1.1).map fun b ↦
            ConcreteEdge.mk q.1.1.2 [⟨0, .eq, 2⟩] (some b) [0] q.1.1.2)
        encQ encConcreteEdgeList :=
      ComputableInPolyTime.mapWith (par := fun q ↦ q.1.1.2)
        (f := fun p : ℕ × ℕ ↦ ConcreteEdge.mk p.1 [⟨0, .eq, 2⟩] (some p.2) [0] p.1)
        hf hv (ComputableInPolyTime.range.comp hA)
    have h0 : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × RegexTerm ↦
          ConcreteEdge.mk q.1.1.2 [⟨0, .eq, 0⟩] none [] q.1.2.2)
        encQ encConcreteEdge :=
      pt_edge hv (ComputableInPolyTime.const ([⟨0, .eq, 0⟩] : List ConcreteAtom))
        (ComputableInPolyTime.const none) (ComputableInPolyTime.const []) hv'
    exact pt_cons h0 hloop
  have hpow : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × RegexTerm ↦
        let k2 := (regexTermToTuple q.2).2.2 + (regexTermToTuple q.2).2.2
        ConcreteEdge.mk q.1.1.2 [⟨0, .eq, 0⟩] none [1] q.1.2.1 ::
        ConcreteEdge.mk q.1.2.1 [⟨0, .eq, 0⟩, ⟨1, .eq, k2⟩] none [] q.1.2.2 ::
        (List.range q.1.1.1).map fun b ↦
          ConcreteEdge.mk q.1.2.1 [⟨0, .eq, 2⟩, ⟨1, .le, k2⟩] (some b) [0] q.1.2.1)
      encQ encConcreteEdgeList := by
    have hf : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × ℕ ↦
          ConcreteEdge.mk p.1.1 [⟨0, .eq, 2⟩, ⟨1, .le, p.1.2⟩] (some p.2) [0] p.1.1)
        (encPair (encPair encUnary encNat) encUnary) encConcreteEdge := by
      have huP := (ComputableInPolyTime.fst encUnary encNat).comp
        (ComputableInPolyTime.fst (encPair encUnary encNat) encUnary)
      have hkP := (ComputableInPolyTime.snd encUnary encNat).comp
        (ComputableInPolyTime.fst (encPair encUnary encNat) encUnary)
      have ha2 := pt_atom (ComputableInPolyTime.const 1) (ComputableInPolyTime.const .le) hkP
      have hg := pt_cons (ComputableInPolyTime.const (ConcreteAtom.mk 0 .eq 2))
        (pt_cons ha2 (ComputableInPolyTime.const []))
      exact pt_edge huP hg
        (pt_some (ComputableInPolyTime.snd (encPair encUnary encNat) encUnary))
        (ComputableInPolyTime.const [0]) huP
    have hloop : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × RegexTerm ↦
          (List.range q.1.1.1).map fun b ↦
            ConcreteEdge.mk q.1.2.1
              [⟨0, .eq, 2⟩, ⟨1, .le, (regexTermToTuple q.2).2.2 + (regexTermToTuple q.2).2.2⟩]
              (some b) [0] q.1.2.1)
        encQ encConcreteEdgeList :=
      ComputableInPolyTime.mapWith
        (par := fun q ↦ (q.1.2.1, (regexTermToTuple q.2).2.2 + (regexTermToTuple q.2).2.2))
        (f := fun p : (ℕ × ℕ) × ℕ ↦
          ConcreteEdge.mk p.1.1 [⟨0, .eq, 2⟩, ⟨1, .le, p.1.2⟩] (some p.2) [0] p.1.1)
        hf (hu.prod h2k) (ComputableInPolyTime.range.comp hA)
    have he1 : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × RegexTerm ↦
          ConcreteEdge.mk q.1.1.2 [⟨0, .eq, 0⟩] none [1] q.1.2.1) encQ encConcreteEdge :=
      pt_edge hv (ComputableInPolyTime.const ([⟨0, .eq, 0⟩] : List ConcreteAtom))
        (ComputableInPolyTime.const none) (ComputableInPolyTime.const [1]) hu
    have he2 : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × RegexTerm ↦
          ConcreteEdge.mk q.1.2.1
            [⟨0, .eq, 0⟩, ⟨1, .eq, (regexTermToTuple q.2).2.2 + (regexTermToTuple q.2).2.2⟩]
            none [] q.1.2.2) encQ encConcreteEdge := by
      have ha2 := pt_atom (ComputableInPolyTime.const 1) (ComputableInPolyTime.const .eq) h2k
      have hg := pt_cons (ComputableInPolyTime.const (ConcreteAtom.mk 0 .eq 0))
        (pt_cons ha2 (ComputableInPolyTime.const []))
      exact pt_edge hu hg (ComputableInPolyTime.const none) (ComputableInPolyTime.const []) hv'
    exact pt_cons he1 (pt_cons he2 hloop)
  have hlt : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × RegexTerm ↦
        let k2 := (regexTermToTuple q.2).2.2 + (regexTermToTuple q.2).2.2
        ConcreteEdge.mk q.1.1.2 [⟨0, .eq, 0⟩] none [1] q.1.2.1 ::
        ConcreteEdge.mk q.1.2.1 [⟨0, .eq, 0⟩, ⟨1, .lt, k2⟩] none [] q.1.2.2 ::
        (List.range q.1.1.1).map fun b ↦
          ConcreteEdge.mk q.1.2.1 [⟨0, .eq, 2⟩, ⟨1, .lt, k2⟩] (some b) [0] q.1.2.1)
      encQ encConcreteEdgeList := by
    have hf : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × ℕ ↦
          ConcreteEdge.mk p.1.1 [⟨0, .eq, 2⟩, ⟨1, .lt, p.1.2⟩] (some p.2) [0] p.1.1)
        (encPair (encPair encUnary encNat) encUnary) encConcreteEdge := by
      have huP := (ComputableInPolyTime.fst encUnary encNat).comp
        (ComputableInPolyTime.fst (encPair encUnary encNat) encUnary)
      have hkP := (ComputableInPolyTime.snd encUnary encNat).comp
        (ComputableInPolyTime.fst (encPair encUnary encNat) encUnary)
      have ha2 := pt_atom (ComputableInPolyTime.const 1) (ComputableInPolyTime.const .lt) hkP
      have hg := pt_cons (ComputableInPolyTime.const (ConcreteAtom.mk 0 .eq 2))
        (pt_cons ha2 (ComputableInPolyTime.const []))
      exact pt_edge huP hg
        (pt_some (ComputableInPolyTime.snd (encPair encUnary encNat) encUnary))
        (ComputableInPolyTime.const [0]) huP
    have hloop : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × RegexTerm ↦
          (List.range q.1.1.1).map fun b ↦
            ConcreteEdge.mk q.1.2.1
              [⟨0, .eq, 2⟩, ⟨1, .lt, (regexTermToTuple q.2).2.2 + (regexTermToTuple q.2).2.2⟩]
              (some b) [0] q.1.2.1)
        encQ encConcreteEdgeList :=
      ComputableInPolyTime.mapWith
        (par := fun q ↦ (q.1.2.1, (regexTermToTuple q.2).2.2 + (regexTermToTuple q.2).2.2))
        (f := fun p : (ℕ × ℕ) × ℕ ↦
          ConcreteEdge.mk p.1.1 [⟨0, .eq, 2⟩, ⟨1, .lt, p.1.2⟩] (some p.2) [0] p.1.1)
        hf (hu.prod h2k) (ComputableInPolyTime.range.comp hA)
    have he1 : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × RegexTerm ↦
          ConcreteEdge.mk q.1.1.2 [⟨0, .eq, 0⟩] none [1] q.1.2.1) encQ encConcreteEdge :=
      pt_edge hv (ComputableInPolyTime.const ([⟨0, .eq, 0⟩] : List ConcreteAtom))
        (ComputableInPolyTime.const none) (ComputableInPolyTime.const [1]) hu
    have he2 : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × RegexTerm ↦
          ConcreteEdge.mk q.1.2.1
            [⟨0, .eq, 0⟩, ⟨1, .lt, (regexTermToTuple q.2).2.2 + (regexTermToTuple q.2).2.2⟩]
            none [] q.1.2.2) encQ encConcreteEdge := by
      have ha2 := pt_atom (ComputableInPolyTime.const 1) (ComputableInPolyTime.const .lt) h2k
      have hg := pt_cons (ComputableInPolyTime.const (ConcreteAtom.mk 0 .eq 0))
        (pt_cons ha2 (ComputableInPolyTime.const []))
      exact pt_edge hu hg (ComputableInPolyTime.const none) (ComputableInPolyTime.const []) hv'
    exact pt_cons he1 (pt_cons he2 hloop)
  have htagEq (n : ℕ) : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × RegexTerm ↦ decide ((regexTermToTuple q.2).1 = n))
      encQ encBool :=
    ComputableInPolyTime.decide_eq' htag (ComputableInPolyTime.const n)
  have hall :=
    ComputableInPolyTime.ite (htagEq 0) hchar <|
    ComputableInPolyTime.ite (htagEq 1) hnotChar <|
    ComputableInPolyTime.ite (htagEq 2) hstar <|
    ComputableInPolyTime.ite (htagEq 3) hpow hlt
  refine hall.of_enc_eq fun ⟨⟨⟨A, v⟩, ⟨u, v'⟩⟩, t⟩ ↦ congrArg encConcreteEdgeList ?_
  cases t with
  | char a =>
    simp only [termEdges, regexTermToTuple_def]
    by_cases h : a < A <;> simp [h]
  | notChar a => simp only [termEdges, regexTermToTuple_def]; rfl
  | anyStar => simp [termEdges, regexTermToTuple_def]
  | anyPow k => simp [termEdges, regexTermToTuple_def]
  | anyLt k => simp [termEdges, regexTermToTuple_def]

private lemma pt_branchEdges :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × List RegexTerm ↦ branchEdges q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) encRegexBranch) encConcreteEdgeList := by
  let encQ := encPair (encPair encUnary encUnary) encRegexBranch
  have hzip : ComputableInPolyTime (fun q : (ℕ × ℕ) × List RegexTerm ↦ q.2.zipIdx)
      encQ (encList (encPair encRegexTerm encUnary)) :=
    (ComputableInPolyTime.zipIdx encRegexTerm).comp (ComputableInPolyTime.snd _ _)
  have hbody : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List RegexTerm) × (RegexTerm × ℕ) ↦
        termEdges p.1.1.1 (p.1.1.2 + 2 * p.2.2) (p.1.1.2 + 2 * p.2.2 + 1)
          (p.1.1.2 + 2 * p.2.2 + 2) p.2.1)
      (encPair encQ (encPair encRegexTerm encUnary)) encConcreteEdgeList := by
    have harg : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × List RegexTerm) × (RegexTerm × ℕ) ↦
          (((p.1.1.1, p.1.1.2 + 2 * p.2.2),
            (p.1.1.2 + 2 * p.2.2 + 1, p.1.1.2 + 2 * p.2.2 + 2)), p.2.1))
        (encPair encQ (encPair encRegexTerm encUnary))
        (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
          encRegexTerm) := by fun_prop
    exact (pt_termEdges.comp harg).of_enc_eq fun _ ↦ rfl
  have hflat : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List RegexTerm ↦
        q.2.zipIdx.flatMap fun p ↦
          termEdges q.1.1 (q.1.2 + 2 * p.2) (q.1.2 + 2 * p.2 + 1) (q.1.2 + 2 * p.2 + 2) p.1)
      encQ encConcreteEdgeList :=
    ComputableInPolyTime.flatMapWithInput hzip hbody
  have hfstQ := ComputableInPolyTime.fst (encPair encUnary encUnary) encRegexBranch
  have hA : ComputableInPolyTime (fun q : (ℕ × ℕ) × List RegexTerm ↦ q.1.1) encQ encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp hfstQ
  have hbase : ComputableInPolyTime (fun q : (ℕ × ℕ) × List RegexTerm ↦ q.1.2) encQ encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp hfstQ
  have he0 : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List RegexTerm ↦ ConcreteEdge.mk 0 [⟨0, .eq, 0⟩] none [] q.1.2)
      encQ encConcreteEdge :=
    pt_edge (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.const ([⟨0, .eq, 0⟩] : List ConcreteAtom))
      (ComputableInPolyTime.const none) (ComputableInPolyTime.const []) hbase
  have he1 : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List RegexTerm ↦
        ConcreteEdge.mk (q.1.2 + 2 * q.2.length) [⟨0, .eq, 2⟩] (some q.1.1) [0] (q.1.1 + 14))
      encQ encConcreteEdge := by
    have hlen : ComputableInPolyTime (fun q : (ℕ × ℕ) × List RegexTerm ↦ q.2.length)
        encQ encUnary :=
      (ComputableInPolyTime.length encRegexTerm).comp
        (ComputableInPolyTime.snd (encPair encUnary encUnary) encRegexBranch)
    have hsrc : ComputableInPolyTime (fun q : (ℕ × ℕ) × List RegexTerm ↦ q.1.2 + 2 * q.2.length)
        encQ encUnary :=
      ComputableInPolyTime.unary_add.comp
        (hbase.prod (ComputableInPolyTime.unary_mul.comp
          ((ComputableInPolyTime.const 2).prod hlen)))
    have hdst : ComputableInPolyTime (fun q : (ℕ × ℕ) × List RegexTerm ↦ q.1.1 + 14)
        encQ encUnary :=
      ComputableInPolyTime.unary_add.comp (hA.prod (ComputableInPolyTime.const 14))
    exact pt_edge hsrc (ComputableInPolyTime.const ([⟨0, .eq, 2⟩] : List ConcreteAtom))
      (pt_some hA) (ComputableInPolyTime.const [0]) hdst
  exact (pt_cons he0 (pt_cons he1 hflat)).of_enc_eq fun _ ↦ rfl

private lemma pt_b2Edges : ComputableInPolyTime b2Edges encRegExpDNF encConcreteEdgeList := by
  have hA0 : ComputableInPolyTime (fun e : RegExpDNF ↦ e.numChars) encRegExpDNF encUnary := by
    fun_prop
  have hbr0 : ComputableInPolyTime (fun e : RegExpDNF ↦ e.branches)
      encRegExpDNF encRegexBranchList := by fun_prop
  have hzip : ComputableInPolyTime (fun e : RegExpDNF ↦ e.branches.zipIdx)
      encRegExpDNF (encList (encPair encRegexBranch encUnary)) :=
    (ComputableInPolyTime.zipIdx encRegexBranch).comp hbr0
  have hbody : ComputableInPolyTime
      (fun p : RegExpDNF × (List RegexTerm × ℕ) ↦
        branchEdges p.1.numChars (branchBase p.1 p.2.2) p.2.1)
      (encPair encRegExpDNF (encPair encRegexBranch encUnary)) encConcreteEdgeList := by
    let encP := encPair encRegExpDNF (encPair encRegexBranch encUnary)
    have hfstP := ComputableInPolyTime.fst encRegExpDNF (encPair encRegexBranch encUnary)
    have hsndP := ComputableInPolyTime.snd encRegExpDNF (encPair encRegexBranch encUnary)
    have hA : ComputableInPolyTime (fun p : RegExpDNF × (List RegexTerm × ℕ) ↦ p.1.numChars)
        encP encUnary := hA0.comp hfstP
    have hB : ComputableInPolyTime (fun p : RegExpDNF × (List RegexTerm × ℕ) ↦ p.2.1)
        encP encRegexBranch := (ComputableInPolyTime.fst encRegexBranch encUnary).comp hsndP
    have hb : ComputableInPolyTime (fun p : RegExpDNF × (List RegexTerm × ℕ) ↦ p.2.2)
        encP encUnary := (ComputableInPolyTime.snd encRegexBranch encUnary).comp hsndP
    have hst : ComputableInPolyTime (fun p : RegExpDNF × (List RegexTerm × ℕ) ↦ branchStride p.1)
        encP encUnary := pt_branchStride.comp hfstP
    have hbase : ComputableInPolyTime
        (fun p : RegExpDNF × (List RegexTerm × ℕ) ↦ branchBase p.1 p.2.2)
        encP encUnary :=
      (ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_add.comp (hA.prod (ComputableInPolyTime.const 16))).prod
          (ComputableInPolyTime.unary_mul.comp (hb.prod hst)))).of_enc_eq fun _ ↦ rfl
    exact (pt_branchEdges.comp ((hA.prod hbase).prod hB)).of_enc_eq fun _ ↦ rfl
  have hflat : ComputableInPolyTime
      (fun e : RegExpDNF ↦ e.branches.zipIdx.flatMap fun p ↦
        branchEdges e.numChars (branchBase e p.2) p.1)
      encRegExpDNF encConcreteEdgeList :=
    ComputableInPolyTime.flatMapWithInput hzip hbody
  have hexit : ComputableInPolyTime
      (fun e : RegExpDNF ↦
        ConcreteEdge.mk (e.numChars + 14) [⟨0, .ge, 1⟩] none [] (e.numChars + 15))
      encRegExpDNF encConcreteEdge :=
    pt_edge (ComputableInPolyTime.unary_add.comp (hA0.prod (ComputableInPolyTime.const 14)))
      (ComputableInPolyTime.const ([⟨0, .ge, 1⟩] : List ConcreteAtom))
      (ComputableInPolyTime.const none) (ComputableInPolyTime.const [])
      (ComputableInPolyTime.unary_add.comp (hA0.prod (ComputableInPolyTime.const 15)))
  exact (pt_cons hexit hflat).of_enc_eq fun _ ↦ rfl

/-- `e ↦ diffTA e` is computable in polynomial time. -/
theorem computableInPolyTime_diffTA :
    ComputableInPolyTime diffTA encRegExpDNF encConcreteTA := by
  have hA : ComputableInPolyTime (fun e : RegExpDNF ↦ e.numChars) encRegExpDNF encUnary := by
    fun_prop
  have hN : ComputableInPolyTime diffN encRegExpDNF encNat := pt_diffN
  have hAct : ComputableInPolyTime (fun e : RegExpDNF ↦ e.numChars + 1) encRegExpDNF encUnary :=
    ComputableInPolyTime.unary_add.comp (hA.prod (ComputableInPolyTime.const 1))
  have hLocs : ComputableInPolyTime diffNumLocs encRegExpDNF encUnary := pt_diffNumLocs
  have hAadd (c : ℕ) : ComputableInPolyTime (fun e : RegExpDNF ↦ e.numChars + c)
      encRegExpDNF encUnary :=
    ComputableInPolyTime.unary_add.comp (hA.prod (ComputableInPolyTime.const c))
  have hpriv : ComputableInPolyTime
      (fun e : RegExpDNF ↦ ([1, e.numChars + 12, e.numChars + 14] : List ℕ))
      encRegExpDNF encUnaryList :=
    pt_cons (ComputableInPolyTime.const 1)
      (pt_cons (hAadd 12) (pt_cons (hAadd 14) (ComputableInPolyTime.const [])))
  have hfin : ComputableInPolyTime
      (fun e : RegExpDNF ↦ ([3, e.numChars + 7, e.numChars + 13, e.numChars + 15] : List ℕ))
      encRegExpDNF encUnaryList :=
    pt_cons (ComputableInPolyTime.const 3)
      (pt_cons (hAadd 7)
        (pt_cons (hAadd 13) (pt_cons (hAadd 15) (ComputableInPolyTime.const []))))
  have hinv : ComputableInPolyTime
      (fun e : RegExpDNF ↦ List.replicate (diffNumLocs e) ([] : List ConcreteAtom))
      encRegExpDNF encConcreteInvList :=
    ComputableInPolyTime.replicate hLocs (ComputableInPolyTime.const [])
  have he0 : ComputableInPolyTime (fun e : RegExpDNF ↦ b0Edges e.numChars)
      encRegExpDNF encConcreteEdgeList := (pt_b0Edges.comp hA).of_enc_eq fun _ ↦ rfl
  have he1 : ComputableInPolyTime (fun e : RegExpDNF ↦ b1Edges e.numChars)
      encRegExpDNF encConcreteEdgeList := (pt_b1Edges.comp hA).of_enc_eq fun _ ↦ rfl
  have heS : ComputableInPolyTime (fun e : RegExpDNF ↦ bSharpEdges e.numChars (diffN e))
      encRegExpDNF encConcreteEdgeList := (pt_bSharpEdges.comp (hA.prod hN)).of_enc_eq fun _ ↦ rfl
  have he2 : ComputableInPolyTime b2Edges encRegExpDNF encConcreteEdgeList := pt_b2Edges
  have hedges : ComputableInPolyTime
      (fun e : RegExpDNF ↦
        b0Edges e.numChars ++ b1Edges e.numChars ++ bSharpEdges e.numChars (diffN e) ++ b2Edges e)
      encRegExpDNF encConcreteEdgeList := by
    have h01 := ((ComputableInPolyTime.listAppend encConcreteEdge).comp
      (he0.prod he1)).of_enc_eq fun _ ↦ rfl
    have h01S := ((ComputableInPolyTime.listAppend encConcreteEdge).comp
      (h01.prod heS)).of_enc_eq fun _ ↦ rfl
    exact ((ComputableInPolyTime.listAppend encConcreteEdge).comp
      (h01S.prod he2)).of_enc_eq fun _ ↦ rfl
  exact (pt_ta hAct hLocs (ComputableInPolyTime.const 3) (ComputableInPolyTime.const 0)
    hpriv hfin hinv hedges).of_enc_eq fun _ ↦ rfl

/-! ### Public characterization lemmas for cross-module rewriting -/

theorem diffN_def (e : RegExpDNF) : diffN e = 2 ^ (expBound e + 3) + 1 := rfl

theorem branchStride_def (e : RegExpDNF) :
    branchStride e = 2 * (e.branches.map List.length).sum + 1 := rfl

theorem branchBase_def (e : RegExpDNF) (bIdx : ℕ) :
    branchBase e bIdx = e.numChars + 16 + bIdx * branchStride e := rfl

theorem diffNumLocs_def (e : RegExpDNF) :
    diffNumLocs e = e.numChars + 16 + e.branches.length * branchStride e := rfl

theorem b0Edges_def (A : ℕ) :
    b0Edges A =
      [ ⟨0, [⟨0, .eq, 0⟩], none, [], 1⟩,
        ⟨1, [⟨0, .eq, 2⟩], none, [0], 1⟩,
        ⟨2, [], none, [], 3⟩ ] ++
      (List.range (A + 1)).flatMap fun a ↦
        [ ⟨1, [], some a, [0], 4 + a⟩,
          ⟨1, [⟨0, .gt, 0⟩, ⟨0, .lt, 2⟩], some a, [], 2⟩ ] ++
        ((List.range (A + 1)).filter fun b ↦ decide (b ≠ a)).map fun b ↦
          ⟨4 + a, [⟨0, .eq, 0⟩], some b, [], 2⟩ := rfl

theorem b1Edges_def (A : ℕ) :
    b1Edges A =
      [ ⟨0, [⟨0, .eq, 0⟩], none, [], A + 5⟩,
        ⟨A + 5, [⟨0, .eq, 2⟩], some A, [0], A + 6⟩,
        ⟨A + 6, [⟨0, .ge, 2⟩], none, [], A + 7⟩ ] ++
      (List.range A).map fun a ↦
        ⟨A + 5, [⟨0, .eq, 2⟩], some a, [0], A + 5⟩ := rfl

theorem bSharpEdges_def (A N : ℕ) :
    bSharpEdges A N =
      ⟨0, [⟨0, .eq, 0⟩], none, [], A + 8⟩ ::
      (countdownTA N).edges.map fun ce ↦
        ⟨ce.src + (A + 8), ce.guard, ce.action, ce.reset, ce.dst + (A + 8)⟩ := rfl

theorem termEdges_def (A v u v' : ℕ) (t : RegexTerm) :
    termEdges A v u v' t = match t with
      | .char a =>
        if a < A then [⟨v, [⟨0, .eq, 2⟩], some a, [0], v'⟩] else []
      | .notChar a =>
        ((List.range A).filter fun b ↦ decide (b ≠ a)).map fun b ↦
          ⟨v, [⟨0, .eq, 2⟩], some b, [0], v'⟩
      | .anyStar =>
        ⟨v, [⟨0, .eq, 0⟩], none, [], v'⟩ ::
        (List.range A).map fun b ↦ ⟨v, [⟨0, .eq, 2⟩], some b, [0], v⟩
      | .anyPow k =>
        ⟨v, [⟨0, .eq, 0⟩], none, [1], u⟩ ::
        ⟨u, [⟨0, .eq, 0⟩, ⟨1, .eq, k + k⟩], none, [], v'⟩ ::
        (List.range A).map fun b ↦ ⟨u, [⟨0, .eq, 2⟩, ⟨1, .le, k + k⟩], some b, [0], u⟩
      | .anyLt k =>
        ⟨v, [⟨0, .eq, 0⟩], none, [1], u⟩ ::
        ⟨u, [⟨0, .eq, 0⟩, ⟨1, .lt, k + k⟩], none, [], v'⟩ ::
        (List.range A).map fun b ↦ ⟨u, [⟨0, .eq, 2⟩, ⟨1, .lt, k + k⟩], some b, [0], u⟩ := by
  cases t <;> rfl

theorem branchEdges_def (A base : ℕ) (B : List RegexTerm) :
    branchEdges A base B =
      ⟨0, [⟨0, .eq, 0⟩], none, [], base⟩ ::
      ⟨base + 2 * B.length, [⟨0, .eq, 2⟩], some A, [0], A + 14⟩ ::
      B.zipIdx.flatMap fun p ↦
        termEdges A (base + 2 * p.2) (base + 2 * p.2 + 1) (base + 2 * p.2 + 2) p.1 := rfl

theorem b2Edges_def (e : RegExpDNF) :
    b2Edges e =
      ⟨e.numChars + 14, [⟨0, .ge, 1⟩], none, [], e.numChars + 15⟩ ::
      e.branches.zipIdx.flatMap fun p ↦
        branchEdges e.numChars (branchBase e p.2) p.1 := rfl

theorem diffTA_def (e : RegExpDNF) :
    diffTA e =
      { numActions := e.numChars + 1
        numLocs := diffNumLocs e
        numClocks := 3
        initLoc := 0
        privLocs := [1, e.numChars + 12, e.numChars + 14]
        finalLocs := [3, e.numChars + 7, e.numChars + 13, e.numChars + 15]
        invariants := List.replicate (diffNumLocs e) []
        edges := b0Edges e.numChars ++ b1Edges e.numChars ++ bSharpEdges e.numChars (diffN e) ++
          b2Edges e } := rfl

theorem diffTA'_def (e : RegExpDNF) :
    diffTA' e = (diffTA e).toTA (diffTA_wellFormed e) := rfl

end Papers.arxiv_2610_15478
