module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanyi Liu and Rafael Pass, "One-Way Functions
   and Boundary Hardness of Randomized Time-Bounded Kolmogorov Complexity", lipics-itcs-2026-97,
   DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.97. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2026_97.Defs
import Papers.lipics_itcs_2026_97.Derandomization
import Papers.lipics_itcs_2026_97.LanguageCompression
import Papers.lipics_itcs_2026_97.WorstToAvg
import CslibFrontier.Computability.Kolmogorov.TimeBounded.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Computational.GeneratorReindex
import CslibFrontier.Crypto.Computational.OneWay.Weak
import CslibFrontier.Foundations.Data.BitString.Block
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Primitives and Theorem 4.3 (Boundary `rK^poly` Hardness Implies Weak OWFs)

This module defines the shared prefix decoders used in Section 4.2 and proves:

* `theorem_4_3`: `boundaryMINrKPolyNotIn ioPromiseBPP → ∃ f, WeakOneWay f` (including Claims 4.4
  and 4.5).
-/

public section

namespace Papers.lipics_itcs_2026_97

open Filter Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Probability Cslib.Kolmogorov
open Cslib.Crypto
open scoped BigOperators ENNReal NNReal

/-! ### Shared schedule and binary prefix decoders for Section 4.2 -/

/-- Bit-width used to encode an index `i ≤ n` in binary. -/
@[expose] def bdyLenWidth (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Total seed length for an index-program pair at security parameter `n`. -/
@[expose] def bdyPairLen (n : ℕ) : ℕ := bdyLenWidth n + n

/-- Extracts the bounded index `i ≤ n` from the leading `bdyLenWidth n` bits of `input`. -/
def bdyDecodeIdx (n : ℕ) (input : List Bool) : ℕ :=
  BitString.boundedBinaryValue n (input.take (bdyLenWidth n))

/-- Extracts the prefix program of length `bdyDecodeIdx n input` following the index header. -/
def bdyDecodeProg (n : ℕ) (input : List Bool) : List Bool :=
  (input.drop (bdyLenWidth n)).take (bdyDecodeIdx n input)

theorem bdyPairLen_strictMono : StrictMono bdyPairLen := by
  intro a b hab
  have hlog : Nat.log 2 a ≤ Nat.log 2 b := Nat.log_mono_right hab.le
  unfold bdyPairLen bdyLenWidth
  omega

theorem le_bdyPairLen (n : ℕ) : n + 1 ≤ bdyPairLen n := by
  unfold bdyPairLen bdyLenWidth
  omega

/-- Definitional expansion of `bdyPairLen n` as `bdyLenWidth n + n`. -/
theorem bdyPairLen_eq (n : ℕ) : bdyPairLen n = bdyLenWidth n + n := rfl

/-- Linear upper bound `bdyPairLen n ≤ 2 * n + 2`. -/
theorem bdyPairLen_le_two_mul_add_two (n : ℕ) : bdyPairLen n ≤ 2 * n + 2 := by
  have := Nat.log_le_self 2 n
  unfold bdyPairLen bdyLenWidth
  omega

theorem bdyDecodeIdx_le (n : ℕ) (input : List Bool) : bdyDecodeIdx n input ≤ n :=
  BitString.boundedBinaryValue_le _ _

theorem length_bdyDecodeProg_le (n : ℕ) (input : List Bool) :
    (bdyDecodeProg n input).length ≤ bdyDecodeIdx n input :=
  List.length_take_le _ _

theorem bdyDecodeIdx_plant {n i : ℕ} (hi : i ≤ n) (prog pad tail : List Bool) :
    bdyDecodeIdx n (BitString.binaryWord (bdyLenWidth n) i ++ prog ++ pad ++ tail) = i := by
  have hbw : (BitString.binaryWord (bdyLenWidth n) i).length = bdyLenWidth n :=
    BitString.length_binaryWord (lt_of_le_of_lt hi (Nat.lt_pow_succ_log_self Nat.one_lt_two n))
  rw [bdyDecodeIdx, List.append_assoc, List.append_assoc, List.take_left' hbw,
    BitString.boundedBinaryValue_eq, BitString.binaryValue_binaryWord, Nat.min_eq_right hi]

theorem bdyDecodeProg_plant {n : ℕ} (prog pad tail : List Bool)
    (hprog : prog.length ≤ n) :
    bdyDecodeProg n
        (BitString.binaryWord (bdyLenWidth n) prog.length ++ prog ++ pad ++ tail) = prog := by
  have hbw : (BitString.binaryWord (bdyLenWidth n) prog.length).length = bdyLenWidth n :=
    BitString.length_binaryWord (lt_of_le_of_lt hprog (Nat.lt_pow_succ_log_self Nat.one_lt_two n))
  rw [bdyDecodeProg, bdyDecodeIdx_plant hprog, List.append_assoc, List.append_assoc,
    List.drop_left' hbw, List.take_left' rfl]

theorem computableInPolyTime_bdyLenWidth :
    ComputableInPolyTime bdyLenWidth encUnary encUnary := by
  unfold bdyLenWidth
  fun_prop

theorem computableInPolyTime_bdyPairLen :
    ComputableInPolyTime bdyPairLen encUnary encUnary := by
  unfold bdyPairLen
  exact ComputableInPolyTime.unary_add' computableInPolyTime_bdyLenWidth .id'

theorem computableInPolyTime_bdyDecodeIdx {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {x : α → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime (fun a => bdyDecodeIdx (n a) (x a)) encIn encUnary := by
  unfold bdyDecodeIdx
  exact ComputableInPolyTime.bitsBoundedBinaryValueWithInput hn
    (ComputableInPolyTime.bitsTakeWithInput hx (computableInPolyTime_bdyLenWidth.comp hn))

theorem computableInPolyTime_bdyDecodeProg {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {x : α → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime (fun a => bdyDecodeProg (n a) (x a)) encIn encBits := by
  unfold bdyDecodeProg
  exact ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput hx (computableInPolyTime_bdyLenWidth.comp hn))
    (computableInPolyTime_bdyDecodeIdx hn hx)

theorem bdyPairLen_sparse_from_fail {q : Polynomial ℕ} {n : ℕ}
    {F : Finset (BitString (bdyPairLen n))}
    (hn'_le : bdyPairLen n ≤ 2 * n + 2)
    (hq_eq : q.eval n = 24 * (2 * n + 2) ^ 6)
    (havg_fail : ((F.card : ℝ) / (2 : ℝ) ^ (bdyPairLen n)) * (1 / 12 : ℝ) <
      1 / ((q.eval n : ℕ) : ℝ)) :
    (F.card : ℝ) / (2 : ℝ) ^ (bdyPairLen n) ≤ 1 / ((bdyPairLen n : ℕ) : ℝ) ^ 6 := by
  let n' := bdyPairLen n
  have hn'_pos : (0 : ℝ) < n' := by
    dsimp only [n', bdyPairLen, bdyLenWidth]; positivity
  have hq_ge : 12 * (n' : ℝ) ^ 6 ≤ ((q.eval n : ℕ) : ℝ) := by
    rw [hq_eq]
    have hn'_pow : (n' : ℝ) ^ 6 ≤ (2 * (n : ℝ) + 2) ^ 6 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn'_le) 6
    have hcast : ((24 * (2 * n + 2) ^ 6 : ℕ) : ℝ) = 24 * (2 * (n : ℝ) + 2) ^ 6 := by
      push_cast; ring
    rw [hcast]
    linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) + 2) 6]
  have hq_lt_div : 1 / ((q.eval n : ℕ) : ℝ) ≤ (1 / (n' : ℝ) ^ 6) * (1 / 12) := by
    rw [one_div_mul_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    linarith
  have hmul : ((F.card : ℝ) / (2 : ℝ) ^ n') * (1 / 12 : ℝ) < (1 / (n' : ℝ) ^ 6) * (1 / 12) :=
    havg_fail.trans_le hq_lt_div
  linarith

private theorem list_count_add_count_le_length {α : Type*} [BEq α] [LawfulBEq α]
    (l : List α) {a b : α} (hab : a ≠ b) :
    l.count a + l.count b ≤ l.length := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.count_cons, List.count_cons, List.length_cons]
    by_cases h1 : (c == a) = true <;> by_cases h2 : (c == b) = true
    · exact absurd ((beq_iff_eq.mp h1).symm.trans (beq_iff_eq.mp h2)) hab
    · simp [h1, h2]; omega
    · simp [h1, h2]; omega
    · simp [h1, h2]; omega

private theorem list_find_majority_getD_eq_some_iff {α : Type*} [BEq α] [LawfulBEq α]
    (l : List (Option α)) (x : α) :
    (l.find? fun o => o.isSome && decide (l.length < 2 * l.count o)).getD none = some x ↔
      l.length < 2 * l.count (some x) := by
  set pred : Option α → Bool := fun o => o.isSome && decide (l.length < 2 * l.count o)
  constructor
  · intro h
    cases hfind : l.find? pred with
    | none =>
      rw [hfind] at h
      simp at h
    | some o =>
      rw [hfind, Option.getD_some] at h
      subst h
      have hp := List.find?_some hfind
      simpa [pred] using hp
  · intro hcnt
    have hpos : 0 < l.count (some x) := by omega
    have hmem : some x ∈ l := List.count_pos_iff.mp hpos
    have hpred : pred (some x) = true := by simp [pred, hcnt]
    obtain ⟨o, hfind, hpred_o⟩ : ∃ o, l.find? pred = some o ∧ pred o = true := by
      have hne : l.find? pred ≠ none := by
        intro hn
        have := List.find?_eq_none.mp hn (some x) hmem
        simp [hpred] at this
      obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp hne
      exact ⟨o, ho, List.find?_some ho⟩
    have ho_eq : o = some x := by
      by_contra hne
      have hcnt_o : l.length < 2 * l.count o := by
        simpa [pred] using (Bool.and_eq_true_iff.mp hpred_o).2
      have hsum := list_count_add_count_le_length l hne
      omega
    rw [hfind, ho_eq, Option.getD_some]

/-! ### Theorem 4.3: Weak OWF from boundary hardness of `rK^poly` -/

private def randCoreSched (t₁ : ℕ → ℕ) (n : ℕ) : ℕ :=
  bdyPairLen n + n ^ 3 * t₁ n

private theorem le_randCoreSched (t₁ : ℕ → ℕ) (n : ℕ) : n + 1 ≤ randCoreSched t₁ n := by
  have := le_bdyPairLen n
  unfold randCoreSched
  omega

private theorem computableInPolyTime_randCoreSched {t₁ : ℕ → ℕ}
    (ht₁ : ComputableInPolyTime t₁ encUnary encUnary) :
    ComputableInPolyTime (randCoreSched t₁) encUnary encUnary := by
  unfold randCoreSched
  exact ComputableInPolyTime.unary_add' computableInPolyTime_bdyPairLen
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_pow 3) ht₁)

private def randCore (t₁ : ℕ → ℕ) (n : ℕ) (inp : List Bool) : List Bool :=
  let rTape := (inp.drop (bdyPairLen n)).take (n ^ 3 * t₁ n)
  let prog := bdyDecodeProg n inp
  let outs := (List.range (n ^ 3)).map fun j =>
    randUniversalTMRunFor prog (BitString.listBlock (t₁ n) rTape j) (t₁ n)
  let maj : Option (List Bool) :=
    (outs.find? fun o => o.isSome && decide (outs.length < 2 * outs.count o)).getD none
  encPair encUnary (encPair (encOption encBits) encBits) (bdyDecodeIdx n inp, (maj, rTape))

private def randTargetImage (i : ℕ) (x rTape : List Bool) : List Bool :=
  encPair encUnary (encPair (encOption encBits) encBits) (i, (some x, rTape))

@[simp]
private theorem randTargetImage_inj {i₁ i₂ : ℕ} {x₁ x₂ r₁ r₂ : List Bool} :
    randTargetImage i₁ x₁ r₁ = randTargetImage i₂ x₂ r₂ ↔ i₁ = i₂ ∧ x₁ = x₂ ∧ r₁ = r₂ := by
  rw [randTargetImage, randTargetImage,
    (encPair encUnary (encPair (encOption encBits) encBits)).injective.eq_iff]
  simp [Prod.mk.injEq, Option.some.injEq]

private theorem randCore_eq_randTargetImage_iff {t₁ : ℕ → ℕ} {n i : ℕ}
    {inp x rTape : List Bool} :
    randCore t₁ n inp = randTargetImage i x rTape ↔
      bdyDecodeIdx n inp = i ∧
      (inp.drop (bdyPairLen n)).take (n ^ 3 * t₁ n) = rTape ∧
      n ^ 3 < 2 * (List.range (n ^ 3)).countP fun j =>
        decide (randUniversalTMRunFor (bdyDecodeProg n inp)
          (BitString.listBlock (t₁ n) rTape j) (t₁ n) = some x) := by
  rw [randCore, randTargetImage,
    (encPair encUnary (encPair (encOption encBits) encBits)).injective.eq_iff,
    Prod.mk.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨hidx, hmaj, hrTape⟩
    refine ⟨hidx, hrTape, ?_⟩
    rw [hrTape] at hmaj
    have hcnt := (list_find_majority_getD_eq_some_iff _ x).mp hmaj
    rw [List.length_map, List.length_range, List.count_eq_countP, List.countP_map] at hcnt
    simpa only [Function.comp_def, beq_eq_decide] using hcnt
  · rintro ⟨hidx, hrTape, hcnt⟩
    refine ⟨hidx, ?_, hrTape⟩
    rw [hrTape]
    refine (list_find_majority_getD_eq_some_iff _ x).mpr ?_
    rw [List.length_map, List.length_range, List.count_eq_countP, List.countP_map]
    simpa only [Function.comp_def, beq_eq_decide] using hcnt

private theorem computableInPolyTime_randCore {t₁ : ℕ → ℕ}
    (ht₁ : ComputableInPolyTime t₁ encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × List Bool => randCore t₁ p.1 p.2)
      (encPair encUnary encBits) encBits := by
  let E := encPair encUnary encBits
  have hn : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) E encUnary := .fst _ _
  have hinp : ComputableInPolyTime (fun p : ℕ × List Bool => p.2) E encBits := .snd _ _
  have hN : ComputableInPolyTime (fun p : ℕ × List Bool => p.1 ^ 3) E encUnary :=
    (ComputableInPolyTime.unary_pow 3).comp hn
  have ht1n : ComputableInPolyTime (fun p : ℕ × List Bool => t₁ p.1) E encUnary :=
    ht₁.comp hn
  have hpair : ComputableInPolyTime (fun p : ℕ × List Bool => bdyPairLen p.1) E encUnary :=
    computableInPolyTime_bdyPairLen.comp hn
  have hrTape : ComputableInPolyTime
      (fun p : ℕ × List Bool => (p.2.drop (bdyPairLen p.1)).take (p.1 ^ 3 * t₁ p.1)) E encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hinp hpair)
      (ComputableInPolyTime.unary_mul' hN ht1n)
  have hprog : ComputableInPolyTime (fun p : ℕ × List Bool => bdyDecodeProg p.1 p.2) E encBits :=
    computableInPolyTime_bdyDecodeProg hn hinp
  have hrange : ComputableInPolyTime (fun p : ℕ × List Bool => List.range (p.1 ^ 3))
      E (encList encUnary) :=
    ComputableInPolyTime.range.comp hN
  have hrun : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × ℕ =>
        randUniversalTMRunFor (bdyDecodeProg q.1.1 q.1.2)
          (BitString.listBlock (t₁ q.1.1)
            ((q.1.2.drop (bdyPairLen q.1.1)).take (q.1.1 ^ 3 * t₁ q.1.1)) q.2)
          (t₁ q.1.1))
      (encPair E encUnary) (encOption encBits) := by
    let E' := encPair E encUnary
    have hq1 : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => q.1) E' E := .fst _ _
    have hq2 : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => q.2) E' encUnary := .snd _ _
    have htq : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => t₁ q.1.1) E' encUnary :=
      ht1n.comp hq1
    have hprog_q : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => bdyDecodeProg q.1.1 q.1.2)
        E' encBits := hprog.comp hq1
    have hrTape_q : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × ℕ =>
          (q.1.2.drop (bdyPairLen q.1.1)).take (q.1.1 ^ 3 * t₁ q.1.1)) E' encBits :=
      hrTape.comp hq1
    have hblk : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × ℕ =>
          BitString.listBlock (t₁ q.1.1)
            ((q.1.2.drop (bdyPairLen q.1.1)).take (q.1.1 ^ 3 * t₁ q.1.1)) q.2)
        E' encBits :=
      ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput hrTape_q
          (ComputableInPolyTime.unary_mul' hq2 htq))
        htq
    have hrun_raw := computableInPolyTime_randUniversalTMRunFor.comp (hprog_q.prod (hblk.prod htq))
    exact hrun_raw.of_enc_eq fun _ => rfl
  let outsFn : ℕ × List Bool → List (Option (List Bool)) := fun p =>
    (List.range (p.1 ^ 3)).map fun j =>
      randUniversalTMRunFor (bdyDecodeProg p.1 p.2)
        (BitString.listBlock (t₁ p.1)
          ((p.2.drop (bdyPairLen p.1)).take (p.1 ^ 3 * t₁ p.1)) j) (t₁ p.1)
  have houts : ComputableInPolyTime outsFn E (encList (encOption encBits)) :=
    ComputableInPolyTime.mapWithInput hrange hrun
  let predFn : (ℕ × List Bool) → Option (List Bool) → Bool := fun p o =>
    o.isSome && decide ((outsFn p).length < 2 * (outsFn p).count o)
  have htest : ComputableInPolyTime (fun q : (ℕ × List Bool) × Option (List Bool) => predFn q.1 q.2)
      (encPair E (encOption encBits)) encBool := by
    let E'' := encPair E (encOption encBits)
    have hq1 : ComputableInPolyTime (fun q : (ℕ × List Bool) × Option (List Bool) => q.1)
        E'' E := .fst _ _
    have hq2 : ComputableInPolyTime (fun q : (ℕ × List Bool) × Option (List Bool) => q.2)
        E'' (encOption encBits) := .snd _ _
    have houts_q : ComputableInPolyTime (fun q : (ℕ × List Bool) × Option (List Bool) => outsFn q.1)
        E'' (encList (encOption encBits)) := houts.comp hq1
    have hlen_q : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × Option (List Bool) => (outsFn q.1).length)
        E'' encUnary :=
      (ComputableInPolyTime.length (encOption encBits)).comp houts_q
    have hcnt := ComputableInPolyTime.countWithInput houts_q hq2
    have hlt := ComputableInPolyTime.unary_lt' hlen_q
      (ComputableInPolyTime.unary_mul' (.const 2) hcnt)
    exact (ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.optionIsSome hq2).prod hlt)).of_enc_eq fun _ => rfl
  have hfind : ComputableInPolyTime (fun p => (outsFn p).find? (predFn p))
      E (encOption (encOption encBits)) :=
    ComputableInPolyTime.findWithInput houts htest
  have hmaj := ComputableInPolyTime.optionGetDWithInput hfind (.const none)
  have hidx := computableInPolyTime_bdyDecodeIdx hn hinp
  exact (hidx.prod (hmaj.prod hrTape)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_randTargetImage {α : Type} {encIn : α ↪ List Bool}
    {i : α → ℕ} {x rTape : α → List Bool}
    (hi : ComputableInPolyTime i encIn encUnary)
    (hx : ComputableInPolyTime x encIn encBits)
    (hr : ComputableInPolyTime rTape encIn encBits) :
    ComputableInPolyTime (fun a => randTargetImage (i a) (x a) (rTape a)) encIn encBits :=
  (hi.prod (((ComputableInPolyTime.optionSome encBits).comp hx).prod hr)).of_enc_eq fun _ => rfl

private theorem exp_neg_cube_union_bound (n : ℕ) (hn : 1200 ≤ n) :
    (2 : ℝ) ^ (n - 3) * (2 * Real.exp (-((n : ℝ) ^ 3 * (1 / 6 : ℝ) ^ 2) / 2)) ≤ 1 / 12 := by
  have hn_r : (1200 : ℝ) ≤ n := by exact_mod_cast hn
  have hstep : (n : ℝ) + 3 ≤ (n : ℝ) ^ 3 / 72 := by
    have hn_sq : (1200 : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hneg : (n : ℝ) + -((n : ℝ) ^ 3 * (1 / 6 : ℝ) ^ 2) / 2 ≤ -3 := by
    have h72 : -((n : ℝ) ^ 3 * (1 / 6 : ℝ) ^ 2) / 2 = -(n : ℝ) ^ 3 / 72 := by ring
    linarith
  have h2_le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow3 : (2 : ℝ) ^ (n - 3) = (2 : ℝ) ^ n / 8 := by
    have hpow_add : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 3) * 8 := by
      have : (2 : ℝ) ^ n = (2 : ℝ) ^ ((n - 3) + 3) := by congr 1; omega
      rw [this, pow_add]; norm_num
    linarith
  have hpow_le : (2 : ℝ) ^ (n - 3) ≤ Real.exp n / 8 := by
    rw [hpow3]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h2_le n
      _ = Real.exp n := by rw [← Real.exp_nat_mul]; simp
  have hexp_mul : Real.exp n * Real.exp (-((n : ℝ) ^ 3 * (1 / 6 : ℝ) ^ 2) / 2) ≤ 1 / 4 := by
    rw [← Real.exp_add]
    have hexp_le : Real.exp ((n : ℝ) + -((n : ℝ) ^ 3 * (1 / 6 : ℝ) ^ 2) / 2) ≤ Real.exp (-3) :=
      Real.exp_le_exp.mpr hneg
    have h4 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
    have hexp3 : Real.exp (-3 : ℝ) ≤ 1 / 4 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) h4
    exact hexp_le.trans hexp3
  have hprod : (2 : ℝ) ^ (n - 3) * (2 * Real.exp (-((n : ℝ) ^ 3 * (1 / 6 : ℝ) ^ 2) / 2)) ≤
      (Real.exp n / 8) * (2 * Real.exp (-((n : ℝ) ^ 3 * (1 / 6 : ℝ) ^ 2) / 2)) :=
    mul_le_mul_of_nonneg_right hpow_le (by positivity)
  linarith

/-- **Theorem 4.3**: Assuming `boundary-MINrK^{poly} ∉ ioBPP`, there exists a weak one-way
function (`WeakOneWay`). -/
theorem theorem_4_3 (hHard : boundaryMINrKPolyNotIn ioPromiseBPP) :
    ∃ f : List Bool → List Bool, WeakOneWay f := by
  let t₁ : Polynomial ℕ := Polynomial.C 2 * Polynomial.X
  have ht₁_poly : ComputableInPolyTime t₁.eval encUnary encUnary :=
    ComputableInPolyTime.unary_eval t₁
  have ht₁_ge : ∀ n, 2 * n ≤ t₁.eval n := fun n => by simp [t₁]
  let f : List Bool → List Bool := OneWayReindex.reindex (randCoreSched t₁.eval) (randCore t₁.eval)
  refine ⟨f, ?_⟩
  by_contra hNotWeak
  let q : Polynomial ℕ := Polynomial.C 24 * (Polynomial.C 2 * Polynomial.X + Polynomial.C 2) ^ 6
  have hq_pos : ∀ n, 0 < q.eval n := fun n => by simp [q]
  have hnot_weak : ¬ ∀ A : Inverter, IsPPT encBits A →
      ∀ᶠ n in atTop,
        (Game.succProbability
          (ProbComp.eval (OneWayReindex.familyInversionGame
            (randCoreSched t₁.eval) (randCore t₁.eval) A n)) : ℝ) ≤
          1 - 1 / ((q.eval n : ℕ) : ℝ) := by
    intro h
    exact hNotWeak (OneWayReindex.weakOneWay (computableInPolyTime_randCoreSched ht₁_poly)
      (le_randCoreSched t₁.eval) (computableInPolyTime_randCore ht₁_poly) hq_pos h)
  push Not at hnot_weak
  obtain ⟨A, hA_ppt, hA_freq⟩ := hnot_weak
  obtain ⟨cA, dA, evalA, hevalA, _, hlawA⟩ := hA_ppt.on.exists_total_seeded_evaluator
  let coinBudget (n : ℕ) : ℕ :=
    cA * (4 * n + 2 * (n ^ 3 * t₁.eval n) + 20) ^ dA
  let failExp (y : List Bool) : ProbComp Bool :=
    let n := GeneratorReindex.parameter bdyPairLen y.length
    if y.length == bdyPairLen n then do
      let rTape ← BitString.sampleList (n ^ 3 * t₁.eval n)
      let out := randCore t₁.eval n (y ++ rTape)
      let cand ← A n out
      return randCore t₁.eval n (cand.take (randCoreSched t₁.eval n)) != out
    else
      return false
  have hnOfY_poly : ComputableInPolyTime
      (fun y : List Bool => GeneratorReindex.parameter bdyPairLen y.length) encBits encUnary :=
    GeneratorReindex.isPolyTime_parameter computableInPolyTime_bdyPairLen .length_bits
  have hfailExp_ppt : IsPPTOn encBits encBool failExp := by
    let cond : List Bool → Bool := fun y =>
      y.length == bdyPairLen (GeneratorReindex.parameter bdyPairLen y.length)
    have hcond : ComputableInPolyTime cond encBits encBool :=
      ComputableInPolyTime.unary_beq' .length_bits
        (computableInPolyTime_bdyPairLen.comp' hnOfY_poly)
    have hrlen : ComputableInPolyTime
        (fun y : List Bool =>
          GeneratorReindex.parameter bdyPairLen y.length ^ 3 *
            t₁.eval (GeneratorReindex.parameter bdyPairLen y.length)) encBits encUnary :=
      ComputableInPolyTime.unary_mul'
        ((ComputableInPolyTime.unary_pow 3).comp' hnOfY_poly)
        (ht₁_poly.comp' hnOfY_poly)
    let hyesFun : List Bool → ProbComp Bool := fun y =>
      (BitString.sampleList
        (GeneratorReindex.parameter bdyPairLen y.length ^ 3 *
          t₁.eval (GeneratorReindex.parameter bdyPairLen y.length))).bind fun rTape =>
        (A (GeneratorReindex.parameter bdyPairLen y.length)
          (randCore t₁.eval (GeneratorReindex.parameter bdyPairLen y.length) (y ++ rTape))).map
          fun cand =>
            randCore t₁.eval (GeneratorReindex.parameter bdyPairLen y.length)
              (cand.take (randCoreSched t₁.eval
                (GeneratorReindex.parameter bdyPairLen y.length))) !=
              randCore t₁.eval (GeneratorReindex.parameter bdyPairLen y.length) (y ++ rTape)
    have hyes : IsPPTOn encBits encBool hyesFun := by
      have hs1 := ComputableInPolyTime.sampleList hrlen
      have hrandCore_fn := computableInPolyTime_randCore ht₁_poly
      have hy_1 : ComputableInPolyTime (fun q : List Bool × List Bool => q.1)
          (encPair encBits encBits) encBits := .fst _ _
      have hr_2 : ComputableInPolyTime (fun q : List Bool × List Bool => q.2)
          (encPair encBits encBits) encBits := .snd _ _
      have hn_q : ComputableInPolyTime
          (fun q : List Bool × List Bool => GeneratorReindex.parameter bdyPairLen q.1.length)
          (encPair encBits encBits) encUnary := hnOfY_poly.comp hy_1
      have happend_q : ComputableInPolyTime (fun q : List Bool × List Bool => q.1 ++ q.2)
          (encPair encBits encBits) encBits := ComputableInPolyTime.bitsAppend hy_1 hr_2
      have hout_raw := hrandCore_fn.comp (hn_q.prod happend_q)
      have hout_q : ComputableInPolyTime
          (fun q : List Bool × List Bool =>
            randCore t₁.eval (GeneratorReindex.parameter bdyPairLen q.1.length) (q.1 ++ q.2))
          (encPair encBits encBits) encBits := hout_raw.of_enc_eq fun _ => rfl
      have hs2 : IsPPTOn (encPair encBits encBits) encBits
          (fun q : List Bool × List Bool =>
            A (GeneratorReindex.parameter bdyPairLen q.1.length)
              (randCore t₁.eval (GeneratorReindex.parameter bdyPairLen q.1.length) (q.1 ++ q.2))) :=
        hA_ppt.on.preprocess (hn_q.prod hout_q)
      have hfin : ComputableInPolyTime
          (fun r : (List Bool × List Bool) × List Bool =>
            randCore t₁.eval (GeneratorReindex.parameter bdyPairLen r.1.1.length)
              (r.2.take (randCoreSched t₁.eval
                (GeneratorReindex.parameter bdyPairLen r.1.1.length))) !=
              randCore t₁.eval (GeneratorReindex.parameter bdyPairLen r.1.1.length)
                (r.1.1 ++ r.1.2))
          (encPair (encPair encBits encBits) encBits) encBool := by
        let E3 := encPair (encPair encBits encBits) encBits
        have h1 : ComputableInPolyTime (fun r : (List Bool × List Bool) × List Bool => r.1)
            E3 (encPair encBits encBits) := .fst _ _
        have h2 : ComputableInPolyTime (fun r : (List Bool × List Bool) × List Bool => r.2)
            E3 encBits := .snd _ _
        have hsched := (computableInPolyTime_randCoreSched ht₁_poly).comp (hn_q.comp h1)
        have htake := ComputableInPolyTime.bitsTakeWithInput h2 hsched
        have hcr_raw := hrandCore_fn.comp ((hn_q.comp h1).prod htake)
        have hne_raw := ComputableInPolyTime.bool_not.comp (hcr_raw.beq (hout_q.comp h1))
        exact hne_raw.of_enc_eq fun _ => rfl
      exact hs1.bind_with (hs2.map_with hfin)
    have hcond_ppt := IsPPTOn.cond hcond hyes (ComputableInPolyTime.const false).isPPTOn
    have heq : failExp = fun a => if cond a = true then hyesFun a else pure false := by
      funext y
      change (if (y.length == bdyPairLen (GeneratorReindex.parameter bdyPairLen y.length)) = true
        then _ else pure false) = _
      split_ifs with h
      · simp only [hyesFun, bind_pure_comp]
        rfl
      · rfl
    simpa only [heq] using hcond_ppt
  let Fail : PromiseProblem (List Bool) :=
    { yes := {y | (1 : ℝ) / 6 ≤ Pr[failExp y]}
      no := {y | Pr[failExp y] ≤ (1 : ℝ) / 12}
      disjoint := Set.disjoint_left.mpr fun _ hy hn => by
        simp only [Set.mem_ofPred_eq] at hy hn; linarith }
  have hFail_BPP : Fail ∈ PromiseBPP encBits :=
    mem_PromiseBPP_of_probGap hfailExp_ppt (by norm_num)
  obtain ⟨Dec, hDec_ppt, hDec_ev⟩ := theorem_2_5 hFail_BPP 6
  let Recon (z : List Bool) : ProbComp (List Bool) := do
    let y ← Dec z
    let n := GeneratorReindex.parameter bdyPairLen y.length
    let prog := bdyDecodeProg n y
    let r ← BitString.sampleList (t₁.eval n)
    return (randUniversalTMRunFor prog r (t₁.eval n)).getD []
  have hRecon_ppt : IsPPTOn encBits encBits Recon := by
    have hprog : ComputableInPolyTime
        (fun y : List Bool =>
          bdyDecodeProg (GeneratorReindex.parameter bdyPairLen y.length) y) encBits encBits :=
      computableInPolyTime_bdyDecodeProg hnOfY_poly .id'
    have ht_y : ComputableInPolyTime
        (fun y : List Bool => t₁.eval (GeneratorReindex.parameter bdyPairLen y.length))
        encBits encUnary := ht₁_poly.comp hnOfY_poly
    let stepFn : List Bool → ProbComp (List Bool) := fun y =>
      (fun r => (randUniversalTMRunFor
        (bdyDecodeProg (GeneratorReindex.parameter bdyPairLen y.length) y) r
        (t₁.eval (GeneratorReindex.parameter bdyPairLen y.length))).getD []) <$>
        BitString.sampleList (t₁.eval (GeneratorReindex.parameter bdyPairLen y.length))
    have hstep : IsPPTOn encBits encBits stepFn := by
      refine (ComputableInPolyTime.sampleList ht_y).map_with ?_
      have hy : ComputableInPolyTime (fun q : List Bool × List Bool => q.1)
          (encPair encBits encBits) encBits := .fst _ _
      have hr : ComputableInPolyTime (fun q : List Bool × List Bool => q.2)
          (encPair encBits encBits) encBits := .snd _ _
      have hrun := computableInPolyTime_randUniversalTMRunFor.comp
        ((hprog.comp hy).prod (hr.prod (ht_y.comp hy)))
      exact (ComputableInPolyTime.optionGetDWithInput hrun (.const [])).of_enc_eq fun _ => rfl
    have hRecon_eq : Recon = (fun z => do
        let y ← Dec z
        stepFn y) := by
      funext z
      simp only [Recon, stepFn, bind_pure_comp]
    rw [hRecon_eq]
    exact hDec_ppt.bind hstep
  obtain ⟨pRecon, cRecon, _, hpRecon_mono, hRecon_rK⟩ :=
    exists_randTimeBounded_of_isPPTOn hRecon_ppt
  let t₂ : Polynomial ℕ := t₁ + pRecon
  have h₁₂ : ∀ n, t₁.eval n ≤ t₂.eval n := fun n => by simp [t₂]
  let tryInv (x rTape coins : List Bool) (i : ℕ) : Bool :=
    let n := x.length
    let out := randTargetImage i x rTape
    randCore t₁.eval n ((evalA (n, out) coins).take (randCoreSched t₁.eval n)) == out
  let M (x : List Bool) : ProbComp Bool := do
    let n := x.length
    let rTape ← BitString.sampleList (n ^ 3 * t₁.eval n)
    let coins ← BitString.sampleList (coinBudget n)
    return (List.range (n - 3)).any fun i => tryInv x rTape coins i
  have hM_ppt : IsPPTOn encBits encBool M := by
    have hxlen : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary :=
      ComputableInPolyTime.length_bits
    have hrlen : ComputableInPolyTime
        (fun x : List Bool => x.length ^ 3 * t₁.eval x.length) encBits encUnary :=
      ComputableInPolyTime.unary_mul' ((ComputableInPolyTime.unary_pow 3).comp hxlen)
        (ht₁_poly.comp hxlen)
    have hcb : ComputableInPolyTime (fun x : List Bool => coinBudget x.length)
        encBits encUnary := by
      have hcb0 : ComputableInPolyTime coinBudget encUnary encUnary := by
        unfold coinBudget
        have ht1 := ht₁_poly
        fun_prop
      exact hcb0.comp hxlen
    have hrnd := ComputableInPolyTime.sampleList hrlen
    let E2 := encPair encBits encBits
    have hcoins : IsPPTOn E2 encBits
        (fun q : List Bool × List Bool => BitString.sampleList (coinBudget q.1.length)) :=
      ComputableInPolyTime.sampleList (hcb.comp (.fst _ _))
    have htest : ComputableInPolyTime
        (fun q : ((List Bool × List Bool) × List Bool) × ℕ =>
          tryInv q.1.1.1 q.1.1.2 q.1.2 q.2)
        (encPair (encPair E2 encBits) encUnary) encBool := by
      let E3 := encPair (encPair E2 encBits) encUnary
      have hx : ComputableInPolyTime (fun q : ((List Bool × List Bool) × List Bool) × ℕ => q.1.1.1)
          E3 encBits := ((ComputableInPolyTime.fst encBits encBits).comp (.fst _ _)).comp (.fst _ _)
      have hr : ComputableInPolyTime (fun q : ((List Bool × List Bool) × List Bool) × ℕ => q.1.1.2)
          E3 encBits := ((ComputableInPolyTime.snd encBits encBits).comp (.fst _ _)).comp (.fst _ _)
      have hc : ComputableInPolyTime (fun q : ((List Bool × List Bool) × List Bool) × ℕ => q.1.2)
          E3 encBits := (ComputableInPolyTime.snd E2 encBits).comp (.fst _ _)
      have hi : ComputableInPolyTime (fun q : ((List Bool × List Bool) × List Bool) × ℕ => q.2)
          E3 encUnary := .snd _ _
      have hn : ComputableInPolyTime
          (fun q : ((List Bool × List Bool) × List Bool) × ℕ => q.1.1.1.length) E3 encUnary :=
        hxlen.comp hx
      have hout := computableInPolyTime_randTargetImage hi hx hr
      have hev := hevalA.comp ((hn.prod hout).prod hc)
      have htake := ComputableInPolyTime.bitsTakeWithInput hev
        ((computableInPolyTime_randCoreSched ht₁_poly).comp hn)
      have hcr := (computableInPolyTime_randCore ht₁_poly).comp (hn.prod htake)
      exact hcr.beq hout
    let anyFn : (List Bool × List Bool) → List Bool → Bool := fun p coins =>
      (List.range (p.1.length - 3)).any fun i => tryInv p.1 p.2 coins i
    have hany : ComputableInPolyTime (fun q : (List Bool × List Bool) × List Bool => anyFn q.1 q.2)
        (encPair E2 encBits) encBool := by
      have hq1 : ComputableInPolyTime (fun q : (List Bool × List Bool) × List Bool => q.1.1)
          (encPair E2 encBits) encBits := (ComputableInPolyTime.fst encBits encBits).comp (.fst _ _)
      have hrange : ComputableInPolyTime
          (fun q : (List Bool × List Bool) × List Bool => List.range (q.1.1.length - 3))
          (encPair E2 encBits) (encList encUnary) :=
        ComputableInPolyTime.range.comp
          (ComputableInPolyTime.unary_sub' (hxlen.comp hq1) (.const 3))
      exact (ComputableInPolyTime.anyWithInput hrange htest).of_enc_eq fun _ => rfl
    have hstepM : IsPPTOn E2 encBool
        (fun q => anyFn q <$> BitString.sampleList (coinBudget q.1.length)) :=
      hcoins.map_with hany
    have hM_eq : M = (fun x => do
        let rTape ← BitString.sampleList (x.length ^ 3 * t₁.eval x.length)
        anyFn (x, rTape) <$> BitString.sampleList (coinBudget x.length)) := by
      funext x
      simp only [M, anyFn, bind_pure_comp]
    rw [hM_eq]
    exact hrnd.bind_with hstepM
  refine hHard t₁ t₂ ht₁_ge h₁₂ ⟨M, hM_ppt, ?_⟩
  have hev_all : ∀ᶠ n : ℕ in atTop,
      1200 ≤ n ∧
      (IsSparseAt Fail (1 / ((bdyPairLen n : ℕ) : ℝ) ^ 6) (bdyPairLen n) →
        ∀ y : List Bool, y.length = bdyPairLen n → y ∈ Fail.yes →
          ∃ z : List Bool, z.length = bdyPairLen n - (6 - 3) * Nat.log 2 (bdyPairLen n) ∧
            (2 : ℝ) / 3 ≤ ((ProbComp.eval (Dec z)) y).toReal) ∧
      (cRecon + 1 ≤ Nat.log 2 n ∧ 2 * Nat.log 2 n ≤ n) ∧
      (∀ i ≤ n - 4, ∀ x rTape : List Bool, x.length = n → rTape.length = n ^ 3 * t₁.eval n →
        cA * ((encPair encUnary encBits (n, randTargetImage i x rTape)).length + 1) ^ dA ≤
          coinBudget n) := by
    have hDec_ev' := (bdyPairLen_strictMono.tendsto_atTop).eventually hDec_ev
    filter_upwards [eventually_ge_atTop 1200, hDec_ev',
      Nat.eventually_le_log (cRecon + 1) Nat.one_lt_two,
      Nat.eventually_add_mul_log_le 0 2 Nat.one_lt_two] with n hn1200 hDec_n hlog1 hlog2
    refine ⟨hn1200, hDec_n, ⟨hlog1, by omega⟩, fun i hi x rTape hx hrlen => ?_⟩
    dsimp only [coinBudget]
    refine Nat.mul_le_mul_left cA (Nat.pow_le_pow_left ?_ dA)
    rw [randTargetImage, length_encPair, encBits_apply, length_encPair, length_encPair]
    simp only [encUnary_apply, List.length_replicate, encOption_some, List.length_cons,
      encBits_apply, hx, hrlen]
    have h2n : 2 * n ≤ n ^ 3 * t₁.eval n := by
      have ht1_pos : 2 ≤ t₁.eval n := by simp [t₁]; omega
      calc 2 * n = n * 2 := by omega
        _ ≤ n ^ 3 * t₁.eval n := Nat.mul_le_mul (Nat.le_self_pow (by decide) n) ht1_pos
    omega
  refine (hA_freq.and_eventually hev_all).mono fun n ⟨hA_n, hn1200, hDec_n, ⟨hlog1, hlog2⟩,
    hbd⟩ => ?_
  refine ⟨fun x hx hx_yes => ?_, fun x hx hx_no => ?_⟩
  · -- YES case (Claim 4.5): `rK_{2/3}^{t₁}(x) ≤ n - 4` and `n < rK_{1/3}^{t₂}(x) + Nat.log 2 n`.
    subst hx
    let n := x.length
    have hn4 : 4 ≤ n := by omega
    have hrK_le : randTimeBounded (2 / 3) t₁.eval x ≤ ((n - 4 : ℕ) : ℕ∞) := by
      have h1 : randTimeBounded (2 / 3) t₁.eval x + ((2 + 2 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := hx_yes.1
      cases hval : randTimeBounded (2 / 3) t₁.eval x with
      | top => rw [hval] at h1; exact absurd h1 (not_le_of_gt (by simp))
      | coe m =>
        rw [hval] at h1
        have hm : m + 4 ≤ n := by exact_mod_cast h1
        exact_mod_cast (show m ≤ n - 4 by omega)
    rw [randTimeBounded_eq_at, randTimeBoundedAt_le_natCast_iff] at hrK_le
    obtain ⟨prog, hprog_len, hprog_prob⟩ := hrK_le
    let w := prog.length
    have hw_lt : w < n - 3 := by omega
    have hw_le : w ≤ n := by omega
    let padLen := n - w
    let B := n ^ 3 * t₁.eval n
    let fTrial (r : List Bool) : Bool := decide (randUniversalTMRunFor prog r (t₁.eval n) = some x)
    have hmean_eq : (((BitString.uniformList (t₁.eval n)).map fTrial) true).toReal =
        randSuccessProb prog (t₁.eval n) x := by
      rw [randSuccessProb_eq_uniformList]
    have hhoeff := blockTrials_hoeffding_bound fTrial (n ^ 3) (t₁.eval n) (by norm_num : (0 : ℝ) ≤
      1 / 6)
    rw [hmean_eq] at hhoeff
    have hexp_bad : (2 : ℝ) * Real.exp (-((n ^ 3 : ℕ) * (1 / 6 : ℝ) ^ 2) / 2) ≤ 1 / 12 := by
      have h1 := exp_neg_cube_union_bound n hn1200
      have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 3) := one_le_pow₀ (by norm_num)
      have h2 := mul_le_mul_of_nonneg_right hpow1
        (mul_nonneg (by norm_num : (0 : ℝ) ≤
          2) (Real.exp_pos (-((n : ℝ) ^ 3 * (1 / 6 : ℝ) ^ 2) / 2)).le)
      rw [one_mul] at h2
      push_cast at h2 ⊢
      exact h2.trans h1
    let badTapes : Set (List Bool) :=
      {rTape | n ^ 3 ≥ 2 * (List.range (n ^ 3)).countP fun j =>
        fTrial (BitString.listBlock (t₁.eval n) rTape j)}
    have hbad_sub : badTapes ⊆
        {rTape | (1 / 6 : ℝ) ≤
          |(((List.range (n ^ 3)).countP fun j =>
              fTrial (BitString.listBlock (t₁.eval n) rTape j) : ℕ) : ℝ) / ((n ^ 3 : ℕ) : ℝ) -
            randSuccessProb prog (t₁.eval n) x|} := by
      intro rTape hr
      simp only [badTapes, Set.mem_ofPred_eq] at hr ⊢
      have hNpos : (0 : ℝ) < ((n ^ 3 : ℕ) : ℝ) := by positivity
      have hfrac : (((List.range (n ^ 3)).countP fun j =>
          fTrial (BitString.listBlock (t₁.eval n) rTape j) : ℕ) : ℝ) / ((n ^ 3 : ℕ) : ℝ) ≤
            1 / 2 := by
        rw [div_le_div_iff₀ hNpos (by norm_num), one_mul]
        have hr' : (List.range (n ^ 3)).countP
            (fun j => fTrial (BitString.listBlock (t₁.eval n) rTape j)) * 2 ≤ n ^ 3 := by omega
        exact_mod_cast hr'
      have hsub : 1 / 6 ≤ randSuccessProb prog (t₁.eval n) x -
          (((List.range (n ^ 3)).countP fun j =>
            fTrial (BitString.listBlock (t₁.eval n) rTape j) : ℕ) : ℝ) / ((n ^ 3 : ℕ) : ℝ) := by
        linarith
      exact hsub.trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))
    have hbad_le : ((BitString.uniformList B).toOuterMeasure badTapes).toReal ≤ 1 / 12 := by
      have hm := (BitString.uniformList B).toOuterMeasure.mono hbad_sub
      exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hm).trans
        (hhoeff.trans hexp_bad)
    by_contra hM_lt
    push Not at hM_lt
    have hA_on_w_lt :
        (((BitString.uniformList B).bind fun rTape =>
          (ProbComp.eval (A n (randTargetImage w x rTape))).map fun cand =>
            randCore t₁.eval n (cand.take (randCoreSched t₁.eval n)) ==
              randTargetImage w x rTape) true).toReal < 2 / 3 := by
      have hM_ge :
          (((BitString.uniformList B).bind fun rTape =>
            (ProbComp.eval (A n (randTargetImage w x rTape))).map fun cand =>
              randCore t₁.eval n (cand.take (randCoreSched t₁.eval n)) ==
                randTargetImage w x rTape) true).toReal ≤
            ((ProbComp.eval (M x)) true).toReal := by
        have hLHS_eq :
            (BitString.uniformList B).bind (fun rTape =>
              (ProbComp.eval (A n (randTargetImage w x rTape))).map fun cand =>
                randCore t₁.eval n (cand.take (randCoreSched t₁.eval n)) ==
                  randTargetImage w x rTape) =
            (BitString.uniformList B).bind fun rTape =>
              (BitString.uniformList (coinBudget n)).map fun coins =>
                tryInv x rTape coins w := by
          apply PMF.bind_congr_on_support
          intro rTape hr
          have hrlen := BitString.length_of_mem_support_uniformList hr
          rw [hlawA (n, randTargetImage w x rTape) (coinBudget n)
            (hbd w (by omega) x rTape rfl hrlen), PMF.map_comp]
          rfl
        have hRHS_eq : ProbComp.eval (M x) =
            (BitString.uniformList B).bind fun rTape =>
              (BitString.uniformList (coinBudget n)).map fun coins =>
                (List.range (n - 3)).any fun i => tryInv x rTape coins i := by
          simp only [M, n, B, ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure,
            PMF.map]
          rfl
        rw [hLHS_eq, hRHS_eq]
        refine ENNReal.toReal_mono (PMF.apply_ne_top _ _)
          (Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun rTape _ => ?_)
        exact Cslib.Probability.PMF.map_true_mono _ fun coins _ htry =>
          List.any_eq_true.mpr ⟨w, List.mem_range.mpr hw_lt, htry⟩
      linarith
    have hfail_w_gt : 1 / 3 <
        (((BitString.uniformList B).bind fun rTape =>
          (ProbComp.eval (A n (randTargetImage w x rTape))).map fun cand =>
            randCore t₁.eval n (cand.take (randCoreSched t₁.eval n)) !=
              randTargetImage w x rTape) true).toReal := by
      have hsum := Cslib.Probability.PMF.toReal_true_add_toReal_false
        ((BitString.uniformList B).bind fun rTape =>
          (ProbComp.eval (A n (randTargetImage w x rTape))).map fun cand =>
            randCore t₁.eval n (cand.take (randCoreSched t₁.eval n)) ==
              randTargetImage w x rTape)
      have hfalse_eq :
          ((BitString.uniformList B).bind fun rTape =>
            (ProbComp.eval (A n (randTargetImage w x rTape))).map fun cand =>
              randCore t₁.eval n (cand.take (randCoreSched t₁.eval n)) ==
                randTargetImage w x rTape) false =
          ((BitString.uniformList B).bind fun rTape =>
            (ProbComp.eval (A n (randTargetImage w x rTape))).map fun cand =>
              randCore t₁.eval n (cand.take (randCoreSched t₁.eval n)) !=
                randTargetImage w x rTape) true := by
        simp only [PMF.bind_apply, PMF.map_apply]
        refine tsum_congr fun rTape => congrArg (_ * ·) (tsum_congr fun cand => ?_)
        by_cases heq : randCore t₁.eval n (cand.take (randCoreSched t₁.eval n)) =
            randTargetImage w x rTape
        · simp [heq]
        · simp [heq]
      rw [← hfalse_eq]
      linarith
    let y₀ : List Bool :=
      BitString.binaryWord (bdyLenWidth n) w ++ prog ++ List.replicate padLen false
    have hy₀_len : y₀.length = bdyPairLen n := by
      have hbw : (BitString.binaryWord (bdyLenWidth n) w).length = bdyLenWidth n :=
        BitString.length_binaryWord
          (lt_of_le_of_lt hw_le (Nat.lt_pow_succ_log_self Nat.one_lt_two n))
      simp only [y₀, List.length_append, List.length_replicate, hbw, bdyPairLen, padLen, w]
      omega
    have hy₀_yes : y₀ ∈ Fail.yes := by
      change (1 : ℝ) / 6 ≤ ((ProbComp.eval (failExp y₀)) true).toReal
      have hn_rec : GeneratorReindex.parameter bdyPairLen y₀.length = n := by
        rw [hy₀_len]
        exact GeneratorReindex.parameter_apply_of_strictMono bdyPairLen_strictMono n
      have hfail_y₀ : ((ProbComp.eval (failExp y₀)) true).toReal =
          (((BitString.uniformList B).bind fun rTape =>
            (ProbComp.eval (A n (randCore t₁.eval n (y₀ ++ rTape)))).map fun cand =>
              randCore t₁.eval n (cand.take (randCoreSched t₁.eval n)) !=
                randCore t₁.eval n (y₀ ++ rTape)) true).toReal := by
        have hpmf : ProbComp.eval (failExp y₀) =
            (BitString.uniformList B).bind fun rTape =>
              (ProbComp.eval (A n (randCore t₁.eval n (y₀ ++ rTape)))).map fun cand =>
                randCore t₁.eval n (cand.take (randCoreSched t₁.eval n)) !=
                  randCore t₁.eval n (y₀ ++ rTape) := by
          dsimp only [failExp]
          rw [hn_rec, hy₀_len, ite_eq_left (by simp)]
          simp only [ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure, PMF.map, B]
          rfl
        rw [hpmf]
      rw [hfail_y₀]
      have hgood : ∀ rTape, rTape.length = B → rTape ∉ badTapes →
          randCore t₁.eval n (y₀ ++ rTape) = randTargetImage w x rTape := by
        intro rTape hrlen hgood
        rw [randCore_eq_randTargetImage_iff]
        have hidx : bdyDecodeIdx n (y₀ ++ rTape) = w := by
          simpa only [y₀, List.append_assoc] using
            bdyDecodeIdx_plant hw_le prog (List.replicate padLen false) rTape
        have hprog : bdyDecodeProg n (y₀ ++ rTape) = prog := by
          simpa only [y₀, List.append_assoc] using
            bdyDecodeProg_plant prog (List.replicate padLen false) rTape hw_le
        have hdrop : ((y₀ ++ rTape).drop (bdyPairLen n)).take (n ^ 3 * t₁.eval n) = rTape := by
          rw [List.drop_left' hy₀_len, List.take_of_length_le hrlen.le]
        have hcnt : n ^ 3 < 2 * (List.range (n ^ 3)).countP fun j =>
            decide (randUniversalTMRunFor (bdyDecodeProg n (y₀ ++ rTape))
              (BitString.listBlock (t₁.eval n) rTape j) (t₁.eval n) = some x) := by
          rw [hprog]
          simp only [badTapes, Set.mem_ofPred_eq, not_le] at hgood
          exact hgood
        exact ⟨hidx, hdrop, hcnt⟩
      let E₁ : List Bool → ENNReal := fun rTape =>
        ((ProbComp.eval (A n (randTargetImage w x rTape))).map fun cand =>
          randCore t₁.eval n (cand.take (randCoreSched t₁.eval n)) !=
            randTargetImage w x rTape) true
      let E₂ : List Bool → ENNReal := fun rTape =>
        ((ProbComp.eval (A n (randCore t₁.eval n (y₀ ++ rTape)))).map fun cand =>
          randCore t₁.eval n (cand.take (randCoreSched t₁.eval n)) !=
            randCore t₁.eval n (y₀ ++ rTape)) true
      have hpw : ∀ rTape ∈ (BitString.uniformList B).support,
          E₁ rTape ≤ E₂ rTape + if rTape ∈ badTapes then 1 else 0 := by
        intro rTape hr
        by_cases hbad : rTape ∈ badTapes
        · simp only [hbad, ↓reduceIte]
          exact le_add_of_le_right (by simpa using PMF.coe_le_one _ _)
        · simp only [hbad, ↓reduceIte, add_zero, E₁, E₂]
          rw [hgood rTape (BitString.length_of_mem_support_uniformList hr) hbad]
      have hbind_enn : ((BitString.uniformList B).bind fun rTape =>
            (ProbComp.eval (A n (randTargetImage w x rTape))).map fun cand =>
              randCore t₁.eval n (cand.take (randCoreSched t₁.eval n)) !=
                randTargetImage w x rTape) true ≤
          ((BitString.uniformList B).bind fun rTape =>
            (ProbComp.eval (A n (randCore t₁.eval n (y₀ ++ rTape)))).map fun cand =>
              randCore t₁.eval n (cand.take (randCoreSched t₁.eval n)) !=
                randCore t₁.eval n (y₀ ++ rTape)) true +
            (BitString.uniformList B).toOuterMeasure badTapes := by
        rw [PMF.bind_apply, PMF.bind_apply, PMF.toOuterMeasure_apply]
        calc ∑' rTape, (BitString.uniformList B) rTape * E₁ rTape
            ≤ ∑' rTape, (BitString.uniformList B) rTape *
                (E₂ rTape + if rTape ∈ badTapes then 1 else 0) :=
              tsum_le_tsum fun rTape => by
                by_cases hr : rTape ∈ (BitString.uniformList B).support
                · exact mul_le_mul_right (hpw rTape hr) _
                · simp [(PMF.apply_eq_zero_iff _ _).mpr hr]
          _ = (∑' rTape, (BitString.uniformList B) rTape * E₂ rTape) +
                ∑' rTape, (BitString.uniformList B) rTape * if rTape ∈ badTapes then 1 else 0 := by
              simp_rw [mul_add]
              exact tsum_add
          _ = _ := by
              congr 1
              refine tsum_congr fun rTape => ?_
              by_cases hbad : rTape ∈ badTapes <;> simp [Set.indicator, hbad]
      have hbind_real := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨PMF.apply_ne_top _ _, Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩) hbind_enn
      rw [ENNReal.toReal_add (PMF.apply_ne_top _ _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at hbind_real
      linarith
    have hsparse : IsSparseAt Fail (1 / ((bdyPairLen n : ℕ) : ℝ) ^ 6) (bdyPairLen n) := by
      classical
      rw [isSparseAt_iff]
      let n' := bdyPairLen n
      let F : Finset (BitString n') :=
        Finset.univ.filter fun y : BitString n' => List.ofFn y ∉ Fail.no
      have hF_point : ∀ y ∈ F, (1 : ℝ) / 12 ≤
        ((ProbComp.eval (failExp (List.ofFn y))) true).toReal := by
        intro y hy
        have hnot : List.ofFn y ∉ Fail.no := (Finset.mem_filter.mp hy).2
        simp only [Fail, Set.mem_ofPred_eq, not_le] at hnot
        exact hnot.le
      have havg_fail :
          ((F.card : ℝ) / (2 : ℝ) ^ n') * (1 / 12 : ℝ) ≤
            ((ProbComp.eval
              (OneWayReindex.familyInversionGame (randCoreSched t₁.eval) (randCore t₁.eval) A n))
                false).toReal := by
        have hsum_ge : ((F.card : ℝ) / (2 : ℝ) ^ n') * (1 / 12 : ℝ) ≤
            (((BitString.uniformList n').bind fun y => ProbComp.eval (failExp y)) true).toReal := by
          have hbind : ((BitString.uniformList n').bind fun y => ProbComp.eval (failExp y)) true =
              (∑ y : BitString n', (ProbComp.eval (failExp (List.ofFn y))) true) /
                (2 : ℝ≥0∞) ^ n' := by
            simp only [BitString.uniformList, PMF.bind_map, PMF.bind_apply, tsum_fintype,
              PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
              Nat.cast_pow, Nat.cast_ofNat, Function.comp_def, ← Finset.mul_sum, div_eq_mul_inv,
              mul_comm]
          rw [hbind, ENNReal.toReal_div, ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _),
            ENNReal.toReal_pow, ENNReal.toReal_ofNat, div_mul_eq_mul_div,
            div_le_div_iff_of_pos_right (by positivity)]
          calc (F.card : ℝ) * (1 / 12 : ℝ)
              = ∑ _y ∈ F, (1 / 12 : ℝ) := by simp [mul_comm]
            _ ≤ ∑ y ∈ F, ((ProbComp.eval (failExp (List.ofFn y))) true).toReal :=
                Finset.sum_le_sum fun y hy => hF_point y hy
            _ ≤ ∑ y : BitString n', ((ProbComp.eval (failExp (List.ofFn y))) true).toReal :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
        refine hsum_ge.trans_eq (congrArg ENNReal.toReal ?_)
        have h1 : (BitString.uniformList n').bind (fun y => ProbComp.eval (failExp y)) =
            (BitString.uniformList (n' + B)).bind fun inp =>
              (ProbComp.eval (A n (randCore t₁.eval n inp))).map fun cand =>
                randCore t₁.eval n (cand.take (randCoreSched t₁.eval n)) !=
                  randCore t₁.eval n inp := by
          rw [BitString.uniformList_add, PMF.bind_bind]
          simp only [PMF.bind_map, Function.comp_def]
          apply PMF.bind_congr_on_support
          intro y hy
          have hy_len := BitString.length_of_mem_support_uniformList hy
          have hy_bdy : y.length = bdyPairLen n := hy_len
          have hn_rec : GeneratorReindex.parameter bdyPairLen y.length = n := by
            rw [hy_bdy]
            exact GeneratorReindex.parameter_apply_of_strictMono bdyPairLen_strictMono n
          dsimp only [failExp]
          rw [hn_rec, hy_bdy, ite_eq_left (by simp)]
          simp only [ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure, PMF.map, B]
          rfl
        have h2 :
            (ProbComp.eval
              (OneWayReindex.familyInversionGame (randCoreSched t₁.eval)
                (randCore t₁.eval) A n)).map Bool.not =
            (BitString.uniformList (n' + B)).bind fun inp =>
              (ProbComp.eval (A n (randCore t₁.eval n inp))).map fun cand =>
                randCore t₁.eval n (cand.take (randCoreSched t₁.eval n)) !=
                  randCore t₁.eval n inp := by
          have hlen_sched : randCoreSched t₁.eval n = n' + B := rfl
          simp only [OneWayReindex.familyInversionGame, ProbComp.eval_bind,
            BitString.eval_sampleList, ProbComp.eval_pure, PMF.map_bind, hlen_sched]
          apply PMF.bind_congr_on_support
          intro inp _
          simp only [PMF.map, PMF.pure_bind, Function.comp_def]
          rfl
        have hnot_eq :
            ((ProbComp.eval (OneWayReindex.familyInversionGame
              (randCoreSched t₁.eval) (randCore t₁.eval) A n)).map Bool.not) true =
            (ProbComp.eval (OneWayReindex.familyInversionGame
              (randCoreSched t₁.eval) (randCore t₁.eval) A n)) false := by
          rw [PMF.map_apply, tsum_bool]
          simp
        rw [h1, ← h2, hnot_eq]
      have hfail_lt :
          ((ProbComp.eval
            (OneWayReindex.familyInversionGame (randCoreSched t₁.eval) (randCore t₁.eval) A n))
              false).toReal < 1 / ((q.eval n : ℕ) : ℝ) := by
        have hsum := Cslib.Probability.PMF.toReal_true_add_toReal_false (ProbComp.eval
          (OneWayReindex.familyInversionGame (randCoreSched t₁.eval) (randCore t₁.eval) A n))
        have hsucc : 1 - 1 / ((q.eval n : ℕ) : ℝ) <
            ((ProbComp.eval (OneWayReindex.familyInversionGame
              (randCoreSched t₁.eval) (randCore t₁.eval) A n)) true).toReal := hA_n
        linarith
      have hn'_le : bdyPairLen n ≤ 2 * n + 2 := by
        have := Nat.log_le_self 2 n
        unfold bdyPairLen bdyLenWidth
        omega
      have hbd_sp := bdyPairLen_sparse_from_fail (F :=
        F) hn'_le (by simp [q]) (havg_fail.trans_lt hfail_lt)
      convert hbd_sp using 3
    obtain ⟨z, hz_len, hz_prob⟩ := hDec_n hsparse y₀ hy₀_len hy₀_yes
    have hz_prob_recon : (1 : ℝ) / 3 ≤ ((ProbComp.eval (Recon z)) x).toReal := by
      have hy₀_mem_run : ((ProbComp.eval (do
          let r ← BitString.sampleList (t₁.eval n)
          return (randUniversalTMRunFor prog r (t₁.eval n)).getD [])) x).toReal ≥ 2 / 3 := by
        have hsucc_le : randSuccessProb prog (t₁.eval n) x ≤
            ((ProbComp.eval (do
              let r ← BitString.sampleList (t₁.eval n)
              return (randUniversalTMRunFor prog r (t₁.eval n)).getD [])) x).toReal := by
          rw [randSuccessProb_eq_uniformList]
          refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
          simp only [ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure, PMF.map]
          rw [PMF.bind_apply, PMF.bind_apply]
          refine tsum_le_tsum fun r => ?_
          by_cases hr : randUniversalTMRunFor prog r (t₁.eval n) = some x
          · simp [hr]
          · simp [hr]
        exact hprog_prob.trans hsucc_le
      have hn_rec : GeneratorReindex.parameter bdyPairLen y₀.length = n := by
        rw [hy₀_len]; exact GeneratorReindex.parameter_apply_of_strictMono bdyPairLen_strictMono n
      have hprog_rec : bdyDecodeProg n y₀ = prog := by
        have h1 := bdyDecodeProg_plant prog (List.replicate padLen false) [] hw_le
        simpa only [List.append_nil] using h1
      have hterm : ((ProbComp.eval (Dec z)) y₀).toReal *
          ((ProbComp.eval (do
            let r ← BitString.sampleList (t₁.eval n)
            return (randUniversalTMRunFor prog r (t₁.eval n)).getD [])) x).toReal ≤
          ((ProbComp.eval (Recon z)) x).toReal := by
        have hle_enn :
            (ProbComp.eval (Dec z)) y₀ *
              (ProbComp.eval (do
                let r ← BitString.sampleList (t₁.eval n)
                return (randUniversalTMRunFor prog r (t₁.eval n)).getD [])) x ≤
            (ProbComp.eval (Recon z)) x := by
          have hstep_eq :
              (ProbComp.eval (do
                let r ← BitString.sampleList (t₁.eval n)
                return (randUniversalTMRunFor prog r (t₁.eval n)).getD [])) x =
              (ProbComp.eval (do
                let r ← BitString.sampleList
                  (t₁.eval (GeneratorReindex.parameter bdyPairLen y₀.length))
                return (randUniversalTMRunFor
                  (bdyDecodeProg (GeneratorReindex.parameter bdyPairLen y₀.length) y₀) r
                  (t₁.eval (GeneratorReindex.parameter bdyPairLen y₀.length))).getD [])) x := by
            rw [hn_rec, hprog_rec]
          rw [hstep_eq]
          simp only [Recon, ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure]
          rw [PMF.bind_apply]
          exact le_tsum (f := fun a =>
            (ProbComp.eval (Dec z)) a *
              (BitString.uniformList
                (t₁.eval (GeneratorReindex.parameter bdyPairLen a.length))).bind
                (fun a_1 => PMF.pure ((randUniversalTMRunFor
                  (bdyDecodeProg (GeneratorReindex.parameter bdyPairLen a.length) a) a_1
                  (t₁.eval (GeneratorReindex.parameter bdyPairLen a.length))).getD [])) x) y₀
        have := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle_enn
        rwa [ENNReal.toReal_mul] at this
      have h49 : (1 : ℝ) / 3 ≤
          ((ProbComp.eval (Dec z)) y₀).toReal *
            ((ProbComp.eval (do
              let r ← BitString.sampleList (t₁.eval n)
              return (randUniversalTMRunFor prog r (t₁.eval n)).getD [])) x).toReal := by
        nlinarith [hz_prob, hy₀_mem_run]
      exact h49.trans hterm
    have hlog1' : cRecon + 1 ≤ Nat.log 2 n := hlog1
    have hlog2' : 2 * Nat.log 2 n ≤ n := hlog2
    have hlog_n_le : Nat.log 2 n ≤ Nat.log 2 (bdyPairLen n) := by
      refine Nat.log_mono_right ?_
      unfold bdyPairLen bdyLenWidth
      omega
    have hz_len_ub : z.length + 3 * Nat.log 2 n ≤ Nat.log 2 n + 1 + n := by
      have hz0 : z.length = bdyPairLen x.length - 3 * Nat.log 2 (bdyPairLen x.length) := by
        simpa using hz_len
      have h3le : 3 * Nat.log 2 n ≤ 3 * Nat.log 2 (bdyPairLen n) := Nat.mul_le_mul_left 3 hlog_n_le
      have hb_eq : bdyPairLen n = Nat.log 2 n + 1 + n := rfl
      have hz1 : z.length = bdyPairLen n - 3 * Nat.log 2 (bdyPairLen n) := hz0
      have hz2 : z.length ≤ bdyPairLen n - 3 * Nat.log 2 n := by
        rw [hz1]; exact Nat.sub_le_sub_left h3le _
      omega
    have hz_le_n : z.length ≤ n := by omega
    have hstep_t₂ : pRecon.eval z.length ≤ t₂.eval n :=
      (hpRecon_mono hz_le_n).trans (by simp [t₂])
    have hrK_t₂ := hRecon_rK (t := t₂.eval) (δ := 1 / 3) z x hstep_t₂ hz_prob_recon
    have hno_yes : (n : ℕ∞) < randTimeBounded (1 - 2 / 3) t₂.eval x + (Nat.log 2 n : ℕ∞) :=
      hx_yes.2
    rw [show (1 - 2 / 3 : ℝ) = 1 / 3 by norm_num] at hno_yes
    have hcomb : (n : ℕ∞) < ((z.length + cRecon + Nat.log 2 n : ℕ) : ℕ∞) := by
      calc (n : ℕ∞)
          < randTimeBounded (1 / 3) t₂.eval x + (Nat.log 2 n : ℕ∞) := hno_yes
        _ ≤ (z.length + cRecon : ℕ) + (Nat.log 2 n : ℕ∞) := by gcongr
        _ = ((z.length + cRecon + Nat.log 2 n : ℕ) : ℕ∞) := by push_cast; rfl
    have hlt_nat : n < z.length + cRecon + Nat.log 2 n := by exact_mod_cast hcomb
    omega
  · -- NO case (Claim 4.4): `rK_{1/3}^{t₂}(x) ≥ n - 3`.
    subst hx
    let n := x.length
    have hn4 : 4 ≤ n := by omega
    have hrK_ge : ((n - 3 : ℕ) : ℕ∞) ≤ randTimeBounded (1 / 3) t₂.eval x := by
      have h1 : (n : ℕ∞) ≤ randTimeBounded (1 - 2 / 3) t₂.eval x + ((2 + 1 : ℕ) : ℕ∞) := hx_no
      rw [show (1 - 2 / 3 : ℝ) = 1 / 3 by norm_num] at h1
      cases hval : randTimeBounded (1 / 3) t₂.eval x with
      | top => simp
      | coe m =>
        rw [hval] at h1
        have hm : n ≤ m + 3 := by exact_mod_cast h1
        exact_mod_cast (show n - 3 ≤ m by omega)
    have hsmall_prob : ∀ prog : List Bool, prog.length ≤ n - 4 →
        randSuccessProb prog (t₁.eval n) x < 1 / 3 := by
      intro prog hprog_len
      by_contra hge
      push Not at hge
      have hle_t₂ : 1 / 3 ≤ randSuccessProb prog (t₂.eval n) x :=
        hge.trans (randSuccessProb_mono_time prog (h₁₂ n) x)
      have hle_rK := randTimeBoundedAt_le_length hle_t₂
      have h1 : ((n - 3 : ℕ) : ℕ∞) ≤ (prog.length : ℕ∞) :=
        hrK_ge.trans (by simpa [randTimeBounded_eq_at] using hle_rK)
      have hnat : n - 3 ≤ prog.length := by exact_mod_cast h1
      omega
    let B := n ^ 3 * t₁.eval n
    let badTapes : Set (List Bool) :=
      {rTape | ∃ prog : List Bool, prog.length ≤ n - 4 ∧
        n ^ 3 < 2 * (List.range (n ^ 3)).countP fun j =>
          decide (randUniversalTMRunFor prog (BitString.listBlock (t₁.eval n) rTape j)
            (t₁.eval n) = some x)}
    have hbad_le : ((BitString.uniformList B).toOuterMeasure badTapes).toReal ≤ 1 / 3 := by
      classical
      let P_set : Finset (List Bool) :=
        ((Finset.range (n - 3)).biUnion fun k =>
          (Finset.univ : Finset (BitString k)).image List.ofFn)
      have hP_sub : ∀ prog : List Bool, prog.length ≤ n - 4 → prog ∈ P_set := by
        intro prog hprog
        simp only [P_set, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
          Finset.mem_univ, true_and]
        exact ⟨prog.length, by omega, fun i => prog.get i, List.ofFn_get prog⟩
      have hP_card : P_set.card ≤ 2 ^ (n - 3) := by
        calc P_set.card
            ≤ ∑ k ∈ Finset.range (n - 3),
                ((Finset.univ : Finset (BitString k)).image List.ofFn).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ k ∈ Finset.range (n - 3), 2 ^ k := by
              refine Finset.sum_le_sum fun k _ => ?_
              refine Finset.card_image_le.trans_eq ?_
              simp [Fintype.card_bool, Fintype.card_fin]
          _ = 2 ^ (n - 3) - 1 := by
              induction (n - 3) with
              | zero => simp
              | succ m ih =>
                rw [Finset.sum_range_succ, pow_succ]
                omega
          _ ≤ 2 ^ (n - 3) := Nat.sub_le _ _
      let badFor (prog : List Bool) : Set (List Bool) :=
        {rTape | n ^ 3 < 2 * (List.range (n ^ 3)).countP fun j =>
          decide (randUniversalTMRunFor prog (BitString.listBlock (t₁.eval n) rTape j)
            (t₁.eval n) = some x)}
      have hbad_eq : badTapes ⊆ ⋃ prog ∈ (P_set : Set (List Bool)), badFor prog := by
        intro rTape ⟨prog, hprog, hcnt⟩
        exact Set.mem_iUnion₂.mpr ⟨prog, hP_sub prog hprog, hcnt⟩
      have hsingle_le : ∀ prog ∈ P_set,
          ((BitString.uniformList B).toOuterMeasure (badFor prog)).toReal ≤
            2 * Real.exp (-((n : ℝ) ^ 3 * (1 / 6 : ℝ) ^ 2) / 2) := by
        intro prog hprog
        have hprog_len : prog.length ≤ n - 4 := by
          simp only [P_set, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
            Finset.mem_univ, true_and] at hprog
          obtain ⟨k, hk, g, rfl⟩ := hprog
          simp only [List.length_ofFn]; omega
        have hlt := hsmall_prob prog hprog_len
        let fT (r : List Bool) : Bool := decide (randUniversalTMRunFor prog r (t₁.eval n) = some x)
        have hmean : (((BitString.uniformList (t₁.eval n)).map fT) true).toReal =
            randSuccessProb prog (t₁.eval n) x := by
          rw [randSuccessProb_eq_uniformList]
        have hhoeff := blockTrials_hoeffding_bound fT (n ^ 3) (t₁.eval n)
          (by norm_num : (0 : ℝ) ≤ 1 / 6)
        rw [hmean] at hhoeff
        have hsub : badFor prog ⊆
            {rTape | (1 / 6 : ℝ) ≤
              |(((List.range (n ^ 3)).countP fun j =>
                  fT (BitString.listBlock (t₁.eval n) rTape j) : ℕ) : ℝ) / ((n ^ 3 : ℕ) : ℝ) -
                randSuccessProb prog (t₁.eval n) x|} := by
          intro rTape hr
          simp only [badFor, Set.mem_ofPred_eq] at hr ⊢
          have hNpos : (0 : ℝ) < ((n ^ 3 : ℕ) : ℝ) := by positivity
          have hfrac : (1 : ℝ) / 2 <
              (((List.range (n ^ 3)).countP fun j =>
                fT (BitString.listBlock (t₁.eval n) rTape j) : ℕ) : ℝ) / ((n ^ 3 : ℕ) : ℝ) := by
            rw [div_lt_div_iff₀ (by norm_num) hNpos, one_mul]
            have hr' : n ^ 3 < (List.range (n ^ 3)).countP
                (fun j => fT (BitString.listBlock (t₁.eval n) rTape j)) * 2 := by
              change n ^ 3 < 2 * (List.range (n ^ 3)).countP
                (fun j => fT (BitString.listBlock (t₁.eval n) rTape j)) at hr
              omega
            exact_mod_cast hr'
          have hsub : (1 : ℝ) / 6 ≤
              (((List.range (n ^ 3)).countP fun j =>
                fT (BitString.listBlock (t₁.eval n) rTape j) : ℕ) : ℝ) / ((n ^ 3 : ℕ) : ℝ) -
              randSuccessProb prog (t₁.eval n) x := by linarith
          exact hsub.trans (le_abs_self _)
        have hmono_b := (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          ((BitString.uniformList B).toOuterMeasure.mono hsub)).trans hhoeff
        simpa [B] using hmono_b
      have hunion_real : ((BitString.uniformList B).toOuterMeasure badTapes).toReal ≤
          ∑ prog ∈ P_set, ((BitString.uniformList B).toOuterMeasure (badFor prog)).toReal :=
        (Cslib.Probability.PMF.toOuterMeasure_toReal_mono (BitString.uniformList B) hbad_eq).trans
          (Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le _ P_set badFor)
      have hsum_bd :
          ∑ prog ∈ P_set, ((BitString.uniformList B).toOuterMeasure (badFor prog)).toReal ≤
            (P_set.card : ℝ) * (2 * Real.exp (-((n : ℝ) ^ 3 * (1 / 6 : ℝ) ^ 2) / 2)) := by
        calc ∑ prog ∈ P_set, ((BitString.uniformList B).toOuterMeasure (badFor prog)).toReal
            ≤ ∑ _prog ∈ P_set, (2 * Real.exp (-((n : ℝ) ^ 3 * (1 / 6 : ℝ) ^ 2) / 2)) :=
              Finset.sum_le_sum hsingle_le
          _ = _ := by simp [mul_comm]
      have hpow_bd :
          (P_set.card : ℝ) * (2 * Real.exp (-((n : ℝ) ^ 3 * (1 / 6 : ℝ) ^ 2) / 2)) ≤ 1 / 12 := by
        have hcard_r : (P_set.card : ℝ) ≤ (2 : ℝ) ^ (n - 3) := by exact_mod_cast hP_card
        refine (mul_le_mul_of_nonneg_right hcard_r (by positivity)).trans ?_
        exact exp_neg_cube_union_bound n hn1200
      linarith
    have hfalse_ge :
        1 - ((BitString.uniformList B).toOuterMeasure badTapes).toReal ≤
          ((ProbComp.eval (Bool.not <$> M x)) true).toReal := by
      have hgood_false : ∀ rTape, rTape ∉ badTapes → ∀ coins : List Bool,
          ((List.range (n - 3)).any fun i => tryInv x rTape coins i) = false := by
        intro rTape hgood coins
        rw [Bool.eq_false_iff]
        intro htrue
        obtain ⟨i, hi_mem, hi_try⟩ := List.any_eq_true.mp htrue
        have hi_le : i ≤ n - 4 := by
          rw [List.mem_range] at hi_mem; omega
        have hcore := beq_iff_eq.mp hi_try
        obtain ⟨hidx, _, hcnt⟩ := (randCore_eq_randTargetImage_iff (n := n)).mp hcore
        let prog := bdyDecodeProg n ((evalA (n, randTargetImage i x rTape) coins).take
          (randCoreSched t₁.eval n))
        have hprog_len : prog.length ≤ n - 4 :=
          (length_bdyDecodeProg_le n _).trans (hidx.le.trans hi_le)
        exact hgood ⟨prog, hprog_len, hcnt⟩
      have htrue_le : ((ProbComp.eval (M x)) true).toReal ≤
          ((BitString.uniformList B).toOuterMeasure badTapes).toReal := by
        have henn : (ProbComp.eval (M x)) true ≤
            (BitString.uniformList B).toOuterMeasure badTapes := by
          have hM_eq : ProbComp.eval (M x) =
              (BitString.uniformList B).bind fun rTape =>
                (BitString.uniformList (coinBudget n)).map fun coins =>
                  (List.range (n - 3)).any fun i => tryInv x rTape coins i := by
            simp only [M, n, B, ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure,
              PMF.map]
            rfl
          rw [hM_eq, PMF.bind_apply, PMF.toOuterMeasure_apply]
          refine tsum_le_tsum fun rTape => ?_
          by_cases hbad : rTape ∈ badTapes
          · simp only [Set.indicator_of_mem hbad]
            exact mul_le_of_le_one_right (bot_le : (0 : ENNReal) ≤ _) (PMF.coe_le_one _ true)
          · simp only [Set.indicator_of_notMem hbad]
            have h0 : ((BitString.uniformList (coinBudget n)).map fun coins =>
                (List.range (n - 3)).any fun i => tryInv x rTape coins i) true = 0 := by
              rw [PMF.map_apply, tsum_eq_zero_iff]
              intro coins
              simp [hgood_false rTape hbad coins]
            simp [h0]
        exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) henn
      have hnot_eq : ((ProbComp.eval (Bool.not <$> M x)) true).toReal =
          ((ProbComp.eval (M x)) false).toReal := by
        rw [ProbComp.eval_map]
        congr 1
        rw [PMF.map_apply, tsum_eq_single false]
        · simp
        · intro b hb; cases b <;> simp_all
      have hsum := PMF.toReal_true_add_toReal_false (ProbComp.eval (M x))
      rw [hnot_eq]
      linarith
    change (2 : ℝ) / 3 ≤ ((ProbComp.eval (Bool.not <$> M x)) true).toReal
    linarith

end Papers.lipics_itcs_2026_97
