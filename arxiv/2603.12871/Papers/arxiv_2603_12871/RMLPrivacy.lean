module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Schadt, Christoph Coijanovic,
   Thorsten Strufe, "FoSAM: Forward Secret Messaging in Ad-Hoc Networks", arXiv:2603.12871v1,
   https://arxiv.org/abs/2603.12871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12871.RMLHybrid
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Receiver-Message Unlinkability (`RM\bar{L}`) in Kuhn's Privacy Game

This module completes the Section 6.2 `RM\bar{L}` unlinkability proof built on
`Papers.arxiv_2603_12871.RMLHybrid`:

* `Papers.arxiv_2603_12871.computableInPolyTime_rmlValid` and
  `Papers.arxiv_2603_12871.computableInPolyTime_rmlValidAt`: polynomial-time computability of the
  `RM\bar{L}` scenario-pair admissibility predicates.
* `Papers.arxiv_2603_12871.isPPT_rmlHybridToPRHIDAdv`: uniform strict oracle-PPT certificate for
  `rmlHybridToPRHIDAdv`.
* `Papers.arxiv_2603_12871.fosamFloodProto_satisfies_rml`: **Forward-secret `RM\bar{L}`
  privacy** — given a `PR-HID-CPA` secure, delegation-invariant, PPT HIBE `H` and a PPT
  symmetric cipher `E`, FoSAM's flooding protocol fulfills Kuhn's `RM\bar{L}` privacy game
  (`SatisfiesPrivacyNotion`) for `rmlValidAt U tChal q` for every `tChal < tBreak ≤ totalEpochs D`,
  user count `U`, and scenario length bound `q`.
-/

public section

namespace Papers.arxiv_2603_12871

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Polynomial-Time Validity Predicates -/

/-- Scenario-pair validity `rmlValid` is computable in polynomial time. -/
theorem computableInPolyTime_rmlValid :
    ComputableInPolyTime (fun p : Scenario × Scenario => rmlValid p.1 p.2)
      (encPair encScenario encScenario) encBool := by
  let e := encPair encScenario encScenario
  let hr0 : ComputableInPolyTime (fun p : Scenario × Scenario => p.1) e encScenario :=
    ComputableInPolyTime.id'.fst'
  let hr1 : ComputableInPolyTime (fun p : Scenario × Scenario => p.2) e encScenario :=
    ComputableInPolyTime.id'.snd'
  have hne0 := ComputableInPolyTime.ite
    ((ComputableInPolyTime.listIsEmpty' encConversationMessage).comp hr0)
    (ComputableInPolyTime.const (encOut := encBool) false) (ComputableInPolyTime.const true)
  have hne1 := ComputableInPolyTime.ite
    ((ComputableInPolyTime.listIsEmpty' encConversationMessage).comp hr1)
    (ComputableInPolyTime.const (encOut := encBool) false) (ComputableInPolyTime.const true)
  have hlenEq := ComputableInPolyTime.unary_beq
    ((ComputableInPolyTime.length_list encConversationMessage).comp hr0)
    ((ComputableInPolyTime.length_list encConversationMessage).comp hr1)
  have hzipList := (ComputableInPolyTime.zip encConversationMessage encConversationMessage).comp
    (hr0.prod hr1)
  let ez := encPair encBool (encPair encConversationMessage encConversationMessage)
  let hq21 : ComputableInPolyTime
      (fun q : Bool × (ConversationMessage × ConversationMessage) => q.2.1) ez
      encConversationMessage := ComputableInPolyTime.id'.snd'.fst'
  let hq22 : ComputableInPolyTime
      (fun q : Bool × (ConversationMessage × ConversationMessage) => q.2.2) ez
      encConversationMessage := ComputableInPolyTime.id'.snd'.snd'
  have hzipTest : ComputableInPolyTime
      (fun q : Bool × (ConversationMessage × ConversationMessage) =>
        (q.2.1.sender == q.2.2.sender) && (q.2.1.epoch == q.2.2.epoch) &&
        (q.2.1.payload == q.2.2.payload)) ez encBool :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.beq
          (computableInPolyTime_conversationMessage_sender.comp hq21)
          (computableInPolyTime_conversationMessage_sender.comp hq22))
        (ComputableInPolyTime.beq
          (computableInPolyTime_conversationMessage_epoch.comp hq21)
          (computableInPolyTime_conversationMessage_epoch.comp hq22)))
      (ComputableInPolyTime.beq
        (computableInPolyTime_conversationMessage_payload.comp hq21)
        (computableInPolyTime_conversationMessage_payload.comp hq22))
  have hzipAll := ComputableInPolyTime.allWith hzipTest (ComputableInPolyTime.const true) hzipList
  let hrecFn : ComputableInPolyTime (fun q : Bool × ConversationMessage => q.2.recipient)
      (encPair encBool encConversationMessage) encNat :=
    computableInPolyTime_conversationMessage_recipient.comp ComputableInPolyTime.id'.snd'
  have hrecList := (ComputableInPolyTime.listAppend encNat).comp
    ((ComputableInPolyTime.mapWith hrecFn (ComputableInPolyTime.const true) hr0).prod
      (ComputableInPolyTime.mapWith hrecFn (ComputableInPolyTime.const true) hr1))
  let er := encPair e encNat
  have hmatch : ComputableInPolyTime
      (fun z : ((Scenario × Scenario) × ℕ) × ConversationMessage => z.2.recipient == z.1.2)
      (encPair er encConversationMessage) encBool :=
    ComputableInPolyTime.beq
      (computableInPolyTime_conversationMessage_recipient.comp ComputableInPolyTime.id'.snd')
      ComputableInPolyTime.id'.fst'.snd'
  have hrecTest : ComputableInPolyTime
      (fun q : (Scenario × Scenario) × ℕ =>
        (q.1.1.filter (fun m => m.recipient == q.2)).length ==
          (q.1.2.filter (fun m => m.recipient == q.2)).length) er encBool :=
    ComputableInPolyTime.unary_beq
      ((ComputableInPolyTime.length_list encConversationMessage).comp
        (ComputableInPolyTime.filterWithInput ComputableInPolyTime.id'.fst'.fst' hmatch))
      ((ComputableInPolyTime.length_list encConversationMessage).comp
        (ComputableInPolyTime.filterWithInput ComputableInPolyTime.id'.fst'.snd' hmatch))
  have hrecAll := ComputableInPolyTime.allWith hrecTest ComputableInPolyTime.id' hrecList
  have h : ComputableInPolyTime
      (fun p : Scenario × Scenario =>
        (if p.1.isEmpty then false else true) &&
        (if p.2.isEmpty then false else true) &&
        (p.1.length == p.2.length) &&
        ((p.1.zip p.2).all fun q =>
          (q.1.sender == q.2.sender) &&
          (q.1.epoch == q.2.epoch) &&
          (q.1.payload == q.2.payload)) &&
        ((p.1.map (fun q : ConversationMessage => q.recipient) ++
          p.2.map (fun q : ConversationMessage => q.recipient)).all fun u =>
          (p.1.filter (fun m => m.recipient == u)).length ==
          (p.2.filter (fun m => m.recipient == u)).length))
      (encPair encScenario encScenario) encBool :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and' hne0 hne1) hlenEq) hzipAll) hrecAll
  have heq : (fun p : Scenario × Scenario => rmlValid p.1 p.2) =
      (fun p : Scenario × Scenario =>
        (if p.1.isEmpty then false else true) &&
        (if p.2.isEmpty then false else true) &&
        (p.1.length == p.2.length) &&
        ((p.1.zip p.2).all fun q =>
          (q.1.sender == q.2.sender) &&
          (q.1.epoch == q.2.epoch) &&
          (q.1.payload == q.2.payload)) &&
        ((p.1.map (fun q : ConversationMessage => q.recipient) ++
          p.2.map (fun q : ConversationMessage => q.recipient)).all fun u =>
          (p.1.filter (fun m => m.recipient == u)).length ==
          (p.2.filter (fun m => m.recipient == u)).length)) := by
    funext p
    rw [rmlValid_eq]
    cases p.1.isEmpty <;> cases p.2.isEmpty <;> rfl
  rw [heq]
  exact h

/-- Fixed-parameter `RM\bar{L}` validity `rmlValidAt U tChal q` is computable in polynomial
time. -/
theorem computableInPolyTime_rmlValidAt (U tChal q : ℕ) :
    ComputableInPolyTime (fun p : Scenario × Scenario => rmlValidAt U tChal q p.1 p.2)
      (encPair encScenario encScenario) encBool := by
  let hr0 : ComputableInPolyTime (fun p : Scenario × Scenario => p.1)
      (encPair encScenario encScenario) encScenario := ComputableInPolyTime.id'.fst'
  let hr1 : ComputableInPolyTime (fun p : Scenario × Scenario => p.2)
      (encPair encScenario encScenario) encScenario := ComputableInPolyTime.id'.snd'
  have hqLe := ComputableInPolyTime.unary_le'
    ((ComputableInPolyTime.length_list encConversationMessage).comp hr0)
    (ComputableInPolyTime.const q)
  have hmsgTest : ComputableInPolyTime
      (fun z : Bool × ConversationMessage => decide (z.2.recipient < U) && (z.2.epoch == tChal))
      (encPair encBool encConversationMessage) encBool :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.binary_lt'
        (computableInPolyTime_conversationMessage_recipient.comp ComputableInPolyTime.id'.snd')
        (ComputableInPolyTime.const U))
      (ComputableInPolyTime.beq
        (computableInPolyTime_conversationMessage_epoch.comp ComputableInPolyTime.id'.snd')
        (ComputableInPolyTime.const tChal))
  have h := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' computableInPolyTime_rmlValid hqLe)
      (ComputableInPolyTime.allWith hmsgTest (ComputableInPolyTime.const true) hr0))
    (ComputableInPolyTime.allWith hmsgTest (ComputableInPolyTime.const true) hr1)
  have heq : (fun p : Scenario × Scenario => rmlValidAt U tChal q p.1 p.2) =
      (fun p : Scenario × Scenario =>
        rmlValid p.1 p.2 &&
        decide (p.1.length ≤ q) &&
        p.1.all (fun m => decide (m.recipient < U) && (m.epoch == tChal)) &&
        p.2.all (fun m => decide (m.recipient < U) && (m.epoch == tChal))) := by
    funext p
    rw [rmlValidAt_eq]
  rw [heq]
  exact h

/-! ### PPT Certificate for `rmlHybridToPRHIDAdv` -/

private theorem isPPTOn_genUserKeysSim {H : HIBE} (hH : H.IsPPT) (ids : List EpochId) :
    ∀ U : ℕ, IsPPTOn encUnary (encPair (encList encBits) (encList encBits))
      (fun n => genUserKeysSim H ids n U)
  | 0 => ((ComputableInPolyTime.const
      (([], []) : List (List Bool) × List (List Bool))).isPPTOn).congr
      fun _ => by rw [genUserKeysSim_zero]
  | u + 1 => by
    let e1 := encPair encUnary (encPair encBits encBits)
    let e2 := encPair e1 encBits
    let e3 := encPair e2 (encPair (encList encBits) (encList encBits))
    have hsk : IsPPTOn e1 encBits (fun p => encKeyStack <$> skGenStack H p.1 p.2.2 ids) :=
      (isPPTOn_skGenStack_list hH).preprocess
        (ComputableInPolyTime.id'.fst'.prod
          (ComputableInPolyTime.id'.snd'.snd'.prod (ComputableInPolyTime.const ids)))
    have hrest := (isPPTOn_genUserKeysSim hH ids u).preprocess
      (ComputableInPolyTime.id'.fst'.fst' :
        ComputableInPolyTime (fun p : (ℕ × (List Bool × List Bool)) × List Bool => p.1.1)
          e2 encUnary)
    have hcomb : IsPPTOn encUnary e3
        (fun n => do
          let keys ← H.keyGen n
          let sk' ← encKeyStack <$> skGenStack H n keys.2 ids
          let rest ← genUserKeysSim H ids n u
          return (((n, keys), sk'), rest)) :=
      (hH.keyGen.bind_with (second := fun n keys => do
        let sk' ← encKeyStack <$> skGenStack H n keys.2 ids
        (fun rest => (((n, keys), sk'), rest)) <$> genUserKeysSim H ids n u)
        (hsk.bind_with (second := fun p sk' =>
          (fun rest => ((p, sk'), rest)) <$> genUserKeysSim H ids p.1 u)
          hrest.keep_input)).congr fun n => by
        simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.map,
          PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    have hpost : ComputableInPolyTime
        (fun q : ((ℕ × (List Bool × List Bool)) × List Bool) ×
            (List (List Bool) × List (List Bool)) => (q.1.1.2.1 :: q.2.1, q.1.2 :: q.2.2))
        e3 (encPair (encList encBits) (encList encBits)) :=
      ((ComputableInPolyTime.cons encBits).comp
        (ComputableInPolyTime.id'.fst'.fst'.snd'.fst'.prod ComputableInPolyTime.id'.snd'.fst')).prod
        ((ComputableInPolyTime.cons encBits).comp
          (ComputableInPolyTime.id'.fst'.snd'.prod ComputableInPolyTime.id'.snd'.snd'))
    exact (hcomb.map hpost).congr fun n => by
      rw [genUserKeysSim_succ]
      simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
        PMF.bind_bind, PMF.pure_bind, Function.comp_def]

private theorem isPPTOn_genUserKeysWithTarget {H : HIBE} (hH : H.IsPPT) (ids : List EpochId) :
    ∀ U : ℕ, IsPPTOn (encPair encUnary (encPair encBits (encPair encBits encNat)))
      (encPair (encList encBits) (encList encBits))
      (fun p : ℕ × List Bool × List Bool × ℕ =>
        genUserKeysWithTarget H ids p.1 p.2.1 p.2.2.1 p.2.2.2 U)
  | 0 => ((ComputableInPolyTime.const
      (([], []) : List (List Bool) × List (List Bool))).isPPTOn).congr
      fun _ => by rw [genUserKeysWithTarget_zero]
  | u + 1 => by
    let e0 := encPair encUnary (encPair encBits (encPair encBits encNat))
    have ih := isPPTOn_genUserKeysWithTarget hH ids u
    have hid0 : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool × ℕ => p) e0 e0 :=
      ComputableInPolyTime.id'
    have hcond : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool × ℕ => p.2.2.2 == 0) e0 encBool :=
      ComputableInPolyTime.beq hid0.snd'.snd'.snd' (ComputableInPolyTime.const 0)
    have hYes : IsPPTOn e0 (encPair (encList encBits) (encList encBits))
        (fun p => do
          let rest ← genUserKeysSim H ids p.1 u
          return (p.2.1 :: rest.1, p.2.2.1 :: rest.2)) := by
      have hrest := (isPPTOn_genUserKeysSim hH ids u).preprocess
        (hid0.fst' :
          ComputableInPolyTime (fun p : ℕ × List Bool × List Bool × ℕ => p.1) e0 encUnary)
      let e1 := encPair e0 (encPair (encList encBits) (encList encBits))
      have hid1 : ComputableInPolyTime
          (fun q : (ℕ × List Bool × List Bool × ℕ) × (List (List Bool) × List (List Bool)) => q)
          e1 e1 :=
        ComputableInPolyTime.id'
      have hpost : ComputableInPolyTime
          (fun q : (ℕ × List Bool × List Bool × ℕ) ×
              (List (List Bool) × List (List Bool)) =>
            (q.1.2.1 :: q.2.1, q.1.2.2.1 :: q.2.2))
          e1 (encPair (encList encBits) (encList encBits)) :=
        ((ComputableInPolyTime.cons encBits).comp
          (hid1.fst'.snd'.fst'.prod hid1.snd'.fst')).prod
          ((ComputableInPolyTime.cons encBits).comp
            (hid1.fst'.snd'.snd'.fst'.prod hid1.snd'.snd'))
      exact (hrest.keep_input.map hpost).congr fun p => by
        simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
          PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    have hNo : IsPPTOn e0 (encPair (encList encBits) (encList encBits))
        (fun p => do
          let keys ← H.keyGen p.1
          let st ← skGenStack H p.1 keys.2 ids
          let rest ← genUserKeysWithTarget H ids p.1 p.2.1 p.2.2.1 (p.2.2.2 - 1) u
          return (keys.1 :: rest.1, encKeyStack st :: rest.2)) := by
      let e1 := encPair e0 (encPair encBits encBits)
      let e2 := encPair e1 encBits
      let e3 := encPair e2 (encPair (encList encBits) (encList encBits))
      have hid1 : ComputableInPolyTime
          (fun p : (ℕ × List Bool × List Bool × ℕ) × (List Bool × List Bool) => p) e1 e1 :=
        ComputableInPolyTime.id'
      have hid2 : ComputableInPolyTime
          (fun p : ((ℕ × List Bool × List Bool × ℕ) × (List Bool × List Bool)) × List Bool => p)
          e2 e2 :=
        ComputableInPolyTime.id'
      have hid3 : ComputableInPolyTime
          (fun q : (((ℕ × List Bool × List Bool × ℕ) × (List Bool × List Bool)) × List Bool) ×
              (List (List Bool) × List (List Bool)) => q)
          e3 e3 :=
        ComputableInPolyTime.id'
      have hkg : IsPPTOn e0 (encPair encBits encBits) (fun p => H.keyGen p.1) :=
        hH.keyGen.preprocess hid0.fst'
      have hsk : IsPPTOn e1 encBits (fun p => encKeyStack <$> skGenStack H p.1.1 p.2.2 ids) :=
        (isPPTOn_skGenStack_list hH).preprocess
          (hid1.fst'.fst'.prod
            (hid1.snd'.snd'.prod (ComputableInPolyTime.const ids)))
      have hsub := ComputableInPolyTime.binary_sub'
        hid2.fst'.fst'.snd'.snd'.snd' (ComputableInPolyTime.const 1)
      have hrest := ih.preprocess
        (hid2.fst'.fst'.fst'.prod
          (hid2.fst'.fst'.snd'.fst'.prod
            (hid2.fst'.fst'.snd'.snd'.fst'.prod hsub)))
      have hcomb : IsPPTOn e0 e3
          (fun p => do
            let keys ← H.keyGen p.1
            let sk' ← encKeyStack <$> skGenStack H p.1 keys.2 ids
            let rest ← genUserKeysWithTarget H ids p.1 p.2.1 p.2.2.1 (p.2.2.2 - 1) u
            return (((p, keys), sk'), rest)) :=
        (hkg.bind_with (second := fun p keys => do
          let sk' ← encKeyStack <$> skGenStack H p.1 keys.2 ids
          (fun rest => (((p, keys), sk'), rest)) <$>
            genUserKeysWithTarget H ids p.1 p.2.1 p.2.2.1 (p.2.2.2 - 1) u)
          (hsk.bind_with (second := fun p sk' =>
            (fun rest => ((p, sk'), rest)) <$>
              genUserKeysWithTarget H ids p.1.1 p.1.2.1 p.1.2.2.1 (p.1.2.2.2 - 1) u)
            hrest.keep_input)).congr fun p => by
          simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.map,
            PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      have hpost : ComputableInPolyTime
          (fun q : (((ℕ × List Bool × List Bool × ℕ) × (List Bool × List Bool)) × List Bool) ×
              (List (List Bool) × List (List Bool)) => (q.1.1.2.1 :: q.2.1, q.1.2 :: q.2.2))
          e3 (encPair (encList encBits) (encList encBits)) :=
        ((ComputableInPolyTime.cons encBits).comp
          (hid3.fst'.fst'.snd'.fst'.prod hid3.snd'.fst')).prod
          ((ComputableInPolyTime.cons encBits).comp
            (hid3.fst'.snd'.prod hid3.snd'.snd'))
      exact (hcomb.map hpost).congr fun p => by
        simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
          PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    exact (IsPPTOn.cond hcond hYes hNo).congr fun p => by
      rw [genUserKeysWithTarget_succ]

private theorem isPPTOn_floodStep_enc {E : SymCipher} (hE : E.IsPPT) {α : Type} {e : α ↪ List Bool}
    {getN : α → ℕ} (hn : ComputableInPolyTime getN e encUnary)
    {getScen : α → Scenario} (hr : ComputableInPolyTime getScen e encScenario) :
    IsPPTOn (encPair e (encPair encBits encBits)) encBits
      (fun p : α × (List Bool × List Bool) =>
        E.encrypt (getN p.1) (E.kdf (getN p.1) p.2.1)
          ((getScen p.1).headD ⟨0, 0, 0, []⟩).payload) := by
  have hm := ComputableInPolyTime.listHeadDWithInput hr
    (ComputableInPolyTime.const (⟨0, 0, 0, []⟩ : ConversationMessage))
  have hid1 : ComputableInPolyTime (fun p : α × (List Bool × List Bool) => p)
      (encPair e (encPair encBits encBits)) (encPair e (encPair encBits encBits)) :=
    ComputableInPolyTime.id'
  have hn1 := hn.comp hid1.fst'
  have hk1 := hE.kdf.comp (hn1.prod hid1.snd'.fst')
  have hp1 := computableInPolyTime_conversationMessage_payload.comp (hm.comp hid1.fst')
  exact hE.encrypt.preprocess (hn1.prod (hk1.prod hp1))

private theorem computableInPolyTime_floodConsAux :
    ComputableInPolyTime
      (fun p : (Scenario × List Bool × List Bool) × List FloodedPacket =>
        ((((p.1.1.headD ⟨0, 0, 0, []⟩).sender,
          (p.1.1.headD ⟨0, 0, 0, []⟩).epoch),
          encPair encBits encBits (p.1.2.1, p.1.2.2)) :: p.2))
      (encPair (encPair encScenario (encPair encBits encBits)) (encList encFloodedPacket))
      (encList encFloodedPacket) := by
  have hid0 : ComputableInPolyTime
      (fun p : (Scenario × List Bool × List Bool) × List FloodedPacket => p)
      (encPair (encPair encScenario (encPair encBits encBits)) (encList encFloodedPacket))
      (encPair (encPair encScenario (encPair encBits encBits)) (encList encFloodedPacket)) :=
    ComputableInPolyTime.id'
  have hm : ComputableInPolyTime
      (fun p : (Scenario × List Bool × List Bool) × List FloodedPacket =>
        p.1.1.headD ⟨0, 0, 0, []⟩)
      (encPair (encPair encScenario (encPair encBits encBits)) (encList encFloodedPacket))
      encConversationMessage :=
    ComputableInPolyTime.listHeadDWithInput hid0.fst'.fst'
      (ComputableInPolyTime.const (⟨0, 0, 0, []⟩ : ConversationMessage))
  have hs : ComputableInPolyTime
      (fun p : (Scenario × List Bool × List Bool) × List FloodedPacket =>
        (p.1.1.headD ⟨0, 0, 0, []⟩).sender)
      (encPair (encPair encScenario (encPair encBits encBits)) (encList encFloodedPacket))
      encNat :=
    computableInPolyTime_conversationMessage_sender.comp hm
  have he : ComputableInPolyTime
      (fun p : (Scenario × List Bool × List Bool) × List FloodedPacket =>
        (p.1.1.headD ⟨0, 0, 0, []⟩).epoch)
      (encPair (encPair encScenario (encPair encBits encBits)) (encList encFloodedPacket))
      encNat :=
    computableInPolyTime_conversationMessage_epoch.comp hm
  have hc : ComputableInPolyTime
      (fun p : (Scenario × List Bool × List Bool) × List FloodedPacket =>
        encPair encBits encBits p.1.2)
      (encPair (encPair encScenario (encPair encBits encBits)) (encList encFloodedPacket))
      encBits :=
    hid0.fst'.snd'.encoding_comp
  have hpair : ComputableInPolyTime
      (fun p : (Scenario × List Bool × List Bool) × List FloodedPacket =>
        ((((p.1.1.headD ⟨0, 0, 0, []⟩).sender,
          (p.1.1.headD ⟨0, 0, 0, []⟩).epoch),
          encPair encBits encBits p.1.2), p.2))
      (encPair (encPair encScenario (encPair encBits encBits)) (encList encFloodedPacket))
      (encPair encFloodedPacket (encList encFloodedPacket)) :=
    ((hs.prod he).prod hc).prod hid0.snd'
  have hcomp := (ComputableInPolyTime.cons encFloodedPacket).comp hpair
  have heq :
      ((fun q : FloodedPacket × List FloodedPacket => q.1 :: q.2) ∘
        fun p : (Scenario × List Bool × List Bool) × List FloodedPacket =>
          ((((p.1.1.headD ⟨0, 0, 0, []⟩).sender,
            (p.1.1.headD ⟨0, 0, 0, []⟩).epoch),
            encPair encBits encBits p.1.2), p.2)) =
      (fun p : (Scenario × List Bool × List Bool) × List FloodedPacket =>
        ((((p.1.1.headD ⟨0, 0, 0, []⟩).sender,
          (p.1.1.headD ⟨0, 0, 0, []⟩).epoch),
          encPair encBits encBits (p.1.2.1, p.1.2.2)) :: p.2)) := by
    funext ⟨⟨sc, k, c⟩, tl⟩
    rfl
  rw [← heq]
  exact hcomp

private theorem computableInPolyTime_floodStep_cons {α : Type} {e : α ↪ List Bool}
    {getScen : α → Scenario} (hr : ComputableInPolyTime getScen e encScenario) :
    ComputableInPolyTime
      (fun q : ((α × (List Bool × List Bool)) × List Bool) × List FloodedPacket =>
        ((((getScen q.1.1.1).headD ⟨0, 0, 0, []⟩).sender,
          ((getScen q.1.1.1).headD ⟨0, 0, 0, []⟩).epoch),
          encPair encBits encBits (q.1.1.2.2, q.1.2)) :: q.2)
      (encPair (encPair (encPair e (encPair encBits encBits)) encBits)
        (encList encFloodedPacket))
      (encList encFloodedPacket) := by
  have hid3 : ComputableInPolyTime
      (fun q : ((α × (List Bool × List Bool)) × List Bool) × List FloodedPacket => q)
      (encPair (encPair (encPair e (encPair encBits encBits)) encBits)
        (encList encFloodedPacket))
      (encPair (encPair (encPair e (encPair encBits encBits)) encBits)
        (encList encFloodedPacket)) :=
    ComputableInPolyTime.id'
  have hprep : ComputableInPolyTime
      (fun q : ((α × (List Bool × List Bool)) × List Bool) × List FloodedPacket =>
        ((getScen q.1.1.1, (q.1.1.2.2, q.1.2)), q.2))
      (encPair (encPair (encPair e (encPair encBits encBits)) encBits)
        (encList encFloodedPacket))
      (encPair (encPair encScenario (encPair encBits encBits)) (encList encFloodedPacket)) :=
    ((hr.comp hid3.fst'.fst'.fst').prod
      (hid3.fst'.fst'.snd'.snd'.prod hid3.fst'.snd')).prod hid3.snd'
  have hcomp := computableInPolyTime_floodConsAux.comp hprep
  have heq :
      ((fun p : (Scenario × List Bool × List Bool) × List FloodedPacket =>
          ((((p.1.1.headD ⟨0, 0, 0, []⟩).sender,
            (p.1.1.headD ⟨0, 0, 0, []⟩).epoch),
            encPair encBits encBits (p.1.2.1, p.1.2.2)) :: p.2)) ∘
        fun q : ((α × (List Bool × List Bool)) × List Bool) × List FloodedPacket =>
          ((getScen q.1.1.1, (q.1.1.2.2, q.1.2)), q.2)) =
      (fun q : ((α × (List Bool × List Bool)) × List Bool) × List FloodedPacket =>
        ((((getScen q.1.1.1).headD ⟨0, 0, 0, []⟩).sender,
          ((getScen q.1.1.1).headD ⟨0, 0, 0, []⟩).epoch),
          encPair encBits encBits (q.1.1.2.2, q.1.2)) :: q.2) := by
    funext ⟨⟨⟨a, k, b⟩, c⟩, tl⟩
    rfl
  rw [← heq]
  exact hcomp

private theorem isPPTOn_floodStep_tail {α : Type} {e : α ↪ List Bool}
    {getScen : α → Scenario} (hr : ComputableInPolyTime getScen e encScenario)
    {genTail : α → ProbComp (List FloodedPacket)}
    (hTail : IsPPTOn e (encList encFloodedPacket) genTail) :
    IsPPTOn (encPair (encPair e (encPair encBits encBits)) encBits)
      (encList encFloodedPacket)
      (fun p : (α × (List Bool × List Bool)) × List Bool =>
        (fun tl => ((((getScen p.1.1).headD ⟨0, 0, 0, []⟩).sender,
          ((getScen p.1.1).headD ⟨0, 0, 0, []⟩).epoch),
          encPair encBits encBits (p.1.2.2, p.2)) :: tl) <$> genTail p.1.1) := by
  have hid2 : ComputableInPolyTime (fun p : (α × (List Bool × List Bool)) × List Bool => p)
      (encPair (encPair e (encPair encBits encBits)) encBits)
      (encPair (encPair e (encPair encBits encBits)) encBits) :=
    ComputableInPolyTime.id'
  have hTail2 : IsPPTOn (encPair (encPair e (encPair encBits encBits)) encBits)
      (encList encFloodedPacket)
      (fun p : (α × (List Bool × List Bool)) × List Bool => genTail p.1.1) :=
    hTail.preprocess hid2.fst'.fst'
  exact hTail2.map_with (computableInPolyTime_floodStep_cons hr)

private theorem isPPTOn_floodStep_aux {E : SymCipher} (hE : E.IsPPT) {α : Type} {e : α ↪ List Bool}
    {getN : α → ℕ} (hn : ComputableInPolyTime getN e encUnary)
    {getScen : α → Scenario} (hr : ComputableInPolyTime getScen e encScenario)
    {genKC : α → ProbComp (List Bool × List Bool)}
    (hKC : IsPPTOn e (encPair encBits encBits) genKC)
    {genTail : α → ProbComp (List FloodedPacket)}
    (hTail : IsPPTOn e (encList encFloodedPacket) genTail) :
    IsPPTOn e (encList encFloodedPacket) fun a =>
      if (getScen a).isEmpty then pure [] else do
        let kc ← genKC a
        let c' ← E.encrypt (getN a) (E.kdf (getN a) kc.1)
          ((getScen a).headD ⟨0, 0, 0, []⟩).payload
        let tl ← genTail a
        return ((((getScen a).headD ⟨0, 0, 0, []⟩).sender,
          ((getScen a).headD ⟨0, 0, 0, []⟩).epoch),
          encPair encBits encBits (kc.2, c')) :: tl := by
  have hcond := (ComputableInPolyTime.listIsEmpty' encConversationMessage).comp hr
  have hnil : IsPPTOn e (encList encFloodedPacket) (fun _ => pure []) :=
    (ComputableInPolyTime.const ([] : List FloodedPacket)).isPPTOn
  have hc' := isPPTOn_floodStep_enc hE hn hr
  have hTailMap := isPPTOn_floodStep_tail hr hTail
  have hElse : IsPPTOn e (encList encFloodedPacket)
      (fun a => do
        let kc ← genKC a
        let c' ← E.encrypt (getN a) (E.kdf (getN a) kc.1)
          ((getScen a).headD ⟨0, 0, 0, []⟩).payload
        (fun tl => ((((getScen a).headD ⟨0, 0, 0, []⟩).sender,
          ((getScen a).headD ⟨0, 0, 0, []⟩).epoch),
          encPair encBits encBits (kc.2, c')) :: tl) <$> genTail a) :=
    hKC.bind_with (hc'.bind_with hTailMap)
  exact (IsPPTOn.cond hcond hnil hElse).congr fun a => by
    dsimp only [Function.comp_def]
    by_cases hem : (getScen a).isEmpty = true
    · simp only [hem, ↓reduceIte]
    · simp only [hem, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_map,
        ProbComp.eval_pure]
      rfl

private theorem isPPTOn_encryptScenarioHybridFuel {H : HIBE} {E : SymCipher}
    (hH : H.IsPPT) (hE : E.IsPPT) (idChal : EpochId) :
    ∀ (k h : ℕ), IsPPTOn (encPair encUnary (encPair (encList encBits) encScenario))
      (encList encFloodedPacket)
      (fun p : ℕ × List (List Bool) × Scenario =>
        encryptScenarioHybridFuel H E idChal p.1 p.2.1 k h p.2.2)
  | 0, _ => ((ComputableInPolyTime.const ([] : List FloodedPacket)).isPPTOn).congr
      fun _ => by rw [encryptScenarioHybridFuel_zero]
  | k + 1, h => by
    let e0 := encPair encUnary (encPair (encList encBits) encScenario)
    have hid0 : ComputableInPolyTime (fun p : ℕ × List (List Bool) × Scenario => p) e0 e0 :=
      ComputableInPolyTime.id'
    let hn : ComputableInPolyTime (fun p : ℕ × List (List Bool) × Scenario => p.1) e0 encUnary :=
      hid0.fst'
    let hr : ComputableInPolyTime (fun p : ℕ × List (List Bool) × Scenario => p.2.2)
        e0 encScenario := hid0.snd'.snd'
    have htlPrep : ComputableInPolyTime
        (fun p : ℕ × List (List Bool) × Scenario => (p.1, (p.2.1, p.2.2.tail))) e0 e0 :=
      hn.prod (hid0.snd'.fst'.prod
        ((ComputableInPolyTime.listTail encConversationMessage).comp hr))
    cases h with
    | zero =>
      have henc0 := hH.enc.preprocess (hn.prod ((ComputableInPolyTime.listGetD_binary
        ([] : List Bool) hid0.snd'.fst'
        (computableInPolyTime_conversationMessage_recipient.comp
          (ComputableInPolyTime.listHeadDWithInput hr
            (ComputableInPolyTime.const (⟨0, 0, 0, []⟩ : ConversationMessage))))).prod
        (ComputableInPolyTime.const idChal)))
      have henc : IsPPTOn e0 (encPair encBits encBits)
          (fun p => H.enc p.1 (p.2.1.getD (p.2.2.headD ⟨0, 0, 0, []⟩).recipient []) idChal) :=
        henc0.congr fun _ => rfl
      exact (isPPTOn_floodStep_aux hE hn hr henc
        ((isPPTOn_encryptScenarioHybridFuel hH hE idChal k 0).preprocess htlPrep)).congr fun p =>
        by
        rcases p with ⟨n, pks, sc⟩
        cases sc with
        | nil => simp [encryptScenarioHybridFuel_succ_zero_nil]
        | cons m rest => simp [encryptScenarioHybridFuel_succ_zero_cons]
    | succ h' =>
      exact (isPPTOn_floodStep_aux hE hn hr (hH.sampleKC.preprocess hn)
        ((isPPTOn_encryptScenarioHybridFuel hH hE idChal k h').preprocess htlPrep)).congr fun p =>
        by
        rcases p with ⟨n, pks, sc⟩
        cases sc with
        | nil => simp [encryptScenarioHybridFuel_succ_succ_nil]
        | cons m rest => simp [encryptScenarioHybridFuel_succ_succ_cons]

private theorem isPPTOn_encryptScenarioAtStepFuel {H : HIBE} {E : SymCipher}
    (hH : H.IsPPT) (hE : E.IsPPT) (idChal : EpochId) :
    ∀ (k h : ℕ),
      IsPPTOn (encPair encUnary (encPair (encList encBits)
        (encPair encBits (encPair encBits encScenario))))
        (encList encFloodedPacket)
        (fun p : ℕ × List (List Bool) × List Bool × List Bool × Scenario =>
          encryptScenarioAtStepFuel H E idChal p.1 p.2.1 p.2.2.1 p.2.2.2.1 k h p.2.2.2.2)
  | 0, _ => ((ComputableInPolyTime.const ([] : List FloodedPacket)).isPPTOn).congr
      fun _ => by rw [encryptScenarioAtStepFuel_zero]
  | k + 1, h => by
    let e0 := encPair encUnary (encPair (encList encBits)
      (encPair encBits (encPair encBits encScenario)))
    have hid0 : ComputableInPolyTime
        (fun p : ℕ × List (List Bool) × List Bool × List Bool × Scenario => p) e0 e0 :=
      ComputableInPolyTime.id'
    let hn : ComputableInPolyTime
        (fun p : ℕ × List (List Bool) × List Bool × List Bool × Scenario => p.1) e0 encUnary :=
      hid0.fst'
    let hr : ComputableInPolyTime
        (fun p : ℕ × List (List Bool) × List Bool × List Bool × Scenario => p.2.2.2.2)
        e0 encScenario := hid0.snd'.snd'.snd'.snd'
    have htail := (ComputableInPolyTime.listTail encConversationMessage).comp hr
    cases h with
    | zero =>
      have hkc : IsPPTOn e0 (encPair encBits encBits) (fun p => pure (p.2.2.1, p.2.2.2.1)) :=
        (hid0.snd'.snd'.fst'.prod hid0.snd'.snd'.snd'.fst').isPPTOn
      have htl := (isPPTOn_encryptScenarioHybridFuel hH hE idChal k 0).preprocess
        (hn.prod (hid0.snd'.fst'.prod htail))
      exact (isPPTOn_floodStep_aux hE hn hr hkc htl).congr fun p => by
        rcases p with ⟨n, pks, kStar, cStar, sc⟩
        cases sc with
        | nil => simp [encryptScenarioAtStepFuel_succ_zero_nil]
        | cons m rest => simp [encryptScenarioAtStepFuel_succ_zero_cons, ProbComp.eval_bind]
    | succ h' =>
      have htl := (isPPTOn_encryptScenarioAtStepFuel hH hE idChal k h').preprocess
        (hn.prod (hid0.snd'.fst'.prod
          (hid0.snd'.snd'.fst'.prod
            (hid0.snd'.snd'.snd'.fst'.prod htail))))
      exact (isPPTOn_floodStep_aux hE hn hr (hH.sampleKC.preprocess hn) htl).congr fun p => by
        rcases p with ⟨n, pks, kStar, cStar, sc⟩
        cases sc with
        | nil => simp [encryptScenarioAtStepFuel_succ_succ_nil]
        | cons m rest => simp [encryptScenarioAtStepFuel_succ_succ_cons]

/-- The `RM\bar{L}`-to-`PR-HID-CPA` reduction adversary `rmlHybridToPRHIDAdv` is uniform
strict oracle PPT (`PRHIDAdversary.IsPPT`) whenever `H`, `E`, `A`, `skLimit`, and `encLimit`
are PPT / polynomial-time. -/
theorem isPPT_rmlHybridToPRHIDAdv {H : HIBE} {E : SymCipher} (hH : H.IsPPT) (hE : E.IsPPT)
    {A : KuhnAdversary Scenario FloodObservation}
    (hA : A.IsPPT encScenario encFloodObservation)
    (D tChal tBreak U q h : ℕ) (side : Bool)
    {skLimit encLimit : ℕ → ℕ}
    (hskLim : ComputableInPolyTime skLimit encUnary encUnary)
    (hencLim : ComputableInPolyTime encLimit encUnary encUnary) :
    (rmlHybridToPRHIDAdv H E A D tChal tBreak U q h side skLimit encLimit).IsPPT := by
  let idChal := epochId D tChal
  let ids := stackIds D tBreak
  let e0 := encPair encUnary encBits
  let eChoice := encPair (encPair encScenario encScenario) encBits
  let e1 := encPair e0 eChoice
  have hid0 : ComputableInPolyTime (fun p : ℕ × List Bool => p) e0 e0 :=
    ComputableInPolyTime.id'
  have hid1 : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ((Scenario × Scenario) × List Bool) => p) e1 e1 :=
    ComputableInPolyTime.id'
  have hStep1 : IsOraclePPTOn (Operation := PRHIDOp) e0 eChoice
      (fun p => ProbOracleComp.sample (A.choose p.1)) :=
    (hA.choose.preprocess hid0.fst').isOraclePPTOn
  have hCond1 : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ((Scenario × Scenario) × List Bool) =>
        rmlValidAt U tChal q p.2.1.1 p.2.1.2) e1 encBool :=
    (computableInPolyTime_rmlValidAt U tChal q).comp hid1.snd'.fst'
  have hNo1 : IsOraclePPTOn (Operation := PRHIDOp) e1 encBool
      (fun p => do
        let _ ← List.take (encLimit p.1.1) <$>
          ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
            (PRHIDOp.enc, idChal)
        return false) :=
    (IsOraclePPTOn.query_take PRHIDOp.enc (ComputableInPolyTime.const idChal)
      (hencLim.comp hid1.fst'.fst')).bind_with
      ((ComputableInPolyTime.const false).isOraclePPTOn (Operation := PRHIDOp))
  have hr1 : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ((Scenario × Scenario) × List Bool) =>
        if side then p.2.1.2 else p.2.1.1) e1 encScenario := by
    cases side
    · exact hid1.snd'.fst'.fst'
    · exact hid1.snd'.fst'.snd'
  have hCond2 : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ((Scenario × Scenario) × List Bool) =>
        decide (h < (if side then p.2.1.2 else p.2.1.1).length)) e1 encBool :=
    ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const h)
      ((ComputableInPolyTime.length_list encConversationMessage).comp hr1)
  have hTrue : IsOraclePPTOn (Operation := PRHIDOp) e1 encBool
      (fun p => do
        let msgH := (if side then p.2.1.2 else p.2.1.1).getD h ⟨0, 0, 0, []⟩
        let skChal ← queryStackOracle (skLimit p.1.1) ids
        let kcEnc ← List.take (encLimit p.1.1) <$>
          ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
            (PRHIDOp.enc, idChal)
        let userKeys ← ProbOracleComp.sample
          (genUserKeysWithTarget H ids p.1.1 p.1.2 skChal msgH.recipient U)
        let packets ← ProbOracleComp.sample
          (encryptScenarioAtStepFuel H E idChal p.1.1 userKeys.1
            (unframe kcEnc) (dropFrame kcEnc) q h (if side then p.2.1.2 else p.2.1.1))
        ProbOracleComp.sample (A.guess p.1.1 p.2.2 (userKeys, packets))) := by
    let e2 := encPair e1 encBits
    let e3 := encPair e2 encBits
    let e4 := encPair e3 (encPair (encList encBits) (encList encBits))
    let e5 := encPair e4 (encList encFloodedPacket)
    have hid2 : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × ((Scenario × Scenario) × List Bool)) × List Bool => p)
        e2 e2 :=
      ComputableInPolyTime.id'
    have hid3 : ComputableInPolyTime
        (fun p : (((ℕ × List Bool) × ((Scenario × Scenario) × List Bool)) × List Bool) ×
            List Bool => p) e3 e3 :=
      ComputableInPolyTime.id'
    have hid4 : ComputableInPolyTime
        (fun p : ((((ℕ × List Bool) × ((Scenario × Scenario) × List Bool)) × List Bool) ×
            List Bool) × (List (List Bool) × List (List Bool)) => p) e4 e4 :=
      ComputableInPolyTime.id'
    have hid5 : ComputableInPolyTime
        (fun p : (((((ℕ × List Bool) × ((Scenario × Scenario) × List Bool)) × List Bool) ×
            List Bool) × (List (List Bool) × List (List Bool))) × List FloodedPacket => p)
        e5 e5 :=
      ComputableInPolyTime.id'
    have hqSk : IsOraclePPTOn (Operation := PRHIDOp) e1 encBits
        (fun p => queryStackOracle (skLimit p.1.1) ids) :=
      isOraclePPTOn_queryStackOracle_list
        (hskLim.comp hid1.fst'.fst') (ComputableInPolyTime.const ids)
    have hqEnc : IsOraclePPTOn (Operation := PRHIDOp) e2 encBits
        (fun p => List.take (encLimit p.1.1.1) <$>
          ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
            (PRHIDOp.enc, idChal)) :=
      IsOraclePPTOn.query_take PRHIDOp.enc (ComputableInPolyTime.const idChal)
        (hencLim.comp hid2.fst'.fst'.fst')
    have hKeys0 : IsPPTOn e3 (encPair (encList encBits) (encList encBits))
        (fun p => genUserKeysWithTarget H ids p.1.1.1.1 p.1.1.1.2 p.1.2
          ((if side then p.1.1.2.1.2 else p.1.1.2.1.1).getD h ⟨0, 0, 0, []⟩).recipient U) :=
      ((isPPTOn_genUserKeysWithTarget hH ids U).preprocess
        (hid3.fst'.fst'.fst'.fst'.prod
          (hid3.fst'.fst'.fst'.snd'.prod
            (hid3.fst'.snd'.prod
              (computableInPolyTime_conversationMessage_recipient.comp
                (ComputableInPolyTime.listGetDWithInput
                  (hr1.comp hid3.fst'.fst')
                  (ComputableInPolyTime.const h)
                  (⟨0, 0, 0, []⟩ : ConversationMessage))))))).congr fun _ => by
        dsimp only
        rfl
    have hKeys : IsOraclePPTOn (Operation := PRHIDOp) e3
        (encPair (encList encBits) (encList encBits))
        (fun p => ProbOracleComp.sample
          (genUserKeysWithTarget H ids p.1.1.1.1 p.1.1.1.2 p.1.2
            ((if side then p.1.1.2.1.2 else p.1.1.2.1.1).getD h ⟨0, 0, 0, []⟩).recipient U)) :=
      hKeys0.isOraclePPTOn
    have hPkts : IsOraclePPTOn (Operation := PRHIDOp) e4 (encList encFloodedPacket)
        (fun p => ProbOracleComp.sample
          (encryptScenarioAtStepFuel H E idChal p.1.1.1.1.1 p.2.1
            (unframe p.1.2) (dropFrame p.1.2) q h
            (if side then p.1.1.1.2.1.2 else p.1.1.1.2.1.1))) := by
      have hunf : ComputableInPolyTime
          (fun p : ((((ℕ × List Bool) × ((Scenario × Scenario) × List Bool)) × List Bool) ×
              List Bool) × (List (List Bool) × List (List Bool)) => unframe p.1.2)
          e4 encBits := by
        polytime
      have hdrop : ComputableInPolyTime
          (fun p : ((((ℕ × List Bool) × ((Scenario × Scenario) × List Bool)) × List Bool) ×
              List Bool) × (List (List Bool) × List (List Bool)) => dropFrame p.1.2)
          e4 encBits := by
        polytime
      exact (((isPPTOn_encryptScenarioAtStepFuel hH hE idChal q h).preprocess
        (hid4.fst'.fst'.fst'.fst'.fst'.prod
          (hid4.snd'.fst'.prod (hunf.prod (hdrop.prod
            (hr1.comp hid4.fst'.fst'.fst')))))).congr fun _ => by
        dsimp only; rfl).isOraclePPTOn
    have hGuess : IsOraclePPTOn (Operation := PRHIDOp) e5 encBool
        (fun p => ProbOracleComp.sample (A.guess p.1.1.1.1.1.1 p.1.1.1.1.2.2 (p.1.2, p.2))) :=
      ((hA.guess.preprocess
        (hid5.fst'.fst'.fst'.fst'.fst'.fst'.prod
          (hid5.fst'.fst'.fst'.fst'.snd'.snd'.prod
            (hid5.fst'.snd'.prod hid5.snd')))).congr fun _ => by
        dsimp only).isOraclePPTOn
    exact hqSk.bind_with <| hqEnc.bind_with <| hKeys.bind_with <| hPkts.bind_with hGuess
  have hFalse : IsOraclePPTOn (Operation := PRHIDOp) e1 encBool
      (fun p => do
        let _ ← List.take (encLimit p.1.1) <$>
          ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
            (PRHIDOp.enc, idChal)
        let userKeys ← ProbOracleComp.sample (genUserKeysSim H ids p.1.1 U)
        let packets ← ProbOracleComp.sample
          (encryptScenarioHybridFuel H E idChal p.1.1 userKeys.1 q h
            (if side then p.2.1.2 else p.2.1.1))
        ProbOracleComp.sample (A.guess p.1.1 p.2.2 (userKeys, packets))) := by
    let e2 := encPair e1 encBits
    let e3 := encPair e2 (encPair (encList encBits) (encList encBits))
    let e4 := encPair e3 (encList encFloodedPacket)
    have hid2 : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × ((Scenario × Scenario) × List Bool)) × List Bool => p)
        e2 e2 :=
      ComputableInPolyTime.id'
    have hid3 : ComputableInPolyTime
        (fun p : (((ℕ × List Bool) × ((Scenario × Scenario) × List Bool)) × List Bool) ×
            (List (List Bool) × List (List Bool)) => p) e3 e3 :=
      ComputableInPolyTime.id'
    have hid4 : ComputableInPolyTime
        (fun p : ((((ℕ × List Bool) × ((Scenario × Scenario) × List Bool)) × List Bool) ×
            (List (List Bool) × List (List Bool))) × List FloodedPacket => p) e4 e4 :=
      ComputableInPolyTime.id'
    have hqEnc : IsOraclePPTOn (Operation := PRHIDOp) e1 encBits
        (fun p => List.take (encLimit p.1.1) <$>
          ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
            (PRHIDOp.enc, idChal)) :=
      IsOraclePPTOn.query_take PRHIDOp.enc (ComputableInPolyTime.const idChal)
        (hencLim.comp hid1.fst'.fst')
    have hKeys : IsOraclePPTOn (Operation := PRHIDOp) e2
        (encPair (encList encBits) (encList encBits))
        (fun p => ProbOracleComp.sample (genUserKeysSim H ids p.1.1.1 U)) :=
      ((isPPTOn_genUserKeysSim hH ids U).preprocess hid2.fst'.fst'.fst').isOraclePPTOn
    have hPkts : IsOraclePPTOn (Operation := PRHIDOp) e3 (encList encFloodedPacket)
        (fun p => ProbOracleComp.sample
          (encryptScenarioHybridFuel H E idChal p.1.1.1.1 p.2.1 q h
            (if side then p.1.1.2.1.2 else p.1.1.2.1.1))) :=
      (((isPPTOn_encryptScenarioHybridFuel hH hE idChal q h).preprocess
        (hid3.fst'.fst'.fst'.fst'.prod
          (hid3.snd'.fst'.prod
            (hr1.comp hid3.fst'.fst')))).congr fun _ => by
        dsimp only; rfl).isOraclePPTOn
    have hGuess : IsOraclePPTOn (Operation := PRHIDOp) e4 encBool
        (fun p => ProbOracleComp.sample (A.guess p.1.1.1.1.1 p.1.1.1.2.2 (p.1.2, p.2))) :=
      ((hA.guess.preprocess
        (hid4.fst'.fst'.fst'.fst'.fst'.prod
          (hid4.fst'.fst'.fst'.snd'.snd'.prod
            (hid4.fst'.snd'.prod hid4.snd')))).congr fun _ => by
        dsimp only).isOraclePPTOn
    exact hqEnc.bind_with <| hKeys.bind_with <| hPkts.bind_with hGuess
  rw [PRHIDAdversary.isPPT_iff]
  have hBody : IsOraclePPTOn (Operation := PRHIDOp) e1 encBool
      (fun p =>
        if rmlValidAt U tChal q p.2.1.1 p.2.1.2 then
          if decide (h < (if side then p.2.1.2 else p.2.1.1).length) then do
            let msgH := (if side then p.2.1.2 else p.2.1.1).getD h ⟨0, 0, 0, []⟩
            let skChal ← queryStackOracle (skLimit p.1.1) ids
            let kcEnc ← List.take (encLimit p.1.1) <$>
              ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
                (PRHIDOp.enc, idChal)
            let userKeys ← ProbOracleComp.sample
              (genUserKeysWithTarget H ids p.1.1 p.1.2 skChal msgH.recipient U)
            let packets ← ProbOracleComp.sample
              (encryptScenarioAtStepFuel H E idChal p.1.1 userKeys.1
                (unframe kcEnc) (dropFrame kcEnc) q h (if side then p.2.1.2 else p.2.1.1))
            ProbOracleComp.sample (A.guess p.1.1 p.2.2 (userKeys, packets))
          else do
            let _ ← List.take (encLimit p.1.1) <$>
              ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
                (PRHIDOp.enc, idChal)
            let userKeys ← ProbOracleComp.sample (genUserKeysSim H ids p.1.1 U)
            let packets ← ProbOracleComp.sample
              (encryptScenarioHybridFuel H E idChal p.1.1 userKeys.1 q h
                (if side then p.2.1.2 else p.2.1.1))
            ProbOracleComp.sample (A.guess p.1.1 p.2.2 (userKeys, packets))
        else do
          let _ ← List.take (encLimit p.1.1) <$>
            ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
              (PRHIDOp.enc, idChal)
          return false) :=
    IsOraclePPTOn.cond hCond1 (IsOraclePPTOn.cond hCond2 hTrue hFalse) hNo1
  have hRun : IsOraclePPTOn (Operation := PRHIDOp) e0 encBool
      (fun a =>
        (rmlHybridToPRHIDAdv H E A D tChal tBreak U q h side skLimit encLimit).run a.1 a.2) := by
    refine (hStep1.bind_with
      (second := fun p choice =>
        if rmlValidAt U tChal q choice.1.1 choice.1.2 then
          if decide (h < (if side then choice.1.2 else choice.1.1).length) then do
            let msgH := (if side then choice.1.2 else choice.1.1).getD h ⟨0, 0, 0, []⟩
            let skChal ← queryStackOracle (skLimit p.1) ids
            let kcEnc ← List.take (encLimit p.1) <$>
              ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
                (PRHIDOp.enc, idChal)
            let userKeys ← ProbOracleComp.sample
              (genUserKeysWithTarget H ids p.1 p.2 skChal msgH.recipient U)
            let packets ← ProbOracleComp.sample
              (encryptScenarioAtStepFuel H E idChal p.1 userKeys.1
                (unframe kcEnc) (dropFrame kcEnc) q h (if side then choice.1.2 else choice.1.1))
            ProbOracleComp.sample (A.guess p.1 choice.2 (userKeys, packets))
          else do
            let _ ← List.take (encLimit p.1) <$>
              ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
                (PRHIDOp.enc, idChal)
            let userKeys ← ProbOracleComp.sample (genUserKeysSim H ids p.1 U)
            let packets ← ProbOracleComp.sample
              (encryptScenarioHybridFuel H E idChal p.1 userKeys.1 q h
                (if side then choice.1.2 else choice.1.1))
            ProbOracleComp.sample (A.guess p.1 choice.2 (userKeys, packets))
        else do
          let _ ← List.take (encLimit p.1) <$>
            ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
              (PRHIDOp.enc, idChal)
          return false)
      hBody).congr fun ⟨n, pkChal⟩ State oracle s => ?_
    rw [rmlHybridToPRHIDAdv_run, rmlHybridToPRHIDRun_eq]
  exact hRun.isOraclePPT

/-! ### End-to-End `RM\bar{L}` Privacy Theorem -/

private theorem negligible_finset_sum_range {f : ℕ → ℕ → ℝ≥0} :
    ∀ k : ℕ, (∀ i < k, Negligible (fun n => f i n)) →
      Negligible (fun n => ∑ i ∈ Finset.range k, f i n)
  | 0, _ => by
    simpa only [Finset.range_zero, Finset.sum_empty] using negligible_zero
  | k + 1, hf => by
    have hprev := negligible_finset_sum_range k (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hlast := hf k (Nat.lt_succ_self k)
    have hsum : (fun n => ∑ i ∈ Finset.range (k + 1), f i n) =
        (fun n => (∑ i ∈ Finset.range k, f i n) + f k n) := by
      funext n
      rw [Finset.sum_range_succ]
    rw [hsum]
    exact hprev.add hlast

/-- **Section 6.2 Forward-Secret Receiver-Message Unlinkability (`RM\bar{L}`)**:
assuming the underlying HIBE `H` is `PR-HID-CPA` secure, delegation-invariant, and PPT, and the
symmetric cipher `E` is PPT, FoSAM's implicit-addressing flooding protocol `fosamFloodProto`
satisfies Kuhn's privacy game (`SatisfiesPrivacyNotion`) for `rmlValidAt U tChal q` for every
`tChal < tBreak ≤ totalEpochs D`, user count `U`, and scenario length bound `q`. -/
theorem fosamFloodProto_satisfies_rml
    {H : HIBE} {E : SymCipher} {D tChal tBreak U q : ℕ}
    (hPR : H.IsPRHIDCPA)
    (hDel : H.DelegationInvariant (fun _ => D))
    (hH : H.IsPPT) (hE : E.IsPPT)
    (hlt : tChal < tBreak) (htBreak : tBreak ≤ totalEpochs D) :
    SatisfiesPrivacyNotion encScenario encFloodObservation
      (fun _ => rmlValidAt U tChal q) (fosamFloodProto H E D tChal tBreak U) := by
  rw [satisfiesPrivacyNotion_iff]
  intro A hA
  obtain ⟨skLimit, encLimit, hskPPT, hencPPT, hbound⟩ :=
    advantage_fosamFloodProto_le_sum_prHIDCPA hDel hH A hlt htBreak
  have hSide : ∀ side : Bool,
      Negligible (fun n => ∑ h ∈ Finset.range q,
        Game.advantage
          (ProbComp.eval (prHIDCPAGame H
            (rmlHybridToPRHIDAdv H E A D tChal tBreak U q h side skLimit encLimit) false n))
          (ProbComp.eval (prHIDCPAGame H
            (rmlHybridToPRHIDAdv H E A D tChal tBreak U q h side skLimit encLimit) true n))) := by
    intro side
    refine negligible_finset_sum_range q fun h _ => ?_
    exact (H.isPRHIDCPA_iff.mp hPR) _
      (isPPT_rmlHybridToPRHIDAdv hH hE hA D tChal tBreak U q h side hskPPT hencPPT)
  refine negligible_of_le ((hSide false).add (hSide true)) fun n => ?_
  calc
    Game.guessingAdvantage
        (ProbComp.eval (kuhnPrivacyGame (fun _ => rmlValidAt U tChal q)
          (fosamFloodProto H E D tChal tBreak U) A n))
      ≤ 2 * Game.guessingAdvantage
          (ProbComp.eval (kuhnPrivacyGame (fun _ => rmlValidAt U tChal q)
            (fosamFloodProto H E D tChal tBreak U) A n)) :=
        le_mul_of_one_le_left zero_le (by norm_num)
    _ ≤ _ := hbound n

end Papers.arxiv_2603_12871
