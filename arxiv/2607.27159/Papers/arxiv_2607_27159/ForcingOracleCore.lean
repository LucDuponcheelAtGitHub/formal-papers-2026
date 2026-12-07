module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Pratt, "Breaking the $2^n$ barrier
   for graph $k$-coloring", arXiv:2607.27159, https://arxiv.org/abs/2607.27159. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27159.Forcing
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.RunsWords

import CslibFrontier.Probability.PMF.Bind

/-!
# Streaming Hash-Table Oracle Transducer for the Forcing Lemma (`lem:forcing`, `main.tex:230-254`)

This module defines the hash-table membership oracle `forcingTableOracle H` and the single-pass
streaming oracle multi-tape Turing machine `oraclePairFilterPTM` used to evaluate all
`2 ^ (n - |A|)` membership queries of `Lemma lem:forcing` without scanning `H` on the tape.

## Main results

* `Papers.arxiv_2607_27159.forcingTableOracle`, `Papers.arxiv_2607_27159.forcingOracleKey`:
  hash-table membership oracle and `(k + n)`-bit lookup key `(R, A ∪ S)`.
* `Papers.arxiv_2607_27159.forcingTableOracle_key_eq`: exact equivalence with tuple membership
  in `H`.
* `Papers.arxiv_2607_27159.oraclePairFilterPTM`,
  `Papers.arxiv_2607_27159.computesTidily_oraclePairFilterPTM`: tidy single-pass streaming oracle
  machine issuing one query per key in `2 * inp.length + 2 * keys.length + 3` steps.
-/

public section

namespace Papers.arxiv_2607_27159

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Turing.MultiTapePTM Turing.MultiTapeMachine Cslib Cslib.Probability

/-- Hash-table membership oracle `forcingTableOracle H`: answers membership queries
`key = R_bits ++ T_mask` against `H : ForcingTable` with `[true]` or `[false]`, and increments
the query counter `ℕ` by `1` on each call. -/
noncomputable def forcingTableOracle (H : ForcingTable) :
    Unit × List Bool → StateT ℕ PMF (List Bool)
  | (_, key), count => PMF.pure ([decide (∃ e ∈ H, e.1 ++ e.2 = key)], count + 1)

/-- Canonical `(k + n)`-bit lookup key `(R, A ∪ S)` for `x : ForcingQueryInput k` and
`bs : List Bool` (`S ⊆ V \ A`). -/
def forcingOracleKey (k : ℕ) (x : ForcingQueryInput k) (bs : List Bool) : List Bool :=
  paletteBits k x.R ++ embedMask x.G.n (bitsOfFinset x.A) bs

/-- Unfolding lemma for `forcingOracleKey`. -/
theorem forcingOracleKey_eq (k : ℕ) (x : ForcingQueryInput k) (bs : List Bool) :
    forcingOracleKey k x bs =
      paletteBits k x.R ++ embedMask x.G.n (bitsOfFinset x.A) bs := by
  cases x
  rw [forcingOracleKey]

/-- Exact equivalence between `forcingTableOracle H` lookup on `forcingOracleKey k x bs` and
tuple membership `(paletteBits k x.R, embedMask x.G.n (bitsOfFinset x.A) bs) ∈ H` whenever
every entry of `H` has first component length `k`. -/
theorem forcingTableOracle_key_eq {k : ℕ} {H : ForcingTable}
    (hH : ∀ e ∈ H, e.1.length = k) (x : ForcingQueryInput k) (bs : List Bool) (c : ℕ) :
    forcingTableOracle H ((), forcingOracleKey k x bs) c =
      PMF.pure ([decide ((paletteBits k x.R, embedMask x.G.n (bitsOfFinset x.A) bs) ∈ H)],
        c + 1) := by
  dsimp only [forcingTableOracle, forcingOracleKey]
  refine congrArg (fun b => PMF.pure ([b], c + 1)) (decide_eq_decide.mpr ⟨?_, ?_⟩)
  · rintro ⟨⟨e1, e2⟩, heH, heq⟩
    have hl1 : e1.length = k := hH (e1, e2) heH
    have hl2 : (paletteBits k x.R).length = k := length_paletteBits k x.R
    obtain ⟨h1, h2⟩ := List.append_inj heq (hl1.trans hl2.symm)
    rw [← h1, ← h2]
    exact heH
  · intro hmem
    exact ⟨_, hmem, rfl⟩

/-- Control states for `oraclePairFilterCore`:
* `copyMarker` / `copyBit`: copy `frame (encForcingQueryInput k x)` verbatim to `output`.
* `listMarker` / `listBit`: unframe each key in `encList encBits keys` into channel `()`'s query
  buffer, submit `.query ()`, and emit its single Boolean reply in `emitReply`. -/
inductive OraclePairState where
  | copyMarker
  | copyBit
  | listMarker
  | listBit
  | submit
  | emitReply
  deriving DecidableEq

instance : Finite OraclePairState :=
  Finite.of_injective
    (fun
      | .copyMarker => (0 : Fin 6)
      | .copyBit => 1
      | .listMarker => 2
      | .listBit => 3
      | .submit => 4
      | .emitReply => 5)
    (fun a b h => by cases a <;> cases b <;> simp_all)

/-- Single-pass streaming oracle transducer: copies the framed prefix `frame p` from input to
output, then streams each framed key in `keys` to oracle channel `()`, emitting one Boolean bit per
key to `output` (producing `encPair encP encBits (p, replies)`). -/
def oraclePairFilterCore : MultiTapePTM 0 Bool OraclePairState Unit where
  initial := .copyMarker
  tr state symbol _ answer _ := match state with
    | .copyMarker => match symbol with
      | some true => .step
        { inputTape := 1, workTapes := Fin.elim0, output := some true, state := some .copyBit }
        (fun _ => none) (fun _ => 0)
      | some false => .step
        { inputTape := 1, workTapes := Fin.elim0, output := some false, state := some .listMarker }
        (fun _ => none) (fun _ => 0)
      | none => .step
        { inputTape := 0, workTapes := Fin.elim0, output := none, state := none }
        (fun _ => none) (fun _ => 0)
    | .copyBit => match symbol with
      | some b => .step
        { inputTape := 1, workTapes := Fin.elim0, output := some b, state := some .copyMarker }
        (fun _ => none) (fun _ => 0)
      | none => .step
        { inputTape := 0, workTapes := Fin.elim0, output := none, state := none }
        (fun _ => none) (fun _ => 0)
    | .listMarker => match symbol with
      | some true => .step
        { inputTape := 1, workTapes := Fin.elim0, output := none, state := some .listBit }
        (fun _ => none) (fun _ => 0)
      | some false => .step
        { inputTape := 1, workTapes := Fin.elim0, output := none, state := some .submit }
        (fun _ => none) (fun _ => 0)
      | none => .step
        { inputTape := 0, workTapes := Fin.elim0, output := none, state := none }
        (fun _ => none) (fun _ => 0)
    | .listBit => match symbol with
      | some b => .step
        { inputTape := 1, workTapes := Fin.elim0, output := none, state := some .listMarker }
        (Function.update (fun _ => none) () (some b)) (fun _ => 0)
      | none => .step
        { inputTape := 0, workTapes := Fin.elim0, output := none, state := none }
        (fun _ => none) (fun _ => 0)
    | .submit => .query () .emitReply
    | .emitReply => .step
        { inputTape := 0, workTapes := Fin.elim0, output := some ((answer ()).getD false),
          state := some .listMarker }
        (fun _ => none) (fun _ => 0)

/-- Tidy version of `oraclePairFilterCore` with input head rewind. -/
noncomputable def oraclePairFilterPTM :
    MultiTapePTM 0 Bool (OraclePairState ⊕ Turing.MultiTapeTM.RewindState) Unit :=
  oraclePairFilterCore.seq (ofDeterministic (Turing.MultiTapeTM.rewindInput Bool))

namespace OraclePairFilterCore

private def config (x : List Bool) (state : Option OraclePairState) (idx : ℕ)
    (hidx : idx ≤ x.length) (out : List Bool) (ch : Unit → Channel Bool) :
    Config 0 Bool OraclePairState Unit x where
  tapes :=
    { state := state
      inputPos := ⟨idx + 1, by omega⟩
      workTapes := Fin.elim0
      workTapePos := Fin.elim0
      output := out }
  channels := ch

private theorem inputSymbol_config_append {x pre suf : List Bool} {b : Bool}
    (h : x = pre ++ b :: suf) (state : Option OraclePairState) {idx : ℕ} {hle : idx ≤ x.length}
    (out : List Bool) (ch : Unit → Channel Bool) (hidx : idx = pre.length := by rfl) :
    (config x state idx hle out ch).tapes.inputSymbol = some b := by
  subst hidx
  have hlt : pre.length < x.length := by subst h; simp
  rw [inputSymbolInner pre.length (by simp [config]; omega) hlt]
  cases h
  simp

private theorem step_config_right {x : List Bool} (state state' : Option OraclePairState)
    {idx idx' : ℕ} (hlt : idx < x.length) (hidx' : idx' = idx + 1) (hle' : idx' ≤ x.length)
    (out out' : List Bool) (emit : Option Bool) (hout' : out' = out ++ emit.toList)
    (ch ch' : Unit → Channel Bool)
    (writeBuf : Unit → Option Bool) (moveAns : Unit → SignType)
    (hch' : ((config x state idx hlt.le out ch).step
      { inputTape := 1, workTapes := Fin.elim0, output := emit, state := state' }
      writeBuf moveAns).channels = ch') :
    (config x state idx hlt.le out ch).step
      { inputTape := 1, workTapes := Fin.elim0, output := emit, state := state' }
      writeBuf moveAns =
    config x state' idx' hle' out' ch' := by
  refine Config.ext ?_ hch'
  refine Turing.Cfg.ext_zero_tapes rfl ?_
    (by simp [Config.step, config, Turing.Action.apply, hout'])
  apply Fin.ext
  change (moveInputPos _ .pos).val = idx' + 1
  rw [moveInputPos_pos_of_ne_right _ (by simp only [config]; omega)]
  simp [config, hidx']

private theorem run_copyFrame {OracleState : Type} (x : List Bool)
    (oracle : Unit × List Bool → StateT OracleState PMF (List Bool))
    (rem : List Bool) :
    ∀ (pre suf : List Bool) (h : x = pre ++ frame rem ++ suf)
      (out : List Bool) (ch : Unit → Channel Bool) (s : OracleState),
      ProbOracleComp.runWith oracle
        (oraclePairFilterCore.runOracleConfigFrom (2 * rem.length + 1)
          (config x (some .copyMarker) pre.length (by subst h; simp) out ch)) s =
        PMF.pure
          (config x (some .listMarker) (pre.length + (frame rem).length)
            (by subst h; simp) (out ++ frame rem) ch, s) := by
  induction rem with
  | nil =>
    intro pre suf h out ch s
    have hlt : pre.length < x.length := by subst h; simp
    have hsym : (config x (some .copyMarker) pre.length hlt.le out ch).tapes.inputSymbol =
        some false :=
      inputSymbol_config_append (by simpa [List.append_assoc] using h) (some .copyMarker) out ch
    have hstep := step_config_right (some .copyMarker) (some .listMarker) hlt rfl
      (by subst h; simp) out (out ++ [false]) (some false) rfl ch ch
      (fun _ => none) (fun _ => 0) (funext fun _ => by simp [Config.step, config])
    change ProbOracleComp.runWith oracle
      (oraclePairFilterCore.runOracleConfigFrom (0 + 1)
        (config x (some .copyMarker) pre.length hlt.le out ch)) s = _
    rw [run_interpret_runOracleConfigFrom_succ_step oraclePairFilterCore oracle 0
      (config x (some .copyMarker) pre.length hlt.le out ch) s rfl
      (fun _ => by rw [hsym]; rfl), hstep]
    dsimp only [runOracleConfigFrom, Turing.MultiTapePTM.runConfigFrom,
      MultiTapeMachine.runConfigFrom]
    simp only [ProbOracleComp.runWith_pure]
    rfl
  | cons b rem ih =>
    intro pre suf h out ch s
    have hlt1 : pre.length < x.length := by subst h; simp
    have hsym1 : (config x (some .copyMarker) pre.length hlt1.le out ch).tapes.inputSymbol =
        some true :=
      inputSymbol_config_append (by simpa [frame_cons, List.append_assoc] using h)
        (some .copyMarker) out ch
    have hlt2 : pre.length + 1 < x.length := by subst h; simp
    have hsym2 :
        (config x (some .copyBit) (pre.length + 1) hlt2.le (out ++ [true]) ch).tapes.inputSymbol =
        some b :=
      inputSymbol_config_append
        (show x = (pre ++ [true]) ++ b :: (frame rem ++ suf) by
          simpa [frame_cons, List.append_assoc] using h)
        (some .copyBit) (out ++ [true]) ch (by simp)
    have hstep1 := step_config_right (some .copyMarker) (some .copyBit) hlt1 rfl hlt2.le
      out (out ++ [true]) (some true) rfl ch ch (fun _ => none) (fun _ => 0)
      (funext fun _ => by simp [Config.step, config])
    have hstep2 := step_config_right (some .copyBit) (some .copyMarker) hlt2 (by simp)
      (by subst h; simp : (pre ++ [true, b]).length ≤ x.length)
      (out ++ [true]) (out ++ [true, b]) (some b) (by simp) ch ch
      (fun _ => none) (fun _ => 0) (funext fun _ => by simp [Config.step, config])
    have hlen_split : 2 * (b :: rem).length + 1 = (2 * rem.length + 1) + 1 + 1 := by simp; omega
    have h1 : ProbOracleComp.runWith oracle
        (oraclePairFilterCore.runOracleConfigFrom (2 * (b :: rem).length + 1)
          (config x (some .copyMarker) pre.length (by subst h; simp) out ch)) s =
        ProbOracleComp.runWith oracle
          (oraclePairFilterCore.runOracleConfigFrom (2 * rem.length + 1)
            (config x (some .copyMarker) (pre ++ [true, b]).length
              (by subst h; simp) (out ++ [true, b]) ch)) s := by
      rw [hlen_split]
      change ProbOracleComp.runWith oracle
        (oraclePairFilterCore.runOracleConfigFrom (((2 * rem.length + 1) + 1) + 1)
          (config x (some .copyMarker) pre.length hlt1.le out ch)) s = _
      rw [run_interpret_runOracleConfigFrom_succ_step oraclePairFilterCore oracle
        ((2 * rem.length + 1) + 1)
        (config x (some .copyMarker) pre.length hlt1.le out ch) s rfl
        (fun _ => by rw [hsym1]; rfl), hstep1]
      rw [run_interpret_runOracleConfigFrom_succ_step oraclePairFilterCore oracle
        (2 * rem.length + 1)
        (config x (some .copyBit) (pre.length + 1) hlt2.le (out ++ [true]) ch) s rfl
        (fun _ => by rw [hsym2]; rfl)]
      change ProbOracleComp.runWith oracle
        (oraclePairFilterCore.runOracleConfigFrom (2 * rem.length + 1)
          ((config x (some .copyBit) (pre.length + 1) hlt2.le (out ++ [true]) ch).step
            { inputTape := 1, workTapes := Fin.elim0, output := some b, state := some .copyMarker }
            (fun _ => none) (fun _ => 0))) s = _
      rw [hstep2]
    rw [h1, ih (pre ++ [true, b]) suf (by simpa [frame_cons, List.append_assoc] using h)
      (out ++ [true, b]) ch s]
    congr 1
    refine Prod.ext (Config.ext (Turing.Cfg.ext_zero_tapes rfl ?_ ?_) rfl) rfl
    · apply Fin.ext; simp [config, frame_cons]; omega
    · simp [config, frame_cons, List.append_assoc]

private theorem run_listFrame {OracleState : Type} (x : List Bool)
    (oracle : Unit × List Bool → StateT OracleState PMF (List Bool))
    (key : List Bool) :
    ∀ (pre suf : List Bool) (h : x = pre ++ frame key ++ suf)
      (out : List Bool) (ch : Unit → Channel Bool) (s : OracleState),
      ProbOracleComp.runWith oracle
        (oraclePairFilterCore.runOracleConfigFrom (2 * key.length + 3)
          (config x (some .listMarker) pre.length (by subst h; simp) out ch)) s =
        (oracle ((), (ch ()).queryBuffer ++ key) s).map
          (fun (answer, s') =>
            (config x (some .listMarker) (pre.length + (frame key).length)
              (by subst h; simp) (out ++ [answer.head?.getD false])
              (Function.update ch () ⟨[], answer, 0⟩), s')) := by
  induction key with
  | nil =>
    intro pre suf h out ch s
    have hlt : pre.length < x.length := by subst h; simp
    have hsym : (config x (some .listMarker) pre.length hlt.le out ch).tapes.inputSymbol =
        some false :=
      inputSymbol_config_append (by simpa [List.append_assoc] using h) (some .listMarker) out ch
    have hstep1 := step_config_right (some .listMarker) (some .submit) hlt rfl
      (by subst h; simp) out out none (by simp) ch ch (fun _ => none) (fun _ => 0)
      (funext fun _ => by simp [Config.step, config])
    have hs1 : ProbOracleComp.runWith oracle
        (oraclePairFilterCore.runOracleConfigFrom 3
          (config x (some .listMarker) pre.length (by subst h; simp) out ch)) s =
        ProbOracleComp.runWith oracle
          (oraclePairFilterCore.runOracleConfigFrom 2
            (config x (some .submit) (pre.length + 1) (by subst h; simp) out ch)) s := by
      change ProbOracleComp.runWith oracle
        (oraclePairFilterCore.runOracleConfigFrom (2 + 1)
          (config x (some .listMarker) pre.length hlt.le out ch)) s = _
      rw [run_interpret_runOracleConfigFrom_succ_step oraclePairFilterCore oracle 2
        (config x (some .listMarker) pre.length hlt.le out ch) s rfl
        (fun _ => by rw [hsym]; rfl), hstep1]
    have hq : ProbOracleComp.runWith oracle
        (oraclePairFilterCore.runOracleConfigFrom 2
          (config x (some .submit) (pre.length + 1) (by subst h; simp) out ch)) s =
        (oracle ((), (ch ()).queryBuffer) s).bind (fun (answer, s') =>
          ProbOracleComp.runWith oracle
            (oraclePairFilterCore.runOracleConfigFrom 1
              (config x (some .emitReply) (pre.length + 1) (by subst h; simp) out
                (Function.update ch () ⟨[], answer, 0⟩))) s') := by
      rw [run_interpret_runOracleConfigFrom_succ_query oraclePairFilterCore oracle 1
        (config x (some .submit) (pre.length + 1) (by subst h; simp) out ch) s
        (hstate := rfl) (htr := fun _ => rfl)]
      refine PMF.bind_congr_on_support _ _ _ ?_
      rintro ⟨answer, s'⟩ _
      rfl
    have hemit : ∀ (answer : List Bool) (s' : OracleState),
        ProbOracleComp.runWith oracle
          (oraclePairFilterCore.runOracleConfigFrom 1
            (config x (some .emitReply) (pre.length + 1) (by subst h; simp) out
              (Function.update ch () ⟨[], answer, 0⟩))) s' =
          PMF.pure
            (config x (some .listMarker) (pre.length + (frame ([] : List Bool)).length)
              (by subst h; simp) (out ++ [answer.head?.getD false])
              (Function.update ch () ⟨[], answer, 0⟩), s') := by
      intro answer s'
      rw [run_interpret_runOracleConfigFrom_succ_step oraclePairFilterCore oracle 0
        (config x (some .emitReply) (pre.length + 1) (by subst h; simp) out
          (Function.update ch () ⟨[], answer, 0⟩)) s' rfl
        (fun _ => rfl)]
      have hc : (config x (some .emitReply) (pre.length + 1) (by subst h; simp) out
          (Function.update ch () ⟨[], answer, 0⟩)).step
          { inputTape := 0, workTapes := Fin.elim0,
            output := some (((config x (some .emitReply) (pre.length + 1) (by subst h; simp) out
              (Function.update ch () ⟨[], answer, 0⟩)).answerSymbols ()).getD false),
            state := some .listMarker }
          (fun _ => none) (fun _ => 0) =
          config x (some .listMarker) (pre.length + (frame ([] : List Bool)).length)
            (by subst h; simp) (out ++ [answer.head?.getD false])
            (Function.update ch () ⟨[], answer, 0⟩) := by
        refine Config.ext ?_ (funext fun _ => by simp [Config.step, config])
        refine Turing.Cfg.ext_zero_tapes rfl ?_ ?_
        · apply Fin.ext
          simp only [Config.step, config, Turing.Action.apply, moveInputPos, SignType.coe_zero,
            add_zero, frame_nil, List.length_singleton]
          split_ifs with h_1 <;> simp <;> omega
        · simp [Config.step, config, Turing.Action.apply, Config.answerSymbols,
            Channel.answerSymbol, List.head?_eq_getElem?]
      rw [hc]
      rfl
    change ProbOracleComp.runWith oracle
        (oraclePairFilterCore.runOracleConfigFrom 3
          (config x (some .listMarker) pre.length (by subst h; simp) out ch)) s = _
    rw [hs1, hq]
    dsimp only [PMF.map]
    simp only [List.append_nil]
    refine PMF.bind_congr_on_support _ _ _ ?_
    rintro ⟨answer, s'⟩ _
    simpa using hemit answer s'
  | cons b key ih =>
    intro pre suf h out ch s
    have hlt1 : pre.length < x.length := by subst h; simp
    have hsym1 : (config x (some .listMarker) pre.length hlt1.le out ch).tapes.inputSymbol =
        some true :=
      inputSymbol_config_append (by simpa [frame_cons, List.append_assoc] using h)
        (some .listMarker) out ch
    have hlt2 : pre.length + 1 < x.length := by subst h; simp
    have hsym2 :
        (config x (some .listBit) (pre.length + 1) hlt2.le out ch).tapes.inputSymbol = some b :=
      inputSymbol_config_append
        (show x = (pre ++ [true]) ++ b :: (frame key ++ suf) by
          simpa [frame_cons, List.append_assoc] using h)
        (some .listBit) out ch (by simp)
    have hstep1 := step_config_right (some .listMarker) (some .listBit) hlt1 rfl hlt2.le
      out out none (by simp) ch ch (fun _ => none) (fun _ => 0)
      (funext fun _ => by simp [Config.step, config])
    have hch2 : Function.update ch () ⟨(ch ()).queryBuffer ++ [b], (ch ()).answer,
        (ch ()).answerPos⟩ =
        ((config x (some .listBit) (pre.length + 1) hlt2.le out ch).step
          { inputTape := 1, workTapes := Fin.elim0, output := none, state := some .listMarker }
          (Function.update (fun _ => none) () (some b)) (fun _ => 0)).channels := by
      funext ()
      simp [Config.step, config, Option.toList]
    have hstep2 := step_config_right (some .listBit) (some .listMarker) hlt2 (by simp)
      (by subst h; simp : (pre ++ [true, b]).length ≤ x.length)
      out out none (by simp) ch
      (Function.update ch () ⟨(ch ()).queryBuffer ++ [b], (ch ()).answer, (ch ()).answerPos⟩)
      (Function.update (fun _ => none) () (some b)) (fun _ => 0) hch2.symm
    have hlen_split : 2 * (b :: key).length + 3 = (2 * key.length + 3) + 1 + 1 := by simp; omega
    have h1 : ProbOracleComp.runWith oracle
        (oraclePairFilterCore.runOracleConfigFrom (2 * (b :: key).length + 3)
          (config x (some .listMarker) pre.length (by subst h; simp) out ch)) s =
        ProbOracleComp.runWith oracle
          (oraclePairFilterCore.runOracleConfigFrom (2 * key.length + 3)
            (config x (some .listMarker) (pre ++ [true, b]).length (by subst h; simp) out
              (Function.update ch () ⟨(ch ()).queryBuffer ++ [b], (ch ()).answer,
                (ch ()).answerPos⟩))) s := by
      rw [hlen_split]
      change ProbOracleComp.runWith oracle
        (oraclePairFilterCore.runOracleConfigFrom (((2 * key.length + 3) + 1) + 1)
          (config x (some .listMarker) pre.length hlt1.le out ch)) s = _
      rw [run_interpret_runOracleConfigFrom_succ_step oraclePairFilterCore oracle
        ((2 * key.length + 3) + 1)
        (config x (some .listMarker) pre.length hlt1.le out ch) s rfl
        (fun _ => by rw [hsym1]; rfl), hstep1]
      rw [run_interpret_runOracleConfigFrom_succ_step oraclePairFilterCore oracle
        (2 * key.length + 3)
        (config x (some .listBit) (pre.length + 1) hlt2.le out ch) s rfl
        (fun _ => by rw [hsym2]; rfl)]
      change ProbOracleComp.runWith oracle
        (oraclePairFilterCore.runOracleConfigFrom (2 * key.length + 3)
          ((config x (some .listBit) (pre.length + 1) hlt2.le out ch).step
            { inputTape := 1, workTapes := Fin.elim0, output := none, state := some .listMarker }
            (Function.update (fun _ => none) () (some b)) (fun _ => 0))) s = _
      rw [hstep2]
    rw [h1, ih (pre ++ [true, b]) suf (by simpa [frame_cons, List.append_assoc] using h) out
      (Function.update ch () ⟨(ch ()).queryBuffer ++ [b], (ch ()).answer, (ch ()).answerPos⟩) s]
    simp only [Function.update_self, List.append_assoc, List.singleton_append]
    refine congrArg (PMF.map · (oracle ((), (ch ()).queryBuffer ++ b :: key) s)) ?_
    funext ⟨answer, s'⟩
    refine Prod.ext (Config.ext (Turing.Cfg.ext_zero_tapes rfl ?_ rfl) ?_) rfl
    · apply Fin.ext; simp [config, frame_cons]; omega
    · funext (); simp [config]

/-- Pure `ProbOracleComp` specification for streaming oracle queries over `keys`. -/
noncomputable def queryKeysComp (keys : List (List Bool)) :
    ProbOracleComp (fun _ : Unit × List Bool => List Bool) (List Bool) :=
  match keys with
  | [] => pure []
  | key :: rest => do
    let ans ← ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), key)
    let tail ← queryKeysComp rest
    pure (ans.head?.getD false :: tail)

theorem queryKeysComp_nil :
    queryKeysComp [] = pure [] := by
  rw [queryKeysComp]

theorem queryKeysComp_cons (key : List Bool) (rest : List (List Bool)) :
    queryKeysComp (key :: rest) = (do
      let ans ← ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), key)
      let tail ← queryKeysComp rest
      pure (ans.head?.getD false :: tail)) := by
  rw [queryKeysComp]

private theorem run_listFrames {OracleState : Type} (x : List Bool)
    (oracle : Unit × List Bool → StateT OracleState PMF (List Bool))
    (keys : List (List Bool)) :
    ∀ (pre : List Bool) (h : x = pre ++ encList encBits keys)
      (out : List Bool) (ch : Unit → Channel Bool) (hbuf : (ch ()).queryBuffer = [])
      (s : OracleState),
      let r := ProbOracleComp.runWith oracle
        (oraclePairFilterCore.runOracleConfigFrom
          ((encList encBits keys).length + 2 * keys.length + 1)
          (config x (some .listMarker) pre.length (by subst h; simp) out ch)) s
      r.map (fun (final, s') => (final.tapes, s')) =
        (ProbOracleComp.runWith oracle (queryKeysComp keys) s).map
          (fun (bits, s') =>
            ((config x none x.length le_rfl (out ++ bits) ch).tapes, s')) ∧
      ∀ final ∈ r.support, (final.1.channels ()).queryBuffer = [] := by
  induction keys with
  | nil =>
    intro pre h out ch hbuf s
    have hlen_x : pre.length = x.length := by subst h; simp
    have hsym :
        (config x (some .listMarker) pre.length (by subst h; simp) out ch).tapes.inputSymbol =
        none :=
      inputSymbol_eq_none_of_boundary (Or.inr (by simp [config, hlen_x]))
    have heq_t : ((encList encBits ([] : List (List Bool))).length +
        2 * ([] : List (List Bool)).length + 1) = 0 + 1 := by simp
    have hstep : ((config x (some .listMarker) pre.length (by subst h; simp) out ch).step
        { inputTape := 0, workTapes := Fin.elim0, output := none, state := none }
        (fun _ => none) (fun _ => 0)) =
        config x none x.length le_rfl out ch := by
      refine Config.ext ?_ (funext fun _ => by simp [Config.step, config])
      refine Turing.Cfg.ext_zero_tapes rfl ?_ (by simp [Config.step, config, Turing.Action.apply])
      apply Fin.ext; simp [Config.step, config, Turing.Action.apply, moveInputPos, hlen_x]
    have hrun : ProbOracleComp.runWith oracle
        (oraclePairFilterCore.runOracleConfigFrom
          ((encList encBits ([] : List (List Bool))).length +
            2 * ([] : List (List Bool)).length + 1)
          (config x (some .listMarker) pre.length (by subst h; simp) out ch)) s =
        PMF.pure (config x none x.length le_rfl out ch, s) := by
      rw [heq_t, run_interpret_runOracleConfigFrom_succ_step oraclePairFilterCore oracle 0
        (config x (some .listMarker) pre.length (by subst h; simp) out ch) s rfl
        (fun _ => by rw [hsym]; rfl), hstep]
      rfl
    rw [hrun]
    refine ⟨?_, ?_⟩
    · simp [queryKeysComp, ProbOracleComp.runWith_pure]
    · intro final hfin
      simp only [PMF.mem_support_iff, PMF.pure_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
        imp_false, not_not] at hfin
      rw [hfin]
      exact hbuf
  | cons key keys ih =>
    intro pre h out ch hbuf s
    have h1 : x = pre ++ frame key ++ encList encBits keys := by
      simpa [encList_cons, encBits_apply, List.append_assoc] using h
    have hf := run_listFrame x oracle key pre (encList encBits keys) h1 out ch s
    have hlen_split : (encList encBits (key :: keys)).length + 2 * (key :: keys).length + 1 =
        (2 * key.length + 3) + ((encList encBits keys).length + 2 * keys.length + 1) := by
      rw [encList_cons, encBits_apply, List.length_append, length_frame, List.length_cons]
      omega
    have hrun : ProbOracleComp.runWith oracle
        (oraclePairFilterCore.runOracleConfigFrom
          ((encList encBits (key :: keys)).length + 2 * (key :: keys).length + 1)
          (config x (some .listMarker) pre.length (by subst h; simp) out ch)) s =
        (oracle ((), key) s).bind (fun (answer, s1) =>
          ProbOracleComp.runWith oracle
            (oraclePairFilterCore.runOracleConfigFrom
              ((encList encBits keys).length + 2 * keys.length + 1)
              (config x (some .listMarker) (pre ++ frame key).length
                (by rw [h1]; simp) (out ++ [answer.head?.getD false])
                (Function.update ch () ⟨[], answer, 0⟩))) s1) := by
      rw [hlen_split, runOracleConfigFrom, Turing.MultiTapePTM.runConfigFrom,
        MultiTapeMachine.runConfigFrom_add, ProbOracleComp.runWith_bind]
      dsimp only [runOracleConfigFrom, Turing.MultiTapePTM.runConfigFrom] at hf
      rw [hf, PMF.bind_map, hbuf, List.nil_append]
      refine PMF.bind_congr_on_support _ _ _ ?_
      rintro ⟨answer, s1⟩ _
      simp only [runOracleConfigFrom, Turing.MultiTapePTM.runConfigFrom, List.length_append,
        length_frame]
      rfl
    rw [hrun]
    refine ⟨?_, ?_⟩
    · simp only [queryKeysComp, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, PMF.map_bind]
      refine PMF.bind_congr_on_support _ _ _ ?_
      rintro ⟨answer, s1⟩ _
      have ih_res := (ih (pre ++ frame key) (by simpa [List.append_assoc] using h1)
        (out ++ [answer.head?.getD false]) (Function.update ch () ⟨[], answer, 0⟩)
        (by simp) s1).1
      rw [ih_res]
      dsimp only [PMF.map]
      refine PMF.bind_congr_on_support _ _ _ ?_
      rintro ⟨bits, s2⟩ _
      rw [PMF.pure_bind]
      dsimp only [Function.comp_def]
      congr 1; refine Prod.ext ?_ rfl
      refine Turing.Cfg.ext_zero_tapes rfl rfl (by simp [config, List.append_assoc])
    · intro final hfin
      rw [PMF.mem_support_bind_iff] at hfin
      obtain ⟨⟨answer, s1⟩, _, hfin2⟩ := hfin
      exact (ih (pre ++ frame key) (by simpa [List.append_assoc] using h1)
        (out ++ [answer.head?.getD false]) (Function.update ch () ⟨[], answer, 0⟩)
        (by simp) s1).2 final hfin2

end OraclePairFilterCore

/-- `oraclePairFilterPTM` tidily computes `encPair encP encBits (p, replies)` on
`encPair encP (encList encBits) (p, keys)` in `2 * inp.length + 2 * keys.length + 3` steps. -/
theorem computesTidily_oraclePairFilterPTM {α : Type} (encP : α ↪ List Bool) (a : α)
    (keys : List (List Bool)) :
    let inp := encPair encP (encList encBits) (a, keys)
    Turing.MultiTapePTM.ComputesTidily oraclePairFilterPTM inp
      (2 * inp.length + 2 * keys.length + 3)
      (encPair encP encBits <$> ((a, ·) <$> OraclePairFilterCore.queryKeysComp keys)) := by
  dsimp only
  intro out₀ OracleState oracle s cfg htapes hbuf
  let inp := encPair encP (encList encBits) (a, keys)
  let tCore := inp.length + 2 * keys.length + 1
  let tRew := inp.length + 2
  have hlen_inp : inp.length = (frame (encP a)).length + (encList encBits keys).length := by
    simp [inp, encPair_apply, length_frame]
  have ht_eq : 2 * inp.length + 2 * keys.length + 3 = tCore + tRew := by
    dsimp only [tCore, tRew]; omega
  let cfg0 : Config 0 Bool OraclePairState Unit inp :=
    OraclePairFilterCore.config inp (some .copyMarker) 0 (Nat.zero_le _) out₀ cfg.channels
  have hcfg :
      cfg = Sequential.left (ofDeterministic (Turing.MultiTapeTM.rewindInput Bool)) cfg0 := by
    refine Config.ext ?_ rfl
    rw [htapes]
    exact Turing.Cfg.ext_zero_tapes rfl rfl rfl
  have hcore_spec :
      let rCore :=
        ProbOracleComp.runWith oracle (oraclePairFilterCore.runOracleConfigFrom tCore cfg0) s
      rCore.map (fun (final, s') => (final.tapes, s')) =
        (ProbOracleComp.runWith oracle (OraclePairFilterCore.queryKeysComp keys) s).map
          (fun (bits, s') =>
            ((OraclePairFilterCore.config inp none inp.length le_rfl
              (out₀ ++ frame (encP a) ++ bits) cfg.channels).tapes, s')) ∧
      ∀ final ∈ rCore.support, (final.1.channels ()).queryBuffer = [] := by
    have htcore_eq : tCore = (2 * (encP a).length + 1) +
        ((encList encBits keys).length + 2 * keys.length + 1) := by
      dsimp only [tCore]; rw [hlen_inp, length_frame]; omega
    have hcopy := OraclePairFilterCore.run_copyFrame inp oracle (encP a) [] (encList encBits keys)
      (by simp [inp, encPair_apply]) out₀ cfg.channels s
    dsimp only [runOracleConfigFrom, Turing.MultiTapePTM.runConfigFrom] at hcopy
    simp only [List.length_nil, Nat.zero_add] at hcopy
    have hrun_core :
        ProbOracleComp.runWith oracle (oraclePairFilterCore.runOracleConfigFrom tCore cfg0) s =
        ProbOracleComp.runWith oracle
          (oraclePairFilterCore.runOracleConfigFrom
            ((encList encBits keys).length + 2 * keys.length + 1)
            (OraclePairFilterCore.config inp (some .listMarker) (frame (encP a)).length
              (by simp [inp, encPair_apply]) (out₀ ++ frame (encP a)) cfg.channels)) s := by
      rw [htcore_eq, runOracleConfigFrom, Turing.MultiTapePTM.runConfigFrom,
        MultiTapeMachine.runConfigFrom_add, ProbOracleComp.runWith_bind, hcopy, PMF.pure_bind]
      rfl
    rw [hrun_core]
    simpa [List.append_assoc] using OraclePairFilterCore.run_listFrames inp oracle keys
      (frame (encP a)) (by simp [inp, encPair_apply]) (out₀ ++ frame (encP a)) cfg.channels
      (hbuf ()) s
  have hhalt1 : ∀ result ∈ (ProbOracleComp.runWith oracle
      (oraclePairFilterCore.runOracleConfigFrom tCore cfg0) s).support,
      result.1.tapes.state = none := by
    intro result hres
    have hmem : (result.1.tapes, result.2) ∈
        ((ProbOracleComp.runWith oracle (oraclePairFilterCore.runOracleConfigFrom tCore cfg0) s).map
          (fun (final, s') => (final.tapes, s'))).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨result, hres, rfl⟩
    rw [hcore_spec.1] at hmem
    obtain ⟨⟨bits, s'⟩, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
    exact congrArg Turing.Cfg.state (Prod.mk.inj heq).1 |>.symm
  have hrew (tapes : Turing.Cfg 0 Bool OraclePairState inp) (bits : List Bool)
      (htp : tapes = (OraclePairFilterCore.config inp none inp.length le_rfl
        (out₀ ++ frame (encP a) ++ bits) cfg.channels).tapes) :
      (Turing.MultiTapeTM.rewindInput Bool).runFrom
        (Sequential.start (ofDeterministic (Turing.MultiTapeTM.rewindInput Bool) :
          MultiTapePTM 0 Bool Turing.MultiTapeTM.RewindState Unit)
          ⟨tapes, cfg.channels⟩).tapes tRew =
        wordsCfg inp none (fun _ => []) (out₀ ++ encPair encP encBits (a, bits)) := by
    subst htp
    have htime : tRew = (⟨inp.length + 1, by omega⟩ : Fin (inp.length + 2)).val - 1 + 2 := by
      dsimp only [tRew, Fin.val_mk]; omega
    rw [htime]
    refine (Turing.MultiTapeTM.runFrom_rewindInput ⟨inp.length + 1, by omega⟩ Fin.elim0 Fin.elim0
      (out₀ ++ frame (encP a) ++ bits)).trans ?_
    refine Turing.Cfg.ext_zero_tapes rfl rfl ?_
    simp [encPair_apply, encBits_apply, List.append_assoc]
  have hhalt2 : ∀ result ∈ (ProbOracleComp.runWith oracle
      (oraclePairFilterCore.runOracleConfigFrom tCore cfg0) s).support,
      ∀ final ∈ (ProbOracleComp.runWith oracle
        ((ofDeterministic (Turing.MultiTapeTM.rewindInput Bool)).runOracleConfigFrom tRew
          (Sequential.start (ofDeterministic (Turing.MultiTapeTM.rewindInput Bool)) result.1))
        result.2).support,
        final.1.tapes.state = none := by
    intro result hres ⟨finalCfg, finalState⟩ hfin
    have hmem : (result.1.tapes, result.2) ∈
        ((ProbOracleComp.runWith oracle (oraclePairFilterCore.runOracleConfigFrom tCore cfg0) s).map
          (fun (final, s') => (final.tapes, s'))).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨result, hres, rfl⟩
    rw [hcore_spec.1] at hmem
    obtain ⟨⟨bits, s1⟩, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
    have htp := (Prod.mk.inj heq).1.symm
    rw [run_interpret_runOracleConfigFrom_ofDeterministic] at hfin
    simp only [PMF.mem_support_iff, PMF.pure_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not, Prod.mk.injEq] at hfin
    obtain ⟨rfl, _⟩ := hfin
    change ((Turing.MultiTapeTM.rewindInput Bool).runFrom
      (Sequential.start (ofDeterministic (Turing.MultiTapeTM.rewindInput Bool) :
        MultiTapePTM 0 Bool Turing.MultiTapeTM.RewindState Unit) result.1).tapes tRew).state = none
    have htp_rw :
        (Sequential.start (ofDeterministic (Turing.MultiTapeTM.rewindInput Bool) :
          MultiTapePTM 0 Bool Turing.MultiTapeTM.RewindState Unit) result.1).tapes =
        (Sequential.start (ofDeterministic (Turing.MultiTapeTM.rewindInput Bool) :
          MultiTapePTM 0 Bool Turing.MultiTapeTM.RewindState Unit)
          ⟨result.1.tapes, cfg.channels⟩).tapes := rfl
    rw [htp_rw, hrew result.1.tapes bits htp]
    rfl
  dsimp only [oraclePairFilterPTM]
  rw [ht_eq, hcfg,
    run_interpret_runOracleConfigFrom_seq oraclePairFilterCore
      (ofDeterministic (Turing.MultiTapeTM.rewindInput Bool))
      oracle cfg0 tCore tRew s hhalt1 hhalt2]
  constructor
  · simp only [PMF.map_bind, run_interpret_runOracleConfigFrom_ofDeterministic, PMF.pure_map,
      Sequential.right]
    have hstep_bind :
        ((ProbOracleComp.runWith oracle (oraclePairFilterCore.runOracleConfigFrom tCore cfg0) s).map
          (fun (final, s') => (final.tapes, s'))).bind (fun (tp, s1) =>
            PMF.pure
              (Cfg.mapState (Option.map (Sum.inr (α := OraclePairState)))
                ((Turing.MultiTapeTM.rewindInput Bool).runFrom
                  (Sequential.start (ofDeterministic (Turing.MultiTapeTM.rewindInput Bool) :
                    MultiTapePTM 0 Bool Turing.MultiTapeTM.RewindState Unit)
                    ⟨tp, cfg.channels⟩).tapes tRew), s1)) =
        (ProbOracleComp.runWith oracle (oraclePairFilterCore.runOracleConfigFrom tCore cfg0) s).bind
          (fun a_1 =>
            PMF.pure
              (Cfg.mapState (Option.map (Sum.inr (α := OraclePairState)))
                ((Turing.MultiTapeTM.rewindInput Bool).runFrom
                  (Sequential.start (ofDeterministic (Turing.MultiTapeTM.rewindInput Bool))
                    a_1.1).tapes tRew), a_1.2)) := by
      rw [PMF.bind_map]
      rfl
    rw [← hstep_bind, hcore_spec.1, PMF.bind_map, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_map]
    dsimp only [PMF.map]
    simp only [PMF.bind_bind, Function.comp_def, PMF.pure_bind]
    refine PMF.bind_congr_on_support _ _ _ ?_
    rintro ⟨bits, s'⟩ _
    dsimp only [Prod.map]
    rw [hrew _ bits rfl]
    simp only [Turing.Cfg.mapState, wordsCfg, Option.map_none]
    congr 2
  · intro ⟨finalCfg, finalState⟩ hfin ⟨⟩
    rw [PMF.mem_support_bind_iff] at hfin
    obtain ⟨result, hres, hfin2⟩ := hfin
    rw [PMF.mem_support_map_iff] at hfin2
    obtain ⟨⟨fin0, finS⟩, hfin0, hfin_eq⟩ := hfin2
    rw [run_interpret_runOracleConfigFrom_ofDeterministic] at hfin0
    simp only [PMF.mem_support_iff, PMF.pure_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not, Prod.mk.injEq] at hfin0
    obtain ⟨rfl, _⟩ := hfin0
    have hbuf_res : (result.1.channels ()).queryBuffer = [] := hcore_spec.2 result hres
    cases hfin_eq
    simpa [Sequential.right, Sequential.start] using hbuf_res

end Papers.arxiv_2607_27159
