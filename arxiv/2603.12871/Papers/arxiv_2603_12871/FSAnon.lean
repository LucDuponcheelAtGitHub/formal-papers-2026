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

public import Papers.arxiv_2603_12871.Ratchet
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PPT

/-!
# Forward-Secret Anonymity (`FS-ANON`) Security Proof (Section 6.2)

This module formalizes the complete hybrid security proof of FoSAM's receiver-message
unlinkability / key-privacy (`FS-ANON`) from Section 6.2 of
*FoSAM: Forward Secret Messaging in Ad-Hoc Networks* (`arXiv:2603.12871v1`, `main.tex:750–825`).

## Main definitions

* `Papers.arxiv_2603_12871.fsAnonGame0`, `fsAnonGame0At`: Game 0 (`game:0`, `main.tex:750–752`),
  the original `FS-ANON` game for `fosamKePKE`.
* `Papers.arxiv_2603_12871.fsAnonGame1`, `fsAnonGame1At`: Game 1 (`game:1`, `main.tex:754–762`),
  replacing `(K, C) ← HIBE.Enc(pk_b, id)` with `(K, C) ←^R K^FS × C^FS` via `H.sampleKC`.
* `Papers.arxiv_2603_12871.fsAnonToPRHIDAdv`, `fsAnonToPRHIDAdvAt`: the uniform strict oracle-PPT
  `PR-HID-CPA` reduction adversaries (`main.tex:784–816`), flipping a random challenge slot
  `b ←^R {0, 1}` so that real `PR-HID-CPA` reproduces Game 0 identically and random `PR-HID-CPA`
  reproduces Game 1 identically.

## Main results

* `Papers.arxiv_2603_12871.lemma_1_guessingAdvantage_eq_zero` and `lemma_1_negligible`:
  **Lemma 1** (`lemma:1`, `main.tex:764–771`) — every adversary's winning advantage in Game 1
  is identically `0`, hence negligible.
* `Papers.arxiv_2603_12871.isPPT_fsAnonToPRHIDAdv`, `isPPT_fsAnonToPRHIDAdvAt`: the reduction
  adversaries are uniform strict oracle PPT (`PRHIDAdversary.IsPPT`).
* `Papers.arxiv_2603_12871.eval_prHIDCPAGame_fsAnonToPRHIDAdv`: exact distribution equalities
  relating the `PR-HID-CPA` worlds (`bit = false` / `bit = true`) to Game 0 and Game 1.
* `Papers.arxiv_2603_12871.lemma_0_1_indistinguishable`, `lemma_0_1_at_indistinguishable`:
  **Lemma 2** (`lemma:0-1`, `main.tex:773–817`) — no PPT adversary can distinguish Game 0 and
  Game 1 when the HIBE is `PR-HID-CPA` secure.
* `Papers.arxiv_2603_12871.theorem_1_fosam_isFSAnon`: **Theorem 1** (`main.tex:819–825`) —
  given a `PR-HID-CPA` secure HIBE, FoSAM's asymmetric ratchet is `FS-ANON` secret (for any
  depth schedule `depth` with `∀ n, 1 ≤ depth n`).
* `Papers.arxiv_2603_12871.theorem_fosam_isFSAnonAt`: multi-epoch generalization for every
  polynomial-time depth schedule `depth` and epochs `tChal < tBreak ≤ totalEpochs (depth n)`
  (`main.tex:356, 815`).
-/

public section

namespace Papers.arxiv_2603_12871

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Game 0 and Game 1 (`main.tex:750–762`) -/

/-- **Game 0** at challenge epoch `tChal` and break-in epoch `tBreak`: the original `FS-ANON`
game (`game:0`, `main.tex:750–752`) instantiated on `fosamKePKE H E depth`. -/
noncomputable def fsAnonGame0At (H : HIBE) (E : SymCipher) (depth : ℕ → ℕ)
    (tChal tBreak : ℕ) (A : FSAnonAdversary) (n : ℕ) : ProbComp Bool :=
  (fosamKePKE H E depth).fsAnonGameAt tChal tBreak A n

/-- Literal **Game 0** (`game:0`, `main.tex:750–752`): challenge at epoch `0`, one key update. -/
noncomputable def fsAnonGame0 (H : HIBE) (E : SymCipher) (depth : ℕ → ℕ)
    (A : FSAnonAdversary) (n : ℕ) : ProbComp Bool :=
  fsAnonGame0At H E depth 0 1 A n

/-- Modified single-sided trial of **Game 1** (`game:1`, `main.tex:754–762`): instead of
encapsulating via `HIBE.Enc(pk_b, t)`, draw `(K, C) ← H.sampleKC n` independently of both
public keys, compute `C' ← E.encrypt n (E.kdf n K) m`, and pass `((C, C'), sk'₀, sk'₁)` to
`A.guess`. -/
def fsAnonTrial1At (H : HIBE) (E : SymCipher) (depth : ℕ → ℕ)
    (tBreak : ℕ) (A : FSAnonAdversary) (n : ℕ) : ProbComp Bool := do
  let keys₀ ← (fosamKePKE H E depth).keyGen n
  let keys₁ ← (fosamKePKE H E depth).keyGen n
  let choice ← A.choose n keys₀.1 keys₁.1
  let kc ← H.sampleKC n
  let c' ← E.encrypt n (E.kdf n kc.1) choice.1
  let c := encPair encBits encBits (kc.2, c')
  let sk'₀ ← (fosamKePKE H E depth).updateIter n tBreak keys₀.2
  let sk'₁ ← (fosamKePKE H E depth).updateIter n tBreak keys₁.2
  A.guess n choice.2 c sk'₀ sk'₁

/-- **Game 1** at break-in epoch `tBreak` (`game:1`, `main.tex:754–762`): sample `b ←^R Bool`,
run `fsAnonTrial1At` (which is independent of `b`), and check `b' == b`. -/
noncomputable def fsAnonGame1At (H : HIBE) (E : SymCipher) (depth : ℕ → ℕ)
    (tBreak : ℕ) (A : FSAnonAdversary) (n : ℕ) : ProbComp Bool :=
  Experiment.guessBit (fun _ => fsAnonTrial1At H E depth tBreak A n)

/-- Literal **Game 1** (`game:1`, `main.tex:754–762`): break-in after one key update (`t = 1`). -/
noncomputable def fsAnonGame1 (H : HIBE) (E : SymCipher) (depth : ℕ → ℕ)
    (A : FSAnonAdversary) (n : ℕ) : ProbComp Bool :=
  fsAnonGame1At H E depth 1 A n

/-! ### Lemma 1 (`lemma:1`, `main.tex:764–771`) -/

/-- In Game 1, the adversary's view is independent of the hidden bit `b`, so the win indicator
is distributed as a fair coin (`PMF.uniformOfFintype Bool`). -/
theorem eval_fsAnonGame1At (H : HIBE) (E : SymCipher) (depth : ℕ → ℕ)
    (tBreak : ℕ) (A : FSAnonAdversary) (n : ℕ) :
    ProbComp.eval (fsAnonGame1At H E depth tBreak A n) = PMF.uniformOfFintype Bool := by
  rw [fsAnonGame1At, Experiment.eval_guessBit (fun _ => fsAnonTrial1At H E depth tBreak A n)]
  exact Game.uniform_bool_bind_map_beq_const _

/-- In Game 1, every adversary succeeds with probability exactly `1 / 2`. -/
theorem succProbability_fsAnonGame1At (H : HIBE) (E : SymCipher) (depth : ℕ → ℕ)
    (tBreak : ℕ) (A : FSAnonAdversary) (n : ℕ) :
    Game.succProbability (ProbComp.eval (fsAnonGame1At H E depth tBreak A n)) = 1 / 2 := by
  rw [eval_fsAnonGame1At H E depth tBreak A n]
  apply NNReal.coe_injective
  simp [Game.succProbability, PMF.uniformOfFintype_apply, ENNReal.toNNReal_ofNat]

/-- **Lemma 1 (generalized epochs)**: every adversary's guessing advantage in `fsAnonGame1At`
is identically `0`. -/
theorem lemma_1_at_guessingAdvantage_eq_zero (H : HIBE) (E : SymCipher) (depth : ℕ → ℕ)
    (tBreak : ℕ) (A : FSAnonAdversary) (n : ℕ) :
    Game.guessingAdvantage (ProbComp.eval (fsAnonGame1At H E depth tBreak A n)) = 0 := by
  apply NNReal.coe_injective
  rw [Game.coe_guessingAdvantage, succProbability_fsAnonGame1At H E depth tBreak A n]
  norm_num

/-- **Lemma 1** (`lemma:1`, `main.tex:764–771`): the winning advantage of any adversary `A` in
Game 1 is identically `0`. -/
theorem lemma_1_guessingAdvantage_eq_zero (H : HIBE) (E : SymCipher) (depth : ℕ → ℕ)
    (A : FSAnonAdversary) (n : ℕ) :
    Game.guessingAdvantage (ProbComp.eval (fsAnonGame1 H E depth A n)) = 0 :=
  lemma_1_at_guessingAdvantage_eq_zero H E depth 1 A n

/-- **Lemma 1 (negligibility form)** (`lemma:1`, `main.tex:764–771`): the winning advantage of
any adversary `A` in Game 1 is negligible. -/
theorem lemma_1_negligible (H : HIBE) (E : SymCipher) (depth : ℕ → ℕ) (A : FSAnonAdversary) :
    Negligible (fun n => Game.guessingAdvantage (ProbComp.eval (fsAnonGame1 H E depth A n))) := by
  have hzero : (fun n => Game.guessingAdvantage (ProbComp.eval (fsAnonGame1 H E depth A n))) =
      fun _ => 0 :=
    funext fun n => lemma_1_guessingAdvantage_eq_zero H E depth A n
  rw [hzero]
  exact negligible_zero

/-! ### Oracle-PPT Reduction Adversary for Lemma 2 (`lemma:0-1`, `main.tex:773–817`) -/

/-- Query `PRHIDOp.uskGen` for every identity in `ids` (reading up to `limit` bits per reply)
and pack the resulting key pairs into an `encKeyStack` bitstring. -/
def queryStackOracle (limit : ℕ) : List EpochId → WordOracleComp PRHIDOp (List Bool)
  | [] => pure []
  | eid :: rest => do
    let keyEnc ← List.take limit <$>
      ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
        (PRHIDOp.uskGen, eid)
    let restEnc ← queryStackOracle limit rest
    return frame keyEnc ++ restEnc

@[simp] theorem queryStackOracle_nil (limit : ℕ) :
    queryStackOracle limit [] = pure [] := by rfl

theorem queryStackOracle_cons (limit : ℕ) (eid : EpochId) (rest : List EpochId) :
    queryStackOracle limit (eid :: rest) = do
      let keyEnc ← List.take limit <$>
        ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
          (PRHIDOp.uskGen, eid)
      let restEnc ← queryStackOracle limit rest
      return frame keyEnc ++ restEnc := by rfl

/-- Body of the `PR-HID-CPA` reduction adversary `A'` (`main.tex:784–816`):
flips `b ←^R Bool` to place the challenge key in slot `b`, queries `USKGen` on `ids` to build
`sk'_b`, generates the other key pair and its stack locally via `H.keyGen` and `skGenStack`,
runs `A.choose`, queries `Enc(idChal)` to receive `(K*, C*)`, encrypts `m` via `E`, runs
`A.guess`, and outputs `b' == b`. -/
noncomputable def fsAnonToPRHIDRun (H : HIBE) (E : SymCipher) (A : FSAnonAdversary)
    (idChal : EpochId) (ids : List EpochId)
    (skLimit encLimit : ℕ → ℕ) (n : ℕ) (pkChal : List Bool) :
    WordOracleComp PRHIDOp Bool := do
  let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let skChal ← queryStackOracle (skLimit n) ids
  let otherKeys ← ProbOracleComp.sample (H.keyGen n)
  let otherStack ← ProbOracleComp.sample (skGenStack H n otherKeys.2 ids)
  let pkOther := otherKeys.1
  let skOther := encKeyStack otherStack
  let pk₀ := if b then pkOther else pkChal
  let pk₁ := if b then pkChal else pkOther
  let sk'₀ := if b then skOther else skChal
  let sk'₁ := if b then skChal else skOther
  let choice ← ProbOracleComp.sample (A.choose n pk₀ pk₁)
  let kcEnc ← List.take (encLimit n) <$>
    ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
      (PRHIDOp.enc, idChal)
  let cDem ← ProbOracleComp.sample (E.encrypt n (E.kdf n (unframe kcEnc)) choice.1)
  let c := encPair encBits encBits (dropFrame kcEnc, cDem)
  let guess ← ProbOracleComp.sample (A.guess n choice.2 c sk'₀ sk'₁)
  return (guess == b)

/-- The `PR-HID-CPA` reduction adversary constructed from an `FS-ANON` adversary `A`
(`main.tex:784–816`). -/
noncomputable def fsAnonToPRHIDAdv (H : HIBE) (E : SymCipher) (A : FSAnonAdversary)
    (idChal : EpochId) (ids : List EpochId)
    (skLimit encLimit : ℕ → ℕ) : PRHIDAdversary where
  run := fsAnonToPRHIDRun H E A idChal ids skLimit encLimit

/-- Body of the `PR-HID-CPA` reduction adversary for `n`-dependent epoch schedule
`(idChal n, ids n)`. -/
noncomputable def fsAnonToPRHIDRunAt (H : HIBE) (E : SymCipher) (A : FSAnonAdversary)
    (idChal : ℕ → EpochId) (ids : ℕ → List EpochId)
    (skLimit encLimit : ℕ → ℕ) (n : ℕ) (pkChal : List Bool) :
    WordOracleComp PRHIDOp Bool :=
  fsAnonToPRHIDRun H E A (idChal n) (ids n) skLimit encLimit n pkChal

/-- The `PR-HID-CPA` reduction adversary for `n`-dependent epoch schedule `(idChal, ids)`. -/
noncomputable def fsAnonToPRHIDAdvAt (H : HIBE) (E : SymCipher) (A : FSAnonAdversary)
    (idChal : ℕ → EpochId) (ids : ℕ → List EpochId)
    (skLimit encLimit : ℕ → ℕ) : PRHIDAdversary where
  run := fsAnonToPRHIDRunAt H E A idChal ids skLimit encLimit

theorem queryStackOracle_eq_mapM (limit : ℕ) (ids : List EpochId) :
    queryStackOracle limit ids =
      encList encBits <$> ids.mapM fun eid => List.take limit <$>
        ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
          (PRHIDOp.uskGen, eid) := by
  induction ids with
  | nil => simp [queryStackOracle]
  | cons eid rest ih =>
    simp only [queryStackOracle, List.mapM_cons, ih, map_eq_bind_pure_comp, bind_assoc,
      pure_bind, Function.comp_def, encList_cons, encBits_apply]

/-- Querying `queryStackOracle` over an efficiently computed list of epoch identities is uniform
strict oracle PPT. -/
theorem isOraclePPTOn_queryStackOracle_list {α : Type} {input : α ↪ List Bool}
    {limit : α → ℕ} {ids : α → List EpochId}
    (hlimit : ComputableInPolyTime limit input encUnary)
    (hids : ComputableInPolyTime ids input (encList encBits)) :
    IsOraclePPTOn (Operation := PRHIDOp) input encBits
      (fun a => queryStackOracle (limit a) (ids a)) := by
  have hmapM := IsOraclePPTOn.mapM_query_take (Operation := PRHIDOp) PRHIDOp.uskGen hids hlimit
  have henc : ComputableInPolyTime (encList encBits) (encList encBits) encBits :=
    ComputableInPolyTime.id'.encoding_comp
  exact (hmapM.map henc).congr fun a State oracle s => by
    rw [queryStackOracle_eq_mapM]

/-! ### Uniform Strict Oracle-PPT Proof for `fsAnonToPRHIDAdv` -/

private theorem isPPTOn_skGenStack {H : HIBE} (hH : H.IsPPT) (ids : List EpochId) :
    IsPPTOn (encPair encUnary encBits) encBits
      (fun p : ℕ × List Bool => encKeyStack <$> skGenStack H p.1 p.2 ids) := by
  induction ids with
  | nil =>
    have hconst : ComputableInPolyTime (fun _ : ℕ × List Bool => ([] : List Bool))
        (encPair encUnary encBits) encBits := ComputableInPolyTime.const []
    exact hconst.isPPTOn.congr fun p => by
      simp [skGenStack_nil]
  | cons eid rest ih =>
    have hskGen := hH.skGen
    have hhead : IsPPTOn (encPair encUnary encBits) (encPair encBits encBits)
        (fun p : ℕ × List Bool => H.skGen p.1 p.2 eid) := by
      have hprep : ComputableInPolyTime
          (fun p : ℕ × List Bool => (p.1, p.2, eid))
          (encPair encUnary encBits) (encPair encUnary (encPair encBits encBits)) := by
        polytime
      exact hskGen.preprocess hprep
    have hcomb : IsPPTOn (encPair encUnary encBits)
        (encPair (encPair encBits encBits) encBits)
        (fun p : ℕ × List Bool => do
          let key ← H.skGen p.1 p.2 eid
          let restEnc ← encKeyStack <$> skGenStack H p.1 p.2 rest
          return (key, restEnc)) := by
      ppt
    have hpost : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × List Bool =>
          encPair (encPair encBits encBits) encBits q)
        (encPair (encPair encBits encBits) encBits) encBits :=
      ComputableInPolyTime.id'.encoding_comp
    refine (hcomb.map hpost).congr fun p => ?_
    simp only [skGenStack_cons, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def, encKeyStack_cons,
      encPair_apply, encBits_apply]

private theorem isOraclePPTOn_queryStackOracle {α : Type} {input : α ↪ List Bool}
    {limit : α → ℕ} (hlimit : ComputableInPolyTime limit input encUnary)
    (ids : List EpochId) :
    IsOraclePPTOn (Operation := PRHIDOp) input encBits
      (fun a => queryStackOracle (limit a) ids) := by
  induction ids with
  | nil =>
    exact (ComputableInPolyTime.const ([] : List Bool)).isOraclePPTOn
  | cons eid rest ih =>
    have hq : IsOraclePPTOn (Operation := PRHIDOp) input encBits
        (fun a => List.take (limit a) <$>
          ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
            (PRHIDOp.uskGen, eid)) :=
      IsOraclePPTOn.query_take PRHIDOp.uskGen (ComputableInPolyTime.const eid) hlimit
    have hrest : IsOraclePPTOn (Operation := PRHIDOp) (encPair input encBits) encBits
        (fun p => queryStackOracle (limit p.1) rest) :=
      ih.preprocess (ComputableInPolyTime.fst input encBits)
    have hstep1 : IsOraclePPTOn (Operation := PRHIDOp) input (encPair encBits encBits)
        (fun a => do
          let keyEnc ← List.take (limit a) <$>
            ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
              (PRHIDOp.uskGen, eid)
          let restEnc ← queryStackOracle (limit a) rest
          return (keyEnc, restEnc)) := by
      refine hq.bind_with ?_
      have hpair := hrest.pair' (ComputableInPolyTime.snd input encBits)
      exact hpair.congr fun p State oracle s => by
        simp only [map_eq_bind_pure_comp, Function.comp_def]
    have hpost : ComputableInPolyTime
        (fun p : List Bool × List Bool => frame p.1 ++ p.2)
        (encPair encBits encBits) encBits := by
      have hid : ComputableInPolyTime
          (fun p : List Bool × List Bool => encPair encBits encBits p)
          (encPair encBits encBits) encBits :=
        ComputableInPolyTime.id'.encoding_comp
      simpa only [encPair_apply, encBits_apply] using hid
    refine (hstep1.map hpost).congr fun a State oracle s => ?_
    simp only [queryStackOracle, map_bind, map_pure]

/-- `fsAnonToPRHIDAdv` is uniform strict oracle PPT (`PRHIDAdversary.IsPPT`) whenever `H`, `E`,
`A` are PPT and `skLimit`, `encLimit` are unary polynomial-time computable. -/
theorem isPPT_fsAnonToPRHIDAdv {H : HIBE} {E : SymCipher} {A : FSAnonAdversary}
    {idChal : EpochId} {ids : List EpochId} {skLimit encLimit : ℕ → ℕ}
    (hH : H.IsPPT) (hE : E.IsPPT) (hA : A.IsPPT)
    (hskLim : ComputableInPolyTime skLimit encUnary encUnary)
    (hencLim : ComputableInPolyTime encLimit encUnary encUnary) :
    (fsAnonToPRHIDAdv H E A idChal ids skLimit encLimit).IsPPT := by
  -- Assemble the pipeline step by step using `IsOraclePPTOn.bind_with` and `IsPPTOn.isOraclePPTOn`.
  have hEncIn := encPair encUnary encBits
  -- Step 1: sample `b ← uniform Bool`.
  have hUnifBool : IsPPTOn (encPair encUnary encBits) encBool
      (fun _ : ℕ × List Bool => ProbComp.uniform Bool) := by
    have h0 : IsPPTOn encUnit encBool (fun _ : Unit => ProbComp.uniform Bool) := by
      ppt
    exact h0.preprocess (ComputableInPolyTime.const ())
  have hStep1 : IsOraclePPTOn (Operation := PRHIDOp) (encPair encUnary encBits) encBool
      (fun _ => ProbOracleComp.sample (ProbComp.uniform Bool)) :=
    hUnifBool.isOraclePPTOn
  -- Step 2: query `skChal ← queryStackOracle (skLimit n) ids`.
  have hStep2 : IsOraclePPTOn (Operation := PRHIDOp)
      (encPair (encPair encUnary encBits) encBool) encBits
      (fun p => queryStackOracle (skLimit p.1.1) ids) :=
    isOraclePPTOn_queryStackOracle (hskLim.comp (by polytime)) ids
  -- Step 3: sample `otherKeys ← H.keyGen n`.
  have hStep3 : IsOraclePPTOn (Operation := PRHIDOp)
      (encPair (encPair (encPair encUnary encBits) encBool) encBits)
      (encPair encBits encBits)
      (fun p => ProbOracleComp.sample (H.keyGen p.1.1.1)) :=
    (hH.keyGen.preprocess (by polytime)).isOraclePPTOn
  -- Step 4: sample `skOther ← encKeyStack <$> skGenStack H n otherKeys.2 ids`.
  have hStep4 : IsOraclePPTOn (Operation := PRHIDOp)
      (encPair (encPair (encPair (encPair encUnary encBits) encBool) encBits)
        (encPair encBits encBits)) encBits
      (fun p => ProbOracleComp.sample (encKeyStack <$> skGenStack H p.1.1.1.1 p.2.2 ids)) := by
    have hprep : ComputableInPolyTime
        (fun p : (((ℕ × List Bool) × Bool) × List Bool) × (List Bool × List Bool) =>
          (p.1.1.1.1, p.2.2))
        (encPair (encPair (encPair (encPair encUnary encBits) encBool) encBits)
          (encPair encBits encBits))
        (encPair encUnary encBits) := by
      polytime
    exact ((isPPTOn_skGenStack hH ids).preprocess hprep).isOraclePPTOn
  -- Step 5: run `A.choose n pk₀ pk₁`.
  have hStep5 : IsOraclePPTOn (Operation := PRHIDOp)
      (encPair
        (encPair (encPair (encPair (encPair encUnary encBits) encBool) encBits)
          (encPair encBits encBits))
        encBits)
      (encPair encBits encBits)
      (fun p => ProbOracleComp.sample (A.choose p.1.1.1.1.1
        (if p.1.1.1.2 then p.1.2.1 else p.1.1.1.1.2)
        (if p.1.1.1.2 then p.1.1.1.1.2 else p.1.2.1))) := by
    have hprep : ComputableInPolyTime
        (fun p : ((((ℕ × List Bool) × Bool) × List Bool) × (List Bool × List Bool)) ×
            List Bool =>
          (p.1.1.1.1.1,
            (if p.1.1.1.2 then p.1.2.1 else p.1.1.1.1.2,
              if p.1.1.1.2 then p.1.1.1.1.2 else p.1.2.1)))
        (encPair
          (encPair (encPair (encPair (encPair encUnary encBits) encBool) encBits)
            (encPair encBits encBits))
          encBits)
        (encPair encUnary (encPair encBits encBits)) := by
      polytime
    exact (hA.choose.preprocess hprep).isOraclePPTOn
  -- Step 6: query `Enc(idChal)`.
  have hStep6 : IsOraclePPTOn (Operation := PRHIDOp)
      (encPair
        (encPair
          (encPair (encPair (encPair (encPair encUnary encBits) encBool) encBits)
            (encPair encBits encBits))
          encBits)
        (encPair encBits encBits))
      encBits
      (fun p => List.take (encLimit p.1.1.1.1.1.1) <$>
        ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
          (PRHIDOp.enc, idChal)) :=
    IsOraclePPTOn.query_take PRHIDOp.enc (ComputableInPolyTime.const idChal)
      (hencLim.comp (by polytime))
  -- Step 7: run `E.encrypt n (E.kdf n (unframe kcEnc)) choice.1`.
  let e7 := encPair
    (encPair
      (encPair
        (encPair (encPair (encPair (encPair encUnary encBits) encBool) encBits)
          (encPair encBits encBits))
        encBits)
      (encPair encBits encBits))
    encBits
  have hStep7 : IsOraclePPTOn (Operation := PRHIDOp) e7 encBits
      (fun p => ProbOracleComp.sample
        (E.encrypt p.1.1.1.1.1.1.1 (E.kdf p.1.1.1.1.1.1.1 (unframe p.2)) p.1.2.1)) := by
    have hkdf := hE.kdf
    have hprep : ComputableInPolyTime
        (fun p : ((((((ℕ × List Bool) × Bool) × List Bool) × (List Bool × List Bool)) ×
            List Bool) × (List Bool × List Bool)) × List Bool =>
          (p.1.1.1.1.1.1.1, (E.kdf p.1.1.1.1.1.1.1 (unframe p.2), p.1.2.1)))
        e7 (encPair encUnary (encPair encBits encBits)) := by
      have hn : ComputableInPolyTime
          (fun p : ((((((ℕ × List Bool) × Bool) × List Bool) × (List Bool × List Bool)) ×
              List Bool) × (List Bool × List Bool)) × List Bool => p.1.1.1.1.1.1.1)
          e7 encUnary := by polytime
      have hk : ComputableInPolyTime
          (fun p : ((((((ℕ × List Bool) × Bool) × List Bool) × (List Bool × List Bool)) ×
              List Bool) × (List Bool × List Bool)) × List Bool =>
            E.kdf p.1.1.1.1.1.1.1 (unframe p.2))
          e7 encBits :=
        hkdf.comp (hn.prod (by polytime))
      have hm : ComputableInPolyTime
          (fun p : ((((((ℕ × List Bool) × Bool) × List Bool) × (List Bool × List Bool)) ×
              List Bool) × (List Bool × List Bool)) × List Bool => p.1.2.1)
          e7 encBits := by polytime
      exact hn.prod (hk.prod hm)
    exact (hE.encrypt.preprocess hprep).isOraclePPTOn
  -- Step 8: run `A.guess` and compare with `b`.
  let e8 := encPair e7 encBits
  have hStep8 : IsOraclePPTOn (Operation := PRHIDOp) e8 encBool
      (fun p => (· == p.1.1.1.1.1.1.2) <$>
        ProbOracleComp.sample (A.guess p.1.1.1.1.1.1.1.1
          p.1.1.2.2
          (encPair encBits encBits (dropFrame p.1.2, p.2))
          (if p.1.1.1.1.1.1.2 then p.1.1.1.2 else p.1.1.1.1.1.2)
          (if p.1.1.1.1.1.1.2 then p.1.1.1.1.1.2 else p.1.1.1.2))) := by
    have hguess : IsOraclePPTOn (Operation := PRHIDOp) e8 encBool
        (fun p => ProbOracleComp.sample (A.guess p.1.1.1.1.1.1.1.1
          p.1.1.2.2
          (encPair encBits encBits (dropFrame p.1.2, p.2))
          (if p.1.1.1.1.1.1.2 then p.1.1.1.2 else p.1.1.1.1.1.2)
          (if p.1.1.1.1.1.1.2 then p.1.1.1.1.1.2 else p.1.1.1.2))) := by
      have hc : ComputableInPolyTime
          (fun p : (((((((ℕ × List Bool) × Bool) × List Bool) × (List Bool × List Bool)) ×
              List Bool) × (List Bool × List Bool)) × List Bool) × List Bool =>
            encPair encBits encBits (dropFrame p.1.2, p.2))
          e8 encBits := by
        have hpair : ComputableInPolyTime
            (fun p : (((((((ℕ × List Bool) × Bool) × List Bool) × (List Bool × List Bool)) ×
                List Bool) × (List Bool × List Bool)) × List Bool) × List Bool =>
              (dropFrame p.1.2, p.2))
            e8 (encPair encBits encBits) := by polytime
        exact hpair.encoding_comp
      have hprep : ComputableInPolyTime
          (fun p : (((((((ℕ × List Bool) × Bool) × List Bool) × (List Bool × List Bool)) ×
              List Bool) × (List Bool × List Bool)) × List Bool) × List Bool =>
            (p.1.1.1.1.1.1.1.1,
              (p.1.1.2.2,
                (encPair encBits encBits (dropFrame p.1.2, p.2),
                  (if p.1.1.1.1.1.1.2 then p.1.1.1.2 else p.1.1.1.1.1.2,
                    if p.1.1.1.1.1.1.2 then p.1.1.1.1.1.2 else p.1.1.1.2)))))
          e8 encFSAnonGuessInput := by
        have hn : ComputableInPolyTime
            (fun p : (((((((ℕ × List Bool) × Bool) × List Bool) × (List Bool × List Bool)) ×
                List Bool) × (List Bool × List Bool)) × List Bool) × List Bool =>
              p.1.1.1.1.1.1.1.1) e8 encUnary := by polytime
        have hst : ComputableInPolyTime
            (fun p : (((((((ℕ × List Bool) × Bool) × List Bool) × (List Bool × List Bool)) ×
                List Bool) × (List Bool × List Bool)) × List Bool) × List Bool =>
              p.1.1.2.2) e8 encBits := by polytime
        have hsk0 : ComputableInPolyTime
            (fun p : (((((((ℕ × List Bool) × Bool) × List Bool) × (List Bool × List Bool)) ×
                List Bool) × (List Bool × List Bool)) × List Bool) × List Bool =>
              if p.1.1.1.1.1.1.2 then p.1.1.1.2 else p.1.1.1.1.1.2) e8 encBits := by polytime
        have hsk1 : ComputableInPolyTime
            (fun p : (((((((ℕ × List Bool) × Bool) × List Bool) × (List Bool × List Bool)) ×
                List Bool) × (List Bool × List Bool)) × List Bool) × List Bool =>
              if p.1.1.1.1.1.1.2 then p.1.1.1.1.1.2 else p.1.1.1.2) e8 encBits := by polytime
        exact hn.prod (hst.prod (hc.prod (hsk0.prod hsk1)))
      exact (hA.guess.preprocess hprep).isOraclePPTOn
    have hbeq : ComputableInPolyTime
        (fun q : ((((((((ℕ × List Bool) × Bool) × List Bool) × (List Bool × List Bool)) ×
            List Bool) × (List Bool × List Bool)) × List Bool) × List Bool) × Bool =>
          q.2 == q.1.1.1.1.1.1.1.2)
        (encPair e8 encBool) encBool := by
      polytime
    exact hguess.map_with hbeq
  -- Chain all 8 steps together.
  have hChain : IsOraclePPTOn (Operation := PRHIDOp) (encPair encUnary encBits) encBool
      (fun a => do
        let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
        let skChal ← queryStackOracle (skLimit a.1) ids
        let otherKeys ← ProbOracleComp.sample (H.keyGen a.1)
        let skOther ← ProbOracleComp.sample (encKeyStack <$> skGenStack H a.1 otherKeys.2 ids)
        let choice ← ProbOracleComp.sample (A.choose a.1
          (if b then otherKeys.1 else a.2) (if b then a.2 else otherKeys.1))
        let kcEnc ← List.take (encLimit a.1) <$>
          ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
            (PRHIDOp.enc, idChal)
        let cDem ← ProbOracleComp.sample (E.encrypt a.1 (E.kdf a.1 (unframe kcEnc)) choice.1)
        (· == b) <$> ProbOracleComp.sample (A.guess a.1 choice.2
          (encPair encBits encBits (dropFrame kcEnc, cDem))
          (if b then skOther else skChal) (if b then skChal else skOther))) := by
    exact hStep1.bind_with <| hStep2.bind_with <| hStep3.bind_with <| hStep4.bind_with <|
      hStep5.bind_with <| hStep6.bind_with <| hStep7.bind_with hStep8
  rw [PRHIDAdversary.isPPT_iff]
  refine hChain.congr fun ⟨n, pkChal⟩ State oracle s => ?_
  simp only [fsAnonToPRHIDAdv, fsAnonToPRHIDRun, map_eq_bind_pure_comp, Function.comp_def,
    ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc, pure_bind]

/-- `fsAnonToPRHIDAdvAt` is uniform strict oracle PPT (`PRHIDAdversary.IsPPT`) whenever `H`, `E`,
`A` are PPT and `idChal`, `ids`, `skLimit`, `encLimit` are polynomial-time computable in `n`. -/
theorem isPPT_fsAnonToPRHIDAdvAt {H : HIBE} {E : SymCipher} {A : FSAnonAdversary}
    {idChal : ℕ → EpochId} {ids : ℕ → List EpochId} {skLimit encLimit : ℕ → ℕ}
    (hH : H.IsPPT) (hE : E.IsPPT) (hA : A.IsPPT)
    (hidChal : ComputableInPolyTime idChal encUnary encBits)
    (hids : ComputableInPolyTime ids encUnary (encList encBits))
    (hskLim : ComputableInPolyTime skLimit encUnary encUnary)
    (hencLim : ComputableInPolyTime encLimit encUnary encUnary) :
    (fsAnonToPRHIDAdvAt H E A idChal ids skLimit encLimit).IsPPT := by
  have hUnifBool : IsPPTOn (encPair encUnary encBits) encBool
      (fun _ : ℕ × List Bool => ProbComp.uniform Bool) :=
    (by ppt : IsPPTOn encUnit encBool (fun _ : Unit => ProbComp.uniform Bool)).preprocess
      (ComputableInPolyTime.const ())
  have hStep1 : IsOraclePPTOn (Operation := PRHIDOp) (encPair encUnary encBits) encBool
      (fun _ => ProbOracleComp.sample (ProbComp.uniform Bool)) :=
    hUnifBool.isOraclePPTOn
  have hStep2 : IsOraclePPTOn (Operation := PRHIDOp)
      (encPair (encPair encUnary encBits) encBool) encBits
      (fun p => queryStackOracle (skLimit p.1.1) (ids p.1.1)) :=
    isOraclePPTOn_queryStackOracle_list (hskLim.comp (by polytime)) (hids.comp (by polytime))
  have hStep3 : IsOraclePPTOn (Operation := PRHIDOp)
      (encPair (encPair (encPair encUnary encBits) encBool) encBits)
      (encPair encBits encBits)
      (fun p => ProbOracleComp.sample (H.keyGen p.1.1.1)) :=
    (hH.keyGen.preprocess (by polytime)).isOraclePPTOn
  have hStep4 : IsOraclePPTOn (Operation := PRHIDOp)
      (encPair (encPair (encPair (encPair encUnary encBits) encBool) encBits)
        (encPair encBits encBits)) encBits
      (fun p => ProbOracleComp.sample
        (encKeyStack <$> skGenStack H p.1.1.1.1 p.2.2 (ids p.1.1.1.1))) := by
    have hprep : ComputableInPolyTime
        (fun p : (((ℕ × List Bool) × Bool) × List Bool) × (List Bool × List Bool) =>
          (p.1.1.1.1, (p.2.2, ids p.1.1.1.1)))
        (encPair (encPair (encPair (encPair encUnary encBits) encBool) encBits)
          (encPair encBits encBits))
        (encPair encUnary (encPair encBits (encList encBits))) := by
      let eIn := encPair (encPair (encPair (encPair encUnary encBits) encBool) encBits)
        (encPair encBits encBits)
      have hp1 : ComputableInPolyTime
          (fun p : (((ℕ × List Bool) × Bool) × List Bool) × (List Bool × List Bool) =>
            p.1.1.1.1) eIn encUnary := by polytime
      have hp2 : ComputableInPolyTime
          (fun p : (((ℕ × List Bool) × Bool) × List Bool) × (List Bool × List Bool) =>
            p.2.2) eIn encBits := by polytime
      exact hp1.prod (hp2.prod (hids.comp hp1))
    exact ((isPPTOn_skGenStack_list hH).preprocess hprep).isOraclePPTOn
  have hStep5 : IsOraclePPTOn (Operation := PRHIDOp)
      (encPair
        (encPair (encPair (encPair (encPair encUnary encBits) encBool) encBits)
          (encPair encBits encBits))
        encBits)
      (encPair encBits encBits)
      (fun p => ProbOracleComp.sample (A.choose p.1.1.1.1.1
        (if p.1.1.1.2 then p.1.2.1 else p.1.1.1.1.2)
        (if p.1.1.1.2 then p.1.1.1.1.2 else p.1.2.1))) := by
    have hprep : ComputableInPolyTime
        (fun p : ((((ℕ × List Bool) × Bool) × List Bool) × (List Bool × List Bool)) ×
            List Bool =>
          (p.1.1.1.1.1,
            (if p.1.1.1.2 then p.1.2.1 else p.1.1.1.1.2,
              if p.1.1.1.2 then p.1.1.1.1.2 else p.1.2.1)))
        (encPair
          (encPair (encPair (encPair (encPair encUnary encBits) encBool) encBits)
            (encPair encBits encBits))
          encBits)
        (encPair encUnary (encPair encBits encBits)) := by
      polytime
    exact (hA.choose.preprocess hprep).isOraclePPTOn
  have hStep6 : IsOraclePPTOn (Operation := PRHIDOp)
      (encPair
        (encPair
          (encPair (encPair (encPair (encPair encUnary encBits) encBool) encBits)
            (encPair encBits encBits))
          encBits)
        (encPair encBits encBits))
      encBits
      (fun p => List.take (encLimit p.1.1.1.1.1.1) <$>
        ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
          (PRHIDOp.enc, idChal p.1.1.1.1.1.1)) :=
    IsOraclePPTOn.query_take PRHIDOp.enc (hidChal.comp (by polytime)) (hencLim.comp (by polytime))
  let e7 := encPair
    (encPair
      (encPair
        (encPair (encPair (encPair (encPair encUnary encBits) encBool) encBits)
          (encPair encBits encBits))
        encBits)
      (encPair encBits encBits))
    encBits
  have hStep7 : IsOraclePPTOn (Operation := PRHIDOp) e7 encBits
      (fun p => ProbOracleComp.sample
        (E.encrypt p.1.1.1.1.1.1.1 (E.kdf p.1.1.1.1.1.1.1 (unframe p.2)) p.1.2.1)) := by
    have hn : ComputableInPolyTime
        (fun p : ((((((ℕ × List Bool) × Bool) × List Bool) × (List Bool × List Bool)) ×
            List Bool) × (List Bool × List Bool)) × List Bool => p.1.1.1.1.1.1.1)
        e7 encUnary := by polytime
    have hk : ComputableInPolyTime
        (fun p : ((((((ℕ × List Bool) × Bool) × List Bool) × (List Bool × List Bool)) ×
            List Bool) × (List Bool × List Bool)) × List Bool =>
          E.kdf p.1.1.1.1.1.1.1 (unframe p.2))
        e7 encBits :=
      hE.kdf.comp (hn.prod (by polytime))
    have hm : ComputableInPolyTime
        (fun p : ((((((ℕ × List Bool) × Bool) × List Bool) × (List Bool × List Bool)) ×
            List Bool) × (List Bool × List Bool)) × List Bool => p.1.2.1)
        e7 encBits := by polytime
    exact (hE.encrypt.preprocess (hn.prod (hk.prod hm))).isOraclePPTOn
  let e8 := encPair e7 encBits
  have hStep8 : IsOraclePPTOn (Operation := PRHIDOp) e8 encBool
      (fun p => (· == p.1.1.1.1.1.1.2) <$>
        ProbOracleComp.sample (A.guess p.1.1.1.1.1.1.1.1
          p.1.1.2.2
          (encPair encBits encBits (dropFrame p.1.2, p.2))
          (if p.1.1.1.1.1.1.2 then p.1.1.1.2 else p.1.1.1.1.1.2)
          (if p.1.1.1.1.1.1.2 then p.1.1.1.1.1.2 else p.1.1.1.2))) := by
    have hguess : IsOraclePPTOn (Operation := PRHIDOp) e8 encBool
        (fun p => ProbOracleComp.sample (A.guess p.1.1.1.1.1.1.1.1
          p.1.1.2.2
          (encPair encBits encBits (dropFrame p.1.2, p.2))
          (if p.1.1.1.1.1.1.2 then p.1.1.1.2 else p.1.1.1.1.1.2)
          (if p.1.1.1.1.1.1.2 then p.1.1.1.1.1.2 else p.1.1.1.2))) := by
      have hc : ComputableInPolyTime
          (fun p : (((((((ℕ × List Bool) × Bool) × List Bool) × (List Bool × List Bool)) ×
              List Bool) × (List Bool × List Bool)) × List Bool) × List Bool =>
            encPair encBits encBits (dropFrame p.1.2, p.2))
          e8 encBits :=
        (by polytime : ComputableInPolyTime
          (fun p : (((((((ℕ × List Bool) × Bool) × List Bool) × (List Bool × List Bool)) ×
              List Bool) × (List Bool × List Bool)) × List Bool) × List Bool =>
            (dropFrame p.1.2, p.2))
          e8 (encPair encBits encBits)).encoding_comp
      have hn : ComputableInPolyTime
          (fun p : (((((((ℕ × List Bool) × Bool) × List Bool) × (List Bool × List Bool)) ×
              List Bool) × (List Bool × List Bool)) × List Bool) × List Bool =>
            p.1.1.1.1.1.1.1.1) e8 encUnary := by polytime
      have hst : ComputableInPolyTime
          (fun p : (((((((ℕ × List Bool) × Bool) × List Bool) × (List Bool × List Bool)) ×
              List Bool) × (List Bool × List Bool)) × List Bool) × List Bool =>
            p.1.1.2.2) e8 encBits := by polytime
      have hsk0 : ComputableInPolyTime
          (fun p : (((((((ℕ × List Bool) × Bool) × List Bool) × (List Bool × List Bool)) ×
              List Bool) × (List Bool × List Bool)) × List Bool) × List Bool =>
            if p.1.1.1.1.1.1.2 then p.1.1.1.2 else p.1.1.1.1.1.2) e8 encBits := by polytime
      have hsk1 : ComputableInPolyTime
          (fun p : (((((((ℕ × List Bool) × Bool) × List Bool) × (List Bool × List Bool)) ×
              List Bool) × (List Bool × List Bool)) × List Bool) × List Bool =>
            if p.1.1.1.1.1.1.2 then p.1.1.1.1.1.2 else p.1.1.1.2) e8 encBits := by polytime
      exact (hA.guess.preprocess (hn.prod (hst.prod (hc.prod (hsk0.prod hsk1))))).isOraclePPTOn
    have hbeq : ComputableInPolyTime
        (fun q : ((((((((ℕ × List Bool) × Bool) × List Bool) × (List Bool × List Bool)) ×
            List Bool) × (List Bool × List Bool)) × List Bool) × List Bool) × Bool =>
          q.2 == q.1.1.1.1.1.1.1.2)
        (encPair e8 encBool) encBool := by
      polytime
    exact hguess.map_with hbeq
  have hChain : IsOraclePPTOn (Operation := PRHIDOp) (encPair encUnary encBits) encBool
      (fun a => do
        let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
        let skChal ← queryStackOracle (skLimit a.1) (ids a.1)
        let otherKeys ← ProbOracleComp.sample (H.keyGen a.1)
        let skOther ← ProbOracleComp.sample (encKeyStack <$> skGenStack H a.1 otherKeys.2 (ids a.1))
        let choice ← ProbOracleComp.sample (A.choose a.1
          (if b then otherKeys.1 else a.2) (if b then a.2 else otherKeys.1))
        let kcEnc ← List.take (encLimit a.1) <$>
          ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
            (PRHIDOp.enc, idChal a.1)
        let cDem ← ProbOracleComp.sample (E.encrypt a.1 (E.kdf a.1 (unframe kcEnc)) choice.1)
        (· == b) <$> ProbOracleComp.sample (A.guess a.1 choice.2
          (encPair encBits encBits (dropFrame kcEnc, cDem))
          (if b then skOther else skChal) (if b then skChal else skOther))) :=
    hStep1.bind_with <| hStep2.bind_with <| hStep3.bind_with <| hStep4.bind_with <|
      hStep5.bind_with <| hStep6.bind_with <| hStep7.bind_with hStep8
  rw [PRHIDAdversary.isPPT_iff]
  refine hChain.congr fun ⟨n, pkChal⟩ State oracle s => ?_
  simp only [fsAnonToPRHIDAdvAt, fsAnonToPRHIDRunAt, fsAnonToPRHIDRun, map_eq_bind_pure_comp,
    Function.comp_def, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc,
    pure_bind]

/-! ### Polynomial Length Bounds on Honest Oracle Replies -/

private theorem length_le_foldr_max :
    ∀ (l : List EpochId) (eid : EpochId),
      eid ∈ l → eid.length ≤ (l.map List.length).foldr max 0
  | [], _, h => by cases h
  | a :: l, eid, h => by
    simp only [List.mem_cons] at h
    simp only [List.map_cons, List.foldr_cons]
    rcases h with rfl | hl
    · exact le_max_left _ _
    · exact (length_le_foldr_max l eid hl).trans (le_max_right _ _)

private theorem mul_pow_le_of_base_le {a k b c d : ℕ} (h : a ≤ k * b) :
    c * a ^ d ≤ c * k ^ d * b ^ d := by
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h d)

private theorem computableInPolyTime_polyBound (c d : ℕ) :
    ComputableInPolyTime (fun n : ℕ => c * (n + 1) ^ d) encUnary encUnary := by
  have h1 : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)
  have hpow : ComputableInPolyTime (fun n : ℕ => (n + 1) ^ d) encUnary encUnary :=
    (ComputableInPolyTime.unary_pow d).comp h1
  exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const c) hpow

/-- From `H.IsPPT`, extract unary polynomial-time reply-length limits `skLimit` and `encLimit`
that strictly bound every honest `USKGen` reply on `ids` and every honest `Enc` reply (real or
random) on `idChal`. -/
theorem exists_oracle_reply_limits {H : HIBE} (hH : H.IsPPT)
    (idChal : EpochId) (ids : List EpochId) :
    ∃ (skLimit encLimit : ℕ → ℕ),
      ComputableInPolyTime skLimit encUnary encUnary ∧
      ComputableInPolyTime encLimit encUnary encUnary ∧
      (∀ n pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
        ∀ eid ∈ ids, ∀ key ∈ (ProbComp.eval (H.skGen n msk eid)).support,
          (encPair encBits encBits key).length ≤ skLimit n) ∧
      (∀ n pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
        (∀ kc ∈ (ProbComp.eval (H.enc n pk idChal)).support,
          (encPair encBits encBits kc).length ≤ encLimit n) ∧
        (∀ kc ∈ (ProbComp.eval (H.sampleKC n)).support,
          (encPair encBits encBits kc).length ≤ encLimit n)) := by
  obtain ⟨ck, dk, hkeyLen⟩ := hH.keyGen.length_le
  obtain ⟨cs, ds, hskLen⟩ := hH.skGen.length_le
  obtain ⟨ce, de, hencLen⟩ := hH.enc.length_le
  obtain ⟨cr, dr, hrandLen⟩ := hH.sampleKC.length_le
  -- Bound `pk.length` and `msk.length` by `ck * (n + 1)^dk`.
  have hpk_le : ∀ n pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
      pk.length ≤ ck * (n + 1) ^ dk := by
    intro n pk msk hmem
    have h1 := hkeyLen n (pk, msk) hmem
    have h2 : pk.length ≤ (encPair encBits encBits (pk, msk)).length := by enc_len
    have h3 : (encUnary n).length = n := by enc_len
    rw [h3] at h1
    exact h2.trans h1
  have hmsk_le : ∀ n pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
      msk.length ≤ ck * (n + 1) ^ dk := by
    intro n pk msk hmem
    have h1 := hkeyLen n (pk, msk) hmem
    have h2 : msk.length ≤ (encPair encBits encBits (pk, msk)).length := by enc_len
    have h3 : (encUnary n).length = n := by enc_len
    rw [h3] at h1
    exact h2.trans h1
  -- Uniform upper bound `M` on `eid.length` across `eid ∈ ids`.
  let M : ℕ := (ids.map List.length).foldr max 0
  have heid_le : ∀ eid ∈ ids, eid.length ≤ M := length_le_foldr_max ids
  -- Construct polynomial `skLimit n = Csk * (n + 1)^((dk + 1) * ds)`.
  let Bsk : ℕ := 2 * ck + M + 5
  let Csk : ℕ := cs * Bsk ^ ds
  let Dsk : ℕ := (dk + 1) * ds
  have hskBound : ∀ n pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
      ∀ eid ∈ ids, ∀ key ∈ (ProbComp.eval (H.skGen n msk eid)).support,
        (encPair encBits encBits key).length ≤ Csk * (n + 1) ^ Dsk := by
    intro n pk msk hkm eid heid key hkey
    have hlen := hskLen (n, msk, eid) key hkey
    have hmsk := hmsk_le n pk msk hkm
    have heid' := heid_le eid heid
    have hpow_pos : 1 ≤ (n + 1) ^ dk := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have hbase : (encPair encUnary (encPair encBits encBits) (n, msk, eid)).length + 1 ≤
        Bsk * (n + 1) ^ (dk + 1) := by
      have henc : (encPair encUnary (encPair encBits encBits) (n, msk, eid)).length =
          2 * n + 1 + (2 * msk.length + 1 + eid.length) := by
        simp [encBits_apply]
      rw [henc, pow_succ]
      have h1 : n + 1 ≤ (n + 1) ^ dk * (n + 1) := by
        simpa only [one_mul] using Nat.mul_le_mul_right (n + 1) hpow_pos
      have h2 : ck * (n + 1) ^ dk ≤ ck * ((n + 1) ^ dk * (n + 1)) :=
        Nat.mul_le_mul_left ck (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
      have h3 : 1 ≤ (n + 1) ^ dk * (n + 1) := Nat.le_trans (Nat.succ_pos n) h1
      have hM : M ≤ M * ((n + 1) ^ dk * (n + 1)) := Nat.le_mul_of_pos_right M (by omega)
      dsimp only [Bsk]
      nlinarith
    have hstep := mul_pow_le_of_base_le (c := cs) (d := ds) hbase
    rw [← pow_mul] at hstep
    exact hlen.trans hstep
  -- Construct polynomial `encLimit n` dominating both `H.enc` and `H.sampleKC`.
  let Be : ℕ := 2 * ck + idChal.length + 5
  let Ce : ℕ := ce * Be ^ de + cr
  let De : ℕ := max ((dk + 1) * de) dr
  have hencBound : ∀ n pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
      (∀ kc ∈ (ProbComp.eval (H.enc n pk idChal)).support,
        (encPair encBits encBits kc).length ≤ Ce * (n + 1) ^ De) ∧
      (∀ kc ∈ (ProbComp.eval (H.sampleKC n)).support,
        (encPair encBits encBits kc).length ≤ Ce * (n + 1) ^ De) := by
    intro n pk msk hkm
    have hpow_pos : 1 ≤ (n + 1) ^ dk := Nat.one_le_pow _ _ (Nat.succ_pos n)
    constructor
    · intro kc hkc
      have hlen := hencLen (n, pk, idChal) kc hkc
      have hpk := hpk_le n pk msk hkm
      have hbase : (encPair encUnary (encPair encBits encBits) (n, pk, idChal)).length + 1 ≤
          Be * (n + 1) ^ (dk + 1) := by
        have henc : (encPair encUnary (encPair encBits encBits) (n, pk, idChal)).length =
            2 * n + 1 + (2 * pk.length + 1 + idChal.length) := by
          simp [encBits_apply]
        rw [henc, pow_succ]
        have h1 : n + 1 ≤ (n + 1) ^ dk * (n + 1) := by
          simpa only [one_mul] using Nat.mul_le_mul_right (n + 1) hpow_pos
        have h2 : ck * (n + 1) ^ dk ≤ ck * ((n + 1) ^ dk * (n + 1)) :=
          Nat.mul_le_mul_left ck (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
        have h3 : 1 ≤ (n + 1) ^ dk * (n + 1) := Nat.le_trans (Nat.succ_pos n) h1
        have hI : idChal.length ≤ idChal.length * ((n + 1) ^ dk * (n + 1)) :=
          Nat.le_mul_of_pos_right _ (by omega)
        dsimp only [Be]
        nlinarith
      have hstep := mul_pow_le_of_base_le (c := ce) (d := de) hbase
      rw [← pow_mul] at hstep
      have hpowDe : (n + 1) ^ ((dk + 1) * de) ≤ (n + 1) ^ De :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
      have hC : ce * Be ^ de ≤ Ce := Nat.le_add_right _ _
      exact hlen.trans (hstep.trans (Nat.mul_le_mul hC hpowDe))
    · intro kc hkc
      have hlen := hrandLen n kc hkc
      have h3 : (encUnary n).length = n := by enc_len
      rw [h3] at hlen
      have hpowDe : (n + 1) ^ dr ≤ (n + 1) ^ De :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
      have hC : cr ≤ Ce := Nat.le_add_left _ _
      exact hlen.trans (Nat.mul_le_mul hC hpowDe)
  exact ⟨fun n => Csk * (n + 1) ^ Dsk, fun n => Ce * (n + 1) ^ De,
    computableInPolyTime_polyBound Csk Dsk, computableInPolyTime_polyBound Ce De,
    hskBound, hencBound⟩

private theorem computableInPolyTime_depth_polyBound {depth : ℕ → ℕ}
    (hDepth : ComputableInPolyTime depth encUnary encUnary) (c d : ℕ) :
    ComputableInPolyTime (fun n : ℕ => c * (n + depth n + 1) ^ d) encUnary encUnary := by
  have h1 : ComputableInPolyTime (fun n : ℕ => n + depth n + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' ComputableInPolyTime.id' hDepth)
      (ComputableInPolyTime.const 1)
  have hpow : ComputableInPolyTime (fun n : ℕ => (n + depth n + 1) ^ d) encUnary encUnary :=
    (ComputableInPolyTime.unary_pow d).comp h1
  exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const c) hpow

/-- From `H.IsPPT`, extract unary polynomial-time reply-length limits `skLimit` and `encLimit`
that uniformly bound every honest `USKGen` reply on `stackIds (depth n) tBreak` and every honest
`Enc` reply (real or random) on `epochId (depth n) tChal` across arbitrary `depth`. -/
theorem exists_oracle_reply_limits_at {H : HIBE} (hH : H.IsPPT)
    {depth : ℕ → ℕ} (hDepth : ComputableInPolyTime depth encUnary encUnary)
    (tChal tBreak : ℕ) (hlt : tChal < tBreak)
    (htBreak : ∀ n, tBreak ≤ totalEpochs (depth n)) :
    ∃ (skLimit encLimit : ℕ → ℕ),
      ComputableInPolyTime skLimit encUnary encUnary ∧
      ComputableInPolyTime encLimit encUnary encUnary ∧
      (∀ n pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
        ∀ eid ∈ stackIds (depth n) tBreak, ∀ key ∈ (ProbComp.eval (H.skGen n msk eid)).support,
          (encPair encBits encBits key).length ≤ skLimit n) ∧
      (∀ n pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
        (∀ kc ∈ (ProbComp.eval (H.enc n pk (epochId (depth n) tChal))).support,
          (encPair encBits encBits kc).length ≤ encLimit n) ∧
        (∀ kc ∈ (ProbComp.eval (H.sampleKC n)).support,
          (encPair encBits encBits kc).length ≤ encLimit n)) := by
  obtain ⟨ck, dk, hkeyLen⟩ := hH.keyGen.length_le
  obtain ⟨cs, ds, hskLen⟩ := hH.skGen.length_le
  obtain ⟨ce, de, hencLen⟩ := hH.enc.length_le
  obtain ⟨cr, dr, hrandLen⟩ := hH.sampleKC.length_le
  have hpk_le : ∀ n pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
      pk.length ≤ ck * (n + 1) ^ dk := by
    intro n pk msk hmem
    have h1 := hkeyLen n (pk, msk) hmem
    have h2 : pk.length ≤ (encPair encBits encBits (pk, msk)).length := by enc_len
    have h3 : (encUnary n).length = n := by enc_len
    rw [h3] at h1
    exact h2.trans h1
  have hmsk_le : ∀ n pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
      msk.length ≤ ck * (n + 1) ^ dk := by
    intro n pk msk hmem
    have h1 := hkeyLen n (pk, msk) hmem
    have h2 : msk.length ≤ (encPair encBits encBits (pk, msk)).length := by enc_len
    have h3 : (encUnary n).length = n := by enc_len
    rw [h3] at h1
    exact h2.trans h1
  let B : ℕ := 2 * ck + 6
  let Csk : ℕ := cs * B ^ ds
  let Dsk : ℕ := (dk + 1) * ds
  let Ce : ℕ := ce * B ^ de + cr
  let De : ℕ := max ((dk + 1) * de) dr
  have hskBound : ∀ n pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
      ∀ eid ∈ stackIds (depth n) tBreak, ∀ key ∈ (ProbComp.eval (H.skGen n msk eid)).support,
        (encPair encBits encBits key).length ≤ Csk * (n + depth n + 1) ^ Dsk := by
    intro n pk msk hkm eid heid key hkey
    have hlen := hskLen (n, msk, eid) key hkey
    have hmsk := hmsk_le n pk msk hkm
    have heid' : eid.length ≤ depth n := stackIds_length_mem_le (depth n) tBreak eid heid
    let N := n + depth n + 1
    have hNpos : 1 ≤ N := by omega
    have hpow_pos : 1 ≤ N ^ dk := Nat.one_le_pow _ _ hNpos
    have hbase : (encPair encUnary (encPair encBits encBits) (n, msk, eid)).length + 1 ≤
        B * N ^ (dk + 1) := by
      have henc : (encPair encUnary (encPair encBits encBits) (n, msk, eid)).length =
          2 * n + 1 + (2 * msk.length + 1 + eid.length) := by
        simp [encBits_apply]
      rw [henc, pow_succ]
      have h1 : N ≤ N ^ dk * N := by
        simpa only [one_mul] using Nat.mul_le_mul_right N hpow_pos
      have hn : n ≤ N ^ dk * N := (by omega : n ≤ N).trans h1
      have hd : depth n ≤ N ^ dk * N := (by omega : depth n ≤ N).trans h1
      have h1' : 1 ≤ N ^ dk * N := hNpos.trans h1
      have h2 : ck * (n + 1) ^ dk ≤ ck * (N ^ dk * N) := by
        have hp1 : (n + 1) ^ dk ≤ N ^ dk := Nat.pow_le_pow_left (by omega) dk
        have hp2 : N ^ dk ≤ N ^ dk * N := Nat.le_mul_of_pos_right _ hNpos
        exact Nat.mul_le_mul_left ck (hp1.trans hp2)
      dsimp only [B]
      nlinarith
    have hstep := mul_pow_le_of_base_le (c := cs) (d := ds) hbase
    rw [← pow_mul] at hstep
    exact hlen.trans hstep
  have hencBound : ∀ n pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
      (∀ kc ∈ (ProbComp.eval (H.enc n pk (epochId (depth n) tChal))).support,
        (encPair encBits encBits kc).length ≤ Ce * (n + depth n + 1) ^ De) ∧
      (∀ kc ∈ (ProbComp.eval (H.sampleKC n)).support,
        (encPair encBits encBits kc).length ≤ Ce * (n + depth n + 1) ^ De) := by
    intro n pk msk hkm
    let N := n + depth n + 1
    have hNpos : 1 ≤ N := by omega
    have hpow_pos : 1 ≤ N ^ dk := Nat.one_le_pow _ _ hNpos
    constructor
    · intro kc hkc
      have hlen := hencLen (n, pk, epochId (depth n) tChal) kc hkc
      have hpk := hpk_le n pk msk hkm
      have hidLen : (epochId (depth n) tChal).length ≤ depth n :=
        epochId_length_le (Nat.lt_of_lt_of_le hlt (htBreak n))
      have hbase : (encPair encUnary (encPair encBits encBits)
            (n, pk, epochId (depth n) tChal)).length + 1 ≤
          B * N ^ (dk + 1) := by
        have henc : (encPair encUnary (encPair encBits encBits)
              (n, pk, epochId (depth n) tChal)).length =
            2 * n + 1 + (2 * pk.length + 1 + (epochId (depth n) tChal).length) := by
          simp [encBits_apply]
        rw [henc, pow_succ]
        have h1 : N ≤ N ^ dk * N := by
          simpa only [one_mul] using Nat.mul_le_mul_right N hpow_pos
        have hn : n ≤ N ^ dk * N := (by omega : n ≤ N).trans h1
        have hd : depth n ≤ N ^ dk * N := (by omega : depth n ≤ N).trans h1
        have h1' : 1 ≤ N ^ dk * N := hNpos.trans h1
        have h2 : ck * (n + 1) ^ dk ≤ ck * (N ^ dk * N) := by
          have hp1 : (n + 1) ^ dk ≤ N ^ dk := Nat.pow_le_pow_left (by omega) dk
          have hp2 : N ^ dk ≤ N ^ dk * N := Nat.le_mul_of_pos_right _ hNpos
          exact Nat.mul_le_mul_left ck (hp1.trans hp2)
        dsimp only [B]
        nlinarith
      have hstep := mul_pow_le_of_base_le (c := ce) (d := de) hbase
      rw [← pow_mul] at hstep
      have hpowDe : N ^ ((dk + 1) * de) ≤ N ^ De :=
        Nat.pow_le_pow_right hNpos (le_max_left _ _)
      have hC : ce * B ^ de ≤ Ce := Nat.le_add_right _ _
      exact hlen.trans (hstep.trans (Nat.mul_le_mul hC hpowDe))
    · intro kc hkc
      have hlen := hrandLen n kc hkc
      have h3 : (encUnary n).length = n := by enc_len
      rw [h3] at hlen
      have hpowN : (n + 1) ^ dr ≤ N ^ dr := Nat.pow_le_pow_left (by omega) dr
      have hpowDe : N ^ dr ≤ N ^ De := Nat.pow_le_pow_right hNpos (le_max_right _ _)
      have hC : cr ≤ Ce := Nat.le_add_left _ _
      exact hlen.trans (Nat.mul_le_mul hC (hpowN.trans hpowDe))
  exact ⟨fun n => Csk * (n + depth n + 1) ^ Dsk, fun n => Ce * (n + depth n + 1) ^ De,
    computableInPolyTime_depth_polyBound hDepth Csk Dsk,
    computableInPolyTime_depth_polyBound hDepth Ce De,
    hskBound, hencBound⟩

/-! ### Exact Distribution Simulation Lemmas -/

private theorem pmf_bind_congr_support_fs {α β : Type*} {p : PMF α} {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) :
    p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · have hs : a ∈ p.support := by simpa [PMF.mem_support_iff] using ha
    rw [h a hs]

/-- Running `queryStackOracle` against `prHIDOracle` under a valid length bound `limit`
produces the exact distribution of `skGenStack` encoded via `encKeyStack`, recording `ids` in
`queriedIds`. -/
theorem runWith_queryStackOracle
    (H : HIBE) (bit : Bool) (n : ℕ) (pk msk : List Bool) (limit : ℕ)
    (ids : List EpochId) (st : PRHIDState)
    (hlim : ∀ eid ∈ ids, ∀ key ∈ (ProbComp.eval (H.skGen n msk eid)).support,
      (encPair encBits encBits key).length ≤ limit) :
    ProbOracleComp.runWith
      (fun req s => ProbComp.eval (prHIDOracle H bit n pk msk req s))
      (queryStackOracle limit ids) st =
    (ProbComp.eval (skGenStack H n msk ids)).map fun keys =>
      (encKeyStack keys, { st with queriedIds := ids.reverse ++ st.queriedIds }) := by
  induction ids generalizing st with
  | nil =>
    simp only [queryStackOracle, ProbOracleComp.runWith_pure, skGenStack_nil, ProbComp.eval_pure,
      PMF.pure_map, List.reverse_nil, List.nil_append, encKeyStack_nil]
  | cons eid rest ih =>
    have hlimHead : ∀ key ∈ (ProbComp.eval (H.skGen n msk eid)).support,
        (encPair encBits encBits key).length ≤ limit :=
      hlim eid (List.mem_cons_self ..)
    have hlimRest : ∀ eid' ∈ rest, ∀ key ∈ (ProbComp.eval (H.skGen n msk eid')).support,
        (encPair encBits encBits key).length ≤ limit :=
      fun eid' hmem => hlim eid' (List.mem_cons_of_mem eid hmem)
    simp only [queryStackOracle, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, prHIDOracle_uskGen, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, skGenStack_cons, Prod.map_apply,
      id_eq]
    refine pmf_bind_congr_support_fs fun key hkey => ?_
    have htake : List.take limit (encPair encBits encBits key) = encPair encBits encBits key :=
      List.take_of_length_le (hlimHead key hkey)
    rw [htake, ih { st with queriedIds := eid :: st.queriedIds } hlimRest]
    simp only [ProbOracleComp.runWith_pure, PMF.bind_map, Function.comp_def, encKeyStack_cons,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem unframe_encPair_bits_fs (a b : List Bool) :
    unframe (encPair encBits encBits (a, b)) = a := by
  simp only [encPair_apply, encBits_apply, unframe_frame_append]

private theorem dropFrame_encPair_bits_fs (a b : List Bool) :
    dropFrame (encPair encBits encBits (a, b)) = b := by
  simp only [encPair_apply, encBits_apply, dropFrame_frame_append]

/-- Core simulation theorem for **Lemma 2 (`lemma:0-1`)**:
for any `tChal`, `tBreak` whose identity `idChal = epochId (depth n) tChal` and key stack
`ids = stackIds (depth n) tBreak` satisfy the non-prefix invariant `∀ q ∈ ids, ¬ (q <+: idChal)`,
running `fsAnonToPRHIDAdv` in the `PR-HID-CPA` real (`bit = false`) or random (`bit = true`)
experiment produces the **exact same distribution** as Game 0 (`bit = false`) or Game 1
(`bit = true`). -/
theorem eval_prHIDCPAGame_fsAnonToPRHIDAdv
    {H : HIBE} {E : SymCipher} {depth : ℕ → ℕ}
    (hDel : H.DelegationInvariant depth)
    (A : FSAnonAdversary)
    {tChal tBreak n : ℕ} {idChal : EpochId} {ids : List EpochId}
    (htBreak : tBreak ≤ totalEpochs (depth n))
    (hIdChal : epochId (depth n) tChal = idChal)
    (hIds : stackIds (depth n) tBreak = ids)
    (hAdm : ∀ q ∈ ids, ¬ (q <+: idChal))
    {skLimit encLimit : ℕ → ℕ}
    (hskLim : ∀ pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
      ∀ eid ∈ ids, ∀ key ∈ (ProbComp.eval (H.skGen n msk eid)).support,
        (encPair encBits encBits key).length ≤ skLimit n)
    (hencLim : ∀ pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
      (∀ kc ∈ (ProbComp.eval (H.enc n pk idChal)).support,
        (encPair encBits encBits kc).length ≤ encLimit n) ∧
      (∀ kc ∈ (ProbComp.eval (H.sampleKC n)).support,
        (encPair encBits encBits kc).length ≤ encLimit n))
    (bit : Bool) :
    ProbComp.eval (prHIDCPAGame H
      (fsAnonToPRHIDAdv H E A idChal ids skLimit encLimit) bit n) =
    if bit then
      ProbComp.eval (fsAnonGame1At H E depth tBreak A n)
    else
      ProbComp.eval (fsAnonGame0At H E depth tChal tBreak A n) := by
  -- Evaluate `prHIDCPAGame` on `fsAnonToPRHIDAdv` using `runWith_queryStackOracle`.
  have hAdmBool :
      PRHIDState.admissible { queriedIds := ids.reverse, challengeId := some idChal } = true := by
    rw [PRHIDState.admissible_eq_true_iff]
    refine ⟨idChal, rfl, fun q hq => hAdm q (List.mem_reverse.mp hq)⟩
  have hLHS : ProbComp.eval (prHIDCPAGame H
      (fsAnonToPRHIDAdv H E A idChal ids skLimit encLimit) bit n) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbComp.eval (H.keyGen n)).bind fun chalKeys =>
          (ProbComp.eval (skGenStack H n chalKeys.2 ids)).bind fun chalSt =>
            (ProbComp.eval (H.keyGen n)).bind fun otherKeys =>
              (ProbComp.eval (skGenStack H n otherKeys.2 ids)).bind fun otherSt =>
                (ProbComp.eval (A.choose n
                  (if b then otherKeys.1 else chalKeys.1)
                  (if b then chalKeys.1 else otherKeys.1))).bind fun choice =>
                    (ProbComp.eval (if bit then H.sampleKC n else H.enc n chalKeys.1 idChal)).bind
                      fun kc =>
                        (ProbComp.eval (E.encrypt n (E.kdf n kc.1) choice.1)).bind fun cDem =>
                          (ProbComp.eval (A.guess n choice.2
                            (encPair encBits encBits (kc.2, cDem))
                            (if b then encKeyStack otherSt else encKeyStack chalSt)
                            (if b then encKeyStack chalSt else encKeyStack otherSt))).map
                            (· == b) := by
    rw [eval_prHIDCPAGame]
    have hbody : ∀ chalKeys ∈ (ProbComp.eval (H.keyGen n)).support,
        (ProbOracleComp.runWith
          (fun req st => ProbComp.eval (prHIDOracle H bit n chalKeys.1 chalKeys.2 req st))
          ((fsAnonToPRHIDAdv H E A idChal ids skLimit encLimit).run n chalKeys.1)
          { queriedIds := [], challengeId := none }).map
          (fun res => if res.2.admissible then res.1 else false) =
        (PMF.uniformOfFintype Bool).bind fun b =>
          (ProbComp.eval (skGenStack H n chalKeys.2 ids)).bind fun chalSt =>
            (ProbComp.eval (H.keyGen n)).bind fun otherKeys =>
              (ProbComp.eval (skGenStack H n otherKeys.2 ids)).bind fun otherSt =>
                (ProbComp.eval (A.choose n
                  (if b then otherKeys.1 else chalKeys.1)
                  (if b then chalKeys.1 else otherKeys.1))).bind fun choice =>
                    (ProbComp.eval (if bit then H.sampleKC n else H.enc n chalKeys.1 idChal)).bind
                      fun kc =>
                        (ProbComp.eval (E.encrypt n (E.kdf n kc.1) choice.1)).bind fun cDem =>
                          (ProbComp.eval (A.guess n choice.2
                            (encPair encBits encBits (kc.2, cDem))
                            (if b then encKeyStack otherSt else encKeyStack chalSt)
                            (if b then encKeyStack chalSt else encKeyStack otherSt))).map
                            (· == b) := by
      rintro ⟨pkChal, mskChal⟩ hkm
      have hskL := hskLim pkChal mskChal hkm
      have hencL := hencLim pkChal mskChal hkm
      simp only [fsAnonToPRHIDAdv, fsAnonToPRHIDRun, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, ProbComp.eval_uniform, PMF.bind_map, PMF.map_bind,
        Function.comp_def]
      congr 1; funext b
      rw [runWith_queryStackOracle H bit n pkChal mskChal (skLimit n) ids
        { queriedIds := [], challengeId := none } hskL]
      simp only [List.append_nil, PMF.bind_map, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, prHIDOracle_enc_none, Function.comp_def]
      congr 1; funext chalSt; congr 1; funext otherKeys; congr 1; funext otherSt
      congr 1; funext choice
      cases bit
      · simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.bind_bind, PMF.pure_bind, Prod.map_apply, id_eq]
        refine pmf_bind_congr_support_fs ?_
        rintro ⟨k, c⟩ hkc
        have htake : List.take (encLimit n) (encPair encBits encBits (k, c)) =
            encPair encBits encBits (k, c) := List.take_of_length_le (hencL.1 (k, c) hkc)
        simp only [htake, unframe_encPair_bits_fs, dropFrame_encPair_bits_fs,
          ProbOracleComp.runWith_pure, PMF.pure_map, hAdmBool, ↓reduceIte]
        rfl
      · simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
          PMF.pure_bind, Prod.map_apply, id_eq]
        refine pmf_bind_congr_support_fs ?_
        rintro ⟨k, c⟩ hkc
        have htake : List.take (encLimit n) (encPair encBits encBits (k, c)) =
            encPair encBits encBits (k, c) := List.take_of_length_le (hencL.2 (k, c) hkc)
        simp only [htake, unframe_encPair_bits_fs, dropFrame_encPair_bits_fs,
          ProbOracleComp.runWith_pure, PMF.pure_map, hAdmBool, ↓reduceIte]
        rfl
    rw [pmf_bind_congr_support_fs hbody]
    pmf_swap
  -- Simplify `(fosamKeyGen, updateIter)` via `eval_fosamKeyGen_updateIter`.
  have hJointSim :
      ((ProbComp.eval ((fosamKePKE H E depth).keyGen n)).bind fun keys =>
        (ProbComp.eval ((fosamKePKE H E depth).updateIter n tBreak keys.2)).map fun sk' =>
          (keys.1, sk')) =
      (ProbComp.eval (H.keyGen n)).bind fun keys =>
        (ProbComp.eval (skGenStack H n keys.2 ids)).map fun st =>
          (keys.1, encKeyStack st) := by
    rw [← hIds]
    exact eval_fosamKeyGen_updateIter hDel n tBreak htBreak
  rw [hLHS]
  -- Helper: rewrite Game 0 / Game 1 trials in terms of two independent draws of `hJointSim`.
  cases bit
  · -- `bit = false`: Game 0 (`fsAnonGame0At`).
    simp only [Bool.false_eq_true, ↓reduceIte, fsAnonGame0At, KePKE.eval_fsAnonGameAt,
      KePKE.eval_fsAnonTrial, fosamKePKE_encrypt, eval_fosamEncrypt, hIdChal]
    congr 1; funext b
    -- Express RHS via two independent `(pk, sk')` pairs from `hJointSim`.
    have hRHS_pair :
        (ProbComp.eval ((fosamKePKE H E depth).keyGen n)).bind (fun keys₀ =>
          (ProbComp.eval ((fosamKePKE H E depth).keyGen n)).bind fun keys₁ =>
            (ProbComp.eval (A.choose n keys₀.1 keys₁.1)).bind fun choice =>
              ((ProbComp.eval (H.enc n (if b = true then keys₁.1 else keys₀.1) idChal)).bind
                fun kc =>
                  (ProbComp.eval (E.encrypt n (E.kdf n kc.1) choice.1)).map fun c' =>
                    encPair encBits encBits (kc.2, c')).bind fun c =>
                (ProbComp.eval ((fosamKePKE H E depth).updateIter n tBreak keys₀.2)).bind
                  fun sk'₀ =>
                    (ProbComp.eval ((fosamKePKE H E depth).updateIter n tBreak keys₁.2)).bind
                      fun sk'₁ =>
                        ProbComp.eval (A.guess n choice.2 c sk'₀ sk'₁)) =
        ((ProbComp.eval ((fosamKePKE H E depth).keyGen n)).bind fun keys₀ =>
          (ProbComp.eval ((fosamKePKE H E depth).updateIter n tBreak keys₀.2)).map fun sk'₀ =>
            (keys₀.1, sk'₀)).bind fun p₀ =>
          ((ProbComp.eval ((fosamKePKE H E depth).keyGen n)).bind fun keys₁ =>
            (ProbComp.eval ((fosamKePKE H E depth).updateIter n tBreak keys₁.2)).map fun sk'₁ =>
              (keys₁.1, sk'₁)).bind fun p₁ =>
            (ProbComp.eval (A.choose n p₀.1 p₁.1)).bind fun choice =>
              (ProbComp.eval (H.enc n (if b = true then p₁.1 else p₀.1) idChal)).bind fun kc =>
                (ProbComp.eval (E.encrypt n (E.kdf n kc.1) choice.1)).bind fun c' =>
                  ProbComp.eval
                    (A.guess n choice.2 (encPair encBits encBits (kc.2, c')) p₀.2 p₁.2) := by
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      pmf_swap
    rw [hRHS_pair, hJointSim]
    simp only [PMF.map_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]
      pmf_swap
  · -- `bit = true`: Game 1 (`fsAnonGame1At`).
    simp only [↓reduceIte, fsAnonGame1At, Experiment.eval_guessBit, fsAnonTrial1At,
      ProbComp.eval_bind]
    congr 1; funext b
    have hRHS_pair :
        (ProbComp.eval ((fosamKePKE H E depth).keyGen n)).bind (fun keys₀ =>
          (ProbComp.eval ((fosamKePKE H E depth).keyGen n)).bind fun keys₁ =>
            (ProbComp.eval (A.choose n keys₀.1 keys₁.1)).bind fun choice =>
              (ProbComp.eval (H.sampleKC n)).bind fun kc =>
                (ProbComp.eval (E.encrypt n (E.kdf n kc.1) choice.1)).bind fun c' =>
                  (ProbComp.eval ((fosamKePKE H E depth).updateIter n tBreak keys₀.2)).bind
                    fun sk'₀ =>
                      (ProbComp.eval ((fosamKePKE H E depth).updateIter n tBreak keys₁.2)).bind
                        fun sk'₁ =>
                          ProbComp.eval
                            (A.guess n choice.2 (encPair encBits encBits (kc.2, c')) sk'₀ sk'₁)) =
        ((ProbComp.eval ((fosamKePKE H E depth).keyGen n)).bind fun keys₀ =>
          (ProbComp.eval ((fosamKePKE H E depth).updateIter n tBreak keys₀.2)).map fun sk'₀ =>
            (keys₀.1, sk'₀)).bind fun p₀ =>
          ((ProbComp.eval ((fosamKePKE H E depth).keyGen n)).bind fun keys₁ =>
            (ProbComp.eval ((fosamKePKE H E depth).updateIter n tBreak keys₁.2)).map fun sk'₁ =>
              (keys₁.1, sk'₁)).bind fun p₁ =>
            (ProbComp.eval (A.choose n p₀.1 p₁.1)).bind fun choice =>
              (ProbComp.eval (H.sampleKC n)).bind fun kc =>
                (ProbComp.eval (E.encrypt n (E.kdf n kc.1) choice.1)).bind fun c' =>
                  ProbComp.eval
                    (A.guess n choice.2 (encPair encBits encBits (kc.2, c')) p₀.2 p₁.2) := by
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      pmf_swap
    rw [hRHS_pair, hJointSim]
    simp only [PMF.map_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]
      pmf_swap

/-- Simulation lemma for `fsAnonToPRHIDAdvAt`: matches `eval_prHIDCPAGame_fsAnonToPRHIDAdv`
pointwise at every security parameter `n`. -/
theorem eval_prHIDCPAGame_fsAnonToPRHIDAdvAt
    {H : HIBE} {E : SymCipher} {depth : ℕ → ℕ}
    (hDel : H.DelegationInvariant depth)
    (A : FSAnonAdversary)
    {tChal tBreak n : ℕ} {idChal : ℕ → EpochId} {ids : ℕ → List EpochId}
    (htBreak : tBreak ≤ totalEpochs (depth n))
    (hIdChal : epochId (depth n) tChal = idChal n)
    (hIds : stackIds (depth n) tBreak = ids n)
    (hAdm : ∀ q ∈ ids n, ¬ (q <+: idChal n))
    {skLimit encLimit : ℕ → ℕ}
    (hskLim : ∀ pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
      ∀ eid ∈ ids n, ∀ key ∈ (ProbComp.eval (H.skGen n msk eid)).support,
        (encPair encBits encBits key).length ≤ skLimit n)
    (hencLim : ∀ pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
      (∀ kc ∈ (ProbComp.eval (H.enc n pk (idChal n))).support,
        (encPair encBits encBits kc).length ≤ encLimit n) ∧
      (∀ kc ∈ (ProbComp.eval (H.sampleKC n)).support,
        (encPair encBits encBits kc).length ≤ encLimit n))
    (bit : Bool) :
    ProbComp.eval (prHIDCPAGame H
      (fsAnonToPRHIDAdvAt H E A idChal ids skLimit encLimit) bit n) =
    if bit then
      ProbComp.eval (fsAnonGame1At H E depth tBreak A n)
    else
      ProbComp.eval (fsAnonGame0At H E depth tChal tBreak A n) := by
  have hEq :
      ProbComp.eval (prHIDCPAGame H (fsAnonToPRHIDAdvAt H E A idChal ids skLimit encLimit) bit n) =
      ProbComp.eval
        (prHIDCPAGame H (fsAnonToPRHIDAdv H E A (idChal n) (ids n) skLimit encLimit) bit n) := by
    simp only [eval_prHIDCPAGame, fsAnonToPRHIDAdvAt, fsAnonToPRHIDAdv, fsAnonToPRHIDRunAt,
      fsAnonToPRHIDRun]
  rw [hEq]
  exact eval_prHIDCPAGame_fsAnonToPRHIDAdv (E := E) hDel A htBreak hIdChal hIds hAdm hskLim
    hencLim bit

/-! ### Lemma 2 (`lemma:0-1`, `main.tex:773–817`) and Theorem 1 (`main.tex:819–825`) -/

/-- **Lemma 2 (generalized epochs & depth schedules)**: for any polynomial-time tree-depth
schedule `depth` and epochs `tChal < tBreak` with `∀ n, tBreak ≤ totalEpochs (depth n)`, if `H`
is `PR-HID-CPA` secure, delegation-invariant, and PPT, and `E` is PPT, then no PPT adversary can
distinguish `fsAnonGame0At` and `fsAnonGame1At`. -/
theorem lemma_0_1_at_indistinguishable
    {H : HIBE} {E : SymCipher} {depth : ℕ → ℕ} {tChal tBreak : ℕ}
    (hDepth : ComputableInPolyTime depth encUnary encUnary)
    (hPR : H.IsPRHIDCPA)
    (hDel : H.DelegationInvariant depth)
    (hH : H.IsPPT) (hE : E.IsPPT)
    (hlt : tChal < tBreak) (htBreak : ∀ n, tBreak ≤ totalEpochs (depth n)) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (fsAnonGame0At H E depth tChal tBreak A n))
      (fun A n => ProbComp.eval (fsAnonGame1At H E depth tBreak A n))
      FSAnonAdversary.IsPPT := by
  intro A hA
  let idChal : ℕ → EpochId := fun n => epochId (depth n) tChal
  let ids : ℕ → List EpochId := fun n =>
    if tBreak < totalEpochs (depth n) then stackIds (depth n) tBreak else []
  have hidChal : ComputableInPolyTime idChal encUnary encBits :=
    (computableInPolyTime_fastEpochId hDepth).comp
      (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const tChal))
  have hids0 : ComputableInPolyTime
      (fun n => if tBreak < totalEpochs (depth n) then stackIds (depth n) tBreak else [])
      encUnary (encList encBits) :=
    (computableInPolyTime_fastStackIds hDepth).comp
      (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const tBreak))
  have hids : ComputableInPolyTime ids encUnary (encList encBits) := by
    have heq : ids = fun n =>
        if tBreak < totalEpochs (depth n) then stackIds (depth n) tBreak else [] := rfl
    rw [heq]
    exact hids0
  obtain ⟨skLimit, encLimit, hskLimPPT, hencLimPPT, hskLim, hencLim⟩ :=
    exists_oracle_reply_limits_at hH hDepth tChal tBreak hlt htBreak
  let A' := fsAnonToPRHIDAdvAt H E A idChal ids skLimit encLimit
  have hA' : A'.IsPPT :=
    isPPT_fsAnonToPRHIDAdvAt hH hE hA hidChal hids hskLimPPT hencLimPPT
  have hneg := (H.isPRHIDCPA_iff).mp hPR A' hA'
  refine negligible_of_le hneg fun n => le_of_eq ?_
  have hIds_eq : stackIds (depth n) tBreak = ids n := by
    dsimp only [ids]
    split_ifs with hltTot
    · rfl
    · have heq : tBreak = totalEpochs (depth n) := le_antisymm (htBreak n) (Nat.le_of_not_lt hltTot)
      rw [heq, stackIds_totalEpochs]
  have hAdm : ∀ q ∈ ids n, ¬ (q <+: idChal n) := fun q hq =>
    not_prefix_of_mem_stackIds hlt (hIds_eq.symm ▸ hq)
  have hskLim_n : ∀ pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
      ∀ eid ∈ ids n, ∀ key ∈ (ProbComp.eval (H.skGen n msk eid)).support,
        (encPair encBits encBits key).length ≤ skLimit n :=
    fun pk msk hkm eid heid key hkey =>
      hskLim n pk msk hkm eid (hIds_eq.symm ▸ heid) key hkey
  have h0 := eval_prHIDCPAGame_fsAnonToPRHIDAdvAt (E := E) (depth := depth) (tChal := tChal)
    (n := n) hDel A (htBreak n) rfl hIds_eq hAdm hskLim_n (hencLim n) false
  have h1 := eval_prHIDCPAGame_fsAnonToPRHIDAdvAt (E := E) (depth := depth) (tChal := tChal)
    (n := n) hDel A (htBreak n) rfl hIds_eq hAdm hskLim_n (hencLim n) true
  simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
  dsimp only
  rw [← h0, ← h1]

/-- **Lemma 2** (`lemma:0-1`, `main.tex:773–817`): for any depth schedule `depth` with
`∀ n, 1 ≤ depth n`, if `H` is `PR-HID-CPA` secure, delegation-invariant, and PPT, and `E` is
PPT, then no PPT adversary can distinguish Game 0 and Game 1. -/
theorem lemma_0_1_indistinguishable
    {H : HIBE} {E : SymCipher} {depth : ℕ → ℕ}
    (hPR : H.IsPRHIDCPA)
    (hDel : H.DelegationInvariant depth)
    (hH : H.IsPPT) (hE : E.IsPPT)
    (hDepth : ∀ n, 1 ≤ depth n) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (fsAnonGame0 H E depth A n))
      (fun A n => ProbComp.eval (fsAnonGame1 H E depth A n))
      FSAnonAdversary.IsPPT := by
  intro A hA
  set idChal : EpochId := []
  set ids : List EpochId := [[false], [true]]
  have hAdm : ∀ q ∈ ids, ¬ (q <+: idChal) := by
    intro q hq hpre
    have hlen := hpre.length_le
    simp only [ids, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp [idChal] at hlen
  obtain ⟨skLimit, encLimit, hskLimPPT, hencLimPPT, hskLim, hencLim⟩ :=
    exists_oracle_reply_limits hH idChal ids
  let A' := fsAnonToPRHIDAdv H E A idChal ids skLimit encLimit
  have hA' : A'.IsPPT := isPPT_fsAnonToPRHIDAdv hH hE hA hskLimPPT hencLimPPT
  have hneg := (H.isPRHIDCPA_iff).mp hPR A' hA'
  refine negligible_of_le hneg fun n => le_of_eq ?_
  have ht1 : 1 ≤ totalEpochs (depth n) := totalEpochs_pos (depth n)
  have hId0 : epochId (depth n) 0 = idChal := epochId_zero (depth n)
  have hIds1 : stackIds (depth n) 1 = ids := stackIds_one_of_pos (hDepth n)
  have h0 := eval_prHIDCPAGame_fsAnonToPRHIDAdv (E := E) (depth := depth) hDel A
    ht1 hId0 hIds1 hAdm (hskLim n) (hencLim n) false
  have h1 := eval_prHIDCPAGame_fsAnonToPRHIDAdv (E := E) (depth := depth) hDel A
    ht1 hId0 hIds1 hAdm (hskLim n) (hencLim n) true
  simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
  dsimp only
  rw [fsAnonGame0, fsAnonGame1, ← h0, ← h1]

/-- **Theorem 1** (`main.tex:819–825`): given a `PR-HID-CPA` secure (delegation-invariant, PPT)
HIBE and a PPT symmetric cipher `E`, FoSAM's asymmetric ratchet `fosamKePKE H E depth` is
`FS-ANON` secret (for any depth schedule `depth` with `∀ n, 1 ≤ depth n`). -/
theorem theorem_1_fosam_isFSAnon
    {H : HIBE} {E : SymCipher} {depth : ℕ → ℕ}
    (hPR : H.IsPRHIDCPA)
    (hDel : H.DelegationInvariant depth)
    (hH : H.IsPPT) (hE : E.IsPPT)
    (hDepth : ∀ n, 1 ≤ depth n) :
    (fosamKePKE H E depth).IsFSAnon := by
  rw [KePKE.isFSAnon_iff, KePKE.isFSAnonAt_iff]
  intro A hA
  have h01 := lemma_0_1_indistinguishable hPR hDel hH hE hDepth A hA
  refine negligible_of_le h01 fun n => le_of_eq ?_
  apply NNReal.coe_injective
  dsimp only
  rw [Game.coe_guessingAdvantage, Game.coe_advantage,
    show (1 : ℝ) / 2 = (Game.succProbability (ProbComp.eval (fsAnonGame1 H E depth A n)) : ℝ) by
      rw [fsAnonGame1, succProbability_fsAnonGame1At]; norm_num]
  rfl

/-- **Multi-Epoch `FS-ANON` Theorem** (`main.tex:356, 815, 819–825`): for every polynomial-time
tree-depth schedule `depth` and every challenge/break-in epoch pair `tChal < tBreak` with
`∀ n, tBreak ≤ totalEpochs (depth n)`, `fosamKePKE H E depth` is forward-secret anonymous at
`(tChal, tBreak)`. -/
theorem theorem_fosam_isFSAnonAt
    {H : HIBE} {E : SymCipher} {depth : ℕ → ℕ} {tChal tBreak : ℕ}
    (hDepth : ComputableInPolyTime depth encUnary encUnary)
    (hPR : H.IsPRHIDCPA)
    (hDel : H.DelegationInvariant depth)
    (hH : H.IsPPT) (hE : E.IsPPT)
    (hlt : tChal < tBreak) (htBreak : ∀ n, tBreak ≤ totalEpochs (depth n)) :
    (fosamKePKE H E depth).IsFSAnonAt tChal tBreak := by
  rw [KePKE.isFSAnonAt_iff]
  intro A hA
  have h01 := lemma_0_1_at_indistinguishable hDepth hPR hDel hH hE hlt htBreak A hA
  refine negligible_of_le h01 fun n => le_of_eq ?_
  apply NNReal.coe_injective
  dsimp only
  rw [Game.coe_guessingAdvantage, Game.coe_advantage,
    show (1 : ℝ) / 2 =
        (Game.succProbability (ProbComp.eval (fsAnonGame1At H E depth tBreak A n)) : ℝ) by
      rw [succProbability_fsAnonGame1At]; norm_num]
  rfl

end Papers.arxiv_2603_12871
